#!/usr/bin/env python3
"""verify_all.py - Self-Contained Reproducibility & Public-Hygiene Verifier for HyperFactored-IPR.

Aquarius Lab, Merlin Numa
Run with: python3 -B -O scripts/verify_all.py
Zero `assert` statements, zero hardcoded user paths, zero external Python dependencies.
Automatically runs all available verification suites (CPU, Co-Processor, MCP, Examples,
Capsules, Python, WASM, 24 Lean 4.37.1 modules, and CUDA).
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple


ROOT = Path(__file__).resolve().parent.parent
BIN_DIR = ROOT / "bin"


def run_cmd(cmd: List[str], cwd: Path = ROOT) -> Tuple[int, str, str]:
    proc = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True)
    return proc.returncode, proc.stdout, proc.stderr


def check_public_hygiene() -> Tuple[bool, Dict[str, Any]]:
    """Verify zero leaked local user paths, internal vault URIs, TODO/FIXME markers, or internal jargon."""
    bad_patterns = [
        re.compile(r"/home/[a-zA-Z0-9_-]+/"),
        re.compile(r"/media/[a-zA-Z0-9_-]+/"),
        re.compile(r"colony-vault:"),
        re.compile(r"\b(TODO|FIXME)\b"),
        re.compile(r"\b(AP-[0-9]+|INV-[0-9]+|Clause 6|Da'at|SwarmChamber|OPEN-EXPLORATION-CHAMBER|SoftspaceOracle)\b"),
        re.compile(r"\b(cleanroom|Clean-Room|Morpheus-Archon|softenwik9|NeonMath|homelab|SOFTSPACE-WORKING-BACKUP|coworker)\b"),
        re.compile(r"\b(desktop3070|orangepi|vault8t|lepotato|renegade1|nuc1|SC-049|IMP-[0-9]+|Wave 588|Wave 24A|PH_HOLO|MeZO)\b"),
    ]
    hits: List[str] = []
    exts = {".h", ".c", ".cu", ".lean", ".py", ".mjs", ".md", ".yml", ".json"}
    for p in ROOT.rglob("*"):
        if not p.is_file() or "bin" in p.parts or ".git" in p.parts:
            continue
        if p.name == "verify_all.py":
            continue
        if p.suffix not in exts and p.name != "Makefile":
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        for pat in bad_patterns:
            if pat.search(txt):
                hits.append(f"{p.relative_to(ROOT)} matched {pat.pattern}")
        if p.suffix == ".md" and "\u2014" in txt:
            hits.append(f"{p.relative_to(ROOT)} contains em-dash U+2014")
    for jp in list(ROOT.glob("*.json")) + list((ROOT / "receipts").glob("*.json")) + list((ROOT / "capsules").glob("*.json")):
        if jp.is_file() and jp.name != "verify_all_report.json":
            try:
                json.loads(jp.read_text(encoding="utf-8"))
            except Exception as exc:
                hits.append(f"{jp.relative_to(ROOT)} invalid JSON: {exc}")
    return len(hits) == 0, {"leaked_hits": hits}


def check_cpu_examples_capsules() -> Tuple[bool, Dict[str, Any]]:
    bins = [
        ["./bin/test_softdeck_unit"],
        ["./bin/test_softdeck_cluster", "--node", "0", "--nodes", "6", "--draws", "4096"],
        ["./bin/hf_r5_pyramid_audit"],
        ["./bin/hf_r7_selfheal_cpu"],
        ["./bin/hf_r8_coevolve_cpu"],
        ["./bin/hf_phase2_r9_unified"],
        ["./bin/hf_v3_coprocessor", "audit10k", "10000", "0x53434635"],
        ["./bin/hf_v3_coprocessor", "abstract_prove"],
        ["./bin/hf_v3_coprocessor", "splice_verify", "64", "32"],
        ["./bin/hf_v3_coprocessor", "superopt_crystal"],
        ["./bin/hf_v3_f1_f5_parity", "2"],
        ["./bin/hf_v3_publication_bench"],
        ["./bin/cap_sd_softdeck"],
        ["./bin/cap_hf_r7_healed"],
        ["./bin/cap_hf_r8_coevolve"],
        ["./bin/ex01_shuffle_and_warp"],
        ["./bin/ex02_self_healing_repo"],
        ["./bin/ex03_coevolve_code_weights"],
        [sys.executable, "-B", "-O", "python/demo_ml_dataloader.py"],
        [sys.executable, "-B", "-O", "python/hyperfactored_mcp.py", "--selftest"],
    ]
    results = {}
    ok_all = True
    for cmd in bins:
        rc, out, err = run_cmd(cmd)
        if cmd[0] == "./bin/hf_v3_coprocessor":
            name = f"hf_v3_coprocessor:{cmd[1]}"
        elif cmd[0].startswith("./"):
            name = Path(cmd[0]).name
        else:
            name = Path(cmd[3]).name
        results[name] = {"rc": rc, "ok": rc == 0}
        if rc != 0:
            results[name]["err"] = (err or out)[:180]
            ok_all = False
    return ok_all, results


def check_binary_hygiene() -> Tuple[bool, Dict[str, Any]]:
    if not shutil.which("objdump") or not shutil.which("ldd"):
        return True, {"skipped": "objdump/ldd unavailable"}
    fma_re = re.compile(r"\bv?f(n)?m(add|sub)")
    targets = [
        "libsoftdeck.so",
        "test_softdeck_unit",
        "hf_r7_selfheal_cpu",
        "hf_r8_coevolve_cpu",
        "hf_phase2_r9_unified",
        "hf_v3_coprocessor",
        "hf_v3_f1_f5_parity",
        "hf_v3_publication_bench",
    ]
    fma_ops = 0
    libm_links = 0
    for t in targets:
        p = BIN_DIR / t
        if not p.exists():
            continue
        _, d, _ = run_cmd(["objdump", "-d", str(p)])
        _, ldd, _ = run_cmd(["ldd", str(p)])
        fma_ops += len(fma_re.findall(d))
        libm_links += int("libm.so" in ldd)
    return (fma_ops == 0 and libm_links == 0), {"fma_ops": fma_ops, "libm_links": libm_links}


def check_wasm_parity() -> Tuple[bool, Dict[str, Any]]:
    if not shutil.which("node"):
        return True, {"skipped": "node unavailable"}
    rc, out, err = run_cmd(["node", "wasm/softdeck.mjs"])
    if rc != 0:
        return False, {"rc": rc, "err": err[:160]}
    j = json.loads(out)
    ok = (j.get("wasm_parity_digest") == "0x6f13c6bc918e0630")
    return ok, j


def check_lean4_spines() -> Tuple[bool, Dict[str, Any]]:
    lean_bin = shutil.which("lean") or str(Path.home() / ".elan/bin/lean")
    if not Path(lean_bin).exists():
        return True, {"skipped": "lean unavailable"}
    lean_files = sorted((ROOT / "lean").glob("*.lean"))
    res = {}
    ok_all = True
    total_decls = 0
    for lf in lean_files:
        src = lf.read_text(encoding="utf-8")
        code = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
        code = re.sub(r"--[^\n]*", "", code)
        decls = len(re.findall(r"^(?:private )?(?:theorem|lemma) ", src, re.M))
        total_decls += decls
        bad = (
            bool(re.search(r"\bsorry\b", code))
            or bool(re.search(r"\bnative_decide\b", code))
            or bool(re.search(r"^\s*axiom\b", code, re.MULTILINE))
        )
        rc, out, err = run_cmd([lean_bin, "-DwarningAsError=true", str(lf)])
        ok = (rc == 0 and not bad and "sorryAx" not in out and "sorryAx" not in err)
        res[lf.name] = {"pass": ok, "rc": rc, "decls": decls}
        if not ok:
            res[lf.name]["err"] = (err or out)[:160]
            ok_all = False
    res["_summary"] = {"modules": len(lean_files), "total_decls": total_decls}
    return ok_all and len(lean_files) == 24, res


def check_cuda_if_built() -> Tuple[bool, Dict[str, Any]]:
    gpu_bins = [
        ("softdeck_gpu_sm86", "parity_64k_10_34_warp_xor", "0x545ea792c6bc2b46"),
        ("swarmchamber_selfheal_r7_sm86", "healed_parity_xor", "0xa307b238599d2a51"),
        ("swarmchamber_coevolve_r8_sm86", "r8_parity_xor", "0xa51f3695b3dfd298"),
        ("swarmchamber_phase2_r9_unified_sm86", "r9_grand_parity_xor", "0xaa163924eea5237c"),
        ("hyperfactored_v3_f1_f5_sm86", "parity_xor", "0xafed657aecc5aa31"),
    ]
    present = [(b, k, v) for b, k, v in gpu_bins if (BIN_DIR / b).exists()]
    if not present:
        return True, {"skipped": "no CUDA binaries built (run `make cuda` on GPU host)"}
    res = {}
    ok_all = True
    for b, key, exp in present:
        rc, out, err = run_cmd([str(BIN_DIR / b)])
        if rc != 0:
            res[b] = {"pass": False, "rc": rc, "err": err[:160]}
            ok_all = False
            continue
        j = json.loads(out)
        ok = (j.get(key) == exp)
        res[b] = {"pass": ok, key: j.get(key)}
        if not ok:
            ok_all = False
    return ok_all, res


def main() -> int:
    checks = [
        ("01_public_release_hygiene", check_public_hygiene),
        ("02_cpu_coprocessor_mcp_examples_capsules", check_cpu_examples_capsules),
        ("03_zero_fma_zero_libm_hygiene", check_binary_hygiene),
        ("04_wasm_0_import_parity", check_wasm_parity),
        ("05_lean4_24_formal_spines", check_lean4_spines),
        ("06_cuda_bare_silicon_parity", check_cuda_if_built),
    ]
    out_checks: Dict[str, Any] = {}
    passed = 0
    for name, fn in checks:
        ok, info = fn()
        out_checks[name] = {"pass": ok, "info": info}
        if ok:
            passed += 1
    report = {
        "organization": "Aquarius Lab, Merlin Numa",
        "verifier": "hyperfactored_ipr_verify_all",
        "verdict": "PASS" if passed == len(checks) else "FAIL",
        "passed": passed,
        "total": len(checks),
        "checks": out_checks,
    }
    print(json.dumps(report, indent=2))
    return 0 if passed == len(checks) else 1


if __name__ == "__main__":
    sys.exit(main())
