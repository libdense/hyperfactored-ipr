#!/usr/bin/env python3
"""Build the Zenodo PDF preprint for HyperFactored-IPR from primary Markdown,
Dense-Plates cover artwork, and seamlessly integrated Dense-Plates SVGs.

Usage:
  python3 -B -O paper/build_pdf.py

Zero external Python dependencies. Generates:
  - paper/plates/plate_01_hierarchy.svg .. plate_08_cross_domain_ecosystem.svg
  - paper/hyperfactor_ipr_preprint_v1.0.1.html (intermediate print source)
  - paper/hyperfactor_ipr_preprint_v1.0.1.pdf  (via headless chromium)
"""

from __future__ import annotations

import html
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import List, Tuple

PAPER_DIR = Path(__file__).resolve().parent
MD_PATH = PAPER_DIR / "HYPERFACTORED_IPR_PREPRINT.md"
CSS_PATH = PAPER_DIR / "dense_plates_preprint.css"
PLATES_SCRIPT = PAPER_DIR / "generate_preprint_plates.py"
PLATES_DIR = PAPER_DIR / "plates"
COVER_ART = PLATES_DIR / "cover_centerpiece.jpg"
HTML_OUT = PAPER_DIR / "hyperfactor_ipr_preprint_v1.0.1.html"
PDF_OUT = PAPER_DIR / "hyperfactor_ipr_preprint_v1.0.1.pdf"

COVER_EPIGRAPH = (
    "May I remind you again this is a dream, and in dreams you can do anything you darn please."
)


PLATE_FIGURES = {
    "plate1": (
        "plates/plate_01_hierarchy.svg",
        "bijective virtual addressing and 3-level heat-map pyramid over shared n4 and sparse n5 xor undo",
        "<strong>plate i.</strong> bijective virtual addressing via softdeck and softwarp (9.12 kib l1d) "
        "feeding the schematic 3-level heat-map pyramid (l0 16.0 kib l1d, l1 1.00 mib l2, l2 128 b register "
        "n2 window with n3a vacuum skipping) over one shared immutable n4 master slab paired with sparse &le; 128 b n5 xor undo.",
    ),
    "plate2": (
        "plates/plate_02_ipr_ablation.svg",
        "bidirectional ipr meet-in-the-middle loop and six-way 10^256 entropy ablation",
        "<strong>plate ii.</strong> iterative prehistory repositioning (ipr) bidirectional meet-in-the-middle "
        "loop returning to the shared n4 anchor (left) and controlled six-way ablation on the 850.41-bit (10<sup>256</sup>) "
        "structured oracle (right), showing how coupled block-factored ipr clears the 2<sup>&minus;32</sup> joint-zoom cliff "
        "to collapse 809.59 bits (95.2% of initial log<sub>2</sub>-volume) in 48.41 ms.",
    ),
    "plate3": (
        "plates/plate_03_ipr_v2_shadow_z3.svg",
        "next-generation ipr v2, rg-ipr multi-scale collapse, and shadow-inverse v3 vs z3 4.8.12",
        "<strong>plate iii.</strong> search collapse factors across asymmetric ipr v2, multi-pole scaffolding, "
        "ipr-proof, rg-ipr (16,384 steps in 0.278 ms), and shadow-inverse v2/v3 (left), paired with native c-api "
        "head-to-head speedups of shadow-inverse v3 against microsoft z3 4.8.12 on qf_bv (791.74&times; overall, "
        "192/192 exact agreement) (right).",
    ),
    "plate4": (
        "plates/plate_04_merlin_funnel_tunnel.svg",
        "merlin funnel stopping speedup curves and merlin tunnel log10 byte cuts with n3a elapsed-time speedups",
        "<strong>plate iv.</strong> merlin funnel modeled flop speedup across tier-3 scout counts "
        "N<sub>scout</sub> &isin; {16, 64, 256, 1024} (left) and log<sub>10</sub> merlin tunnel wire byte cuts "
        "alongside n3a elapsed-time vacuum speedups (right).",
    ),
    "plate5": (
        "plates/plate_05_coevolve_silicon.svg",
        "controlled 3-way co-evolution a/b results and bare-silicon rtx 3070 throughput",
        "<strong>plate v.</strong> controlled 3-way a/b observed for joint discrete-code and analytical revact "
        "co-evolution against frozen-code and frozen-weights baselines with zero anchor drift (left), "
        "paired with bare-silicon nvidia rtx 3070 (sm_86) measured throughput across three in-repo receipt benchmarks "
        "(7.95, 5.10, 3.58 gevals/s) and two companion/pyramid benchmarks (181.80, 65.39 gevals/s) (right).",
    ),
    "plate6": (
        "plates/plate_06_coprocessor_dataloader.svg",
        "softwarp-dataloader scale wall and five-layer compositional verification co-processor stack",
        "<strong>plate vi.</strong> softwarp-dataloader flat O(1) memory sampling across 10<sup>6</sup>&ndash;10<sup>15</sup> "
        "tokens and 1.2&times;10<sup>30</sup> pairs against pytorch/numpy O(M) limits (left), paired with the five-layer "
        "compositional verification and agent silicon co-processor stack (sheaf-ipr, n3a abstract-ipr, eqsat-ipr, "
        "audit10k, sharded-ipr-codefactory; 10-way parity 0xafed657aecc5aa31) (right).",
    ),
    "plate7": (
        "plates/plate_07_alpha_omega_sbc.svg",
        "alpha-omega mathematical frontier milestones and bare-silicon $35 arm64 sbc discovery speeds",
        "<strong>plate vii.</strong> five headline mathematical and compiler superoptimization milestones backed "
        "by 115 companion pure-kernel lean 4.37.1 math theorems (left), paired with live from-scratch 7-target "
        "bare-silicon wall times across x86_64 and $35 arm64 sbcs (&lt; 41 s, 10.5&ndash;12.8 mib peak rss, 7-way parity) (right).",
    ),
    "plate8": (
        "plates/plate_08_cross_domain_ecosystem.svg",
        "n1 vs n2 nesting density and five verified cross-domain companion systems",
        "<strong>plate viii.</strong> deterministic n1 byte-in-byte exponential memory blowup ((16/7)<sup>d</sup>) "
        "versus n2 copy-on-write sparse overlay density (1.252&times;, 204.5&times; denser at 256 branches) "
        "(left), paired with five verified cross-domain companion production systems (right).",
    ),
}


def render_math_expr(expr: str) -> str:
    """Convert LaTeX math snippets used in the preprint into crisp HTML math typography."""
    s = expr.strip()
    s = s.replace(r"\,", "&thinsp;").replace(r"\;", " ").replace(r"\qquad", "&emsp;")
    s = s.replace(r"\quad", "&ensp;")
    s = re.sub(r"\\text\{([^}]*)\}", r"\1", s)
    s = re.sub(r"\\mathcal\{([A-Za-z])\}", r"<i>\1</i>", s)
    s = re.sub(r"\\mathbb\{([A-Za-z0-9]+)\}", lambda m: {
        "Z": "&#x2124;", "F": "&#x1D53D;", "R": "&#x211D;", "N": "&#x2115;"
    }.get(m.group(1), m.group(1)), s)

    # Protect escaped literal underscores before subscript substitution
    s = s.replace(r"\_", "\x00US\x00")
    # Keep \Delta tightly bound to the following symbol so ΔH never splits across lines
    s = re.sub(r"\\Delta\s+", "&Delta;", s)
    replacements = [
        (r"\supseteq", "&supe;"),
        (r"\leftrightarrow", "&harr;"),
        (r"\rightarrow", "&rarr;"),
        (r"\leftarrow", "&larr;"),
        (r"\implies", "&rArr;"),
        (r"\mapsto", "&#x21A6;"),
        (r"\langle", "&lang;"),
        (r"\rangle", "&rang;"),
        (r"\to", "&rarr;"),
        (r"\le", "&le;"),
        (r"\ge", "&ge;"),
        (r"\ne", "&ne;"),
        (r"\approx", "&approx;"),
        (r"\times", "&times;"),
        (r"\cdot", "&middot;"),
        (r"\in", "&isin;"),
        (r"\bmod", " mod "),
        (r"\dots", "&hellip;"),
        (r"\max", "max"),
        (r"\det", "det"),
        (r"\ln", "ln"),
        (r"\chi", "&chi;"),
        (r"\%", "%"),
        (r"\Delta", "&Delta;"),
        (r"\rho", "&rho;"),
        (r"\delta", "&delta;"),
        (r"\sigma", "&sigma;"),
        (r"\tau", "&tau;"),
        (r"\epsilon", "&epsilon;"),
        (r"\alpha", "&alpha;"),
        (r"\mu", "&mu;"),
        (r"\perp", "&perp;"),
        (r"\oplus", "&oplus;"),
        (r"\prod", "&prod;"),
        (r"\sum", "&sum;"),
        (r"\lfloor", "&lfloor;"),
        (r"\rfloor", "&rfloor;"),
        (r"\log_2", "log<sub>2</sub>"),
        (r"\log", "log"),
        (r"\|", "&#x2016;"),
        (r"\sim", "&sim;"),
        (r"\equiv", "&equiv;"),
        (r"\neg", "&not;"),
        (r"\forall", "&forall;"),
        (r"\deg", "deg"),
        (r"\circ", "&#x2218;"),
        (r"\hat{x}", "x&#x0302;"),
        (r"\ll", "&#x226A;"),
        (r"\gg", "&#x226B;"),
        (r"\land", "&and;"),
        (r"\lor", "&or;"),
        (r"\dag", "&dagger;"),
    ]
    for k, v in replacements:
        s = s.replace(k, v)

    for _ in range(3):
        s = re.sub(r"\^\{([^{}]+)\}", r"<sup>\1</sup>", s)
        s = re.sub(r"_\{([^{}]+)\}", r"<sub>\1</sub>", s)
    s = re.sub(r"\^(&[A-Za-z0-9#]+;|[A-Za-z0-9+\-]+)", r"<sup>\1</sup>", s)
    s = re.sub(r"_(&[A-Za-z0-9#]+;|[A-Za-z0-9])", r"<sub>\1</sub>", s)
    s = s.replace("{", "").replace("}", "").replace("\x00US\x00", "_")
    return s


def inline_md(text: str) -> str:
    """Convert inline markdown (code, links, math, bold, italic) safely to HTML."""
    tokens: List[str] = []

    def stash(html_frag: str) -> str:
        idx = len(tokens)
        tokens.append(html_frag)
        return f"\x00T{idx}\x00"

    def emit_code(match: re.Match) -> str:
        raw = match.group(1)
        esc = html.escape(raw)
        # Keep CLI flags and hyphenated identifiers from breaking at '-' across lines
        esc = re.sub(
            r"(?<![A-Za-z0-9])(-+[A-Za-z0-9_=-]+(?:-[A-Za-z0-9_=-]+)*|[A-Z]{2,}-[A-Z0-9-]+)",
            r'<span class="nowrap-tok">\1</span>',
            esc,
        )
        return stash(f"<code>{esc}</code>")

    text = re.sub(r"`([^`]+)`", emit_code, text)
    text = re.sub(
        r"\$([^$]+)\$",
        lambda m: stash(f'<span class="math">{render_math_expr(m.group(1))}</span>'),
        text,
    )
    text = re.sub(
        r"\[([^\]]+)\]\(([^)]+)\)",
        lambda m: stash(
            f'<a href="{html.escape(m.group(2), quote=True)}">{html.escape(m.group(1))}</a>'
        ),
        text,
    )

    text = html.escape(text)
    text = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", text)
    text = re.sub(r"(?<!\*)\*([^*]+)\*(?!\*)", r"<em>\1</em>", text)

    for i, tok in enumerate(tokens):
        text = text.replace(f"\x00T{i}\x00", tok)
    return text


def render_plate(key: str) -> str:
    src, alt, caption = PLATE_FIGURES[key]
    return (
        f'<figure class="plate-figure">\n'
        f'  <img src="{src}" alt="{html.escape(alt, quote=True)}">\n'
        f'  <figcaption>{caption}</figcaption>\n'
        f"</figure>"
    )


def split_md_table_row(row: str) -> List[str]:
    """Split a Markdown table row on unescaped `|` strictly outside code (`...`) and math ($...$)."""
    s = row.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|") and not s.endswith(r"\|"):
        s = s[:-1]
    cells: List[str] = []
    buf: List[str] = []
    in_code = False
    in_math = False
    idx = 0
    while idx < len(s):
        ch = s[idx]
        if ch == "\\" and idx + 1 < len(s) and s[idx + 1] == "|" and not in_code:
            buf.append("|")
            idx += 2
            continue
        if ch == "`" and not in_math:
            in_code = not in_code
            buf.append(ch)
        elif ch == "$" and not in_code:
            in_math = not in_math
            buf.append(ch)
        elif ch == "|" and not in_code and not in_math:
            cells.append("".join(buf).strip())
            buf = []
        else:
            buf.append(ch)
        idx += 1
    cells.append("".join(buf).strip())
    return cells


def parse_table(lines: List[str], start: int) -> Tuple[str, int]:
    rows = []
    i = start
    while i < len(lines) and lines[i].strip().startswith("|"):
        rows.append(lines[i].strip())
        i += 1
    if len(rows) < 2:
        raise ValueError(f"Malformed Markdown table near line {start + 1}")

    headers = split_md_table_row(rows[0])
    aligns = split_md_table_row(rows[1])
    if len(aligns) != len(headers):
        raise ValueError(
            f"Table alignment column mismatch near line {start + 1}: "
            f"{len(aligns)} != {len(headers)}"
        )
    col_cls = []
    for a in aligns:
        if a.startswith(":") and a.endswith(":"):
            col_cls.append("center")
        elif a.endswith(":"):
            col_cls.append("num")
        else:
            col_cls.append("")

    data_rows = rows[2:]
    total_chars = sum(len(r) for r in data_rows)
    header_joined = " ".join(headers)
    classes: List[str] = []
    if "lean 4 proof file" in header_joined.lower():
        classes.append("compact-lean")
    elif len(data_rows) <= 8 and total_chars < 1150:
        classes.append("keep")
    tbl_cls = f' class="{" ".join(classes)}"' if classes else ""
    out = [f"<table{tbl_cls}>", "<thead><tr>"]
    for idx, h in enumerate(headers):
        cls = f' class="{col_cls[idx]}"' if idx < len(col_cls) and col_cls[idx] == "num" else ""
        out.append(f"<th{cls}>{inline_md(h)}</th>")
    out.append("</tr></thead><tbody>")

    nowrap_cols = {
        idx for idx, h in enumerate(headers)
        if h.strip() in ("Wall Time", "T_hot_GPU", "Dups / Inv Errs", "Dups / Inv Errs")
    }

    for r_off, r in enumerate(data_rows, start=2):
        cells = split_md_table_row(r)
        if len(cells) != len(headers):
            raise ValueError(
                f"Table row column mismatch near line {start + r_off + 1}: "
                f"got {len(cells)} cells, expected {len(headers)} ({r[:80]})"
            )
        tr_cls = ""
        joined = " ".join(cells)
        if "**`full_hyperfactored_ipr`**" in joined or "**Joint Code x Analytical" in joined or "**joint code x analytical" in joined.lower():
            tr_cls = ' class="best"'
        out.append(f"<tr{tr_cls}>")
        for idx, c in enumerate(cells):
            cell_classes: List[str] = []
            if idx < len(col_cls) and col_cls[idx] == "num":
                cell_classes.append("num")
            if idx in nowrap_cols and len(c) <= 18:
                cell_classes.append("nowrap")
            cls = f' class="{" ".join(cell_classes)}"' if cell_classes else ""
            out.append(f"<td{cls}>{inline_md(c)}</td>")
        out.append("</tr>")
    out.append("</tbody></table>")
    return "\n".join(out), i


def build_html(md_text: str) -> str:
    lines = md_text.splitlines()
    title = ""
    abstract_paras: List[str] = []
    body_blocks: List[str] = []
    references_items: List[str] = []

    i = 0
    while i < len(lines) and not lines[i].startswith("# "):
        i += 1
    if i < len(lines):
        title = lines[i][2:].strip()
        i += 1

    while i < len(lines) and lines[i].strip().lower() != "## abstract":
        i += 1
    if i < len(lines) and lines[i].strip().lower() == "## abstract":
        i += 1
        cur: List[str] = []
        while i < len(lines) and not lines[i].startswith("## ") and lines[i].strip() != "---":
            if lines[i].strip():
                cur.append(lines[i].strip())
            elif cur:
                abstract_paras.append(" ".join(cur))
                cur = []
            i += 1
        if cur:
            abstract_paras.append(" ".join(cur))

    eq_counter = 0
    in_refs = False

    while i < len(lines):
        line = lines[i]
        s = line.strip()

        if not s or s == "---":
            i += 1
            continue

        # Skip mermaid code block (replaced by Plate II vector SVG)
        if s.startswith("```mermaid"):
            i += 1
            while i < len(lines) and not lines[i].strip().startswith("```"):
                i += 1
            i += 1
            body_blocks.append(render_plate("plate2"))
            continue

        # Fenced code blocks
        if s.startswith("```"):
            i += 1
            code_lines: List[str] = []
            while i < len(lines) and not lines[i].strip().startswith("```"):
                code_lines.append(lines[i])
                i += 1
            i += 1
            body_blocks.append(f"<pre><code>{html.escape(chr(10).join(code_lines))}</code></pre>")
            continue

        # Display math $$...$$
        if s.startswith("$$"):
            eq_counter += 1
            if s.endswith("$$") and len(s) > 4:
                expr = s[2:-2]
                i += 1
            else:
                math_lines = [s[2:]]
                i += 1
                while i < len(lines) and "$$" not in lines[i]:
                    math_lines.append(lines[i])
                    i += 1
                if i < len(lines):
                    math_lines.append(lines[i].replace("$$", ""))
                    i += 1
                expr = " ".join(math_lines)
            rendered_math = render_math_expr(expr)
            if r"\qquad" in expr:
                parts = [p.strip() for p in expr.split(r"\qquad") if p.strip()]
                rendered_math = "<br>".join(render_math_expr(p) for p in parts)
            body_blocks.append(
                f'<div class="math-display">{rendered_math}'
                f'<span class="eq-number">({eq_counter})</span></div>'
            )
            continue

        # Headings
        if s.startswith("## "):
            heading = s[3:].strip()
            if heading.lower() == "references":
                in_refs = True
                i += 1
                continue
            if heading.startswith("5. "):
                body_blocks.append(render_plate("plate3"))
            elif heading.startswith("8. "):
                body_blocks.append(render_plate("plate8"))
            body_blocks.append(f"<h2>{inline_md(heading)}</h2>")
            i += 1
            continue

        if s.startswith("### "):
            heading = s[4:].strip()
            if heading.startswith("3.4 "):
                body_blocks.append(render_plate("plate1"))
            elif heading.startswith("5.3 "):
                body_blocks.append(render_plate("plate4"))
            elif heading.startswith("6.3 "):
                body_blocks.append(render_plate("plate5"))
            elif heading.startswith("6.5 "):
                body_blocks.append(render_plate("plate6"))
            elif heading.startswith("7.3 "):
                body_blocks.append(render_plate("plate7"))
            body_blocks.append(f"<h3>{inline_md(heading)}</h3>")
            i += 1
            continue

        if s.startswith("#### "):
            body_blocks.append(f"<h4>{inline_md(s[5:].strip())}</h4>")
            i += 1
            continue

        # Tables
        if s.startswith("|"):
            tbl, i = parse_table(lines, i)
            if tbl:
                body_blocks.append(tbl)
            continue

        # Ordered lists (including References)
        if re.match(r"^\d+\.\s+", s):
            items: List[str] = []
            while i < len(lines) and re.match(r"^\d+\.\s+", lines[i].strip()):
                item_txt = re.sub(r"^\d+\.\s+", "", lines[i].strip())
                items.append(inline_md(item_txt))
                i += 1
            if in_refs:
                references_items.extend(items)
            else:
                lis = "\n".join(f"  <li>{it}</li>" for it in items)
                body_blocks.append(f"<ol>\n{lis}\n</ol>")
            continue

        # Unordered lists
        if s.startswith("- "):
            items = []
            while i < len(lines) and lines[i].strip().startswith("- "):
                items.append(inline_md(lines[i].strip()[2:]))
                i += 1
            lis = "\n".join(f"  <li>{it}</li>" for it in items)
            body_blocks.append(f"<ul>\n{lis}\n</ul>")
            continue

        # Paragraph
        para_lines = [s]
        i += 1
        while (
            i < len(lines)
            and lines[i].strip()
            and not lines[i].strip().startswith(("#", "|", "- ", "```", "$$", "---"))
            and not re.match(r"^\d+\.\s+", lines[i].strip())
        ):
            para_lines.append(lines[i].strip())
            i += 1
        para = " ".join(para_lines)

        if para.lower().startswith("**hard negative boundary"):
            stripped = re.sub(r"^\*\*[^*]*:\*\*\s*", "", para)
            body_blocks.append(
                f'<aside class="callout-boundary" data-label="hard negative boundary (cryptographic preimage resistance)">'
                f"<p>{inline_md(stripped)}</p></aside>"
            )
        elif para.lower().startswith("**key structural finding"):
            stripped = re.sub(r"^\*\*[^*]*:\*\*\s*", "", para)
            body_blocks.append(
                f'<aside class="callout-insight" data-label="key structural finding">'
                f"<p>{inline_md(stripped)}</p></aside>"
            )
        else:
            body_blocks.append(f"<p>{inline_md(para)}</p>")

    abstract_html = "\n".join(f"    <p>{inline_md(p)}</p>" for p in abstract_paras)
    refs_html = "\n".join(f"    <li>{r}</li>" for r in references_items)
    body_html = "\n\n".join(body_blocks)

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <title>{html.escape(title)}</title>
  <link rel="stylesheet" href="dense_plates_preprint.css">
</head>
<body>

<section class="cover-page" aria-label="Cover page">
  <div class="cover-parchment">
    <div class="cover-frame-outer">
      <div class="cover-frame-inner">
        <div class="cover-header">
          <p class="cover-kicker">aquarius lab &middot; research monograph</p>
          <h1 class="cover-title">hyperfactor-ipr</h1>
          <div class="cover-rule" aria-hidden="true"></div>
          <p class="cover-subtitle">bijective virtual addressing, iterative prehistory repositioning, merlin tunnels, merlin funnels, and reversible hierarchical co-evolution</p>
        </div>

        <div class="cover-artwork-wrap">
          <img class="cover-artwork" src="plates/cover_centerpiece.jpg" alt="architectural geometric engraving of the three-level hyperfactor-ipr heat-map pyramid, bijective feistel braids, concentric prehistory wavefronts, and central octahedral reversible core">
        </div>

        <div class="cover-byline">
          <p class="cover-author">merlin numa</p>
          <p class="cover-org">aquarius lab</p>
        </div>

        <div class="cover-epigraph-block">
          <p class="cover-epigraph">{html.escape(COVER_EPIGRAPH)}</p>
        </div>

        <div class="cover-footer">
          <div class="cover-links">
            <div class="cover-links-row">
              <a href="https://aquariuslab.org/">aquariuslab.org</a>
              <span>&middot;</span>
              <a href="https://github.com/aquariuslab">github.com/aquariuslab</a>
              <span>&middot;</span>
              <a href="https://github.com/colonytech/hyperfactored-ipr">github.com/colonytech/hyperfactored-ipr</a>
            </div>
            <div class="cover-links-row">
              <a href="https://github.com/libdense/hyperfactored-ipr">github.com/libdense/hyperfactored-ipr</a>
              <span>&middot;</span>
              <a href="https://x.com/merlin_numa">@merlin_numa</a>
              <span>&middot;</span>
              <a href="https://x.com/aquariuslab">@aquariuslab</a>
            </div>
          </div>
        </div>
      </div>
    </div>
  </div>
</section>

<article class="preprint">
  <header class="title-banner">
    <p class="kicker">aquarius lab research monograph &middot; v1.0.1</p>
    <h1>{html.escape(title)}</h1>
    <p class="subtitle">c11, cuda, freestanding webassembly, and python systems with lean 4.37.1 proofs for core algebraic invariants</p>
    <p class="authors"><strong>aquarius lab</strong> &middot; <strong>merlin numa</strong> (aquarius lab)</p>
    <nav class="meta-links" aria-label="Publication links">
      <a href="https://aquariuslab.org/">aquariuslab.org</a>
      <a href="https://github.com/aquariuslab">github.com/aquariuslab</a>
      <a href="https://github.com/colonytech/hyperfactored-ipr">github.com/colonytech/hyperfactored-ipr</a>
      <a href="https://github.com/libdense/hyperfactored-ipr">github.com/libdense/hyperfactored-ipr</a>
      <a href="https://x.com/merlin_numa">@merlin_numa</a>
      <a href="https://x.com/aquariuslab">@aquariuslab</a>
      <span>apache-2.0 license &middot; december 2026</span>
    </nav>
  </header>

  <section class="abstract">
    <h2>abstract</h2>
{abstract_html}
    <p class="keywords"><strong>keywords:</strong> hyperfactor-ipr; bijective addressing; weighted sampling without replacement; iterative prehistory repositioning (ipr); merlin tunnels; merlin funnels; lean 4 formal verification; reversible co-evolution.</p>
  </section>

{body_html}

  <section class="references">
    <h2>references</h2>
    <ol>
{refs_html}
    </ol>
  </section>

  <footer class="colophon">
    published by <strong>aquarius lab</strong> (<a href="https://aquariuslab.org/">https://aquariuslab.org/</a> &middot;
    <a href="https://github.com/aquariuslab">https://github.com/aquariuslab</a> &middot;
    <a href="https://x.com/aquariuslab">@aquariuslab</a>) &middot;
    merlin numa (<a href="https://x.com/merlin_numa">@merlin_numa</a>) &middot;
    source &amp; reproducibility archive: <a href="https://github.com/colonytech/hyperfactored-ipr">https://github.com/colonytech/hyperfactored-ipr</a> &middot;
    <a href="https://github.com/libdense/hyperfactored-ipr">https://github.com/libdense/hyperfactored-ipr</a> &middot;
    licensed under the <strong>apache license, version 2.0</strong>.
    reproducible via <code>python3 -B -O paper/build_pdf.py</code> and <code>python3 -B -O scripts/verify_all.py</code>.
  </footer>
</article>
</body>
</html>
"""


def main() -> int:
    if not COVER_ART.exists():
        print(f"ERROR: cover artwork missing at {COVER_ART}", file=sys.stderr)
        return 1

    # 1. Generate all 8 seamlessly integrated Dense-Plates vector SVGs
    rc = subprocess.run([sys.executable, "-B", "-O", str(PLATES_SCRIPT), str(PLATES_DIR)], check=False).returncode
    if rc != 0:
        print("ERROR: failed to generate SVG plates", file=sys.stderr)
        return rc

    # 2. Render self-contained HTML (fail closed on any unrendered LaTeX command)
    md_text = MD_PATH.read_text(encoding="utf-8")
    rendered_html = build_html(md_text)
    raw_tex = re.findall(r"\\[A-Za-z]+", re.sub(r"<pre>.*?</pre>", "", rendered_html, flags=re.S))
    if raw_tex:
        print(f"ERROR: unrendered LaTeX commands in HTML: {raw_tex[:10]}", file=sys.stderr)
        return 1
    HTML_OUT.write_text(rendered_html, encoding="utf-8")
    print(f"Wrote {HTML_OUT}")

    # 3. Render PDF via headless Chromium (fail-closed if missing or stale)
    chrome = shutil.which("chromium") or shutil.which("google-chrome") or shutil.which("chromium-browser")
    if not chrome:
        print("ERROR: chromium/google-chrome not found; cannot render PDF", file=sys.stderr)
        return 1

    tmp_pdf = PAPER_DIR / ".tmp_preprint.pdf"
    if tmp_pdf.exists():
        tmp_pdf.unlink()
    cmd = [
        chrome,
        "--headless",
        "--disable-gpu",
        "--no-sandbox",
        "--no-pdf-header-footer",
        f"--print-to-pdf={tmp_pdf}",
        HTML_OUT.resolve().as_uri(),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=120, check=False)
    if res.returncode != 0 or not tmp_pdf.exists() or tmp_pdf.stat().st_size < 10000:
        print(f"ERROR: Chromium print-to-pdf failed: {res.stderr}", file=sys.stderr)
        return 1
    # 4. Fail-closed validation of rendered PDF before replacing output
    pdfinfo_bin = shutil.which("pdfinfo")
    pdftotext_bin = shutil.which("pdftotext")
    if pdfinfo_bin:
        info_out = subprocess.check_output([pdfinfo_bin, str(tmp_pdf)], text=True)
        m_pages = re.search(r"Pages:\s+(\d+)", info_out)
        if not m_pages or int(m_pages.group(1)) < 10:
            print(f"ERROR: unexpected PDF page count in {tmp_pdf}", file=sys.stderr)
            return 1
    if pdftotext_bin:
        extracted = subprocess.check_output([pdftotext_bin, str(tmp_pdf), "-"], text=True)
        norm = re.sub(r"\s+", " ", extracted)
        if COVER_EPIGRAPH not in norm:
            print("ERROR: cover epigraph missing from rendered PDF text", file=sys.stderr)
            return 1
        if "apache-2.0" not in extracted.lower() or re.search(r"\bM" r"IT\b", extracted):
            print("ERROR: invalid license marker in rendered PDF", file=sys.stderr)
            return 1
        if "\u2014" in extracted:
            print("ERROR: unexpected em dash in rendered PDF", file=sys.stderr)
            return 1
        if "zenodo" in extracted.lower() or "T E C H N I C A L" in extracted or "H Y P E R" in extracted or "A Q U A R I U S" in extracted:
            print("ERROR: forbidden Zenodo or spaced-letter tracking artifact in rendered PDF", file=sys.stderr)
            return 1
    pdf_bytes = tmp_pdf.read_bytes()
    for required_uri in (
        b"https://aquariuslab.org/",
        b"https://github.com/aquariuslab",
        b"https://github.com/colonytech/hyperfactored-ipr",
        b"https://github.com/libdense/hyperfactored-ipr",
        b"https://x.com/merlin_numa",
        b"https://x.com/aquariuslab",
        b"https://www.amazon.com/dp/B0H86L5Y1B",
    ):
        if required_uri not in pdf_bytes:
            print(f"ERROR: missing link annotation {required_uri!r} in PDF", file=sys.stderr)
            return 1

    tmp_pdf.replace(PDF_OUT)
    print(f"Wrote {PDF_OUT} ({PDF_OUT.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
