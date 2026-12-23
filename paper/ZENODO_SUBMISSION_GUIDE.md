# Zenodo Publication Guide

**Aquarius Lab, Merlin Numa** | [aquariuslab.org](https://aquariuslab.org/) | [github.com/aquariuslab](https://github.com/aquariuslab) | [github.com/colonytech/hyperfactored-ipr](https://github.com/colonytech/hyperfactored-ipr) | [@merlin_numa](https://x.com/merlin_numa) | [@aquariuslab](https://x.com/aquariuslab)

This repository is preconfigured for archival and DOI minting on [Zenodo](https://zenodo.org). All required citation metadata, 24 live-verified Lean 4.37.1 proof modules, reproducible benchmark suites, and the companion technical monograph are bundled in-tree.

## Included Publication Files

1. [`CITATION.cff`](../CITATION.cff): Standard Citation File Format 1.2.0 metadata parsed by GitHub ("Cite this repository").
2. [`.zenodo.json`](../.zenodo.json): Automatic Zenodo ingest metadata (creators, abstract, keywords, Apache-2.0 license, version). Note: when both `.zenodo.json` and `CITATION.cff` exist, Zenodo prioritizes `.zenodo.json`.
3. [`paper/HyperFactored_IPR_Preprint_v1.0.0.pdf`](HyperFactored_IPR_Preprint_v1.0.0.pdf) (built from [`paper/HYPERFACTORED_IPR_PREPRINT.md`](HYPERFACTORED_IPR_PREPRINT.md), [`paper/dense_plates_preprint.css`](dense_plates_preprint.css), and [`paper/generate_preprint_plates.py`](generate_preprint_plates.py)): Print-ready Dense-Plates visual PDF monograph with eight bespoke vector SVG technical plates (`Plate I` through `Plate VIII`).
4. [`lean/`](../lean/): Twenty-four standalone pure-kernel Lean 4.37.1 proof modules (`339` total theorem/lemma declarations, `0 sorry`, `0 native_decide`, `0` custom axioms).
5. [`receipts/`](../receipts/): Machine-readable verification reports covering the in-repository reproducible benchmark and verification suites.

## Publishing Workflow (Minting a Zenodo DOI)

### Option A: Automated GitHub-to-Zenodo Archive (Recommended for Software + Paper Bundle)

1. Confirm all reproducibility checks pass on a clean working tree:
   ```bash
   make clean && make all cuda wasm lean && make test
   python3 -B -O scripts/verify_all.py
   ```
2. Publish the repository publicly and enable it in your Zenodo account under **GitHub -> Flip switch ON**.
3. Create a GitHub Release tagged `v1.0.0` (title: `HyperFactored-IPR v1.0.0`).
4. Zenodo automatically reads `.zenodo.json`, snapshots the tagged release, and mints both a concept DOI (always resolving to the latest version) and a versioned DOI (`v1.0.0`).
5. Add the minted Zenodo DOI to `CITATION.cff` (`doi: "10.5281/zenodo.<id>"`) and `README.md` in a follow-up patch release if desired.

### Option B: Standalone Preprint PDF Deposit on Zenodo

The pre-rendered Dense-Plates PDF (`paper/HyperFactored_IPR_Preprint_v1.0.0.pdf`) is included and can be rebuilt reproducibly from the primary Markdown and vector SVG generators with zero external Python dependencies:

```bash
python3 -B -O paper/build_pdf.py
```

When uploading the PDF as a separate Zenodo `publication/preprint` record:
- **Upload type:** `Publication` -> `Preprint`
- **Creators:** `Aquarius Lab`; `Numa, Merlin` (`Aquarius Lab`)
- **License:** `Apache-2.0` (matching the Apache-2.0 software archive)
- **Related identifiers:** Link the software archive DOI with relation `isSupplementedBy` (`Software`).

## Pre-Deposit Checklist

- [ ] `make clean && make all cuda wasm lean && make test` exits `0` with zero warnings.
- [ ] `python3 -B -O scripts/verify_all.py` exits `0` (`6/6 PASS`, including `24/24` Lean 4.37.1 modules).
- [ ] `CITATION.cff` and `.zenodo.json` version strings (`1.0.0`) match the Git tag without its `v` prefix (`v1.0.0`), and `.zenodo.json` passes strict JSON validation (checked automatically by `verify_all.py`).
- [ ] No local filesystem paths, em-dash typography artifacts, or private environment identifiers exist in tracked files (enforced automatically by `verify_all.py`).
