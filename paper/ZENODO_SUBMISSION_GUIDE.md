# zenodo publication guide

**aquarius lab, merlin numa** | [aquariuslab.org](https://aquariuslab.org/) | [github.com/aquariuslab](https://github.com/aquariuslab) | [github.com/colonytech/hyperfactored-ipr](https://github.com/colonytech/hyperfactored-ipr) | [@merlin_numa](https://x.com/merlin_numa) | [@aquariuslab](https://x.com/aquariuslab)

This repository is preconfigured for archival and doi minting on [zenodo](https://zenodo.org). All required citation metadata, 24 live-verified lean 4.37.1 proof modules, reproducible benchmark suites, and the companion technical monograph are bundled in-tree.

## included publication files

1. [`CITATION.cff`](../CITATION.cff): Standard Citation File Format 1.2.0 metadata parsed by github ("Cite this repository").
2. [`.zenodo.json`](../.zenodo.json): Automatic zenodo ingest metadata (creators, abstract, keywords, apache-2.0 license, version). When both `.zenodo.json` and `CITATION.cff` exist, zenodo prioritizes `.zenodo.json`.
3. [`paper/hyperfactor_ipr_preprint_v1.0.1.pdf`](hyperfactor_ipr_preprint_v1.0.1.pdf) (built from [`paper/HYPERFACTORED_IPR_PREPRINT.md`](HYPERFACTORED_IPR_PREPRINT.md), [`paper/dense_plates_preprint.css`](dense_plates_preprint.css), and [`paper/generate_preprint_plates.py`](generate_preprint_plates.py)): Print-ready dense-plates visual pdf monograph with eight bespoke vector svg technical plates (`plate i` through `plate viii`).
4. [`lean/`](../lean/): Twenty-four standalone pure-kernel lean 4.37.1 proof modules (`339` total theorem/lemma declarations, `0 sorry`, `0 native_decide`, `0` custom axioms).
5. [`receipts/`](../receipts/): Machine-readable verification reports covering the in-repository reproducible benchmark and verification suites.

## publishing workflow (minting a zenodo doi)

### option a: automated github-to-zenodo archive (recommended for software + paper bundle)

1. Confirm all reproducibility checks pass on a clean working tree:
   ```bash
   make clean && make all cuda wasm lean && make test
   python3 -B -O scripts/verify_all.py
   ```
2. Publish the repository publicly and enable it in your zenodo account under **github -> Flip switch ON**.
3. Create a github Release tagged `v1.0.1` (title: `HyperFactored-IPR v1.0.0`).
4. zenodo automatically reads `.zenodo.json`, snapshots the tagged release, and mints both a concept doi (always resolving to the latest version) and a versioned doi (`v1.0.1`).
5. Add the minted zenodo doi to `CITATION.cff` (`doi: "10.5281/zenodo.<id>"`) and `README.md` in a follow-up patch release if desired.

### option b: standalone preprint pdf deposit on zenodo

The pre-rendered dense-plates pdf (`paper/hyperfactor_ipr_preprint_v1.0.1.pdf`) is included and can be rebuilt reproducibly from the primary markdown and vector svg generators with zero external python dependencies:

```bash
python3 -B -O paper/build_pdf.py
```

When uploading the pdf as a separate zenodo `publication/preprint` record:
- **Upload type:** `Publication` -> `Preprint`
- **Creators:** `aquarius lab`; `numa, merlin` (`aquarius lab`)
- **License:** `apache-2.0` (matching the apache-2.0 software archive)
- **Related identifiers:** Link the software archive doi with relation `isSupplementedBy` (`Software`).

## pre-deposit checklist

- [ ] `make clean && make all cuda wasm lean && make test` exits `0` with zero warnings.
- [ ] `python3 -B -O scripts/verify_all.py` exits `0` (`6/6 PASS`, including `24/24` lean 4.37.1 modules).
- [ ] `CITATION.cff` and `.zenodo.json` version strings (`1.0.1`) match the git tag without its `v` prefix (`v1.0.1`), and `.zenodo.json` passes strict json validation (checked automatically by `verify_all.py`).
- [ ] No local filesystem paths, em-dash typography artifacts, or private environment identifiers exist in tracked files (enforced automatically by `verify_all.py`).
