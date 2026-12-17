# Polynomial-size families of balanced chains

[**Jiachen Ren**](https://orcid.org/0009-0003-6606-5413) · Southwest Petroleum University, China · 2026

[Read the paper (PDF)](https://zenodo.org/records/25281707/files/balanced-chains.pdf?download=1) · [Zenodo DOI 10.5281/zenodo.25281707](https://doi.org/10.5281/zenodo.25281707) · [Download v1.0.0](https://github.com/JiachenRen/balanced-chains/releases/tag/v1.0.0) · [BibTeX](CITATION.bib)

Can a small family of subsets contain, for every balanced signing, a maximal chain whose discrepancy never exceeds one? The paper gives a family of size $O(n^{2+\log_2 56})$. The chain can alternate between two prescribed equal sides.

> [!IMPORTANT]
> **Citation required.** If you use this work in research, a publication, a presentation or software, you must cite **Jiachen Ren** and link the [Zenodo DOI](https://doi.org/10.5281/zenodo.25281707). Use [BibTeX](CITATION.bib) or GitHub’s **Cite this repository** button.

## Reading the proof

[Main theorem](supplement/outputs/balanced-chains/balanced-chains.tex#L82) · [Manuscript source](supplement/outputs/balanced-chains/balanced-chains.tex) · [Supplement guide](supplement/README.md) · [Verification log](supplement/outputs/balanced-chains/verification.txt)

Lean checks the existence, size and alternation statements. The randomized construction, running time and rank corollary are written arguments. The [proof guide](supplement/outputs/balanced-chains/README.md) explains the formal statement and its hypotheses.

## Reproduce the checks

Run the finite checks from the repository root with Python 3.9 or later and assertions enabled. They use the standard library. Compare the results with the [published output](supplement/outputs/balanced-chains/README.md).

```sh
python -B -X utf8 supplement/outputs/balanced-chains/checks.py
```

For the Lean proofs, use Python 3.9 or later, Lean 4.12.0 and a built [Mathlib v4.12.0](https://github.com/leanprover-community/mathlib4/tree/v4.12.0). To prepare Mathlib, run `lake exe cache get` in a checkout of that tag. From the repository root, replace the two paths below with absolute paths to the Lean executable and the Mathlib directory.

```sh
python -B -X utf8 supplement/outputs/balanced-chains/verify.py --lean /path/to/lean --mathlib /path/to/mathlib4
```

The [verification driver](supplement/outputs/balanced-chains/verify.py) compiles the local modules and replays their proofs. Look for the following line in the output.

```text
Kernel replay passed for 585 theorems from 18 local modules.
```

## Verify the archive

The [release](https://github.com/JiachenRen/balanced-chains/releases/tag/v1.0.0) includes the original Zenodo PDF and ZIP. All 26 files in [supplement/](supplement/) retain their archived paths and bytes. GitHub’s generated source archives also include the repository documentation.

Run `python -B scripts/verify.py` from the repository root to download both files from Zenodo, check their SHA-256 digests and compare every ZIP member with the checkout. The script writes no files. For an offline check, place `balanced-chains.pdf` and `balanced-chains-supplement.zip` in one directory and run `python -B scripts/verify.py --from-dir PATH` with that directory.

## Credit and licensing

Jiachen Ren (2026). *Polynomial-size families of balanced chains*. Zenodo, preprint. [https://doi.org/10.5281/zenodo.25281707](https://doi.org/10.5281/zenodo.25281707) · [Citation metadata](CITATION.cff)

The author supplied the main mathematical ideas. AI assisted with proofs, literature review, writing and computational checks.

The author’s text is licensed under [CC BY 4.0](LICENSE-CC-BY). When sharing it, credit Jiachen Ren, link the [source](https://doi.org/10.5281/zenodo.25281707) and [license](https://creativecommons.org/licenses/by/4.0/), and indicate changes. The author’s code is licensed under the [Apache License 2.0](LICENSE). Retain applicable [notices](NOTICE) when redistributing it. Third-party material retains its own terms. The scholarly citation policy leaves the license terms unchanged.
