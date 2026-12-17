# Polynomial-size families of balanced chains

Jiachen Ren · Southwest Petroleum University, China

[ORCID](https://orcid.org/0009-0003-6606-5413)

From the extracted root, run the following command three times to typeset the article and resolve its cross-references.

    pdflatex -halt-on-error outputs/balanced-chains/balanced-chains.tex

In the arXiv source, compile the top-level TeX file instead. The other files are in anc/. See outputs/balanced-chains/README.md for the proof map, exact assumptions and finite diagnostics. With Python 3.9 or later, Lean 4.12.0 and its built mathlib4 release, run from the supplement root or the arXiv anc/ directory.

    python -B -X utf8 outputs/balanced-chains/verify.py --lean /path/to/lean --mathlib /path/to/mathlib4
    python -B -X utf8 outputs/balanced-chains/checks.py

The author's text is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The author's Lean sources and other code are licensed under the [Apache License 2.0](LICENSE). Third-party material retains its original notices and terms.
