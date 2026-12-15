# Manuscript and formalization blueprint

| File | Role |
|---|---|
| [main.tex](main.tex) | Original manuscript *Local Law and Eigenvector Delocalization for Random Lifts* by Jiaoyang Huang and Ruizhe Xu. The file was renamed from `main(4).tex` with its contents preserved. |
| [main.formalized.tex](main.formalized.tex) | Expanded mathematical blueprint with explicit dependencies, corrections and proof steps. The blueprint is a separate document with its own numbering. |
| [RandomLift-Blueprint.pdf](RandomLift-Blueprint.pdf) | Paginated copy of the blueprint used by the [correspondence table](../CORRESPONDENCE.md). |
| [blueprint.json](blueprint.json) | The 119 labels in reading order, their prerequisites, page numbers, Lean modules and scope notes. The SHA-256 field identifies the blueprint TeX file. |

The [theorem index](../PAPER_ENTRYPOINTS.md) connects the manuscript labels to Lean. The [fidelity review](../FIDELITY_REVIEW.md) describes alternative arguments. For the precise theorem and hypotheses, see [Results.lean](../RandomLift/Paper/Results.lean) and [EXTERNAL_ARGUMENTS.md](../EXTERNAL_ARGUMENTS.md).

## Rebuilding the documents

Run the following commands in this directory with a full TeX Live installation.

```bash
latexmk -pdf main.tex
latexmk -pdf main.formalized.tex
```

The article uses [Ref-Lift.bib](Ref-Lift.bib) and four PNGs. The figures [dyson-equation.png](dyson-equation.png) and [effective-boundary-weights.png](effective-boundary-weights.png) match the manuscript PDF. The images [switching_mechanism.png](switching_mechanism.png) and [Rematching.png](Rematching.png) were extracted from the manuscript PDF to preserve the illustrations in that version. Filenames match the case used by the article.

The article TeX and the PDF used for the figures are different revisions. In the local build, the fourth figure appears lower on page 25. The article resolves all citations and cross-references. Its original line and page spacing warnings remain, and BibTeX warns that `Friedman2008` has both a volume and a number.

The blueprint is self-contained. Rebuilding it produces `main.formalized.pdf`. Its page breaks can vary with the TeX installation. Neither TeX nor a PDF reader is required to build the Lean project.
