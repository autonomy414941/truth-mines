# Verification and independent review

Four Claude Opus 5.5 sessions examined the argument or its finite controls. Each worked from its own prompt with file and network tools disabled.

| Material supplied | Outcome |
| --- | --- |
| Visibility statement and construction ideas, with the manuscript withheld | Reconstructed the visibility bound in every dimension using separate chart copies, a smooth periodic mask and quadratic sums uniform in the affine phase. The reconstruction identified the conflict between recovery time and the preservation of old hits if consecutive bands reuse a single copy. |
| Convex-body statement and construction ideas, with the manuscript withheld | Reconstructed the transverse integral and distinct-label argument. The review tested plates thinner than the perturbation, a broad section on a single plane, arbitrarily distant starting coordinates and the use of the least width in the net. It left the polynomial Weyl exponent and the coloring lemma to be checked in the manuscript. |
| Finite probability models, with the manuscript and author implementation withheld | Produced an independent exact enumeration of perturbation tables. The residue-union calculation and the repeated-residue control are the parts retained in `independent.py`. |
| Complete mathematical draft, with the other reviews withheld | Accepted the proof with minor expository revisions. The review checked the polynomial exponent in (2), the strictly positive uniform lower bound in (1), the distinct entries in (4), the order of choices across bands and the transfer from mesh witnesses to actual labels. |

The revised text gives the support depth of the mask, the finite coloring test count and its failure probability, the minimum length needed for (1), the range of potentially successful labels, and the scope of the finite-search specification. In transferring a mesh witness it explicitly bounds the later displacements at the restored label. The literature comparison was checked separately against the primary sources linked in the manuscript. The four accompanying prior-art reports are the unedited search outputs.

The analytical proof establishes the estimates at every scale. The two Python scripts in this directory check finite instances and negative controls. Both use only the standard library and run with optimization enabled.
