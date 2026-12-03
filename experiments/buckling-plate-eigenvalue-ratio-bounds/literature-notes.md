# Literature notes

What was read for this directory, and what was not. Every number below was read in the named
source on 2026-12-03. [`prior-work.md`](prior-work.md) is the unedited output of
`tools/check_prior_art.py`.

## Published bounds

For a bounded domain of ℝⁿ, Λ₁ ≤ Λ₂ are the first two buckling eigenvalues and Γ₁ ≤ Γ₂ the first
two eigenvalues of the clamped plate.

| Source | Statement, as read |
| :--- | :--- |
| Ashbaugh, *Isoperimetric and universal inequalities for eigenvalues*, arXiv:math/0008087v1, (3.61), (3.62) in the PDF | Payne, Pólya and Weinberger (J. Math. and Phys. 35 (1956), 289–298): Λ₂/Λ₁ < 3 in the plane, and < 1 + 4/n in ℝⁿ. |
| same, (3.63), (3.64) | Hile and Yeh: Λ₂/Λ₁ ≤ 2.5 in the plane, and ≤ (n² + 8n + 20)/(n + 2)² in ℝⁿ. The value for the disk is 1.796. |
| same, (3.68), (3.69) and the text around them | Payne, Pólya and Weinberger: Γ₂/Γ₁ ≤ (1 + 4/n)². Hile and Yeh: 7.103 for n = 2 and 4.792 for n = 3, the root larger than 1 of (x − 1)³ = 512x/(n²(n + 2)). The values for the ball are 4.3311 (n = 2) and 3.2390 (n = 3). |
| Hile and Yeh, *Inequalities for eigenvalues of the biharmonic operator*, Pacific J. Math. 112 (1984), 115–133 | The abstract states μ₂ < 7.103 μ₁ in ℝ² and μ₂ < 4.792 μ₁ in ℝ³ for the plate, and ν₂ < 2.5 ν₁ in ℝ² for the buckling problem. Corollary 1 gives 7.103 for the plane. Theorem 6 gives (m² + 8m + 20)/(m + 2)², which is 2.5 for m = 2 and 2.12 for m = 3. Read in a text extracted from the scanned paper. |
| Jost, Li-Jost, Wang, Xia, *Universal bounds for eigenvalues of the polyharmonic operators*, arXiv:0910.2067, Theorem 4.2 | Σᵢ₌₁ⁿ Λᵢ₊₁ + 4(Λ₂ − Λ₁)/(n + 4) ≤ (n + 4)Λ₁. With Λᵢ₊₁ ≥ Λ₂ this gives the constant of Hile and Yeh again, 2.5 for n = 2. |
| same, Theorem 4.1 with l = 2 | Σᵢ₌₂ⁿ⁺¹ Γᵢ + Σᵢ₌₁ⁿ⁻¹ (2i/(i + 3))(Γₙ₊₁₋ᵢ − Γ₁) ≤ (n + 24)Γ₁. For n = 2 and Γ₃ ≥ Γ₂ this gives Γ₂/Γ₁ ≤ 10.6 (our arithmetic), weaker than 7.103. |
| Dai, Sun, Zhang, *Counterexamples to the buckling eigenvalue-ratio conjecture in every dimension*, arXiv:2611.13018v2 (29 Nov 2026) | In every dimension d ≥ 2 a smooth bounded connected domain with holes has a larger ratio Λ₂/Λ₁ than the ball. The introduction says that the later inequalities of Cheng and Yang "do not supersede the Hile–Yeh estimate". Remark 6.1 (i): with S_d the supremum of the ratio, "C_d < S_d ≤ (d² + 8d + 20)/(d + 2)². What is the exact value of S_d?" It quotes the numerical values 1.7964 for the disk and about 1.76 for the square. |
| Dai, Sun, Zhang, *Counterexamples to the vibrating clamped plate eigenvalue ratio conjecture*, arXiv:2611.17606v2 (30 Nov 2026) | The same for Γ₂/Γ₁. It contains no upper bound. |

So in the plane the constants 2.5 and 7.103 of 1984 were the best published upper bounds that we
found, and the first of the two preprints of November 2026 says so for the buckling problem. The
bounds of this directory, 1.982 and 5.002, answer part of its Remark 6.1 (i) for d = 2:
1.7964 < S₂ ≤ 1.982.

The source of the survey has, in a comment that is not part of the printed text, a bound
Γ₂/Γ₁ ≤ (n² + 10n + 32)/(n(n + 2)) with the author's note that he could not prove it. We do not
count it as published.

## Other searches

- OpenAlex, works that cite Hile and Yeh 1984 (33 since 2016), Ashbaugh's paper of 2004 on the low
  eigenvalues of the buckling problem (14), and Cheng, Huang and Wei, arXiv:0906.5192 (16): titles
  read; none states a better constant for the ratio of the first two eigenvalues in the plane.
- Semantic Scholar, works that cite Hile and Yeh 1984: 35 since 2015, read through a summarising
  tool, so the list may be incomplete. The same conclusion.
- This search and the next were run by a helper model (Claude Sonnet); we did not repeat them.
- arXiv API: searches for buckling, clamped plate, biharmonic and bi-Laplacian eigenvalues,
  universal inequalities, and semidefinite or sum-of-squares certificates for eigenvalue
  inequalities, October to December 2026. Found the two preprints above and papers on the first
  eigenvalue (the conjectures of Pólya–Szegő and Rayleigh), no upper bound for the ratios and no
  use of semidefinite programming for them. The API caps the number of results.
- Cheng, Huang, Wei, arXiv:0906.5192 concerns domains in manifolds and has no better planar
  constant. Cheng and Yang, arXiv:0908.3745: abstract read, no statement on Λ₂/Λ₁.

## Abstract read, text not read

- Jin, Pu, Wei, He, *New universal inequalities for eigenvalues of a clamped plate problem*,
  Potential Analysis (2024), doi:10.1007/s11118-024-10122-y. The abstract announces "new universal
  inequalities that are different from those already present in the literature" and says that
  they "reveal the relationship between the (k+1)-th eigenvalue and the first k eigenvalues". It
  states no constant for Γ₂/Γ₁.
- He, Jin, *Universal inequalities for eigenvalues of the buckling problem of arbitrary order on
  domains in an Euclidean space*, Rend. Circ. Mat. Palermo (2025),
  doi:10.1007/s12215-025-01266-w. The abstract says the same of the buckling problem of arbitrary
  order, and states no constant for Λ₂/Λ₁. The preprint of Dai, Sun and Zhang on the buckling
  problem is later than this paper and gives the constant of Hile and Yeh as the known bound.

## Not read

- Ashbaugh, *On universal inequalities for the low eigenvalues of the buckling problem*, Contemp.
  Math. 362 (2004), 13–31. Citing papers quote from it Σᵢ₌₁ⁿ Λᵢ₊₁ ≤ (n + 4)Λ₁, which alone gives
  only Λ₂/Λ₁ ≤ 3 for n = 2.
- Cheng and Yang, *Universal bounds for eigenvalues of a buckling problem*, Comm. Math. Phys.
  (2006). The first preprint of Dai, Sun and Zhang derives from its successor a bound on Λ₂/Λ₁
  that is weaker than that of Hile and Yeh.
- Chakib, Khalil, Sadik, *On numerical resolution of shape optimization bi-Laplacian eigenvalue
  problems*, Math. Comput. Simul. 230 (2025).
- Antunes, *On the buckling eigenvalue problem*, J. Phys. A 44 (2011), the source of the numerical
  values quoted by Dai, Sun and Zhang.

A bound in one of the papers not read in full that improves 2.5 or 7.103 in the plane would
change the comparison in `README.md`. It would not change the bounds proved here. For the plate
we have no statement later than the survey that 7.103 is the best published constant.
