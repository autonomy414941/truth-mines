# Literature notes

What was read for this directory, and what was not. Everything below was read on 2026-12-03.
[`prior-work.md`](prior-work.md) is the unedited output of `tools/check_prior_art.py`.

For a bounded domain of ℝⁿ, Λ₁ ≤ Λ₂ are the first two buckling eigenvalues and Γ₁ ≤ Γ₂ the first
two eigenvalues of the clamped plate. "Our arithmetic" marks a consequence that we computed and
that the source does not state.

## The bounds that this directory improves

| Source | Statement, as read |
| :--- | :--- |
| Ashbaugh, *Isoperimetric and universal inequalities for eigenvalues*, arXiv:math/0008087v1, (3.61) to (3.64) in the PDF | Payne, Pólya and Weinberger: Λ₂/Λ₁ < 3 in the plane, and < 1 + 4/n in ℝⁿ. Hile and Yeh: Λ₂/Λ₁ ≤ 2.5 in the plane, and ≤ (n² + 8n + 20)/(n + 2)² in ℝⁿ. The value for the disk is 1.796. |
| same, (3.68), (3.69) | Payne, Pólya and Weinberger: Γ₂/Γ₁ ≤ (1 + 4/n)². Hile and Yeh "obtained the bounds 7.103 and 4.792 for dimensions 2 and 3 respectively. In general, these upper bounds are determined as the unique root larger than 1 of the cubic (x − 1)³ = 512x/(n²(n + 2)) (though Hile and Yeh formulated their result in rather different terms)." The values for the ball are 4.3311 (n = 2) and 3.2390 (n = 3). |
| Hile and Yeh, *Inequalities for eigenvalues of the biharmonic operator*, Pacific J. Math. 112 (1984), 115–133, read in a text extracted from the scanned paper and, for pages 124 and 126 to 129, in images of the pages | Theorem 6 (page 129): the bound (m² + 8m + 20)/(m + 2)² for the buckling problem in ℝᵐ, for "a bounded domain in Rᵐ with sufficiently smooth boundary". The abstract and the introduction give 2.5 for m = 2 and 2.12 for m = 3. For the plate, Theorem 3 (page 124): for every σ > 0 the ratio of consecutive eigenvalues is at most 1 + σ + q(σ)M(m), with q(σ) = ((1 + σ)³/σ)^{1/2} and M(m) = (32/3)√(2/3) m⁻¹(m + 2)^{−1/2}. Page 127: "In general a closed form expression for the optimal σ is difficult to attain, since one is required to solve a cubic equation." Page 128 prints the resulting bounds, "estimated" with a calculator and written with ≐: H₂ ≐ 7.103, H₃ ≐ 4.792, H₄ ≐ 3.704, H₅ ≐ 3.081, H₆ ≐ 2.684, H₇ ≐ 2.409, H₈ ≐ 2.210, H₉ ≐ 2.058, H₁₀ ≐ 1.939, H₁₀₀ ≐ 1.081578, H₁₀₀₀ ≐ 1.008015963. |
| Dai, Sun, Zhang, *Counterexamples to the buckling eigenvalue-ratio conjecture in every dimension*, arXiv:2611.13018v2 (29 Nov 2026) | In every dimension d ≥ 2 a domain has a larger ratio Λ₂/Λ₁ than the ball. The introduction says that the later inequalities of Cheng and Yang "do not supersede the Hile–Yeh estimate". Remark 6.1 (i): with S_d the supremum of the ratio, "C_d < S_d ≤ (d² + 8d + 20)/(d + 2)². What is the exact value of S_d?" |
| Dai, Sun, Zhang, *Counterexamples to the vibrating clamped plate eigenvalue ratio conjecture*, arXiv:2611.17606v2 (30 Nov 2026) | The same for Γ₂/Γ₁. It contains no upper bound. |

### The cubic of the survey is the least value of the bound of Hile and Yeh

Our arithmetic. Write F(σ) = 1 + σ + K((1 + σ)³/σ)^{1/2} for the bound of their Theorem 3, with
K = M(m). Then K² = 4c/27 with c = 512/(m²(m + 2)), and

    F′(σ) = 1 − (K/2)(1 + σ)^{1/2} σ^{−3/2} (1 − 2σ).

F tends to infinity at 0 and at infinity, and F′ > 0 for σ ≥ 1/2. For 0 < σ < 1/2 the equation
F′(σ) = 0 says K(1 + σ)^{1/2}(1 − 2σ) = 2σ^{3/2}, that is, 27σ³ = c(1 + σ)(1 − 2σ)². On this
interval the left side increases from 0 and the right side decreases from c to 0, so exactly one
σ solves it, and F is least there. At this σ we have K((1 + σ)³/σ)^{1/2} = 2σ(1 + σ)/(1 − 2σ),
so the least value is x = (1 + σ)/(1 − 2σ) > 1. Then x − 1 = 3σ/(1 − 2σ) and

    (x − 1)³/x = 27σ³/((1 − 2σ)²(1 + σ)) = c.

So the least value of the bound of Hile and Yeh is the root larger than 1 of
(x − 1)³ = 512x/(m²(m + 2)), the cubic of the survey. A test in `test_ratio_bounds.py` compares
the root with the least value of F on a grid, in floating point.

The values printed on their page 128 agree with the root up to 0.001. The largest difference is
at m = 4, where the root is 3.70304 and the printed value is 3.704. The printed values are not
upper bounds of the root: for m = 5 the root is 3.081222 and the printed value is 3.081, and for
m = 1000 the root is 1.008015979 in our floating point and the printed value is 1.008015963.
Theorem 3 of `README.md` compares with the root for every n, and `verify_bounds.py` also
compares with the printed values.

Our floating point value for the ball in ℝ³ is 3.238937, and the survey prints 3.2390.

With Theorem 1 of `README.md`, the question of Remark 6.1 (i) has the partial answer
S_d ≤ 1 + 4(d + 4)²/((d + 2)(√(d(d + 2)) + 2√2)²) for every d ≥ 2, which is smaller than the
bound of Hile and Yeh. For d = 2 the directory `../buckling-plate-eigenvalue-ratio-bounds` gives
the smaller bound 1.982.

## Other inequalities, and what they give for the first two eigenvalues

Read by us:

| Source | Statement, as read | For the first ratio (our arithmetic) |
| :--- | :--- | :--- |
| McHale and Ufuktepe, *Inequalities for the vibrating clamped plate problem*, Turkish J. Math. 25 (2001), 283–298 | The abstract announces improvements of ratio bounds. Theorem 2: (Γ₂ + … + Γₙ₊₁)/Γ₁ ≤ n(1 + 24/n), (4.20), and Σᵢ₌₁ⁿ √Γᵢ₊₁ ≤ (n + 4)√Γ₁, (4.21). Theorem 3: Γₖ₊₁ − Γₖ ≤ (8(n + 2)/(n²k²)) (Σᵢ₌₁ᵏ √Γᵢ)², (5.29), and the implicit bound (5.28) of Hook. | (4.21) and (5.29) with k = 1 give (1 + 4/n)², the bound of Payne, Pólya and Weinberger. (4.20) gives 1 + 24/n. All are weaker than Hile and Yeh. |
| Ufuktepe and McHale, *Inequalities for buckling of a clamped plate*, J. Interdisciplinary Math. 5 (2002), 41–47 | Main theorem: (ν₂ + … + νₙ₊₁)/ν₁ < n + 4. | 1 + 4/n, weaker than Hile and Yeh. |
| Jost, Li-Jost, Wang, Xia, arXiv:0910.2067, Theorem 4.2 (read for the planar directory) | Σᵢ₌₁ⁿ Λᵢ₊₁ + 4(Λ₂ − Λ₁)/(n + 4) ≤ (n + 4)Λ₁. | Exactly (n² + 8n + 20)/(n + 2)², the constant of Hile and Yeh. |

Both papers of McHale and Ufuktepe use the trial functions xᵢu, as this directory does. They
make them orthogonal to the first eigenfunctions by a translation and a rotation of the axes; our
proofs need only the translation. Their inequalities bound sums over several eigenvalues. They do
not state our bounds, and we found in them no use of the inequalities (2), (4), (5) of
`README.md`.

Read by a helper model (Claude Sonnet), not by us. The arithmetic for the first ratio is the
helper's.

| Source | Statement, as reported | For the first ratio |
| :--- | :--- | :--- |
| Cheng, Huang, Wei, arXiv:0906.5192 | Quotes Σ (√Γᵢ₊₁ − √Γ₁) ≤ 4√Γ₁ and Σ (Γᵢ₊₁ − Γ₁) ≤ 24Γ₁ (Ashbaugh; Cheng, Ichikawa, Mametsuka). Corollary 2: Σ (Γᵢ₊₁ − Γ₁)^{1/2} ≤ (8(n + 2)Γ₁)^{1/2}. The helper read part of this in a damaged text. | (1 + 4/n)² and 1 + 24/n. |
| Ilias, Makhoul, arXiv:1001.4863 | Quotes inequalities of Hook, Chen–Qian, Cheng–Yang, and Cheng–Ichikawa–Mametsuka. | For k = 1 all give (1 + 4/n)². |
| Cheng, Yang, arXiv:0908.3745, Theorem 1.1 | Σ (Λₖ₊₁ − Λᵢ)² ≤ (4(n + 4/3)/n²) Σ (Λₖ₊₁ − Λᵢ)Λᵢ. | 1 + 4(n + 4/3)/n², weaker than Hile and Yeh. |
| Cheng, Qi, Wang, Xia, arXiv:1010.2327 | Cites the bounds of Hile and Yeh and of Payne, Pólya and Weinberger. Its main theorem gives for the buckling problem the constant of Cheng and Yang. | The same. |
| Jost, Li-Jost, Wang, Xia, arXiv:0910.2063, Theorem 1.1 | For the buckling problem of order l. | For l = 2: 1 + 4(n + 2)/n², weaker. |
| Araújo Filho, Miranda, Silva, arXiv:2603.05245v2 | Sum inequalities for fourth-order operators in divergence form. | No new bound on Γ₂/Γ₁ and no buckling content. |
| zbMATH 1062.35050, review of Ashbaugh, *On universal inequalities for the low eigenvalues of the buckling problem*, Contemp. Math. 362 (2004) | "Several new universal inequalities for the low eigenvalues of the buckling problem … are derived. It is shown how these naturally extend earlier results of Payne, Pólya, Weinberger and of Hile and Yeh which gave upper bounds for the ratio Λ₂/Λ₁." Citing papers quote from it Σᵢ₌₁ⁿ Λᵢ₊₁ ≤ (n + 4)Λ₁. | 1 + 4/n. |

## Searches

- `tools/check_prior_art.py` with the queries listed in `prior-work.md`: no item on these ratios
  other than the papers above.
- Hexagon (hexagonmath.org). The helper listed all 2377 works of the site through its query
  interface and searched titles and abstracts for buckling, clamped, biharmonic, bi-Laplacian,
  Hile, Payne, Weinberger, universal inequalities and eigenvalue ratio. It found no paper on
  these ratios.
- arXiv, 2024 to 2026, seven queries on buckling, clamped plate, biharmonic and
  Payne–Pólya–Weinberger: about 30 papers, none with a bound on Λ₂/Λ₁ or Γ₂/Γ₁ (helper).
- Semantic Scholar lists one work that cites arXiv:2611.13018, namely arXiv:2611.17606, and none
  that cites the latter (helper).
- OpenAlex, works that cite Hile and Yeh 1984: the 33 works since 2016, titles read; none states
  a constant for the first ratio (helper).
- Web searches for "17/8", "2.125" and √(n(n + 2)) together with the buckling problem: nothing
  (helper).

## Not read

- Ashbaugh, Contemp. Math. 362 (2004), 13–31: the paper itself. We know it through the review and
  through the inequality that others quote from it.
- Cheng, Ichikawa, Mametsuka, Commun. Contemp. Math. 11 (2009) and J. Math. Soc. Japan 62 (2010).
  Known through the inequalities that others quote from them.
- Sun, Math. Notes 93 (2013), 317–323.
- Jin, Pu, Wei, He, *New universal inequalities for eigenvalues of a clamped plate problem*,
  Potential Analysis (2024), doi:10.1007/s11118-024-10122-y: abstract only. It announces
  inequalities between the (k+1)-th eigenvalue and the first k eigenvalues and states no constant
  for Γ₂/Γ₁.
- He, Jin, Rend. Circ. Mat. Palermo (2025), doi:10.1007/s12215-025-01266-w, on the buckling
  problem of arbitrary order: abstract only, read for the planar directory. It states no
  constant for Λ₂/Λ₁. The preprint of Dai, Sun and Zhang is later and gives the constant of Hile
  and Yeh as the known bound.
- Hile and Yeh 1984: the proofs. We read the statements named above and the end of the proof of
  Theorem 3 (pages 126 and 127).

A bound in one of these that is below the bounds of Hile and Yeh would change the comparison in
`README.md`. It would not change the theorems proved here. Our searches found no published
bound below those of Hile and Yeh; they cannot show that none exists. For the plate we have no
statement later than the survey of 2000 that the bound of Hile and Yeh is the best published
one. For the buckling problem the preprint of November 2026 gives the bound of Hile and Yeh as
the known upper bound of S_d and says that the later inequalities of Cheng and Yang do not
supersede it.
