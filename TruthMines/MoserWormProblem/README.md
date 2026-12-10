# Moser's Worm Problem: Chirality Separation and `SE(2)` Universal Cover Bounds

End-to-end, unconditional Lean 4 formalization of universal covers for unit-length planar curves (Moser's worm problem, 1966) under direct rigid motions `SE(2)` (`DirectCovers`) and full Euclidean isometries `E(2)` (`CongruentCovers`).

## Main Formally Verified Results

* **New `SE(2)` Convex and General Universal Worm-Cover Upper Bound (`symKite_mem_directCovers`, `volume_symKite`, `convexDirectCoverConstant_le_symKite`, `directCoverConstant_le_symKite`)**:
  The mirror-symmetric 4-sided convex kite `symKite` with rational stereographic normal slopes $\sigma \in \{-46/17, 46/17, -11/190, 11/190\}$ and support offsets $(0, 0, 4973/10000, 4973/10000)$ covers every unit-length planar curve $w \in \mathrm{Worms}$ under direct rigid motions `SE(2)` (rotations and translations, no reflections) and has exact Lebesgue area
  $$\mathrm{Area}(\mathrm{symKite}) = \frac{6586486847528767067}{25548294529600000000} \approx 0.257805343519.$$
* **Comparison with Earlier `SE(2)` Covers (`convexDirectCoverConstant_lt_deng_bound`, `convexDirectCoverConstant_lt_pi_div_twelve`, `directCoverConstant_lt_general_record`)**:
  $$\mu_{\mathrm{conv}}^{SE(2)} \le \frac{6586486847528767067}{25548294529600000000} < \frac{11511821678274125}{44639604443512928} \approx 0.257883595112 < \frac{\pi}{12} \approx 0.2617993878,$$
  improving Deng's 2026 triangular cover in both the convex and unrestricted classes. Earlier constructions include the convex sector of area $\pi/12$ and a nonconvex cover of area $0.26007$. [Deng (2026)](https://arxiv.org/abs/2609.04591), [Panraksa and Wichiramala (2021)](https://doi.org/10.1007/s10998-020-00354-x), [Ploymaklam and Wichiramala (2018)](https://epg.science.cmu.ac.th/ejournal/journal-detail.php?id=9538).
* **Failure of Reflection Transfer from `E(2)` to `SE(2)` (`kellerQuad_not_mem_directCovers`, `reflection_transfer_fails_for_kellerQuad`)**:
  Ethan Keller's chiral 4-sided convex `E(2)` cover `kellerQuad` of area $\approx 0.246332$ (`arXiv:2609.21968`) fails to belong to `DirectCovers`: an explicit chiral 3-segment polygonal curve `chiralWorm ∈ Worms` is covered by `kellerQuad` under `E(2)` (via `reflectX`), yet admits no direct rigid-motion placement into `kellerQuad`.

## Architecture

| Module | Contents |
| --- | --- |
| [`Defs.lean`](Defs.lean) | `Plane`, `Worms`, `DirectCovers` (`SE(2)`), `CongruentCovers` (`E(2)`), infimal area constants (`convexDirectCoverConstant`, `directCoverConstant`, `convexCongruentCoverConstant`), `halfplanePolygon`, `reflectX`, and `mirrorSymmetric_directCovers_of_congruentCovers` |
| [`KellerQuadChirality.lean`](KellerQuadChirality.lean) | Explicit chiral polygonal curve `chiralWorm ∈ Worms`, `E(2)` placement into `kellerQuad`, exhaustive orientation exclusion under `SE(2)`, and `kellerQuad_not_mem_directCovers` |
| [`FiniteWitnessAndNormalForm.lean`](FiniteWitnessAndNormalForm.lean) | Support function `suppFun` of half-plane polygons, conic two-ray `escape_criterion`, and polygonal `prefix_length_bound` |
| [`NormalFormReduction.lean`](NormalFormReduction.lean) | Compactness/Arzelà–Ascoli discretization of arbitrary `1`-Lipschitz curves, convex-hull bounding-box alignment, and unconditional `normal_form_contact_reduction` onto a finite contact lattice |
| [`SymmetricKiteData.lean`](SymmetricKiteData.lean) | Zero-Mathlib pure-kernel `BinTrie` structures, `symKite` contact/orientation/Farkas-row tries (123 directions, 86 orientations, 421 primitive integer rows), and `checkTree` branch-and-partition evaluator |
| [`SymmetricKiteEvaluator.lean`](SymmetricKiteEvaluator.lean) | Soundness of `symKiteContactTrie`, `symKiteSpecTrie`, `symKiteRowTrie`, and `checkTree_sound`, culminating in `symKite_congruentCovers_of_root_branches` |
| [`SymmetricKite*Certs.lean`](SymmetricKiteUpperWestCerts.lean) (7 modules) | Pure-kernel `rfl`-verified sparse Farkas branch-and-partition certificate subtrees (3,367 leaves total across upper west/central/east and lower far-west-south/far-west-north/central/east regions) |
| [`DirectCoverBound.lean`](DirectCoverBound.lean) | Assembly of root certificate branches, compactness/unit-segment/`reflectX` proofs, exact Lebesgue integration `volume_symKite`, and strict improvements over prior `SE(2)` bounds |
| [`Questions.lean`](Questions.lean) | `#frontier` registrations of the four settled theorems/refutations and two open frontier questions on `SE(2)` vs. `E(2)` convex universal worm covers |
