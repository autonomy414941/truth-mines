# Pentagonal Projection-Area Obstruction and Disproof of June Huh's Conjecture 1.7

## Target and External Literature Context

- **Primary target**: June Huh, *Volume polynomials*, `arXiv:2601.13249v4` (June 4, 2026), Conjecture 1.7 (p. 3).
- **Closest prior art and mathematical delta**:
  - D. Huang, J. Huh, M. Michałek, B. Wang, and S. Wang, *Realizations of homology classes and projection areas*, `arXiv:2505.08881v2` (June 14, 2025), Theorem 1.2 proved that for `n = 4`, the closure of 2-dimensional coordinate projection-area vectors of convex bodies in `ℝ⁴` coincides with hollow nonnegative symmetric `4 × 4` matrices having at most one positive eigenvalue. Conjecture 1.7 of `arXiv:2601.13249v4` conjectured that for `n = 5`, every `4 × 4` principal submatrix having at most one positive eigenvalue characterizes 2-dimensional coordinate projection areas of convex bodies `A ⊆ ℝ⁵`.
  - J. Huh, M. Michałek, B. Wang, and J. Xiao, *Correlation inequalities for volume polynomials*, `arXiv:2610.34562v1` (Oct. 25, 2026), Theorem 1.1 established multiset `r`-cover correlation inequalities for volume polynomials. Our counterexample `Q_*` is globally `5 × 5` Lorentzian of signature `(1, 4, 0)`, hence defines a surface nef volume polynomial by `arXiv:2505.08881v2`, Theorem 1.5 and satisfies all multiset `r`-cover correlation inequalities, demonstrating a genuine separation between convex-body coordinate projection areas in `ℝ⁵` and algebraic surface nef volume polynomials.
  - H. C. Jung, Zenodo `doi:10.5281/zenodo.25383905`, `doi:10.5281/zenodo.25404637`, and `doi:10.5281/zenodo.25513012` (Section 5, Open Question 2, p. 8) noted that whether the symmetric 5-cycle ratio can enter `(2, φ²]` was open even for zonoids in `ℝ⁵` (all three notes carry AI-assistance disclosures and are strictly isolated from our proofs). Our universal bound `13 / 5 < φ²` resolves `(13 / 5, φ²]` negatively for all convex bodies (including all zonoids) in `ℝ⁵`.

## Claims in `Statement.lean`

1. `Claim.pentagonal_projection_area_ratio_bound`:
   For every convex body `A ⊆ ℝ⁵` (`IsConvexBody5 A`) with `0 < projArea2 A i j` for all `i ≠ j`, there exists `i : Fin 5` such that
   `projArea2 A i (i + 1) * projArea2 A (i + 2) (i + 4) ≤ (13 / 5) * (projArea2 A i (i + 2) * projArea2 A (i + 1) (i + 4))`.
2. `Claim.huh_conjecture_1_7_false`:
   `¬ HuhConjecture1_7` together with existence of a hollow nonnegative symmetric `5 × 5` real matrix `Q` satisfying `AllFourPrincipalSubmatricesLorentzian5 Q` and `Q ∉ closure {M | IsRealizableProjAreaMatrix5 M}`.

## Module-by-Module Proof Blueprint for `Solution.lean`

### Module 1: `SliceEnvelopes3D.lean` — 3D Full-Width Projection Subadditivity (`13 / 10` Bound)

- **Theorem**: For every compact convex set `B ⊆ [0, 1]³` touching all six faces of `[0, 1]³` (`sInf (π_k '' B) = 0` and `sSup (π_k '' B) = 1` for each axis `k`),
  `area(π_{xz}(B)) ≤ (13 / 10) * (area(π_{xy}(B)) + area(π_{yz}(B)))`.
- **Slice boundary envelopes**:
  - For each `y ∈ [0, 1]`, the slice `B_y = {(x, z) | (x, y, z) ∈ B}` is nonempty, compact, and convex. Define `x⁻(y) = sInf (Prod.fst '' B_y)`, `x⁺(y) = sSup (Prod.fst '' B_y)`, `ℓ_x(y) = x⁺(y) - x⁻(y) ∈ [0, 1]`, and `z⁻(y), z⁺(y), ℓ_z(y) ∈ [0, 1]`.
  - Convexity of `B` implies `x⁺, z⁺` are concave on `[0, 1]` with maximum `1` attained at `a_x, a_z ∈ [0, 1]`, and `x⁻, z⁻` are convex on `[0, 1]` with minimum `0` attained at `b_x, b_z ∈ [0, 1]`. By Tonelli/Fubini on `ℝ × ℝ` (`MeasureTheory.Measure.prod_apply`), `A_x = area(π_{xy}(B)) = ∫ y in (0 : ℝ)..1, ℓ_x(y)` and `A_z = area(π_{yz}(B)) = ∫ y in (0 : ℝ)..1, ℓ_z(y)`.
  - Define forward cumulative width envelopes `W_x(y) = x⁺(min y a_x) - x⁻(min y b_x)` and `W_z(y) = z⁺(min y a_z) - z⁻(min y b_z)`, and backward envelopes `W_x^{bwd}(1 - y) = x⁺(max y a_x) - x⁻(max y b_x)` and `W_z^{bwd}(1 - y)`. Both `W_x` and `W_x^{bwd}` are concave and nondecreasing on `[0, 1]` with `W_x(1) = W_x^{bwd}(1) = 1`, `W_x(y) ≥ y`, and `W_x(y) + W_x^{bwd}(1 - y) = 1 + ℓ_x(y)`.
- **Uniform slab rectangle cover and symmetric integration by parts**:
  - Partition `[0, 1]` uniformly (or refine `{a_x, b_x, a_z, b_z}` by `0 = s_0 < s_1 < ⋯ < s_M = 1`): on `[s_j, s_{j+1}]`, componentwise monotonicity encloses `π_{xz}(B ∩ {s_j ≤ y ≤ s_{j+1}})` in a rectangle `R^{encl}_j` of side lengths `ℓ_x(s_j) + (W_x(s_{j+1}) - W_x(s_j))` and `ℓ_z(s_j) + (W_z(s_{j+1}) - W_z(s_j))` containing both `R_j` and `R_{j+1}`.
  - By `⋃_{j=0}^{M-1} R^{encl}_j = R_0 ∪ ⋃_{j=0}^{M-1} (R^{encl}_j \ R_j)` and `M → ∞`, obtain `area(π_{xz}(B)) ≤ (U_{fwd} + U_{bwd}) / 2`.
  - Writing `e_x(y) = W_x(y) - y` and `ẽ_x(y) = W_x^{bwd}(1 - y) - (1 - y)` (concave, nonnegative, `e_x + ẽ_x = ℓ_x`, `e_x(1) = ẽ_x(0) = 0`), integration by parts cancels all boundary and same-direction cross-terms identically:
    `(U_{fwd} + U_{bwd}) / 2 = A_x + A_z + Q(e_x, ẽ_z) + Q(e_z, ẽ_x)`, where `Q(e, f) = -∫_0^1 e(y) f'(y) dy`.
- **Algebraic `3 / 10` certificate on `Q(e, f)`**:
  - Let `m ∈ [0, 1]` maximize `f`, with `M = f(m) ≤ min(m, 2 J)` (`J = ∫_0^1 f`, `I = ∫_0^1 e`). Splitting `(m, 1)` at `max(m, 1 - 2 I)` gives `Q(e, f) ≤ min(m, 2 J) * ψ_I(m)` where `ψ_a(m) = (1 - m) / 2` if `m ≥ 1 - 2 a` and `2 a - 2 a² / (1 - m)` if `m < 1 - 2 a`.
  - If `u = I + J ≥ 5 / 12`, `ψ_I(m) ≤ (1 - m) / 2` gives `Q(e, f) ≤ m (1 - m) / 2 ≤ 1 / 8 = (3 / 10) * (5 / 12) ≤ (3 / 10) u`.
  - If `0 < u < 5 / 12`, assume WLOG `I ≥ J` by `y ↔ 1 - y` duality; `ψ_I(m) ≤ 2 I (1 - I) - 2 I² m` evaluated at `min(m, 2 J) ≤ 2 J` and `p = I J ≤ u² / 4` yields `Q(e, f) ≤ u * (u - u² / 2 - u³ / 2)`, which is strictly less than `(3 / 10) u` on `[0, 5 / 12]` by the exact Positivstellensatz identity
    `3 / 10 - (u - u² / 2 - u³ / 2) = 109 / 17280 + (31 / 96) * (5 / 12 - u) + (11 / 12) * (5 / 12 - u)² + (1 / 2) * u * (5 / 12 - u)²`.

### Module 2: `PentagonalTelescoping5D.lean` — Proof of `Claim.pentagonal_projection_area_ratio_bound`

- Affine coordinate normalization `Φ(x)_k = (x_k - ℓ_k) / (u_k - ℓ_k)` (`u_k - ℓ_k > 0` since `projArea2 A k j > 0`) maps `A` onto `Ã ⊆ [0, 1]⁵` touching `0` and `1` in every coordinate while leaving every cross-ratio `T_i` invariant.
- Apply Module 1 to `π_{i, i+3, i+1}(Ã) ⊆ [0, 1]³` (`i : Fin 5`) to obtain `a_i ≤ (13 / 10) (b_{i+1} + b_{i+3})`, multiply by `b_{i+2} > 0`, and sum over `Fin 5`: `∑ i, a_i * b_{i+2} ≤ (13 / 5) * ∑ i, b_i * b_{i+4}`, whence some `i : Fin 5` satisfies `a_i * b_{i+2} ≤ (13 / 5) * (b_i * b_{i+4})`.

### Module 3: `ExplicitCounterexample.lean` — Proof of `Claim.huh_conjecture_1_7_false`

- Define `QStar : Matrix (Fin 5) (Fin 5) ℝ` by `QStar i i = 0`, `QStar i (i + 1) = QStar (i + 1) i = 34`, and `QStar i (i + 2) = QStar (i + 2) i = 13`.
- Each `4 × 4` principal submatrix `S_k = QStar.submatrix k.succAbove k.succAbove` is permutation-congruent to the path-ordered matrix `M_4(34, 13)` whose leading principal minors are `(0, -1156, 30056, -1767)` (`charpoly = X⁴ - 3975 X² - 83096 X - 1767`). Exhibiting an explicit rational `3`-dimensional negative-definite subspace `W_k ≤ ℝ⁴` (`∀ v ∈ W_k, v ≠ 0 → dotProduct v (S_k.mulVec v) < 0`) forces at most one positive eigenvalue by dimension intersection (`2 + 3 > 4`), proving `AllFourPrincipalSubmatricesLorentzian5 QStar` without quartic root-finding.
- Every `Q` in the open neighborhood `{Q | ∀ i : Fin 5, |Q i (i + 1) - 34| < 1 / 50 ∧ |Q i (i + 2) - 13| < 1 / 50 ∧ |Q (i + 1) (i + 4) - 13| < 1 / 50 ∧ |Q (i + 2) (i + 4) - 13| < 1 / 50}` of `QStar` has positive off-diagonal entries (when symmetric) and `T_i(Q) ≥ 1102651 / 423801 > 13 / 5` for all `i : Fin 5`, hence cannot satisfy `IsRealizableProjAreaMatrix5 Q` by Module 2. Thus `QStar ∉ closure {M | IsRealizableProjAreaMatrix5 M}` and `¬ HuhConjecture1_7`.
