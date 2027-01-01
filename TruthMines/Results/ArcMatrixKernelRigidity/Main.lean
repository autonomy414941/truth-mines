module

public import TruthMines.Core.LinearAlgebra.ArcMatrix.NormalRationalCurves
public import TruthMines.Results.ArcMatrixKernelRigidity.ChowdhuryMatrix
public import TruthMines.Results.ArcMatrixKernelRigidity.CoreBridge
public import TruthMines.Results.ArcMatrixKernelRigidity.FormRelationKernel
public import TruthMines.Results.ArcMatrixKernelRigidity.H4StarFiveRigidity
public import TruthMines.Results.ArcMatrixKernelRigidity.ProjectedNrcObstruction

/-!
# Arc Matrix Kernel Rigidity, H4*(5), and Projected-NRC Obstructions

Root entry point for the `TruthMines.ArcMatrixKernelRigidity` package.

Headline results:
- `all_dim_nrc_gluing` (`nrc_gluing_of_two_projections` in Core `NormalRationalCurves.lean`):
  over any field `K`, for any `k ≥ 4` and `m ≥ k + 2`, if two distinct projections of an `m`-arc
  in `PG(k - 1, K)` lie on normal rational curves, then the arc itself lies on an NRC.
- `universal_chowdhury_double_projection` (`chowdhury_double_projection_to_fan_and_chowdhury` in
  `ChowdhuryMatrix.lean`):
  for any `(m + 2)`-arc in `PG(r + 3, K)` (`m ≥ r + 2`), any left-kernel vector of Chowdhury's
  matrix `M_v^{↑e}` projects along any two distinct points to a left-kernel vector of the
  projected Chowdhury matrix `M_{v₂}^{↑e}` and (when `(2 : K) ≠ 0`, `m = 2r + 3 + e`) into Fan's
  reduced kernel `InFanKernelD v₂ e`, preserving nonzero support on `(r + 3)`-sets containing both
  centers.
- `universal_chowdhury_zero_extension` (`chowdhury_zero_extension` in `ChowdhuryMatrix.lean`):
  any left-kernel vector supported on a subarc of size `≥ r + 1 + e` extends by zero to the full
  left kernel of `M_v^{↑e}`.
- `h4star5_char_three_exact_characterization` (`h4star5_char_three_iff` in
  `H4StarFiveRigidity.lean`) and `h4star5_full_row_rank_outside_char_two_three`
  (`h4star5_full_row_rank_char_ne_two_three` in `H4StarFiveRigidity.lean`):
  over any field of characteristic `3`, an `8`-arc in `PG(4, K)` has a rank-deficient lifted
  Chowdhury matrix `M_v^{↑1}` if and only if it lies on a degree-4 NRC; outside characteristics
  `2` and `3`, `M_v^{↑1}` has full row rank on every `8`-arc.
- `projCurve_char_p_kernel_obstruction` (`projCurve_chowdhury_kernel_nonzero` in
  `ProjectedNrcObstruction.lean`) and `projCurve_all_char_no_nrc_subarc`
  (`projCurve_no_nrc_subarc` in `ProjectedNrcObstruction.lean`):
  over any field of prime characteristic `p`, whenever `2e + 1 ≤ k` and
  `(k - 1) + (p - 1) (2e + 1) ≤ m`, every `m`-arc on the monomial projected NRC
  `v(t) = (1, t, ..., t^{k-2}, t^k)` has a nonzero left-kernel vector in `M_v^{↑e}`, while no
  `(k + 3)`-subarc of `projCurve k t` lies on an NRC in any characteristic.
- `refutation_of_conjecture_D3` (`disproof_of_nrc_defect_stratification_j3` in
  `ProjectedNrcObstruction.lean`):
  unconditional refutation of NRC-defect stratification `D(3)` in `PG(6, GaloisField 3 12)`
  (`k = 7, e = 1, m = 12`, rank-deficient `M_v^{↑1}`, zero `10`-subarcs on an NRC).
- `projected_nrc_mds_slope_barrier_theorem` (`projected_nrc_mds_slope_barrier` and
  `projected_nrc_slope_strictly_inside_open_band` in `ProjectedNrcObstruction.lean`):
  at Fan's parameters, the numerical hypotheses for the monomial projected-arc obstruction
  hold above slope `(2p - 3) / (4p - 5)`. In characteristic three the condition is
  `7k ≥ 3q + 19`, first met at `k = 38` for `q = 81`. The model requires `q + 2` distinct
  affine parameters in the ambient field.
- `formRelation_product_mem_chowdhuryLeftKernel` and
  `formRelation_minor_mem_chowdhuryLeftKernel` (`FormRelationKernel.lean`): over any field, every
  degree-`e` form relation `c` of the points (a Cayley–Bacharach failure to impose independent
  conditions on degree-`e` forms) yields left-kernel vectors of `M_v^{↑e}`: `C ↦ ∏_{j ∈ C} c j`
  for even `e > 0`, and maximal minors of `k - 1` relations for odd `e`.
  `formRelation_eq_zero_of_isArc`: an `m`-arc in `PG(k - 1, K)` with `k ≤ m ≤ e (k - 1) + 1` has no
  such relation, so this mechanism is absent at the `H4*` level `(k, k - 4, 3k - 7)` for `k ≥ 6`
  and one projection below it for `k ≥ 7`.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs TruthMines.Core.LinearAlgebra.ArcMatrix.NormalRationalCurves

namespace TruthMines.ArcMatrixKernelRigidity

/-- Headline entry point: all-dimension (`k ≥ 4`, `m ≥ k + 2`) NRC gluing from two distinct
projections over any field `K`. -/
theorem all_dim_nrc_gluing {K : Type*} [Field K] {m k : ℕ} (hk : 3 ≤ k) (hkm : k + 2 ≤ m)
    {v : Fin (m + 1) → Fin (k + 1) → K} (hv : IsArc v)
    {x₁ x₂ : Fin (m + 1)} (hx : x₁ ≠ x₂)
    (h1 : LiesOnNRC (projectFrom v x₁)) (h2 : LiesOnNRC (projectFrom v x₂)) :
    LiesOnNRC v :=
  nrc_gluing_of_two_projections hk hkm hv hx h1 h2

/-- Headline entry point: universal double-projection of Chowdhury left-kernel vectors into
projected Chowdhury and Fan kernels. -/
theorem universal_chowdhury_double_projection {K : Type*} [Field K]
    {m r e : ℕ} (hmr : r + 2 ≤ m)
    {v : Fin (m + 2) → Fin (r + 4) → K} (hv : IsArc v)
    (x₁ : Fin (m + 2)) (x₂' : Fin (m + 1))
    {y : Finset (Fin (m + 2)) → K} (hy : InChowdhuryLeftKernel v e y) :
    let v₁ := projectFrom v x₁
    let v₂ := projectFrom v₁ x₂'
    let emb : Fin m ↪o Fin (m + 2) := x₂'.succAboveOrderEmb.trans x₁.succAboveOrderEmb
    ∃ y₂ : Finset (Fin m) → K,
      InChowdhuryLeftKernel v₂ e y₂ ∧
      ((2 : K) ≠ 0 → m = 2 * r + 3 + e → InFanKernelD v₂ e y₂) ∧
      ∀ A : Finset (Fin m),
        y₂ A ≠ 0 ↔ y (insert x₁ (insert (x₁.succAbove x₂') (A.map emb.toEmbedding))) ≠ 0 :=
  chowdhury_double_projection_to_fan_and_chowdhury hmr hv x₁ x₂' hy

/-- Headline entry point: universal zero-extension of Chowdhury left-kernel vectors from any
subarc of size `≥ r + 1 + e`. -/
theorem universal_chowdhury_zero_extension {K : Type*} [Field K]
    {m r e : ℕ} {v : Fin m → Fin (r + 2) → K} (hv : IsArc v)
    {Sub : Finset (Fin m)} (hSub : r + 1 + e ≤ Sub.card)
    {y : Finset (Fin m) → K}
    (hsupp : ∀ C, ¬ C ⊆ Sub → y C = 0)
    (hsub_ker : ∀ S U : Finset (Fin m),
      S ⊆ Sub → U ⊆ Sub → S.card = r → U.card = e → Disjoint S U →
      ∑ i ∈ Sub \ S, y (insert i S) * ∏ u ∈ U, detRow v u (insert i S) = 0) :
    InChowdhuryLeftKernel v e y :=
  chowdhury_zero_extension hv hSub hsupp hsub_ker

/-- Headline entry point: exact characteristic-3 equivalence for `H4*(5)` on `8`-arcs in
`PG(4, K)`. -/
theorem h4star5_char_three_exact_characterization {K : Type*} [Field K] [CharP K 3]
    {v : Fin 8 → Fin 5 → K} (hv : IsArc v) :
    (∃ y : Finset (Fin 8) → K,
        (∃ C : Finset (Fin 8), C.card = 4 ∧ y C ≠ 0) ∧
        InChowdhuryLeftKernel v 1 y) ↔
      LiesOnNRC v :=
  h4star5_char_three_iff hv

/-- Headline entry point: unconditional full row rank of `M_v^{↑1}` on every `8`-arc in
`PG(4, K)` outside characteristics `2` and `3`. -/
theorem h4star5_full_row_rank_outside_char_two_three {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {v : Fin 8 → Fin 5 → K} (hv : IsArc v)
    {y : Finset (Fin 8) → K} (hy : InChowdhuryLeftKernel v 1 y) :
    ∀ C : Finset (Fin 8), C.card = 4 → y C = 0 :=
  h4star5_full_row_rank_char_ne_two_three h2 h3 hv hy

/-- Headline entry point: universal characteristic-`p` projected-NRC left-kernel obstruction for
Chowdhury's matrix `M_v^{↑e}`. -/
theorem projCurve_char_p_kernel_obstruction {K : Type*} [Field K] {p m r e : ℕ}
    [Fact p.Prime] [CharP K p]
    (hdle : 2 * e + 1 ≤ r + 2)
    (hm : (r + 1) + (p - 1) * (2 * e + 1) ≤ m)
    {t : Fin m → K} (harc : IsArc (projCurve (r + 2) t)) :
    ∃ y : Finset (Fin m) → K,
      (∃ C : Finset (Fin m), C.card = r + 1 ∧ y C ≠ 0) ∧
      InChowdhuryLeftKernel (projCurve (r + 2) t) e y :=
  projCurve_chowdhury_kernel_nonzero (p := p) hdle hm harc

/-- Headline entry point: all-characteristic non-NRC rigidity of `projCurve k t` at size `k + 3`
for every `k ≥ 4`. -/
theorem projCurve_all_char_no_nrc_subarc {K : Type*} [Field K] {k : ℕ} (hk : 4 ≤ k)
    {t : Fin (k + 3) → K} (harc : IsArc (projCurve k t)) :
    ¬ LiesOnNRC (projCurve k t) :=
  projCurve_no_nrc_subarc hk harc

/-- Headline entry point: unconditional refutation of Conjecture `D(3)` in
`PG(6, GaloisField 3 12)`. -/
theorem refutation_of_conjecture_D3 :
    ∃ v : Fin 12 → Fin 7 → GaloisField 3 12,
      IsArc v ∧
      (∃ y : Finset (Fin 12) → GaloisField 3 12,
        (∃ C : Finset (Fin 12), C.card = 6 ∧ y C ≠ 0) ∧
        InChowdhuryLeftKernel v 1 y) ∧
      ∀ f : Fin 10 ↪ Fin 12, ¬ LiesOnNRC (fun i => v (f i)) :=
  disproof_of_nrc_defect_stratification_j3

/-- Headline entry point: projected-NRC MDS slope barrier `(2p - 3) / (4p - 5)`, strictly between
Fan's slope `(p - 2) / (2p - 3)` and the duality midpoint `1 / 2` for every odd prime `p ≥ 3`. -/
theorem projected_nrc_mds_slope_barrier_theorem {p q k e : ℕ} (hp : 3 ≤ p)
    (he : 2 * k + e = q + 5)
    (hslope : (2 * p - 3) * q + 11 * p - 14 ≤ (4 * p - 5) * k) :
    (2 * e + 1 ≤ k ∧ (k - 1) + (p - 1) * (2 * e + 1) ≤ q + 2) ∧
    ((p - 2) * (4 * p - 5) < (2 * p - 3) * (2 * p - 3) ∧
      2 * (2 * p - 3) < 4 * p - 5) :=
  ⟨projected_nrc_mds_slope_barrier hp he hslope,
   projected_nrc_slope_strictly_inside_open_band hp⟩

end TruthMines.ArcMatrixKernelRigidity
