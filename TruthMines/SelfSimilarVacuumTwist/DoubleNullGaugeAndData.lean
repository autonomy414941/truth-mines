import TruthMines.SelfSimilarVacuumTwist.VDNSeedModel

/-!
# Global Cartesian `v`-Shift Self-Similar Double-Null Gauge, Fefferman–Graham Cone Data, and Non-Perturbative Boundary Consequences

This module formalizes the global Cartesian `SO(3)` / null-frame representation of
Shlapentokh-Rothman's `v`-shift self-similar double-null gauge (*Commun. Math. Phys.* **401**(2)
(2023), 2269–2325, eq. (41), Remark 2.1, Definition 4.3, Theorem 6.3, Corollary 6.1, Appendix A
Theorem A.1; `arXiv:2205.11715v2`) across the entire closed self-similar double cone
`SelfSimilarDoubleCone = {x ∈ ℝ⁴ : r > 0, -r ≤ t ≤ r}` without spherical-coordinate pole
singularities:

1. **Global Null Covectors and `SO(3)` Sphere Tangent Frame**:
   Defines `duCovec`, `dvCovec`, the three `SO(3)` rotation generators `so3Gen k` (`k : Fin 3`),
   and the three smooth tangential sphere projectors `sphereProjVec i` (`i : Fin 3`), proving exact
   pointwise vector decomposition and `4 × 4` symmetric matrix reconstruction in terms of the
   double-null / `SO(3)` frame contractions.
2. **Exact Finite-`ε` `v`-Shift Double-Null Vacuum Model and Fefferman–Graham Cone Predicates**:
   Defines `IsVShiftDoubleNullVacuumMetric`, `HasIncomingFGQuadrupoleData`, and
   `HasOutgoingFGGeometry` (`g(K, K) = 0` along `OutgoingNullCone`), together with explicit
   Minkowski non-vacuity witnesses and non-vanishing (`= 6`) of the incoming quadrupole shear datum
   at `![-1, 1, 0, 0] ∈ IncomingNullCone` for all `ε ≠ 0`.
3. **Non-Perturbative Outgoing Untwisted Equivalence and Quadratic Shift Control**:
   Proves directly from the outgoing eikonal condition `(du)^T g⁻¹ (du) = 0` and spatial
   positive-definiteness of `IsLorentzianSignature4` that `g(L_+, L_+) ≥ 0` everywhere on
   `SelfSimilarDoubleCone`, that `HasOutgoingFGGeometry g` (`g(K, K)|_{t = +r} = 0`) is
   non-perturbatively equivalent to full 3+1D vanishing of the outgoing shift
   `∀ i : Fin 3, g(L_+, P_i)|_{t = +r} = 0` (without any axisymmetry assumption), and that
   `0 ≤ g(L_+, L_+) ≤ 8 * ∑ i, g(L_+, P_i)^2` whenever `|g - η| ≤ 1 / 16`.
4. **Exact Homothetic Self-Similarity and Linearized Ricci Annihilation of `fgVDNLinearWave`**:
   Proves `lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec fgVDNLinearWave = 2 • fgVDNLinearWave`
   and `linearizedRicciWithin SelfSimilarDoubleCone fgVDNLinearWave = 0` everywhere on
   `SelfSimilarDoubleCone` (including both boundary null cones).
-/

set_option autoImplicit false

open scoped Topology
open MeasureTheory Filter

namespace TruthMines.SelfSimilarVacuumTwist

noncomputable section

/-! ## Part 1: Global Null Covectors and `SO(3)` Sphere Tangent Frame -/

@[simp] theorem fin3_succ_zero : (0 : Fin 3).succ = (1 : Fin 4) := rfl
@[simp] theorem fin3_succ_one : (1 : Fin 3).succ = (2 : Fin 4) := rfl
@[simp] theorem fin3_succ_two : (2 : Fin 3).succ = (3 : Fin 4) := rfl

@[simp] theorem fin3_mk_zero (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
@[simp] theorem fin3_mk_one (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
@[simp] theorem fin3_mk_two (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl

@[simp] theorem fin4_mk_zero (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
@[simp] theorem fin4_mk_one (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
@[simp] theorem fin4_mk_two (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
@[simp] theorem fin4_mk_three (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl

@[simp] theorem incomingNullGen_zero (x : Spacetime4) : incomingNullGen x 0 = 1 := rfl
@[simp] theorem incomingNullGen_one (x : Spacetime4) :
    incomingNullGen x 1 = -x 1 / spatialRadius x := rfl
@[simp] theorem incomingNullGen_two (x : Spacetime4) :
    incomingNullGen x 2 = -x 2 / spatialRadius x := rfl
@[simp] theorem incomingNullGen_three (x : Spacetime4) :
    incomingNullGen x 3 = -x 3 / spatialRadius x := rfl

@[simp] theorem outgoingNullGen_zero (x : Spacetime4) : outgoingNullGen x 0 = 1 := rfl
@[simp] theorem outgoingNullGen_one (x : Spacetime4) :
    outgoingNullGen x 1 = x 1 / spatialRadius x := rfl
@[simp] theorem outgoingNullGen_two (x : Spacetime4) :
    outgoingNullGen x 2 = x 2 / spatialRadius x := rfl
@[simp] theorem outgoingNullGen_three (x : Spacetime4) :
    outgoingNullGen x 3 = x 3 / spatialRadius x := rfl

/-- Outgoing null coordinate covector `du(x) = ½ (dt - (x_i / r) dx_i)` on `ℝ⁴ \ {r = 0}`. -/
noncomputable def duCovec (x : Spacetime4) : Spacetime4 :=
  fin4Select (1 / 2 : ℝ)
    (-x 1 / (2 * spatialRadius x))
    (-x 2 / (2 * spatialRadius x))
    (-x 3 / (2 * spatialRadius x))

/-- Incoming null coordinate covector `dv(x) = ½ (dt + (x_i / r) dx_i)` on `ℝ⁴ \ {r = 0}`. -/
noncomputable def dvCovec (x : Spacetime4) : Spacetime4 :=
  fin4Select (1 / 2 : ℝ)
    (x 1 / (2 * spatialRadius x))
    (x 2 / (2 * spatialRadius x))
    (x 3 / (2 * spatialRadius x))

/-- The three global `SO(3)` rotation Killing vector fields `Ω_k` (`k : Fin 3`) spanning `T_ω S²`
everywhere on `ℝ⁴ \ {r = 0}` without pole singularities:
- `so3Gen 0 x = (0, 0, -x₃, x₂)` (`x₂ ∂₃ - x₃ ∂₂`),
- `so3Gen 1 x = (0, x₃, 0, -x₁)` (`x₃ ∂₁ - x₁ ∂₃`),
- `so3Gen 2 x = (0, -x₂, x₁, 0)` (`x₁ ∂₂ - x₂ ∂₁ = azimuthalKillingVec x`). -/
def so3Gen (k : Fin 3) (x : Spacetime4) : Spacetime4 :=
  match k.val with
  | 0 => fin4Select 0 0 (-x 3) (x 2)
  | 1 => fin4Select 0 (x 3) 0 (-x 1)
  | _ => fin4Select 0 (-x 2) (x 1) 0

@[simp] theorem so3Gen_zero_apply (x : Spacetime4) :
    so3Gen 0 x = fin4Select 0 0 (-x 3) (x 2) := rfl
@[simp] theorem so3Gen_one_apply (x : Spacetime4) :
    so3Gen 1 x = fin4Select 0 (x 3) 0 (-x 1) := rfl
@[simp] theorem so3Gen_two_apply (x : Spacetime4) :
    so3Gen 2 x = fin4Select 0 (-x 2) (x 1) 0 := rfl

/-- Smooth tangential sphere projection `P_i(x)` (`i : Fin 3`) of the spatial basis vector
`∂_{i+1}` onto `T_ω S² = {Y ∈ ℝ⁴ : Y₀ = 0, x · Y = 0}`:
`(P_i(x))_0 = 0` and `(P_i(x))_{j+1} = δ_{ij} - x_{i+1} x_{j+1} / r²`. -/
noncomputable def sphereProjVec (i : Fin 3) (x : Spacetime4) : Spacetime4 :=
  fun μ =>
    if μ = 0 then 0
    else (if μ = i.succ then (1 : ℝ) else 0) - (x i.succ * x μ) / spatialRadiusSq x

/-- Predicate that a 4-vector `Y` is purely spatial and tangent to the sphere of radius `r(x)`. -/
def IsSphereTangentVec (x Y : Spacetime4) : Prop :=
  Y 0 = 0 ∧ x 1 * Y 1 + x 2 * Y 2 + x 3 * Y 3 = 0

theorem so3Gen_two_eq_azimuthalKillingVec (x : Spacetime4) :
    so3Gen 2 x = azimuthalKillingVec x := by
  ext μ
  fin_cases μ <;> rfl

theorem isSphereTangentVec_so3Gen (k : Fin 3) (x : Spacetime4) :
    IsSphereTangentVec x (so3Gen k x) := by
  fin_cases k <;> simp [IsSphereTangentVec] <;> ring

@[simp] theorem sphereProjVec_zero (i : Fin 3) (x : Spacetime4) :
    sphereProjVec i x 0 = 0 := by
  simp [sphereProjVec]

theorem sphereProjVec_succ (i j : Fin 3) (x : Spacetime4) :
    sphereProjVec i x j.succ =
      (if j = i then (1 : ℝ) else 0) - (x i.succ * x j.succ) / spatialRadiusSq x := by
  simp [sphereProjVec, Fin.succ_ne_zero, Fin.succ_inj]

theorem isSphereTangentVec_sphereProjVec (i : Fin 3) {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) :
    IsSphereTangentVec x (sphereProjVec i x) := by
  have hr2_ne : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := ne_of_gt hx
  refine ⟨sphereProjVec_zero i x, ?_⟩
  fin_cases i <;>
    (simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two, sphereProjVec, spatialRadiusSq,
       Fin.isValue, fin3_succ_zero, fin3_succ_one, fin3_succ_two, Fin.reduceEq, ↓reduceIte]
     field_simp [hr2_ne]
     ring)

theorem isSphereTangentVec_add {x Y₁ Y₂ : Spacetime4}
    (h₁ : IsSphereTangentVec x Y₁) (h₂ : IsSphereTangentVec x Y₂) :
    IsSphereTangentVec x (Y₁ + Y₂) := by
  refine ⟨by simp [h₁.1, h₂.1], ?_⟩
  simp only [Pi.add_apply]
  linarith [h₁.2, h₂.2]

theorem isSphereTangentVec_smul {x Y : Spacetime4} (c : ℝ)
    (hY : IsSphereTangentVec x Y) :
    IsSphereTangentVec x (c • Y) := by
  refine ⟨by simp [hY.1], ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c * hY.2

theorem isSphereTangentVec_fin3_sum {x : Spacetime4} {F : Fin 3 → Spacetime4}
    (hF : ∀ i : Fin 3, IsSphereTangentVec x (F i)) :
    IsSphereTangentVec x (∑ i : Fin 3, F i) := by
  rw [Fin.sum_univ_three]
  exact isSphereTangentVec_add (isSphereTangentVec_add (hF 0) (hF 1)) (hF 2)

theorem sphereProjVec_eq_cross_so3Gen (i : Fin 3) {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) :
    sphereProjVec i x =
      match i.val with
      | 0 => (-x 2 / spatialRadiusSq x) • so3Gen 2 x +
          (x 3 / spatialRadiusSq x) • so3Gen 1 x
      | 1 => (-x 3 / spatialRadiusSq x) • so3Gen 0 x +
          (x 1 / spatialRadiusSq x) • so3Gen 2 x
      | _ => (-x 1 / spatialRadiusSq x) • so3Gen 1 x +
          (x 2 / spatialRadiusSq x) • so3Gen 0 x := by
  have hr2_ne : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := ne_of_gt hx
  ext μ
  fin_cases i <;> fin_cases μ <;>
    (simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two,
       fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
       sphereProjVec, spatialRadiusSq,
       so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
       Pi.add_apply, Pi.smul_apply, smul_eq_mul,
       fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin3_succ_zero, fin3_succ_one, fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
     try field_simp [hr2_ne]
     try ring)

theorem spatial_sphereTangent_eq_sum_sphereProjVec {x Y : Spacetime4}
    (hx : x ∈ SpatialNonzero) (hY : IsSphereTangentVec x Y) :
    Y = ∑ i : Fin 3, Y i.succ • sphereProjVec i x := by
  have hr2_ne : spatialRadiusSq x ≠ 0 := ne_of_gt hx
  rcases hY with ⟨hY0, hYx⟩
  ext μ
  fin_cases μ
  · simp [hY0]
  · simp only [fin4_mk_one, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sphereProjVec, Fin.isValue, fin3_succ_zero, fin3_succ_one, fin3_succ_two,
      Fin.reduceEq, ↓reduceIte]
    field_simp [hr2_ne]
    linear_combination x 1 * hYx
  · simp only [fin4_mk_two, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sphereProjVec, Fin.isValue, fin3_succ_zero, fin3_succ_one, fin3_succ_two,
      Fin.reduceEq, ↓reduceIte]
    field_simp [hr2_ne]
    linear_combination x 2 * hYx
  · simp only [fin4_mk_three, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sphereProjVec, Fin.isValue, fin3_succ_zero, fin3_succ_one, fin3_succ_two,
      Fin.reduceEq, ↓reduceIte]
    field_simp [hr2_ne]
    linear_combination x 3 * hYx

theorem duCovec_dot_incomingNullGen {x : Spacetime4} (hx : x ∈ SpatialNonzero) :
    dotProduct (duCovec x) (incomingNullGen x) = 1 := by
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  have hr_sq : spatialRadius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
    Real.sq_sqrt (le_of_lt hx)
  simp only [dotProduct, Fin.sum_univ_four, duCovec,
    fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
    incomingNullGen_zero, incomingNullGen_one, incomingNullGen_two, incomingNullGen_three]
  field_simp [hr_ne]
  linarith [hr_sq]

theorem duCovec_dot_outgoingNullGen {x : Spacetime4} (hx : x ∈ SpatialNonzero) :
    dotProduct (duCovec x) (outgoingNullGen x) = 0 := by
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  have hr_sq : spatialRadius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
    Real.sq_sqrt (le_of_lt hx)
  simp only [dotProduct, Fin.sum_univ_four, duCovec,
    fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
    outgoingNullGen_zero, outgoingNullGen_one, outgoingNullGen_two, outgoingNullGen_three]
  field_simp [hr_ne]
  linarith [hr_sq]

theorem dvCovec_dot_incomingNullGen {x : Spacetime4} (hx : x ∈ SpatialNonzero) :
    dotProduct (dvCovec x) (incomingNullGen x) = 0 := by
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  have hr_sq : spatialRadius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
    Real.sq_sqrt (le_of_lt hx)
  simp only [dotProduct, Fin.sum_univ_four, dvCovec,
    fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
    incomingNullGen_zero, incomingNullGen_one, incomingNullGen_two, incomingNullGen_three]
  field_simp [hr_ne]
  linarith [hr_sq]

theorem dvCovec_dot_outgoingNullGen {x : Spacetime4} (hx : x ∈ SpatialNonzero) :
    dotProduct (dvCovec x) (outgoingNullGen x) = 1 := by
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  have hr_sq : spatialRadius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
    Real.sq_sqrt (le_of_lt hx)
  simp only [dotProduct, Fin.sum_univ_four, dvCovec,
    fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
    outgoingNullGen_zero, outgoingNullGen_one, outgoingNullGen_two, outgoingNullGen_three]
  field_simp [hr_ne]
  linarith [hr_sq]

theorem duCovec_dot_of_isSphereTangentVec {x Y : Spacetime4}
    (hY : IsSphereTangentVec x Y) :
    dotProduct (duCovec x) Y = 0 := by
  rcases hY with ⟨hY0, hYx⟩
  simp only [dotProduct, Fin.sum_univ_four, duCovec, hY0,
    fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  have hrew : (-x 1 / (2 * spatialRadius x)) * Y 1 +
      (-x 2 / (2 * spatialRadius x)) * Y 2 +
      (-x 3 / (2 * spatialRadius x)) * Y 3 =
      -(x 1 * Y 1 + x 2 * Y 2 + x 3 * Y 3) / (2 * spatialRadius x) := by ring
  rw [mul_zero, zero_add, hrew, hYx, neg_zero, zero_div]

theorem dvCovec_dot_of_isSphereTangentVec {x Y : Spacetime4}
    (hY : IsSphereTangentVec x Y) :
    dotProduct (dvCovec x) Y = 0 := by
  rcases hY with ⟨hY0, hYx⟩
  simp only [dotProduct, Fin.sum_univ_four, dvCovec, hY0,
    fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  have hrew : (x 1 / (2 * spatialRadius x)) * Y 1 +
      (x 2 / (2 * spatialRadius x)) * Y 2 +
      (x 3 / (2 * spatialRadius x)) * Y 3 =
      (x 1 * Y 1 + x 2 * Y 2 + x 3 * Y 3) / (2 * spatialRadius x) := by ring
  rw [mul_zero, zero_add, hrew, hYx, zero_div]

/-- Exact global decomposition of any 4-vector `V ∈ ℝ⁴` at `x ∈ SpatialNonzero` along
`(incomingNullGen x, outgoingNullGen x, sphereProjVec 0 x, sphereProjVec 1 x, sphereProjVec 2 x)`. -/
theorem spacetime4_eq_null_sphereProj_decomp {x : Spacetime4} (hx : x ∈ SpatialNonzero)
    (V : Spacetime4) :
    V = (dotProduct (duCovec x) V) • incomingNullGen x +
        (dotProduct (dvCovec x) V) • outgoingNullGen x +
        ∑ i : Fin 3, V i.succ • sphereProjVec i x := by
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  have hr2_ne : spatialRadiusSq x ≠ 0 := ne_of_gt hx
  have hr_sq : spatialRadius x ^ 2 = spatialRadiusSq x := Real.sq_sqrt (le_of_lt hx)
  ext μ
  fin_cases μ
  · simp [dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, duCovec, dvCovec]
    ring
  · simp only [fin4_mk_one, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, duCovec, dvCovec, sphereProjVec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      incomingNullGen_one, outgoingNullGen_one,
      Fin.isValue, fin3_succ_zero, fin3_succ_one, fin3_succ_two, Fin.reduceEq, ↓reduceIte]
    field_simp [hr_ne, hr2_ne]
    rw [hr_sq]; ring
  · simp only [fin4_mk_two, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, duCovec, dvCovec, sphereProjVec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      incomingNullGen_two, outgoingNullGen_two,
      Fin.isValue, fin3_succ_zero, fin3_succ_one, fin3_succ_two, Fin.reduceEq, ↓reduceIte]
    field_simp [hr_ne, hr2_ne]
    rw [hr_sq]; ring
  · simp only [fin4_mk_three, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, duCovec, dvCovec, sphereProjVec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      incomingNullGen_three, outgoingNullGen_three,
      Fin.isValue, fin3_succ_zero, fin3_succ_one, fin3_succ_two, Fin.reduceEq, ↓reduceIte]
    field_simp [hr_ne, hr2_ne]
    rw [hr_sq]; ring

theorem bilinearEval_eq_dotProduct_mulVec (M : MetricTensor4) (v w : Spacetime4) :
    bilinearEval M v w = dotProduct v (M.mulVec w) := by
  simp only [bilinearEval, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

theorem bilinearEval_symm {M : MetricTensor4} (hM : M.IsSymm) (v w : Spacetime4) :
    bilinearEval M v w = bilinearEval M w v := by
  unfold bilinearEval
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
  rw [hM.apply μ ν]
  ring

theorem bilinearEval_add_left (M : MetricTensor4) (v₁ v₂ w : Spacetime4) :
    bilinearEval M (v₁ + v₂) w = bilinearEval M v₁ w + bilinearEval M v₂ w := by
  simp only [bilinearEval, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem bilinearEval_add_right (M : MetricTensor4) (v w₁ w₂ : Spacetime4) :
    bilinearEval M v (w₁ + w₂) = bilinearEval M v w₁ + bilinearEval M v w₂ := by
  simp only [bilinearEval, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem bilinearEval_smul_left (M : MetricTensor4) (c : ℝ) (v w : Spacetime4) :
    bilinearEval M (c • v) w = c * bilinearEval M v w := by
  simp only [bilinearEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem bilinearEval_smul_right (M : MetricTensor4) (c : ℝ) (v w : Spacetime4) :
    bilinearEval M v (c • w) = c * bilinearEval M v w := by
  simp only [bilinearEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

@[simp] theorem bilinearEval_zero_left (M : MetricTensor4) (w : Spacetime4) :
    bilinearEval M 0 w = 0 := by
  simp [bilinearEval]

@[simp] theorem bilinearEval_zero_right (M : MetricTensor4) (v : Spacetime4) :
    bilinearEval M v 0 = 0 := by
  simp [bilinearEval]

theorem bilinearEval_fin3_sum_left (M : MetricTensor4) (V : Fin 3 → Spacetime4)
    (w : Spacetime4) :
    bilinearEval M (∑ i : Fin 3, V i) w = ∑ i : Fin 3, bilinearEval M (V i) w := by
  simp only [Fin.sum_univ_three, bilinearEval_add_left]

theorem bilinearEval_fin3_sum_right (M : MetricTensor4) (v : Spacetime4)
    (W : Fin 3 → Spacetime4) :
    bilinearEval M v (∑ i : Fin 3, W i) = ∑ i : Fin 3, bilinearEval M v (W i) := by
  simp only [Fin.sum_univ_three, bilinearEval_add_right]

/-- Exact reconstruction of `bilinearEval M u v` for any symmetric `4 × 4` matrix satisfying
`M(L_-, L_-) = 0` and `∀ i, M(L_-, P_i) = 0` from its `(L_-, L_+, P_i)` frame contractions. -/
theorem bilinearEval_eq_null_sphereProj_frame {x : Spacetime4} (hx : x ∈ SpatialNonzero)
    {M : MetricTensor4} (hSymm : M.IsSymm)
    (hLL : bilinearEval M (incomingNullGen x) (incomingNullGen x) = 0)
    (hLP : ∀ i : Fin 3, bilinearEval M (incomingNullGen x) (sphereProjVec i x) = 0)
    (u v : Spacetime4) :
    bilinearEval M u v =
      (dotProduct (duCovec x) u * dotProduct (dvCovec x) v +
        dotProduct (dvCovec x) u * dotProduct (duCovec x) v) *
        bilinearEval M (incomingNullGen x) (outgoingNullGen x) +
      (dotProduct (dvCovec x) u * dotProduct (dvCovec x) v) *
        bilinearEval M (outgoingNullGen x) (outgoingNullGen x) +
      (∑ i : Fin 3,
        (v i.succ * dotProduct (dvCovec x) u + u i.succ * dotProduct (dvCovec x) v) *
          bilinearEval M (outgoingNullGen x) (sphereProjVec i x)) +
      (∑ i : Fin 3, ∑ j : Fin 3,
        u i.succ * v j.succ *
          bilinearEval M (sphereProjVec i x) (sphereProjVec j x)) := by
  have hdu := spacetime4_eq_null_sphereProj_decomp hx u
  have hdv := spacetime4_eq_null_sphereProj_decomp hx v
  conv_lhs => rw [hdu, hdv]
  have hPL : ∀ i : Fin 3, bilinearEval M (sphereProjVec i x) (incomingNullGen x) = 0 :=
    fun i => (bilinearEval_symm hSymm _ _).trans (hLP i)
  have hLpLm : bilinearEval M (outgoingNullGen x) (incomingNullGen x) =
      bilinearEval M (incomingNullGen x) (outgoingNullGen x) :=
    bilinearEval_symm hSymm _ _
  have hPLp : ∀ i : Fin 3, bilinearEval M (sphereProjVec i x) (outgoingNullGen x) =
      bilinearEval M (outgoingNullGen x) (sphereProjVec i x) :=
    fun i => bilinearEval_symm hSymm _ _
  simp only [bilinearEval_add_left, bilinearEval_add_right,
    bilinearEval_smul_left, bilinearEval_smul_right,
    bilinearEval_fin3_sum_left, bilinearEval_fin3_sum_right,
    hLL, hLP, hPL, hLpLm, hPLp, mul_zero, zero_add]
  simp only [Fin.sum_univ_three]
  ring

/-- Exact reconstruction of every entry `M μ ν` of a symmetric `4 × 4` matrix satisfying
`M(L_-, L_-) = 0` and `∀ i, M(L_-, P_i) = 0` from its `(L_-, L_+, P_i)` frame contractions. -/
theorem matrix_entry_eq_null_sphereProj_frame {x : Spacetime4} (hx : x ∈ SpatialNonzero)
    {M : MetricTensor4} (hSymm : M.IsSymm)
    (hLL : bilinearEval M (incomingNullGen x) (incomingNullGen x) = 0)
    (hLP : ∀ i : Fin 3, bilinearEval M (incomingNullGen x) (sphereProjVec i x) = 0)
    (μ ν : Fin 4) :
    M μ ν =
      (duCovec x μ * dvCovec x ν + dvCovec x μ * duCovec x ν) *
        bilinearEval M (incomingNullGen x) (outgoingNullGen x) +
      (dvCovec x μ * dvCovec x ν) *
        bilinearEval M (outgoingNullGen x) (outgoingNullGen x) +
      (∑ i : Fin 3,
        ((if i.succ = ν then (1 : ℝ) else 0) * dvCovec x μ +
          (if i.succ = μ then (1 : ℝ) else 0) * dvCovec x ν) *
          bilinearEval M (outgoingNullGen x) (sphereProjVec i x)) +
      (∑ i : Fin 3, ∑ j : Fin 3,
        (if i.succ = μ then (1 : ℝ) else 0) * (if j.succ = ν then (1 : ℝ) else 0) *
          bilinearEval M (sphereProjVec i x) (sphereProjVec j x)) := by
  have hM_bil : M μ ν = bilinearEval M (Pi.single μ 1) (Pi.single ν 1) := by
    simp [bilinearEval, Pi.single_apply]
  rw [hM_bil, bilinearEval_eq_null_sphereProj_frame hx hSymm hLL hLP]
  have hdu_e : ∀ κ : Fin 4, dotProduct (duCovec x) (Pi.single κ 1) = duCovec x κ := by
    intro κ; simp [dotProduct, Pi.single_apply]
  have hdv_e : ∀ κ : Fin 4, dotProduct (dvCovec x) (Pi.single κ 1) = dvCovec x κ := by
    intro κ; simp [dotProduct, Pi.single_apply]
  simp only [hdu_e, hdv_e, Pi.single_apply]

/-! ## Part 2: `v`-Shift Double-Null Vacuum Model, Fefferman–Graham Cone Predicates, Non-Vacuity, and Non-Perturbative Outgoing Untwisted Equivalence -/

/-- Intrinsic directional derivative `(L_+^W g)(x)` of a `(0, 2)` tensor field `g` along the
outgoing radial null generator `outgoingNullGen x` on `SelfSimilarDoubleCone`. -/
noncomputable def outgoingNullDerivWithin (g : Spacetime4 → MetricTensor4)
    (x : Spacetime4) : MetricTensor4 :=
  Matrix.of fun μ ν =>
    ∑ α : Fin 4,
      outgoingNullGen x α *
        partialDerivWithin SelfSimilarDoubleCone (fun y => g y μ ν) α x

/-- Exact finite-`ε` `v`-shift self-similar double-null 4D Einstein vacuum metric predicate on
`SelfSimilarDoubleCone` (`arXiv:2205.11715`, eq. (41), Remark 2.1, Definition 4.3):
- `(1, 3)`-Lorentzian signature, homothetic symmetry `L_K g = 2 g`, and vacuum `Ric(g) = 0`,
- `g(L_-, L_-) = 0` and `g(L_-, P_i) = 0` (`g_{uu} = g_{uA} = 0`),
- `(du)^T g⁻¹ (du) = 0` (`g^{uu} = 0`, exact outgoing null eikonal condition),
- `g(L_-, L_+) < 0` (`-2 Ω² < 0`, non-degenerate double-null lapse). -/
def IsVShiftDoubleNullVacuumMetric (g : Spacetime4 → MetricTensor4) : Prop :=
  IsSelfSimilarVacuumMetric g SelfSimilarDoubleCone ∧
  (∀ x ∈ SelfSimilarDoubleCone,
    bilinearEval (g x) (incomingNullGen x) (incomingNullGen x) = 0) ∧
  (∀ x ∈ SelfSimilarDoubleCone, ∀ i : Fin 3,
    bilinearEval (g x) (incomingNullGen x) (sphereProjVec i x) = 0) ∧
  (∀ x ∈ SelfSimilarDoubleCone,
    bilinearEval (g x)⁻¹ (duCovec x) (duCovec x) = 0) ∧
  (∀ x ∈ SelfSimilarDoubleCone,
    bilinearEval (g x) (incomingNullGen x) (outgoingNullGen x) < 0)

/-- Incoming Fefferman–Graham quadrupole characteristic data `(g_round, ε h^(1)_FG)` on
`IncomingNullCone = {r > 0, t = -r}` (`{v = 0}`, `arXiv:2205.11715`, Corollary 6.1 & Theorem A.1(3)):
- normalized incoming lapse `Ω|_{t = -r} = 1` (`g(L_-, L_+)|_{t = -r} = -2`),
- round induced sphere metric `g(P_i, P_j)|_{t = -r} = η(P_i, P_j)`,
- trace-free incoming transverse shear matching `ε • fgVDNLinearWave` along `IncomingNullCone`. -/
def HasIncomingFGQuadrupoleData (g : Spacetime4 → MetricTensor4) (ε : ℝ) : Prop :=
  (∀ x ∈ IncomingNullCone,
    bilinearEval (g x) (incomingNullGen x) (outgoingNullGen x) = -2) ∧
  (∀ x ∈ IncomingNullCone, ∀ i j : Fin 3,
    bilinearEval (g x) (sphereProjVec i x) (sphereProjVec j x) =
      bilinearEval minkowskiMetric (sphereProjVec i x) (sphereProjVec j x)) ∧
  (∀ x ∈ IncomingNullCone, ∀ i j : Fin 3,
    let Dg := fun a b : Fin 3 =>
      bilinearEval (outgoingNullDerivWithin g x) (sphereProjVec a x) (sphereProjVec b x)
    Dg i j - (1 / 2 : ℝ) * (∑ k : Fin 3, Dg k k) * sphereProjVec i x j.succ =
      ε * bilinearEval (outgoingNullDerivWithin fgVDNLinearWave x)
        (sphereProjVec i x) (sphereProjVec j x))

/-- Outgoing Fefferman–Graham (untwisted) geometry predicate on `OutgoingNullCone = {r > 0, t = +r}`
(`{u = 0}`, `arXiv:2205.11715`, §1.3 Question 1, Remark 5.3, Theorem A.1(1)):
the homothetic vector field `K` is `g`-null along `OutgoingNullCone`. -/
def HasOutgoingFGGeometry (g : Spacetime4 → MetricTensor4) : Prop :=
  ∀ x ∈ OutgoingNullCone,
    bilinearEval (g x) (homotheticVec x) (homotheticVec x) = 0

theorem incomingNullCone_subset_selfSimilarDoubleCone {x : Spacetime4}
    (hx : x ∈ IncomingNullCone) :
    x ∈ SelfSimilarDoubleCone := by
  refine ⟨hx.1, ?_⟩
  rw [hx.2, neg_sq]
  unfold spatialRadius
  rw [Real.sq_sqrt (le_of_lt hx.1)]

theorem outgoingNullCone_subset_selfSimilarDoubleCone {x : Spacetime4}
    (hx : x ∈ OutgoingNullCone) :
    x ∈ SelfSimilarDoubleCone := by
  refine ⟨hx.1, ?_⟩
  rw [hx.2]
  unfold spatialRadius
  rw [Real.sq_sqrt (le_of_lt hx.1)]

theorem homotheticVec_eq_smul_incomingNullGen_on_incomingNullCone {x : Spacetime4}
    (hx : x ∈ IncomingNullCone) :
    homotheticVec x = (-spatialRadius x) • incomingNullGen x := by
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx.1
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  ext μ
  fin_cases μ <;>
    simp [homotheticVec, hx.2, mul_div_cancel₀ _ hr_ne]

theorem homotheticVec_eq_smul_outgoingNullGen_on_outgoingNullCone {x : Spacetime4}
    (hx : x ∈ OutgoingNullCone) :
    homotheticVec x = spatialRadius x • outgoingNullGen x := by
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx.1
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  ext μ
  fin_cases μ <;>
    simp [homotheticVec, hx.2, mul_div_cancel₀ _ hr_ne]

theorem bilinearEval_minkowski_eq (u v : Spacetime4) :
    bilinearEval minkowskiMetric u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  have hm0 : minkowskiMetric 0 0 = -1 := rfl
  have hm1 : minkowskiMetric 1 1 = 1 := rfl
  have hm2 : minkowskiMetric 2 2 = 1 := rfl
  have hm3 : minkowskiMetric 3 3 = 1 := rfl
  have hmoff : ∀ μ ν : Fin 4, μ ≠ ν → minkowskiMetric μ ν = 0 :=
    fun _ _ hne => Matrix.diagonal_apply_ne _ hne
  simp only [bilinearEval, Fin.sum_univ_four]
  rw [hm0, hm1, hm2, hm3,
    hmoff 0 1 (by decide), hmoff 0 2 (by decide), hmoff 0 3 (by decide),
    hmoff 1 0 (by decide), hmoff 1 2 (by decide), hmoff 1 3 (by decide),
    hmoff 2 0 (by decide), hmoff 2 1 (by decide), hmoff 2 3 (by decide),
    hmoff 3 0 (by decide), hmoff 3 1 (by decide), hmoff 3 2 (by decide)]
  ring

theorem bilinearEval_minkowski_incomingNullGen_self {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) :
    bilinearEval minkowskiMetric (incomingNullGen x) (incomingNullGen x) = 0 := by
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  have hr_sq : spatialRadius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
    Real.sq_sqrt (le_of_lt hx)
  rw [bilinearEval_minkowski_eq]
  simp only [incomingNullGen_zero, incomingNullGen_one, incomingNullGen_two, incomingNullGen_three]
  field_simp [hr_ne]
  linarith [hr_sq]

theorem bilinearEval_minkowski_outgoingNullGen_self {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) :
    bilinearEval minkowskiMetric (outgoingNullGen x) (outgoingNullGen x) = 0 := by
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  have hr_sq : spatialRadius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
    Real.sq_sqrt (le_of_lt hx)
  rw [bilinearEval_minkowski_eq]
  simp only [outgoingNullGen_zero, outgoingNullGen_one, outgoingNullGen_two, outgoingNullGen_three]
  field_simp [hr_ne]
  linarith [hr_sq]

theorem bilinearEval_minkowski_incoming_outgoing {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) :
    bilinearEval minkowskiMetric (incomingNullGen x) (outgoingNullGen x) = -2 := by
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  have hr_sq : spatialRadius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
    Real.sq_sqrt (le_of_lt hx)
  rw [bilinearEval_minkowski_eq]
  simp only [incomingNullGen_zero, incomingNullGen_one, incomingNullGen_two, incomingNullGen_three,
    outgoingNullGen_zero, outgoingNullGen_one, outgoingNullGen_two, outgoingNullGen_three]
  field_simp [hr_ne]
  linarith [hr_sq]

theorem bilinearEval_minkowski_incoming_of_isSphereTangentVec {x Y : Spacetime4}
    (hY : IsSphereTangentVec x Y) :
    bilinearEval minkowskiMetric (incomingNullGen x) Y = 0 := by
  rcases hY with ⟨hY0, hYx⟩
  rw [bilinearEval_minkowski_eq, hY0]
  simp only [incomingNullGen_zero, incomingNullGen_one, incomingNullGen_two, incomingNullGen_three]
  have hrew : (-x 1 / spatialRadius x) * Y 1 + (-x 2 / spatialRadius x) * Y 2 +
      (-x 3 / spatialRadius x) * Y 3 =
      -(x 1 * Y 1 + x 2 * Y 2 + x 3 * Y 3) / spatialRadius x := by ring
  rw [mul_zero, zero_add, hrew, hYx, neg_zero, zero_div]

theorem bilinearEval_minkowski_outgoing_of_isSphereTangentVec {x Y : Spacetime4}
    (hY : IsSphereTangentVec x Y) :
    bilinearEval minkowskiMetric (outgoingNullGen x) Y = 0 := by
  rcases hY with ⟨hY0, hYx⟩
  rw [bilinearEval_minkowski_eq, hY0]
  simp only [outgoingNullGen_zero, outgoingNullGen_one, outgoingNullGen_two, outgoingNullGen_three]
  have hrew : (x 1 / spatialRadius x) * Y 1 + (x 2 / spatialRadius x) * Y 2 +
      (x 3 / spatialRadius x) * Y 3 =
      (x 1 * Y 1 + x 2 * Y 2 + x 3 * Y 3) / spatialRadius x := by ring
  rw [mul_zero, zero_add, hrew, hYx, zero_div]

/-- Explicit non-vacuity witness: flat Minkowski spacetime satisfies
`IsVShiftDoubleNullVacuumMetric`, `HasIncomingFGQuadrupoleData _ 0`, and
`HasOutgoingFGGeometry`. -/
theorem isVShiftDoubleNullVacuumMetric_minkowski :
    IsVShiftDoubleNullVacuumMetric (fun _ => minkowskiMetric) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨isLorentzianSignature4_minkowski, ?_, ricciTensorWithin_const _ _ x⟩
    ext μ ν
    rw [lieDerivMetricWithin_homotheticVec_apply _ (uniqueDiffOn_selfSimilarDoubleCone x hx)]
    simp [partialDerivWithin_const]
  · intro x hx
    exact bilinearEval_minkowski_incomingNullGen_self hx.1
  · intro x hx i
    exact bilinearEval_minkowski_incoming_of_isSphereTangentVec
      (isSphereTangentVec_sphereProjVec i hx.1)
  · intro x hx
    rw [minkowskiMetric_inv, bilinearEval_minkowski_eq]
    have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx.1
    have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
    have hr_sq : spatialRadius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
      Real.sq_sqrt (le_of_lt hx.1)
    simp only [duCovec, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    field_simp [hr_ne]
    linarith [hr_sq]
  · intro x hx
    rw [bilinearEval_minkowski_incoming_outgoing hx.1]
    norm_num

theorem hasIncomingFGQuadrupoleData_minkowski :
    HasIncomingFGQuadrupoleData (fun _ => minkowskiMetric) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact bilinearEval_minkowski_incoming_outgoing hx.1
  · intro x _ i j
    rfl
  · intro x _ i j
    have hD0 : outgoingNullDerivWithin (fun _ => minkowskiMetric) x = 0 := by
      ext μ ν
      simp [outgoingNullDerivWithin, partialDerivWithin_const]
    simp [hD0, bilinearEval]

theorem hasOutgoingFGGeometry_minkowski :
    HasOutgoingFGGeometry (fun _ => minkowskiMetric) := by
  intro x hx
  rw [homotheticVec_eq_smul_outgoingNullGen_on_outgoingNullCone hx,
    bilinearEval_smul_left, bilinearEval_smul_right,
    bilinearEval_minkowski_outgoingNullGen_self hx.1]
  ring

/-- Canonical equatorial incoming-cone test point `(-1, 1, 0, 0) ∈ IncomingNullCone`. -/
def sampleIncomingConePoint : Spacetime4 :=
  fin4Select (-1 : ℝ) 1 0 0

theorem sampleIncomingConePoint_mem : sampleIncomingConePoint ∈ IncomingNullCone := by
  have hr2 : spatialRadiusSq sampleIncomingConePoint = 1 := by
    simp [spatialRadiusSq, sampleIncomingConePoint]
  have hr : spatialRadius sampleIncomingConePoint = 1 := by
    simp [spatialRadius, hr2]
  refine ⟨by rw [hr2]; norm_num, ?_⟩
  rw [hr]
  rfl

/-- Explicit non-triviality of the incoming Fefferman–Graham quadrupole shear datum:
at `sampleIncomingConePoint = (-1, 1, 0, 0) ∈ IncomingNullCone`, the transverse outgoing null
derivative `L_+(fgVDNLinearWave)(P_1, P_2)` evaluates to `6 ≠ 0`. Consequently, for every `ε ≠ 0`,
flat Minkowski spacetime does **not** satisfy `HasIncomingFGQuadrupoleData _ ε`. -/
theorem incomingFGQuadrupoleShear_sample_eq_six :
    bilinearEval (outgoingNullDerivWithin fgVDNLinearWave sampleIncomingConePoint)
      (sphereProjVec 1 sampleIncomingConePoint)
      (sphereProjVec 2 sampleIncomingConePoint) = 6 := by
  have hmem := sampleIncomingConePoint_mem
  have hcone := incomingNullCone_subset_selfSimilarDoubleCone hmem
  have hsp : sampleIncomingConePoint ∈ SpatialNonzero := hmem.1
  have hr2 : spatialRadiusSq sampleIncomingConePoint = 1 := by
    simp [spatialRadiusSq, sampleIncomingConePoint]
  have hr : spatialRadius sampleIncomingConePoint = 1 := by
    simp [spatialRadius, hr2]
  have hP1 : sphereProjVec 1 sampleIncomingConePoint = Pi.single 2 1 := by
    ext μ; fin_cases μ <;> simp [sphereProjVec, sampleIncomingConePoint, spatialRadiusSq]
  have hP2 : sphereProjVec 2 sampleIncomingConePoint = Pi.single 3 1 := by
    ext μ; fin_cases μ <;> simp [sphereProjVec, sampleIncomingConePoint, spatialRadiusSq]
  rw [hP1, hP2]
  have hbil : bilinearEval (outgoingNullDerivWithin fgVDNLinearWave sampleIncomingConePoint)
      (Pi.single 2 1) (Pi.single 3 1) =
      outgoingNullDerivWithin fgVDNLinearWave sampleIncomingConePoint 2 3 := by
    simp [bilinearEval, Pi.single_apply]
  rw [hbil]
  simp only [outgoingNullDerivWithin, Matrix.of_apply, Fin.sum_univ_four,
    outgoingNullGen_zero, outgoingNullGen_one, outgoingNullGen_two, outgoingNullGen_three, hr]
  have hx1 : sampleIncomingConePoint 1 = 1 := rfl
  have hx2 : sampleIncomingConePoint 2 = 0 := rfl
  have hx3 : sampleIncomingConePoint 3 = 0 := rfl
  rw [hx1, hx2, hx3]
  simp only [div_one, zero_mul, add_zero, one_mul]
  have hd_entry : DifferentiableAt ℝ (fun y => fgVDNLinearWave y 2 3) sampleIncomingConePoint :=
    (contDiffAt_fgVDNLinearWave_entry 1 2 3 hsp).differentiableAt one_ne_zero
  rw [partialDerivWithin_cone_eq_partialDeriv_of_differentiableAt hcone hd_entry 0,
    partialDerivWithin_cone_eq_partialDeriv_of_differentiableAt hcone hd_entry 1]
  have hval : ∀ y ∈ SpatialNonzero, y 2 = 0 → y 3 = 0 →
      fgVDNLinearWave y 2 3 =
        ((y 0 + spatialRadius y) *
          (5 * spatialRadius y ^ 2 - 2 * y 0 * spatialRadius y - y 0 ^ 2) * y 1) /
          (2 * spatialRadius y ^ 4) := by
    intro y hy hy2 hy3
    have hry_ne : spatialRadius y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy)
    simp only [fgVDNLinearWave, Matrix.add_apply, lieDerivMetric, Matrix.of_apply,
      partialDeriv_const, mul_zero, zero_add, Fin.sum_univ_four]
    have hfg0 : fgAxialQuadrupoleWave y 2 3 = 0 := by
      simp [fgAxialQuadrupoleWave, fgWaveFactor1, azimuthalKillingVec, hy3]
    have hX3 : ∀ μ : Fin 4, partialDeriv (fun z => fgVDNGaugeVec z 3) μ y = 0 := by
      intro μ
      have hc : (fun z => fgVDNGaugeVec z 3) = fun _ => 0 := by
        funext z; simp [fgVDNGaugeVec, azimuthalKillingVec]
      rw [hc, partialDeriv_const]
    have hX0 : ∀ μ : Fin 4, partialDeriv (fun z => fgVDNGaugeVec z 0) μ y = 0 := by
      intro μ
      have hc : (fun z => fgVDNGaugeVec z 0) = fun _ => 0 := by
        funext z; simp [fgVDNGaugeVec, azimuthalKillingVec]
      rw [hc, partialDeriv_const]
    have hm22 : minkowskiMetric 2 2 = 1 := rfl
    have hm13 : minkowskiMetric 1 3 = 0 := rfl
    have hm21 : minkowskiMetric 2 1 = 0 := rfl
    have hm23 : minkowskiMetric 2 3 = 0 := rfl
    have hm03 : minkowskiMetric 0 3 = 0 := rfl
    have hm33 : minkowskiMetric 3 3 = 1 := rfl
    have hm20 : minkowskiMetric 2 0 = 0 := rfl
    rw [hfg0, hX0 3, hX3 2, hm22, hm13, hm21, hm23, hm03, hm33, hm20]
    simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul]
    rw [partialDeriv_fgVDNGaugeVec_eq hy 2 3, partialDeriv_fgVShiftCartesianAngle_eq hy 3]
    have hξ2 : azimuthalKillingVec y 2 = y 1 := rfl
    rw [hξ2, hy3]
    simp only [Fin.isValue, Fin.reduceEq, and_false, ↓reduceIte, mul_zero, add_zero]
    field_simp [hry_ne]
    ring
  -- Evaluate both partial derivatives via single-coordinate Fréchet composition:
  have hline : ∀ κ : Fin 4, (κ = 0 ∨ κ = 1) →
      partialDeriv (fun y => fgVDNLinearWave y 2 3) κ sampleIncomingConePoint = 3 := by
    intro κ hκ
    let Lγ : ℝ →L[ℝ] Spacetime4 :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single κ (1 : ℝ))
    let γ : ℝ → Spacetime4 := fun s => sampleIncomingConePoint + Lγ s
    have hγ_fderiv : HasFDerivAt γ Lγ 0 := by
      simpa [γ] using (hasFDerivAt_const sampleIncomingConePoint (0 : ℝ)).add Lγ.hasFDerivAt
    have hγ0 : γ 0 = sampleIncomingConePoint := by
      ext i; simp [γ, Lγ]
    have hfd := hd_entry.hasFDerivAt
    rw [← hγ0] at hfd
    have hcomp_fd := hfd.comp (0 : ℝ) hγ_fderiv
    have hcomp_val : ((fderiv ℝ (fun y => fgVDNLinearWave y 2 3) (γ 0)).comp Lγ) 1 =
        partialDeriv (fun y => fgVDNLinearWave y 2 3) κ sampleIncomingConePoint := by
      rw [hγ0]
      simp [Lγ, partialDeriv]
    rcases hκ with rfl | rfl
    · have hev : ((fun y => fgVDNLinearWave y 2 3) ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
          fun s => 3 * s - (1 / 2 : ℝ) * s ^ 3 := by
        filter_upwards [Filter.univ_mem] with s _
        dsimp [Function.comp]
        have hr2_γ : spatialRadiusSq (γ s) = 1 := by
          simp [spatialRadiusSq, γ, Lγ, sampleIncomingConePoint]
        have hr_γ : spatialRadius (γ s) = 1 := by
          simp [spatialRadius, hr2_γ]
        have hs_sp : γ s ∈ SpatialNonzero := by
          change 0 < spatialRadiusSq (γ s); rw [hr2_γ]; norm_num
        have hy2 : γ s 2 = 0 := by simp [γ, Lγ, sampleIncomingConePoint]
        have hy3 : γ s 3 = 0 := by simp [γ, Lγ, sampleIncomingConePoint]
        rw [hval (γ s) hs_sp hy2 hy3, hr_γ]
        simp [γ, Lγ, sampleIncomingConePoint]
        ring
      have hpoly := (((hasDerivAt_id (0 : ℝ)).const_mul (3 : ℝ)).fun_sub
        (((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (1 / 2 : ℝ))).hasFDerivAt
      have hfeq := hcomp_fd.unique (hpoly.congr_of_eventuallyEq hev)
      have h1 := congr_arg (fun T : ℝ →L[ℝ] ℝ => T 1) hfeq
      rw [hcomp_val] at h1
      simpa using h1
    · have hev : ((fun y => fgVDNLinearWave y 2 3) ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
          fun s => ((3 : ℝ) * s + 6 * s ^ 2 + (5 / 2 : ℝ) * s ^ 3) * ((1 + s) ^ 3)⁻¹ := by
        filter_upwards [lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with s hs
        dsimp [Function.comp]
        have h1s_pos : 0 < 1 + s := by linarith
        have h1s_ne : 1 + s ≠ 0 := ne_of_gt h1s_pos
        have hr2_γ : spatialRadiusSq (γ s) = (1 + s) ^ 2 := by
          simp [spatialRadiusSq, γ, Lγ, sampleIncomingConePoint]
        have hr_γ : spatialRadius (γ s) = 1 + s := by
          rw [spatialRadius, hr2_γ, Real.sqrt_sq (le_of_lt h1s_pos)]
        have hs_sp : γ s ∈ SpatialNonzero := by
          change 0 < spatialRadiusSq (γ s); rw [hr2_γ]; positivity
        have hy2 : γ s 2 = 0 := by simp [γ, Lγ, sampleIncomingConePoint]
        have hy3 : γ s 3 = 0 := by simp [γ, Lγ, sampleIncomingConePoint]
        rw [hval (γ s) hs_sp hy2 hy3, hr_γ]
        simp only [γ, Lγ, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
          sampleIncomingConePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, fin4Select_zero, fin4Select_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        field_simp [h1s_ne]
        ring
      have hN := ((((hasDerivAt_id (0 : ℝ)).const_mul (3 : ℝ)).fun_add
        (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (6 : ℝ))).fun_add
        (((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (5 / 2 : ℝ)))
      have hD := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))).pow 3).inv
        (by norm_num)
      have hrat := (hN.fun_mul hD).hasFDerivAt
      have hfeq := hcomp_fd.unique (hrat.congr_of_eventuallyEq hev)
      have h1 := congr_arg (fun T : ℝ →L[ℝ] ℝ => T 1) hfeq
      rw [hcomp_val] at h1
      simp at h1
      exact h1
  rw [hline 0 (Or.inl rfl), hline 1 (Or.inr rfl)]
  norm_num

theorem not_hasIncomingFGQuadrupoleData_minkowski_of_ne_zero {ε : ℝ} (hε : ε ≠ 0) :
    ¬ HasIncomingFGQuadrupoleData (fun _ => minkowskiMetric) ε := by
  intro h
  have hshear := h.2.2 sampleIncomingConePoint sampleIncomingConePoint_mem 1 2
  have hD0 : outgoingNullDerivWithin (fun _ => minkowskiMetric) sampleIncomingConePoint = 0 := by
    ext μ ν; simp [outgoingNullDerivWithin, partialDerivWithin_const]
  have hbil0 : ∀ u v : Spacetime4, bilinearEval (0 : MetricTensor4) u v = 0 := by
    intro u v; simp [bilinearEval]
  dsimp only at hshear
  simp only [hD0, hbil0, Finset.sum_const_zero, mul_zero, zero_mul, sub_zero] at hshear
  rw [incomingFGQuadrupoleShear_sample_eq_six] at hshear
  exact hε (by linarith)

/-! ### Non-Perturbative Outgoing Eikonal Identity, Untwisted Equivalence, and Quadratic Shift Bound -/

/-- Exact algebraic decomposition of `(du)^T G⁻¹ (du) = 0` for any `(1, 3)`-Lorentzian symmetric
matrix `G` satisfying `G(L_-, L_-) = 0`, `∀ i, G(L_-, P_i) = 0`, and `G(L_-, L_+) < 0`:
there exists a sphere-tangent vector `Y` (`IsSphereTangentVec x Y`) such that
- `G(L_+, L_+) = G(L_-, L_+)^2 * G(Y, Y)`,
- `∀ i : Fin 3, G(L_+, P_i) = -G(L_-, L_+) * G(P_i, Y)`,
- `G(Y, Y) = -(1 / G(L_-, L_+)) * ∑ i : Fin 3, Y i.succ * G(L_+, P_i)`. -/
theorem eikonal_null_frame_identity {x : Spacetime4} (hx : x ∈ SpatialNonzero)
    {G : MetricTensor4} (hLor : IsLorentzianSignature4 G)
    (_hLL : bilinearEval G (incomingNullGen x) (incomingNullGen x) = 0)
    (hLP : ∀ i : Fin 3, bilinearEval G (incomingNullGen x) (sphereProjVec i x) = 0)
    (hEik : bilinearEval G⁻¹ (duCovec x) (duCovec x) = 0)
    (hLapse : bilinearEval G (incomingNullGen x) (outgoingNullGen x) < 0) :
    ∃ Y : Spacetime4,
      IsSphereTangentVec x Y ∧
      bilinearEval G (outgoingNullGen x) (outgoingNullGen x) =
        bilinearEval G (incomingNullGen x) (outgoingNullGen x) ^ 2 * bilinearEval G Y Y ∧
      (∀ i : Fin 3,
        bilinearEval G (outgoingNullGen x) (sphereProjVec i x) =
          -bilinearEval G (incomingNullGen x) (outgoingNullGen x) *
            bilinearEval G (sphereProjVec i x) Y) ∧
      bilinearEval G Y Y =
        -(1 / bilinearEval G (incomingNullGen x) (outgoingNullGen x)) *
          ∑ i : Fin 3, Y i.succ *
            bilinearEval G (outgoingNullGen x) (sphereProjVec i x) := by
  have hSymm : G.IsSymm := hLor.1
  have hUnit : IsUnit G.det := isUnit_iff_ne_zero.mpr (ne_of_lt hLor.2.1)
  have hGGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hUnit
  let w : Spacetime4 := G⁻¹.mulVec (duCovec x)
  have hGw : G.mulVec w = duCovec x := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, hGGinv, Matrix.one_mulVec]
  have hbil_w : ∀ Z : Spacetime4, bilinearEval G Z w = dotProduct (duCovec x) Z := by
    intro Z
    rw [bilinearEval_eq_dotProduct_mulVec, hGw, dotProduct_comm]
  have hww : bilinearEval G w w = 0 := by
    rw [hbil_w w]
    dsimp [w]
    rw [← bilinearEval_eq_dotProduct_mulVec]
    exact hEik
  let cm : ℝ := dotProduct (duCovec x) w
  let cp : ℝ := dotProduct (dvCovec x) w
  let Y : Spacetime4 := ∑ i : Fin 3, w i.succ • sphereProjVec i x
  have hY_tan : IsSphereTangentVec x Y :=
    isSphereTangentVec_fin3_sum fun i =>
      isSphereTangentVec_smul (w i.succ) (isSphereTangentVec_sphereProjVec i hx)
  have hw_eq : w = cm • incomingNullGen x + cp • outgoingNullGen x + Y :=
    spacetime4_eq_null_sphereProj_decomp hx w
  have hLm_w : bilinearEval G (incomingNullGen x) w = 1 := by
    rw [hbil_w, duCovec_dot_incomingNullGen hx]
  have hLp_w : bilinearEval G (outgoingNullGen x) w = 0 := by
    rw [hbil_w, duCovec_dot_outgoingNullGen hx]
  have hY_w : bilinearEval G Y w = 0 := by
    rw [hbil_w, duCovec_dot_of_isSphereTangentVec hY_tan]
  have hcm_zero : cm = 0 := by
    have h0 : bilinearEval G w w =
        cm * bilinearEval G (incomingNullGen x) w +
          cp * bilinearEval G (outgoingNullGen x) w +
          bilinearEval G Y w := by
      conv_lhs => arg 2; rw [hw_eq]
      rw [bilinearEval_add_left, bilinearEval_add_left,
        bilinearEval_smul_left, bilinearEval_smul_left]
    rw [hww, hLm_w, hLp_w, hY_w] at h0
    linarith
  have hw_red : w = cp • outgoingNullGen x + Y := by
    rw [hw_eq, hcm_zero, zero_smul, zero_add]
  have hLm_Y : bilinearEval G (incomingNullGen x) Y = 0 := by
    dsimp [Y]
    rw [bilinearEval_fin3_sum_right]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [bilinearEval_smul_right, hLP i, mul_zero]
  have hLapse_ne : bilinearEval G (incomingNullGen x) (outgoingNullGen x) ≠ 0 :=
    ne_of_lt hLapse
  have hcp_mul : cp * bilinearEval G (incomingNullGen x) (outgoingNullGen x) = 1 := by
    have h1 := hLm_w
    rw [hw_red, bilinearEval_add_right, bilinearEval_smul_right, hLm_Y, add_zero] at h1
    exact h1
  have hcp_ne : cp ≠ 0 := fun h0 => by rw [h0, zero_mul] at hcp_mul; norm_num at hcp_mul
  have hPi_rel : ∀ i : Fin 3,
      bilinearEval G (outgoingNullGen x) (sphereProjVec i x) =
        -bilinearEval G (incomingNullGen x) (outgoingNullGen x) *
          bilinearEval G (sphereProjVec i x) Y := by
    intro i
    have hPi_w : bilinearEval G (sphereProjVec i x) w = 0 := by
      rw [hbil_w, duCovec_dot_of_isSphereTangentVec (isSphereTangentVec_sphereProjVec i hx)]
    rw [hw_red, bilinearEval_add_right, bilinearEval_smul_right] at hPi_w
    have hsym : bilinearEval G (sphereProjVec i x) (outgoingNullGen x) =
        bilinearEval G (outgoingNullGen x) (sphereProjVec i x) :=
      bilinearEval_symm hSymm _ _
    rw [hsym] at hPi_w
    calc bilinearEval G (outgoingNullGen x) (sphereProjVec i x)
        = (cp * bilinearEval G (incomingNullGen x) (outgoingNullGen x)) *
            bilinearEval G (outgoingNullGen x) (sphereProjVec i x) := by
            rw [hcp_mul, one_mul]
      _ = bilinearEval G (incomingNullGen x) (outgoingNullGen x) *
            (cp * bilinearEval G (outgoingNullGen x) (sphereProjVec i x)) := by ring
      _ = -bilinearEval G (incomingNullGen x) (outgoingNullGen x) *
            bilinearEval G (sphereProjVec i x) Y := by
            have h2 : cp * bilinearEval G (outgoingNullGen x) (sphereProjVec i x) =
                -bilinearEval G (sphereProjVec i x) Y := by linarith
            rw [h2]; ring
  have hY_decomp : Y = ∑ i : Fin 3, Y i.succ • sphereProjVec i x :=
    spatial_sphereTangent_eq_sum_sphereProjVec hx hY_tan
  have hYY_rel :
      bilinearEval G Y Y =
        -(1 / bilinearEval G (incomingNullGen x) (outgoingNullGen x)) *
          ∑ i : Fin 3, Y i.succ *
            bilinearEval G (outgoingNullGen x) (sphereProjVec i x) := by
    have h1 : bilinearEval G Y Y =
        ∑ i : Fin 3, Y i.succ * bilinearEval G (sphereProjVec i x) Y := by
      conv_lhs => arg 2; rw [hY_decomp]
      rw [bilinearEval_fin3_sum_left]
      refine Finset.sum_congr rfl fun i _ => by rw [bilinearEval_smul_left]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hPi_rel i]
    field_simp [hLapse_ne]
  have hLpLp_rel :
      bilinearEval G (outgoingNullGen x) (outgoingNullGen x) =
        bilinearEval G (incomingNullGen x) (outgoingNullGen x) ^ 2 * bilinearEval G Y Y := by
    have h1 := hLp_w
    rw [hw_red, bilinearEval_add_right, bilinearEval_smul_right] at h1
    have hLpY : bilinearEval G (outgoingNullGen x) Y =
        -bilinearEval G (incomingNullGen x) (outgoingNullGen x) * bilinearEval G Y Y := by
      have hY_w_sym : bilinearEval G (outgoingNullGen x) Y =
          ∑ i : Fin 3, Y i.succ * bilinearEval G (outgoingNullGen x) (sphereProjVec i x) := by
        conv_lhs => arg 3; rw [hY_decomp]
        rw [bilinearEval_fin3_sum_right]
        refine Finset.sum_congr rfl fun i _ => by rw [bilinearEval_smul_right]
      have h2 := hYY_rel
      rw [← hY_w_sym] at h2
      field_simp [hLapse_ne] at h2
      linarith
    rw [hLpY] at h1
    calc bilinearEval G (outgoingNullGen x) (outgoingNullGen x)
        = (cp * bilinearEval G (incomingNullGen x) (outgoingNullGen x)) *
            bilinearEval G (outgoingNullGen x) (outgoingNullGen x) := by
            rw [hcp_mul, one_mul]
      _ = bilinearEval G (incomingNullGen x) (outgoingNullGen x) *
            (cp * bilinearEval G (outgoingNullGen x) (outgoingNullGen x)) := by ring
      _ = bilinearEval G (incomingNullGen x) (outgoingNullGen x) ^ 2 * bilinearEval G Y Y := by
            have h3 : cp * bilinearEval G (outgoingNullGen x) (outgoingNullGen x) =
                bilinearEval G (incomingNullGen x) (outgoingNullGen x) * bilinearEval G Y Y := by
              linarith
            rw [h3]; ring
  exact ⟨Y, hY_tan, hLpLp_rel, hPi_rel, hYY_rel⟩

theorem bilinearEval_spatial_eq_fin3_sum {G : MetricTensor4} {Y : Spacetime4}
    (hY0 : Y 0 = 0) :
    bilinearEval G Y Y =
      ∑ i : Fin 3, ∑ j : Fin 3, Y i.succ * G i.succ j.succ * Y j.succ := by
  simp only [bilinearEval, Fin.sum_univ_four, Fin.sum_univ_three, hY0,
    fin3_succ_zero, fin3_succ_one, fin3_succ_two]
  ring

theorem bilinearEval_spatial_nonneg_of_lorentzian {G : MetricTensor4}
    (hLor : IsLorentzianSignature4 G) {Y : Spacetime4} (hY0 : Y 0 = 0) :
    0 ≤ bilinearEval G Y Y := by
  rw [bilinearEval_spatial_eq_fin3_sum hY0]
  by_cases hv : (fun i : Fin 3 => Y i.succ) = 0
  · have hi : ∀ i : Fin 3, Y i.succ = 0 := fun i => congr_fun hv i
    simp [hi]
  · exact le_of_lt (hLor.2.2.2 (fun i => Y i.succ) hv)

theorem eq_zero_of_bilinearEval_spatial_eq_zero {G : MetricTensor4}
    (hLor : IsLorentzianSignature4 G) {Y : Spacetime4} (hY0 : Y 0 = 0)
    (hGY : bilinearEval G Y Y = 0) :
    Y = 0 := by
  have hsum0 : ∑ i : Fin 3, ∑ j : Fin 3, Y i.succ * G i.succ j.succ * Y j.succ = 0 := by
    rw [← bilinearEval_spatial_eq_fin3_sum hY0, hGY]
  have hv0 : (fun i : Fin 3 => Y i.succ) = 0 := by
    by_contra hne
    linarith [hLor.2.2.2 (fun i => Y i.succ) hne, hsum0]
  ext μ
  fin_cases μ
  · exact hY0
  · exact congr_fun hv0 0
  · exact congr_fun hv0 1
  · exact congr_fun hv0 2

/-- Pointwise non-negativity `g(L_+, L_+) ≥ 0` and equivalence `g(L_+, L_+) = 0 ↔ ∀ i, g(L_+, P_i) = 0`
at every point of `SelfSimilarDoubleCone` for any `IsVShiftDoubleNullVacuumMetric g`. -/
theorem outgoingNullGen_quad_nonneg_and_eq_zero_iff {g : Spacetime4 → MetricTensor4}
    (hg : IsVShiftDoubleNullVacuumMetric g) {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleCone) :
    0 ≤ bilinearEval (g x) (outgoingNullGen x) (outgoingNullGen x) ∧
    (bilinearEval (g x) (outgoingNullGen x) (outgoingNullGen x) = 0 ↔
      ∀ i : Fin 3, bilinearEval (g x) (outgoingNullGen x) (sphereProjVec i x) = 0) := by
  have hLor := (hg.1 x hx).1
  have hLapse := hg.2.2.2.2 x hx
  obtain ⟨Y, hY_tan, hLpLp, hPi, hYY⟩ :=
    eikonal_null_frame_identity hx.1 hLor (hg.2.1 x hx) (hg.2.2.1 x hx)
      (hg.2.2.2.1 x hx) hLapse
  have hYY_nn : 0 ≤ bilinearEval (g x) Y Y :=
    bilinearEval_spatial_nonneg_of_lorentzian hLor hY_tan.1
  refine ⟨by rw [hLpLp]; exact mul_nonneg (sq_nonneg _) hYY_nn, ⟨?_, ?_⟩⟩
  · intro h0 i
    have hLapse2_pos : 0 < bilinearEval (g x) (incomingNullGen x) (outgoingNullGen x) ^ 2 :=
      sq_pos_of_ne_zero (ne_of_lt hLapse)
    have hYY0 : bilinearEval (g x) Y Y = 0 := by
      nlinarith [hLpLp, h0, hLapse2_pos]
    have hY0 : Y = 0 := eq_zero_of_bilinearEval_spatial_eq_zero hLor hY_tan.1 hYY0
    rw [hPi i, hY0, bilinearEval_zero_right, mul_zero]
  · intro hshift
    have hYY0 : bilinearEval (g x) Y Y = 0 := by
      rw [hYY]
      simp [hshift]
    rw [hLpLp, hYY0, mul_zero]

/-- **Non-Perturbative Outgoing Untwisted Equivalence (`arXiv:2205.11715`, Remark 5.3 & Theorem A.1(1))**:
for any `v`-shift self-similar double-null vacuum metric `g`, the outgoing Fefferman–Graham
(untwisted) condition `HasOutgoingFGGeometry g` (`g(K, K)|_{t = +r} = 0`) is non-perturbatively
equivalent to full 3+1D vanishing of the outgoing shift `g(L_+, P_i)|_{t = +r} = 0` for all
`i : Fin 3` across the entire outgoing null cone `OutgoingNullCone` (without axisymmetry). -/
theorem hasOutgoingFGGeometry_iff_shift_eq_zero {g : Spacetime4 → MetricTensor4}
    (hg : IsVShiftDoubleNullVacuumMetric g) :
    HasOutgoingFGGeometry g ↔
      ∀ x ∈ OutgoingNullCone, ∀ i : Fin 3,
        bilinearEval (g x) (outgoingNullGen x) (sphereProjVec i x) = 0 := by
  constructor
  · intro hFG x hx
    have hKK := hFG x hx
    rw [homotheticVec_eq_smul_outgoingNullGen_on_outgoingNullCone hx,
      bilinearEval_smul_left, bilinearEval_smul_right] at hKK
    have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx.1
    have hLp0 : bilinearEval (g x) (outgoingNullGen x) (outgoingNullGen x) = 0 := by
      have hr2_pos : 0 < spatialRadius x * spatialRadius x := mul_pos hr_pos hr_pos
      nlinarith [hKK, hr2_pos]
    exact (outgoingNullGen_quad_nonneg_and_eq_zero_iff hg
      (outgoingNullCone_subset_selfSimilarDoubleCone hx)).2.mp hLp0
  · intro hshift x hx
    rw [homotheticVec_eq_smul_outgoingNullGen_on_outgoingNullCone hx,
      bilinearEval_smul_left, bilinearEval_smul_right]
    have hLp0 : bilinearEval (g x) (outgoingNullGen x) (outgoingNullGen x) = 0 :=
      (outgoingNullGen_quad_nonneg_and_eq_zero_iff hg
        (outgoingNullCone_subset_selfSimilarDoubleCone hx)).2.mpr (hshift x hx)
    rw [hLp0]
    ring

/-- Pointwise quadratic control `0 ≤ g(L_+, L_+) ≤ 8 * ∑ i, g(L_+, P_i)^2` everywhere on
`SelfSimilarDoubleCone` whenever `|g x μ ν - η μ ν| ≤ 1 / 16`. -/
theorem outgoingNullGen_quad_le_eight_sum_shift_sq {g : Spacetime4 → MetricTensor4}
    (hg : IsVShiftDoubleNullVacuumMetric g) {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleCone)
    (hsmall : ∀ μ ν : Fin 4, |g x μ ν - minkowskiMetric μ ν| ≤ (1 / 16 : ℝ)) :
    bilinearEval (g x) (outgoingNullGen x) (outgoingNullGen x) ≤
      8 * ∑ i : Fin 3,
        bilinearEval (g x) (outgoingNullGen x) (sphereProjVec i x) ^ 2 := by
  have hLor := (hg.1 x hx).1
  have hLapse := hg.2.2.2.2 x hx
  obtain ⟨Y, hY_tan, hLpLp, _, hYY⟩ :=
    eikonal_null_frame_identity hx.1 hLor (hg.2.1 x hx) (hg.2.2.1 x hx)
      (hg.2.2.2.1 x hx) hLapse
  let S : ℝ := Y 1 ^ 2 + Y 2 ^ 2 + Y 3 ^ 2
  have hS_nn : 0 ≤ S := by positivity
  have habs3 : |bilinearEval (g x) Y Y - S| ≤ (3 / 16 : ℝ) * S := by
    have hdiff_eq : bilinearEval (g x) Y Y - S =
        ∑ i : Fin 3, ∑ j : Fin 3,
          Y i.succ * (g x i.succ j.succ - minkowskiMetric i.succ j.succ) * Y j.succ := by
      have hminkY : bilinearEval minkowskiMetric Y Y = S := by
        rw [bilinearEval_minkowski_eq, hY_tan.1]; dsimp [S]; ring
      rw [← hminkY, bilinearEval_spatial_eq_fin3_sum hY_tan.1,
        bilinearEval_spatial_eq_fin3_sum hY_tan.1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hterm : ∀ i j : Fin 3,
        |Y i.succ * (g x i.succ j.succ - minkowskiMetric i.succ j.succ) * Y j.succ| ≤
          (1 / 32 : ℝ) * (Y i.succ ^ 2 + Y j.succ ^ 2) := by
      intro i j
      have h1 : |Y i.succ * (g x i.succ j.succ - minkowskiMetric i.succ j.succ) * Y j.succ| ≤
          (1 / 16 : ℝ) * (|Y i.succ| * |Y j.succ|) := by
        calc |Y i.succ * (g x i.succ j.succ - minkowskiMetric i.succ j.succ) * Y j.succ|
            = |g x i.succ j.succ - minkowskiMetric i.succ j.succ| *
                (|Y i.succ| * |Y j.succ|) := by
                rw [abs_mul, abs_mul]; ring
          _ ≤ (1 / 16 : ℝ) * (|Y i.succ| * |Y j.succ|) :=
              mul_le_mul_of_nonneg_right (hsmall i.succ j.succ)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have h2 : 2 * (|Y i.succ| * |Y j.succ|) ≤ Y i.succ ^ 2 + Y j.succ ^ 2 := by
        nlinarith [sq_abs (Y i.succ), sq_abs (Y j.succ),
          sq_nonneg (|Y i.succ| - |Y j.succ|)]
      linarith
    rw [hdiff_eq]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hr : ∀ i : Fin 3,
        |∑ j : Fin 3, Y i.succ * (g x i.succ j.succ - minkowskiMetric i.succ j.succ) * Y j.succ| ≤
          ∑ j : Fin 3, (1 / 32 : ℝ) * (Y i.succ ^ 2 + Y j.succ ^ 2) :=
      fun i => le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun j _ => hterm i j)
    refine le_trans (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hr i) ?_
    dsimp [S]
    simp only [Fin.sum_univ_three, fin3_succ_zero, fin3_succ_one, fin3_succ_two]
    linarith
  have hGY_tight : (1 / 2 : ℝ) * S ≤ bilinearEval (g x) Y Y := by
    linarith [(abs_le.mp habs3).1]
  have hGY_hi : bilinearEval (g x) Y Y ≤ 2 * S := by
    linarith [(abs_le.mp habs3).2]
  let L : ℝ := bilinearEval (g x) (incomingNullGen x) (outgoingNullGen x)
  let Bsum : ℝ := ∑ i : Fin 3,
    bilinearEval (g x) (outgoingNullGen x) (sphereProjVec i x) ^ 2
  have hCS : (∑ i : Fin 3, Y i.succ *
      bilinearEval (g x) (outgoingNullGen x) (sphereProjVec i x)) ^ 2 ≤ S * Bsum := by
    dsimp [S, Bsum]
    simp only [Fin.sum_univ_three, fin3_succ_zero, fin3_succ_one, fin3_succ_two]
    nlinarith [
      sq_nonneg (Y 1 * bilinearEval (g x) (outgoingNullGen x) (sphereProjVec 1 x) -
        Y 2 * bilinearEval (g x) (outgoingNullGen x) (sphereProjVec 0 x)),
      sq_nonneg (Y 2 * bilinearEval (g x) (outgoingNullGen x) (sphereProjVec 2 x) -
        Y 3 * bilinearEval (g x) (outgoingNullGen x) (sphereProjVec 1 x)),
      sq_nonneg (Y 3 * bilinearEval (g x) (outgoingNullGen x) (sphereProjVec 0 x) -
        Y 1 * bilinearEval (g x) (outgoingNullGen x) (sphereProjVec 2 x))]
  have hL_GY_sq : (L * bilinearEval (g x) Y Y) ^ 2 ≤ S * Bsum := by
    have hprod : L * bilinearEval (g x) Y Y =
        -∑ i : Fin 3, Y i.succ *
          bilinearEval (g x) (outgoingNullGen x) (sphereProjVec i x) := by
      have hL_ne' : bilinearEval (g x) (incomingNullGen x) (outgoingNullGen x) ≠ 0 :=
        ne_of_lt hLapse
      dsimp [L]
      rw [hYY]
      field_simp [hL_ne']
    rw [hprod, neg_sq]
    exact hCS
  by_cases hS0 : S = 0
  · have hGY0 : bilinearEval (g x) Y Y = 0 := by
      have hnn := bilinearEval_spatial_nonneg_of_lorentzian hLor hY_tan.1
      rw [hS0] at hGY_hi; linarith
    have hB_nn : 0 ≤ Bsum := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hLpLp, hGY0, mul_zero]
    exact mul_nonneg (by norm_num) hB_nn
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hL2_S_tight : L ^ 2 * S ≤ 4 * Bsum := by
      have hsq_lo : ((1 / 2 : ℝ) * S) ^ 2 ≤ bilinearEval (g x) Y Y ^ 2 :=
        sq_le_sq' (by linarith) hGY_tight
      have hmul_L2 : (1 / 4 : ℝ) * (L ^ 2 * S ^ 2) ≤ S * Bsum := by
        calc (1 / 4 : ℝ) * (L ^ 2 * S ^ 2)
            = L ^ 2 * ((1 / 2 : ℝ) * S) ^ 2 := by ring
          _ ≤ L ^ 2 * bilinearEval (g x) Y Y ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_lo (sq_nonneg L)
          _ = (L * bilinearEval (g x) Y Y) ^ 2 := by ring
          _ ≤ S * Bsum := hL_GY_sq
      nlinarith [hmul_L2, hS_pos]
    change bilinearEval (g x) (outgoingNullGen x) (outgoingNullGen x) ≤ 8 * Bsum
    rw [hLpLp]
    change L ^ 2 * bilinearEval (g x) Y Y ≤ 8 * Bsum
    calc L ^ 2 * bilinearEval (g x) Y Y
        ≤ L ^ 2 * (2 * S) := mul_le_mul_of_nonneg_left hGY_hi (sq_nonneg L)
      _ = 2 * (L ^ 2 * S) := by ring
      _ ≤ 2 * (4 * Bsum) := by linarith
      _ = 8 * Bsum := by ring

/-! ## Part 3: Exact Homothetic Self-Similarity and Linearized Ricci Annihilation of `fgVDNLinearWave` -/

/-- Exact linearized diffeomorphism invariance around Minkowski spacetime:
for any vector field `X : Spacetime4 → Spacetime4` whose coordinates are `C³` at `x`,
`linearizedRicci (lieDerivMetric X (fun _ => minkowskiMetric)) x = 0`. -/
theorem linearizedRicci_lieDerivMetric_minkowski_eq_zero
    {X : Spacetime4 → Spacetime4} {x : Spacetime4}
    (hX : ∀ α : Fin 4, ContDiffAt ℝ 3 (fun y => X y α) x) :
    linearizedRicci (lieDerivMetric X (fun _ => minkowskiMetric)) x = 0 := by
  let h : Spacetime4 → MetricTensor4 := lieDerivMetric X (fun _ => minkowskiMetric)
  have hh_entry : ∀ y μ ν,
      h y μ ν = minkowskiMetric μ μ * partialDeriv (fun z => X z μ) ν y +
        minkowskiMetric ν ν * partialDeriv (fun z => X z ν) μ y := by
    intro y μ ν
    simp only [h, lieDerivMetric, Matrix.of_apply, partialDeriv_const, mul_zero, zero_add]
    rw [Fin.sum_univ_four]
    fin_cases μ <;> fin_cases ν <;> simp [minkowskiMetric] <;> ring
  -- Near x, X is C³ at every point y in a neighborhood of x!
  have hX_nhds : ∀ α : Fin 4, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (fun z => X z α) y := by
    intro α
    exact (hX α).eventually (by norm_num) |>.mono fun y hy => hy.of_le (by norm_num)
  have hopen : ∀ᶠ y in 𝓝 x, ∀ α : Fin 4, ContDiffAt ℝ 2 (fun z => X z α) y := by
    rw [Filter.eventually_all]
    exact hX_nhds
  -- Key identity: linearizedChristoffel h y γ α β = ∂_β (∂_α X_γ) y in a neighborhood of x!
  have hchr_ev : ∀ γ α β : Fin 4,
      (fun y => linearizedChristoffel h y γ α β) =ᶠ[𝓝 x]
        fun y => partialDeriv (fun z => partialDeriv (fun w => X w γ) α z) β y := by
    intro γ α β
    filter_upwards [hopen] with y hy
    have hd1 : ∀ μ σ : Fin 4,
        DifferentiableAt ℝ (fun z => partialDeriv (fun w => X w μ) σ z) y := by
      intro μ σ
      let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (Pi.single σ (1 : ℝ))
      exact (L.contDiff.contDiffAt.comp y
        ((hy μ).fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    have hpd_h : ∀ μ ν σ : Fin 4,
        partialDeriv (fun z => h z μ ν) σ y =
          minkowskiMetric μ μ *
              partialDeriv (fun z => partialDeriv (fun w => X w μ) ν z) σ y +
            minkowskiMetric ν ν *
              partialDeriv (fun z => partialDeriv (fun w => X w ν) μ z) σ y := by
      intro μ ν σ
      have hfn : (fun z => h z μ ν) = fun z =>
          minkowskiMetric μ μ * partialDeriv (fun w => X w μ) ν z +
            minkowskiMetric ν ν * partialDeriv (fun w => X w ν) μ z := by
        funext z; exact hh_entry z μ ν
      rw [hfn, partialDeriv_add ((differentiableAt_const _).fun_mul (hd1 μ ν))
          ((differentiableAt_const _).fun_mul (hd1 ν μ)) σ,
        partialDeriv_const_mul _ (hd1 μ ν) σ,
        partialDeriv_const_mul _ (hd1 ν μ) σ]
    have hmink_off : ∀ δ : Fin 4, δ ≠ γ → minkowskiMetric γ δ = 0 :=
      fun δ hne => Matrix.diagonal_apply_ne _ (Ne.symm hne)
    have hmink_sq : minkowskiMetric γ γ * minkowskiMetric γ γ = 1 := by
      fin_cases γ <;> norm_num [minkowskiMetric]
    unfold linearizedChristoffel
    rw [Finset.sum_eq_single γ
      (fun δ _ hne => by rw [hmink_off δ hne, zero_mul])
      (fun hmem => False.elim (hmem (Finset.mem_univ γ)))]
    rw [hpd_h γ β α, hpd_h γ α β, hpd_h α β γ]
    have hc1 := partialDeriv_comm_of_contDiffAt (hy γ) β α
    have hc2 := partialDeriv_comm_of_contDiffAt (hy β) γ α
    have hc3 := partialDeriv_comm_of_contDiffAt (hy α) γ β
    rw [hc1, hc2, hc3]
    calc (1 / 2 : ℝ) * (minkowskiMetric γ γ *
          ((minkowskiMetric γ γ * partialDeriv (fun z => partialDeriv (fun w => X w γ) α z) β y +
              minkowskiMetric β β * partialDeriv (fun z => partialDeriv (fun w => X w β) α z) γ y) +
            (minkowskiMetric γ γ * partialDeriv (fun z => partialDeriv (fun w => X w γ) α z) β y +
              minkowskiMetric α α * partialDeriv (fun z => partialDeriv (fun w => X w α) β z) γ y) -
            (minkowskiMetric α α * partialDeriv (fun z => partialDeriv (fun w => X w α) β z) γ y +
              minkowskiMetric β β * partialDeriv (fun z => partialDeriv (fun w => X w β) α z) γ y)))
        = (minkowskiMetric γ γ * minkowskiMetric γ γ) *
            partialDeriv (fun z => partialDeriv (fun w => X w γ) α z) β y := by ring
      _ = partialDeriv (fun z => partialDeriv (fun w => X w γ) α z) β y := by
            rw [hmink_sq, one_mul]
  ext α β
  simp only [linearizedRicci, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun γ _ => ?_
  have h1 : partialDeriv (fun y => linearizedChristoffel h y γ α β) γ x =
      partialDeriv (fun y => partialDeriv (fun z => partialDeriv (fun w => X w γ) α z) β y) γ x := by
    rw [partialDeriv, partialDeriv, (hchr_ev γ α β).fderiv_eq]
  have h2 : partialDeriv (fun y => linearizedChristoffel h y γ α γ) β x =
      partialDeriv (fun y => partialDeriv (fun z => partialDeriv (fun w => X w γ) α z) γ y) β x := by
    rw [partialDeriv, partialDeriv, (hchr_ev γ α γ).fderiv_eq]
  rw [h1, h2]
  have hDX_c2 : ContDiffAt ℝ 2 (fun z => partialDeriv (fun w => X w γ) α z) x := by
    let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single α (1 : ℝ))
    exact L.contDiff.contDiffAt.comp x ((hX γ).fderiv_right (m := 2) (by norm_num))
  rw [partialDeriv_comm_of_contDiffAt hDX_c2 β γ, sub_self]

/-- Ambient linearized 4D Ricci vanishing `D Ric_η(fgVDNLinearWave)(x) = 0` everywhere on
`SpatialNonzero = {r > 0}`. -/
theorem linearizedRicci_fgVDNLinearWave_eq_zero {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) :
    linearizedRicci fgVDNLinearWave x = 0 := by
  let hG : Spacetime4 → MetricTensor4 := lieDerivMetric fgVDNGaugeVec (fun _ => minkowskiMetric)
  have hG_c2 : ∀ μ ν : Fin 4, ContDiffAt ℝ 2 (fun y => hG y μ ν) x := by
    intro μ ν
    have hX_pd : ∀ α κ : Fin 4,
        ContDiffAt ℝ 2 (fun y => partialDeriv (fun z => fgVDNGaugeVec z α) κ y) x := by
      intro α κ
      let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (Pi.single κ (1 : ℝ))
      exact L.contDiff.contDiffAt.comp x
        ((contDiffAt_fgVDNGaugeVec_coord 3 α hx).fderiv_right (m := 2) (by norm_num))
    have hrew : (fun y => hG y μ ν) =
        fun y => ∑ α : Fin 4,
          (minkowskiMetric α ν * partialDeriv (fun z => fgVDNGaugeVec z α) μ y +
            minkowskiMetric μ α * partialDeriv (fun z => fgVDNGaugeVec z α) ν y) := by
      funext y
      simp [hG, lieDerivMetric, partialDeriv_const]
    rw [hrew]
    exact ContDiffAt.sum fun α _ =>
      ((contDiffAt_const.mul (hX_pd α μ)).add (contDiffAt_const.mul (hX_pd α ν)))
  have hFG_c2 : ∀ μ ν : Fin 4, ContDiffAt ℝ 2 (fun y => fgAxialQuadrupoleWave y μ ν) x :=
    fun μ ν => contDiffAt_fgAxialQuadrupoleWave_entry 2 μ ν hx
  -- Additivity of linearizedChristoffel in a neighborhood of x:
  have hopen : ∀ᶠ y in 𝓝 x, y ∈ SpatialNonzero := spatialNonzero_mem_nhds hx
  have hchr_add : ∀ γ α β : Fin 4,
      (fun y => linearizedChristoffel fgVDNLinearWave y γ α β) =ᶠ[𝓝 x]
        fun y => linearizedChristoffel fgAxialQuadrupoleWave y γ α β +
          linearizedChristoffel hG y γ α β := by
    intro γ α β
    filter_upwards [hopen] with y hy
    have hdF : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun z => fgAxialQuadrupoleWave z μ ν) y :=
      fun μ ν => (contDiffAt_fgAxialQuadrupoleWave_entry 1 μ ν hy).differentiableAt one_ne_zero
    have hdG : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun z => hG z μ ν) y := by
      intro μ ν
      have hX_pd : ∀ α' κ : Fin 4,
          DifferentiableAt ℝ (fun z => partialDeriv (fun w => fgVDNGaugeVec w α') κ z) y := by
        intro α' κ
        let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (Pi.single κ (1 : ℝ))
        exact (L.contDiff.contDiffAt.comp y
          ((contDiffAt_fgVDNGaugeVec_coord 2 α' hy).fderiv_right (m := 1)
            (by norm_num))).differentiableAt one_ne_zero
      have hrew : (fun z => hG z μ ν) =
          fun z => ∑ α' : Fin 4,
            (minkowskiMetric α' ν * partialDeriv (fun w => fgVDNGaugeVec w α') μ z +
              minkowskiMetric μ α' * partialDeriv (fun w => fgVDNGaugeVec w α') ν z) := by
        funext z; simp [hG, lieDerivMetric, partialDeriv_const]
      rw [hrew]
      have hf4 : ∀ F : Fin 4 → Spacetime4 → ℝ,
          (∀ i, DifferentiableAt ℝ (F i) y) →
          DifferentiableAt ℝ (fun z => ∑ i : Fin 4, F i z) y := by
        intro F hF
        have hs : (fun z => ∑ i : Fin 4, F i z) =
            fun z => ((F 0 z + F 1 z) + F 2 z) + F 3 z := by
          funext z; rw [Fin.sum_univ_four]
        rw [hs]
        exact (((hF 0).fun_add (hF 1)).fun_add (hF 2)).fun_add (hF 3)
      exact hf4 _ fun α' =>
        ((differentiableAt_const _).fun_mul (hX_pd α' μ)).fun_add
          ((differentiableAt_const _).fun_mul (hX_pd α' ν))
    unfold linearizedChristoffel
    have hpd : ∀ μ ν σ : Fin 4,
        partialDeriv (fun z => fgVDNLinearWave z μ ν) σ y =
          partialDeriv (fun z => fgAxialQuadrupoleWave z μ ν) σ y +
            partialDeriv (fun z => hG z μ ν) σ y :=
      fun μ ν σ => partialDeriv_add (hdF μ ν) (hdG μ ν) σ
    simp only [hpd, Fin.sum_univ_four]
    ring
  have hfin4_diff : ∀ (T : Fin 4 → Spacetime4 → ℝ),
      (∀ δ : Fin 4, DifferentiableAt ℝ (T δ) x) →
      DifferentiableAt ℝ (fun y => ∑ δ : Fin 4, T δ y) x := by
    intro T hT
    have hs : (fun y => ∑ δ : Fin 4, T δ y) =
        fun y => ((T 0 y + T 1 y) + T 2 y) + T 3 y := by
      funext y; rw [Fin.sum_univ_four]
    rw [hs]
    exact (((hT 0).fun_add (hT 1)).fun_add (hT 2)).fun_add (hT 3)
  have hchrF_diff : ∀ γ α β : Fin 4,
      DifferentiableAt ℝ (fun y => linearizedChristoffel fgAxialQuadrupoleWave y γ α β) x := by
    intro γ α β
    have hd1 : ∀ μ ν σ : Fin 4,
        DifferentiableAt ℝ (fun y => partialDeriv (fun z => fgAxialQuadrupoleWave z μ ν) σ y) x := by
      intro μ ν σ
      let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (Pi.single σ (1 : ℝ))
      exact (L.contDiff.contDiffAt.comp x
        ((hFG_c2 μ ν).fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    unfold linearizedChristoffel
    exact (differentiableAt_const _).fun_mul (hfin4_diff _ fun δ =>
      (differentiableAt_const _).fun_mul
        (((hd1 δ β α).fun_add (hd1 δ α β)).fun_sub (hd1 α β δ)))
  have hchrG_diff : ∀ γ α β : Fin 4,
      DifferentiableAt ℝ (fun y => linearizedChristoffel hG y γ α β) x := by
    intro γ α β
    have hd1 : ∀ μ ν σ : Fin 4,
        DifferentiableAt ℝ (fun y => partialDeriv (fun z => hG z μ ν) σ y) x := by
      intro μ ν σ
      let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (Pi.single σ (1 : ℝ))
      exact (L.contDiff.contDiffAt.comp x
        ((hG_c2 μ ν).fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    unfold linearizedChristoffel
    exact (differentiableAt_const _).fun_mul (hfin4_diff _ fun δ =>
      (differentiableAt_const _).fun_mul
        (((hd1 δ β α).fun_add (hd1 δ α β)).fun_sub (hd1 α β δ)))
  have hG_ric0 : linearizedRicci hG x = 0 :=
    linearizedRicci_lieDerivMetric_minkowski_eq_zero fun α =>
      contDiffAt_fgVDNGaugeVec_coord 3 α hx
  have hF_ric0 : linearizedRicci fgAxialQuadrupoleWave x = 0 :=
    linearizedRicci_fgAxialQuadrupoleWave_eq_zero hx
  ext α β
  have hadd_entry : linearizedRicci fgVDNLinearWave x α β =
      linearizedRicci fgAxialQuadrupoleWave x α β + linearizedRicci hG x α β := by
    simp only [linearizedRicci, Matrix.of_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have e1 : partialDeriv (fun y => linearizedChristoffel fgVDNLinearWave y γ α β) γ x =
        partialDeriv (fun y => linearizedChristoffel fgAxialQuadrupoleWave y γ α β) γ x +
          partialDeriv (fun y => linearizedChristoffel hG y γ α β) γ x := by
      rw [partialDeriv, (hchr_add γ α β).fderiv_eq, ← partialDeriv,
        partialDeriv_add (hchrF_diff γ α β) (hchrG_diff γ α β) γ]
    have e2 : partialDeriv (fun y => linearizedChristoffel fgVDNLinearWave y γ α γ) β x =
        partialDeriv (fun y => linearizedChristoffel fgAxialQuadrupoleWave y γ α γ) β x +
          partialDeriv (fun y => linearizedChristoffel hG y γ α γ) β x := by
      rw [partialDeriv, (hchr_add γ α γ).fderiv_eq, ← partialDeriv,
        partialDeriv_add (hchrF_diff γ α γ) (hchrG_diff γ α γ) β]
    rw [e1, e2]
    ring
  rw [hadd_entry, hF_ric0, hG_ric0]
  simp

/-- Domain-intrinsic linearized 4D Ricci vanishing
`linearizedRicciWithin SelfSimilarDoubleCone fgVDNLinearWave x = 0` everywhere on
`SelfSimilarDoubleCone` (including both boundary null cones `IncomingNullCone` and
`OutgoingNullCone`). -/
theorem linearizedRicciWithin_fgVDNLinearWave_eq_zero {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleCone) :
    linearizedRicciWithin SelfSimilarDoubleCone fgVDNLinearWave x = 0 := by
  have hchr_eq : ∀ y ∈ SelfSimilarDoubleCone, ∀ γ α β : Fin 4,
      linearizedChristoffelWithin SelfSimilarDoubleCone fgVDNLinearWave y γ α β =
        linearizedChristoffel fgVDNLinearWave y γ α β := by
    intro y hy γ α β
    unfold linearizedChristoffelWithin linearizedChristoffel
    congr 1
    refine Finset.sum_congr rfl fun δ _ => ?_
    have hd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun z => fgVDNLinearWave z μ ν) y :=
      fun μ ν => (contDiffAt_fgVDNLinearWave_entry 1 μ ν hy.1).differentiableAt one_ne_zero
    rw [partialDerivWithin_cone_eq_partialDeriv_of_differentiableAt hy (hd δ β) α,
      partialDerivWithin_cone_eq_partialDeriv_of_differentiableAt hy (hd δ α) β,
      partialDerivWithin_cone_eq_partialDeriv_of_differentiableAt hy (hd α β) δ]
  have hd_amb : ∀ γ α β : Fin 4,
      DifferentiableAt ℝ (fun y => linearizedChristoffel fgVDNLinearWave y γ α β) x := by
    intro γ α β
    have hd1 : ∀ μ ν σ : Fin 4,
        DifferentiableAt ℝ (fun y => partialDeriv (fun z => fgVDNLinearWave z μ ν) σ y) x := by
      intro μ ν σ
      let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (Pi.single σ (1 : ℝ))
      exact (L.contDiff.contDiffAt.comp x
        ((contDiffAt_fgVDNLinearWave_entry 2 μ ν hx.1).fderiv_right (m := 1)
          (by norm_num))).differentiableAt one_ne_zero
    have hfin4_diff : ∀ (T : Fin 4 → Spacetime4 → ℝ),
        (∀ δ : Fin 4, DifferentiableAt ℝ (T δ) x) →
        DifferentiableAt ℝ (fun y => ∑ δ : Fin 4, T δ y) x := by
      intro T hT
      have hs : (fun y => ∑ δ : Fin 4, T δ y) =
          fun y => ((T 0 y + T 1 y) + T 2 y) + T 3 y := by
        funext y; rw [Fin.sum_univ_four]
      rw [hs]
      exact (((hT 0).fun_add (hT 1)).fun_add (hT 2)).fun_add (hT 3)
    unfold linearizedChristoffel
    exact (differentiableAt_const _).fun_mul (hfin4_diff _ fun δ =>
      (differentiableAt_const _).fun_mul
        (((hd1 δ β α).fun_add (hd1 δ α β)).fun_sub (hd1 α β δ)))
  ext α β
  have hsum :
      linearizedRicciWithin SelfSimilarDoubleCone fgVDNLinearWave x α β =
        linearizedRicci fgVDNLinearWave x α β := by
    simp only [linearizedRicciWithin, linearizedRicci, Matrix.of_apply]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hc1 : fderivWithin ℝ
        (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone fgVDNLinearWave y γ α β)
        SelfSimilarDoubleCone x =
        fderivWithin ℝ (fun y => linearizedChristoffel fgVDNLinearWave y γ α β)
        SelfSimilarDoubleCone x :=
      fderivWithin_congr (fun y hy => hchr_eq y hy γ α β) (hchr_eq x hx γ α β)
    have hc2 : fderivWithin ℝ
        (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone fgVDNLinearWave y γ α γ)
        SelfSimilarDoubleCone x =
        fderivWithin ℝ (fun y => linearizedChristoffel fgVDNLinearWave y γ α γ)
        SelfSimilarDoubleCone x :=
      fderivWithin_congr (fun y hy => hchr_eq y hy γ α γ) (hchr_eq x hx γ α γ)
    rw [partialDerivWithin, hc1, ← partialDerivWithin,
      partialDerivWithin_cone_eq_partialDeriv_of_differentiableAt hx (hd_amb γ α β) γ,
      partialDerivWithin, hc2, ← partialDerivWithin,
      partialDerivWithin_cone_eq_partialDeriv_of_differentiableAt hx (hd_amb γ α γ) β]
  rw [hsum, linearizedRicci_fgVDNLinearWave_eq_zero hx.1, Matrix.zero_apply]

/-- Degree-0 dilation invariance `fgVDNLinearWave (c • x) = fgVDNLinearWave x` for all `c > 0`
and `x ∈ SpatialNonzero`. -/
theorem fgVDNLinearWave_smul {x : Spacetime4} (hx : x ∈ SpatialNonzero)
    {c : ℝ} (hc : 0 < c) :
    fgVDNLinearWave (c • x) = fgVDNLinearWave x := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hr2_smul : ∀ z : Spacetime4, spatialRadiusSq (c • z) = c ^ 2 * spatialRadiusSq z := by
    intro z; simp [spatialRadiusSq, Pi.smul_apply, smul_eq_mul]; ring
  have hr_smul : ∀ z : Spacetime4, spatialRadius (c • z) = c * spatialRadius z := by
    intro z
    rw [spatialRadius, hr2_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc)]
    rfl
  have hPhi_smul : ∀ z : Spacetime4,
      fgVShiftCartesianAngle (c • z) = fgVShiftCartesianAngle z := by
    intro z
    by_cases hz : spatialRadiusSq z = 0
    · simp [fgVShiftCartesianAngle, hr2_smul, hz]
    · simp only [fgVShiftCartesianAngle, hr2_smul, hr_smul, Pi.smul_apply, smul_eq_mul]
      field_simp [hc_ne, hz]
  have hX_smul : ∀ z : Spacetime4, fgVDNGaugeVec (c • z) = c • fgVDNGaugeVec z := by
    intro z
    ext α
    fin_cases α <;>
      simp [fgVDNGaugeVec, azimuthalKillingVec, hPhi_smul, Pi.smul_apply, smul_eq_mul] <;>
      ring
  have hpd_X : ∀ α μ : Fin 4,
      partialDeriv (fun y => fgVDNGaugeVec y α) μ (c • x) =
        partialDeriv (fun y => fgVDNGaugeVec y α) μ x := by
    intro α μ
    let S : Spacetime4 →L[ℝ] Spacetime4 := c • ContinuousLinearMap.id ℝ Spacetime4
    have hS_has : HasFDerivAt (fun y : Spacetime4 => S y) S x := S.hasFDerivAt
    have hS_eq : ∀ y : Spacetime4, S y = c • y := fun _ => rfl
    have hcx_sp : c • x ∈ SpatialNonzero := by
      change 0 < spatialRadiusSq (c • x)
      rw [hr2_smul]
      exact mul_pos (sq_pos_of_pos hc) hx
    have hd_cx : DifferentiableAt ℝ (fun y => fgVDNGaugeVec y α) (c • x) :=
      (contDiffAt_fgVDNGaugeVec_coord 1 α hcx_sp).differentiableAt one_ne_zero
    have hcomp_eq : (fun y : Spacetime4 => fgVDNGaugeVec (S y) α) =
        fun y => c * fgVDNGaugeVec y α := by
      funext y
      rw [hS_eq]
      have h := congr_fun (hX_smul y) α
      simpa [Pi.smul_apply, smul_eq_mul] using h
    have h1 : HasFDerivAt (fun y : Spacetime4 => fgVDNGaugeVec (S y) α)
        ((fderiv ℝ (fun y => fgVDNGaugeVec y α) (c • x)).comp S) x := by
      have hd_S : DifferentiableAt ℝ (fun y => fgVDNGaugeVec y α) (S x) := hd_cx
      exact hd_S.hasFDerivAt.comp x hS_has
    have hd_x : DifferentiableAt ℝ (fun y => fgVDNGaugeVec y α) x :=
      (contDiffAt_fgVDNGaugeVec_coord 1 α hx).differentiableAt one_ne_zero
    have h2 : HasFDerivAt (fun y : Spacetime4 => c * fgVDNGaugeVec y α)
        (c • fderiv ℝ (fun y => fgVDNGaugeVec y α) x) x :=
      hd_x.hasFDerivAt.const_mul c
    rw [hcomp_eq] at h1
    have hfeq := h1.unique h2
    have happ := congr_arg (fun L : Spacetime4 →L[ℝ] ℝ => L (Pi.single μ 1)) hfeq
    have hS_single : S (Pi.single μ 1) = c • Pi.single μ 1 := rfl
    simp only [ContinuousLinearMap.comp_apply, hS_single, map_smul,
      smul_apply, smul_eq_mul] at happ
    exact mul_left_cancel₀ hc_ne happ
  have hFG_smul : fgAxialQuadrupoleWave (c • x) = fgAxialQuadrupoleWave x := by
    have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
    have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
    ext μ ν
    rw [fgAxialQuadrupoleWave_eq_num_div, fgAxialQuadrupoleWave_eq_num_div]
    fin_cases μ <;> fin_cases ν <;>
      (simp [fgQuadrupoleNum, fgWaveFactor1Num, fgPolyA, fgPolyB, azimCoord,
         hr2_smul, hr_smul, Pi.smul_apply, smul_eq_mul]
       try field_simp [hc_ne, hr_ne])
  ext μ ν
  simp only [fgVDNLinearWave, Matrix.add_apply, hFG_smul,
    lieDerivMetric, Matrix.of_apply, partialDeriv_const, mul_zero, zero_add, hpd_X]

/-- Exact homothetic self-similarity
`lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec fgVDNLinearWave x = (2 : ℝ) • fgVDNLinearWave x`
everywhere on `SelfSimilarDoubleCone`. -/
theorem lieDerivMetricWithin_fgVDNLinearWave {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleCone) :
    lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec fgVDNLinearWave x =
      (2 : ℝ) • fgVDNLinearWave x := by
  ext μ ν
  rw [lieDerivMetricWithin_homotheticVec_apply _ (uniqueDiffOn_selfSimilarDoubleCone x hx)]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hd : DifferentiableAt ℝ (fun y => fgVDNLinearWave y μ ν) x :=
    (contDiffAt_fgVDNLinearWave_entry 1 μ ν hx.1).differentiableAt one_ne_zero
  have hsum_eq :
      (∑ α : Fin 4, x α *
        partialDerivWithin SelfSimilarDoubleCone (fun y => fgVDNLinearWave y μ ν) α x) =
      fderiv ℝ (fun y => fgVDNLinearWave y μ ν) x x := by
    have hx_decomp : x = ∑ α : Fin 4, x α • Pi.single α (1 : ℝ) := by
      ext β; simp [Pi.single_apply]
    conv_rhs => arg 2; rw [hx_decomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [partialDerivWithin_cone_eq_partialDeriv_of_differentiableAt hx hd α,
      map_smul, smul_eq_mul]
    rfl
  let Lray : ℝ →L[ℝ] Spacetime4 :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) x
  have hray_fd : HasFDerivAt (fun s : ℝ => Lray s) Lray 1 := Lray.hasFDerivAt
  have h1x : Lray 1 = x := by simp [Lray]
  have hd1 := hd.hasFDerivAt
  rw [← h1x] at hd1
  have hcomp_fd := hd1.comp (1 : ℝ) hray_fd
  have hev : ((fun y => fgVDNLinearWave y μ ν) ∘ (fun s : ℝ => Lray s)) =ᶠ[𝓝 (1 : ℝ)]
      fun _ => fgVDNLinearWave x μ ν := by
    filter_upwards [lt_mem_nhds zero_lt_one] with s hs
    dsimp [Function.comp, Lray]
    exact congr_fun (congr_fun (fgVDNLinearWave_smul hx.1 hs) μ) ν
  have hconst_fd := hasFDerivAt_const (𝕜 := ℝ) (fgVDNLinearWave x μ ν) (1 : ℝ)
  have hfeq := hcomp_fd.unique (hconst_fd.congr_of_eventuallyEq hev)
  have h1 := congr_arg (fun T : ℝ →L[ℝ] ℝ => T 1) hfeq
  have hzero : fderiv ℝ (fun y => fgVDNLinearWave y μ ν) x x = 0 := by
    rw [h1x] at h1
    simpa [Lray] using h1
  rw [hsum_eq, hzero, zero_add]

end

end TruthMines.SelfSimilarVacuumTwist
