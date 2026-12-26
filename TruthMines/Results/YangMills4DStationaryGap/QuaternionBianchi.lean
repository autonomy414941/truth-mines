/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.EulerLagrange

/-!
# `SU(2) ≅ S³` Quaternion Isomorphism, Covariant Divergence, and the 3-Cube Lattice Bianchi Bound

Establishes for `SUN 2` link configurations on `ℤ⁴`:
1. Exact unit-quaternion isomorphism `su2QuatVec : SUN 2 → (Fin 4 → ℝ)` with Pythagorean norm
   identity `su2Re_sq_add_sum_su2Im_sq`, plaquette defect identity `sum_su2Im_plaquette_sq_eq`,
   adjoint `SO(3)` norm preservation `sum_su2Im_sq_conj`, and Euclidean chord identity
   `quatDistSq_eq_two_sub_two_su2Re`;
2. Parallel-transported covariant divergence form `sum_covariant_su2Im_eq_zero` of the 6-plaquette
   Euler–Lagrange equation;
3. Exact 6-face non-Abelian 3-cube Bianchi product identity `cube3Bianchi_product_eq_one` for any
   group `G` and the sharp `√3 / 2` hexagon isoperimetric bound `cube3Bianchi_im_sq_le` bounding the
   squared 3-cube discrete exterior derivative of `su2Im` by `3 * (∑_{i : Fin 6} d_i) ^ 2`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators Matrix

/-- Normalized real trace coordinate `(1/2) Re tr(M)` of `M ∈ SU(2)`. -/
noncomputable def su2Re (M : SUN 2) : ℝ :=
  M.1.trace.re / 2

/-- Unit-quaternion coordinate vector `(su2Re M, su2Im 0 M, su2Im 1 M, su2Im 2 M) ∈ ℝ⁴` of `M ∈ SU(2)`. -/
noncomputable def su2QuatVec (M : SUN 2) : Fin 4 → ℝ
  | 0 => su2Re M
  | 1 => su2Im 0 M
  | 2 => su2Im 1 M
  | 3 => su2Im 2 M

private theorem su2_adjugate_eq_conjTranspose (M : SUN 2) :
    !![M.1 1 1, -M.1 0 1; -M.1 1 0, M.1 0 0] = (M.1)ᴴ := by
  rcases Matrix.mem_specialUnitaryGroup_iff.mp M.2 with ⟨hU, hdet⟩
  have hdet2 : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rwa [Matrix.det_fin_two] at hdet
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![M.1 1 1, -M.1 0 1; -M.1 1 0, M.1 0 0]
  have hMB : M.1 * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    · exact hdet2
    · ring
    · ring
    · linear_combination hdet2
  have hHM : (M.1)ᴴ * M.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
  calc B = ((M.1)ᴴ * M.1) * B := by rw [hHM, Matrix.one_mul]
    _ = (M.1)ᴴ * (M.1 * B) := Matrix.mul_assoc _ _ _
    _ = (M.1)ᴴ := by rw [hMB, Matrix.mul_one]

theorem su2_entry_one_one (M : SUN 2) : M.1 1 1 = star (M.1 0 0) := by
  have h := congrFun (congrFun (su2_adjugate_eq_conjTranspose M) 0) 0
  simpa [Matrix.conjTranspose_apply] using h

theorem su2_entry_one_zero (M : SUN 2) : M.1 1 0 = -star (M.1 0 1) := by
  have h := congrFun (congrFun (su2_adjugate_eq_conjTranspose M) 0) 1
  have h' : -M.1 0 1 = star (M.1 1 0) := by
    simpa [Matrix.conjTranspose_apply] using h
  have h'' := congrArg star h'
  simpa using h''.symm

theorem su2_normSq_entries (M : SUN 2) :
    (M.1 0 0).re ^ 2 + (M.1 0 0).im ^ 2 + (M.1 0 1).re ^ 2 + (M.1 0 1).im ^ 2 = 1 := by
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp M.2).2
  rw [Matrix.det_fin_two, su2_entry_one_one M, su2_entry_one_zero M] at hdet
  have hre := congrArg Complex.re hdet
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re] at hre
  linarith

theorem su2Re_eq_entry (M : SUN 2) : su2Re M = (M.1 0 0).re := by
  unfold su2Re
  rw [Matrix.trace_fin_two, su2_entry_one_one M]
  simp [Complex.add_re]

theorem su2Im_zero_eq_entry (M : SUN 2) : su2Im 0 M = (M.1 0 0).im := by
  unfold su2Im su2Gen
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, su2_entry_one_one M,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im]
  ring

theorem su2Im_one_eq_entry (M : SUN 2) : su2Im 1 M = (M.1 0 1).re := by
  unfold su2Im su2Gen
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, su2_entry_one_zero M,
    Complex.add_re, Complex.mul_re, Complex.one_re, Complex.one_im, Complex.zero_re,
    Complex.zero_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im]
  ring

theorem su2Im_two_eq_entry (M : SUN 2) : su2Im 2 M = (M.1 0 1).im := by
  unfold su2Im su2Gen
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, su2_entry_one_zero M,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im]
  ring

/-- Unit-sphere Pythagorean identity `su2Re(M)² + ∑_{c=0}^2 su2Im_c(M)² = 1` on `SU(2) ≅ S³`. -/
theorem su2Re_sq_add_sum_su2Im_sq (M : SUN 2) :
    su2Re M ^ 2 + ∑ c : Fin 3, su2Im c M ^ 2 = 1 := by
  rw [Fin.sum_univ_three, su2Re_eq_entry, su2Im_zero_eq_entry,
    su2Im_one_eq_entry, su2Im_two_eq_entry]
  linarith [su2_normSq_entries M]

theorem sum_su2QuatVec_sq (M : SUN 2) :
    ∑ m : Fin 4, su2QuatVec M m ^ 2 = 1 := by
  rw [Fin.sum_univ_four]
  simpa [su2QuatVec, Fin.sum_univ_three, add_assoc] using su2Re_sq_add_sum_su2Im_sq M

theorem sum_su2Im_sq_eq_defect (M : SUN 2) :
    ∑ c : Fin 3, su2Im c M ^ 2 = (1 - su2Re M) * (2 - (1 - su2Re M)) := by
  have h := su2Re_sq_add_sum_su2Im_sq M
  linarith

theorem plaquetteDefectZ4_su2_eq (U : LinkField (SUN 2)) (p : PlaquetteZ4) :
    plaquetteDefectZ4 U p = 1 - su2Re (plaquetteHolonomyZ4 U p) := by
  unfold plaquetteDefectZ4 su2Re
  norm_num

theorem sum_su2Im_plaquette_sq_eq (U : LinkField (SUN 2)) (p : PlaquetteZ4) :
    ∑ c : Fin 3, su2Im c (plaquetteHolonomyZ4 U p) ^ 2 =
      plaquetteDefectZ4 U p * (2 - plaquetteDefectZ4 U p) := by
  rw [plaquetteDefectZ4_su2_eq]
  exact sum_su2Im_sq_eq_defect (plaquetteHolonomyZ4 U p)

@[simp] theorem su2Re_inv (M : SUN 2) : su2Re M⁻¹ = su2Re M := by
  have h : (M⁻¹).1 = (M.1)ᴴ := rfl
  unfold su2Re
  rw [h, Matrix.trace_conjTranspose]
  simp

@[simp] theorem su2Im_inv (c : Fin 3) (M : SUN 2) : su2Im c M⁻¹ = -su2Im c M := by
  fin_cases c
  · change su2Im 0 M⁻¹ = -su2Im 0 M
    rw [su2Im_zero_eq_entry, su2Im_zero_eq_entry]
    have h : (M⁻¹).1 0 0 = star (M.1 0 0) := rfl
    rw [h]; simp
  · change su2Im 1 M⁻¹ = -su2Im 1 M
    rw [su2Im_one_eq_entry, su2Im_one_eq_entry]
    have h : (M⁻¹).1 0 1 = star (M.1 1 0) := rfl
    rw [h, su2_entry_one_zero M]; simp
  · change su2Im 2 M⁻¹ = -su2Im 2 M
    rw [su2Im_two_eq_entry, su2Im_two_eq_entry]
    have h : (M⁻¹).1 0 1 = star (M.1 1 0) := rfl
    rw [h, su2_entry_one_zero M]; simp

@[simp] theorem su2Re_conj (g M : SUN 2) : su2Re (g * M * g⁻¹) = su2Re M := by
  unfold su2Re
  change ((g.1 * M.1) * (g⁻¹).1).trace.re / 2 = M.1.trace.re / 2
  rw [Matrix.trace_mul_comm]
  have hginv : (g⁻¹).1 * g.1 = 1 := by
    have h : (g⁻¹ * g).1 = (1 : SUN 2).1 := by rw [inv_mul_cancel]
    exact h
  rw [← Matrix.mul_assoc, hginv, Matrix.one_mul]

/-- Adjoint `SO(3)` norm invariance `‖Im(g M g⁻¹)‖² = ‖Im(M)‖²` on `SU(2)`. -/
theorem sum_su2Im_sq_conj (g M : SUN 2) :
    ∑ c : Fin 3, su2Im c (g * M * g⁻¹) ^ 2 = ∑ c : Fin 3, su2Im c M ^ 2 := by
  rw [sum_su2Im_sq_eq_defect, sum_su2Im_sq_eq_defect, su2Re_conj]

/-- Skew-orthogonal quaternion multiplier `L_u : ℝ⁴ → ℝ⁴` associated to `u ∈ ℝ³`. -/
def quatSkew (u : Fin 3 → ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => -(u 0 * q 1 + u 1 * q 2 + u 2 * q 3)
  | 1 => u 0 * q 0 - u 2 * q 2 + u 1 * q 3
  | 2 => u 1 * q 0 + u 2 * q 1 - u 0 * q 3
  | 3 => u 2 * q 0 - u 1 * q 1 + u 0 * q 2

theorem quatSkew_sub (u : Fin 3 → ℝ) (p q : Fin 4 → ℝ) (m : Fin 4) :
    quatSkew u p m - quatSkew u q m = quatSkew u (fun k => p k - q k) m := by
  fin_cases m <;> dsimp [quatSkew] <;> ring

theorem quatSkew_skew (u : Fin 3 → ℝ) (p q : Fin 4 → ℝ) :
    ∑ m : Fin 4, q m * quatSkew u p m = -∑ m : Fin 4, p m * quatSkew u q m := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  dsimp [quatSkew]
  ring

theorem sum_quatSkew_sq (u : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    ∑ m : Fin 4, quatSkew u q m ^ 2 =
      (∑ c : Fin 3, u c ^ 2) * (∑ m : Fin 4, q m ^ 2) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_three]
  dsimp [quatSkew]
  ring

theorem su2Re_mul_inv_eq_dot (M₁ M₂ : SUN 2) :
    su2Re (M₁ * M₂⁻¹) = ∑ m : Fin 4, su2QuatVec M₁ m * su2QuatVec M₂ m := by
  rw [Fin.sum_univ_four]
  dsimp [su2QuatVec]
  rw [su2Re_eq_entry (M₁ * M₂⁻¹), su2Re_eq_entry M₁, su2Re_eq_entry M₂,
    su2Im_zero_eq_entry M₁, su2Im_zero_eq_entry M₂,
    su2Im_one_eq_entry M₁, su2Im_one_eq_entry M₂,
    su2Im_two_eq_entry M₁, su2Im_two_eq_entry M₂]
  change ((M₁.1 * (M₂.1)ᴴ) 0 0).re = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem quatDistSq_eq_two_sub_two_su2Re (M₁ M₂ : SUN 2) :
    ∑ m : Fin 4, (su2QuatVec M₁ m - su2QuatVec M₂ m) ^ 2 =
      2 * (1 - su2Re (M₁ * M₂⁻¹)) := by
  have h1 := sum_su2QuatVec_sq M₁
  have h2 := sum_su2QuatVec_sq M₂
  have hdot := su2Re_mul_inv_eq_dot M₁ M₂
  have hexp : ∑ m : Fin 4, (su2QuatVec M₁ m - su2QuatVec M₂ m) ^ 2 =
      (∑ m : Fin 4, su2QuatVec M₁ m ^ 2) + (∑ m : Fin 4, su2QuatVec M₂ m ^ 2) -
        2 * (∑ m : Fin 4, su2QuatVec M₁ m * su2QuatVec M₂ m) := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]; ring
  linarith

theorem dot_su2Im_mul_inv_eq_skew (u : Fin 3 → ℝ) (M₁ M₂ : SUN 2) :
    ∑ c : Fin 3, u c * su2Im c (M₁ * M₂⁻¹) =
      ∑ m : Fin 4, su2QuatVec M₁ m * quatSkew u (su2QuatVec M₂) m := by
  rw [Fin.sum_univ_three, Fin.sum_univ_four]
  dsimp [su2QuatVec, quatSkew]
  rw [su2Re_eq_entry M₁, su2Re_eq_entry M₂,
    su2Im_zero_eq_entry M₁, su2Im_zero_eq_entry M₂,
    su2Im_one_eq_entry M₁, su2Im_one_eq_entry M₂,
    su2Im_two_eq_entry M₁, su2Im_two_eq_entry M₂,
    su2Im_zero_eq_entry (M₁ * M₂⁻¹), su2Im_one_eq_entry (M₁ * M₂⁻¹),
    su2Im_two_eq_entry (M₁ * M₂⁻¹)]
  change u 0 * ((M₁.1 * (M₂.1)ᴴ) 0 0).im + u 1 * ((M₁.1 * (M₂.1)ᴴ) 0 1).re +
      u 2 * ((M₁.1 * (M₂.1)ᴴ) 0 1).im = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    su2_entry_one_one M₂, su2_entry_one_zero M₂, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im]
  ring

/-- Exact parallel-transport relation between `backwardPlaquetteZ4` at `x₀` and
`orientedPlaquetteZ4` at `x₀ - e_ν`. -/
theorem backwardPlaquetteZ4_eq_conj_inv {G : Type*} [Group G]
    (U : LinkField G) (x₀ : SiteZ4) (μ₀ ν : Fin 4) :
    backwardPlaquetteZ4 U x₀ μ₀ ν =
      ((U (unShiftSiteZ4 x₀ ν, ν))⁻¹ *
        orientedPlaquetteZ4 U (unShiftSiteZ4 x₀ ν) μ₀ ν *
        U (unShiftSiteZ4 x₀ ν, ν))⁻¹ := by
  unfold backwardPlaquetteZ4 orientedPlaquetteZ4
  dsimp only
  rw [shiftSiteZ4_unShiftSiteZ4]
  group

/-- **Covariant Backward-Difference Form of the 6-Plaquette `SU(2)` Euler–Lagrange Equation**:
At every site `x₀ ∈ ℤ⁴`, link direction `μ₀ ∈ Fin 4`, and color `c ∈ Fin 3`, the sum over `ν ≠ μ₀`
of `Im_c(U_{μ₀,ν}(x₀)) - Im_c(U(x₀ - e_ν, ν)⁻¹ U_{μ₀,ν}(x₀ - e_ν) U(x₀ - e_ν, ν))` vanishes. -/
theorem sum_covariant_su2Im_eq_zero {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U)
    (x₀ : SiteZ4) (μ₀ : Fin 4) (c : Fin 3) :
    ∑ ν ∈ Finset.univ.erase μ₀,
      (su2Im c (orientedPlaquetteZ4 U x₀ μ₀ ν) -
        su2Im c ((U (unShiftSiteZ4 x₀ ν, ν))⁻¹ *
          orientedPlaquetteZ4 U (unShiftSiteZ4 x₀ ν) μ₀ ν *
          U (unShiftSiteZ4 x₀ ν, ν))) = 0 := by
  have hEL := sum_star_su2Im_eq_zero hstat x₀ μ₀ c
  have hterm : ∀ ν ∈ Finset.univ.erase μ₀,
      su2Im c (orientedPlaquetteZ4 U x₀ μ₀ ν) -
        su2Im c ((U (unShiftSiteZ4 x₀ ν, ν))⁻¹ *
          orientedPlaquetteZ4 U (unShiftSiteZ4 x₀ ν) μ₀ ν *
          U (unShiftSiteZ4 x₀ ν, ν)) =
      su2Im c (orientedPlaquetteZ4 U x₀ μ₀ ν) +
        su2Im c (backwardPlaquetteZ4 U x₀ μ₀ ν) := by
    intro ν _
    rw [backwardPlaquetteZ4_eq_conj_inv, su2Im_inv]
    ring
  rw [Finset.sum_congr rfl hterm]
  exact hEL

/-! ### Exact 6-Face Non-Abelian 3-Cube Lattice Bianchi Identity and Sharp `√3/2` Hexagon Bound -/

/-- Three-step axis-ordered parallel transport `U(x, a) * U(x + e_a, b) * U(x + e_a + e_b, d)`. -/
def threeStepPathZ4 {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4) (a b d : Fin 4) : G :=
  U (x, a) * U (shiftSiteZ4 x a, b) * U (shiftSiteZ4 (shiftSiteZ4 x a) b, d)

/-- The six cyclic 3-step body-diagonal paths `(μ,ν,ρ), (ν,μ,ρ), (ν,ρ,μ), (ρ,ν,μ), (ρ,μ,ν), (μ,ρ,ν)`
from `x` to `x + e_μ + e_ν + e_ρ` on a 3-cube `(x, μ, ν, ρ)`. -/
def cube3BodyPath {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4) (μ ν ρ : Fin 4) :
    Fin 6 → G
  | 0 => threeStepPathZ4 U x μ ν ρ
  | 1 => threeStepPathZ4 U x ν μ ρ
  | 2 => threeStepPathZ4 U x ν ρ μ
  | 3 => threeStepPathZ4 U x ρ ν μ
  | 4 => threeStepPathZ4 U x ρ μ ν
  | 5 => threeStepPathZ4 U x μ ρ ν

/-- Cyclic successor `i + 1 mod 6` on `Fin 6`. -/
def cycNext6 : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 0

/-- The six root-transported boundary plaquette holonomies `z_i * z_{i+1}⁻¹` of the 3-cube
`(x, μ, ν, ρ)`, all rooted at the inward corner `x`. -/
def cube3FaceHolonomy {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4) (μ ν ρ : Fin 4)
    (i : Fin 6) : G :=
  cube3BodyPath U x μ ν ρ i * (cube3BodyPath U x μ ν ρ (cycNext6 i))⁻¹

theorem cube3FaceHolonomy_zero {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4)
    (μ ν ρ : Fin 4) :
    cube3FaceHolonomy U x μ ν ρ 0 = orientedPlaquetteZ4 U x μ ν := by
  unfold cube3FaceHolonomy cube3BodyPath cycNext6 threeStepPathZ4 orientedPlaquetteZ4
  rw [shiftSiteZ4_comm x ν μ]
  group

theorem cube3FaceHolonomy_one {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4)
    (μ ν ρ : Fin 4) :
    cube3FaceHolonomy U x μ ν ρ 1 =
      U (x, ν) * orientedPlaquetteZ4 U (shiftSiteZ4 x ν) μ ρ * (U (x, ν))⁻¹ := by
  unfold cube3FaceHolonomy cube3BodyPath cycNext6 threeStepPathZ4 orientedPlaquetteZ4
  group

theorem cube3FaceHolonomy_two {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4)
    (μ ν ρ : Fin 4) :
    cube3FaceHolonomy U x μ ν ρ 2 = orientedPlaquetteZ4 U x ν ρ := by
  unfold cube3FaceHolonomy cube3BodyPath cycNext6 threeStepPathZ4 orientedPlaquetteZ4
  rw [shiftSiteZ4_comm x ρ ν]
  group

theorem cube3FaceHolonomy_three {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4)
    (μ ν ρ : Fin 4) :
    cube3FaceHolonomy U x μ ν ρ 3 =
      U (x, ρ) * (orientedPlaquetteZ4 U (shiftSiteZ4 x ρ) μ ν)⁻¹ * (U (x, ρ))⁻¹ := by
  unfold cube3FaceHolonomy cube3BodyPath cycNext6 threeStepPathZ4 orientedPlaquetteZ4
  group

theorem cube3FaceHolonomy_four {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4)
    (μ ν ρ : Fin 4) :
    cube3FaceHolonomy U x μ ν ρ 4 = (orientedPlaquetteZ4 U x μ ρ)⁻¹ := by
  unfold cube3FaceHolonomy cube3BodyPath cycNext6 threeStepPathZ4 orientedPlaquetteZ4
  rw [shiftSiteZ4_comm x ρ μ]
  group

theorem cube3FaceHolonomy_five {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4)
    (μ ν ρ : Fin 4) :
    cube3FaceHolonomy U x μ ν ρ 5 =
      U (x, μ) * (orientedPlaquetteZ4 U (shiftSiteZ4 x μ) ν ρ)⁻¹ * (U (x, μ))⁻¹ := by
  unfold cube3FaceHolonomy cube3BodyPath cycNext6 threeStepPathZ4 orientedPlaquetteZ4
  group

/-- **Exact Non-Abelian 3-Cube Lattice Bianchi Identity**: for any group `G`, the ordered product
of the six root-transported boundary face holonomies of `(x, μ, ν, ρ)` equals `1`. -/
theorem cube3Bianchi_product_eq_one {G : Type*} [Group G] (U : LinkField G)
    (x : SiteZ4) (μ ν ρ : Fin 4) :
    cube3FaceHolonomy U x μ ν ρ 0 * cube3FaceHolonomy U x μ ν ρ 1 *
      cube3FaceHolonomy U x μ ν ρ 2 * cube3FaceHolonomy U x μ ν ρ 3 *
      cube3FaceHolonomy U x μ ν ρ 4 * cube3FaceHolonomy U x μ ν ρ 5 = 1 := by
  unfold cube3FaceHolonomy cycNext6
  group

/-- Sharp planar 6-gon isoperimetric sum-of-squares inequality (`multiplier norm = √3 / 2`):
`2 √3 ∑_{i=0}^5 (a_i b_{i+1} - b_i a_{i+1}) ≤ 3 ∑_{i=0}^5 ((a_i - a_{i+1})² + (b_i - b_{i+1})²)`. -/
theorem hexagon_planar_isoperimetric (a b : Fin 6 → ℝ) :
    2 * Real.sqrt 3 * ∑ i : Fin 6, (a i * b (cycNext6 i) - b i * a (cycNext6 i)) ≤
      3 * ∑ i : Fin 6, ((a i - a (cycNext6 i)) ^ 2 + (b i - b (cycNext6 i)) ^ 2) := by
  let s := Real.sqrt 3
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsos :
      3 * ∑ i : Fin 6, ((a i - a (cycNext6 i)) ^ 2 + (b i - b (cycNext6 i)) ^ 2) -
        2 * s * ∑ i : Fin 6, (a i * b (cycNext6 i) - b i * a (cycNext6 i)) =
      6 * (a 0 - a 1 / 2 - a 5 / 2 - s * b 1 / 6 + s * b 5 / 6) ^ 2 +
      (9 / 2) * (a 1 - 2 * a 2 / 3 - a 5 / 3 + 2 * s * b 0 / 9 - s * b 1 / 9 -
        2 * s * b 2 / 9 + s * b 5 / 9) ^ 2 +
      4 * (a 2 - 3 * a 3 / 4 - a 5 / 4 + s * b 0 / 6 + s * b 1 / 6 - s * b 2 / 6 -
        s * b 3 / 4 + s * b 5 / 12) ^ 2 +
      (15 / 4) * (a 3 - 4 * a 4 / 5 - a 5 / 5 + 2 * s * b 0 / 15 + 2 * s * b 1 / 15 +
        2 * s * b 2 / 15 - s * b 3 / 5 - 4 * s * b 4 / 15 + s * b 5 / 15) ^ 2 +
      (18 / 5) * (a 4 - a 5 + s * b 0 / 9 + s * b 1 / 9 + s * b 2 / 9 + s * b 3 / 9 -
        2 * s * b 4 / 9 - 2 * s * b 5 / 9) ^ 2 +
      (14 / 3) * (b 0 - 5 * b 1 / 7 + b 2 / 7 + b 3 / 7 + b 4 / 7 - 5 * b 5 / 7) ^ 2 +
      (16 / 7) * (b 1 - 5 * b 2 / 4 + b 3 / 2 + b 4 / 2 - 3 * b 5 / 4) ^ 2 +
      (b 2 - 2 * b 3 + 2 * b 4 - b 5) ^ 2 := by
    rw [Fin.sum_univ_six, Fin.sum_univ_six]
    dsimp [cycNext6]
    ring_nf
    rw [hs]
    ring
  have hnonneg : 0 ≤
      3 * ∑ i : Fin 6, ((a i - a (cycNext6 i)) ^ 2 + (b i - b (cycNext6 i)) ^ 2) -
        2 * s * ∑ i : Fin 6, (a i * b (cycNext6 i) - b i * a (cycNext6 i)) := by
    rw [hsos]
    positivity
  linarith

/-- **Sharp `SU(2)` 3-Cube Bianchi Residual Bound (`‖ΔΣ‖² ≤ 3 (∑_{p ⊂ ∂cube} d_p)²`)**:
For every `SU(2)` link field `U` and every 3-cube `(x, μ, ν, ρ)` on `ℤ⁴`, the squared Euclidean
norm of the 6-face imaginary holonomy sum (`-ΔΣ`) is bounded by `3` times the square of the sum
of the 6 face defects `1 - su2Re(P_i)`. -/
theorem cube3Bianchi_im_sq_le (U : LinkField (SUN 2)) (x : SiteZ4) (μ ν ρ : Fin 4) :
    ∑ c : Fin 3, (∑ i : Fin 6, su2Im c (cube3FaceHolonomy U x μ ν ρ i)) ^ 2 ≤
      3 * (∑ i : Fin 6, (1 - su2Re (cube3FaceHolonomy U x μ ν ρ i))) ^ 2 := by
  let z : Fin 6 → SUN 2 := cube3BodyPath U x μ ν ρ
  let q : Fin 6 → Fin 4 → ℝ := fun i => su2QuatVec (z i)
  let u : Fin 3 → ℝ := fun c => ∑ i : Fin 6, su2Im c (cube3FaceHolonomy U x μ ν ρ i)
  let nu : ℝ := Real.sqrt (∑ c : Fin 3, u c ^ 2)
  have hnu_sq : nu ^ 2 = ∑ c : Fin 3, u c ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun c _ => sq_nonneg (u c))
  by_cases hnu0 : nu = 0
  · have hsum0 : ∑ c : Fin 3, u c ^ 2 = 0 := by rw [← hnu_sq, hnu0, zero_pow (by norm_num)]
    rw [hsum0]
    positivity
  · have hnu_pos : 0 < nu := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnu0)
    have hcoord : ∀ m : Fin 4,
        2 * Real.sqrt 3 * ∑ i : Fin 6,
          ((nu * q i m) * quatSkew u (q (cycNext6 i)) m -
            quatSkew u (q i) m * (nu * q (cycNext6 i) m)) ≤
        3 * ∑ i : Fin 6,
          (((nu * q i m - nu * q (cycNext6 i) m) ^ 2) +
            (quatSkew u (q i) m - quatSkew u (q (cycNext6 i)) m) ^ 2) := fun m =>
      hexagon_planar_isoperimetric (fun i => nu * q i m) (fun i => quatSkew u (q i) m)
    have hsum_m := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun m _ => hcoord m
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_m
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))),
        Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))
          (t := (Finset.univ : Finset (Fin 6)))] at hsum_m
    have hlhs_i : ∀ i : Fin 6,
        ∑ m : Fin 4, ((nu * q i m) * quatSkew u (q (cycNext6 i)) m -
            quatSkew u (q i) m * (nu * q (cycNext6 i) m)) =
          2 * nu * (∑ c : Fin 3, u c * su2Im c (cube3FaceHolonomy U x μ ν ρ i)) := by
      intro i
      have h1 : ∑ m : Fin 4, ((nu * q i m) * quatSkew u (q (cycNext6 i)) m -
          quatSkew u (q i) m * (nu * q (cycNext6 i) m)) =
          nu * (∑ m : Fin 4, q i m * quatSkew u (q (cycNext6 i)) m -
            ∑ m : Fin 4, q (cycNext6 i) m * quatSkew u (q i) m) := by
        rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]; ring
      rw [h1, quatSkew_skew u (q i) (q (cycNext6 i)), sub_neg_eq_add, ← two_mul]
      have h2 := dot_su2Im_mul_inv_eq_skew u (z i) (z (cycNext6 i))
      dsimp [q, z] at h2 ⊢
      unfold cube3FaceHolonomy
      rw [← h2]
      ring
    have hrhs_i : ∀ i : Fin 6,
        ∑ m : Fin 4, (((nu * q i m - nu * q (cycNext6 i) m) ^ 2) +
            (quatSkew u (q i) m - quatSkew u (q (cycNext6 i)) m) ^ 2) =
          4 * nu ^ 2 * (1 - su2Re (cube3FaceHolonomy U x μ ν ρ i)) := by
      intro i
      have hsplit : ∑ m : Fin 4, (((nu * q i m - nu * q (cycNext6 i) m) ^ 2) +
            (quatSkew u (q i) m - quatSkew u (q (cycNext6 i)) m) ^ 2) =
          nu ^ 2 * (∑ m : Fin 4, (q i m - q (cycNext6 i) m) ^ 2) +
            ∑ m : Fin 4, quatSkew u (fun k => q i k - q (cycNext6 i) k) m ^ 2 := by
        have hq : ∀ m : Fin 4,
            (quatSkew u (q i) m - quatSkew u (q (cycNext6 i)) m) ^ 2 =
              quatSkew u (fun k => q i k - q (cycNext6 i) k) m ^ 2 := fun m => by
          rw [quatSkew_sub]
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun m _ => ?_; ring
        · exact Finset.sum_congr rfl fun m _ => hq m
      rw [hsplit, sum_quatSkew_sq, ← hnu_sq]
      have hd := quatDistSq_eq_two_sub_two_su2Re (z i) (z (cycNext6 i))
      dsimp [q, z] at hd ⊢
      unfold cube3FaceHolonomy
      rw [hd]
      ring
    rw [Finset.sum_congr rfl fun i _ => hlhs_i i,
        Finset.sum_congr rfl fun i _ => hrhs_i i,
        ← Finset.mul_sum, ← Finset.mul_sum] at hsum_m
    have hdot_u : ∑ i : Fin 6, ∑ c : Fin 3, u c * su2Im c (cube3FaceHolonomy U x μ ν ρ i) =
        nu ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      change ∑ c : Fin 3, u c * u c = nu ^ 2
      rw [hnu_sq]
      exact Finset.sum_congr rfl fun c _ => (sq (u c)).symm
    rw [hdot_u] at hsum_m
    -- Now `hsum_m : 2 * √3 * (2 * nu * nu²) ≤ 3 * (4 * nu² * D_sum)` (`D_sum ≥ 0`):
    let D_sum := ∑ i : Fin 6, (1 - su2Re (cube3FaceHolonomy U x μ ν ρ i))
    have hlin : 4 * Real.sqrt 3 * nu * nu ^ 2 ≤ 12 * nu ^ 2 * D_sum := by
      dsimp [D_sum]; linarith
    have hnu2_pos : 0 < nu ^ 2 := sq_pos_of_pos hnu_pos
    have hdiv : Real.sqrt 3 * nu ≤ 3 * D_sum := by
      have h1 : (Real.sqrt 3 * nu) * (4 * nu ^ 2) ≤ (3 * D_sum) * (4 * nu ^ 2) := by linarith
      exact le_of_mul_le_mul_right h1 (by positivity)
    have hD_nonneg : 0 ≤ 3 * D_sum :=
      le_trans (mul_nonneg (Real.sqrt_nonneg 3) (le_of_lt hnu_pos)) hdiv
    have hsq : (Real.sqrt 3 * nu) ^ 2 ≤ (3 * D_sum) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg 3) (le_of_lt hnu_pos)) hdiv 2
    have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hfin : 3 * nu ^ 2 ≤ 9 * D_sum ^ 2 := by
      calc 3 * nu ^ 2 = (Real.sqrt 3) ^ 2 * nu ^ 2 := by rw [hs3]
        _ = (Real.sqrt 3 * nu) ^ 2 := (mul_pow _ _ _).symm
        _ ≤ (3 * D_sum) ^ 2 := hsq
        _ = 9 * D_sum ^ 2 := by ring
    dsimp [D_sum] at hfin
    linarith

end TruthMines.Results.YangMills4DStationaryGap
