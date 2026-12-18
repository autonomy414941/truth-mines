module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TruthMines.VacuumTrappedSurfaces.Defs

/-!
# Scale invariance, diffeomorphism pullback invariance, and trapped Kasner spheres

This module proves:
1. **Round trapped `2`-spheres in locally constant Kasner cores**
   (`roundSphere3`, `kasnerMat3`, `isTrappedSurface3_of_eqOn_scaledKasner`):
   any round sphere `S_r = {x ∈ ℝ³ | ‖x‖² - r² = 0}` lying inside an open set where
   `(g, k) = (Λ² I₃, (Λ μ) diag(-2, -2, 1))` with `0 < Λ`, `0 < r`, and `2 < μ r` satisfies
   `IsTrappedSurface3 g k S_r Ω`.
2. **Homothetic scale invariance of the 3D Einstein vacuum constraints**
   (`SatisfiesVacuumConstraints3.constScale`):
   if `(g, k)` is differentiable and satisfies `SatisfiesVacuumConstraints3` on `Ω`, then
   `(c² • g, c • k)` satisfies `SatisfiesVacuumConstraints3` on `Ω` for every `c ≠ 0`.
3. **Diffeomorphism pullback invariance of the 3D Einstein vacuum constraints**
   (`pullbackSym2_3`, `SatisfiesVacuumConstraints3.pullback`):
   pulling back any `C²` solution `(g, k)` of `SatisfiesVacuumConstraints3` by a `C³` map
   `Φ : ℝ³ → ℝ³` with everywhere nonsingular Jacobian preserves `SatisfiesVacuumConstraints3`.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped ContDiff

namespace TruthMines.VacuumTrappedSurfaces

/-! ### 1. Basic coordinate partial derivative helpers on `Vec3` -/

lemma norm_sq_eq_sum_fin3 (x : Vec3) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

def coordCLM3 (i : Fin 3) : Vec3 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

lemma hasFDerivAt_coord3 (i : Fin 3) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 => y i) (coordCLM3 i) x :=
  (coordCLM3 i).hasFDerivAt

lemma basisVec3_apply (i j : Fin 3) :
    basisVec3 i j = if j = i then (1 : ℝ) else 0 := by
  simp [basisVec3, PiLp.single_apply, eq_comm]

lemma pderiv3_const (i : Fin 3) (c : ℝ) (x : Vec3) :
    pderiv3 i (fun _ : Vec3 => c) x = 0 := by
  simp [pderiv3]

lemma pderiv3_coord (i j : Fin 3) (x : Vec3) :
    pderiv3 i (fun y : Vec3 => y j) x = if j = i then 1 else 0 := by
  unfold pderiv3
  rw [(hasFDerivAt_coord3 j x).fderiv]
  change (basisVec3 i) j = _
  exact basisVec3_apply i j

lemma pderiv3_norm_sq_sub (i : Fin 3) (c : ℝ) (x : Vec3) :
    pderiv3 i (fun y : Vec3 => ‖y‖ ^ 2 - c) x = 2 * x i := by
  have hfn : (fun y : Vec3 => ‖y‖ ^ 2 - c) =
      fun y : Vec3 => ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) - c := by
    ext y; rw [norm_sq_eq_sum_fin3]
  rw [hfn]
  have hd0 : HasFDerivAt (fun y : Vec3 => (y 0) ^ 2) ((2 * x 0) • coordCLM3 0) x := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 0 x).pow 2
  have hd1 : HasFDerivAt (fun y : Vec3 => (y 1) ^ 2) ((2 * x 1) • coordCLM3 1) x := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 1 x).pow 2
  have hd2 : HasFDerivAt (fun y : Vec3 => (y 2) ^ 2) ((2 * x 2) • coordCLM3 2) x := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 2 x).pow 2
  have hd : HasFDerivAt (fun y : Vec3 => ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) - c)
      (((2 * x 0) • coordCLM3 0 + (2 * x 1) • coordCLM3 1 +
        (2 * x 2) • coordCLM3 2) - 0) x :=
    ((hd0.add hd1).add hd2).sub (hasFDerivAt_const c x)
  unfold pderiv3
  rw [hd.fderiv]
  change 2 * x 0 * basisVec3 i 0 + 2 * x 1 * basisVec3 i 1 + 2 * x 2 * basisVec3 i 2 - 0 = 2 * x i
  fin_cases i <;> simp [basisVec3_apply]

lemma pderiv3_pderiv3_norm_sq_sub (a b : Fin 3) (c : ℝ) (x : Vec3) :
    pderiv3 a (pderiv3 b (fun y : Vec3 => ‖y‖ ^ 2 - c)) x = if b = a then 2 else 0 := by
  have h1 : pderiv3 b (fun y : Vec3 => ‖y‖ ^ 2 - c) = fun y : Vec3 => 2 * y b := by
    ext y; exact pderiv3_norm_sq_sub b c y
  rw [h1]
  unfold pderiv3
  have hd : HasFDerivAt (fun y : Vec3 => 2 * y b) ((2 : ℝ) • coordCLM3 b) x :=
    (hasFDerivAt_coord3 b x).const_mul 2
  rw [hd.fderiv]
  change 2 * basisVec3 a b = _
  rw [basisVec3_apply]
  split_ifs <;> ring

/-! ### 2. Round `2`-sphere `ClosedSurface3` and trapped Kasner core theorem -/

/-- Smooth defining function `F_r(x) = ‖x‖² - r²` of the round `2`-sphere of radius `r > 0`. -/
def roundSphereDefiningFn3 (r : ℝ) (x : Vec3) : ℝ :=
  ‖x‖ ^ 2 - r ^ 2

lemma contDiff_roundSphereDefiningFn3 (r : ℝ) :
    ContDiff ℝ ∞ (roundSphereDefiningFn3 r) := by
  have hfn : roundSphereDefiningFn3 r =
      fun x : Vec3 => ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) - r ^ 2 := by
    ext x; simp [roundSphereDefiningFn3, norm_sq_eq_sum_fin3]
  rw [hfn]
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun x : Vec3 => (x i) ^ 2) :=
    (coordCLM3 i).contDiff.pow 2
  exact (((hc 0).add (hc 1)).add (hc 2)).sub contDiff_const

/-- The round `2`-sphere `{x ∈ ℝ³ | ‖x‖² - r² = 0}` of radius `r > 0` as a `ClosedSurface3`. -/
def roundSphere3 (r : ℝ) (hr : 0 < r) : ClosedSurface3 where
  definingFn := roundSphereDefiningFn3 r
  contDiff_definingFn := (contDiff_roundSphereDefiningFn3 r).of_le (by decide)
  compact_carrier := by
    have hcar : {x : Vec3 | roundSphereDefiningFn3 r x = 0} = Metric.sphere (0 : Vec3) r := by
      ext x
      simp only [Set.mem_ofPred, roundSphereDefiningFn3, Metric.mem_sphere, dist_zero_right]
      constructor
      · intro h
        have hsq : ‖x‖ ^ 2 = r ^ 2 := by linarith
        nlinarith [norm_nonneg x, hr]
      · intro h
        rw [h, sub_self]
    rw [hcar]
    exact isCompact_sphere (0 : Vec3) r
  nonempty_carrier := by
    refine ⟨r • basisVec3 0, ?_⟩
    change roundSphereDefiningFn3 r (r • basisVec3 0) = 0
    unfold roundSphereDefiningFn3
    rw [norm_sq_eq_sum_fin3]
    simp [basisVec3_apply]
  regular_carrier := by
    intro x hx
    have hnorm : ‖x‖ ^ 2 = r ^ 2 := by
      unfold roundSphereDefiningFn3 at hx; linarith
    have hsum : ∑ i : Fin 3, (pderiv3 i (roundSphereDefiningFn3 r) x) ^ 2 = 4 * r ^ 2 := by
      unfold roundSphereDefiningFn3
      simp only [pderiv3_norm_sq_sub, Fin.sum_univ_three]
      have hxyz := norm_sq_eq_sum_fin3 x
      linarith
    rw [hsum]
    positivity

lemma mem_roundSphere3_carrier_iff {r : ℝ} (hr : 0 < r) (x : Vec3) :
    x ∈ (roundSphere3 r hr).carrier ↔ ‖x‖ = r := by
  change roundSphereDefiningFn3 r x = 0 ↔ ‖x‖ = r
  unfold roundSphereDefiningFn3
  constructor
  · intro h
    nlinarith [norm_nonneg x, hr]
  · intro h
    rw [h, sub_self]

/-- Constant diagonal Kasner matrix `diag(-2, -2, 1)` satisfying `(tr K)² = (-3)² = 9 = |K|²`. -/
def kasnerMat3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-2, -2, 1]

lemma isSymm_kasnerMat3 : kasnerMat3.IsSymm := by
  unfold kasnerMat3
  exact Matrix.isSymm_diagonal _

/-- Local agreements of `C²` tensor fields on an open set preserve `pderiv3`, `christoffel3`,
`gradNorm3`, `unitNormal3`, `tangentialProj3`, `surfaceTrace3`, and `meanCurvature3`. -/
lemma pderiv3_eq_of_eventuallyEq {f₁ f₂ : Vec3 → ℝ} {x : Vec3}
    (h : f₁ =ᶠ[nhds x] f₂) (i : Fin 3) :
    pderiv3 i f₁ x = pderiv3 i f₂ x := by
  unfold pderiv3
  rw [h.fderiv_eq]

lemma christoffel3_eq_of_eqOn_open {g₁ g₂ : Sym2Field3} {U : Set Vec3}
    (hU : IsOpen U) (hg : Set.EqOn g₁ g₂ U) {x : Vec3} (hx : x ∈ U) (c a b : Fin 3) :
    christoffel3 g₁ x c a b = christoffel3 g₂ x c a b := by
  have hev : ∀ i j : Fin 3, (fun y => g₁ y i j) =ᶠ[nhds x] (fun y => g₂ y i j) := fun i j =>
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => by rw [hg hy]
  unfold christoffel3
  rw [hg hx]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pderiv3_eq_of_eventuallyEq (hev b d) a,
      pderiv3_eq_of_eventuallyEq (hev a d) b,
      pderiv3_eq_of_eventuallyEq (hev a b) d]

lemma christoffel3_const (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) (c a b : Fin 3) :
    christoffel3 (fun _ => M) x c a b = 0 := by
  simp [christoffel3, pderiv3_const]

lemma inv_smul_one_fin3 {s : ℝ} (hs : s ≠ 0) :
    (s • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = s⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- Every round `2`-sphere `roundSphere3 r hr` contained in an open ball `U ⊆ Ω` on which
`g(y) = Λ² I₃` and `k(y) = (Λ μ) kasnerMat3` with `0 < Λ`, `0 < μ`, and `2 < μ r` is strictly
trapped (`IsTrappedSurface3 g k (roundSphere3 r hr) Ω`). -/
theorem isTrappedSurface3_of_eqOn_scaledKasner
    {g k : Sym2Field3} {Ω U : Set Vec3}
    {r Λ μ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ) (htrap_rad : 2 < μ * r)
    (hU_open : IsOpen U) (hU_sub : U ⊆ Ω)
    (hS_sub : (roundSphere3 r hr).carrier ⊆ U)
    (hgU : ∀ y ∈ U, g y = (Λ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hkU : ∀ y ∈ U, k y = (Λ * μ) • kasnerMat3) :
    IsTrappedSurface3 g k (roundSphere3 r hr) Ω := by
  refine ⟨Subset.trans hS_sub hU_sub, fun x hxS => ?_⟩
  have hxU : x ∈ U := hS_sub hxS
  have hxnorm : ‖x‖ = r := (mem_roundSphere3_carrier_iff hr x).mp hxS
  have hxsq : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = r ^ 2 := by
    rw [← norm_sq_eq_sum_fin3, hxnorm]
  have hΛ2_ne : Λ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hΛ)
  have hginv : (g x)⁻¹ = (Λ ^ 2)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hgU x hxU, inv_smul_one_fin3 hΛ2_ne]
  let F : Vec3 → ℝ := (roundSphere3 r hr).definingFn
  have hF_def : F = roundSphereDefiningFn3 r := rfl
  have hdF : ∀ a : Fin 3, pderiv3 a F x = 2 * x a := fun a => by
    rw [hF_def]; exact pderiv3_norm_sq_sub a (r ^ 2) x
  have hddF : ∀ a b : Fin 3, pderiv3 a (pderiv3 b F) x = if b = a then 2 else 0 := fun a b => by
    rw [hF_def]; exact pderiv3_pderiv3_norm_sq_sub a b (r ^ 2) x
  have hchris : ∀ c a b : Fin 3, christoffel3 g x c a b = 0 := fun c a b => by
    rw [christoffel3_eq_of_eqOn_open hU_open
      (fun y hy => hgU y hy) hxU c a b, christoffel3_const]
  have hgrad : gradNorm3 g F x = 2 * r / Λ := by
    unfold gradNorm3
    rw [hginv]
    have hsum : (∑ a : Fin 3, ∑ b : Fin 3,
        ((Λ ^ 2)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b * pderiv3 a F x * pderiv3 b F x) =
        (2 * r / Λ) ^ 2 := by
      simp only [hdF, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three,
        Fin.isValue, ↓reduceIte, Fin.reduceEq]
      field_simp [ne_of_gt hΛ]
      nlinarith [hxsq]
    rw [hsum, Real.sqrt_sq (by positivity)]
  have hgrad_ne : gradNorm3 g F x ≠ 0 := by
    rw [hgrad]; positivity
  have hN : ∀ a : Fin 3, unitNormal3 g F x a = x a / (Λ * r) := fun a => by
    unfold unitNormal3
    rw [hginv, hgrad]
    simp only [hdF, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three]
    fin_cases a <;>
    · simp
      field_simp [ne_of_gt hΛ, ne_of_gt hr]
  have hP : ∀ a b : Fin 3,
      tangentialProj3 g F x a b =
        (if a = b then (Λ ^ 2)⁻¹ else 0) - (x a * x b) / (Λ ^ 2 * r ^ 2) := fun a b => by
    unfold tangentialProj3
    rw [hginv, hN a, hN b]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    congr 1
    field_simp [ne_of_gt hΛ, ne_of_gt hr]
  have hH : meanCurvature3 g F x = 2 / (Λ * r) := by
    unfold meanCurvature3
    rw [hgrad]
    simp only [hP, hddF, hchris, zero_mul, sum_const_zero, sub_zero, Fin.sum_univ_three]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add]
    field_simp [ne_of_gt hΛ, ne_of_gt hr]
    linarith [hxsq]
  have htr : surfaceTrace3 g k F x = (μ / Λ) * (-1 - 3 * (x 2) ^ 2 / r ^ 2) := by
    unfold surfaceTrace3
    rw [hkU x hxU]
    simp only [hP, kasnerMat3, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add]
    field_simp [ne_of_gt hΛ, ne_of_gt hr]
    nlinarith [hxsq]
  have hμ_pos : 0 < μ := by
    have : 0 < μ * r := lt_trans zero_lt_two htrap_rad
    exact pos_of_mul_pos_left this (le_of_lt hr)
  have htr_le : surfaceTrace3 g k F x ≤ -(μ / Λ) := by
    rw [htr]
    have hnonneg : 0 ≤ (μ / Λ) * (3 * (x 2) ^ 2 / r ^ 2) := by positivity
    linarith
  have hH_pos : 0 < 2 / (Λ * r) := by positivity
  have hgap : 2 / (Λ * r) < μ / Λ := by
    rw [div_lt_div_iff₀ (by positivity) hΛ]
    nlinarith
  rw [hH]
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Constant conformal scaling invariance `((c²) • g, c • k)` of `SatisfiesVacuumConstraints3` -/

lemma posDef_smul {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosDef) {s : ℝ} (hs : 0 < s) :
    (s • M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j
    have hij := congr_fun (congr_fun hM.1 i) j
    simpa [Matrix.conjTranspose_apply] using congr_arg (s * ·) hij
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hs (hM.2 hv)

lemma inv_smul_mat_fin3 (M : Matrix (Fin 3) (Fin 3) ℝ) {s : ℝ} (hs : s ≠ 0) :
    (s • M)⁻¹ = s⁻¹ • M⁻¹ := by
  by_cases hdet : IsUnit M.det
  · apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv M hdet,
        smul_smul, mul_inv_cancel₀ hs, one_smul]
  · have hdet0 : M.det = 0 := by simpa [isUnit_iff_ne_zero] using hdet
    have hsdet : ¬ IsUnit (s • M).det := by
      rw [Matrix.det_smul, Fintype.card_fin, hdet0, mul_zero]
      simp
    rw [Matrix.nonsing_inv_apply_not_isUnit M hdet,
        Matrix.nonsing_inv_apply_not_isUnit (s • M) hsdet,
        smul_zero]

lemma pderiv3_const_mul {f : Vec3 → ℝ} {x : Vec3} (hf : DifferentiableAt ℝ f x)
    (c : ℝ) (i : Fin 3) :
    pderiv3 i (fun y => c * f y) x = c * pderiv3 i f x := by
  unfold pderiv3
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  simp

lemma pderiv3_add {f₁ f₂ : Vec3 → ℝ} {x : Vec3}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (i : Fin 3) :
    pderiv3 i (fun y => f₁ y + f₂ y) x = pderiv3 i f₁ x + pderiv3 i f₂ x := by
  unfold pderiv3
  rw [fderiv_fun_add h₁ h₂]
  simp

lemma pderiv3_mul {f₁ f₂ : Vec3 → ℝ} {x : Vec3}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (i : Fin 3) :
    pderiv3 i (fun y => f₁ y * f₂ y) x =
      pderiv3 i f₁ x * f₂ x + f₁ x * pderiv3 i f₂ x := by
  unfold pderiv3
  rw [fderiv_fun_mul h₁ h₂]
  simp
  ring

lemma pderiv3_sum {ι : Type*} (s : Finset ι) {f : ι → Vec3 → ℝ} {x : Vec3}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : Fin 3) :
    pderiv3 i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, pderiv3 i (f a) x := by
  unfold pderiv3
  have hd : HasFDerivAt (fun y => ∑ a ∈ s, f a y) (∑ a ∈ s, fderiv ℝ (f a) x) x :=
    HasFDerivAt.fun_sum fun a ha => (hf a ha).hasFDerivAt
  rw [hd.fderiv, _root_.sum_apply]

lemma differentiableAt_matrix_det3 {M : Vec3 → Matrix (Fin 3) (Fin 3) ℝ} {x : Vec3}
    (hM : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => M y a b) x) :
    DifferentiableAt ℝ (fun y => (M y).det) x := by
  have heq : (fun y => (M y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (M y (σ 0) 0 * M y (σ 1) 1 * M y (σ 2) 2) := by
    ext y
    simp [Matrix.det_apply, Fin.prod_univ_three, Units.smul_def, zsmul_eq_mul, mul_assoc]
  rw [heq]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  exact (((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).const_mul _

lemma differentiableAt_matrix_inv_entry3 {M : Vec3 → Matrix (Fin 3) (Fin 3) ℝ} {x : Vec3}
    (hM : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => M y a b) x)
    (hdet : IsUnit (M x).det) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => (M y)⁻¹ i j) x := by
  have heq : (fun y => (M y)⁻¹ i j) =
      fun y => ((M y).det)⁻¹ * ((M y).updateRow j (Pi.single i 1)).det := by
    ext y; simp [Matrix.inv_def, Matrix.adjugate_apply]
  rw [heq]
  have hdet1 : DifferentiableAt ℝ (fun y => (M y).det) x :=
    differentiableAt_matrix_det3 hM
  have hdet2 : DifferentiableAt ℝ (fun y => ((M y).updateRow j (Pi.single i 1)).det) x := by
    refine differentiableAt_matrix_det3 fun a b => ?_
    by_cases ha : a = j
    · subst ha
      simp only [Matrix.updateRow_self]
      exact differentiableAt_const _
    · simp only [Matrix.updateRow_ne ha]
      exact hM a b
  exact (hdet1.inv (isUnit_iff_ne_zero.mp hdet)).mul hdet2

/-- Constant scaling `g'(x) = c² g(x)`, `k'(x) = c k(x)` (`c ≠ 0`) preserves
`SatisfiesVacuumConstraints3` on any domain `Ω ⊆ ℝ³` where `g, k` are differentiable. -/
theorem SatisfiesVacuumConstraints3.constScale
    {g k : Sym2Field3} {Ω : Set Vec3} {c : ℝ} (hc : c ≠ 0)
    (hvac : SatisfiesVacuumConstraints3 g k Ω)
    (hg_diff : ∀ a b : Fin 3, Differentiable ℝ (fun y => g y a b))
    (hk_diff : ∀ a b : Fin 3, Differentiable ℝ (fun y => k y a b)) :
    SatisfiesVacuumConstraints3 (fun x => (c ^ 2) • g x) (fun x => c • k x) Ω := by
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hc2_ne : c ^ 2 ≠ 0 := ne_of_gt hc2_pos
  have hchris : ∀ y : Vec3, ∀ m a b : Fin 3,
      christoffel3 (fun z => (c ^ 2) • g z) y m a b = christoffel3 g y m a b := by
    intro y m a b
    unfold christoffel3
    rw [inv_smul_mat_fin3 (g y) hc2_ne]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [pderiv3_const_mul (hg_diff b d y) (c ^ 2) a,
        pderiv3_const_mul (hg_diff a d y) (c ^ 2) b,
        pderiv3_const_mul (hg_diff a b y) (c ^ 2) d]
    field_simp [hc2_ne]
  have hric : ∀ x : Vec3, ∀ i j : Fin 3,
      ricci3 (fun z => (c ^ 2) • g z) x i j = ricci3 g x i j := by
    intro x i j
    unfold ricci3
    simp_rw [hchris]
  have hR : ∀ x : Vec3,
      scalarCurvature3 (fun z => (c ^ 2) • g z) x = (c ^ 2)⁻¹ * scalarCurvature3 g x := by
    intro x
    unfold scalarCurvature3
    rw [inv_smul_mat_fin3 (g x) hc2_ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hric]
    simp [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  have htr : ∀ x : Vec3,
      covTrace3 (fun z => (c ^ 2) • g z) (fun z => c • k z) x = c⁻¹ * covTrace3 g k x := by
    intro x
    unfold covTrace3
    rw [inv_smul_mat_fin3 (g x) hc2_ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    field_simp [hc]
  have hnorm : ∀ x : Vec3,
      covNormSq3 (fun z => (c ^ 2) • g z) (fun z => c • k z) x = (c ^ 2)⁻¹ * covNormSq3 g k x := by
    intro x
    unfold covNormSq3
    rw [inv_smul_mat_fin3 (g x) hc2_ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    field_simp [hc]
  have hdiv : ∀ x : Vec3, ∀ i : Fin 3,
      covDiv3 (fun z => (c ^ 2) • g z) (fun z => c • k z) x i = c⁻¹ * covDiv3 g k x i := by
    intro x i
    unfold covDiv3
    rw [inv_smul_mat_fin3 (g x) hc2_ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, hchris]
    rw [pderiv3_const_mul (hk_diff b i x) c a]
    have hs1 : (∑ m : Fin 3, christoffel3 g x m a b * (c * k x m i)) =
        c * ∑ m : Fin 3, christoffel3 g x m a b * k x m i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    have hs2 : (∑ m : Fin 3, christoffel3 g x m a i * (c * k x b m)) =
        c * ∑ m : Fin 3, christoffel3 g x m a i * k x b m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hs1, hs2]
    field_simp [hc]
  have htr_diff : ∀ x : Vec3, IsUnit (g x).det → DifferentiableAt ℝ (covTrace3 g k) x := by
    intro x hdetx
    unfold covTrace3
    refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
    exact (differentiableAt_matrix_inv_entry3 (fun a b => hg_diff a b x) hdetx i j).mul
      (hk_diff i j x)
  refine
    { riemannian := fun x hx => posDef_smul (hvac.riemannian x hx) hc2_pos
      symExtrinsic := fun x hx => (hvac.symExtrinsic x hx).smul c
      hamiltonian := fun x hx => ?_
      momentum := fun x hx i => ?_ }
  · rw [hR x, htr x, hnorm x]
    have hham := hvac.hamiltonian x hx
    field_simp [hc]
    linarith
  · rw [hdiv x i]
    have htr_fn : covTrace3 (fun z => (c ^ 2) • g z) (fun z => c • k z) =
        fun y => c⁻¹ * covTrace3 g k y := funext htr
    rw [htr_fn]
    have hdetx : IsUnit (g x).det :=
      isUnit_iff_ne_zero.mpr (ne_of_gt (hvac.riemannian x hx).det_pos)
    rw [pderiv3_const_mul (htr_diff x hdetx) c⁻¹ i]
    have hmom := hvac.momentum x hx i
    field_simp [hc]
    linarith

/-! ### 4. `C³` diffeomorphism pullback invariance of `SatisfiesVacuumConstraints3` -/

lemma vec3_eq_sum_basisVec3 (v : Vec3) :
    v = ∑ m : Fin 3, (v m) • basisVec3 m := by
  ext i
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec3_apply]
  fin_cases i <;> simp

lemma fderiv_apply_eq_sum_pderiv3 (f : Vec3 → ℝ) (x v : Vec3) :
    fderiv ℝ f x v = ∑ m : Fin 3, v m * pderiv3 m f x := by
  conv_lhs => rw [vec3_eq_sum_basisVec3 v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

/-- Jacobian matrix `J_{m, a}(x) = ∂_a Φ^m(x)` of a map `Φ : ℝ³ → ℝ³`. -/
def jacobianMat3 (Φ : Vec3 → Vec3) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun m a => pderiv3 a (fun y => Φ y m) x

lemma contDiff_coord_comp3 {Φ : Vec3 → Vec3} {n : WithTop ℕ∞}
    (hΦ : ContDiff ℝ n Φ) (m : Fin 3) :
    ContDiff ℝ n (fun y => Φ y m) :=
  (coordCLM3 m).contDiff.comp hΦ

lemma jacobianMat3_eq_fderiv_apply {Φ : Vec3 → Vec3} {x : Vec3}
    (hΦ : DifferentiableAt ℝ Φ x) (m a : Fin 3) :
    jacobianMat3 Φ x m a = (fderiv ℝ Φ x (basisVec3 a)) m := by
  unfold jacobianMat3 pderiv3
  have hd : HasFDerivAt (fun y => coordCLM3 m (Φ y))
      ((coordCLM3 m).comp (fderiv ℝ Φ x)) x :=
    (coordCLM3 m).hasFDerivAt.comp x hΦ.hasFDerivAt
  change fderiv ℝ (fun y => coordCLM3 m (Φ y)) x (basisVec3 a) = _
  rw [hd.fderiv]
  rfl

lemma pderiv3_comp_vec3 {f : Vec3 → ℝ} {Φ : Vec3 → Vec3} {x : Vec3}
    (hf : DifferentiableAt ℝ f (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) (a : Fin 3) :
    pderiv3 a (fun y => f (Φ y)) x =
      ∑ m : Fin 3, pderiv3 m f (Φ x) * jacobianMat3 Φ x m a := by
  unfold pderiv3
  have hd : HasFDerivAt (fun y => f (Φ y))
      ((fderiv ℝ f (Φ x)).comp (fderiv ℝ Φ x)) x :=
    hf.hasFDerivAt.comp x hΦ.hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply,
      fderiv_apply_eq_sum_pderiv3 f (Φ x) (fderiv ℝ Φ x (basisVec3 a))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← jacobianMat3_eq_fderiv_apply hΦ m a, mul_comm]
  rfl

lemma pderiv3_comm (i j : Fin 3) {f : Vec3 → ℝ} {x : Vec3} (hf : ContDiffAt ℝ 2 f x) :
    pderiv3 i (pderiv3 j f) x = pderiv3 j (pderiv3 i f) x := by
  have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) h12).differentiableAt one_ne_zero
  have heval : ∀ k l : Fin 3,
      pderiv3 k (pderiv3 l f) x = fderiv ℝ (fderiv ℝ f) x (basisVec3 k) (basisVec3 l) := by
    intro k l
    let ev : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 l)
    change fderiv ℝ (ev ∘ fderiv ℝ f) x (basisVec3 k) = _
    rw [(ev.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv]
    rfl
  rw [heval i j, heval j i]
  have hmin : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp
  exact (hf.isSymmSndFDerivAt hmin).eq (basisVec3 i) (basisVec3 j)

lemma pderiv3_matrix_inv_entry3 {M : Vec3 → Matrix (Fin 3) (Fin 3) ℝ} {x : Vec3}
    (hdet : IsUnit (M x).det)
    (hM : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => M y p q) x)
    (m i j : Fin 3) :
    pderiv3 m (fun y => (M y)⁻¹ i j) x =
      - ∑ p : Fin 3, ∑ q : Fin 3,
          (M x)⁻¹ i p * pderiv3 m (fun y => M y p q) x * (M x)⁻¹ q j := by
  have hdet_ne : (M x).det ≠ 0 := isUnit_iff_ne_zero.mp hdet
  have hcont : ContinuousAt (fun y => (M y).det) x := (differentiableAt_matrix_det3 hM).continuousAt
  have hmul_one : ∀ q : Fin 3,
      pderiv3 m (fun y => ∑ p : Fin 3, (M y)⁻¹ i p * M y p q) x = 0 := by
    intro q
    have hev : (fun y => ∑ p : Fin 3, (M y)⁻¹ i p * M y p q) =ᶠ[nhds x]
        (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) i q) := by
      filter_upwards [hcont.eventually_ne hdet_ne] with y hy
      have hu : IsUnit (M y).det := isUnit_iff_ne_zero.mpr hy
      have := congr_arg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i q)
        (Matrix.nonsing_inv_mul (M y) hu)
      simpa [Matrix.mul_apply] using this
    have hdf : fderiv ℝ (fun y => ∑ p : Fin 3, (M y)⁻¹ i p * M y p q) x =
        fderiv ℝ (fun _ : Vec3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i q) x :=
      Filter.EventuallyEq.fderiv_eq hev
    simp [pderiv3, hdf]
  have hexp : ∀ q : Fin 3,
      (∑ p : Fin 3, pderiv3 m (fun y => (M y)⁻¹ i p) x * M x p q) =
        - (∑ p : Fin 3, (M x)⁻¹ i p * pderiv3 m (fun y => M y p q) x) := by
    intro q
    have h0 := hmul_one q
    rw [pderiv3_sum univ (fun p _ =>
      (differentiableAt_matrix_inv_entry3 hM hdet i p).fun_mul (hM p q)) m] at h0
    have hterms : (∑ p : Fin 3, pderiv3 m (fun y => (M y)⁻¹ i p * M y p q) x) =
        ∑ p : Fin 3, (pderiv3 m (fun y => (M y)⁻¹ i p) x * M x p q +
          (M x)⁻¹ i p * pderiv3 m (fun y => M y p q) x) :=
      sum_congr rfl fun p _ =>
        pderiv3_mul (differentiableAt_matrix_inv_entry3 hM hdet i p) (hM p q) m
    rw [hterms, sum_add_distrib] at h0
    linarith
  have hright : ((M x) * (M x)⁻¹) = 1 :=
    Matrix.mul_nonsing_inv (M x) hdet
  calc
    pderiv3 m (fun y => (M y)⁻¹ i j) x
        = ∑ p : Fin 3, pderiv3 m (fun y => (M y)⁻¹ i p) x * ((M x) * (M x)⁻¹) p j := by
          rw [hright]
          simp [Matrix.one_apply]
    _ = ∑ q : Fin 3, (∑ p : Fin 3, pderiv3 m (fun y => (M y)⁻¹ i p) x * M x p q) * (M x)⁻¹ q j := by
          simp_rw [Matrix.mul_apply, mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring
    _ = ∑ q : Fin 3, (- ∑ p : Fin 3, (M x)⁻¹ i p * pderiv3 m (fun y => M y p q) x) * (M x)⁻¹ q j := by
          refine sum_congr rfl fun q _ => by rw [hexp q]
    _ = - ∑ p : Fin 3, ∑ q : Fin 3,
          (M x)⁻¹ i p * pderiv3 m (fun y => M y p q) x * (M x)⁻¹ q j := by
          simp_rw [neg_mul, sum_neg_distrib, sum_mul]
          rw [sum_comm]

/-- Covariant `(0, 2)` tensor pullback `(Φ^* T)(x) = J(x)ᵀ T(Φ(x)) J(x)`. -/
def pullbackSym2_3 (Φ : Vec3 → Vec3) (T : Sym2Field3) : Sym2Field3 :=
  fun x => (jacobianMat3 Φ x).transpose * T (Φ x) * jacobianMat3 Φ x

lemma pullbackSym2_3_apply (Φ : Vec3 → Vec3) (T : Sym2Field3) (x : Vec3) (a b : Fin 3) :
    pullbackSym2_3 Φ T x a b =
      ∑ m : Fin 3, ∑ n : Fin 3, jacobianMat3 Φ x m a * T (Φ x) m n * jacobianMat3 Φ x n b := by
  simp only [pullbackSym2_3, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma isSymm_pullbackSym2_3 {Φ : Vec3 → Vec3} {T : Sym2Field3} {x : Vec3}
    (hT : (T (Φ x)).IsSymm) :
    (pullbackSym2_3 Φ T x).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, pullbackSym2_3_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  have hmn : T (Φ x) m n = T (Φ x) n m := by
    have := congr_fun (congr_fun hT n) m
    simpa [Matrix.transpose_apply] using this
  rw [hmn]
  ring

lemma posDef_pullbackSym2_3 {Φ : Vec3 → Vec3} {g : Sym2Field3} {x : Vec3}
    (hg : (g (Φ x)).PosDef) (hJ : IsUnit (jacobianMat3 Φ x).det) :
    (pullbackSym2_3 Φ g x).PosDef := by
  have hsymmG : (g (Φ x)).IsSymm := by
    ext p q
    have := congr_fun (congr_fun hg.1 p) q
    simpa [Matrix.conjTranspose_apply] using this
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hg ⊢
  refine ⟨?_, fun v hv => ?_⟩
  · ext a b
    have := congr_fun (congr_fun (isSymm_pullbackSym2_3 hsymmG) a) b
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
  · let w : Fin 3 → ℝ := (jacobianMat3 Φ x).mulVec v
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hv0 : v = ((jacobianMat3 Φ x)⁻¹).mulVec w := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJ, Matrix.one_mulVec]
      rw [hw0, Matrix.mulVec_zero] at hv0
      exact hv hv0
    have hdot : dotProduct (star v) ((pullbackSym2_3 Φ g x).mulVec v) =
        dotProduct (star w) ((g (Φ x)).mulVec w) := by
      simp only [w, star_trivial, pullbackSym2_3, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    rw [hdot]
    exact hg.2 hw_ne

lemma inv_pullbackSym2_3 {Φ : Vec3 → Vec3} {g : Sym2Field3} {x : Vec3}
    (hJ : IsUnit (jacobianMat3 Φ x).det) (hG : IsUnit (g (Φ x)).det) :
    (pullbackSym2_3 Φ g x)⁻¹ =
      (jacobianMat3 Φ x)⁻¹ * (g (Φ x))⁻¹ * ((jacobianMat3 Φ x)⁻¹).transpose := by
  unfold pullbackSym2_3
  apply Matrix.inv_eq_right_inv
  have h1 : jacobianMat3 Φ x * (jacobianMat3 Φ x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hJ
  have h2 : g (Φ x) * (g (Φ x))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hG
  have h3 : (jacobianMat3 Φ x).transpose * ((jacobianMat3 Φ x)⁻¹).transpose = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hJ, Matrix.transpose_one]
  calc
    ((jacobianMat3 Φ x).transpose * g (Φ x) * jacobianMat3 Φ x) *
        ((jacobianMat3 Φ x)⁻¹ * (g (Φ x))⁻¹ * ((jacobianMat3 Φ x)⁻¹).transpose)
      = (jacobianMat3 Φ x).transpose * g (Φ x) *
          (jacobianMat3 Φ x * (jacobianMat3 Φ x)⁻¹) *
          (g (Φ x))⁻¹ * ((jacobianMat3 Φ x)⁻¹).transpose := by
            simp only [Matrix.mul_assoc]
    _ = (jacobianMat3 Φ x).transpose * (g (Φ x) * (g (Φ x))⁻¹) *
          ((jacobianMat3 Φ x)⁻¹).transpose := by
            rw [h1, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    _ = 1 := by
            rw [h2, Matrix.mul_one, h3]

lemma inv_pullbackSym2_3_apply {Φ : Vec3 → Vec3} {g : Sym2Field3} {x : Vec3}
    (hJ : IsUnit (jacobianMat3 Φ x).det) (hG : IsUnit (g (Φ x)).det) (a b : Fin 3) :
    (pullbackSym2_3 Φ g x)⁻¹ a b =
      ∑ p : Fin 3, ∑ q : Fin 3,
        (jacobianMat3 Φ x)⁻¹ a p * (g (Φ x))⁻¹ p q * (jacobianMat3 Φ x)⁻¹ b q := by
  rw [inv_pullbackSym2_3 hJ hG]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Tensorial + second-derivative transformation law for `christoffel3` under `pullbackSym2_3`. -/
lemma christoffel3_pullback {Φ : Vec3 → Vec3} {g : Sym2Field3} {x : Vec3}
    (hΦ : ContDiff ℝ 2 Φ)
    (hg_diff : ∀ p q : Fin 3, Differentiable ℝ (fun y => g y p q))
    (hg_symm : ∀ y : Vec3, (g y).IsSymm)
    (hJ : IsUnit (jacobianMat3 Φ x).det)
    (hG : IsUnit (g (Φ x)).det) (c a b : Fin 3) :
    christoffel3 (pullbackSym2_3 Φ g) x c a b =
      ∑ k : Fin 3, (jacobianMat3 Φ x)⁻¹ c k *
        ((∑ p : Fin 3, ∑ q : Fin 3,
            christoffel3 g (Φ x) k p q * jacobianMat3 Φ x p a * jacobianMat3 Φ x q b) +
         pderiv3 a (pderiv3 b (fun y => Φ y k)) x) := by
  have hΦ_diff : ∀ y : Vec3, DifferentiableAt ℝ Φ y :=
    fun y => (hΦ.of_le one_le_two).differentiable one_ne_zero y
  have hJ_diff : ∀ m d : Fin 3, DifferentiableAt ℝ (fun y => jacobianMat3 Φ y m d) x := by
    intro m d
    have hcm : ContDiff ℝ 2 (fun y => Φ y m) := contDiff_coord_comp3 hΦ m
    have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
    have hfd : DifferentiableAt ℝ (fderiv ℝ (fun y => Φ y m)) x :=
      (hcm.contDiffAt.fderiv_right (m := 1) h12).differentiableAt one_ne_zero
    let ev : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 d)
    exact ev.differentiableAt.comp x hfd
  have hd_gpb : ∀ u v w : Fin 3,
      pderiv3 u (fun y => pullbackSym2_3 Φ g y v w) x =
        ∑ m : Fin 3, ∑ n : Fin 3,
          (pderiv3 u (pderiv3 v (fun y => Φ y m)) x * g (Φ x) m n * jacobianMat3 Φ x n w +
           jacobianMat3 Φ x m v *
             (∑ r : Fin 3, pderiv3 r (fun z => g z m n) (Φ x) * jacobianMat3 Φ x r u) *
             jacobianMat3 Φ x n w +
           jacobianMat3 Φ x m v * g (Φ x) m n * pderiv3 u (pderiv3 w (fun y => Φ y n)) x) := by
    intro u v w
    have hfn : (fun y => pullbackSym2_3 Φ g y v w) =
        fun y => ∑ m : Fin 3, ∑ n : Fin 3,
          jacobianMat3 Φ y m v * g (Φ y) m n * jacobianMat3 Φ y n w := by
      ext y; exact pullbackSym2_3_apply Φ g y v w
    rw [hfn]
    have hg_comp_diff : ∀ m n : Fin 3, DifferentiableAt ℝ (fun y => g (Φ y) m n) x :=
      fun m n => (hg_diff m n (Φ x)).comp x (hΦ_diff x)
    rw [pderiv3_sum univ (fun m _ => DifferentiableAt.fun_sum fun n _ =>
      ((hJ_diff m v).fun_mul (hg_comp_diff m n)).fun_mul (hJ_diff n w)) u]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pderiv3_sum univ (fun n _ =>
      ((hJ_diff m v).fun_mul (hg_comp_diff m n)).fun_mul (hJ_diff n w)) u]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [pderiv3_mul ((hJ_diff m v).fun_mul (hg_comp_diff m n)) (hJ_diff n w) u,
        pderiv3_mul (hJ_diff m v) (hg_comp_diff m n) u,
        pderiv3_comp_vec3 (hg_diff m n (Φ x)) (hΦ_diff x) u]
    unfold jacobianMat3
    ring
  have hcomm : ∀ k u v : Fin 3,
      pderiv3 u (pderiv3 v (fun y => Φ y k)) x = pderiv3 v (pderiv3 u (fun y => Φ y k)) x :=
    fun k u v => pderiv3_comm u v (contDiff_coord_comp3 hΦ k).contDiffAt
  have hgs_all : ∀ z : Vec3, ∀ m n : Fin 3, g z m n = g z n m := fun z m n => by
    have := congr_fun (congr_fun (hg_symm z) n) m
    simpa [Matrix.transpose_apply] using this
  have hgs : ∀ m n : Fin 3, g (Φ x) m n = g (Φ x) n m := hgs_all (Φ x)
  have hdg_symm : ∀ r m n : Fin 3,
      pderiv3 r (fun z => g z m n) (Φ x) = pderiv3 r (fun z => g z n m) (Φ x) := by
    intro r m n
    have hfn : (fun z => g z m n) = (fun z => g z n m) := funext fun z => hgs_all z m n
    rw [hfn]
  have hKJ : ∀ s l : Fin 3,
      (∑ d : Fin 3, (jacobianMat3 Φ x)⁻¹ d s * jacobianMat3 Φ x l d) =
        if s = l then 1 else 0 := fun s l => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (jacobianMat3 Φ x) hJ) l) s
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    calc
      (∑ d : Fin 3, (jacobianMat3 Φ x)⁻¹ d s * jacobianMat3 Φ x l d)
        = ∑ d : Fin 3, jacobianMat3 Φ x l d * (jacobianMat3 Φ x)⁻¹ d s :=
            Finset.sum_congr rfl fun d _ => mul_comm _ _
      _ = if l = s then 1 else 0 := this
      _ = if s = l then 1 else 0 := by simp [eq_comm]
  have hGinvG : ∀ k m : Fin 3,
      (∑ l : Fin 3, (g (Φ x))⁻¹ k l * g (Φ x) m l) = if k = m then 1 else 0 := fun k m => by
    have := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g (Φ x)) hG) k) m
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => by rw [hgs m l]
  have hkoszul : ∀ d : Fin 3,
      pderiv3 a (fun y => pullbackSym2_3 Φ g y b d) x +
      pderiv3 b (fun y => pullbackSym2_3 Φ g y a d) x -
      pderiv3 d (fun y => pullbackSym2_3 Φ g y a b) x =
        ∑ l : Fin 3, jacobianMat3 Φ x l d *
          (2 * (∑ m : Fin 3, pderiv3 a (pderiv3 b (fun y => Φ y m)) x * g (Φ x) m l) +
           ∑ p : Fin 3, ∑ q : Fin 3, jacobianMat3 Φ x p a * jacobianMat3 Φ x q b *
             (pderiv3 p (fun z => g z q l) (Φ x) +
              pderiv3 q (fun z => g z p l) (Φ x) -
              pderiv3 l (fun z => g z p q) (Φ x))) := by
    intro d
    rw [hd_gpb a b d, hd_gpb b a d, hd_gpb d a b]
    simp only [Fin.sum_univ_three]
    simp_rw [hcomm _ d a, hcomm _ d b, hcomm _ b a,
      hgs 1 0, hgs 2 0, hgs 2 1,
      hdg_symm _ 1 0, hdg_symm _ 2 0, hdg_symm _ 2 1]
    ring
  unfold christoffel3
  simp_rw [hkoszul, inv_pullbackSym2_3_apply hJ hG]
  have hcollapse :
      (∑ d : Fin 3,
        (∑ k : Fin 3, ∑ s : Fin 3,
          (jacobianMat3 Φ x)⁻¹ c k * (g (Φ x))⁻¹ k s * (jacobianMat3 Φ x)⁻¹ d s) *
        ∑ l : Fin 3, jacobianMat3 Φ x l d *
          (2 * (∑ m : Fin 3, pderiv3 a (pderiv3 b (fun y => Φ y m)) x * g (Φ x) m l) +
           ∑ p : Fin 3, ∑ q : Fin 3, jacobianMat3 Φ x p a * jacobianMat3 Φ x q b *
             (pderiv3 p (fun z => g z q l) (Φ x) +
              pderiv3 q (fun z => g z p l) (Φ x) -
              pderiv3 l (fun z => g z p q) (Φ x)))) =
      ∑ k : Fin 3, ∑ l : Fin 3,
        (jacobianMat3 Φ x)⁻¹ c k * (g (Φ x))⁻¹ k l *
          (2 * (∑ m : Fin 3, pderiv3 a (pderiv3 b (fun y => Φ y m)) x * g (Φ x) m l) +
           ∑ p : Fin 3, ∑ q : Fin 3, jacobianMat3 Φ x p a * jacobianMat3 Φ x q b *
             (pderiv3 p (fun z => g z q l) (Φ x) +
              pderiv3 q (fun z => g z p l) (Φ x) -
              pderiv3 l (fun z => g z p q) (Φ x))) := by
    let Term : Fin 3 → ℝ := fun l =>
      2 * (∑ m : Fin 3, pderiv3 a (pderiv3 b (fun y => Φ y m)) x * g (Φ x) m l) +
      ∑ p : Fin 3, ∑ q : Fin 3, jacobianMat3 Φ x p a * jacobianMat3 Φ x q b *
        (pderiv3 p (fun z => g z q l) (Φ x) +
         pderiv3 q (fun z => g z p l) (Φ x) -
         pderiv3 l (fun z => g z p q) (Φ x))
    change (∑ d : Fin 3, (∑ k : Fin 3, ∑ s : Fin 3,
        (jacobianMat3 Φ x)⁻¹ c k * (g (Φ x))⁻¹ k s * (jacobianMat3 Φ x)⁻¹ d s) *
        ∑ l : Fin 3, jacobianMat3 Φ x l d * Term l) =
      ∑ k : Fin 3, ∑ l : Fin 3, (jacobianMat3 Φ x)⁻¹ c k * (g (Φ x))⁻¹ k l * Term l
    calc
      (∑ d : Fin 3, (∑ k : Fin 3, ∑ s : Fin 3,
          (jacobianMat3 Φ x)⁻¹ c k * (g (Φ x))⁻¹ k s * (jacobianMat3 Φ x)⁻¹ d s) *
          ∑ l : Fin 3, jacobianMat3 Φ x l d * Term l)
        = ∑ k : Fin 3, ∑ l : Fin 3, ∑ s : Fin 3,
            (jacobianMat3 Φ x)⁻¹ c k * (g (Φ x))⁻¹ k s * Term l *
              (∑ d : Fin 3, (jacobianMat3 Φ x)⁻¹ d s * jacobianMat3 Φ x l d) := by
          simp only [Fin.sum_univ_three]
          ring
      _ = ∑ k : Fin 3, ∑ l : Fin 3, (jacobianMat3 Φ x)⁻¹ c k * (g (Φ x))⁻¹ k l * Term l := by
          simp_rw [hKJ]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          simp
  rw [hcollapse, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hterm_k :
      (1 / 2 : ℝ) * (∑ l : Fin 3, (jacobianMat3 Φ x)⁻¹ c k * (g (Φ x))⁻¹ k l *
        (2 * (∑ m : Fin 3, pderiv3 a (pderiv3 b (fun y => Φ y m)) x * g (Φ x) m l) +
         ∑ p : Fin 3, ∑ q : Fin 3, jacobianMat3 Φ x p a * jacobianMat3 Φ x q b *
           (pderiv3 p (fun z => g z q l) (Φ x) +
            pderiv3 q (fun z => g z p l) (Φ x) -
            pderiv3 l (fun z => g z p q) (Φ x)))) =
      (jacobianMat3 Φ x)⁻¹ c k *
        ((∑ p : Fin 3, ∑ q : Fin 3,
            ((1 / 2 : ℝ) * ∑ l : Fin 3, (g (Φ x))⁻¹ k l *
              (pderiv3 p (fun z => g z q l) (Φ x) +
               pderiv3 q (fun z => g z p l) (Φ x) -
               pderiv3 l (fun z => g z p q) (Φ x))) *
            jacobianMat3 Φ x p a * jacobianMat3 Φ x q b) +
         ∑ m : Fin 3, pderiv3 a (pderiv3 b (fun y => Φ y m)) x *
           (∑ l : Fin 3, (g (Φ x))⁻¹ k l * g (Φ x) m l)) := by
    simp only [Fin.sum_univ_three]
    ring
  rw [hterm_k]
  simp_rw [hGinvG]
  congr 2
  simp

lemma covTrace3_eq_trace_mul_transpose (g k : Sym2Field3) (x : Vec3) :
    covTrace3 g k x = Matrix.trace ((g x)⁻¹ * (k x).transpose) := by
  simp only [covTrace3, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

lemma covTrace3_pullback {Φ : Vec3 → Vec3} {g k : Sym2Field3} {x : Vec3}
    (hJ : IsUnit (jacobianMat3 Φ x).det) (hG : IsUnit (g (Φ x)).det) :
    covTrace3 (pullbackSym2_3 Φ g) (pullbackSym2_3 Φ k) x = covTrace3 g k (Φ x) := by
  rw [covTrace3_eq_trace_mul_transpose, covTrace3_eq_trace_mul_transpose,
      inv_pullbackSym2_3 hJ hG]
  unfold pullbackSym2_3
  have hkt : ((jacobianMat3 Φ x).transpose * k (Φ x) * jacobianMat3 Φ x).transpose =
      (jacobianMat3 Φ x).transpose * (k (Φ x)).transpose * jacobianMat3 Φ x := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hKJt : ((jacobianMat3 Φ x)⁻¹).transpose * (jacobianMat3 Φ x).transpose = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hJ, Matrix.transpose_one]
  have hJK : jacobianMat3 Φ x * (jacobianMat3 Φ x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hJ
  rw [hkt]
  have hmul :
      ((jacobianMat3 Φ x)⁻¹ * (g (Φ x))⁻¹ * ((jacobianMat3 Φ x)⁻¹).transpose) *
        ((jacobianMat3 Φ x).transpose * (k (Φ x)).transpose * jacobianMat3 Φ x) =
      (jacobianMat3 Φ x)⁻¹ * ((g (Φ x))⁻¹ * (k (Φ x)).transpose * jacobianMat3 Φ x) := by
    calc
      ((jacobianMat3 Φ x)⁻¹ * (g (Φ x))⁻¹ * ((jacobianMat3 Φ x)⁻¹).transpose) *
          ((jacobianMat3 Φ x).transpose * (k (Φ x)).transpose * jacobianMat3 Φ x)
        = (jacobianMat3 Φ x)⁻¹ * (g (Φ x))⁻¹ *
            (((jacobianMat3 Φ x)⁻¹).transpose * (jacobianMat3 Φ x).transpose) *
            (k (Φ x)).transpose * jacobianMat3 Φ x := by
              simp only [Matrix.mul_assoc]
      _ = (jacobianMat3 Φ x)⁻¹ * ((g (Φ x))⁻¹ * (k (Φ x)).transpose * jacobianMat3 Φ x) := by
              rw [hKJt, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hJK, Matrix.mul_one]

lemma covNormSq3_eq_trace (g k : Sym2Field3) (x : Vec3) :
    covNormSq3 g k x =
      Matrix.trace (((g x)⁻¹ * (k x).transpose) * (((g x)⁻¹).transpose * k x)) := by
  simp only [covNormSq3, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_three]
  ring

lemma covNormSq3_pullback {Φ : Vec3 → Vec3} {g k : Sym2Field3} {x : Vec3}
    (hJ : IsUnit (jacobianMat3 Φ x).det) (hG : IsUnit (g (Φ x)).det) :
    covNormSq3 (pullbackSym2_3 Φ g) (pullbackSym2_3 Φ k) x = covNormSq3 g k (Φ x) := by
  rw [covNormSq3_eq_trace, covNormSq3_eq_trace, inv_pullbackSym2_3 hJ hG]
  unfold pullbackSym2_3
  let J := jacobianMat3 Φ x
  let K := J⁻¹
  have hKJt : K.transpose * J.transpose = 1 := by
    dsimp [K, J]; rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hJ, Matrix.transpose_one]
  have hJK : J * K = 1 := Matrix.mul_nonsing_inv _ hJ
  have hkt : (J.transpose * k (Φ x) * J).transpose = J.transpose * (k (Φ x)).transpose * J := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hgt : (K * (g (Φ x))⁻¹ * K.transpose).transpose =
      K * ((g (Φ x))⁻¹).transpose * K.transpose := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  change Matrix.trace (((K * (g (Φ x))⁻¹ * K.transpose) * (J.transpose * k (Φ x) * J).transpose) *
      (((K * (g (Φ x))⁻¹ * K.transpose).transpose) * (J.transpose * k (Φ x) * J))) = _
  rw [hkt, hgt]
  have hm1 : (K * (g (Φ x))⁻¹ * K.transpose) * (J.transpose * (k (Φ x)).transpose * J) =
      K * (g (Φ x))⁻¹ * (k (Φ x)).transpose * J := by
    calc
      (K * (g (Φ x))⁻¹ * K.transpose) * (J.transpose * (k (Φ x)).transpose * J)
        = K * (g (Φ x))⁻¹ * (K.transpose * J.transpose) * (k (Φ x)).transpose * J := by
            simp only [Matrix.mul_assoc]
      _ = K * (g (Φ x))⁻¹ * (k (Φ x)).transpose * J := by
            rw [hKJt, Matrix.mul_one]
  have hm2 : (K * ((g (Φ x))⁻¹).transpose * K.transpose) * (J.transpose * k (Φ x) * J) =
      K * ((g (Φ x))⁻¹).transpose * k (Φ x) * J := by
    calc
      (K * ((g (Φ x))⁻¹).transpose * K.transpose) * (J.transpose * k (Φ x) * J)
        = K * ((g (Φ x))⁻¹).transpose * (K.transpose * J.transpose) * k (Φ x) * J := by
            simp only [Matrix.mul_assoc]
      _ = K * ((g (Φ x))⁻¹).transpose * k (Φ x) * J := by
            rw [hKJt, Matrix.mul_one]
  rw [hm1, hm2]
  have hm3 : (K * (g (Φ x))⁻¹ * (k (Φ x)).transpose * J) *
      (K * ((g (Φ x))⁻¹).transpose * k (Φ x) * J) =
      K * (((g (Φ x))⁻¹ * (k (Φ x)).transpose) * (((g (Φ x))⁻¹).transpose * k (Φ x)) * J) := by
    calc
      (K * (g (Φ x))⁻¹ * (k (Φ x)).transpose * J) *
          (K * ((g (Φ x))⁻¹).transpose * k (Φ x) * J)
        = K * (g (Φ x))⁻¹ * (k (Φ x)).transpose * (J * K) *
            ((g (Φ x))⁻¹).transpose * k (Φ x) * J := by
              simp only [Matrix.mul_assoc]
      _ = K * (((g (Φ x))⁻¹ * (k (Φ x)).transpose) * (((g (Φ x))⁻¹).transpose * k (Φ x)) * J) := by
              rw [hJK, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
  rw [hm3, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hJK, Matrix.mul_one]

/-- Covariant derivative `(∇_a k)_{b i}(x)` of a `(0, 2)` tensor field `k`. -/
def covDerivSym2_3 (g k : Sym2Field3) (x : Vec3) (a b i : Fin 3) : ℝ :=
  pderiv3 a (fun y => k y b i) x -
    (∑ c : Fin 3, christoffel3 g x c a b * k x c i) -
    (∑ c : Fin 3, christoffel3 g x c a i * k x b c)

lemma covDerivSym2_3_pullback {Φ : Vec3 → Vec3} {g k : Sym2Field3} {x : Vec3}
    (hΦ : ContDiff ℝ 2 Φ)
    (hg_diff : ∀ p q : Fin 3, Differentiable ℝ (fun y => g y p q))
    (hk_diff : ∀ p q : Fin 3, Differentiable ℝ (fun y => k y p q))
    (hg_symm : ∀ y : Vec3, (g y).IsSymm)
    (hJ : IsUnit (jacobianMat3 Φ x).det)
    (hG : IsUnit (g (Φ x)).det) (a b i : Fin 3) :
    covDerivSym2_3 (pullbackSym2_3 Φ g) (pullbackSym2_3 Φ k) x a b i =
      ∑ s : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        covDerivSym2_3 g k (Φ x) s p q *
          jacobianMat3 Φ x s a * jacobianMat3 Φ x p b * jacobianMat3 Φ x q i := by
  have hΦ_diff : ∀ y : Vec3, DifferentiableAt ℝ Φ y :=
    fun y => (hΦ.of_le one_le_two).differentiable one_ne_zero y
  have hJ_diff : ∀ m d : Fin 3, DifferentiableAt ℝ (fun y => jacobianMat3 Φ y m d) x := by
    intro m d
    have hcm : ContDiff ℝ 2 (fun y => Φ y m) := contDiff_coord_comp3 hΦ m
    have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
    have hfd : DifferentiableAt ℝ (fderiv ℝ (fun y => Φ y m)) x :=
      (hcm.contDiffAt.fderiv_right (m := 1) h12).differentiableAt one_ne_zero
    let ev : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 d)
    exact ev.differentiableAt.comp x hfd
  have hk_comp_diff : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => k (Φ y) p q) x :=
    fun p q => (hk_diff p q (Φ x)).comp x (hΦ_diff x)
  have hdk :
      pderiv3 a (fun y => pullbackSym2_3 Φ k y b i) x =
        ∑ p : Fin 3, ∑ q : Fin 3,
          (pderiv3 a (pderiv3 b (fun y => Φ y p)) x * k (Φ x) p q * jacobianMat3 Φ x q i +
           jacobianMat3 Φ x p b *
             (∑ s : Fin 3, pderiv3 s (fun z => k z p q) (Φ x) * jacobianMat3 Φ x s a) *
             jacobianMat3 Φ x q i +
           jacobianMat3 Φ x p b * k (Φ x) p q * pderiv3 a (pderiv3 i (fun y => Φ y q)) x) := by
    have hfn : (fun y => pullbackSym2_3 Φ k y b i) =
        fun y => ∑ p : Fin 3, ∑ q : Fin 3,
          jacobianMat3 Φ y p b * k (Φ y) p q * jacobianMat3 Φ y q i := by
      ext y; exact pullbackSym2_3_apply Φ k y b i
    rw [hfn]
    rw [pderiv3_sum univ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
      ((hJ_diff p b).fun_mul (hk_comp_diff p q)).fun_mul (hJ_diff q i)) a]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pderiv3_sum univ (fun q _ =>
      ((hJ_diff p b).fun_mul (hk_comp_diff p q)).fun_mul (hJ_diff q i)) a]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pderiv3_mul ((hJ_diff p b).fun_mul (hk_comp_diff p q)) (hJ_diff q i) a,
        pderiv3_mul (hJ_diff p b) (hk_comp_diff p q) a,
        pderiv3_comp_vec3 (hk_diff p q (Φ x)) (hΦ_diff x) a]
    unfold jacobianMat3
    ring
  have hJK_entry : ∀ m l : Fin 3,
      (∑ c : Fin 3, jacobianMat3 Φ x m c * (jacobianMat3 Φ x)⁻¹ c l) =
        if m = l then 1 else 0 := fun m l => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (jacobianMat3 Φ x) hJ) m) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hterm1 :
      (∑ c : Fin 3, christoffel3 (pullbackSym2_3 Φ g) x c a b * pullbackSym2_3 Φ k x c i) =
        ∑ l : Fin 3, ∑ q : Fin 3,
          ((∑ s : Fin 3, ∑ p : Fin 3,
              christoffel3 g (Φ x) l s p * jacobianMat3 Φ x s a * jacobianMat3 Φ x p b) +
           pderiv3 a (pderiv3 b (fun y => Φ y l)) x) * k (Φ x) l q * jacobianMat3 Φ x q i := by
    simp_rw [christoffel3_pullback hΦ hg_diff hg_symm hJ hG, pullbackSym2_3_apply]
    let A : Fin 3 → ℝ := fun l =>
      (∑ s : Fin 3, ∑ p : Fin 3,
          christoffel3 g (Φ x) l s p * jacobianMat3 Φ x s a * jacobianMat3 Φ x p b) +
       pderiv3 a (pderiv3 b (fun y => Φ y l)) x
    change (∑ c : Fin 3, (∑ l : Fin 3, (jacobianMat3 Φ x)⁻¹ c l * A l) *
        (∑ m : Fin 3, ∑ q : Fin 3, jacobianMat3 Φ x m c * k (Φ x) m q * jacobianMat3 Φ x q i)) =
      ∑ l : Fin 3, ∑ q : Fin 3, A l * k (Φ x) l q * jacobianMat3 Φ x q i
    calc
      (∑ c : Fin 3, (∑ l : Fin 3, (jacobianMat3 Φ x)⁻¹ c l * A l) *
          (∑ m : Fin 3, ∑ q : Fin 3, jacobianMat3 Φ x m c * k (Φ x) m q * jacobianMat3 Φ x q i))
        = ∑ l : Fin 3, ∑ q : Fin 3, ∑ m : Fin 3,
            A l * k (Φ x) m q * jacobianMat3 Φ x q i *
              (∑ c : Fin 3, jacobianMat3 Φ x m c * (jacobianMat3 Φ x)⁻¹ c l) := by
          simp only [Fin.sum_univ_three]
          ring
      _ = ∑ l : Fin 3, ∑ q : Fin 3, A l * k (Φ x) l q * jacobianMat3 Φ x q i := by
          simp_rw [hJK_entry]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => ?_
          simp
  have hterm2 :
      (∑ c : Fin 3, christoffel3 (pullbackSym2_3 Φ g) x c a i * pullbackSym2_3 Φ k x b c) =
        ∑ p : Fin 3, ∑ l : Fin 3,
          jacobianMat3 Φ x p b * k (Φ x) p l *
          ((∑ s : Fin 3, ∑ q : Fin 3,
              christoffel3 g (Φ x) l s q * jacobianMat3 Φ x s a * jacobianMat3 Φ x q i) +
           pderiv3 a (pderiv3 i (fun y => Φ y l)) x) := by
    simp_rw [christoffel3_pullback hΦ hg_diff hg_symm hJ hG, pullbackSym2_3_apply]
    let A : Fin 3 → ℝ := fun l =>
      (∑ s : Fin 3, ∑ q : Fin 3,
          christoffel3 g (Φ x) l s q * jacobianMat3 Φ x s a * jacobianMat3 Φ x q i) +
       pderiv3 a (pderiv3 i (fun y => Φ y l)) x
    change (∑ c : Fin 3, (∑ l : Fin 3, (jacobianMat3 Φ x)⁻¹ c l * A l) *
        (∑ p : Fin 3, ∑ n : Fin 3, jacobianMat3 Φ x p b * k (Φ x) p n * jacobianMat3 Φ x n c)) =
      ∑ p : Fin 3, ∑ l : Fin 3, jacobianMat3 Φ x p b * k (Φ x) p l * A l
    calc
      (∑ c : Fin 3, (∑ l : Fin 3, (jacobianMat3 Φ x)⁻¹ c l * A l) *
          (∑ p : Fin 3, ∑ n : Fin 3, jacobianMat3 Φ x p b * k (Φ x) p n * jacobianMat3 Φ x n c))
        = ∑ p : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3,
            jacobianMat3 Φ x p b * k (Φ x) p n * A l *
              (∑ c : Fin 3, jacobianMat3 Φ x n c * (jacobianMat3 Φ x)⁻¹ c l) := by
          simp only [Fin.sum_univ_three]
          ring
      _ = ∑ p : Fin 3, ∑ l : Fin 3, jacobianMat3 Φ x p b * k (Φ x) p l * A l := by
          simp_rw [hJK_entry]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => ?_
          simp
  unfold covDerivSym2_3
  rw [hdk, hterm1, hterm2]
  simp only [Fin.sum_univ_three]
  ring

lemma covDiv3_pullback {Φ : Vec3 → Vec3} {g k : Sym2Field3} {x : Vec3}
    (hΦ : ContDiff ℝ 2 Φ)
    (hg_diff : ∀ p q : Fin 3, Differentiable ℝ (fun y => g y p q))
    (hk_diff : ∀ p q : Fin 3, Differentiable ℝ (fun y => k y p q))
    (hg_symm : ∀ y : Vec3, (g y).IsSymm)
    (hJ : IsUnit (jacobianMat3 Φ x).det)
    (hG : IsUnit (g (Φ x)).det) (i : Fin 3) :
    covDiv3 (pullbackSym2_3 Φ g) (pullbackSym2_3 Φ k) x i =
      ∑ q : Fin 3, covDiv3 g k (Φ x) q * jacobianMat3 Φ x q i := by
  have hdiv_eq : ∀ g' k' y j, covDiv3 g' k' y j =
      ∑ a : Fin 3, ∑ b : Fin 3, (g' y)⁻¹ a b * covDerivSym2_3 g' k' y a b j :=
    fun _ _ _ _ => rfl
  rw [hdiv_eq]
  simp_rw [inv_pullbackSym2_3_apply hJ hG,
    covDerivSym2_3_pullback hΦ hg_diff hk_diff hg_symm hJ hG]
  have hKJ : ∀ u s : Fin 3,
      (∑ a : Fin 3, (jacobianMat3 Φ x)⁻¹ a u * jacobianMat3 Φ x s a) =
        if u = s then 1 else 0 := fun u s => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (jacobianMat3 Φ x) hJ) s) u
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    calc
      (∑ a : Fin 3, (jacobianMat3 Φ x)⁻¹ a u * jacobianMat3 Φ x s a)
        = ∑ a : Fin 3, jacobianMat3 Φ x s a * (jacobianMat3 Φ x)⁻¹ a u :=
            Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ = if s = u then 1 else 0 := this
      _ = if u = s then 1 else 0 := by simp [eq_comm]
  let D : Fin 3 → Fin 3 → Fin 3 → ℝ := covDerivSym2_3 g k (Φ x)
  change (∑ a : Fin 3, ∑ b : Fin 3,
      (∑ u : Fin 3, ∑ v : Fin 3,
        (jacobianMat3 Φ x)⁻¹ a u * (g (Φ x))⁻¹ u v * (jacobianMat3 Φ x)⁻¹ b v) *
      (∑ s : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        D s p q * jacobianMat3 Φ x s a * jacobianMat3 Φ x p b * jacobianMat3 Φ x q i)) =
    ∑ q : Fin 3, (∑ s : Fin 3, ∑ p : Fin 3, (g (Φ x))⁻¹ s p * D s p q) * jacobianMat3 Φ x q i
  have hcollapse_b : ∀ a : Fin 3,
      (∑ b : Fin 3,
        (∑ u : Fin 3, ∑ v : Fin 3,
          (jacobianMat3 Φ x)⁻¹ a u * (g (Φ x))⁻¹ u v * (jacobianMat3 Φ x)⁻¹ b v) *
        (∑ s : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
          D s p q * jacobianMat3 Φ x s a * jacobianMat3 Φ x p b * jacobianMat3 Φ x q i)) =
      ∑ u : Fin 3, ∑ p : Fin 3, ∑ s : Fin 3, ∑ q : Fin 3,
        (jacobianMat3 Φ x)⁻¹ a u * (g (Φ x))⁻¹ u p *
          D s p q * jacobianMat3 Φ x s a * jacobianMat3 Φ x q i := by
    intro a
    calc
      (∑ b : Fin 3,
          (∑ u : Fin 3, ∑ v : Fin 3,
            (jacobianMat3 Φ x)⁻¹ a u * (g (Φ x))⁻¹ u v * (jacobianMat3 Φ x)⁻¹ b v) *
          (∑ s : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            D s p q * jacobianMat3 Φ x s a * jacobianMat3 Φ x p b * jacobianMat3 Φ x q i))
        = ∑ u : Fin 3, ∑ p : Fin 3, ∑ s : Fin 3, ∑ q : Fin 3, ∑ v : Fin 3,
            ((jacobianMat3 Φ x)⁻¹ a u * (g (Φ x))⁻¹ u v *
              D s p q * jacobianMat3 Φ x s a * jacobianMat3 Φ x q i) *
            (∑ b : Fin 3, (jacobianMat3 Φ x)⁻¹ b v * jacobianMat3 Φ x p b) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
          have hswap : ∀ b : Fin 3,
              (∑ v : Fin 3, ∑ s : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
                (jacobianMat3 Φ x)⁻¹ a u * (g (Φ x))⁻¹ u v * (jacobianMat3 Φ x)⁻¹ b v *
                  (D s p q * jacobianMat3 Φ x s a * jacobianMat3 Φ x p b * jacobianMat3 Φ x q i)) =
              ∑ p : Fin 3, ∑ s : Fin 3, ∑ q : Fin 3, ∑ v : Fin 3,
                ((jacobianMat3 Φ x)⁻¹ a u * (g (Φ x))⁻¹ u v *
                  D s p q * jacobianMat3 Φ x s a * jacobianMat3 Φ x q i) *
                ((jacobianMat3 Φ x)⁻¹ b v * jacobianMat3 Φ x p b) := by
            intro b
            simp only [Fin.sum_univ_three]
            ring
          simp_rw [hswap]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ u : Fin 3, ∑ p : Fin 3, ∑ s : Fin 3, ∑ q : Fin 3,
            (jacobianMat3 Φ x)⁻¹ a u * (g (Φ x))⁻¹ u p *
              D s p q * jacobianMat3 Φ x s a * jacobianMat3 Φ x q i := by
          simp_rw [hKJ]
          simp
  simp_rw [hcollapse_b]
  calc
    (∑ a : Fin 3, ∑ u : Fin 3, ∑ p : Fin 3, ∑ s : Fin 3, ∑ q : Fin 3,
        (jacobianMat3 Φ x)⁻¹ a u * (g (Φ x))⁻¹ u p *
          D s p q * jacobianMat3 Φ x s a * jacobianMat3 Φ x q i)
      = ∑ q : Fin 3, ∑ s : Fin 3, ∑ p : Fin 3, ∑ u : Fin 3,
          ((g (Φ x))⁻¹ u p * D s p q * jacobianMat3 Φ x q i) *
          (∑ a : Fin 3, (jacobianMat3 Φ x)⁻¹ a u * jacobianMat3 Φ x s a) := by
        have hswap2 : ∀ a : Fin 3,
            (∑ u : Fin 3, ∑ p : Fin 3, ∑ s : Fin 3, ∑ q : Fin 3,
              (jacobianMat3 Φ x)⁻¹ a u * (g (Φ x))⁻¹ u p *
                D s p q * jacobianMat3 Φ x s a * jacobianMat3 Φ x q i) =
            ∑ q : Fin 3, ∑ s : Fin 3, ∑ p : Fin 3, ∑ u : Fin 3,
              ((g (Φ x))⁻¹ u p * D s p q * jacobianMat3 Φ x q i) *
              ((jacobianMat3 Φ x)⁻¹ a u * jacobianMat3 Φ x s a) := by
          intro a
          simp only [Fin.sum_univ_three]
          ring
        simp_rw [hswap2]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ q : Fin 3, (∑ s : Fin 3, ∑ p : Fin 3, (g (Φ x))⁻¹ s p * D s p q) * jacobianMat3 Φ x q i := by
        simp_rw [hKJ]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        simp

lemma contDiff_pderiv3 {k n : ℕ∞ω} (i : Fin 3) {f : Vec3 → ℝ}
    (hf : ContDiff ℝ k f) (hm : n + 1 ≤ k) :
    ContDiff ℝ n (pderiv3 i f) := by
  let ev : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)
  exact ev.contDiff.comp (hf.fderiv_right (m := n) hm)

lemma christoffel3_symm {g : Sym2Field3} (hg_symm : ∀ y : Vec3, (g y).IsSymm)
    (x : Vec3) (c a b : Fin 3) :
    christoffel3 g x c a b = christoffel3 g x c b a := by
  have hab : (fun y => g y a b) = (fun y => g y b a) := by
    ext y
    have := congr_fun (congr_fun (hg_symm y) b) a
    simpa [Matrix.transpose_apply] using this
  unfold christoffel3
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hab]
  ring

/-- `(1, 3)` Riemann curvature tensor `R^c_{i m j}(g)(x)` whose contraction `c = m` is `ricci3`. -/
def riemannCurv3 (g : Sym2Field3) (x : Vec3) (c i m j : Fin 3) : ℝ :=
  pderiv3 m (fun y => christoffel3 g y c i j) x -
  pderiv3 j (fun y => christoffel3 g y c i m) x +
  ∑ l : Fin 3,
    (christoffel3 g x c m l * christoffel3 g x l i j -
     christoffel3 g x c j l * christoffel3 g x l i m)

lemma ricci3_eq_sum_riemannCurv3 (g : Sym2Field3) (x : Vec3) (i j : Fin 3) :
    ricci3 g x i j = ∑ m : Fin 3, riemannCurv3 g x m i m j := by
  unfold ricci3 riemannCurv3
  simp only [Fin.sum_univ_three]
  ring

lemma differentiableAt_christoffel3 {g : Sym2Field3} {z : Vec3}
    (hg : ∀ p q : Fin 3, ContDiff ℝ 2 (fun w => g w p q))
    (hG : IsUnit (g z).det) (k p q : Fin 3) :
    DifferentiableAt ℝ (fun w => christoffel3 g w k p q) z := by
  unfold christoffel3
  have hg1 : ∀ a b : Fin 3, DifferentiableAt ℝ (fun w => g w a b) z :=
    fun a b => ((hg a b).of_le one_le_two).differentiable one_ne_zero z
  have hdg1 : ∀ u a b : Fin 3, DifferentiableAt ℝ (fun w => pderiv3 u (fun v => g v a b) w) z :=
    fun u a b => (contDiff_pderiv3 (n := 1) u (hg a b) (by norm_num)).differentiable one_ne_zero z
  refine (DifferentiableAt.fun_sum fun d _ => ?_).const_mul _
  exact (differentiableAt_matrix_inv_entry3 hg1 hG k d).fun_mul
    (((hdg1 p q d).add (hdg1 q p d)).sub (hdg1 d p q))

/-- Tensorial `(1, 3)` transformation law of `riemannCurv3` under a `C³` map `Φ`. -/
lemma riemannCurv3_pullback {Φ : Vec3 → Vec3} {g : Sym2Field3} {x : Vec3}
    (hΦ : ContDiff ℝ 3 Φ)
    (hg : ∀ p q : Fin 3, ContDiff ℝ 2 (fun z => g z p q))
    (hg_symm : ∀ z : Vec3, (g z).IsSymm)
    (hJ : IsUnit (jacobianMat3 Φ x).det)
    (hG : IsUnit (g (Φ x)).det) (c i m j : Fin 3) :
    riemannCurv3 (pullbackSym2_3 Φ g) x c i m j =
      ∑ r : Fin 3, (jacobianMat3 Φ x)⁻¹ c r *
        ∑ p : Fin 3, ∑ s : Fin 3, ∑ q : Fin 3,
          riemannCurv3 g (Φ x) r p s q *
            jacobianMat3 Φ x p i * jacobianMat3 Φ x s m * jacobianMat3 Φ x q j := by
  have hΦ2 : ContDiff ℝ 2 Φ := hΦ.of_le (by norm_num)
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have hΦ_diff : ∀ y : Vec3, DifferentiableAt ℝ Φ y :=
    fun y => hΦ1.differentiable one_ne_zero y
  have hg_diff : ∀ p q : Fin 3, Differentiable ℝ (fun z => g z p q) :=
    fun p q => ((hg p q).of_le one_le_two).differentiable one_ne_zero
  have hΦ_coord3 : ∀ k : Fin 3, ContDiff ℝ 3 (fun y => Φ y k) :=
    fun k => contDiff_coord_comp3 hΦ k
  have hJ_cd2 : ∀ k a : Fin 3, ContDiff ℝ 2 (fun y => jacobianMat3 Φ y k a) := by
    intro k a
    unfold jacobianMat3
    exact contDiff_pderiv3 (n := 2) a (hΦ_coord3 k) (by norm_num)
  have hJ_diff_all : ∀ y : Vec3, ∀ k a : Fin 3,
      DifferentiableAt ℝ (fun w => jacobianMat3 Φ w k a) y :=
    fun y k a => ((hJ_cd2 k a).of_le one_le_two).differentiable one_ne_zero y
  have hddΦ_cd1 : ∀ k a b : Fin 3,
      ContDiff ℝ 1 (fun y => pderiv3 a (pderiv3 b (fun w => Φ w k)) y) :=
    fun k a b => contDiff_pderiv3 (n := 1) a (hJ_cd2 k b) (by norm_num)
  have hddΦ_diff : ∀ k a b : Fin 3,
      DifferentiableAt ℝ (fun y => pderiv3 a (pderiv3 b (fun w => Φ w k)) y) x :=
    fun k a b => (hddΦ_cd1 k a b).differentiable one_ne_zero x
  let Γtilde : Vec3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun y k a b =>
    (∑ p : Fin 3, ∑ q : Fin 3,
        christoffel3 g (Φ y) k p q * jacobianMat3 Φ y p a * jacobianMat3 Φ y q b) +
    pderiv3 a (pderiv3 b (fun w => Φ w k)) y
  have hcontJ : ContinuousAt (fun y => (jacobianMat3 Φ y).det) x :=
    (differentiableAt_matrix_det3 (hJ_diff_all x)).continuousAt
  have hcontG : ContinuousAt (fun y => (g (Φ y)).det) x :=
    (differentiableAt_matrix_det3 fun p q => (hg_diff p q (Φ x)).comp x (hΦ_diff x)).continuousAt
  have hev_chris : ∀ a b : Fin 3,
      (fun y => christoffel3 (pullbackSym2_3 Φ g) y c a b) =ᶠ[nhds x]
      (fun y => ∑ k : Fin 3, (jacobianMat3 Φ y)⁻¹ c k * Γtilde y k a b) := by
    intro a b
    filter_upwards [hcontJ.eventually_ne (isUnit_iff_ne_zero.mp hJ),
                    hcontG.eventually_ne (isUnit_iff_ne_zero.mp hG)] with y hyJ hyG
    exact christoffel3_pullback hΦ2 hg_diff hg_symm
      (isUnit_iff_ne_zero.mpr hyJ) (isUnit_iff_ne_zero.mpr hyG) c a b
  have hc_comp_diff : ∀ k p q : Fin 3,
      DifferentiableAt ℝ (fun y => christoffel3 g (Φ y) k p q) x :=
    fun k p q =>
      DifferentiableAt.comp (g := fun w => christoffel3 g w k p q) x
        (differentiableAt_christoffel3 hg hG k p q) (hΦ_diff x)
  have hΓt_diff : ∀ k a b : Fin 3, DifferentiableAt ℝ (fun y => Γtilde y k a b) x := by
    intro k a b
    refine (DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ => ?_).add
      (hddΦ_diff k a b)
    exact ((hc_comp_diff k p q).fun_mul (hJ_diff_all x p a)).fun_mul (hJ_diff_all x q b)
  have hdΓt : ∀ u k a b : Fin 3,
      pderiv3 u (fun y => Γtilde y k a b) x =
        (∑ p : Fin 3, ∑ q : Fin 3,
          ((∑ s : Fin 3, pderiv3 s (fun z => christoffel3 g z k p q) (Φ x) * jacobianMat3 Φ x s u) *
             jacobianMat3 Φ x p a * jacobianMat3 Φ x q b +
           christoffel3 g (Φ x) k p q * pderiv3 u (pderiv3 a (fun w => Φ w p)) x *
             jacobianMat3 Φ x q b +
           christoffel3 g (Φ x) k p q * jacobianMat3 Φ x p a *
             pderiv3 u (pderiv3 b (fun w => Φ w q)) x)) +
        pderiv3 u (pderiv3 a (pderiv3 b (fun w => Φ w k))) x := by
    intro u k a b
    dsimp only [Γtilde]
    rw [pderiv3_add
      (DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
        ((hc_comp_diff k p q).fun_mul (hJ_diff_all x p a)).fun_mul (hJ_diff_all x q b))
      (hddΦ_diff k a b) u]
    congr 1
    rw [pderiv3_sum univ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
      ((hc_comp_diff k p q).fun_mul (hJ_diff_all x p a)).fun_mul (hJ_diff_all x q b)) u]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pderiv3_sum univ (fun q _ =>
      ((hc_comp_diff k p q).fun_mul (hJ_diff_all x p a)).fun_mul (hJ_diff_all x q b)) u]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pderiv3_mul ((hc_comp_diff k p q).fun_mul (hJ_diff_all x p a)) (hJ_diff_all x q b) u,
        pderiv3_mul (hc_comp_diff k p q) (hJ_diff_all x p a) u,
        pderiv3_comp_vec3 (differentiableAt_christoffel3 hg hG k p q) (hΦ_diff x) u]
    unfold jacobianMat3
    ring
  have hJK_entry : ∀ t k : Fin 3,
      (∑ l : Fin 3, jacobianMat3 Φ x t l * (jacobianMat3 Φ x)⁻¹ l k) =
        if t = k then 1 else 0 := fun t k => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (jacobianMat3 Φ x) hJ) t) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hhalf : ∀ u v : Fin 3,
      pderiv3 u (fun y => christoffel3 (pullbackSym2_3 Φ g) y c i v) x +
      (∑ l : Fin 3, christoffel3 (pullbackSym2_3 Φ g) x c u l *
        christoffel3 (pullbackSym2_3 Φ g) x l i v) =
      ∑ r : Fin 3, (jacobianMat3 Φ x)⁻¹ c r *
        (pderiv3 u (fun y => Γtilde y r i v) x +
         ∑ s : Fin 3, ∑ t : Fin 3,
           christoffel3 g (Φ x) r s t * jacobianMat3 Φ x s u * Γtilde x t i v) := by
    intro u v
    rw [pderiv3_eq_of_eventuallyEq (hev_chris i v) u]
    rw [pderiv3_sum univ (fun k _ =>
      (differentiableAt_matrix_inv_entry3 (hJ_diff_all x) hJ c k).fun_mul (hΓt_diff k i v)) u]
    have hd_sum :
        (∑ k : Fin 3, pderiv3 u (fun y => (jacobianMat3 Φ y)⁻¹ c k * Γtilde y k i v) x) =
        ∑ k : Fin 3,
          ((- ∑ r : Fin 3, ∑ l : Fin 3,
              (jacobianMat3 Φ x)⁻¹ c r * pderiv3 u (pderiv3 l (fun w => Φ w r)) x *
                (jacobianMat3 Φ x)⁻¹ l k) * Γtilde x k i v +
           (jacobianMat3 Φ x)⁻¹ c k * pderiv3 u (fun y => Γtilde y k i v) x) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pderiv3_mul (differentiableAt_matrix_inv_entry3 (hJ_diff_all x) hJ c k)
            (hΓt_diff k i v) u,
          pderiv3_matrix_inv_entry3 hJ (hJ_diff_all x) u c k]
      rfl
    rw [hd_sum]
    simp_rw [christoffel3_pullback hΦ2 hg_diff hg_symm hJ hG]
    change (∑ k : Fin 3,
          ((- ∑ r : Fin 3, ∑ l : Fin 3,
              (jacobianMat3 Φ x)⁻¹ c r * pderiv3 u (pderiv3 l (fun w => Φ w r)) x *
                (jacobianMat3 Φ x)⁻¹ l k) * Γtilde x k i v +
           (jacobianMat3 Φ x)⁻¹ c k * pderiv3 u (fun y => Γtilde y k i v) x)) +
        (∑ l : Fin 3,
          (∑ r : Fin 3, (jacobianMat3 Φ x)⁻¹ c r *
            ((∑ s : Fin 3, ∑ t : Fin 3,
                christoffel3 g (Φ x) r s t * jacobianMat3 Φ x s u * jacobianMat3 Φ x t l) +
             pderiv3 u (pderiv3 l (fun w => Φ w r)) x)) *
          (∑ k : Fin 3, (jacobianMat3 Φ x)⁻¹ l k * Γtilde x k i v)) = _
    have hprod_collapse :
        (∑ l : Fin 3,
          (∑ r : Fin 3, (jacobianMat3 Φ x)⁻¹ c r *
            ((∑ s : Fin 3, ∑ t : Fin 3,
                christoffel3 g (Φ x) r s t * jacobianMat3 Φ x s u * jacobianMat3 Φ x t l) +
             pderiv3 u (pderiv3 l (fun w => Φ w r)) x)) *
          (∑ k : Fin 3, (jacobianMat3 Φ x)⁻¹ l k * Γtilde x k i v)) =
        (∑ k : Fin 3,
          (∑ r : Fin 3, ∑ l : Fin 3,
            (jacobianMat3 Φ x)⁻¹ c r * pderiv3 u (pderiv3 l (fun w => Φ w r)) x *
              (jacobianMat3 Φ x)⁻¹ l k) * Γtilde x k i v) +
        ∑ r : Fin 3, (jacobianMat3 Φ x)⁻¹ c r *
          (∑ s : Fin 3, ∑ t : Fin 3,
            christoffel3 g (Φ x) r s t * jacobianMat3 Φ x s u * Γtilde x t i v) := by
      have hsplit :
          (∑ l : Fin 3,
            (∑ r : Fin 3, (jacobianMat3 Φ x)⁻¹ c r *
              (∑ s : Fin 3, ∑ t : Fin 3,
                christoffel3 g (Φ x) r s t * jacobianMat3 Φ x s u * jacobianMat3 Φ x t l)) *
            (∑ k : Fin 3, (jacobianMat3 Φ x)⁻¹ l k * Γtilde x k i v)) =
          ∑ r : Fin 3, ∑ s : Fin 3, ∑ t : Fin 3, ∑ k : Fin 3,
            (jacobianMat3 Φ x)⁻¹ c r * christoffel3 g (Φ x) r s t * jacobianMat3 Φ x s u *
              Γtilde x k i v *
              (∑ l : Fin 3, jacobianMat3 Φ x t l * (jacobianMat3 Φ x)⁻¹ l k) := by
        simp only [Fin.sum_univ_three]
        ring
      have hsplit2 :
          (∑ l : Fin 3,
            (∑ r : Fin 3, (jacobianMat3 Φ x)⁻¹ c r *
              ((∑ s : Fin 3, ∑ t : Fin 3,
                  christoffel3 g (Φ x) r s t * jacobianMat3 Φ x s u * jacobianMat3 Φ x t l) +
               pderiv3 u (pderiv3 l (fun w => Φ w r)) x)) *
            (∑ k : Fin 3, (jacobianMat3 Φ x)⁻¹ l k * Γtilde x k i v)) =
          (∑ k : Fin 3,
            (∑ r : Fin 3, ∑ l : Fin 3,
              (jacobianMat3 Φ x)⁻¹ c r * pderiv3 u (pderiv3 l (fun w => Φ w r)) x *
                (jacobianMat3 Φ x)⁻¹ l k) * Γtilde x k i v) +
          (∑ l : Fin 3,
            (∑ r : Fin 3, (jacobianMat3 Φ x)⁻¹ c r *
              (∑ s : Fin 3, ∑ t : Fin 3,
                christoffel3 g (Φ x) r s t * jacobianMat3 Φ x s u * jacobianMat3 Φ x t l)) *
            (∑ k : Fin 3, (jacobianMat3 Φ x)⁻¹ l k * Γtilde x k i v)) := by
        simp only [Fin.sum_univ_three]
        ring
      rw [hsplit2, hsplit]
      congr 1
      simp_rw [hJK_entry]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [mul_assoc]
    rw [hprod_collapse]
    simp only [Fin.sum_univ_three]
    ring
  have hcurv_eq :
      riemannCurv3 (pullbackSym2_3 Φ g) x c i m j =
        (pderiv3 m (fun y => christoffel3 (pullbackSym2_3 Φ g) y c i j) x +
         ∑ l : Fin 3, christoffel3 (pullbackSym2_3 Φ g) x c m l *
           christoffel3 (pullbackSym2_3 Φ g) x l i j) -
        (pderiv3 j (fun y => christoffel3 (pullbackSym2_3 Φ g) y c i m) x +
         ∑ l : Fin 3, christoffel3 (pullbackSym2_3 Φ g) x c j l *
           christoffel3 (pullbackSym2_3 Φ g) x l i m) := by
    unfold riemannCurv3
    rw [Finset.sum_sub_distrib]
    ring
  rw [hcurv_eq, hhalf m j, hhalf j m, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_sub]
  congr 1
  rw [hdΓt m r i j, hdΓt j r i m]
  dsimp only [Γtilde]
  have hcomm2 : ∀ k u v : Fin 3,
      pderiv3 u (pderiv3 v (fun w => Φ w k)) x = pderiv3 v (pderiv3 u (fun w => Φ w k)) x :=
    fun k u v => pderiv3_comm u v (contDiff_coord_comp3 hΦ2 k).contDiffAt
  have hcomm3 :
      pderiv3 m (pderiv3 i (pderiv3 j (fun w => Φ w r))) x =
        pderiv3 j (pderiv3 i (pderiv3 m (fun w => Φ w r))) x := by
    have hfn1 : pderiv3 i (pderiv3 j (fun w => Φ w r)) =
        pderiv3 j (pderiv3 i (fun w => Φ w r)) :=
      funext fun y => pderiv3_comm i j (contDiff_coord_comp3 hΦ2 r).contDiffAt
    have hfn2 : pderiv3 i (pderiv3 m (fun w => Φ w r)) =
        pderiv3 m (pderiv3 i (fun w => Φ w r)) :=
      funext fun y => pderiv3_comm i m (contDiff_coord_comp3 hΦ2 r).contDiffAt
    rw [hfn1, hfn2]
    exact pderiv3_comm m j (hJ_cd2 r i).contDiffAt
  have hcs : ∀ a b : Fin 3,
      christoffel3 g (Φ x) r a b = christoffel3 g (Φ x) r b a :=
    fun a b => christoffel3_symm hg_symm (Φ x) r a b
  unfold riemannCurv3
  rw [hcomm3]
  simp only [Fin.sum_univ_three]
  simp_rw [hcomm2 _ m i, hcomm2 _ j i, hcomm2 _ m j,
    hcs 1 0, hcs 2 0, hcs 2 1]
  ring

lemma ricci3_pullback {Φ : Vec3 → Vec3} {g : Sym2Field3} {x : Vec3}
    (hΦ : ContDiff ℝ 3 Φ)
    (hg : ∀ p q : Fin 3, ContDiff ℝ 2 (fun z => g z p q))
    (hg_symm : ∀ z : Vec3, (g z).IsSymm)
    (hJ : IsUnit (jacobianMat3 Φ x).det)
    (hG : IsUnit (g (Φ x)).det) (i j : Fin 3) :
    ricci3 (pullbackSym2_3 Φ g) x i j =
      ∑ p : Fin 3, ∑ q : Fin 3,
        ricci3 g (Φ x) p q * jacobianMat3 Φ x p i * jacobianMat3 Φ x q j := by
  rw [ricci3_eq_sum_riemannCurv3]
  simp_rw [riemannCurv3_pullback hΦ hg hg_symm hJ hG, ricci3_eq_sum_riemannCurv3]
  have hKJ : ∀ r s : Fin 3,
      (∑ m : Fin 3, (jacobianMat3 Φ x)⁻¹ m r * jacobianMat3 Φ x s m) =
        if r = s then 1 else 0 := fun r s => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (jacobianMat3 Φ x) hJ) s) r
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    calc
      (∑ m : Fin 3, (jacobianMat3 Φ x)⁻¹ m r * jacobianMat3 Φ x s m)
        = ∑ m : Fin 3, jacobianMat3 Φ x s m * (jacobianMat3 Φ x)⁻¹ m r :=
            Finset.sum_congr rfl fun m _ => mul_comm _ _
      _ = if s = r then 1 else 0 := this
      _ = if r = s then 1 else 0 := by simp [eq_comm]
  calc
    (∑ m : Fin 3, ∑ r : Fin 3, (jacobianMat3 Φ x)⁻¹ m r *
        ∑ p : Fin 3, ∑ s : Fin 3, ∑ q : Fin 3,
          riemannCurv3 g (Φ x) r p s q *
            jacobianMat3 Φ x p i * jacobianMat3 Φ x s m * jacobianMat3 Φ x q j)
      = ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          (riemannCurv3 g (Φ x) r p s q * jacobianMat3 Φ x p i * jacobianMat3 Φ x q j) *
          (∑ m : Fin 3, (jacobianMat3 Φ x)⁻¹ m r * jacobianMat3 Φ x s m) := by
        have hswap : ∀ m : Fin 3,
            (∑ r : Fin 3, (jacobianMat3 Φ x)⁻¹ m r *
              ∑ p : Fin 3, ∑ s : Fin 3, ∑ q : Fin 3,
                riemannCurv3 g (Φ x) r p s q *
                  jacobianMat3 Φ x p i * jacobianMat3 Φ x s m * jacobianMat3 Φ x q j) =
            ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
              (riemannCurv3 g (Φ x) r p s q * jacobianMat3 Φ x p i * jacobianMat3 Φ x q j) *
              ((jacobianMat3 Φ x)⁻¹ m r * jacobianMat3 Φ x s m) := by
          intro m
          simp only [Fin.sum_univ_three]
          ring
        simp_rw [hswap]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ p : Fin 3, ∑ q : Fin 3,
          (∑ r : Fin 3, riemannCurv3 g (Φ x) r p r q) *
          jacobianMat3 Φ x p i * jacobianMat3 Φ x q j := by
        simp_rw [hKJ]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        simp only [Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.reduceEq]
        ring

lemma scalarCurvature3_pullback {Φ : Vec3 → Vec3} {g : Sym2Field3} {x : Vec3}
    (hΦ : ContDiff ℝ 3 Φ)
    (hg : ∀ p q : Fin 3, ContDiff ℝ 2 (fun z => g z p q))
    (hg_symm : ∀ z : Vec3, (g z).IsSymm)
    (hJ : IsUnit (jacobianMat3 Φ x).det)
    (hG : IsUnit (g (Φ x)).det) :
    scalarCurvature3 (pullbackSym2_3 Φ g) x = scalarCurvature3 g (Φ x) := by
  have hsc_eq : ∀ g' y, scalarCurvature3 g' y = covTrace3 g' (ricci3 g') y :=
    fun _ _ => rfl
  have hric_pb : ricci3 (pullbackSym2_3 Φ g) x = pullbackSym2_3 Φ (ricci3 g) x := by
    ext i j
    have h1 := ricci3_pullback hΦ hg hg_symm hJ hG i j
    have h2 := pullbackSym2_3_apply Φ (ricci3 g) x i j
    rw [h1, h2]
    simp only [Fin.sum_univ_three]
    ring
  unfold scalarCurvature3
  have hcov := covTrace3_pullback (k := ricci3 g) hJ hG
  unfold covTrace3 at hcov
  simpa only [hric_pb] using hcov

/-- Full `C³` diffeomorphism pullback invariance of `SatisfiesVacuumConstraints3` on `ℝ³`. -/
theorem SatisfiesVacuumConstraints3.pullback
    {Φ : Vec3 → Vec3} {g k : Sym2Field3} {Ω : Set Vec3}
    (hΦ : ContDiff ℝ 3 Φ)
    (hg : ∀ p q : Fin 3, ContDiff ℝ 2 (fun z => g z p q))
    (hk : ∀ p q : Fin 3, ContDiff ℝ 1 (fun z => k z p q))
    (hvac : SatisfiesVacuumConstraints3 g k Set.univ)
    (hJ : ∀ x ∈ Ω, IsUnit (jacobianMat3 Φ x).det) :
    SatisfiesVacuumConstraints3 (pullbackSym2_3 Φ g) (pullbackSym2_3 Φ k) Ω := by
  have hg_symm : ∀ z : Vec3, (g z).IsSymm := fun z => by
    ext p q
    have := congr_fun (congr_fun (hvac.riemannian z trivial).1 p) q
    simpa [Matrix.conjTranspose_apply] using this
  have hG : ∀ z : Vec3, IsUnit (g z).det := fun z =>
    isUnit_iff_ne_zero.mpr (ne_of_gt (hvac.riemannian z trivial).det_pos)
  have hg_diff : ∀ p q : Fin 3, Differentiable ℝ (fun z => g z p q) :=
    fun p q => ((hg p q).of_le one_le_two).differentiable one_ne_zero
  have hk_diff : ∀ p q : Fin 3, Differentiable ℝ (fun z => k z p q) :=
    fun p q => (hk p q).differentiable one_ne_zero
  have hΦ2 : ContDiff ℝ 2 Φ := hΦ.of_le (by norm_num)
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have hΦ_diff : ∀ y : Vec3, DifferentiableAt ℝ Φ y :=
    fun y => hΦ1.differentiable one_ne_zero y
  have hJ_diff_all : ∀ y : Vec3, ∀ m a : Fin 3,
      DifferentiableAt ℝ (fun w => jacobianMat3 Φ w m a) y := by
    intro y m a
    have hcm : ContDiff ℝ 2 (fun w => Φ w m) := contDiff_coord_comp3 hΦ2 m
    exact (contDiff_pderiv3 (n := 1) a hcm (by norm_num)).differentiable one_ne_zero y
  have htr_diff : ∀ z : Vec3, DifferentiableAt ℝ (covTrace3 g k) z := by
    intro z
    unfold covTrace3
    refine DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ => ?_
    exact (differentiableAt_matrix_inv_entry3 (fun a b => hg_diff a b z) (hG z) p q).fun_mul
      (hk_diff p q z)
  refine
    { riemannian := fun x hx =>
        posDef_pullbackSym2_3 (hvac.riemannian (Φ x) trivial) (hJ x hx)
      symExtrinsic := fun x _ =>
        isSymm_pullbackSym2_3 (hvac.symExtrinsic (Φ x) trivial)
      hamiltonian := fun x hx => ?_
      momentum := fun x hx i => ?_ }
  · rw [scalarCurvature3_pullback hΦ hg hg_symm (hJ x hx) (hG (Φ x)),
        covTrace3_pullback (hJ x hx) (hG (Φ x)),
        covNormSq3_pullback (hJ x hx) (hG (Φ x))]
    exact hvac.hamiltonian (Φ x) trivial
  · rw [covDiv3_pullback hΦ2 hg_diff hk_diff hg_symm (hJ x hx) (hG (Φ x)) i]
    have hcontJ : ContinuousAt (fun y => (jacobianMat3 Φ y).det) x :=
      (differentiableAt_matrix_det3 (hJ_diff_all x)).continuousAt
    have hev_tr : covTrace3 (pullbackSym2_3 Φ g) (pullbackSym2_3 Φ k) =ᶠ[nhds x]
        (fun y => covTrace3 g k (Φ y)) := by
      filter_upwards [hcontJ.eventually_ne (isUnit_iff_ne_zero.mp (hJ x hx))] with y hyJ
      exact covTrace3_pullback (isUnit_iff_ne_zero.mpr hyJ) (hG (Φ y))
    rw [pderiv3_eq_of_eventuallyEq hev_tr i,
        pderiv3_comp_vec3 (htr_diff (Φ x)) (hΦ_diff x) i,
        ← Finset.sum_sub_distrib]
    have hzero : ∀ q : Fin 3,
        (covDiv3 g k (Φ x) q - pderiv3 q (covTrace3 g k) (Φ x)) * jacobianMat3 Φ x q i = 0 := by
      intro q
      rw [hvac.momentum (Φ x) trivial q, zero_mul]
    simp only [ ← sub_mul, hzero, Finset.sum_const_zero]

end TruthMines.VacuumTrappedSurfaces

