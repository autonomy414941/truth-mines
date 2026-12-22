module

public import TruthMines.RotatingDegenerateHawkingRigidity.BoostedCollarBase

/-!
# Step 4B: Boost-Invariant Regular Collar Frame and `SO(2)` Equivariance

Constructs the two-sided regular collar frame `collarRegFrameMat4`, the unit-determinant Lorentz
boost scaling matrix `boostScaleMat4`, and the boosted frame `boostFrameMat4` with exact `SO(2)`
equivariance (`rotZ3` / `rotZMat4`) and uniform `O(1/|r|)` entry bounds across `r = 0`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real Topology

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-! ### Section C1: Boost-Invariant Regular Collar Frame and `SO(2)` Equivariance (`0 sorry`) -/

/-- Orthogonal `4 × 4` block `SO(2)` rotation matrix `diag([[cos θ, -sin θ], [sin θ, cos θ]], 1, 1)`
defined directly by pattern matching on `Fin 4` for fast definitional reduction. -/
def rotZMat4 (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun a b =>
  if a = 0 ∧ b = 0 then Real.cos θ
  else if a = 0 ∧ b = 1 then -Real.sin θ
  else if a = 1 ∧ b = 0 then Real.sin θ
  else if a = 1 ∧ b = 1 then Real.cos θ
  else if a = 2 ∧ b = 2 then 1
  else if a = 3 ∧ b = 3 then 1
  else 0

lemma rotZMat4_zero : rotZMat4 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZMat4]

lemma rotZMat4_transpose (θ : ℝ) : (rotZMat4 θ).transpose = rotZMat4 (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZMat4]

lemma rotZMat4_mul_neg (θ : ℝ) : rotZMat4 θ * rotZMat4 (-θ) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [rotZMat4] <;>
    nlinarith [Real.cos_sq_add_sin_sq θ]

lemma rotZMat4_neg_mul (θ : ℝ) : rotZMat4 (-θ) * rotZMat4 θ = 1 := by
  simpa using rotZMat4_mul_neg (-θ)

lemma rotZ3_norm_sq (θ : ℝ) (q : Vec3) :
    (rotZ3 θ q 0) ^ 2 + (rotZ3 θ q 1) ^ 2 + (rotZ3 θ q 2) ^ 2 =
      (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 := by
  have hcs := Real.cos_sq_add_sin_sq θ
  have h0 : rotZ3 θ q 0 = Real.cos θ * q 0 - Real.sin θ * q 1 := rfl
  have h1 : rotZ3 θ q 1 = Real.sin θ * q 0 + Real.cos θ * q 1 := rfl
  have h2 : rotZ3 θ q 2 = q 2 := rfl
  rw [h0, h1, h2]
  calc (Real.cos θ * q 0 - Real.sin θ * q 1) ^ 2 +
        (Real.sin θ * q 0 + Real.cos θ * q 1) ^ 2 + (q 2) ^ 2
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * ((q 0) ^ 2 + (q 1) ^ 2) + (q 2) ^ 2 := by ring
    _ = 1 * ((q 0) ^ 2 + (q 1) ^ 2) + (q 2) ^ 2 := by rw [hcs]
    _ = (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 := by ring

lemma rotZ3_inner (θ : ℝ) (x y : Vec3) :
    @inner ℝ Vec3 _ (rotZ3 θ x) (rotZ3 θ y) = @inner ℝ Vec3 _ x y := by
  rw [vec3_inner_eq_sum, vec3_inner_eq_sum]
  simp only [Fin.sum_univ_three]
  have hcs := Real.cos_sq_add_sin_sq θ
  change (Real.cos θ * x 0 - Real.sin θ * x 1) * (Real.cos θ * y 0 - Real.sin θ * y 1) +
      (Real.sin θ * x 0 + Real.cos θ * x 1) * (Real.sin θ * y 0 + Real.cos θ * y 1) +
      x 2 * y 2 =
    x 0 * y 0 + x 1 * y 1 + x 2 * y 2
  calc (Real.cos θ * x 0 - Real.sin θ * x 1) * (Real.cos θ * y 0 - Real.sin θ * y 1) +
        (Real.sin θ * x 0 + Real.cos θ * x 1) * (Real.sin θ * y 0 + Real.cos θ * y 1) +
        x 2 * y 2
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (x 0 * y 0 + x 1 * y 1) + x 2 * y 2 := by ring
    _ = 1 * (x 0 * y 0 + x 1 * y 1) + x 2 * y 2 := by rw [hcs]
    _ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by ring

lemma rotZ3_sphereTangentProj3 (θ : ℝ) (q u : Vec3) :
    rotZ3 θ (sphereTangentProj3 q u) = sphereTangentProj3 (rotZ3 θ q) (rotZ3 θ u) := by
  unfold sphereTangentProj3
  rw [← rotZ3_inner θ q u]
  ext i; fin_cases i <;> simp [rotZ3, mkVec3] <;> ring

/-- Continuous linear map wrapper `rotZ3CLM θ : Vec3 →L[ℝ] Vec3` for `rotZ3 θ`. -/
def rotZ3CLM (θ : ℝ) : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := rotZ3 θ
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [rotZ3, mkVec3] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [rotZ3, mkVec3] <;> ring }

@[simp] lemma rotZ3CLM_apply (θ : ℝ) (q : Vec3) : rotZ3CLM θ q = rotZ3 θ q := rfl

/-- Candidate horizon Killing generator `K(x) = T(x) - Ω_rot • Z(x)`. -/
def collarHorizonGen4 (T Z : VecField4) (Ω_rot : ℝ) : VecField4 :=
  fun x => T x - Ω_rot • Z x

/-- Pole-free `S²`-tangential pushforward `V_tan_i(r, q) = d(Ψ₀ r)_q (P_q e_i)` (`i ∈ Fin 3`). -/
def collarTanVec4 (Ψ₀ : ℝ → Vec3 → Vec4) (i : Fin 3) (r : ℝ) (q : Vec3) : Vec4 :=
  fderiv ℝ (Ψ₀ r) q (sphereTangentProj3 q (basisVec3 i))

/-- Unscaled `C^∞` regular collar `4`-frame `{E_reg_0, E_reg_1, E_reg_2, E_reg_3}` on
`Ioo (-r₀) r₀ ×ˢ O_S2` (smooth and nonsingular right across `{r = 0}` and across both poles). -/
def collarRegVec4 (T Z L₀ : VecField4) (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (a : Fin 4) (r : ℝ) (q : Vec3) : Vec4 :=
  match a with
  | ⟨0, _⟩ => collarTanVec4 Ψ₀ 0 r q + (q 0) • L₀ (Ψ₀ r q)
  | ⟨1, _⟩ => collarTanVec4 Ψ₀ 1 r q + (q 1) • L₀ (Ψ₀ r q)
  | ⟨2, _⟩ => collarTanVec4 Ψ₀ 2 r q + (q 2) • L₀ (Ψ₀ r q)
  | ⟨3, _⟩ => collarHorizonGen4 T Z Ω_rot (Ψ₀ r q)

/-- `4 × 4` column matrix `M_reg(r, q)_{μ, a} = (E_reg_a(r, q))_μ` of `collarRegVec4`. -/
def collarRegFrameMat4 (T Z L₀ : VecField4) (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (r : ℝ) (q : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ a => collarRegVec4 T Z L₀ Ω_rot Ψ₀ a r q μ

/-- Zero-padded extension `(q₀, q₁, q₂, 0)` of `q : Vec3` to `Fin 4 → ℝ`. -/
def padVec3_4 (q : Vec3) : Fin 4 → ℝ
  | ⟨0, _⟩ => q 0
  | ⟨1, _⟩ => q 1
  | ⟨2, _⟩ => q 2
  | ⟨3, _⟩ => 0

@[simp] lemma padVec3_4_zero (q : Vec3) : padVec3_4 q 0 = q 0 := rfl
@[simp] lemma padVec3_4_one (q : Vec3) : padVec3_4 q 1 = q 1 := rfl
@[simp] lemma padVec3_4_two (q : Vec3) : padVec3_4 q 2 = q 2 := rfl
@[simp] lemma padVec3_4_three (q : Vec3) : padVec3_4 q 3 = 0 := rfl

/-- Explicit `4 × 4` rank-1 radial boost scaling matrix
`S_boost(r, q) = diag(I_3 + ((r - 1) / |q|²) q qᵀ, r⁻¹)`. -/
def boostScaleMat4 (r : ℝ) (q : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  let nsq := (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2
  let c := (r - 1) / nsq
  fun a b =>
    if a = 3 ∧ b = 3 then r⁻¹
    else (if a ≠ 3 ∧ a = b then (1 : ℝ) else 0) + c * padVec3_4 q a * padVec3_4 q b

private lemma boost_proj_mul_coeff {r nsq : ℝ} (hr : r ≠ 0) (hnsq : nsq ≠ 0) :
    (r - 1) / nsq + (r⁻¹ - 1) / nsq + ((r - 1) / nsq) * ((r⁻¹ - 1) / nsq) * nsq = 0 := by
  field_simp [hr, hnsq]; ring

lemma boostScaleMat4_mul_inv {r : ℝ} {q : Vec3}
    (hr : r ≠ 0) (hq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0) :
    boostScaleMat4 r q * boostScaleMat4 r⁻¹ q = 1 := by
  have hcoeff := boost_proj_mul_coeff hr hq
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  by_cases ha3 : a = 3
  · subst ha3
    by_cases hb3 : b = 3
    · subst hb3
      simp [boostScaleMat4, inv_mul_cancel₀ hr]
    · simp [boostScaleMat4, hb3, Ne.symm hb3]
  · by_cases hb3 : b = 3
    · subst hb3
      simp [boostScaleMat4, ha3]
    · simp only [boostScaleMat4, Matrix.one_apply, Fin.isValue, ha3, hb3, false_and, and_false,
        ite_false, padVec3_4_zero, padVec3_4_one, padVec3_4_two, padVec3_4_three,
        mul_zero, add_zero]
      fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          padVec3_4_zero, padVec3_4_one, padVec3_4_two,
          ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false,
          ite_true, ite_false] at ha3 hb3 ⊢
      · linear_combination (q 0 * q 0) * hcoeff
      · linear_combination (q 0 * q 1) * hcoeff
      · linear_combination (q 0 * q 2) * hcoeff
      · linear_combination (q 1 * q 0) * hcoeff
      · linear_combination (q 1 * q 1) * hcoeff
      · linear_combination (q 1 * q 2) * hcoeff
      · linear_combination (q 2 * q 0) * hcoeff
      · linear_combination (q 2 * q 1) * hcoeff
      · linear_combination (q 2 * q 2) * hcoeff

lemma boostScaleMat4_inv_mul {r : ℝ} {q : Vec3}
    (hr : r ≠ 0) (hq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0) :
    boostScaleMat4 r⁻¹ q * boostScaleMat4 r q = 1 := by
  simpa using boostScaleMat4_mul_inv (inv_ne_zero hr) hq

lemma boostScaleMat4_rotZ3_comm (θ r : ℝ) (q : Vec3) :
    boostScaleMat4 r (rotZ3 θ q) * rotZMat4 θ = rotZMat4 θ * boostScaleMat4 r q := by
  have hnsq := rotZ3_norm_sq θ q
  have h0 : rotZ3 θ q 0 = Real.cos θ * q 0 - Real.sin θ * q 1 := rfl
  have h1 : rotZ3 θ q 1 = Real.sin θ * q 0 + Real.cos θ * q 1 := rfl
  have h2 : rotZ3 θ q 2 = q 2 := rfl
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq θ]
  have hsin3 : Real.sin θ ^ 3 = Real.sin θ * (1 - Real.cos θ ^ 2) := by
    rw [pow_succ, hsin2]; ring
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    (dsimp only [boostScaleMat4, rotZMat4];
     try rw [hnsq];
     simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
       padVec3_4_zero, padVec3_4_one, padVec3_4_two, padVec3_4_three,
       h0, h1, h2, and_self, and_false, false_and, ne_eq, not_false_eq_true, not_true_eq_false,
       ite_true, ite_false];
     ring_nf;
     try rw [hsin3];
     try rw [hsin2];
     try ring)

lemma boostScaleMat4_entry_bound {r : ℝ} {q : Vec3}
    (hr_pos : 0 < |r|) (hr_le1 : |r| ≤ 1)
    (hq_lo : (1 / 2 : ℝ) ≤ (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)
    (hq_hi : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≤ 2)
    (a b : Fin 4) :
    |boostScaleMat4 r q a b| ≤ 10 / |r| ∧
    |boostScaleMat4 r⁻¹ q a b| ≤ 10 / |r| := by
  have hr_inv_ge1 : (1 : ℝ) ≤ |r|⁻¹ := by
    have h := (one_le_div hr_pos).mpr hr_le1
    rwa [one_div] at h
  have h10 : 10 * |r|⁻¹ = 10 / |r| := by ring
  have hpad_sq : ∀ k : Fin 4, (padVec3_4 q k) ^ 2 ≤ 2 := by
    intro k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      padVec3_4_zero, padVec3_4_one, padVec3_4_two, padVec3_4_three]
    · nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), hq_hi]
    · nlinarith [sq_nonneg (q 0), sq_nonneg (q 2), hq_hi]
    · nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), hq_hi]
    · norm_num
  have hprod_le : |padVec3_4 q a * padVec3_4 q b| ≤ 2 := by
    rw [abs_mul]
    nlinarith [hpad_sq a, hpad_sq b, sq_abs (padVec3_4 q a), sq_abs (padVec3_4 q b),
      sq_nonneg (|padVec3_4 q a| - |padVec3_4 q b|),
      abs_nonneg (padVec3_4 q a), abs_nonneg (padVec3_4 q b)]
  have hc1 : |(r - 1) / ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)| ≤ 4 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)]
    have hnum : |r - 1| ≤ 2 := by
      have h1 := abs_sub r 1; norm_num at h1; linarith
    rw [div_le_iff₀ (by linarith)]; linarith
  have hc2 : |(r⁻¹ - 1) / ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)| ≤ 4 * |r|⁻¹ := by
    rw [abs_div, abs_of_pos (by linarith : 0 < (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)]
    have hnum : |r⁻¹ - 1| ≤ 2 * |r|⁻¹ := by
      have h1 := abs_sub r⁻¹ 1
      rw [abs_inv] at h1; norm_num at h1; linarith [hr_inv_ge1]
    rw [div_le_iff₀ (by linarith)]; nlinarith [hq_lo, hr_inv_ge1, hnum]
  have he1 : |((r - 1) / ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)) * padVec3_4 q a * padVec3_4 q b| ≤
      8 * |r|⁻¹ := by
    rw [mul_assoc, abs_mul]
    have hm := mul_le_mul hc1 hprod_le (abs_nonneg _) (by norm_num)
    nlinarith [hr_inv_ge1]
  have he2 : |((r⁻¹ - 1) / ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)) * padVec3_4 q a * padVec3_4 q b| ≤
      8 * |r|⁻¹ := by
    rw [mul_assoc, abs_mul]
    have hm := mul_le_mul hc2 hprod_le (abs_nonneg _) (by positivity)
    linarith
  rw [← h10]
  dsimp only [boostScaleMat4]
  refine ⟨?_, ?_⟩
  · split_ifs with h33 hd
    · rw [abs_inv]; linarith [hr_inv_ge1]
    · have htri := abs_add_le (1 : ℝ)
        (((r - 1) / ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)) * padVec3_4 q a * padVec3_4 q b)
      norm_num at htri
      have htri' : |1 + (r - 1) / ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2) * padVec3_4 q a * padVec3_4 q b| ≤
          1 + |((r - 1) / ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)) * padVec3_4 q a * padVec3_4 q b| := by
        simpa [abs_mul] using htri
      linarith [htri', he1, hr_inv_ge1]
    · rw [zero_add]; linarith [he1, hr_inv_ge1]
  · split_ifs with h33 hd
    · rw [inv_inv]; linarith [hr_le1, hr_inv_ge1]
    · have htri := abs_add_le (1 : ℝ)
        (((r⁻¹ - 1) / ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)) * padVec3_4 q a * padVec3_4 q b)
      norm_num at htri
      have htri' : |1 + (r⁻¹ - 1) / ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2) * padVec3_4 q a * padVec3_4 q b| ≤
          1 + |((r⁻¹ - 1) / ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)) * padVec3_4 q a * padVec3_4 q b| := by
        simpa [abs_mul] using htri
      linarith [htri', he2, hr_inv_ge1]
    · rw [zero_add]; linarith [he2, hr_inv_ge1]

lemma contDiff_sphereTangentProj3 (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => sphereTangentProj3 q (basisVec3 i)) := by
  have hpi : ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => q j) :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => @inner ℝ Vec3 _ q (basisVec3 i)) := by
    have heq : (fun q : Vec3 => @inner ℝ Vec3 _ q (basisVec3 i)) =
        fun q : Vec3 => ∑ j : Fin 3, q j * basisVec3 i j := by
      ext q; exact vec3_inner_eq_sum q (basisVec3 i)
    rw [heq]
    exact ContDiff.sum fun j _ => (hpi j).mul contDiff_const
  unfold sphereTangentProj3
  exact contDiff_const.sub (hinner.smul contDiff_id)

lemma collarTanVec4_eq_uncurry {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} {r₀ : ℝ}
    (hOpen_O : IsOpen O_S2)
    (hΨ₀ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (i : Fin 3) {r : ℝ} (hr : r ∈ Ioo (-r₀) r₀) {q : Vec3} (hq : q ∈ O_S2) :
    collarTanVec4 Ψ₀ i r q =
      fderiv ℝ (Function.uncurry Ψ₀) (r, q) ((0 : ℝ), sphereTangentProj3 q (basisVec3 i)) := by
  have hOpenS : IsOpen (Ioo (-r₀) r₀ ×ˢ O_S2) := isOpen_Ioo.prod hOpen_O
  have hdiff : DifferentiableAt ℝ (Function.uncurry Ψ₀) (r, q) :=
    (hΨ₀.contDiffAt (hOpenS.mem_nhds ⟨hr, hq⟩)).differentiableAt (by simp)
  have hinj : HasFDerivAt (fun z : Vec3 => (r, z))
      ((0 : Vec3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec3)) q :=
    (hasFDerivAt_const r q).prodMk (hasFDerivAt_id q)
  have hcomp : HasFDerivAt (Ψ₀ r)
      ((fderiv ℝ (Function.uncurry Ψ₀) (r, q)).comp
        ((0 : Vec3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec3))) q :=
    hdiff.hasFDerivAt.comp q hinj
  unfold collarTanVec4
  rw [hcomp.fderiv]
  rfl

lemma contDiffOn_collarRegFrameMat4
    {U : Set Vec4} (_hOpenU : IsOpen U)
    {T Z L₀ : VecField4} {Ω_rot r₀ : ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3}
    (hOpen_O : IsOpen O_S2)
    (hT : ContDiffOn ℝ (⊤ : ℕ∞) T U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hΨ₀ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U) :
    ∀ μ a : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
        (Ioo (-r₀) r₀ ×ˢ O_S2) := by
  let S := Ioo (-r₀) r₀ ×ˢ O_S2
  have hOpenS : IsOpen S := isOpen_Ioo.prod hOpen_O
  have hmaps : MapsTo (Function.uncurry Ψ₀) S U := fun p hp => hΨ₀_U p.1 hp.1 p.2 hp.2
  have hDΨ : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry Ψ₀)) S :=
    hΨ₀.fderiv_of_isOpen hOpenS (by simp)
  have htan : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => collarTanVec4 Ψ₀ i p.1 p.2) S := by
    intro i
    have hdir : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => ((0 : ℝ), sphereTangentProj3 p.2 (basisVec3 i))) S :=
      (contDiff_const.prodMk ((contDiff_sphereTangentProj3 i).comp contDiff_snd)).contDiffOn
    exact (hDΨ.clm_apply hdir).congr fun p hp =>
      collarTanVec4_eq_uncurry hOpen_O hΨ₀ i hp.1 hp.2
  have hL₀_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => L₀ (Ψ₀ p.1 p.2)) S :=
    hL₀.comp hΨ₀ hmaps
  have hK_comp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarHorizonGen4 T Z Ω_rot (Ψ₀ p.1 p.2)) S :=
    (hT.sub ((contDiffOn_const (c := Ω_rot)).smul hZ)).comp hΨ₀ hmaps
  have hq_coord : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 i) S :=
    fun i => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffOn
  intro μ a
  have hproj4 : ContDiff ℝ (⊤ : ℕ∞) (fun v : Vec4 => v μ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff
  fin_cases a
  · exact hproj4.comp_contDiffOn ((htan 0).add ((hq_coord 0).smul hL₀_comp))
  · exact hproj4.comp_contDiffOn ((htan 1).add ((hq_coord 1).smul hL₀_comp))
  · exact hproj4.comp_contDiffOn ((htan 2).add ((hq_coord 2).smul hL₀_comp))
  · exact hproj4.comp_contDiffOn hK_comp

/-- Non-degeneracy of `collarRegFrameMat4` at `{0} × unitSphere2` (`0 sorry`):
whenever `L₀` and `K = T - Ω_rot • Z` form a calibrated transverse null pair (`g(L₀, L₀) = 0`,
`g(K, K) = 0`, `g(K, L₀) = 1`) orthogonal to `d(Ψ₀ 0)_q (T_q S²)` and `(Σ̃₀, g|_{Σ̃₀})` is
spacelike, `(collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ 0 q).det ≠ 0` for every `q ∈ unitSphere2`. -/
lemma collarRegFrameMat4_det_ne_zero_on_horizon
    {g : Sym2Field4} {T Z L₀ : VecField4} {Ω_rot : ℝ} {Ψ₀ : ℝ → Vec3 → Vec4}
    {q : Vec3} (hq : q ∈ unitSphere2)
    (hSymm : (g (Ψ₀ 0 q)).IsSymm)
    (hL₀_null : quadForm4 (g (Ψ₀ 0 q)) (L₀ (Ψ₀ 0 q)) = 0)
    (hK_null : quadForm4 (g (Ψ₀ 0 q)) (collarHorizonGen4 T Z Ω_rot (Ψ₀ 0 q)) = 0)
    (hKL₀ : bilinForm4 (g (Ψ₀ 0 q)) (collarHorizonGen4 T Z Ω_rot (Ψ₀ 0 q)) (L₀ (Ψ₀ 0 q)) = 1)
    (hL₀_orth : ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (g (Ψ₀ 0 q)) (L₀ (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) = 0)
    (hK_orth : ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (g (Ψ₀ 0 q)) (collarHorizonGen4 T Z Ω_rot (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) = 0)
    (h_spacelike : ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 → u ≠ 0 →
      0 < quadForm4 (g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u)) :
    (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ 0 q).det ≠ 0 := by
  let M := collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ 0 q
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro c₁ c₂ hmul
  have hdiff : M.mulVec (c₁ - c₂) = 0 := by
    rw [Matrix.mulVec_sub, hmul, sub_self]
  set c : Fin 4 → ℝ := c₁ - c₂
  let v3 : Vec3 := mkVec3 (c 0) (c 1) (c 2)
  let lam : ℝ := @inner ℝ Vec3 _ q v3
  let u : Vec3 := sphereTangentProj3 q v3
  have hu_orth : @inner ℝ Vec3 _ q u = 0 := inner_sphereTangentProj3_self hq v3
  have hv3_decomp : c 0 • basisVec3 0 + c 1 • basisVec3 1 + c 2 • basisVec3 2 = v3 := by
    ext i; fin_cases i <;> simp [v3, mkVec3, basisVec3, EuclideanSpace.single]
  have hu_sum : c 0 • sphereTangentProj3 q (basisVec3 0) +
      c 1 • sphereTangentProj3 q (basisVec3 1) +
      c 2 • sphereTangentProj3 q (basisVec3 2) = u := by
    have hlin : ∀ a b : Vec3, sphereTangentProj3 q (a + b) =
        sphereTangentProj3 q a + sphereTangentProj3 q b := fun a b => by
      unfold sphereTangentProj3; rw [inner_add_right, add_smul]; abel
    have hsm : ∀ (r : ℝ) (a : Vec3), sphereTangentProj3 q (r • a) =
        r • sphereTangentProj3 q a := fun r a => by
      unfold sphereTangentProj3; rw [inner_smul_right, mul_smul, smul_sub]
    dsimp [u]
    rw [← hv3_decomp, hlin, hlin, hsm, hsm, hsm]
  have hlam_eq : c 0 * q 0 + c 1 * q 1 + c 2 * q 2 = lam := by
    dsimp [lam]; rw [vec3_inner_eq_sum, Fin.sum_univ_three]
    simp [v3, mkVec3]; ring
  have hvec0 : fderiv ℝ (Ψ₀ 0) q u + lam • L₀ (Ψ₀ 0 q) +
      (c 3) • collarHorizonGen4 T Z Ω_rot (Ψ₀ 0 q) = 0 := by
    ext μ
    have hm := congr_fun hdiff μ
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four, collarRegFrameMat4,
      collarRegVec4, collarTanVec4, Pi.zero_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hm
    have hfu : (fderiv ℝ (Ψ₀ 0) q u) μ =
        c 0 * (fderiv ℝ (Ψ₀ 0) q (sphereTangentProj3 q (basisVec3 0))) μ +
        c 1 * (fderiv ℝ (Ψ₀ 0) q (sphereTangentProj3 q (basisVec3 1))) μ +
        c 2 * (fderiv ℝ (Ψ₀ 0) q (sphereTangentProj3 q (basisVec3 2))) μ := by
      rw [← hu_sum, map_add, map_add, map_smul, map_smul, map_smul]
      simp
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    linear_combination hfu - hlam_eq * (L₀ (Ψ₀ 0 q)) μ + hm
  let G0 := g (Ψ₀ 0 q)
  let K0 := collarHorizonGen4 T Z Ω_rot (Ψ₀ 0 q)
  let L0 := L₀ (Ψ₀ 0 q)
  let Du := fderiv ℝ (Ψ₀ 0) q u
  have hpairK : bilinForm4 G0 (Du + lam • L0 + (c 3) • K0) K0 = 0 := by
    rw [hvec0]; unfold bilinForm4; simp
  rw [bilinForm4_add_left, bilinForm4_add_left, bilinForm4_smul_left, bilinForm4_smul_left,
      bilinForm4_symm hSymm Du K0, hK_orth u hu_orth,
      bilinForm4_symm hSymm L0 K0, hKL₀] at hpairK
  have hKK : bilinForm4 G0 K0 K0 = 0 := hK_null
  rw [hKK] at hpairK
  have hlam0 : lam = 0 := by linarith [hpairK]
  have hpairL : bilinForm4 G0 (Du + lam • L0 + (c 3) • K0) L0 = 0 := by
    rw [hvec0]; unfold bilinForm4; simp
  rw [bilinForm4_add_left, bilinForm4_add_left, bilinForm4_smul_left, bilinForm4_smul_left,
      bilinForm4_symm hSymm Du L0, hL₀_orth u hu_orth, hKL₀] at hpairL
  have hLL : bilinForm4 G0 L0 L0 = 0 := hL₀_null
  rw [hLL] at hpairL
  have hc3 : c 3 = 0 := by linarith [hpairL]
  have hDu0 : Du = 0 := by
    have h := hvec0; rw [hlam0, hc3, zero_smul, zero_smul, add_zero, add_zero] at h; exact h
  have hu0 : u = 0 := by
    by_contra hu_ne
    have hpos := h_spacelike u hu_orth hu_ne
    change 0 < quadForm4 G0 Du at hpos
    rw [hDu0] at hpos
    unfold quadForm4 bilinForm4 at hpos; simp at hpos
  have hv3_zero : v3 = 0 := by
    have h : u = v3 - lam • q := rfl
    rw [hu0, hlam0, zero_smul, sub_zero] at h
    exact h.symm
  have hc0 : c 0 = 0 := by simpa [v3, mkVec3] using congr_arg (fun w : Vec3 => w 0) hv3_zero
  have hc1 : c 1 = 0 := by simpa [v3, mkVec3] using congr_arg (fun w : Vec3 => w 1) hv3_zero
  have hc2 : c 2 = 0 := by simpa [v3, mkVec3] using congr_arg (fun w : Vec3 => w 2) hv3_zero
  ext a
  have hca : c a = 0 := by fin_cases a <;> assumption
  dsimp [c] at hca
  linarith

/-- Pushforward invariance of `(T, Z, L₀)` under `ΦZ θ` derived directly by differentiating the
flow commutation identities `ΦT s ∘ ΦZ θ = ΦZ θ ∘ ΦT s`, `ΦZ (θ + τ) = ΦZ τ ∘ ΦZ θ`, and
`ΦZ θ (Ψ₀ s q) = Ψ₀ s (rotZ3 θ q)` (`0 sorry`). -/
lemma fderiv_flow_preserves_T_Z_L0
    {U : Set Vec4} (hOpenU : IsOpen U)
    {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} {a₀ r₀ : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2) :
    (∀ θ : ℝ, ∀ x ∈ U, fderiv ℝ (ΦZ θ) x (T x) = T (ΦZ θ x)) ∧
    (∀ θ : ℝ, ∀ x ∈ U, fderiv ℝ (ΦZ θ) x (Z x) = Z (ΦZ θ x)) ∧
    (∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      fderiv ℝ (ΦZ θ) (Ψ₀ r q) (L₀ (Ψ₀ r q)) = L₀ (ΦZ θ (Ψ₀ r q))) := by
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hOpenU
  have hΦZ_diff : ∀ (θ : ℝ) {z : Vec4}, z ∈ U → DifferentiableAt ℝ (ΦZ θ) z := fun θ {z} hz =>
    ((hΦZ_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hz⟩)).differentiableAt (by simp)).comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ z).differentiableAt
  refine ⟨fun θ x hx => ?_, fun θ x hx => ?_, fun θ r hr q hq => ?_⟩
  · have hT_d : HasDerivAt (fun s => ΦT s x) (T x) 0 :=
      hasDerivAt_vec4_of_coords (hΦT_gen x hx)
    have hT_d' : HasDerivAt (fun s => ΦT s (ΦZ θ x)) (T (ΦZ θ x)) 0 :=
      hasDerivAt_vec4_of_coords (hΦT_gen (ΦZ θ x) (hΦZ_U θ hx))
    have h0 : ΦT 0 x = x := hΦT_zero x hx
    have hc : HasDerivAt (fun s => ΦZ θ (ΦT s x)) (fderiv ℝ (ΦZ θ) x (T x)) 0 := by
      have hc0 := HasFDerivAt.comp_hasDerivAt 0
        ((hΦZ_diff θ (h0.symm ▸ hx)).hasFDerivAt) hT_d
      rwa [h0] at hc0
    have hfn : (fun s => ΦZ θ (ΦT s x)) = fun s => ΦT s (ΦZ θ x) :=
      funext fun s => (hFlows s θ x hx).symm
    rw [hfn] at hc
    exact hc.unique hT_d'
  · have hZ_d : HasDerivAt (fun τ => ΦZ τ x) (Z x) 0 :=
      hasDerivAt_vec4_of_coords (hΦZ_gen x hx)
    have hZ_d' : HasDerivAt (fun τ => ΦZ τ (ΦZ θ x)) (Z (ΦZ θ x)) 0 :=
      hasDerivAt_vec4_of_coords (hΦZ_gen (ΦZ θ x) (hΦZ_U θ hx))
    have h0 : ΦZ 0 x = x := hΦZ_zero x hx
    have hc : HasDerivAt (fun τ => ΦZ θ (ΦZ τ x)) (fderiv ℝ (ΦZ θ) x (Z x)) 0 := by
      have hc0 := HasFDerivAt.comp_hasDerivAt 0
        ((hΦZ_diff θ (h0.symm ▸ hx)).hasFDerivAt) hZ_d
      rwa [h0] at hc0
    have hfn : (fun τ => ΦZ θ (ΦZ τ x)) = fun τ => ΦZ τ (ΦZ θ x) := by
      ext τ
      rw [← hΦZ_add θ τ x hx, add_comm, hΦZ_add τ θ x hx]
    rw [hfn] at hc
    exact hc.unique hZ_d'
  · have h0_ioo : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
    have hxU : Ψ₀ r q ∈ U := hΨ₀_U r hr q hq
    have hx0U : Ψ₀ 0 q ∈ U := hΨ₀_U 0 h0_ioo q hq
    have hc : HasDerivAt (fun s => ΦZ θ (Ψ₀ s q))
        (fderiv ℝ (ΦZ θ) (Ψ₀ r q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q))) r :=
      HasFDerivAt.comp_hasDerivAt r (hΦZ_diff θ hxU).hasFDerivAt (hΨ₀_deriv r hr q hq)
    have h_rhs0 := hΨ₀_deriv r hr (rotZ3 θ q) (hrot_O θ hq)
    have hev : (fun s => ΦZ θ (Ψ₀ s q)) =ᶠ[nhds r] fun s => Ψ₀ s (rotZ3 θ q) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      exact hΨ₀_eq θ s hs q hq
    have h_rhs : HasDerivAt (fun s => ΦZ θ (Ψ₀ s q))
        (Γ_DL (Ψ₀ 0 (rotZ3 θ q)) • L₀ (Ψ₀ r (rotZ3 θ q))) r :=
      h_rhs0.congr_of_eventuallyEq hev
    have heq := hc.unique h_rhs
    rw [map_smul, ← hΨ₀_eq θ 0 h0_ioo q hq, ← hΨ₀_eq θ r hr q hq, hΓ_ΦZ θ (Ψ₀ 0 q) hx0U] at heq
    have hΓ_ne : Γ_DL (Ψ₀ 0 q) ≠ 0 := by
      have hb := (hΓ_bds (Ψ₀ 0 q) hx0U).1
      have ha2 : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀
      linarith
    exact (smul_right_injective Vec4 hΓ_ne) heq

/-- Exact `SO(2)` equivariance of `collarRegFrameMat4`:
`jacobianMat4 (ΦZ θ) (Ψ₀ r q) * M_reg(r, q) = M_reg(r, rotZ3 θ q) * rotZMat4 θ` (`0 sorry`). -/
lemma collarRegFrameMat4_rotZ3_equivariant
    {U : Set Vec4} (hOpenU : IsOpen U)
    {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} (hOpen_O : IsOpen O_S2)
    {Ω_rot a₀ r₀ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (θ : ℝ) {r : ℝ} (hr : r ∈ Ioo (-r₀) r₀) {q : Vec3} (hq : q ∈ O_S2) :
    jacobianMat4 (ΦZ θ) (Ψ₀ r q) * collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q =
      collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 θ q) * rotZMat4 θ := by
  rcases fderiv_flow_preserves_T_Z_L0 hOpenU ha₀ hr₀ hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero
    hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_O with
    ⟨hT_eq, hZ_eq, hL_eq⟩
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hOpenU
  have hxU : Ψ₀ r q ∈ U := hΨ₀_U r hr q hq
  have hΦZ_diff : DifferentiableAt ℝ (ΦZ θ) (Ψ₀ r q) :=
    ((hΦZ_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hxU⟩)).differentiableAt (by simp)).comp (Ψ₀ r q)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ (Ψ₀ r q)).differentiableAt
  have hOpenS : IsOpen (Ioo (-r₀) r₀ ×ˢ O_S2) := isOpen_Ioo.prod hOpen_O
  have hΨr_diff : ∀ {z : Vec3}, z ∈ O_S2 → DifferentiableAt ℝ (Ψ₀ r) z := fun {z} hz =>
    ((hΨ₀_sm.contDiffAt (hOpenS.mem_nhds ⟨hr, hz⟩)).differentiableAt (by simp)).comp z
      ((hasFDerivAt_const r z).prodMk (hasFDerivAt_id z)).differentiableAt
  -- Helper: jacobianMat4 (ΦZ θ) x mulVec v equals fderiv ℝ (ΦZ θ) x v
  have hJ_apply : ∀ (v : Vec4) (μ : Fin 4),
      ∑ ν : Fin 4, jacobianMat4 (ΦZ θ) (Ψ₀ r q) μ ν * v ν = (fderiv ℝ (ΦZ θ) (Ψ₀ r q) v) μ := by
    intro v μ
    let pμ : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 μ)
    have hpμ : ∀ w : Vec4, pμ w = w μ := fun w => by
      change @inner ℝ Vec4 _ (basisVec4 μ) w = w μ
      fin_cases μ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    have hfn : (fun z : Vec4 => ΦZ θ z μ) = pμ ∘ ΦZ θ := by ext z; exact (hpμ (ΦZ θ z)).symm
    have hlin : (fderiv ℝ (ΦZ θ) (Ψ₀ r q) v) μ = fderiv ℝ (fun z => ΦZ θ z μ) (Ψ₀ r q) v := by
      rw [hfn, fderiv_comp (Ψ₀ r q) pμ.differentiableAt hΦZ_diff, pμ.fderiv,
          ContinuousLinearMap.comp_apply, hpμ]
    rw [hlin]
    conv_rhs => rw [vec4_eq_sum_basis v, map_sum]
    apply Finset.sum_congr rfl
    intro ν _
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  -- Helper: fderiv ℝ (ΦZ θ) (Ψ₀ r q) (collarTanVec4 Ψ₀ i r q)
  have htan_push : ∀ i : Fin 3,
      fderiv ℝ (ΦZ θ) (Ψ₀ r q) (collarTanVec4 Ψ₀ i r q) =
        fderiv ℝ (Ψ₀ r) (rotZ3 θ q)
          (sphereTangentProj3 (rotZ3 θ q) (rotZ3 θ (basisVec3 i))) := by
    intro i
    unfold collarTanVec4
    have hcomp1 : fderiv ℝ (ΦZ θ) (Ψ₀ r q) (fderiv ℝ (Ψ₀ r) q (sphereTangentProj3 q (basisVec3 i))) =
        fderiv ℝ (ΦZ θ ∘ Ψ₀ r) q (sphereTangentProj3 q (basisVec3 i)) := by
      rw [fderiv_comp q hΦZ_diff (hΨr_diff hq), ContinuousLinearMap.comp_apply]
    have hev : (ΦZ θ ∘ Ψ₀ r) =ᶠ[nhds q] (Ψ₀ r ∘ rotZ3CLM θ) := by
      filter_upwards [hOpen_O.mem_nhds hq] with z hz
      exact hΨ₀_eq θ r hr z hz
    have hcomp2 : fderiv ℝ (Ψ₀ r ∘ rotZ3CLM θ) q =
        (fderiv ℝ (Ψ₀ r) (rotZ3CLM θ q)).comp (fderiv ℝ (rotZ3CLM θ) q) :=
      fderiv_comp q (hΨr_diff (by simpa only [rotZ3CLM_apply] using hrot_O θ hq))
        (rotZ3CLM θ).differentiableAt
    rw [hcomp1, hev.fderiv_eq, hcomp2,
        (rotZ3CLM θ).fderiv, ContinuousLinearMap.comp_apply, rotZ3CLM_apply, rotZ3CLM_apply,
        rotZ3_sphereTangentProj3]
  have he0 : rotZ3 θ (basisVec3 0) = Real.cos θ • basisVec3 0 + Real.sin θ • basisVec3 1 := by
    ext j; fin_cases j <;> simp [rotZ3, mkVec3, basisVec3, EuclideanSpace.single]
  have he1 : rotZ3 θ (basisVec3 1) = (-Real.sin θ) • basisVec3 0 + Real.cos θ • basisVec3 1 := by
    ext j; fin_cases j <;> simp [rotZ3, mkVec3, basisVec3, EuclideanSpace.single]
  have he2 : rotZ3 θ (basisVec3 2) = basisVec3 2 := by
    ext j; fin_cases j <;> simp [rotZ3, mkVec3, basisVec3, EuclideanSpace.single]
  have hproj_lin : ∀ (q' a b : Vec3) (ca cb : ℝ),
      sphereTangentProj3 q' (ca • a + cb • b) =
        ca • sphereTangentProj3 q' a + cb • sphereTangentProj3 q' b := by
    intro q' a b ca cb
    unfold sphereTangentProj3
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    ext j; simp; ring
  have hq0_rot : q 0 = Real.cos θ * (rotZ3 θ q 0) + Real.sin θ * (rotZ3 θ q 1) := by
    have hcs := Real.cos_sq_add_sin_sq θ
    change q 0 = Real.cos θ * (Real.cos θ * q 0 - Real.sin θ * q 1) +
      Real.sin θ * (Real.sin θ * q 0 + Real.cos θ * q 1)
    calc q 0 = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * q 0 := by rw [hcs, one_mul]
      _ = _ := by ring
  have hq1_rot : q 1 = (-Real.sin θ) * (rotZ3 θ q 0) + Real.cos θ * (rotZ3 θ q 1) := by
    have hcs := Real.cos_sq_add_sin_sq θ
    change q 1 = (-Real.sin θ) * (Real.cos θ * q 0 - Real.sin θ * q 1) +
      Real.cos θ * (Real.sin θ * q 0 + Real.cos θ * q 1)
    calc q 1 = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * q 1 := by rw [hcs, one_mul]
      _ = _ := by ring
  have hq2_rot : q 2 = rotZ3 θ q 2 := rfl
  have hK_push : fderiv ℝ (ΦZ θ) (Ψ₀ r q) (collarHorizonGen4 T Z Ω_rot (Ψ₀ r q)) =
      collarHorizonGen4 T Z Ω_rot (Ψ₀ r (rotZ3 θ q)) := by
    unfold collarHorizonGen4
    rw [map_sub, map_smul, hT_eq θ (Ψ₀ r q) hxU, hZ_eq θ (Ψ₀ r q) hxU, hΨ₀_eq θ r hr q hq]
  have hL_push : fderiv ℝ (ΦZ θ) (Ψ₀ r q) (L₀ (Ψ₀ r q)) = L₀ (Ψ₀ r (rotZ3 θ q)) := by
    rw [hL_eq θ r hr q hq, hΨ₀_eq θ r hr q hq]
  ext μ a
  rw [Matrix.mul_apply, Matrix.mul_apply]
  change ∑ ν : Fin 4, jacobianMat4 (ΦZ θ) (Ψ₀ r q) μ ν *
      collarRegVec4 T Z L₀ Ω_rot Ψ₀ a r q ν = _
  rw [hJ_apply (collarRegVec4 T Z L₀ Ω_rot Ψ₀ a r q) μ]
  rw [Fin.sum_univ_four]
  fin_cases a
  · dsimp [collarRegVec4, collarRegFrameMat4]
    rw [map_add, map_smul, htan_push 0, hL_push, he0, hproj_lin, map_add, map_smul, map_smul,
        hq0_rot]
    simp only [collarTanVec4, rotZMat4, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      ite_true, ite_false, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · dsimp [collarRegVec4, collarRegFrameMat4]
    rw [map_add, map_smul, htan_push 1, hL_push, he1, hproj_lin, map_add, map_smul, map_smul,
        hq1_rot]
    simp only [collarTanVec4, rotZMat4, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      ite_true, ite_false, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · dsimp [collarRegVec4, collarRegFrameMat4]
    rw [map_add, map_smul, htan_push 2, hL_push, he2, ← hq2_rot]
    simp only [collarTanVec4, rotZMat4, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      ite_true, ite_false, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · dsimp [collarRegVec4, collarRegFrameMat4]
    rw [hK_push]
    simp only [rotZMat4, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      ite_true, ite_false]
    ring

lemma contDiffOn_prod_matrix4_det {S : Set (ℝ × Vec3)}
    {M : (ℝ × Vec3) → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => M p μ ν) S) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (M p).det) S := by
  have hfn : (fun p => (M p).det) =
      fun p => ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (M p (σ 0) 0 * M p (σ 1) 1 * M p (σ 2) 2 * M p (σ 3) 3) := by
    ext p
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, Fin.prod_univ_four]
  rw [hfn]
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul
      ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))

lemma contDiffOn_prod_matrix4_inv {S : Set (ℝ × Vec3)}
    {M : (ℝ × Vec3) → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => M p μ ν) S)
    (hdet : ∀ p ∈ S, (M p).det ≠ 0) (σ ρ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (M p)⁻¹ σ ρ) S := by
  have hadj : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (M p).adjugate σ ρ) S := by
    have hfn : (fun p => (M p).adjugate σ ρ) =
        fun p => ((M p).updateRow ρ (Pi.single σ 1)).det := by
      ext p; rw [Matrix.adjugate_apply]
    rw [hfn]
    refine contDiffOn_prod_matrix4_det fun μ ν => ?_
    by_cases hμ : μ = ρ
    · subst hμ
      have hu : (fun p => (M p).updateRow μ (Pi.single σ 1) μ ν) =
          fun _ => (Pi.single σ (1 : ℝ) : Fin 4 → ℝ) ν := by
        ext p; simp
      rw [hu]; exact contDiffOn_const
    · have hu : (fun p => (M p).updateRow ρ (Pi.single σ 1) μ ν) = fun p => M p μ ν := by
        ext p; simp [hμ]
      rw [hu]; exact hM μ ν
  refine (hadj.div (contDiffOn_prod_matrix4_det hM) hdet).congr ?_
  intro p _
  change (M p)⁻¹ σ ρ = (M p).adjugate σ ρ / (M p).det
  rw [Matrix.inv_def]
  simp [Ring.inverse_eq_inv', div_eq_inv_mul]

lemma flow_jacobianMat4_mul_inv_on
    {ΦT : ℝ → Vec4 → Vec4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ z ∈ U, ΦT 0 z = z)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ z ∈ U, ΦT (s₁ + s₂) z = ΦT s₁ (ΦT s₂ z))
    {x₀ : Vec4} (hx₀ : x₀ ∈ U) (s : ℝ) :
    jacobianMat4 (ΦT s) x₀ * jacobianMat4 (ΦT (-s)) (ΦT s x₀) = 1 := by
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hOpen
  have hΦT_diff : ∀ (t : ℝ) {z : Vec4}, z ∈ U → DifferentiableAt ℝ (ΦT t) z := fun t {z} hz =>
    ((hΦT_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hz⟩)).differentiableAt (by simp)).comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z).differentiableAt
  have hxs : ΦT s x₀ ∈ U := hΦT_U s hx₀
  have hcomp := jacobianMat4_comp (hΦT_diff s (hΦT_U (-s) hxs)) (hΦT_diff (-s) hxs)
  have hpt : ΦT (-s) (ΦT s x₀) = x₀ := by
    rw [← hΦT_add (-s) s x₀ hx₀, neg_add_cancel, hΦT_zero x₀ hx₀]
  rw [hpt] at hcomp
  have hid_ev : (ΦT s ∘ ΦT (-s)) =ᶠ[nhds (ΦT s x₀)] id := by
    filter_upwards [hOpen.mem_nhds hxs] with z hz
    simp [Function.comp, ← hΦT_add s (-s) z hz, hΦT_zero z hz]
  have hJid : jacobianMat4 (ΦT s ∘ ΦT (-s)) (ΦT s x₀) = 1 := by
    ext m a
    change pderiv4 a (fun z => (ΦT s ∘ ΦT (-s)) z m) (ΦT s x₀) = (1 : Matrix (Fin 4) (Fin 4) ℝ) m a
    have hev_m : (fun z => (ΦT s ∘ ΦT (-s)) z m) =ᶠ[nhds (ΦT s x₀)] fun z => z m :=
      hid_ev.mono fun _ hz => congr_arg (fun v : Vec4 => v m) hz
    let pm : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 m)
    have hpm : ∀ v : Vec4, pm v = v m := fun v => by
      change @inner ℝ Vec4 _ (basisVec4 m) v = v m
      fin_cases m <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    have hfn : (fun z : Vec4 => z m) = pm := by ext z; exact (hpm z).symm
    unfold pderiv4
    rw [hev_m.fderiv_eq, hfn, pm.fderiv, hpm (basisVec4 a)]
    fin_cases m <;> fin_cases a <;> simp [basisVec4, EuclideanSpace.single]
  rw [← hcomp, hJid]

/-- Existence of an open `rotZ3`-invariant nonsingular collar shell `(-r_reg, r_reg) × O_reg` around
`{0} × unitSphere2` on which `collarRegFrameMat4` is `C^∞` and invertible with `C^∞` inverse and
uniform matrix bounds (`0 sorry`). -/
lemma exists_nonsingular_regFrame_shell
    {U : Set Vec4} (hOpenU : IsOpen U)
    {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    {Ω_rot a₀ r₀ C_collar : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hCc : 0 < C_collar)
    (hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) T U)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hdet0 : ∀ q ∈ unitSphere2, (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ 0 q).det ≠ 0) :
    ∃ (r_reg : ℝ) (O_reg : Set Vec3) (C_reg : ℝ),
      0 < r_reg ∧
      r_reg < min 1 (min r₀ (1 / (2 * C_collar))) ∧
      1 ≤ C_reg ∧
      IsOpen O_reg ∧
      O_reg ⊆ O_S2 ∧
      unitSphere2 ⊆ O_reg ∧
      (∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg) ∧
      (∀ q ∈ O_reg, (1 / 2 : ℝ) ≤ (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ∧
        (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≤ 2) ∧
      (∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg,
        (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0) ∧
      (∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
        (Ioo (-r_reg) r_reg ×ˢ O_reg)) ∧
      (∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
        (Ioo (-r_reg) r_reg ×ˢ O_reg)) ∧
      (∀ r ∈ Icc (-(r_reg / 2)) (r_reg / 2), ∀ q ∈ unitSphere2, ∀ a b : Fin 4,
        |collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q a b| ≤ C_reg ∧
        |(collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹ a b| ≤ C_reg) := by
  let S := Ioo (-r₀) r₀ ×ˢ O_S2
  have hOpenS : IsOpen S := isOpen_Ioo.prod hOpen_O
  have hM_sm := contDiffOn_collarRegFrameMat4 (Ω_rot := Ω_rot)
    hOpenU hOpen_O hT_sm hZ_sm hL₀_sm hΨ₀_sm hΨ₀_U
  have hdet_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2).det) S :=
    contDiffOn_prod_matrix4_det hM_sm
  set r_cap : ℝ := min 1 (min r₀ (1 / (2 * C_collar)))
  have hrcap_pos : 0 < r_cap := by
    dsimp [r_cap]
    exact lt_min zero_lt_one (lt_min hr₀ (by positivity))
  -- For each q : Vec3, obtain ε > 0 with Ioo (-ε) ε × ball q ε ⊆ S and det ≠ 0 when q ∈ unitSphere2
  have hpt_open : ∀ q : Vec3, ∃ ε : ℝ,
      0 < ε ∧ ε < r_cap ∧
      (q ∈ unitSphere2 →
        Metric.ball q ε ⊆ O_S2 ∧
        ∀ r ∈ Ioo (-ε) ε, ∀ z ∈ Metric.ball q ε,
          (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r z).det ≠ 0) := by
    intro q
    by_cases hq : q ∈ unitSphere2
    · have h0q : ((0 : ℝ), q) ∈ S := ⟨⟨by linarith, hr₀⟩, hS2_O hq⟩
      have hcontAt : ContinuousAt
          (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2).det) (0, q) :=
        (hdet_sm.contDiffAt (hOpenS.mem_nhds h0q)).continuousAt
      have hev_ne : ∀ᶠ p in nhds ((0 : ℝ), q),
          p ∈ S ∧ (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2).det ≠ 0 :=
        Filter.inter_mem (hOpenS.mem_nhds h0q) (hcontAt.eventually_ne (hdet0 q hq))
      rcases Metric.eventually_nhds_iff.mp hev_ne with ⟨δ₁, hδ₁_pos, hδ₁⟩
      rcases Metric.isOpen_iff.mp hOpen_O q (hS2_O hq) with ⟨δ₂, hδ₂_pos, hδ₂⟩
      let ε := min (r_cap / 2) (min (δ₁ / 2) (δ₂ / 2))
      have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      have hε_lt : ε < r_cap := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      refine ⟨ε, hε_pos, hε_lt, fun _ => ⟨Subset.trans (Metric.ball_subset_ball ?_) hδ₂, ?_⟩⟩
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
      · intro r hr z hz
        have hdist_r : dist r (0 : ℝ) < δ₁ := by
          rw [Real.dist_eq, sub_zero]
          have hr_abs : |r| < ε := abs_lt.mpr hr
          have hε_δ : ε ≤ δ₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
          linarith
        have hdist_z : dist z q < δ₁ := by
          have hz' : dist z q < ε := hz
          have hε_δ : ε ≤ δ₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
          linarith
        have hdist_p : dist (r, z) ((0 : ℝ), q) < δ₁ := by
          rw [Prod.dist_eq]
          exact max_lt hdist_r hdist_z
        exact (hδ₁ hdist_p).2
    · exact ⟨r_cap / 2, by linarith, by linarith, fun hq' => False.elim (hq hq')⟩
  choose ε_fn hε_pos hε_lt hε_prop using hpt_open
  have hε_ball : ∀ q ∈ unitSphere2, Metric.ball q (ε_fn q) ⊆ O_S2 :=
    fun q hq => (hε_prop q hq).1
  have hε_det : ∀ q ∈ unitSphere2, ∀ r ∈ Ioo (-ε_fn q) (ε_fn q), ∀ z ∈ Metric.ball q (ε_fn q),
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r z).det ≠ 0 :=
    fun q hq => (hε_prop q hq).2
  have hS2_comp : IsCompact unitSphere2 := by
    have heq : unitSphere2 = Metric.sphere (0 : Vec3) 1 := by ext z; simp [unitSphere2]
    rw [heq]; exact isCompact_sphere (0 : Vec3) 1
  have hS2_ne : unitSphere2.Nonempty :=
    ⟨sphereChart2 0 0, sphereChart2_mem_unitSphere2 (by norm_num) 0⟩
  rcases hS2_comp.elim_nhds_subcover (fun q => Metric.ball q (ε_fn q))
      (fun q _ => Metric.ball_mem_nhds q (hε_pos q)) with ⟨F, hF_sub, hF_cov⟩
  have hF_ne : F.Nonempty := by
    rcases hS2_ne with ⟨q₀, hq₀⟩
    have hm := hF_cov hq₀
    rw [mem_iUnion₂] at hm
    rcases hm with ⟨q₁, hq₁_F, _⟩
    exact ⟨q₁, hq₁_F⟩
  let r_reg : ℝ := F.inf' hF_ne ε_fn
  have hr_reg_pos : 0 < r_reg :=
    (Finset.lt_inf'_iff hF_ne).mpr fun q _ => hε_pos q
  have hr_reg_lt : r_reg < r_cap := by
    rcases hF_ne with ⟨q₁, hq₁⟩
    exact lt_of_le_of_lt (Finset.inf'_le ε_fn hq₁) (hε_lt q₁)
  have hr_reg_lt_r0 : r_reg < r₀ :=
    lt_of_lt_of_le hr_reg_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  -- Shell {z : Vec3 | 1/2 < |z|² < 2}
  let nsq3 : Vec3 → ℝ := fun z => (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2
  have hnsq_cont : Continuous nsq3 := by
    dsimp [nsq3]
    have hp : ∀ i : Fin 3, Continuous fun z : Vec3 => z i :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)
  let Shell : Set Vec3 := nsq3 ⁻¹' Ioo (1 / 2 : ℝ) 2
  have hShell_open : IsOpen Shell := isOpen_Ioo.preimage hnsq_cont
  let O₀ : Set Vec3 := (⋃ q ∈ F, Metric.ball q (ε_fn q)) ∩ Shell
  have hO₀_open : IsOpen O₀ :=
    (isOpen_biUnion fun q _ => Metric.isOpen_ball).inter hShell_open
  have hS2_O₀ : unitSphere2 ⊆ O₀ := by
    intro q hq
    refine ⟨hF_cov hq, ?_⟩
    change (1 / 2 : ℝ) < nsq3 q ∧ nsq3 q < 2
    have h1 : nsq3 q = 1 := unitSphere2_sq_sum hq
    rw [h1]; norm_num
  have hO₀_sub : O₀ ⊆ O_S2 := by
    intro z hz
    rcases mem_iUnion₂.mp hz.1 with ⟨q, hqF, hzb⟩
    exact hε_ball q (hF_sub q hqF) hzb
  have hO₀_det : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ z ∈ O₀,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r z).det ≠ 0 := by
    intro r hr z hz
    rcases mem_iUnion₂.mp hz.1 with ⟨q, hqF, hzb⟩
    have hr_le : r_reg ≤ ε_fn q := Finset.inf'_le ε_fn hqF
    exact hε_det q (hF_sub q hqF) r ⟨by linarith [hr.1], by linarith [hr.2]⟩ z hzb
  -- Symmetrize O₀ under rotZ3 to obtain an open rotZ3-invariant shell O_reg
  let O_reg : Set Vec3 := ⋃ θ : ℝ, (rotZ3 θ) ⁻¹' O₀
  have hrot_cont : ∀ θ : ℝ, Continuous (rotZ3 θ) := fun θ => (rotZ3CLM θ).continuous
  have hO_reg_open : IsOpen O_reg := isOpen_iUnion fun θ => hO₀_open.preimage (hrot_cont θ)
  have hO_reg_sub : O_reg ⊆ O_S2 := by
    intro z hz
    rcases mem_iUnion.mp hz with ⟨θ, hzθ⟩
    have h1 : rotZ3 θ z ∈ O_S2 := hO₀_sub hzθ
    have h2 : rotZ3 (-θ) (rotZ3 θ z) ∈ O_S2 := hrot_O (-θ) h1
    rwa [← rotZ3_add (-θ) θ z, neg_add_cancel, rotZ3_zero] at h2
  have hS2_O_reg : unitSphere2 ⊆ O_reg := by
    intro q hq
    refine mem_iUnion.mpr ⟨0, ?_⟩
    change rotZ3 0 q ∈ O₀
    rw [rotZ3_zero]; exact hS2_O₀ hq
  have hO_reg_rot : ∀ φ : ℝ, MapsTo (rotZ3 φ) O_reg O_reg := by
    intro φ z hz
    rcases mem_iUnion.mp hz with ⟨θ, hzθ⟩
    refine mem_iUnion.mpr ⟨θ - φ, ?_⟩
    change rotZ3 (θ - φ) (rotZ3 φ z) ∈ O₀
    rwa [← rotZ3_add (θ - φ) φ z, sub_add_cancel]
  have hO_reg_nsq : ∀ q ∈ O_reg,
      (1 / 2 : ℝ) ≤ (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ∧
      (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≤ 2 := by
    intro q hq
    rcases mem_iUnion.mp hq with ⟨θ, hqθ⟩
    have hsh : nsq3 (rotZ3 θ q) ∈ Ioo (1 / 2 : ℝ) 2 := hqθ.2
    have heq : nsq3 (rotZ3 θ q) = (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 := rotZ3_norm_sq θ q
    rw [heq] at hsh
    exact ⟨hsh.1.le, hsh.2.le⟩
  have hO_reg_det : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ z ∈ O_reg,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r z).det ≠ 0 := by
    intro r hr z hz
    rcases mem_iUnion.mp hz with ⟨θ, hzθ⟩
    have hr0 : r ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr.1, hr_reg_lt_r0], by linarith [hr.2, hr_reg_lt_r0]⟩
    have hq'_O : rotZ3 θ z ∈ O_S2 := hO₀_sub hzθ
    have heq := collarRegFrameMat4_rotZ3_equivariant (Ω_rot := Ω_rot) hOpenU hOpen_O ha₀ hr₀
      hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
      hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_O (-θ) hr0 hq'_O
    have hrot_cancel : rotZ3 (-θ) (rotZ3 θ z) = z := by
      rw [← rotZ3_add (-θ) θ z, neg_add_cancel, rotZ3_zero]
    rw [hrot_cancel] at heq
    have hdet_eq := congr_arg Matrix.det heq
    rw [Matrix.det_mul, Matrix.det_mul] at hdet_eq
    have hJ_inv := flow_jacobianMat4_mul_inv_on hOpenU hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add
      (hΨ₀_U r hr0 (rotZ3 θ z) hq'_O) (-θ)
    have hJ_det_ne : (jacobianMat4 (ΦZ (-θ)) (Ψ₀ r (rotZ3 θ z))).det ≠ 0 := by
      intro h0
      have hm := congr_arg Matrix.det hJ_inv
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hm
      exact zero_ne_one hm
    have hM'_ne : (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 θ z)).det ≠ 0 :=
      hO₀_det r hr (rotZ3 θ z) hzθ
    intro hMz0
    rw [hMz0, zero_mul] at hdet_eq
    exact mul_ne_zero hJ_det_ne hM'_ne hdet_eq
  have hSub_dom : Ioo (-r_reg) r_reg ×ˢ O_reg ⊆ S :=
    Set.prod_mono (fun r hr => ⟨by linarith [hr.1, hr_reg_lt_r0], by linarith [hr.2, hr_reg_lt_r0]⟩)
      hO_reg_sub
  have hM_sm_reg : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    fun μ a => (hM_sm μ a).mono hSub_dom
  have hMinv_sm_reg : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    contDiffOn_prod_matrix4_inv hM_sm_reg (fun p hp => hO_reg_det p.1 hp.1 p.2 hp.2)
  -- Uniform bound C_reg ≥ 1 on compact Icc (-r_reg/2) (r_reg/2) × unitSphere2
  let K_set := Icc (-(r_reg / 2)) (r_reg / 2) ×ˢ unitSphere2
  have hK_comp : IsCompact K_set := isCompact_Icc.prod hS2_comp
  have hK_ne : K_set.Nonempty := by
    rcases hS2_ne with ⟨q₀, hq₀⟩
    exact ⟨(0, q₀), ⟨by linarith, by linarith⟩, hq₀⟩
  have hK_sub : K_set ⊆ Ioo (-r_reg) r_reg ×ˢ O_reg :=
    Set.prod_mono (fun r hr => ⟨by linarith [hr.1, hr_reg_pos], by linarith [hr.2, hr_reg_pos]⟩)
      hS2_O_reg
  let normFn : ℝ × Vec3 → ℝ := fun p =>
    1 + ∑ a : Fin 4, ∑ b : Fin 4,
      (|collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 a b| +
       |(collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a b|)
  have hnorm_cont : ContinuousOn normFn K_set := by
    refine continuousOn_const.add (continuousOn_finsetSum univ fun a _ =>
      continuousOn_finsetSum univ fun b _ => ?_)
    exact (continuous_abs.comp_continuousOn ((hM_sm_reg a b).continuousOn.mono hK_sub)).add
      (continuous_abs.comp_continuousOn ((hMinv_sm_reg a b).continuousOn.mono hK_sub))
  have hC_ex : ∃ C_reg : ℝ, 1 ≤ C_reg ∧ ∀ p ∈ K_set, normFn p ≤ C_reg := by
    rcases hK_comp.exists_isMaxOn hK_ne hnorm_cont with ⟨p_max, hp_max, hmax⟩
    have hge1 : 1 ≤ normFn p_max := by
      dsimp [normFn]
      have hnn : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4,
          (|collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p_max.1 p_max.2 a b| +
           |(collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p_max.1 p_max.2)⁻¹ a b|) :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity
      linarith
    exact ⟨normFn p_max, hge1, fun p hp => hmax hp⟩
  rcases hC_ex with ⟨C_reg, hC_ge1, hC_max⟩
  refine ⟨r_reg, O_reg, C_reg, hr_reg_pos, hr_reg_lt, hC_ge1, hO_reg_open, hO_reg_sub,
    hS2_O_reg, hO_reg_rot, hO_reg_nsq, hO_reg_det, hM_sm_reg, hMinv_sm_reg, ?_⟩
  intro r hr q hq a b
  have hle := hC_max (r, q) ⟨hr, hq⟩
  have hterm_le :
      |collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q a b| +
      |(collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹ a b| ≤
      ∑ i : Fin 4, ∑ j : Fin 4,
        (|collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q i j| +
         |(collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹ i j|) := by
    have h1 := Finset.single_le_sum
      (f := fun j : Fin 4 => |collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q a j| +
        |(collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹ a j|)
      (fun j _ => by positivity) (mem_univ b)
    have h2 := Finset.single_le_sum
      (f := fun i : Fin 4 => ∑ j : Fin 4,
        (|collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q i j| +
         |(collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹ i j|))
      (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (mem_univ a)
    exact le_trans h1 h2
  dsimp [normFn] at hle
  have h1_nn := abs_nonneg (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q a b)
  have h2_nn := abs_nonneg ((collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹ a b)
  exact ⟨by linarith, by linarith⟩

/-- Boost-invariant collar `4`-frame matrix
`M_F(r, q) = M_reg(r, q) * S_boost(r, q)` on `(ℝ \ {0}) × O_reg`:
on `unitSphere2` (`|q|² = 1`), its columns are
`F_i(r, q) = V_tan_i(r, q) + (r * q_i) • L₀(Ψ₀ r q)` (`i = 0, 1, 2`) and
`F_3(r, q) = r⁻¹ • K(Ψ₀ r q)`. -/
def boostFrameMat4 (T Z L₀ : VecField4) (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (r : ℝ) (q : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q * boostScaleMat4 r q

/-- Explicit inverse boost-invariant collar coframe matrix
`M_F⁻¹(r, q) = S_boost(r⁻¹, q) * (M_reg(r, q))⁻¹` on `(ℝ \ {0}) × O_reg`. -/
def boostFrameInvMat4 (T Z L₀ : VecField4) (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (r : ℝ) (q : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  boostScaleMat4 r⁻¹ q * (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹

lemma boostFrameMat4_mul_inv
    {T Z L₀ : VecField4} {Ω_rot : ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {r : ℝ} {q : Vec3}
    (hr : r ≠ 0) (hq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0)
    (hdet : (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0) :
    boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q * boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q = 1 := by
  unfold boostFrameMat4 boostFrameInvMat4
  have hunit : IsUnit (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det := isUnit_iff_ne_zero.mpr hdet
  calc collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q * boostScaleMat4 r q *
          (boostScaleMat4 r⁻¹ q * (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹)
      = collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q *
          (boostScaleMat4 r q * boostScaleMat4 r⁻¹ q) *
          (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q * 1 *
          (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹ := by
          rw [boostScaleMat4_mul_inv hr hq]
    _ = 1 := by
          rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ hunit]

lemma boostFrameMat4_inv_mul
    {T Z L₀ : VecField4} {Ω_rot : ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {r : ℝ} {q : Vec3}
    (hr : r ≠ 0) (hq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0)
    (hdet : (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0) :
    boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q * boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q = 1 := by
  unfold boostFrameMat4 boostFrameInvMat4
  have hunit : IsUnit (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det := isUnit_iff_ne_zero.mpr hdet
  calc boostScaleMat4 r⁻¹ q * (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹ *
          (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q * boostScaleMat4 r q)
      = boostScaleMat4 r⁻¹ q *
          ((collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹ * collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q) *
          boostScaleMat4 r q := by
          simp only [Matrix.mul_assoc]
    _ = boostScaleMat4 r⁻¹ q * 1 * boostScaleMat4 r q := by
          rw [Matrix.nonsing_inv_mul _ hunit]
    _ = 1 := by
          rw [Matrix.mul_one, boostScaleMat4_inv_mul hr hq]

/-- Exact `SO(2)` equivariance of `boostFrameMat4`:
`jacobianMat4 (ΦZ θ) (Ψ₀ r q) * M_F(r, q) = M_F(r, rotZ3 θ q) * rotZMat4 θ` (`0 sorry`). -/
lemma boostFrameMat4_rotZ3_equivariant
    {U : Set Vec4} (hOpenU : IsOpen U)
    {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} (hOpen_O : IsOpen O_S2)
    {Ω_rot a₀ r₀ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (θ : ℝ) {r : ℝ} (hr : r ∈ Ioo (-r₀) r₀) {q : Vec3} (hq : q ∈ O_S2) :
    jacobianMat4 (ΦZ θ) (Ψ₀ r q) * boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q =
      boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 θ q) * rotZMat4 θ := by
  unfold boostFrameMat4
  rw [← Matrix.mul_assoc,
      collarRegFrameMat4_rotZ3_equivariant hOpenU hOpen_O ha₀ hr₀
        hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
        hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_O θ hr hq,
      Matrix.mul_assoc, ← boostScaleMat4_rotZ3_comm θ r q, ← Matrix.mul_assoc]

/-- Exact `SO(2)` equivariance of `boostFrameInvMat4`:
`M_F⁻¹(r, rotZ3 θ q) * jacobianMat4 (ΦZ θ) (Ψ₀ r q) = rotZMat4 θ * M_F⁻¹(r, q)` (`0 sorry`). -/
lemma boostFrameInvMat4_rotZ3_equivariant
    {U : Set Vec4} (hOpenU : IsOpen U)
    {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} (hOpen_O : IsOpen O_S2)
    {Ω_rot a₀ r₀ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (θ : ℝ) {r : ℝ} (hr : r ∈ Ioo (-r₀) r₀) (hr_ne : r ≠ 0) {q : Vec3} (hq : q ∈ O_S2)
    (hq_nsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0)
    (hdet : (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0)
    (hdet_rot : (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 θ q)).det ≠ 0) :
    boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 θ q) * jacobianMat4 (ΦZ θ) (Ψ₀ r q) =
      rotZMat4 θ * boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q := by
  have heq := boostFrameMat4_rotZ3_equivariant (Ω_rot := Ω_rot) hOpenU hOpen_O ha₀ hr₀
    hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
    hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_O θ hr hq
  have hnsq_rot : (rotZ3 θ q 0) ^ 2 + (rotZ3 θ q 1) ^ 2 + (rotZ3 θ q 2) ^ 2 ≠ 0 := by
    rw [rotZ3_norm_sq]; exact hq_nsq
  calc boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 θ q) * jacobianMat4 (ΦZ θ) (Ψ₀ r q)
      = boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 θ q) * jacobianMat4 (ΦZ θ) (Ψ₀ r q) *
          (boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q * boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q) := by
          rw [boostFrameMat4_mul_inv hr_ne hq_nsq hdet, Matrix.mul_one]
    _ = boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 θ q) *
          (jacobianMat4 (ΦZ θ) (Ψ₀ r q) * boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q) *
          boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q := by
          simp only [Matrix.mul_assoc]
    _ = (boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 θ q) *
          boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 θ q)) *
          rotZMat4 θ * boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q := by
          rw [heq]; simp only [Matrix.mul_assoc]
    _ = rotZMat4 θ * boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q := by
          rw [boostFrameMat4_inv_mul hr_ne hnsq_rot hdet_rot, Matrix.one_mul]

lemma contDiffOn_boostScaleMat4 {S : Set (ℝ × Vec3)}
    (hr_ne : ∀ p ∈ S, p.1 ≠ 0)
    (hq_ne : ∀ p ∈ S, (p.2 0) ^ 2 + (p.2 1) ^ 2 + (p.2 2) ^ 2 ≠ 0)
    (a b : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => boostScaleMat4 p.1 p.2 a b) S ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => boostScaleMat4 p.1⁻¹ p.2 a b) S := by
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.1) S := contDiffOn_fst
  have hr_inv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.1⁻¹) S := hr.inv hr_ne
  have hqi : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 i) S := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffOn
  have hnsq : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (p.2 0) ^ 2 + (p.2 1) ^ 2 + (p.2 2) ^ 2) S :=
    (((hqi 0).pow 2).add ((hqi 1).pow 2)).add ((hqi 2).pow 2)
  have hpad : ∀ k : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => padVec3_4 p.2 k) S := by
    intro k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      padVec3_4_zero, padVec3_4_one, padVec3_4_two, padVec3_4_three]
    · exact hqi 0
    · exact hqi 1
    · exact hqi 2
    · exact contDiffOn_const
  by_cases h33 : a = 3 ∧ b = 3
  · refine ⟨?_, ?_⟩
    · have hfn : (fun p : ℝ × Vec3 => boostScaleMat4 p.1 p.2 a b) = fun p => p.1⁻¹ := by
        ext p; simp [boostScaleMat4, h33]
      rw [hfn]; exact hr_inv
    · have hfn : (fun p : ℝ × Vec3 => boostScaleMat4 p.1⁻¹ p.2 a b) = fun p => p.1 := by
        ext p; simp [boostScaleMat4, h33]
      rw [hfn]; exact hr
  · refine ⟨?_, ?_⟩
    · have hfn : (fun p : ℝ × Vec3 => boostScaleMat4 p.1 p.2 a b) =
          fun p => (if a ≠ 3 ∧ a = b then (1 : ℝ) else 0) +
            ((p.1 - 1) / ((p.2 0) ^ 2 + (p.2 1) ^ 2 + (p.2 2) ^ 2)) *
              padVec3_4 p.2 a * padVec3_4 p.2 b := by
        ext p; simp [boostScaleMat4, h33]
      rw [hfn]
      exact contDiffOn_const.add
        ((((hr.sub contDiffOn_const).div hnsq hq_ne).mul (hpad a)).mul (hpad b))
    · have hfn : (fun p : ℝ × Vec3 => boostScaleMat4 p.1⁻¹ p.2 a b) =
          fun p => (if a ≠ 3 ∧ a = b then (1 : ℝ) else 0) +
            ((p.1⁻¹ - 1) / ((p.2 0) ^ 2 + (p.2 1) ^ 2 + (p.2 2) ^ 2)) *
              padVec3_4 p.2 a * padVec3_4 p.2 b := by
        ext p; simp [boostScaleMat4, h33]
      rw [hfn]
      exact contDiffOn_const.add
        ((((hr_inv.sub contDiffOn_const).div hnsq hq_ne).mul (hpad a)).mul (hpad b))

/-- Entrywise `O(1 / |r|)` bound on both `boostFrameMat4` and `boostFrameInvMat4`:
`|M_F(r, q)_{μ, a}| ≤ 40 * C_reg / |r|` and `|M_F⁻¹(r, q)_{a, μ}| ≤ 40 * C_reg / |r|` (`0 sorry`). -/
lemma boostFrameMat4_entry_bound
    {T Z L₀ : VecField4} {Ω_rot C_reg r : ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {q : Vec3}
    (hC_nn : 0 ≤ C_reg) (hr_pos : 0 < |r|) (hr_le1 : |r| ≤ 1)
    (hq_lo : (1 / 2 : ℝ) ≤ (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)
    (hq_hi : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≤ 2)
    (hM_bd : ∀ a b : Fin 4,
      |collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q a b| ≤ C_reg ∧
      |(collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹ a b| ≤ C_reg)
    (a b : Fin 4) :
    |boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q a b| ≤ 40 * C_reg / |r| ∧
    |boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q a b| ≤ 40 * C_reg / |r| := by
  refine ⟨?_, ?_⟩
  · unfold boostFrameMat4
    rw [Matrix.mul_apply]
    calc |∑ k : Fin 4, collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q a k * boostScaleMat4 r q k b|
        ≤ ∑ k : Fin 4, |collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q a k * boostScaleMat4 r q k b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin 4, (C_reg * (10 / |r|)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hM_bd a k).1
            (boostScaleMat4_entry_bound hr_pos hr_le1 hq_lo hq_hi k b).1
            (abs_nonneg _) hC_nn
      _ = 40 * C_reg / |r| := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  · unfold boostFrameInvMat4
    rw [Matrix.mul_apply]
    calc |∑ k : Fin 4, boostScaleMat4 r⁻¹ q a k * (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹ k b|
        ≤ ∑ k : Fin 4, |boostScaleMat4 r⁻¹ q a k * (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹ k b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin 4, ((10 / |r|) * C_reg) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul (boostScaleMat4_entry_bound hr_pos hr_le1 hq_lo hq_hi a k).2
            (hM_bd k b).2 (abs_nonneg _) (by positivity)
      _ = 40 * C_reg / |r| := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

end TruthMines.RotatingDegenerateHawkingRigidity
