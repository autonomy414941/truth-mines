module

public import TruthMines.Results.RotatingDegenerateHawkingRigidity.BoostedCollarProfiles

/-!
# Step 4E — Estimates in the boosted phase frame

The radial derivative estimates and circle averages control the covariant
derivative of the modified Weyl field. The transport and wave estimates
also use the component and average bounds separately.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.RotatingDegenerateHawkingRigidity

/-! ### Part 4C-1: Boosted-Dilation Radial Derivative Operator Bounds for `(1, 1)`, `(1, 2)`, and `(1, 3)` Phase-Frame Tensors -/

lemma tensorFrame11_mul_eq
    (P Q R S : Matrix (Fin 4) (Fin 4) ℝ)
    (M : Fin 4 → Fin 4 → ℝ) (A B : Fin 4) :
    tensorFrame11 (P * Q) (R * S) M A B =
      tensorFrame11 Q R (fun a b => tensorFrame11 P S M a b) A B := by
  unfold tensorFrame11
  simp only [Matrix.mul_apply]
  have h1 :
      (∑ σ, ∑ ν, (∑ a, R A a * S a σ) * M σ ν * (∑ b, P ν b * Q b B)) =
      ∑ σ, ∑ ν, ∑ a, ∑ b, R A a * (S a σ * M σ ν * P ν b) * Q b B := by
    refine contractCongr2 fun σ ν => ?_
    rw [show (∑ a, R A a * S a σ) * M σ ν * (∑ b, P ν b * Q b B) =
        (∑ a, R A a * S a σ) * (M σ ν * (∑ b, P ν b * Q b B)) by ring, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (R A a * S a σ) * (M σ ν * (∑ b, P ν b * Q b B)) =
        (∑ b, P ν b * Q b B) * (R A a * S a σ * M σ ν) by ring, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [h1]
  have hswap2 : ∀ (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ σ, ∑ ν, ∑ a, ∑ b, f σ ν a b) = ∑ a, ∑ b, ∑ σ, ∑ ν, f σ ν a b := by
    intro f
    trans (∑ σ, ∑ a, ∑ b, ∑ ν, f σ ν a b)
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hswap2]
  refine contractCongr2 fun a b => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]

lemma tensorFrame12_mul_eq
    (P Q R S : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C : Fin 4) :
    tensorFrame12 (P * Q) (R * S) T A B C =
      tensorFrame12 Q R (fun a b c => tensorFrame12 P S T a b c) A B C := by
  unfold tensorFrame12
  simp only [Matrix.mul_apply]
  have h1 :
      (∑ σ, ∑ ρ, ∑ ν,
        (∑ a, R A a * S a σ) * T σ ρ ν * (∑ b, P ρ b * Q b B) * (∑ c, P ν c * Q c C)) =
      ∑ σ, ∑ ρ, ∑ ν, ∑ a, ∑ b, ∑ c,
        R A a * (S a σ * T σ ρ ν * P ρ b * P ν c) * Q b B * Q c C := by
    refine contractCongr3 fun σ ρ ν => ?_
    rw [show (∑ a, R A a * S a σ) * T σ ρ ν * (∑ b, P ρ b * Q b B) * (∑ c, P ν c * Q c C) =
        (∑ a, R A a * S a σ) * (T σ ρ ν * (∑ b, P ρ b * Q b B) * (∑ c, P ν c * Q c C)) by ring,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (R A a * S a σ) * (T σ ρ ν * (∑ b, P ρ b * Q b B) * (∑ c, P ν c * Q c C)) =
        (∑ b, P ρ b * Q b B) * (R A a * S a σ * T σ ρ ν * (∑ c, P ν c * Q c C)) by ring,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show (P ρ b * Q b B) * (R A a * S a σ * T σ ρ ν * (∑ c, P ν c * Q c C)) =
        (∑ c, P ν c * Q c C) * (R A a * S a σ * T σ ρ ν * P ρ b * Q b B) by ring,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [h1]
  have hswap3 : ∀ (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ σ, ∑ ρ, ∑ ν, ∑ a, ∑ b, ∑ c, f σ ρ ν a b c) =
      ∑ a, ∑ b, ∑ c, ∑ σ, ∑ ρ, ∑ ν, f σ ρ ν a b c := by
    intro f
    trans (∑ σ, ∑ ρ, ∑ a, ∑ b, ∑ c, ∑ ν, f σ ρ ν a b c)
    · refine contractCongr2 fun σ ρ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    trans (∑ σ, ∑ a, ∑ b, ∑ c, ∑ ρ, ∑ ν, f σ ρ ν a b c)
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [hswap3]
  refine contractCongr3 fun a b c => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]

lemma tensorFrame11_one_eq (M : Fin 4 → Fin 4 → ℝ) (A B : Fin 4) :
    tensorFrame11 (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 M A B = M A B := by
  simp [tensorFrame11, Matrix.one_apply]

lemma tensorFrame12_one_eq (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C : Fin 4) :
    tensorFrame12 (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 T A B C = T A B C := by
  simp [tensorFrame12, Matrix.one_apply]

lemma tensorFrame13_one_eq (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C D : Fin 4) :
    tensorFrame13 (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 R A B C D = R A B C D := by
  simp [tensorFrame13, Matrix.one_apply]

lemma abs_tensorFrame11_le_sum
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ a b, |E a b| ≤ K) (hEi : ∀ a b, |Ei a b| ≤ K)
    (M : Fin 4 → Fin 4 → ℝ) (A B : Fin 4) :
    |tensorFrame11 E Ei M A B| ≤ K ^ 2 * ∑ σ : Fin 4, ∑ ν : Fin 4, |M σ ν| := by
  unfold tensorFrame11
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  rw [abs_mul, abs_mul]
  calc |Ei A σ| * |M σ ν| * |E ν B|
      = (|Ei A σ| * |E ν B|) * |M σ ν| := by ring
    _ ≤ (K * K) * |M σ ν| :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hEi A σ) (hE ν B) (abs_nonneg _) hK)
          (abs_nonneg _)
    _ = K ^ 2 * |M σ ν| := by ring

lemma abs_tensorFrame12_le_sum
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ a b, |E a b| ≤ K) (hEi : ∀ a b, |Ei a b| ≤ K)
    (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C : Fin 4) :
    |tensorFrame12 E Ei T A B C| ≤
      K ^ 3 * ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4, |T σ ρ ν| := by
  unfold tensorFrame12
  simp only [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  rw [abs_mul, abs_mul, abs_mul]
  have p1 := mul_le_mul (hEi A σ) (hE ρ B) (abs_nonneg _) hK
  have p2 := mul_le_mul p1 (hE ν C) (abs_nonneg _) (by positivity)
  calc |Ei A σ| * |T σ ρ ν| * |E ρ B| * |E ν C|
      = (|Ei A σ| * |E ρ B| * |E ν C|) * |T σ ρ ν| := by ring
    _ ≤ (K * K * K) * |T σ ρ ν| := mul_le_mul_of_nonneg_right p2 (abs_nonneg _)
    _ = K ^ 3 * |T σ ρ ν| := by ring

lemma abs_tensorFrame13_le_sum
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ a b, |E a b| ≤ K) (hEi : ∀ a b, |Ei a b| ≤ K)
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C D : Fin 4) :
    |tensorFrame13 E Ei R A B C D| ≤
      K ^ 4 * ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, |R σ ρ μ ν| := by
  unfold tensorFrame13
  simp only [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  have p1 := mul_le_mul (hEi A σ) (hE ρ B) (abs_nonneg _) hK
  have p2 := mul_le_mul p1 (hE μ C) (abs_nonneg _) (by positivity)
  have p3 := mul_le_mul p2 (hE ν D) (abs_nonneg _) (by positivity)
  calc |Ei A σ| * |R σ ρ μ ν| * |E ρ B| * |E μ C| * |E ν D|
      = (|Ei A σ| * |E ρ B| * |E μ C| * |E ν D|) * |R σ ρ μ ν| := by ring
    _ ≤ (K * K * K * K) * |R σ ρ μ ν| := mul_le_mul_of_nonneg_right p3 (abs_nonneg _)
    _ = K ^ 4 * |R σ ρ μ ν| := by ring

lemma fderiv_et_eq_pderiv4_one_of_exp_curve
    {b_ext : ℝ} {G : DomVec3Phase → ℝ} {H : Vec4 → ℝ}
    (hG : ContDiffOn ℝ 1 G (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    (hH : ContDiffOn ℝ 1 H dilationBox4)
    {t : ℝ} (ht : t < b_ext) {q : Vec3} (hq : q ∈ openSphereShell3) (ψ : ℝ)
    {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 < 7 / 8)
    (heq : ∀ s ∈ Ioo (-1 / 4 : ℝ) (1 / 4), t + s < b_ext →
      G (t + s, q, ψ) = H (mkVec4 0 (Real.exp s) ξ₁ ξ₂)) :
    fderiv ℝ G (t, q, ψ) ((1 : ℝ), (0 : Vec3), (0 : ℝ)) =
      pderiv4 1 H (mkVec4 0 1 ξ₁ ξ₂) := by
  let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  have hOpenDom : IsOpen Dom := isOpen_Iio.prod (isOpen_openSphereShell3.prod isOpen_univ)
  have hp0 : (t, q, ψ) ∈ Dom := ⟨ht, hq, trivial⟩
  have hGd : DifferentiableAt ℝ G (t, q, ψ) :=
    (hG.contDiffAt (hOpenDom.mem_nhds hp0)).differentiableAt one_ne_zero
  have hzb : mkVec4 0 1 ξ₁ ξ₂ ∈ dilationBox4 :=
    ⟨by simp [mkVec4], by norm_num [mkVec4], by simpa [mkVec4] using hξ⟩
  have hHd : DifferentiableAt ℝ H (mkVec4 0 1 ξ₁ ξ₂) :=
    (hH.contDiffAt (isOpen_dilationBox4.mem_nhds hzb)).differentiableAt one_ne_zero
  have hγ1 : HasDerivAt (fun s : ℝ => (t + s, q, ψ)) ((1 : ℝ), (0 : Vec3), (0 : ℝ)) 0 := by
    have hts : HasDerivAt (fun s : ℝ => t + s) 1 0 := by
      have h0 := (hasDerivAt_const (0 : ℝ) t).fun_add (hasDerivAt_id' (0 : ℝ))
      rwa [zero_add] at h0
    exact hasDerivAt_geom_pair hts
      (hasDerivAt_geom_pair (hasDerivAt_const (0 : ℝ) q) (hasDerivAt_const (0 : ℝ) ψ))
  have hd1 : HasDerivAt (fun s : ℝ => G (t + s, q, ψ))
      (fderiv ℝ G (t, q, ψ) ((1 : ℝ), (0 : Vec3), (0 : ℝ))) 0 := by
    have ht0 : (t + (0 : ℝ), q, ψ) = (t, q, ψ) := by simp
    have hGd' : HasFDerivAt G (fderiv ℝ G (t, q, ψ)) (t + (0 : ℝ), q, ψ) := by
      rw [ht0]; exact hGd.hasFDerivAt
    exact hGd'.comp_hasDerivAt 0 hγ1
  have hγ2 : HasDerivAt (fun s : ℝ => mkVec4 0 (Real.exp s) ξ₁ ξ₂) (basisVec4 1) 0 := by
    have hrew : (fun s : ℝ => mkVec4 0 (Real.exp s) ξ₁ ξ₂) =
        fun s : ℝ => (Real.exp s) • basisVec4 1 + (ξ₁ • basisVec4 2 + ξ₂ • basisVec4 3) := by
      ext s i; fin_cases i <;> simp [mkVec4, basisVec4, EuclideanSpace.single]
    rw [hrew]
    have hexp0 : HasDerivAt (fun s : ℝ => (Real.exp s) • basisVec4 1) (basisVec4 1) 0 := by
      have h0 := (Real.hasDerivAt_exp 0).smul_const (basisVec4 1)
      rwa [Real.exp_zero, one_smul] at h0
    have hsum := hexp0.fun_add
      (hasDerivAt_const (0 : ℝ) (ξ₁ • basisVec4 2 + ξ₂ • basisVec4 3))
    rwa [add_zero] at hsum
  have hd2 : HasDerivAt (fun s : ℝ => H (mkVec4 0 (Real.exp s) ξ₁ ξ₂))
      (pderiv4 1 H (mkVec4 0 1 ξ₁ ξ₂)) 0 := by
    have h0 : mkVec4 0 (Real.exp 0) ξ₁ ξ₂ = mkVec4 0 1 ξ₁ ξ₂ := by simp [Real.exp_zero]
    have hHd' : HasFDerivAt H (fderiv ℝ H (mkVec4 0 1 ξ₁ ξ₂)) (mkVec4 0 (Real.exp 0) ξ₁ ξ₂) := by
      rw [h0]; exact hHd.hasFDerivAt
    exact hHd'.comp_hasDerivAt 0 hγ2
  have hev : (fun s : ℝ => G (t + s, q, ψ)) =ᶠ[nhds 0]
      fun s : ℝ => H (mkVec4 0 (Real.exp s) ξ₁ ξ₂) := by
    have hI1 : Ioo (-1 / 4 : ℝ) (1 / 4) ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    have hI2 : Iio (b_ext - t) ∈ nhds (0 : ℝ) :=
      Iio_mem_nhds (by linarith)
    filter_upwards [hI1, hI2] with s hs1 hs2
    exact heq s hs1 (by linarith [mem_Iio.mp hs2])
  exact hd1.unique (hd2.congr_of_eventuallyEq hev)

/-- Exact boosted-dilation Jacobian and frame identity on the `w₀ = 0` hyperplane of
`dilationBox4` (needing no `ΦT`-invariance of the target tensor). -/
lemma boostDilation_z0_zero_frame_eq
    {U : Set Vec4} (hOpenU : IsOpen U)
    {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 O_reg : Set Vec3}
    (hOpen_S2 : IsOpen O_S2) (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_S2 : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {Ω_rot a₀ r₀ r_reg : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hr_lt : r_reg ≤ r₀)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hL₀_T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ z ∈ U, ΦT 0 z = z)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ z ∈ U, ΦT (s₁ + s₂) z = ΦT s₁ (ΦT s₂ z))
    (hΦT_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s z σ) (T z σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ z ∈ U, ΦZ 0 z = z)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ z ∈ U, ΦZ (θ₁ + θ₂) z = ΦZ θ₁ (ΦZ θ₂ z))
    (hΦZ_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ z σ) (Z z σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ z ∈ U, ΦT s (ΦZ θ z) = ΦZ θ (ΦT s z))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hdet_M : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0)
    (k : Fin 3) (σ_s : Bool) (ψ : ℝ) {r_star : ℝ}
    (hr_ne : r_star ≠ 0) (hr_le : |r_star| ≤ r_reg / 3)
    {w : Vec4} (hw : w ∈ dilationBox4) (hw0 : w 0 = 0) :
    let Ξ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star
    let D := sphereGraphAdapterMat4 a₀ k σ_s w
    let r := r_star * w 1
    let q := sphereGraphChart k σ_s (w 2) (w 3)
    Ξ w = Ψ₀ r (rotZ3 ψ q) ∧
    jacobianMat4 Ξ w = collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ * D ∧
    (jacobianMat4 Ξ w)⁻¹ = D⁻¹ * collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ := by
  intro Ξ D r q
  have hS2_S2 : unitSphere2 ⊆ O_S2 := Subset.trans hS2_O hO_sub
  have hr_le_r0 : |r_star| ≤ r₀ / 2 := le_trans hr_le (by linarith)
  have hJac := (jacobianMat4_and_pullbackVec4_collarBoostDilation4_eq (Ω_rot := Ω_rot)
    hOpenU hOpen_S2 hS2_S2 ha₀ hr₀ hL₀_sm hL₀_T hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen
    hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ hΓ_nhek
    hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_S2 k σ_s ψ hr_ne hr_le_r0).1 w hw
  have hq_S2 : q ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hw.2.2])
  have hw1_pos : 0 < w 1 := by linarith [hw.2.1.1]
  have hr_ne' : r ≠ 0 := mul_ne_zero hr_ne hw1_pos.ne'
  have hr_reg_pos : 0 < r_reg := by
    have h1 : 0 < |r_star| := abs_pos.mpr hr_ne
    linarith
  have hr_reg_mem : r ∈ Ioo (-r_reg) r_reg := by
    have hw1_abs : |w 1| < 3 / 2 := abs_lt.mpr ⟨by linarith [hw.2.1.1], hw.2.1.2⟩
    have hp : |r_star * w 1| < r_reg := by
      rw [abs_mul]
      calc |r_star| * |w 1| ≤ (r_reg / 3) * (3 / 2) :=
            mul_le_mul hr_le hw1_abs.le (abs_nonneg _) (by linarith)
        _ < r_reg := by linarith
    exact abs_lt.mp hp
  have hr_r0_mem : r ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr_reg_mem.1], by linarith [hr_reg_mem.2]⟩
  have hp1_U : ΦZ ψ (Ψ₀ r q) ∈ U := hΦZ_U ψ (hΨ₀_U r hr_r0_mem q (hS2_S2 hq_S2))
  have hs0 : r_star⁻¹ * w 0 = 0 := by rw [hw0, mul_zero]
  have hθ0 : ψ - Ω_rot * r_star⁻¹ * w 0 = ψ := by rw [hw0]; ring
  have hΞ_eq : Ξ w = Ψ₀ r (rotZ3 ψ q) := by
    dsimp only [Ξ, collarBoostDilation4]
    rw [hs0, hθ0, hΦT_zero _ hp1_U, hΨ₀_eq ψ r hr_r0_mem q (hS2_S2 hq_S2)]
  have hJT0 : jacobianMat4 (ΦT 0) (ΦZ ψ (Ψ₀ r q)) = 1 :=
    (hasDerivAt_flow_jacobian_and_inv_zero hOpenU hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hp1_U).1
  have hE_eq : jacobianMat4 (ΦZ ψ) (Ψ₀ r q) * boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q =
      collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ := by
    rw [boostFrameMat4_rotZ3_equivariant (Ω_rot := Ω_rot) hOpenU hOpen_S2 ha₀ hr₀
      hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
      hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_S2 ψ hr_r0_mem (hS2_S2 hq_S2)]
    rfl
  have hJ_eq : jacobianMat4 Ξ w = collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ * D := by
    have hj : jacobianMat4 Ξ w =
        jacobianMat4 (ΦT (r_star⁻¹ * w 0)) (ΦZ (ψ - Ω_rot * r_star⁻¹ * w 0) (Ψ₀ r q)) *
          (jacobianMat4 (ΦZ (ψ - Ω_rot * r_star⁻¹ * w 0)) (Ψ₀ r q) *
            boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q) * D := by
      simpa only [Matrix.mul_assoc] using hJac
    rw [hj, hs0, hθ0, hJT0, Matrix.one_mul, hE_eq]
  have hq_nsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0 := by
    rw [unitSphere2_sq_sum hq_S2]; exact one_ne_zero
  have hmulE := collarPhaseFrameMat4_mul_inv (T := T) (Z := Z) (L₀ := L₀) (Ω_rot := Ω_rot)
    (Ψ₀ := Ψ₀) ψ hr_ne' hq_nsq (hdet_M r hr_reg_mem _ (hrot_O ψ (hS2_O hq_S2)))
  have hD_det : D.det ≠ 0 := sphereGraphAdapterMat4_det_ne_zero ha₀ k σ_s hw
  have hJ_inv : (jacobianMat4 Ξ w)⁻¹ = D⁻¹ * collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ := by
    rw [hJ_eq]
    refine Matrix.inv_eq_right_inv ?_
    have hD_mul : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD_det)
    calc collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ * D *
          (D⁻¹ * collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ)
        = collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ * (D * D⁻¹) *
            collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_mul, Matrix.mul_one, hmulE.1]
  exact ⟨hΞ_eq, hJ_eq, hJ_inv⟩

lemma jacobian_col1_eq_gamma_r_L0
    {Ξ : Vec4 → Vec4} {L₀ : VecField4} {z : Vec4} {r_star Γ₀ : ℝ}
    (hΓ₀ : Γ₀ ≠ 0) (hJ_det : (jacobianMat4 Ξ z).det ≠ 0)
    (hLpb : pullbackVec4 Ξ (fun y => r_star • L₀ y) z = mkVec4 0 (Γ₀⁻¹) 0 0) :
    ∀ α : Fin 4, jacobianMat4 Ξ z α 1 = Γ₀ * (r_star * L₀ (Ξ z) α) := by
  intro α
  have hpe : ∀ e : Fin 4,
      (∑ σ : Fin 4, (jacobianMat4 Ξ z)⁻¹ e σ * (r_star * L₀ (Ξ z) σ)) =
        mkVec4 0 (Γ₀⁻¹) 0 0 e := by
    intro e
    have hc := congr_arg (fun v : Vec4 => v e) hLpb
    simpa [pullbackVec4, PiLp.smul_apply, smul_eq_mul] using hc
  have hJ_mul : jacobianMat4 Ξ z * (jacobianMat4 Ξ z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ_det)
  have hsum : (∑ e : Fin 4, jacobianMat4 Ξ z α e *
      (∑ σ : Fin 4, (jacobianMat4 Ξ z)⁻¹ e σ * (r_star * L₀ (Ξ z) σ))) =
      r_star * L₀ (Ξ z) α := by
    trans (∑ σ : Fin 4, (∑ e : Fin 4, jacobianMat4 Ξ z α e * (jacobianMat4 Ξ z)⁻¹ e σ) *
      (r_star * L₀ (Ξ z) σ))
    · simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    · have hrow : ∀ σ : Fin 4,
          (∑ e : Fin 4, jacobianMat4 Ξ z α e * (jacobianMat4 Ξ z)⁻¹ e σ) =
            (1 : Matrix (Fin 4) (Fin 4) ℝ) α σ :=
        fun σ => by rw [← Matrix.mul_apply, hJ_mul]
      simp_rw [hrow, Matrix.one_apply]; simp
  have hrhs : (∑ e : Fin 4, jacobianMat4 Ξ z α e * mkVec4 0 (Γ₀⁻¹) 0 0 e) =
      jacobianMat4 Ξ z α 1 * Γ₀⁻¹ := by
    simp [Fin.sum_univ_four, mkVec4]
  simp_rw [hpe] at hsum
  rw [hrhs] at hsum
  calc jacobianMat4 Ξ z α 1 = Γ₀ * (jacobianMat4 Ξ z α 1 * Γ₀⁻¹) := by field_simp [hΓ₀]
    _ = Γ₀ * (r_star * L₀ (Ξ z) α) := by rw [hsum]

noncomputable def pullbackTensor11
    (Ξ : Vec4 → Vec4) (M : Vec4 → Fin 4 → Fin 4 → ℝ) (w : Vec4) (e b : Fin 4) : ℝ :=
  tensorFrame11 (jacobianMat4 Ξ w) (jacobianMat4 Ξ w)⁻¹ (M (Ξ w)) e b

noncomputable def pullbackTensor12
    (Ξ : Vec4 → Vec4) (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (w : Vec4) (e a b : Fin 4) : ℝ :=
  tensorFrame12 (jacobianMat4 Ξ w) (jacobianMat4 Ξ w)⁻¹ (S (Ξ w)) e a b

noncomputable def pullbackTensor13
    (Ξ : Vec4 → Vec4) (R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (w : Vec4) (e a b d : Fin 4) : ℝ :=
  tensorFrame13 (jacobianMat4 Ξ w) (jacobianMat4 Ξ w)⁻¹ (R (Ξ w)) e a b d

noncomputable def adapterPullback11
    (a₀ : ℝ) (k : Fin 3) (σ_s : Bool) (Ξ : Vec4 → Vec4)
    (M : Vec4 → Fin 4 → Fin 4 → ℝ) (A B : Fin 4) (w : Vec4) : ℝ :=
  tensorFrame11 (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ (sphereGraphAdapterMat4 a₀ k σ_s w)
    (pullbackTensor11 Ξ M w) A B

noncomputable def adapterPullback12
    (a₀ : ℝ) (k : Fin 3) (σ_s : Bool) (Ξ : Vec4 → Vec4)
    (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C : Fin 4) (w : Vec4) : ℝ :=
  tensorFrame12 (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ (sphereGraphAdapterMat4 a₀ k σ_s w)
    (pullbackTensor12 Ξ S w) A B C

noncomputable def adapterPullback13
    (a₀ : ℝ) (k : Fin 3) (σ_s : Bool) (Ξ : Vec4 → Vec4)
    (R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C F : Fin 4) (w : Vec4) : ℝ :=
  tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ (sphereGraphAdapterMat4 a₀ k σ_s w)
    (pullbackTensor13 Ξ R w) A B C F

lemma contDiffOn_pullbackTensor11
    {U : Set Vec4} {Ξ : Vec4 → Vec4}
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4) (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    (hM : ∀ σ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z σ ν) U) :
    ∀ e b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pullbackTensor11 Ξ M w e b) dilationBox4 := by
  have hJ_sm := contDiffOn_jacobianMat4 isOpen_dilationBox4 hΞ_sm
  have hJi_sm : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (jacobianMat4 Ξ w)⁻¹ i j) dilationBox4 :=
    fun i j => contDiffOn_matrix4_inv hJ_sm hJ_det i j
  intro e b; unfold pullbackTensor11 tensorFrame11
  refine contDiffOn_sum_fin4 fun σ => contDiffOn_sum_fin4 fun ν => ?_
  exact ((hJi_sm e σ).mul (((hM σ ν).comp hΞ_sm hΞ_maps).congr fun _ _ => rfl)).mul (hJ_sm ν b)

lemma contDiffOn_pullbackTensor12
    {U : Set Vec4} {Ξ : Vec4 → Vec4}
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4) (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hS : ∀ σ ρ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z σ ρ ν) U) :
    ∀ e a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pullbackTensor12 Ξ S w e a b) dilationBox4 := by
  have hJ_sm := contDiffOn_jacobianMat4 isOpen_dilationBox4 hΞ_sm
  have hJi_sm : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (jacobianMat4 Ξ w)⁻¹ i j) dilationBox4 :=
    fun i j => contDiffOn_matrix4_inv hJ_sm hJ_det i j
  intro e a b; unfold pullbackTensor12 tensorFrame12
  refine contDiffOn_sum_fin4 fun σ => contDiffOn_sum_fin4 fun ρ => contDiffOn_sum_fin4 fun ν => ?_
  exact (((hJi_sm e σ).mul (((hS σ ρ ν).comp hΞ_sm hΞ_maps).congr fun _ _ => rfl)).mul
    (hJ_sm ρ a)).mul (hJ_sm ν b)

lemma contDiffOn_pullbackTensor13
    {U : Set Vec4} {Ξ : Vec4 → Vec4}
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4) (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR : ∀ σ ρ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => R z σ ρ μ ν) U) :
    ∀ e a b d : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pullbackTensor13 Ξ R w e a b d) dilationBox4 := by
  have hJ_sm := contDiffOn_jacobianMat4 isOpen_dilationBox4 hΞ_sm
  have hJi_sm : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (jacobianMat4 Ξ w)⁻¹ i j) dilationBox4 :=
    fun i j => contDiffOn_matrix4_inv hJ_sm hJ_det i j
  intro e a b d; unfold pullbackTensor13 tensorFrame13
  refine contDiffOn_sum_fin4 fun σ => contDiffOn_sum_fin4 fun ρ =>
    contDiffOn_sum_fin4 fun μ => contDiffOn_sum_fin4 fun ν => ?_
  exact ((((hJi_sm e σ).mul (((hR σ ρ μ ν).comp hΞ_sm hΞ_maps).congr fun _ _ => rfl)).mul
    (hJ_sm ρ a)).mul (hJ_sm μ b)).mul (hJ_sm ν d)

lemma contDiffOn_adapterPullback11
    {U : Set Vec4} {a₀ : ℝ} (ha₀ : 0 < a₀) (k : Fin 3) (σ_s : Bool)
    {Ξ : Vec4 → Vec4} (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    (hM : ∀ σ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z σ ν) U) (A B : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (adapterPullback11 a₀ k σ_s Ξ M A B) dilationBox4 := by
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD, hDi⟩
  have hpb := contDiffOn_pullbackTensor11 hΞ_sm hΞ_maps hJ_det hM
  unfold adapterPullback11 tensorFrame11
  exact contDiffOn_sum_fin4 fun e => contDiffOn_sum_fin4 fun b =>
    ((hD A e).mul (hpb e b)).mul (hDi b B)

lemma contDiffOn_adapterPullback12
    {U : Set Vec4} {a₀ : ℝ} (ha₀ : 0 < a₀) (k : Fin 3) (σ_s : Bool)
    {Ξ : Vec4 → Vec4} (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hS : ∀ σ ρ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z σ ρ ν) U) (A B C : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (adapterPullback12 a₀ k σ_s Ξ S A B C) dilationBox4 := by
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD, hDi⟩
  have hpb := contDiffOn_pullbackTensor12 hΞ_sm hΞ_maps hJ_det hS
  unfold adapterPullback12 tensorFrame12
  exact contDiffOn_sum_fin4 fun e => contDiffOn_sum_fin4 fun a => contDiffOn_sum_fin4 fun b =>
    (((hD A e).mul (hpb e a b)).mul (hDi a B)).mul (hDi b C)

lemma contDiffOn_adapterPullback13
    {U : Set Vec4} {a₀ : ℝ} (ha₀ : 0 < a₀) (k : Fin 3) (σ_s : Bool)
    {Ξ : Vec4 → Vec4} (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR : ∀ σ ρ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => R z σ ρ μ ν) U) (A B C F : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (adapterPullback13 a₀ k σ_s Ξ R A B C F) dilationBox4 := by
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD, hDi⟩
  have hpb := contDiffOn_pullbackTensor13 hΞ_sm hΞ_maps hJ_det hR
  unfold adapterPullback13 tensorFrame13
  exact contDiffOn_sum_fin4 fun e => contDiffOn_sum_fin4 fun a =>
    contDiffOn_sum_fin4 fun b => contDiffOn_sum_fin4 fun d =>
      ((((hD A e).mul (hpb e a b d)).mul (hDi a B)).mul (hDi b C)).mul (hDi d F)

lemma adapterPullback_eq_phaseFrame_of_fact
    {a₀ : ℝ} (ha₀ : 0 < a₀) (k : Fin 3) (σ_s : Bool)
    {Ξ : Vec4 → Vec4} {w : Vec4} (hw : w ∈ dilationBox4)
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ}
    (hJ : jacobianMat4 Ξ w = E * sphereGraphAdapterMat4 a₀ k σ_s w)
    (hJi : (jacobianMat4 Ξ w)⁻¹ = (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ * Ei) :
    (∀ (M : Vec4 → Fin 4 → Fin 4 → ℝ) (A B : Fin 4),
      adapterPullback11 a₀ k σ_s Ξ M A B w = tensorFrame11 E Ei (M (Ξ w)) A B) ∧
    (∀ (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C : Fin 4),
      adapterPullback12 a₀ k σ_s Ξ S A B C w = tensorFrame12 E Ei (S (Ξ w)) A B C) ∧
    (∀ (R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C F : Fin 4),
      adapterPullback13 a₀ k σ_s Ξ R A B C F w = tensorFrame13 E Ei (R (Ξ w)) A B C F) := by
  have hD_det := sphereGraphAdapterMat4_det_ne_zero ha₀ k σ_s hw
  have hDDi : sphereGraphAdapterMat4 a₀ k σ_s w * (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD_det)
  refine ⟨fun M A B => ?_, fun S A B C => ?_, fun R A B C F => ?_⟩
  · unfold adapterPullback11 pullbackTensor11
    have h1 : (fun e b => tensorFrame11 (jacobianMat4 Ξ w) (jacobianMat4 Ξ w)⁻¹ (M (Ξ w)) e b) =
        fun e b => tensorFrame11 (sphereGraphAdapterMat4 a₀ k σ_s w)
          (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹
          (fun p q => tensorFrame11 E Ei (M (Ξ w)) p q) e b := by
      ext e b; rw [hJi, hJ, tensorFrame11_mul_eq]
    rw [h1, ← tensorFrame11_mul_eq, hDDi, tensorFrame11_one_eq]
  · unfold adapterPullback12 pullbackTensor12
    have h1 : (fun e a b => tensorFrame12 (jacobianMat4 Ξ w) (jacobianMat4 Ξ w)⁻¹ (S (Ξ w)) e a b) =
        fun e a b => tensorFrame12 (sphereGraphAdapterMat4 a₀ k σ_s w)
          (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹
          (fun p q r => tensorFrame12 E Ei (S (Ξ w)) p q r) e a b := by
      ext e a b; rw [hJi, hJ, tensorFrame12_mul_eq]
    rw [h1, ← tensorFrame12_mul_eq, hDDi, tensorFrame12_one_eq]
  · unfold adapterPullback13 pullbackTensor13
    have h1 : (fun e a b d =>
        tensorFrame13 (jacobianMat4 Ξ w) (jacobianMat4 Ξ w)⁻¹ (R (Ξ w)) e a b d) =
        fun e a b d => tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s w)
          (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹
          (fun p q r s => tensorFrame13 E Ei (R (Ξ w)) p q r s) e a b d := by
      ext e a b d; rw [hJi, hJ, tensorFrame13_mul_eq]
    rw [h1, ← tensorFrame13_mul_eq, hDDi, tensorFrame13_one_eq]

/-- Each covariant slot contributes one contraction with the connection.
The remaining factors have already been bounded in the adapted frame. -/
private lemma absConnectionSlot {C S : ℝ} (n : ℕ) (hc : 0 ≤ C)
    {u v : Fin 4 → ℝ} (hu : ∀ i, |u i| ≤ C) (hv : ∀ i, |v i| ≤ C ^ n * S) :
    |∑ i, u i * v i| ≤ 4 * C ^ (n + 1) * S := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C * (C ^ n * S)) fun i _ => ?_).trans ?_
  · rw [abs_mul]
    exact mul_le_mul (hu i) (hv i) (abs_nonneg _) hc
  · simp [pow_succ]
    exact le_of_eq (by ring)

private lemma sphereGammaBounds {q : Vec3} (hq : q ∈ unitSphere2) {a : ℝ} (ha : 0 < a) :
    0 < a ^ 2 * (1 + (q 2) ^ 2) ∧ a ^ 2 * (1 + (q 2) ^ 2) ≤ 2 * a ^ 2 := by
  have hsq : (q 2) ^ 2 ≤ 1 := by
    nlinarith [unitSphere2_sq_sum hq, sq_nonneg (q 0), sq_nonneg (q 1)]
  exact ⟨by positivity, by nlinarith⟩

lemma pderiv4_one_adapterPullback11_le
    {U : Set Vec4} (hOpenU : IsOpen U) {g : Sym2Field4} {L₀ : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm) (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    {a₀ C_chart r_star : ℝ} (ha₀ : 0 < a₀) (hCc : 1 ≤ C_chart)
    (k : Fin 3) (σ_s : Bool) {Ξ : Vec4 → Vec4} {z_base : Vec4}
    (hzb : z_base ∈ dilationBaseSlice4)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ}
    (hJ_zb : jacobianMat4 Ξ z_base = E * sphereGraphAdapterMat4 a₀ k σ_s z_base)
    (hE_mul : E * Ei = 1 ∧ Ei * E = 1)
    (hLpb_zb : pullbackVec4 Ξ (fun y => r_star • L₀ y) z_base =
      mkVec4 0 ((a₀ ^ 2 * (1 + (sphereGraphChart k σ_s (z_base 2) (z_base 3) 2) ^ 2))⁻¹) 0 0)
    (hD_bd : ∀ a b : Fin 4,
      |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
      |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
      |pderiv4 1 (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
      |pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart)
    (hΓ_bd : ∀ s a b : Fin 4, |christoffel4 (pullbackSym2_4 Ξ g) z_base s a b| ≤ C_chart)
    {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    (hM : ∀ σ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z σ ν) U) (A B : Fin 4) :
    |pderiv4 1 (adapterPullback11 a₀ k σ_s Ξ M A B) z_base| ≤
      (160 * C_chart ^ 5 * (1 + 2 * a₀ ^ 2)) *
        ((∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei (M (Ξ z_base)) P Q|) +
         (∑ P : Fin 4, ∑ Q : Fin 4,
           |tensorFrame11 E Ei
             (fun σ ν => r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv11_4 g M (Ξ z_base) α σ ν)
             P Q|)) := by
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hCc_nn : 0 ≤ C_chart := by linarith
  have hJi_zb : (jacobianMat4 Ξ z_base)⁻¹ =
      (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ * Ei := by
    rw [hJ_zb, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hE_mul.1]
  rcases (⟨_, rfl⟩ : ∃ S₀, S₀ = ∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei (M (Ξ z_base)) P Q|) with
    ⟨S₀, hS₀_def⟩
  rcases (⟨_, rfl⟩ : ∃ S₁, S₁ = ∑ P : Fin 4, ∑ Q : Fin 4,
    |tensorFrame11 E Ei
      (fun σ ν => r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv11_4 g M (Ξ z_base) α σ ν) P Q|) with
    ⟨S₁, hS₁_def⟩
  rw [← hS₀_def, ← hS₁_def]
  have hS0_nn : 0 ≤ S₀ := by
    rw [hS₀_def]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS1_nn : 0 ≤ S₁ := by
    rw [hS₁_def]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMpb_le : ∀ e b : Fin 4, |pullbackTensor11 Ξ M z_base e b| ≤ C_chart ^ 2 * S₀ := by
    intro e b
    have h1 : pullbackTensor11 Ξ M z_base e b =
        tensorFrame11 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
          (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹
          (fun P Q => tensorFrame11 E Ei (M (Ξ z_base)) P Q) e b := by
      unfold pullbackTensor11; rw [hJi_zb, hJ_zb, tensorFrame11_mul_eq]
    rw [h1, hS₀_def]
    exact abs_tensorFrame11_le_sum hCc_nn (fun a c => (hD_bd a c).1) (fun a c => (hD_bd a c).2.1) _ e b
  let q_zb := sphereGraphChart k σ_s (z_base 2) (z_base 3)
  have hq_S2 : q_zb ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hzb.2.2])
  let Γ₀ : ℝ := a₀ ^ 2 * (1 + (q_zb 2) ^ 2)
  obtain ⟨hΓ0_pos, hΓ0_le⟩ := sphereGammaBounds hq_S2 ha₀
  have hJ_col1 := jacobian_col1_eq_gamma_r_L0 hΓ0_pos.ne' (hJ_det z_base hzb_box) hLpb_zb
  have hcov_le : ∀ e b : Fin 4,
      |covDeriv11_4 (pullbackSym2_4 Ξ g) (pullbackTensor11 Ξ M) z_base 1 e b| ≤
        2 * a₀ ^ 2 * C_chart ^ 2 * S₁ := by
    intro e b
    have hpb : covDeriv11_4 (pullbackSym2_4 Ξ g) (pullbackTensor11 Ξ M) z_base 1 e b =
        ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 Ξ z_base α 1 * (jacobianMat4 Ξ z_base)⁻¹ e σ *
            covDeriv11_4 g M (Ξ z_base) α σ ν * jacobianMat4 Ξ z_base ν b :=
      covDeriv11_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg hSymm hdet_g hM hzb_box (hJ_det z_base hzb_box) 1 e b
    rw [hpb]
    have hrew : (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
        jacobianMat4 Ξ z_base α 1 * (jacobianMat4 Ξ z_base)⁻¹ e σ *
          covDeriv11_4 g M (Ξ z_base) α σ ν * jacobianMat4 Ξ z_base ν b) =
        Γ₀ * tensorFrame11 (jacobianMat4 Ξ z_base) (jacobianMat4 Ξ z_base)⁻¹
          (fun σ ν => r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv11_4 g M (Ξ z_base) α σ ν)
          e b := by
      simp_rw [hJ_col1]
      unfold tensorFrame11
      trans (∑ σ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
          Γ₀ * ((jacobianMat4 Ξ z_base)⁻¹ e σ *
            (r_star * (L₀ (Ξ z_base) α * covDeriv11_4 g M (Ξ z_base) α σ ν)) *
            jacobianMat4 Ξ z_base ν b))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        refine contractCongr2 fun ν α => by ring
      · simp only [Finset.mul_sum, Finset.sum_mul]
    rw [hrew, abs_mul, abs_of_pos hΓ0_pos, hJi_zb, hJ_zb, tensorFrame11_mul_eq]
    have htf : |tensorFrame11 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
        (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹
        (fun P Q => tensorFrame11 E Ei
          (fun σ ν => r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv11_4 g M (Ξ z_base) α σ ν) P Q)
        e b| ≤ C_chart ^ 2 * S₁ := by
      rw [hS₁_def]
      exact abs_tensorFrame11_le_sum hCc_nn (fun a c => (hD_bd a c).1)
        (fun a c => (hD_bd a c).2.1) _ e b
    calc Γ₀ * |tensorFrame11 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ _ e b|
        ≤ (2 * a₀ ^ 2) * (C_chart ^ 2 * S₁) :=
          mul_le_mul hΓ0_le htf (abs_nonneg _) (by positivity)
      _ = 2 * a₀ ^ 2 * C_chart ^ 2 * S₁ := by ring
  have hpd_Mpb : ∀ e b : Fin 4,
      |pderiv4 1 (fun w => pullbackTensor11 Ξ M w e b) z_base| ≤
        2 * a₀ ^ 2 * C_chart ^ 2 * S₁ + 8 * C_chart ^ 3 * S₀ := by
    intro e b
    have hdef : pderiv4 1 (fun w => pullbackTensor11 Ξ M w e b) z_base =
        covDeriv11_4 (pullbackSym2_4 Ξ g) (pullbackTensor11 Ξ M) z_base 1 e b -
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base e 1 l *
          pullbackTensor11 Ξ M z_base l b) +
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 b *
          pullbackTensor11 Ξ M z_base e l) := by
      unfold covDeriv11_4; ring
    rw [hdef]
    have hg1 := absConnectionSlot 2 hCc_nn (fun l => hΓ_bd e 1 l) (fun l => hMpb_le l b)
    have hg2 := absConnectionSlot 2 hCc_nn (fun l => hΓ_bd l 1 b) (fun l => hMpb_le e l)
    have hc := hcov_le e b
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add hc hg1) hg2).trans (le_of_eq ?_)
    ring
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD_sm, hDi_sm⟩
  have hMpb_sm := contDiffOn_pullbackTensor11 hΞ_sm hΞ_maps hJ_det hM
  have hdD : ∀ a c, DifferentiableAt ℝ (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a c) z_base :=
    fun a c => ((hD_sm a c).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdDi : ∀ a c,
      DifferentiableAt ℝ (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a c) z_base :=
    fun a c => ((hDi_sm a c).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdM : ∀ e b, DifferentiableAt ℝ (fun w => pullbackTensor11 Ξ M w e b) z_base :=
    fun e b => ((hMpb_sm e b).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  unfold adapterPullback11 tensorFrame11
  rw [pderiv4_sum_cl Finset.univ
    (fun e _ => DifferentiableAt.fun_sum fun b _ => ((hdD A e).fun_mul (hdM e b)).fun_mul (hdDi b B)) 1]
  calc |∑ e : Fin 4, pderiv4 1 (fun w => ∑ b : Fin 4,
          sphereGraphAdapterMat4 a₀ k σ_s w A e * pullbackTensor11 Ξ M w e b *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ b B) z_base|
      ≤ ∑ _e : Fin 4, ∑ _b : Fin 4,
          (C_chart * (C_chart ^ 2 * S₀) * C_chart +
           C_chart * (2 * a₀ ^ 2 * C_chart ^ 2 * S₁ + 8 * C_chart ^ 3 * S₀) * C_chart +
           C_chart * (C_chart ^ 2 * S₀) * C_chart) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun b _ => ((hdD A e).fun_mul (hdM e b)).fun_mul (hdDi b B)) 1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [pderiv4_mul_cl ((hdD A e).fun_mul (hdM e b)) (hdDi b B) 1,
          pderiv4_mul_cl (hdD A e) (hdM e b) 1]
        have t1 : |pderiv4 1 (fun w => sphereGraphAdapterMat4 a₀ k σ_s w A e) z_base *
            pullbackTensor11 Ξ M z_base e b *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b B| ≤
            C_chart * (C_chart ^ 2 * S₀) * C_chart := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul (hD_bd A e).2.2.1 (hMpb_le e b) (abs_nonneg _) hCc_nn)
            (hD_bd b B).2.1 (abs_nonneg _) (by positivity)
        have t2 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pderiv4 1 (fun w => pullbackTensor11 Ξ M w e b) z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b B| ≤
            C_chart * (2 * a₀ ^ 2 * C_chart ^ 2 * S₁ + 8 * C_chart ^ 3 * S₀) * C_chart := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul (hD_bd A e).1 (hpd_Mpb e b) (abs_nonneg _) hCc_nn)
            (hD_bd b B).2.1 (abs_nonneg _) (by positivity)
        have t3 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pullbackTensor11 Ξ M z_base e b *
            pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ b B) z_base| ≤
            C_chart * (C_chart ^ 2 * S₀) * C_chart := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul (hD_bd A e).1 (hMpb_le e b) (abs_nonneg _) hCc_nn)
            (hD_bd b B).2.2.2 (abs_nonneg _) (by positivity)
        rw [add_mul]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        linarith
    _ ≤ (160 * C_chart ^ 5 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        have hC45 : C_chart ^ 4 ≤ C_chart ^ 5 := pow_le_pow_right₀ hCc (by omega)
        have hsub : 0 ≤ (160 * C_chart ^ 5 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) -
            4 * (4 * (C_chart * (C_chart ^ 2 * S₀) * C_chart +
              C_chart * (2 * a₀ ^ 2 * C_chart ^ 2 * S₁ + 8 * C_chart ^ 3 * S₀) * C_chart +
              C_chart * (C_chart ^ 2 * S₀) * C_chart)) := by
          rw [show (160 * C_chart ^ 5 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) -
              4 * (4 * (C_chart * (C_chart ^ 2 * S₀) * C_chart +
                C_chart * (2 * a₀ ^ 2 * C_chart ^ 2 * S₁ + 8 * C_chart ^ 3 * S₀) * C_chart +
                C_chart * (C_chart ^ 2 * S₀) * C_chart)) =
            32 * (C_chart ^ 5 - C_chart ^ 4) * S₀ +
            (160 * C_chart ^ 5 * (2 * a₀ ^ 2) * S₀) +
            160 * C_chart ^ 5 * S₁ +
            16 * (10 * C_chart ^ 5 - C_chart ^ 4) * (2 * a₀ ^ 2) * S₁ by ring]
          have h1 : 0 ≤ C_chart ^ 5 - C_chart ^ 4 := by linarith
          have h2 : 0 ≤ 10 * C_chart ^ 5 - C_chart ^ 4 := by
            have hnn : 0 ≤ C_chart ^ 5 := by positivity
            linarith
          positivity
        linarith

lemma pderiv4_one_adapterPullback12_le
    {U : Set Vec4} (hOpenU : IsOpen U) {g : Sym2Field4} {L₀ : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm) (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    {a₀ C_chart r_star : ℝ} (ha₀ : 0 < a₀) (hCc : 1 ≤ C_chart)
    (k : Fin 3) (σ_s : Bool) {Ξ : Vec4 → Vec4} {z_base : Vec4}
    (hzb : z_base ∈ dilationBaseSlice4)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ}
    (hJ_zb : jacobianMat4 Ξ z_base = E * sphereGraphAdapterMat4 a₀ k σ_s z_base)
    (hE_mul : E * Ei = 1 ∧ Ei * E = 1)
    (hLpb_zb : pullbackVec4 Ξ (fun y => r_star • L₀ y) z_base =
      mkVec4 0 ((a₀ ^ 2 * (1 + (sphereGraphChart k σ_s (z_base 2) (z_base 3) 2) ^ 2))⁻¹) 0 0)
    (hD_bd : ∀ a b : Fin 4,
      |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
      |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
      |pderiv4 1 (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
      |pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart)
    (hΓ_bd : ∀ s a b : Fin 4, |christoffel4 (pullbackSym2_4 Ξ g) z_base s a b| ≤ C_chart)
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hS : ∀ σ ρ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z σ ρ ν) U) (A B C : Fin 4) :
    |pderiv4 1 (adapterPullback12 a₀ k σ_s Ξ S A B C) z_base| ≤
      (1024 * C_chart ^ 7 * (1 + 2 * a₀ ^ 2)) *
        ((∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, |tensorFrame12 E Ei (S (Ξ z_base)) P Q R'|) +
         (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
           |tensorFrame12 E Ei
             (fun σ ρ ν =>
               r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv12_4 g S (Ξ z_base) α σ ρ ν)
             P Q R'|)) := by
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hCc_nn : 0 ≤ C_chart := by linarith
  have hJi_zb : (jacobianMat4 Ξ z_base)⁻¹ =
      (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ * Ei := by
    rw [hJ_zb, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hE_mul.1]
  rcases (⟨_, rfl⟩ : ∃ S₀, S₀ =
    ∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, |tensorFrame12 E Ei (S (Ξ z_base)) P Q R'|) with
    ⟨S₀, hS₀_def⟩
  rcases (⟨_, rfl⟩ : ∃ S₁, S₁ =
    ∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei
        (fun σ ρ ν => r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv12_4 g S (Ξ z_base) α σ ρ ν)
        P Q R'|) with
    ⟨S₁, hS₁_def⟩
  rw [← hS₀_def, ← hS₁_def]
  have hS0_nn : 0 ≤ S₀ := by
    rw [hS₀_def]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS1_nn : 0 ≤ S₁ := by
    rw [hS₁_def]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSpb_le : ∀ e a b : Fin 4, |pullbackTensor12 Ξ S z_base e a b| ≤ C_chart ^ 3 * S₀ := by
    intro e a b
    have h1 : pullbackTensor12 Ξ S z_base e a b =
        tensorFrame12 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
          (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹
          (fun P Q R' => tensorFrame12 E Ei (S (Ξ z_base)) P Q R') e a b := by
      unfold pullbackTensor12; rw [hJi_zb, hJ_zb, tensorFrame12_mul_eq]
    rw [h1, hS₀_def]
    exact abs_tensorFrame12_le_sum hCc_nn (fun i j => (hD_bd i j).1)
      (fun i j => (hD_bd i j).2.1) _ e a b
  let q_zb := sphereGraphChart k σ_s (z_base 2) (z_base 3)
  have hq_S2 : q_zb ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hzb.2.2])
  let Γ₀ : ℝ := a₀ ^ 2 * (1 + (q_zb 2) ^ 2)
  obtain ⟨hΓ0_pos, hΓ0_le⟩ := sphereGammaBounds hq_S2 ha₀
  have hJ_col1 := jacobian_col1_eq_gamma_r_L0 hΓ0_pos.ne' (hJ_det z_base hzb_box) hLpb_zb
  have hcov_le : ∀ e a b : Fin 4,
      |covDeriv12_4 (pullbackSym2_4 Ξ g) (pullbackTensor12 Ξ S) z_base 1 e a b| ≤
        2 * a₀ ^ 2 * C_chart ^ 3 * S₁ := by
    intro e a b
    have hpb : covDeriv12_4 (pullbackSym2_4 Ξ g) (pullbackTensor12 Ξ S) z_base 1 e a b =
        ∑ β : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 Ξ z_base β 1 * (jacobianMat4 Ξ z_base)⁻¹ e σ *
            covDeriv12_4 g S (Ξ z_base) β σ α ν *
            jacobianMat4 Ξ z_base α a * jacobianMat4 Ξ z_base ν b :=
      covDeriv12_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg hSymm hdet_g hS hzb_box (hJ_det z_base hzb_box) 1 e a b
    rw [hpb]
    have hrew : (∑ β : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
        jacobianMat4 Ξ z_base β 1 * (jacobianMat4 Ξ z_base)⁻¹ e σ *
          covDeriv12_4 g S (Ξ z_base) β σ α ν *
          jacobianMat4 Ξ z_base α a * jacobianMat4 Ξ z_base ν b) =
        Γ₀ * tensorFrame12 (jacobianMat4 Ξ z_base) (jacobianMat4 Ξ z_base)⁻¹
          (fun σ α ν =>
            r_star * ∑ β : Fin 4, L₀ (Ξ z_base) β * covDeriv12_4 g S (Ξ z_base) β σ α ν)
          e a b := by
      simp_rw [hJ_col1]
      unfold tensorFrame12
      trans (∑ σ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4, ∑ β : Fin 4,
          Γ₀ * ((jacobianMat4 Ξ z_base)⁻¹ e σ *
            (r_star * (L₀ (Ξ z_base) β * covDeriv12_4 g S (Ξ z_base) β σ α ν)) *
            jacobianMat4 Ξ z_base α a * jacobianMat4 Ξ z_base ν b))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine contractCongr2 fun ν β => by ring
      · simp only [Finset.mul_sum, Finset.sum_mul]
    rw [hrew, abs_mul, abs_of_pos hΓ0_pos, hJi_zb, hJ_zb, tensorFrame12_mul_eq]
    have htf : |tensorFrame12 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
        (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹
        (fun P Q R' => tensorFrame12 E Ei
          (fun σ α ν => r_star * ∑ β : Fin 4, L₀ (Ξ z_base) β * covDeriv12_4 g S (Ξ z_base) β σ α ν)
          P Q R') e a b| ≤ C_chart ^ 3 * S₁ := by
      rw [hS₁_def]
      exact abs_tensorFrame12_le_sum hCc_nn (fun i j => (hD_bd i j).1)
        (fun i j => (hD_bd i j).2.1) _ e a b
    calc Γ₀ * |tensorFrame12 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ _ e a b|
        ≤ (2 * a₀ ^ 2) * (C_chart ^ 3 * S₁) :=
          mul_le_mul hΓ0_le htf (abs_nonneg _) (by positivity)
      _ = 2 * a₀ ^ 2 * C_chart ^ 3 * S₁ := by ring
  have hpd_Spb : ∀ e a b : Fin 4,
      |pderiv4 1 (fun w => pullbackTensor12 Ξ S w e a b) z_base| ≤
        2 * a₀ ^ 2 * C_chart ^ 3 * S₁ + 12 * C_chart ^ 4 * S₀ := by
    intro e a b
    have hdef : pderiv4 1 (fun w => pullbackTensor12 Ξ S w e a b) z_base =
        covDeriv12_4 (pullbackSym2_4 Ξ g) (pullbackTensor12 Ξ S) z_base 1 e a b -
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base e 1 l *
          pullbackTensor12 Ξ S z_base l a b) +
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 a *
          pullbackTensor12 Ξ S z_base e l b) +
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 b *
          pullbackTensor12 Ξ S z_base e a l) := by
      unfold covDeriv12_4; ring
    rw [hdef]
    have hg1 := absConnectionSlot 3 hCc_nn (fun l => hΓ_bd e 1 l) (fun l => hSpb_le l a b)
    have hg2 := absConnectionSlot 3 hCc_nn (fun l => hΓ_bd l 1 a) (fun l => hSpb_le e l b)
    have hg3 := absConnectionSlot 3 hCc_nn (fun l => hΓ_bd l 1 b) (fun l => hSpb_le e a l)
    have hc := hcov_le e a b
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add hc hg1) hg2) hg3).trans (le_of_eq ?_)
    ring
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD_sm, hDi_sm⟩
  have hSpb_sm := contDiffOn_pullbackTensor12 hΞ_sm hΞ_maps hJ_det hS
  have hdD : ∀ i j, DifferentiableAt ℝ (fun w => sphereGraphAdapterMat4 a₀ k σ_s w i j) z_base :=
    fun i j => ((hD_sm i j).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdDi : ∀ i j,
      DifferentiableAt ℝ (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ i j) z_base :=
    fun i j => ((hDi_sm i j).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdS : ∀ e a b, DifferentiableAt ℝ (fun w => pullbackTensor12 Ξ S w e a b) z_base :=
    fun e a b => ((hSpb_sm e a b).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  unfold adapterPullback12 tensorFrame12
  rw [pderiv4_sum_cl Finset.univ
    (fun e _ => DifferentiableAt.fun_sum fun a _ =>
      DifferentiableAt.fun_sum fun b _ =>
        (((hdD A e).fun_mul (hdS e a b)).fun_mul (hdDi a B)).fun_mul (hdDi b C)) 1]
  have heq3 : ((C_chart * (C_chart ^ 3 * S₀)) * C_chart) * C_chart = C_chart ^ 6 * S₀ := by ring
  have heq_pd2 : ((C_chart * (2 * a₀ ^ 2 * C_chart ^ 3 * S₁ + 12 * C_chart ^ 4 * S₀)) * C_chart) *
      C_chart = C_chart ^ 3 * (2 * a₀ ^ 2 * C_chart ^ 3 * S₁ + 12 * C_chart ^ 4 * S₀) := by ring
  calc |∑ e : Fin 4, pderiv4 1 (fun w => ∑ a : Fin 4, ∑ b : Fin 4,
          sphereGraphAdapterMat4 a₀ k σ_s w A e * pullbackTensor12 Ξ S w e a b *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a B *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ b C) z_base|
      ≤ ∑ _e : Fin 4, ∑ _a : Fin 4, ∑ _b : Fin 4,
          (3 * (C_chart ^ 6 * S₀) +
           C_chart ^ 3 * (2 * a₀ ^ 2 * C_chart ^ 3 * S₁ + 12 * C_chart ^ 4 * S₀)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun a _ => DifferentiableAt.fun_sum fun b _ =>
            (((hdD A e).fun_mul (hdS e a b)).fun_mul (hdDi a B)).fun_mul (hdDi b C)) 1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun b _ =>
            (((hdD A e).fun_mul (hdS e a b)).fun_mul (hdDi a B)).fun_mul (hdDi b C)) 1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [pderiv4_mul_cl (((hdD A e).fun_mul (hdS e a b)).fun_mul (hdDi a B)) (hdDi b C) 1,
          pderiv4_mul_cl ((hdD A e).fun_mul (hdS e a b)) (hdDi a B) 1,
          pderiv4_mul_cl (hdD A e) (hdS e a b) 1]
        have t1 : |pderiv4 1 (fun w => sphereGraphAdapterMat4 a₀ k σ_s w A e) z_base *
            pullbackTensor12 Ξ S z_base e a b *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C| ≤ C_chart ^ 6 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).2.2.1 (hSpb_le e a b) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.1 (abs_nonneg _) (by positivity)
          rwa [heq3] at p3
        have t2 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pderiv4 1 (fun w => pullbackTensor12 Ξ S w e a b) z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C| ≤
            C_chart ^ 3 * (2 * a₀ ^ 2 * C_chart ^ 3 * S₁ + 12 * C_chart ^ 4 * S₀) := by
          rw [abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).1 (hpd_Spb e a b) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.1 (abs_nonneg _) (by positivity)
          rwa [heq_pd2] at p3
        have t3 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pullbackTensor12 Ξ S z_base e a b *
            pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a B) z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C| ≤ C_chart ^ 6 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).1 (hSpb_le e a b) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.2.2 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.1 (abs_nonneg _) (by positivity)
          rwa [heq3] at p3
        have t4 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pullbackTensor12 Ξ S z_base e a b *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B *
            pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ b C) z_base| ≤
            C_chart ^ 6 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).1 (hSpb_le e a b) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.2.2 (abs_nonneg _) (by positivity)
          rwa [heq3] at p3
        iterate 3 rw [add_mul]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
        linarith
    _ ≤ (1024 * C_chart ^ 7 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        have hC67 : C_chart ^ 6 ≤ C_chart ^ 7 := pow_le_pow_right₀ hCc (by omega)
        have hsub : 0 ≤ (1024 * C_chart ^ 7 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) -
            4 * (4 * (4 * (3 * (C_chart ^ 6 * S₀) +
              C_chart ^ 3 * (2 * a₀ ^ 2 * C_chart ^ 3 * S₁ + 12 * C_chart ^ 4 * S₀)))) := by
          rw [show (1024 * C_chart ^ 7 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) -
              4 * (4 * (4 * (3 * (C_chart ^ 6 * S₀) +
                C_chart ^ 3 * (2 * a₀ ^ 2 * C_chart ^ 3 * S₁ + 12 * C_chart ^ 4 * S₀)))) =
            (256 * C_chart ^ 7 - 192 * C_chart ^ 6) * S₀ +
            (1024 * C_chart ^ 7 * (2 * a₀ ^ 2) * S₀) +
            1024 * C_chart ^ 7 * S₁ +
            64 * (16 * C_chart ^ 7 - C_chart ^ 6) * (2 * a₀ ^ 2) * S₁ by ring]
          have hnn : 0 ≤ C_chart ^ 7 := by positivity
          have h1 : 0 ≤ 256 * C_chart ^ 7 - 192 * C_chart ^ 6 := by linarith
          have h2 : 0 ≤ 16 * C_chart ^ 7 - C_chart ^ 6 := by linarith
          positivity
        linarith

lemma pderiv4_one_adapterPullback13_le
    {U : Set Vec4} (hOpenU : IsOpen U) {g : Sym2Field4} {L₀ : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm) (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    {a₀ C_chart r_star : ℝ} (ha₀ : 0 < a₀) (hCc : 1 ≤ C_chart)
    (k : Fin 3) (σ_s : Bool) {Ξ : Vec4 → Vec4} {z_base : Vec4}
    (hzb : z_base ∈ dilationBaseSlice4)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ}
    (hJ_zb : jacobianMat4 Ξ z_base = E * sphereGraphAdapterMat4 a₀ k σ_s z_base)
    (hE_mul : E * Ei = 1 ∧ Ei * E = 1)
    (hLpb_zb : pullbackVec4 Ξ (fun y => r_star • L₀ y) z_base =
      mkVec4 0 ((a₀ ^ 2 * (1 + (sphereGraphChart k σ_s (z_base 2) (z_base 3) 2) ^ 2))⁻¹) 0 0)
    (hD_bd : ∀ a b : Fin 4,
      |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
      |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
      |pderiv4 1 (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
      |pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart)
    (hΓ_bd : ∀ s a b : Fin 4, |christoffel4 (pullbackSym2_4 Ξ g) z_base s a b| ≤ C_chart)
    {R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR : ∀ σ ρ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => R z σ ρ μ ν) U) (A B C F : Fin 4) :
    |pderiv4 1 (adapterPullback13 a₀ k σ_s Ξ R A B C F) z_base| ≤
      (5120 * C_chart ^ 9 * (1 + 2 * a₀ ^ 2)) *
        ((∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
            |tensorFrame13 E Ei (R (Ξ z_base)) P Q R' T'|) +
         (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
           |tensorFrame13 E Ei
             (fun σ ρ μ ν =>
               r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv13_4 g R (Ξ z_base) α σ ρ μ ν)
             P Q R' T'|)) := by
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hCc_nn : 0 ≤ C_chart := by linarith
  have hJi_zb : (jacobianMat4 Ξ z_base)⁻¹ =
      (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ * Ei := by
    rw [hJ_zb, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hE_mul.1]
  rcases (⟨_, rfl⟩ : ∃ S₀, S₀ =
    ∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |tensorFrame13 E Ei (R (Ξ z_base)) P Q R' T'|) with ⟨S₀, hS₀_def⟩
  rcases (⟨_, rfl⟩ : ∃ S₁, S₁ =
    ∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |tensorFrame13 E Ei
        (fun σ ρ μ ν =>
          r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv13_4 g R (Ξ z_base) α σ ρ μ ν)
        P Q R' T'|) with ⟨S₁, hS₁_def⟩
  rw [← hS₀_def, ← hS₁_def]
  have hS0_nn : 0 ≤ S₀ := by
    rw [hS₀_def]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS1_nn : 0 ≤ S₁ := by
    rw [hS₁_def]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hRpb_le : ∀ e a b d : Fin 4, |pullbackTensor13 Ξ R z_base e a b d| ≤ C_chart ^ 4 * S₀ := by
    intro e a b d
    have h1 : pullbackTensor13 Ξ R z_base e a b d =
        tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
          (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹
          (fun P Q R' T' => tensorFrame13 E Ei (R (Ξ z_base)) P Q R' T') e a b d := by
      unfold pullbackTensor13; rw [hJi_zb, hJ_zb, tensorFrame13_mul_eq]
    rw [h1, hS₀_def]
    exact abs_tensorFrame13_le_sum hCc_nn (fun i j => (hD_bd i j).1)
      (fun i j => (hD_bd i j).2.1) _ e a b d
  let q_zb := sphereGraphChart k σ_s (z_base 2) (z_base 3)
  have hq_S2 : q_zb ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hzb.2.2])
  let Γ₀ : ℝ := a₀ ^ 2 * (1 + (q_zb 2) ^ 2)
  obtain ⟨hΓ0_pos, hΓ0_le⟩ := sphereGammaBounds hq_S2 ha₀
  have hJ_col1 := jacobian_col1_eq_gamma_r_L0 hΓ0_pos.ne' (hJ_det z_base hzb_box) hLpb_zb
  have hcov_le : ∀ e a b d : Fin 4,
      |covDeriv13_4 (pullbackSym2_4 Ξ g) (pullbackTensor13 Ξ R) z_base 1 e a b d| ≤
        2 * a₀ ^ 2 * C_chart ^ 4 * S₁ := by
    intro e a b d
    have hpb : covDeriv13_4 (pullbackSym2_4 Ξ g) (pullbackTensor13 Ξ R) z_base 1 e a b d =
        ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 Ξ z_base α 1 * (jacobianMat4 Ξ z_base)⁻¹ e σ *
            covDeriv13_4 g R (Ξ z_base) α σ ρ μ ν *
            jacobianMat4 Ξ z_base ρ a * jacobianMat4 Ξ z_base μ b * jacobianMat4 Ξ z_base ν d :=
      covDeriv13_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg hSymm hdet_g hR hzb_box (hJ_det z_base hzb_box) 1 e a b d
    rw [hpb]
    have hrew : (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        jacobianMat4 Ξ z_base α 1 * (jacobianMat4 Ξ z_base)⁻¹ e σ *
          covDeriv13_4 g R (Ξ z_base) α σ ρ μ ν *
          jacobianMat4 Ξ z_base ρ a * jacobianMat4 Ξ z_base μ b * jacobianMat4 Ξ z_base ν d) =
        Γ₀ * tensorFrame13 (jacobianMat4 Ξ z_base) (jacobianMat4 Ξ z_base)⁻¹
          (fun σ ρ μ ν =>
            r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv13_4 g R (Ξ z_base) α σ ρ μ ν)
          e a b d := by
      simp_rw [hJ_col1]
      unfold tensorFrame13
      trans (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
          Γ₀ * ((jacobianMat4 Ξ z_base)⁻¹ e σ *
            (r_star * (L₀ (Ξ z_base) α * covDeriv13_4 g R (Ξ z_base) α σ ρ μ ν)) *
            jacobianMat4 Ξ z_base ρ a * jacobianMat4 Ξ z_base μ b * jacobianMat4 Ξ z_base ν d))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        refine contractCongr2 fun ν α => by ring
      · simp only [Finset.mul_sum, Finset.sum_mul]
    rw [hrew, abs_mul, abs_of_pos hΓ0_pos, hJi_zb, hJ_zb, tensorFrame13_mul_eq]
    have htf : |tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
        (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹
        (fun P Q R' T' => tensorFrame13 E Ei
          (fun σ ρ μ ν => r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv13_4 g R (Ξ z_base) α σ ρ μ ν)
          P Q R' T') e a b d| ≤ C_chart ^ 4 * S₁ := by
      rw [hS₁_def]
      exact abs_tensorFrame13_le_sum hCc_nn (fun i j => (hD_bd i j).1)
        (fun i j => (hD_bd i j).2.1) _ e a b d
    calc Γ₀ * |tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ _ e a b d|
        ≤ (2 * a₀ ^ 2) * (C_chart ^ 4 * S₁) :=
          mul_le_mul hΓ0_le htf (abs_nonneg _) (by positivity)
      _ = 2 * a₀ ^ 2 * C_chart ^ 4 * S₁ := by ring
  have hpd_Rpb : ∀ e a b d : Fin 4,
      |pderiv4 1 (fun w => pullbackTensor13 Ξ R w e a b d) z_base| ≤
        2 * a₀ ^ 2 * C_chart ^ 4 * S₁ + 16 * C_chart ^ 5 * S₀ := by
    intro e a b d
    have hdef : pderiv4 1 (fun w => pullbackTensor13 Ξ R w e a b d) z_base =
        covDeriv13_4 (pullbackSym2_4 Ξ g) (pullbackTensor13 Ξ R) z_base 1 e a b d -
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base e 1 l *
          pullbackTensor13 Ξ R z_base l a b d) +
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 a *
          pullbackTensor13 Ξ R z_base e l b d) +
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 b *
          pullbackTensor13 Ξ R z_base e a l d) +
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 d *
          pullbackTensor13 Ξ R z_base e a b l) := by
      unfold covDeriv13_4; ring
    rw [hdef]
    have hg1 := absConnectionSlot 4 hCc_nn (fun l => hΓ_bd e 1 l) (fun l => hRpb_le l a b d)
    have hg2 := absConnectionSlot 4 hCc_nn (fun l => hΓ_bd l 1 a) (fun l => hRpb_le e l b d)
    have hg3 := absConnectionSlot 4 hCc_nn (fun l => hΓ_bd l 1 b) (fun l => hRpb_le e a l d)
    have hg4 := absConnectionSlot 4 hCc_nn (fun l => hΓ_bd l 1 d) (fun l => hRpb_le e a b l)
    have hc := hcov_le e a b d
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (add_le_add hc hg1) hg2) hg3) hg4).trans (le_of_eq ?_)
    ring
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD_sm, hDi_sm⟩
  have hRpb_sm := contDiffOn_pullbackTensor13 hΞ_sm hΞ_maps hJ_det hR
  have hdD : ∀ i j, DifferentiableAt ℝ (fun w => sphereGraphAdapterMat4 a₀ k σ_s w i j) z_base :=
    fun i j => ((hD_sm i j).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdDi : ∀ i j,
      DifferentiableAt ℝ (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ i j) z_base :=
    fun i j => ((hDi_sm i j).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdR : ∀ e a b d, DifferentiableAt ℝ (fun w => pullbackTensor13 Ξ R w e a b d) z_base :=
    fun e a b d =>
      ((hRpb_sm e a b d).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  unfold adapterPullback13 tensorFrame13
  rw [pderiv4_sum_cl Finset.univ
    (fun e _ => DifferentiableAt.fun_sum fun a _ =>
      DifferentiableAt.fun_sum fun b _ =>
        DifferentiableAt.fun_sum fun d _ =>
          ((((hdD A e).fun_mul (hdR e a b d)).fun_mul (hdDi a B)).fun_mul (hdDi b C)).fun_mul
            (hdDi d F)) 1]
  have heq4 : (((C_chart * (C_chart ^ 4 * S₀)) * C_chart) * C_chart) * C_chart =
      C_chart ^ 8 * S₀ := by ring
  have heq_pd3 :
      (((C_chart * (2 * a₀ ^ 2 * C_chart ^ 4 * S₁ + 16 * C_chart ^ 5 * S₀)) * C_chart) * C_chart) *
        C_chart =
      C_chart ^ 4 * (2 * a₀ ^ 2 * C_chart ^ 4 * S₁ + 16 * C_chart ^ 5 * S₀) := by ring
  calc |∑ e : Fin 4, pderiv4 1 (fun w => ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
          sphereGraphAdapterMat4 a₀ k σ_s w A e * pullbackTensor13 Ξ R w e a b d *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a B *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ b C *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ d F) z_base|
      ≤ ∑ _e : Fin 4, ∑ _a : Fin 4, ∑ _b : Fin 4, ∑ _d : Fin 4,
          (4 * (C_chart ^ 8 * S₀) +
           C_chart ^ 4 * (2 * a₀ ^ 2 * C_chart ^ 4 * S₁ + 16 * C_chart ^ 5 * S₀)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun a _ => DifferentiableAt.fun_sum fun b _ =>
            DifferentiableAt.fun_sum fun d _ =>
              ((((hdD A e).fun_mul (hdR e a b d)).fun_mul (hdDi a B)).fun_mul (hdDi b C)).fun_mul
                (hdDi d F)) 1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun b _ => DifferentiableAt.fun_sum fun d _ =>
            ((((hdD A e).fun_mul (hdR e a b d)).fun_mul (hdDi a B)).fun_mul (hdDi b C)).fun_mul
              (hdDi d F)) 1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun d _ =>
            ((((hdD A e).fun_mul (hdR e a b d)).fun_mul (hdDi a B)).fun_mul (hdDi b C)).fun_mul
              (hdDi d F)) 1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        rw [pderiv4_mul_cl
              ((((hdD A e).fun_mul (hdR e a b d)).fun_mul (hdDi a B)).fun_mul (hdDi b C))
              (hdDi d F) 1,
          pderiv4_mul_cl (((hdD A e).fun_mul (hdR e a b d)).fun_mul (hdDi a B)) (hdDi b C) 1,
          pderiv4_mul_cl ((hdD A e).fun_mul (hdR e a b d)) (hdDi a B) 1,
          pderiv4_mul_cl (hdD A e) (hdR e a b d) 1]
        have t1 : |pderiv4 1 (fun w => sphereGraphAdapterMat4 a₀ k σ_s w A e) z_base *
            pullbackTensor13 Ξ R z_base e a b d *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ d F| ≤ C_chart ^ 8 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).2.2.1 (hRpb_le e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.1 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F).2.1 (abs_nonneg _) (by positivity)
          rwa [heq4] at p4
        have t2 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pderiv4 1 (fun w => pullbackTensor13 Ξ R w e a b d) z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ d F| ≤
            C_chart ^ 4 * (2 * a₀ ^ 2 * C_chart ^ 4 * S₁ + 16 * C_chart ^ 5 * S₀) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).1 (hpd_Rpb e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.1 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F).2.1 (abs_nonneg _) (by positivity)
          rwa [heq_pd3] at p4
        have t3 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pullbackTensor13 Ξ R z_base e a b d *
            pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a B) z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ d F| ≤ C_chart ^ 8 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).1 (hRpb_le e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.2.2 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.1 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F).2.1 (abs_nonneg _) (by positivity)
          rwa [heq4] at p4
        have t4 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pullbackTensor13 Ξ R z_base e a b d *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B *
            pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ b C) z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ d F| ≤ C_chart ^ 8 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).1 (hRpb_le e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.2.2 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F).2.1 (abs_nonneg _) (by positivity)
          rwa [heq4] at p4
        have t5 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pullbackTensor13 Ξ R z_base e a b d *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C *
            pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ d F) z_base| ≤
            C_chart ^ 8 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).1 (hRpb_le e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.1 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F).2.2.2 (abs_nonneg _) (by positivity)
          rwa [heq4] at p4
        iterate 6 rw [add_mul]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
        refine (add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
        linarith
    _ ≤ (5120 * C_chart ^ 9 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        have hC89 : C_chart ^ 8 ≤ C_chart ^ 9 := pow_le_pow_right₀ hCc (by omega)
        have hsub : 0 ≤ (5120 * C_chart ^ 9 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) -
            4 * (4 * (4 * (4 * (4 * (C_chart ^ 8 * S₀) +
              C_chart ^ 4 * (2 * a₀ ^ 2 * C_chart ^ 4 * S₁ + 16 * C_chart ^ 5 * S₀))))) := by
          rw [show (5120 * C_chart ^ 9 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) -
              4 * (4 * (4 * (4 * (4 * (C_chart ^ 8 * S₀) +
                C_chart ^ 4 * (2 * a₀ ^ 2 * C_chart ^ 4 * S₁ + 16 * C_chart ^ 5 * S₀))))) =
            1024 * (C_chart ^ 9 - C_chart ^ 8) * S₀ +
            (5120 * C_chart ^ 9 * (2 * a₀ ^ 2) * S₀) +
            5120 * C_chart ^ 9 * S₁ +
            256 * (20 * C_chart ^ 9 - C_chart ^ 8) * (2 * a₀ ^ 2) * S₁ by ring]
          have hnn : 0 ≤ C_chart ^ 9 := by positivity
          have h1 : 0 ≤ C_chart ^ 9 - C_chart ^ 8 := by linarith
          have h2 : 0 ≤ 20 * C_chart ^ 9 - C_chart ^ 8 := by linarith
          positivity
        linarith

lemma pderiv4_one_w1_mul_eq
    {H : Vec4 → ℝ} {z_base : Vec4} (hzb : z_base ∈ dilationBaseSlice4)
    (hHd : DifferentiableAt ℝ H z_base) :
    pderiv4 1 (fun w : Vec4 => w 1 * H w) z_base = H z_base + pderiv4 1 H z_base := by
  have hw1_d : DifferentiableAt ℝ (fun w : Vec4 => w 1) z_base :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).differentiableAt
  rw [pderiv4_mul_cl hw1_d hHd 1]
  have hp1 : pderiv4 1 (fun w : Vec4 => w 1) z_base = 1 := by
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) z_base (basisVec4 1) = 1
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).fderiv]
    simp [basisVec4, EuclideanSpace.single]
  rw [hp1, hzb.2.1, one_mul, one_mul]

/-! ### Part 4C-2: `S¹`-Projected `L²` Bound on Boosted Phase-Frame Covariant Derivatives `(∇ W_IK)_E` -/

private lemma vec3_tangent_decomp_sphereChart2
    {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (φ : ℝ) {u : Vec3}
    (horth : @inner ℝ Vec3 _ (sphereChart2 y φ) u = 0) :
    u = (@inner ℝ Vec3 _ (sphereMeridianVec3 y φ) u) • sphereMeridianVec3 y φ +
        (@inner ℝ Vec3 _ (sphereAzimuthVec3 φ) u) • sphereAzimuthVec3 φ := by
  have hcl : clampLat1 y = y := clampLat1_eq_of_mem hy
  have hs_nn : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hs_nn
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hqu : s * Real.cos φ * u 0 + s * Real.sin φ * u 1 + y * u 2 = 0 := by
    simpa only [vec3_inner_eq_sum, Fin.sum_univ_three, sphereChart2, mkVec3_zero, mkVec3_one,
      mkVec3_two, s] using horth
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, vec3_inner_eq_sum, Fin.sum_univ_three, sphereMeridianVec3, sphereAzimuthVec3,
      hcl, mkVec3_zero, mkVec3_one, mkVec3_two]
  · linear_combination
      (s * Real.cos φ) * hqu -
      (u 0 * Real.cos φ ^ 2 + u 1 * Real.sin φ * Real.cos φ) * hs_sq -
      u 0 * htrig
  · linear_combination
      (s * Real.sin φ) * hqu -
      (u 0 * Real.sin φ * Real.cos φ + u 1 * Real.sin φ ^ 2) * hs_sq -
      u 1 * htrig
  · linear_combination y * hqu - u 2 * hs_sq

private lemma abs_inner_sphereTangent_sphereGraphDu_le
    {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (φ : ℝ)
    (k : Fin 3) (σ_s : Bool) {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 ≤ 3 / 4) :
    (|@inner ℝ Vec3 _ (sphereMeridianVec3 y φ) (sphereGraphDu1 k σ_s ξ₁ ξ₂)| ≤ 3 ∧
     |@inner ℝ Vec3 _ (sphereAzimuthVec3 φ) (sphereGraphDu1 k σ_s ξ₁ ξ₂)| ≤ 3) ∧
    (|@inner ℝ Vec3 _ (sphereMeridianVec3 y φ) (sphereGraphDu2 k σ_s ξ₁ ξ₂)| ≤ 3 ∧
     |@inner ℝ Vec3 _ (sphereAzimuthVec3 φ) (sphereGraphDu2 k σ_s ξ₁ ξ₂)| ≤ 3) := by
  have hcl : clampLat1 y = y := clampLat1_eq_of_mem hy
  have hy_abs : |y| ≤ 1 := abs_le.mpr hy
  have hs_le1 : Real.sqrt (1 - y ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg y])
  have hem_le : ∀ i : Fin 3, |sphereMeridianVec3 y φ i| ≤ 1 := by
    intro i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sphereMeridianVec3, hcl,
        mkVec3_zero, mkVec3_one, mkVec3_two]
    · rw [abs_mul, abs_neg]
      calc |y| * |Real.cos φ| ≤ 1 * 1 :=
            mul_le_mul hy_abs (Real.abs_cos_le_one φ) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [abs_mul, abs_neg]
      calc |y| * |Real.sin φ| ≤ 1 * 1 :=
            mul_le_mul hy_abs (Real.abs_sin_le_one φ) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hea_le : ∀ i : Fin 3, |sphereAzimuthVec3 φ i| ≤ 1 := by
    intro i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sphereAzimuthVec3,
        mkVec3_zero, mkVec3_one, mkVec3_two]
    · rw [abs_neg]; exact Real.abs_sin_le_one φ
    · exact Real.abs_cos_le_one φ
    · norm_num
  have hsq_pos : 0 < Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2) :=
    Real.sqrt_pos.mpr (by linarith)
  have hsq_half : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hsgn_abs : |sphereGraphSign σ_s| = 1 :=
    (sq_eq_one_iff.mp (sphereGraphSign_sq σ_s)).elim
      (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  have hξ1_abs : |ξ₁| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg ξ₂, sq_nonneg (ξ₁ + 1)],
    by nlinarith [sq_nonneg ξ₂, sq_nonneg (ξ₁ - 1)]⟩
  have hξ2_abs : |ξ₂| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg ξ₁, sq_nonneg (ξ₂ + 1)],
    by nlinarith [sq_nonneg ξ₁, sq_nonneg (ξ₂ - 1)]⟩
  have hds1 : |-(sphereGraphSign σ_s * ξ₁ / Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2))| ≤ 2 := by
    rw [abs_neg, abs_div, abs_mul, hsgn_abs, one_mul, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
    linarith
  have hds2 : |-(sphereGraphSign σ_s * ξ₂ / Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2))| ≤ 2 := by
    rw [abs_neg, abs_div, abs_mul, hsgn_abs, one_mul, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
    linarith
  have hu1_sum : |sphereGraphDu1 k σ_s ξ₁ ξ₂ 0| + |sphereGraphDu1 k σ_s ξ₁ ξ₂ 1| +
      |sphereGraphDu1 k σ_s ξ₁ ξ₂ 2| ≤ 3 := by
    fin_cases k <;>
      simp only [sphereGraphDu1, mkVec3_zero, mkVec3_one, mkVec3_two, abs_one, abs_zero] <;>
      linarith
  have hu2_sum : |sphereGraphDu2 k σ_s ξ₁ ξ₂ 0| + |sphereGraphDu2 k σ_s ξ₁ ξ₂ 1| +
      |sphereGraphDu2 k σ_s ξ₁ ξ₂ 2| ≤ 3 := by
    fin_cases k <;>
      simp only [sphereGraphDu2, mkVec3_zero, mkVec3_one, mkVec3_two, abs_one, abs_zero] <;>
      linarith
  have hdot_le : ∀ {e u : Vec3}, (∀ i : Fin 3, |e i| ≤ 1) →
      |u 0| + |u 1| + |u 2| ≤ 3 → |@inner ℝ Vec3 _ e u| ≤ 3 := by
    intro e u he hu
    rw [vec3_inner_eq_sum, Fin.sum_univ_three]
    have t0 : |e 0 * u 0| ≤ |u 0| := by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right (he 0) (abs_nonneg _)
    have t1 : |e 1 * u 1| ≤ |u 1| := by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right (he 1) (abs_nonneg _)
    have t2 : |e 2 * u 2| ≤ |u 2| := by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right (he 2) (abs_nonneg _)
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith
  exact ⟨⟨hdot_le hem_le hu1_sum, hdot_le hea_le hu1_sum⟩,
    ⟨hdot_le hem_le hu2_sum, hdot_le hea_le hu2_sum⟩⟩

private lemma waveProfile_wt_sq_le_jet
    {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W_i : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (hb0 : b ≤ 0) (hΩ : C.Ω_rot ≠ 0)
    {t y : ℝ} (ht : t ≤ b) (hy : y ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ) :
    let C_dt := 1 + |C.Ω_rot| + C.K₀ + C.K_var
    (W_i.wt t y φ ψ) ^ 2 ≤
      (3 * (1 + C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 + C.K_var ^ 2)) *
        uncutoffVarWaveModeJet4D W_i t y φ ψ := by
  intro C_dt
  have ht0 : t ≤ 0 := le_trans ht hb0
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hexp_le1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht0
  have hexp_neg_ge1 : 1 ≤ Real.exp (-t) := by rw [Real.one_le_exp_iff]; linarith
  have hCσ_abs : |C.σ_side| = 1 := sq_eq_one_iff.mp C.hσ |>.elim
    (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  have hdr_abs : |varAxialDrift C t y| ≤ C_dt * Real.exp (-t) := by
    unfold varAxialDrift
    have hk := (C.bds_k t ht y hy_c).1
    calc |-C.σ_side * C.Ω_rot * Real.exp (-t) - C.k_var t y|
        ≤ |-C.σ_side * C.Ω_rot * Real.exp (-t)| + |C.k_var t y| := abs_sub _ _
      _ = |C.Ω_rot| * Real.exp (-t) + |C.k_var t y| := by
          rw [abs_mul, abs_mul, abs_neg, hCσ_abs, one_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ |C.Ω_rot| * Real.exp (-t) + C.K₀ * Real.exp (-t) := by
          refine add_le_add le_rfl ?_
          calc |C.k_var t y| ≤ C.K₀ * 1 := by linarith
            _ ≤ C.K₀ * Real.exp (-t) :=
              mul_le_mul_of_nonneg_left hexp_neg_ge1 (by linarith [C.hK₀])
      _ ≤ C_dt * Real.exp (-t) := by
          have hsub : |C.Ω_rot| + C.K₀ ≤ C_dt := by dsimp only [C_dt]; linarith [C.hKv]
          calc |C.Ω_rot| * Real.exp (-t) + C.K₀ * Real.exp (-t)
              = (|C.Ω_rot| + C.K₀) * Real.exp (-t) := by ring
            _ ≤ C_dt * Real.exp (-t) :=
                mul_le_mul_of_nonneg_right hsub (Real.exp_pos (-t)).le
  have hcty_abs : |Real.sqrt (1 - y ^ 2) * C.cty t y| ≤ C.K_var := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs_le1 : Real.sqrt (1 - y ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg y])
    have hcty_b := (C.bds_cty t ht y hy_c).1
    calc Real.sqrt (1 - y ^ 2) * |C.cty t y|
        ≤ 1 * (C.K_var * Real.exp t) :=
          mul_le_mul hs_le1 hcty_b (abs_nonneg _) zero_le_one
      _ = C.K_var * Real.exp t := one_mul _
      _ ≤ C.K_var * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by linarith [C.hKv])
      _ = C.K_var := mul_one _
  have hwt_eq : W_i.wt t y φ ψ =
      uncutoffVarWaveDt4D W_i t y φ ψ -
        varAxialDrift C t y * W_i.ws t y φ ψ -
        (Real.sqrt (1 - y ^ 2) * C.cty t y) * W_i.wy_norm t y φ ψ := by
    unfold uncutoffVarWaveDt4D; ring
  have hsq3 : ∀ a b c : ℝ, (a - b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
    nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b - c)]
  have hb2 : (varAxialDrift C t y * W_i.ws t y φ ψ) ^ 2 ≤
      (C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2) *
        (C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2) := by
    have h1 : |varAxialDrift C t y * W_i.ws t y φ ψ| ≤
        C_dt * (Real.exp (-t) * |W_i.ws t y φ ψ|) := by
      rw [abs_mul]
      calc |varAxialDrift C t y| * |W_i.ws t y φ ψ|
          ≤ (C_dt * Real.exp (-t)) * |W_i.ws t y φ ψ| :=
            mul_le_mul_of_nonneg_right hdr_abs (abs_nonneg _)
        _ = C_dt * (Real.exp (-t) * |W_i.ws t y φ ψ|) := by ring
    have h2 : (varAxialDrift C t y * W_i.ws t y φ ψ) ^ 2 ≤
        C_dt ^ 2 * (Real.exp (-t)) ^ 2 * (W_i.ws t y φ ψ) ^ 2 := by
      have hs := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hs
      calc (varAxialDrift C t y * W_i.ws t y φ ψ) ^ 2
          ≤ (C_dt * (Real.exp (-t) * |W_i.ws t y φ ψ|)) ^ 2 := hs
        _ = C_dt ^ 2 * (Real.exp (-t)) ^ 2 * (W_i.ws t y φ ψ) ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs]; ring
    have hexp2 : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hid : (C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2) *
        (C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2) =
        C_dt ^ 2 * (Real.exp (-t)) ^ 2 * (W_i.ws t y φ ψ) ^ 2 := by
      rw [hexp2]; field_simp [hΩ]
    rwa [hid]
  have hc2 : ((Real.sqrt (1 - y ^ 2) * C.cty t y) * W_i.wy_norm t y φ ψ) ^ 2 ≤
      C.K_var ^ 2 * (W_i.wy_norm t y φ ψ) ^ 2 := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcty_abs 2
  unfold uncutoffVarWaveModeJet4D
  have hw0_nn : 0 ≤ (W_i.w t y φ ψ) ^ 2 := sq_nonneg _
  have hdt_nn : 0 ≤ (uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 := sq_nonneg _
  have hws_nn : 0 ≤ C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 := by positivity
  have hwy_nn : 0 ≤ (W_i.wy_norm t y φ ψ) ^ 2 := sq_nonneg _
  have hwp_nn : 0 ≤ (W_i.wp_norm t y φ ψ) ^ 2 := sq_nonneg _
  have hcoef1 : 0 ≤ C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 := by positivity
  have hcoef2 : 0 ≤ C.K_var ^ 2 := sq_nonneg _
  rw [hwt_eq]
  calc (uncutoffVarWaveDt4D W_i t y φ ψ -
          varAxialDrift C t y * W_i.ws t y φ ψ -
          Real.sqrt (1 - y ^ 2) * C.cty t y * W_i.wy_norm t y φ ψ) ^ 2
      ≤ 3 * ((uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
          (varAxialDrift C t y * W_i.ws t y φ ψ) ^ 2 +
          (Real.sqrt (1 - y ^ 2) * C.cty t y * W_i.wy_norm t y φ ψ) ^ 2) := hsq3 _ _ _
    _ ≤ 3 * ((uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
          (C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2) *
            (C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2) +
          C.K_var ^ 2 * (W_i.wy_norm t y φ ψ) ^ 2) := by linarith
    _ ≤ (3 * (1 + C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 + C.K_var ^ 2)) *
          ((W_i.w t y φ ψ) ^ 2 + (uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
            C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 +
            (W_i.wy_norm t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2) := by
        have hdiff : 0 ≤ (3 * (1 + C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 + C.K_var ^ 2)) *
              ((W_i.w t y φ ψ) ^ 2 + (uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
                C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 +
                (W_i.wy_norm t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2) -
            3 * ((uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
              (C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2) *
                (C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2) +
              C.K_var ^ 2 * (W_i.wy_norm t y φ ψ) ^ 2) := by
          have hid2 : (3 * (1 + C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 + C.K_var ^ 2)) *
                ((W_i.w t y φ ψ) ^ 2 + (uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
                  C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 +
                  (W_i.wy_norm t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2) -
              3 * ((uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
                (C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2) *
                  (C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2) +
                C.K_var ^ 2 * (W_i.wy_norm t y φ ψ) ^ 2) =
            3 * (1 + C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 + C.K_var ^ 2) *
              ((W_i.w t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2) +
            3 * (C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 + C.K_var ^ 2) *
              (uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
            3 * (1 + C.K_var ^ 2) *
              (C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2) +
            3 * (1 + C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2) *
              (W_i.wy_norm t y φ ψ) ^ 2 := by ring
          rw [hid2]
          positivity
        linarith

noncomputable def dilationWaveCurve4
    (t ψ Ω_rot r_star : ℝ) (k : Fin 3) (σ_s : Bool) (w : Vec4) : DomVec3Phase :=
  (t + Real.log (w 1), sphereGraphChart k σ_s (w 2) (w 3), ψ - Ω_rot * r_star⁻¹ * w 0)

lemma contDiffOn_dilationWaveCurve4_and_maps
    {b b_ext t : ℝ} (ht : t ≤ b) (hb_ext : b + 1 / 2 < b_ext)
    (ψ Ω_rot r_star : ℝ) (k : Fin 3) (σ_s : Bool) :
    ContDiffOn ℝ (⊤ : ℕ∞) (dilationWaveCurve4 t ψ Ω_rot r_star k σ_s) dilationBox4 ∧
    MapsTo (dilationWaveCurve4 t ψ Ω_rot r_star k σ_s) dilationBox4
      (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))) := by
  have hw1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 1) dilationBox4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffOn
  have hw0_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 0) dilationBox4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn
  have hlog_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => Real.log (w 1)) dilationBox4 :=
    Real.contDiffOn_log.comp hw1_sm fun w hw => by
      change w 1 ≠ 0; linarith [hw.2.1.1]
  refine ⟨(contDiffOn_const.add hlog_sm).prodMk
    ((contDiffOn_sphereGraph_on_box k σ_s).1.prodMk
      (contDiffOn_const.sub (contDiffOn_const.mul hw0_sm))), ?_⟩
  intro w hw
  have hw1_pos : 0 < w 1 := by linarith [hw.2.1.1]
  have hlog_lt : Real.log (w 1) < 1 / 2 :=
    lt_of_le_of_lt (Real.log_le_sub_one_of_pos hw1_pos) (by linarith [hw.2.1.2])
  refine ⟨?_,
    unitSphere2_subset_openSphereShell3
      (sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hw.2.2])),
    trivial⟩
  change t + Real.log (w 1) < b_ext
  linarith

lemma pderiv4_waveProfile_on_dilationBaseSlice_sq_le
    {b b_ext : ℝ} (hb0 : b ≤ 0) (hb_ext : b + 1 / 2 < b_ext)
    (C : VarCoeffSphereWaveCoeffs b) (hΩ : C.Ω_rot ≠ 0)
    (F : ℝ → Vec3 → ℝ → ℝ) {q_diff : ℝ → ℝ → ℝ}
    (hwp_decomp : ∀ t y : ℝ, C.wp t y = C.ayy t y + (1 - y ^ 2) * q_diff t y)
    (hqdiff_cont : Continuous (Function.uncurry q_diff))
    (hC2 : ContDiffOn ℝ 2 (fun p : DomVec3Phase => F p.1 p.2.1 p.2.2)
      (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    (h_per_s : ∀ t < b_ext, ∀ q ∈ openSphereShell3, ∀ ψ : ℝ, F t q (ψ + 2 * Real.pi) = F t q ψ)
    (h_zero_mean_s : ∀ t ≤ b, ∀ q ∈ unitSphere2,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), F t q ψ) = 0)
    {t y : ℝ} (ht : t ≤ b) (hy : y ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ)
    (k : Fin 3) (σ_s : Bool) {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 ≤ 3 / 4)
    (hq_eq : sphereGraphChart k σ_s ξ₁ ξ₂ = sphereChart2 y φ) :
    let z_base := mkVec4 0 1 ξ₁ ξ₂
    let r_star := C.σ_side * Real.exp t
    let γ := dilationWaveCurve4 t ψ C.Ω_rot r_star k σ_s
    let G : DomVec3Phase → ℝ := fun p => F p.1 p.2.1 p.2.2
    let W_i := mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C F hb_ext
      isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
      hwp_decomp hqdiff_cont hC2 h_per_s h_zero_mean_s
    let C_dt := 1 + |C.Ω_rot| + C.K₀ + C.K_var
    let K_jet := 18 + 3 * (1 + C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 + C.K_var ^ 2)
    DifferentiableAt ℝ (G ∘ γ) z_base ∧
    ∀ c_pb : Fin 4,
      (pderiv4 c_pb (G ∘ γ) z_base) ^ 2 ≤ K_jet * uncutoffVarWaveModeJet4D W_i t y φ ψ := by
  intro z_base r_star γ G W_i C_dt K_jet
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hzb_slice : z_base ∈ dilationBaseSlice4 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [z_base, mkVec4, hξ]
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb_slice
  rcases contDiffOn_dilationWaveCurve4_and_maps ht hb_ext ψ C.Ω_rot r_star k σ_s with
    ⟨hγ_sm, hγ_maps⟩
  let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  have hOpenDom : IsOpen Dom := isOpen_Iio.prod (isOpen_openSphereShell3.prod isOpen_univ)
  have hγ_zb : γ z_base = (t, sphereChart2 y φ, ψ) := by
    dsimp [γ, dilationWaveCurve4, z_base]
    simp [hq_eq]
  have hp0_dom : (t, sphereChart2 y φ, ψ) ∈ Dom := by
    rw [← hγ_zb]; exact hγ_maps hzb_box
  have hGd : DifferentiableAt ℝ G (t, sphereChart2 y φ, ψ) :=
    (hC2.contDiffAt (hOpenDom.mem_nhds hp0_dom)).differentiableAt (by norm_num)
  have hcomp_C2 : ContDiffOn ℝ 2 (G ∘ γ) dilationBox4 :=
    hC2.comp (hγ_sm.of_le (by simp)) hγ_maps
  have hcomp_d : DifferentiableAt ℝ (G ∘ γ) z_base :=
    (hcomp_C2.contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by norm_num)
  have hW_on := (mkUncutoffVarWaveProfile4D_of_C2Vec3Phase_on_collar C F hb_ext
    isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
    hwp_decomp hqdiff_cont hC2 h_per_s h_zero_mean_s ht).1 hy_c φ ψ
  have hjet_nn : 0 ≤ uncutoffVarWaveModeJet4D W_i t y φ ψ := by
    unfold uncutoffVarWaveModeJet4D; positivity
  have hpair3 : ∀ {f1 : ℝ → ℝ} {f2 : ℝ → Vec3} {f3 : ℝ → ℝ} {d1 : ℝ} {d2 : Vec3} {d3 : ℝ},
      HasDerivAt f1 d1 0 → HasDerivAt f2 d2 0 → HasDerivAt f3 d3 0 →
      HasDerivAt (fun s => (f1 s, f2 s, f3 s)) (d1, d2, d3) 0 := by
    intro f1 f2 f3 d1 d2 d3 h1 h2 h3
    have hp := (h1.hasFDerivAt.prodMk (h2.hasFDerivAt.prodMk h3.hasFDerivAt)).hasDerivAt
    have heq : (((ContinuousLinearMap.toSpanSingleton ℝ d1).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ d2).prod
          (ContinuousLinearMap.toSpanSingleton ℝ d3))) 1) = (d1, d2, d3) := by
      ext <;> simp
    rwa [heq] at hp
  have hpderiv_via_line : ∀ (c_pb : Fin 4) (v : DomVec3Phase),
      HasDerivAt (fun s : ℝ => γ (z_base + s • basisVec4 c_pb)) v 0 →
      pderiv4 c_pb (G ∘ γ) z_base = fderiv ℝ G (t, sphereChart2 y φ, ψ) v := by
    intro c_pb v hv
    have hz0 : z_base + (0 : ℝ) • basisVec4 c_pb = z_base := by simp
    have hline : HasDerivAt (fun s : ℝ => z_base + s • basisVec4 c_pb) (basisVec4 c_pb) 0 := by
      have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 c_pb)).const_add z_base
      rwa [one_smul] at h0
    have hf1 : HasFDerivAt (G ∘ γ) (fderiv ℝ (G ∘ γ) z_base) (z_base + (0 : ℝ) • basisVec4 c_pb) := by
      rw [hz0]; exact hcomp_d.hasFDerivAt
    have hd1 : HasDerivAt ((G ∘ γ) ∘ fun s : ℝ => z_base + s • basisVec4 c_pb)
        (pderiv4 c_pb (G ∘ γ) z_base) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf1 hline
    have hf2 : HasFDerivAt G (fderiv ℝ G (t, sphereChart2 y φ, ψ))
        (γ (z_base + (0 : ℝ) • basisVec4 c_pb)) := by
      rw [hz0, hγ_zb]; exact hGd.hasFDerivAt
    have hd2 : HasDerivAt (G ∘ fun s : ℝ => γ (z_base + s • basisVec4 c_pb))
        (fderiv ℝ G (t, sphereChart2 y φ, ψ) v) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf2 hv
    exact hd1.unique hd2
  have hK1 : 1 ≤ K_jet := by
    dsimp [K_jet]; linarith [sq_nonneg (C_dt * C.Ω_rot⁻¹), sq_nonneg C.K_var]
  have hK18 : 18 ≤ K_jet := by
    dsimp [K_jet]; linarith [sq_nonneg (C_dt * C.Ω_rot⁻¹), sq_nonneg C.K_var]
  refine ⟨hcomp_d, fun c_pb => ?_⟩
  fin_cases c_pb <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hv0 : HasDerivAt (fun s : ℝ => γ (z_base + s • basisVec4 0))
        ((-(C.Ω_rot * r_star⁻¹)) • ((0 : ℝ), (0 : Vec3), (1 : ℝ))) 0 := by
      have hfn : (fun s : ℝ => γ (z_base + s • basisVec4 0)) =
          fun s : ℝ => (t, sphereChart2 y φ, ψ - C.Ω_rot * r_star⁻¹ * s) := by
        ext s <;> simp [γ, dilationWaveCurve4, z_base, mkVec4, basisVec4,
          EuclideanSpace.single, hq_eq]
      rw [hfn]
      have h3 : HasDerivAt (fun s : ℝ => ψ - C.Ω_rot * r_star⁻¹ * s)
          (-(C.Ω_rot * r_star⁻¹)) 0 := by
        have h0 := (hasDerivAt_const (0 : ℝ) ψ).sub
          ((hasDerivAt_id (0 : ℝ)).const_mul (C.Ω_rot * r_star⁻¹))
        have heq3 : (0 : ℝ) - C.Ω_rot * r_star⁻¹ * 1 = -(C.Ω_rot * r_star⁻¹) := by ring
        rwa [heq3] at h0
      have hp := hpair3 (hasDerivAt_const (0 : ℝ) t)
        (hasDerivAt_const (0 : ℝ) (sphereChart2 y φ)) h3
      have heq_v0 : ((0 : ℝ), (0 : Vec3), -(C.Ω_rot * r_star⁻¹)) =
          (-(C.Ω_rot * r_star⁻¹)) • ((0 : ℝ), (0 : Vec3), (1 : ℝ)) := by
        ext <;> simp
      rwa [heq_v0] at hp
    rw [hpderiv_via_line 0 _ hv0, map_smul, smul_eq_mul, ← hW_on.2.2.1]
    have hCσ_sq : C.σ_side ^ 2 = 1 := C.hσ
    have hCσ_ne : C.σ_side ≠ 0 := by intro h0; rw [h0] at hCσ_sq; norm_num at hCσ_sq
    have hsq0 : (-(C.Ω_rot * r_star⁻¹) * W_i.ws t y φ ψ) ^ 2 =
        C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 := by
      dsimp [r_star]
      have hexp2 : Real.exp (-2 * t) = (Real.exp t)⁻¹ ^ 2 := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
      have hσi2 : (C.σ_side⁻¹) ^ 2 = 1 := by field_simp [hCσ_ne]; linarith
      rw [mul_inv, hexp2]
      calc (-(C.Ω_rot * (C.σ_side⁻¹ * (Real.exp t)⁻¹)) * W_i.ws t y φ ψ) ^ 2
          = (C.σ_side⁻¹) ^ 2 * (C.Ω_rot ^ 2 * (Real.exp t)⁻¹ ^ 2 * (W_i.ws t y φ ψ) ^ 2) := by ring
        _ = C.Ω_rot ^ 2 * (Real.exp t)⁻¹ ^ 2 * (W_i.ws t y φ ψ) ^ 2 := by rw [hσi2, one_mul]
    rw [hsq0]
    have hle1 : C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 ≤
        1 * uncutoffVarWaveModeJet4D W_i t y φ ψ := by
      unfold uncutoffVarWaveModeJet4D
      linarith [sq_nonneg (W_i.w t y φ ψ), sq_nonneg (uncutoffVarWaveDt4D W_i t y φ ψ),
        sq_nonneg (W_i.wy_norm t y φ ψ), sq_nonneg (W_i.wp_norm t y φ ψ)]
    exact hle1.trans (mul_le_mul_of_nonneg_right hK1 hjet_nn)
  · have hv1 : HasDerivAt (fun s : ℝ => γ (z_base + s • basisVec4 1))
        ((1 : ℝ), (0 : Vec3), (0 : ℝ)) 0 := by
      have hfn : (fun s : ℝ => γ (z_base + s • basisVec4 1)) =
          fun s : ℝ => (t + Real.log (1 + s), sphereChart2 y φ, ψ) := by
        ext s <;> simp [γ, dilationWaveCurve4, z_base, mkVec4, basisVec4,
          EuclideanSpace.single, hq_eq]
      rw [hfn]
      have h1 : HasDerivAt (fun s : ℝ => t + Real.log (1 + s)) 1 0 := by
        have hl : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
        have hlg0 : HasDerivAt Real.log (((1 : ℝ) + 0)⁻¹) ((1 : ℝ) + 0) :=
          Real.hasDerivAt_log (by norm_num)
        have hlg : HasDerivAt (fun s : ℝ => Real.log ((1 : ℝ) + s)) (((1 : ℝ) + 0)⁻¹ * 1) 0 :=
          hlg0.comp (0 : ℝ) hl
        have hlg' := hlg.const_add t
        have heq1 : ((1 : ℝ) + 0)⁻¹ * 1 = 1 := by norm_num
        rwa [heq1] at hlg'
      exact hpair3 h1 (hasDerivAt_const (0 : ℝ) (sphereChart2 y φ)) (hasDerivAt_const (0 : ℝ) ψ)
    rw [hpderiv_via_line 1 _ hv1, ← hW_on.2.1]
    refine (waveProfile_wt_sq_le_jet W_i hb0 hΩ ht hy φ ψ).trans
      (mul_le_mul_of_nonneg_right ?_ hjet_nn)
    dsimp [K_jet, C_dt]; linarith
  · have hv2 : HasDerivAt (fun s : ℝ => γ (z_base + s • basisVec4 2))
        ((0 : ℝ), sphereGraphDu1 k σ_s ξ₁ ξ₂, (0 : ℝ)) 0 := by
      have hfn : (fun s : ℝ => γ (z_base + s • basisVec4 2)) =
          fun s : ℝ => (t, sphereGraphChart k σ_s (ξ₁ + s) ξ₂, ψ) := by
        ext s <;> simp [γ, dilationWaveCurve4, z_base, mkVec4, basisVec4,
          EuclideanSpace.single]
      rw [hfn]
      have hc : HasDerivAt (fun s : ℝ => sphereGraphChart k σ_s (ξ₁ + s) ξ₂)
          (sphereGraphDu1 k σ_s ξ₁ ξ₂) 0 := by
        have hlin : HasDerivAt (fun s : ℝ => ξ₁ + s) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).const_add ξ₁
        have h0 : HasDerivAt (fun u : ℝ => sphereGraphChart k σ_s u ξ₂)
            (sphereGraphDu1 k σ_s ξ₁ ξ₂) (ξ₁ + 0) := by
          rw [add_zero]; exact (hasDerivAt_sphereGraphChart k σ_s (by linarith)).1
        have hc0 := h0.scomp (0 : ℝ) hlin
        rwa [one_smul] at hc0
      exact hpair3 (hasDerivAt_const (0 : ℝ) t) hc (hasDerivAt_const (0 : ℝ) ψ)
    rw [hpderiv_via_line 2 _ hv2]
    have horth1 : @inner ℝ Vec3 _ (sphereChart2 y φ) (sphereGraphDu1 k σ_s ξ₁ ξ₂) = 0 := by
      rw [← hq_eq]; exact (sphereGraphChart_orth_and_area k σ_s (by linarith)).1
    have hdec := vec3_tangent_decomp_sphereChart2 hy_c φ horth1
    set c_m := @inner ℝ Vec3 _ (sphereMeridianVec3 y φ) (sphereGraphDu1 k σ_s ξ₁ ξ₂)
    set c_a := @inner ℝ Vec3 _ (sphereAzimuthVec3 φ) (sphereGraphDu1 k σ_s ξ₁ ξ₂)
    have hv_dec : ((0 : ℝ), sphereGraphDu1 k σ_s ξ₁ ξ₂, (0 : ℝ)) =
        c_m • ((0 : ℝ), sphereMeridianVec3 y φ, (0 : ℝ)) +
        c_a • ((0 : ℝ), sphereAzimuthVec3 φ, (0 : ℝ)) := by
      rw [hdec]; ext <;> simp [c_m, c_a]
    rw [hv_dec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← hW_on.2.2.2.1, ← hW_on.2.2.2.2]
    rcases (abs_inner_sphereTangent_sphereGraphDu_le hy_c φ k σ_s hξ).1 with ⟨hcm, hca⟩
    have hcm2 : c_m ^ 2 ≤ 9 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hcm 2).trans (by norm_num)
    have hca2 : c_a ^ 2 ≤ 9 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hca 2).trans (by norm_num)
    have hsq2 : (c_m * W_i.wy_norm t y φ ψ + c_a * W_i.wp_norm t y φ ψ) ^ 2 ≤
        18 * ((W_i.wy_norm t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2) := by
      calc (c_m * W_i.wy_norm t y φ ψ + c_a * W_i.wp_norm t y φ ψ) ^ 2
          ≤ 2 * ((c_m * W_i.wy_norm t y φ ψ) ^ 2 + (c_a * W_i.wp_norm t y φ ψ) ^ 2) := by
            nlinarith [sq_nonneg (c_m * W_i.wy_norm t y φ ψ - c_a * W_i.wp_norm t y φ ψ)]
        _ = 2 * (c_m ^ 2 * (W_i.wy_norm t y φ ψ) ^ 2 + c_a ^ 2 * (W_i.wp_norm t y φ ψ) ^ 2) := by
            ring
        _ ≤ 18 * ((W_i.wy_norm t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2) := by
            nlinarith [mul_le_mul_of_nonneg_right hcm2 (sq_nonneg (W_i.wy_norm t y φ ψ)),
              mul_le_mul_of_nonneg_right hca2 (sq_nonneg (W_i.wp_norm t y φ ψ))]
    refine hsq2.trans ((mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hK18 hjet_nn))
    unfold uncutoffVarWaveModeJet4D
    have hws_nn : 0 ≤ C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 := by positivity
    linarith [sq_nonneg (W_i.w t y φ ψ), sq_nonneg (uncutoffVarWaveDt4D W_i t y φ ψ)]
  · have hv3 : HasDerivAt (fun s : ℝ => γ (z_base + s • basisVec4 3))
        ((0 : ℝ), sphereGraphDu2 k σ_s ξ₁ ξ₂, (0 : ℝ)) 0 := by
      have hfn : (fun s : ℝ => γ (z_base + s • basisVec4 3)) =
          fun s : ℝ => (t, sphereGraphChart k σ_s ξ₁ (ξ₂ + s), ψ) := by
        ext s <;> simp [γ, dilationWaveCurve4, z_base, mkVec4, basisVec4,
          EuclideanSpace.single]
      rw [hfn]
      have hc : HasDerivAt (fun s : ℝ => sphereGraphChart k σ_s ξ₁ (ξ₂ + s))
          (sphereGraphDu2 k σ_s ξ₁ ξ₂) 0 := by
        have hlin : HasDerivAt (fun s : ℝ => ξ₂ + s) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).const_add ξ₂
        have h0 : HasDerivAt (fun u : ℝ => sphereGraphChart k σ_s ξ₁ u)
            (sphereGraphDu2 k σ_s ξ₁ ξ₂) (ξ₂ + 0) := by
          rw [add_zero]; exact (hasDerivAt_sphereGraphChart k σ_s (by linarith)).2
        have hc0 := h0.scomp (0 : ℝ) hlin
        rwa [one_smul] at hc0
      exact hpair3 (hasDerivAt_const (0 : ℝ) t) hc (hasDerivAt_const (0 : ℝ) ψ)
    rw [hpderiv_via_line 3 _ hv3]
    have horth2 : @inner ℝ Vec3 _ (sphereChart2 y φ) (sphereGraphDu2 k σ_s ξ₁ ξ₂) = 0 := by
      rw [← hq_eq]; exact (sphereGraphChart_orth_and_area k σ_s (by linarith)).2.1
    have hdec := vec3_tangent_decomp_sphereChart2 hy_c φ horth2
    set c_m := @inner ℝ Vec3 _ (sphereMeridianVec3 y φ) (sphereGraphDu2 k σ_s ξ₁ ξ₂)
    set c_a := @inner ℝ Vec3 _ (sphereAzimuthVec3 φ) (sphereGraphDu2 k σ_s ξ₁ ξ₂)
    have hv_dec : ((0 : ℝ), sphereGraphDu2 k σ_s ξ₁ ξ₂, (0 : ℝ)) =
        c_m • ((0 : ℝ), sphereMeridianVec3 y φ, (0 : ℝ)) +
        c_a • ((0 : ℝ), sphereAzimuthVec3 φ, (0 : ℝ)) := by
      rw [hdec]; ext <;> simp [c_m, c_a]
    rw [hv_dec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← hW_on.2.2.2.1, ← hW_on.2.2.2.2]
    rcases (abs_inner_sphereTangent_sphereGraphDu_le hy_c φ k σ_s hξ).2 with ⟨hcm, hca⟩
    have hcm2 : c_m ^ 2 ≤ 9 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hcm 2).trans (by norm_num)
    have hca2 : c_a ^ 2 ≤ 9 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hca 2).trans (by norm_num)
    have hsq2 : (c_m * W_i.wy_norm t y φ ψ + c_a * W_i.wp_norm t y φ ψ) ^ 2 ≤
        18 * ((W_i.wy_norm t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2) := by
      calc (c_m * W_i.wy_norm t y φ ψ + c_a * W_i.wp_norm t y φ ψ) ^ 2
          ≤ 2 * ((c_m * W_i.wy_norm t y φ ψ) ^ 2 + (c_a * W_i.wp_norm t y φ ψ) ^ 2) := by
            nlinarith [sq_nonneg (c_m * W_i.wy_norm t y φ ψ - c_a * W_i.wp_norm t y φ ψ)]
        _ = 2 * (c_m ^ 2 * (W_i.wy_norm t y φ ψ) ^ 2 + c_a ^ 2 * (W_i.wp_norm t y φ ψ) ^ 2) := by
            ring
        _ ≤ 18 * ((W_i.wy_norm t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2) := by
            nlinarith [mul_le_mul_of_nonneg_right hcm2 (sq_nonneg (W_i.wy_norm t y φ ψ)),
              mul_le_mul_of_nonneg_right hca2 (sq_nonneg (W_i.wp_norm t y φ ψ))]
    refine hsq2.trans ((mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hK18 hjet_nn))
    unfold uncutoffVarWaveModeJet4D
    have hws_nn : 0 ≤ C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 := by positivity
    linarith [sq_nonneg (W_i.w t y φ ψ), sq_nonneg (uncutoffVarWaveDt4D W_i t y φ ψ)]

lemma pderiv4_sub_cl {f₁ f₂ : Vec4 → ℝ} {z : Vec4}
    (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z) (c : Fin 4) :
    pderiv4 c (fun w => f₁ w - f₂ w) z = pderiv4 c f₁ z - pderiv4 c f₂ z :=
  pderiv4_sub hf₁ hf₂ c

private lemma pderiv4_adapterPullback13_endomorphAct_le
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g : Sym2Field4} {a₀ C_chart : ℝ}
    (ha₀ : 0 < a₀) (hCc : 1 ≤ C_chart)
    (k : Fin 3) (σ_s : Bool) {Ξ : Vec4 → Vec4}
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {z_base : Vec4} (hzb : z_base ∈ dilationBaseSlice4)
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} (hE_mul : E * Ei = 1)
    (hJ_zb : jacobianMat4 Ξ z_base = E * sphereGraphAdapterMat4 a₀ k σ_s z_base)
    (c_pb : Fin 4)
    (hD_bd : ∀ a b : Fin 4,
      |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
      |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
      |pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
      |pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart)
    (hΓ_bd : ∀ s a b : Fin 4,
      |christoffel4 (pullbackSym2_4 Ξ g) z_base s a b| ≤ C_chart)
    (hRpb_bd : ∀ s r m n : Fin 4,
      |riemann4 (pullbackSym2_4 Ξ g) z_base s r m n| ≤ C_chart)
    (hdRpb_bd : ∀ s r m n : Fin 4,
      |covDeriv13_4 (pullbackSym2_4 Ξ g) (riemann4 (pullbackSym2_4 Ξ g))
        z_base c_pb s r m n| ≤ C_chart)
    {B : Vec4 → Fin 4 → Fin 4 → ℝ}
    (hB : ∀ σ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => B z σ ν) U)
    (A' B' C' F' : Fin 4) :
    |pderiv4 c_pb
      (adapterPullback13 a₀ k σ_s Ξ (endomorphAct13_4 B (riemann4 g)) A' B' C' F') z_base| ≤
    (131072 * C_chart ^ 8) *
      ((∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei (B (Ξ z_base)) P Q|) +
       (∑ P : Fin 4, ∑ C_i : Fin 4, ∑ Q : Fin 4,
         |tensorFrame12 E Ei (fun σ α ν => covDeriv11_4 g B (Ξ z_base) α σ ν) P C_i Q|)) := by
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hCc_nn : 0 ≤ C_chart := by linarith
  have hJi_zb : (jacobianMat4 Ξ z_base)⁻¹ =
      (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ * Ei := by
    rw [hJ_zb, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hE_mul]
  rcases (⟨_, rfl⟩ : ∃ S₀, S₀ =
    ∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei (B (Ξ z_base)) P Q|) with ⟨S₀, hS₀_def⟩
  rcases (⟨_, rfl⟩ : ∃ S₁, S₁ =
    ∑ P : Fin 4, ∑ C_i : Fin 4, ∑ Q : Fin 4,
      |tensorFrame12 E Ei (fun σ α ν => covDeriv11_4 g B (Ξ z_base) α σ ν) P C_i Q|) with
    ⟨S₁, hS₁_def⟩
  rw [← hS₀_def, ← hS₁_def]
  have hS0_nn : 0 ≤ S₀ := by
    rw [hS₀_def]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS1_nn : 0 ≤ S₁ := by
    rw [hS₁_def]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBpb_le : ∀ s l : Fin 4, |pullbackTensor11 Ξ B z_base s l| ≤ C_chart ^ 2 * S₀ := by
    intro s l
    have h1 : pullbackTensor11 Ξ B z_base s l =
        tensorFrame11 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
          (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹
          (fun P Q => tensorFrame11 E Ei (B (Ξ z_base)) P Q) s l := by
      unfold pullbackTensor11; rw [hJi_zb, hJ_zb, tensorFrame11_mul_eq]
    rw [h1, hS₀_def]
    exact abs_tensorFrame11_le_sum hCc_nn (fun a c => (hD_bd a c).1)
      (fun a c => (hD_bd a c).2.1) _ s l
  have hcovB_le : ∀ s l : Fin 4,
      |covDeriv11_4 (pullbackSym2_4 Ξ g) (pullbackTensor11 Ξ B) z_base c_pb s l| ≤
        C_chart ^ 3 * S₁ := by
    intro s l
    have hpb : covDeriv11_4 (pullbackSym2_4 Ξ g) (pullbackTensor11 Ξ B) z_base c_pb s l =
        ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 Ξ z_base α c_pb * (jacobianMat4 Ξ z_base)⁻¹ s σ *
            covDeriv11_4 g B (Ξ z_base) α σ ν * jacobianMat4 Ξ z_base ν l :=
      covDeriv11_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg hSymm hdet_g hB hzb_box (hJ_det z_base hzb_box) c_pb s l
    have hrew : (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
        jacobianMat4 Ξ z_base α c_pb * (jacobianMat4 Ξ z_base)⁻¹ s σ *
          covDeriv11_4 g B (Ξ z_base) α σ ν * jacobianMat4 Ξ z_base ν l) =
        tensorFrame12 (jacobianMat4 Ξ z_base) (jacobianMat4 Ξ z_base)⁻¹
          (fun σ α ν => covDeriv11_4 g B (Ξ z_base) α σ ν) s c_pb l := by
      unfold tensorFrame12
      rw [Finset.sum_comm]
      exact contractCongr3 fun σ α ν => by ring
    rw [hpb, hrew, hJi_zb, hJ_zb, tensorFrame12_mul_eq, hS₁_def]
    exact abs_tensorFrame12_le_sum hCc_nn (fun i j => (hD_bd i j).1)
      (fun i j => (hD_bd i j).2.1) _ s c_pb l
  have hpd_Bpb : ∀ s l : Fin 4,
      |pderiv4 c_pb (fun w => pullbackTensor11 Ξ B w s l) z_base| ≤
        C_chart ^ 3 * S₁ + 8 * C_chart ^ 3 * S₀ := by
    intro s l
    have hdef : pderiv4 c_pb (fun w => pullbackTensor11 Ξ B w s l) z_base =
        covDeriv11_4 (pullbackSym2_4 Ξ g) (pullbackTensor11 Ξ B) z_base c_pb s l -
          (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base s c_pb lam *
            pullbackTensor11 Ξ B z_base lam l) +
          (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base lam c_pb l *
            pullbackTensor11 Ξ B z_base s lam) := by
      unfold covDeriv11_4; ring
    have heq_c : C_chart * (C_chart ^ 2 * S₀) = C_chart ^ 3 * S₀ := by ring
    have hs1 : |∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base s c_pb lam *
        pullbackTensor11 Ξ B z_base lam l| ≤ 4 * (C_chart ^ 3 * S₀) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 3 * S₀) fun lam _ => ?_).trans
        (by simp)
      rw [abs_mul]
      have p := mul_le_mul (hΓ_bd s c_pb lam) (hBpb_le lam l) (abs_nonneg _) hCc_nn
      rwa [heq_c] at p
    have hs2 : |∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base lam c_pb l *
        pullbackTensor11 Ξ B z_base s lam| ≤ 4 * (C_chart ^ 3 * S₀) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 3 * S₀) fun lam _ => ?_).trans
        (by simp)
      rw [abs_mul]
      have p := mul_le_mul (hΓ_bd lam c_pb l) (hBpb_le s lam) (abs_nonneg _) hCc_nn
      rwa [heq_c] at p
    rw [hdef]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    linarith [hcovB_le s l, hs1, hs2]
  have hpd_Rpb : ∀ s r m n : Fin 4,
      |pderiv4 c_pb (fun w => riemann4 (pullbackSym2_4 Ξ g) w s r m n) z_base| ≤
        17 * C_chart ^ 2 := by
    intro s r m n
    have hdef : pderiv4 c_pb (fun w => riemann4 (pullbackSym2_4 Ξ g) w s r m n) z_base =
        covDeriv13_4 (pullbackSym2_4 Ξ g) (riemann4 (pullbackSym2_4 Ξ g)) z_base c_pb s r m n -
          (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base s c_pb lam *
            riemann4 (pullbackSym2_4 Ξ g) z_base lam r m n) +
          (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base lam c_pb r *
            riemann4 (pullbackSym2_4 Ξ g) z_base s lam m n) +
          (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base lam c_pb m *
            riemann4 (pullbackSym2_4 Ξ g) z_base s r lam n) +
          (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base lam c_pb n *
            riemann4 (pullbackSym2_4 Ξ g) z_base s r m lam) := by
      unfold covDeriv13_4; ring
    have heq_c2 : C_chart * C_chart = C_chart ^ 2 := by ring
    have hs1 : |∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base s c_pb lam *
        riemann4 (pullbackSym2_4 Ξ g) z_base lam r m n| ≤ 4 * C_chart ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 2) fun lam _ => ?_).trans
        (by simp)
      rw [abs_mul]
      have p := mul_le_mul (hΓ_bd s c_pb lam) (hRpb_bd lam r m n) (abs_nonneg _) hCc_nn
      rwa [heq_c2] at p
    have hs2 : |∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base lam c_pb r *
        riemann4 (pullbackSym2_4 Ξ g) z_base s lam m n| ≤ 4 * C_chart ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 2) fun lam _ => ?_).trans
        (by simp)
      rw [abs_mul]
      have p := mul_le_mul (hΓ_bd lam c_pb r) (hRpb_bd s lam m n) (abs_nonneg _) hCc_nn
      rwa [heq_c2] at p
    have hs3 : |∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base lam c_pb m *
        riemann4 (pullbackSym2_4 Ξ g) z_base s r lam n| ≤ 4 * C_chart ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 2) fun lam _ => ?_).trans
        (by simp)
      rw [abs_mul]
      have p := mul_le_mul (hΓ_bd lam c_pb m) (hRpb_bd s r lam n) (abs_nonneg _) hCc_nn
      rwa [heq_c2] at p
    have hs4 : |∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base lam c_pb n *
        riemann4 (pullbackSym2_4 Ξ g) z_base s r m lam| ≤ 4 * C_chart ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 2) fun lam _ => ?_).trans
        (by simp)
      rw [abs_mul]
      have p := mul_le_mul (hΓ_bd lam c_pb n) (hRpb_bd s r m lam) (abs_nonneg _) hCc_nn
      rwa [heq_c2] at p
    have hC12 : C_chart ≤ C_chart ^ 2 := by nlinarith
    rw [hdef]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl).trans ?_
    linarith [hdRpb_bd s r m n, hs1, hs2, hs3, hs4, hC12]
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
    have hΓg := contDiffOn_christoffel4 hOpenU hg hdet_g
    intro s r m n; unfold riemann4 Coordinate.riemann
    exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hΓg s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpenU (hΓg s m r) n)).add
      (contDiffOn_sum_fin4 fun l =>
        ((hΓg s m l).mul (hΓg l n r)).sub ((hΓg s n l).mul (hΓg l m r)))
  have hBR_sm : ∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => endomorphAct13_4 B (riemann4 g) z s r m n) U := by
    intro s r m n; unfold endomorphAct13_4
    exact (((contDiffOn_sum_fin4 fun l => (hB s l).mul (hR_sm l r m n)).sub
      (contDiffOn_sum_fin4 fun l => (hB l r).mul (hR_sm s l m n))).sub
      (contDiffOn_sum_fin4 fun l => (hB l m).mul (hR_sm s r l n))).sub
      (contDiffOn_sum_fin4 fun l => (hB l n).mul (hR_sm s r m l))
  have hRpb_eq : ∀ (s r m n : Fin 4) {w : Vec4}, w ∈ dilationBox4 →
      riemann4 (pullbackSym2_4 Ξ g) w s r m n =
        pullbackTensor13 Ξ (riemann4 g) w s r m n := by
    intro s r m n w hw
    have h1 := riemann4_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
      hg hSymm hdet_g hw (hJ_det w hw) s r m n
    rw [h1]; unfold pullbackTensor13 tensorFrame13
    exact contractCongr4 fun _ _ _ _ => by ring
  have hRpb_sm : ∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => riemann4 (pullbackSym2_4 Ξ g) w s r m n) dilationBox4 :=
    fun s r m n =>
      (contDiffOn_pullbackTensor13 hΞ_sm hΞ_maps hJ_det hR_sm s r m n).congr
        fun _ hw => hRpb_eq s r m n hw
  have hdBpb : ∀ s l : Fin 4,
      DifferentiableAt ℝ (fun w => pullbackTensor11 Ξ B w s l) z_base := fun s l =>
    ((contDiffOn_pullbackTensor11 hΞ_sm hΞ_maps hJ_det hB s l).contDiffAt
      (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdRpb : ∀ s r m n : Fin 4,
      DifferentiableAt ℝ (fun w => riemann4 (pullbackSym2_4 Ξ g) w s r m n) z_base :=
    fun s r m n =>
      ((hRpb_sm s r m n).contDiffAt
        (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hBRpb_eq : ∀ (e a b d : Fin 4) {w : Vec4}, w ∈ dilationBox4 →
      pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) w e a b d =
        endomorphAct13_4 (pullbackTensor11 Ξ B)
          (riemann4 (pullbackSym2_4 Ξ g)) w e a b d := by
    intro e a b d w hw
    have hend := endomorphAct13_4_pullback (J := jacobianMat4 Ξ w) (hJ_det w hw)
      (M_pb := pullbackTensor11 Ξ B) (M := B)
      (T_pb := riemann4 (pullbackSym2_4 Ξ g)) (T := riemann4 g)
      (z := w) (x := Ξ w)
      (fun _ _ => rfl)
      (fun s r m n => riemann4_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg hSymm hdet_g hw (hJ_det w hw) s r m n)
      e a b d
    exact hend.symm
  have hBRpb_le : ∀ e a b d : Fin 4,
      |pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) z_base e a b d| ≤
        16 * C_chart ^ 3 * S₀ := by
    intro e a b d
    rw [hBRpb_eq e a b d hzb_box]
    unfold endomorphAct13_4
    have heq_br : (C_chart ^ 2 * S₀) * C_chart = C_chart ^ 3 * S₀ := by ring
    have hsum4 : ∀ (f1 : Fin 4 → ℝ) (f2 : Fin 4 → ℝ),
        (∀ l, |f1 l| ≤ C_chart ^ 2 * S₀) → (∀ l, |f2 l| ≤ C_chart) →
        |∑ l : Fin 4, f1 l * f2 l| ≤ 4 * (C_chart ^ 3 * S₀) := by
      intro f1 f2 hf1 hf2
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 3 * S₀) fun l _ => ?_).trans
        (by simp)
      rw [abs_mul]
      have p := mul_le_mul (hf1 l) (hf2 l) (abs_nonneg _) (by positivity)
      rwa [heq_br] at p
    have s1 := hsum4 (fun l => pullbackTensor11 Ξ B z_base e l)
      (fun l => riemann4 (pullbackSym2_4 Ξ g) z_base l a b d)
      (fun l => hBpb_le e l) (fun l => hRpb_bd l a b d)
    have s2 := hsum4 (fun l => pullbackTensor11 Ξ B z_base l a)
      (fun l => riemann4 (pullbackSym2_4 Ξ g) z_base e l b d)
      (fun l => hBpb_le l a) (fun l => hRpb_bd e l b d)
    have s3 := hsum4 (fun l => pullbackTensor11 Ξ B z_base l b)
      (fun l => riemann4 (pullbackSym2_4 Ξ g) z_base e a l d)
      (fun l => hBpb_le l b) (fun l => hRpb_bd e a l d)
    have s4 := hsum4 (fun l => pullbackTensor11 Ξ B z_base l d)
      (fun l => riemann4 (pullbackSym2_4 Ξ g) z_base e a b l)
      (fun l => hBpb_le l d) (fun l => hRpb_bd e a b l)
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
    linarith
  have hpd_BRpb : ∀ e a b d : Fin 4,
      |pderiv4 c_pb
        (fun w => pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) w e a b d) z_base| ≤
        16 * C_chart ^ 4 * (S₁ + 25 * S₀) := by
    intro e a b d
    have hev : (fun w => pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) w e a b d) =ᶠ[nhds z_base]
        (fun w => endomorphAct13_4 (pullbackTensor11 Ξ B)
          (riemann4 (pullbackSym2_4 Ξ g)) w e a b d) := by
      filter_upwards [isOpen_dilationBox4.mem_nhds hzb_box] with w hw
      exact hBRpb_eq e a b d hw
    have hp_eq : pderiv4 c_pb
        (fun w => pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) w e a b d) z_base =
        pderiv4 c_pb (fun w => endomorphAct13_4 (pullbackTensor11 Ξ B)
          (riemann4 (pullbackSym2_4 Ξ g)) w e a b d) z_base := by
      unfold pderiv4; rw [hev.fderiv_eq]
    rw [hp_eq]
    have heq_p1 : (C_chart ^ 3 * S₁ + 8 * C_chart ^ 3 * S₀) * C_chart =
        C_chart ^ 4 * S₁ + 8 * C_chart ^ 4 * S₀ := by ring
    have heq_p2 : (C_chart ^ 2 * S₀) * (17 * C_chart ^ 2) = 17 * C_chart ^ 4 * S₀ := by ring
    have hsum_pd : ∀ (f1 f2 : Fin 4 → Vec4 → ℝ),
        (∀ l, DifferentiableAt ℝ (f1 l) z_base) →
        (∀ l, DifferentiableAt ℝ (f2 l) z_base) →
        (∀ l, |f1 l z_base| ≤ C_chart ^ 2 * S₀) →
        (∀ l, |pderiv4 c_pb (f1 l) z_base| ≤ C_chart ^ 3 * S₁ + 8 * C_chart ^ 3 * S₀) →
        (∀ l, |f2 l z_base| ≤ C_chart) →
        (∀ l, |pderiv4 c_pb (f2 l) z_base| ≤ 17 * C_chart ^ 2) →
        DifferentiableAt ℝ (fun w => ∑ l : Fin 4, f1 l w * f2 l w) z_base ∧
        |pderiv4 c_pb (fun w => ∑ l : Fin 4, f1 l w * f2 l w) z_base| ≤
          4 * C_chart ^ 4 * (S₁ + 25 * S₀) := by
      intro f1 f2 hdf1 hdf2 hf1 hpf1 hf2 hpf2
      refine ⟨DifferentiableAt.fun_sum fun l _ => (hdf1 l).fun_mul (hdf2 l), ?_⟩
      rw [pderiv4_sum_cl Finset.univ (fun l _ => (hdf1 l).fun_mul (hdf2 l)) c_pb]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 4 * (S₁ + 25 * S₀)) fun l _ => ?_).trans
        (by simp; linarith)
      rw [pderiv4_mul_cl (hdf1 l) (hdf2 l) c_pb]
      have q1 : |pderiv4 c_pb (f1 l) z_base * f2 l z_base| ≤
          C_chart ^ 4 * S₁ + 8 * C_chart ^ 4 * S₀ := by
        rw [abs_mul]
        have p := mul_le_mul (hpf1 l) (hf2 l) (abs_nonneg _) (by positivity)
        rwa [heq_p1] at p
      have q2 : |f1 l z_base * pderiv4 c_pb (f2 l) z_base| ≤ 17 * C_chart ^ 4 * S₀ := by
        rw [abs_mul]
        have p := mul_le_mul (hf1 l) (hpf2 l) (abs_nonneg _) (by positivity)
        rwa [heq_p2] at p
      refine (abs_add_le _ _).trans ?_
      linarith
    rcases hsum_pd (fun l w => pullbackTensor11 Ξ B w e l)
        (fun l w => riemann4 (pullbackSym2_4 Ξ g) w l a b d)
        (fun l => hdBpb e l) (fun l => hdRpb l a b d)
        (fun l => hBpb_le e l) (fun l => hpd_Bpb e l)
        (fun l => hRpb_bd l a b d) (fun l => hpd_Rpb l a b d) with ⟨hd1, hb1⟩
    rcases hsum_pd (fun l w => pullbackTensor11 Ξ B w l a)
        (fun l w => riemann4 (pullbackSym2_4 Ξ g) w e l b d)
        (fun l => hdBpb l a) (fun l => hdRpb e l b d)
        (fun l => hBpb_le l a) (fun l => hpd_Bpb l a)
        (fun l => hRpb_bd e l b d) (fun l => hpd_Rpb e l b d) with ⟨hd2, hb2⟩
    rcases hsum_pd (fun l w => pullbackTensor11 Ξ B w l b)
        (fun l w => riemann4 (pullbackSym2_4 Ξ g) w e a l d)
        (fun l => hdBpb l b) (fun l => hdRpb e a l d)
        (fun l => hBpb_le l b) (fun l => hpd_Bpb l b)
        (fun l => hRpb_bd e a l d) (fun l => hpd_Rpb e a l d) with ⟨hd3, hb3⟩
    rcases hsum_pd (fun l w => pullbackTensor11 Ξ B w l d)
        (fun l w => riemann4 (pullbackSym2_4 Ξ g) w e a b l)
        (fun l => hdBpb l d) (fun l => hdRpb e a b l)
        (fun l => hBpb_le l d) (fun l => hpd_Bpb l d)
        (fun l => hRpb_bd e a b l) (fun l => hpd_Rpb e a b l) with ⟨hd4, hb4⟩
    unfold endomorphAct13_4
    rw [pderiv4_sub_cl ((hd1.fun_sub hd2).fun_sub hd3) hd4 c_pb,
      pderiv4_sub_cl (hd1.fun_sub hd2) hd3 c_pb,
      pderiv4_sub_cl hd1 hd2 c_pb]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
    linarith
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD_sm, hDi_sm⟩
  have hdD : ∀ i j : Fin 4,
      DifferentiableAt ℝ (fun w => sphereGraphAdapterMat4 a₀ k σ_s w i j) z_base := fun i j =>
    ((hD_sm i j).contDiffAt
      (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdDi : ∀ i j : Fin 4,
      DifferentiableAt ℝ (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ i j) z_base := fun i j =>
    ((hDi_sm i j).contDiffAt
      (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdBR : ∀ e a b d : Fin 4,
      DifferentiableAt ℝ
        (fun w => pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) w e a b d) z_base :=
    fun e a b d =>
      ((contDiffOn_pullbackTensor13 hΞ_sm hΞ_maps hJ_det hBR_sm e a b d).contDiffAt
        (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  unfold adapterPullback13 tensorFrame13
  rw [pderiv4_sum_cl Finset.univ
    (fun e _ => DifferentiableAt.fun_sum fun a _ =>
      DifferentiableAt.fun_sum fun b _ =>
        DifferentiableAt.fun_sum fun d _ =>
          ((((hdD A' e).fun_mul (hdBR e a b d)).fun_mul (hdDi a B')).fun_mul (hdDi b C')).fun_mul
            (hdDi d F')) c_pb]
  have heq4 : (((C_chart * (16 * C_chart ^ 3 * S₀)) * C_chart) * C_chart) * C_chart =
      16 * C_chart ^ 7 * S₀ := by ring
  have heq_pd3 :
      (((C_chart * (16 * C_chart ^ 4 * (S₁ + 25 * S₀))) * C_chart) * C_chart) * C_chart =
      16 * C_chart ^ 8 * (S₁ + 25 * S₀) := by ring
  calc |∑ e : Fin 4, pderiv4 c_pb (fun w => ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
          sphereGraphAdapterMat4 a₀ k σ_s w A' e *
            pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) w e a b d *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a B' *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ b C' *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ d F') z_base|
      ≤ ∑ _e : Fin 4, ∑ _a : Fin 4, ∑ _b : Fin 4, ∑ _d : Fin 4,
          (4 * (16 * C_chart ^ 7 * S₀) + 16 * C_chart ^ 8 * (S₁ + 25 * S₀)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun a _ => DifferentiableAt.fun_sum fun b _ =>
            DifferentiableAt.fun_sum fun d _ =>
              ((((hdD A' e).fun_mul (hdBR e a b d)).fun_mul (hdDi a B')).fun_mul
                (hdDi b C')).fun_mul (hdDi d F')) c_pb]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun b _ => DifferentiableAt.fun_sum fun d _ =>
            ((((hdD A' e).fun_mul (hdBR e a b d)).fun_mul (hdDi a B')).fun_mul
              (hdDi b C')).fun_mul (hdDi d F')) c_pb]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun d _ =>
            ((((hdD A' e).fun_mul (hdBR e a b d)).fun_mul (hdDi a B')).fun_mul
              (hdDi b C')).fun_mul (hdDi d F')) c_pb]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        rw [pderiv4_mul_cl
              ((((hdD A' e).fun_mul (hdBR e a b d)).fun_mul (hdDi a B')).fun_mul (hdDi b C'))
              (hdDi d F') c_pb,
          pderiv4_mul_cl (((hdD A' e).fun_mul (hdBR e a b d)).fun_mul (hdDi a B')) (hdDi b C') c_pb,
          pderiv4_mul_cl ((hdD A' e).fun_mul (hdBR e a b d)) (hdDi a B') c_pb,
          pderiv4_mul_cl (hdD A' e) (hdBR e a b d) c_pb]
        have t1 : |pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w A' e) z_base *
            pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) z_base e a b d *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B' *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C' *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ d F'| ≤ 16 * C_chart ^ 7 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A' e).2.2.1 (hBRpb_le e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B').2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C').2.1 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F').2.1 (abs_nonneg _) (by positivity)
          rwa [heq4] at p4
        have t2 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A' e *
            pderiv4 c_pb
              (fun w => pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) w e a b d) z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B' *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C' *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ d F'| ≤
            16 * C_chart ^ 8 * (S₁ + 25 * S₀) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A' e).1 (hpd_BRpb e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B').2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C').2.1 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F').2.1 (abs_nonneg _) (by positivity)
          rwa [heq_pd3] at p4
        have t3 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A' e *
            pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) z_base e a b d *
            pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a B') z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C' *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ d F'| ≤ 16 * C_chart ^ 7 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A' e).1 (hBRpb_le e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B').2.2.2 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C').2.1 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F').2.1 (abs_nonneg _) (by positivity)
          rwa [heq4] at p4
        have t4 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A' e *
            pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) z_base e a b d *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B' *
            pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ b C') z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ d F'| ≤ 16 * C_chart ^ 7 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A' e).1 (hBRpb_le e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B').2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C').2.2.2 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F').2.1 (abs_nonneg _) (by positivity)
          rwa [heq4] at p4
        have t5 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A' e *
            pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) z_base e a b d *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B' *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C' *
            pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ d F') z_base| ≤
            16 * C_chart ^ 7 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A' e).1 (hBRpb_le e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B').2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C').2.1 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F').2.2.2 (abs_nonneg _) (by positivity)
          rwa [heq4] at p4
        iterate 6 rw [add_mul]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
        refine (add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
        linarith
    _ ≤ (131072 * C_chart ^ 8) * (S₀ + S₁) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        have hC78 : C_chart ^ 7 ≤ C_chart ^ 8 := pow_le_pow_right₀ hCc (by omega)
        have hsub : 0 ≤ (131072 * C_chart ^ 8) * (S₀ + S₁) -
            4 * (4 * (4 * (4 * (4 * (16 * C_chart ^ 7 * S₀) +
              16 * C_chart ^ 8 * (S₁ + 25 * S₀))))) := by
          rw [show (131072 * C_chart ^ 8) * (S₀ + S₁) -
              4 * (4 * (4 * (4 * (4 * (16 * C_chart ^ 7 * S₀) +
                16 * C_chart ^ 8 * (S₁ + 25 * S₀))))) =
            16384 * (C_chart ^ 8 - C_chart ^ 7) * S₀ +
            12288 * C_chart ^ 8 * S₀ +
            126976 * C_chart ^ 8 * S₁ by ring]
          have h1 : 0 ≤ C_chart ^ 8 - C_chart ^ 7 := by linarith
          positivity
        linarith

lemma sq_sum_univ_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinner : ∀ i : ι, (∑ j : ι, (f i - f j) ^ 2) =
      (Fintype.card ι : ℝ) * (f i) ^ 2 - (2 * f i) * (∑ j : ι, f j) + ∑ j : ι, (f j) ^ 2 := by
    intro i
    trans (∑ j : ι, ((f i) ^ 2 - (2 * f i) * f j + (f j) ^ 2))
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hexp : (∑ i : ι, ∑ j : ι, (f i - f j) ^ 2) =
      2 * ((Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2 - (∑ i : ι, f i) ^ 2) := by
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
    have h2 : (∑ i : ι, 2 * f i) = 2 * ∑ i : ι, f i := (Finset.mul_sum _ _ _).symm
    rw [h2]; ring
  linarith

/-- Boosted phase-frame covariant derivative component `(∇ W_IK)_E(r, q, ψ)_{F_i A B C_i D_i}`. -/
def covWeylPhase4 (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (r : ℝ) (q : Vec3) (ψ : ℝ) (F_i A B C_i D_i : Fin 4) : ℝ :=
  let E := collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ
  let Ei := collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ
  let x := Ψ₀ r (rotZ3 ψ q)
  ∑ α : Fin 4, E α F_i *
    tensorFrame13 E Ei
      (fun σ ρ μ ν => covDeriv13_4 g (ikModifiedCurvature4 g Z A_aux) x α σ ρ μ ν)
      A B C_i D_i

private lemma covFrame13_eq_adapter_contract
    (J Ji E Ei D Di : Matrix (Fin 4) (Fin 4) ℝ)
    (hDDi : D * Di = 1) (hJ : J = E * D) (hJi : Ji = Di * Ei)
    (T_cov : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (F_i A B C_i D_i : Fin 4) :
    (∑ α : Fin 4, E α F_i *
      tensorFrame13 E Ei (fun σ ρ μ ν => T_cov α σ ρ μ ν) A B C_i D_i) =
    ∑ c_pb : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
      Di c_pb F_i * D A e *
        (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          J α c_pb * Ji e σ * T_cov α σ ρ μ ν * J ρ a * J μ b * J ν d) *
        Di a B * Di b C_i * Di d D_i := by
  have hJDi : ∀ α m : Fin 4, (∑ c : Fin 4, J α c * Di c m) = E α m := fun α m => by
    change (J * Di) α m = E α m
    rw [hJ, Matrix.mul_assoc, hDDi, Matrix.mul_one]
  have hDJi : ∀ m σ : Fin 4, (∑ e : Fin 4, D m e * Ji e σ) = Ei m σ := fun m σ => by
    change (D * Ji) m σ = Ei m σ
    rw [hJi, ← Matrix.mul_assoc, hDDi, Matrix.one_mul]
  -- Contract RHS index-by-index: d, b, a, e, c_pb
  have step_d : ∀ c_pb e a b : Fin 4,
      (∑ d : Fin 4,
        Di c_pb F_i * D A e *
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            J α c_pb * Ji e σ * T_cov α σ ρ μ ν * J ρ a * J μ b * J ν d) *
          Di a B * Di b C_i * Di d D_i) =
      Di c_pb F_i * D A e *
        (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          J α c_pb * Ji e σ * T_cov α σ ρ μ ν * J ρ a * J μ b * E ν D_i) *
        Di a B * Di b C_i := by
    intro c_pb e a b
    simp_rw [← hJDi _ D_i]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact contractCongr2 fun ν d => by ring
  have step_b : ∀ c_pb e a : Fin 4,
      (∑ b : Fin 4,
        Di c_pb F_i * D A e *
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            J α c_pb * Ji e σ * T_cov α σ ρ μ ν * J ρ a * J μ b * E ν D_i) *
          Di a B * Di b C_i) =
      Di c_pb F_i * D A e *
        (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          J α c_pb * Ji e σ * T_cov α σ ρ μ ν * J ρ a * E μ C_i * E ν D_i) *
        Di a B := by
    intro c_pb e a
    simp_rw [← hJDi _ C_i]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact contractCongr2 fun ν b => by ring
  have step_a : ∀ c_pb e : Fin 4,
      (∑ a : Fin 4,
        Di c_pb F_i * D A e *
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            J α c_pb * Ji e σ * T_cov α σ ρ μ ν * J ρ a * E μ C_i * E ν D_i) *
          Di a B) =
      Di c_pb F_i * D A e *
        (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          J α c_pb * Ji e σ * T_cov α σ ρ μ ν * E ρ B * E μ C_i * E ν D_i) := by
    intro c_pb e
    simp_rw [← hJDi _ B]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact contractCongr2 fun ν a => by ring
  have step_e : ∀ c_pb : Fin 4,
      (∑ e : Fin 4,
        Di c_pb F_i * D A e *
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            J α c_pb * Ji e σ * T_cov α σ ρ μ ν * E ρ B * E μ C_i * E ν D_i)) =
      Di c_pb F_i *
        (∑ α : Fin 4, J α c_pb *
          tensorFrame13 E Ei (fun σ ρ μ ν => T_cov α σ ρ μ ν) A B C_i D_i) := by
    intro c_pb
    unfold tensorFrame13
    simp_rw [← hDJi A]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact contractCongr2 fun ν e => by ring
  simp_rw [step_d, step_b, step_a, step_e, ← hJDi _ F_i]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact contractCongr2 fun α c_pb => by ring

private lemma covWeylPhase4_le_pullback_sum
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4}
    {Ψ₀ : ℝ → Vec3 → Vec4}
    {Ω_rot a₀ C_chart r ψ : ℝ} (ha₀ : 0 < a₀) (hCc : 1 ≤ C_chart)
    {q : Vec3} (k : Fin 3) (σ_s : Bool)
    {Ξ : Vec4 → Vec4}
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {z_base : Vec4} (hzb : z_base ∈ dilationBaseSlice4)
    (hΞ_zb : Ξ z_base = Ψ₀ r (rotZ3 ψ q))
    (hE_mul : collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ *
      collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ = 1)
    (hJ_zb : jacobianMat4 Ξ z_base =
      collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ *
        sphereGraphAdapterMat4 a₀ k σ_s z_base)
    (hD_bd : ∀ a b : Fin 4,
      |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
      |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart)
    (F_i A B C_i D_i : Fin 4) :
    |covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r q ψ F_i A B C_i D_i| ≤
      C_chart ^ 5 *
        ∑ c_pb : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
          |covDeriv13_4 (pullbackSym2_4 Ξ g)
            (pullbackTensor13 Ξ (ikModifiedCurvature4 g Z A_aux)) z_base c_pb e a b d| := by
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hCc_nn : 0 ≤ C_chart := by linarith
  have hD_det := sphereGraphAdapterMat4_det_ne_zero ha₀ k σ_s hzb_box
  have hDDi : sphereGraphAdapterMat4 a₀ k σ_s z_base *
      (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD_det)
  have hJi_zb : (jacobianMat4 Ξ z_base)⁻¹ =
      (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ *
        collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ := by
    rw [hJ_zb, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hE_mul]
  have hW_sm := (contDiffOn_ikSystem_on_open hOpenU hg hdet_g hZ hL₀_sm hA).2.2.2.2.2.2
  have hpb : ∀ c_pb e a b d : Fin 4,
      covDeriv13_4 (pullbackSym2_4 Ξ g)
        (pullbackTensor13 Ξ (ikModifiedCurvature4 g Z A_aux)) z_base c_pb e a b d =
      ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        jacobianMat4 Ξ z_base α c_pb * (jacobianMat4 Ξ z_base)⁻¹ e σ *
          covDeriv13_4 g (ikModifiedCurvature4 g Z A_aux) (Ξ z_base) α σ ρ μ ν *
          jacobianMat4 Ξ z_base ρ a * jacobianMat4 Ξ z_base μ b * jacobianMat4 Ξ z_base ν d :=
    fun c_pb e a b d =>
      covDeriv13_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg hSymm hdet_g hW_sm hzb_box (hJ_det z_base hzb_box) c_pb e a b d
  unfold covWeylPhase4
  dsimp only
  rw [← hΞ_zb, covFrame13_eq_adapter_contract
    (jacobianMat4 Ξ z_base) (jacobianMat4 Ξ z_base)⁻¹
    (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ)
    (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ)
    (sphereGraphAdapterMat4 a₀ k σ_s z_base)
    (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹
    hDDi hJ_zb hJi_zb]
  simp_rw [← hpb]
  simp only [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c_pb _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rcases (⟨_, rfl⟩ : ∃ X, X = |covDeriv13_4 (pullbackSym2_4 Ξ g)
    (pullbackTensor13 Ξ (ikModifiedCurvature4 g Z A_aux)) z_base c_pb e a b d|) with ⟨X, hX⟩
  have hX_nn : 0 ≤ X := by rw [hX]; exact abs_nonneg _
  have heq5 : (((((C_chart * C_chart) * X) * C_chart) * C_chart) * C_chart) =
      C_chart ^ 5 * X := by ring
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, ← hX]
  have p1 := mul_le_mul (hD_bd c_pb F_i).2 (hD_bd A e).1 (abs_nonneg _) hCc_nn
  have p2 := mul_le_mul_of_nonneg_right p1 hX_nn
  have p3 := mul_le_mul p2 (hD_bd a B).2 (abs_nonneg _) (by positivity)
  have p4 := mul_le_mul p3 (hD_bd b C_i).2 (abs_nonneg _) (by positivity)
  have p5 := mul_le_mul p4 (hD_bd d D_i).2 (abs_nonneg _) (by positivity)
  rwa [heq5] at p5

noncomputable def collarBRDom4
    (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot σ_side : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (idx : WaveIdx4) (p : DomVec3Phase) : ℝ :=
  let r := σ_side * Real.exp p.1
  let q := unitSphereProj3 p.2.1
  tensorFrame13
    (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q p.2.2)
    (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q p.2.2)
    (endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) (Ψ₀ r (rotZ3 p.2.2 q)))
    idx.1 idx.2.1 idx.2.2.1 idx.2.2.2

lemma contDiffOn_collarBRDom4
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 O_reg : Set Vec3}
    (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    {σ_side Ω_rot r₀ r_reg b_ext : ℝ}
    (hσ : σ_side ^ 2 = 1) (hr_lt : r_reg ≤ r₀) (hb_reg : Real.exp b_ext ≤ r_reg)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hM_sm : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (idx : WaveIdx4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (collarBRDom4 g T Z L₀ A_aux Ω_rot σ_side Ψ₀ idx)
      (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))) := by
  have hB_sm := (contDiffOn_ikSystem_on_open hOpenU hg hdet_g hZ hL₀_sm hA).1
  have hΓ_sm := contDiffOn_christoffel4 hOpenU hg hdet_g
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
    intro s r m n; unfold riemann4 Coordinate.riemann
    exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s m r) n)).add
      (contDiffOn_sum_fin4 fun l =>
        ((hΓ_sm s m l).mul (hΓ_sm l n r)).sub ((hΓ_sm s n l).mul (hΓ_sm l m r)))
  have hBR_sm : ∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) z s r m n) U := by
    intro s r m n; unfold endomorphAct13_4
    exact (((contDiffOn_sum_fin4 fun l => (hB_sm s l).mul (hR_sm l r m n)).sub
      (contDiffOn_sum_fin4 fun l => (hB_sm l r).mul (hR_sm s l m n))).sub
      (contDiffOn_sum_fin4 fun l => (hB_sm l m).mul (hR_sm s r l n))).sub
      (contDiffOn_sum_fin4 fun l => (hB_sm l n).mul (hR_sm s r m l))
  rcases contDiffOn_collarPhaseFrame_and_xMap_on_dom hO_sub hS2_O hσ hr_lt hb_reg
      hΨ₀_sm hΨ₀_U hM_sm hMinv_sm with
    ⟨_, hxMap_sm, hxMap_maps, hE_sm, hEi_sm⟩
  unfold collarBRDom4 tensorFrame13
  refine contDiffOn_sum_fin4 fun σ => contDiffOn_sum_fin4 fun ρ =>
    contDiffOn_sum_fin4 fun μ => contDiffOn_sum_fin4 fun ν => ?_
  exact (((((hEi_sm idx.1 σ).mul ((hBR_sm σ ρ μ ν).comp hxMap_sm hxMap_maps)).mul
    (hE_sm ρ idx.2.1)).mul (hE_sm μ idx.2.2.1)).mul (hE_sm ν idx.2.2.2)).congr fun _ _ => by
    simp only [Function.comp_apply]

noncomputable def collarAvgBRBox4
    (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot σ_side t : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (k : Fin 3) (σ_s : Bool) (idx : WaveIdx4) (w : Vec4) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    collarBRDom4 g T Z L₀ A_aux Ω_rot σ_side Ψ₀ idx
      (t + Real.log (w 1), sphereGraphChart k σ_s (w 2) (w 3), θ)

lemma pderiv4_avgBR_on_dilationBaseSlice_le
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 O_reg : Set Vec3}
    (hOpen_S2 : IsOpen O_S2) (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_S2 : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {σ_side Ω_rot a₀ r₀ r_reg C_chart b b_ext t : ℝ}
    (hσ : σ_side ^ 2 = 1) (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hr_lt : r_reg ≤ r₀)
    (hCc : 1 ≤ C_chart) (hb_ext : b + 1 / 2 < b_ext) (hb_reg : Real.exp b_ext ≤ r_reg)
    (ht : t ≤ b) (hr_le3 : Real.exp t ≤ r_reg / 3)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hL₀_T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ z ∈ U, ΦT 0 z = z)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ z ∈ U, ΦT (s₁ + s₂) z = ΦT s₁ (ΦT s₂ z))
    (hΦT_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s z σ) (T z σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ z ∈ U, ΦZ 0 z = z)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ z ∈ U, ΦZ (θ₁ + θ₂) z = ΦZ θ₁ (ΦZ θ₂ z))
    (hΦZ_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ z σ) (Z z σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ z ∈ U, ΦT s (ΦZ θ z) = ΦZ θ (ΦT s z))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hdet_M : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0)
    (hM_sm : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (k : Fin 3) (σ_s : Bool) {z_base : Vec4} (hzb : z_base ∈ dilationBaseSlice4)
    (hChart_θ : ∀ θ : ℝ,
      let r_star := σ_side * Real.exp t
      let Ξ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s θ r_star
      let g_pb := pullbackSym2_4 Ξ g
      let q := sphereGraphChart k σ_s (z_base 2) (z_base 3)
      ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4 ∧
      MapsTo Ξ dilationBox4 U ∧
      (∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0) ∧
      Ξ z_base = Ψ₀ r_star (rotZ3 θ q) ∧
      jacobianMat4 Ξ z_base =
        collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q θ *
          sphereGraphAdapterMat4 a₀ k σ_s z_base ∧
      (∀ c_pb a b : Fin 4,
        |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
        |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
        |pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
        |pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart) ∧
      (∀ s a b : Fin 4, |christoffel4 g_pb z_base s a b| ≤ C_chart) ∧
      (∀ s r m n : Fin 4, |riemann4 g_pb z_base s r m n| ≤ C_chart) ∧
      (∀ c_pb s r m n : Fin 4,
        |covDeriv13_4 g_pb (riemann4 g_pb) z_base c_pb s r m n| ≤ C_chart))
    (idx : WaveIdx4) :
    let r_star := σ_side * Real.exp t
    let q := sphereGraphChart k σ_s (z_base 2) (z_base 3)
    let S_B : ℝ → ℝ := fun θ =>
      (∑ P : Fin 4, ∑ Q : Fin 4,
        |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r_star q θ|) +
      (∑ P : Fin 4, ∑ C_i : Fin 4, ∑ Q : Fin 4,
        |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inr (Sum.inl (C_i, P, Q))) r_star q θ|)
    DifferentiableAt ℝ (collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx) z_base ∧
    ∀ c_pb : Fin 4,
      |pderiv4 c_pb (collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx) z_base| ≤
        (131072 * C_chart ^ 8) * circleAvg S_B := by
  intro r_star q S_B
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hσ_abs : |σ_side| = 1 := sq_eq_one_iff.mp hσ |>.elim
    (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  have hσ_ne : σ_side ≠ 0 := by intro h0; rw [h0] at hσ; norm_num at hσ
  have hr_ne : r_star ≠ 0 := mul_ne_zero hσ_ne (Real.exp_pos t).ne'
  have hr_abs : |r_star| = Real.exp t := by
    dsimp [r_star]; rw [abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos t)]
  have hr_le : |r_star| ≤ r_reg / 3 := by rwa [hr_abs]
  have hq_S2 : q ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hzb.2.2])
  have hq_nsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0 := by
    rw [unitSphere2_sq_sum hq_S2]; exact one_ne_zero
  have hr_reg_pos : 0 < r_reg := by
    have h1 : 0 < Real.exp t := Real.exp_pos t
    linarith
  have hr_reg_mem : r_star ∈ Ioo (-r_reg) r_reg :=
    abs_lt.mp (by rw [hr_abs]; linarith)
  let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  have hBR_dom_sm := contDiffOn_collarBRDom4 hOpenU hO_sub hS2_O hσ hr_lt hb_reg
    hg hdet_g hZ hL₀_sm hA hΨ₀_sm hΨ₀_U hM_sm hMinv_sm idx
  let ψMap : Vec4 × ℝ → DomVec3Phase := fun wθ =>
    (t + Real.log (wθ.1 1), sphereGraphChart k σ_s (wθ.1 2) (wθ.1 3), wθ.2)
  let OpenP : Set (Vec4 × ℝ) := dilationBox4 ×ˢ Ioo ((0 : ℝ) - 1) (2 * Real.pi + 1)
  have hOpenP : IsOpen OpenP := isOpen_dilationBox4.prod isOpen_Ioo
  have hψMap_sm : ContDiffOn ℝ (⊤ : ℕ∞) ψMap OpenP := by
    rcases contDiffOn_dilationWaveCurve4_and_maps ht hb_ext 0 0 1 k σ_s with ⟨hγ0_sm, _⟩
    have h12 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun wθ : Vec4 × ℝ =>
          (t + Real.log (wθ.1 1), sphereGraphChart k σ_s (wθ.1 2) (wθ.1 3))) OpenP := by
      have hpr : ContDiff ℝ (⊤ : ℕ∞) (fun p : DomVec3Phase => (p.1, p.2.1)) :=
        contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
      exact (hpr.comp_contDiffOn hγ0_sm).comp contDiff_fst.contDiffOn fun wθ hwθ => hwθ.1
    exact (contDiff_fst.comp_contDiffOn h12).prodMk
      ((contDiff_snd.comp_contDiffOn h12).prodMk contDiff_snd.contDiffOn)
  let F_BR : Vec4 × ℝ → ℝ := collarBRDom4 g T Z L₀ A_aux Ω_rot σ_side Ψ₀ idx ∘ ψMap
  have hψMap_maps : MapsTo ψMap OpenP Dom := by
    rcases contDiffOn_dilationWaveCurve4_and_maps ht hb_ext 0 0 1 k σ_s with ⟨_, hγ0_maps⟩
    intro wθ hwθ
    have hm := hγ0_maps hwθ.1
    exact ⟨hm.1, hm.2.1, trivial⟩
  have hF_C1 : ContDiffOn ℝ 1 F_BR OpenP :=
    (hBR_dom_sm.of_le (by simp)).comp (hψMap_sm.of_le (by simp)) hψMap_maps
  rcases exists_dual_span_vec4 with ⟨e_v4, proj_v4, hSpan_v4⟩
  rcases hasFDerivAt_intervalIntegral_of_span e_v4 proj_v4 hSpan_v4 isOpen_dilationBox4
    Real.two_pi_pos.le hF_C1 hzb_box with ⟨hInt_fd, hInt_apply⟩
  have hAvg_fd : HasFDerivAt
      (collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx)
      ((1 / (2 * Real.pi)) • fderiv ℝ (fun w => ∫ θ in (0 : ℝ)..(2 * Real.pi), F_BR (w, θ)) z_base)
      z_base := by
    have h0 := hInt_fd.const_mul (1 / (2 * Real.pi))
    rwa [← hInt_fd.fderiv] at h0
  have hB_sm := (contDiffOn_ikSystem_on_open hOpenU hg hdet_g hZ hL₀_sm hA).1
  have hSB_cont : Continuous S_B := by
    rcases (collarWaveTransportProfiles_smooth_and_zero_mean hOpenU hO_sub hS2_O hσ hr_lt hb_reg
      hg hdet_g hZ hL₀_sm hA hΨ₀_sm hΨ₀_U hM_sm hMinv_sm) with ⟨_, _, hFU_sm, _⟩
    have hmap : Continuous (fun θ : ℝ => (t, q, θ)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hpt_dom : ∀ θ : ℝ, (t, q, θ) ∈ Dom := fun θ =>
      ⟨lt_of_le_of_lt ht (by linarith), unitSphere2_subset_openSphereShell3 hq_S2, trivial⟩
    have hraw_cont : ∀ tidx : TransportIdx4,
        Continuous (fun θ : ℝ =>
          |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r_star q θ|) := by
      intro tidx
      have hc := (hFU_sm (transportIdxEquiv tidx)).continuousOn.comp_continuous hmap hpt_dom
      refine continuous_abs.comp (hc.congr fun θ => ?_)
      dsimp only [Function.comp_apply, collarTransportProfile4, r_star]
      rw [Equiv.symm_apply_apply, unitSphereProj3_eq_self hq_S2]
    dsimp only [S_B]
    exact (continuous_finsetSum Finset.univ fun P _ =>
      continuous_finsetSum Finset.univ fun Q _ => hraw_cont (Sum.inl (P, Q))).add
      (continuous_finsetSum Finset.univ fun P _ =>
        continuous_finsetSum Finset.univ fun C_i _ =>
          continuous_finsetSum Finset.univ fun Q _ => hraw_cont (Sum.inr (Sum.inl (C_i, P, Q))))
  refine ⟨hAvg_fd.differentiableAt, fun c_pb => ?_⟩
  have hpd_eq : pderiv4 c_pb
      (collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx) z_base =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ F_BR (z_base, θ) (basisVec4 c_pb, 0) := by
    unfold pderiv4
    rw [hAvg_fd.fderiv, _root_.smul_apply, smul_eq_mul, hInt_apply (basisVec4 c_pb)]
  rw [hpd_eq]
  have hpt_θ : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖fderiv ℝ F_BR (z_base, θ) (basisVec4 c_pb, 0)‖ ≤ (131072 * C_chart ^ 8) * S_B θ := by
    intro θ hθ
    rw [Real.norm_eq_abs]
    have hpθ_mem : (z_base, θ) ∈ OpenP :=
      ⟨hzb_box, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
    have hFd_θ : DifferentiableAt ℝ F_BR (z_base, θ) :=
      (hF_C1.contDiffAt (hOpenP.mem_nhds hpθ_mem)).differentiableAt one_ne_zero
    have hline_θ : HasDerivAt (fun s : ℝ => (z_base + s • basisVec4 c_pb, θ))
        (basisVec4 c_pb, (0 : ℝ)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => z_base + s • basisVec4 c_pb) (basisVec4 c_pb) 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 c_pb)).const_add z_base
        rwa [one_smul] at h0
      have hp := (h1.hasFDerivAt.prodMk (hasDerivAt_const (0 : ℝ) θ).hasFDerivAt).hasDerivAt
      have heq : (((ContinuousLinearMap.toSpanSingleton ℝ (basisVec4 c_pb)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ))) 1) = (basisVec4 c_pb, (0 : ℝ)) := by
        ext <;> simp
      rwa [heq] at hp
    have hz0 : (z_base + (0 : ℝ) • basisVec4 c_pb, θ) = (z_base, θ) := by simp
    have hf_at : HasFDerivAt F_BR (fderiv ℝ F_BR (z_base, θ))
        (z_base + (0 : ℝ) • basisVec4 c_pb, θ) := by
      rw [hz0]; exact hFd_θ.hasFDerivAt
    have hd_F : HasDerivAt (F_BR ∘ fun s : ℝ => (z_base + s • basisVec4 c_pb, θ))
        (fderiv ℝ F_BR (z_base, θ) (basisVec4 c_pb, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf_at hline_θ
    have hSB_nn : 0 ≤ S_B θ := by
      dsimp only [S_B]
      refine add_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _)
    by_cases hc0 : c_pb = 0
    · subst hc0
      have hconst : (F_BR ∘ fun s : ℝ => (z_base + s • basisVec4 0, θ)) =
          fun _ => F_BR (z_base, θ) := by
        ext s
        dsimp only [Function.comp_apply, F_BR, ψMap]
        simp [basisVec4, EuclideanSpace.single]
      have hd0 : HasDerivAt (F_BR ∘ fun s : ℝ => (z_base + s • basisVec4 0, θ)) 0 0 := by
        rw [hconst]; exact hasDerivAt_const (0 : ℝ) (F_BR (z_base, θ))
      rw [hd_F.unique hd0, abs_zero]
      positivity
    · rcases hChart_θ θ with
        ⟨hΞ_sm, hΞ_maps, hJ_det, hΞ_zb, hJ_zb, hD_bd, hΓ_bd, hRpb_bd, hdRpb_bd⟩
      let Ξ_θ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s θ r_star
      let AP := adapterPullback13 a₀ k σ_s Ξ_θ
        (endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g))
        idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
      have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
        have hΓg := contDiffOn_christoffel4 hOpenU hg hdet_g
        intro s r m n; unfold riemann4 Coordinate.riemann
        exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hΓg s n r) m).sub
          (contDiffOn_pderiv4_of_isOpen hOpenU (hΓg s m r) n)).add
          (contDiffOn_sum_fin4 fun l =>
            ((hΓg s m l).mul (hΓg l n r)).sub ((hΓg s n l).mul (hΓg l m r)))
      have hBR_U_sm : ∀ s r m n : Fin 4,
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun z => endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) z s r m n) U := by
        intro s r m n; unfold endomorphAct13_4
        exact (((contDiffOn_sum_fin4 fun l => (hB_sm s l).mul (hR_sm l r m n)).sub
          (contDiffOn_sum_fin4 fun l => (hB_sm l r).mul (hR_sm s l m n))).sub
          (contDiffOn_sum_fin4 fun l => (hB_sm l m).mul (hR_sm s r l n))).sub
          (contDiffOn_sum_fin4 fun l => (hB_sm l n).mul (hR_sm s r m l))
      have hAP_d : DifferentiableAt ℝ AP z_base :=
        ((contDiffOn_adapterPullback13 ha₀ k σ_s hΞ_sm hΞ_maps hJ_det hBR_U_sm
          idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).contDiffAt
          (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
      have hline_w : HasDerivAt (fun s : ℝ => z_base + s • basisVec4 c_pb) (basisVec4 c_pb) 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 c_pb)).const_add z_base
        rwa [one_smul] at h0
      have hz0_w : z_base + (0 : ℝ) • basisVec4 c_pb = z_base := by simp
      have hAP_at : HasFDerivAt AP (fderiv ℝ AP z_base) (z_base + (0 : ℝ) • basisVec4 c_pb) := by
        rw [hz0_w]; exact hAP_d.hasFDerivAt
      have hd_AP : HasDerivAt (AP ∘ fun s : ℝ => z_base + s • basisVec4 c_pb)
          (pderiv4 c_pb AP z_base) 0 :=
        HasFDerivAt.comp_hasDerivAt (0 : ℝ) hAP_at hline_w
      have hev_eq : (F_BR ∘ fun s : ℝ => (z_base + s • basisVec4 c_pb, θ)) =ᶠ[nhds (0 : ℝ)]
          (AP ∘ fun s : ℝ => z_base + s • basisVec4 c_pb) := by
        have hcont_line : Continuous (fun s : ℝ => z_base + s • basisVec4 c_pb) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hopen_s : IsOpen {s : ℝ | z_base + s • basisVec4 c_pb ∈ dilationBox4} :=
          isOpen_dilationBox4.preimage hcont_line
        have h0_mem : (0 : ℝ) ∈ {s : ℝ | z_base + s • basisVec4 c_pb ∈ dilationBox4} := by
          change z_base + (0 : ℝ) • basisVec4 c_pb ∈ dilationBox4
          rwa [hz0_w]
        filter_upwards [hopen_s.mem_nhds h0_mem] with s hs
        set w_s := z_base + s • basisVec4 c_pb
        have hws_box : w_s ∈ dilationBox4 := hs
        have hws0 : w_s 0 = 0 := by
          change z_base 0 + s * basisVec4 c_pb 0 = 0
          rw [hzb.1, zero_add]
          have hb0 : basisVec4 c_pb 0 = 0 := by
            simp [basisVec4, EuclideanSpace.single, Ne.symm hc0]
          rw [hb0, mul_zero]
        rcases boostDilation_z0_zero_frame_eq hOpenU hOpen_S2 hO_sub hS2_O hrot_S2 hrot_O
          ha₀ hr₀ hr_lt hL₀_sm hL₀_T hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen
          hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ hΓ_nhek
          hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hdet_M k σ_s θ hr_ne hr_le hws_box hws0 with
          ⟨hΞ_ws, hJ_ws, hJi_ws⟩
        have hap_eq := (adapterPullback_eq_phaseFrame_of_fact ha₀ k σ_s hws_box hJ_ws hJi_ws).2.2
          (endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g))
          idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
        change F_BR (w_s, θ) = AP w_s
        dsimp only [AP]
        rw [hap_eq, hΞ_ws]
        dsimp only [F_BR, Function.comp_apply, ψMap, collarBRDom4]
        have hw1_pos : 0 < w_s 1 := by linarith [hws_box.2.1.1]
        have hr_eq : σ_side * Real.exp (t + Real.log (w_s 1)) = r_star * w_s 1 := by
          rw [Real.exp_add, Real.exp_log hw1_pos]; dsimp [r_star]; ring
        have hqs_S2 : sphereGraphChart k σ_s (w_s 2) (w_s 3) ∈ unitSphere2 :=
          sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hws_box.2.2])
        rw [hr_eq, unitSphereProj3_eq_self hqs_S2]
      have hderiv_eq : fderiv ℝ F_BR (z_base, θ) (basisVec4 c_pb, 0) = pderiv4 c_pb AP z_base :=
        hd_F.unique (hd_AP.congr_of_eventuallyEq hev_eq)
      rw [hderiv_eq]
      have hmulE := (collarPhaseFrameMat4_mul_inv (T := T) (Z := Z) (L₀ := L₀) (Ω_rot := Ω_rot)
        (Ψ₀ := Ψ₀) θ hr_ne hq_nsq (hdet_M r_star hr_reg_mem _ (hrot_O θ (hS2_O hq_S2)))).1
      have hbd := pderiv4_adapterPullback13_endomorphAct_le hOpenU ha₀ hCc k σ_s
        hΞ_sm hΞ_maps hg hSymm hdet_g hJ_det hzb hmulE hJ_zb c_pb (hD_bd c_pb)
        hΓ_bd hRpb_bd (hdRpb_bd c_pb) hB_sm idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
      rwa [hΞ_zb] at hbd
  have hcont_dθ : ContinuousOn
      (fun θ : ℝ => ‖fderiv ℝ F_BR (z_base, θ) (basisVec4 c_pb, 0)‖)
      (Icc (0 : ℝ) (2 * Real.pi)) := by
    let ev_c : ((Vec4 × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (basisVec4 c_pb, 0)
    have hc1 := ev_c.continuous.comp_continuousOn
      (hF_C1.continuousOn_fderiv_of_isOpen hOpenP le_rfl)
    exact continuous_norm.comp_continuousOn
      (hc1.comp (continuousOn_const.prodMk continuousOn_id)
        fun θ hθ => ⟨hzb_box, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩)
  have hint_le : |∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ F_BR (z_base, θ) (basisVec4 c_pb, 0)| ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ((131072 * C_chart ^ 8) * S_B θ) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
    exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hcont_dθ.intervalIntegrable_of_Icc Real.two_pi_pos.le)
      ((continuous_const.mul hSB_cont).intervalIntegrable 0 (2 * Real.pi))
      hpt_θ
  rw [intervalIntegral.integral_const_mul] at hint_le
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  calc (1 / (2 * Real.pi)) *
        |∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ F_BR (z_base, θ) (basisVec4 c_pb, 0)|
      ≤ (1 / (2 * Real.pi)) * ((131072 * C_chart ^ 8) * ∫ θ in (0 : ℝ)..(2 * Real.pi), S_B θ) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (131072 * C_chart ^ 8) * circleAvg S_B := by unfold circleAvg; ring

noncomputable def collarWeylBox4
    (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot r_star ψ : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (k : Fin 3) (σ_s : Bool) (idx : WaveIdx4) (w : Vec4) : ℝ :=
  collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx
    (r_star * w 1) (sphereGraphChart k σ_s (w 2) (w 3))
    (ψ - Ω_rot * r_star⁻¹ * w 0)

lemma sq_add2_le_cl (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

lemma sq_add3_le_cl (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma covDeriv13_pullback_le_of_adapter_frame
    {g : Sym2Field4} {a₀ C_chart : ℝ} (ha₀ : 0 < a₀) (hCc : 1 ≤ C_chart)
    (k : Fin 3) (σ_s : Bool) {Ξ : Vec4 → Vec4} {z_base : Vec4}
    (hzb_box : z_base ∈ dilationBox4)
    {R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : WaveIdx4 → Vec4 → ℝ}
    (hpb_eq : ∀ (e' a' b' d' : Fin 4) {w : Vec4}, w ∈ dilationBox4 →
      pullbackTensor13 Ξ R w e' a' b' d' =
        tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s w) (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹
          (fun A' B' C' F' => H (A', B', C', F') w) e' a' b' d')
    (hdH_all : ∀ idx' : WaveIdx4, DifferentiableAt ℝ (H idx') z_base)
    (hD_bd : ∀ c_pb a b : Fin 4,
      |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
      |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
      |pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
      |pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart)
    (hΓ_bd : ∀ s a b : Fin 4, |christoffel4 (pullbackSym2_4 Ξ g) z_base s a b| ≤ C_chart)
    (c_pb e' a' b' d' : Fin 4) :
    |covDeriv13_4 (pullbackSym2_4 Ξ g) (pullbackTensor13 Ξ R) z_base c_pb e' a' b' d'| ≤
      20 * C_chart ^ 5 * (∑ idx' : WaveIdx4, |H idx' z_base|) +
      C_chart ^ 4 * (∑ idx' : WaveIdx4, |pderiv4 c_pb (H idx') z_base|) := by
  have hCc_nn : 0 ≤ C_chart := by linarith
  rcases (⟨_, rfl⟩ : ∃ S0, S0 = ∑ idx' : WaveIdx4, |H idx' z_base|) with ⟨S0, hS0_def⟩
  rcases (⟨_, rfl⟩ : ∃ S1, S1 = ∑ idx' : WaveIdx4, |pderiv4 c_pb (H idx') z_base|) with
    ⟨S1, hS1_def⟩
  rw [← hS0_def, ← hS1_def]
  have hS0_nn : 0 ≤ S0 := by rw [hS0_def]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS0_sum4 : (∑ A' : Fin 4, ∑ B' : Fin 4, ∑ C' : Fin 4, ∑ F' : Fin 4,
      |H (A', B', C', F') z_base|) = S0 := by
    rw [hS0_def]; symm
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun A' _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun B' _ => ?_
    rw [Fintype.sum_prod_type]
  have hS1_sum4 : (∑ A' : Fin 4, ∑ B' : Fin 4, ∑ C' : Fin 4, ∑ F' : Fin 4,
      |pderiv4 c_pb (H (A', B', C', F')) z_base|) = S1 := by
    rw [hS1_def]; symm
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun A' _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun B' _ => ?_
    rw [Fintype.sum_prod_type]
  have hpb_zb_le : ∀ e0 a0 b0 d0 : Fin 4,
      |pullbackTensor13 Ξ R z_base e0 a0 b0 d0| ≤ C_chart ^ 4 * S0 := by
    intro e0 a0 b0 d0
    rw [hpb_eq e0 a0 b0 d0 hzb_box, ← hS0_sum4]
    exact abs_tensorFrame13_le_sum hCc_nn (fun i j => (hD_bd 0 i j).1)
      (fun i j => (hD_bd 0 i j).2.1) _ e0 a0 b0 d0
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD_sm, hDi_sm⟩
  have hdD : ∀ i j : Fin 4,
      DifferentiableAt ℝ (fun w => sphereGraphAdapterMat4 a₀ k σ_s w i j) z_base := fun i j =>
    ((hD_sm i j).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdDi : ∀ i j : Fin 4,
      DifferentiableAt ℝ (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ i j) z_base := fun i j =>
    ((hDi_sm i j).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hpd_le : |pderiv4 c_pb (fun w => pullbackTensor13 Ξ R w e' a' b' d') z_base| ≤
      4 * C_chart ^ 4 * S0 + C_chart ^ 4 * S1 := by
    have hev : (fun w => pullbackTensor13 Ξ R w e' a' b' d') =ᶠ[nhds z_base]
        (fun w => tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s w)
          (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹
          (fun A' B' C' F' => H (A', B', C', F') w) e' a' b' d') := by
      filter_upwards [isOpen_dilationBox4.mem_nhds hzb_box] with w hw
      exact hpb_eq e' a' b' d' hw
    have hp_eq : pderiv4 c_pb (fun w => pullbackTensor13 Ξ R w e' a' b' d') z_base =
        pderiv4 c_pb (fun w => tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s w)
          (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹
          (fun A' B' C' F' => H (A', B', C', F') w) e' a' b' d') z_base := by
      unfold pderiv4; rw [hev.fderiv_eq]
    rw [hp_eq]
    unfold tensorFrame13
    have hdH : ∀ A' B' C' F' : Fin 4, DifferentiableAt ℝ (H (A', B', C', F')) z_base :=
      fun A' B' C' F' => hdH_all (A', B', C', F')
    rw [pderiv4_sum_cl Finset.univ
      (fun A' _ => DifferentiableAt.fun_sum fun B' _ =>
        DifferentiableAt.fun_sum fun C' _ =>
          DifferentiableAt.fun_sum fun F' _ =>
            ((((hdDi e' A').fun_mul (hdH A' B' C' F')).fun_mul (hdD B' a')).fun_mul
              (hdD C' b')).fun_mul (hdD F' d')) c_pb]
    have hterm_le : ∀ A' B' C' F' : Fin 4,
        |pderiv4 c_pb (fun w =>
          (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ e' A' * H (A', B', C', F') w *
            sphereGraphAdapterMat4 a₀ k σ_s w B' a' *
            sphereGraphAdapterMat4 a₀ k σ_s w C' b' *
            sphereGraphAdapterMat4 a₀ k σ_s w F' d') z_base| ≤
        4 * C_chart ^ 4 * |H (A', B', C', F') z_base| +
          C_chart ^ 4 * |pderiv4 c_pb (H (A', B', C', F')) z_base| := by
      intro A' B' C' F'
      rcases (⟨_, rfl⟩ : ∃ X0, X0 = |H (A', B', C', F') z_base|) with ⟨X0, hX0⟩
      rcases (⟨_, rfl⟩ : ∃ X1, X1 = |pderiv4 c_pb (H (A', B', C', F')) z_base|) with ⟨X1, hX1⟩
      rw [← hX0, ← hX1]
      have hX0_nn : 0 ≤ X0 := by rw [hX0]; exact abs_nonneg _
      have hX1_nn : 0 ≤ X1 := by rw [hX1]; exact abs_nonneg _
      have heq_0 : (((C_chart * X0) * C_chart) * C_chart) * C_chart = C_chart ^ 4 * X0 := by ring
      have heq_1 : (((C_chart * X1) * C_chart) * C_chart) * C_chart = C_chart ^ 4 * X1 := by ring
      rw [pderiv4_mul_cl
            ((((hdDi e' A').fun_mul (hdH A' B' C' F')).fun_mul (hdD B' a')).fun_mul (hdD C' b'))
            (hdD F' d') c_pb,
        pderiv4_mul_cl (((hdDi e' A').fun_mul (hdH A' B' C' F')).fun_mul (hdD B' a'))
          (hdD C' b') c_pb,
        pderiv4_mul_cl ((hdDi e' A').fun_mul (hdH A' B' C' F')) (hdD B' a') c_pb,
        pderiv4_mul_cl (hdDi e' A') (hdH A' B' C' F') c_pb]
      have t1 : |pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ e' A') z_base *
          H (A', B', C', F') z_base * sphereGraphAdapterMat4 a₀ k σ_s z_base B' a' *
          sphereGraphAdapterMat4 a₀ k σ_s z_base C' b' *
          sphereGraphAdapterMat4 a₀ k σ_s z_base F' d'| ≤ C_chart ^ 4 * X0 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, ← hX0]
        have p1 := mul_le_mul_of_nonneg_right (hD_bd c_pb e' A').2.2.2 hX0_nn
        have p2 := mul_le_mul p1 (hD_bd c_pb B' a').1 (abs_nonneg _) (by positivity)
        have p3 := mul_le_mul p2 (hD_bd c_pb C' b').1 (abs_nonneg _) (by positivity)
        have p4 := mul_le_mul p3 (hD_bd c_pb F' d').1 (abs_nonneg _) (by positivity)
        rwa [heq_0] at p4
      have t2 : |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ e' A' *
          pderiv4 c_pb (H (A', B', C', F')) z_base *
          sphereGraphAdapterMat4 a₀ k σ_s z_base B' a' *
          sphereGraphAdapterMat4 a₀ k σ_s z_base C' b' *
          sphereGraphAdapterMat4 a₀ k σ_s z_base F' d'| ≤ C_chart ^ 4 * X1 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, ← hX1]
        have p1 := mul_le_mul_of_nonneg_right (hD_bd c_pb e' A').2.1 hX1_nn
        have p2 := mul_le_mul p1 (hD_bd c_pb B' a').1 (abs_nonneg _) (by positivity)
        have p3 := mul_le_mul p2 (hD_bd c_pb C' b').1 (abs_nonneg _) (by positivity)
        have p4 := mul_le_mul p3 (hD_bd c_pb F' d').1 (abs_nonneg _) (by positivity)
        rwa [heq_1] at p4
      have t3 : |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ e' A' * H (A', B', C', F') z_base *
          pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w B' a') z_base *
          sphereGraphAdapterMat4 a₀ k σ_s z_base C' b' *
          sphereGraphAdapterMat4 a₀ k σ_s z_base F' d'| ≤ C_chart ^ 4 * X0 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, ← hX0]
        have p1 := mul_le_mul_of_nonneg_right (hD_bd c_pb e' A').2.1 hX0_nn
        have p2 := mul_le_mul p1 (hD_bd c_pb B' a').2.2.1 (abs_nonneg _) (by positivity)
        have p3 := mul_le_mul p2 (hD_bd c_pb C' b').1 (abs_nonneg _) (by positivity)
        have p4 := mul_le_mul p3 (hD_bd c_pb F' d').1 (abs_nonneg _) (by positivity)
        rwa [heq_0] at p4
      have t4 : |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ e' A' * H (A', B', C', F') z_base *
          sphereGraphAdapterMat4 a₀ k σ_s z_base B' a' *
          pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w C' b') z_base *
          sphereGraphAdapterMat4 a₀ k σ_s z_base F' d'| ≤ C_chart ^ 4 * X0 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, ← hX0]
        have p1 := mul_le_mul_of_nonneg_right (hD_bd c_pb e' A').2.1 hX0_nn
        have p2 := mul_le_mul p1 (hD_bd c_pb B' a').1 (abs_nonneg _) (by positivity)
        have p3 := mul_le_mul p2 (hD_bd c_pb C' b').2.2.1 (abs_nonneg _) (by positivity)
        have p4 := mul_le_mul p3 (hD_bd c_pb F' d').1 (abs_nonneg _) (by positivity)
        rwa [heq_0] at p4
      have t5 : |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ e' A' * H (A', B', C', F') z_base *
          sphereGraphAdapterMat4 a₀ k σ_s z_base B' a' *
          sphereGraphAdapterMat4 a₀ k σ_s z_base C' b' *
          pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w F' d') z_base| ≤
          C_chart ^ 4 * X0 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, ← hX0]
        have p1 := mul_le_mul_of_nonneg_right (hD_bd c_pb e' A').2.1 hX0_nn
        have p2 := mul_le_mul p1 (hD_bd c_pb B' a').1 (abs_nonneg _) (by positivity)
        have p3 := mul_le_mul p2 (hD_bd c_pb C' b').1 (abs_nonneg _) (by positivity)
        have p4 := mul_le_mul p3 (hD_bd c_pb F' d').2.2.1 (abs_nonneg _) (by positivity)
        rwa [heq_0] at p4
      iterate 6 rw [add_mul]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
      refine (add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
      linarith
    calc |∑ A' : Fin 4, pderiv4 c_pb (fun w => ∑ B' : Fin 4, ∑ C' : Fin 4, ∑ F' : Fin 4,
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ e' A' * H (A', B', C', F') w *
              sphereGraphAdapterMat4 a₀ k σ_s w B' a' *
              sphereGraphAdapterMat4 a₀ k σ_s w C' b' *
              sphereGraphAdapterMat4 a₀ k σ_s w F' d') z_base|
        ≤ ∑ A' : Fin 4, ∑ B' : Fin 4, ∑ C' : Fin 4, ∑ F' : Fin 4,
            (4 * C_chart ^ 4 * |H (A', B', C', F') z_base| +
             C_chart ^ 4 * |pderiv4 c_pb (H (A', B', C', F')) z_base|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A' _ => ?_)
          rw [pderiv4_sum_cl Finset.univ
            (fun B' _ => DifferentiableAt.fun_sum fun C' _ =>
              DifferentiableAt.fun_sum fun F' _ =>
                ((((hdDi e' A').fun_mul (hdH A' B' C' F')).fun_mul (hdD B' a')).fun_mul
                  (hdD C' b')).fun_mul (hdD F' d')) c_pb]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B' _ => ?_)
          rw [pderiv4_sum_cl Finset.univ
            (fun C' _ => DifferentiableAt.fun_sum fun F' _ =>
              ((((hdDi e' A').fun_mul (hdH A' B' C' F')).fun_mul (hdD B' a')).fun_mul
                (hdD C' b')).fun_mul (hdD F' d')) c_pb]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C' _ => ?_)
          rw [pderiv4_sum_cl Finset.univ
            (fun F' _ =>
              ((((hdDi e' A').fun_mul (hdH A' B' C' F')).fun_mul (hdD B' a')).fun_mul
                (hdD C' b')).fun_mul (hdD F' d')) c_pb]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun F' _ => hterm_le A' B' C' F')
      _ = 4 * C_chart ^ 4 * S0 + C_chart ^ 4 * S1 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hS0_sum4, hS1_sum4]
  unfold covDeriv13_4
  have heq_g : C_chart * (C_chart ^ 4 * S0) = C_chart ^ 5 * S0 := by ring
  have hg_sum : ∀ (fΓ fW : Fin 4 → ℝ),
      (∀ l, |fΓ l| ≤ C_chart) → (∀ l, |fW l| ≤ C_chart ^ 4 * S0) →
      |∑ l : Fin 4, fΓ l * fW l| ≤ 4 * (C_chart ^ 5 * S0) := by
    intro fΓ fW hf1 hf2
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 5 * S0) fun l _ => ?_).trans
      (by simp)
    rw [abs_mul]
    have p := mul_le_mul (hf1 l) (hf2 l) (abs_nonneg _) hCc_nn
    rwa [heq_g] at p
  have g1 := hg_sum (fun l => christoffel4 (pullbackSym2_4 Ξ g) z_base e' c_pb l)
    (fun l => pullbackTensor13 Ξ R z_base l a' b' d')
    (fun l => hΓ_bd e' c_pb l) (fun l => hpb_zb_le l a' b' d')
  have g2 := hg_sum (fun l => christoffel4 (pullbackSym2_4 Ξ g) z_base l c_pb a')
    (fun l => pullbackTensor13 Ξ R z_base e' l b' d')
    (fun l => hΓ_bd l c_pb a') (fun l => hpb_zb_le e' l b' d')
  have g3 := hg_sum (fun l => christoffel4 (pullbackSym2_4 Ξ g) z_base l c_pb b')
    (fun l => pullbackTensor13 Ξ R z_base e' a' l d')
    (fun l => hΓ_bd l c_pb b') (fun l => hpb_zb_le e' a' l d')
  have g4 := hg_sum (fun l => christoffel4 (pullbackSym2_4 Ξ g) z_base l c_pb d')
    (fun l => pullbackTensor13 Ξ R z_base e' a' b' l)
    (fun l => hΓ_bd l c_pb d') (fun l => hpb_zb_le e' a' b' l)
  have hC45 : C_chart ^ 4 ≤ C_chart ^ 5 := pow_le_pow_right₀ hCc (by omega)
  have h4S0 : 4 * C_chart ^ 4 * S0 ≤ 4 * C_chart ^ 5 * S0 := by
    have hm := mul_le_mul_of_nonneg_right hC45 hS0_nn
    linarith
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
  linarith

/-- Integrated squared Weyl components. The fluctuation is controlled by
the wave profiles, the average by the transport profiles. -/
lemma collarWeylRaw_l2_le
    {U : Set Vec4} {g A_aux : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    (hOpenU : IsOpen U)
    {Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 O_reg : Set Vec3}
    (hOpen_S2 : IsOpen O_S2) (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_S2 : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {Ω_rot a₀ r₀ r_reg C_geom b t y φ r_star : ℝ} {q : Vec3}
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hCg_nn : 0 ≤ C_geom)
    (hr_r0_mem : r_star ∈ Ioo (-r₀) r₀) (hr_reg_mem : r_star ∈ Ioo (-r_reg) r_reg)
    (hr_ne : r_star ≠ 0) (hq_S2 : q ∈ unitSphere2)
    (C : VarCoeffSphereWaveCoeffs b)
    (W : Fin 256 → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U_tr : Fin 480 → UncutoffTransportProfile4D)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hΦT_zero : ∀ z ∈ U, ΦT 0 z = z)
    (hΦT_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s z σ) (T z σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ z ∈ U, ΦZ 0 z = z)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ z ∈ U, ΦZ (θ₁ + θ₂) z = ΦZ θ₁ (ΦZ θ₂ z))
    (hΦZ_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ z σ) (Z z σ) 0)
    (hΦZ_per : ∀ x ∈ U, ΦZ (2 * Real.pi) x = x)
    (hFlows : ∀ s θ : ℝ, ∀ z ∈ U, ΦT s (ΦZ θ z) = ΦZ θ (ΦT s z))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hdet_M : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0)
    (hE0_c : ∀ a b : Fin 4,
      Continuous (fun ψ => collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ a b))
    (hEi0_c : ∀ a b : Fin 4,
      Continuous (fun ψ => collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ a b))
    (hBg_R0 : ∀ (ψ : ℝ) (E_i A' B' C' : Fin 4),
      |tensorFrame13 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
        (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
        (riemann4 g (ΦZ ψ (Ψ₀ r_star q))) E_i A' B' C'| ≤ C_geom)
    (hWraw_cont : ∀ idx' : WaveIdx4,
      Continuous (fun ψ : ℝ => collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ))
    (hraw_tr_cont : ∀ tidx : TransportIdx4,
      Continuous (fun θ : ℝ => collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r_star q θ))
    (hD_cont_ψ : Continuous (fun ψ : ℝ => uncutoffVarSystemJetDensity4D W U_tr t y φ ψ))
    (hU_pt_le_J : ∀ (tidx : TransportIdx4) (θ : ℝ),
      (collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r_star q θ) ^ 2 ≤
        ∑ j : Fin 480, ((U_tr j).u t y φ θ) ^ 2)
    (hw_fluct_eq : ∀ (idx' : WaveIdx4) (ψ : ℝ),
      (W (waveIdxEquiv idx')).w t y φ ψ =
        circleFluct (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q) ψ) :
    let J_int : ℝ := ∫ ψ in (0 : ℝ)..(2 * Real.pi), uncutoffVarSystemJetDensity4D W U_tr t y φ ψ
    (∫ ψ in (0 : ℝ)..(2 * Real.pi),
      ∑ idx' : WaveIdx4, (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2) ≤
      (256 * (2 + 8192 * C_geom ^ 2)) * J_int := by
  intro J_int
  have hS2_S2 : unitSphere2 ⊆ O_S2 := Subset.trans hS2_O hO_sub
  have hq_nsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0 := by
    rw [unitSphere2_sq_sum hq_S2]; exact one_ne_zero
  have hW_idx_int_le : ∀ idx' : WaveIdx4,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2) ≤
      (2 + 8192 * C_geom ^ 2) * J_int := by
    intro idx'
    have hpyth := (phaseFrame_weyl_circleAvg_eq_and_l2_bound hOpenU hOpen_S2
      ha₀ hr₀ hCg_nn hg hdet_g hZ hA
      hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
      hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_S2 hΦZ_per hr_r0_mem hr_ne (hS2_S2 hq_S2) hq_nsq
      (fun α => hdet_M r_star hr_reg_mem _ (hrot_O α (hS2_O hq_S2)))
      hE0_c hEi0_c hBg_R0
      idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2).2.2
    have hW_fn0 : (fun ψ : ℝ =>
        tensorFrame13 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
          (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
          (ikModifiedCurvature4 g Z A_aux (ΦZ ψ (Ψ₀ r_star q)))
          idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2) =
        collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q := by
      ext ψ; unfold collarWeylRaw4
      rw [hΨ₀_eq ψ r_star hr_r0_mem q (hS2_S2 hq_S2)]
    rw [hW_fn0] at hpyth
    have hfl_int_le : (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (circleFluct (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q) ψ) ^ 2) ≤ J_int := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (((hWraw_cont idx').sub continuous_const).pow 2 |>.intervalIntegrable 0 (2 * Real.pi))
        (hD_cont_ψ.intervalIntegrable 0 (2 * Real.pi)) fun ψ _ => ?_
      rw [← hw_fluct_eq idx' ψ]
      have h1 : ((W (waveIdxEquiv idx')).w t y φ ψ) ^ 2 ≤
          uncutoffVarWaveModeJet4D (W (waveIdxEquiv idx')) t y φ ψ := by
        unfold uncutoffVarWaveModeJet4D
        have hws_nn : 0 ≤ C.Ω_rot ^ 2 * Real.exp (-2 * t) *
            ((W (waveIdxEquiv idx')).ws t y φ ψ) ^ 2 := by positivity
        have hdt_nn := sq_nonneg (uncutoffVarWaveDt4D (W (waveIdxEquiv idx')) t y φ ψ)
        have hwy_nn := sq_nonneg ((W (waveIdxEquiv idx')).wy_norm t y φ ψ)
        have hwp_nn := sq_nonneg ((W (waveIdxEquiv idx')).wp_norm t y φ ψ)
        linarith only [hws_nn, hdt_nn, hwy_nn, hwp_nn]
      have h2 : uncutoffVarWaveModeJet4D (W (waveIdxEquiv idx')) t y φ ψ ≤
          uncutoffVarSystemJetDensity4D W U_tr t y φ ψ := by
        have hs := Finset.single_le_sum
          (f := fun l : Fin 256 => uncutoffVarWaveModeJet4D (W l) t y φ ψ)
          (fun l _ => uncutoffVarWaveModeJet4D_nonneg (W l) t y φ ψ)
          (Finset.mem_univ (waveIdxEquiv idx'))
        unfold uncutoffVarSystemJetDensity4D
        have hu_nn : 0 ≤ ∑ j : Fin 480, ((U_tr j).u t y φ ψ) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith only [hs, hu_nn]
      exact h1.trans h2
    have hB_int_le : ∀ P Q : Fin 4,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (tensorFrame11 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
            (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
            (ikDeformB4 g Z A_aux (ΦZ ψ (Ψ₀ r_star q))) P Q) ^ 2) ≤ J_int := by
      intro P Q
      have hB_fn : ∀ ψ : ℝ,
          tensorFrame11 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
            (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
            (ikDeformB4 g Z A_aux (ΦZ ψ (Ψ₀ r_star q))) P Q =
          collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r_star q ψ := by
        intro ψ; unfold collarTransportRaw4
        rw [hΨ₀_eq ψ r_star hr_r0_mem q (hS2_S2 hq_S2)]
      simp_rw [hB_fn]
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (((hraw_tr_cont (Sum.inl (P, Q))).pow 2).intervalIntegrable 0 (2 * Real.pi))
        (hD_cont_ψ.intervalIntegrable 0 (2 * Real.pi)) fun ψ _ => ?_
      refine (hU_pt_le_J (Sum.inl (P, Q)) ψ).trans ?_
      unfold uncutoffVarSystemJetDensity4D
      have hw_nn : 0 ≤ ∑ l : Fin 256, uncutoffVarWaveModeJet4D (W l) t y φ ψ :=
        Finset.sum_nonneg fun l _ => uncutoffVarWaveModeJet4D_nonneg (W l) t y φ ψ
      linarith only [hw_nn]
    have hsum_B : (∑ P : Fin 4, ∑ Q : Fin 4,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (tensorFrame11 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
            (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
            (ikDeformB4 g Z A_aux (ΦZ ψ (Ψ₀ r_star q))) P Q) ^ 2)) ≤ 16 * J_int := by
      refine (Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun Q _ => hB_int_le P Q).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]; linarith only
    have hm := mul_le_mul_of_nonneg_left hsum_B (by positivity : (0 : ℝ) ≤ 512 * C_geom ^ 2)
    linarith only [hpyth, hfl_int_le, hm]
  rw [intervalIntegral.integral_finsetSum
    (f := fun idx' ψ => (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2)
    fun idx' _ => ((hWraw_cont idx').pow 2).intervalIntegrable 0 (2 * Real.pi)]
  refine (Finset.sum_le_sum fun idx' _ => hW_idx_int_le idx').trans ?_
  have hc : (Fintype.card WaveIdx4 : ℝ) = 256 := by
    simp only [WaveIdx4, Fintype.card_prod, Fintype.card_fin]; norm_num
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  linarith only

/-- The low order transport components and their phase average are bounded
by the same system energy as the Weyl modes. -/
lemma collarTransport_circleAvg_l2_le
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4} {Ψ₀ : ℝ → Vec3 → Vec4}
    {Ω_rot C_B3 b t y φ r_star : ℝ} {q : Vec3} (hCB3_nn : 0 ≤ C_B3)
    (C : VarCoeffSphereWaveCoeffs b)
    (W : Fin 256 → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U_tr : Fin 480 → UncutoffTransportProfile4D)
    (hraw_tr_cont : ∀ tidx : TransportIdx4,
      Continuous (fun θ : ℝ => collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r_star q θ))
    (hD_cont_ψ : Continuous (fun ψ : ℝ => uncutoffVarSystemJetDensity4D W U_tr t y φ ψ))
    (hU_pt_le_J : ∀ (tidx : TransportIdx4) (θ : ℝ),
      (collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r_star q θ) ^ 2 ≤
        ∑ j : Fin 480, ((U_tr j).u t y φ θ) ^ 2) :
    let J_int : ℝ := ∫ ψ in (0 : ℝ)..(2 * Real.pi), uncutoffVarSystemJetDensity4D W U_tr t y φ ψ
    let S_B : ℝ → ℝ := fun θ =>
      (∑ P : Fin 4, ∑ Q : Fin 4,
        |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r_star q θ|) +
      (∑ P : Fin 4, ∑ C_k : Fin 4, ∑ Q : Fin 4,
        |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inr (Sum.inl (C_k, P, Q))) r_star q θ|)
    (∀ θ : ℝ,
      (∑ P : Fin 4, ∑ Q : Fin 4,
        |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r_star q θ|) ^ 2 ≤
        256 * uncutoffVarSystemJetDensity4D W U_tr t y φ θ) ∧
    2 * Real.pi * (C_B3 * (circleAvg S_B) ^ 2) ≤ (C_B3 * 8704) * J_int := by
  intro J_int S_B
  have hB0_sq_le : ∀ θ : ℝ,
      (∑ P : Fin 4, ∑ Q : Fin 4,
        |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r_star q θ|) ^ 2 ≤
        256 * uncutoffVarSystemJetDensity4D W U_tr t y φ θ := by
    intro θ
    have s1 := sq_sum_univ_le_card_mul_sum_sq (fun pq : Fin 4 × Fin 4 =>
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl pq) r_star q θ|)
    have hcard2 : (Fintype.card (Fin 4 × Fin 4) : ℝ) = 16 := by simp
    rw [hcard2, Fintype.sum_prod_type] at s1
    simp only [sq_abs, Fintype.sum_prod_type] at s1
    have s2 : (∑ P : Fin 4, ∑ Q : Fin 4,
        (collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r_star q θ) ^ 2) ≤
        16 * ∑ j : Fin 480, ((U_tr j).u t y φ θ) ^ 2 := by
      refine (Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun Q _ =>
        hU_pt_le_J (Sum.inl (P, Q)) θ).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]; linarith only
    have hU_le_D : (∑ j : Fin 480, ((U_tr j).u t y φ θ) ^ 2) ≤
        uncutoffVarSystemJetDensity4D W U_tr t y φ θ := by
      unfold uncutoffVarSystemJetDensity4D
      have hw_nn : 0 ≤ ∑ l : Fin 256, uncutoffVarWaveModeJet4D (W l) t y φ θ :=
        Finset.sum_nonneg fun l _ => uncutoffVarWaveModeJet4D_nonneg (W l) t y φ θ
      linarith only [hw_nn]
    linarith only [s1, s2, hU_le_D]
  have hSB_cont : Continuous S_B := by
    dsimp only [S_B]
    exact (continuous_finsetSum Finset.univ fun P _ =>
      continuous_finsetSum Finset.univ fun Q _ =>
        continuous_abs.comp (hraw_tr_cont (Sum.inl (P, Q)))).add
      (continuous_finsetSum Finset.univ fun P _ =>
        continuous_finsetSum Finset.univ fun C_k _ =>
          continuous_finsetSum Finset.univ fun Q _ =>
            continuous_abs.comp (hraw_tr_cont (Sum.inr (Sum.inl (C_k, P, Q)))))
  have hI3_le : 2 * Real.pi * (C_B3 * (circleAvg S_B) ^ 2) ≤ (C_B3 * 8704) * J_int := by
    have hSB_sq_le : ∀ θ : ℝ,
        (S_B θ) ^ 2 ≤ 8704 * uncutoffVarSystemJetDensity4D W U_tr t y φ θ := by
      intro θ
      dsimp only [S_B]
      set B0 := ∑ P : Fin 4, ∑ Q : Fin 4,
        |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r_star q θ|
      set B1 := ∑ P : Fin 4, ∑ C_k : Fin 4, ∑ Q : Fin 4,
        |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inr (Sum.inl (C_k, P, Q))) r_star q θ|
      have h2 := sq_add2_le_cl B0 B1
      have hB0 := hB0_sq_le θ
      have hB1 : B1 ^ 2 ≤ 4096 * uncutoffVarSystemJetDensity4D W U_tr t y φ θ := by
        dsimp only [B1]
        have s1 := sq_sum_univ_le_card_mul_sum_sq (fun pcq : Fin 4 × Fin 4 × Fin 4 =>
          |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
            (Sum.inr (Sum.inl (pcq.2.1, pcq.1, pcq.2.2))) r_star q θ|)
        have hcard3 : (Fintype.card (Fin 4 × Fin 4 × Fin 4) : ℝ) = 64 := by simp
        rw [hcard3, Fintype.sum_prod_type] at s1
        simp only [sq_abs, Fintype.sum_prod_type] at s1
        have s2 : (∑ P : Fin 4, ∑ C_k : Fin 4, ∑ Q : Fin 4,
            (collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
              (Sum.inr (Sum.inl (C_k, P, Q))) r_star q θ) ^ 2) ≤
            64 * ∑ j : Fin 480, ((U_tr j).u t y φ θ) ^ 2 := by
          refine (Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun C_k _ =>
            Finset.sum_le_sum fun Q _ =>
              hU_pt_le_J (Sum.inr (Sum.inl (C_k, P, Q))) θ).trans ?_
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]; linarith only
        have hU_le_D : (∑ j : Fin 480, ((U_tr j).u t y φ θ) ^ 2) ≤
            uncutoffVarSystemJetDensity4D W U_tr t y φ θ := by
          unfold uncutoffVarSystemJetDensity4D
          have hw_nn : 0 ≤ ∑ l : Fin 256, uncutoffVarWaveModeJet4D (W l) t y φ θ :=
            Finset.sum_nonneg fun l _ => uncutoffVarWaveModeJet4D_nonneg (W l) t y φ θ
          linarith only [hw_nn]
        linarith only [s1, s2, hU_le_D]
      linarith only [h2, hB0, hB1]
    have hcs := circleAvg_sq_mul_two_pi_le_l2 hSB_cont
    have hint_SB : (∫ θ in (0 : ℝ)..(2 * Real.pi), (S_B θ) ^ 2) ≤ 8704 * J_int := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
        ((hSB_cont.pow 2).intervalIntegrable 0 (2 * Real.pi))
        ((continuous_const.mul hD_cont_ψ).intervalIntegrable 0 (2 * Real.pi))
        fun θ _ => hSB_sq_le θ
    have h1 : 2 * Real.pi * (circleAvg S_B) ^ 2 ≤ 8704 * J_int := hcs.trans hint_SB
    calc 2 * Real.pi * (C_B3 * (circleAvg S_B) ^ 2)
        = C_B3 * (2 * Real.pi * (circleAvg S_B) ^ 2) := by ring
      _ ≤ C_B3 * (8704 * J_int) := mul_le_mul_of_nonneg_left h1 hCB3_nn
      _ = (C_B3 * 8704) * J_int := by ring
  exact ⟨hB0_sq_le, hI3_le⟩

/-- **Part 4C-2 Main Bound**: `S¹`-integrated `L²` control of every boosted phase-frame covariant
derivative `(∇ W_IK)_E(σ_side e^t, sphereChart2 y φ, ψ)_{F_i A B C_i D_i}` by
`C_dW * ∫_0^{2π} uncutoffVarSystemJetDensity4D W U_tr t y φ ψ dψ`, together with continuity in `ψ`. -/
theorem phaseFrame_covDeriv_weyl_l2_bound
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 O_reg : Set Vec3}
    (hOpen_S2 : IsOpen O_S2) (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_S2 : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {σ_side Ω_rot a₀ r₀ r_reg r_geom C_chart C_geom b b_ext : ℝ}
    (hσ : σ_side ^ 2 = 1) (hΩ : Ω_rot ≠ 0)
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hr_lt : r_reg ≤ r₀)
    (hrg_le : r_geom ≤ r_reg / 27)
    (hCc : 1 ≤ C_chart) (hCg : 1 ≤ C_geom)
    (hb0 : b ≤ 0) (hb_rg : Real.exp b ≤ r_geom / 2)
    (hb_ext : b + 1 / 2 < b_ext) (hb_reg : Real.exp b_ext ≤ r_reg)
    (C : VarCoeffSphereWaveCoeffs b)
    (hC_σ : C.σ_side = σ_side) (hC_Ω : C.Ω_rot = Ω_rot)
    {q_diff : ℝ → ℝ → ℝ}
    (hwp_decomp : ∀ t y : ℝ, C.wp t y = C.ayy t y + (1 - y ^ 2) * q_diff t y)
    (hqdiff_cont : Continuous (Function.uncurry q_diff))
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hL₀_T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hA_ΦT : ∀ s : ℝ, ∀ x ∈ U, ∀ μ ν : Fin 4, pullbackSym2_4 (ΦT s) A_aux x μ ν = A_aux x μ ν)
    (hKillT : IsKillingField4 T g U)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ z ∈ U, ΦT 0 z = z)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ z ∈ U, ΦT (s₁ + s₂) z = ΦT s₁ (ΦT s₂ z))
    (hΦT_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s z σ) (T z σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ z ∈ U, ΦZ 0 z = z)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ z ∈ U, ΦZ (θ₁ + θ₂) z = ΦZ θ₁ (ΦZ θ₂ z))
    (hΦZ_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ z σ) (Z z σ) 0)
    (hΦZ_per : ∀ x ∈ U, ΦZ (2 * Real.pi) x = x)
    (hFlows : ∀ s θ : ℝ, ∀ z ∈ U, ΦT s (ΦZ θ z) = ΦZ θ (ΦT s z))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hdet_M : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0)
    (hM_sm : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hChart : ∀ {r_star : ℝ}, r_star ∈ Icc (-r_geom) r_geom → r_star ≠ 0 →
      ∀ (ψ : ℝ) (k : Fin 3) (σ_s : Bool) {z_base : Vec4}, z_base ∈ dilationBaseSlice4 →
        let Ξ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star
        let g_pb := pullbackSym2_4 Ξ g
        let q := sphereGraphChart k σ_s (z_base 2) (z_base 3)
        ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4 ∧
        MapsTo Ξ dilationBox4 U ∧
        (∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0) ∧
        Ξ z_base = Ψ₀ r_star (rotZ3 ψ q) ∧
        jacobianMat4 Ξ z_base =
          collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ *
            sphereGraphAdapterMat4 a₀ k σ_s z_base ∧
        (∀ c_pb a b : Fin 4,
          |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
          |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
          |pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
          |pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart) ∧
        (∀ s a b : Fin 4, |christoffel4 g_pb z_base s a b| ≤ C_chart) ∧
        (∀ s r m n : Fin 4, |riemann4 g_pb z_base s r m n| ≤ C_chart) ∧
        (∀ c_pb s r m n : Fin 4,
          |covDeriv13_4 g_pb (riemann4 g_pb) z_base c_pb s r m n| ≤ C_chart))
    (hRiem_E_bd : ∀ {r_star : ℝ}, r_star ∈ Icc (-r_geom) r_geom → r_star ≠ 0 →
      ∀ {q : Vec3}, q ∈ unitSphere2 → ∀ (ψ : ℝ) (E_i A' B' C' : Fin 4),
        |tensorFrame13 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
          (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
          (riemann4 g (ΦZ ψ (Ψ₀ r_star q))) E_i A' B' C'| ≤ C_geom)
    (hFW_C2 : ∀ i : Fin 256,
      ContDiffOn ℝ 2
        (fun p : DomVec3Phase =>
          collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i p.1 p.2.1 p.2.2)
        (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    (hFW_per : ∀ i : Fin 256, ∀ t < b_ext, ∀ q ∈ openSphereShell3, ∀ ψ : ℝ,
      collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q (ψ + 2 * Real.pi) =
        collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q ψ)
    (hFW_mean : ∀ i : Fin 256, ∀ t ≤ b, ∀ q ∈ unitSphere2,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q ψ) = 0)
    (hFU_C1 : ∀ j : Fin 480,
      ContDiffOn ℝ 1
        (fun p : DomVec3Phase =>
          collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side j p.1 p.2.1 p.2.2)
        (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    (W : Fin 256 → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U_tr : Fin 480 → UncutoffTransportProfile4D)
    (hW_def : ∀ i : Fin 256,
      W i = mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C
        (collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i)
        hb_ext isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
        hwp_decomp hqdiff_cont (hFW_C2 i) (hFW_per i) (hFW_mean i))
    (hU_def : ∀ j : Fin 480,
      U_tr j = mkUncutoffTransportProfile4D_of_C1Vec3Phase
        (collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side j)
        hb_ext isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3 (hFU_C1 j)) :
    ∃ C_dW : ℝ, 0 ≤ C_dW ∧
      ∀ {t : ℝ}, t ≤ b → ∀ {y : ℝ}, y ∈ Ioo (-1 : ℝ) 1 → ∀ (φ : ℝ) (F_i A B C_i D_i : Fin 4),
        Continuous (fun ψ : ℝ =>
          covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀
            (σ_side * Real.exp t) (sphereChart2 y φ) ψ F_i A B C_i D_i) ∧
        (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀
            (σ_side * Real.exp t) (sphereChart2 y φ) ψ F_i A B C_i D_i) ^ 2) ≤
          C_dW *
            (∫ ψ in (0 : ℝ)..(2 * Real.pi),
              uncutoffVarSystemJetDensity4D W U_tr t y φ ψ) := by
  have hS2_S2 : unitSphere2 ⊆ O_S2 := Subset.trans hS2_O hO_sub
  have hCΩ_ne : C.Ω_rot ≠ 0 := hC_Ω.symm ▸ hΩ
  let C_dt : ℝ := 1 + |C.Ω_rot| + C.K₀ + C.K_var
  let K_jet : ℝ := 18 + 3 * (1 + C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 + C.K_var ^ 2)
  let A_1 : ℝ := 20480 * C_chart ^ 10
  let A_2 : ℝ := 256 * C_chart ^ 9
  let A_3 : ℝ := (256 * 1024 * 131072 : ℝ) * C_chart ^ 17
  let C_dW : ℝ :=
    3 * A_1 ^ 2 * 256 * (256 * (2 + 8192 * C_geom ^ 2)) +
    3 * A_2 ^ 2 * 4096 * K_jet +
    3 * A_3 ^ 2 * 8704
  have hCdW_nn : 0 ≤ C_dW := by
    have hCc_nn : 0 ≤ C_chart := by linarith
    have hCg_nn : 0 ≤ C_geom := by linarith
    have hKj_nn : 0 ≤ K_jet := by
      dsimp only [K_jet, C_dt]; positivity
    dsimp only [C_dW, A_1, A_2, A_3]; positivity
  refine ⟨C_dW, hCdW_nn, ?_⟩
  intro t ht y hy φ F_i A B C_i D_i
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hσ_abs : |σ_side| = 1 := sq_eq_one_iff.mp hσ |>.elim
    (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  have hσ_ne : σ_side ≠ 0 := by intro h0; rw [h0] at hσ; norm_num at hσ
  let r_star : ℝ := σ_side * Real.exp t
  have hr_ne : r_star ≠ 0 := mul_ne_zero hσ_ne (Real.exp_pos t).ne'
  have hr_abs : |r_star| = Real.exp t := by
    dsimp [r_star]; rw [abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos t)]
  have hexp_le_b : Real.exp t ≤ Real.exp b := Real.exp_le_exp.mpr ht
  have hr_le_rg2 : |r_star| ≤ r_geom / 2 := by rw [hr_abs]; exact le_trans hexp_le_b hb_rg
  have hrg_pos : 0 < r_geom := by
    have h1 : 0 < Real.exp t := Real.exp_pos t
    linarith [hr_abs]
  have hr_mem_rg : r_star ∈ Icc (-r_geom) r_geom :=
    abs_le.mp (le_trans hr_le_rg2 (by linarith))
  have hr_reg_pos : 0 < r_reg := by linarith
  have hr_le3 : Real.exp t ≤ r_reg / 3 := by
    have h1 : Real.exp t ≤ r_geom / 2 := le_trans hexp_le_b hb_rg
    linarith
  have hr_le3' : |r_star| ≤ r_reg / 3 := by rwa [hr_abs]
  have hr_reg_mem : r_star ∈ Ioo (-r_reg) r_reg :=
    abs_lt.mp (by rw [hr_abs]; linarith)
  have hr_r0_mem : r_star ∈ Ioo (-r₀) r₀ :=
    ⟨by linarith [hr_reg_mem.1], by linarith [hr_reg_mem.2]⟩
  let q : Vec3 := sphereChart2 y φ
  have hq_S2 : q ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy_c φ
  have hq_nsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0 := by
    rw [unitSphere2_sq_sum hq_S2]; exact one_ne_zero
  rcases exists_sphereGraphChart_of_mem_unitSphere2 hq_S2 with ⟨k, σ_s, ξ₁, ξ₂, hξ, hq_eq⟩
  let z_base : Vec4 := mkVec4 0 1 ξ₁ ξ₂
  have hzb : z_base ∈ dilationBaseSlice4 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [z_base, mkVec4, hξ]
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hzb_q : sphereGraphChart k σ_s (z_base 2) (z_base 3) = q := by
    simpa [z_base, mkVec4] using hq_eq
  -- 1. Continuity of ψ ↦ covWeylPhase4 ... r_star q ψ F_i A B C_i D_i
  have hcovW_cont : Continuous (fun ψ : ℝ =>
      covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ F_i A B C_i D_i) := by
    let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
    rcases contDiffOn_collarPhaseFrame_and_xMap_on_dom hO_sub hS2_O hσ hr_lt hb_reg
      hΨ₀_sm hΨ₀_U hM_sm hMinv_sm with ⟨_, hxMap_sm, hxMap_maps, hE_sm, hEi_sm⟩
    have hW_sm := (contDiffOn_ikSystem_on_open hOpenU hg hdet_g hZ hL₀_sm hA).2.2.2.2.2.2
    have hΓ_sm := contDiffOn_christoffel4 hOpenU hg hdet_g
    have hcovW_U : ∀ α σ ρ μ ν : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => covDeriv13_4 g (ikModifiedCurvature4 g Z A_aux) z α σ ρ μ ν) U := by
      intro α σ ρ μ ν; unfold covDeriv13_4
      exact ((((contDiffOn_pderiv4_of_isOpen hOpenU (hW_sm σ ρ μ ν) α).add
        (contDiffOn_sum_fin4 fun l => (hΓ_sm σ α l).mul (hW_sm l ρ μ ν))).sub
        (contDiffOn_sum_fin4 fun l => (hΓ_sm l α ρ).mul (hW_sm σ l μ ν))).sub
        (contDiffOn_sum_fin4 fun l => (hΓ_sm l α μ).mul (hW_sm σ ρ l ν))).sub
        (contDiffOn_sum_fin4 fun l => (hΓ_sm l α ν).mul (hW_sm σ ρ μ l))
    have hmap : Continuous (fun ψ : ℝ => (t, q, ψ)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hpt_dom : ∀ ψ : ℝ, (t, q, ψ) ∈ Dom := fun _ =>
      ⟨lt_of_le_of_lt ht (by linarith), unitSphere2_subset_openSphereShell3 hq_S2, trivial⟩
    have hE_c : ∀ a b : Fin 4,
        Continuous (fun ψ : ℝ => collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ a b) := by
      intro a b
      refine ((hE_sm a b).continuousOn.comp_continuous hmap hpt_dom).congr fun ψ => ?_
      dsimp only [Function.comp_apply, r_star]; rw [unitSphereProj3_eq_self hq_S2]
    have hEi_c : ∀ a b : Fin 4,
        Continuous (fun ψ : ℝ => collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ a b) := by
      intro a b
      refine ((hEi_sm a b).continuousOn.comp_continuous hmap hpt_dom).congr fun ψ => ?_
      dsimp only [Function.comp_apply, r_star]; rw [unitSphereProj3_eq_self hq_S2]
    have hcW_c : ∀ α σ ρ μ ν : Fin 4,
        Continuous (fun ψ : ℝ =>
          covDeriv13_4 g (ikModifiedCurvature4 g Z A_aux) (Ψ₀ r_star (rotZ3 ψ q)) α σ ρ μ ν) := by
      intro α σ ρ μ ν
      refine (((hcovW_U α σ ρ μ ν).comp hxMap_sm hxMap_maps).continuousOn.comp_continuous
        hmap hpt_dom).congr fun ψ => ?_
      dsimp only [Function.comp_apply, r_star]; rw [unitSphereProj3_eq_self hq_S2]
    unfold covWeylPhase4 tensorFrame13
    exact continuous_finsetSum Finset.univ fun α _ =>
      (hE_c α F_i).mul
        (continuous_finsetSum Finset.univ fun σ _ =>
          continuous_finsetSum Finset.univ fun ρ _ =>
            continuous_finsetSum Finset.univ fun μ _ =>
              continuous_finsetSum Finset.univ fun ν _ =>
                ((((hEi_c A σ).mul (hcW_c α σ ρ μ ν)).mul (hE_c ρ B)).mul (hE_c μ C_i)).mul
                  (hE_c ν D_i))
  refine ⟨hcovW_cont, ?_⟩
  -- 2. Pointwise bound on |covWeylPhase4 ... ψ| at each ψ : ℝ
  let S_B : ℝ → ℝ := fun θ =>
    (∑ P : Fin 4, ∑ Q : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r_star q θ|) +
    (∑ P : Fin 4, ∑ C_k : Fin 4, ∑ Q : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inr (Sum.inl (C_k, P, Q))) r_star q θ|)
  have hAvgBR_all : ∀ idx' : WaveIdx4,
      DifferentiableAt ℝ (collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx') z_base ∧
      ∀ c_pb : Fin 4,
        |pderiv4 c_pb (collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx') z_base| ≤
          (131072 * C_chart ^ 8) * circleAvg S_B := by
    intro idx'
    have hbd := pderiv4_avgBR_on_dilationBaseSlice_le hOpenU hOpen_S2 hO_sub hS2_O hrot_S2 hrot_O
      hσ ha₀ hr₀ hr_lt hCc hb_ext hb_reg ht hr_le3 hg hSymm hdet_g hZ hL₀_sm hL₀_T hA
      hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen
      hFlows hΓ_bds hΓ_ΦZ hΓ_nhek hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hdet_M hM_sm hMinv_sm
      k σ_s hzb (fun θ => hChart hr_mem_rg hr_ne θ k σ_s hzb) idx'
    simpa only [hzb_q] using hbd
  -- Equivalence of collarWeylBox4 with FW ∘ dilationWaveCurve4 + collarAvgBRBox4 on dilationBox4
  have hWbox_decomp : ∀ (ψ : ℝ) (idx' : WaveIdx4) {w : Vec4}, w ∈ dilationBox4 →
      collarWeylBox4 g T Z L₀ A_aux Ω_rot r_star ψ Ψ₀ k σ_s idx' w =
        ((fun p : DomVec3Phase =>
          collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx') p.1 p.2.1 p.2.2) ∘
          dilationWaveCurve4 t ψ Ω_rot r_star k σ_s) w +
        collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx' w := by
    intro ψ idx' w hw
    have hw1_pos : 0 < w 1 := by linarith [hw.2.1.1]
    have hw1_lt : w 1 < 3 / 2 := hw.2.1.2
    let r_w := r_star * w 1
    let q_w := sphereGraphChart k σ_s (w 2) (w 3)
    have hrw_ne : r_w ≠ 0 := mul_ne_zero hr_ne hw1_pos.ne'
    have hrw_rg : r_w ∈ Icc (-r_geom) r_geom := by
      refine abs_le.mp ?_
      dsimp [r_w]
      rw [abs_mul, abs_of_pos hw1_pos]
      calc |r_star| * w 1 ≤ (r_geom / 2) * (3 / 2) :=
            mul_le_mul hr_le_rg2 hw1_lt.le hw1_pos.le (by linarith)
        _ ≤ r_geom := by linarith
    have hrw_reg : r_w ∈ Ioo (-r_reg) r_reg := by
      refine abs_lt.mp ?_
      have h1 : |r_w| ≤ r_geom := abs_le.mpr hrw_rg
      linarith
    have hrw_r0 : r_w ∈ Ioo (-r₀) r₀ :=
      ⟨by linarith [hrw_reg.1], by linarith [hrw_reg.2]⟩
    have hqw_S2 : q_w ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hw.2.2])
    have hqw_nsq : (q_w 0) ^ 2 + (q_w 1) ^ 2 + (q_w 2) ^ 2 ≠ 0 := by
      rw [unitSphere2_sq_sum hqw_S2]; exact one_ne_zero
    have hrw_exp : σ_side * Real.exp (t + Real.log (w 1)) = r_w := by
      rw [Real.exp_add, Real.exp_log hw1_pos]; dsimp [r_w, r_star]; ring
    -- Continuity of E and Ei at (r_w, q_w) along θ
    let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
    rcases contDiffOn_collarPhaseFrame_and_xMap_on_dom hO_sub hS2_O hσ hr_lt hb_reg
      hΨ₀_sm hΨ₀_U hM_sm hMinv_sm with ⟨_, _, _, hE_sm, hEi_sm⟩
    have hlog_lt : Real.log (w 1) < 1 / 2 :=
      lt_of_le_of_lt (Real.log_le_sub_one_of_pos hw1_pos) (by linarith)
    have hmap_w : Continuous (fun θ : ℝ => (t + Real.log (w 1), q_w, θ)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hpt_w : ∀ θ : ℝ, (t + Real.log (w 1), q_w, θ) ∈ Dom := fun _ =>
      ⟨by change t + Real.log (w 1) < b_ext; linarith,
       unitSphere2_subset_openSphereShell3 hqw_S2, trivial⟩
    have hEw_c : ∀ a b : Fin 4,
        Continuous (fun θ => collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_w q_w θ a b) := fun a b =>
      ((hE_sm a b).continuousOn.comp_continuous hmap_w hpt_w).congr fun _ => by
        dsimp only [Function.comp_apply]; rw [hrw_exp, unitSphereProj3_eq_self hqw_S2]
    have hEiw_c : ∀ a b : Fin 4,
        Continuous (fun θ => collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_w q_w θ a b) := fun a b =>
      ((hEi_sm a b).continuousOn.comp_continuous hmap_w hpt_w).congr fun _ => by
        dsimp only [Function.comp_apply]; rw [hrw_exp, unitSphereProj3_eq_self hqw_S2]
    have havg_eq := (phaseFrame_weyl_circleAvg_eq_and_l2_bound hOpenU hOpen_S2
      ha₀ hr₀ (by linarith : (0 : ℝ) ≤ C_geom) hg hdet_g hZ hA
      hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
      hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_S2 hΦZ_per hrw_r0 hrw_ne (hS2_S2 hqw_S2) hqw_nsq
      (fun α => hdet_M r_w hrw_reg _ (hrot_O α (hS2_O hqw_S2)))
      hEw_c hEiw_c (fun θ E_i A' B' C' => hRiem_E_bd hrw_rg hrw_ne hqw_S2 θ E_i A' B' C')
      idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2).1
    have hW_fn : (fun θ : ℝ =>
        tensorFrame13 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_w q_w θ)
          (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_w q_w θ)
          (ikModifiedCurvature4 g Z A_aux (ΦZ θ (Ψ₀ r_w q_w)))
          idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2) =
        collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_w q_w := by
      ext θ; unfold collarWeylRaw4
      rw [hΨ₀_eq θ r_w hrw_r0 q_w (hS2_S2 hqw_S2)]
    have hBR_fn : (fun θ : ℝ =>
        tensorFrame13 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_w q_w θ)
          (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_w q_w θ)
          (endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) (ΦZ θ (Ψ₀ r_w q_w)))
          idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2) =
        fun θ : ℝ =>
          collarBRDom4 g T Z L₀ A_aux Ω_rot σ_side Ψ₀ idx'
            (t + Real.log (w 1), q_w, θ) := by
      ext θ; unfold collarBRDom4
      dsimp only
      rw [hrw_exp, unitSphereProj3_eq_self hqw_S2, hΨ₀_eq θ r_w hrw_r0 q_w (hS2_S2 hqw_S2)]
    rw [hW_fn, hBR_fn] at havg_eq
    dsimp only [Function.comp_apply, dilationWaveCurve4, collarWeylBox4,
      collarWaveProfile4, collarAvgBRBox4]
    rw [Equiv.symm_apply_apply, hrw_exp, unitSphereProj3_eq_self hqw_S2]
    change collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_w q_w (ψ - Ω_rot * r_star⁻¹ * w 0) =
      circleFluct (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_w q_w)
        (ψ - Ω_rot * r_star⁻¹ * w 0) +
      circleAvg (fun θ => collarBRDom4 g T Z L₀ A_aux Ω_rot σ_side Ψ₀ idx'
        (t + Real.log (w 1), q_w, θ))
    rw [← havg_eq]; unfold circleFluct; ring
  have hpt_sq_ψ : ∀ ψ : ℝ,
      (covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ F_i A B C_i D_i) ^ 2 ≤
        (3 * A_1 ^ 2 * 256) *
          (∑ idx' : WaveIdx4,
            (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2) +
        (3 * A_2 ^ 2 * 4096 * K_jet) *
          uncutoffVarSystemJetDensity4D W U_tr t y φ ψ +
        (3 * A_3 ^ 2) * (circleAvg S_B) ^ 2 := by
    intro ψ
    rcases hChart hr_mem_rg hr_ne ψ k σ_s hzb with
      ⟨hΞ_sm, hΞ_maps, hJ_det, hΞ_zb, hJ_zb, hD_bd, hΓ_bd, _, _⟩
    rw [hzb_q] at hΞ_zb hJ_zb
    let Ξ_ψ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star
    have hmulE := (collarPhaseFrameMat4_mul_inv (T := T) (Z := Z) (L₀ := L₀) (Ω_rot := Ω_rot)
      (Ψ₀ := Ψ₀) ψ hr_ne hq_nsq (hdet_M r_star hr_reg_mem _ (hrot_O ψ (hS2_O hq_S2)))).1
    have hcov_sum := covWeylPhase4_le_pullback_sum hOpenU ha₀ hCc k σ_s
      hΞ_sm hΞ_maps hg hSymm hdet_g hZ hL₀_sm hA hJ_det hzb hΞ_zb hmulE hJ_zb
      (fun a b => ⟨(hD_bd 0 a b).1, (hD_bd 0 a b).2.1⟩) F_i A B C_i D_i
    rcases (⟨_, rfl⟩ : ∃ SW, SW =
      ∑ idx' : WaveIdx4, |collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ|) with
      ⟨SW, hSW_def⟩
    have hSW_nn : 0 ≤ SW := by
      rw [hSW_def]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hCc_nn : 0 ≤ C_chart := by linarith
    -- Pullback of W_IK on dilationBox4 equals tensorFrame13 D D⁻¹ collarWeylBox4
    have hWpb_eq : ∀ (e' a' b' d' : Fin 4) {w : Vec4}, w ∈ dilationBox4 →
        pullbackTensor13 Ξ_ψ (ikModifiedCurvature4 g Z A_aux) w e' a' b' d' =
          tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s w) (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹
            (fun A' B' C' F' =>
              collarWeylBox4 g T Z L₀ A_aux Ω_rot r_star ψ Ψ₀ k σ_s (A', B', C', F') w)
            e' a' b' d' := by
      intro e' a' b' d' w hw
      have h1 := boostDilation_pullback13_ikModifiedCurvature4_eq hOpenU hOpen_S2 hO_sub hS2_O
        hrot_S2 hrot_O ha₀ hr₀ hr_lt hg hSymm hdet_g hZ hL₀_sm hL₀_T hA hA_ΦT hKillT
        hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen
        hFlows hΓ_bds hΓ_ΦZ hΓ_nhek hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hdet_M
        k σ_s ψ hr_ne hr_le3' hw e' a' b' d'
      unfold pullbackTensor13
      rw [h1]
      have hw1_pos : 0 < w 1 := by linarith [hw.2.1.1]
      have hrw_r0 : r_star * w 1 ∈ Ioo (-r₀) r₀ := by
        refine abs_lt.mp ?_
        rw [abs_mul, abs_of_pos hw1_pos]
        calc |r_star| * w 1 ≤ (r_reg / 3) * (3 / 2) :=
              mul_le_mul hr_le3' hw.2.1.2.le hw1_pos.le (by linarith)
          _ < r₀ := by linarith
      have hqw_S2 : sphereGraphChart k σ_s (w 2) (w 3) ∈ unitSphere2 :=
        sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hw.2.2])
      congr 1
      ext A' B' C' F'
      unfold collarWeylBox4 collarWeylRaw4
      dsimp only
      rw [hΨ₀_eq _ (r_star * w 1) hrw_r0 _ (hS2_S2 hqw_S2)]
    have hWbox_zb : ∀ idx' : WaveIdx4,
        collarWeylBox4 g T Z L₀ A_aux Ω_rot r_star ψ Ψ₀ k σ_s idx' z_base =
          collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ := by
      intro idx'
      unfold collarWeylBox4
      rw [hzb.2.1, hzb.1, hzb_q, mul_one, mul_zero, sub_zero]
    have hcard_W : (Fintype.card WaveIdx4 : ℝ) = 256 := by
      simp only [WaveIdx4, Fintype.card_prod, Fintype.card_fin]
      norm_num
    -- Differentiability and pderiv4 bound for collarWeylBox4 at z_base
    let γ_ψ := dilationWaveCurve4 t ψ C.Ω_rot (C.σ_side * Real.exp t) k σ_s
    have hγ_eq : dilationWaveCurve4 t ψ Ω_rot r_star k σ_s = γ_ψ := by
      dsimp [γ_ψ, r_star]; rw [hC_Ω, hC_σ]
    have hFW_pd : ∀ idx' : WaveIdx4,
        let G_i : DomVec3Phase → ℝ := fun p =>
          collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx') p.1 p.2.1 p.2.2
        DifferentiableAt ℝ (G_i ∘ γ_ψ) z_base ∧
        ∀ c_pb : Fin 4,
          (pderiv4 c_pb (G_i ∘ γ_ψ) z_base) ^ 2 ≤
            K_jet * uncutoffVarWaveModeJet4D (W (waveIdxEquiv idx')) t y φ ψ :=
      fun idx' => by
        rw [hW_def (waveIdxEquiv idx')]
        exact pderiv4_waveProfile_on_dilationBaseSlice_sq_le hb0 hb_ext C hCΩ_ne
          (collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx'))
          hwp_decomp hqdiff_cont (hFW_C2 (waveIdxEquiv idx'))
          (hFW_per (waveIdxEquiv idx')) (hFW_mean (waveIdxEquiv idx'))
          ht hy φ ψ k σ_s hξ hq_eq
    have hWbox_d_and_pd : ∀ idx' : WaveIdx4,
        DifferentiableAt ℝ
          (collarWeylBox4 g T Z L₀ A_aux Ω_rot r_star ψ Ψ₀ k σ_s idx') z_base ∧
        ∀ c_pb : Fin 4,
          |pderiv4 c_pb
            (collarWeylBox4 g T Z L₀ A_aux Ω_rot r_star ψ Ψ₀ k σ_s idx') z_base| ≤
            |pderiv4 c_pb
              ((fun p : DomVec3Phase =>
                collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                  p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base| +
            (131072 * C_chart ^ 8) * circleAvg S_B := by
      intro idx'
      let G_i : DomVec3Phase → ℝ := fun p =>
        collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx') p.1 p.2.1 p.2.2
      have hev : collarWeylBox4 g T Z L₀ A_aux Ω_rot r_star ψ Ψ₀ k σ_s idx' =ᶠ[nhds z_base]
          fun w => (G_i ∘ γ_ψ) w +
            collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx' w := by
        filter_upwards [isOpen_dilationBox4.mem_nhds hzb_box] with w hw
        have hd := hWbox_decomp ψ idx' hw
        rwa [hγ_eq] at hd
      have hd_sum : DifferentiableAt ℝ
          (fun w => (G_i ∘ γ_ψ) w +
            collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx' w) z_base :=
        (hFW_pd idx').1.fun_add (hAvgBR_all idx').1
      refine ⟨hd_sum.congr_of_eventuallyEq hev, fun c_pb => ?_⟩
      have hp_eq : pderiv4 c_pb
          (collarWeylBox4 g T Z L₀ A_aux Ω_rot r_star ψ Ψ₀ k σ_s idx') z_base =
          pderiv4 c_pb (G_i ∘ γ_ψ) z_base +
            pderiv4 c_pb (collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx') z_base := by
        unfold pderiv4
        rw [hev.fderiv_eq]
        change fderiv ℝ ((G_i ∘ γ_ψ) +
          collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx') z_base (basisVec4 c_pb) = _
        rw [fderiv_add (hFW_pd idx').1 (hAvgBR_all idx').1, _root_.add_apply]
      rw [hp_eq]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ((hAvgBR_all idx').2 c_pb))
    -- Combine into covDeriv13_4 g_pb W_pb bound via covDeriv13_pullback_le_of_adapter_frame
    have hcov_Wpb : ∀ c_pb e' a' b' d' : Fin 4,
        |covDeriv13_4 (pullbackSym2_4 Ξ_ψ g)
          (pullbackTensor13 Ξ_ψ (ikModifiedCurvature4 g Z A_aux)) z_base c_pb e' a' b' d'| ≤
        20 * C_chart ^ 5 * SW +
          C_chart ^ 4 *
            (∑ idx' : WaveIdx4,
              |pderiv4 c_pb
                ((fun p : DomVec3Phase =>
                  collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                    p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base|) +
          (256 * 131072 * C_chart ^ 12) * circleAvg S_B := by
      intro c_pb e' a' b' d'
      have hgen := covDeriv13_pullback_le_of_adapter_frame ha₀ hCc k σ_s hzb_box
        hWpb_eq (fun idx' => (hWbox_d_and_pd idx').1) hD_bd hΓ_bd c_pb e' a' b' d'
      simp_rw [hWbox_zb] at hgen
      rw [← hSW_def] at hgen
      have hsum_pd : (∑ idx' : WaveIdx4,
          |pderiv4 c_pb (collarWeylBox4 g T Z L₀ A_aux Ω_rot r_star ψ Ψ₀ k σ_s idx') z_base|) ≤
          (∑ idx' : WaveIdx4,
            |pderiv4 c_pb
              ((fun p : DomVec3Phase =>
                collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                  p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base|) +
          (256 * 131072 * C_chart ^ 8) * circleAvg S_B := by
        refine (Finset.sum_le_sum fun idx' _ => (hWbox_d_and_pd idx').2 c_pb).trans ?_
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hcard_W]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_pd (by positivity : (0 : ℝ) ≤ C_chart ^ 4)
      refine hgen.trans ?_
      linarith
    -- Sum over c_pb, e', a', b', d'
    rcases (⟨_, rfl⟩ : ∃ SFW, SFW =
      ∑ c_pb : Fin 4, ∑ idx' : WaveIdx4,
        |pderiv4 c_pb
          ((fun p : DomVec3Phase =>
            collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
              p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base|) with ⟨SFW, hSFW_def⟩
    have hcov_abs : |covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ F_i A B C_i D_i| ≤
        A_1 * SW + A_2 * SFW + A_3 * circleAvg S_B := by
      refine hcov_sum.trans ?_
      have hsum_all : (∑ c_pb : Fin 4, ∑ e' : Fin 4, ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ d' : Fin 4,
          |covDeriv13_4 (pullbackSym2_4 Ξ_ψ g)
            (pullbackTensor13 Ξ_ψ (ikModifiedCurvature4 g Z A_aux)) z_base c_pb e' a' b' d'|) ≤
          ∑ c_pb : Fin 4, ∑ _e' : Fin 4, ∑ _a' : Fin 4, ∑ _b' : Fin 4, ∑ _d' : Fin 4,
            (20 * C_chart ^ 5 * SW +
              C_chart ^ 4 *
                (∑ idx' : WaveIdx4,
                  |pderiv4 c_pb
                    ((fun p : DomVec3Phase =>
                      collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                        p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base|) +
              (256 * 131072 * C_chart ^ 12) * circleAvg S_B) :=
        Finset.sum_le_sum fun c_pb _ => Finset.sum_le_sum fun e' _ =>
          Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun b' _ =>
            Finset.sum_le_sum fun d' _ => hcov_Wpb c_pb e' a' b' d'
      refine (mul_le_mul_of_nonneg_left hsum_all (by positivity)).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, Finset.sum_add_distrib, ← Finset.mul_sum, ← hSFW_def]
      dsimp only [A_1, A_2, A_3]
      linarith
    have hsq_abs := pow_le_pow_left₀ (abs_nonneg _) hcov_abs 2
    rw [sq_abs] at hsq_abs
    have hsq3 : (A_1 * SW + A_2 * SFW + A_3 * circleAvg S_B) ^ 2 ≤
        3 * (A_1 ^ 2 * SW ^ 2 + A_2 ^ 2 * SFW ^ 2 + A_3 ^ 2 * (circleAvg S_B) ^ 2) := by
      have h0 := sq_add3_le_cl (A_1 * SW) (A_2 * SFW) (A_3 * circleAvg S_B)
      simpa only [mul_pow] using h0
    have hSW_sq : SW ^ 2 ≤
        256 * ∑ idx' : WaveIdx4,
          (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2 := by
      rw [hSW_def]
      have h1 := sq_sum_univ_le_card_mul_sum_sq
        (fun idx' : WaveIdx4 => |collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ|)
      rw [hcard_W] at h1
      simpa only [sq_abs] using h1
    have hSFW_sq : SFW ^ 2 ≤
        (4096 * K_jet) * uncutoffVarSystemJetDensity4D W U_tr t y φ ψ := by
      rw [hSFW_def]
      have h1 := sq_sum_univ_le_card_mul_sum_sq
        (fun c_pb : Fin 4 => ∑ idx' : WaveIdx4,
          |pderiv4 c_pb
            ((fun p : DomVec3Phase =>
              collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base|)
      rw [Fintype.card_fin, Nat.cast_ofNat] at h1
      have h2 : ∀ c_pb : Fin 4,
          (∑ idx' : WaveIdx4,
            |pderiv4 c_pb
              ((fun p : DomVec3Phase =>
                collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                  p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base|) ^ 2 ≤
          (256 * K_jet) * ∑ i : Fin 256, uncutoffVarWaveModeJet4D (W i) t y φ ψ := by
        intro c_pb
        have hs := sq_sum_univ_le_card_mul_sum_sq
          (fun idx' : WaveIdx4 =>
            |pderiv4 c_pb
              ((fun p : DomVec3Phase =>
                collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                  p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base|)
        rw [hcard_W] at hs
        simp only [sq_abs] at hs
        have hle_sum : (∑ idx' : WaveIdx4,
            (pderiv4 c_pb
              ((fun p : DomVec3Phase =>
                collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                  p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base) ^ 2) ≤
            ∑ idx' : WaveIdx4, K_jet * uncutoffVarWaveModeJet4D (W (waveIdxEquiv idx')) t y φ ψ :=
          Finset.sum_le_sum fun idx' _ => (hFW_pd idx').2 c_pb
        rw [← Finset.mul_sum,
          Equiv.sum_comp waveIdxEquiv (fun i => uncutoffVarWaveModeJet4D (W i) t y φ ψ)] at hle_sum
        calc _ ≤ 256 * (K_jet * ∑ i : Fin 256, uncutoffVarWaveModeJet4D (W i) t y φ ψ) :=
              hs.trans (mul_le_mul_of_nonneg_left hle_sum (by norm_num))
          _ = (256 * K_jet) * ∑ i : Fin 256, uncutoffVarWaveModeJet4D (W i) t y φ ψ := by ring
      have h3 : 4 * (∑ c_pb : Fin 4,
          (∑ idx' : WaveIdx4,
            |pderiv4 c_pb
              ((fun p : DomVec3Phase =>
                collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                  p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base|) ^ 2) ≤
          (4096 * K_jet) * ∑ i : Fin 256, uncutoffVarWaveModeJet4D (W i) t y φ ψ := by
        have hs4 := Finset.sum_le_sum (fun c_pb (_ : c_pb ∈ Finset.univ) => h2 c_pb)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat] at hs4
        linarith
      have h4 : (∑ i : Fin 256, uncutoffVarWaveModeJet4D (W i) t y φ ψ) ≤
          uncutoffVarSystemJetDensity4D W U_tr t y φ ψ := by
        unfold uncutoffVarSystemJetDensity4D
        have hu_nn : 0 ≤ ∑ j : Fin 480, ((U_tr j).u t y φ ψ) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      have hKj_nn : 0 ≤ 4096 * K_jet := by dsimp [K_jet, C_dt]; positivity
      exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left h4 hKj_nn))
    calc (covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ F_i A B C_i D_i) ^ 2
        ≤ 3 * (A_1 ^ 2 * SW ^ 2 + A_2 ^ 2 * SFW ^ 2 + A_3 ^ 2 * (circleAvg S_B) ^ 2) :=
          hsq_abs.trans hsq3
      _ ≤ (3 * A_1 ^ 2 * 256) *
            (∑ idx' : WaveIdx4,
              (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2) +
          (3 * A_2 ^ 2 * 4096 * K_jet) *
            uncutoffVarSystemJetDensity4D W U_tr t y φ ψ +
          (3 * A_3 ^ 2) * (circleAvg S_B) ^ 2 := by
          have m1 := mul_le_mul_of_nonneg_left hSW_sq (sq_nonneg A_1)
          have m2 := mul_le_mul_of_nonneg_left hSFW_sq (sq_nonneg A_2)
          linarith
  -- 3. Integrate hpt_sq_ψ over ψ ∈ [0, 2π] and bound the 3 integrals by ∫_0^{2π} JetDensity
  let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  rcases (collarWaveTransportProfiles_smooth_and_zero_mean hOpenU hO_sub hS2_O hσ hr_lt hb_reg
    hg hdet_g hZ hL₀_sm hA hΨ₀_sm hΨ₀_U hM_sm hMinv_sm) with ⟨hWraw_sm, _, hFU_sm, _⟩
  have hmap_ψ : Continuous (fun ψ : ℝ => (t, q, ψ)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hpt_dom : ∀ ψ : ℝ, (t, q, ψ) ∈ Dom := fun _ =>
    ⟨lt_of_le_of_lt ht (by linarith), unitSphere2_subset_openSphereShell3 hq_S2, trivial⟩
  have hWraw_cont : ∀ idx' : WaveIdx4,
      Continuous (fun ψ : ℝ => collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) := by
    intro idx'
    refine ((hWraw_sm idx').continuousOn.comp_continuous hmap_ψ hpt_dom).congr fun _ => ?_
    dsimp only [Function.comp_apply, r_star]; rw [unitSphereProj3_eq_self hq_S2]
  have hD_cont_ψ : Continuous (fun ψ : ℝ => uncutoffVarSystemJetDensity4D W U_tr t y φ ψ) := by
    have h1 := (continuous_uncutoffVarSystemJetDensity4D W U_tr).comp
      (f := fun ψ : ℝ => (t, y, φ, ψ))
      (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    exact h1
  have hRHS_cont : Continuous (fun ψ : ℝ =>
      (3 * A_1 ^ 2 * 256) *
        (∑ idx' : WaveIdx4,
          (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2) +
      (3 * A_2 ^ 2 * 4096 * K_jet) *
        uncutoffVarSystemJetDensity4D W U_tr t y φ ψ +
      (3 * A_3 ^ 2) * (circleAvg S_B) ^ 2) :=
    ((continuous_const.mul
      (continuous_finsetSum Finset.univ fun idx' _ => (hWraw_cont idx').pow 2)).add
      (continuous_const.mul hD_cont_ψ)).add continuous_const
  have hint_mono :
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ F_i A B C_i D_i) ^ 2) ≤
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ((3 * A_1 ^ 2 * 256) *
          (∑ idx' : WaveIdx4,
            (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2) +
        (3 * A_2 ^ 2 * 4096 * K_jet) *
          uncutoffVarSystemJetDensity4D W U_tr t y φ ψ +
        (3 * A_3 ^ 2) * (circleAvg S_B) ^ 2)) :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((hcovW_cont.pow 2).intervalIntegrable 0 (2 * Real.pi))
      (hRHS_cont.intervalIntegrable 0 (2 * Real.pi))
      (fun ψ _ => hpt_sq_ψ ψ)
  have hI1_int : IntervalIntegrable
      (fun ψ => (3 * A_1 ^ 2 * 256) *
        ∑ idx' : WaveIdx4, (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2)
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul
      (continuous_finsetSum Finset.univ fun idx' _ =>
        (hWraw_cont idx').pow 2)).intervalIntegrable 0 (2 * Real.pi)
  have hI2_int : IntervalIntegrable
      (fun ψ => (3 * A_2 ^ 2 * 4096 * K_jet) * uncutoffVarSystemJetDensity4D W U_tr t y φ ψ)
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul hD_cont_ψ).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add (hI1_int.add hI2_int) intervalIntegrable_const,
    intervalIntegral.integral_add hI1_int hI2_int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_mono
  let J_int : ℝ := ∫ ψ in (0 : ℝ)..(2 * Real.pi), uncutoffVarSystemJetDensity4D W U_tr t y φ ψ
  have hJ_nn : 0 ≤ J_int :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun ψ _ =>
      uncutoffVarSystemJetDensity4D_nonneg W U_tr t y φ ψ
  -- Use the same phase estimates as the transport and wave operators.
  rcases contDiffOn_collarPhaseFrame_and_xMap_on_dom hO_sub hS2_O hσ hr_lt hb_reg
    hΨ₀_sm hΨ₀_U hM_sm hMinv_sm with ⟨_, _, _, hE_sm0, hEi_sm0⟩
  have hE0_c : ∀ a b : Fin 4,
      Continuous (fun ψ => collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ a b) := fun a b =>
    ((hE_sm0 a b).continuousOn.comp_continuous hmap_ψ hpt_dom).congr fun _ => by
      dsimp only [Function.comp_apply, r_star]; rw [unitSphereProj3_eq_self hq_S2]
  have hEi0_c : ∀ a b : Fin 4,
      Continuous (fun ψ => collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ a b) := fun a b =>
    ((hEi_sm0 a b).continuousOn.comp_continuous hmap_ψ hpt_dom).congr fun _ => by
      dsimp only [Function.comp_apply, r_star]; rw [unitSphereProj3_eq_self hq_S2]
  have hU_pt_le_J : ∀ (tidx : TransportIdx4) (θ : ℝ),
      (collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r_star q θ) ^ 2 ≤
        ∑ j : Fin 480, ((U_tr j).u t y φ θ) ^ 2 := by
    intro tidx θ
    have hu_eq : (U_tr (transportIdxEquiv tidx)).u t y φ θ =
        collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r_star q θ := by
      have h1 := (mkUncutoffTransportProfile4D_of_C1Vec3Phase_on_collar
        (collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (transportIdxEquiv tidx))
        hb_ext isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
        (hFU_C1 (transportIdxEquiv tidx)) ht hy_c φ θ).1
      rw [hU_def (transportIdxEquiv tidx), h1]
      dsimp only [collarTransportProfile4, r_star, q]
      rw [Equiv.symm_apply_apply, unitSphereProj3_eq_self hq_S2]
    rw [← hu_eq]
    exact Finset.single_le_sum (f := fun j : Fin 480 => ((U_tr j).u t y φ θ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hraw_tr_cont : ∀ tidx : TransportIdx4,
      Continuous (fun θ : ℝ => collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r_star q θ) := by
    intro tidx
    have hc := (hFU_sm (transportIdxEquiv tidx)).continuousOn.comp_continuous hmap_ψ hpt_dom
    refine hc.congr fun θ => ?_
    dsimp only [Function.comp_apply, collarTransportProfile4, r_star]
    rw [Equiv.symm_apply_apply, unitSphereProj3_eq_self hq_S2]
  have hw_fluct_eq : ∀ (idx' : WaveIdx4) (ψ : ℝ),
      (W (waveIdxEquiv idx')).w t y φ ψ =
        circleFluct (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q) ψ := by
    intro idx' ψ
    have h1 := ((mkUncutoffVarWaveProfile4D_of_C2Vec3Phase_on_collar C
      (collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx'))
      hb_ext isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
      hwp_decomp hqdiff_cont (hFW_C2 (waveIdxEquiv idx'))
      (hFW_per (waveIdxEquiv idx')) (hFW_mean (waveIdxEquiv idx')) ht).1 hy_c φ ψ).1
    rw [hW_def (waveIdxEquiv idx'), h1]; dsimp only [collarWaveProfile4, r_star, q]
    rw [Equiv.symm_apply_apply, unitSphereProj3_eq_self hq_S2]
  have hI1_le := collarWeylRaw_l2_le hOpenU hOpen_S2 hO_sub hS2_O hrot_S2 hrot_O
    ha₀ hr₀ (by linarith : 0 ≤ C_geom) hr_r0_mem hr_reg_mem hr_ne hq_S2 C W U_tr
    hg hdet_g hZ hA hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hΦZ_per
    hFlows hΓ_bds hΓ_ΦZ hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hdet_M hE0_c hEi0_c
    (fun ψ E_i A' B' C' => hRiem_E_bd hr_mem_rg hr_ne hq_S2 ψ E_i A' B' C')
    hWraw_cont hraw_tr_cont hD_cont_ψ hU_pt_le_J hw_fluct_eq
  obtain ⟨_, hI3_le⟩ := collarTransport_circleAvg_l2_le (by positivity : 0 ≤ 3 * A_3 ^ 2) C W U_tr
    hraw_tr_cont hD_cont_ψ hU_pt_le_J
  have hI1_mul := mul_le_mul_of_nonneg_left hI1_le (by positivity : (0 : ℝ) ≤ 3 * A_1 ^ 2 * 256)
  dsimp only [C_dW, J_int, r_star, q] at hint_mono hI1_mul hI3_le ⊢
  linarith

end TruthMines.Results.RotatingDegenerateHawkingRigidity
