module

public import TruthMines.RotatingDegenerateHawkingRigidity.BoostedCollarFrame

/-!
# Step 4C: Stationary Gaussian Null Collar Handoff, Two-Sided MVT Quotients, Corotating GNC Inverse Metric Factorization, and Global `C¹(ℝ × ℝ)` Sphere Profile Lifting

Establishes:
1. `StationaryGaussianNullCollar4` and its forgetful projection `toEquivariantBoostedCollar4`,
   together with NHEK horizon regular-frame nonsingularity
   `collarRegFrameMat4_det_ne_zero_of_nhek_horizon`.
2. Two-sided 1D mean-value quotient bounds (`mvt_abs_le_pow_succ`, `mvt_abs_le_mul_abs`,
   `mvt_abs_le_half_mul_sq`, `mvt_deriv_div_le`) across `r = 0`.
3. Chart-inversion-free corotating Gaussian null Jacobian and inverse metric factorization
   `corotGncJacMat4_gram_and_inv_metric_eq`.
4. Global pole-free `C¹(ℝ × ℝ)` `(t, y)` coefficient lifting `even_sphere_profile_to_C1_on_R2` for
   smooth sphere profiles even in `q₀`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real Topology

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-! ### Section C2: Stationary Gaussian Null Collar Handoff, Hadamard Quotients, and GNC Inverse Metric Factorization (`0 sorry`) -/

/-- Calibrated two-sided stationary Gaussian null collar around a rotating mean-degenerate 4D
pure-vacuum horizon `H ⊆ Ω`, extending `EquivariantBoostedCollar4` with the stationary Gaussian
null geodesic map `Ψ₀ : ℝ → Vec3 → Vec4` on `Ioo (-r₀) r₀ ×ˢ O_S2`, the NHEK cross-section
calibration on `Ψ₀ 0`, and the stationary Ionescu–Klainerman auxiliary `2`-form `A_aux`. -/
structure StationaryGaussianNullCollar4
    (g : Sym2Field4) (T : VecField4) (ΦT : ℝ → Vec4 → Vec4)
    (Ω H : Set Vec4) : Prop where
  exists_gnc_collar :
    ∃ (U : Set Vec4) (Z L₀ : VecField4) (ΦZ : ℝ → Vec4 → Vec4)
      (r_aff r_fn Γ_DL : Vec4 → ℝ) (A_aux : Sym2Field4)
      (Ψ₀ : ℝ → Vec3 → Vec4) (O_S2 : Set Vec3)
      (Ω_rot a₀ r₀ C_collar : ℝ),
      IsOpen U ∧
      U ⊆ Ω ∧
      H ⊆ U ∧
      Ω_rot ≠ 0 ∧
      0 < a₀ ∧
      0 < r₀ ∧
      0 < C_collar ∧
      (∀ s : ℝ, MapsTo (ΦT s) U U) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Z U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) L₀ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) r_aff U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) r_fn U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Γ_DL U ∧
      H = {x ∈ U | r_fn x = 0} ∧
      H = {x ∈ U | r_aff x = 0} ∧
      (∀ x ∈ U, |r_fn x| < r₀) ∧
      (∀ x ∈ H, ∃ μ : Fin 4, pderiv4 μ r_fn x ≠ 0) ∧
      (∀ x ∈ H, gradNormSq4 g r_fn x = 0) ∧
      (∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2) ∧
      (∀ x ∈ U, r_fn x = r_aff x / Γ_DL x) ∧
      (∀ s : ℝ, ∀ x ∈ U, r_aff (ΦT s x) = r_aff x) ∧
      (∀ θ : ℝ, ∀ x ∈ U, r_aff (ΦZ θ x) = r_aff x) ∧
      (∀ s : ℝ, ∀ x ∈ U, Γ_DL (ΦT s x) = Γ_DL x) ∧
      (∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x) ∧
      (∀ x ∈ U, ∑ μ : Fin 4, T x μ * pderiv4 μ Γ_DL x = 0) ∧
      (∀ x ∈ U, ∑ μ : Fin 4, Z x μ * pderiv4 μ Γ_DL x = 0) ∧
      (∀ x ∈ U, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ Γ_DL x = 0) ∧
      (∀ x ∈ U, |Γ_DL x * gradNormSq4 g r_fn x - (r_fn x) ^ 2| ≤ C_collar * |r_fn x| ^ 3) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) (Set.univ ×ˢ U) ∧
      (∀ θ : ℝ, MapsTo (ΦZ θ) U U) ∧
      (∀ θ : ℝ, MapsTo (ΦZ θ) H H) ∧
      (∀ x ∈ U, ΦZ 0 x = x) ∧
      (∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x)) ∧
      (∀ x ∈ U, ΦZ (2 * Real.pi) x = x) ∧
      (∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ H, ΦZ θ x ≠ x) ∧
      (∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0) ∧
      (∀ x ∈ U, lieBracket4 T Z x = 0) ∧
      (∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x)) ∧
      (∀ x ∈ U, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1) ∧
      (∀ x ∈ H, bilinForm4 (g x) (T x - Ω_rot • Z x) (L₀ x) = 1) ∧
      (∀ x ∈ U, quadForm4 (g x) (L₀ x) = 0) ∧
      (∀ x ∈ U, covDerivVec4 g L₀ L₀ x = 0) ∧
      (∀ x ∈ U, lieBracket4 L₀ Z x = 0) ∧
      (∀ x ∈ U, lieBracket4 L₀ T x = 0) ∧
      (∀ x ∈ U, ∀ ν : Fin 4, ∑ μ : Fin 4, L₀ x μ * lieDerivMetric4 Z g x μ ν = 0) ∧
      (∀ x ∈ H, (T x - Ω_rot • Z x) ≠ 0) ∧
      (∀ x ∈ H, quadForm4 (g x) (T x - Ω_rot • Z x) = 0) ∧
      (∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
        ∀ ν : Fin 4,
          (∑ μ : Fin 4, g x μ ν * (T x - Ω_rot • Z x) μ) = α * pderiv4 ν r_fn x) ∧
      (∀ x ∈ H, covDerivVec4 g (fun z => T z - Ω_rot • Z z) (fun z => T z - Ω_rot • Z z) x = 0) ∧
      (∀ m : ℕ, ∀ x ∈ H, ∀ μ ν : Fin 4,
        iterLieScalar4 m L₀ (fun z => lieDerivMetric4 Z g z μ ν) x = 0) ∧
      -- Stationary Gaussian null geodesic parameterization Ψ₀ on (-r₀, r₀) × O_S2
      IsOpen O_S2 ∧
      unitSphere2 ⊆ O_S2 ∧
      (∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2) ∧
      (∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U) ∧
      (∀ q ∈ O_S2, Ψ₀ 0 q ∈ H) ∧
      (∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r) ∧
      (∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
        HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r) ∧
      (∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q)) ∧
      (∀ x ∈ U, ∃ v : ℝ, ∃ q ∈ unitSphere2, ΦT v (Ψ₀ (r_fn x) q) = x) ∧
      -- Gaussian null orthogonality and NHEK horizon cross-section calibration
      (∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
        bilinForm4 (g (Ψ₀ r q)) (collarHorizonGen4 T Z Ω_rot (Ψ₀ r q)) (L₀ (Ψ₀ r q)) = 1) ∧
      (∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
        bilinForm4 (g (Ψ₀ r q)) (L₀ (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u) = 0) ∧
      (∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2)) ∧
      (∀ q ∈ unitSphere2, ∀ u w : Vec3,
        @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
        bilinForm4 (g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q w) =
          a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
          a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
            (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0)) ∧
      (∀ q ∈ unitSphere2, ∀ u : Vec3,
        @inner ℝ Vec3 _ q u = 0 → q 0 * u 1 - q 1 * u 0 = 0 →
        HasDerivAt
          (fun r => bilinForm4 (g (Ψ₀ r q))
            (collarHorizonGen4 T Z Ω_rot (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u))
          0 0) ∧
      -- Smooth stationary Ionescu–Klainerman auxiliary 2-form A_aux on U
      (∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U) ∧
      (∀ z ∈ U, ∀ p q : Fin 4, A_aux z p q + A_aux z q p = 0) ∧
      (∀ x ∈ H, ∀ ν τ : Fin 4, A_aux x ν τ = 0) ∧
      (∀ s : ℝ, ∀ x ∈ U, ∀ μ ν : Fin 4, pullbackSym2_4 (ΦT s) A_aux x μ ν = A_aux x μ ν) ∧
      (∀ z ∈ U, ∀ ν τ : Fin 4,
        ∑ μ : Fin 4, L₀ z μ * covDerivSym2_4 g A_aux z μ ν τ =
          (∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
          (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ))

/-- Forgetful projection from `StationaryGaussianNullCollar4` to `EquivariantBoostedCollar4`
(`0 sorry`). -/
theorem StationaryGaussianNullCollar4.toEquivariantBoostedCollar4
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4} {Ω H : Set Vec4}
    (hGnc : StationaryGaussianNullCollar4 g T ΦT Ω H) :
    EquivariantBoostedCollar4 g T ΦT Ω H := by
  rcases hGnc.exists_gnc_collar with
    ⟨U, Z, L₀, ΦZ, r_aff, r_fn, Γ_DL, _A_aux, _Ψ₀, _O_S2, Ω_rot, a₀, r₀, C_collar,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
     h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
     h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
     h39, h40, h41, h42, h43, h44, h45,
     h46, h47, h48, h49, h50, _rest⟩
  exact ⟨⟨U, Z, L₀, ΦZ, r_aff, r_fn, Γ_DL, Ω_rot, a₀, r₀, C_collar,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
    h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
    h39, h40, h41, h42, h43, h44, h45,
    h46, h47, h48, h49, h50⟩⟩

/-- Horizon nonsingularity `(collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ 0 q).det ≠ 0` deduced from the
NHEK horizon cross-section calibration and horizon normal property (`0 sorry`). -/
lemma collarRegFrameMat4_det_ne_zero_of_nhek_horizon
    {U H : Set Vec4} (hOpenU : IsOpen U)
    {g : Sym2Field4} {T Z L₀ : VecField4} {r_fn : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    {Ω_rot a₀ r₀ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hSymm : ∀ x ∈ U, (g x).IsSymm)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ H)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hL₀_null : ∀ x ∈ U, quadForm4 (g x) (L₀ x) = 0)
    (hK_null : ∀ x ∈ H, quadForm4 (g x) (T x - Ω_rot • Z x) = 0)
    (hKL₀ : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      bilinForm4 (g (Ψ₀ r q)) (collarHorizonGen4 T Z Ω_rot (Ψ₀ r q)) (L₀ (Ψ₀ r q)) = 1)
    (hL₀_orth : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (g (Ψ₀ r q)) (L₀ (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u) = 0)
    (hK_norm : ∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * (T x - Ω_rot • Z x) μ) = α * pderiv4 ν r_fn x)
    (hNHEK : ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0))
    {q : Vec3} (hq : q ∈ unitSphere2) :
    (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ 0 q).det ≠ 0 := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
  have hq_O : q ∈ O_S2 := hS2_O hq
  have hxU : Ψ₀ 0 q ∈ U := hΨ₀_U 0 h0_mem q hq_O
  have hxH : Ψ₀ 0 q ∈ H := hΨ₀_H q hq_O
  refine collarRegFrameMat4_det_ne_zero_on_horizon hq (hSymm _ hxU)
    (hL₀_null _ hxU) (hK_null _ hxH) (hKL₀ 0 h0_mem q hq_O)
    (hL₀_orth 0 h0_mem q hq_O) ?_ ?_
  · -- Orthogonality g(K, d(Ψ₀ 0)_q u) = 0 from K_ν = α ∂_ν r_fn and r_fn(Ψ₀ 0 z) = 0 on O_S2
    intro u _hu
    rcases hK_norm (Ψ₀ 0 q) hxH with ⟨α, _hα, hK_eq⟩
    have hOpenP : IsOpen (Ioo (-r₀) r₀ ×ˢ O_S2) := isOpen_Ioo.prod hOpen_O
    have hΨ0_diff : DifferentiableAt ℝ (Ψ₀ 0) q :=
      ((hΨ₀_sm.contDiffAt (hOpenP.mem_nhds ⟨h0_mem, hq_O⟩)).differentiableAt (by simp)).comp q
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) q).differentiableAt
    have hrf_diff : DifferentiableAt ℝ r_fn (Ψ₀ 0 q) :=
      (hrf_sm.contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
    have hcomp_ev : (r_fn ∘ Ψ₀ 0) =ᶠ[nhds q] fun _ => (0 : ℝ) := by
      filter_upwards [hOpen_O.mem_nhds hq_O] with z hz
      exact hΨ₀_rf 0 h0_mem z hz
    have hdf0 : fderiv ℝ (r_fn ∘ Ψ₀ 0) q u = 0 := by
      rw [hcomp_ev.fderiv_eq]; simp
    rw [fderiv_comp q hrf_diff hΨ0_diff, ContinuousLinearMap.comp_apply] at hdf0
    have hgrad_expand :
        fderiv ℝ r_fn (Ψ₀ 0 q) (fderiv ℝ (Ψ₀ 0) q u) =
          ∑ ν : Fin 4, pderiv4 ν r_fn (Ψ₀ 0 q) * (fderiv ℝ (Ψ₀ 0) q u) ν := by
      have hv := vec4_eq_sum_basis (fderiv ℝ (Ψ₀ 0) q u)
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    rw [hgrad_expand] at hdf0
    unfold bilinForm4 collarHorizonGen4
    calc ∑ μ : Fin 4, ∑ ν : Fin 4,
            g (Ψ₀ 0 q) μ ν * (T (Ψ₀ 0 q) - Ω_rot • Z (Ψ₀ 0 q)) μ * (fderiv ℝ (Ψ₀ 0) q u) ν
        = ∑ ν : Fin 4, (∑ μ : Fin 4, g (Ψ₀ 0 q) μ ν * (T (Ψ₀ 0 q) - Ω_rot • Z (Ψ₀ 0 q)) μ) *
            (fderiv ℝ (Ψ₀ 0) q u) ν := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.sum_mul]
      _ = α * (∑ ν : Fin 4, pderiv4 ν r_fn (Ψ₀ 0 q) * (fderiv ℝ (Ψ₀ 0) q u) ν) := by
            simp_rw [hK_eq]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ν _ => by ring
      _ = 0 := by rw [hdf0, mul_zero]
  · -- Strict positive-definiteness of NHEK horizon metric on q^⊥ \ {0}
    intro u hu_orth hu_ne
    change 0 < bilinForm4 (g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q u)
    rw [hNHEK q hq u u hu_orth hu_orth]
    have hu_pos : 0 < @inner ℝ Vec3 _ u u := real_inner_self_pos.mpr hu_ne
    have h1 : 0 < a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u u := by positivity
    have h2 : 0 ≤ a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
        (q 0 * u 1 - q 1 * u 0) * (q 0 * u 1 - q 1 * u 0) := by
      have hsq : (q 0 * u 1 - q 1 * u 0) * (q 0 * u 1 - q 1 * u 0) =
          (q 0 * u 1 - q 1 * u 0) ^ 2 := by ring
      have hre : a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
            (q 0 * u 1 - q 1 * u 0) * (q 0 * u 1 - q 1 * u 0) =
          a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) * (q 0 * u 1 - q 1 * u 0) ^ 2 := by ring
      rw [hre]; positivity
    linarith

/-! ### 1D Two-Sided Mean-Value Smooth Quotient Bounds across `r = 0` (`0 sorry`) -/

/-- General two-sided power bound from `f 0 = 0` and `|f' s| ≤ (k + 1) * C * |s| ^ k` on
`[-r_max, r_max]`. -/
lemma mvt_abs_le_pow_succ (f f' : ℝ → ℝ) (k : ℕ) {r_max C : ℝ}
    (hr_max : 0 ≤ r_max) (hC : 0 ≤ C)
    (hderiv : ∀ s ∈ Icc (-r_max) r_max, HasDerivAt f (f' s) s)
    (hf0 : f 0 = 0)
    (hbound : ∀ s ∈ Icc (-r_max) r_max, |f' s| ≤ C * ((k + 1 : ℕ) : ℝ) * |s| ^ k) :
    ∀ r ∈ Icc (-r_max) r_max, |f r| ≤ C * |r| ^ (k + 1) := by
  intro r hr
  rcases le_total 0 r with h0r | hr0
  · have hsub : Icc 0 r ⊆ Icc (-r_max) r_max := fun s hs =>
      ⟨le_trans (neg_nonpos.mpr hr_max) hs.1, le_trans hs.2 hr.2⟩
    have hP : ∀ s : ℝ, HasDerivAt (fun z => C * z ^ (k + 1))
        (C * (((k + 1 : ℕ) : ℝ) * s ^ k)) s := fun s => by
      simpa using ((hasDerivAt_pow (k + 1) s).const_mul C)
    have hupper : f r ≤ C * r ^ (k + 1) := by
      let g₁ : ℝ → ℝ := fun z => C * z ^ (k + 1) - f z
      have hg₁ : ∀ s ∈ Icc 0 r,
          HasDerivAt g₁ (C * (((k + 1 : ℕ) : ℝ) * s ^ k) - f' s) s :=
        fun s hs => (hP s).sub (hderiv s (hsub hs))
      have hmono : MonotoneOn g₁ (Icc 0 r) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        · exact fun s hs => (hg₁ s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hg₁ s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          rw [(hg₁ s hs').deriv]
          have hb := (abs_le.mp (hbound s (hsub hs'))).2
          rw [abs_of_nonneg hs'.1] at hb
          linarith
      have h0_le := hmono ⟨le_rfl, h0r⟩ ⟨h0r, le_rfl⟩ h0r
      dsimp [g₁] at h0_le
      rw [zero_pow (Nat.succ_ne_zero k), mul_zero, hf0, sub_zero] at h0_le
      linarith
    have hlower : -(C * r ^ (k + 1)) ≤ f r := by
      let g₂ : ℝ → ℝ := fun z => C * z ^ (k + 1) + f z
      have hg₂ : ∀ s ∈ Icc 0 r,
          HasDerivAt g₂ (C * (((k + 1 : ℕ) : ℝ) * s ^ k) + f' s) s :=
        fun s hs => (hP s).add (hderiv s (hsub hs))
      have hmono : MonotoneOn g₂ (Icc 0 r) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        · exact fun s hs => (hg₂ s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hg₂ s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          rw [(hg₂ s hs').deriv]
          have hb := (abs_le.mp (hbound s (hsub hs'))).1
          rw [abs_of_nonneg hs'.1] at hb
          linarith
      have h0_le := hmono ⟨le_rfl, h0r⟩ ⟨h0r, le_rfl⟩ h0r
      dsimp [g₂] at h0_le
      rw [zero_pow (Nat.succ_ne_zero k), mul_zero, hf0, add_zero] at h0_le
      linarith
    rw [abs_of_nonneg h0r]
    exact abs_le.mpr ⟨hlower, hupper⟩
  · have hsub : Icc r 0 ⊆ Icc (-r_max) r_max := fun s hs =>
      ⟨le_trans hr.1 hs.1, le_trans hs.2 hr_max⟩
    have hP : ∀ s : ℝ, HasDerivAt (fun z => C * (-z) ^ (k + 1))
        (-(C * (((k + 1 : ℕ) : ℝ) * (-s) ^ k))) s := fun s => by
      have hc := ((hasDerivAt_neg s).pow (k + 1)).const_mul C
      have hsub_k : k + 1 - 1 = k := rfl
      rw [hsub_k] at hc
      convert hc using 1
      ring
    have hupper : f r ≤ C * (-r) ^ (k + 1) := by
      let h₁ : ℝ → ℝ := fun z => C * (-z) ^ (k + 1) - f z
      have hh₁ : ∀ s ∈ Icc r 0,
          HasDerivAt h₁ (-(C * (((k + 1 : ℕ) : ℝ) * (-s) ^ k)) - f' s) s :=
        fun s hs => (hP s).sub (hderiv s (hsub hs))
      have hanti : AntitoneOn h₁ (Icc r 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc r 0)
        · exact fun s hs => (hh₁ s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hh₁ s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          rw [(hh₁ s hs').deriv]
          have hb := (abs_le.mp (hbound s (hsub hs'))).1
          rw [abs_of_nonpos hs'.2] at hb
          linarith
      have h0_le := hanti ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0
      dsimp [h₁] at h0_le
      rw [neg_zero, zero_pow (Nat.succ_ne_zero k), mul_zero, hf0, sub_zero] at h0_le
      linarith
    have hlower : -(C * (-r) ^ (k + 1)) ≤ f r := by
      let h₂ : ℝ → ℝ := fun z => C * (-z) ^ (k + 1) + f z
      have hh₂ : ∀ s ∈ Icc r 0,
          HasDerivAt h₂ (-(C * (((k + 1 : ℕ) : ℝ) * (-s) ^ k)) + f' s) s :=
        fun s hs => (hP s).add (hderiv s (hsub hs))
      have hanti : AntitoneOn h₂ (Icc r 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc r 0)
        · exact fun s hs => (hh₂ s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hh₂ s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          rw [(hh₂ s hs').deriv]
          have hb := (abs_le.mp (hbound s (hsub hs'))).2
          rw [abs_of_nonpos hs'.2] at hb
          linarith
      have h0_le := hanti ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0
      dsimp [h₂] at h0_le
      rw [neg_zero, zero_pow (Nat.succ_ne_zero k), mul_zero, hf0, add_zero] at h0_le
      linarith
    have _ := hC
    rw [abs_of_nonpos hr0]
    exact abs_le.mpr ⟨hlower, hupper⟩

/-- First-order two-sided MVT bound (`|f r| ≤ M * |r|`) and quotient bound (`|f r / r| ≤ M`). -/
lemma mvt_abs_le_mul_abs {f f' : ℝ → ℝ} {r_max M : ℝ}
    (hr_max : 0 ≤ r_max) (hM : 0 ≤ M)
    (hderiv : ∀ s ∈ Icc (-r_max) r_max, HasDerivAt f (f' s) s)
    (hf0 : f 0 = 0)
    (hbd : ∀ s ∈ Icc (-r_max) r_max, |f' s| ≤ M) :
    (∀ r ∈ Icc (-r_max) r_max, |f r| ≤ M * |r|) ∧
    (∀ r ∈ Icc (-r_max) r_max, r ≠ 0 → |f r / r| ≤ M) := by
  have h1 : ∀ r ∈ Icc (-r_max) r_max, |f r| ≤ M * |r| := by
    intro r hr
    simpa using mvt_abs_le_pow_succ f f' 0 hr_max hM hderiv hf0
      (fun s hs => by simpa using hbd s hs) r hr
  refine ⟨h1, fun r hr hr_ne => ?_⟩
  rw [abs_div, div_le_iff₀ (abs_pos.mpr hr_ne)]
  exact h1 r hr

/-- Second-order two-sided MVT bound (`|f r| ≤ (M₂ / 2) * r²`) and quotient bound
(`|f r / r²| ≤ M₂ / 2`) when `f 0 = 0` and `f' 0 = 0`. -/
lemma mvt_abs_le_half_mul_sq {f f' f'' : ℝ → ℝ} {r_max M₂ : ℝ}
    (hr_max : 0 ≤ r_max) (hM₂ : 0 ≤ M₂)
    (hderiv1 : ∀ s ∈ Icc (-r_max) r_max, HasDerivAt f (f' s) s)
    (hderiv2 : ∀ s ∈ Icc (-r_max) r_max, HasDerivAt f' (f'' s) s)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hbd2 : ∀ s ∈ Icc (-r_max) r_max, |f'' s| ≤ M₂) :
    (∀ r ∈ Icc (-r_max) r_max, |f r| ≤ (M₂ / 2) * r ^ 2) ∧
    (∀ r ∈ Icc (-r_max) r_max, r ≠ 0 → |f r / r ^ 2| ≤ M₂ / 2) := by
  have h1 := (mvt_abs_le_mul_abs hr_max hM₂ hderiv2 hf'0 hbd2).1
  have h2 : ∀ r ∈ Icc (-r_max) r_max, |f r| ≤ (M₂ / 2) * r ^ 2 := by
    intro r hr
    have hm := mvt_abs_le_pow_succ f f' 1 hr_max (by positivity : 0 ≤ M₂ / 2) hderiv1 hf0
      (fun s hs => by
        have hs1 := h1 s hs
        push_cast; linarith) r hr
    rwa [sq_abs] at hm
  refine ⟨h2, fun r hr hr_ne => ?_⟩
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr_ne
  rw [abs_div, abs_of_pos hr2_pos, div_le_iff₀ hr2_pos]
  exact h2 r hr

/-- Uniform bound on the radial derivative `(r * f' r - f r) / r²` of `f r / r` when `f 0 = 0` and
`|f'' s| ≤ M₂`. -/
lemma mvt_deriv_div_le {f f' f'' : ℝ → ℝ} {r_max M₂ : ℝ}
    (hr_max : 0 ≤ r_max) (hM₂ : 0 ≤ M₂)
    (hderiv1 : ∀ s ∈ Icc (-r_max) r_max, HasDerivAt f (f' s) s)
    (hderiv2 : ∀ s ∈ Icc (-r_max) r_max, HasDerivAt f' (f'' s) s)
    (hf0 : f 0 = 0)
    (hbd2 : ∀ s ∈ Icc (-r_max) r_max, |f'' s| ≤ M₂) :
    ∀ r ∈ Icc (-r_max) r_max, r ≠ 0 →
      HasDerivAt (fun s => f s / s) ((r * f' r - f r) / r ^ 2) r ∧
      |(r * f' r - f r) / r ^ 2| ≤ M₂ / 2 := by
  let N_fn : ℝ → ℝ := fun s => s * f' s - f s
  have hN_deriv : ∀ s ∈ Icc (-r_max) r_max, HasDerivAt N_fn (s * f'' s) s := by
    intro s hs
    have hmul := (hasDerivAt_id' s).fun_mul (hderiv2 s hs)
    have hsub := hmul.fun_sub (hderiv1 s hs)
    convert hsub using 1
    ring
  have hN0 : N_fn 0 = 0 := by simp [N_fn, hf0]
  have hN_bd : ∀ r ∈ Icc (-r_max) r_max, |N_fn r| ≤ (M₂ / 2) * r ^ 2 := by
    intro r hr
    have hm := mvt_abs_le_pow_succ N_fn (fun s => s * f'' s) 1 hr_max
      (by positivity : 0 ≤ M₂ / 2) hN_deriv hN0
      (fun s hs => by
        rw [abs_mul, pow_one]
        have hm' := mul_le_mul_of_nonneg_left (hbd2 s hs) (abs_nonneg s)
        push_cast; linarith) r hr
    rwa [sq_abs] at hm
  intro r hr hr_ne
  refine ⟨?_, ?_⟩
  · have hd := (hderiv1 r hr).fun_div (hasDerivAt_id' r) hr_ne
    convert hd using 1
    ring
  · have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr_ne
    rw [abs_div, abs_of_pos hr2_pos, div_le_iff₀ hr2_pos]
    exact hN_bd r hr

/-! ### Corotating Gaussian Null Jacobian and Inverse Metric Factorization (`0 sorry`) -/

/-- `4 × 4` column Jacobian matrix `J_corot(r, y, θ)` of the corotating Gaussian null map
`(v_K, r, y, θ̃) ↦ ΦT v_K (Ψ₀ r (sphereChart2 y (θ̃ - Ω_rot v_K)))` at `v_K = 0`:
columns are `[K(x), Γ_DL(Ψ₀ 0 q) • L₀(x), d(Ψ₀ r)_q (sphereChartDy3 y θ), d(Ψ₀ r)_q (sphereChartDphi3 y θ)]`
at `q = sphereChart2 y θ`, `x = Ψ₀ r q`. -/
def corotGncJacMat4 (T Z L₀ : VecField4) (Γ_DL : Vec4 → ℝ) (Ω_rot : ℝ)
    (Ψ₀ : ℝ → Vec3 → Vec4) (r y θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let q := sphereChart2 y θ
  let x := Ψ₀ r q
  fun μ A =>
    match A with
    | ⟨0, _⟩ => collarHorizonGen4 T Z Ω_rot x μ
    | ⟨1, _⟩ => Γ_DL (Ψ₀ 0 q) * L₀ x μ
    | ⟨2, _⟩ => (fderiv ℝ (Ψ₀ r) q (sphereChartDy3 y θ)) μ
    | ⟨3, _⟩ => (fderiv ℝ (Ψ₀ r) q (sphereChartDphi3 y θ)) μ

lemma inner_sphereChart2_sphereChartDy3 {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
    @inner ℝ Vec3 _ (sphereChart2 y θ) (sphereChartDy3 y θ) = 0 := by
  have hs_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hs_ne : Real.sqrt (1 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  rw [vec3_inner_eq_sum, Fin.sum_univ_three]
  simp only [sphereChart2, sphereChartDy3, mkVec3,
    PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply]
  change (Real.sqrt (1 - y ^ 2) * Real.cos θ) * ((1 / Real.sqrt (1 - y ^ 2)) * (-y * Real.cos θ)) +
      (Real.sqrt (1 - y ^ 2) * Real.sin θ) * ((1 / Real.sqrt (1 - y ^ 2)) * (-y * Real.sin θ)) +
      y * ((1 / Real.sqrt (1 - y ^ 2)) * Real.sqrt (1 - y ^ 2)) = 0
  have hcs := Real.cos_sq_add_sin_sq θ
  field_simp [hs_ne]
  linear_combination -y * hcs

lemma inner_sphereChart2_sphereChartDphi3 (y θ : ℝ) :
    @inner ℝ Vec3 _ (sphereChart2 y θ) (sphereChartDphi3 y θ) = 0 := by
  rw [vec3_inner_eq_sum, Fin.sum_univ_three]
  simp only [sphereChart2, sphereChartDphi3, sphereAzimuthVec3, mkVec3,
    PiLp.smul_apply, smul_eq_mul]
  change (Real.sqrt (1 - y ^ 2) * Real.cos θ) * (Real.sqrt (1 - y ^ 2) * (-Real.sin θ)) +
      (Real.sqrt (1 - y ^ 2) * Real.sin θ) * (Real.sqrt (1 - y ^ 2) * Real.cos θ) +
      y * (Real.sqrt (1 - y ^ 2) * 0) = 0
  ring

/-- Exact metric pullback identity
`J_corot(r, y, θ)ᵀ * g(Ψ₀ r q) * J_corot(r, y, θ) = boostedGncMat4 r Γ₀ F h₁ h₂ g₁₁ g₁₂ g₂₂`
and exact contravariant inverse metric factorization
`(g(Ψ₀ r q))⁻¹ = J_corot(r, y, θ) * boostedGncInvMat4 r Γ₀ F h₁ h₂ g₁₁ g₁₂ g₂₂ * J_corot(r, y, θ)ᵀ`
without requiring any chart inversion (`0 sorry`). -/
theorem corotGncJacMat4_gram_and_inv_metric_eq
    {g : Sym2Field4} {T Z L₀ : VecField4} {Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {Ω_rot r y θ F h₁ h₂ : ℝ}
    (hy : y ∈ Ioo (-1 : ℝ) 1)
    (hSymm : (g (Ψ₀ r (sphereChart2 y θ))).IsSymm)
    (hdet_g : (g (Ψ₀ r (sphereChart2 y θ))).det ≠ 0)
    (hΓ_ne : Γ_DL (Ψ₀ 0 (sphereChart2 y θ)) ≠ 0)
    (hL₀_null : quadForm4 (g (Ψ₀ r (sphereChart2 y θ))) (L₀ (Ψ₀ r (sphereChart2 y θ))) = 0)
    (hKL₀ : bilinForm4 (g (Ψ₀ r (sphereChart2 y θ)))
      (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ)))
      (L₀ (Ψ₀ r (sphereChart2 y θ))) = 1)
    (hL₀_orth : ∀ u : Vec3, @inner ℝ Vec3 _ (sphereChart2 y θ) u = 0 →
      bilinForm4 (g (Ψ₀ r (sphereChart2 y θ))) (L₀ (Ψ₀ r (sphereChart2 y θ)))
        (fderiv ℝ (Ψ₀ r) (sphereChart2 y θ) u) = 0)
    (hKK : quadForm4 (g (Ψ₀ r (sphereChart2 y θ)))
      (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ))) = r ^ 2 * F)
    (hKy : bilinForm4 (g (Ψ₀ r (sphereChart2 y θ)))
      (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ)))
      (fderiv ℝ (Ψ₀ r) (sphereChart2 y θ) (sphereChartDy3 y θ)) = r * h₁)
    (hKp : bilinForm4 (g (Ψ₀ r (sphereChart2 y θ)))
      (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ)))
      (fderiv ℝ (Ψ₀ r) (sphereChart2 y θ) (sphereChartDphi3 y θ)) = r * h₂) :
    let q := sphereChart2 y θ
    let x := Ψ₀ r q
    let J := corotGncJacMat4 T Z L₀ Γ_DL Ω_rot Ψ₀ r y θ
    let Γ₀ := Γ_DL (Ψ₀ 0 q)
    let Vy := fderiv ℝ (Ψ₀ r) q (sphereChartDy3 y θ)
    let Vp := fderiv ℝ (Ψ₀ r) q (sphereChartDphi3 y θ)
    let g₁₁ := quadForm4 (g x) Vy
    let g₁₂ := bilinForm4 (g x) Vy Vp
    let g₂₂ := quadForm4 (g x) Vp
    J.transpose * g x * J = boostedGncMat4 r Γ₀ F h₁ h₂ g₁₁ g₁₂ g₂₂ ∧
    (g₁₁ * g₂₂ - g₁₂ ^ 2 ≠ 0 →
      (g x)⁻¹ = J * boostedGncInvMat4 r Γ₀ F h₁ h₂ g₁₁ g₁₂ g₂₂ * J.transpose) := by
  intro q x J Γ₀ Vy Vp g₁₁ g₁₂ g₂₂
  have hLy : bilinForm4 (g x) (L₀ x) Vy = 0 :=
    hL₀_orth (sphereChartDy3 y θ) (inner_sphereChart2_sphereChartDy3 hy θ)
  have hLp : bilinForm4 (g x) (L₀ x) Vp = 0 :=
    hL₀_orth (sphereChartDphi3 y θ) (inner_sphereChart2_sphereChartDphi3 y θ)
  have hgram : J.transpose * g x * J = boostedGncMat4 r Γ₀ F h₁ h₂ g₁₁ g₁₂ g₂₂ := by
    have hmul_entry : ∀ A B : Fin 4,
        (J.transpose * g x * J) A B =
          ∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * J μ A * J ν B := by
      intro A B
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => by ring
    ext A B
    rw [hmul_entry A B]
    fin_cases A <;> fin_cases B <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        J, corotGncJacMat4, boostedGncMat4,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val]
    · exact hKK
    · have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4,
            g x μ ν * collarHorizonGen4 T Z Ω_rot x μ * (Γ₀ * L₀ x ν)) =
          Γ₀ * bilinForm4 (g x) (collarHorizonGen4 T Z Ω_rot x) (L₀ x) := by
        unfold bilinForm4; simp only [Fin.sum_univ_four]; ring
      rw [h1, hKL₀, mul_one]
    · exact hKy
    · exact hKp
    · have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4,
            g x μ ν * (Γ₀ * L₀ x μ) * collarHorizonGen4 T Z Ω_rot x ν) =
          Γ₀ * bilinForm4 (g x) (L₀ x) (collarHorizonGen4 T Z Ω_rot x) := by
        unfold bilinForm4; simp only [Fin.sum_univ_four]; ring
      rw [h1, bilinForm4_symm hSymm, hKL₀, mul_one]
    · have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * (Γ₀ * L₀ x μ) * (Γ₀ * L₀ x ν)) =
          Γ₀ ^ 2 * quadForm4 (g x) (L₀ x) := by
        unfold quadForm4 bilinForm4; simp only [Fin.sum_univ_four]; ring
      rw [h1, hL₀_null, mul_zero]
    · have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * (Γ₀ * L₀ x μ) * Vy ν) =
          Γ₀ * bilinForm4 (g x) (L₀ x) Vy := by
        unfold bilinForm4; simp only [Fin.sum_univ_four]; ring
      rw [h1, hLy, mul_zero]
    · have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * (Γ₀ * L₀ x μ) * Vp ν) =
          Γ₀ * bilinForm4 (g x) (L₀ x) Vp := by
        unfold bilinForm4; simp only [Fin.sum_univ_four]; ring
      rw [h1, hLp, mul_zero]
    · change bilinForm4 (g x) Vy (collarHorizonGen4 T Z Ω_rot x) = r * h₁
      rw [bilinForm4_symm hSymm]; exact hKy
    · have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * Vy μ * (Γ₀ * L₀ x ν)) =
          Γ₀ * bilinForm4 (g x) Vy (L₀ x) := by
        unfold bilinForm4; simp only [Fin.sum_univ_four]; ring
      rw [h1, bilinForm4_symm hSymm, hLy, mul_zero]
    · rfl
    · rfl
    · change bilinForm4 (g x) Vp (collarHorizonGen4 T Z Ω_rot x) = r * h₂
      rw [bilinForm4_symm hSymm]; exact hKp
    · have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * Vp μ * (Γ₀ * L₀ x ν)) =
          Γ₀ * bilinForm4 (g x) Vp (L₀ x) := by
        unfold bilinForm4; simp only [Fin.sum_univ_four]; ring
      rw [h1, bilinForm4_symm hSymm, hLp, mul_zero]
    · exact bilinForm4_symm hSymm Vp Vy
    · rfl
  refine ⟨hgram, fun hΔ => ?_⟩
  let G := boostedGncMat4 r Γ₀ F h₁ h₂ g₁₁ g₁₂ g₂₂
  let Ginv := boostedGncInvMat4 r Γ₀ F h₁ h₂ g₁₁ g₁₂ g₂₂
  have hG_det : G.det ≠ 0 := by
    dsimp [G]; rw [boostedGncMat4_det]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hΓ_ne)) hΔ
  have hJ_det : J.det ≠ 0 := by
    intro hJ0
    have hd := congr_arg Matrix.det hgram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hJ0, mul_zero] at hd
    exact hG_det hd.symm
  have hJT_det : J.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hmul : g x * (J * Ginv * J.transpose) = 1 := by
    have h1 : J.transpose * (g x * (J * Ginv * J.transpose)) = J.transpose := by
      calc J.transpose * (g x * (J * Ginv * J.transpose))
          = (J.transpose * g x * J) * Ginv * J.transpose := by
              simp only [Matrix.mul_assoc]
        _ = G * Ginv * J.transpose := by rw [hgram]
        _ = 1 * J.transpose := by rw [boostedGncMat4_mul_inv hΓ_ne hΔ]
        _ = J.transpose := Matrix.one_mul _
    calc g x * (J * Ginv * J.transpose)
        = (J.transpose⁻¹ * J.transpose) * (g x * (J * Ginv * J.transpose)) := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJT_det), Matrix.one_mul]
      _ = J.transpose⁻¹ * (J.transpose * (g x * (J * Ginv * J.transpose))) := by
            simp only [Matrix.mul_assoc]
      _ = J.transpose⁻¹ * J.transpose := by rw [h1]
      _ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJT_det)
  calc (g x)⁻¹ = (g x)⁻¹ * (g x * (J * Ginv * J.transpose)) := by rw [hmul, Matrix.mul_one]
    _ = ((g x)⁻¹ * g x) * (J * Ginv * J.transpose) := by simp only [Matrix.mul_assoc]
    _ = J * Ginv * J.transpose := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_g), Matrix.one_mul]

/-! ### Smooth Even-in-`q₀` Sphere Profiles Lifted to Global `C¹(ℝ × ℝ)` `(t, y)` Coefficients (`0 sorry`) -/

/-- Extended `y`-derivative on `Ioo (-r_reg) r_reg ×ˢ Icc (-1) 1` of `y ↦ F (r, mkVec3 √(1-y²) 0 y)`
for any `C²` function `F : ℝ × Vec3 → ℝ` satisfying `F (r, mkVec3 (-u) 0 y) = F (r, mkVec3 u 0 y)`. -/
def evenSphereDerivY (F : ℝ × Vec3 → ℝ) (r y : ℝ) : ℝ :=
  let s := Real.sqrt (1 - y ^ 2)
  let p : ℝ × Vec3 := (r, mkVec3 s 0 y)
  if s = 0 then
    -y * fderiv ℝ (fderiv ℝ F) p (0, basisVec3 0) (0, basisVec3 0) +
      fderiv ℝ F p (0, basisVec3 2)
  else
    -y * (fderiv ℝ F p (0, basisVec3 0) / s) +
      fderiv ℝ F p (0, basisVec3 2)

/-- Clamped global `(r, y) ∈ ℝ × ℝ` `y`-derivative `evenSphereDerivY F r (clampLat1 y)`. -/
def evenSphereDerivYClamped (F : ℝ × Vec3 → ℝ) (r y : ℝ) : ℝ :=
  evenSphereDerivY F r (clampLat1 y)

/-- Global `C¹` extension in `y ∈ ℝ` of `y ↦ F (r, mkVec3 √(1 - y²) 0 y)` defined via linear ramp
outside `[-1, 1]`. -/
def evenSphereExtY (F : ℝ × Vec3 → ℝ) (r y : ℝ) : ℝ :=
  if y < -1 then
    F (r, mkVec3 0 0 (-1)) + (y + 1) * evenSphereDerivY F r (-1)
  else if 1 < y then
    F (r, mkVec3 0 0 1) + (y - 1) * evenSphereDerivY F r 1
  else
    F (r, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y)

/-- Radial derivative `∂_r (evenSphereExtY F r y)` on `Ioo (-r_reg) r_reg × ℝ`. -/
def evenSphereExtDr (F : ℝ × Vec3 → ℝ) (r y : ℝ) : ℝ :=
  let dF_r : ℝ × Vec3 → ℝ := fun p => fderiv ℝ F p (1, 0)
  evenSphereExtY dF_r r y

/-- Meridian semicircle `{(√(1 - y²), 0, y) | y ∈ [-1, 1]} ⊆ unitSphere2`. -/
def meridianArc2 : Set Vec3 :=
  {q : Vec3 | ∃ y ∈ Icc (-1 : ℝ) 1, q = mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y}

lemma mkVec3_sqrt_mem_unitSphere2 {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y ∈ unitSphere2 := by
  have h : mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y = sphereChart2 y 0 := by
    ext i; fin_cases i <;> simp [sphereChart2, mkVec3]
  rw [h]
  exact sphereChart2_mem_unitSphere2 hy 0

lemma meridianArc2_subset_unitSphere2 : meridianArc2 ⊆ unitSphere2 := by
  rintro q ⟨y, hy, rfl⟩
  exact mkVec3_sqrt_mem_unitSphere2 hy

lemma mkVec3_sqrt_mem_meridianArc2 {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y ∈ meridianArc2 :=
  ⟨y, hy, rfl⟩

lemma mkVec3_pole_mem_unitSphere2 (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    mkVec3 0 0 σ ∈ unitSphere2 := by
  rcases hσ with rfl | rfl <;>
    simp [unitSphere2, EuclideanSpace.norm_eq, Fin.sum_univ_three, mkVec3]

lemma mkVec3_pole_mem_meridianArc2 (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    mkVec3 0 0 σ ∈ meridianArc2 := by
  rcases hσ with rfl | rfl
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    simp
  · refine ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩
    simp

lemma fderiv_even_q0_eq_zero_at_axis
    {r_reg : ℝ} {O_reg : Set Vec3} (hOpen_O : IsOpen O_reg)
    {F : ℝ × Vec3 → ℝ}
    (hF_C1 : ContDiffOn ℝ 1 F (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hF_even : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
      F (r, mkVec3 (-u) 0 y) = F (r, mkVec3 u 0 y))
    {r y : ℝ} (hr : r ∈ Ioo (-r_reg) r_reg) (h0 : mkVec3 0 0 y ∈ O_reg) :
    fderiv ℝ F (r, mkVec3 0 0 y) (0, basisVec3 0) = 0 := by
  have hOpenS : IsOpen (Ioo (-r_reg) r_reg ×ˢ O_reg) := isOpen_Ioo.prod hOpen_O
  have hdiff : DifferentiableAt ℝ F (r, mkVec3 0 0 y) :=
    (hF_C1.contDiffAt (hOpenS.mem_nhds ⟨hr, h0⟩)).differentiableAt one_ne_zero
  let γ : ℝ → ℝ × Vec3 := fun u => (r, mkVec3 u 0 y)
  have hq_pos_d : HasDerivAt (fun u : ℝ => mkVec3 u 0 y) (basisVec3 0) 0 := by
    refine hasDerivAt_vec3_of_coords fun i => ?_
    fin_cases i
    · simpa [mkVec3, basisVec3, EuclideanSpace.single] using hasDerivAt_id' (0 : ℝ)
    · simpa [mkVec3, basisVec3, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [mkVec3, basisVec3, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) y
  have hγ_deriv : HasDerivAt γ ((0 : ℝ), basisVec3 0) 0 :=
    (hasDerivAt_const (0 : ℝ) r).prodMk hq_pos_d
  have hd_pos : HasDerivAt (F ∘ γ) (fderiv ℝ F (r, mkVec3 0 0 y) (0, basisVec3 0)) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
  have hq_neg_d : HasDerivAt (fun u : ℝ => mkVec3 (-u) 0 y) (-basisVec3 0) 0 := by
    refine hasDerivAt_vec3_of_coords fun i => ?_
    fin_cases i
    · have hn : HasDerivAt (fun u : ℝ => -u) (-1 : ℝ) 0 := by
        have h0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))
        have hf : (fun u : ℝ => (0 : ℝ) - u) = (fun u : ℝ => -u) := by ext u; ring
        have hv : (0 : ℝ) - 1 = -1 := by ring
        rwa [hf, hv] at h0
      simpa [mkVec3, basisVec3, EuclideanSpace.single] using hn
    · simpa [mkVec3, basisVec3, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [mkVec3, basisVec3, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) y
  have hγ_neg_deriv : HasDerivAt (fun u : ℝ => (r, mkVec3 (-u) 0 y)) ((0 : ℝ), -basisVec3 0) 0 :=
    (hasDerivAt_const (0 : ℝ) r).prodMk hq_neg_d
  have hd_neg : HasDerivAt (fun u => (F ∘ γ) (-u))
      (-(fderiv ℝ F (r, mkVec3 0 0 y) (0, basisVec3 0))) 0 := by
    have hdiff_neg : DifferentiableAt ℝ F (r, mkVec3 (-(0 : ℝ)) 0 y) := by simpa using hdiff
    have hc := hdiff_neg.hasFDerivAt.comp_hasDerivAt 0 hγ_neg_deriv
    have h0_eq : mkVec3 (-(0 : ℝ)) 0 y = mkVec3 0 0 y := by simp
    rw [h0_eq] at hc
    have hlin : fderiv ℝ F (r, mkVec3 0 0 y) ((0 : ℝ), -basisVec3 0) =
        -(fderiv ℝ F (r, mkVec3 0 0 y) ((0 : ℝ), basisVec3 0)) := by
      have hv : ((0 : ℝ), -basisVec3 0) = -((0 : ℝ), basisVec3 0) := by ext <;> simp
      rw [hv, map_neg]
    rwa [hlin] at hc
  rcases Metric.isOpen_iff.mp hOpen_O (mkVec3 0 0 y) h0 with ⟨δ, hδ_pos, hball⟩
  have hev_even : (fun u => (F ∘ γ) (-u)) =ᶠ[nhds (0 : ℝ)] (F ∘ γ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with u hu
    have hu_abs : |u| < δ := by simpa [Real.dist_eq] using hu
    have hmem : ∀ v : ℝ, |v| < δ → mkVec3 v 0 y ∈ O_reg := by
      intro v hv
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hn : ‖mkVec3 v 0 y - mkVec3 0 0 y‖ = |v| := by
        rw [EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_three, mkVec3, PiLp.sub_apply, WithLp.equiv_symm_apply,
          Real.norm_eq_abs, sq_abs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        have hsq : (v - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2 + (y - y) ^ 2 = v ^ 2 := by ring
        rw [hsq, Real.sqrt_sq_eq_abs]
      rwa [hn]
    exact hF_even r hr u y (hmem u hu_abs) (hmem (-u) (by rwa [abs_neg]))
  have hd_neg' : HasDerivAt (F ∘ γ) (-(fderiv ℝ F (r, mkVec3 0 0 y) (0, basisVec3 0))) 0 :=
    hd_neg.congr_of_eventuallyEq hev_even.symm
  have heq := hd_pos.unique hd_neg'
  linarith

/-- Continuity of `evenSphereDerivY F` on `Ioo (-r_reg) r_reg ×ˢ Icc (-1) 1` across both poles
`y = ±1` (`0 sorry`). -/
lemma continuousOn_evenSphereDerivY
    {r_reg : ℝ} {O_reg : Set Vec3} (hOpen_O : IsOpen O_reg) (hS2_O : meridianArc2 ⊆ O_reg)
    {F : ℝ × Vec3 → ℝ}
    (hF_C2 : ContDiffOn ℝ 2 F (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hF_even : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
      F (r, mkVec3 (-u) 0 y) = F (r, mkVec3 u 0 y)) :
    ContinuousOn (Function.uncurry (evenSphereDerivY F))
      (Ioo (-r_reg) r_reg ×ˢ Icc (-1 : ℝ) 1) := by
  have hOpenS : IsOpen (Ioo (-r_reg) r_reg ×ˢ O_reg) := isOpen_Ioo.prod hOpen_O
  have hF_C1 : ContDiffOn ℝ 1 F (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    hF_C2.of_le (by norm_num)
  have hdf_C1 : ContDiffOn ℝ 1 (fderiv ℝ F) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    hF_C2.fderiv_of_isOpen hOpenS (by norm_num)
  have hdf_cont : ContinuousOn (fderiv ℝ F) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    hF_C1.continuousOn_fderiv_of_isOpen hOpenS le_rfl
  have hd2f_cont : ContinuousOn (fderiv ℝ (fderiv ℝ F)) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    hdf_C1.continuousOn_fderiv_of_isOpen hOpenS le_rfl
  let ptMap : ℝ × ℝ → ℝ × Vec3 :=
    fun p => (p.1, mkVec3 (Real.sqrt (1 - p.2 ^ 2)) 0 p.2)
  have hpt_cont : Continuous ptMap :=
    continuous_fst.prodMk (continuous_mkVec3_of_coords
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_snd.pow 2)))
      continuous_const continuous_snd)
  have hpt_mem : ∀ p ∈ Ioo (-r_reg) r_reg ×ˢ Icc (-1 : ℝ) 1,
      ptMap p ∈ Ioo (-r_reg) r_reg ×ˢ O_reg := fun p hp =>
    ⟨hp.1, hS2_O (mkVec3_sqrt_mem_meridianArc2 hp.2)⟩
  have hterm2_cont : ContinuousOn
      (fun p : ℝ × ℝ => fderiv ℝ F (ptMap p) (0, basisVec3 2))
      (Ioo (-r_reg) r_reg ×ˢ Icc (-1 : ℝ) 1) :=
    ((hdf_cont.comp hpt_cont.continuousOn hpt_mem).clm_apply continuousOn_const)
  let quotFn : ℝ × ℝ → ℝ := fun p =>
    let s := Real.sqrt (1 - p.2 ^ 2)
    if s = 0 then fderiv ℝ (fderiv ℝ F) (ptMap p) (0, basisVec3 0) (0, basisVec3 0)
    else fderiv ℝ F (ptMap p) (0, basisVec3 0) / s
  suffices hquot_cont : ContinuousOn quotFn (Ioo (-r_reg) r_reg ×ˢ Icc (-1 : ℝ) 1) by
    have hfn : Function.uncurry (evenSphereDerivY F) =
        fun p : ℝ × ℝ => -p.2 * quotFn p + fderiv ℝ F (ptMap p) (0, basisVec3 2) := by
      ext ⟨r, y⟩; dsimp [evenSphereDerivY, quotFn, ptMap]
      split_ifs <;> ring
    rw [hfn]
    exact (continuous_snd.neg.continuousOn.mul hquot_cont).add hterm2_cont
  intro ⟨r₀, y₀⟩ hp₀
  by_cases hs₀ : Real.sqrt (1 - y₀ ^ 2) = 0
  · -- At a pole y₀ = ±1 (s₀ = 0): use 1D MVT on u ↦ ∂_{q₀} F(r, mkVec3 u 0 y) - u * L₀
    have hp₀_S : ptMap (r₀, y₀) ∈ Ioo (-r_reg) r_reg ×ˢ O_reg := hpt_mem (r₀, y₀) hp₀
    have hp₀_eq : ptMap (r₀, y₀) = (r₀, mkVec3 0 0 y₀) := by simp [ptMap, hs₀]
    set L₀ : ℝ := fderiv ℝ (fderiv ℝ F) (ptMap (r₀, y₀)) (0, basisVec3 0) (0, basisVec3 0)
    have hq₀_val : quotFn (r₀, y₀) = L₀ := by simp [quotFn, hs₀, L₀]
    rw [ContinuousWithinAt, hq₀_val, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let d2Fn : ℝ × Vec3 → ℝ :=
      fun q => fderiv ℝ (fderiv ℝ F) q (0, basisVec3 0) (0, basisVec3 0)
    have hd2_contAt : ContinuousAt d2Fn (ptMap (r₀, y₀)) :=
      ((hd2f_cont.clm_apply continuousOn_const).clm_apply continuousOn_const).continuousAt
        (hOpenS.mem_nhds hp₀_S)
    rcases Metric.continuousAt_iff.mp hd2_contAt (ε / 2) (by linarith) with ⟨δ₁, hδ₁_pos, hδ₁⟩
    rcases Metric.isOpen_iff.mp isOpen_Ioo r₀ hp₀.1 with ⟨δ_r, hδr_pos, hball_r⟩
    have h0y₀_O : mkVec3 0 0 y₀ ∈ O_reg := by
      have h := hp₀_S.2; dsimp [ptMap] at h; rwa [hs₀] at h
    rcases Metric.isOpen_iff.mp hOpen_O (mkVec3 0 0 y₀) h0y₀_O
      with ⟨δ_q, hδq_pos, hball_q⟩
    let δ_min := min (δ₁ / 2) (min δ_r (δ_q / 2))
    have hδm_pos : 0 < δ_min :=
      lt_min (by linarith) (lt_min hδr_pos (by linarith))
    have hpt_contAt : ContinuousAt ptMap (r₀, y₀) := hpt_cont.continuousAt
    rcases Metric.continuousAt_iff.mp hpt_contAt δ_min hδm_pos with ⟨δ, hδ_pos, hδ⟩
    refine ⟨min δ δ_min, lt_min hδ_pos hδm_pos, ?_⟩
    intro ⟨r, y⟩ hry_mem hry_dist
    have hd_pt : dist (ptMap (r, y)) (ptMap (r₀, y₀)) < δ_min :=
      hδ (lt_of_lt_of_le hry_dist (min_le_left _ _))
    rw [hp₀_eq, Prod.dist_eq] at hd_pt
    have hdr : dist r r₀ < δ_min := lt_of_le_of_lt (le_max_left _ _) hd_pt
    have hdq : dist (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) (mkVec3 0 0 y₀) < δ_min :=
      lt_of_le_of_lt (le_max_right _ _) hd_pt
    set s := Real.sqrt (1 - y ^ 2)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hnorm_u : ∀ u ∈ Icc (0 : ℝ) s,
        dist (mkVec3 u 0 y) (mkVec3 0 0 y₀) < δ_min := by
      intro u hu
      rw [dist_eq_norm] at hdq ⊢
      have hle : ‖mkVec3 u 0 y - mkVec3 0 0 y₀‖ ≤ ‖mkVec3 s 0 y - mkVec3 0 0 y₀‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        apply Real.sqrt_le_sqrt
        simp only [Fin.sum_univ_three, mkVec3, PiLp.sub_apply, WithLp.equiv_symm_apply,
          Real.norm_eq_abs, sq_abs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        nlinarith [hu.1, hu.2]
      exact lt_of_le_of_lt hle hdq
    by_cases hs : s = 0
    · have hqv : quotFn (r, y) = d2Fn (ptMap (r, y)) := by
        simp [quotFn, d2Fn, s, hs]
      rw [hqv]
      have hd1 : dist (ptMap (r, y)) (ptMap (r₀, y₀)) < δ₁ := by
        rw [hp₀_eq, Prod.dist_eq]
        exact lt_of_lt_of_le (max_lt hdr hdq) (le_trans (min_le_left _ _) (by linarith))
      exact lt_trans (hδ₁ hd1) (by linarith)
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs)
      have hqv : quotFn (r, y) = fderiv ℝ F (ptMap (r, y)) (0, basisVec3 0) / s := by
        simp [quotFn, s, hs]
      rw [hqv, Real.dist_eq]
      let g_u : ℝ → ℝ := fun u => fderiv ℝ F (r, mkVec3 u 0 y) (0, basisVec3 0) - u * L₀
      have hr_mem : r ∈ Ioo (-r_reg) r_reg :=
        hball_r (lt_of_lt_of_le hdr (le_trans (min_le_right _ _) (min_le_left _ _)))
      have h0y_O : mkVec3 0 0 y ∈ O_reg :=
        hball_q (lt_of_lt_of_le (hnorm_u 0 ⟨le_rfl, hs_nn⟩)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))))
      have hg0 : g_u 0 = 0 := by
        dsimp [g_u]
        rw [fderiv_even_q0_eq_zero_at_axis hOpen_O hF_C1 hF_even hr_mem h0y_O, zero_mul, sub_self]
      have hg_deriv : ∀ u ∈ Icc (0 : ℝ) s,
          HasDerivAt g_u (d2Fn (r, mkVec3 u 0 y) - L₀) u := by
        intro u hu
        have hu_O : mkVec3 u 0 y ∈ O_reg :=
          hball_q (lt_of_lt_of_le (hnorm_u u hu)
            (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))))
        have hdf_diff : DifferentiableAt ℝ (fderiv ℝ F) (r, mkVec3 u 0 y) :=
          (hdf_C1.contDiffAt (hOpenS.mem_nhds ⟨hr_mem, hu_O⟩)).differentiableAt one_ne_zero
        have hγ_d : HasDerivAt (fun z : ℝ => (r, mkVec3 z 0 y)) ((0 : ℝ), basisVec3 0) u := by
          refine (hasDerivAt_const u r).prodMk (hasDerivAt_vec3_of_coords fun i => ?_)
          fin_cases i
          · simpa [mkVec3, basisVec3, EuclideanSpace.single] using hasDerivAt_id' u
          · simpa [mkVec3, basisVec3, EuclideanSpace.single] using hasDerivAt_const u (0 : ℝ)
          · simpa [mkVec3, basisVec3, EuclideanSpace.single] using hasDerivAt_const u y
        have hd1 : HasDerivAt (fun z => fderiv ℝ F (r, mkVec3 z 0 y))
            (fderiv ℝ (fderiv ℝ F) (r, mkVec3 u 0 y) (0, basisVec3 0)) u :=
          hdf_diff.hasFDerivAt.comp_hasDerivAt u hγ_d
        have hd_app : HasDerivAt (fun z => fderiv ℝ F (r, mkVec3 z 0 y) (0, basisVec3 0))
            (d2Fn (r, mkVec3 u 0 y)) u := by
          have hc := hd1.clm_apply (hasDerivAt_const u ((0 : ℝ), basisVec3 0))
          simpa [d2Fn] using hc
        have hd_lin : HasDerivAt (fun z => z * L₀) L₀ u := by
          simpa using (hasDerivAt_id' u).mul_const L₀
        exact hd_app.fun_sub hd_lin
      have hg_bd : ∀ u ∈ Icc (0 : ℝ) s, |d2Fn (r, mkVec3 u 0 y) - L₀| ≤ ε / 2 := by
        intro u hu
        have hdist_u : dist ((r, mkVec3 u 0 y) : ℝ × Vec3) (ptMap (r₀, y₀)) < δ₁ := by
          rw [hp₀_eq, Prod.dist_eq]
          exact lt_of_lt_of_le (max_lt hdr (hnorm_u u hu))
            (le_trans (min_le_left _ _) (by linarith))
        exact (Real.dist_eq _ _ ▸ (hδ₁ hdist_u)).le
      -- Simple monotone/antitone bound on [0, s] gives |g_u s| ≤ (ε / 2) * s
      have hgu_le : |g_u s| ≤ (ε / 2) * s := by
        have hlin_u : ∀ u : ℝ, HasDerivAt (fun z => (ε / 2) * z) (ε / 2) u := fun u => by
          simpa using (hasDerivAt_id' u).const_mul (ε / 2)
        have hup : g_u s ≤ (ε / 2) * s := by
          let φ₁ : ℝ → ℝ := fun u => (ε / 2) * u - g_u u
          have hφ₁ : ∀ u ∈ Icc (0 : ℝ) s,
              HasDerivAt φ₁ ((ε / 2) - (d2Fn (r, mkVec3 u 0 y) - L₀)) u :=
            fun u hu => (hlin_u u).fun_sub (hg_deriv u hu)
          have hm : MonotoneOn φ₁ (Icc 0 s) := by
            apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
            · exact fun u hu => (hφ₁ u hu).continuousAt.continuousWithinAt
            · exact fun u hu => (hφ₁ u (interior_subset hu)).differentiableAt.differentiableWithinAt
            · intro u hu
              have hu' := interior_subset hu
              rw [(hφ₁ u hu').deriv]
              linarith [(abs_le.mp (hg_bd u hu')).2]
          have h0 := hm ⟨le_rfl, hs_nn⟩ ⟨hs_nn, le_rfl⟩ hs_nn
          dsimp [φ₁] at h0; rw [mul_zero, hg0, sub_zero] at h0; linarith
        have hlo : -((ε / 2) * s) ≤ g_u s := by
          let φ₂ : ℝ → ℝ := fun u => (ε / 2) * u + g_u u
          have hφ₂ : ∀ u ∈ Icc (0 : ℝ) s,
              HasDerivAt φ₂ ((ε / 2) + (d2Fn (r, mkVec3 u 0 y) - L₀)) u :=
            fun u hu => (hlin_u u).fun_add (hg_deriv u hu)
          have hm : MonotoneOn φ₂ (Icc 0 s) := by
            apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
            · exact fun u hu => (hφ₂ u hu).continuousAt.continuousWithinAt
            · exact fun u hu => (hφ₂ u (interior_subset hu)).differentiableAt.differentiableWithinAt
            · intro u hu
              have hu' := interior_subset hu
              rw [(hφ₂ u hu').deriv]
              linarith [(abs_le.mp (hg_bd u hu')).1]
          have h0 := hm ⟨le_rfl, hs_nn⟩ ⟨hs_nn, le_rfl⟩ hs_nn
          dsimp [φ₂] at h0; rw [mul_zero, hg0, add_zero] at h0; linarith
        exact abs_le.mpr ⟨hlo, hup⟩
      have hdiv_eq : fderiv ℝ F (ptMap (r, y)) (0, basisVec3 0) / s - L₀ = g_u s / s := by
        change fderiv ℝ F (r, mkVec3 s 0 y) (0, basisVec3 0) / s - L₀ =
          (fderiv ℝ F (r, mkVec3 s 0 y) (0, basisVec3 0) - s * L₀) / s
        field_simp [hs]
      rw [hdiv_eq, abs_div, abs_of_pos hs_pos, div_lt_iff₀ hs_pos]
      exact lt_of_le_of_lt hgu_le (mul_lt_mul_of_pos_right (by linarith) hs_pos)
  · -- Interior point y₀ ∈ (-1, 1) where s₀ = √(1 - y₀²) ≠ 0
    have hs_contAt : ContinuousAt (fun p : ℝ × ℝ => Real.sqrt (1 - p.2 ^ 2)) (r₀, y₀) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_snd.pow 2))).continuousAt
    have hev_ne : ∀ᶠ p : ℝ × ℝ in nhds (r₀, y₀), Real.sqrt (1 - p.2 ^ 2) ≠ 0 :=
      hs_contAt.eventually_ne hs₀
    have hnum_cwa : ContinuousWithinAt
        (fun p : ℝ × ℝ => fderiv ℝ F (ptMap p) (0, basisVec3 0))
        (Ioo (-r_reg) r_reg ×ˢ Icc (-1 : ℝ) 1) (r₀, y₀) :=
      ((hdf_cont.comp hpt_cont.continuousOn hpt_mem).clm_apply continuousOn_const) (r₀, y₀) hp₀
    have hdiv_cwa : ContinuousWithinAt
        (fun p : ℝ × ℝ => fderiv ℝ F (ptMap p) (0, basisVec3 0) / Real.sqrt (1 - p.2 ^ 2))
        (Ioo (-r_reg) r_reg ×ˢ Icc (-1 : ℝ) 1) (r₀, y₀) :=
      hnum_cwa.div hs_contAt.continuousWithinAt hs₀
    exact hdiv_cwa.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds
        (hev_ne.mono fun p hp => by simp [quotFn, hp]))
      (by simp [quotFn, hs₀])

/-- `evenSphereExtY F r y` agrees with the integral representation
`F (r, mkVec3 1 0 0) + ∫ u in 0..y, evenSphereDerivYClamped F r u` for all `y ∈ ℝ`, yielding
`HasDerivAt (evenSphereExtY F r) (evenSphereDerivYClamped F r y) y` everywhere on `ℝ` (`0 sorry`). -/
lemma hasDerivAt_evenSphereExtY_y
    {r_reg : ℝ} {O_reg : Set Vec3} (hOpen_O : IsOpen O_reg) (hS2_O : meridianArc2 ⊆ O_reg)
    {F : ℝ × Vec3 → ℝ}
    (hF_C2 : ContDiffOn ℝ 2 F (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hF_even : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
      F (r, mkVec3 (-u) 0 y) = F (r, mkVec3 u 0 y))
    {r : ℝ} (hr : r ∈ Ioo (-r_reg) r_reg) (y : ℝ) :
    HasDerivAt (evenSphereExtY F r) (evenSphereDerivYClamped F r y) y := by
  have hOpenS : IsOpen (Ioo (-r_reg) r_reg ×ˢ O_reg) := isOpen_Ioo.prod hOpen_O
  have hdy_cont_on : ContinuousOn (evenSphereDerivY F r) (Icc (-1 : ℝ) 1) := by
    have hc := continuousOn_evenSphereDerivY hOpen_O hS2_O hF_C2 hF_even
    exact hc.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨hr, hz⟩
  have hdy_cl_cont : Continuous (evenSphereDerivYClamped F r) :=
    hdy_cont_on.comp_continuous continuous_clampLat1 clampLat1_mem_Icc
  -- Interior y-derivative on (-1, 1)
  have h_ioo_deriv : ∀ z ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun w => F (r, mkVec3 (Real.sqrt (1 - w ^ 2)) 0 w))
        (evenSphereDerivY F r z) z := by
    intro z hz
    have hs_pos : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hsqrt_pos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr hs_pos
    have hsqrt_ne : Real.sqrt (1 - z ^ 2) ≠ 0 := hsqrt_pos.ne'
    have hF_C1 : ContDiffOn ℝ 1 F (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
      hF_C2.of_le (by norm_num)
    have hpz_mem : (r, mkVec3 (Real.sqrt (1 - z ^ 2)) 0 z) ∈ Ioo (-r_reg) r_reg ×ˢ O_reg :=
      ⟨hr, hS2_O (mkVec3_sqrt_mem_meridianArc2 ⟨hz.1.le, hz.2.le⟩)⟩
    have hdiff : DifferentiableAt ℝ F (r, mkVec3 (Real.sqrt (1 - z ^ 2)) 0 z) :=
      (hF_C1.contDiffAt (hOpenS.mem_nhds hpz_mem)).differentiableAt one_ne_zero
    have hsq_d : HasDerivAt (fun w : ℝ => Real.sqrt (1 - w ^ 2))
        (-z / Real.sqrt (1 - z ^ 2)) z := by
      have hpow2 : HasDerivAt (fun w : ℝ => w ^ 2) (1 * z + z * 1) z := by
        simpa [sq] using (hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)
      have hp' : HasDerivAt (fun w : ℝ => 1 - w ^ 2) (-2 * z) z := by
        have hsub := (hasDerivAt_const z (1 : ℝ)).fun_sub hpow2
        have hval : (0 : ℝ) - (1 * z + z * 1) = -2 * z := by ring
        rwa [hval] at hsub
      have hs := hp'.sqrt hs_pos.ne'
      have hs_val : (-2 * z) / (2 * Real.sqrt (1 - z ^ 2)) = -z / Real.sqrt (1 - z ^ 2) := by ring
      rwa [hs_val] at hs
    have hγ_d : HasDerivAt (fun w : ℝ => (r, mkVec3 (Real.sqrt (1 - w ^ 2)) 0 w))
        ((0 : ℝ), (-z / Real.sqrt (1 - z ^ 2)) • basisVec3 0 + basisVec3 2) z := by
      refine (hasDerivAt_const z r).prodMk (hasDerivAt_vec3_of_coords fun i => ?_)
      fin_cases i
      · simpa [mkVec3, basisVec3, EuclideanSpace.single] using hsq_d
      · simpa [mkVec3, basisVec3, EuclideanSpace.single] using hasDerivAt_const z (0 : ℝ)
      · simpa [mkVec3, basisVec3, EuclideanSpace.single] using hasDerivAt_id' z
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt z hγ_d
    have hlin : fderiv ℝ F (r, mkVec3 (Real.sqrt (1 - z ^ 2)) 0 z)
          ((0 : ℝ), (-z / Real.sqrt (1 - z ^ 2)) • basisVec3 0 + basisVec3 2) =
        evenSphereDerivY F r z := by
      have hv : ((0 : ℝ), (-z / Real.sqrt (1 - z ^ 2)) • basisVec3 0 + basisVec3 2) =
          (-z / Real.sqrt (1 - z ^ 2)) • ((0 : ℝ), basisVec3 0) + ((0 : ℝ), basisVec3 2) := by
        ext <;> simp
      rw [hv, map_add, map_smul, smul_eq_mul]
      simp only [evenSphereDerivY, hsqrt_ne, ↓reduceIte]
      ring
    rwa [hlin] at hcomp
  -- Equality with FTC integral on [-1, 1]
  let H_int : ℝ → ℝ := fun z =>
    F (r, mkVec3 1 0 0) + ∫ u in (0 : ℝ)..z, evenSphereDerivYClamped F r u
  have hH_deriv : ∀ z : ℝ, HasDerivAt H_int (evenSphereDerivYClamped F r z) z := by
    intro z
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hdy_cl_cont.intervalIntegrable (μ := volume) 0 z)
      (hdy_cl_cont.stronglyMeasurableAtFilter volume (nhds z))
      hdy_cl_cont.continuousAt
    simpa [H_int] using (hasDerivAt_const z (F (r, mkVec3 1 0 0))).fun_add hd
  have h_eq_ioo : ∀ z ∈ Ioo (-1 : ℝ) 1,
      F (r, mkVec3 (Real.sqrt (1 - z ^ 2)) 0 z) = H_int z := by
    intro z hz
    have hu_sub : Set.uIcc (0 : ℝ) z ⊆ Ioo (-1 : ℝ) 1 := by
      intro u hu
      rw [Set.mem_uIcc] at hu
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hftc := integral_eq_sub_of_hasDerivAt
      (f := fun w => F (r, mkVec3 (Real.sqrt (1 - w ^ 2)) 0 w))
      (f' := evenSphereDerivYClamped F r)
      (fun u hu => by
        have hu_ioo := hu_sub hu
        have hcl : evenSphereDerivYClamped F r u = evenSphereDerivY F r u := by
          dsimp [evenSphereDerivYClamped]
          rw [clampLat1_eq_of_mem ⟨hu_ioo.1.le, hu_ioo.2.le⟩]
        rw [hcl]
        exact h_ioo_deriv u hu_ioo)
      (hdy_cl_cont.intervalIntegrable 0 z)
    have h0_eq : mkVec3 (Real.sqrt (1 - (0 : ℝ) ^ 2)) 0 0 = mkVec3 1 0 0 := by
      ext i; fin_cases i <;> simp [mkVec3]
    rw [h0_eq] at hftc
    dsimp [H_int]
    linarith
  let lhs_cl : ℝ → ℝ :=
    fun z => F (r, mkVec3 (Real.sqrt (1 - (clampLat1 z) ^ 2)) 0 (clampLat1 z))
  have hlhs_cl_cont : Continuous lhs_cl := by
    have hF_c : ContinuousOn F (Ioo (-r_reg) r_reg ×ˢ O_reg) := hF_C2.continuousOn
    exact hF_c.comp_continuous
      (continuous_const.prodMk (continuous_mkVec3_of_coords
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_clampLat1.pow 2)))
        continuous_const continuous_clampLat1))
      fun z => ⟨hr, hS2_O (mkVec3_sqrt_mem_meridianArc2 (clampLat1_mem_Icc z))⟩
  have hH_cont : Continuous H_int :=
    Differentiable.continuous fun z => (hH_deriv z).differentiableAt
  have h_eq_icc : ∀ z ∈ Icc (-1 : ℝ) 1,
      F (r, mkVec3 (Real.sqrt (1 - z ^ 2)) 0 z) = H_int z := by
    intro z hz
    have hcl_eq : ∀ w ∈ Icc (-1 : ℝ) 1,
        lhs_cl w = F (r, mkVec3 (Real.sqrt (1 - w ^ 2)) 0 w) := fun w hw => by
      dsimp [lhs_cl]; rw [clampLat1_eq_of_mem hw]
    have hle1 := le_on_Icc_of_le_on_Ioo_continuous hlhs_cl_cont hH_cont
      (fun w hw => by rw [hcl_eq w ⟨hw.1.le, hw.2.le⟩]; exact (h_eq_ioo w hw).le) z hz
    have hle2 := le_on_Icc_of_le_on_Ioo_continuous hH_cont hlhs_cl_cont
      (fun w hw => by rw [hcl_eq w ⟨hw.1.le, hw.2.le⟩]; exact (h_eq_ioo w hw).ge) z hz
    rw [← hcl_eq z hz]
    exact le_antisymm hle1 hle2
  have h_ext_eq : evenSphereExtY F r = H_int := by
    ext z
    unfold evenSphereExtY
    by_cases hz_lt : z < -1
    · simp only [hz_lt, ↓reduceIte]
      have hm1 := h_eq_icc (-1) ⟨le_rfl, by norm_num⟩
      have hm1_pt : mkVec3 (Real.sqrt (1 - (-1 : ℝ) ^ 2)) 0 (-1) = mkVec3 0 0 (-1) := by
        ext i; fin_cases i <;> simp [mkVec3]
      rw [hm1_pt] at hm1
      rw [hm1]
      dsimp [H_int]
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hdy_cl_cont.intervalIntegrable (μ := volume) 0 (-1))
        (hdy_cl_cont.intervalIntegrable (μ := volume) (-1) z)).symm
      have hconst_seg : (∫ u in (-1 : ℝ)..z, evenSphereDerivYClamped F r u) =
          (z + 1) * evenSphereDerivY F r (-1) := by
        have hcongr : ∀ u ∈ Set.uIoc (-1 : ℝ) z,
            evenSphereDerivYClamped F r u = evenSphereDerivY F r (-1) := by
          intro u hu
          have hu_le : u ≤ -1 := by
            have h1 := uIoc_subset_uIcc hu
            rw [Set.uIcc_of_ge hz_lt.le] at h1
            exact h1.2
          dsimp [evenSphereDerivYClamped, clampLat1]
          rw [min_eq_right (by linarith : u ≤ 1), max_eq_left hu_le]
        rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => hcongr u hu),
            intervalIntegral.integral_const, smul_eq_mul]
        ring
      linarith [hsplit, hconst_seg]
    · simp only [hz_lt, ↓reduceIte]
      by_cases hz_gt : 1 < z
      · simp only [hz_gt, ↓reduceIte]
        have hp1 := h_eq_icc 1 ⟨by norm_num, le_rfl⟩
        have hp1_pt : mkVec3 (Real.sqrt (1 - (1 : ℝ) ^ 2)) 0 1 = mkVec3 0 0 1 := by
          ext i; fin_cases i <;> simp [mkVec3]
        rw [hp1_pt] at hp1
        rw [hp1]
        dsimp [H_int]
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals
          (hdy_cl_cont.intervalIntegrable (μ := volume) 0 1)
          (hdy_cl_cont.intervalIntegrable (μ := volume) 1 z)).symm
        have hconst_seg : (∫ u in (1 : ℝ)..z, evenSphereDerivYClamped F r u) =
            (z - 1) * evenSphereDerivY F r 1 := by
          have hcongr : ∀ u ∈ Set.uIoc (1 : ℝ) z,
              evenSphereDerivYClamped F r u = evenSphereDerivY F r 1 := by
            intro u hu
            have hu_ge : 1 ≤ u := by
              have h1 := uIoc_subset_uIcc hu
              rw [Set.uIcc_of_le hz_gt.le] at h1
              exact h1.1
            dsimp [evenSphereDerivYClamped, clampLat1]
            rw [min_eq_left hu_ge, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
          rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => hcongr u hu),
              intervalIntegral.integral_const, smul_eq_mul]
        linarith [hsplit, hconst_seg]
      · simp only [hz_gt, ↓reduceIte]
        exact h_eq_icc z ⟨not_lt.mp hz_lt, not_lt.mp hz_gt⟩
  rw [h_ext_eq]
  exact hH_deriv y

/-- Joint continuity of `evenSphereExtY F` on `Ioo (-r_reg) r_reg ×ˢ univ` (`0 sorry`). -/
lemma continuousOn_evenSphereExtY
    {r_reg : ℝ} {O_reg : Set Vec3} (hOpen_O : IsOpen O_reg) (hS2_O : meridianArc2 ⊆ O_reg)
    {F : ℝ × Vec3 → ℝ}
    (hF_C2 : ContDiffOn ℝ 2 F (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hF_even : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
      F (r, mkVec3 (-u) 0 y) = F (r, mkVec3 u 0 y)) :
    ContinuousOn (Function.uncurry (evenSphereExtY F))
      (Ioo (-r_reg) r_reg ×ˢ (Set.univ : Set ℝ)) := by
  have hdy_cont := continuousOn_evenSphereDerivY hOpen_O hS2_O hF_C2 hF_even
  have hF_cont : ContinuousOn F (Ioo (-r_reg) r_reg ×ˢ O_reg) := hF_C2.continuousOn
  have h_mid : ContinuousOn
      (fun p : ℝ × ℝ => F (p.1, mkVec3 (Real.sqrt (1 - p.2 ^ 2)) 0 p.2))
      (Ioo (-r_reg) r_reg ×ˢ Icc (-1 : ℝ) 1) :=
    hF_cont.comp
      (continuous_fst.prodMk (continuous_mkVec3_of_coords
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_snd.pow 2)))
        continuous_const continuous_snd)).continuousOn
      fun p hp => ⟨hp.1, hS2_O (mkVec3_sqrt_mem_meridianArc2 hp.2)⟩
  have h_lo : ContinuousOn
      (fun p : ℝ × ℝ => F (p.1, mkVec3 0 0 (-1)) + (p.2 + 1) * evenSphereDerivY F p.1 (-1))
      (Ioo (-r_reg) r_reg ×ˢ Iic (-1 : ℝ)) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => F (p.1, mkVec3 0 0 (-1)))
        (Ioo (-r_reg) r_reg ×ˢ Iic (-1 : ℝ)) :=
      hF_cont.comp (continuous_fst.prodMk continuous_const).continuousOn
        fun p hp => ⟨hp.1, hS2_O (mkVec3_pole_mem_meridianArc2 (-1) (Or.inr rfl))⟩
    have h2 : ContinuousOn (fun p : ℝ × ℝ => evenSphereDerivY F p.1 (-1))
        (Ioo (-r_reg) r_reg ×ˢ Iic (-1 : ℝ)) :=
      hdy_cont.comp (continuous_fst.prodMk continuous_const).continuousOn
        fun p hp => ⟨hp.1, ⟨le_rfl, by norm_num⟩⟩
    exact h1.add ((continuous_snd.add continuous_const).continuousOn.mul h2)
  have h_hi : ContinuousOn
      (fun p : ℝ × ℝ => F (p.1, mkVec3 0 0 1) + (p.2 - 1) * evenSphereDerivY F p.1 1)
      (Ioo (-r_reg) r_reg ×ˢ Ici (1 : ℝ)) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => F (p.1, mkVec3 0 0 1))
        (Ioo (-r_reg) r_reg ×ˢ Ici (1 : ℝ)) :=
      hF_cont.comp (continuous_fst.prodMk continuous_const).continuousOn
        fun p hp => ⟨hp.1, hS2_O (mkVec3_pole_mem_meridianArc2 1 (Or.inl rfl))⟩
    have h2 : ContinuousOn (fun p : ℝ × ℝ => evenSphereDerivY F p.1 1)
        (Ioo (-r_reg) r_reg ×ˢ Ici (1 : ℝ)) :=
      hdy_cont.comp (continuous_fst.prodMk continuous_const).continuousOn
        fun p hp => ⟨hp.1, ⟨by norm_num, le_rfl⟩⟩
    exact h1.add ((continuous_snd.sub continuous_const).continuousOn.mul h2)
  intro ⟨r₀, y₀⟩ hp₀
  by_cases hy_lt : y₀ < -1
  · have hev : Function.uncurry (evenSphereExtY F) =ᶠ[nhds (r₀, y₀)]
        fun p : ℝ × ℝ => F (p.1, mkVec3 0 0 (-1)) + (p.2 + 1) * evenSphereDerivY F p.1 (-1) := by
      filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds hy_lt] with p hp
      have hplt : p.2 < -1 := hp
      simp [Function.uncurry, evenSphereExtY, hplt]
    have h_open_lo : IsOpen (Ioo (-r_reg) r_reg ×ˢ Iio (-1 : ℝ)) := isOpen_Ioo.prod isOpen_Iio
    have hcAt : ContinuousAt
        (fun p : ℝ × ℝ => F (p.1, mkVec3 0 0 (-1)) + (p.2 + 1) * evenSphereDerivY F p.1 (-1))
        (r₀, y₀) :=
      (h_lo.mono (Set.prod_mono Subset.rfl Iio_subset_Iic_self)).continuousAt
        (h_open_lo.mem_nhds ⟨hp₀.1, hy_lt⟩)
    exact hcAt.continuousWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds hev)
      (by simp [Function.uncurry, evenSphereExtY, hy_lt])
  · by_cases hy_gt : 1 < y₀
    · have hev : Function.uncurry (evenSphereExtY F) =ᶠ[nhds (r₀, y₀)]
          fun p : ℝ × ℝ => F (p.1, mkVec3 0 0 1) + (p.2 - 1) * evenSphereDerivY F p.1 1 := by
        filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds hy_gt] with p hp
        have hpgt : 1 < p.2 := hp
        have hpnlt : ¬ p.2 < -1 := by linarith
        simp [Function.uncurry, evenSphereExtY, hpnlt, hpgt]
      have h_open_hi : IsOpen (Ioo (-r_reg) r_reg ×ˢ Ioi (1 : ℝ)) := isOpen_Ioo.prod isOpen_Ioi
      have hcAt : ContinuousAt
          (fun p : ℝ × ℝ => F (p.1, mkVec3 0 0 1) + (p.2 - 1) * evenSphereDerivY F p.1 1)
          (r₀, y₀) :=
        (h_hi.mono (Set.prod_mono Subset.rfl Ioi_subset_Ici_self)).continuousAt
          (h_open_hi.mem_nhds ⟨hp₀.1, hy_gt⟩)
      exact hcAt.continuousWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_eventually_nhds hev)
        (by simp [Function.uncurry, evenSphereExtY, hy_lt, hy_gt])
    · -- y₀ ∈ [-1, 1]; check interior (-1, 1) and boundary y₀ = -1, y₀ = 1
      have hy_cc : y₀ ∈ Icc (-1 : ℝ) 1 := ⟨not_lt.mp hy_lt, not_lt.mp hy_gt⟩
      rcases eq_or_lt_of_le hy_cc.1 with hy_eq_m1 | hy_gt_m1
      · -- y₀ = -1: glue Iic (-1) and Icc (-1) 1
        subst hy_eq_m1
        rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have hs0_m1 : mkVec3 (Real.sqrt (1 - (-1 : ℝ) ^ 2)) 0 (-1) = mkVec3 0 0 (-1) := by
          ext i; fin_cases i <;> simp [mkVec3]
        have hval : evenSphereExtY F r₀ (-1) = F (r₀, mkVec3 0 0 (-1)) := by
          unfold evenSphereExtY; norm_num
        have hc1 := Metric.tendsto_nhdsWithin_nhds.mp
          (h_lo (r₀, -1) ⟨hp₀.1, show (-1 : ℝ) ≤ -1 from le_rfl⟩) ε hε
        have hc2 := Metric.tendsto_nhdsWithin_nhds.mp
          (h_mid (r₀, -1) ⟨hp₀.1, ⟨le_rfl, by norm_num⟩⟩) ε hε
        rcases hc1 with ⟨δ₁, hδ₁_pos, hδ₁⟩
        rcases hc2 with ⟨δ₂, hδ₂_pos, hδ₂⟩
        refine ⟨min δ₁ (min δ₂ 1), lt_min hδ₁_pos (lt_min hδ₂_pos zero_lt_one), ?_⟩
        intro ⟨r, y⟩ hry hd
        change dist (evenSphereExtY F r y) (evenSphereExtY F r₀ (-1)) < ε
        rw [hval]
        by_cases hy_m1 : y < -1
        · have heq : evenSphereExtY F r y =
              F (r, mkVec3 0 0 (-1)) + (y + 1) * evenSphereDerivY F r (-1) := by
            simp [evenSphereExtY, hy_m1]
          rw [heq]
          simpa using hδ₁ ⟨hry.1, hy_m1.le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
        · have hy_le1 : y ≤ 1 := by
            have hd_pair : dist (r, y) (r₀, (-1 : ℝ)) < 1 :=
              lt_of_lt_of_le hd (le_trans (min_le_right _ _) (min_le_right _ _))
            rw [Prod.dist_eq] at hd_pair
            have hd_y : |y - (-1)| < 1 :=
              Real.dist_eq y (-1) ▸ lt_of_le_of_lt (le_max_right _ _) hd_pair
            linarith [(abs_lt.mp hd_y).2]
          have hn_gt1 : ¬ 1 < y := not_lt.mpr hy_le1
          have heq : evenSphereExtY F r y = F (r, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) := by
            simp [evenSphereExtY, hy_m1, hn_gt1]
          rw [heq, ← hs0_m1]
          exact hδ₂ ⟨hry.1, not_lt.mp hy_m1, hy_le1⟩
            (lt_of_lt_of_le hd (le_trans (min_le_right _ _) (min_le_left _ _)))
      · rcases eq_or_lt_of_le hy_cc.2 with hy_eq_p1 | hy_lt_p1
        · -- y₀ = 1: glue Icc (-1) 1 and Ici 1
          subst hy_eq_p1
          rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          have hs0_p1 : mkVec3 (Real.sqrt (1 - (1 : ℝ) ^ 2)) 0 1 = mkVec3 0 0 1 := by
            ext i; fin_cases i <;> simp [mkVec3]
          have hval : evenSphereExtY F r₀ 1 = F (r₀, mkVec3 0 0 1) := by
            unfold evenSphereExtY; norm_num
          have hc1 := Metric.tendsto_nhdsWithin_nhds.mp
            (h_hi (r₀, 1) ⟨hp₀.1, show (1 : ℝ) ≤ 1 from le_rfl⟩) ε hε
          have hc2 := Metric.tendsto_nhdsWithin_nhds.mp
            (h_mid (r₀, 1) ⟨hp₀.1, ⟨by norm_num, le_rfl⟩⟩) ε hε
          rcases hc1 with ⟨δ₁, hδ₁_pos, hδ₁⟩
          rcases hc2 with ⟨δ₂, hδ₂_pos, hδ₂⟩
          refine ⟨min δ₁ (min δ₂ 1), lt_min hδ₁_pos (lt_min hδ₂_pos zero_lt_one), ?_⟩
          intro ⟨r, y⟩ hry hd
          change dist (evenSphereExtY F r y) (evenSphereExtY F r₀ 1) < ε
          rw [hval]
          by_cases hy_p1 : 1 < y
          · have hn_m1 : ¬ y < -1 := by linarith
            have heq : evenSphereExtY F r y =
                F (r, mkVec3 0 0 1) + (y - 1) * evenSphereDerivY F r 1 := by
              simp [evenSphereExtY, hn_m1, hy_p1]
            rw [heq]
            simpa using hδ₁ ⟨hry.1, hy_p1.le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
          · have hy_gem1 : -1 ≤ y := by
              have hd_pair : dist (r, y) (r₀, (1 : ℝ)) < 1 :=
                lt_of_lt_of_le hd (le_trans (min_le_right _ _) (min_le_right _ _))
              rw [Prod.dist_eq] at hd_pair
              have hd_y : |y - 1| < 1 :=
                Real.dist_eq y 1 ▸ lt_of_le_of_lt (le_max_right _ _) hd_pair
              linarith [(abs_lt.mp hd_y).1]
            have hn_m1 : ¬ y < -1 := not_lt.mpr hy_gem1
            have heq : evenSphereExtY F r y = F (r, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) := by
              simp [evenSphereExtY, hn_m1, hy_p1]
            rw [heq, ← hs0_p1]
            exact hδ₂ ⟨hry.1, hy_gem1, not_lt.mp hy_p1⟩
              (lt_of_lt_of_le hd (le_trans (min_le_right _ _) (min_le_left _ _)))
        · -- Interior y₀ ∈ (-1, 1)
          have h_open_mid : IsOpen (Ioo (-r_reg) r_reg ×ˢ Ioo (-1 : ℝ) 1) :=
            isOpen_Ioo.prod isOpen_Ioo
          have hev : Function.uncurry (evenSphereExtY F) =ᶠ[nhds (r₀, y₀)]
              fun p : ℝ × ℝ => F (p.1, mkVec3 (Real.sqrt (1 - p.2 ^ 2)) 0 p.2) := by
            filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds ⟨hy_gt_m1, hy_lt_p1⟩]
              with p hp
            have hn1 : ¬ p.2 < -1 := not_lt.mpr hp.1.le
            have hn2 : ¬ 1 < p.2 := not_lt.mpr hp.2.le
            simp [Function.uncurry, evenSphereExtY, hn1, hn2]
          have hcAt : ContinuousAt
              (fun p : ℝ × ℝ => F (p.1, mkVec3 (Real.sqrt (1 - p.2 ^ 2)) 0 p.2)) (r₀, y₀) :=
            (h_mid.mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)).continuousAt
              (h_open_mid.mem_nhds ⟨hp₀.1, hy_gt_m1, hy_lt_p1⟩)
          exact hcAt.continuousWithinAt.congr_of_eventuallyEq
            (eventually_nhdsWithin_of_eventually_nhds hev)
            (by simp [Function.uncurry, evenSphereExtY, hy_lt, hy_gt])

/-- Radial `r`-derivative `HasDerivAt (fun s => evenSphereExtY F s y) (evenSphereExtDr F r y) r`
for any `C^∞` even-in-`q₀` profile `F` on `Ioo (-r_reg) r_reg ×ˢ O_reg` (`0 sorry`). -/
lemma hasDerivAt_evenSphereExtY_r
    {r_reg : ℝ} {O_reg : Set Vec3} (hOpen_O : IsOpen O_reg) (hS2_O : meridianArc2 ⊆ O_reg)
    {F : ℝ × Vec3 → ℝ}
    (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-r_reg) r_reg ×ˢ O_reg))
    {r : ℝ} (hr : r ∈ Ioo (-r_reg) r_reg) (y : ℝ) :
    HasDerivAt (fun s => evenSphereExtY F s y) (evenSphereExtDr F r y) r := by
  have hOpenS : IsOpen (Ioo (-r_reg) r_reg ×ˢ O_reg) := isOpen_Ioo.prod hOpen_O
  let er : ℝ × Vec3 := (1, 0)
  let e0 : ℝ × Vec3 := (0, basisVec3 0)
  let e2 : ℝ × Vec3 := (0, basisVec3 2)
  let ev1 : (ℝ × Vec3) → ((ℝ × Vec3) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun v => ContinuousLinearMap.apply ℝ ℝ v
  let dF_r : ℝ × Vec3 → ℝ := fun p => fderiv ℝ F p er
  have hdF_sm : ContDiffOn ℝ (⊤ : ℕ∞) dF_r (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    (ev1 er).contDiff.comp_contDiffOn (hF_sm.fderiv_of_isOpen hOpenS (by simp))
  -- Helper: directional fderiv of (ev1 v ∘ G) equals G' u v
  have hfderiv_ev1 : ∀ {G : (ℝ × Vec3) → ((ℝ × Vec3) →L[ℝ] ℝ)} {q : ℝ × Vec3},
      DifferentiableAt ℝ G q → ∀ v u : ℝ × Vec3,
        fderiv ℝ (fun p => G p v) q u = fderiv ℝ G q u v := by
    intro G q hGd v u
    have hcomp : (fun p => G p v) = (ev1 v) ∘ G := rfl
    rw [hcomp, fderiv_comp q (ev1 v).differentiableAt hGd, (ev1 v).fderiv,
        ContinuousLinearMap.comp_apply]
    rfl
  have hpole_deriv : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      HasDerivAt (fun s => evenSphereDerivY F s σ) (evenSphereDerivY dF_r r σ) r := by
    intro σ hσ
    have hs0 : Real.sqrt (1 - σ ^ 2) = 0 := by rcases hσ with rfl | rfl <;> simp
    have hq_O : mkVec3 0 0 σ ∈ O_reg := hS2_O (mkVec3_pole_mem_meridianArc2 σ hσ)
    have hγ : ∀ s : ℝ, HasDerivAt (fun w : ℝ => (w, mkVec3 0 0 σ)) er s := fun s =>
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s (mkVec3 0 0 σ))
    have hdf_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
      hF_sm.fderiv_of_isOpen hOpenS (by simp)
    have hp_mem : (r, mkVec3 0 0 σ) ∈ Ioo (-r_reg) r_reg ×ˢ O_reg := ⟨hr, hq_O⟩
    have hdf_diff : DifferentiableAt ℝ (fderiv ℝ F) (r, mkVec3 0 0 σ) :=
      (hdf_sm.contDiffAt (hOpenS.mem_nhds hp_mem)).differentiableAt (by simp)
    -- 1. Derivative of s ↦ fderiv ℝ F (s, q) e2
    have hd_e2 : HasDerivAt (fun s => fderiv ℝ F (s, mkVec3 0 0 σ) e2)
        (fderiv ℝ dF_r (r, mkVec3 0 0 σ) e2) r := by
      have hc := ((ev1 e2).hasFDerivAt.comp (r, mkVec3 0 0 σ) hdf_diff.hasFDerivAt).comp_hasDerivAt
        r (hγ r)
      have hsymm : fderiv ℝ (fderiv ℝ F) (r, mkVec3 0 0 σ) er e2 =
          fderiv ℝ (fderiv ℝ F) (r, mkVec3 0 0 σ) e2 er :=
        (hF_sm.contDiffAt (hOpenS.mem_nhds hp_mem)).isSymmSndFDerivAt (by simp) er e2
      have hdF_e2 : fderiv ℝ dF_r (r, mkVec3 0 0 σ) e2 =
          fderiv ℝ (fderiv ℝ F) (r, mkVec3 0 0 σ) e2 er :=
        hfderiv_ev1 hdf_diff er e2
      change HasDerivAt (fun s => fderiv ℝ F (s, mkVec3 0 0 σ) e2)
        (fderiv ℝ (fderiv ℝ F) (r, mkVec3 0 0 σ) er e2) r at hc
      rwa [hsymm, ← hdF_e2] at hc
    -- 2. Derivative of s ↦ fderiv ℝ (fderiv ℝ F) (s, q) e0 e0
    let dF_0 : ℝ × Vec3 → ℝ := fun p => fderiv ℝ F p e0
    have hdF0_sm : ContDiffOn ℝ (⊤ : ℕ∞) dF_0 (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
      (ev1 e0).contDiff.comp_contDiffOn hdf_sm
    have hd_dFr_e0_ev : (fun q => fderiv ℝ dF_r q e0) =ᶠ[nhds (r, mkVec3 0 0 σ)]
        (fun q => fderiv ℝ dF_0 q er) := by
      filter_upwards [hOpenS.mem_nhds hp_mem] with q hq
      have hqd : DifferentiableAt ℝ (fderiv ℝ F) q :=
        (hdf_sm.contDiffAt (hOpenS.mem_nhds hq)).differentiableAt (by simp)
      rw [hfderiv_ev1 hqd er e0, hfderiv_ev1 hqd e0 er]
      exact (hF_sm.contDiffAt (hOpenS.mem_nhds hq)).isSymmSndFDerivAt (by simp) e0 er
    have hd_e00 : HasDerivAt (fun s => fderiv ℝ (fderiv ℝ F) (s, mkVec3 0 0 σ) e0 e0)
        (fderiv ℝ (fderiv ℝ dF_r) (r, mkVec3 0 0 σ) e0 e0) r := by
      have hdf0_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ dF_0) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
        hdF0_sm.fderiv_of_isOpen hOpenS (by simp)
      have hdfr_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ dF_r) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
        hdF_sm.fderiv_of_isOpen hOpenS (by simp)
      have hdF0_d : DifferentiableAt ℝ (fderiv ℝ dF_0) (r, mkVec3 0 0 σ) :=
        (hdf0_sm.contDiffAt (hOpenS.mem_nhds hp_mem)).differentiableAt (by simp)
      have hdFr_d : DifferentiableAt ℝ (fderiv ℝ dF_r) (r, mkVec3 0 0 σ) :=
        (hdfr_sm.contDiffAt (hOpenS.mem_nhds hp_mem)).differentiableAt (by simp)
      have hc0 := ((ev1 e0).hasFDerivAt.comp (r, mkVec3 0 0 σ) hdF0_d.hasFDerivAt).comp_hasDerivAt
        r (hγ r)
      change HasDerivAt (fun s => fderiv ℝ dF_0 (s, mkVec3 0 0 σ) e0)
        (fderiv ℝ (fderiv ℝ dF_0) (r, mkVec3 0 0 σ) er e0) r at hc0
      have hd_dF0_ev : (fun q => fderiv ℝ dF_0 q e0) =ᶠ[nhds (r, mkVec3 0 0 σ)]
          (fun q => fderiv ℝ (fderiv ℝ F) q e0 e0) := by
        filter_upwards [hOpenS.mem_nhds hp_mem] with q hq
        have hqd : DifferentiableAt ℝ (fderiv ℝ F) q :=
          (hdf_sm.contDiffAt (hOpenS.mem_nhds hq)).differentiableAt (by simp)
        exact hfderiv_ev1 hqd e0 e0
      have hev_s : (fun s => fderiv ℝ (fderiv ℝ F) (s, mkVec3 0 0 σ) e0 e0) =ᶠ[nhds r]
          (fun s => fderiv ℝ dF_0 (s, mkVec3 0 0 σ) e0) :=
        ((hγ r).continuousAt.tendsto.eventually hd_dF0_ev).mono fun _ hs => hs.symm
      have hc := hc0.congr_of_eventuallyEq hev_s
      have hsymm0 : fderiv ℝ (fderiv ℝ dF_0) (r, mkVec3 0 0 σ) er e0 =
          fderiv ℝ (fderiv ℝ dF_0) (r, mkVec3 0 0 σ) e0 er :=
        (hdF0_sm.contDiffAt (hOpenS.mem_nhds hp_mem)).isSymmSndFDerivAt (by simp) er e0
      have hd2_dFr : fderiv ℝ (fderiv ℝ dF_r) (r, mkVec3 0 0 σ) e0 e0 =
          fderiv ℝ (fderiv ℝ dF_0) (r, mkVec3 0 0 σ) e0 er := by
        rw [← hfderiv_ev1 hdFr_d e0 e0, ← hfderiv_ev1 hdF0_d er e0, hd_dFr_e0_ev.fderiv_eq]
      rwa [hsymm0, ← hd2_dFr] at hc
    have hfn_F : (fun s => evenSphereDerivY F s σ) =
        fun s => -σ * fderiv ℝ (fderiv ℝ F) (s, mkVec3 0 0 σ) e0 e0 +
          fderiv ℝ F (s, mkVec3 0 0 σ) e2 := by
      ext s; simp [evenSphereDerivY, hs0, e0, e2]
    have hval_dFr : evenSphereDerivY dF_r r σ =
        -σ * fderiv ℝ (fderiv ℝ dF_r) (r, mkVec3 0 0 σ) e0 e0 +
          fderiv ℝ dF_r (r, mkVec3 0 0 σ) e2 := by
      simp [evenSphereDerivY, hs0, e0, e2]
    rw [hfn_F, hval_dFr]
    exact (hd_e00.const_mul (-σ)).fun_add hd_e2
  -- Assemble the 3 branches y < -1, y > 1, y ∈ [-1, 1]
  change HasDerivAt (fun s => evenSphereExtY F s y) (evenSphereExtY dF_r r y) r
  by_cases hy_lt : y < -1
  · have hfn : (fun s => evenSphereExtY F s y) =
        fun s => F (s, mkVec3 0 0 (-1)) + (y + 1) * evenSphereDerivY F s (-1) := by
      ext s; simp [evenSphereExtY, hy_lt]
    have hval : evenSphereExtY dF_r r y =
        dF_r (r, mkVec3 0 0 (-1)) + (y + 1) * evenSphereDerivY dF_r r (-1) := by
      simp [evenSphereExtY, hy_lt]
    rw [hfn, hval]
    have hp_m1 : (r, mkVec3 0 0 (-1)) ∈ Ioo (-r_reg) r_reg ×ˢ O_reg :=
      ⟨hr, hS2_O (mkVec3_pole_mem_meridianArc2 (-1) (Or.inr rfl))⟩
    have hF_d : DifferentiableAt ℝ F (r, mkVec3 0 0 (-1)) :=
      (hF_sm.contDiffAt (hOpenS.mem_nhds hp_m1)).differentiableAt (by simp)
    have h1 : HasDerivAt (fun s => F (s, mkVec3 0 0 (-1))) (dF_r (r, mkVec3 0 0 (-1))) r :=
      hF_d.hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id' r).prodMk (hasDerivAt_const r (mkVec3 0 0 (-1))))
    exact h1.fun_add ((hpole_deriv (-1) (Or.inr rfl)).const_mul (y + 1))
  · by_cases hy_gt : 1 < y
    · have hfn : (fun s => evenSphereExtY F s y) =
          fun s => F (s, mkVec3 0 0 1) + (y - 1) * evenSphereDerivY F s 1 := by
        ext s; simp [evenSphereExtY, hy_lt, hy_gt]
      have hval : evenSphereExtY dF_r r y =
          dF_r (r, mkVec3 0 0 1) + (y - 1) * evenSphereDerivY dF_r r 1 := by
        simp [evenSphereExtY, hy_lt, hy_gt]
      rw [hfn, hval]
      have hp_p1 : (r, mkVec3 0 0 1) ∈ Ioo (-r_reg) r_reg ×ˢ O_reg :=
        ⟨hr, hS2_O (mkVec3_pole_mem_meridianArc2 1 (Or.inl rfl))⟩
      have hF_d : DifferentiableAt ℝ F (r, mkVec3 0 0 1) :=
        (hF_sm.contDiffAt (hOpenS.mem_nhds hp_p1)).differentiableAt (by simp)
      have h1 : HasDerivAt (fun s => F (s, mkVec3 0 0 1)) (dF_r (r, mkVec3 0 0 1)) r :=
        hF_d.hasFDerivAt.comp_hasDerivAt r
          ((hasDerivAt_id' r).prodMk (hasDerivAt_const r (mkVec3 0 0 1)))
      exact h1.fun_add ((hpole_deriv 1 (Or.inl rfl)).const_mul (y - 1))
    · have hy_cc : y ∈ Icc (-1 : ℝ) 1 := ⟨not_lt.mp hy_lt, not_lt.mp hy_gt⟩
      have hfn : (fun s => evenSphereExtY F s y) =
          fun s => F (s, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) := by
        ext s; simp [evenSphereExtY, hy_lt, hy_gt]
      have hval : evenSphereExtY dF_r r y =
          dF_r (r, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) := by
        simp [evenSphereExtY, hy_lt, hy_gt]
      rw [hfn, hval]
      have hp_y : (r, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) ∈ Ioo (-r_reg) r_reg ×ˢ O_reg :=
        ⟨hr, hS2_O (mkVec3_sqrt_mem_meridianArc2 hy_cc)⟩
      have hF_d : DifferentiableAt ℝ F (r, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) :=
        (hF_sm.contDiffAt (hOpenS.mem_nhds hp_y)).differentiableAt (by simp)
      exact hF_d.hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id' r).prodMk (hasDerivAt_const r (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y)))

/-- Evenness in `q₀` is preserved under radial differentiation `dF_r(p) = fderiv ℝ F p (1, 0)`. -/
lemma even_q0_fderiv_r
    {r_reg : ℝ} {O_reg : Set Vec3} (hOpen_O : IsOpen O_reg)
    {F : ℝ × Vec3 → ℝ}
    (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hF_even : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
      F (r, mkVec3 (-u) 0 y) = F (r, mkVec3 u 0 y)) :
    ∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
      fderiv ℝ F (r, mkVec3 (-u) 0 y) (1, 0) = fderiv ℝ F (r, mkVec3 u 0 y) (1, 0) := by
  have hOpenS : IsOpen (Ioo (-r_reg) r_reg ×ˢ O_reg) := isOpen_Ioo.prod hOpen_O
  intro r hr u y hu hnu
  have hp1 : (r, mkVec3 (-u) 0 y) ∈ Ioo (-r_reg) r_reg ×ˢ O_reg := ⟨hr, hnu⟩
  have hp2 : (r, mkVec3 u 0 y) ∈ Ioo (-r_reg) r_reg ×ˢ O_reg := ⟨hr, hu⟩
  have hd1 : HasDerivAt (fun s => F (s, mkVec3 (-u) 0 y))
      (fderiv ℝ F (r, mkVec3 (-u) 0 y) (1, 0)) r :=
    ((hF_sm.contDiffAt (hOpenS.mem_nhds hp1)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r (mkVec3 (-u) 0 y)))
  have hd2 : HasDerivAt (fun s => F (s, mkVec3 u 0 y))
      (fderiv ℝ F (r, mkVec3 u 0 y) (1, 0)) r :=
    ((hF_sm.contDiffAt (hOpenS.mem_nhds hp2)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r (mkVec3 u 0 y)))
  have hev : (fun s => F (s, mkVec3 (-u) 0 y)) =ᶠ[nhds r] (fun s => F (s, mkVec3 u 0 y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact hF_even s hs u y hu hnu
  exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2

/-- **Global `C¹(ℝ × ℝ)` `(t, y)` Coefficient Lifting Theorem (`0 sorry`)**:
For any `C^∞` profile `F : ℝ × Vec3 → ℝ` on `Ioo (-r_reg) r_reg ×ˢ O_reg` even in `q₀`
(`F (r, mkVec3 (-u) 0 y) = F (r, mkVec3 u 0 y)`), lifting along
`r_cl(t) = σ_side * Real.exp (clampUpperC2 b₀ t)` (`σ_side ^ 2 = 1`, `Real.exp (b₀ + 1) ≤ r_reg / 2`)
produces globally `C¹` functions `f, f_t, f_y : ℝ → ℝ → ℝ` with uniform `e^t` radial-derivative
bounds (and `e^t` value/`y`-derivative bounds whenever `F(0, q) = 0` on `unitSphere2`). -/
theorem even_sphere_profile_to_C1_on_R2
    {r_reg b₀ σ_side : ℝ} (hr_reg : 0 < r_reg)
    (hσ : σ_side ^ 2 = 1) (hb_ext : Real.exp (b₀ + 1) ≤ r_reg / 2)
    {O_reg : Set Vec3} (hOpen_O : IsOpen O_reg) (hS2_O : meridianArc2 ⊆ O_reg)
    {F : ℝ × Vec3 → ℝ}
    (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hF_even : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
      F (r, mkVec3 (-u) 0 y) = F (r, mkVec3 u 0 y)) :
    let r_cl : ℝ → ℝ := fun t => σ_side * Real.exp (clampUpperC2 b₀ t)
    let r_cl' : ℝ → ℝ :=
      fun t => σ_side * Real.exp (clampUpperC2 b₀ t) * clampUpperC2Deriv b₀ t
    let f : ℝ → ℝ → ℝ := fun t y => evenSphereExtY F (r_cl t) y
    let f_t : ℝ → ℝ → ℝ := fun t y => r_cl' t * evenSphereExtDr F (r_cl t) y
    let f_y : ℝ → ℝ → ℝ := fun t y => evenSphereDerivYClamped F (r_cl t) y
    (∀ t ≤ b₀, ∀ y ∈ Icc (-1 : ℝ) 1,
      f t y = F (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y)) ∧
    Continuous (Function.uncurry f) ∧
    Continuous (Function.uncurry f_t) ∧
    Continuous (Function.uncurry f_y) ∧
    (∀ t y : ℝ, HasDerivAt (fun z => f z y) (f_t t y) t) ∧
    (∀ t y : ℝ, HasDerivAt (fun z => f t z) (f_y t y) y) ∧
    (∃ M : ℝ, 1 ≤ M ∧
      (∀ t ≤ b₀, ∀ y ∈ Icc (-1 : ℝ) 1,
        |f t y - F (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y)| ≤ M * Real.exp t ∧
        |f t y| ≤ M ∧
        |f_t t y| ≤ M * Real.exp t ∧
        |f_y t y| ≤ M) ∧
      ((∀ y ∈ Icc (-1 : ℝ) 1, F (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) = 0) →
        ∀ t ≤ b₀, ∀ y ∈ Icc (-1 : ℝ) 1,
          |f t y| ≤ M * Real.exp t ∧ |f_y t y| ≤ M * Real.exp t)) := by
  intro r_cl r_cl' f f_t f_y
  have hσ_abs : |σ_side| = 1 := by
    have h1 : |σ_side| ^ 2 = 1 ^ 2 := by rw [sq_abs, hσ]; norm_num
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp h1
  have hr_cl_abs : ∀ t : ℝ, |r_cl t| ≤ r_reg / 2 := by
    intro t
    dsimp [r_cl]
    rw [abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos _)]
    exact le_trans (Real.exp_le_exp.mpr (by linarith [(clampUpperC2_properties b₀).1 t])) hb_ext
  have hr_cl_mem : ∀ t : ℝ, r_cl t ∈ Ioo (-r_reg) r_reg := by
    intro t
    have ha := abs_le.mp (hr_cl_abs t)
    exact ⟨by linarith [ha.1, hr_reg], by linarith [ha.2, hr_reg]⟩
  have hr_cl_cont : Continuous r_cl :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_clampUpperC2 b₀))
  have hr_cl'_cont : Continuous r_cl' :=
    (hr_cl_cont).mul (continuous_clampUpperC2Deriv b₀)
  have hr_cl_deriv : ∀ t : ℝ, HasDerivAt r_cl (r_cl' t) t := by
    intro t
    have hc := ((hasDerivAt_clampUpperC2 b₀ t).exp).const_mul σ_side
    convert hc using 1
    dsimp [r_cl']; ring
  have hF_C2 : ContDiffOn ℝ 2 F (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    hF_sm.of_le (by simp)
  let dF_r : ℝ × Vec3 → ℝ := fun p => fderiv ℝ F p (1, 0)
  have hOpenS : IsOpen (Ioo (-r_reg) r_reg ×ˢ O_reg) := isOpen_Ioo.prod hOpen_O
  let ev1 : (ℝ × Vec3) → ((ℝ × Vec3) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun v => ContinuousLinearMap.apply ℝ ℝ v
  have hdFr_sm : ContDiffOn ℝ (⊤ : ℕ∞) dF_r (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    (ev1 (1, 0)).contDiff.comp_contDiffOn (hF_sm.fderiv_of_isOpen hOpenS (by simp))
  have hdFr_C2 : ContDiffOn ℝ 2 dF_r (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    hdFr_sm.of_le (by simp)
  have hdFr_even := even_q0_fderiv_r hOpen_O hF_sm hF_even
  have hf_val : ∀ t ≤ b₀, ∀ y ∈ Icc (-1 : ℝ) 1,
      f t y = F (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) := by
    intro t ht y hy
    dsimp [f, r_cl, evenSphereExtY]
    have hn1 : ¬ y < -1 := not_lt.mpr hy.1
    have hn2 : ¬ 1 < y := not_lt.mpr hy.2
    simp only [hn1, hn2, ↓reduceIte, ((clampUpperC2_properties b₀).2 t ht).1]
  have hf_cont : Continuous (Function.uncurry f) := by
    have hc := continuousOn_evenSphereExtY hOpen_O hS2_O hF_C2 hF_even
    exact hc.comp_continuous (hr_cl_cont.comp continuous_fst |>.prodMk continuous_snd)
      fun p => ⟨hr_cl_mem p.1, trivial⟩
  have hft_cont : Continuous (Function.uncurry f_t) := by
    have hc := continuousOn_evenSphereExtY hOpen_O hS2_O hdFr_C2 hdFr_even
    have hc_dr : Continuous (fun p : ℝ × ℝ => evenSphereExtDr F (r_cl p.1) p.2) :=
      hc.comp_continuous (hr_cl_cont.comp continuous_fst |>.prodMk continuous_snd)
        fun p => ⟨hr_cl_mem p.1, trivial⟩
    exact (hr_cl'_cont.comp continuous_fst).mul hc_dr
  have hfy_cont : Continuous (Function.uncurry f_y) := by
    have hc := continuousOn_evenSphereDerivY hOpen_O hS2_O hF_C2 hF_even
    exact hc.comp_continuous
      ((hr_cl_cont.comp continuous_fst).prodMk (continuous_clampLat1.comp continuous_snd))
      fun p => ⟨hr_cl_mem p.1, clampLat1_mem_Icc p.2⟩
  have hf_dt : ∀ t y : ℝ, HasDerivAt (fun z => f z y) (f_t t y) t := by
    intro t y
    have hdr := hasDerivAt_evenSphereExtY_r hOpen_O hS2_O hF_sm (hr_cl_mem t) y
    have hc : HasDerivAt (fun z => f z y) (evenSphereExtDr F (r_cl t) y * r_cl' t) t :=
      hdr.comp t (hr_cl_deriv t)
    rwa [mul_comm] at hc
  have hf_dy : ∀ t y : ℝ, HasDerivAt (fun z => f t z) (f_y t y) y :=
    fun t y => hasDerivAt_evenSphereExtY_y hOpen_O hS2_O hF_C2 hF_even (hr_cl_mem t) y
  -- Compactness bounds on K = [-r_reg/2, r_reg/2] × [-1, 1]
  let K : Set (ℝ × ℝ) := Icc (-(r_reg / 2)) (r_reg / 2) ×ˢ Icc (-1 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
  have hK_sub_all : K ⊆ Ioo (-r_reg) r_reg ×ˢ (Set.univ : Set ℝ) :=
    Set.prod_mono (fun r hr => ⟨by linarith [hr.1, hr_reg], by linarith [hr.2, hr_reg]⟩)
      fun _ _ => trivial
  have hK_sub_cc : K ⊆ Ioo (-r_reg) r_reg ×ˢ Icc (-1 : ℝ) 1 :=
    Set.prod_mono (fun r hr => ⟨by linarith [hr.1, hr_reg], by linarith [hr.2, hr_reg]⟩) Subset.rfl
  let majFn : ℝ × ℝ → ℝ := fun p =>
    1 + |evenSphereExtY F p.1 p.2| +
        |evenSphereExtDr F p.1 p.2| +
        |evenSphereDerivY F p.1 p.2| +
        |evenSphereDerivY dF_r p.1 p.2|
  have hmaj_cont : ContinuousOn majFn K := by
    have c1 := (continuousOn_evenSphereExtY hOpen_O hS2_O hF_C2 hF_even).mono hK_sub_all
    have c2 := (continuousOn_evenSphereExtY hOpen_O hS2_O hdFr_C2 hdFr_even).mono hK_sub_all
    have c3 := (continuousOn_evenSphereDerivY hOpen_O hS2_O hF_C2 hF_even).mono hK_sub_cc
    have c4 := (continuousOn_evenSphereDerivY hOpen_O hS2_O hdFr_C2 hdFr_even).mono hK_sub_cc
    exact (((continuousOn_const.add (continuous_abs.comp_continuousOn c1)).add
      (continuous_abs.comp_continuousOn c2)).add
      (continuous_abs.comp_continuousOn c3)).add
      (continuous_abs.comp_continuousOn c4)
  have hM_ex : ∃ M : ℝ, 1 ≤ M ∧ ∀ p ∈ K, majFn p ≤ M := by
    rcases hK_comp.exists_isMaxOn hK_ne hmaj_cont with ⟨p_max, _, hmax⟩
    have hge1 : 1 ≤ majFn p_max := by
      have a1 := abs_nonneg (evenSphereExtY F p_max.1 p_max.2)
      have a2 := abs_nonneg (evenSphereExtDr F p_max.1 p_max.2)
      have a3 := abs_nonneg (evenSphereDerivY F p_max.1 p_max.2)
      have a4 := abs_nonneg (evenSphereDerivY dF_r p_max.1 p_max.2)
      dsimp only [majFn]
      linarith
    exact ⟨majFn p_max, hge1, fun p hp => hmax hp⟩
  rcases hM_ex with ⟨M, hM_ge1, hM_bd⟩
  have hpt_bds : ∀ r ∈ Icc (-(r_reg / 2)) (r_reg / 2), ∀ y ∈ Icc (-1 : ℝ) 1,
      |evenSphereExtY F r y| ≤ M ∧
      |evenSphereExtDr F r y| ≤ M ∧
      |evenSphereDerivY F r y| ≤ M ∧
      |evenSphereDerivY dF_r r y| ≤ M := by
    intro r hr y hy
    have hm := hM_bd (r, y) ⟨hr, hy⟩
    dsimp [majFn] at hm
    have a1 := abs_nonneg (evenSphereExtY F r y)
    have a2 := abs_nonneg (evenSphereExtDr F r y)
    have a3 := abs_nonneg (evenSphereDerivY F r y)
    have a4 := abs_nonneg (evenSphereDerivY dF_r r y)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨hf_val, hf_cont, hft_cont, hfy_cont, hf_dt, hf_dy, M, hM_ge1, ?_, ?_⟩
  · intro t ht y hy
    have hr_t : r_cl t = σ_side * Real.exp t := by
      dsimp [r_cl]; rw [((clampUpperC2_properties b₀).2 t ht).1]
    have hr_icc : r_cl t ∈ Icc (-(r_reg / 2)) (r_reg / 2) := abs_le.mp (hr_cl_abs t)
    have hr_abs_eq : |r_cl t| = Real.exp t := by
      rw [hr_t, abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos t)]
    have hb := hpt_bds (r_cl t) hr_icc y hy
    -- 1. |f t y - F(0, q)| ≤ M * exp t via mvt_abs_le_mul_abs on s ↦ evenSphereExtY F s y - evenSphereExtY F 0 y
    have hdiff0 : |f t y - F (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y)| ≤ M * Real.exp t := by
      have hg0_eq : evenSphereExtY F 0 y = F (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) := by
        have hn1 : ¬ y < -1 := not_lt.mpr hy.1
        have hn2 : ¬ 1 < y := not_lt.mpr hy.2
        simp [evenSphereExtY, hn1, hn2]
      have hmvt := (mvt_abs_le_mul_abs
        (f := fun s => evenSphereExtY F s y - evenSphereExtY F 0 y)
        (f' := fun s => evenSphereExtDr F s y)
        (r_max := r_reg / 2) (M := M)
        (by linarith) (by linarith)
        (fun s hs => by
          have hs_ioo : s ∈ Ioo (-r_reg) r_reg :=
            ⟨by linarith [hs.1, hr_reg], by linarith [hs.2, hr_reg]⟩
          have hd := hasDerivAt_evenSphereExtY_r hOpen_O hS2_O hF_sm hs_ioo y
          simpa using hd.sub_const (evenSphereExtY F 0 y))
        (sub_self _)
        (fun s hs => (hpt_bds s hs y hy).2.1)).1 (r_cl t) hr_icc
      rwa [hg0_eq, hr_abs_eq] at hmvt
    -- 2. |f_t t y| ≤ M * exp t
    have hft_le : |f_t t y| ≤ M * Real.exp t := by
      dsimp [f_t, r_cl']
      have hcd1 : clampUpperC2Deriv b₀ t = 1 := ((clampUpperC2_properties b₀).2 t ht).2.1
      have hrc : σ_side * Real.exp (clampUpperC2 b₀ t) * clampUpperC2Deriv b₀ t =
          σ_side * Real.exp t := by
        rw [((clampUpperC2_properties b₀).2 t ht).1, hcd1, mul_one]
      rw [hrc, abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos t), mul_comm (Real.exp t)]
      exact mul_le_mul_of_nonneg_right hb.2.1 (Real.exp_pos t).le
    -- 3. |f_y t y| ≤ M
    have hfy_le : |f_y t y| ≤ M := by
      dsimp [f_y, evenSphereDerivYClamped]
      rw [clampLat1_eq_of_mem hy]
      exact hb.2.2.1
    exact ⟨hdiff0, hb.1, hft_le, hfy_le⟩
  · -- Zero-on-horizon case: F(0, mkVec3 √(1-y²) 0 y) = 0 implies |f t y| ≤ M e^t and |f_y t y| ≤ M e^t
    intro hF0 t ht y hy
    have hr_t : r_cl t = σ_side * Real.exp t := by
      dsimp [r_cl]; rw [((clampUpperC2_properties b₀).2 t ht).1]
    have hr_icc : r_cl t ∈ Icc (-(r_reg / 2)) (r_reg / 2) := abs_le.mp (hr_cl_abs t)
    have hr_abs_eq : |r_cl t| = Real.exp t := by
      rw [hr_t, abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos t)]
    -- Value bound |f t y| ≤ M * exp t
    have hf_le : |f t y| ≤ M * Real.exp t := by
      have hg0_eq : evenSphereExtY F 0 y = 0 := by
        have hn1 : ¬ y < -1 := not_lt.mpr hy.1
        have hn2 : ¬ 1 < y := not_lt.mpr hy.2
        simp [evenSphereExtY, hn1, hn2, hF0 y hy]
      have hmvt := (mvt_abs_le_mul_abs
        (f := fun s => evenSphereExtY F s y)
        (f' := fun s => evenSphereExtDr F s y)
        (r_max := r_reg / 2) (M := M)
        (by linarith) (by linarith)
        (fun s hs => by
          have hs_ioo : s ∈ Ioo (-r_reg) r_reg :=
            ⟨by linarith [hs.1, hr_reg], by linarith [hs.2, hr_reg]⟩
          exact hasDerivAt_evenSphereExtY_r hOpen_O hS2_O hF_sm hs_ioo y)
        hg0_eq
        (fun s hs => (hpt_bds s hs y hy).2.1)).1 (r_cl t) hr_icc
      rwa [hr_abs_eq] at hmvt
    -- Derivative bound |f_y t y| ≤ M * exp t: note evenSphereDerivY F 0 y = 0 on [-1, 1]
    have hdy0 : evenSphereDerivY F 0 y = 0 := by
      have hdy0_ioo : ∀ z ∈ Ioo (-1 : ℝ) 1, evenSphereDerivY F 0 z = 0 := by
        intro z hz
        have hd1 := hasDerivAt_evenSphereExtY_y hOpen_O hS2_O hF_C2 hF_even
          ⟨by linarith, hr_reg⟩ z
        have hev0 : evenSphereExtY F 0 =ᶠ[nhds z] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
          have hn1 : ¬ w < -1 := not_lt.mpr hw.1.le
          have hn2 : ¬ 1 < w := not_lt.mpr hw.2.le
          simp [evenSphereExtY, hn1, hn2, hF0 w ⟨hw.1.le, hw.2.le⟩]
        have hd2 : HasDerivAt (evenSphereExtY F 0) 0 z :=
          (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev0
        have heq := hd1.unique hd2
        dsimp [evenSphereDerivYClamped] at heq
        rwa [clampLat1_eq_of_mem ⟨hz.1.le, hz.2.le⟩] at heq
      let dy0_cl : ℝ → ℝ := fun z => evenSphereDerivY F 0 (clampLat1 z)
      have hdy0_cont : Continuous dy0_cl :=
        (continuousOn_evenSphereDerivY hOpen_O hS2_O hF_C2 hF_even).comp_continuous
          (continuous_const.prodMk continuous_clampLat1)
          fun z => ⟨⟨by linarith, hr_reg⟩, clampLat1_mem_Icc z⟩
      have hle1 := le_on_Icc_of_le_on_Ioo_continuous hdy0_cont continuous_const
        (fun z hz => by
          dsimp [dy0_cl]; rw [clampLat1_eq_of_mem ⟨hz.1.le, hz.2.le⟩, hdy0_ioo z hz]) y hy
      have hle2 := le_on_Icc_of_le_on_Ioo_continuous continuous_const hdy0_cont
        (fun z hz => by
          dsimp [dy0_cl]; rw [clampLat1_eq_of_mem ⟨hz.1.le, hz.2.le⟩, hdy0_ioo z hz]) y hy
      have heq0 : dy0_cl y = 0 := le_antisymm hle1 hle2
      dsimp [dy0_cl] at heq0
      rwa [clampLat1_eq_of_mem hy] at heq0
    -- Also s ↦ evenSphereDerivY F s y has derivative evenSphereDerivY dF_r s y on (-r_reg, r_reg)
    have hdy_r_deriv : ∀ s ∈ Icc (-(r_reg / 2)) (r_reg / 2),
        HasDerivAt (fun w => evenSphereDerivY F w y) (evenSphereDerivY dF_r s y) s := by
      intro s hs
      have hs_ioo : s ∈ Ioo (-r_reg) r_reg :=
        ⟨by linarith [hs.1, hr_reg], by linarith [hs.2, hr_reg]⟩
      by_cases hsy : Real.sqrt (1 - y ^ 2) = 0
      · -- y = ±1
        have hy_pole : y = 1 ∨ y = -1 := by
          have h0 : 1 - y ^ 2 = 0 := by
            have hnn : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
            nlinarith [Real.sq_sqrt hnn, hsy]
          have h1 : y ^ 2 = 1 ^ 2 := by linarith
          exact sq_eq_sq_iff_eq_or_eq_neg.mp h1
        -- Reuse the pole derivative from hasDerivAt_evenSphereExtY_r via linear branch at y = 2 or -2
        rcases hy_pole with rfl | rfl
        · have hd2 := hasDerivAt_evenSphereExtY_r hOpen_O hS2_O hF_sm hs_ioo 2
          have hd1 := hasDerivAt_evenSphereExtY_r hOpen_O hS2_O hF_sm hs_ioo 1
          have hfn2 : (fun w => evenSphereExtY F w 2) =
              fun w => evenSphereExtY F w 1 + evenSphereDerivY F w 1 := by
            ext w; unfold evenSphereExtY; norm_num
          have hval2 : evenSphereExtDr F s 2 =
              evenSphereExtDr F s 1 + evenSphereDerivY dF_r s 1 := by
            dsimp only [dF_r]; unfold evenSphereExtDr evenSphereExtY; norm_num
          rw [hfn2, hval2] at hd2
          have hd_sub := hd2.fun_sub hd1
          have hfn_eq : (fun w => (evenSphereExtY F w 1 + evenSphereDerivY F w 1) -
              evenSphereExtY F w 1) = fun w => evenSphereDerivY F w 1 := by ext w; ring
          have hval_eq : (evenSphereExtDr F s 1 + evenSphereDerivY dF_r s 1) -
              evenSphereExtDr F s 1 = evenSphereDerivY dF_r s 1 := by ring
          rwa [hfn_eq, hval_eq] at hd_sub
        · have hdm2 := hasDerivAt_evenSphereExtY_r hOpen_O hS2_O hF_sm hs_ioo (-2)
          have hdm1 := hasDerivAt_evenSphereExtY_r hOpen_O hS2_O hF_sm hs_ioo (-1)
          have hfn2 : (fun w => evenSphereExtY F w (-2)) =
              fun w => evenSphereExtY F w (-1) - evenSphereDerivY F w (-1) := by
            ext w; unfold evenSphereExtY; norm_num; ring
          have hval2 : evenSphereExtDr F s (-2) =
              evenSphereExtDr F s (-1) - evenSphereDerivY dF_r s (-1) := by
            dsimp only [dF_r]; unfold evenSphereExtDr evenSphereExtY; norm_num; ring
          rw [hfn2, hval2] at hdm2
          have hd_sub := hdm1.fun_sub hdm2
          have hfn_eq : (fun w => evenSphereExtY F w (-1) -
              (evenSphereExtY F w (-1) - evenSphereDerivY F w (-1))) =
              fun w => evenSphereDerivY F w (-1) := by ext w; ring
          have hval_eq : evenSphereExtDr F s (-1) -
              (evenSphereExtDr F s (-1) - evenSphereDerivY dF_r s (-1)) =
              evenSphereDerivY dF_r s (-1) := by ring
          rwa [hfn_eq, hval_eq] at hd_sub
      · -- Interior y ∈ (-1, 1): direct differentiation of -y * (∂_{q₀} F / s_y) + ∂_{q₂} F
        let sy := Real.sqrt (1 - y ^ 2)
        let qy : Vec3 := mkVec3 sy 0 y
        have hqy_O : qy ∈ O_reg := hS2_O (mkVec3_sqrt_mem_meridianArc2 hy)
        have hp_mem : (s, qy) ∈ Ioo (-r_reg) r_reg ×ˢ O_reg := ⟨hs_ioo, hqy_O⟩
        have hdf_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
          hF_sm.fderiv_of_isOpen hOpenS (by simp)
        have hdf_d : DifferentiableAt ℝ (fderiv ℝ F) (s, qy) :=
          (hdf_sm.contDiffAt (hOpenS.mem_nhds hp_mem)).differentiableAt (by simp)
        have hγ : HasDerivAt (fun w : ℝ => (w, qy)) (1, 0) s :=
          (hasDerivAt_id' s).prodMk (hasDerivAt_const s qy)
        have hd_v : ∀ v : ℝ × Vec3,
            HasDerivAt (fun w => fderiv ℝ F (w, qy) v) (fderiv ℝ dF_r (s, qy) v) s := by
          intro v
          have hc := ((ev1 v).hasFDerivAt.comp (s, qy) hdf_d.hasFDerivAt).comp_hasDerivAt s hγ
          change HasDerivAt (fun w => fderiv ℝ F (w, qy) v)
            (fderiv ℝ (fderiv ℝ F) (s, qy) (1, 0) v) s at hc
          have hsymm := (hF_sm.contDiffAt (hOpenS.mem_nhds hp_mem)).isSymmSndFDerivAt
            (by simp) (1, 0) v
          have hev_eq : fderiv ℝ dF_r (s, qy) v = fderiv ℝ (fderiv ℝ F) (s, qy) v (1, 0) := by
            have hcomp : dF_r = (ev1 (1, 0)) ∘ (fderiv ℝ F) := rfl
            rw [hcomp, fderiv_comp (s, qy) (ev1 (1, 0)).differentiableAt hdf_d,
                (ev1 (1, 0)).fderiv, ContinuousLinearMap.comp_apply]
            rfl
          rwa [hsymm, ← hev_eq] at hc
        have hfn : (fun w => evenSphereDerivY F w y) =
            fun w => (-y / sy) * fderiv ℝ F (w, qy) (0, basisVec3 0) +
              fderiv ℝ F (w, qy) (0, basisVec3 2) := by
          ext w; dsimp [evenSphereDerivY, sy, qy]; simp only [hsy, ↓reduceIte]; ring
        have hval : evenSphereDerivY dF_r s y =
            (-y / sy) * fderiv ℝ dF_r (s, qy) (0, basisVec3 0) +
              fderiv ℝ dF_r (s, qy) (0, basisVec3 2) := by
          dsimp [evenSphereDerivY, sy, qy]; simp only [hsy, ↓reduceIte]; ring
        rw [hfn, hval]
        exact ((hd_v (0, basisVec3 0)).const_mul (-y / sy)).fun_add (hd_v (0, basisVec3 2))
    have hmvt_y := (mvt_abs_le_mul_abs
      (f := fun s => evenSphereDerivY F s y)
      (f' := fun s => evenSphereDerivY dF_r s y)
      (r_max := r_reg / 2) (M := M)
      (by linarith) (by linarith)
      hdy_r_deriv hdy0
      (fun s hs => (hpt_bds s hs y hy).2.2.2)).1 (r_cl t) hr_icc
    rw [hr_abs_eq] at hmvt_y
    have hfy_eq : f_y t y = evenSphereDerivY F (r_cl t) y := by
      dsimp [f_y, evenSphereDerivYClamped]; rw [clampLat1_eq_of_mem hy]
    rw [hfy_eq]
    exact ⟨hf_le, hmvt_y⟩

end TruthMines.RotatingDegenerateHawkingRigidity
