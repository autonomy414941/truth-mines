module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarOsculation

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 2C. Unified Two-Chart (`stereoTransition4`) and `R_π` (`halfTurnPolar4`) Compatibility -/

lemma slicePair4_add_right {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {w : Vec4}
    (hsym : (g_K (Φ₀ (projH4 w))).IsSymm) (A B₁ B₂ : Vec4) :
    slicePair4 g_K Φ₀ w A (B₁ + B₂) =
      slicePair4 g_K Φ₀ w A B₁ + slicePair4 g_K Φ₀ w A B₂ := by
  rw [slicePair4_symm hsym, slicePair4_add_left, slicePair4_symm hsym B₁ A,
    slicePair4_symm hsym B₂ A]

lemma slicePair4_sub_right {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {w : Vec4}
    (hsym : (g_K (Φ₀ (projH4 w))).IsSymm) (A B₁ B₂ : Vec4) :
    slicePair4 g_K Φ₀ w A (B₁ - B₂) =
      slicePair4 g_K Φ₀ w A B₁ - slicePair4 g_K Φ₀ w A B₂ := by
  rw [slicePair4_symm hsym, slicePair4_sub_left, slicePair4_symm hsym B₁ A,
    slicePair4_symm hsym B₂ A]

lemma slicePair4_smul_right {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {w : Vec4}
    (hsym : (g_K (Φ₀ (projH4 w))).IsSymm) (c : ℝ) (A B : Vec4) :
    slicePair4 g_K Φ₀ w A (c • B) = c * slicePair4 g_K Φ₀ w A B := by
  rw [slicePair4_symm hsym, slicePair4_smul_left, slicePair4_symm hsym B A]

private lemma eventually_line_mem_open4 {S : Set Vec4} (hS : IsOpen S) {x : Vec4} (hx : x ∈ S)
    (d : Fin 4) : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • basisVec4 d ∈ S := by
  have hcont : Continuous (fun t : ℝ => x + t • basisVec4 d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hx0 : x + (0 : ℝ) • basisVec4 d ∈ S := by simpa using hx
  exact hcont.continuousAt.preimage_mem_nhds (hS.mem_nhds hx0)

private lemma hasDerivAt_line4 {F : Vec4 → ℝ} {x : Vec4}
    (hF : DifferentiableAt ℝ F x) (d : Fin 4) :
    HasDerivAt (fun t : ℝ => F (x + t • basisVec4 d)) (pderiv4 d F x) 0 := by
  have hx0 : x + (0 : ℝ) • basisVec4 d = x := by simp
  have hF0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • basisVec4 d) := by
    rw [hx0]; exact hF.hasFDerivAt
  have hlin : HasDerivAt (fun t : ℝ => x + t • basisVec4 d) (basisVec4 d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 d)).const_add x
  exact hF0.comp_hasDerivAt (0 : ℝ) hlin

/-- Intrinsic geometric characterization of `nullSlicePhi1`: any vector `Z ∈ ℝ⁴` that is null,
orthogonal to `V₂` and `V₃`, and satisfies `⟨Z, V₁⟩ = -2 Ω₀²` equals `nullSlicePhi1`. -/
lemma eq_nullSlicePhi1_of_null_and_pairings {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    {Ω₀ : Vec4 → ℝ} {w : Vec4}
    (hsym : (g_K (Φ₀ (projH4 w))).IsSymm)
    (hdet : (g_K (Φ₀ (projH4 w))).det ≠ 0)
    (hΩ : Ω₀ (projH4 w) ≠ 0)
    (h11 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 1 w) = 0)
    (h12 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 2 w) = 0)
    (h13 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 3 w) = 0)
    (hdet0 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 2 w) *
        slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 3 w) (sliceTangentVec4 Φ₀ 3 w) -
      (slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 3 w)) ^ 2 ≠ 0)
    (hcr : slicePair4 g_K Φ₀ w (basisVec4 1) (sliceTangentVec4 Φ₀ 1 w) ≠ 0)
    {Z : Vec4}
    (hZZ : slicePair4 g_K Φ₀ w Z Z = 0)
    (hZ1 : slicePair4 g_K Φ₀ w Z (sliceTangentVec4 Φ₀ 1 w) = -2 * (Ω₀ (projH4 w)) ^ 2)
    (hZ2 : slicePair4 g_K Φ₀ w Z (sliceTangentVec4 Φ₀ 2 w) = 0)
    (hZ3 : slicePair4 g_K Φ₀ w Z (sliceTangentVec4 Φ₀ 3 w) = 0) :
    Z = nullSlicePhi1 g_K Φ₀ Ω₀ w := by
  let Φ₁ := nullSlicePhi1 g_K Φ₀ Ω₀ w
  let V₁ := sliceTangentVec4 Φ₀ 1 w
  obtain ⟨hΦ00, hΦ01, hΦ02, hΦ03⟩ :=
    nullSlicePhi1_pairings hsym hΩ h11 h12 h13 hdet0 hcr
  have h2Ω : 2 * (Ω₀ (projH4 w)) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hΩ)
  let c : ℝ := slicePair4 g_K Φ₀ w Z Φ₁ / (-2 * (Ω₀ (projH4 w)) ^ 2)
  have hc_mul : c * (-2 * (Ω₀ (projH4 w)) ^ 2) = slicePair4 g_K Φ₀ w Z Φ₁ := by
    dsimp [c]; field_simp [h2Ω]
  let D : Vec4 := Z - Φ₁ - c • V₁
  have hD_zero : D = 0 := by
    refine eq_zero_of_slicePair4_zero hsym hdet hΩ h11 h12 h13 hdet0 hcr ?_ ?_ ?_ ?_
    · dsimp [D]
      rw [slicePair4_sub_left, slicePair4_sub_left, slicePair4_smul_left,
        slicePair4_symm hsym V₁ Φ₁]
      change slicePair4 g_K Φ₀ w Z Φ₁ - slicePair4 g_K Φ₀ w Φ₁ Φ₁ -
        c * slicePair4 g_K Φ₀ w Φ₁ V₁ = 0
      rw [hΦ00, hΦ01, hc_mul]; ring
    · dsimp [D]
      rw [slicePair4_sub_left, slicePair4_sub_left, slicePair4_smul_left]
      change slicePair4 g_K Φ₀ w Z V₁ - slicePair4 g_K Φ₀ w Φ₁ V₁ -
        c * slicePair4 g_K Φ₀ w V₁ V₁ = 0
      rw [hZ1, hΦ01, h11]; ring
    · dsimp [D]
      rw [slicePair4_sub_left, slicePair4_sub_left, slicePair4_smul_left, hZ2, hΦ02, h12]; ring
    · dsimp [D]
      rw [slicePair4_sub_left, slicePair4_sub_left, slicePair4_smul_left, hZ3, hΦ03, h13]; ring
  have hZ_eq : Z = Φ₁ + c • V₁ := by
    have h1 : Z - Φ₁ = c • V₁ := sub_eq_zero.mp hD_zero
    calc Z = (Z - Φ₁) + Φ₁ := (sub_add_cancel Z Φ₁).symm
      _ = Φ₁ + c • V₁ := by rw [h1, add_comm]
  have hc_zero : c = 0 := by
    have h0 : slicePair4 g_K Φ₀ w (Φ₁ + c • V₁) (Φ₁ + c • V₁) = 0 := by
      rw [← hZ_eq]; exact hZZ
    rw [slicePair4_add_left, slicePair4_add_right hsym, slicePair4_add_right hsym,
      slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_right hsym,
      slicePair4_smul_right hsym, slicePair4_symm hsym V₁ Φ₁] at h0
    change slicePair4 g_K Φ₀ w Φ₁ Φ₁ + c * slicePair4 g_K Φ₀ w Φ₁ V₁ +
      (c * slicePair4 g_K Φ₀ w Φ₁ V₁ + c * (c * slicePair4 g_K Φ₀ w V₁ V₁)) = 0 at h0
    rw [hΦ00, hΦ01, h11] at h0
    have h4 : c * (-4 * (Ω₀ (projH4 w)) ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp h4).resolve_right
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ))
  rw [hZ_eq, hc_zero, zero_smul, add_zero]

/-- Chain rule for `jacobianMat4 (h ∘ f)`. -/
lemma jacobianMat4_comp {f h : Vec4 → Vec4} {x : Vec4}
    (hh : DifferentiableAt ℝ h (f x)) (hf : DifferentiableAt ℝ f x) :
    jacobianMat4 (h ∘ f) x = jacobianMat4 h (f x) * jacobianMat4 f x := by
  ext α j
  have hh_α : DifferentiableAt ℝ (fun y => h y α) (f x) :=
    ((coordCLM4 α).contDiff.differentiable one_ne_zero (h (f x))).comp (f x) hh
  change pderiv4 j (fun z => h (f z) α) x =
    ∑ m : Fin 4, jacobianMat4 h (f x) α m * jacobianMat4 f x m j
  rw [pderiv4_comp_vec4 hh_α hf j]
  rfl

/-- Functoriality `(h ∘ f)^* g = f^* (h^* g)` of `pullbackSym2_4`. -/
lemma pullbackSym2_4_comp {f h : Vec4 → Vec4} (g : Sym2Field4) {x : Vec4}
    (hh : DifferentiableAt ℝ h (f x)) (hf : DifferentiableAt ℝ f x) :
    pullbackSym2_4 (h ∘ f) g x = pullbackSym2_4 f (pullbackSym2_4 h g) x := by
  unfold pullbackSym2_4
  simp only [Function.comp_apply, jacobianMat4_comp hh hf, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Directional derivative along coordinate `d` when `T (z + t • basisVec4 d) = T z + t • basisVec4 d`. -/
lemma pderiv4_comp_shift {F : Vec4 → ℝ} {T : Vec4 → Vec4} {d : Fin 4} {z : Vec4}
    (hT_shift : ∀ t : ℝ, T (z + t • basisVec4 d) = T z + t • basisVec4 d)
    (hF : DifferentiableAt ℝ F (T z)) (hT : DifferentiableAt ℝ T z) :
    pderiv4 d (fun w => F (T w)) z = pderiv4 d F (T z) := by
  have hd_comp : DifferentiableAt ℝ (fun w => F (T w)) z := hF.comp z hT
  have hfn : (fun t : ℝ => F (T (z + t • basisVec4 d))) =
      fun t : ℝ => F (T z + t • basisVec4 d) := funext fun t => congr_arg F (hT_shift t)
  refine pderiv4_eq_of_hasDerivAt hd_comp ?_
  rw [hfn]
  exact hasDerivAt_line4 hF d

/-- If `T` shifts coordinate `0` linearly (`T (w + t • e_0) = T w + t • e_0`) and its Jacobian is
independent of coordinate `0`, then matching `0, 1, 2` `u`-derivatives of `H₁` and `H₂` at `T p`
implies matching `0, 1, 2` `u`-derivatives of `pullbackSym2_4 T H₁` and `pullbackSym2_4 T H₂` at `p`. -/
lemma pderiv4_zero_pullback_indep0 {U_T Ω₂ : Set Vec4}
    (hUT : IsOpen U_T) (hΩ₂ : IsOpen Ω₂)
    {T : Vec4 → Vec4}
    (hT_cd : ContDiffOn ℝ 3 T U_T)
    (hT_shift0 : ∀ z : Vec4, ∀ t : ℝ, T (z + t • basisVec4 0) = T z + t • basisVec4 0)
    (hJT_indep0 : ∀ z ∈ U_T, ∀ t : ℝ, z + t • basisVec4 0 ∈ U_T →
      jacobianMat4 T (z + t • basisVec4 0) = jacobianMat4 T z)
    {H₁ H₂ : Sym2Field4}
    (hH₁_cd : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun y => H₁ y α β) Ω₂)
    (hH₂_cd : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun y => H₂ y α β) Ω₂)
    {p : Vec4} (hp_T : p ∈ U_T) (hTp_Ω : T p ∈ Ω₂)
    (h0 : ∀ α β : Fin 4, H₁ (T p) α β = H₂ (T p) α β)
    (h1 : ∀ α β : Fin 4,
      pderiv4 0 (fun y => H₁ y α β) (T p) = pderiv4 0 (fun y => H₂ y α β) (T p))
    (h2 : ∀ α β : Fin 4,
      pderiv4 0 (pderiv4 0 (fun y => H₁ y α β)) (T p) =
        pderiv4 0 (pderiv4 0 (fun y => H₂ y α β)) (T p)) :
    (∀ i j : Fin 4, pullbackSym2_4 T H₁ p i j = pullbackSym2_4 T H₂ p i j) ∧
    (∀ i j : Fin 4,
      pderiv4 0 (fun w => pullbackSym2_4 T H₁ w i j) p =
        pderiv4 0 (fun w => pullbackSym2_4 T H₂ w i j) p) ∧
    (∀ i j : Fin 4,
      pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 T H₁ w i j)) p =
        pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 T H₂ w i j)) p) := by
  let S := {w ∈ U_T | T w ∈ Ω₂}
  have hS_open : IsOpen S :=
    isOpen_inter_preimage_of_continuousOn hUT hΩ₂ hT_cd.continuousOn
  have hp_S : p ∈ S := ⟨hp_T, hTp_Ω⟩
  have hpb_derivs : ∀ (H : Sym2Field4),
      (∀ α β : Fin 4, ContDiffOn ℝ 2 (fun y => H y α β) Ω₂) →
      ∀ i j : Fin 4,
        pderiv4 0 (fun w => pullbackSym2_4 T H w i j) p =
          (∑ α : Fin 4, ∑ β : Fin 4,
            jacobianMat4 T p α i * pderiv4 0 (fun y => H y α β) (T p) * jacobianMat4 T p β j) ∧
        pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 T H w i j)) p =
          (∑ α : Fin 4, ∑ β : Fin 4,
            jacobianMat4 T p α i *
              pderiv4 0 (pderiv4 0 (fun y => H y α β)) (T p) * jacobianMat4 T p β j) := by
    intro H hH_cd i j
    have hJT_cd2 : ∀ α k : Fin 4, ContDiffOn ℝ 2 (fun w => jacobianMat4 T w α k) U_T :=
      fun α k => contDiffOn_pderiv4_of_open 2 k hUT
        ((coordCLM4 α).contDiff.comp_contDiffOn (by simpa using hT_cd))
    have hpb_cd2 : ContDiffOn ℝ 2 (fun w => pullbackSym2_4 T H w i j) S := by
      have hfn : (fun w => pullbackSym2_4 T H w i j) =
          fun w => ∑ α : Fin 4, ∑ β : Fin 4,
            (jacobianMat4 T w α i * H (T w) α β) * jacobianMat4 T w β j := by
        ext w; simp [pullbackSym2_4_apply, jacobianMat4, mul_comm, mul_assoc]
      rw [hfn]
      exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
        (((hJT_cd2 α i).mono fun _ hw => hw.1).mul
          ((hH_cd α β).comp ((hT_cd.of_le (by norm_num)).mono fun _ hw => hw.1)
            fun _ hw => hw.2)).mul ((hJT_cd2 β j).mono fun _ hw => hw.1)
    have hp1_on_S : ∀ w ∈ S,
        pderiv4 0 (fun u => pullbackSym2_4 T H u i j) w =
          ∑ α : Fin 4, ∑ β : Fin 4,
            jacobianMat4 T w α i * pderiv4 0 (fun y => H y α β) (T w) * jacobianMat4 T w β j := by
      intro w hw
      have hd_pb : DifferentiableAt ℝ (fun u => pullbackSym2_4 T H u i j) w :=
        (hpb_cd2.contDiffAt (hS_open.mem_nhds hw)).differentiableAt (by norm_num)
      have hline_eq : (fun t : ℝ => pullbackSym2_4 T H (w + t • basisVec4 0) i j) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => ∑ α : Fin 4, ∑ β : Fin 4,
            (jacobianMat4 T w α i * jacobianMat4 T w β j) *
              H (T w + t • basisVec4 0) α β := by
        filter_upwards [eventually_line_mem_open4 hUT hw.1 0] with t ht
        have hJ_t := hJT_indep0 w hw.1 t ht
        have hT_t := hT_shift0 w t
        unfold pullbackSym2_4
        rw [hJ_t, hT_t]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      have hsum_deriv : HasDerivAt
          (fun t : ℝ => ∑ α : Fin 4, ∑ β : Fin 4,
            (jacobianMat4 T w α i * jacobianMat4 T w β j) * H (T w + t • basisVec4 0) α β)
          (∑ α : Fin 4, ∑ β : Fin 4,
            jacobianMat4 T w α i * pderiv4 0 (fun y => H y α β) (T w) * jacobianMat4 T w β j) 0 :=
        HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => by
          have hd_H : DifferentiableAt ℝ (fun y => H y α β) (T w) :=
            ((hH_cd α β).contDiffAt (hΩ₂.mem_nhds hw.2)).differentiableAt (by norm_num)
          exact ((hasDerivAt_line4 hd_H 0).const_mul
            (jacobianMat4 T w α i * jacobianMat4 T w β j)).congr_deriv (by ring)
      exact pderiv4_eq_of_hasDerivAt hd_pb (hsum_deriv.congr_of_eventuallyEq hline_eq)
    refine ⟨hp1_on_S p hp_S, ?_⟩
    have hd_p1 : DifferentiableAt ℝ (pderiv4 0 (fun u => pullbackSym2_4 T H u i j)) p :=
      ((contDiffOn_pderiv4_of_open 1 0 hS_open hpb_cd2).contDiffAt
        (hS_open.mem_nhds hp_S)).differentiableAt one_ne_zero
    have hline2_eq :
        (fun t : ℝ => pderiv4 0 (fun u => pullbackSym2_4 T H u i j) (p + t • basisVec4 0))
          =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => ∑ α : Fin 4, ∑ β : Fin 4,
          (jacobianMat4 T p α i * jacobianMat4 T p β j) *
            pderiv4 0 (fun y => H y α β) (T p + t • basisVec4 0) := by
      filter_upwards [eventually_line_mem_open4 hS_open hp_S 0] with t ht
      rw [hp1_on_S _ ht, hJT_indep0 p hp_T t ht.1, hT_shift0 p t]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have hsum2_deriv : HasDerivAt
        (fun t : ℝ => ∑ α : Fin 4, ∑ β : Fin 4,
          (jacobianMat4 T p α i * jacobianMat4 T p β j) *
            pderiv4 0 (fun y => H y α β) (T p + t • basisVec4 0))
        (∑ α : Fin 4, ∑ β : Fin 4,
          jacobianMat4 T p α i *
            pderiv4 0 (pderiv4 0 (fun y => H y α β)) (T p) * jacobianMat4 T p β j) 0 :=
      HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => by
        have hd_pH : DifferentiableAt ℝ (pderiv4 0 (fun y => H y α β)) (T p) :=
          ((contDiffOn_pderiv4_of_open 1 0 hΩ₂ (hH_cd α β)).contDiffAt
            (hΩ₂.mem_nhds hTp_Ω)).differentiableAt one_ne_zero
        exact ((hasDerivAt_line4 hd_pH 0).const_mul
          (jacobianMat4 T p α i * jacobianMat4 T p β j)).congr_deriv (by ring)
    exact pderiv4_eq_of_hasDerivAt hd_p1 (hsum2_deriv.congr_of_eventuallyEq hline2_eq)
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold pullbackSym2_4
    simp only [Matrix.mul_apply, Matrix.transpose_apply, h0]
  · intro i j
    rw [(hpb_derivs H₁ hH₁_cd i j).1, (hpb_derivs H₂ hH₂_cd i j).1]
    simp only [h1]
  · intro i j
    rw [(hpb_derivs H₁ hH₁_cd i j).2, (hpb_derivs H₂ hH₂_cd i j).2]
    simp only [h2]

private lemma pderiv4_two_prod3_diff {S : Set Vec4} (hS : IsOpen S)
    {c₁ a₁ b₁ c₂ a₂ b₂ : Vec4 → ℝ}
    (hc₁ : ContDiffOn ℝ 2 c₁ S) (ha₁ : ContDiffOn ℝ 2 a₁ S) (hb₁ : ContDiffOn ℝ 2 b₁ S)
    (hc₂ : ContDiffOn ℝ 2 c₂ S) (ha₂ : ContDiffOn ℝ 2 a₂ S) (hb₂ : ContDiffOn ℝ 2 b₂ S)
    {p : Vec4} (hp : p ∈ S)
    (hc0 : c₁ p = c₂ p) (ha0 : a₁ p = a₂ p) (hb0 : b₁ p = b₂ p)
    (hc1 : pderiv4 0 c₁ p = pderiv4 0 c₂ p) :
    pderiv4 0 (fun w => c₁ w * a₁ w * b₁ w) p -
        pderiv4 0 (fun w => c₂ w * a₂ w * b₂ w) p =
      c₂ p * ((pderiv4 0 a₁ p - pderiv4 0 a₂ p) * b₂ p +
        a₂ p * (pderiv4 0 b₁ p - pderiv4 0 b₂ p)) ∧
    (pderiv4 0 a₁ p = pderiv4 0 a₂ p → pderiv4 0 b₁ p = pderiv4 0 b₂ p →
      pderiv4 0 (pderiv4 0 (fun w => c₁ w * a₁ w * b₁ w)) p -
          pderiv4 0 (pderiv4 0 (fun w => c₂ w * a₂ w * b₂ w)) p =
        (pderiv4 0 (pderiv4 0 c₁) p - pderiv4 0 (pderiv4 0 c₂) p) * a₂ p * b₂ p +
          c₂ p * ((pderiv4 0 (pderiv4 0 a₁) p - pderiv4 0 (pderiv4 0 a₂) p) * b₂ p +
            a₂ p * (pderiv4 0 (pderiv4 0 b₁) p - pderiv4 0 (pderiv4 0 b₂) p))) := by
  have hexpand : ∀ (c a b : Vec4 → ℝ),
      ContDiffOn ℝ 2 c S → ContDiffOn ℝ 2 a S → ContDiffOn ℝ 2 b S →
      pderiv4 0 (fun w => c w * a w * b w) p =
        pderiv4 0 c p * a p * b p + c p * pderiv4 0 a p * b p + c p * a p * pderiv4 0 b p ∧
      pderiv4 0 (pderiv4 0 (fun w => c w * a w * b w)) p =
        pderiv4 0 (pderiv4 0 c) p * a p * b p +
        c p * pderiv4 0 (pderiv4 0 a) p * b p +
        c p * a p * pderiv4 0 (pderiv4 0 b) p +
        2 * (pderiv4 0 c p * pderiv4 0 a p * b p +
             pderiv4 0 c p * a p * pderiv4 0 b p +
             c p * pderiv4 0 a p * pderiv4 0 b p) := by
    intro c a b hc ha hb
    have hdc : ∀ w ∈ S, DifferentiableAt ℝ c w := fun w hw =>
      (hc.contDiffAt (hS.mem_nhds hw)).differentiableAt (by norm_num)
    have hda : ∀ w ∈ S, DifferentiableAt ℝ a w := fun w hw =>
      (ha.contDiffAt (hS.mem_nhds hw)).differentiableAt (by norm_num)
    have hdb : ∀ w ∈ S, DifferentiableAt ℝ b w := fun w hw =>
      (hb.contDiffAt (hS.mem_nhds hw)).differentiableAt (by norm_num)
    have hp1_on : ∀ w ∈ S,
        pderiv4 0 (fun u => c u * a u * b u) w =
          (pderiv4 0 c w * a w) * b w + (c w * pderiv4 0 a w) * b w +
            (c w * a w) * pderiv4 0 b w := by
      intro w hw
      rw [pderiv4_mul (f₁ := fun u => c u * a u) (f₂ := b)
          ((hdc w hw).mul (hda w hw)) (hdb w hw) 0,
        pderiv4_mul (f₁ := c) (f₂ := a) (hdc w hw) (hda w hw) 0]
      ring
    refine ⟨hp1_on p hp, ?_⟩
    have hev : pderiv4 0 (fun u => c u * a u * b u) =ᶠ[𝓝 p]
        fun w => ((pderiv4 0 c w * a w) * b w + (c w * pderiv4 0 a w) * b w) +
          (c w * a w) * pderiv4 0 b w := by
      filter_upwards [hS.mem_nhds hp] with w hw using hp1_on w hw
    have hd_pc : DifferentiableAt ℝ (pderiv4 0 c) p :=
      ((contDiffOn_pderiv4_of_open 1 0 hS hc).contDiffAt
        (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hd_pa : DifferentiableAt ℝ (pderiv4 0 a) p :=
      ((contDiffOn_pderiv4_of_open 1 0 hS ha).contDiffAt
        (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hd_pb : DifferentiableAt ℝ (pderiv4 0 b) p :=
      ((contDiffOn_pderiv4_of_open 1 0 hS hb).contDiffAt
        (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hcp := hdc p hp
    have hap := hda p hp
    have hbp := hdb p hp
    rw [pderiv4_eq_of_eventuallyEq hev 0,
      pderiv4_add
        (f₁ := fun w => (pderiv4 0 c w * a w) * b w + (c w * pderiv4 0 a w) * b w)
        (f₂ := fun w => (c w * a w) * pderiv4 0 b w)
        (((hd_pc.mul hap).mul hbp).add ((hcp.mul hd_pa).mul hbp))
        ((hcp.mul hap).mul hd_pb) 0,
      pderiv4_add
        (f₁ := fun w => (pderiv4 0 c w * a w) * b w)
        (f₂ := fun w => (c w * pderiv4 0 a w) * b w)
        ((hd_pc.mul hap).mul hbp) ((hcp.mul hd_pa).mul hbp) 0,
      pderiv4_mul (f₁ := fun w => pderiv4 0 c w * a w) (f₂ := b) (hd_pc.mul hap) hbp 0,
      pderiv4_mul (f₁ := pderiv4 0 c) (f₂ := a) hd_pc hap 0,
      pderiv4_mul (f₁ := fun w => c w * pderiv4 0 a w) (f₂ := b) (hcp.mul hd_pa) hbp 0,
      pderiv4_mul (f₁ := c) (f₂ := pderiv4 0 a) hcp hd_pa 0,
      pderiv4_mul (f₁ := fun w => c w * a w) (f₂ := pderiv4 0 b) (hcp.mul hap) hd_pb 0,
      pderiv4_mul (f₁ := c) (f₂ := a) hcp hap 0]
    ring
  obtain ⟨h1_1, h2_1⟩ := hexpand c₁ a₁ b₁ hc₁ ha₁ hb₁
  obtain ⟨h1_2, h2_2⟩ := hexpand c₂ a₂ b₂ hc₂ ha₂ hb₂
  refine ⟨?_, fun ha1 hb1 => ?_⟩
  · rw [h1_1, h1_2, hc0, ha0, hb0, hc1]; ring
  · rw [h2_1, h2_2, hc0, ha0, hb0, hc1, ha1, hb1]; ring

/-- Direct `0, 1, 2` transverse `u`-derivative comparison of `pullbackSym2_4 Ψ_B g₂` and
`pullbackSym2_4 Ψ_A g₂` along `{p 0 = 0}` when `Ψ_B` and `Ψ_A` agree to first order in `u` along
`{q ∈ S | q 0 = 0}`. -/
lemma pullback_jet2_diff_of_jet1_eq_on_H {S U₂ : Set Vec4}
    (hS : IsOpen S) (hU₂ : IsOpen U₂)
    {g₂ : Sym2Field4}
    (hg₂_cd : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun z => g₂ z α β) U₂)
    (hg₂_symm : ∀ z ∈ U₂, (g₂ z).IsSymm)
    {Ψ_B Ψ_A : Vec4 → Vec4}
    (hΨB_cd : ContDiffOn ℝ 3 Ψ_B S) (hΨA_cd : ContDiffOn ℝ 3 Ψ_A S)
    (hΨB_maps : MapsTo Ψ_B S U₂) (hΨA_maps : MapsTo Ψ_A S U₂)
    (h0_on_H : ∀ q ∈ S, q 0 = 0 → Ψ_B q = Ψ_A q)
    (h1_on_H : ∀ q ∈ S, q 0 = 0 → ∀ α : Fin 4,
      pderiv4 0 (fun w => Ψ_B w α) q = pderiv4 0 (fun w => Ψ_A w α) q)
    {p : Vec4} (hp : p ∈ S) (hp0 : p 0 = 0) :
    let h_B := pullbackSym2_4 Ψ_B g₂
    let h_A := pullbackSym2_4 Ψ_A g₂
    let Δ₂ : Vec4 → Vec4 := fun w => WithLp.toLp 2 fun α =>
      pderiv4 0 (pderiv4 0 (fun u => Ψ_B u α)) w -
        pderiv4 0 (pderiv4 0 (fun u => Ψ_A u α)) w
    let V_A : Fin 4 → Vec4 := fun k => WithLp.toLp 2 fun α => pderiv4 k (fun w => Ψ_A w α) p
    (∀ k : Fin 4, ∀ α : Fin 4, pderiv4 k (fun w => Ψ_B w α) p = V_A k α) ∧
    (∀ i j : Fin 4, h_B p i j = h_A p i j) ∧
    (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      pderiv4 0 (fun w => h_B w i j) p = pderiv4 0 (fun w => h_A w i j) p) ∧
    pderiv4 0 (fun w => h_B w 0 0) p - pderiv4 0 (fun w => h_A w 0 0) p =
      2 * bilinForm4 (g₂ (Ψ_A p)) (Δ₂ p) (V_A 0) ∧
    (∀ j : Fin 4, j ≠ 0 →
      pderiv4 0 (fun w => h_B w 0 j) p - pderiv4 0 (fun w => h_A w 0 j) p =
        bilinForm4 (g₂ (Ψ_A p)) (Δ₂ p) (V_A j)) ∧
    (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      pderiv4 0 (pderiv4 0 (fun w => h_B w i j)) p -
          pderiv4 0 (pderiv4 0 (fun w => h_A w i j)) p =
        (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 μ (fun z => g₂ z α β) (Ψ_A p) * Δ₂ p μ * V_A i α * V_A j β) +
        (∑ α : Fin 4, ∑ β : Fin 4,
          g₂ (Ψ_A p) α β *
            (pderiv4 i (fun w => Δ₂ w α) p * V_A j β +
             V_A i α * pderiv4 j (fun w => Δ₂ w β) p))) := by
  intro h_B h_A Δ₂ V_A
  have hΨ_p : Ψ_B p = Ψ_A p := h0_on_H p hp hp0
  have hΨA_mem : Ψ_A p ∈ U₂ := hΨA_maps hp
  have hsym_p : (g₂ (Ψ_A p)).IsSymm := hg₂_symm _ hΨA_mem
  have hΨB_c3 : ∀ α : Fin 4, ContDiffOn ℝ 3 (fun w => Ψ_B w α) S :=
    fun α => (coordCLM4 α).contDiff.comp_contDiffOn hΨB_cd
  have hΨA_c3 : ∀ α : Fin 4, ContDiffOn ℝ 3 (fun w => Ψ_A w α) S :=
    fun α => (coordCLM4 α).contDiff.comp_contDiffOn hΨA_cd
  have h1_all_on_H : ∀ q ∈ S, q 0 = 0 → ∀ k : Fin 4, ∀ α : Fin 4,
      pderiv4 k (fun w => Ψ_B w α) q = pderiv4 k (fun w => Ψ_A w α) q := by
    intro q hq hq0 k α
    by_cases hk : k = 0
    · subst hk; exact h1_on_H q hq hq0 α
    · have h0k : (0 : Fin 4) ≠ k := Ne.symm hk
      have hdB : DifferentiableAt ℝ (fun w => Ψ_B w α) q :=
        ((hΨB_c3 α).contDiffAt (hS.mem_nhds hq)).differentiableAt (by norm_num)
      have hdA : DifferentiableAt ℝ (fun w => Ψ_A w α) q :=
        ((hΨA_c3 α).contDiffAt (hS.mem_nhds hq)).differentiableAt (by norm_num)
      have hline_eq : (fun t : ℝ => Ψ_B (q + t • basisVec4 k) α) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => Ψ_A (q + t • basisVec4 k) α := by
        filter_upwards [eventually_line_mem_open4 hS hq k] with t ht
        have ht0 : (q + t • basisVec4 k) 0 = 0 := by simp [hq0, basisVec4_apply, h0k]
        rw [h0_on_H _ ht ht0]
      exact pderiv4_eq_of_hasDerivAt hdB ((hasDerivAt_line4 hdA k).congr_of_eventuallyEq hline_eq)
  have h0k_p : ∀ k : Fin 4, k ≠ 0 → ∀ α : Fin 4,
      pderiv4 0 (pderiv4 k (fun w => Ψ_B w α)) p =
        pderiv4 0 (pderiv4 k (fun w => Ψ_A w α)) p := by
    intro k hk α
    have h0k : (0 : Fin 4) ≠ k := Ne.symm hk
    rw [pderiv4_comm 0 k (((hΨB_c3 α).contDiffAt (hS.mem_nhds hp)).of_le (by norm_num)),
      pderiv4_comm 0 k (((hΨA_c3 α).contDiffAt (hS.mem_nhds hp)).of_le (by norm_num))]
    have hdB0 : DifferentiableAt ℝ (pderiv4 0 (fun w => Ψ_B w α)) p :=
      ((contDiffOn_pderiv4_of_open 2 0 hS (hΨB_c3 α)).contDiffAt
        (hS.mem_nhds hp)).differentiableAt (by norm_num)
    have hdA0 : DifferentiableAt ℝ (pderiv4 0 (fun w => Ψ_A w α)) p :=
      ((contDiffOn_pderiv4_of_open 2 0 hS (hΨA_c3 α)).contDiffAt
        (hS.mem_nhds hp)).differentiableAt (by norm_num)
    have hline_eq : (fun t : ℝ => pderiv4 0 (fun w => Ψ_B w α) (p + t • basisVec4 k)) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => pderiv4 0 (fun w => Ψ_A w α) (p + t • basisVec4 k) := by
      filter_upwards [eventually_line_mem_open4 hS hp k] with t ht
      have ht0 : (p + t • basisVec4 k) 0 = 0 := by simp [hp0, basisVec4_apply, h0k]
      exact h1_on_H _ ht ht0 α
    exact pderiv4_eq_of_hasDerivAt hdB0 ((hasDerivAt_line4 hdA0 k).congr_of_eventuallyEq hline_eq)
  have h00k_p : ∀ k : Fin 4, k ≠ 0 → ∀ α : Fin 4,
      pderiv4 0 (pderiv4 0 (pderiv4 k (fun w => Ψ_B w α))) p -
        pderiv4 0 (pderiv4 0 (pderiv4 k (fun w => Ψ_A w α))) p =
        pderiv4 k (fun w => Δ₂ w α) p := by
    intro k hk α
    have hcomm3 : ∀ (Ψ : Vec4 → Vec4), ContDiffOn ℝ 3 (fun w => Ψ w α) S →
        pderiv4 0 (pderiv4 0 (pderiv4 k (fun w => Ψ w α))) p =
          pderiv4 k (pderiv4 0 (pderiv4 0 (fun w => Ψ w α))) p := by
      intro Ψ hΨ
      have hev : pderiv4 0 (pderiv4 k (fun w => Ψ w α)) =ᶠ[𝓝 p]
          pderiv4 k (pderiv4 0 (fun w => Ψ w α)) := by
        filter_upwards [hS.mem_nhds hp] with w hw using
          pderiv4_comm 0 k (((hΨ.contDiffAt (hS.mem_nhds hw)).of_le (by norm_num)))
      rw [pderiv4_eq_of_eventuallyEq hev 0,
        pderiv4_comm 0 k ((contDiffOn_pderiv4_of_open 2 0 hS hΨ).contDiffAt (hS.mem_nhds hp))]
    rw [hcomm3 Ψ_B (hΨB_c3 α), hcomm3 Ψ_A (hΨA_c3 α)]
    have hdB2 : DifferentiableAt ℝ (pderiv4 0 (pderiv4 0 (fun w => Ψ_B w α))) p :=
      ((contDiffOn_pderiv4_of_open 1 0 hS
        (contDiffOn_pderiv4_of_open 2 0 hS (hΨB_c3 α))).contDiffAt
        (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hdA2 : DifferentiableAt ℝ (pderiv4 0 (pderiv4 0 (fun w => Ψ_A w α))) p :=
      ((contDiffOn_pderiv4_of_open 1 0 hS
        (contDiffOn_pderiv4_of_open 2 0 hS (hΨA_c3 α))).contDiffAt
        (hS.mem_nhds hp)).differentiableAt one_ne_zero
    exact (pderiv4_sub hdB2 hdA2 k).symm
  have hg_comp_c2 : ∀ (Ψ : Vec4 → Vec4), ContDiffOn ℝ 3 Ψ S → MapsTo Ψ S U₂ →
      ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun w => g₂ (Ψ w) α β) S :=
    fun _ hΨ hmaps α β => (hg₂_cd α β).comp (hΨ.of_le (by norm_num)) hmaps
  have hg_p1_eq : ∀ α β : Fin 4,
      pderiv4 0 (fun w => g₂ (Ψ_B w) α β) p = pderiv4 0 (fun w => g₂ (Ψ_A w) α β) p := by
    intro α β
    have hd_gB : DifferentiableAt ℝ (fun z => g₂ z α β) (Ψ_B p) :=
      ((hg₂_cd α β).contDiffAt (hU₂.mem_nhds (hΨB_maps hp))).differentiableAt (by norm_num)
    have hd_gA : DifferentiableAt ℝ (fun z => g₂ z α β) (Ψ_A p) :=
      ((hg₂_cd α β).contDiffAt (hU₂.mem_nhds hΨA_mem)).differentiableAt (by norm_num)
    rw [pderiv4_comp_vec4 hd_gB ((hΨB_cd.contDiffAt (hS.mem_nhds hp)).differentiableAt (by norm_num)) 0,
      pderiv4_comp_vec4 hd_gA ((hΨA_cd.contDiffAt (hS.mem_nhds hp)).differentiableAt (by norm_num)) 0,
      hΨ_p]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [jacobianMat4, h1_on_H p hp hp0 μ]
  have hg_p2_diff : ∀ α β : Fin 4,
      pderiv4 0 (pderiv4 0 (fun w => g₂ (Ψ_B w) α β)) p -
        pderiv4 0 (pderiv4 0 (fun w => g₂ (Ψ_A w) α β)) p =
        ∑ μ : Fin 4, pderiv4 μ (fun z => g₂ z α β) (Ψ_A p) * Δ₂ p μ := by
    intro α β
    have hexp_g2 : ∀ (Ψ : Vec4 → Vec4), ContDiffOn ℝ 3 Ψ S → MapsTo Ψ S U₂ →
        pderiv4 0 (pderiv4 0 (fun w => g₂ (Ψ w) α β)) p =
          ∑ μ : Fin 4,
            ((∑ ν : Fin 4, pderiv4 ν (pderiv4 μ (fun z => g₂ z α β)) (Ψ p) *
                pderiv4 0 (fun u => Ψ u ν) p) * pderiv4 0 (fun u => Ψ u μ) p +
              pderiv4 μ (fun z => g₂ z α β) (Ψ p) *
                pderiv4 0 (pderiv4 0 (fun u => Ψ u μ)) p) := by
      intro Ψ hΨ hmaps
      have hev : pderiv4 0 (fun w => g₂ (Ψ w) α β) =ᶠ[𝓝 p]
          fun w => ∑ μ : Fin 4, pderiv4 μ (fun z => g₂ z α β) (Ψ w) *
            pderiv4 0 (fun u => Ψ u μ) w := by
        filter_upwards [hS.mem_nhds hp] with w hw
        have hd_g : DifferentiableAt ℝ (fun z => g₂ z α β) (Ψ w) :=
          ((hg₂_cd α β).contDiffAt (hU₂.mem_nhds (hmaps hw))).differentiableAt (by norm_num)
        have hd_Ψ : DifferentiableAt ℝ Ψ w :=
          (hΨ.contDiffAt (hS.mem_nhds hw)).differentiableAt (by norm_num)
        simpa [jacobianMat4] using pderiv4_comp_vec4 hd_g hd_Ψ 0
      have hd_pg : ∀ μ : Fin 4, DifferentiableAt ℝ (pderiv4 μ (fun z => g₂ z α β)) (Ψ p) :=
        fun μ => ((contDiffOn_pderiv4_of_open 1 μ hU₂ (hg₂_cd α β)).contDiffAt
          (hU₂.mem_nhds (hmaps hp))).differentiableAt one_ne_zero
      have hd_Ψp : DifferentiableAt ℝ Ψ p :=
        (hΨ.contDiffAt (hS.mem_nhds hp)).differentiableAt (by norm_num)
      have hd_pΨ : ∀ μ : Fin 4, DifferentiableAt ℝ (pderiv4 0 (fun u => Ψ u μ)) p := fun μ =>
        ((contDiffOn_pderiv4_of_open 2 0 hS
          ((coordCLM4 μ).contDiff.comp_contDiffOn hΨ)).contDiffAt
          (hS.mem_nhds hp)).differentiableAt (by norm_num)
      rw [pderiv4_eq_of_eventuallyEq hev 0,
        pderiv4_sum Finset.univ
          (f := fun μ w => pderiv4 μ (fun z => g₂ z α β) (Ψ w) * pderiv4 0 (fun u => Ψ u μ) w)
          (fun μ _ => ((hd_pg μ).comp p hd_Ψp).mul (hd_pΨ μ)) 0]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pderiv4_mul (f₁ := fun w => pderiv4 μ (fun z => g₂ z α β) (Ψ w))
          (f₂ := pderiv4 0 (fun u => Ψ u μ)) ((hd_pg μ).comp p hd_Ψp) (hd_pΨ μ) 0,
        pderiv4_comp_vec4 (hd_pg μ) hd_Ψp 0]
      rfl
    rw [hexp_g2 Ψ_B hΨB_cd hΨB_maps, hexp_g2 Ψ_A hΨA_cd hΨA_maps, hΨ_p, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [h1_on_H p hp hp0, Δ₂]
    ring
  have hpΨ_c2 : ∀ (Ψ : Vec4 → Vec4), (∀ α : Fin 4, ContDiffOn ℝ 3 (fun w => Ψ w α) S) →
      ∀ k α : Fin 4, ContDiffOn ℝ 2 (pderiv4 k (fun w => Ψ w α)) S :=
    fun _ hΨ k α => contDiffOn_pderiv4_of_open 2 k hS (hΨ α)
  have hterm_cd1 : ∀ (Ψ : Vec4 → Vec4), ContDiffOn ℝ 3 Ψ S → MapsTo Ψ S U₂ →
      (∀ α : Fin 4, ContDiffOn ℝ 3 (fun w => Ψ w α) S) →
      ∀ i j α β : Fin 4,
        DifferentiableAt ℝ (fun w =>
          g₂ (Ψ w) α β * pderiv4 i (fun z => Ψ z α) w * pderiv4 j (fun z => Ψ z β) w) p :=
    fun Ψ hΨ hm hΨ3 i j α β =>
      ((((hg_comp_c2 Ψ hΨ hm α β).mul (hpΨ_c2 Ψ hΨ3 i α)).mul (hpΨ_c2 Ψ hΨ3 j β)).contDiffAt
        (hS.mem_nhds hp)).differentiableAt (by norm_num)
  have hp1_sum_diff : ∀ i j : Fin 4,
      pderiv4 0 (fun w => h_B w i j) p - pderiv4 0 (fun w => h_A w i j) p =
        ∑ α : Fin 4, ∑ β : Fin 4,
          g₂ (Ψ_A p) α β *
            ((pderiv4 0 (pderiv4 i (fun z => Ψ_B z α)) p -
                pderiv4 0 (pderiv4 i (fun z => Ψ_A z α)) p) * V_A j β +
              V_A i α *
                (pderiv4 0 (pderiv4 j (fun z => Ψ_B z β)) p -
                  pderiv4 0 (pderiv4 j (fun z => Ψ_A z β)) p)) := by
    intro i j
    have hB_fn : (fun w => h_B w i j) = fun w => ∑ α : Fin 4, ∑ β : Fin 4,
        g₂ (Ψ_B w) α β * pderiv4 i (fun z => Ψ_B z α) w * pderiv4 j (fun z => Ψ_B z β) w := by
      ext w; exact pullbackSym2_4_apply Ψ_B g₂ w i j
    have hA_fn : (fun w => h_A w i j) = fun w => ∑ α : Fin 4, ∑ β : Fin 4,
        g₂ (Ψ_A w) α β * pderiv4 i (fun z => Ψ_A z α) w * pderiv4 j (fun z => Ψ_A z β) w := by
      ext w; exact pullbackSym2_4_apply Ψ_A g₂ w i j
    rw [hB_fn, hA_fn,
      pderiv4_sum Finset.univ (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        hterm_cd1 Ψ_B hΨB_cd hΨB_maps hΨB_c3 i j α β) 0,
      pderiv4_sum Finset.univ (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        hterm_cd1 Ψ_A hΨA_cd hΨA_maps hΨA_c3 i j α β) 0,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv4_sum Finset.univ (fun β _ => hterm_cd1 Ψ_B hΨB_cd hΨB_maps hΨB_c3 i j α β) 0,
      pderiv4_sum Finset.univ (fun β _ => hterm_cd1 Ψ_A hΨA_cd hΨA_maps hΨA_c3 i j α β) 0,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    exact (pderiv4_two_prod3_diff hS
      (hg_comp_c2 Ψ_B hΨB_cd hΨB_maps α β) (hpΨ_c2 Ψ_B hΨB_c3 i α) (hpΨ_c2 Ψ_B hΨB_c3 j β)
      (hg_comp_c2 Ψ_A hΨA_cd hΨA_maps α β) (hpΨ_c2 Ψ_A hΨA_c3 i α) (hpΨ_c2 Ψ_A hΨA_c3 j β)
      hp (by rw [hΨ_p]) (h1_all_on_H p hp hp0 i α) (h1_all_on_H p hp hp0 j β)
      (hg_p1_eq α β)).1
  refine ⟨h1_all_on_H p hp hp0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    dsimp [h_B, h_A]
    rw [pullbackSym2_4_apply, pullbackSym2_4_apply, hΨ_p]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [h1_all_on_H p hp hp0 i α, h1_all_on_H p hp hp0 j β]
  · intro i j hi hj
    apply sub_eq_zero.mp
    rw [hp1_sum_diff i j]
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
    rw [h0k_p i hi α, h0k_p j hj β]; ring
  · rw [hp1_sum_diff 0 0]
    have hsw : (∑ α : Fin 4, ∑ β : Fin 4, g₂ (Ψ_A p) α β * (V_A 0 α * Δ₂ p β)) =
        ∑ α : Fin 4, ∑ β : Fin 4, g₂ (Ψ_A p) α β * (Δ₂ p α * V_A 0 β) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hsym_p.apply β α]; ring
    calc (∑ α : Fin 4, ∑ β : Fin 4, g₂ (Ψ_A p) α β *
            ((Δ₂ p α) * V_A 0 β + V_A 0 α * (Δ₂ p β)))
        = (∑ α : Fin 4, ∑ β : Fin 4, g₂ (Ψ_A p) α β * (Δ₂ p α * V_A 0 β)) +
          (∑ α : Fin 4, ∑ β : Fin 4, g₂ (Ψ_A p) α β * (V_A 0 α * Δ₂ p β)) := by
          simp only [mul_add, Finset.sum_add_distrib]
      _ = 2 * bilinForm4 (g₂ (Ψ_A p)) (Δ₂ p) (V_A 0) := by
          rw [hsw]; unfold bilinForm4
          simp only [two_mul, mul_assoc]
  · intro j hj
    rw [hp1_sum_diff 0 j]
    unfold bilinForm4
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [h0k_p j hj β, sub_self, mul_zero, add_zero]
    dsimp [Δ₂]; ring
  · intro i j hi hj
    have hterm_p1_diff : ∀ (Ψ : Vec4 → Vec4), ContDiffOn ℝ 3 Ψ S → MapsTo Ψ S U₂ →
        (∀ α : Fin 4, ContDiffOn ℝ 3 (fun w => Ψ w α) S) →
        ∀ α β : Fin 4,
          DifferentiableAt ℝ (pderiv4 0 (fun w =>
            g₂ (Ψ w) α β * pderiv4 i (fun z => Ψ z α) w * pderiv4 j (fun z => Ψ z β) w)) p :=
      fun Ψ hΨ hm hΨ3 α β =>
        ((contDiffOn_pderiv4_of_open 1 0 hS
          (((hg_comp_c2 Ψ hΨ hm α β).mul (hpΨ_c2 Ψ hΨ3 i α)).mul (hpΨ_c2 Ψ hΨ3 j β))).contDiffAt
          (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hsum_p2 : ∀ (Ψ : Vec4 → Vec4), ContDiffOn ℝ 3 Ψ S → MapsTo Ψ S U₂ →
        (∀ α : Fin 4, ContDiffOn ℝ 3 (fun w => Ψ w α) S) →
        pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ g₂ w i j)) p =
          ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 0 (pderiv4 0 (fun w =>
              g₂ (Ψ w) α β * pderiv4 i (fun z => Ψ z α) w * pderiv4 j (fun z => Ψ z β) w)) p := by
      intro Ψ hΨ hm hΨ3
      have hev1 : pderiv4 0 (fun w => pullbackSym2_4 Ψ g₂ w i j) =ᶠ[𝓝 p]
          fun u => ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 0 (fun w =>
              g₂ (Ψ w) α β * pderiv4 i (fun z => Ψ z α) w * pderiv4 j (fun z => Ψ z β) w) u := by
        filter_upwards [hS.mem_nhds hp] with u hu
        have hfn : (fun w => pullbackSym2_4 Ψ g₂ w i j) = fun w => ∑ α : Fin 4, ∑ β : Fin 4,
            g₂ (Ψ w) α β * pderiv4 i (fun z => Ψ z α) w * pderiv4 j (fun z => Ψ z β) w := by
          ext w; exact pullbackSym2_4_apply Ψ g₂ w i j
        have ht_u : ∀ α β : Fin 4,
            DifferentiableAt ℝ (fun w =>
              g₂ (Ψ w) α β * pderiv4 i (fun z => Ψ z α) w * pderiv4 j (fun z => Ψ z β) w) u :=
          fun α β =>
            ((((hg_comp_c2 Ψ hΨ hm α β).mul (hpΨ_c2 Ψ hΨ3 i α)).mul (hpΨ_c2 Ψ hΨ3 j β)).contDiffAt
              (hS.mem_nhds hu)).differentiableAt (by norm_num)
        rw [hfn, pderiv4_sum Finset.univ (fun α _ => DifferentiableAt.fun_sum fun β _ => ht_u α β) 0]
        refine Finset.sum_congr rfl fun α _ => ?_
        exact pderiv4_sum Finset.univ (fun β _ => ht_u α β) 0
      rw [pderiv4_eq_of_eventuallyEq hev1 0,
        pderiv4_sum Finset.univ
          (fun α _ => DifferentiableAt.fun_sum fun β _ => hterm_p1_diff Ψ hΨ hm hΨ3 α β) 0]
      refine Finset.sum_congr rfl fun α _ => ?_
      exact pderiv4_sum Finset.univ (fun β _ => hterm_p1_diff Ψ hΨ hm hΨ3 α β) 0
    dsimp only [h_B, h_A]
    rw [hsum_p2 Ψ_B hΨB_cd hΨB_maps hΨB_c3, hsum_p2 Ψ_A hΨA_cd hΨA_maps hΨA_c3,
      ← Finset.sum_sub_distrib]
    trans (∑ α : Fin 4, ∑ β : Fin 4,
        ((∑ μ : Fin 4, pderiv4 μ (fun z => g₂ z α β) (Ψ_A p) * Δ₂ p μ) * V_A i α * V_A j β +
          g₂ (Ψ_A p) α β *
            (pderiv4 i (fun w => Δ₂ w α) p * V_A j β +
             V_A i α * pderiv4 j (fun w => Δ₂ w β) p)))
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h2 := (pderiv4_two_prod3_diff hS
        (hg_comp_c2 Ψ_B hΨB_cd hΨB_maps α β) (hpΨ_c2 Ψ_B hΨB_c3 i α) (hpΨ_c2 Ψ_B hΨB_c3 j β)
        (hg_comp_c2 Ψ_A hΨA_cd hΨA_maps α β) (hpΨ_c2 Ψ_A hΨA_c3 i α) (hpΨ_c2 Ψ_A hΨA_c3 j β)
        hp (by rw [hΨ_p]) (h1_all_on_H p hp hp0 i α) (h1_all_on_H p hp hp0 j β)
        (hg_p1_eq α β)).2 (h0k_p i hi α) (h0k_p j hj β)
      rw [h2, hg_p2_diff α β, h00k_p i hi α, h00k_p j hj β]
    · simp only [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      trans (∑ β : Fin 4, ∑ μ : Fin 4, ∑ α : Fin 4,
        pderiv4 μ (fun z => g₂ z α β) (Ψ_A p) * Δ₂ p μ * V_A i α * V_A j β)
      · refine Finset.sum_congr rfl fun β _ => ?_
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]

/-- Smooth `u`-independent cutoff supported in a `projH4`-ball around `q` (`q 0 = 0`). -/
private def projBump4 (q : Vec4) (r : ℝ) (w : Vec4) : ℝ :=
  Real.smoothTransition
    ((2 * r ^ 2 - ((w 1 - q 1) ^ 2 + (w 2 - q 2) ^ 2 + (w 3 - q 3) ^ 2)) / r ^ 2)

private lemma projBump4_extend {m : ℕ∞} {W : Set Vec4}
    (hW_open : IsOpen W) (hW_proj : ∀ w : Vec4, w ∈ W ↔ projH4 w ∈ W)
    {q : Vec4} (hq : q ∈ W) (hq0 : q 0 = 0) :
    ∃ χ : Vec4 → ℝ,
      ContDiff ℝ m χ ∧
      (∀ w : Vec4, χ (projH4 w) = χ w) ∧
      (∃ B : Set Vec4, IsOpen B ∧ q ∈ B ∧ B ⊆ W ∧
        (∀ w : Vec4, w ∈ B ↔ projH4 w ∈ B) ∧ (∀ w ∈ B, χ w = 1)) ∧
      (∀ {f : Vec4 → ℝ}, ContDiffOn ℝ m f W → ContDiff ℝ m (fun w => χ w * f w)) := by
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hW_open q hq
  let r : ℝ := ε / 3
  have hr_pos : 0 < r := by dsimp [r]; positivity
  let χ := projBump4 q r
  have hχ_cd : ContDiff ℝ m χ := by
    refine (Real.smoothTransition.contDiff (n := m)).comp ?_
    have hc1 : ContDiff ℝ m (coordCLM4 1) := (coordCLM4 1).contDiff
    have hc2 : ContDiff ℝ m (coordCLM4 2) := (coordCLM4 2).contDiff
    have hc3 : ContDiff ℝ m (coordCLM4 3) := (coordCLM4 3).contDiff
    exact (((contDiff_const (c := 2 * r ^ 2)).sub
      ((((hc1.sub (contDiff_const (c := q 1))).pow 2).add
        ((hc2.sub (contDiff_const (c := q 2))).pow 2)).add
        ((hc3.sub (contDiff_const (c := q 3))).pow 2))).div_const (r ^ 2))
  have hχ_proj : ∀ w : Vec4, χ (projH4 w) = χ w := fun w => by
    simp [χ, projBump4]
  have hnorm_sq : ∀ w : Vec4,
      ‖projH4 w - q‖ ^ 2 = (w 1 - q 1) ^ 2 + (w 2 - q 2) ^ 2 + (w 3 - q 3) ^ 2 := by
    intro w
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, projH4_zero, hq0, add_assoc]
  let B : Set Vec4 := {w : Vec4 | ‖projH4 w - q‖ < r}
  have hB_open : IsOpen B :=
    isOpen_lt ((projH4CLM.continuous.sub continuous_const).norm) continuous_const
  have hq_B : q ∈ B := by
    show ‖projH4 q - q‖ < r
    rw [projH4_eq_self hq0, sub_self, norm_zero]; exact hr_pos
  have hB_sub : B ⊆ W := by
    intro w hw
    rw [hW_proj]
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hlt : ‖projH4 w - q‖ < r := hw
    dsimp [r] at hlt; linarith
  have hB_proj : ∀ w : Vec4, w ∈ B ↔ projH4 w ∈ B := fun w => by
    simp [B, projH4_idem]
  have hχ_one : ∀ w ∈ B, χ w = 1 := by
    intro w hw
    have hlt : ‖projH4 w - q‖ < r := hw
    have hsq : ‖projH4 w - q‖ ^ 2 < r ^ 2 := by
      nlinarith [norm_nonneg (projH4 w - q), hr_pos]
    dsimp [χ, projBump4]
    rw [← hnorm_sq w]
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (sq_pos_of_pos hr_pos)]
    linarith
  refine ⟨χ, hχ_cd, hχ_proj, ⟨B, hB_open, hq_B, hB_sub, hB_proj, hχ_one⟩, ?_⟩
  intro f hf
  let U_out : Set Vec4 := {w : Vec4 | (2 : ℝ) * r ^ 2 < ‖projH4 w - q‖ ^ 2}
  have hU_out_open : IsOpen U_out :=
    isOpen_lt continuous_const (((projH4CLM.continuous.sub continuous_const).norm).pow 2)
  have hχ_zero_out : ∀ w ∈ U_out, χ w = 0 := by
    intro w hw
    have hgt : (2 : ℝ) * r ^ 2 < ‖projH4 w - q‖ ^ 2 := hw
    dsimp [χ, projBump4]
    rw [← hnorm_sq w]
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg r)
  have hcd_W : ContDiffOn ℝ m (fun w => χ w * f w) W :=
    hχ_cd.contDiffOn.mul hf
  have hcd_out : ContDiffOn ℝ m (fun w => χ w * f w) U_out :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun w hw => by simp [hχ_zero_out w hw]
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ W
  · exact hcd_W.contDiffAt (hW_open.mem_nhds hx)
  · have hx_out : x ∈ U_out := by
      have hnp : projH4 x ∉ W := fun hp => hx ((hW_proj x).mpr hp)
      have hge : ε ≤ ‖projH4 x - q‖ := by
        by_contra hlt
        have hlt' : ‖projH4 x - q‖ < ε := not_le.mp hlt
        exact hnp (hball (by rwa [Metric.mem_ball, dist_eq_norm]))
      show (2 : ℝ) * r ^ 2 < ‖projH4 x - q‖ ^ 2
      have h3r : 3 * r ≤ ‖projH4 x - q‖ := by dsimp [r]; linarith
      nlinarith [hr_pos]
    exact hcd_out.contDiffAt (hU_out_open.mem_nhds hx_out)

private def matApply4 (M : Matrix (Fin 4) (Fin 4) ℝ) (u : Vec4) : Vec4 :=
  WithLp.toLp 2 fun α => ∑ m : Fin 4, M α m * u m

@[simp] private lemma matApply4_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (u : Vec4) (α : Fin 4) :
    matApply4 M u α = ∑ m : Fin 4, M α m * u m := rfl

private lemma matApply4_linear (M : Matrix (Fin 4) (Fin 4) ℝ) (c₁ c₂ : ℝ) (u₁ u₂ : Vec4) :
    matApply4 M (c₁ • u₁ + c₂ • u₂) = c₁ • matApply4 M u₁ + c₂ • matApply4 M u₂ := by
  ext α
  simp only [matApply4_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => by ring

private lemma bilinForm4_pullbackSym2_4 (f : Vec4 → Vec4) (g : Sym2Field4) (y u v : Vec4) :
    bilinForm4 (pullbackSym2_4 f g y) u v =
      bilinForm4 (g (f y)) (matApply4 (jacobianMat4 f y) u) (matApply4 (jacobianMat4 f y) v) := by
  unfold bilinForm4
  simp only [pullbackSym2_4_apply, matApply4_apply]
  change (∑ i : Fin 4, ∑ j : Fin 4,
      (∑ α : Fin 4, ∑ β : Fin 4,
        g (f y) α β * jacobianMat4 f y α i * jacobianMat4 f y β j) * u i * v j) =
    ∑ α : Fin 4, ∑ β : Fin 4,
      g (f y) α β * (∑ i : Fin 4, jacobianMat4 f y α i * u i) *
        (∑ j : Fin 4, jacobianMat4 f y β j * v j)
  trans (∑ i : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ j : Fin 4,
      g (f y) α β * (jacobianMat4 f y α i * u i) * (jacobianMat4 f y β j * v j))
  · refine Finset.sum_congr rfl fun i _ => ?_
    trans (∑ j : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        g (f y) α β * (jacobianMat4 f y α i * u i) * (jacobianMat4 f y β j * v j))
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]

/-- Unified Stage-0/1/2 compatibility theorem for the zero-initial cubic collar jet `J₀` under any
involutive diffeomorphism `(T, T_K)` preserving `u = z 0` and `v = z 1`. -/
private theorem doubleNullCubicCollarJet4_involution_compat
    {v_lo v_hi v₀ κ : ℝ}
    {U₁ U₂ : Set Vec4} {g₁ g₂ : Sym2Field4} {Φ₀₁ Φ₀₂ : Vec4 → Vec4}
    (hS₁ : OutgoingNullSliceData4 v_lo v_hi v₀ κ U₁ g₁ Φ₀₁)
    (hS₂ : OutgoingNullSliceData4 v_lo v_hi v₀ κ U₂ g₂ Φ₀₂)
    {W U_T_src U_T_tgt : Set Vec4} {T T_K : Vec4 → Vec4}
    (hW_open : IsOpen W) (hW_sub : W ⊆ cylH4 v_lo v_hi)
    (hW_proj : ∀ w : Vec4, w ∈ W ↔ projH4 w ∈ W)
    (hW_ray : ∀ z ∈ W, ∀ s ∈ Icc (0 : ℝ) 1, rayToZ4 v₀ s z ∈ W)
    (hT_maps_W : MapsTo T W W) (hT_inv : ∀ w ∈ W, T (T w) = w)
    (hUT_src : IsOpen U_T_src) (hW_UT : W ⊆ U_T_src)
    (hT_src_cd : ContDiffOn ℝ 3 T U_T_src)
    (hT_coord0 : ∀ z : Vec4, (T z) 0 = z 0)
    (hT_coord1 : ∀ z : Vec4, (T z) 1 = z 1)
    (hT_shift0 : ∀ z : Vec4, ∀ t : ℝ, T (z + t • basisVec4 0) = T z + t • basisVec4 0)
    (hT_shift1 : ∀ z : Vec4, ∀ t : ℝ, T (z + t • basisVec4 1) = T z + t • basisVec4 1)
    (hJT_indep0 : ∀ z ∈ U_T_src, ∀ t : ℝ, z + t • basisVec4 0 ∈ U_T_src →
      jacobianMat4 T (z + t • basisVec4 0) = jacobianMat4 T z)
    (hUT_tgt : IsOpen U_T_tgt)
    (hTK_cd : ContDiffOn ℝ 3 T_K U_T_tgt) (hTK_maps : MapsTo T_K U_T_tgt U₂)
    (hΦ₀_UT : MapsTo Φ₀₁ W U_T_tgt)
    (hTK_g : ∀ y ∈ U_T_tgt, pullbackSym2_4 T_K g₂ y = g₁ y)
    (hΦ₀_intertwine : ∀ w ∈ W, T_K (Φ₀₁ w) = Φ₀₂ (T w))
    {J' : DoubleNullJetData4}
    (hJ'_cd3 :
      ContDiffOn ℝ 3 J'.Ω₀ W ∧ ContDiffOn ℝ 3 J'.g22 W ∧
      ContDiffOn ℝ 3 J'.g23 W ∧ ContDiffOn ℝ 3 J'.g33 W ∧
      ContDiffOn ℝ 3 J'.b12 W ∧ ContDiffOn ℝ 3 J'.b13 W ∧
      ContDiffOn ℝ 3 J'.k22 W ∧ ContDiffOn ℝ 3 J'.k23 W ∧ ContDiffOn ℝ 3 J'.k33 W ∧
      ContDiffOn ℝ 3 J'.w1 W ∧ ContDiffOn ℝ 3 J'.b22 W ∧ ContDiffOn ℝ 3 J'.b23 W ∧
      ContDiffOn ℝ 3 J'.h22 W ∧ ContDiffOn ℝ 3 J'.h23 W ∧ ContDiffOn ℝ 3 J'.h33 W ∧
      ContDiffOn ℝ 3 J'.w2 W)
    (hJ'_zero3 : (∀ u, J'.b32 u = 0) ∧ (∀ u, J'.b33 u = 0) ∧ (∀ u, J'.tau3 u = 0))
    (hJ'_proj : JetDataProjInvOn4 W J')
    (hJ'_Ω_pos : ∀ w ∈ W, 0 < J'.Ω₀ w)
    (hJ'_w1 : ∀ w ∈ W, J'.w1 w =
      (doubleNullCubicCollarJet4 (r := 0) hS₂ (w1_init := fun _ => 0)
        contDiffOn_const (fun _ => 0)).w1 (T w))
    (hJ'_pb : ∀ w ∈ W,
      pullbackSym2_4 T
        (jetDoubleNullMetric4
          (doubleNullCubicCollarJet4 (r := 0) hS₂ (w1_init := fun _ => 0)
            contDiffOn_const (fun _ => 0))) w =
        jetDoubleNullMetric4 J' w) :
    let J₁₀ := doubleNullCubicCollarJet4 (r := 0) hS₁ (w1_init := fun _ => 0)
      contDiffOn_const (fun _ => 0)
    ∀ w ∈ W,
      J₁₀.Ω₀ w = J'.Ω₀ w ∧
      J₁₀.g22 w = J'.g22 w ∧ J₁₀.g23 w = J'.g23 w ∧ J₁₀.g33 w = J'.g33 w ∧
      J₁₀.b12 w = J'.b12 w ∧ J₁₀.b13 w = J'.b13 w ∧
      J₁₀.k22 w = J'.k22 w ∧ J₁₀.k23 w = J'.k23 w ∧ J₁₀.k33 w = J'.k33 w ∧
      J₁₀.h22 w = J'.h22 w ∧ J₁₀.h23 w = J'.h23 w ∧ J₁₀.h33 w = J'.h33 w := by
  intro J₁₀
  let hzero_cd11 : ContDiffOn ℝ (((0 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun _ : Vec4 => (0 : ℝ)) (cylH4 v_lo v_hi) := contDiffOn_const
  let hzero_cd4 : ContDiffOn ℝ (((0 + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun _ : Vec4 => (0 : ℝ)) (cylH4 v_lo v_hi) := contDiffOn_const
  let Φ₁_map := doubleNullCubicCollarPhi4 (r := 0) hS₁ hzero_cd11 (fun _ => 0)
  let Φ₂_map := doubleNullCubicCollarPhi4 (r := 0) hS₂ hzero_cd11 (fun _ => 0)
  let J₂₀ := doubleNullCubicCollarJet4 (r := 0) hS₂ hzero_cd11 (fun _ => 0)
  obtain ⟨hΦ₁_cd4, hJ₁₀_cd4, hJ₁₀_proj⟩ :=
    contDiffOn_doubleNullCubicCollar4 hS₁ hzero_cd11 hzero_cd4
  obtain ⟨hΦ₂_cd4, hJ₂₀_cd4, _⟩ :=
    contDiffOn_doubleNullCubicCollar4 hS₂ hzero_cd11 hzero_cd4
  have hJ₁₀_cd3 : JetDataContDiffOn4 3 v_lo v_hi J₁₀ := hJ₁₀_cd4.of_le (by omega)
  have hJ₂₀_cd3 : JetDataContDiffOn4 3 v_lo v_hi J₂₀ := hJ₂₀_cd4.of_le (by omega)
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hΦ₁_on_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → Φ₁_map p = Φ₀₁ p :=
    fun p hp hp0 => (doubleNullCubicCollar_osculation_at hS₁ hzero_cd11 hzero_cd4 hp hp0).1
  have hΦ₂_on_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → Φ₂_map p = Φ₀₂ p :=
    fun p hp hp0 => (doubleNullCubicCollar_osculation_at hS₂ hzero_cd11 hzero_cd4 hp hp0).1
  -- Open neighborhood `S ⊆ W` containing `{p ∈ W | p 0 = 0}` on which `Ψ_B` and `Ψ_A` map into `U₂`:
  let S₁_open := {w ∈ W | Φ₁_map w ∈ U_T_tgt}
  have hS₁_isOpen : IsOpen S₁_open :=
    isOpen_inter_preimage_of_continuousOn hW_open hUT_tgt
      (hΦ₁_cd4.continuousOn.mono hW_sub)
  let S₂_open := {w ∈ W | Φ₂_map (T w) ∈ U₂}
  have hS₂_isOpen : IsOpen S₂_open :=
    isOpen_inter_preimage_of_continuousOn hW_open hS₂.isOpen_UK
      (hΦ₂_cd4.continuousOn.comp (hT_src_cd.continuousOn.mono hW_UT)
        fun _ hw => hW_sub (hT_maps_W hw))
  let S := S₁_open ∩ S₂_open
  have hS_open : IsOpen S := hS₁_isOpen.inter hS₂_isOpen
  have hH_in_S : ∀ p ∈ W, p 0 = 0 → p ∈ S := fun p hp hp0 => by
    have hTp : T p ∈ W := hT_maps_W hp
    have hTp0 : (T p) 0 = 0 := by rw [hT_coord0, hp0]
    exact ⟨⟨hp, by rw [hΦ₁_on_H p (hW_sub hp) hp0]; exact hΦ₀_UT hp⟩,
      ⟨hp, by rw [hΦ₂_on_H (T p) (hW_sub hTp) hTp0]; exact hS₂.Φ₀_maps (hW_sub hTp)⟩⟩
  let Ψ_B : Vec4 → Vec4 := T_K ∘ Φ₁_map
  let Ψ_A : Vec4 → Vec4 := Φ₂_map ∘ T
  have hΨB_cd3 : ContDiffOn ℝ 3 Ψ_B S :=
    hTK_cd.comp ((hΦ₁_cd4.of_le (by norm_num)).mono fun _ hw => hW_sub hw.1.1)
      fun _ hw => hw.1.2
  have hΨA_cd3 : ContDiffOn ℝ 3 Ψ_A S :=
    (hΦ₂_cd4.of_le (by norm_num)).comp (hT_src_cd.mono fun _ hw => hW_UT hw.1.1)
      fun _ hw => hW_sub (hT_maps_W hw.1.1)
  have hΨB_maps : MapsTo Ψ_B S U₂ := fun _ hw => hTK_maps hw.1.2
  have hΨA_maps : MapsTo Ψ_A S U₂ := fun _ hw => hw.2.2
  have hΨ_on_H : ∀ p ∈ S, p 0 = 0 → Ψ_B p = Ψ_A p := fun p hp hp0 => by
    have hTp : T p ∈ W := hT_maps_W hp.1.1
    have hTp0 : (T p) 0 = 0 := by rw [hT_coord0, hp0]
    dsimp [Ψ_B, Ψ_A]
    rw [hΦ₁_on_H p (hW_sub hp.1.1) hp0, hΦ₂_on_H (T p) (hW_sub hTp) hTp0,
      hΦ₀_intertwine p hp.1.1]
  -- Helper: column `k` (`k = 2` or `k = 3`) of `jacobianMat4 T y` vanishes in rows `0` and `1`:
  have hJT_row01 : ∀ y ∈ U_T_src, ∀ k : Fin 4, (k = 2 ∨ k = 3) →
      jacobianMat4 T y 0 k = 0 ∧ jacobianMat4 T y 1 k = 0 := by
    intro y _ k hk
    have h0_fn : (fun z : Vec4 => (T z) 0) = fun z => z 0 := funext hT_coord0
    have h1_fn : (fun z : Vec4 => (T z) 1) = fun z => z 1 := funext hT_coord1
    dsimp [jacobianMat4]
    rw [h0_fn, h1_fn]
    rcases hk with rfl | rfl <;> simp [pderiv4_coord]
  -- Verify `∂₀ Ψ_B = ∂₀ Ψ_A` on `{q ∈ S | q 0 = 0}` via `eq_nullSlicePhi1_of_null_and_pairings`:
  have h1_on_H : ∀ q ∈ S, q 0 = 0 → ∀ α : Fin 4,
      pderiv4 0 (fun w => Ψ_B w α) q = pderiv4 0 (fun w => Ψ_A w α) q := by
    intro q hq hq0
    have hqW : q ∈ W := hq.1.1
    have hq_cyl : q ∈ cylH4 v_lo v_hi := hW_sub hqW
    have hTqW : T q ∈ W := hT_maps_W hqW
    have hTq_cyl : T q ∈ cylH4 v_lo v_hi := hW_sub hTqW
    have hTq0 : (T q) 0 = 0 := by rw [hT_coord0, hq0]
    have hpTq : projH4 (T q) = T q := projH4_eq_self hTq0
    have hpq : projH4 q = q := projH4_eq_self hq0
    have hΦ₁q : Φ₁_map q = Φ₀₁ q := hΦ₁_on_H q hq_cyl hq0
    have hΦ₀₁q_UT : Φ₀₁ q ∈ U_T_tgt := hΦ₀_UT hqW
    -- `∂₀ Ψ_A(q) = nullSlicePhi1 g₂ Φ₀₂ (collarOmega0 v₀ κ) (T q)`:
    have hd_Φ₂_Tq : DifferentiableAt ℝ Φ₂_map (T q) :=
      ((hΦ₂_cd4.of_le (by norm_num)).contDiffAt (hopen_cyl.mem_nhds hTq_cyl)).differentiableAt
        one_ne_zero
    have hd_T_q : DifferentiableAt ℝ T q :=
      ((hT_src_cd.of_le (by norm_num)).contDiffAt (hUT_src.mem_nhds (hW_UT hqW))).differentiableAt
        one_ne_zero
    have hp0_ΨA : ∀ α : Fin 4,
        pderiv4 0 (fun w => Ψ_A w α) q =
          nullSlicePhi1 g₂ Φ₀₂ (collarOmega0 v₀ κ) (T q) α := fun α => by
      have hd_α : DifferentiableAt ℝ (fun y => Φ₂_map y α) (T q) :=
        ((coordCLM4 α).contDiff.differentiable one_ne_zero _).comp (T q) hd_Φ₂_Tq
      dsimp [Ψ_A]
      rw [pderiv4_comp_shift (hT_shift0 q) hd_α hd_T_q]
      exact (doubleNullCubicCollar_osculation_at hS₂ hzero_cd11 hzero_cd4 hTq_cyl hTq0).2.1 α
    -- `∂₀ Ψ_B(q) = matApply4 (jacobianMat4 T_K (Φ₀₁ q)) (nullSlicePhi1 g₁ Φ₀₁ (collarOmega0 v₀ κ) q)`:
    have hd_TK : DifferentiableAt ℝ T_K (Φ₀₁ q) :=
      ((hTK_cd.of_le (by norm_num)).contDiffAt (hUT_tgt.mem_nhds hΦ₀₁q_UT)).differentiableAt
        one_ne_zero
    have hd_Φ₁_q : DifferentiableAt ℝ Φ₁_map q :=
      ((hΦ₁_cd4.of_le (by norm_num)).contDiffAt (hopen_cyl.mem_nhds hq_cyl)).differentiableAt
        one_ne_zero
    let Φ₁₁ := nullSlicePhi1 g₁ Φ₀₁ (collarOmega0 v₀ κ) q
    let Z := matApply4 (jacobianMat4 T_K (Φ₀₁ q)) Φ₁₁
    have hp0_ΨB : ∀ α : Fin 4, pderiv4 0 (fun w => Ψ_B w α) q = Z α := fun α => by
      have hd_TK_α : DifferentiableAt ℝ (fun y => T_K y α) (Φ₁_map q) := by
        rw [hΦ₁q]
        exact ((coordCLM4 α).contDiff.differentiable one_ne_zero _).comp (Φ₀₁ q) hd_TK
      dsimp [Ψ_B, Z, matApply4]
      rw [pderiv4_comp_vec4 hd_TK_α hd_Φ₁_q 0, hΦ₁q]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [jacobianMat4]
      rw [(doubleNullCubicCollar_osculation_at hS₁ hzero_cd11 hzero_cd4 hq_cyl hq0).2.1 m]
    -- Relate `sliceTangentVec4 Φ₀₂ k (T q)` (`k = 1, 2, 3`) to `matApply4 (jacobianMat4 T_K (Φ₀₁ q))`:
    have hev_Φ₀₂ : (fun y => T_K (Φ₀₁ (T y))) =ᶠ[𝓝 (T q)] Φ₀₂ := by
      filter_upwards [hW_open.mem_nhds hTqW] with y hy
      rw [hΦ₀_intertwine (T y) (hT_maps_W hy), hT_inv y hy]
    have hd_T_Tq : DifferentiableAt ℝ T (T q) :=
      ((hT_src_cd.of_le (by norm_num)).contDiffAt
        (hUT_src.mem_nhds (hW_UT hTqW))).differentiableAt one_ne_zero
    have hd_Φ₀₁_q : DifferentiableAt ℝ Φ₀₁ q :=
      ((hS₁.Φ₀_cd 1).contDiffAt (hopen_cyl.mem_nhds hq_cyl)).differentiableAt one_ne_zero
    have hd_Φ₀₂_Tq : DifferentiableAt ℝ Φ₀₂ (T q) :=
      ((hS₂.Φ₀_cd 1).contDiffAt (hopen_cyl.mem_nhds hTq_cyl)).differentiableAt one_ne_zero
    have hV2_1 : sliceTangentVec4 Φ₀₂ 1 (T q) =
        matApply4 (jacobianMat4 T_K (Φ₀₁ q)) (sliceTangentVec4 Φ₀₁ 1 q) := by
      ext α
      have hev_α : (fun y => T_K (Φ₀₁ (T y)) α) =ᶠ[𝓝 (T q)] (fun y => Φ₀₂ y α) :=
        hev_Φ₀₂.mono fun y hy => congr_fun (congr_arg WithLp.ofLp hy) α
      have hd_TK_α : DifferentiableAt ℝ (fun y => T_K y α) (Φ₀₁ (T (T q))) := by
        rw [hT_inv q hqW]
        exact ((coordCLM4 α).contDiff.differentiable one_ne_zero _).comp (Φ₀₁ q) hd_TK
      have hd_comp1 : DifferentiableAt ℝ (fun z => T_K (Φ₀₁ z) α) (T (T q)) := by
        refine hd_TK_α.comp (T (T q)) ?_
        rw [hT_inv q hqW]; exact hd_Φ₀₁_q
      change pderiv4 1 (fun y => Φ₀₂ y α) (projH4 (T q)) = _
      rw [hpTq, ← pderiv4_eq_of_eventuallyEq hev_α 1,
        pderiv4_comp_shift (hT_shift1 (T q)) hd_comp1 hd_T_Tq]
      rw [hT_inv q hqW]
      have hd_TK_α' : DifferentiableAt ℝ (fun y => T_K y α) (Φ₀₁ q) :=
        ((coordCLM4 α).contDiff.differentiable one_ne_zero _).comp (Φ₀₁ q) hd_TK
      rw [pderiv4_comp_vec4 hd_TK_α' hd_Φ₀₁_q 1]
      simp [matApply4, sliceTangentVec4, hpq, jacobianMat4]
    have hV2_k : ∀ k : Fin 4, (k = 2 ∨ k = 3) →
        sliceTangentVec4 Φ₀₂ k (T q) =
          matApply4 (jacobianMat4 T_K (Φ₀₁ q))
            (jacobianMat4 T (T q) 2 k • sliceTangentVec4 Φ₀₁ 2 q +
             jacobianMat4 T (T q) 3 k • sliceTangentVec4 Φ₀₁ 3 q) := by
      intro k hk
      ext α
      have hev_α : (fun y => T_K (Φ₀₁ (T y)) α) =ᶠ[𝓝 (T q)] (fun y => Φ₀₂ y α) :=
        hev_Φ₀₂.mono fun y hy => congr_fun (congr_arg WithLp.ofLp hy) α
      have hd_Φ₀₁T : DifferentiableAt ℝ (Φ₀₁ ∘ T) (T q) := by
        refine DifferentiableAt.comp (T q) ?_ hd_T_Tq
        rw [hT_inv q hqW]; exact hd_Φ₀₁_q
      have hd_TK_α : DifferentiableAt ℝ (fun y => T_K y α) ((Φ₀₁ ∘ T) (T q)) := by
        dsimp only [Function.comp_apply]; rw [hT_inv q hqW]
        exact ((coordCLM4 α).contDiff.differentiable one_ne_zero _).comp (Φ₀₁ q) hd_TK
      change pderiv4 k (fun y => Φ₀₂ y α) (projH4 (T q)) = _
      rw [hpTq, ← pderiv4_eq_of_eventuallyEq hev_α k]
      change pderiv4 k (fun y => T_K ((Φ₀₁ ∘ T) y) α) (T q) = _
      rw [pderiv4_comp_vec4 hd_TK_α hd_Φ₀₁T k]
      dsimp only [Function.comp_apply]; rw [hT_inv q hqW]
      simp only [matApply4_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hd_Φ₀₁_m : DifferentiableAt ℝ (fun z => Φ₀₁ z m) (T (T q)) := by
        rw [hT_inv q hqW]
        exact ((coordCLM4 m).contDiff.differentiable one_ne_zero _).comp q hd_Φ₀₁_q
      change jacobianMat4 T_K (Φ₀₁ q) α m * pderiv4 k (fun y => Φ₀₁ (T y) m) (T q) = _
      rw [pderiv4_comp_vec4 hd_Φ₀₁_m hd_T_Tq k, hT_inv q hqW]
      obtain ⟨hr0, hr1⟩ := hJT_row01 (T q) (hW_UT hTqW) k hk
      rw [Fin.sum_univ_four, hr0, hr1]
      dsimp only [sliceTangentVec4]
      rw [hpq]
      ring
    -- Check the 4 pairings of `Z` in `(g₂, Φ₀₂)` at `T q`:
    have hpair_eq : ∀ u v : Vec4,
        slicePair4 g₂ Φ₀₂ (T q)
          (matApply4 (jacobianMat4 T_K (Φ₀₁ q)) u)
          (matApply4 (jacobianMat4 T_K (Φ₀₁ q)) v) =
        slicePair4 g₁ Φ₀₁ q u v := fun u v => by
      unfold slicePair4
      rw [hpTq, hpq, ← hΦ₀_intertwine q hqW,
        ← bilinForm4_pullbackSym2_4 T_K g₂ (Φ₀₁ q) u v, hTK_g (Φ₀₁ q) hΦ₀₁q_UT]
    have hsym₁ : (g₁ (Φ₀₁ (projH4 q))).IsSymm := by
      rw [hpq]; exact hS₁.gK_symm _ (hS₁.Φ₀_maps hq_cyl)
    have hsym₂ : (g₂ (Φ₀₂ (projH4 (T q)))).IsSymm := by
      rw [hpTq]; exact hS₂.gK_symm _ (hS₂.Φ₀_maps hTq_cyl)
    obtain ⟨hΦ00, hΦ01, hΦ02, hΦ03⟩ :=
      nullSlicePhi1_pairings hsym₁ (collarOmega0_pos v₀ κ _).ne'
        (hS₁.null_11 q hq_cyl) (hS₁.null_12 q hq_cyl) (hS₁.null_13 q hq_cyl)
        (hS₁.det0_pos q hq_cyl).ne' (hS₁.cr_pos q hq_cyl).ne'
    have hZZ : slicePair4 g₂ Φ₀₂ (T q) Z Z = 0 := by
      dsimp [Z]; rw [hpair_eq]; exact hΦ00
    have hZ1 : slicePair4 g₂ Φ₀₂ (T q) Z (sliceTangentVec4 Φ₀₂ 1 (T q)) =
        -2 * (collarOmega0 v₀ κ (projH4 (T q))) ^ 2 := by
      have hΩ_eq : collarOmega0 v₀ κ (projH4 (T q)) = collarOmega0 v₀ κ (projH4 q) := by
        rw [hpTq, hpq]; simp [collarOmega0, hT_coord1]
      rw [hV2_1]; dsimp [Z]; rw [hpair_eq, hΩ_eq]; exact hΦ01
    have hZ2 : slicePair4 g₂ Φ₀₂ (T q) Z (sliceTangentVec4 Φ₀₂ 2 (T q)) = 0 := by
      rw [hV2_k 2 (Or.inl rfl), matApply4_linear, slicePair4_add_right hsym₂,
        slicePair4_smul_right hsym₂, slicePair4_smul_right hsym₂]
      dsimp [Z]; rw [hpair_eq, hpair_eq, hΦ02, hΦ03]; ring
    have hZ3 : slicePair4 g₂ Φ₀₂ (T q) Z (sliceTangentVec4 Φ₀₂ 3 (T q)) = 0 := by
      rw [hV2_k 3 (Or.inr rfl), matApply4_linear, slicePair4_add_right hsym₂,
        slicePair4_smul_right hsym₂, slicePair4_smul_right hsym₂]
      dsimp [Z]; rw [hpair_eq, hpair_eq, hΦ02, hΦ03]; ring
    have hZ_eq := eq_nullSlicePhi1_of_null_and_pairings
      hsym₂
      (by rw [hpTq]; exact hS₂.gK_det _ (hS₂.Φ₀_maps hTq_cyl))
      (collarOmega0_pos v₀ κ _).ne'
      (hS₂.null_11 (T q) hTq_cyl) (hS₂.null_12 (T q) hTq_cyl) (hS₂.null_13 (T q) hTq_cyl)
      (hS₂.det0_pos (T q) hTq_cyl).ne' (hS₂.cr_pos (T q) hTq_cyl).ne'
      hZZ hZ1 hZ2 hZ3
    intro α
    rw [hp0_ΨB α, hp0_ΨA α, hZ_eq]
  -- Relate `0, 1, 2` `u`-derivatives of `h_B := pullbackSym2_4 Ψ_B g₂` to `M₁ := jetDoubleNullMetric4 J₁₀`
  -- and of `h_A := pullbackSym2_4 Ψ_A g₂` to `M' := jetDoubleNullMetric4 J'` at any `p ∈ W` (`p 0 = 0`):
  let h_B : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := pullbackSym2_4 Ψ_B g₂
  let h_A : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := pullbackSym2_4 Ψ_A g₂
  let M₁ : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := jetDoubleNullMetric4 J₁₀
  let M' : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := jetDoubleNullMetric4 J'
  have hB_vs_M₁ : ∀ p ∈ W, p 0 = 0 → ∀ i j : Fin 4,
      h_B p i j = M₁ p i j ∧
      pderiv4 0 (fun w => h_B w i j) p = pderiv4 0 (fun w => M₁ w i j) p ∧
      pderiv4 0 (pderiv4 0 (fun w => h_B w i j)) p =
        pderiv4 0 (pderiv4 0 (fun w => M₁ w i j)) p := by
    intro p hp hp0 i j
    have hp_S : p ∈ S := hH_in_S p hp hp0
    have hev_hB : (fun w => h_B w i j) =ᶠ[𝓝 p] (fun w => pullbackSym2_4 Φ₁_map g₁ w i j) := by
      filter_upwards [hS_open.mem_nhds hp_S] with w hw
      have hd_TK_w : DifferentiableAt ℝ T_K (Φ₁_map w) :=
        ((hTK_cd.of_le (by norm_num)).contDiffAt (hUT_tgt.mem_nhds hw.1.2)).differentiableAt
          one_ne_zero
      have hd_Φ₁_w : DifferentiableAt ℝ Φ₁_map w :=
        ((hΦ₁_cd4.of_le (by norm_num)).contDiffAt
          (hopen_cyl.mem_nhds (hW_sub hw.1.1))).differentiableAt one_ne_zero
      have hcomp := pullbackSym2_4_comp g₂ hd_TK_w hd_Φ₁_w
      have hgk := hTK_g (Φ₁_map w) hw.1.2
      have h1 : pullbackSym2_4 Φ₁_map (pullbackSym2_4 T_K g₂) w = pullbackSym2_4 Φ₁_map g₁ w := by
        unfold pullbackSym2_4 at hgk ⊢
        rw [hgk]
      exact congr_fun (congr_fun (hcomp.trans h1) i) j
    have hev1 : pderiv4 0 (fun w => h_B w i j) =ᶠ[𝓝 p]
        pderiv4 0 (fun w => pullbackSym2_4 Φ₁_map g₁ w i j) := by
      obtain ⟨O, hO_sub, hO_open, hpO⟩ := eventually_nhds_iff.mp hev_hB
      filter_upwards [hO_open.mem_nhds hpO] with u hu
      exact pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hO_open.mem_nhds hu) hO_sub) 0
    have hosc := (doubleNullCubicCollar_osculation_at hS₁ hzero_cd11 hzero_cd4 (hW_sub hp) hp0).2.2.2.2
    exact ⟨(hev_hB.eq_of_nhds).trans (hosc.1 i j),
      (pderiv4_eq_of_eventuallyEq hev_hB 0).trans (hosc.2.1 i j),
      (pderiv4_eq_of_eventuallyEq hev1 0).trans (hosc.2.2.1 i j)⟩
  have hA_vs_M' : ∀ p ∈ W, p 0 = 0 → ∀ i j : Fin 4,
      h_A p i j = M' p i j ∧
      pderiv4 0 (fun w => h_A w i j) p = pderiv4 0 (fun w => M' w i j) p ∧
      pderiv4 0 (pderiv4 0 (fun w => h_A w i j)) p =
        pderiv4 0 (pderiv4 0 (fun w => M' w i j)) p := by
    intro p hp hp0 i j
    have hp_S : p ∈ S := hH_in_S p hp hp0
    have hTp : T p ∈ W := hT_maps_W hp
    have hTp0 : (T p) 0 = 0 := by rw [hT_coord0, hp0]
    let Ω₂ := {y ∈ cylH4 v_lo v_hi | Φ₂_map y ∈ U₂}
    have hΩ₂_open : IsOpen Ω₂ :=
      isOpen_inter_preimage_of_continuousOn hopen_cyl hS₂.isOpen_UK hΦ₂_cd4.continuousOn
    have hTp_Ω₂ : T p ∈ Ω₂ := ⟨hW_sub hTp, hp_S.2.2⟩
    let H₁ := pullbackSym2_4 Φ₂_map g₂
    let H₂ := jetDoubleNullMetric4 J₂₀
    have hH₁_cd2 : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun y => H₁ y α β) Ω₂ := fun α β =>
      contDiffOn_pullbackSym2_4_nat 2 hΩ₂_open
        ((hΦ₂_cd4.of_le (by norm_num)).mono fun _ hy => hy.1)
        (fun _ hy => hy.2) (fun a b => hS₂.gK_cd 2 a b) α β
    have hH₂_cd2 : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun y => H₂ y α β) Ω₂ := fun α β =>
      ((contDiffOn_jetDoubleNullMetric4 hJ₂₀_cd3 α β).of_le (by norm_num)).mono fun _ hy => hy.1
    have hosc₂ := (doubleNullCubicCollar_osculation_at hS₂ hzero_cd11 hzero_cd4
      (hW_sub hTp) hTp0).2.2.2.2
    obtain ⟨hpb0, hpb1, hpb2⟩ := pderiv4_zero_pullback_indep0 hUT_src hΩ₂_open hT_src_cd
      hT_shift0 hJT_indep0 hH₁_cd2 hH₂_cd2 (hW_UT hp) hTp_Ω₂
      hosc₂.1 hosc₂.2.1 hosc₂.2.2.1
    have hev_hA : (fun w => h_A w i j) =ᶠ[𝓝 p] (fun w => pullbackSym2_4 T H₁ w i j) := by
      filter_upwards [hS_open.mem_nhds hp_S] with w hw
      have hd_Φ₂_Tw : DifferentiableAt ℝ Φ₂_map (T w) :=
        ((hΦ₂_cd4.of_le (by norm_num)).contDiffAt
          (hopen_cyl.mem_nhds (hW_sub (hT_maps_W hw.1.1)))).differentiableAt one_ne_zero
      have hd_T_w : DifferentiableAt ℝ T w :=
        ((hT_src_cd.of_le (by norm_num)).contDiffAt
          (hUT_src.mem_nhds (hW_UT hw.1.1))).differentiableAt one_ne_zero
      exact congr_fun (congr_fun (pullbackSym2_4_comp g₂ hd_Φ₂_Tw hd_T_w) i) j
    have hev_M' : (fun w => pullbackSym2_4 T H₂ w i j) =ᶠ[𝓝 p] (fun w => M' w i j) := by
      filter_upwards [hW_open.mem_nhds hp] with w hw
      exact congr_fun (congr_fun (hJ'_pb w hw) i) j
    have hev1_A : pderiv4 0 (fun w => h_A w i j) =ᶠ[𝓝 p]
        pderiv4 0 (fun w => pullbackSym2_4 T H₁ w i j) := by
      obtain ⟨O, hO_sub, hO_open, hpO⟩ := eventually_nhds_iff.mp hev_hA
      filter_upwards [hO_open.mem_nhds hpO] with u hu
      exact pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hO_open.mem_nhds hu) hO_sub) 0
    have hev1_M' : pderiv4 0 (fun w => pullbackSym2_4 T H₂ w i j) =ᶠ[𝓝 p]
        pderiv4 0 (fun w => M' w i j) := by
      obtain ⟨O, hO_sub, hO_open, hpO⟩ := eventually_nhds_iff.mp hev_M'
      filter_upwards [hO_open.mem_nhds hpO] with u hu
      exact pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hO_open.mem_nhds hu) hO_sub) 0
    exact ⟨(hev_hA.eq_of_nhds).trans ((hpb0 i j).trans hev_M'.eq_of_nhds),
      (pderiv4_eq_of_eventuallyEq hev_hA 0).trans
        ((hpb1 i j).trans (pderiv4_eq_of_eventuallyEq hev_M' 0)),
      (pderiv4_eq_of_eventuallyEq hev1_A 0).trans
        ((hpb2 i j).trans (pderiv4_eq_of_eventuallyEq hev1_M' 0))⟩
  -- Taylor table of `M' = jetDoubleNullMetric4 J'` at any `p ∈ W` (`p 0 = 0`) via `projBump4_extend`:
  have hM'_taylor : ∀ p ∈ W, p 0 = 0 →
      M' p = doubleNullMetric4 (fun _ => J'.Ω₀ p) (fun _ => 0) (fun _ => 0)
        (fun _ => J'.g22 p) (fun _ => J'.g23 p) (fun _ => J'.g33 p) p ∧
      pderiv4 0 (fun w => M' w 0 0) p = 0 ∧
      pderiv4 0 (fun w => M' w 0 2) p = 0 ∧
      pderiv4 0 (fun w => M' w 0 3) p = 0 ∧
      pderiv4 0 (fun w => M' w 0 1) p = -4 * (J'.Ω₀ p) ^ 2 * J'.w1 p ∧
      pderiv4 0 (fun w => M' w 1 2) p = -(J'.g22 p * J'.b12 p + J'.g23 p * J'.b13 p) ∧
      pderiv4 0 (fun w => M' w 1 3) p = -(J'.g23 p * J'.b12 p + J'.g33 p * J'.b13 p) ∧
      pderiv4 0 (fun w => M' w 2 2) p = J'.k22 p ∧
      pderiv4 0 (fun w => M' w 2 3) p = J'.k23 p ∧
      pderiv4 0 (fun w => M' w 3 3) p = J'.k33 p ∧
      pderiv4 0 (pderiv4 0 (fun w => M' w 1 1)) p =
        2 * (J'.g22 p * (J'.b12 p) ^ 2 + 2 * J'.g23 p * J'.b12 p * J'.b13 p +
          J'.g33 p * (J'.b13 p) ^ 2) ∧
      pderiv4 0 (pderiv4 0 (fun w => M' w 2 2)) p = J'.h22 p ∧
      pderiv4 0 (pderiv4 0 (fun w => M' w 2 3)) p = J'.h23 p ∧
      pderiv4 0 (pderiv4 0 (fun w => M' w 3 3)) p = J'.h33 p := by
    intro p hp hp0
    obtain ⟨χ, _, hχ_proj, ⟨B, hB_open, hpB, _, hB_proj, hχ_one⟩, hχ_ext⟩ :=
      projBump4_extend (m := (3 : ℕ∞)) hW_open hW_proj hp hp0
    let J'_χ : DoubleNullJetData4 :=
      { Ω₀   := fun w => χ w * J'.Ω₀ w
        g22  := fun w => χ w * J'.g22 w
        g23  := fun w => χ w * J'.g23 w
        g33  := fun w => χ w * J'.g33 w
        b12  := fun w => χ w * J'.b12 w
        b13  := fun w => χ w * J'.b13 w
        k22  := fun w => χ w * J'.k22 w
        k23  := fun w => χ w * J'.k23 w
        k33  := fun w => χ w * J'.k33 w
        w1   := fun w => χ w * J'.w1 w
        b22  := fun w => χ w * J'.b22 w
        b23  := fun w => χ w * J'.b23 w
        h22  := fun w => χ w * J'.h22 w
        h23  := fun w => χ w * J'.h23 w
        h33  := fun w => χ w * J'.h33 w
        w2   := fun w => χ w * J'.w2 w
        b32  := fun _ => 0
        b33  := fun _ => 0
        tau3 := fun _ => 0 }
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩ := hJ'_cd3
    have hJχ_cd3 : JetDataContDiffOn4 3 v_lo v_hi J'_χ :=
      ⟨(hχ_ext c1).contDiffOn, (hχ_ext c2).contDiffOn, (hχ_ext c3).contDiffOn,
       (hχ_ext c4).contDiffOn, (hχ_ext c5).contDiffOn, (hχ_ext c6).contDiffOn,
       (hχ_ext c7).contDiffOn, (hχ_ext c8).contDiffOn, (hχ_ext c9).contDiffOn,
       (hχ_ext c10).contDiffOn, (hχ_ext c11).contDiffOn, (hχ_ext c12).contDiffOn,
       (hχ_ext c13).contDiffOn, (hχ_ext c14).contDiffOn, (hχ_ext c15).contDiffOn,
       (hχ_ext c16).contDiffOn, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
    have hM'_eq_B : ∀ w ∈ B, M' w = jetDoubleNullMetric4 J'_χ w := by
      intro w hw
      have hpw_B : projH4 w ∈ B := (hB_proj w).mp hw
      have hχ_pw : χ (projH4 w) = 1 := hχ_one (projH4 w) hpw_B
      have h1 : jetOmega4 J'_χ w = jetOmega4 J' w := by simp [J'_χ, jetOmega4, hχ_pw]
      have h2 : jetBeta2 J'_χ w = jetBeta2 J' w := by simp [J'_χ, jetBeta2, hχ_pw, hJ'_zero3.1]
      have h3 : jetBeta3 J'_χ w = jetBeta3 J' w := by simp [J'_χ, jetBeta3, hχ_pw, hJ'_zero3.2.1]
      have h4 : jetGamma22 J'_χ w = jetGamma22 J' w := by
        simp [J'_χ, jetGamma22, hχ_pw, hJ'_zero3.2.2]
      have h5 : jetGamma23 J'_χ w = jetGamma23 J' w := by
        simp [J'_χ, jetGamma23, hχ_pw, hJ'_zero3.2.2]
      have h6 : jetGamma33 J'_χ w = jetGamma33 J' w := by
        simp [J'_χ, jetGamma33, hχ_pw, hJ'_zero3.2.2]
      dsimp only [M', jetDoubleNullMetric4, doubleNullMetric4]
      rw [h1, h2, h3, h4, h5, h6]
    have hχ_p : χ p = 1 := hχ_one p hpB
    have htab := jetDoubleNullMetric4_u_taylor_at_zero hJχ_cd3
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hW_sub hp) hp0
    dsimp only at htab
    have hev_ij : ∀ i j : Fin 4,
        (fun w => M' w i j) =ᶠ[𝓝 p] (fun w => jetDoubleNullMetric4 J'_χ w i j) ∧
        pderiv4 0 (fun w => M' w i j) =ᶠ[𝓝 p]
          pderiv4 0 (fun w => jetDoubleNullMetric4 J'_χ w i j) := fun i j => by
      refine ⟨Filter.eventually_of_mem (hB_open.mem_nhds hpB)
        fun w hw => congr_fun (congr_fun (hM'_eq_B w hw) i) j, ?_⟩
      filter_upwards [hB_open.mem_nhds hpB] with u hu
      exact pderiv4_eq_of_eventuallyEq
        (Filter.eventually_of_mem (hB_open.mem_nhds hu)
          fun w hw => congr_fun (congr_fun (hM'_eq_B w hw) i) j) 0
    simp only [J'_χ, hχ_p, one_mul] at htab
    refine ⟨(hM'_eq_B p hpB).trans htab.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 0 0).1 0).trans htab.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 0 2).1 0).trans htab.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 0 3).1 0).trans htab.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 0 1).1 0).trans htab.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 1 2).1 0).trans htab.2.2.2.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 1 3).1 0).trans htab.2.2.2.2.2.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 2 2).1 0).trans htab.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 2 3).1 0).trans htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 3 3).1 0).trans htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 1 1).2 0).trans
        htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 2 2).2 0).trans
        htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 2 3).2 0).trans
        htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 3 3).2 0).trans
        htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  -- Step A: Stage-0 and Stage-1 `(Ω₀, g22, g23, g33, b12, b13, k22, k23, k33)` agree at `{p ∈ W | p 0 = 0}`:
  have hstage01_on_H : ∀ p ∈ W, p 0 = 0 →
      J₁₀.Ω₀ p = J'.Ω₀ p ∧
      J₁₀.g22 p = J'.g22 p ∧ J₁₀.g23 p = J'.g23 p ∧ J₁₀.g33 p = J'.g33 p ∧
      J₁₀.b12 p = J'.b12 p ∧ J₁₀.b13 p = J'.b13 p ∧
      J₁₀.k22 p = J'.k22 p ∧ J₁₀.k23 p = J'.k23 p ∧ J₁₀.k33 p = J'.k33 p ∧
      pderiv4 0 (pderiv4 0 (fun w => h_B w 1 1)) p =
        pderiv4 0 (pderiv4 0 (fun w => h_A w 1 1)) p := by
    intro p hp hp0
    have hp_S : p ∈ S := hH_in_S p hp hp0
    have hdiff := pullback_jet2_diff_of_jet1_eq_on_H hS_open hS₂.isOpen_UK
      (fun α β => hS₂.gK_cd 2 α β) hS₂.gK_symm hΨB_cd3 hΨA_cd3 hΨB_maps hΨA_maps
      hΨ_on_H h1_on_H hp_S hp0
    dsimp only at hdiff
    have htab₁ := jetDoubleNullMetric4_u_taylor_at_zero hJ₁₀_cd3
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hW_sub hp) hp0
    dsimp only at htab₁
    have htab' := hM'_taylor p hp hp0
    have hM_eq : ∀ i j : Fin 4, M₁ p i j = M' p i j := fun i j =>
      (hB_vs_M₁ p hp hp0 i j).1.symm.trans ((hdiff.2.1 i j).trans (hA_vs_M' p hp hp0 i j).1)
    have hM1_eq : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
        pderiv4 0 (fun w => M₁ w i j) p = pderiv4 0 (fun w => M' w i j) p := fun i j hi hj =>
      (hB_vs_M₁ p hp hp0 i j).2.1.symm.trans
        ((hdiff.2.2.1 i j hi hj).trans (hA_vs_M' p hp hp0 i j).2.1)
    have h01 : jetDoubleNullMetric4 J₁₀ p 0 1 = M' p 0 1 := hM_eq 0 1
    rw [htab₁.1, htab'.1] at h01
    dsimp only [doubleNullMetric4] at h01
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    have hΩ_pos₁ : 0 < J₁₀.Ω₀ p := by
      change 0 < collarOmega0 v₀ κ (projH4 p); exact collarOmega0_pos v₀ κ _
    have hΩ_pos' : 0 < J'.Ω₀ p := hJ'_Ω_pos p hp
    have hΩ_eq : J₁₀.Ω₀ p = J'.Ω₀ p := by
      have hsq : (J₁₀.Ω₀ p) ^ 2 = (J'.Ω₀ p) ^ 2 := by linear_combination -h01 / 2
      exact (sq_eq_sq₀ hΩ_pos₁.le hΩ_pos'.le).mp hsq
    have hg22_eq : J₁₀.g22 p = J'.g22 p := by
      have h : jetDoubleNullMetric4 J₁₀ p 2 2 = M' p 2 2 := hM_eq 2 2
      rw [htab₁.1, htab'.1] at h
      dsimp only [doubleNullMetric4] at h
      simpa only [Matrix.of_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h
    have hg23_eq : J₁₀.g23 p = J'.g23 p := by
      have h : jetDoubleNullMetric4 J₁₀ p 2 3 = M' p 2 3 := hM_eq 2 3
      rw [htab₁.1, htab'.1] at h
      dsimp only [doubleNullMetric4] at h
      simpa only [Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons] using h
    have hg33_eq : J₁₀.g33 p = J'.g33 p := by
      have h : jetDoubleNullMetric4 J₁₀ p 3 3 = M' p 3 3 := hM_eq 3 3
      rw [htab₁.1, htab'.1] at h
      dsimp only [doubleNullMetric4] at h
      simpa only [Matrix.of_apply, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using h
    have hk22_eq : J₁₀.k22 p = J'.k22 p := by
      have h : pderiv4 0 (fun w => jetDoubleNullMetric4 J₁₀ w 2 2) p =
          pderiv4 0 (fun w => M' w 2 2) p := hM1_eq 2 2 (by decide) (by decide)
      rw [htab₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htab'.2.2.2.2.2.2.2.1] at h; exact h
    have hk23_eq : J₁₀.k23 p = J'.k23 p := by
      have h : pderiv4 0 (fun w => jetDoubleNullMetric4 J₁₀ w 2 3) p =
          pderiv4 0 (fun w => M' w 2 3) p := hM1_eq 2 3 (by decide) (by decide)
      rw [htab₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htab'.2.2.2.2.2.2.2.2.1] at h; exact h
    have hk33_eq : J₁₀.k33 p = J'.k33 p := by
      have h : pderiv4 0 (fun w => jetDoubleNullMetric4 J₁₀ w 3 3) p =
          pderiv4 0 (fun w => M' w 3 3) p := hM1_eq 3 3 (by decide) (by decide)
      rw [htab₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htab'.2.2.2.2.2.2.2.2.2.1] at h; exact h
    have hs12 : -(J₁₀.g22 p * J₁₀.b12 p + J₁₀.g23 p * J₁₀.b13 p) =
        -(J'.g22 p * J'.b12 p + J'.g23 p * J'.b13 p) := by
      have h : pderiv4 0 (fun w => jetDoubleNullMetric4 J₁₀ w 1 2) p =
          pderiv4 0 (fun w => M' w 1 2) p := hM1_eq 1 2 (by decide) (by decide)
      rw [htab₁.2.2.2.2.2.2.2.2.2.1, htab'.2.2.2.2.2.1] at h; exact h
    have hs13 : -(J₁₀.g23 p * J₁₀.b12 p + J₁₀.g33 p * J₁₀.b13 p) =
        -(J'.g23 p * J'.b12 p + J'.g33 p * J'.b13 p) := by
      have h : pderiv4 0 (fun w => jetDoubleNullMetric4 J₁₀ w 1 3) p =
          pderiv4 0 (fun w => M' w 1 3) p := hM1_eq 1 3 (by decide) (by decide)
      rw [htab₁.2.2.2.2.2.2.2.2.2.2.2.1, htab'.2.2.2.2.2.2.1] at h; exact h
    rw [← hg22_eq, ← hg23_eq] at hs12
    rw [← hg23_eq, ← hg33_eq] at hs13
    have hdet_p : 0 < J₁₀.g22 p * J₁₀.g33 p - (J₁₀.g23 p) ^ 2 := by
      dsimp [J₁₀, doubleNullCubicCollarJet4, collarG22, collarG23, collarG33]
      rw [projH4_eq_self hp0]
      exact hS₁.det0_pos p (hW_sub hp)
    have hb12_eq : J₁₀.b12 p = J'.b12 p := by
      have hc : (J₁₀.g22 p * J₁₀.g33 p - (J₁₀.g23 p) ^ 2) * (J₁₀.b12 p - J'.b12 p) = 0 := by
        linear_combination -(J₁₀.g33 p) * hs12 + (J₁₀.g23 p) * hs13
      exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hdet_p.ne')
    have hb13_eq : J₁₀.b13 p = J'.b13 p := by
      have hc : (J₁₀.g22 p * J₁₀.g33 p - (J₁₀.g23 p) ^ 2) * (J₁₀.b13 p - J'.b13 p) = 0 := by
        linear_combination (J₁₀.g23 p) * hs12 - (J₁₀.g22 p) * hs13
      exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hdet_p.ne')
    have hp2_11 : pderiv4 0 (pderiv4 0 (fun w => h_B w 1 1)) p =
        pderiv4 0 (pderiv4 0 (fun w => h_A w 1 1)) p := by
      rw [(hB_vs_M₁ p hp hp0 1 1).2.2, (hA_vs_M' p hp hp0 1 1).2.2]
      change pderiv4 0 (pderiv4 0 (fun w => jetDoubleNullMetric4 J₁₀ w 1 1)) p =
        pderiv4 0 (pderiv4 0 (fun w => M' w 1 1)) p
      rw [htab₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        htab'.2.2.2.2.2.2.2.2.2.2.1, hg22_eq, hg23_eq, hg33_eq, hb12_eq, hb13_eq]
    exact ⟨hΩ_eq, hg22_eq, hg23_eq, hg33_eq, hb12_eq, hb13_eq, hk22_eq, hk23_eq, hk33_eq, hp2_11⟩
  -- Step B: Prove `Δ₂ p = 0` for all `p ∈ W` with `p 0 = 0` via the ray-transport ODE for `⟨Δ₂(T ·), V_{2,1}⟩`:
  let Δ₂ : Vec4 → Vec4 := fun w =>
    WithLp.toLp 2 fun α =>
      pderiv4 0 (pderiv4 0 (fun u => Ψ_B u α)) w -
        pderiv4 0 (pderiv4 0 (fun u => Ψ_A u α)) w
  have hΔ₂_cd1 : ∀ α : Fin 4, ContDiffOn ℝ 1 (fun w => Δ₂ w α) S := fun α => by
    have hB3 : ContDiffOn ℝ 3 (fun w => Ψ_B w α) S :=
      (coordCLM4 α).contDiff.comp_contDiffOn hΨB_cd3
    have hA3 : ContDiffOn ℝ 3 (fun w => Ψ_A w α) S :=
      (coordCLM4 α).contDiff.comp_contDiffOn hΨA_cd3
    exact (contDiffOn_pderiv4_of_open 1 0 hS_open
      (contDiffOn_pderiv4_of_open 2 0 hS_open hB3)).sub
      (contDiffOn_pderiv4_of_open 1 0 hS_open
        (contDiffOn_pderiv4_of_open 2 0 hS_open hA3))
  let W_vec : Vec4 → Vec4 := fun u => Δ₂ (T (projH4 u))
  have hTp_in_S : ∀ u ∈ W, T (projH4 u) ∈ S := fun u hu =>
    hH_in_S (T (projH4 u)) (hT_maps_W ((hW_proj u).mp hu))
      (by rw [hT_coord0, projH4_zero])
  have hW_vec_cd1 : ContDiffOn ℝ 1 W_vec W := by
    have hfn : W_vec = fun u => ∑ α : Fin 4, (W_vec u α) • basisVec4 α := by
      ext u i; fin_cases i <;> simp [Fin.sum_univ_four, basisVec4_apply]
    rw [hfn]
    exact ContDiffOn.sum fun α _ =>
      ((hΔ₂_cd1 α).comp
        ((hT_src_cd.of_le (by norm_num)).comp contDiff_projH4.contDiffOn
          fun u hu => hW_UT ((hW_proj u).mp hu))
        hTp_in_S).smul contDiffOn_const
  let f_pair : Vec4 → ℝ := fun u =>
    slicePair4 g₂ Φ₀₂ u (W_vec u) (sliceTangentVec4 Φ₀₂ 1 u)
  have hf_cd1 : ContDiffOn ℝ 1 f_pair W := by
    have hV1_cd1 : ContDiffOn ℝ 1 (sliceTangentVec4 Φ₀₂ 1) W :=
      (contDiffOn_sliceTangentVec4 (hS₂.Φ₀_cd 2) 1).mono hW_sub
    have hΦ₀p_cd1 : ContDiffOn ℝ 1 (fun u => Φ₀₂ (projH4 u)) W :=
      ((hS₂.Φ₀_cd 1).comp contDiff_projH4.contDiffOn
        fun _ hu => projH4_mem_cylH4.mpr hu).mono hW_sub
    have hΦ₀p_maps : MapsTo (fun u => Φ₀₂ (projH4 u)) W U₂ := fun u hu => by
      dsimp only; rw [hS₂.Φ₀_proj]; exact hS₂.Φ₀_maps (hW_sub hu)
    exact contDiffOn_slicePair4 (hS₂.gK_cd 1) hΦ₀p_cd1 hΦ₀p_maps hW_vec_cd1 hV1_cd1
  -- Key helper at `q ∈ W, q 0 = 0`: `V_A` of `Ψ_A` at `p = T q`:
  have hVA_at_Tq : ∀ q ∈ W, q 0 = 0 →
      Ψ_A (T q) = Φ₀₂ q ∧
      (∀ α : Fin 4, pderiv4 0 (fun w => Ψ_A w α) (T q) =
        nullSlicePhi1 g₂ Φ₀₂ (collarOmega0 v₀ κ) q α) ∧
      (∀ α : Fin 4, pderiv4 1 (fun w => Ψ_A w α) (T q) =
        sliceTangentVec4 Φ₀₂ 1 q α) := by
    intro q hq hq0
    have hq_cyl : q ∈ cylH4 v_lo v_hi := hW_sub hq
    have hTq : T q ∈ W := hT_maps_W hq
    have hd_Φ₂_q : DifferentiableAt ℝ Φ₂_map q :=
      ((hΦ₂_cd4.of_le (by norm_num)).contDiffAt (hopen_cyl.mem_nhds hq_cyl)).differentiableAt
        one_ne_zero
    have hd_T_Tq : DifferentiableAt ℝ T (T q) :=
      ((hT_src_cd.of_le (by norm_num)).contDiffAt
        (hUT_src.mem_nhds (hW_UT hTq))).differentiableAt one_ne_zero
    refine ⟨?_, fun α => ?_, fun α => ?_⟩
    · dsimp [Ψ_A]; rw [hT_inv q hq, hΦ₂_on_H q hq_cyl hq0]
    · have hd_α : DifferentiableAt ℝ (fun y => Φ₂_map y α) (T (T q)) := by
        rw [hT_inv q hq]
        exact ((coordCLM4 α).contDiff.differentiable one_ne_zero _).comp q hd_Φ₂_q
      dsimp [Ψ_A]
      rw [pderiv4_comp_shift (hT_shift0 (T q)) hd_α hd_T_Tq, hT_inv q hq]
      exact (doubleNullCubicCollar_osculation_at hS₂ hzero_cd11 hzero_cd4 hq_cyl hq0).2.1 α
    · have hd_α : DifferentiableAt ℝ (fun y => Φ₂_map y α) (T (T q)) := by
        rw [hT_inv q hq]
        exact ((coordCLM4 α).contDiff.differentiable one_ne_zero _).comp q hd_Φ₂_q
      dsimp [Ψ_A]
      rw [pderiv4_comp_shift (hT_shift1 (T q)) hd_α hd_T_Tq, hT_inv q hq]
      exact (doubleNullCubicCollar_osculation_at hS₂ hzero_cd11 hzero_cd4 hq_cyl hq0).2.2.1 1
        (by decide) α
  -- Show `pderiv4 1 f_pair q = κ * f_pair q` for every `q ∈ W` with `q 0 = 0`:
  have hf_ode : ∀ q ∈ W, q 0 = 0 → pderiv4 1 f_pair q = κ * f_pair q := by
    intro q hq hq0
    have hq_cyl : q ∈ cylH4 v_lo v_hi := hW_sub hq
    have hp : T q ∈ W := hT_maps_W hq
    have hp0 : (T q) 0 = 0 := by rw [hT_coord0, hq0]
    have hp_S : T q ∈ S := hH_in_S (T q) hp hp0
    have hdiff := pullback_jet2_diff_of_jet1_eq_on_H hS_open hS₂.isOpen_UK
      (fun α β => hS₂.gK_cd 2 α β) hS₂.gK_symm hΨB_cd3 hΨA_cd3 hΨB_maps hΨA_maps
      hΨ_on_H h1_on_H hp_S hp0
    dsimp only at hdiff
    have h11_zero : pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ_B g₂ w 1 1)) (T q) -
        pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ_A g₂ w 1 1)) (T q) = 0 :=
      sub_eq_zero.mpr (hstage01_on_H (T q) hp hp0).2.2.2.2.2.2.2.2.2
    have h11_id := hdiff.2.2.2.2.2 1 1 (by decide) (by decide)
    rw [h11_zero] at h11_id
    obtain ⟨hΨA_Tq, _, hVA1_Tq⟩ := hVA_at_Tq q hq hq0
    -- Cutoff `W_vec` around `q` so `covAccel1_pairing_identity4` applies on `cylH4 v_lo v_hi`:
    obtain ⟨χ, _, _, ⟨B, hB_open, hqB, _, _, hχ_one⟩, hχ_ext⟩ :=
      projBump4_extend (m := (1 : ℕ∞)) hW_open hW_proj hq hq0
    let W_χ : Vec4 → Vec4 := fun u => WithLp.toLp 2 fun α => χ u * W_vec u α
    have hWχ_cd1 : ContDiffOn ℝ 1 W_χ (cylH4 v_lo v_hi) := by
      have hfn : W_χ = fun u => ∑ α : Fin 4, (χ u * W_vec u α) • basisVec4 α := by
        ext u i; fin_cases i <;> simp [W_χ, Fin.sum_univ_four, basisVec4_apply]
      rw [hfn]
      exact ContDiffOn.sum fun α _ =>
        ((hχ_ext ((coordCLM4 α).contDiff.comp_contDiffOn hW_vec_cd1)).contDiffOn).smul
          contDiffOn_const
    have hWχ_eq_B : ∀ u ∈ B, W_χ u = W_vec u := fun u hu => by
      ext α; simp [W_χ, hχ_one u hu]
    have hW_vec_q : W_vec q = Δ₂ (T q) := by simp [W_vec, projH4_eq_self hq0]
    have hWχ_q : W_χ q = Δ₂ (T q) := (hWχ_eq_B q hqB).trans hW_vec_q
    have hp1_Wχ : ∀ α : Fin 4,
        pderiv4 1 (fun u => W_χ u α) q = pderiv4 1 (fun w => Δ₂ w α) (T q) := fun α => by
      have hev : (fun u => W_χ u α) =ᶠ[𝓝 q] (fun u => W_vec u α) :=
        Filter.eventually_of_mem (hB_open.mem_nhds hqB) fun u hu =>
          congr_fun (congr_arg WithLp.ofLp (hWχ_eq_B u hu)) α
      rw [pderiv4_eq_of_eventuallyEq hev 1]
      have hTp_q : T (projH4 q) = T q := by rw [projH4_eq_self hq0]
      have hd_Δ : DifferentiableAt ℝ (fun w => Δ₂ w α) (T (projH4 q)) := by
        rw [hTp_q]
        exact ((hΔ₂_cd1 α).contDiffAt (hS_open.mem_nhds hp_S)).differentiableAt one_ne_zero
      have hshift_Tp : ∀ t : ℝ,
          T (projH4 (q + t • basisVec4 1)) = T (projH4 q) + t • basisVec4 1 := by
        intro t
        have hp_t : projH4 (q + t • basisVec4 1) = q + t • basisVec4 1 := by
          ext i; fin_cases i <;> simp [projH4_eq_mkVec4, hq0, basisVec4_apply]
        rw [hp_t, hTp_q, hT_shift1 q t]
      have hd_Tp : DifferentiableAt ℝ (fun u => T (projH4 u)) q := by
        have hd_Tq : DifferentiableAt ℝ T (projH4 q) := by
          rw [projH4_eq_self hq0]
          exact ((hT_src_cd.of_le (by norm_num)).contDiffAt
            (hUT_src.mem_nhds (hW_UT hq))).differentiableAt one_ne_zero
        exact hd_Tq.comp q projH4CLM.differentiableAt
      have hc := pderiv4_comp_shift (T := fun u => T (projH4 u)) hshift_Tp hd_Δ hd_Tp
      rwa [hTp_q] at hc
    have hcov := covAccel1_pairing_identity4 (κ := κ) hS₂.isOpen_UK
      (fun α β => hS₂.gK_cd 1 α β) hS₂.gK_symm hS₂.gK_det hS₂.Φ₀_proj
      (hS₂.Φ₀_cd 2) hS₂.Φ₀_maps hWχ_cd1 hq_cyl hq0 (hS₂.covAccel q hq_cyl hq0)
    dsimp only at hcov
    have hsum_eq :
        (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 μ (fun z => g₂ z α β) (Φ₀₂ q) * W_χ q μ *
            sliceTangentVec4 Φ₀₂ 1 q α * sliceTangentVec4 Φ₀₂ 1 q β) +
        2 * (∑ α : Fin 4, ∑ β : Fin 4,
          g₂ (Φ₀₂ q) α β * pderiv4 1 (fun u => W_χ u α) q *
            sliceTangentVec4 Φ₀₂ 1 q β) = 0 := by
      have hsym_q : (g₂ (Φ₀₂ q)).IsSymm := hS₂.gK_symm _ (hS₂.Φ₀_maps hq_cyl)
      have hsw : (∑ α : Fin 4, ∑ β : Fin 4,
            g₂ (Φ₀₂ q) α β *
              (pderiv4 1 (fun w => Δ₂ w α) (T q) * sliceTangentVec4 Φ₀₂ 1 q β +
               sliceTangentVec4 Φ₀₂ 1 q α * pderiv4 1 (fun w => Δ₂ w β) (T q))) =
          2 * (∑ α : Fin 4, ∑ β : Fin 4,
            g₂ (Φ₀₂ q) α β * pderiv4 1 (fun w => Δ₂ w α) (T q) *
              sliceTangentVec4 Φ₀₂ 1 q β) := by
        have h2 : (∑ α : Fin 4, ∑ β : Fin 4,
              g₂ (Φ₀₂ q) α β * (sliceTangentVec4 Φ₀₂ 1 q α *
                pderiv4 1 (fun w => Δ₂ w β) (T q))) =
            ∑ α : Fin 4, ∑ β : Fin 4,
              g₂ (Φ₀₂ q) α β * pderiv4 1 (fun w => Δ₂ w α) (T q) *
                sliceTangentVec4 Φ₀₂ 1 q β := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          rw [hsym_q.apply β α]; ring
        calc _ = (∑ α : Fin 4, ∑ β : Fin 4,
              g₂ (Φ₀₂ q) α β * (pderiv4 1 (fun w => Δ₂ w α) (T q) *
                sliceTangentVec4 Φ₀₂ 1 q β)) +
            (∑ α : Fin 4, ∑ β : Fin 4,
              g₂ (Φ₀₂ q) α β * (sliceTangentVec4 Φ₀₂ 1 q α *
                pderiv4 1 (fun w => Δ₂ w β) (T q))) := by
              simp only [mul_add, Finset.sum_add_distrib]
          _ = _ := by
              rw [h2]; simp only [two_mul, mul_assoc]
      simp only [hWχ_q, hp1_Wχ]
      rw [← hsw]
      have h11_id' : 0 =
          (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun z => g₂ z α β) (Φ₀₂ q) * Δ₂ (T q) μ *
              sliceTangentVec4 Φ₀₂ 1 q α * sliceTangentVec4 Φ₀₂ 1 q β) +
          (∑ α : Fin 4, ∑ β : Fin 4,
            g₂ (Φ₀₂ q) α β *
              (pderiv4 1 (fun w => Δ₂ w α) (T q) * sliceTangentVec4 Φ₀₂ 1 q β +
               sliceTangentVec4 Φ₀₂ 1 q α * pderiv4 1 (fun w => Δ₂ w β) (T q))) := by
        rw [hΨA_Tq] at h11_id
        convert h11_id using 2
        · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ =>
            Finset.sum_congr rfl fun β _ => ?_
          dsimp only [WithLp.ofLp_toLp]
          rw [hVA1_Tq α, hVA1_Tq β]
        · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          dsimp only [WithLp.ofLp_toLp]
          rw [hVA1_Tq α, hVA1_Tq β]
      exact h11_id'.symm
    rw [hcov] at hsum_eq
    have hev_f : (fun u => slicePair4 g₂ Φ₀₂ u (W_χ u) (sliceTangentVec4 Φ₀₂ 1 u)) =ᶠ[𝓝 q]
        f_pair :=
      Filter.eventually_of_mem (hB_open.mem_nhds hqB) fun u hu => by
        dsimp [f_pair]; rw [hWχ_eq_B u hu]
    rw [pderiv4_eq_of_eventuallyEq hev_f 1, hev_f.eq_of_nhds] at hsum_eq
    linarith
  -- Show `f_pair y = 0` at `y 0 = 0, y 1 = v₀`:
  have hf_at_v0 : ∀ y ∈ W, y 0 = 0 → y 1 = v₀ → f_pair y = 0 := by
    intro y hy hy0 hy1
    have hp : T y ∈ W := hT_maps_W hy
    have hp0 : (T y) 0 = 0 := by rw [hT_coord0, hy0]
    have hp1 : (T y) 1 = v₀ := by rw [hT_coord1, hy1]
    have hp_S : T y ∈ S := hH_in_S (T y) hp hp0
    have hdiff := pullback_jet2_diff_of_jet1_eq_on_H hS_open hS₂.isOpen_UK
      (fun α β => hS₂.gK_cd 2 α β) hS₂.gK_symm hΨB_cd3 hΨA_cd3 hΨB_maps hΨA_maps
      hΨ_on_H h1_on_H hp_S hp0
    dsimp only at hdiff
    have h01_id := hdiff.2.2.2.2.1 1 (by decide)
    have htab₁ := jetDoubleNullMetric4_u_taylor_at_zero hJ₁₀_cd3
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hW_sub hp) hp0
    dsimp only at htab₁
    have htab' := hM'_taylor (T y) hp hp0
    have hw1_1 : J₁₀.w1 (T y) = 0 :=
      (doubleNullCubicCollarJet4_at_v0 hS₁ hzero_cd11 hzero_cd4).1 (T y) (hW_sub hp) hp0 hp1 |>.1
    have hw1_2 : J₂₀.w1 y = 0 :=
      (doubleNullCubicCollarJet4_at_v0 hS₂ hzero_cd11 hzero_cd4).1 y (hW_sub hy) hy0 hy1 |>.1
    have hp1_hB : pderiv4 0 (fun w => pullbackSym2_4 Ψ_B g₂ w 0 1) (T y) = 0 := by
      change pderiv4 0 (fun w => h_B w 0 1) (T y) = 0
      rw [(hB_vs_M₁ (T y) hp hp0 0 1).2.1]
      change pderiv4 0 (fun w => jetDoubleNullMetric4 J₁₀ w 0 1) (T y) = 0
      rw [htab₁.2.2.2.2.2.2.1, hw1_1, mul_zero]
    have hp1_hA : pderiv4 0 (fun w => pullbackSym2_4 Ψ_A g₂ w 0 1) (T y) = 0 := by
      change pderiv4 0 (fun w => h_A w 0 1) (T y) = 0
      rw [(hA_vs_M' (T y) hp hp0 0 1).2.1, htab'.2.2.2.2.1, hJ'_w1 (T y) hp,
        hT_inv y hy, hw1_2, mul_zero]
    rw [hp1_hB, hp1_hA, sub_self] at h01_id
    obtain ⟨hΨA_Ty, _, hVA1_Ty⟩ := hVA_at_Tq y hy hy0
    dsimp [f_pair, slicePair4, W_vec]
    rw [projH4_eq_self hy0]
    have hVA_eq : (WithLp.toLp 2 fun α => pderiv4 1 (fun w => Ψ_A w α) (T y)) =
        sliceTangentVec4 Φ₀₂ 1 y := by ext α; exact hVA1_Ty α
    rw [← hΨA_Ty, ← hVA_eq]
    exact h01_id.symm
  -- Integrate `pderiv4 1 f_pair = κ * f_pair` along `s ∈ [0, 1] ↦ rayToZ4 v₀ s q`:
  have hf_zero : ∀ q ∈ W, q 0 = 0 → f_pair q = 0 := by
    intro q hq hq0
    let Δv := q 1 - v₀
    let y₀ := mkVec4 0 v₀ (q 2) (q 3)
    have hray_line : ∀ s : ℝ, rayToZ4 v₀ s q = y₀ + (s * Δv) • basisVec4 1 := by
      intro s
      ext i; fin_cases i <;> simp [rayToZ4_eq_mkVec4, y₀, Δv, basisVec4_apply]; ring
    let g_ray : ℝ → ℝ := fun s =>
      Real.exp (-κ * (s * Δv)) * f_pair (rayToZ4 v₀ s q)
    have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g_ray 0 s := by
      intro s hs
      let ys := rayToZ4 v₀ s q
      have hys_W : ys ∈ W := hW_ray q hq s hs
      have hys0 : ys 0 = 0 := by simp [ys, rayToZ4_eq_mkVec4]
      have hd_f : DifferentiableAt ℝ f_pair ys :=
        (hf_cd1.contDiffAt (hW_open.mem_nhds hys_W)).differentiableAt one_ne_zero
      have hlin_s : HasDerivAt (fun t : ℝ => rayToZ4 v₀ t q) (Δv • basisVec4 1) s := by
        have hfn : (fun t : ℝ => rayToZ4 v₀ t q) =
            fun t : ℝ => y₀ + (t * Δv) • basisVec4 1 := funext hray_line
        rw [hfn]
        simpa using (((hasDerivAt_id s).mul_const Δv).smul_const (basisVec4 1)).const_add y₀
      have hdf_s : HasDerivAt (fun t : ℝ => f_pair (rayToZ4 v₀ t q))
          (Δv * pderiv4 1 f_pair ys) s := by
        have hc := hd_f.hasFDerivAt.comp_hasDerivAt s hlin_s
        exact hc.congr_deriv (by simp [pderiv4, map_smul, smul_eq_mul])
      have hexp_s : HasDerivAt (fun t : ℝ => Real.exp (-κ * (t * Δv)))
          ((-κ * Δv) * Real.exp (-κ * (s * Δv))) s := by
        have h1 : HasDerivAt (fun t : ℝ => -κ * (t * Δv)) (-κ * (1 * Δv)) s :=
          ((hasDerivAt_id s).mul_const Δv).const_mul (-κ)
        exact h1.exp.congr_deriv (by ring)
      exact (hexp_s.mul hdf_s).congr_deriv (by rw [hf_ode ys hys_W hys0]; ring)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hg_deriv s hs).hasDerivWithinAt)
      (C := 0) (fun _ _ => by simp)
      (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hg0 : g_ray 0 = 0 := by
      have hy₀_eq : rayToZ4 v₀ 0 q = y₀ := by simp [hray_line]
      have hy₀_W : y₀ ∈ W := hy₀_eq ▸ hW_ray q hq 0 ⟨le_rfl, zero_le_one⟩
      dsimp [g_ray]
      rw [hy₀_eq, hf_at_v0 y₀ hy₀_W (by simp [y₀]) (by simp [y₀]), mul_zero]
    have hg1_eq : g_ray 1 = 0 := by
      rw [hg0, sub_zero, zero_mul, norm_le_zero_iff] at hmvt
      exact hmvt
    have hray1 : rayToZ4 v₀ 1 q = q := by
      ext i; fin_cases i <;> simp [rayToZ4_eq_mkVec4, hq0]
    dsimp [g_ray] at hg1_eq
    rw [hray1] at hg1_eq
    exact (mul_eq_zero.mp hg1_eq).resolve_left (Real.exp_ne_zero _)
  -- Conclude `Δ₂ p = 0` for all `p ∈ W` with `p 0 = 0`:
  have hΔ₂_zero : ∀ p ∈ W, p 0 = 0 → Δ₂ p = 0 := by
    intro p hp hp0
    let q := T p
    have hq : q ∈ W := hT_maps_W hp
    have hq0 : q 0 = 0 := by rw [hT_coord0, hp0]
    have hq_cyl : q ∈ cylH4 v_lo v_hi := hW_sub hq
    have hpq : projH4 q = q := projH4_eq_self hq0
    have hTp_eq : T q = p := hT_inv p hp
    have hp_S : p ∈ S := hH_in_S p hp hp0
    have hdiff := pullback_jet2_diff_of_jet1_eq_on_H hS_open hS₂.isOpen_UK
      (fun α β => hS₂.gK_cd 2 α β) hS₂.gK_symm hΨB_cd3 hΨA_cd3 hΨB_maps hΨA_maps
      hΨ_on_H h1_on_H hp_S hp0
    dsimp only at hdiff
    have htab₁ := jetDoubleNullMetric4_u_taylor_at_zero hJ₁₀_cd3
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hW_sub hp) hp0
    dsimp only at htab₁
    have htab' := hM'_taylor p hp hp0
    obtain ⟨hΨA_p, hVA0_p, _⟩ := hVA_at_Tq q hq hq0
    rw [hTp_eq] at hΨA_p hVA0_p
    -- Pairing with `Φ₁₂(q)`:
    have hp_Φ₁ : slicePair4 g₂ Φ₀₂ q (Δ₂ p)
        (nullSlicePhi1 g₂ Φ₀₂ (collarOmega0 v₀ κ) q) = 0 := by
      have h00 := hdiff.2.2.2.1
      have hB00 : pderiv4 0 (fun w => pullbackSym2_4 Ψ_B g₂ w 0 0) p = 0 :=
        (hB_vs_M₁ p hp hp0 0 0).2.1.trans htab₁.2.1
      have hA00 : pderiv4 0 (fun w => pullbackSym2_4 Ψ_A g₂ w 0 0) p = 0 :=
        (hA_vs_M' p hp hp0 0 0).2.1.trans htab'.2.1
      rw [hB00, hA00, sub_self, hΨA_p] at h00
      have hVA0_eq : (WithLp.toLp 2 fun α => pderiv4 0 (fun w => Ψ_A w α) p) =
          nullSlicePhi1 g₂ Φ₀₂ (collarOmega0 v₀ κ) q := by ext α; exact hVA0_p α
      rw [hVA0_eq] at h00
      change bilinForm4 (g₂ (Φ₀₂ (projH4 q))) (Δ₂ p)
        (nullSlicePhi1 g₂ Φ₀₂ (collarOmega0 v₀ κ) q) = 0
      rw [hpq]
      have h00' : 0 = 2 * bilinForm4 (g₂ (Φ₀₂ q)) (Δ₂ p)
          (nullSlicePhi1 g₂ Φ₀₂ (collarOmega0 v₀ κ) q) := h00
      linarith
    -- Pairing with `V_{2, 1}(q)`:
    have hp_V1 : slicePair4 g₂ Φ₀₂ q (Δ₂ p) (sliceTangentVec4 Φ₀₂ 1 q) = 0 := by
      have h := hf_zero q hq hq0
      simpa [f_pair, W_vec, hpq, hTp_eq] using h
    -- Pairings with `V_A(2)` and `V_A(3)` at `p`, and linear span of `V_{2, 2}(q), V_{2, 3}(q)`:
    let VA : Fin 4 → Vec4 := fun j => WithLp.toLp 2 fun α => pderiv4 j (fun w => Ψ_A w α) p
    have hp_VA : ∀ j : Fin 4, (j = 2 ∨ j = 3) →
        slicePair4 g₂ Φ₀₂ q (Δ₂ p) (VA j) = 0 := by
      intro j hj
      have hj0 : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
      have h0j := hdiff.2.2.2.2.1 j hj0
      have hB0j : pderiv4 0 (fun w => pullbackSym2_4 Ψ_B g₂ w 0 j) p = 0 := by
        rcases hj with rfl | rfl
        · exact (hB_vs_M₁ p hp hp0 0 2).2.1.trans htab₁.2.2.1
        · exact (hB_vs_M₁ p hp hp0 0 3).2.1.trans htab₁.2.2.2.1
      have hA0j : pderiv4 0 (fun w => pullbackSym2_4 Ψ_A g₂ w 0 j) p = 0 := by
        rcases hj with rfl | rfl
        · exact (hA_vs_M' p hp hp0 0 2).2.1.trans htab'.2.2.1
        · exact (hA_vs_M' p hp hp0 0 3).2.1.trans htab'.2.2.2.1
      rw [hB0j, hA0j, sub_self, hΨA_p] at h0j
      change bilinForm4 (g₂ (Φ₀₂ (projH4 q))) (Δ₂ p) (VA j) = 0
      rw [hpq]; exact h0j.symm
    have hV2_span : ∀ k : Fin 4, (k = 2 ∨ k = 3) →
        sliceTangentVec4 Φ₀₂ k q =
          jacobianMat4 T q 2 k • VA 2 + jacobianMat4 T q 3 k • VA 3 := by
      intro k hk
      ext α
      -- Differentiate along the horizontal line `t ↦ q + t • basisVec4 k` (`(q + t • e_k) 0 = 0`):
      have hd_Φ₀₂_α : DifferentiableAt ℝ (fun y => Φ₀₂ y α) q :=
        (((coordCLM4 α).contDiff.comp_contDiffOn (hS₂.Φ₀_cd 1)).contDiffAt
          (hopen_cyl.mem_nhds hq_cyl)).differentiableAt one_ne_zero
      have hd_T_q : DifferentiableAt ℝ T q :=
        ((hT_src_cd.of_le (by norm_num)).contDiffAt
          (hUT_src.mem_nhds (hW_UT hq))).differentiableAt one_ne_zero
      have hd_ΨA_p : DifferentiableAt ℝ (fun w => Ψ_A w α) (T q) := by
        rw [hTp_eq]
        exact (((coordCLM4 α).contDiff.comp_contDiffOn hΨA_cd3).contDiffAt
          (hS_open.mem_nhds hp_S)).differentiableAt (by norm_num)
      have hk0 : (0 : Fin 4) ≠ k := by rcases hk with rfl | rfl <;> decide
      have hline_eq : (fun t : ℝ => Ψ_A (T (q + t • basisVec4 k)) α) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => Φ₀₂ (q + t • basisVec4 k) α := by
        filter_upwards [eventually_line_mem_open4 hW_open hq k] with t ht
        have ht0 : (q + t • basisVec4 k) 0 = 0 := by simp [hq0, basisVec4_apply, hk0]
        dsimp [Ψ_A]
        rw [hT_inv _ ht, hΦ₂_on_H _ (hW_sub ht) ht0]
      have hd_eq : pderiv4 k (fun y => Φ₀₂ y α) q =
          pderiv4 k (fun y => Ψ_A (T y) α) q :=
        (pderiv4_eq_of_hasDerivAt (hd_ΨA_p.comp q hd_T_q)
          ((hasDerivAt_line4 hd_Φ₀₂_α k).congr_of_eventuallyEq hline_eq)).symm
      change pderiv4 k (fun y => Φ₀₂ y α) (projH4 q) = _
      rw [hpq, hd_eq, pderiv4_comp_vec4 hd_ΨA_p hd_T_q k, hTp_eq]
      obtain ⟨hr0, hr1⟩ := hJT_row01 q (hW_UT hq) k hk
      rw [Fin.sum_univ_four, hr0, hr1]
      dsimp only [VA, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_toLp]
      simp only [smul_eq_mul]
      ring
    have hsym₂ : (g₂ (Φ₀₂ (projH4 q))).IsSymm := by
      rw [hpq]; exact hS₂.gK_symm _ (hS₂.Φ₀_maps hq_cyl)
    have hp_V2 : slicePair4 g₂ Φ₀₂ q (Δ₂ p) (sliceTangentVec4 Φ₀₂ 2 q) = 0 := by
      rw [hV2_span 2 (Or.inl rfl), slicePair4_add_right hsym₂,
        slicePair4_smul_right hsym₂, slicePair4_smul_right hsym₂,
        hp_VA 2 (Or.inl rfl), hp_VA 3 (Or.inr rfl)]; ring
    have hp_V3 : slicePair4 g₂ Φ₀₂ q (Δ₂ p) (sliceTangentVec4 Φ₀₂ 3 q) = 0 := by
      rw [hV2_span 3 (Or.inr rfl), slicePair4_add_right hsym₂,
        slicePair4_smul_right hsym₂, slicePair4_smul_right hsym₂,
        hp_VA 2 (Or.inl rfl), hp_VA 3 (Or.inr rfl)]; ring
    exact eq_zero_of_slicePair4_zero hsym₂
      (by rw [hpq]; exact hS₂.gK_det _ (hS₂.Φ₀_maps hq_cyl))
      (collarOmega0_pos v₀ κ _).ne'
      (hS₂.null_11 q hq_cyl) (hS₂.null_12 q hq_cyl) (hS₂.null_13 q hq_cyl)
      (hS₂.det0_pos q hq_cyl).ne' (hS₂.cr_pos q hq_cyl).ne'
      hp_Φ₁ hp_V1 hp_V2 hp_V3
  -- Step C: Tangential derivatives of `Δ₂` vanish at `{p ∈ W | p 0 = 0}`, giving `h22, h23, h33` equality:
  have hh_on_H : ∀ p ∈ W, p 0 = 0 →
      J₁₀.h22 p = J'.h22 p ∧ J₁₀.h23 p = J'.h23 p ∧ J₁₀.h33 p = J'.h33 p := by
    intro p hp hp0
    have hp_S : p ∈ S := hH_in_S p hp hp0
    have hdiff := pullback_jet2_diff_of_jet1_eq_on_H hS_open hS₂.isOpen_UK
      (fun α β => hS₂.gK_cd 2 α β) hS₂.gK_symm hΨB_cd3 hΨA_cd3 hΨB_maps hΨA_maps
      hΨ_on_H h1_on_H hp_S hp0
    dsimp only at hdiff
    have htab₁ := jetDoubleNullMetric4_u_taylor_at_zero hJ₁₀_cd3
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hW_sub hp) hp0
    dsimp only at htab₁
    have htab' := hM'_taylor p hp hp0
    have hpΔ_zero : ∀ k : Fin 4, k ≠ 0 → ∀ α : Fin 4,
        pderiv4 k (fun w => Δ₂ w α) p = 0 := by
      intro k hk α
      have h0k : (0 : Fin 4) ≠ k := Ne.symm hk
      have hd_Δ : DifferentiableAt ℝ (fun w => Δ₂ w α) p :=
        ((hΔ₂_cd1 α).contDiffAt (hS_open.mem_nhds hp_S)).differentiableAt one_ne_zero
      have hline : (fun t : ℝ => Δ₂ (p + t • basisVec4 k) α) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
        filter_upwards [eventually_line_mem_open4 hW_open hp k] with t ht
        have ht0 : (p + t • basisVec4 k) 0 = 0 := by simp [hp0, basisVec4_apply, h0k]
        simp [hΔ₂_zero _ ht ht0]
      exact pderiv4_eq_of_hasDerivAt hd_Δ ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hline)
    have hp2_eq : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
        pderiv4 0 (pderiv4 0 (fun w => jetDoubleNullMetric4 J₁₀ w i j)) p =
          pderiv4 0 (pderiv4 0 (fun w => M' w i j)) p := by
      intro i j hi hj
      have h2 := hdiff.2.2.2.2.2 i j hi hj
      have hΔp : ∀ μ : Fin 4,
          pderiv4 0 (pderiv4 0 (fun u => Ψ_B u μ)) p -
            pderiv4 0 (pderiv4 0 (fun u => Ψ_A u μ)) p = 0 := fun μ => by
        change Δ₂ p μ = 0; simp [hΔ₂_zero p hp hp0]
      have hpΔ_i : ∀ α : Fin 4,
          pderiv4 i (fun w => pderiv4 0 (pderiv4 0 (fun u => Ψ_B u α)) w -
            pderiv4 0 (pderiv4 0 (fun u => Ψ_A u α)) w) p = 0 := hpΔ_zero i hi
      have hpΔ_j : ∀ β : Fin 4,
          pderiv4 j (fun w => pderiv4 0 (pderiv4 0 (fun u => Ψ_B u β)) w -
            pderiv4 0 (pderiv4 0 (fun u => Ψ_A u β)) w) p = 0 := hpΔ_zero j hj
      simp only [hΔp, hpΔ_i, hpΔ_j, mul_zero, zero_mul, add_zero, Finset.sum_const_zero] at h2
      have hBA : pderiv4 0 (pderiv4 0 (fun w => h_B w i j)) p =
          pderiv4 0 (pderiv4 0 (fun w => h_A w i j)) p := sub_eq_zero.mp h2
      exact (hB_vs_M₁ p hp hp0 i j).2.2.symm.trans (hBA.trans (hA_vs_M' p hp hp0 i j).2.2)
    have hh22 := hp2_eq 2 2 (by decide) (by decide)
    have hh23 := hp2_eq 2 3 (by decide) (by decide)
    have hh33 := hp2_eq 3 3 (by decide) (by decide)
    rw [htab₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htab'.2.2.2.2.2.2.2.2.2.2.2.1] at hh22
    rw [htab₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htab'.2.2.2.2.2.2.2.2.2.2.2.2.1] at hh23
    rw [htab₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htab'.2.2.2.2.2.2.2.2.2.2.2.2.2] at hh33
    exact ⟨hh22, hh23, hh33⟩
  -- Step D: Lift from `p = projH4 w ∈ W` (`p 0 = 0`) to any `w ∈ W` via `projH4`-invariance of `J₁₀` and `J'`:
  intro w hw
  let p := projH4 w
  have hp_W : p ∈ W := (hW_proj w).mp hw
  have hp0 : p 0 = 0 := projH4_zero w
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, _⟩ := hstage01_on_H p hp_W hp0
  obtain ⟨e10, e11, e12⟩ := hh_on_H p hp_W hp0
  have hp₁ := hJ₁₀_proj w (hW_sub hw)
  have hp' := hJ'_proj w hw
  dsimp [p] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  exact ⟨hp₁.1.symm.trans (e1.trans hp'.1),
    hp₁.2.1.symm.trans (e2.trans hp'.2.1),
    hp₁.2.2.1.symm.trans (e3.trans hp'.2.2.1),
    hp₁.2.2.2.1.symm.trans (e4.trans hp'.2.2.2.1),
    hp₁.2.2.2.2.1.symm.trans (e5.trans hp'.2.2.2.2.1),
    hp₁.2.2.2.2.2.1.symm.trans (e6.trans hp'.2.2.2.2.2.1),
    hp₁.2.2.2.2.2.2.1.symm.trans (e7.trans hp'.2.2.2.2.2.2.1),
    hp₁.2.2.2.2.2.2.2.1.symm.trans (e8.trans hp'.2.2.2.2.2.2.2.1),
    hp₁.2.2.2.2.2.2.2.2.1.symm.trans (e9.trans hp'.2.2.2.2.2.2.2.2.1),
    hp₁.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans (e10.trans hp'.2.2.2.2.2.2.2.2.2.2.2.2.1),
    hp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans (e11.trans hp'.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
    hp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans (e12.trans hp'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩

/-- **`halfTurnPolar4` (`R_π`) Invariance of `doubleNullCubicCollarJet4`**:
If `(U_K, g_K, Φ₀)` and the initial sphere data `(w1_init, w2_init)` at `v = v₀` are
`halfTurnPolar4`-invariant, then `J = doubleNullCubicCollarJet4 hS hw1 w2_init` has
`halfTurnPolar4`-invariant Stage-0 data on `cylH4 v_lo v_hi` and `halfTurnPolar4`-covariant
9-field initial sphere data at `{u = 0, v = v₀}`. -/
theorem doubleNullCubicCollarJet4_halfTurn_compat {r : ℕ}
    {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4} {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (hU_ht : MapsTo halfTurnPolar4 U_K U_K)
    (hg_ht : ∀ y ∈ U_K, pullbackSym2_4 halfTurnPolar4 g_K y = g_K y)
    (hΦ₀_ht : ∀ w ∈ cylH4 v_lo v_hi, halfTurnPolar4 (Φ₀ w) = Φ₀ (halfTurnPolar4 w))
    {w1_init w2_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (hw2 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) w2_init (cylH4 v_lo v_hi))
    (hw1_ht : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → w 1 = v₀ →
      w1_init (halfTurnPolar4 w) = w1_init w)
    (hw2_ht : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → w 1 = v₀ →
      w2_init (halfTurnPolar4 w) = w2_init w) :
    let J := doubleNullCubicCollarJet4 hS hw1 w2_init
    (∀ w ∈ cylH4 v_lo v_hi,
      J.Ω₀ (halfTurnPolar4 w) = J.Ω₀ w ∧ J.g22 (halfTurnPolar4 w) = J.g22 w ∧
      J.g23 (halfTurnPolar4 w) = J.g23 w ∧ J.g33 (halfTurnPolar4 w) = J.g33 w) ∧
    (∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → w 1 = v₀ →
      -J.b12 (halfTurnPolar4 w) = J.b12 w ∧ -J.b13 (halfTurnPolar4 w) = J.b13 w ∧
      J.k22 (halfTurnPolar4 w) = J.k22 w ∧ J.k23 (halfTurnPolar4 w) = J.k23 w ∧
      J.k33 (halfTurnPolar4 w) = J.k33 w ∧
      J.w1 (halfTurnPolar4 w) = J.w1 w ∧
      J.h22 (halfTurnPolar4 w) = J.h22 w ∧ J.h23 (halfTurnPolar4 w) = J.h23 w ∧
      J.w2 (halfTurnPolar4 w) = J.w2 w) := by
  intro J
  let hzero_cd11 : ContDiffOn ℝ (((0 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun _ : Vec4 => (0 : ℝ)) (cylH4 v_lo v_hi) := contDiffOn_const
  let hzero_cd4 : ContDiffOn ℝ (((0 + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun _ : Vec4 => (0 : ℝ)) (cylH4 v_lo v_hi) := contDiffOn_const
  let J₀ := doubleNullCubicCollarJet4 (r := 0) hS hzero_cd11 (fun _ => 0)
  obtain ⟨_, hJ₀_cd4, hJ₀_proj⟩ :=
    contDiffOn_doubleNullCubicCollar4 hS hzero_cd11 hzero_cd4
  have hJ₀_cd3 : JetDataContDiffOn4 3 v_lo v_hi J₀ := hJ₀_cd4.of_le (by omega)
  have hJ'_cd3 := halfTurnJetData4_contDiffOn4 hJ₀_cd3
  have hshift1 : ∀ z : Vec4, ∀ t : ℝ,
      halfTurnPolar4 (z + t • basisVec4 1) = halfTurnPolar4 z + t • basisVec4 1 := by
    intro z t; ext i; fin_cases i <;> simp [halfTurnPolar4, basisVec4_apply]
  have hinv := doubleNullCubicCollarJet4_involution_compat
    hS hS (isOpen_cylH4 v_lo v_hi) Subset.rfl
    (fun w => ⟨fun hw => projH4_mem_cylH4.mpr hw, fun hw => projH4_mem_cylH4.mp hw⟩)
    (fun _ hz _ hs => rayToZ4_mem_cylH4 hS.v₀_mem hs hz)
    (fun _ hw => halfTurnPolar4_mem_cylH4.mpr hw)
    (fun w _ => halfTurnPolar4_involutive w)
    isOpen_univ (subset_univ _) contDiff_halfTurnPolar4.contDiffOn
    (fun z => by simp [halfTurnPolar4])
    (fun z => by simp [halfTurnPolar4])
    halfTurnPolar4_shift_basis0 hshift1
    (fun z _ t _ => by simp only [jacobianMat4_halfTurnPolar4])
    hS.isOpen_UK contDiff_halfTurnPolar4.contDiffOn hU_ht hS.Φ₀_maps hg_ht hΦ₀_ht
    ⟨hJ'_cd3.hΩ₀, hJ'_cd3.hg22, hJ'_cd3.hg23, hJ'_cd3.hg33,
     hJ'_cd3.hb12, hJ'_cd3.hb13, hJ'_cd3.hk22, hJ'_cd3.hk23, hJ'_cd3.hk33,
     hJ'_cd3.hw1, hJ'_cd3.hb22, hJ'_cd3.hb23, hJ'_cd3.hh22, hJ'_cd3.hh23, hJ'_cd3.hh33,
     hJ'_cd3.hw2⟩
    ⟨fun _ => by simp [halfTurnJetData4, J₀, doubleNullCubicCollarJet4],
     fun _ => by simp [halfTurnJetData4, J₀, doubleNullCubicCollarJet4],
     fun _ => rfl⟩
    (halfTurnJetData4_projInvOn4 hJ₀_proj)
    (fun _ _ => collarOmega0_pos v₀ κ _)
    (fun _ _ => rfl)
    (fun w _ => pullback_halfTurnPolar4_jetDoubleNullMetric4_eq J₀ w)
  have hv0_spec := doubleNullCubicCollarJet4_at_v0 hS hw1 hw2
  refine ⟨fun w hw => ?_, fun w hw hw0 hw1_v => ?_⟩
  · obtain ⟨e1, e2, e3, e4, _⟩ := hinv w hw
    exact ⟨e1.symm, e2.symm, e3.symm, e4.symm⟩
  · have htw : halfTurnPolar4 w ∈ cylH4 v_lo v_hi := halfTurnPolar4_mem_cylH4.mpr hw
    have htw0 : (halfTurnPolar4 w) 0 = 0 := by simp [halfTurnPolar4, hw0]
    have htw1 : (halfTurnPolar4 w) 1 = v₀ := by simp [halfTurnPolar4, hw1_v]
    obtain ⟨_, _, _, _, eb12, eb13, ek22, ek23, ek33, eh22, eh23, _⟩ := hinv w hw
    obtain ⟨hw_v0, hh_sh⟩ := hv0_spec
    obtain ⟨hw1_w, hw2_w⟩ := hw_v0 w hw hw0 hw1_v
    obtain ⟨hw1_tw, hw2_tw⟩ := hw_v0 (halfTurnPolar4 w) htw htw0 htw1
    obtain ⟨hh22_w, hh23_w, _⟩ := hh_sh w hw hw0
    obtain ⟨hh22_tw, hh23_tw, _⟩ := hh_sh (halfTurnPolar4 w) htw htw0
    have his_w : collarInitSlice4 v₀ w = w := collarInitSlice4_eq_self hw0 hw1_v
    have his_tw : collarInitSlice4 v₀ (halfTurnPolar4 w) = halfTurnPolar4 w :=
      collarInitSlice4_eq_self htw0 htw1
    -- Note `J₀` and `(r := r)` zero-initial jet have definitionally equal `k_{AB}` and `h_{AB}`:
    have hk_def : J₀.k22 = J.k22 ∧ J₀.k23 = J.k23 ∧ J₀.k33 = J.k33 := ⟨rfl, rfl, rfl⟩
    refine ⟨eb12.symm, eb13.symm, ek22.symm, ek23.symm, ek33.symm, ?_, ?_, ?_, ?_⟩
    · rw [hw1_tw, hw1_w, hw1_ht w hw hw0 hw1_v]
    · rw [hh22_tw, hh22_w, his_tw, his_w, hw1_ht w hw hw0 hw1_v]
      change (halfTurnJetData4 J₀).h22 w + 2 * w1_init w * (halfTurnJetData4 J₀).k22 w =
        J₀.h22 w + 2 * w1_init w * J₀.k22 w
      rw [← eh22, ← ek22]
    · rw [hh23_tw, hh23_w, his_tw, his_w, hw1_ht w hw hw0 hw1_v]
      change (halfTurnJetData4 J₀).h23 w + 2 * w1_init w * (halfTurnJetData4 J₀).k23 w =
        J₀.h23 w + 2 * w1_init w * J₀.k23 w
      rw [← eh23, ← ek23]
    · rw [hw2_tw, hw2_w, hw2_ht w hw hw0 hw1_v]

/-- **`stereoTransition4` North-South Compatibility of `doubleNullCubicCollarJet4`**:
If the North/South slice data `(U_K b, g_K b, Φ₀ b)` and initial sphere data `(w1_init b, w2_init b)`
at `v = v₀` are compatible under `stereoTransition4` across `annulusCylH4 v_lo v_hi (1 / 4)`, then
`J b = doubleNullCubicCollarJet4 (hS b) (hw1 b) (w2_init b)` have `stereoTransition4`-compatible
Stage-0 data on `annulusCylH4 v_lo v_hi (1 / 4)` and `stereoTransition4`-compatible 9-field initial
sphere data at `{u = 0, v = v₀}`. -/
theorem doubleNullCubicCollarJet4_stereoTransition_compat {r : ℕ}
    {v_lo v_hi v₀ κ : ℝ}
    {U_K : Bool → Set Vec4} {g_K : Bool → Sym2Field4} {Φ₀ : Bool → Vec4 → Vec4}
    (hS : ∀ b : Bool, OutgoingNullSliceData4 v_lo v_hi v₀ κ (U_K b) (g_K b) (Φ₀ b))
    {U_T_tgt : Set Vec4}
    (hUT_tgt : IsOpen U_T_tgt)
    (hUT_ne : ∀ y ∈ U_T_tgt, (y 2) ^ 2 + (y 3) ^ 2 ≠ 0)
    (hTK_maps : MapsTo stereoTransition4 U_T_tgt (U_K false))
    (hΦ₀_UT : MapsTo (Φ₀ true) (annulusCylH4 v_lo v_hi (1 / 4 : ℝ)) U_T_tgt)
    (hTK_g : ∀ y ∈ U_T_tgt, pullbackSym2_4 stereoTransition4 (g_K false) y = g_K true y)
    (hΦ₀_st : ∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ),
      stereoTransition4 (Φ₀ true w) = Φ₀ false (stereoTransition4 w))
    {w1_init w2_init : Bool → Vec4 → ℝ}
    (hw1 : ∀ b : Bool,
      ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (w1_init b) (cylH4 v_lo v_hi))
    (hw2 : ∀ b : Bool,
      ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (w2_init b) (cylH4 v_lo v_hi))
    (hw1_st : ∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ), w 0 = 0 → w 1 = v₀ →
      w1_init true w = w1_init false (stereoTransition4 w))
    (hw2_st : ∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ), w 0 = 0 → w 1 = v₀ →
      w2_init true w = w2_init false (stereoTransition4 w)) :
    let J := fun b => doubleNullCubicCollarJet4 (hS b) (hw1 b) (w2_init b)
    let J' := stereoPullbackJetData4 (J false)
    (∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ),
      (J true).Ω₀ w = J'.Ω₀ w ∧ (J true).g22 w = J'.g22 w ∧
      (J true).g23 w = J'.g23 w ∧ (J true).g33 w = J'.g33 w) ∧
    (∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ), w 0 = 0 → w 1 = v₀ →
      (J true).b12 w = J'.b12 w ∧ (J true).b13 w = J'.b13 w ∧
      (J true).k22 w = J'.k22 w ∧ (J true).k23 w = J'.k23 w ∧ (J true).k33 w = J'.k33 w ∧
      (J true).w1 w = J'.w1 w ∧
      (J true).h22 w = J'.h22 w ∧ (J true).h23 w = J'.h23 w ∧
      (J true).w2 w = J'.w2 w) := by
  intro J J'
  let Ua := annulusCylH4 v_lo v_hi (1 / 4 : ℝ)
  let hzero_cd11 : ContDiffOn ℝ (((0 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun _ : Vec4 => (0 : ℝ)) (cylH4 v_lo v_hi) := contDiffOn_const
  let hzero_cd4 : ContDiffOn ℝ (((0 + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun _ : Vec4 => (0 : ℝ)) (cylH4 v_lo v_hi) := contDiffOn_const
  let J₁₀ := doubleNullCubicCollarJet4 (r := 0) (hS true) hzero_cd11 (fun _ => 0)
  let J₂₀ := doubleNullCubicCollarJet4 (r := 0) (hS false) hzero_cd11 (fun _ => 0)
  let J'₀ := stereoPullbackJetData4 J₂₀
  obtain ⟨_, hJ₂₀_cd4, hJ₂₀_proj⟩ :=
    contDiffOn_doubleNullCubicCollar4 (hS false) hzero_cd11 hzero_cd4
  have hJ₂₀_cd3 : JetDataContDiffOn4 3 v_lo v_hi J₂₀ := hJ₂₀_cd4.of_le (by omega)
  have hρ_ne : ∀ z ∈ Ua, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
    fun z hz => ne_of_gt (by linarith [hz.2])
  have hρ2_ne : ∀ z ∈ Ua, ((z 2) ^ 2 + (z 3) ^ 2) ^ 2 ≠ 0 :=
    fun z hz => pow_ne_zero 2 (hρ_ne z hz)
  have hst_inv : ∀ w ∈ Ua, stereoTransition4 (stereoTransition4 w) = w := by
    intro w hw
    have hne := hρ_ne w hw
    ext i; fin_cases i
    · simp [stereoTransition4]
    · simp [stereoTransition4]
    · dsimp [stereoTransition4]; field_simp [hne]
    · dsimp [stereoTransition4]; field_simp [hne]
  have hshift1 : ∀ z : Vec4, ∀ t : ℝ,
      stereoTransition4 (z + t • basisVec4 1) = stereoTransition4 z + t • basisVec4 1 := by
    intro z t; ext i; fin_cases i <;> simp [stereoTransition4, basisVec4_apply]
  let U_T_src : Set Vec4 := {z : Vec4 | (z 2) ^ 2 + (z 3) ^ 2 ≠ 0}
  have hUT_src_open : IsOpen U_T_src :=
    isOpen_ne_fun (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
      continuous_const
  have hJT_indep0 : ∀ z ∈ U_T_src, ∀ t : ℝ, z + t • basisVec4 0 ∈ U_T_src →
      jacobianMat4 stereoTransition4 (z + t • basisVec4 0) =
        jacobianMat4 stereoTransition4 z := by
    intro z hz t hzt
    rw [jacobianMat4_stereoTransition4 hzt, jacobianMat4_stereoTransition4 hz]
    simp [basisVec4_apply]
  -- `C^3` smoothness and `projH4`-invariance of `J'₀ = stereoPullbackJetData4 J₂₀` on `Ua`:
  have hS_cd3 : ContDiffOn ℝ 3 stereoTransition4 Ua :=
    contDiffOn_stereoTransition4.mono hρ_ne
  have hS_maps_cyl : MapsTo stereoTransition4 Ua (cylH4 v_lo v_hi) :=
    fun _ hz => (stereoTransition4_mem_cylH4_of_annulus hz).1
  have hc2 := contDiffOn_coord4 (n := (3 : WithTop ℕ∞)) 2 Ua
  have hc3 := contDiffOn_coord4 (n := (3 : WithTop ℕ∞)) 3 Ua
  have hρ_sq := ((hc2.pow 2).add (hc3.pow 2)).pow 2
  have hm22 : ContDiffOn ℝ 3 stereoJac22 Ua := ((hc3.pow 2).sub (hc2.pow 2)).div hρ_sq hρ2_ne
  have hm23 : ContDiffOn ℝ 3 stereoJac23 Ua :=
    (((contDiffOn_const (c := (-2 : ℝ))).mul hc2).mul hc3).div hρ_sq hρ2_ne
  have hm33 : ContDiffOn ℝ 3 stereoJac33 Ua := ((hc2.pow 2).sub (hc3.pow 2)).div hρ_sq hρ2_ne
  have hn22 : ContDiffOn ℝ 3 stereoInvJac22 Ua := (hc3.pow 2).sub (hc2.pow 2)
  have hn23 : ContDiffOn ℝ 3 stereoInvJac23 Ua :=
    ((contDiffOn_const (c := (-2 : ℝ))).mul hc2).mul hc3
  have hn33 : ContDiffOn ℝ 3 stereoInvJac33 Ua := (hc2.pow 2).sub (hc3.pow 2)
  have hvec_cd : ∀ {v2 v3 : Vec4 → ℝ},
      ContDiffOn ℝ 3 v2 (cylH4 v_lo v_hi) → ContDiffOn ℝ 3 v3 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ 3 (stereoPullVec2 v2 v3) Ua ∧
      ContDiffOn ℝ 3 (stereoPullVec3 v2 v3) Ua := fun hv2 hv3 =>
    ⟨(hn22.mul (hv2.comp hS_cd3 hS_maps_cyl)).add (hn23.mul (hv3.comp hS_cd3 hS_maps_cyl)),
     (hn23.mul (hv2.comp hS_cd3 hS_maps_cyl)).add (hn33.mul (hv3.comp hS_cd3 hS_maps_cyl))⟩
  have hsym_cd : ∀ {t22 t23 t33 : Vec4 → ℝ},
      ContDiffOn ℝ 3 t22 (cylH4 v_lo v_hi) → ContDiffOn ℝ 3 t23 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ 3 t33 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ 3 (stereoPullSym22 t22 t23 t33) Ua ∧
      ContDiffOn ℝ 3 (stereoPullSym23 t22 t23 t33) Ua ∧
      ContDiffOn ℝ 3 (stereoPullSym33 t22 t23 t33) Ua := fun ht22 ht23 ht33 => by
    have c22 := ht22.comp hS_cd3 hS_maps_cyl
    have c23 := ht23.comp hS_cd3 hS_maps_cyl
    have c33 := ht33.comp hS_cd3 hS_maps_cyl
    exact ⟨(((hm22.pow 2).mul c22).add
              ((((contDiffOn_const (c := (2 : ℝ))).mul hm22).mul hm23).mul c23)).add
            ((hm23.pow 2).mul c33),
           (((hm22.mul hm23).mul c22).add
              (((hm22.mul hm33).add (hm23.pow 2)).mul c23)).add
            ((hm23.mul hm33).mul c33),
           (((hm23.pow 2).mul c22).add
              ((((contDiffOn_const (c := (2 : ℝ))).mul hm23).mul hm33).mul c23)).add
            ((hm33.pow 2).mul c33)⟩
  obtain ⟨cg22, cg23, cg33⟩ := hsym_cd hJ₂₀_cd3.hg22 hJ₂₀_cd3.hg23 hJ₂₀_cd3.hg33
  obtain ⟨cb12, cb13⟩ := hvec_cd hJ₂₀_cd3.hb12 hJ₂₀_cd3.hb13
  obtain ⟨ck22, ck23, ck33⟩ := hsym_cd hJ₂₀_cd3.hk22 hJ₂₀_cd3.hk23 hJ₂₀_cd3.hk33
  obtain ⟨cb22, cb23⟩ := hvec_cd hJ₂₀_cd3.hb22 hJ₂₀_cd3.hb23
  obtain ⟨ch22, ch23, ch33⟩ := hsym_cd hJ₂₀_cd3.hh22 hJ₂₀_cd3.hh23 hJ₂₀_cd3.hh33
  have cΩ₀ : ContDiffOn ℝ 3 J'₀.Ω₀ Ua :=
    (hJ₂₀_cd3.hΩ₀ : ContDiffOn ℝ 3 J₂₀.Ω₀ _).comp hS_cd3 hS_maps_cyl
  have cw1 : ContDiffOn ℝ 3 J'₀.w1 Ua :=
    (hJ₂₀_cd3.hw1 : ContDiffOn ℝ 3 J₂₀.w1 _).comp hS_cd3 hS_maps_cyl
  have cw2 : ContDiffOn ℝ 3 J'₀.w2 Ua :=
    (hJ₂₀_cd3.hw2 : ContDiffOn ℝ 3 J₂₀.w2 _).comp hS_cd3 hS_maps_cyl
  have hJ'₀_proj : JetDataProjInvOn4 Ua J'₀ := by
    intro w hw
    have hSw := (stereoTransition4_mem_cylH4_of_annulus hw).1
    have hp2 : JetDataProjInvOn4 (cylH4 v_lo v_hi) J₂₀ := hJ₂₀_proj
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
      hp2 (stereoTransition4 w) hSw
    have hp : stereoTransition4 (projH4 w) = projH4 (stereoTransition4 w) :=
      (projH4_stereoTransition4 w).symm
    have hjac : stereoJac22 (projH4 w) = stereoJac22 w ∧
        stereoJac23 (projH4 w) = stereoJac23 w ∧
        stereoJac33 (projH4 w) = stereoJac33 w ∧
        stereoInvJac22 (projH4 w) = stereoInvJac22 w ∧
        stereoInvJac23 (projH4 w) = stereoInvJac23 w ∧
        stereoInvJac33 (projH4 w) = stereoInvJac33 w := by
      simp [stereoJac22, stereoJac23, stereoJac33, stereoInvJac22, stereoInvJac23, stereoInvJac33]
    obtain ⟨jm22, jm23, jm33, jn22, jn23, jn33⟩ := hjac
    simp only [J'₀, stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
      stereoPullVec2, stereoPullVec3, hp, jm22, jm23, jm33, jn22, jn23, jn33,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
    trivial
  have hinv := doubleNullCubicCollarJet4_involution_compat (J' := J'₀)
    (hS true) (hS false)
    (isOpen_annulusCylH4 v_lo v_hi (1 / 4 : ℝ))
    (fun _ hw => hw.1)
    (fun w => by simp [annulusCylH4, cylH4, projH4_eq_mkVec4])
    (fun z hz s hs => ⟨rayToZ4_mem_cylH4 (hS true).v₀_mem hs hz.1,
      by simpa [rayToZ4_eq_mkVec4] using hz.2⟩)
    (fun _ hw => stereoTransition4_mem_cylH4_of_annulus hw)
    hst_inv
    hUT_src_open hρ_ne contDiffOn_stereoTransition4
    (fun z => by simp [stereoTransition4])
    (fun z => by simp [stereoTransition4])
    stereoTransition4_shift_basis0 hshift1 hJT_indep0
    hUT_tgt (contDiffOn_stereoTransition4.mono hUT_ne) hTK_maps hΦ₀_UT hTK_g hΦ₀_st
    ⟨cΩ₀, cg22, cg23, cg33, cb12, cb13, ck22, ck23, ck33, cw1, cb22, cb23, ch22, ch23, ch33, cw2⟩
    ⟨fun u => by dsimp [J'₀, stereoPullbackJetData4, stereoPullVec2, J₂₀, doubleNullCubicCollarJet4]; ring,
     fun u => by dsimp [J'₀, stereoPullbackJetData4, stereoPullVec3, J₂₀, doubleNullCubicCollarJet4]; ring,
     fun _ => rfl⟩
    hJ'₀_proj
    (fun _ _ => collarOmega0_pos v₀ κ _)
    (fun _ _ => rfl)
    (fun w hw => pullback_stereoTransition4_jetDoubleNullMetric4_eq J₂₀ (hρ_ne w hw))
  have hv0_N := doubleNullCubicCollarJet4_at_v0 (hS true) (hw1 true) (hw2 true)
  have hv0_S := doubleNullCubicCollarJet4_at_v0 (hS false) (hw1 false) (hw2 false)
  refine ⟨fun w hw => ?_, fun w hw hw0 hw1_v => ?_⟩
  · obtain ⟨e1, e2, e3, e4, _⟩ := hinv w hw
    exact ⟨e1, e2, e3, e4⟩
  · have hsw_ann : stereoTransition4 w ∈ Ua := stereoTransition4_mem_cylH4_of_annulus hw
    have hsw_cyl : stereoTransition4 w ∈ cylH4 v_lo v_hi := hsw_ann.1
    have hsw0 : (stereoTransition4 w) 0 = 0 := by simp [stereoTransition4, hw0]
    have hsw1 : (stereoTransition4 w) 1 = v₀ := by simp [stereoTransition4, hw1_v]
    obtain ⟨_, _, _, _, eb12, eb13, ek22, ek23, ek33, eh22, eh23, _⟩ := hinv w hw
    obtain ⟨hw1_N, hw2_N⟩ := hv0_N.1 w hw.1 hw0 hw1_v
    obtain ⟨hw1_S, hw2_S⟩ := hv0_S.1 (stereoTransition4 w) hsw_cyl hsw0 hsw1
    obtain ⟨hh22_N, hh23_N, _⟩ := hv0_N.2 w hw.1 hw0
    obtain ⟨hh22_S, hh23_S, hh33_S⟩ := hv0_S.2 (stereoTransition4 w) hsw_cyl hsw0
    have his_w : collarInitSlice4 v₀ w = w := collarInitSlice4_eq_self hw0 hw1_v
    have his_sw : collarInitSlice4 v₀ (stereoTransition4 w) = stereoTransition4 w :=
      collarInitSlice4_eq_self hsw0 hsw1
    refine ⟨eb12, eb13, ek22, ek23, ek33, ?_, ?_, ?_, ?_⟩
    · change (J true).w1 w = (J false).w1 (stereoTransition4 w)
      rw [hw1_N, hw1_S, hw1_st w hw hw0 hw1_v]
    · rw [hh22_N, his_w, hw1_st w hw hw0 hw1_v]
      change J₁₀.h22 w + 2 * w1_init false (stereoTransition4 w) * J₁₀.k22 w =
        stereoPullSym22 (J false).h22 (J false).h23 (J false).h33 w
      rw [eh22, ek22]
      dsimp only [J'₀, stereoPullbackJetData4, stereoPullSym22]
      rw [hh22_S, hh23_S, hh33_S, his_sw]
      change (stereoJac22 w) ^ 2 * J₂₀.h22 (stereoTransition4 w) +
          2 * stereoJac22 w * stereoJac23 w * J₂₀.h23 (stereoTransition4 w) +
          (stereoJac23 w) ^ 2 * J₂₀.h33 (stereoTransition4 w) +
          2 * w1_init false (stereoTransition4 w) *
            ((stereoJac22 w) ^ 2 * J₂₀.k22 (stereoTransition4 w) +
             2 * stereoJac22 w * stereoJac23 w * J₂₀.k23 (stereoTransition4 w) +
             (stereoJac23 w) ^ 2 * J₂₀.k33 (stereoTransition4 w)) =
        (stereoJac22 w) ^ 2 *
            (J₂₀.h22 (stereoTransition4 w) +
              2 * w1_init false (stereoTransition4 w) * J₂₀.k22 (stereoTransition4 w)) +
          2 * stereoJac22 w * stereoJac23 w *
            (J₂₀.h23 (stereoTransition4 w) +
              2 * w1_init false (stereoTransition4 w) * J₂₀.k23 (stereoTransition4 w)) +
          (stereoJac23 w) ^ 2 *
            (J₂₀.h33 (stereoTransition4 w) +
              2 * w1_init false (stereoTransition4 w) * J₂₀.k33 (stereoTransition4 w))
      ring
    · rw [hh23_N, his_w, hw1_st w hw hw0 hw1_v]
      change J₁₀.h23 w + 2 * w1_init false (stereoTransition4 w) * J₁₀.k23 w =
        stereoPullSym23 (J false).h22 (J false).h23 (J false).h33 w
      rw [eh23, ek23]
      dsimp only [J'₀, stereoPullbackJetData4, stereoPullSym23]
      rw [hh22_S, hh23_S, hh33_S, his_sw]
      change stereoJac22 w * stereoJac23 w * J₂₀.h22 (stereoTransition4 w) +
          (stereoJac22 w * stereoJac33 w + (stereoJac23 w) ^ 2) *
            J₂₀.h23 (stereoTransition4 w) +
          stereoJac23 w * stereoJac33 w * J₂₀.h33 (stereoTransition4 w) +
          2 * w1_init false (stereoTransition4 w) *
            (stereoJac22 w * stereoJac23 w * J₂₀.k22 (stereoTransition4 w) +
             (stereoJac22 w * stereoJac33 w + (stereoJac23 w) ^ 2) *
               J₂₀.k23 (stereoTransition4 w) +
             stereoJac23 w * stereoJac33 w * J₂₀.k33 (stereoTransition4 w)) =
        stereoJac22 w * stereoJac23 w *
            (J₂₀.h22 (stereoTransition4 w) +
              2 * w1_init false (stereoTransition4 w) * J₂₀.k22 (stereoTransition4 w)) +
          (stereoJac22 w * stereoJac33 w + (stereoJac23 w) ^ 2) *
            (J₂₀.h23 (stereoTransition4 w) +
              2 * w1_init false (stereoTransition4 w) * J₂₀.k23 (stereoTransition4 w)) +
          stereoJac23 w * stereoJac33 w *
            (J₂₀.h33 (stereoTransition4 w) +
              2 * w1_init false (stereoTransition4 w) * J₂₀.k33 (stereoTransition4 w))
      ring
    · change (J true).w2 w = (J false).w2 (stereoTransition4 w)
      rw [hw2_N, hw2_S, hw2_st w hw hw0 hw1_v]

/-- **Two-Chart `MatchesMetricTwoJetAlong4` Assembly from `doubleNullCubicCollar_twoJet_match`**:
Combines North and South single-chart cubic collars into a global two-chart `C^k` spacetime metric
two-jet match `MatchesMetricTwoJetAlong4`. -/
theorem matchesMetricTwoJetAlong4_of_doubleNullCubicCollar {k : ℕ} (hk : 3 ≤ k)
    {v_lo v_hi v_lo' v_hi' v₀ δ κ : ℝ}
    (hδ : 0 < δ) (hlo : v_lo ≤ v₀ - δ) (hhi : v₀ + δ ≤ v_hi)
    (hlo' : v_lo' ≤ v₀ - δ) (hhi' : v₀ + δ ≤ v_hi')
    {U_K : Bool → Set Vec4} {g_K : Bool → Sym2Field4} {Φ₀ : Bool → Vec4 → Vec4}
    (hS : ∀ b : Bool, OutgoingNullSliceData4 v_lo v_hi v₀ κ (U_K b) (g_K b) (Φ₀ b))
    (hΦ₀_st : ∀ z : Vec4, z 0 = 0 → |z 1 - v₀| < δ →
      (1 / 4 : ℝ) < (z 2) ^ 2 + (z 3) ^ 2 → (z 2) ^ 2 + (z 3) ^ 2 < 4 →
      Φ₀ false (stereoTransition4 z) = stereoTransition4 (Φ₀ true z))
    {w1_init w2_init : Bool → Vec4 → ℝ}
    (hw1 : ∀ b : Bool,
      ContDiffOn ℝ (((k + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (w1_init b) (cylH4 v_lo v_hi))
    (hw2 : ∀ b : Bool,
      ContDiffOn ℝ (((k + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (w2_init b) (cylH4 v_lo v_hi))
    {J_bridge : Bool → DoubleNullJetData4}
    (hJb_3 : ∀ b : Bool, JetDataContDiffOn4 3 v_lo' v_hi' (J_bridge b))
    (hΩb_pos : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', 0 < (J_bridge b).Ω₀ w)
    (hg22b_pos : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', 0 < (J_bridge b).g22 w)
    (hdetb_pos : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi',
      0 < (J_bridge b).g22 w * (J_bridge b).g33 w - ((J_bridge b).g23 w) ^ 2)
    (hproj_b : ∀ b : Bool, JetDataProjInvOn4 (cylH4 v_lo' v_hi') (J_bridge b))
    (hRic_b : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', w 0 = 0 →
      ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 (J_bridge b)) w μ ν = 0)
    (hdRic_b : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', w 0 = 0 →
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 2 2) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 2 3) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 0 1) w = 0)
    (hstage0 : ∀ (b : Bool), ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ),
      let J_end := doubleNullCubicCollarJet4 (hS b) (hw1 b) (w2_init b)
      (J_bridge b).Ω₀ w = J_end.Ω₀ w ∧ (J_bridge b).g22 w = J_end.g22 w ∧
      (J_bridge b).g23 w = J_end.g23 w ∧ (J_bridge b).g33 w = J_end.g33 w)
    (hinit : ∀ (b : Bool), ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ), w 0 = 0 → w 1 = v₀ →
      let J_end := doubleNullCubicCollarJet4 (hS b) (hw1 b) (w2_init b)
      (J_bridge b).b12 w = J_end.b12 w ∧ (J_bridge b).b13 w = J_end.b13 w ∧
      (J_bridge b).k22 w = J_end.k22 w ∧ (J_bridge b).k23 w = J_end.k23 w ∧
      (J_bridge b).k33 w = J_end.k33 w ∧
      (J_bridge b).w1 w = J_end.w1 w ∧
      (J_bridge b).h22 w = J_end.h22 w ∧ (J_bridge b).h23 w = J_end.h23 w ∧
      (J_bridge b).w2 w = J_end.w2 w) :
    MatchesMetricTwoJetAlong4 k v₀ δ
      (fun b => jetDoubleNullMetric4 (J_bridge b))
      g_K
      (fun b => jetDoubleNullDomain4 v_lo' v_hi' (J_bridge b))
      U_K
      (fun b => doubleNullCubicCollarPhi4 (hS b) (hw1 b) (w2_init b)) := by
  have hmatch : ∀ b : Bool, _ := fun b =>
    doubleNullCubicCollar_twoJet_match hk hδ hlo hhi hlo' hhi' (hS b) (hw1 b) (hw2 b)
      (hJb_3 b) (hΩb_pos b) (hg22b_pos b) (hdetb_pos b) (hproj_b b)
      (hRic_b b) (hdRic_b b) (hstage0 b) (hinit b)
  refine
    { delta_pos := hδ
      collar_subset := fun b => by
        obtain ⟨⟨W, _, hcol_W, hW_U, _, _, _⟩, _, _⟩ := hmatch b
        exact hcol_W.trans hW_U
      open_nbhd_diffeo := fun b => (hmatch b).1
      transition_intertwine := fun z hz0 hzv hz14 hz4 => by
        have habs := abs_lt.mp hzv
        have hz_cyl : z ∈ cylH4 v_lo v_hi :=
          ⟨⟨by linarith, by linarith⟩, hz4⟩
        have hz_ann : z ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ) := ⟨hz_cyl, hz14⟩
        have hsz_cyl : stereoTransition4 z ∈ cylH4 v_lo v_hi :=
          (stereoTransition4_mem_cylH4_of_annulus hz_ann).1
        have hsz0 : (stereoTransition4 z) 0 = 0 := by simp [stereoTransition4, hz0]
        rw [show TruthMines.Results.SubextremalKerrHorizonGluing.stereoTransition4 = stereoTransition4 from rfl]
        rw [(doubleNullCubicCollar_osculation_at (hS false) (hw1 false) (hw2 false) hsz_cyl hsz0).1,
          (doubleNullCubicCollar_osculation_at (hS true) (hw1 true) (hw2 true) hz_cyl hz0).1]
        exact hΦ₀_st z hz0 hzv hz14 hz4
      twoJet_eq := fun b => (hmatch b).2.2 }

end TruthMines.SubextremalKerrHorizonGluing
