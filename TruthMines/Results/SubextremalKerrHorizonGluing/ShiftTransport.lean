module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LapseTransport

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! #### 1D `u`-Ray Derivative Helpers and Tangential Stage-0 Christoffel Invariance -/

lemma pderiv4_ne_zero_u_pow_mul_projH4 (k : ℕ) {c : Vec4 → ℝ} {z : Vec4}
    (hz0 : z 0 = 0) (hc : DifferentiableAt ℝ c z) {m : Fin 4} (hm : m ≠ 0) (t : ℝ) :
    pderiv4 m (fun u : Vec4 => (u 0 : ℝ) ^ k * c (projH4 u)) (z + t • basisVec4 0) =
      t ^ k * pderiv4 m c z := by
  have hp_wt : projH4 (z + t • basisVec4 0) = z := by
    rw [projH4_add_smul_basis0, projH4_eq_self hz0]
  have hc_wt : DifferentiableAt ℝ c (projH4 (z + t • basisVec4 0)) := by rwa [hp_wt]
  have hdf : DifferentiableAt ℝ (fun u : Vec4 => (u 0 : ℝ) ^ k * c (projH4 u))
      (z + t • basisVec4 0) :=
    ((coordCLM4 0).differentiableAt.pow k).fun_mul (hc_wt.comp _ projH4CLM.differentiableAt)
  refine pderiv4_eq_of_hasDerivAt hdf ?_
  have hbm0 : basisVec4 m 0 = 0 := by
    fin_cases m <;> (try contradiction) <;> simp [basisVec4_apply]
  have hline : (fun s : ℝ =>
      (((z + t • basisVec4 0) + s • basisVec4 m) 0 : ℝ) ^ k *
        c (projH4 ((z + t • basisVec4 0) + s • basisVec4 m))) =
      fun s : ℝ => t ^ k * c (z + s • basisVec4 m) := by
    ext s
    have h0 : ((z + t • basisVec4 0) + s • basisVec4 m) 0 = t := by
      simp [hz0, hbm0, basisVec4_apply]
    have hpr : projH4 ((z + t • basisVec4 0) + s • basisVec4 m) = z + s • basisVec4 m := by
      change projH4CLM ((z + t • basisVec4 0) + s • basisVec4 m) = _
      rw [map_add, map_smul, projH4CLM_basisVec4_ne_zero hm]
      change projH4 (z + t • basisVec4 0) + s • basisVec4 m = _
      rw [hp_wt]
    rw [h0, hpr]
  rw [hline]
  have hsh := hasDerivAt_shift_basisVec4 z m 0
  have h0s : z + (0 : ℝ) • basisVec4 m = z := by simp
  have hc' : HasFDerivAt c (fderiv ℝ c z) (z + (0 : ℝ) • basisVec4 m) := by
    rw [h0s]; exact hc.hasFDerivAt
  exact (hc'.comp_hasDerivAt 0 hsh).const_mul (t ^ k)

lemma pderiv4_zero_eq_of_line {F : Vec4 → ℝ} {z : Vec4}
    (hF : DifferentiableAt ℝ F z) {c₁ : ℝ} {φ : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ 0)
    (hfg : (fun t : ℝ => F (z + t • basisVec4 0)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => c₁ * t + t ^ 2 * φ t) :
    pderiv4 0 F z = c₁ := by
  refine pderiv4_eq_of_hasDerivAt hF ?_
  have hd1 : HasDerivAt (fun t : ℝ => c₁ * t) c₁ 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul c₁
  have ht2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hd2 : HasDerivAt (fun t : ℝ => t ^ 2 * φ t) 0 0 := by
    convert ht2.mul hφ.hasDerivAt using 1; simp
  have hd : HasDerivAt (fun t : ℝ => c₁ * t + t ^ 2 * φ t) c₁ 0 := by
    convert hd1.add hd2 using 1; ring
  exact hd.congr_of_eventuallyEq hfg

lemma pderiv4_zero_two_eq_of_line {F : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {z : Vec4} (hz : z ∈ U)
    {c₂ α : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hfg : (fun t : ℝ => F (z + t • basisVec4 0)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => c₂ * t ^ 2 * Real.exp (α * t) + t ^ 3 * ψ t) :
    pderiv4 0 (pderiv4 0 F) z = 2 * c₂ := by
  let γ : ℝ → Vec4 := fun t => z + t • basisVec4 0
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hz_γ : γ 0 ∈ U := by simpa [γ] using hz
  have hγ_U : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ_cont.continuousAt.preimage_mem_nhds (hU.mem_nhds hz_γ)
  let ψ' : ℝ → ℝ := fun t => fderiv ℝ ψ t 1
  have hψ_d : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t :=
    fun t => (hψ.differentiable (by norm_num) t).hasFDerivAt.hasDerivAt
  have hψ'_cd : ContDiff ℝ 1 ψ' :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hψ.fderiv_right (m := 1) (by norm_num))
  have hψ'_diff0 : DifferentiableAt ℝ ψ' 0 := hψ'_cd.differentiable one_ne_zero 0
  let p : ℝ → ℝ := fun t => c₂ * t ^ 2 * Real.exp (α * t) + t ^ 3 * ψ t
  let p' : ℝ → ℝ := fun t =>
    (2 * c₂ * t) * Real.exp (α * t) +
      t ^ 2 * (c₂ * α * Real.exp (α * t) + 3 * ψ t + t * ψ' t)
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (p' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => c₂ * s ^ 2) (c₂ * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul c₂
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (α * s)) (Real.exp (α * t) * (α * 1)) t :=
      ((hasDerivAt_id' t).const_mul α).exp
    have h3 : HasDerivAt (fun s : ℝ => s ^ 3) ((3 : ℕ) * t ^ (3 - 1)) t :=
      hasDerivAt_pow 3 t
    convert (h1.mul h2).add (h3.mul (hψ_d t)) using 1
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    dsimp only [p']
    ring
  have hF_d : ∀ t : ℝ, γ t ∈ U → HasDerivAt (fun s : ℝ => F (γ s)) (pderiv4 0 F (γ t)) t := by
    intro t htU
    have hdf : DifferentiableAt ℝ F (γ t) :=
      ((hF.contDiffAt (hU.mem_nhds htU)).differentiableAt (by norm_num))
    exact hdf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_shift_basisVec4 z 0 t)
  obtain ⟨W, hW_eq, hW_open, h0_W⟩ := eventually_nhds_iff.mp hfg
  have hev' : (fun t : ℝ => pderiv4 0 F (γ t)) =ᶠ[𝓝 (0 : ℝ)] p' := by
    filter_upwards [hW_open.mem_nhds h0_W, hγ_U] with t htW htU
    have hloc : (fun s : ℝ => F (γ s)) =ᶠ[𝓝 t] p :=
      Filter.eventually_of_mem (hW_open.mem_nhds htW) hW_eq
    exact (hF_d t htU).unique ((hp_deriv t).congr_of_eventuallyEq hloc)
  have hdpF : DifferentiableAt ℝ (pderiv4 0 F) z :=
    (contDiffAt_pderiv4 (n := 1) 0 (hF.contDiffAt (hU.mem_nhds hz))
      (by norm_num)).differentiableAt one_ne_zero
  refine pderiv4_eq_of_hasDerivAt hdpF ?_
  let φ₂ : ℝ → ℝ := fun t => c₂ * α * Real.exp (α * t) + 3 * ψ t + t * ψ' t
  have hφ₂_d : DifferentiableAt ℝ φ₂ 0 :=
    (((differentiableAt_id.const_mul α).exp.const_mul (c₂ * α)).add
      ((hψ.differentiable (by norm_num) 0).const_mul 3)).add
      (differentiableAt_id.fun_mul hψ'_diff0)
  have ha1 : HasDerivAt (fun t : ℝ => 2 * c₂ * t) (2 * c₂) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 * c₂)
  have ha2 : HasDerivAt (fun t : ℝ => Real.exp (α * t)) α 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul α).exp
  have hd_a : HasDerivAt (fun t : ℝ => (2 * c₂ * t) * Real.exp (α * t)) (2 * c₂) 0 := by
    convert ha1.mul ha2 using 1; simp
  have ht2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hd_b : HasDerivAt (fun t : ℝ => t ^ 2 * φ₂ t) 0 0 := by
    convert ht2.mul hφ₂_d.hasDerivAt using 1; simp
  have hd_p' : HasDerivAt p' (2 * c₂) 0 := by
    convert hd_a.add hd_b using 1; ring
  exact hd_p'.congr_of_eventuallyEq hev'

/-- Tangential Christoffel invariance on `{u = 0}`: for any `J : DoubleNullJetData4`, every
Christoffel component on `{u = 0}` whose inverse-metric row `σ` and indices `(a, b)` do not probe
non-vanishing transverse `u`-derivatives agrees with `stage0Gamma4 J z σ a b`. -/
lemma christoffel4_jet_tangential_eq_stage0 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 1 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) {σ a b : Fin 4}
    (hidx : (σ = 0 ∧ a ≠ 0 ∧ b ≠ 0) ∨
            (σ = 0 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))) ∨
            (σ = 1 ∧ a = 1 ∧ b = 1) ∨
            ((σ = 2 ∨ σ = 3) ∧ a ≠ 0 ∧ b ≠ 0)) :
    christoffel4 (jetDoubleNullMetric4 J) z σ a b = stage0Gamma4 J z σ a b := by
  let U := jetDoubleNullDomain4 v_lo v_hi J ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage0
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ).inter (isOpen_jetDoubleNullDomain4 hJ.toStage0)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J
  let h₂ := jetDoubleNullMetric4 J.toStage0
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun u => h₁ u p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun u => h₂ u p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage0 p q).mono hU_sub
  have h0_eq : ∀ u ∈ U, u 0 = 0 → h₁ u = h₂ u := by
    intro u _ hu0
    dsimp only [h₁, h₂]
    rw [jetDoubleNullMetric4_at_zero J hu0, jetDoubleNullMetric4_at_zero J.toStage0 hu0]
    rfl
  have hsub := christoffel4_sub_on_H_of_jet0_eq hU_open hc₁ hc₂ h0_eq hz_U hz0 σ a b
  dsimp only at hsub
  have hinv_z : (h₂ z)⁻¹ =
      doubleNullInvMat4 J.Ω₀ (fun _ => 0) (fun _ => 0) J.g22 J.g23 J.g33 z := by
    dsimp only [h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage0 hz0]
    dsimp only [DoubleNullJetData4.toStage0]
    exact inv_doubleNullMetric4 (ne_of_gt (hΩ₀_pos z hz)) (ne_of_gt (hdet0_pos z hz))
  have hd11 : pderiv4 0 (fun u => h₁ u 1 1 - h₂ u 1 1) z = 0 := by
    have hh2_0 : (fun u => h₂ u 1 1) = fun _ => 0 := by
      ext u; simp [h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage0, doubleNullMetric4,
        jetBeta2, jetBeta3]
    have hfn : (fun u => h₁ u 1 1 - h₂ u 1 1) = fun u => h₁ u 1 1 := by
      ext u; rw [congr_fun hh2_0 u, sub_zero]
    rw [hfn]
    exact pderiv4_zero_jet_one_one hJ hz hz0
  have h0_diff : christoffel4 h₁ z σ a b - christoffel4 h₂ z σ a b = 0 := by
    rw [hsub, hinv_z]
    rcases hidx with ⟨rfl, ha, hb⟩ | ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨(rfl | rfl), ha, hb⟩
    · simp [Fin.sum_univ_four, doubleNullInvMat4, ha, hb]
    · simp [Fin.sum_univ_four, doubleNullInvMat4, hd11]
    · simp [Fin.sum_univ_four, doubleNullInvMat4, hd11]
    · simp [Fin.sum_univ_four, doubleNullInvMat4, hd11]
    · simp [Fin.sum_univ_four, doubleNullInvMat4, ha, hb]
    · simp [Fin.sum_univ_four, doubleNullInvMat4, ha, hb]
  rw [sub_eq_zero.mp h0_diff]
  exact christoffel4_toStage0_on_H hJ hΩ₀_pos hdet0_pos hz hz0 σ a b

lemma diffAt_div4 {f g : Vec4 → ℝ} {z : Vec4}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hne : g z ≠ 0) :
    DifferentiableAt ℝ (fun w => f w / g w) z := by
  have hginv : DifferentiableAt ℝ (fun w => (g w)⁻¹) z :=
    (HasFDerivAt.comp z (hasDerivAt_inv hne).hasFDerivAt hg.hasFDerivAt).differentiableAt
  simpa only [div_eq_mul_inv] using hf.fun_mul hginv

lemma pderiv4_div_four_sq {P Ω : Vec4 → ℝ} {z : Vec4}
    (hP : DifferentiableAt ℝ P z) (hΩ : DifferentiableAt ℝ Ω z)
    (hΩ_ne : Ω z ≠ 0) (m : Fin 4) :
    pderiv4 m (fun w => P w / (4 * (Ω w) ^ 2)) z =
      (Ω z * pderiv4 m P z - 2 * P z * pderiv4 m Ω z) / (4 * (Ω z) ^ 3) := by
  have hden_d : DifferentiableAt ℝ (fun w => 4 * (Ω w) ^ 2) z :=
    (hΩ.pow 2).const_mul 4
  have hden_ne : 4 * (Ω z) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
  refine pderiv4_eq_of_hasDerivAt (diffAt_div4 hP hden_d hden_ne) ?_
  have hsh := hasDerivAt_shift_basisVec4 z m 0
  have h0s : z + (0 : ℝ) • basisVec4 m = z := by simp
  have hP' : HasFDerivAt P (fderiv ℝ P z) (z + (0 : ℝ) • basisVec4 m) := by
    rw [h0s]; exact hP.hasFDerivAt
  have hΩ' : HasFDerivAt Ω (fderiv ℝ Ω z) (z + (0 : ℝ) • basisVec4 m) := by
    rw [h0s]; exact hΩ.hasFDerivAt
  have hdP : HasDerivAt (fun t : ℝ => P (z + t • basisVec4 m)) (pderiv4 m P z) 0 :=
    hP'.comp_hasDerivAt 0 hsh
  have hdΩ : HasDerivAt (fun t : ℝ => Ω (z + t • basisVec4 m)) (pderiv4 m Ω z) 0 :=
    hΩ'.comp_hasDerivAt 0 hsh
  have hdDen : HasDerivAt (fun t : ℝ => 4 * (Ω (z + t • basisVec4 m)) ^ 2)
      (8 * Ω z * pderiv4 m Ω z) 0 := by
    convert (hdΩ.pow 2).const_mul 4 using 1
    simp [h0s]; ring
  have hdiv := hdP.div hdDen (by simpa [h0s] using hden_ne)
  simp only [h0s] at hdiv
  convert hdiv using 1
  field_simp [hΩ_ne]
  ring

/-! #### Chain Step E (`J.toStage1` vs `J.toStage0`, solving Stage 1 `b1` via `P_A = -(g_{AB} b1^B)`) -/

/-- Lowered Stage-1 torsion covector component `P_2 = -(g22 b12 + g23 b13)`. -/
def stage1P2 (J : DoubleNullJetData4) (w : Vec4) : ℝ :=
  -(J.g22 w * J.b12 w + J.g23 w * J.b13 w)

/-- Lowered Stage-1 torsion covector component `P_3 = -(g23 b12 + g33 b13)`. -/
def stage1P3 (J : DoubleNullJetData4) (w : Vec4) : ℝ :=
  -(J.g23 w * J.b12 w + J.g33 w * J.b13 w)

private def stage1DeltaGamma4 (J : DoubleNullJetData4) (w : Vec4) (σ a b : Fin 4) : ℝ :=
  if σ = 0 ∧ ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) then
    -stage1P2 J w / (4 * (J.Ω₀ w) ^ 2)
  else if σ = 0 ∧ ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) then
    -stage1P3 J w / (4 * (J.Ω₀ w) ^ 2)
  else if σ = 1 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) then
    stage1P2 J w / (4 * (J.Ω₀ w) ^ 2)
  else if σ = 1 ∧ ((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) then
    stage1P3 J w / (4 * (J.Ω₀ w) ^ 2)
  else if σ = 2 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) then
    -J.b12 w / 2
  else if σ = 3 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) then
    -J.b13 w / 2
  else 0

private lemma christoffel4_toStage1_sub_toStage0_on_H {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 1 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {w : Vec4} (hw : w ∈ cylH4 v_lo v_hi) (hw0 : w 0 = 0) (σ a b : Fin 4) :
    christoffel4 (jetDoubleNullMetric4 J.toStage1) w σ a b -
      christoffel4 (jetDoubleNullMetric4 J.toStage0) w σ a b =
      stage1DeltaGamma4 J w σ a b := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage1 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage0
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage1).inter (isOpen_jetDoubleNullDomain4 hJ.toStage0)
  have hw_U : w ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22_pos w hw) (hdet0_pos w hw),
     mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22_pos w hw) (hdet0_pos w hw)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hu => hu.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage1
  let h₂ := jetDoubleNullMetric4 J.toStage0
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun u => h₁ u p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage1 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun u => h₂ u p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage0 p q).mono hU_sub
  have h0_eq : ∀ u ∈ U, u 0 = 0 → h₁ u = h₂ u := by
    intro u _ hu0
    dsimp only [h₁, h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage1 hu0, jetDoubleNullMetric4_at_zero J.toStage0 hu0]
    rfl
  have hsub := christoffel4_sub_on_H_of_jet0_eq hU_open hc₁ hc₂ h0_eq hw_U hw0 σ a b
  dsimp only at hsub
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hpw : projH4 w = w := projH4_eq_self hw0
  have hP2_c : ContDiffOn ℝ 1 (fun u => stage1P2 J (projH4 u)) (cylH4 v_lo v_hi) :=
    ((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb12) |>.add
      ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb13))).neg
  have hP3_c : ContDiffOn ℝ 1 (fun u => stage1P3 J (projH4 u)) (cylH4 v_lo v_hi) :=
    ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb12) |>.add
      ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb13))).neg
  have hd0_12 : pderiv4 0 (fun u => h₁ u 1 2 - h₂ u 1 2) w = stage1P2 J w := by
    have hfn : (fun u => h₁ u 1 2 - h₂ u 1 2) = fun u => (u 0 : ℝ) * stage1P2 J (projH4 u) := by
      ext u
      simp [h₁, h₂, stage1P2, jetDoubleNullMetric4, DoubleNullJetData4.toStage1,
        DoubleNullJetData4.toStage0, doubleNullMetric4, jetBeta2, jetBeta3,
        jetGamma22, jetGamma23, jetGamma33]
      ring
    rw [hfn]
    simpa [hpw] using (pderiv4_of_u_mul hopen_cyl hP2_c w hw hw0).2 0
  have hd0_21 : pderiv4 0 (fun u => h₁ u 2 1 - h₂ u 2 1) w = stage1P2 J w := by
    have hfn : (fun u => h₁ u 2 1 - h₂ u 2 1) = fun u => h₁ u 1 2 - h₂ u 1 2 := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
    rw [hfn, hd0_12]
  have hd0_13 : pderiv4 0 (fun u => h₁ u 1 3 - h₂ u 1 3) w = stage1P3 J w := by
    have hfn : (fun u => h₁ u 1 3 - h₂ u 1 3) = fun u => (u 0 : ℝ) * stage1P3 J (projH4 u) := by
      ext u
      simp [h₁, h₂, stage1P3, jetDoubleNullMetric4, DoubleNullJetData4.toStage1,
        DoubleNullJetData4.toStage0, doubleNullMetric4, jetBeta2, jetBeta3,
        jetGamma22, jetGamma23, jetGamma33]
      ring
    rw [hfn]
    simpa [hpw] using (pderiv4_of_u_mul hopen_cyl hP3_c w hw hw0).2 0
  have hd0_31 : pderiv4 0 (fun u => h₁ u 3 1 - h₂ u 3 1) w = stage1P3 J w := by
    have hfn : (fun u => h₁ u 3 1 - h₂ u 3 1) = fun u => h₁ u 1 3 - h₂ u 1 3 := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
    rw [hfn, hd0_13]
  have hd0_11 : pderiv4 0 (fun u => h₁ u 1 1 - h₂ u 1 1) w = 0 := by
    have hfn : (fun u => h₁ u 1 1 - h₂ u 1 1) = fun u => h₁ u 1 1 := by
      ext u; simp [h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage0, doubleNullMetric4,
        jetBeta2, jetBeta3]
    rw [hfn]
    exact pderiv4_zero_jet_one_one hJ.toStage1 hw hw0
  have hd0_all : ∀ p q : Fin 4,
      pderiv4 0 (fun u => h₁ u p q - h₂ u p q) w =
        if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then stage1P2 J w
        else if (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then stage1P3 J w
        else 0 := by
    intro p q
    by_cases h12 : (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1)
    · rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hd0_12, hd0_21]
    · simp only [h12, ↓reduceIte]
      by_cases h13 : (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1)
      · rcases h13 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hd0_13, hd0_31]
      · simp only [h13, ↓reduceIte]
        by_cases h11 : p = 1 ∧ q = 1
        · rcases h11 with ⟨rfl, rfl⟩; exact hd0_11
        · have hfn : (fun u => h₁ u p q - h₂ u p q) = fun _ => 0 := by
            ext u
            fin_cases p <;> fin_cases q <;>
              (try exact False.elim (h12 (by decide))) <;>
              (try exact False.elim (h13 (by decide))) <;>
              (try exact False.elim (h11 (by decide))) <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h₁, h₂,
                jetDoubleNullMetric4, doubleNullMetric4, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
                jetOmega4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33,
                DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0, sub_self]
          rw [hfn, pderiv4_const]
  have hinv_w : (h₂ w)⁻¹ =
      doubleNullInvMat4 J.Ω₀ (fun _ => 0) (fun _ => 0) J.g22 J.g23 J.g33 w := by
    dsimp only [h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage0 hw0]
    dsimp only [DoubleNullJetData4.toStage0]
    exact inv_doubleNullMetric4 (ne_of_gt (hΩ₀_pos w hw)) (ne_of_gt (hdet0_pos w hw))
  have hΩ_ne : J.Ω₀ w ≠ 0 := ne_of_gt (hΩ₀_pos w hw)
  have hdet_ne : J.g22 w * J.g33 w - (J.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos w hw)
  have hdet_ne' : J.g33 w * J.g22 w - (J.g23 w) ^ 2 ≠ 0 := by
    rw [mul_comm (J.g33 w)]; exact hdet_ne
  rw [hsub, hinv_w]
  simp only [hd0_all]
  unfold stage1DeltaGamma4
  fin_cases σ <;> fin_cases a <;> fin_cases b <;>
    simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  all_goals
    try unfold stage1P2 stage1P3
    field_simp [hΩ_ne, hdet_ne, hdet_ne']
  all_goals ring

private lemma pderiv4_zero_christoffel4_toStage1_sub_toStage0_row0
    {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) :
    pderiv4 0 (fun w => christoffel4 (jetDoubleNullMetric4 J.toStage1) w 0 1 1 -
      christoffel4 (jetDoubleNullMetric4 J.toStage0) w 0 1 1) z = 0 ∧
    pderiv4 0 (fun w => christoffel4 (jetDoubleNullMetric4 J.toStage1) w 0 2 1 -
      christoffel4 (jetDoubleNullMetric4 J.toStage0) w 0 2 1) z =
      -(J.b12 z * pderiv4 1 J.g22 z + J.b13 z * pderiv4 1 J.g23 z) / (4 * (J.Ω₀ z) ^ 2) ∧
    pderiv4 0 (fun w => christoffel4 (jetDoubleNullMetric4 J.toStage1) w 0 3 1 -
      christoffel4 (jetDoubleNullMetric4 J.toStage0) w 0 3 1) z =
      -(J.b12 z * pderiv4 1 J.g23 z + J.b13 z * pderiv4 1 J.g33 z) / (4 * (J.Ω₀ z) ^ 2) := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage1 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage0
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage1).inter (isOpen_jetDoubleNullDomain4 hJ.toStage0)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage1
  let h₂ := jetDoubleNullMetric4 J.toStage0
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage1 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage0 p q).mono hU_sub
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage1) hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage0) hΩ₀_pos hw.2
  have hF_diff : ∀ ν : Fin 4,
      DifferentiableAt ℝ (fun w => christoffel4 h₁ w 0 ν 1 - christoffel4 h₂ w 0 ν 1) z :=
    fun ν =>
      (((contDiffOn_christoffel4_nat 1 hU_open (fun p q => (hc₁ p q).of_le (by norm_num)) hdet₁
          0 ν 1).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero).sub
      (((contDiffOn_christoffel4_nat 1 hU_open (fun p q => (hc₂ p q).of_le (by norm_num)) hdet₂
          0 ν 1).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero)
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  let Q1 : Vec4 → ℝ := fun y =>
    J.g22 y * (J.b12 y) ^ 2 + 2 * J.g23 y * J.b12 y * J.b13 y + J.g33 y * (J.b13 y) ^ 2
  have hQ1_d : DifferentiableAt ℝ Q1 z := by
    have hc : ContDiffOn ℝ 2 Q1 (cylH4 v_lo v_hi) :=
      ((hJ.hg22.mul (hJ.hb12.pow 2)).add
        (((contDiffOn_const.mul hJ.hg23).mul hJ.hb12).mul hJ.hb13)).add
        (hJ.hg33.mul (hJ.hb13.pow 2))
    exact (hc.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hP2_d : DifferentiableAt ℝ (stage1P2 J) z :=
    (((hJ.hg22.mul hJ.hb12).add (hJ.hg23.mul hJ.hb13)).neg.contDiffAt
      (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hP3_d : DifferentiableAt ℝ (stage1P3 J) z :=
    (((hJ.hg23.mul hJ.hb12).add (hJ.hg33.mul hJ.hb13)).neg.contDiffAt
      (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg22_d : DifferentiableAt ℝ J.g22 z :=
    (hJ.hg22.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg23_d : DifferentiableAt ℝ J.g23 z :=
    (hJ.hg23.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg33_d : DifferentiableAt ℝ J.g33 z :=
    (hJ.hg33.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  -- Monomial representation of `h₁ u p q` for `p, q ∈ {1, 2, 3}`:
  have hh1_11 : (fun u => h₁ u 1 1) = fun u => (u 0 : ℝ) ^ 2 * Q1 (projH4 u) := by
    ext u; simp [h₁, Q1, jetDoubleNullMetric4, DoubleNullJetData4.toStage1, doubleNullMetric4,
      jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]; ring
  have hh1_12 : (fun u => h₁ u 1 2) = fun u => (u 0 : ℝ) ^ 1 * stage1P2 J (projH4 u) := by
    ext u; simp [h₁, stage1P2, jetDoubleNullMetric4, DoubleNullJetData4.toStage1,
      doubleNullMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23]; ring
  have hh1_21 : (fun u => h₁ u 2 1) = fun u => (u 0 : ℝ) ^ 1 * stage1P2 J (projH4 u) := by
    ext u; rw [← congr_fun hh1_12 u]; simp [h₁, jetDoubleNullMetric4, doubleNullMetric4]
  have hh1_13 : (fun u => h₁ u 1 3) = fun u => (u 0 : ℝ) ^ 1 * stage1P3 J (projH4 u) := by
    ext u; simp [h₁, stage1P3, jetDoubleNullMetric4, DoubleNullJetData4.toStage1,
      doubleNullMetric4, jetBeta2, jetBeta3, jetGamma23, jetGamma33]; ring
  have hh1_31 : (fun u => h₁ u 3 1) = fun u => (u 0 : ℝ) ^ 1 * stage1P3 J (projH4 u) := by
    ext u; rw [← congr_fun hh1_13 u]; simp [h₁, jetDoubleNullMetric4, doubleNullMetric4]
  have hh1_22 : (fun u => h₁ u 2 2) = fun u => (u 0 : ℝ) ^ 0 * J.g22 (projH4 u) := by
    ext u; simp [h₁, jetDoubleNullMetric4, DoubleNullJetData4.toStage1, doubleNullMetric4,
      jetGamma22]
  have hh1_23 : (fun u => h₁ u 2 3) = fun u => (u 0 : ℝ) ^ 0 * J.g23 (projH4 u) := by
    ext u; simp [h₁, jetDoubleNullMetric4, DoubleNullJetData4.toStage1, doubleNullMetric4,
      jetGamma23]
  have hh1_32 : (fun u => h₁ u 3 2) = fun u => (u 0 : ℝ) ^ 0 * J.g23 (projH4 u) := by
    ext u; simp [h₁, jetDoubleNullMetric4, DoubleNullJetData4.toStage1, doubleNullMetric4,
      jetGamma23]
  have hh1_33 : (fun u => h₁ u 3 3) = fun u => (u 0 : ℝ) ^ 0 * J.g33 (projH4 u) := by
    ext u; simp [h₁, jetDoubleNullMetric4, DoubleNullJetData4.toStage1, doubleNullMetric4,
      jetGamma33]
  -- `christoffel4 h₂ w 0 ν 1 = 0` on `U` for all `ν ≠ 0`:
  have hΓ2_0 : ∀ {w : Vec4}, w ∈ U → ∀ {ν : Fin 4}, ν ≠ 0 → christoffel4 h₂ w 0 ν 1 = 0 := by
    intro w hw ν hν
    have hp := projH4_mem_cylH4.mpr (hU_sub hw)
    have hΩ2 : jetOmega4 J.toStage0 w ≠ 0 :=
      ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
    have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage0) (β2 := jetBeta2 J.toStage0)
      (β3 := jetBeta3 J.toStage0) (γ22 := jetGamma22 J.toStage0) (γ23 := jetGamma23 J.toStage0)
      (γ33 := jetGamma33 J.toStage0) (z := w) hΩ2 (ne_of_gt hw.2.2.2)
    change (h₂ w)⁻¹ = _ at hinv2
    have hh2_11 : (fun u => h₂ u 1 1) = fun _ => 0 := by
      ext u; simp [h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage0, doubleNullMetric4,
        jetBeta2, jetBeta3]
    have hh2_ν1 : (fun u => h₂ u ν 1) = fun _ => 0 := by
      ext u; fin_cases ν <;> (try contradiction) <;>
        simp [h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage0, doubleNullMetric4,
          jetBeta2, jetBeta3]
    have hh2_1ν : (fun u => h₂ u 1 ν) = fun _ => 0 := by
      ext u; fin_cases ν <;> (try contradiction) <;>
        simp [h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage0, doubleNullMetric4,
          jetBeta2, jetBeta3]
    unfold christoffel4
    rw [hinv2]
    simp only [Fin.sum_univ_four, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, jetBeta2, jetBeta3,
      DoubleNullJetData4.toStage0, mul_zero, zero_mul, add_zero, zero_add,
      hh2_11, hh2_ν1, hh2_1ν, pderiv4_const, sub_self]
  -- Row 0 of `(h₁ (z + t • basisVec4 0))⁻¹` for `z + t • basisVec4 0 ∈ U`:
  let γ : ℝ → Vec4 := fun t => z + t • basisVec4 0
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_U : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ_cont.continuousAt.preimage_mem_nhds (hU_open.mem_nhds (by simpa [γ] using hz_U))
  have hpz : projH4 z = z := projH4_eq_self hz0
  have hinv1_line : ∀ {t : ℝ}, γ t ∈ U →
      (h₁ (γ t))⁻¹ 0 0 = 0 ∧
      (h₁ (γ t))⁻¹ 0 1 = -(1 / (2 * (J.Ω₀ z) ^ 2)) ∧
      (h₁ (γ t))⁻¹ 0 2 = -(1 / (2 * (J.Ω₀ z) ^ 2)) * (t * J.b12 z) ∧
      (h₁ (γ t))⁻¹ 0 3 = -(1 / (2 * (J.Ω₀ z) ^ 2)) * (t * J.b13 z) := by
    intro t htU
    have hp : projH4 (γ t) = z := by simp [γ, projH4_add_smul_basis0, hpz]
    have hΩ1 : jetOmega4 J.toStage1 (γ t) ≠ 0 := by
      have hmem : projH4 (γ t) ∈ cylH4 v_lo v_hi := by rw [hp]; exact hz
      exact ne_of_gt (mul_pos (hΩ₀_pos _ hmem) (Real.exp_pos _))
    have hinv1 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage1) (β2 := jetBeta2 J.toStage1)
      (β3 := jetBeta3 J.toStage1) (γ22 := jetGamma22 J.toStage1) (γ23 := jetGamma23 J.toStage1)
      (γ33 := jetGamma33 J.toStage1) (z := γ t) hΩ1 (ne_of_gt htU.1.2.2)
    change (h₁ (γ t))⁻¹ = _ at hinv1
    rw [hinv1]
    simp [γ, doubleNullInvMat4, jetOmega4, jetBeta2, jetBeta3, DoubleNullJetData4.toStage1,
      projH4_add_smul_basis0, hpz, basisVec4_apply, hz0]
  refine ⟨?_, ?_, ?_⟩
  · refine pderiv4_zero_eq_of_line (hF_diff 1)
      (φ := fun t => -(1 / (4 * (J.Ω₀ z) ^ 2)) *
        (pderiv4 1 Q1 z + J.b12 z * (2 * pderiv4 1 (stage1P2 J) z - t * pderiv4 2 Q1 z) +
          J.b13 z * (2 * pderiv4 1 (stage1P3 J) z - t * pderiv4 3 Q1 z)))
      (by fun_prop) ?_
    filter_upwards [hγ_U] with t htU
    rw [hΓ2_0 htU (by decide : (1 : Fin 4) ≠ 0), sub_zero]
    obtain ⟨hi0, hi1, hi2, hi3⟩ := hinv1_line htU
    unfold christoffel4
    simp only [Fin.sum_univ_four]
    change (1 / 2 : ℝ) * _ = _
    rw [hi0, hi1, hi2, hi3, hh1_11, hh1_12, hh1_13]
    rw [pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hQ1_d (by decide : (1 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hQ1_d (by decide : (2 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hQ1_d (by decide : (3 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP2_d (by decide : (1 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP3_d (by decide : (1 : Fin 4) ≠ 0) t]
    ring
  · refine pderiv4_zero_eq_of_line (hF_diff 2)
      (φ := fun _ => -(1 / (4 * (J.Ω₀ z) ^ 2)) *
        (pderiv4 2 Q1 z + J.b13 z * (pderiv4 2 (stage1P3 J) z - pderiv4 3 (stage1P2 J) z)))
      (by fun_prop) ?_
    filter_upwards [hγ_U] with t htU
    rw [hΓ2_0 htU (by decide : (2 : Fin 4) ≠ 0), sub_zero]
    obtain ⟨hi0, hi1, hi2, hi3⟩ := hinv1_line htU
    unfold christoffel4
    simp only [Fin.sum_univ_four]
    change (1 / 2 : ℝ) * _ = _
    rw [hi0, hi1, hi2, hi3, hh1_11, hh1_12, hh1_21, hh1_13, hh1_22, hh1_23]
    rw [pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hQ1_d (by decide : (2 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP2_d (by decide : (1 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP2_d (by decide : (2 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP2_d (by decide : (3 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP3_d (by decide : (2 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 0 hz0 hg22_d (by decide : (1 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 0 hz0 hg23_d (by decide : (1 : Fin 4) ≠ 0) t]
    ring
  · refine pderiv4_zero_eq_of_line (hF_diff 3)
      (φ := fun _ => -(1 / (4 * (J.Ω₀ z) ^ 2)) *
        (pderiv4 3 Q1 z + J.b12 z * (pderiv4 3 (stage1P2 J) z - pderiv4 2 (stage1P3 J) z)))
      (by fun_prop) ?_
    filter_upwards [hγ_U] with t htU
    rw [hΓ2_0 htU (by decide : (3 : Fin 4) ≠ 0), sub_zero]
    obtain ⟨hi0, hi1, hi2, hi3⟩ := hinv1_line htU
    unfold christoffel4
    simp only [Fin.sum_univ_four]
    change (1 / 2 : ℝ) * _ = _
    rw [hi0, hi1, hi2, hi3, hh1_11, hh1_12, hh1_13, hh1_31, hh1_32, hh1_33]
    rw [pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hQ1_d (by decide : (3 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP3_d (by decide : (1 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP3_d (by decide : (2 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP3_d (by decide : (3 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP2_d (by decide : (3 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 0 hz0 hg23_d (by decide : (1 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 0 hz0 hg33_d (by decide : (1 : Fin 4) ≠ 0) t]
    ring

/-- **Chain Step E (`J.toStage1` vs `J.toStage0` along `{u = 0}`)**:
Introducing Stage-1 torsion `(b12, b13)` leaves `Ric_{1 1}` invariant (`0`) and shifts `Ric_{1 2}`
and `Ric_{1 3}` by two completely decoupled scalar linear `v`-transport operators in
`stage1P2 J = -(g22 b12 + g23 b13)` and `stage1P3 J = -(g23 b12 + g33 b13)`. -/
theorem ricci4_jet_toStage1_sub_toStage0 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) :
    ricci4 (jetDoubleNullMetric4 J.toStage1) z 1 1 -
      ricci4 (jetDoubleNullMetric4 J.toStage0) z 1 1 = 0 ∧
    ricci4 (jetDoubleNullMetric4 J.toStage1) z 1 2 -
      ricci4 (jetDoubleNullMetric4 J.toStage0) z 1 2 =
      (1 / (4 * (J.Ω₀ z) ^ 2)) *
        (pderiv4 1 (stage1P2 J) z +
          (-2 * pderiv4 1 J.Ω₀ z / J.Ω₀ z +
            (J.g33 z * pderiv4 1 J.g22 z + J.g22 z * pderiv4 1 J.g33 z -
              2 * J.g23 z * pderiv4 1 J.g23 z) /
            (2 * (J.g22 z * J.g33 z - (J.g23 z) ^ 2))) * stage1P2 J z) ∧
    ricci4 (jetDoubleNullMetric4 J.toStage1) z 1 3 -
      ricci4 (jetDoubleNullMetric4 J.toStage0) z 1 3 =
      (1 / (4 * (J.Ω₀ z) ^ 2)) *
        (pderiv4 1 (stage1P3 J) z +
          (-2 * pderiv4 1 J.Ω₀ z / J.Ω₀ z +
            (J.g33 z * pderiv4 1 J.g22 z + J.g22 z * pderiv4 1 J.g33 z -
              2 * J.g23 z * pderiv4 1 J.g23 z) /
            (2 * (J.g22 z * J.g33 z - (J.g23 z) ^ 2))) * stage1P3 J z) := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage1 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage0
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage1).inter (isOpen_jetDoubleNullDomain4 hJ.toStage0)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage1
  let h₂ := jetDoubleNullMetric4 J.toStage0
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage1 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage0 p q).mono hU_sub
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage1) hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage0) hΩ₀_pos hw.2
  have hΔΓ_on_H : ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b - christoffel4 h₂ w σ a b = stage1DeltaGamma4 J w σ a b :=
    fun w hw hw0 σ a b =>
      christoffel4_toStage1_sub_toStage0_on_H (hJ.of_le (by norm_num)) hΩ₀_pos hg22_pos hdet0_pos
        (hU_sub hw) hw0 σ a b
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hΩ_d : DifferentiableAt ℝ J.Ω₀ z :=
    (hJ.hΩ₀.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hP2_d : DifferentiableAt ℝ (stage1P2 J) z :=
    (((hJ.hg22.mul hJ.hb12).add (hJ.hg23.mul hJ.hb13)).neg.contDiffAt
      (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hP3_d : DifferentiableAt ℝ (stage1P3 J) z :=
    (((hJ.hg23.mul hJ.hb12).add (hJ.hg33.mul hJ.hb13)).neg.contDiffAt
      (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hb12_d : DifferentiableAt ℝ J.b12 z :=
    (hJ.hb12.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hb13_d : DifferentiableAt ℝ J.b13 z :=
    (hJ.hb13.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hΩ_ne : J.Ω₀ z ≠ 0 := ne_of_gt (hΩ₀_pos z hz)
  have hdet_ne : J.g22 z * J.g33 z - (J.g23 z) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos z hz)
  have hdet_ne' : J.g33 z * J.g22 z - (J.g23 z) ^ 2 ≠ 0 := by
    rw [mul_comm (J.g33 z)]; exact hdet_ne
  have hden_d : DifferentiableAt ℝ (fun w => 4 * (J.Ω₀ w) ^ 2) z := (hΩ_d.pow 2).const_mul 4
  have hden_ne : 4 * (J.Ω₀ z) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
  have hΔΓ_diff : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => stage1DeltaGamma4 J w σ a b) z := by
    intro σ a b
    fin_cases σ <;> fin_cases a <;> fin_cases b <;>
      simp only [stage1DeltaGamma4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
        or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
    all_goals
      first
      | exact differentiableAt_const 0
      | exact diffAt_div4 hP2_d.neg hden_d hden_ne
      | exact diffAt_div4 hP3_d.neg hden_d hden_ne
      | exact diffAt_div4 hP2_d hden_d hden_ne
      | exact diffAt_div4 hP3_d hden_d hden_ne
      | exact diffAt_div4 hb12_d.neg (differentiableAt_const 2) two_ne_zero
      | exact diffAt_div4 hb13_d.neg (differentiableAt_const 2) two_ne_zero
  obtain ⟨hp0_11, hp0_21, hp0_31⟩ :=
    pderiv4_zero_christoffel4_toStage1_sub_toStage0_row0 hJ hΩ₀_pos hg22_pos hdet0_pos hz hz0
  have hΓ2_eq : ∀ σ a b : Fin 4, christoffel4 h₂ z σ a b = stage0Gamma4 J z σ a b :=
    fun σ a b => christoffel4_toStage0_on_H (hJ.of_le (by norm_num)) hΩ₀_pos hdet0_pos hz hz0 σ a b
  have hΔ_tr1 : ∀ (ν σ : Fin 4), pderiv4 ν (fun w => stage1DeltaGamma4 J w σ σ 1) z = 0 := by
    intro ν σ
    have hfn : (fun w => stage1DeltaGamma4 J w σ σ 1) = fun _ => 0 := by
      ext w; fin_cases σ <;> simp [stage1DeltaGamma4]
    rw [hfn, pderiv4_const]
  refine ⟨?_, ?_, ?_⟩
  · rw [ricci4_sub_of_deltaGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂ hΔΓ_on_H hz_U hz0 hΔΓ_diff
      1 (by decide : (1 : Fin 4) ≠ 0)]
    have hc_0 : ∀ c : Fin 4, c ≠ 0 → pderiv4 c (fun w => stage1DeltaGamma4 J w c 1 1) z = 0 := by
      intro c hc
      have hfn : (fun w => stage1DeltaGamma4 J w c 1 1) = fun _ => 0 := by
        ext w; fin_cases c <;> (try contradiction) <;> simp [stage1DeltaGamma4]
      rw [hfn, pderiv4_const]
    rw [hp0_11, hc_0 1 (by decide), hc_0 2 (by decide), hc_0 3 (by decide),
      Fin.sum_univ_four, hΔ_tr1 1 0, hΔ_tr1 1 1, hΔ_tr1 1 2, hΔ_tr1 1 3]
    simp only [Fin.sum_univ_four, hΓ2_eq, stage1DeltaGamma4, stage0Gamma4, stage0MetricDeriv4,
      doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  · rw [ricci4_sub_of_deltaGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂ hΔΓ_on_H hz_U hz0 hΔΓ_diff
      1 (by decide : (2 : Fin 4) ≠ 0)]
    have hc_1 : pderiv4 1 (fun w => stage1DeltaGamma4 J w 1 2 1) z =
        (J.Ω₀ z * pderiv4 1 (stage1P2 J) z - 2 * stage1P2 J z * pderiv4 1 J.Ω₀ z) /
          (4 * (J.Ω₀ z) ^ 3) := by
      have hfn : (fun w => stage1DeltaGamma4 J w 1 2 1) =
          fun w => stage1P2 J w / (4 * (J.Ω₀ w) ^ 2) := by
        ext w; simp [stage1DeltaGamma4]
      rw [hfn, pderiv4_div_four_sq hP2_d hΩ_d hΩ_ne 1]
    have hc_2 : pderiv4 2 (fun w => stage1DeltaGamma4 J w 2 2 1) z = 0 := by
      have hfn : (fun w => stage1DeltaGamma4 J w 2 2 1) = fun _ => 0 := by
        ext w; simp [stage1DeltaGamma4]
      rw [hfn, pderiv4_const]
    have hc_3 : pderiv4 3 (fun w => stage1DeltaGamma4 J w 3 2 1) z = 0 := by
      have hfn : (fun w => stage1DeltaGamma4 J w 3 2 1) = fun _ => 0 := by
        ext w; simp [stage1DeltaGamma4]
      rw [hfn, pderiv4_const]
    rw [hp0_21, hc_1, hc_2, hc_3,
      Fin.sum_univ_four, hΔ_tr1 2 0, hΔ_tr1 2 1, hΔ_tr1 2 2, hΔ_tr1 2 3]
    set dP2 := pderiv4 1 (stage1P2 J) z
    simp only [Fin.sum_univ_four, hΓ2_eq, stage1DeltaGamma4, stage0Gamma4, stage0MetricDeriv4,
      doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
    try unfold stage1P2 stage1P3
    field_simp [hΩ_ne, hdet_ne, hdet_ne']
    ring
  · rw [ricci4_sub_of_deltaGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂ hΔΓ_on_H hz_U hz0 hΔΓ_diff
      1 (by decide : (3 : Fin 4) ≠ 0)]
    have hc_1 : pderiv4 1 (fun w => stage1DeltaGamma4 J w 1 3 1) z =
        (J.Ω₀ z * pderiv4 1 (stage1P3 J) z - 2 * stage1P3 J z * pderiv4 1 J.Ω₀ z) /
          (4 * (J.Ω₀ z) ^ 3) := by
      have hfn : (fun w => stage1DeltaGamma4 J w 1 3 1) =
          fun w => stage1P3 J w / (4 * (J.Ω₀ w) ^ 2) := by
        ext w; simp [stage1DeltaGamma4]
      rw [hfn, pderiv4_div_four_sq hP3_d hΩ_d hΩ_ne 1]
    have hc_2 : pderiv4 2 (fun w => stage1DeltaGamma4 J w 2 3 1) z = 0 := by
      have hfn : (fun w => stage1DeltaGamma4 J w 2 3 1) = fun _ => 0 := by
        ext w; simp [stage1DeltaGamma4]
      rw [hfn, pderiv4_const]
    have hc_3 : pderiv4 3 (fun w => stage1DeltaGamma4 J w 3 3 1) z = 0 := by
      have hfn : (fun w => stage1DeltaGamma4 J w 3 3 1) = fun _ => 0 := by
        ext w; simp [stage1DeltaGamma4]
      rw [hfn, pderiv4_const]
    rw [hp0_31, hc_1, hc_2, hc_3,
      Fin.sum_univ_four, hΔ_tr1 3 0, hΔ_tr1 3 1, hΔ_tr1 3 2, hΔ_tr1 3 3]
    set dP3 := pderiv4 1 (stage1P3 J) z
    simp only [Fin.sum_univ_four, hΓ2_eq, stage1DeltaGamma4, stage0Gamma4, stage0MetricDeriv4,
      doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
    try unfold stage1P2 stage1P3
    field_simp [hΩ_ne, hdet_ne, hdet_ne']
    ring

end TruthMines.SubextremalKerrHorizonGluing
