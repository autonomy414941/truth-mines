module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NullJetData

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! #### Stage Truncations and Algebraic Higher-Jet Perturbations (Stages 4, 5a, 7, 8) -/

def DoubleNullJetData4.toStage0 (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  { Ω₀ := J.Ω₀, g22 := J.g22, g23 := J.g23, g33 := J.g33 }

def DoubleNullJetData4.toStage1 (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  { Ω₀ := J.Ω₀, g22 := J.g22, g23 := J.g23, g33 := J.g33, b12 := J.b12, b13 := J.b13 }

def DoubleNullJetData4.toStage2 (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  { Ω₀ := J.Ω₀, g22 := J.g22, g23 := J.g23, g33 := J.g33, b12 := J.b12, b13 := J.b13,
    k22 := J.k22, k23 := J.k23, k33 := J.k33 }

def DoubleNullJetData4.toStage3 (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  { Ω₀ := J.Ω₀, g22 := J.g22, g23 := J.g23, g33 := J.g33, b12 := J.b12, b13 := J.b13,
    k22 := J.k22, k23 := J.k23, k33 := J.k33, w1 := J.w1 }

def DoubleNullJetData4.toStage4 (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  { Ω₀ := J.Ω₀, g22 := J.g22, g23 := J.g23, g33 := J.g33, b12 := J.b12, b13 := J.b13,
    k22 := J.k22, k23 := J.k23, k33 := J.k33, w1 := J.w1, b22 := J.b22, b23 := J.b23 }

def DoubleNullJetData4.toStage5 (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  { Ω₀ := J.Ω₀, g22 := J.g22, g23 := J.g23, g33 := J.g33, b12 := J.b12, b13 := J.b13,
    k22 := J.k22, k23 := J.k23, k33 := J.k33, w1 := J.w1, b22 := J.b22, b23 := J.b23,
    h22 := J.h22, h23 := J.h23, h33 := J.h33 }

def DoubleNullJetData4.toStage6 (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  { Ω₀ := J.Ω₀, g22 := J.g22, g23 := J.g23, g33 := J.g33, b12 := J.b12, b13 := J.b13,
    k22 := J.k22, k23 := J.k23, k33 := J.k33, w1 := J.w1, b22 := J.b22, b23 := J.b23,
    h22 := J.h22, h23 := J.h23, h33 := J.h33, w2 := J.w2 }

lemma JetDataContDiffOn4.toStage0 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi J.toStage0 :=
  ⟨hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma JetDataContDiffOn4.toStage1 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi J.toStage1 :=
  ⟨hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33, hJ.hb12, hJ.hb13,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma JetDataContDiffOn4.toStage2 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi J.toStage2 :=
  ⟨hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33, hJ.hb12, hJ.hb13, hJ.hk22, hJ.hk23, hJ.hk33,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma JetDataContDiffOn4.toStage3 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi J.toStage3 :=
  ⟨hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33, hJ.hb12, hJ.hb13, hJ.hk22, hJ.hk23, hJ.hk33, hJ.hw1,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma JetDataContDiffOn4.toStage4 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi J.toStage4 :=
  ⟨hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33, hJ.hb12, hJ.hb13, hJ.hk22, hJ.hk23, hJ.hk33, hJ.hw1,
    hJ.hb22, hJ.hb23, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma JetDataContDiffOn4.toStage5 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi J.toStage5 :=
  ⟨hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33, hJ.hb12, hJ.hb13, hJ.hk22, hJ.hk23, hJ.hk33, hJ.hw1,
    hJ.hb22, hJ.hb23, hJ.hh22, hJ.hh23, hJ.hh33,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma JetDataContDiffOn4.toStage6 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi J.toStage6 :=
  ⟨hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33, hJ.hb12, hJ.hb13, hJ.hk22, hJ.hk23, hJ.hk33, hJ.hw1,
    hJ.hb22, hJ.hb23, hJ.hh22, hJ.hh23, hJ.hh33, hJ.hw2,
    contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma projH4_add_smul_basis0 (w : Vec4) (t : ℝ) :
    projH4 (w + t • basisVec4 0) = projH4 w := by
  ext i; fin_cases i <;> simp [projH4_eq_mkVec4, basisVec4_apply]

private lemma pderiv4_coord0 (m : Fin 4) (u : Vec4) :
    pderiv4 m (fun w : Vec4 => (w 0 : ℝ)) u = if m = 0 then 1 else 0 := by
  have h := pderiv4_sub_const_coord4 0 m 0 u
  simpa [eq_comm] using h

/-- General `u²`-factor vanishing and second `u`-derivative identity along `{u = 0}`. -/
lemma jet_of_u_sq_mul {f : Vec4 → ℝ} {U : Set Vec4} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) :
    let g : Vec4 → ℝ := fun w => (w 0) ^ 2 * f w
    (∀ w ∈ U, w 0 = 0 → g w = 0 ∧ ∀ a : Fin 4, pderiv4 a g w = 0) ∧
    (∀ z ∈ U, z 0 = 0 → pderiv4 0 (pderiv4 0 g) z = 2 * f z) := by
  intro g
  have hu_diff : ∀ u : Vec4, DifferentiableAt ℝ (fun w : Vec4 => (w 0 : ℝ)) u :=
    fun u => (coordCLM4 0).differentiableAt
  have hu2_diff : ∀ u : Vec4, DifferentiableAt ℝ (fun w : Vec4 => (w 0 : ℝ) ^ 2) u := fun u => by
    have hsq : (fun w : Vec4 => (w 0 : ℝ) ^ 2) = fun w => (w 0 : ℝ) * (w 0 : ℝ) := by
      ext w; ring
    rw [hsq]; exact (hu_diff u).fun_mul (hu_diff u)
  have hpu2 : ∀ (a : Fin 4) (u : Vec4),
      pderiv4 a (fun w : Vec4 => (w 0 : ℝ) ^ 2) u = if a = 0 then 2 * u 0 else 0 := by
    intro a u
    have hsq : (fun w : Vec4 => (w 0 : ℝ) ^ 2) = fun w => (w 0 : ℝ) * (w 0 : ℝ) := by
      ext w; ring
    rw [hsq, pderiv4_mul (hu_diff u) (hu_diff u) a, pderiv4_coord0 a u]
    by_cases ha : a = 0
    · simp [ha]; ring
    · simp [ha]
  have hpg : ∀ (a : Fin 4), ∀ u ∈ U,
      pderiv4 a g u = (if a = 0 then 2 * u 0 * f u else 0) + (u 0) ^ 2 * pderiv4 a f u := by
    intro a u hu
    have hdf : DifferentiableAt ℝ f u :=
      ((hf.contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num))
    dsimp [g]
    rw [pderiv4_mul (hu2_diff u) hdf a, hpu2 a u]
    by_cases ha : a = 0 <;> simp [ha]
  refine ⟨fun w hw hw0 => ⟨by simp [g, hw0], fun a => by simp [hpg a w hw, hw0]⟩, ?_⟩
  intro z hz hz0
  have hev : pderiv4 0 g =ᶠ[𝓝 z] fun u => 2 * (u 0 : ℝ) * f u + (u 0 : ℝ) ^ 2 * pderiv4 0 f u := by
    filter_upwards [hU.mem_nhds hz] with u hu
    simpa using hpg 0 u hu
  rw [pderiv4_eq_of_eventuallyEq hev 0]
  have hdf : DifferentiableAt ℝ f z :=
    ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num))
  have hdpf : DifferentiableAt ℝ (pderiv4 0 f) z :=
    (contDiffAt_pderiv4 (n := 1) 0 (hf.contDiffAt (hU.mem_nhds hz))
      (by norm_num)).differentiableAt one_ne_zero
  have hd2u : DifferentiableAt ℝ (fun u : Vec4 => 2 * (u 0 : ℝ)) z :=
    (hu_diff z).const_mul 2
  rw [pderiv4_add (hd2u.fun_mul hdf) ((hu2_diff z).fun_mul hdpf) 0,
    pderiv4_mul hd2u hdf 0, pderiv4_mul (hu2_diff z) hdpf 0,
    pderiv4_const_mul (hu_diff z) 2 0, pderiv4_coord0 0 z, hpu2 0 z, hz0]
  simp

/-- General `u³`-factor 2-jet vanishing and third `u`-derivative identity along `{u = 0}`. -/
lemma jet_of_u_cubed_mul {f : Vec4 → ℝ} {U : Set Vec4} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 3 f U) :
    let g : Vec4 → ℝ := fun w => (w 0) ^ 3 * f w
    (∀ w ∈ U, w 0 = 0 →
      g w = 0 ∧
      (∀ a : Fin 4, pderiv4 a g w = 0) ∧
      (∀ a b : Fin 4, pderiv4 a (pderiv4 b g) w = 0)) ∧
    (∀ z ∈ U, z 0 = 0 → pderiv4 0 (pderiv4 0 (pderiv4 0 g)) z = 6 * f z) := by
  intro g
  have hg_cd : ContDiffOn ℝ 3 g U := ((contDiffOn_coord4 0 U).pow 3).mul hf
  let f1 : Vec4 → ℝ := fun w => (w 0 : ℝ) * f w
  have hf1_cd : ContDiffOn ℝ 2 f1 U :=
    (contDiffOn_coord4 0 U).mul (hf.of_le (by norm_num))
  have hg_eq : g = fun w => (w 0) ^ 2 * f1 w := by ext w; dsimp [g, f1]; ring
  obtain ⟨h01, h20⟩ := jet_of_u_sq_mul hU hf1_cd
  rw [← hg_eq] at h01 h20
  have h2_all : ∀ w ∈ U, w 0 = 0 → ∀ a b : Fin 4, pderiv4 a (pderiv4 b g) w = 0 := by
    intro w hw hw0 a b
    have hgw2 : ContDiffAt ℝ 2 g w := (hg_cd.contDiffAt (hU.mem_nhds hw)).of_le (by norm_num)
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha
        rw [h20 w hw hw0]; simp [f1, hw0]
      · have hd : DifferentiableAt ℝ (pderiv4 0 g) w :=
          (contDiffAt_pderiv4 (n := 1) 0 hgw2 (by norm_num)).differentiableAt one_ne_zero
        have heq := pderiv4_eq_on_H_of_eq_on_H hU (fun u hu hu0 => (h01 u hu hu0).2 0)
          hw hw0 hd (differentiableAt_const 0) ha
        rwa [pderiv4_const] at heq
    · rw [pderiv4_comm a b hgw2]
      have hd : DifferentiableAt ℝ (pderiv4 a g) w :=
        (contDiffAt_pderiv4 (n := 1) a hgw2 (by norm_num)).differentiableAt one_ne_zero
      have heq := pderiv4_eq_on_H_of_eq_on_H hU (fun u hu hu0 => (h01 u hu hu0).2 a)
        hw hw0 hd (differentiableAt_const 0) hb
      rwa [pderiv4_const] at heq
  refine ⟨fun w hw hw0 => ⟨(h01 w hw hw0).1, (h01 w hw hw0).2, h2_all w hw hw0⟩, ?_⟩
  intro z hz hz0
  let f2 : Vec4 → ℝ := fun w => 3 * f w + (w 0 : ℝ) * pderiv4 0 f w
  have hf2_cd : ContDiffOn ℝ 2 f2 U :=
    (contDiffOn_const.mul (hf.of_le (by norm_num))).add
      ((contDiffOn_coord4 0 U).mul (contDiffOn_pderiv4_of_open 2 0 hU hf))
  have hp0_ev : pderiv4 0 g =ᶠ[𝓝 z] fun w => (w 0) ^ 2 * f2 w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hu_diff : DifferentiableAt ℝ (fun u : Vec4 => (u 0 : ℝ)) w :=
      (coordCLM4 0).differentiableAt
    have hu3_diff : DifferentiableAt ℝ (fun u : Vec4 => (u 0 : ℝ) ^ 3) w := by
      have hcb : (fun u : Vec4 => (u 0 : ℝ) ^ 3) = fun u => (u 0 : ℝ) * ((u 0 : ℝ) * (u 0 : ℝ)) := by
        ext u; ring
      rw [hcb]; exact hu_diff.fun_mul (hu_diff.fun_mul hu_diff)
    have hpu3 : pderiv4 0 (fun u : Vec4 => (u 0 : ℝ) ^ 3) w = 3 * (w 0) ^ 2 := by
      have hcb : (fun u : Vec4 => (u 0 : ℝ) ^ 3) = fun u => (u 0 : ℝ) * ((u 0 : ℝ) * (u 0 : ℝ)) := by
        ext u; ring
      rw [hcb, pderiv4_mul hu_diff (hu_diff.fun_mul hu_diff) 0,
        pderiv4_mul hu_diff hu_diff 0, pderiv4_coord0 0 w]
      simp; ring
    have hdf : DifferentiableAt ℝ f w :=
      ((hf.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num))
    dsimp [g, f2]
    rw [pderiv4_mul hu3_diff hdf 0, hpu3]
    ring
  have hp2_ev : pderiv4 0 (pderiv4 0 g) =ᶠ[𝓝 z] pderiv4 0 (fun w => (w 0) ^ 2 * f2 w) := by
    obtain ⟨V, hVeq, hVo, hzV⟩ := eventually_nhds_iff.mp hp0_ev
    filter_upwards [hVo.mem_nhds hzV] with w hw
    exact pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hVo.mem_nhds hw) hVeq) 0
  rw [pderiv4_eq_of_eventuallyEq hp2_ev 0, (jet_of_u_sq_mul hU hf2_cd).2 z hz hz0]
  dsimp [f2]
  rw [hz0]; ring

/-- **Chain Step A (`J` vs `J.toStage3` along `{u = 0}`)**:
All `O(u²)` and `O(u³)` coefficients `(b22, b23, h22, h23, h33, w2, b32, b33, tau3)` leave
`Ric_{11}`, `Ric_{1A}`, `Ric_{AB}`, and `Ric_{01}` invariant at `{u = 0}`, while shifting
`Ric_{0A}` algebraically by `(g_{A2} b22 + g_{A3} b23) / (4 Ω₀²)` (Stage 4) and `Ric_{00}`
algebraically by `(-h22 * g33 / 2 + h23 * g23 - h33 * g22 / 2) / (g22 * g33 - g23²)` (Stage 5a). -/
theorem ricci4_jet_sub_toStage3 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) (μ ν : Fin 4) :
    ricci4 (jetDoubleNullMetric4 J) z μ ν -
      ricci4 (jetDoubleNullMetric4 J.toStage3) z μ ν =
      (if μ = 0 ∧ ν = 0 then
        (-J.h22 z * J.g33 z / 2 + J.h23 z * J.g23 z - J.h33 z * J.g22 z / 2) /
          (J.g22 z * J.g33 z - (J.g23 z) ^ 2)
       else if (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0) then
        (J.g22 z * J.b22 z + J.g23 z * J.b23 z) / (4 * (J.Ω₀ z) ^ 2)
       else if (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0) then
        (J.g23 z * J.b22 z + J.g33 z * J.b23 z) / (4 * (J.Ω₀ z) ^ 2)
       else 0) := by
  let U := jetDoubleNullDomain4 v_lo v_hi J ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage3
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ).inter (isOpen_jetDoubleNullDomain4 hJ.toStage3)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J
  let h₂ := jetDoubleNullMetric4 J.toStage3
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage3 p q).mono hU_sub
  have hsym₁ : ∀ w ∈ U, (h₁ w).IsSymm :=
    fun w hw => (isLorentzian_jetDoubleNullMetric4 hΩ₀_pos w hw.1).isSymm
  have hsym₂ : ∀ w ∈ U, (h₂ w).IsSymm :=
    fun w hw => (isLorentzian_jetDoubleNullMetric4 (J := J.toStage3) hΩ₀_pos w hw.2).isSymm
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage3) hΩ₀_pos hw.2
  have h0_eq : ∀ w ∈ U, w 0 = 0 → h₁ w = h₂ w := by
    intro w _ hw0
    dsimp only [h₁, h₂]
    rw [jetDoubleNullMetric4_at_zero J hw0, jetDoubleNullMetric4_at_zero J.toStage3 hw0]
    rfl
  -- Factor `h₁ w p q - h₂ w p q` as `(w 0)² * f_{p q} w` for all `(p, q) ∉ {(0, 1), (1, 0)}`:
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have h_diff_22 := jet_of_u_sq_mul hopen_cyl
    (f := fun w => (1 / 2 : ℝ) * J.h22 (projH4 w) +
      (1 / 12 : ℝ) * (w 0 : ℝ) * J.tau3 (projH4 w) * J.g22 (projH4 w))
    ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.hh22)).add
      (((contDiffOn_const.mul (contDiffOn_coord4 0 _)).mul
        (contDiffOn_comp_projH4 hJ.htau3)).mul (contDiffOn_comp_projH4 hJ.hg22)))
  have heq_22 : (fun w => h₁ w 2 2 - h₂ w 2 2) = fun w => (w 0) ^ 2 *
      ((1 / 2 : ℝ) * J.h22 (projH4 w) +
        (1 / 12 : ℝ) * (w 0 : ℝ) * J.tau3 (projH4 w) * J.g22 (projH4 w)) := by
    ext w
    simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2,
      DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0, doubleNullMetric4, jetGamma22]
    ring
  have h_diff_23 := jet_of_u_sq_mul hopen_cyl
    (f := fun w => (1 / 2 : ℝ) * J.h23 (projH4 w) +
      (1 / 12 : ℝ) * (w 0 : ℝ) * J.tau3 (projH4 w) * J.g23 (projH4 w))
    ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.hh23)).add
      (((contDiffOn_const.mul (contDiffOn_coord4 0 _)).mul
        (contDiffOn_comp_projH4 hJ.htau3)).mul (contDiffOn_comp_projH4 hJ.hg23)))
  have heq_23 : (fun w => h₁ w 2 3 - h₂ w 2 3) = fun w => (w 0) ^ 2 *
      ((1 / 2 : ℝ) * J.h23 (projH4 w) +
        (1 / 12 : ℝ) * (w 0 : ℝ) * J.tau3 (projH4 w) * J.g23 (projH4 w)) := by
    ext w
    simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2,
      DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0, doubleNullMetric4, jetGamma23]
    ring
  have h_diff_33 := jet_of_u_sq_mul hopen_cyl
    (f := fun w => (1 / 2 : ℝ) * J.h33 (projH4 w) +
      (1 / 12 : ℝ) * (w 0 : ℝ) * J.tau3 (projH4 w) * J.g33 (projH4 w))
    ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.hh33)).add
      (((contDiffOn_const.mul (contDiffOn_coord4 0 _)).mul
        (contDiffOn_comp_projH4 hJ.htau3)).mul (contDiffOn_comp_projH4 hJ.hg33)))
  have heq_33 : (fun w => h₁ w 3 3 - h₂ w 3 3) = fun w => (w 0) ^ 2 *
      ((1 / 2 : ℝ) * J.h33 (projH4 w) +
        (1 / 12 : ℝ) * (w 0 : ℝ) * J.tau3 (projH4 w) * J.g33 (projH4 w)) := by
    ext w
    simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2,
      DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0, doubleNullMetric4, jetGamma33]
    ring
  let f12 : Vec4 → ℝ := fun w =>
    let p := projH4 w; let u : ℝ := w 0;
    -(1 / 2 : ℝ) * (J.g22 p * J.b22 p + J.g23 p * J.b23 p) -
      u * ((1 / 6 : ℝ) * (J.g22 p * J.b32 p + J.g23 p * J.b33 p) +
        (1 / 2 : ℝ) * (J.k22 p * J.b22 p + J.k23 p * J.b23 p) +
        (1 / 2 : ℝ) * (J.h22 p * J.b12 p + J.h23 p * J.b13 p)) -
      u ^ 2 * ((1 / 6 : ℝ) * (J.k22 p * J.b32 p + J.k23 p * J.b33 p) +
        (1 / 4 : ℝ) * (J.h22 p * J.b22 p + J.h23 p * J.b23 p) +
        (1 / 12 : ℝ) * J.tau3 p * (J.g22 p * J.b12 p + J.g23 p * J.b13 p)) -
      u ^ 3 * ((1 / 12 : ℝ) * (J.h22 p * J.b32 p + J.h23 p * J.b33 p) +
        (1 / 24 : ℝ) * J.tau3 p * (J.g22 p * J.b22 p + J.g23 p * J.b23 p)) -
      u ^ 4 * ((1 / 72 : ℝ) * J.tau3 p * (J.g22 p * J.b32 p + J.g23 p * J.b33 p))
  have hf12_cd : ContDiffOn ℝ 2 f12 (cylH4 v_lo v_hi) := by
    have hu := contDiffOn_coord4 (n := (2 : WithTop ℕ∞)) 0 (cylH4 v_lo v_hi)
    dsimp [f12]
    refine (((((contDiffOn_const.mul
        (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb22)).add
          ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb23)))).sub
      (hu.mul (((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
        (contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hk22).mul (contDiffOn_comp_projH4 hJ.hb22)).add
            ((contDiffOn_comp_projH4 hJ.hk23).mul (contDiffOn_comp_projH4 hJ.hb23))))).add
        (contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hh22).mul (contDiffOn_comp_projH4 hJ.hb12)).add
            ((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb13))))))).sub
      ((hu.pow 2).mul (((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hk22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hk23).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
        (contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hh22).mul (contDiffOn_comp_projH4 hJ.hb22)).add
            ((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb23))))).add
        ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
          (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb12)).add
            ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb13))))))).sub
      ((hu.pow 3).mul ((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hh22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
        ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
          (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb22)).add
            ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb23))))))).sub
      ((hu.pow 4).mul ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
          ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb33))))))
  have heq_12 : (fun w => h₁ w 1 2 - h₂ w 1 2) = fun w => (w 0) ^ 2 * f12 w := by
    ext w
    simp [h₁, h₂, f12, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
      DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
      doubleNullMetric4, jetGamma22, jetGamma23, jetBeta2, jetBeta3]
    ring
  have h_diff_12 := jet_of_u_sq_mul hopen_cyl hf12_cd
  let f13 : Vec4 → ℝ := fun w =>
    let p := projH4 w; let u : ℝ := w 0;
    -(1 / 2 : ℝ) * (J.g23 p * J.b22 p + J.g33 p * J.b23 p) -
      u * ((1 / 6 : ℝ) * (J.g23 p * J.b32 p + J.g33 p * J.b33 p) +
        (1 / 2 : ℝ) * (J.k23 p * J.b22 p + J.k33 p * J.b23 p) +
        (1 / 2 : ℝ) * (J.h23 p * J.b12 p + J.h33 p * J.b13 p)) -
      u ^ 2 * ((1 / 6 : ℝ) * (J.k23 p * J.b32 p + J.k33 p * J.b33 p) +
        (1 / 4 : ℝ) * (J.h23 p * J.b22 p + J.h33 p * J.b23 p) +
        (1 / 12 : ℝ) * J.tau3 p * (J.g23 p * J.b12 p + J.g33 p * J.b13 p)) -
      u ^ 3 * ((1 / 12 : ℝ) * (J.h23 p * J.b32 p + J.h33 p * J.b33 p) +
        (1 / 24 : ℝ) * J.tau3 p * (J.g23 p * J.b22 p + J.g33 p * J.b23 p)) -
      u ^ 4 * ((1 / 72 : ℝ) * J.tau3 p * (J.g23 p * J.b32 p + J.g33 p * J.b33 p))
  have hf13_cd : ContDiffOn ℝ 2 f13 (cylH4 v_lo v_hi) := by
    have hu := contDiffOn_coord4 (n := (2 : WithTop ℕ∞)) 0 (cylH4 v_lo v_hi)
    dsimp [f13]
    refine (((((contDiffOn_const.mul
        (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb22)).add
          ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb23)))).sub
      (hu.mul (((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
        (contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hk23).mul (contDiffOn_comp_projH4 hJ.hb22)).add
            ((contDiffOn_comp_projH4 hJ.hk33).mul (contDiffOn_comp_projH4 hJ.hb23))))).add
        (contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb12)).add
            ((contDiffOn_comp_projH4 hJ.hh33).mul (contDiffOn_comp_projH4 hJ.hb13))))))).sub
      ((hu.pow 2).mul (((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hk23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hk33).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
        (contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb22)).add
            ((contDiffOn_comp_projH4 hJ.hh33).mul (contDiffOn_comp_projH4 hJ.hb23))))).add
        ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
          (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb12)).add
            ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb13))))))).sub
      ((hu.pow 3).mul ((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hh33).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
        ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
          (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb22)).add
            ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb23))))))).sub
      ((hu.pow 4).mul ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
          ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb33))))))
  have heq_13 : (fun w => h₁ w 1 3 - h₂ w 1 3) = fun w => (w 0) ^ 2 * f13 w := by
    ext w
    simp [h₁, h₂, f13, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
      DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
      doubleNullMetric4, jetGamma23, jetGamma33, jetBeta2, jetBeta3]
    ring
  have h_diff_13 := jet_of_u_sq_mul hopen_cyl hf13_cd
  -- And for `(1, 1)`: write `β_J = u * B2_J`, `β_{J3} = u * B2_{J3}` so `h₁ 1 1 - h₂ 1 1 = u² * f11`
  -- with `f11 = 0` on `{u = 0}`!
  let B2 : Vec4 → ℝ := fun w =>
    J.b12 (projH4 w) + (1 / 2 : ℝ) * (w 0 : ℝ) * J.b22 (projH4 w) +
      (1 / 6 : ℝ) * (w 0 : ℝ) ^ 2 * J.b32 (projH4 w)
  let B3 : Vec4 → ℝ := fun w =>
    J.b13 (projH4 w) + (1 / 2 : ℝ) * (w 0 : ℝ) * J.b23 (projH4 w) +
      (1 / 6 : ℝ) * (w 0 : ℝ) ^ 2 * J.b33 (projH4 w)
  let f11 : Vec4 → ℝ := fun w =>
    (jetGamma22 J w * (B2 w) ^ 2 + 2 * jetGamma23 J w * B2 w * B3 w + jetGamma33 J w * (B3 w) ^ 2) -
      (jetGamma22 J.toStage3 w * (J.b12 (projH4 w)) ^ 2 +
        2 * jetGamma23 J.toStage3 w * J.b12 (projH4 w) * J.b13 (projH4 w) +
        jetGamma33 J.toStage3 w * (J.b13 (projH4 w)) ^ 2)
  have hf11_cd : ContDiffOn ℝ 2 f11 (cylH4 v_lo v_hi) := by
    have hu := contDiffOn_coord4 (n := (2 : WithTop ℕ∞)) 0 (cylH4 v_lo v_hi)
    have hB2_cd : ContDiffOn ℝ 2 B2 (cylH4 v_lo v_hi) :=
      ((contDiffOn_comp_projH4 hJ.hb12).add
        ((contDiffOn_const.mul hu).mul (contDiffOn_comp_projH4 hJ.hb22))).add
        ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hb32))
    have hB3_cd : ContDiffOn ℝ 2 B3 (cylH4 v_lo v_hi) :=
      ((contDiffOn_comp_projH4 hJ.hb13).add
        ((contDiffOn_const.mul hu).mul (contDiffOn_comp_projH4 hJ.hb23))).add
        ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hb33))
    have hg22_1 := contDiffOn_jetDoubleNullMetric4 hJ 2 2
    have hg23_1 := contDiffOn_jetDoubleNullMetric4 hJ 2 3
    have hg33_1 := contDiffOn_jetDoubleNullMetric4 hJ 3 3
    have hg22_2 := contDiffOn_jetDoubleNullMetric4 hJ.toStage3 2 2
    have hg23_2 := contDiffOn_jetDoubleNullMetric4 hJ.toStage3 2 3
    have hg33_2 := contDiffOn_jetDoubleNullMetric4 hJ.toStage3 3 3
    change ContDiffOn ℝ 2
      (fun w => (h₁ w 2 2 * (B2 w) ^ 2 + 2 * h₁ w 2 3 * B2 w * B3 w + h₁ w 3 3 * (B3 w) ^ 2) -
        (h₂ w 2 2 * (J.b12 (projH4 w)) ^ 2 +
          2 * h₂ w 2 3 * J.b12 (projH4 w) * J.b13 (projH4 w) +
          h₂ w 3 3 * (J.b13 (projH4 w)) ^ 2)) (cylH4 v_lo v_hi)
    exact (((hg22_1.mul (hB2_cd.pow 2)).add
        (((contDiffOn_const.mul hg23_1).mul hB2_cd).mul hB3_cd)).add
        (hg33_1.mul (hB3_cd.pow 2))).sub
      (((hg22_2.mul ((contDiffOn_comp_projH4 hJ.hb12).pow 2)).add
        (((contDiffOn_const.mul hg23_2).mul (contDiffOn_comp_projH4 hJ.hb12)).mul
          (contDiffOn_comp_projH4 hJ.hb13))).add
        (hg33_2.mul ((contDiffOn_comp_projH4 hJ.hb13).pow 2)))
  have heq_11 : (fun w => h₁ w 1 1 - h₂ w 1 1) = fun w => (w 0) ^ 2 * f11 w := by
    ext w
    simp [h₁, h₂, f11, B2, B3, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
      DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
      doubleNullMetric4, jetBeta2, jetBeta3]
    ring
  have h_diff_11 := jet_of_u_sq_mul hopen_cyl hf11_cd
  -- Verify `h1_eq : ∀ w ∈ U, w 0 = 0 → ∀ a p q, pderiv4 a (h₁ · p q) w = pderiv4 a (h₂ · p q) w`:
  have h1_eq : ∀ w ∈ U, w 0 = 0 → ∀ a p q : Fin 4,
      pderiv4 a (fun u => h₁ u p q) w = pderiv4 a (fun u => h₂ u p q) w := by
    intro w hw hw0 a p q
    by_cases ha : a = 0
    · subst ha
      have hd1 : DifferentiableAt ℝ (fun u => h₁ u p q) w :=
        ((hc₁ p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
      have hd2 : DifferentiableAt ℝ (fun u => h₂ u p q) w :=
        ((hc₂ p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
      suffices hsub : pderiv4 0 (fun u => h₁ u p q - h₂ u p q) w = 0 by
        rw [pderiv4_sub hd1 hd2 0] at hsub; linarith
      have hsym_sub : ∀ r s : Fin 4,
          pderiv4 0 (fun u => h₁ u s r - h₂ u s r) w =
            pderiv4 0 (fun u => h₁ u r s - h₂ u r s) w := fun r s => by
        refine pderiv4_eq_of_eventuallyEq ?_ 0
        filter_upwards [hU_open.mem_nhds hw] with u hu
        rw [(hsym₁ u hu).apply s r, (hsym₂ u hu).apply s r]
      have h01_sub : pderiv4 0 (fun u => h₁ u 0 1 - h₂ u 0 1) w = 0 := by
        have hp_w : projH4 w = w := projH4_eq_self hw0
        have hline : (fun t : ℝ => (fun u => h₁ u 0 1 - h₂ u 0 1) (w + t • basisVec4 0)) =
            fun t : ℝ => -2 * (J.Ω₀ w) ^ 2 *
              (Real.exp (2 * t * J.w1 w + t ^ 2 * J.w2 w) - Real.exp (2 * t * J.w1 w)) := by
          have hsq_exp : ∀ A : ℝ, (Real.exp A) ^ 2 = Real.exp (2 * A) := fun A => by
            rw [sq, ← Real.exp_add]; ring_nf
          ext t
          simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
            DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
            doubleNullMetric4, jetOmega4, projH4_add_smul_basis0, hp_w, basisVec4_apply, hw0,
            mul_pow, hsq_exp]
          ring_nf
        have hexp1 : HasDerivAt (fun t : ℝ => Real.exp (2 * t * J.w1 w + t ^ 2 * J.w2 w))
            (2 * J.w1 w) 0 := by
          have ha1 : HasDerivAt (fun t : ℝ => 2 * t * J.w1 w + t ^ 2 * J.w2 w)
              (2 * J.w1 w) 0 := by
            have h_t1 : HasDerivAt (fun t : ℝ => 2 * t * J.w1 w) (2 * J.w1 w) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const (J.w1 w)
            have h_t2 : HasDerivAt (fun t : ℝ => t ^ 2 * J.w2 w) 0 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (J.w2 w)
            simpa using h_t1.fun_add h_t2
          convert ha1.exp using 1
          simp
        have hexp2 : HasDerivAt (fun t : ℝ => Real.exp (2 * t * J.w1 w))
            (2 * J.w1 w) 0 := by
          have ha2 : HasDerivAt (fun t : ℝ => 2 * t * J.w1 w) (2 * J.w1 w) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const (J.w1 w)
          convert ha2.exp using 1
          simp
        have hderiv : HasDerivAt
            (fun t : ℝ => (fun u => h₁ u 0 1 - h₂ u 0 1) (w + t • basisVec4 0)) 0 0 := by
          rw [hline]
          have hsub_d := (hexp1.sub hexp2).const_mul (-2 * (J.Ω₀ w) ^ 2)
          convert hsub_d using 1
          simp
        have hdiff_01 : DifferentiableAt ℝ (fun u => h₁ u 0 1 - h₂ u 0 1) w :=
          (((hc₁ 0 1).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)).sub
            (((hc₂ 0 1).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num))
        exact pderiv4_eq_of_hasDerivAt hdiff_01 hderiv
      have hw_cyl : w ∈ cylH4 v_lo v_hi := hU_sub hw
      fin_cases p <;> fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · have h0 : (fun u => h₁ u 0 0 - h₂ u 0 0) = fun _ => 0 := by
          ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
        rw [h0, pderiv4_const]
      · exact h01_sub
      · have h0 : (fun u => h₁ u 0 2 - h₂ u 0 2) = fun _ => 0 := by
          ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
        rw [h0, pderiv4_const]
      · have h0 : (fun u => h₁ u 0 3 - h₂ u 0 3) = fun _ => 0 := by
          ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
        rw [h0, pderiv4_const]
      · rw [hsym_sub 0 1]; exact h01_sub
      · rw [heq_11]; exact (h_diff_11.1 w hw_cyl hw0).2 0
      · rw [heq_12]; exact (h_diff_12.1 w hw_cyl hw0).2 0
      · rw [heq_13]; exact (h_diff_13.1 w hw_cyl hw0).2 0
      · have h0 : (fun u => h₁ u 2 0 - h₂ u 2 0) = fun _ => 0 := by
          ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
        rw [h0, pderiv4_const]
      · rw [hsym_sub 1 2, heq_12]; exact (h_diff_12.1 w hw_cyl hw0).2 0
      · rw [heq_22]; exact (h_diff_22.1 w hw_cyl hw0).2 0
      · rw [heq_23]; exact (h_diff_23.1 w hw_cyl hw0).2 0
      · have h0 : (fun u => h₁ u 3 0 - h₂ u 3 0) = fun _ => 0 := by
          ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
        rw [h0, pderiv4_const]
      · rw [hsym_sub 1 3, heq_13]; exact (h_diff_13.1 w hw_cyl hw0).2 0
      · rw [hsym_sub 2 3, heq_23]; exact (h_diff_23.1 w hw_cyl hw0).2 0
      · rw [heq_33]; exact (h_diff_33.1 w hw_cyl hw0).2 0
    · exact pderiv4_eq_on_H_of_eq_on_H hU_open
        (fun u hu hu0 => congr_fun (congr_fun (h0_eq u hu hu0) p) q) hw hw0
        (((hc₁ p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num))
        (((hc₂ p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)) ha
  -- Apply `ricci4_sub_of_jet1_eq_on_H` at `z`:
  have htable := ricci4_sub_of_jet1_eq_on_H hU_open hc₁ hc₂ hsym₁ hsym₂ hdet₁ hdet₂
    h0_eq h1_eq hz_U hz0
    (ne_of_gt (hΩ₀_pos z hz)) (ne_of_gt (hdet0_pos z hz))
    (jetDoubleNullMetric4_at_zero J.toStage3 hz0) μ ν
  dsimp only at htable
  -- Evaluate the 6 relevant entries `H 1 1, H 1 2, H 1 3, H 2 2, H 2 3, H 3 3`:
  have hp_sub : ∀ p q : Fin 4,
      pderiv4 0 (pderiv4 0 (fun w => h₁ w p q)) z -
        pderiv4 0 (pderiv4 0 (fun w => h₂ w p q)) z =
      pderiv4 0 (pderiv4 0 (fun w => h₁ w p q - h₂ w p q)) z := fun p q => by
    have hev : (fun w => pderiv4 0 (fun u => h₁ u p q - h₂ u p q) w) =ᶠ[𝓝 z]
        fun w => pderiv4 0 (fun u => h₁ u p q) w - pderiv4 0 (fun u => h₂ u p q) w := by
      filter_upwards [hU_open.mem_nhds hz_U] with w hw
      exact pderiv4_sub
        (((hc₁ p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num))
        (((hc₂ p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)) 0
    rw [pderiv4_eq_of_eventuallyEq hev 0,
      pderiv4_sub
        ((contDiffAt_pderiv4 (n := 1) 0 ((hc₁ p q).contDiffAt (hU_open.mem_nhds hz_U))
          (by norm_num)).differentiableAt one_ne_zero)
        ((contDiffAt_pderiv4 (n := 1) 0 ((hc₂ p q).contDiffAt (hU_open.mem_nhds hz_U))
          (by norm_num)).differentiableAt one_ne_zero) 0]
  have hpz : projH4 z = z := projH4_eq_self hz0
  have hH11 : pderiv4 0 (pderiv4 0 (fun w => h₁ w 1 1)) z -
      pderiv4 0 (pderiv4 0 (fun w => h₂ w 1 1)) z = 0 := by
    rw [hp_sub 1 1, heq_11, h_diff_11.2 z hz hz0]
    simp [f11, B2, B3, jetGamma22, jetGamma23, jetGamma33, DoubleNullJetData4.toStage3,
      DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
      hz0, hpz]
  have hH12 : pderiv4 0 (pderiv4 0 (fun w => h₁ w 1 2)) z -
      pderiv4 0 (pderiv4 0 (fun w => h₂ w 1 2)) z = -(J.g22 z * J.b22 z + J.g23 z * J.b23 z) := by
    rw [hp_sub 1 2, heq_12, h_diff_12.2 z hz hz0]
    simp [f12, hz0, hpz]
  have hH13 : pderiv4 0 (pderiv4 0 (fun w => h₁ w 1 3)) z -
      pderiv4 0 (pderiv4 0 (fun w => h₂ w 1 3)) z = -(J.g23 z * J.b22 z + J.g33 z * J.b23 z) := by
    rw [hp_sub 1 3, heq_13, h_diff_13.2 z hz hz0]
    simp [f13, hz0, hpz]
  have hH22 : pderiv4 0 (pderiv4 0 (fun w => h₁ w 2 2)) z -
      pderiv4 0 (pderiv4 0 (fun w => h₂ w 2 2)) z = J.h22 z := by
    rw [hp_sub 2 2, heq_22, h_diff_22.2 z hz hz0]
    simp [hz0, hpz]
  have hH23 : pderiv4 0 (pderiv4 0 (fun w => h₁ w 2 3)) z -
      pderiv4 0 (pderiv4 0 (fun w => h₂ w 2 3)) z = J.h23 z := by
    rw [hp_sub 2 3, heq_23, h_diff_23.2 z hz hz0]
    simp [hz0, hpz]
  have hH33 : pderiv4 0 (pderiv4 0 (fun w => h₁ w 3 3)) z -
      pderiv4 0 (pderiv4 0 (fun w => h₂ w 3 3)) z = J.h33 z := by
    rw [hp_sub 3 3, heq_33, h_diff_33.2 z hz hz0]
    simp [hz0, hpz]
  rw [htable]
  simp only [Matrix.of_apply, hH11, hH12, hH13, hH22, hH23, hH33,
    DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2,
    DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0]
  have hΩ_ne : 4 * (J.Ω₀ z) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (ne_of_gt (hΩ₀_pos z hz)))
  by_cases h00 : μ = 0 ∧ ν = 0
  · simp [h00]
  · simp only [h00, ↓reduceIte]
    by_cases h01 : (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)
    · rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · simp only [h01, ↓reduceIte]
      by_cases h02 : (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0)
      · simp only [h02, ↓reduceIte]; ring
      · simp only [h02, ↓reduceIte]
        by_cases h03 : (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)
        · simp only [h03, ↓reduceIte]; ring
        · simp [h03]

/-- **Chain Step B (`J` vs `J.toStage6` for `∂_u ricci4` along `{u = 0}`)**:
The `O(u³)` coefficients `(b32, b33, tau3)` leave `∂_u Ric_{AB}` (`A, B ∈ {2, 3}`), `∂_u Ric_{11}`,
`∂_u Ric_{1A}`, and `∂_u Ric_{01}` completely invariant at `{u = 0}`, while shifting `∂_u Ric_{0A}`
algebraically by `(g_{A2} b32 + g_{A3} b33) / (4 Ω₀²)` (Stage 7) and `∂_u Ric_{00}` algebraically
by `-(1 / 2) * tau3` (Stage 8). -/
theorem pderiv4_zero_ricci4_jet_sub_toStage6 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 3 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) (μ ν : Fin 4) :
    pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J) w μ ν) z -
      pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J.toStage6) w μ ν) z =
      (if μ = 0 ∧ ν = 0 then
        -(1 / 2 : ℝ) * J.tau3 z
       else if (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0) then
        (J.g22 z * J.b32 z + J.g23 z * J.b33 z) / (4 * (J.Ω₀ z) ^ 2)
       else if (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0) then
        (J.g23 z * J.b32 z + J.g33 z * J.b33 z) / (4 * (J.Ω₀ z) ^ 2)
       else 0) := by
  let U := jetDoubleNullDomain4 v_lo v_hi J ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage6
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ).inter (isOpen_jetDoubleNullDomain4 hJ.toStage6)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J
  let h₂ := jetDoubleNullMetric4 J.toStage6
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₁ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₂ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage6 p q).mono hU_sub
  have hsym₁ : ∀ w ∈ U, (h₁ w).IsSymm :=
    fun w hw => (isLorentzian_jetDoubleNullMetric4 hΩ₀_pos w hw.1).isSymm
  have hsym₂ : ∀ w ∈ U, (h₂ w).IsSymm :=
    fun w hw => (isLorentzian_jetDoubleNullMetric4 (J := J.toStage6) hΩ₀_pos w hw.2).isSymm
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage6) hΩ₀_pos hw.2
  -- Every entry `h₁ w p q - h₂ w p q` is `(w 0)³ * f_{p q} w` for a `C³` function `f_{p q}` on `cylH4`!
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hu3 := contDiffOn_coord4 (n := (3 : WithTop ℕ∞)) 0 (cylH4 v_lo v_hi)
  let F : Fin 4 → Fin 4 → Vec4 → ℝ := fun p q w =>
    let x := projH4 w; let u := (w 0 : ℝ)
    if (p = 2 ∧ q = 2) then (1 / 12 : ℝ) * J.tau3 x * J.g22 x
    else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then (1 / 12 : ℝ) * J.tau3 x * J.g23 x
    else if (p = 3 ∧ q = 3) then (1 / 12 : ℝ) * J.tau3 x * J.g33 x
    else if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then
      -(1 / 6 : ℝ) * (J.g22 x * J.b32 x + J.g23 x * J.b33 x) -
        u * ((1 / 6 : ℝ) * (J.k22 x * J.b32 x + J.k23 x * J.b33 x) +
          (1 / 12 : ℝ) * J.tau3 x * (J.g22 x * J.b12 x + J.g23 x * J.b13 x)) -
        u ^ 2 * ((1 / 12 : ℝ) * (J.h22 x * J.b32 x + J.h23 x * J.b33 x) +
          (1 / 24 : ℝ) * J.tau3 x * (J.g22 x * J.b22 x + J.g23 x * J.b23 x)) -
        u ^ 3 * ((1 / 72 : ℝ) * J.tau3 x * (J.g22 x * J.b32 x + J.g23 x * J.b33 x))
    else if (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then
      -(1 / 6 : ℝ) * (J.g23 x * J.b32 x + J.g33 x * J.b33 x) -
        u * ((1 / 6 : ℝ) * (J.k23 x * J.b32 x + J.k33 x * J.b33 x) +
          (1 / 12 : ℝ) * J.tau3 x * (J.g23 x * J.b12 x + J.g33 x * J.b13 x)) -
        u ^ 2 * ((1 / 12 : ℝ) * (J.h23 x * J.b32 x + J.h33 x * J.b33 x) +
          (1 / 24 : ℝ) * J.tau3 x * (J.g23 x * J.b22 x + J.g33 x * J.b23 x)) -
        u ^ 3 * ((1 / 72 : ℝ) * J.tau3 x * (J.g23 x * J.b32 x + J.g33 x * J.b33 x))
    else if (p = 1 ∧ q = 1) then
      let B2_6 := J.b12 x + (1 / 2 : ℝ) * u * J.b22 x
      let B3_6 := J.b13 x + (1 / 2 : ℝ) * u * J.b23 x
      u * ((1 / 3 : ℝ) * (jetGamma22 J w * B2_6 * J.b32 x +
            jetGamma23 J w * (B2_6 * J.b33 x + B3_6 * J.b32 x) +
            jetGamma33 J w * B3_6 * J.b33 x) +
          (1 / 36 : ℝ) * u ^ 2 * (jetGamma22 J w * (J.b32 x) ^ 2 +
            2 * jetGamma23 J w * J.b32 x * J.b33 x +
            jetGamma33 J w * (J.b33 x) ^ 2) +
          (1 / 12 : ℝ) * u * J.tau3 x *
            (J.g22 x * B2_6 ^ 2 + 2 * J.g23 x * B2_6 * B3_6 + J.g33 x * B3_6 ^ 2))
    else 0
  have hF_eq : ∀ p q : Fin 4,
      (fun w => h₁ w p q - h₂ w p q) = fun w => (w 0) ^ 3 * F p q w := by
    intro p q
    ext w
    fin_cases p <;> fin_cases q <;>
      simp [h₁, h₂, F, jetDoubleNullMetric4, DoubleNullJetData4.toStage6,
        DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, DoubleNullJetData4.toStage3,
        DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
        doubleNullMetric4, jetOmega4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33] <;>
      ring
  have hF_cd : ∀ p q : Fin 4, ContDiffOn ℝ 3 (F p q) (cylH4 v_lo v_hi) := by
    intro p q
    have hg22_J := contDiffOn_jetDoubleNullMetric4 hJ 2 2
    have hg23_J := contDiffOn_jetDoubleNullMetric4 hJ 2 3
    have hg33_J := contDiffOn_jetDoubleNullMetric4 hJ 3 3
    change ContDiffOn ℝ 3 (F p q) (cylH4 v_lo v_hi)
    fin_cases p <;> fin_cases q <;>
      dsimp only [F] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        and_self, and_true, true_and, and_false, false_and,
        or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · have hB26 : ContDiffOn ℝ 3 (fun w => J.b12 (projH4 w) + (1 / 2 : ℝ) * (w 0 : ℝ) * J.b22 (projH4 w))
          (cylH4 v_lo v_hi) :=
        (contDiffOn_comp_projH4 hJ.hb12).add
          ((contDiffOn_const.mul hu3).mul (contDiffOn_comp_projH4 hJ.hb22))
      have hB36 : ContDiffOn ℝ 3 (fun w => J.b13 (projH4 w) + (1 / 2 : ℝ) * (w 0 : ℝ) * J.b23 (projH4 w))
          (cylH4 v_lo v_hi) :=
        (contDiffOn_comp_projH4 hJ.hb13).add
          ((contDiffOn_const.mul hu3).mul (contDiffOn_comp_projH4 hJ.hb23))
      exact hu3.mul
        (((contDiffOn_const.mul
            ((((hg22_J.mul hB26).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              (hg23_J.mul ((hB26.mul (contDiffOn_comp_projH4 hJ.hb33)).add
                (hB36.mul (contDiffOn_comp_projH4 hJ.hb32))))).add
              ((hg33_J.mul hB36).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (hu3.pow 2)).mul
            (((hg22_J.mul ((contDiffOn_comp_projH4 hJ.hb32).pow 2)).add
              (((contDiffOn_const.mul hg23_J).mul (contDiffOn_comp_projH4 hJ.hb32)).mul
                (contDiffOn_comp_projH4 hJ.hb33))).add
              (hg33_J.mul ((contDiffOn_comp_projH4 hJ.hb33).pow 2))))).add
          (((contDiffOn_const.mul hu3).mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            ((((contDiffOn_comp_projH4 hJ.hg22).mul (hB26.pow 2)).add
              (((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.hg23)).mul hB26).mul hB36)).add
              ((contDiffOn_comp_projH4 hJ.hg33).mul (hB36.pow 2)))))
    · exact (((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb33)))).sub
        (hu3.mul ((contDiffOn_const.mul
            (((contDiffOn_comp_projH4 hJ.hk22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              ((contDiffOn_comp_projH4 hJ.hk23).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb12)).add
              ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb13))))))).sub
        ((hu3.pow 2).mul ((contDiffOn_const.mul
            (((contDiffOn_comp_projH4 hJ.hh22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              ((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb22)).add
              ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb23))))))).sub
        ((hu3.pow 3).mul ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
          (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb33)))))
    · exact (((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb33)))).sub
        (hu3.mul ((contDiffOn_const.mul
            (((contDiffOn_comp_projH4 hJ.hk23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              ((contDiffOn_comp_projH4 hJ.hk33).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb12)).add
              ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb13))))))).sub
        ((hu3.pow 2).mul ((contDiffOn_const.mul
            (((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              ((contDiffOn_comp_projH4 hJ.hh33).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb22)).add
              ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb23))))))).sub
        ((hu3.pow 3).mul ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
          (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb33)))))
    · exact contDiffOn_const
    · exact (((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb33)))).sub
        (hu3.mul ((contDiffOn_const.mul
            (((contDiffOn_comp_projH4 hJ.hk22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              ((contDiffOn_comp_projH4 hJ.hk23).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb12)).add
              ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb13))))))).sub
        ((hu3.pow 2).mul ((contDiffOn_const.mul
            (((contDiffOn_comp_projH4 hJ.hh22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              ((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb22)).add
              ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb23))))))).sub
        ((hu3.pow 3).mul ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
          (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb33)))))
    · exact (contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (contDiffOn_comp_projH4 hJ.hg22)
    · exact (contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (contDiffOn_comp_projH4 hJ.hg23)
    · exact contDiffOn_const
    · exact (((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb33)))).sub
        (hu3.mul ((contDiffOn_const.mul
            (((contDiffOn_comp_projH4 hJ.hk23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              ((contDiffOn_comp_projH4 hJ.hk33).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb12)).add
              ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb13))))))).sub
        ((hu3.pow 2).mul ((contDiffOn_const.mul
            (((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              ((contDiffOn_comp_projH4 hJ.hh33).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb22)).add
              ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb23))))))).sub
        ((hu3.pow 3).mul ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
          (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb33)))))
    · exact (contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (contDiffOn_comp_projH4 hJ.hg23)
    · exact (contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (contDiffOn_comp_projH4 hJ.hg33)
  have hjet2 : ∀ w ∈ U, w 0 = 0 → MetricJet2EqAt4 h₁ h₂ w := by
    intro w hw hw0
    have hwc : w ∈ cylH4 v_lo v_hi := hU_sub hw
    refine ⟨?_, ?_, ?_⟩
    · ext p q
      have h0 := ((jet_of_u_cubed_mul hopen_cyl (hF_cd p q)).1 w hwc hw0).1
      rw [← hF_eq p q] at h0
      exact sub_eq_zero.mp h0
    · intro a p q
      have h1 := ((jet_of_u_cubed_mul hopen_cyl (hF_cd p q)).1 w hwc hw0).2.1 a
      rw [← hF_eq p q,
        pderiv4_sub (((hc₁ p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num))
          (((hc₂ p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)) a] at h1
      exact sub_eq_zero.mp h1
    · intro a b p q
      have h2 := ((jet_of_u_cubed_mul hopen_cyl (hF_cd p q)).1 w hwc hw0).2.2 a b
      rw [← hF_eq p q] at h2
      have hev : pderiv4 b (fun u => h₁ u p q - h₂ u p q) =ᶠ[𝓝 w]
          fun u => pderiv4 b (fun y => h₁ y p q) u - pderiv4 b (fun y => h₂ y p q) u := by
        filter_upwards [hU_open.mem_nhds hw] with u hu
        exact pderiv4_sub
          (((hc₁ p q).contDiffAt (hU_open.mem_nhds hu)).differentiableAt (by norm_num))
          (((hc₂ p q).contDiffAt (hU_open.mem_nhds hu)).differentiableAt (by norm_num)) b
      rw [pderiv4_eq_of_eventuallyEq hev a,
        pderiv4_sub
          ((contDiffAt_pderiv4 (n := 1) b ((hc₁ p q).contDiffAt (hU_open.mem_nhds hw))
            (by norm_num)).differentiableAt one_ne_zero)
          ((contDiffAt_pderiv4 (n := 1) b ((hc₂ p q).contDiffAt (hU_open.mem_nhds hw))
            (by norm_num)).differentiableAt one_ne_zero) a] at h2
      exact sub_eq_zero.mp h2
  have htable := pderiv4_zero_ricci4_sub_of_jet2_eq_on_H hU_open hc₁ hc₂ hsym₁ hsym₂ hdet₁ hdet₂
    hjet2 hz_U hz0
    (ne_of_gt (hΩ₀_pos z hz)) (ne_of_gt (hdet0_pos z hz))
    (jetDoubleNullMetric4_at_zero J.toStage6 hz0) μ ν
  dsimp only at htable
  have hp3_sub : ∀ p q : Fin 4,
      pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h₁ w p q))) z -
        pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h₂ w p q))) z = 6 * F p q z := by
    intro p q
    have h3 := (jet_of_u_cubed_mul hopen_cyl (hF_cd p q)).2 z hz hz0
    rw [← hF_eq p q] at h3
    have hev2 : pderiv4 0 (pderiv4 0 (fun u => h₁ u p q - h₂ u p q)) =ᶠ[𝓝 z]
        fun u => pderiv4 0 (pderiv4 0 (fun y => h₁ y p q)) u -
          pderiv4 0 (pderiv4 0 (fun y => h₂ y p q)) u := by
      filter_upwards [hU_open.mem_nhds hz_U] with w hw
      have hev1 : pderiv4 0 (fun u => h₁ u p q - h₂ u p q) =ᶠ[𝓝 w]
          fun u => pderiv4 0 (fun y => h₁ y p q) u - pderiv4 0 (fun y => h₂ y p q) u := by
        filter_upwards [hU_open.mem_nhds hw] with u hu
        exact pderiv4_sub
          (((hc₁ p q).contDiffAt (hU_open.mem_nhds hu)).differentiableAt (by norm_num))
          (((hc₂ p q).contDiffAt (hU_open.mem_nhds hu)).differentiableAt (by norm_num)) 0
      rw [pderiv4_eq_of_eventuallyEq hev1 0]
      exact pderiv4_sub
        ((contDiffAt_pderiv4 (n := 1) 0 ((hc₁ p q).contDiffAt (hU_open.mem_nhds hw))
          (by norm_num)).differentiableAt one_ne_zero)
        ((contDiffAt_pderiv4 (n := 1) 0 ((hc₂ p q).contDiffAt (hU_open.mem_nhds hw))
          (by norm_num)).differentiableAt one_ne_zero) 0
    rw [pderiv4_eq_of_eventuallyEq hev2 0,
      pderiv4_sub
        ((contDiffAt_pderiv4 (n := 1) 0
          (contDiffAt_pderiv4 (n := 2) 0 ((hc₁ p q).contDiffAt (hU_open.mem_nhds hz_U)) (by norm_num))
          (by norm_num)).differentiableAt one_ne_zero)
        ((contDiffAt_pderiv4 (n := 1) 0
          (contDiffAt_pderiv4 (n := 2) 0 ((hc₂ p q).contDiffAt (hU_open.mem_nhds hz_U)) (by norm_num))
          (by norm_num)).differentiableAt one_ne_zero) 0] at h3
    exact h3
  have hpz : projH4 z = z := projH4_eq_self hz0
  have hdet_ne : J.g22 z * J.g33 z - (J.g23 z) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos z hz)
  rw [htable]
  by_cases h00 : μ = 0 ∧ ν = 0
  · rcases h00 with ⟨rfl, rfl⟩
    simp [Matrix.of_apply, hp3_sub, F, hz0, hpz,
      DoubleNullJetData4.toStage6, DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4,
      DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1,
      DoubleNullJetData4.toStage0]
    field_simp [hdet_ne]; ring
  · simp only [Matrix.of_apply, hp3_sub, F, Fin.isValue, Fin.reduceEq,
      and_self, and_true, true_and, and_false, false_and,
      or_self, true_or, or_true, or_false, false_or, ↓reduceIte, hz0, hpz,
      DoubleNullJetData4.toStage6, DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4,
      DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1,
      DoubleNullJetData4.toStage0, h00]
    by_cases h01 : (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)
    · rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · simp only [h01, ↓reduceIte]
      by_cases h02 : (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0)
      · simp only [h02, ↓reduceIte]; ring
      · simp only [h02, ↓reduceIte]
        by_cases h03 : (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)
        · simp only [h03, ↓reduceIte]; ring
        · simp [h03]

/-! #### Unified order-`u` and order-`u²` Christoffel / Ricci difference engines (`ν ≠ 0`) -/

/-- General `u`-factor 0-jet vanishing and first derivative identity along `{u = 0}`. -/
lemma pderiv4_of_u_mul {f : Vec4 → ℝ} {U : Set Vec4} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) :
    let g : Vec4 → ℝ := fun w => (w 0 : ℝ) * f w
    ∀ w ∈ U, w 0 = 0 →
      g w = 0 ∧ (∀ a : Fin 4, pderiv4 a g w = if a = 0 then f w else 0) := by
  intro g w hw hw0
  refine ⟨by simp [g, hw0], fun a => ?_⟩
  have hu : DifferentiableAt ℝ (fun u : Vec4 => (u 0 : ℝ)) w := (coordCLM4 0).differentiableAt
  have hdf : DifferentiableAt ℝ f w :=
    (hf.contDiffAt (hU.mem_nhds hw)).differentiableAt one_ne_zero
  dsimp [g]
  rw [pderiv4_mul hu hdf a, pderiv4_coord0 a w, hw0]
  by_cases ha : a = 0 <;> simp [ha]

/-- Pointwise Christoffel difference along `{u = 0}` when `h₁ = h₂` on `{u = 0}`. -/
lemma christoffel4_sub_on_H_of_jet0_eq {h₁ h₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun w => h₁ w p q) U)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun w => h₂ w p q) U)
    (h0_eq : ∀ w ∈ U, w 0 = 0 → h₁ w = h₂ w)
    {w : Vec4} (hw : w ∈ U) (hw0 : w 0 = 0) (σ a b : Fin 4) :
    let d0 : Fin 4 → Fin 4 → ℝ := fun p q => pderiv4 0 (fun u => h₁ u p q - h₂ u p q) w
    christoffel4 h₁ w σ a b - christoffel4 h₂ w σ a b =
      (1 / 2 : ℝ) * ∑ ρ : Fin 4, (h₂ w)⁻¹ σ ρ *
        ((if a = 0 then d0 b ρ else 0) + (if b = 0 then d0 a ρ else 0) -
          (if ρ = 0 then d0 a b else 0)) := by
  intro d0
  have hp_diff : ∀ m p q : Fin 4,
      pderiv4 m (fun u => h₁ u p q) w - pderiv4 m (fun u => h₂ u p q) w =
        if m = 0 then d0 p q else 0 := by
    intro m p q
    have hd1 : DifferentiableAt ℝ (fun u => h₁ u p q) w :=
      ((hc₁ p q).contDiffAt (hU.mem_nhds hw)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun u => h₂ u p q) w :=
      ((hc₂ p q).contDiffAt (hU.mem_nhds hw)).differentiableAt one_ne_zero
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte, d0]
      rw [pderiv4_sub hd1 hd2 0]
    · simp only [hm, ↓reduceIte]
      have heq := pderiv4_eq_on_H_of_eq_on_H hU
        (fun u hu hu0 => congr_fun (congr_fun (h0_eq u hu hu0) p) q) hw hw0 hd1 hd2 hm
      linarith
  unfold christoffel4
  rw [h0_eq w hw hw0, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h1 := hp_diff a b ρ
  have h2 := hp_diff b a ρ
  have h3 := hp_diff ρ a b
  linarith [congr_arg (fun t => (h₂ w)⁻¹ σ ρ * t)
    (show (pderiv4 a (fun u => h₁ u b ρ) w + pderiv4 b (fun u => h₁ u a ρ) w -
        pderiv4 ρ (fun u => h₁ u a b) w) -
      (pderiv4 a (fun u => h₂ u b ρ) w + pderiv4 b (fun u => h₂ u a ρ) w -
        pderiv4 ρ (fun u => h₂ u a b) w) =
      (if a = 0 then d0 b ρ else 0) + (if b = 0 then d0 a ρ else 0) -
        (if ρ = 0 then d0 a b else 0) by linarith)]

/-- Master order-`u` Ricci difference decomposition at `z ∈ U` (`z 0 = 0`) for any `ν ≠ 0` in terms
of `ΔΓ0` on `{u = 0}` and the single transverse derivative
`pderiv4 0 (christoffel4 h₁ · 0 ν μ - christoffel4 h₂ · 0 ν μ) z`. -/
lemma ricci4_sub_of_deltaGamma_on_H {h₁ h₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U)
    (hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0)
    (hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0)
    {ΔΓ0 : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hΔΓ_on_H : ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b - christoffel4 h₂ w σ a b = ΔΓ0 w σ a b)
    {z : Vec4} (hz : z ∈ U) (hz0 : z 0 = 0)
    (hΔΓ_diff : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => ΔΓ0 w σ a b) z)
    (μ : Fin 4) {ν : Fin 4} (hν : ν ≠ 0) :
    ricci4 h₁ z μ ν - ricci4 h₂ z μ ν =
      pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) z +
      ((pderiv4 1 (fun w => ΔΓ0 w 1 ν μ) z +
          pderiv4 2 (fun w => ΔΓ0 w 2 ν μ) z +
          pderiv4 3 (fun w => ΔΓ0 w 3 ν μ) z) -
        ∑ σ : Fin 4, pderiv4 ν (fun w => ΔΓ0 w σ σ μ) z) +
      ∑ σ : Fin 4, ∑ lam : Fin 4,
        ((ΔΓ0 z σ σ lam * christoffel4 h₂ z lam ν μ +
            christoffel4 h₂ z σ σ lam * ΔΓ0 z lam ν μ +
            ΔΓ0 z σ σ lam * ΔΓ0 z lam ν μ) -
         (ΔΓ0 z σ ν lam * christoffel4 h₂ z lam σ μ +
            christoffel4 h₂ z σ ν lam * ΔΓ0 z lam σ μ +
            ΔΓ0 z σ ν lam * ΔΓ0 z lam σ μ)) := by
  have hΓ₁_cd : ∀ σ a b : Fin 4, ContDiffOn ℝ 1 (fun w => christoffel4 h₁ w σ a b) U :=
    fun σ a b => contDiffOn_christoffel4_nat 1 hU hc₁ hdet₁ σ a b
  have hΓ₂_cd : ∀ σ a b : Fin 4, ContDiffOn ℝ 1 (fun w => christoffel4 h₂ w σ a b) U :=
    fun σ a b => contDiffOn_christoffel4_nat 1 hU hc₂ hdet₂ σ a b
  have hdΓ₁ : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 h₁ w σ a b) z :=
    fun σ a b => ((hΓ₁_cd σ a b).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hdΓ₂ : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 h₂ w σ a b) z :=
    fun σ a b => ((hΓ₂_cd σ a b).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have htan : ∀ {c : Fin 4}, c ≠ 0 → ∀ σ a b : Fin 4,
      pderiv4 c (fun w => christoffel4 h₁ w σ a b) z -
        pderiv4 c (fun w => christoffel4 h₂ w σ a b) z =
      pderiv4 c (fun w => ΔΓ0 w σ a b) z := by
    intro c hc σ a b
    rw [← pderiv4_sub (hdΓ₁ σ a b) (hdΓ₂ σ a b) c]
    exact pderiv4_eq_on_H_of_eq_on_H hU (fun w hw hw0 => hΔΓ_on_H w hw hw0 σ a b) hz hz0
      ((hdΓ₁ σ a b).fun_sub (hdΓ₂ σ a b)) (hΔΓ_diff σ a b) hc
  have h0_1 : pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ) z =
      pderiv4 0 (fun w => christoffel4 h₂ w 0 ν μ) z +
        pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) z := by
    linarith [pderiv4_sub (hdΓ₁ 0 ν μ) (hdΓ₂ 0 ν μ) 0]
  have hΓ₁_z : ∀ σ a b : Fin 4,
      christoffel4 h₁ z σ a b = christoffel4 h₂ z σ a b + ΔΓ0 z σ a b := fun σ a b => by
    linarith [hΔΓ_on_H z hz hz0 σ a b]
  unfold ricci4 riemann4
  rw [← Finset.sum_sub_distrib]
  simp only [Fin.sum_univ_four, h0_1, hΓ₁_z,
    show ∀ σ : Fin 4, pderiv4 ν (fun w => christoffel4 h₁ w σ σ μ) z =
      pderiv4 ν (fun w => christoffel4 h₂ w σ σ μ) z + pderiv4 ν (fun w => ΔΓ0 w σ σ μ) z from
      fun σ => by linarith [htan hν σ σ μ],
    show pderiv4 1 (fun w => christoffel4 h₁ w 1 ν μ) z =
      pderiv4 1 (fun w => christoffel4 h₂ w 1 ν μ) z + pderiv4 1 (fun w => ΔΓ0 w 1 ν μ) z by
      linarith [htan (by decide : (1 : Fin 4) ≠ 0) 1 ν μ],
    show pderiv4 2 (fun w => christoffel4 h₁ w 2 ν μ) z =
      pderiv4 2 (fun w => christoffel4 h₂ w 2 ν μ) z + pderiv4 2 (fun w => ΔΓ0 w 2 ν μ) z by
      linarith [htan (by decide : (2 : Fin 4) ≠ 0) 2 ν μ],
    show pderiv4 3 (fun w => christoffel4 h₁ w 3 ν μ) z =
      pderiv4 3 (fun w => christoffel4 h₂ w 3 ν μ) z + pderiv4 3 (fun w => ΔΓ0 w 3 ν μ) z by
      linarith [htan (by decide : (3 : Fin 4) ≠ 0) 3 ν μ]]
  ring

/-- Pointwise `∂_u` Christoffel difference along `{u = 0}` when `h₁` and `h₂` agree in 0-jet and
1-jet on `{u = 0}`. -/
lemma pderiv4_zero_christoffel4_sub_on_H_of_jet1_eq {h₁ h₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U)
    (hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0)
    (hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0)
    (h0_eq : ∀ w ∈ U, w 0 = 0 → h₁ w = h₂ w)
    (h1_eq : ∀ w ∈ U, w 0 = 0 → ∀ a p q : Fin 4,
      pderiv4 a (fun u => h₁ u p q) w = pderiv4 a (fun u => h₂ u p q) w)
    {w : Vec4} (hw : w ∈ U) (hw0 : w 0 = 0) (σ a b : Fin 4) :
    let d2 : Fin 4 → Fin 4 → ℝ := fun p q =>
      pderiv4 0 (pderiv4 0 (fun u => h₁ u p q - h₂ u p q)) w
    christoffel4 h₁ w σ a b = christoffel4 h₂ w σ a b ∧
    pderiv4 0 (fun u => christoffel4 h₁ u σ a b - christoffel4 h₂ u σ a b) w =
      (1 / 2 : ℝ) * ∑ ρ : Fin 4, (h₂ w)⁻¹ σ ρ *
        ((if a = 0 then d2 b ρ else 0) + (if b = 0 then d2 a ρ else 0) -
          (if ρ = 0 then d2 a b else 0)) := by
  intro d2
  have hΓ_eq : christoffel4 h₁ w σ a b = christoffel4 h₂ w σ a b := by
    unfold christoffel4
    rw [h0_eq w hw hw0]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [h1_eq w hw hw0 a b ρ, h1_eq w hw hw0 b a ρ, h1_eq w hw hw0 ρ a b]
  refine ⟨hΓ_eq, ?_⟩
  have hca₁ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun u => h₁ u p q) w :=
    fun p q => (hc₁ p q).contDiffAt (hU.mem_nhds hw)
  have hca₂ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun u => h₂ u p q) w :=
    fun p q => (hc₂ p q).contDiffAt (hU.mem_nhds hw)
  have hd₁ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₁ u p q) w :=
    fun p q => (hca₁ p q).differentiableAt (by norm_num)
  have hd₂ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₂ u p q) w :=
    fun p q => (hca₂ p q).differentiableAt (by norm_num)
  have hu₁ : IsUnit (h₁ w).det := isUnit_iff_ne_zero.mpr (hdet₁ w hw)
  have hu₂ : IsUnit (h₂ w).det := isUnit_iff_ne_zero.mpr (hdet₂ w hw)
  have hpd₁ : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 m (fun u => h₁ u p q)) w :=
    fun m p q => (contDiffAt_pderiv4 (n := 1) m (hca₁ p q) (by norm_num)).differentiableAt one_ne_zero
  have hpd₂ : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 m (fun u => h₂ u p q)) w :=
    fun m p q => (contDiffAt_pderiv4 (n := 1) m (hca₂ p q) (by norm_num)).differentiableAt one_ne_zero
  have h2_diff : ∀ m p q : Fin 4,
      pderiv4 0 (pderiv4 m (fun u => h₁ u p q)) w -
        pderiv4 0 (pderiv4 m (fun u => h₂ u p q)) w =
      if m = 0 then d2 p q else 0 := by
    intro m p q
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte, d2]
      have hev : pderiv4 0 (fun u => h₁ u p q - h₂ u p q) =ᶠ[𝓝 w]
          fun u => pderiv4 0 (fun y => h₁ y p q) u - pderiv4 0 (fun y => h₂ y p q) u := by
        filter_upwards [hU.mem_nhds hw] with u hu
        exact pderiv4_sub
          (((hc₁ p q).contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num))
          (((hc₂ p q).contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num)) 0
      rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_sub (hpd₁ 0 p q) (hpd₂ 0 p q) 0]
    · simp only [hm, ↓reduceIte]
      rw [pderiv4_comm 0 m (hca₁ p q), pderiv4_comm 0 m (hca₂ p q)]
      have heq := pderiv4_eq_on_H_of_eq_on_H hU
        (fun u hu hu0 => h1_eq u hu hu0 0 p q) hw hw0 (hpd₁ 0 p q) (hpd₂ 0 p q) hm
      linarith
  have hpinv_eq : ∀ ρ : Fin 4,
      pderiv4 0 (fun u => (h₁ u)⁻¹ σ ρ) w = pderiv4 0 (fun u => (h₂ u)⁻¹ σ ρ) w := by
    intro ρ
    rw [pderiv4_matrix_inv_entry4 hu₁ hd₁ 0 σ ρ, pderiv4_matrix_inv_entry4 hu₂ hd₂ 0 σ ρ]
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [h0_eq w hw hw0, h1_eq w hw hw0 0 p q]
  have hdΓ₁ : DifferentiableAt ℝ (fun u => christoffel4 h₁ u σ a b) w :=
    ((contDiffOn_christoffel4_nat 1 hU hc₁ hdet₁ σ a b).contDiffAt
      (hU.mem_nhds hw)).differentiableAt one_ne_zero
  have hdΓ₂ : DifferentiableAt ℝ (fun u => christoffel4 h₂ u σ a b) w :=
    ((contDiffOn_christoffel4_nat 1 hU hc₂ hdet₂ σ a b).contDiffAt
      (hU.mem_nhds hw)).differentiableAt one_ne_zero
  rw [pderiv4_sub hdΓ₁ hdΓ₂ 0]
  unfold christoffel4
  rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
      (differentiableAt_matrix_inv_entry4 hd₁ hu₁ σ ρ).fun_mul
        (((hpd₁ a b ρ).fun_add (hpd₁ b a ρ)).fun_sub (hpd₁ ρ a b))) (1 / 2 : ℝ) 0,
    pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
      (differentiableAt_matrix_inv_entry4 hd₂ hu₂ σ ρ).fun_mul
        (((hpd₂ a b ρ).fun_add (hpd₂ b a ρ)).fun_sub (hpd₂ ρ a b))) (1 / 2 : ℝ) 0,
    ← mul_sub,
    pderiv4_sum Finset.univ (fun ρ _ =>
      (differentiableAt_matrix_inv_entry4 hd₁ hu₁ σ ρ).fun_mul
        (((hpd₁ a b ρ).fun_add (hpd₁ b a ρ)).fun_sub (hpd₁ ρ a b))) 0,
    pderiv4_sum Finset.univ (fun ρ _ =>
      (differentiableAt_matrix_inv_entry4 hd₂ hu₂ σ ρ).fun_mul
        (((hpd₂ a b ρ).fun_add (hpd₂ b a ρ)).fun_sub (hpd₂ ρ a b))) 0,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [pderiv4_mul (differentiableAt_matrix_inv_entry4 hd₁ hu₁ σ ρ)
      (((hpd₁ a b ρ).fun_add (hpd₁ b a ρ)).fun_sub (hpd₁ ρ a b)) 0,
    pderiv4_mul (differentiableAt_matrix_inv_entry4 hd₂ hu₂ σ ρ)
      (((hpd₂ a b ρ).fun_add (hpd₂ b a ρ)).fun_sub (hpd₂ ρ a b)) 0,
    pderiv4_sub ((hpd₁ a b ρ).fun_add (hpd₁ b a ρ)) (hpd₁ ρ a b) 0,
    pderiv4_sub ((hpd₂ a b ρ).fun_add (hpd₂ b a ρ)) (hpd₂ ρ a b) 0,
    pderiv4_add (hpd₁ a b ρ) (hpd₁ b a ρ) 0,
    pderiv4_add (hpd₂ a b ρ) (hpd₂ b a ρ) 0,
    hpinv_eq ρ, h0_eq w hw hw0,
    h1_eq w hw hw0 a b ρ, h1_eq w hw hw0 b a ρ, h1_eq w hw hw0 ρ a b]
  have h_a := h2_diff a b ρ
  have h_b := h2_diff b a ρ
  have h_r := h2_diff ρ a b
  linarith [congr_arg (fun t => (h₂ w)⁻¹ σ ρ * t)
    (show (pderiv4 0 (pderiv4 a (fun u => h₁ u b ρ)) w +
          pderiv4 0 (pderiv4 b (fun u => h₁ u a ρ)) w -
          pderiv4 0 (pderiv4 ρ (fun u => h₁ u a b)) w) -
        (pderiv4 0 (pderiv4 a (fun u => h₂ u b ρ)) w +
          pderiv4 0 (pderiv4 b (fun u => h₂ u a ρ)) w -
          pderiv4 0 (pderiv4 ρ (fun u => h₂ u a b)) w) =
        (if a = 0 then d2 b ρ else 0) + (if b = 0 then d2 a ρ else 0) -
          (if ρ = 0 then d2 a b else 0) by linarith)]

/-- Master order-`u²` `∂_u` Ricci difference decomposition at `z ∈ U` (`z 0 = 0`) for any `ν ≠ 0`
when `christoffel4 h₁ = christoffel4 h₂` on `{u = 0}`. -/
lemma pderiv4_zero_ricci4_sub_of_dGamma_on_H {h₁ h₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₁ w p q) U)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₂ w p q) U)
    (hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0)
    (hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0)
    (hΓ_eq_H : ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b = christoffel4 h₂ w σ a b)
    {DΓ0 : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hDΓ_on_H : ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      pderiv4 0 (fun u => christoffel4 h₁ u σ a b - christoffel4 h₂ u σ a b) w = DΓ0 w σ a b)
    {z : Vec4} (hz : z ∈ U) (hz0 : z 0 = 0)
    (hDΓ_diff : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => DΓ0 w σ a b) z)
    (μ : Fin 4) {ν : Fin 4} (hν : ν ≠ 0) :
    pderiv4 0 (fun w => ricci4 h₁ w μ ν) z - pderiv4 0 (fun w => ricci4 h₂ w μ ν) z =
      pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ)) z +
      ((pderiv4 1 (fun w => DΓ0 w 1 ν μ) z +
          pderiv4 2 (fun w => DΓ0 w 2 ν μ) z +
          pderiv4 3 (fun w => DΓ0 w 3 ν μ) z) -
        ∑ σ : Fin 4, pderiv4 ν (fun w => DΓ0 w σ σ μ) z) +
      ∑ σ : Fin 4, ∑ lam : Fin 4,
        ((DΓ0 z σ σ lam * christoffel4 h₂ z lam ν μ +
            christoffel4 h₂ z σ σ lam * DΓ0 z lam ν μ) -
         (DΓ0 z σ ν lam * christoffel4 h₂ z lam σ μ +
            christoffel4 h₂ z σ ν lam * DΓ0 z lam σ μ)) := by
  have hΓ₁_cd : ∀ σ a b : Fin 4, ContDiffOn ℝ 2 (fun w => christoffel4 h₁ w σ a b) U :=
    fun σ a b => contDiffOn_christoffel4_nat 2 hU hc₁ hdet₁ σ a b
  have hΓ₂_cd : ∀ σ a b : Fin 4, ContDiffOn ℝ 2 (fun w => christoffel4 h₂ w σ a b) U :=
    fun σ a b => contDiffOn_christoffel4_nat 2 hU hc₂ hdet₂ σ a b
  have hΓ₁_at : ∀ σ a b : Fin 4, ContDiffAt ℝ 2 (fun w => christoffel4 h₁ w σ a b) z :=
    fun σ a b => (hΓ₁_cd σ a b).contDiffAt (hU.mem_nhds hz)
  have hΓ₂_at : ∀ σ a b : Fin 4, ContDiffAt ℝ 2 (fun w => christoffel4 h₂ w σ a b) z :=
    fun σ a b => (hΓ₂_cd σ a b).contDiffAt (hU.mem_nhds hz)
  have hdΓ₁ : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 h₁ w σ a b) z :=
    fun σ a b => (hΓ₁_at σ a b).differentiableAt (by norm_num)
  have hdΓ₂ : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 h₂ w σ a b) z :=
    fun σ a b => (hΓ₂_at σ a b).differentiableAt (by norm_num)
  have hdpΓ₁ : ∀ α σ a b : Fin 4,
      DifferentiableAt ℝ (pderiv4 α (fun w => christoffel4 h₁ w σ a b)) z :=
    fun α σ a b => (contDiffAt_pderiv4 (n := 1) α (hΓ₁_at σ a b)
      (by norm_num)).differentiableAt one_ne_zero
  have hdpΓ₂ : ∀ α σ a b : Fin 4,
      DifferentiableAt ℝ (pderiv4 α (fun w => christoffel4 h₂ w σ a b)) z :=
    fun α σ a b => (contDiffAt_pderiv4 (n := 1) α (hΓ₂_at σ a b)
      (by norm_num)).differentiableAt one_ne_zero
  have hDΓ_z : ∀ σ a b : Fin 4,
      pderiv4 0 (fun w => christoffel4 h₁ w σ a b) z =
        pderiv4 0 (fun w => christoffel4 h₂ w σ a b) z + DΓ0 z σ a b := fun σ a b => by
    have h := hDΓ_on_H z hz hz0 σ a b
    rw [pderiv4_sub (hdΓ₁ σ a b) (hdΓ₂ σ a b) 0] at h
    linarith
  have htan2 : ∀ {c : Fin 4}, c ≠ 0 → ∀ σ a b : Fin 4,
      pderiv4 0 (pderiv4 c (fun w => christoffel4 h₁ w σ a b)) z -
        pderiv4 0 (pderiv4 c (fun w => christoffel4 h₂ w σ a b)) z =
      pderiv4 c (fun w => DΓ0 w σ a b) z := by
    intro c hc σ a b
    rw [pderiv4_comm 0 c (hΓ₁_at σ a b), pderiv4_comm 0 c (hΓ₂_at σ a b),
      ← pderiv4_sub (hdpΓ₁ 0 σ a b) (hdpΓ₂ 0 σ a b) c]
    have hev : (fun w => pderiv4 0 (fun u => christoffel4 h₁ u σ a b) w -
          pderiv4 0 (fun u => christoffel4 h₂ u σ a b) w) =ᶠ[𝓝 z]
        pderiv4 0 (fun u => christoffel4 h₁ u σ a b - christoffel4 h₂ u σ a b) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact (pderiv4_sub
        (((hΓ₁_cd σ a b).contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num))
        (((hΓ₂_cd σ a b).contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)) 0).symm
    rw [pderiv4_eq_of_eventuallyEq hev c]
    exact pderiv4_eq_on_H_of_eq_on_H hU (fun w hw hw0 => hDΓ_on_H w hw hw0 σ a b) hz hz0
      (contDiffAt_pderiv4 (n := 1) 0 ((hΓ₁_at σ a b).sub (hΓ₂_at σ a b))
        (by norm_num) |>.differentiableAt one_ne_zero)
      (hDΓ_diff σ a b) hc
  have h00_sub :
      pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ)) z -
        pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₂ w 0 ν μ)) z =
      pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ)) z := by
    have hev : pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) =ᶠ[𝓝 z]
        fun w => pderiv4 0 (fun u => christoffel4 h₁ u 0 ν μ) w -
          pderiv4 0 (fun u => christoffel4 h₂ u 0 ν μ) w := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact pderiv4_sub
        (((hΓ₁_cd 0 ν μ).contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num))
        (((hΓ₂_cd 0 ν μ).contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)) 0
    rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_sub (hdpΓ₁ 0 0 ν μ) (hdpΓ₂ 0 0 ν μ) 0]
  unfold ricci4 riemann4
  have dq₁ : ∀ σ : Fin 4, DifferentiableAt ℝ
      (fun w => ∑ lam : Fin 4,
        (christoffel4 h₁ w σ σ lam * christoffel4 h₁ w lam ν μ -
          christoffel4 h₁ w σ ν lam * christoffel4 h₁ w lam σ μ)) z := fun σ =>
    DifferentiableAt.fun_sum fun lam _ =>
      (((hdΓ₁ σ σ lam).fun_mul (hdΓ₁ lam ν μ)).fun_sub
        ((hdΓ₁ σ ν lam).fun_mul (hdΓ₁ lam σ μ)))
  have dq₂ : ∀ σ : Fin 4, DifferentiableAt ℝ
      (fun w => ∑ lam : Fin 4,
        (christoffel4 h₂ w σ σ lam * christoffel4 h₂ w lam ν μ -
          christoffel4 h₂ w σ ν lam * christoffel4 h₂ w lam σ μ)) z := fun σ =>
    DifferentiableAt.fun_sum fun lam _ =>
      (((hdΓ₂ σ σ lam).fun_mul (hdΓ₂ lam ν μ)).fun_sub
        ((hdΓ₂ σ ν lam).fun_mul (hdΓ₂ lam σ μ)))
  rw [pderiv4_sum Finset.univ (fun σ _ =>
      (((hdpΓ₁ σ σ ν μ).fun_sub (hdpΓ₁ ν σ σ μ)).fun_add (dq₁ σ))) 0,
    pderiv4_sum Finset.univ (fun σ _ =>
      (((hdpΓ₂ σ σ ν μ).fun_sub (hdpΓ₂ ν σ σ μ)).fun_add (dq₂ σ))) 0,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ σ : Fin 4,
      pderiv4 0 (fun w => pderiv4 σ (fun u => christoffel4 h₁ u σ ν μ) w -
          pderiv4 ν (fun u => christoffel4 h₁ u σ σ μ) w +
          ∑ lam : Fin 4,
            (christoffel4 h₁ w σ σ lam * christoffel4 h₁ w lam ν μ -
              christoffel4 h₁ w σ ν lam * christoffel4 h₁ w lam σ μ)) z -
      pderiv4 0 (fun w => pderiv4 σ (fun u => christoffel4 h₂ u σ ν μ) w -
          pderiv4 ν (fun u => christoffel4 h₂ u σ σ μ) w +
          ∑ lam : Fin 4,
            (christoffel4 h₂ w σ σ lam * christoffel4 h₂ w lam ν μ -
              christoffel4 h₂ w σ ν lam * christoffel4 h₂ w lam σ μ)) z =
      (pderiv4 0 (pderiv4 σ (fun u => christoffel4 h₁ u σ ν μ)) z -
        pderiv4 0 (pderiv4 σ (fun u => christoffel4 h₂ u σ ν μ)) z) -
      pderiv4 ν (fun w => DΓ0 w σ σ μ) z +
      ∑ lam : Fin 4,
        ((DΓ0 z σ σ lam * christoffel4 h₂ z lam ν μ +
            christoffel4 h₂ z σ σ lam * DΓ0 z lam ν μ) -
         (DΓ0 z σ ν lam * christoffel4 h₂ z lam σ μ +
            christoffel4 h₂ z σ ν lam * DΓ0 z lam σ μ)) := by
    intro σ
    rw [pderiv4_add ((hdpΓ₁ σ σ ν μ).fun_sub (hdpΓ₁ ν σ σ μ)) (dq₁ σ) 0,
      pderiv4_add ((hdpΓ₂ σ σ ν μ).fun_sub (hdpΓ₂ ν σ σ μ)) (dq₂ σ) 0,
      pderiv4_sub (hdpΓ₁ σ σ ν μ) (hdpΓ₁ ν σ σ μ) 0,
      pderiv4_sub (hdpΓ₂ σ σ ν μ) (hdpΓ₂ ν σ σ μ) 0,
      pderiv4_sum Finset.univ (fun lam _ =>
        (((hdΓ₁ σ σ lam).fun_mul (hdΓ₁ lam ν μ)).fun_sub
          ((hdΓ₁ σ ν lam).fun_mul (hdΓ₁ lam σ μ)))) 0,
      pderiv4_sum Finset.univ (fun lam _ =>
        (((hdΓ₂ σ σ lam).fun_mul (hdΓ₂ lam ν μ)).fun_sub
          ((hdΓ₂ σ ν lam).fun_mul (hdΓ₂ lam σ μ)))) 0]
    have hq_lam : ∀ lam : Fin 4,
        pderiv4 0 (fun w => christoffel4 h₁ w σ σ lam * christoffel4 h₁ w lam ν μ -
            christoffel4 h₁ w σ ν lam * christoffel4 h₁ w lam σ μ) z -
        pderiv4 0 (fun w => christoffel4 h₂ w σ σ lam * christoffel4 h₂ w lam ν μ -
            christoffel4 h₂ w σ ν lam * christoffel4 h₂ w lam σ μ) z =
        (DΓ0 z σ σ lam * christoffel4 h₂ z lam ν μ +
            christoffel4 h₂ z σ σ lam * DΓ0 z lam ν μ) -
        (DΓ0 z σ ν lam * christoffel4 h₂ z lam σ μ +
            christoffel4 h₂ z σ ν lam * DΓ0 z lam σ μ) := fun lam => by
      rw [pderiv4_sub ((hdΓ₁ σ σ lam).fun_mul (hdΓ₁ lam ν μ))
          ((hdΓ₁ σ ν lam).fun_mul (hdΓ₁ lam σ μ)) 0,
        pderiv4_sub ((hdΓ₂ σ σ lam).fun_mul (hdΓ₂ lam ν μ))
          ((hdΓ₂ σ ν lam).fun_mul (hdΓ₂ lam σ μ)) 0,
        pderiv4_mul (hdΓ₁ σ σ lam) (hdΓ₁ lam ν μ) 0,
        pderiv4_mul (hdΓ₂ σ σ lam) (hdΓ₂ lam ν μ) 0,
        pderiv4_mul (hdΓ₁ σ ν lam) (hdΓ₁ lam σ μ) 0,
        pderiv4_mul (hdΓ₂ σ ν lam) (hdΓ₂ lam σ μ) 0,
        hΓ_eq_H z hz hz0 σ σ lam, hΓ_eq_H z hz hz0 lam ν μ,
        hΓ_eq_H z hz hz0 σ ν lam, hΓ_eq_H z hz hz0 lam σ μ,
        hDΓ_z σ σ lam, hDΓ_z lam ν μ, hDΓ_z σ ν lam, hDΓ_z lam σ μ]
      ring
    have hq_sum : (∑ lam : Fin 4,
          pderiv4 0 (fun w => christoffel4 h₁ w σ σ lam * christoffel4 h₁ w lam ν μ -
            christoffel4 h₁ w σ ν lam * christoffel4 h₁ w lam σ μ) z) -
        (∑ lam : Fin 4,
          pderiv4 0 (fun w => christoffel4 h₂ w σ σ lam * christoffel4 h₂ w lam ν μ -
            christoffel4 h₂ w σ ν lam * christoffel4 h₂ w lam σ μ) z) =
        ∑ lam : Fin 4,
          ((DΓ0 z σ σ lam * christoffel4 h₂ z lam ν μ +
              christoffel4 h₂ z σ σ lam * DΓ0 z lam ν μ) -
           (DΓ0 z σ ν lam * christoffel4 h₂ z lam σ μ +
              christoffel4 h₂ z σ ν lam * DΓ0 z lam σ μ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun lam _ => hq_lam lam
    have hν_σ := htan2 hν σ σ μ
    linarith
  rw [Finset.sum_congr rfl fun σ _ => hterm σ]
  simp only [Fin.sum_univ_four, h00_sub,
    htan2 (by decide : (1 : Fin 4) ≠ 0) 1 ν μ,
    htan2 (by decide : (2 : Fin 4) ≠ 0) 2 ν μ,
    htan2 (by decide : (3 : Fin 4) ≠ 0) 3 ν μ]
  ring

/-- Closed-form derivative table of `jetDoubleNullMetric4 J.toStage0` along `{u = 0}`. -/
def stage0MetricDeriv4 (J : DoubleNullJetData4) (z : Vec4) (m p q : Fin 4) : ℝ :=
  if m = 0 then 0
  else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) then -4 * J.Ω₀ z * pderiv4 m J.Ω₀ z
  else if p = 2 ∧ q = 2 then pderiv4 m J.g22 z
  else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then pderiv4 m J.g23 z
  else if p = 3 ∧ q = 3 then pderiv4 m J.g33 z
  else 0

/-- Closed-form Christoffel table of `jetDoubleNullMetric4 J.toStage0` along `{u = 0}`. -/
def stage0Gamma4 (J : DoubleNullJetData4) (z : Vec4) (σ a b : Fin 4) : ℝ :=
  let ginv := doubleNullInvMat4 J.Ω₀ (fun _ => 0) (fun _ => 0) J.g22 J.g23 J.g33 z
  (1 / 2 : ℝ) * ∑ ρ : Fin 4, ginv σ ρ *
    (stage0MetricDeriv4 J z a b ρ + stage0MetricDeriv4 J z b a ρ -
      stage0MetricDeriv4 J z ρ a b)

lemma christoffel4_toStage0_on_H {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 1 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) (σ a b : Fin 4) :
    christoffel4 (jetDoubleNullMetric4 J.toStage0) z σ a b = stage0Gamma4 J z σ a b := by
  let g0 := jetDoubleNullMetric4 J.toStage0
  have hpz : projH4 z = z := projH4_eq_self hz0
  have hopen := isOpen_cylH4 v_lo v_hi
  have hg0_eq : ∀ u : Vec4,
      g0 u = doubleNullMetric4 (fun y => J.Ω₀ (projH4 y)) (fun _ => 0) (fun _ => 0)
        (fun y => J.g22 (projH4 y)) (fun y => J.g23 (projH4 y)) (fun y => J.g33 (projH4 y)) u := by
    intro u
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [g0, jetDoubleNullMetric4, DoubleNullJetData4.toStage0, jetOmega4, jetBeta2, jetBeta3,
        jetGamma22, jetGamma23, jetGamma33, doubleNullMetric4]
  have hinv_z : (g0 z)⁻¹ =
      doubleNullInvMat4 J.Ω₀ (fun _ => 0) (fun _ => 0) J.g22 J.g23 J.g33 z := by
    dsimp only [g0]
    rw [jetDoubleNullMetric4_at_zero J.toStage0 hz0]
    dsimp only [DoubleNullJetData4.toStage0]
    exact inv_doubleNullMetric4 (ne_of_gt (hΩ₀_pos z hz)) (ne_of_gt (hdet0_pos z hz))
  have hp_g0 : ∀ m p q : Fin 4,
      pderiv4 m (fun u => g0 u p q) z = stage0MetricDeriv4 J z m p q := by
    intro m p q
    by_cases hm : m = 0
    · subst hm
      have hcomp : (fun u => g0 u p q) = fun u => (fun w => g0 w p q) (projH4 u) := by
        ext u
        have h1 := congr_fun (congr_fun (hg0_eq u) p) q
        have h2 := congr_fun (congr_fun (hg0_eq (projH4 u)) p) q
        dsimp only at h1 h2 ⊢
        rw [h1, h2]
        fin_cases p <;> fin_cases q <;> simp [doubleNullMetric4]
      rw [hcomp, pderiv4_comp_projH4_zero (fun w => g0 w p q) z]
      simp [stage0MetricDeriv4]
    · have hΩ_d : DifferentiableAt ℝ J.Ω₀ (projH4 z) := by
        rw [hpz]; exact (hJ.hΩ₀.contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero
      have hΩ_c_d : DifferentiableAt ℝ (fun u => J.Ω₀ (projH4 u)) z :=
        hΩ_d.comp z projH4CLM.differentiableAt
      have h22_d : DifferentiableAt ℝ J.g22 (projH4 z) := by
        rw [hpz]; exact (hJ.hg22.contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero
      have h23_d : DifferentiableAt ℝ J.g23 (projH4 z) := by
        rw [hpz]; exact (hJ.hg23.contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero
      have h33_d : DifferentiableAt ℝ J.g33 (projH4 z) := by
        rw [hpz]; exact (hJ.hg33.contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero
      have h01 : pderiv4 m (fun u => (-2 : ℝ) * (J.Ω₀ (projH4 u)) ^ 2) z =
          -4 * J.Ω₀ z * pderiv4 m J.Ω₀ z := by
        have hfn : (fun u => (-2 : ℝ) * (J.Ω₀ (projH4 u)) ^ 2) =
            fun u => (-2 : ℝ) * (J.Ω₀ (projH4 u) * J.Ω₀ (projH4 u)) := by ext u; ring
        rw [hfn, pderiv4_const_mul (hΩ_c_d.fun_mul hΩ_c_d) (-2) m,
          pderiv4_mul hΩ_c_d hΩ_c_d m, pderiv4_comp_projH4_ne_zero hΩ_d hm, hpz]
        ring
      fin_cases p <;> fin_cases q <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, stage0MetricDeriv4, hm,
          Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
          or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
      · have hfn : (fun u => g0 u 0 0) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 0 1) = fun u => (-2 : ℝ) * (J.Ω₀ (projH4 u)) ^ 2 := by
          ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, h01]
      · have hfn : (fun u => g0 u 0 2) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 0 3) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 1 0) = fun u => (-2 : ℝ) * (J.Ω₀ (projH4 u)) ^ 2 := by
          ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, h01]
      · have hfn : (fun u => g0 u 1 1) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 1 2) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 1 3) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 2 0) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 2 1) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 2 2) = fun u => J.g22 (projH4 u) := by
          ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_comp_projH4_ne_zero h22_d hm, hpz]
      · have hfn : (fun u => g0 u 2 3) = fun u => J.g23 (projH4 u) := by
          ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_comp_projH4_ne_zero h23_d hm, hpz]
      · have hfn : (fun u => g0 u 3 0) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 3 1) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 3 2) = fun u => J.g23 (projH4 u) := by
          ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_comp_projH4_ne_zero h23_d hm, hpz]
      · have hfn : (fun u => g0 u 3 3) = fun u => J.g33 (projH4 u) := by
          ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_comp_projH4_ne_zero h33_d hm, hpz]
  change christoffel4 g0 z σ a b = stage0Gamma4 J z σ a b
  unfold christoffel4 stage0Gamma4
  rw [hinv_z]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [hp_g0 a b ρ, hp_g0 b a ρ, hp_g0 ρ a b]

lemma pderiv4_zero_two_mul_vanish {A B : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hA : ContDiffOn ℝ 2 A U) (hB : ContDiffOn ℝ 2 B U)
    {z : Vec4} (hz : z ∈ U)
    (hA0 : A z = 0) (hA1 : pderiv4 0 A z = 0) (hB0 : B z = 0) :
    pderiv4 0 (pderiv4 0 (fun w => A w * B w)) z = 0 := by
  have hev : pderiv4 0 (fun w => A w * B w) =ᶠ[𝓝 z]
      fun w => pderiv4 0 A w * B w + A w * pderiv4 0 B w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact pderiv4_mul
      ((hA.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num))
      ((hB.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)) 0
  have hAz := hA.contDiffAt (hU.mem_nhds hz)
  have hBz := hB.contDiffAt (hU.mem_nhds hz)
  have hdA : DifferentiableAt ℝ A z := hAz.differentiableAt (by norm_num)
  have hdB : DifferentiableAt ℝ B z := hBz.differentiableAt (by norm_num)
  have hdpA : DifferentiableAt ℝ (pderiv4 0 A) z :=
    (contDiffAt_pderiv4 (n := 1) 0 hAz (by norm_num)).differentiableAt one_ne_zero
  have hdpB : DifferentiableAt ℝ (pderiv4 0 B) z :=
    (contDiffAt_pderiv4 (n := 1) 0 hBz (by norm_num)).differentiableAt one_ne_zero
  rw [pderiv4_eq_of_eventuallyEq hev 0,
    pderiv4_add (hdpA.fun_mul hdB) (hdA.fun_mul hdpB) 0,
    pderiv4_mul hdpA hdB 0, pderiv4_mul hdA hdpB 0, hA0, hA1, hB0]
  ring

end TruthMines.SubextremalKerrHorizonGluing
