module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TruthMines.Results.SubextremalKerrHorizonGluing.DoubleNullJetSolver
public import TruthMines.BlackHoleUniqueness.ChartPullback4

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 1. Matrix-Valued Continuous Linear Map Helper and Projection-Composed Curvature Smoothness -/

/-- Basis elementary operator `E_{i j} : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)` sending `y` to
`k ↦ (if k = i then y j else 0)`. -/
def elemFinCLM (n : ℕ) (i j : Fin n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).smulRight
    (Pi.single i (1 : ℝ))

@[simp] lemma elemFinCLM_apply {n : ℕ} (i j : Fin n) (y : Fin n → ℝ) (k : Fin n) :
    elemFinCLM n i j y k = if k = i then y j else 0 := by
  simp [elemFinCLM, Pi.single_apply]

/-- Assembles an `n × n` matrix of scalar coefficient fields `a i j : Vec4 → ℝ` into a
`C^s`-compatible operator field `Vec4 → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))`. -/
def matFinCLMField (n : ℕ) (a : Fin n → Fin n → Vec4 → ℝ) (z : Vec4) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ∑ i : Fin n, ∑ j : Fin n, (a i j z) • elemFinCLM n i j

@[simp] lemma matFinCLMField_apply {n : ℕ} (a : Fin n → Fin n → Vec4 → ℝ)
    (z : Vec4) (y : Fin n → ℝ) (i : Fin n) :
    matFinCLMField n a z y i = ∑ j : Fin n, a i j z * y j := by
  simp only [matFinCLMField, _root_.sum_apply, _root_.smul_apply,
    Finset.sum_apply, Pi.smul_apply, elemFinCLM_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi; simp [hbi.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma contDiffOn_matFinCLMField {s : WithTop ℕ∞} {n : ℕ}
    {a : Fin n → Fin n → Vec4 → ℝ} {U : Set Vec4}
    (ha : ∀ i j : Fin n, ContDiffOn ℝ s (a i j) U) :
    ContDiffOn ℝ s (matFinCLMField n a) U :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (ha i j).smul contDiffOn_const

lemma contDiffOn_vecFinField {s : WithTop ℕ∞} {n : ℕ}
    {f : Fin n → Vec4 → ℝ} {U : Set Vec4}
    (hf : ∀ i : Fin n, ContDiffOn ℝ s (f i) U) :
    ContDiffOn ℝ s (fun z : Vec4 => fun i : Fin n => f i z) U :=
  contDiffOn_pi.mpr hf

lemma projH4_mapsTo_jetDoubleNullDomain4 {v_lo v_hi : ℝ} (J : DoubleNullJetData4)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2) :
    MapsTo projH4 (cylH4 v_lo v_hi) (jetDoubleNullDomain4 v_lo v_hi J) := by
  intro z hz
  have hp : projH4 z ∈ cylH4 v_lo v_hi := projH4_mem_cylH4.mpr hz
  exact mem_jetDoubleNullDomain4_of_zero hp (projH4_zero z) (hg22_pos _ hp) (hdet0_pos _ hp)

/-- Because `projH4` maps all of `cylH4 v_lo v_hi` into `{u = 0} ⊆ jetDoubleNullDomain4 v_lo v_hi J`,
the hypersurface restriction `z ↦ ricci4 (jetDoubleNullMetric4 J) (projH4 z) μ ν` is globally
`C^s` on the entire cylinder `cylH4 v_lo v_hi` whenever `J` is `C^{s + 2}` on `cylH4 v_lo v_hi`. -/
lemma contDiffOn_ricci4_jet_projH4 (s : ℕ) {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 (s + 2) v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    (μ ν : Fin 4) :
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (fun z => ricci4 (jetDoubleNullMetric4 J) (projH4 z) μ ν) (cylH4 v_lo v_hi) := by
  let U := jetDoubleNullDomain4 v_lo v_hi J
  have hU_open : IsOpen U := isOpen_jetDoubleNullDomain4 hJ
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1
  have hric : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (fun w => ricci4 (jetDoubleNullMetric4 J) w μ ν) U :=
    contDiffOn_ricci4_nat s hU_open
      (fun a b => (contDiffOn_jetDoubleNullMetric4 hJ a b).mono hU_sub)
      (fun _ hw => det_jetDoubleNullMetric4_ne_zero hΩ₀_pos hw) μ ν
  exact hric.comp contDiff_projH4.contDiffOn
    (projH4_mapsTo_jetDoubleNullDomain4 J hg22_pos hdet0_pos)

/-- Similarly, `z ↦ pderiv4 0 (ricci4 (jetDoubleNullMetric4 J) · μ ν) (projH4 z)` is globally
`C^s` on the entire cylinder `cylH4 v_lo v_hi` whenever `J` is `C^{s + 3}` on `cylH4 v_lo v_hi`. -/
lemma contDiffOn_pderiv4_zero_ricci4_jet_projH4 (s : ℕ) {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 (s + 3) v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    (μ ν : Fin 4) :
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (fun z => pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J) w μ ν) (projH4 z))
      (cylH4 v_lo v_hi) := by
  let U := jetDoubleNullDomain4 v_lo v_hi J
  have hU_open : IsOpen U := isOpen_jetDoubleNullDomain4 hJ
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1
  have hric : ContDiffOn ℝ (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun w => ricci4 (jetDoubleNullMetric4 J) w μ ν) U :=
    contDiffOn_ricci4_nat (s + 1) hU_open
      (fun a b => (contDiffOn_jetDoubleNullMetric4 hJ a b).mono hU_sub)
      (fun _ hw => det_jetDoubleNullMetric4_ne_zero hΩ₀_pos hw) μ ν
  have hp0 : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J) w μ ν)) U :=
    contDiffOn_pderiv4_of_open s 0 hU_open hric
  exact hp0.comp contDiff_projH4.contDiffOn
    (projH4_mapsTo_jetDoubleNullDomain4 J hg22_pos hdet0_pos)

lemma ricci4_jet_symm_on_H {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) (μ ν : Fin 4) :
    ricci4 (jetDoubleNullMetric4 J) z μ ν = ricci4 (jetDoubleNullMetric4 J) z ν μ := by
  let U := jetDoubleNullDomain4 v_lo v_hi J
  exact ricci4_symm_on (isOpen_jetDoubleNullDomain4 hJ)
    (fun a b => (contDiffOn_jetDoubleNullMetric4 hJ a b).mono fun _ hw => hw.1)
    (fun w hw => (isLorentzian_jetDoubleNullMetric4 hΩ₀_pos w hw).isSymm)
    (fun _ hw => det_jetDoubleNullMetric4_ne_zero hΩ₀_pos hw)
    (mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)) μ ν

lemma pderiv4_zero_ricci4_jet_symm_on_H {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 3 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) (μ ν : Fin 4) :
    pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J) w μ ν) z =
      pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J) w ν μ) z := by
  let U := jetDoubleNullDomain4 v_lo v_hi J
  have hU_open : IsOpen U := isOpen_jetDoubleNullDomain4 hJ
  have hz_U : z ∈ U := mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)
  refine pderiv4_eq_of_eventuallyEq ?_ 0
  filter_upwards [hU_open.mem_nhds hz_U] with w hw
  exact ricci4_symm_on hU_open
    (fun a b => ((contDiffOn_jetDoubleNullMetric4 hJ a b).of_le (by norm_num)).mono fun _ hu => hu.1)
    (fun u hu => (isLorentzian_jetDoubleNullMetric4 hΩ₀_pos u hu).isSymm)
    (fun _ hu => det_jetDoubleNullMetric4_ne_zero hΩ₀_pos hu) hw μ ν

/-! ### 2. Modular 8-Stage Double-Null Characteristic Vacuum `u`-Jet Solver -/

/-- Bundled tangential Stage-0 data `(Ω₀, g22, g23, g33)` and single-sphere initial slice data
`(b12_init, b13_init, k22_init, k23_init, k33_init, w1_init, h22_init, h23_init, w2_init)` at
`v = v₀` for constructing a 4D vacuum double-null 3-jet along `{u = 0} ∩ cylH4 v_lo v_hi`. -/
structure VacuumJetInitialData4 where
  Ω₀       : Vec4 → ℝ
  g22      : Vec4 → ℝ
  g23      : Vec4 → ℝ
  g33      : Vec4 → ℝ
  b12_init : Vec4 → ℝ := fun _ => 0
  b13_init : Vec4 → ℝ := fun _ => 0
  k22_init : Vec4 → ℝ := fun _ => 0
  k23_init : Vec4 → ℝ := fun _ => 0
  k33_init : Vec4 → ℝ := fun _ => 0
  w1_init  : Vec4 → ℝ := fun _ => 0
  h22_init : Vec4 → ℝ := fun _ => 0
  h23_init : Vec4 → ℝ := fun _ => 0
  w2_init  : Vec4 → ℝ := fun _ => 0

/-- `C^s` regularity of all 13 input fields of `VacuumJetInitialData4` on `cylH4 v_lo v_hi`. -/
structure VacuumJetInitialContDiffOn4 (s : ℕ) (v_lo v_hi : ℝ)
    (I : VacuumJetInitialData4) : Prop where
  hΩ₀       : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.Ω₀ (cylH4 v_lo v_hi)
  hg22      : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.g22 (cylH4 v_lo v_hi)
  hg23      : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.g23 (cylH4 v_lo v_hi)
  hg33      : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.g33 (cylH4 v_lo v_hi)
  hb12_init : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.b12_init (cylH4 v_lo v_hi)
  hb13_init : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.b13_init (cylH4 v_lo v_hi)
  hk22_init : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.k22_init (cylH4 v_lo v_hi)
  hk23_init : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.k23_init (cylH4 v_lo v_hi)
  hk33_init : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.k33_init (cylH4 v_lo v_hi)
  hw1_init  : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.w1_init (cylH4 v_lo v_hi)
  hh22_init : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.h22_init (cylH4 v_lo v_hi)
  hh23_init : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.h23_init (cylH4 v_lo v_hi)
  hw2_init  : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.w2_init (cylH4 v_lo v_hi)

lemma VacuumJetInitialContDiffOn4.of_le {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) {v_lo v_hi : ℝ}
    {I : VacuumJetInitialData4} (hI : VacuumJetInitialContDiffOn4 s₂ v_lo v_hi I) :
    VacuumJetInitialContDiffOn4 s₁ v_lo v_hi I := by
  have h : ((s₁ : ℕ∞) : WithTop ℕ∞) ≤ ((s₂ : ℕ∞) : WithTop ℕ∞) := by norm_cast
  exact ⟨hI.hΩ₀.of_le h, hI.hg22.of_le h, hI.hg23.of_le h, hI.hg33.of_le h,
    hI.hb12_init.of_le h, hI.hb13_init.of_le h,
    hI.hk22_init.of_le h, hI.hk23_init.of_le h, hI.hk33_init.of_le h,
    hI.hw1_init.of_le h, hI.hh22_init.of_le h, hI.hh23_init.of_le h, hI.hw2_init.of_le h⟩

lemma cd_projH4 {s : ℕ} {v_lo v_hi : ℝ} {f : Vec4 → ℝ}
    (hf : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) f (cylH4 v_lo v_hi)) :
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (fun z => f (projH4 z)) (cylH4 v_lo v_hi) :=
  hf.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz

/-! #### Stage 0 (`J₀`) -/

def solveVacuumStage0 (I : VacuumJetInitialData4) : DoubleNullJetData4 :=
  stage0JetData4 (fun z => I.Ω₀ (projH4 z)) (fun z => I.g22 (projH4 z))
    (fun z => I.g23 (projH4 z)) (fun z => I.g33 (projH4 z))

lemma contDiffOn_solveVacuumStage0 {s : ℕ} {v_lo v_hi : ℝ} {I : VacuumJetInitialData4}
    (hI : VacuumJetInitialContDiffOn4 s v_lo v_hi I) :
    JetDataContDiffOn4 s v_lo v_hi (solveVacuumStage0 I) :=
  ⟨cd_projH4 hI.hΩ₀, cd_projH4 hI.hg22, cd_projH4 hI.hg23, cd_projH4 hI.hg33,
   contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
   contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
   contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

/-! #### Stage 1 (`J₁`, solving `b12, b13` via `P₂, P₃`) -/

def stage1Drift4 (Ω₀ g22 g23 g33 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  let p := projH4 z
  2 * pderiv4 1 Ω₀ p / Ω₀ p -
    (g33 p * pderiv4 1 g22 p + g22 p * pderiv4 1 g33 p - 2 * g23 p * pderiv4 1 g23 p) /
      (2 * (g22 p * g33 p - (g23 p) ^ 2))

def stage1ODE_A4 (Ω₀ g22 g23 g33 : Vec4 → ℝ) :
    Vec4 → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
  matFinCLMField 2 fun i j z =>
    if i = j then stage1Drift4 Ω₀ g22 g23 g33 z else 0

lemma contDiffOn_stage1ODE_A4 (s : ℕ) {v_lo v_hi : ℝ}
    {Ω₀ g22 g23 g33 : Vec4 → ℝ}
    (hΩ : ContDiffOn ℝ (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Ω₀ (cylH4 v_lo v_hi))
    (hg22 : ContDiffOn ℝ (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) g22 (cylH4 v_lo v_hi))
    (hg23 : ContDiffOn ℝ (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) g23 (cylH4 v_lo v_hi))
    (hg33 : ContDiffOn ℝ (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) g33 (cylH4 v_lo v_hi))
    (hΩ_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < Ω₀ w)
    (hdet_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < g22 w * g33 w - (g23 w) ^ 2) :
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (stage1ODE_A4 Ω₀ g22 g23 g33) (cylH4 v_lo v_hi) := by
  have hle : ((s : ℕ∞) : WithTop ℕ∞) ≤ (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by norm_cast; omega
  have hopen := isOpen_cylH4 v_lo v_hi
  have hdΩ := contDiffOn_pderiv4_of_open s 1 hopen hΩ
  have hdg22 := contDiffOn_pderiv4_of_open s 1 hopen hg22
  have hdg23 := contDiffOn_pderiv4_of_open s 1 hopen hg23
  have hdg33 := contDiffOn_pderiv4_of_open s 1 hopen hg33
  have hΩs := hΩ.of_le hle
  have hg22s := hg22.of_le hle
  have hg23s := hg23.of_le hle
  have hg33s := hg33.of_le hle
  have h2Δ : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (fun w => 2 * (g22 w * g33 w - (g23 w) ^ 2)) (cylH4 v_lo v_hi) :=
    contDiffOn_const.mul ((hg22s.mul hg33s).sub (hg23s.pow 2))
  have hdrift : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (stage1Drift4 Ω₀ g22 g23 g33) (cylH4 v_lo v_hi) :=
    cd_projH4 (((contDiffOn_const.mul hdΩ).div hΩs fun w hw => ne_of_gt (hΩ_pos w hw)).sub
      ((((hg33s.mul hdg22).add (hg22s.mul hdg33)).sub
        ((contDiffOn_const.mul hg23s).mul hdg23)).div h2Δ
        fun w hw => mul_ne_zero two_ne_zero (ne_of_gt (hdet_pos w hw))))
  exact contDiffOn_matFinCLMField fun i j => by
    split_ifs
    · exact hdrift
    · exact contDiffOn_const

def stage1ODE_F4 (J₀ : DoubleNullJetData4) (z : Vec4) (i : Fin 2) : ℝ :=
  if i = 0 then -4 * (J₀.Ω₀ z) ^ 2 * ricci4 (jetDoubleNullMetric4 J₀) (projH4 z) 1 2
  else -4 * (J₀.Ω₀ z) ^ 2 * ricci4 (jetDoubleNullMetric4 J₀) (projH4 z) 1 3

def stage1ODE_y0 (I : VacuumJetInitialData4) (J₀ : DoubleNullJetData4)
    (z : Vec4) (i : Fin 2) : ℝ :=
  if i = 0 then -(J₀.g22 z * I.b12_init (projH4 z) + J₀.g23 z * I.b13_init (projH4 z))
  else -(J₀.g23 z * I.b12_init (projH4 z) + J₀.g33 z * I.b13_init (projH4 z))

def stage1SolP {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    (I : VacuumJetInitialData4) (J₀ : DoubleNullJetData4)
    (hJ₀ : JetDataContDiffOn4 2 v_lo v_hi J₀)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₀.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₀.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₀.g22 w * J₀.g33 w - (J₀.g23 w) ^ 2) :
    Vec4 → Fin 2 → ℝ :=
  have hA : ContinuousOn (stage1ODE_A4 J₀.Ω₀ J₀.g22 J₀.g23 J₀.g33) (cylH4 v_lo v_hi) :=
    (contDiffOn_stage1ODE_A4 0 (hJ₀.hΩ₀.of_le (by norm_num)) (hJ₀.hg22.of_le (by norm_num))
      (hJ₀.hg23.of_le (by norm_num)) (hJ₀.hg33.of_le (by norm_num))
      hΩ₀_pos hdet0_pos).continuousOn
  have hF : ContinuousOn (stage1ODE_F4 J₀) (cylH4 v_lo v_hi) :=
    continuousOn_pi.mpr fun i => by
      fin_cases i <;> simp only [stage1ODE_F4, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]
      · exact (((contDiffOn_const (c := (-4 : ℝ))).mul ((hJ₀.hΩ₀.of_le (by norm_num)).pow 2)).mul
          (contDiffOn_ricci4_jet_projH4 0 hJ₀ hΩ₀_pos hg22_pos hdet0_pos 1 2)).continuousOn
      · exact (((contDiffOn_const (c := (-4 : ℝ))).mul ((hJ₀.hΩ₀.of_le (by norm_num)).pow 2)).mul
          (contDiffOn_ricci4_jet_projH4 0 hJ₀ hΩ₀_pos hg22_pos hdet0_pos 1 3)).continuousOn
  solveLinearVODE hv₀ hA hF (stage1ODE_y0 I J₀)

def solveVacuumStage1 {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    (I : VacuumJetInitialData4) (J₀ : DoubleNullJetData4)
    (hJ₀ : JetDataContDiffOn4 2 v_lo v_hi J₀)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₀.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₀.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₀.g22 w * J₀.g33 w - (J₀.g23 w) ^ 2) :
    DoubleNullJetData4 where
  Ω₀ := J₀.Ω₀
  g22 := J₀.g22
  g23 := J₀.g23
  g33 := J₀.g33
  b12 z :=
    -(J₀.g33 z * stage1SolP hv₀ I J₀ hJ₀ hΩ₀_pos hg22_pos hdet0_pos z 0 -
      J₀.g23 z * stage1SolP hv₀ I J₀ hJ₀ hΩ₀_pos hg22_pos hdet0_pos z 1) /
      (J₀.g22 z * J₀.g33 z - (J₀.g23 z) ^ 2)
  b13 z :=
    -(-J₀.g23 z * stage1SolP hv₀ I J₀ hJ₀ hΩ₀_pos hg22_pos hdet0_pos z 0 +
      J₀.g22 z * stage1SolP hv₀ I J₀ hJ₀ hΩ₀_pos hg22_pos hdet0_pos z 1) /
      (J₀.g22 z * J₀.g33 z - (J₀.g23 z) ^ 2)
  k22 := fun _ => 0
  k23 := fun _ => 0
  k33 := fun _ => 0
  w1 := fun _ => 0
  b22 := fun _ => 0
  b23 := fun _ => 0
  h22 := fun _ => 0
  h23 := fun _ => 0
  h33 := fun _ => 0
  w2 := fun _ => 0
  b32 := fun _ => 0
  b33 := fun _ => 0
  tau3 := fun _ => 0

lemma solveVacuumStage1_spec {s : ℕ} {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {I : VacuumJetInitialData4} {J₀ : DoubleNullJetData4}
    (hJ₀_2 : JetDataContDiffOn4 2 v_lo v_hi J₀)
    (hJ₀_s : JetDataContDiffOn4 (s + 2) v_lo v_hi J₀)
    (hb12_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.b12_init (cylH4 v_lo v_hi))
    (hb13_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.b13_init (cylH4 v_lo v_hi))
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₀.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₀.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₀.g22 w * J₀.g33 w - (J₀.g23 w) ^ 2)
    (hJ₀_zero : J₀.toStage0 = J₀)
    (hJ₀_proj : ∀ z : Vec4,
      J₀.Ω₀ (projH4 z) = J₀.Ω₀ z ∧ J₀.g22 (projH4 z) = J₀.g22 z ∧
      J₀.g23 (projH4 z) = J₀.g23 z ∧ J₀.g33 (projH4 z) = J₀.g33 z) :
    let J₁ := solveVacuumStage1 hv₀ I J₀ hJ₀_2 hΩ₀_pos hg22_pos hdet0_pos
    JetDataContDiffOn4 s v_lo v_hi J₁ ∧
    J₁.toStage0 = J₀ ∧
    (∀ z : Vec4, J₁.b12 (projH4 z) = J₁.b12 z ∧ J₁.b13 (projH4 z) = J₁.b13 z) ∧
    (∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → z 1 = v₀ →
      J₁.b12 z = I.b12_init z ∧ J₁.b13 z = I.b13_init z) ∧
    (2 ≤ s →
      (∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → ricci4 (jetDoubleNullMetric4 J₀) w 1 1 = 0) →
      ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 →
        ricci4 (jetDoubleNullMetric4 J₁) z 1 1 = 0 ∧
        ricci4 (jetDoubleNullMetric4 J₁) z 1 2 = 0 ∧
        ricci4 (jetDoubleNullMetric4 J₁) z 1 3 = 0) := by
  intro J₁
  have hle1 : (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((s + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    norm_cast; omega
  have hle0 : ((s : ℕ∞) : WithTop ℕ∞) ≤ (((s + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    norm_cast; omega
  have hA_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (stage1ODE_A4 J₀.Ω₀ J₀.g22 J₀.g23 J₀.g33) (cylH4 v_lo v_hi) :=
    contDiffOn_stage1ODE_A4 s (hJ₀_s.hΩ₀.of_le hle1) (hJ₀_s.hg22.of_le hle1)
      (hJ₀_s.hg23.of_le hle1) (hJ₀_s.hg33.of_le hle1) hΩ₀_pos hdet0_pos
  have hF_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (stage1ODE_F4 J₀) (cylH4 v_lo v_hi) :=
    contDiffOn_vecFinField fun i => by
      fin_cases i <;> simp only [stage1ODE_F4, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]
      · exact (contDiffOn_const.mul ((hJ₀_s.hΩ₀.of_le hle0).pow 2)).mul
          (contDiffOn_ricci4_jet_projH4 s hJ₀_s hΩ₀_pos hg22_pos hdet0_pos 1 2)
      · exact (contDiffOn_const.mul ((hJ₀_s.hΩ₀.of_le hle0).pow 2)).mul
          (contDiffOn_ricci4_jet_projH4 s hJ₀_s hΩ₀_pos hg22_pos hdet0_pos 1 3)
  have hy0_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (stage1ODE_y0 I J₀) (cylH4 v_lo v_hi) :=
    contDiffOn_vecFinField fun i => by
      fin_cases i <;> simp only [stage1ODE_y0, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]
      · exact (((hJ₀_s.hg22.of_le hle0).mul (cd_projH4 hb12_s)).add
          ((hJ₀_s.hg23.of_le hle0).mul (cd_projH4 hb13_s))).neg
      · exact (((hJ₀_s.hg23.of_le hle0).mul (cd_projH4 hb12_s)).add
          ((hJ₀_s.hg33.of_le hle0).mul (cd_projH4 hb13_s))).neg
  let P := solveLinearVODE hv₀ hA_s.continuousOn hF_s.continuousOn (stage1ODE_y0 I J₀)
  have hP_eq : stage1SolP hv₀ I J₀ hJ₀_2 hΩ₀_pos hg22_pos hdet0_pos = P := rfl
  have hP_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) P (cylH4 v_lo v_hi) :=
    contDiffOn_solveLinearVODE hv₀ hA_s hF_s hy0_s
  have hP0_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (fun z => P z 0) (cylH4 v_lo v_hi) :=
    contDiffOn_pi.mp hP_cd 0
  have hP1_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (fun z => P z 1) (cylH4 v_lo v_hi) :=
    contDiffOn_pi.mp hP_cd 1
  have hΔ_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (fun z => J₀.g22 z * J₀.g33 z - (J₀.g23 z) ^ 2) (cylH4 v_lo v_hi) :=
    ((hJ₀_s.hg22.of_le hle0).mul (hJ₀_s.hg33.of_le hle0)).sub ((hJ₀_s.hg23.of_le hle0).pow 2)
  have hΔ_ne : ∀ w ∈ cylH4 v_lo v_hi, J₀.g22 w * J₀.g33 w - (J₀.g23 w) ^ 2 ≠ 0 :=
    fun w hw => ne_of_gt (hdet0_pos w hw)
  have hΔ_ne_comm : ∀ w ∈ cylH4 v_lo v_hi, J₀.g33 w * J₀.g22 w - (J₀.g23 w) ^ 2 ≠ 0 :=
    fun w hw => by rw [mul_comm (J₀.g33 w)]; exact hΔ_ne w hw
  have hb12_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) J₁.b12 (cylH4 v_lo v_hi) := by
    change ContDiffOn ℝ _ (fun z => -(J₀.g33 z * P z 0 - J₀.g23 z * P z 1) /
      (J₀.g22 z * J₀.g33 z - (J₀.g23 z) ^ 2)) _
    exact ((((hJ₀_s.hg33.of_le hle0).mul hP0_cd).sub
      ((hJ₀_s.hg23.of_le hle0).mul hP1_cd)).neg).div hΔ_cd hΔ_ne
  have hb13_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) J₁.b13 (cylH4 v_lo v_hi) := by
    change ContDiffOn ℝ _ (fun z => -(-J₀.g23 z * P z 0 + J₀.g22 z * P z 1) /
      (J₀.g22 z * J₀.g33 z - (J₀.g23 z) ^ 2)) _
    exact (((((hJ₀_s.hg23.of_le hle0).neg).mul hP0_cd).add
      ((hJ₀_s.hg22.of_le hle0).mul hP1_cd)).neg).div hΔ_cd hΔ_ne
  have hJ₀_s0 := hJ₀_s.of_le (Nat.le_add_right s 2)
  have hJ₁_cd : JetDataContDiffOn4 s v_lo v_hi J₁ :=
    ⟨hJ₀_s0.hΩ₀, hJ₀_s0.hg22, hJ₀_s0.hg23, hJ₀_s0.hg33, hb12_cd, hb13_cd,
     contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
     contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
     contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
  have hto0 : J₁.toStage0 = J₀ := by
    rw [← hJ₀_zero]; rfl
  have hJ₁_to1 : J₁.toStage1 = J₁ := rfl
  have hproj_b : ∀ z : Vec4, J₁.b12 (projH4 z) = J₁.b12 z ∧ J₁.b13 (projH4 z) = J₁.b13 z := by
    intro z
    obtain ⟨_, hg22p, hg23p, hg33p⟩ := hJ₀_proj z
    have hPp : P (projH4 z) = P z := solveLinearVODE_projH4 hv₀ _ _ _ z
    dsimp [J₁, solveVacuumStage1]
    rw [hP_eq, hg22p, hg23p, hg33p, hPp]
    exact ⟨rfl, rfl⟩
  have hinit_b : ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → z 1 = v₀ →
      J₁.b12 z = I.b12_init z ∧ J₁.b13 z = I.b13_init z := by
    intro z hz hz0 hz1
    have hmz : mkVec4 0 v₀ (z 2) (z 3) = z := by
      ext i; fin_cases i <;> simp [hz0, hz1]
    have hpz : projH4 z = z := projH4_eq_self hz0
    have hPv := solveLinearVODE_at_v0 hv₀ hA_s.continuousOn hF_s.continuousOn
      (stage1ODE_y0 I J₀) hz hz1
    rw [hmz] at hPv
    have hP0 : P z 0 = -(J₀.g22 z * I.b12_init z + J₀.g23 z * I.b13_init z) := by
      simpa [P, stage1ODE_y0, hpz] using congr_fun hPv 0
    have hP1 : P z 1 = -(J₀.g23 z * I.b12_init z + J₀.g33 z * I.b13_init z) := by
      simpa [P, stage1ODE_y0, hpz] using congr_fun hPv 1
    have hdetz := hΔ_ne z hz
    dsimp [J₁, solveVacuumStage1]
    rw [hP_eq, hP0, hP1]
    constructor <;> (rw [div_eq_iff hdetz]; ring)
  refine ⟨hJ₁_cd, hto0, hproj_b, hinit_b, ?_⟩
  intro hs2 hRay z hz hz0
  have h1_le_s : 1 ≤ s := by omega
  have hJ₁_2 : JetDataContDiffOn4 2 v_lo v_hi J₁ := hJ₁_cd.of_le hs2
  obtain ⟨hE11, hE12, hE13⟩ :=
    ricci4_jet_toStage1_sub_toStage0 hJ₁_2 hΩ₀_pos hg22_pos hdet0_pos hz hz0
  rw [hJ₁_to1, hto0] at hE11 hE12 hE13
  have h11 : ricci4 (jetDoubleNullMetric4 J₁) z 1 1 = 0 := by
    linarith [hE11, hRay z hz hz0]
  have hP2_ev : stage1P2 J₁ =ᶠ[𝓝 z] fun w => P w 0 := by
    filter_upwards [(isOpen_cylH4 v_lo v_hi).mem_nhds hz] with w hw
    have hd := hΔ_ne w hw
    have hdc := hΔ_ne_comm w hw
    dsimp [stage1P2, J₁, solveVacuumStage1]
    rw [hP_eq]
    field_simp [hd, hdc]; ring
  have hP3_ev : stage1P3 J₁ =ᶠ[𝓝 z] fun w => P w 1 := by
    filter_upwards [(isOpen_cylH4 v_lo v_hi).mem_nhds hz] with w hw
    have hd := hΔ_ne w hw
    have hdc := hΔ_ne_comm w hw
    dsimp [stage1P3, J₁, solveVacuumStage1]
    rw [hP_eq]
    field_simp [hd, hdc]; ring
  have hpP2 : pderiv4 1 (stage1P2 J₁) z =
      stage1Drift4 J₀.Ω₀ J₀.g22 J₀.g23 J₀.g33 z * P z 0 + stage1ODE_F4 J₀ z 0 := by
    rw [pderiv4_eq_of_eventuallyEq hP2_ev 1]
    have hode := pderiv4_one_solveLinearVODE h1_le_s hv₀ hA_s hF_s hy0_s hz 0
    change pderiv4 1 (fun w => P w 0) z =
      (stage1ODE_A4 J₀.Ω₀ J₀.g22 J₀.g23 J₀.g33 (projH4 z)) (P z) 0 +
        stage1ODE_F4 J₀ (projH4 z) 0 at hode
    rw [hode, projH4_eq_self hz0]
    simp [stage1ODE_A4]
  have hpP3 : pderiv4 1 (stage1P3 J₁) z =
      stage1Drift4 J₀.Ω₀ J₀.g22 J₀.g23 J₀.g33 z * P z 1 + stage1ODE_F4 J₀ z 1 := by
    rw [pderiv4_eq_of_eventuallyEq hP3_ev 1]
    have hode := pderiv4_one_solveLinearVODE h1_le_s hv₀ hA_s hF_s hy0_s hz 1
    change pderiv4 1 (fun w => P w 1) z =
      (stage1ODE_A4 J₀.Ω₀ J₀.g22 J₀.g23 J₀.g33 (projH4 z)) (P z) 1 +
        stage1ODE_F4 J₀ (projH4 z) 1 at hode
    rw [hode, projH4_eq_self hz0]
    simp [stage1ODE_A4]
  have hΩ_ne : J₀.Ω₀ z ≠ 0 := ne_of_gt (hΩ₀_pos z hz)
  have hdet_ne : J₀.g22 z * J₀.g33 z - (J₀.g23 z) ^ 2 ≠ 0 := hΔ_ne z hz
  have hpz : projH4 z = z := projH4_eq_self hz0
  have h12 : ricci4 (jetDoubleNullMetric4 J₁) z 1 2 = 0 := by
    have hval : stage1P2 J₁ z = P z 0 := hP2_ev.self_of_nhds
    change ricci4 (jetDoubleNullMetric4 J₁) z 1 2 - ricci4 (jetDoubleNullMetric4 J₀) z 1 2 =
      (1 / (4 * (J₀.Ω₀ z) ^ 2)) *
        (pderiv4 1 (stage1P2 J₁) z +
          (-2 * pderiv4 1 J₀.Ω₀ z / J₀.Ω₀ z +
            (J₀.g33 z * pderiv4 1 J₀.g22 z + J₀.g22 z * pderiv4 1 J₀.g33 z -
              2 * J₀.g23 z * pderiv4 1 J₀.g23 z) /
            (2 * (J₀.g22 z * J₀.g33 z - (J₀.g23 z) ^ 2))) * stage1P2 J₁ z) at hE12
    rw [hpP2, hval] at hE12
    dsimp only [stage1Drift4, stage1ODE_F4] at hE12
    simp only [Fin.isValue, ↓reduceIte, hpz] at hE12
    apply sub_eq_zero.mp
    have h0 : ricci4 (jetDoubleNullMetric4 J₁) z 1 2 - 0 =
        (ricci4 (jetDoubleNullMetric4 J₁) z 1 2 - ricci4 (jetDoubleNullMetric4 J₀) z 1 2) +
          ricci4 (jetDoubleNullMetric4 J₀) z 1 2 := by ring
    rw [h0, hE12]
    field_simp [hΩ_ne, hdet_ne]; ring
  have h13 : ricci4 (jetDoubleNullMetric4 J₁) z 1 3 = 0 := by
    have hval : stage1P3 J₁ z = P z 1 := hP3_ev.self_of_nhds
    change ricci4 (jetDoubleNullMetric4 J₁) z 1 3 - ricci4 (jetDoubleNullMetric4 J₀) z 1 3 =
      (1 / (4 * (J₀.Ω₀ z) ^ 2)) *
        (pderiv4 1 (stage1P3 J₁) z +
          (-2 * pderiv4 1 J₀.Ω₀ z / J₀.Ω₀ z +
            (J₀.g33 z * pderiv4 1 J₀.g22 z + J₀.g22 z * pderiv4 1 J₀.g33 z -
              2 * J₀.g23 z * pderiv4 1 J₀.g23 z) /
            (2 * (J₀.g22 z * J₀.g33 z - (J₀.g23 z) ^ 2))) * stage1P3 J₁ z) at hE13
    rw [hpP3, hval] at hE13
    dsimp only [stage1Drift4, stage1ODE_F4] at hE13
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hpz] at hE13
    apply sub_eq_zero.mp
    have h0 : ricci4 (jetDoubleNullMetric4 J₁) z 1 3 - 0 =
        (ricci4 (jetDoubleNullMetric4 J₁) z 1 3 - ricci4 (jetDoubleNullMetric4 J₀) z 1 3) +
          ricci4 (jetDoubleNullMetric4 J₀) z 1 3 := by ring
    rw [h0, hE13]
    field_simp [hΩ_ne, hdet_ne]; ring
  exact ⟨h11, h12, h13⟩

/-! #### Stage 2 (`J₂`, solving `k22, k23, k33`) -/

def stage2ODE_Mat4 (g22 g23 g33 : Vec4 → ℝ) (i j : Fin 3) (z : Vec4) : ℝ :=
  let p := projH4 z
  let Δ₀ := g22 p * g33 p - (g23 p) ^ 2
  let dg22 := pderiv4 1 g22 p
  let dg23 := pderiv4 1 g23 p
  let dg33 := pderiv4 1 g33 p
  match i.val, j.val with
  | 0, 0 => -(g22 p * dg33 + 2 * g23 p * dg23 - 2 * g33 p * dg22) / (4 * Δ₀)
  | 0, 1 => -(-4 * g22 p * dg23 + 2 * g23 p * dg22) / (4 * Δ₀)
  | 0, 2 => -(g22 p * dg22) / (4 * Δ₀)
  | 1, 0 => -(2 * g23 p * dg33 - g33 p * dg23) / (4 * Δ₀)
  | 1, 1 => -(-g22 p * dg33 - g33 p * dg22) / (4 * Δ₀)
  | 1, 2 => -(-g22 p * dg23 + 2 * g23 p * dg22) / (4 * Δ₀)
  | 2, 0 => -(g33 p * dg33) / (4 * Δ₀)
  | 2, 1 => -(2 * g23 p * dg33 - 4 * g33 p * dg23) / (4 * Δ₀)
  | 2, 2 => -(-2 * g22 p * dg33 + 2 * g23 p * dg23 + g33 p * dg22) / (4 * Δ₀)
  | _, _ => 0

def stage2ODE_A4 (g22 g23 g33 : Vec4 → ℝ) :
    Vec4 → ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :=
  matFinCLMField 3 (stage2ODE_Mat4 g22 g23 g33)

lemma contDiffOn_stage2ODE_A4 (s : ℕ) {v_lo v_hi : ℝ}
    {g22 g23 g33 : Vec4 → ℝ}
    (hg22 : ContDiffOn ℝ (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) g22 (cylH4 v_lo v_hi))
    (hg23 : ContDiffOn ℝ (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) g23 (cylH4 v_lo v_hi))
    (hg33 : ContDiffOn ℝ (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) g33 (cylH4 v_lo v_hi))
    (hdet_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < g22 w * g33 w - (g23 w) ^ 2) :
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (stage2ODE_A4 g22 g23 g33) (cylH4 v_lo v_hi) := by
  have hle : ((s : ℕ∞) : WithTop ℕ∞) ≤ (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by norm_cast; omega
  have hopen := isOpen_cylH4 v_lo v_hi
  have hdg22 := contDiffOn_pderiv4_of_open s 1 hopen hg22
  have hdg23 := contDiffOn_pderiv4_of_open s 1 hopen hg23
  have hdg33 := contDiffOn_pderiv4_of_open s 1 hopen hg33
  have hg22s := hg22.of_le hle
  have hg23s := hg23.of_le hle
  have hg33s := hg33.of_le hle
  have h4Δ : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (fun w => 4 * (g22 w * g33 w - (g23 w) ^ 2)) (cylH4 v_lo v_hi) :=
    contDiffOn_const.mul ((hg22s.mul hg33s).sub (hg23s.pow 2))
  have h4Δ_ne : ∀ w ∈ cylH4 v_lo v_hi, 4 * (g22 w * g33 w - (g23 w) ^ 2) ≠ 0 :=
    fun w hw => mul_ne_zero (by norm_num) (ne_of_gt (hdet_pos w hw))
  refine contDiffOn_matFinCLMField fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    dsimp only [stage2ODE_Mat4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero,
      Fin.val_one]
  · exact cd_projH4 ((((hg22s.mul hdg33).add ((contDiffOn_const.mul hg23s).mul hdg23) |>.sub
      ((contDiffOn_const.mul hg33s).mul hdg22)).neg).div h4Δ h4Δ_ne)
  · exact cd_projH4 (((((contDiffOn_const.mul hg22s).mul hdg23).add
      ((contDiffOn_const.mul hg23s).mul hdg22)).neg).div h4Δ h4Δ_ne)
  · exact cd_projH4 (((hg22s.mul hdg22).neg).div h4Δ h4Δ_ne)
  · exact cd_projH4 (((((contDiffOn_const.mul hg23s).mul hdg33).sub
      (hg33s.mul hdg23)).neg).div h4Δ h4Δ_ne)
  · exact cd_projH4 ((((hg22s.neg.mul hdg33).sub (hg33s.mul hdg22)).neg).div h4Δ h4Δ_ne)
  · exact cd_projH4 ((((hg22s.neg.mul hdg23).add
      ((contDiffOn_const.mul hg23s).mul hdg22)).neg).div h4Δ h4Δ_ne)
  · exact cd_projH4 (((hg33s.mul hdg33).neg).div h4Δ h4Δ_ne)
  · exact cd_projH4 (((((contDiffOn_const.mul hg23s).mul hdg33).sub
      ((contDiffOn_const.mul hg33s).mul hdg23)).neg).div h4Δ h4Δ_ne)
  · exact cd_projH4 ((((((contDiffOn_const.mul hg22s).mul hdg33).add
      ((contDiffOn_const.mul hg23s).mul hdg23)).add (hg33s.mul hdg22)).neg).div h4Δ h4Δ_ne)

def stage2ODE_F4 (J₁ : DoubleNullJetData4) (z : Vec4) (i : Fin 3) : ℝ :=
  if i = 0 then -2 * (J₁.Ω₀ z) ^ 2 * ricci4 (jetDoubleNullMetric4 J₁) (projH4 z) 2 2
  else if i = 1 then -2 * (J₁.Ω₀ z) ^ 2 * ricci4 (jetDoubleNullMetric4 J₁) (projH4 z) 2 3
  else -2 * (J₁.Ω₀ z) ^ 2 * ricci4 (jetDoubleNullMetric4 J₁) (projH4 z) 3 3

def stage2ODE_y0 (I : VacuumJetInitialData4) (z : Vec4) (i : Fin 3) : ℝ :=
  if i = 0 then I.k22_init (projH4 z)
  else if i = 1 then I.k23_init (projH4 z)
  else I.k33_init (projH4 z)

def stage2SolK {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    (I : VacuumJetInitialData4) (J₁ : DoubleNullJetData4)
    (hJ₁ : JetDataContDiffOn4 2 v_lo v_hi J₁)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2) :
    Vec4 → Fin 3 → ℝ :=
  have hA : ContinuousOn (stage2ODE_A4 J₁.g22 J₁.g23 J₁.g33) (cylH4 v_lo v_hi) :=
    (contDiffOn_stage2ODE_A4 0 (hJ₁.hg22.of_le (by norm_num)) (hJ₁.hg23.of_le (by norm_num))
      (hJ₁.hg33.of_le (by norm_num)) hdet0_pos).continuousOn
  have hF : ContinuousOn (stage2ODE_F4 J₁) (cylH4 v_lo v_hi) :=
    continuousOn_pi.mpr fun i => by
      fin_cases i <;>
        simp only [stage2ODE_F4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
      · exact (((contDiffOn_const (c := (-2 : ℝ))).mul ((hJ₁.hΩ₀.of_le (by norm_num)).pow 2)).mul
          (contDiffOn_ricci4_jet_projH4 0 hJ₁ hΩ₀_pos hg22_pos hdet0_pos 2 2)).continuousOn
      · exact (((contDiffOn_const (c := (-2 : ℝ))).mul ((hJ₁.hΩ₀.of_le (by norm_num)).pow 2)).mul
          (contDiffOn_ricci4_jet_projH4 0 hJ₁ hΩ₀_pos hg22_pos hdet0_pos 2 3)).continuousOn
      · exact (((contDiffOn_const (c := (-2 : ℝ))).mul ((hJ₁.hΩ₀.of_le (by norm_num)).pow 2)).mul
          (contDiffOn_ricci4_jet_projH4 0 hJ₁ hΩ₀_pos hg22_pos hdet0_pos 3 3)).continuousOn
  solveLinearVODE hv₀ hA hF (stage2ODE_y0 I)

def solveVacuumStage2 {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    (I : VacuumJetInitialData4) (J₁ : DoubleNullJetData4)
    (hJ₁ : JetDataContDiffOn4 2 v_lo v_hi J₁)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2) :
    DoubleNullJetData4 where
  Ω₀ := J₁.Ω₀
  g22 := J₁.g22
  g23 := J₁.g23
  g33 := J₁.g33
  b12 := J₁.b12
  b13 := J₁.b13
  k22 z := stage2SolK hv₀ I J₁ hJ₁ hΩ₀_pos hg22_pos hdet0_pos z 0
  k23 z := stage2SolK hv₀ I J₁ hJ₁ hΩ₀_pos hg22_pos hdet0_pos z 1
  k33 z := stage2SolK hv₀ I J₁ hJ₁ hΩ₀_pos hg22_pos hdet0_pos z 2
  w1 := fun _ => 0
  b22 := fun _ => 0
  b23 := fun _ => 0
  h22 := fun _ => 0
  h23 := fun _ => 0
  h33 := fun _ => 0
  w2 := fun _ => 0
  b32 := fun _ => 0
  b33 := fun _ => 0
  tau3 := fun _ => 0

lemma solveVacuumStage2_spec {s : ℕ} {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {I : VacuumJetInitialData4} {J₁ : DoubleNullJetData4}
    (hJ₁_2 : JetDataContDiffOn4 2 v_lo v_hi J₁)
    (hJ₁_s : JetDataContDiffOn4 (s + 2) v_lo v_hi J₁)
    (hk22_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.k22_init (cylH4 v_lo v_hi))
    (hk23_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.k23_init (cylH4 v_lo v_hi))
    (hk33_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.k33_init (cylH4 v_lo v_hi))
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2)
    (hJ₁_one : J₁.toStage1 = J₁) :
    let J₂ := solveVacuumStage2 hv₀ I J₁ hJ₁_2 hΩ₀_pos hg22_pos hdet0_pos
    JetDataContDiffOn4 s v_lo v_hi J₂ ∧
    J₂.toStage1 = J₁ ∧
    J₂.toStage2 = J₂ ∧
    (∀ z : Vec4,
      J₂.k22 (projH4 z) = J₂.k22 z ∧ J₂.k23 (projH4 z) = J₂.k23 z ∧ J₂.k33 (projH4 z) = J₂.k33 z) ∧
    (∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → z 1 = v₀ →
      J₂.k22 z = I.k22_init z ∧ J₂.k23 z = I.k23_init z ∧ J₂.k33 z = I.k33_init z) ∧
    (2 ≤ s →
      (∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
        ricci4 (jetDoubleNullMetric4 J₁) w 1 1 = 0 ∧
        ricci4 (jetDoubleNullMetric4 J₁) w 1 2 = 0 ∧
        ricci4 (jetDoubleNullMetric4 J₁) w 1 3 = 0) →
      ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → ∀ {μ ν : Fin 4}, μ ≠ 0 → ν ≠ 0 →
        ricci4 (jetDoubleNullMetric4 J₂) z μ ν = 0) := by
  intro J₂
  have hle1 : (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((s + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    norm_cast; omega
  have hle0 : ((s : ℕ∞) : WithTop ℕ∞) ≤ (((s + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    norm_cast; omega
  have hA_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (stage2ODE_A4 J₁.g22 J₁.g23 J₁.g33) (cylH4 v_lo v_hi) :=
    contDiffOn_stage2ODE_A4 s (hJ₁_s.hg22.of_le hle1) (hJ₁_s.hg23.of_le hle1)
      (hJ₁_s.hg33.of_le hle1) hdet0_pos
  have hF_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (stage2ODE_F4 J₁) (cylH4 v_lo v_hi) :=
    contDiffOn_vecFinField fun i => by
      fin_cases i <;>
        simp only [stage2ODE_F4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
      · exact (contDiffOn_const.mul ((hJ₁_s.hΩ₀.of_le hle0).pow 2)).mul
          (contDiffOn_ricci4_jet_projH4 s hJ₁_s hΩ₀_pos hg22_pos hdet0_pos 2 2)
      · exact (contDiffOn_const.mul ((hJ₁_s.hΩ₀.of_le hle0).pow 2)).mul
          (contDiffOn_ricci4_jet_projH4 s hJ₁_s hΩ₀_pos hg22_pos hdet0_pos 2 3)
      · exact (contDiffOn_const.mul ((hJ₁_s.hΩ₀.of_le hle0).pow 2)).mul
          (contDiffOn_ricci4_jet_projH4 s hJ₁_s hΩ₀_pos hg22_pos hdet0_pos 3 3)
  have hy0_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (stage2ODE_y0 I) (cylH4 v_lo v_hi) :=
    contDiffOn_vecFinField fun i => by
      fin_cases i <;>
        simp only [stage2ODE_y0, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
      · exact cd_projH4 hk22_s
      · exact cd_projH4 hk23_s
      · exact cd_projH4 hk33_s
  let K := solveLinearVODE hv₀ hA_s.continuousOn hF_s.continuousOn (stage2ODE_y0 I)
  have hK_eq : stage2SolK hv₀ I J₁ hJ₁_2 hΩ₀_pos hg22_pos hdet0_pos = K := rfl
  have hK_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) K (cylH4 v_lo v_hi) :=
    contDiffOn_solveLinearVODE hv₀ hA_s hF_s hy0_s
  have hJ₁_s0 := hJ₁_s.of_le (Nat.le_add_right s 2)
  have hJ₂_cd : JetDataContDiffOn4 s v_lo v_hi J₂ :=
    ⟨hJ₁_s0.hΩ₀, hJ₁_s0.hg22, hJ₁_s0.hg23, hJ₁_s0.hg33, hJ₁_s0.hb12, hJ₁_s0.hb13,
     contDiffOn_pi.mp hK_cd 0, contDiffOn_pi.mp hK_cd 1, contDiffOn_pi.mp hK_cd 2,
     contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
     contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
     contDiffOn_const, contDiffOn_const⟩
  have hto1 : J₂.toStage1 = J₁ := by rw [← hJ₁_one]; rfl
  have hto2 : J₂.toStage2 = J₂ := rfl
  have hproj_k : ∀ z : Vec4,
      J₂.k22 (projH4 z) = J₂.k22 z ∧ J₂.k23 (projH4 z) = J₂.k23 z ∧
      J₂.k33 (projH4 z) = J₂.k33 z := fun z => by
    have hKp : K (projH4 z) = K z := solveLinearVODE_projH4 hv₀ _ _ _ z
    exact ⟨congr_fun hKp 0, congr_fun hKp 1, congr_fun hKp 2⟩
  have hinit_k : ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → z 1 = v₀ →
      J₂.k22 z = I.k22_init z ∧ J₂.k23 z = I.k23_init z ∧ J₂.k33 z = I.k33_init z := by
    intro z hz hz0 hz1
    have hmz : mkVec4 0 v₀ (z 2) (z 3) = z := by ext i; fin_cases i <;> simp [hz0, hz1]
    have hpz : projH4 z = z := projH4_eq_self hz0
    have hKv := solveLinearVODE_at_v0 hv₀ hA_s.continuousOn hF_s.continuousOn
      (stage2ODE_y0 I) hz hz1
    rw [hmz] at hKv
    change K z 0 = I.k22_init z ∧ K z 1 = I.k23_init z ∧ K z 2 = I.k33_init z
    exact ⟨by simpa [stage2ODE_y0, hpz] using congr_fun hKv 0,
           by simpa [stage2ODE_y0, hpz] using congr_fun hKv 1,
           by simpa [stage2ODE_y0, hpz] using congr_fun hKv 2⟩
  refine ⟨hJ₂_cd, hto1, hto2, hproj_k, hinit_k, ?_⟩
  intro hs2 hRic1 z hz hz0 μ ν hμ hν
  have h1_le_s : 1 ≤ s := by omega
  have hJ₂_2 : JetDataContDiffOn4 2 v_lo v_hi J₂ := hJ₂_cd.of_le hs2
  have hD1 := ricci4_jet_toStage2_sub_toStage1 hJ₂_2 hΩ₀_pos hg22_pos hdet0_pos hz hz0 hμ hν
  rw [hto2, hto1] at hD1
  obtain ⟨hR1_11, hR1_12, hR1_13⟩ := hRic1 z hz hz0
  have hR1_21 : ricci4 (jetDoubleNullMetric4 J₁) z 2 1 = 0 := by
    rw [ricci4_jet_symm_on_H hJ₁_2 hΩ₀_pos hg22_pos hdet0_pos hz hz0 2 1]; exact hR1_12
  have hR1_31 : ricci4 (jetDoubleNullMetric4 J₁) z 3 1 = 0 := by
    rw [ricci4_jet_symm_on_H hJ₁_2 hΩ₀_pos hg22_pos hdet0_pos hz hz0 3 1]; exact hR1_13
  have hR1_32 : ricci4 (jetDoubleNullMetric4 J₁) z 3 2 =
      ricci4 (jetDoubleNullMetric4 J₁) z 2 3 :=
    ricci4_jet_symm_on_H hJ₁_2 hΩ₀_pos hg22_pos hdet0_pos hz hz0 3 2
  have hpK0 := pderiv4_one_solveLinearVODE h1_le_s hv₀ hA_s hF_s hy0_s hz 0
  have hpK1 := pderiv4_one_solveLinearVODE h1_le_s hv₀ hA_s hF_s hy0_s hz 1
  have hpK2 := pderiv4_one_solveLinearVODE h1_le_s hv₀ hA_s hF_s hy0_s hz 2
  change pderiv4 1 J₂.k22 z = _ at hpK0
  change pderiv4 1 J₂.k23 z = _ at hpK1
  change pderiv4 1 J₂.k33 z = _ at hpK2
  have hpz : projH4 z = z := projH4_eq_self hz0
  have hΩ_ne : J₁.Ω₀ z ≠ 0 := ne_of_gt (hΩ₀_pos z hz)
  have hdet_ne : J₁.g22 z * J₁.g33 z - (J₁.g23 z) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos z hz)
  fin_cases μ <;> fin_cases ν <;> (try contradiction)
  · simp only [Fin.mk_one, stage2RicOp, Fin.isValue, Fin.reduceEq, and_false, or_self,
      ↓reduceIte] at hD1 ⊢
    linarith [hD1, hR1_11]
  · simp only [Fin.mk_one, Fin.reduceFinMk, stage2RicOp, Fin.isValue, Fin.reduceEq, false_and,
      or_self, ↓reduceIte] at hD1 ⊢
    linarith [hD1, hR1_12]
  · simp only [Fin.mk_one, Fin.reduceFinMk, stage2RicOp, Fin.isValue, Fin.reduceEq, false_and,
      or_self, ↓reduceIte] at hD1 ⊢
    linarith [hD1, hR1_13]
  · simp only [Fin.mk_one, Fin.reduceFinMk, stage2RicOp, Fin.isValue, Fin.reduceEq, and_false,
      or_self, ↓reduceIte] at hD1 ⊢
    linarith [hD1, hR1_21]
  · simp only [Fin.reduceFinMk] at hD1 ⊢
    dsimp only [stage2RicOp] at hD1
    simp only [Fin.isValue, and_self, ↓reduceIte] at hD1
    rw [hpz] at hpK0
    simp only [stage2ODE_A4, matFinCLMField_apply, Fin.sum_univ_three,
      stage2ODE_Mat4, stage2ODE_F4, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, hpz] at hpK0
    change pderiv4 1 J₂.k22 z =
      -(J₁.g22 z * pderiv4 1 J₁.g33 z + 2 * J₁.g23 z * pderiv4 1 J₁.g23 z -
          2 * J₁.g33 z * pderiv4 1 J₁.g22 z) /
        (4 * (J₁.g22 z * J₁.g33 z - (J₁.g23 z) ^ 2)) * J₂.k22 z +
      -(-4 * J₁.g22 z * pderiv4 1 J₁.g23 z + 2 * J₁.g23 z * pderiv4 1 J₁.g22 z) /
        (4 * (J₁.g22 z * J₁.g33 z - (J₁.g23 z) ^ 2)) * J₂.k23 z +
      -(J₁.g22 z * pderiv4 1 J₁.g22 z) /
        (4 * (J₁.g22 z * J₁.g33 z - (J₁.g23 z) ^ 2)) * J₂.k33 z +
      -2 * (J₁.Ω₀ z) ^ 2 * ricci4 (jetDoubleNullMetric4 J₁) z 2 2 at hpK0
    have hg_eq : J₂.Ω₀ = J₁.Ω₀ ∧ J₂.g22 = J₁.g22 ∧ J₂.g23 = J₁.g23 ∧ J₂.g33 = J₁.g33 :=
      ⟨rfl, rfl, rfl, rfl⟩
    rw [hg_eq.1, hg_eq.2.1, hg_eq.2.2.1, hg_eq.2.2.2, hpK0] at hD1
    apply sub_eq_zero.mp
    have h0 : ricci4 (jetDoubleNullMetric4 J₂) z 2 2 - 0 =
        (ricci4 (jetDoubleNullMetric4 J₂) z 2 2 - ricci4 (jetDoubleNullMetric4 J₁) z 2 2) +
          ricci4 (jetDoubleNullMetric4 J₁) z 2 2 := by ring
    rw [h0, hD1]; field_simp [hΩ_ne, hdet_ne]; ring
  · simp only [Fin.reduceFinMk] at hD1 ⊢
    dsimp only [stage2RicOp] at hD1
    simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, true_or, ↓reduceIte] at hD1
    rw [hpz] at hpK1
    simp only [stage2ODE_A4, matFinCLMField_apply, Fin.sum_univ_three,
      stage2ODE_Mat4, stage2ODE_F4, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one,
      Fin.val_two, ↓reduceIte, hpz] at hpK1
    change pderiv4 1 J₂.k23 z =
      -(2 * J₁.g23 z * pderiv4 1 J₁.g33 z - J₁.g33 z * pderiv4 1 J₁.g23 z) /
        (4 * (J₁.g22 z * J₁.g33 z - (J₁.g23 z) ^ 2)) * J₂.k22 z +
      -(-J₁.g22 z * pderiv4 1 J₁.g33 z - J₁.g33 z * pderiv4 1 J₁.g22 z) /
        (4 * (J₁.g22 z * J₁.g33 z - (J₁.g23 z) ^ 2)) * J₂.k23 z +
      -(-J₁.g22 z * pderiv4 1 J₁.g23 z + 2 * J₁.g23 z * pderiv4 1 J₁.g22 z) /
        (4 * (J₁.g22 z * J₁.g33 z - (J₁.g23 z) ^ 2)) * J₂.k33 z +
      -2 * (J₁.Ω₀ z) ^ 2 * ricci4 (jetDoubleNullMetric4 J₁) z 2 3 at hpK1
    have hg_eq : J₂.Ω₀ = J₁.Ω₀ ∧ J₂.g22 = J₁.g22 ∧ J₂.g23 = J₁.g23 ∧ J₂.g33 = J₁.g33 :=
      ⟨rfl, rfl, rfl, rfl⟩
    rw [hg_eq.1, hg_eq.2.1, hg_eq.2.2.1, hg_eq.2.2.2, hpK1] at hD1
    apply sub_eq_zero.mp
    have h0 : ricci4 (jetDoubleNullMetric4 J₂) z 2 3 - 0 =
        (ricci4 (jetDoubleNullMetric4 J₂) z 2 3 - ricci4 (jetDoubleNullMetric4 J₁) z 2 3) +
          ricci4 (jetDoubleNullMetric4 J₁) z 2 3 := by ring
    rw [h0, hD1]; field_simp [hΩ_ne, hdet_ne]; ring
  · simp only [Fin.mk_one, Fin.reduceFinMk, stage2RicOp, Fin.isValue, Fin.reduceEq, and_false,
      or_self, ↓reduceIte] at hD1 ⊢
    linarith [hD1, hR1_31]
  · simp only [Fin.reduceFinMk] at hD1 ⊢
    dsimp only [stage2RicOp] at hD1
    simp only [Fin.isValue, Fin.reduceEq, false_and, and_self, or_true, ↓reduceIte] at hD1
    rw [hpz] at hpK1
    simp only [stage2ODE_A4, matFinCLMField_apply, Fin.sum_univ_three,
      stage2ODE_Mat4, stage2ODE_F4, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one,
      Fin.val_two, ↓reduceIte, hpz] at hpK1
    change pderiv4 1 J₂.k23 z =
      -(2 * J₁.g23 z * pderiv4 1 J₁.g33 z - J₁.g33 z * pderiv4 1 J₁.g23 z) /
        (4 * (J₁.g22 z * J₁.g33 z - (J₁.g23 z) ^ 2)) * J₂.k22 z +
      -(-J₁.g22 z * pderiv4 1 J₁.g33 z - J₁.g33 z * pderiv4 1 J₁.g22 z) /
        (4 * (J₁.g22 z * J₁.g33 z - (J₁.g23 z) ^ 2)) * J₂.k23 z +
      -(-J₁.g22 z * pderiv4 1 J₁.g23 z + 2 * J₁.g23 z * pderiv4 1 J₁.g22 z) /
        (4 * (J₁.g22 z * J₁.g33 z - (J₁.g23 z) ^ 2)) * J₂.k33 z +
      -2 * (J₁.Ω₀ z) ^ 2 * ricci4 (jetDoubleNullMetric4 J₁) z 2 3 at hpK1
    have hg_eq : J₂.Ω₀ = J₁.Ω₀ ∧ J₂.g22 = J₁.g22 ∧ J₂.g23 = J₁.g23 ∧ J₂.g33 = J₁.g33 :=
      ⟨rfl, rfl, rfl, rfl⟩
    rw [hg_eq.1, hg_eq.2.1, hg_eq.2.2.1, hg_eq.2.2.2, hpK1, hR1_32] at hD1
    apply sub_eq_zero.mp
    have h0 : ricci4 (jetDoubleNullMetric4 J₂) z 3 2 - 0 =
        (ricci4 (jetDoubleNullMetric4 J₂) z 3 2 - ricci4 (jetDoubleNullMetric4 J₁) z 2 3) +
          ricci4 (jetDoubleNullMetric4 J₁) z 2 3 := by ring
    rw [h0, hD1]; field_simp [hΩ_ne, hdet_ne]; ring
  · simp only [Fin.reduceFinMk] at hD1 ⊢
    dsimp only [stage2RicOp] at hD1
    simp only [Fin.isValue, Fin.reduceEq, false_and, and_false, or_false, false_or, or_self,
      and_self, ↓reduceIte] at hD1
    rw [hpz] at hpK2
    simp only [stage2ODE_A4, matFinCLMField_apply, Fin.sum_univ_three,
      stage2ODE_Mat4, stage2ODE_F4, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one,
      Fin.val_two, ↓reduceIte, hpz] at hpK2
    change pderiv4 1 J₂.k33 z =
      -(J₁.g33 z * pderiv4 1 J₁.g33 z) /
        (4 * (J₁.g22 z * J₁.g33 z - (J₁.g23 z) ^ 2)) * J₂.k22 z +
      -(2 * J₁.g23 z * pderiv4 1 J₁.g33 z - 4 * J₁.g33 z * pderiv4 1 J₁.g23 z) /
        (4 * (J₁.g22 z * J₁.g33 z - (J₁.g23 z) ^ 2)) * J₂.k23 z +
      -(-2 * J₁.g22 z * pderiv4 1 J₁.g33 z + 2 * J₁.g23 z * pderiv4 1 J₁.g23 z +
          J₁.g33 z * pderiv4 1 J₁.g22 z) /
        (4 * (J₁.g22 z * J₁.g33 z - (J₁.g23 z) ^ 2)) * J₂.k33 z +
      -2 * (J₁.Ω₀ z) ^ 2 * ricci4 (jetDoubleNullMetric4 J₁) z 3 3 at hpK2
    have hg_eq : J₂.Ω₀ = J₁.Ω₀ ∧ J₂.g22 = J₁.g22 ∧ J₂.g23 = J₁.g23 ∧ J₂.g33 = J₁.g33 :=
      ⟨rfl, rfl, rfl, rfl⟩
    rw [hg_eq.1, hg_eq.2.1, hg_eq.2.2.1, hg_eq.2.2.2, hpK2] at hD1
    apply sub_eq_zero.mp
    have h0 : ricci4 (jetDoubleNullMetric4 J₂) z 3 3 - 0 =
        (ricci4 (jetDoubleNullMetric4 J₂) z 3 3 - ricci4 (jetDoubleNullMetric4 J₁) z 3 3) +
          ricci4 (jetDoubleNullMetric4 J₁) z 3 3 := by ring
    rw [h0, hD1]; field_simp [hΩ_ne, hdet_ne]; ring

/-! #### Stage 3 (`J₃`, solving `w1`) -/

def zeroFin1ODE_A4 : Vec4 → ((Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) := fun _ => 0

def stage3ODE_F4 (J₂ : DoubleNullJetData4) (z : Vec4) (_ : Fin 1) : ℝ :=
  (1 / 2 : ℝ) * ricci4 (jetDoubleNullMetric4 J₂) (projH4 z) 0 1

def stage3ODE_y0 (I : VacuumJetInitialData4) (z : Vec4) (_ : Fin 1) : ℝ :=
  I.w1_init (projH4 z)

def stage3SolW1 {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    (I : VacuumJetInitialData4) (J₂ : DoubleNullJetData4)
    (hJ₂ : JetDataContDiffOn4 2 v_lo v_hi J₂)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) :
    Vec4 → Fin 1 → ℝ :=
  have hF : ContinuousOn (stage3ODE_F4 J₂) (cylH4 v_lo v_hi) :=
    continuousOn_pi.mpr fun _ =>
      ((contDiffOn_const (c := (1 / 2 : ℝ))).mul
        (contDiffOn_ricci4_jet_projH4 0 hJ₂ hΩ₀_pos hg22_pos hdet0_pos 0 1)).continuousOn
  solveLinearVODE hv₀ (hA := (continuousOn_const : ContinuousOn zeroFin1ODE_A4 _))
    hF (stage3ODE_y0 I)

def solveVacuumStage3 {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    (I : VacuumJetInitialData4) (J₂ : DoubleNullJetData4)
    (hJ₂ : JetDataContDiffOn4 2 v_lo v_hi J₂)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) :
    DoubleNullJetData4 where
  Ω₀ := J₂.Ω₀
  g22 := J₂.g22
  g23 := J₂.g23
  g33 := J₂.g33
  b12 := J₂.b12
  b13 := J₂.b13
  k22 := J₂.k22
  k23 := J₂.k23
  k33 := J₂.k33
  w1 z := stage3SolW1 hv₀ I J₂ hJ₂ hΩ₀_pos hg22_pos hdet0_pos z 0
  b22 := fun _ => 0
  b23 := fun _ => 0
  h22 := fun _ => 0
  h23 := fun _ => 0
  h33 := fun _ => 0
  w2 := fun _ => 0
  b32 := fun _ => 0
  b33 := fun _ => 0
  tau3 := fun _ => 0

lemma solveVacuumStage3_spec {s : ℕ} {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {I : VacuumJetInitialData4} {J₂ : DoubleNullJetData4}
    (hJ₂_2 : JetDataContDiffOn4 2 v_lo v_hi J₂)
    (hJ₂_s : JetDataContDiffOn4 (s + 2) v_lo v_hi J₂)
    (hw1_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.w1_init (cylH4 v_lo v_hi))
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2)
    (hJ₂_two : J₂.toStage2 = J₂) :
    let J₃ := solveVacuumStage3 hv₀ I J₂ hJ₂_2 hΩ₀_pos hg22_pos hdet0_pos
    JetDataContDiffOn4 s v_lo v_hi J₃ ∧
    J₃.toStage2 = J₂ ∧
    J₃.toStage3 = J₃ ∧
    (∀ z : Vec4, J₃.w1 (projH4 z) = J₃.w1 z) ∧
    (∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → z 1 = v₀ → J₃.w1 z = I.w1_init z) ∧
    (2 ≤ s →
      (∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → ∀ {μ ν : Fin 4}, μ ≠ 0 → ν ≠ 0 →
        ricci4 (jetDoubleNullMetric4 J₂) w μ ν = 0) →
      ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 →
        (∀ {μ ν : Fin 4}, μ ≠ 0 → ν ≠ 0 → ricci4 (jetDoubleNullMetric4 J₃) z μ ν = 0) ∧
        ricci4 (jetDoubleNullMetric4 J₃) z 0 1 = 0 ∧
        ricci4 (jetDoubleNullMetric4 J₃) z 1 0 = 0) := by
  intro J₃
  have hA_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) zeroFin1ODE_A4 (cylH4 v_lo v_hi) :=
    contDiffOn_const
  have hF_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (stage3ODE_F4 J₂) (cylH4 v_lo v_hi) :=
    contDiffOn_vecFinField fun _ =>
      contDiffOn_const.mul (contDiffOn_ricci4_jet_projH4 s hJ₂_s hΩ₀_pos hg22_pos hdet0_pos 0 1)
  have hy0_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (stage3ODE_y0 I) (cylH4 v_lo v_hi) :=
    contDiffOn_vecFinField fun _ => cd_projH4 hw1_s
  let W1 := solveLinearVODE hv₀ hA_s.continuousOn hF_s.continuousOn (stage3ODE_y0 I)
  have hW1_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) W1 (cylH4 v_lo v_hi) :=
    contDiffOn_solveLinearVODE hv₀ hA_s hF_s hy0_s
  have hJ₂_s0 := hJ₂_s.of_le (Nat.le_add_right s 2)
  have hJ₃_cd : JetDataContDiffOn4 s v_lo v_hi J₃ :=
    ⟨hJ₂_s0.hΩ₀, hJ₂_s0.hg22, hJ₂_s0.hg23, hJ₂_s0.hg33, hJ₂_s0.hb12, hJ₂_s0.hb13,
     hJ₂_s0.hk22, hJ₂_s0.hk23, hJ₂_s0.hk33, contDiffOn_pi.mp hW1_cd 0,
     contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
     contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
  have hto2 : J₃.toStage2 = J₂ := by rw [← hJ₂_two]; rfl
  have hto3 : J₃.toStage3 = J₃ := rfl
  have hproj_w1 : ∀ z : Vec4, J₃.w1 (projH4 z) = J₃.w1 z := fun z =>
    congr_fun (solveLinearVODE_projH4 hv₀ hA_s.continuousOn hF_s.continuousOn (stage3ODE_y0 I) z) 0
  have hinit_w1 : ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → z 1 = v₀ → J₃.w1 z = I.w1_init z := by
    intro z hz hz0 hz1
    have hmz : mkVec4 0 v₀ (z 2) (z 3) = z := by ext i; fin_cases i <;> simp [hz0, hz1]
    have hWv := solveLinearVODE_at_v0 hv₀ hA_s.continuousOn hF_s.continuousOn
      (stage3ODE_y0 I) hz hz1
    rw [hmz] at hWv
    change W1 z 0 = I.w1_init z
    simpa [stage3ODE_y0, projH4_eq_self hz0] using congr_fun hWv 0
  refine ⟨hJ₃_cd, hto2, hto3, hproj_w1, hinit_w1, ?_⟩
  intro hs2 hRic2 z hz hz0
  have h1_le_s : 1 ≤ s := by omega
  have hJ₃_2 : JetDataContDiffOn4 2 v_lo v_hi J₃ := hJ₃_cd.of_le hs2
  obtain ⟨hC1_tan, hC1_01⟩ :=
    ricci4_jet_toStage3_sub_toStage2 hJ₃_2 hΩ₀_pos hg22_pos hdet0_pos hz hz0
  rw [hto3, hto2] at hC1_tan hC1_01
  have htan : ∀ {μ ν : Fin 4}, μ ≠ 0 → ν ≠ 0 → ricci4 (jetDoubleNullMetric4 J₃) z μ ν = 0 := by
    intro μ ν hμ hν
    linarith [hC1_tan hμ hν, hRic2 z hz hz0 hμ hν]
  have hpw1 := pderiv4_one_solveLinearVODE h1_le_s hv₀ hA_s hF_s hy0_s hz 0
  change pderiv4 1 J₃.w1 z = _ at hpw1
  simp only [zeroFin1ODE_A4, _root_.zero_apply, Pi.zero_apply, zero_add,
    stage3ODE_F4, projH4_eq_self hz0] at hpw1
  have h01 : ricci4 (jetDoubleNullMetric4 J₃) z 0 1 = 0 := by linarith [hC1_01, hpw1]
  have h10 : ricci4 (jetDoubleNullMetric4 J₃) z 1 0 = 0 := by
    rw [ricci4_jet_symm_on_H hJ₃_2 hΩ₀_pos hg22_pos hdet0_pos hz hz0 1 0]; exact h01
  exact ⟨htan, h01, h10⟩

/-! #### Stage 4 & Stage 5 (`J₄` and `J₅`, solving `b22, b23` and `h22, h23, h33`) -/

private lemma cramer2x2_ricci_cancel {Ω g22 g23 g33 A B : ℝ}
    (hΩ : Ω ≠ 0) (hdet : g22 * g33 - g23 ^ 2 ≠ 0) :
    (g22 * (-4 * Ω ^ 2 * (g33 * A - g23 * B) / (g22 * g33 - g23 ^ 2)) +
     g23 * (-4 * Ω ^ 2 * (-g23 * A + g22 * B) / (g22 * g33 - g23 ^ 2))) / (4 * Ω ^ 2) = -A ∧
    (g23 * (-4 * Ω ^ 2 * (g33 * A - g23 * B) / (g22 * g33 - g23 ^ 2)) +
     g33 * (-4 * Ω ^ 2 * (-g23 * A + g22 * B) / (g22 * g33 - g23 ^ 2))) / (4 * Ω ^ 2) = -B := by
  have h4Ω : 4 * Ω ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ)
  constructor <;>
    (rw [div_eq_iff h4Ω, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring)

private lemma stage5_h33_ricci00_cancel {g22 g23 g33 h22 h23 R : ℝ}
    (hg22 : g22 ≠ 0) (hdet : g22 * g33 - g23 ^ 2 ≠ 0) :
    (-h22 * g33 / 2 + h23 * g23 -
      ((2 * (g22 * g33 - g23 ^ 2) * R - g33 * h22 + 2 * g23 * h23) / g22) * g22 / 2) /
      (g22 * g33 - g23 ^ 2) = -R := by
  rw [div_mul_cancel₀ _ hg22, div_eq_iff hdet]; ring

def stage4Tau2 (J₃ : DoubleNullJetData4) (z : Vec4) : ℝ :=
  ricci4 (jetDoubleNullMetric4 J₃) (projH4 z) 0 0

def solveVacuumStage4 (J₃ : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀ := J₃.Ω₀
  g22 := J₃.g22
  g23 := J₃.g23
  g33 := J₃.g33
  b12 := J₃.b12
  b13 := J₃.b13
  k22 := J₃.k22
  k23 := J₃.k23
  k33 := J₃.k33
  w1 := J₃.w1
  b22 z :=
    -4 * (J₃.Ω₀ z) ^ 2 *
      (J₃.g33 z * ricci4 (jetDoubleNullMetric4 J₃) (projH4 z) 0 2 -
       J₃.g23 z * ricci4 (jetDoubleNullMetric4 J₃) (projH4 z) 0 3) /
      (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2)
  b23 z :=
    -4 * (J₃.Ω₀ z) ^ 2 *
      (-J₃.g23 z * ricci4 (jetDoubleNullMetric4 J₃) (projH4 z) 0 2 +
       J₃.g22 z * ricci4 (jetDoubleNullMetric4 J₃) (projH4 z) 0 3) /
      (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2)
  h22 := fun _ => 0
  h23 := fun _ => 0
  h33 := fun _ => 0
  w2 := fun _ => 0
  b32 := fun _ => 0
  b33 := fun _ => 0
  tau3 := fun _ => 0

lemma contDiffOn_solveVacuumStage4 {s : ℕ} {v_lo v_hi : ℝ} {J₃ : DoubleNullJetData4}
    (hJ₃ : JetDataContDiffOn4 (s + 2) v_lo v_hi J₃)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₃.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₃.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₃.g22 w * J₃.g33 w - (J₃.g23 w) ^ 2) :
    JetDataContDiffOn4 s v_lo v_hi (solveVacuumStage4 J₃) ∧
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (stage4Tau2 J₃) (cylH4 v_lo v_hi) := by
  have hJ₃_0 := hJ₃.of_le (Nat.le_add_right s 2)
  have hR02 := contDiffOn_ricci4_jet_projH4 s hJ₃ hΩ₀_pos hg22_pos hdet0_pos 0 2
  have hR03 := contDiffOn_ricci4_jet_projH4 s hJ₃ hΩ₀_pos hg22_pos hdet0_pos 0 3
  have hτ2 := contDiffOn_ricci4_jet_projH4 s hJ₃ hΩ₀_pos hg22_pos hdet0_pos 0 0
  have hΔ := ((hJ₃_0.hg22.mul hJ₃_0.hg33).sub (hJ₃_0.hg23.pow 2))
  have hΔ_ne : ∀ w ∈ cylH4 v_lo v_hi, J₃.g22 w * J₃.g33 w - (J₃.g23 w) ^ 2 ≠ 0 :=
    fun w hw => ne_of_gt (hdet0_pos w hw)
  have hb22 : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (solveVacuumStage4 J₃).b22 (cylH4 v_lo v_hi) :=
    ((((contDiffOn_const (c := (-4 : ℝ))).mul (hJ₃_0.hΩ₀.pow 2)).mul
      ((hJ₃_0.hg33.mul hR02).sub (hJ₃_0.hg23.mul hR03)))).div hΔ hΔ_ne
  have hb23 : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (solveVacuumStage4 J₃).b23 (cylH4 v_lo v_hi) :=
    ((((contDiffOn_const (c := (-4 : ℝ))).mul (hJ₃_0.hΩ₀.pow 2)).mul
      (((hJ₃_0.hg23.neg).mul hR02).add (hJ₃_0.hg22.mul hR03)))).div hΔ hΔ_ne
  exact ⟨⟨hJ₃_0.hΩ₀, hJ₃_0.hg22, hJ₃_0.hg23, hJ₃_0.hg33, hJ₃_0.hb12, hJ₃_0.hb13,
    hJ₃_0.hk22, hJ₃_0.hk23, hJ₃_0.hk33, hJ₃_0.hw1, hb22, hb23,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const⟩, hτ2⟩

def stage5ODE_Mat4 (g22 g23 g33 : Vec4 → ℝ) (i j : Fin 2) (z : Vec4) : ℝ :=
  let p := projH4 z
  let Δ₀ := g22 p * g33 p - (g23 p) ^ 2
  let dg22 := pderiv4 1 g22 p
  let dg23 := pderiv4 1 g23 p
  let dg33 := pderiv4 1 g33 p
  match i.val, j.val with
  | 0, 0 => -(g22 p * dg33 + 2 * g23 p * dg23 - 3 * g33 p * dg22) / (4 * Δ₀)
  | 0, 1 => -(-4 * g22 p * dg23 + 4 * g23 p * dg22) / (4 * Δ₀)
  | 1, 0 => -(2 * g23 p * dg33 - (2 * g23 p * g33 p * dg22) / g22 p) / (4 * Δ₀)
  | 1, 1 =>
      -(-g22 p * dg33 - 2 * g23 p * dg23 - g33 p * dg22 +
          (4 * (g23 p) ^ 2 * dg22) / g22 p) / (4 * Δ₀)
  | _, _ => 0

def stage5ODE_A4 (g22 g23 g33 : Vec4 → ℝ) :
    Vec4 → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
  matFinCLMField 2 (stage5ODE_Mat4 g22 g23 g33)

lemma contDiffOn_stage5ODE_A4 (s : ℕ) {v_lo v_hi : ℝ}
    {g22 g23 g33 : Vec4 → ℝ}
    (hg22 : ContDiffOn ℝ (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) g22 (cylH4 v_lo v_hi))
    (hg23 : ContDiffOn ℝ (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) g23 (cylH4 v_lo v_hi))
    (hg33 : ContDiffOn ℝ (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) g33 (cylH4 v_lo v_hi))
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < g22 w)
    (hdet_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < g22 w * g33 w - (g23 w) ^ 2) :
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (stage5ODE_A4 g22 g23 g33) (cylH4 v_lo v_hi) := by
  have hle : ((s : ℕ∞) : WithTop ℕ∞) ≤ (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by norm_cast; omega
  have hopen := isOpen_cylH4 v_lo v_hi
  have hdg22 := contDiffOn_pderiv4_of_open s 1 hopen hg22
  have hdg23 := contDiffOn_pderiv4_of_open s 1 hopen hg23
  have hdg33 := contDiffOn_pderiv4_of_open s 1 hopen hg33
  have hg22s := hg22.of_le hle
  have hg23s := hg23.of_le hle
  have hg33s := hg33.of_le hle
  have hg22_ne : ∀ w ∈ cylH4 v_lo v_hi, g22 w ≠ 0 := fun w hw => ne_of_gt (hg22_pos w hw)
  have h4Δ : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (fun w => 4 * (g22 w * g33 w - (g23 w) ^ 2)) (cylH4 v_lo v_hi) :=
    contDiffOn_const.mul ((hg22s.mul hg33s).sub (hg23s.pow 2))
  have h4Δ_ne : ∀ w ∈ cylH4 v_lo v_hi, 4 * (g22 w * g33 w - (g23 w) ^ 2) ≠ 0 :=
    fun w hw => mul_ne_zero (by norm_num) (ne_of_gt (hdet_pos w hw))
  refine contDiffOn_matFinCLMField fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    dsimp only [stage5ODE_Mat4, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one]
  · exact cd_projH4 ((((hg22s.mul hdg33).add ((contDiffOn_const.mul hg23s).mul hdg23) |>.sub
      ((contDiffOn_const.mul hg33s).mul hdg22)).neg).div h4Δ h4Δ_ne)
  · exact cd_projH4 (((((contDiffOn_const.mul hg22s).mul hdg23).add
      ((contDiffOn_const.mul hg23s).mul hdg22)).neg).div h4Δ h4Δ_ne)
  · exact cd_projH4 (((((contDiffOn_const.mul hg23s).mul hdg33).sub
      ((((contDiffOn_const.mul hg23s).mul hg33s).mul hdg22).div hg22s hg22_ne)).neg).div h4Δ h4Δ_ne)
  · exact cd_projH4 ((((((hg22s.neg.mul hdg33).sub
      ((contDiffOn_const.mul hg23s).mul hdg23)).sub (hg33s.mul hdg22)).add
      (((contDiffOn_const.mul (hg23s.pow 2)).mul hdg22).div hg22s hg22_ne)).neg).div h4Δ h4Δ_ne)

def stage5ODE_F4 (J₃ J₄ : DoubleNullJetData4) (z : Vec4) (i : Fin 2) : ℝ :=
  let p := projH4 z
  let τ₂ := stage4Tau2 J₃ z
  if i = 0 then
    -2 * (J₄.Ω₀ z) ^ 2 * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₄) w 2 2) p -
      (1 / 2 : ℝ) * τ₂ * pderiv4 1 J₄.g22 p
  else
    -2 * (J₄.Ω₀ z) ^ 2 * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₄) w 2 3) p +
      (1 / 2 : ℝ) * τ₂ *
        (pderiv4 1 J₄.g23 p - (2 * J₄.g23 z * pderiv4 1 J₄.g22 p) / J₄.g22 z)

def stage5ODE_y0 (I : VacuumJetInitialData4) (z : Vec4) (i : Fin 2) : ℝ :=
  if i = 0 then I.h22_init (projH4 z) else I.h23_init (projH4 z)

def stage5SolH {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    (I : VacuumJetInitialData4) (J₃ J₄ : DoubleNullJetData4)
    (hJ₃_2 : JetDataContDiffOn4 2 v_lo v_hi J₃)
    (hJ₄_3 : JetDataContDiffOn4 3 v_lo v_hi J₄)
    (hΩ₀_pos3 : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₃.Ω₀ w)
    (hg22_pos3 : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₃.g22 w)
    (hdet0_pos3 : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₃.g22 w * J₃.g33 w - (J₃.g23 w) ^ 2)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₄.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₄.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₄.g22 w * J₄.g33 w - (J₄.g23 w) ^ 2) :
    Vec4 → Fin 2 → ℝ :=
  have hopen := isOpen_cylH4 v_lo v_hi
  have hτ2_0 : ContDiffOn ℝ 0 (stage4Tau2 J₃) (cylH4 v_lo v_hi) :=
    contDiffOn_ricci4_jet_projH4 0 hJ₃_2 hΩ₀_pos3 hg22_pos3 hdet0_pos3 0 0
  have hdg22_0 := cd_projH4 (contDiffOn_pderiv4_of_open 0 1 hopen (hJ₄_3.hg22.of_le (by norm_num)))
  have hdg23_0 := cd_projH4 (contDiffOn_pderiv4_of_open 0 1 hopen (hJ₄_3.hg23.of_le (by norm_num)))
  have hA : ContinuousOn (stage5ODE_A4 J₄.g22 J₄.g23 J₄.g33) (cylH4 v_lo v_hi) :=
    (contDiffOn_stage5ODE_A4 0 (hJ₄_3.hg22.of_le (by norm_num)) (hJ₄_3.hg23.of_le (by norm_num))
      (hJ₄_3.hg33.of_le (by norm_num)) hg22_pos hdet0_pos).continuousOn
  have hF : ContinuousOn (stage5ODE_F4 J₃ J₄) (cylH4 v_lo v_hi) :=
    continuousOn_pi.mpr fun i => by
      fin_cases i <;> simp only [stage5ODE_F4, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]
      · exact ((((contDiffOn_const (c := (-2 : ℝ))).mul ((hJ₄_3.hΩ₀.of_le (by norm_num)).pow 2)).mul
          (contDiffOn_pderiv4_zero_ricci4_jet_projH4 0 hJ₄_3 hΩ₀_pos hg22_pos hdet0_pos 2 2)).sub
          (((contDiffOn_const (c := (1 / 2 : ℝ))).mul hτ2_0).mul hdg22_0)).continuousOn
      · exact ((((contDiffOn_const (c := (-2 : ℝ))).mul ((hJ₄_3.hΩ₀.of_le (by norm_num)).pow 2)).mul
          (contDiffOn_pderiv4_zero_ricci4_jet_projH4 0 hJ₄_3 hΩ₀_pos hg22_pos hdet0_pos 2 3)).add
          (((contDiffOn_const (c := (1 / 2 : ℝ))).mul hτ2_0).mul
            (hdg23_0.sub
              ((((contDiffOn_const (c := (2 : ℝ))).mul
                (hJ₄_3.hg23.of_le (by norm_num))).mul hdg22_0).div
                (hJ₄_3.hg22.of_le (by norm_num))
                fun w hw => ne_of_gt (hg22_pos w hw))))).continuousOn
  solveLinearVODE hv₀ hA hF (stage5ODE_y0 I)

def solveVacuumStage5 {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    (I : VacuumJetInitialData4) (J₃ J₄ : DoubleNullJetData4)
    (hJ₃_2 : JetDataContDiffOn4 2 v_lo v_hi J₃)
    (hJ₄_3 : JetDataContDiffOn4 3 v_lo v_hi J₄)
    (hΩ₀_pos3 : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₃.Ω₀ w)
    (hg22_pos3 : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₃.g22 w)
    (hdet0_pos3 : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₃.g22 w * J₃.g33 w - (J₃.g23 w) ^ 2)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₄.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₄.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₄.g22 w * J₄.g33 w - (J₄.g23 w) ^ 2) :
    DoubleNullJetData4 where
  Ω₀ := J₄.Ω₀
  g22 := J₄.g22
  g23 := J₄.g23
  g33 := J₄.g33
  b12 := J₄.b12
  b13 := J₄.b13
  k22 := J₄.k22
  k23 := J₄.k23
  k33 := J₄.k33
  w1 := J₄.w1
  b22 := J₄.b22
  b23 := J₄.b23
  h22 z :=
    stage5SolH hv₀ I J₃ J₄ hJ₃_2 hJ₄_3 hΩ₀_pos3 hg22_pos3 hdet0_pos3
      hΩ₀_pos hg22_pos hdet0_pos z 0
  h23 z :=
    stage5SolH hv₀ I J₃ J₄ hJ₃_2 hJ₄_3 hΩ₀_pos3 hg22_pos3 hdet0_pos3
      hΩ₀_pos hg22_pos hdet0_pos z 1
  h33 z :=
    (2 * (J₄.g22 z * J₄.g33 z - (J₄.g23 z) ^ 2) * stage4Tau2 J₃ z -
      J₄.g33 z * stage5SolH hv₀ I J₃ J₄ hJ₃_2 hJ₄_3 hΩ₀_pos3 hg22_pos3 hdet0_pos3
        hΩ₀_pos hg22_pos hdet0_pos z 0 +
      2 * J₄.g23 z * stage5SolH hv₀ I J₃ J₄ hJ₃_2 hJ₄_3 hΩ₀_pos3 hg22_pos3 hdet0_pos3
        hΩ₀_pos hg22_pos hdet0_pos z 1) / J₄.g22 z
  w2 := fun _ => 0
  b32 := fun _ => 0
  b33 := fun _ => 0
  tau3 := fun _ => 0
lemma solveVacuumStage5_spec {s : ℕ} {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {I : VacuumJetInitialData4} {J₃ : DoubleNullJetData4}
    (hJ₃_2 : JetDataContDiffOn4 2 v_lo v_hi J₃)
    (hJ₃_s5 : JetDataContDiffOn4 (s + 5) v_lo v_hi J₃)
    (hh22_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.h22_init (cylH4 v_lo v_hi))
    (hh23_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) I.h23_init (cylH4 v_lo v_hi))
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₃.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₃.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₃.g22 w * J₃.g33 w - (J₃.g23 w) ^ 2)
    (hJ₃_three : J₃.toStage3 = J₃)
    (hJ₃_proj0 : ∀ z : Vec4,
      J₃.Ω₀ (projH4 z) = J₃.Ω₀ z ∧ J₃.g22 (projH4 z) = J₃.g22 z ∧
      J₃.g23 (projH4 z) = J₃.g23 z ∧ J₃.g33 (projH4 z) = J₃.g33 z) :
    let J₄ := solveVacuumStage4 J₃
    have hJ₄_s3 := (contDiffOn_solveVacuumStage4 (s := s + 3) hJ₃_s5 hΩ₀_pos hg22_pos hdet0_pos).1
    have hJ₄_3 : JetDataContDiffOn4 3 v_lo v_hi J₄ := hJ₄_s3.of_le (Nat.le_add_left 3 s)
    let J₅ := solveVacuumStage5 hv₀ I J₃ J₄ hJ₃_2 hJ₄_3 hΩ₀_pos hg22_pos hdet0_pos
      hΩ₀_pos hg22_pos hdet0_pos
    JetDataContDiffOn4 s v_lo v_hi J₅ ∧
    J₅.toStage3 = J₃ ∧
    J₅.toStage4 = J₄ ∧
    J₅.toStage5 = J₅ ∧
    (∀ z : Vec4,
      J₅.b22 (projH4 z) = J₅.b22 z ∧ J₅.b23 (projH4 z) = J₅.b23 z ∧
      J₅.h22 (projH4 z) = J₅.h22 z ∧ J₅.h23 (projH4 z) = J₅.h23 z ∧
      J₅.h33 (projH4 z) = J₅.h33 z) ∧
    (∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → z 1 = v₀ →
      J₅.h22 z = I.h22_init z ∧ J₅.h23 z = I.h23_init z) ∧
    (3 ≤ s →
      (∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
        (∀ {μ ν : Fin 4}, μ ≠ 0 → ν ≠ 0 → ricci4 (jetDoubleNullMetric4 J₃) w μ ν = 0) ∧
        ricci4 (jetDoubleNullMetric4 J₃) w 0 1 = 0 ∧
        ricci4 (jetDoubleNullMetric4 J₃) w 1 0 = 0) →
      (∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → ∀ μ ν : Fin 4,
        ricci4 (jetDoubleNullMetric4 J₅) z μ ν = 0) ∧
      (∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → ∀ {μ ν : Fin 4}, μ ≠ 0 → ν ≠ 0 →
        pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₅) w μ ν) z = 0)) := by
  intro J₄ hJ₄_s3 hJ₄_3 J₅
  have hopen := isOpen_cylH4 v_lo v_hi
  have hτ2_s3 := (contDiffOn_solveVacuumStage4 (s := s + 3) hJ₃_s5 hΩ₀_pos hg22_pos hdet0_pos).2
  have hle_s_s3 : ((s : ℕ∞) : WithTop ℕ∞) ≤ (((s + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    norm_cast; omega
  have hle_s1_s3 : (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((s + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    norm_cast; omega
  have hA_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (stage5ODE_A4 J₄.g22 J₄.g23 J₄.g33) (cylH4 v_lo v_hi) :=
    contDiffOn_stage5ODE_A4 s (hJ₄_s3.hg22.of_le hle_s1_s3) (hJ₄_s3.hg23.of_le hle_s1_s3)
      (hJ₄_s3.hg33.of_le hle_s1_s3) hg22_pos hdet0_pos
  have hdg22_s := cd_projH4 (contDiffOn_pderiv4_of_open s 1 hopen (hJ₄_s3.hg22.of_le hle_s1_s3))
  have hdg23_s := cd_projH4 (contDiffOn_pderiv4_of_open s 1 hopen (hJ₄_s3.hg23.of_le hle_s1_s3))
  have hτ2_s := hτ2_s3.of_le hle_s_s3
  have hg22_ne : ∀ w ∈ cylH4 v_lo v_hi, J₃.g22 w ≠ 0 := fun w hw => ne_of_gt (hg22_pos w hw)
  have hF_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (stage5ODE_F4 J₃ J₄) (cylH4 v_lo v_hi) :=
    contDiffOn_vecFinField fun i => by
      fin_cases i <;> simp only [stage5ODE_F4, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]
      · exact ((contDiffOn_const.mul ((hJ₄_s3.hΩ₀.of_le hle_s_s3).pow 2)).mul
          (contDiffOn_pderiv4_zero_ricci4_jet_projH4 s hJ₄_s3 hΩ₀_pos hg22_pos hdet0_pos 2 2)).sub
          ((contDiffOn_const.mul hτ2_s).mul hdg22_s)
      · exact ((contDiffOn_const.mul ((hJ₄_s3.hΩ₀.of_le hle_s_s3).pow 2)).mul
          (contDiffOn_pderiv4_zero_ricci4_jet_projH4 s hJ₄_s3 hΩ₀_pos hg22_pos hdet0_pos 2 3)).add
          ((contDiffOn_const.mul hτ2_s).mul
            (hdg23_s.sub (((contDiffOn_const.mul (hJ₄_s3.hg23.of_le hle_s_s3)).mul hdg22_s).div
              (hJ₄_s3.hg22.of_le hle_s_s3) hg22_ne)))
  have hy0_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (stage5ODE_y0 I) (cylH4 v_lo v_hi) :=
    contDiffOn_vecFinField fun i => by
      fin_cases i <;> simp only [stage5ODE_y0, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]
      · exact cd_projH4 hh22_s
      · exact cd_projH4 hh23_s
  let H := solveLinearVODE hv₀ hA_s.continuousOn hF_s.continuousOn (stage5ODE_y0 I)
  have hH_eq : stage5SolH hv₀ I J₃ J₄ hJ₃_2 hJ₄_3 hΩ₀_pos hg22_pos hdet0_pos
      hΩ₀_pos hg22_pos hdet0_pos = H := rfl
  have hH_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) H (cylH4 v_lo v_hi) :=
    contDiffOn_solveLinearVODE hv₀ hA_s hF_s hy0_s
  have hH0_cd := contDiffOn_pi.mp hH_cd 0
  have hH1_cd := contDiffOn_pi.mp hH_cd 1
  have hJ₄_s0 := hJ₄_s3.of_le (Nat.le_add_right s 3)
  have hΔ_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (fun z => J₄.g22 z * J₄.g33 z - (J₄.g23 z) ^ 2) (cylH4 v_lo v_hi) :=
    (hJ₄_s0.hg22.mul hJ₄_s0.hg33).sub (hJ₄_s0.hg23.pow 2)
  have hh33_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) J₅.h33 (cylH4 v_lo v_hi) := by
    change ContDiffOn ℝ _ (fun z =>
      (2 * (J₄.g22 z * J₄.g33 z - (J₄.g23 z) ^ 2) * stage4Tau2 J₃ z -
        J₄.g33 z * H z 0 + 2 * J₄.g23 z * H z 1) / J₄.g22 z) _
    exact ((((((contDiffOn_const (c := (2 : ℝ))).mul hΔ_s).mul hτ2_s).sub
      (hJ₄_s0.hg33.mul hH0_cd)).add
      (((contDiffOn_const (c := (2 : ℝ))).mul hJ₄_s0.hg23).mul hH1_cd))).div hJ₄_s0.hg22 hg22_ne
  have hJ₅_cd : JetDataContDiffOn4 s v_lo v_hi J₅ :=
    ⟨hJ₄_s0.hΩ₀, hJ₄_s0.hg22, hJ₄_s0.hg23, hJ₄_s0.hg33, hJ₄_s0.hb12, hJ₄_s0.hb13,
     hJ₄_s0.hk22, hJ₄_s0.hk23, hJ₄_s0.hk33, hJ₄_s0.hw1, hJ₄_s0.hb22, hJ₄_s0.hb23,
     hH0_cd, hH1_cd, hh33_cd, contDiffOn_const, contDiffOn_const, contDiffOn_const,
     contDiffOn_const⟩
  have hto3 : J₅.toStage3 = J₃ := by rw [← hJ₃_three]; rfl
  have hto4 : J₅.toStage4 = J₄ := rfl
  have hto5 : J₅.toStage5 = J₅ := rfl
  have hproj_5 : ∀ z : Vec4,
      J₅.b22 (projH4 z) = J₅.b22 z ∧ J₅.b23 (projH4 z) = J₅.b23 z ∧
      J₅.h22 (projH4 z) = J₅.h22 z ∧ J₅.h23 (projH4 z) = J₅.h23 z ∧
      J₅.h33 (projH4 z) = J₅.h33 z := by
    intro z
    obtain ⟨hΩp, hg22p, hg23p, hg33p⟩ := hJ₃_proj0 z
    have hHp : H (projH4 z) = H z := solveLinearVODE_projH4 hv₀ _ _ _ z
    have hτp : stage4Tau2 J₃ (projH4 z) = stage4Tau2 J₃ z := by simp [stage4Tau2]
    refine ⟨?_, ?_, congr_fun hHp 0, congr_fun hHp 1, ?_⟩
    · dsimp [J₅, solveVacuumStage5, J₄, solveVacuumStage4]
      simp only [projH4_idem, hΩp, hg22p, hg23p, hg33p]
    · dsimp [J₅, solveVacuumStage5, J₄, solveVacuumStage4]
      simp only [projH4_idem, hΩp, hg22p, hg23p, hg33p]
    · change (2 * (J₃.g22 (projH4 z) * J₃.g33 (projH4 z) - (J₃.g23 (projH4 z)) ^ 2) *
            stage4Tau2 J₃ (projH4 z) - J₃.g33 (projH4 z) * H (projH4 z) 0 +
            2 * J₃.g23 (projH4 z) * H (projH4 z) 1) / J₃.g22 (projH4 z) =
        (2 * (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2) * stage4Tau2 J₃ z -
            J₃.g33 z * H z 0 + 2 * J₃.g23 z * H z 1) / J₃.g22 z
      rw [hg22p, hg23p, hg33p, hτp, hHp]
  have hinit_5 : ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → z 1 = v₀ →
      J₅.h22 z = I.h22_init z ∧ J₅.h23 z = I.h23_init z := by
    intro z hz hz0 hz1
    have hmz : mkVec4 0 v₀ (z 2) (z 3) = z := by ext i; fin_cases i <;> simp [hz0, hz1]
    have hpz : projH4 z = z := projH4_eq_self hz0
    have hHv := solveLinearVODE_at_v0 hv₀ hA_s.continuousOn hF_s.continuousOn
      (stage5ODE_y0 I) hz hz1
    rw [hmz] at hHv
    change H z 0 = I.h22_init z ∧ H z 1 = I.h23_init z
    exact ⟨by simpa [stage5ODE_y0, hpz] using congr_fun hHv 0,
           by simpa [stage5ODE_y0, hpz] using congr_fun hHv 1⟩
  refine ⟨hJ₅_cd, hto3, hto4, hto5, hproj_5, hinit_5, ?_⟩
  intro hs3 hRic3
  have h1_le_s : 1 ≤ s := by omega
  have hJ₅_3 : JetDataContDiffOn4 3 v_lo v_hi J₅ := hJ₅_cd.of_le hs3
  have hJ₅_2 : JetDataContDiffOn4 2 v_lo v_hi J₅ := hJ₅_3.of_le (by norm_num)
  -- First prove ALL 10 components of `ricci4 (jetDoubleNullMetric4 J₅) z μ ν = 0` on `{u = 0}`:
  have hRic5_all : ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → ∀ μ ν : Fin 4,
      ricci4 (jetDoubleNullMetric4 J₅) z μ ν = 0 := by
    intro z hz hz0 μ ν
    have hA := ricci4_jet_sub_toStage3 hJ₅_2 hΩ₀_pos hg22_pos hdet0_pos hz hz0 μ ν
    rw [hto3] at hA
    obtain ⟨h3_tan, h3_01, h3_10⟩ := hRic3 z hz hz0
    have hΩ_ne : J₃.Ω₀ z ≠ 0 := ne_of_gt (hΩ₀_pos z hz)
    have hg22_z_ne : J₃.g22 z ≠ 0 := hg22_ne z hz
    have hdet_ne : J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos z hz)
    have hpz : projH4 z = z := projH4_eq_self hz0
    have hg_eq : J₅.Ω₀ = J₃.Ω₀ ∧ J₅.g22 = J₃.g22 ∧ J₅.g23 = J₃.g23 ∧ J₅.g33 = J₃.g33 :=
      ⟨rfl, rfl, rfl, rfl⟩
    by_cases h00 : μ = 0 ∧ ν = 0
    · rcases h00 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, hg_eq.2.1, hg_eq.2.2.1, hg_eq.2.2.2] at hA
      have hh33_def : J₅.h33 z =
          (2 * (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2) * ricci4 (jetDoubleNullMetric4 J₃) z 0 0 -
            J₃.g33 z * J₅.h22 z + 2 * J₃.g23 z * J₅.h23 z) / J₃.g22 z := by
        dsimp [J₅, solveVacuumStage5, J₄, solveVacuumStage4, stage4Tau2]
        rw [hpz]
      rw [hh33_def, stage5_h33_ricci00_cancel hg22_z_ne hdet_ne] at hA
      linarith [hA]
    · simp only [h00, ↓reduceIte] at hA
      by_cases h02 : (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0)
      · have hR3_20 : ricci4 (jetDoubleNullMetric4 J₃) z μ ν =
            ricci4 (jetDoubleNullMetric4 J₃) z 0 2 := by
          rcases h02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact ricci4_jet_symm_on_H hJ₃_2 hΩ₀_pos hg22_pos hdet0_pos hz hz0 2 0
        simp only [h02, ↓reduceIte, hg_eq.1, hg_eq.2.1, hg_eq.2.2.1] at hA
        have hb22_def : J₅.b22 z =
            -4 * (J₃.Ω₀ z) ^ 2 *
              (J₃.g33 z * ricci4 (jetDoubleNullMetric4 J₃) z 0 2 -
               J₃.g23 z * ricci4 (jetDoubleNullMetric4 J₃) z 0 3) /
              (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2) := by
          dsimp [J₅, solveVacuumStage5, J₄, solveVacuumStage4]; rw [hpz]
        have hb23_def : J₅.b23 z =
            -4 * (J₃.Ω₀ z) ^ 2 *
              (-J₃.g23 z * ricci4 (jetDoubleNullMetric4 J₃) z 0 2 +
               J₃.g22 z * ricci4 (jetDoubleNullMetric4 J₃) z 0 3) /
              (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2) := by
          dsimp [J₅, solveVacuumStage5, J₄, solveVacuumStage4]; rw [hpz]
        rw [hb22_def, hb23_def, hR3_20, (cramer2x2_ricci_cancel hΩ_ne hdet_ne).1] at hA
        linarith [hA]
      · simp only [h02, ↓reduceIte] at hA
        by_cases h03 : (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)
        · have hR3_30 : ricci4 (jetDoubleNullMetric4 J₃) z μ ν =
              ricci4 (jetDoubleNullMetric4 J₃) z 0 3 := by
            rcases h03 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact ricci4_jet_symm_on_H hJ₃_2 hΩ₀_pos hg22_pos hdet0_pos hz hz0 3 0
          simp only [h03, ↓reduceIte, hg_eq.1, hg_eq.2.2.1, hg_eq.2.2.2] at hA
          have hb22_def : J₅.b22 z =
              -4 * (J₃.Ω₀ z) ^ 2 *
                (J₃.g33 z * ricci4 (jetDoubleNullMetric4 J₃) z 0 2 -
                 J₃.g23 z * ricci4 (jetDoubleNullMetric4 J₃) z 0 3) /
                (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2) := by
            dsimp [J₅, solveVacuumStage5, J₄, solveVacuumStage4]; rw [hpz]
          have hb23_def : J₅.b23 z =
              -4 * (J₃.Ω₀ z) ^ 2 *
                (-J₃.g23 z * ricci4 (jetDoubleNullMetric4 J₃) z 0 2 +
                 J₃.g22 z * ricci4 (jetDoubleNullMetric4 J₃) z 0 3) /
                (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2) := by
            dsimp [J₅, solveVacuumStage5, J₄, solveVacuumStage4]; rw [hpz]
          rw [hb22_def, hb23_def, hR3_30, (cramer2x2_ricci_cancel hΩ_ne hdet_ne).2] at hA
          linarith [hA]
        · simp only [h03, ↓reduceIte] at hA
          have hR3_other : ricci4 (jetDoubleNullMetric4 J₃) z μ ν = 0 := by
            by_cases hμ0 : μ = 0
            · subst hμ0
              fin_cases ν
              · exact False.elim (h00 ⟨rfl, rfl⟩)
              · exact h3_01
              · exact False.elim (h02 (Or.inl ⟨rfl, rfl⟩))
              · exact False.elim (h03 (Or.inl ⟨rfl, rfl⟩))
            · by_cases hν0 : ν = 0
              · subst hν0
                fin_cases μ
                · exact False.elim (h00 ⟨rfl, rfl⟩)
                · exact h3_10
                · exact False.elim (h02 (Or.inr ⟨rfl, rfl⟩))
                · exact False.elim (h03 (Or.inr ⟨rfl, rfl⟩))
              · exact h3_tan hμ0 hν0
          linarith [hA, hR3_other]
  refine ⟨hRic5_all, ?_⟩
  -- Next prove `pderiv4 0 (ricci4 (jetDoubleNullMetric4 J₅) · μ ν) z = 0` for all `μ ≠ 0, ν ≠ 0`:
  intro z hz hz0 μ ν hμ hν
  let U₅ := jetDoubleNullDomain4 v_lo v_hi J₅
  have hΩ₅_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₅.Ω₀ w := hΩ₀_pos
  have hg22₅_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₅.g22 w := hg22_pos
  have hdet₅_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₅.g22 w * J₅.g33 w - (J₅.g23 w) ^ 2 := hdet0_pos
  have hU₅_open : IsOpen U₅ := isOpen_jetDoubleNullDomain4 hJ₅_3
  have hz_U₅ : z ∈ U₅ := mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22₅_pos z hz) (hdet₅_pos z hz)
  have hΩ_ne : J₅.Ω₀ z ≠ 0 := ne_of_gt (hΩ₅_pos z hz)
  have hg22_z_ne : J₃.g22 z ≠ 0 := hg22_ne z hz
  have hdet_ne : J₅.g22 z * J₅.g33 z - (J₅.g23 z) ^ 2 ≠ 0 := ne_of_gt (hdet₅_pos z hz)
  obtain ⟨_, hd11, hd12, hd13, hd_tr⟩ :=
    pderiv4_zero_ricci4_bianchi_on_H hU₅_open
      (fun p q => (contDiffOn_jetDoubleNullMetric4 hJ₅_3 p q).mono fun _ hw => hw.1)
      (fun w hw => (isLorentzian_jetDoubleNullMetric4 hΩ₅_pos w hw).isSymm)
      (fun _ hw => det_jetDoubleNullMetric4_ne_zero hΩ₅_pos hw)
      (fun w hw hw0 a b => hRic5_all w hw.1 hw0 a b)
      hz_U₅ hz0 hΩ_ne hdet_ne (jetDoubleNullMetric4_at_zero J₅ hz0)
  have hd21 : pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₅) w 2 1) z = 0 := by
    rw [pderiv4_zero_ricci4_jet_symm_on_H hJ₅_3 hΩ₅_pos hg22₅_pos hdet₅_pos hz hz0 2 1]; exact hd12
  have hd31 : pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₅) w 3 1) z = 0 := by
    rw [pderiv4_zero_ricci4_jet_symm_on_H hJ₅_3 hΩ₅_pos hg22₅_pos hdet₅_pos hz hz0 3 1]; exact hd13
  have hpz : projH4 z = z := projH4_eq_self hz0
  have hh33_def : J₅.h33 z =
      (2 * (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2) * stage4Tau2 J₃ z -
        J₃.g33 z * J₅.h22 z + 2 * J₃.g23 z * J₅.h23 z) / J₃.g22 z := rfl
  have hg_eq : J₅.Ω₀ = J₃.Ω₀ ∧ J₅.g22 = J₃.g22 ∧ J₅.g23 = J₃.g23 ∧ J₅.g33 = J₃.g33 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hpH0 := pderiv4_one_solveLinearVODE h1_le_s hv₀ hA_s hF_s hy0_s hz 0
  have hpH1 := pderiv4_one_solveLinearVODE h1_le_s hv₀ hA_s hF_s hy0_s hz 1
  change pderiv4 1 J₅.h22 z = _ at hpH0
  change pderiv4 1 J₅.h23 z = _ at hpH1
  rw [hpz] at hpH0 hpH1
  simp only [stage5ODE_A4, matFinCLMField_apply, Fin.sum_univ_two,
    stage5ODE_Mat4, stage5ODE_F4, Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte,
    hpz] at hpH0 hpH1
  change pderiv4 1 J₅.h22 z =
    -(J₃.g22 z * pderiv4 1 J₃.g33 z + 2 * J₃.g23 z * pderiv4 1 J₃.g23 z -
        3 * J₃.g33 z * pderiv4 1 J₃.g22 z) /
      (4 * (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2)) * J₅.h22 z +
    -(-4 * J₃.g22 z * pderiv4 1 J₃.g23 z + 4 * J₃.g23 z * pderiv4 1 J₃.g22 z) /
      (4 * (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2)) * J₅.h23 z +
    (-2 * (J₃.Ω₀ z) ^ 2 * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₄) w 2 2) z -
      (1 / 2 : ℝ) * stage4Tau2 J₃ z * pderiv4 1 J₃.g22 z) at hpH0
  change pderiv4 1 J₅.h23 z =
    -(2 * J₃.g23 z * pderiv4 1 J₃.g33 z -
        (2 * J₃.g23 z * J₃.g33 z * pderiv4 1 J₃.g22 z) / J₃.g22 z) /
      (4 * (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2)) * J₅.h22 z +
    -(-J₃.g22 z * pderiv4 1 J₃.g33 z - 2 * J₃.g23 z * pderiv4 1 J₃.g23 z -
        J₃.g33 z * pderiv4 1 J₃.g22 z +
        (4 * (J₃.g23 z) ^ 2 * pderiv4 1 J₃.g22 z) / J₃.g22 z) /
      (4 * (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2)) * J₅.h23 z +
    (-2 * (J₃.Ω₀ z) ^ 2 * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₄) w 2 3) z +
      (1 / 2 : ℝ) * stage4Tau2 J₃ z *
        (pderiv4 1 J₃.g23 z - (2 * J₃.g23 z * pderiv4 1 J₃.g22 z) / J₃.g22 z)) at hpH1
  have hΩ₃_ne : J₃.Ω₀ z ≠ 0 := ne_of_gt (hΩ₀_pos z hz)
  have hdet₃_ne : J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos z hz)
  have h8ΔΩ_ne : 8 * (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2) * (J₃.Ω₀ z) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hdet₃_ne) (pow_ne_zero 2 hΩ₃_ne)
  have h4Δ_ne : 4 * (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) hdet₃_ne
  have hd22 : pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₅) w 2 2) z = 0 := by
    have hD2 := pderiv4_zero_ricci4_jet_toStage5_sub_toStage4 hJ₅_3 hΩ₅_pos hg22₅_pos hdet₅_pos
      hz hz0 (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 0)
    rw [hto5, hto4] at hD2
    dsimp only [stage2RicOp] at hD2
    simp only [Fin.isValue, and_self, ↓reduceIte,
      hg_eq.1, hg_eq.2.1, hg_eq.2.2.1, hg_eq.2.2.2, hh33_def, hpH0] at hD2
    rw [eq_div_iff h8ΔΩ_ne] at hD2
    have hD2' : (pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₅) w 2 2) z -
        pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₄) w 2 2) z) *
        (8 * (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2) * (J₃.Ω₀ z) ^ 2) =
        -pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₄) w 2 2) z *
          (8 * (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2) * (J₃.Ω₀ z) ^ 2) := by
      rw [hD2]; field_simp [hΩ₃_ne, hg22_z_ne, hdet₃_ne, h4Δ_ne]; ring
    have hmul0 : pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₅) w 2 2) z *
        (8 * (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2) * (J₃.Ω₀ z) ^ 2) = 0 := by
      linarith [hD2']
    exact (mul_eq_zero.mp hmul0).resolve_right h8ΔΩ_ne
  have hd23 : pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₅) w 2 3) z = 0 := by
    have hD2 := pderiv4_zero_ricci4_jet_toStage5_sub_toStage4 hJ₅_3 hΩ₅_pos hg22₅_pos hdet₅_pos
      hz hz0 (by decide : (2 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0)
    rw [hto5, hto4] at hD2
    dsimp only [stage2RicOp] at hD2
    simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, true_or, ↓reduceIte,
      hg_eq.1, hg_eq.2.1, hg_eq.2.2.1, hg_eq.2.2.2, hh33_def, hpH1] at hD2
    rw [eq_div_iff h8ΔΩ_ne] at hD2
    have hD2' : (pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₅) w 2 3) z -
        pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₄) w 2 3) z) *
        (8 * (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2) * (J₃.Ω₀ z) ^ 2) =
        -pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₄) w 2 3) z *
          (8 * (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2) * (J₃.Ω₀ z) ^ 2) := by
      rw [hD2]; field_simp [hΩ₃_ne, hg22_z_ne, hdet₃_ne, h4Δ_ne]; ring
    have hmul0 : pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₅) w 2 3) z *
        (8 * (J₃.g22 z * J₃.g33 z - (J₃.g23 z) ^ 2) * (J₃.Ω₀ z) ^ 2) = 0 := by
      linarith [hD2']
    exact (mul_eq_zero.mp hmul0).resolve_right h8ΔΩ_ne
  have hd32 : pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₅) w 3 2) z = 0 := by
    rw [pderiv4_zero_ricci4_jet_symm_on_H hJ₅_3 hΩ₅_pos hg22₅_pos hdet₅_pos hz hz0 3 2]; exact hd23
  have hd33 : pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₅) w 3 3) z = 0 := by
    change J₃.g33 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₅) w 2 2) z -
      2 * J₃.g23 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₅) w 2 3) z +
      J₃.g22 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₅) w 3 3) z = 0 at hd_tr
    rw [hd22, hd23] at hd_tr
    simp only [mul_zero, sub_self, zero_add] at hd_tr
    exact (mul_eq_zero.mp hd_tr).resolve_left hg22_z_ne
  fin_cases μ <;> fin_cases ν <;> (try contradiction)
  · exact hd11
  · exact hd12
  · exact hd13
  · exact hd21
  · exact hd22
  · exact hd23
  · exact hd31
  · exact hd32
  · exact hd33

/-! #### Stage 6 & Stages 7–8 (`J₆` and `J`, solving `w2, b32, b33, tau3`) -/

def stage6ODE_F4 (J₅ : DoubleNullJetData4) (z : Vec4) (_ : Fin 1) : ℝ :=
  (1 / 2 : ℝ) * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₅) w 0 1) (projH4 z)

def stage6ODE_y0 (I : VacuumJetInitialData4) (z : Vec4) (_ : Fin 1) : ℝ :=
  I.w2_init (projH4 z)

def stage6SolW2 {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    (I : VacuumJetInitialData4) (J₅ : DoubleNullJetData4)
    (hJ₅ : JetDataContDiffOn4 3 v_lo v_hi J₅)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₅.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₅.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₅.g22 w * J₅.g33 w - (J₅.g23 w) ^ 2) :
    Vec4 → Fin 1 → ℝ :=
  have hF : ContinuousOn (stage6ODE_F4 J₅) (cylH4 v_lo v_hi) :=
    continuousOn_pi.mpr fun _ =>
      ((contDiffOn_const (c := (1 / 2 : ℝ))).mul
        (contDiffOn_pderiv4_zero_ricci4_jet_projH4 0 hJ₅ hΩ₀_pos hg22_pos hdet0_pos 0 1)).continuousOn
  solveLinearVODE hv₀ (hA := (continuousOn_const : ContinuousOn zeroFin1ODE_A4 _))
    hF (stage6ODE_y0 I)

def solveVacuumStage6 {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    (I : VacuumJetInitialData4) (J₅ : DoubleNullJetData4)
    (hJ₅ : JetDataContDiffOn4 3 v_lo v_hi J₅)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₅.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₅.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₅.g22 w * J₅.g33 w - (J₅.g23 w) ^ 2) :
    DoubleNullJetData4 where
  Ω₀ := J₅.Ω₀
  g22 := J₅.g22
  g23 := J₅.g23
  g33 := J₅.g33
  b12 := J₅.b12
  b13 := J₅.b13
  k22 := J₅.k22
  k23 := J₅.k23
  k33 := J₅.k33
  w1 := J₅.w1
  b22 := J₅.b22
  b23 := J₅.b23
  h22 := J₅.h22
  h23 := J₅.h23
  h33 := J₅.h33
  w2 z := stage6SolW2 hv₀ I J₅ hJ₅ hΩ₀_pos hg22_pos hdet0_pos z 0
  b32 := fun _ => 0
  b33 := fun _ => 0
  tau3 := fun _ => 0

def solveVacuumStage78 (J₆ : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀ := J₆.Ω₀
  g22 := J₆.g22
  g23 := J₆.g23
  g33 := J₆.g33
  b12 := J₆.b12
  b13 := J₆.b13
  k22 := J₆.k22
  k23 := J₆.k23
  k33 := J₆.k33
  w1 := J₆.w1
  b22 := J₆.b22
  b23 := J₆.b23
  h22 := J₆.h22
  h23 := J₆.h23
  h33 := J₆.h33
  w2 := J₆.w2
  b32 z :=
    -4 * (J₆.Ω₀ z) ^ 2 *
      (J₆.g33 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 2) (projH4 z) -
       J₆.g23 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 3) (projH4 z)) /
      (J₆.g22 z * J₆.g33 z - (J₆.g23 z) ^ 2)
  b33 z :=
    -4 * (J₆.Ω₀ z) ^ 2 *
      (-J₆.g23 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 2) (projH4 z) +
       J₆.g22 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 3) (projH4 z)) /
      (J₆.g22 z * J₆.g33 z - (J₆.g23 z) ^ 2)
  tau3 z := 2 * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 0) (projH4 z)

/-- **Complete 8-Stage Double-Null Characteristic Vacuum `u`-Jet Solver**:
Constructs a `C^r` (`r ≥ 3`) `DoubleNullJetData4` on `cylH4 v_lo v_hi` from `C^{r + 17}` tangential
Stage-0 data `(Ω₀, g22, g23, g33)` and single-sphere initial slice data at `v = v₀`. -/
def solveDoubleNullVacuumJet {r : ℕ} {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    (I : VacuumJetInitialData4)
    (hI : VacuumJetInitialContDiffOn4 (r + 17) v_lo v_hi I)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < I.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < I.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < I.g22 w * I.g33 w - (I.g23 w) ^ 2) :
    DoubleNullJetData4 :=
  let J₀ := solveVacuumStage0 I
  have hΩ_p : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₀.Ω₀ w :=
    fun w hw => hΩ₀_pos _ (projH4_mem_cylH4.mpr hw)
  have hg22_p : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₀.g22 w :=
    fun w hw => hg22_pos _ (projH4_mem_cylH4.mpr hw)
  have hdet_p : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₀.g22 w * J₀.g33 w - (J₀.g23 w) ^ 2 :=
    fun w hw => hdet0_pos _ (projH4_mem_cylH4.mpr hw)
  have hJ₀_proj : ∀ z : Vec4,
      J₀.Ω₀ (projH4 z) = J₀.Ω₀ z ∧ J₀.g22 (projH4 z) = J₀.g22 z ∧
      J₀.g23 (projH4 z) = J₀.g23 z ∧ J₀.g33 (projH4 z) = J₀.g33 z :=
    fun z => ⟨congr_arg I.Ω₀ (projH4_idem z), congr_arg I.g22 (projH4_idem z),
      congr_arg I.g23 (projH4_idem z), congr_arg I.g33 (projH4_idem z)⟩
  have hJ₀_s : JetDataContDiffOn4 (r + 17) v_lo v_hi J₀ := contDiffOn_solveVacuumStage0 hI
  have hJ₀_2 : JetDataContDiffOn4 2 v_lo v_hi J₀ := hJ₀_s.of_le (by omega)
  let J₁ := solveVacuumStage1 hv₀ I J₀ hJ₀_2 hΩ_p hg22_p hdet_p
  have hJ₁_s : JetDataContDiffOn4 (r + 15) v_lo v_hi J₁ :=
    (solveVacuumStage1_spec (s := r + 15) hv₀ hJ₀_2 hJ₀_s
      ((hI.of_le (by omega)).hb12_init) ((hI.of_le (by omega)).hb13_init)
      hΩ_p hg22_p hdet_p rfl hJ₀_proj).1
  have hJ₁_2 : JetDataContDiffOn4 2 v_lo v_hi J₁ := hJ₁_s.of_le (by omega)
  let J₂ := solveVacuumStage2 hv₀ I J₁ hJ₁_2 hΩ_p hg22_p hdet_p
  have hJ₂_s : JetDataContDiffOn4 (r + 13) v_lo v_hi J₂ :=
    (solveVacuumStage2_spec (s := r + 13) hv₀ hJ₁_2 hJ₁_s
      ((hI.of_le (by omega)).hk22_init) ((hI.of_le (by omega)).hk23_init)
      ((hI.of_le (by omega)).hk33_init) hΩ_p hg22_p hdet_p rfl).1
  have hJ₂_2 : JetDataContDiffOn4 2 v_lo v_hi J₂ := hJ₂_s.of_le (by omega)
  let J₃ := solveVacuumStage3 hv₀ I J₂ hJ₂_2 hΩ_p hg22_p hdet_p
  have hJ₃_s : JetDataContDiffOn4 (r + 11) v_lo v_hi J₃ :=
    (solveVacuumStage3_spec (s := r + 11) hv₀ hJ₂_2 hJ₂_s
      ((hI.of_le (by omega)).hw1_init) hΩ_p hg22_p hdet_p rfl).1
  have hJ₃_2 : JetDataContDiffOn4 2 v_lo v_hi J₃ := hJ₃_s.of_le (by omega)
  let J₄ := solveVacuumStage4 J₃
  have hJ₄_3 : JetDataContDiffOn4 3 v_lo v_hi J₄ :=
    ((contDiffOn_solveVacuumStage4 (s := r + 9) hJ₃_s hΩ_p hg22_p hdet_p).1).of_le (by omega)
  let J₅ := solveVacuumStage5 hv₀ I J₃ J₄ hJ₃_2 hJ₄_3 hΩ_p hg22_p hdet_p hΩ_p hg22_p hdet_p
  have hJ₅_s : JetDataContDiffOn4 (r + 6) v_lo v_hi J₅ :=
    (solveVacuumStage5_spec (s := r + 6) hv₀ hJ₃_2 hJ₃_s
      ((hI.of_le (by omega)).hh22_init) ((hI.of_le (by omega)).hh23_init)
      hΩ_p hg22_p hdet_p rfl hJ₀_proj).1
  have hJ₅_3 : JetDataContDiffOn4 3 v_lo v_hi J₅ := hJ₅_s.of_le (by omega)
  let J₆ := solveVacuumStage6 hv₀ I J₅ hJ₅_3 hΩ_p hg22_p hdet_p
  solveVacuumStage78 J₆

/-- **Main Existence & Finite-Regularity Specification of `solveDoubleNullVacuumJet`**:
If `r ≥ 3`, `I` is `C^{r + 17}` on `cylH4 v_lo v_hi`, `(Ω₀, g22, g23, g33)` is positive-definite,
and Stage-0 satisfies the Raychaudhuri constraint `Ric_{1 1}(0) = 0` on `{u = 0} ∩ cylH4 v_lo v_hi`,
then `J = solveDoubleNullVacuumJet hv₀ I hI hΩ₀_pos hg22_pos hdet0_pos` satisfies:
1. `JetDataContDiffOn4 r v_lo v_hi J` (`C^r` ambient 4D double-null metric),
2. `u`-independence (`f (projH4 z) = f z`) of all 19 coefficient fields of `J`,
3. exact Stage-0 tangential agreement on `{u = 0}` and exact slice initial data agreement at
   `{u = 0, v = v₀}`,
4. **all 10 components of `ricci4 (jetDoubleNullMetric4 J) z μ ν = 0`** on `{u = 0} ∩ cylH4 v_lo v_hi`,
5. **all 40 components of `covDerivRicci4 (jetDoubleNullMetric4 J) z α μ ν = 0`** on
   `{u = 0} ∩ cylH4 v_lo v_hi`. -/
theorem solveDoubleNullVacuumJet_spec {r : ℕ} (hr : 3 ≤ r)
    {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    (I : VacuumJetInitialData4)
    (hI : VacuumJetInitialContDiffOn4 (r + 17) v_lo v_hi I)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < I.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < I.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < I.g22 w * I.g33 w - (I.g23 w) ^ 2)
    (hRay : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ricci4 (jetDoubleNullMetric4 (solveVacuumStage0 I)) w 1 1 = 0) :
    let J := solveDoubleNullVacuumJet hv₀ I hI hΩ₀_pos hg22_pos hdet0_pos
    JetDataContDiffOn4 r v_lo v_hi J ∧
    (∀ z : Vec4,
      J.Ω₀ z = I.Ω₀ (projH4 z) ∧ J.g22 z = I.g22 (projH4 z) ∧
      J.g23 z = I.g23 (projH4 z) ∧ J.g33 z = I.g33 (projH4 z)) ∧
    (∀ z : Vec4,
      J.b12 (projH4 z) = J.b12 z ∧ J.b13 (projH4 z) = J.b13 z ∧
      J.k22 (projH4 z) = J.k22 z ∧ J.k23 (projH4 z) = J.k23 z ∧ J.k33 (projH4 z) = J.k33 z ∧
      J.w1 (projH4 z) = J.w1 z ∧
      J.b22 (projH4 z) = J.b22 z ∧ J.b23 (projH4 z) = J.b23 z ∧
      J.h22 (projH4 z) = J.h22 z ∧ J.h23 (projH4 z) = J.h23 z ∧ J.h33 (projH4 z) = J.h33 z ∧
      J.w2 (projH4 z) = J.w2 z ∧
      J.b32 (projH4 z) = J.b32 z ∧ J.b33 (projH4 z) = J.b33 z ∧ J.tau3 (projH4 z) = J.tau3 z) ∧
    (∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → z 1 = v₀ →
      J.b12 z = I.b12_init z ∧ J.b13 z = I.b13_init z ∧
      J.k22 z = I.k22_init z ∧ J.k23 z = I.k23_init z ∧ J.k33 z = I.k33_init z ∧
      J.w1 z = I.w1_init z ∧
      J.h22 z = I.h22_init z ∧ J.h23 z = I.h23_init z ∧
      J.w2 z = I.w2_init z) ∧
    (∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → ∀ μ ν : Fin 4,
      ricci4 (jetDoubleNullMetric4 J) z μ ν = 0) ∧
    (∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → ∀ α μ ν : Fin 4,
      covDerivRicci4 (jetDoubleNullMetric4 J) z α μ ν = 0) := by
  let J₀ := solveVacuumStage0 I
  have hΩ_p : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₀.Ω₀ w :=
    fun w hw => hΩ₀_pos _ (projH4_mem_cylH4.mpr hw)
  have hg22_p : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₀.g22 w :=
    fun w hw => hg22_pos _ (projH4_mem_cylH4.mpr hw)
  have hdet_p : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₀.g22 w * J₀.g33 w - (J₀.g23 w) ^ 2 :=
    fun w hw => hdet0_pos _ (projH4_mem_cylH4.mpr hw)
  have hJ₀_s : JetDataContDiffOn4 (r + 17) v_lo v_hi J₀ := contDiffOn_solveVacuumStage0 hI
  have hJ₀_2 : JetDataContDiffOn4 2 v_lo v_hi J₀ := hJ₀_s.of_le (by omega)
  have hJ₀_proj : ∀ z : Vec4,
      J₀.Ω₀ (projH4 z) = J₀.Ω₀ z ∧ J₀.g22 (projH4 z) = J₀.g22 z ∧
      J₀.g23 (projH4 z) = J₀.g23 z ∧ J₀.g33 (projH4 z) = J₀.g33 z :=
    fun z => ⟨congr_arg I.Ω₀ (projH4_idem z), congr_arg I.g22 (projH4_idem z),
      congr_arg I.g23 (projH4_idem z), congr_arg I.g33 (projH4_idem z)⟩
  -- Stage 1:
  let J₁ := solveVacuumStage1 hv₀ I J₀ hJ₀_2 hΩ_p hg22_p hdet_p
  obtain ⟨hJ₁_s, _, hproj1, hinit1, hRic1_imp⟩ :=
    solveVacuumStage1_spec (s := r + 15) hv₀ hJ₀_2 hJ₀_s
      ((hI.of_le (by omega)).hb12_init) ((hI.of_le (by omega)).hb13_init)
      hΩ_p hg22_p hdet_p rfl hJ₀_proj
  have hRic1 := hRic1_imp (by omega) hRay
  have hJ₁_2 : JetDataContDiffOn4 2 v_lo v_hi J₁ := hJ₁_s.of_le (by omega)
  -- Stage 2:
  let J₂ := solveVacuumStage2 hv₀ I J₁ hJ₁_2 hΩ_p hg22_p hdet_p
  obtain ⟨hJ₂_s, _, hto2_2, hproj2, hinit2, hRic2_imp⟩ :=
    solveVacuumStage2_spec (s := r + 13) hv₀ hJ₁_2 hJ₁_s
      ((hI.of_le (by omega)).hk22_init) ((hI.of_le (by omega)).hk23_init)
      ((hI.of_le (by omega)).hk33_init) hΩ_p hg22_p hdet_p rfl
  have hRic2 := hRic2_imp (by omega) hRic1
  have hJ₂_2 : JetDataContDiffOn4 2 v_lo v_hi J₂ := hJ₂_s.of_le (by omega)
  -- Stage 3:
  let J₃ := solveVacuumStage3 hv₀ I J₂ hJ₂_2 hΩ_p hg22_p hdet_p
  obtain ⟨hJ₃_s, _, hto3_3, hproj3, hinit3, hRic3_imp⟩ :=
    solveVacuumStage3_spec (s := r + 11) hv₀ hJ₂_2 hJ₂_s
      ((hI.of_le (by omega)).hw1_init) hΩ_p hg22_p hdet_p hto2_2
  have hRic3 := hRic3_imp (by omega) hRic2
  have hJ₃_2 : JetDataContDiffOn4 2 v_lo v_hi J₃ := hJ₃_s.of_le (by omega)
  -- Stages 4 & 5:
  let J₄ := solveVacuumStage4 J₃
  have hJ₄_3 : JetDataContDiffOn4 3 v_lo v_hi J₄ :=
    ((contDiffOn_solveVacuumStage4 (s := r + 9) hJ₃_s hΩ_p hg22_p hdet_p).1).of_le (by omega)
  let J₅ := solveVacuumStage5 hv₀ I J₃ J₄ hJ₃_2 hJ₄_3 hΩ_p hg22_p hdet_p hΩ_p hg22_p hdet_p
  obtain ⟨hJ₅_s, hto5_3, _, hto5_5, hproj5, hinit5, hRic5_imp⟩ :=
    solveVacuumStage5_spec (s := r + 6) hv₀ hJ₃_2 hJ₃_s
      ((hI.of_le (by omega)).hh22_init) ((hI.of_le (by omega)).hh23_init)
      hΩ_p hg22_p hdet_p hto3_3 hJ₀_proj
  obtain ⟨hRic5, hdRic5_tan⟩ := hRic5_imp (by omega) hRic3
  have hJ₅_3 : JetDataContDiffOn4 3 v_lo v_hi J₅ := hJ₅_s.of_le (by omega)
  -- Stage 6 (`w2`):
  let J₆ := solveVacuumStage6 hv₀ I J₅ hJ₅_3 hΩ_p hg22_p hdet_p
  have hA6_s : ContDiffOn ℝ (((r + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) zeroFin1ODE_A4 (cylH4 v_lo v_hi) :=
    contDiffOn_const
  have hF6_s : ContDiffOn ℝ (((r + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) (stage6ODE_F4 J₅)
      (cylH4 v_lo v_hi) :=
    contDiffOn_vecFinField fun _ =>
      contDiffOn_const.mul
        (contDiffOn_pderiv4_zero_ricci4_jet_projH4 (r + 3) hJ₅_s hΩ_p hg22_p hdet_p 0 1)
  have hy6_s : ContDiffOn ℝ (((r + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) (stage6ODE_y0 I)
      (cylH4 v_lo v_hi) :=
    contDiffOn_vecFinField fun _ => cd_projH4 ((hI.of_le (by omega)).hw2_init)
  let W2 := solveLinearVODE hv₀ hA6_s.continuousOn hF6_s.continuousOn (stage6ODE_y0 I)
  have hW2_cd : ContDiffOn ℝ (((r + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) W2 (cylH4 v_lo v_hi) :=
    contDiffOn_solveLinearVODE hv₀ hA6_s hF6_s hy6_s
  have hJ₅_r3 := hJ₅_s.of_le (by omega : r + 3 ≤ r + 6)
  have hJ₆_s : JetDataContDiffOn4 (r + 3) v_lo v_hi J₆ :=
    ⟨hJ₅_r3.hΩ₀, hJ₅_r3.hg22, hJ₅_r3.hg23, hJ₅_r3.hg33, hJ₅_r3.hb12, hJ₅_r3.hb13,
     hJ₅_r3.hk22, hJ₅_r3.hk23, hJ₅_r3.hk33, hJ₅_r3.hw1, hJ₅_r3.hb22, hJ₅_r3.hb23,
     hJ₅_r3.hh22, hJ₅_r3.hh23, hJ₅_r3.hh33, contDiffOn_pi.mp hW2_cd 0,
     contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
  have hto6_5 : J₆.toStage5 = J₅ := rfl
  have hproj6 : ∀ z : Vec4, J₆.w2 (projH4 z) = J₆.w2 z := fun z =>
    congr_fun (solveLinearVODE_projH4 hv₀ hA6_s.continuousOn hF6_s.continuousOn
      (stage6ODE_y0 I) z) 0
  have hinit6 : ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → z 1 = v₀ → J₆.w2 z = I.w2_init z := by
    intro z hz hz0 hz1
    have hmz : mkVec4 0 v₀ (z 2) (z 3) = z := by ext i; fin_cases i <;> simp [hz0, hz1]
    have hWv := solveLinearVODE_at_v0 hv₀ hA6_s.continuousOn hF6_s.continuousOn
      (stage6ODE_y0 I) hz hz1
    rw [hmz] at hWv
    change W2 z 0 = I.w2_init z
    simpa [stage6ODE_y0, projH4_eq_self hz0] using congr_fun hWv 0
  have hJ₆_3 : JetDataContDiffOn4 3 v_lo v_hi J₆ := hJ₆_s.of_le (by omega)
  have hdRic6 : ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 →
      (∀ {μ ν : Fin 4}, μ ≠ 0 → ν ≠ 0 →
        pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w μ ν) z = 0) ∧
      pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 1) z = 0 ∧
      pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 1 0) z = 0 := by
    intro z hz hz0
    have hto6_6 : J₆.toStage6 = J₆ := rfl
    obtain ⟨hC2_tan, hC2_01⟩ :=
      pderiv4_zero_ricci4_jet_toStage6_sub_toStage5 hJ₆_3 hΩ_p hg22_p hdet_p hz hz0
    rw [hto6_6, hto6_5] at hC2_tan hC2_01
    have htan : ∀ {μ ν : Fin 4}, μ ≠ 0 → ν ≠ 0 →
        pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w μ ν) z = 0 := by
      intro μ ν hμ hν
      linarith [hC2_tan hμ hν, hdRic5_tan z hz hz0 hμ hν]
    have hpw2 := pderiv4_one_solveLinearVODE (by omega : 1 ≤ r + 3) hv₀ hA6_s hF6_s hy6_s hz 0
    change pderiv4 1 J₆.w2 z = _ at hpw2
    simp only [zeroFin1ODE_A4, _root_.zero_apply, Pi.zero_apply, zero_add,
      stage6ODE_F4, projH4_eq_self hz0] at hpw2
    have h01 : pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 1) z = 0 := by
      linarith [hC2_01, hpw2]
    have h10 : pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 1 0) z = 0 := by
      rw [pderiv4_zero_ricci4_jet_symm_on_H hJ₆_3 hΩ_p hg22_p hdet_p hz hz0 1 0]; exact h01
    exact ⟨htan, h01, h10⟩
  -- Stages 7 & 8 (`b32, b33, tau3`):
  let J := solveVacuumStage78 J₆
  change JetDataContDiffOn4 r v_lo v_hi J ∧ _
  have hJ₆_r : JetDataContDiffOn4 r v_lo v_hi J₆ := hJ₆_s.of_le (Nat.le_add_right r 3)
  have hdR6_02 := contDiffOn_pderiv4_zero_ricci4_jet_projH4 r hJ₆_s hΩ_p hg22_p hdet_p 0 2
  have hdR6_03 := contDiffOn_pderiv4_zero_ricci4_jet_projH4 r hJ₆_s hΩ_p hg22_p hdet_p 0 3
  have hdR6_00 := contDiffOn_pderiv4_zero_ricci4_jet_projH4 r hJ₆_s hΩ_p hg22_p hdet_p 0 0
  have hΔ_r := (hJ₆_r.hg22.mul hJ₆_r.hg33).sub (hJ₆_r.hg23.pow 2)
  have hΔ_ne : ∀ w ∈ cylH4 v_lo v_hi, J₀.g22 w * J₀.g33 w - (J₀.g23 w) ^ 2 ≠ 0 :=
    fun w hw => ne_of_gt (hdet_p w hw)
  have hb32_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.b32 (cylH4 v_lo v_hi) := by
    change ContDiffOn ℝ _ (fun z => -4 * (J₆.Ω₀ z) ^ 2 *
      (J₆.g33 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 2) (projH4 z) -
       J₆.g23 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 3) (projH4 z)) /
      (J₆.g22 z * J₆.g33 z - (J₆.g23 z) ^ 2)) _
    exact ((((contDiffOn_const (c := (-4 : ℝ))).mul (hJ₆_r.hΩ₀.pow 2)).mul
      ((hJ₆_r.hg33.mul hdR6_02).sub (hJ₆_r.hg23.mul hdR6_03)))).div hΔ_r hΔ_ne
  have hb33_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.b33 (cylH4 v_lo v_hi) := by
    change ContDiffOn ℝ _ (fun z => -4 * (J₆.Ω₀ z) ^ 2 *
      (-J₆.g23 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 2) (projH4 z) +
       J₆.g22 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 3) (projH4 z)) /
      (J₆.g22 z * J₆.g33 z - (J₆.g23 z) ^ 2)) _
    exact ((((contDiffOn_const (c := (-4 : ℝ))).mul (hJ₆_r.hΩ₀.pow 2)).mul
      (((hJ₆_r.hg23.neg).mul hdR6_02).add (hJ₆_r.hg22.mul hdR6_03)))).div hΔ_r hΔ_ne
  have htau3_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.tau3 (cylH4 v_lo v_hi) :=
    (contDiffOn_const (c := (2 : ℝ))).mul hdR6_00
  have hJ_cd : JetDataContDiffOn4 r v_lo v_hi J :=
    ⟨hJ₆_r.hΩ₀, hJ₆_r.hg22, hJ₆_r.hg23, hJ₆_r.hg33, hJ₆_r.hb12, hJ₆_r.hb13,
     hJ₆_r.hk22, hJ₆_r.hk23, hJ₆_r.hk33, hJ₆_r.hw1, hJ₆_r.hb22, hJ₆_r.hb23,
     hJ₆_r.hh22, hJ₆_r.hh23, hJ₆_r.hh33, hJ₆_r.hw2, hb32_cd, hb33_cd, htau3_cd⟩
  have hJ_3 : JetDataContDiffOn4 3 v_lo v_hi J := hJ_cd.of_le hr
  have hJ_2 : JetDataContDiffOn4 2 v_lo v_hi J := hJ_3.of_le (by norm_num)
  have hRic_J : ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → ∀ μ ν : Fin 4,
      ricci4 (jetDoubleNullMetric4 J) z μ ν = 0 := by
    intro z hz hz0 μ ν
    -- `J` and `J₅` share identical `toStage3`, `b22, b23, h22, h23, h33`, so Chain Step A gives equality:
    have hAJ := ricci4_jet_sub_toStage3 hJ_2 hΩ_p hg22_p hdet_p hz hz0 μ ν
    have hA5 := ricci4_jet_sub_toStage3 (hJ₅_3.of_le (by norm_num)) hΩ_p hg22_p hdet_p hz hz0 μ ν
    have htoJ3 : J.toStage3 = J₅.toStage3 := rfl
    have hfields : J.Ω₀ = J₅.Ω₀ ∧ J.g22 = J₅.g22 ∧ J.g23 = J₅.g23 ∧ J.g33 = J₅.g33 ∧
        J.b22 = J₅.b22 ∧ J.b23 = J₅.b23 ∧ J.h22 = J₅.h22 ∧ J.h23 = J₅.h23 ∧ J.h33 = J₅.h33 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [htoJ3, hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1,
      hfields.2.2.2.2.1, hfields.2.2.2.2.2.1, hfields.2.2.2.2.2.2.1,
      hfields.2.2.2.2.2.2.2.1, hfields.2.2.2.2.2.2.2.2] at hAJ
    linarith [hAJ, hA5, hRic5 z hz hz0 μ ν]
  have hcov_J : ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → ∀ α μ ν : Fin 4,
      covDerivRicci4 (jetDoubleNullMetric4 J) z α μ ν = 0 := by
    intro z hz hz0 α μ ν
    let UJ := jetDoubleNullDomain4 v_lo v_hi J
    have hΩ_J : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w := hΩ_p
    have hg22_J : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w := hg22_p
    have hdet_J : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2 := hdet_p
    have hUJ_open : IsOpen UJ := isOpen_jetDoubleNullDomain4 hJ_3
    have hz_UJ : z ∈ UJ := mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_J z hz) (hdet_J z hz)
    have hΩ_ne : J.Ω₀ z ≠ 0 := ne_of_gt (hΩ_J z hz)
    have hdet_ne : J.g22 z * J.g33 z - (J.g23 z) ^ 2 ≠ 0 := hΔ_ne z hz
    have hcov_formula := (pderiv4_zero_ricci4_bianchi_on_H hUJ_open
      (fun p q => (contDiffOn_jetDoubleNullMetric4 hJ_3 p q).mono fun _ hw => hw.1)
      (fun w hw => (isLorentzian_jetDoubleNullMetric4 hΩ_J w hw).isSymm)
      (fun _ hw => det_jetDoubleNullMetric4_ne_zero hΩ_J hw)
      (fun w hw hw0 a b => hRic_J w hw.1 hw0 a b)
      hz_UJ hz0 hΩ_ne hdet_ne (jetDoubleNullMetric4_at_zero J hz0)).1 α μ ν
    rw [hcov_formula]
    split_ifs with hα
    · -- Prove `pderiv4 0 (ricci4 (jetDoubleNullMetric4 J) · μ ν) z = 0` via Chain Step B!
      have hB := pderiv4_zero_ricci4_jet_sub_toStage6 hJ_3 hΩ_p hg22_p hdet_p hz hz0 μ ν
      have htoJ6 : J.toStage6 = J₆ := rfl
      rw [htoJ6] at hB
      obtain ⟨hd6_tan, hd6_01, hd6_10⟩ := hdRic6 z hz hz0
      have hpz : projH4 z = z := projH4_eq_self hz0
      by_cases h00 : μ = 0 ∧ ν = 0
      · rcases h00 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte] at hB
        have htau_def : J.tau3 z =
            2 * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 0) z := by
          dsimp [J, solveVacuumStage78]; rw [hpz]
        rw [htau_def] at hB
        linarith [hB]
      · simp only [h00, ↓reduceIte] at hB
        have hΩ0_ne : J₀.Ω₀ z ≠ 0 := hΩ_ne
        have hdet0_ne : J₀.g22 z * J₀.g33 z - (J₀.g23 z) ^ 2 ≠ 0 := hdet_ne
        by_cases h02 : (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0)
        · have hd6_20 : pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w μ ν) z =
              pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 2) z := by
            rcases h02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact pderiv4_zero_ricci4_jet_symm_on_H hJ₆_3 hΩ_p hg22_p hdet_p hz hz0 2 0
          simp only [h02, ↓reduceIte] at hB
          have hb32_def : J.b32 z = -4 * (J₀.Ω₀ z) ^ 2 *
              (J₀.g33 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 2) z -
               J₀.g23 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 3) z) /
              (J₀.g22 z * J₀.g33 z - (J₀.g23 z) ^ 2) := by
            dsimp [J, solveVacuumStage78]; rw [hpz]; rfl
          have hb33_def : J.b33 z = -4 * (J₀.Ω₀ z) ^ 2 *
              (-J₀.g23 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 2) z +
               J₀.g22 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 3) z) /
              (J₀.g22 z * J₀.g33 z - (J₀.g23 z) ^ 2) := by
            dsimp [J, solveVacuumStage78]; rw [hpz]; rfl
          change _ = (J₀.g22 z * J.b32 z + J₀.g23 z * J.b33 z) / (4 * (J₀.Ω₀ z) ^ 2) at hB
          rw [hb32_def, hb33_def, hd6_20, (cramer2x2_ricci_cancel hΩ0_ne hdet0_ne).1] at hB
          linarith [hB]
        · simp only [h02, ↓reduceIte] at hB
          by_cases h03 : (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)
          · have hd6_30 : pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w μ ν) z =
                pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 3) z := by
              rcases h03 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact pderiv4_zero_ricci4_jet_symm_on_H hJ₆_3 hΩ_p hg22_p hdet_p hz hz0 3 0
            simp only [h03, ↓reduceIte] at hB
            have hb32_def : J.b32 z = -4 * (J₀.Ω₀ z) ^ 2 *
                (J₀.g33 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 2) z -
                 J₀.g23 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 3) z) /
                (J₀.g22 z * J₀.g33 z - (J₀.g23 z) ^ 2) := by
              dsimp [J, solveVacuumStage78]; rw [hpz]; rfl
            have hb33_def : J.b33 z = -4 * (J₀.Ω₀ z) ^ 2 *
                (-J₀.g23 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 2) z +
                 J₀.g22 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 3) z) /
                (J₀.g22 z * J₀.g33 z - (J₀.g23 z) ^ 2) := by
              dsimp [J, solveVacuumStage78]; rw [hpz]; rfl
            change _ = (J₀.g23 z * J.b32 z + J₀.g33 z * J.b33 z) / (4 * (J₀.Ω₀ z) ^ 2) at hB
            rw [hb32_def, hb33_def, hd6_30, (cramer2x2_ricci_cancel hΩ0_ne hdet0_ne).2] at hB
            linarith [hB]
          · simp only [h03, ↓reduceIte] at hB
            have hd6_other : pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w μ ν) z = 0 := by
              by_cases hμ0 : μ = 0
              · subst hμ0
                fin_cases ν
                · exact False.elim (h00 ⟨rfl, rfl⟩)
                · exact hd6_01
                · exact False.elim (h02 (Or.inl ⟨rfl, rfl⟩))
                · exact False.elim (h03 (Or.inl ⟨rfl, rfl⟩))
              · by_cases hν0 : ν = 0
                · subst hν0
                  fin_cases μ
                  · exact False.elim (h00 ⟨rfl, rfl⟩)
                  · exact hd6_10
                  · exact False.elim (h02 (Or.inr ⟨rfl, rfl⟩))
                  · exact False.elim (h03 (Or.inr ⟨rfl, rfl⟩))
                · exact hd6_tan hμ0 hν0
            linarith [hB, hd6_other]
    · rfl
  refine ⟨hJ_cd, fun _ => ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, hRic_J, hcov_J⟩
  · intro z
    obtain ⟨hΩp, hg22p, hg23p, hg33p⟩ := hJ₀_proj z
    refine ⟨(hproj1 z).1, (hproj1 z).2, (hproj2 z).1, (hproj2 z).2.1, (hproj2 z).2.2,
      hproj3 z, (hproj5 z).1, (hproj5 z).2.1, (hproj5 z).2.2.1, (hproj5 z).2.2.2.1,
      (hproj5 z).2.2.2.2, hproj6 z, ?_, ?_, ?_⟩
    · change -4 * (J₀.Ω₀ (projH4 z)) ^ 2 *
          (J₀.g33 (projH4 z) *
            pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 2) (projH4 (projH4 z)) -
           J₀.g23 (projH4 z) *
            pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 3) (projH4 (projH4 z))) /
          (J₀.g22 (projH4 z) * J₀.g33 (projH4 z) - (J₀.g23 (projH4 z)) ^ 2) =
        -4 * (J₀.Ω₀ z) ^ 2 *
          (J₀.g33 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 2) (projH4 z) -
           J₀.g23 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 3) (projH4 z)) /
          (J₀.g22 z * J₀.g33 z - (J₀.g23 z) ^ 2)
      rw [projH4_idem, hΩp, hg22p, hg23p, hg33p]
    · change -4 * (J₀.Ω₀ (projH4 z)) ^ 2 *
          (-J₀.g23 (projH4 z) *
            pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 2) (projH4 (projH4 z)) +
           J₀.g22 (projH4 z) *
            pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 3) (projH4 (projH4 z))) /
          (J₀.g22 (projH4 z) * J₀.g33 (projH4 z) - (J₀.g23 (projH4 z)) ^ 2) =
        -4 * (J₀.Ω₀ z) ^ 2 *
          (-J₀.g23 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 2) (projH4 z) +
           J₀.g22 z * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 3) (projH4 z)) /
          (J₀.g22 z * J₀.g33 z - (J₀.g23 z) ^ 2)
      rw [projH4_idem, hΩp, hg22p, hg23p, hg33p]
    · change 2 * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 0) (projH4 (projH4 z)) =
        2 * pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J₆) w 0 0) (projH4 z)
      rw [projH4_idem]
  · intro z hz hz0 hz1
    exact ⟨(hinit1 z hz hz0 hz1).1, (hinit1 z hz hz0 hz1).2,
           (hinit2 z hz hz0 hz1).1, (hinit2 z hz hz0 hz1).2.1, (hinit2 z hz hz0 hz1).2.2,
           hinit3 z hz hz0 hz1,
           (hinit5 z hz hz0 hz1).1, (hinit5 z hz hz0 hz1).2,
           hinit6 z hz hz0 hz1⟩

end TruthMines.SubextremalKerrHorizonGluing
