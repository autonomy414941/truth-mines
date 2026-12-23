module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TruthMines.SubextremalKerrHorizonGluing.DoubleNullJetSolver
public import TruthMines.BlackHoleUniqueness.ChartPullback4

/-!
# Full 8-Stage Double-Null Characteristic Vacuum `u`-Jet Solver and Two-Jet Collar Matching

Assembles the 8-stage double-null perturbation chain from `DoubleNullJetSolver.lean` and the
zero-loss `C^r` linear `v`-transport solver `solveLinearVODE` from `NullConstraintSystem.lean`
into the complete finite-regularity characteristic vacuum `u`-jet construction along `{u = 0}`:

1. **`solveDoubleNullVacuumJet` & `solveDoubleNullVacuumJet_spec`**:
   Given `C^{r + 17}` (`r ≥ 3`) tangential Stage-0 data `(Ω₀, g22, g23, g33)` satisfying the
   Raychaudhuri equation `Ric_{1 1}(0) = 0` on `{u = 0} ∩ cylH4 v_lo v_hi` together with `C^{r + 17}`
   single-sphere initial data `(b12, b13, k22, k23, k33, w1, h22, h23, w2)` at `v = v₀ ∈ (v_lo, v_hi)`,
   explicitly constructs `J : DoubleNullJetData4` of class `C^r` on `cylH4 v_lo v_hi` such that
   `g = jetDoubleNullMetric4 J` satisfies all 10 components of `ricci4 g z μ ν = 0` and all 40
   components of `covDerivRicci4 g z α μ ν = 0` everywhere on `{u = 0} ∩ cylH4 v_lo v_hi`.
2. **Ray-open 2-jet & 3-jet ODE uniqueness, half-turn `R_π` invariance, North-South
   `stereoTransition4` compatibility, and 4D spacetime metric two-jet collar matching**.
-/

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

set_option maxHeartbeats 400000 in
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

/-! ### 3. Ray-Open Jet Uniqueness, Two-Chart / `R_π` Symmetries, and Two-Jet Collar Matching -/

/-- Locality of `ricci4` and its partial derivatives `pderiv4 α (ricci4 · μ ν)` on open sets. -/
lemma ricci4_and_pderiv4_eq_on_open {h₁ h₂ : Sym2Field4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω) (heq : ∀ y ∈ Ω, h₁ y = h₂ y) :
    (∀ w ∈ Ω, ∀ μ ν : Fin 4, ricci4 h₁ w μ ν = ricci4 h₂ w μ ν) ∧
    (∀ w ∈ Ω, ∀ α μ ν : Fin 4,
      pderiv4 α (fun y => ricci4 h₁ y μ ν) w =
        pderiv4 α (fun y => ricci4 h₂ y μ ν) w) := by
  have hp1 : ∀ y ∈ Ω, ∀ m p q : Fin 4,
      pderiv4 m (fun u => h₁ u p q) y = pderiv4 m (fun u => h₂ u p q) y := by
    intro y hy m p q
    refine pderiv4_eq_of_eventuallyEq ?_ m
    filter_upwards [hΩ.mem_nhds hy] with u hu using congr_fun (congr_fun (heq u hu) p) q
  have hchr : ∀ y ∈ Ω, ∀ σ a b : Fin 4, christoffel4 h₁ y σ a b = christoffel4 h₂ y σ a b := by
    intro y hy σ a b
    unfold christoffel4
    rw [heq y hy]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hp1 y hy a b ρ, hp1 y hy b a ρ, hp1 y hy ρ a b]
  have hp_chr : ∀ y ∈ Ω, ∀ m σ a b : Fin 4,
      pderiv4 m (fun u => christoffel4 h₁ u σ a b) y =
        pderiv4 m (fun u => christoffel4 h₂ u σ a b) y := by
    intro y hy m σ a b
    refine pderiv4_eq_of_eventuallyEq ?_ m
    filter_upwards [hΩ.mem_nhds hy] with u hu using hchr u hu σ a b
  have hriem : ∀ y ∈ Ω, ∀ r p s q : Fin 4, riemann4 h₁ y r p s q = riemann4 h₂ y r p s q := by
    intro y hy r p s q
    unfold riemann4
    rw [hp_chr y hy s r q p, hp_chr y hy q r s p]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hchr y hy r s m, hchr y hy m q p, hchr y hy r q m, hchr y hy m s p]
  have hric : ∀ w ∈ Ω, ∀ μ ν : Fin 4, ricci4 h₁ w μ ν = ricci4 h₂ w μ ν := by
    intro w hw μ ν
    unfold ricci4
    exact Finset.sum_congr rfl fun m _ => hriem w hw m μ m ν
  refine ⟨hric, fun w hw α μ ν => ?_⟩
  refine pderiv4_eq_of_eventuallyEq ?_ α
  filter_upwards [hΩ.mem_nhds hw] with y hy using hric y hy μ ν

/-- **Ray-Open Linear `v`-Transport Uniqueness**:
On any open subset `W ⊆ Vec4`, if `y₁, y₂ : Vec4 → (Fin n → ℝ)` are `C^1` on `W`, `u`-independent
on `W`, agree at `{w ∈ W | w 0 = 0 ∧ w 1 = v₀}`, and satisfy the same linear `v`-ODE
`pderiv4 1 (y · i) w = A w (y w) i + F w i` along `{w ∈ W | w 0 = 0}`, then `y₁ z = y₂ z` at every
point `z ∈ W` whose `{u = 0}` `v`-ray `s ∈ [0, 1] ↦ rayToZ4 v₀ s z` lies in `W`. -/
theorem unique_linear_v_ode_on_ray_open {n : ℕ} {v₀ : ℝ} {W : Set Vec4}
    (hW_open : IsOpen W)
    {A : Vec4 → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))} (hA : ContinuousOn A W)
    {F : Vec4 → (Fin n → ℝ)}
    {y₁ y₂ : Vec4 → (Fin n → ℝ)}
    (hy₁_cd : ContDiffOn ℝ 1 y₁ W)
    (hy₂_cd : ContDiffOn ℝ 1 y₂ W)
    (hy₁_proj : ∀ w ∈ W, y₁ (projH4 w) = y₁ w)
    (hy₂_proj : ∀ w ∈ W, y₂ (projH4 w) = y₂ w)
    (hinit : ∀ w ∈ W, w 0 = 0 → w 1 = v₀ → y₁ w = y₂ w)
    (hode₁ : ∀ w ∈ W, w 0 = 0 → ∀ i : Fin n,
      pderiv4 1 (fun u => y₁ u i) w = A w (y₁ w) i + F w i)
    (hode₂ : ∀ w ∈ W, w 0 = 0 → ∀ i : Fin n,
      pderiv4 1 (fun u => y₂ u i) w = A w (y₂ w) i + F w i)
    {z : Vec4} (hz : z ∈ W)
    (hray_W : ∀ s ∈ Icc (0 : ℝ) 1, rayToZ4 v₀ s z ∈ W) :
    y₁ z = y₂ z := by
  let γ : ℝ → Vec4 := fun s => rayToZ4 v₀ s z
  have hγ_eq : ∀ s : ℝ, γ s = mkVec4 0 v₀ (z 2) (z 3) + s • ((z 1 - v₀) • basisVec4 1) := by
    intro s; ext j; fin_cases j <;> simp [γ, rayToZ4_eq_mkVec4, basisVec4_apply]; ring
  have hγ_cont : Continuous γ := by
    rw [show γ = fun s : ℝ => mkVec4 0 v₀ (z 2) (z 3) + s • ((z 1 - v₀) • basisVec4 1) from
      funext hγ_eq]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hγ_zero : ∀ s : ℝ, (γ s) 0 = 0 := fun s => by simp [γ, rayToZ4_eq_mkVec4]
  let g : ℝ → (Fin n → ℝ) := fun s => y₁ (γ s) - y₂ (γ s)
  have hg0 : g 0 = 0 := by
    dsimp [g, γ]
    have h0W : rayToZ4 v₀ 0 z ∈ W := hray_W 0 ⟨le_rfl, zero_le_one⟩
    have h01 : (rayToZ4 v₀ 0 z) 1 = v₀ := by simp [rayToZ4_eq_mkVec4]
    rw [hinit _ h0W (hγ_zero 0) h01, sub_self]
  -- Bound `‖A (γ s)‖` on the compact interval `[0, 1]`:
  have hAγ_cont : ContinuousOn (fun s : ℝ => ‖A (γ s)‖) (Icc 0 1) :=
    continuous_norm.comp_continuousOn (hA.comp hγ_cont.continuousOn hray_W)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hAγ_cont
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM_bd : ∀ s ∈ Icc (0 : ℝ) 1, ‖A (γ s)‖ ≤ M := fun s hs =>
    le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hM₀ s hs))
      (le_max_left M₀ 0)
  let E : ℝ → ℝ := fun s => ∑ i : Fin n, (g s i) ^ 2
  have hE_nn : ∀ s : ℝ, 0 ≤ E s := fun s => Finset.sum_nonneg fun i _ => sq_nonneg (g s i)
  have hnorm_sq : ∀ v : Fin n → ℝ, ‖v‖ ≤ Real.sqrt (∑ j : Fin n, (v j) ^ 2) := by
    intro v
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j))
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i : Fin n,
      HasDerivAt (fun r => g r i) ((z 1 - v₀) * (A (γ s) (g s) i)) s := by
    intro s hs i
    have hws : γ s ∈ W := hray_W s hs
    let proj_i : (Fin n → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
    have hy1_d : DifferentiableAt ℝ (fun u => y₁ u i) (γ s) :=
      ((proj_i.contDiff.comp_contDiffOn hy₁_cd).contDiffAt (hW_open.mem_nhds hws)).differentiableAt
        one_ne_zero
    have hy2_d : DifferentiableAt ℝ (fun u => y₂ u i) (γ s) :=
      ((proj_i.contDiff.comp_contDiffOn hy₂_cd).contDiffAt (hW_open.mem_nhds hws)).differentiableAt
        one_ne_zero
    have hd_d : DifferentiableAt ℝ (fun u => y₁ u i - y₂ u i) (γ s) := hy1_d.sub hy2_d
    have hray_fd : HasFDerivAt γ
        (ContinuousLinearMap.toSpanSingleton ℝ ((z 1 - v₀) • basisVec4 1)) s := by
      rw [show γ = fun r : ℝ => mkVec4 0 v₀ (z 2) (z 3) + id r • ((z 1 - v₀) • basisVec4 1) from
        funext hγ_eq]
      have h1 := ((hasDerivAt_id s).smul_const ((z 1 - v₀) • basisVec4 1)).hasFDerivAt.const_add
        (mkVec4 0 v₀ (z 2) (z 3))
      rwa [one_smul] at h1
    have hcomp := (hd_d.hasFDerivAt.comp s hray_fd).hasDerivAt
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, map_smul, smul_eq_mul] at hcomp
    have hp_eq : fderiv ℝ (fun u => y₁ u i - y₂ u i) (γ s) (basisVec4 1) = A (γ s) (g s) i := by
      change pderiv4 1 (fun u => y₁ u i - y₂ u i) (γ s) = _
      rw [pderiv4_sub hy1_d hy2_d 1, hode₁ _ hws (hγ_zero s) i, hode₂ _ hws (hγ_zero s) i]
      have hmap : A (γ s) (y₁ (γ s) - y₂ (γ s)) i =
          A (γ s) (y₁ (γ s)) i - A (γ s) (y₂ (γ s)) i := by
        rw [map_sub]; rfl
      dsimp [g]; rw [hmap]; ring
    rwa [hp_eq] at hcomp
  let L : ℝ := 2 * |z 1 - v₀| * (n : ℝ) * M
  let φ : ℝ → ℝ := fun s => Real.exp (-L * s) * E s
  have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ
        (Real.exp (-L * s) *
          ((∑ i : Fin n, 2 * g s i * ((z 1 - v₀) * A (γ s) (g s) i)) - L * E s)) s := by
    intro s hs
    have hE_d : HasDerivAt E
        (∑ i : Fin n, 2 * g s i * ((z 1 - v₀) * A (γ s) (g s) i)) s := by
      dsimp [E]
      have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hg_deriv s hs i).pow 2
      simpa [Nat.cast_ofNat, pow_one] using hsum
    have hexp_d : HasDerivAt (fun r : ℝ => Real.exp (-L * r))
        (Real.exp (-L * s) * (-L)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-L)).exp
    exact (hexp_d.mul hE_d).congr_deriv (by ring)
  have hφ_anti : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hφ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_cc : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
      rw [(hφ_deriv s hs_cc).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (sub_nonpos.mpr ?_)
      have hterm : ∀ i : Fin n,
          2 * g s i * ((z 1 - v₀) * A (γ s) (g s) i) ≤ 2 * |z 1 - v₀| * M * E s := by
        intro i
        have h1 : |g s i| ≤ Real.sqrt (E s) := by
          have h0 := le_trans (norm_le_pi_norm (g s) i) (hnorm_sq (g s))
          simpa [Real.norm_eq_abs] using h0
        have h2 : |A (γ s) (g s) i| ≤ M * Real.sqrt (E s) := by
          have ha1 : |A (γ s) (g s) i| ≤ ‖A (γ s) (g s)‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (A (γ s) (g s)) i
          have ha2 : ‖A (γ s) (g s)‖ ≤ M * Real.sqrt (E s) :=
            le_trans (ContinuousLinearMap.le_opNorm (A (γ s)) (g s))
              (mul_le_mul (hM_bd s hs_cc) (hnorm_sq (g s)) (norm_nonneg _) hM_nn)
          exact le_trans ha1 ha2
        have habs : |2 * g s i * ((z 1 - v₀) * A (γ s) (g s) i)| ≤
            2 * |z 1 - v₀| * (M * (Real.sqrt (E s) * Real.sqrt (E s))) := by
          calc |2 * g s i * ((z 1 - v₀) * A (γ s) (g s) i)|
              = 2 * |z 1 - v₀| * (|g s i| * |A (γ s) (g s) i|) := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
            _ ≤ 2 * |z 1 - v₀| * (Real.sqrt (E s) * (M * Real.sqrt (E s))) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _))
                  (mul_nonneg (by norm_num) (abs_nonneg _))
            _ = 2 * |z 1 - v₀| * (M * (Real.sqrt (E s) * Real.sqrt (E s))) := by ring
        rw [Real.mul_self_sqrt (hE_nn s)] at habs
        exact le_trans (le_abs_self _) (by linarith [habs])
      calc (∑ i : Fin n, 2 * g s i * ((z 1 - v₀) * A (γ s) (g s) i))
          ≤ ∑ _i : Fin n, (2 * |z 1 - v₀| * M * E s) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = L * E s := by simp [L]; ring
  have hφ1_le : φ 1 ≤ φ 0 :=
    hφ_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ, E, hg0]
  have hφ1_nn : 0 ≤ φ 1 := mul_nonneg (le_of_lt (Real.exp_pos _)) (hE_nn 1)
  have hφ1_zero : φ 1 = 0 := le_antisymm (hφ0 ▸ hφ1_le) hφ1_nn
  have hE1_zero : E 1 = 0 :=
    (mul_eq_zero.mp hφ1_zero).resolve_left (ne_of_gt (Real.exp_pos _))
  have hg1_zero : ∀ i : Fin n, g 1 i = 0 := by
    intro i
    have hsq0 : (g 1 i) ^ 2 = 0 :=
      le_antisymm
        (hE1_zero ▸ Finset.single_le_sum (fun j _ => sq_nonneg (g 1 j)) (Finset.mem_univ i))
        (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  have hγ1 : γ 1 = projH4 z := by
    ext j; fin_cases j <;> simp [γ, rayToZ4_eq_mkVec4, projH4_eq_mkVec4]
  ext i
  have hgi := hg1_zero i
  dsimp [g] at hgi
  rw [hγ1, hy₁_proj z hz, hy₂_proj z hz] at hgi
  exact sub_eq_zero.mp hgi

/-! #### 3.2 Stage-by-Stage Two-Jet (`toStage6`) and Three-Jet Uniqueness on Ray-Open Sets -/

/-- `u`-independence (`f (projH4 w) = f w`) of all 19 coefficient fields of `J` on `W`. -/
def JetDataProjInvOn4 (W : Set Vec4) (J : DoubleNullJetData4) : Prop :=
  ∀ w ∈ W,
    J.Ω₀ (projH4 w) = J.Ω₀ w ∧ J.g22 (projH4 w) = J.g22 w ∧
    J.g23 (projH4 w) = J.g23 w ∧ J.g33 (projH4 w) = J.g33 w ∧
    J.b12 (projH4 w) = J.b12 w ∧ J.b13 (projH4 w) = J.b13 w ∧
    J.k22 (projH4 w) = J.k22 w ∧ J.k23 (projH4 w) = J.k23 w ∧ J.k33 (projH4 w) = J.k33 w ∧
    J.w1 (projH4 w) = J.w1 w ∧
    J.b22 (projH4 w) = J.b22 w ∧ J.b23 (projH4 w) = J.b23 w ∧
    J.h22 (projH4 w) = J.h22 w ∧ J.h23 (projH4 w) = J.h23 w ∧ J.h33 (projH4 w) = J.h33 w ∧
    J.w2 (projH4 w) = J.w2 w ∧
    J.b32 (projH4 w) = J.b32 w ∧ J.b33 (projH4 w) = J.b33 w ∧ J.tau3 (projH4 w) = J.tau3 w

/-- Agreement of the 16 two-jet (`toStage6`) fields of `J₁` and `J₂` on `W`. -/
def JetDataEqOnStage6_4 (W : Set Vec4) (J₁ J₂ : DoubleNullJetData4) : Prop :=
  ∀ w ∈ W,
    J₁.Ω₀ w = J₂.Ω₀ w ∧ J₁.g22 w = J₂.g22 w ∧ J₁.g23 w = J₂.g23 w ∧ J₁.g33 w = J₂.g33 w ∧
    J₁.b12 w = J₂.b12 w ∧ J₁.b13 w = J₂.b13 w ∧
    J₁.k22 w = J₂.k22 w ∧ J₁.k23 w = J₂.k23 w ∧ J₁.k33 w = J₂.k33 w ∧
    J₁.w1 w = J₂.w1 w ∧
    J₁.b22 w = J₂.b22 w ∧ J₁.b23 w = J₂.b23 w ∧
    J₁.h22 w = J₂.h22 w ∧ J₁.h23 w = J₂.h23 w ∧ J₁.h33 w = J₂.h33 w ∧
    J₁.w2 w = J₂.w2 w

/-- Agreement of all 19 three-jet fields of `J₁` and `J₂` on `W`. -/
def JetDataEqOn4 (W : Set Vec4) (J₁ J₂ : DoubleNullJetData4) : Prop :=
  ∀ w ∈ W,
    J₁.Ω₀ w = J₂.Ω₀ w ∧ J₁.g22 w = J₂.g22 w ∧ J₁.g23 w = J₂.g23 w ∧ J₁.g33 w = J₂.g33 w ∧
    J₁.b12 w = J₂.b12 w ∧ J₁.b13 w = J₂.b13 w ∧
    J₁.k22 w = J₂.k22 w ∧ J₁.k23 w = J₂.k23 w ∧ J₁.k33 w = J₂.k33 w ∧
    J₁.w1 w = J₂.w1 w ∧
    J₁.b22 w = J₂.b22 w ∧ J₁.b23 w = J₂.b23 w ∧
    J₁.h22 w = J₂.h22 w ∧ J₁.h23 w = J₂.h23 w ∧ J₁.h33 w = J₂.h33 w ∧
    J₁.w2 w = J₂.w2 w ∧
    J₁.b32 w = J₂.b32 w ∧ J₁.b33 w = J₂.b33 w ∧ J₁.tau3 w = J₂.tau3 w

lemma jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 {W : Set Vec4}
    (hW_proj : ∀ u ∈ W, projH4 u ∈ W)
    {J₁ J₂ : DoubleNullJetData4} (heq : JetDataEqOn4 W J₁ J₂) :
    ∀ u ∈ W, jetDoubleNullMetric4 J₁ u = jetDoubleNullMetric4 J₂ u := by
  intro u hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
    heq (projH4 u) (hW_proj u hu)
  ext μ ν
  simp only [jetDoubleNullMetric4, doubleNullMetric4, jetOmega4, jetBeta2, jetBeta3,
    jetGamma22, jetGamma23, jetGamma33,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

/-- **Master Ray-Open Two-Jet (`toStage6`, 16-Field) Uniqueness**:
If `J₁, J₂` are `C^3` on `cylH4 v_lo v_hi` with positive Stage-0 `(Ω₀, g22, Δ₀)`, and on a
`projH4`-closed, ray-closed open set `W ⊆ cylH4 v_lo v_hi` they are `u`-independent, share Stage-0
`(Ω₀, g22, g23, g33)`, agree on `(b12, b13, k22, k23, k33, w1, h22, h23, w2)` at `{u = 0, v = v₀}`,
and satisfy `Ric = 0` and `∂_u Ric_{2 2} = ∂_u Ric_{2 3} = ∂_u Ric_{0 1} = 0` along `{w ∈ W | w 0 = 0}`,
then all 16 two-jet fields (`toStage6`) of `J₁` and `J₂` coincide everywhere on `W`. -/
theorem unique_doubleNullJet_toStage6_on_ray_open {v_lo v_hi v₀ : ℝ}
    {W : Set Vec4} (hW_open : IsOpen W) (hW_sub : W ⊆ cylH4 v_lo v_hi)
    (hW_proj : ∀ u ∈ W, projH4 u ∈ W)
    (hW_ray : ∀ z ∈ W, ∀ s ∈ Icc (0 : ℝ) 1, rayToZ4 v₀ s z ∈ W)
    {J₁ J₂ : DoubleNullJetData4}
    (hJ₁_3 : JetDataContDiffOn4 3 v_lo v_hi J₁)
    (hJ₂_3 : JetDataContDiffOn4 3 v_lo v_hi J₂)
    (hΩ₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.Ω₀ w)
    (hg22₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w)
    (hdet₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2)
    (hΩ₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.Ω₀ w)
    (hg22₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w)
    (hdet₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2)
    (hproj₁ : JetDataProjInvOn4 W J₁)
    (hproj₂ : JetDataProjInvOn4 W J₂)
    (hstage0 : ∀ w ∈ W,
      J₁.Ω₀ w = J₂.Ω₀ w ∧ J₁.g22 w = J₂.g22 w ∧ J₁.g23 w = J₂.g23 w ∧ J₁.g33 w = J₂.g33 w)
    (hinit : ∀ w ∈ W, w 0 = 0 → w 1 = v₀ →
      J₁.b12 w = J₂.b12 w ∧ J₁.b13 w = J₂.b13 w ∧
      J₁.k22 w = J₂.k22 w ∧ J₁.k23 w = J₂.k23 w ∧ J₁.k33 w = J₂.k33 w ∧
      J₁.w1 w = J₂.w1 w ∧
      J₁.h22 w = J₂.h22 w ∧ J₁.h23 w = J₂.h23 w ∧
      J₁.w2 w = J₂.w2 w)
    (hRic₁ : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J₁) w μ ν = 0)
    (hRic₂ : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J₂) w μ ν = 0)
    (hdRic₁ : ∀ w ∈ W, w 0 = 0 →
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₁) u 2 2) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₁) u 2 3) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₁) u 0 1) w = 0)
    (hdRic₂ : ∀ w ∈ W, w 0 = 0 →
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₂) u 2 2) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₂) u 2 3) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₂) u 0 1) w = 0) :
    JetDataEqOnStage6_4 W J₁ J₂ := by
  have hJ₁_2 : JetDataContDiffOn4 2 v_lo v_hi J₁ := hJ₁_3.of_le (by norm_num)
  have hJ₂_2 : JetDataContDiffOn4 2 v_lo v_hi J₂ := hJ₂_3.of_le (by norm_num)
  have hJ₁_1 : JetDataContDiffOn4 1 v_lo v_hi J₁ := hJ₁_3.of_le (by norm_num)
  have hJ₂_1 : JetDataContDiffOn4 1 v_lo v_hi J₂ := hJ₂_3.of_le (by norm_num)
  -- Helper: Stage-0 derivatives `pderiv4 1` of `(Ω₀, g22, g23, g33)` agree on `W`:
  have hp_s0 : ∀ w ∈ W,
      pderiv4 1 J₁.Ω₀ w = pderiv4 1 J₂.Ω₀ w ∧
      pderiv4 1 J₁.g22 w = pderiv4 1 J₂.g22 w ∧
      pderiv4 1 J₁.g23 w = pderiv4 1 J₂.g23 w ∧
      pderiv4 1 J₁.g33 w = pderiv4 1 J₂.g33 w := by
    intro w hw
    refine ⟨pderiv4_eq_of_eventuallyEq (by filter_upwards [hW_open.mem_nhds hw] with u hu using (hstage0 u hu).1) 1,
            pderiv4_eq_of_eventuallyEq (by filter_upwards [hW_open.mem_nhds hw] with u hu using (hstage0 u hu).2.1) 1,
            pderiv4_eq_of_eventuallyEq (by filter_upwards [hW_open.mem_nhds hw] with u hu using (hstage0 u hu).2.2.1) 1,
            pderiv4_eq_of_eventuallyEq (by filter_upwards [hW_open.mem_nhds hw] with u hu using (hstage0 u hu).2.2.2) 1⟩
  -- Stage 0 metrics agree on `W`:
  have hmet0 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage0 u = jetDoubleNullMetric4 J₂.toStage0 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
      exact ⟨h1, h2, h3, h4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hR0_eq := (ricci4_and_pderiv4_eq_on_open hW_open hmet0).1
  -- Stage 1 (`b12, b13`) via `y(w) = (stage1P2 J w, stage1P3 J w)`:
  have hb1_eq : ∀ z ∈ W, J₁.b12 z = J₂.b12 z ∧ J₁.b13 z = J₂.b13 z := by
    let y₁ : Vec4 → (Fin 2 → ℝ) := fun w i => if i = 0 then stage1P2 J₁ w else stage1P3 J₁ w
    let y₂ : Vec4 → (Fin 2 → ℝ) := fun w i => if i = 0 then stage1P2 J₂ w else stage1P3 J₂ w
    have hy₁_cd : ContDiffOn ℝ 1 y₁ W :=
      (contDiffOn_pi.mpr fun i => by
        fin_cases i <;> simp only [y₁, stage1P2, stage1P3, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
        · exact ((hJ₁_1.hg22.mul hJ₁_1.hb12).add (hJ₁_1.hg23.mul hJ₁_1.hb13)).neg
        · exact ((hJ₁_1.hg23.mul hJ₁_1.hb12).add (hJ₁_1.hg33.mul hJ₁_1.hb13)).neg).mono hW_sub
    have hy₂_cd : ContDiffOn ℝ 1 y₂ W :=
      (contDiffOn_pi.mpr fun i => by
        fin_cases i <;> simp only [y₂, stage1P2, stage1P3, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
        · exact ((hJ₂_1.hg22.mul hJ₂_1.hb12).add (hJ₂_1.hg23.mul hJ₂_1.hb13)).neg
        · exact ((hJ₂_1.hg23.mul hJ₂_1.hb12).add (hJ₂_1.hg33.mul hJ₂_1.hb13)).neg).mono hW_sub
    have hA1_c : ContinuousOn (stage1ODE_A4 J₁.Ω₀ J₁.g22 J₁.g23 J₁.g33) W :=
      (contDiffOn_stage1ODE_A4 0 (hJ₁_2.hΩ₀.of_le (by norm_num)) (hJ₁_2.hg22.of_le (by norm_num))
        (hJ₁_2.hg23.of_le (by norm_num)) (hJ₁_2.hg33.of_le (by norm_num))
        hΩ₁_pos hdet₁_pos).continuousOn.mono hW_sub
    have hy_eq : ∀ z ∈ W, y₁ z = y₂ z := fun z hz =>
      unique_linear_v_ode_on_ray_open hW_open hA1_c (F := stage1ODE_F4 J₁.toStage0)
        hy₁_cd hy₂_cd
        (fun w hw => by
          obtain ⟨_, hg22, hg23, hg33, hb12, hb13, _⟩ := hproj₁ w hw
          ext i; fin_cases i <;> simp [y₁, stage1P2, stage1P3, hg22, hg23, hg33, hb12, hb13])
        (fun w hw => by
          obtain ⟨_, hg22, hg23, hg33, hb12, hb13, _⟩ := hproj₂ w hw
          ext i; fin_cases i <;> simp [y₂, stage1P2, stage1P3, hg22, hg23, hg33, hb12, hb13])
        (fun w hw hw0 hw1 => by
          obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
          obtain ⟨hb12, hb13, _⟩ := hinit w hw hw0 hw1
          ext i; fin_cases i <;> simp [y₁, y₂, stage1P2, stage1P3, h2, h3, h4, hb12, hb13])
        (fun w hw hw0 i => by
          have hwc := hW_sub hw
          have hΩ_ne : J₁.Ω₀ w ≠ 0 := ne_of_gt (hΩ₁_pos w hwc)
          have h4Ω_ne : 4 * (J₁.Ω₀ w) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
          obtain ⟨_, hE12, hE13⟩ :=
            ricci4_jet_toStage1_sub_toStage0 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0
          have h12 : ricci4 (jetDoubleNullMetric4 J₁.toStage1) w 1 2 = 0 := by
            have h2 := ricci4_jet_toStage2_sub_toStage1 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0 (μ := 1) (ν := 2) (by decide) (by decide)
            have h3 := (ricci4_jet_toStage3_sub_toStage2 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0).1 (μ := 1) (ν := 2) (by decide) (by decide)
            have h4 := ricci4_jet_sub_toStage3 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 1 2
            simp only [stage2RicOp, Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
              ↓reduceIte] at h2 h4
            linarith [h2, h3, h4, hRic₁ w hw hw0 1 2]
          have h13 : ricci4 (jetDoubleNullMetric4 J₁.toStage1) w 1 3 = 0 := by
            have h2 := ricci4_jet_toStage2_sub_toStage1 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0 (μ := 1) (ν := 3) (by decide) (by decide)
            have h3 := (ricci4_jet_toStage3_sub_toStage2 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0).1 (μ := 1) (ν := 3) (by decide) (by decide)
            have h4 := ricci4_jet_sub_toStage3 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 1 3
            simp only [stage2RicOp, Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
              ↓reduceIte] at h2 h4
            linarith [h2, h3, h4, hRic₁ w hw hw0 1 3]
          rw [h12] at hE12; rw [h13] at hE13
          have hpz : projH4 w = w := projH4_eq_self hw0
          have hΩ0 : J₁.toStage0.Ω₀ = J₁.Ω₀ := rfl
          fin_cases i <;>
            simp only [y₁, stage1ODE_A4, matFinCLMField_apply, Fin.sum_univ_two, stage1Drift4,
              stage1ODE_F4, hΩ0, Fin.zero_eta, Fin.mk_one, Fin.isValue,
              Fin.reduceEq, ↓reduceIte, hpz, mul_zero, zero_mul, add_zero, zero_add]
          · change pderiv4 1 (stage1P2 J₁) w = _
            have hmul := congr_arg (fun x => (4 * (J₁.Ω₀ w) ^ 2) * x) hE12
            rw [← mul_assoc, mul_one_div_cancel h4Ω_ne, one_mul] at hmul
            linear_combination -hmul
          · change pderiv4 1 (stage1P3 J₁) w = _
            have hmul := congr_arg (fun x => (4 * (J₁.Ω₀ w) ^ 2) * x) hE13
            rw [← mul_assoc, mul_one_div_cancel h4Ω_ne, one_mul] at hmul
            linear_combination -hmul)
        (fun w hw hw0 i => by
          have hwc := hW_sub hw
          obtain ⟨hsΩ, hsg22, hsg23, hsg33⟩ := hstage0 w hw
          obtain ⟨hdΩ, hdg22, hdg23, hdg33⟩ := hp_s0 w hw
          have hΩ_ne : J₂.Ω₀ w ≠ 0 := ne_of_gt (hΩ₂_pos w hwc)
          have h4Ω_ne : 4 * (J₂.Ω₀ w) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
          obtain ⟨_, hE12, hE13⟩ :=
            ricci4_jet_toStage1_sub_toStage0 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0
          have h12 : ricci4 (jetDoubleNullMetric4 J₂.toStage1) w 1 2 = 0 := by
            have h2 := ricci4_jet_toStage2_sub_toStage1 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0 (μ := 1) (ν := 2) (by decide) (by decide)
            have h3 := (ricci4_jet_toStage3_sub_toStage2 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0).1 (μ := 1) (ν := 2) (by decide) (by decide)
            have h4 := ricci4_jet_sub_toStage3 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 1 2
            simp only [stage2RicOp, Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
              ↓reduceIte] at h2 h4
            linarith [h2, h3, h4, hRic₂ w hw hw0 1 2]
          have h13 : ricci4 (jetDoubleNullMetric4 J₂.toStage1) w 1 3 = 0 := by
            have h2 := ricci4_jet_toStage2_sub_toStage1 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0 (μ := 1) (ν := 3) (by decide) (by decide)
            have h3 := (ricci4_jet_toStage3_sub_toStage2 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0).1 (μ := 1) (ν := 3) (by decide) (by decide)
            have h4 := ricci4_jet_sub_toStage3 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 1 3
            simp only [stage2RicOp, Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
              ↓reduceIte] at h2 h4
            linarith [h2, h3, h4, hRic₂ w hw hw0 1 3]
          rw [h12, ← hR0_eq w hw 1 2] at hE12
          rw [h13, ← hR0_eq w hw 1 3] at hE13
          have hpz : projH4 w = w := projH4_eq_self hw0
          have hΩ0 : J₁.toStage0.Ω₀ = J₁.Ω₀ := rfl
          fin_cases i <;>
            simp only [y₂, stage1ODE_A4, matFinCLMField_apply, Fin.sum_univ_two, stage1Drift4,
              stage1ODE_F4, hΩ0, Fin.zero_eta, Fin.mk_one, Fin.isValue,
              Fin.reduceEq, ↓reduceIte, hpz, mul_zero, zero_mul, add_zero, zero_add,
              hsΩ, hsg22, hsg23, hsg33, hdΩ, hdg22, hdg23, hdg33]
          · change pderiv4 1 (stage1P2 J₂) w = _
            have hmul := congr_arg (fun x => (4 * (J₂.Ω₀ w) ^ 2) * x) hE12
            rw [← mul_assoc, mul_one_div_cancel h4Ω_ne, one_mul] at hmul
            linear_combination -hmul
          · change pderiv4 1 (stage1P3 J₂) w = _
            have hmul := congr_arg (fun x => (4 * (J₂.Ω₀ w) ^ 2) * x) hE13
            rw [← mul_assoc, mul_one_div_cancel h4Ω_ne, one_mul] at hmul
            linear_combination -hmul)
        hz (hW_ray z hz)
    intro z hz
    have h0 := congr_fun (hy_eq z hz) 0
    have h1 := congr_fun (hy_eq z hz) 1
    dsimp [y₁, y₂, stage1P2, stage1P3] at h0 h1
    obtain ⟨_, hg22, hg23, hg33⟩ := hstage0 z hz
    rw [hg22, hg23] at h0; rw [hg23, hg33] at h1
    have hdet_ne : J₂.g22 z * J₂.g33 z - (J₂.g23 z) ^ 2 ≠ 0 := ne_of_gt (hdet₂_pos z (hW_sub hz))
    have hb12_mul : (J₂.g22 z * J₂.g33 z - (J₂.g23 z) ^ 2) * (J₁.b12 z - J₂.b12 z) = 0 := by
      linear_combination -(J₂.g33 z) * h0 + (J₂.g23 z) * h1
    have hb13_mul : (J₂.g22 z * J₂.g33 z - (J₂.g23 z) ^ 2) * (J₁.b13 z - J₂.b13 z) = 0 := by
      linear_combination (J₂.g23 z) * h0 - (J₂.g22 z) * h1
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hb12_mul).resolve_left hdet_ne),
           sub_eq_zero.mp ((mul_eq_zero.mp hb13_mul).resolve_left hdet_ne)⟩
  -- Stage 1 metrics agree on `W`:
  have hmet1 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage1 u = jetDoubleNullMetric4 J₂.toStage1 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
      obtain ⟨h5, h6⟩ := hb1_eq w hw
      exact ⟨h1, h2, h3, h4, h5, h6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hR1_eq := (ricci4_and_pderiv4_eq_on_open hW_open hmet1).1
  -- Stage 2 (`k22, k23, k33`):
  have hk_eq : ∀ z ∈ W, J₁.k22 z = J₂.k22 z ∧ J₁.k23 z = J₂.k23 z ∧ J₁.k33 z = J₂.k33 z := by
    let y₁ : Vec4 → (Fin 3 → ℝ) := fun w i =>
      if i = 0 then J₁.k22 w else if i = 1 then J₁.k23 w else J₁.k33 w
    let y₂ : Vec4 → (Fin 3 → ℝ) := fun w i =>
      if i = 0 then J₂.k22 w else if i = 1 then J₂.k23 w else J₂.k33 w
    have hy₁_cd : ContDiffOn ℝ 1 y₁ W :=
      (contDiffOn_pi.mpr fun i => by
        fin_cases i <;> simp only [y₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
        · exact hJ₁_1.hk22
        · exact hJ₁_1.hk23
        · exact hJ₁_1.hk33).mono hW_sub
    have hy₂_cd : ContDiffOn ℝ 1 y₂ W :=
      (contDiffOn_pi.mpr fun i => by
        fin_cases i <;> simp only [y₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
        · exact hJ₂_1.hk22
        · exact hJ₂_1.hk23
        · exact hJ₂_1.hk33).mono hW_sub
    have hA2_c : ContinuousOn (stage2ODE_A4 J₁.g22 J₁.g23 J₁.g33) W :=
      (contDiffOn_stage2ODE_A4 0 (hJ₁_2.hg22.of_le (by norm_num)) (hJ₁_2.hg23.of_le (by norm_num))
        (hJ₁_2.hg33.of_le (by norm_num)) hdet₁_pos).continuousOn.mono hW_sub
    have hy_eq : ∀ z ∈ W, y₁ z = y₂ z := fun z hz =>
      unique_linear_v_ode_on_ray_open hW_open hA2_c (F := stage2ODE_F4 J₁.toStage1)
        hy₁_cd hy₂_cd
        (fun w hw => by
          obtain ⟨_, _, _, _, _, _, hk22, hk23, hk33, _⟩ := hproj₁ w hw
          ext i; fin_cases i <;> simp [y₁, hk22, hk23, hk33])
        (fun w hw => by
          obtain ⟨_, _, _, _, _, _, hk22, hk23, hk33, _⟩ := hproj₂ w hw
          ext i; fin_cases i <;> simp [y₂, hk22, hk23, hk33])
        (fun w hw hw0 hw1 => by
          obtain ⟨_, _, hk22, hk23, hk33, _⟩ := hinit w hw hw0 hw1
          ext i; fin_cases i <;> simp [y₁, y₂, hk22, hk23, hk33])
        (fun w hw hw0 i => by
          have hwc := hW_sub hw
          have hpz : projH4 w = w := projH4_eq_self hw0
          have hΩ_ne : J₁.Ω₀ w ≠ 0 := ne_of_gt (hΩ₁_pos w hwc)
          have hdet_ne : J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet₁_pos w hwc)
          have h8ΔΩ_ne : 8 * (J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2) * (J₁.Ω₀ w) ^ 2 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) hdet_ne) (pow_ne_zero 2 hΩ_ne)
          have h4Δ_ne : 4 * (J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2) ≠ 0 :=
            mul_ne_zero (by norm_num) hdet_ne
          have hR2_zero : ∀ {a b : Fin 4}, a ≠ 0 → b ≠ 0 →
              ricci4 (jetDoubleNullMetric4 J₁.toStage2) w a b = 0 := by
            intro a b ha hb
            have h3 := (ricci4_jet_toStage3_sub_toStage2 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0).1 ha hb
            have h4 := ricci4_jet_sub_toStage3 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 a b
            have hne00 : ¬(a = 0 ∧ b = 0) := fun h => ha h.1
            have hne02 : ¬((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) := by
              rintro (⟨rfl, _⟩ | ⟨_, rfl⟩); exact ha rfl; exact hb rfl
            have hne03 : ¬((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) := by
              rintro (⟨rfl, _⟩ | ⟨_, rfl⟩); exact ha rfl; exact hb rfl
            simp only [hne00, hne02, hne03, ↓reduceIte] at h4
            linarith [h3, h4, hRic₁ w hw hw0 a b]
          have hΩ1 : J₁.toStage1.Ω₀ = J₁.Ω₀ := rfl
          fin_cases i
          · have hD1 := ricci4_jet_toStage2_sub_toStage1 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0 (μ := 2) (ν := 2) (by decide) (by decide)
            rw [hR2_zero (by decide) (by decide)] at hD1
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage2] at hD1
            simp only [Fin.isValue, and_self, ↓reduceIte] at hD1
            rw [eq_div_iff h8ΔΩ_ne] at hD1
            simp only [y₁, stage2ODE_A4, matFinCLMField_apply, Fin.sum_univ_three,
              stage2ODE_Mat4, stage2ODE_F4, hΩ1,
              Fin.zero_eta, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
              ↓reduceIte, hpz]
            change pderiv4 1 J₁.k22 w = _
            apply mul_left_cancel₀ h4Δ_ne
            field_simp [hdet_ne, h4Δ_ne]
            linear_combination -hD1
          · have hD1 := ricci4_jet_toStage2_sub_toStage1 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0 (μ := 2) (ν := 3) (by decide) (by decide)
            rw [hR2_zero (by decide) (by decide)] at hD1
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage2] at hD1
            simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, true_or, ↓reduceIte] at hD1
            rw [eq_div_iff h8ΔΩ_ne] at hD1
            simp only [y₁, stage2ODE_A4, matFinCLMField_apply, Fin.sum_univ_three,
              stage2ODE_Mat4, stage2ODE_F4, hΩ1,
              Fin.mk_one, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
              ↓reduceIte, hpz]
            change pderiv4 1 J₁.k23 w = _
            apply mul_left_cancel₀ h4Δ_ne
            field_simp [hdet_ne, h4Δ_ne]
            linear_combination -hD1
          · have hD1 := ricci4_jet_toStage2_sub_toStage1 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0 (μ := 3) (ν := 3) (by decide) (by decide)
            rw [hR2_zero (by decide) (by decide)] at hD1
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage2] at hD1
            simp only [Fin.isValue, Fin.reduceEq, false_and, and_false, or_false, false_or,
              or_self, and_self, ↓reduceIte] at hD1
            rw [eq_div_iff h8ΔΩ_ne] at hD1
            simp only [y₁, stage2ODE_A4, matFinCLMField_apply, Fin.sum_univ_three,
              stage2ODE_Mat4, stage2ODE_F4, hΩ1,
              Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
              ↓reduceIte, hpz]
            change pderiv4 1 J₁.k33 w = _
            apply mul_left_cancel₀ h4Δ_ne
            field_simp [hdet_ne, h4Δ_ne]
            linear_combination -hD1)
        (fun w hw hw0 i => by
          have hwc := hW_sub hw
          have hpz : projH4 w = w := projH4_eq_self hw0
          obtain ⟨hsΩ, hsg22, hsg23, hsg33⟩ := hstage0 w hw
          obtain ⟨_, hdg22, hdg23, hdg33⟩ := hp_s0 w hw
          have hΩ_ne : J₂.Ω₀ w ≠ 0 := ne_of_gt (hΩ₂_pos w hwc)
          have hdet_ne : J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet₂_pos w hwc)
          have h8ΔΩ_ne : 8 * (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) * (J₂.Ω₀ w) ^ 2 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) hdet_ne) (pow_ne_zero 2 hΩ_ne)
          have h4Δ_ne : 4 * (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) ≠ 0 :=
            mul_ne_zero (by norm_num) hdet_ne
          have hR2_zero : ∀ {a b : Fin 4}, a ≠ 0 → b ≠ 0 →
              ricci4 (jetDoubleNullMetric4 J₂.toStage2) w a b = 0 := by
            intro a b ha hb
            have h3 := (ricci4_jet_toStage3_sub_toStage2 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0).1 ha hb
            have h4 := ricci4_jet_sub_toStage3 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 a b
            have hne00 : ¬(a = 0 ∧ b = 0) := fun h => ha h.1
            have hne02 : ¬((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) := by
              rintro (⟨rfl, _⟩ | ⟨_, rfl⟩); exact ha rfl; exact hb rfl
            have hne03 : ¬((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) := by
              rintro (⟨rfl, _⟩ | ⟨_, rfl⟩); exact ha rfl; exact hb rfl
            simp only [hne00, hne02, hne03, ↓reduceIte] at h4
            linarith [h3, h4, hRic₂ w hw hw0 a b]
          have hΩ1 : J₁.toStage1.Ω₀ = J₁.Ω₀ := rfl
          fin_cases i
          · have hD1 := ricci4_jet_toStage2_sub_toStage1 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0 (μ := 2) (ν := 2) (by decide) (by decide)
            rw [hR2_zero (by decide) (by decide), ← hR1_eq w hw 2 2] at hD1
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage2] at hD1
            simp only [Fin.isValue, and_self, ↓reduceIte] at hD1
            rw [eq_div_iff h8ΔΩ_ne] at hD1
            simp only [y₂, stage2ODE_A4, matFinCLMField_apply, Fin.sum_univ_three,
              stage2ODE_Mat4, stage2ODE_F4, hΩ1,
              Fin.zero_eta, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
              ↓reduceIte, hpz, hsΩ, hsg22, hsg23, hsg33, hdg22, hdg23, hdg33]
            change pderiv4 1 J₂.k22 w = _
            apply mul_left_cancel₀ h4Δ_ne
            field_simp [hdet_ne, h4Δ_ne]
            linear_combination -hD1
          · have hD1 := ricci4_jet_toStage2_sub_toStage1 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0 (μ := 2) (ν := 3) (by decide) (by decide)
            rw [hR2_zero (by decide) (by decide), ← hR1_eq w hw 2 3] at hD1
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage2] at hD1
            simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, true_or, ↓reduceIte] at hD1
            rw [eq_div_iff h8ΔΩ_ne] at hD1
            simp only [y₂, stage2ODE_A4, matFinCLMField_apply, Fin.sum_univ_three,
              stage2ODE_Mat4, stage2ODE_F4, hΩ1,
              Fin.mk_one, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
              ↓reduceIte, hpz, hsΩ, hsg22, hsg23, hsg33, hdg22, hdg23, hdg33]
            change pderiv4 1 J₂.k23 w = _
            apply mul_left_cancel₀ h4Δ_ne
            field_simp [hdet_ne, h4Δ_ne]
            linear_combination -hD1
          · have hD1 := ricci4_jet_toStage2_sub_toStage1 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0 (μ := 3) (ν := 3) (by decide) (by decide)
            rw [hR2_zero (by decide) (by decide), ← hR1_eq w hw 3 3] at hD1
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage2] at hD1
            simp only [Fin.isValue, Fin.reduceEq, false_and, and_false, or_false, false_or,
              or_self, and_self, ↓reduceIte] at hD1
            rw [eq_div_iff h8ΔΩ_ne] at hD1
            simp only [y₂, stage2ODE_A4, matFinCLMField_apply, Fin.sum_univ_three,
              stage2ODE_Mat4, stage2ODE_F4, hΩ1,
              Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
              ↓reduceIte, hpz, hsΩ, hsg22, hsg23, hsg33, hdg22, hdg23, hdg33]
            change pderiv4 1 J₂.k33 w = _
            apply mul_left_cancel₀ h4Δ_ne
            field_simp [hdet_ne, h4Δ_ne]
            linear_combination -hD1)
        hz (hW_ray z hz)
    intro z hz
    exact ⟨congr_fun (hy_eq z hz) 0, congr_fun (hy_eq z hz) 1, congr_fun (hy_eq z hz) 2⟩
  -- Stage 2 metrics agree on `W`:
  have hmet2 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage2 u = jetDoubleNullMetric4 J₂.toStage2 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
      obtain ⟨h5, h6⟩ := hb1_eq w hw
      obtain ⟨h7, h8, h9⟩ := hk_eq w hw
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hR2_eq := (ricci4_and_pderiv4_eq_on_open hW_open hmet2).1
  -- Stage 3 (`w1`):
  have hw1_eq : ∀ z ∈ W, J₁.w1 z = J₂.w1 z := by
    let y₁ : Vec4 → (Fin 1 → ℝ) := fun w _ => J₁.w1 w
    let y₂ : Vec4 → (Fin 1 → ℝ) := fun w _ => J₂.w1 w
    have hy_eq : ∀ z ∈ W, y₁ z = y₂ z := fun z hz =>
      unique_linear_v_ode_on_ray_open hW_open
        (A := fun _ => (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))) (hA := continuousOn_const)
        (F := stage3ODE_F4 J₁.toStage2)
        ((contDiffOn_pi.mpr fun _ => hJ₁_1.hw1).mono hW_sub)
        ((contDiffOn_pi.mpr fun _ => hJ₂_1.hw1).mono hW_sub)
        (fun w hw => by ext _; exact (hproj₁ w hw).2.2.2.2.2.2.2.2.2.1)
        (fun w hw => by ext _; exact (hproj₂ w hw).2.2.2.2.2.2.2.2.2.1)
        (fun w hw hw0 hw1 => by ext _; exact (hinit w hw hw0 hw1).2.2.2.2.2.1)
        (fun w hw hw0 _ => by
          have hwc := hW_sub hw
          have hC1 := (ricci4_jet_toStage3_sub_toStage2 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
            hwc hw0).2
          have hA := ricci4_jet_sub_toStage3 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 0 1
          simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at hA
          simp only [y₁, _root_.zero_apply, Pi.zero_apply, zero_add,
            stage3ODE_F4, projH4_eq_self hw0]
          change pderiv4 1 J₁.w1 w = _
          linarith [hC1, hA, hRic₁ w hw hw0 0 1])
        (fun w hw hw0 _ => by
          have hwc := hW_sub hw
          have hC1 := (ricci4_jet_toStage3_sub_toStage2 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
            hwc hw0).2
          have hA := ricci4_jet_sub_toStage3 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 0 1
          simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at hA
          rw [← hR2_eq w hw 0 1] at hC1
          simp only [y₂, _root_.zero_apply, Pi.zero_apply, zero_add,
            stage3ODE_F4, projH4_eq_self hw0]
          change pderiv4 1 J₂.w1 w = _
          linarith [hC1, hA, hRic₂ w hw hw0 0 1])
        hz (hW_ray z hz)
    exact fun z hz => congr_fun (hy_eq z hz) 0
  -- Stage 3 metrics agree on `W`:
  have hmet3 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage3 u = jetDoubleNullMetric4 J₂.toStage3 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
      obtain ⟨h5, h6⟩ := hb1_eq w hw
      obtain ⟨h7, h8, h9⟩ := hk_eq w hw
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hw1_eq w hw,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hR3_eq := (ricci4_and_pderiv4_eq_on_open hW_open hmet3).1
  -- Stage 4 (`b22, b23` algebraic on `{u = 0}`, extended via `projH4`) & `h33` relation:
  have hb2_on_H : ∀ w ∈ W, w 0 = 0 → J₁.b22 w = J₂.b22 w ∧ J₁.b23 w = J₂.b23 w := by
    intro w hw hw0
    have hwc := hW_sub hw
    obtain ⟨hsΩ, hsg22, hsg23, hsg33⟩ := hstage0 w hw
    have hΩ_ne : J₂.Ω₀ w ≠ 0 := ne_of_gt (hΩ₂_pos w hwc)
    have h4Ω_ne : 4 * (J₂.Ω₀ w) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
    have hdet_ne : J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet₂_pos w hwc)
    have hA1_02 := ricci4_jet_sub_toStage3 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 0 2
    have hA2_02 := ricci4_jet_sub_toStage3 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 0 2
    have hA1_03 := ricci4_jet_sub_toStage3 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 0 3
    have hA2_03 := ricci4_jet_sub_toStage3 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 0 3
    simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, true_or, false_or, or_self,
      ↓reduceIte, hsΩ, hsg22, hsg23, hsg33,
      hRic₁ w hw hw0 0 2, hRic₂ w hw hw0 0 2, hRic₁ w hw hw0 0 3, hRic₂ w hw hw0 0 3,
      hR3_eq w hw 0 2, hR3_eq w hw 0 3] at hA1_02 hA2_02 hA1_03 hA2_03
    have heq02 : J₂.g22 w * (J₁.b22 w - J₂.b22 w) + J₂.g23 w * (J₁.b23 w - J₂.b23 w) = 0 := by
      have hm : (J₂.g22 w * J₁.b22 w + J₂.g23 w * J₁.b23 w) / (4 * (J₂.Ω₀ w) ^ 2) =
          (J₂.g22 w * J₂.b22 w + J₂.g23 w * J₂.b23 w) / (4 * (J₂.Ω₀ w) ^ 2) := by
        linarith [hA1_02, hA2_02]
      have hm' := congr_arg (fun x => x * (4 * (J₂.Ω₀ w) ^ 2)) hm
      rw [div_mul_cancel₀ _ h4Ω_ne, div_mul_cancel₀ _ h4Ω_ne] at hm'
      linarith [hm']
    have heq03 : J₂.g23 w * (J₁.b22 w - J₂.b22 w) + J₂.g33 w * (J₁.b23 w - J₂.b23 w) = 0 := by
      have hm : (J₂.g23 w * J₁.b22 w + J₂.g33 w * J₁.b23 w) / (4 * (J₂.Ω₀ w) ^ 2) =
          (J₂.g23 w * J₂.b22 w + J₂.g33 w * J₂.b23 w) / (4 * (J₂.Ω₀ w) ^ 2) := by
        linarith [hA1_03, hA2_03]
      have hm' := congr_arg (fun x => x * (4 * (J₂.Ω₀ w) ^ 2)) hm
      rw [div_mul_cancel₀ _ h4Ω_ne, div_mul_cancel₀ _ h4Ω_ne] at hm'
      linarith [hm']
    have hm22 : (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) * (J₁.b22 w - J₂.b22 w) = 0 := by
      linear_combination (J₂.g33 w) * heq02 - (J₂.g23 w) * heq03
    have hm23 : (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) * (J₁.b23 w - J₂.b23 w) = 0 := by
      linear_combination -(J₂.g23 w) * heq02 + (J₂.g22 w) * heq03
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hm22).resolve_left hdet_ne),
           sub_eq_zero.mp ((mul_eq_zero.mp hm23).resolve_left hdet_ne)⟩
  have hb2_eq : ∀ z ∈ W, J₁.b22 z = J₂.b22 z ∧ J₁.b23 z = J₂.b23 z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hb2_on_H (projH4 z) (hW_proj z hz) (projH4_zero z)
    rw [(hproj₁ z hz).2.2.2.2.2.2.2.2.2.2.1, (hproj₂ z hz).2.2.2.2.2.2.2.2.2.2.1] at h1
    rw [(hproj₁ z hz).2.2.2.2.2.2.2.2.2.2.2.1, (hproj₂ z hz).2.2.2.2.2.2.2.2.2.2.2.1] at h2
    exact ⟨h1, h2⟩
  -- Stage 4 metrics agree on `W`:
  have hmet4 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage4 u = jetDoubleNullMetric4 J₂.toStage4 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
      obtain ⟨h5, h6⟩ := hb1_eq w hw
      obtain ⟨h7, h8, h9⟩ := hk_eq w hw
      obtain ⟨h11, h12⟩ := hb2_eq w hw
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hw1_eq w hw, h11, h12,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdR4_eq := (ricci4_and_pderiv4_eq_on_open hW_open hmet4).2
  -- Algebraic formula for `h33` on `{w ∈ W | w 0 = 0}` from `Ric_{0 0} = 0`:
  have hh33_alg₁ : ∀ w ∈ W, w 0 = 0 →
      J₁.h33 w =
        (2 * (J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2) * ricci4 (jetDoubleNullMetric4 J₁.toStage3) w 0 0 -
          J₁.g33 w * J₁.h22 w + 2 * J₁.g23 w * J₁.h23 w) / J₁.g22 w := by
    intro w hw hw0
    have hwc := hW_sub hw
    have hg22_ne : J₁.g22 w ≠ 0 := ne_of_gt (hg22₁_pos w hwc)
    have hdet_ne : J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet₁_pos w hwc)
    have hA := ricci4_jet_sub_toStage3 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 0 0
    simp only [and_self, ↓reduceIte, hRic₁ w hw hw0 0 0, zero_sub] at hA
    rw [eq_div_iff hdet_ne] at hA
    rw [eq_div_iff hg22_ne]
    linarith [hA]
  have hh33_alg₂ : ∀ w ∈ W, w 0 = 0 →
      J₂.h33 w =
        (2 * (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) * ricci4 (jetDoubleNullMetric4 J₂.toStage3) w 0 0 -
          J₂.g33 w * J₂.h22 w + 2 * J₂.g23 w * J₂.h23 w) / J₂.g22 w := by
    intro w hw hw0
    have hwc := hW_sub hw
    have hg22_ne : J₂.g22 w ≠ 0 := ne_of_gt (hg22₂_pos w hwc)
    have hdet_ne : J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet₂_pos w hwc)
    have hA := ricci4_jet_sub_toStage3 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 0 0
    simp only [and_self, ↓reduceIte, hRic₂ w hw hw0 0 0, zero_sub] at hA
    rw [eq_div_iff hdet_ne] at hA
    rw [eq_div_iff hg22_ne]
    linarith [hA]
  -- Stage 5 (`h22, h23`, hence `h33`):
  have hh_eq : ∀ z ∈ W, J₁.h22 z = J₂.h22 z ∧ J₁.h23 z = J₂.h23 z ∧ J₁.h33 z = J₂.h33 z := by
    let y₁ : Vec4 → (Fin 2 → ℝ) := fun w i => if i = 0 then J₁.h22 w else J₁.h23 w
    let y₂ : Vec4 → (Fin 2 → ℝ) := fun w i => if i = 0 then J₂.h22 w else J₂.h23 w
    have hy₁_cd : ContDiffOn ℝ 1 y₁ W :=
      (contDiffOn_pi.mpr fun i => by
        fin_cases i <;> simp only [y₁, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
          ↓reduceIte]
        · exact hJ₁_1.hh22
        · exact hJ₁_1.hh23).mono hW_sub
    have hy₂_cd : ContDiffOn ℝ 1 y₂ W :=
      (contDiffOn_pi.mpr fun i => by
        fin_cases i <;> simp only [y₂, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
          ↓reduceIte]
        · exact hJ₂_1.hh22
        · exact hJ₂_1.hh23).mono hW_sub
    have hA5_c : ContinuousOn (stage5ODE_A4 J₁.g22 J₁.g23 J₁.g33) W :=
      (contDiffOn_stage5ODE_A4 0 (hJ₁_2.hg22.of_le (by norm_num)) (hJ₁_2.hg23.of_le (by norm_num))
        (hJ₁_2.hg33.of_le (by norm_num)) hg22₁_pos hdet₁_pos).continuousOn.mono hW_sub
    have hy_eq : ∀ z ∈ W, y₁ z = y₂ z := fun z hz =>
      unique_linear_v_ode_on_ray_open hW_open hA5_c (F := stage5ODE_F4 J₁.toStage3 J₁.toStage4)
        hy₁_cd hy₂_cd
        (fun w hw => by
          have hh22 := (hproj₁ w hw).2.2.2.2.2.2.2.2.2.2.2.2.1
          have hh23 := (hproj₁ w hw).2.2.2.2.2.2.2.2.2.2.2.2.2.1
          ext i; fin_cases i <;> simp [y₁, hh22, hh23])
        (fun w hw => by
          have hh22 := (hproj₂ w hw).2.2.2.2.2.2.2.2.2.2.2.2.1
          have hh23 := (hproj₂ w hw).2.2.2.2.2.2.2.2.2.2.2.2.2.1
          ext i; fin_cases i <;> simp [y₂, hh22, hh23])
        (fun w hw hw0 hw1 => by
          have hh22 := (hinit w hw hw0 hw1).2.2.2.2.2.2.1
          have hh23 := (hinit w hw hw0 hw1).2.2.2.2.2.2.2.1
          ext i; fin_cases i <;> simp [y₁, y₂, hh22, hh23])
        (fun w hw hw0 i => by
          have hwc := hW_sub hw
          have hpz : projH4 w = w := projH4_eq_self hw0
          have hΩ_ne : J₁.Ω₀ w ≠ 0 := ne_of_gt (hΩ₁_pos w hwc)
          have hg22_ne : J₁.g22 w ≠ 0 := ne_of_gt (hg22₁_pos w hwc)
          have hdet_ne : J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet₁_pos w hwc)
          have h8ΔΩ_ne : 8 * (J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2) * (J₁.Ω₀ w) ^ 2 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) hdet_ne) (pow_ne_zero 2 hΩ_ne)
          have h4Δ_ne : 4 * (J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2) ≠ 0 :=
            mul_ne_zero (by norm_num) hdet_ne
          have hdR5_zero : ∀ {a b : Fin 4}, a ≠ 0 → b ≠ 0 →
              (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) →
              pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₁.toStage5) u a b) w = 0 := by
            intro a b ha hb hab
            have h6 := (pderiv4_zero_ricci4_jet_toStage6_sub_toStage5 hJ₁_3 hΩ₁_pos hg22₁_pos
              hdet₁_pos hwc hw0).1 ha hb
            have h7 := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₁_3 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0 a b
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at h7
              linarith [h6, h7, (hdRic₁ w hw hw0).1]
            · simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at h7
              linarith [h6, h7, (hdRic₁ w hw hw0).2.1]
          fin_cases i
          · have hD2 := pderiv4_zero_ricci4_jet_toStage5_sub_toStage4 hJ₁_3 hΩ₁_pos hg22₁_pos
              hdet₁_pos hwc hw0 (μ := 2) (ν := 2) (by decide) (by decide)
            rw [hdR5_zero (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)] at hD2
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage5] at hD2
            simp only [Fin.isValue, and_self, ↓reduceIte, hh33_alg₁ w hw hw0] at hD2
            rw [eq_div_iff h8ΔΩ_ne] at hD2
            have hs4 : J₁.toStage4.Ω₀ = J₁.Ω₀ ∧ J₁.toStage4.g22 = J₁.g22 ∧
                J₁.toStage4.g23 = J₁.g23 := ⟨rfl, rfl, rfl⟩
            simp only [y₁, stage5ODE_A4, matFinCLMField_apply, Fin.sum_univ_two,
              stage5ODE_Mat4, stage5ODE_F4, stage4Tau2, hs4.1, hs4.2.1, hs4.2.2,
              Fin.zero_eta, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, ↓reduceIte, hpz]
            change pderiv4 1 J₁.h22 w = _
            have h0 := sub_eq_zero.mpr hD2.symm
            apply sub_eq_zero.mp
            apply mul_left_cancel₀ h4Δ_ne
            rw [mul_zero, ← h0]
            field_simp [hg22_ne, hdet_ne, h4Δ_ne]
            ring
          · have hD2 := pderiv4_zero_ricci4_jet_toStage5_sub_toStage4 hJ₁_3 hΩ₁_pos hg22₁_pos
              hdet₁_pos hwc hw0 (μ := 2) (ν := 3) (by decide) (by decide)
            rw [hdR5_zero (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩)] at hD2
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage5] at hD2
            simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, true_or, ↓reduceIte,
              hh33_alg₁ w hw hw0] at hD2
            rw [eq_div_iff h8ΔΩ_ne] at hD2
            have hs4 : J₁.toStage4.Ω₀ = J₁.Ω₀ ∧ J₁.toStage4.g22 = J₁.g22 ∧
                J₁.toStage4.g23 = J₁.g23 := ⟨rfl, rfl, rfl⟩
            simp only [y₁, stage5ODE_A4, matFinCLMField_apply, Fin.sum_univ_two,
              stage5ODE_Mat4, stage5ODE_F4, stage4Tau2, hs4.1, hs4.2.1, hs4.2.2,
              Fin.mk_one, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, ↓reduceIte, hpz]
            change pderiv4 1 J₁.h23 w = _
            have h0 := sub_eq_zero.mpr hD2.symm
            apply sub_eq_zero.mp
            apply mul_left_cancel₀ h4Δ_ne
            rw [mul_zero, ← h0]
            field_simp [hg22_ne, hdet_ne, h4Δ_ne]
            ring)
        (fun w hw hw0 i => by
          have hwc := hW_sub hw
          have hpz : projH4 w = w := projH4_eq_self hw0
          obtain ⟨hsΩ, hsg22, hsg23, hsg33⟩ := hstage0 w hw
          obtain ⟨_, hdg22, hdg23, hdg33⟩ := hp_s0 w hw
          have hΩ_ne : J₂.Ω₀ w ≠ 0 := ne_of_gt (hΩ₂_pos w hwc)
          have hg22_ne : J₂.g22 w ≠ 0 := ne_of_gt (hg22₂_pos w hwc)
          have hdet_ne : J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet₂_pos w hwc)
          have h8ΔΩ_ne : 8 * (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) * (J₂.Ω₀ w) ^ 2 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) hdet_ne) (pow_ne_zero 2 hΩ_ne)
          have h4Δ_ne : 4 * (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) ≠ 0 :=
            mul_ne_zero (by norm_num) hdet_ne
          have hdR5_zero : ∀ {a b : Fin 4}, a ≠ 0 → b ≠ 0 →
              (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) →
              pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₂.toStage5) u a b) w = 0 := by
            intro a b ha hb hab
            have h6 := (pderiv4_zero_ricci4_jet_toStage6_sub_toStage5 hJ₂_3 hΩ₂_pos hg22₂_pos
              hdet₂_pos hwc hw0).1 ha hb
            have h7 := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₂_3 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0 a b
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at h7
              linarith [h6, h7, (hdRic₂ w hw hw0).1]
            · simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at h7
              linarith [h6, h7, (hdRic₂ w hw hw0).2.1]
          fin_cases i
          · have hD2 := pderiv4_zero_ricci4_jet_toStage5_sub_toStage4 hJ₂_3 hΩ₂_pos hg22₂_pos
              hdet₂_pos hwc hw0 (μ := 2) (ν := 2) (by decide) (by decide)
            rw [hdR5_zero (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩), ← hdR4_eq w hw 0 2 2] at hD2
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage5] at hD2
            simp only [Fin.isValue, and_self, ↓reduceIte, hh33_alg₂ w hw hw0, ← hR3_eq w hw 0 0] at hD2
            rw [eq_div_iff h8ΔΩ_ne] at hD2
            have hs4 : J₁.toStage4.Ω₀ = J₁.Ω₀ ∧ J₁.toStage4.g22 = J₁.g22 ∧
                J₁.toStage4.g23 = J₁.g23 := ⟨rfl, rfl, rfl⟩
            simp only [y₂, stage5ODE_A4, matFinCLMField_apply, Fin.sum_univ_two,
              stage5ODE_Mat4, stage5ODE_F4, stage4Tau2, hs4.1, hs4.2.1, hs4.2.2,
              Fin.zero_eta, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, ↓reduceIte, hpz,
              hsΩ, hsg22, hsg23, hsg33, hdg22, hdg23, hdg33]
            change pderiv4 1 J₂.h22 w = _
            have h0 := sub_eq_zero.mpr hD2.symm
            apply sub_eq_zero.mp
            apply mul_left_cancel₀ h4Δ_ne
            rw [mul_zero, ← h0]
            field_simp [hg22_ne, hdet_ne, h4Δ_ne]
            ring
          · have hD2 := pderiv4_zero_ricci4_jet_toStage5_sub_toStage4 hJ₂_3 hΩ₂_pos hg22₂_pos
              hdet₂_pos hwc hw0 (μ := 2) (ν := 3) (by decide) (by decide)
            rw [hdR5_zero (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩), ← hdR4_eq w hw 0 2 3] at hD2
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage5] at hD2
            simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, true_or, ↓reduceIte,
              hh33_alg₂ w hw hw0, ← hR3_eq w hw 0 0] at hD2
            rw [eq_div_iff h8ΔΩ_ne] at hD2
            have hs4 : J₁.toStage4.Ω₀ = J₁.Ω₀ ∧ J₁.toStage4.g22 = J₁.g22 ∧
                J₁.toStage4.g23 = J₁.g23 := ⟨rfl, rfl, rfl⟩
            simp only [y₂, stage5ODE_A4, matFinCLMField_apply, Fin.sum_univ_two,
              stage5ODE_Mat4, stage5ODE_F4, stage4Tau2, hs4.1, hs4.2.1, hs4.2.2,
              Fin.mk_one, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, ↓reduceIte, hpz,
              hsΩ, hsg22, hsg23, hsg33, hdg22, hdg23, hdg33]
            change pderiv4 1 J₂.h23 w = _
            have h0 := sub_eq_zero.mpr hD2.symm
            apply sub_eq_zero.mp
            apply mul_left_cancel₀ h4Δ_ne
            rw [mul_zero, ← h0]
            field_simp [hg22_ne, hdet_ne, h4Δ_ne]
            ring)
        hz (hW_ray z hz)
    intro z hz
    have hh22_z : J₁.h22 z = J₂.h22 z := congr_fun (hy_eq z hz) 0
    have hh23_z : J₁.h23 z = J₂.h23 z := congr_fun (hy_eq z hz) 1
    have hp_mem : projH4 z ∈ W := hW_proj z hz
    have hh33_p : J₁.h33 (projH4 z) = J₂.h33 (projH4 z) := by
      rw [hh33_alg₁ _ hp_mem (projH4_zero z), hh33_alg₂ _ hp_mem (projH4_zero z)]
      obtain ⟨_, hg22, hg23, hg33⟩ := hstage0 (projH4 z) hp_mem
      have hh22_pz : J₁.h22 (projH4 z) = J₂.h22 (projH4 z) := congr_fun (hy_eq (projH4 z) hp_mem) 0
      have hh23_pz : J₁.h23 (projH4 z) = J₂.h23 (projH4 z) := congr_fun (hy_eq (projH4 z) hp_mem) 1
      rw [hg22, hg23, hg33, hR3_eq (projH4 z) hp_mem 0 0, hh22_pz, hh23_pz]
    rw [(hproj₁ z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (hproj₂ z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hh33_p
    exact ⟨hh22_z, hh23_z, hh33_p⟩
  -- Stage 5 metrics agree on `W`:
  have hmet5 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage5 u = jetDoubleNullMetric4 J₂.toStage5 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
      obtain ⟨h5, h6⟩ := hb1_eq w hw
      obtain ⟨h7, h8, h9⟩ := hk_eq w hw
      obtain ⟨h11, h12⟩ := hb2_eq w hw
      obtain ⟨h13, h14, h15⟩ := hh_eq w hw
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hw1_eq w hw, h11, h12, h13, h14, h15,
        rfl, rfl, rfl, rfl⟩
  have hdR5_eq := (ricci4_and_pderiv4_eq_on_open hW_open hmet5).2
  -- Stage 6 (`w2`):
  have hw2_eq : ∀ z ∈ W, J₁.w2 z = J₂.w2 z := by
    let y₁ : Vec4 → (Fin 1 → ℝ) := fun w _ => J₁.w2 w
    let y₂ : Vec4 → (Fin 1 → ℝ) := fun w _ => J₂.w2 w
    have hy_eq : ∀ z ∈ W, y₁ z = y₂ z := fun z hz =>
      unique_linear_v_ode_on_ray_open hW_open
        (A := fun _ => (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))) (hA := continuousOn_const)
        (F := stage6ODE_F4 J₁.toStage5)
        ((contDiffOn_pi.mpr fun _ => hJ₁_1.hw2).mono hW_sub)
        ((contDiffOn_pi.mpr fun _ => hJ₂_1.hw2).mono hW_sub)
        (fun w hw => by ext _; exact (hproj₁ w hw).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (fun w hw => by ext _; exact (hproj₂ w hw).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (fun w hw hw0 hw1 => by ext _; exact (hinit w hw hw0 hw1).2.2.2.2.2.2.2.2)
        (fun w hw hw0 _ => by
          have hwc := hW_sub hw
          have hC2 := (pderiv4_zero_ricci4_jet_toStage6_sub_toStage5 hJ₁_3 hΩ₁_pos hg22₁_pos
            hdet₁_pos hwc hw0).2
          have hB := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₁_3 hΩ₁_pos hg22₁_pos hdet₁_pos
            hwc hw0 0 1
          simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at hB
          simp only [y₁, _root_.zero_apply, Pi.zero_apply, zero_add,
            stage6ODE_F4, projH4_eq_self hw0]
          change pderiv4 1 J₁.w2 w = _
          linarith [hC2, hB, (hdRic₁ w hw hw0).2.2])
        (fun w hw hw0 _ => by
          have hwc := hW_sub hw
          have hC2 := (pderiv4_zero_ricci4_jet_toStage6_sub_toStage5 hJ₂_3 hΩ₂_pos hg22₂_pos
            hdet₂_pos hwc hw0).2
          have hB := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₂_3 hΩ₂_pos hg22₂_pos hdet₂_pos
            hwc hw0 0 1
          simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at hB
          rw [← hdR5_eq w hw 0 0 1] at hC2
          simp only [y₂, _root_.zero_apply, Pi.zero_apply, zero_add,
            stage6ODE_F4, projH4_eq_self hw0]
          change pderiv4 1 J₂.w2 w = _
          linarith [hC2, hB, (hdRic₂ w hw hw0).2.2])
        hz (hW_ray z hz)
    exact fun z hz => congr_fun (hy_eq z hz) 0
  intro w hw
  obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
  obtain ⟨h5, h6⟩ := hb1_eq w hw
  obtain ⟨h7, h8, h9⟩ := hk_eq w hw
  obtain ⟨h11, h12⟩ := hb2_eq w hw
  obtain ⟨h13, h14, h15⟩ := hh_eq w hw
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hw1_eq w hw, h11, h12, h13, h14, h15, hw2_eq w hw⟩

/-- **Master Ray-Open Full Three-Jet (19-Field) Uniqueness**:
When in addition `∂_u Ric_{0 2} = ∂_u Ric_{0 3} = ∂_u Ric_{0 0} = 0` along `{w ∈ W | w 0 = 0}`, all
19 three-jet fields (`JetDataEqOn4 W J₁ J₂`) coincide on `W`, so `jetDoubleNullMetric4 J₁` and
`jetDoubleNullMetric4 J₂` coincide identically on `W`. -/
theorem unique_doubleNullJet_on_ray_open {v_lo v_hi v₀ : ℝ}
    {W : Set Vec4} (hW_open : IsOpen W) (hW_sub : W ⊆ cylH4 v_lo v_hi)
    (hW_proj : ∀ u ∈ W, projH4 u ∈ W)
    (hW_ray : ∀ z ∈ W, ∀ s ∈ Icc (0 : ℝ) 1, rayToZ4 v₀ s z ∈ W)
    {J₁ J₂ : DoubleNullJetData4}
    (hJ₁_3 : JetDataContDiffOn4 3 v_lo v_hi J₁)
    (hJ₂_3 : JetDataContDiffOn4 3 v_lo v_hi J₂)
    (hΩ₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.Ω₀ w)
    (hg22₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w)
    (hdet₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2)
    (hΩ₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.Ω₀ w)
    (hg22₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w)
    (hdet₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2)
    (hproj₁ : JetDataProjInvOn4 W J₁)
    (hproj₂ : JetDataProjInvOn4 W J₂)
    (hstage0 : ∀ w ∈ W,
      J₁.Ω₀ w = J₂.Ω₀ w ∧ J₁.g22 w = J₂.g22 w ∧ J₁.g23 w = J₂.g23 w ∧ J₁.g33 w = J₂.g33 w)
    (hinit : ∀ w ∈ W, w 0 = 0 → w 1 = v₀ →
      J₁.b12 w = J₂.b12 w ∧ J₁.b13 w = J₂.b13 w ∧
      J₁.k22 w = J₂.k22 w ∧ J₁.k23 w = J₂.k23 w ∧ J₁.k33 w = J₂.k33 w ∧
      J₁.w1 w = J₂.w1 w ∧
      J₁.h22 w = J₂.h22 w ∧ J₁.h23 w = J₂.h23 w ∧
      J₁.w2 w = J₂.w2 w)
    (hRic₁ : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J₁) w μ ν = 0)
    (hRic₂ : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J₂) w μ ν = 0)
    (hdRic₁ : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4,
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₁) u μ ν) w = 0)
    (hdRic₂ : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4,
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₂) u μ ν) w = 0) :
    JetDataEqOn4 W J₁ J₂ := by
  have heq6 := unique_doubleNullJet_toStage6_on_ray_open hW_open hW_sub hW_proj hW_ray
    hJ₁_3 hJ₂_3 hΩ₁_pos hg22₁_pos hdet₁_pos hΩ₂_pos hg22₂_pos hdet₂_pos
    hproj₁ hproj₂ hstage0 hinit hRic₁ hRic₂
    (fun w hw hw0 => ⟨hdRic₁ w hw hw0 2 2, hdRic₁ w hw hw0 2 3, hdRic₁ w hw hw0 0 1⟩)
    (fun w hw hw0 => ⟨hdRic₂ w hw hw0 2 2, hdRic₂ w hw hw0 2 3, hdRic₂ w hw hw0 0 1⟩)
  have hmet6 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage6 u = jetDoubleNullMetric4 J₂.toStage6 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := heq6 w hw
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, rfl, rfl, rfl⟩
  have hdR6_eq := (ricci4_and_pderiv4_eq_on_open hW_open hmet6).2
  have h78_on_H : ∀ w ∈ W, w 0 = 0 →
      J₁.b32 w = J₂.b32 w ∧ J₁.b33 w = J₂.b33 w ∧ J₁.tau3 w = J₂.tau3 w := by
    intro w hw hw0
    have hwc := hW_sub hw
    obtain ⟨hsΩ, hsg22, hsg23, hsg33⟩ := hstage0 w hw
    have hΩ_ne : J₂.Ω₀ w ≠ 0 := ne_of_gt (hΩ₂_pos w hwc)
    have h4Ω_ne : 4 * (J₂.Ω₀ w) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
    have hdet_ne : J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet₂_pos w hwc)
    have hB1_00 := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₁_3 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 0 0
    have hB2_00 := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₂_3 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 0 0
    have hB1_02 := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₁_3 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 0 2
    have hB2_02 := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₂_3 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 0 2
    have hB1_03 := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₁_3 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 0 3
    have hB2_03 := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₂_3 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 0 3
    simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, true_or, false_or, or_self,
      ↓reduceIte, hsΩ, hsg22, hsg23, hsg33,
      hdRic₁ w hw hw0 0 0, hdRic₂ w hw hw0 0 0,
      hdRic₁ w hw hw0 0 2, hdRic₂ w hw hw0 0 2,
      hdRic₁ w hw hw0 0 3, hdRic₂ w hw hw0 0 3,
      hdR6_eq w hw 0 0 0, hdR6_eq w hw 0 0 2, hdR6_eq w hw 0 0 3] at hB1_00 hB2_00 hB1_02 hB2_02 hB1_03 hB2_03
    have htau : J₁.tau3 w = J₂.tau3 w := by linarith [hB1_00, hB2_00]
    have heq02 : J₂.g22 w * (J₁.b32 w - J₂.b32 w) + J₂.g23 w * (J₁.b33 w - J₂.b33 w) = 0 := by
      have hm : (J₂.g22 w * J₁.b32 w + J₂.g23 w * J₁.b33 w) / (4 * (J₂.Ω₀ w) ^ 2) =
          (J₂.g22 w * J₂.b32 w + J₂.g23 w * J₂.b33 w) / (4 * (J₂.Ω₀ w) ^ 2) := by
        linarith [hB1_02, hB2_02]
      have hm' := congr_arg (fun x => x * (4 * (J₂.Ω₀ w) ^ 2)) hm
      rw [div_mul_cancel₀ _ h4Ω_ne, div_mul_cancel₀ _ h4Ω_ne] at hm'
      linarith [hm']
    have heq03 : J₂.g23 w * (J₁.b32 w - J₂.b32 w) + J₂.g33 w * (J₁.b33 w - J₂.b33 w) = 0 := by
      have hm : (J₂.g23 w * J₁.b32 w + J₂.g33 w * J₁.b33 w) / (4 * (J₂.Ω₀ w) ^ 2) =
          (J₂.g23 w * J₂.b32 w + J₂.g33 w * J₂.b33 w) / (4 * (J₂.Ω₀ w) ^ 2) := by
        linarith [hB1_03, hB2_03]
      have hm' := congr_arg (fun x => x * (4 * (J₂.Ω₀ w) ^ 2)) hm
      rw [div_mul_cancel₀ _ h4Ω_ne, div_mul_cancel₀ _ h4Ω_ne] at hm'
      linarith [hm']
    have hm32 : (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) * (J₁.b32 w - J₂.b32 w) = 0 := by
      linear_combination (J₂.g33 w) * heq02 - (J₂.g23 w) * heq03
    have hm33 : (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) * (J₁.b33 w - J₂.b33 w) = 0 := by
      linear_combination -(J₂.g23 w) * heq02 + (J₂.g22 w) * heq03
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hm32).resolve_left hdet_ne),
           sub_eq_zero.mp ((mul_eq_zero.mp hm33).resolve_left hdet_ne), htau⟩
  intro z hz
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := heq6 z hz
  obtain ⟨hb32_p, hb33_p, htau_p⟩ := h78_on_H (projH4 z) (hW_proj z hz) (projH4_zero z)
  rw [(hproj₁ z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hproj₂ z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hb32_p
  rw [(hproj₁ z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hproj₂ z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hb33_p
  rw [(hproj₁ z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      (hproj₂ z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at htau_p
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    hb32_p, hb33_p, htau_p⟩

/-! #### 3.3 Off-Hypersurface `halfTurnPolar4` Invariance and `stereoTransition4` Compatibility -/

/-- Shared `u`-invariant diffeomorphism pullback transfer for `ricci4 = 0` and `∂_u ricci4 = 0`
along `{w ∈ U' | w 0 = 0}`. Applies uniformly to `halfTurnPolar4` and `stereoTransition4`. -/
lemma ricci4_and_pderiv4_zero_of_pullback_on_H
    {Φ : Vec4 → Vec4} {g g' : Sym2Field4} {U' U : Set Vec4}
    (hU' : IsOpen U') (hU : IsOpen U) (hmaps : MapsTo Φ U' U)
    (hΦ_cd : ContDiffOn ℝ 3 Φ U')
    (hJ_unit : ∀ y ∈ U', IsUnit (jacobianMat4 Φ y).det)
    (hΦ_shift0 : ∀ y : Vec4, ∀ t : ℝ, Φ (y + t • basisVec4 0) = Φ y + t • basisVec4 0)
    (hJ_shift0 : ∀ y ∈ U', ∀ t : ℝ, y + t • basisVec4 0 ∈ U' →
      jacobianMat4 Φ (y + t • basisVec4 0) = jacobianMat4 Φ y)
    (hΦ_zero : ∀ y ∈ U', y 0 = 0 → (Φ y) 0 = 0)
    (hg_cd : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun z => g z p q) U)
    (hg'_cd : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun z => g' z p q) U')
    (hg_symm : ∀ z ∈ U, (g z).IsSymm)
    (hg_det : ∀ z ∈ U, (g z).det ≠ 0)
    (hg'_det : ∀ y ∈ U', (g' y).det ≠ 0)
    (hpb : ∀ y ∈ U', g' y = pullbackSym2_4 Φ g y)
    (hRic : ∀ z ∈ U, z 0 = 0 → ∀ p q : Fin 4, ricci4 g z p q = 0)
    (hdRic : ∀ z ∈ U, z 0 = 0 → ∀ p q : Fin 4, pderiv4 0 (fun u => ricci4 g u p q) z = 0)
    {w : Vec4} (hw : w ∈ U') (hw0 : w 0 = 0) (μ ν : Fin 4) :
    ricci4 g' w μ ν = 0 ∧ pderiv4 0 (fun y => ricci4 g' y μ ν) w = 0 := by
  have hg_cd2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun z => g z p q) U :=
    fun p q => (hg_cd p q).of_le (by norm_num)
  have hric_eq_pb : ∀ y ∈ U', ∀ a b : Fin 4,
      ricci4 g' y a b =
        ∑ p : Fin 4, ∑ q : Fin 4,
          ricci4 g (Φ y) p q * jacobianMat4 Φ y p a * jacobianMat4 Φ y q b := by
    intro y hy a b
    rw [(ricci4_and_pderiv4_eq_on_open hU' hpb).1 y hy a b]
    exact ricci4_pullback_on hU' hU hmaps hΦ_cd hg_cd2 hg_symm hy (hJ_unit y hy)
      (isUnit_iff_ne_zero.mpr (hg_det (Φ y) (hmaps hy))) a b
  have hΦw_mem : Φ w ∈ U := hmaps hw
  have hΦw0 : (Φ w) 0 = 0 := hΦ_zero w hw hw0
  have h0_val : ricci4 g' w μ ν = 0 := by
    rw [hric_eq_pb w hw μ ν]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    rw [hRic (Φ w) hΦw_mem hΦw0 p q, zero_mul, zero_mul]
  have hd_g' : DifferentiableAt ℝ (fun y => ricci4 g' y μ ν) w :=
    ((contDiffOn_ricci4_nat 1 hU' hg'_cd hg'_det μ ν).contDiffAt
      (hU'.mem_nhds hw)).differentiableAt one_ne_zero
  have hline_cont : ContinuousAt (fun t : ℝ => w + t • basisVec4 0) 0 :=
    (hasDerivAt_shift_basisVec4 w 0 0).continuousAt
  have hmem0 : w + (0 : ℝ) • basisVec4 0 ∈ U' := by simpa using hw
  have hev_line : (fun t : ℝ => ricci4 g' (w + t • basisVec4 0) μ ν) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => ∑ p : Fin 4, ∑ q : Fin 4,
        ricci4 g (Φ w + t • basisVec4 0) p q *
          (jacobianMat4 Φ w p μ * jacobianMat4 Φ w q ν) := by
    filter_upwards [hline_cont.preimage_mem_nhds (hU'.mem_nhds hmem0)] with t ht
    rw [hric_eq_pb _ ht μ ν, hΦ_shift0 w t, hJ_shift0 w hw t ht]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hsum_deriv : HasDerivAt
      (fun t : ℝ => ∑ p : Fin 4, ∑ q : Fin 4,
        ricci4 g (Φ w + t • basisVec4 0) p q *
          (jacobianMat4 Φ w p μ * jacobianMat4 Φ w q ν)) 0 0 := by
    have hpq : ∀ p q : Fin 4, HasDerivAt
        (fun t : ℝ => ricci4 g (Φ w + t • basisVec4 0) p q *
          (jacobianMat4 Φ w p μ * jacobianMat4 Φ w q ν)) 0 0 := by
      intro p q
      have hd_pq : DifferentiableAt ℝ (fun z => ricci4 g z p q) (Φ w) :=
        ((contDiffOn_ricci4_nat 1 hU hg_cd hg_det p q).contDiffAt
          (hU.mem_nhds hΦw_mem)).differentiableAt one_ne_zero
      have hfd_at : HasFDerivAt (fun z => ricci4 g z p q)
          (fderiv ℝ (fun z => ricci4 g z p q) (Φ w)) (Φ w + (0 : ℝ) • basisVec4 0) := by
        simpa using hd_pq.hasFDerivAt
      have hcomp := hfd_at.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (Φ w) 0 0)
      change HasDerivAt (fun t : ℝ => ricci4 g (Φ w + t • basisVec4 0) p q)
        (pderiv4 0 (fun z => ricci4 g z p q) (Φ w)) 0 at hcomp
      rw [hdRic (Φ w) hΦw_mem hΦw0 p q] at hcomp
      simpa using hcomp.mul_const (jacobianMat4 Φ w p μ * jacobianMat4 Φ w q ν)
    have hs := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) => hpq p q
    simpa using hs
  exact ⟨h0_val,
    pderiv4_eq_of_hasDerivAt hd_g' (hsum_deriv.congr_of_eventuallyEq hev_line)⟩

/-- Continuous linear realization of `halfTurnPolar4 : (u, v, X, Y) ↦ (u, v, -X, -Y)`. -/
def halfTurnPolar4CLM : Vec4 →L[ℝ] Vec4 :=
  (coordCLM4 0).smulRight (basisVec4 0) +
  (coordCLM4 1).smulRight (basisVec4 1) -
  (coordCLM4 2).smulRight (basisVec4 2) -
  (coordCLM4 3).smulRight (basisVec4 3)

lemma halfTurnPolar4_eq_clm : halfTurnPolar4 = ⇑halfTurnPolar4CLM := by
  ext z i
  fin_cases i <;>
    simp [halfTurnPolar4, halfTurnPolar4CLM, coordCLM4_apply, mkVec4, basisVec4_apply]

lemma contDiff_halfTurnPolar4 {r : WithTop ℕ∞} : ContDiff ℝ r halfTurnPolar4 := by
  rw [halfTurnPolar4_eq_clm]
  exact halfTurnPolar4CLM.contDiff

lemma halfTurnPolar4_shift_basis0 (z : Vec4) (t : ℝ) :
    halfTurnPolar4 (z + t • basisVec4 0) = halfTurnPolar4 z + t • basisVec4 0 := by
  ext i; fin_cases i <;> simp [halfTurnPolar4, basisVec4_apply]

@[simp] lemma projH4_halfTurnPolar4 (z : Vec4) :
    projH4 (halfTurnPolar4 z) = halfTurnPolar4 (projH4 z) := by
  ext i; fin_cases i <;> simp [projH4_eq_mkVec4, halfTurnPolar4]

lemma rayToZ4_halfTurnPolar4 (v₀ s : ℝ) (z : Vec4) :
    rayToZ4 v₀ s (halfTurnPolar4 z) = halfTurnPolar4 (rayToZ4 v₀ s z) := by
  ext i; fin_cases i <;> simp [rayToZ4_eq_mkVec4, halfTurnPolar4]

@[simp] lemma halfTurnPolar4_mem_cylH4 {v_lo v_hi : ℝ} {z : Vec4} :
    halfTurnPolar4 z ∈ cylH4 v_lo v_hi ↔ z ∈ cylH4 v_lo v_hi := by
  simp [cylH4, halfTurnPolar4]

lemma jacobianMat4_halfTurnPolar4 (z : Vec4) :
    jacobianMat4 halfTurnPolar4 z =
      !![1, 0,  0,  0;
         0, 1,  0,  0;
         0, 0, -1,  0;
         0, 0,  0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobianMat4, halfTurnPolar4, pderiv4_neg, pderiv4_coord]

lemma det_jacobianMat4_halfTurnPolar4 (z : Vec4) :
    (jacobianMat4 halfTurnPolar4 z).det = 1 := by
  rw [jacobianMat4_halfTurnPolar4 z, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]

/-- Exact transformation of `DoubleNullJetData4` under `halfTurnPolar4`. -/
def halfTurnJetData4 (J : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   z := J.Ω₀ (halfTurnPolar4 z)
  g22  z := J.g22 (halfTurnPolar4 z)
  g23  z := J.g23 (halfTurnPolar4 z)
  g33  z := J.g33 (halfTurnPolar4 z)
  b12  z := -J.b12 (halfTurnPolar4 z)
  b13  z := -J.b13 (halfTurnPolar4 z)
  k22  z := J.k22 (halfTurnPolar4 z)
  k23  z := J.k23 (halfTurnPolar4 z)
  k33  z := J.k33 (halfTurnPolar4 z)
  w1   z := J.w1 (halfTurnPolar4 z)
  b22  z := -J.b22 (halfTurnPolar4 z)
  b23  z := -J.b23 (halfTurnPolar4 z)
  h22  z := J.h22 (halfTurnPolar4 z)
  h23  z := J.h23 (halfTurnPolar4 z)
  h33  z := J.h33 (halfTurnPolar4 z)
  w2   z := J.w2 (halfTurnPolar4 z)
  b32  z := -J.b32 (halfTurnPolar4 z)
  b33  z := -J.b33 (halfTurnPolar4 z)
  tau3 z := J.tau3 (halfTurnPolar4 z)

/-- Exact global off-hypersurface pullback identity for `halfTurnPolar4` on `jetDoubleNullMetric4`. -/
lemma pullback_halfTurnPolar4_jetDoubleNullMetric4_eq (J : DoubleNullJetData4) (z : Vec4) :
    pullbackSym2_4 halfTurnPolar4 (jetDoubleNullMetric4 J) z =
      jetDoubleNullMetric4 (halfTurnJetData4 J) z := by
  have hz0 : (halfTurnPolar4 z) 0 = z 0 := by simp [halfTurnPolar4]
  have hp : projH4 (halfTurnPolar4 z) = halfTurnPolar4 (projH4 z) := projH4_halfTurnPolar4 z
  have hΩ : jetOmega4 (halfTurnJetData4 J) z = jetOmega4 J (halfTurnPolar4 z) := by
    simp [jetOmega4, halfTurnJetData4, hz0, hp]
  have hβ2 : jetBeta2 (halfTurnJetData4 J) z = -jetBeta2 J (halfTurnPolar4 z) := by
    simp [jetBeta2, halfTurnJetData4, hz0, hp]; ring
  have hβ3 : jetBeta3 (halfTurnJetData4 J) z = -jetBeta3 J (halfTurnPolar4 z) := by
    simp [jetBeta3, halfTurnJetData4, hz0, hp]; ring
  have hγ22 : jetGamma22 (halfTurnJetData4 J) z = jetGamma22 J (halfTurnPolar4 z) := by
    simp [jetGamma22, halfTurnJetData4, hz0, hp]
  have hγ23 : jetGamma23 (halfTurnJetData4 J) z = jetGamma23 J (halfTurnPolar4 z) := by
    simp [jetGamma23, halfTurnJetData4, hz0, hp]
  have hγ33 : jetGamma33 (halfTurnJetData4 J) z = jetGamma33 J (halfTurnPolar4 z) := by
    simp [jetGamma33, halfTurnJetData4, hz0, hp]
  unfold pullbackSym2_4 jetDoubleNullMetric4
  rw [jacobianMat4_halfTurnPolar4 z]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [doubleNullMetric4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, hΩ, hβ2, hβ3, hγ22, hγ23, hγ33] <;>
    ring

lemma mem_jetDoubleNullDomain4_halfTurnJetData4 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    {z : Vec4} :
    z ∈ jetDoubleNullDomain4 v_lo v_hi (halfTurnJetData4 J) ↔
      halfTurnPolar4 z ∈ jetDoubleNullDomain4 v_lo v_hi J := by
  have hz0 : (halfTurnPolar4 z) 0 = z 0 := by simp [halfTurnPolar4]
  have hp : projH4 (halfTurnPolar4 z) = halfTurnPolar4 (projH4 z) := projH4_halfTurnPolar4 z
  simp only [jetDoubleNullDomain4, mem_ofPred_eq, halfTurnPolar4_mem_cylH4,
    jetGamma22, jetGamma23, jetGamma33, halfTurnJetData4, hz0, hp]

lemma halfTurnJetData4_contDiffOn4 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi (halfTurnJetData4 J) := by
  have hm : MapsTo halfTurnPolar4 (cylH4 v_lo v_hi) (cylH4 v_lo v_hi) :=
    fun _ hz => halfTurnPolar4_mem_cylH4.mpr hz
  have hc : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) halfTurnPolar4 (cylH4 v_lo v_hi) :=
    contDiff_halfTurnPolar4.contDiffOn
  exact ⟨hJ.hΩ₀.comp hc hm, hJ.hg22.comp hc hm, hJ.hg23.comp hc hm, hJ.hg33.comp hc hm,
    (hJ.hb12.comp hc hm).neg, (hJ.hb13.comp hc hm).neg,
    hJ.hk22.comp hc hm, hJ.hk23.comp hc hm, hJ.hk33.comp hc hm,
    hJ.hw1.comp hc hm,
    (hJ.hb22.comp hc hm).neg, (hJ.hb23.comp hc hm).neg,
    hJ.hh22.comp hc hm, hJ.hh23.comp hc hm, hJ.hh33.comp hc hm,
    hJ.hw2.comp hc hm,
    (hJ.hb32.comp hc hm).neg, (hJ.hb33.comp hc hm).neg,
    hJ.htau3.comp hc hm⟩

lemma halfTurnJetData4_projInvOn4 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hproj : JetDataProjInvOn4 (cylH4 v_lo v_hi) J) :
    JetDataProjInvOn4 (cylH4 v_lo v_hi) (halfTurnJetData4 J) := by
  intro w hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
    hproj (halfTurnPolar4 w) (halfTurnPolar4_mem_cylH4.mpr hw)
  simp only [halfTurnJetData4, ← projH4_halfTurnPolar4]
  exact ⟨h1, h2, h3, h4, congr_arg Neg.neg h5, congr_arg Neg.neg h6,
    h7, h8, h9, h10, congr_arg Neg.neg h11, congr_arg Neg.neg h12,
    h13, h14, h15, h16, congr_arg Neg.neg h17, congr_arg Neg.neg h18, h19⟩

/-- **Global Off-Hypersurface `halfTurnPolar4` (`R_π`) Invariance of Vacuum Double-Null Jets**:
If a `C^3` vacuum double-null jet `J` on `cylH4 v_lo v_hi` has `halfTurnPolar4`-invariant Stage-0
data on `cylH4 v_lo v_hi` and `halfTurnPolar4`-covariant initial data at `{u = 0, v = v₀}`, then
all 19 fields of `halfTurnJetData4 J` agree with `J` on `cylH4 v_lo v_hi`, and
`jetDoubleNullDomain4 v_lo v_hi J` and `jetDoubleNullMetric4 J` are `halfTurnPolar4`-invariant. -/
theorem halfTurnPolar4_invariant_of_vacuum_jet {v_lo v_hi v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {J : DoubleNullJetData4}
    (hJ_3 : JetDataContDiffOn4 3 v_lo v_hi J)
    (hΩ_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    (hproj : JetDataProjInvOn4 (cylH4 v_lo v_hi) J)
    (hstage0 : ∀ w ∈ cylH4 v_lo v_hi,
      J.Ω₀ (halfTurnPolar4 w) = J.Ω₀ w ∧ J.g22 (halfTurnPolar4 w) = J.g22 w ∧
      J.g23 (halfTurnPolar4 w) = J.g23 w ∧ J.g33 (halfTurnPolar4 w) = J.g33 w)
    (hinit : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → w 1 = v₀ →
      -J.b12 (halfTurnPolar4 w) = J.b12 w ∧ -J.b13 (halfTurnPolar4 w) = J.b13 w ∧
      J.k22 (halfTurnPolar4 w) = J.k22 w ∧ J.k23 (halfTurnPolar4 w) = J.k23 w ∧
      J.k33 (halfTurnPolar4 w) = J.k33 w ∧
      J.w1 (halfTurnPolar4 w) = J.w1 w ∧
      J.h22 (halfTurnPolar4 w) = J.h22 w ∧ J.h23 (halfTurnPolar4 w) = J.h23 w ∧
      J.w2 (halfTurnPolar4 w) = J.w2 w)
    (hRic : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J) w μ ν = 0)
    (hdRic : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ∀ μ ν : Fin 4, pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J) u μ ν) w = 0) :
    JetDataEqOn4 (cylH4 v_lo v_hi) (halfTurnJetData4 J) J ∧
    (∀ z ∈ jetDoubleNullDomain4 v_lo v_hi J,
      halfTurnPolar4 z ∈ jetDoubleNullDomain4 v_lo v_hi J ∧
      pullbackSym2_4 halfTurnPolar4 (jetDoubleNullMetric4 J) z = jetDoubleNullMetric4 J z) := by
  let J' := halfTurnJetData4 J
  have hJ'_3 : JetDataContDiffOn4 3 v_lo v_hi J' := halfTurnJetData4_contDiffOn4 hJ_3
  have hΩ'_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J'.Ω₀ w :=
    fun w hw => hΩ_pos _ (halfTurnPolar4_mem_cylH4.mpr hw)
  have hg22'_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J'.g22 w :=
    fun w hw => hg22_pos _ (halfTurnPolar4_mem_cylH4.mpr hw)
  have hdet'_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J'.g22 w * J'.g33 w - (J'.g23 w) ^ 2 :=
    fun w hw => hdet_pos _ (halfTurnPolar4_mem_cylH4.mpr hw)
  let U := jetDoubleNullDomain4 v_lo v_hi J
  let U' := jetDoubleNullDomain4 v_lo v_hi J'
  have hU_open : IsOpen U := isOpen_jetDoubleNullDomain4 hJ_3
  have hU'_open : IsOpen U' := isOpen_jetDoubleNullDomain4 hJ'_3
  have hpb_curv : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → ∀ μ ν : Fin 4,
      ricci4 (jetDoubleNullMetric4 J') w μ ν = 0 ∧
      pderiv4 0 (fun y => ricci4 (jetDoubleNullMetric4 J') y μ ν) w = 0 := by
    intro w hw hw0 μ ν
    have hw_U' : w ∈ U' :=
      mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22'_pos w hw) (hdet'_pos w hw)
    exact ricci4_and_pderiv4_zero_of_pullback_on_H hU'_open hU_open
      (fun y hy => mem_jetDoubleNullDomain4_halfTurnJetData4.mp hy)
      contDiff_halfTurnPolar4.contDiffOn
      (fun y _ => by rw [det_jacobianMat4_halfTurnPolar4]; exact isUnit_one)
      halfTurnPolar4_shift_basis0
      (fun y _ t _ => by simp only [jacobianMat4_halfTurnPolar4])
      (fun y _ hy0 => by simp [halfTurnPolar4, hy0])
      (fun p q => (contDiffOn_jetDoubleNullMetric4 hJ_3 p q).mono fun _ hu => hu.1)
      (fun p q => (contDiffOn_jetDoubleNullMetric4 hJ'_3 p q).mono fun _ hu => hu.1)
      (fun z hz => (isLorentzian_jetDoubleNullMetric4 hΩ_pos z hz).isSymm)
      (fun _ hz => det_jetDoubleNullMetric4_ne_zero hΩ_pos hz)
      (fun _ hy => det_jetDoubleNullMetric4_ne_zero hΩ'_pos hy)
      (fun y _ => (pullback_halfTurnPolar4_jetDoubleNullMetric4_eq J y).symm)
      (fun z hz hz0 p q => hRic z hz.1 hz0 p q)
      (fun z hz hz0 p q => hdRic z hz.1 hz0 p q)
      hw_U' hw0 μ ν
  have heq : JetDataEqOn4 (cylH4 v_lo v_hi) J' J :=
    unique_doubleNullJet_on_ray_open (isOpen_cylH4 v_lo v_hi) Subset.rfl
      (fun _ hu => projH4_mem_cylH4.mpr hu)
      (fun _ hz _ hs => rayToZ4_mem_cylH4 hv₀ hs hz)
      hJ'_3 hJ_3 hΩ'_pos hg22'_pos hdet'_pos hΩ_pos hg22_pos hdet_pos
      (halfTurnJetData4_projInvOn4 hproj) hproj
      hstage0 hinit
      (fun w hw hw0 μ ν => (hpb_curv w hw hw0 μ ν).1)
      hRic
      (fun w hw hw0 μ ν => (hpb_curv w hw hw0 μ ν).2)
      hdRic
  have hmet : ∀ z ∈ cylH4 v_lo v_hi,
      jetDoubleNullMetric4 J' z = jetDoubleNullMetric4 J z :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 (fun _ hu => projH4_mem_cylH4.mpr hu) heq
  refine ⟨heq, fun z hz => ?_⟩
  have hzc : z ∈ cylH4 v_lo v_hi := hz.1
  have hγ_eq := hmet z hzc
  have hz_U' : z ∈ U' := by
    refine ⟨hzc, ?_, ?_⟩
    · change 0 < jetDoubleNullMetric4 J' z 2 2
      rw [hγ_eq]; exact hz.2.1
    · change 0 < jetDoubleNullMetric4 J' z 2 2 * jetDoubleNullMetric4 J' z 3 3 -
          (jetDoubleNullMetric4 J' z 2 3) ^ 2
      rw [hγ_eq]; exact hz.2.2
  exact ⟨mem_jetDoubleNullDomain4_halfTurnJetData4.mp hz_U',
    (pullback_halfTurnPolar4_jetDoubleNullMetric4_eq J z).trans hγ_eq⟩

/-- Open outer annulus cylinder `{z ∈ cylH4 v_lo v_hi | r_min < X² + Y²}`. -/
def annulusCylH4 (v_lo v_hi r_min : ℝ) : Set Vec4 :=
  {z ∈ cylH4 v_lo v_hi | r_min < (z 2) ^ 2 + (z 3) ^ 2}

lemma isOpen_annulusCylH4 (v_lo v_hi r_min : ℝ) :
    IsOpen (annulusCylH4 v_lo v_hi r_min) :=
  (isOpen_cylH4 v_lo v_hi).inter
    (isOpen_lt continuous_const
      (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2)))

lemma stereoTransition4_sq_sum {z : Vec4} (hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) :
    (stereoTransition4 z 2) ^ 2 + (stereoTransition4 z 3) ^ 2 =
      1 / ((z 2) ^ 2 + (z 3) ^ 2) := by
  simp only [stereoTransition4, mkVec4_two, mkVec4_three]
  field_simp [hz]

lemma stereoTransition4_mem_cylH4_of_annulus {v_lo v_hi : ℝ} {z : Vec4}
    (hz : z ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ)) :
    stereoTransition4 z ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ) := by
  obtain ⟨⟨hv, hlt4⟩, hgt⟩ := hz
  have hpos : 0 < (z 2) ^ 2 + (z 3) ^ 2 := by linarith
  have hne : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 := ne_of_gt hpos
  have hsq := stereoTransition4_sq_sum hne
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [stereoTransition4] using hv
  · rw [hsq, div_lt_iff₀ hpos]; linarith
  · rw [hsq, lt_div_iff₀ hpos]; linarith

lemma mem_annulusCylH4_of_stereoTransition4_mem {v_lo v_hi : ℝ} {z : Vec4}
    (hz : z ∈ cylH4 v_lo v_hi) (hne : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0)
    (hS : stereoTransition4 z ∈ cylH4 v_lo v_hi) :
    z ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ) := by
  have hpos : 0 < (z 2) ^ 2 + (z 3) ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) hne.symm
  have hlt4_S : (stereoTransition4 z 2) ^ 2 + (stereoTransition4 z 3) ^ 2 < 4 := hS.2
  rw [stereoTransition4_sq_sum hne, div_lt_iff₀ hpos] at hlt4_S
  exact ⟨hz, by linarith⟩

lemma contDiffOn_stereoTransition4 {r : WithTop ℕ∞} :
    ContDiffOn ℝ r stereoTransition4 {z : Vec4 | (z 2) ^ 2 + (z 3) ^ 2 ≠ 0} := by
  let U : Set Vec4 := {z : Vec4 | (z 2) ^ 2 + (z 3) ^ 2 ≠ 0}
  have heq : stereoTransition4 = fun z : Vec4 =>
      z 0 • basisVec4 0 + z 1 • basisVec4 1 +
        (z 2 / ((z 2) ^ 2 + (z 3) ^ 2)) • basisVec4 2 +
        (z 3 / ((z 2) ^ 2 + (z 3) ^ 2)) • basisVec4 3 := by
    ext z i; fin_cases i <;> simp [stereoTransition4, mkVec4, basisVec4_apply]
  rw [heq]
  have hc0 := contDiffOn_coord4 (n := r) 0 U
  have hc1 := contDiffOn_coord4 (n := r) 1 U
  have hc2 := contDiffOn_coord4 (n := r) 2 U
  have hc3 := contDiffOn_coord4 (n := r) 3 U
  have hρ := (hc2.pow 2).add (hc3.pow 2)
  exact (((hc0.smul contDiffOn_const).add (hc1.smul contDiffOn_const)).add
    ((hc2.div hρ fun _ hz => hz).smul contDiffOn_const)).add
    ((hc3.div hρ fun _ hz => hz).smul contDiffOn_const)

lemma stereoTransition4_shift_basis0 (z : Vec4) (t : ℝ) :
    stereoTransition4 (z + t • basisVec4 0) = stereoTransition4 z + t • basisVec4 0 := by
  ext i; fin_cases i <;> simp [stereoTransition4, basisVec4_apply]

@[simp] lemma projH4_stereoTransition4 (z : Vec4) :
    projH4 (stereoTransition4 z) = stereoTransition4 (projH4 z) := by
  ext i; fin_cases i <;> simp [projH4_eq_mkVec4, stereoTransition4]

lemma det_jacobianMat4_stereoTransition4 {z : Vec4} (hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) :
    (jacobianMat4 stereoTransition4 z).det = -1 / ((z 2) ^ 2 + (z 3) ^ 2) ^ 2 := by
  rw [jacobianMat4_stereoTransition4 hz, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
  field_simp [hz]
  ring

def stereoJac22 (z : Vec4) : ℝ :=
  ((z 3) ^ 2 - (z 2) ^ 2) / ((z 2) ^ 2 + (z 3) ^ 2) ^ 2

def stereoJac23 (z : Vec4) : ℝ :=
  -2 * (z 2) * (z 3) / ((z 2) ^ 2 + (z 3) ^ 2) ^ 2

def stereoJac33 (z : Vec4) : ℝ :=
  ((z 2) ^ 2 - (z 3) ^ 2) / ((z 2) ^ 2 + (z 3) ^ 2) ^ 2

def stereoInvJac22 (z : Vec4) : ℝ :=
  (z 3) ^ 2 - (z 2) ^ 2

def stereoInvJac23 (z : Vec4) : ℝ :=
  -2 * (z 2) * (z 3)

def stereoInvJac33 (z : Vec4) : ℝ :=
  (z 2) ^ 2 - (z 3) ^ 2

def stereoPullSym22 (t22 t23 t33 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  let sz := stereoTransition4 z
  (stereoJac22 z) ^ 2 * t22 sz + 2 * stereoJac22 z * stereoJac23 z * t23 sz +
    (stereoJac23 z) ^ 2 * t33 sz

def stereoPullSym23 (t22 t23 t33 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  let sz := stereoTransition4 z
  stereoJac22 z * stereoJac23 z * t22 sz +
    (stereoJac22 z * stereoJac33 z + (stereoJac23 z) ^ 2) * t23 sz +
    stereoJac23 z * stereoJac33 z * t33 sz

def stereoPullSym33 (t22 t23 t33 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  let sz := stereoTransition4 z
  (stereoJac23 z) ^ 2 * t22 sz + 2 * stereoJac23 z * stereoJac33 z * t23 sz +
    (stereoJac33 z) ^ 2 * t33 sz

def stereoPullVec2 (v2 v3 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  let sz := stereoTransition4 z
  stereoInvJac22 z * v2 sz + stereoInvJac23 z * v3 sz

def stereoPullVec3 (v2 v3 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  let sz := stereoTransition4 z
  stereoInvJac23 z * v2 sz + stereoInvJac33 z * v3 sz

/-- Exact transformation of South-chart `DoubleNullJetData4` under `stereoTransition4` into the
North chart on `{X² + Y² ≠ 0}`. -/
def stereoPullbackJetData4 (J_S : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   z := J_S.Ω₀ (stereoTransition4 z)
  g22    := stereoPullSym22 J_S.g22 J_S.g23 J_S.g33
  g23    := stereoPullSym23 J_S.g22 J_S.g23 J_S.g33
  g33    := stereoPullSym33 J_S.g22 J_S.g23 J_S.g33
  b12    := stereoPullVec2 J_S.b12 J_S.b13
  b13    := stereoPullVec3 J_S.b12 J_S.b13
  k22    := stereoPullSym22 J_S.k22 J_S.k23 J_S.k33
  k23    := stereoPullSym23 J_S.k22 J_S.k23 J_S.k33
  k33    := stereoPullSym33 J_S.k22 J_S.k23 J_S.k33
  w1   z := J_S.w1 (stereoTransition4 z)
  b22    := stereoPullVec2 J_S.b22 J_S.b23
  b23    := stereoPullVec3 J_S.b22 J_S.b23
  h22    := stereoPullSym22 J_S.h22 J_S.h23 J_S.h33
  h23    := stereoPullSym23 J_S.h22 J_S.h23 J_S.h33
  h33    := stereoPullSym33 J_S.h22 J_S.h23 J_S.h33
  w2   z := J_S.w2 (stereoTransition4 z)
  b32    := stereoPullVec2 J_S.b32 J_S.b33
  b33    := stereoPullVec3 J_S.b32 J_S.b33
  tau3 z := J_S.tau3 (stereoTransition4 z)

/-- Exact off-hypersurface North-South pullback identity for `jetDoubleNullMetric4` on
`{(z 2)² + (z 3)² ≠ 0}`. -/
lemma pullback_stereoTransition4_jetDoubleNullMetric4_eq (J_S : DoubleNullJetData4)
    {z : Vec4} (hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) :
    pullbackSym2_4 stereoTransition4 (jetDoubleNullMetric4 J_S) z =
      jetDoubleNullMetric4 (stereoPullbackJetData4 J_S) z := by
  let J' := stereoPullbackJetData4 J_S
  let sz := stereoTransition4 z
  have hz0 : sz 0 = z 0 := by simp [sz, stereoTransition4]
  have hp : projH4 sz = stereoTransition4 (projH4 z) := projH4_stereoTransition4 z
  have hjac_p : stereoJac22 (projH4 z) = stereoJac22 z ∧
      stereoJac23 (projH4 z) = stereoJac23 z ∧
      stereoJac33 (projH4 z) = stereoJac33 z ∧
      stereoInvJac22 (projH4 z) = stereoInvJac22 z ∧
      stereoInvJac23 (projH4 z) = stereoInvJac23 z ∧
      stereoInvJac33 (projH4 z) = stereoInvJac33 z := by
    simp [stereoJac22, stereoJac23, stereoJac33, stereoInvJac22, stereoInvJac23, stereoInvJac33]
  obtain ⟨hm22p, hm23p, hm33p, hn22p, hn23p, hn33p⟩ := hjac_p
  have hΩ : jetOmega4 J' z = jetOmega4 J_S sz := by
    simp [J', sz, jetOmega4, stereoPullbackJetData4, hz0, hp]
  have hβ2 : jetBeta2 J' z =
      stereoInvJac22 z * jetBeta2 J_S sz + stereoInvJac23 z * jetBeta3 J_S sz := by
    simp only [J', sz, jetBeta2, jetBeta3, stereoPullbackJetData4,
      stereoPullVec2, hz0, hp, hn22p, hn23p]
    ring
  have hβ3 : jetBeta3 J' z =
      stereoInvJac23 z * jetBeta2 J_S sz + stereoInvJac33 z * jetBeta3 J_S sz := by
    simp only [J', sz, jetBeta2, jetBeta3, stereoPullbackJetData4,
      stereoPullVec3, hz0, hp, hn23p, hn33p]
    ring
  have hγ22 : jetGamma22 J' z =
      (stereoJac22 z) ^ 2 * jetGamma22 J_S sz +
        2 * stereoJac22 z * stereoJac23 z * jetGamma23 J_S sz +
        (stereoJac23 z) ^ 2 * jetGamma33 J_S sz := by
    simp only [J', sz, jetGamma22, jetGamma23, jetGamma33, stereoPullbackJetData4,
      stereoPullSym22, hz0, hp, hm22p, hm23p]
    ring
  have hγ23 : jetGamma23 J' z =
      stereoJac22 z * stereoJac23 z * jetGamma22 J_S sz +
        (stereoJac22 z * stereoJac33 z + (stereoJac23 z) ^ 2) * jetGamma23 J_S sz +
        stereoJac23 z * stereoJac33 z * jetGamma33 J_S sz := by
    simp only [J', sz, jetGamma22, jetGamma23, jetGamma33, stereoPullbackJetData4,
      stereoPullSym23, hz0, hp, hm22p, hm23p, hm33p]
    ring
  have hγ33 : jetGamma33 J' z =
      (stereoJac23 z) ^ 2 * jetGamma22 J_S sz +
        2 * stereoJac23 z * stereoJac33 z * jetGamma23 J_S sz +
        (stereoJac33 z) ^ 2 * jetGamma33 J_S sz := by
    simp only [J', sz, jetGamma22, jetGamma23, jetGamma33, stereoPullbackJetData4,
      stereoPullSym33, hz0, hp, hm23p, hm33p]
    ring
  have hmn1 : stereoJac22 z * stereoInvJac22 z + stereoJac23 z * stereoInvJac23 z = 1 := by
    unfold stereoJac22 stereoJac23 stereoInvJac22 stereoInvJac23
    field_simp [hz]; ring
  have hmn2 : stereoJac22 z * stereoInvJac23 z + stereoJac23 z * stereoInvJac33 z = 0 := by
    unfold stereoJac22 stereoJac23 stereoInvJac23 stereoInvJac33
    field_simp [hz]; ring
  have hmn3 : stereoJac23 z * stereoInvJac22 z + stereoJac33 z * stereoInvJac23 z = 0 := by
    unfold stereoJac23 stereoJac33 stereoInvJac22 stereoInvJac23
    field_simp [hz]; ring
  have hmn4 : stereoJac23 z * stereoInvJac23 z + stereoJac33 z * stereoInvJac33 z = 1 := by
    unfold stereoJac23 stereoJac33 stereoInvJac23 stereoInvJac33
    field_simp [hz]; ring
  have hs2 : -(jetGamma22 J' z * jetBeta2 J' z + jetGamma23 J' z * jetBeta3 J' z) =
      stereoJac22 z * (-(jetGamma22 J_S sz * jetBeta2 J_S sz + jetGamma23 J_S sz * jetBeta3 J_S sz)) +
      stereoJac23 z * (-(jetGamma23 J_S sz * jetBeta2 J_S sz + jetGamma33 J_S sz * jetBeta3 J_S sz)) := by
    rw [hγ22, hγ23, hβ2, hβ3]
    linear_combination
      -(stereoJac22 z * jetGamma22 J_S sz + stereoJac23 z * jetGamma23 J_S sz) *
        jetBeta2 J_S sz * hmn1 -
      (stereoJac22 z * jetGamma22 J_S sz + stereoJac23 z * jetGamma23 J_S sz) *
        jetBeta3 J_S sz * hmn2 -
      (stereoJac22 z * jetGamma23 J_S sz + stereoJac23 z * jetGamma33 J_S sz) *
        jetBeta2 J_S sz * hmn3 -
      (stereoJac22 z * jetGamma23 J_S sz + stereoJac23 z * jetGamma33 J_S sz) *
        jetBeta3 J_S sz * hmn4
  have hs3 : -(jetGamma23 J' z * jetBeta2 J' z + jetGamma33 J' z * jetBeta3 J' z) =
      stereoJac23 z * (-(jetGamma22 J_S sz * jetBeta2 J_S sz + jetGamma23 J_S sz * jetBeta3 J_S sz)) +
      stereoJac33 z * (-(jetGamma23 J_S sz * jetBeta2 J_S sz + jetGamma33 J_S sz * jetBeta3 J_S sz)) := by
    rw [hγ23, hγ33, hβ2, hβ3]
    linear_combination
      -(stereoJac23 z * jetGamma22 J_S sz + stereoJac33 z * jetGamma23 J_S sz) *
        jetBeta2 J_S sz * hmn1 -
      (stereoJac23 z * jetGamma22 J_S sz + stereoJac33 z * jetGamma23 J_S sz) *
        jetBeta3 J_S sz * hmn2 -
      (stereoJac23 z * jetGamma23 J_S sz + stereoJac33 z * jetGamma33 J_S sz) *
        jetBeta2 J_S sz * hmn3 -
      (stereoJac23 z * jetGamma23 J_S sz + stereoJac33 z * jetGamma33 J_S sz) *
        jetBeta3 J_S sz * hmn4
  have hg11 : jetGamma22 J' z * (jetBeta2 J' z) ^ 2 +
      2 * jetGamma23 J' z * jetBeta2 J' z * jetBeta3 J' z +
      jetGamma33 J' z * (jetBeta3 J' z) ^ 2 =
      jetGamma22 J_S sz * (jetBeta2 J_S sz) ^ 2 +
        2 * jetGamma23 J_S sz * jetBeta2 J_S sz * jetBeta3 J_S sz +
        jetGamma33 J_S sz * (jetBeta3 J_S sz) ^ 2 := by
    have hq2 : stereoJac22 z * jetBeta2 J' z + stereoJac23 z * jetBeta3 J' z = jetBeta2 J_S sz := by
      rw [hβ2, hβ3]
      linear_combination (jetBeta2 J_S sz) * hmn1 + (jetBeta3 J_S sz) * hmn2
    have hq3 : stereoJac23 z * jetBeta2 J' z + stereoJac33 z * jetBeta3 J' z = jetBeta3 J_S sz := by
      rw [hβ2, hβ3]
      linear_combination (jetBeta2 J_S sz) * hmn3 + (jetBeta3 J_S sz) * hmn4
    calc jetGamma22 J' z * (jetBeta2 J' z) ^ 2 +
          2 * jetGamma23 J' z * jetBeta2 J' z * jetBeta3 J' z +
          jetGamma33 J' z * (jetBeta3 J' z) ^ 2
        = jetGamma22 J_S sz * (stereoJac22 z * jetBeta2 J' z + stereoJac23 z * jetBeta3 J' z) ^ 2 +
            2 * jetGamma23 J_S sz *
              (stereoJac22 z * jetBeta2 J' z + stereoJac23 z * jetBeta3 J' z) *
              (stereoJac23 z * jetBeta2 J' z + stereoJac33 z * jetBeta3 J' z) +
            jetGamma33 J_S sz * (stereoJac23 z * jetBeta2 J' z + stereoJac33 z * jetBeta3 J' z) ^ 2 := by
          rw [hγ22, hγ23, hγ33]; ring
      _ = _ := by rw [hq2, hq3]
  have hjac_eq : jacobianMat4 stereoTransition4 z =
      !![1, 0, 0,              0;
         0, 1, 0,              0;
         0, 0, stereoJac22 z,  stereoJac23 z;
         0, 0, stereoJac23 z,  stereoJac33 z] := by
    simpa [stereoJac22, stereoJac23, stereoJac33] using jacobianMat4_stereoTransition4 hz
  change (jacobianMat4 stereoTransition4 z)ᵀ * jetDoubleNullMetric4 J_S sz *
    jacobianMat4 stereoTransition4 z = jetDoubleNullMetric4 J' z
  unfold jetDoubleNullMetric4
  rw [hjac_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [doubleNullMetric4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] <;>
    (try rw [hΩ]) <;> (try rw [hg11]) <;> (try rw [hs2]) <;> (try rw [hs3]) <;>
    (try rw [hγ22]) <;> (try rw [hγ23]) <;> (try rw [hγ33]) <;>
    ring

private lemma contDiffOn_stereoPullback_fields {r : ℕ} {v_lo v_hi : ℝ}
    {J_S : DoubleNullJetData4} (hJ_S : JetDataContDiffOn4 r v_lo v_hi J_S) :
    let Ua := annulusCylH4 v_lo v_hi (1 / 4 : ℝ)
    let J' := stereoPullbackJetData4 J_S
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.b12 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.b13 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.k22 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.k23 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.k33 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.w1 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.b22 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.b23 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.h22 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.h23 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.h33 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.w2 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.b32 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.b33 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.tau3 Ua := by
  let Ua := annulusCylH4 v_lo v_hi (1 / 4 : ℝ)
  have hρ_ne : ∀ z ∈ Ua, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
    fun z hz => ne_of_gt (by linarith [hz.2])
  have hρ2_ne : ∀ z ∈ Ua, ((z 2) ^ 2 + (z 3) ^ 2) ^ 2 ≠ 0 :=
    fun z hz => pow_ne_zero 2 (hρ_ne z hz)
  have hS_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) stereoTransition4 Ua :=
    contDiffOn_stereoTransition4.mono fun z hz => hρ_ne z hz
  have hS_maps : MapsTo stereoTransition4 Ua (cylH4 v_lo v_hi) :=
    fun z hz => (stereoTransition4_mem_cylH4_of_annulus hz).1
  have hc2 := contDiffOn_coord4 (n := ((r : ℕ∞) : WithTop ℕ∞)) 2 Ua
  have hc3 := contDiffOn_coord4 (n := ((r : ℕ∞) : WithTop ℕ∞)) 3 Ua
  have hρ_sq := ((hc2.pow 2).add (hc3.pow 2)).pow 2
  have hm22 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) stereoJac22 Ua :=
    ((hc3.pow 2).sub (hc2.pow 2)).div hρ_sq hρ2_ne
  have hm23 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) stereoJac23 Ua :=
    (((contDiffOn_const (c := (-2 : ℝ))).mul hc2).mul hc3).div hρ_sq hρ2_ne
  have hm33 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) stereoJac33 Ua :=
    ((hc2.pow 2).sub (hc3.pow 2)).div hρ_sq hρ2_ne
  have hn22 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) stereoInvJac22 Ua :=
    (hc3.pow 2).sub (hc2.pow 2)
  have hn23 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) stereoInvJac23 Ua :=
    ((contDiffOn_const (c := (-2 : ℝ))).mul hc2).mul hc3
  have hn33 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) stereoInvJac33 Ua :=
    (hc2.pow 2).sub (hc3.pow 2)
  have hvec : ∀ {v2 v3 : Vec4 → ℝ},
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) v2 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) v3 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (stereoPullVec2 v2 v3) Ua ∧
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (stereoPullVec3 v2 v3) Ua := by
    intro v2 v3 hv2 hv3
    have hs2 := hv2.comp hS_cd hS_maps
    have hs3 := hv3.comp hS_cd hS_maps
    exact ⟨(hn22.mul hs2).add (hn23.mul hs3), (hn23.mul hs2).add (hn33.mul hs3)⟩
  have hsym : ∀ {t22 t23 t33 : Vec4 → ℝ},
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) t22 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) t23 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) t33 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (stereoPullSym22 t22 t23 t33) Ua ∧
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (stereoPullSym23 t22 t23 t33) Ua ∧
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (stereoPullSym33 t22 t23 t33) Ua := by
    intro t22 t23 t33 ht22 ht23 ht33
    have hs22 := ht22.comp hS_cd hS_maps
    have hs23 := ht23.comp hS_cd hS_maps
    have hs33 := ht33.comp hS_cd hS_maps
    refine ⟨(((hm22.pow 2).mul hs22).add
              ((((contDiffOn_const (c := (2 : ℝ))).mul hm22).mul hm23).mul hs23)).add
              ((hm23.pow 2).mul hs33),
            (((hm22.mul hm23).mul hs22).add
              (((hm22.mul hm33).add (hm23.pow 2)).mul hs23)).add
              ((hm23.mul hm33).mul hs33),
            (((hm23.pow 2).mul hs22).add
              ((((contDiffOn_const (c := (2 : ℝ))).mul hm23).mul hm33).mul hs23)).add
              ((hm33.pow 2).mul hs33)⟩
  obtain ⟨hb12, hb13⟩ := hvec hJ_S.hb12 hJ_S.hb13
  obtain ⟨hk22, hk23, hk33⟩ := hsym hJ_S.hk22 hJ_S.hk23 hJ_S.hk33
  obtain ⟨hb22, hb23⟩ := hvec hJ_S.hb22 hJ_S.hb23
  obtain ⟨hh22, hh23, hh33⟩ := hsym hJ_S.hh22 hJ_S.hh23 hJ_S.hh33
  obtain ⟨hb32, hb33⟩ := hvec hJ_S.hb32 hJ_S.hb33
  exact ⟨hb12, hb13, hk22, hk23, hk33, hJ_S.hw1.comp hS_cd hS_maps,
    hb22, hb23, hh22, hh23, hh33, hJ_S.hw2.comp hS_cd hS_maps,
    hb32, hb33, hJ_S.htau3.comp hS_cd hS_maps⟩

private lemma contDiffOn_radialBlend {r : ℕ} {v_lo v_hi a r₁ : ℝ}
    (ha : (1 / 4 : ℝ) < a) (har : a < r₁)
    {fN fS : Vec4 → ℝ}
    (hfN : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) fN (cylH4 v_lo v_hi))
    (hfS : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) fS (annulusCylH4 v_lo v_hi (1 / 4 : ℝ))) :
    let ψ : Vec4 → ℝ := fun z =>
      Real.smoothTransition ((((z 2) ^ 2 + (z 3) ^ 2) - a) / (r₁ - a))
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => (1 - ψ z) * fN z + ψ z * fS z)
      (cylH4 v_lo v_hi) := by
  intro ψ
  have hψ_cd : ContDiff ℝ ((r : ℕ∞) : WithTop ℕ∞) ψ := by
    have harg : ContDiff ℝ ((r : ℕ∞) : WithTop ℕ∞)
        (fun z : Vec4 => (((z 2) ^ 2 + (z 3) ^ 2) - a) / (r₁ - a)) :=
      ((((contDiff_coord4 2).pow 2).add ((contDiff_coord4 3).pow 2)).sub contDiff_const).div_const
        (r₁ - a)
    exact (Real.smoothTransition.contDiff (n := (r : ℕ∞))).comp harg
  let U_in : Set Vec4 := {z ∈ cylH4 v_lo v_hi | (z 2) ^ 2 + (z 3) ^ 2 < a}
  have hU_in_open : IsOpen U_in :=
    (isOpen_cylH4 v_lo v_hi).inter
      (isOpen_lt (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
        continuous_const)
  let Ua := annulusCylH4 v_lo v_hi (1 / 4 : ℝ)
  have hUa_open : IsOpen Ua := isOpen_annulusCylH4 v_lo v_hi (1 / 4 : ℝ)
  have hF_Ua : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun z => (1 - ψ z) * fN z + ψ z * fS z) Ua :=
    ((contDiffOn_const.sub hψ_cd.contDiffOn).mul (hfN.mono fun _ hz => hz.1)).add
      (hψ_cd.contDiffOn.mul hfS)
  have hF_in : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun z => (1 - ψ z) * fN z + ψ z * fS z) U_in := by
    refine (hfN.mono fun _ hz => hz.1).congr fun z hz => ?_
    have hle : (((z 2) ^ 2 + (z 3) ^ 2) - a) / (r₁ - a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hz.2]) (by linarith [har])
    have hψ0 : ψ z = 0 := Real.smoothTransition.zero_of_nonpos hle
    simp [hψ0]
  intro z hz
  by_cases hlt : (z 2) ^ 2 + (z 3) ^ 2 < a
  · exact ((hF_in.contDiffAt (hU_in_open.mem_nhds ⟨hz, hlt⟩)).contDiffWithinAt)
  · have hgt : (1 / 4 : ℝ) < (z 2) ^ 2 + (z 3) ^ 2 := by linarith
    exact ((hF_Ua.contDiffAt (hUa_open.mem_nhds ⟨hz, hgt⟩)).contDiffWithinAt)

/-- **Global Off-Hypersurface North-South `stereoTransition4` Compatibility of Vacuum Jets**:
If `J_N, J_S` are `C^3` vacuum double-null jets on `cylH4 v_lo v_hi` (`v₀ ∈ Ioo v_lo v_hi`) with
chart-compatible Stage-0 data on the equatorial overlap `annulusCylH4 v_lo v_hi (1 / 4)` and
chart-compatible single-sphere initial data at `{u = 0, v = v₀}`, then all 19 fields of `J_N` and
`stereoPullbackJetData4 J_S` coincide across `annulusCylH4 v_lo v_hi (1 / 4)`, and
`pullbackSym2_4 stereoTransition4 (jetDoubleNullMetric4 J_S) z = jetDoubleNullMetric4 J_N z` holds
everywhere on `{z ∈ jetDoubleNullDomain4 v_lo v_hi J_N | X² + Y² ≠ 0 ∧ stereoTransition4 z ∈ jetDoubleNullDomain4 v_lo v_hi J_S}`. -/
theorem stereoTransition4_compat_of_vacuum_jets {v_lo v_hi v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {J_N J_S : DoubleNullJetData4}
    (hJN_3 : JetDataContDiffOn4 3 v_lo v_hi J_N)
    (hJS_3 : JetDataContDiffOn4 3 v_lo v_hi J_S)
    (hΩN_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_N.Ω₀ w)
    (hg22N_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_N.g22 w)
    (hdetN_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_N.g22 w * J_N.g33 w - (J_N.g23 w) ^ 2)
    (hΩS_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_S.Ω₀ w)
    (hg22S_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_S.g22 w)
    (hdetS_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_S.g22 w * J_S.g33 w - (J_S.g23 w) ^ 2)
    (hprojN : JetDataProjInvOn4 (cylH4 v_lo v_hi) J_N)
    (hprojS : JetDataProjInvOn4 (cylH4 v_lo v_hi) J_S)
    (hstage0 : ∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ),
      let J' := stereoPullbackJetData4 J_S
      J_N.Ω₀ w = J'.Ω₀ w ∧ J_N.g22 w = J'.g22 w ∧
      J_N.g23 w = J'.g23 w ∧ J_N.g33 w = J'.g33 w)
    (hinit : ∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ), w 0 = 0 → w 1 = v₀ →
      let J' := stereoPullbackJetData4 J_S
      J_N.b12 w = J'.b12 w ∧ J_N.b13 w = J'.b13 w ∧
      J_N.k22 w = J'.k22 w ∧ J_N.k23 w = J'.k23 w ∧ J_N.k33 w = J'.k33 w ∧
      J_N.w1 w = J'.w1 w ∧
      J_N.h22 w = J'.h22 w ∧ J_N.h23 w = J'.h23 w ∧
      J_N.w2 w = J'.w2 w)
    (hRicN : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J_N) w μ ν = 0)
    (hRicS : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J_S) w μ ν = 0)
    (hdRicN : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ∀ μ ν : Fin 4, pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_N) u μ ν) w = 0)
    (hdRicS : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ∀ μ ν : Fin 4, pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_S) u μ ν) w = 0) :
    JetDataEqOn4 (annulusCylH4 v_lo v_hi (1 / 4 : ℝ)) J_N (stereoPullbackJetData4 J_S) ∧
    (∀ z ∈ jetDoubleNullDomain4 v_lo v_hi J_N,
      (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
      stereoTransition4 z ∈ jetDoubleNullDomain4 v_lo v_hi J_S →
      pullbackSym2_4 stereoTransition4 (jetDoubleNullMetric4 J_S) z =
        jetDoubleNullMetric4 J_N z) := by
  let J' := stereoPullbackJetData4 J_S
  have hproj' : JetDataProjInvOn4 (annulusCylH4 v_lo v_hi (1 / 4 : ℝ)) J' := by
    intro w hw
    have hSw := (stereoTransition4_mem_cylH4_of_annulus hw).1
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
      hprojS (stereoTransition4 w) hSw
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
    simp only [J', stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
      stereoPullVec2, stereoPullVec3, hp, jm22, jm23, jm33, jn22, jn23, jn33,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
    trivial
  obtain ⟨hS_b12, hS_b13, hS_k22, hS_k23, hS_k33, hS_w1, hS_b22, hS_b23,
    hS_h22, hS_h23, hS_h33, hS_w2, hS_b32, hS_b33, hS_tau3⟩ :=
    contDiffOn_stereoPullback_fields hJS_3
  have heq_ann : JetDataEqOn4 (annulusCylH4 v_lo v_hi (1 / 4 : ℝ)) J_N J' := by
    intro z₀ hz₀
    set ρ₀ := (z₀ 2) ^ 2 + (z₀ 3) ^ 2
    have hρ₀_gt : (1 / 4 : ℝ) < ρ₀ := hz₀.2
    let a : ℝ := (1 / 4 : ℝ) + (ρ₀ - 1 / 4) / 3
    let r₁ : ℝ := (1 / 4 : ℝ) + 2 * (ρ₀ - 1 / 4) / 3
    have ha : (1 / 4 : ℝ) < a := by dsimp [a]; linarith
    have har : a < r₁ := by dsimp [a, r₁]; linarith
    have hr₁_lt : r₁ < ρ₀ := by dsimp [r₁]; linarith
    let ψ : Vec4 → ℝ := fun z =>
      Real.smoothTransition ((((z 2) ^ 2 + (z 3) ^ 2) - a) / (r₁ - a))
    have hψ_proj : ∀ z : Vec4, ψ (projH4 z) = ψ z := fun z => by simp [ψ]
    let J_tilde : DoubleNullJetData4 :=
      { Ω₀   := J_N.Ω₀
        g22  := J_N.g22
        g23  := J_N.g23
        g33  := J_N.g33
        b12  := fun z => (1 - ψ z) * J_N.b12 z + ψ z * J'.b12 z
        b13  := fun z => (1 - ψ z) * J_N.b13 z + ψ z * J'.b13 z
        k22  := fun z => (1 - ψ z) * J_N.k22 z + ψ z * J'.k22 z
        k23  := fun z => (1 - ψ z) * J_N.k23 z + ψ z * J'.k23 z
        k33  := fun z => (1 - ψ z) * J_N.k33 z + ψ z * J'.k33 z
        w1   := fun z => (1 - ψ z) * J_N.w1 z + ψ z * J'.w1 z
        b22  := fun z => (1 - ψ z) * J_N.b22 z + ψ z * J'.b22 z
        b23  := fun z => (1 - ψ z) * J_N.b23 z + ψ z * J'.b23 z
        h22  := fun z => (1 - ψ z) * J_N.h22 z + ψ z * J'.h22 z
        h23  := fun z => (1 - ψ z) * J_N.h23 z + ψ z * J'.h23 z
        h33  := fun z => (1 - ψ z) * J_N.h33 z + ψ z * J'.h33 z
        w2   := fun z => (1 - ψ z) * J_N.w2 z + ψ z * J'.w2 z
        b32  := fun z => (1 - ψ z) * J_N.b32 z + ψ z * J'.b32 z
        b33  := fun z => (1 - ψ z) * J_N.b33 z + ψ z * J'.b33 z
        tau3 := fun z => (1 - ψ z) * J_N.tau3 z + ψ z * J'.tau3 z }
    have hJt_3 : JetDataContDiffOn4 3 v_lo v_hi J_tilde :=
      ⟨hJN_3.hΩ₀, hJN_3.hg22, hJN_3.hg23, hJN_3.hg33,
       contDiffOn_radialBlend ha har hJN_3.hb12 hS_b12,
       contDiffOn_radialBlend ha har hJN_3.hb13 hS_b13,
       contDiffOn_radialBlend ha har hJN_3.hk22 hS_k22,
       contDiffOn_radialBlend ha har hJN_3.hk23 hS_k23,
       contDiffOn_radialBlend ha har hJN_3.hk33 hS_k33,
       contDiffOn_radialBlend ha har hJN_3.hw1 hS_w1,
       contDiffOn_radialBlend ha har hJN_3.hb22 hS_b22,
       contDiffOn_radialBlend ha har hJN_3.hb23 hS_b23,
       contDiffOn_radialBlend ha har hJN_3.hh22 hS_h22,
       contDiffOn_radialBlend ha har hJN_3.hh23 hS_h23,
       contDiffOn_radialBlend ha har hJN_3.hh33 hS_h33,
       contDiffOn_radialBlend ha har hJN_3.hw2 hS_w2,
       contDiffOn_radialBlend ha har hJN_3.hb32 hS_b32,
       contDiffOn_radialBlend ha har hJN_3.hb33 hS_b33,
       contDiffOn_radialBlend ha har hJN_3.htau3 hS_tau3⟩
    let W : Set Vec4 := annulusCylH4 v_lo v_hi r₁
    have hW_open : IsOpen W := isOpen_annulusCylH4 v_lo v_hi r₁
    have hW_sub : W ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1
    have hW_ann : W ⊆ annulusCylH4 v_lo v_hi (1 / 4 : ℝ) :=
      fun _ hw => ⟨hw.1, by linarith [hw.2, ha, har]⟩
    have hW_proj : ∀ u ∈ W, projH4 u ∈ W :=
      fun u hu => ⟨projH4_mem_cylH4.mpr hu.1, by simpa using hu.2⟩
    have hW_ray : ∀ z ∈ W, ∀ s ∈ Icc (0 : ℝ) 1, rayToZ4 v₀ s z ∈ W :=
      fun z hz s hs => ⟨rayToZ4_mem_cylH4 hv₀ hs hz.1, by simpa [rayToZ4_eq_mkVec4] using hz.2⟩
    have hψ_one : ∀ w ∈ W, ψ w = 1 := by
      intro w hw
      apply Real.smoothTransition.one_of_one_le
      rw [one_le_div (by linarith [har])]
      linarith [hw.2]
    have hJt_eq_J' : JetDataEqOn4 W J_tilde J' := by
      intro w hw
      obtain ⟨hs1, hs2, hs3, hs4⟩ : J_N.Ω₀ w = J'.Ω₀ w ∧ J_N.g22 w = J'.g22 w ∧
          J_N.g23 w = J'.g23 w ∧ J_N.g33 w = J'.g33 w := hstage0 w (hW_ann hw)
      have h1 := hψ_one w hw
      simp [J_tilde, h1, hs1, hs2, hs3, hs4]
    have hmet_Jt : ∀ u ∈ W,
        jetDoubleNullMetric4 J_tilde u =
          pullbackSym2_4 stereoTransition4 (jetDoubleNullMetric4 J_S) u := by
      intro u hu
      have hne : (u 2) ^ 2 + (u 3) ^ 2 ≠ 0 := ne_of_gt (by linarith [hu.2, ha, har])
      exact (jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj hJt_eq_J' u hu).trans
        (pullback_stereoTransition4_jetDoubleNullMetric4_eq J_S hne).symm
    -- Transfer `Ric = 0` and `∂_u Ric = 0` to `J_tilde` on `{w ∈ W | w 0 = 0}`:
    let U_S := jetDoubleNullDomain4 v_lo v_hi J_S
    have hUS_open : IsOpen U_S := isOpen_jetDoubleNullDomain4 hJS_3
    let U_t := W ∩ jetDoubleNullDomain4 v_lo v_hi J_tilde ∩
      (stereoTransition4 ⁻¹' U_S)
    have hUt_open : IsOpen U_t := by
      have h1 : IsOpen (W ∩ jetDoubleNullDomain4 v_lo v_hi J_tilde) :=
        hW_open.inter (isOpen_jetDoubleNullDomain4 hJt_3)
      have hcont_S : ContinuousOn stereoTransition4 W :=
        (contDiffOn_stereoTransition4 (r := 0)).continuousOn.mono
          fun u hu => ne_of_gt (by linarith [hu.2, ha, har])
      exact (hcont_S.mono inter_subset_left).isOpen_inter_preimage h1 hUS_open
    have hΩt_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_tilde.Ω₀ w := hΩN_pos
    have hg22t_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_tilde.g22 w := hg22N_pos
    have hdett_pos : ∀ w ∈ cylH4 v_lo v_hi,
        0 < J_tilde.g22 w * J_tilde.g33 w - (J_tilde.g23 w) ^ 2 := hdetN_pos
    have hcurv_Jt : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4,
        ricci4 (jetDoubleNullMetric4 J_tilde) w μ ν = 0 ∧
        pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_tilde) u μ ν) w = 0 := by
      intro w hw hw0 μ ν
      have hwc := hW_sub hw
      have hw_Sw : stereoTransition4 w ∈ cylH4 v_lo v_hi :=
        (stereoTransition4_mem_cylH4_of_annulus (hW_ann hw)).1
      have hw_Sw0 : (stereoTransition4 w) 0 = 0 := by simp [stereoTransition4, hw0]
      have hw_Ut : w ∈ U_t :=
        ⟨⟨hw, mem_jetDoubleNullDomain4_of_zero hwc hw0 (hg22t_pos w hwc) (hdett_pos w hwc)⟩,
         mem_jetDoubleNullDomain4_of_zero hw_Sw hw_Sw0
           (hg22S_pos _ hw_Sw) (hdetS_pos _ hw_Sw)⟩
      exact ricci4_and_pderiv4_zero_of_pullback_on_H hUt_open hUS_open
        (fun y hy => hy.2)
        (contDiffOn_stereoTransition4.mono
          fun y hy => ne_of_gt (by linarith [hy.1.1.2, ha, har]))
        (fun y hy => by
          have hne : (y 2) ^ 2 + (y 3) ^ 2 ≠ 0 :=
            ne_of_gt (by linarith [hy.1.1.2, ha, har])
          rw [det_jacobianMat4_stereoTransition4 hne]
          exact isUnit_iff_ne_zero.mpr (div_ne_zero (by norm_num) (pow_ne_zero 2 hne)))
        stereoTransition4_shift_basis0
        (fun y hy t ht => by
          have hne1 : ((y + t • basisVec4 0) 2) ^ 2 + ((y + t • basisVec4 0) 3) ^ 2 ≠ 0 :=
            ne_of_gt (by linarith [ht.1.1.2, ha, har])
          have hne2 : (y 2) ^ 2 + (y 3) ^ 2 ≠ 0 :=
            ne_of_gt (by linarith [hy.1.1.2, ha, har])
          rw [jacobianMat4_stereoTransition4 hne1, jacobianMat4_stereoTransition4 hne2]
          simp [basisVec4_apply])
        (fun y _ hy0 => by simp [stereoTransition4, hy0])
        (fun p q => (contDiffOn_jetDoubleNullMetric4 hJS_3 p q).mono fun _ hu => hu.1)
        (fun p q => (contDiffOn_jetDoubleNullMetric4 hJt_3 p q).mono fun _ hu => hu.1.2.1)
        (fun z hz => (isLorentzian_jetDoubleNullMetric4 hΩS_pos z hz).isSymm)
        (fun _ hz => det_jetDoubleNullMetric4_ne_zero hΩS_pos hz)
        (fun _ hy => det_jetDoubleNullMetric4_ne_zero hΩt_pos hy.1.2)
        (fun y hy => hmet_Jt y hy.1.1)
        (fun z hz hz0 p q => hRicS z hz.1 hz0 p q)
        (fun z hz hz0 p q => hdRicS z hz.1 hz0 p q)
        hw_Ut hw0 μ ν
    have hproj_Jt : JetDataProjInvOn4 W J_tilde := by
      intro w hw
      obtain ⟨h1, h2, h3, h4, _⟩ := hprojN w (hW_sub hw)
      obtain ⟨_, _, _, _, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19⟩ :=
        hproj' w (hW_ann hw)
      have h1w := hψ_one w hw
      have h1p := hψ_one (projH4 w) (hW_proj w hw)
      simp only [J_tilde, h1w, h1p, sub_self, zero_mul, one_mul, zero_add]
      exact ⟨h1, h2, h3, h4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16,
        p17, p18, p19⟩
    have heq_W : JetDataEqOn4 W J_N J_tilde :=
      unique_doubleNullJet_on_ray_open hW_open hW_sub hW_proj hW_ray
        hJN_3 hJt_3 hΩN_pos hg22N_pos hdetN_pos hΩt_pos hg22t_pos hdett_pos
        (fun w hw => hprojN w (hW_sub hw)) hproj_Jt
        (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩)
        (fun w hw hw0 hw1 => by
          have h1 := hψ_one w hw
          simp only [J_tilde, h1, sub_self, zero_mul, one_mul, zero_add]
          exact hinit w (hW_ann hw) hw0 hw1)
        (fun w hw hw0 μ ν => hRicN w (hW_sub hw) hw0 μ ν)
        (fun w hw hw0 μ ν => (hcurv_Jt w hw hw0 μ ν).1)
        (fun w hw hw0 μ ν => hdRicN w (hW_sub hw) hw0 μ ν)
        (fun w hw hw0 μ ν => (hcurv_Jt w hw hw0 μ ν).2)
    have hz₀_W : z₀ ∈ W := ⟨hz₀.1, hr₁_lt⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ :=
      heq_W z₀ hz₀_W
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩ :=
      hJt_eq_J' z₀ hz₀_W
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4,
      a5.trans b5, a6.trans b6, a7.trans b7, a8.trans b8, a9.trans b9, a10.trans b10,
      a11.trans b11, a12.trans b12, a13.trans b13, a14.trans b14, a15.trans b15, a16.trans b16,
      a17.trans b17, a18.trans b18, a19.trans b19⟩
  refine ⟨heq_ann, fun z hz_N hne hz_S => ?_⟩
  have hz_ann : z ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ) :=
    mem_annulusCylH4_of_stereoTransition4_mem hz_N.1 hne hz_S.1
  have hann_proj : ∀ u ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ),
      projH4 u ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ) :=
    fun u hu => ⟨projH4_mem_cylH4.mpr hu.1, by simpa using hu.2⟩
  exact (pullback_stereoTransition4_jetDoubleNullMetric4_eq J_S hne).trans
    (jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hann_proj heq_ann z hz_ann).symm

/-- Packages a two-chart pair `J : Bool → DoubleNullJetData4` of `C^k` (`k ≥ 1`) vacuum double-null
jets on `cylH4 v_lo v_hi` (`v_lo < v₁ < v₃ < v_hi`) satisfying `stereoTransition4` compatibility
and `halfTurnPolar4` invariance into `CharacteristicVacuumBridge4 k v₁ v₃`. -/
theorem characteristicVacuumBridge4_of_vacuum_jets {k : ℕ} {v_lo v₁ v₃ v_hi : ℝ}
    (hv_lo : v_lo < v₁) (hv₁₃ : v₁ < v₃) (hv_hi : v₃ < v_hi)
    {J : Bool → DoubleNullJetData4}
    (hJ_k : ∀ b : Bool, JetDataContDiffOn4 k v_lo v_hi (J b))
    (hΩ_pos : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi, 0 < (J b).Ω₀ w)
    (hg22_pos : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi, 0 < (J b).g22 w)
    (hdet_pos : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi,
      0 < (J b).g22 w * (J b).g33 w - ((J b).g23 w) ^ 2)
    (htrans : ∀ z ∈ jetDoubleNullDomain4 v_lo v_hi (J true),
      (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
      stereoTransition4 z ∈ jetDoubleNullDomain4 v_lo v_hi (J false) →
      pullbackSym2_4 stereoTransition4 (jetDoubleNullMetric4 (J false)) z =
        jetDoubleNullMetric4 (J true) z)
    (hhalf : ∀ (b : Bool), ∀ z ∈ jetDoubleNullDomain4 v_lo v_hi (J b),
      halfTurnPolar4 z ∈ jetDoubleNullDomain4 v_lo v_hi (J b) ∧
      pullbackSym2_4 halfTurnPolar4 (jetDoubleNullMetric4 (J b)) z =
        jetDoubleNullMetric4 (J b) z)
    (hRic : ∀ (b : Bool), ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 →
      ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 (J b)) z μ ν = 0)
    (hcov : ∀ (b : Bool), ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 →
      ∀ α μ ν : Fin 4, covDerivRicci4 (jetDoubleNullMetric4 (J b)) z α μ ν = 0) :
    CharacteristicVacuumBridge4 k v₁ v₃
      (fun b => jetDoubleNullMetric4 (J b))
      (fun b => jetDoubleNullDomain4 v_lo v_hi (J b)) where
  lt_ends := hv₁₃
  isOpen_domain b := isOpen_jetDoubleNullDomain4 (hJ_k b)
  contains_chart b z hz := by
    obtain ⟨hz0, ⟨hv1, hv3⟩, hρ⟩ := hz
    have hzc : z ∈ cylH4 v_lo v_hi := ⟨⟨lt_of_lt_of_le hv_lo hv1, lt_of_le_of_lt hv3 hv_hi⟩, hρ⟩
    exact mem_jetDoubleNullDomain4_of_zero hzc hz0 (hg22_pos b z hzc) (hdet_pos b z hzc)
  contDiff b μ ν :=
    (contDiffOn_jetDoubleNullMetric4 (hJ_k b) μ ν).mono fun _ hz => hz.1
  lorentzian b := isLorentzian_jetDoubleNullMetric4 (hΩ_pos b)
  double_null_u b z hz := by
    have hΩ : jetOmega4 (J b) z ≠ 0 :=
      ne_of_gt (mul_pos (hΩ_pos b (projH4 z) (projH4_mem_cylH4.mpr hz.1)) (Real.exp_pos _))
    exact doubleNullMetric4_double_null_u hΩ
  double_null_on_H b z _ hz0 := by
    have hb2 : jetBeta2 (J b) z = 0 := by simp [jetBeta2, hz0]
    have hb3 : jetBeta3 (J b) z = 0 := by simp [jetBeta3, hz0]
    exact doubleNullMetric4_double_null_on_H hb2 hb3
  transition_compat := htrans
  halfTurn_invariant := hhalf
  ricci_zero_on_H b z hz μ ν := by
    obtain ⟨hz0, ⟨hv1, hv3⟩, hρ⟩ := hz
    exact hRic b z ⟨⟨lt_of_lt_of_le hv_lo hv1, lt_of_le_of_lt hv3 hv_hi⟩, hρ⟩ hz0 μ ν
  covDerivRicci_zero_on_H b z hz α μ ν := by
    obtain ⟨hz0, ⟨hv1, hv3⟩, hρ⟩ := hz
    exact hcov b z ⟨⟨lt_of_lt_of_le hv_lo hv1, lt_of_le_of_lt hv3 hv_hi⟩, hρ⟩ hz0 α μ ν

/-! #### 3.4 Exact 4D Spacetime Metric Two-Jet (`iteratedFDeriv ℝ j`, `j ≤ 2`) Collar Matching -/

private lemma coord0_cube_factor_mul {F₁ F₀ dF G₁ G₀ dG : Vec4 → ℝ} {Ω : Set Vec4}
    (hdF : ContDiffOn ℝ 2 dF Ω) (hdG : ContDiffOn ℝ 2 dG Ω)
    (hG₁ : ContDiffOn ℝ 2 G₁ Ω) (hF₀ : ContDiffOn ℝ 2 F₀ Ω)
    (hF : ∀ w ∈ Ω, F₁ w - F₀ w = (w 0) ^ 3 * dF w)
    (hG : ∀ w ∈ Ω, G₁ w - G₀ w = (w 0) ^ 3 * dG w) :
    ∃ R : Vec4 → ℝ, ContDiffOn ℝ 2 R Ω ∧
      ∀ w ∈ Ω, F₁ w * G₁ w - F₀ w * G₀ w = (w 0) ^ 3 * R w :=
  ⟨fun w => dF w * G₁ w + F₀ w * dG w,
   (hdF.mul hG₁).add (hF₀.mul hdG),
   fun w hw => by
     have h1 : F₁ w = F₀ w + (w 0) ^ 3 * dF w := by linarith [hF w hw]
     have h2 : G₁ w = G₀ w + (w 0) ^ 3 * dG w := by linarith [hG w hw]
     calc F₁ w * G₁ w - F₀ w * G₀ w
         = (F₁ w - F₀ w) * G₁ w + F₀ w * (G₁ w - G₀ w) := by ring
       _ = (w 0) ^ 3 * (dF w * G₁ w + F₀ w * dG w) := by rw [hF w hw, hG w hw]; ring⟩

/-- Truncating `J` to `J.toStage6` alters `jetDoubleNullMetric4` only at order `O(u³)`, so all
4D spacetime Fréchet derivatives `iteratedFDeriv ℝ j` (`j ≤ 2`) along `{z 0 = 0}` coincide. -/
lemma iteratedFDeriv_jetDoubleNullMetric4_toStage6_eq {v_lo v_hi : ℝ}
    {J : DoubleNullJetData4} (hJ : JetDataContDiffOn4 2 v_lo v_hi J)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0)
    {j : ℕ} (hj : j ≤ 2) (μ ν : Fin 4) :
    iteratedFDeriv ℝ j (fun w => jetDoubleNullMetric4 J w μ ν) z =
      iteratedFDeriv ℝ j (fun w => jetDoubleNullMetric4 J.toStage6 w μ ν) z := by
  let Ω := cylH4 v_lo v_hi
  have hΩ_open : IsOpen Ω := isOpen_cylH4 v_lo v_hi
  have hJ6 : JetDataContDiffOn4 2 v_lo v_hi J.toStage6 :=
    ⟨hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33, hJ.hb12, hJ.hb13, hJ.hk22, hJ.hk23, hJ.hk33,
     hJ.hw1, hJ.hb22, hJ.hb23, hJ.hh22, hJ.hh23, hJ.hh33, hJ.hw2,
     contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
  have cdp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ 2 f Ω → ContDiffOn ℝ 2 (fun w => f (projH4 w)) Ω :=
    fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  let hu : ContDiffOn ℝ 2 (fun w : Vec4 => (w 0 : ℝ)) Ω := contDiffOn_coord4 0 Ω
  let dγ22 : Vec4 → ℝ := fun w => (1 / 12 : ℝ) * J.tau3 (projH4 w) * J.g22 (projH4 w)
  let dγ23 : Vec4 → ℝ := fun w => (1 / 12 : ℝ) * J.tau3 (projH4 w) * J.g23 (projH4 w)
  let dγ33 : Vec4 → ℝ := fun w => (1 / 12 : ℝ) * J.tau3 (projH4 w) * J.g33 (projH4 w)
  let dβ2  : Vec4 → ℝ := fun w => (1 / 6 : ℝ) * J.b32 (projH4 w)
  let dβ3  : Vec4 → ℝ := fun w => (1 / 6 : ℝ) * J.b33 (projH4 w)
  have hdγ22 : ContDiffOn ℝ 2 dγ22 Ω := (contDiffOn_const.mul (cdp hJ.htau3)).mul (cdp hJ.hg22)
  have hdγ23 : ContDiffOn ℝ 2 dγ23 Ω := (contDiffOn_const.mul (cdp hJ.htau3)).mul (cdp hJ.hg23)
  have hdγ33 : ContDiffOn ℝ 2 dγ33 Ω := (contDiffOn_const.mul (cdp hJ.htau3)).mul (cdp hJ.hg33)
  have hdβ2  : ContDiffOn ℝ 2 dβ2 Ω  := contDiffOn_const.mul (cdp hJ.hb32)
  have hdβ3  : ContDiffOn ℝ 2 dβ3 Ω  := contDiffOn_const.mul (cdp hJ.hb33)
  have hγ22_1 : ContDiffOn ℝ 2 (jetGamma22 J) Ω := contDiffOn_jetDoubleNullMetric4 hJ 2 2
  have hγ23_1 : ContDiffOn ℝ 2 (jetGamma23 J) Ω := contDiffOn_jetDoubleNullMetric4 hJ 2 3
  have hγ33_1 : ContDiffOn ℝ 2 (jetGamma33 J) Ω := contDiffOn_jetDoubleNullMetric4 hJ 3 3
  have hγ22_0 : ContDiffOn ℝ 2 (jetGamma22 J.toStage6) Ω := contDiffOn_jetDoubleNullMetric4 hJ6 2 2
  have hγ23_0 : ContDiffOn ℝ 2 (jetGamma23 J.toStage6) Ω := contDiffOn_jetDoubleNullMetric4 hJ6 2 3
  have hγ33_0 : ContDiffOn ℝ 2 (jetGamma33 J.toStage6) Ω := contDiffOn_jetDoubleNullMetric4 hJ6 3 3
  have hβ2_1 : ContDiffOn ℝ 2 (jetBeta2 J) Ω :=
    ((hu.mul (cdp hJ.hb12)).add ((contDiffOn_const.mul (hu.pow 2)).mul (cdp hJ.hb22))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (cdp hJ.hb32))
  have hβ3_1 : ContDiffOn ℝ 2 (jetBeta3 J) Ω :=
    ((hu.mul (cdp hJ.hb13)).add ((contDiffOn_const.mul (hu.pow 2)).mul (cdp hJ.hb23))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (cdp hJ.hb33))
  have hβ2_0 : ContDiffOn ℝ 2 (jetBeta2 J.toStage6) Ω :=
    ((hu.mul (cdp hJ.hb12)).add ((contDiffOn_const.mul (hu.pow 2)).mul (cdp hJ.hb22))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul contDiffOn_const)
  have hβ3_0 : ContDiffOn ℝ 2 (jetBeta3 J.toStage6) Ω :=
    ((hu.mul (cdp hJ.hb13)).add ((contDiffOn_const.mul (hu.pow 2)).mul (cdp hJ.hb23))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul contDiffOn_const)
  have hsub_γ22 : ∀ w ∈ Ω, jetGamma22 J w - jetGamma22 J.toStage6 w = (w 0) ^ 3 * dγ22 w := by
    intro w _; simp [jetGamma22, DoubleNullJetData4.toStage6, dγ22]; ring
  have hsub_γ23 : ∀ w ∈ Ω, jetGamma23 J w - jetGamma23 J.toStage6 w = (w 0) ^ 3 * dγ23 w := by
    intro w _; simp [jetGamma23, DoubleNullJetData4.toStage6, dγ23]; ring
  have hsub_γ33 : ∀ w ∈ Ω, jetGamma33 J w - jetGamma33 J.toStage6 w = (w 0) ^ 3 * dγ33 w := by
    intro w _; simp [jetGamma33, DoubleNullJetData4.toStage6, dγ33]; ring
  have hsub_β2 : ∀ w ∈ Ω, jetBeta2 J w - jetBeta2 J.toStage6 w = (w 0) ^ 3 * dβ2 w := by
    intro w _; simp [jetBeta2, DoubleNullJetData4.toStage6, dβ2]; ring
  have hsub_β3 : ∀ w ∈ Ω, jetBeta3 J w - jetBeta3 J.toStage6 w = (w 0) ^ 3 * dβ3 w := by
    intro w _; simp [jetBeta3, DoubleNullJetData4.toStage6, dβ3]; ring
  obtain ⟨R22_2, hR22_2_cd, hR22_2⟩ :=
    coord0_cube_factor_mul hdγ22 hdβ2 hβ2_1 hγ22_0 hsub_γ22 hsub_β2
  obtain ⟨R23_3, hR23_3_cd, hR23_3⟩ :=
    coord0_cube_factor_mul hdγ23 hdβ3 hβ3_1 hγ23_0 hsub_γ23 hsub_β3
  obtain ⟨R23_2, hR23_2_cd, hR23_2⟩ :=
    coord0_cube_factor_mul hdγ23 hdβ2 hβ2_1 hγ23_0 hsub_γ23 hsub_β2
  obtain ⟨R33_3, hR33_3_cd, hR33_3⟩ :=
    coord0_cube_factor_mul hdγ33 hdβ3 hβ3_1 hγ33_0 hsub_γ33 hsub_β3
  obtain ⟨R_t1, hRt1_cd, hRt1⟩ :=
    coord0_cube_factor_mul hR22_2_cd hdβ2 hβ2_1 (hγ22_0.mul hβ2_0) hR22_2 hsub_β2
  obtain ⟨R_t2, hRt2_cd, hRt2⟩ :=
    coord0_cube_factor_mul hR23_2_cd hdβ3 hβ3_1 (hγ23_0.mul hβ2_0) hR23_2 hsub_β3
  obtain ⟨R_t3, hRt3_cd, hRt3⟩ :=
    coord0_cube_factor_mul hR33_3_cd hdβ3 hβ3_1 (hγ33_0.mul hβ3_0) hR33_3 hsub_β3
  have hFactor : ∃ Rem : Vec4 → ℝ, ContDiffOn ℝ 2 Rem Ω ∧
      ∀ w ∈ Ω, jetDoubleNullMetric4 J w μ ν - jetDoubleNullMetric4 J.toStage6 w μ ν =
        (w 0) ^ 3 * Rem w := by
    fin_cases μ <;> fin_cases ν <;>
      simp only [jetDoubleNullMetric4, doubleNullMetric4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · exact ⟨fun _ => 0, contDiffOn_const, fun _ _ => by ring⟩
    · exact ⟨fun _ => 0, contDiffOn_const, fun w _ => by
        simp [jetOmega4, DoubleNullJetData4.toStage6]⟩
    · exact ⟨fun _ => 0, contDiffOn_const, fun _ _ => by ring⟩
    · exact ⟨fun _ => 0, contDiffOn_const, fun _ _ => by ring⟩
    · exact ⟨fun _ => 0, contDiffOn_const, fun w _ => by
        simp [jetOmega4, DoubleNullJetData4.toStage6]⟩
    · refine ⟨fun w => R_t1 w + 2 * R_t2 w + R_t3 w,
        ((hRt1_cd.add (contDiffOn_const.mul hRt2_cd)).add hRt3_cd),
        fun w hw => ?_⟩
      have e1 := hRt1 w hw
      have e2 := hRt2 w hw
      have e3 := hRt3 w hw
      linear_combination e1 + 2 * e2 + e3
    · refine ⟨fun w => -(R22_2 w + R23_3 w), (hR22_2_cd.add hR23_3_cd).neg, fun w hw => ?_⟩
      linear_combination -(hR22_2 w hw) - (hR23_3 w hw)
    · refine ⟨fun w => -(R23_2 w + R33_3 w), (hR23_2_cd.add hR33_3_cd).neg, fun w hw => ?_⟩
      linear_combination -(hR23_2 w hw) - (hR33_3 w hw)
    · exact ⟨fun _ => 0, contDiffOn_const, fun _ _ => by ring⟩
    · refine ⟨fun w => -(R22_2 w + R23_3 w), (hR22_2_cd.add hR23_3_cd).neg, fun w hw => ?_⟩
      linear_combination -(hR22_2 w hw) - (hR23_3 w hw)
    · exact ⟨dγ22, hdγ22, hsub_γ22⟩
    · exact ⟨dγ23, hdγ23, hsub_γ23⟩
    · exact ⟨fun _ => 0, contDiffOn_const, fun _ _ => by ring⟩
    · refine ⟨fun w => -(R23_2 w + R33_3 w), (hR23_2_cd.add hR33_3_cd).neg, fun w hw => ?_⟩
      linear_combination -(hR23_2 w hw) - (hR33_3 w hw)
    · exact ⟨dγ23, hdγ23, hsub_γ23⟩
    · exact ⟨dγ33, hdγ33, hsub_γ33⟩
  obtain ⟨Rem, hRem_cd, hRem_eq⟩ := hFactor
  exact iteratedFDeriv_eq_of_sub_coord0_cube hΩ_open
    (contDiffOn_jetDoubleNullMetric4 hJ μ ν)
    (contDiffOn_jetDoubleNullMetric4 hJ6 μ ν)
    hRem_cd hRem_eq hz hz0 hj

/-- Agreement of the 16 two-jet (`toStage6`) fields on a `projH4`-closed open set `W` implies
equality of `iteratedFDeriv ℝ j` (`j ≤ 2`) of `jetDoubleNullMetric4 J₁` and
`jetDoubleNullMetric4 J₂` along `{z ∈ W | z 0 = 0}`. -/
lemma iteratedFDeriv_jetDoubleNullMetric4_eq_of_stage6_on_open {v_lo v_hi : ℝ}
    {W : Set Vec4} (hW_open : IsOpen W) (hW_sub : W ⊆ cylH4 v_lo v_hi)
    (hW_proj : ∀ u ∈ W, projH4 u ∈ W)
    {J₁ J₂ : DoubleNullJetData4}
    (hJ₁ : JetDataContDiffOn4 2 v_lo v_hi J₁)
    (hJ₂ : JetDataContDiffOn4 2 v_lo v_hi J₂)
    (heq6 : JetDataEqOnStage6_4 W J₁ J₂)
    {z : Vec4} (hz : z ∈ W) (hz0 : z 0 = 0)
    {j : ℕ} (hj : j ≤ 2) (μ ν : Fin 4) :
    iteratedFDeriv ℝ j (fun w => jetDoubleNullMetric4 J₁ w μ ν) z =
      iteratedFDeriv ℝ j (fun w => jetDoubleNullMetric4 J₂ w μ ν) z := by
  have hmet6 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage6 u = jetDoubleNullMetric4 J₂.toStage6 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := heq6 w hw
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, rfl, rfl, rfl⟩
  have hev : (fun w => jetDoubleNullMetric4 J₁.toStage6 w μ ν) =ᶠ[𝓝 z]
      fun w => jetDoubleNullMetric4 J₂.toStage6 w μ ν := by
    filter_upwards [hW_open.mem_nhds hz] with u hu using congr_fun (congr_fun (hmet6 u hu) μ) ν
  rw [iteratedFDeriv_jetDoubleNullMetric4_toStage6_eq hJ₁ (hW_sub hz) hz0 hj μ ν,
    (hev.iteratedFDeriv ℝ j).self_of_nhds,
    ← iteratedFDeriv_jetDoubleNullMetric4_toStage6_eq hJ₂ (hW_sub hz) hz0 hj μ ν]

private lemma pderiv4_coord0_pow_step (m : ℕ) {Ω : Set Vec4} (hΩ : IsOpen Ω)
    {Rem : Vec4 → ℝ} (hRem : ContDiffOn ℝ (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Rem Ω)
    {F : Vec4 → ℝ} (hF : ∀ w ∈ Ω, F w = (w 0) ^ (m + 2) * Rem w) (μ : Fin 4) :
    ∃ G : Vec4 → ℝ,
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) G Ω ∧
      ∀ w ∈ Ω, pderiv4 μ F w = (w 0) ^ (m + 1) * G w := by
  let G : Vec4 → ℝ := fun w =>
    (if μ = 0 then ((m + 2 : ℝ) * Rem w) else 0) + w 0 * pderiv4 μ Rem w
  have hp : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (pderiv4 μ Rem) Ω :=
    contDiffOn_pderiv4_of_open m μ hΩ hRem
  have h1 : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (fun w : Vec4 => if μ = 0 then ((m + 2 : ℝ) * Rem w) else 0) Ω := by
    by_cases hμ : μ = 0
    · simp only [hμ, ↓reduceIte]
      exact contDiffOn_const.mul
        (hRem.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_succ m))))
    · simp only [hμ, ↓reduceIte]; exact contDiffOn_const
  have hG_cd : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) G Ω :=
    h1.add ((contDiff_coord4 0).contDiffOn.mul hp)
  refine ⟨G, hG_cd, fun w hw => ?_⟩
  have hev : F =ᶠ[𝓝 w] fun u : Vec4 => (u 0) ^ (m + 2) * Rem u := by
    filter_upwards [hΩ.mem_nhds hw] with u hu using hF u hu
  rw [pderiv4_eq_of_eventuallyEq hev μ]
  have hd_pow : DifferentiableAt ℝ (fun u : Vec4 => (u 0) ^ (m + 2)) w :=
    (differentiableAt_coord4 0 w).pow (m + 2)
  have hd_rem : DifferentiableAt ℝ Rem w :=
    (hRem.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
  have hp0 : pderiv4 μ (fun u : Vec4 => (u 0) ^ (m + 2)) w =
      if μ = 0 then ((m + 2 : ℝ) * (w 0) ^ (m + 1)) else 0 := by
    refine pderiv4_eq_of_hasDerivAt hd_pow ?_
    have hsh : (fun t : ℝ => ((w + t • basisVec4 μ) 0) ^ (m + 2)) =
        fun t : ℝ => (w 0 + t * (if μ = 0 then 1 else 0)) ^ (m + 2) := by
      ext t; fin_cases μ <;> simp [basisVec4_apply]
    rw [hsh]
    split_ifs with hμ
    · have hlin : HasDerivAt (fun t : ℝ => w 0 + t * 1) 1 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (1 : ℝ)).const_add (w 0)).congr_deriv (by ring)
      exact (hlin.pow (m + 2)).congr_deriv (by push_cast; ring)
    · simp only [mul_zero, add_zero]
      exact hasDerivAt_const (0 : ℝ) ((w 0) ^ (m + 2))
  rw [pderiv4_mul hd_pow hd_rem μ, hp0]
  dsimp only [G]
  split_ifs <;> ring

/-- If `h₁ w p q - h₂ w p q = (w 0)^4 * Rem p q w` on an open set `Ω` with `Rem p q` of class `C^3`
on `Ω` and `h₁, h₂` of class `C^3` on `Ω`, then `MetricJet3EqAt4 h₁ h₂ z` holds at every `z ∈ Ω`
with `z 0 = 0`. -/
lemma metricJet3EqAt4_of_sub_coord0_pow4 {h₁ h₂ : Sym2Field4}
    {Rem : Fin 4 → Fin 4 → Vec4 → ℝ} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₁ w p q) Ω)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₂ w p q) Ω)
    (hRem : ∀ p q : Fin 4, ContDiffOn ℝ 3 (Rem p q) Ω)
    (hsub : ∀ p q : Fin 4, ∀ w ∈ Ω, h₁ w p q - h₂ w p q = (w 0) ^ 4 * Rem p q w)
    {z : Vec4} (hz : z ∈ Ω) (hz0 : z 0 = 0) :
    MetricJet3EqAt4 h₁ h₂ z := by
  have h0 : h₁ z = h₂ z := by
    ext p q
    have h := hsub p q z hz
    rw [hz0] at h; linarith
  have h1 : ∀ c p q : Fin 4,
      pderiv4 c (fun w => h₁ w p q) z = pderiv4 c (fun w => h₂ w p q) z := by
    intro c p q
    obtain ⟨G1, _, hG1⟩ := pderiv4_coord0_pow_step 2 hΩ (hRem p q) (hsub p q) c
    have hd1 : DifferentiableAt ℝ (fun w => h₁ w p q) z :=
      ((hc₁ p q).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (fun w => h₂ w p q) z :=
      ((hc₂ p q).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
    have hv := hG1 z hz
    rw [pderiv4_sub hd1 hd2 c] at hv
    simp [hz0] at hv
    linarith
  have h2 : ∀ b c p q : Fin 4,
      pderiv4 b (pderiv4 c (fun w => h₁ w p q)) z =
        pderiv4 b (pderiv4 c (fun w => h₂ w p q)) z := by
    intro b c p q
    obtain ⟨G1, hG1_cd, hG1⟩ := pderiv4_coord0_pow_step 2 hΩ (hRem p q) (hsub p q) c
    obtain ⟨G2, _, hG2⟩ := pderiv4_coord0_pow_step 1 hΩ hG1_cd hG1 b
    have hev : pderiv4 c (fun w => h₁ w p q - h₂ w p q) =ᶠ[𝓝 z]
        fun w => pderiv4 c (fun u => h₁ u p q) w - pderiv4 c (fun u => h₂ u p q) w := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      exact pderiv4_sub
        (((hc₁ p q).contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by norm_num))
        (((hc₂ p q).contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by norm_num)) c
    have hd1 : DifferentiableAt ℝ (pderiv4 c (fun u => h₁ u p q)) z :=
      (contDiffAt_pderiv4 (n := 1) c ((hc₁ p q).contDiffAt (hΩ.mem_nhds hz))
        (by norm_num)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (pderiv4 c (fun u => h₂ u p q)) z :=
      (contDiffAt_pderiv4 (n := 1) c ((hc₂ p q).contDiffAt (hΩ.mem_nhds hz))
        (by norm_num)).differentiableAt one_ne_zero
    have hv := hG2 z hz
    rw [pderiv4_eq_of_eventuallyEq hev b, pderiv4_sub hd1 hd2 b] at hv
    simp [hz0] at hv
    linarith
  have h3 : ∀ a b c p q : Fin 4,
      pderiv4 a (pderiv4 b (pderiv4 c (fun w => h₁ w p q))) z =
        pderiv4 a (pderiv4 b (pderiv4 c (fun w => h₂ w p q))) z := by
    intro a b c p q
    obtain ⟨G1, hG1_cd, hG1⟩ := pderiv4_coord0_pow_step 2 hΩ (hRem p q) (hsub p q) c
    obtain ⟨G2, hG2_cd, hG2⟩ := pderiv4_coord0_pow_step 1 hΩ hG1_cd hG1 b
    obtain ⟨G3, _, hG3⟩ := pderiv4_coord0_pow_step 0 hΩ hG2_cd hG2 a
    have hev2 : pderiv4 b (pderiv4 c (fun w => h₁ w p q - h₂ w p q)) =ᶠ[𝓝 z]
        fun w => pderiv4 b (pderiv4 c (fun u => h₁ u p q)) w -
          pderiv4 b (pderiv4 c (fun u => h₂ u p q)) w := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      have hev1 : pderiv4 c (fun u => h₁ u p q - h₂ u p q) =ᶠ[𝓝 w]
          fun u => pderiv4 c (fun y => h₁ y p q) u - pderiv4 c (fun y => h₂ y p q) u := by
        filter_upwards [hΩ.mem_nhds hw] with u hu
        exact pderiv4_sub
          (((hc₁ p q).contDiffAt (hΩ.mem_nhds hu)).differentiableAt (by norm_num))
          (((hc₂ p q).contDiffAt (hΩ.mem_nhds hu)).differentiableAt (by norm_num)) c
      rw [pderiv4_eq_of_eventuallyEq hev1 b]
      exact pderiv4_sub
        ((contDiffAt_pderiv4 (n := 1) c ((hc₁ p q).contDiffAt (hΩ.mem_nhds hw))
          (by norm_num)).differentiableAt one_ne_zero)
        ((contDiffAt_pderiv4 (n := 1) c ((hc₂ p q).contDiffAt (hΩ.mem_nhds hw))
          (by norm_num)).differentiableAt one_ne_zero) b
    have hd1 : DifferentiableAt ℝ (pderiv4 b (pderiv4 c (fun u => h₁ u p q))) z :=
      (contDiffAt_pderiv4 (n := 1) b
        (contDiffAt_pderiv4 (n := 2) c ((hc₁ p q).contDiffAt (hΩ.mem_nhds hz)) (by norm_num))
        (by norm_num)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (pderiv4 b (pderiv4 c (fun u => h₂ u p q))) z :=
      (contDiffAt_pderiv4 (n := 1) b
        (contDiffAt_pderiv4 (n := 2) c ((hc₂ p q).contDiffAt (hΩ.mem_nhds hz)) (by norm_num))
        (by norm_num)).differentiableAt one_ne_zero
    have hv := hG3 z hz
    rw [pderiv4_eq_of_eventuallyEq hev2 a, pderiv4_sub hd1 hd2 a] at hv
    simp [hz0] at hv
    linarith
  exact ⟨⟨h0, h1, h2⟩, h3⟩

/-- **Master Collar Two-Jet Matching Theorem (`j ≤ 2` Fréchet Derivatives)**:
Suppose `0 < δ`, `v_lo ≤ v₀ - δ`, `v₀ + δ ≤ v_hi`, `J_bridge` is a `C^3` vacuum double-null jet on
`cylH4 v_lo v_hi`, `J_end` is a `C^3` `u`-independent double-null jet on the collar cylinder
`cylH4 (v₀ - δ) (v₀ + δ)` that osculates a `C^3` vacuum target metric `h_target` (`ricci4 = 0` on
open `Ω ⊇ {u = 0, |v - v₀| < δ, X² + Y² < 4}`) to order `O(u⁴)`, and `J_bridge` and `J_end` share
Stage-0 on the collar cylinder and share the 9 initial fields `(b12, b13, k22, k23, k33, w1, h22, h23, w2)`
at `{u = 0, v = v₀}`. Then all 16 two-jet fields (`toStage6`) of `J_bridge` and `J_end` coincide
on `cylH4 (v₀ - δ) (v₀ + δ)`, and `iteratedFDeriv ℝ j (jetDoubleNullMetric4 J_bridge · μ ν) z =
iteratedFDeriv ℝ j (h_target · μ ν) z` holds for all `j ≤ 2`, `μ, ν ∈ Fin 4`, and all `z` on the
collar `{u = 0, |v - v₀| < δ, X² + Y² < 4}`. -/
theorem twoJet_collar_match_of_vacuum_doubleNull {v_lo v_hi v₀ δ : ℝ}
    (hδ : 0 < δ) (hlo : v_lo ≤ v₀ - δ) (hhi : v₀ + δ ≤ v_hi)
    {J_bridge J_end : DoubleNullJetData4}
    (hJb_3 : JetDataContDiffOn4 3 v_lo v_hi J_bridge)
    (hJe_3 : JetDataContDiffOn4 3 (v₀ - δ) (v₀ + δ) J_end)
    (hΩb_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_bridge.Ω₀ w)
    (hg22b_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_bridge.g22 w)
    (hdetb_pos : ∀ w ∈ cylH4 v_lo v_hi,
      0 < J_bridge.g22 w * J_bridge.g33 w - (J_bridge.g23 w) ^ 2)
    (hproj_b : JetDataProjInvOn4 (cylH4 v_lo v_hi) J_bridge)
    (hproj_e : JetDataProjInvOn4 (cylH4 (v₀ - δ) (v₀ + δ)) J_end)
    (hRic_b : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J_bridge) w μ ν = 0)
    (hdRic_b : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_bridge) u 2 2) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_bridge) u 2 3) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_bridge) u 0 1) w = 0)
    (hstage0 : ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ),
      J_bridge.Ω₀ w = J_end.Ω₀ w ∧ J_bridge.g22 w = J_end.g22 w ∧
      J_bridge.g23 w = J_end.g23 w ∧ J_bridge.g33 w = J_end.g33 w)
    (hinit : ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ), w 0 = 0 → w 1 = v₀ →
      J_bridge.b12 w = J_end.b12 w ∧ J_bridge.b13 w = J_end.b13 w ∧
      J_bridge.k22 w = J_end.k22 w ∧ J_bridge.k23 w = J_end.k23 w ∧
      J_bridge.k33 w = J_end.k33 w ∧
      J_bridge.w1 w = J_end.w1 w ∧
      J_bridge.h22 w = J_end.h22 w ∧ J_bridge.h23 w = J_end.h23 w ∧
      J_bridge.w2 w = J_end.w2 w)
    {h_target : Sym2Field4} {Rem : Fin 4 → Fin 4 → Vec4 → ℝ} {Ω : Set Vec4}
    (hΩ_open : IsOpen Ω)
    (hcollar_Ω : ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ), w 0 = 0 → w ∈ Ω)
    (hht_cd : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h_target w p q) Ω)
    (hht_det : ∀ w ∈ Ω, (h_target w).det ≠ 0)
    (hht_ric : ∀ w ∈ Ω, ∀ μ ν : Fin 4, ricci4 h_target w μ ν = 0)
    (hRem_cd : ∀ p q : Fin 4, ContDiffOn ℝ 3 (Rem p q) Ω)
    (hoscul : ∀ p q : Fin 4, ∀ w ∈ Ω,
      h_target w p q - jetDoubleNullMetric4 J_end w p q = (w 0) ^ 4 * Rem p q w) :
    JetDataEqOnStage6_4 (cylH4 (v₀ - δ) (v₀ + δ)) J_bridge J_end ∧
    (∀ z : Vec4, z 0 = 0 → |z 1 - v₀| < δ → (z 2) ^ 2 + (z 3) ^ 2 < 4 →
      ∀ (j : ℕ), j ≤ 2 → ∀ μ ν : Fin 4,
        iteratedFDeriv ℝ j (fun w => jetDoubleNullMetric4 J_bridge w μ ν) z =
          iteratedFDeriv ℝ j (fun w => h_target w μ ν) z) := by
  let W := cylH4 (v₀ - δ) (v₀ + δ)
  have hW_open : IsOpen W := isOpen_cylH4 (v₀ - δ) (v₀ + δ)
  have hW_sub : W ⊆ cylH4 v_lo v_hi := fun w hw =>
    ⟨⟨lt_of_le_of_lt hlo hw.1.1, lt_of_lt_of_le hw.1.2 hhi⟩, hw.2⟩
  have hv₀_W : v₀ ∈ Ioo (v₀ - δ) (v₀ + δ) := ⟨by linarith, by linarith⟩
  have hJb_W3 : JetDataContDiffOn4 3 (v₀ - δ) (v₀ + δ) J_bridge :=
    ⟨hJb_3.hΩ₀.mono hW_sub, hJb_3.hg22.mono hW_sub, hJb_3.hg23.mono hW_sub, hJb_3.hg33.mono hW_sub,
     hJb_3.hb12.mono hW_sub, hJb_3.hb13.mono hW_sub,
     hJb_3.hk22.mono hW_sub, hJb_3.hk23.mono hW_sub, hJb_3.hk33.mono hW_sub,
     hJb_3.hw1.mono hW_sub, hJb_3.hb22.mono hW_sub, hJb_3.hb23.mono hW_sub,
     hJb_3.hh22.mono hW_sub, hJb_3.hh23.mono hW_sub, hJb_3.hh33.mono hW_sub,
     hJb_3.hw2.mono hW_sub, hJb_3.hb32.mono hW_sub, hJb_3.hb33.mono hW_sub,
     hJb_3.htau3.mono hW_sub⟩
  have hΩe_pos : ∀ w ∈ W, 0 < J_end.Ω₀ w := fun w hw =>
    (hstage0 w hw).1 ▸ hΩb_pos w (hW_sub hw)
  have hg22e_pos : ∀ w ∈ W, 0 < J_end.g22 w := fun w hw =>
    (hstage0 w hw).2.1 ▸ hg22b_pos w (hW_sub hw)
  have hdete_pos : ∀ w ∈ W, 0 < J_end.g22 w * J_end.g33 w - (J_end.g23 w) ^ 2 := fun w hw => by
    obtain ⟨_, h2, h3, h4⟩ := hstage0 w hw
    rw [← h2, ← h3, ← h4]
    exact hdetb_pos w (hW_sub hw)
  let U_e := jetDoubleNullDomain4 (v₀ - δ) (v₀ + δ) J_end
  have hUe_open : IsOpen U_e := isOpen_jetDoubleNullDomain4 hJe_3
  have hcurv_e : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4,
      ricci4 (jetDoubleNullMetric4 J_end) w μ ν = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_end) u μ ν) w = 0 := by
    intro w hw hw0 μ ν
    have hw_Ω : w ∈ Ω := hcollar_Ω w hw hw0
    have hw_Ue : w ∈ U_e :=
      mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22e_pos w hw) (hdete_pos w hw)
    let Ω' := Ω ∩ U_e
    have hΩ'_open : IsOpen Ω' := hΩ_open.inter hUe_open
    have hw_Ω' : w ∈ Ω' := ⟨hw_Ω, hw_Ue⟩
    have hje_cd : ∀ p q : Fin 4,
        ContDiffOn ℝ 3 (fun u => jetDoubleNullMetric4 J_end u p q) U_e :=
      fun p q => (contDiffOn_jetDoubleNullMetric4 hJe_3 p q).mono fun _ hu => hu.1
    have hjet3 : MetricJet3EqAt4 h_target (jetDoubleNullMetric4 J_end) w :=
      metricJet3EqAt4_of_sub_coord0_pow4 hΩ'_open
        (fun p q => (hht_cd p q).mono inter_subset_left)
        (fun p q => (hje_cd p q).mono inter_subset_right)
        (fun p q => (hRem_cd p q).mono inter_subset_left)
        (fun p q u hu => hoscul p q u hu.1)
        hw_Ω' hw0
    have hric_eq := ricci4_eq_of_jet2_eq
      (fun p q => ((hht_cd p q).contDiffAt (hΩ_open.mem_nhds hw_Ω)).of_le (by norm_num))
      (fun p q => ((hje_cd p q).contDiffAt (hUe_open.mem_nhds hw_Ue)).of_le (by norm_num))
      (hht_det w hw_Ω) hjet3.1 μ ν
    have hpric_eq := pderiv4_ricci4_eq_of_jet3_eq hΩ_open hUe_open hw_Ω hw_Ue
      hht_cd hje_cd hht_det (fun _ hu => det_jetDoubleNullMetric4_ne_zero hΩe_pos hu)
      hjet3 0 μ ν
    have hht_pric0 : pderiv4 0 (fun u => ricci4 h_target u μ ν) w = 0 := by
      have hev : (fun u => ricci4 h_target u μ ν) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
        filter_upwards [hΩ_open.mem_nhds hw_Ω] with u hu using hht_ric u hu μ ν
      rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_const]
    exact ⟨hric_eq.symm.trans (hht_ric w hw_Ω μ ν), hpric_eq.symm.trans hht_pric0⟩
  have heq6 : JetDataEqOnStage6_4 W J_bridge J_end :=
    unique_doubleNullJet_toStage6_on_ray_open hW_open Subset.rfl
      (fun _ hu => projH4_mem_cylH4.mpr hu)
      (fun _ hz _ hs => rayToZ4_mem_cylH4 hv₀_W hs hz)
      hJb_W3 hJe_3
      (fun w hw => hΩb_pos w (hW_sub hw))
      (fun w hw => hg22b_pos w (hW_sub hw))
      (fun w hw => hdetb_pos w (hW_sub hw))
      hΩe_pos hg22e_pos hdete_pos
      (fun w hw => hproj_b w (hW_sub hw)) hproj_e
      hstage0 hinit
      (fun w hw hw0 μ ν => hRic_b w (hW_sub hw) hw0 μ ν)
      (fun w hw hw0 μ ν => (hcurv_e w hw hw0 μ ν).1)
      (fun w hw hw0 => hdRic_b w (hW_sub hw) hw0)
      (fun w hw hw0 => ⟨(hcurv_e w hw hw0 2 2).2, (hcurv_e w hw hw0 2 3).2,
        (hcurv_e w hw hw0 0 1).2⟩)
  refine ⟨heq6, fun z hz0 hzv hzρ j hj μ ν => ?_⟩
  have hz_W : z ∈ W := by
    have habs := abs_lt.mp hzv
    exact ⟨⟨by linarith, by linarith⟩, hzρ⟩
  have h1 := iteratedFDeriv_jetDoubleNullMetric4_eq_of_stage6_on_open
    hW_open Subset.rfl (fun _ hu => projH4_mem_cylH4.mpr hu)
    (hJb_W3.of_le (by norm_num)) (hJe_3.of_le (by norm_num)) heq6 hz_W hz0 hj μ ν
  let Ω' := Ω ∩ W
  have hΩ'_open : IsOpen Ω' := hΩ_open.inter hW_open
  have hz_Ω' : z ∈ Ω' := ⟨hcollar_Ω z hz_W hz0, hz_W⟩
  have h2 := iteratedFDeriv_eq_of_sub_coord0_cube hΩ'_open
    (((hht_cd μ ν).of_le (by norm_num)).mono inter_subset_left)
    ((contDiffOn_jetDoubleNullMetric4 (hJe_3.of_le (by norm_num)) μ ν).mono inter_subset_right)
    ((contDiffOn_coord4 0 Ω').mul (((hRem_cd μ ν).of_le (by norm_num)).mono inter_subset_left))
    (fun w hw => by rw [hoscul μ ν w hw.1]; ring)
    hz_Ω' hz0 hj
  exact h1.trans h2.symm

end TruthMines.SubextremalKerrHorizonGluing
