module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TruthMines.YangMills4DMassGap.SUNHaar

/-!
# 4D Non-Abelian `SU(N)` Wilson Lattice Gauge Theory, Gauge Invariance, and Center Symmetry

Exact four-dimensional `SU(N)` (`N ≥ 2`) Wilson lattice gauge theory on periodic 4D tori
`Λ = ∏_{μ=0}^3 (ℤ / L_μ ℤ)`:
- 4D hypercubic lattice sites `Site4D L`, directed links `Link4D L`, oriented plaquettes
  `Plaquette4D L`, gauge field configurations `GaugeConfig N L := Link4D L → SUN N`, and the
  bi-invariant product Haar probability measure `configHaar N L`;
- Oriented plaquette holonomy `plaquetteHolonomy U p`, Wilson action `wilsonAction β U`, positivity
  of the partition function `0 < partitionFunction N L β` for every `β : ℝ`, and normalized real
  and complex Gibbs expectations `wilsonExpectation` / `wilsonExpectationC`;
- Exact local `SU(N)` gauge invariance (`wilsonAction_gaugeTransform`,
  `wilsonExpectation_of_gaugeInvariant`);
- Exact unbroken `ℤ_N` temporal center symmetry on arbitrary finite 4D periodic tori: hyperplane
  center twists preserve both `wilsonAction` and `configHaar` while rotating winding-`1` temporal
  Polyakov loops by `ω^k`, proving `wilsonExpectationC N L β (polyakovLoop x) = 0` for all `N ≥ 2`
  and all `β ∈ ℝ`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: 4D Periodic Hypercubic Torus and Product `SU(N)` Haar Measure -/

/-- Sites of the 4D periodic hypercubic torus `∏_{μ=0}^3 (ℤ / L_μ ℤ)`. -/
abbrev Site4D (L : Fin 4 → ℕ) := (μ : Fin 4) → ZMod (L μ)

/-- Unit forward lattice shift `x + e_μ` in spacetime direction `μ ∈ Fin 4`. -/
def shiftSite {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : Site4D L :=
  Function.update x μ (x μ + 1)

theorem shiftSite_comm {L : Fin 4 → ℕ} (x : Site4D L) (μ ν : Fin 4) :
    shiftSite (shiftSite x μ) ν = shiftSite (shiftSite x ν) μ := by
  by_cases h : μ = ν
  · subst h; rfl
  · unfold shiftSite
    rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h]
    exact Function.update_comm h _ _ x

/-- Directed links `(x, μ)` of the 4D torus. -/
abbrev Link4D (L : Fin 4 → ℕ) := Site4D L × Fin 4

/-- Positively oriented elementary plaquettes `(x, μ, ν)` with `0 ≤ μ < ν < 4` (`6 |Λ|` total). -/
abbrev Plaquette4D (L : Fin 4 → ℕ) :=
  { p : Site4D L × Fin 4 × Fin 4 // p.2.1 < p.2.2 }

/-- `SU(N)` lattice gauge configurations assigning an element of `SU(N)` to every 4D link. -/
abbrev GaugeConfig (N : ℕ) (L : Fin 4 → ℕ) := Link4D L → SUN N

instance instSecondCountableMatrixComplex (N : ℕ) :
    SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
  change SecondCountableTopology (Fin N → Fin N → ℂ)
  infer_instance

instance instSecondCountableSUN (N : ℕ) : SecondCountableTopology (SUN N) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance instMeasurableMul₂SUN (N : ℕ) : MeasurableMul₂ (SUN N) :=
  ⟨continuous_mul.measurable⟩

instance instMeasurableInvSUN (N : ℕ) : MeasurableInv (SUN N) :=
  ⟨continuous_inv.measurable⟩

/-- Product Haar probability measure on 4D `SU(N)` gauge field configurations. -/
noncomputable def configHaar (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Measure (GaugeConfig N L) :=
  Measure.pi (fun _ : Link4D L => sunHaar N)

instance instIsProbabilityMeasureConfigHaar (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    IsProbabilityMeasure (configHaar N L) := by
  unfold configHaar
  infer_instance

instance instIsMulLeftInvariantConfigHaar (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Measure.IsMulLeftInvariant (configHaar N L) := by
  unfold configHaar
  infer_instance

instance instIsMulRightInvariantConfigHaar (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Measure.IsMulRightInvariant (configHaar N L) := by
  unfold configHaar
  infer_instance

instance instIsOpenPosMeasureConfigHaar (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Measure.IsOpenPosMeasure (configHaar N L) := by
  unfold configHaar
  infer_instance

/-! ## Section 2: Oriented Plaquette Holonomy, 4D Wilson Action, and Gibbs Expectations -/

/-- Oriented plaquette holonomy
`U_p = U(x, μ) * U(x + e_μ, ν) * U(x + e_ν, μ)⁻¹ * U(x, ν)⁻¹ ∈ SU(N)`. -/
def plaquetteHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (p : Plaquette4D L) : SUN N :=
  U (p.1.1, p.1.2.1) * U (shiftSite p.1.1 p.1.2.1, p.1.2.2) *
    (U (shiftSite p.1.1 p.1.2.2, p.1.2.1))⁻¹ * (U (p.1.1, p.1.2.2))⁻¹

theorem continuous_plaquetteHolonomy {N : ℕ} {L : Fin 4 → ℕ} (p : Plaquette4D L) :
    Continuous (fun U : GaugeConfig N L => plaquetteHolonomy U p) := by
  unfold plaquetteHolonomy
  have c1 : Continuous (fun U : GaugeConfig N L => U (p.1.1, p.1.2.1)) :=
    continuous_apply (p.1.1, p.1.2.1)
  have c2 : Continuous (fun U : GaugeConfig N L => U (shiftSite p.1.1 p.1.2.1, p.1.2.2)) :=
    continuous_apply (shiftSite p.1.1 p.1.2.1, p.1.2.2)
  have c3 : Continuous (fun U : GaugeConfig N L => (U (shiftSite p.1.1 p.1.2.2, p.1.2.1))⁻¹) :=
    (continuous_apply (shiftSite p.1.1 p.1.2.2, p.1.2.1)).inv
  have c4 : Continuous (fun U : GaugeConfig N L => (U (p.1.1, p.1.2.2))⁻¹) :=
    (continuous_apply (p.1.1, p.1.2.2)).inv
  exact ((c1.mul c2).mul c3).mul c4

theorem re_trace_le_dim_of_mem_unitaryGroup {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    W.trace.re ≤ (N : ℝ) := by
  have hre : W.trace.re = ∑ i : Fin N, (W i i).re := by
    change Complex.reAddGroupHom (∑ i : Fin N, W i i) = ∑ i : Fin N, Complex.reAddGroupHom (W i i)
    exact map_sum Complex.reAddGroupHom _ _
  rw [hre]
  have h1 : (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
  rw [h1]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (Complex.re_le_norm (W i i)).trans (entry_norm_le_one_of_mem_unitaryGroup hW i i)

theorem abs_re_trace_le_dim_of_mem_unitaryGroup {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    |W.trace.re| ≤ (N : ℝ) := by
  have hnorm : ‖W.trace‖ ≤ (N : ℝ) := by
    unfold Matrix.trace Matrix.diag
    calc
      ‖∑ i : Fin N, W i i‖ ≤ ∑ i : Fin N, ‖W i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => entry_norm_le_one_of_mem_unitaryGroup hW i i
      _ = (N : ℝ) := by simp
  exact (Complex.abs_re_le_norm W.trace).trans hnorm

/-- Fundamental 4D `SU(N)` Wilson action
`S_W(β, U) = β ∑_{p ∈ Plaquette4D L} (1 - (1 / N) Re Tr(U_p))`. -/
noncomputable def wilsonAction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) : ℝ :=
  β * ∑ p : Plaquette4D L,
    (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))

theorem plaquetteDefect_nonneg {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (p : Plaquette4D L) :
    0 ≤ 1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : ((plaquetteHolonomy U p).1.trace.re) ≤ (N : ℝ) :=
    re_trace_le_dim_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
  have hdiv : ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ) ≤ 1 :=
    (div_le_one hNr).mpr hle
  linarith

theorem continuous_wilsonAction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) :
    Continuous (fun U : GaugeConfig N L => wilsonAction β U) := by
  unfold wilsonAction
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  have htr : Continuous (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1.trace.re)) := by
    have hsum : (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1.trace.re)) =
        fun U => ∑ i : Fin N, (((plaquetteHolonomy U p).1 i i).re) := by
      funext U
      change Complex.reAddGroupHom (∑ i : Fin N, (plaquetteHolonomy U p).1 i i) = _
      exact map_sum Complex.reAddGroupHom _ _
    rw [hsum]
    refine continuous_finsetSum _ fun i _ => ?_
    have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
      exact (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp
      (hentry.comp (continuous_subtype_val.comp (continuous_plaquetteHolonomy p)))
  exact continuous_const.sub (htr.div_const _)

/-- Unnormalized Wilson Boltzmann factor `exp(-S_W(β, U))`. -/
noncomputable def boltzmannWeight {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) : ℝ :=
  Real.exp (-wilsonAction β U)

theorem continuous_boltzmannWeight {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) :
    Continuous (fun U : GaugeConfig N L => boltzmannWeight β U) :=
  Real.continuous_exp.comp (continuous_wilsonAction β).neg

theorem boltzmannWeight_pos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    0 < boltzmannWeight β U :=
  Real.exp_pos _

/-- Partition function `Z_{N, L}(β) = ∫ exp(-S_W(β, U)) dμ_Haar(U)`. -/
noncomputable def partitionFunction (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  ∫ U : GaugeConfig N L, boltzmannWeight β U ∂(configHaar N L)

theorem partitionFunction_pos (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    0 < partitionFunction N L β := by
  have hbound : ∀ U : GaugeConfig N L,
      Real.exp (- (|β| * (2 * (Fintype.card (Plaquette4D L) : ℝ)))) ≤ boltzmannWeight β U := by
    intro U
    unfold boltzmannWeight
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    have hsum_bound : |∑ p : Plaquette4D L,
        (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))| ≤
        2 * (Fintype.card (Plaquette4D L) : ℝ) := by
      calc
        |∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))|
            ≤ ∑ p : Plaquette4D L,
                |1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Plaquette4D L, (2 : ℝ) := by
              refine Finset.sum_le_sum fun p _ => ?_
              by_cases hN0 : N = 0
              · subst hN0; norm_num
              · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
                have habs : |((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| ≤ 1 := by
                  rw [abs_div, abs_of_pos hNr, div_le_one hNr]
                  exact abs_re_trace_le_dim_of_mem_unitaryGroup
                    ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
                have htri := abs_sub (1 : ℝ) (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))
                norm_num at htri
                linarith
        _ = 2 * (Fintype.card (Plaquette4D L) : ℝ) := by
              simp [mul_comm (2 : ℝ)]
    calc
      wilsonAction β U ≤ |wilsonAction β U| := le_abs_self _
      _ = |β| * |∑ p : Plaquette4D L,
            (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))| := by
            unfold wilsonAction
            exact abs_mul _ _
      _ ≤ |β| * (2 * (Fintype.card (Plaquette4D L) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_bound (abs_nonneg β)
  set c : ℝ := Real.exp (- (|β| * (2 * (Fintype.card (Plaquette4D L) : ℝ))))
  have hc_pos : 0 < c := Real.exp_pos _
  have hint : Integrable (fun U : GaugeConfig N L => boltzmannWeight β U) (configHaar N L) :=
    (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : c ≤ partitionFunction N L β := by
    have hc_int : ∫ _U : GaugeConfig N L, c ∂(configHaar N L) = c := by
      simp [Measure.real, measure_univ]
    rw [← hc_int]
    unfold partitionFunction
    exact integral_mono (integrable_const c) hint hbound
  exact lt_of_lt_of_le hc_pos hle

/-- Real-valued 4D Wilson Gibbs expectation `⟨F⟩_{N, L, β}`. -/
noncomputable def wilsonExpectation (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (F : GaugeConfig N L → ℝ) : ℝ :=
  (∫ U : GaugeConfig N L, F U * boltzmannWeight β U ∂(configHaar N L)) /
    partitionFunction N L β

/-- Complex-valued 4D Wilson Gibbs expectation `⟨F⟩_{N, L, β} ∈ ℂ`. -/
noncomputable def wilsonExpectationC (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (F : GaugeConfig N L → ℂ) : ℂ :=
  (∫ U : GaugeConfig N L, (boltzmannWeight β U : ℂ) * F U ∂(configHaar N L)) /
    (partitionFunction N L β : ℂ)

/-! ## Section 3: Exact Local `SU(N)` Gauge Invariance -/

/-- Local `SU(N)` lattice gauge transformation `U^g(x, μ) = g(x) * U(x, μ) * g(x + e_μ)⁻¹`. -/
def gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (U : GaugeConfig N L) : GaugeConfig N L :=
  fun e => g e.1 * U e * (g (shiftSite e.1 e.2))⁻¹

theorem plaquetteHolonomy_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (U : GaugeConfig N L) (p : Plaquette4D L) :
    plaquetteHolonomy (gaugeTransform g U) p =
      g p.1.1 * plaquetteHolonomy U p * (g p.1.1)⁻¹ := by
  unfold plaquetteHolonomy gaugeTransform
  dsimp only
  rw [shiftSite_comm p.1.1 p.1.2.2 p.1.2.1]
  group

theorem trace_plaquetteHolonomy_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (U : GaugeConfig N L) (p : Plaquette4D L) :
    (plaquetteHolonomy (gaugeTransform g U) p).1.trace =
      (plaquetteHolonomy U p).1.trace := by
  rw [plaquetteHolonomy_gaugeTransform]
  change ((g p.1.1).1 * (plaquetteHolonomy U p).1 * ((g p.1.1)⁻¹).1).trace = _
  rw [Matrix.trace_mul_cycle]
  have hinv : ((g p.1.1)⁻¹ * g p.1.1).1 = (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [inv_mul_cancel]
    rfl
  change (((g p.1.1)⁻¹ * g p.1.1).1 * (plaquetteHolonomy U p).1).trace = _
  rw [hinv, Matrix.one_mul]

theorem wilsonAction_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    wilsonAction β (gaugeTransform g U) = wilsonAction β U := by
  unfold wilsonAction
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [trace_plaquetteHolonomy_gaugeTransform]

theorem integral_gaugeTransform_eq_self {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Site4D L → SUN N) (f : GaugeConfig N L → E) :
    ∫ U : GaugeConfig N L, f (gaugeTransform g U) ∂(configHaar N L) =
      ∫ U : GaugeConfig N L, f U ∂(configHaar N L) := by
  let gL : GaugeConfig N L := fun e => g e.1
  let gR : GaugeConfig N L := fun e => (g (shiftSite e.1 e.2))⁻¹
  have h : (fun U : GaugeConfig N L => f (gaugeTransform g U)) =
      fun U => (fun V => f (V * gR)) (gL * U) := by
    funext U
    rfl
  rw [h, integral_mul_left_eq_self (μ := configHaar N L) (fun V => f (V * gR)) gL,
    integral_mul_right_eq_self (μ := configHaar N L) f gR]

theorem wilsonExpectation_of_gaugeInvariant {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (g : Site4D L → SUN N) (F : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => F (gaugeTransform g U)) =
      wilsonExpectation N L β F := by
  unfold wilsonExpectation
  congr 1
  have h1 : (fun U : GaugeConfig N L => F (gaugeTransform g U) * boltzmannWeight β U) =
      fun U => (fun V => F V * boltzmannWeight β V) (gaugeTransform g U) := by
    funext U
    simp [boltzmannWeight, wilsonAction_gaugeTransform]
  rw [h1]
  exact integral_gaugeTransform_eq_self g (fun V => F V * boltzmannWeight β V)

/-! ## Section 4: Unbroken Temporal `ℤ_N` Center Symmetry and Vanishing Polyakov Loop -/

/-- Temporal hyperplane `ℤ_N` center multiplier `Z(x, μ) = ω^k I_N` on temporal links `μ = 0` at
time slice `x 0 = t₀`, and `I_N` on all other links. -/
noncomputable def temporalCenterMultiplier (N : ℕ) [NeZero N] {L : Fin 4 → ℕ}
    (t₀ : ZMod (L 0)) (k : ZMod N) : GaugeConfig N L :=
  fun e => if e.2 = 0 ∧ e.1 0 = t₀ then centerPhase N k else 1

/-- Temporal hyperplane `ℤ_N` center twist `U ↦ temporalCenterMultiplier * U`. -/
noncomputable def temporalCenterTwist {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    (t₀ : ZMod (L 0)) (k : ZMod N) (U : GaugeConfig N L) : GaugeConfig N L :=
  temporalCenterMultiplier N t₀ k * U

theorem centerPhase_comm_matrix {N : ℕ} [NeZero N] (k : ZMod N) (W : SUN N) :
    centerPhase N k * W = W * centerPhase N k := by
  apply Subtype.ext
  change (centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ)) * W.1 =
    W.1 * (centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ))
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

theorem plaquetteHolonomy_temporalCenterTwist {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    (t₀ : ZMod (L 0)) (k : ZMod N) (U : GaugeConfig N L) (p : Plaquette4D L) :
    plaquetteHolonomy (temporalCenterTwist t₀ k U) p = plaquetteHolonomy U p := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  dsimp only at hlt
  have hν_ne : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  unfold plaquetteHolonomy temporalCenterTwist temporalCenterMultiplier
  dsimp only [Pi.mul_apply]
  simp only [hν_ne, false_and, ↓reduceIte, one_mul]
  by_cases hμ : μ = 0
  · subst hμ
    have hshift0 : shiftSite x ν 0 = x 0 := by
      unfold shiftSite
      exact Function.update_of_ne hν_ne.symm _ x
    simp only [true_and, hshift0]
    by_cases ht : x 0 = t₀
    · simp only [ht, ↓reduceIte]
      set M : SUN N := U (x, 0) * U (shiftSite x 0, ν) * (U (shiftSite x ν, 0))⁻¹
      have h1 : (centerPhase N k * U (x, 0)) * U (shiftSite x 0, ν) *
          (centerPhase N k * U (shiftSite x ν, 0))⁻¹ =
          (centerPhase N k * M) * (centerPhase N k)⁻¹ := by
        dsimp only [M]
        group
      rw [h1, centerPhase_comm_matrix k M]
      dsimp only [M]
      group
    · simp [ht]
  · simp [hμ]

theorem wilsonAction_temporalCenterTwist {N : ℕ} [NeZero N] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (t₀ : ZMod (L 0)) (k : ZMod N) (U : GaugeConfig N L) :
    wilsonAction β (temporalCenterTwist t₀ k U) = wilsonAction β U := by
  unfold wilsonAction
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [plaquetteHolonomy_temporalCenterTwist]

/-- Ordered temporal product of `m` links starting at spatial site `x` from `t = 0` to `m - 1`. -/
def temporalLineHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (U : GaugeConfig N L) : ℕ → SUN N
  | 0 => 1
  | m + 1 => temporalLineHolonomy x U m * U (Function.update x 0 (m : ZMod (L 0)), 0)

/-- Winding-`1` temporal Polyakov loop `P(x) = (1 / N) Tr(∏_{t=0}^{L_0 - 1} U((t, x⃗), 0))`. -/
noncomputable def polyakovLoop {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (U : GaugeConfig N L) : ℂ :=
  ((temporalLineHolonomy x U (L 0)).1.trace) / (N : ℂ)

theorem temporalLineHolonomy_twist_zero {N : ℕ} [NeZero N] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x : Site4D L) (k : ZMod N) (U : GaugeConfig N L) :
    ∀ m : ℕ, 1 ≤ m → m ≤ L 0 →
      temporalLineHolonomy x (temporalCenterTwist 0 k U) m =
        centerPhase N k * temporalLineHolonomy x U m := by
  intro m hm1 hmL
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp [temporalLineHolonomy, temporalCenterTwist, temporalCenterMultiplier]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_lt : n < L 0 := by omega
      have hne0 : (n : ZMod (L 0)) ≠ 0 := by
        intro hcast
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast_of_lt hn_lt, ZMod.val_zero] at hval
        exact hn0 hval
      have hupd : Function.update x 0 (n : ZMod (L 0)) 0 = (n : ZMod (L 0)) :=
        Function.update_self 0 _ x
      rw [temporalLineHolonomy, temporalLineHolonomy, ih hn1 (by omega)]
      simp only [temporalCenterTwist, Pi.mul_apply, temporalCenterMultiplier, true_and, hupd,
        hne0, ↓reduceIte, one_mul, mul_assoc]

theorem polyakovLoop_temporalCenterTwist_zero {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hL0 : 1 ≤ L 0) (x : Site4D L) (k : ZMod N) (U : GaugeConfig N L) :
    polyakovLoop x (temporalCenterTwist 0 k U) = centerScalar N k * polyakovLoop x U := by
  unfold polyakovLoop
  rw [temporalLineHolonomy_twist_zero x k U (L 0) hL0 (le_refl _)]
  change (((centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ)) *
    (temporalLineHolonomy x U (L 0)).1).trace) / (N : ℂ) = _
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

/-- Exact unbroken temporal `ℤ_N` center symmetry: on every finite 4D periodic torus and at every
inverse coupling `β ∈ ℝ` (strong or weak), the winding-`1` Polyakov loop expectation vanishes
identically for `SU(N)` (`N ≥ 2`). -/
theorem wilsonExpectationC_polyakovLoop_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (x : Site4D L) :
    wilsonExpectationC N L β (polyakovLoop x) = 0 := by
  have : NeZero N := ⟨by omega⟩
  have hL0 : 1 ≤ L 0 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (L 0))
  have hrot : ∀ k : ZMod N,
      wilsonExpectationC N L β (polyakovLoop x) =
        centerScalar N k * wilsonExpectationC N L β (polyakovLoop x) := by
    intro k
    unfold wilsonExpectationC
    have hint : ∫ U : GaugeConfig N L,
        (boltzmannWeight β U : ℂ) * polyakovLoop x U ∂(configHaar N L) =
        centerScalar N k * ∫ U : GaugeConfig N L,
          (boltzmannWeight β U : ℂ) * polyakovLoop x U ∂(configHaar N L) := by
      let Zk : GaugeConfig N L := temporalCenterMultiplier N 0 k
      have hleft := integral_mul_left_eq_self (μ := configHaar N L)
        (fun U : GaugeConfig N L => (boltzmannWeight β U : ℂ) * polyakovLoop x U) Zk
      conv_lhs => rw [← hleft]
      have hfun : (fun U : GaugeConfig N L =>
          (boltzmannWeight β (Zk * U) : ℂ) * polyakovLoop x (Zk * U)) =
          fun U => centerScalar N k * ((boltzmannWeight β U : ℂ) * polyakovLoop x U) := by
        funext U
        change (boltzmannWeight β (temporalCenterTwist 0 k U) : ℂ) *
          polyakovLoop x (temporalCenterTwist 0 k U) = _
        rw [boltzmannWeight, wilsonAction_temporalCenterTwist,
          polyakovLoop_temporalCenterTwist_zero hL0 x k U, ← boltzmannWeight]
        ring
      rw [hfun, integral_const_mul]
    conv_lhs => rw [hint]
    rw [mul_div_assoc]
  have hsum : (∑ _k : ZMod N, wilsonExpectationC N L β (polyakovLoop x)) =
      (∑ k : ZMod N, centerScalar N k) * wilsonExpectationC N L β (polyakovLoop x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => hrot k
  rw [sum_centerScalar_eq_zero hN, zero_mul, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul] at hsum
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hsum).resolve_left hNc

end TruthMines.YangMills4DMassGap
