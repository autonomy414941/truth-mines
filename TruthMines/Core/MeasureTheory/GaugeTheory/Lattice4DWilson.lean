module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar

/-!
# 4D Non-Abelian `SU(N)` Wilson Lattice Gauge Theory and Local Gauge Invariance

Exact four-dimensional `SU(N)` (`N ≥ 2`) Wilson lattice gauge theory on periodic 4D tori
`Λ = ∏_{μ=0}^3 (ℤ / L_μ ℤ)`:
- 4D hypercubic lattice sites `Site4D L`, directed links `Link4D L`, oriented plaquettes
  `Plaquette4D L`, gauge field configurations `GaugeConfig N L := Link4D L → SUN N`, and the
  bi-invariant product Haar probability measure `configHaar N L`;
- Oriented plaquette holonomy `plaquetteHolonomy U p`, Wilson action `wilsonAction β U`, positivity
  of the partition function `0 < partitionFunction N L β` for every `β : ℝ`, and normalized real
  and complex Gibbs expectations `wilsonExpectation` / `wilsonExpectationC`;
- Exact local `SU(N)` gauge invariance (`trace_plaquetteHolonomy_gaugeTransform`,
  `wilsonAction_gaugeTransform`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix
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

theorem val_shiftSite_self_of_lt {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {x : Site4D L} {μ : Fin 4} (hlt : (x μ).val + 1 < L μ) :
    ((shiftSite x μ) μ).val = (x μ).val + 1 := by
  have hcast : (shiftSite x μ) μ = (((x μ).val + 1 : ℕ) : ZMod (L μ)) := by
    simp [shiftSite]
  rw [hcast, ZMod.val_natCast_of_lt hlt]

/-- Directed links `(x, μ)` of the 4D torus. -/
abbrev Link4D (L : Fin 4 → ℕ) := Site4D L × Fin 4

/-- Positively oriented elementary plaquettes `(x, μ, ν)` with `0 ≤ μ < ν < 4` (`6 |Λ|` total). -/
abbrev Plaquette4D (L : Fin 4 → ℕ) :=
  { p : Site4D L × Fin 4 × Fin 4 // p.2.1 < p.2.2 }

/-- `SU(N)` lattice gauge configurations assigning an element of `SU(N)` to every 4D link. -/
abbrev GaugeConfig (N : ℕ) (L : Fin 4 → ℕ) := Link4D L → SUN N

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
  exact (Complex.re_le_norm (W i i)).trans (entry_norm_bound_of_unitary hW i i)

theorem abs_re_trace_le_dim_of_mem_unitaryGroup {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    |W.trace.re| ≤ (N : ℝ) := by
  have hnorm : ‖W.trace‖ ≤ (N : ℝ) := by
    unfold Matrix.trace Matrix.diag
    calc
      ‖∑ i : Fin N, W i i‖ ≤ ∑ i : Fin N, ‖W i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary hW i i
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

/-- Uniform pointwise bound on `|wilsonAction β U|` across all finite-lattice configurations. -/
theorem abs_wilsonAction_le {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    |wilsonAction β U| ≤ |β| * (2 * (Fintype.card (Plaquette4D L) : ℝ)) := by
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
  unfold wilsonAction
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hsum_bound (abs_nonneg β)

theorem exp_neg_le_boltzmannWeight {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    Real.exp (- (|β| * (2 * (Fintype.card (Plaquette4D L) : ℝ)))) ≤ boltzmannWeight β U := by
  unfold boltzmannWeight
  exact Real.exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans (abs_wilsonAction_le β U)))

theorem boltzmannWeight_le_exp {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    boltzmannWeight β U ≤ Real.exp (|β| * (2 * (Fintype.card (Plaquette4D L) : ℝ))) := by
  unfold boltzmannWeight
  have h := (abs_le.mp (abs_wilsonAction_le β U)).1
  exact Real.exp_le_exp.mpr (by linarith)

/-- Partition function `Z_{N, L}(β) = ∫ exp(-S_W(β, U)) dμ_Haar(U)`. -/
noncomputable def partitionFunction (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  ∫ U : GaugeConfig N L, boltzmannWeight β U ∂(configHaar N L)

theorem partitionFunction_pos (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    0 < partitionFunction N L β := by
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
    exact integral_mono (integrable_const c) hint (exp_neg_le_boltzmannWeight β)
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

end TruthMines.Core.MeasureTheory.GaugeTheory
