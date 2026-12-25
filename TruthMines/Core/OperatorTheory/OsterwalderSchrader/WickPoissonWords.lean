module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickPoissonTransfer
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickEnergySpectrum
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Poisson recovery of arbitrary ordered imaginary-time products

The product of the original Cauchy probabilities treats every successive gap
independently. Ordered bounded fields need not commute with each other, with
the transfer, or with its support projection. -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.Poisson

open _root_.MeasureTheory ProbabilityTheory Set FourierTransform
open scoped FourierTransform NNReal ENNReal
open TemporalSpectrum
open ComplexTime CyclicSpectrum StoneEvolution _root_.MeasureTheory Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)

/-- Splitting the standard product probability over the first time variable. -/
theorem cauchy_pi_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (a : Fin (n+1) → ℝ≥0) (t : Fin (n+1) → ℝ)
    (f : (Fin (n+1) → ℝ) → E) (hf : Integrable f (Measure.pi fun i => cauchyMeasure (t i) (a i))) :
    let innerF := fun s : ℝ => ∫ u : Fin n → ℝ, f (Fin.cons (α:=fun _ : Fin (n+1) => ℝ) s u)
      ∂(Measure.pi fun i => cauchyMeasure (t i.succ) (a i.succ))
    Integrable innerF (cauchyMeasure (t 0) (a 0)) ∧
    (∫ u, f u ∂(Measure.pi fun i => cauchyMeasure (t i) (a i))) =
      ∫ s, innerF s ∂(cauchyMeasure (t 0) (a 0)) := by
  let μ := fun i => cauchyMeasure (t i) (a i)
  have mp := (measurePreserving_piFinSuccAbove μ 0).symm
  have hp := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
  simp only [Function.comp_def] at hp
  constructor
  · simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
      Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq,μ] using hp.integral_prod_left
  · rw [← mp.integral_comp',integral_prod _ hp]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
      Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq,μ]

private theorem word_on_boundary_continuous (x : H) (n : ℕ) (O : Fin n → H →L[ℂ] H) :
    Continuous (wordVector (fun u : ℝ => evolution T hT hn (timePoint 0 u)) x n O) := by
  let z := fun (u : Fin n → ℝ) (i : Fin n) => timePoint 0 (u i)
  have hc : Continuous z := by dsimp [z,timePoint]; fun_prop
  have hz (u : Fin n → ℝ) : z u ∈ tube closedHalf n := fun i => show 0≤(timePoint 0 (u i)).re by simp
  have h := (vector_word_continuous _ (global_supported_evolution T hT hn) x n O).comp_continuous hc hz
  exact h.congr fun u => (word_reparam (evolution T hT hn) (timePoint 0) x n O u).symm

/-- The true vector-valued boundary word is integrable against every finite Borel law. -/
theorem word_on_boundary_integrable (x : H) (n : ℕ) (O : Fin n → H →L[ℂ] H)
    (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] :
    Integrable (wordVector (fun u : ℝ => evolution T hT hn (timePoint 0 u)) x n O) μ := by
  apply Integrable.of_bound (word_on_boundary_continuous T hT hn x n O).aestronglyMeasurable ((∏ i, ‖O i‖)*‖x‖)
  filter_upwards [] with u
  exact word_contraction_bound _ x n O u (fun i => evolution_contracts T hT hn
    (show 0≤(timePoint 0 (u i)).re by simp))

/-- The entire closed complex-time tube is an explicit product Poisson integral of the
real-time ordered vectors on the same Hilbert space, for arbitrary noncommuting fields. -/
private theorem ordered_poisson_integral (x : H) (n : ℕ) (O : Fin n → H →L[ℂ] H)
    (a : Fin n → ℝ≥0) (t : Fin n → ℝ) :
    (∫ u : Fin n → ℝ, wordVector (fun r : ℝ => evolution T hT hn (timePoint 0 r)) x n O u
      ∂(Measure.pi fun i => cauchyMeasure (t i) (a i))) =
    wordVector (fun z : ℂ => evolution T hT hn z) x n O (fun i => timePoint (a i) (t i)) := by
  induction n with
  | zero => simp [wordVector]
  | succ n ih =>
    let tail := fun i : Fin n => O i.succ
    let μ := Measure.pi fun i : Fin n => cauchyMeasure (t i.succ) (a i.succ)
    let g := wordVector (fun r : ℝ => evolution T hT hn (timePoint 0 r)) x n tail
    have hg : Integrable g μ := word_on_boundary_integrable T hT hn x n tail μ
    let v := wordVector (fun z : ℂ => evolution T hT hn z) x n tail (fun i => timePoint (a i.succ) (t i.succ))
    have ht : (∫ u, g u ∂μ) = v := ih tail _ _
    rw [(cauchy_pi_cons a t _ (word_on_boundary_integrable T hT hn x _ O _)).2]
    have hinner (s : ℝ) : (∫ u, evolution T hT hn (timePoint 0 s) (O 0 (g u)) ∂μ) =
        evolution T hT hn (timePoint 0 s) (O 0 v) := by
      have h := ((evolution T hT hn (timePoint 0 s)).comp (O 0)).integral_comp_comm hg
      rw [ht] at h
      exact h
    calc
      _ = ∫ s, evolution T hT hn (timePoint 0 s) (O 0 v) ∂(cauchyMeasure (t 0) (a 0)) := by
        apply integral_congr_ae
        filter_upwards [] with s
        simpa only [wordVector,Fin.cons_zero,Fin.cons_succ,g,tail,μ] using hinner s
      _ = _ := (strong_poisson T hT hn (a 0) (t 0) (O 0 v)).2

/-- Integrability and the product-Poisson identity for ordered vectors on the original
Hilbert space, even when insertions do not preserve the transfer support. -/
theorem ordered_poisson (x : H) (n : ℕ) (O : Fin n → H →L[ℂ] H)
    (a : Fin n → ℝ≥0) (t : Fin n → ℝ) :
    Integrable (wordVector (fun r : ℝ => evolution T hT hn (timePoint 0 r)) x n O)
      (Measure.pi fun i => cauchyMeasure (t i) (a i)) ∧
    (∫ u : Fin n → ℝ, wordVector (fun r : ℝ => evolution T hT hn (timePoint 0 r)) x n O u
      ∂(Measure.pi fun i => cauchyMeasure (t i) (a i))) =
    wordVector (fun z : ℂ => evolution T hT hn z) x n O (fun i => timePoint (a i) (t i)) :=
  ⟨word_on_boundary_integrable T hT hn x n O _,ordered_poisson_integral T hT hn x n O a t⟩

theorem scalar_poisson (x y : H) (n : ℕ) (O : Fin n → H →L[ℂ] H)
    (a : Fin n → ℝ≥0) (t : Fin n → ℝ) :
    Integrable (fun u : Fin n → ℝ => inner ℂ y (wordVector (fun r : ℝ => evolution T hT hn (timePoint 0 r)) x n O u))
      (Measure.pi fun i => cauchyMeasure (t i) (a i)) ∧
    (∫ u : Fin n → ℝ, inner ℂ y (wordVector (fun r : ℝ => evolution T hT hn (timePoint 0 r)) x n O u)
      ∂(Measure.pi fun i => cauchyMeasure (t i) (a i))) =
    inner ℂ y (wordVector (fun z : ℂ => evolution T hT hn z) x n O (fun i => timePoint (a i) (t i))) :=
  ⟨(innerSL ℂ y).integrable_comp (word_on_boundary_integrable T hT hn x n O _),
    ((innerSL ℂ y).integral_comp_comm (word_on_boundary_integrable T hT hn x n O _)).trans
      (congrArg (inner ℂ y) (ordered_poisson T hT hn x n O a t).2)⟩

/-- The actual independent Cauchy probability kernels used to recover every closed-tube
value from its real-time data, including zero width as a Dirac measure. -/
def HasProductPoissonTrace {n : ℕ} (G : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ (a : Fin n → ℝ≥0) (t : Fin n → ℝ),
    Integrable (fun u : Fin n → ℝ => G (fun i => timePoint 0 (u i))) (Measure.pi fun i => cauchyMeasure (t i) (a i)) ∧
    (∫ u : Fin n → ℝ, G (fun i => timePoint 0 (u i))
      ∂(Measure.pi fun i => cauchyMeasure (t i) (a i))) =
    G (fun i => timePoint (a i) (t i))

/-- Estimates on the measured boundary propagate into the whole tube with constant one.
This does not assert numerical stability of continuation from discrete noisy data. -/
theorem closed_tube_stability {n : ℕ} {G V : (Fin n → ℂ) → ℂ}
    (hG : HasProductPoissonTrace G) (hV : HasProductPoissonTrace V) {C : ℝ}
    (he : ∀ u : Fin n → ℝ, ‖G (fun i => timePoint 0 (u i)) - V (fun i => timePoint 0 (u i))‖ ≤ C)
    (a : Fin n → ℝ≥0) (t : Fin n → ℝ) :
    ‖G (fun i => timePoint (a i) (t i)) - V (fun i => timePoint (a i) (t i))‖ ≤ C := by
  rw [←(hG a t).2, ←(hV a t).2, ←integral_sub (hG a t).1 (hV a t).1]
  simpa using norm_integral_le_of_norm_le_const (μ := Measure.pi fun i => cauchyMeasure (t i) (a i))
    (Filter.Eventually.of_forall he)


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.Poisson
