module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SlabPowers

/-!
# From a periodic product of real kernels to an integrated slab

Identify the cycle with the diagonal integral of the positive-width
convolution power, retaining the product measure on the intermediate
layers. This works also for kernels without reflection positivity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SlabPowers

open _root_.MeasureTheory

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] (K : C(X × X, ℝ))

omit [T2Space X] in
private theorem split {n : ℕ} {f : (Fin (n+1) → X) → ℝ} (hf : Continuous f) :
    (∫ z, f z ∂Measure.pi (fun _ => μ)) =
      ∫ u, ∫ v, f (Fin.cons u v) ∂Measure.pi (fun _ : Fin n => μ) ∂μ := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
  have h : MeasurePreserving e.symm (μ.prod ν) (Measure.pi fun _ => μ) :=
    (measurePreserving_piFinSuccAbove (fun _ => μ) (0 : Fin (n+1))).symm
  have hi := h.integrable_comp_of_integrable
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp only [Function.comp_def] at hi
  rw [← h.integral_comp' f, integral_prod _ hi]
  simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq, ν]

/-- Forward path with final edge to a prescribed endpoint. -/
def path (n : ℕ) (y : X) (z : Fin (n+1) → X) :=
  (∏ i : Fin n, K (z i.castSucc,z i.succ)) * K (z (Fin.last n),y)

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
private theorem step_path (n : ℕ) (x u y : X) (v : Fin n → X) :
    path K (n+1) y (Fin.cons x (Fin.cons u v)) =
      K (x,u) * path K n y (Fin.cons u v) := by
  simp only [path, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
    Fin.castSucc_succ, ← Fin.succ_last, mul_assoc]

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
private theorem cont (n : ℕ) (x y : X) :
    Continuous (fun v : Fin n → X => path K n y (Fin.cons x v)) := by
  have h : Continuous (fun v : Fin n → X => (Fin.cons x v : Fin (n+1) → X)) := by
    refine continuous_pi ?_
    intro i
    cases i using Fin.cases
    · simpa using (continuous_const (y := x) : Continuous fun _ : Fin n → X => x)
    · rename_i i
      simpa using continuous_apply (A := fun _ : Fin n => X) i
  unfold path
  fun_prop

theorem slab_path (n : ℕ) (x y : X) :
    (∫ v : Fin n → X, path K n y (Fin.cons x v) ∂Measure.pi fun _ => μ) =
      slab μ K n (x,y) := by
  induction n generalizing x with
  | zero => simp [path, slab]
  | succ n ih =>
    rw [split μ (cont K _ x y), slab, join_apply]
    simp only [step_path, integral_const_mul, ih]

theorem loop_path (n : ℕ) :
    (∫ z : Fin (n+1) → X, path K n (z 0) z ∂Measure.pi fun _ => μ) =
      loop μ K n := by
  rw [split μ (by unfold path; fun_prop)]
  simp only [Fin.cons_zero, slab_path, loop]

end TruthMines.Core.MeasureTheory.GaugeTheory.SlabPowers
