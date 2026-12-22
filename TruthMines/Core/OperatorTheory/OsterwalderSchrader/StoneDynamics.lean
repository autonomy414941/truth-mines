module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.HamiltonianResolvent
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneGroup
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneModel
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneIntegral

/-!
# The exact strong generator of the resolvent evolution

Integration gives the derivative at every resolvent vector, even if the formal
frequency is unbounded. The converse commutes the resolvent with the norm derivative
and forces the maximal inverse graph, not just an unspecified self-adjoint extension.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution

open MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (R : H →L[ℂ] H) (hR : R.IsPositive) (hn : ‖R‖ ≤ 1)

theorem integrated_weighted (t : ℝ) (x : H) :
    weighted R hR hn t (R x) - R (R x) =
      ∫ s in (0:ℝ)..t, (-Complex.I) • weighted R hR hn s (x - R x) := by
  let Φ := calculus R hR hn
  let B : C(unitInterval, ℂ) →L[ℂ] (H →L[ℂ] H) := ⟨Φ.toLinearMap, continuous_calculus R hR hn⟩
  let L := (ContinuousLinearMap.apply ℂ H x).comp B
  have eq := congrArg L (integrated_phase t)
  rw [← L.intervalIntegral_comp_comm (continuous_velocity.intervalIntegrable _ _)] at eq
  have eval (f : C(unitInterval, ℂ)) : L f = Φ f x := rfl
  simp only [eval, velocity, map_sub, map_smul, map_mul, map_one] at eq
  simpa only [Φ, calculus_coord, sub_apply, mul_apply_eq_comp,
    smul_apply, one_apply_eq_self, weighted] using eq

theorem integrated_orbit (hd : DenseRange R) (hi : Function.Injective R) (t : ℝ) (x : H) :
    extended R hR hn hd t (R x) - R x =
      ∫ s in (0:ℝ)..t, (-Complex.I) • extended R hR hn hd s (x - R x) := by
  have hc : Continuous (fun s => (-Complex.I) • extended R hR hn hd s (x-R x)) :=
    continuous_const.smul (continuous_extended R hR hn hd _)
  apply hi
  rw [R.map_sub, ← R.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  simp only [R.map_smul, resolvent_extended]
  exact integrated_weighted R hR hn t x

/-- Every vector in the resolvent image has the asserted strong derivative. The proof
uses the Bochner fundamental theorem, not a uniform derivative of the bare phase. -/
theorem derivative_on_range (hd : DenseRange R) (hi : Function.Injective R) (x : H) :
    HasDerivAt (fun t : ℝ => extended R hR hn hd t (R x))
      ((-Complex.I) • (x - R x)) 0 := by
  let v := fun s : ℝ => (-Complex.I) • extended R hR hn hd s (x-R x)
  have hc : Continuous v := continuous_const.smul (continuous_extended R hR hn hd _)
  have he : (fun t : ℝ => extended R hR hn hd t (R x)) =
      (fun t : ℝ => (∫ s in (0:ℝ)..t, v s) + R x) := by
    funext t
    exact sub_eq_iff_eq_add.mp (integrated_orbit R hR hn hd hi t x)
  rw [he]
  have d := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt
  simpa only [v, extended_zero R hR hn hd hi] using d.add_const (R x)

/-- The strong derivative gives the *entire* self-adjoint resolvent graph. -/
theorem derivative_graph_iff (hd : DenseRange R) (hi : Function.Injective R) (y z : H) :
    HasDerivAt (fun t : ℝ => extended R hR hn hd t y) ((-Complex.I) • z) 0 ↔ R (y+z) = y := by
  constructor
  · intro deriv
    have d := (R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 deriv
    have e : (fun t : ℝ => R (extended R hR hn hd t y)) =
        (fun t : ℝ => extended R hR hn hd t (R y)) := by
      funext t
      rw [resolvent_extended, extended_resolvent]
    change HasDerivAt (fun t : ℝ => R (extended R hR hn hd t y)) (R ((-Complex.I) • z)) 0 at d
    rw [e] at d
    have q := d.unique (derivative_on_range R hR hn hd hi y)
    rw [R.map_smul] at q
    have q' := congrArg (fun x : H => Complex.I • x) q
    simp [smul_smul] at q'
    rw [R.map_add, q']; abel
  · intro eq
    have d := derivative_on_range R hR hn hd hi (y+z)
    rw [eq] at d
    simpa only [add_sub_cancel_left] using d

include hR hn in
/-- The forward Stone theorem for the maximal unbounded Hamiltonian encoded by
an arbitrary injective positive contractive resolvent, without a pure-point assumption. -/
theorem resolvent_stone_generator (hi : Function.Injective R) : HasResolventDynamics R := by
  have hd : DenseRange R := (LogHamiltonian.fromResolvent_selfAdjoint R hi hR.isSelfAdjoint).dense_domain
  let V := unitaryEvolution R hR hn hd hi
  let rep : AddChar ℝ (H ≃ₗᵢ[ℂ] H) :=
    { toFun := V
      map_zero_eq_one' := LinearIsometryEquiv.ext (fun x => extended_zero R hR hn hd hi x)
      map_add_eq_mul' := fun t s => LinearIsometryEquiv.ext (fun x => extended_add R hR hn hd hi t s x) }
  refine ⟨rep, continuous_extended R hR hn hd, derivative_graph_iff R hR hn hd hi, ?_⟩
  intro t y z
  let U := unitaryEvolution R hR hn hd hi t
  have comm (x : H) : R (U x) = U (R x) := by
    change R (extended R hR hn hd t x) = extended R hR hn hd t (R x)
    rw [resolvent_extended,extended_resolvent]
  change R (y+z) = y ↔ R (U y + U z) = U y
  rw [← U.map_add,comm]
  exact U.injective.eq_iff.symm

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution
