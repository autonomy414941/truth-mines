module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Electric
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Positive plaquette expansion for the center-twisted Wilson partition

Shifting each fundamental half-trace by one makes every active plaquette
factor nonnegative for either choice of center sign. The scalar normalization
is the same for all twists. Center changes of link variables can therefore be
made separately in each occupied-set integral.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex

open _root_.MeasureTheory
open scoped BigOperators Matrix

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The activity of a single occupied plaquette in the positive Wilson expansion. -/
noncomputable def activity (β : ℝ) (b : Bool) (p : Plaquette4D L) (U : GaugeConfig 2 L) : ℝ :=
  Real.exp (β * (1 + (flip b (plaquetteHolonomy U p)).1.trace.re / 2)) - 1

omit [∀ μ, NeZero (L μ)] in
theorem activity_bounds {β : ℝ} (hβ : 0 ≤ β) (b : Bool) (p : Plaquette4D L)
    (U : GaugeConfig 2 L) :
    0 ≤ activity β b p U ∧ activity β b p U ≤ Real.exp (2*β) - 1 := by
  let g := flip b (plaquetteHolonomy U p)
  have h := abs_re_trace_le_dim_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff.mp g.2).1)
  change |g.1.trace.re| ≤ (2:ℝ) at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  change 0 ≤ Real.exp (β * (1 + g.1.trace.re / 2)) - 1 ∧
    Real.exp (β * (1 + g.1.trace.re / 2)) - 1 ≤ Real.exp (2*β) - 1
  constructor
  · exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hβ (by linarith)))
  · apply sub_le_sub_right
    apply Real.exp_le_exp.mpr
    calc
      β * (1 + g.1.trace.re / 2) ≤ β * 2 := mul_le_mul_of_nonneg_left (by linarith) hβ
      _ = 2*β := mul_comm ..

omit [∀ μ, NeZero (L μ)] in
theorem continuous_activity (β : ℝ) (b : Bool) (p : Plaquette4D L) :
    Continuous (activity β b p) := by
  unfold activity
  apply Continuous.sub _ continuous_const
  apply Real.continuous_exp.comp
  refine continuous_const.mul (continuous_const.add (Continuous.div_const ?_ _))
  apply Complex.continuous_re.comp
  apply Continuous.matrix_trace
  exact (continuous_const.mul (continuous_plaquetteHolonomy p)).subtype_val

/-- A nonnegative occupied-set monomial on actual lattice link configurations. -/
noncomputable def occupied (β : ℝ) (t : Plaquette4D L → Bool) (A : Finset (Plaquette4D L))
    (U : GaugeConfig 2 L) : ℝ := ∏ p ∈ A, activity β (t p) p U

/-- Integrated occupied-set weight before the common scalar normalization. -/
noncomputable def weight (β : ℝ) (t : Plaquette4D L → Bool) (A : Finset (Plaquette4D L)) : ℝ :=
  ∫ U, occupied β t A U ∂configHaar 2 L

omit [∀ μ, NeZero (L μ)] in
theorem continuous_occupied (β : ℝ) (t : Plaquette4D L → Bool)
    (A : Finset (Plaquette4D L)) : Continuous (occupied β t A) := by
  unfold occupied
  exact continuous_finsetProd _ fun p _ => continuous_activity β (t p) p

theorem weight_nonneg {β : ℝ} (hβ : 0 ≤ β) (t : Plaquette4D L → Bool)
    (A : Finset (Plaquette4D L)) : 0 ≤ weight β t A :=
  integral_nonneg fun U => Finset.prod_nonneg fun p _ => (activity_bounds hβ (t p) p U).1

/-- Removing the positive shift from every plaquette contributes one scalar. -/
noncomputable def normalization (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  Real.exp (-(2*β*(Fintype.card (Plaquette4D L):ℝ)))

private theorem scaled_twistedWeight (β : ℝ) (t : Plaquette4D L → Bool) (U : GaugeConfig 2 L) :
    twistedWeight β t U = normalization L β *
      ∏ p : Plaquette4D L, (1 + activity β (t p) p U) := by
  classical
  simp only [activity, add_sub_cancel, normalization, twistedWeight]
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  ring

/-- Exact finite positive expansion of a twisted partition function. -/
theorem partition_expansion (β : ℝ) (t : Plaquette4D L → Bool) :
    twistedPartition β t = normalization L β * ∑ A : Finset (Plaquette4D L), weight β t A := by
  classical
  unfold twistedPartition
  simp_rw [scaled_twistedWeight β t, Finset.prod_one_add]
  simp only [Finset.powerset_univ]
  rw [integral_const_mul, integral_finsetSum]
  · rfl
  · intro A _
    exact (continuous_occupied β t A).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

omit [∀ μ, NeZero (L μ)] in
private theorem activity_flip (β : ℝ) (b : Bool) (s : Link4D L → Bool)
    (p : Plaquette4D L) (U : GaugeConfig 2 L) :
    activity β b p (flipConfig s U) = activity β (b ^^ boundarySign s p) p U := by
  simp only [activity, plaquetteHolonomy_flipConfig, flip_flip]

/-- If a twist is a link coboundary on the occupied faces, its occupied-set
weight is exactly the untwisted weight. There is no condition off that set. -/
theorem weight_eq_of_local_coboundary (β : ℝ) (t : Plaquette4D L → Bool)
    (A : Finset (Plaquette4D L)) (s : Link4D L → Bool) (h : ∀ p ∈ A, t p = boundarySign s p) :
    weight β t A = weight β (fun _ => false) A := by
  let u : GaugeConfig 2 L := fun e => signElement (s e)
  have heq (U : GaugeConfig 2 L) :
      occupied β (fun _ => false) A (u * U) = occupied β t A U := by
    change occupied β (fun _ => false) A (flipConfig s U) = _
    unfold occupied
    apply Finset.prod_congr rfl
    intro p hp
    simp [activity_flip, h p hp]
  unfold weight
  simp_rw [← heq]
  exact integral_mul_left_eq_self (occupied β (fun _ => false) A) u

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
