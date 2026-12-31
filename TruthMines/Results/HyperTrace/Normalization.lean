module

public import TruthMines.Results.HyperTrace.Norm

/-!
# Uniformly bounded statistics as marks on the next axis

An initial mark for the next induction step must be bounded on the
entire alphabet of slices. Truncation does not affect a restriction
by any allowed tuple of masks.
-/

@[expose] public section

namespace TruthMines.Results.HyperTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace MatrixTrace CircularTrace
open scoped ComplexConjugate

variable {p : Parameter} {d n m k : ℕ}
variable {M D R r : ℕ} {S A B L K δ ε : ℝ} {α β z : ℂ}

def Fits (n R M : ℕ) (S : ℝ) (d : ℕ) (F : Tensor d → ℂ) : Prop :=
  ∀ X, (grades n R d).valid (angular S/M) 1 (fun I => F (restrict d (expand n d I) X))

variable {F : Tensor d → ℂ} {X Y : Tensor d}

lemma Fits.raw (hF : Fits n R M S d F) (h : Plan p n R M S) {I : Axes d}
    (hi : short n d I) (U : Tensor d) :
    ‖F (restrict d I U)‖ ≤ exp (charge R S d M) :=
  source_bound (f := fun J => F (restrict d J U)) h
    ((grades n R d).widen (hF U) h.aperture h.positive) hi

lemma Fits.normalize (hF : Fits n R M S d F) (h : Plan p n R M S) (hx : Full n d X)
    (hy : Full n d Y) (hg : exp (-L) ≤ ‖F X - F Y‖) :
    ∃ G, Fits n R M S d G ∧ (∀ U, ‖G U‖ ≤ 1) ∧
      exp (-(L+charge R S d M)) ≤ ‖G X - G Y‖ := by
  let c : ℂ := exp (-(charge R S d M))
  have hc : ‖c‖ = exp (-(charge R S d M)) := by
    exact (Complex.norm_real _).trans (abs_of_pos (exp_pos _))
  have hc' : ‖c‖ ≤ 1 := by
    rw [hc,exp_le_one_iff]
    exact neg_nonpos.mpr (Budget.nonnegative h d)
  let G (U : Tensor d) := if ‖F U‖ ≤ exp (charge R S d M) then c*F U else 0
  have he {U : Tensor d} (hu : Full n d U) : G U = c*F U := by
    have hu' := hF.raw h (whole_short n d) U
    rw [restrict_whole hu] at hu'
    exact ite_eq_left hu'
  refine ⟨G,fun U => ?_,fun U => ?_,?_⟩
  · convert scaled (hF U) hc' using 1
    funext I
    exact ite_eq_left (hF.raw h (expand_short I) U)
  · unfold G
    split
    next ht =>
      rw [norm_mul,hc]
      exact (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans_eq
        (by rw [← exp_add,neg_add_cancel,exp_zero])
    simp
  rw [he hx,he hy,← mul_sub,norm_mul,hc,neg_add_rev,exp_add]
  exact mul_le_mul_of_nonneg_left hg (exp_pos _).le

end

end TruthMines.Results.HyperTrace
