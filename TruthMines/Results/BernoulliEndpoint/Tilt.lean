module

public import TruthMines.Results.BernoulliEndpoint.Spectrum

/-!
# The exponential tilt and the maximum probability of the sum
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

def tilt (d : G → ℝ) : Law G where
  s := univ
  p x := exp (-d x) / (∑ y, exp (-d y))
  nn _ := (div_pos (exp_pos _) (partition_positive d)).le
  mem _ := iff_of_true (mem_univ _) (div_pos (exp_pos _) (partition_positive d))
  total := by rw [← sum_div, div_self (partition_positive d).ne']

lemma tilt_eq (d : G → ℝ) :
    gap (tilt d) + (tilt d).E d = log (Fintype.card G) - log (∑ x, exp (-d x)) := by
  let Z := ∑ x, exp (-d x)
  have he : (tilt d).H = (tilt d).E d + log Z := by
    rw [Law.H, ← (tilt d).const (log Z), ← Law.add]
    apply Law.congr
    intro x _
    change -log (exp (-d x) / Z) = _
    rw [log_div (exp_pos _).ne' (partition_positive d).ne', log_exp]
    ring
  rw [gap, he]
  unfold Z
  ring

lemma tilt_atom {A : Type} [AddCommGroup A] (e : A → AddChar G ℂ) (ps : List (Law A))
    (hc : Compatible e ps) (hi : Set.InjOn e (Law.roll ps).s)
    (t : A) (ht : t ∈ (Law.roll ps).s) :
    gap (tilt (potential e ps)) + (tilt (potential e ps)).E (potential e ps) ≤
      -log ((Law.roll ps).p t) := by
  have hp := (Law.roll ps).pos ht
  have he := (inverse_bound e (Law.roll ps) hi t ht).trans
    (sum_le_sum (s := univ) fun x _ ↦ transform_bound e ps hc x)
  have hl := log_le_log (mul_pos (cardR_pos G) hp) he
  rw [log_mul (cardR_pos G).ne' hp.ne'] at hl
  rw [tilt_eq]
  linarith

end TruthMines.Results.BernoulliEndpoint
