module

public import TruthMines.Results.RoundAverage.Sizing

/-!
# Simultaneously meeting the comparison and marker requirements
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

namespace Regime

variable (h : Regime p k s R n)
include h

lemma dictionary_cost :
    ((h.choice.B:ℝ)+1)*exp (-depthCost p (depth s)) ≤ exp (-(depth s:ℝ)/2) := by
  refine (mul_le_mul_of_nonneg_right (by linarith [h.few] :
    (h.choice.B:ℝ)+1 ≤ exp (↑(depth s)/10)) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,depthCost]
  linarith [impact_lower p (depth s),h.size]

lemma errors :
    (↑(2*h.choice.D+1):ℝ)*(h.choice.eta+tolerance p (depth s) +
      ((h.choice.B:ℝ)+1)*exp (-depthCost p (depth s))) < rate p := by
  have hp := rate_pos p
  have ha : (↑(2*h.choice.D+1):ℝ) ≤ exp (↑(depth s)/10) := by
    refine le_trans ?_ h.few
    exact le_trans (Nat.cast_le.mpr h.choice.room) (by linarith)
  have he : h.choice.eta ≤ exp (-(depth s:ℝ)/2) := tiny_gap _
  have hh := (tolerance_small p h.size).trans (tiny_gap _)
  have ht := h.dictionary_cost
  rw [← div_lt_one hp,div_eq_mul_inv]
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul ha (show _ ≤ 3 * exp (-(depth s:ℝ)/2)
    from le_trans (add_le_add (add_le_add he hh) ht) (by linarith))
    (by have := h.choice.eta_pos; unfold tolerance; positivity) (exp_pos _).le)
    h.reciprocal (by positivity) (by positivity)) ?_
  rw [mul_left_comm,mul_assoc,← exp_add,← exp_add]
  have hu : 3 ≤ exp ((depth s:ℝ)/10) := by linarith [h.size,add_one_le_exp ((depth s:ℝ)/10)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu (exp_pos _).le) ?_
  rw [← exp_add,exp_lt_one_iff]
  linarith [h.size]

lemma setup : Setup h.choice n (depthCost p (depth s)) (tolerance p (depth s)) :=
  ⟨h.fits,h.context,h.head,h.tail,h.search,exp_pos _,tolerance_small p h.size,
    h.cut,accuracy _ h.size,h.errors,h.localTest.exclude⟩

lemma marker_error : markerCost h.choice n (tolerance p (depth s)) ≤ exp (-12*(s:ℝ)) := by
  have hs : 32 ≤ (s:ℝ) := by linarith [h.coarse.size]
  have hn := plus_two hs (by linarith [h.upper,exp_pos (s:ℝ)] : (n:ℝ) ≤ 2*exp s)
  have ha : h.choice.b.missBound h.choice.k n ≤ exp (-19*(s:ℝ)) := by
    unfold Marker.missBound
    rw [show -19*(s:ℝ) = -20*s+s by ring]
    apply add_exp hs h.coarse.crossing_small
    refine (mul_le_mul hn h.coarse.score_small (exp_pos _).le (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith
  have hb : h.choice.b.missBound h.choice.k n/tolerance p (depth s) ≤ exp (-18*(s:ℝ)) := by
    rw [tolerance,div_le_iff₀ (exp_pos _)]
    refine ha.trans ?_
    rw [← exp_add,exp_le_exp]
    linarith [h.log_small]
  have hh : 0 ≤ h.choice.b.missBound h.choice.k n/tolerance p (depth s) := by
    unfold Marker.missBound Marker.maskError Marker.scoreError tolerance
    positivity
  exact (mul_le_mul h.upper (mul_le_mul (by linarith : (n:ℝ)+1 ≤ exp (2*s)) hb hh
    (exp_pos _).le) (by positivity) (exp_pos _).le).trans
    (by rw [← exp_add,← exp_add,exp_le_exp]; linarith)

end Regime

end

end TruthMines.Results.RoundAverage
