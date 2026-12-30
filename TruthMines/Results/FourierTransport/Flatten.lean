module

public import TruthMines.Results.FourierTransport.Boxes

/-!
# Rudin–Shapiro cancellation in all spatial directions
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold

open TruthMines.Core.Probability.ProbabilityMixtures

namespace Sharp

variable {d : ℕ} {h R : ℝ} {P Q : Pair d}

def joint (P Q : Pair d) (ξ : Space d) := ‖P.diff ξ‖^2 + ‖Q.diff ξ‖^2

lemma halve (P Q : Pair d) (v ξ : Space d) :
    joint (attach P Q v) (attach P Q.flip v) ξ = joint P Q ξ / 2 := by
  simp only [joint,attach_diff,flip_diff,neg_mul,← sub_eq_add_neg,norm_div,
    Complex.norm_ofNat,div_pow,norm_add_sq_real,norm_sub_sq_real,
    norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  ring

def side (R : ℝ) (S : Finset (Fin d)) (j : Fin d) : ℝ := if j ∈ S then 2*R else R

lemma directions (hh : 0 ≤ h) (hP : Good P h (fun _ => R)) (hQ : Good Q h (fun _ => R))
    (S : Finset (Fin d)) :
    ∃ U V : Pair d, Good U h (side R S) ∧ Good V h (side R S) ∧
      ∀ ξ, joint U V ξ = joint P Q ξ / (2:ℝ)^S.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨P,Q,by unfold side; simpa using hP,by unfold side; simpa using hQ,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨U,V,hU,hV,he⟩ := ih
    have hu : side R (insert i S) = expand (side R S) i := by
      funext j
      by_cases hj : j = i
      · subst j; simp [expand,side,hi]
      simp [expand,side,hj]
    rw [hu]
    refine ⟨_,_,hU.attach hV hh i,hU.attach hV.flip hh i,fun ξ => ?_⟩
    rw [halve,he,Finset.card_insert_of_notMem hi,pow_succ,div_div]

theorem flatten (hh : 0 ≤ h) (hP : Good P h (fun _ => R)) (n : ℕ) :
    ∃ U V : Pair d, Good U h (fun _ => 2^n * R) ∧ Good V h (fun _ => 2^n * R) ∧
      ∀ ξ, joint U V ξ = joint P P ξ / ((2:ℝ)^n)^d := by
  induction n with
  | zero => exact ⟨P,P,by simpa using hP,by simpa using hP,by simp⟩
  | succ n ih =>
    obtain ⟨U,V,hU,hV,he⟩ := ih
    obtain ⟨A,B,hA,hB,he'⟩ := directions hh hU hV Finset.univ
    have hf : side (2^n*R) (Finset.univ : Finset (Fin d)) = fun _ => 2^(n+1)*R := by
      funext j
      simp only [side,Finset.mem_univ,ite_true,pow_succ]
      ring
    rw [hf] at hA hB
    refine ⟨_,_,hA,hB,fun ξ => ?_⟩
    rw [he',he,Finset.card_univ,Fintype.card_fin,pow_succ,mul_pow,div_div]

end Sharp

end TruthMines.FourierTransport
