module

public import TruthMines.Results.RationalTwists.Shared
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.RationalJacobianBound

/-!
# An algebraic constraint on repetitions

Use the joint radical bound on the two cover values. The one-unit
saving in the coefficient of the logarithmic height leaves only a
bounded set outside one proper algebraic locus. There is no bound
on the extraction factors in this argument.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open TruthMines.Core.NumberTheory Vojta.Unbounded Vojta.Unbounded.LinearForms

variable {F : ℤ[X]} (f : Pullback F) {n : ℕ}

theorem dependence (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1) (h6 : 6 ≤ n) :
    ∃ P : MvPolynomial Bool ℚ, P ≠ 0 ∧ ∃ L : ℝ, ∀ p q : Point,
      regular f p → regular f q → linked F n p q → L < ht p →
      MvPolynomial.aeval (coverValue f ∘ duo p q) P = 0 := by
  let m := (f.P.natDegree : ℝ)
  let η := 1 / (2*m)
  have hm : 1 ≤ m := by unfold m; exact_mod_cast (show 1 ≤ f.P.natDegree from f.positive)
  have hm' := zero_lt_one.trans_le hm
  have he : 0 < η := by unfold η; positivity
  have he' : 0 ≤ 1-η := sub_nonneg.mpr (by unfold η; rw [div_le_iff₀ (by positivity)]; linarith)
  have hi : (1-η)*m = m-1/2 := by unfold η; field_simp
  obtain ⟨P,hP,h⟩ := jointRadicalBound Bool η he
  obtain ⟨C,hC⟩ := h 1 zero_lt_one
  obtain ⟨B,hB⟩ := joint_saving f hn hu h6
  obtain ⟨A,hA⟩ := log_lower f
  refine ⟨P,hP,exp (2 * (B + C * cost 1 ℚ + (1-η)*(2*A))),?_⟩
  intro p q hp hq hs hl
  by_contra hz
  have hg (i : Bool) : regular f (duo p q i) := by cases i; exact hq; exact hp
  have hh (i : Bool) := coverValue_good f (hg i)
  have hj := hC ℚ (coverValue f ∘ duo p q) hz (fun i => (hh i).1) (fun i => (hh i).2)
  rw [Fintype.sum_bool] at hj
  change (1-η)*(Arith.height (coverValue f p)+Arith.height (coverValue f q)) ≤ _ at hj
  have hu' := hj.trans (add_le_add_left (hB p q hp hq hs) _)
  have hv : (1-η)*m*(log (ht p)+log (ht q)) ≤
      (1-η)*(Arith.height (coverValue f p)+Arith.height (coverValue f q)) +
        (1-η)*(2*A) := by
    rw [mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ he'
    unfold m
    linarith only [hA p hp,hA q hq]
  rw [hi] at hv
  have hh' := log_lt_log (exp_pos _) hl
  rw [log_exp] at hh'
  unfold m at hv
  linarith only [hu',hv,hh',log_nonneg (ht_one hq.1)]

end RationalTwists
