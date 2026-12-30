module

public import TruthMines.Results.DyadicFractions.Reflection

/-!
# Balance on every slice of the tensor

The nonzero entries after a digit change have signed weights on
both sides of zero, with the bits in all unaffected slots fixed.
If the weights on a slice lie in an interval of length at most one,
the two triangular changes of coordinates must fix that slice.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

variable {A : J → Prop} {x : Fin 2} {t : K} {v : Bits J → K} {r : J → ℝ} {b : Bits J}

theorem reflected (ht : Ordinary t) (hv : Parity v) (r : J → ℝ)
    (hb : (act A (raise x (tilt x t)) *ᵥ act A (shock t) *ᵥ v) b ≠ 0) :
    ∃ c, Agree A b c ∧ (act A (raise x (tilt x t)) *ᵥ act A (shock t) *ᵥ v) c ≠ 0 ∧
      cost A r x c = -cost A r x b := by
  obtain ⟨e,he,h⟩ := hv.reflects A x t
  have hn := mul_ne_zero he hb
  have h' := congrFun h b
  rw [Pi.smul_apply,smul_eq_mul] at h'
  rw [← h'] at hn
  obtain ⟨c,hc,hn⟩ := source hn
  exact ⟨c,(reverse_cost ht hc r).1,hn,(reverse_cost ht hc r).2⟩

theorem before_raise {s : K} (hr : ∀ j, 1 ≤ r j)
    (h : (act A (raise x s) *ᵥ v) b ≠ 0) :
    ∃ c, Agree A b c ∧ v c ≠ 0 ∧ cost A r x c ≤ cost A r x b := by
  obtain ⟨c,hc,hn⟩ := source h
  refine ⟨c,agree_of_entry hc,hn,?_⟩
  rcases eq_or_ne b c with rfl | hne
  · exact le_rfl
  · linarith [cost_rise hc hne hr]

theorem balance (ht : Ordinary t) (hv : Parity v) (hr : ∀ j, 1 ≤ r j)
    (A : J → Prop) (x : Fin 2) (hb : v b ≠ 0) :
    ∃ c, Agree A b c ∧ (act A (shock t) *ᵥ v) c ≠ 0 ∧ cost A r x c ≤ 0 := by
  let s := tilt x t
  have he : act A (shock (-t)) *ᵥ act A (raise x (-s)) *ᵥ
      act A (raise x s) *ᵥ act A (shock t) *ᵥ v = v := by
    rw [mulVec_mulVec _ (act A (raise x (-s))),← act_mul,← raise_add,neg_add_cancel,raise_zero,
      act_one,one_mulVec,mulVec_mulVec,← act_mul,shock_cancel,act_one,one_mulVec]
  rw [← he] at hb
  obtain ⟨a,ha,ha'⟩ := source hb
  obtain ⟨d,hd,hd'⟩ := source ha'
  have had := (agree_of_entry ha).trans (agree_of_entry hd)
  by_cases h : cost A r x d ≤ 0
  · obtain ⟨c,hc,hc',hcost⟩ := before_raise hr hd'
    exact ⟨c,had.trans hc,hc',hcost.trans h⟩
  · obtain ⟨u,hu,hu',he'⟩ := reflected ht hv r hd'
    obtain ⟨c,hc,hc',hcost⟩ := before_raise hr hu'
    exact ⟨c,had.trans (hu.trans hc),hc',by linarith⟩

theorem fixed_of_bound (ht : Ordinary t) (hv : Parity v) (hr : ∀ j, 1 ≤ r j)
    (h : ∀ b, (act A (shock t) *ᵥ v) b ≠ 0 → |cost A r x b| < 1) :
    act A (raise x (tilt x t)) *ᵥ act A (shock t) *ᵥ v = act A (shock t) *ᵥ v := by
  let w := act A (shock t) *ᵥ v
  let M := act A (raise x (tilt x t))
  have small (b) (hb : (M *ᵥ w) b ≠ 0) : cost A r x b < 1 := by
    obtain ⟨c,_,hc,hc'⟩ := reflected ht hv r hb
    obtain ⟨d,_,hd,hle⟩ := before_raise hr hc
    linarith [(abs_lt.mp (h d hd)).1]
  funext b
  change (M *ᵥ w) b = w b
  by_cases hb : cost A r x b < 1
  · change ∑ c, M b c * w c = w b
    rw [sum_eq_single b]
    · rw [show M b b = 1 from raise_self ..,one_mul]
    · intro c _ hne
      by_contra hn
      obtain ⟨hc,hw⟩ := mul_ne_zero_iff.mp hn
      linarith [cost_rise hc (Ne.symm hne) hr,(abs_lt.mp (h c hw)).1]
    · simp
  · have hm : (M *ᵥ w) b = 0 := by_contra fun hn => hb (small _ hn)
    rw [hm]
    exact (by_contra fun hn => hb (abs_lt.mp (h b hn)).2 : w b = 0).symm

end TruthMines.DyadicFractions
