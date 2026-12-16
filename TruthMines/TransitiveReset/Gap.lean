import TruthMines.TransitiveReset.Iteration

/-!
# A gap in the orbit sizes of subsets

There are at most 2^r subsets of an r-set. Choose two successive
cutoffs with no orbit size in between. The second cutoff covers
both the cost of all eliminations and the orbit of the union of
two overlapping subsets below the first cutoff.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.TransitiveReset

def step (r K B D a : ℕ) := a + (a*r)^2 + finalSize K B D (B*a) K

def limit (r K B D : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => step r K B D (limit r K B D i)

lemma le_step (r K B D a : ℕ) : a ≤ step r K B D a := by
  unfold step
  omega

lemma limit_mono (r K B D : ℕ) {i j : ℕ} (h : i ≤ j) :
    limit r K B D i ≤ limit r K B D j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (le_step ..)

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {F : Finset Q} {r K B D a : ℕ}

theorem gap (A : Automaton Q α) (F : Finset Q) (r K B D : ℕ) (hK : 2^#F ≤ K) :
    ∃ a : ℕ, 0 < a ∧ step r K B D a ≤ limit r K B D (K+1) ∧
      ∀ I ⊆ F, #(orbit A I) ≤ Fintype.card Q * step r K B D a →
        #(orbit A I) ≤ Fintype.card Q * a := by
  let S := fun i => F.powerset.filter fun I =>
    #(orbit A I) ≤ Fintype.card Q * limit r K B D i
  have hm (i) : S i ⊆ S (i+1) := by
    intro I hI
    obtain ⟨hI,hh⟩ := mem_filter.mp hI
    exact mem_filter.mpr ⟨hI,hh.trans (Nat.mul_le_mul_left _ (le_step ..))⟩
  have he : ∃ i ≤ K, S (i+1) ⊆ S i := by
    by_contra! h
    have hl (i) (hi : i ≤ K+1) : i ≤ #(S i) := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        exact (ih (by omega)).trans_lt (card_lt_card ⟨hm _,h i (by omega)⟩)
    have hu : #(S (K+1)) ≤ 2^#F := by
      rw [← card_powerset]
      exact card_le_card (filter_subset ..)
    exact (Nat.not_succ_le_self K) ((hl _ le_rfl).trans (hu.trans hK))
  obtain ⟨i,hi,he⟩ := he
  refine ⟨limit r K B D i,limit_mono r K B D (Nat.zero_le i),
    limit_mono r K B D (Nat.succ_le_succ hi),?_⟩
  intro I hI h
  exact (mem_filter.mp (he (mem_filter.mpr ⟨mem_powerset.mpr hI,h⟩))).2

/-- At the chosen gap, small sets of labels with a shared point
can be treated as one term. -/
lemma Permutes.union_small [Nonempty Q] (G : Permutes A) (hc : A.IsStronglyConnected)
    (hr : #F ≤ r)
    (hg : ∀ I ⊆ F, #(orbit A I) ≤ Fintype.card Q * step r K B D a →
      #(orbit A I) ≤ Fintype.card Q * a)
    {I J : Finset Q} (hi : I ⊆ F) (hj : J ⊆ F) (he : (I ∩ J).Nonempty)
    (hu : #(orbit A I) ≤ Fintype.card Q*a) (hv : #(orbit A J) ≤ Fintype.card Q*a) :
    #(orbit A (I ∪ J)) ≤ Fintype.card Q*a := by
  apply hg _ (union_subset hi hj)
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Q))
  refine (G.overlap hc he).trans ?_
  have hi' := (card_le_card hi).trans hr
  have hj' := (card_le_card hj).trans hr
  have hw : (a*r)^2 ≤ step r K B D a := by unfold step; omega
  calc
    _ ≤ (Fintype.card Q*a) * (r * (Fintype.card Q*a*r)) := by gcongr
    _ = Fintype.card Q * (Fintype.card Q * (a*r)^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw)

end TruthMines.TransitiveReset
