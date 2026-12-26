module

public import TruthMines.Results.SetRendezvous.Layers

/-!
# A steering table with bounds after common continuations

The row indexed by `y` is obtained by steering the distinguished fiber
to `y`, then counting the remaining inputs by their destinations. The
same word can be appended to every row. This induces a constraint on
each column of the resulting table.
-/

@[expose] public section

open TruthMines.Core.Automata Finset

namespace TruthMines.Results.SetRendezvous.Column

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {s : ℕ} {w : List α} {x : Q}

def fiber (A : Automaton Q α) (w : List α) (x : Q) : Finset Q :=
  univ.filter fun q => A.eval q w = x

@[simp] lemma mem_fiber {q : Q} : q ∈ fiber A w x ↔ A.eval q w = x := by simp [fiber]

/-- Every row has `n-s` inputs. Its shifted masses are bounded by the
three layers of capacity at the shifted location of the distinguished fiber. -/
structure Table (A : Automaton Q α) (s : ℕ) where
  m : Q → Q → ℕ
  mass : ∀ y, (∑ z, m y z) + s = Fintype.card Q
  bound : ∀ (h : ℕ), h ≤ horizon (Fintype.card Q) → ∀ u : List α, u.length ≤ h →
    ∀ y z : Q, ∑ i ∈ fiber A u z, m y i ≤ room A s h (A.eval y u) z

/-- No increase by up to four units at the proposed rate. -/
def Stuck (A : Automaton Q α) (w : List α) (s : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ v : List α, v.length ≤ i * price (Fintype.card Q) s →
    ∀ p : Q, #(fiber A (w ++ v) p) < s + i

omit [DecidableEq Q] in
private lemma layer_one (i h : ℕ) {y z : Q} (hne : y ≠ z)
    (hslow : ¬ A.AreMergedWithin (time (Fintype.card Q) s h i) y z) :
    layer A s h i y z = 1 := ite_eq_left ⟨hne, hslow⟩

private lemma Stuck.row (hf : Stuck A w s) (hsync : A.IsSynchronizing)
    (hn : 300 ≤ Fintype.card Q) {b : List α} (hb : b.length ≤ Fintype.card Q)
    {y : Q} (hy : #(fiber A (w ++ b) y) = s) {h : ℕ} (hh : h ≤ horizon (Fintype.card Q))
    (u : List α) (hu : u.length ≤ h) (z : Q) :
    #((univ.filter fun q => A.eval q (w ++ b) ≠ y).filter
      fun q => A.eval (A.eval q (w ++ b)) u = z) ≤ room A s h (A.eval y u) z := by
  let R := (univ.filter fun q => A.eval q (w ++ b) ≠ y).filter
    fun q => A.eval (A.eval q (w ++ b)) u = z
  change R.card ≤ _
  obtain ⟨ht, ht'⟩ := ample s hn hh
  have cap (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) (v : List α)
      (hv : v.length ≤ time (Fintype.card Q) s h i)
      (he : A.eval (A.eval y u) v = A.eval z v) : R.card < i := by
    have hl := (ht.trans (Nat.le_mul_of_pos_left _ hi))
    unfold time at hv
    have hf' := hf i hi hi' (b ++ u ++ v)
      (by simp only [List.length_append]; omega) (A.eval z v)
    have hd : Disjoint (fiber A (w ++ b) y) R := by
      exact disjoint_left.mpr fun p hp hr => (mem_filter.mp (mem_filter.mp hr).1).2
        (mem_fiber.mp hp)
    have hsub : fiber A (w ++ b) y ∪ R ⊆ fiber A (w ++ (b ++ u ++ v)) (A.eval z v) := by
      intro q hq
      rw [mem_fiber, ← List.append_assoc, A.eval_append, ← List.append_assoc, A.eval_append]
      rcases mem_union.mp hq with hq | hq
      · rwa [mem_fiber.mp hq]
      rw [(mem_filter.mp hq).2]
    have hc := (card_le_card hsub).trans_lt hf'
    rw [card_union_of_disjoint hd, hy] at hc
    omega
  by_cases he : A.eval y u = z
  · have := cap 1 le_rfl (by decide) [] (Nat.zero_le _) he
    omega
  have hc : R.card < 4 := by
    obtain ⟨_, v, hv, heq⟩ := merged_all hsync ht' he
    exact cap 4 (by decide) le_rfl v hv heq
  have hhf (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ R.card) :
      layer A s h i (A.eval y u) z = 1 := by
    refine layer_one i h he ?_
    rintro ⟨_, v, hv, heq⟩
    exact (cap i hi (by omega) v hv heq).not_ge hi'
  unfold room upper
  by_cases h₁ : 1 ≤ R.card
  · rw [hhf 1 le_rfl h₁]
    by_cases h₂ : 2 ≤ R.card
    · rw [hhf 2 (by decide) h₂]
      by_cases h₃ : 3 ≤ R.card
      · rw [hhf 3 (by decide) h₃]
        omega
      omega
    omega
  omega

lemma Stuck.table (hf : Stuck A w s) (hsync : A.IsSynchronizing)
    (hsc : A.IsStronglyConnected) (hn : 300 ≤ Fintype.card Q)
    (hx : s ≤ #(fiber A w x)) : Nonempty (Table A s) := by
  choose b hb he using fun y => A.exists_word_le_pred_card hsc x y
  have hy (y : Q) : #(fiber A (w ++ b y) y) = s := by
    have htime := (ample s hn (show 0 ≤ horizon _ from Nat.zero_le _)).1
    have hf' := hf 1 le_rfl (by decide) (b y) (by have := hb y; omega) y
    have hs : fiber A w x ⊆ fiber A (w ++ b y) y := by
      intro q hq
      rw [mem_fiber, A.eval_append, mem_fiber.mp hq, he]
    have := hx.trans (card_le_card hs)
    omega
  let R := fun y => univ.filter fun q => A.eval q (w ++ b y) ≠ y
  refine ⟨⟨fun y z => #((R y).filter fun q => A.eval q (w ++ b y) = z), ?_, ?_⟩⟩
  · intro y
    rw [sum_card_fiberwise_eq_card_filter, ← hy y]
    have hc := card_filter_add_card_filter_not (s := univ) (fun q => A.eval q (w ++ b y) = y)
    simpa [R, fiber, Nat.add_comm] using hc
  · intro h hh u hu y z
    rw [sum_card_fiberwise_eq_card_filter]
    simpa only [mem_fiber] using hf.row hsync hn ((hb y).trans (Nat.sub_le _ _)) (hy y) hh u hu z

end TruthMines.Results.SetRendezvous.Column
