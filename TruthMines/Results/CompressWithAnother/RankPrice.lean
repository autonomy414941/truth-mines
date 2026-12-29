module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import TruthMines.Results.CompressWithAnother.Independent

/-!
# Comparing rank and length at a fixed price

Minimize the sum of the rank times the number of states and the length
times a positive integer price. Steering a prescribed state costs strictly
less than the number of states. Hence every vertex in a minimizing image
has fewer fast neighbors than the price. A greedy independent set in this
image can be grown and then tested against any second word.
-/

@[expose] public section

open TruthMines.Core.Automata Finset


open scoped Classical

namespace TruthMines.Results.CompressWithAnother

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {q : Q} {T j t : ℕ} {v : List α}

/-- A word minimizing the total cost at price `j` per letter. -/
def Priced (A : Automaton Q α) (j : ℕ) (v : List α) : Prop :=
  ∀ w : List α, #(A.image univ v) * Fintype.card Q + j * v.length ≤
    #(A.image univ w) * Fintype.card Q + j * w.length

lemma exists_priced (A : Automaton Q α) (j : ℕ) : ∃ v, Priced A j v := by
  classical
  let cost := fun w : List α => #(A.image univ w) * Fintype.card Q + j * w.length
  have hex : ∃ t, ∃ w, cost w = t := ⟨_, [], rfl⟩
  obtain ⟨v, hv⟩ := Nat.find_spec hex
  refine ⟨v, fun w => ?_⟩
  change cost v ≤ cost w
  rw [hv]
  exact Nat.find_min' hex ⟨w, rfl⟩

private lemma Priced.degree (hv : Priced A j v) (hj : 0 < j) (hT : Isolated A q T)
    (hsc : A.IsStronglyConnected) (ht : v.length + Fintype.card Q + t ≤ T)
    (x : Q) (hx : x ∈ A.image univ v) :
    #(bipartiteAbove (A.AreMergedWithin t) (A.image univ v) x) < j := by
  obtain ⟨a, ha, hcut⟩ := hT.omissions hsc v ht x hx
  have hn := Fintype.card_pos_iff.mpr (show Nonempty Q from ⟨q⟩)
  have hc := hv (a ++ v)
  rw [List.length_append, mul_add] at hc
  have hd := Nat.mul_le_mul_right (Fintype.card Q) hcut
  rw [add_mul] at hd
  have hprice := Nat.mul_lt_mul_of_pos_left (show a.length < Fintype.card Q by omega) hj
  exact Nat.lt_of_mul_lt_mul_right (by omega : _ * Fintype.card Q < j * Fintype.card Q)

private lemma independent_fraction (A : Automaton Q α) (R : Finset Q)
    (hd : ∀ x ∈ R, #(bipartiteAbove (A.AreMergedWithin t) R x) < j) :
    ∃ S : Finset Q, S ⊆ R ∧ A.IsMergeIndependent t S ∧ R.card ≤ j*S.card := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases h : R.Nonempty
    · obtain ⟨x, hx⟩ := h
      let B := insert x (bipartiteAbove (A.AreMergedWithin t) R x)
      let U := R \ B
      have hxb : x ∈ B := mem_insert_self _ _
      have hsub : U ⊆ R := sdiff_subset
      have hno : x ∉ U := fun h => (mem_sdiff.mp h).2 hxb
      obtain ⟨S, hsu, hi, hc⟩ := ih U ⟨hsub, fun h => hno (h hx)⟩ (by
        intro y hy
        refine lt_of_le_of_lt (card_le_card ?_) (hd y (hsub hy))
        intro z hz
        exact (mem_bipartiteAbove _).mpr ⟨hsub ((mem_bipartiteAbove _).mp hz).1, ((mem_bipartiteAbove _).mp hz).2⟩)
      have hxs : x ∉ S := fun hs => hno (hsu hs)
      have hsep (y : Q) (hy : y ∈ S) : ¬ A.AreMergedWithin t x y := by
        intro he
        exact (mem_sdiff.mp (hsu hy)).2
          (mem_insert_of_mem ((mem_bipartiteAbove _).mpr ⟨hsub (hsu hy), he⟩))
      refine ⟨insert x S, insert_subset hx (hsu.trans hsub), ?_, ?_⟩
      · intro y hy z hz he
        have hem := A.mem_mergeNeighbors.mp he
        rcases mem_insert.mp hy with rfl | hyS
        · rcases mem_insert.mp hz with rfl | hz
          · exact hem.1 rfl
          exact hsep z hz hem
        rcases mem_insert.mp hz with rfl | hz
        · exact hsep y hyS (A.areMergedWithin_symm hem)
        exact hi y hyS z hz he
      · rw [card_insert_of_notMem hxs, mul_add, mul_one]
        have hb : B.card ≤ j := (card_insert_le _ _).trans (hd x hx)
        have hbr : B ⊆ R := insert_subset hx (fun y hy => ((mem_bipartiteAbove _).mp hy).1)
        have he : U.card = R.card - B.card := card_sdiff_of_subset hbr
        omega
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅, Subset.rfl, fun _ hx => (notMem_empty _ hx).elim, by simp⟩

/-- Either there is too little time left to compare the words, or the
rank of the minimizing word enters the bound with a positive coefficient. -/
lemma Priced.compare (hv : Priced A j v) (hj : 0 < j) (hT : Isolated A q T)
    (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    (hn : 2 ≤ Fintype.card Q) (w : List α) :
    T+1 ≤ v.length + w.length + Fintype.card Q ∨
    j*(T+1) + #(A.image univ v)*Fintype.card Q ≤
      j*(v.length + w.length + #(A.image univ w)*Fintype.card Q + 2*Fintype.card Q) := by
  by_cases ht : v.length + Fintype.card Q + w.length ≤ T
  · right
    let t := T - (v.length + Fintype.card Q)
    have hlen : v.length + Fintype.card Q + t = T := by unfold t; omega
    obtain ⟨S, _, hi, hc⟩ := independent_fraction A (A.image univ v)
      (hv.degree hj hT hsc hlen.le)
    have hr := hT.rank_bound_from hsync hn (by omega) hi w (by omega)
    rw [add_mul, one_mul] at hr
    linarith only [Nat.mul_le_mul_left j hr, Nat.mul_le_mul_right (Fintype.card Q) hc,
      congrArg (j * ·) hlen]
  · left
    omega

end TruthMines.Results.CompressWithAnother
