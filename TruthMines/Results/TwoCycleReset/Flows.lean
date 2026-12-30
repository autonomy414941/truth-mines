module

public import TruthMines.Results.TwoCycleReset.Rotations

/-!
# Choosing two short words

For each word u of length at most n, record the numbers of points
that cross from one cycle to the other after u and n copies of the
distinguished letter. We only need a pair of linearly independent
flow vectors. If they all lie on one line, just ensure both entries
of the sum are positive.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

open TruthMines.Core.Automata.LetterCycles

namespace TruthMines.Results.TwoCycleReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {c : α} {X Y : Finset Q} {N M : ℕ} {u v : List α}

structure Balance (A : Automaton Q α) (c : α) (X Y : Finset Q)
    (N M : ℕ) (u v : List α) : Prop where
  short : u.length ≤ Fintype.card Q
  short' : v.length ≤ Fintype.card Q
  npos : 0 < N
  mpos : 0 < M
  backward : N = flow A c Y X u + flow A c Y X v
  forward : M = flow A c X Y u + flow A c X Y v
  detect : N * flow A c X Y u = M * flow A c Y X u →
    ∀ w : List α, w.length ≤ Fintype.card Q →
      N * flow A c X Y w = M * flow A c Y X w

lemma Balance.bound (B : Balance A c X Y N M u v) : M ≤ 2 * Fintype.card Q := by
  rw [B.forward,two_mul]
  exact Nat.add_le_add (card_le_univ _) (card_le_univ _)

private lemma crossing (P : Pair A c X Y) (hc : A.IsStronglyConnected) :
    ∃ w : List α, w.length ≤ Fintype.card Q ∧ 0 < flow A c X Y w := by
  obtain ⟨x,hx⟩ := P.left.nonempty
  obtain ⟨y,hy⟩ := P.right.nonempty
  obtain ⟨w,hw,he⟩ := A.exists_word_le_pred_card hc x y
  refine ⟨w,hw.trans (Nat.pred_le _),card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩⟩⟩
  unfold land
  rw [he]
  exact P.right.turn_mem hy _

theorem Pair.balance (P : Pair A c X Y) (hc : A.IsStronglyConnected) :
    ∃ N M u v, Balance A c X Y N M u v := by
  let m := flow A c X Y
  let n := flow A c Y X
  by_cases h : ∀ w z : List α, w.length ≤ Fintype.card Q → z.length ≤ Fintype.card Q →
      n w * m z = m w * n z
  · obtain ⟨u,hu,hmu⟩ := crossing P hc
    obtain ⟨v,hv,hnv⟩ := crossing P.flip hc
    refine ⟨n u + n v,m u + m v,u,v,hu,hv, by change 0 < n v at hnv; omega,
      by change 0 < m u at hmu; omega,rfl,rfl,?_⟩
    intro _ w hw
    change (n u+n v)*m w = (m u+m v)*n w
    rw [add_mul,add_mul,h u w hu hw,h v w hv hw]
  push Not at h
  obtain ⟨u,v,hu,hv,he⟩ := h
  have hn : 0 < n u + n v := by
    by_contra! h
    exact he (by simp [show n u=0 by omega,show n v=0 by omega])
  have hm : 0 < m u + m v := by
    by_contra! h
    exact he (by simp [show m u=0 by omega,show m v=0 by omega])
  refine ⟨n u+n v,m u+m v,u,v,hu,hv,hn,hm,rfl,rfl,fun hh => ?_⟩
  change (n u+n v)*m u = (m u+m v)*n u at hh
  exact False.elim (he (by linarith only [hh]))

end TruthMines.Results.TwoCycleReset
