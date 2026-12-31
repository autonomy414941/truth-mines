module

public import TruthMines.Results.TuranSlice.Pairs

@[expose] public section

noncomputable section

namespace TruthMines.Results.TuranSlice

open SimpleGraph Finset
open scoped Classical

variable {V I : Type} {S T : Finset V} {G : SimpleGraph V} {r : ℕ}

/-- Discrete convexity with the two successive zeros a, a+1. -/
lemma balance (a n : ℕ) : (2*a+1)*n ≤ n*n + a*(a+1) := by
  rcases le_or_gt n a with h | h
  · have ge := Nat.mul_le_mul_left (a - n) h
    have eq : (a - n) * a + n * a = a * a := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h]
    have eq' : (a - n) * n + n * n = a * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h]
    nlinarith
  · have e : a + 1 ≤ n := h
    have ge := Nat.mul_le_mul_left (n - a) e
    have eq : (n - a) * (a + 1) + a * (a + 1) = n * (a + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have eq' : (n - a) * n + a * n = n * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    nlinarith

lemma inside_split [DecidableEq V] (G : SimpleGraph V) (f : V → I)
    (dis : Disjoint S T) :
    inside G (S ∪ T) f = inside G S f +
      2 * mass (fun v w => f v = f w ∧ G.Adj v w) S T + inside G T f :=
  mass_split _ (fun _ _ h => ⟨h.1.symm, h.2.symm⟩) dis

lemma merge_part [DecidableEq V] (G : SimpleGraph V) (g : V → ℕ) (r : ℕ)
    (dis : Disjoint S T) (small : ∀ v ∈ T, g v < r) :
    inside G (S ∪ T) (fun v => if v ∈ S then r else g v) =
      mass G.Adj S S + inside G T g := by
  let f := fun v => if v ∈ S then r else g v
  have away : ∀ v ∈ T, v ∉ S := fun _ h => disjoint_left.mp dis.symm h
  have first : inside G S f = mass G.Adj S S := by
    apply mass_congr
    intro u hu v hv
    simp [f, hu, hv]
  have last : inside G T f = inside G T g := by
    apply mass_congr
    intro u hu v hv
    simp [f, away _ hu, away _ hv]
  have middle : mass (fun v w => f v = f w ∧ G.Adj v w) S T = 0 := by
    rw [count_rows]
    apply sum_eq_zero
    intro u hu
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hti, eq, _⟩ := mem_filter.mp hv
    have le := small _ hti
    change f u = f v at eq
    simp [f, hu, away _ hti, le.ne'] at eq
  change inside G (S ∪ T) f = _
  rw [inside_split _ _ dis, first, middle, last, mul_zero, add_zero]

lemma pivot_ineq [DecidableEq V] (G : SimpleGraph V) (dis : Disjoint S T)
    (maximal : ∀ v ∈ S, ((S ∪ T).filter (G.Adj v)).card ≤ T.card) :
    mass G.Adj S S ≤ absent G S T := by
  have le : mass G.Adj S S + mass G.Adj S T ≤ S.card * T.card := by
    unfold mass
    rw [← sum_add_distrib, ← sum_const_nat (s := S) (f := fun _ => T.card) (fun _ _ => rfl)]
    apply sum_le_sum
    intro v hv
    rw [← row_split _ dis]
    exact maximal _ hv
  have eq := split_cost G S T
  omega

lemma good_step (h : Good G S (r + 1)) {x : V} (hx : x ∈ S) :
    Good G (S.filter (G.Adj x)) r := by
  intro T sub c
  have hne : x ∉ T := fun e => (mem_filter.mp (sub e)).2.ne rfl
  have i : G.IsClique (↑(insert x T) : Set V) := by
    rw [coe_insert]
    exact c.insert fun y hy _ => (mem_filter.mp (sub hy)).2
  have hi := h _ (insert_subset hx (sub.trans (filter_subset _ _))) i
  rw [card_insert_of_notMem hne] at hi
  omega

/-- Füredi's greedy partition in closed-complement normalization. The
integer a is arbitrary here, including at recursive calls. -/
lemma greedy (a : ℕ) (h : Good G S r) :
    ∃ f : V → ℕ, (∀ v ∈ S, f v < r) ∧
      (2 * a + 1) * S.card + inside G S f ≤ absent G S S + r * (a * (a + 1)) := by
  induction r generalizing S with
  | zero =>
    have eq : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have bound := h {v} (singleton_subset_iff.mpr hv) (by simp)
      simp at bound
    subst S
    exact ⟨fun _ => 0, by simp, by simp [inside, mass]⟩
  | succ r ih =>
    rcases S.eq_empty_or_nonempty with emp|nonemp
    · subst S
      exact ⟨fun _ => 0, by simp, by simp [inside, mass]⟩
    obtain ⟨p, hp, top⟩ := S.exists_max_image (fun u => (S.filter (G.Adj u)).card) nonemp
    let T := S.filter (G.Adj p)
    let U := S \ T
    have sub : T ⊆ S := filter_subset _ _
    have union : U ∪ T = S := sdiff_union_of_subset sub
    have dis : Disjoint U T := sdiff_disjoint
    have sub' : U ⊆ S := sdiff_subset
    obtain ⟨g, hg, bound⟩ := ih (good_step h hp)
    change (2 * a + 1) * T.card + inside G T g ≤ absent G T T + r * (a * (a + 1)) at bound
    have le := pivot_ineq G dis (fun v hv => by rw [union]; exact top v (sub' hv))
    refine ⟨fun v => if v ∈ U then r else g v, ?_, ?_⟩
    · intro v hv
      dsimp only
      split
      · exact Nat.lt_succ_self r
      next no =>
        have ht : v ∈ T := (mem_union.mp (union.symm ▸ hv : v ∈ U ∪ T)).resolve_left no
        exact Nat.lt_succ_of_lt (hg v ht)
    · rw [← union, merge_part G g r dis hg, absent_split G dis, card_union_of_disjoint dis]
      nlinarith [split_cost G U U, balance a U.card]

lemma partition [Fintype V] {a t : ℕ} (layer : Layer G r a t)
    (free : G.CliqueFree (r + 1)) : ∃ f : V → Fin r, inside G univ f ≤ 2 * t := by
  obtain ⟨g, hg, le⟩ := greedy a (good_iff.mpr free)
  let f := fun v => (⟨g v, hg v (mem_univ v)⟩ : Fin r)
  have eq : inside G univ f = inside G univ g := by
    apply mass_congr
    intro u _ v _
    simp only [f, Fin.mk.injEq]
  refine ⟨f, ?_⟩
  rw [eq]
  rw [card_univ] at le
  unfold Layer at layer
  omega

end TruthMines.Results.TuranSlice
