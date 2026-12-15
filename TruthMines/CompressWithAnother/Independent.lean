import TruthMines.TripleRendezvous.ReachablePairs

/-!
# Growing independent sets by avoiding a distinguished state

Suppose no word through time `T` can merge the prescribed state `q` with
a different state. In every merge graph through time `T` we can add `q`
to any independent set. After doing so, we use Szykuła's avoidance lemma
to free the place of `q` again, spending at most `n-1` units of time.
This gives a lower bound on the rank of *every* short word.
-/

open TruthMines.CernyCubicResetBound TruthMines.TripleRendezvous Finset

namespace TruthMines.CompressWithAnother

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {q : Q} {T t : ℕ} {S : Finset Q}

/-- No word of length at most `T` merges `q` with any other state. -/
def Isolated (A : Automaton Q α) (q : Q) (T : ℕ) : Prop :=
  ∀ y, ¬ A.AreMergedWithin T q y

private lemma shift {w : List α} (hs : A.IsMergeIndependent T S)
    (ht : w.length + t ≤ T) :
    #(A.image S w) = S.card ∧ A.IsMergeIndependent t (A.image S w) := by
  constructor
  · apply card_image_of_injOn
    intro x hx y hy he
    by_contra hne
    exact hs x hx y hy ((A.mem_mergeNeighbors).mpr ⟨hne, w, by omega, he⟩)
  · intro x hx y hy he
    obtain ⟨a, ha, rfl⟩ := A.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := A.mem_image.mp hy
    obtain ⟨hne, u, hu, he⟩ := A.mem_mergeNeighbors.mp he
    exact hs a ha b hb ((A.mem_mergeNeighbors).mpr ⟨fun h => hne (by rw [h]),
      w ++ u, by rw [List.length_append]; omega, by simpa using he⟩)

private lemma Isolated.insert_state (h : Isolated A q T) (ht : t ≤ T)
    (hs : A.IsMergeIndependent t S) : A.IsMergeIndependent t (insert q S) := by
  intro x hx y hy he
  rcases mem_insert.mp hx with rfl | hx
  · exact h _ (A.areMergedWithin_mono ht (A.mem_mergeNeighbors.mp he))
  rcases mem_insert.mp hy with rfl | hy
  · exact h _ (A.areMergedWithin_mono ht (A.areMergedWithin_symm (A.mem_mergeNeighbors.mp he)))
  exact hs x hx y hy he

private lemma Isolated.grow (h : Isolated A q T) (hsync : A.IsSynchronizing)
    (hn : 2 ≤ Fintype.card Q) (k : ℕ) (ht : t + k * (Fintype.card Q - 1) ≤ T) :
    ∃ S : Finset Q, S.card = k + 2 ∧ q ∈ S ∧ A.IsMergeIndependent t S := by
  induction k generalizing t with
  | zero =>
    obtain ⟨p, _, hp⟩ := exists_mem_ne (show 1 < #(univ : Finset Q) by simpa) q
    refine ⟨insert q {p}, card_pair hp.symm, mem_insert_self _ _, h.insert_state (by omega) ?_⟩
    intro x hx y hy
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
    exact A.not_mem_mergeNeighbors_self t p
  | succ k ih =>
    rw [Nat.succ_mul] at ht
    obtain ⟨S, hcard, hq, hs⟩ := ih (t := t + (Fintype.card Q - 1)) (by omega)
    have hsub : ({q} : Finset Q) ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hq,
        fun he => by rw [← he, card_singleton] at hcard; omega⟩
    obtain ⟨w, hw, ho⟩ := A.exists_avoiding_or_compressing_word hsync
      (singleton_nonempty _) hsub
    rw [card_singleton] at hw
    obtain ⟨hc, hi⟩ := shift (t := t) (w := w) hs (by omega)
    have hmiss : q ∉ A.image S w :=
      fun hm => ho.elim (fun hno => hno (singleton_subset_iff.mpr hm)) (by omega)
    exact ⟨_, by rw [card_insert_of_notMem hmiss, hc, hcard],
      mem_insert_self _ _, h.insert_state (by omega) hi⟩

/-- A word of rank `m` leaves at most `(m-1)(n-1)` more steps to a collision
involving `q`. This estimate does not need strong connectivity. -/
lemma Isolated.rank_bound (h : Isolated A q T) (hsync : A.IsSynchronizing)
    (hn : 2 ≤ Fintype.card Q) (v : List α) :
    T < v.length + (#(A.image univ v) - 1) * (Fintype.card Q - 1) := by
  by_contra! hle
  obtain ⟨S, hc, _, hs⟩ := h.grow hsync hn _ hle
  have he := (shift (t := 0) (w := v) hs (by omega)).1
  have hsub : A.image S v ⊆ A.image univ v := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := A.mem_image.mp hx
    exact A.mem_image.mpr ⟨a, mem_univ _, rfl⟩
  have := card_le_card hsub
  omega

/-- For every size, balancing rank against degree transport gives the explicit
bound `3 μ(q) ≤ n(n+1)`. -/
lemma Isolated.finite_bound (h : Isolated A q T) (hsync : A.IsSynchronizing)
    (hsc : A.IsStronglyConnected) (hn : 2 ≤ Fintype.card Q) :
    3 * (T+1) ≤ Fintype.card Q * (Fintype.card Q + 1) := by
  let : Nonempty Q := ⟨q⟩
  let n := Fintype.card Q
  let t := T - (n-1)
  let c := A.maxCorankAtLength (n-1)
  let U := (univ : Finset Q).erase q
  obtain ⟨v, hv, _, hc⟩ := A.exists_word_maxCorankAtLength hsync (n-1)
  change #(A.image univ v) + c = n at hc
  change 2 ≤ n at hn
  have hrank := h.rank_bound hsync hn v
  change T < v.length + (#(A.image univ v) - 1) * (n - 1) at hrank
  have hp := (A.image_nonempty (show (univ : Finset Q).Nonempty from ⟨q, mem_univ q⟩) v).card_pos
  have hhigh : T+1+c*(n-1) ≤ n*(n-1) := by
    have he := Nat.mul_le_mul_right (n-1)
      (show 1 + (#(A.image univ v)-1) + c ≤ n by omega)
    rw [add_mul, add_mul, one_mul] at he
    omega
  have hlow : 2*T ≤ (n-1)*c + 2*(n-1) := by
    by_cases hT : n-1 ≤ T
    · have hlen : t + (n-1) = T := Nat.sub_add_cancel hT
      have hzero : A.mergeDeg T q = 0 := by
        apply card_eq_zero.mpr
        exact eq_empty_iff_forall_notMem.mpr fun x hx => h _ (A.mem_mergeNeighbors.mp hx)
      have hd := A.maxMergeDeg_le_shortCorank_add_minMergeDeg hsc t
      change A.maxMergeDeg t ≤ c + A.minMergeDeg (t + (n-1)) at hd
      rw [hlen] at hd
      have hmax : A.maxMergeDeg t ≤ c := by
        have := A.minMergeDeg_le_mergeDeg T q
        omega
      obtain ⟨p, hp', hpq⟩ := exists_mem_ne
        (show 1 < #(univ : Finset Q) by rw [card_univ]; exact hn) q
      have hlo := reachable_lower (t := t) hsync (mem_univ q) hp' hpq.symm
        (fun he => h p (A.areMergedWithin_mono (by omega) he))
      have hsub : edges (Reachable A univ t) univ univ ⊆ edges (A.AreMergedWithin t) U univ := by
        rintro ⟨x, y⟩ he
        obtain ⟨hx, hy, he, _⟩ := mem_edges.mp he
        have hne : x ≠ q := by
          rintro rfl
          exact h _ (A.areMergedWithin_mono (by omega) he)
        exact mem_edges.mpr ⟨mem_erase.mpr ⟨hne, hx⟩, hy, he⟩
      have he := (hlo.trans (card_le_card hsub)).trans
        (count_le_of_degree (e := c) fun x _ => (A.mergeDeg_le_maxMergeDeg t x).trans hmax)
      have hU : U.card = n-1 := by simp [U, n]
      rw [hU] at he
      omega
    · omega
  change 3 * (T+1) ≤ n * (n+1)
  rw [mul_comm _ c] at hlow
  have he : n * (n+1) = n * (n-1) + 2 * n := by
    rw [show n + 1 = n - 1 + 2 by omega, mul_add, mul_comm n 2]
  omega

end TruthMines.CompressWithAnother
