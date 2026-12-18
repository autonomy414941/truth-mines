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

private lemma independent_fits {w : List α} (hs : A.IsMergeIndependent t S)
    (hw : w.length ≤ t) : S.card ≤ #(A.image univ w) := by
  have he := (shift (t := 0) (w := w) hs (by omega)).1
  exact he.ge.trans (card_le_card (A.image_subset_image (subset_univ _) w))

private lemma Isolated.insert_state (h : Isolated A q T) (ht : t ≤ T)
    (hs : A.IsMergeIndependent t S) : A.IsMergeIndependent t (insert q S) := by
  intro x hx y hy he
  rcases mem_insert.mp hx with rfl | hx
  · exact h _ (A.areMergedWithin_mono ht (A.mem_mergeNeighbors.mp he))
  rcases mem_insert.mp hy with rfl | hy
  · exact h _ (A.areMergedWithin_mono ht (A.areMergedWithin_symm (A.mem_mergeNeighbors.mp he)))
  exact hs x hx y hy he

/-- The starting set can be any independent set with at least two
vertices containing the prescribed state. -/
private lemma Isolated.grow_from (h : Isolated A q T) (hsync : A.IsSynchronizing)
    (ht : t ≤ T) {S : Finset Q} (hs : A.IsMergeIndependent t S)
    (hq : q ∈ S) (hc : 2 ≤ S.card) (k u : ℕ)
    (hu : u + k * (Fintype.card Q - 1) ≤ t) :
    ∃ R : Finset Q, R.card = k + S.card ∧ q ∈ R ∧ A.IsMergeIndependent u R := by
  induction k generalizing u with
  | zero =>
    exact ⟨S, (Nat.zero_add _).symm, hq, A.isMergeIndependent_mono (by omega) hs⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hu
    obtain ⟨R, hcard, hqR, hi⟩ := ih (u + (Fintype.card Q - 1)) (by omega)
    have hsub : ({q} : Finset Q) ⊂ R :=
      Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hqR,
        fun he => by rw [← he, card_singleton] at hcard; omega⟩
    obtain ⟨w, hw, ho⟩ := A.exists_avoiding_or_compressing_word hsync
      (singleton_nonempty _) hsub
    rw [card_singleton] at hw
    obtain ⟨he, hw'⟩ := shift (t := u) (w := w) hi (by omega)
    have hmiss : q ∉ A.image R w :=
      fun hm => ho.elim (fun hno => hno (singleton_subset_iff.mpr hm)) (by omega)
    exact ⟨_, by rw [card_insert_of_notMem hmiss, he]; omega,
      mem_insert_self _ _, h.insert_state (by omega) hw'⟩

private lemma Isolated.grow (h : Isolated A q T) (hsync : A.IsSynchronizing)
    (hn : 2 ≤ Fintype.card Q) (k : ℕ) (ht : t + k * (Fintype.card Q - 1) ≤ T) :
    ∃ S : Finset Q, S.card = k + 2 ∧ q ∈ S ∧ A.IsMergeIndependent t S := by
  obtain ⟨p, _, hp⟩ := exists_mem_ne (show 1 < #(univ : Finset Q) by simpa) q
  have hc : #(insert q {p}) = 2 := card_pair hp.symm
  have hi : A.IsMergeIndependent T {p} := by
    intro x hx y hy
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
    exact A.not_mem_mergeNeighbors_self T p
  simpa only [hc] using h.grow_from hsync le_rfl (h.insert_state le_rfl hi)
    (mem_insert_self _ _) hc.ge k t ht

/-- A word of rank `m` leaves at most `(m-1)(n-1)` more steps to a collision
involving `q`. This estimate does not need strong connectivity. -/
lemma Isolated.rank_bound (h : Isolated A q T) (hsync : A.IsSynchronizing)
    (hn : 2 ≤ Fintype.card Q) (v : List α) :
    T < v.length + (#(A.image univ v) - 1) * (Fintype.card Q - 1) := by
  by_contra! hle
  obtain ⟨S, hc, _, hs⟩ := h.grow hsync hn _ hle
  have := independent_fits hs (le_refl v.length)
  omega

/-- Grow a given independent set, leaving enough time to read a second
word. The final set must still fit in the image of that word. -/
lemma Isolated.rank_bound_from (h : Isolated A q T) (hsync : A.IsSynchronizing)
    (hn : 2 ≤ Fintype.card Q) (ht : t ≤ T) (hs : A.IsMergeIndependent t S)
    (w : List α) (hw : w.length ≤ t) :
    t+1 + S.card * Fintype.card Q ≤
      w.length + (#(A.image univ w) + 1) * Fintype.card Q := by
  let n := Fintype.card Q
  let r := #(A.image univ w)
  by_cases hc : 2 ≤ S.card
  · let U := insert q S
    have hu := h.insert_state ht hs
    have hsu : S.card ≤ U.card := card_le_card (subset_insert _ _)
    have hur : U.card ≤ r := independent_fits hu hw
    let k := r+1-U.card
    have hk : r+1 = k + U.card := by unfold k; omega
    have hl : t < w.length + k * n := by
      by_contra! hle
      have hkn := Nat.mul_le_mul_left k (Nat.sub_le n 1)
      obtain ⟨R, hR, _, hRi⟩ := h.grow_from hsync ht hu (mem_insert_self _ _)
        (hc.trans hsu) k w.length (by change w.length + k*(n-1) ≤ t; omega)
      have hc' : R.card ≤ r := independent_fits hRi le_rfl
      change R.card = k + U.card at hR
      omega
    change t+1 + S.card * n ≤ w.length + (r+1)*n
    rw [hk, add_mul]
    have := Nat.mul_le_mul_right n hsu
    omega
  · have hb := h.rank_bound hsync hn w
    have hle := Nat.mul_le_mul (Nat.sub_le r 1) (Nat.sub_le n 1)
    have hsn := Nat.mul_le_mul_right n (show S.card ≤ 1 by omega)
    change T < w.length + (r-1)*(n-1) at hb
    change t+1 + S.card * n ≤ w.length + (r+1)*n
    rw [add_mul, one_mul]
    omega

/-- After reading a prefix, the image of the prescribed state is still
isolated among the surviving states for the remaining time. -/
lemma Isolated.image {v : List α} (hT : Isolated A q T) (ht : v.length + t ≤ T)
    {y : Q} (hy : y ∈ A.image univ v) : ¬ A.AreMergedWithin t (A.eval q v) y := by
  obtain ⟨p, _, rfl⟩ := A.mem_image.mp hy
  rintro ⟨hne, w, hw, he⟩
  exact hT p ⟨fun h => hne (by rw [h]), v ++ w, by rw [List.length_append]; omega,
    by simpa using he⟩

/-- By steering the prescribed state before a word, we can omit all fast
neighbors of any chosen point in its image simultaneously. -/
lemma Isolated.omissions (hT : Isolated A q T) (hsc : A.IsStronglyConnected)
    (v : List α) (ht : v.length + Fintype.card Q + t ≤ T)
    (x : Q) (hx : x ∈ A.image univ v) :
    ∃ a : List α, a.length ≤ Fintype.card Q - 1 ∧
      #(neighbors (A.AreMergedWithin t) (A.image univ v) x) +
        #(A.image univ (a ++ v)) ≤ #(A.image univ v) := by
  obtain ⟨z, _, hzx⟩ := A.mem_image.mp hx
  obtain ⟨a, ha, haz⟩ := A.exists_word_le_pred_card hsc q z
  have hwx : A.eval q (a ++ v) = x := by rw [A.eval_append, haz, hzx]
  have hsub := A.image_univ_append_subset a v
  have hcut : neighbors (A.AreMergedWithin t) (A.image univ v) x ⊆
      A.image univ v \ A.image univ (a ++ v) := by
    intro y hy
    obtain ⟨hy, he⟩ := mem_neighbors.mp hy
    rw [← hwx] at he
    exact mem_sdiff.mpr ⟨hy, fun h => hT.image (by rw [List.length_append]; omega) h he⟩
  have hdeg := card_le_card hcut
  rw [card_sdiff_of_subset hsub] at hdeg
  have := card_le_card hsub
  exact ⟨a, ha, by omega⟩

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
