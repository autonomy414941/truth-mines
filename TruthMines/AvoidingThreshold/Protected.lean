import TruthMines.AvoidingThreshold.Images

/-!
# Growing the defect and the number of protected outputs together

Assume every word of length at most `T` covers `q`. An output of a word
of length at most `t` is protected if it is still hit after prepending
any word of length at most `T - t`.

The defect and the number of protected outputs can have different witness
words. Once their sum reaches `k`, another `k+1` letters suffice to reach
`k+2`, as long as `k+2 ≤ n`. The cost telescopes in the square of the sum.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.AvoidingThreshold

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {q : Q} {T t k : ℕ}

omit [Fintype Q] in
/-- A shortest route from inside `X` to outside `S` uses at most one
initial vertex of `X` and otherwise only vertices in `S ∖ X` before it exits. -/
lemma exit_path (A : Automaton Q α) (X S : Finset Q) (hXS : X ⊆ S)
    (hex : ∃ x ∈ X, ∃ w, A.eval x w ∉ S) :
    ∃ w : List α, w.length + #X ≤ #S + 1 ∧ ∃ x ∈ X, A.eval x w ∉ S := by
  have hstep : ∃ x ∈ X, ∃ a : α, A.step x a ∉ X := by
    by_contra! h
    obtain ⟨x, hx, w, hw⟩ := hex
    apply hw
    apply hXS
    clear hw
    induction w generalizing x with
    | nil => exact hx
    | cons a w ih => exact ih _ (h _ hx a)
  obtain ⟨x, hx, a, ha⟩ := hstep
  by_cases hs : A.step x a ∈ S
  · have he := card_insert_of_notMem ha
    obtain ⟨w, hw, y, hy, hy'⟩ := exit_path A (insert (A.step x a) X) S
      (insert_subset hs hXS) (hex.imp fun _ h => ⟨mem_insert_of_mem h.1, h.2⟩)
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨a :: w, by rw [List.length_cons]; omega, x, hx, hy'⟩
    · exact ⟨w, by omega, y, hy, hy'⟩
  · exact ⟨[a], by have := card_le_card hXS; simp; omega, x, hx, hs⟩
termination_by #S - #X
decreasing_by
  have := card_le_card (insert_subset hs hXS)
  rw [he] at this ⊢
  omega

private def Protected (A : Automaton Q α) (T t : ℕ) (w : List α) (Z : Finset Q) : Prop :=
  ∀ u : List α, u.length + t ≤ T → Z ⊆ A.image univ (u ++ w)

private def Joint (A : Automaton Q α) (T t k : ℕ) : Prop :=
  ∃ (v w : List α) (Z : Finset Q), v.length ≤ t ∧ w.length ≤ t ∧
    Protected A T t w Z ∧ k + #(A.image univ v) ≤ Fintype.card Q + #Z

/-- Prepending a path starting at the unavoidable state protects a new
output. Its cost is bounded in terms of the rank of the same word. -/
private lemma protect_one (h : ∀ u : List α, u.length ≤ T → q ∈ A.image univ u)
    (hsc : A.IsStronglyConnected) {w : List α} {Z : Finset Q}
    (hw : Protected A T t w Z) (hlt : #Z < #(A.image univ w)) :
    ∃ (a : List α) (Z' : Finset Q),
      a.length + #(A.image univ w) ≤ Fintype.card Q + #Z ∧ #Z' = #Z + 1 ∧
      Protected A T (t + a.length) (a ++ w) Z' := by
  let S := A.preimage Z w
  have hc : #S + #(A.image univ w) ≤ Fintype.card Q + #Z := by
    have hi : A.image univ w \ Z ⊆ A.image (univ \ S) w := by
      intro y hy
      obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
      obtain ⟨x, hx, rfl⟩ := A.mem_image.mp hy
      exact A.mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hx, fun h => hn (A.mem_preimage.mp h)⟩, rfl⟩
    have hle := (card_le_card hi).trans (A.card_image_le _ _)
    have hsum := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ] at hsum
    have := le_card_sdiff Z (A.image univ w)
    omega
  have hpath : ∃ a : List α, a.length ≤ #S ∧ A.eval q a ∉ S := by
    by_cases hq : q ∈ S
    · obtain ⟨x, hx⟩ := exists_mem_notMem_of_card_lt_card
        (show #S < #(univ : Finset Q) by rw [card_univ]; omega)
      obtain ⟨u, hu⟩ := hsc q x
      obtain ⟨a, ha, y, hy, hy'⟩ := exit_path A {q} S (singleton_subset_iff.mpr hq)
        ⟨q, mem_singleton_self _, u, by rw [hu]; exact hx.2⟩
      rw [card_singleton] at ha
      rw [mem_singleton.mp hy] at hy'
      exact ⟨a, by omega, hy'⟩
    · exact ⟨[], Nat.zero_le _, hq⟩
  obtain ⟨a, ha, he⟩ := hpath
  refine ⟨a, insert (A.eval q (a ++ w)) Z, by omega, card_insert_of_notMem ?_, ?_⟩
  · rw [Automaton.eval_append]
    exact fun hz => he (A.mem_preimage.mpr hz)
  intro u hu
  refine insert_subset ?_ ?_
  · rw [A.image_append]
    exact A.mem_image.mpr ⟨q, h u (by omega), rfl⟩
  · rw [← List.append_assoc]
    exact hw (u ++ a) (by rw [List.length_append]; omega)

/-- If the image cannot shrink soon, all its points close enough to
`q` are protected. Count them by steering from the complement. -/
private lemma protect_many (h : ∀ u : List α, u.length ≤ T → q ∈ A.image univ u)
    (hsc : A.IsStronglyConnected) {v : List α} {m : ℕ} (hv : v.length ≤ t)
    (hm : m < Fintype.card Q)
    (hnd : ∀ u : List α, u.length ≤ m → #(A.image univ v) ≤ #(A.image univ (v ++ u))) :
    ∃ Z : Finset Q, Protected A T (t + m) v Z ∧
      #(A.image univ v) + m + 1 ≤ Fintype.card Q + #Z := by
  classical
  let R := A.image univ v
  let Z := R.filter fun x => ∀ a : List α, a.length + (t + m) ≤ T →
    x ∈ A.image univ (a ++ v)
  refine ⟨Z, fun a ha x hx => (mem_filter.mp hx).2 a ha, ?_⟩
  by_contra! hsmall
  have hc : #(R \ Z) + #Z = #R := card_sdiff_add_card_eq_card (filter_subset _ _)
  change Fintype.card Q + #Z < #R + m + 1 at hsmall
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #(R \ Z) by omega)
  obtain ⟨u, hu, he⟩ := steer A q (R \ Z) ⟨x, hx, hsc x q⟩
  have hi : Set.InjOn (fun y => A.eval y u) (R : Set Q) := by
    have hr := hnd u (by omega)
    rw [A.image_append] at hr
    exact injOn_of_card_image_eq (le_antisymm (A.card_image_le _ _) hr)
  obtain ⟨y, hy, hyq⟩ := A.mem_image.mp he
  obtain ⟨hyr, hyn⟩ := mem_sdiff.mp hy
  apply hyn
  refine mem_filter.mpr ⟨hyr, ?_⟩
  intro a ha
  have hq := h (a ++ v ++ u) (by simp only [List.length_append]; omega)
  rw [A.image_append] at hq
  obtain ⟨z, hz, hzq⟩ := A.mem_image.mp hq
  have heq : y = z := hi hyr (A.image_univ_append_subset a v hz) (hyq.trans hzq.symm)
  exact heq.symm ▸ hz

private lemma joint_step (h : ∀ u : List α, u.length ≤ T → q ∈ A.image univ u)
    (hsc : A.IsStronglyConnected) (hk : k + 2 ≤ Fintype.card Q)
    (hj : Joint A T t k) : Joint A T (t + (k+1)) (k+2) := by
  obtain ⟨v, w, Z, hv, hw, hp, hc⟩ := hj
  by_contra hn
  have hlo : ∀ (b a : List α) (Y : Finset Q), b.length ≤ t + (k+1) →
      a.length ≤ t + (k+1) → Protected A T (t + (k+1)) a Y →
      Fintype.card Q + #Y < k + 2 + #(A.image univ b) := by
    intro b a Y hb ha hY
    exact lt_of_not_ge fun hge => hn ⟨b, a, Y, hb, ha, hY, hge⟩
  have hw' := hlo w w Z (by omega) (by omega) (fun u hu => hp u (by omega))
  obtain ⟨a, Y, ha, hy, haY⟩ := protect_one h hsc hp (by omega)
  have hlo' (b : List α) (hb : b.length ≤ t + (k+1)) :=
    hlo b (a ++ w) Y hb (by rw [List.length_append]; omega)
      (fun u hu => haY u (by omega))
  have hnd (u : List α) (hu : u.length ≤ k+1) :
      #(A.image univ v) ≤ #(A.image univ (v ++ u)) := by
    have := hlo' (v ++ u) (by rw [List.length_append]; omega)
    omega
  obtain ⟨Z', hp', hc'⟩ := protect_many h hsc hv (by omega) hnd
  have := hlo v v Z' (by omega) (by omega) hp'
  omega

private lemma joint_reach (h : ∀ u : List α, u.length ≤ T → q ∈ A.image univ u)
    (hsc : A.IsStronglyConnected) (k : ℕ) (hk : k ≤ Fintype.card Q) :
    ∃ t, 4*t ≤ k^2 ∧ Joint A T t k := by
  match k with
  | 0 =>
    exact ⟨0, by decide, [], [], ∅, le_rfl, le_rfl, fun _ _ => empty_subset _,
      by simp only [A.image_nil, card_univ, card_empty]; omega⟩
  | 1 =>
    refine ⟨0, by decide, [], [], {q}, le_rfl, le_rfl, ?_, ?_⟩
    · intro u hu
      rw [List.append_nil, singleton_subset_iff]
      exact h _ (by omega)
    · rw [A.image_nil, card_univ, card_singleton]
      omega
  | k+2 =>
    obtain ⟨t, ht, hj⟩ := joint_reach h hsc k (by omega)
    exact ⟨t + (k+1), by nlinarith only [ht], joint_step h hsc hk hj⟩

/-- An avoidable state of a strongly connected complete deterministic
automaton can be avoided in at most `n²/2 + n` letters. -/
theorem avoiding_strongly_connected (A : Automaton Q α) (hsc : A.IsStronglyConnected) (q : Q)
    (ha : ∃ w, q ∉ A.image univ w) :
    ∃ w : List α, q ∉ A.image univ w ∧
      2*w.length ≤ Fintype.card Q ^ 2 + 2*Fintype.card Q := by
  let n := Fintype.card Q
  let T := n^2/2 + n
  by_contra! hno
  have h (u : List α) (hu : u.length ≤ T) : q ∈ A.image univ u := by
    by_contra hn
    have := hno u hn
    unfold T n at hu
    omega
  obtain ⟨t, ht, v, w, Z, hv, _, hp, hc⟩ := joint_reach h hsc n le_rfl
  have hT : t + t + Fintype.card Q ≤ T := by unfold T n; unfold n at ht; omega
  obtain ⟨u, hu, hl⟩ := drop h ha v (by omega)
  have he (b : List α) : live A q b = A.image univ b := by
    ext x
    exact mem_live.trans (and_iff_left (hsc x q))
  rw [he, he] at hl
  have hs := card_le_card (hp (v ++ u) (by rw [List.length_append]; omega))
  rw [A.image_append] at hs
  have hle := hs.trans (A.card_image_le _ _)
  unfold n at hc
  omega

end TruthMines.AvoidingThreshold
