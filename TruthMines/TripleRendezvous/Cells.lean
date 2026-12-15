import TruthMines.TripleRendezvous.Plateau
import TruthMines.TripleRendezvous.ShortImages

/-!
# Avoiding a cell before the first triple

If a set can be merged quickly enough, its short preimages have at most
two elements. Steer a double to any chosen state to omit all its neighbors.
Consequently, if the set is unavoidable, the singleton preimages are isolated
in a graph containing all the two-element preimages. Weights two and one
then give a linear equation that cannot persist until a reset.
-/

open TruthMines.CernyCubicResetBound Finset

namespace TruthMines.TripleRendezvous

namespace Pricing

variable {Q α : Type*} {A : Automaton Q α} {F : Finset Q} {t : ℕ}

/-- The shortest time to send all the elements of a cell to one state. -/
noncomputable def time (A : Automaton Q α) (F : Finset Q) : ℕ :=
  sInf {j | ∃ (w : List α) (x : Q), w.length = j ∧ ∀ z ∈ F, A.eval z w = x}

lemma time_le {w : List α} {x : Q} (h : ∀ z ∈ F, A.eval z w = x) :
    time A F ≤ w.length :=
  Nat.sInf_le ⟨w, x, rfl, h⟩

lemma realize (hs : A.IsSynchronizing) (F : Finset Q) :
    ∃ (w : List α) (x : Q), w.length = time A F ∧ ∀ z ∈ F, A.eval z w = x := by
  obtain ⟨w, x, hw⟩ := hs
  exact Nat.sInf_mem (s := {j | ∃ (u : List α) (y : Q), u.length = j ∧
    ∀ z ∈ F, A.eval z u = y}) ⟨w.length, w, x, rfl, fun z _ => hw z⟩

lemma time_singleton (A : Automaton Q α) (x : Q) : time A {x} = 0 :=
  Nat.eq_zero_of_le_zero (time_le (w := []) (x := x) (by simp))

lemma edge (hs : A.IsSynchronizing) (ht : time A F ≤ t)
    {x y : Q} (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y) :
    A.AreMergedWithin t x y := by
  obtain ⟨w, z, hw, he⟩ := realize hs F
  exact ⟨hne, w, hw.le.trans ht, (he _ hx).trans (he _ hy).symm⟩

variable [Fintype Q] [DecidableEq Q] {T B : ℕ}

lemma pull_append (A : Automaton Q α) (F : Finset Q) (v w : List α) :
    A.preimage F (v ++ w) = A.preimage (A.preimage F w) v := by
  ext
  simp

@[simp] lemma pull_nil (A : Automaton Q α) (F : Finset Q) : A.preimage F [] = F := by
  ext
  simp

lemma time_pull (hs : A.IsSynchronizing) (F : Finset Q) (v : List α) :
    time A (A.preimage F v) ≤ time A F + v.length := by
  obtain ⟨w, x, hw, he⟩ := realize hs F
  have h : ∀ z ∈ A.preimage F v, A.eval z (v ++ w) = x := by
    intro z hz
    rw [A.eval_append]
    exact he _ (A.mem_preimage.mp hz)
  exact (time_le h).trans (by rw [List.length_append, hw, add_comm])

lemma card_le_two (hs : A.IsSynchronizing) (h : NoTriple A T) (ht : time A F ≤ T) :
    F.card ≤ 2 := by
  obtain ⟨w, x, hw, he⟩ := realize hs F
  refine le_trans (card_le_card ?_) (h w (hw.le.trans ht) x)
  exact fun z hz => mem_filter.mpr ⟨mem_univ _, he _ hz⟩

/-- All neighbors of a prescribed state can be omitted at once. -/
lemma omit_neighbors (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 3 ≤ Fintype.card Q) (h : NoTriple A T) (ht : t + Fintype.card Q ≤ T)
    (x : Q) :
    ∃ v : List α, v.length ≤ Fintype.card Q ∧
      ∀ y ∈ A.mergeNeighbors t x, y ∉ A.image univ v := by
  have : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, hu, _, hu'⟩ := A.exists_word_maxCorankAtLength hs 1
  obtain ⟨p, hp⟩ := exists_doubled hs hn (by decide : 1 ≤ 1) hu'
  obtain ⟨w, hw, hw'⟩ := A.exists_word_le_pred_card hc p x
  have d := hp.append w
  rw [hw'] at d
  have hlen : (u ++ w).length ≤ Fintype.card Q := by rw [List.length_append]; omega
  exact ⟨_, hlen, fun _ hy hy' => h.no_third d (by omega) hy' (A.mem_mergeNeighbors.mp hy)⟩

/-- Omitting one element of a pair leaves a preimage merged by the
omitting word itself. -/
lemma time_of_miss {v : List α} {y : Q} (hc : F.card ≤ 2)
    (hy : y ∈ F) (hm : y ∉ A.image univ v) :
    time A (A.preimage F v) ≤ v.length := by
  by_cases h : (A.preimage F v).Nonempty
  · obtain ⟨p, hp⟩ := h
    apply time_le (x := A.eval p v)
    have hcard : (F.erase y).card ≤ 1 := by rw [card_erase_of_mem hy]; omega
    have mem (z) (hz : z ∈ A.preimage F v) : A.eval z v ∈ F.erase y :=
      mem_erase.mpr ⟨fun he => hm (A.mem_image.mpr ⟨z, mem_univ _, he⟩), A.mem_preimage.mp hz⟩
    exact fun z hz => card_le_one.mp hcard _ (mem _ hz) _ (mem _ hp)
  · apply time_le (x := y)
    exact fun z hz => (h ⟨z, hz⟩).elim

private lemma sum_pull (A : Automaton Q α) (p : Q → ℚ) (w : List α) (F : Finset Q) :
    ∑ y ∈ F, A.pushMap w p y = ∑ z ∈ A.preimage F w, p z := by
  simp only [Automaton.pushMap, LinearMap.coe_mk, AddHom.coe_mk, Automaton.preimage, sum_filter]
  rw [sum_comm]
  simp

/-- Every fast cell has a short avoiding word under the no-triple hypothesis. -/
lemma avoid_cell (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 3 ≤ Fintype.card Q) (h : NoTriple A T) (ht : B + 2 * Fintype.card Q ≤ T)
    (hF : time A F ≤ B) :
    ∃ w : List α, w.length ≤ 2 * Fintype.card Q ∧ A.preimage F w = ∅ := by
  classical
  by_contra! hno
  let t := B + Fintype.card Q
  let p (x : Q) : ℚ := if A.mergeDeg t x = 0 then 2 else 1
  have iso (w : List α) (hw : w.length ≤ Fintype.card Q) (x : Q)
      (he : A.preimage F w = {x}) : A.mergeDeg t x = 0 := by
    apply card_eq_zero.mpr
    by_contra hne
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨v, hv, ho⟩ := omit_neighbors hs hc hn h (show t + Fintype.card Q ≤ T by
      unfold t; omega) y
    apply (hno (v ++ w) (by rw [List.length_append]; omega)).ne_empty
    rw [pull_append, he]
    apply eq_empty_of_forall_notMem
    intro z hz
    exact ho x (A.mem_mergeNeighbors_symm.mp hy)
      (A.mem_image.mpr ⟨z, mem_univ _, mem_singleton.mp (A.mem_preimage.mp hz)⟩)
  have short (w : List α) (hw : w.length ≤ Fintype.card Q) :
      ∑ y ∈ F, A.pushMap w p y = 2 := by
    rw [sum_pull]
    have htime : time A (A.preimage F w) ≤ t :=
      (time_pull hs _ _).trans (Nat.add_le_add hF hw)
    have hsize := card_le_two hs h (htime.trans (by unfold t; omega))
    have hpos := card_pos.mpr (hno w (by omega))
    rcases (show (A.preimage F w).card = 1 ∨ (A.preimage F w).card = 2 by omega) with h1 | h2
    · obtain ⟨x, he⟩ := card_eq_one.mp h1
      simp [he, p, iso w hw x he]
    · obtain ⟨x, y, hxy, he⟩ := card_eq_two.mp h2
      have hy : y ∈ A.mergeNeighbors t x :=
        A.mem_mergeNeighbors.mpr (edge hs htime (by simp [he]) (by simp [he]) hxy)
      have hx := A.mem_mergeNeighbors_symm.mp hy
      have px : A.mergeDeg t x ≠ 0 := (card_pos.mpr ⟨y, hy⟩).ne'
      have py : A.mergeDeg t y ≠ 0 := (card_pos.mpr ⟨x, hx⟩).ne'
      simp [he, hxy, p, px, py]
      norm_num
  have base : ∑ y ∈ F, p y = 2 := by simpa using short [] (Nat.zero_le _)
  obtain ⟨a, ha⟩ : F.Nonempty :=
    by simpa using hno [] (Nat.zero_le _)
  obtain ⟨u, b, hu⟩ := hs
  obtain ⟨v, hv⟩ := hc b a
  have hall (z : Q → ℚ) (hz : z ∈ Submodule.span ℚ
      {z | ∃ w : List α, w.length ≤ Fintype.card Q ∧ z = A.pushMap w p - p}) :
      ∑ y ∈ F, z y = 0 := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, hw, rfl⟩ := hz
      simp only [Pi.sub_apply, sum_sub_distrib, short w hw, base, sub_self]
    | zero => simp
    | add z z' _ _ hz hz' => simp [sum_add_distrib, hz, hz']
    | smul a z _ hz => simp [← mul_sum, hz]
  have he := hall _ (mem_short_variations A p (u ++ v))
  simp only [Pi.sub_apply, sum_sub_distrib, base, sum_pull, sub_eq_zero] at he
  have hu' : A.preimage F (u ++ v) = univ := by ext; simp [hu, hv, ha]
  rw [hu'] at he
  have hp : (Fintype.card Q : ℚ) ≤ ∑ x, p x := by
    simpa using sum_le_sum (s := univ) (f := fun _ => (1 : ℚ)) (g := p)
      (fun x _ => by unfold p; split <;> norm_num)
  have h3 : 3 ≤ (Fintype.card Q : ℚ) := by exact_mod_cast hn
  linarith

end Pricing

end TruthMines.TripleRendezvous
