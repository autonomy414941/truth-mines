module

public import TruthMines.Results.CoincidingCyclesReset.ResetBound
public import Mathlib.Data.Fintype.Powerset

/-!
# A leading-coefficient-two reset bound for coinciding cycles

The proof charges backward filling by the number of holes, rather than charging every
compression at the full-state pair diameter. It first handles two overlapping cycles,
then extends to connected support families. For pairs starting on the same support,
two shortest routes to occupied states reduce to an induced path, a Y-shaped branch,
or a triangle. Normalization retains one representative for each maximal support.
-/

@[expose] public section

namespace TruthMines.Results.CoincidingCyclesReset
open TruthMines.Core.Automata

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

def guardReach (Γ : Set α) (fixed start : Q) : Set Q :=
  {x | ∃ w : List α, WordIn {a ∈ Γ | fixed ∉ movedSet A a} w ∧ A.eval start w = x}

theorem guardReach_mem_self (Γ : Set α) (fixed start : Q) :
    start ∈ guardReach A Γ fixed start :=
  ⟨[], wordIn_nil _, rfl⟩

theorem guardReach_support_mem_of_intersects
    {Γ : Set α} {fixed start x y : Q} {a : α}
    (hCycle : IsSingleCycle A a) (ha : a ∈ Γ)
    (hFixed : fixed ∉ movedSet A a)
    (hx : x ∈ guardReach A Γ fixed start)
    (hxa : x ∈ movedSet A a) (hya : y ∈ movedSet A a) :
    y ∈ guardReach A Γ fixed start := by
  obtain ⟨i, _, hi⟩ := hCycle.exists_lt_iterStep_eq hxa hya
  obtain ⟨w, hw, he⟩ := hx
  refine ⟨w ++ List.replicate i a, wordIn_append hw (wordIn_replicate (show a ∈ {b ∈ Γ | fixed ∉ movedSet A b} from ⟨ha, hFixed⟩) i), ?_⟩
  rw [Automaton.eval_append, he, eval_replicate, hi]

theorem guardReach_crossing_support
    {Γ : Set α} {fixed start x y : Q} {a : α}
    (hCycle : IsSingleCycle A a) (ha : a ∈ Γ)
    (hx : x ∈ guardReach A Γ fixed start)
    (hy : y ∉ guardReach A Γ fixed start)
    (hxa : x ∈ movedSet A a) (hya : y ∈ movedSet A a) :
    fixed ∈ movedSet A a := by
  by_contra hn
  exact hy (guardReach_support_mem_of_intersects A hCycle ha hn hx hxa hya)

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

def exteriorLetters (Γ : Set α) (K : Set Q) : Set α :=
  {a ∈ Γ | ∃ x ∈ movedSet A a, x ∉ K}

theorem exterior_reaches_guard
    {Γ : Set α} (hΓ : ∀ a ∈ Γ, IsSingleCycle A a)
    {g u : Q} (K : Set Q) (hK : K = guardReach A Γ g u)
    {x : Q} (hx : x ∉ K) {w : List α} (hw : WordIn Γ w)
    (he : A.eval x w = g) :
    ∃ w' : List α, WordIn (exteriorLetters A Γ K) w' ∧ A.eval x w' = g := by
  induction w generalizing x with
  | nil => exact ⟨[], wordIn_nil _, he⟩
  | cons a w ih =>
    have ha := hw a (by simp)
    have hw' : WordIn Γ w := fun b hb => hw b (by simp [hb])
    rw [Automaton.eval_cons] at he
    by_cases hstep : A.step x a ∈ K
    · have hxa : x ∈ movedSet A a := by
        by_contra hn
        exact hx ((step_eq_self_of_not_mem_movedSet A hn) ▸ hstep)
      have hya := (hΓ a ha).step_mem_of_mem hxa
      have hguard : g ∈ movedSet A a := by
        exact guardReach_crossing_support A (hΓ a ha) (a := a) ha
          (by simpa only [hK] using hstep) (by simpa only [hK] using hx) hya hxa
      obtain ⟨i, _, hi⟩ := (hΓ a ha).exists_lt_iterStep_eq hxa hguard
      refine ⟨List.replicate i a, wordIn_replicate ?_ i, ?_⟩
      · exact ⟨ha, x, hxa, hx⟩
      · rwa [eval_replicate]
    · by_cases ha' : a ∈ exteriorLetters A Γ K
      · obtain ⟨z, hz, hze⟩ := ih hstep hw' he
        exact ⟨a :: z, by simpa using wordIn_append (wordIn_singleton ha') hz,
          by rwa [Automaton.eval_cons]⟩
      · have hs : A.step x a = x := by
          apply step_eq_self_of_not_mem_movedSet A
          exact fun hh => ha' ⟨ha, x, hh, hx⟩
        rw [hs] at he
        exact ih hx hw' he

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem reverse_reachable_singleCycles
    {Γ : Set α} (hΓ : ∀ a ∈ Γ, IsSingleCycle A a)
    {w : List α} (hw : WordIn Γ w) (x : Q) :
    ∃ z : List α, WordIn Γ z ∧ A.eval (A.eval x w) z = x := by
  induction w generalizing x with
  | nil => exact ⟨[], wordIn_nil _, rfl⟩
  | cons a w ih =>
    have ha := hw a (by simp)
    have hw' : WordIn Γ w := fun b hb => hw b (by simp [hb])
    obtain ⟨z, hz, hze⟩ := ih hw' (A.step x a)
    by_cases hx : x ∈ movedSet A a
    · obtain ⟨i, _, hi⟩ := (hΓ a ha).exists_lt_iterStep_eq ((hΓ a ha).step_mem_of_mem hx) hx
      refine ⟨z ++ List.replicate i a, wordIn_append hz (wordIn_replicate ha i), ?_⟩
      rw [Automaton.eval_cons, Automaton.eval_append, hze, eval_replicate, hi]
    · refine ⟨z, hz, ?_⟩
      rw [Automaton.eval_cons, hze, step_eq_self_of_not_mem_movedSet A hx]

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem eval_eq_guard_of_avoiding_word {Γ : Set α} {p : Q} {w : List α}
    (hw : WordIn {a ∈ Γ | p ∉ movedSet A a} w) :
    A.eval p w = p := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Automaton.eval_cons, step_eq_self_of_not_mem_movedSet A (hw a List.mem_cons_self).2]
    exact ih (fun b hb => hw b (List.mem_cons_of_mem a hb))

theorem avoiding_word_supports_inside_component
    {Γ : Set α} (hΓ : ∀ a ∈ Γ, IsSingleCycle A a)
    {fixed start : Q} {w : List α}
    (hw : WordIn {a ∈ Γ | fixed ∉ movedSet A a} w) :
    ∃ z : List α,
      WordIn {a ∈ Γ | ∀ x ∈ movedSet A a, x ∈ guardReach A Γ fixed start} z ∧
      z.length ≤ w.length ∧ A.eval start z = A.eval start w := by
  have aux : ∀ (w : List α) (x : Q), x ∈ guardReach A Γ fixed start →
      WordIn {a ∈ Γ | fixed ∉ movedSet A a} w →
      ∃ z : List α,
        WordIn {a ∈ Γ | ∀ y ∈ movedSet A a, y ∈ guardReach A Γ fixed start} z ∧
        z.length ≤ w.length ∧ A.eval x z = A.eval x w := by
    intro w
    induction w with
    | nil =>
      intro x _ _
      exact ⟨[], wordIn_nil _, by simp, rfl⟩
    | cons a w ih =>
      intro x hx hw
      have ha := hw a List.mem_cons_self
      have hTail : WordIn {a ∈ Γ | fixed ∉ movedSet A a} w :=
        fun b hb => hw b (List.mem_cons_of_mem a hb)
      by_cases hxS : x ∈ movedSet A a
      · have hInc : ∀ y ∈ movedSet A a, y ∈ guardReach A Γ fixed start :=
          fun _ hy => guardReach_support_mem_of_intersects A (hΓ a ha.1) ha.1 ha.2 hx hxS hy
        obtain ⟨z, hz, hl, he⟩ := ih (A.step x a)
          (hInc _ ((hΓ a ha.1).step_mem_of_mem hxS)) hTail
        refine ⟨a :: z, ?_, by simpa using hl, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ⟨ha.1, hInc⟩
          · exact hz b hb
        · simpa only [Automaton.eval_cons] using he
      · obtain ⟨z, hz, hl, he⟩ := ih x hx hTail
        exact ⟨z, hz, by simp only [List.length_cons]; omega, by
          rw [Automaton.eval_cons, step_eq_self_of_not_mem_movedSet A hxS, he]⟩
  exact aux w start (guardReach_mem_self A Γ fixed start) hw

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

def wordSources : Q → List α → List Q
  | _, [] => []
  | x, a :: w => x :: wordSources (A.step x a) w

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem wordSources_length (x : Q) (w : List α) :
    (wordSources A x w).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simp [wordSources, ih]

omit [Fintype Q] [DecidableEq Q] in
theorem wordSources_mem_iff (x z : Q) (w : List α) :
    z ∈ wordSources A x w ↔ ∃ (u : List α) (a : α) (v : List α),
      w = u ++ a :: v ∧ A.eval x u = z := by
  induction w generalizing x with
  | nil => simp [wordSources]
  | cons a w ih =>
    constructor
    · intro hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨[], a, w, rfl, rfl⟩
      · obtain ⟨u, b, v, he, hz⟩ := (ih (A.step x a)).mp hz
        exact ⟨a :: u, b, v, by simp [he], hz⟩
    · rintro ⟨u, b, v, he, hz⟩
      cases u with
      | nil => exact List.mem_cons.mpr (Or.inl hz.symm)
      | cons c u =>
        have hs : a = c ∧ w = u ++ b :: v := by simpa using he
        obtain ⟨rfl, hw⟩ := hs
        exact List.mem_cons.mpr (Or.inr ((ih (A.step x a)).mpr ⟨u, b, v, hw, hz⟩))

def ShortestInto (Γ : Set α) (G : Set Q) (x : Q) (w : List α) : Prop :=
  WordIn Γ w ∧ A.eval x w ∈ G ∧
    ∀ z : List α, WordIn Γ z → A.eval x z ∈ G → w.length ≤ z.length

omit [Fintype Q] [DecidableEq Q] in
theorem shortestInto_sources_not_good {Γ : Set α} {G : Set Q} {x y : Q} {w : List α}
    (hw : ShortestInto A Γ G x w) (hy : y ∈ wordSources A x w) :
    y ∉ G := by
  intro hyG
  obtain ⟨u, a, v, he, hEval⟩ := (wordSources_mem_iff A x y w).mp hy
  have hu : WordIn Γ u := fun b hb => hw.1 b (he ▸ List.mem_append_left (a :: v) hb)
  have hLe := hw.2.2 u hu (hEval.symm ▸ hyG)
  simp [he] at hLe

omit [Fintype Q] [DecidableEq Q] in
theorem shortestInto_sources_nodup {Γ : Set α} {G : Set Q} {x : Q} {w : List α}
    (hw : ShortestInto A Γ G x w) :
    (wordSources A x w).Nodup := by
  induction w generalizing x with
  | nil => simp [wordSources]
  | cons a w ih =>
    have ha := hw.1 a List.mem_cons_self
    have hTail : ShortestInto A Γ G (A.step x a) w := by
      refine ⟨fun b hb => hw.1 b (List.mem_cons_of_mem a hb), hw.2.1, ?_⟩
      intro v hv he
      have hp : WordIn Γ (a :: v) := fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hv b hb
      have hLe := hw.2.2 (a :: v) hp he
      simpa using hLe
    refine List.nodup_cons.mpr ⟨?_, ih hTail⟩
    intro hx
    obtain ⟨u, b, v, he, hEval⟩ := (wordSources_mem_iff A (A.step x a) x w).mp hx
    have hv : WordIn Γ (b :: v) := fun c hc =>
      hw.1 c (List.mem_cons_of_mem a (he ▸ List.mem_append_right u hc))
    have hvG : A.eval x (b :: v) ∈ G := by
      have hh := hw.2.1
      rw [Automaton.eval_cons, he, Automaton.eval_append, hEval] at hh
      exact hh
    have hLe := hw.2.2 (b :: v) hv hvG
    simp only [he, List.length_cons, List.length_append] at hLe
    omega

omit [Fintype Q] in
theorem shortestInto_length_le_of_sources_subset
    {Γ : Set α} {G : Set Q} {x : Q} {w : List α} (C : Finset Q)
    (hw : ShortestInto A Γ G x w)
    (hC : ∀ y ∈ wordSources A x w, y ∈ C) :
    w.length ≤ C.card := by
  have hs : (wordSources A x w).toFinset ⊆ C :=
    fun y hy => hC y (List.mem_toFinset.mp hy)
  have he : (wordSources A x w).toFinset.card = w.length := by
    rw [List.toFinset_card_of_nodup (shortestInto_sources_nodup A hw), wordSources_length]
  rw [← he]
  exact Finset.card_le_card hs

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

omit [Fintype Q] [DecidableEq Q] in
theorem exists_shortestInto {Γ : Set α} {G : Set Q} {x : Q}
    (h : ∃ w : List α, WordIn Γ w ∧ A.eval x w ∈ G) :
    ∃ w : List α, ShortestInto A Γ G x w := by
  classical
  let P := fun n : ℕ => ∃ w : List α, w.length = n ∧ WordIn Γ w ∧ A.eval x w ∈ G
  have he : ∃ n, P n := by
    obtain ⟨w, hw, hG⟩ := h
    exact ⟨w.length, w, rfl, hw, hG⟩
  obtain ⟨w, hl, hw, hG⟩ := Nat.find_spec he
  refine ⟨w, hw, hG, ?_⟩
  intro z hz hzg
  rw [hl]
  exact Nat.find_min' he ⟨z, rfl, hz, hzg⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

lemma card_orbit_bad_indices_le {a : α} (hc : IsSingleCycle A a)
    {p : Q} (hp : p ∈ movedSet A a) (O : Finset Q)
    {m : ℕ} (hm : m ≤ (movedSet A a).card) :
    ((Finset.range m).filter (fun i => iterStep A a i p ∉ O)).card ≤
      ((movedSet A a) \ O).card := by
  let B := (Finset.range m).filter (fun i => iterStep A a i p ∉ O)
  have he : (B.image (fun i => iterStep A a i p)).card = B.card :=
    Finset.card_image_iff.mpr (by
      intro i hi j hj h
      exact hc.injOn_iterStep hp
        (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) hm)
        (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hm) h)
  have hsub : B.image (fun i => iterStep A a i p) ⊆ (movedSet A a) \ O := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_sdiff.mpr ⟨hc.iterStep_mem_of_mem hp i, (Finset.mem_filter.mp hi).2⟩
  rw [← he]
  exact Finset.card_le_card hsub

theorem exists_short_first_hit {a : α} (hc : IsSingleCycle A a)
    {p : Q} (hp : p ∈ movedSet A a) (O : Finset Q)
    (hGood : ∃ q ∈ movedSet A a, q ∈ O) :
    ∃ i ≤ ((movedSet A a) \ O).card, iterStep A a i p ∈ O := by
  have hlt : ((movedSet A a) \ O).card < (movedSet A a).card := by
    obtain ⟨q, hq, hqo⟩ := hGood
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq =>
      (Finset.mem_sdiff.mp (hEq.symm ▸ hq)).2 hqo⟩
  by_contra! h
  let t := ((movedSet A a) \ O).card
  have hFull : (Finset.range (t + 1)).filter (fun i => iterStep A a i p ∉ O) =
      Finset.range (t + 1) := by
    exact Finset.filter_true_of_mem (fun i hi => h i (by have := Finset.mem_range.mp hi; omega))
  have hb := card_orbit_bad_indices_le A hc hp O (show t + 1 ≤ (movedSet A a).card by omega)
  rw [hFull, Finset.card_range] at hb
  omega

theorem pair_hit_or_cycle_short {a : α} (hc : IsSingleCycle A a)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (O : Finset Q) :
    (∃ i ≤ 2 * ((movedSet A a) \ O).card, iterStep A a i p ∈ O ∧ iterStep A a i q ∈ O) ∨
      (movedSet A a).card ≤ 2 * ((movedSet A a) \ O).card := by
  by_cases hm : (movedSet A a).card ≤ 2 * ((movedSet A a) \ O).card
  · exact Or.inr hm
  · apply Or.inl
    by_contra! h
    let m := 2 * ((movedSet A a) \ O).card + 1
    let P := (Finset.range m).filter (fun i => iterStep A a i p ∉ O)
    let Q' := (Finset.range m).filter (fun i => iterStep A a i q ∉ O)
    have hs : Finset.range m ⊆ P ∪ Q' := by
      intro i hi
      have hi' : i ≤ 2 * ((movedSet A a) \ O).card := by
        have hi'' := Finset.mem_range.mp hi
        dsimp [m] at hi''
        omega
      by_cases hp' : iterStep A a i p ∈ O
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi, h i hi' hp'⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi, hp'⟩))
    have hm' : m ≤ (movedSet A a).card := by dsimp [m]; omega
    have hP : P.card ≤ ((movedSet A a) \ O).card := card_orbit_bad_indices_le A hc hp O hm'
    have hQ : Q'.card ≤ ((movedSet A a) \ O).card := card_orbit_bad_indices_le A hc hq O hm'
    have hC := Finset.card_le_card hs
    have hU := Finset.card_union_le P Q'
    rw [Finset.card_range] at hC
    dsimp [m] at hC
    omega

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

omit [Fintype Q] in
private theorem hole_charge_le (W K T O : Finset Q) (hK : K ⊆ W) (hT : T ⊆ W) :
    (K \ O).card + (T \ (K ∪ O)).card ≤ (W \ O).card := by
  have hd : Disjoint (K \ O) (T \ (K ∪ O)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hx).1))
  rw [← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_sdiff.mpr ⟨hK (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
  · exact Finset.mem_sdiff.mpr ⟨hT (Finset.mem_sdiff.mp h).1,
      fun hO => (Finset.mem_sdiff.mp h).2 (Finset.mem_union.mpr (Or.inr hO))⟩

theorem fill_via_crossing_into_occupied_component
    {Γ : Set α} {a : α} (ha : a ∈ Γ) (hc : IsSingleCycle A a)
    {u v : Q} (hu : u ∉ movedSet A a) (hv : v ∈ movedSet A a) (hne : u ≠ v)
    (W K O : Finset Q) (hK : K ⊆ W) (hT : movedSet A a ⊆ W)
    (hEnter : ∃ x ∈ movedSet A a, x ∈ K)
    (hInside : ∀ z ∈ K, u ≠ z → ∃ w : List α, WordIn Γ w ∧
       w.length ≤ 4 * (K \ O).card ∧ A.eval u w ∈ O ∧ A.eval z w ∈ O)
    (hSolo : ∃ w : List α, WordIn {b ∈ Γ | movedSet A b ⊆ K} w ∧
       w.length ≤ (K \ O).card ∧ A.eval u w ∈ O) :
    ∃ w : List α, WordIn Γ w ∧ w.length ≤ 4 * (W \ O).card ∧
      A.eval u w ∈ O ∧ A.eval v w ∈ O := by
  obtain ⟨j, hj, hz⟩ := exists_short_first_hit A hc hv (K ∪ O) (by
    obtain ⟨x, hx, hxK⟩ := hEnter
    exact ⟨x, hx, Finset.mem_union.mpr (Or.inl hxK)⟩)
  let pre := List.replicate j a
  let z := iterStep A a j v
  have hPrep : A.eval u pre = u := (eval_replicate A a j u).trans
    (iterStep_eq_self_of_not_mem_movedSet A hu j)
  have hzEval : A.eval v pre = z := eval_replicate A a j v
  have hPre : WordIn Γ pre := wordIn_replicate ha j
  have hDistinct : u ≠ z := by
    intro h
    apply hne
    exact (bijective_eval_of_singleCycle (w := pre) (A := A) (by
      intro b hb
      rw [List.eq_of_mem_replicate hb]
      exact hc)).1 (hPrep.trans (h.trans hzEval.symm))
  have hb := hole_charge_le W K (movedSet A a) O hK hT
  by_cases hzK : z ∈ K
  · obtain ⟨w, hw, hwLen, hwU, hwZ⟩ := hInside z hzK hDistinct
    refine ⟨pre ++ w, wordIn_append hPre hw, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate]
      omega
    · rwa [Automaton.eval_append, hPrep]
    · rwa [Automaton.eval_append, hzEval]
  · have hzO : z ∈ O := (Finset.mem_union.mp hz).resolve_left hzK
    obtain ⟨w, hw, hwLen, hwU⟩ := hSolo
    have hFix : A.eval z w = z := by
      apply eval_eq_guard_of_avoiding_word A (Γ := Γ)
      intro b hb
      exact ⟨(hw b hb).1, fun h => hzK ((hw b hb).2 h)⟩
    refine ⟨pre ++ w, wordIn_append hPre (fun b hb => (hw b hb).1), ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate]
      omega
    · rwa [Automaton.eval_append, hPrep]
    · rwa [Automaton.eval_append, hzEval, hFix]

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

/-- A cycle family on a finite carrier inside the original automaton. -/
structure SupportedCycleFamily (W : Finset Q) (Γ : Set α) : Prop where
  singleCycle : ∀ a ∈ Γ, IsSingleCycle A a
  support_le : ∀ a ∈ Γ, movedSet A a ⊆ W
  covered : ∀ q ∈ W, ∃ a ∈ Γ, q ∈ movedSet A a
  coincide : ∀ a ∈ Γ, ∀ b ∈ Γ,
      0 < (movedSet A a ∩ movedSet A b).card →
        (∃ qa ∈ movedSet A a ∩ movedSet A b,
          movedSet A a ∩ movedSet A b =
            cycleArc A a qa (movedSet A a ∩ movedSet A b).card) ∧
        (∃ qb ∈ movedSet A a ∩ movedSet A b,
          movedSet A a ∩ movedSet A b =
            cycleArc A b qb (movedSet A a ∩ movedSet A b).card)
  connected : ∀ x ∈ W, ∀ y ∈ W, ∃ w : List α, WordIn Γ w ∧ A.eval x w = y

theorem HasCoincidingCycles.supported_univ {Γ : Set α}
    (h : HasCoincidingCycles A Γ) (hn : 2 ≤ Fintype.card Q) :
    SupportedCycleFamily A Finset.univ Γ := by
  refine ⟨h.singleCycle, ?_, ?_, h.coincide, ?_⟩
  · intro _ _ q _
    exact Finset.mem_univ q
  · intro q _
    have hu : 1 < (Finset.univ : Finset Q).card := by rw [Finset.card_univ]; omega
    obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp hu
    obtain ⟨z, hz⟩ : ∃ z : Q, z ≠ q := by
      by_cases he : x = q
      · exact ⟨y, fun hEq => hxy (he.trans hEq.symm)⟩
      · exact ⟨x, he⟩
    obtain ⟨w, hw, he⟩ := h.stronglyConnected q z
    by_contra hnq
    have hStay : ∀ w : List α, WordIn Γ w → A.eval q w = q := by
      intro w hw
      induction w with
      | nil => rfl
      | cons a w ih =>
        have ha := hw a List.mem_cons_self
        have hf : q ∉ movedSet A a := fun hq => hnq ⟨a, ha, hq⟩
        rw [Automaton.eval_cons, step_eq_self_of_not_mem_movedSet A hf]
        exact ih (fun b hb => hw b (List.mem_cons_of_mem a hb))
    exact hz (he.symm.trans (hStay w hw))
  · exact fun x _ y _ => h.stronglyConnected x y

theorem SupportedCycleFamily.eval_mem {W : Finset Q} {Γ : Set α}
    (h : SupportedCycleFamily A W Γ) {w : List α} (hw : WordIn Γ w)
    {x : Q} (hx : x ∈ W) :
    A.eval x w ∈ W := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih =>
    have ha := hw a List.mem_cons_self
    rw [Automaton.eval_cons]
    apply ih (fun b hb => hw b (List.mem_cons_of_mem a hb))
    by_cases hMove : x ∈ movedSet A a
    · exact h.support_le a ha ((h.singleCycle a ha).step_mem_of_mem hMove)
    · rwa [step_eq_self_of_not_mem_movedSet A hMove]

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

def interiorLetters (Γ : Set α) (K : Finset Q) : Set α :=
  {a ∈ Γ | movedSet A a ⊆ K}

theorem interior_connected_on_guard_component
    {Γ : Set α} (hΓ : ∀ a ∈ Γ, IsSingleCycle A a)
    {g u x y : Q} (K : Finset Q)
    (hK : ∀ z, z ∈ K ↔ z ∈ guardReach A Γ g u) (hx : x ∈ K) (hy : y ∈ K) :
    ∃ w : List α, WordIn (interiorLetters A Γ K) w ∧ A.eval x w = y := by
  have walk : ∀ z ∈ K, ∃ w : List α, WordIn (interiorLetters A Γ K) w ∧ A.eval u w = z := by
    intro z hz
    obtain ⟨w, hw, he⟩ := (hK z).mp hz
    obtain ⟨v, hv, _, hve⟩ := avoiding_word_supports_inside_component A hΓ hw
    exact ⟨v, fun a ha => ⟨(hv a ha).1, fun q hq => (hK q).mpr ((hv a ha).2 q hq)⟩,
      hve.trans he⟩
  obtain ⟨wx, hwx, hex⟩ := walk x hx
  obtain ⟨wy, hwy, hey⟩ := walk y hy
  obtain ⟨v, hv, hve⟩ := reverse_reachable_singleCycles A (fun a ha => hΓ a ha.1) hwx u
  rw [hex] at hve
  exact ⟨v ++ wy, wordIn_append hv hwy, by rwa [Automaton.eval_append, hve]⟩

theorem SupportedCycleFamily.interior_on_guard_component
    {Γ : Set α} {W K : Finset Q} (h : SupportedCycleFamily A W Γ)
    {g u : Q} (hK : ∀ z, z ∈ K ↔ z ∈ guardReach A Γ g u)
    (hTwo : 2 ≤ K.card) :
    SupportedCycleFamily A K (interiorLetters A Γ K) := by
  have hc : ∀ x ∈ K, ∀ y ∈ K,
      ∃ w : List α, WordIn (interiorLetters A Γ K) w ∧ A.eval x w = y :=
    fun _ hx _ hy => interior_connected_on_guard_component A h.singleCycle K hK hx hy
  refine ⟨fun a ha => h.singleCycle a ha.1, fun _ ha => ha.2, ?_,
    fun a ha b hb => h.coincide a ha.1 b hb.1, hc⟩
  intro x hx
  classical
  have hErase : 0 < (K.erase x).card := by
    rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hErase
  obtain ⟨w, hw, he⟩ := hc x hx y (Finset.mem_erase.mp hy).2
  by_contra hNo
  have hFix : A.eval x w = x := by
    apply eval_eq_guard_of_avoiding_word A (Γ := interiorLetters A Γ K)
    intro a ha
    exact ⟨hw a ha, fun hMove => hNo ⟨a, hw a ha, hMove⟩⟩
  exact (Finset.mem_erase.mp hy).1 (he.symm.trans hFix)

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem guard_not_reach
    {Γ : Set α} (hΓ : ∀ a ∈ Γ, IsSingleCycle A a)
    {g u : Q} (hne : u ≠ g) : g ∉ guardReach A Γ g u := by
  rintro ⟨w, hw, he⟩
  have hg := eval_eq_guard_of_avoiding_word A hw
  exact hne ((bijective_eval_of_singleCycle (A := A) (fun b hb => hΓ b (hw b hb).1)).1
    (he.trans hg.symm))

theorem SupportedCycleFamily.guard_component_card_lt
    {Γ : Set α} {W K : Finset Q} (h : SupportedCycleFamily A W Γ)
    {g u : Q} (hg : g ∈ W) (hu : u ∈ W) (hne : u ≠ g)
    (hK : ∀ z, z ∈ K ↔ z ∈ guardReach A Γ g u) :
    K.card < W.card := by
  have hSub : K ⊆ W := by
    intro x hx
    obtain ⟨w, hw, he⟩ := (hK x).mp hx
    exact he ▸ h.eval_mem A (fun b hb => (hw b hb).1) hu
  have hnot : g ∉ K := fun hgK => guard_not_reach A h.singleCycle hne ((hK g).mp hgK)
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hSub, fun he => hnot (he.symm ▸ hg)⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem SupportedCycleFamily.exists_crossing_support
    {Γ : Set α} {W K : Finset Q} (h : SupportedCycleFamily A W Γ)
    {u g : Q} (hu : u ∈ W) (hg : g ∈ W) (huK : u ∈ K) (hgK : g ∉ K) :
    ∃ a ∈ Γ, (∃ x ∈ movedSet A a, x ∈ K) ∧ (∃ y ∈ movedSet A a, y ∉ K) := by
  classical
  by_contra hn
  have hStep : ∀ a ∈ Γ, ∀ x ∈ K, A.step x a ∈ K := by
    intro a ha x hx
    by_cases hxA : x ∈ movedSet A a
    · by_contra hOut
      exact hn ⟨a, ha, ⟨x, hxA, hx⟩, ⟨A.step x a, (h.singleCycle a ha).step_mem_of_mem hxA, hOut⟩⟩
    · rwa [step_eq_self_of_not_mem_movedSet A hxA]
  have hEval : ∀ w : List α, WordIn Γ w → ∀ x ∈ K, A.eval x w ∈ K := by
    intro w
    induction w with
    | nil => exact fun _ _ hx => hx
    | cons a w ih =>
      intro hw x hx
      rw [Automaton.eval_cons]
      exact ih (fun b hb => hw b (List.mem_cons_of_mem a hb)) _
        (hStep a (hw a List.mem_cons_self) x hx)
  obtain ⟨w, hw, he⟩ := h.connected u hu g hg
  exact hgK (he ▸ hEval w hw u huK)

theorem SupportedCycleFamily.guard_component_has_crossing
    {Γ : Set α} {W K : Finset Q} (h : SupportedCycleFamily A W Γ)
    {u g : Q} (hu : u ∈ W) (hg : g ∈ W) (hne : u ≠ g)
    (hK : ∀ z, z ∈ K ↔ z ∈ guardReach A Γ g u) :
    ∃ a ∈ Γ, g ∈ movedSet A a ∧ (∃ x ∈ movedSet A a, x ∈ K) := by
  have huK := (hK u).mpr (guardReach_mem_self A Γ g u)
  have hgK : g ∉ K := fun hgK' => guard_not_reach A h.singleCycle hne ((hK g).mp hgK')
  obtain ⟨a, ha, ⟨x, hxA, hx⟩, ⟨y, hyA, hy⟩⟩ := h.exists_crossing_support A hu hg huK hgK
  refine ⟨a, ha, guardReach_crossing_support A (h.singleCycle a ha) ha ((hK x).mp hx)
      (fun hy' => hy ((hK y).mpr hy')) hxA hyA, x, hxA, hx⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

def IncomparableCycleSupports (Γ : Set α) : Prop :=
  ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → ¬ movedSet A a ⊆ movedSet A b

def SupportedPairFill (W : Finset Q) (Γ : Set α) (O : Finset Q) (p q : Q) : Prop :=
  ∃ w : List α, WordIn Γ w ∧ w.length ≤ 4 * (W \ O).card ∧
    A.eval p w ∈ O ∧ A.eval q w ∈ O

def TwoCycleHoleFill : Prop :=
  ∀ {a b : α}, TwoCycleSetup A a b → ∀ (O : Finset Q) (p q : Q),
    p ∈ movedSet A a ∪ movedSet A b → q ∈ movedSet A a ∪ movedSet A b →
    p ≠ q → 2 ≤ (O ∩ (movedSet A a ∪ movedSet A b)).card →
    SupportedPairFill A (movedSet A a ∪ movedSet A b) ({a,b} : Set α) O p q

omit [Fintype Q] in
theorem SupportedPairFill.mono_carrier_alphabet
    {W W' O : Finset Q} {Γ Γ' : Set α} {p q : Q}
    (h : SupportedPairFill A W Γ O p q) (hW : W ⊆ W') (hΓ : Γ ⊆ Γ') :
    SupportedPairFill A W' Γ' O p q := by
  obtain ⟨w, hw, hl, hp, hq⟩ := h
  refine ⟨w, fun a ha => hΓ (hw a ha), ?_, hp, hq⟩
  have hSub : W \ O ⊆ W' \ O := fun _ hx =>
    Finset.mem_sdiff.mpr ⟨hW (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  have hCard := Finset.card_le_card hSub
  omega

noncomputable def SupportedCycleFamily.twoCycleSetup
    {Γ : Set α} {W : Finset Q} (h : SupportedCycleFamily A W Γ)
    (hMax : IncomparableCycleSupports A Γ)
    {a b : α} (ha : a ∈ Γ) (hb : b ∈ Γ) (hab : a ≠ b)
    (hInter : (movedSet A a ∩ movedSet A b).Nonempty) :
    TwoCycleSetup A a b := by
  classical
  let A' := movedSet A a
  let B' := movedSet A b
  let pair := h.coincide a ha b hb (Finset.card_pos.mpr hInter)
  refine ⟨h.singleCycle a ha, h.singleCycle b hb,
    Classical.choose pair.1, (Classical.choose_spec pair.1).1, (Classical.choose_spec pair.1).2,
    Classical.choose pair.2, (Classical.choose_spec pair.2).1, (Classical.choose_spec pair.2).2,
    ?_, ?_⟩
  · by_contra hn
    apply hMax a ha b hb hab
    intro x hx
    by_contra hxb
    exact hn ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxb⟩⟩
  · by_contra hn
    apply hMax b hb a ha hab.symm
    intro x hx
    by_contra hxa
    exact hn ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxa⟩⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem SupportedCycleFamily.shortestIntoWithin
    {Γ : Set α} {W : Finset Q} (h : SupportedCycleFamily A W Γ)
    {u : Q} (hu : u ∈ W) (O : Finset Q) (hO : (W ∩ O).Nonempty) :
    ∃ w : List α, WordIn Γ w ∧ w.length ≤ (W \ O).card ∧ A.eval u w ∈ O := by
  obtain ⟨v, hv⟩ := hO
  obtain ⟨w, hw, he⟩ := h.connected u hu v (Finset.mem_inter.mp hv).1
  obtain ⟨z, hz⟩ := exists_shortestInto A (Γ := Γ) (G := {x | x ∈ O}) (x := u)
    ⟨w, hw, he.symm ▸ (Finset.mem_inter.mp hv).2⟩
  refine ⟨z, hz.1, shortestInto_length_le_of_sources_subset A (W \ O) hz ?_, hz.2.1⟩
  intro x hx
  obtain ⟨first, a, rest, hDest, hEval⟩ := (wordSources_mem_iff A u x z).mp hx
  have hFirst : WordIn Γ first := fun b hb => hz.1 b
    (hDest ▸ List.mem_append_left (a :: rest) hb)
  exact Finset.mem_sdiff.mpr ⟨hEval ▸ h.eval_mem A hFirst hu,
    shortestInto_sources_not_good A hz hx⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem fill_mixed_of_atLeastTwo_in_guard_component
    {Γ : Set α} {W K O : Finset Q} (h : SupportedCycleFamily A W Γ)
    (hMax : IncomparableCycleSupports A Γ) (hTwoCycle : TwoCycleHoleFill A)
    {u v : Q} (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v)
    (hMixed : ∀ a ∈ Γ, u ∈ movedSet A a → v ∉ movedSet A a)
    (hK : ∀ z, z ∈ K ↔ z ∈ guardReach A Γ v u)
    (hO : 2 ≤ (O ∩ K).card)
    (ih : ∀ (W' : Finset Q) (Γ' : Set α), W'.card < W.card →
      SupportedCycleFamily A W' Γ' → IncomparableCycleSupports A Γ' →
      (∀ b ∈ Γ', movedSet A b ≠ W') →
      ∀ x ∈ W', ∀ y ∈ W', x ≠ y → 2 ≤ (O ∩ W').card →
        SupportedPairFill A W' Γ' O x y) :
    SupportedPairFill A W Γ O u v := by
  classical
  have hKSub : K ⊆ W := by
    intro x hx
    obtain ⟨w, hw, he⟩ := (hK x).mp hx
    exact he ▸ h.eval_mem A (fun b hb => (hw b hb).1) hu
  have huK : u ∈ K := (hK u).mpr (guardReach_mem_self A Γ v u)
  obtain ⟨a, ha, hva, x, hxA, hxK⟩ := h.guard_component_has_crossing A hu hv hne hK
  have hua : u ∉ movedSet A a := fun hU => hMixed a ha hU hva
  by_cases hFull : ∃ b ∈ interiorLetters A Γ K, movedSet A b = K
  · obtain ⟨b, hb, hbK⟩ := hFull
    have hab : a ≠ b := by
      intro he
      exact hua (he.symm ▸ (hbK.symm ▸ huK))
    have hInter : (movedSet A a ∩ movedSet A b).Nonempty :=
      ⟨x, Finset.mem_inter.mpr ⟨hxA, hbK.symm ▸ hxK⟩⟩
    have hs := h.twoCycleSetup A hMax ha hb.1 hab hInter
    have hCard : 2 ≤ (O ∩ (movedSet A a ∪ movedSet A b)).card := by
      apply hO.trans
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hzO, hzK⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_inter.mpr ⟨hzO, Finset.mem_union.mpr (Or.inr (hbK.symm ▸ hzK))⟩
    have hf := hTwoCycle hs O u v
      (Finset.mem_union.mpr (Or.inr (hbK.symm ▸ huK)))
      (Finset.mem_union.mpr (Or.inl hva)) hne hCard
    apply hf.mono_carrier_alphabet A
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact h.support_le a ha hz
      · exact h.support_le b hb.1 hz
    · intro c hc
      rcases (show c = a ∨ c = b by simpa using hc) with rfl | rfl
      · exact ha
      · exact hb.1
  · have hTwoK : 2 ≤ K.card := hO.trans (Finset.card_le_card Finset.inter_subset_right)
    have hInside := h.interior_on_guard_component A hK hTwoK
    have hSmall := h.guard_component_card_lt A hv hu hne hK
    have hMaxIn : IncomparableCycleSupports A (interiorLetters A Γ K) :=
      fun a ha b hb hab => hMax a ha.1 b hb.1 hab
    have hProp : ∀ b ∈ interiorLetters A Γ K, movedSet A b ≠ K :=
      fun b hb he => hFull ⟨b, hb, he⟩
    have hSolo := hInside.shortestIntoWithin A huK O
      (Finset.card_pos.mp (by rw [Finset.inter_comm]; omega))
    apply fill_via_crossing_into_occupied_component A ha (h.singleCycle a ha) hua hva hne
      W K O hKSub (h.support_le a ha) ⟨x, hxA, hxK⟩ ?_ hSolo
    intro z hz hne'
    have hf := ih K (interiorLetters A Γ K) hSmall hInside hMaxIn hProp u huK z hz hne' hO
    exact hf.mono_carrier_alphabet A (fun _ hz => hz) (fun _ ha => ha.1)

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem SupportedCycleFamily.exterior_on_guard_component
    {Γ : Set α} {W E : Finset Q} (h : SupportedCycleFamily A W Γ)
    {g u : Q} (hg : g ∈ W)
    (hE : ∀ x, x ∈ E ↔ ∃ a ∈ exteriorLetters A Γ (guardReach A Γ g u), x ∈ movedSet A a) :
    SupportedCycleFamily A E (exteriorLetters A Γ (guardReach A Γ g u)) := by
  refine ⟨fun a ha => h.singleCycle a ha.1, ?_, fun x hx => (hE x).mp hx,
    fun a ha b hb => h.coincide a ha.1 b hb.1, ?_⟩
  · exact fun a ha x hx => (hE x).mpr ⟨a, ha, hx⟩
  have toGuard : ∀ x ∈ E, ∃ w : List α,
      WordIn (exteriorLetters A Γ (guardReach A Γ g u)) w ∧ A.eval x w = g := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := (hE x).mp hx
    by_cases hxin : x ∈ guardReach A Γ g u
    · have hKeep := ha
      obtain ⟨haΓ, y, hya, hy⟩ := ha
      have hga := guardReach_crossing_support A (h.singleCycle a haΓ) haΓ hxin hy hxa hya
      obtain ⟨i, _, hi⟩ := (h.singleCycle a haΓ).exists_lt_iterStep_eq hxa hga
      exact ⟨List.replicate i a, wordIn_replicate hKeep i, (eval_replicate A a i x).trans hi⟩
    · obtain ⟨w, hw, he⟩ := h.connected x (h.support_le a ha.1 hxa) g hg
      exact exterior_reaches_guard A h.singleCycle _ rfl hxin hw he
  intro x hx y hy
  obtain ⟨wx, hwx, hex⟩ := toGuard x hx
  obtain ⟨wy, hwy, hey⟩ := toGuard y hy
  obtain ⟨z, hz, hez⟩ := reverse_reachable_singleCycles A
    (fun a ha => h.singleCycle a ha.1) hwy y
  rw [hey] at hez
  exact ⟨wx ++ z, wordIn_append hwx hz, by rwa [Automaton.eval_append, hex]⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem fill_mixed_of_empty_guard_in_exterior
    {Γ : Set α} {W E O : Finset Q} (h : SupportedCycleFamily A W Γ)
    {u v : Q} (hu : u ∈ W) (_hv : v ∈ W) (_hne : u ≠ v)
    (hEmpty : ∀ x ∈ guardReach A Γ v u, x ∉ O)
    (hE : ∀ x, x ∈ E ↔ ∃ a ∈ exteriorLetters A Γ (guardReach A Γ v u), x ∈ movedSet A a)
    (hHit : ∃ x ∈ E, x ∈ guardReach A Γ v u)
    (hAfter : ∀ x ∈ E, x ∈ guardReach A Γ v u →
       SupportedPairFill A E (exteriorLetters A Γ (guardReach A Γ v u)) O x v) :
    SupportedPairFill A W Γ O u v := by
  let Γ₁ : Set α := {a ∈ Γ | v ∉ movedSet A a}
  obtain ⟨w, hw⟩ := exists_shortestInto A (Γ := Γ₁) (G := {x | x ∈ E}) (x := u) (by
    obtain ⟨x, hx, hxU⟩ := hHit
    obtain ⟨z, hz, he⟩ := hxU
    exact ⟨z, hz, he.symm ▸ hx⟩)
  have hzU : A.eval u w ∈ guardReach A Γ v u := ⟨w, hw.1, rfl⟩
  obtain ⟨z, hzw, hzL, hz1, hz2⟩ := hAfter _ hw.2.1 hzU
  have hwBound : w.length ≤ ((W \ E) \ O).card := by
    apply shortestInto_length_le_of_sources_subset A ((W \ E) \ O) hw
    intro x hx
    obtain ⟨first, a, rest, hDecomp, hEval⟩ := (wordSources_mem_iff A u x w).mp hx
    have hFirst : WordIn Γ₁ first := fun b hb => hw.1 b
      (hDecomp ▸ List.mem_append_left (a :: rest) hb)
    have hxW : x ∈ W := hEval ▸ h.eval_mem A (fun b hb => (hFirst b hb).1) hu
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxW,
      shortestInto_sources_not_good A hw hx⟩, hEmpty x ⟨first,hFirst,hEval⟩⟩
  have hEW : E ⊆ W := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := (hE x).mp hx
    exact h.support_le a ha.1 hxa
  have hb := hole_charge_le W E W O hEW (fun _ hx => hx)
  have hSet : W \ (E ∪ O) = (W \ E) \ O := by
    ext x
    by_cases hw : x ∈ W <;> by_cases he : x ∈ E <;> by_cases ho : x ∈ O <;> simp [hw,he,ho]
  rw [hSet] at hb
  refine ⟨w ++ z, wordIn_append (fun a ha => (hw.1 a ha).1) (fun a ha => (hzw a ha).1),
    ?_, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · rwa [Automaton.eval_append]
  · rwa [Automaton.eval_append, eval_eq_guard_of_avoiding_word A hw.1]

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem word_endpoint_in_moved_support_of_ne {Γ : Set α}
    (hΓ : ∀ a ∈ Γ, IsSingleCycle A a) {w : List α}
    (hw : WordIn Γ w) {u : Q} (hne : A.eval u w ≠ u) :
    ∃ b ∈ Γ, A.eval u w ∈ movedSet A b := by
  induction w generalizing u with
  | nil => exact False.elim (hne rfl)
  | cons a w ih =>
    have ha := hw a List.mem_cons_self
    have hTail : WordIn Γ w := fun b hb => hw b (List.mem_cons_of_mem a hb)
    rw [Automaton.eval_cons] at hne ⊢
    by_cases he : A.eval (A.step u a) w = A.step u a
    · have hu : u ∈ movedSet A a := by
        by_contra hnu
        exact hne (he.trans (step_eq_self_of_not_mem_movedSet A hnu))
      exact ⟨a, ha, he.symm ▸ (hΓ a ha).step_mem_of_mem hu⟩
    · exact ih hTail he

def guardFrontier (Γ : Set α) (a : α) : Set Q :=
  {x | ∃ b ∈ Γ, b ≠ a ∧ x ∈ movedSet A b ∧
    (movedSet A a ∩ movedSet A b).Nonempty}

theorem mem_frontier_of_guardReach_of_mem_support {Γ : Set α}
    (hΓ : ∀ a ∈ Γ, IsSingleCycle A a) {a : α} {g u x : Q}
    (hga : g ∈ movedSet A a) (hua : u ∉ movedSet A a)
    (hx : x ∈ guardReach A Γ g u) (hxa : x ∈ movedSet A a) :
    x ∈ guardFrontier A Γ a := by
  obtain ⟨w, hw, he⟩ := hx
  have hne : A.eval u w ≠ u := fun h => hua ((he.symm.trans h) ▸ hxa)
  obtain ⟨b, hb, hxb⟩ := word_endpoint_in_moved_support_of_ne A
    (fun a ha => hΓ a ha.1) hw hne
  have hba : b ≠ a := fun hEq => hb.2 (hEq.symm ▸ hga)
  rw [he] at hxb
  exact ⟨b, hb.1, hba, hxb, x, Finset.mem_inter.mpr ⟨hxa,hxb⟩⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem fill_empty_guard_single_exterior
    {Γ : Set α} {W O : Finset Q} (h : SupportedCycleFamily A W Γ)
    (hMax : IncomparableCycleSupports A Γ) (hTwo : TwoCycleHoleFill A)
    {u v : Q} (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v)
    (hMixed : ∀ a ∈ Γ, u ∈ movedSet A a → v ∉ movedSet A a)
    (hO : 2 ≤ (O ∩ W).card)
    (hEmpty : ∀ x ∈ guardReach A Γ v u, x ∉ O)
    {a : α} (haExt : a ∈ exteriorLetters A Γ (guardReach A Γ v u))
    (hOnly : ∀ b ∈ exteriorLetters A Γ (guardReach A Γ v u), b = a) :
    SupportedPairFill A W Γ O u v := by
  classical
  let K := Finset.univ.filter (fun x => x ∈ guardReach A Γ v u)
  have hK : ∀ x, x ∈ K ↔ x ∈ guardReach A Γ v u := by intro x; simp [K]
  obtain ⟨c, hc, hvc, x, hxC, hxK⟩ := h.guard_component_has_crossing A hu hv hne hK
  have hce : c ∈ exteriorLetters A Γ (guardReach A Γ v u) :=
    ⟨hc, v, hvc, guard_not_reach A h.singleCycle hne⟩
  have hca := hOnly c hce
  have hva : v ∈ movedSet A a := hca ▸ hvc
  have hua : u ∉ movedSet A a := fun hh => hMixed a haExt.1 hh hva
  have hxA : x ∈ movedSet A a := hca ▸ hxC
  have hxF := mem_frontier_of_guardReach_of_mem_support A h.singleCycle hva hua ((hK x).mp hxK) hxA
  obtain ⟨w, hw⟩ := exists_shortestInto A (Γ := {b ∈ Γ | v ∉ movedSet A b})
    (G := guardFrontier A Γ a) (x := u) (by
      obtain ⟨z, hz, he⟩ := (hK x).mp hxK
      exact ⟨z, hz, he.symm ▸ hxF⟩)
  obtain ⟨b, hb, hba, hzb, hInter⟩ := hw.2.1
  let E := movedSet A a ∪ movedSet A b
  have hEW : E ⊆ W := by
    intro z hz
    rcases Finset.mem_union.mp hz with ha | hc
    · exact h.support_le a haExt.1 ha
    · exact h.support_le b hb hc
  have hCard : 2 ≤ (O ∩ E).card := by
    apply hO.trans
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyO, hyW⟩ := Finset.mem_inter.mp hy
    obtain ⟨d, hd, hyd⟩ := h.covered y hyW
    have hdA := hOnly d ⟨hd,y,hyd,fun hh => hEmpty y hh hyO⟩
    exact Finset.mem_inter.mpr ⟨hyO, Finset.mem_union.mpr (Or.inl (hdA ▸ hyd))⟩
  have hDiff : A.eval u w ≠ v := fun he =>
    guard_not_reach A h.singleCycle hne ⟨w, hw.1, he⟩
  have hs := h.twoCycleSetup A hMax haExt.1 hb hba.symm hInter
  obtain ⟨t, ht, htL, htu, htv⟩ := hTwo hs O (A.eval u w) v
    (Finset.mem_union.mpr (Or.inr hzb)) (Finset.mem_union.mpr (Or.inl hva)) hDiff hCard
  have hwL : w.length ≤ (W \ (E ∪ O)).card := by
    apply shortestInto_length_le_of_sources_subset A (W \ (E ∪ O)) hw
    intro y hy
    obtain ⟨pre, d, post, hDecomp, hEval⟩ := (wordSources_mem_iff A u y w).mp hy
    have hPre : WordIn {b ∈ Γ | v ∉ movedSet A b} pre := fun d hd =>
      hw.1 d (hDecomp ▸ List.mem_append_left (_ :: post) hd)
    have hyU : y ∈ guardReach A Γ v u := ⟨pre,hPre,hEval⟩
    have hyW : y ∈ W := hEval ▸ h.eval_mem A (fun d hd => (hPre d hd).1) hu
    have hNoF := shortestInto_sources_not_good A hw hy
    have hNoA : y ∉ movedSet A a := fun hya =>
      hNoF (mem_frontier_of_guardReach_of_mem_support A h.singleCycle hva hua hyU hya)
    have hNoB : y ∉ movedSet A b := fun hyb => hNoF ⟨b,hb,hba,hyb,hInter⟩
    exact Finset.mem_sdiff.mpr ⟨hyW, fun hE' => by
      rcases Finset.mem_union.mp hE' with hh | ho
      · exact (Finset.mem_union.mp hh).elim hNoA hNoB
      · exact hEmpty y hyU ho⟩
  have htL' : t.length ≤ 4 * (E \ O).card := htL
  have hCharge := hole_charge_le W E W O hEW (fun _ hx => hx)
  refine ⟨w ++ t, wordIn_append (fun b hb => (hw.1 b hb).1) ?_, ?_, ?_, ?_⟩
  · intro d hd
    rcases (show d = a ∨ d = b by simpa using ht d hd) with rfl | rfl
    · exact haExt.1
    · exact hb
  · rw [List.length_append]
    omega
  · rwa [Automaton.eval_append]
  · rwa [Automaton.eval_append, eval_eq_guard_of_avoiding_word A hw.1]

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

def SameSupportHoleFill : Prop :=
  ∀ {Γ : Set α} {W : Finset Q}, SupportedCycleFamily A W Γ →
    IncomparableCycleSupports A Γ → (∀ a ∈ Γ, movedSet A a ≠ W) →
    ∀ (O : Finset Q) (p q : Q), p ≠ q → 2 ≤ (O ∩ W).card →
      (∃ a ∈ Γ, p ∈ movedSet A a ∧ q ∈ movedSet A a) →
      SupportedPairFill A W Γ O p q

theorem fill_mixed_of_empty_guard_component
    {Γ : Set α} {W O : Finset Q} (h : SupportedCycleFamily A W Γ)
    (hMax : IncomparableCycleSupports A Γ) (hTwo : TwoCycleHoleFill A)
    (hSame : SameSupportHoleFill A)
    {u v : Q} (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v)
    (hMixed : ∀ a ∈ Γ, u ∈ movedSet A a → v ∉ movedSet A a)
    (hO : 2 ≤ (O ∩ W).card)
    (hEmpty : ∀ x ∈ guardReach A Γ v u, x ∉ O) :
    SupportedPairFill A W Γ O u v := by
  classical
  let K := Finset.univ.filter (fun x => x ∈ guardReach A Γ v u)
  have hK : ∀ x, x ∈ K ↔ x ∈ guardReach A Γ v u := by intro x; simp [K]
  let Δ := exteriorLetters A Γ (guardReach A Γ v u)
  let E := Finset.univ.filter (fun x => ∃ a ∈ Δ, x ∈ movedSet A a)
  have hE : ∀ x, x ∈ E ↔ ∃ a ∈ Δ, x ∈ movedSet A a := by intro x; simp [E]
  have hOut := h.exterior_on_guard_component A hv hE
  by_cases hFull : ∃ a ∈ Δ, movedSet A a = E
  · obtain ⟨a, ha, he⟩ := hFull
    have hOnly : ∀ b ∈ Δ, b = a := by
      intro b hb
      by_contra hne'
      exact hMax b hb.1 a ha.1 hne' (he.symm ▸ hOut.support_le b hb)
    exact fill_empty_guard_single_exterior A h hMax hTwo hu hv hne hMixed hO hEmpty ha hOnly
  · have hMaxOut : IncomparableCycleSupports A Δ :=
      fun a ha b hb hab => hMax a ha.1 b hb.1 hab
    have hProper : ∀ a ∈ Δ, movedSet A a ≠ E := fun a ha he => hFull ⟨a,ha,he⟩
    have hO' : 2 ≤ (O ∩ E).card := by
      apply hO.trans
      apply Finset.card_le_card
      intro y hy
      obtain ⟨hyO, hyW⟩ := Finset.mem_inter.mp hy
      obtain ⟨a, ha, hya⟩ := h.covered y hyW
      exact Finset.mem_inter.mpr ⟨hyO,
        (hE y).mpr ⟨a, ⟨ha, y, hya, fun hh => hEmpty y hh hyO⟩, hya⟩⟩
    obtain ⟨a, ha, hva, x, hxa, hxK⟩ := h.guard_component_has_crossing A hu hv hne hK
    have ha' : a ∈ Δ := ⟨ha, v, hva, guard_not_reach A h.singleCycle hne⟩
    apply fill_mixed_of_empty_guard_in_exterior A h hu hv hne hEmpty hE
      ⟨x, (hE x).mpr ⟨a,ha',hxa⟩, (hK x).mp hxK⟩
    intro y hy hyU
    obtain ⟨b, hb, hyb⟩ := (hE y).mp hy
    obtain ⟨hbΓ, z, hzb, hz⟩ := hb
    have hvb := guardReach_crossing_support A (h.singleCycle b hbΓ) hbΓ hyU hz hyb hzb
    have hyv : y ≠ v := fun he =>
      guard_not_reach A h.singleCycle hne (he ▸ hyU)
    exact hSame hOut hMaxOut hProper O y v hyv hO' ⟨b,⟨hbΓ,z,hzb,hz⟩,hyb,hvb⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem SupportedCycleFamily.guard_components_cover
    {Γ : Set α} {W : Finset Q} (h : SupportedCycleFamily A W Γ)
    {u v x : Q} (hu : u ∈ W) (hxW : x ∈ W)
    (hNo : ∀ a ∈ Γ, u ∈ movedSet A a → v ∉ movedSet A a) :
    x ∈ guardReach A Γ v u ∪ guardReach A Γ u v := by
  let U := guardReach A Γ v u
  let V := guardReach A Γ u v
  have huu : u ∈ U := guardReach_mem_self A Γ v u
  have hvv : v ∈ V := guardReach_mem_self A Γ u v
  have hStep : ∀ a ∈ Γ, ∀ y ∈ U ∪ V, A.step y a ∈ U ∪ V := by
    intro a ha y hy
    by_contra hz
    have hzU : A.step y a ∉ U := fun hz' => hz (Or.inl hz')
    have hzV : A.step y a ∉ V := fun hz' => hz (Or.inr hz')
    have hya : y ∈ movedSet A a := by
      by_contra hny
      exact hz ((step_eq_self_of_not_mem_movedSet A hny).symm ▸ hy)
    have hza := (h.singleCycle a ha).step_mem_of_mem hya
    rcases hy with hyU | hyV
    · have hvA := guardReach_crossing_support A (h.singleCycle a ha) ha hyU hzU hya hza
      have huA := guardReach_crossing_support A (h.singleCycle a ha) ha hvv hzV hvA hza
      exact hNo a ha huA hvA
    · have huA := guardReach_crossing_support A (h.singleCycle a ha) ha hyV hzV hya hza
      have hvA := guardReach_crossing_support A (h.singleCycle a ha) ha huu hzU huA hza
      exact hNo a ha huA hvA
  have walk : ∀ w : List α, WordIn Γ w → ∀ y ∈ U ∪ V, A.eval y w ∈ U ∪ V := by
    intro w
    induction w with
    | nil => exact fun _ _ hy => hy
    | cons a w ih =>
      intro hw y hy
      rw [Automaton.eval_cons]
      exact ih (fun b hb => hw b (List.mem_cons_of_mem a hb)) _ (hStep a (hw a List.mem_cons_self) y hy)
  obtain ⟨w, hw, he⟩ := h.connected u hu x hxW
  exact he ▸ walk w hw u (Or.inl huu)

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem shortestInto_length_le_under_carrier
    {Γ Γ' : Set α} {W O : Finset Q} (h : SupportedCycleFamily A W Γ)
    (hSubΓ : Γ' ⊆ Γ) {x : Q} (hx : x ∈ W)
    {w : List α} (hw : ShortestInto A Γ' {y | y ∈ O} x w) :
    w.length ≤ (W \ O).card := by
  apply shortestInto_length_le_of_sources_subset A (W \ O) hw
  intro y hy
  obtain ⟨first, a, rest, hDest, hEval⟩ := (wordSources_mem_iff A x y w).mp hy
  have hFirst : WordIn Γ first := fun b hb => hSubΓ (hw.1 b
    (hDest ▸ List.mem_append_left (a :: rest) hb))
  exact Finset.mem_sdiff.mpr ⟨hEval ▸ h.eval_mem A hFirst hx,
    shortestInto_sources_not_good A hw hy⟩
theorem fill_of_distinct_unique_guard_occupants_in_carrier
    {Γ : Set α} {W : Finset Q} (hFam : SupportedCycleFamily A W Γ)
    {u v p q : Q} (hu : u ∈ W) (hv : v ∈ W) (O : Finset Q) (hpq : p ≠ q)
    (hp : p ∈ O) (hq : q ∈ O)
    (hpU : p ∈ guardReach A Γ v u) (hqV : q ∈ guardReach A Γ u v)
    (hU : ∀ x ∈ guardReach A Γ v u, x ∈ O → x = p)
    (hV : ∀ x ∈ guardReach A Γ u v, x ∈ O → x = q) :
    ∃ w : List α, WordIn Γ w ∧
      w.length ≤ 2 * (W \ O).card ∧
      A.eval u w ∈ O ∧ A.eval v w ∈ O := by
  let Γ₁ : Set α := {a ∈ Γ | v ∉ movedSet A a}
  let Γ₂ : Set α := {a ∈ Γ | ∀ x ∈ movedSet A a, x ∈ guardReach A Γ u v}
  obtain ⟨w₁, hw₁⟩ := exists_shortestInto A (Γ := Γ₁) (G := {x | x ∈ O}) (x := u) (by
    obtain ⟨w, hw, he⟩ := hpU
    exact ⟨w, hw, he.symm ▸ hp⟩)
  obtain ⟨w₂, hw₂⟩ := exists_shortestInto A (Γ := Γ₂) (G := {x | x ∈ O}) (x := v) (by
    obtain ⟨w, hw, he⟩ := hqV
    obtain ⟨z, hz, _, hze⟩ := avoiding_word_supports_inside_component A hFam.singleCycle hw
    exact ⟨z, hz, by rw [hze, he]; exact hq⟩)
  have he₁ : A.eval u w₁ = p := hU _ ⟨w₁, hw₁.1, rfl⟩ hw₁.2.1
  have hStay₁ : A.eval v w₁ = v := eval_eq_guard_of_avoiding_word A hw₁.1
  have hStay₂ : A.eval p w₂ = p := by
    apply eval_eq_guard_of_avoiding_word A (Γ := Γ)
    intro a ha
    have hIn := hw₂.1 a ha
    exact ⟨hIn.1, fun hMove => hpq (hV p (hIn.2 p hMove) hp)⟩
  have hLen₁ := shortestInto_length_le_under_carrier A hFam (fun _ h => h.1) hu hw₁
  have hLen₂ := shortestInto_length_le_under_carrier A hFam (fun _ h => h.1) hv hw₂
  refine ⟨w₁ ++ w₂, wordIn_append
    (fun a ha => (hw₁.1 a ha).1) (fun a ha => (hw₂.1 a ha).1), ?_, ?_, ?_⟩
  · rw [List.length_append]; omega
  · rwa [Automaton.eval_append, he₁, hStay₂]
  · rw [Automaton.eval_append, hStay₁]
    exact hw₂.2.1

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem supported_all_pairs_of_local_cases (hTwo : TwoCycleHoleFill A)
    (hSame : SameSupportHoleFill A) (O : Finset Q) :
    ∀ (W : Finset Q) (Γ : Set α), SupportedCycleFamily A W Γ →
      IncomparableCycleSupports A Γ → (∀ a ∈ Γ, movedSet A a ≠ W) →
      ∀ p ∈ W, ∀ q ∈ W, p ≠ q → 2 ≤ (O ∩ W).card →
        SupportedPairFill A W Γ O p q := by
  classical
  let P := fun k : ℕ => ∀ (W : Finset Q) (Γ : Set α), W.card = k →
    SupportedCycleFamily A W Γ → IncomparableCycleSupports A Γ →
    (∀ a ∈ Γ, movedSet A a ≠ W) →
    ∀ u ∈ W, ∀ v ∈ W, u ≠ v → 2 ≤ (O ∩ W).card →
      SupportedPairFill A W Γ O u v
  have hP : ∀ k, P k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro W Γ hk h hMax hProper u hu v hv hne hO
      by_cases hCo : ∃ a ∈ Γ, u ∈ movedSet A a ∧ v ∈ movedSet A a
      · exact hSame h hMax hProper O u v hne hO hCo
      have hMixed : ∀ a ∈ Γ, u ∈ movedSet A a → v ∉ movedSet A a :=
        fun a ha hua hva => hCo ⟨a,ha,hua,hva⟩
      have hMixed' : ∀ a ∈ Γ, v ∈ movedSet A a → u ∉ movedSet A a :=
        fun a ha hva hua => hMixed a ha hua hva
      let U := Finset.univ.filter (fun x => x ∈ guardReach A Γ v u)
      let V := Finset.univ.filter (fun x => x ∈ guardReach A Γ u v)
      have hU : ∀ x, x ∈ U ↔ x ∈ guardReach A Γ v u := by intro x; simp [U]
      have hV : ∀ x, x ∈ V ↔ x ∈ guardReach A Γ u v := by intro x; simp [V]
      have hStep : ∀ (W' : Finset Q) (Γ' : Set α), W'.card < W.card →
          SupportedCycleFamily A W' Γ' → IncomparableCycleSupports A Γ' →
          (∀ a ∈ Γ', movedSet A a ≠ W') → ∀ p ∈ W', ∀ q ∈ W',
          p ≠ q → 2 ≤ (O ∩ W').card → SupportedPairFill A W' Γ' O p q := by
        intro W' Γ' hl
        exact ih W'.card (hk ▸ hl) W' Γ' rfl
      by_cases hU2 : 2 ≤ (O ∩ U).card
      · exact fill_mixed_of_atLeastTwo_in_guard_component A h hMax hTwo hu hv hne hMixed hU hU2 hStep
      by_cases hV2 : 2 ≤ (O ∩ V).card
      · obtain ⟨w, hw, hl, h1, h2⟩ :=
          fill_mixed_of_atLeastTwo_in_guard_component A h hMax hTwo hv hu hne.symm hMixed' hV hV2 hStep
        exact ⟨w, hw, hl, h2, h1⟩
      by_cases hUE : (O ∩ U).card = 0
      · have hEmpty : ∀ x ∈ guardReach A Γ v u, x ∉ O := by
          intro x hx ho
          have hMem : x ∈ O ∩ U := Finset.mem_inter.mpr ⟨ho,(hU x).mpr hx⟩
          rw [Finset.card_eq_zero.mp hUE] at hMem
          exact Finset.notMem_empty _ hMem
        exact fill_mixed_of_empty_guard_component A h hMax hTwo hSame hu hv hne hMixed hO hEmpty
      by_cases hVE : (O ∩ V).card = 0
      · have hEmpty : ∀ x ∈ guardReach A Γ u v, x ∉ O := by
          intro x hx ho
          have hMem : x ∈ O ∩ V := Finset.mem_inter.mpr ⟨ho,(hV x).mpr hx⟩
          rw [Finset.card_eq_zero.mp hVE] at hMem
          exact Finset.notMem_empty _ hMem
        obtain ⟨w, hw, hl, h1, h2⟩ :=
          fill_mixed_of_empty_guard_component A h hMax hTwo hSame hv hu hne.symm hMixed' hO hEmpty
        exact ⟨w, hw, hl, h2, h1⟩
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show (O ∩ U).card = 1 by omega)
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (show (O ∩ V).card = 1 by omega)
      have hpMem : p ∈ O ∩ U := by rw [hp]; simp
      have hqMem : q ∈ O ∩ V := by rw [hq]; simp
      have hUniqueU : ∀ x ∈ guardReach A Γ v u, x ∈ O → x = p := by
        intro x hx ho
        have hMem := Finset.mem_inter.mpr ⟨ho,(hU x).mpr hx⟩
        simpa [hp] using hMem
      have hUniqueV : ∀ x ∈ guardReach A Γ u v, x ∈ O → x = q := by
        intro x hx ho
        have hMem := Finset.mem_inter.mpr ⟨ho,(hV x).mpr hx⟩
        simpa [hq] using hMem
      have hpq : p ≠ q := by
        intro he
        have hLe : (O ∩ W).card ≤ 1 := by
          apply Finset.card_le_one.mpr
          have hAll : ∀ x ∈ O ∩ W, x = p := by
            intro x hx
            obtain ⟨ho,hxW⟩ := Finset.mem_inter.mp hx
            rcases h.guard_components_cover A hu hxW hMixed with hxU | hxV
            · exact hUniqueU x hxU ho
            · exact (hUniqueV x hxV ho).trans he.symm
          exact fun x hx y hy => (hAll x hx).trans (hAll y hy).symm
        omega
      obtain ⟨w, hw, hl, h1, h2⟩ := fill_of_distinct_unique_guard_occupants_in_carrier A h
        hu hv O hpq (Finset.mem_inter.mp hpMem).1 (Finset.mem_inter.mp hqMem).1
        ((hU p).mp (Finset.mem_inter.mp hpMem).2) ((hV q).mp (Finset.mem_inter.mp hqMem).2)
        hUniqueU hUniqueV
      exact ⟨w, hw, by omega, h1, h2⟩
  exact fun W Γ => hP W.card W Γ rfl

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem TwoCycleSetup.fill_inter_private {a b : α} (H : TwoCycleSetup A a b)
    {u v : Q} (hu : u ∈ movedSet A a \ movedSet A b)
    (hv : v ∈ movedSet A b) (O : Finset Q)
    (hA : ∃ x ∈ movedSet A a, x ∈ O)
    (hB : ∃ x ∈ movedSet A b, x ∈ O \ movedSet A a) :
    ∃ w : List α, WordIn ({a, b} : Set α) w ∧
      w.length ≤ ((movedSet A b) \ (O \ movedSet A a)).card +
                 ((movedSet A a) \ O).card ∧
      A.eval u w ∈ O ∧ A.eval v w ∈ O := by
  obtain ⟨j, hj, hjO⟩ := exists_short_first_hit A H.hCb hv (O \ movedSet A a) hB
  obtain ⟨i, hi, hiO⟩ := exists_short_first_hit A H.hCa (Finset.mem_sdiff.mp hu).1 O hA
  refine ⟨List.replicate j b ++ List.replicate i a, ?_, ?_, ?_, ?_⟩
  · exact wordIn_append
      (wordIn_replicate (show b ∈ ({a, b} : Set α) by simp) j)
      (wordIn_replicate (show a ∈ ({a, b} : Set α) by simp) i)
  · simpa only [List.length_append, List.length_replicate] using Nat.add_le_add hj hi
  · rw [Automaton.eval_append, eval_replicate, eval_replicate,
      iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hu).2]
    exact hiO
  · rw [Automaton.eval_append, eval_replicate, eval_replicate,
      iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hjO).2]
    exact (Finset.mem_sdiff.mp hjO).1

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem TwoCycleSetup.split_a_to_private_inter {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q) :
    ∃ u ∈ movedSet A a \ movedSet A b, ∃ v ∈ movedSet A a ∩ movedSet A b, ∃ i : ℕ,
      i ≤ max (movedSet A a \ movedSet A b).card (movedSet A a ∩ movedSet A b).card - 1 ∧
      A.image ({p, q} : Finset Q) (List.replicate i a) = {u, v} := by
  by_cases hpb : p ∈ movedSet A b <;> by_cases hqb : q ∈ movedSet A b
  · obtain ⟨u, hu, v, hv, e, hle, he⟩ := H.split_inter_pair
      (Finset.mem_inter.mpr ⟨hp, hpb⟩) (Finset.mem_inter.mpr ⟨hq, hqb⟩) hne
    exact ⟨u, hu, v, hv, e, by omega, he⟩
  · refine ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqb⟩, p, Finset.mem_inter.mpr ⟨hp, hpb⟩, 0,
      by omega, ?_⟩
    rw [image_pair_eq]
    simp [Finset.pair_comm]
  · refine ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpb⟩, q, Finset.mem_inter.mpr ⟨hq, hqb⟩, 0,
      by omega, ?_⟩
    rw [image_pair_eq]
    simp
  · obtain ⟨u, hu, v, hv, e, hle, he⟩ := H.split_sdiff_pair
      (Finset.mem_sdiff.mpr ⟨hp, hpb⟩) (Finset.mem_sdiff.mpr ⟨hq, hqb⟩) hne
    exact ⟨u, hu, v, hv, e, by omega, he⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)
theorem TwoCycleSetup.fill_inside_a_medium_overlap {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q)
    (O : Finset Q) (hA : ∃ x ∈ movedSet A a, x ∈ O)
    (hB : ∃ x ∈ movedSet A b, x ∈ O \ movedSet A a)
    (hk : (movedSet A a ∩ movedSet A b).card ≤ 3 * (movedSet A a \ movedSet A b).card) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4 * (movedSet A a \ O).card + ((movedSet A b \ movedSet A a) \ O).card ∧
      A.image ({p,q} : Finset Q) w ⊆ O := by
  rcases pair_hit_or_cycle_short A H.hCa hp hq O with ⟨i, hi, hpi, hqi⟩ | hShort
  · refine ⟨List.replicate i a, wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) i, ?_, ?_⟩
    · rw [List.length_replicate]; omega
    · rw [image_pair_eq, eval_replicate, eval_replicate]
      exact Finset.insert_subset_iff.mpr ⟨hpi, Finset.singleton_subset_iff.mpr hqi⟩
  · obtain ⟨u, hu, v, hv, i, hi, hImage⟩ := H.split_a_to_private_inter A hp hq hne
    obtain ⟨w, hw, hwLen, huw, hvw⟩ := H.fill_inter_private A hu (Finset.mem_inter.mp hv).2 O hA hB
    refine ⟨List.replicate i a ++ w,
      wordIn_append (wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) i) hw, ?_, ?_⟩
    · have hSet : movedSet A b \ (O \ movedSet A a) =
          (movedSet A a ∩ movedSet A b) ∪ ((movedSet A b \ movedSet A a) \ O) := by
        ext x
        by_cases ha : x ∈ movedSet A a <;> by_cases hb : x ∈ movedSet A b <;>
          by_cases ho : x ∈ O <;> simp [ha,hb,ho]
      have hDis : Disjoint (movedSet A a ∩ movedSet A b)
          ((movedSet A b \ movedSet A a) \ O) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 (Finset.mem_inter.mp hx).1
      rw [hSet, Finset.card_union_of_disjoint hDis] at hwLen
      have ha := H.card_movedSet_a
      rw [List.length_append, List.length_replicate]
      by_cases hCmp : (movedSet A a ∩ movedSet A b).card ≤ (movedSet A a \ movedSet A b).card
      · rw [max_eq_left hCmp] at hi
        omega
      · have hCmp' : (movedSet A a \ movedSet A b).card ≤ (movedSet A a ∩ movedSet A b).card := by omega
        rw [max_eq_right hCmp'] at hi
        omega
    · rw [Automaton.image_append, hImage, image_pair_eq]
      exact Finset.insert_subset_iff.mpr ⟨huw, Finset.singleton_subset_iff.mpr hvw⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem TwoCycleSetup.transfer_pair_from_a_into_b {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 3 * (movedSet A a \ movedSet A b).card ∧
      A.image ({p,q} : Finset Q) w ⊆ movedSet A b := by
  rcases pair_hit_or_cycle_short A H.hCa hp hq (movedSet A b) with ⟨i,hi,hpi,hqi⟩ | hShort
  · refine ⟨List.replicate i a, wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) i, ?_, ?_⟩
    · rw [List.length_replicate]; omega
    · rw [image_pair_eq, eval_replicate, eval_replicate]
      exact Finset.insert_subset_iff.mpr ⟨hpi, Finset.singleton_subset_iff.mpr hqi⟩
  · obtain ⟨u,hu,s,hs,i,hi,he⟩ := H.split_a_to_private_inter A hp hq hne
    obtain ⟨v,hv,t,ht,htL,htE⟩ := H.exit_inter_to_sdiff hu hs
    obtain ⟨j,hj,hjB⟩ := exists_short_first_hit A H.hCa (Finset.mem_sdiff.mp hu).1
      (movedSet A b) ⟨H.qa,(Finset.mem_inter.mp H.hqa).1,(Finset.mem_inter.mp H.hqa).2⟩
    refine ⟨(List.replicate i a ++ t) ++ List.replicate j a,
      wordIn_append (wordIn_append (wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) i) ht)
        (wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) j), ?_, ?_⟩
    · have ha := H.card_movedSet_a
      have hk : (movedSet A a ∩ movedSet A b).card ≤ (movedSet A a \ movedSet A b).card := by omega
      rw [max_eq_left hk] at hi
      simp only [List.length_append, List.length_replicate]
      omega
    · rw [Automaton.image_append, Automaton.image_append, he, htE, image_pair_eq,
        eval_replicate, eval_replicate,
        iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hv).2]
      exact Finset.insert_subset_iff.mpr ⟨hjB, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hv).1⟩

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem exists_short_cyclic_gap {a : α} (hc : IsSingleCycle A a)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q) :
    ∃ d : ℕ, 0 < d ∧ 2 * d ≤ (movedSet A a).card ∧
      (iterStep A a d p = q ∨ iterStep A a d q = p) := by
  obtain ⟨i, hi, he⟩ := hc.exists_lt_iterStep_eq hp hq
  have hpos : 0 < i := by
    by_contra h
    have hi0 : i = 0 := by omega
    subst i
    exact hne he
  by_cases h : 2 * i ≤ (movedSet A a).card
  · exact ⟨i,hpos,h,Or.inl he⟩
  · refine ⟨(movedSet A a).card - i, by omega, by omega, Or.inr ?_⟩
    rw [← he, ← iterStep_add]
    have hd : (movedSet A a).card - i + i = (movedSet A a).card := Nat.sub_add_cancel hi.le
    rw [hd]
    exact hc.iterStep_period p

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem TwoCycleSetup.rotate_to_private_head_from_gap
    {a b : α} (H : TwoCycleSetup A a b) {p q : Q}
    (hq : q ∈ movedSet A a) {d : ℕ} (_hd : 0 < d)
    (hdk : d ≤ (movedSet A a ∩ movedSet A b).card)
    (hGap : iterStep A a d p = q) :
    ∃ e < (movedSet A a).card,
      A.image ({p,q} : Finset Q) (List.replicate e a) =
        {iterStep A a (movedSet A a ∩ movedSet A b).card H.qa,
         iterStep A a ((movedSet A a ∩ movedSet A b).card - d) H.qa} := by
  let k := (movedSet A a ∩ movedSet A b).card
  let z := iterStep A a k H.qa
  let y := iterStep A a (k - d) H.qa
  have hz : z ∈ movedSet A a :=
    H.hCa.iterStep_mem_of_mem (Finset.mem_inter.mp H.hqa).1 k
  obtain ⟨e, he, hEq⟩ := H.hCa.exists_lt_iterStep_eq hq hz
  have hDy : iterStep A a d y = z := by
    dsimp [y,z]
    rw [← iterStep_add]
    have hArith : d + (k - d) = k := by omega
    rw [hArith]
  have hComm : iterStep A a d (iterStep A a e p) = z := by
    rw [← iterStep_add, Nat.add_comm, iterStep_add, hGap, hEq]
  have hInj : Function.Injective (fun p => iterStep A a d p) := by
    have hW : ∀ b ∈ List.replicate d a, IsSingleCycle A b := by
      intro b hb
      rw [List.eq_of_mem_replicate hb]
      exact H.hCa
    simpa only [eval_replicate] using (bijective_eval_of_singleCycle (A := A) hW).1
  have hEp : iterStep A a e p = y := hInj (hComm.trans hDy.symm)
  refine ⟨e, he, ?_⟩
  rw [image_pair_eq, eval_replicate, eval_replicate, hEp, hEq]
  exact Finset.pair_comm _ _

theorem TwoCycleSetup.rotate_to_private_head {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q)
    (hk : (movedSet A a \ movedSet A b).card ≤ (movedSet A a ∩ movedSet A b).card) :
    ∃ y ∈ movedSet A a ∩ movedSet A b, ∃ e < (movedSet A a).card,
      A.image ({p,q} : Finset Q) (List.replicate e a) =
        {iterStep A a (movedSet A a ∩ movedSet A b).card H.qa, y} := by
  obtain ⟨d,hd,hle,hgap⟩ := exists_short_cyclic_gap A H.hCa hp hq hne
  have ha := H.card_movedSet_a
  have hdk : d ≤ (movedSet A a ∩ movedSet A b).card := by omega
  have hy : iterStep A a ((movedSet A a ∩ movedSet A b).card - d) H.qa ∈
      movedSet A a ∩ movedSet A b := by
    apply (show cycleArc A a H.qa (movedSet A a ∩ movedSet A b).card ⊆
      movedSet A a ∩ movedSet A b by rw [← H.hArcA])
    exact (mem_cycleArc A).mpr ⟨_, by omega, rfl⟩
  refine ⟨_,hy,?_⟩
  rcases hgap with h1 | h2
  · exact H.rotate_to_private_head_from_gap A hq hd hdk h1
  · simpa only [Finset.pair_comm p q] using H.rotate_to_private_head_from_gap A hp hd hdk h2

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

def shortNeighborhood (a : α) (z : Q) (width : ℕ) : Finset Q :=
  ((Finset.range (width - 1)).image (fun i => iterStep A a (i + 1) z)) ∪
  ((Finset.range (width - 1)).image (fun i => iterStep A a ((movedSet A a).card - (i + 1)) z))

theorem shortNeighborhood_card_le (a : α) (z : Q) (width : ℕ) :
    (shortNeighborhood A a z width).card ≤ 2 * (width - 1) := by
  unfold shortNeighborhood
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le
    (s := Finset.range (width - 1)) (f := fun i => iterStep A a (i + 1) z)
  have h2 := Finset.card_image_le
    (s := Finset.range (width - 1)) (f := fun i => iterStep A a ((movedSet A a).card - (i + 1)) z)
  rw [Finset.card_range] at h1 h2
  omega

theorem IsSingleCycle.iterStep_injective_all {a : α} (hc : IsSingleCycle A a) (j : ℕ) :
    Function.Injective (fun z => iterStep A a j z) := by
  have hw : ∀ b ∈ List.replicate j a, IsSingleCycle A b := by
    intro b hb
    rw [List.eq_of_mem_replicate hb]
    exact hc
  simpa only [eval_replicate] using (bijective_eval_of_singleCycle (A := A) hw).1

theorem shortNeighborhood_of_two_small_iterates
    {a : α} (hc : IsSingleCycle A a) {z y : Q} (hne : y ≠ z)
    {w j t : ℕ} (hw : w ≤ (movedSet A a).card) (hj : j < w) (ht : t < w)
    (he : iterStep A a j y = iterStep A a t z) :
    y ∈ shortNeighborhood A a z w := by
  by_cases hEq : j = t
  · subst t
    exact False.elim (hne (hc.iterStep_injective_all A j he))
  by_cases hlt : j < t
  · have hd : j + (t - j) = t := by omega
    have hY : y = iterStep A a (t - j) z := by
      apply hc.iterStep_injective_all A j
      change iterStep A a j y = iterStep A a j (iterStep A a (t - j) z)
      rw [← iterStep_add, hd]
      exact he
    apply Finset.mem_union.mpr
    apply Or.inl
    refine Finset.mem_image.mpr ⟨t-j-1, Finset.mem_range.mpr (by omega), ?_⟩
    have hShift : t-j-1+1=t-j := by omega
    rw [hShift]
    exact hY.symm
  · let n := (movedSet A a).card
    have hd : j + (n - (j - t)) = t + n := by dsimp [n]; omega
    have hY : y = iterStep A a (n - (j - t)) z := by
      apply hc.iterStep_injective_all A j
      change iterStep A a j y = iterStep A a j (iterStep A a (n - (j - t)) z)
      rw [← iterStep_add, hd, iterStep_add, hc.iterStep_period z]
      exact he
    apply Finset.mem_union.mpr
    apply Or.inr
    refine Finset.mem_image.mpr ⟨j-t-1, Finset.mem_range.mpr (by omega), ?_⟩
    have hShift : j-t-1+1=j-t := by omega
    rw [hShift]
    exact hY.symm

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem exists_first_hit_in_arc {a : α} (hc : IsSingleCycle A a)
    {z : Q} (hz : z ∈ movedSet A a) {width : ℕ}
    (hW : width ≤ (movedSet A a).card) (O : Finset Q)
    (hO : (cycleArc A a z width ∩ O).Nonempty) :
    ∃ i < width, i ≤ (cycleArc A a z width \ O).card ∧ iterStep A a i z ∈ O := by
  classical
  obtain ⟨p,hp⟩ := hO
  obtain ⟨j,hj,he⟩ := (mem_cycleArc A).mp (Finset.mem_inter.mp hp).1
  let R := fun k : ℕ => k < width ∧ iterStep A a k z ∈ O
  have hR : ∃ j, R j := ⟨j,hj,he.symm ▸ (Finset.mem_inter.mp hp).2⟩
  let i := Nat.find hR
  have hi : i < width := (Nat.find_spec hR).1
  have hIO : iterStep A a i z ∈ O := (Nat.find_spec hR).2
  have hCard : ((Finset.range i).image (fun k => iterStep A a k z)).card = i := by
    rw [Finset.card_image_iff.mpr, Finset.card_range]
    intro l hl r hr he
    exact hc.injOn_iterStep hz
      (lt_trans (Finset.mem_range.mp hl) (lt_of_lt_of_le hi hW))
      (lt_trans (Finset.mem_range.mp hr) (lt_of_lt_of_le hi hW)) he
  have hSub : (Finset.range i).image (fun k => iterStep A a k z) ⊆
      cycleArc A a z width \ O := by
    intro y hy
    obtain ⟨k,hki,rfl⟩ := Finset.mem_image.mp hy
    have hk := Finset.mem_range.mp hki
    refine Finset.mem_sdiff.mpr ⟨(mem_cycleArc A).mpr ⟨k,lt_trans hk hi,rfl⟩, ?_⟩
    intro ho
    exact (not_le_of_gt hk) (Nat.find_min' hR ⟨lt_trans hk hi,ho⟩)
  have hLe := Finset.card_le_card hSub
  rw [hCard] at hLe
  exact ⟨i,hi,hLe,hIO⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem TwoCycleSetup.first_private_head_mem {a b : α} (H : TwoCycleSetup A a b) :
    iterStep A a (movedSet A a ∩ movedSet A b).card H.qa ∈
      movedSet A a \ movedSet A b := by
  rw [H.sdiff_eq_cycleArc]
  apply (mem_cycleArc A).mpr
  exact ⟨0,H.sdiffA_card_pos,rfl⟩

theorem TwoCycleSetup.far_point_stays_shared
    {a b : α} (H : TwoCycleSetup A a b) {y : Q} (hy : y ∈ movedSet A a ∩ movedSet A b)
    {j : ℕ} (hj : j < (movedSet A a \ movedSet A b).card)
    (hFar : y ∉ shortNeighborhood A a
      (iterStep A a (movedSet A a ∩ movedSet A b).card H.qa)
      (movedSet A a \ movedSet A b).card) :
    iterStep A a j y ∈ movedSet A a ∩ movedSet A b := by
  have hyA := (Finset.mem_inter.mp hy).1
  have hIn := H.hCa.iterStep_mem_of_mem hyA j
  apply Finset.mem_inter.mpr
  refine ⟨hIn,?_⟩
  by_contra hn
  have ht : iterStep A a j y ∈ movedSet A a \ movedSet A b := Finset.mem_sdiff.mpr ⟨hIn,hn⟩
  have ht' : iterStep A a j y ∈ cycleArc A a
      (iterStep A a (movedSet A a ∩ movedSet A b).card H.qa)
      (movedSet A a \ movedSet A b).card := by
    rw [← H.sdiff_eq_cycleArc]
    exact ht
  obtain ⟨t,ht,he⟩ := (mem_cycleArc A).mp ht'
  have hNe : y ≠ iterStep A a (movedSet A a ∩ movedSet A b).card H.qa := by
    intro h
    exact (Finset.mem_sdiff.mp (H.first_private_head_mem A)).2 (h ▸ (Finset.mem_inter.mp hy).2)
  exact hFar (shortNeighborhood_of_two_small_iterates A H.hCa hNe
    (Finset.card_le_card Finset.sdiff_subset) hj ht he.symm)

theorem TwoCycleSetup.find_far_or_occupied_private
    {a b : α} (H : TwoCycleSetup A a b) {v : Q} (hv : v ∈ movedSet A b)
    (O : Finset Q) (hk : 3 * (movedSet A a \ movedSet A b).card ≤
      (movedSet A a ∩ movedSet A b).card) :
    ∃ j ≤ 2 * ((movedSet A a \ movedSet A b).card - 1) +
        ((movedSet A b \ movedSet A a) \ O).card,
      (iterStep A b j v ∈ movedSet A a ∩ movedSet A b ∧
        iterStep A b j v ∉ shortNeighborhood A a
          (iterStep A a (movedSet A a ∩ movedSet A b).card H.qa)
          (movedSet A a \ movedSet A b).card) ∨
        iterStep A b j v ∈ O \ movedSet A a := by
  let N := shortNeighborhood A a
    (iterStep A a (movedSet A a ∩ movedSet A b).card H.qa)
    (movedSet A a \ movedSet A b).card
  let I := movedSet A a ∩ movedSet A b
  let G := (I \ N) ∪ ((movedSet A b \ movedSet A a) ∩ O)
  have hBound : N.card ≤ 2 * ((movedSet A a \ movedSet A b).card - 1) :=
    shortNeighborhood_card_le A a _ _
  have hSome : ∃ x ∈ movedSet A b, x ∈ G := by
    by_contra hNone
    have hSub : I ⊆ N := by
      intro x hx
      by_contra hxn
      exact hNone ⟨x,(Finset.mem_inter.mp hx).2,Finset.mem_union.mpr
        (Or.inl (Finset.mem_sdiff.mpr ⟨hx,hxn⟩))⟩
    have hLe := Finset.card_le_card hSub
    have hPos := H.sdiffA_card_pos
    dsimp [I] at hLe
    omega
  obtain ⟨j,hj,hjg⟩ := exists_short_first_hit A H.hCb hv G hSome
  have hBad : movedSet A b \ G ⊆ N ∪ ((movedSet A b \ movedSet A a) \ O) := by
    intro x hx
    obtain ⟨hxb,hNot⟩ := Finset.mem_sdiff.mp hx
    apply Finset.mem_union.mpr
    by_cases hxa : x ∈ movedSet A a
    · left
      by_contra hn
      exact hNot (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨hxa,hxb⟩,hn⟩)))
    · right
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxb,hxa⟩,?_⟩
      intro ho
      exact hNot (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hxb,hxa⟩,ho⟩)))
  have hCard := (Finset.card_le_card hBad).trans (Finset.card_union_le _ _)
  refine ⟨j, by omega, ?_⟩
  rcases Finset.mem_union.mp hjg with h | h
  · exact Or.inl (Finset.mem_sdiff.mp h)
  · exact Or.inr (Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp h).2,(Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).2⟩)

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

omit [Fintype Q] in
private theorem disjoint_holes_bound {S T R O : Finset Q}
    (hd : Disjoint S T) (hS : S ⊆ R) (hT : T ⊆ R) :
    (S \ O).card + (T \ O).card ≤ (R \ O).card := by
  have hds : Disjoint (S \ O) (T \ O) := by
    rw [Finset.disjoint_left] at hd ⊢
    intro x hxS hxT
    exact hd (Finset.mem_sdiff.mp hxS).1 (Finset.mem_sdiff.mp hxT).1
  rw [← Finset.card_union_of_disjoint hds]
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_union.mp hx with hs | ht
  · exact Finset.mem_sdiff.mpr ⟨hS (Finset.mem_sdiff.mp hs).1,(Finset.mem_sdiff.mp hs).2⟩
  · exact Finset.mem_sdiff.mpr ⟨hT (Finset.mem_sdiff.mp ht).1,(Finset.mem_sdiff.mp ht).2⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

omit [Fintype Q] in
theorem cycle_holes_partition (S T O : Finset Q) :
    (S \ O).card + ((T \ S) \ O).card = ((S ∪ T) \ O).card := by
  have hd : Disjoint (S \ O) ((T \ S) \ O) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 (Finset.mem_sdiff.mp hx).1
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext x
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> by_cases ho : x ∈ O <;> simp [hs,ht,ho]

theorem TwoCycleSetup.fill_mixed_from_weighted_same
    {a b : α} (H : TwoCycleSetup A a b)
    {u v : Q} (hu : u ∈ movedSet A a \ movedSet A b)
    (hv : v ∈ movedSet A b \ movedSet A a) (O : Finset Q)
    (hB : ∃ x ∈ movedSet A b, x ∈ O)
    (hSame : ∀ p q : Q, p ∈ movedSet A b → q ∈ movedSet A b → p ≠ q →
      ∃ w : List α, WordIn ({a,b} : Set α) w ∧
        w.length ≤ 4 * (movedSet A b \ O).card +
          2 * ((movedSet A a \ movedSet A b) \ O).card ∧
        A.image ({p,q} : Finset Q) w ⊆ O) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4 * ((movedSet A a ∪ movedSet A b) \ O).card ∧
      A.image ({u,v} : Finset Q) w ⊆ O := by
  let AS := movedSet A a
  let BS := movedSet A b
  let rX := ((AS \ BS) \ O).card
  let rB := (BS \ O).card
  let r := ((AS ∪ BS) \ O).card
  have hPart : rB + rX = r := by
    simpa only [rB, rX, r, Finset.union_comm BS AS] using cycle_holes_partition BS AS O
  have hGood : ∃ x ∈ AS, x ∈ BS ∪ O :=
    ⟨H.qa,(Finset.mem_inter.mp H.hqa).1,Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp H.hqa).2)⟩
  obtain ⟨i,hi,hiG⟩ := exists_short_first_hit A H.hCa (Finset.mem_sdiff.mp hu).1 (BS ∪ O) hGood
  have hSet : AS \ (BS ∪ O) = (AS \ BS) \ O := by ext x; simp [and_assoc]
  change i ≤ (AS \ (BS ∪ O)).card at hi
  rw [hSet] at hi
  have hi' : i ≤ rX := hi
  let z := iterStep A a i u
  let pre := List.replicate i a
  have hPre : WordIn ({a,b} : Set α) pre :=
    wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) i
  have hImg : A.image ({u,v} : Finset Q) pre = {z,v} := by
    rw [image_pair_eq, eval_replicate, eval_replicate,
      iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hv).2]
  rcases Finset.mem_union.mp hiG with hzB | hzO
  · have hNe : z ≠ v := by
      intro hEq
      have hEq' : iterStep A a i u = iterStep A a i v :=
        hEq.trans (iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hv).2 i).symm
      have huv := H.hCa.iterStep_injective_all A i hEq'
      exact (Finset.mem_sdiff.mp hu).2 (huv.symm ▸ (Finset.mem_sdiff.mp hv).1)
    obtain ⟨w,hw,hl,hFill⟩ := hSame z v hzB (Finset.mem_sdiff.mp hv).1 hNe
    have hl' : w.length ≤ 4*rB+2*rX := hl
    refine ⟨pre ++ w, wordIn_append hPre hw, ?_, ?_⟩
    · change _ ≤ 4*r
      rw [List.length_append,List.length_replicate]
      omega
    · rwa [Automaton.image_append,hImg]
  · by_cases hzB : z ∈ BS
    · have hNe : z ≠ v := by
        intro hEq
        have hEq' : iterStep A a i u = iterStep A a i v :=
          hEq.trans (iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hv).2 i).symm
        have huv := H.hCa.iterStep_injective_all A i hEq'
        exact (Finset.mem_sdiff.mp hu).2 (huv.symm ▸ (Finset.mem_sdiff.mp hv).1)
      obtain ⟨w,hw,hl,hFill⟩ := hSame z v hzB (Finset.mem_sdiff.mp hv).1 hNe
      have hl' : w.length ≤ 4*rB+2*rX := hl
      refine ⟨pre ++ w, wordIn_append hPre hw, ?_, ?_⟩
      · change _ ≤ 4*r
        rw [List.length_append,List.length_replicate]
        omega
      · rwa [Automaton.image_append,hImg]
    · obtain ⟨j,hj,hjO⟩ := exists_short_first_hit A H.hCb (Finset.mem_sdiff.mp hv).1 O hB
      have hj' : j ≤ rB := hj
      refine ⟨pre ++ List.replicate j b,
        wordIn_append hPre (wordIn_replicate (show b ∈ ({a,b} : Set α) by simp) j), ?_, ?_⟩
      · change (List.replicate i a ++ List.replicate j b).length ≤ 4*r
        simp only [List.length_append,List.length_replicate]
        omega
      · rw [Automaton.image_append,hImg,image_pair_eq,eval_replicate,eval_replicate,
          iterStep_eq_self_of_not_mem_movedSet A hzB]
        exact Finset.insert_subset_iff.mpr ⟨hzO,Finset.singleton_subset_iff.mpr hjO⟩

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)
theorem TwoCycleSetup.fill_inside_a_long_overlap_weighted {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q)
    (O : Finset Q) (hX : ((movedSet A a \ movedSet A b) ∩ O).Nonempty)
    (hB : ∃ x ∈ movedSet A b, x ∈ O)
    (hk : 3 * (movedSet A a \ movedSet A b).card ≤ (movedSet A a ∩ movedSet A b).card) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4 * (movedSet A a \ O).card + 2 * ((movedSet A b \ movedSet A a) \ O).card ∧
      A.image ({p,q} : Finset Q) w ⊆ O := by
  let AS := movedSet A a
  let BS := movedSet A b
  let X := AS \ BS
  let Y := BS \ AS
  let I := AS ∩ BS
  let rA := (AS \ O).card
  let rB := (BS \ O).card
  let rX := (X \ O).card
  let rY := (Y \ O).card
  let r := ((AS ∪ BS) \ O).card
  have hAY : rA + rY = r := cycle_holes_partition AS BS O
  have hXB : rB + rX = r := by
    simpa only [rB,rX,r,Finset.union_comm BS AS] using cycle_holes_partition BS AS O
  have wordA (i : ℕ) : WordIn ({a,b} : Set α) (List.replicate i a) :=
    wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) i
  have wordB (i : ℕ) : WordIn ({a,b} : Set α) (List.replicate i b) :=
    wordIn_replicate (show b ∈ ({a,b} : Set α) by simp) i
  rcases pair_hit_or_cycle_short A H.hCa hp hq O with ⟨e,he,hpO,hqO⟩ | hShort
  · have he' : e ≤ 2 * rA := he
    refine ⟨List.replicate e a,wordA e,?_,?_⟩
    · change (List.replicate e a).length ≤ 4 * rA + 2 * rY
      rw [List.length_replicate]; omega
    · rw [image_pair_eq,eval_replicate,eval_replicate]
      exact Finset.insert_subset_iff.mpr ⟨hpO,Finset.singleton_subset_iff.mpr hqO⟩
  · have hLen : AS.card ≤ 2 * rA := hShort
    have hParts : AS.card = X.card + I.card := H.card_movedSet_a
    have hk' : 3 * X.card ≤ I.card := hk
    have hTw : 2 * X.card ≤ rA := by omega
    obtain ⟨y,hy,e,he,hPair⟩ := H.rotate_to_private_head A hp hq hne (by omega)
    let z := iterStep A a I.card H.qa
    have hz : z ∈ X := H.first_private_head_mem A
    have he' : e < AS.card := he
    have hPair' : A.image ({p,q} : Finset Q) (List.replicate e a) = {z,y} := hPair
    obtain ⟨j,hj,hCase⟩ := H.find_far_or_occupied_private A (Finset.mem_inter.mp hy).2 O hk
    have hj' : j ≤ 2 * (X.card - 1) + rY := hj
    let z' := iterStep A b j y
    have hzFix : iterStep A b j z = z :=
      iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hz).2 j
    rcases hCase with ⟨hz'I,hFar⟩ | hz'Y
    · have hArc := H.sdiff_eq_cycleArc
      have hArc' : X = cycleArc A a z X.card := hArc
      have hArcO : (cycleArc A a z X.card ∩ O).Nonempty := hArc' ▸ hX
      obtain ⟨i,hiX,hi,hiO⟩ := exists_first_hit_in_arc A H.hCa
        (Finset.mem_sdiff.mp hz).1 (Finset.card_le_card Finset.sdiff_subset) O hArcO
      rw [← hArc'] at hi
      have hi' : i ≤ rX := hi
      have hiPriv : iterStep A a i z ∈ X := by
        rw [hArc']
        exact (mem_cycleArc A).mpr ⟨i,hiX,rfl⟩
      have hyI := H.far_point_stays_shared A hz'I hiX hFar
      obtain ⟨l,hl,hlO⟩ := exists_short_first_hit A H.hCb (Finset.mem_inter.mp hyI).2 O hB
      have hl' : l ≤ rB := hl
      refine ⟨((List.replicate e a ++ List.replicate j b) ++ List.replicate i a) ++ List.replicate l b,
        wordIn_append (wordIn_append (wordIn_append (wordA e) (wordB j)) (wordA i)) (wordB l), ?_, ?_⟩
      · change _ ≤ 4 * rA + 2 * rY
        simp only [List.length_append,List.length_replicate]
        omega
      · rw [Automaton.image_append, Automaton.image_append, Automaton.image_append,hPair']
        rw [image_pair_eq,eval_replicate,eval_replicate,hzFix]
        change A.image (A.image ({z,z'} : Finset Q) (List.replicate i a)) (List.replicate l b) ⊆ O
        rw [image_pair_eq,eval_replicate,eval_replicate,image_pair_eq,eval_replicate,eval_replicate,
          iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hiPriv).2]
        exact Finset.insert_subset_iff.mpr ⟨hiO,Finset.singleton_subset_iff.mpr hlO⟩
    · have hA : ∃ x ∈ AS, x ∈ O := by
        obtain ⟨x,hx⟩ := hX
        exact ⟨x,(Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1,(Finset.mem_inter.mp hx).2⟩
      obtain ⟨i,hi,hiO⟩ := exists_short_first_hit A H.hCa (Finset.mem_sdiff.mp hz).1 O hA
      have hi' : i ≤ rA := hi
      refine ⟨(List.replicate e a ++ List.replicate j b) ++ List.replicate i a,
        wordIn_append (wordIn_append (wordA e) (wordB j)) (wordA i), ?_, ?_⟩
      · change _ ≤ 4 * rA + 2 * rY
        simp only [List.length_append,List.length_replicate]
        omega
      · rw [Automaton.image_append,Automaton.image_append,hPair',image_pair_eq,
          eval_replicate,eval_replicate,hzFix]
        change A.image ({z,z'} : Finset Q) (List.replicate i a) ⊆ O
        rw [image_pair_eq,eval_replicate,eval_replicate,
          iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hz'Y).2]
        exact Finset.insert_subset_iff.mpr ⟨hiO,Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hz'Y).1⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem TwoCycleSetup.same_a_weighted_both_private
    {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q)
    (O : Finset Q)
    (hX : ((movedSet A a \ movedSet A b) ∩ O).Nonempty)
    (hY : ((movedSet A b \ movedSet A a) ∩ O).Nonempty) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4 * (movedSet A a \ O).card +
        2 * ((movedSet A b \ movedSet A a) \ O).card ∧
      A.image ({p,q} : Finset Q) w ⊆ O := by
  have hXKeep := hX
  obtain ⟨u,hu⟩ := hX
  obtain ⟨v,hv⟩ := hY
  have huA := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).1).1
  have hvB := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).1
  by_cases hk : (movedSet A a ∩ movedSet A b).card ≤ 3 * (movedSet A a \ movedSet A b).card
  · obtain ⟨w,hw,hl,he⟩ := H.fill_inside_a_medium_overlap A hp hq hne O
      ⟨u,huA,(Finset.mem_inter.mp hu).2⟩
      ⟨v,hvB,Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).2,
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).2⟩⟩ hk
    exact ⟨w,hw,by omega,he⟩
  · exact H.fill_inside_a_long_overlap_weighted A hp hq hne O hXKeep
      ⟨v,hvB,(Finset.mem_inter.mp hv).2⟩ (by omega)

theorem TwoCycleSetup.fill_when_both_private_occupied
    {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a ∪ movedSet A b)
    (hq : q ∈ movedSet A a ∪ movedSet A b) (hne : p ≠ q)
    (O : Finset Q)
    (hX : ((movedSet A a \ movedSet A b) ∩ O).Nonempty)
    (hY : ((movedSet A b \ movedSet A a) ∩ O).Nonempty) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4 * ((movedSet A a ∪ movedSet A b) \ O).card ∧
      A.image ({p,q} : Finset Q) w ⊆ O := by
  have ha : (movedSet A a \ O).card + ((movedSet A b \ movedSet A a) \ O).card =
      ((movedSet A a ∪ movedSet A b) \ O).card := cycle_holes_partition _ _ _
  have hb : (movedSet A b \ O).card + ((movedSet A a \ movedSet A b) \ O).card =
      ((movedSet A a ∪ movedSet A b) \ O).card := by
    rw [Finset.union_comm]; exact cycle_holes_partition _ _ _
  have localA : ∀ x y : Q, x ∈ movedSet A a → y ∈ movedSet A a → x ≠ y →
      ∃ w : List α, WordIn ({b,a} : Set α) w ∧
        w.length ≤ 4 * (movedSet A a \ O).card + 2 * ((movedSet A b \ movedSet A a) \ O).card ∧
        A.image ({x,y} : Finset Q) w ⊆ O := by
    intro x y hx hy hne'
    simpa only [Set.pair_comm a b] using H.same_a_weighted_both_private A hx hy hne' O hX hY
  have localB : ∀ x y : Q, x ∈ movedSet A b → y ∈ movedSet A b → x ≠ y →
      ∃ w : List α, WordIn ({a,b} : Set α) w ∧
        w.length ≤ 4 * (movedSet A b \ O).card + 2 * ((movedSet A a \ movedSet A b) \ O).card ∧
        A.image ({x,y} : Finset Q) w ⊆ O := by
    intro x y hx hy hne'
    simpa only [Set.pair_comm b a] using H.symm.same_a_weighted_both_private A hx hy hne' O hY hX
  by_cases hA : p ∈ movedSet A a ∧ q ∈ movedSet A a
  · obtain ⟨w,hw,hl,he⟩ := H.same_a_weighted_both_private A hA.1 hA.2 hne O hX hY
    exact ⟨w,hw,by omega,he⟩
  by_cases hB : p ∈ movedSet A b ∧ q ∈ movedSet A b
  · obtain ⟨w,hw,hl,he⟩ := localB p q hB.1 hB.2 hne
    exact ⟨w,hw,by omega,he⟩
  have hGoalA : ∃ x ∈ movedSet A a, x ∈ O := by
    obtain ⟨x,hx⟩ := hX
    exact ⟨x,(Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1,(Finset.mem_inter.mp hx).2⟩
  have hGoalB : ∃ x ∈ movedSet A b, x ∈ O := by
    obtain ⟨x,hx⟩ := hY
    exact ⟨x,(Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1,(Finset.mem_inter.mp hx).2⟩
  rcases Finset.mem_union.mp hp with hpA | hpB
  · have hqNotA : q ∉ movedSet A a := fun hh => hA ⟨hpA,hh⟩
    have hqB := (Finset.mem_union.mp hq).resolve_left hqNotA
    have hpNotB : p ∉ movedSet A b := fun hh => hB ⟨hh,hqB⟩
    exact H.fill_mixed_from_weighted_same A (Finset.mem_sdiff.mpr ⟨hpA,hpNotB⟩)
      (Finset.mem_sdiff.mpr ⟨hqB,hqNotA⟩) O hGoalB localB
  · have hqNotB : q ∉ movedSet A b := fun hh => hB ⟨hpB,hh⟩
    have hqA := (Finset.mem_union.mp hq).resolve_right hqNotB
    have hpNotA : p ∉ movedSet A a := fun hh => hA ⟨hh,hqA⟩
    simpa only [Set.pair_comm b a,Finset.union_comm (movedSet A b) (movedSet A a)] using
      H.symm.fill_mixed_from_weighted_same A (Finset.mem_sdiff.mpr ⟨hpB,hpNotA⟩)
        (Finset.mem_sdiff.mpr ⟨hqA,hqNotB⟩) O hGoalA localA

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem exists_first_hit_in_arc_with_minimality {a : α} (hc : IsSingleCycle A a)
    {z : Q} (hz : z ∈ movedSet A a) {width : ℕ}
    (hW : width ≤ (movedSet A a).card) (O : Finset Q)
    (hO : (cycleArc A a z width ∩ O).Nonempty) :
    ∃ i < width, i ≤ (cycleArc A a z width \ O).card ∧ iterStep A a i z ∈ O ∧
      ∀ j < i, iterStep A a j z ∉ O := by
  classical
  obtain ⟨k,hk,hl,hko⟩ := exists_first_hit_in_arc A hc hz hW O hO
  let R := fun i : ℕ => i < width ∧ iterStep A a i z ∈ O
  have hR : ∃ i, R i := ⟨k,hk,hko⟩
  let i := Nat.find hR
  have hi := Nat.find_spec hR
  have hIK : i ≤ k := Nat.find_min' hR ⟨hk,hko⟩
  refine ⟨i,hi.1,hIK.trans hl,hi.2,?_⟩
  intro j hj hjo
  exact (not_le_of_gt hj) (Nat.find_min' hR ⟨lt_trans hj hi.1,hjo⟩)

omit [Fintype Q] in
theorem arc_preimage_after_first_hit {a : α} {z : Q} {width i : ℕ}
    (O : Finset Q) (hFirst : ∀ j < i, iterStep A a j z ∉ O) :
    ((cycleArc A a z width ∩ O).erase (iterStep A a i z)) ⊆
      (((cycleArc A a z width).filter (fun y => iterStep A a (i + 1) y ∈ O)).image
        (fun y => iterStep A a (i + 1) y)) := by
  intro v hv
  have hvNe := (Finset.mem_erase.mp hv).1
  obtain ⟨hvI,hvO⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hv).2
  obtain ⟨j,hj,hjv⟩ := (mem_cycleArc A).mp hvI
  have hiLt : i < j := by
    by_contra hn
    have hle : j ≤ i := by omega
    rcases lt_or_eq_of_le hle with hlt | he
    · exact hFirst j hlt (hjv.symm ▸ hvO)
    · exact hvNe (he ▸ hjv.symm)
  let y := iterStep A a (j - (i+1)) z
  have hyI : y ∈ cycleArc A a z width := (mem_cycleArc A).mpr ⟨_,by omega,rfl⟩
  have hyv : iterStep A a (i + 1) y = v := by
    dsimp [y]
    rw [← iterStep_add]
    have hh : i+1+(j-(i+1)) = j := by omega
    rwa [hh]
  exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hyI,hyv.symm ▸ hvO⟩,hyv⟩

omit [Fintype Q] in
theorem arc_preimage_card_ge_after_first_hit {a : α} {z : Q} {width i : ℕ}
    (O : Finset Q) (hFirst : ∀ j < i, iterStep A a j z ∉ O) :
    (cycleArc A a z width ∩ O).card - 1 ≤
      ((cycleArc A a z width).filter (fun y => iterStep A a (i + 1) y ∈ O)).card := by
  have hSub := Finset.card_le_card (arc_preimage_after_first_hit A (width := width) O hFirst)
  have hIm := Finset.card_image_le
    (s := (cycleArc A a z width).filter (fun y => iterStep A a (i + 1) y ∈ O))
    (f := fun y => iterStep A a (i + 1) y)
  have hE : (cycleArc A a z width ∩ O).card - 1 ≤
      ((cycleArc A a z width ∩ O).erase (iterStep A a i z)).card := by
    by_cases hi : iterStep A a i z ∈ cycleArc A a z width ∩ O
    · rw [Finset.card_erase_of_mem hi]
    · rw [Finset.erase_eq_of_notMem hi]; omega
  omega

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

def privateTail (a : α) (arcStart : Q) : Q :=
  iterStep A a ((movedSet A a).card - 1) arcStart

theorem step_privateTail {a : α} (hc : IsSingleCycle A a) (q : Q) :
    A.step (privateTail A a q) a = q := by
  unfold privateTail
  rw [← iterStep_succ]
  have hEq : (movedSet A a).card - 1 + 1 = (movedSet A a).card := by
    have := hc.two_le
    omega
  rw [hEq]
  exact hc.iterStep_period q

theorem iterStep_privateTail_succ {a : α} (hc : IsSingleCycle A a) (q : Q) (i : ℕ) :
    iterStep A a (i + 1) (privateTail A a q) = iterStep A a i q := by
  rw [iterStep_succ_left, step_privateTail A hc]

theorem TwoCycleSetup.privateTail_mem {a b : α} (H : TwoCycleSetup A a b) :
    privateTail A a H.qa ∈ movedSet A a \ movedSet A b := by
  have ha := H.card_movedSet_a
  have hx := H.sdiffA_card_pos
  rw [H.sdiff_eq_cycleArc]
  apply (mem_cycleArc A).mpr
  refine ⟨(movedSet A a \ movedSet A b).card - 1, by omega,?_⟩
  rw [← iterStep_add]
  unfold privateTail
  have h : (movedSet A a \ movedSet A b).card - 1 + (movedSet A a ∩ movedSet A b).card =
    (movedSet A a).card - 1 := by omega
  rw [h]

theorem TwoCycleSetup.rotate_to_private_tail_from_gap
    {a b : α} (H : TwoCycleSetup A a b) {p q : Q}
    (hp : p ∈ movedSet A a) {d : ℕ} (hd : 0 < d)
    (hGap : iterStep A a d p = q) :
    ∃ e < (movedSet A a).card,
      A.image ({p,q} : Finset Q) (List.replicate e a) =
        {privateTail A a H.qa, iterStep A a (d - 1) H.qa} := by
  obtain ⟨e, he, heq⟩ := H.hCa.exists_lt_iterStep_eq hp (Finset.mem_sdiff.mp (H.privateTail_mem A)).1
  have hD : d - 1 + 1 = d := by omega
  have heQ : iterStep A a e q = iterStep A a (d - 1) H.qa := by
    rw [← hGap, ← iterStep_add, Nat.add_comm, iterStep_add, heq]
    exact (congrArg (fun j => iterStep A a j (privateTail A a H.qa)) hD).symm.trans
      (iterStep_privateTail_succ A H.hCa H.qa (d-1))
  refine ⟨e, he, ?_⟩
  rw [image_pair_eq, eval_replicate, eval_replicate, heq, heQ]

theorem TwoCycleSetup.rotate_to_private_tail {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q)
    (hk : (movedSet A a \ movedSet A b).card ≤ (movedSet A a ∩ movedSet A b).card) :
    ∃ y ∈ movedSet A a ∩ movedSet A b, ∃ e < (movedSet A a).card,
      A.image ({p,q} : Finset Q) (List.replicate e a) = {privateTail A a H.qa, y} := by
  obtain ⟨d,hd,hle,hgap⟩ := exists_short_cyclic_gap A H.hCa hp hq hne
  have ha := H.card_movedSet_a
  have hdk : d ≤ (movedSet A a ∩ movedSet A b).card := by omega
  have hy : iterStep A a (d - 1) H.qa ∈ movedSet A a ∩ movedSet A b := by
    apply (show cycleArc A a H.qa (movedSet A a ∩ movedSet A b).card ⊆
      movedSet A a ∩ movedSet A b by rw [← H.hArcA])
    exact (mem_cycleArc A).mpr ⟨_, by omega, rfl⟩
  refine ⟨_,hy,?_⟩
  rcases hgap with h1 | h2
  · exact H.rotate_to_private_tail_from_gap A hp hd h1
  · simpa only [Finset.pair_comm p q] using H.rotate_to_private_tail_from_gap A hq hd h2

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem TwoCycleSetup.fill_inside_a_long_shared_occupants
    {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q)
    (O : Finset Q) (hO : 2 ≤ ((movedSet A a ∩ movedSet A b) ∩ O).card)
    (hk : (movedSet A a \ movedSet A b).card ≤ (movedSet A a ∩ movedSet A b).card) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4 * (movedSet A a \ O).card + (movedSet A b \ movedSet A a).card + 1 ∧
      A.image ({p,q} : Finset Q) w ⊆ O := by
  let AS := movedSet A a
  let BS := movedSet A b
  let I := AS ∩ BS
  let y := (BS \ AS).card
  let hA := (AS \ O).card
  let hI := (I \ O).card
  have hILe : hI ≤ hA := Finset.card_le_card (fun x hx => by
    obtain ⟨hxI,hxO⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hxI).1,hxO⟩)
  have wa (i : ℕ) : WordIn ({a,b} : Set α) (List.replicate i a) :=
    wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) i
  have wb (i : ℕ) : WordIn ({a,b} : Set α) (List.replicate i b) :=
    wordIn_replicate (show b ∈ ({a,b} : Set α) by simp) i
  rcases pair_hit_or_cycle_short A H.hCa hp hq O with ⟨i,hi,hpO,hqO⟩ | hShort
  · have hi' : i ≤ 2*hA := hi
    refine ⟨List.replicate i a, wa i, ?_, ?_⟩
    · change (List.replicate i a).length ≤ 4*hA+y+1
      rw [List.length_replicate]; omega
    · rw [image_pair_eq,eval_replicate,eval_replicate]
      exact Finset.insert_subset_iff.mpr ⟨hpO,Finset.singleton_subset_iff.mpr hqO⟩
  · have hShort' : AS.card ≤ 2*hA := hShort
    have hO' : 2 ≤ (I ∩ O).card := hO
    obtain ⟨z,hz,e,he,hImg⟩ := H.rotate_to_private_tail A hp hq hne hk
    have he' : e < AS.card := he
    let t := privateTail A a H.qa
    have ht : t ∈ AS \ BS := H.privateTail_mem A
    have hArc : I = cycleArc A a H.qa I.card := H.hArcA
    have hArcGood : (cycleArc A a H.qa I.card ∩ O).Nonempty := by
      rw [← hArc]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨i,hi,hiL,hiO,hFirst⟩ := exists_first_hit_in_arc_with_minimality A H.hCa
      (Finset.mem_inter.mp H.hqa).1 (Finset.card_le_card Finset.inter_subset_left) O hArcGood
    rw [← hArc] at hiL
    have hiL' : i ≤ hI := hiL
    let G := I.filter (fun x => iterStep A a (i+1) x ∈ O)
    have hGL : (I ∩ O).card - 1 ≤ G.card := by
      have hh := arc_preimage_card_ge_after_first_hit A (width := I.card) O hFirst
      rw [← hArc] at hh
      exact hh
    have hGB : G ⊆ BS := fun x hx => (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2
    have hGood : ∃ x ∈ BS, x ∈ G := by
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < G.card by omega)
      exact ⟨x,hGB hx,hx⟩
    obtain ⟨j,hj,hjG⟩ := exists_short_first_hit A H.hCb (Finset.mem_inter.mp hz).2 G hGood
    have hBI : BS.card = y + I.card := H.card_movedSet_b
    have hSplit : hI + (I ∩ O).card = I.card := by
      have hs : I \ O = I \ (I ∩ O) := by ext x; by_cases hi : x ∈ I <;> simp [hi]
      change (I \ O).card + (I ∩ O).card = I.card
      rw [hs,Finset.card_sdiff_of_subset Finset.inter_subset_left]
      have hLe : (I ∩ O).card ≤ I.card := Finset.card_le_card Finset.inter_subset_left
      omega
    have hj' : j ≤ hI+y+1 := by
      change j ≤ (BS \ G).card at hj
      rw [Finset.card_sdiff_of_subset hGB] at hj
      omega
    have hFix : iterStep A b j t = t :=
      iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp ht).2 j
    refine ⟨(List.replicate e a ++ List.replicate j b) ++ List.replicate (i+1) a,
      wordIn_append (wordIn_append (wa e) (wb j)) (wa (i+1)),?_,?_⟩
    · change _ ≤ 4*hA+y+1
      simp only [List.length_append,List.length_replicate]
      omega
    · rw [Automaton.image_append,Automaton.image_append,hImg,image_pair_eq,
          eval_replicate,eval_replicate]
      change A.image ({iterStep A b j t,iterStep A b j z} : Finset Q) (List.replicate (i+1) a) ⊆ O
      rw [hFix,image_pair_eq,eval_replicate,eval_replicate,iterStep_privateTail_succ A H.hCa]
      exact Finset.insert_subset_iff.mpr ⟨hiO,Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hjG).2⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem TwoCycleSetup.fill_inside_a_short_shared_occupants
    {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q)
    (O : Finset Q) (hO : 2 ≤ ((movedSet A a ∩ movedSet A b) ∩ O).card)
    (hk : (movedSet A a ∩ movedSet A b).card ≤ (movedSet A a \ movedSet A b).card) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 3 * (movedSet A a \ movedSet A b).card +
        (movedSet A b \ movedSet A a).card + 2 * ((movedSet A a ∩ movedSet A b) \ O).card ∧
      A.image ({p,q} : Finset Q) w ⊆ O := by
  let AS := movedSet A a
  let BS := movedSet A b
  let I := AS ∩ BS
  let x := (AS \ BS).card
  let y := (BS \ AS).card
  let hI := (I \ O).card
  have hAS : AS.card = x+I.card := H.card_movedSet_a
  have hBS : BS.card = y+I.card := H.card_movedSet_b
  have hk' : I.card ≤ x := hk
  have hO' : 2 ≤ (I ∩ O).card := hO
  have hSplit : hI + (I ∩ O).card = I.card := by
    have hs : I \ O = I \ (I ∩ O) := by ext z; by_cases hi : z ∈ I <;> simp [hi]
    change (I \ O).card + (I ∩ O).card = I.card
    rw [hs,Finset.card_sdiff_of_subset Finset.inter_subset_left]
    have hLe : (I ∩ O).card ≤ I.card := Finset.card_le_card Finset.inter_subset_left
    omega
  have wa (i : ℕ) : WordIn ({a,b} : Set α) (List.replicate i a) :=
    wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) i
  have wb (i : ℕ) : WordIn ({a,b} : Set α) (List.replicate i b) :=
    wordIn_replicate (show b ∈ ({a,b} : Set α) by simp) i
  obtain ⟨u,hu,v,hv,e,he,hImg⟩ := H.split_a_to_private_inter A hp hq hne
  rw [max_eq_left hk] at he
  have he' : e ≤ x-1 := he
  let t := privateTail A b H.qb
  have htb : t ∈ BS \ AS := H.symm.privateTail_mem A
  obtain ⟨j,hj,hvt⟩ := H.hCb.exists_lt_iterStep_eq (Finset.mem_inter.mp hv).2 (Finset.mem_sdiff.mp htb).1
  have hj' : j < BS.card := hj
  have hArc : I = cycleArc A b H.qb I.card := H.hArcB
  have hArcGood : (cycleArc A b H.qb I.card ∩ O).Nonempty := by
    rw [← hArc]
    exact Finset.card_pos.mp (by omega)
  obtain ⟨i,hi,hiL,hiO,hFirst⟩ := exists_first_hit_in_arc_with_minimality A H.hCb
    (Finset.mem_inter.mp H.hqb).2 (Finset.card_le_card Finset.inter_subset_right) O hArcGood
  rw [← hArc] at hiL
  have hiL' : i ≤ hI := hiL
  let G := I.filter (fun z => iterStep A b (i+1) z ∈ O)
  have hGL : (I ∩ O).card - 1 ≤ G.card := by
    have hh := arc_preimage_card_ge_after_first_hit A (width := I.card) O hFirst
    rw [← hArc] at hh
    exact hh
  have hGA : G ⊆ AS := fun z hz => (Finset.mem_inter.mp (Finset.mem_filter.mp hz).1).1
  have hGood : ∃ z ∈ AS, z ∈ G := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < G.card by omega)
    exact ⟨z,hGA hz,hz⟩
  obtain ⟨k,hkL,hkG⟩ := exists_short_first_hit A H.hCa (Finset.mem_sdiff.mp hu).1 G hGood
  have hk' : k ≤ x+hI+1 := by
    change k ≤ (AS \ G).card at hkL
    rw [Finset.card_sdiff_of_subset hGA] at hkL
    omega
  refine ⟨((List.replicate e a ++ List.replicate j b) ++ List.replicate k a) ++ List.replicate (i+1) b,
    wordIn_append (wordIn_append (wordIn_append (wa e) (wb j)) (wa k)) (wb (i+1)),?_,?_⟩
  · change _ ≤ 3*x+y+2*hI
    simp only [List.length_append,List.length_replicate]
    have hxPos : 0 < x := H.sdiffA_card_pos
    omega
  · rw [Automaton.image_append,Automaton.image_append,Automaton.image_append,hImg,
        image_pair_eq,eval_replicate,eval_replicate,
        iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hu).2,hvt]

    rw [image_pair_eq,eval_replicate,eval_replicate,
        iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp htb).2,
        image_pair_eq,eval_replicate,eval_replicate,iterStep_privateTail_succ A H.hCb]
    exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_filter.mp hkG).2,Finset.singleton_subset_iff.mpr hiO⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem TwoCycleSetup.same_a_weighted_shared_only
    {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q)
    (O : Finset Q) (hO : 2 ≤ ((movedSet A a ∩ movedSet A b) ∩ O).card)
    (hEmptyX : ∀ z ∈ movedSet A a \ movedSet A b, z ∉ O)
    (hEmptyY : ∀ z ∈ movedSet A b \ movedSet A a, z ∉ O) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4 * (movedSet A a \ O).card + 2 * ((movedSet A b \ movedSet A a) \ O).card ∧
      A.image ({p,q} : Finset Q) w ⊆ O := by
  let AS := movedSet A a
  let BS := movedSet A b
  let I := AS ∩ BS
  let X := AS \ BS
  let Y := BS \ AS
  have hX : X \ O = X := by
    ext z
    exact ⟨fun hz => (Finset.mem_sdiff.mp hz).1,fun hz => Finset.mem_sdiff.mpr ⟨hz,hEmptyX z hz⟩⟩
  have hY : Y \ O = Y := by
    ext z
    exact ⟨fun hz => (Finset.mem_sdiff.mp hz).1,fun hz => Finset.mem_sdiff.mpr ⟨hz,hEmptyY z hz⟩⟩
  have hAI : AS \ I = X := by ext z; by_cases hz : z ∈ AS <;> simp [I,X,hz]
  have hUnion : I ∪ AS = AS := Finset.union_eq_right.mpr Finset.inter_subset_left
  have hMass := cycle_holes_partition I AS O
  rw [hAI,hX,hUnion] at hMass
  by_cases hk : I.card ≤ X.card
  · obtain ⟨w,hw,hl,he⟩ := H.fill_inside_a_short_shared_occupants A hp hq hne O hO hk
    have hl' : w.length ≤ 3*X.card+Y.card+2*(I \ O).card := hl
    refine ⟨w,hw,?_ ,he⟩
    change w.length ≤ 4*(AS \ O).card+2*(Y \ O).card
    rw [hY]
    omega
  · obtain ⟨w,hw,hl,he⟩ := H.fill_inside_a_long_shared_occupants A hp hq hne O hO (by
      change X.card ≤ I.card
      omega)
    have hl' : w.length ≤ 4*(AS \ O).card+Y.card+1 := hl
    have hYPos : 0 < Y.card := H.sdiffB_card_pos
    refine ⟨w,hw,?_ ,he⟩
    change w.length ≤ 4*(AS \ O).card+2*(Y \ O).card
    rw [hY]
    omega

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)
theorem TwoCycleSetup.fill_when_only_shared_occupied
    {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a ∪ movedSet A b)
    (hq : q ∈ movedSet A a ∪ movedSet A b) (hne : p ≠ q)
    (O : Finset Q)
    (hO : 2 ≤ ((movedSet A a ∩ movedSet A b) ∩ O).card)
    (hEmptyX : ∀ z ∈ movedSet A a \ movedSet A b, z ∉ O)
    (hEmptyY : ∀ z ∈ movedSet A b \ movedSet A a, z ∉ O) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4 * ((movedSet A a ∪ movedSet A b) \ O).card ∧
      A.image ({p,q} : Finset Q) w ⊆ O := by
  have ha : (movedSet A a \ O).card + ((movedSet A b \ movedSet A a) \ O).card =
      ((movedSet A a ∪ movedSet A b) \ O).card := cycle_holes_partition _ _ _
  have hb : (movedSet A b \ O).card + ((movedSet A a \ movedSet A b) \ O).card =
      ((movedSet A a ∪ movedSet A b) \ O).card := by
    rw [Finset.union_comm]; exact cycle_holes_partition _ _ _
  have localA : ∀ x y : Q, x ∈ movedSet A a → y ∈ movedSet A a → x ≠ y →
      ∃ w : List α, WordIn ({b,a} : Set α) w ∧
        w.length ≤ 4 * (movedSet A a \ O).card + 2 * ((movedSet A b \ movedSet A a) \ O).card ∧
        A.image ({x,y} : Finset Q) w ⊆ O := by
    intro x y hx hy hne'
    simpa only [Set.pair_comm a b] using H.same_a_weighted_shared_only A hx hy hne' O hO hEmptyX hEmptyY
  have localB : ∀ x y : Q, x ∈ movedSet A b → y ∈ movedSet A b → x ≠ y →
      ∃ w : List α, WordIn ({a,b} : Set α) w ∧
        w.length ≤ 4 * (movedSet A b \ O).card + 2 * ((movedSet A a \ movedSet A b) \ O).card ∧
        A.image ({x,y} : Finset Q) w ⊆ O := by
    intro x y hx hy hne'
    simpa only [Set.pair_comm b a] using H.symm.same_a_weighted_shared_only A hx hy hne' O (by rwa [Finset.inter_comm (movedSet A b) (movedSet A a)]) hEmptyY hEmptyX
  by_cases hA : p ∈ movedSet A a ∧ q ∈ movedSet A a
  · obtain ⟨w,hw,hl,he⟩ := H.same_a_weighted_shared_only A hA.1 hA.2 hne O hO hEmptyX hEmptyY
    exact ⟨w,hw,by omega,he⟩
  by_cases hB : p ∈ movedSet A b ∧ q ∈ movedSet A b
  · obtain ⟨w,hw,hl,he⟩ := localB p q hB.1 hB.2 hne
    exact ⟨w,hw,by omega,he⟩
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < ((movedSet A a ∩ movedSet A b) ∩ O).card by omega)
  have hGoalA : ∃ x ∈ movedSet A a, x ∈ O :=
    ⟨x,(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1,(Finset.mem_inter.mp hx).2⟩
  have hGoalB : ∃ x ∈ movedSet A b, x ∈ O :=
    ⟨x,(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2,(Finset.mem_inter.mp hx).2⟩
  rcases Finset.mem_union.mp hp with hpA | hpB
  · have hqNotA : q ∉ movedSet A a := fun hh => hA ⟨hpA,hh⟩
    have hqB := (Finset.mem_union.mp hq).resolve_left hqNotA
    have hpNotB : p ∉ movedSet A b := fun hh => hB ⟨hh,hqB⟩
    exact H.fill_mixed_from_weighted_same A (Finset.mem_sdiff.mpr ⟨hpA,hpNotB⟩)
      (Finset.mem_sdiff.mpr ⟨hqB,hqNotA⟩) O hGoalB localB
  · have hqNotB : q ∉ movedSet A b := fun hh => hB ⟨hpB,hh⟩
    have hqA := (Finset.mem_union.mp hq).resolve_right hqNotB
    have hpNotA : p ∉ movedSet A a := fun hh => hA ⟨hh,hqA⟩
    simpa only [Set.pair_comm b a,Finset.union_comm (movedSet A b) (movedSet A a)] using
      H.symm.fill_mixed_from_weighted_same A (Finset.mem_sdiff.mpr ⟨hpB,hpNotA⟩)
        (Finset.mem_sdiff.mpr ⟨hqA,hqNotB⟩) O hGoalA localA

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem TwoCycleSetup.fill_split_two_private_a
    {a b : α} (H : TwoCycleSetup A a b)
    {u v : Q} (hu : u ∈ movedSet A a \ movedSet A b)
    (hv : v ∈ movedSet A a ∩ movedSet A b)
    (O : Finset Q) (hO : 2 ≤ ((movedSet A a \ movedSet A b) ∩ O).card) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 3*(movedSet A a ∩ movedSet A b).card +
        (movedSet A b \ movedSet A a).card + 2*((movedSet A a \ movedSet A b) \ O).card + 1 ∧
      (u = iterStep A a (movedSet A a ∩ movedSet A b).card H.qa →
        w.length ≤ 2*(movedSet A a ∩ movedSet A b).card +
          (movedSet A b \ movedSet A a).card + 2*((movedSet A a \ movedSet A b) \ O).card + 1) ∧
      A.image ({u,v} : Finset Q) w ⊆ O := by
  let AS := movedSet A a
  let BS := movedSet A b
  let I := AS ∩ BS
  let X := AS \ BS
  let Y := BS \ AS
  let hX := (X \ O).card
  let z := iterStep A a I.card H.qa
  let t := iterStep A a (I.card-1) H.qa
  have hO' : 2 ≤ (X∩O).card := hO
  have hAS : AS.card = X.card+I.card := H.card_movedSet_a
  have hBS : BS.card = Y.card+I.card := H.card_movedSet_b
  have hIPos : 0 < I.card := H.inter_card_pos
  have ht : t ∈ I := by
    have hh : I = cycleArc A a H.qa I.card := H.hArcA
    apply (show cycleArc A a H.qa I.card ⊆ I by rw [← hh])
    exact (mem_cycleArc A).mpr ⟨_,by omega,rfl⟩
  have hz : z ∈ X := H.first_private_head_mem A
  have hzt : A.step t a = z := by
    dsimp [t,z]
    rw [← iterStep_succ]
    have hm : I.card - 1 + 1 = I.card := by omega
    rw [hm]
  have hArc : X = cycleArc A a z X.card := H.sdiff_eq_cycleArc
  have hArcO : (cycleArc A a z X.card ∩ O).Nonempty := by
    rw [← hArc]; exact Finset.card_pos.mp (by omega)
  obtain ⟨i,_,hiL,hiO,hFirst⟩ := exists_first_hit_in_arc_with_minimality A H.hCa
    (Finset.mem_sdiff.mp hz).1 (Finset.card_le_card Finset.sdiff_subset) O hArcO
  rw [← hArc] at hiL
  have hiL' : i ≤ hX := hiL
  let G := X.filter (fun s => iterStep A a (i+1) s ∈ O)
  have hGL : (X∩O).card-1 ≤ G.card := by
    have gg := arc_preimage_card_ge_after_first_hit A (width := X.card) O hFirst
    rw [← hArc] at gg
    exact gg
  have hGoodX : (X∩G).Nonempty := by
    obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0 < G.card by omega)
    exact ⟨g,Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hg).1,hg⟩⟩
  have hXMass : hX + (X∩O).card = X.card := by
    have hs : X \ O = X \ (X ∩ O) := by ext s; by_cases hh : s ∈ X <;> simp [hh]
    change (X \ O).card+(X∩O).card=X.card
    rw [hs,Finset.card_sdiff_of_subset Finset.inter_subset_left]
    have hl : (X∩O).card ≤ X.card := Finset.card_le_card Finset.inter_subset_left
    omega
  have hGsubX : G ⊆ X := fun s hs => (Finset.mem_filter.mp hs).1
  have hGsubA : G ⊆ AS := fun s hs => (Finset.mem_sdiff.mp (hGsubX hs)).1
  have hCore : ∃ j : ℕ, j ≤ I.card+hX+1 ∧ (u=z → j≤hX+1) ∧ iterStep A a j u ∈ G := by
    by_cases huz : u=z
    · have hArcG : (cycleArc A a z X.card ∩ G).Nonempty := by rw [← hArc]; exact hGoodX
      obtain ⟨j,_,hj,hjG⟩ := exists_first_hit_in_arc A H.hCa (Finset.mem_sdiff.mp hz).1
        (Finset.card_le_card Finset.sdiff_subset) G hArcG
      rw [← hArc,Finset.card_sdiff_of_subset hGsubX] at hj
      exact ⟨j,by omega,fun _ => by omega,huz ▸ hjG⟩
    · obtain ⟨g,hg⟩ := hGoodX
      obtain ⟨j,hj,hjG⟩ := exists_short_first_hit A H.hCa (Finset.mem_sdiff.mp hu).1 G
        ⟨g,(Finset.mem_sdiff.mp (Finset.mem_inter.mp hg).1).1,(Finset.mem_inter.mp hg).2⟩
      change j ≤ (AS \ G).card at hj
      rw [Finset.card_sdiff_of_subset hGsubA] at hj
      exact ⟨j,by omega,fun hh => (huz hh).elim,hjG⟩
  obtain ⟨j,hj,hjHead,hjG⟩ := hCore
  obtain ⟨s,hs,w,hw,hwL,hwI⟩ := H.exit_inter_to_sdiff hu hv
  obtain ⟨l,hl,hlEq⟩ := H.hCb.exists_lt_iterStep_eq (Finset.mem_sdiff.mp hs).1 (Finset.mem_inter.mp ht).2
  have hwL' : w.length ≤ I.card := hwL
  have hl' : l < BS.card := hl
  have wa (n : ℕ) : WordIn ({a,b} : Set α) (List.replicate n a) :=
    wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) n
  have wb (n : ℕ) : WordIn ({a,b} : Set α) (List.replicate n b) :=
    wordIn_replicate (show b ∈ ({a,b} : Set α) by simp) n
  let s' := iterStep A a j u
  have hs' : s' ∈ X := hGsubX hjG
  have hiFix : iterStep A a (i+1) t = iterStep A a i z := by rw [iterStep_succ_left,hzt]
  refine ⟨((w ++ List.replicate j a) ++ List.replicate l b) ++ List.replicate (i+1) a,
    wordIn_append (wordIn_append (wordIn_append hw (wa j)) (wb l)) (wa (i+1)),?_,?_,?_⟩
  · change _ ≤ 3*I.card+Y.card+2*hX+1
    simp only [List.length_append,List.length_replicate]
    omega
  · intro huz
    have hj' := hjHead huz
    change _ ≤ 2*I.card+Y.card+2*hX+1
    simp only [List.length_append,List.length_replicate]
    omega
  · rw [Automaton.image_append,Automaton.image_append,Automaton.image_append,hwI,
      image_pair_eq,eval_replicate,eval_replicate,
      iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hs).2]
    change A.image (A.image ({s',s} : Finset Q) (List.replicate l b)) (List.replicate (i+1) a) ⊆ O
    rw [image_pair_eq,eval_replicate,eval_replicate,
      iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hs').2,hlEq,
      image_pair_eq,eval_replicate,eval_replicate,hiFix]
    exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_filter.mp hjG).2,Finset.singleton_subset_iff.mpr hiO⟩

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem TwoCycleSetup.fill_inside_a_only_private_a
    {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q)
    (O : Finset Q) (hO : 2 ≤ ((movedSet A a \ movedSet A b) ∩ O).card)
    (hEmptyI : ∀ z ∈ movedSet A a ∩ movedSet A b, z ∉ O) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4 * (movedSet A a \ O).card + (movedSet A b \ movedSet A a).card ∧
      A.image ({p,q} : Finset Q) w ⊆ O := by
  let AS := movedSet A a
  let BS := movedSet A b
  let I := AS ∩ BS
  let X := AS \ BS
  let Y := BS \ AS
  let hX := (X \ O).card
  let hA := (AS \ O).card
  have hMass : hA = hX+I.card := by
    have hh := cycle_holes_partition I AS O
    have hSet : AS \ I = X := by ext z; by_cases hz : z ∈ AS <;> simp [I,X,hz]
    have hUnion : I∪AS = AS := Finset.union_eq_right.mpr Finset.inter_subset_left
    have hEmpty : I \ O = I := by
      ext z
      exact ⟨fun hh => (Finset.mem_sdiff.mp hh).1,fun hh =>
        Finset.mem_sdiff.mpr ⟨hh,hEmptyI z hh⟩⟩
    rw [hSet,hUnion,hEmpty] at hh
    change I.card+hX=hA at hh
    omega
  have wordA (i : ℕ) : WordIn ({a,b} : Set α) (List.replicate i a) :=
    wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) i
  rcases pair_hit_or_cycle_short A H.hCa hp hq O with ⟨i,hi,hpi,hqi⟩ | hShort
  · have hi' : i ≤ 2*hA := hi
    refine ⟨List.replicate i a,wordA i,?_,?_⟩
    · change (List.replicate i a).length ≤ 4*hA+Y.card
      rw [List.length_replicate]
      omega
    · rw [image_pair_eq,eval_replicate,eval_replicate]
      exact Finset.insert_subset_iff.mpr ⟨hpi,Finset.singleton_subset_iff.mpr hqi⟩
  · have hLong : AS.card ≤ 2*hA := hShort
    have hAS : AS.card = X.card+I.card := H.card_movedSet_a
    by_cases hk : X.card ≤ I.card
    · obtain ⟨v,hv,i,hi,hImg⟩ := H.rotate_to_private_head A hp hq hne hk
      let u := iterStep A a I.card H.qa
      have hu : u ∈ X := H.first_private_head_mem A
      obtain ⟨w,hw,_,hLen,hFill⟩ := H.fill_split_two_private_a A hu hv O hO
      have hL : w.length ≤ 2*I.card+Y.card+2*hX+1 := hLen rfl
      have hi' : i < AS.card := hi
      refine ⟨List.replicate i a ++ w,wordIn_append (wordA i) hw,?_,?_⟩
      · change _ ≤ 4*hA+Y.card
        simp only [List.length_append,List.length_replicate]
        omega
      · rwa [Automaton.image_append,hImg]
    · obtain ⟨u,hu,v,hv,i,hi,hImg⟩ := H.split_a_to_private_inter A hp hq hne
      have hi' : i ≤ max X.card I.card-1 := hi
      rw [max_eq_left (by omega : I.card ≤ X.card)] at hi'
      obtain ⟨w,hw,hLen,_,hFill⟩ := H.fill_split_two_private_a A hu hv O hO
      have hL : w.length ≤ 3*I.card+Y.card+2*hX+1 := hLen
      refine ⟨List.replicate i a ++ w,wordIn_append (wordA i) hw,?_,?_⟩
      · change _ ≤ 4*hA+Y.card
        simp only [List.length_append,List.length_replicate]
        omega
      · rwa [Automaton.image_append,hImg]

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem TwoCycleSetup.extend_same_a_when_b_private_empty
  {a b : α} (H : TwoCycleSetup A a b) (O : Finset Q)
  (hEmptyY : ∀ z ∈ movedSet A b \ movedSet A a, z ∉ O)
  (hLocal : ∀ s t : Q, s ∈ movedSet A a → t ∈ movedSet A a → s ≠ t →
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4*(movedSet A a \ O).card + (movedSet A b \ movedSet A a).card ∧
      A.image ({s,t} : Finset Q) w ⊆ O)
  {p q : Q} (hp : p ∈ movedSet A a ∪ movedSet A b)
  (hq : q ∈ movedSet A a ∪ movedSet A b) (hne : p ≠ q) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4*((movedSet A a ∪ movedSet A b) \ O).card ∧
      A.image ({p,q} : Finset Q) w ⊆ O := by
  let AS := movedSet A a
  let BS := movedSet A b
  let y := (BS \ AS).card
  let rA := (AS \ O).card
  let r := ((AS∪BS) \ O).card
  have hY : (BS \ AS) \ O = BS \ AS := by
    ext z
    exact ⟨fun hz => (Finset.mem_sdiff.mp hz).1,fun hz =>
      Finset.mem_sdiff.mpr ⟨hz,hEmptyY z hz⟩⟩
  have hR := cycle_holes_partition AS BS O
  rw [hY] at hR
  change rA+y=r at hR
  have finish : ∀ (pre : List α), WordIn ({a,b} : Set α) pre →
      pre.length ≤ 3*y → A.image ({p,q} : Finset Q) pre ⊆ AS →
      ∃ w : List α, WordIn ({a,b} : Set α) w ∧ w.length ≤ 4*r ∧
        A.image ({p,q} : Finset Q) w ⊆ O := by
    intro pre hpW hpL hpS
    have hBij := bijective_eval_of_singleCycle (A := A)
      (w := pre) (by
        intro d hd
        rcases (show d = a ∨ d = b by simpa using hpW d hd) with rfl | rfl
        · exact H.hCa
        · exact H.hCb)
    rw [image_pair_eq] at hpS
    obtain ⟨w,hw,hl,he⟩ := hLocal (A.eval p pre) (A.eval q pre)
      (hpS (by simp)) (hpS (by simp)) (fun hh => hne (hBij.1 hh))
    have hl' : w.length ≤ 4*rA+y := hl
    refine ⟨pre ++ w, wordIn_append hpW hw, ?_, ?_⟩
    · rw [List.length_append]; omega
    · rwa [Automaton.image_append,image_pair_eq]
  by_cases hA : p ∈ AS ∧ q ∈ AS
  · exact finish [] (wordIn_nil _) (by simp) (by
      rw [image_pair_eq]; exact Finset.insert_subset_iff.mpr ⟨hA.1,Finset.singleton_subset_iff.mpr hA.2⟩)
  by_cases hB : p ∈ BS ∧ q ∈ BS
  · obtain ⟨pre,hw,hl,hs⟩ := H.symm.transfer_pair_from_a_into_b A hB.1 hB.2 hne
    exact finish pre (by simpa only [Set.pair_comm b a] using hw) hl hs
  have good : ∃ x ∈ BS, x ∈ AS := ⟨H.qa,(Finset.mem_inter.mp H.hqa).2,(Finset.mem_inter.mp H.hqa).1⟩
  have prep : ∀ x z : Q, x ∈ AS \ BS → z ∈ BS →
      ∃ i ≤ y, A.image ({x,z} : Finset Q) (List.replicate i b) ⊆ AS := by
    intro x z hx hz
    obtain ⟨i,hi,hiA⟩ := exists_short_first_hit A H.hCb hz AS good
    refine ⟨i,hi,?_⟩
    rw [image_pair_eq,eval_replicate,eval_replicate,
      iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hx).2]
    exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hx).1,Finset.singleton_subset_iff.mpr hiA⟩
  rcases Finset.mem_union.mp hp with hpA | hpB
  · have hqNotA : q ∉ AS := fun hh => hA ⟨hpA,hh⟩
    have hqB := (Finset.mem_union.mp hq).resolve_left hqNotA
    have hpNotB : p ∉ BS := fun hh => hB ⟨hh,hqB⟩
    obtain ⟨i,hi,hImg⟩ := prep p q (Finset.mem_sdiff.mpr ⟨hpA,hpNotB⟩) hqB
    exact finish (List.replicate i b) (wordIn_replicate (show b ∈ ({a,b}:Set α) by simp) i)
      (by rw [List.length_replicate]; omega) hImg
  · have hqNotB : q ∉ BS := fun hh => hB ⟨hpB,hh⟩
    have hqA := (Finset.mem_union.mp hq).resolve_right hqNotB
    obtain ⟨i,hi,hImg⟩ := prep q p (Finset.mem_sdiff.mpr ⟨hqA,hqNotB⟩) hpB
    exact finish (List.replicate i b) (wordIn_replicate (show b ∈ ({a,b}:Set α) by simp) i)
      (by rw [List.length_replicate]; omega) (by simpa only [Finset.pair_comm q p] using hImg)

theorem TwoCycleSetup.fill_when_only_a_private_occupied
    {a b : α} (H : TwoCycleSetup A a b) (O : Finset Q)
    (hO : 2 ≤ ((movedSet A a \ movedSet A b) ∩ O).card)
    (hEmptyI : ∀ z ∈ movedSet A a ∩ movedSet A b, z ∉ O)
    (hEmptyY : ∀ z ∈ movedSet A b \ movedSet A a, z ∉ O)
    {p q : Q} (hp : p ∈ movedSet A a ∪ movedSet A b)
    (hq : q ∈ movedSet A a ∪ movedSet A b) (hne : p ≠ q) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4*((movedSet A a ∪ movedSet A b) \ O).card ∧
      A.image ({p,q} : Finset Q) w ⊆ O :=
  H.extend_same_a_when_b_private_empty A O hEmptyY
    (fun _ _ hs ht hne' => H.fill_inside_a_only_private_a A hs ht hne' O hO hEmptyI)
    hp hq hne

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

omit [Fintype Q] in
private theorem bad_in_target_pocket (W S O : Finset Q) (hs : S ⊆ W) :
    (W \ (S ∩ O)).card = (W \ S).card + (S \ O).card := by
  rw [Finset.card_sdiff_of_subset (Finset.inter_subset_left.trans hs)]
  have hMass : (W \ S).card = W.card-S.card := Finset.card_sdiff_of_subset hs
  rw [hMass]
  have hSet : S \ O = S \ (S ∩ O) := by ext z; by_cases hz : z∈S <;> simp [hz]
  rw [hSet,Finset.card_sdiff_of_subset Finset.inter_subset_left]
  have h1 := Finset.card_le_card hs
  have h2 : (S∩O).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
  omega

theorem TwoCycleSetup.fill_split_private_and_shared_occupants
    {a b : α} (H : TwoCycleSetup A a b)
    {u v : Q} (hu : u ∈ movedSet A a \ movedSet A b)
    (hv : v ∈ movedSet A a ∩ movedSet A b)
    (O : Finset Q)
    (hX : ((movedSet A a \ movedSet A b) ∩ O).Nonempty)
    (hI : ((movedSet A a ∩ movedSet A b) ∩ O).Nonempty) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 2*(movedSet A a ∩ movedSet A b).card +
        (movedSet A b \ movedSet A a).card +
        ((movedSet A a \ movedSet A b) \ O).card + ((movedSet A a ∩ movedSet A b) \ O).card ∧
      (u = iterStep A a (movedSet A a ∩ movedSet A b).card H.qa →
        w.length ≤ (movedSet A a ∩ movedSet A b).card +
          (movedSet A b \ movedSet A a).card +
          ((movedSet A a \ movedSet A b) \ O).card + ((movedSet A a ∩ movedSet A b) \ O).card) ∧
      A.image ({u,v} : Finset Q) w ⊆ O := by
  let AS := movedSet A a
  let BS := movedSet A b
  let I := AS ∩ BS
  let X := AS \ BS
  let Y := BS \ AS
  let xh := (X \ O).card
  let ih := (I \ O).card
  let z := iterStep A a I.card H.qa
  have hz : z ∈ X := H.first_private_head_mem A
  have hArc : X = cycleArc A a z X.card := H.sdiff_eq_cycleArc
  have hAX : AS \ X = I := by ext x; by_cases ha : x∈AS <;> by_cases hb : x∈BS <;> simp [X,I,ha,hb]
  have hBI : BS \ I = Y := by ext x; by_cases ha : x∈AS <;> by_cases hb : x∈BS <;> simp [Y,I,ha,hb]
  obtain ⟨s,hs,w,hw,hwL,hwI⟩ := H.exit_inter_to_sdiff hu hv
  have hwL' : w.length ≤ I.card := hwL
  have hMiddle : ∃ j ≤ I.card+xh, (u=z → j≤xh) ∧ iterStep A a j u ∈ X ∩ O := by
    by_cases huz : u=z
    · have hh : (cycleArc A a z X.card ∩ O).Nonempty := hArc ▸ hX
      obtain ⟨j,hjW,hj,hjO⟩ := exists_first_hit_in_arc A H.hCa (Finset.mem_sdiff.mp hz).1
        (Finset.card_le_card Finset.sdiff_subset) O hh
      rw [← hArc] at hj
      have hj' : j≤xh := hj
      have hjX : iterStep A a j z ∈ X := hArc.symm ▸ (mem_cycleArc A).mpr ⟨j,hjW,rfl⟩
      exact ⟨j,by omega,fun _ => hj',huz.symm ▸ Finset.mem_inter.mpr ⟨hjX,hjO⟩⟩
    · obtain ⟨g,hg⟩ := hX
      obtain ⟨j,hj,hjG⟩ := exists_short_first_hit A H.hCa (Finset.mem_sdiff.mp hu).1 (X∩O)
        ⟨g,(Finset.mem_sdiff.mp (Finset.mem_inter.mp hg).1).1,hg⟩
      have hh := bad_in_target_pocket AS X O Finset.sdiff_subset
      rw [hAX] at hh
      change j≤(AS \ (X∩O)).card at hj
      rw [hh] at hj
      exact ⟨j,hj,fun hh => (huz hh).elim,hjG⟩
  obtain ⟨j,hj,hjHead,hjO⟩ := hMiddle
  obtain ⟨f,hf,hfO⟩ := exists_short_first_hit A H.hCb (Finset.mem_sdiff.mp hs).1 (I∩O) (by
    obtain ⟨g,hg⟩ := hI
    exact ⟨g,(Finset.mem_inter.mp (Finset.mem_inter.mp hg).1).2,hg⟩)
  have hh := bad_in_target_pocket BS I O Finset.inter_subset_right
  rw [hBI] at hh
  change f ≤ (BS \ (I∩O)).card at hf
  rw [hh] at hf
  have hf' : f ≤ Y.card+ih := hf
  have wa : WordIn ({a,b} : Set α) (List.replicate j a) :=
    wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) j
  have wb : WordIn ({a,b} : Set α) (List.replicate f b) :=
    wordIn_replicate (show b ∈ ({a,b} : Set α) by simp) f
  refine ⟨(w ++ List.replicate j a) ++ List.replicate f b,
    wordIn_append (wordIn_append hw wa) wb,?_,?_,?_⟩
  · change _ ≤ 2*I.card+Y.card+xh+ih
    simp only [List.length_append,List.length_replicate]; omega
  · intro huz
    have hj' := hjHead huz
    change _ ≤ I.card+Y.card+xh+ih
    simp only [List.length_append,List.length_replicate]; omega
  · rw [Automaton.image_append,Automaton.image_append,hwI,image_pair_eq,eval_replicate,
      eval_replicate,iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hs).2,
      image_pair_eq,eval_replicate,eval_replicate,
      iterStep_eq_self_of_not_mem_movedSet A
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hjO).1).2]
    exact Finset.insert_subset_iff.mpr
      ⟨(Finset.mem_inter.mp hjO).2,Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hfO).2⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem TwoCycleSetup.transfer_pair_from_a_into_b_strict {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 3 * (movedSet A a \ movedSet A b).card - 1 ∧
      A.image ({p,q} : Finset Q) w ⊆ movedSet A b := by
  have hPos := H.sdiffA_card_pos
  rcases pair_hit_or_cycle_short A H.hCa hp hq (movedSet A b) with ⟨i,hi,hpi,hqi⟩ | hShort
  · refine ⟨List.replicate i a, wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) i, ?_, ?_⟩
    · rw [List.length_replicate]; omega
    · rw [image_pair_eq, eval_replicate, eval_replicate]
      exact Finset.insert_subset_iff.mpr ⟨hpi, Finset.singleton_subset_iff.mpr hqi⟩
  · obtain ⟨u,hu,s,hs,i,hi,he⟩ := H.split_a_to_private_inter A hp hq hne
    obtain ⟨v,hv,t,ht,htL,htE⟩ := H.exit_inter_to_sdiff hu hs
    obtain ⟨j,hj,hjB⟩ := exists_short_first_hit A H.hCa (Finset.mem_sdiff.mp hu).1
      (movedSet A b) ⟨H.qa,(Finset.mem_inter.mp H.hqa).1,(Finset.mem_inter.mp H.hqa).2⟩
    refine ⟨(List.replicate i a ++ t) ++ List.replicate j a,
      wordIn_append (wordIn_append (wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) i) ht)
        (wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) j), ?_, ?_⟩
    · have ha := H.card_movedSet_a
      have hk : (movedSet A a ∩ movedSet A b).card ≤ (movedSet A a \ movedSet A b).card := by omega
      rw [max_eq_left hk] at hi
      simp only [List.length_append, List.length_replicate]
      omega
    · rw [Automaton.image_append, Automaton.image_append, he, htE, image_pair_eq,
        eval_replicate, eval_replicate,
        iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hv).2]
      exact Finset.insert_subset_iff.mpr ⟨hjB, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hv).1⟩

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem TwoCycleSetup.fill_inside_a_private_and_shared
    {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q)
    (O : Finset Q)
    (hX : ((movedSet A a \ movedSet A b) ∩ O).Nonempty)
    (hI : ((movedSet A a ∩ movedSet A b) ∩ O).Nonempty) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4*(movedSet A a \ O).card + (movedSet A b \ movedSet A a).card + 1 ∧
      A.image ({p,q} : Finset Q) w ⊆ O := by
  let AS := movedSet A a
  let BS := movedSet A b
  let I := AS ∩ BS
  let X := AS \ BS
  let Y := BS \ AS
  let hXc := (X \ O).card
  let hIc := (I \ O).card
  let hA := (AS \ O).card
  have hXEq : AS \ I = X := by ext z; by_cases hz : z∈AS <;> simp [I,X,hz]
  have hUnion : I ∪ AS = AS := Finset.union_eq_right.mpr Finset.inter_subset_left
  have hMass := cycle_holes_partition I AS O
  rw [hXEq,hUnion] at hMass
  change hIc+hXc=hA at hMass
  have hAS : AS.card = X.card+I.card := H.card_movedSet_a
  have wa (n : ℕ) : WordIn ({a,b} : Set α) (List.replicate n a) :=
    wordIn_replicate (show a ∈ ({a,b}:Set α) by simp) n
  rcases pair_hit_or_cycle_short A H.hCa hp hq O with ⟨i,hi,hpi,hqi⟩ | hShort
  · have hi' : i≤2*hA := hi
    refine ⟨List.replicate i a,wa i,?_,?_⟩
    · change (List.replicate i a).length≤4*hA+Y.card+1
      rw [List.length_replicate]; omega
    · rw [image_pair_eq,eval_replicate,eval_replicate]
      exact Finset.insert_subset_iff.mpr ⟨hpi,Finset.singleton_subset_iff.mpr hqi⟩
  · have hShort' : AS.card≤2*hA := hShort
    by_cases hk : I.card≤X.card
    · obtain ⟨u,hu,v,hv,i,hi,hImg⟩ := H.split_a_to_private_inter A hp hq hne
      have hi' : i≤max X.card I.card-1 := hi
      rw [max_eq_left hk] at hi'
      obtain ⟨w,hw,hl,_,he⟩ := H.fill_split_private_and_shared_occupants A hu hv O hX hI
      have hl' : w.length≤2*I.card+Y.card+hXc+hIc := hl
      refine ⟨List.replicate i a ++ w,wordIn_append (wa i) hw,?_,?_⟩
      · change _ ≤4*hA+Y.card+1
        simp only [List.length_append,List.length_replicate]; omega
      · rwa [Automaton.image_append,hImg]
    · have hk' : X.card≤I.card := by omega
      by_cases hTwo : 2≤(I∩O).card
      · exact H.fill_inside_a_long_shared_occupants A hp hq hne O hTwo hk'
      · have hOcc : (I∩O).card=1 := by
          have hPos := Finset.card_pos.mpr hI
          change 0 < (I∩O).card at hPos
          omega
        have hSet : I \ O = I \ (I∩O) := by ext z; by_cases hz : z∈I <;> simp [hz]
        have hIcEq : hIc = I.card-1 := by
          change (I \ O).card=I.card-1
          rw [hSet,Finset.card_sdiff_of_subset Finset.inter_subset_left,hOcc]
        obtain ⟨v,hv,i,hi,hImg⟩ := H.rotate_to_private_head A hp hq hne hk'
        let u := iterStep A a I.card H.qa
        have hu : u ∈ X := H.first_private_head_mem A
        obtain ⟨w,hw,_,hHead,he⟩ := H.fill_split_private_and_shared_occupants A hu hv O hX hI
        have hl' : w.length≤I.card+Y.card+hXc+hIc := hHead rfl
        have hi' : i<AS.card := hi
        refine ⟨List.replicate i a ++ w,wordIn_append (wa i) hw,?_,?_⟩
        · change _ ≤4*hA+Y.card+1
          simp only [List.length_append,List.length_replicate]; omega
        · rwa [Automaton.image_append,hImg]

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem TwoCycleSetup.extend_same_a_when_b_private_empty_extra_one
  {a b : α} (H : TwoCycleSetup A a b) (O : Finset Q)
  (hEmptyY : ∀ z ∈ movedSet A b \ movedSet A a, z ∉ O)
  (hLocal : ∀ s t : Q, s ∈ movedSet A a → t ∈ movedSet A a → s ≠ t →
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4*(movedSet A a \ O).card + (movedSet A b \ movedSet A a).card + 1 ∧
      A.image ({s,t} : Finset Q) w ⊆ O)
  {p q : Q} (hp : p ∈ movedSet A a ∪ movedSet A b)
  (hq : q ∈ movedSet A a ∪ movedSet A b) (hne : p ≠ q) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4*((movedSet A a ∪ movedSet A b) \ O).card ∧
      A.image ({p,q} : Finset Q) w ⊆ O := by
  let AS := movedSet A a
  let BS := movedSet A b
  let y := (BS \ AS).card
  let rA := (AS \ O).card
  let r := ((AS∪BS) \ O).card
  have hY : (BS \ AS) \ O = BS \ AS := by
    ext z
    exact ⟨fun hz => (Finset.mem_sdiff.mp hz).1,fun hz =>
      Finset.mem_sdiff.mpr ⟨hz,hEmptyY z hz⟩⟩
  have hR := cycle_holes_partition AS BS O
  rw [hY] at hR
  change rA+y=r at hR
  have hyPos : 0 < y := H.sdiffB_card_pos
  have finish : ∀ (pre : List α), WordIn ({a,b} : Set α) pre →
      pre.length ≤ 3*y-1 → A.image ({p,q} : Finset Q) pre ⊆ AS →
      ∃ w : List α, WordIn ({a,b} : Set α) w ∧ w.length ≤ 4*r ∧
        A.image ({p,q} : Finset Q) w ⊆ O := by
    intro pre hpW hpL hpS
    have hBij := bijective_eval_of_singleCycle (A := A)
      (w := pre) (by
        intro d hd
        rcases (show d = a ∨ d = b by simpa using hpW d hd) with rfl | rfl
        · exact H.hCa
        · exact H.hCb)
    rw [image_pair_eq] at hpS
    obtain ⟨w,hw,hl,he⟩ := hLocal (A.eval p pre) (A.eval q pre)
      (hpS (by simp)) (hpS (by simp)) (fun hh => hne (hBij.1 hh))
    have hl' : w.length ≤ 4*rA+y+1 := hl
    refine ⟨pre ++ w, wordIn_append hpW hw, ?_, ?_⟩
    · rw [List.length_append]; omega
    · rwa [Automaton.image_append,image_pair_eq]
  by_cases hA : p ∈ AS ∧ q ∈ AS
  · exact finish [] (wordIn_nil _) (by simp) (by
      rw [image_pair_eq]; exact Finset.insert_subset_iff.mpr ⟨hA.1,Finset.singleton_subset_iff.mpr hA.2⟩)
  by_cases hB : p ∈ BS ∧ q ∈ BS
  · obtain ⟨pre,hw,hl,hs⟩ := H.symm.transfer_pair_from_a_into_b_strict A hB.1 hB.2 hne
    exact finish pre (by simpa only [Set.pair_comm b a] using hw) hl hs
  have good : ∃ x ∈ BS, x ∈ AS := ⟨H.qa,(Finset.mem_inter.mp H.hqa).2,(Finset.mem_inter.mp H.hqa).1⟩
  have prep : ∀ x z : Q, x ∈ AS \ BS → z ∈ BS →
      ∃ i ≤ y, A.image ({x,z} : Finset Q) (List.replicate i b) ⊆ AS := by
    intro x z hx hz
    obtain ⟨i,hi,hiA⟩ := exists_short_first_hit A H.hCb hz AS good
    refine ⟨i,hi,?_⟩
    rw [image_pair_eq,eval_replicate,eval_replicate,
      iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hx).2]
    exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hx).1,Finset.singleton_subset_iff.mpr hiA⟩
  rcases Finset.mem_union.mp hp with hpA | hpB
  · have hqNotA : q ∉ AS := fun hh => hA ⟨hpA,hh⟩
    have hqB := (Finset.mem_union.mp hq).resolve_left hqNotA
    have hpNotB : p ∉ BS := fun hh => hB ⟨hh,hqB⟩
    obtain ⟨i,hi,hImg⟩ := prep p q (Finset.mem_sdiff.mpr ⟨hpA,hpNotB⟩) hqB
    exact finish (List.replicate i b) (wordIn_replicate (show b ∈ ({a,b}:Set α) by simp) i)
      (by rw [List.length_replicate]; omega) hImg
  · have hqNotB : q ∉ BS := fun hh => hB ⟨hpB,hh⟩
    have hqA := (Finset.mem_union.mp hq).resolve_right hqNotB
    obtain ⟨i,hi,hImg⟩ := prep q p (Finset.mem_sdiff.mpr ⟨hqA,hqNotB⟩) hpB
    exact finish (List.replicate i b) (wordIn_replicate (show b ∈ ({a,b}:Set α) by simp) i)
      (by rw [List.length_replicate]; omega) (by simpa only [Finset.pair_comm q p] using hImg)

theorem TwoCycleSetup.fill_when_a_private_and_shared_occupied
    {a b : α} (H : TwoCycleSetup A a b) (O : Finset Q)
    (hX : ((movedSet A a \ movedSet A b) ∩ O).Nonempty)
    (hI : ((movedSet A a ∩ movedSet A b) ∩ O).Nonempty)
    (hEmptyY : ∀ z ∈ movedSet A b \ movedSet A a, z ∉ O)
    {p q : Q} (hp : p ∈ movedSet A a ∪ movedSet A b)
    (hq : q ∈ movedSet A a ∪ movedSet A b) (hne : p ≠ q) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4*((movedSet A a ∪ movedSet A b) \ O).card ∧
      A.image ({p,q} : Finset Q) w ⊆ O :=
  H.extend_same_a_when_b_private_empty_extra_one A O hEmptyY
    (fun _ _ hs ht hne' => H.fill_inside_a_private_and_shared A hs ht hne' O hX hI)
    hp hq hne

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem TwoCycleSetup.fill_pair_with_hole_count
    {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a ∪ movedSet A b)
    (hq : q ∈ movedSet A a ∪ movedSet A b) (hne : p ≠ q)
    (O : Finset Q) (hO : 2 ≤ (O ∩ (movedSet A a ∪ movedSet A b)).card) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 4*((movedSet A a ∪ movedSet A b) \ O).card ∧
      A.image ({p,q} : Finset Q) w ⊆ O := by
  classical
  let U := movedSet A a
  let V := movedSet A b
  let X := U \ V
  let Y := V \ U
  let I := U ∩ V
  have hN : 2 ≤ (O ∩ (U ∪ V)).card := hO
  have hEmpty (S : Finset Q) (h : ¬ (S∩O).Nonempty) : ∀ x∈S, x∉O :=
    fun x hx ho => h ⟨x,Finset.mem_inter.mpr ⟨hx,ho⟩⟩
  have hParts : ∀ x ∈ U ∪ V, x ∈ X ∨ x ∈ Y ∨ x ∈ I := by
    intro x hx
    rcases Finset.mem_union.mp hx with hu | hv
    · by_cases hv : x∈V
      · exact Or.inr (Or.inr (Finset.mem_inter.mpr ⟨hu,hv⟩))
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hu,hv⟩)
    · by_cases hu : x∈U
      · exact Or.inr (Or.inr (Finset.mem_inter.mpr ⟨hu,hv⟩))
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hv,hu⟩))
  by_cases hX : (X∩O).Nonempty
  · by_cases hY : (Y∩O).Nonempty
    · exact H.fill_when_both_private_occupied A hp hq hne O hX hY
    · by_cases hI : (I∩O).Nonempty
      · exact H.fill_when_a_private_and_shared_occupied A O hX hI (hEmpty Y hY) hp hq hne
      · have hSub : O ∩ (U∪V) ⊆ X∩O := by
          intro z hz
          obtain ⟨hzO,hzUV⟩ := Finset.mem_inter.mp hz
          rcases hParts z hzUV with hx | hy | hi
          · exact Finset.mem_inter.mpr ⟨hx,hzO⟩
          · exact (hEmpty Y hY z hy hzO).elim
          · exact (hEmpty I hI z hi hzO).elim
        exact H.fill_when_only_a_private_occupied A O (hN.trans (Finset.card_le_card hSub))
          (hEmpty I hI) (hEmpty Y hY) hp hq hne
  · by_cases hY : (Y∩O).Nonempty
    · have hp' : p ∈ V∪U := by simpa only [Finset.union_comm V U] using hp
      have hq' : q ∈ V∪U := by simpa only [Finset.union_comm V U] using hq
      by_cases hI : (I∩O).Nonempty
      · have hI' : ((V∩U)∩O).Nonempty := by simpa only [Finset.inter_comm V U] using hI
        obtain ⟨w,hw,hl,he⟩ :=
          H.symm.fill_when_a_private_and_shared_occupied A O hY hI' (hEmpty X hX) hp' hq' hne
        rw [Finset.union_comm (movedSet A b) (movedSet A a)] at hl
        exact ⟨w, by simpa only [Set.pair_comm b a] using hw, hl, he⟩
      · have hSub : O ∩ (U∪V) ⊆ Y∩O := by
          intro z hz
          obtain ⟨hzO,hzUV⟩ := Finset.mem_inter.mp hz
          rcases hParts z hzUV with hx | hy | hi
          · exact (hEmpty X hX z hx hzO).elim
          · exact Finset.mem_inter.mpr ⟨hy,hzO⟩
          · exact (hEmpty I hI z hi hzO).elim
        have hEmptyI : ∀ z∈V∩U, z∉O := by simpa only [Finset.inter_comm V U] using hEmpty I hI
        obtain ⟨w,hw,hl,he⟩ :=
          H.symm.fill_when_only_a_private_occupied A O (hN.trans (Finset.card_le_card hSub))
            hEmptyI (hEmpty X hX) hp' hq' hne
        rw [Finset.union_comm (movedSet A b) (movedSet A a)] at hl
        exact ⟨w, by simpa only [Set.pair_comm b a] using hw, hl, he⟩
    · have hSub : O ∩ (U∪V) ⊆ I∩O := by
        intro z hz
        obtain ⟨hzO,hzUV⟩ := Finset.mem_inter.mp hz
        rcases hParts z hzUV with hx | hy | hi
        · exact (hEmpty X hX z hx hzO).elim
        · exact (hEmpty Y hY z hy hzO).elim
        · exact Finset.mem_inter.mpr ⟨hi,hzO⟩
      exact H.fill_when_only_shared_occupied A hp hq hne O
        (hN.trans (Finset.card_le_card hSub)) (hEmpty X hX) (hEmpty Y hY)

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem twoCycleHoleFill_verified : TwoCycleHoleFill A := by
  intro a b H O p q hp hq hne hO
  obtain ⟨w,hw,hl,he⟩ := H.fill_pair_with_hole_count A hp hq hne O hO
  rw [image_pair_eq] at he
  exact ⟨w,hw,hl,he (by simp),he (by simp)⟩

theorem supported_all_pairs_of_same_support (hSame : SameSupportHoleFill A) (O : Finset Q) :
    ∀ (W : Finset Q) (Γ : Set α), SupportedCycleFamily A W Γ →
      IncomparableCycleSupports A Γ → (∀ a ∈ Γ, movedSet A a ≠ W) →
      ∀ p ∈ W, ∀ q ∈ W, p ≠ q → 2 ≤ (O ∩ W).card →
        SupportedPairFill A W Γ O p q :=
  supported_all_pairs_of_local_cases A (twoCycleHoleFill_verified A) hSame O

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem prepend_empty_retiring_cycle
    {a b : α} (H : TwoCycleSetup A a b) {Γ : Set α} (ha : a ∈ Γ) (hb : b ∈ Γ)
    (T O : Finset Q) (hB : movedSet A b ⊆ T)
    (hDisjoint : Disjoint (movedSet A a \ movedSet A b) T)
    (hEmpty : ∀ z ∈ movedSet A a \ movedSet A b, z ∉ O)
    (hTail : ∀ x ∈ movedSet A b, ∀ y ∈ movedSet A b, x ≠ y →
       SupportedPairFill A T Γ O x y)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q) :
    SupportedPairFill A (movedSet A a ∪ T) Γ O p q := by
  obtain ⟨u,hu,huLen,huImg⟩ := H.transfer_pair_from_a_into_b A hp hq hne
  have huΓ : WordIn Γ u := by
    intro d hd
    rcases (show d=a ∨ d=b by simpa using hu d hd) with rfl | rfl
    · exact ha
    · exact hb
  have hCycle : ∀ d ∈ u, IsSingleCycle A d := by
    intro d hd
    rcases (show d=a ∨ d=b by simpa using hu d hd) with rfl | rfl
    · exact H.hCa
    · exact H.hCb
  have hinj := (bijective_eval_of_singleCycle (A := A) hCycle).1
  rw [image_pair_eq] at huImg
  obtain ⟨v,hv,hvLen,hvp,hvq⟩ := hTail _ (huImg (by simp)) _
    (huImg (by simp)) (fun he => hne (hinj he))
  let D := movedSet A a \ movedSet A b
  have hD : D \ O = D := by
    ext x
    exact ⟨fun hx => (Finset.mem_sdiff.mp hx).1,
      fun hx => Finset.mem_sdiff.mpr ⟨hx,hEmpty x hx⟩⟩
  have hSum := disjoint_holes_bound (S := D) (T := T)
    (R := movedSet A a ∪ T) (O := O) hDisjoint
    (fun x hx => Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hx).1))
    (fun x hx => Finset.mem_union.mpr (Or.inr hx))
  rw [hD] at hSum
  have huLen' : u.length ≤ 3*D.card := huLen
  refine ⟨u ++ v,wordIn_append huΓ hv,?_,?_,?_⟩
  · rw [List.length_append]
    omega
  · rwa [Automaton.eval_append]
  · rwa [Automaton.eval_append]

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem TwoCycleSetup.place_unique_private_guard
    {a b : α} (H : TwoCycleSetup A a b) {p q o : Q}
    (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q)
    (ho : o ∈ movedSet A a \ movedSet A b) (O : Finset Q)
    (hUnique : movedSet A a ∩ O = {o}) :
    ∃ z ∈ movedSet A b \ movedSet A a, ∃ w : List α,
      WordIn ({a,b} : Set α) w ∧
      w.length ≤ 3*(movedSet A a \ O).card ∧ A.image ({p,q} : Finset Q) w = {o,z} := by
  obtain ⟨u,hu,v,hv,i,hi,hI⟩ := H.split_a_to_private_inter A hp hq hne
  obtain ⟨z,hz,w,hw,hwL,hwI⟩ := H.exit_inter_to_sdiff hu hv
  obtain ⟨j,hj,hjo⟩ := H.hCa.exists_lt_iterStep_eq (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp ho).1
  have hO : o∈O := (Finset.mem_inter.mp (hUnique.symm ▸ Finset.mem_singleton_self o)).2
  have hSet : movedSet A a \ O = (movedSet A a).erase o := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxA,hxO⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_erase.mpr ⟨fun h => hxO (h.symm ▸ hO), hxA⟩
    · intro hx
      obtain ⟨hne',hxA⟩ := Finset.mem_erase.mp hx
      refine Finset.mem_sdiff.mpr ⟨hxA,?_⟩
      intro hxO
      exact hne' (Finset.mem_singleton.mp (hUnique ▸ Finset.mem_inter.mpr ⟨hxA,hxO⟩))
  have hCard : (movedSet A a \ O).card = (movedSet A a).card-1 := by
    rw [hSet,Finset.card_erase_of_mem (Finset.mem_sdiff.mp ho).1]
  have hSum := H.card_movedSet_a
  have hX := H.sdiffA_card_pos
  have hMax : max (movedSet A a \ movedSet A b).card (movedSet A a ∩ movedSet A b).card ≤
      (movedSet A a).card := by omega
  have wa (n : ℕ) : WordIn ({a,b} : Set α) (List.replicate n a) :=
    wordIn_replicate (show a∈({a,b}:Set α) by simp) n
  refine ⟨z,hz,(List.replicate i a ++ w) ++ List.replicate j a,
    wordIn_append (wordIn_append (wa i) hw) (wa j),?_,?_⟩
  · rw [hCard]
    simp only [List.length_append,List.length_replicate]
    omega
  · rw [Automaton.image_append,Automaton.image_append,hI,hwI,image_pair_eq,eval_replicate,
      eval_replicate,hjo,iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hz).2]

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem fill_by_unique_retiring_guard
    {a b : α} (H : TwoCycleSetup A a b) {Γ Δ : Set α}
    (ha : a ∈ Γ) (hb : b ∈ Γ)
    (T O : Finset Q) (hTail : SupportedCycleFamily A T Δ) (hSub : Δ ⊆ Γ)
    (hB : movedSet A b ⊆ T) (hHit : (T ∩ O).Nonempty)
    {p q o : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q)
    (ho : o ∈ movedSet A a \ movedSet A b) (hoT : o ∉ T)
    (hUnique : movedSet A a ∩ O = {o}) :
    SupportedPairFill A (movedSet A a ∪ T) Γ O p q := by
  obtain ⟨z,hz,w,hw,hwLen,hImg⟩ := H.place_unique_private_guard A hp hq hne ho O hUnique
  obtain ⟨v,hv,hvLen,hvO⟩ := hTail.shortestIntoWithin A (hB (Finset.mem_sdiff.mp hz).1) O hHit
  have hoO : o ∈ O := (Finset.mem_inter.mp (hUnique.symm ▸ Finset.mem_singleton_self o)).2
  have hf : A.eval o v = o := by
    apply eval_eq_guard_of_avoiding_word A (Γ := Δ)
    intro d hd
    exact ⟨hv d hd, fun hMove => hoT (hTail.support_le d (hv d hd) hMove)⟩
  have hwΓ : WordIn Γ w := by
    intro d hd
    rcases (show d=a ∨ d=b by simpa using hw d hd) with rfl | rfl
    · exact ha
    · exact hb
  have h1 : (movedSet A a \ O).card ≤ ((movedSet A a ∪ T) \ O).card :=
    Finset.card_le_card (fun x hx => Finset.mem_sdiff.mpr
      ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hx).1),(Finset.mem_sdiff.mp hx).2⟩)
  have h2 : (T \ O).card ≤ ((movedSet A a ∪ T) \ O).card :=
    Finset.card_le_card (fun x hx => Finset.mem_sdiff.mpr
      ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp hx).1),(Finset.mem_sdiff.mp hx).2⟩)
  refine ⟨w ++ v, wordIn_append hwΓ (fun d hd => hSub (hv d hd)), ?_, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · have hh : A.image ({p,q} : Finset Q) (w++v) ⊆ O := by
      rw [Automaton.image_append,hImg,image_pair_eq,hf]
      exact Finset.insert_subset_iff.mpr ⟨hoO,Finset.singleton_subset_iff.mpr hvO⟩
    exact hh (A.mem_image.mpr ⟨p,by simp,rfl⟩)
  · have hh : A.image ({p,q} : Finset Q) (w++v) ⊆ O := by
      rw [Automaton.image_append,hImg,image_pair_eq,hf]
      exact Finset.insert_subset_iff.mpr ⟨hoO,Finset.singleton_subset_iff.mpr hvO⟩
    exact hh (A.mem_image.mpr ⟨q,by simp,rfl⟩)

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem fill_path_head_step
    {a b : α} (H : TwoCycleSetup A a b) {Γ Δ : Set α}
    (ha : a ∈ Γ) (hb : b ∈ Γ)
    (T O : Finset Q) (hTail : SupportedCycleFamily A T Δ) (hSub : Δ ⊆ Γ)
    (hB : movedSet A b ⊆ T)
    (hDisjoint : Disjoint (movedSet A a \ movedSet A b) T)
    (hO : 2 ≤ (O ∩ (movedSet A a ∪ T)).card)
    (hNext : (∀ z ∈ movedSet A a \ movedSet A b, z ∉ O) →
      ∀ x ∈ movedSet A b, ∀ y ∈ movedSet A b, x ≠ y → SupportedPairFill A T Γ O x y)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q) :
    SupportedPairFill A (movedSet A a ∪ T) Γ O p q := by
  classical
  let AS := movedSet A a
  let BS := movedSet A b
  by_cases hTwo : 2 ≤ (O ∩ (AS∪BS)).card
  · have hf := twoCycleHoleFill_verified A H O p q
      (Finset.mem_union.mpr (Or.inl hp)) (Finset.mem_union.mpr (Or.inl hq)) hne hTwo
    apply hf.mono_carrier_alphabet A
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union.mpr (Or.inl hx)
      · exact Finset.mem_union.mpr (Or.inr (hB hx))
    · intro c hc
      rcases (show c=a ∨ c=b by simpa using hc) with rfl | rfl
      · exact ha
      · exact hb
  · by_cases hEmpty : ∀ z ∈ AS \ BS, z ∉ O
    · exact prepend_empty_retiring_cycle A H ha hb T O hB hDisjoint hEmpty (hNext hEmpty) hp hq hne
    · push Not at hEmpty
      obtain ⟨o,ho,hoO⟩ := hEmpty
      have hoA := (Finset.mem_sdiff.mp ho).1
      have hoT : o ∉ T := fun hh => (Finset.disjoint_left.mp hDisjoint) ho hh
      have hoAB : o ∈ O ∩ (AS∪BS) := Finset.mem_inter.mpr ⟨hoO,Finset.mem_union.mpr (Or.inl hoA)⟩
      have hLe : (O∩(AS∪BS)).card ≤ 1 := by omega
      have hOnly : ∀ x ∈ O ∩ (AS∪BS), x=o := fun x hx =>
        (Finset.card_le_one.mp hLe) x hx o hoAB
      have hUnique : AS∩O = {o} := by
        ext x
        constructor
        · intro hx
          obtain ⟨hxA,hxO⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_singleton.mpr (hOnly x (Finset.mem_inter.mpr
            ⟨hxO,Finset.mem_union.mpr (Or.inl hxA)⟩))
        · intro hx
          have he := Finset.mem_singleton.mp hx
          subst x
          exact Finset.mem_inter.mpr ⟨hoA,hoO⟩
      have hHit : (T∩O).Nonempty := by
        by_contra hNone
        have hSubO : O ∩ (AS∪T) ⊆ O∩(AS∪BS) := by
          intro x hx
          obtain ⟨hxO,hxU⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_union.mp hxU with hxA | hxT
          · exact Finset.mem_inter.mpr ⟨hxO,Finset.mem_union.mpr (Or.inl hxA)⟩
          · exact (hNone ⟨x,Finset.mem_inter.mpr ⟨hxT,hxO⟩⟩).elim
        have hh := Finset.card_le_card hSubO
        change 2 ≤ (O∩(AS∪T)).card at hO
        omega
      exact fill_by_unique_retiring_guard A H ha hb T O hTail hSub hB hHit hp hq hne ho hoT hUnique

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable {A : Automaton Q α}

theorem IsChain.restrict_to {S T : Finset α} {u v : α} {L : List α}
    (h : IsChain A S u v L) (hu : u ∈ T) (hL : ∀ d ∈ L, d ∈ T) :
    IsChain A T u v L := by
  induction h with
  | refl => exact IsChain.refl hu
  | @step a c b rest ha hi hr ih =>
    exact IsChain.step hu hi (ih (hL c List.mem_cons_self)
      (fun d hd => hL d (List.mem_cons_of_mem c hd)))

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq α]
variable {A : Automaton Q α}

theorem IsChain.reachable_on_path_supports
    {S : Finset α} {u v : α} {L : List α} (h : IsChain A S u v L)
    (hc : ∀ d ∈ insert u L.toFinset, IsSingleCycle A d)
    {x y : Q} (hx : x ∈ covered A (insert u L.toFinset))
    (hy : y ∈ covered A (insert u L.toFinset)) :
    ReachOn A (insert u L.toFinset) x y := by
  let T := insert u L.toFinset
  have hRoot : u ∈ T := Finset.mem_insert_self _ _
  have hh : IsChain A T u v L :=
    h.restrict_to hRoot (fun d hd => Finset.mem_insert_of_mem (List.mem_toFinset.mpr hd))
  have reach : ∀ z ∈ covered A T, ∀ r ∈ movedSet A u, ReachOn A T r z := by
    intro z hz r hr
    obtain ⟨a,ha,hza⟩ := mem_covered_iff.mp hz
    rcases Finset.mem_insert.mp ha with he | he
    · subst a
      exact reachOn_of_isChain hc (IsChain.refl hRoot) hr hza
    · by_cases hv : v=a
      · subst a
        exact reachOn_of_isChain hc hh hr hza
      · obtain ⟨L₁,_,hPrefix⟩ := prefix_chain_of_mem hh (List.mem_toFinset.mp he) hv
        exact reachOn_of_isChain hc hPrefix hr hza
  have hCard := (hc u hRoot).card_pos
  obtain ⟨r,hr⟩ := Finset.card_pos.mp hCard
  exact reachOn_trans (reachOn_symm hc (reach x hx r hr)) (reach y hy r hr)

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq α]
variable {A : Automaton Q α}

theorem SupportedCycleFamily.on_chain
    {W : Finset Q} {Γ : Set α} (h : SupportedCycleFamily A W Γ)
    {S : Finset α} {u v : α} {L : List α} (hChain : IsChain A S u v L)
    (hLabels : ∀ d ∈ insert u L.toFinset, d ∈ Γ) :
    SupportedCycleFamily A (TruthMines.Results.CoincidingCyclesReset.covered A (insert u L.toFinset))
      (↑(insert u L.toFinset) : Set α) := by
  refine ⟨fun a ha => h.singleCycle a (hLabels a ha), ?_, ?_,
    fun a ha b hb => h.coincide a (hLabels a ha) b (hLabels b hb), ?_⟩
  · intro a ha x hx
    exact mem_covered_iff.mpr ⟨a,ha,hx⟩
  · intro x hx
    exact mem_covered_iff.mp hx
  · intro x hx y hy
    exact hChain.reachable_on_path_supports (fun a ha => h.singleCycle a (hLabels a ha)) hx hy

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset
variable {Q : Type*} [DecidableEq Q]

theorem occupied_suffix_of_empty_retirement {A B T O : Finset Q}
    (hB : B ⊆ T) (hEmpty : ∀ z ∈ A \ B, z ∉ O) :
    O ∩ (A ∪ T) = O ∩ T := by
  ext x
  constructor
  · intro hx
    obtain ⟨ho,hu⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_inter.mpr ⟨ho,?_⟩
    rcases Finset.mem_union.mp hu with ha | ht
    · by_cases hb : x ∈ B
      · exact hB hb
      · exact (hEmpty x (Finset.mem_sdiff.mpr ⟨ha,hb⟩) ho).elim
    · exact ht
  · intro hx
    obtain ⟨ho,ht⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨ho,Finset.mem_union.mpr (Or.inr ht)⟩
end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

inductive InducedFillSupports (A : Automaton Q α) (Γ : Set α) :
    α → Finset Q → Prop
  | last {a b} : TwoCycleSetup A a b → a ∈ Γ → b ∈ Γ →
      InducedFillSupports A Γ a (movedSet A a ∪ movedSet A b)
  | prepend {a b T Δ} : TwoCycleSetup A a b → a ∈ Γ → b ∈ Γ →
      SupportedCycleFamily A T Δ → Δ ⊆ Γ → movedSet A b ⊆ T →
      Disjoint (movedSet A a \ movedSet A b) T →
      InducedFillSupports A Γ b T → InducedFillSupports A Γ a (movedSet A a ∪ T)

theorem InducedFillSupports.fill {A : Automaton Q α} {Γ : Set α}
    {a : α} {W O : Finset Q} (h : InducedFillSupports A Γ a W) :
    2 ≤ (O ∩ W).card →
    ∀ p ∈ movedSet A a, ∀ q ∈ movedSet A a, p ≠ q → SupportedPairFill A W Γ O p q := by
  induction h with
  | @last a b H ha hb =>
    intro hO p hp q hq hne
    have h := twoCycleHoleFill_verified A H O p q
      (Finset.mem_union.mpr (Or.inl hp)) (Finset.mem_union.mpr (Or.inl hq)) hne hO
    exact h.mono_carrier_alphabet A (fun _ hx => hx) (by
      intro d hd
      rcases (show d=a ∨ d=b by simpa using hd) with rfl | rfl
      · exact ha
      · exact hb)
  | prepend H ha hb hFam hSub hB hDis _ ih =>
    intro hO p hp q hq hne
    refine fill_path_head_step A H ha hb _ O hFam hSub hB hDis hO ?_ hp hq hne
    intro hEmpty
    have hSuffix := occupied_suffix_of_empty_retirement hB hEmpty
    rw [hSuffix] at hO
    exact ih hO

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq α]

theorem retiring_difference_disjoint_from_induced_tail
    (A : Automaton Q α) (a b : α) (T : Finset α)
    (h : ∀ c ∈ T, c ≠ b → Disjoint (movedSet A a) (movedSet A c)) :
    Disjoint (movedSet A a \ movedSet A b) (covered A T) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨c,hc,hcx⟩ := mem_covered_iff.mp hy
  obtain ⟨hxa,hxb⟩ := Finset.mem_sdiff.mp hx
  by_cases he : c = b
  · exact hxb (he ▸ hcx)
  · exact (Finset.disjoint_left.mp (h c hc he)) hxa hcx

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

theorem IsChain.concat_routes {S : Finset α} {u v z : α} {L M : List α}
    (h : IsChain A S u v L) (g : IsChain A S v z M) : IsChain A S u z (L ++ M) := by
  induction h with
  | refl => exact g
  | step ha hInter _ ih => exact IsChain.step ha hInter (ih g)

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

theorem IsChain.suffix_at {S : Finset α} {v d : α} {L M : List α} :
    ∀ {u : α}, IsChain A S u v (L ++ d :: M) → IsChain A S d v M := by
  induction L with
  | nil =>
    intro u h
    cases h with
    | step _ _ hRest => exact hRest
  | cons c L ih =>
    intro u h
    cases h with
    | step _ _ hRest => exact ih hRest

theorem IsChain.jump_to {S : Finset α} {u v d : α} {L M : List α}
    (h : IsChain A S u v (L ++ d :: M))
    (hInter : (movedSet A u ∩ movedSet A d).Nonempty) :
    IsChain A S u v (d :: M) := by
  have hh : ∀ {x y : α} {K : List α}, IsChain A S x y K → x ∈ S := by
    intro x y K hK
    cases hK <;> assumption
  have hu : u ∈ S := hh h
  exact IsChain.step hu hInter (h.suffix_at)

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
theorem IsChain.no_long_head_contact {S : Finset α} {u v c d : α} {L M : List α}
    (h : IsChain A S u v ((c :: L) ++ d :: M))
    (hMin : ∀ K, IsChain A S u v K → ((c :: L) ++ d :: M).length ≤ K.length) :
    Disjoint (movedSet A u) (movedSet A d) := by
  rw [Finset.disjoint_left]
  intro x hxu hxd
  have hs := h.jump_to ⟨x, Finset.mem_inter.mpr ⟨hxu,hxd⟩⟩
  have hh := hMin (d::M) hs
  simp only [List.length_append,List.length_cons] at hh
  omega
end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

theorem shortest_chain_tail_minimal {S : Finset α} {u c v : α} {L : List α}
    (hu : u ∈ S) (hi : (movedSet A u ∩ movedSet A c).Nonempty)
    (hMin : ∀ K, IsChain A S u v K → (c::L).length ≤ K.length) :
    ∀ M, IsChain A S c v M → L.length ≤ M.length := by
  intro M hM
  have h := hMin (c::M) (IsChain.step hu hi hM)
  simpa using h

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

theorem shortest_chain_head_disjoint_from_nonadjacent
    {S : Finset α} {u v b : α} {L : List α}
    (h : IsChain A S u v (b::L))
    (hMin : ∀ K, IsChain A S u v K → (b::L).length ≤ K.length) :
    ∀ d ∈ L, Disjoint (movedSet A u) (movedSet A d) := by
  intro d hd
  obtain ⟨P,M,e⟩ := List.append_of_mem hd
  have hEq : b::L = (b::P) ++ d::M := congrArg (List.cons b) e
  rw [hEq] at h hMin
  exact h.no_long_head_contact hMin

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq α]
variable {A : Automaton Q α}

theorem covered_chain_cons (u b : α) (L : List α) :
    covered A (insert u (b::L).toFinset) =
      movedSet A u ∪ covered A (insert b L.toFinset) := by
  ext x
  simp only [mem_covered_iff, List.toFinset_cons, Finset.mem_insert, Finset.mem_union]
  constructor
  · rintro ⟨d,hd,hx⟩
    rcases hd with rfl | hr
    · exact Or.inl hx
    · exact Or.inr ⟨d,hr,hx⟩
  · rintro (hx | ⟨d,hd,hx⟩)
    · exact ⟨u,Or.inl rfl,hx⟩
    · exact ⟨d,Or.inr hd,hx⟩

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem fill_empty_y_center
  {a b : α} (H : TwoCycleSetup A a b) {Γ Γ₁ Γ₂ : Set α}
  (ha : a ∈ Γ) (hb : b ∈ Γ)
  (T₁ T₂ O : Finset Q)
  (h₁ : SupportedCycleFamily A T₁ Γ₁) (h₂ : SupportedCycleFamily A T₂ Γ₂)
  (hSub₁ : Γ₁ ⊆ Γ) (hSub₂ : Γ₂ ⊆ Γ)
  (hDis : Disjoint T₁ T₂)
  (hFirst : movedSet A b ⊆ T₁)
  (hInter₁ : movedSet A a ∩ T₁ ⊆ movedSet A b)
  (hHit₁ : (T₁ ∩ O).Nonempty) (hHit₂ : (T₂ ∩ O).Nonempty)
  (hJoin : (movedSet A a ∩ T₂).Nonempty)
  (hEmpty : ∀ x ∈ movedSet A a, x ∉ O)
  {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q) :
  SupportedPairFill A (movedSet A a ∪ (T₁ ∪ T₂)) Γ O p q := by
  obtain ⟨u,hu,v,hv,i,hi,hImg⟩ := H.split_a_to_private_inter A hp hq hne
  obtain ⟨z,hz,w,hw,hwL,hwI⟩ := H.exit_inter_to_sdiff hu hv
  have huT : u ∉ T₁ := fun huT =>
    (Finset.mem_sdiff.mp hu).2 (hInter₁ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hu).1,huT⟩))
  have hzT := hFirst (Finset.mem_sdiff.mp hz).1
  obtain ⟨j,hj⟩ := hJoin
  obtain ⟨f,hf,hfE⟩ := H.hCa.exists_lt_iterStep_eq (Finset.mem_sdiff.mp hu).1 (Finset.mem_inter.mp hj).1
  obtain ⟨w₁,hw₁,hw₁L,hw₁O⟩ := h₁.shortestIntoWithin A hzT O hHit₁
  let o := A.eval z w₁
  have hoT : o ∈ T₁ := h₁.eval_mem A hw₁ hzT
  have ho₂ : o ∉ T₂ := fun ht => (Finset.disjoint_left.mp hDis) hoT ht
  have hoa : o ∉ movedSet A a := fun ht => hEmpty o ht hw₁O
  obtain ⟨w₂,hw₂,hw₂L,hw₂O⟩ := h₂.shortestIntoWithin A (Finset.mem_inter.mp hj).2 O hHit₂
  have hUFix : A.eval u w₁ = u := by
    apply eval_eq_guard_of_avoiding_word A (Γ := Γ₁)
    intro d hd
    exact ⟨hw₁ d hd,fun ht => huT (h₁.support_le d (hw₁ d hd) ht)⟩
  have hOFix : A.eval o w₂ = o := by
    apply eval_eq_guard_of_avoiding_word A (Γ := Γ₂)
    intro d hd
    exact ⟨hw₂ d hd,fun ht => ho₂ (h₂.support_le d (hw₂ d hd) ht)⟩
  have hwΓ : WordIn Γ w := by
    intro d hd
    rcases (show d=a ∨ d=b by simpa using hw d hd) with rfl | rfl
    · exact ha
    · exact hb
  let P := (((List.replicate i a ++ w) ++ w₁) ++ List.replicate f a) ++ w₂
  have hWord : WordIn Γ P := wordIn_append
    (wordIn_append (wordIn_append (wordIn_append (wordIn_replicate ha i) hwΓ)
      (fun d hd => hSub₁ (hw₁ d hd))) (wordIn_replicate ha f))
    (fun d hd => hSub₂ (hw₂ d hd))
  have hP : A.image ({p,q} : Finset Q) P ⊆ O := by
    dsimp [P]
    rw [Automaton.image_append,Automaton.image_append,Automaton.image_append,
      Automaton.image_append,hImg,hwI,image_pair_eq,hUFix]
    change A.image (A.image ({u,o} : Finset Q) (List.replicate f a)) w₂ ⊆ O
    rw [image_pair_eq,eval_replicate,eval_replicate,hfE,
      iterStep_eq_self_of_not_mem_movedSet A hoa,image_pair_eq,hOFix]
    exact Finset.insert_subset_iff.mpr ⟨hw₂O,Finset.singleton_subset_iff.mpr hw₁O⟩
  let U := movedSet A a ∪ (T₁ ∪ T₂)
  have hCharge := disjoint_holes_bound (R := U) (O := O) hDis
    (fun x hx => Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hx))))
    (fun x hx => Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hx))))
  have hRoot : movedSet A a ⊆ U \ O := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hx),hEmpty x hx⟩
  have hRootCard := Finset.card_le_card hRoot
  have hm := H.card_movedSet_a
  refine ⟨P,hWord,?_,hP (A.mem_image.mpr ⟨p,by simp,rfl⟩),
    hP (A.mem_image.mpr ⟨q,by simp,rfl⟩)⟩
  change P.length ≤ 4*(U \ O).card
  simp only [P,List.length_append,List.length_replicate]
  omega

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem TwoCycleSetup.split_from_a_to_both_privates {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q) :
    ∃ u ∈ movedSet A a \ movedSet A b, ∃ v ∈ movedSet A b \ movedSet A a,
      ∃ w : List α, WordIn ({a,b} : Set α) w ∧
        w.length ≤ max (movedSet A a \ movedSet A b).card
          (movedSet A a ∩ movedSet A b).card + (movedSet A a ∩ movedSet A b).card ∧
        A.image ({p,q} : Finset Q) w = {u,v} := by
  obtain ⟨u, hu, s, hs, i, hi, hI⟩ := H.split_a_to_private_inter A hp hq hne
  obtain ⟨v, hv, w, hw, hwL, hwI⟩ := H.exit_inter_to_sdiff hu hs
  refine ⟨u, hu, v, hv, List.replicate i a ++ w,
    wordIn_append (wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) i) hw, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate]
    omega
  · rw [Automaton.image_append, hI, hwI]

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem fill_split_triangle_arms
    {Γ₁ Γ₂ : Set α} {T₁ T₂ O : Finset Q}
    (h₁ : SupportedCycleFamily A T₁ Γ₁) (h₂ : SupportedCycleFamily A T₂ Γ₂)
    (hHit₁ : (T₁ ∩ O).Nonempty) (hHit₂ : (T₂ ∩ O).Nonempty)
    (hShared : ∀ x ∈ T₁ ∩ T₂, x ∉ O)
    {u v : Q} (hu : u ∈ T₁ \ T₂) (hv : v ∈ T₂ \ T₁) :
    ∃ w : List α, WordIn (Γ₁ ∪ Γ₂) w ∧
      w.length ≤ (T₁ \ O).card + (T₂ \ O).card ∧
      A.image ({u,v} : Finset Q) w ⊆ O := by
  obtain ⟨U,hU,hUL,hUO⟩ := h₁.shortestIntoWithin A (Finset.mem_sdiff.mp hu).1 O hHit₁
  obtain ⟨V,hV,hVL,hVO⟩ := h₂.shortestIntoWithin A (Finset.mem_sdiff.mp hv).1 O hHit₂
  have hUT : A.eval u U ∈ T₁ := h₁.eval_mem A hU (Finset.mem_sdiff.mp hu).1
  have hVU : A.eval v U = v := by
    apply eval_eq_guard_of_avoiding_word A (Γ := Γ₁)
    intro d hd
    exact ⟨hU d hd, fun ht => (Finset.mem_sdiff.mp hv).2 (h₁.support_le d (hU d hd) ht)⟩
  have hUV : A.eval (A.eval u U) V = A.eval u U := by
    apply eval_eq_guard_of_avoiding_word A (Γ := Γ₂)
    intro d hd
    exact ⟨hV d hd, fun ht => hShared _ (Finset.mem_inter.mpr
      ⟨hUT,h₂.support_le d (hV d hd) ht⟩) hUO⟩
  refine ⟨U ++ V, wordIn_append (fun d hd => Or.inl (hU d hd))
    (fun d hd => Or.inr (hV d hd)), ?_, ?_⟩
  · simpa only [List.length_append] using Nat.add_le_add hUL hVL
  · rw [Automaton.image_append, image_pair_eq, hVU, image_pair_eq, hUV]
    exact Finset.insert_subset_iff.mpr ⟨hUO,Finset.singleton_subset_iff.mpr hVO⟩

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem fill_triangle_via_first_exit
    {b c : α} (H : TwoCycleSetup A b c) {Γ Γ₁ Γ₂ : Set α}
    (hb : b ∈ Γ) (hc : c ∈ Γ)
    {W L M O : Finset Q}
    (h₁ : SupportedCycleFamily A L Γ₁) (h₂ : SupportedCycleFamily A M Γ₂)
    (hSub₁ : Γ₁ ⊆ Γ) (hSub₂ : Γ₂ ⊆ Γ)
    (hB : movedSet A b ⊆ L) (hC : movedSet A c ⊆ M)
    (hI : L ∩ M = movedSet A b ∩ movedSet A c)
    (hHit₁ : (L ∩ O).Nonempty) (hHit₂ : (M ∩ O).Nonempty)
    (hShared : ∀ x ∈ L ∩ M, x ∉ O)
    {p q : Q} {E : List α} (hE : WordIn Γ E)
    (hp : A.eval p E ∈ movedSet A b) (hq : A.eval q E ∈ movedSet A b)
    (hne : A.eval p E ≠ A.eval q E)
    (hBudget : E.length + (max (max (movedSet A b \ movedSet A c).card
      (movedSet A c \ movedSet A b).card) (movedSet A b ∩ movedSet A c).card +
      (movedSet A b ∩ movedSet A c).card) + ((L \ O).card + (M \ O).card) ≤ 4*(W \ O).card) :
    SupportedPairFill A W Γ O p q := by
  obtain ⟨u,hu,v,hv,S,hS,hSL,hSI⟩ := H.split_from_a_to_both_privates A hp hq hne
  have huL := hB (mem_sdiff.mp hu).1
  have hvM := hC (mem_sdiff.mp hv).1
  have huM : u ∉ M := by
    intro h
    have hm := mem_inter.mpr ⟨huL,h⟩
    rw [hI] at hm
    exact (mem_sdiff.mp hu).2 (mem_inter.mp hm).2
  have hvL : v ∉ L := by
    intro h
    have hm := mem_inter.mpr ⟨h,hvM⟩
    rw [hI] at hm
    exact (mem_sdiff.mp hv).2 (mem_inter.mp hm).1
  obtain ⟨T,hT,hTL,hTI⟩ := fill_split_triangle_arms A h₁ h₂ hHit₁ hHit₂ hShared
    (mem_sdiff.mpr ⟨huL,huM⟩) (mem_sdiff.mpr ⟨hvM,hvL⟩)
  have hS' : WordIn Γ S := by
    intro d hd
    rcases (show d = b ∨ d = c by simpa using hS d hd) with rfl | rfl
    · exact hb
    · exact hc
  have hT' : WordIn Γ T := fun d hd => (hT d hd).elim (hSub₁ ·) (hSub₂ ·)
  have hImage : A.image ({p,q} : Finset Q) ((E ++ S) ++ T) ⊆ O := by
    rw [Automaton.image_append, Automaton.image_append, image_pair_eq A p q E, hSI]
    exact hTI
  have hSL' : S.length ≤ max (max (movedSet A b \ movedSet A c).card
      (movedSet A c \ movedSet A b).card) (movedSet A b ∩ movedSet A c).card +
      (movedSet A b ∩ movedSet A c).card :=
    hSL.trans (Nat.add_le_add_right (max_le_max (le_max_left _ _) (le_refl _)) _)
  refine ⟨(E ++ S) ++ T,wordIn_append (wordIn_append hE hS') hT',?_,
    hImage (A.mem_image.mpr ⟨p,by simp,rfl⟩),
    hImage (A.mem_image.mpr ⟨q,by simp,rfl⟩)⟩
  simp only [List.length_append]
  omega

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset
variable {Q : Type*} [DecidableEq Q]

theorem card_split_by (S T : Finset Q) :
    (S ∩ T).card + (S \ T).card = S.card := by
  have hEq : S \ T = S \ (S ∩ T) := by
    ext x
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [hEq,card_sdiff_of_subset inter_subset_left]
  have hCard : (S ∩ T).card ≤ S.card := card_le_card inter_subset_left
  omega

theorem triangle_add_outside_holes (S T O : Finset Q) (hs : S ⊆ T) :
    (T \ O).card = (S \ O).card + ((T \ S) \ O).card := by
  have hI : (T \ O) ∩ (S \ O) = S \ O := by
    apply inter_eq_right.mpr
    intro x hx
    obtain ⟨hxS,hxO⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hs hxS,hxO⟩
  have hD : (T \ O) \ (S \ O) = (T \ S) \ O := by
    ext x
    simp only [mem_sdiff]
    tauto
  simpa only [hI,hD] using (card_split_by (T \ O) (S \ O)).symm

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset
variable {Q : Type*} [DecidableEq Q]

theorem triangle_arm_card (L M B C O : Finset Q)
    (hI : L ∩ M = B ∩ C) (hFree : Disjoint (B ∩ C) O) :
    (L \ O).card + (M \ O).card = ((L ∪ M) \ O).card + (B ∩ C).card := by
  have hUnion : (L \ O) ∪ (M \ O) = (L ∪ M) \ O := by
    ext x
    simp only [mem_union, mem_sdiff]
    tauto
  have hInter : (L \ O) ∩ (M \ O) = B ∩ C := by
    ext x
    constructor
    · intro h
      obtain ⟨hL,hM⟩ := mem_inter.mp h
      rw [← hI]
      exact mem_inter.mpr ⟨(mem_sdiff.mp hL).1,(mem_sdiff.mp hM).1⟩
    · intro h
      have hxO := fun hxO => (disjoint_left.mp hFree) h hxO
      rw [← hI] at h
      obtain ⟨hL,hM⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hL,hxO⟩,mem_sdiff.mpr ⟨hM,hxO⟩⟩
  rw [← hUnion, ← hInter]
  exact (card_union_add_card_inter _ _).symm

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset
variable {Q : Type*} [DecidableEq Q]

theorem triangle_core_holes (B C O : Finset Q) (hf : Disjoint (B ∩ C) O) :
    ((B ∪ C) \ O).card = ((B \ C) \ O).card + ((C \ B) \ O).card + (B ∩ C).card := by
  have hBi : (B \ O) ∩ C = B ∩ C := by
    ext x
    simp only [mem_inter,mem_sdiff]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · intro h
      exact ⟨⟨h.1,fun ho => disjoint_left.mp hf (mem_inter.mpr h) ho⟩,h.2⟩
  have hCi : (C \ O) ∩ B = B ∩ C := by
    ext x
    simp only [mem_inter,mem_sdiff]
    constructor
    · exact fun h => ⟨h.2,h.1.1⟩
    · intro h
      exact ⟨⟨h.2,fun ho => disjoint_left.mp hf (mem_inter.mpr h) ho⟩,h.1⟩
  have hBd : (B \ O) \ C = (B \ C) \ O := by
    ext x
    simp only [mem_sdiff]
    tauto
  have hCd : (C \ O) \ B = (C \ B) \ O := by
    ext x
    simp only [mem_sdiff]
    tauto
  have hB := card_split_by (B \ O) C
  have hC := card_split_by (C \ O) B
  rw [hBi,hBd] at hB
  rw [hCi,hCd] at hC
  have hA := triangle_arm_card B C B C O rfl hf
  omega

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset
variable {Q : Type*} [DecidableEq Q]

theorem triangle_entry_card (R B C O : Finset Q) (hr : Disjoint R O) :
    (R \ B).card ≤ (R \ (B ∪ C)).card + ((C \ B) \ O).card := by
  calc
    (R \ B).card ≤ ((R \ (B ∪ C)) ∪ ((C \ B) \ O)).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hR,hB⟩ := mem_sdiff.mp hx
      by_cases hC : x ∈ C
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr
          ⟨mem_sdiff.mpr ⟨hC,hB⟩,fun hxO => disjoint_left.mp hr hR hxO⟩))
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr
          ⟨hR,fun hxBC => (mem_union.mp hxBC).elim hB hC⟩))
    _ ≤ _ := card_union_le _ _

theorem triangle_cheapest_entry_card (R B C O : Finset Q) (hr : Disjoint R O) :
    min (R \ B).card (R \ C).card ≤
      (R \ (B ∪ C)).card + min ((C \ B) \ O).card ((B \ C) \ O).card := by
  have hB := triangle_entry_card R B C O hr
  have hC := triangle_entry_card R C B O hr
  rw [Finset.union_comm C B] at hC
  omega

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
/-- The terminal counts are at most one in each core exit; only the outside holes are charged. -/
theorem triangle_exact_hole_budget (a q s t kB kC e : ℕ)
    (hq : 0 < q) (hs : 0 < s) (ht : 0 < t)
    (hb : kB ≤ 1) (hc : kC ≤ 1) :
    3*(a + min (q-kB) (s-kC)) + max (max q s) t + t +
      (q+s+2*t+e-(kB+kC)) ≤ 4*(a+q+s+t+e-(kB+kC)) := by
  omega
end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset
variable {Q : Type*} [DecidableEq Q]

theorem triangle_budget_on_actual_supports (R B C L M O : Finset Q)
    (hB : B ⊆ L) (hC : C ⊆ M)
    (hI : L ∩ M = B ∩ C) (hFree : Disjoint (B ∩ C) O)
    (hRoot : Disjoint R O)
    (hRootOut : R \ (L ∪ M) = R \ (B ∪ C))
    (hq : 0 < (B \ C).card) (hs : 0 < (C \ B).card)
    (ht : 0 < (B ∩ C).card)
    (hkB : ((B \ C) ∩ O).card ≤ 1) (hkC : ((C \ B) ∩ O).card ≤ 1) :
    3 * min (R \ B).card (R \ C).card +
      max (max (B \ C).card (C \ B).card) (B ∩ C).card + (B ∩ C).card +
      ((L \ O).card + (M \ O).card) ≤ 4 * (((L ∪ M) ∪ R) \ O).card := by
  have hCore : B ∪ C ⊆ L ∪ M := by
    intro x hx
    exact mem_union.mpr ((mem_union.mp hx).elim
      (fun h => Or.inl (hB h)) (fun h => Or.inr (hC h)))
  have hArm := triangle_arm_card L M B C O hI hFree
  have hPart := triangle_add_outside_holes (B ∪ C) (L ∪ M) O hCore
  have hCoreCount := triangle_core_holes B C O hFree
  have hAll := triangle_add_outside_holes (L ∪ M) ((L ∪ M) ∪ R) O
    (show L ∪ M ⊆ (L ∪ M) ∪ R from subset_union_left)
  have hExtra : (((L ∪ M) ∪ R) \ (L ∪ M)) \ O = R \ (B ∪ C) := by
    rw [← hRootOut]
    ext x
    simp only [mem_sdiff,mem_union]
    constructor
    · intro h
      exact ⟨h.1.1.resolve_left h.1.2,h.1.2⟩
    · intro h
      exact ⟨⟨Or.inr h.1,h.2⟩,fun ho => disjoint_left.mp hRoot h.1 ho⟩
  rw [hExtra] at hAll
  have hQ := card_split_by (B \ C) O
  have hS := card_split_by (C \ B) O
  have hEntry := triangle_cheapest_entry_card R B C O hRoot
  have hBudget := triangle_exact_hole_budget (R \ (B ∪ C)).card
    (B \ C).card (C \ B).card (B ∩ C).card
    ((B \ C) ∩ O).card ((C \ B) ∩ O).card
    (((L ∪ M) \ (B ∪ C)) \ O).card hq hs ht hkB hkC
  omega

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem fill_triangle_with_cheapest_entry
    {a b c : α} (Hab : TwoCycleSetup A a b) (Hac : TwoCycleSetup A a c)
    (Hbc : TwoCycleSetup A b c) (Hcb : TwoCycleSetup A c b)
    {Γ Γ₁ Γ₂ : Set α} (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : c ∈ Γ)
    {L M O : Finset Q} (h₁ : SupportedCycleFamily A L Γ₁) (h₂ : SupportedCycleFamily A M Γ₂)
    (hSub₁ : Γ₁ ⊆ Γ) (hSub₂ : Γ₂ ⊆ Γ)
    (hB : movedSet A b ⊆ L) (hC : movedSet A c ⊆ M)
    (hI : L ∩ M = movedSet A b ∩ movedSet A c)
    (hFree : Disjoint (movedSet A b ∩ movedSet A c) O)
    (hRoot : Disjoint (movedSet A a) O)
    (hRootOut : movedSet A a \ (L ∪ M) = movedSet A a \ (movedSet A b ∪ movedSet A c))
    (hkB : ((movedSet A b \ movedSet A c) ∩ O).card ≤ 1)
    (hkC : ((movedSet A c \ movedSet A b) ∩ O).card ≤ 1)
    (hHit₁ : (L ∩ O).Nonempty) (hHit₂ : (M ∩ O).Nonempty)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q) :
    SupportedPairFill A ((L ∪ M) ∪ movedSet A a) Γ O p q := by
  have hBudget := triangle_budget_on_actual_supports (movedSet A a) (movedSet A b)
    (movedSet A c) L M O hB hC hI hFree hRoot hRootOut
    Hbc.sdiffA_card_pos Hcb.sdiffA_card_pos
    (Finset.card_pos.mpr ⟨Hbc.qa,Hbc.hqa⟩) hkB hkC
  have hShared : ∀ x ∈ L ∩ M, x ∉ O := by
    intro x hx
    rw [hI] at hx
    exact disjoint_left.mp hFree hx
  by_cases hLe : (movedSet A a \ movedSet A b).card ≤ (movedSet A a \ movedSet A c).card
  · rw [min_eq_left hLe] at hBudget
    obtain ⟨E,hE,hEL,hEI⟩ := Hab.transfer_pair_from_a_into_b A hp hq hne
    have hj := (bijective_eval_of_singleCycle (A := A)
      (w := E) (by
        intro d hd
        rcases (show d = a ∨ d = b by simpa using hE d hd) with rfl | rfl
        · exact Hab.hCa
        · exact Hab.hCb)).1
    apply fill_triangle_via_first_exit A Hbc hb hc h₁ h₂ hSub₁ hSub₂ hB hC hI hHit₁ hHit₂ hShared
      (E := E)
    · intro d hd
      rcases (show d = a ∨ d = b by simpa using hE d hd) with rfl | rfl
      · exact ha
      · exact hb
    · exact hEI (A.mem_image.mpr ⟨p,by simp,rfl⟩)
    · exact hEI (A.mem_image.mpr ⟨q,by simp,rfl⟩)
    · exact fun h => hne (hj h)
    · omega
  · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hLe))] at hBudget
    obtain ⟨E,hE,hEL,hEI⟩ := Hac.transfer_pair_from_a_into_b A hp hq hne
    have hj := (bijective_eval_of_singleCycle (A := A)
      (w := E) (by
        intro d hd
        rcases (show d = a ∨ d = c by simpa using hE d hd) with rfl | rfl
        · exact Hac.hCa
        · exact Hac.hCb)).1
    have hI' : M ∩ L = movedSet A c ∩ movedSet A b := by
      simpa only [inter_comm M L, inter_comm (movedSet A c) (movedSet A b)] using hI
    have hShared' : ∀ x ∈ M ∩ L, x ∉ O := by
      intro x hx
      exact hShared x (by simpa only [inter_comm L M] using hx)
    apply fill_triangle_via_first_exit A Hcb hc hb h₂ h₁ hSub₂ hSub₁ hC hB hI' hHit₂ hHit₁ hShared'
      (E := E)
    · intro d hd
      rcases (show d = a ∨ d = c by simpa using hE d hd) with rfl | rfl
      · exact ha
      · exact hc
    · exact hEI (A.mem_image.mpr ⟨p,by simp,rfl⟩)
    · exact hEI (A.mem_image.mpr ⟨q,by simp,rfl⟩)
    · exact fun h => hne (hj h)
    · rw [max_comm (movedSet A c \ movedSet A b).card (movedSet A b \ movedSet A c).card,
        inter_comm (movedSet A c) (movedSet A b)]
      omega

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

theorem IsChain.external_contact_gap_of_shortest
    {S : Finset α} {u v z d : α} {L M : List α}
    (h : IsChain A S u v (L ++ d :: M))
    (hMin : ∀ K, IsChain A S u v K → (L ++ d :: M).length ≤ K.length)
    (hz : z ∈ S)
    (huz : (movedSet A u ∩ movedSet A z).Nonempty)
    (hzd : (movedSet A z ∩ movedSet A d).Nonempty) :
    L.length ≤ 1 := by
  have hmem : ∀ {x y : α} {K : List α}, IsChain A S x y K → x ∈ S := by
    intro x y K hx
    cases hx <;> assumption
  have hu := hmem h
  have hs : IsChain A S d v M := h.suffix_at
  have hShort : IsChain A S u v (z :: d :: M) :=
    IsChain.step hu huz (IsChain.step hz hzd hs)
  have hLen := hMin _ hShort
  simp only [List.length_append,List.length_cons] at hLen
  omega

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

def ShortestTo (S : Finset α) (T : Set α) (u : α) (P : List α) : Prop :=
  ∀ {v : α}, v ∈ T → ∀ K, IsChain A S u v K → P.length ≤ K.length

theorem ShortestTo.tail {S : Finset α} {T : Set α} {u c : α} {L : List α}
    (h : ShortestTo (A := A) S T u (c::L)) (hu : u ∈ S)
    (hi : (movedSet A u ∩ movedSet A c).Nonempty) :
    ShortestTo (A := A) S T c L := by
  intro v hv K hK
  have hb := h hv (c::K) (IsChain.step hu hi hK)
  simpa only [List.length_cons, Nat.add_le_add_iff_right] using hb

theorem ShortestTo.no_contact_before_penultimate
    {S : Finset α} {T : Set α} {u c d t : α} {L : List α}
    (hu : u ∈ S) (ht : t ∈ T) (hTS : T ⊆ (S : Set α))
    (h : ShortestTo (A := A) S T u (c :: d :: L)) :
    Disjoint (movedSet A u) (movedSet A t) := by
  rw [Finset.disjoint_left]
  intro x hxu hxt
  have hs : IsChain A S u t [t] :=
    IsChain.step hu ⟨x,mem_inter.mpr ⟨hxu,hxt⟩⟩ (IsChain.refl (hTS ht))
  have hh := h ht _ hs
  simp only [List.length_cons,List.length_nil] at hh
  omega

theorem IsChain.shortest_attachment_prefix_disjoint
    {S : Finset α} {T : Set α} {v z : α} {P : List α}
    (hTS : T ⊆ (S : Set α)) :
    ∀ {u : α}, IsChain A S u v (P ++ [z,v]) →
      ShortestTo (A := A) S T u (P ++ [z,v]) →
      ∀ c ∈ u :: P, ∀ t ∈ T, Disjoint (movedSet A c) (movedSet A t) := by
  induction P with
  | nil =>
    intro u h hmin c hc t ht
    simp only [List.mem_singleton] at hc
    subst c
    simp only [List.nil_append] at h hmin
    cases h with
    | step hu _ _ => exact hmin.no_contact_before_penultimate hu ht hTS
  | cons e P ih =>
    intro u h hmin c hc t ht
    simp only [List.cons_append] at h hmin
    cases h with
    | step hu hi hTail =>
      rcases List.mem_cons.mp hc with rfl | hc
      · cases P with
        | nil =>
          simp only [List.nil_append] at hmin
          exact hmin.no_contact_before_penultimate hu ht hTS
        | cons f P =>
          simp only [List.cons_append] at hmin
          exact hmin.no_contact_before_penultimate hu ht hTS
      · exact ih hTail (hmin.tail hu hi) c hc t ht

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

theorem exists_shortest_to_set {S : Finset α} {T : Set α} {u : α}
    (h : ∃ v ∈ T, ∃ K, IsChain A S u v K) :
    ∃ v ∈ T, ∃ K, IsChain A S u v K ∧ ShortestTo (A := A) S T u K := by
  classical
  let D : ℕ → Prop := fun n => ∃ v ∈ T, ∃ K, IsChain A S u v K ∧ K.length = n
  have hD : ∃ n, D n := by
    obtain ⟨v,hv,K,hK⟩ := h
    exact ⟨K.length,v,hv,K,hK,rfl⟩
  obtain ⟨v,hv,K,hK,hLen⟩ := Nat.find_spec hD
  refine ⟨v,hv,K,hK,?_⟩
  intro w hw P hP
  rw [hLen]
  exact Nat.find_min' hD (show D P.length from ⟨w,hw,P,hP,rfl⟩)

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq α]
variable {A : Automaton Q α}

def ChordlessRoute (A : Automaton Q α) (u : α) : List α → Prop
  | [] => True
  | b :: M => u ≠ b ∧ (∀ e ∈ M, Disjoint (movedSet A u) (movedSet A e))
      ∧ ChordlessRoute A b M

theorem induced_chain_gives_fill_supports
    {W : Finset Q} {Γ : Set α} (hFam : SupportedCycleFamily A W Γ)
    (hMax : IncomparableCycleSupports A Γ) {S : Finset α}
    (hLabels : ∀ d ∈ S, d ∈ Γ)
    {u v : α} {L : List α} (h : IsChain A S u v L)
    (hClean : ChordlessRoute A u L)
    (hNonempty : L ≠ []) :
    InducedFillSupports A Γ u (covered A (insert u L.toFinset)) := by
  induction h with
  | refl => exact (hNonempty rfl).elim
  | @step a b c M ha hi hTail ih =>
    have hb : b ∈ S := by cases hTail <;> assumption
    have hClean' : a ≠ b ∧
        (∀ e ∈ M, Disjoint (movedSet A a) (movedSet A e)) ∧
        ChordlessRoute A b M := hClean
    obtain ⟨hab,hFar,hTailClean⟩ := hClean'
    have H := hFam.twoCycleSetup A hMax (hLabels a ha) (hLabels b hb) hab hi
    rw [covered_chain_cons]
    cases M with
    | nil =>
      have hOne : covered A (insert b ([] : List α).toFinset) = movedSet A b := by
        ext x
        simp [mem_covered_iff]
      rw [hOne]
      exact InducedFillSupports.last H (hLabels a ha) (hLabels b hb)
    | cons d M =>
      let T := insert b (d::M).toFinset
      have hSub : ∀ e ∈ T, e ∈ Γ := by
        intro e he
        have hs : ∀ {x y K}, IsChain A S x y K → ∀ z ∈ K, z ∈ S := by
          intro x y K hc
          induction hc with
          | refl => simp
          | @step p q r rs hp _ hRest ih' =>
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · cases hRest <;> assumption
            · exact ih' z hz
        rcases Finset.mem_insert.mp he with hEq | ht
        · exact hEq.symm ▸ hLabels b hb
        · exact hLabels e (hs hTail e (List.mem_toFinset.mp ht))
      have hTailFam := hFam.on_chain hTail hSub
      have hB : movedSet A b ⊆ covered A T :=
        fun x hx => mem_covered_iff.mpr ⟨b,Finset.mem_insert_self _ _,hx⟩
      have hDis := retiring_difference_disjoint_from_induced_tail A a b T (by
        intro e he hne
        have hmem : e ∈ d::M := List.mem_toFinset.mp ((Finset.mem_insert.mp he).resolve_left hne)
        exact hFar e hmem)
      exact InducedFillSupports.prepend H (hLabels a ha) (hLabels b hb) hTailFam hSub
        hB hDis (ih hTailClean (by simp))

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq α]
variable {A : Automaton Q α}

omit [DecidableEq α] in
theorem IsChain.shortest_is_chordless
    {S : Finset α} {u v : α} {L : List α}
    (h : IsChain A S u v L)
    (hMin : ∀ K, IsChain A S u v K → L.length ≤ K.length) :
    ChordlessRoute A u L := by
  induction h with
  | refl => trivial
  | @step u b v M hu hi hTail ih =>
    refine ⟨?_,?_,ih (shortest_chain_tail_minimal hu hi hMin)⟩
    · intro he
      subst b
      have hn := hMin M hTail
      simp only [List.length_cons] at hn
      omega
    · exact shortest_chain_head_disjoint_from_nonadjacent
        (IsChain.step hu hi hTail) hMin

theorem IsChain.chain_members_in_carrier
    {S : Finset α} {u v : α} {P : List α} (h : IsChain A S u v P) :
    ∀ d ∈ insert u P.toFinset, d ∈ S := by
  induction h with
  | refl hu => simpa using hu
  | @step a b c M hu _ hTail ih =>
    intro d hd
    rcases (show d = a ∨ d ∈ insert b M.toFinset from by simpa using hd) with rfl | hd
    · exact hu
    · exact ih d hd

theorem chordless_no_fill_has_at_most_one_occupied
    {W O : Finset Q} {Γ : Set α} (hFam : SupportedCycleFamily A W Γ)
    (hMax : IncomparableCycleSupports A Γ) {S : Finset α}
    (hLabels : ∀ d ∈ S, d ∈ Γ)
    {u v : α} {L : List α} (h : IsChain A S u v L)
    (hClean : ChordlessRoute A u L) (hNonempty : L ≠ [])
    {p q : Q} (hp : p ∈ movedSet A u) (hq : q ∈ movedSet A u) (hne : p ≠ q)
    (hNo : ¬ SupportedPairFill A W Γ O p q) :
    (covered A (insert u L.toFinset) ∩ O).card ≤ 1 := by
  apply Nat.le_of_lt_succ
  by_contra! hOcc
  have hOcc' : 2 ≤ (O ∩ covered A (insert u L.toFinset)).card := by
    rw [inter_comm]
    exact hOcc
  have hLocal := (induced_chain_gives_fill_supports hFam hMax hLabels h hClean hNonempty).fill
    hOcc' p hp q hq hne
  apply hNo
  apply hLocal.mono_carrier_alphabet A ?_ (fun _ hd => hd)
  intro x hx
  obtain ⟨d,hd,hxd⟩ := mem_covered_iff.mp hx
  exact hFam.support_le d (hLabels d (h.chain_members_in_carrier d hd)) hxd

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable {A : Automaton Q α}

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable {A : Automaton Q α}

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable {A : Automaton Q α}

inductive AttachmentCase (A : Automaton Q α) (z : α) : List α → Prop
  | single {M} (hd : ∀ d ∈ M, Disjoint (movedSet A z) (movedSet A d)) :
      AttachmentCase A z M
  | adjacent {b M} (hb : (movedSet A z ∩ movedSet A b).Nonempty)
      (hd : ∀ d ∈ M, Disjoint (movedSet A z) (movedSet A d)) :
      AttachmentCase A z (b::M)
  | replace {b c M} (hc : (movedSet A z ∩ movedSet A c).Nonempty)
      (hd : ∀ d ∈ M, Disjoint (movedSet A z) (movedSet A d)) :
      AttachmentCase A z (b::c::M)

theorem IsChain.classify_attachment
    {S : Finset α} {u v z : α} {L : List α} (h : IsChain A S u v L)
    (hMin : ∀ K, IsChain A S u v K → L.length ≤ K.length)
    (hz : z ∈ S) (huz : (movedSet A u ∩ movedSet A z).Nonempty) :
    AttachmentCase A z L := by
  classical
  have sep : ∀ {P M : List α} {d : α}, L = P ++ d :: M → 2 ≤ P.length →
      Disjoint (movedSet A z) (movedSet A d) := by
    intro P M d hE hLen
    rw [Finset.disjoint_left]
    intro x hX hY
    have h' : IsChain A S u v (P ++ d :: M) := hE ▸ h
    have hMin' : ∀ K, IsChain A S u v K → (P ++ d :: M).length ≤ K.length := hE ▸ hMin
    have hh := h'.external_contact_gap_of_shortest hMin' hz huz
      ⟨x,mem_inter.mpr ⟨hX,hY⟩⟩
    omega
  have disj_or_contact : ∀ d : α, (movedSet A z ∩ movedSet A d).Nonempty ∨
      Disjoint (movedSet A z) (movedSet A d) := by
    intro d
    by_cases hd : (movedSet A z ∩ movedSet A d).Nonempty
    · exact Or.inl hd
    · exact Or.inr (Finset.disjoint_left.mpr (fun x hx hy => hd ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩))
  cases L with
  | nil => exact AttachmentCase.single (by simp)
  | cons b K =>
    cases K with
    | nil =>
      rcases disj_or_contact b with hb | hb
      · exact AttachmentCase.adjacent hb (by simp)
      · exact AttachmentCase.single (by simpa using hb)
    | cons c M =>
      have hFar : ∀ d ∈ M, Disjoint (movedSet A z) (movedSet A d) := by
        intro d hd
        obtain ⟨P,N,hE⟩ := List.append_of_mem hd
        subst M
        exact sep (P := b::c::P) (M := N) rfl (by simp)
      rcases disj_or_contact c with hc | hc
      · exact AttachmentCase.replace hc hFar
      · have hRest : ∀ d ∈ c::M, Disjoint (movedSet A z) (movedSet A d) := by
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact hc
          · exact hFar d hd
        rcases disj_or_contact b with hb | hb
        · exact AttachmentCase.adjacent hb hRest
        · apply AttachmentCase.single
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact hb
          · exact hRest d hd

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq α]
variable {A : Automaton Q α}

def StemClear (A : Automaton Q α) (T O : Finset Q) (u : α) : List α → Prop
  | [] => True
  | [b] => Disjoint (movedSet A u \ movedSet A b) T ∧ Disjoint (movedSet A u) O
  | b::c::M => Disjoint (movedSet A u) T ∧ Disjoint (movedSet A u) O ∧ StemClear A T O b (c::M)

theorem chordless_stem_lift
    {W T O : Finset Q} {Γ : Set α} (hFam : SupportedCycleFamily A W Γ)
    (hIncomp : IncomparableCycleSupports A Γ) {S : Finset α}
    (hLabels : ∀ d ∈ S, d ∈ Γ)
    {u v : α} {P : List α} (h : IsChain A S u v P)
    (hClean : ChordlessRoute A u P) (hStem : StemClear A T O u P)
    (hEnd : movedSet A v ⊆ T)
    (hFill : ∀ x ∈ movedSet A v, ∀ y ∈ movedSet A v, x ≠ y → SupportedPairFill A T Γ O x y)
    {p q : Q} (hp : p ∈ movedSet A u) (hq : q ∈ movedSet A u) (hne : p ≠ q) :
    SupportedPairFill A (covered A (insert u P.toFinset) ∪ T) Γ O p q := by
  induction h generalizing p q with
  | refl hu =>
    apply (hFill p hp q hq hne).mono_carrier_alphabet A subset_union_right
    exact fun _ hd => hd
  | @step a b c M ha hi hTail ih =>
    have hb : b ∈ S := hTail.chain_members_in_carrier b (Finset.mem_insert_self _ _)
    have hClean' : a ≠ b ∧ (∀ e ∈ M, Disjoint (movedSet A a) (movedSet A e))
        ∧ ChordlessRoute A b M := hClean
    obtain ⟨hab,hFar,hTailClean⟩ := hClean'
    have H := hFam.twoCycleSetup A hIncomp (hLabels a ha) (hLabels b hb) hab hi
    rw [covered_chain_cons, Finset.union_assoc]
    let U := covered A (insert b M.toFinset) ∪ T
    have hB : movedSet A b ⊆ U := fun x hx =>
      mem_union.mpr (Or.inl (mem_covered_iff.mpr ⟨b,mem_insert_self _ _,hx⟩))
    apply prepend_empty_retiring_cycle A H (hLabels a ha) (hLabels b hb) U O hB
    · have hCover := retiring_difference_disjoint_from_induced_tail A a b
        (insert b M.toFinset) (by
          intro d hd hne
          exact hFar d (List.mem_toFinset.mp ((mem_insert.mp hd).resolve_left hne)))
      have hDis : Disjoint (movedSet A a \ movedSet A b) T := by
        cases M with
        | nil => exact hStem.1
        | cons e M =>
          have hStem' : Disjoint (movedSet A a) T ∧ _ := hStem
          exact hStem'.1.mono_left sdiff_subset
      exact Finset.disjoint_union_right.mpr ⟨hCover,hDis⟩
    · intro x hx
      have hFree : Disjoint (movedSet A a) O := by
        cases M with
        | nil => exact hStem.2
        | cons e M =>
          have hStem' : Disjoint (movedSet A a) T ∧ Disjoint (movedSet A a) O ∧ _ := hStem
          exact hStem'.2.1
      exact disjoint_left.mp hFree (mem_sdiff.mp hx).1
    · have hTailStem : StemClear A T O b M := by
        cases M with
        | nil => trivial
        | cons e M =>
          have hStem' : Disjoint (movedSet A a) T ∧ Disjoint (movedSet A a) O ∧
            StemClear A T O b (e::M) := hStem
          exact hStem'.2.2
      intro x hx y hy hxy
      exact ih hTailClean hTailStem hEnd hFill hx hy hxy
    · exact hp
    · exact hq
    · exact hne

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset
variable {Q : Type*} [DecidableEq Q]

theorem branch_path_occupation {O P : Finset Q} {x : Q}
    (hx : x ∈ O) (hxP : x ∈ P) (h : (P ∩ O).card ≤ 1) :
    P ∩ O = {x} := by
  apply le_antisymm
  · intro y hy
    apply mem_singleton.mpr
    by_contra hne
    have hxy : ({y,x} : Finset Q) ⊆ P ∩ O := by
      intro z hz
      rcases (show z = y ∨ z = x from by simpa using hz) with rfl | rfl
      · exact hy
      · exact mem_inter.mpr ⟨hxP,hx⟩
    have hCard := card_le_card hxy
    simp [hne] at hCard
    omega
  · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hxP,hx⟩)

theorem split_branches_occupation
    {O R L M : Finset Q} {x y : Q}
    (hx : x ∈ O) (hy : y ∈ O) (hne : x ≠ y)
    (hxL : x ∈ R ∪ L) (hyM : y ∈ R ∪ M)
    (hL : ((R ∪ L) ∩ O).card ≤ 1) (hM : ((R ∪ M) ∩ O).card ≤ 1) :
    Disjoint R O ∧ L ∩ O = {x} ∧ M ∩ O = {y} ∧ Disjoint (L ∩ M) O := by
  have hOL := branch_path_occupation hx hxL hL
  have hOM := branch_path_occupation hy hyM hM
  have hD : Disjoint R O := by
    rw [Finset.disjoint_left]
    intro z hz ho
    have hl : z ∈ (R ∪ L) ∩ O := mem_inter.mpr ⟨mem_union.mpr (Or.inl hz),ho⟩
    have hm : z ∈ (R ∪ M) ∩ O := mem_inter.mpr ⟨mem_union.mpr (Or.inl hz),ho⟩
    rw [hOL] at hl
    rw [hOM] at hm
    exact hne ((mem_singleton.mp hl).symm.trans (mem_singleton.mp hm))
  have hxR : x ∉ R := fun hr => disjoint_left.mp hD hr hx
  have hyR : y ∉ R := fun hr => disjoint_left.mp hD hr hy
  have hLO : L ∩ O = {x} := by
    ext z
    constructor
    · intro h
      obtain ⟨hl,ho⟩ := mem_inter.mp h
      have hm : z ∈ (R ∪ L) ∩ O := mem_inter.mpr ⟨mem_union.mpr (Or.inr hl),ho⟩
      simpa only [hOL] using hm
    · intro h
      obtain rfl := mem_singleton.mp h
      exact mem_inter.mpr ⟨(mem_union.mp hxL).resolve_left hxR,hx⟩
  have hMO : M ∩ O = {y} := by
    ext z
    constructor
    · intro h
      obtain ⟨hm,ho⟩ := mem_inter.mp h
      have hl : z ∈ (R ∪ M) ∩ O := mem_inter.mpr ⟨mem_union.mpr (Or.inr hm),ho⟩
      simpa only [hOM] using hl
    · intro h
      obtain rfl := mem_singleton.mp h
      exact mem_inter.mpr ⟨(mem_union.mp hyM).resolve_left hyR,hy⟩
  refine ⟨hD,hLO,hMO,?_⟩
  rw [Finset.disjoint_left]
  intro z hz ho
  have hl := mem_inter.mpr ⟨(mem_inter.mp hz).1,ho⟩
  have hm := mem_inter.mpr ⟨(mem_inter.mp hz).2,ho⟩
  rw [hLO] at hl
  rw [hMO] at hm
  exact hne ((mem_singleton.mp hl).symm.trans (mem_singleton.mp hm))

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq α]
variable {A : Automaton Q α}

theorem fill_from_extracted_triangle
    {W O L M R : Finset Q} {Γ Γ₁ Γ₂ : Set α} {S : Finset α}
    {u a b c v₁ v₂ : α} {P P₁ P₂ : List α}
    (hf : SupportedCycleFamily A W Γ) (hm : IncomparableCycleSupports A Γ)
    (hLabels : ∀ d ∈ S, d ∈ Γ)
    (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : c ∈ Γ)
    (Hab : TwoCycleSetup A a b) (Hac : TwoCycleSetup A a c)
    (Hbc : TwoCycleSetup A b c) (Hcb : TwoCycleSetup A c b)
    (h₁ : SupportedCycleFamily A L Γ₁) (h₂ : SupportedCycleFamily A M Γ₂)
    (hSub₁ : Γ₁ ⊆ Γ) (hSub₂ : Γ₂ ⊆ Γ)
    (hB : movedSet A b ⊆ L) (hC : movedSet A c ⊆ M)
    (hI : L ∩ M = movedSet A b ∩ movedSet A c)
    (hA : movedSet A a ⊆ R) (hRootOut : movedSet A a \ (L ∪ M) =
      movedSet A a \ (movedSet A b ∪ movedSet A c))
    (hStemChain : IsChain A S u a P) (hStemChord : ChordlessRoute A u P)
    (hStemClear : Disjoint R O → StemClear A ((L ∪ M) ∪ movedSet A a) O u P)
    (hW : covered A (insert u P.toFinset) ∪ ((L ∪ M) ∪ movedSet A a) ⊆ W)
    (hPath₁ : IsChain A S u v₁ P₁) (hPath₂ : IsChain A S u v₂ P₂)
    (hChord₁ : ChordlessRoute A u P₁) (hChord₂ : ChordlessRoute A u P₂)
    (hLong₁ : P₁ ≠ []) (hLong₂ : P₂ ≠ [])
    (hCov₁ : covered A (insert u P₁.toFinset) = R ∪ L)
    (hCov₂ : covered A (insert u P₂.toFinset) = R ∪ M)
    {x y p q : Q}
    (hx : x ∈ O) (hy : y ∈ O) (hxy : x ≠ y)
    (hxL : x ∈ R ∪ L) (hyM : y ∈ R ∪ M)
    (hp : p ∈ movedSet A u) (hq : q ∈ movedSet A u) (hne : p ≠ q) :
    SupportedPairFill A W Γ O p q := by
  by_contra hNo
  have hL := chordless_no_fill_has_at_most_one_occupied hf hm hLabels hPath₁ hChord₁ hLong₁ hp hq hne hNo
  have hM := chordless_no_fill_has_at_most_one_occupied hf hm hLabels hPath₂ hChord₂ hLong₂ hp hq hne hNo
  rw [hCov₁] at hL
  rw [hCov₂] at hM
  obtain ⟨hR,hLO,hMO,hFree⟩ := split_branches_occupation hx hy hxy hxL hyM hL hM
  rw [hI] at hFree
  have hRoot : Disjoint (movedSet A a) O := hR.mono_left hA
  have hkB : ((movedSet A b \ movedSet A c) ∩ O).card ≤ 1 := by
    have hCard := card_le_card (show (movedSet A b \ movedSet A c) ∩ O ⊆ L ∩ O
      from fun _ hw => mem_inter.mpr ⟨hB (mem_sdiff.mp (mem_inter.mp hw).1).1,(mem_inter.mp hw).2⟩)
    simpa [hLO] using hCard
  have hkC : ((movedSet A c \ movedSet A b) ∩ O).card ≤ 1 := by
    have hCard := card_le_card (show (movedSet A c \ movedSet A b) ∩ O ⊆ M ∩ O
      from fun _ hw => mem_inter.mpr ⟨hC (mem_sdiff.mp (mem_inter.mp hw).1).1,(mem_inter.mp hw).2⟩)
    simpa [hMO] using hCard
  have hHit₁ : (L ∩ O).Nonempty := by simp [hLO]
  have hHit₂ : (M ∩ O).Nonempty := by simp [hMO]
  have hLocal : ∀ p ∈ movedSet A a, ∀ q ∈ movedSet A a, p ≠ q →
      SupportedPairFill A ((L ∪ M) ∪ movedSet A a) Γ O p q := by
    intro p hp q hq hne
    exact fill_triangle_with_cheapest_entry A Hab Hac Hbc Hcb ha hb hc h₁ h₂ hSub₁ hSub₂
      hB hC hI hFree hRoot hRootOut hkB hkC hHit₁ hHit₂ hp hq hne
  have hLift := chordless_stem_lift hf hm hLabels hStemChain hStemChord (hStemClear hR)
    (T := (L ∪ M) ∪ movedSet A a) subset_union_right hLocal hp hq hne
  exact hNo (hLift.mono_carrier_alphabet A hW (fun _ hd => hd))

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq α]
variable {A : Automaton Q α}

theorem fill_from_extracted_y
    {W O L M R : Finset Q} {Γ Γ₁ Γ₂ : Set α} {S : Finset α}
    {u a b v₁ v₂ : α} {P P₁ P₂ : List α}
    (hf : SupportedCycleFamily A W Γ) (hm : IncomparableCycleSupports A Γ)
    (hLabels : ∀ d ∈ S, d ∈ Γ)
    (ha : a ∈ Γ) (hb : b ∈ Γ) (Hab : TwoCycleSetup A a b)
    (h₁ : SupportedCycleFamily A L Γ₁) (h₂ : SupportedCycleFamily A M Γ₂)
    (hSub₁ : Γ₁ ⊆ Γ) (hSub₂ : Γ₂ ⊆ Γ)
    (hB : movedSet A b ⊆ L) (hI : Disjoint L M)
    (hInter : movedSet A a ∩ L ⊆ movedSet A b)
    (hJoin : (movedSet A a ∩ M).Nonempty) (hA : movedSet A a ⊆ R)
    (hStemChain : IsChain A S u a P) (hStemChord : ChordlessRoute A u P)
    (hStemClear : Disjoint R O → StemClear A (movedSet A a ∪ (L ∪ M)) O u P)
    (hW : covered A (insert u P.toFinset) ∪ (movedSet A a ∪ (L ∪ M)) ⊆ W)
    (hPath₁ : IsChain A S u v₁ P₁) (hPath₂ : IsChain A S u v₂ P₂)
    (hChord₁ : ChordlessRoute A u P₁) (hChord₂ : ChordlessRoute A u P₂)
    (hLong₁ : P₁ ≠ []) (hLong₂ : P₂ ≠ [])
    (hCov₁ : covered A (insert u P₁.toFinset) = R ∪ L)
    (hCov₂ : covered A (insert u P₂.toFinset) = R ∪ M)
    {x y p q : Q}
    (hx : x ∈ O) (hy : y ∈ O) (hxy : x ≠ y)
    (hxL : x ∈ R ∪ L) (hyM : y ∈ R ∪ M)
    (hp : p ∈ movedSet A u) (hq : q ∈ movedSet A u) (hne : p ≠ q) :
    SupportedPairFill A W Γ O p q := by
  by_contra hNo
  have hL := chordless_no_fill_has_at_most_one_occupied hf hm hLabels hPath₁ hChord₁ hLong₁ hp hq hne hNo
  have hM := chordless_no_fill_has_at_most_one_occupied hf hm hLabels hPath₂ hChord₂ hLong₂ hp hq hne hNo
  rw [hCov₁] at hL
  rw [hCov₂] at hM
  obtain ⟨hR,hLO,hMO,hFree⟩ := split_branches_occupation hx hy hxy hxL hyM hL hM
  have hRoot : Disjoint (movedSet A a) O := hR.mono_left hA
  have hHit₁ : (L ∩ O).Nonempty := by simp [hLO]
  have hHit₂ : (M ∩ O).Nonempty := by simp [hMO]
  have hLocal : ∀ p ∈ movedSet A a, ∀ q ∈ movedSet A a, p ≠ q →
      SupportedPairFill A (movedSet A a ∪ (L ∪ M)) Γ O p q := by
    intro p hp q hq hne
    exact fill_empty_y_center A Hab ha hb L M O h₁ h₂ hSub₁ hSub₂
      hI hB hInter hHit₁ hHit₂ hJoin (fun _ ht => disjoint_left.mp hRoot ht) hp hq hne
  have hLift := chordless_stem_lift hf hm hLabels hStemChain hStemChord (hStemClear hR)
    (T := movedSet A a ∪ (L ∪ M)) subset_union_left hLocal hp hq hne
  exact hNo (hLift.mono_carrier_alphabet A hW (fun _ hd => hd))

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable {A : Automaton Q α}

theorem covered_disjoint_of_pairwise {X Y : Finset α}
    (h : ∀ a ∈ X, ∀ b ∈ Y, Disjoint (movedSet A a) (movedSet A b)) :
    Disjoint (covered A X) (covered A Y) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a,ha,hxa⟩ := mem_covered_iff.mp hx
  obtain ⟨b,hb,hxb⟩ := mem_covered_iff.mp hy
  exact Finset.disjoint_left.mp (h a ha b hb) hxa hxb

theorem covered_inter_eq_of_unique_contact {X Y : Finset α} {a b : α}
    (ha : a ∈ X) (hb : b ∈ Y)
    (h : ∀ c ∈ X, ∀ d ∈ Y, c = a ∧ d = b ∨ Disjoint (movedSet A c) (movedSet A d)) :
    covered A X ∩ covered A Y = movedSet A a ∩ movedSet A b := by
  ext x
  constructor
  · intro hx
    obtain ⟨hc,hd⟩ := mem_inter.mp hx
    obtain ⟨c,hc,hxc⟩ := mem_covered_iff.mp hc
    obtain ⟨d,hd,hxd⟩ := mem_covered_iff.mp hd
    rcases h c hc d hd with ⟨rfl,rfl⟩ | hdis
    · exact mem_inter.mpr ⟨hxc,hxd⟩
    · exact (Finset.disjoint_left.mp hdis hxc hxd).elim
  · intro hx
    obtain ⟨hxa,hxb⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_covered_iff.mpr ⟨a,ha,hxa⟩,mem_covered_iff.mpr ⟨b,hb,hxb⟩⟩

theorem moved_inter_covered_subset_of_one_contact {X : Finset α} {a b : α}
    (h : ∀ c ∈ X, c = b ∨ Disjoint (movedSet A a) (movedSet A c)) :
    movedSet A a ∩ covered A X ⊆ movedSet A b := by
  intro x hx
  obtain ⟨ha,hcov⟩ := mem_inter.mp hx
  obtain ⟨c,hc,hxc⟩ := mem_covered_iff.mp hcov
  rcases h c hc with rfl | hd
  · exact hxc
  · exact (Finset.disjoint_left.mp hd ha hxc).elim

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable {A : Automaton Q α}

theorem IsChain.endpoint_mem_cons
    {S : Finset α} {u v : α} {P : List α} (h : IsChain A S u v P) :
    v ∈ u::P := by
  induction h with
  | refl => simp
  | step _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem stem_clear_of_label_contacts
    {S X : Finset α} {O : Finset Q} {u v : α} {P : List α}
    (h : IsChain A S u v P) (hChord : ChordlessRoute A u P)
    (hEmpty : ∀ d ∈ u::P, Disjoint (movedSet A d) O)
    (hContact : ∀ d ∈ u::P, d ≠ v → ∀ e ∈ X, e ≠ v →
        Disjoint (movedSet A d) (movedSet A e)) :
    StemClear A (covered A X) O u P := by
  induction h with
  | refl => trivial
  | @step a b c M ha hi hTail ih =>
    have hChord' : a ≠ b ∧ (∀ e ∈ M, Disjoint (movedSet A a) (movedSet A e))
       ∧ ChordlessRoute A b M := hChord
    have hEmptyA := hEmpty a List.mem_cons_self
    cases M with
    | nil =>
      cases hTail
      refine ⟨?_,hEmptyA⟩
      rw [Finset.disjoint_left]
      intro x hx hX
      obtain ⟨e,he,hxe⟩ := mem_covered_iff.mp hX
      by_cases hEq : e = b
      · exact (mem_sdiff.mp hx).2 (hEq ▸ hxe)
      · exact disjoint_left.mp (hContact a List.mem_cons_self hChord'.1 e he hEq)
          (mem_sdiff.mp hx).1 hxe
    | cons d M =>
      have hc : c ∈ d::M := by
        have hh := hTail.endpoint_mem_cons
        rcases List.mem_cons.mp hh with he | he
        · subst c
          have hh2 : ∀ {i j : α} {K : List α}, IsChain A S i j K →
                K ≠ [] → j ∈ K := by
              intro i j K hk
              induction hk with
              | refl => simp
              | @step i l j N _ _ hN ihN =>
                intro _
                cases N with
                | nil =>
                  cases hN
                  simp
                | cons m N =>
                  exact List.mem_cons_of_mem _ (ihN (by simp))
          exact hh2 hTail (by simp)
        · exact he
      have hAC := hChord'.2.1 c hc
      have hac : a ≠ c := by
        intro hEq
        subst c
        obtain ⟨x,hx⟩ := hi
        have hxa := (mem_inter.mp hx).1
        exact disjoint_left.mp hAC hxa hxa
      refine ⟨?_,hEmptyA,ih hChord'.2.2
        (fun e he => hEmpty e (List.mem_cons_of_mem _ he))
        (fun e he => hContact e (List.mem_cons_of_mem _ he))⟩
      rw [Finset.disjoint_left]
      intro x hxa hxT
      obtain ⟨e,he,hxe⟩ := mem_covered_iff.mp hxT
      by_cases hEq : e = c
      · exact disjoint_left.mp hAC hxa (hEq ▸ hxe)
      · exact disjoint_left.mp (hContact a List.mem_cons_self hac e he hEq) hxa hxe

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable {A : Automaton Q α}

theorem IsChain.reverse_plus_current
    {S : Finset α} {u v : α} {L : List α} (h : IsChain A S u v L) :
    ∃ K : List α, IsChain A S v u K ∧ (u::L).reverse = v::K := by
  induction h with
  | refl hu =>
    exact ⟨[],IsChain.refl hu,by simp⟩
  | @step a b c M ha hi hTail ih =>
    obtain ⟨K,hK,hE⟩ := ih
    have hb : b ∈ S := by
      have hHead : ∀ {x y : α} {P : List α}, IsChain A S x y P → x ∈ S := by
        intro x y P hP
        cases hP <;> assumption
      exact hHead hTail
    have hi' : (movedSet A b ∩ movedSet A a).Nonempty := by
      simpa only [inter_comm (movedSet A b) (movedSet A a)] using hi
    have hAlong : IsChain A S b a [a] := IsChain.step hb hi' (IsChain.refl ha)
    refine ⟨K++[a],hK.concat_routes hAlong,?_⟩
    simp only [List.reverse_cons,hE,List.cons_append]

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable {A : Automaton Q α}

theorem IsChain.reverse_length_eq {u v : α} {L K : List α}
    (hE : (u::L).reverse = v::K) : K.length = L.length := by
  have hL := congrArg List.length hE
  simp only [List.length_reverse, List.length_cons] at hL
  omega

theorem IsChain.reverse_preserves_shortest
    {S : Finset α} {u v : α} {L K : List α}
    (hE : (u::L).reverse = v::K)
    (hMin : ∀ P, IsChain A S u v P → L.length ≤ P.length) :
    ∀ P, IsChain A S v u P → K.length ≤ P.length := by
  intro P hP
  obtain ⟨J,hJ,hJE⟩ := hP.reverse_plus_current
  rw [IsChain.reverse_length_eq hE, ← IsChain.reverse_length_eq hJE]
  exact hMin J hJ

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable {A : Automaton Q α}

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable {A : Automaton Q α}

theorem finite_labels_of_incomparable {Γ : Set α}
    (h : IncomparableCycleSupports A Γ) : Γ.Finite := by
  classical
  have hinj : Function.Injective (fun a : Γ => movedSet A a.1) := by
    intro a b heq
    apply Subtype.ext
    by_contra hne
    exact (h a.1 a.2 b.1 b.2 hne) (by change movedSet A a.1 = movedSet A b.1 at heq; rw [heq])
  let : Finite Γ := Finite.of_injective _ hinj
  exact Set.toFinite Γ

theorem SupportedCycleFamily.chain_on_finite_labels {W : Finset Q} {Γ : Set α}
    (h : SupportedCycleFamily A W Γ) (hΓ : Γ.Finite)
    {a b : α} (ha : a ∈ Γ) (hb : b ∈ Γ)
    {x y : Q} (hx : x ∈ movedSet A a) (hy : y ∈ movedSet A b) :
    ∃ L, IsChain A hΓ.toFinset a b L := by
  classical
  have hxW := h.support_le a ha hx
  have hyW := h.support_le b hb hy
  obtain ⟨w,hw,he⟩ := h.connected x hxW y hyW
  exact isChain_of_reachOn (A := A) (S := hΓ.toFinset)
    (fun d hd => h.singleCycle d (by simpa using hd))
    (by simpa using ha) (by simpa using hb) hx hy
    ⟨w,(fun d hd => by simpa using hw d hd),he⟩

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable {A : Automaton Q α}

theorem starting_support_empty_of_no_fill
    {Γ : Set α} {W O : Finset Q} (h : SupportedCycleFamily A W Γ)
    (hm : IncomparableCycleSupports A Γ) {a : α} (ha : a ∈ Γ)
    (hProper : movedSet A a ≠ W)
    (hOcc : 2 ≤ (O ∩ W).card)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q)
    (hNo : ¬ SupportedPairFill A W Γ O p q) :
    Disjoint (movedSet A a) O := by
  classical
  rw [Finset.disjoint_left]
  intro x hxa hxO
  have hxW := h.support_le a ha hxa
  obtain ⟨s,hs,t,ht,hst⟩ := Finset.one_lt_card.mp hOcc
  obtain ⟨y,hy,hyx⟩ : ∃ y ∈ O ∩ W, y ≠ x := by
    by_cases hEq : s = x
    · exact ⟨t,ht,fun ht => hst (hEq.trans ht.symm)⟩
    · exact ⟨s,hs,hEq⟩
  obtain ⟨z,hzW,hza,hyaz⟩ : ∃ z ∈ W, z ∉ movedSet A a ∧ (y ∈ movedSet A a ∨ y=z) := by
    by_cases hya : y ∈ movedSet A a
    · by_contra! hn
      apply hProper
      exact le_antisymm (h.support_le a ha) (fun z hz => by
        by_contra hZ
        exact (hn z hz hZ).1 hya)
    · exact ⟨y,(mem_inter.mp hy).2,hya,Or.inr rfl⟩
  obtain ⟨b,hb,hzb⟩ := h.covered z hzW
  have hab : a ≠ b := fun he => hza (he.symm ▸ hzb)
  have hΓ := finite_labels_of_incomparable hm
  obtain ⟨K,hK⟩ := h.chain_on_finite_labels hΓ ha hb hp hzb
  obtain ⟨v,hv,L,hL,hMin⟩ := exists_shortest_to_set (T := ({b} : Set α)) ⟨b,by simp,K,hK⟩
  have he : v = b := by simpa using hv
  subst v
  have hNonempty : L ≠ [] := by
    intro he
    subst L
    cases hL
    exact hab rfl
  let P := covered A (insert a L.toFinset)
  have hCard : (P ∩ O).card ≤ 1 :=
    chordless_no_fill_has_at_most_one_occupied h hm (fun d hd => by simpa using hd)
      hL (hL.shortest_is_chordless (fun J hJ => hMin (by simp) J hJ))
      hNonempty hp hq hne hNo
  have hxP : x ∈ P := mem_covered_iff.mpr ⟨a,mem_insert_self _ _,hxa⟩
  have hyP : y ∈ P := by
    rcases hyaz with hya | rfl
    · exact mem_covered_iff.mpr ⟨a,mem_insert_self _ _,hya⟩
    · exact mem_covered_iff.mpr ⟨b,by
        simpa only [List.toFinset_cons,List.mem_toFinset,mem_insert,List.mem_cons]
          using hL.endpoint_mem_cons,hzb⟩
  have hP := branch_path_occupation hxO hxP hCard
  have hyP' : y ∈ P ∩ O := mem_inter.mpr ⟨hyP,(mem_inter.mp hy).1⟩
  rw [hP] at hyP'
  exact hyx (mem_singleton.mp hyP')

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq α]
variable {A : Automaton Q α}

theorem branch_extraction_seed
    {Γ : Set α} {W O : Finset Q} (h : SupportedCycleFamily A W Γ)
    (hm : IncomparableCycleSupports A Γ) {a : α} (ha : a ∈ Γ)
    (hProper : movedSet A a ≠ W) (hOcc : 2 ≤ (O ∩ W).card)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q)
    (hNo : ¬ SupportedPairFill A W Γ O p q) :
    ∃ (S : Finset α) (x y : Q) (b c v : α) (L K : List α),
      (∀ d : α, d ∈ S ↔ d ∈ Γ) ∧ x ∈ O ∧ y ∈ O ∧ x ≠ y ∧
      x ∈ movedSet A b ∧ y ∈ movedSet A c ∧
      IsChain A S a b L ∧ L ≠ [] ∧
      (∀ J, IsChain A S a b J → L.length ≤ J.length) ∧
      v ∈ a::L ∧ IsChain A S c v K ∧ K ≠ [] ∧
      ShortestTo (A := A) S {d | d ∈ a::L} c K := by
  classical
  let S := (finite_labels_of_incomparable hm).toFinset
  have hS : ∀ d : α, d ∈ S ↔ d ∈ Γ := by intro d; simp [S]
  have hEmpty := starting_support_empty_of_no_fill h hm ha hProper hOcc hp hq hne hNo
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hOcc
  obtain ⟨hxO,hxW⟩ := mem_inter.mp hx
  obtain ⟨hyO,hyW⟩ := mem_inter.mp hy
  obtain ⟨b,hb,hxb⟩ := h.covered x hxW
  obtain ⟨c,hc,hyc⟩ := h.covered y hyW
  have hab : a ≠ b := by
    intro he
    subst b
    exact disjoint_left.mp hEmpty hxb hxO
  obtain ⟨L',hL'⟩ := h.chain_on_finite_labels (finite_labels_of_incomparable hm) ha hb hp hxb
  obtain ⟨b',hb',L,hL,hMin⟩ := exists_shortest_to_set (T := ({b} : Set α)) ⟨b,by simp,L',hL'⟩
  have heb : b' = b := by simpa using hb'
  subst b'
  have hNon : L ≠ [] := by
    intro he
    subst L
    cases hL
    exact hab rfl
  have hMin' : ∀ J, IsChain A S a b J → L.length ≤ J.length :=
    fun J hJ => hMin (by simp) J hJ
  have hCard := chordless_no_fill_has_at_most_one_occupied h hm (fun d hd => (hS d).mp hd)
    hL (hL.shortest_is_chordless hMin') hNon hp hq hne hNo
  have hxP : x ∈ covered A (insert a L.toFinset) := mem_covered_iff.mpr ⟨b,by
      simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using hL.endpoint_mem_cons,hxb⟩
  have hcNot : c ∉ a::L := by
    intro hcL
    have hyP : y ∈ covered A (insert a L.toFinset) := mem_covered_iff.mpr ⟨c,by
      simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using hcL,hyc⟩
    have hEq := branch_path_occupation hxO hxP hCard
    have hy' := mem_inter.mpr ⟨hyP,hyO⟩
    rw [hEq] at hy'
    exact hxy (mem_singleton.mp hy').symm
  obtain ⟨K',hK'⟩ := h.chain_on_finite_labels (finite_labels_of_incomparable hm) hc ha hyc hp
  obtain ⟨v,hv,K,hK,hAttach⟩ := exists_shortest_to_set (T := {d | d∈a::L})
    ⟨a,List.mem_cons_self,K',hK'⟩
  have hKNon : K ≠ [] := by
    intro he
    subst K
    cases hK
    exact hcNot hv
  exact ⟨S,x,y,b,c,v,L,K,hS,hxO,hyO,hxy,hxb,hyc,hL,hNon,hMin',hv,hK,hKNon,hAttach⟩

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq α]
variable {A : Automaton Q α}

theorem IsChain.normalize_shortest_attachment
    {S : Finset α} {T : Set α} {c v : α} {K : List α}
    (h : IsChain A S c v K) (hv : v ∈ T)
    (hNotNil : K ≠ []) (hMin : ShortestTo (A := A) S T c K)
    (hTS : T ⊆ (S : Set α)) :
    ∃ z J, z ∈ S ∧ z ∉ T ∧ (movedSet A v ∩ movedSet A z).Nonempty ∧
      IsChain A S z c J ∧ ChordlessRoute A z J ∧
      ∀ d ∈ J, ∀ t ∈ T, Disjoint (movedSet A d) (movedSet A t) := by
  obtain ⟨R,hR,hEq⟩ := h.reverse_plus_current
  have hLen := IsChain.reverse_length_eq hEq
  cases R with
  | nil =>
    exact (hNotNil (List.length_eq_zero_iff.mp (by simpa using hLen.symm))).elim
  | cons z J =>
    have hOriginal : c::K = J.reverse ++ [z,v] := by
      simpa [List.reverse_cons,List.append_assoc] using congrArg List.reverse hEq
    cases hR with
    | step _ hi hTail =>
      have hz : z ∈ S := hTail.chain_members_in_carrier z (mem_insert_self _ _)
      have hzNot : z ∉ T := by
        intro hzT
        obtain ⟨B,hB,hBE⟩ := hTail.reverse_plus_current
        have hShort := hMin hzT B hB
        have hlB := IsChain.reverse_length_eq hBE
        simp only [List.length_cons] at hLen
        omega
      refine ⟨z,J,hz,hzNot,hi,hTail,?_,?_⟩
      · have hRFull : IsChain A S v c (z::J) := IsChain.step (hTS hv) hi hTail
        have hRMin := IsChain.reverse_preserves_shortest (A := A) hEq (fun P hP => hMin hv P hP)
        have hRChord := hRFull.shortest_is_chordless hRMin
        exact hRChord.2.2
      · intro d hd t ht
        cases hJR : J.reverse with
        | nil =>
          have hn : J = [] := by
            have hh := congrArg List.length hJR
            simpa using hh
          simp [hn] at hd
        | cons e P =>
          rw [hJR,List.cons_append] at hOriginal
          have hc := (List.cons.inj hOriginal).1
          have hk := (List.cons.inj hOriginal).2
          have hd' : d ∈ c::P := by
            rw [hc,← hJR,List.mem_reverse]
            exact hd
          have h' : IsChain A S c v (P++[z,v]) := hk ▸ h
          have hMin' : ShortestTo (A := A) S T c (P++[z,v]) := hk ▸ hMin
          exact h'.shortest_attachment_prefix_disjoint hTS hMin' d hd' t ht

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable {A : Automaton Q α}

theorem IsChain.split_at_first_contact
    {S : Finset α} {u v z : α} {L : List α}
    (h : IsChain A S u v L)
    (hExists : ∃ c ∈ u::L, (movedSet A c ∩ movedSet A z).Nonempty) :
    ∃ a P M, L = P++M ∧ IsChain A S u a P ∧ IsChain A S a v M ∧
      (movedSet A a ∩ movedSet A z).Nonempty ∧
      ∀ d ∈ (u::P).dropLast, Disjoint (movedSet A d) (movedSet A z) := by
  classical
  induction h with
  | @refl a hu =>
    obtain ⟨c,hc,hi⟩ := hExists
    have he : c = a := by simpa using hc
    subst c
    exact ⟨a,[],[],rfl,IsChain.refl hu,IsChain.refl hu,hi,by simp⟩
  | @step u b v L hu hi hTail ih =>
    by_cases hc : (movedSet A u ∩ movedSet A z).Nonempty
    · exact ⟨u,[],b::L,rfl,IsChain.refl hu,IsChain.step hu hi hTail,hc,by simp⟩
    · have hExistTail : ∃ c ∈ b::L, (movedSet A c ∩ movedSet A z).Nonempty := by
        obtain ⟨c,hm,hmc⟩ := hExists
        rcases List.mem_cons.mp hm with rfl | hm
        · exact (hc hmc).elim
        · exact ⟨c,hm,hmc⟩
      obtain ⟨a,P,M,hE,hP,hM,hA,hD⟩ := ih hExistTail
      refine ⟨a,b::P,M,by simp [hE], IsChain.step hu hi hP,hM,hA,?_⟩
      intro d hd
      have hd' : d ∈ u :: (b::P).dropLast := by
        simpa using hd
      rcases List.mem_cons.mp hd' with rfl | hd'
      · exact Finset.disjoint_left.mpr (fun x hx hz => hc ⟨x,mem_inter.mpr ⟨hx,hz⟩⟩)
      · exact hD d hd'

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable {A : Automaton Q α}

theorem IsChain.shortest_split
    {S : Finset α} {u a v : α} {P M : List α}
    (hp : IsChain A S u a P) (hm : IsChain A S a v M)
    (hMin : ∀ K, IsChain A S u v K → (P++M).length ≤ K.length) :
    (∀ K, IsChain A S u a K → P.length ≤ K.length) ∧
    (∀ K, IsChain A S a v K → M.length ≤ K.length) := by
  constructor
  · intro K hK
    have hh := hMin _ (hK.concat_routes hm)
    simp only [List.length_append] at hh
    omega
  · intro K hK
    have hh := hMin _ (hp.concat_routes hK)
    simp only [List.length_append] at hh
    omega

theorem IsChain.glue_chordless
    {S : Finset α} {u a v : α} {P M : List α}
    (hP : IsChain A S u a P)
    (hPC : ChordlessRoute A u P)
    (hM : IsChain A S a v M) (hMC : ChordlessRoute A a M)
    (hCross : ∀ c ∈ (u::P).dropLast, ∀ d ∈ M,
      Disjoint (movedSet A c) (movedSet A d)) :
    IsChain A S u v (P++M) ∧ ChordlessRoute A u (P++M) := by
  refine ⟨hP.concat_routes hM,?_⟩
  induction hP with
  | refl => exact hMC
  | @step i j k N hi hInter hTail ih =>
    have hP' : i ≠ j ∧ (∀ e ∈ N, Disjoint (movedSet A i) (movedSet A e)) ∧
      ChordlessRoute A j N := hPC
    refine ⟨hP'.1,?_,ih hP'.2.2 hM hMC ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hP'.2.1 e he
      · apply hCross i _ e he
        simp
    · intro d hd e he
      exact hCross d (by simpa using List.mem_cons_of_mem i hd) e he

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable {A : Automaton Q α}

theorem ChordlessRoute.cross_at_cut {P M : List α} :
    ∀ {u : α}, ChordlessRoute A u (P++M) →
      ∀ a ∈ (u::P).dropLast, ∀ b ∈ M,
        Disjoint (movedSet A a) (movedSet A b) := by
  induction P with
  | nil => simp
  | cons c P ih =>
    intro u h a ha b hb
    have h' : u ≠ c ∧ (∀ e ∈ P++M, Disjoint (movedSet A u) (movedSet A e))
        ∧ ChordlessRoute A c (P++M) := h
    have ha' : a ∈ u::(c::P).dropLast := by simpa using ha
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact h'.2.1 b (List.mem_append_right _ hb)
    · exact ih h'.2.2 a ha' b hb

theorem IsChain.route_labels_at_cut [DecidableEq α] {S : Finset α} {u a : α} {P M : List α}
    (_h : IsChain A S u a P) :
    insert u (P++M).toFinset = insert u P.toFinset ∪ M.toFinset := by
  ext d
  simp only [mem_insert,List.mem_toFinset,List.mem_append,mem_union]
  tauto

theorem covered_union_of_labels [DecidableEq α] (X Y : Finset α) :
    covered A (X ∪ Y) = covered A X ∪ covered A Y := by
  ext q
  simp only [mem_covered_iff,mem_union]
  constructor
  · rintro ⟨a,ha,hqa⟩
    exact ha.elim (fun hx => Or.inl ⟨a,hx,hqa⟩) (fun hy => Or.inr ⟨a,hy,hqa⟩)
  · rintro (⟨a,ha,hqa⟩ | ⟨a,ha,hqa⟩)
    · exact ⟨a,Or.inl ha,hqa⟩
    · exact ⟨a,Or.inr ha,hqa⟩

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq α]
variable {A : Automaton Q α}

theorem covered_insert_support (a : α) (S : Finset α) :
    covered A (insert a S) = movedSet A a ∪ covered A S := by
  ext x
  simp only [mem_covered_iff, mem_insert, mem_union]
  constructor
  · rintro ⟨d, h | h, hx⟩
    · exact Or.inl (h ▸ hx)
    · exact Or.inr ⟨d,h,hx⟩
  · rintro (h | ⟨d,hd,h⟩)
    · exact ⟨a,Or.inl rfl,h⟩
    · exact ⟨d,Or.inr hd,h⟩

theorem y_fill_from_label_routes
    {W O : Finset Q} {Γ : Set α} {S : Finset α}
    {u a b c v w : α} {P M J : List α}
    (hf : SupportedCycleFamily A W Γ) (hm : IncomparableCycleSupports A Γ)
    (hS : ∀ d ∈ S, d ∈ Γ)
    (hStem : IsChain A S u a P) (hStemChord : ChordlessRoute A u P)
    (hB : IsChain A S a v (b::M)) (hC : IsChain A S a w (c::J))
    (hFullB : ChordlessRoute A u (P++b::M)) (hFullC : ChordlessRoute A u (P++c::J))
    (hA : ∀ d ∈ M, Disjoint (movedSet A a) (movedSet A d))
    (hBetween : ∀ d ∈ b::M, ∀ e ∈ c::J, Disjoint (movedSet A d) (movedSet A e))
    (hStemContact : ∀ d ∈ u::P, d ≠ a → ∀ e ∈ (b::M)++(c::J),
      Disjoint (movedSet A d) (movedSet A e))
    {x y p q : Q} (hx : x ∈ O) (hy : y ∈ O) (hxy : x ≠ y)
    (hxv : x ∈ movedSet A v) (hyw : y ∈ movedSet A w)
    (hp : p ∈ movedSet A u) (hq : q ∈ movedSet A u) (hne : p ≠ q) :
    SupportedPairFill A W Γ O p q := by
  classical
  let B := (b::M).toFinset
  let C := (c::J).toFinset
  let R := covered A (insert u P.toFinset)
  let L := covered A B
  let N := covered A C
  have hPathB := hStem.concat_routes hB
  have hPathC := hStem.concat_routes hC
  have hCovB : covered A (insert u (P++b::M).toFinset) = R ∪ L := by
    rw [hStem.route_labels_at_cut,covered_union_of_labels]
  have hCovC : covered A (insert u (P++c::J).toFinset) = R ∪ N := by
    rw [hStem.route_labels_at_cut,covered_union_of_labels]
  have haS : a ∈ S := hStem.chain_members_in_carrier a (by
    simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using hStem.endpoint_mem_cons)
  have hbS : b ∈ S := hB.chain_members_in_carrier b (by simp)
  have hBSub : ∀ d ∈ B, d ∈ Γ := fun d hd =>
    hS _ (hB.chain_members_in_carrier d (mem_insert_of_mem hd))
  have hCSub : ∀ d ∈ C, d ∈ Γ := fun d hd =>
    hS _ (hC.chain_members_in_carrier d (mem_insert_of_mem hd))
  have hRSub : R ⊆ W := by
    intro z hz
    obtain ⟨d,hd,hzd⟩ := mem_covered_iff.mp hz
    exact hf.support_le d (hS d (hStem.chain_members_in_carrier d hd)) hzd
  have hLSub : L ⊆ W := by
    intro z hz
    obtain ⟨d,hd,hzd⟩ := mem_covered_iff.mp hz
    exact hf.support_le d (hBSub d hd) hzd
  have hNSub : N ⊆ W := by
    intro z hz
    obtain ⟨d,hd,hzd⟩ := mem_covered_iff.mp hz
    exact hf.support_le d (hCSub d hd) hzd
  have hHeadB : ∃ K, IsChain A S b v K ∧ K = M ∧
      (movedSet A a ∩ movedSet A b).Nonempty := by
    cases hB with
    | step _ hi ht => exact ⟨M,ht,rfl,hi⟩
  obtain ⟨_,htB,rfl,hiB⟩ := hHeadB
  have hHeadC : ∃ K, IsChain A S c w K ∧ K = J ∧
      (movedSet A a ∩ movedSet A c).Nonempty := by
    cases hC with
    | step _ hi ht => exact ⟨J,ht,rfl,hi⟩
  obtain ⟨_,htC,rfl,hiC⟩ := hHeadC
  have hbC : movedSet A b ⊆ L := fun z hz => mem_covered_iff.mpr ⟨b,by simp [B],hz⟩
  have hcC : movedSet A c ⊆ N := fun z hz => mem_covered_iff.mpr ⟨c,by simp [C],hz⟩
  have hFamilyB : SupportedCycleFamily A L (B : Set α) := by
    simpa only [L,B,List.toFinset_cons] using hf.on_chain htB (by simpa only [B,List.toFinset_cons] using hBSub)
  have hFamilyC : SupportedCycleFamily A N (C : Set α) := by
    simpa only [N,C,List.toFinset_cons] using hf.on_chain htC (by simpa only [C,List.toFinset_cons] using hCSub)
  have hDis : Disjoint L N := covered_disjoint_of_pairwise (fun d hd e he =>
    hBetween d (List.mem_toFinset.mp hd) e (List.mem_toFinset.mp he))
  have hInter : movedSet A a ∩ L ⊆ movedSet A b :=
    moved_inter_covered_subset_of_one_contact (fun d hd =>
      (List.mem_cons.mp (List.mem_toFinset.mp hd)).elim Or.inl (fun h => Or.inr (hA d h)))
  have hJoin : (movedSet A a ∩ N).Nonempty := by
    obtain ⟨z,hz⟩ := hiC
    exact ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,hcC (mem_inter.mp hz).2⟩⟩
  have hAR : movedSet A a ⊆ R := fun z hz => mem_covered_iff.mpr ⟨a,by
    simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using hStem.endpoint_mem_cons,hz⟩
  have hab : a ≠ b := by
    intro he
    subst b
    obtain ⟨s,hs⟩ := hiC
    have hsc := (mem_inter.mp hs).2
    exact disjoint_left.mp (hBetween a List.mem_cons_self c List.mem_cons_self) (mem_inter.mp hs).1 hsc
  have Hab := hf.twoCycleSetup A hm (hS a haS) (hS b hbS) hab hiB
  have hClear (hRO : Disjoint R O) : StemClear A (movedSet A a ∪ (L∪N)) O u P := by
    rw [← covered_union_of_labels,← covered_insert_support]
    apply stem_clear_of_label_contacts hStem hStemChord
    · intro d hd
      exact hRO.mono_left (fun z hz => mem_covered_iff.mpr ⟨d,by
        simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using hd,hz⟩)
    · intro d hd hda e he hea
      rcases (mem_insert.mp he).resolve_left hea with he
      exact hStemContact d hd hda e (List.mem_append.mpr
        ((mem_union.mp he).elim (fun hh => Or.inl (List.mem_toFinset.mp hh))
          (fun hh => Or.inr (List.mem_toFinset.mp hh))))
  have hTot : R ∪ (movedSet A a ∪ (L∪N)) ⊆ W :=
    union_subset hRSub (union_subset (hAR.trans hRSub) (union_subset hLSub hNSub))
  have hxR : x ∈ R ∪ L := hCovB ▸ mem_covered_iff.mpr ⟨v,by
    simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using hPathB.endpoint_mem_cons,hxv⟩
  have hyR : y ∈ R ∪ N := hCovC ▸ mem_covered_iff.mpr ⟨w,by
    simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using hPathC.endpoint_mem_cons,hyw⟩
  exact fill_from_extracted_y hf hm hS (hS a haS) (hS b hbS) Hab
    hFamilyB hFamilyC hBSub hCSub hbC hDis hInter hJoin hAR
    hStem hStemChord hClear hTot hPathB hPathC hFullB hFullC
    (by simp) (by simp) hCovB hCovC hx hy hxy hxR hyR hp hq hne

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq α]
variable {A : Automaton Q α}

theorem triangle_fill_from_label_routes
    {W O : Finset Q} {Γ : Set α} {S : Finset α}
    {u a b c v w : α} {P M J : List α}
    (hf : SupportedCycleFamily A W Γ) (hm : IncomparableCycleSupports A Γ)
    (hS : ∀ d ∈ S, d ∈ Γ)
    (hStem : IsChain A S u a P) (hStemChord : ChordlessRoute A u P)
    (hB : IsChain A S a v (b::M)) (hC : IsChain A S a w (c::J))
    (hFullB : ChordlessRoute A u (P++b::M)) (hFullC : ChordlessRoute A u (P++c::J))
    (hA : ∀ d ∈ M, Disjoint (movedSet A a) (movedSet A d))
    (hAC : ∀ d ∈ J, Disjoint (movedSet A a) (movedSet A d))
    (hBetween : ∀ d ∈ b::M, ∀ e ∈ c::J,
      d = b ∧ e = c ∨ Disjoint (movedSet A d) (movedSet A e))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hiBC : (movedSet A b ∩ movedSet A c).Nonempty)
    (hStemContact : ∀ d ∈ u::P, d ≠ a → ∀ e ∈ (b::M)++(c::J),
      Disjoint (movedSet A d) (movedSet A e))
    {x y p q : Q} (hx : x ∈ O) (hy : y ∈ O) (hxy : x ≠ y)
    (hxv : x ∈ movedSet A v) (hyw : y ∈ movedSet A w)
    (hp : p ∈ movedSet A u) (hq : q ∈ movedSet A u) (hne : p ≠ q) :
    SupportedPairFill A W Γ O p q := by
  classical
  let B := (b::M).toFinset
  let C := (c::J).toFinset
  let R := covered A (insert u P.toFinset)
  let L := covered A B
  let N := covered A C
  have hPathB := hStem.concat_routes hB
  have hPathC := hStem.concat_routes hC
  have hCovB : covered A (insert u (P++b::M).toFinset) = R ∪ L := by
    rw [hStem.route_labels_at_cut,covered_union_of_labels]
  have hCovC : covered A (insert u (P++c::J).toFinset) = R ∪ N := by
    rw [hStem.route_labels_at_cut,covered_union_of_labels]
  have haS : a ∈ S := hStem.chain_members_in_carrier a (by
    simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using hStem.endpoint_mem_cons)
  have hbS : b ∈ S := hB.chain_members_in_carrier b (by simp)
  have hBSub : ∀ d ∈ B, d ∈ Γ := fun d hd =>
    hS _ (hB.chain_members_in_carrier d (mem_insert_of_mem hd))
  have hCSub : ∀ d ∈ C, d ∈ Γ := fun d hd =>
    hS _ (hC.chain_members_in_carrier d (mem_insert_of_mem hd))
  have hRSub : R ⊆ W := by
    intro z hz
    obtain ⟨d,hd,hzd⟩ := mem_covered_iff.mp hz
    exact hf.support_le d (hS d (hStem.chain_members_in_carrier d hd)) hzd
  have hLSub : L ⊆ W := by
    intro z hz
    obtain ⟨d,hd,hzd⟩ := mem_covered_iff.mp hz
    exact hf.support_le d (hBSub d hd) hzd
  have hNSub : N ⊆ W := by
    intro z hz
    obtain ⟨d,hd,hzd⟩ := mem_covered_iff.mp hz
    exact hf.support_le d (hCSub d hd) hzd
  have hHeadB : ∃ K, IsChain A S b v K ∧ K = M ∧
      (movedSet A a ∩ movedSet A b).Nonempty := by
    cases hB with
    | step _ hi ht => exact ⟨M,ht,rfl,hi⟩
  obtain ⟨_,htB,rfl,hiB⟩ := hHeadB
  have hHeadC : ∃ K, IsChain A S c w K ∧ K = J ∧
      (movedSet A a ∩ movedSet A c).Nonempty := by
    cases hC with
    | step _ hi ht => exact ⟨J,ht,rfl,hi⟩
  obtain ⟨_,htC,rfl,hiC⟩ := hHeadC
  have hbC : movedSet A b ⊆ L := fun z hz => mem_covered_iff.mpr ⟨b,by simp [B],hz⟩
  have hcC : movedSet A c ⊆ N := fun z hz => mem_covered_iff.mpr ⟨c,by simp [C],hz⟩
  have hFamilyB : SupportedCycleFamily A L (B : Set α) := by
    simpa only [L,B,List.toFinset_cons] using hf.on_chain htB (by simpa only [B,List.toFinset_cons] using hBSub)
  have hFamilyC : SupportedCycleFamily A N (C : Set α) := by
    simpa only [N,C,List.toFinset_cons] using hf.on_chain htC (by simpa only [C,List.toFinset_cons] using hCSub)
  have hI : L ∩ N = movedSet A b ∩ movedSet A c :=
    covered_inter_eq_of_unique_contact (X := B) (Y := C) (by simp [B]) (by simp [C])
      (fun d hd e he => hBetween d (List.mem_toFinset.mp hd) e (List.mem_toFinset.mp he))
  have hInterB : movedSet A a ∩ L ⊆ movedSet A b :=
    moved_inter_covered_subset_of_one_contact (fun d hd =>
      (List.mem_cons.mp (List.mem_toFinset.mp hd)).elim Or.inl (fun h => Or.inr (hA d h)))
  have hInterC : movedSet A a ∩ N ⊆ movedSet A c :=
    moved_inter_covered_subset_of_one_contact (fun d hd =>
      (List.mem_cons.mp (List.mem_toFinset.mp hd)).elim Or.inl (fun h => Or.inr (hAC d h)))
  have hOut : movedSet A a \ (L ∪ N) = movedSet A a \ (movedSet A b ∪ movedSet A c) := by
    ext z
    constructor
    · intro hz
      obtain ⟨ha,hNot⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨ha,fun hi => hNot (mem_union.mpr
        ((mem_union.mp hi).elim (fun h => Or.inl (hbC h)) (fun h => Or.inr (hcC h))))⟩
    · intro hz
      obtain ⟨ha,hNot⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨ha,fun hi => hNot (mem_union.mpr
        ((mem_union.mp hi).elim
          (fun h => Or.inl (hInterB (mem_inter.mpr ⟨ha,h⟩)))
          (fun h => Or.inr (hInterC (mem_inter.mpr ⟨ha,h⟩)))))⟩
  have hAR : movedSet A a ⊆ R := fun z hz => mem_covered_iff.mpr ⟨a,by
    simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using hStem.endpoint_mem_cons,hz⟩
  have hcS : c ∈ S := hC.chain_members_in_carrier c (by simp)
  have Hab := hf.twoCycleSetup A hm (hS a haS) (hS b hbS) hab hiB
  have Hac := hf.twoCycleSetup A hm (hS a haS) (hS c hcS) hac hiC
  have Hbc := hf.twoCycleSetup A hm (hS b hbS) (hS c hcS) hbc hiBC
  have Hcb := hf.twoCycleSetup A hm (hS c hcS) (hS b hbS) (Ne.symm hbc)
    (by simpa only [inter_comm (movedSet A c) (movedSet A b)] using hiBC)
  have hClear (hRO : Disjoint R O) : StemClear A ((L∪N) ∪ movedSet A a) O u P := by
    rw [union_comm (L∪N),← covered_union_of_labels,← covered_insert_support]
    apply stem_clear_of_label_contacts hStem hStemChord
    · intro d hd
      exact hRO.mono_left (fun z hz => mem_covered_iff.mpr ⟨d,by
        simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using hd,hz⟩)
    · intro d hd hda e he hea
      rcases (mem_insert.mp he).resolve_left hea with he
      exact hStemContact d hd hda e (List.mem_append.mpr
        ((mem_union.mp he).elim (fun hh => Or.inl (List.mem_toFinset.mp hh))
          (fun hh => Or.inr (List.mem_toFinset.mp hh))))
  have hTot : R ∪ ((L∪N) ∪ movedSet A a) ⊆ W :=
    union_subset hRSub (union_subset (union_subset hLSub hNSub) (hAR.trans hRSub))
  have hxR : x ∈ R ∪ L := hCovB ▸ mem_covered_iff.mpr ⟨v,by
    simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using hPathB.endpoint_mem_cons,hxv⟩
  have hyR : y ∈ R ∪ N := hCovC ▸ mem_covered_iff.mpr ⟨w,by
    simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using hPathC.endpoint_mem_cons,hyw⟩
  exact fill_from_extracted_triangle hf hm hS (hS a haS) (hS b hbS) (hS c hcS)
    Hab Hac Hbc Hcb hFamilyB hFamilyC hBSub hCSub hbC hcC hI hAR hOut
    hStem hStemChord hClear hTot hPathB hPathC hFullB hFullC
    (by simp) (by simp) hCovB hCovC hx hy hxy hxR hyR hp hq hne

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq α]
variable {A : Automaton Q α}

omit [DecidableEq α] in
theorem IsChain.mem_dropLast_of_ne_endpoint {S : Finset α} {u a d : α} {P : List α}
    (h : IsChain A S u a P) (hd : d ∈ u::P) (hne : d ≠ a) :
    d ∈ (u::P).dropLast := by
  induction h with
  | refl =>
    simp_all
  | @step i j k N hi hInter hTail ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · simp
    · simpa using List.mem_cons_of_mem i (ih hd hne)

theorem close_attachment_fill {W O : Finset Q} {Γ : Set α} {S : Finset α}
    {u a b z v w : α} {P M J : List α}
    (hf : SupportedCycleFamily A W Γ) (hm : IncomparableCycleSupports A Γ)
    (hS : ∀ d ∈ S, d ∈ Γ)
    (hStem : IsChain A S u a P) (hBranch : IsChain A S a v (b::M))
    (hMin : ∀ K, IsChain A S u v K → (P++b::M).length ≤ K.length)
    (hZ : IsChain A S z w J) (hZChord : ChordlessRoute A z J)
    (hZNew : z ∉ u::(P++b::M))
    (hZA : (movedSet A a ∩ movedSet A z).Nonempty)
    (hZStem : ∀ d ∈ (u::P).dropLast, Disjoint (movedSet A d) (movedSet A z))
    (hZFar : ∀ d ∈ M, Disjoint (movedSet A z) (movedSet A d))
    (hJFar : ∀ e ∈ J, ∀ d ∈ u::(P++b::M), Disjoint (movedSet A e) (movedSet A d))
    {x y p q : Q} (hx : x ∈ O) (hy : y ∈ O) (hxy : x ≠ y)
    (hxv : x ∈ movedSet A v) (hyw : y ∈ movedSet A w)
    (hp : p ∈ movedSet A u) (hq : q ∈ movedSet A u) (hne : p ≠ q) :
    SupportedPairFill A W Γ O p q := by
  have hFull := hStem.concat_routes hBranch
  have hChord := hFull.shortest_is_chordless hMin
  obtain ⟨hPMin,hBMin⟩ := hStem.shortest_split hBranch hMin
  have hPChord := hStem.shortest_is_chordless hPMin
  have hBChord := hBranch.shortest_is_chordless hBMin
  have hab : a ≠ b := hBChord.1
  have hAfar : ∀ d ∈ M, Disjoint (movedSet A a) (movedSet A d) := hBChord.2.1
  have hPre : ∀ d ∈ u::P, d ∈ u::(P++b::M) := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hd)
  have hPost : ∀ d ∈ b::M, d ∈ u::(P++b::M) :=
    fun d hd => List.mem_cons_of_mem _ (List.mem_append_right _ hd)
  have haFull := hPre a hStem.endpoint_mem_cons
  have haz : a ≠ z := fun he => hZNew (he ▸ haFull)
  have hbz : b ≠ z := fun he => hZNew (he ▸ hPost b List.mem_cons_self)
  have hAF : ∀ e ∈ J, Disjoint (movedSet A a) (movedSet A e) :=
    fun e he => (hJFar e he a haFull).symm
  have haS := hStem.chain_members_in_carrier a
    (by simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using hStem.endpoint_mem_cons)
  have hSecond : IsChain A S a w (z::J) := IsChain.step haS hZA hZ
  have hSecondChord : ChordlessRoute A a (z::J) := ⟨haz,hAF,hZChord⟩
  have hCrossZ : ∀ d ∈ (u::P).dropLast, ∀ e ∈ z::J,
      Disjoint (movedSet A d) (movedSet A e) := by
    intro d hd e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hZStem d hd
    · exact (hJFar e he d (hPre d (List.mem_of_mem_dropLast hd))).symm
  have hSecondFull := (hStem.glue_chordless hPChord hSecond hSecondChord hCrossZ).2
  have hStemContact : ∀ d ∈ u::P, d ≠ a → ∀ e ∈ (b::M)++(z::J),
      Disjoint (movedSet A d) (movedSet A e) := by
    intro d hd hda e he
    have hDrop := hStem.mem_dropLast_of_ne_endpoint hd hda
    exact (List.mem_append.mp he).elim
      (fun he => hChord.cross_at_cut d hDrop e he)
      (fun he => hCrossZ d hDrop e he)
  by_cases hBZ : (movedSet A b ∩ movedSet A z).Nonempty
  · have hBetween : ∀ d ∈ b::M, ∀ e ∈ z::J,
        d = b ∧ e = z ∨ Disjoint (movedSet A d) (movedSet A e) := by
      intro d hd e he
      rcases List.mem_cons.mp he with rfl | he
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact Or.inl ⟨rfl,rfl⟩
        · exact Or.inr (hZFar d hd).symm
      · exact Or.inr (hJFar e he d (hPost d hd)).symm
    exact triangle_fill_from_label_routes hf hm hS hStem hPChord hBranch hSecond hChord
      hSecondFull hAfar hAF hBetween hab haz hbz hBZ hStemContact
      hx hy hxy hxv hyw hp hq hne
  · have hBetween : ∀ d ∈ b::M, ∀ e ∈ z::J, Disjoint (movedSet A d) (movedSet A e) := by
      intro d hd e he
      rcases List.mem_cons.mp he with rfl | he
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact disjoint_left.mpr (fun x hx hz => hBZ ⟨x,mem_inter.mpr ⟨hx,hz⟩⟩)
        · exact (hZFar d hd).symm
      · exact (hJFar e he d (hPost d hd)).symm
    exact y_fill_from_label_routes hf hm hS hStem hPChord hBranch hSecond hChord hSecondFull
      hAfar hBetween hStemContact hx hy hxy hxv hyw hp hq hne

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq α]
variable {A : Automaton Q α}

theorem fill_if_two_on_chordless_chain {W O : Finset Q} {Γ : Set α} {S : Finset α}
    (hf : SupportedCycleFamily A W Γ) (hm : IncomparableCycleSupports A Γ)
    (hS : ∀ d ∈ S, d ∈ Γ) {u v : α} {L : List α}
    (hPath : IsChain A S u v L) (hChord : ChordlessRoute A u L) (hNon : L ≠ [])
    {x y p q : Q} (hx : x ∈ O) (hy : y ∈ O) (hxy : x ≠ y)
    (hxPath : x ∈ covered A (insert u L.toFinset)) (hyPath : y ∈ covered A (insert u L.toFinset))
    (hp : p ∈ movedSet A u) (hq : q ∈ movedSet A u) (hne : p ≠ q) :
    SupportedPairFill A W Γ O p q := by
  classical
  by_contra hNo
  have hCard := chordless_no_fill_has_at_most_one_occupied hf hm hS hPath hChord hNon hp hq hne hNo
  have hEq := branch_path_occupation hx hxPath hCard
  have hy' := mem_inter.mpr ⟨hyPath,hy⟩
  rw [hEq] at hy'
  exact hxy (mem_singleton.mp hy').symm

theorem terminal_attachment_fill {W O : Finset Q} {Γ : Set α} {S : Finset α}
    {u a z w : α} {P J : List α}
    (hf : SupportedCycleFamily A W Γ) (hm : IncomparableCycleSupports A Γ)
    (hS : ∀ d ∈ S, d ∈ Γ)
    (hStem : IsChain A S u a P) (hPChord : ChordlessRoute A u P)
    (hZ : IsChain A S z w J) (hZChord : ChordlessRoute A z J)
    (hZNew : z ∉ u::P) (hZA : (movedSet A a ∩ movedSet A z).Nonempty)
    (hZStem : ∀ d ∈ (u::P).dropLast, Disjoint (movedSet A d) (movedSet A z))
    (hJFar : ∀ e ∈ J, ∀ d ∈ u::P, Disjoint (movedSet A e) (movedSet A d))
    {x y p q : Q} (hx : x ∈ O) (hy : y ∈ O) (hxy : x ≠ y)
    (hxa : x ∈ movedSet A a) (hyw : y ∈ movedSet A w)
    (hp : p ∈ movedSet A u) (hq : q ∈ movedSet A u) (hne : p ≠ q) :
    SupportedPairFill A W Γ O p q := by
  have ha := hStem.endpoint_mem_cons
  have haz : a ≠ z := fun he => hZNew (he ▸ ha)
  have haS := hStem.chain_members_in_carrier a
    (by simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using ha)
  have hSecond : IsChain A S a w (z::J) := IsChain.step haS hZA hZ
  have hSecondChord : ChordlessRoute A a (z::J) :=
    ⟨haz,fun d hd => (hJFar d hd a ha).symm,hZChord⟩
  have hCross : ∀ d ∈ (u::P).dropLast, ∀ e ∈ z::J,
      Disjoint (movedSet A d) (movedSet A e) := by
    intro d hd e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hZStem d hd
    · exact (hJFar e he d (List.mem_of_mem_dropLast hd)).symm
  obtain ⟨hFull,hChord⟩ := hStem.glue_chordless hPChord hSecond hSecondChord hCross
  apply fill_if_two_on_chordless_chain hf hm hS hFull hChord (by simp) hx hy hxy _ _ hp hq hne
  · apply mem_covered_iff.mpr
    refine ⟨a,?_,hxa⟩
    rw [hStem.route_labels_at_cut]
    exact mem_union.mpr (Or.inl (by simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using ha))
  · exact mem_covered_iff.mpr ⟨w,by
      simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using hFull.endpoint_mem_cons,hyw⟩

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq α]
variable {A : Automaton Q α}

theorem replace_attachment_fill {W O : Finset Q} {Γ : Set α} {S : Finset α}
    {u a b d z v w : α} {P M J : List α}
    (hf : SupportedCycleFamily A W Γ) (hm : IncomparableCycleSupports A Γ)
    (hS : ∀ e ∈ S, e ∈ Γ)
    (hStem : IsChain A S u a P) (hBranch : IsChain A S a v (b::d::M))
    (hMin : ∀ K, IsChain A S u v K → (P++b::d::M).length ≤ K.length)
    (hZ : IsChain A S z w J) (hZChord : ChordlessRoute A z J)
    (hZA : (movedSet A a ∩ movedSet A z).Nonempty)
    (hZD : (movedSet A z ∩ movedSet A d).Nonempty)
    (hZFar : ∀ e ∈ M, Disjoint (movedSet A z) (movedSet A e))
    (hJFar : ∀ e ∈ J, ∀ f ∈ u::(P++b::d::M), Disjoint (movedSet A e) (movedSet A f))
    {x y p q : Q} (hx : x ∈ O) (hy : y ∈ O) (hxy : x ≠ y)
    (hxv : x ∈ movedSet A v) (hyw : y ∈ movedSet A w)
    (hp : p ∈ movedSet A u) (hq : q ∈ movedSet A u) (hne : p ≠ q) :
    SupportedPairFill A W Γ O p q := by
  have hzS := hZ.chain_members_in_carrier z (mem_insert_self _ _)
  have haS := hStem.chain_members_in_carrier a (by
    simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using hStem.endpoint_mem_cons)
  have hNewEnd : IsChain A S z v (d::M) :=
    IsChain.step hzS hZD (hBranch.suffix_at (L := [b]))
  have hNewStem : IsChain A S u z (P++[z]) :=
    hStem.concat_routes (IsChain.step haS hZA (IsChain.refl hzS))
  have hFull := hNewStem.concat_routes hNewEnd
  have hNewMin : ∀ K, IsChain A S u v K → ((P++[z])++d::M).length ≤ K.length := by
    intro K hK
    simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using hMin K hK
  have hFullChord := hFull.shortest_is_chordless hNewMin
  obtain ⟨hStemMin,_⟩ := hNewStem.shortest_split hNewEnd hNewMin
  have hStemChord := hNewStem.shortest_is_chordless hStemMin
  cases J with
  | nil =>
    cases hZ
    apply fill_if_two_on_chordless_chain hf hm hS hFull hFullChord (by simp)
      hx hy hxy _ _ hp hq hne
    · exact mem_covered_iff.mpr ⟨v,by
        simpa only [mem_insert,List.mem_toFinset,List.mem_cons] using hFull.endpoint_mem_cons,hxv⟩
    · exact mem_covered_iff.mpr ⟨z,by simp,hyw⟩
  | cons e J =>
    have hCross : ∀ f ∈ (u::(P++[z])).dropLast, ∀ g ∈ e::J,
        Disjoint (movedSet A f) (movedSet A g) := by
      intro f hf' g hg
      have hfP : f ∈ u::P := by
        change f ∈ ((u::P)++[z]).dropLast at hf'
        have hDropLast : ∀ Q : List α, (Q++[z]).dropLast = Q := by
          intro Q
          induction Q with
          | nil => rfl
          | cons a Q ih =>
            cases Q with
            | nil => rfl
            | cons b Q =>
              change a :: ((b::Q)++[z]).dropLast = a::b::Q
              rw [ih]
        rw [hDropLast] at hf'
        exact hf'
      exact (hJFar g hg f (by
        simpa only [List.mem_cons,List.mem_append] using
          (show f = u ∨ f ∈ P ∨ f ∈ b::d::M from
            (List.mem_cons.mp hfP).elim Or.inl (fun h => Or.inr (Or.inl h))))).symm
    have hFullSecond := (hNewStem.glue_chordless hStemChord hZ hZChord hCross).2
    have hBetween : ∀ f ∈ d::M, ∀ g ∈ e::J, Disjoint (movedSet A f) (movedSet A g) := by
      intro f hf' g hg
      exact (hJFar g hg f (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ hf')))).symm
    have hContact : ∀ f ∈ u::(P++[z]), f ≠ z → ∀ g ∈ (d::M)++(e::J),
        Disjoint (movedSet A f) (movedSet A g) := by
      intro f hf' hfz g hg
      have hDrop := hNewStem.mem_dropLast_of_ne_endpoint hf' hfz
      exact (List.mem_append.mp hg).elim
        (fun hh => hFullChord.cross_at_cut f hDrop g hh)
        (fun hh => hCross f hDrop g hh)
    exact y_fill_from_label_routes hf hm hS hNewStem hStemChord hNewEnd hZ
      hFullChord hFullSecond hZFar hBetween hContact hx hy hxy hxv hyw hp hq hne

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem same_support_hole_fill_verified : SameSupportHoleFill A := by
  classical
  intro Γ W hf hm proper O p q hne hOcc hExist
  obtain ⟨u,hu,hp,hq⟩ := hExist
  by_contra hNo
  obtain ⟨S,x,y,v,w,t,L,K,hS,hx,hy,hxy,hxv,hyw,hL,hLNe,hMin,ht,hK,hKNe,hAttach⟩ :=
    branch_extraction_seed hf hm hu (proper u hu) hOcc hp hq hne hNo
  have hTS : {d | d ∈ u::L} ⊆ (S : Set α) := by
    intro d hd
    exact hL.chain_members_in_carrier d (by
      simpa only [mem_insert,List.mem_toFinset,List.mem_cons,Set.mem_ofPred_eq] using hd)
  obtain ⟨z,J,hzS,hzNew,htz,hZ,hZChord,hJFar⟩ :=
    hK.normalize_shortest_attachment ht hKNe hAttach hTS
  obtain ⟨a,P,M,hSplit,hStem,hBranch,hAZ,hZStem⟩ :=
    hL.split_at_first_contact (z := z) ⟨t,ht,htz⟩
  subst L
  have hBranchMin := (hStem.shortest_split hBranch hMin).2
  have hStemMin := (hStem.shortest_split hBranch hMin).1
  have hLabels : ∀ d ∈ S, d ∈ Γ := fun d hd => (hS d).mp hd
  have hCases := hBranch.classify_attachment hBranchMin hzS hAZ
  cases hCases with
  | @single M hSep =>
    cases M with
    | nil =>
      cases hBranch
      simp only [List.append_nil] at hzNew hJFar
      exact hNo (terminal_attachment_fill hf hm hLabels hStem
        (hStem.shortest_is_chordless hStemMin) hZ hZChord hzNew hAZ hZStem hJFar
        hx hy hxy hxv hyw hp hq hne)
    | cons b M =>
      exact hNo (close_attachment_fill hf hm hLabels hStem hBranch hMin hZ hZChord
        hzNew hAZ hZStem (fun e he => hSep e (List.mem_cons_of_mem _ he)) hJFar
        hx hy hxy hxv hyw hp hq hne)
  | @adjacent b M _ hFar =>
    exact hNo (close_attachment_fill hf hm hLabels hStem hBranch hMin hZ hZChord
      hzNew hAZ hZStem hFar hJFar hx hy hxy hxv hyw hp hq hne)
  | @replace b d M hZD hFar =>
    exact hNo (replace_attachment_fill hf hm hLabels hStem hBranch hMin hZ hZChord
      hAZ hZD hFar hJFar hx hy hxy hxv hyw hp hq hne)

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem supported_all_pairs_verified (O : Finset Q) :
    ∀ (W : Finset Q) (Γ : Set α), SupportedCycleFamily A W Γ →
      IncomparableCycleSupports A Γ → (∀ a ∈ Γ, movedSet A a ≠ W) →
      ∀ p ∈ W, ∀ q ∈ W, p ≠ q → 2 ≤ (O ∩ W).card →
        SupportedPairFill A W Γ O p q :=
  supported_all_pairs_of_same_support A (same_support_hole_fill_verified A) O

theorem exists_maximal_cycle_support {Γ : Set α} {a : α} (ha : a ∈ Γ) :
    ∃ b ∈ Γ, movedSet A a ⊆ movedSet A b ∧
      ∀ c ∈ Γ, movedSet A b ⊆ movedSet A c → movedSet A b = movedSet A c := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ b ∈ Γ, movedSet A a ⊆ movedSet A b ∧ Fintype.card Q - (movedSet A b).card = k
  have hP : ∃ k, P k := ⟨_,a,ha,fun _ h => h,rfl⟩
  obtain ⟨b,hb,hab,hCard⟩ := Nat.find_spec hP
  refine ⟨b,hb,hab,?_⟩
  intro c hc hbc
  by_contra hne
  have hlt : (movedSet A b).card < (movedSet A c).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hbc,hne⟩)
  have hLe : Nat.find hP ≤ Fintype.card Q - (movedSet A c).card :=
    Nat.find_min' hP (show P _ from ⟨c,hc,hab.trans hbc,rfl⟩)
  have hCardC := Finset.card_le_univ (movedSet A c)
  omega

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem evaluate_with_support_cover {Γ Δ : Set α}
    (hCycle : ∀ a ∈ Γ, IsSingleCycle A a)
    (hCycle' : ∀ b ∈ Δ, IsSingleCycle A b)
    (hCover : ∀ a ∈ Γ, ∃ b ∈ Δ, movedSet A a ⊆ movedSet A b) :
    ∀ w : List α, WordIn Γ w → ∀ x : Q,
      ∃ w' : List α, WordIn Δ w' ∧ A.eval x w' = A.eval x w := by
  intro w
  induction w with
  | nil => exact fun _ x => ⟨[],by simp [WordIn],rfl⟩
  | cons a w ih =>
    intro hw x
    have ha := hw a List.mem_cons_self
    have hw' : WordIn Γ w := fun d hd => hw d (List.mem_cons_of_mem _ hd)
    obtain ⟨T,hT,hTE⟩ := ih hw' (A.step x a)
    by_cases hx : x ∈ movedSet A a
    · obtain ⟨b,hb,hab⟩ := hCover a ha
      have hy : A.step x a ∈ movedSet A a := by
        by_contra hy
        have he := step_eq_self_of_not_mem_movedSet A hy
        have hbij := (bijective_eval_of_singleCycle (A := A) (w := [a]) (by
          intro d hd
          have hEq : d=a := by simpa using hd
          exact hEq.symm ▸ hCycle a ha)).1
        have hEx : A.step (A.step x a) a = A.step x a := he
        have hEx' : A.eval (A.step x a) [a] = A.eval x [a] := by
          simpa [Automaton.eval_cons,Automaton.eval_nil] using hEx
        have hFixed := hbij hEx'
        exact (by simpa [movedSet] using hx : A.step x a ≠ x) hFixed
      obtain ⟨m,_,hm⟩ := (hCycle' b hb).exists_lt_iterStep_eq (hab hx) (hab hy)
      refine ⟨List.replicate m b ++ T,wordIn_append (wordIn_replicate hb m) hT,?_⟩
      rw [Automaton.eval_append,eval_replicate,hm,Automaton.eval_cons,hTE]
    · refine ⟨T,hT,?_⟩
      rw [Automaton.eval_cons,step_eq_self_of_not_mem_movedSet A hx] at *
      exact hTE

theorem SupportedCycleFamily.normalize_maximal
    {W : Finset Q} {Γ : Set α} (h : SupportedCycleFamily A W Γ) :
    ∃ Δ ⊆ Γ, SupportedCycleFamily A W Δ ∧ IncomparableCycleSupports A Δ := by
  classical
  let U := {T : Finset Q // ∃ a ∈ Γ, movedSet A a = T ∧
    ∀ c ∈ Γ, T ⊆ movedSet A c → T = movedSet A c}
  let f (t : U) : α := Classical.choose t.2
  have hf (t : U) : f t ∈ Γ ∧ movedSet A (f t) = t.1 ∧
      ∀ c ∈ Γ, t.1 ⊆ movedSet A c → t.1 = movedSet A c := Classical.choose_spec t.2
  let Δ : Set α := Set.range f
  have hSub : Δ ⊆ Γ := by
    rintro _ ⟨t,rfl⟩
    exact (hf t).1
  have hCover : ∀ a ∈ Γ, ∃ b ∈ Δ, movedSet A a ⊆ movedSet A b := by
    intro a ha
    obtain ⟨b,hb,hab,hMax⟩ := exists_maximal_cycle_support A ha
    let t : U := ⟨movedSet A b,b,hb,rfl,hMax⟩
    exact ⟨f t,⟨t,rfl⟩,by rw [(hf t).2.1]; exact hab⟩
  refine ⟨Δ,hSub,⟨fun b hb => h.singleCycle b (hSub hb),
    fun b hb => h.support_le b (hSub hb),?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨a,ha,hxa⟩ := h.covered x hx
    obtain ⟨b,hb,hab⟩ := hCover a ha
    exact ⟨b,hb,hab hxa⟩
  · intro a ha b hb
    exact h.coincide a (hSub ha) b (hSub hb)
  · intro x hx y hy
    obtain ⟨w,hw,he⟩ := h.connected x hx y hy
    obtain ⟨w',hw',he'⟩ := evaluate_with_support_cover A h.singleCycle
      (fun b hb => h.singleCycle b (hSub hb)) hCover w hw x
    exact ⟨w',hw',he'.trans he⟩
  · rintro a ⟨t,rfl⟩ b ⟨v,rfl⟩ hne hab
    have hEq := (hf t).2.2 (f v) (hf v).1 (by rwa [← (hf t).2.1])
    have htv : t = v := Subtype.ext (hEq.trans (hf v).2.1)
    exact hne (congrArg f htv)

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata

private def holePaid (r : ℕ) : ℕ := (r - 1) * (2 * (r - 1) + 3)

private theorem holePaid_mono {a b : ℕ} (h : a ≤ b) :
    holePaid a ≤ holePaid b := by
  unfold holePaid
  have h' : a - 1 ≤ b - 1 := by omega
  exact Nat.mul_le_mul h' (by omega)

private theorem holePaid_succ {a : ℕ} (ha : 1 ≤ a) :
    holePaid (a + 1) = holePaid a + (4 * a + 1) := by
  unfold holePaid
  have h : a = (a - 1) + 1 := by omega
  generalize h' : a - 1 = b at *
  have h'' : a + 1 - 1 = b + 1 := by omega
  rw [h'', h]
  ring

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem resetThreshold_le_of_hole_compression
    (hTwo : 2 ≤ Fintype.card Q) {first : α}
    (hFirst : (A.image Finset.univ [first]).card ≤ Fintype.card Q - 1)
    (hCompress : ∀ S : Finset Q, 2 ≤ S.card →
      ∃ v : List α, v.length ≤ 4 * (Fintype.card Q - S.card) + 1 ∧
         (A.image S v).card ≤ S.card - 1) :
    A.resetThreshold ≤ 2 * (Fintype.card Q)^2 + 3 - 5 * Fintype.card Q := by
  let n := Fintype.card Q
  let r (w : List α) := n - (A.image Finset.univ w).card
  have hPos : ∀ w : List α, 1 ≤ (A.image Finset.univ w).card := by
    have hUniv : 0 < (Finset.univ : Finset Q).card := by simp only [card_univ]; omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hUniv
    intro w
    exact Finset.card_pos.mpr ⟨A.eval q w, A.mem_image.mpr ⟨q, hq, rfl⟩⟩
  have hLoop : ∀ k : ℕ, ∀ w : List α,
      (A.image Finset.univ w).card ≤ k → 1 ≤ r w →
      ∃ wf : List α, (A.image Finset.univ wf).card ≤ 1 ∧
         wf.length + holePaid (r w) ≤ w.length + holePaid (n - 1) := by
    intro k
    induction k with
    | zero =>
      intro w hk _
      exact False.elim (by have := hPos w; omega)
    | succ k ih =>
      intro w hk hr
      by_cases hd : (A.image Finset.univ w).card ≤ 1
      · refine ⟨w, hd, Nat.add_le_add_left (holePaid_mono ?_) _⟩
        dsimp [r]
        have := hPos w
        omega
      · obtain ⟨v, hvL, hvD⟩ := hCompress (A.image Finset.univ w) (by omega)
        rw [← Automaton.image_append] at hvD
        have hGrow : r w + 1 ≤ r (w ++ v) := by
          dsimp [r]
          have hn : (A.image Finset.univ w).card ≤ n := Finset.card_le_univ _
          omega
        have hCharge := holePaid_mono hGrow
        rw [holePaid_succ hr] at hCharge
        obtain ⟨wf, hf, hBudget⟩ := ih (w ++ v) (by omega) (by omega)
        rw [List.length_append] at hBudget
        have hvL' : v.length ≤ 4 * r w + 1 := hvL
        exact ⟨wf, hf, by omega⟩
  obtain ⟨wf, hf, hBudget⟩ := hLoop n [first] (Finset.card_le_univ _) (by
    dsimp [r, n]; omega)
  have hRt := A.resetThreshold_le_of_card_image_le_one hf
  have hPoly : 1 + holePaid (n - 1) = 2 * n ^ 2 + 3 - 5 * n := by
    unfold holePaid
    have hn : 2 ≤ n := hTwo
    set m := n - 2
    have hm : n = m + 2 := by dsimp [m]; omega
    have hSub : n - 1 - 1 = m := by omega
    rw [hSub, hm]
    have h : 1 + m * (2 * m + 3) + 5 * (m + 2) = 2 * (m + 2)^2 + 3 := by ring
    omega
  simp only [List.length_singleton] at hBudget
  have hb : wf.length ≤ 1 + holePaid (n - 1) := by omega
  exact hRt.trans (hb.trans (le_of_eq hPoly))

end TruthMines.Results.CoincidingCyclesReset

namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

/-- Any pair of distinct states can be sent into a target set of at least two states
using at most four cycle letters per state outside the target set. Applied to the
inverse automaton, this gives a preimage witness for compression in the original
automaton via `resetThreshold_le_of_inv_holePairFill`. -/
def HolePairFill (Γ : Set α) : Prop :=
  ∀ (S : Finset Q) (p q : Q), 2 ≤ S.card → p ≠ q →
    ∃ w : List α, WordIn Γ w ∧ w.length ≤ 4 * (Fintype.card Q - S.card) ∧
      A.eval p w ∈ S ∧ A.eval q w ∈ S

omit [Fintype Q] in
private theorem holeMergeDrop (S : Finset Q) (c : α)
    {p q : Q} (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q)
    (he : A.step p c = A.step q c) :
    (A.image S [c]).card ≤ S.card - 1 := by
  have hsub : A.image S [c] ⊆ A.image (S.erase q) [c] := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := A.mem_image.mp hy
    by_cases hxq : x = q
    · subst x
      exact A.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hne, hp⟩, by simpa using he⟩
    · exact A.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxq, hx⟩, rfl⟩
  calc
    (A.image S [c]).card ≤ (A.image (S.erase q) [c]).card := Finset.card_le_card hsub
    _ ≤ (S.erase q).card := A.card_image_le _ _
    _ = S.card - 1 := Finset.card_erase_of_mem hq

theorem resetThreshold_le_of_inv_holePairFill
    (Γ : Set α) (hΓ : HasCoincidingCycles A Γ)
    (hSync : A.IsSynchronizing) (hn : 2 ≤ Fintype.card Q)
    (hFill : HolePairFill (invAutomaton A) Γ) :
    A.resetThreshold ≤ 2 * (Fintype.card Q)^2 + 3 - 5 * Fintype.card Q := by
  obtain ⟨c, p, q, hpq, hmerge⟩ := A.exists_letter_merging_pair hSync hn
  have hFirst := holeMergeDrop A (Finset.univ : Finset Q) c
    (Finset.mem_univ p) (Finset.mem_univ q) hpq hmerge
  refine resetThreshold_le_of_hole_compression A hn (by simpa only [Finset.card_univ] using hFirst) ?_
  intro S hS
  obtain ⟨w, hw, hwlen, hp, hq⟩ := hFill S p q hS hpq
  have hw' : ∀ b ∈ w, IsSingleCycle A b := fun b hb => hΓ.singleCycle b (hw b hb)
  have hp' : p ∈ A.image S w.reverse :=
    A.mem_image.mpr ⟨(invAutomaton A).eval p w, hp, eval_invAutomaton_reverse hw' p⟩
  have hq' : q ∈ A.image S w.reverse :=
    A.mem_image.mpr ⟨(invAutomaton A).eval q w, hq, eval_invAutomaton_reverse hw' q⟩
  refine ⟨w.reverse ++ [c], ?_, ?_⟩
  · simpa [List.length_append] using Nat.add_le_add_right hwlen 1
  · rw [Automaton.image_append]
    have hDrop := holeMergeDrop A (A.image S w.reverse) c hp' hq' hpq hmerge
    have hLe := A.card_image_le S w.reverse
    omega

end TruthMines.Results.CoincidingCyclesReset
namespace TruthMines.Results.CoincidingCyclesReset
open Finset TruthMines.Core.Automata
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem proper_hole_pair_fill_verified {Γ : Set α}
    (hCC : HasCoincidingCycles A Γ) (hn : 2 ≤ Fintype.card Q)
    (hProper : ∀ a ∈ Γ, movedSet A a ≠ (Finset.univ : Finset Q)) :
    HolePairFill A Γ := by
  obtain ⟨Δ,hSub,hFam,hInc⟩ := (hCC.supported_univ A hn).normalize_maximal A
  intro S p q hS hne
  have hOcc : 2 ≤ (S ∩ (Finset.univ : Finset Q)).card := by simpa using hS
  have h := supported_all_pairs_verified A S Finset.univ Δ hFam hInc
    (fun a ha => hProper a (hSub ha)) p (mem_univ p) q (mem_univ q) hne hOcc
  obtain ⟨w,hw,hwlen,hp,hq⟩ := h
  refine ⟨w,fun a ha => hSub (hw a ha),?_,hp,hq⟩
  simpa only [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ] using hwlen

theorem coinciding_cycles_reset_threshold_coefficient_two_aux {Γ : Set α}
    (hCC : HasCoincidingCycles A Γ) (hSync : A.IsSynchronizing)
    (hn : 2 ≤ Fintype.card Q) :
    A.resetThreshold ≤ 2 * (Fintype.card Q)^2 + 3 - 5 * Fintype.card Q := by
  by_cases hFull : ∃ a ∈ Γ, movedSet A a = (Finset.univ : Finset Q)
  · obtain ⟨a,ha,he⟩ := hFull
    have hCard : (movedSet A a).card = Fintype.card Q := by simp [he]
    have h := circular_resetThreshold_le_aux A hSync (hCC.singleCycle a ha) hCard
    omega
  · apply resetThreshold_le_of_inv_holePairFill A Γ hCC hSync hn
    apply proper_hole_pair_fill_verified (invAutomaton A) hCC.invAutomaton hn
    intro a ha he
    rw [movedSet_invAutomaton (hCC.singleCycle a ha)] at he
    exact hFull ⟨a,ha,he⟩

end TruthMines.Results.CoincidingCyclesReset
