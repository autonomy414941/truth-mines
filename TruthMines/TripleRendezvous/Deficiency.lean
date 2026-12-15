import Mathlib.Combinatorics.Hall.Finite
import TruthMines.CernyCubicResetBound.MergeGraphsAndBlockCap

/-!
# Triple rendezvous and the deficiency of the merge graph

We use the automata and merge graphs from `CernyCubicResetBound`. At a time when no
three states have met, requiring that every word send at most two units of nonnegative
mass to any one state is exactly the system of vertex and edge constraints below.

This file gives a discrete version of the optimization in Gonze and Jungers,
[On the Synchronizing Probability Function and the Triple Rendezvous Time for
Synchronizing Automata](https://arxiv.org/abs/1410.4034), §3. Hall's theorem on a
bipartite double cover with dummy vertices gives both the optimum and a *common*
set of tight equations for every optimal mass distribution.
-/

open TruthMines.CernyCubicResetBound
open Finset

namespace TruthMines.TripleRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

/-- No word of length at most `T` maps three distinct starting states to one state. -/
def NoTriple (T : ℕ) : Prop :=
  ∀ w : List α, w.length ≤ T → ∀ y : Q, #{x | A.eval x w = y} ≤ 2

lemma NoTriple.mono {A : Automaton Q α} {s t : ℕ} (h : NoTriple A t) (hst : s ≤ t) :
    NoTriple A s :=
  fun w hw => h w (hw.trans hst)

/-- A mass distribution satisfying the constraints of the time-`t` merge graph. -/
structure Feasible (t : ℕ) (p : Q → ℚ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  cap : ∀ x, p x ≤ 2
  edge : ∀ x y, A.AreMergedWithin t x y → p x + p y ≤ 2

lemma push_sum (w : List α) (p : Q → ℚ) :
    ∑ y, A.pushMap w p y = ∑ x, p x :=
  sum_fiberwise univ (fun x => A.eval x w) p

variable {A} {t : ℕ} {p : Q → ℚ}

lemma push_nonneg (hp : ∀ x, 0 ≤ p x) (A : Automaton Q α) (w : List α) (y : Q) :
    0 ≤ A.pushMap w p y :=
  sum_nonneg fun x _ => hp x

lemma Feasible.push_cap (hp : Feasible A t p) (h : NoTriple A t)
    {w : List α} (hw : w.length ≤ t) (y : Q) : A.pushMap w p y ≤ 2 := by
  let S := univ.filter (fun x => A.eval x w = y)
  change ∑ x ∈ S, p x ≤ 2
  have hc : S.card ≤ 2 := h w hw y
  by_cases htwo : S.card = 2
  · obtain ⟨x, z, hxz, hs⟩ := card_eq_two.mp htwo
    have hm : ∀ q ∈ S, A.eval q w = y := fun q hq => (mem_filter.mp hq).2
    rw [hs] at hm ⊢
    rw [sum_pair hxz]
    exact hp.edge x z ⟨hxz, w, hw, (hm x (by simp)).trans (hm z (by simp)).symm⟩
  · have hs : S.card ≤ 1 := by omega
    refine (sum_le_card_nsmul S p 2 (fun x _ => hp.cap x)).trans ?_
    rcases Nat.eq_zero_or_pos S.card with hz | hz
    · simp [hz]
    · have h1 : S.card = 1 := by omega
      simp [h1]

lemma feasible_of_push_cap (hp : ∀ x, 0 ≤ p x)
    (h : ∀ w : List α, w.length ≤ t → ∀ y, A.pushMap w p y ≤ 2) : Feasible A t p := by
  refine ⟨hp, fun x => ?_, ?_⟩
  · simpa using h [] (Nat.zero_le t) x
  · rintro x y ⟨hxy, w, hw, hEq⟩
    rw [← sum_pair (f := p) hxy]
    refine le_trans ?_ (h w hw (A.eval y w))
    change _ ≤ ∑ z ∈ univ.filter (fun z => A.eval z w = A.eval y w), p z
    apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => hp z)
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [hEq]

lemma Feasible.push (hp : Feasible A t p) (h : NoTriple A t)
    {u : List α} {r : ℕ} (hu : u.length + r ≤ t) : Feasible A r (A.pushMap u p) := by
  apply feasible_of_push_cap (push_nonneg hp.nonneg A u)
  intro w hw y
  rw [← A.pushMap_append]
  exact hp.push_cap h (by rw [List.length_append]; omega) y

lemma Feasible.sum_le_rank (hp : Feasible A t p) (h : NoTriple A t)
    {w : List α} (hw : w.length ≤ t) :
    ∑ x, p x ≤ 2 * ((A.image univ w).card : ℚ) := by
  rw [← push_sum A w p]
  have hz : ∀ y ∈ univ, y ∉ A.image univ w → A.pushMap w p y = 0 := by
    intro y _ hy
    change (∑ x ∈ univ.filter (fun x => A.eval x w = y), p x) = 0
    exact sum_eq_zero fun x hx =>
      False.elim (hy (A.mem_image.mpr ⟨x, mem_univ _, (mem_filter.mp hx).2⟩))
  rw [← sum_subset (subset_univ (A.image univ w)) hz]
  simpa [nsmul_eq_mul, mul_comm] using
    sum_le_card_nsmul _ _ 2 (fun x (_ : x ∈ A.image univ w) => hp.push_cap h hw x)

variable (A)

/-- Hall deficiency of the bipartite double cover of the merge graph. -/
noncomputable def deficiency (t : ℕ) : ℕ :=
  univ.sup fun S : Finset Q => S.card - (S.biUnion (A.mergeNeighbors t)).card

lemma deficiency_le_card (t : ℕ) : deficiency A t ≤ Fintype.card Q :=
  Finset.sup_le fun _ _ => (Nat.sub_le _ _).trans (card_le_univ _)

lemma deficiency_antitone : Antitone (deficiency A) := by
  intro t u htu
  apply Finset.sup_le
  intro S hS
  apply le_trans _ (le_sup (s := univ)
    (f := fun S : Finset Q => S.card - (S.biUnion (A.mergeNeighbors t)).card) hS)
  apply Nat.sub_le_sub_left
  apply card_le_card
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_biUnion.mp hy
  exact mem_biUnion.mpr ⟨x, hx, A.mergeNeighbors_mono htu x hxy⟩

/-- Adding `deficiency A t` spare right vertices permits a matching of every left vertex. -/
lemma exists_matching (t : ℕ) :
    ∃ f : Q → Q ⊕ Fin (deficiency A t), Function.Injective f ∧
      ∀ x y, f x = .inl y → A.AreMergedWithin t x y := by
  let B (x : Q) := (A.mergeNeighbors t x).disjSum (univ : Finset (Fin (deficiency A t)))
  have hall : ∀ S : Finset Q, S.card ≤ (S.biUnion B).card := by
    intro S
    rcases eq_empty_or_nonempty S with rfl | ⟨x, hx⟩
    · simp
    have hsub :
        (S.biUnion (A.mergeNeighbors t)).disjSum (univ : Finset (Fin (deficiency A t))) ⊆
          S.biUnion B := by
      intro q hq
      rcases mem_disjSum.mp hq with ⟨y, hy, rfl⟩ | ⟨j, hj, rfl⟩
      · obtain ⟨z, hz, hzy⟩ := mem_biUnion.mp hy
        exact mem_biUnion.mpr ⟨z, hz, mem_disjSum.mpr (.inl ⟨y, hzy, rfl⟩)⟩
      · exact mem_biUnion.mpr ⟨x, hx, mem_disjSum.mpr (.inr ⟨j, hj, rfl⟩)⟩
    refine le_trans ?_ (card_le_card hsub)
    rw [card_disjSum, card_univ, Fintype.card_fin]
    have hle : S.card - (S.biUnion (A.mergeNeighbors t)).card ≤ deficiency A t :=
      le_sup (f := fun S : Finset Q => S.card - (S.biUnion (A.mergeNeighbors t)).card)
        (mem_univ S)
    omega
  obtain ⟨f, hf, hb⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  refine ⟨f, hf, fun x y hxy => ?_⟩
  have he := hb x
  rw [hxy] at he
  simpa [B] using he

/-- An optimizer can be taken to have only the weights 0, 1 and 2. -/
lemma exists_feasible (t : ℕ) :
    ∃ p : Q → ℚ, Feasible A t p ∧
      ∑ x, p x = (Fintype.card Q : ℚ) + deficiency A t := by
  obtain ⟨S, _, hS⟩ := exists_max_image (univ : Finset (Finset Q))
    (fun S => (S.card : ℤ) - (S.biUnion (A.mergeNeighbors t)).card) univ_nonempty
  let N := S.biUnion (A.mergeNeighbors t)
  have heq : S.card = N.card + deficiency A t := by
    have hu : deficiency A t + N.card ≤ S.card := by
      have hzero : (N.card : ℤ) ≤ S.card := by
        simpa [N] using hS ∅ (mem_univ _)
      suffices deficiency A t ≤ S.card - N.card by omega
      apply Finset.sup_le
      intro U hU
      have := hS U hU
      dsimp [N] at *
      omega
    have hl : S.card - N.card ≤ deficiency A t :=
      le_sup (f := fun S : Finset Q => S.card - (S.biUnion (A.mergeNeighbors t)).card)
        (mem_univ S)
    omega
  let p : Q → ℚ := fun x => 1 + (if x ∈ S then 1 else 0) - (if x ∈ N then 1 else 0)
  refine ⟨p, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    unfold p
    split_ifs <;> norm_num
  · intro x
    unfold p
    split_ifs <;> norm_num
  · intro x y he
    have hx : x ∈ S → y ∈ N :=
      fun h => mem_biUnion.mpr ⟨x, h, A.mem_mergeNeighbors.mpr he⟩
    have hy : y ∈ S → x ∈ N :=
      fun h => mem_biUnion.mpr ⟨y, h, A.mem_mergeNeighbors.mpr (A.areMergedWithin_symm he)⟩
    unfold p
    split_ifs <;> norm_num1
    all_goals tauto
  · simp [p, sum_sub_distrib, sum_add_distrib, heq]
    ring

/-- The matching equations are simultaneously tight at every optimum. -/
lemma tight_matching {s : ℕ} (f : Q → Q ⊕ Fin s) (hf : Function.Injective f)
    (hm : ∀ x y, f x = .inl y → A.AreMergedWithin t x y)
    (hp : Feasible A t p) (htot : ∑ x, p x = (Fintype.card Q : ℚ) + s) :
    ∀ x, p x + Sum.elim p (fun _ => 0) (f x) = 2 := by
  let g : Q ⊕ Fin s → ℚ := fun z => 2 - Sum.elim p (fun _ => 0) z
  have hle : ∀ x ∈ (univ : Finset Q), p x ≤ g (f x) := by
    intro x _
    unfold g
    cases he : f x with
    | inl y => exact le_sub_iff_add_le.mpr (hp.edge x y (hm x y he))
    | inr j => simpa using hp.cap x
  have hsub : univ.image f ⊆ (univ : Finset Q).disjSum (univ : Finset (Fin s)) := by
    rintro z _
    cases z <;> simp
  have hu : (∑ x, g (f x)) ≤ ∑ x, p x := by
    rw [← sum_image hf.injOn]
    refine (sum_le_sum_of_subset_of_nonneg hsub ?_).trans ?_
    · rintro (x | j) _ _
      · exact sub_nonneg.mpr (hp.cap x)
      · norm_num [g]
    · rw [sum_disjSum]
      simp only [g, Sum.elim_inl, Sum.elim_inr, sum_sub_distrib, sum_const, card_univ,
        nsmul_eq_mul, Fintype.card_fin, sub_zero, htot]
      linarith
  have heq := (sum_eq_sum_iff_of_le hle).mp (le_antisymm (sum_le_sum hle) hu)
  intro x
  exact eq_sub_iff_add_eq.mp (heq x (mem_univ x))

end TruthMines.TripleRendezvous
