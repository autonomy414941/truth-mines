module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

/-!
# Distinct supersets for coding the exceptional samples

With at least 5m extra coordinates, a set E of fewer than m omissions
can be enlarged by m more omissions in a way that encodes both E and
an arbitrary subset of the original m coordinates.
-/

@[expose] public section

namespace TruthMines.Results.CubeJoin

open Finset

/-- Compare the two degrees in the matching problem one factor at a time. -/
private theorem choose_gap (m j : ℕ) (hj : j ≤ m) :
    2 ^ j * (m + j).choose j ≤ (3 * m + j).choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.mul_assoc, ← Nat.add_one_mul_choose_eq,
      ← Nat.add_one_mul_choose_eq, pow_succ]
    calc
      _ = (2 * (m + j + 1)) * (2 ^ j * (m + j).choose j) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (by omega) (ih (by omega))

variable (X Y : Type*) [Fintype X]

/-- A request for a code is a set of original sites and a small set of
omitted extra sites. -/
abbrev Request := {p : Finset X × Finset Y // p.2.card < Fintype.card X}

variable {X Y} [DecidableEq Y]

private def extendsBy (p : Request X Y) (D : Finset Y) : Prop :=
  p.val.2 ⊆ D ∧ (D \ p.val.2).card = Fintype.card X

private instance (p : Request X Y) (D : Finset Y) : Decidable (extendsBy p D) := by
  unfold extendsBy
  infer_instance

variable [Fintype Y]

private def options (p : Request X Y) : Finset (Finset Y) :=
  univ.filter (extendsBy p)

private theorem mem_options {p : Request X Y} {D : Finset Y} :
    D ∈ options p ↔ extendsBy p D := by simp [options]

/-- Every m-subset of the complement of E gives a neighbor. -/
private theorem options_lower (hk : 5 * Fintype.card X ≤ Fintype.card Y)
    (p : Request X Y) :
    2 ^ Fintype.card X * (2 * Fintype.card X).choose (Fintype.card X) ≤
      (options p).card := by
  let m := Fintype.card X
  let E := p.val.2
  have he : E.card < m := p.property
  have h : (4 * m).choose m ≤ Eᶜ.card.choose m :=
    Nat.choose_le_choose _ (by rw [card_compl]; unfold m at *; omega)
  have hc : 2 ^ m * (2 * m).choose m ≤ (4 * m).choose m := by
    simpa only [show m + m = 2 * m by omega, show 3 * m + m = 4 * m by omega] using
      choose_gap m m le_rfl
  refine (hc.trans h).trans ?_
  rw [← card_powersetCard]
  have remove (A : Finset Y) (ha : A ∈ Eᶜ.powersetCard m) : (E ∪ A) \ E = A := by
    rw [union_sdiff_left]
    apply sdiff_eq_self_of_disjoint
    exact disjoint_left.2 fun _ hx => (mem_compl.1 ((mem_powersetCard.1 ha).1 hx))
  apply card_le_card_of_injOn (fun A => E ∪ A)
  · intro A hA
    apply mem_options.2
    exact ⟨subset_union_left, (congrArg card (remove A hA)).trans (mem_powersetCard.1 hA).2⟩
  · intro A hA B hB hab
    exact (remove A hA).symm.trans ((congrArg (· \ E) hab).trans (remove B hB))

/-- A neighbor has at most 2^m choices of original set and at most
binom(2m,m) choices of the newly omitted coordinates. -/
private theorem options_upper (s : Finset (Request X Y)) (D : Finset Y)
    (hD : D ∈ s.biUnion options) :
    (s.bipartiteBelow (fun p D => D ∈ options p) D).card ≤
      2 ^ Fintype.card X * (2 * Fintype.card X).choose (Fintype.card X) := by
  obtain ⟨p, _, hp⟩ := mem_biUnion.1 hD
  obtain ⟨hs, hc⟩ := mem_options.1 hp
  rw [card_sdiff_of_subset hs] at hc
  have he := p.property
  have hsize : D.card ≤ 2 * Fintype.card X := by omega
  let t := (univ : Finset (Finset X)) ×ˢ D.powersetCard (Fintype.card X)
  refine le_trans (b := t.card) ?_ ?_
  · apply card_le_card_of_injOn (fun q : Request X Y => (q.val.1, D \ q.val.2))
    · intro q hq
      have h := mem_options.1 (mem_bipartiteBelow _ |>.1 hq).2
      exact mem_product.2 ⟨mem_univ _, mem_powersetCard.2 ⟨sdiff_subset, h.2⟩⟩
    · intro q hq r hr hqr
      have h₁ := (mem_options.1 (mem_bipartiteBelow _ |>.1 hq).2).1
      have h₂ := (mem_options.1 (mem_bipartiteBelow _ |>.1 hr).2).1
      apply Subtype.ext
      apply Prod.ext
      · have hh := congrArg Prod.fst hqr
        exact hh
      exact (Finset.sdiff_sdiff_eq_self h₁).symm.trans
        ((congrArg (fun z => D \ z.2) hqr).trans (Finset.sdiff_sdiff_eq_self h₂))
  · unfold t
    rw [card_product, card_univ, Fintype.card_finset, card_powersetCard]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ hsize)

/-- An injective code for every request. Its output contains all original
omissions and has at least as many sites as the original domain. -/
theorem exists_code (hk : 5 * Fintype.card X ≤ Fintype.card Y) :
    ∃ code : Request X Y → Finset Y, Function.Injective code ∧
      ∀ p, p.val.2 ⊆ code p ∧ Fintype.card X ≤ (code p).card := by
  classical
  have hall (s : Finset (Request X Y)) : s.card ≤ (s.biUnion options).card := by
    have pos : 0 < 2 ^ Fintype.card X * (2 * Fintype.card X).choose (Fintype.card X) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.choose_pos (by omega))
    apply Nat.le_of_mul_le_mul_right _ pos
    apply card_mul_le_card_mul (fun p D => D ∈ options p) _ (options_upper s)
    intro p hp
    apply (options_lower hk p).trans
    apply card_le_card
    exact fun D hd => (mem_bipartiteAbove _).2 ⟨mem_biUnion.2 ⟨p, hp, hd⟩, hd⟩
  obtain ⟨code, hi, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' options).1 hall
  refine ⟨code, hi, fun p => ?_⟩
  obtain ⟨hs, hc⟩ := mem_options.1 (h p)
  exact ⟨hs, hc.symm.trans_le (card_le_card sdiff_subset)⟩

end TruthMines.Results.CubeJoin
