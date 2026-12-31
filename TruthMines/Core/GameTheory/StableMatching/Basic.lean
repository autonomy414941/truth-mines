/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

set_option autoImplicit false

/-!
# Two-Sided Stable Matching Markets: Basic Definitions and Symmetry

This module introduces the foundational objects of two-sided one-to-one matching theory with
unacceptable partners, following Gale & Shapley (1962) and Roth & Sotomayor (*Two-Sided Matching:
A Study in Game-Theoretic Modeling and Analysis*, Cambridge Econometric Society Monograph 18,
1990, Chapter 2):

- `Market M W`: a two-sided matching market with proposer set `M` and receiver set `W`, where each
  proposer `m : M` holds a strict total preference order (`LinearOrder (Option W)`) over `Option W`
  and each receiver `w : W` holds a strict total preference order (`LinearOrder (Option M)`) over
  `Option M`. In both orders, higher elements are more preferred (`x < y` means `y` is strictly
  preferred to `x`), and `none` represents remaining unmatched.
- `Matching M W`: a partial bijection between `M` and `W` represented symmetrically by
  `toW : M → Option W` and `toM : W → Option M` satisfying `toW m = some w ↔ toM w = some m`.
- `Market.IndividuallyRational`, `Market.Blocks`, `Market.IsStable`: individual rationality,
  blocking pairs, and stability.
- `Market.swap` and `Matching.swap`: role-reversal involution exchanging proposers and receivers
  while preserving individual rationality, blocking pairs, and stability.
- `Market.AllAcceptable` and `isPerfect_of_isStable_of_allAcceptable`: in a complete marriage
  market where `|M| = |W|` and all agents are mutually acceptable, every stable matching is
  perfect.
-/

@[expose] public section

namespace TruthMines.Core.GameTheory.StableMatching

/-- A two-sided one-to-one matching market with possibly unacceptable partners.
For each proposer `m : M`, `prefM m` is a strict total preference order on `Option W`, where
`x < y` means `m` strictly prefers `y` to `x` and `none` denotes remaining unmatched.
Symmetrically, `prefW w` is a strict total preference order on `Option M`. -/
structure Market (M W : Type*) where
  /-- Preference linear order of each proposer over `Option W` (higher is better; `none` is
  unmatched). -/
  prefM : M → LinearOrder (Option W)
  /-- Preference linear order of each receiver over `Option M` (higher is better; `none` is
  unmatched). -/
  prefW : W → LinearOrder (Option M)

/-- A one-to-one partial matching between proposer set `M` and receiver set `W`. -/
structure Matching (M W : Type*) where
  /-- Partner assigned to each proposer (`none` if unmatched). -/
  toW : M → Option W
  /-- Partner assigned to each receiver (`none` if unmatched). -/
  toM : W → Option M
  /-- Consistency of the two partner maps. -/
  match_iff : ∀ m w, toW m = some w ↔ toM w = some m

namespace Matching

variable {M W : Type*}

/-- Two matchings with the same proposer-to-receiver map are equal. -/
@[ext]
theorem ext_toW {μ ν : Matching M W} (h : ∀ m, μ.toW m = ν.toW m) : μ = ν := by
  cases μ with
  | mk toW₁ toM₁ h₁ =>
    cases ν with
    | mk toW₂ toM₂ h₂ =>
      have htoW : toW₁ = toW₂ := funext h
      have htoM : toM₁ = toM₂ := by
        funext w
        cases hw₁ : toM₁ w with
        | none =>
          cases hw₂ : toM₂ w with
          | none => rfl
          | some m =>
            have hm₂ : toW₂ m = some w := (h₂ m w).mpr hw₂
            have hm₁ : toW₁ m = some w := (h m).trans hm₂
            have hcontr : toM₁ w = some m := (h₁ m w).mp hm₁
            simp [hw₁] at hcontr
        | some m =>
          have hm₁ : toW₁ m = some w := (h₁ m w).mpr hw₁
          have hm₂ : toW₂ m = some w := (h m).symm.trans hm₁
          exact ((h₂ m w).mp hm₂).symm
      subst htoW
      subst htoM
      rfl

/-- The empty matching in which every agent is unmatched. -/
def empty : Matching M W where
  toW _ := none
  toM _ := none
  match_iff _ _ := by simp

/-- Role-reversal of a matching, swapping proposers and receivers. -/
def swap (μ : Matching M W) : Matching W M where
  toW := μ.toM
  toM := μ.toW
  match_iff w m := (μ.match_iff m w).symm

@[simp]
theorem swap_toW (μ : Matching M W) (w : W) : μ.swap.toW w = μ.toM w := rfl

@[simp]
theorem swap_toM (μ : Matching M W) (m : M) : μ.swap.toM m = μ.toW m := rfl

@[simp]
theorem swap_swap (μ : Matching M W) : μ.swap.swap = μ := by
  ext m
  rfl

/-- Two matchings with the same receiver-to-proposer map are equal. -/
theorem ext_toM {μ ν : Matching M W} (h : ∀ w, μ.toM w = ν.toM w) : μ = ν := by
  have hswap : μ.swap = ν.swap := ext_toW h
  simpa using congrArg swap hswap

theorem toW_inj (μ : Matching M W) {m₁ m₂ : M} {w : W}
    (h₁ : μ.toW m₁ = some w) (h₂ : μ.toW m₂ = some w) : m₁ = m₂ := by
  have h₁' := (μ.match_iff m₁ w).mp h₁
  have h₂' := (μ.match_iff m₂ w).mp h₂
  exact Option.some.inj (h₁'.symm.trans h₂')

theorem toM_inj (μ : Matching M W) {w₁ w₂ : W} {m : M}
    (h₁ : μ.toM w₁ = some m) (h₂ : μ.toM w₂ = some m) : w₁ = w₂ :=
  μ.swap.toW_inj h₁ h₂

/-- The set of matched proposers under `μ`. -/
def matchedM (μ : Matching M W) : Set M := {m | μ.toW m ≠ none}

/-- The set of matched receivers under `μ`. -/
def matchedW (μ : Matching M W) : Set W := {w | μ.toM w ≠ none}

/-- A matching is perfect if every proposer and every receiver is matched. -/
def IsPerfect (μ : Matching M W) : Prop :=
  (∀ m, μ.toW m ≠ none) ∧ (∀ w, μ.toM w ≠ none)

theorem isPerfect_swap_iff (μ : Matching M W) : μ.swap.IsPerfect ↔ μ.IsPerfect :=
  and_comm

/-- The `Finset` of matched proposers under `μ`. -/
def matchedFinsetM [Fintype M] (μ : Matching M W) : Finset M :=
  Finset.univ.filter (fun m => (μ.toW m).isSome)

/-- The `Finset` of matched receivers under `μ`. -/
def matchedFinsetW [Fintype W] (μ : Matching M W) : Finset W :=
  Finset.univ.filter (fun w => (μ.toM w).isSome)

@[simp]
theorem mem_matchedFinsetM [Fintype M] (μ : Matching M W) (m : M) :
    m ∈ μ.matchedFinsetM ↔ μ.toW m ≠ none := by
  simp [matchedFinsetM, Option.isSome_iff_ne_none]

@[simp]
theorem mem_matchedFinsetW [Fintype W] (μ : Matching M W) (w : W) :
    w ∈ μ.matchedFinsetW ↔ μ.toM w ≠ none := by
  simp [matchedFinsetW, Option.isSome_iff_ne_none]

/-- In any matching between finite sets, the numbers of matched proposers and matched receivers
are equal. -/
theorem card_matchedFinsetM_eq_card_matchedFinsetW [Fintype M] [Fintype W] (μ : Matching M W) :
    μ.matchedFinsetM.card = μ.matchedFinsetW.card := by
  refine Finset.card_bij
    (fun m hm => Option.get (μ.toW m) ((Finset.mem_filter.mp hm).2)) ?_ ?_ ?_
  · intro m hm
    rw [mem_matchedFinsetW]
    have hsome : μ.toW m = some (Option.get (μ.toW m) ((Finset.mem_filter.mp hm).2)) :=
      (Option.some_get _).symm
    rw [(μ.match_iff m _).mp hsome]
    simp
  · intro m₁ hm₁ m₂ hm₂ heq
    have h₁ : μ.toW m₁ = some (Option.get (μ.toW m₁) ((Finset.mem_filter.mp hm₁).2)) :=
      (Option.some_get _).symm
    have h₂ : μ.toW m₂ = some (Option.get (μ.toW m₂) ((Finset.mem_filter.mp hm₂).2)) :=
      (Option.some_get _).symm
    rw [heq] at h₁
    exact μ.toW_inj h₁ h₂
  · intro w hw
    have hw' : μ.toM w ≠ none := (mem_matchedFinsetW μ w).mp hw
    cases hm : μ.toM w with
    | none => exact absurd hm hw'
    | some m =>
      have hmw : μ.toW m = some w := (μ.match_iff m w).mpr hm
      refine ⟨m, (mem_matchedFinsetM μ m).mpr (by simp [hmw]), ?_⟩
      simp [hmw]

end Matching

namespace Market

variable {M W : Type*}

/-- Role-reversal of a market, swapping proposers and receivers. -/
def swap (P : Market M W) : Market W M where
  prefM := P.prefW
  prefW := P.prefM

@[simp]
theorem swap_swap (P : Market M W) : P.swap.swap = P := by
  cases P
  rfl

/-- Weak preference relation of proposer `m` (`P.leM m x y` means `m` weakly prefers `y` to `x`). -/
def leM (P : Market M W) (m : M) (x y : Option W) : Prop :=
  (P.prefM m).le x y

/-- Strict preference relation of proposer `m` (`P.ltM m x y` means `m` strictly prefers `y`
to `x`). -/
def ltM (P : Market M W) (m : M) (x y : Option W) : Prop :=
  (P.prefM m).lt x y

/-- Weak preference relation of receiver `w` (`P.leW w x y` means `w` weakly prefers `y` to `x`). -/
def leW (P : Market M W) (w : W) (x y : Option M) : Prop :=
  (P.prefW w).le x y

/-- Strict preference relation of receiver `w` (`P.ltW w x y` means `w` strictly prefers `y`
to `x`). -/
def ltW (P : Market M W) (w : W) (x y : Option M) : Prop :=
  (P.prefW w).lt x y

theorem leM_refl (P : Market M W) (m : M) (x : Option W) : P.leM m x x :=
  (P.prefM m).le_refl x

theorem leM_trans (P : Market M W) (m : M) {x y z : Option W}
    (hxy : P.leM m x y) (hyz : P.leM m y z) : P.leM m x z :=
  (P.prefM m).le_trans x y z hxy hyz

theorem leM_antisymm (P : Market M W) (m : M) {x y : Option W}
    (hxy : P.leM m x y) (hyx : P.leM m y x) : x = y :=
  (P.prefM m).le_antisymm x y hxy hyx

theorem leM_total (P : Market M W) (m : M) (x y : Option W) :
    P.leM m x y ∨ P.leM m y x :=
  (P.prefM m).le_total x y

theorem ltM_iff_leM_not_leM (P : Market M W) (m : M) {x y : Option W} :
    P.ltM m x y ↔ P.leM m x y ∧ ¬ P.leM m y x :=
  (P.prefM m).lt_iff_le_not_ge x y

theorem ltM_iff_leM_ne (P : Market M W) (m : M) {x y : Option W} :
    P.ltM m x y ↔ P.leM m x y ∧ x ≠ y := by
  let _ := P.prefM m
  exact lt_iff_le_and_ne

theorem not_ltM_iff_leM (P : Market M W) (m : M) {x y : Option W} :
    ¬ P.ltM m x y ↔ P.leM m y x := by
  let _ := P.prefM m
  exact not_lt

theorem ltM_of_leM_of_ltM (P : Market M W) (m : M) {x y z : Option W}
    (hxy : P.leM m x y) (hyz : P.ltM m y z) : P.ltM m x z := by
  let _ := P.prefM m
  exact lt_of_le_of_lt hxy hyz

theorem ltM_of_ltM_of_leM (P : Market M W) (m : M) {x y z : Option W}
    (hxy : P.ltM m x y) (hyz : P.leM m y z) : P.ltM m x z := by
  let _ := P.prefM m
  exact lt_of_lt_of_le hxy hyz

theorem leW_refl (P : Market M W) (w : W) (x : Option M) : P.leW w x x :=
  P.swap.leM_refl w x

theorem leW_trans (P : Market M W) (w : W) {x y z : Option M}
    (hxy : P.leW w x y) (hyz : P.leW w y z) : P.leW w x z :=
  P.swap.leM_trans w hxy hyz

theorem leW_antisymm (P : Market M W) (w : W) {x y : Option M}
    (hxy : P.leW w x y) (hyx : P.leW w y x) : x = y :=
  P.swap.leM_antisymm w hxy hyx

theorem leW_total (P : Market M W) (w : W) (x y : Option M) :
    P.leW w x y ∨ P.leW w y x :=
  P.swap.leM_total w x y

theorem ltW_iff_leW_ne (P : Market M W) (w : W) {x y : Option M} :
    P.ltW w x y ↔ P.leW w x y ∧ x ≠ y :=
  P.swap.ltM_iff_leM_ne w

theorem not_ltW_iff_leW (P : Market M W) (w : W) {x y : Option M} :
    ¬ P.ltW w x y ↔ P.leW w y x :=
  P.swap.not_ltM_iff_leM w

theorem ltW_of_leW_of_ltW (P : Market M W) (w : W) {x y z : Option M}
    (hxy : P.leW w x y) (hyz : P.ltW w y z) : P.ltW w x z :=
  P.swap.ltM_of_leM_of_ltM w hxy hyz

theorem ltW_of_ltW_of_leW (P : Market M W) (w : W) {x y z : Option M}
    (hxy : P.ltW w x y) (hyz : P.leW w y z) : P.ltW w x z :=
  P.swap.ltM_of_ltM_of_leM w hxy hyz

/-- Receiver `w` is acceptable to proposer `m` if `m` prefers `some w` to remaining unmatched. -/
def AcceptableM (P : Market M W) (m : M) (w : W) : Prop :=
  P.ltM m none (some w)

/-- Proposer `m` is acceptable to receiver `w` if `w` prefers `some m` to remaining unmatched. -/
def AcceptableW (P : Market M W) (w : W) (m : M) : Prop :=
  P.ltW w none (some m)

/-- Agents `m` and `w` are mutually acceptable. -/
def MutuallyAcceptable (P : Market M W) (m : M) (w : W) : Prop :=
  P.AcceptableM m w ∧ P.AcceptableW w m

/-- Complete marriage market condition: every proposer and every receiver are mutually
acceptable. -/
def AllAcceptable (P : Market M W) : Prop :=
  ∀ m w, P.MutuallyAcceptable m w

/-- A matching is individually rational if no agent strictly prefers remaining unmatched to
their assigned partner. -/
def IndividuallyRational (P : Market M W) (μ : Matching M W) : Prop :=
  (∀ m, P.leM m none (μ.toW m)) ∧ (∀ w, P.leW w none (μ.toM w))

/-- Pair `(m, w)` blocks matching `μ` if both `m` and `w` strictly prefer each other to their
assigned outcomes under `μ`. -/
def Blocks (P : Market M W) (μ : Matching M W) (m : M) (w : W) : Prop :=
  P.ltM m (μ.toW m) (some w) ∧ P.ltW w (μ.toM w) (some m)

/-- A matching is stable if it is individually rational and admits no blocking pair. -/
def IsStable (P : Market M W) (μ : Matching M W) : Prop :=
  P.IndividuallyRational μ ∧ ∀ m w, ¬ P.Blocks μ m w

/-- Proposer-side weak dominance between matchings (`P.LeM μ ν` means every proposer weakly
prefers `ν` to `μ`). -/
def LeM (P : Market M W) (μ ν : Matching M W) : Prop :=
  ∀ m, P.leM m (μ.toW m) (ν.toW m)

/-- Receiver-side weak dominance between matchings (`P.LeW μ ν` means every receiver weakly
prefers `ν` to `μ`). -/
def LeW (P : Market M W) (μ ν : Matching M W) : Prop :=
  ∀ w, P.leW w (μ.toM w) (ν.toM w)

theorem individuallyRational_swap_iff (P : Market M W) (μ : Matching M W) :
    P.swap.IndividuallyRational μ.swap ↔ P.IndividuallyRational μ :=
  and_comm

theorem blocks_swap_iff (P : Market M W) (μ : Matching M W) (m : M) (w : W) :
    P.swap.Blocks μ.swap w m ↔ P.Blocks μ m w :=
  and_comm

theorem isStable_swap_iff (P : Market M W) (μ : Matching M W) :
    P.swap.IsStable μ.swap ↔ P.IsStable μ := by
  constructor
  · rintro ⟨hir, hnb⟩
    exact ⟨(individuallyRational_swap_iff P μ).mp hir,
      fun m w hb => hnb w m ((blocks_swap_iff P μ m w).mpr hb)⟩
  · rintro ⟨hir, hnb⟩
    exact ⟨(individuallyRational_swap_iff P μ).mpr hir,
      fun w m hb => hnb m w ((blocks_swap_iff P μ m w).mp hb)⟩

theorem leM_swap_iff (P : Market M W) (μ ν : Matching M W) :
    P.swap.LeM μ.swap ν.swap ↔ P.LeW μ ν :=
  Iff.rfl

theorem leW_swap_iff (P : Market M W) (μ ν : Matching M W) :
    P.swap.LeW μ.swap ν.swap ↔ P.LeM μ ν :=
  Iff.rfl

/-- Opposition of interests: if `ν` is stable and every proposer weakly prefers matching `μ`
to `ν`, then every receiver weakly prefers `ν` to `μ`. -/
theorem leW_of_leM_of_isStable (P : Market M W) {μ ν : Matching M W}
    (hν : P.IsStable ν) (h : P.LeM ν μ) : P.LeW μ ν := by
  intro w
  rw [← P.not_ltW_iff_leW w]
  intro hlt
  cases hμw : μ.toM w with
  | none =>
    rw [hμw] at hlt
    have hir : P.leW w none (ν.toM w) := hν.1.2 w
    exact (P.not_ltW_iff_leW w).mpr hir hlt
  | some m =>
    rw [hμw] at hlt
    have hμm : μ.toW m = some w := (μ.match_iff m w).mpr hμw
    have hle : P.leM m (ν.toW m) (some w) := by
      simpa [hμm] using h m
    have hne : ν.toW m ≠ some w := by
      intro heq
      have hνw : ν.toM w = some m := (ν.match_iff m w).mp heq
      rw [hνw] at hlt
      exact ((P.ltW_iff_leW_ne w).mp hlt).2 rfl
    have hltM : P.ltM m (ν.toW m) (some w) := (P.ltM_iff_leM_ne m).mpr ⟨hle, hne⟩
    exact hν.2 m w ⟨hltM, hlt⟩

/-- Full opposition of interests between stable matchings (Knuth 1976; Roth & Sotomayor 1990,
Theorem 2.13): for stable matchings `μ` and `ν`, every proposer weakly prefers `ν` to `μ`
if and only if every receiver weakly prefers `μ` to `ν`. -/
theorem leM_iff_leW_of_isStable (P : Market M W) {μ ν : Matching M W}
    (hμ : P.IsStable μ) (hν : P.IsStable ν) : P.LeM μ ν ↔ P.LeW ν μ := by
  constructor
  · exact fun h => P.leW_of_leM_of_isStable hμ h
  · intro h
    have hν' : P.swap.IsStable ν.swap := (P.isStable_swap_iff ν).mpr hν
    exact (P.leW_swap_iff μ ν).mp (P.swap.leW_of_leM_of_isStable hν' h)

/-- In a market where all pairs are mutually acceptable, no stable matching leaves both a
proposer and a receiver unmatched. -/
theorem forall_matchedM_or_forall_matchedW_of_isStable_of_allAcceptable
    (P : Market M W) (hall : P.AllAcceptable) {μ : Matching M W} (hμ : P.IsStable μ) :
    (∀ m, μ.toW m ≠ none) ∨ (∀ w, μ.toM w ≠ none) := by
  by_contra h
  push Not at h
  rcases h with ⟨⟨m, hm⟩, ⟨w, hw⟩⟩
  have ⟨haccM, haccW⟩ := hall m w
  apply hμ.2 m w
  refine ⟨?_, ?_⟩
  · rw [hm]
    exact haccM
  · rw [hw]
    exact haccW

/-- In a complete marriage market with equal numbers of proposers and receivers and all pairs
mutually acceptable, every stable matching is perfect. -/
theorem isPerfect_of_isStable_of_allAcceptable [Fintype M] [Fintype W]
    (P : Market M W) (hcard : Fintype.card M = Fintype.card W) (hall : P.AllAcceptable)
    {μ : Matching M W} (hμ : P.IsStable μ) : μ.IsPerfect := by
  rcases P.forall_matchedM_or_forall_matchedW_of_isStable_of_allAcceptable hall hμ with hm | hw
  · refine ⟨hm, ?_⟩
    have hM : μ.matchedFinsetM = Finset.univ := by
      ext m
      simp [hm m]
    have hWcard : μ.matchedFinsetW.card = Fintype.card W := by
      rw [← μ.card_matchedFinsetM_eq_card_matchedFinsetW, hM, Finset.card_univ, hcard]
    have hW : μ.matchedFinsetW = Finset.univ :=
      Finset.eq_univ_of_card _ hWcard
    intro w
    have : w ∈ μ.matchedFinsetW := by simp [hW]
    exact (μ.mem_matchedFinsetW w).mp this
  · refine ⟨?_, hw⟩
    have hW : μ.matchedFinsetW = Finset.univ := by
      ext w
      simp [hw w]
    have hMcard : μ.matchedFinsetM.card = Fintype.card M := by
      rw [μ.card_matchedFinsetM_eq_card_matchedFinsetW, hW, Finset.card_univ, hcard]
    have hM : μ.matchedFinsetM = Finset.univ :=
      Finset.eq_univ_of_card _ hMcard
    intro m
    have : m ∈ μ.matchedFinsetM := by simp [hM]
    exact (μ.mem_matchedFinsetM m).mp this

end Market

end TruthMines.Core.GameTheory.StableMatching
