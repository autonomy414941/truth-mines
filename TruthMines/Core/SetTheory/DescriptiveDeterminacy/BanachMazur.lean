/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UniformSpace.CompleteSeparated
public import TruthMines.Core.SetTheory.DescriptiveDeterminacy.InfiniteGames
import Mathlib.Order.Zorn
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# The Banach–Mazur Game, Oxtoby's Theorems, Baire Spaces, and Determinacy of Baire-Measurable Sets

This module formalizes the **Banach–Mazur game** directly on Mathlib's `TopologicalSpace`,
`IsMeagre`, `residual`, `BaireSpace`, `BaireMeasurableSet`, and `CompleteSpace` (Oxtoby 1957;
Oxtoby, *Measure and Category*, Chapter 6; Kechris, *Classical Descriptive Set Theory*, GTM 156,
§8.H, Theorems 8.11 & 8.33):

- `BMOpen`, `IsBMChain`, `BMStrategyI`, `BMStrategyII`, `bmPlay`, `bmInter`: the Banach–Mazur
  game on an arbitrary topological space `X`, in which Players I and II alternate playing nested
  nonempty open sets `U₀ ⊇ V₀ ⊇ U₁ ⊇ V₁ ⊇ ⋯`.
- `IsBMWinningI`, `IsBMWinningII`, `HasBMWinningI`, `HasBMWinningII`, `IsBMDetermined`,
  `not_both_bmWinning`: winning strategies for `⋂ n, V n ⊆ A` (Player II) vs.
  `∃ x ∈ ⋂ n, V n, x ∉ A` (Player I).
- `hasBMWinningII_iff_mem_residual`, `hasBMWinningII_iff_isMeagre_compl`: **Oxtoby's Player-II
  Theorem** on *all* topological spaces (no metrizability, countability, or Baire hypothesis),
  proved via Zorn's Lemma maximal pairwise-disjoint families of open responses.
- `HasBMWinningI_Empty`, `hasBMWinningI_empty_iff_exists_isMeagre`,
  `baireSpace_iff_not_hasBMWinningI_empty`: **Banach–Mazur Characterization of Baire Spaces**
  (Oxtoby 1957, Theorem 1; Kechris, Theorem 8.11): `BaireSpace X ↔ ¬ HasBMWinningI_Empty X`.
- `hasBMWinningI_iff_exists_isMeagre_inter`: **Player-I Characterization** on complete metric
  spaces (Kechris, Theorem 8.33(i)): Player I has a winning strategy for `∃ x ∈ ⋂ n, V n, x ∉ A`
  iff there is a nonempty open set `U` with `IsMeagre (U ∩ A)`.
- `isBMDetermined_of_baireMeasurableSet`, `isBMDetermined_of_measurableSet`: every
  `BaireMeasurableSet` (and hence every Borel set) on a complete metric space is determined in the
  Banach–Mazur game.
-/

@[expose] public section

set_option autoImplicit false

open scoped Topology

namespace TruthMines.Core.SetTheory.DescriptiveDeterminacy

section BMGameDefinitions

variable {X : Type*} [TopologicalSpace X]

/-- A legal move in the Banach–Mazur game on `X`: a nonempty open subset of `X`. -/
@[ext]
structure BMOpen (X : Type*) [TopologicalSpace X] where
  carrier : Set X
  isOpen : IsOpen carrier
  nonempty : carrier.Nonempty

/-- A finite list of nonempty open sets is a legal Banach–Mazur position if each move is contained
in the previous move. -/
def IsBMChain (s : List (BMOpen X)) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < s.length), (s[i + 1]).carrier ⊆ (s[i]).carrier

theorem isBMChain_nil : IsBMChain ([] : List (BMOpen X)) := by
  intro i hi
  simp at hi

theorem isBMChain_singleton (U : BMOpen X) : IsBMChain [U] := by
  intro i hi
  simp at hi

theorem isBMChain_append_singleton {s : List (BMOpen X)} {W : BMOpen X}
    (hs : IsBMChain s) (hlast : ∀ hne : s ≠ [], W.carrier ⊆ (s.getLast hne).carrier) :
    IsBMChain (s ++ [W]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i + 1 < s.length
  · rw [List.getElem_append_left hlt, List.getElem_append_left (Nat.lt_of_succ_lt hlt)]
    exact hs i hlt
  · have heq : i + 1 = s.length := by omega
    have hne : s ≠ [] := by
      intro hempty
      simp [hempty] at heq
    have hi_lt : i < s.length := by omega
    rw [List.getElem_append_left hi_lt]
    rw [List.getElem_append_right (by omega)]
    have hidx : i + 1 - s.length = 0 := by omega
    simp only [hidx, List.getElem_cons_zero]
    have hget : s[i] = s.getLast hne := by
      rw [List.getLast_eq_getElem]
      congr 1
      omega
    rw [hget]
    exact hlast hne

theorem isBMChain_take {s : List (BMOpen X)} (hs : IsBMChain s) (k : ℕ) :
    IsBMChain (s.take k) := by
  intro i hi
  have hlen : i + 1 < s.length := by
    simp only [List.length_take] at hi
    omega
  rw [List.getElem_take, List.getElem_take]
  exact hs i hlen

theorem isBMChain_antitone {s : List (BMOpen X)} (hs : IsBMChain s)
    {i j : ℕ} (hij : i ≤ j) (hj : j < s.length) :
    (s[j]).carrier ⊆ (s[i]).carrier := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0
    exact Set.Subset.rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact Set.Subset.rfl
    · exact (hs j hj).trans (ih (Nat.lt_succ_iff.mp hlt) (Nat.lt_of_succ_lt hj))

/-- A legal strategy for Player I in the Banach–Mazur game on `X`. -/
structure BMStrategyI (X : Type*) [TopologicalSpace X] where
  move : (s : List (BMOpen X)) → IsBMChain s → Even s.length → BMOpen X
  subset_last : ∀ (s : List (BMOpen X)) (hc : IsBMChain s) (he : Even s.length)
    (hne : s ≠ []), (move s hc he).carrier ⊆ (s.getLast hne).carrier

/-- A legal strategy for Player II in the Banach–Mazur game on `X`. -/
structure BMStrategyII (X : Type*) [TopologicalSpace X] where
  move : (s : List (BMOpen X)) → IsBMChain s → Odd s.length → BMOpen X
  subset_last : ∀ (s : List (BMOpen X)) (hc : IsBMChain s) (ho : Odd s.length),
    (move s hc ho).carrier ⊆ (s.getLast (by intro h; simp [h] at ho)).carrier

/-- Length-`n` prefix of the Banach–Mazur play generated by `σ` against `τ`. -/
noncomputable def bmPlayPrefix (σ : BMStrategyI X) (τ : BMStrategyII X) :
    (n : ℕ) → { s : List (BMOpen X) // s.length = n ∧ IsBMChain s }
  | 0 => ⟨[], rfl, isBMChain_nil⟩
  | n + 1 =>
    let prev := bmPlayPrefix σ τ n
    if h : Even n then
      let W := σ.move prev.1 prev.2.2 (prev.2.1.symm ▸ h)
      ⟨prev.1 ++ [W], by simp [prev.2.1],
        isBMChain_append_singleton prev.2.2 (fun hne => σ.subset_last _ _ _ hne)⟩
    else
      let ho : Odd n := Nat.not_even_iff_odd.mp h
      let W := τ.move prev.1 prev.2.2 (prev.2.1.symm ▸ ho)
      ⟨prev.1 ++ [W], by simp [prev.2.1],
        isBMChain_append_singleton prev.2.2 (fun _ => τ.subset_last _ _ _)⟩

/-- The infinite sequence of nonempty open moves `U₀ ⊇ V₀ ⊇ U₁ ⊇ V₁ ⊇ ⋯` produced by `σ`
against `τ`. -/
noncomputable def bmPlay (σ : BMStrategyI X) (τ : BMStrategyII X) (n : ℕ) : BMOpen X :=
  let prev := bmPlayPrefix σ τ n
  if h : Even n then
    σ.move prev.1 prev.2.2 (prev.2.1.symm ▸ h)
  else
    τ.move prev.1 prev.2.2 (prev.2.1.symm ▸ Nat.not_even_iff_odd.mp h)

theorem bmPlayPrefix_succ_val (σ : BMStrategyI X) (τ : BMStrategyII X) (n : ℕ) :
    (bmPlayPrefix σ τ (n + 1)).1 = (bmPlayPrefix σ τ n).1 ++ [bmPlay σ τ n] := by
  by_cases h : Even n
  · simp [bmPlayPrefix, bmPlay, h]
  · simp [bmPlayPrefix, bmPlay, h]

theorem bmPlayPrefix_eq_prefixOf (σ : BMStrategyI X) (τ : BMStrategyII X) (n : ℕ) :
    (bmPlayPrefix σ τ n).1 = prefixOf (bmPlay σ τ) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bmPlayPrefix_succ_val, ih, prefixOf_succ]

theorem bmPlay_prefix_isBMChain (σ : BMStrategyI X) (τ : BMStrategyII X) (n : ℕ) :
    IsBMChain (prefixOf (bmPlay σ τ) n) := by
  rw [← bmPlayPrefix_eq_prefixOf]
  exact (bmPlayPrefix σ τ n).2.2

theorem bmPlay_even (σ : BMStrategyI X) (τ : BMStrategyII X) {n : ℕ} (hn : Even n) :
    bmPlay σ τ n = σ.move (prefixOf (bmPlay σ τ) n)
      (bmPlay_prefix_isBMChain σ τ n) (by simpa using hn) := by
  unfold bmPlay
  rw [dite_eq_left hn]
  have heq : (bmPlayPrefix σ τ n).1 = prefixOf (bmPlay σ τ) n := bmPlayPrefix_eq_prefixOf σ τ n
  have hcongr : ∀ (s₁ s₂ : List (BMOpen X)) (hc1 : IsBMChain s₁) (hc2 : IsBMChain s₂)
      (he1 : Even s₁.length) (he2 : Even s₂.length), s₁ = s₂ →
      σ.move s₁ hc1 he1 = σ.move s₂ hc2 he2 := by
    rintro s _ hc1 hc2 he1 he2 rfl
    rfl
  exact hcongr _ _ _ _ _ _ heq

theorem bmPlay_odd (σ : BMStrategyI X) (τ : BMStrategyII X) {n : ℕ} (hn : Odd n) :
    bmPlay σ τ n = τ.move (prefixOf (bmPlay σ τ) n)
      (bmPlay_prefix_isBMChain σ τ n) (by simpa using hn) := by
  unfold bmPlay
  rw [dite_eq_right (Nat.not_even_iff_odd.mpr hn)]
  have heq : (bmPlayPrefix σ τ n).1 = prefixOf (bmPlay σ τ) n := bmPlayPrefix_eq_prefixOf σ τ n
  have hcongr : ∀ (s₁ s₂ : List (BMOpen X)) (hc1 : IsBMChain s₁) (hc2 : IsBMChain s₂)
      (ho1 : Odd s₁.length) (ho2 : Odd s₂.length), s₁ = s₂ →
      τ.move s₁ hc1 ho1 = τ.move s₂ hc2 ho2 := by
    rintro s _ hc1 hc2 ho1 ho2 rfl
    rfl
  exact hcongr _ _ _ _ _ _ heq

theorem bmPlay_antitone (σ : BMStrategyI X) (τ : BMStrategyII X) :
    Antitone (fun n : ℕ => (bmPlay σ τ n).carrier) := by
  intro i j hij
  have hc := bmPlay_prefix_isBMChain σ τ (j + 1)
  have hj : j < (prefixOf (bmPlay σ τ) (j + 1)).length := by simp
  have hsub := isBMChain_antitone hc hij hj
  simpa [prefixOf_getElem] using hsub

/-- The intersection `⋂ n, f n` of an infinite sequence of Banach–Mazur moves. -/
def bmInter (f : ℕ → BMOpen X) : Set X :=
  ⋂ n : ℕ, (f n).carrier

theorem bmInter_eq_iInter_odd (σ : BMStrategyI X) (τ : BMStrategyII X) :
    bmInter (bmPlay σ τ) = ⋂ n : ℕ, (bmPlay σ τ (2 * n + 1)).carrier := by
  ext x
  simp only [bmInter, Set.mem_iInter]
  constructor
  · intro h n
    exact h (2 * n + 1)
  · intro h k
    exact bmPlay_antitone σ τ (show k ≤ 2 * k + 1 by omega) (h k)

theorem bmInter_eq_iInter_even (σ : BMStrategyI X) (τ : BMStrategyII X) :
    bmInter (bmPlay σ τ) = ⋂ n : ℕ, (bmPlay σ τ (2 * n)).carrier := by
  ext x
  simp only [bmInter, Set.mem_iInter]
  constructor
  · intro h n
    exact h (2 * n)
  · intro h k
    exact bmPlay_antitone σ τ (show k ≤ 2 * k by omega) (h k)

/-- An infinite antitone sequence of nonempty open moves is consistent with Player I's strategy
`σ` if every even move agrees with `σ`. -/
def BMConsistentI (σ : BMStrategyI X) (f : ℕ → BMOpen X) : Prop :=
  Antitone (fun n => (f n).carrier) ∧
    ∀ (n : ℕ) (hc : IsBMChain (prefixOf f n)) (hn : Even n),
      f n = σ.move (prefixOf f n) hc (by simpa using hn)

/-- An infinite antitone sequence of nonempty open moves is consistent with Player II's strategy
`τ` if every odd move agrees with `τ`. -/
def BMConsistentII (τ : BMStrategyII X) (f : ℕ → BMOpen X) : Prop :=
  Antitone (fun n => (f n).carrier) ∧
    ∀ (n : ℕ) (hc : IsBMChain (prefixOf f n)) (hn : Odd n),
      f n = τ.move (prefixOf f n) hc (by simpa using hn)

theorem isBMChain_prefixOf_of_antitone {f : ℕ → BMOpen X}
    (hf : Antitone (fun n => (f n).carrier)) (n : ℕ) : IsBMChain (prefixOf f n) := by
  intro i hi
  rw [prefixOf_getElem, prefixOf_getElem]
  exact hf (Nat.le_succ i)

theorem bmPlay_eq_of_consistent {σ : BMStrategyI X} {τ : BMStrategyII X} {f : ℕ → BMOpen X}
    (hI : BMConsistentI σ f) (hII : BMConsistentII τ f) : bmPlay σ τ = f := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hpref : prefixOf (bmPlay σ τ) n = prefixOf f n :=
      (prefixOf_eq_iff _ _ n).mpr (fun i hi => ih i hi)
    by_cases hn : Even n
    · rw [bmPlay_even σ τ hn, hI.2 n (isBMChain_prefixOf_of_antitone hI.1 n) hn]
      have hcongr : ∀ (s₁ s₂ : List (BMOpen X)) (hc1 : IsBMChain s₁) (hc2 : IsBMChain s₂)
          (he1 : Even s₁.length) (he2 : Even s₂.length), s₁ = s₂ →
          σ.move s₁ hc1 he1 = σ.move s₂ hc2 he2 := by
        rintro s _ hc1 hc2 he1 he2 rfl
        rfl
      exact hcongr _ _ _ _ _ _ hpref
    · have ho : Odd n := Nat.not_even_iff_odd.mp hn
      rw [bmPlay_odd σ τ ho, hII.2 n (isBMChain_prefixOf_of_antitone hII.1 n) ho]
      have hcongr : ∀ (s₁ s₂ : List (BMOpen X)) (hc1 : IsBMChain s₁) (hc2 : IsBMChain s₂)
          (ho1 : Odd s₁.length) (ho2 : Odd s₂.length), s₁ = s₂ →
          τ.move s₁ hc1 ho1 = τ.move s₂ hc2 ho2 := by
        rintro s _ hc1 hc2 ho1 ho2 rfl
        rfl
      exact hcongr _ _ _ _ _ _ hpref

theorem exists_bmPlay_eq_of_consistentII {τ : BMStrategyII X} {f : ℕ → BMOpen X}
    (hf : BMConsistentII τ f) : ∃ σ : BMStrategyI X, bmPlay σ τ = f := by
  classical
  let σ : BMStrategyI X :=
    { move := fun s _ _ =>
        if s = prefixOf f s.length then f s.length
        else
          match s with
          | [] => f 0
          | a :: t => (a :: t).getLast (List.cons_ne_nil a t)
      subset_last := fun s _ _ hne => by
        split_ifs with heq
        · cases hs : s.length with
          | zero => exact False.elim (hne (List.eq_nil_of_length_eq_zero hs))
          | succ m =>
            have hlast : s.getLast hne = f m := by
              rw [List.getLast_eq_getElem]
              have hidx : s.length - 1 = m := by omega
              have hget := congrArg (fun l : List (BMOpen X) => l[m]?) heq
              have h1 : s[m]? = some (s[s.length - 1]'(by omega)) := by
                simp [List.getElem?_eq_getElem (show m < s.length by omega), hidx]
              have h2 : (prefixOf f s.length)[m]? = some (f m) := by
                rw [List.getElem?_eq_getElem (by simp; omega), prefixOf_getElem]
              rw [h1, h2] at hget
              exact Option.some.inj hget
            rw [hlast]
            exact hf.1 (Nat.le_succ m)
        · cases s with
          | nil => exact False.elim (hne rfl)
          | cons a t => exact Set.Subset.rfl }
  refine ⟨σ, bmPlay_eq_of_consistent ⟨hf.1, fun n hc hn => ?_⟩ hf⟩
  simp [σ]

theorem exists_bmPlay_eq_of_consistentI {σ : BMStrategyI X} {f : ℕ → BMOpen X}
    (hf : BMConsistentI σ f) : ∃ τ : BMStrategyII X, bmPlay σ τ = f := by
  classical
  let τ : BMStrategyII X :=
    { move := fun s _ ho =>
        if s = prefixOf f s.length then f s.length
        else s.getLast (by intro h; simp [h] at ho)
      subset_last := fun s _ ho => by
        have hne : s ≠ [] := by intro h; simp [h] at ho
        split_ifs with heq
        · cases hs : s.length with
          | zero => exact False.elim (hne (List.eq_nil_of_length_eq_zero hs))
          | succ m =>
            have hlast : s.getLast hne = f m := by
              rw [List.getLast_eq_getElem]
              have hidx : s.length - 1 = m := by omega
              have hget := congrArg (fun l : List (BMOpen X) => l[m]?) heq
              have h1 : s[m]? = some (s[s.length - 1]'(by omega)) := by
                simp [List.getElem?_eq_getElem (show m < s.length by omega), hidx]
              have h2 : (prefixOf f s.length)[m]? = some (f m) := by
                rw [List.getElem?_eq_getElem (by simp; omega), prefixOf_getElem]
              rw [h1, h2] at hget
              exact Option.some.inj hget
            rw [hlast]
            exact hf.1 (Nat.le_succ m)
        · exact Set.Subset.rfl }
  refine ⟨τ, bmPlay_eq_of_consistent hf ⟨hf.1, fun n hc hn => ?_⟩⟩
  simp [τ]

/-- Player II wins the Banach–Mazur game for `A` with strategy `τ` if `⋂ n, V n ⊆ A` against every
strategy `σ` of Player I. -/
def IsBMWinningII (A : Set X) (τ : BMStrategyII X) : Prop :=
  ∀ σ : BMStrategyI X, bmInter (bmPlay σ τ) ⊆ A

/-- Player I wins the Banach–Mazur game for `A` with strategy `σ` if `¬ (⋂ n, V n ⊆ A)` (i.e.,
`∃ x ∈ ⋂ n, V n, x ∉ A`) against every strategy `τ` of Player II. -/
def IsBMWinningI (A : Set X) (σ : BMStrategyI X) : Prop :=
  ∀ τ : BMStrategyII X, ¬ (bmInter (bmPlay σ τ) ⊆ A)

/-- Player I has a winning strategy in the Banach–Mazur game for `A`. -/
def HasBMWinningI (A : Set X) : Prop :=
  ∃ σ : BMStrategyI X, IsBMWinningI A σ

/-- Player II has a winning strategy in the Banach–Mazur game for `A`. -/
def HasBMWinningII (A : Set X) : Prop :=
  ∃ τ : BMStrategyII X, IsBMWinningII A τ

/-- `A` is determined in the Banach–Mazur game on `X`. -/
def IsBMDetermined (A : Set X) : Prop :=
  HasBMWinningI A ∨ HasBMWinningII A

theorem isBMWinningI_iff_exists_not_mem (A : Set X) (σ : BMStrategyI X) :
    IsBMWinningI A σ ↔ ∀ τ : BMStrategyII X, ∃ x ∈ bmInter (bmPlay σ τ), x ∉ A := by
  simp [IsBMWinningI, Set.not_subset]

theorem not_both_bmWinning (A : Set X) :
    ¬ (HasBMWinningI A ∧ HasBMWinningII A) := by
  rintro ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩
  exact hσ τ (hτ σ)

/-- Player I wins the empty-intersection Banach–Mazur game with strategy `σ` if `⋂ n, V n = ∅`
against every strategy `τ` of Player II. -/
def IsBMWinningI_Empty (σ : BMStrategyI X) : Prop :=
  ∀ τ : BMStrategyII X, bmInter (bmPlay σ τ) = ∅

/-- Player I has a winning strategy forcing an empty intersection `⋂ n, V n = ∅`. -/
def HasBMWinningI_Empty (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ σ : BMStrategyI X, IsBMWinningI_Empty σ

end BMGameDefinitions

section ZornHelper

variable {X : Type*} [TopologicalSpace X]

/-- **Zorn's Lemma Maximal Disjoint Response Family**: given an open set `W`, a locally refining
predicate `P` on nonempty open subsets of `W`, and a shrinking response map `resp`, there exists a
collection `𝒞` of `P`-valid moves whose responses are pairwise disjoint and whose union is dense
in `W`. -/
theorem exists_maximal_disjoint_responses {W : Set X} (hW : IsOpen W)
    {P : BMOpen X → Prop}
    (href : ∀ O : BMOpen X, O.carrier ⊆ W → ∃ U : BMOpen X, U.carrier ⊆ O.carrier ∧ P U)
    (resp : (U : BMOpen X) → P U → BMOpen X)
    (hsub : ∀ (U : BMOpen X) (hU : P U), (resp U hU).carrier ⊆ U.carrier) :
    ∃ 𝒞 : Set { U : BMOpen X // P U },
      (∀ u₁ ∈ 𝒞, ∀ u₂ ∈ 𝒞, u₁ ≠ u₂ →
        Disjoint (resp u₁.1 u₁.2).carrier (resp u₂.1 u₂.2).carrier) ∧
      W ⊆ closure (⋃ u ∈ 𝒞, (resp u.1 u.2).carrier) := by
  let S : Set (Set { U : BMOpen X // P U }) :=
    { 𝒞 | ∀ u₁ ∈ 𝒞, ∀ u₂ ∈ 𝒞, u₁ ≠ u₂ →
        Disjoint (resp u₁.1 u₁.2).carrier (resp u₂.1 u₂.2).carrier }
  have hzorn : ∃ 𝒞, Maximal (· ∈ S) 𝒞 := by
    apply zorn_subset S
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro u₁ ⟨𝒞₁, h𝒞₁, hu₁⟩ u₂ ⟨𝒞₂, h𝒞₂, hu₂⟩ hne
    rcases hchain.total h𝒞₁ h𝒞₂ with h12 | h21
    · exact hc h𝒞₂ u₁ (h12 hu₁) u₂ hu₂ hne
    · exact hc h𝒞₁ u₁ hu₁ u₂ (h21 hu₂) hne
  obtain ⟨𝒞, h𝒞_mem, h𝒞_max⟩ := hzorn
  refine ⟨𝒞, h𝒞_mem, fun x hxW => ?_⟩
  rw [mem_closure_iff]
  intro G hG hxG
  by_contra hdisj
  have hdisj' : ∀ u ∈ 𝒞, Disjoint (G ∩ W) (resp u.1 u.2).carrier := by
    intro u hu
    rw [Set.disjoint_left]
    intro y hyGW hyR
    exact hdisj ⟨y, hyGW.1, Set.mem_biUnion hu hyR⟩
  let O : BMOpen X := ⟨G ∩ W, hG.inter hW, ⟨x, hxG, hxW⟩⟩
  obtain ⟨U, hUO, hPU⟩ := href O Set.inter_subset_right
  let u₀ : { U : BMOpen X // P U } := ⟨U, hPU⟩
  have hRsubO : (resp U hPU).carrier ⊆ G ∩ W := (hsub U hPU).trans hUO
  have hdisj0 : ∀ u ∈ 𝒞, Disjoint (resp u₀.1 u₀.2).carrier (resp u.1 u.2).carrier :=
    fun u hu => (hdisj' u hu).mono_left hRsubO
  have hu₀_not : u₀ ∉ 𝒞 := by
    intro hmem
    have hself := hdisj0 u₀ hmem
    obtain ⟨y, hy⟩ := (resp U hPU).nonempty
    exact Set.disjoint_left.mp hself hy hy
  have hins : insert u₀ 𝒞 ∈ S := by
    intro u₁ hu₁ u₂ hu₂ hne
    rcases Set.mem_insert_iff.mp hu₁ with rfl | h1
    · rcases Set.mem_insert_iff.mp hu₂ with rfl | h2
      · exact False.elim (hne rfl)
      · exact hdisj0 u₂ h2
    · rcases Set.mem_insert_iff.mp hu₂ with rfl | h2
      · exact (hdisj0 u₁ h1).symm
      · exact h𝒞_mem u₁ h1 u₂ h2 hne
  have hsub_ins : insert u₀ 𝒞 ⊆ 𝒞 := h𝒞_max hins (Set.subset_insert u₀ 𝒞)
  exact hu₀_not (hsub_ins (Set.mem_insert u₀ 𝒞))

end ZornHelper

section OxtobyPlayerII

variable {X : Type*} [TopologicalSpace X]

/-- If `A ∈ residual X`, then Player II has a winning strategy in the Banach–Mazur game for `A`. -/
theorem hasBMWinningII_of_mem_residual {A : Set X} (hA : A ∈ residual X) :
    HasBMWinningII A := by
  obtain ⟨S, hopen, hdense, hcount, hsub⟩ := mem_residual_iff.mp hA
  have hseq : ∃ G : ℕ → Set X, (∀ n, IsOpen (G n)) ∧ (∀ n, Dense (G n)) ∧ (⋂ n, G n) ⊆ A := by
    by_cases hne : S.Nonempty
    · obtain ⟨G, hG⟩ := hcount.exists_eq_range hne
      refine ⟨G, fun n => hopen _ (hG ▸ Set.mem_range_self n),
        fun n => hdense _ (hG ▸ Set.mem_range_self n), ?_⟩
      simpa [hG, Set.sInter_range] using hsub
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp only [Set.sInter_empty] at hsub
      exact ⟨fun _ => Set.univ, fun _ => isOpen_univ, fun _ => dense_univ, by simpa using hsub⟩
  obtain ⟨G, hGo, hGd, hGsub⟩ := hseq
  let τ : BMStrategyII X :=
    { move := fun s _ ho =>
        let hne : s ≠ [] := by intro h; simp [h] at ho
        let U := s.getLast hne
        let k := s.length / 2
        ⟨U.carrier ∩ G k, U.isOpen.inter (hGo k), (hGd k).inter_open_nonempty U.carrier U.isOpen U.nonempty⟩
      subset_last := fun _ _ _ => Set.inter_subset_left }
  refine ⟨τ, fun σ x hx => hGsub (Set.mem_iInter.mpr fun n => ?_)⟩
  have hmem := Set.mem_iInter.mp hx (2 * n + 1)
  have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  rw [bmPlay_odd σ τ hodd] at hmem
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have h2 : x ∈ G ((2 * n + 1) / 2) := by simpa [τ] using hmem.2
  rwa [hdiv] at h2

/-- Tree of pairwise-disjoint even-length positions consistent with a Player II strategy `τ`,
used in Oxtoby's proof of `mem_residual_of_hasBMWinningII`. -/
private structure OxtobyLevel (X : Type*) [TopologicalSpace X] (τ : BMStrategyII X) (n : ℕ) where
  positions : Set (List (BMOpen X))
  len_eq : ∀ s, s ∈ positions → s.length = 2 * (n + 1)
  isChain : ∀ s, s ∈ positions → IsBMChain s
  consistent : ∀ s (hs : s ∈ positions) (k : ℕ) (hk : 2 * k + 1 < s.length),
    s[2 * k + 1] = τ.move (s.take (2 * k + 1)) (isBMChain_take (isChain s hs) _)
      (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]; exact ⟨k, rfl⟩)
  disjoint : ∀ s₁ (hs₁ : s₁ ∈ positions) s₂ (hs₂ : s₂ ∈ positions), s₁ ≠ s₂ →
    Disjoint (s₁.getLast (by intro h; have := len_eq s₁ hs₁; simp [h] at this)).carrier
      (s₂.getLast (by intro h; have := len_eq s₂ hs₂; simp [h] at this)).carrier
  dense_union : Dense (⋃ (s : List (BMOpen X)) (hs : s ∈ positions),
    (s.getLast (by intro h; have := len_eq s hs; simp [h] at this)).carrier)

private theorem oxtoby_level_zero (τ : BMStrategyII X) :
    Nonempty (OxtobyLevel X τ 0) := by
  let resp : (U : BMOpen X) → U.carrier ⊆ Set.univ → BMOpen X :=
    fun U _ => τ.move [U] (isBMChain_singleton U) ⟨0, rfl⟩
  have hsub : ∀ (U : BMOpen X) (hU : U.carrier ⊆ Set.univ), (resp U hU).carrier ⊆ U.carrier := by
    intro U hU
    simpa [resp] using τ.subset_last [U] (isBMChain_singleton U) ⟨0, rfl⟩
  obtain ⟨𝒞, hdisj, hdense⟩ :=
    exists_maximal_disjoint_responses isOpen_univ
      (P := fun U : BMOpen X => U.carrier ⊆ Set.univ)
      (fun O _ => ⟨O, Set.Subset.rfl, Set.subset_univ _⟩) resp hsub
  let pos : Set (List (BMOpen X)) := { s | ∃ u ∈ 𝒞, s = [u.1, resp u.1 u.2] }
  refine ⟨⟨pos, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro s ⟨u, _, rfl⟩
    rfl
  · rintro s ⟨u, _, rfl⟩
    exact isBMChain_append_singleton (isBMChain_singleton u.1) (fun _ => hsub u.1 u.2)
  · rintro s ⟨u, _, rfl⟩ k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    rfl
  · rintro s₁ ⟨u₁, hu₁, rfl⟩ s₂ ⟨u₂, hu₂, rfl⟩ hne
    have hune : u₁ ≠ u₂ := by
      intro heq
      subst heq
      exact hne rfl
    simpa using hdisj u₁ hu₁ u₂ hu₂ hune
  · intro x
    have hx := hdense (Set.mem_univ x)
    refine closure_mono ?_ hx
    rintro y ⟨_, ⟨u, rfl⟩, ⟨_, ⟨hu, rfl⟩, hy⟩⟩
    exact Set.mem_iUnion₂.mpr ⟨[u.1, resp u.1 u.2], ⟨u, hu, rfl⟩, by simpa using hy⟩

private theorem oxtoby_level_succ (τ : BMStrategyII X) {n : ℕ}
    (L : OxtobyLevel X τ n) :
    ∃ L' : OxtobyLevel X τ (n + 1),
      ∀ t ∈ L'.positions, t.take (2 * (n + 1)) ∈ L.positions := by
  have hodd_step : ∀ s (hs : s ∈ L.positions) (U : BMOpen X), Odd (s ++ [U]).length := fun s hs U => by
    have h := L.len_eq s hs
    exact ⟨n + 1, by simp [h]⟩
  have hstep : ∀ s (hs : s ∈ L.positions),
      let hne : s ≠ [] := by intro h; have := L.len_eq s hs; simp [h] at this
      let W := s.getLast hne
      ∃ 𝒞 : Set { U : BMOpen X // U.carrier ⊆ W.carrier },
        (∀ u₁ ∈ 𝒞, ∀ u₂ ∈ 𝒞, u₁ ≠ u₂ →
          Disjoint
            (τ.move (s ++ [u₁.1]) (isBMChain_append_singleton (L.isChain s hs) (fun _ => u₁.2))
              (hodd_step s hs u₁.1)).carrier
            (τ.move (s ++ [u₂.1]) (isBMChain_append_singleton (L.isChain s hs) (fun _ => u₂.2))
              (hodd_step s hs u₂.1)).carrier) ∧
        W.carrier ⊆ closure (⋃ u ∈ 𝒞,
          (τ.move (s ++ [u.1]) (isBMChain_append_singleton (L.isChain s hs) (fun _ => u.2))
            (hodd_step s hs u.1)).carrier) := by
    intro s hs
    let hne : s ≠ [] := by intro h; have := L.len_eq s hs; simp [h] at this
    let W := s.getLast hne
    let resp : (U : BMOpen X) → U.carrier ⊆ W.carrier → BMOpen X := fun U hU =>
      τ.move (s ++ [U]) (isBMChain_append_singleton (L.isChain s hs) (fun _ => hU))
        (hodd_step s hs U)
    have hsub : ∀ (U : BMOpen X) (hU : U.carrier ⊆ W.carrier), (resp U hU).carrier ⊆ U.carrier := by
      intro U hU
      have h := τ.subset_last (s ++ [U])
        (isBMChain_append_singleton (L.isChain s hs) (fun _ => hU))
        (hodd_step s hs U)
      simpa [resp] using h
    exact exists_maximal_disjoint_responses W.isOpen (fun O hO => ⟨O, Set.Subset.rfl, hO⟩) resp hsub
  choose 𝒞 h𝒞_disj h𝒞_dense using hstep
  let extend : ∀ s (hs : s ∈ L.positions),
      { U : BMOpen X // U.carrier ⊆ (s.getLast (by intro h; have := L.len_eq s hs; simp [h] at this)).carrier } →
      List (BMOpen X) :=
    fun s hs u =>
      s ++ [u.1, τ.move (s ++ [u.1]) (isBMChain_append_singleton (L.isChain s hs) (fun _ => u.2))
        (hodd_step s hs u.1)]
  let pos' : Set (List (BMOpen X)) :=
    { t | ∃ (s : List (BMOpen X)) (hs : s ∈ L.positions) (u : _), u ∈ 𝒞 s hs ∧ t = extend s hs u }
  have hlen' : ∀ t, t ∈ pos' → t.length = 2 * (n + 1 + 1) := by
    rintro t ⟨s, hs, u, _, rfl⟩
    simp [extend, L.len_eq s hs]
    omega
  have hchain' : ∀ t, t ∈ pos' → IsBMChain t := by
    rintro t ⟨s, hs, u, _, rfl⟩
    have hc1 : IsBMChain (s ++ [u.1]) := isBMChain_append_singleton (L.isChain s hs) (fun _ => u.2)
    have hcons : extend s hs u = (s ++ [u.1]) ++
        [τ.move (s ++ [u.1]) hc1 (hodd_step s hs u.1)] := by
      simp [extend]
    rw [hcons]
    exact isBMChain_append_singleton hc1 (fun _ => τ.subset_last _ _ _)
  have hcons' : ∀ t (ht : t ∈ pos') (k : ℕ) (hk : 2 * k + 1 < t.length),
      t[2 * k + 1] = τ.move (t.take (2 * k + 1)) (isBMChain_take (hchain' t ht) _)
        (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]; exact ⟨k, rfl⟩) := by
    rintro t ⟨s, hs, u, hu, rfl⟩ k hk
    have hlen_s : s.length = 2 * (n + 1) := L.len_eq s hs
    have hlen_t : (extend s hs u).length = 2 * (n + 1) + 2 := by
      simp [extend, hlen_s]
    by_cases hlt : 2 * k + 1 < s.length
    · have htake : (extend s hs u).take (2 * k + 1) = s.take (2 * k + 1) := by
        simp [extend, List.take_append_of_le_length (Nat.le_of_lt hlt)]
      have hget : (extend s hs u)[2 * k + 1] = s[2 * k + 1] := by
        simp [extend, List.getElem_append_left hlt]
      rw [hget, L.consistent s hs k hlt]
      have hcongr : ∀ (a b : List (BMOpen X)) (ca : IsBMChain a) (cb : IsBMChain b)
          (oa : Odd a.length) (ob : Odd b.length), a = b →
          τ.move a ca oa = τ.move b cb ob := by
        rintro a _ ca cb oa ob rfl
        rfl
      exact hcongr _ _ _ _ _ _ htake.symm
    · have hk_eq : k = n + 1 := by omega
      subst hk_eq
      have hidx : 2 * (n + 1) + 1 = s.length + 1 := by omega
      have htake : (extend s hs u).take (2 * (n + 1) + 1) = s ++ [u.1] := by
        rw [hidx]
        simp [extend, List.take_append]
      have hget : (extend s hs u)[2 * (n + 1) + 1] =
          τ.move (s ++ [u.1]) (isBMChain_append_singleton (L.isChain s hs) (fun _ => u.2))
            (hodd_step s hs u.1) := by
        have hge : s.length ≤ 2 * (n + 1) + 1 := by omega
        simp [extend, List.getElem_append_right hge, hlen_s]
      rw [hget]
      have hcongr : ∀ (a b : List (BMOpen X)) (ca : IsBMChain a) (cb : IsBMChain b)
          (oa : Odd a.length) (ob : Odd b.length), a = b →
          τ.move a ca oa = τ.move b cb ob := by
        rintro a _ ca cb oa ob rfl
        rfl
      exact hcongr _ _ _ _ _ _ htake.symm
  have hdisj' : ∀ t₁ (ht₁ : t₁ ∈ pos') t₂ (ht₂ : t₂ ∈ pos'), t₁ ≠ t₂ →
      Disjoint (t₁.getLast (by intro h; have := hlen' t₁ ht₁; simp [h] at this)).carrier
        (t₂.getLast (by intro h; have := hlen' t₂ ht₂; simp [h] at this)).carrier := by
    rintro t₁ ⟨s₁, hs₁, u₁, hu₁, rfl⟩ t₂ ⟨s₂, hs₂, u₂, hu₂, rfl⟩ hne
    by_cases hs : s₁ = s₂
    · subst hs
      have hune : u₁ ≠ u₂ := by
        intro heq
        subst heq
        exact hne rfl
      simpa [extend] using h𝒞_disj s₁ hs₁ u₁ hu₁ u₂ hu₂ hune
    · have hds := L.disjoint s₁ hs₁ s₂ hs₂ hs
      have hsub1 : ((extend s₁ hs₁ u₁).getLast (by simp [extend])).carrier ⊆
          (s₁.getLast (by intro h; have := L.len_eq s₁ hs₁; simp [h] at this)).carrier := by
        have h1 : ((extend s₁ hs₁ u₁).getLast (by simp [extend])).carrier ⊆ u₁.1.carrier := by
          have hτ := τ.subset_last (s₁ ++ [u₁.1])
            (isBMChain_append_singleton (L.isChain s₁ hs₁) (fun _ => u₁.2))
            (hodd_step s₁ hs₁ u₁.1)
          simpa [extend] using hτ
        exact h1.trans u₁.2
      have hsub2 : ((extend s₂ hs₂ u₂).getLast (by simp [extend])).carrier ⊆
          (s₂.getLast (by intro h; have := L.len_eq s₂ hs₂; simp [h] at this)).carrier := by
        have h2 : ((extend s₂ hs₂ u₂).getLast (by simp [extend])).carrier ⊆ u₂.1.carrier := by
          have hτ := τ.subset_last (s₂ ++ [u₂.1])
            (isBMChain_append_singleton (L.isChain s₂ hs₂) (fun _ => u₂.2))
            (hodd_step s₂ hs₂ u₂.1)
          simpa [extend] using hτ
        exact h2.trans u₂.2
      exact hds.mono hsub1 hsub2
  have hdense' : Dense (⋃ (t : List (BMOpen X)) (ht : t ∈ pos'),
      (t.getLast (by intro h; have := hlen' t ht; simp [h] at this)).carrier) := by
    rw [dense_iff_inter_open]
    intro G hG hGne
    obtain ⟨y, hyG, hyU⟩ := dense_iff_inter_open.mp L.dense_union G hG hGne
    rw [Set.mem_iUnion₂] at hyU
    obtain ⟨s, hs, hyW⟩ := hyU
    have hyCl := h𝒞_dense s hs hyW
    rw [mem_closure_iff] at hyCl
    obtain ⟨z, hzG, hzR⟩ := hyCl G hG hyG
    rw [Set.mem_iUnion₂] at hzR
    obtain ⟨u, hu, hz⟩ := hzR
    refine ⟨z, hzG, Set.mem_iUnion₂.mpr ⟨extend s hs u, ⟨s, hs, u, hu, rfl⟩, ?_⟩⟩
    simpa [extend] using hz
  refine ⟨⟨pos', hlen', hchain', hcons', hdisj', hdense'⟩, ?_⟩
  rintro t ⟨s, hs, u, _, rfl⟩
  have htake : (extend s hs u).take (2 * (n + 1)) = s := by
    rw [← L.len_eq s hs]
    simp [extend]
  rw [htake]
  exact hs

/-- If Player II has a winning strategy for `A` in the Banach–Mazur game on `X`, then
`A ∈ residual X`. Holds on **every** topological space `X`. -/
theorem mem_residual_of_hasBMWinningII {A : Set X} (hII : HasBMWinningII A) :
    A ∈ residual X := by
  obtain ⟨τ, hτ⟩ := hII
  classical
  let level : (n : ℕ) → OxtobyLevel X τ n := fun n =>
    Nat.rec (Classical.choice (oxtoby_level_zero τ))
      (fun _ L => Classical.choose (oxtoby_level_succ τ L)) n
  have hparent : ∀ n : ℕ, ∀ t ∈ (level (n + 1)).positions,
      t.take (2 * (n + 1)) ∈ (level n).positions :=
    fun n => Classical.choose_spec (oxtoby_level_succ τ (level n))
  let W : ℕ → Set X := fun n =>
    ⋃ (s : List (BMOpen X)) (hs : s ∈ (level n).positions),
      (s.getLast (by intro h; have := (level n).len_eq s hs; simp [h] at this)).carrier
  have hW_open : ∀ n : ℕ, IsOpen (W n) := fun n =>
    isOpen_iUnion fun s => isOpen_iUnion fun hs =>
      (s.getLast (by intro h; have := (level n).len_eq s hs; simp [h] at this)).isOpen
  have hW_dense : ∀ n : ℕ, Dense (W n) := fun n => (level n).dense_union
  have hW_res : (⋂ n : ℕ, W n) ∈ residual X := by
    rw [mem_residual_iff]
    refine ⟨Set.range W, ?_, ?_, Set.countable_range W, by rw [Set.sInter_range]⟩
    · rintro _ ⟨n, rfl⟩; exact hW_open n
    · rintro _ ⟨n, rfl⟩; exact hW_dense n
  refine Filter.mem_of_superset hW_res fun x hx => ?_
  have hmem : ∀ n : ℕ, ∃ s, ∃ hs : s ∈ (level n).positions,
      x ∈ (s.getLast (by intro h; have := (level n).len_eq s hs; simp [h] at this)).carrier := by
    intro n
    have hxn := Set.mem_iInter.mp hx n
    rw [Set.mem_iUnion₂] at hxn
    exact hxn
  choose pos hpos_mem hpos_x using hmem
  have hstep_take : ∀ n : ℕ, (pos (n + 1)).take (2 * (n + 1)) = pos n := by
    intro n
    let p' := (pos (n + 1)).take (2 * (n + 1))
    have hp'_mem : p' ∈ (level n).positions := hparent n (pos (n + 1)) (hpos_mem (n + 1))
    have hp'_len : p'.length = 2 * (n + 1) := (level n).len_eq p' hp'_mem
    have hx_p' : x ∈ (p'.getLast (by intro h; simp [h] at hp'_len)).carrier := by
      have hch := (level (n + 1)).isChain (pos (n + 1)) (hpos_mem (n + 1))
      have hlen1 := (level (n + 1)).len_eq (pos (n + 1)) (hpos_mem (n + 1))
      have hsub := isBMChain_antitone hch (i := 2 * (n + 1) - 1) (j := 2 * (n + 1 + 1) - 1)
        (by omega) (by omega)
      have hlast1 : (pos (n + 1)).getLast (by intro h; simp [h] at hlen1) =
          (pos (n + 1))[2 * (n + 1 + 1) - 1]'(by omega) := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      have hlast0 : p'.getLast (by intro h; simp [h] at hp'_len) =
          (pos (n + 1))[2 * (n + 1) - 1]'(by omega) := by
        rw [List.getLast_eq_getElem]
        have hidx : p'.length - 1 = 2 * (n + 1) - 1 := by omega
        simp only [p', List.getElem_take]
        congr 1
      rw [hlast0]
      exact hsub (hlast1 ▸ hpos_x (n + 1))
    by_contra hne
    have hdisj := (level n).disjoint p' hp'_mem (pos n) (hpos_mem n) hne
    exact Set.disjoint_left.mp hdisj hx_p' (hpos_x n)
  have htake_le : ∀ {m n : ℕ}, m ≤ n → (pos n).take (2 * (m + 1)) = pos m := by
    intro m n hmn
    induction n with
    | zero =>
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm0
      have hlen := (level 0).len_eq (pos 0) (hpos_mem 0)
      rw [← hlen, List.take_length]
    | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · have hlen := (level (n + 1)).len_eq (pos (n + 1)) (hpos_mem (n + 1))
        rw [← hlen, List.take_length]
      · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
        have h1 : (pos (n + 1)).take (2 * (m + 1)) =
            ((pos (n + 1)).take (2 * (n + 1))).take (2 * (m + 1)) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [h1, hstep_take n, ih hle]
  let f : ℕ → BMOpen X := fun i =>
    (pos i)[i]'(by rw [(level i).len_eq (pos i) (hpos_mem i)]; omega)
  have hf_eq : ∀ (n i : ℕ) (hi : i < (pos n).length), (pos n)[i] = f i := by
    intro n i hi
    have hlen_n := (level n).len_eq (pos n) (hpos_mem n)
    have hlen_i := (level i).len_eq (pos i) (hpos_mem i)
    rcases le_total i n with hin | hni
    · have ht := htake_le hin
      have h1 : (pos i)[i]'(by omega) = ((pos n).take (2 * (i + 1)))[i]'(by simp [hlen_n]; omega) := by
        simp only [ht]
      rw [List.getElem_take] at h1
      exact h1.symm
    · have ht := htake_le hni
      have h1 : (pos n)[i] = ((pos i).take (2 * (n + 1)))[i]'(by simp [hlen_i]; omega) := by
        simp only [ht]
      rw [List.getElem_take] at h1
      exact h1
  have hprefix_pos : ∀ n : ℕ, prefixOf f (2 * (n + 1)) = pos n := by
    intro n
    apply List.ext_getElem
    · simp [(level n).len_eq (pos n) (hpos_mem n)]
    · intro i h1 h2
      rw [prefixOf_getElem]
      exact (hf_eq n i h2).symm
  have hf_anti : Antitone (fun n => (f n).carrier) := by
    intro i j hij
    have hch := (level j).isChain (pos j) (hpos_mem j)
    have hlen := (level j).len_eq (pos j) (hpos_mem j)
    have hj : j < (pos j).length := by omega
    have hi : i < (pos j).length := by omega
    have hsub := isBMChain_antitone hch hij hj
    rw [hf_eq j j hj, hf_eq j i hi] at hsub
    exact hsub
  have hf_cons : BMConsistentII τ f := by
    refine ⟨hf_anti, fun m hc hm => ?_⟩
    rcases hm with ⟨k, rfl⟩
    have hlen_k := (level k).len_eq (pos k) (hpos_mem k)
    have hk_lt : 2 * k + 1 < (pos k).length := by omega
    have hstep := (level k).consistent (pos k) (hpos_mem k) k hk_lt
    have hget : (pos k)[2 * k + 1]'hk_lt = f (2 * k + 1) := hf_eq k (2 * k + 1) hk_lt
    have htake : (pos k).take (2 * k + 1) = prefixOf f (2 * k + 1) := by
      rw [← hprefix_pos k, prefixOf_take f (by omega)]
    rw [← hget, hstep]
    have hcongr : ∀ (a b : List (BMOpen X)) (ca : IsBMChain a) (cb : IsBMChain b)
        (oa : Odd a.length) (ob : Odd b.length), a = b →
        τ.move a ca oa = τ.move b cb ob := by
      rintro a _ ca cb oa ob rfl
      rfl
    exact hcongr _ _ _ _ _ _ htake
  obtain ⟨σ, hσf⟩ := exists_bmPlay_eq_of_consistentII hf_cons
  have hx_inter : x ∈ bmInter (bmPlay σ τ) := by
    rw [hσf]
    refine Set.mem_iInter.mpr fun m => ?_
    have hlen_m := (level m).len_eq (pos m) (hpos_mem m)
    have hlast : (pos m).getLast (by intro h; simp [h] at hlen_m) =
        (pos m)[2 * (m + 1) - 1]'(by omega) := by
      rw [List.getLast_eq_getElem]
      congr 1
      omega
    have hsub : ((pos m).getLast (by intro h; simp [h] at hlen_m)).carrier ⊆ (f m).carrier := by
      rw [hlast, ← hf_eq m m (by omega)]
      exact isBMChain_antitone ((level m).isChain (pos m) (hpos_mem m)) (by omega) (by omega)
    exact hsub (hpos_x m)
  exact hτ σ hx_inter

/-- **Oxtoby's Player-II Theorem** (Oxtoby 1957; Kechris, GTM 156, Theorem 8.33(ii)):
On **any** topological space `X`, Player II has a winning strategy in the Banach–Mazur game for
`A` iff `A ∈ residual X`. -/
theorem hasBMWinningII_iff_mem_residual (A : Set X) :
    HasBMWinningII A ↔ A ∈ residual X :=
  ⟨mem_residual_of_hasBMWinningII, hasBMWinningII_of_mem_residual⟩

/-- Equivalent form of Oxtoby's Player-II Theorem in terms of `IsMeagre`:
Player II has a winning strategy for `A` iff `Aᶜ` is meager. -/
theorem hasBMWinningII_iff_isMeagre_compl (A : Set X) :
    HasBMWinningII A ↔ IsMeagre Aᶜ := by
  rw [hasBMWinningII_iff_mem_residual, IsMeagre, compl_compl]

end OxtobyPlayerII

section BaireSpaceCharacterization

variable {X : Type*} [TopologicalSpace X]

/-- A topological space is a Baire space iff no nonempty open subset is meager. -/
theorem baireSpace_iff_forall_bmOpen_not_isMeagre :
    BaireSpace X ↔ ∀ U : BMOpen X, ¬ IsMeagre U.carrier := by
  constructor
  · intro _ U
    exact not_isMeagre_of_isOpen U.isOpen U.nonempty
  · intro h
    refine ⟨fun f ho hd => ?_⟩
    rw [dense_iff_inter_open]
    intro U hUo hUne
    by_contra hempty
    have hsub : U ⊆ ⋃ n : ℕ, (f n)ᶜ := by
      intro x hxU
      by_contra hmem
      simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_not] at hmem
      exact hempty ⟨x, hxU, Set.mem_iInter.mpr hmem⟩
    have hm : IsMeagre (⋃ n : ℕ, (f n)ᶜ) := by
      refine isMeagre_iUnion fun n => ?_
      have hnd : IsNowhereDense (f n)ᶜ := by
        rw [IsNowhereDense, (ho n).isClosed_compl.closure_eq, interior_compl, (hd n).closure_eq,
          Set.compl_univ]
      exact hnd.isMeagre
    exact h ⟨U, hUo, hUne⟩ (hm.mono hsub)

/-- Helper: a meager set is contained in a countable union `⋃ n : ℕ, E n` of closed nowhere dense
sets. -/
private theorem exists_closed_isNowhereDense_cover_of_isMeagre {M : Set X} (hM : IsMeagre M) :
    ∃ E : ℕ → Set X, (∀ n, IsClosed (E n)) ∧ (∀ n, IsNowhereDense (E n)) ∧ M ⊆ ⋃ n : ℕ, E n := by
  obtain ⟨S, hnd, hcount, hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hM
  by_cases hne : S.Nonempty
  · obtain ⟨F, hF⟩ := hcount.exists_eq_range hne
    refine ⟨fun n => closure (F n), fun _ => isClosed_closure, fun n => ?_, ?_⟩
    · have hndF : IsNowhereDense (F n) := hnd _ (hF ▸ Set.mem_range_self n)
      rwa [IsNowhereDense, closure_closure]
    · refine hsub.trans ?_
      rw [hF, Set.sUnion_range]
      exact Set.iUnion_mono fun n => subset_closure
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp only [Set.sUnion_empty] at hsub
    exact ⟨fun _ => ∅, fun _ => isClosed_empty, fun _ => isNowhereDense_empty,
      hsub.trans (Set.empty_subset _)⟩

/-- Player I has a winning strategy forcing `⋂ n, V n = ∅` iff some nonempty open subset of `X`
is meager. -/
theorem hasBMWinningI_empty_iff_exists_isMeagre :
    HasBMWinningI_Empty X ↔ ∃ U : BMOpen X, IsMeagre U.carrier := by
  constructor
  · rintro ⟨σ, hσ⟩
    let U₀ : BMOpen X := σ.move [] isBMChain_nil Even.zero
    refine ⟨U₀, ?_⟩
    let liftOpen : BMOpen U₀.carrier → BMOpen X := fun V =>
      ⟨Subtype.val '' V.carrier,
        U₀.isOpen.isOpenMap_subtype_val V.carrier V.isOpen,
        V.nonempty.image Subtype.val⟩
    have hlift_sub : ∀ V : BMOpen U₀.carrier, (liftOpen V).carrier ⊆ U₀.carrier :=
      fun V _ ⟨y, _, hy⟩ => hy ▸ y.2
    have hlift_mono : ∀ {V₁ V₂ : BMOpen U₀.carrier},
        V₁.carrier ⊆ V₂.carrier → (liftOpen V₁).carrier ⊆ (liftOpen V₂).carrier :=
      fun h => Set.image_mono h
    have hlift_chain : ∀ s : List (BMOpen U₀.carrier),
        IsBMChain s → IsBMChain (U₀ :: s.map liftOpen) := by
      intro s hs i hi
      cases i with
      | zero =>
        cases s with
        | nil => simp at hi
        | cons V t => simpa using hlift_sub V
      | succ j =>
        simp only [List.length_cons, List.length_map, Nat.add_lt_add_iff_right] at hi
        simpa using hlift_mono (hs j hi)
    let projOpen : (W : BMOpen X) → W.carrier ⊆ U₀.carrier → BMOpen U₀.carrier := fun W hW =>
      ⟨Subtype.val ⁻¹' W.carrier, W.isOpen.preimage continuous_subtype_val, by
        obtain ⟨x, hx⟩ := W.nonempty
        exact ⟨⟨x, hW hx⟩, hx⟩⟩
    let τY : BMStrategyII U₀.carrier :=
      { move := fun s hc ho =>
          let sX : List (BMOpen X) := U₀ :: s.map liftOpen
          have hcX : IsBMChain sX := hlift_chain s hc
          have heX : Even sX.length := by simpa [sX] using ho.add_one
          let W := σ.move sX hcX heX
          have hW_sub_U0 : W.carrier ⊆ U₀.carrier := by
            have hneX : sX ≠ [] := List.cons_ne_nil _ _
            have hlast := σ.subset_last sX hcX heX hneX
            have hsub0 : (sX.getLast hneX).carrier ⊆ U₀.carrier := by
              rw [List.getLast_eq_getElem]
              have hlen : sX.length - 1 < sX.length := by simp [sX]
              have h := isBMChain_antitone hcX (Nat.zero_le _) hlen
              simpa [sX] using h
            exact hlast.trans hsub0
          projOpen W hW_sub_U0
        subset_last := fun s hc ho => by
          let sX : List (BMOpen X) := U₀ :: s.map liftOpen
          have hcX : IsBMChain sX := hlift_chain s hc
          have heX : Even sX.length := by simpa [sX] using ho.add_one
          have hne : s ≠ [] := by intro h; simp [h] at ho
          have hneX : sX ≠ [] := List.cons_ne_nil _ _
          have hlast := σ.subset_last sX hcX heX hneX
          have hgetLast : sX.getLast hneX = liftOpen (s.getLast hne) := by
            rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
            have hlen_pos : 0 < s.length := List.length_pos_iff.mpr hne
            have hidx : sX.length - 1 = (s.length - 1) + 1 := by simp [sX]; omega
            simp only [sX, hidx, List.getElem_cons_succ, List.getElem_map]
          rw [hgetLast] at hlast
          intro y hy
          have hmem : y.1 ∈ (liftOpen (s.getLast hne)).carrier := hlast hy
          rcases hmem with ⟨z, hz, hzy⟩
          have hzeq : z = y := Subtype.ext hzy
          rwa [← hzeq] }
    have hwinII : HasBMWinningII (∅ : Set U₀.carrier) := by
      refine ⟨τY, fun σY => ?_⟩
      let fY : ℕ → BMOpen U₀.carrier := bmPlay σY τY
      let fX : ℕ → BMOpen X
        | 0 => U₀
        | n + 1 => liftOpen (fY n)
      have hfX_anti : Antitone (fun n => (fX n).carrier) := by
        intro i j hij
        cases i with
        | zero =>
          cases j with
          | zero => exact Set.Subset.rfl
          | succ k => exact hlift_sub (fY k)
        | succ i =>
          cases j with
          | zero => omega
          | succ j =>
            exact hlift_mono (bmPlay_antitone σY τY (Nat.le_of_succ_le_succ hij))
      have hpref_fX : ∀ k : ℕ, prefixOf fX (k + 1) = U₀ :: (prefixOf fY k).map liftOpen := by
        intro k
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          rw [prefixOf_getElem]
          cases i with
          | zero => simp [fX]
          | succ j => simp [fX, prefixOf_getElem]
      have hfX_cons : BMConsistentI σ fX := by
        refine ⟨hfX_anti, fun n hc hn => ?_⟩
        have hcongr : ∀ (a b : List (BMOpen X)) (ca : IsBMChain a) (cb : IsBMChain b)
            (ea : Even a.length) (eb : Even b.length), a = b →
            σ.move a ca ea = σ.move b cb eb := by
          rintro a _ ca cb ea eb rfl
          rfl
        cases n with
        | zero =>
          exact hcongr [] (prefixOf fX 0) isBMChain_nil hc Even.zero (by simp)
            (prefixOf_zero fX).symm
        | succ k =>
          have hko : Odd k := by
            rcases hn with ⟨m, hm⟩
            exact ⟨m - 1, by omega⟩
          have hstep := bmPlay_odd σY τY hko
          have hlift_proj : ∀ (W : BMOpen X) (hW : W.carrier ⊆ U₀.carrier),
              liftOpen (projOpen W hW) = W := by
            intro W hW
            ext x
            simp only [liftOpen, projOpen, Set.mem_image, Set.mem_preimage, Subtype.exists,
              exists_and_right, exists_eq_right]
            exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hW hx, hx⟩⟩
          have hτY_lift : ∀ (s : List (BMOpen U₀.carrier)) (hc' : IsBMChain s) (ho' : Odd s.length),
              liftOpen (τY.move s hc' ho') =
                σ.move (U₀ :: s.map liftOpen) (hlift_chain s hc') (by simpa using ho'.add_one) :=
            fun s hc' ho' => by
            dsimp only [τY]
            exact hlift_proj _ (by
              have hneX : U₀ :: s.map liftOpen ≠ [] := List.cons_ne_nil _ _
              refine (σ.subset_last _ _ _ hneX).trans ?_
              rw [List.getLast_eq_getElem]
              simpa using isBMChain_antitone (hlift_chain s hc') (Nat.zero_le _) (by simp))
          have hfk : fY k = τY.move (prefixOf fY k) (bmPlay_prefix_isBMChain σY τY k)
              (by simpa using hko) := hstep
          have hfx : fX (k + 1) = liftOpen (fY k) := rfl
          rw [hfx, hfk, hτY_lift]
          exact hcongr _ _ _ _ _ _ (hpref_fX k).symm
      obtain ⟨τX, hτX⟩ := exists_bmPlay_eq_of_consistentI hfX_cons
      have hempty := hσ τX
      rw [hτX] at hempty
      intro y hy
      have hyX : y.1 ∈ bmInter fX := by
        refine Set.mem_iInter.mpr fun n => ?_
        cases n with
        | zero => exact y.2
        | succ k =>
          exact ⟨y, Set.mem_iInter.mp hy k, rfl⟩
      rw [hempty] at hyX
      exact hyX
    have hres : (∅ : Set U₀.carrier) ∈ residual U₀.carrier :=
      mem_residual_of_hasBMWinningII hwinII
    have hmeag_sub : IsMeagre (Set.univ : Set U₀.carrier) := by
      simpa [IsMeagre] using hres
    have hmeag_img : IsMeagre ((Subtype.val : U₀.carrier → X) '' (Set.univ : Set U₀.carrier)) :=
      IsMeagre.image_val hmeag_sub
    simpa [Set.image_univ, Subtype.range_coe] using hmeag_img
  · rintro ⟨U₀, hU₀⟩
    obtain ⟨E, hEc, hEnd, hEsub⟩ := exists_closed_isNowhereDense_cover_of_isMeagre hU₀
    have hdiff_ne : ∀ (V : BMOpen X) (n : ℕ), (V.carrier \ E n).Nonempty := by
      intro V n
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hsub : V.carrier ⊆ interior (closure (E n)) :=
        interior_maximal (hempty.trans subset_closure) V.isOpen
      rw [hEnd n] at hsub
      obtain ⟨x, hx⟩ := V.nonempty
      exact hsub hx
    let σ : BMStrategyI X :=
      { move := fun s _ _ =>
          match s with
          | [] => U₀
          | a :: t =>
            let V := (a :: t).getLast (List.cons_ne_nil a t)
            let k := (a :: t).length / 2 - 1
            ⟨V.carrier \ E k, V.isOpen.sdiff (hEc k), hdiff_ne V k⟩
        subset_last := fun s _ _ hne => by
          cases s with
          | nil => exact False.elim (hne rfl)
          | cons a t => exact Set.sdiff_subset }
    have hσ_nil : ∀ hc hev, σ.move [] hc hev = U₀ := fun _ _ => rfl
    have hσ_cons : ∀ (s : List (BMOpen X)) hc hev (hne : s ≠ []),
        (σ.move s hc hev).carrier = (s.getLast hne).carrier \ E (s.length / 2 - 1) := by
      rintro (_ | ⟨a, t⟩) _ _ hne
      · exact (hne rfl).elim
      · rfl
    refine ⟨σ, fun τ => ?_⟩
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxU0 : x ∈ U₀.carrier := by
      have h0 := Set.mem_iInter.mp hx 0
      rw [bmPlay_even σ τ Even.zero] at h0
      have hcongr : ∀ (a b : List (BMOpen X)) (ca : IsBMChain a) (cb : IsBMChain b)
          (ea : Even a.length) (eb : Even b.length), a = b →
          σ.move a ca ea = σ.move b cb eb := by
        rintro a _ ca cb ea eb rfl
        rfl
      have heq0 : σ.move (prefixOf (bmPlay σ τ) 0) (bmPlay_prefix_isBMChain σ τ 0)
          (by simp) = U₀ := by
        rw [hcongr _ [] _ isBMChain_nil _ Even.zero (prefixOf_zero _), hσ_nil]
      rwa [heq0] at h0
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hEsub hxU0)
    have hmem := Set.mem_iInter.mp hx (2 * (k + 1))
    have hev : Even (2 * (k + 1)) := ⟨k + 1, by omega⟩
    rw [bmPlay_even σ τ hev] at hmem
    have hne : prefixOf (bmPlay σ τ) (2 * (k + 1)) ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp at hlen
    rw [hσ_cons _ _ _ hne] at hmem
    have hk_eq : (prefixOf (bmPlay σ τ) (2 * (k + 1))).length / 2 - 1 = k := by
      simp only [prefixOf_length]
      omega
    rw [hk_eq] at hmem
    exact hmem.2 hxk

/-- **Banach–Mazur Characterization of Baire Spaces** (Oxtoby 1957, Theorem 1; Kechris, GTM 156,
Theorem 8.11): a topological space `X` is a Baire space iff Player I has no winning strategy
forcing an empty intersection `⋂ n, V n = ∅`. -/
theorem baireSpace_iff_not_hasBMWinningI_empty :
    BaireSpace X ↔ ¬ HasBMWinningI_Empty X := by
  rw [baireSpace_iff_forall_bmOpen_not_isMeagre, hasBMWinningI_empty_iff_exists_isMeagre]
  push Not
  rfl

end BaireSpaceCharacterization

section MetricPlayerIAndDeterminacy

variable {X : Type*} [MetricSpace X]

/-- Helper: if `W` is open, `U` is open, `W ⊆ U`, and `U ⊆ closure W`, then `U \ W` is nowhere
dense in `X`. -/
private theorem isNowhereDense_sdiff_of_dense_subset {U W : Set X}
    (hU : IsOpen U) (hW : IsOpen W) (hd : U ⊆ closure W) :
    IsNowhereDense (U \ W) := by
  rw [IsNowhereDense, Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hx_open : IsOpen (interior (closure (U \ W))) := isOpen_interior
  have hsub_cl : interior (closure (U \ W)) ⊆ closure (U \ W) := interior_subset
  obtain ⟨y, hyI, hyUW⟩ := mem_closure_iff.mp (hsub_cl hx) _ hx_open hx
  have hy_clW : y ∈ closure W := hd hyUW.1
  obtain ⟨z, hzI, hzW⟩ := mem_closure_iff.mp hy_clW _ (hx_open.inter hU) ⟨hyI, hyUW.1⟩
  have hz_cl : z ∈ closure (U \ W) := hsub_cl hzI.1
  obtain ⟨w, hwW, hwUW⟩ := mem_closure_iff.mp hz_cl W hW hzW
  exact hwUW.2 hwW

/-- Tree of pairwise-disjoint odd-length positions consistent with a Player I strategy `σ`
whose moves shrink to diameter `≤ 1 / n` at level `n ≥ 1`. -/
private structure MetricLevel (X : Type*) [MetricSpace X] (σ : BMStrategyI X) (n : ℕ) where
  positions : Set (List (BMOpen X))
  len_eq : ∀ s, s ∈ positions → s.length = 2 * n + 1
  isChain : ∀ s, s ∈ positions → IsBMChain s
  consistent : ∀ s (hs : s ∈ positions) (k : ℕ) (hk : 2 * k < s.length),
    s[2 * k] = σ.move (s.take (2 * k)) (isBMChain_take (isChain s hs) _)
      (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]; exact ⟨k, by omega⟩)
  disjoint : ∀ s₁ (hs₁ : s₁ ∈ positions) s₂ (hs₂ : s₂ ∈ positions), s₁ ≠ s₂ →
    Disjoint (s₁.getLast (by intro h; have := len_eq s₁ hs₁; simp [h] at this)).carrier
      (s₂.getLast (by intro h; have := len_eq s₂ hs₂; simp [h] at this)).carrier
  dense_in_U0 :
    (σ.move [] isBMChain_nil Even.zero).carrier ⊆
      closure (⋃ (s : List (BMOpen X)) (hs : s ∈ positions),
        (s.getLast (by intro h; have := len_eq s hs; simp [h] at this)).carrier)
  small_ball : ∀ s (hs : s ∈ positions), 0 < n →
    ∃ c : X, (s.getLast (by intro h; have := len_eq s hs; simp [h] at this)).carrier ⊆
      Metric.ball c (1 / (2 * (n : ℝ)))

private theorem metric_level_zero (σ : BMStrategyI X) :
    Nonempty (MetricLevel X σ 0) := by
  let U₀ := σ.move [] isBMChain_nil Even.zero
  refine ⟨⟨{[U₀]}, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro s rfl
    rfl
  · rintro s rfl
    exact isBMChain_singleton U₀
  · rintro s rfl k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    rfl
  · rintro s₁ rfl s₂ rfl hne
    exact False.elim (hne rfl)
  · refine subset_closure.trans (closure_mono ?_)
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨[U₀], rfl, by simpa using hx⟩
  · intro _ _ h0
    omega

private theorem metric_level_succ (σ : BMStrategyI X) {n : ℕ}
    (L : MetricLevel X σ n) :
    ∃ L' : MetricLevel X σ (n + 1),
      ∀ t ∈ L'.positions, t.take (2 * n + 1) ∈ L.positions := by
  let r : ℝ := 1 / (2 * ((n + 1 : ℕ) : ℝ))
  have hr_pos : 0 < r := by
    positivity
  have heven_step : ∀ s (hs : s ∈ L.positions) (V : BMOpen X), Even (s ++ [V]).length := fun s hs V => by
    have h := L.len_eq s hs
    exact ⟨n + 1, by simp [h]; omega⟩
  have hstep : ∀ s (hs : s ∈ L.positions),
      let hne : s ≠ [] := by intro h; have := L.len_eq s hs; simp [h] at this
      let W := s.getLast hne
      let P : BMOpen X → Prop := fun V => V.carrier ⊆ W.carrier ∧ ∃ c : X, V.carrier ⊆ Metric.ball c r
      ∃ 𝒞 : Set { V : BMOpen X // P V },
        (∀ u₁ ∈ 𝒞, ∀ u₂ ∈ 𝒞, u₁ ≠ u₂ →
          Disjoint
            (σ.move (s ++ [u₁.1]) (isBMChain_append_singleton (L.isChain s hs) (fun _ => u₁.2.1))
              (heven_step s hs u₁.1)).carrier
            (σ.move (s ++ [u₂.1]) (isBMChain_append_singleton (L.isChain s hs) (fun _ => u₂.2.1))
              (heven_step s hs u₂.1)).carrier) ∧
        W.carrier ⊆ closure (⋃ u ∈ 𝒞,
          (σ.move (s ++ [u.1]) (isBMChain_append_singleton (L.isChain s hs) (fun _ => u.2.1))
            (heven_step s hs u.1)).carrier) := by
    intro s hs
    let hne : s ≠ [] := by intro h; have := L.len_eq s hs; simp [h] at this
    let W := s.getLast hne
    let P : BMOpen X → Prop := fun V => V.carrier ⊆ W.carrier ∧ ∃ c : X, V.carrier ⊆ Metric.ball c r
    let resp : (V : BMOpen X) → P V → BMOpen X := fun V hV =>
      σ.move (s ++ [V]) (isBMChain_append_singleton (L.isChain s hs) (fun _ => hV.1))
        (heven_step s hs V)
    have hsub : ∀ (V : BMOpen X) (hV : P V), (resp V hV).carrier ⊆ V.carrier := by
      intro V hV
      have h := σ.subset_last (s ++ [V])
        (isBMChain_append_singleton (L.isChain s hs) (fun _ => hV.1))
        (heven_step s hs V) (by simp)
      simpa [resp] using h
    refine exists_maximal_disjoint_responses W.isOpen (P := P) (fun O hO => ?_) resp hsub
    obtain ⟨c, hc⟩ := O.nonempty
    let V : BMOpen X :=
      ⟨O.carrier ∩ Metric.ball c r, O.isOpen.inter Metric.isOpen_ball,
        ⟨c, hc, Metric.mem_ball_self hr_pos⟩⟩
    exact ⟨V, Set.inter_subset_left, Set.inter_subset_left.trans hO, ⟨c, Set.inter_subset_right⟩⟩
  choose 𝒞 h𝒞_disj h𝒞_dense using hstep
  let extend : ∀ s (hs : s ∈ L.positions),
      { V : BMOpen X //
          V.carrier ⊆ (s.getLast (by intro h; have := L.len_eq s hs; simp [h] at this)).carrier ∧
          ∃ c : X, V.carrier ⊆ Metric.ball c r } →
      List (BMOpen X) :=
    fun s hs u =>
      s ++ [u.1, σ.move (s ++ [u.1]) (isBMChain_append_singleton (L.isChain s hs) (fun _ => u.2.1))
        (heven_step s hs u.1)]
  let pos' : Set (List (BMOpen X)) :=
    { t | ∃ (s : List (BMOpen X)) (hs : s ∈ L.positions) (u : _), u ∈ 𝒞 s hs ∧ t = extend s hs u }
  have hlen' : ∀ t, t ∈ pos' → t.length = 2 * (n + 1) + 1 := by
    rintro t ⟨s, hs, u, _, rfl⟩
    simp [extend, L.len_eq s hs]
    omega
  have hchain' : ∀ t, t ∈ pos' → IsBMChain t := by
    rintro t ⟨s, hs, u, _, rfl⟩
    have hc1 : IsBMChain (s ++ [u.1]) := isBMChain_append_singleton (L.isChain s hs) (fun _ => u.2.1)
    have hcons : extend s hs u = (s ++ [u.1]) ++
        [σ.move (s ++ [u.1]) hc1 (heven_step s hs u.1)] := by
      simp [extend]
    rw [hcons]
    exact isBMChain_append_singleton hc1 (fun hne => σ.subset_last _ _ _ hne)
  have hcons' : ∀ t (ht : t ∈ pos') (k : ℕ) (hk : 2 * k < t.length),
      t[2 * k] = σ.move (t.take (2 * k)) (isBMChain_take (hchain' t ht) _)
        (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]; exact ⟨k, by omega⟩) := by
    rintro t ⟨s, hs, u, hu, rfl⟩ k hk
    have hlen_s : s.length = 2 * n + 1 := L.len_eq s hs
    have hlen_t : (extend s hs u).length = 2 * n + 3 := by
      simp [extend, hlen_s]
    by_cases hlt : 2 * k < s.length
    · have htake : (extend s hs u).take (2 * k) = s.take (2 * k) := by
        simp [extend, List.take_append_of_le_length (Nat.le_of_lt hlt)]
      have hget : (extend s hs u)[2 * k] = s[2 * k] := by
        simp [extend, List.getElem_append_left hlt]
      rw [hget, L.consistent s hs k hlt]
      have hcongr : ∀ (a b : List (BMOpen X)) (ca : IsBMChain a) (cb : IsBMChain b)
          (ea : Even a.length) (eb : Even b.length), a = b →
          σ.move a ca ea = σ.move b cb eb := by
        rintro a _ ca cb ea eb rfl
        rfl
      exact hcongr _ _ _ _ _ _ htake.symm
    · have hk_eq : k = n + 1 := by omega
      subst hk_eq
      have hidx : 2 * (n + 1) = s.length + 1 := by omega
      have htake : (extend s hs u).take (2 * (n + 1)) = s ++ [u.1] := by
        rw [hidx]
        simp [extend, List.take_append]
      have hget : (extend s hs u)[2 * (n + 1)] =
          σ.move (s ++ [u.1]) (isBMChain_append_singleton (L.isChain s hs) (fun _ => u.2.1))
            (heven_step s hs u.1) := by
        have hge : s.length ≤ 2 * (n + 1) := by omega
        have hsub : 2 * (n + 1) - (2 * n + 1) = 1 := by omega
        simp [extend, List.getElem_append_right hge, hlen_s, hsub]
      rw [hget]
      have hcongr : ∀ (a b : List (BMOpen X)) (ca : IsBMChain a) (cb : IsBMChain b)
          (ea : Even a.length) (eb : Even b.length), a = b →
          σ.move a ca ea = σ.move b cb eb := by
        rintro a _ ca cb ea eb rfl
        rfl
      exact hcongr _ _ _ _ _ _ htake.symm
  have hdisj' : ∀ t₁ (ht₁ : t₁ ∈ pos') t₂ (ht₂ : t₂ ∈ pos'), t₁ ≠ t₂ →
      Disjoint (t₁.getLast (by intro h; have := hlen' t₁ ht₁; simp [h] at this)).carrier
        (t₂.getLast (by intro h; have := hlen' t₂ ht₂; simp [h] at this)).carrier := by
    rintro t₁ ⟨s₁, hs₁, u₁, hu₁, rfl⟩ t₂ ⟨s₂, hs₂, u₂, hu₂, rfl⟩ hne
    by_cases hs : s₁ = s₂
    · subst hs
      have hune : u₁ ≠ u₂ := by
        intro heq
        subst heq
        exact hne rfl
      simpa [extend] using h𝒞_disj s₁ hs₁ u₁ hu₁ u₂ hu₂ hune
    · have hds := L.disjoint s₁ hs₁ s₂ hs₂ hs
      have hsub1 : ((extend s₁ hs₁ u₁).getLast (by simp [extend])).carrier ⊆
          (s₁.getLast (by intro h; have := L.len_eq s₁ hs₁; simp [h] at this)).carrier := by
        have h1 : ((extend s₁ hs₁ u₁).getLast (by simp [extend])).carrier ⊆ u₁.1.carrier := by
          have hσ := σ.subset_last (s₁ ++ [u₁.1])
            (isBMChain_append_singleton (L.isChain s₁ hs₁) (fun _ => u₁.2.1))
            (heven_step s₁ hs₁ u₁.1) (by simp)
          simpa [extend] using hσ
        exact h1.trans u₁.2.1
      have hsub2 : ((extend s₂ hs₂ u₂).getLast (by simp [extend])).carrier ⊆
          (s₂.getLast (by intro h; have := L.len_eq s₂ hs₂; simp [h] at this)).carrier := by
        have h2 : ((extend s₂ hs₂ u₂).getLast (by simp [extend])).carrier ⊆ u₂.1.carrier := by
          have hσ := σ.subset_last (s₂ ++ [u₂.1])
            (isBMChain_append_singleton (L.isChain s₂ hs₂) (fun _ => u₂.2.1))
            (heven_step s₂ hs₂ u₂.1) (by simp)
          simpa [extend] using hσ
        exact h2.trans u₂.2.1
      exact hds.mono hsub1 hsub2
  have hdense' : (σ.move [] isBMChain_nil Even.zero).carrier ⊆
      closure (⋃ (t : List (BMOpen X)) (ht : t ∈ pos'),
        (t.getLast (by intro h; have := hlen' t ht; simp [h] at this)).carrier) := by
    intro x hxU0
    rw [mem_closure_iff]
    intro G hG hxG
    obtain ⟨y, hyG, hyU⟩ := mem_closure_iff.mp (L.dense_in_U0 hxU0) G hG hxG
    rw [Set.mem_iUnion₂] at hyU
    obtain ⟨s, hs, hyW⟩ := hyU
    obtain ⟨z, hzG, hzR⟩ := mem_closure_iff.mp (h𝒞_dense s hs hyW) G hG hyG
    rw [Set.mem_iUnion₂] at hzR
    obtain ⟨u, hu, hz⟩ := hzR
    refine ⟨z, hzG, Set.mem_iUnion₂.mpr ⟨extend s hs u, ⟨s, hs, u, hu, rfl⟩, ?_⟩⟩
    simpa [extend] using hz
  have hball' : ∀ t (ht : t ∈ pos'), 0 < n + 1 →
      ∃ c : X, (t.getLast (by intro h; have := hlen' t ht; simp [h] at this)).carrier ⊆
        Metric.ball c r := by
    rintro t ⟨s, hs, u, _, rfl⟩ _
    obtain ⟨c, hc⟩ := u.2.2
    refine ⟨c, ?_⟩
    have hsub : ((extend s hs u).getLast (by simp [extend])).carrier ⊆ u.1.carrier := by
      have hσ := σ.subset_last (s ++ [u.1])
        (isBMChain_append_singleton (L.isChain s hs) (fun _ => u.2.1))
        (heven_step s hs u.1) (by simp)
      simpa [extend] using hσ
    exact hsub.trans hc
  refine ⟨⟨pos', hlen', hchain', hcons', hdisj', hdense', hball'⟩, ?_⟩
  rintro t ⟨s, hs, u, _, rfl⟩
  have htake : (extend s hs u).take (2 * n + 1) = s := by
    rw [← L.len_eq s hs]
    simp [extend]
  rw [htake]
  exact hs

/-- On any metric space `X`, if Player I has a winning strategy for `A` in the Banach–Mazur game,
then there is a nonempty open set `U` such that `U ∩ A` is meager (specifically, Player I's
opening move `U₀`). -/
theorem exists_isMeagre_inter_of_hasBMWinningI {A : Set X} (hI : HasBMWinningI A) :
    ∃ U : BMOpen X, IsMeagre (U.carrier ∩ A) := by
  obtain ⟨σ, hσ⟩ := hI
  classical
  let U₀ : BMOpen X := σ.move [] isBMChain_nil Even.zero
  refine ⟨U₀, ?_⟩
  let level : (n : ℕ) → MetricLevel X σ n := fun n =>
    Nat.rec (Classical.choice (metric_level_zero σ))
      (fun _ L => Classical.choose (metric_level_succ σ L)) n
  have hparent : ∀ n : ℕ, ∀ t ∈ (level (n + 1)).positions,
      t.take (2 * n + 1) ∈ (level n).positions :=
    fun n => Classical.choose_spec (metric_level_succ σ (level n))
  let W : ℕ → Set X := fun n =>
    ⋃ (s : List (BMOpen X)) (hs : s ∈ (level n).positions),
      (s.getLast (by intro h; have := (level n).len_eq s hs; simp [h] at this)).carrier
  have hW_open : ∀ n : ℕ, IsOpen (W n) := fun n =>
    isOpen_iUnion fun s => isOpen_iUnion fun hs =>
      (s.getLast (by intro h; have := (level n).len_eq s hs; simp [h] at this)).isOpen
  have hW_dense : ∀ n : ℕ, U₀.carrier ⊆ closure (W n) := fun n => (level n).dense_in_U0
  have hInter_sub : (⋂ n : ℕ, W n) ⊆ Aᶜ := by
    intro x hx
    have hmem : ∀ n : ℕ, ∃ s, ∃ hs : s ∈ (level n).positions,
        x ∈ (s.getLast (by intro h; have := (level n).len_eq s hs; simp [h] at this)).carrier := by
      intro n
      have hxn := Set.mem_iInter.mp hx n
      rw [Set.mem_iUnion₂] at hxn
      exact hxn
    choose pos hpos_mem hpos_x using hmem
    have hstep_take : ∀ n : ℕ, (pos (n + 1)).take (2 * n + 1) = pos n := by
      intro n
      let p' := (pos (n + 1)).take (2 * n + 1)
      have hp'_mem : p' ∈ (level n).positions := hparent n (pos (n + 1)) (hpos_mem (n + 1))
      have hp'_len : p'.length = 2 * n + 1 := (level n).len_eq p' hp'_mem
      have hx_p' : x ∈ (p'.getLast (by intro h; simp [h] at hp'_len)).carrier := by
        have hch := (level (n + 1)).isChain (pos (n + 1)) (hpos_mem (n + 1))
        have hlen1 := (level (n + 1)).len_eq (pos (n + 1)) (hpos_mem (n + 1))
        have hsub := isBMChain_antitone hch (i := 2 * n) (j := 2 * (n + 1))
          (by omega) (by omega)
        have hlast1 : (pos (n + 1)).getLast (by intro h; simp [h] at hlen1) =
            (pos (n + 1))[2 * (n + 1)]'(by omega) := by
          rw [List.getLast_eq_getElem]
          congr 1
          omega
        have hlast0 : p'.getLast (by intro h; simp [h] at hp'_len) =
            (pos (n + 1))[2 * n]'(by omega) := by
          rw [List.getLast_eq_getElem]
          have hidx : p'.length - 1 = 2 * n := by omega
          simp only [p', List.getElem_take]
          congr 1
        rw [hlast0]
        exact hsub (hlast1 ▸ hpos_x (n + 1))
      by_contra hne
      have hdisj := (level n).disjoint p' hp'_mem (pos n) (hpos_mem n) hne
      exact Set.disjoint_left.mp hdisj hx_p' (hpos_x n)
    have htake_le : ∀ {m n : ℕ}, m ≤ n → (pos n).take (2 * m + 1) = pos m := by
      intro m n hmn
      induction n with
      | zero =>
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
        subst hm0
        have hlen := (level 0).len_eq (pos 0) (hpos_mem 0)
        rw [← hlen, List.take_length]
      | succ n ih =>
        rcases eq_or_lt_of_le hmn with rfl | hlt
        · have hlen := (level (n + 1)).len_eq (pos (n + 1)) (hpos_mem (n + 1))
          rw [← hlen, List.take_length]
        · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
          have h1 : (pos (n + 1)).take (2 * m + 1) =
              ((pos (n + 1)).take (2 * n + 1)).take (2 * m + 1) := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [h1, hstep_take n, ih hle]
    let f : ℕ → BMOpen X := fun i =>
      (pos i)[i]'(by rw [(level i).len_eq (pos i) (hpos_mem i)]; omega)
    have hf_eq : ∀ (n i : ℕ) (hi : i < (pos n).length), (pos n)[i] = f i := by
      intro n i hi
      have hlen_n := (level n).len_eq (pos n) (hpos_mem n)
      have hlen_i := (level i).len_eq (pos i) (hpos_mem i)
      rcases le_total i n with hin | hni
      · have ht := htake_le hin
        have h1 : (pos i)[i]'(by omega) = ((pos n).take (2 * i + 1))[i]'(by simp [hlen_n]; omega) := by
          simp only [ht]
        rw [List.getElem_take] at h1
        exact h1.symm
      · have ht := htake_le hni
        have h1 : (pos n)[i] = ((pos i).take (2 * n + 1))[i]'(by simp [hlen_i]; omega) := by
          simp only [ht]
        rw [List.getElem_take] at h1
        exact h1
    have hprefix_pos : ∀ n : ℕ, prefixOf f (2 * n + 1) = pos n := by
      intro n
      apply List.ext_getElem
      · simp [(level n).len_eq (pos n) (hpos_mem n)]
      · intro i h1 h2
        rw [prefixOf_getElem]
        exact (hf_eq n i h2).symm
    have hf_anti : Antitone (fun n => (f n).carrier) := by
      intro i j hij
      have hch := (level j).isChain (pos j) (hpos_mem j)
      have hlen := (level j).len_eq (pos j) (hpos_mem j)
      have hj : j < (pos j).length := by omega
      have hi : i < (pos j).length := by omega
      have hsub := isBMChain_antitone hch hij hj
      rw [hf_eq j j hj, hf_eq j i hi] at hsub
      exact hsub
    have hf_cons : BMConsistentI σ f := by
      refine ⟨hf_anti, fun m hc hm => ?_⟩
      rcases hm with ⟨k, rfl⟩
      have hlen_k := (level k).len_eq (pos k) (hpos_mem k)
      have hk_lt : k + k < (pos k).length := by omega
      have h2k : 2 * k < (pos k).length := by omega
      have hstep := (level k).consistent (pos k) (hpos_mem k) k h2k
      have hget : (pos k)[2 * k]'h2k = f (k + k) := by
        simpa [two_mul] using hf_eq k (k + k) hk_lt
      have htake : (pos k).take (2 * k) = prefixOf f (k + k) := by
        rw [← hprefix_pos k, prefixOf_take f (by omega), two_mul]
      rw [← hget, hstep]
      have hcongr : ∀ (a b : List (BMOpen X)) (ca : IsBMChain a) (cb : IsBMChain b)
          (ea : Even a.length) (eb : Even b.length), a = b →
          σ.move a ca ea = σ.move b cb eb := by
        rintro a _ ca cb ea eb rfl
        rfl
      exact hcongr _ _ _ _ _ _ htake
    obtain ⟨τ, hτf⟩ := exists_bmPlay_eq_of_consistentI hf_cons
    obtain ⟨y, hy_inter, hy_notA⟩ := (isBMWinningI_iff_exists_not_mem A σ).mp hσ τ
    rw [hτf] at hy_inter
    have hy_eq_x : y = x := by
      apply eq_of_dist_eq_zero
      by_contra hne
      have hpos : 0 < dist y x := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
      have hball := (level (N + 1)).small_ball (pos (N + 1)) (hpos_mem (N + 1)) (Nat.succ_pos N)
      obtain ⟨c, hc⟩ := hball
      have hlen1 := (level (N + 1)).len_eq (pos (N + 1)) (hpos_mem (N + 1))
      have hlast : (pos (N + 1)).getLast (by intro h; simp [h] at hlen1) = f (2 * (N + 1)) := by
        rw [List.getLast_eq_getElem]
        have hidx : (pos (N + 1)).length - 1 = 2 * (N + 1) := by omega
        simpa [hidx] using hf_eq (N + 1) (2 * (N + 1)) (by omega)
      have hx_ball : x ∈ Metric.ball c (1 / (2 * ((N + 1 : ℕ) : ℝ))) := hc (hpos_x (N + 1))
      have hy_ball : y ∈ Metric.ball c (1 / (2 * ((N + 1 : ℕ) : ℝ))) := by
        apply hc
        rw [hlast]
        exact Set.mem_iInter.mp hy_inter (2 * (N + 1))
      have hdist : dist y x < 1 / ((N + 1 : ℕ) : ℝ) := by
        calc dist y x
            ≤ dist y c + dist c x := dist_triangle y c x
          _ = dist y c + dist x c := by rw [dist_comm c x]
          _ < 1 / (2 * ((N + 1 : ℕ) : ℝ)) + 1 / (2 * ((N + 1 : ℕ) : ℝ)) :=
              add_lt_add (Metric.mem_ball.mp hy_ball) (Metric.mem_ball.mp hx_ball)
          _ = 1 / ((N + 1 : ℕ) : ℝ) := by ring
      have hN' : 1 / ((N + 1 : ℕ) : ℝ) < dist y x := by simpa using hN
      linarith
    rwa [← hy_eq_x]
  have hsub_union : U₀.carrier ∩ A ⊆ ⋃ n : ℕ, (U₀.carrier \ W n) := by
    intro x ⟨hxU0, hxA⟩
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_sdiff, not_exists, not_and, not_not] at hnot
    exact hInter_sub (Set.mem_iInter.mpr fun n => hnot n hxU0) hxA
  have hmeag : IsMeagre (⋃ n : ℕ, (U₀.carrier \ W n)) :=
    isMeagre_iUnion fun n => (isNowhereDense_sdiff_of_dense_subset U₀.isOpen (hW_open n) (hW_dense n)).isMeagre
  exact hmeag.mono hsub_union

/-- On a complete metric space `X`, if there is a nonempty open set `U` with `IsMeagre (U ∩ A)`,
then Player I has a winning strategy for `A` in the Banach–Mazur game. -/
theorem hasBMWinningI_of_exists_isMeagre_inter [CompleteSpace X] {A : Set X}
    (h : ∃ U : BMOpen X, IsMeagre (U.carrier ∩ A)) : HasBMWinningI A := by
  obtain ⟨U₀, hU₀⟩ := h
  obtain ⟨E, hEc, hEnd, hEsub⟩ := exists_closed_isNowhereDense_cover_of_isMeagre hU₀
  classical
  have hball_exists : ∀ (V : BMOpen X) (k : ℕ),
      ∃ x : X, ∃ r : ℝ, 0 < r ∧ r ≤ 1 / ((k + 1 : ℕ) : ℝ) ∧
        Metric.closedBall x r ⊆ V.carrier \ E k := by
    intro V k
    have hdiff_ne : (V.carrier \ E k).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hsub : V.carrier ⊆ interior (closure (E k)) :=
        interior_maximal (hempty.trans subset_closure) V.isOpen
      rw [hEnd k] at hsub
      obtain ⟨x, hx⟩ := V.nonempty
      exact hsub hx
    obtain ⟨x, hx⟩ := hdiff_ne
    have hopen : IsOpen (V.carrier \ E k) := V.isOpen.sdiff (hEc k)
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen x hx
    let r : ℝ := min (ε / 2) (1 / ((k + 1 : ℕ) : ℝ))
    have hr_pos : 0 < r := lt_min (half_pos hε_pos) (by positivity)
    refine ⟨x, r, hr_pos, min_le_right _ _, ?_⟩
    exact (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos))).trans hε_sub
  let center : BMOpen X → ℕ → X := fun V k => Classical.choose (hball_exists V k)
  let rad : BMOpen X → ℕ → ℝ := fun V k => Classical.choose (Classical.choose_spec (hball_exists V k))
  have hspec : ∀ V k, 0 < rad V k ∧ rad V k ≤ 1 / ((k + 1 : ℕ) : ℝ) ∧
      Metric.closedBall (center V k) (rad V k) ⊆ V.carrier \ E k :=
    fun V k => Classical.choose_spec (Classical.choose_spec (hball_exists V k))
  let σ : BMStrategyI X :=
    { move := fun s _ _ =>
        match s with
        | [] => U₀
        | a :: t =>
          let V := (a :: t).getLast (List.cons_ne_nil a t)
          let k := (a :: t).length / 2 - 1
          ⟨Metric.ball (center V k) (rad V k), Metric.isOpen_ball,
            ⟨center V k, Metric.mem_ball_self (hspec V k).1⟩⟩
      subset_last := fun s _ _ hne => by
        cases s with
        | nil => exact False.elim (hne rfl)
        | cons a t =>
          let V := (a :: t).getLast (List.cons_ne_nil a t)
          let k := (a :: t).length / 2 - 1
          exact Metric.ball_subset_closedBall.trans ((hspec V k).2.2.trans Set.sdiff_subset) }
  have hσ_nil : ∀ hc hev, σ.move [] hc hev = U₀ := fun _ _ => rfl
  have hσ_cons : ∀ (s : List (BMOpen X)) hc hev (hne : s ≠ []),
      (σ.move s hc hev).carrier =
        Metric.ball (center (s.getLast hne) (s.length / 2 - 1))
          (rad (s.getLast hne) (s.length / 2 - 1)) := by
    rintro (_ | ⟨a, t⟩) _ _ hne
    · exact (hne rfl).elim
    · rfl
  refine ⟨σ, (isBMWinningI_iff_exists_not_mem A σ).mpr fun τ => ?_⟩
  let V : ℕ → BMOpen X := fun k => bmPlay σ τ (2 * k + 1)
  let xSeq : ℕ → X := fun k => center (V k) k
  let rSeq : ℕ → ℝ := fun k => rad (V k) k
  have hplay_even_succ : ∀ k : ℕ,
      (bmPlay σ τ (2 * (k + 1))).carrier = Metric.ball (xSeq k) (rSeq k) := by
    intro k
    have hev : Even (2 * (k + 1)) := ⟨k + 1, by omega⟩
    rw [bmPlay_even σ τ hev]
    have hne : prefixOf (bmPlay σ τ) (2 * (k + 1)) ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp at hlen
    rw [hσ_cons _ _ _ hne]
    have hk_eq : (prefixOf (bmPlay σ τ) (2 * (k + 1))).length / 2 - 1 = k := by
      simp only [prefixOf_length]
      omega
    have hlast : (prefixOf (bmPlay σ τ) (2 * (k + 1))).getLast hne = V k := by
      rw [List.getLast_eq_getElem]
      have hidx : (prefixOf (bmPlay σ τ) (2 * (k + 1))).length - 1 = 2 * k + 1 := by
        simp only [prefixOf_length]
        omega
      simp only [hidx, prefixOf_getElem, V]
    rw [hk_eq, hlast]
  have hxSeq_mem : ∀ {k m : ℕ}, k ≤ m → xSeq m ∈ Metric.closedBall (xSeq k) (rSeq k) := by
    intro k m hkm
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact Metric.mem_closedBall_self (le_of_lt (hspec (V k) k).1)
    · have hmem_V : xSeq m ∈ (V m).carrier :=
        ((hspec (V m) m).2.2 (Metric.mem_closedBall_self (le_of_lt (hspec (V m) m).1))).1
      have hle : 2 * (k + 1) ≤ 2 * m + 1 := by omega
      have hmem_U : xSeq m ∈ (bmPlay σ τ (2 * (k + 1))).carrier :=
        bmPlay_antitone σ τ hle hmem_V
      rw [hplay_even_succ k] at hmem_U
      exact Metric.ball_subset_closedBall hmem_U
  have hcauchy : CauchySeq xSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm' : dist (xSeq m) (xSeq N) ≤ rSeq N := Metric.mem_closedBall.mp (hxSeq_mem hm)
    have hn' : dist (xSeq n) (xSeq N) ≤ rSeq N := Metric.mem_closedBall.mp (hxSeq_mem hn)
    have hrle : rSeq N ≤ 1 / ((N + 1 : ℕ) : ℝ) := (hspec (V N) N).2.1
    calc dist (xSeq m) (xSeq n)
        ≤ dist (xSeq m) (xSeq N) + dist (xSeq N) (xSeq n) := dist_triangle _ _ _
      _ = dist (xSeq m) (xSeq N) + dist (xSeq n) (xSeq N) := by rw [dist_comm (xSeq N) (xSeq n)]
      _ ≤ rSeq N + rSeq N := add_le_add hm' hn'
      _ ≤ 1 / ((N + 1 : ℕ) : ℝ) + 1 / ((N + 1 : ℕ) : ℝ) := add_le_add hrle hrle
      _ < ε / 2 + ε / 2 := add_lt_add (by simpa using hN) (by simpa using hN)
      _ = ε := add_halves ε
  obtain ⟨x, hxLim⟩ := CompleteSpace.complete hcauchy
  have hx_closed : ∀ k : ℕ, x ∈ Metric.closedBall (xSeq k) (rSeq k) := by
    intro k
    refine Metric.isClosed_closedBall.mem_of_tendsto hxLim ?_
    exact Filter.eventually_atTop.mpr ⟨k, fun m hm => hxSeq_mem hm⟩
  have hx_inter : x ∈ bmInter (bmPlay σ τ) := by
    rw [bmInter_eq_iInter_odd]
    exact Set.mem_iInter.mpr fun k => ((hspec (V k) k).2.2 (hx_closed k)).1
  have hx_U0 : x ∈ U₀.carrier := by
    have h0 := Set.mem_iInter.mp hx_inter 0
    rw [bmPlay_even σ τ Even.zero] at h0
    have hcongr : ∀ (a b : List (BMOpen X)) (ca : IsBMChain a) (cb : IsBMChain b)
        (ea : Even a.length) (eb : Even b.length), a = b →
        σ.move a ca ea = σ.move b cb eb := by
      rintro a _ ca cb ea eb rfl
      rfl
    have heq0 : σ.move (prefixOf (bmPlay σ τ) 0) (bmPlay_prefix_isBMChain σ τ 0)
        (by simp) = U₀ := by
      rw [hcongr _ [] _ isBMChain_nil _ Even.zero (prefixOf_zero _), hσ_nil]
    rwa [heq0] at h0
  refine ⟨x, hx_inter, fun hxA => ?_⟩
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hEsub ⟨hx_U0, hxA⟩)
  exact ((hspec (V k) k).2.2 (hx_closed k)).2 hxk

/-- **Player-I Characterization in the Banach–Mazur Game** (Oxtoby 1957; Kechris, GTM 156,
Theorem 8.33(i)): on any complete metric space `X`, Player I has a winning strategy for `A`
(forcing `∃ x ∈ ⋂ n, V n, x ∉ A`) iff there is a nonempty open set `U` with `IsMeagre (U ∩ A)`. -/
theorem hasBMWinningI_iff_exists_isMeagre_inter [CompleteSpace X] (A : Set X) :
    HasBMWinningI A ↔ ∃ U : BMOpen X, IsMeagre (U.carrier ∩ A) :=
  ⟨exists_isMeagre_inter_of_hasBMWinningI, hasBMWinningI_of_exists_isMeagre_inter⟩

/-- **Banach–Mazur Determinacy of Baire-Measurable Sets** (Oxtoby 1957; Kechris, GTM 156,
Theorem 8.33): on any complete metric space `X`, every `BaireMeasurableSet` is determined in the
Banach–Mazur game. -/
theorem isBMDetermined_of_baireMeasurableSet [CompleteSpace X] {A : Set X}
    (hA : BaireMeasurableSet A) : IsBMDetermined A := by
  obtain ⟨O, hOo, hAO⟩ := hA.residualEq_isOpen
  have hAO' : { x : X | (x ∈ A) = (x ∈ O) } ∈ residual X := hAO
  by_cases hd : Dense O
  · right
    rw [hasBMWinningII_iff_mem_residual]
    have hOres : O ∈ residual X := residual_of_dense_open hOo hd
    refine Filter.mem_of_superset (Filter.inter_mem hOres hAO') ?_
    intro x ⟨hxO, hxeq⟩
    exact hxeq.mpr hxO
  · left
    rw [hasBMWinningI_iff_exists_isMeagre_inter]
    have hne : (closure O)ᶜ.Nonempty := by
      rw [Set.nonempty_compl]
      intro huniv
      exact hd (dense_iff_closure_eq.mpr huniv)
    refine ⟨⟨(closure O)ᶜ, isClosed_closure.isOpen_compl, hne⟩, ?_⟩
    have hmeag : IsMeagre { x : X | (x ∈ A) ≠ (x ∈ O) } := by
      show { x : X | (x ∈ A) ≠ (x ∈ O) }ᶜ ∈ residual X
      convert hAO' using 1
      ext x
      simp
    refine hmeag.mono ?_
    rintro x ⟨hxC, hxA⟩
    show (x ∈ A) ≠ (x ∈ O)
    intro hxeq
    have hxO : x ∈ O := hxeq.mp hxA
    exact hxC (subset_closure hxO)

/-- Corollary: on any complete metric space `X` equipped with its Borel σ-algebra, every Borel set
is determined in the Banach–Mazur game. -/
theorem isBMDetermined_of_measurableSet [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} (hA : MeasurableSet A) : IsBMDetermined A :=
  isBMDetermined_of_baireMeasurableSet hA.baireMeasurableSet

end MetricPlayerIAndDeterminacy

end TruthMines.Core.SetTheory.DescriptiveDeterminacy
