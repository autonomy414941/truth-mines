/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.List.OfFn
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.DiscreteQuotient
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Basic

/-!
# Infinite Two-Player Games and the Gale–Stewart Determinacy Theorem

This module formalizes infinite two-player perfect-information games on an arbitrary move type `α`
and proves the **Gale–Stewart Determinacy Theorem** (Gale & Stewart 1953; Kechris, *Classical
Descriptive Set Theory*, GTM 156, §20.A, Theorem 20.1):

- `StrategyI`, `StrategyII`: strategies for Players I and II mapping even- and odd-length finite
  move histories `List α` to moves in `α`.
- `play`, `ConsistentI`, `ConsistentII`: the infinite play `ℕ → α` determined by a pair of
  strategies and its characterization via prefix consistency.
- `IsWinningStrategyI`, `IsWinningStrategyII`, `HasWinningStrategyI`, `HasWinningStrategyII`,
  `IsDetermined`, `not_both_winning`: winning strategies, determinacy, and mutual exclusivity.
- `concatPlay`, `shiftSet`, `hasWinningStrategyI_iff_exists_hasWinningStrategyII_shiftCompl`,
  `hasWinningStrategyII_iff_forall_hasWinningStrategyI_shiftCompl`,
  `isDetermined_of_forall_shiftCompl`: subgame shifts and Player I / Player II duality.
- `HasWinningStrategyIFrom`, `HasWinningStrategyIIFrom`, `IsDeterminedFrom`: position-based
  subgame winning predicates from an arbitrary finite history `p : List α`.
- `gale_stewart_open`, `gale_stewart_closed`, `gale_stewart_of_isOpen_or_isClosed`,
  `gale_stewart_from_open`, `gale_stewart_from_closed`: Gale–Stewart determinacy for all open and
  all closed payoff sets in `ℕ → α` (with the product of the discrete topology on `α`, requiring no
  countability or nonemptiness hypothesis on `α`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.SetTheory.DescriptiveDeterminacy

private theorem odd_of_even_succ {n : ℕ} (h : Even (n + 1)) : Odd n :=
  Nat.not_even_iff_odd.mp (Nat.even_add_one.mp h)

private theorem even_of_odd_succ {n : ℕ} (h : Odd (n + 1)) : Even n :=
  Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp h)

private theorem odd_of_even_add_odd {m n : ℕ} (hm : Even m) (h : Odd (m + n)) : Odd n := by
  rcases hm with ⟨a, rfl⟩
  rcases h with ⟨b, hb⟩
  exact ⟨b - a, by omega⟩

private theorem odd_of_odd_add_even {m n : ℕ} (hm : Odd m) (h : Even (m + n)) : Odd n := by
  rcases hm with ⟨a, rfl⟩
  rcases h with ⟨b, hb⟩
  exact ⟨b - a - 1, by omega⟩

private theorem even_of_odd_add_odd {m n : ℕ} (hm : Odd m) (h : Odd (m + n)) : Even n := by
  rcases hm with ⟨a, rfl⟩
  rcases h with ⟨b, hb⟩
  exact ⟨b - a, by omega⟩

section GameDefinitions

variable {α : Type*}

/-- A strategy for Player I maps every even-length finite move history to Player I's next move. -/
abbrev StrategyI (α : Type*) := { s : List α // Even s.length } → α

/-- A strategy for Player II maps every odd-length finite move history to Player II's next move. -/
abbrev StrategyII (α : Type*) := { s : List α // Odd s.length } → α

/-- The length-`n` finite prefix of an infinite play `x : ℕ → α`. -/
def prefixOf (x : ℕ → α) (n : ℕ) : List α :=
  List.ofFn (fun i : Fin n => x i)

@[simp]
theorem prefixOf_length (x : ℕ → α) (n : ℕ) : (prefixOf x n).length = n := by
  simp [prefixOf]

@[simp]
theorem prefixOf_zero (x : ℕ → α) : prefixOf x 0 = [] := by
  simp [prefixOf]

theorem prefixOf_getElem (x : ℕ → α) (n i : ℕ) (hi : i < (prefixOf x n).length) :
    (prefixOf x n)[i] = x i := by
  simp [prefixOf]

theorem prefixOf_succ (x : ℕ → α) (n : ℕ) :
    prefixOf x (n + 1) = prefixOf x n ++ [x n] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h1' : i < n + 1 := by simpa using h1
    rw [prefixOf_getElem]
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi), prefixOf_getElem]
    · have heq : i = n := by omega
      subst heq
      rw [List.getElem_append_right (by simp)]
      simp

theorem prefixOf_take (x : ℕ → α) {m n : ℕ} (hmn : m ≤ n) :
    (prefixOf x n).take m = prefixOf x m := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hmn]
  · intro i h1 h2
    simp [prefixOf]

theorem prefixOf_eq_iff (x y : ℕ → α) (n : ℕ) :
    prefixOf x n = prefixOf y n ↔ ∀ i < n, x i = y i := by
  constructor
  · intro h i hi
    have hget := congrArg (fun l : List α => l[i]?) h
    simpa [prefixOf, hi] using hget
  · intro h
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [prefixOf_length] at h1
      simp [prefixOf, h i h1]

/-- Helper constructing the length-`n` prefix of the play determined by `σ` against `τ`. -/
noncomputable def playPrefix (σ : StrategyI α) (τ : StrategyII α) :
    (n : ℕ) → { s : List α // s.length = n }
  | 0 => ⟨[], rfl⟩
  | n + 1 =>
    let prev := playPrefix σ τ n
    if h : Even n then
      ⟨prev.1 ++ [σ ⟨prev.1, prev.2.symm ▸ h⟩], by simp [prev.2]⟩
    else
      ⟨prev.1 ++ [τ ⟨prev.1, prev.2.symm ▸ Nat.not_even_iff_odd.mp h⟩], by simp [prev.2]⟩

/-- The infinite play `ℕ → α` produced when Player I follows `σ` and Player II follows `τ`. -/
noncomputable def play (σ : StrategyI α) (τ : StrategyII α) (n : ℕ) : α :=
  let prev := playPrefix σ τ n
  if h : Even n then
    σ ⟨prev.1, prev.2.symm ▸ h⟩
  else
    τ ⟨prev.1, prev.2.symm ▸ Nat.not_even_iff_odd.mp h⟩

theorem playPrefix_succ_val (σ : StrategyI α) (τ : StrategyII α) (n : ℕ) :
    (playPrefix σ τ (n + 1)).1 = (playPrefix σ τ n).1 ++ [play σ τ n] := by
  by_cases h : Even n
  · simp [playPrefix, play, h]
  · simp [playPrefix, play, h]

theorem playPrefix_eq_prefixOf (σ : StrategyI α) (τ : StrategyII α) (n : ℕ) :
    (playPrefix σ τ n).1 = prefixOf (play σ τ) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [playPrefix_succ_val, ih, prefixOf_succ]

theorem play_even (σ : StrategyI α) (τ : StrategyII α) {n : ℕ} (hn : Even n) :
    play σ τ n = σ ⟨prefixOf (play σ τ) n, by simpa using hn⟩ := by
  unfold play
  rw [dite_eq_left hn]
  exact congrArg σ (Subtype.ext (playPrefix_eq_prefixOf σ τ n))

theorem play_odd (σ : StrategyI α) (τ : StrategyII α) {n : ℕ} (hn : Odd n) :
    play σ τ n = τ ⟨prefixOf (play σ τ) n, by simpa using hn⟩ := by
  unfold play
  rw [dite_eq_right (Nat.not_even_iff_odd.mpr hn)]
  exact congrArg τ (Subtype.ext (playPrefix_eq_prefixOf σ τ n))

/-- A play `x` is consistent with Player I's strategy `σ` if every even move agrees with `σ`. -/
def ConsistentI (σ : StrategyI α) (x : ℕ → α) : Prop :=
  ∀ n : ℕ, ∀ hn : Even n, x n = σ ⟨prefixOf x n, by simpa using hn⟩

/-- A play `x` is consistent with Player II's strategy `τ` if every odd move agrees with `τ`. -/
def ConsistentII (τ : StrategyII α) (x : ℕ → α) : Prop :=
  ∀ n : ℕ, ∀ hn : Odd n, x n = τ ⟨prefixOf x n, by simpa using hn⟩

theorem play_consistentI (σ : StrategyI α) (τ : StrategyII α) :
    ConsistentI σ (play σ τ) :=
  fun _ hn => play_even σ τ hn

theorem play_consistentII (σ : StrategyI α) (τ : StrategyII α) :
    ConsistentII τ (play σ τ) :=
  fun _ hn => play_odd σ τ hn

theorem play_eq_of_consistent {σ : StrategyI α} {τ : StrategyII α} {x : ℕ → α}
    (hI : ConsistentI σ x) (hII : ConsistentII τ x) : play σ τ = x := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hpref : prefixOf (play σ τ) n = prefixOf x n :=
      (prefixOf_eq_iff _ _ n).mpr (fun i hi => ih i hi)
    by_cases hn : Even n
    · rw [play_even σ τ hn, hI n hn]
      exact congrArg σ (Subtype.ext hpref)
    · have ho : Odd n := Nat.not_even_iff_odd.mp hn
      rw [play_odd σ τ ho, hII n ho]
      exact congrArg τ (Subtype.ext hpref)

theorem exists_play_eq_of_consistentI {σ : StrategyI α} {x : ℕ → α}
    (hx : ConsistentI σ x) : ∃ τ : StrategyII α, play σ τ = x := by
  refine ⟨fun s => x s.1.length, play_eq_of_consistent hx ?_⟩
  intro n hn
  simp

theorem exists_play_eq_of_consistentII {τ : StrategyII α} {x : ℕ → α}
    (hx : ConsistentII τ x) : ∃ σ : StrategyI α, play σ τ = x := by
  refine ⟨fun s => x s.1.length, play_eq_of_consistent ?_ hx⟩
  intro n hn
  simp

/-- `σ` is a winning strategy for Player I in the game with payoff set `A`. -/
def IsWinningStrategyI (A : Set (ℕ → α)) (σ : StrategyI α) : Prop :=
  ∀ τ : StrategyII α, play σ τ ∈ A

/-- `τ` is a winning strategy for Player II in the game with payoff set `A`. -/
def IsWinningStrategyII (A : Set (ℕ → α)) (τ : StrategyII α) : Prop :=
  ∀ σ : StrategyI α, play σ τ ∉ A

/-- Player I has a winning strategy in the game with payoff set `A`. -/
def HasWinningStrategyI (A : Set (ℕ → α)) : Prop :=
  ∃ σ : StrategyI α, IsWinningStrategyI A σ

/-- Player II has a winning strategy in the game with payoff set `A`. -/
def HasWinningStrategyII (A : Set (ℕ → α)) : Prop :=
  ∃ τ : StrategyII α, IsWinningStrategyII A τ

/-- The game with payoff set `A` is determined if one of the two players has a winning strategy. -/
def IsDetermined (A : Set (ℕ → α)) : Prop :=
  HasWinningStrategyI A ∨ HasWinningStrategyII A

theorem isWinningStrategyI_iff_consistentI (A : Set (ℕ → α)) (σ : StrategyI α) :
    IsWinningStrategyI A σ ↔ ∀ x : ℕ → α, ConsistentI σ x → x ∈ A := by
  constructor
  · intro h x hx
    obtain ⟨τ, rfl⟩ := exists_play_eq_of_consistentI hx
    exact h τ
  · intro h τ
    exact h (play σ τ) (play_consistentI σ τ)

theorem isWinningStrategyII_iff_consistentII (A : Set (ℕ → α)) (τ : StrategyII α) :
    IsWinningStrategyII A τ ↔ ∀ x : ℕ → α, ConsistentII τ x → x ∉ A := by
  constructor
  · intro h x hx
    obtain ⟨σ, rfl⟩ := exists_play_eq_of_consistentII hx
    exact h σ
  · intro h σ
    exact h (play σ τ) (play_consistentII σ τ)

theorem not_both_winning (A : Set (ℕ → α)) :
    ¬ (HasWinningStrategyI A ∧ HasWinningStrategyII A) := by
  rintro ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩
  exact hτ σ (hσ τ)

theorem hasWinningStrategyII_of_isEmpty [IsEmpty α] (A : Set (ℕ → α)) :
    HasWinningStrategyII A := by
  refine ⟨fun s => ?_, fun σ => ?_⟩
  · cases hs : s.1 with
    | nil =>
      have h := s.2
      simp [hs] at h
    | cons a _ => exact isEmptyElim a
  · exact isEmptyElim (σ ⟨[], Even.zero⟩)

theorem isDetermined_of_isEmpty [IsEmpty α] (A : Set (ℕ → α)) : IsDetermined A :=
  Or.inr (hasWinningStrategyII_of_isEmpty A)

end GameDefinitions

section SubgamesAndDuality

variable {α : Type*}

/-- Concatenate a finite prefix `p` with an infinite suffix `x`. -/
def concatPlay (p : List α) (x : ℕ → α) (n : ℕ) : α :=
  if h : n < p.length then p[n] else x (n - p.length)

/-- The payoff set obtained by shifting `A` past a finite prefix `p`. -/
def shiftSet (p : List α) (A : Set (ℕ → α)) : Set (ℕ → α) :=
  { x | concatPlay p x ∈ A }

theorem concatPlay_lt (p : List α) (x : ℕ → α) {n : ℕ} (hn : n < p.length) :
    concatPlay p x n = p[n] :=
  dite_eq_left hn

theorem concatPlay_ge (p : List α) (x : ℕ → α) {n : ℕ} (hn : p.length ≤ n) :
    concatPlay p x n = x (n - p.length) :=
  dite_eq_right (Nat.not_lt.mpr hn)

theorem concatPlay_add (p : List α) (x : ℕ → α) (k : ℕ) :
    concatPlay p x (p.length + k) = x k := by
  rw [concatPlay_ge p x (Nat.le_add_right _ _)]
  simp

theorem concatPlay_nil (x : ℕ → α) : concatPlay [] x = x := by
  funext n
  simp [concatPlay]

theorem concatPlay_cons_zero (a : α) (x : ℕ → α) : concatPlay [a] x 0 = a := by
  simp [concatPlay]

theorem concatPlay_cons_succ (a : α) (x : ℕ → α) (n : ℕ) :
    concatPlay [a] x (n + 1) = x n := by
  simp [concatPlay]

theorem prefixOf_concatPlay_self (p : List α) (x : ℕ → α) :
    prefixOf (concatPlay p x) p.length = p := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [prefixOf_length] at h1
    rw [prefixOf_getElem, concatPlay_lt p x h1]

theorem prefixOf_concatPlay_add (p : List α) (x : ℕ → α) (k : ℕ) :
    prefixOf (concatPlay p x) (p.length + k) = p ++ prefixOf x k := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [prefixOf_getElem]
    by_cases hi : i < p.length
    · rw [concatPlay_lt p x hi, List.getElem_append_left hi]
    · have hge : p.length ≤ i := Nat.le_of_not_lt hi
      rw [concatPlay_ge p x hge, List.getElem_append_right hge, prefixOf_getElem]

theorem prefixOf_concatPlay_cons (a : α) (x : ℕ → α) (k : ℕ) :
    prefixOf (concatPlay [a] x) (k + 1) = a :: prefixOf x k := by
  have h := prefixOf_concatPlay_add [a] x k
  simpa [Nat.add_comm] using h

theorem concatPlay_prefixOf_shift (x : ℕ → α) (m : ℕ) :
    concatPlay (prefixOf x m) (fun k => x (m + k)) = x := by
  funext n
  by_cases hn : n < m
  · have hlt : n < (prefixOf x m).length := by simpa using hn
    rw [concatPlay_lt _ _ hlt, prefixOf_getElem]
  · have hge : (prefixOf x m).length ≤ n := by simpa using Nat.le_of_not_lt hn
    rw [concatPlay_ge _ _ hge]
    simp [Nat.add_sub_cancel' (Nat.le_of_not_lt hn)]

theorem continuous_concatPlay [TopologicalSpace α] (p : List α) :
    Continuous (concatPlay p) := by
  rw [continuous_pi_iff]
  intro n
  by_cases hn : n < p.length
  · have heq : (fun x : ℕ → α => concatPlay p x n) = fun _ => p[n] := by
      funext x
      exact concatPlay_lt p x hn
    rw [heq]
    exact continuous_const
  · have hge : p.length ≤ n := Nat.le_of_not_lt hn
    have heq : (fun x : ℕ → α => concatPlay p x n) = fun x => x (n - p.length) := by
      funext x
      exact concatPlay_ge p x hge
    rw [heq]
    exact continuous_apply (n - p.length)

/-- Player I wins `A` iff there is a first move `a` from which Player II wins the shifted
complement `{ y | concatPlay [a] y ∉ A }`. -/
theorem hasWinningStrategyI_iff_exists_hasWinningStrategyII_shiftCompl (A : Set (ℕ → α)) :
    HasWinningStrategyI A ↔ ∃ a : α, HasWinningStrategyII { y | concatPlay [a] y ∉ A } := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [isWinningStrategyI_iff_consistentI] at hσ
    let a : α := σ ⟨[], Even.zero⟩
    refine ⟨a, fun s => σ ⟨a :: s.1, by simpa using s.2.add_one⟩, ?_⟩
    rw [isWinningStrategyII_iff_consistentII]
    intro y hy hmem
    have hcons : ConsistentI σ (concatPlay [a] y) := by
      intro n hn
      cases n with
      | zero =>
        simp [concatPlay_cons_zero, a]
      | succ k =>
        have hk : Odd k := odd_of_even_succ hn
        have hstep := hy k hk
        rw [concatPlay_cons_succ, hstep]
        exact congrArg σ (Subtype.ext (prefixOf_concatPlay_cons a y k).symm)
    exact hmem (hσ (concatPlay [a] y) hcons)
  · rintro ⟨a, τ, hτ⟩
    rw [isWinningStrategyII_iff_consistentII] at hτ
    let σ : StrategyI α := fun s =>
      match hs : s.1 with
      | [] => a
      | _ :: t =>
        τ ⟨t, by
          have h := s.2
          simp only [hs, List.length_cons] at h
          exact odd_of_even_succ h⟩
    refine ⟨σ, ?_⟩
    rw [isWinningStrategyI_iff_consistentI]
    intro x hx
    have hx0 : x 0 = a := by
      have h0 := hx 0 Even.zero
      simpa [σ] using h0
    let y : ℕ → α := fun k => x (k + 1)
    have hxy : concatPlay [a] y = x := by
      funext n
      cases n with
      | zero => simpa [concatPlay_cons_zero] using hx0.symm
      | succ k => simp [concatPlay_cons_succ, y]
    have hcons : ConsistentII τ y := by
      intro k hk
      have hev : Even (k + 1) := hk.add_one
      have hstep := hx (k + 1) hev
      have hpref : prefixOf x (k + 1) = a :: prefixOf y k := by
        rw [← hxy, prefixOf_concatPlay_cons]
      have hstep' : x (k + 1) = σ ⟨a :: prefixOf y k, by simpa using hev⟩ := by
        have hsub : (⟨prefixOf x (k + 1), by simpa using hev⟩ : { s : List α // Even s.length }) =
            ⟨a :: prefixOf y k, by simpa using hev⟩ := Subtype.ext hpref
        rw [hstep, hsub]
      simpa [y, σ] using hstep'
    have hnot := hτ y hcons
    simp only [Set.mem_ofPred_eq, not_not] at hnot
    rwa [hxy] at hnot

/-- Player II wins `A` iff after every first move `a`, Player I wins the shifted complement
`{ y | concatPlay [a] y ∉ A }`. -/
theorem hasWinningStrategyII_iff_forall_hasWinningStrategyI_shiftCompl (A : Set (ℕ → α)) :
    HasWinningStrategyII A ↔ ∀ a : α, HasWinningStrategyI { y | concatPlay [a] y ∉ A } := by
  constructor
  · rintro ⟨τ, hτ⟩ a
    rw [isWinningStrategyII_iff_consistentII] at hτ
    refine ⟨fun s => τ ⟨a :: s.1, by simpa using s.2.add_one⟩, ?_⟩
    rw [isWinningStrategyI_iff_consistentI]
    intro y hy
    have hcons : ConsistentII τ (concatPlay [a] y) := by
      intro n hn
      cases n with
      | zero => simp at hn
      | succ k =>
        have hk : Even k := even_of_odd_succ hn
        have hstep := hy k hk
        rw [concatPlay_cons_succ, hstep]
        exact congrArg τ (Subtype.ext (prefixOf_concatPlay_cons a y k).symm)
    exact hτ (concatPlay [a] y) hcons
  · intro hall
    choose σ hσ using hall
    have hσ' : ∀ a x, ConsistentI (σ a) x → concatPlay [a] x ∉ A := fun a =>
      (isWinningStrategyI_iff_consistentI _ _).mp (hσ a)
    let τ : StrategyII α := fun s =>
      match hs : s.1 with
      | [] => False.elim (by have h := s.2; simp [hs] at h)
      | a :: t =>
        σ a ⟨t, by
          have h := s.2
          simp only [hs, List.length_cons] at h
          exact even_of_odd_succ h⟩
    refine ⟨τ, ?_⟩
    rw [isWinningStrategyII_iff_consistentII]
    intro x hx
    let a : α := x 0
    let y : ℕ → α := fun k => x (k + 1)
    have hxy : concatPlay [a] y = x := by
      funext n
      cases n with
      | zero => simp [concatPlay_cons_zero, a]
      | succ k => simp [concatPlay_cons_succ, y]
    have hcons : ConsistentI (σ a) y := by
      intro k hk
      have hod : Odd (k + 1) := hk.add_one
      have hstep := hx (k + 1) hod
      have hpref : prefixOf x (k + 1) = a :: prefixOf y k := by
        rw [← hxy, prefixOf_concatPlay_cons]
      have hstep' : x (k + 1) = τ ⟨a :: prefixOf y k, by simpa using hod⟩ := by
        have hsub : (⟨prefixOf x (k + 1), by simpa using hod⟩ : { s : List α // Odd s.length }) =
            ⟨a :: prefixOf y k, by simpa using hod⟩ := Subtype.ext hpref
        rw [hstep, hsub]
      simpa [y, τ] using hstep'
    have hnot := hσ' a y hcons
    rwa [hxy] at hnot

/-- Duality principle: if every one-move shifted complement game `{ y | concatPlay [a] y ∉ A }`
is determined, then `A` is determined. -/
theorem isDetermined_of_forall_shiftCompl {A : Set (ℕ → α)}
    (h : ∀ a : α, IsDetermined { y | concatPlay [a] y ∉ A }) : IsDetermined A := by
  by_cases hII : ∀ a : α, HasWinningStrategyI { y | concatPlay [a] y ∉ A }
  · exact Or.inr ((hasWinningStrategyII_iff_forall_hasWinningStrategyI_shiftCompl A).mpr hII)
  · push Not at hII
    obtain ⟨a, ha⟩ := hII
    have h2 : HasWinningStrategyII { y | concatPlay [a] y ∉ A } :=
      (h a).resolve_left ha
    exact Or.inl ((hasWinningStrategyI_iff_exists_hasWinningStrategyII_shiftCompl A).mpr ⟨a, h2⟩)

/-- A play `x` starting from prefix `p` is consistent with Player I's strategy `σ` if it begins
with `p` and follows `σ` on all even turns `n ≥ p.length`. -/
def ConsistentIFrom (p : List α) (σ : StrategyI α) (x : ℕ → α) : Prop :=
  prefixOf x p.length = p ∧
    ∀ n : ℕ, p.length ≤ n → ∀ hn : Even n, x n = σ ⟨prefixOf x n, by simpa using hn⟩

/-- A play `x` starting from prefix `p` is consistent with Player II's strategy `τ` if it begins
with `p` and follows `τ` on all odd turns `n ≥ p.length`. -/
def ConsistentIIFrom (p : List α) (τ : StrategyII α) (x : ℕ → α) : Prop :=
  prefixOf x p.length = p ∧
    ∀ n : ℕ, p.length ≤ n → ∀ hn : Odd n, x n = τ ⟨prefixOf x n, by simpa using hn⟩

/-- `σ` is a winning strategy for Player I for `A` starting from position `p`. -/
def IsWinningStrategyIFrom (p : List α) (A : Set (ℕ → α)) (σ : StrategyI α) : Prop :=
  ∀ x : ℕ → α, ConsistentIFrom p σ x → x ∈ A

/-- `τ` is a winning strategy for Player II for `A` starting from position `p`. -/
def IsWinningStrategyIIFrom (p : List α) (A : Set (ℕ → α)) (τ : StrategyII α) : Prop :=
  ∀ x : ℕ → α, ConsistentIIFrom p τ x → x ∉ A

/-- Player I has a winning strategy for `A` from position `p`. -/
def HasWinningStrategyIFrom (p : List α) (A : Set (ℕ → α)) : Prop :=
  ∃ σ : StrategyI α, IsWinningStrategyIFrom p A σ

/-- Player II has a winning strategy for `A` from position `p`. -/
def HasWinningStrategyIIFrom (p : List α) (A : Set (ℕ → α)) : Prop :=
  ∃ τ : StrategyII α, IsWinningStrategyIIFrom p A τ

/-- The subgame from position `p` with payoff set `A` is determined. -/
def IsDeterminedFrom (p : List α) (A : Set (ℕ → α)) : Prop :=
  HasWinningStrategyIFrom p A ∨ HasWinningStrategyIIFrom p A

theorem consistentIFrom_nil (σ : StrategyI α) (x : ℕ → α) :
    ConsistentIFrom [] σ x ↔ ConsistentI σ x := by
  simp [ConsistentIFrom, ConsistentI]

theorem consistentIIFrom_nil (τ : StrategyII α) (x : ℕ → α) :
    ConsistentIIFrom [] τ x ↔ ConsistentII τ x := by
  simp [ConsistentIIFrom, ConsistentII]

theorem hasWinningStrategyIFrom_nil (A : Set (ℕ → α)) :
    HasWinningStrategyIFrom [] A ↔ HasWinningStrategyI A := by
  simp [HasWinningStrategyIFrom, HasWinningStrategyI, IsWinningStrategyIFrom,
    isWinningStrategyI_iff_consistentI, consistentIFrom_nil]

theorem hasWinningStrategyIIFrom_nil (A : Set (ℕ → α)) :
    HasWinningStrategyIIFrom [] A ↔ HasWinningStrategyII A := by
  simp [HasWinningStrategyIIFrom, HasWinningStrategyII, IsWinningStrategyIIFrom,
    isWinningStrategyII_iff_consistentII, consistentIIFrom_nil]

theorem isDeterminedFrom_nil (A : Set (ℕ → α)) :
    IsDeterminedFrom [] A ↔ IsDetermined A := by
  simp [IsDeterminedFrom, IsDetermined, hasWinningStrategyIFrom_nil, hasWinningStrategyIIFrom_nil]

theorem hasWinningStrategyIFrom_of_even_step {p : List α} {A : Set (ℕ → α)} {a : α}
    (hp : Even p.length) (h : HasWinningStrategyIFrom (p ++ [a]) A) :
    HasWinningStrategyIFrom p A := by
  obtain ⟨σ, hσ⟩ := h
  classical
  let σ' : StrategyI α := fun s =>
    if s.1 = p then a else σ s
  refine ⟨σ', fun x hx => ?_⟩
  have hxa : x p.length = a := by
    have hstep := hx.2 p.length le_rfl hp
    simpa [σ', hx.1] using hstep
  have hpref : prefixOf x (p ++ [a]).length = p ++ [a] := by
    simp [prefixOf_succ, hx.1, hxa]
  refine hσ x ⟨hpref, fun n hn hev => ?_⟩
  have hgt : p.length < n := by
    simp only [List.length_append, List.length_singleton] at hn
    omega
  have hne : prefixOf x n ≠ p := by
    intro heq
    have hlen := congrArg List.length heq
    simp at hlen
    omega
  have hstep := hx.2 n (Nat.le_of_lt hgt) hev
  simpa [σ', hne] using hstep

theorem hasWinningStrategyIFrom_of_odd_forall {p : List α} {A : Set (ℕ → α)}
    (hp : Odd p.length) (h : ∀ a : α, HasWinningStrategyIFrom (p ++ [a]) A) :
    HasWinningStrategyIFrom p A := by
  choose σ hσ using h
  have hpne : p ≠ [] := by
    intro hempty
    simp [hempty] at hp
  let fallback : α := p.head hpne
  let σ' : StrategyI α := fun s =>
    if hlt : p.length < s.1.length then
      σ (s.1[p.length]'hlt) s
    else
      fallback
  refine ⟨σ', fun x hx => ?_⟩
  let a : α := x p.length
  have hpref : prefixOf x (p ++ [a]).length = p ++ [a] := by
    simp [prefixOf_succ, hx.1, a]
  refine hσ a x ⟨hpref, fun n hn hev => ?_⟩
  have hgt : p.length < n := by
    simp only [List.length_append, List.length_singleton] at hn
    omega
  have hstep := hx.2 n (Nat.le_of_lt hgt) hev
  have hlt : p.length < (prefixOf x n).length := by simpa using hgt
  have hget : (prefixOf x n)[p.length]'hlt = a := by
    simp [prefixOf, a]
  rw [hstep]
  simp only [σ', dite_eq_left hlt, hget]

/-- Even-length position shift for Player I: winning from `p` equals winning `shiftSet p A`. -/
theorem hasWinningStrategyIFrom_iff_even {p : List α} (hp : Even p.length) (A : Set (ℕ → α)) :
    HasWinningStrategyIFrom p A ↔ HasWinningStrategyI (shiftSet p A) := by
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    constructor
    · rintro ⟨σ, hσ⟩
      let σ' : StrategyI α := fun s =>
        σ ⟨p ++ s.1, by simpa using hp.add s.2⟩
      refine ⟨σ', (isWinningStrategyI_iff_consistentI _ _).mpr fun y hy => ?_⟩
      apply hσ (concatPlay p y)
      refine ⟨prefixOf_concatPlay_self p y, fun n hn hev => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hk : Even k := (Nat.even_add.mp hev).mp hp
      have hstep := hy k hk
      rw [concatPlay_add, hstep]
      exact congrArg σ (Subtype.ext (prefixOf_concatPlay_add p y k).symm)
    · rintro ⟨σ, hσ⟩
      rw [isWinningStrategyI_iff_consistentI] at hσ
      let σ' : StrategyI α := fun s =>
        if hlen : p.length ≤ s.1.length then
          σ ⟨s.1.drop p.length, by
            have hsub : s.1.length = p.length + (s.1.drop p.length).length := by
              simp [Nat.add_sub_of_le hlen]
            have hev := s.2
            rw [hsub] at hev
            exact (Nat.even_add.mp hev).mp hp⟩
        else
          a₀
      refine ⟨σ', fun x hx => ?_⟩
      let y : ℕ → α := fun k => x (p.length + k)
      have hxy : concatPlay p y = x := by
        rw [← hx.1]
        simpa [y] using concatPlay_prefixOf_shift x p.length
      have hy : ConsistentI σ y := by
        intro k hk
        have hev : Even (p.length + k) := hp.add hk
        have hstep := hx.2 (p.length + k) (Nat.le_add_right _ _) hev
        have hdrop : (prefixOf x (p.length + k)).drop p.length = prefixOf y k := by
          rw [← hxy, prefixOf_concatPlay_add, List.drop_left]
        have hlen : p.length ≤ (prefixOf x (p.length + k)).length := by simp
        rw [show y k = x (p.length + k) from rfl, hstep]
        simp only [σ', dite_eq_left hlen]
        exact congrArg σ (Subtype.ext hdrop)
      have hmem := hσ y hy
      simpa [shiftSet, hxy] using hmem
  · have hEmpty : IsEmpty α := not_nonempty_iff.mp hne
    have hnil : p = [] := by
      cases p with
      | nil => rfl
      | cons a _ => exact (hEmpty.false a).elim
    subst hnil
    have hsh : shiftSet [] A = A := by ext x; simp [shiftSet, concatPlay_nil]
    rw [hsh, hasWinningStrategyIFrom_nil]

/-- Even-length position shift for Player II: winning from `p` equals winning `shiftSet p A`. -/
theorem hasWinningStrategyIIFrom_iff_even {p : List α} (hp : Even p.length) (A : Set (ℕ → α)) :
    HasWinningStrategyIIFrom p A ↔ HasWinningStrategyII (shiftSet p A) := by
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    constructor
    · rintro ⟨τ, hτ⟩
      let τ' : StrategyII α := fun s =>
        τ ⟨p ++ s.1, by simpa using hp.add_odd s.2⟩
      refine ⟨τ', (isWinningStrategyII_iff_consistentII _ _).mpr fun y hy => ?_⟩
      apply hτ (concatPlay p y)
      refine ⟨prefixOf_concatPlay_self p y, fun n hn hod => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hk : Odd k := odd_of_even_add_odd hp hod
      have hstep := hy k hk
      rw [concatPlay_add, hstep]
      exact congrArg τ (Subtype.ext (prefixOf_concatPlay_add p y k).symm)
    · rintro ⟨τ, hτ⟩
      rw [isWinningStrategyII_iff_consistentII] at hτ
      let τ' : StrategyII α := fun s =>
        if hlen : p.length ≤ s.1.length then
          τ ⟨s.1.drop p.length, by
            have hsub : s.1.length = p.length + (s.1.drop p.length).length := by
              simp [Nat.add_sub_of_le hlen]
            have hod := s.2
            rw [hsub] at hod
            exact odd_of_even_add_odd hp hod⟩
        else
          a₀
      refine ⟨τ', fun x hx => ?_⟩
      let y : ℕ → α := fun k => x (p.length + k)
      have hxy : concatPlay p y = x := by
        rw [← hx.1]
        simpa [y] using concatPlay_prefixOf_shift x p.length
      have hy : ConsistentII τ y := by
        intro k hk
        have hod : Odd (p.length + k) := hp.add_odd hk
        have hstep := hx.2 (p.length + k) (Nat.le_add_right _ _) hod
        have hdrop : (prefixOf x (p.length + k)).drop p.length = prefixOf y k := by
          rw [← hxy, prefixOf_concatPlay_add, List.drop_left]
        have hlen : p.length ≤ (prefixOf x (p.length + k)).length := by simp
        rw [show y k = x (p.length + k) from rfl, hstep]
        simp only [τ', dite_eq_left hlen]
        exact congrArg τ (Subtype.ext hdrop)
      have hnot := hτ y hy
      simpa [shiftSet, hxy] using hnot
  · have hEmpty : IsEmpty α := not_nonempty_iff.mp hne
    have hnil : p = [] := by
      cases p with
      | nil => rfl
      | cons a _ => exact (hEmpty.false a).elim
    subst hnil
    have hsh : shiftSet [] A = A := by ext x; simp [shiftSet, concatPlay_nil]
    rw [hsh, hasWinningStrategyIIFrom_nil]

/-- Odd-length position shift for Player I: winning from `p` equals Player II winning
`(shiftSet p A)ᶜ`. -/
theorem hasWinningStrategyIFrom_iff_odd {p : List α} (hp : Odd p.length) (A : Set (ℕ → α)) :
    HasWinningStrategyIFrom p A ↔ HasWinningStrategyII (shiftSet p A)ᶜ := by
  have hpne : p ≠ [] := by
    intro hempty
    simp [hempty] at hp
  let a₀ : α := p.head hpne
  constructor
  · rintro ⟨σ, hσ⟩
    let τ' : StrategyII α := fun s =>
      σ ⟨p ++ s.1, by simpa using hp.add_odd s.2⟩
    refine ⟨τ', (isWinningStrategyII_iff_consistentII _ _).mpr fun y hy hnot => ?_⟩
    apply hnot
    apply hσ (concatPlay p y)
    refine ⟨prefixOf_concatPlay_self p y, fun n hn hev => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hk : Odd k := odd_of_odd_add_even hp hev
    have hstep := hy k hk
    rw [concatPlay_add, hstep]
    exact congrArg σ (Subtype.ext (prefixOf_concatPlay_add p y k).symm)
  · rintro ⟨τ, hτ⟩
    rw [isWinningStrategyII_iff_consistentII] at hτ
    let σ' : StrategyI α := fun s =>
      if hlen : p.length ≤ s.1.length then
        τ ⟨s.1.drop p.length, by
          have hsub : s.1.length = p.length + (s.1.drop p.length).length := by
            simp [Nat.add_sub_of_le hlen]
          have hev := s.2
          rw [hsub] at hev
          exact odd_of_odd_add_even hp hev⟩
      else
        a₀
    refine ⟨σ', fun x hx => ?_⟩
    let y : ℕ → α := fun k => x (p.length + k)
    have hxy : concatPlay p y = x := by
      rw [← hx.1]
      simpa [y] using concatPlay_prefixOf_shift x p.length
    have hy : ConsistentII τ y := by
      intro k hk
      have hev : Even (p.length + k) := hp.add_odd hk
      have hstep := hx.2 (p.length + k) (Nat.le_add_right _ _) hev
      have hdrop : (prefixOf x (p.length + k)).drop p.length = prefixOf y k := by
        rw [← hxy, prefixOf_concatPlay_add, List.drop_left]
      have hlen : p.length ≤ (prefixOf x (p.length + k)).length := by simp
      rw [show y k = x (p.length + k) from rfl, hstep]
      simp only [σ', dite_eq_left hlen]
      exact congrArg τ (Subtype.ext hdrop)
    have hnot := hτ y hy
    simp only [Set.mem_compl_iff, shiftSet, Set.mem_ofPred_eq, not_not, hxy] at hnot
    exact hnot

/-- Odd-length position shift for Player II: winning from `p` equals Player I winning
`(shiftSet p A)ᶜ`. -/
theorem hasWinningStrategyIIFrom_iff_odd {p : List α} (hp : Odd p.length) (A : Set (ℕ → α)) :
    HasWinningStrategyIIFrom p A ↔ HasWinningStrategyI (shiftSet p A)ᶜ := by
  have hpne : p ≠ [] := by
    intro hempty
    simp [hempty] at hp
  let a₀ : α := p.head hpne
  constructor
  · rintro ⟨τ, hτ⟩
    let σ' : StrategyI α := fun s =>
      τ ⟨p ++ s.1, by simpa using hp.add_even s.2⟩
    refine ⟨σ', (isWinningStrategyI_iff_consistentI _ _).mpr fun y hy => ?_⟩
    apply hτ (concatPlay p y)
    refine ⟨prefixOf_concatPlay_self p y, fun n hn hod => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hk : Even k := even_of_odd_add_odd hp hod
    have hstep := hy k hk
    rw [concatPlay_add, hstep]
    exact congrArg τ (Subtype.ext (prefixOf_concatPlay_add p y k).symm)
  · rintro ⟨σ, hσ⟩
    rw [isWinningStrategyI_iff_consistentI] at hσ
    let τ' : StrategyII α := fun s =>
      if hlen : p.length ≤ s.1.length then
        σ ⟨s.1.drop p.length, by
          have hsub : s.1.length = p.length + (s.1.drop p.length).length := by
            simp [Nat.add_sub_of_le hlen]
          have hod := s.2
          rw [hsub] at hod
          exact even_of_odd_add_odd hp hod⟩
      else
        a₀
    refine ⟨τ', fun x hx => ?_⟩
    let y : ℕ → α := fun k => x (p.length + k)
    have hxy : concatPlay p y = x := by
      rw [← hx.1]
      simpa [y] using concatPlay_prefixOf_shift x p.length
    have hy : ConsistentI σ y := by
      intro k hk
      have hod : Odd (p.length + k) := hp.add_even hk
      have hstep := hx.2 (p.length + k) (Nat.le_add_right _ _) hod
      have hdrop : (prefixOf x (p.length + k)).drop p.length = prefixOf y k := by
        rw [← hxy, prefixOf_concatPlay_add, List.drop_left]
      have hlen : p.length ≤ (prefixOf x (p.length + k)).length := by simp
      rw [show y k = x (p.length + k) from rfl, hstep]
      simp only [τ', dite_eq_left hlen]
      exact congrArg σ (Subtype.ext hdrop)
    have hmem := hσ y hy
    simpa [shiftSet, hxy] using hmem

end SubgamesAndDuality

section GaleStewart

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]

/-- Characterization of open sets in `ℕ → α` (with discrete `α` and product topology) via finite
prefixes. -/
theorem isOpen_pi_discrete_iff {A : Set (ℕ → α)} :
    IsOpen A ↔ ∀ x ∈ A, ∃ N : ℕ, ∀ y : ℕ → α, prefixOf y N = prefixOf x N → y ∈ A := by
  constructor
  · intro hA x hx
    rw [isOpen_pi_iff] at hA
    obtain ⟨I, u, hmem, hsub⟩ := hA x hx
    refine ⟨I.sup id + 1, fun y hy => hsub ?_⟩
    intro i hi
    have hlt : i < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have heq : y i = x i := (prefixOf_eq_iff y x (I.sup id + 1)).mp hy i hlt
    rw [heq]
    exact (hmem i hi).2
  · intro h
    rw [isOpen_pi_iff]
    intro x hx
    obtain ⟨N, hN⟩ := h x hx
    refine ⟨Finset.range N, fun i => {x i}, fun i _ => ⟨isOpen_discrete _, rfl⟩, fun y hy => ?_⟩
    refine hN y ((prefixOf_eq_iff y x N).mpr fun i hi => ?_)
    have hmem := hy i (Finset.mem_range.mpr hi)
    simpa using hmem

/-- The set of plays visiting a finite position in `P` is open in `ℕ → α`. -/
theorem isOpen_reach (P : Set (List α)) :
    IsOpen { x : ℕ → α | ∃ k : ℕ, prefixOf x k ∈ P } := by
  rw [isOpen_pi_discrete_iff]
  rintro x ⟨k, hk⟩
  exact ⟨k, fun y hy => ⟨k, hy.symm ▸ hk⟩⟩

/-- The set of plays never visiting any position in `P` is closed in `ℕ → α`. -/
theorem isClosed_compl_reach (P : Set (List α)) :
    IsClosed ({ x : ℕ → α | ∃ k : ℕ, prefixOf x k ∈ P })ᶜ :=
  (isOpen_reach P).isClosed_compl

/-- **Gale–Stewart Determinacy Theorem (Open Games)** (Gale & Stewart 1953; Kechris, GTM 156,
Theorem 20.1): every open payoff set `A ⊆ ℕ → α` is determined. -/
theorem gale_stewart_open {A : Set (ℕ → α)} (hA : IsOpen A) : IsDetermined A := by
  by_cases hI : HasWinningStrategyI A
  · exact Or.inl hI
  · right
    classical
    have hnil : ¬ HasWinningStrategyIFrom ([] : List α) A := by
      rwa [hasWinningStrategyIFrom_nil]
    let τ : StrategyII α := fun s =>
      if h : ¬ HasWinningStrategyIFrom s.1 A then
        have hex : ∃ a : α, ¬ HasWinningStrategyIFrom (s.1 ++ [a]) A := by
          by_contra hall
          push Not at hall
          exact h (hasWinningStrategyIFrom_of_odd_forall s.2 hall)
        Classical.choose hex
      else
        s.1.head (by intro hempty; have hs := s.2; simp [hempty] at hs)
    refine ⟨τ, (isWinningStrategyII_iff_consistentII A τ).mpr fun x hx hmem => ?_⟩
    have hinv : ∀ n : ℕ, ¬ HasWinningStrategyIFrom (prefixOf x n) A := by
      intro n
      induction n with
      | zero => simpa using hnil
      | succ n ih =>
        rw [prefixOf_succ]
        by_cases hev : Even n
        · intro hwin
          exact ih (hasWinningStrategyIFrom_of_even_step (by simpa using hev) hwin)
        · have hod : Odd n := Nat.not_even_iff_odd.mp hev
          have hstep := hx n hod
          have hτ : τ ⟨prefixOf x n, by simpa using hod⟩ =
              Classical.choose (show ∃ a : α, ¬ HasWinningStrategyIFrom (prefixOf x n ++ [a]) A from by
                by_contra hall
                push Not at hall
                exact ih (hasWinningStrategyIFrom_of_odd_forall (by simpa using hod) hall)) := by
            simp [τ, ih]
          rw [hstep, hτ]
          exact Classical.choose_spec (show ∃ a : α, ¬ HasWinningStrategyIFrom (prefixOf x n ++ [a]) A from by
            by_contra hall
            push Not at hall
            exact ih (hasWinningStrategyIFrom_of_odd_forall (by simpa using hod) hall))
    obtain ⟨N, hN⟩ := isOpen_pi_discrete_iff.mp hA x hmem
    have hwinN : HasWinningStrategyIFrom (prefixOf x N) A := by
      refine ⟨fun _ => x 0, fun y hy => ?_⟩
      exact hN y (by simpa using hy.1)
    exact hinv N hwinN

/-- **Gale–Stewart Determinacy Theorem (Closed Games)** (Gale & Stewart 1953; Kechris, GTM 156,
Theorem 20.1): every closed payoff set `A ⊆ ℕ → α` is determined. -/
theorem gale_stewart_closed {A : Set (ℕ → α)} (hA : IsClosed A) : IsDetermined A := by
  apply isDetermined_of_forall_shiftCompl
  intro a
  apply gale_stewart_open
  exact hA.isOpen_compl.preimage (continuous_concatPlay [a])

/-- **Gale–Stewart Determinacy Theorem**: every open or closed payoff set `A ⊆ ℕ → α` is
determined. -/
theorem gale_stewart_of_isOpen_or_isClosed {A : Set (ℕ → α)} (hA : IsOpen A ∨ IsClosed A) :
    IsDetermined A :=
  hA.elim gale_stewart_open gale_stewart_closed

/-- Position-based Gale–Stewart determinacy for open sets from any finite history `p`. -/
theorem gale_stewart_from_open (p : List α) {A : Set (ℕ → α)} (hA : IsOpen A) :
    IsDeterminedFrom p A := by
  by_cases hp : Even p.length
  · rw [IsDeterminedFrom, hasWinningStrategyIFrom_iff_even hp, hasWinningStrategyIIFrom_iff_even hp]
    exact gale_stewart_open (hA.preimage (continuous_concatPlay p))
  · have hod : Odd p.length := Nat.not_even_iff_odd.mp hp
    rw [IsDeterminedFrom, hasWinningStrategyIFrom_iff_odd hod, hasWinningStrategyIIFrom_iff_odd hod,
      or_comm]
    exact gale_stewart_closed ((hA.preimage (continuous_concatPlay p)).isClosed_compl)

/-- Position-based Gale–Stewart determinacy for closed sets from any finite history `p`. -/
theorem gale_stewart_from_closed (p : List α) {A : Set (ℕ → α)} (hA : IsClosed A) :
    IsDeterminedFrom p A := by
  by_cases hp : Even p.length
  · rw [IsDeterminedFrom, hasWinningStrategyIFrom_iff_even hp, hasWinningStrategyIIFrom_iff_even hp]
    exact gale_stewart_closed (hA.preimage (continuous_concatPlay p))
  · have hod : Odd p.length := Nat.not_even_iff_odd.mp hp
    rw [IsDeterminedFrom, hasWinningStrategyIFrom_iff_odd hod, hasWinningStrategyIIFrom_iff_odd hod,
      or_comm]
    exact gale_stewart_open ((hA.preimage (continuous_concatPlay p)).isOpen_compl)

end GaleStewart

end TruthMines.Core.SetTheory.DescriptiveDeterminacy
