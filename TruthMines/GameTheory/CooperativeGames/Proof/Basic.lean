/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.GameTheory.CooperativeGames.Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Cooperative Games with Transferable Utility: Basic Lemmas, Core Compactness, and Unanimity Basis

Proof module establishing the vector-space evaluation laws on `TUGame N`, convexity and compactness
of `core v`, Möbius inversion on `Finset N`, and the Unanimity Basis Theorem for
`TruthMines.GameTheory.CooperativeGames.Statement`.
-/

@[expose] public section

namespace TruthMines.GameTheory.CooperativeGames

section TUGame

variable {N : Type*} [Fintype N] [DecidableEq N]

@[ext]
theorem TUGame.ext {v w : TUGame N} (h : ∀ S : Finset N, v S = w S) : v = w :=
  DFunLike.ext v w h

@[simp]
theorem TUGame.coe_mk (f : Finset N → ℝ) (hf : f ∅ = 0) :
    ((TUGame.mk f hf : TUGame N) : Finset N → ℝ) = f := rfl

@[simp]
theorem TUGame.apply_empty (v : TUGame N) : v ∅ = 0 := v.val_empty

@[simp]
theorem TUGame.zero_apply (S : Finset N) : (0 : TUGame N) S = 0 := rfl

@[simp]
theorem TUGame.add_apply (v w : TUGame N) (S : Finset N) : (v + w) S = v S + w S := rfl

@[simp]
theorem TUGame.neg_apply (v : TUGame N) (S : Finset N) : (-v) S = -v S := rfl

@[simp]
theorem TUGame.sub_apply (v w : TUGame N) (S : Finset N) : (v - w) S = v S - w S := rfl

@[simp]
theorem TUGame.smul_apply (c : ℝ) (v : TUGame N) (S : Finset N) : (c • v) S = c * v S := rfl

@[simp]
theorem TUGame.sum_apply {ι : Type*} (s : Finset ι) (f : ι → TUGame N) (S : Finset N) :
    (∑ k ∈ s, f k) S = ∑ k ∈ s, f k S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end TUGame

section Core

variable {N : Type*} [Fintype N] [DecidableEq N]

theorem mem_core_iff {v : TUGame N} {x : N → ℝ} :
    x ∈ core v ↔ (∑ i, x i = v Finset.univ) ∧ ∀ S : Finset N, v S ≤ ∑ i ∈ S, x i :=
  Iff.rfl

/-- Every core allocation is individually rational: `v {i} ≤ x i` for all `i`. -/
theorem le_of_mem_core {v : TUGame N} {x : N → ℝ} (hx : x ∈ core v) (i : N) :
    v {i} ≤ x i := by
  simpa using hx.2 {i}

/-- Coordinate upper bound for core allocations via singleton lower bounds on all other players. -/
theorem mem_core_le_sub_sum_singletons {v : TUGame N} {x : N → ℝ} (hx : x ∈ core v) (i : N) :
    x i ≤ v Finset.univ - ∑ j ∈ Finset.univ.erase i, v {j} := by
  have hsum : x i + ∑ j ∈ Finset.univ.erase i, x j = v Finset.univ := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hx.1]
  have hle : ∑ j ∈ Finset.univ.erase i, v {j} ≤ ∑ j ∈ Finset.univ.erase i, x j :=
    Finset.sum_le_sum fun j _ => le_of_mem_core hx j
  linarith

/-- Coordinate upper bound for core allocations via the complementary coalition `univ.erase i`. -/
theorem mem_core_le_sub_erase {v : TUGame N} {x : N → ℝ} (hx : x ∈ core v) (i : N) :
    x i ≤ v Finset.univ - v (Finset.univ.erase i) := by
  have hsum : x i + ∑ j ∈ Finset.univ.erase i, x j = v Finset.univ := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hx.1]
  have hle : v (Finset.univ.erase i) ≤ ∑ j ∈ Finset.univ.erase i, x j := hx.2 _
  linarith

/-- The core of any TU game is convex. -/
theorem convex_core (v : TUGame N) : Convex ℝ (core v) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, fun S => ?_⟩
  · calc
      ∑ i, (a • x + b • y) i = a * ∑ i, x i + b * ∑ i, y i := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ = a * v Finset.univ + b * v Finset.univ := by rw [hx.1, hy.1]
      _ = v Finset.univ := by rw [← add_mul, hab, one_mul]
  · calc
      v S = (a + b) * v S := by rw [hab, one_mul]
      _ = a * v S + b * v S := add_mul a b (v S)
      _ ≤ a * ∑ i ∈ S, x i + b * ∑ i ∈ S, y i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 S) ha)
          (mul_le_mul_of_nonneg_left (hy.2 S) hb)
      _ = ∑ i ∈ S, (a • x + b • y) i := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- The core of any TU game is closed in `N → ℝ`. -/
theorem isClosed_core (v : TUGame N) : IsClosed (core v) := by
  have hEq : core v =
      {x : N → ℝ | ∑ i, x i = v Finset.univ} ∩
      ⋂ S : Finset N, {x : N → ℝ | v S ≤ ∑ i ∈ S, x i} := by
    ext x
    simp [core]
  rw [hEq]
  refine IsClosed.inter ?_ (isClosed_iInter fun S => ?_)
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  · exact isClosed_le continuous_const (continuous_finsetSum _ fun i _ => continuous_apply i)

/-- The core of any TU game is compact in `N → ℝ`. -/
theorem isCompact_core (v : TUGame N) : IsCompact (core v) := by
  let B : Set (N → ℝ) :=
    Set.pi Set.univ fun i => Set.Icc (v {i}) (v Finset.univ - ∑ j ∈ Finset.univ.erase i, v {j})
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  refine hB.of_isClosed_subset (isClosed_core v) ?_
  intro x hx i _
  exact ⟨le_of_mem_core hx i, mem_core_le_sub_sum_singletons hx i⟩

end Core

section UnanimityAndHarsanyi

variable {N : Type*} [Fintype N] [DecidableEq N]

@[simp]
theorem unanimityGame_empty : unanimityGame (∅ : Finset N) = 0 := by
  ext S
  simp [unanimityGame]

theorem unanimityGame_apply_of_nonempty {T : Finset N} (hT : T.Nonempty) (S : Finset N) :
    unanimityGame T S = if T ⊆ S then 1 else 0 := by
  simp [unanimityGame, hT]

@[simp]
theorem harsanyiDividend_empty (v : TUGame N) : harsanyiDividend v ∅ = 0 := by
  simp [harsanyiDividend]

@[simp]
theorem harsanyiDividend_zero (T : Finset N) : harsanyiDividend (0 : TUGame N) T = 0 := by
  simp [harsanyiDividend]

@[simp]
theorem harsanyiDividend_add (v w : TUGame N) (T : Finset N) :
    harsanyiDividend (v + w) T = harsanyiDividend v T + harsanyiDividend w T := by
  simp only [harsanyiDividend, TUGame.add_apply, mul_add, Finset.sum_add_distrib]

@[simp]
theorem harsanyiDividend_sub (v w : TUGame N) (T : Finset N) :
    harsanyiDividend (v - w) T = harsanyiDividend v T - harsanyiDividend w T := by
  simp only [harsanyiDividend, TUGame.sub_apply, mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem harsanyiDividend_smul (c : ℝ) (v : TUGame N) (T : Finset N) :
    harsanyiDividend (c • v) T = c * harsanyiDividend v T := by
  simp only [harsanyiDividend, TUGame.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  ring

@[simp]
theorem harsanyiDividend_sum {ι : Type*} (s : Finset ι) (f : ι → TUGame N) (T : Finset N) :
    harsanyiDividend (∑ k ∈ s, f k) T = ∑ k ∈ s, harsanyiDividend (f k) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

omit [Fintype N] in
private theorem sum_powerset_neg_one_pow_card (A : Finset N) :
    ∑ U ∈ A.powerset, (-1 : ℝ) ^ U.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg :
          ∑ U ∈ s.powerset.image (insert a), (-1 : ℝ) ^ U.card =
            - ∑ U ∈ s.powerset, (-1 : ℝ) ^ U.card := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun U hU => ?_
          have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
          rw [Finset.card_insert_of_notMem haU, pow_succ]
          ring
        · intro U hU V hV hEq
          have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
          have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
          have := congr_arg (fun W => W.erase a) hEq
          simpa [Finset.erase_insert haU, Finset.erase_insert haV] using this
      rw [himg, add_neg_cancel]
      simp [Finset.insert_ne_empty]
    · rw [Finset.disjoint_left]
      intro U hU hU'
      rcases Finset.mem_image.mp hU' with ⟨V, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a V))

omit [Fintype N] in
private theorem sum_powerset_filter_subset_neg_one_pow {R S : Finset N} (hRS : R ⊆ S) :
    ∑ T ∈ S.powerset.filter (R ⊆ ·), (-1 : ℝ) ^ (T.card - R.card) = if R = S then 1 else 0 := by
  have hbij :
      ∑ T ∈ S.powerset.filter (R ⊆ ·), (-1 : ℝ) ^ (T.card - R.card) =
        ∑ U ∈ (S \ R).powerset, (-1 : ℝ) ^ U.card := by
    symm
    refine Finset.sum_bij (fun U _ => R ∪ U) ?_ ?_ ?_ ?_
    · intro U hU
      rw [Finset.mem_filter, Finset.mem_powerset]
      have hU' : U ⊆ S \ R := Finset.mem_powerset.mp hU
      exact ⟨Finset.union_subset hRS (hU'.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro U₁ hU₁ U₂ hU₂ hEq
      have h1 : Disjoint R U₁ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₁)
      have h2 : Disjoint R U₂ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₂)
      have := congr_arg (fun W => W \ R) hEq
      simpa [Finset.union_sdiff_cancel_left h1, Finset.union_sdiff_cancel_left h2] using this
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      refine ⟨T \ R, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hT.1 Finset.Subset.rfl), ?_⟩
      exact Finset.union_sdiff_of_subset hT.2
    · intro U hU
      have hdisj : Disjoint R U :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU)
      rw [Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]
  rw [hbij, sum_powerset_neg_one_pow_card]
  have hiff : S \ R = ∅ ↔ R = S := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Finset.Subset.antisymm hRS h, fun h => h ▸ Finset.Subset.rfl⟩
  simp [hiff]

omit [Fintype N] in
private theorem sum_powerset_filter_subset_neg_one_pow_top {R S : Finset N} (hRS : R ⊆ S) :
    ∑ T ∈ S.powerset.filter (R ⊆ ·), (-1 : ℝ) ^ (S.card - T.card) = if R = S then 1 else 0 := by
  have hbij :
      ∑ T ∈ S.powerset.filter (R ⊆ ·), (-1 : ℝ) ^ (S.card - T.card) =
        ∑ U ∈ (S \ R).powerset, (-1 : ℝ) ^ U.card := by
    symm
    refine Finset.sum_bij (fun U _ => S \ U) ?_ ?_ ?_ ?_
    · intro U hU
      have hU' : U ⊆ S \ R := Finset.mem_powerset.mp hU
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.sdiff_subset, fun x hx => Finset.mem_sdiff.mpr ⟨hRS hx, fun hxU => ?_⟩⟩
      exact (Finset.mem_sdiff.mp (hU' hxU)).2 hx
    · intro U₁ hU₁ U₂ hU₂ hEq
      have h1 : U₁ ⊆ S := (Finset.mem_powerset.mp hU₁).trans Finset.sdiff_subset
      have h2 : U₂ ⊆ S := (Finset.mem_powerset.mp hU₂).trans Finset.sdiff_subset
      have := congr_arg (fun W => S \ W) hEq
      simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using this
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      refine ⟨S \ T, Finset.mem_powerset.mpr ?_, Finset.sdiff_sdiff_eq_self hT.1⟩
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨hx.1, fun hxR => hx.2 (hT.2 hxR)⟩
    · intro U hU
      have hUS : U ⊆ S := (Finset.mem_powerset.mp hU).trans Finset.sdiff_subset
      rw [Finset.card_sdiff_of_subset hUS, Nat.sub_sub_self (Finset.card_le_card hUS)]
  rw [hbij, sum_powerset_neg_one_pow_card]
  have hiff : S \ R = ∅ ↔ R = S := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Finset.Subset.antisymm hRS h, fun h => h ▸ Finset.Subset.rfl⟩
  simp [hiff]

/-- Möbius inversion: the worth of any coalition `S` is the sum of Harsanyi dividends over its
subcoalitions. -/
theorem sum_harsanyiDividend_eq (v : TUGame N) (S : Finset N) :
    ∑ T ∈ S.powerset, harsanyiDividend v T = v S := by
  simp only [harsanyiDividend]
  calc
    ∑ T ∈ S.powerset, ∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * v R
        = ∑ T ∈ S.powerset, ∑ R ∈ S.powerset,
            if R ⊆ T then (-1 : ℝ) ^ (T.card - R.card) * v R else 0 := by
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext R
          simp only [Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun hRT => ⟨hRT.trans (Finset.mem_powerset.mp hT), hRT⟩, fun h => h.2⟩
    _ = ∑ R ∈ S.powerset, ∑ T ∈ S.powerset,
            if R ⊆ T then (-1 : ℝ) ^ (T.card - R.card) * v R else 0 :=
          Finset.sum_comm
    _ = ∑ R ∈ S.powerset,
            (∑ T ∈ S.powerset.filter (R ⊆ ·), (-1 : ℝ) ^ (T.card - R.card)) * v R := by
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [← Finset.sum_filter, Finset.sum_mul]
    _ = ∑ R ∈ S.powerset, (if R = S then 1 else 0) * v R := by
          refine Finset.sum_congr rfl fun R hR => ?_
          rw [sum_powerset_filter_subset_neg_one_pow (Finset.mem_powerset.mp hR)]
    _ = v S := by
          simp

/-- The Harsanyi dividend of a nonempty unanimity game `u_T` is `1` at `T` and `0` elsewhere. -/
theorem harsanyiDividend_unanimityGame {T : Finset N} (hT : T.Nonempty) (U : Finset N) :
    harsanyiDividend (unanimityGame T) U = if U = T then 1 else 0 := by
  simp only [harsanyiDividend, unanimityGame_apply_of_nonempty hT, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  by_cases hTU : T ⊆ U
  · rw [sum_powerset_filter_subset_neg_one_pow_top hTU]
    by_cases hEq : U = T
    · simp [hEq]
    · have hNe : T ≠ U := Ne.symm hEq
      simp [hEq, hNe]
  · have hEmpty : U.powerset.filter (T ⊆ ·) = ∅ := by
      ext R
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false, not_and]
      intro hRU hTR
      exact hTU (hTR.trans hRU)
    have hNe : U ≠ T := fun h => hTU (h ▸ Finset.Subset.rfl)
    simp [hEmpty, hNe]

/-- **Unanimity Basis Theorem (expansion)**: every TU game `v` is the linear combination of
nonempty unanimity games weighted by its Harsanyi dividends. -/
theorem eq_sum_harsanyiDividend_smul_unanimityGame (v : TUGame N) :
    v = ∑ T ∈ Finset.univ.filter Finset.Nonempty, harsanyiDividend v T • unanimityGame T := by
  ext S
  rw [TUGame.sum_apply, ← sum_harsanyiDividend_eq v S]
  have h1 :
      ∑ T ∈ Finset.univ.filter Finset.Nonempty, (harsanyiDividend v T • unanimityGame T) S =
        ∑ T ∈ Finset.univ.filter Finset.Nonempty,
          if T ⊆ S then harsanyiDividend v T else 0 := by
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTne : T.Nonempty := (Finset.mem_filter.mp hT).2
    rw [TUGame.smul_apply, unanimityGame_apply_of_nonempty hTne S]
    split_ifs <;> ring
  rw [h1, ← Finset.sum_filter]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_filter] at hT
    exact Finset.mem_powerset.mpr hT.2
  · intro T hT hNot
    rw [Finset.mem_filter, Finset.mem_filter] at hNot
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have hNotNe : ¬ T.Nonempty := fun hne => hNot ⟨⟨Finset.mem_univ T, hne⟩, hTS⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hNotNe, harsanyiDividend_empty]

/-- **Unanimity Basis Theorem (uniqueness of coordinates)**: if `v` is a linear combination of
nonempty unanimity games, its coefficients are uniquely the Harsanyi dividends of `v`. -/
theorem eq_harsanyiDividend_of_eq_sum (v : TUGame N) (c : Finset N → ℝ)
    (hv : v = ∑ T ∈ Finset.univ.filter Finset.Nonempty, c T • unanimityGame T)
    {T : Finset N} (hT : T.Nonempty) :
    c T = harsanyiDividend v T := by
  rw [hv, harsanyiDividend_sum]
  symm
  calc
    ∑ U ∈ Finset.univ.filter Finset.Nonempty, harsanyiDividend (c U • unanimityGame U) T
        = ∑ U ∈ Finset.univ.filter Finset.Nonempty, c U * (if T = U then 1 else 0) := by
          refine Finset.sum_congr rfl fun U hU => ?_
          rw [harsanyiDividend_smul, harsanyiDividend_unanimityGame (Finset.mem_filter.mp hU).2]
    _ = c T := by
          simp [hT]

/-- **Unanimity Basis Theorem (linear independence)**: the family of nonempty unanimity games
is linearly independent over `ℝ`. -/
theorem linearIndependent_unanimityGame :
    LinearIndependent ℝ (fun T : {T : Finset N // T.Nonempty} => unanimityGame T.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg T
  have hsum :
      (0 : TUGame N) =
        ∑ U ∈ Finset.univ.filter Finset.Nonempty,
          (if hU : U.Nonempty then g ⟨U, hU⟩ else 0) • unanimityGame U := by
    rw [← hg]
    symm
    refine Finset.sum_bij (fun U hU => ⟨U, (Finset.mem_filter.mp hU).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro U₁ _ U₂ _ h; exact congr_arg Subtype.val h
    · intro U _; exact ⟨U.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.2⟩, rfl⟩
    · intro U hU; simp [(Finset.mem_filter.mp hU).2]
  have hEq := eq_harsanyiDividend_of_eq_sum 0 _ hsum T.2
  simpa [T.2] using hEq

end UnanimityAndHarsanyi

end TruthMines.GameTheory.CooperativeGames
