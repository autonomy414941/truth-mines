/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.AlmostCommonWorst
public import TruthMines.AdditiveEFX.SellerOptimalWaterfill

/-!
# Frozen-Singleton Coalition Extension and Pre-Catch-Up Reduction

In multi-scale typed `EFX₀` instances where a scarce dear good type `c₀` is worth more to certain
agents than the entire active share of all remaining goods (the dear-good regime highlighted in
Atashbar, `hexagon:2612.00537v1`, §6), assigning additional cheap goods on top of `e_{c₀}` destroys
the singleton `EFX₀` protection of `e_{c₀}`. Freezing a subset `F : Finset ι` (`F.card ≤ m c₀`) at
pure singletons `e_{c₀}` and running active allocation on the complement `{i : ι // i ∉ F}` handles
this regime cleanly:

1. **General-`(n, t)` Frozen-Singleton Extension (`isTypeCountEFX0_extendWithFrozenSingletons`)**:
   Every singleton `e_{c₀}` held by `j ∈ F` is automatically `EFX₀`-unenvied by all agents in `ι`;
   full `IsTypeCountEFX0 w` reduces solely to `IsTypeCountEFX0` on `{i : ι // i ∉ F}` together with
   frozen-to-active non-envy `typeVal (w s) (xA a) - w s k ≤ w s c₀` (`s ∈ F`).
2. **Frozen-Singleton Two-Type Complement Dichotomy (`exists_efx0_or_frozen_envies_two_types`)**:
   Freezing any `m 0`-element subset `S` at singletons `e_0` and allocating `(0, m 1, m 2)` on
   `{i : ι // i ∉ S}` via `exists_typeCount_efx0_two_types` either yields a complete
   `IsTypeCountEFX0 w` allocation or certifies `∃ s ∈ S, w s 0 < m 1 * w s 1 + m 2 * w s 2`.
3. **Four-Agent Three-Type Unfreezable Catch-Up Reduction
   (`four_agents_three_types_reduces_to_unfreezable_catchup`)**:
   Combining `four_agents_three_types_reduces_to_max_worst_two` with two-type `EFX₀` on every
   `(4 - m 0)`-agent complement `{i : Fin 4 // i ∉ S}` (`S.card = m 0`) eliminates all
   pre-catch-up profiles and guarantees `∀ S, S.card = m 0 → ∃ s ∈ S, w s 0 < m 1 * w s 1 + m 2 * w s 2`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section FrozenCoalitionReduction

/-- Extending an allocation `xA` on the active complement `{i : ι // i ∉ F}` by assigning pure
singletons `e_{c₀}` to every `s ∈ F`. -/
def extendWithFrozenSingletons {ι : Type*} [DecidableEq ι] {t : ℕ}
    (F : Finset ι) (c₀ : Fin t) (xA : {i : ι // i ∉ F} → Fin t → ℕ) : ι → Fin t → ℕ :=
  fun i k => if hi : i ∈ F then (if k = c₀ then 1 else 0) else xA ⟨i, hi⟩ k

/-- Column-sum conservation for `extendWithFrozenSingletons`. -/
theorem isTypeCountAlloc_extendWithFrozenSingletons {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {F : Finset ι} {c₀ : Fin t} {m : Fin t → ℕ}
    (hF_le : F.card ≤ m c₀)
    {xA : {i : ι // i ∉ F} → Fin t → ℕ}
    (hallocA : IsTypeCountAlloc (fun k => m k - if k = c₀ then F.card else 0) xA) :
    IsTypeCountAlloc m (extendWithFrozenSingletons F c₀ xA) := by
  intro k
  unfold extendWithFrozenSingletons
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ F))]
  have hfiltF : (Finset.univ.filter (· ∈ F)) = F := by
    ext i; simp
  rw [hfiltF]
  have hsumF : (∑ i ∈ F, if hi : i ∈ F then (if k = c₀ then 1 else 0) else xA ⟨i, hi⟩ k) =
      if k = c₀ then F.card else 0 := by
    have h1 : (∑ i ∈ F, if hi : i ∈ F then (if k = c₀ then 1 else 0) else xA ⟨i, hi⟩ k) =
        ∑ _i ∈ F, (if k = c₀ then 1 else 0) :=
      Finset.sum_congr rfl (fun i hi => by simp [hi])
    rw [h1]
    by_cases hk : k = c₀ <;> simp [hk]
  have hsumA : (∑ i ∈ Finset.univ.filter (fun i => i ∉ F),
      if hi : i ∈ F then (if k = c₀ then 1 else 0) else xA ⟨i, hi⟩ k) =
      ∑ a : {i : ι // i ∉ F}, xA a k := by
    symm
    refine Finset.sum_bij (fun (a : {i : ι // i ∉ F}) _ => a.1) ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a.1, a.2⟩
    · intro a₁ _ a₂ _ h; exact Subtype.ext h
    · intro i hi; exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
    · intro a _; simp [a.2]
  rw [hsumF, hsumA, hallocA k]
  by_cases hk : k = c₀
  · subst hk; simp; omega
  · simp [hk]

/-- **General-`(n, t)` Frozen-Singleton Coalition `EFX₀` Theorem**:
If `xA` satisfies `IsTypeCountEFX0` among the active agents `{i : ι // i ∉ F}` and no frozen agent
`s ∈ F` `EFX₀`-envies any active bundle `xA a`, then `extendWithFrozenSingletons F c₀ xA` satisfies
`IsTypeCountEFX0 w` across the entire population `ι`. -/
theorem isTypeCountEFX0_extendWithFrozenSingletons {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {w : ι → Fin t → ℤ} (hw : IsNonnegTypeProfile w)
    {F : Finset ι} {c₀ : Fin t}
    {xA : {i : ι // i ∉ F} → Fin t → ℕ}
    (hefxA : IsTypeCountEFX0 (fun a : {i : ι // i ∉ F} => w a.1) xA)
    (hfrozen_noenvy : ∀ s ∈ F, ∀ a : {i : ι // i ∉ F}, ∀ k : Fin t,
      1 ≤ xA a k → typeVal (w s) (xA a) - w s k ≤ w s c₀) :
    IsTypeCountEFX0 w (extendWithFrozenSingletons F c₀ xA) := by
  let x := extendWithFrozenSingletons F c₀ xA
  have hx_F : ∀ {s : ι}, s ∈ F → x s = fun k => if k = c₀ then 1 else 0 := by
    intro s hs; funext k; simp [x, extendWithFrozenSingletons, hs]
  have hx_val_F : ∀ (u s : ι), s ∈ F → typeVal (w u) (x s) = w u c₀ := by
    intro u s hs
    rw [hx_F hs]
    unfold typeVal
    simp
  have hx_notF : ∀ (i : ι) (hi : i ∉ F), x i = xA ⟨i, hi⟩ := by
    intro i hi; funext k; simp [x, extendWithFrozenSingletons, hi]
  intro i j k hxk
  by_cases hjF : j ∈ F
  · -- `j ∈ F` holds singleton `e_{c₀}`: removing its sole item leaves `0 ≤ typeVal (w i) (x i)`!
    have hkc : k = c₀ := by
      change 1 ≤ x j k at hxk
      rw [hx_F hjF] at hxk
      by_contra hne
      simp [hne] at hxk
    subst hkc
    change typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i)
    rw [hx_val_F i j hjF, sub_self]
    exact typeVal_nonneg (hw i) (x i)
  · -- `j ∉ F` is an active agent `⟨j, hjF⟩`
    have hxkA : 1 ≤ xA ⟨j, hjF⟩ k := by
      change 1 ≤ x j k at hxk
      rwa [hx_notF j hjF] at hxk
    change typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i)
    rw [hx_notF j hjF]
    by_cases hiF : i ∈ F
    · rw [hx_val_F i i hiF]
      exact hfrozen_noenvy i hiF ⟨j, hjF⟩ k hxkA
    · rw [hx_notF i hiF]
      exact hefxA ⟨i, hiF⟩ ⟨j, hjF⟩ k hxkA

/-- **Frozen-Singleton Two-Type Complement Attempt (`exists_efx0_or_frozen_envies_two_types`)**:
For three good types (`Fin 3`) and any subset `S : Finset ι` with `S.card = m 0 < Fintype.card ι`,
assigning singleton `e_0` to every `s ∈ S` and allocating all remaining goods `(0, m 1, m 2)` on
`{i : ι // i ∉ S}` via `exists_typeCount_efx0_two_types` either yields a complete `IsTypeCountEFX0 w`
allocation of `m`, or certifies that some `s ∈ S` strictly `EFX₀`-envies an active two-type bundle
(implying `w s 0 < (m 1 : ℤ) * w s 1 + (m 2 : ℤ) * w s 2`). -/
theorem exists_efx0_or_frozen_envies_two_types
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    (m : Fin 3 → ℕ)
    {S : Finset ι} (hScard : S.card = m 0) (hS_lt : S.card < Fintype.card ι) :
    (∃ x : ι → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x) ∨
    (∃ s ∈ S, w s 0 < (m 1 : ℤ) * w s 1 + (m 2 : ℤ) * w s 2) := by
  have hcompl_pos : 0 < (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    omega
  rcases Finset.card_pos.mp hcompl_pos with ⟨i₀, hi₀_mem⟩
  have : Nonempty {i : ι // i ∉ S} := ⟨⟨i₀, (Finset.mem_sdiff.mp hi₀_mem).2⟩⟩
  let w2 : {i : ι // i ∉ S} → Fin 2 → ℤ := fun a r =>
    if r = 0 then w a.1 1 else w a.1 2
  have hw2 : IsNonnegTypeProfile w2 := by
    intro a r; fin_cases r <;> simp [w2, hw a.1 1, hw a.1 2]
  let m2 : Fin 2 → ℕ := fun r => if r = 0 then m 1 else m 2
  rcases exists_typeCount_efx0_two_types hw2 m2 with ⟨y2, hy2_alloc, hy2_efx⟩
  let xA : {i : ι // i ∉ S} → Fin 3 → ℕ := fun a k =>
    match k.val with
    | 0 => 0
    | 1 => y2 a 0
    | _ => y2 a 1
  have hxA_val : ∀ (u : ι) (a : {i : ι // i ∉ S}),
      typeVal (w u) (xA a) = (y2 a 0 : ℤ) * w u 1 + (y2 a 1 : ℤ) * w u 2 := by
    intro u a
    rw [typeVal_fin3]
    simp [xA]
  have hw2_val : ∀ (a b : {i : ι // i ∉ S}),
      typeVal (w2 a) (y2 b) = typeVal (w a.1) (xA b) := by
    intro a b
    rw [hxA_val a.1 b]
    unfold typeVal
    rw [Fin.sum_univ_two]
    simp [w2]
  have hxA_alloc : IsTypeCountAlloc (fun k : Fin 3 => m k - if k = 0 then S.card else 0) xA := by
    intro k
    fin_cases k
    · simp [xA, hScard]
    · simpa [xA, m2] using hy2_alloc 0
    · simpa [xA, m2] using hy2_alloc 1
  have hxA_efx : IsTypeCountEFX0 (fun a : {i : ι // i ∉ S} => w a.1) xA := by
    intro a b k hbk
    fin_cases k
    · simp [xA] at hbk
    · have h0 : 1 ≤ y2 b 0 := by simpa [xA] using hbk
      have h := hy2_efx a b 0 h0
      rw [hw2_val a b, hw2_val a a] at h
      simpa [w2] using h
    · have h1 : 1 ≤ y2 b 1 := by simpa [xA] using hbk
      have h := hy2_efx a b 1 h1
      rw [hw2_val a b, hw2_val a a] at h
      simpa [w2] using h
  by_cases hnoenv : ∀ s ∈ S, ∀ a : {i : ι // i ∉ S}, ∀ k : Fin 3,
      1 ≤ xA a k → typeVal (w s) (xA a) - w s k ≤ w s 0
  · exact Or.inl ⟨extendWithFrozenSingletons S 0 xA,
      isTypeCountAlloc_extendWithFrozenSingletons (le_of_eq hScard) hxA_alloc,
      isTypeCountEFX0_extendWithFrozenSingletons hw hxA_efx hnoenv⟩
  · push Not at hnoenv
    rcases hnoenv with ⟨s, hsS, a, k, _, hlt⟩
    refine Or.inr ⟨s, hsS, ?_⟩
    have hy2_le0 : y2 a 0 ≤ m 1 := by
      have hle : y2 a 0 ≤ ∑ b : {i : ι // i ∉ S}, y2 b 0 :=
        Finset.single_le_sum (f := fun b : {i : ι // i ∉ S} => y2 b 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      have hsum := hy2_alloc 0
      dsimp [m2] at hsum
      omega
    have hy2_le1 : y2 a 1 ≤ m 2 := by
      have hle : y2 a 1 ≤ ∑ b : {i : ι // i ∉ S}, y2 b 1 :=
        Finset.single_le_sum (f := fun b : {i : ι // i ∉ S} => y2 b 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      have hsum := hy2_alloc 1
      dsimp [m2] at hsum
      omega
    have hmul1 : (y2 a 0 : ℤ) * w s 1 ≤ (m 1 : ℤ) * w s 1 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hy2_le0) (hw s 1)
    have hmul2 : (y2 a 1 : ℤ) * w s 2 ≤ (m 2 : ℤ) * w s 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hy2_le1) (hw s 2)
    have hwk_nn : 0 ≤ w s k := hw s k
    rw [hxA_val s a] at hlt
    linarith

/-- **Four-Agent Three-Type Unfreezable Catch-Up Reduction Theorem**:
Refines `four_agents_three_types_reduces_to_max_worst_two` by testing every `m 0`-element subset
`S : Finset (Fin 4)` as a frozen singleton coalition (`F = S`) against two-type `EFX₀` on the
complement `{i : Fin 4 // i ∉ S}`, reducing arbitrary nonnegative four-agent three-type complete
`EFX₀` existence to unfreezable profiles satisfying
`∀ S : Finset (Fin 4), S.card = m 0 → ∃ s ∈ S, w s 0 < (m 1 : ℤ) * w s 1 + (m 2 : ℤ) * w s 2`
(in particular, when `m 0 = 1`, every agent `s : Fin 4` satisfies
`w s 0 < (m 1 : ℤ) * w s 1 + (m 2 : ℤ) * w s 2`). -/
theorem four_agents_three_types_reduces_to_unfreezable_catchup
    (hunf : ∀ (w : Fin 4 → Fin 3 → ℤ) (m : Fin 3 → ℕ),
      IsPosTypeProfile w →
      IsStrictTypeOrder w →
      (∀ c : Fin 3, (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2) →
      (∀ k : Fin 3, 1 ≤ m k) →
      m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card →
      (∀ S : Finset (Fin 4), S.card = m 0 →
        ∃ s ∈ S, w s 0 < (m 1 : ℤ) * w s 1 + (m 2 : ℤ) * w s 2) →
      ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x)
    {w : Fin 4 → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w) (m : Fin 3 → ℕ) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  refine four_agents_three_types_reduces_to_max_worst_two ?_ hw m
  intro w' m' hpos hstrict hmw hm_pos hm0_lt
  have hw'_nn : IsNonnegTypeProfile w' := fun i k => le_of_lt (hpos i k)
  have hm0_lt4 : m' 0 < Fintype.card (Fin 4) := by
    have hle : (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)).card ≤
        Fintype.card (Fin 4) := Finset.card_le_univ _
    omega
  by_cases hall : ∀ S : Finset (Fin 4), S.card = m' 0 →
      ∃ s ∈ S, w' s 0 < (m' 1 : ℤ) * w' s 1 + (m' 2 : ℤ) * w' s 2
  · exact hunf w' m' hpos hstrict hmw hm_pos hm0_lt hall
  · push Not at hall
    rcases hall with ⟨S, hScard, hnot⟩
    rcases exists_efx0_or_frozen_envies_two_types hw'_nn m' hScard (hScard ▸ hm0_lt4) with
      hex | ⟨s, hsS, hlt⟩
    · exact hex
    · exact False.elim (not_lt.mpr (hnot s hsS) hlt)

end FrozenCoalitionReduction

end TruthMines.AdditiveEFX
