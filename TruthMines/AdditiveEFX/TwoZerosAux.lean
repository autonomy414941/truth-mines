/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.SubfavSymmetryWaterfill
public import TruthMines.AdditiveEFX.TwoZerosSpillover
public import TruthMines.AdditiveEFX.OneZeroM1Ge5Aux

/-!
# Auxiliary Mechanisms and Profile Reductions for `m 0 = 2` (`TwoZerosComplete`)

This module provides the shared building blocks for closing `m 0 = 2` on four agents and three good
types (`∀ i, y i 0 ≤ 1`):

1. **Universal `D`-Scaled `EFX₀` Obstruction Extraction (`efx0_or_allObs12`)**:
   Converts any valid `(2, M₁, M₂)` count allocation `(z, d1, c2)` with `∀ i, z i ≤ 1` directly
   into either a strong `IsTypeCountEFX0` witness or the 12-pair `D`-scaled linear envy disjunction.
2. **Subset 3-Level Priority `b = 2` Water-Filling (`exists_subset_prio_waterfill_fin4`)**:
   Runs discrete priority water-filling on any nonempty agent subset `S ⊆ Fin 4` under global
   4-agent `D = ∏ l : Fin 4, w l 2` and `α i = w i 0 * σ i`, unifying 2-agent (`FamA`, `WF2sp1`),
   3-agent (`FamA3`, `FamC2`), and 4-agent (`WF4`) priority water-filling, together with equal-price
   and mod-2 parity coupling (`equal_price_pair_diff_D`, `wf4_mod2_parity_general`,
   `wf4_mod2_parity_equal`).
3. **Closed-Form `D`-Quantized Division-by-4 `QW4` (`qw4_div_eq_cases`, `qw4_div_asym_cases`,
   `qw4_bundle_efx0_or_obs`)**:
   Eliminates continuous relaxation half-integer drift across arbitrarily large `M₂`.
4. **Canonical `(2, 2)` and `(3, 1)` Reduction (`two_zeros_sorted_reduces_to_22_and_31`)**:
   Applies `two_zeros_profile_dichotomy` and `1 ↔ 2` sub-favorite type-swap symmetry +
   `exists_sort_fin4_desc` to reduce all `β`-sorted `m 0 = 2` profiles (including `(|A|, |B|) = (1, 3)`)
   to `(|A|, |B|) = (2, 2)` (`2 ≤ M₁ ≤ M₂`) and `(|A|, |B|) = (3, 1)` (`3 ≤ M₁, 2 ≤ M₂`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section TwoZerosAux

/-- Single ordered-pair `(i, j)` `D`-scaled `EFX₀` envy clause for `(z, d1, c2)`. -/
def efxPairObs (α β : Fin 4 → ℤ) (D : ℤ) (z d1 c2 : Fin 4 → ℕ) (i j : Fin 4) : Prop :=
  let vi : ℤ := (z i : ℤ) * α i + (d1 i : ℤ) * β i + (c2 i : ℤ) * D
  let vj : ℤ := (z j : ℤ) * α i + (d1 j : ℤ) * β i + (c2 j : ℤ) * D
  (1 ≤ z j ∧ vi < vj - α i) ∨
  (1 ≤ d1 j ∧ vi < vj - β i) ∨
  (D ≤ (c2 j : ℤ) * D ∧ vi < vj - D)

/-- Full 12-pair (`i ≠ j` in lexicographic `(0,1)..(3,2)` order) `D`-scaled `EFX₀` envy disjunction. -/
def efxAllObs12 (α β : Fin 4 → ℤ) (D : ℤ) (z d1 c2 : Fin 4 → ℕ) : Prop :=
  efxPairObs α β D z d1 c2 0 1 ∨ efxPairObs α β D z d1 c2 0 2 ∨ efxPairObs α β D z d1 c2 0 3 ∨
  efxPairObs α β D z d1 c2 1 0 ∨ efxPairObs α β D z d1 c2 1 2 ∨ efxPairObs α β D z d1 c2 1 3 ∨
  efxPairObs α β D z d1 c2 2 0 ∨ efxPairObs α β D z d1 c2 2 1 ∨ efxPairObs α β D z d1 c2 2 3 ∨
  efxPairObs α β D z d1 c2 3 0 ∨ efxPairObs α β D z d1 c2 3 1 ∨ efxPairObs α β D z d1 c2 3 2

/-- **Universal `D`-Scaled `m 0 = 2` Allocation-or-Obstruction Theorem**:
Every nonnegative type-count triple `(z, d1, c2)` summing to `(2, M₁, M₂)` with `∀ i, z i ≤ 1`
is either a strong `IsTypeCountEFX0 w` witness or triggers `efxAllObs12`. -/
theorem efx0_or_allObs12
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ M₂ : ℕ} (z d1 c2 : Fin 4 → ℕ)
    (hz_sum : z 0 + z 1 + z 2 + z 3 = 2)
    (hz_le : ∀ i : Fin 4, z i ≤ 1)
    (hd1_sum : d1 0 + d1 1 + d1 2 + d1 3 = M₁)
    (hc2_sum : c2 0 + c2 1 + c2 2 + c2 3 = M₂) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x ∧
      (∀ i : Fin 4, x i 0 ≤ 1)) ∨
    efxAllObs12 α β D z d1 c2 := by
  intro σ D α β
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  let x : Fin 4 → Fin 3 → ℕ := fun i k =>
    if k = 0 then z i else if k = 1 then d1 i else c2 i
  have hx_alloc : IsTypeCountAlloc
      (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then M₁ else M₂) x := by
    intro k
    rw [Fin.sum_univ_four]
    fin_cases k <;> simp [x] <;> omega
  have hx_le : ∀ i : Fin 4, x i 0 ≤ 1 := fun i => by simpa [x] using hz_le i
  by_cases hefx : IsTypeCountEFX0 w x
  · exact Or.inl ⟨x, hx_alloc, hefx, hx_le⟩
  · right
    unfold IsTypeCountEFX0 at hefx
    push Not at hefx
    rcases hefx with ⟨i, j, k, hxk, hgt⟩
    have hij : i ≠ j := by
      intro hEq; subst hEq
      have hwk : 0 < w i k := hpos i k
      linarith
    have hval : ∀ u : Fin 4, typeVal (w i) (x u) * σ i =
        (z u : ℤ) * α i + (d1 u : ℤ) * β i + (c2 u : ℤ) * D := by
      intro u
      unfold typeVal
      rw [Fin.sum_univ_three]
      dsimp [x, α, β]
      have h2 := hσD i
      calc ((z u : ℤ) * w i 0 + (d1 u : ℤ) * w i 1 + (c2 u : ℤ) * w i 2) * σ i
          = (z u : ℤ) * (w i 0 * σ i) + (d1 u : ℤ) * (w i 1 * σ i) +
            (c2 u : ℤ) * (w i 2 * σ i) := by ring
        _ = (z u : ℤ) * (w i 0 * σ i) + (d1 u : ℤ) * (w i 1 * σ i) + (c2 u : ℤ) * D := by rw [h2]
    have hmul := mul_lt_mul_of_pos_right hgt (hσ_pos i)
    have hpair : efxPairObs α β D z d1 c2 i j := by
      unfold efxPairObs
      fin_cases k
      · left
        have hz1 : 1 ≤ z j := by simpa [x] using hxk
        change typeVal (w i) (x i) * σ i < (typeVal (w i) (x j) - w i 0) * σ i at hmul
        refine ⟨hz1, ?_⟩
        have hvi := hval i; have hvj := hval j
        dsimp only [α] at hvi hvj ⊢
        linarith [show (typeVal (w i) (x j) - w i 0) * σ i =
          typeVal (w i) (x j) * σ i - w i 0 * σ i by ring]
      · right; left
        have hd1 : 1 ≤ d1 j := by simpa [x] using hxk
        change typeVal (w i) (x i) * σ i < (typeVal (w i) (x j) - w i 1) * σ i at hmul
        refine ⟨hd1, ?_⟩
        have hvi := hval i; have hvj := hval j
        dsimp only [β] at hvi hvj ⊢
        linarith [show (typeVal (w i) (x j) - w i 1) * σ i =
          typeVal (w i) (x j) * σ i - w i 1 * σ i by ring]
      · right; right
        have hc1 : 1 ≤ c2 j := by simpa [x] using hxk
        change typeVal (w i) (x i) * σ i < (typeVal (w i) (x j) - w i 2) * σ i at hmul
        have hcD : D ≤ (c2 j : ℤ) * D := by
          have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c2 j : ℤ)) (le_of_lt hD_pos)
          linarith
        refine ⟨hcD, ?_⟩
        have hvi := hval i; have hvj := hval j; have h2 := hσD i
        linarith [show (typeVal (w i) (x j) - w i 2) * σ i =
          typeVal (w i) (x j) * σ i - w i 2 * σ i by ring]
    unfold efxAllObs12
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · exact Or.inl hpair
    · exact Or.inr (Or.inl hpair)
    · exact Or.inr (Or.inr (Or.inl hpair))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hpair)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpair))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpair)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpair))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpair)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpair))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpair)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpair))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpair))))))))))

/-- **Subset 3-Level `(P, bFlag, -α)` Priority `b = 2` Water-Filling on `Fin 4`**:
Runs discrete priority water-filling over any nonempty agent subset `S ⊆ Fin 4` using the global
4-agent scale `D = ∏ l : Fin 4, w l 2` and `α i = w i 0 * σ i`. -/
theorem exists_subset_prio_waterfill_fin4
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (S : Finset (Fin 4)) (hS : S.Nonempty)
    (P : Fin 4 → ℤ) (M₂ : ℕ) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    ∃ c : Fin 4 → ℕ,
      (∀ i : Fin 4, i ∉ S → c i = 0) ∧
      (c 0 + c 1 + c 2 + c 3 = M₂) ∧
      (∀ i : Fin 4, 0 ≤ (c i : ℤ) * D) ∧
      (∀ j ∈ S, (c j : ℤ) * D = 0 ∨
        (D ≤ (c j : ℤ) * D ∧ ∀ i ∈ S, P j + (c j : ℤ) * D - D ≤ P i + (c i : ℤ) * D)) ∧
      (∀ i ∈ S, ∀ j ∈ S, w i 1 < w i 2 → w j 2 < w j 1 →
        (c j : ℤ) * D = 0 ∨ P j + (c j : ℤ) * D - D < P i + (c i : ℤ) * D) ∧
      (∀ i ∈ S, ∀ j ∈ S,
        ((w i 1 < w i 2 ∧ w j 1 < w j 2) ∨ (w i 2 < w i 1 ∧ w j 2 < w j 1)) →
        α i ≤ α j ∨ (c j : ℤ) * D = 0 ∨ P j + (c j : ℤ) * D - D < P i + (c i : ℤ) * D) := by
  intro σ D α
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hα_pos : ∀ i : Fin 4, 0 < α i := fun i => mul_pos (hpos i 0) (hσ_pos i)
  let L : ℤ := 1 + ∑ l : Fin 4, α l
  have hα_lt_L : ∀ i : Fin 4, α i < L := by
    intro i
    have hle : α i ≤ ∑ l : Fin 4, α l :=
      Finset.single_le_sum (f := α) (fun l _ => le_of_lt (hα_pos l)) (Finset.mem_univ i)
    dsimp [L]; linarith
  have hL_pos : 0 < L := by linarith [hα_pos 0, hα_lt_L 0]
  let bFlag : Fin 4 → ℤ := fun i => if w i 2 ≤ w i 1 then 1 else 0
  have hbFlag_bds : ∀ i : Fin 4, 0 ≤ bFlag i ∧ bFlag i ≤ 1 := by
    intro i; dsimp [bFlag]; split_ifs <;> omega
  have : Nonempty {i : Fin 4 // i ∈ S} := hS.to_subtype
  let Pkey : {i : Fin 4 // i ∈ S} → ℤ := fun u =>
    (2 * P u.1 + bFlag u.1) * L + (L - α u.1)
  let Dkey : ℤ := 2 * D * L
  have hDkey_pos : 0 < Dkey := mul_pos (by linarith) hL_pos
  rcases exists_discrete_waterfill Pkey hDkey_pos M₂ with ⟨cS, hcS_sum, hcS_wk⟩
  let c : Fin 4 → ℕ := fun i => if hi : i ∈ S then cS ⟨i, hi⟩ else 0
  have hc_out : ∀ i : Fin 4, i ∉ S → c i = 0 := fun i hi => by simp [c, hi]
  have hc_in : ∀ (i : Fin 4) (hi : i ∈ S), c i = cS ⟨i, hi⟩ := fun i hi => by simp [c, hi]
  have hc_sum : c 0 + c 1 + c 2 + c 3 = M₂ := by
    have htot : ∑ i : Fin 4, c i = M₂ := by
      have hsub : ∑ i : Fin 4, c i = ∑ i ∈ S, c i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => hc_out x hx)
      rw [hsub]
      have hattach : (∑ i ∈ S, c i) = ∑ u : {i : Fin 4 // i ∈ S}, cS u := by
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl (fun u _ => hc_in u.1 u.2)
      rw [hattach, hcS_sum]
    rw [← htot, Fin.sum_univ_four]
  have hrem_bds : ∀ i : Fin 4, 1 ≤ L - α i ∧ L - α i ≤ L - 1 := by
    intro i; have := hα_pos i; have := hα_lt_L i; omega
  have hsub_D : ∀ j : Fin 4, 1 ≤ c j →
      D ≤ (c j : ℤ) * D ∧ ((c j - 1 : ℕ) : ℤ) * D = (c j : ℤ) * D - D := by
    intro j hj
    constructor
    · have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c j : ℤ)) (le_of_lt hD_pos)
      linarith
    · have : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
      rw [this]; ring
  refine ⟨c, hc_out, hc_sum, fun i => mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos), ?_, ?_, ?_⟩
  · intro j hjS
    by_cases hcj0 : c j = 0
    · left; simp [hcj0]
    · right
      have hcj1 : 1 ≤ c j := by omega
      have ⟨hcjD, hcj_sub⟩ := hsub_D j hcj1
      refine ⟨hcjD, fun i hiS => ?_⟩
      have hcjS1 : 1 ≤ cS ⟨j, hjS⟩ := by rw [← hc_in j hjS]; exact hcj1
      have hwk := hcS_wk ⟨i, hiS⟩ ⟨j, hjS⟩ hcjS1
      dsimp [Pkey, Dkey] at hwk
      rw [← hc_in i hiS, ← hc_in j hjS] at hwk
      have hri := hrem_bds i; have hrj := hrem_bds j
      have hbi := hbFlag_bds i; have hbj := hbFlag_bds j
      let qj : ℤ := 2 * (P j + ((c j - 1 : ℕ) : ℤ) * D) + bFlag j
      let qi : ℤ := 2 * (P i + (c i : ℤ) * D) + bFlag i
      have hmulL : (qj - qi) * L ≤ L - 2 := by
        have hid : (qj - qi) * L =
            ((2 * P j + bFlag j) * L + ((c j - 1 : ℕ) : ℤ) * (2 * D * L)) -
            ((2 * P i + bFlag i) * L + (c i : ℤ) * (2 * D * L)) := by
          dsimp [qj, qi]; ring
        linarith
      have hq_le : qj ≤ qi := by
        by_contra hgt; push Not at hgt
        have h1 : 1 * L ≤ (qj - qi) * L := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hL_pos)
        linarith
      dsimp [qj, qi] at hq_le
      rw [hcj_sub] at hq_le; omega
  · intro i hiS j hjS hi_lt hj_lt
    by_cases hcj0 : c j = 0
    · left; simp [hcj0]
    · right
      have hcj1 : 1 ≤ c j := by omega
      have ⟨_, hcj_sub⟩ := hsub_D j hcj1
      have hcjS1 : 1 ≤ cS ⟨j, hjS⟩ := by rw [← hc_in j hjS]; exact hcj1
      have hwk := hcS_wk ⟨i, hiS⟩ ⟨j, hjS⟩ hcjS1
      have hfi : bFlag i = 0 := by dsimp [bFlag]; simp [not_le.mpr hi_lt]
      have hfj : bFlag j = 1 := by dsimp [bFlag]; simp [le_of_lt hj_lt]
      dsimp [Pkey, Dkey] at hwk
      rw [← hc_in i hiS, ← hc_in j hjS, hfi, hfj] at hwk
      have hri := hrem_bds i; have hrj := hrem_bds j
      let qj : ℤ := 2 * (P j + ((c j - 1 : ℕ) : ℤ) * D) + 1
      let qi : ℤ := 2 * (P i + (c i : ℤ) * D)
      have hmulL : (qj - qi) * L ≤ L - 2 := by
        have hid : (qj - qi) * L =
            ((2 * P j + 1) * L + ((c j - 1 : ℕ) : ℤ) * (2 * D * L)) -
            ((2 * P i + 0) * L + (c i : ℤ) * (2 * D * L)) := by
          dsimp [qj, qi]; ring
        linarith
      have hq_le : qj ≤ qi := by
        by_contra hgt; push Not at hgt
        have h1 : 1 * L ≤ (qj - qi) * L := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hL_pos)
        linarith
      dsimp [qj, qi] at hq_le
      rw [hcj_sub] at hq_le; omega
  · intro i hiS j hjS hsame
    by_cases hα : α i ≤ α j
    · exact Or.inl hα
    · push Not at hα
      by_cases hcj0 : c j = 0
      · exact Or.inr (Or.inl (by simp [hcj0]))
      · right; right
        have hcj1 : 1 ≤ c j := by omega
        have ⟨_, hcj_sub⟩ := hsub_D j hcj1
        have hcjS1 : 1 ≤ cS ⟨j, hjS⟩ := by rw [← hc_in j hjS]; exact hcj1
        have hwk := hcS_wk ⟨i, hiS⟩ ⟨j, hjS⟩ hcjS1
        have hfeq : bFlag i = bFlag j := by
          rcases hsame with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · dsimp [bFlag]; simp [not_le.mpr hi, not_le.mpr hj]
          · dsimp [bFlag]; simp [le_of_lt hi, le_of_lt hj]
        dsimp [Pkey, Dkey] at hwk
        rw [← hc_in i hiS, ← hc_in j hjS, hfeq] at hwk
        let δ : ℤ := (P j + ((c j - 1 : ℕ) : ℤ) * D) - (P i + (c i : ℤ) * D)
        have hmulL : 2 * δ * L ≤ -1 := by
          have hid : 2 * δ * L =
              ((2 * P j + bFlag j) * L + ((c j - 1 : ℕ) : ℤ) * (2 * D * L)) -
              ((2 * P i + bFlag j) * L + (c i : ℤ) * (2 * D * L)) := by
            dsimp [δ]; ring
          linarith
        have hδ_neg : δ ≤ -1 := by
          by_contra hnn; push Not at hnn
          have h0 : 0 ≤ 2 * δ * L :=
            mul_nonneg (mul_nonneg (by norm_num) (by omega)) (le_of_lt hL_pos)
          linarith
        dsimp [δ] at hδ_neg
        rw [hcj_sub] at hδ_neg; omega

/-- Any two equal-price agents `u₁, u₂ ∈ S` in water-filling have counts differing by at most `1`. -/
theorem equal_price_pair_diff_D
    {D : ℤ} (hD : 0 < D) {S : Finset (Fin 4)} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hc_step : ∀ j ∈ S, (c j : ℤ) * D = 0 ∨
      (D ≤ (c j : ℤ) * D ∧ ∀ i ∈ S, P j + (c j : ℤ) * D - D ≤ P i + (c i : ℤ) * D))
    {u₁ u₂ : Fin 4} (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (hP : P u₁ = P u₂) :
    (c u₁ : ℤ) * D = (c u₂ : ℤ) * D ∨
    (c u₁ : ℤ) * D = (c u₂ : ℤ) * D + D ∨
    (c u₂ : ℤ) * D = (c u₁ : ℤ) * D + D := by
  have h12 : c u₁ ≤ c u₂ + 1 := by
    rcases hc_step u₁ hu₁ with h0 | ⟨_, hle⟩
    · have hc0 : c u₁ = 0 := by
        have := mul_eq_zero.mp h0; omega
      omega
    · have h := hle u₂ hu₂
      rw [hP] at h
      by_contra hgt; push Not at hgt
      have hm := mul_le_mul_of_nonneg_right (by omega : ((c u₂ : ℤ) + 2) ≤ (c u₁ : ℤ)) (le_of_lt hD)
      linarith
  have h21 : c u₂ ≤ c u₁ + 1 := by
    rcases hc_step u₂ hu₂ with h0 | ⟨_, hle⟩
    · have hc0 : c u₂ = 0 := by
        have := mul_eq_zero.mp h0; omega
      omega
    · have h := hle u₁ hu₁
      rw [← hP] at h
      by_contra hgt; push Not at hgt
      have hm := mul_le_mul_of_nonneg_right (by omega : ((c u₁ : ℤ) + 2) ≤ (c u₂ : ℤ)) (le_of_lt hD)
      linarith
  have hcases : c u₁ = c u₂ ∨ c u₁ = c u₂ + 1 ∨ c u₂ = c u₁ + 1 := by omega
  rcases hcases with h | h | h
  · left; rw [h]
  · right; left; rw [h]; push_cast; ring
  · right; right; rw [h]; push_cast; ring

/-- Universal 6-branch mod-2 parity coupling across `(c s₁ + c s₂) + (c uₐ + c u_b) = M₂`
with `hu = (c uₐ + c u_b) / 2` and `|c s₁ - c s₂| ≤ 1`. -/
theorem wf4_mod2_parity_general
    {D : ℤ} (hD : 0 < D) {M₂ : ℕ} {c : Fin 4 → ℕ}
    {s₁ s₂ uₐ u_b : Fin 4}
    (hsum4 : c s₁ + c s₂ + c uₐ + c u_b = M₂)
    (hdiff_s : (c s₁ : ℤ) * D = (c s₂ : ℤ) * D ∨
      (c s₁ : ℤ) * D = (c s₂ : ℤ) * D + D ∨
      (c s₂ : ℤ) * D = (c s₁ : ℤ) * D + D) :
    let HM2 : ℤ := ((M₂ / 2 : ℕ) : ℤ) * D
    let Hu : ℤ := (((c uₐ + c u_b) / 2 : ℕ) : ℤ) * D
    0 ≤ Hu ∧
    (((M₂ : ℤ) * D = 2 * HM2 ∧ (c s₁ : ℤ) * D = (c s₂ : ℤ) * D ∧
      (c uₐ : ℤ) * D + (c u_b : ℤ) * D = 2 * Hu) ∨
     ((M₂ : ℤ) * D = 2 * HM2 ∧ (c s₁ : ℤ) * D = (c s₂ : ℤ) * D + D ∧
      (c uₐ : ℤ) * D + (c u_b : ℤ) * D = 2 * Hu + D) ∨
     ((M₂ : ℤ) * D = 2 * HM2 ∧ (c s₂ : ℤ) * D = (c s₁ : ℤ) * D + D ∧
      (c uₐ : ℤ) * D + (c u_b : ℤ) * D = 2 * Hu + D) ∨
     ((M₂ : ℤ) * D = 2 * HM2 + D ∧ (c s₁ : ℤ) * D = (c s₂ : ℤ) * D ∧
      (c uₐ : ℤ) * D + (c u_b : ℤ) * D = 2 * Hu + D) ∨
     ((M₂ : ℤ) * D = 2 * HM2 + D ∧ (c s₁ : ℤ) * D = (c s₂ : ℤ) * D + D ∧
      (c uₐ : ℤ) * D + (c u_b : ℤ) * D = 2 * Hu) ∨
     ((M₂ : ℤ) * D = 2 * HM2 + D ∧ (c s₂ : ℤ) * D = (c s₁ : ℤ) * D + D ∧
      (c uₐ : ℤ) * D + (c u_b : ℤ) * D = 2 * Hu)) := by
  intro HM2 Hu
  have hne : D ≠ 0 := ne_of_gt hD
  have hs_nat : c s₁ = c s₂ ∨ c s₁ = c s₂ + 1 ∨ c s₂ = c s₁ + 1 := by
    rcases hdiff_s with h | h | h
    · left; exact Int.ofNat.inj (mul_right_cancel₀ hne h)
    · right; left
      have : (c s₁ : ℤ) * D = ((c s₂ + 1 : ℕ) : ℤ) * D := by push_cast; linarith
      exact Int.ofNat.inj (mul_right_cancel₀ hne this)
    · right; right
      have : (c s₂ : ℤ) * D = ((c s₁ + 1 : ℕ) : ℤ) * D := by push_cast; linarith
      exact Int.ofNat.inj (mul_right_cancel₀ hne this)
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD), ?_⟩
  rcases Nat.mod_two_eq_zero_or_one M₂ with hm0 | hm1
  · have hM : (M₂ : ℤ) * D = 2 * HM2 := by
      dsimp only [HM2]; have h2 : (M₂ : ℤ) = 2 * ((M₂ / 2 : ℕ) : ℤ) := by omega
      (conv_lhs => rw [h2]); ring
    rcases hs_nat with hs | hs | hs
    · left
      have hu : (c uₐ : ℤ) + (c u_b : ℤ) = 2 * (((c uₐ + c u_b) / 2 : ℕ) : ℤ) := by omega
      refine ⟨hM, by rw [hs], ?_⟩
      dsimp only [Hu]; calc (c uₐ : ℤ) * D + (c u_b : ℤ) * D = ((c uₐ : ℤ) + (c u_b : ℤ)) * D := by ring
        _ = 2 * ((((c uₐ + c u_b) / 2 : ℕ) : ℤ) * D) := by rw [hu]; ring
    · right; left
      have hu : (c uₐ : ℤ) + (c u_b : ℤ) = 2 * (((c uₐ + c u_b) / 2 : ℕ) : ℤ) + 1 := by omega
      refine ⟨hM, by rw [hs]; push_cast; ring, ?_⟩
      dsimp only [Hu]; calc (c uₐ : ℤ) * D + (c u_b : ℤ) * D = ((c uₐ : ℤ) + (c u_b : ℤ)) * D := by ring
        _ = 2 * ((((c uₐ + c u_b) / 2 : ℕ) : ℤ) * D) + D := by rw [hu]; ring
    · right; right; left
      have hu : (c uₐ : ℤ) + (c u_b : ℤ) = 2 * (((c uₐ + c u_b) / 2 : ℕ) : ℤ) + 1 := by omega
      refine ⟨hM, by rw [hs]; push_cast; ring, ?_⟩
      dsimp only [Hu]; calc (c uₐ : ℤ) * D + (c u_b : ℤ) * D = ((c uₐ : ℤ) + (c u_b : ℤ)) * D := by ring
        _ = 2 * ((((c uₐ + c u_b) / 2 : ℕ) : ℤ) * D) + D := by rw [hu]; ring
  · have hM : (M₂ : ℤ) * D = 2 * HM2 + D := by
      dsimp only [HM2]; have h2 : (M₂ : ℤ) = 2 * ((M₂ / 2 : ℕ) : ℤ) + 1 := by omega
      (conv_lhs => rw [h2]); ring
    rcases hs_nat with hs | hs | hs
    · right; right; right; left
      have hu : (c uₐ : ℤ) + (c u_b : ℤ) = 2 * (((c uₐ + c u_b) / 2 : ℕ) : ℤ) + 1 := by omega
      refine ⟨hM, by rw [hs], ?_⟩
      dsimp only [Hu]; calc (c uₐ : ℤ) * D + (c u_b : ℤ) * D = ((c uₐ : ℤ) + (c u_b : ℤ)) * D := by ring
        _ = 2 * ((((c uₐ + c u_b) / 2 : ℕ) : ℤ) * D) + D := by rw [hu]; ring
    · right; right; right; right; left
      have hu : (c uₐ : ℤ) + (c u_b : ℤ) = 2 * (((c uₐ + c u_b) / 2 : ℕ) : ℤ) := by omega
      refine ⟨hM, by rw [hs]; push_cast; ring, ?_⟩
      dsimp only [Hu]; calc (c uₐ : ℤ) * D + (c u_b : ℤ) * D = ((c uₐ : ℤ) + (c u_b : ℤ)) * D := by ring
        _ = 2 * ((((c uₐ + c u_b) / 2 : ℕ) : ℤ) * D) := by rw [hu]; ring
    · right; right; right; right; right
      have hu : (c uₐ : ℤ) + (c u_b : ℤ) = 2 * (((c uₐ + c u_b) / 2 : ℕ) : ℤ) := by omega
      refine ⟨hM, by rw [hs]; push_cast; ring, ?_⟩
      dsimp only [Hu]; calc (c uₐ : ℤ) * D + (c u_b : ℤ) * D = ((c uₐ : ℤ) + (c u_b : ℤ)) * D := by ring
        _ = 2 * ((((c uₐ + c u_b) / 2 : ℕ) : ℤ) * D) := by rw [hu]; ring

/-- Coupled 9-branch mod-2 parity decomposition when `P uₐ = P u_b` (`|c uₐ - c u_b| ≤ 1`). -/
theorem wf4_mod2_parity_equal
    {D : ℤ} (hD : 0 < D) {M₂ : ℕ} {c : Fin 4 → ℕ}
    {s₁ s₂ uₐ u_b : Fin 4}
    (hsum4 : c s₁ + c s₂ + c uₐ + c u_b = M₂)
    (hdiff_s : (c s₁ : ℤ) * D = (c s₂ : ℤ) * D ∨
      (c s₁ : ℤ) * D = (c s₂ : ℤ) * D + D ∨
      (c s₂ : ℤ) * D = (c s₁ : ℤ) * D + D)
    (hdiff_u : (c uₐ : ℤ) * D = (c u_b : ℤ) * D ∨
      (c uₐ : ℤ) * D = (c u_b : ℤ) * D + D ∨
      (c u_b : ℤ) * D = (c uₐ : ℤ) * D + D) :
    let HM2 : ℤ := ((M₂ / 2 : ℕ) : ℤ) * D
    let Hu : ℤ := (((c uₐ + c u_b) / 2 : ℕ) : ℤ) * D
    0 ≤ Hu ∧
    (((M₂ : ℤ) * D = 2 * HM2 ∧ (c s₁ : ℤ) * D = (c s₂ : ℤ) * D ∧
      (c uₐ : ℤ) * D = Hu ∧ (c u_b : ℤ) * D = Hu) ∨
     ((M₂ : ℤ) * D = 2 * HM2 ∧ (c s₁ : ℤ) * D = (c s₂ : ℤ) * D + D ∧
      (c uₐ : ℤ) * D = Hu + D ∧ (c u_b : ℤ) * D = Hu) ∨
     ((M₂ : ℤ) * D = 2 * HM2 ∧ (c s₁ : ℤ) * D = (c s₂ : ℤ) * D + D ∧
      (c uₐ : ℤ) * D = Hu ∧ (c u_b : ℤ) * D = Hu + D) ∨
     ((M₂ : ℤ) * D = 2 * HM2 ∧ (c s₂ : ℤ) * D = (c s₁ : ℤ) * D + D ∧
      (c uₐ : ℤ) * D = Hu + D ∧ (c u_b : ℤ) * D = Hu) ∨
     ((M₂ : ℤ) * D = 2 * HM2 ∧ (c s₂ : ℤ) * D = (c s₁ : ℤ) * D + D ∧
      (c uₐ : ℤ) * D = Hu ∧ (c u_b : ℤ) * D = Hu + D) ∨
     ((M₂ : ℤ) * D = 2 * HM2 + D ∧ (c s₁ : ℤ) * D = (c s₂ : ℤ) * D ∧
      (c uₐ : ℤ) * D = Hu + D ∧ (c u_b : ℤ) * D = Hu) ∨
     ((M₂ : ℤ) * D = 2 * HM2 + D ∧ (c s₁ : ℤ) * D = (c s₂ : ℤ) * D ∧
      (c uₐ : ℤ) * D = Hu ∧ (c u_b : ℤ) * D = Hu + D) ∨
     ((M₂ : ℤ) * D = 2 * HM2 + D ∧ (c s₁ : ℤ) * D = (c s₂ : ℤ) * D + D ∧
      (c uₐ : ℤ) * D = Hu ∧ (c u_b : ℤ) * D = Hu) ∨
     ((M₂ : ℤ) * D = 2 * HM2 + D ∧ (c s₂ : ℤ) * D = (c s₁ : ℤ) * D + D ∧
      (c uₐ : ℤ) * D = Hu ∧ (c u_b : ℤ) * D = Hu)) := by
  intro HM2 Hu
  have ⟨hHu, hgen⟩ := wf4_mod2_parity_general hD hsum4 hdiff_s
  refine ⟨hHu, ?_⟩
  have hne : D ≠ 0 := ne_of_gt hD
  have hu_nat : c uₐ = c u_b ∨ c uₐ = c u_b + 1 ∨ c u_b = c uₐ + 1 := by
    rcases hdiff_u with h | h | h
    · left; exact Int.ofNat.inj (mul_right_cancel₀ hne h)
    · right; left
      have : (c uₐ : ℤ) * D = ((c u_b + 1 : ℕ) : ℤ) * D := by push_cast; linarith
      exact Int.ofNat.inj (mul_right_cancel₀ hne this)
    · right; right
      have : (c u_b : ℤ) * D = ((c uₐ + 1 : ℕ) : ℤ) * D := by push_cast; linarith
      exact Int.ofNat.inj (mul_right_cancel₀ hne this)
  let q_u : ℕ := (c uₐ + c u_b) / 2
  have hHu_eq : Hu = (q_u : ℤ) * D := rfl
  have heven : (c uₐ : ℤ) * D + (c u_b : ℤ) * D = 2 * Hu →
      (c uₐ : ℤ) * D = Hu ∧ (c u_b : ℤ) * D = Hu := by
    intro hsum_u
    rw [hHu_eq] at hsum_u ⊢
    have hmul : ((c uₐ + c u_b : ℕ) : ℤ) * D = ((2 * q_u : ℕ) : ℤ) * D := by
      push_cast; linarith
    have hnat : c uₐ + c u_b = 2 * q_u :=
      Int.ofNat.inj (mul_right_cancel₀ hne hmul)
    have heq : c uₐ = q_u ∧ c u_b = q_u := by omega
    rw [heq.1, heq.2]; exact ⟨rfl, rfl⟩
  have hodd : (c uₐ : ℤ) * D + (c u_b : ℤ) * D = 2 * Hu + D →
      ((c uₐ : ℤ) * D = Hu + D ∧ (c u_b : ℤ) * D = Hu) ∨
      ((c uₐ : ℤ) * D = Hu ∧ (c u_b : ℤ) * D = Hu + D) := by
    intro hsum_u
    rw [hHu_eq] at hsum_u ⊢
    have hmul : ((c uₐ + c u_b : ℕ) : ℤ) * D = ((2 * q_u + 1 : ℕ) : ℤ) * D := by
      push_cast; linarith
    have hnat : c uₐ + c u_b = 2 * q_u + 1 :=
      Int.ofNat.inj (mul_right_cancel₀ hne hmul)
    have hcases : (c uₐ = q_u + 1 ∧ c u_b = q_u) ∨
        (c uₐ = q_u ∧ c u_b = q_u + 1) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; rw [ha, hb]; refine ⟨by push_cast; ring, rfl⟩
    · right; rw [ha, hb]; refine ⟨rfl, by push_cast; ring⟩
  rcases hgen with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have ⟨ha, hb⟩ := heven h3; exact Or.inl ⟨h1, h2, ha, hb⟩
  · rcases hodd h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr (Or.inl ⟨h1, h2, ha, hb⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, ha, hb⟩))
  · rcases hodd h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, ha, hb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, ha, hb⟩))))
  · rcases hodd h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, ha, hb⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, ha, hb⟩))))))
  · have ⟨ha, hb⟩ := heven h3
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, ha, hb⟩)))))))
  · have ⟨ha, hb⟩ := heven h3
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, ha, hb⟩)))))))

/-- Closed-form Euclidean division-by-`D` and division-by-`4` decomposition for `QW4` (`d_a = d_b`). -/
theorem qw4_div_eq_cases {D : ℤ} (hD : 0 < D) (M₂ : ℕ) (Ps_raw : ℤ) :
    let ps : ℤ := Ps_raw / D
    let Ps : ℤ := ps * D
    let HPs : ℤ := (ps / 2) * D
    let QM2 : ℤ := ((M₂ / 4 : ℕ) : ℤ) * D
    let l0 : ℤ := ((M₂ : ℤ) + 2 * ps) / 4
    let LD : ℤ := l0 * D
    Ps_raw - D < Ps ∧ Ps ≤ Ps_raw ∧
    (Ps = 2 * HPs ∨ Ps = 2 * HPs + D) ∧
    (LD = QM2 + HPs ∨ LD = QM2 + HPs + D) ∧
    (((M₂ : ℤ) * D + 2 * Ps = 4 * LD ∧ ((M₂ : ℤ) + 2 * ps) % 4 = 0) ∨
     ((M₂ : ℤ) * D + 2 * Ps = 4 * LD + D ∧ ((M₂ : ℤ) + 2 * ps) % 4 = 1) ∨
     ((M₂ : ℤ) * D + 2 * Ps = 4 * LD + 2 * D ∧ ((M₂ : ℤ) + 2 * ps) % 4 = 2) ∨
     ((M₂ : ℤ) * D + 2 * Ps = 4 * LD + 3 * D ∧ ((M₂ : ℤ) + 2 * ps) % 4 = 3)) := by
  intro ps Ps HPs QM2 l0 LD
  have hmodD_nn : 0 ≤ Ps_raw % D := Int.emod_nonneg Ps_raw (ne_of_gt hD)
  have hmodD_lt : Ps_raw % D < D := Int.emod_lt_of_pos Ps_raw hD
  have hdivD : D * (Ps_raw / D) + Ps_raw % D = Ps_raw := Int.mul_ediv_add_emod Ps_raw D
  have hPs_gt : Ps_raw - D < Ps := by dsimp only [Ps, ps]; linarith
  have hPs_le : Ps ≤ Ps_raw := by dsimp only [Ps, ps]; linarith
  have hps2 : ps = 2 * (ps / 2) ∨ ps = 2 * (ps / 2) + 1 := by omega
  have hPs_par : Ps = 2 * HPs ∨ Ps = 2 * HPs + D := by
    rcases hps2 with h | h
    · left; dsimp only [Ps, HPs]; (conv_lhs => rw [h]); ring
    · right; dsimp only [Ps, HPs]; (conv_lhs => rw [h]); ring
  have hl0 : l0 = ((M₂ / 4 : ℕ) : ℤ) + ps / 2 ∨ l0 = ((M₂ / 4 : ℕ) : ℤ) + ps / 2 + 1 := by
    dsimp only [l0]; omega
  have hLD_cases : LD = QM2 + HPs ∨ LD = QM2 + HPs + D := by
    rcases hl0 with h | h
    · left; dsimp only [LD, QM2, HPs]; rw [h]; ring
    · right; dsimp only [LD, QM2, HPs]; rw [h]; ring
  let T : ℤ := (M₂ : ℤ) + 2 * ps
  have hT4 : T % 4 = 0 ∨ T % 4 = 1 ∨ T % 4 = 2 ∨ T % 4 = 3 := by omega
  have hT_eq : 4 * l0 + T % 4 = T := by dsimp only [l0, T]; omega
  refine ⟨hPs_gt, hPs_le, hPs_par, hLD_cases, ?_⟩
  rcases hT4 with hr | hr | hr | hr
  · left; refine ⟨?_, hr⟩; dsimp only [Ps, LD]; have : T = 4 * l0 := by omega
    calc (M₂ : ℤ) * D + 2 * (ps * D) = T * D := by dsimp only [T]; ring
      _ = 4 * (l0 * D) := by rw [this]; ring
  · right; left; refine ⟨?_, hr⟩; dsimp only [Ps, LD]; have : T = 4 * l0 + 1 := by omega
    calc (M₂ : ℤ) * D + 2 * (ps * D) = T * D := by dsimp only [T]; ring
      _ = 4 * (l0 * D) + D := by rw [this]; ring
  · right; right; left; refine ⟨?_, hr⟩; dsimp only [Ps, LD]; have : T = 4 * l0 + 2 := by omega
    calc (M₂ : ℤ) * D + 2 * (ps * D) = T * D := by dsimp only [T]; ring
      _ = 4 * (l0 * D) + 2 * D := by rw [this]; ring
  · right; right; right; refine ⟨?_, hr⟩; dsimp only [Ps, LD]; have : T = 4 * l0 + 3 := by omega
    calc (M₂ : ℤ) * D + 2 * (ps * D) = T * D := by dsimp only [T]; ring
      _ = 4 * (l0 * D) + 3 * D := by rw [this]; ring

/-- Closed-form Euclidean division-by-`D` and division-by-`4` decomposition for `QW4` (`d_a > d_b`). -/
theorem qw4_div_asym_cases {D : ℤ} (hD : 0 < D) (M₂ : ℕ) (Ps_raw Pa_raw : ℤ) :
    let ps : ℤ := Ps_raw / D
    let pa : ℤ := Pa_raw / D
    let Ps : ℤ := ps * D
    let HPs : ℤ := (ps / 2) * D
    let Pa : ℤ := pa * D
    let QPa : ℤ := (pa / 4) * D
    let QM2 : ℤ := ((M₂ / 4 : ℕ) : ℤ) * D
    let l0 : ℤ := ((M₂ : ℤ) + 2 * ps + pa) / 4
    let LD : ℤ := l0 * D
    Ps_raw - D < Ps ∧ Ps ≤ Ps_raw ∧
    Pa_raw - D < Pa ∧ Pa ≤ Pa_raw ∧
    (Ps = 2 * HPs ∨ Ps = 2 * HPs + D) ∧
    (Pa = 4 * QPa ∨ Pa = 4 * QPa + D ∨ Pa = 4 * QPa + 2 * D ∨ Pa = 4 * QPa + 3 * D) ∧
    (LD = QM2 + HPs + QPa ∨ LD = QM2 + HPs + QPa + D ∨ LD = QM2 + HPs + QPa + 2 * D) ∧
    (((M₂ : ℤ) * D + 2 * Ps + Pa = 4 * LD ∧ ((M₂ : ℤ) + 2 * ps + pa) % 4 = 0) ∨
     ((M₂ : ℤ) * D + 2 * Ps + Pa = 4 * LD + D ∧ ((M₂ : ℤ) + 2 * ps + pa) % 4 = 1) ∨
     ((M₂ : ℤ) * D + 2 * Ps + Pa = 4 * LD + 2 * D ∧ ((M₂ : ℤ) + 2 * ps + pa) % 4 = 2) ∨
     ((M₂ : ℤ) * D + 2 * Ps + Pa = 4 * LD + 3 * D ∧ ((M₂ : ℤ) + 2 * ps + pa) % 4 = 3)) := by
  intro ps pa Ps HPs Pa QPa QM2 l0 LD
  have hmodDs_nn : 0 ≤ Ps_raw % D := Int.emod_nonneg Ps_raw (ne_of_gt hD)
  have hmodDs_lt : Ps_raw % D < D := Int.emod_lt_of_pos Ps_raw hD
  have hdivDs : D * (Ps_raw / D) + Ps_raw % D = Ps_raw := Int.mul_ediv_add_emod Ps_raw D
  have hmodDa_nn : 0 ≤ Pa_raw % D := Int.emod_nonneg Pa_raw (ne_of_gt hD)
  have hmodDa_lt : Pa_raw % D < D := Int.emod_lt_of_pos Pa_raw hD
  have hdivDa : D * (Pa_raw / D) + Pa_raw % D = Pa_raw := Int.mul_ediv_add_emod Pa_raw D
  have hPs_gt : Ps_raw - D < Ps := by dsimp only [Ps, ps]; linarith
  have hPs_le : Ps ≤ Ps_raw := by dsimp only [Ps, ps]; linarith
  have hPa_gt : Pa_raw - D < Pa := by dsimp only [Pa, pa]; linarith
  have hPa_le : Pa ≤ Pa_raw := by dsimp only [Pa, pa]; linarith
  have hps2 : ps = 2 * (ps / 2) ∨ ps = 2 * (ps / 2) + 1 := by omega
  have hPs_par : Ps = 2 * HPs ∨ Ps = 2 * HPs + D := by
    rcases hps2 with h | h
    · left; dsimp only [Ps, HPs]; (conv_lhs => rw [h]); ring
    · right; dsimp only [Ps, HPs]; (conv_lhs => rw [h]); ring
  have hpa4 : pa = 4 * (pa / 4) ∨ pa = 4 * (pa / 4) + 1 ∨
      pa = 4 * (pa / 4) + 2 ∨ pa = 4 * (pa / 4) + 3 := by omega
  have hPa_par : Pa = 4 * QPa ∨ Pa = 4 * QPa + D ∨ Pa = 4 * QPa + 2 * D ∨ Pa = 4 * QPa + 3 * D := by
    rcases hpa4 with h | h | h | h
    · left; dsimp only [Pa, QPa]; (conv_lhs => rw [h]); ring
    · right; left; dsimp only [Pa, QPa]; (conv_lhs => rw [h]); ring
    · right; right; left; dsimp only [Pa, QPa]; (conv_lhs => rw [h]); ring
    · right; right; right; dsimp only [Pa, QPa]; (conv_lhs => rw [h]); ring
  have hl0 : l0 = ((M₂ / 4 : ℕ) : ℤ) + ps / 2 + pa / 4 ∨
      l0 = ((M₂ / 4 : ℕ) : ℤ) + ps / 2 + pa / 4 + 1 ∨
      l0 = ((M₂ / 4 : ℕ) : ℤ) + ps / 2 + pa / 4 + 2 := by
    dsimp only [l0]; omega
  have hLD_cases : LD = QM2 + HPs + QPa ∨ LD = QM2 + HPs + QPa + D ∨
      LD = QM2 + HPs + QPa + 2 * D := by
    rcases hl0 with h | h | h
    · left; dsimp only [LD, QM2, HPs, QPa]; rw [h]; ring
    · right; left; dsimp only [LD, QM2, HPs, QPa]; rw [h]; ring
    · right; right; dsimp only [LD, QM2, HPs, QPa]; rw [h]; ring
  let T : ℤ := (M₂ : ℤ) + 2 * ps + pa
  have hT4 : T % 4 = 0 ∨ T % 4 = 1 ∨ T % 4 = 2 ∨ T % 4 = 3 := by omega
  have hT_eq : 4 * l0 + T % 4 = T := by dsimp only [l0, T]; omega
  refine ⟨hPs_gt, hPs_le, hPa_gt, hPa_le, hPs_par, hPa_par, hLD_cases, ?_⟩
  rcases hT4 with hr | hr | hr | hr
  · left; refine ⟨?_, hr⟩; dsimp only [Ps, Pa, LD]; have : T = 4 * l0 := by omega
    calc (M₂ : ℤ) * D + 2 * (ps * D) + pa * D = T * D := by dsimp only [T]; ring
      _ = 4 * (l0 * D) := by rw [this]; ring
  · right; left; refine ⟨?_, hr⟩; dsimp only [Ps, Pa, LD]; have : T = 4 * l0 + 1 := by omega
    calc (M₂ : ℤ) * D + 2 * (ps * D) + pa * D = T * D := by dsimp only [T]; ring
      _ = 4 * (l0 * D) + D := by rw [this]; ring
  · right; right; left; refine ⟨?_, hr⟩; dsimp only [Ps, Pa, LD]; have : T = 4 * l0 + 2 := by omega
    calc (M₂ : ℤ) * D + 2 * (ps * D) + pa * D = T * D := by dsimp only [T]; ring
      _ = 4 * (l0 * D) + 2 * D := by rw [this]; ring
  · right; right; right; refine ⟨?_, hr⟩; dsimp only [Ps, Pa, LD]; have : T = 4 * l0 + 3 := by omega
    calc (M₂ : ℤ) * D + 2 * (ps * D) + pa * D = T * D := by dsimp only [T]; ring
      _ = 4 * (l0 * D) + 3 * D := by rw [this]; ring

/-- Signed `D`-scaled count tuple `(c_int i * D)` check for `QW4` stencil points. -/
def efxSignedPairObs (α β : Fin 4 → ℤ) (D : ℤ) (z d1 : Fin 4 → ℕ) (C : Fin 4 → ℤ)
    (i j : Fin 4) : Prop :=
  let vi : ℤ := (z i : ℤ) * α i + (d1 i : ℤ) * β i + C i
  let vj : ℤ := (z j : ℤ) * α i + (d1 j : ℤ) * β i + C j
  (1 ≤ z j ∧ vi < vj - α i) ∨
  (1 ≤ d1 j ∧ vi < vj - β i) ∨
  (D ≤ C j ∧ vi < vj - D)

/-- Full 12-pair signed `D`-scaled `EFX₀` envy disjunction. -/
def efxSignedAllObs12 (α β : Fin 4 → ℤ) (D : ℤ) (z d1 : Fin 4 → ℕ) (C : Fin 4 → ℤ) : Prop :=
  efxSignedPairObs α β D z d1 C 0 1 ∨ efxSignedPairObs α β D z d1 C 0 2 ∨ efxSignedPairObs α β D z d1 C 0 3 ∨
  efxSignedPairObs α β D z d1 C 1 0 ∨ efxSignedPairObs α β D z d1 C 1 2 ∨ efxSignedPairObs α β D z d1 C 1 3 ∨
  efxSignedPairObs α β D z d1 C 2 0 ∨ efxSignedPairObs α β D z d1 C 2 1 ∨ efxSignedPairObs α β D z d1 C 2 3 ∨
  efxSignedPairObs α β D z d1 C 3 0 ∨ efxSignedPairObs α β D z d1 C 3 1 ∨ efxSignedPairObs α β D z d1 C 3 2

theorem qw4_signed_bundle_efx0_or_obs
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ M₂ : ℕ} (z d1 : Fin 4 → ℕ) (c_int : Fin 4 → ℤ)
    (hz_sum : z 0 + z 1 + z 2 + z 3 = 2)
    (hz_le : ∀ i : Fin 4, z i ≤ 1)
    (hd1_sum : d1 0 + d1 1 + d1 2 + d1 3 = M₁)
    (hc_sum : (c_int 0 + c_int 1 + c_int 2 + c_int 3) * (∏ l : Fin 4, w l 2) =
      (M₂ : ℤ) * (∏ l : Fin 4, w l 2)) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    let C : Fin 4 → ℤ := fun i => c_int i * D
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x ∧
      (∀ i : Fin 4, x i 0 ≤ 1)) ∨
    C 0 < 0 ∨ C 1 < 0 ∨ C 2 < 0 ∨ C 3 < 0 ∨
    efxSignedAllObs12 α β D z d1 C := by
  intro σ D α β C
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  by_cases hneg : C 0 < 0 ∨ C 1 < 0 ∨ C 2 < 0 ∨ C 3 < 0
  · rcases hneg with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · push Not at hneg
    have hc_nn : ∀ i : Fin 4, 0 ≤ c_int i := by
      intro i
      have hCi : 0 ≤ c_int i * D := by
        fin_cases i
        · exact hneg.1
        · exact hneg.2.1
        · exact hneg.2.2.1
        · exact hneg.2.2.2
      exact nonneg_of_mul_nonneg_left hCi hD_pos
    let c2 : Fin 4 → ℕ := fun i => (c_int i).toNat
    have hc2_eq : ∀ i : Fin 4, (c2 i : ℤ) = c_int i := fun i => Int.toNat_of_nonneg (hc_nn i)
    have hc2_C : ∀ i : Fin 4, (c2 i : ℤ) * D = C i := fun i => by dsimp [C]; rw [hc2_eq i]
    have hc_sum_int : c_int 0 + c_int 1 + c_int 2 + c_int 3 = (M₂ : ℤ) :=
      mul_right_cancel₀ (ne_of_gt hD_pos) hc_sum
    have hc2_sum : c2 0 + c2 1 + c2 2 + c2 3 = M₂ := by
      have : ((c2 0 + c2 1 + c2 2 + c2 3 : ℕ) : ℤ) = (M₂ : ℤ) := by
        push_cast; rw [hc2_eq 0, hc2_eq 1, hc2_eq 2, hc2_eq 3]; exact hc_sum_int
      exact Int.ofNat.inj this
    rcases efx0_or_allObs12 hpos z d1 c2 hz_sum hz_le hd1_sum hc2_sum with hefx | hobs
    · exact Or.inl hefx
    · right; right; right; right; right
      have hEq : efxAllObs12 α β D z d1 c2 = efxSignedAllObs12 α β D z d1 C := by
        unfold efxAllObs12 efxSignedAllObs12 efxPairObs efxSignedPairObs
        simp only [hc2_C]
      rw [← hEq]; exact hobs

private def tSwap12 (k : Fin 3) : Fin 3 :=
  if k = 0 then 0 else if k = 1 then 2 else 1

private theorem tSwap12_invol (k : Fin 3) : tSwap12 (tSwap12 k) = k := by
  fin_cases k <;> rfl

private theorem typeVal_tSwap12 (u : Fin 3 → ℤ) (c : Fin 3 → ℕ) :
    typeVal (fun k => u (tSwap12 k)) (fun k => c (tSwap12 k)) = typeVal u c := by
  unfold typeVal
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  dsimp [tSwap12]; ring

/-- Helper extracting `0, 1, 2 ∈ A` and `3 ∈ B` from `|A| = 3, |B| = 1` under `β`-sorting. -/
private theorem sorted_cardA3_split {w : Fin 4 → Fin 3 → ℤ}
    (hpos : IsPosTypeProfile w)
    (hA3 : (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card = 3)
    (_hdisj : Disjoint (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1))
      (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)))
    (hunion : Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1) ∪
      Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2) = Finset.univ)
    (hβ32 : w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) ≤
      w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2))
    (hβ21 : w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) ≤
      w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2))
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2)) :
    w 0 2 < w 0 1 ∧ w 1 2 < w 1 1 ∧ w 2 2 < w 2 1 ∧ w 3 1 < w 3 2 := by
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  let D : ℤ := ∏ l : Fin 4, w l 2
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  have hmem_iff : ∀ i : Fin 4, w i 2 < w i 1 ∨ w i 1 < w i 2 := by
    intro i
    have hi : i ∈ Finset.univ.filter (fun j : Fin 4 => w j 2 < w j 1) ∪
        Finset.univ.filter (fun j : Fin 4 => w j 1 < w j 2) := by
      rw [hunion]; exact Finset.mem_univ i
    rcases Finset.mem_union.mp hi with h | h
    · exact Or.inl (Finset.mem_filter.mp h).2
    · exact Or.inr (Finset.mem_filter.mp h).2
  have hA_iff_D : ∀ i : Fin 4, w i 2 < w i 1 ↔ D < w i 1 * σ i := by
    intro i; rw [← hσD i]
    exact ⟨fun h => mul_lt_mul_of_pos_right h (hσ_pos i),
      fun h => lt_of_mul_lt_mul_right h (le_of_lt (hσ_pos i))⟩
  have hB_iff_D : ∀ i : Fin 4, w i 1 < w i 2 ↔ w i 1 * σ i < D := by
    intro i; rw [← hσD i]
    exact ⟨fun h => mul_lt_mul_of_pos_right h (hσ_pos i),
      fun h => lt_of_mul_lt_mul_right h (le_of_lt (hσ_pos i))⟩
  have h3B : w 3 1 < w 3 2 := by
    rcases hmem_iff 3 with h3A | h3B
    · have hD3 := (hA_iff_D 3).mp h3A
      have h0A := (hA_iff_D 0).mpr (lt_of_lt_of_le hD3 (le_trans hβ32 (le_trans hβ21 hβ10)))
      have h1A := (hA_iff_D 1).mpr (lt_of_lt_of_le hD3 (le_trans hβ32 hβ21))
      have h2A := (hA_iff_D 2).mpr (lt_of_lt_of_le hD3 hβ32)
      have hEq : Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        fin_cases i <;> assumption
      rw [hEq] at hA3; simp at hA3
    · exact h3B
  have h2A : w 2 2 < w 2 1 := by
    rcases hmem_iff 2 with h2A | h2B
    · exact h2A
    · have hD2 := (hB_iff_D 2).mp h2B
      have hsub : Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1) ⊆ ({0, 1} : Finset (Fin 4)) := by
        intro i hi
        have hiA := (hA_iff_D i).mp (Finset.mem_filter.mp hi).2
        fin_cases i
        · decide
        · decide
        · exfalso; change D < w 2 1 * σ 2 at hiA; linarith
        · exfalso; change D < w 3 1 * σ 3 at hiA; change w 3 1 * σ 3 ≤ w 2 1 * σ 2 at hβ32; linarith
      have hle2 : (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card ≤
          ({0, 1} : Finset (Fin 4)).card := Finset.card_le_card hsub
      have hc01 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
      omega
  have hD2 := (hA_iff_D 2).mp h2A
  have h1A := (hA_iff_D 1).mpr (lt_of_lt_of_le hD2 hβ21)
  have h0A := (hA_iff_D 0).mpr (lt_of_lt_of_le hD2 (le_trans hβ21 hβ10))
  exact ⟨h0A, h1A, h2A, h3B⟩

/-- Helper extracting `0, 1 ∈ A` and `2, 3 ∈ B` from `|A| = 2, |B| = 2` under `β`-sorting. -/
private theorem sorted_cardA2_split {w : Fin 4 → Fin 3 → ℤ}
    (hpos : IsPosTypeProfile w)
    (hA2 : (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card = 2)
    (hunion : Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1) ∪
      Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2) = Finset.univ)
    (hβ32 : w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) ≤
      w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2))
    (hβ21 : w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) ≤
      w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2))
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2)) :
    w 0 2 < w 0 1 ∧ w 1 2 < w 1 1 ∧ w 2 1 < w 2 2 ∧ w 3 1 < w 3 2 := by
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  let D : ℤ := ∏ l : Fin 4, w l 2
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  have hmem_iff : ∀ i : Fin 4, w i 2 < w i 1 ∨ w i 1 < w i 2 := by
    intro i
    have hi : i ∈ Finset.univ.filter (fun j : Fin 4 => w j 2 < w j 1) ∪
        Finset.univ.filter (fun j : Fin 4 => w j 1 < w j 2) := by
      rw [hunion]; exact Finset.mem_univ i
    rcases Finset.mem_union.mp hi with h | h
    · exact Or.inl (Finset.mem_filter.mp h).2
    · exact Or.inr (Finset.mem_filter.mp h).2
  have hA_iff_D : ∀ i : Fin 4, w i 2 < w i 1 ↔ D < w i 1 * σ i := by
    intro i; rw [← hσD i]
    exact ⟨fun h => mul_lt_mul_of_pos_right h (hσ_pos i),
      fun h => lt_of_mul_lt_mul_right h (le_of_lt (hσ_pos i))⟩
  have hB_iff_D : ∀ i : Fin 4, w i 1 < w i 2 ↔ w i 1 * σ i < D := by
    intro i; rw [← hσD i]
    exact ⟨fun h => mul_lt_mul_of_pos_right h (hσ_pos i),
      fun h => lt_of_mul_lt_mul_right h (le_of_lt (hσ_pos i))⟩
  have h2B : w 2 1 < w 2 2 := by
    rcases hmem_iff 2 with h2A | h2B
    · have hD2 := (hA_iff_D 2).mp h2A
      have h1A := (hA_iff_D 1).mpr (lt_of_lt_of_le hD2 hβ21)
      have h0A := (hA_iff_D 0).mpr (lt_of_lt_of_le hD2 (le_trans hβ21 hβ10))
      have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1) := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        fin_cases i
        · exact h0A
        · exact h1A
        · exact h2A
        · simp at hi
      have hge3 := Finset.card_le_card hsub
      have hc012 : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
      omega
    · exact h2B
  have hD2 := (hB_iff_D 2).mp h2B
  have h3B := (hB_iff_D 3).mpr (lt_of_le_of_lt hβ32 hD2)
  have h1A : w 1 2 < w 1 1 := by
    rcases hmem_iff 1 with h1A | h1B
    · exact h1A
    · have hD1 := (hB_iff_D 1).mp h1B
      have hsub : Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1) ⊆ ({0} : Finset (Fin 4)) := by
        intro i hi
        have hiA := (hA_iff_D i).mp (Finset.mem_filter.mp hi).2
        fin_cases i
        · decide
        · exfalso; change D < w 1 1 * σ 1 at hiA; linarith
        · exfalso; change D < w 2 1 * σ 2 at hiA; linarith
        · exfalso; change D < w 3 1 * σ 3 at hiA; change w 3 1 * σ 3 ≤ w 2 1 * σ 2 at hβ32; linarith
      have hle1 := Finset.card_le_card hsub
      have hc0 : ({0} : Finset (Fin 4)).card = 1 := by decide
      omega
  have h0A := (hA_iff_D 0).mpr (lt_of_lt_of_le ((hA_iff_D 1).mp h1A) hβ10)
  exact ⟨h0A, h1A, h2B, h3B⟩

/-- **Canonical `(2, 2)` and `(3, 1)` Reduction for `m 0 = 2`**:
Reduces the `hsorted` obligation of `two_zeros_reduces_to_sorted_m1_le_m2` directly to:
- `h22`: `β`-sorted `(|A|, |B|) = (2, 2)` with `2 ≤ M₁ ≤ M₂`, and
- `h31`: `β`-sorted `(|A|, |B|) = (3, 1)` with `3 ≤ M₁, 2 ≤ M₂` (no `M₁ ≤ M₂` assumption, so `1 ↔ 2`
  swap + `exists_sort_fin4_desc` discharges `(|A|, |B|) = (1, 3)` automatically). -/
theorem two_zeros_sorted_reduces_to_22_and_31
    (h22 : ∀ (w : Fin 4 → Fin 3 → ℤ) (M₁ M₂ : ℕ),
      IsPosTypeProfile w →
      w 0 2 < w 0 1 → w 1 2 < w 1 1 → w 2 1 < w 2 2 → w 3 1 < w 3 2 →
      2 ≤ M₁ → M₁ ≤ M₂ →
      w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) ≤
        w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) →
      w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
        w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) →
      3 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card →
      (∀ i j : Fin 4, i ≠ j →
        w i 0 < (M₁ : ℤ) * w i 1 + (M₂ : ℤ) * w i 2 ∨
        w j 0 < (M₁ : ℤ) * w j 1 + (M₂ : ℤ) * w j 2) →
      (∃ i : Fin 4, w i 0 ≤ (M₁ : ℤ) * w i 1 ∨ w i 0 ≤ (M₂ : ℤ) * w i 2) →
      (∃ zStar ∈ Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0),
        ((M₁ - 2 : ℕ) : ℤ) * w zStar 1 + ((M₂ - 2 : ℕ) : ℤ) * w zStar 2 +
          max (w zStar 1) (w zStar 2) < 2 * w zStar 0) →
      ∃ y : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then M₁ else M₂) y ∧
        IsTypeCountEFX0 w y ∧
        (∀ i : Fin 4, y i 0 ≤ 1))
    (h31 : ∀ (w : Fin 4 → Fin 3 → ℤ) (M₁ M₂ : ℕ),
      IsPosTypeProfile w →
      w 0 2 < w 0 1 → w 1 2 < w 1 1 → w 2 2 < w 2 1 → w 3 1 < w 3 2 →
      3 ≤ M₁ → 2 ≤ M₂ →
      w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) ≤
        w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) →
      w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
        w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) →
      w 3 2 < w 3 0 →
      ((w 0 1 < w 0 0 ∧ w 1 1 < w 1 0 ∧ (w 2 1 < w 2 0 ∨ w 2 0 < w 2 2)) ∨
       (w 0 1 < w 0 0 ∧ w 2 1 < w 2 0 ∧ (w 1 1 < w 1 0 ∨ w 1 0 < w 1 2)) ∨
       (w 1 1 < w 1 0 ∧ w 2 1 < w 2 0 ∧ (w 0 1 < w 0 0 ∨ w 0 0 < w 0 2))) →
      (∀ i j : Fin 4, i ≠ j →
        w i 0 < (M₁ : ℤ) * w i 1 + (M₂ : ℤ) * w i 2 ∨
        w j 0 < (M₁ : ℤ) * w j 1 + (M₂ : ℤ) * w j 2) →
      (∃ i : Fin 4, w i 0 ≤ (M₁ : ℤ) * w i 1 ∨ w i 0 ≤ (M₂ : ℤ) * w i 2) →
      (∃ zStar ∈ Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0),
        ((M₁ - 3 : ℕ) : ℤ) * w zStar 1 + ((M₂ - 1 : ℕ) : ℤ) * w zStar 2 +
          max (w zStar 1) (w zStar 2) < 2 * w zStar 0) →
      ∃ y : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then M₁ else M₂) y ∧
        IsTypeCountEFX0 w y ∧
        (∀ i : Fin 4, y i 0 ≤ 1)) :
    ∀ (w : Fin 4 → Fin 3 → ℤ) (M₁ M₂ : ℕ),
      IsPosTypeProfile w →
      IsStrictTypeOrder w →
      (∀ c : Fin 3,
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2) →
      3 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card →
      (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card ≤ M₁ →
      (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)).card ≤ M₂ →
      2 ≤ M₁ → M₁ ≤ M₂ →
      w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) ≤
        w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) →
      w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) ≤
        w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) →
      w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
        w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) →
      (∀ S : Finset (Fin 4), S.card = 2 →
        ∃ s ∈ S, w s 0 < (M₁ : ℤ) * w s 1 + (M₂ : ℤ) * w s 2) →
      (∃ i : Fin 4, w i 0 ≤ (M₁ : ℤ) * w i 1 ∨ w i 0 ≤ (M₂ : ℤ) * w i 2) →
      (∃ zStar ∈ Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0),
        ((M₁ - (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card : ℕ) : ℤ) * w zStar 1 +
        ((M₂ - (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)).card : ℕ) : ℤ) * w zStar 2 +
        max (w zStar 1) (w zStar 2) < 2 * w zStar 0) →
      ∃ y : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then M₁ else M₂) y ∧
        IsTypeCountEFX0 w y ∧
        (∀ i : Fin 4, y i 0 ≤ 1) := by
  have hextract31 : ∀ (u : Fin 4 → Fin 3 → ℤ) (K₁ K₂ : ℕ),
      IsPosTypeProfile u → IsStrictTypeOrder u →
      (∀ c : Fin 3,
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, u i c ≤ u i k)).card ≤ 2) →
      3 ≤ (Finset.univ.filter (fun i : Fin 4 => u i 1 < u i 0 ∧ u i 2 < u i 0)).card →
      (Finset.univ.filter (fun i : Fin 4 => u i 2 < u i 1)).card = 3 →
      (Finset.univ.filter (fun i : Fin 4 => u i 1 < u i 2)).card = 1 →
      3 ≤ K₁ → 2 ≤ K₂ →
      u 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, u l 2) ≤
        u 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, u l 2) →
      u 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, u l 2) ≤
        u 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, u l 2) →
      u 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, u l 2) ≤
        u 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, u l 2) →
      (∀ i j : Fin 4, i ≠ j →
        u i 0 < (K₁ : ℤ) * u i 1 + (K₂ : ℤ) * u i 2 ∨
        u j 0 < (K₁ : ℤ) * u j 1 + (K₂ : ℤ) * u j 2) →
      (∃ i : Fin 4, u i 0 ≤ (K₁ : ℤ) * u i 1 ∨ u i 0 ≤ (K₂ : ℤ) * u i 2) →
      (∃ zStar ∈ Finset.univ.filter (fun i : Fin 4 => u i 1 < u i 0 ∧ u i 2 < u i 0),
        ((K₁ - 3 : ℕ) : ℤ) * u zStar 1 + ((K₂ - 1 : ℕ) : ℤ) * u zStar 2 +
          max (u zStar 1) (u zStar 2) < 2 * u zStar 0) →
      ∃ y : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then K₁ else K₂) y ∧
        IsTypeCountEFX0 u y ∧ (∀ i : Fin 4, y i 0 ≤ 1) := by
    intro u K₁ K₂ hu_pos hu_str hu_mw hu_N₀ hu_A3 hu_B1 hK₁ hK₂ hb32 hb21 hb10 hunf_p hpure_p hlow_p
    have hprof := two_zeros_profile_dichotomy hu_str hu_mw hu_N₀
    dsimp only at hprof
    rcases hprof with ⟨_, hdisj, hunion, _, _, _, _, _, h3_imp⟩
    have ⟨h0A, h1A, h2A, h3B⟩ := sorted_cardA3_split hu_pos hu_A3 hdisj hunion hb32 hb21 hb10
    have ⟨hB_sub, hNA_card2, hA_notN⟩ := h3_imp hu_A3
    have h3_in_B : (3 : Fin 4) ∈ Finset.univ.filter (fun i : Fin 4 => u i 1 < u i 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 3, h3B⟩
    have h3_in_N₀ := hB_sub h3_in_B
    have h3_20 : u 3 2 < u 3 0 := (Finset.mem_filter.mp h3_in_N₀).2.2
    let N₀u := Finset.univ.filter (fun i : Fin 4 => u i 1 < u i 0 ∧ u i 2 < u i 0)
    let Au := Finset.univ.filter (fun i : Fin 4 => u i 2 < u i 1)
    have hAu_eq : Au = ({0, 1, 2} : Finset (Fin 4)) := by
      ext i; simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and]
      fin_cases i
      · simp [h0A]
      · simp [h1A]
      · simp [h2A]
      · simp [not_lt_of_gt h3B]
    have h1_lt : (1 : ℕ) < (N₀u ∩ Au).card := by
      change (N₀u ∩ Au).card = 2 at hNA_card2; omega
    rcases Finset.one_lt_card.mp h1_lt with ⟨a₁, ha₁, a₂, ha₂, ha_ne⟩
    have ha₁N : u a₁ 1 < u a₁ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha₁).1).2.1
    have ha₂N : u a₂ 1 < u a₂ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha₂).1).2.1
    have ha₁A : a₁ ∈ ({0, 1, 2} : Finset (Fin 4)) := by rw [← hAu_eq]; exact (Finset.mem_inter.mp ha₁).2
    have ha₂A : a₂ ∈ ({0, 1, 2} : Finset (Fin 4)) := by rw [← hAu_eq]; exact (Finset.mem_inter.mp ha₂).2
    have hrem : ∀ r : Fin 4, r ∈ ({0, 1, 2} : Finset (Fin 4)) → u r 1 < u r 0 ∨ u r 0 < u r 2 := by
      intro r hr
      by_cases hrN : r ∈ N₀u
      · exact Or.inl (Finset.mem_filter.mp hrN).2.1
      · have hrAu : r ∈ Au := by rw [hAu_eq]; exact hr
        exact Or.inr (hA_notN r hrAu hrN).1
    have hA_cases :
        (u 0 1 < u 0 0 ∧ u 1 1 < u 1 0 ∧ (u 2 1 < u 2 0 ∨ u 2 0 < u 2 2)) ∨
        (u 0 1 < u 0 0 ∧ u 2 1 < u 2 0 ∧ (u 1 1 < u 1 0 ∨ u 1 0 < u 1 2)) ∨
        (u 1 1 < u 1 0 ∧ u 2 1 < u 2 0 ∧ (u 0 1 < u 0 0 ∨ u 0 0 < u 0 2)) := by
      fin_cases a₁ <;> fin_cases a₂ <;> try exact (ha_ne rfl).elim
      all_goals try (simp at ha₁A)
      all_goals try (simp at ha₂A)
      · exact Or.inl ⟨ha₁N, ha₂N, hrem 2 (by decide)⟩
      · exact Or.inr (Or.inl ⟨ha₁N, ha₂N, hrem 1 (by decide)⟩)
      · exact Or.inl ⟨ha₂N, ha₁N, hrem 2 (by decide)⟩
      · exact Or.inr (Or.inr ⟨ha₁N, ha₂N, hrem 0 (by decide)⟩)
      · exact Or.inr (Or.inl ⟨ha₂N, ha₁N, hrem 1 (by decide)⟩)
      · exact Or.inr (Or.inr ⟨ha₂N, ha₁N, hrem 0 (by decide)⟩)
    exact h31 u K₁ K₂ hu_pos h0A h1A h2A h3B hK₁ hK₂ hb21 hb10 h3_20 hA_cases hunf_p hpure_p hlow_p
  intro w M₁ M₂ hpos hstrict hmw hN₀ hAM₁ hBM₂ hM₁ hM₁₂ hβ32 hβ21 hβ10 hunf hpure hlow
  have hunf_pair : ∀ i j : Fin 4, i ≠ j →
      w i 0 < (M₁ : ℤ) * w i 1 + (M₂ : ℤ) * w i 2 ∨
      w j 0 < (M₁ : ℤ) * w j 1 + (M₂ : ℤ) * w j 2 := by
    intro i j hij
    rcases hunf ({i, j} : Finset (Fin 4)) (Finset.card_pair hij) with ⟨s, hs, hlt⟩
    rcases Finset.mem_insert.mp hs with rfl | hs2
    · exact Or.inl hlt
    · rw [Finset.mem_singleton.mp hs2] at hlt; exact Or.inr hlt
  have hprof := two_zeros_profile_dichotomy hstrict hmw hN₀
  dsimp only at hprof
  rcases hprof with ⟨_, _, hunion, _, _, _, _, hcases, _⟩
  rcases hcases with ⟨hA2, hB2⟩ | ⟨hA3, hB1⟩ | ⟨hA1, hB3⟩
  · have ⟨h0A, h1A, h2B, h3B⟩ := sorted_cardA2_split hpos hA2 hunion hβ32 hβ21 hβ10
    rw [hA2, hB2] at hlow
    exact h22 w M₁ M₂ hpos h0A h1A h2B h3B hM₁ hM₁₂ hβ32 hβ10 hN₀ hunf_pair hpure hlow
  · rw [hA3, hB1] at hlow
    rw [hA3] at hAM₁
    exact hextract31 w M₁ M₂ hpos hstrict hmw hN₀ hA3 hB1 hAM₁ (le_trans hM₁ hM₁₂)
      hβ32 hβ21 hβ10 hunf_pair hpure hlow
  · -- Case (|A|, |B|) = (1, 3): swap good types 1 ↔ 2 and sort descending by new β!
    rw [hA1, hB3] at hlow
    rw [hB3] at hBM₂
    let w₁ : Fin 4 → Fin 3 → ℤ := fun i k => w i (tSwap12 k)
    let σ₁ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w₁ l 2
    rcases exists_sort_fin4_desc (fun i => w₁ i 1 * σ₁ i) with ⟨e, he32, he21, he10⟩
    let wS : Fin 4 → Fin 3 → ℤ := fun i k => w₁ (e i) k
    have hposS : IsPosTypeProfile wS := fun i k => hpos (e i) (tSwap12 k)
    have hstrS : IsStrictTypeOrder wS := by
      intro i k₁ k₂ hne
      apply hstrict (e i)
      intro hEq
      have := congrArg tSwap12 hEq
      rw [tSwap12_invol, tSwap12_invol] at this
      exact hne this
    have hmw₁ : ∀ c : Fin 3,
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w₁ i c ≤ w₁ i k)).card ≤ 2 := by
      intro c
      have hEq : Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w₁ i c ≤ w₁ i k) =
          Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i (tSwap12 c) ≤ w i k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w₁]
        exact ⟨fun h k => by simpa [tSwap12_invol] using h (tSwap12 k), fun h k => h (tSwap12 k)⟩
      rw [hEq]; exact hmw (tSwap12 c)
    have hmwS : ∀ c : Fin 3,
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, wS i c ≤ wS i k)).card ≤ 2 := by
      intro c
      have hEq : (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, wS i c ≤ wS i k)).card =
          (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w₁ i c ≤ w₁ i k)).card := by
        rw [← Finset.card_map e.toEmbedding]; congr 1; ext j
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, wS]
        exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun hj => ⟨e.symm j, by simpa using hj, by simp⟩⟩
      rw [hEq]; exact hmw₁ c
    let σS : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, wS l 2
    have hDS_eq : (∏ l : Fin 4, wS l 2) = ∏ l : Fin 4, w₁ l 2 :=
      Equiv.Perm.prod_comp e Finset.univ (fun l => w₁ l 2) (by simp)
    have hσS_eq : ∀ i : Fin 4, σS i = σ₁ (e i) := by
      intro i
      have h1 : wS i 2 * σS i = ∏ l : Fin 4, wS l 2 :=
        Finset.mul_prod_erase Finset.univ (fun l => wS l 2) (Finset.mem_univ i)
      have h2 : w₁ (e i) 2 * σ₁ (e i) = ∏ l : Fin 4, w₁ l 2 :=
        Finset.mul_prod_erase Finset.univ (fun l => w₁ l 2) (Finset.mem_univ (e i))
      rw [hDS_eq] at h1
      exact mul_left_cancel₀ (ne_of_gt (hpos (e i) (tSwap12 2))) (h1.trans h2.symm)
    have hN₀S : 3 ≤ (Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 0 ∧ wS i 2 < wS i 0)).card := by
      have hEq : (Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 0 ∧ wS i 2 < wS i 0)).card =
          (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card := by
        rw [← Finset.card_map e.toEmbedding]; congr 1; ext j
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, wS, w₁, tSwap12]
        exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ ⟨hi.2, hi.1⟩,
          fun hj => ⟨e.symm j, by simpa using ⟨hj.2, hj.1⟩, by simp⟩⟩
      rw [hEq]; exact hN₀
    have hAS3 : (Finset.univ.filter (fun i : Fin 4 => wS i 2 < wS i 1)).card = 3 := by
      refine Eq.trans ?_ hB3
      rw [← Finset.card_map e.toEmbedding]; congr 1; ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, wS, w₁, tSwap12]
      exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun hj => ⟨e.symm j, by simpa using hj, by simp⟩⟩
    have hBS1 : (Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 2)).card = 1 := by
      refine Eq.trans ?_ hA1
      rw [← Finset.card_map e.toEmbedding]; congr 1; ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, wS, w₁, tSwap12]
      exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun hj => ⟨e.symm j, by simpa using hj, by simp⟩⟩
    have hunfS : ∀ i j : Fin 4, i ≠ j →
        wS i 0 < (M₂ : ℤ) * wS i 1 + (M₁ : ℤ) * wS i 2 ∨
        wS j 0 < (M₂ : ℤ) * wS j 1 + (M₁ : ℤ) * wS j 2 := by
      intro i j hij
      rcases hunf_pair (e i) (e j) (e.injective.ne hij) with h | h
      · left; dsimp [wS, w₁, tSwap12]; linarith
      · right; dsimp [wS, w₁, tSwap12]; linarith
    have hpureS : ∃ i : Fin 4, wS i 0 ≤ (M₂ : ℤ) * wS i 1 ∨ wS i 0 ≤ (M₁ : ℤ) * wS i 2 := by
      rcases hpure with ⟨i₀, h1 | h2⟩
      · exact ⟨e.symm i₀, Or.inr (by dsimp [wS, w₁, tSwap12]; simp [h1])⟩
      · exact ⟨e.symm i₀, Or.inl (by dsimp [wS, w₁, tSwap12]; simp [h2])⟩
    have hlowS : ∃ zStar ∈ Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 0 ∧ wS i 2 < wS i 0),
        ((M₂ - 3 : ℕ) : ℤ) * wS zStar 1 + ((M₁ - 1 : ℕ) : ℤ) * wS zStar 2 +
          max (wS zStar 1) (wS zStar 2) < 2 * wS zStar 0 := by
      rcases hlow with ⟨z₀, hz₀, hlt⟩
      have hz_p := (Finset.mem_filter.mp hz₀).2
      refine ⟨e.symm z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp [wS, w₁, tSwap12]; simp [hz_p.2, hz_p.1]
      · dsimp [wS, w₁, tSwap12]; simp only [Equiv.apply_symm_apply]
        rw [max_comm]; linarith
    rcases hextract31 wS M₂ M₁ hposS hstrS hmwS hN₀S hAS3 hBS1 hBM₂ hM₁
        (by change wS 3 1 * σS 3 ≤ wS 2 1 * σS 2; rw [hσS_eq 3, hσS_eq 2]; exact he32)
        (by change wS 2 1 * σS 2 ≤ wS 1 1 * σS 1; rw [hσS_eq 2, hσS_eq 1]; exact he21)
        (by change wS 1 1 * σS 1 ≤ wS 0 1 * σS 0; rw [hσS_eq 1, hσS_eq 0]; exact he10)
        hunfS hpureS hlowS with ⟨yS, hyS_alloc, hyS_efx, hyS_le⟩
    let y : Fin 4 → Fin 3 → ℕ := fun i k => yS (e.symm i) (tSwap12 k)
    refine ⟨y, ?_, ?_, fun i => by simpa [y, tSwap12] using hyS_le (e.symm i)⟩
    · intro k
      have hsum : (∑ i : Fin 4, yS (e.symm i) (tSwap12 k)) = ∑ j : Fin 4, yS j (tSwap12 k) :=
        Equiv.Perm.sum_comp e.symm Finset.univ (fun j => yS j (tSwap12 k)) (by simp)
      dsimp [y]; rw [hsum, hyS_alloc (tSwap12 k)]
      fin_cases k <;> rfl
    · intro i j k hxk
      have hxkS : 1 ≤ yS (e.symm j) (tSwap12 k) := hxk
      have hef := hyS_efx (e.symm i) (e.symm j) (tSwap12 k) hxkS
      have hw_inv : (fun r : Fin 3 => w₁ i (tSwap12 r)) = w i := by
        funext r; dsimp [w₁]; rw [tSwap12_invol]
      have hvi : typeVal (wS (e.symm i)) (yS (e.symm i)) = typeVal (w i) (y i) := by
        dsimp [wS, y]; simp only [Equiv.apply_symm_apply]
        rw [← typeVal_tSwap12 (w₁ i) (yS (e.symm i)), hw_inv]
      have hvj : typeVal (wS (e.symm i)) (yS (e.symm j)) = typeVal (w i) (y j) := by
        dsimp [wS, y]; simp only [Equiv.apply_symm_apply]
        rw [← typeVal_tSwap12 (w₁ i) (yS (e.symm j)), hw_inv]
      have hwk : wS (e.symm i) (tSwap12 k) = w i k := by
        dsimp [wS, w₁]; simp [tSwap12_invol]
      linarith


/-- Uniform 36-branch flat right-associated `D`-scaled `EFX₀` obstruction disjunction,
matching `SymDisj.lean_prop` definitionally (`rfl`) with zero lambda unfolding. -/
def efxFlatObs36
    (α0 α1 α2 α3 β0 β1 β2 β3 D : ℤ)
    (z0 z1 z2 z3 : ℤ)
    (d1D0 d1D1 d1D2 d1D3 : ℤ)
    (fb00 fb01 fb02 fb03 fb10 fb11 fb12 fb13 fb20 fb21 fb22 fb23 fb30 fb31 fb32 fb33 : ℤ)
    (c0 c1 c2 c3 : ℤ) : Prop :=
  ((((1 : ℤ) ≤ z1) ∧ (((z0 * α0 + fb00) + c0) < (((z1 * α0 + fb01) + c1) - α0))) ∨
  ((D ≤ d1D1) ∧ (((z0 * α0 + fb00) + c0) < (((z1 * α0 + fb01) + c1) - β0))) ∨
  ((D ≤ c1) ∧ (((z0 * α0 + fb00) + c0) < (((z1 * α0 + fb01) + c1) - D))) ∨
  (((1 : ℤ) ≤ z2) ∧ (((z0 * α0 + fb00) + c0) < (((z2 * α0 + fb02) + c2) - α0))) ∨
  ((D ≤ d1D2) ∧ (((z0 * α0 + fb00) + c0) < (((z2 * α0 + fb02) + c2) - β0))) ∨
  ((D ≤ c2) ∧ (((z0 * α0 + fb00) + c0) < (((z2 * α0 + fb02) + c2) - D))) ∨
  (((1 : ℤ) ≤ z3) ∧ (((z0 * α0 + fb00) + c0) < (((z3 * α0 + fb03) + c3) - α0))) ∨
  ((D ≤ d1D3) ∧ (((z0 * α0 + fb00) + c0) < (((z3 * α0 + fb03) + c3) - β0))) ∨
  ((D ≤ c3) ∧ (((z0 * α0 + fb00) + c0) < (((z3 * α0 + fb03) + c3) - D))) ∨
  (((1 : ℤ) ≤ z0) ∧ (((z1 * α1 + fb11) + c1) < (((z0 * α1 + fb10) + c0) - α1))) ∨
  ((D ≤ d1D0) ∧ (((z1 * α1 + fb11) + c1) < (((z0 * α1 + fb10) + c0) - β1))) ∨
  ((D ≤ c0) ∧ (((z1 * α1 + fb11) + c1) < (((z0 * α1 + fb10) + c0) - D))) ∨
  (((1 : ℤ) ≤ z2) ∧ (((z1 * α1 + fb11) + c1) < (((z2 * α1 + fb12) + c2) - α1))) ∨
  ((D ≤ d1D2) ∧ (((z1 * α1 + fb11) + c1) < (((z2 * α1 + fb12) + c2) - β1))) ∨
  ((D ≤ c2) ∧ (((z1 * α1 + fb11) + c1) < (((z2 * α1 + fb12) + c2) - D))) ∨
  (((1 : ℤ) ≤ z3) ∧ (((z1 * α1 + fb11) + c1) < (((z3 * α1 + fb13) + c3) - α1))) ∨
  ((D ≤ d1D3) ∧ (((z1 * α1 + fb11) + c1) < (((z3 * α1 + fb13) + c3) - β1))) ∨
  ((D ≤ c3) ∧ (((z1 * α1 + fb11) + c1) < (((z3 * α1 + fb13) + c3) - D))) ∨
  (((1 : ℤ) ≤ z0) ∧ (((z2 * α2 + fb22) + c2) < (((z0 * α2 + fb20) + c0) - α2))) ∨
  ((D ≤ d1D0) ∧ (((z2 * α2 + fb22) + c2) < (((z0 * α2 + fb20) + c0) - β2))) ∨
  ((D ≤ c0) ∧ (((z2 * α2 + fb22) + c2) < (((z0 * α2 + fb20) + c0) - D))) ∨
  (((1 : ℤ) ≤ z1) ∧ (((z2 * α2 + fb22) + c2) < (((z1 * α2 + fb21) + c1) - α2))) ∨
  ((D ≤ d1D1) ∧ (((z2 * α2 + fb22) + c2) < (((z1 * α2 + fb21) + c1) - β2))) ∨
  ((D ≤ c1) ∧ (((z2 * α2 + fb22) + c2) < (((z1 * α2 + fb21) + c1) - D))) ∨
  (((1 : ℤ) ≤ z3) ∧ (((z2 * α2 + fb22) + c2) < (((z3 * α2 + fb23) + c3) - α2))) ∨
  ((D ≤ d1D3) ∧ (((z2 * α2 + fb22) + c2) < (((z3 * α2 + fb23) + c3) - β2))) ∨
  ((D ≤ c3) ∧ (((z2 * α2 + fb22) + c2) < (((z3 * α2 + fb23) + c3) - D))) ∨
  (((1 : ℤ) ≤ z0) ∧ (((z3 * α3 + fb33) + c3) < (((z0 * α3 + fb30) + c0) - α3))) ∨
  ((D ≤ d1D0) ∧ (((z3 * α3 + fb33) + c3) < (((z0 * α3 + fb30) + c0) - β3))) ∨
  ((D ≤ c0) ∧ (((z3 * α3 + fb33) + c3) < (((z0 * α3 + fb30) + c0) - D))) ∨
  (((1 : ℤ) ≤ z1) ∧ (((z3 * α3 + fb33) + c3) < (((z1 * α3 + fb31) + c1) - α3))) ∨
  ((D ≤ d1D1) ∧ (((z3 * α3 + fb33) + c3) < (((z1 * α3 + fb31) + c1) - β3))) ∨
  ((D ≤ c1) ∧ (((z3 * α3 + fb33) + c3) < (((z1 * α3 + fb31) + c1) - D))) ∨
  (((1 : ℤ) ≤ z2) ∧ (((z3 * α3 + fb33) + c3) < (((z2 * α3 + fb32) + c2) - α3))) ∨
  ((D ≤ d1D2) ∧ (((z3 * α3 + fb33) + c3) < (((z2 * α3 + fb32) + c2) - β3))) ∨
  ((D ≤ c2) ∧ (((z3 * α3 + fb33) + c3) < (((z2 * α3 + fb32) + c2) - D))))

private theorem pairObs_to_flat3
    {αi βi D zi zj d1D_j fb_ii fb_ij ci cj : ℤ} {zj_n d1j_n : ℕ}
    (hD : 0 < D)
    (hzj : (zj_n : ℤ) = zj)
    (hd1D : (d1j_n : ℤ) * D = d1D_j)
    (h : (1 ≤ zj_n ∧ zi * αi + fb_ii + ci < zj * αi + fb_ij + cj - αi) ∨
         (1 ≤ d1j_n ∧ zi * αi + fb_ii + ci < zj * αi + fb_ij + cj - βi) ∨
         (D ≤ cj ∧ zi * αi + fb_ii + ci < zj * αi + fb_ij + cj - D)) :
    (((1 : ℤ) ≤ zj) ∧ (((zi * αi + fb_ii) + ci) < (((zj * αi + fb_ij) + cj) - αi))) ∨
    ((D ≤ d1D_j) ∧ (((zi * αi + fb_ii) + ci) < (((zj * αi + fb_ij) + cj) - βi))) ∨
    ((D ≤ cj) ∧ (((zi * αi + fb_ii) + ci) < (((zj * αi + fb_ij) + cj) - D))) := by
  rcases h with ⟨h1, hlt⟩ | ⟨h1, hlt⟩ | ⟨h1, hlt⟩
  · left; refine ⟨by omega, by linarith⟩
  · right; left
    have hm : 1 * D ≤ (d1j_n : ℤ) * D := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD)
    refine ⟨by linarith, by linarith⟩
  · right; right; exact ⟨h1, by linarith⟩

theorem signedObs12_to_flatObs36
    {α β : Fin 4 → ℤ} {D : ℤ} (hD : 0 < D)
    {z d1 : Fin 4 → ℕ} {C : Fin 4 → ℤ}
    {z0 z1 z2 z3 d1D0 d1D1 d1D2 d1D3 : ℤ}
    {fb00 fb01 fb02 fb03 fb10 fb11 fb12 fb13 fb20 fb21 fb22 fb23 fb30 fb31 fb32 fb33 : ℤ}
    {c0 c1 c2 c3 : ℤ}
    (hz0 : (z 0 : ℤ) = z0) (hz1 : (z 1 : ℤ) = z1) (hz2 : (z 2 : ℤ) = z2) (hz3 : (z 3 : ℤ) = z3)
    (hd0 : (d1 0 : ℤ) * D = d1D0) (hd1 : (d1 1 : ℤ) * D = d1D1)
    (hd2 : (d1 2 : ℤ) * D = d1D2) (hd3 : (d1 3 : ℤ) * D = d1D3)
    (hfb00 : (d1 0 : ℤ) * β 0 = fb00) (hfb01 : (d1 1 : ℤ) * β 0 = fb01)
    (hfb02 : (d1 2 : ℤ) * β 0 = fb02) (hfb03 : (d1 3 : ℤ) * β 0 = fb03)
    (hfb10 : (d1 0 : ℤ) * β 1 = fb10) (hfb11 : (d1 1 : ℤ) * β 1 = fb11)
    (hfb12 : (d1 2 : ℤ) * β 1 = fb12) (hfb13 : (d1 3 : ℤ) * β 1 = fb13)
    (hfb20 : (d1 0 : ℤ) * β 2 = fb20) (hfb21 : (d1 1 : ℤ) * β 2 = fb21)
    (hfb22 : (d1 2 : ℤ) * β 2 = fb22) (hfb23 : (d1 3 : ℤ) * β 2 = fb23)
    (hfb30 : (d1 0 : ℤ) * β 3 = fb30) (hfb31 : (d1 1 : ℤ) * β 3 = fb31)
    (hfb32 : (d1 2 : ℤ) * β 3 = fb32) (hfb33 : (d1 3 : ℤ) * β 3 = fb33)
    (hc0 : C 0 = c0) (hc1 : C 1 = c1) (hc2 : C 2 = c2) (hc3 : C 3 = c3)
    (hobs : efxSignedAllObs12 α β D z d1 C) :
    efxFlatObs36 (α 0) (α 1) (α 2) (α 3) (β 0) (β 1) (β 2) (β 3) D
      z0 z1 z2 z3 d1D0 d1D1 d1D2 d1D3
      fb00 fb01 fb02 fb03 fb10 fb11 fb12 fb13 fb20 fb21 fb22 fb23 fb30 fb31 fb32 fb33
      c0 c1 c2 c3 := by
  unfold efxSignedAllObs12 efxSignedPairObs at hobs
  dsimp only at hobs
  rw [hz0, hz1, hz2, hz3,
      hfb00, hfb01, hfb02, hfb03, hfb10, hfb11, hfb12, hfb13,
      hfb20, hfb21, hfb22, hfb23, hfb30, hfb31, hfb32, hfb33,
      hc0, hc1, hc2, hc3] at hobs
  unfold efxFlatObs36
  rcases hobs with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · rcases (pairObs_to_flat3 hD hz1 hd1 hp) with h_a | h_b | h_c
    · exact Or.inl h_a
    · exact Or.inr (Or.inl h_b)
    · exact Or.inr (Or.inr (Or.inl h_c))
  · rcases (pairObs_to_flat3 hD hz2 hd2 hp) with h_a | h_b | h_c
    · exact Or.inr (Or.inr (Or.inr (Or.inl h_a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_b))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_c)))))
  · rcases (pairObs_to_flat3 hD hz3 hd3 hp) with h_a | h_b | h_c
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_a))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_b)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_c))))))))
  · rcases (pairObs_to_flat3 hD hz0 hd0 hp) with h_a | h_b | h_c
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_a)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_b))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_c)))))))))))
  · rcases (pairObs_to_flat3 hD hz2 hd2 hp) with h_a | h_b | h_c
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_a))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_b)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_c))))))))))))))
  · rcases (pairObs_to_flat3 hD hz3 hd3 hp) with h_a | h_b | h_c
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_a)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_b))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_c)))))))))))))))))
  · rcases (pairObs_to_flat3 hD hz0 hd0 hp) with h_a | h_b | h_c
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_a))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_b)))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_c))))))))))))))))))))
  · rcases (pairObs_to_flat3 hD hz1 hd1 hp) with h_a | h_b | h_c
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_a)))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_b))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_c)))))))))))))))))))))))
  · rcases (pairObs_to_flat3 hD hz3 hd3 hp) with h_a | h_b | h_c
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_a))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_b)))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_c))))))))))))))))))))))))))
  · rcases (pairObs_to_flat3 hD hz0 hd0 hp) with h_a | h_b | h_c
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_a)))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_b))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_c)))))))))))))))))))))))))))))
  · rcases (pairObs_to_flat3 hD hz1 hd1 hp) with h_a | h_b | h_c
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_a))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_b)))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_c))))))))))))))))))))))))))))))))
  · rcases (pairObs_to_flat3 hD hz2 hd2 hp) with h_a | h_b | h_c
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_a)))))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_b))))))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h_c)))))))))))))))))))))))))))))))))))

theorem efx0_or_flatObs36_nat
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ M₂ : ℕ}
    (z0 z1 z2 z3 d1_0 d1_1 d1_2 d1_3 c2_0 c2_1 c2_2 c2_3 : ℕ)
    (hz_sum : z0 + z1 + z2 + z3 = 2)
    (hz0_le : z0 ≤ 1) (hz1_le : z1 ≤ 1) (hz2_le : z2 ≤ 1) (hz3_le : z3 ≤ 1)
    (hd1_sum : d1_0 + d1_1 + d1_2 + d1_3 = M₁)
    (hc2_sum : c2_0 + c2_1 + c2_2 + c2_3 = M₂)
    {d1D0 d1D1 d1D2 d1D3 : ℤ}
    {fb00 fb01 fb02 fb03 fb10 fb11 fb12 fb13 fb20 fb21 fb22 fb23 fb30 fb31 fb32 fb33 : ℤ}
    {c0 c1 c2 c3 : ℤ}
    (hd0 : (d1_0 : ℤ) * (∏ l : Fin 4, w l 2) = d1D0)
    (hd1 : (d1_1 : ℤ) * (∏ l : Fin 4, w l 2) = d1D1)
    (hd2 : (d1_2 : ℤ) * (∏ l : Fin 4, w l 2) = d1D2)
    (hd3 : (d1_3 : ℤ) * (∏ l : Fin 4, w l 2) = d1D3)
    (hfb00 : (d1_0 : ℤ) * (w 0 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) = fb00)
    (hfb01 : (d1_1 : ℤ) * (w 0 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) = fb01)
    (hfb02 : (d1_2 : ℤ) * (w 0 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) = fb02)
    (hfb03 : (d1_3 : ℤ) * (w 0 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) = fb03)
    (hfb10 : (d1_0 : ℤ) * (w 1 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) = fb10)
    (hfb11 : (d1_1 : ℤ) * (w 1 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) = fb11)
    (hfb12 : (d1_2 : ℤ) * (w 1 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) = fb12)
    (hfb13 : (d1_3 : ℤ) * (w 1 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) = fb13)
    (hfb20 : (d1_0 : ℤ) * (w 2 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) = fb20)
    (hfb21 : (d1_1 : ℤ) * (w 2 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) = fb21)
    (hfb22 : (d1_2 : ℤ) * (w 2 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) = fb22)
    (hfb23 : (d1_3 : ℤ) * (w 2 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) = fb23)
    (hfb30 : (d1_0 : ℤ) * (w 3 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) = fb30)
    (hfb31 : (d1_1 : ℤ) * (w 3 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) = fb31)
    (hfb32 : (d1_2 : ℤ) * (w 3 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) = fb32)
    (hfb33 : (d1_3 : ℤ) * (w 3 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) = fb33)
    (hc0 : (c2_0 : ℤ) * (∏ l : Fin 4, w l 2) = c0)
    (hc1 : (c2_1 : ℤ) * (∏ l : Fin 4, w l 2) = c1)
    (hc2 : (c2_2 : ℤ) * (∏ l : Fin 4, w l 2) = c2)
    (hc3 : (c2_3 : ℤ) * (∏ l : Fin 4, w l 2) = c3) :
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x ∧
      (∀ i : Fin 4, x i 0 ≤ 1)) ∨
    efxFlatObs36
      (w 0 0 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2)
      (w 1 0 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2)
      (w 2 0 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2)
      (w 3 0 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2)
      (w 0 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2)
      (w 1 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2)
      (w 2 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2)
      (w 3 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2)
      (∏ l : Fin 4, w l 2)
      (z0 : ℤ) (z1 : ℤ) (z2 : ℤ) (z3 : ℤ)
      d1D0 d1D1 d1D2 d1D3
      fb00 fb01 fb02 fb03 fb10 fb11 fb12 fb13 fb20 fb21 fb22 fb23 fb30 fb31 fb32 fb33
      c0 c1 c2 c3 := by
  have hD : 0 < ∏ l : Fin 4, w l 2 :=
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  let z : Fin 4 → ℕ := fun i => if i = 0 then z0 else if i = 1 then z1 else if i = 2 then z2 else z3
  let d1 : Fin 4 → ℕ := fun i => if i = 0 then d1_0 else if i = 1 then d1_1 else if i = 2 then d1_2 else d1_3
  let c2 : Fin 4 → ℕ := fun i => if i = 0 then c2_0 else if i = 1 then c2_1 else if i = 2 then c2_2 else c2_3
  have hz_le : ∀ i : Fin 4, z i ≤ 1 := by intro i; fin_cases i <;> simp [z, hz0_le, hz1_le, hz2_le, hz3_le]
  rcases efx0_or_allObs12 hpos z d1 c2 hz_sum hz_le hd1_sum hc2_sum with hefx | hobs
  · exact Or.inl hefx
  · right
    let C : Fin 4 → ℤ := fun i => (c2 i : ℤ) * (∏ l : Fin 4, w l 2)
    have hEq : efxAllObs12
        (fun i => w i 0 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2)
        (fun i => w i 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2)
        (∏ l : Fin 4, w l 2) z d1 c2 =
      efxSignedAllObs12
        (fun i => w i 0 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2)
        (fun i => w i 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2)
        (∏ l : Fin 4, w l 2) z d1 C := rfl
    rw [hEq] at hobs
    exact signedObs12_to_flatObs36 hD
      rfl rfl rfl rfl hd0 hd1 hd2 hd3
      hfb00 hfb01 hfb02 hfb03 hfb10 hfb11 hfb12 hfb13
      hfb20 hfb21 hfb22 hfb23 hfb30 hfb31 hfb32 hfb33
      hc0 hc1 hc2 hc3 hobs

theorem qw4_stencil_or_flatObs41
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ M₂ : ℕ}
    (z0 z1 z2 z3 d1_0 d1_1 d1_2 d1_3 : ℕ)
    (c_int0 c_int1 c_int2 c_int3 : ℤ)
    (hz_sum : z0 + z1 + z2 + z3 = 2)
    (hz0_le : z0 ≤ 1) (hz1_le : z1 ≤ 1) (hz2_le : z2 ≤ 1) (hz3_le : z3 ≤ 1)
    (hd1_sum : d1_0 + d1_1 + d1_2 + d1_3 = M₁)
    {LHS RHS c_ub c_ua c_lo : ℤ}
    (hsum_of_eq : LHS = RHS →
      (c_int0 + c_int1 + c_int2 + c_int3) * (∏ l : Fin 4, w l 2) =
      (M₂ : ℤ) * (∏ l : Fin 4, w l 2))
    {d1D0 d1D1 d1D2 d1D3 : ℤ}
    {fb00 fb01 fb02 fb03 fb10 fb11 fb12 fb13 fb20 fb21 fb22 fb23 fb30 fb31 fb32 fb33 : ℤ}
    {c0 c1 c2 c3 : ℤ}
    (hd0 : (d1_0 : ℤ) * (∏ l : Fin 4, w l 2) = d1D0)
    (hd1 : (d1_1 : ℤ) * (∏ l : Fin 4, w l 2) = d1D1)
    (hd2 : (d1_2 : ℤ) * (∏ l : Fin 4, w l 2) = d1D2)
    (hd3 : (d1_3 : ℤ) * (∏ l : Fin 4, w l 2) = d1D3)
    (hfb00 : (d1_0 : ℤ) * (w 0 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) = fb00)
    (hfb01 : (d1_1 : ℤ) * (w 0 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) = fb01)
    (hfb02 : (d1_2 : ℤ) * (w 0 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) = fb02)
    (hfb03 : (d1_3 : ℤ) * (w 0 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) = fb03)
    (hfb10 : (d1_0 : ℤ) * (w 1 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) = fb10)
    (hfb11 : (d1_1 : ℤ) * (w 1 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) = fb11)
    (hfb12 : (d1_2 : ℤ) * (w 1 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) = fb12)
    (hfb13 : (d1_3 : ℤ) * (w 1 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) = fb13)
    (hfb20 : (d1_0 : ℤ) * (w 2 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) = fb20)
    (hfb21 : (d1_1 : ℤ) * (w 2 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) = fb21)
    (hfb22 : (d1_2 : ℤ) * (w 2 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) = fb22)
    (hfb23 : (d1_3 : ℤ) * (w 2 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) = fb23)
    (hfb30 : (d1_0 : ℤ) * (w 3 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) = fb30)
    (hfb31 : (d1_1 : ℤ) * (w 3 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) = fb31)
    (hfb32 : (d1_2 : ℤ) * (w 3 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) = fb32)
    (hfb33 : (d1_3 : ℤ) * (w 3 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) = fb33)
    (hc0 : c_int0 * (∏ l : Fin 4, w l 2) = c0)
    (hc1 : c_int1 * (∏ l : Fin 4, w l 2) = c1)
    (hc2 : c_int2 * (∏ l : Fin 4, w l 2) = c2)
    (hc3 : c_int3 * (∏ l : Fin 4, w l 2) = c3)
    (hneg_cover : (c0 < 0 ∨ c1 < 0 ∨ c2 < 0 ∨ c3 < 0) →
      (c_ub < 0 ∨ c_ua < 0 ∨ c_lo < 0)) :
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x ∧
      (∀ i : Fin 4, x i 0 ≤ 1)) ∨
    ((LHS < RHS) ∨ (RHS < LHS) ∨ (c_ub < (0 : ℤ)) ∨ (c_ua < (0 : ℤ)) ∨ (c_lo < (0 : ℤ)) ∨
     efxFlatObs36
       (w 0 0 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2)
       (w 1 0 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2)
       (w 2 0 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2)
       (w 3 0 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2)
       (w 0 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2)
       (w 1 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2)
       (w 2 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2)
       (w 3 1 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2)
       (∏ l : Fin 4, w l 2)
       (z0 : ℤ) (z1 : ℤ) (z2 : ℤ) (z3 : ℤ)
       d1D0 d1D1 d1D2 d1D3
       fb00 fb01 fb02 fb03 fb10 fb11 fb12 fb13 fb20 fb21 fb22 fb23 fb30 fb31 fb32 fb33
       c0 c1 c2 c3) := by
  rcases lt_trichotomy LHS RHS with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · have hD : 0 < ∏ l : Fin 4, w l 2 :=
      Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
    let z : Fin 4 → ℕ := fun i => if i = 0 then z0 else if i = 1 then z1 else if i = 2 then z2 else z3
    let d1 : Fin 4 → ℕ := fun i => if i = 0 then d1_0 else if i = 1 then d1_1 else if i = 2 then d1_2 else d1_3
    let ci : Fin 4 → ℤ := fun i => if i = 0 then c_int0 else if i = 1 then c_int1 else if i = 2 then c_int2 else c_int3
    have hz_le : ∀ i : Fin 4, z i ≤ 1 := by intro i; fin_cases i <;> simp [z, hz0_le, hz1_le, hz2_le, hz3_le]
    rcases qw4_signed_bundle_efx0_or_obs hpos z d1 ci hz_sum hz_le hd1_sum (hsum_of_eq heq)
        with hefx | hn0 | hn1 | hn2 | hn3 | hobs
    · exact Or.inl hefx
    · dsimp only [ci] at hn0; simp only [Fin.isValue, ↓reduceIte] at hn0; rw [hc0] at hn0
      rcases hneg_cover (Or.inl hn0) with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · dsimp only [ci] at hn1; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hn1; rw [hc1] at hn1
      rcases hneg_cover (Or.inr (Or.inl hn1)) with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · dsimp only [ci] at hn2; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hn2; rw [hc2] at hn2
      rcases hneg_cover (Or.inr (Or.inr (Or.inl hn2))) with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · dsimp only [ci] at hn3; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hn3; rw [hc3] at hn3
      rcases hneg_cover (Or.inr (Or.inr (Or.inr hn3))) with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (signedObs12_to_flatObs36 hD
        rfl rfl rfl rfl hd0 hd1 hd2 hd3
        hfb00 hfb01 hfb02 hfb03 hfb10 hfb11 hfb12 hfb13
        hfb20 hfb21 hfb22 hfb23 hfb30 hfb31 hfb32 hfb33
        hc0 hc1 hc2 hc3 hobs))))))
  · exact Or.inr (Or.inr (Or.inl hgt))

theorem imin2_cases (a b : ℤ) :
    let m := min a b
    ((m = a) ∧ (m ≤ b)) ∨ ((m = b) ∧ (m ≤ a)) := by
  intro m
  by_cases h : a ≤ b
  · exact Or.inl ⟨min_eq_left h, le_trans (le_of_eq (min_eq_left h)) h⟩
  · push Not at h
    exact Or.inr ⟨min_eq_right (le_of_lt h), le_trans (le_of_eq (min_eq_right (le_of_lt h))) (le_of_lt h)⟩

theorem imin4_cases (e0 e1 e2 e3 : ℤ) :
    let m := min (min e0 e1) (min e2 e3)
    ((m = e0) ∧ (m ≤ e1) ∧ (m ≤ e2) ∧ (m ≤ e3)) ∨
    ((m = e1) ∧ (m ≤ e0) ∧ (m ≤ e2) ∧ (m ≤ e3)) ∨
    ((m = e2) ∧ (m ≤ e0) ∧ (m ≤ e1) ∧ (m ≤ e3)) ∨
    ((m = e3) ∧ (m ≤ e0) ∧ (m ≤ e1) ∧ (m ≤ e2)) := by
  intro m
  have h0 : m ≤ e0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have h1 : m ≤ e1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have h2 : m ≤ e2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h3 : m ≤ e3 := le_trans (min_le_right _ _) (min_le_right _ _)
  rcases min_choice (min e0 e1) (min e2 e3) with hm | hm
  · rcases min_choice e0 e1 with ha | hb
    · exact Or.inl ⟨hm.trans ha, h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨hm.trans hb, h0, h2, h3⟩)
  · rcases min_choice e2 e3 with hc | hd
    · exact Or.inr (Or.inr (Or.inl ⟨hm.trans hc, h0, h1, h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hm.trans hd, h0, h1, h2⟩))

theorem imax0_cases (m : ℤ) :
    let p := max (0 : ℤ) m
    ((m ≤ (0 : ℤ)) ∧ (p = (0 : ℤ))) ∨ (((0 : ℤ) ≤ m) ∧ (p = m)) := by
  intro p
  by_cases h : m ≤ 0
  · exact Or.inl ⟨h, max_eq_left h⟩
  · push Not at h; exact Or.inr ⟨le_of_lt h, max_eq_right (le_of_lt h)⟩

theorem imax2_cases (a b : ℤ) :
    let p := max a b
    ((p = a) ∧ (b ≤ p)) ∨ ((p = b) ∧ (a ≤ p)) := by
  intro p
  rcases max_choice a b with h | h
  · exact Or.inl ⟨h, le_max_right a b⟩
  · exact Or.inr ⟨h, le_max_left a b⟩

theorem imax3_cases (a b c : ℤ) :
    let p := max (max a b) c
    ((p = a) ∧ (b ≤ p) ∧ (c ≤ p)) ∨
    ((p = b) ∧ (a ≤ p) ∧ (c ≤ p)) ∨
    ((p = c) ∧ (a ≤ p) ∧ (b ≤ p)) := by
  intro p
  have ha : a ≤ p := le_trans (le_max_left a b) (le_max_left _ _)
  have hb : b ≤ p := le_trans (le_max_right a b) (le_max_left _ _)
  have hc : c ≤ p := le_max_right _ _
  rcases max_choice (max a b) c with hm | hm
  · rcases max_choice a b with h1 | h2
    · exact Or.inl ⟨hm.trans h1, hb, hc⟩
    · exact Or.inr (Or.inl ⟨hm.trans h2, ha, hc⟩)
  · exact Or.inr (Or.inr ⟨hm, ha, hb⟩)

theorem int_gap_zero_D {D v : ℤ} (hD : 0 < D) (x : ℤ) (hv : v = x * D)
    {rhs_lo rhs_hi : ℤ} (k : ℤ) (hlo : rhs_lo = k * D) (hhi : rhs_hi = (k + 1) * D) :
    (v ≤ rhs_lo) ∨ (rhs_hi ≤ v) := by
  subst hv hlo hhi
  by_cases h : x ≤ k
  · exact Or.inl (mul_le_mul_of_nonneg_right h (le_of_lt hD))
  · exact Or.inr (mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD))

theorem int_gap_pair_D {D u v : ℤ} (hD : 0 < D) (x y : ℤ) (hu : u = x * D) (hv : v = y * D)
    {rhs_lo rhs_hi : ℤ} (k : ℤ) (hlo : rhs_lo = u + k * D) (hhi : rhs_hi = u + (k + 1) * D) :
    (v ≤ rhs_lo) ∨ (rhs_hi ≤ v) := by
  subst hu hv hlo hhi
  by_cases h : y ≤ x + k
  · left
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt hD)
    linarith [show (x + k) * D = x * D + k * D by ring]
  · right
    have hm := mul_le_mul_of_nonneg_right (by omega : x + k + 1 ≤ y) (le_of_lt hD)
    linarith [show (x + k + 1) * D = x * D + (k + 1) * D by ring]

theorem sign3_cut_q {q : ℕ} (hq : 1 ≤ q) {X qX : ℤ} (hEq : qX = (q : ℤ) * X) :
    ((X ≤ (0 : ℤ)) ∨ ((0 : ℤ) < qX)) ∧
    (((0 : ℤ) < X) ∨ (qX ≤ (0 : ℤ))) ∧
    (((0 : ℤ) ≤ X) ∨ (qX < (0 : ℤ))) ∧
    ((X < (0 : ℤ)) ∨ ((0 : ℤ) ≤ qX)) := by
  have hqp : (0 : ℤ) < (q : ℤ) := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : X ≤ 0
    · exact Or.inl h
    · push Not at h; exact Or.inr (by rw [hEq]; exact mul_pos hqp h)
  · by_cases h : 0 < X
    · exact Or.inl h
    · push Not at h; exact Or.inr (by rw [hEq]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hqp) h)
  · by_cases h : 0 ≤ X
    · exact Or.inl h
    · push Not at h; exact Or.inr (by rw [hEq]; exact mul_neg_of_pos_of_neg hqp h)
  · by_cases h : X < 0
    · exact Or.inl h
    · push Not at h; exact Or.inr (by rw [hEq]; exact mul_nonneg (le_of_lt hqp) h)


theorem q_lin_d1_cast {q k_lo : ℕ} (hq : k_lo ≤ q) (tq tr : ℤ)
    (htq : 0 ≤ tq) (hlo : 0 ≤ tq * (k_lo : ℤ) + tr) :
    let d : ℕ := (tq * (q : ℤ) + tr).toNat
    ((d : ℤ) = tq * (q : ℤ) + tr) ∧
    (∀ x : ℤ, (d : ℤ) * x = tq * ((q : ℤ) * x) + tr * x) := by
  intro d
  have hnn : 0 ≤ tq * (q : ℤ) + tr := by
    have hm : tq * (k_lo : ℤ) ≤ tq * (q : ℤ) :=
      mul_le_mul_of_nonneg_left (by omega) htq
    linarith
  have hd : (d : ℤ) = tq * (q : ℤ) + tr := Int.toNat_of_nonneg hnn
  exact ⟨hd, fun x => by rw [hd]; ring⟩

theorem q_cone_chain_lo {q : ℕ} (k_lo : ℤ) (hq : k_lo ≤ (q : ℤ))
    {D x0 x1 x2 x3 x4 : ℤ} (hD : 0 < D)
    (h01 : x1 ≤ x0) (h12 : x2 ≤ x1) (h23 : x3 ≤ x2) (h34 : x4 ≤ x3) (h4 : 0 ≤ x4) :
    let qm : ℤ → ℤ := fun u => (q : ℤ) * u
    (k_lo * D ≤ qm D) ∧
    ((qm x1 - k_lo * x1) ≤ (qm x0 - k_lo * x0)) ∧
    ((qm x2 - k_lo * x2) ≤ (qm x1 - k_lo * x1)) ∧
    ((qm x3 - k_lo * x3) ≤ (qm x2 - k_lo * x2)) ∧
    ((qm x4 - k_lo * x4) ≤ (qm x3 - k_lo * x3)) ∧
    ((0 : ℤ) ≤ (qm x4 - k_lo * x4)) := by
  intro qm
  have hd : 0 ≤ (q : ℤ) - k_lo := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_right hq (le_of_lt hD); dsimp [qm]; linarith
  · have hm := mul_le_mul_of_nonneg_left h01 hd; dsimp [qm]; linarith
  · have hm := mul_le_mul_of_nonneg_left h12 hd; dsimp [qm]; linarith
  · have hm := mul_le_mul_of_nonneg_left h23 hd; dsimp [qm]; linarith
  · have hm := mul_le_mul_of_nonneg_left h34 hd; dsimp [qm]; linarith
  · have hm := mul_nonneg hd h4; dsimp [qm]; linarith

theorem q_cone_chain_hi {q : ℕ} (k_hi : ℤ) (hq : (q : ℤ) ≤ k_hi)
    {D x0 x1 x2 x3 x4 : ℤ} (hD : 0 < D)
    (h01 : x1 ≤ x0) (h12 : x2 ≤ x1) (h23 : x3 ≤ x2) (h34 : x4 ≤ x3) (h4 : 0 ≤ x4) :
    let qm : ℤ → ℤ := fun u => (q : ℤ) * u
    (qm D ≤ k_hi * D) ∧
    ((k_hi * x1 - qm x1) ≤ (k_hi * x0 - qm x0)) ∧
    ((k_hi * x2 - qm x2) ≤ (k_hi * x1 - qm x1)) ∧
    ((k_hi * x3 - qm x3) ≤ (k_hi * x2 - qm x2)) ∧
    ((k_hi * x4 - qm x4) ≤ (k_hi * x3 - qm x3)) ∧
    ((0 : ℤ) ≤ (k_hi * x4 - qm x4)) := by
  intro qm
  have hd : 0 ≤ k_hi - (q : ℤ) := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_right hq (le_of_lt hD); dsimp [qm]; linarith
  · have hm := mul_le_mul_of_nonneg_left h01 hd; dsimp [qm]; linarith
  · have hm := mul_le_mul_of_nonneg_left h12 hd; dsimp [qm]; linarith
  · have hm := mul_le_mul_of_nonneg_left h23 hd; dsimp [qm]; linarith
  · have hm := mul_le_mul_of_nonneg_left h34 hd; dsimp [qm]; linarith
  · have hm := mul_nonneg hd h4; dsimp [qm]; linarith


theorem fin4_exists_or {P : Fin 4 → Prop} (h : ∃ i : Fin 4, P i) :
    P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  rcases h with ⟨i, hi⟩
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (Or.inl hi))
  · exact Or.inr (Or.inr (Or.inr hi))

theorem card_ge3_others_of_mem {P : Fin 4 → Prop} [DecidablePred P]
    (hcard : 3 ≤ (Finset.univ.filter P).card)
    (z : Fin 4) (hz : z ∈ Finset.univ.filter P) :
    match z with
    | 0 => (P 1 ∧ P 2) ∨ (P 1 ∧ P 3) ∨ (P 2 ∧ P 3)
    | 1 => (P 0 ∧ P 2) ∨ (P 0 ∧ P 3) ∨ (P 2 ∧ P 3)
    | 2 => (P 0 ∧ P 1) ∨ (P 0 ∧ P 3) ∨ (P 1 ∧ P 3)
    | 3 => (P 0 ∧ P 1) ∨ (P 0 ∧ P 2) ∨ (P 1 ∧ P 2) := by
  have h1 : 1 < ((Finset.univ.filter P).erase z).card := by
    rw [Finset.card_erase_of_mem hz]; omega
  rcases Finset.one_lt_card.mp h1 with ⟨a, ha, b, hb, hab⟩
  have ⟨hane, haP⟩ := Finset.mem_erase.mp ha
  have ⟨hbne, hbP⟩ := Finset.mem_erase.mp hb
  have ha' : P a := (Finset.mem_filter.mp haP).2
  have hb' : P b := (Finset.mem_filter.mp hbP).2
  fin_cases z <;> fin_cases a <;> fin_cases b <;>
    (dsimp at hab hane hbne ha' hb' ⊢
     first | exact False.elim (hab rfl) | exact False.elim (hane rfl) | exact False.elim (hbne rfl) | tauto)

end TwoZerosAux

end TruthMines.AdditiveEFX
