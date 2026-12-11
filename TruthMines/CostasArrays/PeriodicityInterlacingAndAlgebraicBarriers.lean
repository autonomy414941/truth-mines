import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.CostasArrays.Defs
import TruthMines.CostasArrays.WelchAndGolombConstructions

/-!
# Structural Barriers for Costas Arrays: Parity Interlacing, Periodicity, and Characteristic-Two Frobenius Obstructions

This module proves four pure-kernel structural impossibility theorems obstructing classical and
modern approaches to constructing Costas arrays at the smallest open orders `n = 32` and `n = 33`
(and infinite families containing them):

1. **Sharp Adjacent-Odd-Step and Parity-Interlacing Impossibility (`n ≥ 3`)**
   (`not_isCostasPermutation_of_adjacent_odd_diff`, `no_parityInterlaced_costasPermutation`,
   with sharpness witness `exists_adjacent_odd_costasPermutation_two` at `n = 2`).
2. **Circular Parity Obstruction and Herbert Taylor's Doubly-Periodic Impossibility (`n ≥ 3`)**
   (`even_of_isCircularCostas_ge_two`, `not_isDoublyPeriodicCostas_of_ge_three`,
   with sharpness witness `exists_doublyPeriodicCostas_two` at `n = 2`).
3. **All-`m ≥ 3` Characteristic-Two Frobenius Corner-Extension Impossibility**
   (`golomb_charTwo_all_four_quadrants_nonempty`,
   `no_charTwo_golomb_singleCorner_costas`, `no_charTwo_golomb_doubleCorner_costas`,
   `no_galoisFieldTwo_five_doubleCorner_order_thirtyTwo`).
4. **Arithmetic Prime-Power Desert and Mod-`37` Golden-Ratio Emergent Exclusion around `32, 33`**
   (`primePower_desert_around_thirtyTwo_and_thirtyThree`,
   `no_goldenRatio_emergent_roots_mod_thirtySeven`).
-/

namespace TruthMines.CostasArrays

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## Section A: Sharp Adjacent-Odd-Step and Parity-Interlacing Barrier (`n ≥ 3`) -/

private theorem sum_fin_two_mul_add_one :
    ∀ k : ℕ, ∑ t : Fin k, (2 * (t.val : ℤ) + 1) = (k : ℤ) ^ 2
  | 0 => by simp
  | r + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [sum_fin_two_mul_add_one r]
      push_cast
      ring

private def oddSlot (m : ℕ) (t : Fin (2 * m)) : ℤ :=
  2 * (t.val : ℤ) + 1 - 2 * (m : ℤ)

private theorem sum_oddSlot_eq_zero (m : ℕ) :
    ∑ t : Fin (2 * m), oddSlot m t = 0 := by
  dsimp [oddSlot]
  rw [Finset.sum_sub_distrib, sum_fin_two_mul_add_one (2 * m),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]
  push_cast
  ring

private theorem exists_oddSlot_of_odd_bounded {m : ℕ} {z : ℤ}
    (hodd : z % 2 ≠ 0) (hlo : -(2 * (m : ℤ) - 1) ≤ z) (hhi : z ≤ 2 * (m : ℤ) - 1) :
    ∃ t : Fin (2 * m), oddSlot m t = z := by
  let idx : ℕ := ((z + (2 * (m : ℤ) - 1)) / 2).toNat
  have hidx_lt : idx < 2 * m := by
    dsimp [idx]
    omega
  refine ⟨⟨idx, hidx_lt⟩, ?_⟩
  dsimp [oddSlot, idx]
  omega

private theorem sum_fin_adjacent_sub :
    ∀ (k : ℕ) (g : ℕ → ℤ),
      ∑ i : Fin k, (g (i.val + 1) - g i.val) = g k - g 0
  | 0, _ => by simp
  | r + 1, g => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [sum_fin_adjacent_sub r g]
      ring

private theorem sum_stepOne_diffs {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    ∑ i : Fin (n - 1),
        ((f ⟨i.val + 1, by omega⟩ : ℤ) - (f ⟨i.val, by omega⟩ : ℤ)) =
      (f ⟨n - 1, by omega⟩ : ℤ) - (f ⟨0, by omega⟩ : ℤ) := by
  let g : ℕ → ℤ := fun k => if h : k < n then (f ⟨k, h⟩ : ℤ) else 0
  have hcongr :
      (∑ i : Fin (n - 1),
        ((f ⟨i.val + 1, by omega⟩ : ℤ) - (f ⟨i.val, by omega⟩ : ℤ))) =
      ∑ i : Fin (n - 1), (g (i.val + 1) - g i.val) := by
    apply Finset.sum_congr rfl
    intro i _
    have h1 : i.val + 1 < n := by omega
    have h0 : i.val < n := by omega
    simp [g, h1, h0]
  rw [hcongr, sum_fin_adjacent_sub (n - 1) g]
  have hn1 : n - 1 < n := by omega
  have h0 : 0 < n := by omega
  simp [g, hn1, h0]

/-- **Sharpness at `n = 2`**: at order `n = 2`, there exists a Costas permutation whose adjacent
step-`1` difference is odd. -/
theorem exists_adjacent_odd_costasPermutation_two :
    ∃ f : Fin 2 → Fin 2,
      (∀ (i : ℕ) (hi : i + 1 < 2),
        ((f ⟨i + 1, hi⟩ : ℤ) - (f ⟨i, Nat.lt_of_succ_lt hi⟩ : ℤ)) % 2 ≠ 0) ∧
      IsCostasPermutation f := by
  refine ⟨id, ?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  · refine ⟨Function.bijective_id, ?_⟩
    intro i j k hik hjk hk _
    omega

/-- **Sharp Adjacent-Odd-Step Impossibility Theorem (`n ≥ 3`)**: no permutation `f : Fin n → Fin n`
of order `n ≥ 3` whose adjacent vertical steps `f(i + 1) - f(i)` are all odd can satisfy the
Costas property. -/
theorem not_isCostasPermutation_of_adjacent_odd_diff {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → Fin n)
    (hodd : ∀ (i : ℕ) (hi : i + 1 < n),
      ((f ⟨i + 1, hi⟩ : ℤ) - (f ⟨i, Nat.lt_of_succ_lt hi⟩ : ℤ)) % 2 ≠ 0) :
    ¬ IsCostasPermutation f := by
  rintro ⟨hbij, hdiff⟩
  have hinj : Function.Injective f := hbij.1
  let d : Fin (n - 1) → ℤ := fun i =>
    (f ⟨i.val + 1, by omega⟩ : ℤ) - (f ⟨i.val, by omega⟩ : ℤ)
  have hd_inj : Function.Injective d := by
    intro i j hij
    apply Fin.ext
    exact hdiff i.val j.val 1 (by omega) (by omega) (by omega) hij
  have hsum_tel : ∑ i : Fin (n - 1), d i =
      (f ⟨n - 1, by omega⟩ : ℤ) - (f ⟨0, by omega⟩ : ℤ) :=
    sum_stepOne_diffs (by omega) f
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 2 ≤ m := by omega
    have hslot_ex : ∀ i : Fin (2 * m - 1), ∃ t : Fin (2 * m), oddSlot m t = d i := by
      intro i
      have h1 := (f ⟨i.val + 1, by omega⟩).isLt
      have h0 := (f ⟨i.val, by omega⟩).isLt
      have ho : (d i) % 2 ≠ 0 := hodd i.val (by omega)
      exact exists_oddSlot_of_odd_bounded ho (by dsimp [d] at ho ⊢; omega) (by dsimp [d] at ho ⊢; omega)
    choose slot hslot using hslot_ex
    have hslot_inj : Function.Injective slot := by
      intro i j hij
      apply hd_inj
      rw [← hslot i, ← hslot j, hij]
    let img : Finset (Fin (2 * m)) := Finset.univ.image slot
    have himg_card : img.card = 2 * m - 1 := by
      dsimp [img]
      rw [Finset.card_image_of_injective _ hslot_inj, Finset.card_univ, Fintype.card_fin]
    have hcompl_card : (Finset.univ \ img).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, himg_card]
      omega
    rcases Finset.card_eq_one.mp hcompl_card with ⟨tMiss, htMiss_eq⟩
    have htMiss_not_mem : tMiss ∉ img := by
      have hmem : tMiss ∈ Finset.univ \ img := by rw [htMiss_eq]; exact Finset.mem_singleton_self _
      exact (Finset.mem_sdiff.mp hmem).2
    have himg_eq_erase : img = Finset.univ.erase tMiss := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hx hxeq; subst hxeq; exact htMiss_not_mem hx
      · intro hxne
        by_contra hxnot
        have hxsdiff : x ∈ Finset.univ \ img :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxnot⟩
        rw [htMiss_eq, Finset.mem_singleton] at hxsdiff
        exact hxne hxsdiff
    let tMin : Fin (2 * m) := ⟨0, by omega⟩
    let tMax : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    have hnot_both : ¬ (tMin ∈ img ∧ tMax ∈ img) := by
      rintro ⟨hmin, hmax⟩
      rcases Finset.mem_image.mp hmin with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp hmax with ⟨j, _, hj⟩
      have hdi : d i = -(2 * (m : ℤ) - 1) := by
        rw [← hslot i, hi]; dsimp [oddSlot, tMin]; omega
      have hdj : d j = 2 * (m : ℤ) - 1 := by
        rw [← hslot j, hj]; dsimp [oddSlot, tMax]; omega
      have hfi1 := (f ⟨i.val + 1, by omega⟩).isLt
      have hfi0 := (f ⟨i.val, by omega⟩).isLt
      have hfj1 := (f ⟨j.val + 1, by omega⟩).isLt
      have hfj0 := (f ⟨j.val, by omega⟩).isLt
      have hi_vals : (f ⟨i.val, by omega⟩).val = 2 * m - 1 ∧
          (f ⟨i.val + 1, by omega⟩).val = 0 := by
        dsimp [d] at hdi; omega
      have hj_vals : (f ⟨j.val, by omega⟩).val = 0 ∧
          (f ⟨j.val + 1, by omega⟩).val = 2 * m - 1 := by
        dsimp [d] at hdj; omega
      have heq1 : (⟨i.val, by omega⟩ : Fin (2 * m)) = ⟨j.val + 1, by omega⟩ :=
        hinj (Fin.ext (by omega))
      have heq2 : (⟨i.val + 1, by omega⟩ : Fin (2 * m)) = ⟨j.val, by omega⟩ :=
        hinj (Fin.ext (by omega))
      have hv1 : i.val = j.val + 1 := congrArg Fin.val heq1
      have hv2 : i.val + 1 = j.val := congrArg Fin.val heq2
      omega
    have hsum_img : ∑ i : Fin (2 * m - 1), d i = - oddSlot m tMiss := by
      have h1 : ∑ i : Fin (2 * m - 1), d i = ∑ i : Fin (2 * m - 1), oddSlot m (slot i) := by
        apply Finset.sum_congr rfl; intro i _; exact (hslot i).symm
      rw [h1, ← Finset.sum_image (fun a _ b _ hab => hslot_inj hab)]
      change ∑ x ∈ img, oddSlot m x = - oddSlot m tMiss
      rw [himg_eq_erase]
      have hadd := Finset.add_sum_erase Finset.univ (oddSlot m) (Finset.mem_univ tMiss)
      rw [sum_oddSlot_eq_zero] at hadd
      linarith
    have hmiss_cases : tMiss = tMin ∨ tMiss = tMax := by
      by_cases h1 : tMiss = tMin
      · exact Or.inl h1
      · right
        by_contra h2
        have hmin_in : tMin ∈ img := by
          rw [himg_eq_erase]; exact Finset.mem_erase.mpr ⟨fun h => h1 h.symm, Finset.mem_univ _⟩
        have hmax_in : tMax ∈ img := by
          rw [himg_eq_erase]; exact Finset.mem_erase.mpr ⟨fun h => h2 h.symm, Finset.mem_univ _⟩
        exact hnot_both ⟨hmin_in, hmax_in⟩
    have hf_last_lt := (f ⟨2 * m - 1, by omega⟩).isLt
    have hf_zero_lt := (f ⟨0, by omega⟩).isLt
    have htMin_ne_tMax : tMin ≠ tMax := by
      intro h; have hv := congrArg Fin.val h; dsimp [tMin, tMax] at hv; omega
    rcases hmiss_cases with hmiss_min | hmiss_max
    · have hmax_in : tMax ∈ img := by
        rw [himg_eq_erase, hmiss_min]
        exact Finset.mem_erase.mpr ⟨htMin_ne_tMax.symm, Finset.mem_univ _⟩
      rcases Finset.mem_image.mp hmax_in with ⟨j, _, hj⟩
      have hdj : d j = 2 * (m : ℤ) - 1 := by
        rw [← hslot j, hj]; dsimp [oddSlot, tMax]; omega
      have hfj1 := (f ⟨j.val + 1, by omega⟩).isLt
      have hfj0 := (f ⟨j.val, by omega⟩).isLt
      have hj_vals : (f ⟨j.val, by omega⟩).val = 0 ∧
          (f ⟨j.val + 1, by omega⟩).val = 2 * m - 1 := by
        dsimp [d] at hdj; omega
      have htel_val : (f ⟨2 * m - 1, by omega⟩ : ℤ) - (f ⟨0, by omega⟩ : ℤ) =
          2 * (m : ℤ) - 1 := by
        rw [← hsum_tel, hsum_img, hmiss_min]; dsimp [oddSlot, tMin]; omega
      have hend_vals : (f ⟨0, by omega⟩).val = 0 ∧
          (f ⟨2 * m - 1, by omega⟩).val = 2 * m - 1 := by omega
      have hj0 : j.val = 0 :=
        congrArg Fin.val (hinj (Fin.ext
          (by omega : (f ⟨j.val, by omega⟩).val = (f ⟨0, by omega⟩).val)))
      have hj1 : j.val + 1 = 2 * m - 1 :=
        congrArg Fin.val (hinj (Fin.ext
          (by omega : (f ⟨j.val + 1, by omega⟩).val = (f ⟨2 * m - 1, by omega⟩).val)))
      omega
    · have hmin_in : tMin ∈ img := by
        rw [himg_eq_erase, hmiss_max]
        exact Finset.mem_erase.mpr ⟨htMin_ne_tMax, Finset.mem_univ _⟩
      rcases Finset.mem_image.mp hmin_in with ⟨i, _, hi⟩
      have hdi : d i = -(2 * (m : ℤ) - 1) := by
        rw [← hslot i, hi]; dsimp [oddSlot, tMin]; omega
      have hfi1 := (f ⟨i.val + 1, by omega⟩).isLt
      have hfi0 := (f ⟨i.val, by omega⟩).isLt
      have hi_vals : (f ⟨i.val, by omega⟩).val = 2 * m - 1 ∧
          (f ⟨i.val + 1, by omega⟩).val = 0 := by
        dsimp [d] at hdi; omega
      have htel_val : (f ⟨2 * m - 1, by omega⟩ : ℤ) - (f ⟨0, by omega⟩ : ℤ) =
          -(2 * (m : ℤ) - 1) := by
        rw [← hsum_tel, hsum_img, hmiss_max]; dsimp [oddSlot, tMax]; omega
      have hend_vals : (f ⟨0, by omega⟩).val = 2 * m - 1 ∧
          (f ⟨2 * m - 1, by omega⟩).val = 0 := by omega
      have hi0 : i.val = 0 :=
        congrArg Fin.val (hinj (Fin.ext
          (by omega : (f ⟨i.val, by omega⟩).val = (f ⟨0, by omega⟩).val)))
      have hi1 : i.val + 1 = 2 * m - 1 :=
        congrArg Fin.val (hinj (Fin.ext
          (by omega : (f ⟨i.val + 1, by omega⟩).val = (f ⟨2 * m - 1, by omega⟩).val)))
      omega
  · have hm : 1 ≤ m := by omega
    have hslot_ex : ∀ i : Fin (2 * m + 1 - 1), ∃ t : Fin (2 * m), oddSlot m t = d i := by
      intro i
      have h1 := (f ⟨i.val + 1, by omega⟩).isLt
      have h0 := (f ⟨i.val, by omega⟩).isLt
      have ho : (d i) % 2 ≠ 0 := hodd i.val (by omega)
      exact exists_oddSlot_of_odd_bounded ho (by dsimp [d] at ho ⊢; omega) (by dsimp [d] at ho ⊢; omega)
    choose slot hslot using hslot_ex
    have hslot_inj : Function.Injective slot := by
      intro i j hij
      apply hd_inj
      rw [← hslot i, ← hslot j, hij]
    have hcard_eq : Fintype.card (Fin (2 * m + 1 - 1)) = Fintype.card (Fin (2 * m)) := by
      simp
    have hslot_bij : Function.Bijective slot :=
      (Fintype.bijective_iff_injective_and_card slot).mpr ⟨hslot_inj, hcard_eq⟩
    let eSlot : Fin (2 * m + 1 - 1) ≃ Fin (2 * m) := Equiv.ofBijective slot hslot_bij
    have hsum_zero : ∑ i : Fin (2 * m + 1 - 1), d i = 0 := by
      have h1 : ∑ i : Fin (2 * m + 1 - 1), d i =
          ∑ i : Fin (2 * m + 1 - 1), oddSlot m (eSlot i) := by
        apply Finset.sum_congr rfl; intro i _; exact (hslot i).symm
      rw [h1, Equiv.sum_comp eSlot (oddSlot m), sum_oddSlot_eq_zero]
    rw [hsum_zero] at hsum_tel
    have hf_eq : f ⟨2 * m + 1 - 1, by omega⟩ = f ⟨0, by omega⟩ := by
      apply Fin.ext
      omega
    have hidx_eq : 2 * m + 1 - 1 = 0 := congrArg Fin.val (hinj hf_eq)
    omega

/-- Corollary unifying Freedman-Levenshtein (1985) and Drakakis-Rickard-Gong (2008): no permutation
`f : Fin n → Fin n` of order `n ≥ 3` whose value parity alternates across columns can be a Costas
permutation. -/
theorem no_parityInterlaced_costasPermutation {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → Fin n) (parityOffset : ℕ)
    (hpar : ∀ i : Fin n, (f i).val % 2 = (i.val + parityOffset) % 2) :
    ¬ IsCostasPermutation f := by
  apply not_isCostasPermutation_of_adjacent_odd_diff hn f
  intro i hi
  have h1 := hpar ⟨i + 1, hi⟩
  have h0 := hpar ⟨i, Nat.lt_of_succ_lt hi⟩
  dsimp at h1 h0
  omega

/-! ## Section B: Circular Parity Barrier and Herbert Taylor's Doubly-Periodic Impossibility -/

/-- A map `φ : ZMod n → ZMod (n + 1)` is a **circular Costas sequence** (Golomb and Moreno 1996;
Rubio and Torres 2022) if `n ≥ 1`, `φ` is injective, and every non-zero cyclic difference map
`i ↦ φ(i + k) - φ(i)` is injective. -/
def IsCircularCostas {n : ℕ} (φ : ZMod n → ZMod (n + 1)) : Prop :=
  1 ≤ n ∧
  Function.Injective φ ∧
  ∀ k : ZMod n, k ≠ 0 → Function.Injective (fun i : ZMod n => φ (i + k) - φ i)

private theorem sum_fin_nat_double :
    ∀ k : ℕ, 2 * (∑ t : Fin k, t.val) = k * (k - 1)
  | 0 => by simp
  | r + 1 => by
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [sum_fin_nat_double r]
      cases r with
      | zero => simp
      | succ s =>
          simp only [Nat.add_sub_cancel]
          ring

/-- **Circular Costas Even-Order Obstruction**: every circular Costas map `φ : ZMod n → ZMod (n + 1)`
of order `n ≥ 2` must have `Even n` (ruling out `n = 33` and all eleven odd open orders `≤ 100`). -/
theorem even_of_isCircularCostas_ge_two {n : ℕ} {φ : ZMod n → ZMod (n + 1)}
    (hn : 2 ≤ n) (hφ : IsCircularCostas φ) :
    Even n := by
  by_contra hnot_even
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact hnot_even ⟨m, by ring⟩
  · have hm : 1 ≤ m := by omega
    let N : ℕ := 2 * m + 1
    have : NeZero N := ⟨by dsimp [N]; omega⟩
    have : NeZero (N + 1) := ⟨by dsimp [N]; omega⟩
    have hone_ne : (1 : ZMod N) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      have hv1 : ((1 : ℕ) : ZMod N).val = 1 % N := ZMod.val_natCast (n := N) 1
      change ((1 : ℕ) : ZMod N).val = (0 : ZMod N).val at hv
      rw [hv1, ZMod.val_zero, Nat.mod_eq_of_lt (by dsimp [N]; omega)] at hv
      omega
    let Δ : ZMod N → ZMod (N + 1) := fun i => φ (i + 1) - φ i
    have hΔ_inj : Function.Injective Δ := hφ.2.2 1 hone_ne
    have hΔ_ne_zero : ∀ i : ZMod N, Δ i ≠ 0 := by
      intro i h0
      have hfeq : φ (i + 1) = φ i := sub_eq_zero.mp h0
      have hieq : i + 1 = i := hφ.2.1 hfeq
      have h10 : (1 : ZMod N) = 0 := by linear_combination hieq
      exact hone_ne h10
    have himg_sub : Finset.univ.image Δ ⊆ Finset.univ.erase (0 : ZMod (N + 1)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨hΔ_ne_zero i, Finset.mem_univ _⟩
    have himg_card : (Finset.univ.image Δ).card = N := by
      rw [Finset.card_image_of_injective _ hΔ_inj, Finset.card_univ, ZMod.card N]
    have herase_card : (Finset.univ.erase (0 : ZMod (N + 1))).card = N := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card (N + 1)]
      omega
    have himg_eq : Finset.univ.image Δ = Finset.univ.erase (0 : ZMod (N + 1)) :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, herase_card])
    have hsum_zero : ∑ i : ZMod N, Δ i = 0 := by
      dsimp [Δ]
      rw [Finset.sum_sub_distrib]
      have hshift : (∑ i : ZMod N, φ (i + 1)) = ∑ i : ZMod N, φ i :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) φ
      rw [hshift, sub_self]
    have hsum_univ : ∑ i : ZMod N, Δ i = ∑ x : ZMod (N + 1), x := by
      have himg_sum : ∑ x ∈ Finset.univ.image Δ, x = ∑ i : ZMod N, Δ i :=
        Finset.sum_image (fun a _ b _ hab => hΔ_inj hab)
      rw [← himg_sum, himg_eq]
      have hadd := Finset.add_sum_erase Finset.univ (id : ZMod (N + 1) → ZMod (N + 1))
        (Finset.mem_univ (0 : ZMod (N + 1)))
      simp at hadd ⊢
    let castFin : Fin (N + 1) → ZMod (N + 1) := fun t => (t.val : ZMod (N + 1))
    have hcast_inj : Function.Injective castFin := by
      intro a b hab
      have hv := congrArg ZMod.val hab
      dsimp [castFin] at hv
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hv
      exact Fin.ext hv
    have hcast_bij : Function.Bijective castFin :=
      (Fintype.bijective_iff_injective_and_card castFin).mpr
        ⟨hcast_inj, by rw [Fintype.card_fin, ZMod.card (N + 1)]⟩
    let eCast : Fin (N + 1) ≃ ZMod (N + 1) := Equiv.ofBijective castFin hcast_bij
    have hfin_sum : ∑ t : Fin (N + 1), t.val = (2 * m + 1) * (m + 1) := by
      have hd := sum_fin_nat_double (2 * m + 2)
      have hrhs : (2 * m + 2) * (2 * m + 2 - 1) = 2 * ((2 * m + 1) * (m + 1)) := by
        have hsub : 2 * m + 2 - 1 = 2 * m + 1 := by omega
        rw [hsub]; ring
      rw [hrhs] at hd
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hd
    have hsum_eval : ∑ x : ZMod (N + 1), x = ((m + 1 : ℕ) : ZMod (N + 1)) := by
      change ∑ x : ZMod (N + 1), id x = ((m + 1 : ℕ) : ZMod (N + 1))
      rw [← Equiv.sum_comp eCast (id : ZMod (N + 1) → ZMod (N + 1))]
      change ∑ t : Fin (N + 1), (t.val : ZMod (N + 1)) = ((m + 1 : ℕ) : ZMod (N + 1))
      rw [← Nat.cast_sum, hfin_sum]
      have hdecomp : (2 * m + 1) * (m + 1) = m * (N + 1) + (m + 1) := by
        dsimp [N]; ring
      rw [hdecomp, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
    rw [hsum_zero] at hsum_univ
    rw [hsum_eval] at hsum_univ
    have hv := congrArg ZMod.val hsum_univ
    rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by dsimp [N]; omega)] at hv
    omega

/-- Cyclic toroidal `n × n` window of `f : Fin n → Fin n` shifted by `(c, r)` modulo `n`. -/
def toroidalWindow {n : ℕ} (f : Fin n → Fin n) (c r : ℕ) : Fin n → Fin n :=
  fun u =>
    have hn : 0 < n := Nat.zero_lt_of_lt u.isLt
    ⟨((f ⟨(u.val + c) % n, Nat.mod_lt _ hn⟩).val + r) % n, Nat.mod_lt _ hn⟩

/-- `f : Fin n → Fin n` is **doubly periodic Costas** if every `n × n` toroidal window
`toroidalWindow f c r` (`c, r ∈ ℕ`) is a Costas permutation. -/
def IsDoublyPeriodicCostas {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∀ c r : ℕ, IsCostasPermutation (toroidalWindow f c r)

/-- **Sharpness at `n = 2`**: the `2 × 2` identity array is doubly periodic Costas. -/
theorem exists_doublyPeriodicCostas_two :
    ∃ f : Fin 2 → Fin 2, IsDoublyPeriodicCostas f := by
  refine ⟨id, fun c r => ?_⟩
  refine ⟨?_, fun i j k hik hjk hk _ => by omega⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro u v huv
  have hv := congrArg Fin.val huv
  dsimp [toroidalWindow] at hv
  have hu2 := u.isLt
  have hv2 := v.isLt
  apply Fin.ext
  omega

private theorem mod_add_sub_of_lt {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (a + n - b) % n = if b ≤ a then a - b else a + n - b := by
  split_ifs with hba
  · have heq : a + n - b = (a - b) + n := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem mod_succ_of_lt {a n : ℕ} (ha : a < n) :
    (a + 1) % n = if a + 1 < n then a + 1 else 0 := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have heq : a + 1 = n := by omega
    rw [heq, Nat.mod_self]



private theorem two_mul_sub_two_mul_lt {i H : ℕ} (hi : i < 2 * H) :
    2 * i - 2 * H < 2 * H := by omega

private theorem mod_sub_add_cancel {i c n : ℕ} (hi : i < n) (hn : 0 < n) :
    ((i + n - c % n) % n + c) % n = i := by
  have hdiv : c = n * (c / n) + c % n := (Nat.div_add_mod c n).symm
  have hcm : c % n < n := Nat.mod_lt c hn
  rw [Nat.mod_add_mod]
  have hmul : n * (c / n + 1) = n * (c / n) + n := Nat.mul_succ n (c / n)
  have hrew : i + n - c % n + c = i + n * (c / n + 1) := by omega
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

private theorem mod_add_pred_lt {u c i n : ℕ} (hu : u < n) (hrec : (u + c) % n = i)
    (hne : (n - 1 + c) % n ≠ i) : u + 1 < n := by
  have hne_pred : u ≠ n - 1 := by
    intro heq; rw [heq] at hrec; exact hne hrec
  omega

private theorem diff_wrap_eq {Y₁ Y₂ s n : ℕ} (hY₁ : Y₁ < n) (hY₂ : Y₂ < n)
    (hs2 : s ≤ n - 1) (hr_wrap : (Y₁ + s < n) ↔ (Y₂ + s < n)) :
    (((Y₁ + s) % n : ℕ) : ℤ) - (Y₁ : ℤ) = (((Y₂ + s) % n : ℕ) : ℤ) - (Y₂ : ℤ) := by
  by_cases hw1 : Y₁ + s < n
  · have hw2 : Y₂ + s < n := hr_wrap.mp hw1
    rw [Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw2]
    omega
  · have hw2 : ¬ (Y₂ + s < n) := fun h => hw1 (hr_wrap.mpr h)
    have hm1 : (Y₁ + s) % n = Y₁ + s - n := by
      have heq : Y₁ + s = (Y₁ + s - n) + n := by omega
      conv_lhs => rw [heq, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have hm2 : (Y₂ + s) % n = Y₂ + s - n := by
      have heq : Y₂ + s = (Y₂ + s - n) + n := by omega
      conv_lhs => rw [heq, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2]
    omega

private theorem mod_add_of_lt {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have heq : a + b = (a + b - n) + n := by omega
    conv_lhs => rw [heq, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)


private theorem mod_sub_eq_n_sub_imp {y₁ y₂ z s n : ℕ}
    (hy₁ : y₁ < n) (hy₂ : y₂ < n) (hz : z < n)
    (hn2 : n = 2 * s)
    (hd : (if y₁ ≤ y₂ then y₂ - y₁ else y₂ + n - y₁) = n - s)
    (hs : (if y₁ ≤ z then z - y₁ else z + n - y₁) = s) :
    z = y₂ := by
  split_ifs at hd hs <;> omega

private theorem mod_sub_step_to_add {y z s n : ℕ} (hy : y < n) (hz : z < n)
    (hs : s ≤ n - 1) (h : (z + n - y) % n = s) : z = (y + s) % n := by
  rw [mod_add_sub_of_lt hz hy] at h
  rw [mod_add_of_lt hy (by omega)]
  split_ifs at h ⊢ <;> omega

/-- **Herbert Taylor's Doubly-Periodic Impossibility Theorem (1984)**: for every `n ≥ 3`, there
does not exist a doubly periodic Costas array of order `n`. -/
theorem not_isDoublyPeriodicCostas_of_ge_three {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → Fin n) :
    ¬ IsDoublyPeriodicCostas f := by
  intro hdp
  have hf0 : IsCostasPermutation f := by
    have h00 := hdp 0 0
    have heq : toroidalWindow f 0 0 = f := by
      funext u
      apply Fin.ext
      dsimp [toroidalWindow]
      simp [Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt (f u).isLt]
    rwa [heq] at h00
  have hinj : Function.Injective f := hf0.1.1
  let nextIdx : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hnext_ne : ∀ i : Fin n, nextIdx i ≠ i := by
    intro i h
    have hv := congrArg Fin.val h
    dsimp [nextIdx] at hv
    rw [mod_succ_of_lt i.isLt] at hv
    have hi := i.isLt
    split_ifs at hv <;> omega
  let stepVal : Fin n → ℕ := fun i => ((f (nextIdx i)).val + n - (f i).val) % n
  have hstep_pos : ∀ i : Fin n, 1 ≤ stepVal i := by
    intro i
    dsimp [stepVal]
    rw [mod_add_sub_of_lt (f (nextIdx i)).isLt (f i).isLt]
    have hne_val : (f (nextIdx i)).val ≠ (f i).val :=
      fun h => hnext_ne i (hinj (Fin.ext h))
    have hfi := (f i).isLt
    have hfn := (f (nextIdx i)).isLt
    split_ifs <;> omega
  have hstep_lt : ∀ i : Fin n, stepVal i < n := fun _ => Nat.mod_lt _ (by omega)
  let stepMod : Fin n → Fin (n - 1) := fun i =>
    ⟨stepVal i - 1, by have h1 := hstep_pos i; have h2 := hstep_lt i; omega⟩
  have hcard_lt : Fintype.card (Fin (n - 1)) < Fintype.card (Fin n) := by
    simp; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt stepMod hcard_lt with ⟨i₁, i₂, hne, hstep_eq⟩
  let s : ℕ := stepVal i₁
  have hs_lo : 1 ≤ s := hstep_pos i₁
  have hs_hi : s ≤ n - 1 := by have h := hstep_lt i₁; omega
  have hs_i₁ : ((f (nextIdx i₁)).val + n - (f i₁).val) % n = s := rfl
  have hs_i₂ : ((f (nextIdx i₂)).val + n - (f i₂).val) % n = s := by
    have hv := congrArg Fin.val hstep_eq
    dsimp [stepMod] at hv
    have h1 := hstep_pos i₁
    have h2 := hstep_pos i₂
    dsimp [s, stepVal] at h1 h2 hv ⊢
    omega
  let y₁ : ℕ := (f i₁).val
  let y₂ : ℕ := (f i₂).val
  have hy₁_lt : y₁ < n := (f i₁).isLt
  have hy₂_lt : y₂ < n := (f i₂).isLt
  have hy_ne : y₁ ≠ y₂ := fun h => hne (hinj (Fin.ext h))
  have hex_r : ∃ r : ℕ,
      (((y₁ + r) % n + s < n) ↔ ((y₂ + r) % n + s < n)) := by
    by_cases h1 : (y₂ + (n - y₁)) % n + s < n
    · refine ⟨n - y₁, ?_⟩
      have hy1_zero : (y₁ + (n - y₁)) % n = 0 := by
        have heq : y₁ + (n - y₁) = n := by omega
        rw [heq, Nat.mod_self]
      rw [hy1_zero]; omega
    · by_cases h2 : (y₁ + (n - y₂)) % n + s < n
      · refine ⟨n - y₂, ?_⟩
        have hy2_zero : (y₂ + (n - y₂)) % n = 0 := by
          have heq : y₂ + (n - y₂) = n := by omega
          rw [heq, Nat.mod_self]
        rw [hy2_zero]; omega
      · by_cases h3 : ¬ ((y₂ + (n - 1 - y₁)) % n + s < n)
        · refine ⟨n - 1 - y₁, ?_⟩
          have hy1_top : (y₁ + (n - 1 - y₁)) % n = n - 1 := by
            have heq : y₁ + (n - 1 - y₁) = n - 1 := by omega
            rw [heq, Nat.mod_eq_of_lt (by omega)]
          rw [hy1_top]
          constructor
          · intro hlt; omega
          · intro hlt; exact False.elim (h3 hlt)
        · by_cases h4 : ¬ ((y₁ + (n - 1 - y₂)) % n + s < n)
          · refine ⟨n - 1 - y₂, ?_⟩
            have hy2_top : (y₂ + (n - 1 - y₂)) % n = n - 1 := by
              have heq : y₂ + (n - 1 - y₂) = n - 1 := by omega
              rw [heq, Nat.mod_eq_of_lt (by omega)]
            rw [hy2_top]
            constructor
            · intro hlt; exact False.elim (h4 hlt)
            · intro hlt; omega
          · exfalso
            push Not at h3 h4
            have hd12 : (y₂ + (n - y₁)) % n = n - s := by
              by_cases hlt : y₁ < y₂
              · have hm1 : (y₂ + (n - y₁)) % n = y₂ - y₁ := by
                  have heq : y₂ + (n - y₁) = (y₂ - y₁) + n := by omega
                  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have hm2 : (y₂ + (n - 1 - y₁)) % n = y₂ - y₁ - 1 := by
                  have heq : y₂ + (n - 1 - y₁) = (y₂ - y₁ - 1) + n := by omega
                  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega
              · have hrw1 : y₂ + (n - y₁) = y₂ + n - y₁ := by omega
                have hrw2 : y₂ + (n - 1 - y₁) = y₂ + n - y₁ - 1 := by omega
                have hm1 : (y₂ + (n - y₁)) % n = y₂ + n - y₁ := by
                  rw [hrw1]; exact Nat.mod_eq_of_lt (by omega)
                have hm2 : (y₂ + (n - 1 - y₁)) % n = y₂ + n - y₁ - 1 := by
                  rw [hrw2]; exact Nat.mod_eq_of_lt (by omega)
                omega
            have hd21 : (y₁ + (n - y₂)) % n = n - s := by
              by_cases hlt : y₂ < y₁
              · have hm1 : (y₁ + (n - y₂)) % n = y₁ - y₂ := by
                  have heq : y₁ + (n - y₂) = (y₁ - y₂) + n := by omega
                  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have hm2 : (y₁ + (n - 1 - y₂)) % n = y₁ - y₂ - 1 := by
                  have heq : y₁ + (n - 1 - y₂) = (y₁ - y₂ - 1) + n := by omega
                  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega
              · have hrw1 : y₁ + (n - y₂) = y₁ + n - y₂ := by omega
                have hrw2 : y₁ + (n - 1 - y₂) = y₁ + n - y₂ - 1 := by omega
                have hm1 : (y₁ + (n - y₂)) % n = y₁ + n - y₂ := by
                  rw [hrw1]; exact Nat.mod_eq_of_lt (by omega)
                have hm2 : (y₁ + (n - 1 - y₂)) % n = y₁ + n - y₂ - 1 := by
                  rw [hrw2]; exact Nat.mod_eq_of_lt (by omega)
                omega
            have hsum_n : (y₂ + (n - y₁)) % n + (y₁ + (n - y₂)) % n = n := by
              by_cases hlt : y₁ < y₂
              · have hm1 : (y₂ + (n - y₁)) % n = y₂ - y₁ := by
                  have heq : y₂ + (n - y₁) = (y₂ - y₁) + n := by omega
                  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have hm2 : (y₁ + (n - y₂)) % n = y₁ + n - y₂ := by
                  have hrw : y₁ + (n - y₂) = y₁ + n - y₂ := by omega
                  rw [hrw]; exact Nat.mod_eq_of_lt (by omega)
                omega
              · have hm1 : (y₂ + (n - y₁)) % n = y₂ + n - y₁ := by
                  have hrw : y₂ + (n - y₁) = y₂ + n - y₁ := by omega
                  rw [hrw]; exact Nat.mod_eq_of_lt (by omega)
                have hm2 : (y₁ + (n - y₂)) % n = y₁ - y₂ := by
                  have heq : y₁ + (n - y₂) = (y₁ - y₂) + n := by omega
                  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega
            have hn_two_s : n = 2 * s := by omega
            have hfn1_lt := (f (nextIdx i₁)).isLt
            have hfn2_lt := (f (nextIdx i₂)).isLt
            have hrw1 : y₂ + (n - y₁) = y₂ + n - y₁ := by omega
            have hrw2 : y₁ + (n - y₂) = y₁ + n - y₂ := by omega
            rw [hrw1, mod_add_sub_of_lt hy₂_lt hy₁_lt] at hd12
            rw [hrw2, mod_add_sub_of_lt hy₁_lt hy₂_lt] at hd21
            have hs1_exp := hs_i₁
            have hs2_exp := hs_i₂
            rw [mod_add_sub_of_lt hfn1_lt hy₁_lt] at hs1_exp
            rw [mod_add_sub_of_lt hfn2_lt hy₂_lt] at hs2_exp
            have hfn1_eq_y2 : (f (nextIdx i₁)).val = y₂ :=
              mod_sub_eq_n_sub_imp hy₁_lt hy₂_lt hfn1_lt hn_two_s hd12 hs1_exp
            have hfn2_eq_y1 : (f (nextIdx i₂)).val = y₁ :=
              mod_sub_eq_n_sub_imp hy₂_lt hy₁_lt hfn2_lt hn_two_s hd21 hs2_exp
            have hi2_eq_next1 : nextIdx i₁ = i₂ := hinj (Fin.ext hfn1_eq_y2)
            have hi1_eq_next2 : nextIdx i₂ = i₁ := hinj (Fin.ext hfn2_eq_y1)
            have hv1 : (i₁.val + 1) % n = i₂.val := congrArg Fin.val hi2_eq_next1
            have hv2 : (i₂.val + 1) % n = i₁.val := congrArg Fin.val hi1_eq_next2
            have hi1_lt := i₁.isLt
            have hi2_lt := i₂.isLt
            rw [mod_succ_of_lt hi1_lt] at hv1
            rw [mod_succ_of_lt hi2_lt] at hv2
            split_ifs at hv1 hv2 <;> omega
  rcases hex_r with ⟨r, hr_wrap⟩
  have hex_c : ∃ c : ℕ, (n - 1 + c) % n ≠ i₁.val ∧ (n - 1 + c) % n ≠ i₂.val := by
    have hc0 : (n - 1 + 0) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    have hc1 : (n - 1 + 1) % n = 0 := by
      have heq : n - 1 + 1 = n := by omega
      rw [heq, Nat.mod_self]
    have hc2 : (n - 1 + 2) % n = 1 := by
      have heq : n - 1 + 2 = 1 + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases h_try0 : n - 1 ≠ i₁.val ∧ n - 1 ≠ i₂.val
    · exact ⟨0, by rw [hc0]; exact h_try0⟩
    · by_cases h_try1 : 0 ≠ i₁.val ∧ 0 ≠ i₂.val
      · exact ⟨1, by rw [hc1]; exact h_try1⟩
      · refine ⟨2, ?_⟩
        rw [hc2]
        omega
  rcases hex_c with ⟨c, hc1, hc2⟩
  let u₁ : ℕ := (i₁.val + n - c % n) % n
  let u₂ : ℕ := (i₂.val + n - c % n) % n
  have hu₁_rec : (u₁ + c) % n = i₁.val :=
    mod_sub_add_cancel i₁.isLt (by omega)
  have hu₂_rec : (u₂ + c) % n = i₂.val :=
    mod_sub_add_cancel i₂.isLt (by omega)
  have hu₁_lt_pred : u₁ + 1 < n :=
    mod_add_pred_lt (Nat.mod_lt _ (by omega)) hu₁_rec hc1
  have hu₂_lt_pred : u₂ + 1 < n :=
    mod_add_pred_lt (Nat.mod_lt _ (by omega)) hu₂_rec hc2
  have hu₁_next_rec : (u₁ + 1 + c) % n = (nextIdx i₁).val := by
    dsimp [nextIdx]
    have hcomm : u₁ + 1 + c = (u₁ + c) + 1 := by omega
    rw [hcomm, ← Nat.mod_add_mod, hu₁_rec]
  have hu₂_next_rec : (u₂ + 1 + c) % n = (nextIdx i₂).val := by
    dsimp [nextIdx]
    have hcomm : u₂ + 1 + c = (u₂ + c) + 1 := by omega
    rw [hcomm, ← Nat.mod_add_mod, hu₂_rec]
  let w := toroidalWindow f c r
  have hw_u₁ : (w ⟨u₁, by omega⟩).val = (y₁ + r) % n := by
    dsimp [w, toroidalWindow, y₁]
    have hidx : (⟨(u₁ + c) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i₁ := Fin.ext hu₁_rec
    rw [hidx]
  have hw_u₂ : (w ⟨u₂, by omega⟩).val = (y₂ + r) % n := by
    dsimp [w, toroidalWindow, y₂]
    have hidx : (⟨(u₂ + c) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i₂ := Fin.ext hu₂_rec
    rw [hidx]
  have hw_u₁_next : (w ⟨u₁ + 1, hu₁_lt_pred⟩).val = ((y₁ + r) % n + s) % n := by
    dsimp [w, toroidalWindow, y₁]
    have hidx : (⟨(u₁ + 1 + c) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = nextIdx i₁ :=
      Fin.ext hu₁_next_rec
    rw [hidx]
    have hfn1_mod : (f (nextIdx i₁)).val = (y₁ + s) % n :=
      mod_sub_step_to_add hy₁_lt (f (nextIdx i₁)).isLt hs_hi hs_i₁
    rw [hfn1_mod, Nat.mod_add_mod, Nat.mod_add_mod]
    have hcomm : y₁ + s + r = y₁ + r + s := by omega
    rw [hcomm]
  have hw_u₂_next : (w ⟨u₂ + 1, hu₂_lt_pred⟩).val = ((y₂ + r) % n + s) % n := by
    dsimp [w, toroidalWindow, y₂]
    have hidx : (⟨(u₂ + 1 + c) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = nextIdx i₂ :=
      Fin.ext hu₂_next_rec
    rw [hidx]
    have hfn2_mod : (f (nextIdx i₂)).val = (y₂ + s) % n :=
      mod_sub_step_to_add hy₂_lt (f (nextIdx i₂)).isLt hs_hi hs_i₂
    rw [hfn2_mod, Nat.mod_add_mod, Nat.mod_add_mod]
    have hcomm : y₂ + s + r = y₂ + r + s := by omega
    rw [hcomm]
  have hdiff_eq :
      (w ⟨u₁ + 1, hu₁_lt_pred⟩ : ℤ) - (w ⟨u₁, by omega⟩ : ℤ) =
        (w ⟨u₂ + 1, hu₂_lt_pred⟩ : ℤ) - (w ⟨u₂, by omega⟩ : ℤ) := by
    show ((w ⟨u₁ + 1, hu₁_lt_pred⟩).val : ℤ) - ((w ⟨u₁, by omega⟩).val : ℤ) =
      ((w ⟨u₂ + 1, hu₂_lt_pred⟩).val : ℤ) - ((w ⟨u₂, by omega⟩).val : ℤ)
    rw [hw_u₁_next, hw_u₁, hw_u₂_next, hw_u₂]
    exact diff_wrap_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hs_hi hr_wrap
  have hu_eq : u₁ = u₂ :=
    (hdp c r).2 u₁ u₂ 1 hu₁_lt_pred hu₂_lt_pred (by omega) hdiff_eq
  have hi_val_eq : i₁.val = i₂.val := by
    rw [← hu₁_rec, ← hu₂_rec, hu_eq]
  exact hne (Fin.ext hi_val_eq)

/-! ## Section C: Characteristic-Two Frobenius Corner-Extension Barrier (`G_1(2^m)`, `G_0(2^m)`) -/

private theorem golomb_exp_unique {K : Type*} [Field K] {M : ℕ} {a : K}
    (ha0 : a ≠ 0) (ha_ord : ∀ d : ℕ, 0 < d → d ≤ M → a ^ d ≠ 1)
    {u v : ℕ} (hu : u < M) (hv : v < M) (heq : a ^ (u + 1) = a ^ (v + 1)) :
    u = v := by
  rcases le_total u v with huv | hvu
  · by_contra hne
    have hd_pos : 0 < v - u := Nat.sub_pos_of_lt (lt_of_le_of_ne huv hne)
    have hd_le : v - u ≤ M := by omega
    have hpow1 : a ^ (v - u) = 1 := by
      have hmul : a ^ (u + 1) * a ^ (v - u) = a ^ (u + 1) * 1 := by
        rw [← pow_add, mul_one]
        have hexp : u + 1 + (v - u) = v + 1 := by omega
        rw [hexp, heq.symm]
      exact mul_left_cancel₀ (pow_ne_zero _ ha0) hmul
    exact ha_ord (v - u) hd_pos hd_le hpow1
  · by_contra hne
    have hd_pos : 0 < u - v := Nat.sub_pos_of_lt (lt_of_le_of_ne hvu (Ne.symm hne))
    have hd_le : u - v ≤ M := by omega
    have hpow1 : a ^ (u - v) = 1 := by
      have hmul : a ^ (v + 1) * a ^ (u - v) = a ^ (v + 1) * 1 := by
        rw [← pow_add, mul_one]
        have hexp : v + 1 + (u - v) = u + 1 := by omega
        rw [hexp, heq]
      exact mul_left_cancel₀ (pow_ne_zero _ ha0) hmul
    exact ha_ord (u - v) hd_pos hd_le hpow1

private theorem charTwo_add_sq {K : Type*} [Field K] (hchar : (2 : K) = 0) (x y : K) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc
    (x + y) ^ 2 = x ^ 2 + y ^ 2 + (2 : K) * (x * y) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [hchar]; ring

private theorem card_lowHalf_fin (H : ℕ) :
    (Finset.univ.filter (fun x : Fin (2 * H) => x.val < H)).card = H := by
  let emb : Fin H → Fin (2 * H) := fun t => ⟨t.val, by have _ := t.isLt; omega⟩
  have hemb_inj : Function.Injective emb := fun a b h =>
    Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have himg : Finset.univ.image emb =
      Finset.univ.filter (fun x : Fin (2 * H) => x.val < H) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨t, rfl⟩; exact t.isLt
    · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]

private theorem card_highHalf_fin (H : ℕ) :
    (Finset.univ.filter (fun x : Fin (2 * H) => H ≤ x.val)).card = H := by
  let emb : Fin H → Fin (2 * H) := fun t => ⟨H + t.val, by have _ := t.isLt; omega⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h
    have hv := congrArg Fin.val h
    dsimp [emb] at hv
    exact Fin.ext (by omega)
  have himg : Finset.univ.image emb =
      Finset.univ.filter (fun x : Fin (2 * H) => H ≤ x.val) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨t, rfl⟩; dsimp [emb]; omega
    · intro hx
      have hxlt := x.isLt
      exact ⟨⟨x.val - H, by omega⟩, Fin.ext (by dsimp [emb]; omega)⟩
  rw [← himg, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]

/-- **Characteristic-Two Frobenius Four-Quadrant Theorem**: for every field `K` with `(2 : K) = 0`,
every `H ≥ 2`, and every Golomb `G_2` relation `a^(g(i)+1) + b^(i+1) = 1` of order `2 * H`
with `a^(2*H + 1) = b^(2*H + 1) = 1`, all four quadrants of `g` are non-empty and realize their
Frobenius-doubled companions inside `g`. -/
theorem golomb_charTwo_all_four_quadrants_nonempty {K : Type*} [Field K]
    (hchar : (2 : K) = 0) {H : ℕ} (hH : 2 ≤ H)
    {g : Fin (2 * H) → Fin (2 * H)} {a b : K}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha_cyc : a ^ (2 * H + 1) = 1) (hb_cyc : b ^ (2 * H + 1) = 1)
    (ha_ord : ∀ d : ℕ, 0 < d → d ≤ 2 * H → a ^ d ≠ 1)
    (hb_ord : ∀ d : ℕ, 0 < d → d ≤ 2 * H → b ^ d ≠ 1)
    (hrel : ∀ i : Fin (2 * H), a ^ ((g i).val + 1) + b ^ (i.val + 1) = 1) :
    (∃ (i : Fin (2 * H)) (_ : i.val < H), (g i).val < H ∧
      (g ⟨2 * i.val + 1, by omega⟩).val = 2 * (g i).val + 1) ∧
    (∃ (i : Fin (2 * H)) (_ : i.val < H), H ≤ (g i).val ∧
      (g ⟨2 * i.val + 1, by omega⟩).val = 2 * (g i).val - 2 * H) ∧
    (∃ i : Fin (2 * H), H ≤ i.val ∧ (g i).val < H ∧
      (g ⟨2 * i.val - 2 * H, two_mul_sub_two_mul_lt i.isLt⟩).val = 2 * (g i).val + 1) ∧
    (∃ i : Fin (2 * H), H ≤ i.val ∧ H ≤ (g i).val ∧
      (g ⟨2 * i.val - 2 * H, two_mul_sub_two_mul_lt i.isLt⟩).val = 2 * (g i).val - 2 * H) := by
  have hg_costas : IsCostasPermutation g :=
    isCostasPermutation_of_golombRelation ha0 hb0 ha_ord hb_ord hrel
  have hg_inj : Function.Injective g := hg_costas.1.1
  have hsq : ∀ i : Fin (2 * H), a ^ (2 * ((g i).val + 1)) + b ^ (2 * (i.val + 1)) = 1 := by
    intro i
    have h1 := congrArg (fun z : K => z ^ 2) (hrel i)
    rw [charTwo_add_sq hchar, one_pow, ← pow_mul, ← pow_mul] at h1
    have ha_comm : ((g i).val + 1) * 2 = 2 * ((g i).val + 1) := by ring
    have hb_comm : (i.val + 1) * 2 = 2 * (i.val + 1) := by ring
    rwa [ha_comm, hb_comm] at h1
  have h_ll : ∀ i : Fin (2 * H), (hi : i.val < H) → (hgi : (g i).val < H) →
      (g ⟨2 * i.val + 1, by omega⟩).val = 2 * (g i).val + 1 := by
    intro i hi hgi
    have hs := hsq i
    have hr := hrel ⟨2 * i.val + 1, by omega⟩
    dsimp at hr
    have hexp_b : 2 * (i.val + 1) = (2 * i.val + 1) + 1 := by omega
    have hexp_a : 2 * ((g i).val + 1) = (2 * (g i).val + 1) + 1 := by omega
    rw [hexp_b, hexp_a] at hs
    have ha_eq : a ^ ((2 * (g i).val + 1) + 1) =
        a ^ ((g ⟨2 * i.val + 1, by omega⟩).val + 1) := by
      linear_combination hs - hr
    exact (golomb_exp_unique ha0 ha_ord (by omega) (g ⟨2 * i.val + 1, by omega⟩).isLt ha_eq).symm
  have h_lh : ∀ i : Fin (2 * H), (hi : i.val < H) → (hgi : H ≤ (g i).val) →
      (g ⟨2 * i.val + 1, by omega⟩).val = 2 * (g i).val - 2 * H := by
    intro i hi hgi
    have hs := hsq i
    have hr := hrel ⟨2 * i.val + 1, by omega⟩
    dsimp at hr
    have hgi_lt := (g i).isLt
    have hexp_b : 2 * (i.val + 1) = (2 * i.val + 1) + 1 := by omega
    have hexp_a : 2 * ((g i).val + 1) = (2 * H + 1) + ((2 * (g i).val - 2 * H) + 1) := by omega
    rw [hexp_b, hexp_a, pow_add, ha_cyc, one_mul] at hs
    have ha_eq : a ^ ((2 * (g i).val - 2 * H) + 1) =
        a ^ ((g ⟨2 * i.val + 1, by omega⟩).val + 1) := by
      linear_combination hs - hr
    exact (golomb_exp_unique ha0 ha_ord (by omega) (g ⟨2 * i.val + 1, by omega⟩).isLt ha_eq).symm
  have h_rl : ∀ i : Fin (2 * H), (hi : H ≤ i.val) → (hgi : (g i).val < H) →
      (g ⟨2 * i.val - 2 * H, by omega⟩).val = 2 * (g i).val + 1 := by
    intro i hi hgi
    have hs := hsq i
    have hi_lt := i.isLt
    have hr := hrel ⟨2 * i.val - 2 * H, by omega⟩
    dsimp at hr
    have hexp_b : 2 * (i.val + 1) = (2 * H + 1) + ((2 * i.val - 2 * H) + 1) := by omega
    have hexp_a : 2 * ((g i).val + 1) = (2 * (g i).val + 1) + 1 := by omega
    rw [hexp_b, pow_add, hb_cyc, one_mul, hexp_a] at hs
    have ha_eq : a ^ ((2 * (g i).val + 1) + 1) =
        a ^ ((g ⟨2 * i.val - 2 * H, by omega⟩).val + 1) := by
      linear_combination hs - hr
    exact (golomb_exp_unique ha0 ha_ord (by omega)
      (g ⟨2 * i.val - 2 * H, by omega⟩).isLt ha_eq).symm
  have h_rh : ∀ i : Fin (2 * H), (hi : H ≤ i.val) → (hgi : H ≤ (g i).val) →
      (g ⟨2 * i.val - 2 * H, by omega⟩).val = 2 * (g i).val - 2 * H := by
    intro i hi hgi
    have hs := hsq i
    have hi_lt := i.isLt
    have hgi_lt := (g i).isLt
    have hr := hrel ⟨2 * i.val - 2 * H, by omega⟩
    dsimp at hr
    have hexp_b : 2 * (i.val + 1) = (2 * H + 1) + ((2 * i.val - 2 * H) + 1) := by omega
    have hexp_a : 2 * ((g i).val + 1) = (2 * H + 1) + ((2 * (g i).val - 2 * H) + 1) := by omega
    rw [hexp_b, pow_add, hb_cyc, one_mul, hexp_a, pow_add, ha_cyc, one_mul] at hs
    have ha_eq : a ^ ((2 * (g i).val - 2 * H) + 1) =
        a ^ ((g ⟨2 * i.val - 2 * H, by omega⟩).val + 1) := by
      linear_combination hs - hr
    exact (golomb_exp_unique ha0 ha_ord (by omega)
      (g ⟨2 * i.val - 2 * H, by omega⟩).isLt ha_eq).symm
  let lowSet : Finset (Fin (2 * H)) := Finset.univ.filter (fun x => x.val < H)
  let highSet : Finset (Fin (2 * H)) := Finset.univ.filter (fun x => H ≤ x.val)
  have hnot_all_left_low : ¬ (∀ i : Fin (2 * H), i.val < H → (g i).val < H) := by
    intro hall_ll
    have himg_sub : lowSet.image g ⊆ lowSet := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_ll i (Finset.mem_filter.mp hi).2⟩
    have himg_eq : lowSet.image g = lowSet :=
      Finset.eq_of_subset_of_card_le himg_sub
        (by rw [Finset.card_image_of_injective _ hg_inj])
    have hall_rh : ∀ i : Fin (2 * H), H ≤ i.val → H ≤ (g i).val := by
      intro i hi
      by_contra hlt
      push Not at hlt
      have hmem : g i ∈ lowSet.image g := by
        rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hgj⟩
      have hij : j = i := hg_inj hgj
      subst hij
      have hj_lt : j.val < H := (Finset.mem_filter.mp hj).2
      omega
    have hpar : ∀ t : Fin (2 * H), (g t).val % 2 = (t.val + 0) % 2 := by
      intro t
      have ht_lt := t.isLt
      by_cases hodd : t.val % 2 = 1
      · let i : Fin (2 * H) := ⟨t.val / 2, by omega⟩
        have hi : i.val < H := by dsimp [i]; omega
        have ht_eq : t = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [ht_eq, h_ll i hi (hall_ll i hi)]
        dsimp [i]; omega
      · let i : Fin (2 * H) := ⟨H + t.val / 2, by omega⟩
        have hi : H ≤ i.val := by dsimp [i]; omega
        have ht_eq : t = ⟨2 * i.val - 2 * H, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        have hgi := hall_rh i hi
        have hgi_lt := (g i).isLt
        rw [ht_eq, h_rh i hi hgi]
        dsimp [i]; omega
    exact no_parityInterlaced_costasPermutation (by omega : 3 ≤ 2 * H) g 0 hpar hg_costas
  have hnot_all_left_high : ¬ (∀ i : Fin (2 * H), i.val < H → H ≤ (g i).val) := by
    intro hall_lh
    have himg_sub : lowSet.image g ⊆ highSet := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_lh i (Finset.mem_filter.mp hi).2⟩
    have himg_eq : lowSet.image g = highSet :=
      Finset.eq_of_subset_of_card_le himg_sub
        (by rw [Finset.card_image_of_injective _ hg_inj,
                card_lowHalf_fin H, card_highHalf_fin H])
    have hall_rl : ∀ i : Fin (2 * H), H ≤ i.val → (g i).val < H := by
      intro i hi
      by_contra hge
      push Not at hge
      have hmem : g i ∈ lowSet.image g := by
        rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hgj⟩
      have hij : j = i := hg_inj hgj
      subst hij
      have hj_lt : j.val < H := (Finset.mem_filter.mp hj).2
      omega
    have hpar : ∀ t : Fin (2 * H), (g t).val % 2 = (t.val + 1) % 2 := by
      intro t
      have ht_lt := t.isLt
      by_cases hodd : t.val % 2 = 1
      · let i : Fin (2 * H) := ⟨t.val / 2, by omega⟩
        have hi : i.val < H := by dsimp [i]; omega
        have ht_eq : t = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        have hgi := hall_lh i hi
        have hgi_lt := (g i).isLt
        rw [ht_eq, h_lh i hi hgi]
        dsimp [i]; omega
      · let i : Fin (2 * H) := ⟨H + t.val / 2, by omega⟩
        have hi : H ≤ i.val := by dsimp [i]; omega
        have ht_eq : t = ⟨2 * i.val - 2 * H, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [ht_eq, h_rl i hi (hall_rl i hi)]
        dsimp [i]; omega
    exact no_parityInterlaced_costasPermutation (by omega : 3 ≤ 2 * H) g 1 hpar hg_costas
  have hnot_all_right_high : ¬ (∀ i : Fin (2 * H), H ≤ i.val → H ≤ (g i).val) := by
    intro hall_rh
    have himg_sub : highSet.image g ⊆ highSet := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_rh i (Finset.mem_filter.mp hi).2⟩
    have himg_eq : highSet.image g = highSet :=
      Finset.eq_of_subset_of_card_le himg_sub
        (by rw [Finset.card_image_of_injective _ hg_inj])
    apply hnot_all_left_low
    intro i hi
    by_contra hge
    push Not at hge
    have hmem : g i ∈ highSet.image g := by
      rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hgj⟩
    have hij : j = i := hg_inj hgj
    subst hij
    have hj_ge : H ≤ j.val := (Finset.mem_filter.mp hj).2
    omega
  have hnot_all_right_low : ¬ (∀ i : Fin (2 * H), H ≤ i.val → (g i).val < H) := by
    intro hall_rl
    have himg_sub : highSet.image g ⊆ lowSet := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_rl i (Finset.mem_filter.mp hi).2⟩
    have himg_eq : highSet.image g = lowSet :=
      Finset.eq_of_subset_of_card_le himg_sub
        (by rw [Finset.card_image_of_injective _ hg_inj,
                card_highHalf_fin H, card_lowHalf_fin H])
    apply hnot_all_left_high
    intro i hi
    by_contra hlt
    push Not at hlt
    have hmem : g i ∈ highSet.image g := by
      rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hgj⟩
    have hij : j = i := hg_inj hgj
    subst hij
    have hj_ge : H ≤ j.val := (Finset.mem_filter.mp hj).2
    omega
  push Not at hnot_all_left_low hnot_all_left_high hnot_all_right_high hnot_all_right_low
  rcases hnot_all_left_high with ⟨i₁, hi₁, hgi₁⟩
  rcases hnot_all_left_low with ⟨i₂, hi₂, hgi₂⟩
  rcases hnot_all_right_high with ⟨i₃, hi₃, hgi₃⟩
  rcases hnot_all_right_low with ⟨i₄, hi₄, hgi₄⟩
  exact ⟨⟨i₁, hi₁, hgi₁, h_ll i₁ hi₁ hgi₁⟩,
         ⟨i₂, hi₂, hgi₂, h_lh i₂ hi₂ hgi₂⟩,
         ⟨i₃, hi₃, hgi₃, h_rl i₃ hi₃ hgi₃⟩,
         ⟨i₄, hi₄, hgi₄, h_rh i₄ hi₄ hgi₄⟩⟩

/-- The four `G_1` single-corner extensions of `g : Fin M → Fin M` to order `M + 1`:
top-left `(0, 0)`, bottom-left `(0, M)`, top-right `(M, 0)`, and bottom-right `(M, M)`. -/
def IsSingleCornerExtension {M : ℕ} (g : Fin M → Fin M)
    (F : Fin (M + 1) → Fin (M + 1)) : Prop :=
  ((F ⟨0, by omega⟩).val = 0 ∧
      ∀ i : Fin M, (F ⟨i.val + 1, by omega⟩).val = (g i).val + 1) ∨
  ((F ⟨0, by omega⟩).val = M ∧
      ∀ i : Fin M, (F ⟨i.val + 1, by omega⟩).val = (g i).val) ∨
  ((F ⟨M, by omega⟩).val = 0 ∧
      ∀ i : Fin M, (F ⟨i.val, by omega⟩).val = (g i).val + 1) ∨
  ((F ⟨M, by omega⟩).val = M ∧
      ∀ i : Fin M, (F ⟨i.val, by omega⟩).val = (g i).val)

/-- The two `G_0` opposite-corner extensions of `g : Fin M → Fin M` to order `M + 2`:
main-diagonal corners `(0, 0)` and `(M + 1, M + 1)`, or anti-diagonal corners `(0, M + 1)` and
`(M + 1, 0)`. -/
def IsDoubleCornerExtension {M : ℕ} (g : Fin M → Fin M)
    (F : Fin (M + 2) → Fin (M + 2)) : Prop :=
  ((F ⟨0, by omega⟩).val = 0 ∧ (F ⟨M + 1, by omega⟩).val = M + 1 ∧
      ∀ i : Fin M, (F ⟨i.val + 1, by omega⟩).val = (g i).val + 1) ∨
  ((F ⟨0, by omega⟩).val = M + 1 ∧ (F ⟨M + 1, by omega⟩).val = 0 ∧
      ∀ i : Fin M, (F ⟨i.val + 1, by omega⟩).val = (g i).val + 1)

/-- **Characteristic-Two Single-Corner (`G_1`) Impossibility Theorem**: for any field `K` of
characteristic `2`, any `H ≥ 2`, and any Golomb `G_2` array `g` of order `2 * H`, none of the four
single-corner extensions of `g` to order `2 * H + 1` is a Costas permutation. -/
theorem no_charTwo_golomb_singleCorner_costas {K : Type*} [Field K]
    (hchar : (2 : K) = 0) {H : ℕ} (hH : 2 ≤ H)
    {g : Fin (2 * H) → Fin (2 * H)} {a b : K}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha_cyc : a ^ (2 * H + 1) = 1) (hb_cyc : b ^ (2 * H + 1) = 1)
    (ha_ord : ∀ d : ℕ, 0 < d → d ≤ 2 * H → a ^ d ≠ 1)
    (hb_ord : ∀ d : ℕ, 0 < d → d ≤ 2 * H → b ^ d ≠ 1)
    (hrel : ∀ i : Fin (2 * H), a ^ ((g i).val + 1) + b ^ (i.val + 1) = 1)
    {F : Fin (2 * H + 1) → Fin (2 * H + 1)}
    (hext : IsSingleCornerExtension g F) :
    ¬ IsCostasPermutation F := by
  rcases golomb_charTwo_all_four_quadrants_nonempty hchar hH ha0 hb0 ha_cyc hb_cyc
      ha_ord hb_ord hrel with
    ⟨⟨i₁, hi₁, _, h2i₁⟩, ⟨i₂, hi₂, hgi₂, h2i₂⟩,
     ⟨i₃, hi₃, _, h2i₃⟩, ⟨i₄, hi₄, hgi₄, h2i₄⟩⟩
  rintro ⟨_, hdiff⟩
  rcases hext with ⟨hF0, hFi⟩ | ⟨hF0, hFi⟩ | ⟨hFM, hFi⟩ | ⟨hFM, hFi⟩
  · let k : ℕ := i₁.val + 1
    have h0k : 0 + k < 2 * H + 1 := by dsimp [k]; omega
    have hkk : k + k < 2 * H + 1 := by dsimp [k]; omega
    have hBk : (F ⟨k, by dsimp [k]; omega⟩).val = (g i₁).val + 1 := hFi i₁
    have hB0 : (F ⟨0 + k, h0k⟩).val = (g i₁).val + 1 := by
      have hidx : (⟨0 + k, h0k⟩ : Fin (2 * H + 1)) = ⟨k, by dsimp [k]; omega⟩ :=
        Fin.ext (Nat.zero_add k)
      rw [hidx, hBk]
    have hC : (F ⟨k + k, hkk⟩).val = 2 * (g i₁).val + 2 := by
      have hidx : (⟨k + k, hkk⟩ : Fin (2 * H + 1)) = ⟨(2 * i₁.val + 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp [k]; omega)
      rw [hidx, hFi ⟨2 * i₁.val + 1, by omega⟩, h2i₁]
    have heq_diff :
        (F ⟨0 + k, h0k⟩ : ℤ) - (F ⟨0, by omega⟩ : ℤ) =
          (F ⟨k + k, hkk⟩ : ℤ) - (F ⟨k, by dsimp [k]; omega⟩ : ℤ) := by
      show ((F ⟨0 + k, h0k⟩).val : ℤ) - ((F ⟨0, by omega⟩).val : ℤ) =
        ((F ⟨k + k, hkk⟩).val : ℤ) - ((F ⟨k, by dsimp [k]; omega⟩).val : ℤ)
      rw [hB0, hF0, hC, hBk]; omega
    have h0_eq_k : 0 = k := hdiff 0 k k h0k hkk (by dsimp [k]; omega) heq_diff
    dsimp [k] at h0_eq_k; omega
  · let k : ℕ := i₂.val + 1
    have h0k : 0 + k < 2 * H + 1 := by dsimp [k]; omega
    have hkk : k + k < 2 * H + 1 := by dsimp [k]; omega
    have hBk : (F ⟨k, by dsimp [k]; omega⟩).val = (g i₂).val := hFi i₂
    have hB0 : (F ⟨0 + k, h0k⟩).val = (g i₂).val := by
      have hidx : (⟨0 + k, h0k⟩ : Fin (2 * H + 1)) = ⟨k, by dsimp [k]; omega⟩ :=
        Fin.ext (Nat.zero_add k)
      rw [hidx, hBk]
    have hC : (F ⟨k + k, hkk⟩).val = 2 * (g i₂).val - 2 * H := by
      have hidx : (⟨k + k, hkk⟩ : Fin (2 * H + 1)) = ⟨(2 * i₂.val + 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp [k]; omega)
      rw [hidx, hFi ⟨2 * i₂.val + 1, by omega⟩, h2i₂]
    have heq_diff :
        (F ⟨0 + k, h0k⟩ : ℤ) - (F ⟨0, by omega⟩ : ℤ) =
          (F ⟨k + k, hkk⟩ : ℤ) - (F ⟨k, by dsimp [k]; omega⟩ : ℤ) := by
      show ((F ⟨0 + k, h0k⟩).val : ℤ) - ((F ⟨0, by omega⟩).val : ℤ) =
        ((F ⟨k + k, hkk⟩).val : ℤ) - ((F ⟨k, by dsimp [k]; omega⟩).val : ℤ)
      rw [hB0, hF0, hC, hBk]; omega
    have h0_eq_k : 0 = k := hdiff 0 k k h0k hkk (by dsimp [k]; omega) heq_diff
    dsimp [k] at h0_eq_k; omega
  · have hi₃_lt := i₃.isLt
    let u : ℕ := 2 * i₃.val - 2 * H
    let k : ℕ := 2 * H - i₃.val
    have huk : u + k < 2 * H + 1 := by dsimp [u, k]; omega
    have hik : i₃.val + k < 2 * H + 1 := by dsimp [k]; omega
    have hA : (F ⟨u, by dsimp [u]; omega⟩).val = 2 * (g i₃).val + 2 := by
      rw [hFi ⟨u, by dsimp [u]; omega⟩]; dsimp [u]; rw [h2i₃]
    have hB1 : (F ⟨u + k, huk⟩).val = (g i₃).val + 1 := by
      have hidx : (⟨u + k, huk⟩ : Fin (2 * H + 1)) = ⟨i₃.val, by omega⟩ :=
        Fin.ext (by dsimp [u, k]; omega)
      rw [hidx, hFi i₃]
    have hB2 : (F ⟨i₃.val, by omega⟩).val = (g i₃).val + 1 := hFi i₃
    have hC : (F ⟨i₃.val + k, hik⟩).val = 0 := by
      have hidx : (⟨i₃.val + k, hik⟩ : Fin (2 * H + 1)) = ⟨2 * H, by omega⟩ :=
        Fin.ext (by dsimp [k]; omega)
      rw [hidx, hFM]
    have heq_diff :
        (F ⟨u + k, huk⟩ : ℤ) - (F ⟨u, by dsimp [u]; omega⟩ : ℤ) =
          (F ⟨i₃.val + k, hik⟩ : ℤ) - (F ⟨i₃.val, by omega⟩ : ℤ) := by
      show ((F ⟨u + k, huk⟩).val : ℤ) - ((F ⟨u, by dsimp [u]; omega⟩).val : ℤ) =
        ((F ⟨i₃.val + k, hik⟩).val : ℤ) - ((F ⟨i₃.val, by omega⟩).val : ℤ)
      rw [hB1, hA, hC, hB2]; omega
    have hu_eq : u = i₃.val := hdiff u i₃.val k huk hik (by dsimp [k]; omega) heq_diff
    dsimp [u] at hu_eq; omega
  · have hi₄_lt := i₄.isLt
    let u : ℕ := 2 * i₄.val - 2 * H
    let k : ℕ := 2 * H - i₄.val
    have huk : u + k < 2 * H + 1 := by dsimp [u, k]; omega
    have hik : i₄.val + k < 2 * H + 1 := by dsimp [k]; omega
    have hA : (F ⟨u, by dsimp [u]; omega⟩).val = 2 * (g i₄).val - 2 * H := by
      rw [hFi ⟨u, by dsimp [u]; omega⟩]; dsimp [u]; rw [h2i₄]
    have hB1 : (F ⟨u + k, huk⟩).val = (g i₄).val := by
      have hidx : (⟨u + k, huk⟩ : Fin (2 * H + 1)) = ⟨i₄.val, by omega⟩ :=
        Fin.ext (by dsimp [u, k]; omega)
      rw [hidx, hFi i₄]
    have hB2 : (F ⟨i₄.val, by omega⟩).val = (g i₄).val := hFi i₄
    have hC : (F ⟨i₄.val + k, hik⟩).val = 2 * H := by
      have hidx : (⟨i₄.val + k, hik⟩ : Fin (2 * H + 1)) = ⟨2 * H, by omega⟩ :=
        Fin.ext (by dsimp [k]; omega)
      rw [hidx, hFM]
    have heq_diff :
        (F ⟨u + k, huk⟩ : ℤ) - (F ⟨u, by dsimp [u]; omega⟩ : ℤ) =
          (F ⟨i₄.val + k, hik⟩ : ℤ) - (F ⟨i₄.val, by omega⟩ : ℤ) := by
      show ((F ⟨u + k, huk⟩).val : ℤ) - ((F ⟨u, by dsimp [u]; omega⟩).val : ℤ) =
        ((F ⟨i₄.val + k, hik⟩).val : ℤ) - ((F ⟨i₄.val, by omega⟩).val : ℤ)
      rw [hB1, hA, hC, hB2]; omega
    have hu_eq : u = i₄.val := hdiff u i₄.val k huk hik (by dsimp [k]; omega) heq_diff
    dsimp [u] at hu_eq; omega

/-- **Characteristic-Two Double-Corner (`G_0`) Impossibility Theorem**: for any field `K` of
characteristic `2`, any `H ≥ 2`, and any Golomb `G_2` array `g` of order `2 * H`, neither
opposite-corner extension of `g` to order `2 * H + 2` (in particular **`2^5 = 32`** for `H = 15`)
is a Costas permutation. -/
theorem no_charTwo_golomb_doubleCorner_costas {K : Type*} [Field K]
    (hchar : (2 : K) = 0) {H : ℕ} (hH : 2 ≤ H)
    {g : Fin (2 * H) → Fin (2 * H)} {a b : K}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha_cyc : a ^ (2 * H + 1) = 1) (hb_cyc : b ^ (2 * H + 1) = 1)
    (ha_ord : ∀ d : ℕ, 0 < d → d ≤ 2 * H → a ^ d ≠ 1)
    (hb_ord : ∀ d : ℕ, 0 < d → d ≤ 2 * H → b ^ d ≠ 1)
    (hrel : ∀ i : Fin (2 * H), a ^ ((g i).val + 1) + b ^ (i.val + 1) = 1)
    {F : Fin (2 * H + 2) → Fin (2 * H + 2)}
    (hext : IsDoubleCornerExtension g F) :
    ¬ IsCostasPermutation F := by
  rcases golomb_charTwo_all_four_quadrants_nonempty hchar hH ha0 hb0 ha_cyc hb_cyc
      ha_ord hb_ord hrel with
    ⟨⟨i₁, hi₁, _, h2i₁⟩, ⟨i₂, hi₂, hgi₂, h2i₂⟩, _, _⟩
  rintro ⟨_, hdiff⟩
  rcases hext with ⟨hF0, _, hFi⟩ | ⟨hF0, _, hFi⟩
  · let k : ℕ := i₁.val + 1
    have h0k : 0 + k < 2 * H + 2 := by dsimp [k]; omega
    have hkk : k + k < 2 * H + 2 := by dsimp [k]; omega
    have hBk : (F ⟨k, by dsimp [k]; omega⟩).val = (g i₁).val + 1 := hFi i₁
    have hB0 : (F ⟨0 + k, h0k⟩).val = (g i₁).val + 1 := by
      have hidx : (⟨0 + k, h0k⟩ : Fin (2 * H + 2)) = ⟨k, by dsimp [k]; omega⟩ :=
        Fin.ext (Nat.zero_add k)
      rw [hidx, hBk]
    have hC : (F ⟨k + k, hkk⟩).val = 2 * (g i₁).val + 2 := by
      have hidx : (⟨k + k, hkk⟩ : Fin (2 * H + 2)) = ⟨(2 * i₁.val + 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp [k]; omega)
      rw [hidx, hFi ⟨2 * i₁.val + 1, by omega⟩, h2i₁]
    have heq_diff :
        (F ⟨0 + k, h0k⟩ : ℤ) - (F ⟨0, by omega⟩ : ℤ) =
          (F ⟨k + k, hkk⟩ : ℤ) - (F ⟨k, by dsimp [k]; omega⟩ : ℤ) := by
      show ((F ⟨0 + k, h0k⟩).val : ℤ) - ((F ⟨0, by omega⟩).val : ℤ) =
        ((F ⟨k + k, hkk⟩).val : ℤ) - ((F ⟨k, by dsimp [k]; omega⟩).val : ℤ)
      rw [hB0, hF0, hC, hBk]; omega
    have h0_eq_k : 0 = k := hdiff 0 k k h0k hkk (by dsimp [k]; omega) heq_diff
    dsimp [k] at h0_eq_k; omega
  · let k : ℕ := i₂.val + 1
    have h0k : 0 + k < 2 * H + 2 := by dsimp [k]; omega
    have hkk : k + k < 2 * H + 2 := by dsimp [k]; omega
    have hBk : (F ⟨k, by dsimp [k]; omega⟩).val = (g i₂).val + 1 := hFi i₂
    have hB0 : (F ⟨0 + k, h0k⟩).val = (g i₂).val + 1 := by
      have hidx : (⟨0 + k, h0k⟩ : Fin (2 * H + 2)) = ⟨k, by dsimp [k]; omega⟩ :=
        Fin.ext (Nat.zero_add k)
      rw [hidx, hBk]
    have hC : (F ⟨k + k, hkk⟩).val = 2 * (g i₂).val - 2 * H + 1 := by
      have hidx : (⟨k + k, hkk⟩ : Fin (2 * H + 2)) = ⟨(2 * i₂.val + 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp [k]; omega)
      rw [hidx, hFi ⟨2 * i₂.val + 1, by omega⟩, h2i₂]
    have heq_diff :
        (F ⟨0 + k, h0k⟩ : ℤ) - (F ⟨0, by omega⟩ : ℤ) =
          (F ⟨k + k, hkk⟩ : ℤ) - (F ⟨k, by dsimp [k]; omega⟩ : ℤ) := by
      show ((F ⟨0 + k, h0k⟩).val : ℤ) - ((F ⟨0, by omega⟩).val : ℤ) =
        ((F ⟨k + k, hkk⟩).val : ℤ) - ((F ⟨k, by dsimp [k]; omega⟩).val : ℤ)
      rw [hB0, hF0, hC, hBk]; omega
    have h0_eq_k : 0 = k := hdiff 0 k k h0k hkk (by dsimp [k]; omega) heq_diff
    dsimp [k] at h0_eq_k; omega

/-- Helper establishing `(2 : GaloisField 2 r) = 0` via the canonical `ZMod 2`-algebra map. -/
theorem charTwo_galoisFieldTwo (r : ℕ) [NeZero r] : (2 : GaloisField 2 r) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← map_ofNat (algebraMap (ZMod 2) (GaloisField 2 r)) 2]
  have h20 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  rw [h20, map_zero]

/-- Concrete specialization of the `G_0(2^5)` barrier to **`GaloisField 2 5` (order `32`)**:
for any primitive elements `α, β : (GaloisField 2 5)ˣ` of order `31`, no double-corner extension
of the order-`30` Golomb `G_2(32)` array to order `32` is a Costas permutation. -/
theorem no_galoisFieldTwo_five_doubleCorner_order_thirtyTwo
    (α β : (GaloisField 2 5)ˣ)
    (hα : orderOf α = 31) (hβ : orderOf β = 31)
    (g : Fin 30 → Fin 30)
    (hrel : ∀ i : Fin 30,
      (α : GaloisField 2 5) ^ ((g i).val + 1) + (β : GaloisField 2 5) ^ (i.val + 1) = 1)
    (F : Fin 32 → Fin 32)
    (hext : IsDoubleCornerExtension g F) :
    ¬ IsCostasPermutation F := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hchar : (2 : GaloisField 2 5) = 0 := charTwo_galoisFieldTwo 5
  have ha_cyc : (α : GaloisField 2 5) ^ 31 = 1 := by
    have hu : α ^ 31 = 1 := by rw [← hα]; exact pow_orderOf_eq_one α
    rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
  have hb_cyc : (β : GaloisField 2 5) ^ 31 = 1 := by
    have hu : β ^ 31 = 1 := by rw [← hβ]; exact pow_orderOf_eq_one β
    rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
  have ha_ord : ∀ d : ℕ, 0 < d → d ≤ 30 → (α : GaloisField 2 5) ^ d ≠ 1 := by
    intro d hd0 hdle hpow
    have hu : α ^ d = 1 :=
      Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hpow)
    have hdiv : orderOf α ∣ d := orderOf_dvd_iff_pow_eq_one.mpr hu
    rw [hα] at hdiv
    have hle := Nat.le_of_dvd hd0 hdiv
    omega
  have hb_ord : ∀ d : ℕ, 0 < d → d ≤ 30 → (β : GaloisField 2 5) ^ d ≠ 1 := by
    intro d hd0 hdle hpow
    have hu : β ^ d = 1 :=
      Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hpow)
    have hdiv : orderOf β ∣ d := orderOf_dvd_iff_pow_eq_one.mpr hu
    rw [hβ] at hdiv
    have hle := Nat.le_of_dvd hd0 hdiv
    omega
  exact @no_charTwo_golomb_doubleCorner_costas (GaloisField 2 5) _ hchar 15 (by omega)
    g (α : GaloisField 2 5) (β : GaloisField 2 5) (Units.ne_zero α) (Units.ne_zero β)
    ha_cyc hb_cyc ha_ord hb_ord hrel F hext

/-! ## Section D: Prime-Power Desert and Mod-`37` Golden-Ratio Emergent Barrier at `32, 33` -/

private theorem not_isPrimePow_of_two_prime_divisors {n p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hdp : p ∣ n) (hdq : q ∣ n) :
    ¬ IsPrimePow n := by
  rw [isPrimePow_nat_iff]
  rintro ⟨r, k, hr, _, rfl⟩
  have hpr : p ∣ r := hp.dvd_of_dvd_pow hdp
  have hqr : q ∣ r := hq.dvd_of_dvd_pow hdq
  have heq1 : p = r := ((hr.dvd_iff_eq hp.ne_one).mp hpr).symm
  have heq2 : q = r := ((hr.dvd_iff_eq hq.ne_one).mp hqr).symm
  exact hpq (heq1.trans heq2.symm)

/-- **Arithmetic Prime-Power Desert around Orders `32` and `33`**. -/
theorem primePower_desert_around_thirtyTwo_and_thirtyThree :
    ¬ Nat.Prime 32 ∧
    ¬ IsPrimePow 33 ∧
    ¬ IsPrimePow 34 ∧
    ¬ IsPrimePow 35 ∧
    ¬ IsPrimePow 36 ∧
    ¬ IsPrimePow 38 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_isPrimePow_of_two_prime_divisors (p := 3) (q := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isPrimePow_of_two_prime_divisors (p := 2) (q := 17)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isPrimePow_of_two_prime_divisors (p := 5) (q := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isPrimePow_of_two_prime_divisors (p := 2) (q := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isPrimePow_of_two_prime_divisors (p := 2) (q := 19)
      (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Mod-`37` Golden-Ratio Emergent Exclusion (`G_4^*(37)`, `G_4^{**}(37)`, `G_5^*(37)`)**. -/
theorem no_goldenRatio_emergent_roots_mod_thirtySeven :
    (∀ y : ZMod 37, y ^ 2 ≠ 5) ∧
    (∀ x : ZMod 37, x ^ 2 + x ≠ 1) ∧
    (∀ a b : ZMod 37, a ≠ 0 → b ≠ 0 → a + b = 1 → a ^ 2 + b⁻¹ ≠ 1) := by
  have h5 : ∀ y : ZMod 37, y ^ 2 ≠ 5 := by decide
  have hx : ∀ x : ZMod 37, x ^ 2 + x ≠ 1 := by decide
  refine ⟨h5, hx, ?_⟩
  intro a b ha0 hb0 hab hsys
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have hmul : b * (a ^ 2 + b⁻¹) = b * 1 := congrArg (fun z => b * z) hsys
  rw [mul_add, mul_inv_cancel₀ hb0, mul_one] at hmul
  have hb_eq : b = 1 - a := by linear_combination hab
  rw [hb_eq] at hmul
  have hfac : a * ((-a) ^ 2 + (-a) - 1) = 0 := by linear_combination -hmul
  rcases mul_eq_zero.mp hfac with ha_zero | hquad
  · exact ha0 ha_zero
  · exact hx (-a) (sub_eq_zero.mp hquad)

end TruthMines.CostasArrays
