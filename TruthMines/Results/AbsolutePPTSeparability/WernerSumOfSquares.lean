module

public import Mathlib.Data.Fin.Tuple.Sort
public import TruthMines.Results.AbsolutePPTSeparability.Defs

/-!
# Exact Sum-of-Squares Capacity Inequalities for All-Dimension Werner States

Proves the two sharp bilinear singular-value capacity bounds governing the partial-transpose
spectrum of every rank-`n(n - 1) / 2` orthogonal projection on `ℂ^n ⊗ ℂ^n`:

1. **`werner_offDiag_cap_le`**: for all `n : ℕ`, `s : Fin n → ℝ` (`0 ≤ s_i`), and weights
   `v_{i, j} ≤ 1` (`i < j`),
   `∑_{i < j} s_i s_j v_{i, j} ≤ ((n - 1) / 2) ∑_i s_i^2`.
2. **`werner_upperTri_cap_le`**: for all `2 ≤ n`, `s : Fin n → ℝ` (`0 ≤ s_i`), and capacity weights
   `0 ≤ u_{i, j} ≤ 1` (`i ≤ j`) satisfying `∑_{i ≤ j} u_{i, j} ≤ n(n - 1) / 2`,
   `∑_{i ≤ j} s_i s_j u_{i, j} ≤ (n / 2) ∑_i s_i^2`,
   proved via sorting `y = s ∘ Tuple.sort s`, the exact dual threshold `μ = y_0 y_1`, and the
   3-term sum-of-squares identity
   `(n - 1) ∑ y_i^2 - (∑ y_i)^2 + 2 y_0^2 + 2(n - 1) y_0 y_1`
   `= 2 y_0^2 + ∑_{i ≥ 2} (y_i - y_0 - y_1)^2 + (1 / 2) ∑_{i, j ≥ 2} (y_i - y_j)^2 ≥ 0`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace TruthMines.Results.AbsolutePPTSeparability

private theorem two_mul_sum_upperTri_eq {n : ℕ} (F : Fin n → Fin n → ℝ)
    (hF : ∀ p q : Fin n, F p q = F q p) :
    2 * (∑ p : Fin n, ∑ q : Fin n, if p ≤ q then F p q else 0) =
      (∑ p : Fin n, ∑ q : Fin n, F p q) + ∑ p : Fin n, F p p := by
  have hswap : (∑ p : Fin n, ∑ q : Fin n, if q < p then F p q else 0) =
      ∑ p : Fin n, ∑ q : Fin n, if p < q then F p q else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p < q
    · simp [h, hF q p]
    · simp [h]
  have hpoint : ∀ p q : Fin n,
      2 * (if p ≤ q then F p q else 0) =
        F p q + (if p = q then F p q else 0) +
          ((if p < q then F p q else 0) - (if q < p then F p q else 0)) := by
    intro p q
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · have hle : p ≤ q := le_of_lt hlt
      have hne : p ≠ q := ne_of_lt hlt
      have hnot : ¬ (q < p) := not_lt_of_gt hlt
      simp [hle, hne, hlt, hnot]; ring
    · simp; ring
    · have hnot_le : ¬ (p ≤ q) := not_le_of_gt hgt
      have hne : p ≠ q := ne_of_gt hgt
      have hnot_lt : ¬ (p < q) := not_lt_of_gt hgt
      simp [hnot_le, hne, hnot_lt, hgt]
  have h2 : 2 * (∑ p : Fin n, ∑ q : Fin n, if p ≤ q then F p q else 0) =
      ∑ p : Fin n, ∑ q : Fin n, 2 * (if p ≤ q then F p q else 0) := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
  rw [h2]
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hdiag : ∀ p : Fin n, (∑ q : Fin n, if p = q then F p q else 0) = F p p := fun p => by
    simp
  simp_rw [hdiag]
  linarith [hswap]

private theorem sum_upperTri_perm_eq {n : ℕ} (F : Fin n → Fin n → ℝ)
    (hF : ∀ p q : Fin n, F p q = F q p) (σ : Equiv.Perm (Fin n)) :
    (∑ a : Fin n, ∑ b : Fin n, if a ≤ b then F (σ a) (σ b) else 0) =
      ∑ p : Fin n, ∑ q : Fin n, if p ≤ q then F p q else 0 := by
  have hLHS := two_mul_sum_upperTri_eq (fun a b => F (σ a) (σ b)) (fun a b => hF (σ a) (σ b))
  have hRHS := two_mul_sum_upperTri_eq F hF
  have hdbl : (∑ a : Fin n, ∑ b : Fin n, F (σ a) (σ b)) = ∑ p : Fin n, ∑ q : Fin n, F p q := by
    refine Equiv.sum_comp σ (fun p => ∑ q : Fin n, F p q) |>.trans rfl |>.symm ▸ ?_
    refine Finset.sum_congr rfl fun a _ => Equiv.sum_comp σ (fun q => F (σ a) q)
  have hdiag : (∑ a : Fin n, F (σ a) (σ a)) = ∑ p : Fin n, F p p :=
    Equiv.sum_comp σ (fun p => F p p)
  linarith

private theorem finset_sq_sum_le_card_mul_sum_sq {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ S, f i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (f i) ^ 2 ∧
      (∑ i ∈ S, ∑ j ∈ S, (f i - f j) ^ 2) =
        2 * (S.card : ℝ) * (∑ i ∈ S, (f i) ^ 2) - 2 * (∑ i ∈ S, f i) ^ 2 := by
  have hid : (∑ i ∈ S, ∑ j ∈ S, (f i - f j) ^ 2) =
      2 * (S.card : ℝ) * (∑ i ∈ S, (f i) ^ 2) - 2 * (∑ i ∈ S, f i) ^ 2 := by
    have hpt : ∀ i j : ι, (f i - f j) ^ 2 = (f i) ^ 2 + (f j) ^ 2 - 2 * (f i * f j) :=
      fun _ _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i ∈ S, ∑ _j ∈ S, (f i) ^ 2) = (S.card : ℝ) * ∑ i ∈ S, (f i) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : (∑ _i ∈ S, ∑ j ∈ S, (f j) ^ 2) = (S.card : ℝ) * ∑ j ∈ S, (f j) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ i ∈ S, ∑ j ∈ S, 2 * (f i * f j)) = 2 * (∑ i ∈ S, f i) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, sq]
    linarith
  have hnn : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  exact ⟨by linarith, hid⟩

/-- Off-diagonal singular-value capacity inequality (governing `0 ≤ α ≤ 1 / n`):
for all `n : ℕ`, `s : Fin n → ℝ` (`0 ≤ s_i`), and `v_{i, j} ≤ 1` (`i < j`),
`∑_{i < j} s_i s_j v_{i, j} ≤ ((n - 1) / 2) ∑_i s_i^2`. -/
theorem werner_offDiag_cap_le {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (v : Fin n → Fin n → ℝ) (hv_le1 : ∀ i j : Fin n, i < j → v i j ≤ 1) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then s i * s j * v i j else 0) ≤
      (((n : ℝ) - 1) / 2) * ∑ i : Fin n, (s i) ^ 2 := by
  have hmono_sum :
      (∑ i : Fin n, ∑ j : Fin n, if i < j then s i * s j * v i j else 0) ≤
        ∑ i : Fin n, ∑ j : Fin n, if i < j then s i * s j else 0 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have hprod_nn : 0 ≤ s i * s j := mul_nonneg (hs i) (hs j)
      nlinarith [hv_le1 i j hij]
    · simp [hij]
  have htri : 2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then s i * s j else 0) =
      (∑ i : Fin n, s i) ^ 2 - ∑ i : Fin n, (s i) ^ 2 := by
    have hup := two_mul_sum_upperTri_eq (fun i j => s i * s j) (fun i j => mul_comm _ _)
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, if i ≤ j then s i * s j else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i < j then s i * s j else 0) +
          ∑ i : Fin n, (s i) ^ 2 := by
      have hpt : ∀ i j : Fin n,
          (if i ≤ j then s i * s j else 0) =
            (if i < j then s i * s j else 0) + (if i = j then s i * s j else 0) := by
        intro i j
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [le_of_lt hlt, ne_of_lt hlt, hlt]
        · simp
        · simp [not_le_of_gt hgt, ne_of_gt hgt, not_lt_of_gt hgt]
      simp_rw [hpt, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sq]
    have hsq : (∑ i : Fin n, ∑ j : Fin n, s i * s j) = (∑ i : Fin n, s i) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hdiag : (∑ i : Fin n, s i * s i) = ∑ i : Fin n, (s i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => (sq (s i)).symm
    linarith
  have hcs := (finset_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin n)) s).1
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  linarith

/-- Upper-triangular singular-value capacity inequality (governing `-1 / (n - 1) ≤ α < 0`):
for all `2 ≤ n`, `s : Fin n → ℝ` (`0 ≤ s_i`), and weights `0 ≤ u_{i, j} ≤ 1` (`i ≤ j`) satisfying
`∑_{i ≤ j} u_{i, j} ≤ n(n - 1) / 2`,
`∑_{i ≤ j} s_i s_j u_{i, j} ≤ (n / 2) ∑_i s_i^2`. -/
theorem werner_upperTri_cap_le {n : ℕ} (hn : 2 ≤ n) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (u : Fin n → Fin n → ℝ)
    (hu_nn : ∀ i j : Fin n, i ≤ j → 0 ≤ u i j)
    (hu_le1 : ∀ i j : Fin n, i ≤ j → u i j ≤ 1)
    (hu_cap : (∑ i : Fin n, ∑ j : Fin n, if i ≤ j then u i j else 0) ≤
      ((n : ℝ) * ((n : ℝ) - 1)) / 2) :
    (∑ i : Fin n, ∑ j : Fin n, if i ≤ j then s i * s j * u i j else 0) ≤
      ((n : ℝ) / 2) * ∑ i : Fin n, (s i) ^ 2 := by
  let Usym : Fin n → Fin n → ℝ := fun p q => if p ≤ q then u p q else u q p
  have hUsym_comm : ∀ p q : Fin n, Usym p q = Usym q p := by
    intro p q
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · simp [Usym, le_of_lt hlt, not_le_of_gt hlt]
    · simp [Usym]
    · simp [Usym, le_of_lt hgt, not_le_of_gt hgt]
  have hUsym_nn : ∀ p q : Fin n, 0 ≤ Usym p q := by
    intro p q
    dsimp [Usym]
    split_ifs with h
    · exact hu_nn p q h
    · exact hu_nn q p (le_of_not_ge h)
  have hUsym_le1 : ∀ p q : Fin n, Usym p q ≤ 1 := by
    intro p q
    dsimp [Usym]
    split_ifs with h
    · exact hu_le1 p q h
    · exact hu_le1 q p (le_of_not_ge h)
  let σ : Equiv.Perm (Fin n) := Tuple.sort s
  let y : Fin n → ℝ := s ∘ σ
  have hy_mono : Monotone y := Tuple.monotone_sort s
  have hy_nn : ∀ a : Fin n, 0 ≤ y a := fun a => hs (σ a)
  let w : Fin n → Fin n → ℝ := fun a b => Usym (σ a) (σ b)
  have hobj_eq : (∑ i : Fin n, ∑ j : Fin n, if i ≤ j then s i * s j * u i j else 0) =
      ∑ a : Fin n, ∑ b : Fin n, if a ≤ b then y a * y b * w a b else 0 := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, if i ≤ j then s i * s j * u i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then s i * s j * Usym i j else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i ≤ j <;> simp [Usym, hij]
    rw [h1, ← sum_upperTri_perm_eq (fun p q => s p * s q * Usym p q)
      (fun p q => by rw [mul_comm (s p) (s q), hUsym_comm p q]) σ]
    rfl
  have hcap_w : (∑ a : Fin n, ∑ b : Fin n, if a ≤ b then w a b else 0) ≤
      ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
    have h1 : (∑ a : Fin n, ∑ b : Fin n, if a ≤ b then w a b else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then Usym i j else 0 :=
      sum_upperTri_perm_eq Usym hUsym_comm σ
    have h2 : (∑ i : Fin n, ∑ j : Fin n, if i ≤ j then Usym i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then u i j else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i ≤ j <;> simp [Usym, hij]
    linarith
  have hsum_sq_eq : (∑ i : Fin n, (s i) ^ 2) = ∑ a : Fin n, (y a) ^ 2 :=
    (Equiv.sum_comp σ (fun p => (s p) ^ 2)).symm
  rw [hobj_eq, hsum_sq_eq]
  let a0 : Fin n := ⟨0, by omega⟩
  let a1 : Fin n := ⟨1, by omega⟩
  have ha01 : a0 ≠ a1 := by
    intro h; have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
  let μ : ℝ := y a0 * y a1
  have hμ_nn : 0 ≤ μ := mul_nonneg (hy_nn a0) (hy_nn a1)
  have hlp_pt : ∀ a b : Fin n,
      (if a ≤ b then y a * y b * w a b else 0) ≤
        (if a ≤ b then μ * w a b else 0) +
          (if a ≤ b then (if a = a0 ∧ b = a0 then 0 else y a * y b - μ) else 0) := by
    intro a b
    by_cases hab : a ≤ b
    · simp only [hab, ↓reduceIte]
      have hw0 : 0 ≤ w a b := hUsym_nn (σ a) (σ b)
      have hw1 : w a b ≤ 1 := hUsym_le1 (σ a) (σ b)
      by_cases h00 : a = a0 ∧ b = a0
      · rcases h00 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, add_zero]
        have hy01 : y a0 ≤ y a1 := hy_mono (Fin.mk_le_mk.mpr (by omega))
        have hsq_le : y a0 * y a0 ≤ μ := mul_le_mul_of_nonneg_left hy01 (hy_nn a0)
        exact mul_le_mul_of_nonneg_right hsq_le hw0
      · simp only [h00, ↓reduceIte]
        have hb1 : a1 ≤ b := by
          by_cases hb0 : b.1 = 0
          · have ha_le_b : a.1 ≤ b.1 := hab
            have ha0_eq : a = a0 := Fin.ext (by dsimp [a0]; omega)
            have hb0_eq : b = a0 := Fin.ext (by dsimp [a0]; omega)
            exact (h00 ⟨ha0_eq, hb0_eq⟩).elim
          · exact Fin.le_iff_val_le_val.mpr (by dsimp [a1]; omega)
        have ha0_le : a0 ≤ a := Fin.le_iff_val_le_val.mpr (by dsimp [a0]; omega)
        have hge_μ : μ ≤ y a * y b :=
          mul_le_mul (hy_mono ha0_le) (hy_mono hb1) (hy_nn a1) (hy_nn a)
        nlinarith
    · simp [hab]
  have hlp_sum : (∑ a : Fin n, ∑ b : Fin n, if a ≤ b then y a * y b * w a b else 0) ≤
      μ * (∑ a : Fin n, ∑ b : Fin n, if a ≤ b then w a b else 0) +
        (∑ a : Fin n, ∑ b : Fin n, if a ≤ b then y a * y b else 0) - (y a0) ^ 2 -
        ((((n : ℝ) * ((n : ℝ) + 1)) / 2 - 1) * μ) := by
    have hstep1 : (∑ a : Fin n, ∑ b : Fin n, if a ≤ b then y a * y b * w a b else 0) ≤
        (∑ a : Fin n, ∑ b : Fin n, if a ≤ b then μ * w a b else 0) +
          ∑ a : Fin n, ∑ b : Fin n,
            if a ≤ b then (if a = a0 ∧ b = a0 then 0 else y a * y b - μ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun b _ => hlp_pt a b
    have hmul_w : (∑ a : Fin n, ∑ b : Fin n, if a ≤ b then μ * w a b else 0) =
        μ * ∑ a : Fin n, ∑ b : Fin n, if a ≤ b then w a b else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    have hcard_up : (∑ a : Fin n, ∑ b : Fin n, if a ≤ b then (1 : ℝ) else 0) =
        ((n : ℝ) * ((n : ℝ) + 1)) / 2 := by
      have h2 := two_mul_sum_upperTri_eq (fun (_ _ : Fin n) => (1 : ℝ)) (fun _ _ => rfl)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at h2
      linarith
    have hrem : (∑ a : Fin n, ∑ b : Fin n,
        if a ≤ b then (if a = a0 ∧ b = a0 then 0 else y a * y b - μ) else 0) =
        (∑ a : Fin n, ∑ b : Fin n, if a ≤ b then y a * y b else 0) - (y a0) ^ 2 -
          ((((n : ℝ) * ((n : ℝ) + 1)) / 2 - 1) * μ) := by
      have hpt : ∀ a b : Fin n,
          (if a ≤ b then (if a = a0 ∧ b = a0 then 0 else y a * y b - μ) else 0) =
            (if a ≤ b then y a * y b else 0) -
              (if a = a0 ∧ b = a0 then (y a0) ^ 2 else 0) -
              ((if a ≤ b then (1 : ℝ) else 0) -
                (if a = a0 ∧ b = a0 then (1 : ℝ) else 0)) * μ := by
        intro a b
        by_cases h00 : a = a0 ∧ b = a0
        · rcases h00 with ⟨rfl, rfl⟩; simp [sq]
        · by_cases hab : a ≤ b
          · simp [hab, h00]
          · simp [hab, h00]
      have h00_val : ∀ c : ℝ,
          (∑ a : Fin n, ∑ b : Fin n, if a = a0 ∧ b = a0 then c else 0) = c := fun c => by
        have h1 : (∑ p : Fin n × Fin n, if p = (a0, a0) then c else 0) = c := by simp
        rw [Fintype.sum_prod_type] at h1
        simpa only [Prod.mk.injEq] using h1
      simp_rw [hpt, Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_mul, Finset.sum_sub_distrib, h00_val ((y a0) ^ 2),
        h00_val (1 : ℝ), hcard_up]
    linarith
  have hcap_mul : μ * (∑ a : Fin n, ∑ b : Fin n, if a ≤ b then w a b else 0) ≤
      μ * (((n : ℝ) * ((n : ℝ) - 1)) / 2) :=
    mul_le_mul_of_nonneg_left hcap_w hμ_nn
  have h2up : 2 * (∑ a : Fin n, ∑ b : Fin n, if a ≤ b then y a * y b else 0) =
      (∑ a : Fin n, y a) ^ 2 + ∑ a : Fin n, (y a) ^ 2 := by
    have h := two_mul_sum_upperTri_eq (fun a b => y a * y b) (fun a b => mul_comm _ _)
    have hsq : (∑ a : Fin n, ∑ b : Fin n, y a * y b) = (∑ a : Fin n, y a) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hdiag : (∑ a : Fin n, y a * y a) = ∑ a : Fin n, (y a) ^ 2 :=
      Finset.sum_congr rfl fun a _ => (sq (y a)).symm
    linarith
  let T : Finset (Fin n) := ((Finset.univ : Finset (Fin n)).erase a0).erase a1
  have ha1_mem : a1 ∈ (Finset.univ : Finset (Fin n)).erase a0 :=
    Finset.mem_erase.mpr ⟨ha01.symm, Finset.mem_univ _⟩
  have hT_card : (T.card : ℝ) = (n : ℝ) - 2 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem ha1_mem, Finset.card_erase_of_mem (Finset.mem_univ a0),
      Finset.card_univ, Fintype.card_fin, Nat.sub_sub, Nat.cast_sub hn]
    norm_num
  have hsplit_sum : ∀ f : Fin n → ℝ,
      (∑ a : Fin n, f a) = f a0 + f a1 + ∑ a ∈ T, f a := fun f => by
    have h1 := Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase a0) f ha1_mem
    have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) f (Finset.mem_univ a0)
    dsimp [T]; linarith
  have hsos_id :
      ((n : ℝ) - 1) * (∑ a : Fin n, (y a) ^ 2) - (∑ a : Fin n, y a) ^ 2 +
        2 * (y a0) ^ 2 + 2 * ((n : ℝ) - 1) * (y a0 * y a1) =
      2 * (y a0) ^ 2 + (∑ a ∈ T, (y a - y a0 - y a1) ^ 2) +
        ((1 : ℝ) / 2) * ∑ a ∈ T, ∑ b ∈ T, (y a - y b) ^ 2 := by
    have hT_var := (finset_sq_sum_le_card_mul_sum_sq T y).2
    rw [hT_card] at hT_var
    have hT_shift : (∑ a ∈ T, (y a - y a0 - y a1) ^ 2) =
        (∑ a ∈ T, (y a) ^ 2) - 2 * (y a0 + y a1) * (∑ a ∈ T, y a) +
          ((n : ℝ) - 2) * (y a0 + y a1) ^ 2 := by
      have hpt : ∀ a : Fin n,
          (y a - y a0 - y a1) ^ 2 =
            (y a) ^ 2 - 2 * (y a0 + y a1) * y a + (y a0 + y a1) ^ 2 := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hT_card]
    rw [hsplit_sum y, hsplit_sum (fun a => (y a) ^ 2), hT_shift, hT_var]
    ring
  have hsos_nn : 0 ≤ 2 * (y a0) ^ 2 + (∑ a ∈ T, (y a - y a0 - y a1) ^ 2) +
      ((1 : ℝ) / 2) * ∑ a ∈ T, ∑ b ∈ T, (y a - y b) ^ 2 :=
    add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hmain_ineq : 0 ≤ ((n : ℝ) - 1) * (∑ a : Fin n, (y a) ^ 2) - (∑ a : Fin n, y a) ^ 2 +
      2 * (y a0) ^ 2 + 2 * ((n : ℝ) - 1) * μ := by
    dsimp [μ]; linarith [hsos_id, hsos_nn]
  have hmu_alg : μ * (((n : ℝ) * ((n : ℝ) - 1)) / 2) -
      ((((n : ℝ) * ((n : ℝ) + 1)) / 2 - 1) * μ) = -(((n : ℝ) - 1) * μ) := by ring
  linarith [hlp_sum, hcap_mul, h2up, hmain_ineq, hmu_alg]

theorem sum_fin_trichotomy_split {n : ℕ} (g : Fin n → Fin n → ℝ) :
    (∑ p : Fin n, ∑ q : Fin n, g p q) =
      (∑ p : Fin n, g p p) +
        (∑ p : Fin n, ∑ q : Fin n, if p < q then g p q else 0) +
        (∑ p : Fin n, ∑ q : Fin n, if p < q then g q p else 0) := by
  trans ∑ p : Fin n, ∑ q : Fin n,
      ((if p = q then g p q else 0) + (if p < q then g p q else 0) + (if q < p then g p q else 0))
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rcases lt_trichotomy p q with h | rfl | h
    · simp [ne_of_lt h, h, not_lt_of_gt h]
    · simp
    · simp [ne_of_gt h, not_lt_of_gt h, h]
  · simp only [Finset.sum_add_distrib]
    have h1 : (∑ p : Fin n, ∑ q : Fin n, if p = q then g p q else 0) = ∑ p : Fin n, g p p :=
      Finset.sum_congr rfl fun p _ => by simp
    have h2 : (∑ p : Fin n, ∑ q : Fin n, if q < p then g p q else 0) =
        ∑ p : Fin n, ∑ q : Fin n, if p < q then g q p else 0 := Finset.sum_comm
    rw [h1, h2]

theorem sum_fin_upperTri_split {n : ℕ} (g : Fin n → Fin n → ℝ) :
    (∑ p : Fin n, ∑ q : Fin n, if p ≤ q then g p q else 0) =
      (∑ p : Fin n, g p p) + ∑ p : Fin n, ∑ q : Fin n, if p < q then g p q else 0 := by
  trans ∑ p : Fin n, ∑ q : Fin n,
      ((if p = q then g p q else 0) + (if p < q then g p q else 0))
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rcases lt_trichotomy p q with h | rfl | h
    · simp [le_of_lt h, ne_of_lt h, h]
    · simp
    · simp [not_le_of_gt h, ne_of_gt h, not_lt_of_gt h]
  · simp only [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by simp

end TruthMines.Results.AbsolutePPTSeparability
