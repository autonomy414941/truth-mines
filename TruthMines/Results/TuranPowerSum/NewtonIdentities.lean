module

public import Mathlib.Algebra.Polynomial.BigOperators
public import TruthMines.Results.TuranPowerSum.Definitions

/-!
# Quotient Polynomial and Biró's Summed Newton Identities

For a normalized complex `n`-tuple `z : Fin n → ℂ` with `z_0 = 1`, define the degree-`≤ (n - 1)`
quotient polynomial
`B(T) = ∏_{i ≠ 0} (1 - z_i T) = ∑_{j ≥ 0} b_j T^j`,
together with its cumulative sums `C_j = ∑_{i=0}^j b_i`, `U_l = ∑_{j=0}^{l-1} C_j`, and modulus
sums `a_j = ‖b_j‖`, `A_j = ∑_{i=0}^j a_i`, `X_j = ‖C_j‖`, `V_l = ∑_{j=0}^{l-1} X_j`.

By finite-product telescoping in `Polynomial ℂ`, we prove `b_0 = 1`, `b_n = 0`, and both exact
summed Newton identities (`biro_newton_first`, `biro_newton_second`) for all `l ≥ 1`:
* `C_{l-1} - l b_l = ∑_{j=0}^{l-1} b_j S_{l-j}`,
* `2 U_l - l C_l = ∑_{j=0}^{l-1} C_j S_{l-j}`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.TuranPowerSum

open scoped BigOperators
open Polynomial

/-- Product polynomial `∏_{i ∈ S} (1 - z_i X)` over an index subset `S`. -/
noncomputable def rootProdPoly {n : ℕ} (z : Fin n → ℂ) (S : Finset (Fin n)) : Polynomial ℂ :=
  ∏ i ∈ S, (1 - C (z i) * X)

private theorem coeff_one_sub_C_mul_X_mul_zero (w : ℂ) (P : Polynomial ℂ) :
    ((1 - C w * X) * P).coeff 0 = P.coeff 0 := by
  rw [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul_zero, mul_zero, sub_zero]

private theorem coeff_one_sub_C_mul_X_mul_succ (w : ℂ) (P : Polynomial ℂ) (k : ℕ) :
    ((1 - C w * X) * P).coeff (k + 1) = P.coeff (k + 1) - w * P.coeff k := by
  rw [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul]

theorem rootProdPoly_coeff_zero {n : ℕ} (z : Fin n → ℂ) (S : Finset (Fin n)) :
    (rootProdPoly z S).coeff 0 = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rootProdPoly]
  | @insert a S ha ih =>
    rw [rootProdPoly, Finset.prod_insert ha, ← rootProdPoly, coeff_one_sub_C_mul_X_mul_zero, ih]

theorem rootProdPoly_natDegree_le {n : ℕ} (z : Fin n → ℂ) (S : Finset (Fin n)) :
    (rootProdPoly z S).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rootProdPoly]
  | @insert a S ha ih =>
    rw [rootProdPoly, Finset.prod_insert ha, ← rootProdPoly, Finset.card_insert_of_notMem ha]
    have hdeg1 : (1 - C (z a) * X).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact natDegree_mul_le.trans (by simp)
    exact natDegree_mul_le.trans ((Nat.add_le_add hdeg1 ih).trans_eq (Nat.add_comm 1 S.card))

/-- Exact polynomial Newton recurrence for `∏_{i ∈ S} (1 - z_i X)` at every degree `m ≥ 1`. -/
theorem rootProdPoly_newton {n : ℕ} (z : Fin n → ℂ) (S : Finset (Fin n)) :
    ∀ m : ℕ, 1 ≤ m →
      (m : ℂ) * (rootProdPoly z S).coeff m =
        - ∑ j ∈ Finset.range m, (rootProdPoly z S).coeff j * (∑ i ∈ S, z i ^ (m - j)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro m hm
    have hm0 : m ≠ 0 := Nat.ne_of_gt hm
    simp [rootProdPoly, coeff_one, hm0]
  | @insert a S ha ih =>
    intro m hm
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm) with ⟨l, rfl⟩
    rw [rootProdPoly, Finset.prod_insert ha, ← rootProdPoly]
    set P := rootProdPoly z S
    let ps : ℕ → ℂ := fun r => ∑ i ∈ S, z i ^ r
    have hps_ins : ∀ r : ℕ, (∑ i ∈ insert a S, z i ^ r) = z a ^ r + ps r := fun r =>
      Finset.sum_insert ha
    simp_rw [hps_ins]
    rw [coeff_one_sub_C_mul_X_mul_succ]
    cases l with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, one_mul, Finset.range_one, Finset.sum_singleton,
        Nat.sub_zero, pow_one, coeff_one_sub_C_mul_X_mul_zero]
      have ih1 := ih 1 le_rfl
      simp only [Nat.cast_one, one_mul, Finset.range_one, Finset.sum_singleton, Nat.sub_zero] at ih1
      change P.coeff 1 - z a * P.coeff 0 = -(P.coeff 0 * (z a + ps 1))
      have h0 : P.coeff 0 = 1 := rootProdPoly_coeff_zero z S
      rw [ih1, h0]
      dsimp [ps]
      ring
    | succ r =>
      change ((r + 2 : ℕ) : ℂ) * (P.coeff (r + 2) - z a * P.coeff (r + 1)) =
        - ∑ j ∈ Finset.range ((r + 1) + 1),
            ((1 - C (z a) * X) * P).coeff j * (z a ^ (r + 2 - j) + ps (r + 2 - j))
      have ih_succ : ((r + 2 : ℕ) : ℂ) * P.coeff (r + 2) =
          - ∑ j ∈ Finset.range (r + 2), P.coeff j * ps (r + 2 - j) := ih (r + 2) (by omega)
      have ih_prev : ((r + 1 : ℕ) : ℂ) * P.coeff (r + 1) =
          - ∑ j ∈ Finset.range (r + 1), P.coeff j * ps (r + 1 - j) := ih (r + 1) (by omega)
      have hstep0 := Finset.sum_range_succ' (fun j =>
        ((1 - C (z a) * X) * P).coeff j * (z a ^ (r + 2 - j) + ps (r + 2 - j))) (r + 1)
      rw [hstep0]
      simp only [Nat.sub_zero, coeff_one_sub_C_mul_X_mul_zero, coeff_one_sub_C_mul_X_mul_succ]
      have hsub : ∀ k : ℕ, r + 2 - (k + 1) = r + 1 - k := fun _ => by omega
      simp_rw [hsub]
      have hrhs :
          (∑ k ∈ Finset.range (r + 1),
              (P.coeff (k + 1) - z a * P.coeff k) * (z a ^ (r + 1 - k) + ps (r + 1 - k))) =
            (∑ k ∈ Finset.range (r + 1), P.coeff (k + 1) * ps (r + 1 - k)) -
            z a * (∑ k ∈ Finset.range (r + 1), P.coeff k * ps (r + 1 - k)) +
            (∑ k ∈ Finset.range (r + 1), P.coeff (k + 1) * z a ^ (r + 1 - k)) -
            (∑ k ∈ Finset.range (r + 1), P.coeff k * z a ^ (r + 2 - k)) := by
        calc
          _ = ∑ k ∈ Finset.range (r + 1),
                (P.coeff (k + 1) * ps (r + 1 - k) - z a * (P.coeff k * ps (r + 1 - k)) +
                 P.coeff (k + 1) * z a ^ (r + 1 - k) - P.coeff k * z a ^ (r + 2 - k)) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk_lt : k < r + 1 := Finset.mem_range.1 hk
              have hexp : r + 2 - k = (r + 1 - k) + 1 := by omega
              rw [hexp, pow_succ']
              ring
          _ = _ := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hrhs]
      have hcomb_ps :
          P.coeff 0 * ps (r + 2) + ∑ k ∈ Finset.range (r + 1), P.coeff (k + 1) * ps (r + 1 - k) =
            ∑ j ∈ Finset.range (r + 2), P.coeff j * ps (r + 2 - j) := by
        rw [Finset.sum_range_succ' (fun j => P.coeff j * ps (r + 2 - j))]
        simp_rw [hsub, Nat.sub_zero]
        ring
      have htele_za :
          P.coeff 0 * z a ^ (r + 2) +
            (∑ k ∈ Finset.range (r + 1), P.coeff (k + 1) * z a ^ (r + 1 - k)) -
            (∑ k ∈ Finset.range (r + 1), P.coeff k * z a ^ (r + 2 - k)) =
            P.coeff (r + 1) * z a := by
        have h1 : ∑ j ∈ Finset.range (r + 2), P.coeff j * z a ^ (r + 2 - j) =
            (∑ k ∈ Finset.range (r + 1), P.coeff (k + 1) * z a ^ (r + 1 - k)) + P.coeff 0 * z a ^ (r + 2) := by
          rw [Finset.sum_range_succ' (fun j => P.coeff j * z a ^ (r + 2 - j))]
          simp_rw [hsub, Nat.sub_zero]
        have h2 : ∑ j ∈ Finset.range (r + 2), P.coeff j * z a ^ (r + 2 - j) =
            (∑ k ∈ Finset.range (r + 1), P.coeff k * z a ^ (r + 2 - k)) + P.coeff (r + 1) * z a := by
          rw [Finset.sum_range_succ (fun j => P.coeff j * z a ^ (r + 2 - j))]
          have : r + 2 - (r + 1) = 1 := by omega
          rw [this, pow_one]
        linear_combination h2 - h1
      change ((r + 2 : ℕ) : ℂ) * (P.coeff (r + 2) - z a * P.coeff (r + 1)) = _
      push_cast at ih_succ ih_prev ⊢
      linear_combination ih_succ - z a * ih_prev + hcomb_ps + htele_za

/-! ### Sequences `b_j`, `a_j`, `A_j`, `C_j`, `X_j`, `U_l`, `V_l` and Summed Identities -/

/-- Quotient polynomial `B(X) = ∏_{i ≠ 0} (1 - z_i X)` for `n ≥ 1`. -/
noncomputable def BPoly {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) : Polynomial ℂ :=
  rootProdPoly z (Finset.univ.erase ⟨0, hn⟩)

/-- Coefficients `b_j = [X^j] B(X)`. -/
noncomputable def bSeq {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) : ℂ :=
  (BPoly hn z).coeff j

/-- Coefficient moduli `a_j = ‖b_j‖`. -/
noncomputable def aSeq {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) : ℝ :=
  ‖bSeq hn z j‖

/-- Cumulative modulus sum `A_j = ∑_{i=0}^j a_i`. -/
noncomputable def ASeq {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), aSeq hn z i

/-- Cumulative coefficient sum `C_j = ∑_{i=0}^j b_i`. -/
noncomputable def CSeq {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (j + 1), bSeq hn z i

/-- Modulus `X_j = ‖C_j‖`. -/
noncomputable def XSeq {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) : ℝ :=
  ‖CSeq hn z j‖

/-- Iterated cumulative sum `U_l = ∑_{j=0}^{l-1} C_j`. -/
noncomputable def USeq {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (l : ℕ) : ℂ :=
  ∑ j ∈ Finset.range l, CSeq hn z j

/-- Iterated modulus sum `V_l = ∑_{j=0}^{l-1} X_j`. -/
noncomputable def VSeq {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range l, XSeq hn z j

theorem bSeq_zero {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) : bSeq hn z 0 = 1 :=
  rootProdPoly_coeff_zero z _

theorem bSeq_card {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) : bSeq hn z n = 0 := by
  unfold bSeq BPoly
  apply coeff_eq_zero_of_natDegree_lt
  have hdeg := rootProdPoly_natDegree_le z (Finset.univ.erase ⟨0, hn⟩)
  have hcard : (Finset.univ.erase (⟨0, hn⟩ : Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  omega

theorem aSeq_zero {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) : aSeq hn z 0 = 1 := by
  simp [aSeq, bSeq_zero]

theorem ASeq_zero {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) : ASeq hn z 0 = 1 := by
  simp [ASeq, aSeq_zero]

theorem CSeq_zero {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) : CSeq hn z 0 = 1 := by
  simp [CSeq, bSeq_zero]

theorem XSeq_zero {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) : XSeq hn z 0 = 1 := by
  simp [XSeq, CSeq_zero]

theorem ASeq_succ {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    ASeq hn z (j + 1) = ASeq hn z j + aSeq hn z (j + 1) :=
  Finset.sum_range_succ _ (j + 1)

theorem CSeq_succ {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    CSeq hn z (j + 1) = CSeq hn z j + bSeq hn z (j + 1) :=
  Finset.sum_range_succ _ (j + 1)

theorem USeq_succ {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (l : ℕ) :
    USeq hn z (l + 1) = USeq hn z l + CSeq hn z l :=
  Finset.sum_range_succ _ l

theorem VSeq_succ {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (l : ℕ) :
    VSeq hn z (l + 1) = VSeq hn z l + XSeq hn z l :=
  Finset.sum_range_succ _ l

theorem XSeq_le_ASeq {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    XSeq hn z j ≤ ASeq hn z j :=
  norm_sum_le (Finset.range (j + 1)) (bSeq hn z)

/-- **Biró's First Summed Newton Identity**: for `z_0 = 1` and every `l ≥ 1`,
`C_{l-1} - l b_l = ∑_{j=0}^{l-1} b_j S_{l-j}`. -/
theorem biro_newton_first {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (hz0 : z ⟨0, hn⟩ = 1)
    {l : ℕ} (hl : 1 ≤ l) :
    CSeq hn z (l - 1) - (l : ℂ) * bSeq hn z l =
      ∑ j ∈ Finset.range l, bSeq hn z j * powerSum z (l - j) := by
  have hnewt := rootProdPoly_newton z (Finset.univ.erase ⟨0, hn⟩) l hl
  change (l : ℂ) * bSeq hn z l =
    - ∑ j ∈ Finset.range l, bSeq hn z j * (∑ i ∈ Finset.univ.erase ⟨0, hn⟩, z i ^ (l - j)) at hnewt
  have herase : ∀ r : ℕ, ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), z i ^ r = powerSum z r - 1 := by
    intro r
    let i0 : Fin n := ⟨0, hn⟩
    have hadd : (z i0) ^ r + ∑ i ∈ Finset.univ.erase i0, z i ^ r = powerSum z r :=
      Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun i => z i ^ r) (Finset.mem_univ i0)
    dsimp [i0] at hadd
    rw [hz0, one_pow] at hadd
    linear_combination hadd
  simp_rw [herase] at hnewt
  have hsplit : ∑ j ∈ Finset.range l, bSeq hn z j * (powerSum z (l - j) - 1) =
      (∑ j ∈ Finset.range l, bSeq hn z j * powerSum z (l - j)) - CSeq hn z (l - 1) := by
    have hrange : l - 1 + 1 = l := by omega
    unfold CSeq
    rw [hrange, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit] at hnewt
  linear_combination -hnewt

/-- Summation by parts: `∑_{j=0}^{l-1} j b_j = l C_{l-1} - U_l` for `l ≥ 1`. -/
theorem sum_mul_bSeq_eq {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) :
    ∀ l : ℕ, 1 ≤ l →
      ∑ j ∈ Finset.range l, (j : ℂ) * bSeq hn z j =
        (l : ℂ) * CSeq hn z (l - 1) - USeq hn z l := by
  intro l hl
  induction l with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [USeq]
    | succ r =>
      have ihm : ∑ j ∈ Finset.range (r + 1), (j : ℂ) * bSeq hn z j =
          ((r + 1 : ℕ) : ℂ) * CSeq hn z r - USeq hn z (r + 1) := ih (by omega)
      change ∑ j ∈ Finset.range ((r + 1) + 1), (j : ℂ) * bSeq hn z j =
          ((r + 2 : ℕ) : ℂ) * CSeq hn z (r + 1) - USeq hn z ((r + 1) + 1)
      rw [Finset.sum_range_succ, ihm, USeq_succ hn z (r + 1), show r + 1 = r + 1 from rfl,
        CSeq_succ hn z r]
      push_cast
      ring

/-- **Biró's Second Summed Newton Identity**: for `z_0 = 1` and every `l ≥ 1`,
`2 U_l - l C_l = ∑_{j=0}^{l-1} C_j S_{l-j}`. -/
theorem biro_newton_second {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (hz0 : z ⟨0, hn⟩ = 1) :
    ∀ l : ℕ, 1 ≤ l →
      2 * USeq hn z l - (l : ℂ) * CSeq hn z l =
        ∑ j ∈ Finset.range l, CSeq hn z j * powerSum z (l - j) := by
  intro l hl
  induction l with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have h1 := biro_newton_first hn z hz0 (l := 1) le_rfl
      simp only [Nat.sub_self, Nat.cast_one, one_mul, Finset.range_one, Finset.sum_singleton] at h1
      simp only [Nat.zero_add, USeq, Finset.range_one, Finset.sum_singleton, Nat.cast_one, one_mul,
        CSeq_succ, CSeq_zero, bSeq_zero] at h1 ⊢
      linear_combination h1
    | succ r =>
      have ihm := ih (by omega)
      have hfirst := biro_newton_first hn z hz0 (l := r + 2) (by omega)
      have hsub1 : r + 2 - 1 = r + 1 := by omega
      rw [hsub1] at hfirst
      have hlhs :
          (2 * USeq hn z ((r + 1) + 1) - ((r + 2 : ℕ) : ℂ) * CSeq hn z (r + 2)) -
            (2 * USeq hn z (r + 1) - ((r + 1 : ℕ) : ℂ) * CSeq hn z (r + 1)) =
            CSeq hn z (r + 1) - ((r + 2 : ℕ) : ℂ) * bSeq hn z (r + 2) := by
        rw [USeq_succ hn z (r + 1), show r + 2 = (r + 1) + 1 from rfl, CSeq_succ hn z (r + 1)]
        push_cast
        ring
      have hrhs :
          (∑ j ∈ Finset.range (r + 2), CSeq hn z j * powerSum z (r + 2 - j)) -
            (∑ k ∈ Finset.range (r + 1), CSeq hn z k * powerSum z (r + 1 - k)) =
            ∑ j ∈ Finset.range (r + 2), bSeq hn z j * powerSum z (r + 2 - j) := by
        rw [Finset.sum_range_succ' (fun j => CSeq hn z j * powerSum z (r + 2 - j)),
            Finset.sum_range_succ' (fun j => bSeq hn z j * powerSum z (r + 2 - j))]
        simp only [Nat.sub_zero, CSeq_zero, bSeq_zero]
        have hsub : ∀ k : ℕ, r + 2 - (k + 1) = r + 1 - k := fun _ => by omega
        simp_rw [hsub]
        have hdiff :
            (∑ k ∈ Finset.range (r + 1), CSeq hn z (k + 1) * powerSum z (r + 1 - k)) -
              (∑ k ∈ Finset.range (r + 1), CSeq hn z k * powerSum z (r + 1 - k)) =
              ∑ k ∈ Finset.range (r + 1), bSeq hn z (k + 1) * powerSum z (r + 1 - k) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by
            rw [CSeq_succ]
            ring
        linear_combination hdiff
      change 2 * USeq hn z ((r + 1) + 1) - ((r + 2 : ℕ) : ℂ) * CSeq hn z (r + 2) =
        ∑ j ∈ Finset.range (r + 2), CSeq hn z j * powerSum z (r + 2 - j)
      linear_combination hlhs + ihm + hfirst - hrhs

end TruthMines.TuranPowerSum
