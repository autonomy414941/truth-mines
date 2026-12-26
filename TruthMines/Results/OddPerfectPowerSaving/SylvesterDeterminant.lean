module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contracting Sylvester–Recurrence Determinant Bounds

Given two simultaneous congruence relations on a prime power progression `1, r, …, r^(D+a-1)`
modulo `μ`,

* `W (r^D + S r - (S + 1)) ≡ 0 (mod μ)` (degree `D ≥ 2`), and
* `C r^a - 1 ≡ 0 (mod μ)` (degree `a ≥ 1`, `|C| ≥ 2`),

their `(D + a) × (D + a)` integer recurrence matrix `recurrenceMatrix D a W S C` annihilates the
progression vector `j ↦ r^j` modulo `μ` (whose `0`-th coordinate is `1`), has nonvanishing
determinant by the discrete maximum principle on its kernel over `ℤ`, and satisfies the row-`ℓ¹`
determinant bound `|det M| ≤ (4 W S)^a (|C| + 1)^D`. Consequently `μ ≤ (4 W S)^a (|C| + 1)^D`,
decoupling the degree-`D` dependence on `|C|` from the length-`a` dependence on `W S`.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectPowerSaving

open Finset Matrix

/-- The `(D + a) × (D + a)` integer recurrence matrix encoding `a` shifts of
`W (r^D + S r - (S + 1))` and `D` shifts of `C r^a - 1`. -/
def recurrenceMatrix (D a : ℕ) (W S C : ℤ) : Matrix (Fin (D + a)) (Fin (D + a)) ℤ :=
  fun i j =>
    if i.val < a then
      (if j.val = i.val then -W * (S + 1) else 0) +
      (if j.val = i.val + 1 then W * S else 0) +
      (if j.val = i.val + D then W else 0)
    else
      (if j.val = i.val - a then (-1 : ℤ) else 0) +
      (if j.val = i.val then C else 0)

private lemma sum_fin_ite_val {n k : ℕ} (hk : k < n) (f : Fin n → ℤ) (c : ℤ) :
    ∑ j : Fin n, (if j.val = k then c else 0) * f j = c * f ⟨k, hk⟩ := by
  have heq : ∀ j : Fin n,
      (if j.val = k then c else 0) * f j = if j = ⟨k, hk⟩ then c * f ⟨k, hk⟩ else 0 := by
    intro j
    by_cases h : j.val = k
    · have hj : j = ⟨k, hk⟩ := Fin.ext h
      simp [hj]
    · have hj : j ≠ ⟨k, hk⟩ := fun e => h (congrArg Fin.val e)
      simp [h, hj]
  simp_rw [heq]
  simp

private lemma sum_fin_abs_ite_val {n k : ℕ} (hk : k < n) (c : ℤ) :
    ∑ j : Fin n, |if j.val = k then c else (0 : ℤ)| = |c| := by
  have heq : ∀ j : Fin n,
      |if j.val = k then c else (0 : ℤ)| = if j = ⟨k, hk⟩ then |c| else 0 := by
    intro j
    by_cases h : j.val = k
    · have hj : j = ⟨k, hk⟩ := Fin.ext h
      simp [hj]
    · have hj : j ≠ ⟨k, hk⟩ := fun e => h (congrArg Fin.val e)
      simp [h, hj]
  simp_rw [heq]
  simp

private lemma mulVec_top_row {D a : ℕ} (hD : 2 ≤ D) {W S C : ℤ}
    (z : Fin (D + a) → ℤ) {i : Fin (D + a)} (hi : i.val < a) :
    (recurrenceMatrix D a W S C *ᵥ z) i =
      -W * (S + 1) * z i + W * S * z ⟨i.val + 1, by omega⟩ + W * z ⟨i.val + D, by omega⟩ := by
  simp only [mulVec, dotProduct, recurrenceMatrix, ite_eq_left hi, add_mul, sum_add_distrib]
  rw [sum_fin_ite_val i.isLt, sum_fin_ite_val (by omega), sum_fin_ite_val (by omega)]

private lemma mulVec_bot_row {D a : ℕ} {W S C : ℤ}
    (z : Fin (D + a) → ℤ) {i : Fin (D + a)} (hi : ¬ i.val < a) :
    (recurrenceMatrix D a W S C *ᵥ z) i =
      -1 * z ⟨i.val - a, by omega⟩ + C * z i := by
  have hia : i.val - a < D + a := by omega
  simp only [mulVec, dotProduct, recurrenceMatrix, ite_eq_right hi, add_mul, sum_add_distrib]
  rw [sum_fin_ite_val hia, sum_fin_ite_val i.isLt]

/-- If `μ` divides both recurrence polynomials evaluated at `r`, then `μ` divides the
determinant of `recurrenceMatrix D a W S C`. -/
theorem recurrenceMatrix_dvd_det {D a : ℕ} (hD : 2 ≤ D) (ha : 1 ≤ a)
    {W S C r μ : ℤ}
    (h₁ : μ ∣ W * (r ^ D + S * r - (S + 1)))
    (h₂ : μ ∣ C * r ^ a - 1) :
    μ ∣ (recurrenceMatrix D a W S C).det := by
  let M := recurrenceMatrix D a W S C
  let v : Fin (D + a) → ℤ := fun j => r ^ j.val
  have hv_row : ∀ i : Fin (D + a), μ ∣ (M *ᵥ v) i := by
    intro i
    by_cases hi : i.val < a
    · rw [mulVec_top_row hD v hi]
      dsimp only [v]
      have hring : -W * (S + 1) * r ^ i.val + W * S * r ^ (i.val + 1) + W * r ^ (i.val + D) =
          r ^ i.val * (W * (r ^ D + S * r - (S + 1))) := by
        simp only [pow_add, pow_one]
        ring
      rw [hring]
      exact dvd_mul_of_dvd_right h₁ _
    · rw [mulVec_bot_row v hi]
      dsimp only [v]
      have hsub : i.val - a + a = i.val := by omega
      have hpow : r ^ i.val = r ^ (i.val - a) * r ^ a := by rw [← pow_add, hsub]
      have hring : -1 * r ^ (i.val - a) + C * r ^ i.val =
          r ^ (i.val - a) * (C * r ^ a - 1) := by
        rw [hpow]
        ring
      rw [hring]
      exact dvd_mul_of_dvd_right h₂ _
  let i₀ : Fin (D + a) := ⟨0, by omega⟩
  have hadj : (M.adjugate *ᵥ (M *ᵥ v)) i₀ = M.det := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    simp [v, i₀]
  rw [← hadj]
  simp only [mulVec, dotProduct]
  exact dvd_sum fun i _ => dvd_mul_of_dvd_right (hv_row i) _

/-- Discrete maximum principle: whenever `|C| ≥ 2`, `W ≥ 1`, `S ≥ 1`, `D ≥ 2`, and `a ≥ 1`,
the recurrence matrix has nonvanishing determinant. -/
theorem recurrenceMatrix_det_ne_zero {D a : ℕ} (hD : 2 ≤ D) (ha : 1 ≤ a)
    {W S C : ℤ} (hW : 1 ≤ W) (hS : 1 ≤ S) (hC : 2 ≤ |C|) :
    (recurrenceMatrix D a W S C).det ≠ 0 := by
  intro hdet
  obtain ⟨z, hzne, hz0⟩ := (exists_mulVec_eq_zero_iff (M := recurrenceMatrix D a W S C)).mpr hdet
  have huniv : (univ : Finset (Fin (D + a))).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  let K : ℤ := univ.sup' huniv (fun j => |z j|)
  have hle_K : ∀ j : Fin (D + a), |z j| ≤ K := fun j => le_sup' (fun t => |z t|) (mem_univ j)
  have hK_pos : 0 < K := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, z j₀ ≠ 0 := Function.ne_iff.mp hzne
    exact (abs_pos.mpr hj₀).trans_le (hle_K j₀)
  have hbot_lt : ∀ j : Fin (D + a), ¬ j.val < a → |z j| < K := by
    intro j hj
    have hrow := congrFun hz0 j
    rw [Pi.zero_apply, mulVec_bot_row z hj] at hrow
    have heq : C * z j = z ⟨j.val - a, by omega⟩ := by linarith
    have habs := congrArg abs heq
    rw [abs_mul] at habs
    have h1 : 2 * |z j| ≤ |C| * |z j| := mul_le_mul_of_nonneg_right hC (abs_nonneg _)
    have h2 : |C| * |z j| ≤ K := habs.le.trans (hle_K _)
    linarith
  let Smax := univ.filter (fun j : Fin (D + a) => |z j| = K)
  have hSmax_ne : Smax.Nonempty := by
    obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' huniv (fun t : Fin (D + a) => |z t|)
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj.symm⟩⟩
  obtain ⟨im, him_mem, him_max⟩ : ∃ im ∈ Smax, ∀ j ∈ Smax, j ≤ im :=
    ⟨Smax.max' hSmax_ne, max'_mem Smax hSmax_ne, fun j hj => le_max' Smax j hj⟩
  have him_eq : |z im| = K := (mem_filter.mp him_mem).2
  have him_lt : im.val < a := by
    by_contra hna
    exact (hbot_lt im hna).ne him_eq
  have hgt_lt : ∀ j : Fin (D + a), im.val < j.val → |z j| < K := by
    intro j hj
    have hnot : j ∉ Smax := fun hjm => (Fin.lt_def.mpr hj).not_ge (him_max j hjm)
    have hne : |z j| ≠ K := fun he => hnot (mem_filter.mpr ⟨mem_univ j, he⟩)
    exact lt_of_le_of_ne (hle_K j) hne
  let j₁ : Fin (D + a) := ⟨im.val + 1, by omega⟩
  let j₂ : Fin (D + a) := ⟨im.val + D, by omega⟩
  have hj₁ : |z j₁| < K := hgt_lt j₁ (by dsimp [j₁]; omega)
  have hj₂ : |z j₂| < K := hgt_lt j₂ (by dsimp [j₂]; omega)
  have hrow := congrFun hz0 im
  rw [Pi.zero_apply, mulVec_top_row hD z him_lt] at hrow
  have hfactor : W * (-(S + 1) * z im + (S * z j₁ + z j₂)) = 0 := by
    linarith only [hrow]
  have hlin : (S + 1) * z im = S * z j₁ + z j₂ := by
    have h0 := (mul_eq_zero.mp hfactor).resolve_left (by omega)
    linarith
  have habs := congrArg abs hlin
  rw [abs_mul, abs_of_pos (by omega : 0 < S + 1), him_eq] at habs
  have htri : |S * z j₁ + z j₂| ≤ S * |z j₁| + |z j₂| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by omega : 0 < S)]
  have hstrict : S * |z j₁| + |z j₂| < (S + 1) * K := by
    have hSj₁ : S * |z j₁| < S * K := mul_lt_mul_of_pos_left hj₁ (by omega)
    linarith
  linarith

/-- Row-`ℓ¹` upper bound on the determinant of any integer square matrix. -/
private lemma abs_det_le_prod_row_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    |M.det| ≤ ∏ i : Fin n, ∑ j : Fin n, |M i j| := by
  rw [← det_transpose, det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      |((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i : Fin n, Mᵀ (σ i) i| =
        ∏ i : Fin n, |M i (σ i)| := by
    intro σ
    have htr : (∏ i : Fin n, Mᵀ (σ i) i) = ∏ i : Fin n, M i (σ i) := rfl
    rw [htr, abs_mul, abs_prod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  refine (Finset.sum_congr rfl fun σ _ => hterm σ).trans_le ?_
  let g : (Fin n → Fin n) → ℤ := fun f => ∏ i : Fin n, |M i (f i)|
  have hg_nn : ∀ f : Fin n → Fin n, 0 ≤ g f :=
    fun f => prod_nonneg fun i _ => abs_nonneg _
  have hinj : Function.Injective (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n)) :=
    Equiv.coe_fn_injective
  calc
    ∑ σ : Equiv.Perm (Fin n), g σ
      = ∑ f ∈ univ.image (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n)), g f :=
        (sum_image fun _ _ _ _ h => hinj h).symm
    _ ≤ ∑ f : Fin n → Fin n, g f :=
        sum_le_univ_sum_of_nonneg hg_nn
    _ = ∏ i : Fin n, ∑ j : Fin n, |M i j| := by
        simpa [g] using (Fintype.prod_sum (fun i j : Fin n => |M i j|)).symm

private lemma prod_split_fin {D a : ℕ} (A B : ℤ) :
    (∏ i : Fin (D + a), if i.val < a then A else B) = A ^ a * B ^ D := by
  rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin (D + a) => i.val < a)]
  have h1 : (∏ i ∈ univ.filter (fun i : Fin (D + a) => i.val < a),
      if i.val < a then A else B) = A ^ a := by
    rw [prod_congr rfl fun i hi => ite_eq_left (mem_filter.mp hi).2, prod_const]
    congr 1
    let f₁ : Fin a → Fin (D + a) := fun k => ⟨k.val, by omega⟩
    have hf₁ : Function.Injective f₁ := by
      intro x y h
      have hv : x.val = y.val := congrArg (fun z : Fin (D + a) => z.val) h
      exact Fin.ext hv
    have hset : univ.filter (fun i : Fin (D + a) => i.val < a) = univ.image f₁ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image, f₁]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        exact k.isLt
    rw [hset, card_image_of_injective _ hf₁, card_fin]
  have h2 : (∏ i ∈ univ.filter (fun i : Fin (D + a) => ¬ i.val < a),
      if i.val < a then A else B) = B ^ D := by
    rw [prod_congr rfl fun i hi => ite_eq_right (mem_filter.mp hi).2, prod_const]
    congr 1
    let f₂ : Fin D → Fin (D + a) := fun k => ⟨a + k.val, by omega⟩
    have hf₂ : Function.Injective f₂ := by
      intro x y h
      have hv : a + x.val = a + y.val := congrArg (fun z : Fin (D + a) => z.val) h
      exact Fin.ext (by omega)
    have hset : univ.filter (fun i : Fin (D + a) => ¬ i.val < a) = univ.image f₂ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image, f₂]
      constructor
      · intro hi
        exact ⟨⟨i.val - a, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨k, rfl⟩
        dsimp
        omega
    rw [hset, card_image_of_injective _ hf₂, card_fin]
  rw [h1, h2]

private lemma abs_add₃_le (x y z : ℤ) : |x + y + z| ≤ |x| + |y| + |z| :=
  (abs_add_le (x + y) z).trans (add_le_add_left (abs_add_le x y) |z|)

/-- Explicit upper bound on `|det(recurrenceMatrix D a W S C)|`. -/
theorem recurrenceMatrix_abs_det_le {D a : ℕ} (hD : 2 ≤ D)
    {W S C : ℤ} (hW : 1 ≤ W) (hS : 1 ≤ S) :
    |(recurrenceMatrix D a W S C).det| ≤ (4 * W * S) ^ a * (|C| + 1) ^ D := by
  refine (abs_det_le_prod_row_sum _).trans ?_
  rw [← prod_split_fin (4 * W * S) (|C| + 1)]
  refine Finset.prod_le_prod₀
    (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (recurrenceMatrix D a W S C i j))
    fun i _ => ?_
  by_cases hi : i.val < a
  · rw [ite_eq_left hi]
    have hrow : ∑ j : Fin (D + a), |recurrenceMatrix D a W S C i j| ≤
        ∑ j : Fin (D + a),
          (|if j.val = i.val then -W * (S + 1) else (0 : ℤ)| +
           |if j.val = i.val + 1 then W * S else (0 : ℤ)| +
           |if j.val = i.val + D then W else (0 : ℤ)|) := by
      refine Finset.sum_le_sum fun j _ => ?_
      change |if i.val < a then _ else _| ≤ _
      rw [ite_eq_left hi]
      exact abs_add₃_le _ _ _
    have hsum : ∑ j : Fin (D + a),
        (|if j.val = i.val then -W * (S + 1) else (0 : ℤ)| +
         |if j.val = i.val + 1 then W * S else (0 : ℤ)| +
         |if j.val = i.val + D then W else (0 : ℤ)|) =
        |-W * (S + 1)| + |W * S| + |W| := by
      simp only [sum_add_distrib]
      rw [sum_fin_abs_ite_val i.isLt, sum_fin_abs_ite_val (by omega),
        sum_fin_abs_ite_val (by omega)]
    have hval : |-W * (S + 1)| + |W * S| + |W| ≤ 4 * W * S := by
      have h1 : |-W * (S + 1)| = W * (S + 1) := by
        rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
      have h2 : |W * S| = W * S := abs_of_nonneg (by positivity)
      have h3 : |W| = W := abs_of_nonneg (by omega)
      nlinarith
    exact hrow.trans (hsum.trans_le hval)
  · rw [ite_eq_right hi]
    have hia : i.val - a < D + a := by omega
    have hrow : ∑ j : Fin (D + a), |recurrenceMatrix D a W S C i j| ≤
        ∑ j : Fin (D + a),
          (|if j.val = i.val - a then (-1 : ℤ) else (0 : ℤ)| +
           |if j.val = i.val then C else (0 : ℤ)|) := by
      refine Finset.sum_le_sum fun j _ => ?_
      change |if i.val < a then _ else _| ≤ _
      rw [ite_eq_right hi]
      exact abs_add_le _ _
    have hsum : ∑ j : Fin (D + a),
        (|if j.val = i.val - a then (-1 : ℤ) else (0 : ℤ)| +
         |if j.val = i.val then C else (0 : ℤ)|) = |C| + 1 := by
      rw [sum_add_distrib, sum_fin_abs_ite_val hia, sum_fin_abs_ite_val i.isLt]
      have hneg1 : |(-1 : ℤ)| = 1 := rfl
      omega
    exact hrow.trans_eq hsum

/-- Natural-number modulus bound for any progression satisfying both recurrences with `|C| ≥ 2`. -/
theorem modulus_le_of_recurrence {D a μ W S r : ℕ} {C : ℤ}
    (hD : 2 ≤ D) (ha : 1 ≤ a) (hW : 1 ≤ W) (hS : 1 ≤ S) (hC : 2 ≤ |C|)
    (h₁ : (μ : ℤ) ∣ (W : ℤ) * ((r : ℤ) ^ D + (S : ℤ) * (r : ℤ) - ((S : ℤ) + 1)))
    (h₂ : (μ : ℤ) ∣ C * (r : ℤ) ^ a - 1) :
    μ ≤ (4 * W * S) ^ a * (C.natAbs + 1) ^ D := by
  have hWz : (1 : ℤ) ≤ (W : ℤ) := by exact_mod_cast hW
  have hSz : (1 : ℤ) ≤ (S : ℤ) := by exact_mod_cast hS
  have hdvd := recurrenceMatrix_dvd_det hD ha h₁ h₂
  have hne := recurrenceMatrix_det_ne_zero (C := C) hD ha hWz hSz hC
  have hub := recurrenceMatrix_abs_det_le (a := a) (C := C) hD hWz hSz
  have hdvd_abs : (μ : ℤ) ∣ |(recurrenceMatrix D a (W : ℤ) (S : ℤ) C).det| := by
    rcases hdvd with ⟨c, hc⟩
    refine ⟨|c|, ?_⟩
    rw [hc, abs_mul, abs_of_nonneg (Nat.cast_nonneg μ)]
  have hle : (μ : ℤ) ≤ |(recurrenceMatrix D a (W : ℤ) (S : ℤ) C).det| :=
    Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
  have hfinal : (μ : ℤ) ≤ (4 * (W : ℤ) * (S : ℤ)) ^ a * (|C| + 1) ^ D := hle.trans hub
  rw [Int.abs_eq_natAbs] at hfinal
  exact_mod_cast hfinal

end TruthMines.Results.OddPerfectPowerSaving
