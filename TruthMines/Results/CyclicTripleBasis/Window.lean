module

public import TruthMines.Results.CyclicTripleBasis.Statement
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.LinearCombination

/-! # Near-injectivity with different row moduli

All but possibly one of the moduli agree modulo the determinant. The
exception is allowed when the corresponding column of the inverse is
integral. This will let us put an exponent modulo p − 1 next to a row
modulo p.
-/

@[expose] public section

open Finset Matrix

namespace TruthMines.Results.CyclicTripleBasis

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def weight (M : Matrix ι ι ℤ) : ℕ := ∑ i, ∑ j, (M i j).natAbs

def loss (M : Matrix ι ι ℤ) : ℕ := weight M.adjugate * weight M

omit [DecidableEq ι] in
lemma weight_bound (M : Matrix ι ι ℤ) (x : ι → ℤ) (B : ℤ)
    (hB : 0 ≤ B) (hx : ∀ i, |x i| ≤ B) (i : ι) :
    |(M *ᵥ x) i| ≤ (weight M : ℤ) * B := by
  calc
    |∑ j, M i j * x j| ≤ ∑ j, |M i j * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M i j| * B := by
      exact sum_le_sum fun j _ => by rw [abs_mul]; gcongr; exact hx j
    _ ≤ (weight M : ℤ) * B := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ hB
      unfold weight
      simp only [Nat.cast_sum, Int.natCast_natAbs]
      exact single_le_sum (f := fun k => ∑ j, |M k j|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)

/-- The required divisibility at a row with an integral inverse column. -/
lemma dvd_adj_of_column (M : Matrix ι ι ℤ) (j : ι)
    (h : ∃ z, M *ᵥ z = Pi.single j (1 : ℤ)) (i : ι) :
    M.det ∣ M.adjugate i j := by
  obtain ⟨z, hz⟩ := h
  have he := congrArg (fun x => (M.adjugate *ᵥ x) i) hz
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
    smul_eq_mul, mulVec_single, MulOpposite.op_one, one_smul, col_apply] at he
  exact ⟨z i, he.symm⟩

private lemma integral_kernel (M : Matrix ι ι ℤ) (P : ℕ) (m : ι → ℕ)
    (hM : M.det ≠ 0) (hP : IsCoprime M.det (P : ℤ))
    (hd : ∀ i j, M.det ∣ M.adjugate i j * ((m j : ℤ) - P))
    (x k : ι → ℤ) (he : ∀ j, (M *ᵥ x) j = (m j : ℤ) * k j) :
    ∃ z, M *ᵥ z = k ∧ M.adjugate *ᵥ k = M.det • z := by
  have hdiv (i : ι) : M.det ∣ (M.adjugate *ᵥ k) i := by
    apply hP.dvd_of_dvd_mul_left
    have H : M.det * x i - P * (M.adjugate *ᵥ k) i =
        ∑ j, M.adjugate i j * ((m j : ℤ) - P) * k j := by
      have hh : M.det * x i = (M.adjugate *ᵥ (M *ᵥ x)) i := by
        rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
        rfl
      rw [hh]
      change (∑ j, M.adjugate i j * (M *ᵥ x) j) - P * ∑ j, M.adjugate i j * k j = _
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [he]; ring
    rw [← sub_sub_cancel (M.det * x i) ((P : ℤ) * _), H]
    exact dvd_sub (dvd_mul_right _ _) (dvd_sum fun j _ => dvd_mul_of_dvd_left (hd i j) _)
  choose z hz using hdiv
  have H : M.adjugate *ᵥ k = M.det • z := funext hz
  refine ⟨z, ?_, H⟩
  have H' := congrArg (M *ᵥ ·) H
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mulVec_smul] at H'
  exact funext fun i => mul_left_cancel₀ hM (congrFun H'.symm i)

/-- The kernel misses the small open box. -/
theorem window_kernel (M : Matrix ι ι ℤ) (P K N : ℕ) (m : ι → ℕ)
    (hM : M.det ≠ 0) (hP : IsCoprime M.det (P : ℤ))
    (hd : ∀ i j, M.det ∣ M.adjugate i j * ((m j : ℤ) - P))
    (hm : ∀ j, |(m j : ℤ) - P| ≤ K) (hn : N + loss M * K ≤ P)
    (x : ι → ℤ) (hx : ∀ i, |x i| < N)
    (h : ∀ i, (m i : ℤ) ∣ (M *ᵥ x) i) : x = 0 := by
  choose k hk using h
  obtain ⟨z, hz, hadj⟩ := integral_kernel M P m hM hP hd x k hk
  have hz0 : z = 0 := by
    by_contra hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => |z j|) ⟨j, mem_univ j⟩
    have hi1 : 1 ≤ |z i| := (Int.one_le_abs hj).trans (hi j (mem_univ j))
    let u (j : ι) := ((m j : ℤ) - P) * k j
    have hu : u = M *ᵥ x - (P : ℤ) • k := by
      ext j
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hk, sub_mul]
    have he : (M.adjugate *ᵥ u) i = M.det * (x i - P * z i) := by
      rw [hu, mulVec_sub, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
        mulVec_smul, hadj]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hub (l : ι) : |u l| ≤ K * ((weight M : ℤ) * |z i|) := by
      unfold u
      rw [abs_mul]
      apply mul_le_mul (hm l) _ (abs_nonneg _) (by positivity)
      rw [← hz]
      exact weight_bound _ _ _ (abs_nonneg _) (fun r => hi r (mem_univ r)) l
    have hb := weight_bound M.adjugate u _ (by positivity) hub i
    rw [he, abs_mul] at hb
    have herr : |x i - P * z i| ≤ (loss M : ℤ) * K * |z i| := by
      apply le_trans (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hM))
      convert hb using 1
      unfold loss
      push_cast
      ring
    have ht : (P : ℤ) * |z i| ≤ |x i| + |x i - P * z i| := by
      have H := abs_sub_le ((P : ℤ) * z i) (x i) 0
      rwa [sub_zero, sub_zero, abs_mul, abs_of_nonneg (Int.natCast_nonneg P),
        abs_sub_comm (_ * _), add_comm] at H
    have hc : (N : ℤ) + (loss M : ℤ) * K ≤ P := by exact_mod_cast hn
    have hc' := mul_le_mul_of_nonneg_right hc (abs_nonneg (z i))
    rw [add_mul] at hc'
    have hni := le_mul_of_one_le_right (Int.natCast_nonneg N) hi1
    have := hx i
    omega
  rw [hz0, mulVec_zero] at hz
  have hzero : M *ᵥ x = 0 := by
    ext i
    rw [hk, ← hz, Pi.zero_apply, mul_zero]
  have hi := congrArg (M.adjugate *ᵥ ·) hzero
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at hi
  exact funext fun i => (mul_eq_zero.mp (show M.det * x i = 0 from congrFun hi i)).resolve_left hM

end TruthMines.Results.CyclicTripleBasis
