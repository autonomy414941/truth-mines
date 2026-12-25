module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Polynomial Weyl differencing

The square of an exponential sum is the diagonal contribution plus twice
the real part of its positive-shift correlations. Iterating this identity
with Cauchy--Schwarz yields Weyl's differencing estimate, retaining the
signed last correlation for Hua's mean-value argument. Forward differences
are formed from Mathlib polynomials and their Taylor translation; the
Fourier character is the standard additive character of the reals.
-/

@[expose] public section

open Finset Polynomial Complex ComplexConjugate
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

/-- The actual polynomial exponential sum on the integers from 1 through L. -/
noncomputable def polynomialPhaseSum (p : ℝ[X]) (L : ℕ) : ℂ :=
  ∑ n ∈ range L, (𝐞 (p.eval ((n : ℝ) + 1)) : ℂ)

theorem norm_polynomialPhaseSum_le (p : ℝ[X]) (L : ℕ) :
    ‖polynomialPhaseSum p L‖ ≤ L := by
  unfold polynomialPhaseSum
  exact (norm_sum_le _ _).trans_eq (by simp)

/-- Polynomial-level forward difference under translation by h. Unlike a function-only forward
  difference, this retains the coefficients needed for Weyl differencing with varying shifts. -/
noncomputable def weylForwardDiff {R : Type*} [Ring R] (h : R) (p : R[X]) : R[X] :=
  p.taylor h - p

@[simp] theorem eval_weylForwardDiff {R : Type*} [CommRing R] (h x : R) (p : R[X]) :
    (weylForwardDiff h p).eval x = p.eval (x + h) - p.eval x := by
  simp [weylForwardDiff, Polynomial.taylor_eval]

/-- Iterated forward differences, with the last tuple coordinate applied last. -/
noncomputable def weylIteratedDiff {R : Type*} [Ring R] :
    {r : ℕ} → (Fin r → R) → R[X] → R[X]
  | 0, _, p => p
  | r + 1, h, p => weylForwardDiff (h (Fin.last r)) (weylIteratedDiff (Fin.init h) p)

theorem natDegree_weylForwardDiff_le {R : Type*} [Ring R] (h : R)
    (p : R[X]) (d : ℕ) (hp : p.natDegree ≤ d + 1) :
    (weylForwardDiff h p).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [weylForwardDiff, coeff_sub]
  by_cases hgt : p.natDegree < i
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hgt :
      (p.taylor h).natDegree < i), coeff_eq_zero_of_natDegree_lt hgt, sub_self]
  · have he : i = p.natDegree := by omega
    rw [he, coeff_taylor_natDegree, coeff_natDegree, sub_self]

theorem coeff_weylForwardDiff_top {R : Type*} [CommRing R] (h : R)
    (p : R[X]) (d : ℕ) (hp : p.natDegree ≤ d + 1) :
    (weylForwardDiff h p).coeff d = (d + 1 : ℕ) * h * p.coeff (d + 1) := by
  let q := hasseDeriv d p
  have hq : q.natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le p d).trans (by omega)
  have hq0 : q.coeff 0 = p.coeff d := by
    simp [q, hasseDeriv_coeff]
  have hq1 : q.coeff 1 = ((d + 1 : ℕ) : R) * p.coeff (d + 1) := by
    simp [q, hasseDeriv_coeff, Nat.add_comm 1 d, Nat.choose_succ_self_right]
  rw [weylForwardDiff, coeff_sub, taylor_coeff]
  change q.eval h - p.coeff d = _
  have he := congrArg (fun f : R[X] ↦ f.eval h) (eq_X_add_C_of_natDegree_le_one hq)
  simp only [eval_add, eval_mul, eval_C, eval_X] at he
  rw [he, hq0, hq1]
  ring

/-- The iterated difference drops degree by the number of shifts, with an
exact factorial-scaled coefficient identity (also valid for lower degrees). -/
theorem weylIteratedDiff_degree_coeff {R : Type*} [CommRing R] {r : ℕ}
    (h : Fin r → R) (p : R[X]) (d : ℕ) (hp : p.natDegree ≤ d + r) :
    (weylIteratedDiff h p).natDegree ≤ d ∧
      (d.factorial : R) * (weylIteratedDiff h p).coeff d =
        ((d + r).factorial : R) * p.coeff (d + r) * ∏ i, h i := by
  induction r generalizing d with
  | zero =>
    simp [weylIteratedDiff] at hp ⊢
    exact hp
  | succ r ih =>
    have hp' : p.natDegree ≤ (d + 1) + r := by omega
    obtain ⟨hd, hc⟩ := ih (Fin.init h) (d + 1) hp'
    have hdeg := natDegree_weylForwardDiff_le (h (Fin.last r)) (weylIteratedDiff (Fin.init h) p) d hd
    refine ⟨hdeg, ?_⟩
    rw [weylIteratedDiff, coeff_weylForwardDiff_top _ _ _ hd, Fin.prod_univ_castSucc]
    have he : (d + 1).factorial = (d + 1) * d.factorial := Nat.factorial_succ d
    have hfac := congrArg (fun n : ℕ ↦ (n : R)) he
    push_cast at hfac
    calc
      _ = ((d + 1).factorial : R) * (weylIteratedDiff (Fin.init h) p).coeff (d + 1) *
          h (Fin.last r) := by rw [hfac]; push_cast; ring
      _ = _ := by
        rw [hc, show d + 1 + r = d + (r + 1) by omega]
        simp only [Fin.init]
        ring

private theorem sum_triangle_eq_positive_shifts {A : Type*} [AddCommMonoid A]
    (f : ℕ → ℕ → A) (L : ℕ) :
    (∑ i ∈ range L, ∑ j ∈ range i, f i j) =
      ∑ h ∈ range L, ∑ j ∈ range (L - (h + 1)), f (j + h + 1) j := by
  induction L with
  | zero => simp
  | succ L ih =>
    calc
      _ = (∑ i ∈ range L, ∑ j ∈ range i, f i j) + ∑ j ∈ range L, f L j := sum_range_succ _ _
      _ = (∑ h ∈ range L, ∑ j ∈ range (L - (h + 1)), f (j + h + 1) j) +
          ∑ j ∈ range L, f L j := by rw [ih]
      _ = ∑ h ∈ range L, ((∑ j ∈ range (L - (h + 1)), f (j + h + 1) j) +
          f L (L - (h + 1))) := by
        rw [sum_add_distrib, ← Finset.sum_range_reflect (fun j ↦ f L j) L]
        congr 1
        apply sum_congr rfl
        intro h hh
        congr 1
        omega
      _ = ∑ h ∈ range L, ∑ j ∈ range (L + 1 - (h + 1)), f (j + h + 1) j := by
        apply sum_congr rfl
        intro h hh
        have hlt := mem_range.mp hh
        rw [show L + 1 - (h + 1) = L - (h + 1) + 1 by omega, sum_range_succ]
        congr 2
        omega
      _ = _ := by rw [sum_range_succ]; simp

private theorem normSq_sum_range_triangle (z : ℕ → ℂ) (L : ℕ) :
    normSq (∑ n ∈ range L, z n) = (∑ n ∈ range L, normSq (z n)) +
      2 * (∑ i ∈ range L, ∑ j ∈ range i, z i * conj (z j)).re := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hcross : z L * conj (∑ n ∈ range L, z n) =
        ∑ j ∈ range L, z L * conj (z j) := by rw [map_sum, mul_sum]
    calc
      _ = normSq (z L + ∑ n ∈ range L, z n) := by rw [sum_range_succ, add_comm]
      _ = _ := by
        rw [normSq_add, ih, hcross, sum_range_succ (f := fun n ↦ normSq (z n)),
          sum_range_succ (f := fun i ↦ ∑ j ∈ range i, z i * conj (z j))]
        rw [add_re]
        ring

/-- The exact positive-shift Weyl identity, with any upper bound N on the
length L. Shifts at least L contribute empty sums. -/
theorem polynomialPhaseSum_sq_eq {N L : ℕ} (hL : L ≤ N) (p : ℝ[X]) :
    ‖polynomialPhaseSum p L‖ ^ 2 = (L : ℝ) +
      2 * (∑ h ∈ range N, polynomialPhaseSum (weylForwardDiff ((h : ℝ) + 1) p) (L - (h + 1))).re := by
  let z (n : ℕ) : ℂ := 𝐞 (p.eval ((n : ℝ) + 1))
  change ‖∑ n ∈ range L, z n‖ ^ 2 = _
  rw [Complex.sq_norm, normSq_sum_range_triangle, sum_triangle_eq_positive_shifts]
  have hdiag : ∑ n ∈ range L, normSq (z n) = (L : ℝ) := by simp [z, normSq_eq_norm_sq]
  rw [hdiag]
  have hc : (∑ h ∈ range L, ∑ j ∈ range (L - (h + 1)), z (j + h + 1) * conj (z j)) =
      ∑ h ∈ range L, polynomialPhaseSum (weylForwardDiff ((h : ℝ) + 1) p) (L - (h + 1)) := by
    apply sum_congr rfl
    intro h _
    unfold polynomialPhaseSum
    apply sum_congr rfl
    intro j _
    unfold z
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← AddChar.map_neg_eq_inv,
      ← AddChar.map_add_eq_mul, eval_weylForwardDiff, sub_eq_add_neg]
    congr 2
    push_cast
    ring_nf
  rw [hc]
  have he : (∑ h ∈ range N, polynomialPhaseSum (weylForwardDiff ((h : ℝ) + 1) p) (L - (h + 1))) =
      ∑ h ∈ range L, polynomialPhaseSum (weylForwardDiff ((h : ℝ) + 1) p) (L - (h + 1)) := by
    symm
    apply sum_subset (range_subset_range.mpr hL)
    intro h hh hn
    have hnot : L ≤ h := by simpa [mem_range] using hn
    have hh' : L - (h + 1) = 0 := by omega
    simp [hh', polynomialPhaseSum]
  rw [he]

/-- A tuple of positive shifts, each between 1 and N, gives this actual
remaining interval length. -/
def weylShiftLength {r N : ℕ} (L : ℕ) (h : Fin r → Fin N) : ℕ :=
  L - ∑ i, ((h i).val + 1)

/-- The iterated correlation is itself an actual polynomial phase sum. -/
noncomputable def weylShiftPhase {r N : ℕ} (p : ℝ[X]) (L : ℕ) (h : Fin r → Fin N) : ℂ :=
  polynomialPhaseSum (weylIteratedDiff (fun i ↦ ((h i).val : ℝ) + 1) p) (weylShiftLength L h)

theorem weylShiftPhase_snoc {r N : ℕ} (p : ℝ[X]) (L : ℕ)
    (h : Fin r → Fin N) (j : Fin N) :
    weylShiftPhase p L (Fin.snoc h j) =
      polynomialPhaseSum
        (weylForwardDiff ((j.val : ℝ) + 1) (weylIteratedDiff (fun i ↦ ((h i).val : ℝ) + 1) p))
        (weylShiftLength L h - (j.val + 1)) := by
  unfold weylShiftPhase
  rw [weylIteratedDiff]
  congr 1
  · simp only [Fin.snoc_last]
    have he : Fin.init (fun i ↦ ((Fin.snoc (α := fun _ : Fin (r + 1) ↦ Fin N) h j i).val : ℝ) + 1) =
        (fun i ↦ ((h i).val : ℝ) + 1) := by
      funext i
      change ((Fin.snoc (α := fun _ : Fin (r + 1) ↦ Fin N) h j i.castSucc).val : ℝ) + 1 = _
      rw [Fin.snoc_castSucc]
    rw [he]
  · unfold weylShiftLength
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    omega

private theorem sum_snoc_tuple {A : Type*} [AddCommMonoid A] {r N : ℕ}
    (f : (Fin (r + 1) → Fin N) → A) :
    (∑ h : Fin r → Fin N, ∑ j : Fin N, f (Fin.snoc h j)) = ∑ h, f h := by
  rw [← Fintype.sum_prod_type_right' (fun j h ↦ f (Fin.snoc h j))]
  exact (Fin.snocEquiv (fun _ : Fin (r + 1) ↦ Fin N)).sum_comp f

private theorem weylShiftPhase_sq_le {r N L : ℕ} (hL : L ≤ N)
    (p : ℝ[X]) (h : Fin r → Fin N) :
    ‖weylShiftPhase p L h‖ ^ 2 ≤ (N : ℝ) +
      2 * ∑ j : Fin N, (weylShiftPhase p L (Fin.snoc h j)).re := by
  have hlen : weylShiftLength L h ≤ N := (Nat.sub_le _ _).trans hL
  unfold weylShiftPhase at *
  rw [polynomialPhaseSum_sq_eq hlen, Complex.re_sum]
  refine add_le_add (by exact_mod_cast hlen) (le_of_eq ?_)
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    (polynomialPhaseSum (weylForwardDiff ((j : ℝ) + 1)
      (weylIteratedDiff (fun i ↦ ((h i).val : ℝ) + 1) p))
      (weylShiftLength L h - (j + 1))).re) N]
  apply sum_congr rfl
  intro j _
  exact congrArg Complex.re (weylShiftPhase_snoc p L h j).symm

private theorem weyl_differencing_step {r N L : ℕ} (hN : 0 < N) (hL : L ≤ N)
    (p : ℝ[X]) {C : ℝ}
    (hprev : (‖polynomialPhaseSum p L‖ / (N : ℝ)) ^ (2 ^ r : ℕ) ≤
      C * (1 / (N : ℝ) + (∑ h : Fin r → Fin N, ‖weylShiftPhase p L h‖) / (N : ℝ) ^ (r + 1))) :
    (‖polynomialPhaseSum p L‖ / (N : ℝ)) ^ (2 ^ (r + 1) : ℕ) ≤
      4 * C ^ 2 * (1 / (N : ℝ) +
        (∑ h : Fin (r + 1) → Fin N, (weylShiftPhase p L h).re) / (N : ℝ) ^ (r + 2)) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  let x : ℝ := 1 / N
  let A : ℝ := (∑ h : Fin r → Fin N, ‖weylShiftPhase p L h‖) / (N : ℝ) ^ (r + 1)
  let T : ℝ := ∑ h : Fin r → Fin N, ‖weylShiftPhase p L h‖ ^ 2
  let B : ℝ := (∑ h : Fin (r + 1) → Fin N, (weylShiftPhase p L h).re) / (N : ℝ) ^ (r + 2)
  have hcard : (Fintype.card (Fin r → Fin N) : ℝ) = (N : ℝ) ^ r := by
    simp
  have hCS : (∑ h : Fin r → Fin N, ‖weylShiftPhase p L h‖) ^ 2 ≤ (N : ℝ) ^ r * T := by
    have hh := pow_sum_le_card_mul_sum_pow
      (s := (univ : Finset (Fin r → Fin N))) (f := fun h ↦ ‖weylShiftPhase p L h‖)
      (fun _ _ ↦ norm_nonneg _) 1
    simpa [hcard, T] using hh
  have hPowN : ((N : ℝ) ^ (r + 1)) ^ 2 = (N : ℝ) ^ r * (N : ℝ) ^ (r + 2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hA2 : A ^ 2 ≤ T / (N : ℝ) ^ (r + 2) := by
    unfold A
    rw [div_pow, hPowN]
    calc
      _ ≤ ((N : ℝ) ^ r * T) / ((N : ℝ) ^ r * (N : ℝ) ^ (r + 2)) :=
        div_le_div_of_nonneg_right hCS (by positivity)
      _ = _ := by field_simp
  have hT : T ≤ (N : ℝ) ^ (r + 1) +
      2 * ∑ h : Fin (r + 1) → Fin N, (weylShiftPhase p L h).re := by
    unfold T
    calc
      _ ≤ ∑ h : Fin r → Fin N, ((N : ℝ) + 2 * ∑ j : Fin N,
          (weylShiftPhase p L (Fin.snoc h j)).re) :=
        sum_le_sum (fun h _ ↦ weylShiftPhase_sq_le hL p h)
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, hcard, ← mul_sum,
          sum_snoc_tuple (fun h : Fin (r + 1) → Fin N ↦ (weylShiftPhase p L h).re), pow_succ]
  have hB : T / (N : ℝ) ^ (r + 2) ≤ x + 2 * B := by
    apply (div_le_iff₀ (by positivity : 0 < (N : ℝ) ^ (r + 2))).2
    refine hT.trans_eq ?_
    unfold x B
    rw [show (N : ℝ) ^ (r + 2) = (N : ℝ) ^ (r + 1) * N by rw [pow_succ]]
    field_simp
  have hx : x ^ 2 ≤ x := by
    unfold x
    rw [pow_two]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_iff₀ hN0, one_mul]; exact hN1)
  change _ ≤ 4 * C ^ 2 * (x + B)
  have hh : 0 ≤ (‖polynomialPhaseSum p L‖ / (N : ℝ)) ^ (2 ^ r : ℕ) := by positivity
  calc
    _ = ((‖polynomialPhaseSum p L‖ / (N : ℝ)) ^ (2 ^ r : ℕ)) ^ 2 := by rw [pow_succ 2 r, pow_mul]
    _ ≤ (C * (x + A)) ^ 2 := pow_le_pow_left₀ hh hprev 2
    _ = C ^ 2 * (x + A) ^ 2 := by ring
    _ ≤ C ^ 2 * (2 * (x ^ 2 + A ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x - A)]) (sq_nonneg C)
    _ ≤ C ^ 2 * (2 * (x ^ 2 + (x + 2 * B))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hA2.trans hB)) (by norm_num)) (sq_nonneg C)
    _ ≤ C ^ 2 * (4 * (x + B)) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg C)
    _ = _ := by ring

private theorem weyl_differencing_absolute (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N L : ℕ), 0 < N → L ≤ N → ∀ p : ℝ[X],
      (‖polynomialPhaseSum p L‖ / (N : ℝ)) ^ (2 ^ r : ℕ) ≤
        C * (1 / (N : ℝ) +
          (∑ h : Fin r → Fin N, ‖weylShiftPhase p L h‖) / (N : ℝ) ^ (r + 1)) := by
  induction r with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro N L hN hL p
    have hsum : (∑ h : Fin 0 → Fin N, ‖weylShiftPhase p L h‖) =
        ‖polynomialPhaseSum p L‖ := by simp [weylShiftPhase, weylShiftLength, weylIteratedDiff]
    rw [hsum]
    simp only [pow_zero, pow_one, one_mul, zero_add]
    exact le_add_of_nonneg_left (by positivity)
  | succ r ih =>
    obtain ⟨C, hC, hprev⟩ := ih
    refine ⟨4 * C ^ 2, by nlinarith, ?_⟩
    intro N L hN hL p
    refine (weyl_differencing_step hN hL p (hprev N L hN hL p)).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right (sum_le_sum (fun _ _ ↦ re_le_norm _)) (by positivity))) (by positivity)

/-- Weyl differencing with the final signed correlation retained. The
constant depends only on the number of differencing steps. -/
theorem weyl_signed_differencing (r : ℕ) (hr : 0 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N L : ℕ), 0 < N → L ≤ N → ∀ p : ℝ[X],
      (‖polynomialPhaseSum p L‖ / (N : ℝ)) ^ (2 ^ r : ℕ) ≤
        C * (1 / (N : ℝ) +
          (∑ h : Fin r → Fin N, (weylShiftPhase p L h).re) / (N : ℝ) ^ (r + 1)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨C, hC, hprev⟩ := weyl_differencing_absolute r
  exact ⟨4 * C ^ 2, by nlinarith, fun N L hN hL p ↦
    weyl_differencing_step hN hL p (hprev N L hN hL p)⟩

end TruthMines.Core.NumberTheory.Analytic
