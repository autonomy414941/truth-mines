module

public import Mathlib.Analysis.Fourier.AddCircle
public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.HilbertInequality

/-!
# The sharp additive large sieve

For points `x r` of the circle `ℝ / ℤ` that are pairwise at distance at least `δ`, and coefficients
supported on `N` consecutive integers,
`∑_r |∑_{M < n ≤ M + N} a n e(n x r)|² ≤ (N - 1 + δ⁻¹) ∑ |a n|²` (`additive_large_sieve`).

The dual form of the inequality is a difference of two cosecant forms, so the generalized Hilbert
inequality gives it with the constant `N + δ⁻¹`. Paul Cohen's covering trick then replaces `N` by
`N - 1`.

## References

* H. L. Montgomery, R. C. Vaughan, *The large sieve*, Mathematika 20 (1973).
* H. L. Montgomery, *The analytic principle of the large sieve*, Bull. Amer. Math. Soc. 84 (1978).
* H. Iwaniec, E. Kowalski, *Analytic Number Theory*, Theorem 7.7.
-/

@[expose] public section

open Finset ComplexConjugate Filter Topology

namespace TruthMines.Core.NumberTheory.Analytic.LargeSieve

/-- The additive character `t ↦ e^{2πit}` of the line. -/
private noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

private lemma e_add (s t : ℝ) : e (s + t) = e s * e t := by
  rw [e, e, e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  rw [e, Complex.norm_exp]
  simp

private lemma conj_e (t : ℝ) : conj (e t) = e (-t) := by
  have h2 : conj (2 : ℂ) = 2 := Complex.conj_eq_iff_real.2 ⟨2, by simp⟩
  rw [e, e, ← Complex.exp_conj]
  congr 1
  simp [h2]

private lemma e_intCast (k : ℤ) : e k = 1 := by
  rw [e, Complex.exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩

private lemma two_mul_I_mul_sin (x : ℝ) :
    2 * Complex.I * (Real.sin (Real.pi * x) : ℂ) = e (x / 2) - e (-(x / 2)) := by
  have h1 : e (x / 2) = Complex.exp ((Real.pi * x : ℝ) * Complex.I) := by
    rw [e]; congr 1; push_cast; ring
  have h2 : e (-(x / 2)) = Complex.exp (-(Real.pi * x : ℝ) * Complex.I) := by
    rw [e]; congr 1; push_cast; ring
  rw [h1, h2, Complex.ofReal_sin, Complex.sin]
  linear_combination (Complex.exp (-(Real.pi * x : ℝ) * Complex.I) -
    Complex.exp ((Real.pi * x : ℝ) * Complex.I)) * Complex.I_mul_I

/-- The Dirichlet kernel as a difference of two pure phases. -/
private lemma sum_e_mul (M : ℤ) (N : ℕ) (x : ℝ) :
    (∑ n ∈ Ioc M (M + N), e (n * x)) * (2 * Complex.I * (Real.sin (Real.pi * x) : ℂ)) =
      e ((M + N + 1 / 2) * x) - e ((M + 1 / 2) * x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : Ioc M (M + (N + 1 : ℕ)) = insert (M + N + 1) (Ioc M (M + N)) := by
      ext n
      simp only [mem_Ioc, mem_insert]
      push_cast
      omega
    rw [h1, sum_insert (by simp), add_mul, ih, two_mul_I_mul_sin, mul_sub, ← e_add, ← e_add]
    have h2 : ((M + N + 1 : ℤ) : ℝ) * x + x / 2 = (M + (N + 1 : ℕ) + 1 / 2) * x := by
      push_cast; ring
    have h3 : ((M + N + 1 : ℤ) : ℝ) * x + -(x / 2) = (M + N + 1 / 2) * x := by
      push_cast; ring
    rw [h2, h3]
    ring

private lemma sum_e_eq (M : ℤ) (N : ℕ) (x : ℝ) (hx : Real.sin (Real.pi * x) ≠ 0) :
    ∑ n ∈ Ioc M (M + N), e (n * x) =
      (e ((M + N + 1 / 2) * x) - e ((M + 1 / 2) * x)) / (2 * Complex.I) /
        (Real.sin (Real.pi * x) : ℂ) := by
  have h : (Real.sin (Real.pi * x) : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [div_div, eq_div_iff (mul_ne_zero (by simp) h), sum_e_mul]

/-- Duality for the `ℓ²` norm of a finite matrix. -/
private lemma dual_bound {ι κ : Type*} [Fintype ι] (S : Finset κ) (T : ι → κ → ℂ) {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ b : ι → ℂ, ∑ n ∈ S, ‖∑ r, b r * T r n‖ ^ 2 ≤ D * ∑ r, ‖b r‖ ^ 2)
    (a : κ → ℂ) :
    ∑ r, ‖∑ n ∈ S, a n * T r n‖ ^ 2 ≤ D * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  set F : ι → ℂ := fun r => ∑ n ∈ S, a n * T r n with hF
  set L := ∑ r, ‖F r‖ ^ 2 with hL
  have hL0 : 0 ≤ L := by positivity
  have hA0 : 0 ≤ ∑ n ∈ S, ‖a n‖ ^ 2 := by positivity
  have h1 : (L : ℂ) = ∑ n ∈ S, a n * ∑ r, conj (F r) * T r n := by
    calc (L : ℂ) = ∑ r, conj (F r) * F r := by
          rw [hL]
          push_cast
          exact sum_congr rfl fun r _ => (Complex.conj_mul' _).symm
      _ = ∑ r, ∑ n ∈ S, a n * (conj (F r) * T r n) := by
          refine sum_congr rfl fun r _ => ?_
          conv_lhs => rw [hF]
          simp only [mul_sum]
          exact sum_congr rfl fun n _ => by ring
      _ = _ := by
          rw [sum_comm]
          simp only [mul_sum]
  have h2 : L ≤ ∑ n ∈ S, ‖a n‖ * ‖∑ r, conj (F r) * T r n‖ := by
    calc L = ‖(L : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hL0]
      _ ≤ _ := by
          rw [h1]
          exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
  have h3 : L ^ 2 ≤ (∑ n ∈ S, ‖a n‖ ^ 2) * (D * L) := by
    calc L ^ 2 ≤ (∑ n ∈ S, ‖a n‖ * ‖∑ r, conj (F r) * T r n‖) ^ 2 :=
          pow_le_pow_left₀ hL0 h2 2
      _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := by
          gcongr
          simpa only [RCLike.norm_conj] using h fun r => conj (F r)
  rcases hL0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

/-- The large sieve with the constant `N + δ⁻¹`. -/
private lemma sum_norm_sq_le_add {ι : Type*} [Fintype ι] (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hx : Pairwise fun r s => δ ≤ ‖((x r - x s : ℝ) : UnitAddCircle)‖) (M : ℤ) (N : ℕ)
    (a : ℤ → ℂ) :
    ∑ r, ‖∑ n ∈ Ioc M (M + N), a n * e (n * x r)‖ ^ 2 ≤
      (N + δ⁻¹) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  classical
  refine dual_bound _ (fun r (n : ℤ) => e (n * x r)) (by positivity) (fun b => ?_) a
  set H : ℝ → ℂ := fun α => ∑ r, ∑ s, (b r * e (α * x r)) * conj (b s * e (α * x s)) /
    (Real.sin (Real.pi * (x r - x s)) : ℂ) with hH
  have hHle (α : ℝ) : ‖H α‖ ≤ δ⁻¹ * ∑ r, ‖b r‖ ^ 2 := by
    refine (norm_sum_div_sin_le x hδ hx _).trans_eq ?_
    simp only [norm_mul, norm_e, mul_one]
  have hsin (r s : ι) (hrs : r ≠ s) : Real.sin (Real.pi * (x r - x s)) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
    have hk' : x r - x s = k := by
      have := mul_right_cancel₀ Real.pi_ne_zero (hk.trans (mul_comm _ _))
      exact this.symm
    have := hx hrs
    simp only [hk', UnitAddCircle.norm_eq, round_intCast, sub_self, abs_zero] at this
    linarith
  have hphase (α : ℝ) (r s : ι) : (b r * e (α * x r)) * conj (b s * e (α * x s)) =
      b r * conj (b s) * e (α * (x r - x s)) := by
    rw [map_mul, conj_e, mul_sub, sub_eq_add_neg, e_add]
    ring
  have key : ((∑ n ∈ Ioc M (M + N), ‖∑ r, b r * e (n * x r)‖ ^ 2 : ℝ) : ℂ) =
      ((N * ∑ r, ‖b r‖ ^ 2 : ℝ) : ℂ) + (H (M + N + 1 / 2) - H (M + 1 / 2)) / (2 * Complex.I) := by
    calc ((∑ n ∈ Ioc M (M + N), ‖∑ r, b r * e (n * x r)‖ ^ 2 : ℝ) : ℂ)
        = ∑ n ∈ Ioc M (M + N), ∑ r, ∑ s, b r * conj (b s) * e (n * (x r - x s)) := by
          push_cast
          refine sum_congr rfl fun n _ => ?_
          rw [← Complex.mul_conj', map_sum, sum_mul_sum]
          exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => hphase n r s
      _ = ∑ r, ∑ s, b r * conj (b s) * ∑ n ∈ Ioc M (M + N), e (n * (x r - x s)) := by
          rw [sum_comm]
          refine sum_congr rfl fun r _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun s _ => by rw [mul_sum]
      _ = ∑ r, ∑ s, ((if r = s then (N : ℂ) * (b r * conj (b s)) else 0) +
            ((b r * e ((M + N + 1 / 2) * x r)) * conj (b s * e ((M + N + 1 / 2) * x s)) /
              (Real.sin (Real.pi * (x r - x s)) : ℂ) -
            (b r * e ((M + 1 / 2) * x r)) * conj (b s * e ((M + 1 / 2) * x s)) /
              (Real.sin (Real.pi * (x r - x s)) : ℂ)) / (2 * Complex.I)) := by
          refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
          by_cases hrs : r = s
          · subst hrs
            have he0 : e 0 = 1 := by simpa using e_intCast 0
            simp [he0, mul_comm]
          · rw [ite_eq_right hrs, hphase, hphase, sum_e_eq _ _ _ (hsin r s hrs)]
            ring
      _ = _ := by
          simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_div,
            sum_sub_distrib, hH]
          congr 1
          push_cast
          rw [mul_sum]
          exact sum_congr rfl fun r _ => by rw [Complex.mul_conj']
  have hn := congrArg norm key
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
  rw [hn]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_div]
  have h2 : ‖(2 * Complex.I : ℂ)‖ = 2 := by simp
  rw [h2]
  have := (norm_sub_le (H (M + N + 1 / 2)) (H (M + 1 / 2))).trans (add_le_add (hHle _) (hHle _))
  linarith

/-- A sum over the multiples of `K` in a dilated interval. -/
private lemma sum_dilate {E : Type*} [AddCommMonoid E] {K : ℕ} (hK : 0 < K) (M : ℤ) (N : ℕ)
    (g : ℤ → E) :
    ∑ n ∈ Ioc (K * (M + 1) - 1) (K * (M + 1) - 1 + (K * N + 1 : ℕ)),
      (if (K : ℤ) ∣ n then g (n / K) else 0) = ∑ m ∈ Ioc M (M + (N + 1 : ℕ)), g m := by
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  rw [← sum_filter]
  refine sum_nbij' (fun n => n / K) (fun m => K * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_filter, mem_Ioc] at hn
    obtain ⟨⟨h1, h2⟩, c, rfl⟩ := hn
    rw [Int.mul_ediv_cancel_left _ hK'.ne', mem_Ioc]
    push_cast at h2 ⊢
    constructor <;> nlinarith
  · intro m hm
    rw [mem_Ioc] at hm
    rw [mem_filter, mem_Ioc]
    push_cast at hm ⊢
    exact ⟨⟨by nlinarith, by nlinarith⟩, dvd_mul_right _ _⟩
  · intro n hn
    exact Int.mul_ediv_cancel' (mem_filter.1 hn).2
  · intro m _
    exact Int.mul_ediv_cancel_left _ hK'.ne'
  · intro n _
    rfl

/-- The sharp large sieve for real representatives. Cohen's trick: apply the bound with constant
`N + δ⁻¹` to the `K`-fold covering of the points and let `K → ∞`. -/
private lemma sum_norm_sq_le {ι : Type*} [Fintype ι] (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : Pairwise fun r s => δ ≤ ‖((x r - x s : ℝ) : UnitAddCircle)‖) (M : ℤ) (N : ℕ)
    (a : ℤ → ℂ) :
    ∑ r, ‖∑ n ∈ Ioc M (M + N), a n * e (n * x r)‖ ^ 2 ≤
      (N - 1 + δ⁻¹) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  classical
  obtain _ | N := N
  · simp
  set S := ∑ r, ‖∑ n ∈ Ioc M (M + (N + 1 : ℕ)), a n * e (n * x r)‖ ^ 2 with hS
  set A := ∑ n ∈ Ioc M (M + (N + 1 : ℕ)), ‖a n‖ ^ 2 with hA
  have key (k : ℕ) : S ≤ (N + δ⁻¹) * A + 1 / ((k : ℝ) + 1) * A := by
    set K : ℕ := k + 1 with hK
    have hKpos : 0 < K := Nat.succ_pos k
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hKpos
    have hKz : (K : ℤ) ≠ 0 := by exact_mod_cast hKpos.ne'
    have hsep : Pairwise fun p q : ι × Fin K =>
        δ / K ≤ ‖(((x p.1 + (p.2 : ℕ)) / K - (x q.1 + (q.2 : ℕ)) / K : ℝ) : UnitAddCircle)‖ := by
      rintro ⟨r, i⟩ ⟨s, j⟩ hne
      simp only
      rw [UnitAddCircle.norm_eq]
      set z := (x r + (i : ℕ)) / K - (x s + (j : ℕ)) / K with hz
      have hzK : z - round z =
          (x r - x s - ((K * round z - ((i : ℕ) - (j : ℕ)) : ℤ) : ℝ)) / K := by
        rw [eq_div_iff hK0.ne', sub_mul, hz, sub_mul, div_mul_cancel₀ _ hK0.ne',
          div_mul_cancel₀ _ hK0.ne']
        push_cast
        ring
      rw [hzK, abs_div, abs_of_pos hK0]
      gcongr
      by_cases hrs : r = s
      · subst hrs
        have hij : (i : ℕ) ≠ j := fun h => hne (by rw [Fin.ext h])
        have hne0 : (K * round z - ((i : ℕ) - (j : ℕ)) : ℤ) ≠ 0 := by
          intro h0
          have hdvd : (K : ℤ) ∣ ((i : ℕ) : ℤ) - (j : ℕ) := ⟨round z, by linarith⟩
          have hi := i.2
          have hj := j.2
          exact hij (by
            have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
            omega)
        rw [sub_self, zero_sub, abs_neg]
        exact hδ1.trans (by exact_mod_cast Int.one_le_abs hne0)
      · refine (hx hrs).trans ?_
        rw [UnitAddCircle.norm_eq]
        exact round_le _ _
    have h := sum_norm_sq_le_add (fun p : ι × Fin K => (x p.1 + (p.2 : ℕ)) / K)
      (div_pos hδ hK0) hsep
      (K * (M + 1) - 1) (K * N + 1) (fun n => if (K : ℤ) ∣ n then a (n / K) else 0)
    have hR : ∑ n ∈ Ioc (K * (M + 1) - 1) (K * (M + 1) - 1 + (K * N + 1 : ℕ)),
        ‖(if (K : ℤ) ∣ n then a (n / K) else 0 : ℂ)‖ ^ 2 = A := by
      rw [hA, ← sum_dilate hKpos M N fun n => ‖a n‖ ^ 2]
      refine sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    have hL (r : ι) (i : Fin K) :
        ∑ n ∈ Ioc (K * (M + 1) - 1) (K * (M + 1) - 1 + (K * N + 1 : ℕ)),
          (if (K : ℤ) ∣ n then a (n / K) else 0) * e (n * ((x r + (i : ℕ)) / K)) =
        ∑ n ∈ Ioc M (M + (N + 1 : ℕ)), a n * e (n * x r) := by
      rw [← sum_dilate hKpos M N fun n => a n * e (n * x r)]
      refine sum_congr rfl fun n _ => ?_
      split_ifs with hd
      · obtain ⟨c, rfl⟩ := hd
        rw [Int.mul_ediv_cancel_left _ hKz]
        congr 1
        have : ((K * c : ℤ) : ℝ) * ((x r + (i : ℕ)) / K) = c * x r + ((c * (i : ℕ) : ℤ) : ℝ) := by
          push_cast
          field_simp
        rw [this, e_add, e_intCast, mul_one]
      · simp
    rw [hR] at h
    simp only [Fintype.sum_prod_type, hL, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum] at h
    have h' : (K : ℝ) * S ≤ K * ((N + δ⁻¹) * A + 1 / K * A) := by
      refine h.trans_eq ?_
      push_cast
      field_simp
      ring
    have h'' := le_of_mul_le_mul_left h' hK0
    rwa [hK, Nat.cast_add_one] at h''
  have hlim : Tendsto (fun k : ℕ => (N + δ⁻¹) * A + 1 / ((k : ℝ) + 1) * A) atTop
      (𝓝 ((N + δ⁻¹) * A + 0 * A)) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const A)
  have := ge_of_tendsto' hlim key
  simpa using this

/-- **The additive large sieve** with the sharp constant `N - 1 + δ⁻¹` (Montgomery–Vaughan,
Selberg), for finitely many points of the circle that are pairwise at distance at least `δ ≤ 1`.
The hypothesis `δ ≤ 1` is automatic when there are at least two points. -/
theorem additive_large_sieve {ι : Type*} (T : Finset ι) (x : ι → UnitAddCircle) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : (T : Set ι).Pairwise fun r s => δ ≤ ‖x r - x s‖)
    (M : ℤ) (N : ℕ) (a : ℤ → ℂ) :
    ∑ r ∈ T, ‖∑ n ∈ Ioc M (M + N), a n * fourier n (x r)‖ ^ 2 ≤
      (N - 1 + δ⁻¹) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  choose y hy using fun r => QuotientAddGroup.mk_surjective (x r)
  have hfourier (n : ℤ) (r : ι) : (fourier n (x r) : ℂ) = e (n * y r) := by
    rw [← hy r]
    refine (fourier_coe_apply (T := 1)).trans ?_
    rw [e]
    congr 1
    push_cast
    ring
  have := sum_norm_sq_le (fun r : T => y r) hδ hδ1 (fun r s hrs => by
    have h : δ ≤ ‖x r - x s‖ := hx r.2 s.2 (Subtype.coe_injective.ne hrs)
    change δ ≤ ‖((y r - y s : ℝ) : UnitAddCircle)‖
    rwa [AddCircle.coe_sub, show ((y r : ℝ) : UnitAddCircle) = x r from hy r,
      show ((y s : ℝ) : UnitAddCircle) = x s from hy s]) M N a
  rw [← sum_coe_sort T]
  simpa only [hfourier] using this

end TruthMines.Core.NumberTheory.Analytic.LargeSieve
