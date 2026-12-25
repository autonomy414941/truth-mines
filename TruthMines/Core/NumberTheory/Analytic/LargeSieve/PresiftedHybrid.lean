module

public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Presifted
public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.HybridSeries

/-! # The hybrid pre-sifted large sieve

Gallagher's logarithmic conductor weights survive the Fourier-window transfer from
intervals to height-averaged Dirichlet polynomials. Compare Thorner–Zaman, arXiv:2208.11123v4,
Corollary 5.2. The constant here is absolute rather than numerically optimized.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.LargeSieve

open MeasureTheory Set Hybrid
open scoped BigOperators SchwartzMap FourierTransform Classical

private theorem presifted_packed_sieve (S : Finset ℕ) (J M Q : ℕ)
    (hI : ∀ n ∈ S, J ≤ n ∧ n < J+M) (a : ℕ → ℂ)
    (ha : ∀ n ∈ S, a n ≠ 0 → ∀ m : ℕ, 1 ≤ m → m ≤ Q → n.Coprime m) :
    (∑ q ∈ Finset.Icc 1 Q, Real.log ((Q:ℝ)/q) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2) ≤
      ((M:ℝ)-1+(Q:ℝ)^2) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  let b : ℤ → ℂ := fun z => if z.toNat ∈ S then a z.toNat else 0
  have hsupport (z : ℤ) (hz : z ∈ Finset.Ioc ((J:ℤ)-1) ((J:ℤ)-1+M)) (hb : b z ≠ 0)
      (m : ℕ) (hm : 1 ≤ m) (hmQ : m ≤ Q) : IsCoprime z (m:ℤ) := by
    have hz0 : 0 ≤ z := by have := (Finset.mem_Ioc.mp hz).1; omega
    have hzS : z.toNat ∈ S := by
      by_contra hn; exact hb (by simp [b,hn])
    have hna : a z.toNat ≠ 0 := by simpa [b,hzS] using hb
    simpa [Int.toNat_of_nonneg hz0] using (ha _ hzS hna m hm hmQ).isCoprime
  exact packed_sieve_of_bound S J M Q hI a (fun q => Real.log ((Q:ℝ)/q))
    (presifted_multiplicative_large_sieve Q ((J:ℤ)-1) M b hsupport)

private theorem presifted_localized_sieve (N Q : ℕ) (x h : ℝ) (hh : 0 < h)
    (hsmall : h ≤ 1) (W : ℝ → ℂ) (hW : ∀ y, 1 ≤ |y| → W y = 0) (a : ℕ → ℂ)
    (ha : ∀ n ∈ Finset.Icc 1 N, a n ≠ 0 → ∀ m : ℕ, 1 ≤ m → m ≤ Q → n.Coprime m) :
    (∑ q ∈ Finset.Icc 1 Q, Real.log ((Q:ℝ)/q) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ Finset.Icc 1 N, a n * W ((x - Real.log n) / h) * χ (n : ZMod q)‖ ^ 2) ≤
      ∑ n ∈ Finset.Icc 1 N, (2 * Real.exp 2 * n * h + (Q:ℝ)^2 + 2) *
        ‖a n * W ((x - Real.log n) / h)‖ ^ 2 := by
  apply localized_sieve_of_packed_bound N Q x h hh hsmall W hW a
    (fun q => Real.log ((Q:ℝ)/q))
  intro S J M hS hI
  exact presifted_packed_sieve S J M Q hI
    (fun n => a n * W ((x-Real.log n)/h))
    (fun n hn hw m hm hmQ => ha n (hS hn)
      (fun hz => hw (by simp [hz])) m hm hmQ)

private theorem conductor_weight_nonneg {Q q : ℕ} (hq : q ∈ Finset.Icc 1 Q) :
    0 ≤ Real.log ((Q:ℝ)/q) := by
  apply Real.log_nonneg
  have hq0 : (0:ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
  apply (one_le_div hq0).mpr
  exact_mod_cast (Finset.mem_Icc.mp hq).2

private theorem presifted_hybrid_fourier :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ a : ℕ → ℂ,
      (∀ n ∈ Finset.Icc 1 N, a n ≠ 0 → ∀ m : ℕ, 1 ≤ m → m ≤ Q → n.Coprime m) →
      (∑ q ∈ Finset.Icc 1 Q, Real.log ((Q:ℝ)/q) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
          a n * χ (n : ZMod q) * (Real.fourierChar (-(Real.log n * t)) : ℂ)‖ ^ 2) ≤
        C * ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + (Q:ℝ)^2 * T) * ‖a n‖ ^ 2 := by
  obtain ⟨c,W,hc,hW,hWlower⟩ := exists_window
  let K : ℝ := ∫ x : ℝ, ‖W x‖ ^ 2
  let D := 2 * Real.exp 2
  have hK : 0 ≤ K := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨(K+1)*(D+3)/c^2,by positivity,?_⟩
  intro N Q hQ T hT a ha
  have hh : 0 < T⁻¹ := inv_pos.mpr (by linarith)
  let w := fun q : ℕ => Real.log ((Q:ℝ)/q)
  let B := fun n : ℕ => D*n*T⁻¹ + (Q:ℝ)^2 + 2
  have hsmall : T⁻¹ ≤ 1 := (inv_le_one₀ (by linarith : 0 < T)).mpr hT
  have hhT : T⁻¹*T ≤ 1 := by rw [inv_mul_cancel₀ (by linarith : T ≠ 0)]
  have hb := density_integrated_localized_of_bound N Q W T⁻¹ hh a w B
      (fun _ hq => conductor_weight_nonneg hq)
      (fun x => presifted_localized_sieve N Q x T⁻¹ hh hsmall W hW a ha)
  have hhbound := density_hybrid_window_of_bound N Q W c T⁻¹ T hc hh hhT hWlower a w B
    (fun _ hq => conductor_weight_nonneg hq) hb
  change T⁻¹^2*c^2 * _ ≤ T⁻¹*K * ∑ n ∈ Finset.Icc 1 N, B n * ‖a n‖^2 at hhbound
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hh 2) (pow_pos hc 2))
  refine hhbound.trans ?_
  have hT0 : T ≠ 0 := by linarith
  have hc0 : c ≠ 0 := hc.ne'
  have hr (n : ℕ) : T * B n ≤ (D+3) * (n + (Q:ℝ)^2*T) := by
    dsimp [B]
    have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    have hQ2 : 1 ≤ (Q:ℝ)^2 := by nlinarith
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have heq : T * (D*n*T⁻¹ + (Q:ℝ)^2+2) = D*n + T*((Q:ℝ)^2+2) := by field_simp; ring
    rw [heq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hQ2) (show 0 ≤ T by linarith),
      mul_nonneg hD (show 0 ≤ (Q:ℝ)^2 * T by positivity),Nat.cast_nonneg (α := ℝ) n]
  rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have hnn : 0 ≤ (D+3)*(n+(Q:ℝ)^2*T) := by positivity
  have hE := mul_le_mul_of_nonneg_left (hr n) hK
  have hE' := hE.trans (mul_le_mul_of_nonneg_right (show K ≤ K+1 by linarith) hnn)
  have he := mul_le_mul_of_nonneg_right hE' (sq_nonneg ‖a n‖)
  apply (le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hT0))
  convert he using 1 <;> field_simp [hT0,hc0]

/-- Gallagher's continuous hybrid pre-sifted large sieve for finite Dirichlet polynomials.
The logarithmic conductor weight is exact; the absolute constant is not optimized. -/
theorem presifted_hybrid_large_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ a : ℕ → ℂ,
      (∀ n ∈ Finset.Icc 1 N, a n ≠ 0 → ∀ m : ℕ, 1 ≤ m → m ≤ Q → n.Coprime m) →
      (∑ q ∈ Finset.Icc 1 Q, Real.log ((Q:ℝ)/q) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
          a n * χ (n : ZMod q) * (n : ℂ)^(-(t:ℂ)*Complex.I)‖ ^ 2) ≤
        C * ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + (Q:ℝ)^2 * T) * ‖a n‖ ^ 2 := by
  obtain ⟨C,hC,h⟩ := presifted_hybrid_fourier
  refine ⟨2*Real.pi*C,by positivity,?_⟩
  intro N Q hQ T hT a ha
  have hk : 0 ≤ 2*Real.pi := by positivity
  have h' := mul_le_mul_of_nonneg_left (h N Q hQ T hT a ha) hk
  rw [← mul_assoc] at h'
  refine le_trans ?_ h'
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    rw [mul_left_comm (2*Real.pi)]
    apply mul_le_mul_of_nonneg_left _ (conductor_weight_nonneg hq)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro χ _
    exact height_rescale (by linarith) N (fun n => a n * χ (n : ZMod q))


/-- The finite hybrid inequality with its customary small-prime-free support hypothesis. -/
theorem presifted_hybrid_large_sieve_prime_free :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ a : ℕ → ℂ,
      (∀ n ∈ Finset.Icc 1 N, a n ≠ 0 → ∀ p : ℕ, p.Prime → p ≤ Q → ¬p ∣ n) →
      (∑ q ∈ Finset.Icc 1 Q, Real.log ((Q:ℝ)/q) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
          a n * χ (n : ZMod q) * (n : ℂ)^(-(t:ℂ)*Complex.I)‖ ^ 2) ≤
        C * ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + (Q:ℝ)^2 * T) * ‖a n‖ ^ 2 := by
  obtain ⟨C,hC,h⟩ := presifted_hybrid_large_sieve
  refine ⟨C,hC,?_⟩
  intro N Q hQ T hT a ha
  exact h N Q hQ T hT a (fun n hn hna m hm hmQ =>
    (isCoprime_of_no_small_prime_dvd
      (fun p hp hpQ hpn => ha n hn hna p hp hpQ (by exact_mod_cast hpn)) hm hmQ).natCoprime)

/-- **Gallagher's hybrid pre-sifted large sieve for genuine Dirichlet series.**
The coefficients are absolutely summable and have no prime factor at most Q in their
positive-index support. The logarithmic conductor weight and the n+Q²T energy are
retained even when weighted square energy is infinite. -/
theorem presifted_hybrid_large_sieve_LSeries :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T → ∀ a : ℕ → ℂ,
      (Summable fun n => ‖a n‖) →
      (∀ n : ℕ, 1 ≤ n → a n ≠ 0 → ∀ p : ℕ, p.Prime → p ≤ Q → ¬p ∣ n) →
      ENNReal.ofReal (∑ q ∈ Finset.Icc 1 Q, Real.log ((Q:ℝ)/q) *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ∫ t in Icc (-T) T, ‖LSeries (fun n => a n * χ (n : ZMod q)) (t * Complex.I)‖ ^ 2) ≤
        ENNReal.ofReal C * ∑' n : ℕ, if n = 0 then 0 else
          ENNReal.ofReal (((n:ℝ)+(Q:ℝ)^2*T) * ‖a n‖ ^ 2) := by
  obtain ⟨C,hC,h⟩ := presifted_hybrid_large_sieve_prime_free
  refine ⟨C,hC,?_⟩
  intro Q hQ T hT a ha hrough
  have hT0 : 0 ≤ T := by linarith
  exact hybrid_LSeries_of_polynomial_bound Q T a ha
    (fun q => Real.log ((Q:ℝ)/q)) (fun n => (n:ℝ)+(Q:ℝ)^2*T)
    (fun _ => by positivity) C hC.le
    (fun N => h N Q hQ T hT a (fun n hn => hrough n (Finset.mem_Icc.mp hn).1))


/-- The unweighted prime-free hybrid estimate at two conductor cutoffs. Increasing the
sifting cutoff from Q to Z>Q saves the factor log(Z/Q). This is the usual direct input
to logarithm-free zero detection. -/
theorem presifted_hybrid_large_sieve_unweighted :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q Z : ℕ, 1 ≤ Q → Q < Z → ∀ T : ℝ, 1 ≤ T →
      ∀ a : ℕ → ℂ,
        (∀ n ∈ Finset.Icc 1 N, a n ≠ 0 → ∀ p : ℕ, p.Prime → p ≤ Z → ¬p ∣ n) →
        (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
            a n * χ (n : ZMod q) * (n : ℂ)^(-(t:ℂ)*Complex.I)‖ ^ 2) ≤
          C / Real.log ((Z:ℝ)/Q) *
            ∑ n ∈ Finset.Icc 1 N, ((n:ℝ)+(Z:ℝ)^2*T) * ‖a n‖ ^ 2 := by
  obtain ⟨C,hC,h⟩ := presifted_hybrid_large_sieve_prime_free
  refine ⟨C,hC,?_⟩
  intro N Q Z hQ hQZ T hT a ha
  let F := fun q : ℕ => ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
      a n * χ (n : ZMod q) * (n : ℂ)^(-(t:ℂ)*Complex.I)‖ ^ 2
  have hF (q : ℕ) : 0 ≤ F q := Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
  have hqR : (0:ℝ) < Q := by exact_mod_cast hQ
  have hZR : (0:ℝ) < Z := by exact_mod_cast hQ.trans hQZ.le
  have hzR : (Q:ℝ) < Z := by exact_mod_cast hQZ
  let K := Real.log ((Z:ℝ)/Q)
  have hK : 0 < K := Real.log_pos ((one_lt_div₀ hqR).mpr hzR)
  change (∑ q ∈ Finset.Icc 1 Q,F q) ≤ C/K * _
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hK).mpr
  rw [mul_comm _ K,Finset.mul_sum]
  calc _
      ≤ ∑ q ∈ Finset.Icc 1 Q, Real.log ((Z:ℝ)/q) * F q := by
        apply Finset.sum_le_sum
        intro q hq
        have hq0 : (0:ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
        apply mul_le_mul_of_nonneg_right _ (hF q)
        exact Real.log_le_log (div_pos hZR hqR)
          (div_le_div_of_nonneg_left hZR.le hq0 (by exact_mod_cast (Finset.mem_Icc.mp hq).2))
    _ ≤ ∑ q ∈ Finset.Icc 1 Z, Real.log ((Z:ℝ)/q) * F q := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun q hq _ => ?_)
        · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1,(Finset.mem_Icc.mp hq).2.trans hQZ.le⟩
        · exact mul_nonneg (conductor_weight_nonneg hq) (hF q)
    _ ≤ _ := h N Z (hQ.trans hQZ.le) T hT a ha

end TruthMines.Core.NumberTheory.Analytic.LargeSieve
