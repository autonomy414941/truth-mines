module

public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.HilbertInequality
public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Multiplicative
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Montgomery–Vaughan mean value estimate

The line Hilbert inequality controls the off-diagonal part of the integral of
the squared modulus of a finite exponential sum. Orthogonality of the native
Dirichlet characters then gives a fixed-conductor mean value estimate, using
logarithmic frequency separation within each residue class.

Reference: H. L. Montgomery and R. C. Vaughan, "Hilbert's inequality",
J. London Math. Soc. (2) 8 (1974), 73–82.
-/

@[expose] public section

open Complex ComplexConjugate MeasureTheory Finset

namespace TruthMines.Core.NumberTheory.Analytic.DirichletMoments

open LargeSieve

/-- The separated-frequency mean value theorem with the two endpoint
Hilbert forms. The frequency set may be arbitrary and finite. -/
theorem exponential_mean_square_le {ι : Type*} [Fintype ι] (y : ι → ℝ)
    {δ U : ℝ} (hδ : 0 < δ) (hU : 0 ≤ U)
    (hy : Pairwise fun r s => δ ≤ |y r - y s|) (a : ι → ℂ) :
    (∫ t in Set.Icc (-U) U, ‖∑ r, a r * exp ((y r : ℂ) * I * (t : ℂ))‖ ^ 2) ≤
      (2 * U + 2 * Real.pi / δ) * ∑ r, ‖a r‖ ^ 2 := by
  classical
  let u (t : ℝ) (r : ι) : ℂ := a r * exp ((y r : ℂ) * I * (t : ℂ))
  let H (t : ℝ) : ℂ := ∑ r, ∑ s, u t r * conj (u t s) / ((y r - y s : ℝ) : ℂ)
  have hu (t : ℝ) (r : ι) : ‖u t r‖ = ‖a r‖ := by
    simp [u, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hcross (t : ℝ) (r s : ι) : u t r * conj (u t s) =
      (a r * conj (a s)) * exp (((y r - y s : ℝ) : ℂ) * I * (t : ℂ)) := by
    simp only [u, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    calc _ = (a r * conj (a s)) *
        (exp ((y r : ℂ) * I * (t : ℂ)) * exp ((y s : ℂ) * (-I) * (t : ℂ))) := by ring
      _ = _ := by
        rw [← Complex.exp_add]
        have he : (y r : ℂ) * I * (t : ℂ) + (y s : ℂ) * (-I) * (t : ℂ) =
            ((y r - y s : ℝ) : ℂ) * I * (t : ℂ) := by push_cast; ring
        rw [he]
  have hpt (t : ℝ) : ((‖∑ r, u t r‖ ^ 2 : ℝ) : ℂ) =
      ∑ r, ∑ s, (a r * conj (a s)) *
        exp (((y r - y s : ℝ) : ℂ) * I * (t : ℂ)) := by
    push_cast
    rw [← Complex.mul_conj', map_sum, sum_mul_sum]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by
      simpa only [ofReal_sub] using hcross t r s
  have hi (r s : ι) : (∫ t in -U..U, (a r * conj (a s)) *
      exp (((y r - y s : ℝ) : ℂ) * I * (t : ℂ))) =
      (if r = s then ((2 * U * ‖a r‖ ^ 2 : ℝ) : ℂ) else 0) +
       (u U r * conj (u U s) / ((y r - y s : ℝ) : ℂ) -
        u (-U) r * conj (u (-U) s) / ((y r - y s : ℝ) : ℂ)) / I := by
    by_cases hrs : r = s
    · subst s
      simp only [sub_self, ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
        div_zero, sub_self, zero_div, add_zero]
      rw [intervalIntegral.integral_const, Complex.mul_conj']
      push_cast
      simp [Algebra.smul_def, mul_assoc]
      ring
    · have hd : ((y r - y s : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (abs_pos.mp (hδ.trans_le (hy hrs)))
      rw [intervalIntegral.integral_const_mul,
        integral_exp_mul_complex (mul_ne_zero hd Complex.I_ne_zero)]
      simp only [ite_eq_right hrs, zero_add, hcross]
      field_simp [hd, Complex.I_ne_zero]
  have hI : ((∫ t in Set.Icc (-U) U, ‖∑ r, u t r‖ ^ 2 : ℝ) : ℂ) =
      ((2 * U * ∑ r, ‖a r‖ ^ 2 : ℝ) : ℂ) + (H U - H (-U)) / I := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -U ≤ U),
      ← intervalIntegral.integral_ofReal]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum]
    · calc _ = ∑ r, ∑ s, (∫ t in -U..U, (a r * conj (a s)) *
            exp (((y r - y s : ℝ) : ℂ) * I * (t : ℂ))) := by
            refine sum_congr rfl fun r _ => ?_
            rw [intervalIntegral.integral_finsetSum]
            intro s _
            exact (by fun_prop : Continuous fun t : ℝ => (a r * conj (a s)) *
              exp (((y r - y s : ℝ) : ℂ) * I * (t : ℂ))).intervalIntegrable _ _
          _ = _ := by
            simp only [hi, sum_add_distrib, ← sum_div, sum_sub_distrib, sum_ite_eq,
              mem_univ, ite_true, H]
            push_cast
            rw [mul_sum]
    · intro r _
      exact (by fun_prop : Continuous fun t : ℝ => ∑ s, (a r * conj (a s)) *
              exp (((y r - y s : ℝ) : ℂ) * I * (t : ℂ))).intervalIntegrable _ _
  have hH (t : ℝ) : ‖H t‖ ≤ Real.pi / δ * ∑ r, ‖a r‖ ^ 2 := by
    simpa only [H, hu] using norm_sum_div_sub_le y hδ hy (u t)
  change (∫ t in Set.Icc (-U) U, ‖∑ r, u t r‖ ^ 2) ≤ _
  have he : (∫ t in Set.Icc (-U) U, ‖∑ r, u t r‖ ^ 2) =
      2 * U * ∑ r, ‖a r‖ ^ 2 + ((H U - H (-U)) / I).re := by
    simpa only [ofReal_re, add_re] using congrArg Complex.re hI
  rw [he]
  have hb := (Complex.re_le_norm ((H U - H (-U)) / I)).trans
    (show ‖(H U - H (-U)) / I‖ ≤ ‖H U‖ + ‖H (-U)‖ by
      rw [norm_div, Complex.norm_I, div_one]
      exact norm_sub_le _ _)
  calc _ ≤ 2 * U * ∑ r, ‖a r‖ ^ 2 +
        (Real.pi / δ * ∑ r, ‖a r‖ ^ 2) + (Real.pi / δ * ∑ r, ‖a r‖ ^ 2) := by
          linarith only [hb, hH U, hH (-U)]
    _ = _ := by ring


private theorem log_gap_of_residue {q M n m : ℕ} [NeZero q]
    (hn : 0 < n) (hnm : n < m) (hm : m ≤ M)
    (hr : (n : ZMod q) = (m : ZMod q)) :
    (q : ℝ) / M ≤ Real.log m - Real.log n := by
  have hd : q ∣ m - n := (Nat.modEq_iff_dvd' hnm.le).mp
    ((ZMod.natCast_eq_natCast_iff n m q).mp hr)
  have hdn : q ≤ m - n := Nat.le_of_dvd (Nat.sub_pos_of_lt hnm) hd
  have hdc : (q : ℝ) ≤ (m : ℝ) - n := by
    have h : (q : ℝ) ≤ ((m - n : ℕ) : ℝ) := by exact_mod_cast hdn
    rwa [Nat.cast_sub hnm.le] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hn.trans hnm
  have hM' : (0 : ℝ) < M := by exact_mod_cast (hn.trans hnm).trans_le hm
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn' hm')
  rw [Real.log_div hn'.ne' hm'.ne'] at hlog
  calc (q : ℝ) / M ≤ ((m : ℝ) - n) / M := div_le_div_of_nonneg_right hdc hM'.le
    _ ≤ ((m : ℝ) - n) / m := by
      apply div_le_div_of_nonneg_left (by linarith) hm'
      exact_mod_cast hm
    _ ≤ Real.log m - Real.log n := by
      rw [sub_div, div_self hm'.ne']
      linarith

open Classical in
/-- A Dirichlet polynomial with arbitrary finite support below M has mean
square at one modulus bounded by the conductor times the separated-frequency
estimate. The shift v is arbitrary, including shifts depending on an
independent integration variable. -/
theorem dirichlet_polynomial_mean_square_le {q : ℕ} [NeZero q] {M : ℕ}
    (hM : 0 < M) (S : Finset ℕ) (hS : S ⊆ Icc 1 M) (a : ℕ → ℂ)
    {U : ℝ} (hU : 0 ≤ U) (v : ℝ) :
    (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ∫ t in Set.Icc (-U) U, ‖∑ n ∈ S, a n * χ (n : ZMod q) *
        exp ((-(Real.log n) : ℝ) * I * ((t + v : ℝ) : ℂ))‖ ^ 2) ≤
      (q.totient : ℝ) * (2 * U + 2 * Real.pi * M / q) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  classical
  let b (n : ℕ) : ℂ := a n * exp ((-(Real.log n) : ℝ) * I * (v : ℂ))
  let R (r : ZMod q) : Finset ℕ := S.filter (fun n => (n : ZMod q) = r)
  let F (r : ZMod q) (t : ℝ) : ℂ :=
    ∑ n ∈ R r, b n * exp ((-(Real.log n) : ℝ) * I * (t : ℂ))
  let P (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
    ∑ n ∈ S, a n * χ (n : ZMod q) * exp ((-(Real.log n) : ℝ) * I * ((t + v : ℝ) : ℂ))
  have hb (n : ℕ) : ‖b n‖ = ‖a n‖ := by
    have he : ((-(Real.log n) : ℝ) : ℂ) * I * (v : ℂ) =
        ((-(Real.log n) * v : ℝ) : ℂ) * I := by push_cast; ring
    dsimp only [b]
    rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hP (χ : DirichletCharacter ℂ q) (t : ℝ) :
      P χ t = ∑ r : (ZMod q)ˣ, χ r * F r t := by
    calc
      P χ t = ∑ n ∈ S, χ (n : ZMod q) *
        (b n * exp ((-(Real.log n) : ℝ) * I * (t : ℂ))) := by
        refine sum_congr rfl fun n _ => ?_
        unfold b
        have he : ((-(Real.log n) : ℝ) : ℂ) * I * ((t + v : ℝ) : ℂ) =
            ((-(Real.log n) : ℝ) : ℂ) * I * (v : ℂ) +
            ((-(Real.log n) : ℝ) : ℂ) * I * (t : ℂ) := by push_cast; ring
        rw [he, Complex.exp_add]
        ring
      _ = ∑ r : ZMod q, χ r * F r t := by
        unfold F R
        simp only [mul_sum, sum_filter, mul_ite, mul_zero]
        rw [sum_comm]
        exact sum_congr rfl fun n _ => by simp
      _ = _ := sum_zmod_eq_sum_units_of_nonunit_zero
        (fun r hr => by rw [χ.map_nonunit hr, zero_mul])
  have hF (r : ZMod q) : Continuous (fun t : ℝ => ‖F r t‖ ^ 2) := by
    unfold F
    fun_prop
  have hPc (χ : DirichletCharacter ℂ q) : Continuous (fun t : ℝ => ‖P χ t‖ ^ 2) := by
    unfold P
    fun_prop
  have hq' : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hmean (r : ZMod q) :
      (∫ t in Set.Icc (-U) U, ‖F r t‖ ^ 2) ≤
        (2 * U + 2 * Real.pi * M / q) * ∑ n ∈ R r, ‖a n‖ ^ 2 := by
    have hsep : Pairwise fun n m : ↥(R r) =>
        (q : ℝ) / M ≤ |-(Real.log (n : ℕ)) - -(Real.log (m : ℕ))| := by
      intro n m hne
      have hn := (mem_filter.mp n.property)
      have hm := (mem_filter.mp m.property)
      have hnr := mem_Icc.mp (hS hn.1)
      have hmr := mem_Icc.mp (hS hm.1)
      have hne' : (n : ℕ) ≠ (m : ℕ) := fun h => hne (Subtype.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have hh := log_gap_of_residue (by omega : 0 < (n : ℕ)) hlt hmr.2 (hn.2.trans hm.2.symm)
        have he : -(Real.log (n : ℕ)) - -(Real.log (m : ℕ)) =
            Real.log (m : ℕ) - Real.log (n : ℕ) := by ring
        rw [he]
        exact hh.trans (le_abs_self _)
      · have hh := log_gap_of_residue (by omega : 0 < (m : ℕ)) hlt hnr.2 (hm.2.trans hn.2.symm)
        have he : -(Real.log (n : ℕ)) - -(Real.log (m : ℕ)) =
            -(Real.log (n : ℕ) - Real.log (m : ℕ)) := by ring
        rw [he, abs_neg]
        exact hh.trans (le_abs_self _)
    have heq : 2 * Real.pi / ((q : ℝ) / M) = 2 * Real.pi * M / q := by
      field_simp
    have h := exponential_mean_square_le (fun n : ↥(R r) => -(Real.log (n : ℕ)))
      (div_pos hq' hM') hU hsep (fun n => b (n : ℕ))
    rw [heq] at h
    have hFs (t : ℝ) : (∑ n : ↥(R r), b (n : ℕ) *
        exp ((-(Real.log (n : ℕ)) : ℝ) * I * (t : ℂ))) = F r t :=
      sum_coe_sort (R r) (fun n : ℕ => b n * exp ((-(Real.log n) : ℝ) * I * (t : ℂ)))
    have hEs : (∑ n : ↥(R r), ‖b (n : ℕ)‖ ^ 2) = ∑ n ∈ R r, ‖a n‖ ^ 2 := by
      simp only [hb]
      exact sum_coe_sort (R r) (fun n : ℕ => ‖a n‖ ^ 2)
    simp_rw [hFs, hEs] at h
    exact h
  have henergy :
      (∑ r : (ZMod q)ˣ, ∑ n ∈ R (r : ZMod q), ‖a n‖ ^ 2) ≤ ∑ n ∈ S, ‖a n‖ ^ 2 := by
    calc _ ≤ ∑ r : ZMod q, ∑ n ∈ R r, ‖a n‖ ^ 2 := by
          refine sum_le_sum_of_injOn (fun r : (ZMod q)ˣ => (r : ZMod q))
            Units.val_injective.injOn (by simp) (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
      _ = _ := by
        unfold R
        simp only [sum_filter]
        rw [sum_comm]
        exact sum_congr rfl fun n _ => by simp
  change (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ∫ t in Set.Icc (-U) U, ‖P χ t‖ ^ 2) ≤ _
  calc _ ≤ ∑ χ : DirichletCharacter ℂ q, ∫ t in Set.Icc (-U) U, ‖P χ t‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun χ _ _ => integral_nonneg (fun t => sq_nonneg _))
    _ = ∫ t in Set.Icc (-U) U, ∑ χ : DirichletCharacter ℂ q, ‖P χ t‖ ^ 2 := by
      symm
      exact integral_finsetSum _ (fun χ _ => (hPc χ).continuousOn.integrableOn_Icc)
    _ = ∫ t in Set.Icc (-U) U, (q.totient : ℝ) * ∑ r : (ZMod q)ˣ, ‖F r t‖ ^ 2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        simp_rw [hP]
        exact dirichlet_character_parseval_units (fun r => F r t)
    _ = (q.totient : ℝ) * ∑ r : (ZMod q)ˣ, ∫ t in Set.Icc (-U) U, ‖F r t‖ ^ 2 := by
      rw [integral_const_mul, integral_finsetSum]
      exact fun r _ => (hF r).continuousOn.integrableOn_Icc
    _ ≤ (q.totient : ℝ) * ∑ r : (ZMod q)ˣ,
        (2 * U + 2 * Real.pi * M / q) * ∑ n ∈ R (r : ZMod q), ‖a n‖ ^ 2 := by
      gcongr
      exact hmean _
    _ = (q.totient : ℝ) * (2 * U + 2 * Real.pi * M / q) *
        ∑ r : (ZMod q)ˣ, ∑ n ∈ R (r : ZMod q), ‖a n‖ ^ 2 := by
      rw [← mul_sum, mul_assoc]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy (by positivity)

end TruthMines.Core.NumberTheory.Analytic.DirichletMoments
