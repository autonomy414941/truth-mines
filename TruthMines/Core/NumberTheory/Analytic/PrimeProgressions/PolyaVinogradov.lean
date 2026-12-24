module

public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Multiplicative
public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.ReciprocalSums
import Mathlib.Algebra.BigOperators.Module

/-!
# Pólya–Vinogradov inequality

The primitive-character estimate follows from the exact Gauss transform and the existing
reciprocal-sum bound at rational frequencies. The conductor must exceed one; the primitive
character of conductor one is handled separately in prime mean-value applications.

Reference: Davenport, *Multiplicative Number Theory*, the Pólya–Vinogradov inequality.
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Finset
open scoped FourierTransform

private theorem rational_circle_norm_ge {a q : ℕ} (ha : 0 < a) (haq : a < q) :
    1 / (q : ℝ) ≤ ‖((a / q : ℝ) : UnitAddCircle)‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast ha.trans haq
  let m := round (a / q : ℝ)
  have hn : (a : ℤ) - m * q ≠ 0 := by
    intro h
    have hd : (q : ℤ) ∣ (a : ℤ) := ⟨m, by linarith⟩
    have hd' : q ∣ a := by exact_mod_cast hd
    exact (not_le_of_gt haq) (Nat.le_of_dvd ha hd')
  have habs : (1 : ℝ) ≤ |(((a : ℤ) - m * q : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  have heq : (a : ℝ) / q - m = (((a : ℤ) - m * q : ℤ) : ℝ) / q := by
    push_cast
    field_simp
  rw [UnitAddCircle.norm_eq, ← show m = round (a / q : ℝ) from rfl, heq,
    abs_div, abs_of_pos hq]
  exact div_le_div_of_nonneg_right habs hq.le

private theorem rational_recipBound_le {a q : ℕ} (ha : 0 < a) (haq : a < q)
    {M : ℝ} :
    recipBound M (a / q) ≤ recipBound q (a / q) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast ha.trans haq
  have hnorm := rational_circle_norm_ge ha haq
  have hpos : 0 < ‖((a / q : ℝ) : UnitAddCircle)‖ :=
    (div_pos one_pos hq).trans_le hnorm
  rw [recipBound_eq_min hq.le hpos, min_eq_right]
  · exact recipBound_le_inv M hpos
  · rw [div_le_iff₀ (by positivity)]
    have h := (div_le_iff₀ hq).mp hnorm
    nlinarith

private theorem stdAddChar_nat_mul_eq {q : ℕ} [NeZero q] (n a : ℕ) :
    ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q)) = (𝐞 ((a / q : ℝ) * n) : ℂ) := by
  rw [← Nat.cast_mul, ← Int.cast_natCast, ZMod.stdAddChar_coe, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

private theorem gauss_fourier_interval {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (A B : ℕ) :
    gaussSum χ⁻¹ ZMod.stdAddChar * (∑ n ∈ Ioc A B, χ (n : ZMod q)) =
      ∑ a : (ZMod q)ˣ, χ⁻¹ (a : ZMod q) *
        ∑ n ∈ Ioc A B, ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q)) := by
  have hinv : (χ⁻¹).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hχ
  calc
    _ = ∑ n ∈ Ioc A B, gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod q)) := by
      rw [mul_sum]
      exact sum_congr rfl fun n _ => by
        rw [gaussSum_mulShift_of_isPrimitive _ hinv, inv_inv, mul_comm]
    _ = ∑ a : ZMod q, χ⁻¹ a *
        ∑ n ∈ Ioc A B, ZMod.stdAddChar ((n : ZMod q) * a) := by
      simp only [gaussSum, AddChar.mulShift_apply, mul_sum]
      rw [sum_comm]
    _ = _ := LargeSieve.sum_zmod_eq_sum_units_of_nonunit_zero
      (fun a ha => by rw [(χ⁻¹).map_nonunit ha, zero_mul])

private theorem unit_recip_sum_le {q : ℕ} [NeZero q] (hq : 1 < q) :
    ∑ a : (ZMod q)ˣ, recipBound q ((a : ZMod q).val / q) ≤
      12 * q * (1 + Real.log q) := by
  classical
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hsum :
      (∑ a : (ZMod q)ˣ, recipBound q ((a : ZMod q).val / q)) =
      ∑ b ∈ range q with b.Coprime q, recipBound q (b / q) := by
    refine sum_nbij (fun a => (a : ZMod q).val)
      (fun a _ => ?_) (fun a _ b _ hab => ?_) (fun b hb => ?_) (fun a _ => rfl)
    · exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime a⟩
    · exact Units.ext (ZMod.val_injective q hab)
    · rw [mem_coe, mem_filter, mem_range] at hb
      exact ⟨ZMod.unitOfCoprime b hb.2, by simp, by
        simp [ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt hb.1]⟩
  have hs : (range q).filter (fun b => b.Coprime q) ⊆ Ioc 0 q := by
    intro b hb
    rw [mem_filter, mem_range] at hb
    refine mem_Ioc.mpr ⟨?_, hb.1.le⟩
    by_contra! hn
    have hb0 : b = 0 := by omega
    subst b
    have : q = 1 := by simpa [Nat.coprime_zero_left] using hb.2
    omega
  rw [hsum]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => recipBound_nonneg (by positivity) _)).trans ?_
  have h := sum_recipBound_le (q := q) (a := 1) (α := 1 / q)
    (by omega) (isCoprime_one_left) (by norm_num) (M := q) (by positivity) 0 q
  simp only [add_zero] at h
  have heq : ∀ b : ℕ, (1 / (q : ℝ)) * b = b / q := fun b => by ring
  simp only [heq] at h
  refine h.trans ?_
  have hql : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  rw [show 2 * (q : ℝ) / q = 2 by field_simp]
  nlinarith

/-- **Pólya–Vinogradov inequality:** a primitive complex Dirichlet character of conductor
greater than one has interval sums bounded by an absolute constant times the square root
of the conductor times one plus its logarithm, uniformly in both endpoints. -/
theorem norm_primitive_character_interval_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 1 < q) (A B : ℕ) :
    ‖∑ n ∈ Ioc A B, χ (n : ZMod q)‖ ≤ 12 * Real.sqrt q * (1 + Real.log q) := by
  classical
  let _ : Fact (1 < q) := ⟨hq⟩
  have hinv : (χ⁻¹).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hχ
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hg : ‖gaussSum χ⁻¹ (ZMod.stdAddChar (N := q))‖ = Real.sqrt q := by
    rw [← Real.sqrt_sq (norm_nonneg _), LargeSieve.norm_gaussSum_sq hinv]
  have hb :
      Real.sqrt q * ‖∑ n ∈ Ioc A B, χ (n : ZMod q)‖ ≤
        12 * q * (1 + Real.log q) := by
    rw [← hg, ← norm_mul, gauss_fourier_interval χ hχ]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => ?_).trans (unit_recip_sum_le hq))
    rw [norm_mul]
    have hu : ‖χ⁻¹ (a : ZMod q)‖ = 1 := (χ⁻¹).unit_norm_eq_one a
    rw [hu, one_mul]
    have ha : 0 < (a : ZMod q).val := by
      apply Nat.pos_of_ne_zero
      exact fun hz => a.ne_zero ((ZMod.val_eq_zero _).mp hz)
    have haq := ZMod.val_lt (a : ZMod q)
    have hF :
        (∑ n ∈ Ioc A B, ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q))) =
        ∑ n ∈ Ioc A B, (𝐞 (((a : ZMod q).val / q : ℝ) * n) : ℂ) := by
      refine sum_congr rfl fun n _ => ?_
      calc
        _ = ZMod.stdAddChar ((n : ZMod q) * (((a : ZMod q).val : ℕ) : ZMod q)) := by
          rw [ZMod.natCast_zmod_val]
        _ = _ := stdAddChar_nat_mul_eq n (a : ZMod q).val
    rw [hF]
    exact (norm_sum_fourierChar_le _ A B).trans (rational_recipBound_le ha haq)
  refine (le_of_mul_le_mul_left ?_ (Real.sqrt_pos.mpr hqr))
  calc
    _ ≤ 12 * q * (1 + Real.log q) := hb
    _ = 12 * (Real.sqrt q * Real.sqrt q) * (1 + Real.log q) := by
      rw [Real.mul_self_sqrt hqr.le]
    _ = Real.sqrt q * (12 * Real.sqrt q * (1 + Real.log q)) := by ring


private theorem log_differences_sum (B : ℕ) :
    ∑ i ∈ range B, (Real.log (i + 2 : ℕ) - Real.log (i + 1 : ℕ)) =
      Real.log (B + 1 : ℕ) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ, ih]
    ring

/-- Log-weighted character sums, as used in Vaughan's identity. -/
theorem norm_primitive_character_log_sum_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 1 < q) (B : ℕ) :
    ‖∑ n ∈ Ioc 0 B, (Real.log n : ℂ) * χ (n : ZMod q)‖ ≤
      24 * Real.sqrt q * (1 + Real.log q) * Real.log B := by
  classical
  by_cases hB : B = 0
  · simp [hB]
  let P := 12 * Real.sqrt q * (1 + Real.log q)
  have hprefix (t : ℕ) :
      ‖∑ i ∈ range t, χ ((i+1 : ℕ) : ZMod q)‖ ≤ P := by
    rw [range_eq_Ico, sum_Ico_add' (fun i : ℕ => χ (i : ZMod q)) 0 t 1,
      Ico_add_one_add_one_eq_Ioc]
    exact norm_primitive_character_interval_le χ hχ hq 0 t
  have hparts := sum_range_by_parts
    (fun i : ℕ => (Real.log (i + 1 : ℕ) : ℂ))
    (fun i : ℕ => χ ((i + 1 : ℕ) : ZMod q)) B
  simp only [smul_eq_mul, show B - 1 + 1 = B by omega] at hparts
  rw [← Ico_add_one_add_one_eq_Ioc,
    ← sum_Ico_add' (fun n : ℕ => (Real.log n : ℂ) * χ (n : ZMod q)) 0 B 1,
    ← range_eq_Ico, hparts]
  have hlog : 0 ≤ Real.log B := Real.log_natCast_nonneg B
  calc
    _ ≤ ‖(Real.log B : ℂ) * ∑ i ∈ range B, χ ((i+1 : ℕ) : ZMod q)‖ +
          ‖∑ i ∈ range (B-1), ((Real.log (i+1+1 : ℕ) : ℂ) -
            (Real.log (i+1 : ℕ) : ℂ)) * ∑ j ∈ range (i+1), χ ((j+1 : ℕ) : ZMod q)‖ := by
      exact norm_sub_le _ _
    _ ≤ Real.log B * P +
          ∑ i ∈ range (B-1), (Real.log (i+2 : ℕ) - Real.log (i+1 : ℕ)) * P := by
      apply add_le_add
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
        exact mul_le_mul_of_nonneg_left (hprefix B) hlog
      · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        have hd : 0 ≤ Real.log (i+2 : ℕ) - Real.log (i+1 : ℕ) :=
          sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast (show i+1 ≤ i+2 by omega)))
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
        exact mul_le_mul_of_nonneg_left (hprefix (i+1)) hd
    _ = _ := by
      rw [← sum_mul, log_differences_sum, show B-1+1=B by omega]
      dsimp [P]
      ring

end TruthMines.Core.NumberTheory.Analytic
