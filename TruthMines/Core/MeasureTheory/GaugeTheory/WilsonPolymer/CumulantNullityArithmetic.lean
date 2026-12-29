module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Eliminate the binary nullity from multiplicative cumulant estimates

The algebraic final step of the nullity-elimination argument is proved
for arbitrary amplification constants. The structural inequalities and
the original coefficient bound are explicit hypotheses, not assumed
as properties of the Wilson cumulant.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

/-- Remove the two binary parameters from the dimension-dependent
coefficient factor. This applies both to the general amplification
constant and to the sharper zero-sixfold case. -/
theorem nullity_factor_elimination {k c Δi Δe : ℕ}
    (hc : 1 ≤ c) (hkc : c ≤ k)
    (hcut : c = 1 ∨ 2*c ≤ Δe)
    (hinside : k = c ∨ k-c+2 ≤ Δi)
    (hΔ : 2 ≤ Δi+Δe)
    {r : ℝ} (hr : 1 ≤ r) :
    (2:ℝ)^(k+1)*r^(k-c) ≤ r⁻¹^2*(2*r)^(Δi+Δe) := by
  have hr0 : 0 < r := by positivity
  have hb : 1 ≤ 2*r := by linarith
  have hbase : (2:ℝ) ≤ 2*r := by linarith
  have hidentity :
      (4:ℝ)*(2*r)^(Δi+Δe-2) = r⁻¹^2*(2*r)^(Δi+Δe) := by
    have hpow : (2*r)^(Δi+Δe) = (2*r)^(Δi+Δe-2)*(2*r)^2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    field_simp
    ring
  rw [← hidentity]
  by_cases heq : k = c
  · subst k
    simp only [Nat.sub_self,pow_zero,mul_one]
    rcases hcut with h1 | h2
    · subst c
      calc
        (2:ℝ)^(1+1) = 4*1 := by norm_num
        _ ≤ (4:ℝ)*(2*r)^(Δi+Δe-2) :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hb) (by norm_num)
    · have hce : c+1 ≤ Δi+Δe := by omega
      calc
        _ ≤ (2:ℝ)^(Δi+Δe) := pow_le_pow_right₀ (by norm_num) hce
        _ = (4:ℝ)*2^(Δi+Δe-2) := by
          calc
            _ = (2:ℝ)^(2+(Δi+Δe-2)) := by congr 1; omega
            _ = _ := by rw [pow_add]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) hbase _) (by norm_num)
  · have hinside' := hinside.resolve_left heq
    have hcomp : (2:ℝ)^(c+1) ≤ 4*(2*r)^Δe := by
      rcases hcut with h1 | h2
      · subst c
        calc
          (2:ℝ)^(1+1) = 4*1 := by norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hb) (by norm_num)
      · calc
          _ ≤ (2:ℝ)^(Δe+2) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = (4:ℝ)*2^Δe := by rw [pow_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by norm_num) hbase _) (by norm_num)
    have hExp : (2:ℝ)^(k+1)*r^(k-c) = 2^(c+1)*(2*r)^(k-c) := by
      have he : c+1+(k-c)=k+1 := by omega
      calc
        _ = (2:ℝ)^(c+1+(k-c))*r^(k-c) := by rw [he]
        _ = _ := by rw [pow_add,mul_pow]; ring
    rw [hExp]
    calc
      _ ≤ (4*(2*r)^Δe)*(2*r)^(k-c) :=
        mul_le_mul_of_nonneg_right hcomp (by positivity)
      _ = 4*(2*r)^(Δe+(k-c)) := by rw [pow_add,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hb (by omega)) (by norm_num)

/-- At zero surplus, the structural inequalities force exactly one
component and one binary degree of freedom. -/
theorem zero_surplus_nullity {k c Δi Δe : ℕ}
    (hc : 1 ≤ c) (_hkc : c ≤ k)
    (hcut : c = 1 ∨ 2*c ≤ Δe)
    (hinside : k = c ∨ k-c+2 ≤ Δi) (hΔ : Δi+Δe = 0) :
    k = 1 ∧ c = 1 := by
  rcases hcut with h1 | h2 <;> rcases hinside with h3 | h4 <;> omega

/-- Scalar transport of a prior actual coefficient estimate, with
the geometry entirely outside the numerical inequality. -/
theorem pure_surplus_from_nullity_bound
    {k c Δi Δe m : ℕ} (hc : 1 ≤ c) (hkc : c ≤ k)
    (hcut : c = 1 ∨ 2*c ≤ Δe)
    (hinside : k = c ∨ k-c+2 ≤ Δi)
    (hΔ : 2 ≤ Δi+Δe) {r x Q C : ℝ}
    (hr : 1 ≤ r) (hx : 0 ≤ x) (hQ : 0 ≤ Q)
    (hC : |C| ≤ (2:ℝ)^(k+1)*r^(k-c)*x^(Δi+Δe)*Q^m) :
    |C| ≤ r⁻¹^2*(2*r*x)^(Δi+Δe)*Q^m := by
  apply hC.trans
  rw [mul_pow]
  have h := nullity_factor_elimination hc hkc hcut hinside hΔ hr
  calc
    _ ≤ (r⁻¹^2*(2*r)^(Δi+Δe))*x^(Δi+Δe)*Q^m := by gcongr
    _ = _ := by ring

/-- The particular prefactor in the universal all-nullity bound. -/
theorem sqrt_two_prefactor : ((1+Real.sqrt 2)⁻¹)^2 = 3-2*Real.sqrt 2 := by
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith

/-- When the kernel dimension is exactly its component count, use the
sharper estimate (2,20^{\Delta/4}) in the fundamental normalization.
The fourth-root form is exact and avoids floating constants. -/
theorem equal_nullity_surplus_bound {c Δ m : ℕ} (hc : 2*c ≤ Δ)
    {Q C : ℝ} (hQ : 0 ≤ Q)
    (hC : |C| ≤ (2:ℝ)^(c+1)*(Real.sqrt (Real.sqrt 5))^Δ*Q^m) :
    |C| ≤ 2*(Real.sqrt (Real.sqrt 20))^Δ*Q^m := by
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h2one : 1 ≤ Real.sqrt 2 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).2
    norm_num
  have hx : 0 ≤ Real.sqrt (Real.sqrt 5) := Real.sqrt_nonneg _
  have hroot : Real.sqrt 2 * Real.sqrt (Real.sqrt 5) = Real.sqrt (Real.sqrt 20) := by
    have hh : Real.sqrt 20 = 2*Real.sqrt 5 := by
      rw [show (20:ℝ) = 4*5 by norm_num,Real.sqrt_mul (by norm_num)]
      rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.sqrt_sq_eq_abs]
      norm_num
    rw [hh,Real.sqrt_mul (by norm_num)]
  have hp : (2:ℝ)^c ≤ (Real.sqrt 2)^Δ := by
    calc
      _ = (Real.sqrt 2)^(2*c) := by rw [pow_mul,h2]
      _ ≤ _ := pow_le_pow_right₀ h2one hc
  apply hC.trans
  rw [← hroot,mul_pow,pow_succ]
  calc
    _ = (2*(2:ℝ)^c)*(Real.sqrt (Real.sqrt 5))^Δ*Q^m := by ring
    _ ≤ (2*(Real.sqrt 2)^Δ)*(Real.sqrt (Real.sqrt 5))^Δ*Q^m := by gcongr
    _ = _ := by ring


/-- The universal numerical bound in terms of the surplus alone, from
the original all-nullity coefficient estimate. -/
theorem fundamental_pure_surplus_bound
    {k c Δi Δe m : ℕ} (hc : 1 ≤ c) (hkc : c ≤ k)
    (hcut : c = 1 ∨ 2*c ≤ Δe)
    (hinside : k = c ∨ k-c+2 ≤ Δi) (hΔ : 4 ≤ Δi+Δe)
    {Q C : ℝ} (hQ : 0 ≤ Q)
    (hC : |C| ≤ (2:ℝ)^(k+1)*(1+Real.sqrt 2)^(k-c) *
      (Real.sqrt (Real.sqrt 5))^(Δi+Δe)*Q^m) :
    |C| ≤ (3-2*Real.sqrt 2) *
      (2*(1+Real.sqrt 2)*Real.sqrt (Real.sqrt 5))^(Δi+Δe)*Q^m := by
  have hr : 1 ≤ 1+Real.sqrt 2 := by linarith [Real.sqrt_nonneg (2:ℝ)]
  have hh := pure_surplus_from_nullity_bound hc hkc hcut hinside (by omega)
    hr (Real.sqrt_nonneg _) hQ hC
  rwa [sqrt_two_prefactor] at hh

/-- The zero-sixfold numerical upgrade, with its own exact prefactor. -/
theorem no_sixfold_pure_surplus_bound
    {k c Δi Δe m : ℕ} (hc : 1 ≤ c) (hkc : c ≤ k)
    (hcut : c = 1 ∨ 2*c ≤ Δe)
    (hinside : k = c ∨ k-c+2 ≤ Δi) (hΔ : 4 ≤ Δi+Δe)
    {Q C : ℝ} (hQ : 0 ≤ Q)
    (hC : |C| ≤ (2:ℝ)^(k+1)*((3+Real.sqrt 17)/4)^(k-c) *
      (363/250:ℝ)^(Δi+Δe)*Q^m) :
    |C| ≤ (((3+Real.sqrt 17)/4)⁻¹)^2 *
      (2*((3+Real.sqrt 17)/4)*(363/250:ℝ))^(Δi+Δe)*Q^m := by
  have hs : 1 ≤ Real.sqrt 17 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hr : 1 ≤ (3+Real.sqrt 17)/4 := by linarith
  exact pure_surplus_from_nullity_bound hc hkc hcut hinside (by omega)
    hr (by norm_num) hQ hC

/-- The exact zero-surplus numerical bound. -/
theorem zero_surplus_coefficient_bound
    {k c Δi Δe m : ℕ} (hc : 1 ≤ c) (hkc : c ≤ k)
    (hcut : c = 1 ∨ 2*c ≤ Δe)
    (hinside : k = c ∨ k-c+2 ≤ Δi) (hΔ : Δi+Δe = 0)
    {r x Q C : ℝ}
    (hC : |C| ≤ (2:ℝ)^(k+1)*r^(k-c)*x^(Δi+Δe)*Q^m) :
    |C| ≤ 4*Q^m := by
  obtain ⟨hk,hc'⟩ := zero_surplus_nullity hc hkc hcut hinside hΔ
  rw [hk,hc',hΔ] at hC
  norm_num at hC
  exact hC

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
