/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Height
public import TruthMines.Results.TripleProductBasic.ProfileBounds
public import TruthMines.Results.TripleProductBasic.Statement.Physical

/-!
# Rapid decay in matrix and tensor coordinates
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Comparison with the actual spherical averages

A uniform pointwise lower bound survives averaging with unit
compact volume. The product is compared to the exponential gauge
at the least widths containing the three lower-root coordinates.
-/

section

variable {v}

open IsUltrametricDist

namespace HC

private lemma lower_xi {m : ℤ} {J : ℕ} {y : LocalField v} (hm : m ≤ J)
    (hy : ‖y‖ ≤ v.step ^ J) :
    rootQ v ^ (m-2*J) ≤ xiTwo v (lowerMatrix v m y) := by
  let g := lowerMatrix v m y
  have hc : Continuous (fun k => spherical v (k * g)) :=
    ((UnramifiedSphericalSpace.continuous_valueAt v 1
      (normalizedSphericalVector v (1 : Fin 2 → ℂˣ))).comp (continuous_mul_const g)).norm
  have hi := hc.continuousOn.integrableOn_compact (μ := finitePlaceSphericalHaar 2 v)
    (finitePlaceIntegralSubgroup_isCompact 2 v)
  have h := setIntegral_ge_of_const_le (c := rootQ v ^ (m-2*J))
    (finitePlaceIntegralSubgroup_isOpen 2 v).measurableSet
    (by rw [finitePlaceSphericalHaar_unitMass]; exact ENNReal.one_ne_top)
    (fun k hk => rotated_spherical hm hy ⟨k,hk⟩) hi
  rwa [Measure.real,finitePlaceSphericalHaar_unitMass,ENNReal.toReal_one,one_smul] at h

private lemma at_width {x : Base} {y : Triple v} (i : B)
    (hy : ‖y i * power v (x.b i)‖ ≤ 1) :
    rootQ v ^ ((x.b i : ℤ) - x.a i - 2 * width v x y i) ≤
      xiTwo v (lowerMatrix v ((x.b i : ℤ) - x.a i) (y i)) := by
  have he : {j : ℕ | x.b i ≤ x.a i + j ∧ ‖y i‖ ≤ v.step ^ j}.Nonempty := by
    refine ⟨x.b i,by omega,?_⟩
    rwa [norm_mul,norm_power,zpow_neg,← div_eq_mul_inv,zpow_natCast,
      div_le_iff₀ (pow_pos v.step_pos _),one_mul] at hy
  have h : x.b i ≤ x.a i + width v x y i ∧ ‖y i‖ ≤ v.step ^ width v x y i :=
    Nat.sInf_mem he
  exact lower_xi (by omega) h.2

public lemma lower {x : Base} {y : Triple v} (hy : ∀ i, ‖y i * power v (x.b i)‖ ≤ 1) :
    rootQ v ^ (gauge v x y - ∑ i, (x.κ i : ℤ)) ≤ xi v x y := by
  apply Real.le_sqrt_of_sq_le
  have h (i : B) := at_width (x := x) (y := y) i (hy i)
  apply le_trans _ (mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun i _ => (zpow_pos (root_positive v) _).le) (fun i _ => h i))
    (zpow_pos (root_positive v) _).le)
  apply le_of_eq
  rw [sq,Fin.prod_univ_three]
  simp only [← zpow_add₀ (root_positive v).ne']
  congr 1
  simp only [gauge,Base.mass,Fin.sum_univ_three,Nat.cast_add]
  ring

end HC

end

/-!
## Paying for all logarithmic powers

The integer saving n is positive and controls the total geometric
order by 960n. Thus the polynomial cost depends on just n and the
logarithm of the residue cardinality.
-/

section

variable {v}

open IsUltrametricDist

namespace HC

variable (v)

public lemma sigma_formula (x : Base) :
    sigma v x = 1 + x.mass * (2 * Real.log (rootQ v)) := by
  have he : (v.asIdeal.absNorm : ℝ) = rootQ v ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  rw [sigma,he,Real.log_pow,Nat.cast_ofNat]

public lemma sigma_pos (x : Base) : 0 < sigma v x := by
  have ht := Real.log_nonneg (rootQ_pos v).le
  rw [sigma_formula]
  positivity

public lemma price (x : Base) (D : ℕ) :
    profileConstant * (1 + (x.mass : ℝ)) ^ 46 * sigma v x ^ D ≤ cost D (rootQ v) *
      (((x.mass / 960 + 1 : ℕ) : ℝ) ^ (46+D)) := by
  let n := x.mass / 960 + 1
  have hl := Real.log_nonneg (rootQ_pos v).le
  have hn : 1 + (x.mass : ℝ) ≤ 961 * (n : ℝ) := by
    exact_mod_cast (show 1 + x.mass ≤ 961*n by unfold n; omega)
  have he : sigma v x ≤ (961 * n) * (1 + 2 * Real.log (rootQ v)) := by
    rw [sigma_formula]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (by positivity))
    nlinarith [Nat.cast_nonneg (α := ℝ) x.mass]
  calc
    _ ≤ profileConstant * (961 * (n : ℝ)) ^ 46 * ((961 * (n : ℝ)) * (1 + 2 * Real.log (rootQ v))) ^ D := by
      have hpos := zero_lt_one.trans_le constant_one
      have := sigma_pos v x
      gcongr
    _ = _ := by
      change _ = cost D (rootQ v) * (n : ℝ) ^ (46+D)
      unfold cost
      rw [mul_pow _ _ D,← mul_assoc, mul_assoc (profileConstant : ℝ),← pow_add, mul_pow _ _ (46+D)]
      rw [← mul_assoc,mul_assoc, mul_comm ((n : ℝ) ^ (46+D)),← mul_assoc]

variable {v} {f : Section v}

public lemma positive_order (hf : decay v f) (D : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hc : ∀ n : ℕ, 1 ≤ n → cost D (rootQ v) * (n : ℝ) ^ (46+D) ≤ C * rootQ v ^ n)
    {x : Base} {y : Triple v} (w : Angles v) (d : LocalField v) (hx : 0 < x.mass)
    (hy : ∀ i, ‖y i * power v (x.b i)‖ ≤ 1) :
    rootQ v ^ (-(∑ i, (x.κ i : ℤ))) * ‖f x w y d‖ * sigma v x ^ D ≤ C * xi v x y := by
  let n := x.mass / 960 + 1
  have h₁ := hf x w y d hx
  have h₂ := (price v x D).trans (hc n (Nat.succ_pos _))
  have h₃ := lower (x := x) (y := y) hy
  have hp := root_positive v
  have hs := sigma_pos v x
  let k := ∑ i, (x.κ i : ℤ)
  let e := gauge v x y
  let R := rootQ v
  calc
    _ ≤ R ^ (-k) * (profileConstant * (1 + (x.mass : ℝ)) ^ 46 * R ^ (e - n)) * sigma v x ^ D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (zpow_pos hp _).le)
        (pow_pos hs D).le
    _ = (profileConstant * (1 + (x.mass : ℝ)) ^ 46 * sigma v x ^ D) * R ^ (-k) * R ^ (e - n) := by
      ring
    _ ≤ (C * R ^ n) * R ^ (-k) * R ^ (e - n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (zpow_pos hp _).le)
        (zpow_pos hp _).le
    _ = C * R ^ (e - k) := by
      rw [mul_assoc,mul_assoc,← zpow_natCast,← zpow_add₀ hp.ne',← zpow_add₀ hp.ne']
      congr 2
      omega
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hC)

end HC

end

/-!
## Uniform rapid decrease including the integral orbit

On the zero order the physical value is exactly one and the
spherical majorant is at least one. Off it the extra integer
saving pays for the uniform constant.
-/

section

variable {v}

open IsUltrametricDist

namespace HC

public lemma zero_mass {x : Base} (hx : x.mass = 0) (hi : x.integral) :
    x = ⟨0,0,0,0⟩ := by
  have hz (i : B) : x.κ i + x.T i ≤ 0 :=
    (single_le_sum (f := fun j => x.κ j + x.T j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      hx.le
  have ht : x.T = 0 := funext fun i => Nat.eq_zero_of_le_zero
    ((Nat.le_add_left _ _).trans (hz i))
  have hk : x.κ = 0 := funext fun i => Nat.eq_zero_of_le_zero
    ((Nat.le_add_right _ _).trans (hz i))
  have ha : x.a = 0 := by
    funext i
    have h := hi i
    rw [ht,Pi.zero_apply] at h
    rw [Pi.zero_apply]; omega
  have hb : x.b = 0 := by
    funext i
    have h := hi i
    rw [ht,Pi.zero_apply] at h
    rw [Pi.zero_apply]; omega
  change Base.mk x.T x.κ x.a x.b = _
  rw [ht,hk,ha,hb]

private lemma zero_order {f : Section v} (hs : standard v f) (D : ℕ) {C : ℝ} (hC : 1 ≤ C)
    {x : Base} {w : Angles v} {y : Triple v} {d : LocalField v}
    (hx : x.mass = 0) (hi : x.integral) (hd : ‖d‖ ≤ 1)
    (hy : ∀ i, ‖y i * power v (x.b i)‖ ≤ 1) :
    rootQ v ^ (-(∑ i, (x.κ i : ℤ))) * ‖f x w y d‖ * sigma v x ^ D ≤ C * xi v x y := by
  have ht := lower (x := x) (y := y) hy
  have he := zero_mass hx hi
  have hk : ∑ i, (x.κ i : ℤ) = 0 := by simp [he]
  have h₁ (i : B) : ‖y i‖ ≤ 1 := by simpa [he,power] using hy i
  have hw (i : B) : width v x y i = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Nat.sInf_le ⟨by simp [he],by simpa using h₁ i⟩
  have hg : gauge v x y = 0 := by simp [gauge,hx,hw,show x.a = 0 by rw [he],
    show x.b = 0 by rw [he]]
  rw [hk,hg,sub_zero,zpow_zero] at ht
  have hf : f x w y d = 1 := he ▸ hs w y d h₁ hd
  rw [hk,neg_zero,zpow_zero,hf,norm_one,sigma,hx,Nat.cast_zero,zero_mul,add_zero,one_pow,
    one_mul,one_mul]
  exact one_le_mul_of_one_le_of_one_le hC ht

public lemma rapid_bound : ∃ cutoff : ℕ → ℝ,
    ∀ (K : Type) [Field K] [NumberField K] (v : FinPlace K) (f : Section v),
      supported v f → standard v f → decay v f → rapid v cutoff f := by
  obtain ⟨cutoff,hcut⟩ := uniform_cost
  refine ⟨cutoff,?_⟩
  intro K _ _ v f hs ht hd D
  obtain ⟨C,hC,h₁,h₂⟩ := hcut D _ (rootQ_pos v)
  have hp := zero_lt_one.trans_le hC
  refine ⟨C,hp,h₁,?_⟩
  intro x w y d
  by_cases hf : f x w y d = 0
  · rw [hf,norm_zero,mul_zero,zero_mul]
    exact mul_nonneg hp.le (Real.sqrt_nonneg _)
  obtain ⟨hi,hu,hy⟩ := hs x w y d hf
  rcases Nat.eq_zero_or_pos x.mass with hx|hx
  · exact zero_order ht D hC hx hi hu hy
  · exact positive_order hd D hC h₂ w d hx hy

end HC

end

/-!
## The logarithmic height on all matrix frames

The integral row and entry bounds pay for the inverse off-diagonal
and the quotient coordinate d / [c] as well as both diagonal bounds.
-/

section

variable {v}

namespace Geometry

variable {x : Base} {y : Triple v} {d : LocalField v}

private lemma mass_at (x : Base) (i : B) : x.T i ≤ x.mass := by
  have h : x.κ i + x.T i ≤ x.mass :=
    single_le_sum (f := fun j => x.κ j + x.T j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

private lemma bottom (hx : x.integral) (hy : ∀ i, ‖y i * power v (x.b i)‖ ≤ 1) :
    lowerLevel v x y ≤ x.mass := by
  apply Finset.sup_le
  intro i _
  have h := hy i
  have hu : depth v (y i) ≤ x.b i := by
    apply Nat.sInf_le
    change ‖y i‖ ≤ v.step ^ x.b i
    rwa [norm_mul,norm_power,zpow_neg,← div_eq_mul_inv,zpow_natCast,
      div_le_iff₀ (pow_pos v.step_pos _),one_mul] at h
  have hw : depth v (y i * power v ((x.b i : ℤ) - x.a i)) ≤ x.a i := by
    apply Nat.sInf_le
    change ‖y i * power v ((x.b i : ℤ) - x.a i)‖ ≤ v.step ^ x.a i
    rw [norm_mul,norm_power,neg_sub,sub_eq_add_neg,zpow_add₀ v.step_pos.ne',
      mul_comm (v.step ^ (x.a i : ℤ)),← mul_assoc,zpow_natCast]
    rw [norm_mul,norm_power] at h
    exact mul_le_of_le_one_left (pow_pos v.step_pos _).le h
  have := hx i
  have := mass_at x i
  omega

private lemma row (x : Base) (w : Angles v) (hd : ‖d‖ ≤ 1) :
    rowLevel v x w d ≤ x.mass := by
  have hk : (∑ i, x.κ i) ≤ x.mass := sum_le_sum fun i _ => Nat.le_add_right _ _
  refine max_le (Finset.sup_le fun i _ => mass_at x i) (max_le hk (le_trans ?_ hk))
  apply Nat.sInf_le
  change ‖d / ∏ i, fiber v x w i‖ ≤ v.step ^ ∑ i, x.κ i
  rw [norm_div,norm_prod]
  simp only [norm_fiber,zpow_neg,zpow_natCast,prod_inv_distrib,prod_pow_eq_pow_sum,
    div_inv_eq_mul]
  exact mul_le_of_le_one_left (pow_pos v.step_pos _).le hd

variable (v)

private lemma log_pos :
    0 ≤ Real.log (v.asIdeal.absNorm : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)

private lemma factor_pos (n : ℕ) : 0 ≤ heightAt v n := by
  have := log_pos v
  unfold heightAt
  positivity

public lemma height_nonneg (x : Base) (w : Angles v) (y : Triple v) (d : LocalField v) :
    0 ≤ height v x w y d :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (factor_pos v _) (factor_pos v _))
    (factor_pos v _)) (factor_pos v _)) (factor_pos v _)

variable {v}

public lemma height_le (hx : x.integral) (w : Angles v)
    (hy : ∀ i, ‖y i * power v (x.b i)‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    height v x w y d ≤ HC.sigma v x ^ 5 := by
  have hl (i : B) : 2 * x.a i + x.b i ≤ x.mass := (hx i).trans (mass_at x i)
  have he {n : ℕ} (hn : n ≤ x.mass) : heightAt v n ≤ HC.sigma v x :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (log_pos v))
  have hs := (HC.sigma_pos v x).le
  have step {a : ℝ} {j n : ℕ} (ha : a ≤ HC.sigma v x ^ j) (hn : n ≤ x.mass) :
      a * heightAt v n ≤ HC.sigma v x ^ (j+1) := by
    rw [pow_succ]
    exact mul_le_mul ha (he hn) (factor_pos v n) (pow_nonneg hs _)
  refine step ?_ (row x w hd)
  refine step ?_ (bottom hx hy)
  refine step ?_ (Finset.sup_le fun i _ => show x.a i ≤ x.mass by have := hl i; omega)
  refine step ?_ (Finset.sup_le fun i _ =>
    show ((x.a i : ℤ) - x.b i).natAbs ≤ x.mass by have := hl i; omega)
  rw [pow_one]
  exact he (Finset.sup_le fun i _ => hl i)

end Geometry

end

end TruthMines.Results.TripleProductBasic
