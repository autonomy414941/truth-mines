/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Actions
public import TruthMines.Results.TripleProductBasic.Average
public import TruthMines.Results.TripleProductBasic.Statement.HarishChandra
import Mathlib.Tactic.FinCases

/-!
# Logarithmic weights and the lower block average
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

/-!
## A common logarithmic upper bound on all frames
-/

section

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace HC

@[expose] public def sigma (x : Base) : ℝ :=
  1 + x.mass * Real.log (v.asIdeal.absNorm : ℝ)

/-- Rapid decay on the integral frame after reinserting the physical
Plücker density. The constant becomes one at a threshold independent
of the place, the field and all six auxiliary weights. -/
@[expose] public def rapid (cutoff : ℕ → ℝ) (f : Section v) : Prop :=
  ∀ D : ℕ, ∃ C : ℝ, 0 < C ∧ (cutoff D ≤ rootQ v → C = 1) ∧
    ∀ x w y d, rootQ v ^ (-(∑ i, (x.κ i : ℤ))) * ‖f x w y d‖ * sigma v x ^ D ≤
      C * xi v x y

end HC

end

/-!
## Uniformity with respect to the residue field

Polynomials in log S can be absorbed into S beyond a threshold
depending only on the chosen degree. At fixed S ordinary geometric
decay absorbs the degree of the shell polynomial.
-/

section

open Filter Topology

namespace HC

@[expose] public def cost (D : ℕ) (S : ℝ) : ℝ :=
  profileConstant * 961 ^ (46+D) * (1 + 2 * Real.log S) ^ D

private lemma large_places (D : ℕ) :
    ∀ᶠ S in atTop, cost D S * 2 ^ (46+D) ≤ S := by
  have hpos := zero_lt_one.trans_le constant_one
  let A : ℝ := profileConstant * 961 ^ (46+D) * 3 ^ D * 2 ^ (46+D)
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 D one_ne_zero).const_mul A
  simp only [one_mul,add_zero,mul_zero] at ht
  filter_upwards [ht.eventually_le_const zero_lt_one,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0]
    with S hs hl hS
  have he : A * Real.log S ^ D ≤ S := by
    rwa [← mul_div_assoc,div_le_iff₀ hS,one_mul] at hs
  apply le_trans _ he
  calc
    _ ≤ profileConstant * (961 : ℝ) ^ (46+D) * (3 * Real.log S) ^ D * 2 ^ (46+D) := by
      have hlog : 0 ≤ Real.log S := zero_le_one.trans hl
      unfold cost
      gcongr
      linarith
    _ = _ := by
      unfold A
      rw [mul_pow,← mul_assoc,mul_assoc _ (Real.log S ^ D),mul_comm (Real.log S ^ D),← mul_assoc]

private lemma all_large (D : ℕ) {S : ℝ} (hS : 1 < S)
    (hc : cost D S * 2 ^ (46+D) ≤ S) (n : ℕ) (hn : 1 ≤ n) :
    cost D S * (n : ℝ) ^ (46+D) ≤ S ^ n := by
  have hl := Real.log_nonneg hS.le
  have hp : 1 ≤ cost D S := by
    unfold cost
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le constant_one (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have h₂ : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (@Nat.lt_two_pow_self n).le
  have hw : cost D S ≤ cost D S ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ hp hn
  calc
    _ ≤ cost D S ^ n * ((2 : ℝ) ^ n) ^ (46+D) := by gcongr
    _ = (cost D S * 2 ^ (46+D)) ^ n := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm n]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hp) (by positivity)) hc _

public lemma uniform_cost :
    ∃ cutoff : ℕ → ℝ, ∀ D : ℕ, ∀ S : ℝ, 1 < S →
      ∃ C : ℝ, 1 ≤ C ∧ (cutoff D ≤ S → C = 1) ∧
        ∀ n : ℕ, 1 ≤ n → cost D S * (n : ℝ) ^ (46+D) ≤ C * S ^ n := by
  choose cutoff hcut using fun D => eventually_atTop.mp (large_places D)
  refine ⟨cutoff,?_⟩
  intro D S hS
  by_cases h : cutoff D ≤ S
  · exact ⟨1,le_rfl,fun _ => rfl,fun n hn => by
      rw [one_mul]; exact all_large D hS (hcut D S h) n hn⟩
  have hp := zero_lt_one.trans hS
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one (46+D)
    (inv_pos.mpr hp).le (inv_lt_one_of_one_lt₀ hS)).const_mul (cost D S)
  obtain ⟨C,hC⟩ := ht.bddAbove_range
  refine ⟨max 1 C,le_max_left _ _,fun hn => (h hn).elim,?_⟩
  intro n _
  have hb : cost D S * ((n : ℝ) ^ (46+D) * S⁻¹ ^ n) ≤ C := hC ⟨n,rfl⟩
  rw [inv_pow,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (pow_pos hp n)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos hp _).le)

end HC

end

/-!
## Norms in the GL₂ block

Multiplication by an integral compact factor on either side
preserves the bound on all four entries.
-/

section

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

variable {v}

open IsUltrametricDist

namespace HC

variable (v)

private lemma lower_apply (m : ℤ) (y : LocalField v) :
    (lowerMatrix v m y).val = !![1,y * power v m; 0,power v m] := by
  change Matrix.transvection (0 : Fin 2) 1 y *
    Matrix.diagonal (fun i : Fin 2 => (![1,v.uniformizer ^ m] i).val) = _
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [Matrix.transvection,power]

public lemma lower_det (m : ℤ) (y : LocalField v) :
    ‖(lowerMatrix v m y).val.det‖ = v.step ^ (-m) := by
  rw [lower_apply,Matrix.det_fin_two]
  simpa using norm_power v m

variable {v} {m : ℤ} {J : ℕ} {y : LocalField v}

private lemma entries (hm : m ≤ J) (hy : ‖y‖ ≤ v.step ^ J) (i j : Fin 2) :
    ‖(lowerMatrix v m y).val i j‖ ≤ v.step ^ ((J : ℤ)-m) := by
  have he := zpow_pos v.step_pos ((J : ℤ)-m)
  rw [lower_apply]
  fin_cases i <;> fin_cases j
  · change ‖(1 : LocalField v)‖ ≤ _
    rw [norm_one]
    exact one_le_zpow₀ v.one_lt_step.le (sub_nonneg.mpr hm)
  · change ‖y * power v m‖ ≤ _
    rw [norm_mul,norm_power,sub_eq_add_neg,zpow_add₀ v.step_pos.ne',zpow_natCast]
    exact mul_le_mul_of_nonneg_right hy (zpow_pos v.step_pos _).le
  · exact (norm_zero (E := LocalField v)).le.trans he.le
  · change ‖power v m‖ ≤ _
    rw [norm_power,step_cmp]; omega

public lemma rotated_bound (hm : m ≤ J) (hy : ‖y‖ ≤ v.step ^ J)
    (k u : ↥(finitePlaceIntegralSubgroup 2 v)) (i j : Fin 2) :
    ‖(k.val * lowerMatrix v m y * u.val).val i j‖ ≤ v.step ^ ((J : ℤ)-m) := by
  have he := zpow_pos v.step_pos ((J : ℤ)-m)
  rw [Units.val_mul,Matrix.mul_apply]
  apply norm_sum_le_of_forall_le_of_nonneg he.le
  intro l _
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _)
    (finitePlaceIntegralEntryNorm v u.property l j)).trans
  rw [Units.val_mul,Matrix.mul_apply]
  apply norm_sum_le_of_forall_le_of_nonneg he.le
  intro a _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (finitePlaceIntegralEntryNorm v k.property i a)).trans (entries hm hy a l)

end HC

end

/-!
## A lower bound for the rank-two spherical integrand

For kM = bu the two diagonal orders of b sum to the determinant
order. The entry bound controls the second order from below.
-/

section

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

variable {v}

open IsUltrametricDist

namespace HC

variable (v)

private lemma spherical_borel (b : ↥(finitePlaceBorel 2 v))
    (k : ↥(finitePlaceIntegralSubgroup 2 v)) :
    spherical v (b.val * k.val) =
      rootQ v ^ (v.ord (upperBorelDiagonal 2 b 1) - v.ord (upperBorelDiagonal 2 b 0)) := by
  have he : unramifiedBorelCharacter v (1 : Fin 2 → ℂˣ) b = 1 := by
    simp [unramifiedBorelCharacter]
  have hp : positiveRootPairs 2 = {(0,1)} := by decide
  rw [spherical,normalizedSphericalVector_apply,normalizedUnramifiedCharacter,
    MonoidHom.mul_apply,he,one_mul,borelHalfModulus_eq_zpow,positiveRootOrderSum,hp,
    sum_singleton,Units.val_zpow_eq_zpow_val,norm_zpow]
  change ‖(rootQ v : ℂ)‖ ^ _ = _
  rw [Complex.norm_of_nonneg (zero_lt_one.trans (rootQ_pos v)).le]

private lemma borel_entry (b : ↥(finitePlaceBorel 2 v)) (i : Fin 2) :
    ‖b.val.val i i‖ = v.step ^ (-v.ord (upperBorelDiagonal 2 b i)) :=
  v.norm_eq (upperBorelDiagonal 2 b i)

private lemma borel_det (b : ↥(finitePlaceBorel 2 v)) :
    ‖b.val.val.det‖ =
      v.step ^ (-v.ord (upperBorelDiagonal 2 b 0) + -v.ord (upperBorelDiagonal 2 b 1)) := by
  have hl : b.val.val 1 0 = 0 := b.property.1 (by decide : (0 : Fin 2) < 1)
  rw [Matrix.det_fin_two,hl,mul_zero,sub_zero,norm_mul,borel_entry,borel_entry,
    ← zpow_add₀ v.step_pos.ne']

variable {v} {m : ℤ} {J : ℕ} {y : LocalField v}

public lemma rotated_spherical (hm : m ≤ J) (hy : ‖y‖ ≤ v.step ^ J)
    (k : ↥(finitePlaceIntegralSubgroup 2 v)) :
    rootQ v ^ (m - 2 * J) ≤ spherical v (k.val * lowerMatrix v m y) := by
  obtain ⟨⟨b,u⟩,he⟩ := borelIntegralFactor v (k.val * lowerMatrix v m y)
  change k.val * lowerMatrix v m y = b.val * u.val at he
  have hb := rotated_bound hm hy k u⁻¹ 1 1
  rw [he,Subgroup.coe_inv,mul_inv_cancel_right,borel_entry,step_cmp] at hb
  have hd := congrArg (fun a : FinitePlaceGL 2 v => ‖a.val.det‖) he
  simp only [Units.val_mul,Matrix.det_mul,norm_mul,finitePlaceIntegralSubgroup_norm_det v k.property,
    finitePlaceIntegralSubgroup_norm_det v u.property,one_mul,mul_one,lower_det,borel_det] at hd
  have ho := (zpow_right_strictMono₀ v.one_lt_step).injective hd
  rw [he,spherical_borel]
  exact zpow_le_zpow_right₀ (rootQ_pos v).le (by omega)

end HC

end

end TruthMines.Results.TripleProductBasic
