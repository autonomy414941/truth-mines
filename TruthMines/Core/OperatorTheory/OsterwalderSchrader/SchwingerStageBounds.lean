module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecificLimits.Basic

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.AngularArithmetic

/-- Weighted binomial-tail majorant behind the exponential angular
exhaustion in Osterwalder–Schrader II, equations (5.27)–(5.28). -/
theorem binomial_prefix_weight_bound (N k : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (∑ j ∈ Finset.range k, (N.choose j : ℝ)) * r ^ (k-1) ≤ (1+r)^N := by
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ Finset.range k, (N.choose j : ℝ) * r ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr.le hr1 (by omega)) (by positivity)
    _ ≤ ∑ j ∈ Finset.range (max k (N+1)), (N.choose j : ℝ) * r ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (le_max_left _ _)) (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Finset.range (N+1), (N.choose j : ℝ) * r ^ j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
      intro j _ hj
      have hj' : N < j := by
        rw [Finset.mem_range, not_lt] at hj
        omega
      rw [Nat.choose_eq_zero_of_lt hj', Nat.cast_zero, zero_mul]
    _ = (1+r)^N := by
      rw [show (1+r)^N = (r+1)^N by rw [add_comm], add_pow]
      simp [mul_comm]

/-- The normalized binomial prefix is bounded uniformly in the iteration
number by \((1+\sqrt 2)^{k-1}\), with no hidden dependence on the cutoff. -/
theorem angularTail_uniform (N k : ℕ) :
    (∑ j ∈ Finset.range k, (N.choose j : ℝ)) / (Real.sqrt 2)^N ≤ (1+Real.sqrt 2) ^ (k-1) := by
  have hsq : Real.sqrt 2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have h0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : 1 < Real.sqrt 2 := by nlinarith
  have h2 : Real.sqrt 2 ≤ 2 := by nlinarith
  let r := Real.sqrt 2 - 1
  have hr : 0 < r := by dsimp [r]; linarith
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have h := binomial_prefix_weight_bound N k hr hr1
  have hh : 1 + r = Real.sqrt 2 := by dsimp [r]; ring
  rw [hh] at h
  have hx : r * (1+Real.sqrt 2) = 1 := by dsimp [r]; nlinarith
  have hpow : r ^ (k-1) * (1+Real.sqrt 2) ^ (k-1) = 1 := by rw [← mul_pow, hx, one_pow]
  apply (div_le_iff₀ (pow_pos h0 _)).2
  have hp : 0 ≤ (1 + Real.sqrt 2) ^ (k-1) := by positivity
  have hb := mul_le_mul_of_nonneg_right h hp
  rw [mul_assoc, hpow, mul_one] at hb
  simpa only [mul_comm] using hb




open scoped NNReal

/-- The exact mixed-block arithmetic-geometric mean in OS II (6.24):
the weights of the two diagonal normalizations are their relative orders. -/
theorem block_AMGM {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u/(p:ℝ))^p * (v/(q:ℝ))^q ≤ ((u+v)/((p+q:ℕ):ℝ))^(p+q) := by
  let r : ℝ := (p+q:ℕ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  let a : ℝ := u / p
  let b : ℝ := v / q
  have ha : 0 ≤ a := div_nonneg hu hp'.le
  have hb : 0 ≤ b := div_nonneg hv hq'.le
  have hw : (p:ℝ)/r + (q:ℝ)/r = 1 := by
    rw [← add_div]
    change ((p:ℝ)+(q:ℝ))/r = 1
    simpa only [r, Nat.cast_add] using div_self hr.ne'
  have h := Real.geom_mean_le_arith_mean2_weighted
    (div_nonneg hp'.le hr.le) (div_nonneg hq'.le hr.le) ha hb hw
  change a^((p:ℝ)/r)*b^((q:ℝ)/r) ≤ (p:ℝ)/r*a+(q:ℝ)/r*b at h
  have h1 := pow_le_pow_left₀ (show 0 ≤ a^((p:ℝ)/r)*b^((q:ℝ)/r) by positivity) h (p+q)
  have hpa : (a^((p:ℝ)/r))^(p+q) = a^p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    change a ^ (((p:ℝ)/r)*r) = a^p
    rw [div_mul_cancel₀ _ hr.ne', Real.rpow_natCast]
  have hqb : (b^((q:ℝ)/r))^(p+q) = b^q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
    change b ^ (((q:ℝ)/r)*r) = b^q
    rw [div_mul_cancel₀ _ hr.ne', Real.rpow_natCast]
  have he : (p:ℝ)/r*a+(q:ℝ)/r*b = (u+v)/r := by
    dsimp [a,b]
    field_simp [hp'.ne', hq'.ne', hr.ne']
  rwa [mul_pow, hpa, hqb, he] at h1

/-- Explicit removal of the succession cutoff. The analytic input has already
reached every angular point whose defect exceeds the binomial tail. -/
theorem find_angular_step (k : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ N : ℕ, (2 * (1+Real.sqrt 2)^(k-1)*D < (Real.sqrt 2)^N) ∧
      (Real.sqrt 2)^N ≤ 2*Real.sqrt 2*(1+Real.sqrt 2)^(k-1)*D := by
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
  let G : ℝ := (1+Real.sqrt 2)^(k-1)
  have hG : 1 ≤ G := one_le_pow₀ (by linarith)
  let T : ℝ := 2*G*D
  have hT : 1 ≤ T := by
    dsimp [T]
    nlinarith [mul_nonneg (sub_nonneg.mpr hG) (sub_nonneg.mpr hD)]
  have ex : ∃ n : ℕ, T < (Real.sqrt 2)^n := by
    have hh := ((Filter.tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt hs1)) (T+1)).exists
    obtain ⟨j,hj⟩ := hh
    exact ⟨j, (lt_add_one T).trans_le hj⟩
  let N := Nat.find ex
  have hN : T < (Real.sqrt 2)^N := Nat.find_spec ex
  refine ⟨N,hN,?_⟩
  have hn : N ≠ 0 := by
    intro hz
    rw [hz,pow_zero] at hN
    linarith
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hm : (Real.sqrt 2)^r ≤ T :=
    le_of_not_gt (Nat.find_min ex (show r < N by rw [hr]; omega))
  rw [hr,pow_succ]
  exact (mul_le_mul_of_nonneg_right hm hs0.le).trans_eq (by dsimp [T,G]; ring)

/-- Once the reflected Gram and normalized tube bounds are available, the
iteration factor has linear polynomial degree and quadratic-log constants. -/
theorem angular_growth_factor (k B : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ N : ℕ,
      ((∑ j ∈ Finset.range k, (N.choose j : ℝ)) / (2:ℝ)^N) < D⁻¹ ∧
      (2:ℝ)^(B*k*N) ≤ (2*Real.sqrt 2)^(2*B*k) *
        (1+Real.sqrt 2)^(2*B*k*k) * D^(2*B*k) := by
  obtain ⟨N,hN,hNu⟩ := find_angular_step k hD
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hG : 0 < (1+Real.sqrt 2)^(k-1) := pow_pos (by positivity) _
  have hD' : 0 < D := by linarith
  have hss : Real.sqrt 2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have hdN : (2:ℝ)^N = (Real.sqrt 2)^N * (Real.sqrt 2)^N := by
    calc
      (2:ℝ)^N = ((Real.sqrt 2)^2)^N := congrArg (fun x : ℝ => x^N) hss.symm
      _ = _ := by rw [sq, mul_pow]
  refine ⟨N,?_ ,?_⟩
  · rw [hdN, ← div_div]
    apply (div_lt_iff₀ (pow_pos hs0 _)).2
    refine (angularTail_uniform N k).trans_lt ?_
    have hh := mul_lt_mul_of_pos_left hN (inv_pos.mpr hD')
    have hcancel : D⁻¹ * (2*(1+Real.sqrt 2)^(k-1)*D) =
        2*(1+Real.sqrt 2)^(k-1) := by field_simp
    rw [hcancel] at hh
    linarith
  · have hEq : (2:ℝ)^(B*k*N) = ((Real.sqrt 2)^N)^(2*B*k) := by
      calc
        (2:ℝ)^(B*k*N) = ((Real.sqrt 2)^2)^(B*k*N) :=
          congrArg (fun x : ℝ => x^(B*k*N)) hss.symm
        _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [hEq]
    refine (pow_le_pow_left₀ (by positivity) hNu _).trans ?_
    rw [mul_pow, mul_pow, ← pow_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_right₀ (by linarith)
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans_eq (Nat.mul_comm _ _)




end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.AngularArithmetic

/-! Quantitative iteration across reflected scalar Schwinger cuts: degree-weighted
normalization, absorption of geometric mean constants, and (4.6) exponent control. -/

noncomputable section

open scoped BigOperators

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.TubeGrowth

def timeWeight {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  (1+∑ i, ‖z i‖) * (1+∑ i, (z i).re⁻¹)

def shift {n : ℕ} (z : Fin n → ℂ) (e : ℝ) : Fin n → ℂ :=
  fun i => z i - (e : ℂ)

/-- Removal of the common epsilon in the actual OS II normalization (6.21),
using the reciprocal sum as a common regulator. All original time gaps
remain strictly in the right half-plane; the scalar growth price is
uniform in the order. -/
theorem find_rightHalf_regulator {n : ℕ} (hn : n ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ i, 0 < (z i).re) :
    ∃ e : ℝ, 0 < e ∧ (∀ i, 0 < (shift z e i).re) ∧
      timeWeight (shift z e) ≤ 3*timeWeight z ∧
      ‖(1+∑ i, z i)/(n:ℂ)‖ * ((n:ℝ)⁻¹ + e⁻¹) ≤ 2*timeWeight z := by
  let S := ∑ i : Fin n, (z i).re⁻¹
  have hS : 0 < S :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (hz i)) ⟨⟨0,Nat.pos_of_ne_zero hn⟩,Finset.mem_univ _⟩
  let e := (2*S)⁻¹
  have he : 0 < e := by dsimp [e]; positivity
  have hE (i) : e ≤ (z i).re/2 := by
    have hle : (z i).re⁻¹ ≤ S :=
      Finset.single_le_sum (f := fun j => (z j).re⁻¹)
        (fun j _ => inv_nonneg.mpr (hz j).le) (Finset.mem_univ i)
    calc
      e ≤ (2*(z i).re⁻¹)⁻¹ :=
        inv_anti₀ (mul_pos (by norm_num) (inv_pos.mpr (hz i)))
          (mul_le_mul_of_nonneg_left hle (by norm_num))
      _ = _ := by field_simp [(hz i).ne']
  have hzR (i) : (shift z e i).re = (z i).re-e := by simp [shift]
  have hpos (i) : 0 < (shift z e i).re := by rw [hzR]; linarith [hz i, hE i]
  have hnorm (i) : ‖shift z e i‖ ≤ (3/2:ℝ)*‖z i‖ := by
    have hr := (Complex.re_le_norm (z i))
    calc
      _ ≤ ‖z i‖+‖(e:ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos he]; linarith [hE i]
  have hinv (i) : (shift z e i).re⁻¹ ≤ 2*(z i).re⁻¹ := by
    have hh : (z i).re/2 ≤ (shift z e i).re := by rw [hzR]; linarith [hE i]
    refine (inv_anti₀ (div_pos (hz i) (by norm_num)) hh).trans_eq ?_
    field_simp [(hz i).ne']
  have hsum₁ : 1 + ∑ i, ‖shift z e i‖ ≤ (3/2:ℝ)*(1+∑ i, ‖z i‖) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hnorm i)
    rw [← Finset.mul_sum] at hh
    linarith
  have hsum₂ : 1 + ∑ i, (shift z e i).re⁻¹ ≤ 2*(1+S) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hinv i)
    rw [← Finset.mul_sum] at hh
    change ∑ i, (shift z e i).re⁻¹ ≤ 2*S at hh
    linarith
  have hs : 0 ≤ 1+S := by positivity
  refine ⟨e,he,hpos,?_ ,?_⟩
  · unfold timeWeight
    change (1+∑ i, ‖shift z e i‖)*(1+∑ i, (shift z e i).re⁻¹) ≤
      3*((1+∑ i, ‖z i‖)*(1+S))
    calc
      _ ≤ ((3/2:ℝ)*(1+∑ i, ‖z i‖)) * (2*(1+S)) :=
        mul_le_mul hsum₁ hsum₂
          (by exact add_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hpos i).le))
          (by positivity)
      _ = _ := by ring
  · have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hs₁ : ‖(1+∑ i, z i)/(n:ℂ)‖ ≤ 1+∑ i, ‖z i‖ := by
      rw [norm_div, RCLike.norm_natCast]
      apply (div_le_self (norm_nonneg _) hn₁).trans
      exact (norm_add_le _ _).trans (by rw [norm_one]; gcongr; exact norm_sum_le _ _)
    have hs₂ : (n:ℝ)⁻¹ + e⁻¹ ≤ 2*(1+S) := by
      have hN : (n:ℝ)⁻¹ ≤ 1 :=
        (inv_anti₀ (by norm_num) hn₁).trans_eq inv_one
      dsimp [e]
      rw [inv_inv]
      linarith
    change _ ≤ 2*((1+∑ i, ‖z i‖)*(1+S))
    calc
      _ ≤ (1+∑ i, ‖z i‖)*(2*(1+S)) := mul_le_mul hs₁ hs₂ (by positivity) (by positivity)
      _ = _ := by ring


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.TubeGrowth

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.TubeGrowth

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.AngularArithmetic

private theorem timeWeight_one_le {k : ℕ} (z : Fin k → ℂ) (hz : ∀ i, 0 < (z i).re) :
    1 ≤ timeWeight z := by
  unfold timeWeight
  exact one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right <| Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (le_add_of_nonneg_right <| Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hz i).le)

private theorem add_shift {k : ℕ} (z : Fin k → ℂ) (e : ℝ) :
    (fun i => shift z e i + (e : ℂ)) = z := by
  funext i
  simp [shift]

/-- Quantitative removal of both optimization parameters from (6.28).
The premise is the normalized tube estimate *already proved on all*
angular stages, expressed using the sufficient angular-tail criterion.
There is no premise here that it follows from reflection positivity. -/
theorem normalized_tube_bound_to_OSII_polynomial {k B t : ℕ} (hk : k ≠ 0)
    (F : (Fin k → ℂ) → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hstep : ∀ (N : ℕ) (e : ℝ), 0 < e → ∀ w : Fin k → ℂ,
      (∀ i, 0 < (w i).re) →
      ((∑ j ∈ Finset.range k, (N.choose j : ℝ))/(2:ℝ)^N) < (2*timeWeight w)⁻¹ →
      ‖F (fun i => w i+(e:ℂ))‖ ≤ A * (2:ℝ)^(B*k*N) *
        (‖(1+∑ i, (w i+(e:ℂ)))/(k:ℂ)‖ * ((k:ℝ)⁻¹+e⁻¹))^(t*k))
    (z : Fin k → ℂ) (hz : ∀ i, 0 < (z i).re) :
    ‖F z‖ ≤ A * (12*Real.sqrt 2)^(2*B*k) * (1+Real.sqrt 2)^(2*B*k*k)
      * 2^(t*k) * timeWeight z^((2*B+t)*k) := by
  obtain ⟨e,he,hw,hW,hR⟩ := find_rightHalf_regulator hk z hz
  let D := timeWeight z
  let w := shift z e
  have hD : 1 ≤ D := timeWeight_one_le z hz
  have h_dw : timeWeight w ≤ 3*D := hW
  have hN0 : 1 ≤ 2*timeWeight w := by linarith [timeWeight_one_le w hw]
  obtain ⟨N,hnth,hnb⟩ := angular_growth_factor k B hN0
  have hB : (2:ℝ)^(B*k*N) ≤
      (2*Real.sqrt 2)^(2*B*k) * (1+Real.sqrt 2)^(2*B*k*k) * (6*D)^(2*B*k) := by
    refine hnb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ?_ _) (by positivity))
    linarith
  have hb := hstep N e he w hw hnth
  rw [show (fun i => w i+(e:ℂ)) = z from add_shift z e] at hb
  have hpow : (‖(1+∑ i, z i)/(k:ℂ)‖ * ((k:ℝ)⁻¹+e⁻¹))^(t*k) ≤ (2*D)^(t*k) :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (add_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (inv_nonneg.mpr he.le))) hR _
  calc
    ‖F z‖ ≤ _ := hb
    _ ≤ A * ((2*Real.sqrt 2)^(2*B*k) * (1+Real.sqrt 2)^(2*B*k*k) * (6*D)^(2*B*k)) *
          (2*D)^(t*k) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hB hA) hpow
        (pow_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (inv_nonneg.mpr he.le))) _) (by positivity)
    _ = _ := by
      change _ = A * (12*Real.sqrt 2)^(2*B*k) * (1+Real.sqrt 2)^(2*B*k*k) *
        2^(t*k) * D^((2*B+t)*k)
      rw [show (12*Real.sqrt 2) = (2*Real.sqrt 2)*6 by ring,
        mul_pow (2*Real.sqrt 2), mul_pow (6:ℝ), mul_pow (2:ℝ), add_mul, pow_add]
      ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.TubeGrowth

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.TubeGrowth
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.AngularArithmetic

def angleTail (N m : ℕ) : ℝ :=
  (∑ j ∈ Finset.range m, (N.choose j : ℝ))/(2:ℝ)^N

private theorem re_div_norm_ge_inverse_weight {k : ℕ} (z : Fin k → ℂ)
    (hz : ∀ i, 0 < (z i).re) (i : Fin k) :
    (timeWeight z)⁻¹ ≤ (z i).re / ‖z i‖ := by
  have hzn : z i ≠ 0 := by
    intro he
    simpa [he] using hz i
  have hn : 0 < ‖z i‖ := norm_pos_iff.mpr hzn
  have h₁ : ‖z i‖ ≤ 1+∑ j, ‖z j‖ :=
    (Finset.single_le_sum (f := fun j => ‖z j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have h₂ : (z i).re⁻¹ ≤ 1+∑ j, (z j).re⁻¹ :=
    (Finset.single_le_sum (f := fun j => (z j).re⁻¹)
      (fun j _ => inv_nonneg.mpr (hz j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have h₃ : ‖z i‖ * (z i).re⁻¹ ≤ timeWeight z :=
    mul_le_mul h₁ h₂ (inv_nonneg.mpr (hz i).le) (by positivity)
  calc
    _ ≤ (‖z i‖*(z i).re⁻¹)⁻¹ := inv_anti₀ (mul_pos hn (inv_pos.mpr (hz i))) h₃
    _ = _ := by field_simp [hn.ne', (hz i).ne']

/-- Corollary 5.3: the reciprocal time-growth weight certifies that the
actual complex tuple lies within the strict angular box. The single
maximal-order tail controls the smaller-order tails at once. -/
theorem angular_inclusion_from_time_weight {k N : ℕ} (z : Fin k → ℂ)
    (hz : ∀ i, 0 < (z i).re) (h : angleTail N k < (2*timeWeight z)⁻¹)
    (i : Fin k) {m : ℕ} (hm : m ≤ k) :
    |(z i).arg| < Real.pi/2 * (1-angleTail N m) := by
  have hzm : z i ≠ 0 := by
    intro he
    simpa [he] using hz i
  have hang : |(z i).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl (hz i))
  let δ := Real.pi/2-|(z i).arg|
  have hδ : 0 ≤ δ := sub_nonneg.mpr hang.le
  have hsin := le_abs_self (Real.sin δ - Real.sin 0)
  have haux := (hsin.trans (Real.abs_sin_sub_sin_le δ 0))
  rw [Real.sin_zero, sub_zero, sub_zero, abs_of_nonneg hδ] at haux
  change Real.sin (Real.pi / 2 - |(z i).arg|) ≤ δ at haux
  rw [Real.sin_pi_div_two_sub, Real.cos_abs, Complex.cos_arg hzm] at haux
  have hb := (re_div_norm_ge_inverse_weight z hz i).trans haux
  have hsub : angleTail N m ≤ angleTail N k := by
    unfold angleTail
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      (by intros; positivity)) (by positivity)
  have ht := mul_lt_mul_of_pos_left (hsub.trans_lt h) (show 0 < Real.pi/2 by positivity)
  have hD : 0 < timeWeight z := lt_of_lt_of_le zero_lt_one (timeWeight_one_le z hz)
  have hc : Real.pi/2 * (2*timeWeight z)⁻¹ ≤ (timeWeight z)⁻¹ := by
    rw [show Real.pi/2 * (2*timeWeight z)⁻¹ = (Real.pi/4)*(timeWeight z)⁻¹ by
      field_simp
      norm_num]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hD.le) (by linarith [Real.pi_lt_four])
  dsimp [δ] at hb
  linarith [ht.trans_le (hc.trans hb)]

/-- The actual angular-box variant of the denominator-removal step. -/
theorem angular_box_bound_to_OSII_polynomial {k B t : ℕ} (hk : k ≠ 0)
    (F : (Fin k → ℂ) → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hstep : ∀ (N : ℕ) (e : ℝ), 0 < e → ∀ w : Fin k → ℂ,
      (∀ i, 0 < (w i).re) →
      (∀ i, |(w i).arg| < Real.pi/2 * (1-angleTail N (i.val+1))) →
      ‖F (fun i => w i+(e:ℂ))‖ ≤ A * (2:ℝ)^(B*k*N) *
        (‖(1+∑ i, (w i+(e:ℂ)))/(k:ℂ)‖ * ((k:ℝ)⁻¹+e⁻¹))^(t*k))
    (z : Fin k → ℂ) (hz : ∀ i, 0 < (z i).re) :
    ‖F z‖ ≤ A * (12*Real.sqrt 2)^(2*B*k) * (1+Real.sqrt 2)^(2*B*k*k)
      * 2^(t*k) * timeWeight z^((2*B+t)*k) :=
  normalized_tube_bound_to_OSII_polynomial hk F hA
    (fun N e he w hw h => hstep N e he w hw
      (fun i => angular_inclusion_from_time_weight w hw h i (Nat.succ_le_of_lt i.isLt))) z hz

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.TubeGrowth

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.ReflectedGrowth
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.AngularArithmetic

def regulator (k : ℕ) (e : ℝ) := (k:ℝ)⁻¹+e⁻¹

/-- Both actual mixed complex denominators from OS II (6.24–26).
The real parts encode the two reflected diagonal Schwinger arguments. -/
theorem packet_normalization {p q k : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hk : p+q=2*k) {X Y e : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (he : 0 < e)
    (S : ℂ) (hS : X+Y=2*S.re) :
    (X/(p:ℝ)*regulator p e)^p * (Y/(q:ℝ)*regulator q e)^q ≤
      (‖S/(k:ℂ)‖*regulator k e)^(2*k) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hk₀ : 0 < k := by omega
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk₀
  have hkx : ((p+q:ℕ):ℝ) = 2*(k:ℝ) := by exact_mod_cast hk
  have hden : (X+Y)/((p+q:ℕ):ℝ) ≤ ‖S/(k:ℂ)‖ := by
    rw [hS,hkx,norm_div,RCLike.norm_natCast]
    refine (show (2*S.re)/(2*(k:ℝ)) = S.re/(k:ℝ) by field_simp).le.trans ?_
    exact div_le_div_of_nonneg_right (Complex.re_le_norm S) hk'.le
  have hu : (X/(p:ℝ))^p * (Y/(q:ℝ))^q ≤ ‖S/(k:ℂ)‖^(2*k) := by
    refine (block_AMGM hp hq hX hY).trans ?_
    rw [← hk]
    exact pow_le_pow_left₀ (div_nonneg (add_nonneg hX hY) (Nat.cast_nonneg _)) hden _
  let A : ℝ := 1+(p:ℝ)/e
  let B : ℝ := 1+(q:ℝ)/e
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ep : A/(p:ℝ) = regulator p e := by
    dsimp [A,regulator]
    field_simp [hp'.ne',he.ne']
  have eq : B/(q:ℝ) = regulator q e := by
    dsimp [B,regulator]
    field_simp [hq'.ne',he.ne']
  have ew : (A+B)/((p+q:ℕ):ℝ) = regulator k e := by
    have hsum : (p:ℝ)+(q:ℝ)=2*(k:ℝ) := by simpa only [Nat.cast_add] using hkx
    dsimp [A,B,regulator]
    rw [hkx]
    field_simp [he.ne',hk'.ne']
    nlinarith [congrArg (fun w : ℝ => w*(k:ℝ)) hsum]
  have hr := block_AMGM hp hq hA hB
  rw [ep,eq,ew,hk] at hr
  calc
    _ = ((X/(p:ℝ))^p * (Y/(q:ℝ))^q) * ((regulator p e)^p*(regulator q e)^q) := by rw [mul_pow,mul_pow]; ring
    _ ≤ ‖S/(k:ℂ)‖^(2*k)*(regulator k e)^(2*k) :=
      mul_le_mul hu hr (by unfold regulator; positivity) (by positivity)
    _ = _ := by rw [mul_pow]

def stageEnvelope (A : ℝ) (B k N : ℕ) :=
  A^k*(k:ℝ)^(B*k)*(2:ℝ)^(B*k*N)

/-- The induction cost of replacing two diagonal bounds by their geometric
mean is exactly one angular step, with no >linear loss in k. -/
theorem stage_geometric_mean {A : ℝ} (hA : 0 ≤ A) (B N : ℕ)
    {p q k : ℕ} (hk : p+q=2*k) :
    stageEnvelope A B p N * stageEnvelope A B q N ≤ (stageEnvelope A B k (N+1))^2 := by
  have hp : (p:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show p ≤ 2*k by omega)
  have hq : (q:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show q ≤ 2*k by omega)
  let Z : ℝ := 2*(k:ℝ)
  have hp' : (p:ℝ)^(B*p) ≤ Z^(B*p) := pow_le_pow_left₀ (Nat.cast_nonneg _) hp _
  have hq' : (q:ℝ)^(B*q) ≤ Z^(B*q) := pow_le_pow_left₀ (Nat.cast_nonneg _) hq _
  have e₁ : B*p+B*q=2*(B*k) := by rw [← mul_add,hk]; ring
  have eN : B*p*N+B*q*N=2*(B*k*N) := by rw [← add_mul,e₁]; ring
  calc
    _ = (A^p*A^q)*((p:ℝ)^(B*p)*(q:ℝ)^(B*q)) * ((2:ℝ)^(B*p*N)*(2:ℝ)^(B*q*N)) :=
      by unfold stageEnvelope; ring
    _ ≤ (A^p*A^q)*(Z^(B*p)*Z^(B*q)) * ((2:ℝ)^(B*p*N)*(2:ℝ)^(B*q*N)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul hp' hq' (by positivity) (by dsimp [Z]; positivity))
        (by positivity)
    _ = _ := by
      rw [← pow_add,← pow_add,← pow_add,hk,e₁,eN]
      dsimp [Z,stageEnvelope]
      simp only [mul_pow, ← pow_mul]
      have hc : (B*k*(N+1))*2 = 2*(B*k) + 2*(B*k*N) := by ring
      rw [hc,pow_add]
      rw [Nat.mul_comm k 2, Nat.mul_comm (B*k) 2]
      ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.ReflectedGrowth

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.ReflectedGrowth
open scoped InnerProductSpace

/-- The reflected Hilbert contraction supplies the mixed-cut estimate in
the actual common-regulator geometry. Old diagonal bounds and the actual
two independent order weights give the next normalized stage. -/
theorem reflected_cut_stage {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
    (u v : H) {p q k : ℕ} (hp : 0 < p) (hq : 0 < q) (hk : p+q=2*k)
    {A X Y e R : ℝ} (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) (he : 0 < e) (hR : 0 ≤ R)
    (B N t : ℕ) (S : ℂ) (hS : X+Y=2*S.re)
    (hu : ‖u‖^2 ≤ stageEnvelope A B p N * (X/(p:ℝ)*regulator p e * R)^(p*t))
    (hv : ‖v‖^2 ≤ stageEnvelope A B q N * (Y/(q:ℝ)*regulator q e * R)^(q*t)) :
    ‖inner ℂ u (T v)‖ ≤
      stageEnvelope A B k (N+1) * (‖S/(k:ℂ)‖*regulator k e * R)^(k*t) := by
  let d₁ := X/(p:ℝ)*regulator p e * R
  let d₂ := Y/(q:ℝ)*regulator q e * R
  let D := ‖S/(k:ℂ)‖*regulator k e * R
  have hd₁ : 0 ≤ d₁ := by dsimp [d₁,regulator]; positivity
  have hd₂ : 0 ≤ d₂ := by dsimp [d₂,regulator]; positivity
  have hD : 0 ≤ D := by dsimp [D,regulator]; positivity
  have h₁ : d₁^p*d₂^q ≤ D^(2*k) := by
    dsimp [d₁,d₂,D]
    rw [mul_pow,mul_pow,mul_pow]
    calc
      _ = ((X/(p:ℝ)*regulator p e)^p*(Y/(q:ℝ)*regulator q e)^q) * (R^p*R^q) := by ring
      _ ≤ (‖S/(k:ℂ)‖*regulator k e)^(2*k) * (R^p*R^q) :=
        mul_le_mul_of_nonneg_right (packet_normalization hp hq hk hX hY he S hS) (by positivity)
      _ = _ := by rw [← pow_add,hk]; simp only [mul_pow]
  have h₂ : d₁^(p*t)*d₂^(q*t) ≤ (D^(k*t))^2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ d₁^p*d₂^q by positivity) h₁ t
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at h
    rw [show 2*k*t=k*t*2 by ring] at h
    exact h.trans_eq (pow_mul D (k*t) 2)
  have hc : ‖inner ℂ u (T v)‖ ≤ ‖u‖*‖v‖ := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (T.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hc 2
  rw [mul_pow] at hsq
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by unfold stageEnvelope; positivity) (pow_nonneg hD _))).mp
  calc
    _ ≤ ‖u‖^2 * ‖v‖^2 := hsq
    _ ≤ (stageEnvelope A B p N * d₁^(p*t)) * (stageEnvelope A B q N * d₂^(q*t)) :=
      mul_le_mul hu hv (by positivity) (by unfold stageEnvelope; positivity)
    _ = (stageEnvelope A B p N * stageEnvelope A B q N) * (d₁^(p*t)*d₂^(q*t)) := by ring
    _ ≤ (stageEnvelope A B k (N+1))^2 * (D^(k*t))^2 := by
      apply mul_le_mul (stage_geometric_mean hA B N hk) h₂ (by positivity) (by positivity)
    _ = _ := (mul_pow (stageEnvelope A B k (N+1)) (D^(k*t)) 2).symm

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.ReflectedGrowth
