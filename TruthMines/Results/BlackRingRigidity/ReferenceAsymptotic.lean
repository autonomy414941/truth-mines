/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingPullback
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-! Uniform spatial-infinity limits for the actual pole-free reference
metric. All estimates use the spatial radius and hence are uniform in
the unrestricted stationary time coordinate. -/

@[expose] public noncomputable section

open Filter Set Asymptotics
open scoped Topology BigOperators
namespace TruthMines.Results.BlackRingRigidity
open RingModel

/-- The squared Cartesian spatial radius. -/
def spatialSize (x : E) : ℝ := u1 x + u2 x

/-- Spatial infinity without any restriction on the original time. -/
def spatialInfinity : Filter E := comap spatialSize atTop

theorem spatialSize_tendsto : Tendsto spatialSize spatialInfinity atTop := tendsto_comap

private theorem sigma_lower (x : E) : spatialSize x-1 ≤ sigma0 x :=
  (le_abs_self _).trans (abs_sum_sub_one_le_sigma0 x)

private theorem sigma_upper (x : E) : sigma0 x ≤ spatialSize x+1 :=
  sigma0_le_sum_add_one x

private theorem eventually_size_ge (c : ℝ) : ∀ᶠ x in spatialInfinity, c ≤ spatialSize x :=
  spatialSize_tendsto.eventually (eventually_ge_atTop c)

theorem sigma0_tendsto : Tendsto sigma0 spatialInfinity atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_size_ge (b+1)] with x hx
  linarith [sigma_lower x]

private theorem eventually_sigma_pos : ∀ᶠ x in spatialInfinity, 0 < sigma0 x := by
  filter_upwards [eventually_size_ge 2] with x hx
  linarith [sigma_lower x]

private theorem sqrtSigma_tendsto :
    Tendsto (fun x => Real.sqrt (sigma0 x)) spatialInfinity atTop :=
  Real.tendsto_sqrt_atTop.comp sigma0_tendsto

-- A convenient bookkeeping of the actual size of the coframe entries.
-- The exponent is relative to sqrt σ, which grows as the spatial radius.
private abbrev Rate (k : ℤ) (f : E → ℝ) : Prop :=
  f =O[spatialInfinity] (fun x => (Real.sqrt (sigma0 x)) ^ k)

private theorem rate_mul {a b : ℤ} {f g : E → ℝ} (hf : Rate a f) (hg : Rate b g) :
    Rate (a+b) (fun x => f x*g x) := by
  refine (hf.mul hg).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_sigma_pos] with x hx
  exact (zpow_add₀ (Real.sqrt_pos_of_pos hx).ne' a b).symm

private theorem rate_sq {a : ℤ} {f : E → ℝ} (hf : Rate a f) :
    Rate (a+a) (fun x => (f x)^2) :=
  (rate_mul hf hf).congr_left (fun x => (pow_two (f x)).symm)

private theorem rate_const (c : ℝ) : Rate 0 (fun _ => c) := by
  simpa only [Rate,zpow_zero] using
    (isBigO_const_const c (one_ne_zero : (1:ℝ) ≠ 0) spatialInfinity)

private theorem rate_const_right {a : ℤ} {f : E → ℝ} (hf : Rate a f) (c : ℝ) :
    Rate a (fun x => f x*c) :=
  (hf.const_mul_left c).congr_left (fun _ => mul_comm _ _)

private theorem rate_of_tendsto {f : E → ℝ} {c : ℝ} (hf : Tendsto f spatialInfinity (𝓝 c)) :
    Rate 0 f := by
  simpa only [Rate,zpow_zero] using hf.isBigO_one ℝ

private theorem rate_decay {n : ℕ} (hn : 0 < n) {f : E → ℝ}
    (hf : Rate (-(n:ℤ)) f) : Tendsto f spatialInfinity (𝓝 0) := by
  apply hf.trans_tendsto
  have h := (tendsto_inv_atTop_zero.comp sqrtSigma_tendsto).pow n
  simpa only [zpow_neg, zpow_natCast, Function.comp_apply, inv_pow, zero_pow hn.ne'] using h

private theorem sigma_rate : Rate 2 sigma0 := by
  refine (isBigO_refl sigma0 spatialInfinity).congr_right ?_
  intro x
  rw [show (Real.sqrt (sigma0 x))^(2:ℤ) = (Real.sqrt (sigma0 x))^(2:ℕ) from zpow_natCast _ 2,
    Real.sq_sqrt (sigma0_nonneg x)]

private theorem invSigma_rate : Rate (-2) (fun x => 1/sigma0 x) := by
  refine (isBigO_refl (fun x : E => 1/sigma0 x) spatialInfinity).congr_right ?_
  intro x
  rw [one_div, zpow_neg]
  exact congrArg (fun y : ℝ => y⁻¹)
    ((zpow_natCast (Real.sqrt (sigma0 x)) 2).trans (Real.sq_sqrt (sigma0_nonneg x))).symm

private theorem rate_of_sigma_bound {f : E → ℝ} {C : ℝ}
    (h : ∀ᶠ x in spatialInfinity, |f x| ≤ C*sigma0 x) : Rate 2 f :=
  (IsBigO.of_bound C (h.mono fun x hx => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sigma0_nonneg x)] using hx)).trans sigma_rate

private theorem u1_rate : Rate 2 u1 := by
  apply rate_of_sigma_bound (C:=2)
  filter_upwards [eventually_size_ge 2] with x hx
  rw [abs_of_nonneg (u1_nonneg x)]
  unfold spatialSize at hx
  have hs := sigma_lower x
  unfold spatialSize at hs
  linarith [u2_nonneg x]

private theorem u2_rate : Rate 2 u2 := by
  apply rate_of_sigma_bound (C:=2)
  filter_upwards [eventually_size_ge 2] with x hx
  rw [abs_of_nonneg (u2_nonneg x)]
  unfold spatialSize at hx
  have hs := sigma_lower x
  unfold spatialSize at hs
  linarith [u1_nonneg x]

private theorem ringU_rate : Rate 2 ringU := by
  apply rate_of_sigma_bound (C:=3)
  filter_upwards [eventually_size_ge 2] with x hx
  have hs := sigma_lower x
  unfold spatialSize at hs hx
  apply abs_le.mpr
  unfold ringU
  constructor <;> linarith [u1_nonneg x, u2_nonneg x]

private theorem coord_sq_le (x : E) (i : I) (hi : i ≠ 0) : x i ^2 ≤ spatialSize x := by
  fin_cases i
  · exact (hi rfl).elim
  · change x 1 ^ 2 ≤ spatialSize x
    unfold spatialSize u1 u2
    nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]
  · change x 2 ^ 2 ≤ spatialSize x
    unfold spatialSize u1 u2
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]
  · change x 3 ^ 2 ≤ spatialSize x
    unfold spatialSize u1 u2
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 4)]
  · change x 4 ^ 2 ≤ spatialSize x
    unfold spatialSize u1 u2
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

private theorem coord_rate (i : I) (hi : i ≠ 0) : Rate 1 (fun x => x i) := by
  apply IsBigO.of_bound 2
  filter_upwards [eventually_size_ge 2] with x hx
  rw [zpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs := sigma_lower x
  have hcoord := coord_sq_le x i hi
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  nlinarith only [hs, hx, hcoord, Real.sq_sqrt (sigma0_nonneg x)]

private theorem ringDu1_rate (i : I) : Rate 1 (fun x => ringDu1 x i) :=
  (rate_const_right ((coord_rate 1 (by decide)).const_mul_left 2) (e 1 i)).add
    (rate_const_right ((coord_rate 2 (by decide)).const_mul_left 2) (e 2 i))

private theorem ringDu2_rate (i : I) : Rate 1 (fun x => ringDu2 x i) :=
  (rate_const_right ((coord_rate 3 (by decide)).const_mul_left 2) (e 3 i)).add
    (rate_const_right ((coord_rate 4 (by decide)).const_mul_left 2) (e 4 i))

private theorem ringOm1_rate (i : I) : Rate 1 (fun x => ringOm1 x i) :=
  (rate_const_right (isBigO_neg_left.mpr (coord_rate 2 (by decide))) (e 1 i)).add
    (rate_const_right (coord_rate 1 (by decide)) (e 2 i))

private theorem ringOm2_rate (i : I) : Rate 1 (fun x => ringOm2 x i) :=
  (rate_const_right (isBigO_neg_left.mpr (coord_rate 4 (by decide))) (e 3 i)).add
    (rate_const_right (coord_rate 3 (by decide)) (e 4 i))

private theorem scaledDXi_rate (i : I) : Rate (-1) (fun x => scaledDXi x i) := by
  exact rate_mul (isBigO_neg_left.mpr ((rate_mul ringU_rate (ringDu1_rate i)).add
    (rate_mul (u1_rate.const_mul_left 2) (ringDu2_rate i)))) (rate_sq invSigma_rate)

private theorem scaledDEta_rate (i : I) : Rate (-1) (fun x => scaledDEta x i) := by
  exact rate_mul (isBigO_neg_left.mpr ((rate_mul (u2_rate.const_mul_left (-2)) (ringDu1_rate i)).add
    (rate_mul ringU_rate (ringDu2_rate i)))) (rate_sq invSigma_rate)

private theorem plane12_rate (i j : I) : Rate 0 (fun x => plane12 x i j) := by
  have hA := rate_const_right (rate_mul (rate_sq ringU_rate) (rate_sq invSigma_rate))
      (e 1 i*e 1 j+e 2 i*e 2 j)
  have hB := rate_mul (rate_mul (rate_mul (u2_rate.const_mul_left 4) (rate_sq invSigma_rate))
    (ringOm1_rate i)) (ringOm1_rate j)
  have hC := rate_mul (rate_mul (ringU_rate.const_mul_left (1/2)) (rate_sq invSigma_rate))
    ((rate_mul (ringDu1_rate i) (ringDu2_rate j)).add (rate_mul (ringDu1_rate j) (ringDu2_rate i)))
  have hD := rate_mul (rate_mul (rate_mul u1_rate (rate_sq invSigma_rate)) (ringDu2_rate i))
    (ringDu2_rate j)
  exact ((hA.add hB).add hC).add hD

private theorem plane34_rate (i j : I) : Rate 0 (fun x => plane34 x i j) := by
  have hA := rate_const_right (rate_mul (rate_sq ringU_rate) (rate_sq invSigma_rate))
      (e 3 i*e 3 j+e 4 i*e 4 j)
  have hB := rate_mul (rate_mul (rate_mul (u1_rate.const_mul_left 4) (rate_sq invSigma_rate))
    (ringOm2_rate i)) (ringOm2_rate j)
  have hC := rate_mul (rate_mul (ringU_rate.const_mul_left (1/2)) (rate_sq invSigma_rate))
    ((rate_mul (ringDu1_rate i) (ringDu2_rate j)).add (rate_mul (ringDu1_rate j) (ringDu2_rate i)))
  have hD := rate_mul (rate_mul (rate_mul u2_rate (rate_sq invSigma_rate)) (ringDu1_rate i))
    (ringDu1_rate j)
  exact ((hA.add hB).sub hC).add hD

private theorem xi_num_rate : Rate 0 (fun x => sigma0 x-(spatialSize x-1)) := by
  apply IsBigO.of_bound 2
  filter_upwards [] with x
  rw [zpow_zero, norm_one, mul_one, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [sigma_lower x], by linarith [sigma_upper x]⟩

private theorem eta_num_rate : Rate 0 (fun x => sigma0 x-(spatialSize x+1)) := by
  apply IsBigO.of_bound 2
  filter_upwards [] with x
  rw [zpow_zero, norm_one, mul_one, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [sigma_lower x], by linarith [sigma_upper x]⟩

theorem ringXi_tendsto : Tendsto ringXi spatialInfinity (𝓝 (-1)) := by
  have hh : Rate (-2) (fun x => ringXi x+1) := by
    refine (rate_mul xi_num_rate invSigma_rate).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_sigma_pos] with x hx
    unfold spatialSize ringXi
    field_simp [hx.ne']
    ring
  have h := (rate_decay (n:=2) (by decide) hh).sub
    (tendsto_const_nhds : Tendsto (fun _ : E => (1:ℝ)) spatialInfinity (𝓝 1))
  convert h using 1
  · funext x
    ring
  · norm_num

theorem ringEta_tendsto : Tendsto ringEta spatialInfinity (𝓝 (-1)) := by
  have hh : Rate (-2) (fun x => ringEta x+1) := by
    refine (rate_mul eta_num_rate invSigma_rate).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_sigma_pos] with x hx
    unfold spatialSize ringEta
    field_simp [hx.ne']
    ring
  have h := (rate_decay (n:=2) (by decide) hh).sub
    (tendsto_const_nhds : Tendsto (fun _ : E => (1:ℝ)) spatialInfinity (𝓝 1))
  convert h using 1
  · funext x
    ring
  · norm_num

private theorem scalar_limit {C : ℝ × ℝ → ℝ} (hc : ContinuousAt C ((-1:ℝ),(-1:ℝ))) :
    Tendsto (fun x => C (ringXi x,ringEta x)) spatialInfinity (𝓝 (C (-1,-1))) :=
  hc.tendsto.comp (ringXi_tendsto.prodMk_nhds ringEta_tendsto)

private theorem rawF_at_negOne (ν : ℝ) : rawF ν (-1)=(1-ν)^2 := by
  unfold rawF
  ring

private theorem rawF_at_negOne_ne {ν : ℝ} (hν1 : ν < 1) : rawF ν (-1) ≠ 0 := by
  rw [rawF_at_negOne]
  exact pow_ne_zero _ (sub_pos.mpr hν1).ne'

private theorem gvv_limit {ν : ℝ} (hν1 : ν < 1) :
    Tendsto (fun x => -rawF ν (ringEta x)/rawF ν (ringXi x)) spatialInfinity (𝓝 (-1)) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => -rawF ν p.2/rawF ν p.1) ((-1:ℝ),(-1:ℝ)) := by
    apply ContinuousAt.div (by unfold rawF; fun_prop) (by unfold rawF; fun_prop)
    exact rawF_at_negOne_ne hν1
  have h := scalar_limit hc
  simpa [neg_div, rawF_at_negOne_ne hν1] using h

private theorem bx_limit {ν : ℝ} (hν1 : ν < 1) :
    Tendsto (fun x => polarBx ν (ringXi x)) spatialInfinity (𝓝 1) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => polarBx ν p.1) ((-1:ℝ),(-1:ℝ)) := by
    unfold polarBx
    exact ContinuousAt.div (by fun_prop) continuousAt_const (sub_pos.mpr hν1).ne'
  have he : polarBx ν (-1)=1 := by
    unfold polarBx
    field_simp [(sub_pos.mpr hν1).ne']
    ring
  simpa only [he] using scalar_limit hc

private theorem by_limit {ν : ℝ} (hν1 : ν < 1) :
    Tendsto (fun x => polarBy ν (ringXi x) (ringEta x)) spatialInfinity (𝓝 1) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => polarBy ν p.1 p.2) ((-1:ℝ),(-1:ℝ)) := by
    unfold polarBy
    apply ContinuousAt.div (by unfold psiPositivePoly; fun_prop) (by unfold rawF; fun_prop)
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_pos.mpr hν1).ne') (by norm_num))
      (rawF_at_negOne_ne hν1)
  have he : polarBy ν (-1) (-1)=1 := by
    unfold polarBy
    rw [rawF_at_negOne]
    unfold psiPositivePoly
    field_simp [(sub_pos.mpr hν1).ne']
    ring
  simpa only [he] using scalar_limit hc

private theorem qx_rate {ν : ℝ} (hν1 : ν < 1) : Rate 0 (fun x => polarQx ν (ringXi x)) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => polarQx ν p.1) ((-1:ℝ),(-1:ℝ)) := by
    unfold polarQx
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    exact mul_ne_zero (sub_pos.mpr hν1).ne' (by linarith)
  exact rate_of_tendsto (scalar_limit hc)

private theorem qy_rate {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) :
    Rate 0 (fun x => polarQy ν (ringXi x) (ringEta x)) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => polarQy ν p.1 p.2) ((-1:ℝ),(-1:ℝ)) := by
    unfold polarQy
    apply ContinuousAt.div (by unfold radialQuotient; fun_prop) (by unfold rawF; fun_prop)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (sub_pos.mpr hν1).ne')
      (by positivity : 1+ν≠0)) (by norm_num)) (rawF_at_negOne_ne hν1)
  exact rate_of_tendsto (scalar_limit hc)

private theorem refTimeOm_rate {ν : ℝ} (hν1 : ν < 1) : Rate (-4) (refTimeOm ν) := by
  let C : ℝ × ℝ → ℝ := fun p => Real.sqrt (2*(1+ν))*(4*ν*(1+ν)) /
    ((1-ν)*(p.2-1)*rawF ν p.1)
  have hc : ContinuousAt C ((-1:ℝ),(-1:ℝ)) := by
    unfold C
    apply ContinuousAt.div continuousAt_const (by unfold rawF; fun_prop)
    exact mul_ne_zero (mul_ne_zero (sub_pos.mpr hν1).ne' (by norm_num))
      (rawF_at_negOne_ne hν1)
  refine (rate_mul (rate_of_tendsto (scalar_limit hc)) (rate_sq invSigma_rate)).congr_left ?_
  intro x
  unfold C refTimeOm
  ring

private theorem refTimeEta_rate {ν : ℝ} (hν1 : ν < 1) : Rate (-2) (refTimeEta ν) := by
  let C : ℝ × ℝ → ℝ := fun p =>
    Real.sqrt (2/(1-ν))*(2*ν^3*(p.2+1))/((ν-1)*rawF ν p.1)
  have hc : ContinuousAt C ((-1:ℝ),(-1:ℝ)) := by
    unfold C
    apply ContinuousAt.div (by fun_prop) (by unfold rawF; fun_prop)
    exact mul_ne_zero (sub_neg.mpr hν1).ne (rawF_at_negOne_ne hν1)
  refine (rate_mul (rate_of_tendsto (scalar_limit hc)) invSigma_rate).congr_left ?_
  intro x
  unfold C refTimeEta
  ring

private theorem refOmEta_rate {ν : ℝ} (hν1 : ν < 1) : Rate (-2) (refOmEta ν) := by
  let C : ℝ × ℝ → ℝ := fun p =>
    (1/Real.sqrt (1-ν^2))*(2*ν^3*(p.2+1)*psiCrossPoly ν p.1 p.2)/
      ((1-ν)^2*(p.2-1)*rawF ν p.1)
  have hc : ContinuousAt C ((-1:ℝ),(-1:ℝ)) := by
    unfold C
    apply ContinuousAt.div (by unfold psiCrossPoly; fun_prop) (by unfold rawF; fun_prop)
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_pos.mpr hν1).ne') (by norm_num))
      (rawF_at_negOne_ne hν1)
  refine (rate_mul (rate_of_tendsto (scalar_limit hc)) invSigma_rate).congr_left ?_
  intro x
  unfold C refOmEta
  ring

private theorem bounded_mul_zero {f g : E → ℝ} (hf : Rate 0 f)
    (hg : Tendsto g spatialInfinity (𝓝 0)) : Tendsto (fun x => g x*f x) spatialInfinity (𝓝 0) := by
  have hh := (isBigO_refl g spatialInfinity).mul hf
  exact (hh.congr_right fun x => by simp).trans_tendsto hg

/-- Cartesian Minkowski metric with signature (-,+,+,+,+). -/
def minkowskiComponent (i j : I) : ℝ := if i=j then if i=0 then -1 else 1 else 0

private theorem minkowski_split (i j : I) :
    minkowskiComponent i j = -e 0 i*e 0 j+
      (e 1 i*e 1 j+e 2 i*e 2 j+e 3 i*e 3 j+e 4 i*e 4 j) := by
  fin_cases i <;> fin_cases j <;> simp [minkowskiComponent,e]

theorem reference_component_tendsto {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) (i j : I) :
    Tendsto (fun x => reference ν x i j) spatialInfinity (𝓝 (minkowskiComponent i j)) := by
  have hC : Tendsto (fun x => -rawF ν (ringEta x)/rawF ν (ringXi x)+1) spatialInfinity (𝓝 0) := by
    simpa using (gvv_limit hν1).add (tendsto_const_nhds (x:=(1:ℝ)))
  have hA := (hC.mul_const (e 0 i)).mul_const (e 0 j)
  have hbx : Tendsto (fun x => polarBx ν (ringXi x)-1) spatialInfinity (𝓝 0) := by
    simpa using (bx_limit hν1).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have hby : Tendsto (fun x => polarBy ν (ringXi x) (ringEta x)-1) spatialInfinity (𝓝 0) := by
    simpa using (by_limit hν1).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have hB := bounded_mul_zero (plane12_rate i j) hbx
  have hD := bounded_mul_zero (plane34_rate i j) hby
  have hQ := rate_decay (n:=2) (by decide)
    (rate_mul (rate_mul (qx_rate hν1) (scaledDXi_rate i)) (scaledDXi_rate j))
  have hP := rate_decay (n:=2) (by decide)
    (rate_mul (rate_mul (qy_rate hν hν1) (scaledDEta_rate i)) (scaledDEta_rate j))
  have hO := rate_decay (n:=3) (by decide)
    (rate_mul (refTimeOm_rate hν1)
      (((ringOm2_rate j).const_mul_left (e 0 i)).add (rate_const_right (ringOm2_rate i) (e 0 j))))
  have hE := rate_decay (n:=3) (by decide)
    (rate_mul (refTimeEta_rate hν1)
      (((scaledDEta_rate j).const_mul_left (e 0 i)).add (rate_const_right (scaledDEta_rate i) (e 0 j))))
  have hmix1 : Rate 0 (fun x => ringOm2 x i*scaledDEta x j) :=
    rate_mul (a:=1) (b:=(-1)) (ringOm2_rate i) (scaledDEta_rate j)
  have hmix2 : Rate 0 (fun x => scaledDEta x i*ringOm2 x j) :=
    rate_mul (a:=(-1)) (b:=1) (scaledDEta_rate i) (ringOm2_rate j)
  have hOE := rate_decay (n:=2) (by decide)
    (rate_mul (refOmEta_rate hν1) (hmix1.add hmix2))
  have hsum : Tendsto
      (fun x => (-rawF ν (ringEta x)/rawF ν (ringXi x)+1)*e 0 i*e 0 j+
        (polarBx ν (ringXi x)-1)*plane12 x i j+
        (polarBy ν (ringXi x) (ringEta x)-1)*plane34 x i j+
        polarQx ν (ringXi x)*scaledDXi x i*scaledDXi x j+
        polarQy ν (ringXi x) (ringEta x)*scaledDEta x i*scaledDEta x j+
        refTimeOm ν x*(e 0 i*ringOm2 x j+ringOm2 x i*e 0 j)+
        refTimeEta ν x*(e 0 i*scaledDEta x j+scaledDEta x i*e 0 j)+
        refOmEta ν x*(ringOm2 x i*scaledDEta x j+scaledDEta x i*ringOm2 x j))
      spatialInfinity (𝓝 0) := by
    simpa only [zero_mul, zero_add] using (((((((hA.add hB).add hD).add hQ).add hP).add hO).add hE).add hOE)
  have hz : Tendsto (fun x => reference ν x i j-minkowskiComponent i j) spatialInfinity (𝓝 0) := by
    refine hsum.congr' ?_
    filter_upwards [eventually_sigma_pos] with x hx
    rw [reference_folded, minkowski_split, ← plane_sum hx i j]
    ring
  have hf := hz.add (tendsto_const_nhds (x:=minkowskiComponent i j))
  simpa only [sub_add_cancel, zero_add] using hf

/-- Uniform componentwise C⁰ asymptotic flatness of the exact
frozen reference, including every spatial direction and time. -/
theorem reference_asymptotic {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ x : E, R ≤ u1 x+u2 x →
      ∀ i j : I, |reference ν x i j-minkowskiComponent i j| < δ := by
  have h : ∀ᶠ x in spatialInfinity, ∀ i j : I, |reference ν x i j-minkowskiComponent i j| < δ := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (reference_component_tendsto hν hν1 i j)) δ hδ
  obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_comap.mp h)
  exact ⟨R,fun x hx => hR (spatialSize x) hx x rfl⟩

theorem reference_outer_uniform_timelike {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : E, R ≤ u1 x+u2 x → reference ν x 0 0 ≤ -(1/2:ℝ) := by
  obtain ⟨R,hR⟩ := reference_asymptotic hν hν1 (1/2) (by norm_num)
  refine ⟨max R 1, zero_lt_one.trans_le (le_max_right R 1), fun x hx => ?_⟩
  have h := hR x ((le_max_left R 1).trans hx) 0 0
  norm_num [minkowskiComponent] at h
  linarith [(abs_lt.mp h).2]

private theorem pair_quadratic_error {a b d : ℝ} (hd : |d| ≤ 1/10) :
    -(1/20:ℝ)*(a^2+b^2) ≤ d*a*b := by
  have hab : |a*b| ≤ (a^2+b^2)/2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]
  have hprod : |d*a*b| ≤ (1/20:ℝ)*(a^2+b^2) := by
    calc
      |d*a*b| = |d| * |a*b| := by simp [abs_mul,mul_assoc]
      _ ≤ (1/10)*((a^2+b^2)/2) :=
        mul_le_mul hd hab (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  linarith [neg_abs_le (d*a*b)]

/-- A uniform positive spatial quadratic-form margin beyond a
single sufficiently large Cartesian spatial radius. -/
theorem reference_outer_uniform_spacelike {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : E, R ≤ u1 x+u2 x →
      ∀ u : E, u 0=0 → (1/2:ℝ)*(∑ i, (u i)^2) ≤ form (reference ν x) u u := by
  obtain ⟨R,hR⟩ := reference_asymptotic hν hν1 (1/10) (by norm_num)
  refine ⟨max R 1,zero_lt_one.trans_le (le_max_right R 1),fun x hx u hu => ?_⟩
  have h := hR x ((le_max_left R 1).trans hx)
  have hterm (i j : I) :
      minkowskiComponent i j*u i*u j-(1/20:ℝ)*((u i)^2+(u j)^2) ≤
        reference ν x i j*u i*u j := by
    have he := pair_quadratic_error (a:=u i) (b:=u j) (d:=reference ν x i j-minkowskiComponent i j)
      (h i j).le
    linarith only [show (reference ν x i j-minkowskiComponent i j)*u i*u j =
      reference ν x i j*u i*u j-minkowskiComponent i j*u i*u j by ring,he]
  have hs : (∑ i : I, ∑ j : I, (minkowskiComponent i j*u i*u j-
      (1/20:ℝ)*((u i)^2+(u j)^2))) ≤ ∑ i : I, ∑ j : I, reference ν x i j*u i*u j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  have he : (∑ i : I, ∑ j : I, (minkowskiComponent i j*u i*u j-
      (1/20:ℝ)*((u i)^2+(u j)^2))) = (1/2:ℝ)*(∑ i, (u i)^2) := by
    simp only [Fin.sum_univ_five,minkowskiComponent]
    norm_num [hu]
    ring
  rw [he] at hs
  exact hs

end TruthMines.Results.BlackRingRigidity
