module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Turán's finite power-sum principle

A contour version of the second power-sum inequality, with a deliberately relaxed absolute
constant. The proof chooses a circle by averaging logarithmic distances from the root moduli;
a polynomial times a rational function then expresses its contour integrand in terms of the
consecutive power sums. Repetitions in the finite family are permitted.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Set Metric MeasureTheory Filter Polynomial
open scoped BigOperators Interval Topology

private theorem shiftedLogIntegrable (a : ℝ) :
    IntervalIntegrable (fun r : ℝ => -Real.log (r-a)) volume (1/2) 1 := by
  have h := (intervalIntegral.intervalIntegrable_log' (a:=1/2-a) (b:=1-a)).neg
  convert h.comp_sub_right a using 1 <;> ring

private theorem shiftedLogIntegral_le {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∫ r in (1/2:ℝ)..1, -Real.log (r-a)) ≤ 2 := by
  rw [intervalIntegral.integral_comp_sub_right (f := fun x : ℝ => -Real.log x) a]
  have hi : IntervalIntegrable (fun x : ℝ => -Real.log x) volume (-1) 1 :=
    intervalIntegral.intervalIntegrable_log'.neg
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (-1:ℝ) 1)] (fun x : ℝ => -Real.log x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact neg_nonneg.mpr (by
      rw [← Real.log_abs]
      exact Real.log_nonpos (abs_nonneg x) (abs_le.mpr ⟨hx.1.le,hx.2⟩))
  refine (intervalIntegral.integral_mono_interval (by linarith : -1 ≤ 1/2-a)
    (by linarith : (1/2:ℝ)-a ≤ 1-a) (by linarith : 1-a ≤ 1) hn hi).trans_eq ?_
  rw [intervalIntegral.integral_neg, integral_log]
  norm_num [Real.log_neg_eq_log]

/-- There is a radius whose product of distances to all moduli is not exponentially small
in anything larger than their number. This is valid even for coincident moduli. -/
private theorem goodRadius {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1) :
    ∃ r : ℝ, 1/2 ≤ r ∧ r < 1 ∧ (∀ i, r ≠ u i) ∧
      Real.exp (-5 * (Fintype.card ι : ℝ)) ≤ ∏ i, |r-u i| := by
  classical
  let n : ℝ := Fintype.card ι
  let F := fun r : ℝ => ∑ i, -Real.log (r-u i)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hFi : IntervalIntegrable F volume (1/2) 1 := by
    dsimp [F]
    convert IntervalIntegrable.sum Finset.univ (fun i _ => shiftedLogIntegrable (u i)) using 1
    ext r
    simp only [Finset.sum_apply]
  have hF : (∫ r in (1/2:ℝ)..1, F r) ≤ 2*n := by
    dsimp [F]
    rw [intervalIntegral.integral_finsetSum (fun i _ => shiftedLogIntegrable (u i))]
    calc _ ≤ ∑ i : ι, (2:ℝ) := Finset.sum_le_sum fun i _ => shiftedLogIntegral_le (hu i) (hu' i)
      _ = 2*n := by simp [n,mul_comm]
  have hex : ∃ r : ℝ, 1/2 ≤ r ∧ r < 1 ∧ (∀ i, r ≠ u i) ∧ F r ≤ 5*n := by
    by_contra! h
    have hne : ∀ᵐ r : ℝ ∂volume, ∀ i, r ≠ u i :=
      ae_all_iff.mpr fun i => volume.ae_ne (u i)
    have hbound : (fun _ : ℝ => 5*n) ≤ᵐ[volume.restrict (Icc (1/2:ℝ) 1)] F := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne,
        ae_restrict_of_ae (volume.ae_ne (1:ℝ))] with r hr hru hr1
      exact (h r hr.1 (lt_of_le_of_ne hr.2 hr1) hru).le
    have hc : IntervalIntegrable (fun _ : ℝ => 5*n) volume (1/2) 1 :=
      intervalIntegrable_const
    have hi := intervalIntegral.integral_mono_ae_restrict (by norm_num : (1/2:ℝ) ≤ 1)
      hc hFi hbound
    rw [intervalIntegral.integral_const] at hi
    simp only [smul_eq_mul] at hi
    linarith
  obtain ⟨r,hr,hr',hne,hf⟩ := hex
  refine ⟨r,hr,hr',hne,?_⟩
  have hprod : 0 < ∏ i, |r-u i| :=
    Finset.prod_pos fun i _ => abs_pos.mpr (sub_ne_zero.mpr (hne i))
  have he : Real.log (∏ i, |r-u i|) = -F r := by
    rw [Real.log_prod fun i _ => abs_ne_zero.mpr (sub_ne_zero.mpr (hne i))]
    simp [F, Real.log_abs]
  rw [← Real.exp_log hprod, Real.exp_le_exp]
  rw [he]
  linarith

private theorem centerInvPowIntegral {r : ℝ} (hr : 0 < r) (w : ℂ) (k : ℕ) :
    (∮ z in C(0,r), w^k / z^(k+1)) =
      if k = 0 then 2 * (Real.pi:ℂ) * Complex.I else 0 := by
  have hfun : (fun z : ℂ => w^k / z^(k+1)) =
      fun z => w^k * (z-0)^(-(k:ℤ)-1) := by
    funext z
    rw [div_eq_mul_inv, sub_zero, show -(k:ℤ)-1 = -((k+1:ℕ):ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [hfun, circleIntegral.integral_const_mul]
  by_cases hk : k=0
  · subst k
    simpa using circleIntegral.integral_sub_center_inv (0:ℂ) hr.ne'
  · rw [circleIntegral.integral_sub_zpow_of_ne (by omega : -(k:ℤ)-1 ≠ -1)]
    simp [hk]

private theorem outsideInvIntegral {r : ℝ} (hr : 0 < r) {w : ℂ}
    (hw : r < ‖w‖) : (∮ z in C(0,r), (z-w)⁻¹) = 0 := by
  apply DiffContOnCl.circleIntegral_eq_zero hr.le
  apply DifferentiableOn.diffContOnCl
  intro z hz
  have hzn : z ≠ w := by
    intro h; subst z
    rw [closure_ball _ hr.ne'] at hz
    exact (not_le_of_gt hw) (by simpa [mem_closedBall_iff_norm] using hz)
  exact ((differentiableAt_id.sub_const w).inv (sub_ne_zero.mpr hzn)).differentiableWithinAt

private theorem invPoleIntegrable {r : ℝ} (hr : 0 < r) {w : ℂ}
    (hw : r ≠ ‖w‖) : CircleIntegrable (fun z : ℂ => (z-w)⁻¹) 0 r := by
  apply ContinuousOn.circleIntegrable hr.le
  apply (continuous_id.sub continuous_const).continuousOn.inv₀
  intro z hz
  apply sub_ne_zero.mpr
  intro he; change z = w at he; subst z
  exact hw (by simpa [mem_sphere_iff_norm] using (mem_sphere_iff_norm.mp hz).symm)

private theorem centerPowIntegrable {r : ℝ} (hr : 0 < r) (w : ℂ) (k : ℕ) :
    CircleIntegrable (fun z : ℂ => w^k / z^(k+1)) 0 r := by
  apply ContinuousOn.circleIntegrable hr.le
  apply continuousOn_const.div (continuous_id.pow _).continuousOn
  intro z hz
  apply pow_ne_zero
  intro h; change z = 0 at h; subst z
  exact hr.ne' (by simpa [mem_sphere_iff_norm] using (mem_sphere_iff_norm.mp hz).symm)

private theorem finitePoleIntegral {r : ℝ} (hr : 0 < r) {w : ℂ}
    (hw : r ≠ ‖w‖) (M : ℕ) :
    (∮ z in C(0,r), w^(M+1)/(z-w) / z^(M+1)) =
      if r < ‖w‖ then -(2 * (Real.pi:ℂ) * Complex.I) else 0 := by
  have hzn (z : ℂ) (hz : z ∈ sphere 0 r) : z ≠ 0 := by
    intro he; subst z
    exact hr.ne' (by simpa [mem_sphere_iff_norm] using (mem_sphere_iff_norm.mp hz).symm)
  have hzw (z : ℂ) (hz : z ∈ sphere 0 r) : z ≠ w := by
    intro he; subst z
    exact hw (by simpa [mem_sphere_iff_norm] using (mem_sphere_iff_norm.mp hz).symm)
  have heq (z : ℂ) (hz : z ∈ sphere 0 r) :
      w^(M+1)/(z-w) / z^(M+1) =
        (z-w)⁻¹ - ∑ k ∈ Finset.range (M+1), w^k/z^(k+1) := by
    have hz0 := hzn z hz
    have hzw0 := hzw z hz
    have hgeom := geom₂_sum (Ne.symm hzw0) (M+1)
    have hterm (k : ℕ) (hk : k ∈ Finset.range (M+1)) :
        w^k/z^(k+1) = (w^k*z^(M-k))/z^(M+1) := by
      have hkm : k ≤ M := by simpa using Finset.mem_range.mp hk
      field_simp
      rw [mul_assoc, ← pow_add, show k+1+(M-k)=M+1 by omega]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    simp only [Nat.add_sub_cancel] at hgeom
    rw [hgeom]
    field_simp
    ring
  rw [circleIntegral.integral_congr hr.le heq]
  have hsum : CircleIntegrable (fun z : ℂ => ∑ k ∈ Finset.range (M+1), w^k/z^(k+1)) 0 r := by
    convert CircleIntegrable.sum (Finset.range (M+1))
      (fun k _ => centerPowIntegrable hr w k) using 1
    ext z
    simp only [Finset.sum_apply]
  rw [circleIntegral.integral_sub (invPoleIntegrable hr hw) hsum]
  rw [circleIntegral.integral_fun_sum (fun k _ => centerPowIntegrable hr w k)]
  simp_rw [centerInvPowIntegral hr]
  rw [Finset.sum_ite_eq' _ _ _]
  simp only [Finset.mem_range, Nat.zero_lt_succ, ite_true]
  by_cases h : r < ‖w‖
  · rw [outsideInvIntegral hr h]
    simp [h]
  · have hh : ‖w‖ < r := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hw)
    rw [circleIntegral.integral_sub_inv_of_mem_ball (by simpa [mem_ball_iff_norm] using hh)]
    simp [h]

private theorem polynomialNumerator {ι : Type*} [Fintype ι] (u : ι → ℂ)
    (z : ℂ) (hz : ∀ i, z ≠ u i) (M : ℕ) :
    let P : ℂ[X] := ∏ i, (X-C (u i))
    P.eval z * (∑ i, (u i)^(M+1)/(z-u i)) =
      ∑ h ∈ Finset.range (Fintype.card ι + 1), P.coeff h *
        ∑ k ∈ Finset.range h, z^(h-1-k) * (∑ i, (u i)^(M+1+k)) := by
  classical
  dsimp only
  let P : ℂ[X] := ∏ i, (X-C (u i))
  let n := Fintype.card ι
  change P.eval z * _ = ∑ h ∈ Finset.range (n+1), P.coeff h * _
  have hd : P.natDegree = n := by simp [P,n]
  have hroot (i : ι) : P.eval (u i) = 0 := by
    rw [show P = ∏ i, (X-C (u i)) by rfl, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have heval (w : ℂ) : P.eval w = ∑ h ∈ Finset.range (n+1), P.coeff h * w^h := by
    rw [eval_eq_sum_range,hd]
  have hquot (i : ι) : P.eval z / (z-u i) =
      ∑ h ∈ Finset.range (n+1), P.coeff h *
        ∑ k ∈ Finset.range h, (u i)^k * z^(h-1-k) := by
    rw [← sub_zero (P.eval z), ← hroot i, heval z, heval (u i), ← Finset.sum_sub_distrib,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro h hh
    rw [← mul_sub, mul_div_assoc, geom₂_sum (Ne.symm (hz i))]
    rw [show u i-z = -(z-u i) by ring, div_neg]
    ring
  calc
    _ = ∑ i, (u i)^(M+1) * (P.eval z/(z-u i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i, ∑ h ∈ Finset.range (n+1), P.coeff h *
        ∑ k ∈ Finset.range h, z^(h-1-k) * (u i)^(M+1+k) := by
      simp_rw [hquot, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_add]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]

private theorem polynomialCoeffSum {ι : Type*} [Fintype ι] (u : ι → ℂ)
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    let P : ℂ[X] := ∏ i, (X-C (u i))
    (∑ h ∈ Finset.range (Fintype.card ι+1), ‖P.coeff h‖) ≤ 2^(Fintype.card ι) := by
  classical
  dsimp only
  let P : ℂ[X] := ∏ i, (X-C (u i))
  let n := Fintype.card ι
  change (∑ h ∈ Finset.range (n+1), ‖P.coeff h‖) ≤ 2^n
  have hd : P.natDegree = n := by simp [P,n]
  have hm (S : Finset ι) : (∏ i ∈ S, (X-C (u i))).mahlerMeasure = 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih => rw [Finset.prod_insert hi, mahlerMeasure_mul,
        mahlerMeasure_X_sub_C, max_eq_left (hu i), ih, one_mul]
  calc
    _ ≤ ∑ h ∈ Finset.range (n+1), (n.choose h : ℝ) := by
      apply Finset.sum_le_sum
      intro h hh
      simpa [hd, hm Finset.univ, P] using norm_coeff_le_choose_mul_mahlerMeasure h P
    _ = _ := by exact_mod_cast Nat.sum_range_choose n

private theorem normalizedContourLower {ι : Type*} [Fintype ι] (u : ι → ℂ)
    {r : ℝ} (hr : 0 < r) (hne : ∀ i, r ≠ ‖u i‖)
    (hout : ∃ i, r < ‖u i‖) (M : ℕ) :
    1 ≤ ‖(2*(Real.pi:ℂ)*Complex.I)⁻¹ •
      ∮ z in C(0,r), (∑ i, (u i)^(M+1)/(z-u i)) / z^(M+1)‖ := by
  classical
  have hintegrable (i : ι) : CircleIntegrable (fun z : ℂ => (u i)^(M+1)/(z-u i)/z^(M+1)) 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    apply (continuousOn_const.div (continuous_id.sub continuous_const).continuousOn ?_).div
      (continuous_id.pow _).continuousOn
    · intro z hz
      apply pow_ne_zero
      intro h
      change z = 0 at h
      subst z
      exact hr.ne' (by simpa [mem_sphere_iff_norm] using (mem_sphere_iff_norm.mp hz).symm)
    · intro z hz
      apply sub_ne_zero.mpr
      intro h
      change z = u i at h
      subst z
      exact hne i (by simpa [mem_sphere_iff_norm] using (mem_sphere_iff_norm.mp hz).symm)
  simp_rw [Finset.sum_div, circleIntegral.integral_fun_sum (fun i _ => hintegrable i),
    finitePoleIntegral hr (hne _) M]
  let S : Finset ι := Finset.univ.filter (fun i => r < ‖u i‖)
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := hout
    exact ⟨i,by simp [S,hi]⟩
  have hsum : (∑ i, if r < ‖u i‖ then -(2*(Real.pi:ℂ)*Complex.I) else 0) =
      -(S.card : ℂ) * (2*(Real.pi:ℂ)*Complex.I) := by
    rw [← Finset.sum_filter]
    simp [S, nsmul_eq_mul, neg_mul]
  rw [hsum, smul_eq_mul]
  have hπ : (2*(Real.pi:ℂ)*Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [mul_comm _ (-(S.card:ℂ)*_), mul_assoc, mul_inv_cancel₀ hπ, mul_one, norm_neg]
  simp only [Complex.norm_natCast]
  exact_mod_cast hs.card_pos

private theorem halfPow_ge_exp (M : ℕ) :
    Real.exp (-(M:ℝ)) ≤ (1/2:ℝ)^M := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hp : (2:ℝ)^M ≤ Real.exp (M:ℝ) := by
    rw [← mul_one (M:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h _
  rw [Real.exp_neg, one_div, inv_pow]
  exact inv_anti₀ (by positivity) hp

/-- Unit-disc normalization of the power-sum lemma. -/
private theorem turanNormalized {ι : Type*} [Fintype ι] (u : ι → ℂ)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hmax : ∃ i, ‖u i‖ = 1)
    (M : ℕ) (hM : Fintype.card ι ≤ M) :
    ∃ l ∈ Finset.Icc (M+1) (M+Fintype.card ι), Real.exp (-9*(M:ℝ)) ≤ ‖∑ i, (u i)^l‖ := by
  classical
  obtain ⟨imax,himax⟩ := hmax
  let : Nonempty ι := ⟨imax⟩
  let n := Fintype.card ι
  have hn : 0 < n := Fintype.card_pos
  have hMpos : 0 < M := hn.trans_le hM
  obtain ⟨r,hr,hr',hne,hprod⟩ := goodRadius (fun i => ‖u i‖) (fun i => norm_nonneg _) hu
  have hr0 : 0 < r := by linarith
  let P : ℂ[X] := ∏ i, (X-C (u i))
  let B : ℝ := Real.exp (-9*(M:ℝ))
  by_contra! h
  have hH (z : ℂ) (hz : z ∈ sphere 0 r) :
      ‖∑ i, (u i)^(M+1)/(z-u i)‖ ≤ Real.exp (5*(n:ℝ)) * n * 2^n * B := by
    have hzr : ‖z‖ = r := by simpa [mem_sphere_iff_norm] using hz
    have hzw (i : ι) : z ≠ u i := by
      intro e
      exact hne i (hzr.symm.trans (congrArg norm e))
    have hP : Real.exp (-5*(n:ℝ)) ≤ ‖P.eval z‖ := by
      rw [show P = ∏ i, (X-C (u i)) by rfl, eval_prod, norm_prod]
      refine hprod.trans (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_)
      simpa [hzr] using abs_norm_sub_norm_le z (u i)
    have hPb : 0 < ‖P.eval z‖ := (Real.exp_pos _).trans_le hP
    have hnum := polynomialNumerator u z hzw M
    change P.eval z * _ = ∑ j ∈ Finset.range (n+1), P.coeff j * _ at hnum
    have hbound (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
        ‖∑ k ∈ Finset.range j, z^(j-1-k) * (∑ i, (u i)^(M+1+k))‖ ≤ (n:ℝ)*B := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ k ∈ Finset.range j, B := by
          apply Finset.sum_le_sum
          intro k hk
          rw [norm_mul,norm_pow,hzr]
          have hk' : k < j := Finset.mem_range.mp hk
          have hj' : j ≤ n := by simpa using Finset.mem_range.mp hj
          have hl : M+1+k ∈ Finset.Icc (M+1) (M+n) :=
            Finset.mem_Icc.mpr ⟨by omega,by omega⟩
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr0.le hr'.le) |>.trans
            ((h _ hl).le)
        _ ≤ _ := by
          simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
          gcongr
          exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hPH : ‖P.eval z * (∑ i, (u i)^(M+1)/(z-u i))‖ ≤ n * 2^n * B := by
      rw [hnum]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ j ∈ Finset.range (n+1), ‖P.coeff j‖ * ((n:ℝ)*B) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hbound j hj) (norm_nonneg _)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          have hcoeff := polynomialCoeffSum u hu
          change (∑ j ∈ Finset.range (n+1), ‖P.coeff j‖) ≤ 2^n at hcoeff
          exact (mul_le_mul_of_nonneg_right hcoeff (by unfold B; positivity)).trans_eq (by ring)
    rw [norm_mul] at hPH
    have he : Real.exp (-5*(n:ℝ)) * ‖∑ i, (u i)^(M+1)/(z-u i)‖ ≤ (n:ℝ)*2^n*B :=
      (mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans hPH
    have he' : ‖∑ i, (u i)^(M+1)/(z-u i)‖ ≤ (n:ℝ)*2^n*B/Real.exp (-5*(n:ℝ)) :=
      (le_div_iff₀ (Real.exp_pos (-5*(n:ℝ)))).mpr (by rw [mul_comm]; exact he)
    rw [div_eq_mul_inv, ← Real.exp_neg, show -(-5*(n:ℝ))=5*(n:ℝ) by ring] at he'
    exact he'.trans_eq (by ring)
  let D := Real.exp (5*(n:ℝ)) * n * 2^n * B
  have hnorm (z : ℂ) (hz : z ∈ sphere 0 r) :
      ‖(∑ i, (u i)^(M+1)/(z-u i)) / z^(M+1)‖ ≤ D / r^(M+1) := by
    rw [norm_div,norm_pow, show ‖z‖=r by simpa [mem_sphere_iff_norm] using hz]
    exact div_le_div_of_nonneg_right (hH z hz) (by positivity)
  have hl := normalizedContourLower u hr0 hne ⟨imax,himax.symm ▸ hr'⟩ M
  have hi := hl.trans (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr0.le hnorm)
  have hpow : r^M ≤ D := by
    have h1 : 1 ≤ D/r^M := by
      convert hi using 1
      rw [pow_succ]
      field_simp
    simpa using (le_div_iff₀ (by positivity : 0 < r^M)).mp h1
  have hnM : (n:ℝ) ≤ M := by exact_mod_cast hM
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h2n : (2:ℝ)^n ≤ Real.exp (n:ℝ) := by
    rw [← mul_one (n:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h2 _
  have hD : D ≤ Real.exp (-2*(M:ℝ)) := by
    calc
      _ ≤ Real.exp (5*(M:ℝ)) * Real.exp (M:ℝ) * Real.exp (M:ℝ) * B := by
        unfold D
        gcongr
        · exact (show (n:ℝ) ≤ Real.exp (n:ℝ) by linarith [Real.add_one_le_exp (n:ℝ)]).trans (Real.exp_le_exp.mpr hnM)
        · exact h2n.trans (Real.exp_le_exp.mpr hnM)
      _ = _ := by unfold B; rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]; congr 1; ring
  have hmin : Real.exp (-(M:ℝ)) ≤ r^M :=
    (halfPow_ge_exp M).trans (pow_le_pow_left₀ (by norm_num) hr _)
  have hx := hmin.trans (hpow.trans hD)
  rw [Real.exp_le_exp] at hx
  exact (not_le_of_gt (by exact_mod_cast hMpos : (0:ℝ) < M)) (by linarith)


/-- A relaxed Turán second power-sum theorem in the range used for zero detection:
if the largest modulus is at least one third and the starting index `M` is at least
the number of terms, some power sum in the next block of length equal to that number
has modulus at least `exp(-13M)`. This exponentially decaying lower bound is uniform
in the placement and multiplicities of the terms. -/
theorem turan_power_sum {ι : Type*} [Fintype ι] (u : ι → ℂ)
    (hmax : ∃ i, 1/3 ≤ ‖u i‖)
    (M : ℕ) (hM : Fintype.card ι ≤ M) :
    ∃ l ∈ Finset.Icc (M+1) (M+Fintype.card ι), Real.exp (-13*(M:ℝ)) ≤ ‖∑ i, (u i)^l‖ := by
  classical
  obtain ⟨i,hi⟩ := hmax
  obtain ⟨j,hj,hjmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖u i‖)
    ⟨i,Finset.mem_univ _⟩
  have hjlo : (1/3:ℝ) ≤ ‖u j‖ := hi.trans (hjmax i (Finset.mem_univ i))
  have hj0 : u j ≠ 0 := by
    intro h
    rw [h,norm_zero] at hjlo
    norm_num at hjlo
  let v := fun i => u i/u j
  have hv (i : ι) : ‖v i‖ ≤ 1 := by
    dsimp [v]
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hj0)).mpr (hjmax i (Finset.mem_univ i))
  have hvm : ∃ i, ‖v i‖ = 1 := ⟨j,by simp [v,hj0]⟩
  obtain ⟨l,hl,hlb⟩ := turanNormalized v hv hvm M hM
  refine ⟨l,hl,?_⟩
  have hpow : ‖u j‖^l * ‖∑ i, (v i)^l‖ = ‖∑ i, (u i)^l‖ := by
    rw [← norm_pow,← norm_mul,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_pow]
    simp [v,div_eq_mul_inv,mul_comm (u j),hj0]
  have he2 : Real.exp (-2:ℝ) ≤ 1/3 := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (2:ℝ)])
  have hlow : Real.exp (-4*(M:ℝ)) ≤ ‖u j‖^l := by
    have hL : (l:ℝ) ≤ 2*M := by exact_mod_cast (show l ≤ 2*M by
      have := (Finset.mem_Icc.mp hl).2; omega)
    calc
      _ ≤ Real.exp ((l:ℝ)*(-2)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-2:ℝ))^l := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (he2.trans hjlo) _
  rw [← hpow]
  calc
    _ = Real.exp (-4*(M:ℝ))*Real.exp (-9*(M:ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul hlow hlb (Real.exp_pos _).le (pow_nonneg (norm_nonneg _) _)

end TruthMines.Core.NumberTheory.Analytic
