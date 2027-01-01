/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMoserBallStep3
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
import Mathlib.Tactic

/-! The ordinary moment form of the Moser iteration. An integer-power
induction bounds its finite products; continuity and the positive volume
of open balls turn arbitrarily high moment bounds into the pointwise
local estimate. The localization preserves the genuine derivative germs
and the actual conductivity inequality on the smaller closed ball. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.MoserLocal

def moserRadius (R:ℝ)(n:ℕ):ℝ:=5*R/4+R/(4*(2:ℝ)^n)

private theorem moserRadius_bounds {R:ℝ}(hR:0<R)(n:ℕ):
    5*R/4<moserRadius R n ∧ moserRadius R n≤3*R/2:=by
  unfold moserRadius
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  · have H:1≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
    have C:R/(4*2^n)≤R/4:=(div_le_iff₀ (by positivity)).2 (by nlinarith)
    linarith

private theorem moserRadius_gap {R:ℝ}(hR:0<R)(n:ℕ):
    moserRadius R n-moserRadius R (n+1)=R/(8*(2:ℝ)^n):=by
  unfold moserRadius
  rw [pow_succ]
  field_simp [(pow_pos (by norm_num : (0:ℝ)<2) n).ne']
  ring

def moserIterationBase (R κ:ℝ):ℝ:=max 4 (64*moserStepConstant κ/R^2)

theorem moserIterationBase_ge (R κ:ℝ):1≤moserIterationBase R κ:=
  (by norm_num : (1:ℝ)≤4).trans (le_max_left _ _)

private theorem step_coefficient {R κ:ℝ}(hR:0<R)(n:ℕ):
    moserStepConstant κ/(moserRadius R n-moserRadius R (n+1))^2≤
      moserIterationBase R κ^(n+1):=by
  rw [moserRadius_gap hR]
  have h2:0<(2:ℝ)^n:=by positivity
  have E:moserStepConstant κ/(R/(8*(2:ℝ)^n))^2=
      (64*moserStepConstant κ/R^2)*(4:ℝ)^n:=by
    have hp:(4:ℝ)^n=((2:ℝ)^n)^2:=by
      calc _=((2:ℝ)^2)^n:=by norm_num
        _=_:=by rw [←pow_mul,←pow_mul,mul_comm 2 n]
    rw [hp,div_pow]
    field_simp [hR.ne',h2.ne']
    ring
  rw [E,pow_succ]
  have A:0≤moserIterationBase R κ:=(moserIterationBase_ge R κ).trans' zero_le_one
  calc _≤moserIterationBase R κ*(moserIterationBase R κ)^n:=
        mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _)
          (by positivity) A
    _=_:=by ring

/-- Finite iteration arithmetic. The factor A^(2n+3) records a
geometrically summable reserve for the growth of cutoff constants. -/
private theorem bounded_moments {A:ℝ}(hA:1≤A)(I:ℕ→ℝ)(hI:∀n,0≤I n)
    (hstep:∀n,I (n+1)≤(A^(n+1)*I n)^3):
    ∀n,I n≤(A^3*I 0)^(3^n:ℕ):=by
  have hA0:0≤A:=zero_le_one.trans hA
  have Aux:∀n,I n*A^(2*n+3)≤(A^3*I 0)^(3^n:ℕ):=by
    intro n
    induction n with
    | zero => simp [mul_comm]
    | succ n ih =>
      have hm:0≤I n*A^(2*n+3):=mul_nonneg (hI n) (pow_nonneg hA0 _)
      calc I (n+1)*A^(2*(n+1)+3)≤(A^(n+1)*I n)^3*A^(2*(n+1)+3):=
            mul_le_mul_of_nonneg_right (hstep n) (pow_nonneg hA0 _)
        _=I n^3*A^((n+1)*3+(2*(n+1)+3)):=by rw [mul_pow,←pow_mul,pow_add];ring
        _≤I n^3*A^((2*n+3)*3):=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by omega)) (pow_nonneg (hI n) _)
        _=(I n*A^(2*n+3))^3:=by rw [mul_pow,←pow_mul]
        _≤((A^3*I 0)^(3^n:ℕ))^3:=pow_le_pow_left₀ hm ih _
        _=(A^3*I 0)^(3^(n+1):ℕ):=by rw [←pow_mul,pow_succ (3:ℕ) n]
  intro n
  have H:1≤A^(2*n+3):=one_le_pow₀ hA
  exact (le_mul_of_one_le_right (hI n) H).trans (Aux n)

private theorem nat_le_three_pow (n:ℕ):n≤3^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ]
    have H:0<(3:ℕ)^n:=pow_pos (by decide) _
    omega

private theorem pointwise_of_moments (u:E→ℝ)(hu:Continuous u)(c:E){R B:ℝ}
    (hR:0<R)(hB:0≤B)
    (hMom:∀n,(∫ x in ball c (moserRadius R n),(u x^2)^(3^n:ℕ))≤B^(3^n:ℕ)):
    ∀z∈closedBall c R,u z^2≤B:=by
  intro z hz
  by_contra hn
  have hn':B<u z^2:=lt_of_not_ge hn
  let m:ℝ:=(B+u z^2)/2
  have hm:0<m:=by dsimp [m];linarith [hn']
  have hBm:B<m:=by dsimp [m];linarith [hn']
  have hzm:m<u z^2:=by dsimp [m];linarith [hn']
  have near:IsOpen {x:E|m<u x^2}:=isOpen_lt continuous_const (hu.pow 2)
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp near z hzm
  let d:=min ε (R/8)
  have hd:0<d:=lt_min hε (by positivity)
  have hdin:ball z d⊆{x:E|m<u x^2}:=(ball_subset_ball (min_le_left _ _)).trans hball
  have hsub(n:ℕ):ball z d⊆ball c (moserRadius R n):=by
    intro x hx
    rw [mem_ball] at hx ⊢
    have hz':dist z c≤R:=hz
    have hd':d≤R/8:=min_le_right _ _
    have H:5*R/4<moserRadius R n:=(moserRadius_bounds hR n).1
    linarith [dist_triangle x z c]
  let V:ℝ:=volume.real (ball z d)
  have hV:0<V:=ENNReal.toReal_pos (measure_ball_pos volume _ hd).ne' measure_ball_lt_top.ne
  have hh(n:ℕ):V*m^(3^n:ℕ)≤B^(3^n:ℕ):=by
    calc _=∫ _ in ball z d,m^(3^n:ℕ):=by
          rw [setIntegral_const]
          rfl
      _≤∫ x in ball z d,(u x^2)^(3^n:ℕ):=by
          apply setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            (continuous_integrableOn_ball3 ((hu.pow 2).pow _) z d) measurableSet_ball
          intro x hx
          exact pow_le_pow_left₀ hm.le (hdin hx).le _
      _≤∫ x in ball c (moserRadius R n),(u x^2)^(3^n:ℕ):=
        setIntegral_mono_set (continuous_integrableOn_ball3 ((hu.pow 2).pow _) c _)
          (Eventually.of_forall fun x=>pow_nonneg (sq_nonneg _) _)
          (Eventually.of_forall (hsub n))
      _≤_:=hMom n
  have hq:0≤B/m:=div_nonneg hB hm.le
  have hq':B/m<1:=(div_lt_one hm).2 hBm
  obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one hV hq'
  have nn:n≤3^n:=nat_le_three_pow n
  have Hq: (B/m)^(3^n:ℕ)≤(B/m)^n:=by
    obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le nn
    rw [hk,pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hq _) (pow_le_one₀ hq hq'.le)
  have Vle:V≤(B/m)^(3^n:ℕ):=by
    rw [div_pow]
    exact (le_div_iff₀ (pow_pos hm _)).2 (hh n)
  exact (not_lt_of_ge (Vle.trans Hq)) hn

/-- The smooth subsolution estimate on a smaller ball, using only
uniform ellipticity on the compact outer ball. -/
theorem smooth_subsolution_local_bound3 (a u:E→ℝ)(ha:ContDiff ℝ ∞ a)(hu:ContDiff ℝ ∞ u)
    (c:E){R κ:ℝ}(hR:0<R)(hκ:1≤κ)
    (hp:∀x∈closedBall c (3*R/2),1/κ≤a x ∧ a x≤κ ∧ 0≤u x ∧ 0≤conductivityDiv a u x):
    ∀x∈closedBall c R,u x≤Real.sqrt (moserIterationBase R κ^3)*
      Real.sqrt (∫ z in ball c (3*R/2),u z^2):=by
  let A:=moserIterationBase R κ
  let I:=fun n:ℕ=>∫ x in ball c (moserRadius R n),(u x^2)^(3^n:ℕ)
  have I0(n:ℕ):0≤I n:=setIntegral_nonneg measurableSet_ball fun x _=>pow_nonneg (sq_nonneg _) _
  have hA:1≤A:=moserIterationBase_ge R κ
  have step(n:ℕ):I (n+1)≤(A^(n+1)*I n)^3:=by
    have Hgap:=moserRadius_gap hR n
    have hsr:moserRadius R (n+1)<moserRadius R n:=sub_pos.mp (Hgap.symm ▸ (by positivity))
    have hs:0<moserRadius R (n+1):=lt_trans (by positivity) (moserRadius_bounds hR (n+1)).1
    let w:=fun x=>u x^(3^n:ℕ)
    have hw:ContDiff ℝ ∞ w:=hu.pow _
    have hp':∀x∈closedBall c (moserRadius R n),1/κ≤a x ∧ a x≤κ ∧ 0≤w x ∧ 0≤conductivityDiv a w x:=by
      intro x hx
      have H:=hp x (closedBall_subset_closedBall (moserRadius_bounds hR n).2 hx)
      exact ⟨H.1,H.2.1,pow_nonneg H.2.2.1 _,
        conductivityDiv_pow_nonneg a u ha hu _ ((div_nonneg zero_le_one (by linarith : 0≤κ)).trans H.1)
          H.2.2.1 H.2.2.2⟩
    have E6:(fun x=>w x^6)=fun x=>(u x^2)^(3^(n+1):ℕ):=by
      funext x
      unfold w
      rw [←pow_mul,←pow_mul,pow_succ]
      congr 1
      ring
    have E2:(fun x=>w x^2)=fun x=>(u x^2)^(3^n:ℕ):=by
      funext x
      unfold w
      rw [←pow_mul,←pow_mul,mul_comm (3^n) 2]
    have H:=moser_ball_step a w ha hw c hs hsr hκ hp'
    rw [E6,E2] at H
    change I (n+1)≤(moserStepConstant κ/(moserRadius R n-moserRadius R (n+1))^2*I n)^3 at H
    exact H.trans (pow_le_pow_left₀ (mul_nonneg (div_nonneg (moserStepConstant_nonneg κ) (sq_nonneg _)) (I0 n))
      (mul_le_mul_of_nonneg_right (step_coefficient (κ:=κ) hR n) (I0 n)) _)
  have B0:0≤A^3*I 0:=mul_nonneg (pow_nonneg (zero_le_one.trans hA) _) (I0 0)
  have H:=pointwise_of_moments u hu.continuous c hR B0 (bounded_moments hA I I0 step)
  intro x hx
  have h:=H x hx
  have hnorm:0≤Real.sqrt (A^3*I 0):=Real.sqrt_nonneg _
  have hu':u x≤Real.sqrt (A^3*I 0):=by
    nlinarith only [h,Real.sq_sqrt B0,hnorm,sq_nonneg (u x-Real.sqrt (A^3*I 0))]
  have E:I 0=∫ z in ball c (3*R/2),u z^2:=by
    unfold I
    rw [show moserRadius R 0=3*R/2 by unfold moserRadius;norm_num;ring]
    norm_num
  rw [Real.sqrt_mul (pow_nonneg (zero_le_one.trans hA) _),E] at hu'
  exact hu'

/-- Moser local boundedness of a genuine smooth nonnegative scalar
divergence subsolution. The outer L² integrability is explicit:
smoothness on the open ball alone need not imply that integrability.
The constant depends on the fixed radius and ellipticity bound, not
on the functions or derivatives of the coefficient. -/
theorem weighted_positive_subsolution_local_bound {R κ:ℝ}(hR:0<R)(hκ:1≤κ):
    ∃C≥0,∀(c:E)(a u:E→ℝ),
      ContDiffOn ℝ ∞ a (ball c (2*R))→ContDiffOn ℝ ∞ u (ball c (2*R))→
      IntegrableOn (fun x=>u x^2) (ball c (2*R))→
      (∀x∈ball c (2*R),1/κ≤a x ∧ a x≤κ ∧ 0≤u x ∧ 0≤conductivityDiv a u x)→
      ∀x∈closedBall c R,u x≤C*Real.sqrt (∫ y in ball c (2*R),u y^2):=by
  let C:=Real.sqrt (moserIterationBase R κ^3)
  refine ⟨C,Real.sqrt_nonneg _,?_⟩
  intro c a u ha hu hI hp x hx
  let K:=closedBall c (3*R/2)
  let U:=ball c (2*R)
  have hKU:K⊆U:=closedBall_subset_ball (by linarith)
  obtain ⟨a',ha',_,haeq⟩:=exists_compact_smooth_extension (isCompact_closedBall c (3*R/2)) isOpen_ball hKU
    (fun z hz=>ha.contDiffAt (isOpen_ball.mem_nhds hz))
  obtain ⟨u',hu',_,hueq⟩:=exists_compact_smooth_extension (isCompact_closedBall c (3*R/2)) isOpen_ball hKU
    (fun z hz=>hu.contDiffAt (isOpen_ball.mem_nhds hz))
  have hp':∀z∈K,1/κ≤a' z ∧ a' z≤κ ∧ 0≤u' z ∧ 0≤conductivityDiv a' u' z:=by
    intro z hz
    rw [(haeq z hz).self_of_nhds,(hueq z hz).self_of_nhds,
      conductivityDiv_congr_of_eventuallyEq (haeq z hz) (hueq z hz)]
    exact hp z (hKU hz)
  have H:=smooth_subsolution_local_bound3 a' u' ha' hu' c hR hκ hp' x hx
  have E:(∫ z in ball c (3*R/2),u' z^2)=∫ z in ball c (3*R/2),u z^2:=by
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    change u' z^2=u z^2
    rw [(hueq z (ball_subset_closedBall hz)).self_of_nhds]
  rw [(hueq x (closedBall_subset_closedBall (by linarith) hx)).self_of_nhds,E] at H
  exact H.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (setIntegral_mono_set hI (Eventually.of_forall fun y=>sq_nonneg _)
      (Eventually.of_forall (ball_subset_ball (by linarith))))) (Real.sqrt_nonneg _))

end TruthMines.Results.KerrDeSitterUniqueness.MoserLocal
