/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskBoundedGradientExponential
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-! # Local conformal-factor integrability by genuine Hölder transfer

For the target variables q = σ + p, an exponential bound at any order
s > 2 for q and the actual Dirichlet energy bound for p yield a
strictly superintegrable conformal density exp(2σ), on the same disk.
This is the step (5.6), independent of how the q bound is established.
-/

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- The actual two-factor Hölder estimate with the conjugate orders
s/t and s/(s-t). The second moment uses the absolute value of p. -/
theorem disk_conformal_exponential_holder {p q : Plane→ℝ} (c : Plane) {R s t Q P : ℝ}
    (ht : 0<t) (hts : t<s) (hQ : 0≤Q) (_hP : 0≤P)
    (hp : ContinuousOn p (closedBall c R)) (hq : ContinuousOn q (closedBall c R))
    (hqbound : (∫ x in ball c R,Real.exp (s*q x))≤Q)
    (hpbound : (∫ x in ball c R,Real.exp ((t*s/(s-t))*|p x|))≤P) :
    IntegrableOn (fun x=>Real.exp (t*(q x-p x))) (ball c R)∧
    (∫ x in ball c R,Real.exp (t*(q x-p x)))≤Q^(t/s)*P^((s-t)/s) := by
  let μ : Measure Plane := volume.restrict (ball c R)
  let a := s/t
  let b := s/(s-t)
  have hs : 0<s := ht.trans hts
  have hab : a.HolderConjugate b := by
    apply Real.holderConjugate_iff.mpr
    constructor
    · exact (lt_div_iff₀ ht).2 (by simpa using hts)
    · dsimp [a,b]
      field_simp
      ring
  have ha : 0<a := hab.pos
  have hb : 0<b := hab.symm.pos
  let f (x : Plane) := Real.exp (t*q x)
  let g (x : Plane) := Real.exp (t*|p x|)
  have hf : ContinuousOn f (closedBall c R) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hq)
  have hg : ContinuousOn g (closedBall c R) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hp.abs)
  have hfmeas : AEStronglyMeasurable f μ :=
    (hf.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hgmeas : AEStronglyMeasurable g μ :=
    (hg.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hfa (x : Plane) : f x ^ a=Real.exp (s*q x) := by
    dsimp [a,f]
    rw [←Real.exp_mul]
    congr 1
    field_simp
  have hgb (x : Plane) : g x ^ b=Real.exp ((t*s/(s-t))*|p x|) := by
    dsimp [b,g]
    rw [←Real.exp_mul]
    congr 1
    ring
  have hfpos (x : Plane) : 0≤f x := (Real.exp_pos _).le
  have hgpos (x : Plane) : 0≤g x := (Real.exp_pos _).le
  have hflp : MemLp f (ENNReal.ofReal a) μ := by
    apply (integrable_norm_rpow_iff hfmeas (by simp [ha]) ENNReal.ofReal_ne_top).mp
    simp only [ENNReal.toReal_ofReal ha.le,Real.norm_eq_abs,abs_of_nonneg (hfpos _)]
    rw [show (fun x=>f x ^ a)=(fun x=>Real.exp (s*q x)) from funext hfa]
    exact ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hq)).integrableOn_compact
      (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hglp : MemLp g (ENNReal.ofReal b) μ := by
    apply (integrable_norm_rpow_iff hgmeas (by simp [hb]) ENNReal.ofReal_ne_top).mp
    simp only [ENNReal.toReal_ofReal hb.le,Real.norm_eq_abs,abs_of_nonneg (hgpos _)]
    rw [show (fun x=>g x ^ b)=(fun x=>Real.exp ((t*s/(s-t))*|p x|)) from funext hgb]
    exact ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hp.abs)).integrableOn_compact
      (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hab
    (Eventually.of_forall fun x=>show 0≤f x from (Real.exp_pos _).le)
    (Eventually.of_forall fun x=>show 0≤g x from (Real.exp_pos _).le)
    hflp hglp
  simp_rw [hfa,hgb] at H
  have hia : 1/a=t/s := by dsimp [a];field_simp
  have hib : 1/b=(s-t)/s := by dsimp [b];field_simp
  rw [hia,hib] at H
  have hi : IntegrableOn (fun x=>Real.exp (t*(q x-p x))) (ball c R) :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hq.sub hp))).integrableOn_compact
      (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hfg : IntegrableOn (fun x=>f x*g x) (ball c R) :=
    ((hf.mul hg).integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ x in ball c R,f x*g x := by
      apply setIntegral_mono_on hi hfg measurableSet_ball
      intro x _
      dsimp [f,g]
      rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (p x)) ht.le])
    _ ≤ _ := H.trans (mul_le_mul
      (Real.rpow_le_rpow (integral_nonneg fun _=>(Real.exp_pos _).le) hqbound (by positivity))
      (Real.rpow_le_rpow (integral_nonneg fun _=>(Real.exp_pos _).le) hpbound (by positivity))
      (Real.rpow_nonneg (integral_nonneg fun _=>(Real.exp_pos _).le) _) (Real.rpow_nonneg hQ _))

/-- The genuine density e^{2(q-p)} is locally bounded in L^{1+δ}.
The exponent t/2 exceeds one for every choice 2 < t < s. -/
theorem disk_conformal_exponential_uniform (p q : ℕ→Plane→ℝ) (c : Plane)
    {R S E M s t Q : ℝ} (hR : 0<R) (hRS : 3*R<S) (hE : 0≤E)
    (ht : 2<t) (hts : t<s) (hQ : 0≤Q)
    (hp : ∀ᶠ n in atTop,ContDiffOn ℝ ∞ (p n) (ball c S))
    (hq : ∀ᶠ n in atTop,ContinuousOn (q n) (closedBall c R))
    (hgrad : ∀ᶠ n in atTop,diskDirichletEnergy (p n) c R≤E)
    (hmass : ∀ᶠ n in atTop,(∫ x in ball c R,|p n x|)≤M)
    (hqbound : ∀ᶠ n in atTop,(∫ x in ball c R,Real.exp (s*q n x))≤Q) :
    ∃ C≥0,∀ᶠ n in atTop,
      MemLp (fun x=>Real.exp (2*(q n x-p n x))) (ENNReal.ofReal (t/2))
        (volume.restrict (ball c R))∧
      IntegrableOn (fun x=>Real.exp (t*(q n x-p n x))) (ball c R)∧
      (∫ x in ball c R,Real.exp (t*(q n x-p n x)))≤C := by
  have ht0 : 0<t := by linarith
  have hs : 0<s := ht0.trans hts
  obtain ⟨P,hP,h⟩ := disk_boundedEnergy_exponential_uniform p c hR hRS hE
    (s:=t*s/(s-t)) (by positivity) hp hgrad hmass
  refine ⟨Q^(t/s)*P^((s-t)/s),by positivity,?_⟩
  filter_upwards [hp,hq,h,hqbound] with n hn hqn hpbound hqbound'
  have hpn := hn.continuousOn.mono (closedBall_subset_ball (by linarith : R<S))
  obtain ⟨hi,hb⟩ := disk_conformal_exponential_holder c ht0 hts hQ hP hpn hqn hqbound' hpbound.2
  refine ⟨?_,hi,hb⟩
  let f (x : Plane) := Real.exp (2*(q n x-p n x))
  have hfc : ContinuousOn f (closedBall c R) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hqn.sub hpn))
  have ht2 : 0<t/2 := by positivity
  apply (integrable_norm_rpow_iff ((hfc.mono ball_subset_closedBall).aestronglyMeasurable
    measurableSet_ball) (by simp [ht2]) ENNReal.ofReal_ne_top).mp
  have hfpos (x : Plane) : 0≤f x := (Real.exp_pos _).le
  simp only [ENNReal.toReal_ofReal ht2.le,Real.norm_eq_abs,abs_of_nonneg (hfpos _)]
  have hpow (x : Plane) : f x ^ (t/2)=Real.exp (t*(q n x-p n x)) := by
    dsimp [f]
    rw [←Real.exp_mul]
    congr 1
    ring
  simpa only [hpow,IntegrableOn] using hi

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
