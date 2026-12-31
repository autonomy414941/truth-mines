/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonPartialCalculus
public import TruthMines.Core.Analysis.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth radial division on genuine normal-coordinate cylinders

The radial coordinate of a normal chart is the actual signed distance.
For an open transverse domain and a radius bound, the coordinate
segment from radial zero to any point stays in its cylinder. The Core
local parameter-dependent integral theorem therefore gives smooth
division by the signed radius, including at the horizon.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter intervalIntegral
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def radialScale (s : ℝ) (x : E) : E := x + ((s-1)*x 1) • e 1

@[simp] lemma radialScale_radial (s : ℝ) (x : E) :
    radialScale s x 1 = s*x 1 := by simp [radialScale,e]; ring

lemma radialScale_other (s : ℝ) (x : E) {i : I} (hi : i≠1) :
    radialScale s x i=x i := by simp [radialScale,e,hi]

@[simp] lemma radialScale_one (x : E) : radialScale 1 x=x := by simp [radialScale]

@[simp] lemma radialScale_zero_scale (s : ℝ) (x : E) :
    radialScale 0 (radialScale s x) = radialScale 0 x := by
  funext i
  by_cases hi : i=1
  · subst i; simp
  · rw [radialScale_other 0 _ hi,radialScale_other s _ hi,radialScale_other 0 _ hi]

lemma radialScale_smooth :
    ContDiff ℝ ∞ (fun z : E × ℝ => radialScale z.2 z.1) := by
  have h : ContDiff ℝ ∞ (fun z : E × ℝ => z.1 1) :=
    (ContinuousLinearMap.proj (1:I) : E→L[ℝ]ℝ).contDiff.comp contDiff_fst
  exact contDiff_fst.add (((contDiff_snd.sub contDiff_const).mul h).smul contDiff_const)

lemma radialScale_hasDerivAt (x : E) (s : ℝ) :
    HasDerivAt (fun t => radialScale t x) (x 1 • e 1) s := by
  unfold radialScale
  have h := ((hasDerivAt_id s).sub_const 1).mul_const (x 1)
  simpa using (h.smul_const (e 1)).const_add x

def radialCylinder (U : Set E) (R : ℝ) : Set E :=
  {x | radialScale 0 x∈U ∧ |x 1|<R}

lemma radialCylinder_open {U : Set E} (hU : IsOpen U) (R : ℝ) :
    IsOpen (radialCylinder U R) := by
  have h0 : Continuous (radialScale 0 : E→E) :=
    radialScale_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  exact (hU.preimage h0).inter
    (isOpen_lt (continuous_abs.comp (continuous_apply (1:I))) continuous_const)

lemma radialCylinder_scale {U : Set E} {R s : ℝ} {x : E}
    (hx : x∈radialCylinder U R) (hr : |s*x 1|<R) :
    radialScale s x∈radialCylinder U R := by
  exact ⟨by simpa using hx.1,by simpa only [radialScale_radial] using hr⟩

lemma radialCylinder_scale_unit {U : Set E} {R s : ℝ} {x : E}
    (hx : x∈radialCylinder U R) (hs : s∈Icc (0:ℝ) 1) :
    radialScale s x∈radialCylinder U R := by
  apply radialCylinder_scale hx
  rw [abs_mul,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt hx.2

def radialDivision (f : E→ℝ) (x : E) : ℝ := ∫ s in (0:ℝ)..1, D 1 f (radialScale s x)

lemma radialDivision_smooth {U : Set E} {R : ℝ} (hU : IsOpen U)
    {f : E→ℝ} (hf : ContDiffOn ℝ ∞ f (radialCylinder U R)) :
    ContDiffOn ℝ ∞ (radialDivision f) (radialCylinder U R) := by
  have hopen := radialCylinder_open hU R
  have hd := D_smooth hopen hf 1
  intro x hx
  let r := (|x 1|+R)/2
  have hr₀ : |x 1|<r := by unfold r; linarith [hx.2]
  have hr : r<R := by unfold r; linarith [hx.2]
  have hrpos : 0<r := (abs_nonneg _).trans_lt hr₀
  let ε := (R/r-1)/2
  have hε : 0<ε := by
    unfold ε
    have hh : (1:ℝ)<R/r := (lt_div_iff₀ hrpos).2 (by simpa using hr)
    linarith
  have hcomp : (1+ε)*r<R := by
    unfold ε
    have h : (1+(R/r-1)/2)*r=(R+r)/2 := by field_simp [hrpos.ne']; ring
    rw [h]
    linarith
  let W:=radialCylinder U r
  have hw : x∈W := ⟨hx.1,hr₀⟩
  have hwopen := radialCylinder_open hU r
  have hwsub : W ⊆ radialCylinder U R := fun _ hy => ⟨hy.1,hy.2.trans hr⟩
  have hm : MapsTo (fun z : E×ℝ => radialScale z.2 z.1) (W×ˢ Ioo (0-ε) (1+ε))
      (radialCylinder U R) := by
    intro z hz
    apply radialCylinder_scale (hwsub hz.1)
    rw [abs_mul]
    have hs : |z.2|≤1+ε := (abs_le).2 ⟨by linarith [hz.2.1],hz.2.2.le⟩
    exact (mul_le_mul hs hz.1.2.le (abs_nonneg _) (by positivity)).trans_lt hcomp
  have hs : ContDiffOn ℝ ∞ (radialDivision f) W :=
    TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim hwopen zero_le_one hε
      (hd.comp radialScale_smooth.contDiffOn hm)
  exact (hs.contDiffAt (hwopen.mem_nhds hw)).contDiffWithinAt

theorem radialDivision_eq {U : Set E} {R : ℝ} (hU : IsOpen U)
    {f : E→ℝ} (hf : ContDiffOn ℝ ∞ f (radialCylinder U R))
    {x : E} (hx : x∈radialCylinder U R) :
    f x-f (radialScale 0 x)=x 1*radialDivision f x := by
  have hopen := radialCylinder_open hU R
  have hd := D_smooth hopen hf 1
  have h : ∀ s∈uIcc (0:ℝ) 1, HasDerivAt (fun t => f (radialScale t x))
      (x 1*D 1 f (radialScale s x)) s := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have hy := radialCylinder_scale_unit hx hs
    have hdiff : DifferentiableAt ℝ f (radialScale s x) :=
      (hf.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by simp)
    have hh := hdiff.hasFDerivAt.comp_hasDerivAt s (radialScale_hasDerivAt x s)
    refine hh.congr_deriv ?_
    simp only [map_smul,smul_eq_mul,D,TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong]
  have hc : Continuous (fun s => radialScale s x) :=
    radialScale_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hcont : ContinuousOn (fun s => x 1*D 1 f (radialScale s x)) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul
      (hd.continuousOn.comp hc.continuousOn (fun _ hs =>radialCylinder_scale_unit hx hs))
  have hh := integral_eq_sub_of_hasDerivAt h hcont.intervalIntegrable
  rw [radialScale_one,intervalIntegral.integral_const_mul] at hh
  exact hh.symm

lemma radialDivision_horizon {f : E→ℝ} {x : E} (hx : x 1=0) :
    radialDivision f x=D 1 f x := by
  unfold radialDivision
  have h (s : ℝ) : radialScale s x=x := by simp [radialScale,hx]
  simp_rw [h]
  simp

/-- Two successive divisions, using the true zero lapse and zero
surface gravity, give a smooth extension of the squared radial
quotient. -/
theorem radialDivision_twice {U : Set E} {R : ℝ} (hU : IsOpen U)
    {f : E→ℝ} (hf : ContDiffOn ℝ ∞ f (radialCylinder U R))
    (h0 : ∀ x∈radialCylinder U R, x 1=0 → f x=0)
    (h1 : ∀ x∈radialCylinder U R, x 1=0 → D 1 f x=0) :
    ContDiffOn ℝ ∞ (radialDivision (radialDivision f)) (radialCylinder U R) ∧
    ∀ x∈radialCylinder U R, f x=(x 1)^2*radialDivision (radialDivision f) x := by
  have hsm := radialDivision_smooth hU hf
  have h0' : ∀ x∈radialCylinder U R, x 1=0→ radialDivision f x=0 := by
    intro x hx hr
    rw [radialDivision_horizon hr,h1 x hx hr]
  refine ⟨radialDivision_smooth hU hsm,?_⟩
  intro x hx
  have hx0 := radialCylinder_scale_unit hx (show (0:ℝ)∈Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  have hr : radialScale 0 x 1=0 := by simp
  have ha := radialDivision_eq hU hf hx
  have hb := radialDivision_eq hU hsm hx
  rw [h0 _ hx0 hr,sub_zero] at ha
  rw [h0' _ hx0 hr,sub_zero] at hb
  rw [ha,hb]
  ring

section RadialPowers

private lemma D_radial_coordinate (x : E) :
    D 1 (fun y : E => y 1) x=1 := by
  unfold D TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong
  change fderiv ℝ (ContinuousLinearMap.proj (R:=ℝ) (1:I)) x (e 1)=1
  rw [ContinuousLinearMap.fderiv]
  simp [e]

private lemma D_radial_iter_smooth {U : Set E} (hU : IsOpen U) {f : E→ℝ}
    (hf : ContDiffOn ℝ ∞ f U) :
    ∀ n:ℕ, ContDiffOn ℝ ∞ ((D 1)^[n] f) U
  | 0=>hf
  | n+1=>by rw [Function.iterate_succ_apply']; exact D_smooth hU (D_radial_iter_smooth hU hf n) 1

/-- The actual radial Leibniz recurrence; it is used for the
all-order smooth divided coefficients rather than repeatedly
differentiating a singular expression. -/
lemma D_iter_radial_mul {U : Set E} (hU : IsOpen U) {f : E→ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (n:ℕ) {x : E} (hx : x∈U) :
    (D 1)^[n+1] (fun y=>y 1*f y) x =
      (n+1:ℕ)*(D 1)^[n] f x+x 1*(D 1)^[n+1] f x := by
  have hcoord : ContDiff ℝ ∞ (fun y : E => y 1) := (ContinuousLinearMap.proj (1:I) : E→L[ℝ]ℝ).contDiff
  induction n generalizing x with
  | zero =>
    simp only [Function.iterate_one, Function.iterate_zero_apply,Nat.zero_add,Nat.cast_one,one_mul]
    change TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong e 1 (fun y=>y 1*f y) x=_
    rw [TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong_mul e
      (hcoord.contDiffAt.differentiableAt (by simp))
      (((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)))]
    change D 1 (fun y:E=>y 1) x*f x+x 1*D 1 f x=_
    rw [D_radial_coordinate,one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply' (D 1)]
    have hh : (D 1)^[n+1] (fun y=>y 1*f y) =ᶠ[𝓝 x]
        (fun y => (n+1:ℕ)*(D 1)^[n] f y+y 1*(D 1)^[n+1] f y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    rw [D_congr_nhds hh]
    have h₀ := ((D_radial_iter_smooth hU hf n).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    have h₁ := ((D_radial_iter_smooth hU hf (n+1)).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    have hcx := hcoord.contDiffAt.differentiableAt (x:=x) (by simp)
    change TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong e 1 _ x=_
    rw [TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong_add e
      ((differentiableAt_const ((n+1:ℕ):ℝ)).fun_mul h₀) (hcx.fun_mul h₁),
      TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong_mul e (differentiableAt_const _) h₀,
      TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong_mul e hcx h₁,
      TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong_const]
    change 0*((D 1)^[n] f x)+_*(D 1 ((D 1)^[n] f) x)+
       (D 1 (fun y:E=>y 1) x*(D 1)^[n+1] f x+x 1*(D 1 ((D 1)^[n+1] f) x))=_
    have he₀ : D 1 ((D 1)^[n] f) x=(D 1)^[n+1] f x := by
      rw [Function.iterate_succ_apply']
    have he₁ : D 1 ((D 1)^[n+1] f) x=(D 1)^[n+1+1] f x := by
      conv_rhs => rw [Function.iterate_succ_apply']
    rw [D_radial_coordinate,he₀,he₁]
    push_cast
    ring

/-- A flat radial derivative stays flat after smooth division by
one signed radius. -/
lemma radialDivision_flat {U : Set E} {R : ℝ} (hU : IsOpen U)
    {f : E→ℝ} (hf : ContDiffOn ℝ ∞ f (radialCylinder U R)) (N:ℕ)
    (hflat : ∀ n≤N+1, ∀ x∈radialCylinder U R, x 1=0→ (D 1)^[n] f x=0) :
    ∀ n≤N, ∀ x∈radialCylinder U R, x 1=0→ (D 1)^[n] (radialDivision f) x=0 := by
  intro n hn x hx hx0
  have hopen := radialCylinder_open hU R
  have hq := radialDivision_smooth hU hf
  have hz : ∀ y∈radialCylinder U R, f y=y 1*radialDivision f y := by
    intro y hy
    have h := radialDivision_eq hU hf hy
    have h₀ := hflat 0 (by omega) (radialScale 0 y)
      (radialCylinder_scale_unit hy ⟨le_rfl,zero_le_one⟩) (by simp)
    simp only [Function.iterate_zero_apply] at h₀
    rw [h₀,sub_zero] at h
    exact h
  have hdcongr : ∀ k:ℕ, ∀ y∈radialCylinder U R,
      (D 1)^[k] f y=(D 1)^[k] (fun z=>z 1*radialDivision f z) y := by
    intro k
    induction k with
    | zero=>exact hz
    | succ k ih =>
      intro y hy
      simp only [Function.iterate_succ_apply']
      apply D_congr_nhds _ 1
      filter_upwards [hopen.mem_nhds hy] with z hz'
      exact ih z hz'
  have he := (hflat (n+1) (by omega) x hx hx0)
  rw [hdcongr _ x hx, D_iter_radial_mul hopen hq n hx, hx0,zero_mul,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

/-- Horizon value of the twice-divided smooth function is exactly
one half of its true second radial derivative. -/
lemma radialDivision_twice_horizon_value {U : Set E} {R : ℝ} (hU : IsOpen U)
    {f : E→ℝ} (hf : ContDiffOn ℝ ∞ f (radialCylinder U R))
    (h0 : ∀ x∈radialCylinder U R, x 1=0 → f x=0)
    {x : E} (hx : x∈radialCylinder U R) (hr : x 1=0) :
    radialDivision (radialDivision f) x=(1/2:ℝ)*D 1 (D 1 f) x := by
  have hq := radialDivision_smooth hU hf
  have hopen := radialCylinder_open hU R
  have hEq : ∀ y∈radialCylinder U R, f y=y 1*radialDivision f y := by
    intro y hy
    have h := radialDivision_eq hU hf hy
    rw [h0 _ (radialCylinder_scale_unit hy ⟨le_rfl,zero_le_one⟩) (by simp),sub_zero] at h
    exact h
  have hD : ∀ y∈radialCylinder U R, D 1 f y=D 1 (fun z=>z 1*radialDivision f z) y := by
    intro y hy
    apply D_congr_nhds _ 1
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact hEq z hz
  have hDD : D 1 (D 1 f) x=D 1 (D 1 (fun z=>z 1*radialDivision f z)) x := by
    apply D_congr_nhds _ 1
    filter_upwards [hopen.mem_nhds hx] with z hz
    exact hD z hz
  have h := D_iter_radial_mul hopen hq 1 hx
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,Nat.reduceAdd,Nat.cast_ofNat,
    hr,zero_mul,add_zero] at h
  rw [radialDivision_horizon hr,hDD,h]
  ring

end RadialPowers

namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

/-- Every actual horizon chart contains a radial cylinder with the
entire generator line and a uniform radial interval about its
central angular coordinates. -/
theorem exists_radialCylinder {z : E} (hz : z∈c.spacetimeDomain) (hr : z 1=0) :
    ∃ R>0, ∃ U : Set E, IsOpen U ∧ z∈radialCylinder U R ∧
      radialCylinder U R ⊆ c.spacetimeDomain ∧
      (∀ s : ℝ, ∀ x : E, x∈U ↔ HorizonShell4.vTranslationFlow s x∈U) := by
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp c.coord.open_target (proj4 z) hz
  let R:=d/2
  let U:=proj4 ⁻¹' Metric.ball (proj4 z) R
  have hR : 0<R := half_pos hd
  have hU : IsOpen U := Metric.isOpen_ball.preimage continuous_proj4
  refine ⟨R,hR,U,hU,?_,?_,?_⟩
  · have he : radialScale 0 z=z := by simp [radialScale,hr]
    exact ⟨by rw [he]; exact Metric.mem_ball_self hR,by simpa [hr] using hR⟩
  · intro x hx
    have hc : proj4 x=proj4 (radialScale 0 x)+x 1 • e4 0 := by
      funext a
      by_cases ha : a=0
      · subst a
        change x 1=radialScale 0 x 1+x 1*e4 0 0
        simp [e4]
      · have hi : a.succ≠(1:I) := by
          intro h
          apply ha
          exact Fin.succ_injective 4 h
        change x a.succ=radialScale 0 x a.succ+x 1*e4 0 a
        rw [radialScale_other 0 x hi]
        simp [e4,ha]
    have hnorm : ‖e4 (0:I4)‖≤1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro i
      by_cases hi : i=0 <;> simp [e4,hi]
    have h1 : dist (proj4 x) (proj4 (radialScale 0 x))<R := by
      rw [dist_eq_norm]
      nth_rw 1 [hc]
      rw [add_sub_cancel_left _ _, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) hnorm).trans_lt hx.2
    have h2 : dist (proj4 (radialScale 0 x)) (proj4 z)<R := hx.1
    apply hball
    change dist (proj4 x) (proj4 z)<d
    exact (dist_triangle _ _ _).trans_lt (by unfold R at *; linarith)
  · intro s x
    change proj4 x∈Metric.ball (proj4 z) R ↔ proj4 (HorizonShell4.vTranslationFlow s x)∈Metric.ball (proj4 z) R
    rw [HorizonShell4.vTranslationFlow,proj4_embed4]

/-- The genuine angular and lapse blocks have the required smooth
one- and two-radius divisions on such a chart cylinder. -/
theorem metric_radial_quotients {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {U : Set E} {R : ℝ} (hU : IsOpen U)
    (hsub : radialCylinder U R⊆c.spacetimeDomain) :
    (∀ a : Fin 3,
      ContDiffOn ℝ ∞ (radialDivision (fun z=>c.metric g z 0 (angularIndex a)))
        (radialCylinder U R) ∧
      ∀ z∈radialCylinder U R, c.metric g z 0 (angularIndex a)=
        z 1*radialDivision (fun y=>c.metric g y 0 (angularIndex a)) z) ∧
    ContDiffOn ℝ ∞ (radialDivision (radialDivision (fun z=>c.metric g z 0 0)))
      (radialCylinder U R) ∧
    ∀ z∈radialCylinder U R, c.metric g z 0 0=(z 1)^2*
      radialDivision (radialDivision (fun y=>c.metric g y 0 0)) z := by
  constructor
  · intro a
    have hsm := (c.metric_smooth hg 0 (angularIndex a)).mono hsub
    refine ⟨radialDivision_smooth hU hsm,?_⟩
    intro z hz
    have h := radialDivision_eq hU hsm hz
    rw [c.metric_horizon_time_angular hg
      (hsub (radialCylinder_scale_unit hz ⟨le_rfl,zero_le_one⟩)) (by simp),sub_zero] at h
    exact h
  · exact radialDivision_twice hU ((c.metric_smooth hg 0 0).mono hsub)
      (fun z hz hr=>c.metric_horizon_time_time hg (hsub hz) hr)
      (fun z hz hr=>c.metric_horizon_radial_lapse_zero hg (hsub hz) hr)

end NormalChart4

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

