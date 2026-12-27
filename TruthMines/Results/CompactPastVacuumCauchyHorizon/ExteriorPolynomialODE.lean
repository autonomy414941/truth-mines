module

public import TruthMines.Results.CompactPastVacuumCauchyHorizon.ExteriorBounceCertificate
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Controlled polynomial vacuum exterior

Construct the smooth entrance and asymptotic controls in one radial
coordinate and use the exact polynomial field and interval proof
in the internal entrance certificate.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle
open scoped Manifold ContDiff BigOperators NNReal
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.CompactPastVacuumCauchyHorizon

namespace ExteriorODE

private abbrev coord3 (i : Fin 3) : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i

private theorem rat_le_real {a b : ℚ} (h : a≤b) : (a:ℝ)≤(b:ℝ) := by exact_mod_cast h
private theorem rat_lt_real {a b : ℚ} (h : a<b) : (a:ℝ)<(b:ℝ) := by exact_mod_cast h


section SmoothRadialVelocity

open MeasureTheory

def primitive (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, f u

private theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (primitive f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem primitive_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive f) := by
  have hdiff : Differentiable ℝ (primitive f) := fun t => (primitive_deriv hf.continuous t).differentiableAt
  have hd : deriv (primitive f)=f := funext fun t => (primitive_deriv hf.continuous t).deriv
  rw [contDiff_infty_iff_deriv,hd]
  exact ⟨hdiff,hf⟩

private def smoothH (t : ℝ) : ℝ := Real.smoothTransition (2000*t)

private theorem smoothH_smooth : ContDiff ℝ ∞ smoothH := by
  unfold smoothH
  exact Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

private theorem smoothH_zero {t : ℝ} (ht : t≤0) : smoothH t=0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ht)

private theorem smoothH_one {t : ℝ} (ht : 1/2000≤t) : smoothH t=1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem smoothH_mono : Monotone smoothH := fun _ _ h =>
  Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left h (by norm_num))

private def prescribedP (t : ℝ) : ℝ :=
  -1+8*(primitive smoothH t-primitive smoothH (t-1/4))

private theorem prescribedP_smooth : ContDiff ℝ ∞ prescribedP := by
  unfold prescribedP
  exact contDiff_const.add (contDiff_const.mul
    ((primitive_smooth smoothH_smooth).sub ((primitive_smooth smoothH_smooth).comp
      (contDiff_id.sub contDiff_const))))

private def prescribedPD (t : ℝ) : ℝ := 8*(smoothH t-smoothH (t-1/4))

private theorem prescribedP_deriv (t : ℝ) : HasDerivAt prescribedP (prescribedPD t) t := by
  have h := primitive_deriv smoothH_smooth.continuous t
  have g := (primitive_deriv smoothH_smooth.continuous (t-1/4)).comp t
    ((hasDerivAt_id t).sub_const (1/4))
  convert ((h.sub g).const_mul 8).const_add (-1) using 1
  · funext u
    unfold prescribedP
    simp [Function.comp_apply]
  · simp [prescribedPD]


private theorem prescribedP_integral (t : ℝ) :
    prescribedP t = -1+8*(∫ u in (t-1/4)..t,smoothH u) := by
  unfold prescribedP primitive
  have h := intervalIntegral.integral_add_adjacent_intervals
    (smoothH_smooth.continuous.intervalIntegrable (μ:=volume) (0:ℝ) (t-1/4))
    (smoothH_smooth.continuous.intervalIntegrable (μ:=volume) (t-1/4) t)
  rw [← h]
  ring

private theorem prescribedP_left {t : ℝ} (ht : t≤0) : prescribedP t = -1 := by
  rw [prescribedP_integral]
  have h : (∫ u in (t-1/4)..t,smoothH u)=∫ u in (t-1/4)..t,(0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : t-1/4≤t)]
    intro u hu
    exact smoothH_zero (hu.2.trans ht)
  rw [h]
  simp

private theorem prescribedP_right {t : ℝ} (ht : 501/2000≤t) : prescribedP t = 1 := by
  rw [prescribedP_integral]
  have h : (∫ u in (t-1/4)..t,smoothH u)=∫ u in (t-1/4)..t,(1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : t-1/4≤t)]
    intro u hu
    exact smoothH_one (by linarith [hu.1])
  rw [h,intervalIntegral.integral_const]
  simp only [smul_eq_mul,mul_one]
  ring

private theorem prescribedP_bounds (t : ℝ) : -1≤prescribedP t ∧ prescribedP t≤1 := by
  rw [prescribedP_integral]
  have ht : t-1/4≤t := by linarith
  have hc := smoothH_smooth.continuous.intervalIntegrable (μ:=volume) (t-1/4) t
  have h₁ := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (c := (0:ℝ))) hc
    (fun u _ => Real.smoothTransition.nonneg (2000*u))
  have h₂ := intervalIntegral.integral_mono_on ht hc (intervalIntegrable_const (c := (1:ℝ)))
    (fun u _ => Real.smoothTransition.le_one (2000*u))
  simp [intervalIntegral.integral_const,smul_eq_mul] at h₁ h₂
  constructor <;> linarith

private theorem prescribedPD_bounds (t : ℝ) : 0≤prescribedPD t ∧ prescribedPD t≤8 := by
  unfold prescribedPD
  have hh := smoothH_mono (show t-1/4≤t by linarith)
  have hu := Real.smoothTransition.le_one (2000*t)
  have hl := Real.smoothTransition.nonneg (2000*(t-1/4))
  change smoothH t≤1 at hu
  change 0≤smoothH (t-1/4) at hl
  constructor <;> linarith

private theorem prescribedPD_middle {t : ℝ} (ht₀ : 1/2000≤t) (ht₁ : t≤1/4) :
    prescribedPD t = 8 := by
  unfold prescribedPD
  rw [smoothH_one ht₀,smoothH_zero (by linarith)]
  ring

private theorem prescribedP_mono : Monotone prescribedP := by
  apply monotone_of_deriv_nonneg (fun x => (prescribedP_deriv x).differentiableAt)
  intro x
  rw [(prescribedP_deriv x).deriv]
  exact (prescribedPD_bounds x).1

private theorem prescribedP_upper_linear {t : ℝ} (ht : 0≤t) :
    prescribedP t≤ -1+8*t := by
  let F := fun u : ℝ => 8*u-prescribedP u
  have hF (u : ℝ) : HasDerivAt F (8-prescribedPD u) u := by
    convert ((hasDerivAt_id u).const_mul 8).sub (prescribedP_deriv u) using 1 <;> first | rfl | ring
  have hm : Monotone F := monotone_of_deriv_nonneg (fun u => (hF u).differentiableAt)
    (fun u => by rw [(hF u).deriv]; linarith [(prescribedPD_bounds u).2])
  have hh := hm ht
  dsimp [F] at hh
  rw [prescribedP_left le_rfl] at hh
  linarith

private theorem prescribedP_lower_linear {t : ℝ} (ht₀ : 1/2000≤t) (ht₁ : t≤1/4) :
    -1+8*(t-1/2000)≤prescribedP t := by
  have hi : (∫ u in (1/2000:ℝ)..t,prescribedPD u) =
      prescribedP t-prescribedP (1/2000) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => prescribedP_deriv u)
      ((smoothH_smooth.continuous.sub (smoothH_smooth.continuous.comp
        (continuous_id.sub continuous_const))).const_mul 8 |>.intervalIntegrable _ _)
  have he : (∫ u in (1/2000:ℝ)..t,prescribedPD u) =
      ∫ u in (1/2000:ℝ)..t,(8:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht₀]
    intro u hu
    exact prescribedPD_middle hu.1 (hu.2.trans ht₁)
  rw [he,intervalIntegral.integral_const,smul_eq_mul] at hi
  linarith [(prescribedP_bounds (1/2000)).1]

end SmoothRadialVelocity

/-! ### Smooth solutions of bounded-support radial vector fields

The local solutions from Picard–Lindelöf agree on overlapping time
slabs by uniqueness. The bound and Lipschitz constant on any finite
slab come from compact support in the spatial state. This is needed
for the controlled bounce, not an assumption that the uncontrolled
polynomial field has global solutions.
-/

section SmoothODE

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [CompleteSpace V]

omit [CompleteSpace V] in
private theorem finite_slab_bounds
    (F : ℝ → V → V)
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (R : ℝ)
    (_hR : 0<R)
    (hzero : ∀ t y, R≤‖y‖ → F t y=0) (N : ℕ) :
    ∃ L K : ℝ≥0,
      (∀ t ∈ Icc (-(N:ℝ)) (N:ℝ), ∀ y : V, ‖F t y‖≤(L:ℝ)) ∧
      (∀ t ∈ Icc (-(N:ℝ)) (N:ℝ), LipschitzWith K (F t)) := by
  let B : Set (ℝ × V) := Icc (-(N:ℝ)) (N:ℝ) ×ˢ Metric.closedBall (0:V) (R+1)
  have hc : IsCompact B := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc1 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (by simp)
  obtain ⟨L₀,hL₀⟩ := hc.exists_bound_of_continuousOn hF.continuous.continuousOn
  let L : ℝ≥0 := ⟨max L₀ 0,le_max_right _ _⟩
  have hL : ∀ t ∈ Icc (-(N:ℝ)) (N:ℝ), ∀ y : V, ‖F t y‖≤(L:ℝ) := by
    intro t ht y
    by_cases hy : ‖y‖≤R+1
    · exact (hL₀ (t,y) ⟨ht,by simpa [Metric.mem_closedBall,dist_zero_right] using hy⟩).trans
        (le_max_left _ _)
    · rw [hzero t y (by linarith),norm_zero]
      exact le_max_right _ _
  have hfd : Continuous (fun z : ℝ×V => fderiv ℝ (Function.uncurry F) z) :=
    hc1.continuous_fderiv one_ne_zero
  obtain ⟨K₀,hK₀⟩ := hc.exists_bound_of_continuousOn hfd.continuousOn
  let K : ℝ≥0 := ⟨max K₀ 0,le_max_right _ _⟩
  refine ⟨L,K,hL,?_⟩
  intro t ht
  rw [← lipschitzOnWith_univ]
  apply convex_univ.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ)
  · intro y _
    exact (hc1.differentiable one_ne_zero (t,y)).comp y
      ((differentiableAt_const t).prodMk differentiableAt_id)
  · intro y _
    rw [← NNReal.coe_le_coe,coe_nnnorm]
    by_cases hy : ‖y‖≤R+1
    · have hinr : HasFDerivAt (fun z : V => (t,z)) (ContinuousLinearMap.inr ℝ ℝ V) y :=
        (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
      have hc2 := (hc1.differentiable one_ne_zero (t,y)).hasFDerivAt.comp y hinr
      rw [show fderiv ℝ (F t) y =
        (fderiv ℝ (Function.uncurry F) (t,y)).comp (ContinuousLinearMap.inr ℝ ℝ V) from hc2.fderiv]
      calc
        _ ≤ ‖fderiv ℝ (Function.uncurry F) (t,y)‖ * ‖ContinuousLinearMap.inr ℝ ℝ V‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (Function.uncurry F) (t,y)‖ * 1 := by
          gcongr
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v=>by simp [Prod.norm_def])
        _ = _ := mul_one _
        _ ≤ K₀ := hK₀ (t,y) ⟨ht,by simpa [Metric.mem_closedBall,dist_zero_right] using hy⟩
        _ ≤ (K:ℝ) := le_max_left _ _
    · have ho : IsOpen {z : V | R<‖z‖} := isOpen_lt continuous_const continuous_norm
      have hm : y ∈ {z : V | R<‖z‖} := by change R<‖y‖; linarith
      have he : F t =ᶠ[𝓝 y] (fun _=>(0:V)) :=
        eventually_of_mem (ho.mem_nhds hm) (fun z hz => hzero _ _ (le_of_lt hz))
      rw [((hasFDerivAt_const (0:V) y).congr_of_eventuallyEq he).fderiv,norm_zero]
      exact le_max_right _ _

private theorem exists_smooth_boundedSupport_solution
    (F : ℝ → V → V)
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (R : ℝ) (hR : 0<R)
    (hzero : ∀ t y, R≤‖y‖ → F t y=0) (y₀ : V) :
    ∃ y : ℝ → V, y 0=y₀ ∧ ContDiff ℝ ∞ y ∧ ∀ t, HasDerivAt y (F t (y t)) t := by
  have hslab (n : ℕ) : ∃ Y : ℝ→V, Y 0=y₀ ∧
      ∀ t ∈ Icc (-((n+1:ℕ):ℝ)) ((n+1:ℕ):ℝ),
        HasDerivWithinAt Y (F t (Y t)) (Icc (-((n+1:ℕ):ℝ)) ((n+1:ℕ):ℝ)) t := by
    set N := n+1
    obtain ⟨L,K,hL,hK⟩ := finite_slab_bounds F hF R hR hzero N
    have hp : (0:ℝ)∈Icc (-(N:ℝ)) (N:ℝ) := by
      change -(N:ℝ)≤0 ∧ (0:ℝ)≤(N:ℝ)
      exact ⟨neg_nonpos.mpr (Nat.cast_nonneg N),Nat.cast_nonneg N⟩
    let a : ℝ≥0 := L*(N:ℝ≥0)+1
    have hpl : IsPicardLindelof F ⟨0,hp⟩ y₀ a 0 L K :=
      { lipschitzOnWith := fun t ht => (hK t ht).lipschitzOnWith
        continuousOn := fun x _ => (hF.continuous.comp
          (continuous_id.prodMk (continuous_const (y:=x)))).continuousOn
        norm_le := fun t ht x _ => hL t ht x
        mul_max_le := by
          rw [tsub_zero]
          dsimp [a]
          push_cast
          simp only [sub_zero,zero_sub,neg_neg,max_self]
          linarith }
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose Y hY0 hYd using hslab
  have hYat (n : ℕ) {t : ℝ}
      (ht : t∈Ioo (-((n+1:ℕ):ℝ)) ((n+1:ℕ):ℝ)) :
      HasDerivAt (Y n) (F t (Y n t)) t :=
    (hYd n t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hYe {m n : ℕ} (hmn : m≤n) :
      EqOn (Y m) (Y n) (Icc (-((m+1:ℕ):ℝ)) ((m+1:ℕ):ℝ)) := by
    obtain ⟨_,K,_,hK⟩ := finite_slab_bounds F hF R hR hzero (n+1)
    have hmn' : ((m+1:ℕ):ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hsub : Icc (-((m+1:ℕ):ℝ)) ((m+1:ℕ):ℝ) ⊆
        Icc (-((n+1:ℕ):ℝ)) ((n+1:ℕ):ℝ) :=
      fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩
    apply ODE_solution_unique_of_mem_Icc (v:=F) (s:=fun _=>univ) (K:=K) (t₀:=0)
    · intro t ht
      exact (hK t (hsub ⟨ht.1.le,ht.2.le⟩)).lipschitzOnWith
    · change -((m+1:ℕ):ℝ)<0 ∧ (0:ℝ)<((m+1:ℕ):ℝ)
      have hp : (0:ℝ)<((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
      exact ⟨neg_lt_zero.mpr hp,hp⟩
    · exact fun t ht => (hYd m t ht).continuousWithinAt
    · exact fun _ ht => hYat m ht
    · intro _ _; trivial
    · exact (show ContinuousOn (Y n) _ from fun t ht => (hYd n t ht).continuousWithinAt).mono hsub
    · intro t ht
      exact hYat n ⟨by linarith [ht.1],by linarith [ht.2]⟩
    · intro _ _; trivial
    · rw [hY0,hY0]
  let y : ℝ→V := fun t=>Y (Nat.ceil |t|+1) t
  have hy_eq {n : ℕ} {t : ℝ} (ht : t∈Icc (-((n+1:ℕ):ℝ)) ((n+1:ℕ):ℝ)) :
      y t=Y n t := by
    dsimp [y]
    set m := Nat.ceil |t|+1
    rcases le_total m n with hm | hm
    · have ht' : |t|≤((m+1:ℕ):ℝ) := by
        have hc := Nat.le_ceil |t|
        dsimp [m]; push_cast; linarith
      exact hYe hm (abs_le.mp ht')
    · exact (hYe hm ht).symm
  have hd (t : ℝ) : HasDerivAt y (F t (y t)) t := by
    let n := Nat.ceil |t|+1
    have ht : |t|<((n+1:ℕ):ℝ) := by
      have hc := Nat.le_ceil |t|
      dsimp [n]; push_cast; linarith
    have he : y=ᶠ[𝓝 t] Y n :=
      eventually_of_mem (Ioo_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2)
        (fun _ hu=>hy_eq ⟨hu.1.le,hu.2.le⟩)
    rw [he.self_of_nhds]
    exact (hYat n (abs_lt.mp ht)).congr_of_eventuallyEq he
  have hs : ContDiff ℝ ∞ y := by
    rw [contDiff_infty]
    intro n
    have hyD : Differentiable ℝ y := fun t=>(hd t).differentiableAt
    have hde : deriv y = fun t=>Function.uncurry F (t,y t) := funext fun t=>(hd t).deriv
    induction n with
    | zero => exact contDiff_zero.mpr hyD.continuous
    | succ n ih =>
      have h : ContDiff ℝ ((n:ℕ)+1:ℕ∞ω) y := by
        rw [contDiff_succ_iff_deriv]
        refine ⟨hyD,by simp,?_⟩
        rw [hde]
        exact (hF.of_le (by simp)).comp (contDiff_id.prodMk ih)
      exact_mod_cast h
  exact ⟨y,by dsimp [y]; exact hY0 _,hs,hd⟩

end SmoothODE

namespace BounceInterval

open TruthMines.IntervalBnB

private theorem velocityBox_contains (j n : ℕ) (hn : 0<n) (hj : j+n≤501) {t : ℝ}
    (ht : (j:ℝ)/2000≤t ∧ t≤((j:ℝ)+(n:ℝ))/2000) :
    (velocityBox j n).Contains (prescribedP t) := by
  have ht0 : 0≤t := (by positivity : (0:ℝ)≤(j:ℝ)/2000).trans ht.1
  have hupper := prescribedP_upper_linear ht0
  have hbase := prescribedP_bounds t
  have hlower : -1+8*((j:ℝ)-1)/2000≤prescribedP t := by
    by_cases h : j=0
    · subst j; simp only [Nat.cast_zero]
      linarith [hbase.1]
    · have hj1 : (1:ℝ)≤(j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have hj5 : (j:ℝ)≤500 := by exact_mod_cast (show j≤500 by omega)
      have hd := prescribedP_lower_linear (t:=(j:ℝ)/2000) (by linarith) (by linarith)
      have hh := prescribedP_mono ht.1
      linarith
  change ((velocityBox j n).lo:ℝ)≤prescribedP t ∧ prescribedP t≤((velocityBox j n).hi:ℝ)
  unfold Ivl.lo Ivl.hi velocityBox gridInterval D
  push_cast
  constructor
  · apply (div_le_iff₀ (by norm_num : (0:ℝ)<1000000000)).2
    exact max_le (by linarith [hbase.1]) (by linarith)
  · apply (le_div_iff₀ (by norm_num : (0:ℝ)<1000000000)).2
    exact le_min (by linarith [hbase.2]) (by linarith)

private theorem accelerationBox_contains (j n : ℕ) (_hn : 0<n) (_hj : j+n≤501) {t : ℝ}
    (ht : (j:ℝ)/2000≤t ∧ t≤((j:ℝ)+(n:ℝ))/2000) :
    (accelerationBox j n).Contains (prescribedPD t) := by
  unfold accelerationBox
  split
  · convert prescribedPD_bounds t using 1; norm_num [Interval.Contains,Ivl.realInterval,Ivl.lo,Ivl.hi,gridInterval,D]
  · rename_i h
    have hj1 : (1:ℝ)≤(j:ℝ) := by exact_mod_cast (show 1≤j by omega)
    have hj4 : (j:ℝ)+(n:ℝ)≤500 := by exact_mod_cast (show j+n≤500 by omega)
    rw [prescribedPD_middle (by linarith [ht.1]) (by linarith [ht.2])]
    exact point_contains 8

private def contains (B : Box3) (y : Vec3) : Prop :=
  B.x.Contains (y 0) ∧ B.P.Contains (y 1) ∧ B.z.Contains (y 2)

private def openContains (B : Box3) (y : Vec3) : Prop :=
  ((B.x.lo:ℝ)<y 0 ∧ y 0<(B.x.hi:ℝ)) ∧
    ((B.P.lo:ℝ)<y 1 ∧ y 1<(B.P.hi:ℝ)) ∧
    ((B.z.lo:ℝ)<y 2 ∧ y 2<(B.z.hi:ℝ))

private theorem openContains_open (B : Box3) (y : ℝ→Vec3) (hy : Continuous y) :
    IsOpen {t : ℝ | openContains B (y t)} := by
  unfold openContains
  have cont (i : Fin 3) : Continuous fun t => y t i :=
    (coord3 i).continuous.comp hy
  exact ((isOpen_lt continuous_const (cont 0)).inter (isOpen_lt (cont 0) continuous_const)).inter
    (((isOpen_lt continuous_const (cont 1)).inter (isOpen_lt (cont 1) continuous_const)).inter
      ((isOpen_lt continuous_const (cont 2)).inter (isOpen_lt (cont 2) continuous_const)))

private theorem openContains_contains {B : Box3} {y : Vec3}
    (h : openContains B y) : contains B y :=
  ⟨⟨h.1.1.le,h.1.2.le⟩,⟨h.2.1.1.le,h.2.1.2.le⟩,⟨h.2.2.1.le,h.2.2.2.le⟩⟩

private theorem openContains_enlarged {B : Box3} {y : Vec3} {n : ℕ} {M : Rates}
    (hn : 0<n) (hM₀ : 0<M.x) (hM₁ : 0<M.P) (hM₂ : 0<M.z)
    (hy : contains B y) : openContains (enlarged B n M) y := by
  rcases hy with ⟨h₀,h₁,h₂⟩
  change ((B.x.lo:ℝ)≤y 0 ∧ y 0≤(B.x.hi:ℝ)) at h₀
  change ((B.P.lo:ℝ)≤y 1 ∧ y 1≤(B.P.hi:ℝ)) at h₁
  change ((B.z.lo:ℝ)≤y 2 ∧ y 2≤(B.z.hi:ℝ)) at h₂
  have hn' : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hm₀ : (0:ℝ)<(M.x:ℝ) := by exact_mod_cast hM₀
  have hm₁ : (0:ℝ)<(M.P:ℝ) := by exact_mod_cast hM₁
  have hm₂ : (0:ℝ)<(M.z:ℝ) := by exact_mod_cast hM₂
  unfold openContains enlarged widen Ivl.lo Ivl.hi D at *
  push_cast at *
  exact ⟨⟨by nlinarith [h₀.1,mul_pos hn' hm₀],by nlinarith [h₀.2,mul_pos hn' hm₀]⟩,
    ⟨by nlinarith [h₁.1,mul_pos hn' hm₁],by nlinarith [h₁.2,mul_pos hn' hm₁]⟩,
    ⟨by nlinarith [h₂.1,mul_pos hn' hm₂],by nlinarith [h₂.2,mul_pos hn' hm₂]⟩⟩

/-- A continuous path cannot leave an open invariant region through a
first exit when the estimates on the preceding interval imply that
the exit point is itself still in the region. -/
private theorem no_first_exit {a b : ℝ} {P : ℝ→Prop} (hopen : IsOpen {t | P t})
    (ha : P a) (hstep : ∀ c∈Ioc a b,(∀ t∈Ico a c,P t)→P c) :
    ∀ t∈Icc a b,P t := by
  intro t ht
  by_contra hnot
  let Bad : Set ℝ := Icc a t ∩ ({s : ℝ | P s})ᶜ
  have hc : IsClosed Bad := isClosed_Icc.inter hopen.isClosed_compl
  have hn : Bad.Nonempty := ⟨t,⟨ht.1,le_rfl⟩,hnot⟩
  have hb : BddBelow Bad := ⟨a,fun _ h=>h.1.1⟩
  obtain ⟨hmin,hleast⟩ := hc.isLeast_csInf hn hb
  let c := sInf Bad
  have hnP : ¬ P c := hmin.2
  have hac : a<c := lt_of_le_of_ne hmin.1.1 (fun h=>hnP (h ▸ ha))
  apply hnP
  apply hstep c ⟨hac,hmin.1.2.trans ht.2⟩
  intro z hz
  by_contra hbad
  exact (not_le_of_gt hz.2) (hleast ⟨⟨hz.1,hz.2.le.trans hmin.1.2⟩,hbad⟩)

end BounceInterval

namespace BounceInterval

open TruthMines.IntervalBnB

private def atCoord (B : Box3) (i : Fin 3) : Ivl :=
  ![B.x,B.P,B.z] i

private def maxRate (M : Rates) (i : Fin 3) : ℝ :=
  ![(M.x:ℝ)/100,(M.P:ℝ)/100,(M.z:ℝ)/100] i

private theorem contains_iff_coord (B : Box3) (y : Vec3) :
    contains B y ↔ ∀ i : Fin 3,(atCoord B i).Contains (y i) := by
  constructor
  · intro h i
    fin_cases i <;> first | exact h.1 | exact h.2.1 | exact h.2.2
  · intro h
    exact ⟨h 0,h 1,h 2⟩

private theorem openContains_iff_coord (B : Box3) (y : Vec3) :
    openContains B y ↔ ∀ i : Fin 3,
      ((atCoord B i).lo:ℝ)<y i ∧ y i<((atCoord B i).hi:ℝ) := by
  constructor
  · intro h i
    fin_cases i <;> first | exact h.1 | exact h.2.1 | exact h.2.2
  · intro h
    exact ⟨h 0,h 1,h 2⟩

private theorem maxRate_pos (M : Rates)
    (hx : 0<M.x) (hP : 0<M.P) (hz : 0<M.z) (i : Fin 3) : 0<maxRate M i := by
  fin_cases i
  · simpa [maxRate] using (div_pos (by exact_mod_cast hx : (0:ℝ)<(M.x:ℝ)) (by norm_num : (0:ℝ)<100))
  · simpa [maxRate] using (div_pos (by exact_mod_cast hP : (0:ℝ)<(M.P:ℝ)) (by norm_num : (0:ℝ)<100))
  · simpa [maxRate] using (div_pos (by exact_mod_cast hz : (0:ℝ)<(M.z:ℝ)) (by norm_num : (0:ℝ)<100))

private theorem enlarged_low (B : Box3) (n : ℕ) (M : Rates) (i : Fin 3) :
    ((atCoord (enlarged B n M) i).lo:ℝ)=((atCoord B i).lo:ℝ)-(n:ℝ)/2000*maxRate M i := by
  fin_cases i <;> simp [atCoord,enlarged,widen,Ivl.lo,D,maxRate] <;> ring

private theorem enlarged_high (B : Box3) (n : ℕ) (M : Rates) (i : Fin 3) :
    ((atCoord (enlarged B n M) i).hi:ℝ)=((atCoord B i).hi:ℝ)+(n:ℝ)/2000*maxRate M i := by
  fin_cases i <;> simp [atCoord,enlarged,widen,Ivl.hi,D,maxRate] <;> ring

/-- Soundness of a single step: a solution that starts in the small
box remains in its enlarged box by the strict derivative bound. The
mean value theorem in each coordinate yields the next small box. -/
private theorem step_sound {j n : ℕ} {B : Box3} {M : Rates} (hn : 0<n) (hvalid : validStep j n B M=true)
    (y dy : ℝ→Vec3) (hd : ∀ t,HasDerivAt y (dy t) t)
    (hinit : contains B (y ((j:ℝ)/2000)))
    (hfield : ∀ t∈Icc ((j:ℝ)/2000) (((j:ℝ)+(n:ℝ))/2000),
      contains (enlarged B n M) (y t) → contains (enclosure j n B M).2 (dy t)) :
    (∀ t∈Icc ((j:ℝ)/2000) (((j:ℝ)+(n:ℝ))/2000),openContains (enlarged B n M) (y t)) ∧
      contains (advance j n B M) (y (((j:ℝ)+(n:ℝ))/2000)) := by
  let a := (j:ℝ)/2000
  let b := ((j:ℝ)+(n:ℝ))/2000
  let F := (enclosure j n B M).2
  have hn' : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hab : a<b := by dsimp [a,b]; linarith
  obtain ⟨_,_,_,_,_,_,_,hx₁,hx₂,hP₁,hP₂,hz₁,hz₂,hMx,hMP,hMz⟩ := validStep_bounds hvalid
  have hbnd (i : Fin 3) :
      -(maxRate M i)<((atCoord F i).lo:ℝ) ∧ ((atCoord F i).hi:ℝ)<maxRate M i := by
    fin_cases i
    · simpa [maxRate,atCoord,F,neg_div] using And.intro (rat_lt_real hx₁) (rat_lt_real hx₂)
    · simpa [maxRate,atCoord,F,neg_div] using And.intro (rat_lt_real hP₁) (rat_lt_real hP₂)
    · simpa [maxRate,atCoord,F,neg_div] using And.intro (rat_lt_real hz₁) (rat_lt_real hz₂)
  let V (i : Fin 3) : ℝ := max (-(atCoord F i).lo : ℝ) ((atCoord F i).hi:ℝ)
  have hMlt (i : Fin 3) : V i<maxRate M i :=
    max_lt (by linarith [(hbnd i).1]) (hbnd i).2
  have hcd (t : ℝ) (i : Fin 3) : HasDerivAt (fun s=>y s i) (dy t i) t := by
    convert (coord3 i).hasFDerivAt.comp_hasDerivAt t (hd t) using 1 <;> rfl
  have hall : ∀ t∈Icc a b,openContains (enlarged B n M) (y t) := by
    apply no_first_exit
      (openContains_open (enlarged B n M) y (continuous_iff_continuousAt.2 (fun t=>(hd t).continuousAt)))
      (openContains_enlarged hn hMx hMP hMz hinit)
    intro c hc hbefore
    rw [openContains_iff_coord]
    intro i
    have hbound (t : ℝ) (ht : t∈Ico a c) : ‖dy t i‖≤V i := by
      have hF := (contains_iff_coord F (dy t)).1
        (hfield t ⟨ht.1,ht.2.le.trans hc.2⟩ (openContains_contains (hbefore t ht))) i
      change ((atCoord F i).lo:ℝ)≤dy t i ∧ dy t i≤((atCoord F i).hi:ℝ) at hF
      rw [Real.norm_eq_abs]
      apply abs_le.mpr
      dsimp only [V]
      exact ⟨by linarith [le_max_left (-(atCoord F i).lo:ℝ) ((atCoord F i).hi:ℝ),hF.1],
        hF.2.trans (le_max_right _ _)⟩
    have hdist : |y c i-y a i|≤V i*(c-a) := by
      simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
        (fun t _=>(hcd t i).hasDerivWithinAt) hbound c ⟨hc.1.le,le_rfl⟩
    have hlt : |y c i-y a i| < (n:ℝ)/2000*maxRate M i := by
      calc
        _ ≤ V i*(c-a) := hdist
        _ < maxRate M i*(c-a) := mul_lt_mul_of_pos_right (hMlt i) (sub_pos.mpr hc.1)
        _ ≤ (n:ℝ)/2000*maxRate M i := by
          rw [mul_comm (maxRate M i) (c-a)]
          apply mul_le_mul_of_nonneg_right _ (maxRate_pos M hMx hMP hMz i).le
          dsimp [a,b] at hc ⊢
          linarith [hc.2]
    have hb := (contains_iff_coord B (y a)).1 hinit i
    change ((atCoord B i).lo:ℝ)≤y a i ∧ y a i≤((atCoord B i).hi:ℝ) at hb
    rw [enlarged_low,enlarged_high]
    exact ⟨by linarith [(abs_lt.mp hlt).1,hb.1],by linarith [(abs_lt.mp hlt).2,hb.2]⟩
  refine ⟨hall,?_⟩
  rw [contains_iff_coord]
  intro i
  obtain ⟨c,hc,hslope⟩ := exists_hasDerivAt_eq_slope (fun t=>y t i) (fun t=>dy t i)
    hab (fun t _=>(hcd t i).continuousAt.continuousWithinAt) (fun t _=>hcd t i)
  have hF := (contains_iff_coord F (dy c)).1
    (hfield c (Ioo_subset_Icc_self hc) (openContains_contains (hall c (Ioo_subset_Icc_self hc)))) i
  have hi := (contains_iff_coord B (y a)).1 hinit i
  have hstep : y b i = y a i + ((n:ℝ)/2000)*dy c i := by
    have hmul := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hslope
    have hba : b-a=(n:ℝ)/2000 := by dsimp [a,b]; ring
    rw [hba] at hmul
    nlinarith
  rw [hstep]
  have hsum := add_contains hi (mul_contains (point_contains (stepWidth n)) hF)
  fin_cases i <;> simpa [advance,F,atCoord,stepWidth] using hsum

private theorem chain_forward {j k : ℕ} {B C : Box3} (h : CheckedChain j B k C) : j≤k := by
  induction h with
  | done => rfl
  | @next j n k B B' C M hn hv ha tail ih => omega

private theorem chain_sound {j k : ℕ} {B C : Box3} (h : CheckedChain j B k C) (hk : k≤501)
    (y dy : ℝ→Vec3) (hd : ∀ t,HasDerivAt y (dy t) t)
    (hinit : contains B (y ((j:ℝ)/2000)))
    (hfield : ∀ j n B M, 0<n → j+n≤501 → validStep j n B M=true →
      ∀ t∈Icc ((j:ℝ)/2000) (((j:ℝ)+(n:ℝ))/2000),
        contains (enlarged B n M) (y t) → contains (enclosure j n B M).2 (dy t)) :
    contains C (y ((k:ℝ)/2000)) := by
  induction h with
  | done => exact hinit
  | @next j n k B B' C M hn hv ha tail ih =>
    have hjn : j+n≤501 := (chain_forward tail).trans hk
    have step := (step_sound hn hv y dy hd hinit (hfield j n B M hn hjn hv)).2
    have he : ((j:ℝ)+(n:ℝ))/2000=((j+n:ℕ):ℝ)/2000 := by push_cast; ring
    rw [he,ha] at step
    exact ih hk step

/-- Every real time in a nonempty checked chain lies in a verified
enlarged box; this is what transfers the exact feedback equations,
not just the terminal numerical enclosure, to the solution. -/
private theorem chain_cover {j k : ℕ} {B C : Box3} (h : CheckedChain j B k C) (hk : k≤501)
    (y dy : ℝ→Vec3) (hd : ∀ t,HasDerivAt y (dy t) t)
    (hinit : contains B (y ((j:ℝ)/2000)))
    (hfield : ∀ j n B M, 0<n → j+n≤501 → validStep j n B M=true →
      ∀ t∈Icc ((j:ℝ)/2000) (((j:ℝ)+(n:ℝ))/2000),
        contains (enlarged B n M) (y t) → contains (enclosure j n B M).2 (dy t))
    (hjk : j<k) (t : ℝ) (ht : t∈Icc ((j:ℝ)/2000) ((k:ℝ)/2000)) :
    ∃ (l m : ℕ) (D : Box3) (R : Rates), 0<m ∧ l+m≤501 ∧ validStep l m D R=true ∧
      t∈Icc ((l:ℝ)/2000) (((l:ℝ)+(m:ℝ))/2000) ∧ contains (enlarged D m R) (y t) := by
  induction h with
  | done => omega
  | @next j n k B B' C M hn hv ha tail ih =>
    have hjn : j+n≤501 := (chain_forward tail).trans hk
    obtain ⟨hall,hstep⟩ := step_sound hn hv y dy hd hinit
      (hfield j n B M hn hjn hv)
    rcases le_or_gt t (((j:ℝ)+(n:ℝ))/2000) with hle | hgt
    · exact ⟨j,n,B,M,hn,hjn,hv,⟨ht.1,hle⟩,openContains_contains (hall t ⟨ht.1,hle⟩)⟩
    · have he : ((j:ℝ)+(n:ℝ))/2000=((j+n:ℕ):ℝ)/2000 := by push_cast; ring
      rw [he,ha] at hstep
      rw [he] at hgt
      have hl : j+n<k := by
        have h : ((j+n:ℕ):ℝ)<(k:ℝ) := by linarith [ht.2]
        exact_mod_cast h
      exact ih hk hstep hl ⟨hgt.le,ht.2⟩

end BounceInterval

section BounceSolution

/-- A smooth positive regularizer equal to the identity above (2c)
and equal to (2c) below (c). It is used only away from the
verified region to obtain a smooth global auxiliary field. -/
private def regularize (c x : ℝ) : ℝ :=
  x+Real.smoothTransition ((2*c-x)/c)*(2*c-x)

private theorem regularize_smooth (c : ℝ) : ContDiff ℝ ∞ (regularize c) := by
  unfold regularize
  fun_prop

private theorem regularize_eq {c x : ℝ} (hc : 0<c) (hx : 2*c≤x) :
    regularize c x=x := by
  unfold regularize
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le)]
  ring

private theorem regularize_ge {c : ℝ} (hc : 0<c) (x : ℝ) : c≤regularize c x := by
  rcases le_or_gt x c with h | h
  · unfold regularize
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hc).2 (by linarith))]
    linarith
  · rcases le_or_gt (2*c) x with hh | hh
    · rw [regularize_eq hc hh]; linarith
    · unfold regularize
      have g := mul_nonneg (Real.smoothTransition.nonneg ((2*c-x)/c)) (by linarith : 0≤2*c-x)
      linarith

namespace BounceInterval

private def cut (Y : Vec3) : ℝ := Real.smoothTransition (16-‖Y‖^2)

private theorem cut_smooth : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private theorem cut_eq_one {Y : Vec3} (hY : ‖Y‖^2 ≤ 15) : cut Y=1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem cut_eq_zero {Y : Vec3} (hY : 4≤‖Y‖) : cut Y=0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg Y])

private def safeP (Y : Vec3) : ℝ := regularize (1/2) (Y 1)
private def safeZ (Y : Vec3) : ℝ := regularize (1/5) (Y 2)

private def safeD (t : ℝ) (Y : Vec3) : ℝ :=
  (2*prescribedPD t+(prescribedP t)^2-1)/(576*safeZ Y)

private def safeRho (t : ℝ) (Y : Vec3) : ℝ :=
  Real.sqrt (regularize (1/10) ((Y 0)^2*(1-1/safeP Y)-safeD t Y))

private theorem safeP_pos (Y : Vec3) : 0<safeP Y :=
  lt_of_lt_of_le (by norm_num) (regularize_ge (by norm_num) (Y 1))

private theorem safeZ_pos (Y : Vec3) : 0<safeZ Y :=
  lt_of_lt_of_le (by norm_num) (regularize_ge (by norm_num) (Y 2))

private theorem safeP_smooth : ContDiff ℝ ∞ safeP :=
  (regularize_smooth _).comp (coord3 1).contDiff

private theorem safeZ_smooth : ContDiff ℝ ∞ safeZ :=
  (regularize_smooth _).comp (coord3 2).contDiff

private theorem prescribedPD_smooth : ContDiff ℝ ∞ prescribedPD := by
  unfold prescribedPD
  exact contDiff_const.mul (smoothH_smooth.sub
    (smoothH_smooth.comp (contDiff_id.sub contDiff_const)))

private theorem safeD_smooth : ContDiff ℝ ∞ (Function.uncurry safeD) := by
  unfold Function.uncurry safeD
  exact (((contDiff_const.mul (prescribedPD_smooth.comp contDiff_fst)).add
    ((prescribedP_smooth.comp contDiff_fst).pow 2)).sub contDiff_const).div
    (contDiff_const.mul (safeZ_smooth.comp contDiff_snd))
    (fun z=>mul_ne_zero (by norm_num) (safeZ_pos z.2).ne')

private theorem safeRho_smooth : ContDiff ℝ ∞ (Function.uncurry safeRho) := by
  unfold Function.uncurry safeRho
  have hx : ContDiff ℝ ∞ (fun z : ℝ×Vec3 => z.2 0) :=
    (coord3 0).contDiff.comp contDiff_snd
  have hP : ContDiff ℝ ∞ (fun z : ℝ×Vec3 => 1/safeP z.2) :=
    contDiff_const.div (safeP_smooth.comp contDiff_snd) (fun z=>(safeP_pos z.2).ne')
  have hOne : ContDiff ℝ ∞ (fun _ : ℝ×Vec3=>(1:ℝ)) := contDiff_const
  have H := ((hx.pow 2).mul (hOne.sub hP)).sub safeD_smooth
  exact ((regularize_smooth (1/10)).comp H).sqrt
    (fun z => (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/10) (regularize_ge
      (by norm_num : (0:ℝ)<1/10) ((z.2 0)^2*(1-1/safeP z.2)-safeD z.1 z.2))).ne')

/-- Smooth compactly supported auxiliary vector field. It agrees with
the true feedback on each enlarged interval checked above. -/
private def clampedFeedback (t : ℝ) (Y : Vec3) : Vec3 :=
  let p := prescribedP t
  let pd := prescribedPD t
  let x := Y 0
  let P := safeP Y
  let z := safeZ Y
  let d := safeD t Y
  let ρ := safeRho t Y
  cut Y • mkVec3
    (p*x*(2*x^2/P+2*d-3/2)+3*x^2-2*x^2/P-2*d-4*ρ+1/2)
    (2*p*x^2+4*p*d*P+x*(3*P-2))
    (4*p*(2*pd+p^2-1)/576-p*z-4*x*z/P)

private theorem clampedFeedback_smooth : ContDiff ℝ ∞ (Function.uncurry clampedFeedback) := by
  let p := fun z : ℝ×Vec3 => prescribedP z.1
  let pd := fun z : ℝ×Vec3 => prescribedPD z.1
  let x := fun z : ℝ×Vec3 => z.2 0
  let P := fun z : ℝ×Vec3 => safeP z.2
  let Z := fun z : ℝ×Vec3 => safeZ z.2
  let d := Function.uncurry safeD
  let ρ := Function.uncurry safeRho
  have hp : ContDiff ℝ ∞ p := prescribedP_smooth.comp contDiff_fst
  have hpd : ContDiff ℝ ∞ pd := prescribedPD_smooth.comp contDiff_fst
  have hx : ContDiff ℝ ∞ x := (coord3 0).contDiff.comp contDiff_snd
  have hP : ContDiff ℝ ∞ P := safeP_smooth.comp contDiff_snd
  have hZ : ContDiff ℝ ∞ Z := safeZ_smooth.comp contDiff_snd
  have hd : ContDiff ℝ ∞ d := safeD_smooth
  have hr : ContDiff ℝ ∞ ρ := safeRho_smooth
  have hPn (q : ℝ×Vec3) : P q≠0 := (safeP_pos q.2).ne'
  have hF₁ : ContDiff ℝ ∞ (fun q=>p q*x q*(2*(x q)^2/P q+2*d q-3/2)+3*(x q)^2-
      2*(x q)^2/P q-2*d q-4*ρ q+1/2) := by fun_prop (disch:=assumption)
  have hF₂ : ContDiff ℝ ∞ (fun q=>2*p q*(x q)^2+4*p q*d q*P q+x q*(3*P q-2)) := by fun_prop
  have hF₃ : ContDiff ℝ ∞ (fun q=>4*p q*(2*pd q+(p q)^2-1)/576-p q*Z q-4*x q*Z q/P q) := by
    fun_prop (disch:=assumption)
  exact (cut_smooth.comp contDiff_snd).smul (contDiff_mkVec3 hF₁ hF₂ hF₃)

private theorem clampedFeedback_zero (t : ℝ) (Y : Vec3) (hY : 4≤‖Y‖) :
    clampedFeedback t Y=0 := by simp [clampedFeedback,cut_eq_zero hY]

private def trueFeedback (t : ℝ) (Y : Vec3) : Vec3 :=
  mkVec3 (feedbackX (prescribedP t) (prescribedPD t) (Y 0) (Y 1) (Y 2))
    (feedbackP (prescribedP t) (prescribedPD t) (Y 0) (Y 1) (Y 2))
    (feedbackZ (prescribedP t) (prescribedPD t) (Y 0) (Y 1) (Y 2))

private theorem clampedFeedback_eq {j n : ℕ} (hn : 0<n) (hj : j+n≤501) {B : Box3} {M : Rates} (hB : validStep j n B M=true)
    {t : ℝ} (ht : t∈Icc ((j:ℝ)/2000) (((j:ℝ)+(n:ℝ))/2000)) (Y : Vec3)
    (hY : contains (enlarged B n M) Y) :
    clampedFeedback t Y=trueFeedback t Y ∧
    (13/10:ℝ)≤Y 1 ∧ (9/20:ℝ)≤Y 2 ∧
    (21/100:ℝ)≤feedbackRad (prescribedP t) (prescribedPD t) (Y 0) (Y 1) (Y 2) := by
  obtain ⟨hxl,hxh,hPl,hPh,hzl,hzh,hrad,_,_,_,_,_,_,_,_,_⟩ := validStep_bounds hB
  rcases hY with ⟨hx,hP,hz⟩
  change (((enlarged B n M).x.lo:ℝ)≤Y 0 ∧ Y 0≤((enlarged B n M).x.hi:ℝ)) at hx
  change (((enlarged B n M).P.lo:ℝ)≤Y 1 ∧ Y 1≤((enlarged B n M).P.hi:ℝ)) at hP
  change (((enlarged B n M).z.lo:ℝ)≤Y 2 ∧ Y 2≤((enlarged B n M).z.hi:ℝ)) at hz
  obtain ⟨hR,hF₁,hF₂,hF₃⟩ := enclosure_contains hB
    (velocityBox_contains j n hn hj ht) (accelerationBox_contains j n hn hj ht) hx hP hz
  have hP' : (13/10:ℝ)≤Y 1 := (by simpa using rat_le_real hPl : (13/10:ℝ)≤((enlarged B n M).P.lo:ℝ)).trans hP.1
  have hz' : (9/20:ℝ)≤Y 2 := (by simpa using rat_le_real hzl : (9/20:ℝ)≤((enlarged B n M).z.lo:ℝ)).trans hz.1
  have hP0 : safeP Y=Y 1 := regularize_eq (by norm_num) (by linarith)
  have hz0 : safeZ Y=Y 2 := regularize_eq (by norm_num) (by linarith)
  have hr0 : (21/100:ℝ)≤feedbackRad (prescribedP t) (prescribedPD t) (Y 0) (Y 1) (Y 2) :=
    (by simpa using rat_le_real hrad : (21/100:ℝ)≤((enclosure j n B M).1.lo:ℝ)).trans hR.1
  have hρ : safeRho t Y=Real.sqrt (feedbackRad (prescribedP t) (prescribedPD t) (Y 0) (Y 1) (Y 2)) := by
    unfold safeRho safeD feedbackRad
    rw [hP0,hz0]
    simp only [pow_two]
    congr 1
    apply regularize_eq (by norm_num)
    unfold feedbackRad at hr0
    linarith
  have hx' : (4/5:ℝ)≤Y 0 ∧ Y 0≤6/5 :=
    ⟨(by simpa using rat_le_real hxl : (4/5:ℝ)≤((enlarged B n M).x.lo:ℝ)).trans hx.1,
     hx.2.trans (by simpa using rat_le_real hxh)⟩
  have hP'' : Y 1≤(21/10:ℝ) := hP.2.trans (by simpa using rat_le_real hPh)
  have hz'' : Y 2≤(11/10:ℝ) := hz.2.trans (by simpa using rat_le_real hzh)
  have hnorm : ‖Y‖^2≤15 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx'.2) (by linarith [hx'.1] : 0≤Y 0+6/5),
      mul_nonneg (sub_nonneg.mpr hP'') (by linarith : 0≤Y 1+21/10),
      mul_nonneg (sub_nonneg.mpr hz'') (by linarith : 0≤Y 2+11/10)]
  have hcut := cut_eq_one hnorm
  refine ⟨?_,hP',hz',hr0⟩
  unfold clampedFeedback trueFeedback feedbackX feedbackP feedbackZ
  rw [hcut,one_smul,hP0,hz0,hρ]
  unfold safeD
  rw [hz0]
  simp only [pow_two]

private theorem clampedFeedback_enclosed {j n : ℕ} (hn : 0<n) (hj : j+n≤501)
    {B : Box3} {M : Rates} (hB : validStep j n B M=true)
    {t : ℝ} (ht : t∈Icc ((j:ℝ)/2000) (((j:ℝ)+(n:ℝ))/2000)) (Y : Vec3)
    (hY : contains (enlarged B n M) Y) :
    contains (enclosure j n B M).2 (clampedFeedback t Y) := by
  have hEq := (clampedFeedback_eq hn hj hB ht Y hY).1
  rcases hY with ⟨hx,hP,hz⟩
  obtain ⟨_,h1,h2,h3⟩ := enclosure_contains hB
    (velocityBox_contains j n hn hj ht) (accelerationBox_contains j n hn hj ht) hx hP hz
  rw [hEq]
  exact ⟨by simpa [trueFeedback] using h1,by simpa [trueFeedback] using h2,
    by simpa [trueFeedback] using h3⟩

/-- The finite entrance stage has a genuine smooth solution and a
certified enclosure at the end of the prescribed bounce. -/
private theorem exists_bounce :
    ∃ y : ℝ→Vec3, y 0=mkVec3 1 (4/3) 1 ∧ ContDiff ℝ ∞ y ∧
      (∀ t, HasDerivAt y (clampedFeedback t (y t)) t) ∧
      contains checkpoint65 (y (501/2000)) ∧
      (∀ t∈Icc (0:ℝ) (501/2000),
        HasDerivAt y (trueFeedback t (y t)) t ∧ (13/10:ℝ)≤y t 1 ∧ (9/20:ℝ)≤y t 2 ∧
        (21/100:ℝ)≤feedbackRad (prescribedP t) (prescribedPD t) (y t 0) (y t 1) (y t 2)) := by
  obtain ⟨y,hy0,hys,hyd⟩ := exists_smooth_boundedSupport_solution clampedFeedback
    clampedFeedback_smooth 4 (by norm_num) clampedFeedback_zero (mkVec3 1 (4/3) 1)
  have hi : contains init (y (((0:ℕ):ℝ)/2000)) := by
    rw [Nat.cast_zero,zero_div,hy0]
    norm_num [contains,init,gridBox,gridInterval,D,TruthMines.IntervalBnB.Interval.Contains,Ivl.realInterval,Ivl.lo,Ivl.hi]
  have hfield : ∀ j n B M, 0<n → j+n≤501 → validStep j n B M=true →
      ∀ t∈Icc ((j:ℝ)/2000) (((j:ℝ)+(n:ℝ))/2000),
        contains (enlarged B n M) (y t) →
          contains (enclosure j n B M).2 (clampedFeedback t (y t)) :=
    fun j n B M hn hj hv t ht hY=>clampedFeedback_enclosed hn hj hv ht (y t) hY
  refine ⟨y,hy0,hys,hyd,chain_sound checkedBounce (by decide) y
    (fun t=>clampedFeedback t (y t)) hyd hi hfield,?_⟩
  intro t ht
  obtain ⟨j,n,B,M,hn,hj,hv,hmem,hY⟩ :=
    chain_cover checkedBounce (by decide) y (fun t=>clampedFeedback t (y t)) hyd hi hfield (by decide) t
      (by simpa using ht)
  obtain ⟨he,hP,hz,hR⟩ := clampedFeedback_eq hn hj hv hmem (y t) hY
  exact ⟨he ▸ hyd t,hP,hz,hR⟩

end BounceInterval
end BounceSolution


section TargetEquilibria

/-- The asymptotic control is positive and strictly decreases along the
parameter interval; the stable root below is selected in a fixed box. -/
private def targetRho (α : Set.Icc (0 : ℝ) 1) : ℝ := 13/200-(α:ℝ)/100

private theorem targetRho_bounds (α : Set.Icc (0 : ℝ) 1) :
    (11/200:ℝ)≤targetRho α ∧ targetRho α≤13/200 := by
  unfold targetRho
  have h := α.property
  exact ⟨by linarith [h.2],by linarith [h.1]⟩

private def equilibriumPoly (ρ x : ℝ) : ℝ :=
  2*x^3+x^2-(2*ρ^2+3/2)*x+2*ρ^2-4*ρ+1/2

private theorem equilibriumPoly_strictAnti (ρ : ℝ) :
    StrictAntiOn (equilibriumPoly ρ) (Icc (9/50:ℝ) (3/10)) := by
  intro x hx y hy hxy
  have hsum : x^2+x*y+y^2≤27/100 := by
    have hx0 : 0≤x := by linarith [hx.1]
    have hy0 : 0≤y := by linarith [hy.1]
    have h1 : x^2≤9/100 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith : 0≤x+3/10)]
    have h2 : y^2≤9/100 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (by linarith : 0≤y+3/10)]
    have h3 : x*y≤9/100 := by
      calc
        x*y≤(3/10)*y := mul_le_mul_of_nonneg_right hx.2 hy0
        _≤9/100 := by nlinarith [hy.2]
    linarith
  have hc : 2*(x^2+x*y+y^2)+(x+y)-(2*ρ^2+3/2)<0 := by
    nlinarith [hx.2,hy.2,sq_nonneg ρ]
  have h := mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hc
  unfold equilibriumPoly
  nlinarith only [h]

private theorem equilibriumPoly_strictAntiControl {x a b : ℝ}
    (hx : x∈Icc (9/50:ℝ) (3/10))
    (ha : a∈Icc (11/200:ℝ) (13/200))
    (hb : b∈Icc (11/200:ℝ) (13/200)) (hab : a<b) :
    equilibriumPoly b x<equilibriumPoly a x := by
  have h₀ : 0≤a+b := by linarith [ha.1,hb.1]
  have h₁ : 1-x≤1 := by linarith [hx.1]
  have h₂ : (a+b)*(1-x)≤13/100 := by
    calc
      _≤(a+b)*1 := mul_le_mul_of_nonneg_left h₁ h₀
      _≤_ := by linarith [ha.2,hb.2]
  have hs : 2*(a+b)*(1-x)-4<0 := by linarith
  have hm := mul_neg_of_pos_of_neg (sub_pos.mpr hab) hs
  unfold equilibriumPoly
  nlinarith only [hm]

private theorem equilibriumPoly_sign {ρ : ℝ}
    (hρ : ρ∈Icc (11/200:ℝ) (13/200)) :
    0<equilibriumPoly ρ (9/50) ∧ equilibriumPoly ρ (3/10)<0 := by
  have h₁ : equilibriumPoly (13/200) (9/50)≤equilibriumPoly ρ (9/50) := by
    rcases lt_or_eq_of_le hρ.2 with h|h
    · exact (equilibriumPoly_strictAntiControl (by norm_num) hρ (by norm_num) h).le
    · rw [h]
  have h₂ : equilibriumPoly ρ (3/10)≤equilibriumPoly (11/200) (3/10) := by
    rcases lt_or_eq_of_le hρ.1 with h|h
    · exact (equilibriumPoly_strictAntiControl (by norm_num) (by norm_num) hρ h).le
    · rw [← h]
  constructor
  · apply lt_of_lt_of_le _ h₁
    norm_num [equilibriumPoly]
  · apply lt_of_le_of_lt h₂
    norm_num [equilibriumPoly]

private theorem equilibrium_root_exists {ρ : ℝ}
    (hρ : ρ∈Icc (11/200:ℝ) (13/200)) :
    ∃ x∈Ioo (9/50:ℝ) (3/10),equilibriumPoly ρ x=0 := by
  obtain ⟨h₁,h₂⟩ := equilibriumPoly_sign hρ
  have hc : Continuous (equilibriumPoly ρ) := by
    unfold equilibriumPoly
    fun_prop
  have hmid := intermediate_value_Icc' (show (9/50:ℝ)≤3/10 by norm_num) hc.continuousOn
  obtain ⟨x,hx,hzero⟩ := hmid (show (0:ℝ)∈Icc (equilibriumPoly ρ (3/10))
    (equilibriumPoly ρ (9/50)) from ⟨h₂.le,h₁.le⟩)
  refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,hzero⟩
  · intro h
    rw [←h] at hzero
    linarith
  · intro h
    rw [h] at hzero
    linarith

private def targetX (α : Set.Icc (0 : ℝ) 1) : ℝ :=
  Classical.choose (equilibrium_root_exists (targetRho_bounds α))

private theorem targetX_spec (α : Set.Icc (0 : ℝ) 1) :
    targetX α∈Ioo (9/50:ℝ) (3/10) ∧ equilibriumPoly (targetRho α) (targetX α)=0 :=
  Classical.choose_spec (equilibrium_root_exists (targetRho_bounds α))

private theorem targetX_strictMono : StrictMono targetX := by
  intro α β hαβ
  have hr : targetRho β<targetRho α := by
    unfold targetRho
    linarith [show (α:ℝ)<(β:ℝ) from hαβ]
  obtain ⟨ha,ha0⟩ := targetX_spec α
  obtain ⟨hb,hb0⟩ := targetX_spec β
  have hneg := equilibriumPoly_strictAntiControl
    (x:=targetX α) (Ioo_subset_Icc_self ha) (targetRho_bounds β) (targetRho_bounds α) hr
  rw [ha0] at hneg
  by_contra! h
  have hq := (equilibriumPoly_strictAnti (targetRho β)).antitoneOn
    (Ioo_subset_Icc_self hb) (Ioo_subset_Icc_self ha) h
  linarith

private def equilibriumDen (ρ x : ℝ) : ℝ := 4*x^2-4*ρ^2+3*x

private def targetPi (α : Set.Icc (0 : ℝ) 1) : ℝ :=
  (2*(targetX α)^2+2*targetX α)/equilibriumDen (targetRho α) (targetX α)

private theorem equilibriumDen_pos {ρ x : ℝ}
    (hρ : ρ∈Icc (11/200:ℝ) (13/200))
    (hx : x∈Icc (9/50:ℝ) (3/10)) : 0<equilibriumDen ρ x := by
  have hρ2 : ρ^2≤(13/200:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hρ.2) (by linarith [hρ.1] : 0≤13/200+ρ)]
  unfold equilibriumDen
  nlinarith [sq_nonneg x,hx.1]

private theorem targetPi_bounds (α : Set.Icc (0 : ℝ) 1) :
    (31/50:ℝ)≤targetPi α ∧ targetPi α≤7/10 := by
  let ρ := targetRho α
  let x := targetX α
  have hr : ρ∈Icc (11/200:ℝ) (13/200) := targetRho_bounds α
  have hx : x∈Icc (9/50:ℝ) (3/10) := Ioo_subset_Icc_self (targetX_spec α).1
  have hd := equilibriumDen_pos hr hx
  change (31/50:ℝ)≤(2*x^2+2*x)/equilibriumDen ρ x ∧
    (2*x^2+2*x)/equilibriumDen ρ x≤7/10
  constructor
  · apply (le_div_iff₀ hd).2
    unfold equilibriumDen
    have h := mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤x by linarith [hx.1])
    have hρ := mul_nonneg (sub_nonneg.mpr hr.1) (show 0≤ρ+11/200 by linarith [hr.1])
    nlinarith [hx.2]
  · apply (div_le_iff₀ hd).2
    unfold equilibriumDen
    have hρ := mul_nonneg (sub_nonneg.mpr hr.2) (show 0≤ρ+13/200 by linarith [hr.1])
    nlinarith [hx.1,sq_nonneg x]

/-- The target decay exponent is the exact logarithmic damping
rate of the second form at the equilibrium. -/
private def targetSigma (α : Set.Icc (0 : ℝ) 1) : ℝ :=
  3/2+2*(targetX α)^2-2*(targetRho α)^2+3*targetX α

private theorem targetSigma_gt_two (α : Set.Icc (0 : ℝ) 1) : 2<targetSigma α := by
  have hx := (targetX_spec α).1
  have hr := targetRho_bounds α
  have hρ := mul_nonneg (sub_nonneg.mpr hr.2)
    (show 0≤targetRho α+13/200 by linarith [hr.1])
  unfold targetSigma
  nlinarith [hx.1,sq_nonneg (targetX α)]

private theorem targetSigma_strictMono : StrictMono targetSigma := by
  intro α β h
  have hx := targetX_strictMono h
  have hr : targetRho β<targetRho α := by
    unfold targetRho
    linarith [show (α:ℝ)<(β:ℝ) from h]
  have hx₀ := (targetX_spec α).1.1
  have hρ₀ := (targetRho_bounds β).1
  have hxx := mul_pos (sub_pos.mpr hx) (show 0<targetX β+targetX α by linarith)
  have hρρ := mul_pos (sub_pos.mpr hr) (show 0<targetRho α+targetRho β by linarith)
  unfold targetSigma
  nlinarith

/-- At the equilibrium, the scalar curvature coefficient of v² is
strictly positive; it is not just a small absolute error. -/
private theorem targetScalarCoefficient_pos (α : Set.Icc (0 : ℝ) 1) :
    0<(targetX α)^2-targetPi α*((targetX α)^2-(targetRho α)^2) := by
  let x:=targetX α
  let ρ:=targetRho α
  have hx : x∈Icc (9/50:ℝ) (3/10) := Ioo_subset_Icc_self (targetX_spec α).1
  have hr : ρ∈Icc (11/200:ℝ) (13/200) := targetRho_bounds α
  have hd := equilibriumDen_pos hr hx
  change 0<x^2-(2*x^2+2*x)/equilibriumDen ρ x*(x^2-ρ^2)
  apply (div_pos_iff_of_pos_right hd).mp ?_
  have he : (x^2-(2*x^2+2*x)/equilibriumDen ρ x*(x^2-ρ^2)) /
      equilibriumDen ρ x = (x*(2*x^3+x^2+2*ρ^2*(1-x))) /
        (equilibriumDen ρ x)^2 := by
    field_simp [hd.ne']
    unfold equilibriumDen
    ring
  rw [he]
  have hx0 : 0<x := by linarith [hx.1]
  have hx1 : 0≤1-x := by linarith [hx.2]
  positivity

end TargetEquilibria


section ScalarZero

/-- A first arrival at a lower wall has nonpositive left-hand velocity.
The dual statement follows by negation. -/
private theorem derivative_nonpos_at_lower_wall {a b lo d : ℝ} {f : ℝ→ℝ}
    (hab : a<b) (hd : HasDerivAt f d b) (hb : f b=lo)
    (hprev : ∀ t∈Ico a b,lo≤f t) : d≤0 := by
  have hm : IsMinOn f (Icc a b) b := by
    intro t ht
    show f b≤f t
    rcases lt_or_eq_of_le ht.2 with h|h
    · rw [hb]; exact hprev t ⟨ht.1,h⟩
    · rw [h]
  have hv : a-b∈posTangentConeAt (Icc a b) b :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm,segment_eq_Icc hab.le])
  have hh : 0≤(a-b)*d := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul] using
      hm.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasDerivWithinAt.hasFDerivWithinAt hv
  exact nonpos_of_mul_nonneg_right hh (sub_neg.mpr hab)

private theorem derivative_nonneg_at_upper_wall {a b hi d : ℝ} {f : ℝ→ℝ}
    (hab : a<b) (hd : HasDerivAt f d b) (hb : f b=hi)
    (hprev : ∀ t∈Ico a b,f t≤hi) : 0≤d := by
  have h := derivative_nonpos_at_lower_wall hab hd.neg (show -f b= -hi by rw [hb])
    (fun t ht=>neg_le_neg (hprev t ht))
  linarith

/-- On a finite interval, a scalar homogeneous linear ODE has the
integrating-factor solution, also when its coefficient varies with
another component of the trajectory. -/
private theorem scalar_linear_solution {a b : ℝ} (hab : a≤b)
    (f k : ℝ→ℝ) (hk : Continuous k)
    (hf : ∀ t∈Icc a b, HasDerivAt f (k t*f t) t) :
    f b=f a*Real.exp (∫ t in a..b,k t) := by
  let I : ℝ→ℝ := fun t=>primitive k t-primitive k a
  let g : ℝ→ℝ := fun t=>f t*Real.exp (-I t)
  have hi (t : ℝ) : HasDerivAt I (k t) t :=
    (primitive_deriv hk t).sub_const _
  have hg (t : ℝ) (ht : t∈Icc a b) : HasDerivAt g 0 t := by
    convert (hf t ht).mul ((hi t).neg.exp) using 1
    ring
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht=>(hg t ht).continuousAt.continuousWithinAt)
    (fun t ht=>hg t (Ioo_subset_Icc_self ht)) (intervalIntegrable_const (μ:=MeasureTheory.volume) (c:=(0:ℝ)))
  simp only [intervalIntegral.integral_zero] at hEq
  have e : g b=f a := by
    have h : g a=f a := by simp [g,I]
    linarith
  have hI : I b=∫ t in a..b,k t := by
    unfold I primitive
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (hk.intervalIntegrable (0:ℝ) a) (hk.intervalIntegrable a b)
    linarith
  change f b*Real.exp (-I b)=f a at e
  rw [← hI,← e,mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]


private theorem scalar_exp_forced_bound {f : ℝ→ℝ} {a b C : ℝ}
    (ha : 0<a) (hab : a<b) (hC : 0≤C)
    (hd : ∀ t≥0,∃ d, HasDerivAt f d t ∧ d+a*f t≤C*Real.exp (-b*t)) {t : ℝ} (ht : 0≤t) :
    f t≤(f 0+C/(b-a))*Real.exp (-a*t) := by
  let G : ℝ→ℝ := fun s=>f s*Real.exp (a*s)+C/(b-a)*Real.exp (-(b-a)*s)
  have hba : 0<b-a := sub_pos.mpr hab
  have hG (s : ℝ) (hs : 0≤s) :
      ∃ d,HasDerivAt G d s ∧ d≤0 := by
    obtain ⟨d,hd₁,hd₂⟩ := hd s hs
    have hda := ((hasDerivAt_id s).const_mul a).exp
    have hdb := ((hasDerivAt_id s).const_mul (-(b-a))).exp
    have h := (hd₁.mul hda).add (hdb.const_mul (C/(b-a)))
    have hE : Real.exp (a*s)*Real.exp (-b*s)=Real.exp (-(b-a)*s) := by
      rw [←Real.exp_add]; congr 1; ring
    refine ⟨(d+a*f s)*Real.exp (a*s)-C*Real.exp (-(b-a)*s),?_,?_⟩
    · convert h using 1
      field_simp [hba.ne']
      ring
    · have hm := mul_le_mul_of_nonneg_right hd₂ (Real.exp_pos (a*s)).le
      rw [mul_assoc,mul_comm (Real.exp (-b*s)),hE] at hm
      linarith
  have hmono : AntitoneOn G (Icc (0:ℝ) t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) _
    · intro s hs
      obtain ⟨d,hd,hd'⟩ := hG s hs.1
      exact hd.continuousAt.continuousWithinAt
    · intro s hs
      obtain ⟨d,hd,hd'⟩ := hG s (interior_subset hs).1
      rw [hd.deriv]
      exact hd'
  have h := hmono (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  have hterm : 0≤C/(b-a)*Real.exp (-(b-a)*t) := by positivity
  have H : f t*Real.exp (a*t)≤f 0+C/(b-a) := by
    dsimp [G] at h
    simp only [mul_zero,Real.exp_zero,mul_one] at h
    linarith
  have hExp : (f 0+C/(b-a))*Real.exp (-a*t)=(f 0+C/(b-a))/Real.exp (a*t) := by
    rw [show -a*t=-(a*t) by ring,Real.exp_neg,div_eq_mul_inv]
  rw [hExp]
  exact (le_div_iff₀ (Real.exp_pos _)).2 H

private def zeroX (x u : ℝ) : ℝ :=
  2*u*x^3+(3-2*u)*x^2-4*x*Real.sqrt (1-u)-3*x/2+1/2
private def zeroU (x u : ℝ) : ℝ := (-3*x+2*x*(1-x)*u)*u
private def zeroZ (x u z : ℝ) : ℝ := -(1+4*x*u)*z

private theorem zeroX_lower {u : ℝ} (hu : u∈Icc (0:ℝ) (53/100)) :
    0<zeroX (1/20) u := by
  have hs : Real.sqrt (1-u)≤1 := by
    apply (Real.sqrt_le_iff).2
    constructor <;> linarith [hu.1]
  unfold zeroX
  nlinarith [hu.1,hu.2]

private theorem zeroX_upper {u : ℝ} (hu : u∈Icc (0:ℝ) (53/100)) :
    zeroX (11/10) u<0 := by
  have hs : (17/25:ℝ)<Real.sqrt (1-u) := by
    apply (Real.lt_sqrt (by norm_num)).2
    nlinarith [hu.2]
  unfold zeroX
  nlinarith [hu.1,hu.2]

private theorem zeroU_coeff {x u : ℝ} (hx : x∈Icc (1/20:ℝ) (11/10))
    (hu : u∈Icc (0:ℝ) (53/100)) :
    -3*x+2*x*(1-x)*u≤ -1/20 := by
  have hx0 : 0≤x := by linarith [hx.1]
  have hm : (1-x)*u≤53/100 := by
    calc
      _≤1*u := mul_le_mul_of_nonneg_right (by linarith) hu.1
      _≤_ := by simpa using hu.2
  nlinarith [mul_le_mul_of_nonneg_left hm (show 0≤2*x by positivity),hx.1]

private theorem zeroX_small_u {x u : ℝ} (hx : x∈Icc (1/5:ℝ) (11/10))
    (hu : u∈Icc (0:ℝ) (1/10)) :
    zeroX x u≤ -2/5 := by
  have hs : (47/50:ℝ)≤Real.sqrt (1-u) := by
    apply (Real.le_sqrt (by norm_num) (by linarith [hu.2])).2
    nlinarith [hu.2]
  have hx0 : 0≤x := by linarith [hx.1]
  have hxu : 2*u*x^3≤(1/5)*x^3 :=
    mul_le_mul_of_nonneg_right (by linarith [hu.2]) (pow_nonneg hx0 3)
  have hxx : x^3≤(11/10)*x^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx.2 (sq_nonneg x)]
  have hquad : x^2≤(13/10)*x-11/50 :=
    by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) (sub_nonpos.mpr hx.2)]
  have hprod := mul_le_mul_of_nonneg_left hs (show 0≤4*x by positivity)
  have hu' := mul_nonneg hu.1 (sq_nonneg x)
  unfold zeroX
  nlinarith [hx.1]

end ScalarZero


namespace ScalarZeroPhase

private def region (Y : Vec3) : Prop :=
  (1/20:ℝ)<Y 0 ∧ Y 0<11/10 ∧ 0<Y 1 ∧ Y 1<53/100 ∧ 0<Y 2 ∧ Y 2<1

private def closedRegion (Y : Vec3) : Prop :=
  (1/20:ℝ)≤Y 0 ∧ Y 0≤11/10 ∧ 0≤Y 1 ∧ Y 1≤53/100 ∧ 0≤Y 2 ∧ Y 2≤1

private theorem region_closed {Y : Vec3} (h : region Y) : closedRegion Y :=
  ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.1.le,h.2.2.2.2.1.le,h.2.2.2.2.2.le⟩

private def field (Y : Vec3) : Vec3 :=
  let x := Y 0
  let u := Y 1
  let z := Y 2
  mkVec3 (zeroX x u) (zeroU x u) (zeroZ x u z)

private def clamped (Y : Vec3) : Vec3 :=
  let x := Y 0
  let u := Y 1
  let z := Y 2
  BounceInterval.cut Y • mkVec3
    (2*u*x^3+(3-2*u)*x^2-4*x*Real.sqrt (regularize (1/5) (1-u))-3*x/2+1/2)
    (zeroU x u) (zeroZ x u z)

private theorem smooth_clamped : ContDiff ℝ ∞ clamped := by
  let x : Vec3→ℝ := fun Y=>Y 0
  let u : Vec3→ℝ := fun Y=>Y 1
  let z : Vec3→ℝ := fun Y=>Y 2
  let s : Vec3→ℝ := fun Y=>Real.sqrt (regularize (1/5) (1-u Y))
  have hx : ContDiff ℝ ∞ x := (coord3 0).contDiff
  have hu : ContDiff ℝ ∞ u := (coord3 1).contDiff
  have hz : ContDiff ℝ ∞ z := (coord3 2).contDiff
  have hs : ContDiff ℝ ∞ s :=
    ((regularize_smooth (1/5)).comp (contDiff_const.sub hu)).sqrt
      (fun Y=> (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/5)
        (regularize_ge (by norm_num) (1-u Y))).ne')
  have hf₁ : ContDiff ℝ ∞ (fun Y=>2*u Y*(x Y)^3+
    (3-2*u Y)*(x Y)^2-4*x Y*s Y-3*x Y/2+1/2) := by fun_prop
  have hf₂ : ContDiff ℝ ∞ (fun Y=>zeroU (x Y) (u Y)) := by unfold zeroU; fun_prop
  have hf₃ : ContDiff ℝ ∞ (fun Y=>zeroZ (x Y) (u Y) (z Y)) := by unfold zeroZ; fun_prop
  exact BounceInterval.cut_smooth.smul (contDiff_mkVec3 hf₁ hf₂ hf₃)

private theorem clamped_eq {Y : Vec3} (h : closedRegion Y) : clamped Y=field Y := by
  obtain ⟨hx₁,hx₂,hu₁,hu₂,hz₁,hz₂⟩ := h
  have hnorm : ‖Y‖^2≤15 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx₂) (show 0≤Y 0+11/10 by linarith),
      mul_nonneg (sub_nonneg.mpr hu₂) (show 0≤Y 1+53/100 by linarith),
      mul_nonneg (sub_nonneg.mpr hz₂) (show 0≤Y 2+1 by linarith)]
  unfold clamped field zeroX
  rw [BounceInterval.cut_eq_one hnorm,one_smul,regularize_eq (by norm_num) (by linarith)]

private theorem exists_solution (Y₀ : Vec3) (h₀ : region Y₀) :
    ∃ Y : ℝ→Vec3, Y 0=Y₀ ∧ ContDiff ℝ ∞ Y ∧
      (∀ t≥0,region (Y t)) ∧ (∀ t≥0,HasDerivAt Y (field (Y t)) t) := by
  obtain ⟨Y,hY0,hYs,hYd⟩ := exists_smooth_boundedSupport_solution
    (fun (_:ℝ) Y=>clamped Y) (smooth_clamped.comp contDiff_snd)
    4 (by norm_num) (fun _ y h=>by simp [clamped,BounceInterval.cut_eq_zero h]) Y₀
  have hcont (i : Fin 3) : Continuous (fun t=>Y t i) :=
    (coord3 i).continuous.comp hYs.continuous
  have hd (i : Fin 3) (t : ℝ) : HasDerivAt (fun s=>Y s i) (clamped (Y t) i) t := by
    convert (coord3 i).hasFDerivAt.comp_hasDerivAt t (hYd t) using 1 <;> rfl
  have hopen : IsOpen {t:ℝ | region (Y t)} :=
    (isOpen_lt continuous_const (hcont 0)).inter ((isOpen_lt (hcont 0) continuous_const).inter
      ((isOpen_lt continuous_const (hcont 1)).inter ((isOpen_lt (hcont 1) continuous_const).inter
        ((isOpen_lt continuous_const (hcont 2)).inter (isOpen_lt (hcont 2) continuous_const)))))
  have hclosed : IsClosed {t:ℝ | closedRegion (Y t)} :=
    (isClosed_le continuous_const (hcont 0)).inter ((isClosed_le (hcont 0) continuous_const).inter
      ((isClosed_le continuous_const (hcont 1)).inter ((isClosed_le (hcont 1) continuous_const).inter
        ((isClosed_le continuous_const (hcont 2)).inter (isClosed_le (hcont 2) continuous_const)))))
  have hregion (b : ℝ) (hb : 0≤b) : region (Y b) := by
    apply BounceInterval.no_first_exit hopen (by rwa [hY0]) _ b ⟨hb,le_rfl⟩
    intro c hc hprev
    have hsub : Ico 0 c⊆{t:ℝ | closedRegion (Y t)} :=
      fun t ht=>region_closed (hprev t ht)
    have hcl : Icc 0 c⊆{t:ℝ | closedRegion (Y t)} := by
      rw [←closure_Ico (a:=(0:ℝ)) (b:=c) (ne_of_lt hc.1)]
      exact closure_minimal hsub hclosed
    have hwall := hcl (right_mem_Icc.mpr hc.1.le)
    have hd₁ (t : ℝ) (ht : t∈Icc 0 c) :
        HasDerivAt (fun s=>Y s 0) (zeroX (Y t 0) (Y t 1)) t := by
      simpa [clamped_eq (hcl ht),field] using hd 0 t
    have hd₂ (t : ℝ) (ht : t∈Icc 0 c) :
        HasDerivAt (fun s=>Y s 1) (zeroU (Y t 0) (Y t 1)) t := by
      simpa [clamped_eq (hcl ht),field] using hd 1 t
    have hd₃ (t : ℝ) (ht : t∈Icc 0 c) :
        HasDerivAt (fun s=>Y s 2) (zeroZ (Y t 0) (Y t 1) (Y t 2)) t := by
      simpa [clamped_eq (hcl ht),field] using hd 2 t
    have hu : 0<Y c 1 := by
      let k := fun t=>-3*Y t 0+2*Y t 0*(1-Y t 0)*Y t 1
      have hk : Continuous k := by dsimp [k]; fun_prop
      have he := scalar_linear_solution hc.1.le (fun t=>Y t 1) k hk
        (fun t ht=>hd₂ t ht)
      rw [he,hY0]
      exact mul_pos h₀.2.2.1 (Real.exp_pos _)
    have hz : 0<Y c 2 := by
      let k := fun t=>-(1+4*Y t 0*Y t 1)
      have hk : Continuous k := by dsimp [k]; fun_prop
      have he := scalar_linear_solution hc.1.le (fun t=>Y t 2) k hk
        (fun t ht=>hd₃ t ht)
      rw [he,hY0]
      exact mul_pos h₀.2.2.2.2.1 (Real.exp_pos _)
    obtain ⟨hxl,hxh,hul,huh,hzl,hzh⟩ := hwall
    have hc' : c∈Icc 0 c := ⟨hc.1.le,le_rfl⟩
    have hx₁ : (1/20:ℝ)<Y c 0 := by
      by_contra! hh
      have he := le_antisymm hh hxl
      have hp := derivative_nonpos_at_lower_wall hc.1 (hd₁ c hc') he
        (fun t ht=>(hprev t ht).1.le)
      rw [he] at hp
      exact (not_le_of_gt (zeroX_lower ⟨hul,huh⟩)) hp
    have hx₂ : Y c 0<11/10 := by
      by_contra! hh
      have he := le_antisymm hxh hh
      have hp := derivative_nonneg_at_upper_wall hc.1 (hd₁ c hc') he
        (fun t ht=>(hprev t ht).2.1.le)
      rw [he] at hp
      exact (not_le_of_gt (zeroX_upper ⟨hul,huh⟩)) hp
    have hu₂ : Y c 1<53/100 := by
      by_contra! hh
      have he := le_antisymm huh hh
      have hp := derivative_nonneg_at_upper_wall hc.1 (hd₂ c hc') he
        (fun t ht=>(hprev t ht).2.2.2.1.le)
      have hcoef := zeroU_coeff ⟨hxl,hxh⟩ ⟨hul,huh⟩
      have hn : zeroU (Y c 0) (Y c 1)<0 := by
        unfold zeroU
        exact mul_neg_of_neg_of_pos (lt_of_le_of_lt hcoef (by norm_num)) hu
      exact (not_le_of_gt hn) hp
    have hz₂ : Y c 2<1 := by
      by_contra! hh
      have he := le_antisymm hzh hh
      have hp := derivative_nonneg_at_upper_wall hc.1 (hd₃ c hc') he
        (fun t ht=>(hprev t ht).2.2.2.2.2.le)
      have hp' : 0<1+4*Y c 0*Y c 1 := by
        nlinarith [mul_nonneg (show 0≤Y c 0 by linarith) hul]
      exact (not_le_of_gt (mul_neg_of_neg_of_pos (neg_neg_of_pos hp') hz)) hp
    exact ⟨hx₁,hx₂,hu,hu₂,hz,hz₂⟩
  exact ⟨Y,hY0,hYs,hregion,fun t ht=>by simpa [clamped_eq (region_closed (hregion t ht))] using hYd t⟩


private theorem coordinate_solution {Y : ℝ→Vec3}
    (h : ∀ t≥0, HasDerivAt Y (field (Y t)) t) (i : Fin 3) (t : ℝ) (ht : 0≤t) :
    HasDerivAt (fun s=>Y s i) (field (Y t) i) t := by
  convert (coord3 i).hasFDerivAt.comp_hasDerivAt t (h t ht) using 1 <;> rfl

private theorem scalar_linear_upper {f k : ℝ→ℝ} {t b : ℝ}
    (ht : 0≤t) (hf0 : 0≤f 0) (hk : Continuous k)
    (hf : ∀ s∈Icc (0:ℝ) t, HasDerivAt f (k s*f s) s)
    (hb : ∀ s∈Icc (0:ℝ) t, k s≤b) :
    f t≤f 0*Real.exp (b*t) := by
  have he := scalar_linear_solution ht f k hk hf
  have hi := intervalIntegral.integral_mono_on ht (hk.intervalIntegrable 0 t)
    (intervalIntegrable_const (μ:=MeasureTheory.volume)) hb
  rw [intervalIntegral.integral_const] at hi
  simp only [sub_zero,smul_eq_mul] at hi
  rw [he]
  apply mul_le_mul_of_nonneg_left _ hf0
  exact Real.exp_le_exp.mpr (by linarith)

private theorem decays {Y : ℝ→Vec3}
    (hs : ContDiff ℝ ∞ Y) (hr : ∀ t≥0,region (Y t))
    (hd : ∀ t≥0,HasDerivAt Y (field (Y t)) t) {t : ℝ} (ht : 0≤t) :
    Y t 1≤Y 0 1*Real.exp (-t/20) ∧ Y t 2≤Y 0 2*Real.exp (-t) := by
  have hcont (i : Fin 3) : Continuous (fun s=>Y s i) := (coord3 i).continuous.comp hs.continuous
  let k (s : ℝ) := -3*Y s 0+2*Y s 0*(1-Y s 0)*Y s 1
  let l (s : ℝ) := -(1+4*Y s 0*Y s 1)
  have hk : Continuous k := by dsimp [k]; fun_prop
  have hl : Continuous l := by dsimp [l]; fun_prop
  constructor
  · have h := scalar_linear_upper (f:=fun s=>Y s 1) (k:=k) (b:=-1/20) ht
      (hr 0 le_rfl).2.2.1.le hk
      (fun s hst=>by simpa [field,zeroU,k] using coordinate_solution hd 1 s hst.1)
      (fun s hst=>by
        obtain ⟨hxl,hxh,hul,huh,_,_⟩ := region_closed (hr s hst.1)
        exact zeroU_coeff ⟨hxl,hxh⟩ ⟨hul,huh⟩)
    convert h using 2
    ring
  · have h := scalar_linear_upper (f:=fun s=>Y s 2) (k:=l) (b:=-1) ht
      (hr 0 le_rfl).2.2.2.2.1.le hl
      (fun s hst=>by simpa [field,zeroZ,l] using coordinate_solution hd 2 s hst.1)
      (fun s hst=>by
        obtain ⟨hx,_,hu,_,_,_⟩ := region_closed (hr s hst.1)
        dsimp [l]
        nlinarith [mul_nonneg (show 0≤Y s 0 by linarith) hu])
    simpa using h

private theorem entry_late {Y : ℝ→Vec3}
    (hs : ContDiff ℝ ∞ Y) (hr : ∀ t≥0,region (Y t))
    (hd : ∀ t≥0,HasDerivAt Y (field (Y t)) t)
    (L ε ζ : ℝ) (hε : 0<ε) (hζ : 0<ζ) :
    ∃ t≥max 0 L, Y t 0<1/5 ∧ Y t 1<min ε (1/10) ∧ Y t 2<ζ := by
  have hf : Tendsto (fun t:ℝ=>Real.exp (-t/20)) atTop (𝓝 0) :=
    by
      have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<20)))
      simpa only [Function.comp_def,neg_div] using h
  have hg : Tendsto (fun t:ℝ=>Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have he₁ : ∀ᶠ t:ℝ in atTop, Y 0 1*Real.exp (-t/20)<min ε (1/10) := by
    have hF : Tendsto (fun t:ℝ=>Y 0 1*Real.exp (-t/20)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hf
    exact hF.eventually (Iio_mem_nhds (lt_min hε (by norm_num)))
  have he₂ : ∀ᶠ t:ℝ in atTop, Y 0 2*Real.exp (-t)<ζ := by
    have hG : Tendsto (fun t:ℝ=>Y 0 2*Real.exp (-t)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hg
    exact hG.eventually (Iio_mem_nhds hζ)
  obtain ⟨a,ha⟩ := eventually_atTop.1 (he₁.and he₂)
  let b := max a (max 0 L)
  have hb0 : 0≤b := le_trans (le_max_left _ _) (le_max_right _ _)
  have hdec (t : ℝ) (ht : b≤t) : Y t 1<min ε (1/10) ∧ Y t 2<ζ := by
    have hh := ha t (le_trans (le_max_left _ _) ht)
    have h := decays hs hr hd (hb0.trans ht)
    exact ⟨h.1.trans_lt hh.1,h.2.trans_lt hh.2⟩
  by_contra! H
  have hxlarge (s : ℝ) (hst : b≤s) : (1/5:ℝ)≤Y s 0 := by
    have hn := H s ((le_max_right a _).trans hst)
    exact le_of_not_gt (fun hh=>hn hh (hdec s hst).1 (hdec s hst).2)
  let F : ℝ→ℝ := fun s=>Y s 0+(2/5)*s
  have hF (s : ℝ) (hst : s∈Icc b (b+4)) :
      HasDerivAt F (zeroX (Y s 0) (Y s 1)+2/5) s := by
    have h := coordinate_solution hd 0 s (hb0.trans hst.1)
    have h' : HasDerivAt (fun s=>Y s 0) (zeroX (Y s 0) (Y s 1)) s := by simpa [field] using h
    convert h'.add ((hasDerivAt_id s).const_mul (2/5:ℝ)) using 1 <;> simp [F]
  have hnonpos (s : ℝ) (hst : s∈Icc b (b+4)) : zeroX (Y s 0) (Y s 1)+2/5≤0 := by
    have h := region_closed (hr s (hb0.trans hst.1))
    have he := (hdec s hst.1).1
    have hn := zeroX_small_u ⟨hxlarge s hst.1,h.2.1⟩
      ⟨h.2.2.1,(he.le.trans (min_le_right _ _))⟩
    linarith
  have hmono : AntitoneOn F (Icc b (b+4)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s hst=>(hF s hst).continuousAt.continuousWithinAt)
    intro s hst
    have hst' : s∈Icc b (b+4) := interior_subset hst
    rw [(hF s hst').deriv]
    exact hnonpos s hst'
  have hn := hmono (left_mem_Icc.2 (by linarith : b≤b+4))
    (right_mem_Icc.2 (by linarith : b≤b+4)) (by linarith : b≤b+4)
  have hA := (hr b hb0).2.1
  have hB := (hr (b+4) (by linarith)).1
  dsimp [F] at hn
  linarith

end ScalarZeroPhase


private def minRad : ℝ := 1/1000000

namespace StableSweep

private def uMax : ℝ := 50/31
private def A (u : ℝ) : ℝ := 1-u/2
private def B (u : ℝ) : ℝ := (3-2*u)/4
private def δ : ℝ := 1/1000000000000
private def wall (u : ℝ) : ℝ :=
  (-B u+Real.sqrt ((B u)^2+4*A u*minRad))/(2*A u)

private def rad (u h p x : ℝ) : ℝ := A u*x^2+B u*x/p+h/(4*p)
private def baseRad (u x : ℝ) : ℝ := A u*x^2+B u*x
private def speed (u h p x : ℝ) : ℝ :=
  p*u*x^3+3*x^2/2+x*(3-2*u)/(2*p)-3*p*x/2+h/(2*p)-h*x/2
    -4*Real.sqrt (rad u h p x)+1/2
private def baseSpeed (u x : ℝ) : ℝ :=
  u*x^3+3*x^2/2-u*x-4*Real.sqrt (baseRad u x)+1/2
private def coefQ (u h p x : ℝ) : ℝ := -(3/2+u)*x-p*(u*x^2+1/2)-h/2
private def speedP (u h p x Q : ℝ) : ℝ :=
  (1-p^2)/2+Q^2/2*(x^2-rad u h p x-u*x^2)

private theorem A_bounds {u : ℝ} (hu : u∈Icc 0 uMax) : (6/31:ℝ)≤A u ∧ A u≤1 := by
  unfold A
  have h := hu.2
  unfold uMax at h
  exact ⟨by linarith,by linarith [hu.1]⟩

private theorem B_bounds {u : ℝ} (hu : u∈Icc 0 uMax) : |B u|≤3/4 := by
  rw [abs_le]
  unfold B
  have h:=hu.2
  unfold uMax at h
  exact ⟨by linarith,by linarith [hu.1]⟩

private theorem wall_spec {u : ℝ} (hu : u∈Icc 0 uMax) :
    0<wall u ∧ wall u<3/10 ∧ baseRad u (wall u)=minRad ∧
    0<2*A u*wall u+B u := by
  let D := (B u)^2+4*A u*minRad
  have hA := lt_of_lt_of_le (by norm_num : (0:ℝ)<6/31) (A_bounds hu).1
  have hr0 : 0<minRad := by norm_num [minRad]
  have hD : 0<D := by dsimp [D]; positivity
  have hs := Real.sqrt_pos.2 hD
  have hsq := Real.sq_sqrt hD.le
  have hsB : B u<Real.sqrt D := by
    by_contra! H
    have hp : 0<4*A u*minRad := by positivity
    have hm := mul_nonneg (sub_nonneg.mpr H) (show 0≤B u+Real.sqrt D by linarith)
    dsimp [D] at hsq
    nlinarith
  have hL0 : 0<wall u := by
    change 0<(-B u+Real.sqrt D)/(2*A u)
    exact div_pos (by linarith) (by positivity)
  have hW : 2*A u*wall u+B u=Real.sqrt D := by
    change 2*A u*((-B u+Real.sqrt D)/(2*A u))+B u=Real.sqrt D
    field_simp [hA.ne']
    ring
  have hR : baseRad u (wall u)=minRad := by
    have h := congrArg (fun v:ℝ=>v^2) hW
    apply mul_left_cancel₀ (show 4*A u≠0 by positivity)
    dsimp [D] at hsq
    unfold baseRad
    dsimp at h
    nlinarith only [h,hsq]
  have htest : minRad<baseRad u (3/10) := by
    have hu' := hu.2
    unfold uMax at hu'
    unfold baseRad A B minRad
    nlinarith
  have hWpos : 0<A u*wall u+B u := by
    have he : wall u*(A u*wall u+B u)=minRad := by
      unfold baseRad at hR
      nlinarith only [hR]
    exact pos_of_mul_pos_right (by rw [he]; exact hr0) hL0.le
  have hWlt : wall u<3/10 := by
    by_contra! h
    have hp : 0≤(wall u-3/10)*(A u*(wall u+3/10)+B u) :=
      mul_nonneg (sub_nonneg.mpr h) (by nlinarith [hWpos,mul_pos hA (by norm_num : (0:ℝ)<3/10)])
    unfold baseRad at hR htest
    nlinarith only [hp,hR,htest]
  exact ⟨hL0,hWlt,hR,by rw [hW]; exact hs⟩

private theorem baseRad_lower {u x : ℝ} (hu : u∈Icc 0 uMax) (hx : wall u≤x) :
    minRad≤baseRad u x := by
  obtain ⟨_,_,hr,hp⟩ := wall_spec hu
  have hA := lt_of_lt_of_le (by norm_num : (0:ℝ)<6/31) (A_bounds hu).1
  have hh := mul_nonneg (sub_nonneg.mpr hx)
    (show 0≤A u*(x+wall u)+B u by
      nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hx),hp])
  unfold baseRad at hr ⊢
  nlinarith only [hh,hr]

private theorem baseSpeed_lower {u : ℝ} (hu : u∈Icc 0 uMax) :
    (1/100:ℝ)<baseSpeed u (wall u) := by
  obtain ⟨hw0,hw1,hr,_⟩ := wall_spec hu
  have hu' := hu.2
  unfold uMax at hu'
  have hprod := mul_le_mul_of_nonneg_left hw1.le hu.1
  have hbound : u*wall u≤15/31 := by nlinarith [hprod]
  have hs : Real.sqrt minRad=1/1000 := by
    unfold minRad
    rw [show (1/1000000:ℝ)=(1/1000:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  unfold baseSpeed
  rw [hr,hs]
  nlinarith [mul_nonneg hu.1 (pow_nonneg hw0.le 3),sq_nonneg (wall u)]

private theorem baseSpeed_upper {u : ℝ} (hu : u∈Icc 0 uMax) :
    baseSpeed u (1/2)< -1/10 := by
  let z:=baseRad u (1/2)
  have he : z=5/8-3*u/8 := by unfold z baseRad A B; ring
  have hu' := hu.2
  unfold uMax at hu'
  have hz : (1/50:ℝ)≤z ∧ z≤5/8 := by rw [he]; constructor <;> linarith [hu.1]
  let s:=Real.sqrt z
  have hs : (7/50:ℝ)≤s ∧ s≤4/5 :=
    ⟨(Real.le_sqrt (by norm_num) (by linarith [hz.1])).2 (by linarith [hz.1]),
     (Real.sqrt_le_iff).2 ⟨by norm_num,by linarith [hz.2]⟩⟩
  have hsq : s^2=z := Real.sq_sqrt (by linarith [hz.1])
  have hprod := mul_nonneg (sub_nonneg.mpr hs.2) (show 0≤s by linarith [hs.1])
  have hF : baseSpeed u (1/2)=z+1/4-4*s := by
    unfold baseSpeed
    change u*(1/2)^3+3*(1/2)^2/2-u*(1/2)-4*s+1/2=z+1/4-4*s
    rw [he]; ring
  rw [hF,←hsq]
  nlinarith [hs.1]

private theorem rad_perturb_of_bound {u h p x ε : ℝ} (hu : u∈Icc 0 uMax)
    (hε : ε≤δ) (hP : |p-1|≤ε) (hH : |h|≤ε) (hx : x∈Icc (wall u) (1/2)) :
    |rad u h p x-baseRad u x|≤2*ε := by
  have hδ : 0≤ε := (abs_nonneg (p-1)).trans hP
  have hδ' : ε<1/2 := hε.trans_lt (by norm_num [δ])
  have hP' := abs_le.mp hP
  have hp : 1/2<p := by linarith
  have him : |1/p-1|≤2*ε := by
    rw [show 1/p-1=-(p-1)/p by field_simp [hp.ne']; ring,abs_div,abs_neg,abs_of_pos hp]
    exact (div_le_iff₀ hp).2 (le_trans hP (by nlinarith [mul_nonneg hδ (show 0≤2*p-1 by linarith)]))
  have hx0 : 0≤x := (wall_spec hu).1.le.trans hx.1
  have hB := B_bounds hu
  have h₁ : |B u*x*(1/p-1)|≤(3/4)*(1/2)*(2*ε) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hx0]
    exact mul_le_mul
      (mul_le_mul hB hx.2 hx0 (by norm_num))
      him (abs_nonneg _) (by positivity)
  have h₂ : |h/(4*p)|≤ε/2 := by
    rw [abs_div,abs_of_pos (show 0<4*p by positivity)]
    apply (div_le_iff₀ (show 0<4*p by positivity)).2
    nlinarith [hH,mul_nonneg hδ (show 0≤2*p-1 by linarith)]
  have he : rad u h p x-baseRad u x=B u*x*(1/p-1)+h/(4*p) := by
    unfold rad baseRad
    field_simp [hp.ne']
    ring
  rw [he]
  exact (abs_add_le ..).trans (by linarith)

private theorem rad_perturb {u h p x : ℝ} (hu : u∈Icc 0 uMax)
    (hP : |p-1|≤δ) (hH : |h|≤δ) (hx : x∈Icc (wall u) (1/2)) :
    |rad u h p x-baseRad u x|≤2*δ := rad_perturb_of_bound hu le_rfl hP hH hx

private theorem rad_pos_in_region {u h p x : ℝ} (hu : u∈Icc 0 uMax)
    (hP : |p-1|≤δ) (hH : |h|≤δ) (hx : x∈Icc (wall u) (1/2)) :
    minRad/2≤rad u h p x := by
  have h := (abs_le.mp (rad_perturb hu hP hH hx)).1
  have hr := baseRad_lower hu hx.1
  unfold minRad δ at *
  linarith



private theorem sqrt_perturb_of_bound {u h p x ε : ℝ} (hu : u∈Icc 0 uMax)
    (hε : ε≤δ) (hP : |p-1|≤ε) (hH : |h|≤ε) (hx : x∈Icc (wall u) (1/2)) :
    |Real.sqrt (rad u h p x)-Real.sqrt (baseRad u x)|≤2000*ε := by
  let a := Real.sqrt (rad u h p x)
  let b := Real.sqrt (baseRad u x)
  have ha : 0≤a := Real.sqrt_nonneg _
  have hb : (1/1000:ℝ)≤b := by
    apply (Real.le_sqrt (by norm_num)
      ((show (0:ℝ)<minRad by norm_num [minRad]).le.trans (baseRad_lower hu hx.1))).2
    have hh := baseRad_lower hu hx.1
    unfold minRad at hh
    linarith
  have hasq : a^2=rad u h p x := Real.sq_sqrt
    ((show (0:ℝ)<minRad/2 by norm_num [minRad]).le.trans (rad_pos_in_region hu (hP.trans hε) (hH.trans hε) hx))
  have hbsq : b^2=baseRad u x := Real.sq_sqrt
    ((show (0:ℝ)<minRad by norm_num [minRad]).le.trans (baseRad_lower hu hx.1))
  have hm : |a-b|*(a+b)≤2*ε := by
    rw [←abs_of_nonneg (show 0≤a+b by linarith),←abs_mul,show (a-b)*(a+b)=a^2-b^2 by ring,hasq,hbsq]
    exact rad_perturb_of_bound hu hε hP hH hx
  change |a-b|≤2000*ε
  have hf := mul_le_mul_of_nonneg_left (show (1/1000:ℝ)≤a+b by linarith) (abs_nonneg (a-b))
  linarith

private theorem speed_perturb_of_bound {u h p x ε : ℝ} (hu : u∈Icc 0 uMax)
    (hε : ε≤δ) (hP : |p-1|≤ε) (hH : |h|≤ε) (hx : x∈Icc (wall u) (1/2)) :
    |speed u h p x-baseSpeed u x|≤10000*ε := by
  have hδ : 0≤ε := (abs_nonneg (p-1)).trans hP
  have hδ' : ε<1/2 := hε.trans_lt (by norm_num [δ])
  have hp : 1/2<p := by linarith [(abs_le.mp hP).1]
  have hInv : |1/p-1|≤2*ε := by
    rw [show 1/p-1=-(p-1)/p by field_simp [hp.ne']; ring,abs_div,abs_neg,abs_of_pos hp]
    exact (div_le_iff₀ hp).2 (le_trans hP (by nlinarith [mul_nonneg hδ (show 0≤2*p-1 by linarith)]))
  have hU := hu.2
  unfold uMax at hU
  have hx0 : 0≤x := (wall_spec hu).1.le.trans hx.1
  have huu : |u|≤2 := by rw [abs_of_nonneg hu.1]; linarith
  have hxx : |x|≤1/2 := by rwa [abs_of_nonneg hx0]
  have hxx3 : |x^3|≤1/8 := by
    rw [abs_pow,show (1/8:ℝ)=(1/2)^3 by norm_num]
    exact pow_le_pow_left₀ (abs_nonneg x) hxx 3
  have hB := B_bounds hu
  have h4 : |3-2*u|≤3 := by
    have h := hB
    unfold B at h
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)] at h
    linarith
  have H₁ : |(p-1)*u*x^3|≤ε/4 := by
    rw [abs_mul,abs_mul]
    nlinarith only [mul_le_mul (mul_le_mul hP huu (abs_nonneg u) hδ)
      hxx3 (abs_nonneg _) (by positivity : 0≤ε*2)]
  have H₂ : |x*(3-2*u)/2*(1/p-1)|≤(3/2)*ε := by
    rw [abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh : |x|*|3-2*u|/2≤3/4 := by
      have h := mul_le_mul hxx h4 (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2)
      linarith
    nlinarith only [mul_le_mul hh hInv (abs_nonneg _) (by norm_num : (0:ℝ)≤3/4)]
  have H₃ : |3*(p-1)*x/2|≤(3/4)*ε := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<3)]
    nlinarith only [mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ)≤3))
      hxx (abs_nonneg x) (by positivity : 0≤3*ε)]
  have H₄ : |h/(2*p)|≤ε := by
    rw [abs_div,abs_of_pos (show 0<2*p by positivity)]
    exact (div_le_iff₀ (show 0<2*p by positivity)).2 (hH.trans (by nlinarith [mul_nonneg hδ (show 0≤2*p-1 by linarith)]))
  have H₅ : |h*x/2|≤ε/4 := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [mul_le_mul hH hxx (abs_nonneg _) hδ]
  have H₆ : |4*(Real.sqrt (rad u h p x)-Real.sqrt (baseRad u x))|≤8000*ε := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
    nlinarith only [mul_le_mul_of_nonneg_left (sqrt_perturb_of_bound hu hε hP hH hx) (by norm_num : (0:ℝ)≤4)]
  have he : speed u h p x-baseSpeed u x=(p-1)*u*x^3+x*(3-2*u)/2*(1/p-1)
      -3*(p-1)*x/2+h/(2*p)-h*x/2-4*(Real.sqrt (rad u h p x)-Real.sqrt (baseRad u x)) := by
    unfold speed baseSpeed
    field_simp [hp.ne']
    ring
  rw [he]
  have H := abs_sub_le ((p-1)*u*x^3+x*(3-2*u)/2*(1/p-1)
      -3*(p-1)*x/2+h/(2*p)-h*x/2) (4*(Real.sqrt (rad u h p x)-Real.sqrt (baseRad u x)))
  have H' := abs_sub_le ((p-1)*u*x^3+x*(3-2*u)/2*(1/p-1)
      -3*(p-1)*x/2+h/(2*p)) (h*x/2)
  have H'' := abs_add_le ((p-1)*u*x^3+x*(3-2*u)/2*(1/p-1)
      -3*(p-1)*x/2) (h/(2*p))
  have H''' := abs_sub_le ((p-1)*u*x^3+x*(3-2*u)/2*(1/p-1)) (3*(p-1)*x/2)
  have H'''' := abs_add_le ((p-1)*u*x^3) (x*(3-2*u)/2*(1/p-1))
  linarith only [H,H',H'',H''',H'''',H₁,H₂,H₃,H₄,H₅,H₆,hδ]

private theorem speed_perturb {u h p x : ℝ} (hu : u∈Icc 0 uMax)
    (hP : |p-1|≤δ) (hH : |h|≤δ) (hx : x∈Icc (wall u) (1/2)) :
    |speed u h p x-baseSpeed u x|≤10000*δ := speed_perturb_of_bound hu le_rfl hP hH hx

private theorem coefQ_neg {u h p x : ℝ} (hu : u∈Icc 0 uMax)
    (hP : |p-1|≤δ) (hH : |h|≤δ) (hx : x∈Icc (wall u) (1/2)) :
    coefQ u h p x≤ -2/5 := by
  have hP' := (abs_le.mp hP).1
  have hH' := (abs_le.mp hH).1
  have hδ : δ<1/100 := by norm_num [δ]
  have hp : 0≤p := by linarith
  have hx0 : 0≤x := (wall_spec hu).1.le.trans hx.1
  unfold coefQ
  nlinarith [mul_nonneg (show 0≤3/2+u by linarith [hu.1]) hx0,
    mul_nonneg (mul_nonneg hp hu.1) (sq_nonneg x)]



private theorem wall_smoothAt {u : ℝ} (hu : A u>0) : ContDiffAt ℝ ∞ wall u := by
  have hA : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have hB : ContDiff ℝ ∞ B := by unfold B; fun_prop
  have hD : ContDiff ℝ ∞ (fun a=>B a^2+4*A a*minRad) := by fun_prop
  have hp : 0<B u^2+4*A u*minRad := by
    have hm : 0<minRad := by norm_num [minRad]
    positivity
  have hs := hD.contDiffAt.sqrt hp.ne'
  unfold wall
  exact (hB.contDiffAt.neg.add hs).div (contDiffAt_const.mul hA.contDiffAt) (by positivity)

private theorem wall_identity {u : ℝ} (hu : A u>0) :
    baseRad u (wall u)=minRad ∧ 2*A u*wall u+B u=Real.sqrt ((B u)^2+4*A u*minRad) := by
  have hδ : 0<minRad := by norm_num [minRad]
  have he : 2*A u*wall u+B u=Real.sqrt ((B u)^2+4*A u*minRad) := by
    unfold wall
    field_simp [hu.ne']
    ring
  have hs := Real.sq_sqrt (show 0≤(B u)^2+4*A u*minRad by positivity)
  have h := congrArg (fun t:ℝ=>t^2) he
  constructor
  · apply mul_left_cancel₀ (show 4*A u≠0 by positivity)
    unfold baseRad
    dsimp at h
    nlinarith only [h,hs]
  · exact he

private theorem wall_derivative {u : ℝ} (hu : u∈Icc 0 uMax) :
    HasDerivAt wall ((wall u^2+wall u)/(2*(2*A u*wall u+B u))) u := by
  have hA0 := lt_of_lt_of_le (by norm_num : (0:ℝ)<6/31) (A_bounds hu).1
  have hA : HasDerivAt A (-1/2) u := by
    unfold A
    convert (hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id u).div_const 2) using 1 <;> first | rfl | ring
  have hB : HasDerivAt B (-1/2) u := by
    unfold B
    convert ((hasDerivAt_const u (3:ℝ)).sub ((hasDerivAt_id u).const_mul 2)).div_const 4 using 1 <;> first | rfl | ring
  have hW := ((wall_smoothAt hA0).differentiableAt (by simp)).hasDerivAt
  have hX := (hA.mul (hW.pow 2)).add (hB.mul hW)
  have hEq : (fun v=>A v*wall v^2+B v*wall v)=ᶠ[𝓝 u] (fun _=>minRad) := by
    have hc : Continuous A := by unfold A; fun_prop
    filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hA0)] with v hv
    exact (wall_identity hv).1
  have hZ := (hX.congr_of_eventuallyEq hEq.symm).deriv
  rw [deriv_const] at hZ
  have hp := (wall_spec hu).2.2.2
  have hdst : deriv wall u=(wall u^2+wall u)/(2*(2*A u*wall u+B u)) := by
    apply (eq_div_iff (show 2*(2*A u*wall u+B u)≠0 by positivity)).2
    nlinarith only [hZ]
  rw [←hdst]
  exact hW

private theorem wall_derivative_bounded {u : ℝ} (hu : u∈Icc 0 uMax) :
    |deriv wall u|≤1000 := by
  obtain ⟨hL0,hL1,_,hL⟩ := wall_spec hu
  rw [(wall_derivative hu).deriv]
  have hp : 0<2*(2*A u*wall u+B u) := by positivity
  have hL2 : (2*A u*wall u+B u)^2=B u^2+4*A u*minRad := by
    rw [(wall_identity (lt_of_lt_of_le (by norm_num : (0:ℝ)<6/31) (A_bounds hu).1)).2,
      Real.sq_sqrt (by have hδ : 0<minRad := by norm_num [minRad]; have hA := (A_bounds hu).1; positivity)]
  have hd : (1/2000:ℝ)≤2*A u*wall u+B u := by
    by_contra! h
    have hp' := mul_pos (sub_pos.mpr h) (show 0<1/2000+(2*A u*wall u+B u) by linarith)
    have hA := (A_bounds hu).1
    unfold minRad at hL2
    nlinarith [sq_nonneg (B u)]
  rw [abs_div,abs_of_pos hp,abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hp).2
  have hs := mul_nonneg (sub_nonneg.mpr hL1.le) (show 0≤3/10+wall u by linarith)
  nlinarith

private theorem speedP_walls {u h p x Q : ℝ} (hu : u∈Icc 0 uMax)
    (hP : |p-1|≤δ) (hH : |h|≤δ) (hx : x∈Icc (wall u) (1/2)) (hQ : |Q|≤δ) :
    (p=1-δ→0<speedP u h p x Q) ∧ (p=1+δ→speedP u h p x Q<0) := by
  have hδ : 0<δ := by norm_num [δ]
  have hδ' : δ<1/100 := by norm_num [δ]
  have hx0 := (wall_spec hu).1.le.trans hx.1
  have hx2 : x^2≤1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤x+1/2 by linarith)]
  have hu' : u≤2 := by have h:=hu.2; unfold uMax at h; linarith
  have hR : 0≤rad u h p x := by
    exact (by norm_num [minRad] : (0:ℝ)≤minRad/2).trans (rad_pos_in_region hu hP hH hx)
  have hR' : rad u h p x≤1 := by
    have hbase : baseRad u x≤5/8 := by
      unfold baseRad
      have ha := mul_le_mul_of_nonneg_right (A_bounds hu).2 (sq_nonneg x)
      have hb := mul_le_mul_of_nonneg_right ((abs_le.mp (B_bounds hu)).2) hx0
      nlinarith
    have hb := (abs_le.mp (rad_perturb hu hP hH hx)).2
    linarith
  have hCoeff : |x^2-rad u h p x-u*x^2|≤2 := by
    rw [abs_le]
    have hux := mul_le_mul_of_nonneg_right hu' (sq_nonneg x)
    have huu := mul_nonneg hu.1 (sq_nonneg x)
    constructor <;> nlinarith
  have hQ2 : Q^2≤δ^2 := by
    rw [←sq_abs Q]
    exact pow_le_pow_left₀ (abs_nonneg Q) hQ 2
  have hf : |Q^2/2*(x^2-rad u h p x-u*x^2)|≤δ^2 := by
    rw [abs_mul,abs_of_nonneg (by positivity)]
    nlinarith only [mul_le_mul (show Q^2/2≤δ^2/2 by linarith) hCoeff (abs_nonneg _) (by positivity : 0≤δ^2/2)]
  have hF := abs_le.mp hf
  unfold speedP
  constructor <;> intro he <;> rw [he] <;>
    nlinarith [hF.1,hF.2,mul_pos hδ (show 0<1-3*δ/2 by linarith)]


private def safeWall (u : ℝ) : ℝ :=
  let a := regularize (1/20) (A u)
  (-B u+Real.sqrt ((B u)^2+4*a*minRad))/(2*a)

private theorem safeWall_smooth : ContDiff ℝ ∞ safeWall := by
  let a := fun u=>regularize (1/20) (A u)
  have ha : ContDiff ℝ ∞ a := (regularize_smooth _).comp (by unfold A; fun_prop)
  have hb : ContDiff ℝ ∞ B := by unfold B; fun_prop
  have ha0 (u : ℝ) : 0<a u := lt_of_lt_of_le (by norm_num) (regularize_ge (by norm_num) _)
  have he : ContDiff ℝ ∞ (fun u=>(B u)^2+4*a u*minRad) := by fun_prop
  have hδ : 0<minRad := by norm_num [minRad]
  exact (hb.neg.add (he.sqrt (fun u=> (show 0<(B u)^2+4*a u*minRad by have h:=ha0 u; positivity).ne'))).div
    (contDiff_const.mul ha) (fun u=> (show 0<2*a u by have h:=ha0 u; positivity).ne')

private theorem safeWall_eq {u : ℝ} (hu : 1/10≤A u) : safeWall u=wall u := by
  unfold safeWall wall
  rw [regularize_eq (by norm_num) (by linarith)]

private theorem safeWall_derivative {u : ℝ} (hu : u∈Icc 0 uMax) :
    HasDerivAt safeWall ((wall u^2+wall u)/(2*(2*A u*wall u+B u))) u := by
  have hc : Continuous A := by unfold A; fun_prop
  have he : safeWall=ᶠ[𝓝 u] wall := by
    filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds
      (lt_of_lt_of_le (by norm_num : (1/10:ℝ)<6/31) (A_bounds hu).1))] with v hv
    exact safeWall_eq hv.le
  exact (wall_derivative hu).congr_of_eventuallyEq he

private def regP (p : ℝ) : ℝ := regularize (1/4) p
private def regRad (u h p x : ℝ) : ℝ :=
  regularize (minRad/4) (rad u h (regP p) x)
private def coreField (u h p x Q : ℝ) : Vec3 :=
  mkVec3 (speedP u h p x Q) (speed u h p x) (Q*coefQ u h p x)
private def clampedField (u h : ℝ→ℝ) (t : ℝ) (Y : Vec3) : Vec3 :=
  let p := Y 0
  let x := Y 1
  let Q := Y 2
  let u0 := u t
  let h0 := h t
  let pp := regP p
  let rr := regRad u0 h0 p x
  BounceInterval.cut Y • mkVec3
    ((1-p^2)/2+Q^2/2*(x^2-rr-u0*x^2))
    (p*u0*x^3+3*x^2/2+x*(3-2*u0)/(2*pp)-3*p*x/2+h0/(2*pp)-h0*x/2-4*Real.sqrt rr+1/2)
    (Q*coefQ u0 h0 p x)

private theorem smooth_clampedField {u h : ℝ→ℝ}
    (hu : ContDiff ℝ ∞ u) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (Function.uncurry (clampedField u h)) := by
  let U : ℝ×Vec3→ℝ := u ∘ Prod.fst
  let H : ℝ×Vec3→ℝ := h ∘ Prod.fst
  let p : ℝ×Vec3→ℝ := fun z=>z.2 0
  let x : ℝ×Vec3→ℝ := fun z=>z.2 1
  let Q : ℝ×Vec3→ℝ := fun z=>z.2 2
  let P := fun z=>regP (p z)
  let R := fun z=>regRad (U z) (H z) (p z) (x z)
  have hU : ContDiff ℝ ∞ U := hu.comp contDiff_fst
  have hH : ContDiff ℝ ∞ H := hh.comp contDiff_fst
  have hp : ContDiff ℝ ∞ p := (coord3 0).contDiff.comp contDiff_snd
  have hx : ContDiff ℝ ∞ x := (coord3 1).contDiff.comp contDiff_snd
  have hQ : ContDiff ℝ ∞ Q := (coord3 2).contDiff.comp contDiff_snd
  have hP : ContDiff ℝ ∞ P := (regularize_smooth _).comp hp
  have hP0 (z : ℝ×Vec3) : 0<P z := lt_of_lt_of_le (by norm_num) (regularize_ge (by norm_num) _)
  have ha : ContDiff ℝ ∞ (fun z=>A (U z)) := by unfold A; fun_prop
  have hb : ContDiff ℝ ∞ (fun z=>B (U z)) := by unfold B; fun_prop
  have hrr : ContDiff ℝ ∞ (fun z=>rad (U z) (H z) (P z) (x z)) := by
    unfold rad
    exact ((ha.mul (hx.pow 2)).add ((hb.mul hx).div hP (fun z=>(hP0 z).ne'))).add
      (hH.div (contDiff_const.mul hP) (fun z=> (show 0<4*P z by have hp:=hP0 z; positivity).ne'))
  have hR : ContDiff ℝ ∞ R := (regularize_smooth _).comp hrr
  have hδ : 0<minRad/4 := by norm_num [minRad]
  have hR0 (z : ℝ×Vec3) : 0<R z := hδ.trans_le (regularize_ge hδ _)
  have hs : ContDiff ℝ ∞ (fun z=>Real.sqrt (R z)) := hR.sqrt (fun z=>(hR0 z).ne')
  have hpInv : ContDiff ℝ ∞ (fun z=>1/P z) := contDiff_const.div hP (fun z=>(hP0 z).ne')
  have h1 : ContDiff ℝ ∞ (fun z=>(1-p z^2)/2+Q z^2/2*(x z^2-R z-U z*x z^2)) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun z=>p z*U z*x z^3+3*x z^2/2+x z*(3-2*U z)/(2*P z)
      -3*p z*x z/2+H z/(2*P z)-H z*x z/2-4*Real.sqrt (R z)+1/2) := by
    have he : (fun z=>p z*U z*x z^3+3*x z^2/2+x z*(3-2*U z)/(2*P z)
      -3*p z*x z/2+H z/(2*P z)-H z*x z/2-4*Real.sqrt (R z)+1/2)=
      (fun z=>p z*U z*x z^3+3*x z^2/2+x z*(3-2*U z)/2*(1/P z)
      -3*p z*x z/2+H z/2*(1/P z)-H z*x z/2-4*Real.sqrt (R z)+1/2) := by
      funext z
      field_simp [(hP0 z).ne']
      ring
    rw [he]
    fun_prop
  have h3 : ContDiff ℝ ∞ (fun z=>Q z*coefQ (U z) (H z) (p z) (x z)) := by unfold coefQ; fun_prop
  exact (BounceInterval.cut_smooth.comp contDiff_snd).smul (contDiff_mkVec3 h1 h2 h3)

private def closedRegion (u : ℝ) (Y : Vec3) : Prop :=
  |Y 0-1|≤δ ∧ Y 1∈Icc (safeWall u) (1/2) ∧ Y 2∈Icc 0 δ
private def region (u : ℝ) (Y : Vec3) : Prop :=
  Y 0∈Ioo (1-δ) (1+δ) ∧ Y 1∈Ioo (safeWall u) (1/2) ∧ Y 2∈Ioo 0 δ

private theorem region_closed {u : ℝ} {Y : Vec3} (h : region u Y) : closedRegion u Y :=
  ⟨abs_le.mpr ⟨by linarith [h.1.1],by linarith [h.1.2]⟩,
    Ioo_subset_Icc_self h.2.1,Ioo_subset_Icc_self h.2.2⟩

private theorem clampedField_eq {u h : ℝ→ℝ} {t : ℝ} {Y : Vec3}
    (hu : u t∈Icc 0 uMax) (hh : |h t|≤δ) (hY : closedRegion (u t) Y) :
    clampedField u h t Y=coreField (u t) (h t) (Y 0) (Y 1) (Y 2) := by
  have he := safeWall_eq ((by norm_num : (1/10:ℝ)≤6/31).trans (A_bounds hu).1)
  have hx : Y 1∈Icc (wall (u t)) (1/2) := by simpa only [he] using hY.2.1
  have hp' := abs_le.mp hY.1
  have hδ : δ<1/2 := by norm_num [δ]
  have hp : 1/2<Y 0 := by linarith
  have hnorm : ‖Y‖^2≤15 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
    have hx0 := (wall_spec hu).1.le.trans hx.1
    have hp2 : Y 0≤3/2 := by linarith
    have hz2 : Y 2≤1/2 := hY.2.2.2.trans hδ.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hp2) (show 0≤Y 0+3/2 by linarith),
      mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤Y 1+1/2 by linarith),
      mul_nonneg (sub_nonneg.mpr hz2) (show 0≤Y 2+1/2 by linarith [hY.2.2.1])]
  have hpEq : regP (Y 0)=Y 0 := regularize_eq (by norm_num) (by linarith)
  have hrEq : regRad (u t) (h t) (Y 0) (Y 1)=rad (u t) (h t) (Y 0) (Y 1) := by
    unfold regRad
    rw [hpEq]
    exact regularize_eq (by norm_num [minRad])
      (by linarith [rad_pos_in_region hu hY.1 hh hx])
  unfold clampedField coreField speedP speed
  rw [BounceInterval.cut_eq_one hnorm,one_smul,hpEq,hrEq]

private theorem exists_stable_solution {u h : ℝ→ℝ} (huS : ContDiff ℝ ∞ u) (hhS : ContDiff ℝ ∞ h)
    (hu : ∀ t≥0,u t∈Icc 0 uMax) (hh : ∀ t≥0,|h t|≤δ)
    (hud : ∀ t≥0,HasDerivAt u (u t*h t) t) (Y₀ : Vec3) (h₀ : region (u 0) Y₀) :
    ∃ Y : ℝ→Vec3, Y 0=Y₀ ∧ ContDiff ℝ ∞ Y ∧
      (∀ t≥0,region (u t) (Y t)) ∧
      (∀ t≥0,HasDerivAt Y (coreField (u t) (h t) (Y t 0) (Y t 1) (Y t 2)) t) := by
  obtain ⟨Y,hY0,hYs,hYd⟩ := exists_smooth_boundedSupport_solution
    (clampedField u h) (smooth_clampedField huS hhS)
    4 (by norm_num) (fun t y hy=>by simp [clampedField,BounceInterval.cut_eq_zero hy]) Y₀
  have hcont (i : Fin 3) : Continuous (fun t=>Y t i) := (coord3 i).continuous.comp hYs.continuous
  have hcL : Continuous (fun t=>safeWall (u t)) := safeWall_smooth.continuous.comp huS.continuous
  have hopen : IsOpen {t:ℝ | region (u t) (Y t)} :=
    ((isOpen_lt continuous_const (hcont 0)).inter (isOpen_lt (hcont 0) continuous_const)).inter
    (((isOpen_lt hcL (hcont 1)).inter (isOpen_lt (hcont 1) continuous_const)).inter
      ((isOpen_lt continuous_const (hcont 2)).inter (isOpen_lt (hcont 2) continuous_const)))
  have hclosed : IsClosed {t:ℝ | closedRegion (u t) (Y t)} :=
    (isClosed_le ((hcont 0).sub continuous_const).abs continuous_const).inter
    (((isClosed_le hcL (hcont 1)).inter (isClosed_le (hcont 1) continuous_const)).inter
      ((isClosed_le continuous_const (hcont 2)).inter (isClosed_le (hcont 2) continuous_const)))
  have hcoord (i : Fin 3) (t : ℝ) (ht : 0≤t) (hY : closedRegion (u t) (Y t)) :
      HasDerivAt (fun s=>Y s i) (coreField (u t) (h t) (Y t 0) (Y t 1) (Y t 2) i) t := by
    have hd := hYd t
    rw [clampedField_eq (hu t ht) (hh t ht) hY] at hd
    convert (coord3 i).hasFDerivAt.comp_hasDerivAt t hd using 1 <;> rfl
  have hregion (b : ℝ) (hb : 0≤b) : region (u b) (Y b) := by
    apply BounceInterval.no_first_exit hopen (by rwa [hY0]) _ b ⟨hb,le_rfl⟩
    intro c hc hprev
    have hsub : Ico 0 c⊆{t:ℝ | closedRegion (u t) (Y t)} :=
      fun t ht=>region_closed (hprev t ht)
    have hcl : Icc 0 c⊆{t:ℝ | closedRegion (u t) (Y t)} := by
      rw [←closure_Ico (a:=(0:ℝ)) (b:=c) (ne_of_lt hc.1)]
      exact closure_minimal hsub hclosed
    have hc' : c∈Icc 0 c := ⟨hc.1.le,le_rfl⟩
    have hC := hcl hc'
    have hux := hu c hc.1.le
    have hhx := hh c hc.1.le
    have hL := safeWall_eq ((by norm_num : (1/10:ℝ)≤6/31).trans (A_bounds hux).1)
    have hx : Y c 1∈Icc (wall (u c)) (1/2) := by simpa only [hL] using hC.2.1
    have hQ : |Y c 2|≤δ := by rw [abs_of_nonneg hC.2.2.1]; exact hC.2.2.2
    have hd0 : HasDerivAt (fun s=>Y s 0) (speedP (u c) (h c) (Y c 0) (Y c 1) (Y c 2)) c := by
      simpa [coreField] using hcoord 0 c hc.1.le hC
    have hd1 : HasDerivAt (fun s=>Y s 1) (speed (u c) (h c) (Y c 0) (Y c 1)) c := by
      simpa [coreField] using hcoord 1 c hc.1.le hC
    let k : ℝ→ℝ := fun s=>coefQ (u s) (h s) (Y s 0) (Y s 1)
    have hk : Continuous k := by unfold k coefQ; fun_prop
    have hd2 (t : ℝ) (ht : t∈Icc (0:ℝ) c) : HasDerivAt (fun s=>Y s 2) (k t*Y t 2) t := by
      simpa [coreField,k,mul_comm] using hcoord 2 t ht.1 (hcl ht)
    have hq0 : 0<Y c 2 := by
      rw [scalar_linear_solution hc.1.le (fun s=>Y s 2) k hk hd2,hY0]
      exact mul_pos h₀.2.2.1 (Real.exp_pos _)
    have Hp := speedP_walls hux hC.1 hhx hx hQ
    obtain ⟨hpl,hph⟩ := abs_le.mp hC.1
    have hP0 : 1-δ<Y c 0 := by
      by_contra! h
      have he : Y c 0=1-δ := by linarith
      exact (not_le_of_gt (Hp.1 he)) (derivative_nonpos_at_lower_wall hc.1 hd0 he
        (fun t ht=>(hprev t ht).1.1.le))
    have hP1 : Y c 0<1+δ := by
      by_contra! h
      have he : Y c 0=1+δ := by linarith
      exact (not_le_of_gt (Hp.2 he)) (derivative_nonneg_at_upper_wall hc.1 hd0 he
        (fun t ht=>(hprev t ht).1.2.le))
    have hx0 : safeWall (u c)<Y c 1 := by
      by_contra! h
      have he : Y c 1=safeWall (u c) := le_antisymm h hC.2.1.1
      let dL := (wall (u c)^2+wall (u c))/(2*(2*A (u c)*wall (u c)+B (u c)))
      have hLd : HasDerivAt (fun t=>safeWall (u t)) (u c*h c*dL) c := by
        convert (safeWall_derivative hux).comp c (hud c hc.1.le) using 1 <;> first | rfl | ring
      have hbound : |u c*h c*dL|≤2000*δ := by
        have hu2 : |u c|≤2 := by rw [abs_of_nonneg hux.1]; have h:=hux.2; unfold uMax at h; linarith
        have hdL : |dL|≤1000 := by rw [←(wall_derivative hux).deriv]; exact wall_derivative_bounded hux
        rw [abs_mul,abs_mul]
        nlinarith only [mul_le_mul (mul_le_mul hu2 hhx (abs_nonneg _) (by norm_num : (0:ℝ)≤2))
          hdL (abs_nonneg _) (by unfold δ; positivity : 0≤2*δ)]
      have hd := derivative_nonpos_at_lower_wall hc.1 (hd1.sub hLd)
        (show Y c 1-safeWall (u c)=0 by linarith [he])
        (fun t ht=>sub_nonneg.mpr (hprev t ht).2.1.1.le)
      have H := (abs_le.mp (speed_perturb hux hC.1 hhx hx)).1
      rw [he,hL] at H
      have H' := baseSpeed_lower hux
      have hB := (abs_le.mp hbound).2
      rw [he,hL] at hd
      unfold δ at *
      linarith
    have hx1 : Y c 1<1/2 := by
      by_contra! h
      have he : Y c 1=1/2 := le_antisymm hC.2.1.2 h
      have hd := derivative_nonneg_at_upper_wall hc.1 hd1 he (fun t ht=>(hprev t ht).2.1.2.le)
      have H := (abs_le.mp (speed_perturb hux hC.1 hhx hx)).2
      rw [he] at hd H
      have H' := baseSpeed_upper hux
      unfold δ at *
      linarith
    have hq1 : Y c 2<δ := by
      by_contra! h
      have he : Y c 2=δ := le_antisymm hC.2.2.2 h
      have H : k c<0 := lt_of_le_of_lt (coefQ_neg hux hC.1 hhx hx) (by norm_num)
      exact (not_le_of_gt (mul_neg_of_neg_of_pos H hq0))
        (derivative_nonneg_at_upper_wall hc.1 (hd2 c hc') he (fun t ht=>(hprev t ht).2.2.2.le))
    exact ⟨⟨hP0,hP1⟩,⟨hx0,hx1⟩,⟨hq0,hq1⟩⟩
  refine ⟨Y,hY0,hYs,hregion,?_⟩
  intro t ht
  rw [←clampedField_eq (hu t ht) (hh t ht) (region_closed (hregion t ht))]
  exact hYd t


private theorem polynomial_rates {r p x u Q h : ℝ}
    (hr : 0<r) (hp : 0<p) (hu : 0<u) (hR : 0≤rad u h p x) :
    let v := Q*u/r
    let P := 1/u
    let T := -x
    let rho := Real.sqrt (rad u h p x)
    speedP u h p x Q=velocityRate r p v P T rho ∧
    v*(coefQ u h p x+h-p)=amplitudeRate p v T rho ∧
    -h/u=piRate p P T rho ∧
    -speed u h p x=torsionRate p T rho := by
  dsimp only
  have hSq := Real.sq_sqrt hR
  refine ⟨?_,?_,?_,?_⟩
  · unfold speedP velocityRate
    rw [hSq]
    field_simp [hr.ne',hu.ne']
    ring
  · unfold amplitudeRate coefQ
    rw [hSq]
    unfold rad A B
    field_simp [hr.ne',hu.ne',hp.ne']
    ring
  · unfold piRate
    rw [hSq]
    unfold rad A B
    field_simp [hu.ne',hp.ne']
    ring
  · unfold speed torsionRate
    rw [hSq]
    unfold rad A B
    field_simp [hp.ne']
    ring

private theorem scalar_zero_rates {u x Q : ℝ} (hu : 0≤u) (hu' : u≤1) (hx : 0≤x) :
    let h := -3*x+2*x*(1-x)*u
    rad u h 1 x=x^2*(1-u) ∧
    speedP u h 1 x Q=0 ∧
    speed u h 1 x=zeroX x u ∧
    coefQ u h 1 x= -(1/2+2*x*u) := by
  dsimp only
  have hr : rad u (-3*x+2*x*(1-x)*u) 1 x=x^2*(1-u) := by unfold rad A B; ring
  have hs : Real.sqrt (rad u (-3*x+2*x*(1-x)*u) 1 x)=x*Real.sqrt (1-u) := by
    rw [hr,Real.sqrt_mul (sq_nonneg x),Real.sqrt_sq hx]
  refine ⟨hr,?_,?_,?_⟩
  · unfold speedP; rw [hr]; ring
  · unfold speed zeroX; rw [hs]; ring
  · unfold coefQ; ring


private theorem baseSpeed_derivative {u x : ℝ} (hu : u∈Icc 0 uMax)
    (hx : x∈Icc (wall u) (1/2)) :
    HasDerivAt (baseSpeed u) (3*u*x^2+3*x-u-4*((2*A u*x+B u)/(2*Real.sqrt (baseRad u x)))) x ∧
    3*u*x^2+3*x-u-4*((2*A u*x+B u)/(2*Real.sqrt (baseRad u x)))≤ -1/4 := by
  have hA : (6/31:ℝ)≤A u := (A_bounds hu).1
  have hA0 : 0<A u := by linarith
  have hδ : 0<minRad := by norm_num [minRad]
  have hR : 0<baseRad u x := hδ.trans_le (baseRad_lower hu hx.1)
  have hs := Real.sqrt_pos.2 hR
  have hd := (wall_spec hu).2.2.2
  have hD : 0<2*A u*x+B u := by
    nlinarith [mul_nonneg hA0.le (sub_nonneg.mpr hx.1)]
  have hSq : (2*A u*x+B u)^2=4*A u*baseRad u x+(B u)^2 := by unfold baseRad; ring
  have hsA : (7/16:ℝ)≤Real.sqrt (A u) :=
    (Real.le_sqrt (by norm_num) hA0.le).2 (by linarith [hA])
  have hhs : 0≤2*Real.sqrt (A u)*Real.sqrt (baseRad u x) := by positivity
  have hComp : 2*Real.sqrt (A u)*Real.sqrt (baseRad u x)≤2*A u*x+B u := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h)
      (show 0<2*Real.sqrt (A u)*Real.sqrt (baseRad u x)+(2*A u*x+B u) by linarith)
    nlinarith [Real.sq_sqrt hA0.le,Real.sq_sqrt hR.le,sq_nonneg (B u),
      show (2*Real.sqrt (A u)*Real.sqrt (baseRad u x))^2=4*A u*baseRad u x by
        rw [mul_pow,mul_pow,Real.sq_sqrt hA0.le,Real.sq_sqrt hR.le]; norm_num]
  have hRatio : Real.sqrt (A u)≤(2*A u*x+B u)/(2*Real.sqrt (baseRad u x)) := by
    exact (le_div_iff₀ (by positivity)).2 (by nlinarith only [hComp])
  have hDbase : HasDerivAt (baseRad u) (2*A u*x+B u) x := by
    unfold baseRad
    convert (((hasDerivAt_id x).pow 2).const_mul (A u)).add
      ((hasDerivAt_id x).const_mul (B u)) using 1 <;> first | rfl | ring
  have hX : HasDerivAt (baseSpeed u)
      (3*u*x^2+3*x-u-4*((2*A u*x+B u)/(2*Real.sqrt (baseRad u x)))) x := by
    unfold baseSpeed
    convert (((((hasDerivAt_id x).pow 3).const_mul u).add
      (((hasDerivAt_id x).pow 2).const_mul (3/2:ℝ))).sub
      ((hasDerivAt_id x).const_mul u)).sub
      ((hDbase.sqrt hR.ne').const_mul 4)).add_const (1/2) using 1 <;> first | rfl | ring
  have hx0 := (wall_spec hu).1.le.trans hx.1
  have hx2 : x^2≤1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤x+1/2 by linarith)]
  exact ⟨hX,by nlinarith [mul_nonneg hu.1 (show 0≤1-3*x^2 by linarith),hRatio,hsA]⟩

private theorem baseSpeed_dissipative {u x y : ℝ} (hu : u∈Icc 0 uMax)
    (hx : x∈Icc (wall u) (1/2)) (hy : y∈Icc (wall u) (1/2)) :
    (x-y)*(baseSpeed u x-baseSpeed u y)≤ -(x-y)^2/4 := by
  let G : ℝ→ℝ := fun s=>baseSpeed u s+s/4
  have hG (s : ℝ) (hs : s∈Icc (wall u) (1/2)) :
      HasDerivAt G (3*u*s^2+3*s-u-4*((2*A u*s+B u)/(2*Real.sqrt (baseRad u s)))+1/4) s := by
    convert (baseSpeed_derivative hu hs).1.add ((hasDerivAt_id s).div_const 4) using 1 <;> first | rfl | ring
  have hanti : AntitoneOn G (Icc (wall u) (1/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s hs=>(hG s hs).continuousAt.continuousWithinAt)
    intro s hs
    have hs' := interior_subset hs
    rw [(hG s hs').deriv]
    linarith [(baseSpeed_derivative hu hs').2]
  rcases le_total x y with h|h
  · have H := hanti hx hy h
    dsimp [G] at H
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (show 0≤
      baseSpeed u x-baseSpeed u y+(x-y)/4 by linarith)]
  · have H := hanti hy hx h
    dsimp [G] at H
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (show
      baseSpeed u x-baseSpeed u y+(x-y)/4≤0 by linarith)]

private def targetU (α : Icc (0:ℝ) 1) : ℝ := 1/targetPi α

private theorem targetU_mem (α : Icc (0:ℝ) 1) : targetU α∈Icc 0 uMax := by
  have h := targetPi_bounds α
  have hp : 0<targetPi α := by linarith [h.1]
  exact ⟨by unfold targetU; positivity,
    (div_le_iff₀ hp).2 (by unfold uMax; nlinarith [h.1])⟩

private theorem targetEquilibrium (α : Icc (0:ℝ) 1) :
    targetX α∈Ioo (wall (targetU α)) (1/2) ∧
    baseRad (targetU α) (targetX α)=(targetRho α)^2 ∧
    baseSpeed (targetU α) (targetX α)=0 := by
  let x := targetX α
  let ρ := targetRho α
  let u := targetU α
  have hρ := targetRho_bounds α
  have hx := (targetX_spec α).1
  have hx0 : 0<x := by linarith [hx.1]
  have hden := equilibriumDen_pos hρ (Ioo_subset_Icc_self hx)
  have hu := targetU_mem α
  have huEq : u=equilibriumDen ρ x/(2*x^2+2*x) := by
    unfold u targetU targetPi
    field_simp [hden.ne',show 2*x^2+2*x≠0 by positivity]
  have hR : baseRad u x=ρ^2 := by
    unfold baseRad A B
    rw [huEq]
    field_simp [show 2*x^2+2*x≠0 by positivity]
    unfold equilibriumDen
    ring
  have hr0 : minRad<ρ^2 := by
    unfold minRad
    have h1 : (11/200:ℝ)≤ρ := hρ.1
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0≤ρ+11/200 by linarith)]
  have hL : wall u<x := by
    by_contra! h
    have hA : 0<A u := by have h := (A_bounds hu).1; linarith
    have hB : 0<A u*x+B u := by
      apply pos_of_mul_pos_right (a:=x)
      · have HH : x*(A u*x+B u)=ρ^2 := by unfold baseRad at hR; nlinarith only [hR]
        rw [HH]; nlinarith [hr0,show 0<minRad by norm_num [minRad]]
      · exact hx0.le
    have hh := mul_nonneg (sub_nonneg.mpr h)
      (show 0≤A u*(wall u+x)+B u by
        nlinarith [hB,mul_pos hA (wall_spec hu).1])
    have hR' := (wall_spec hu).2.2.1
    unfold baseRad at hR hR'
    nlinarith only [hh,hR,hR',hr0]
  have hEq := (targetX_spec α).2
  have hrho0 : 0≤ρ := by linarith [hρ.1]
  refine ⟨⟨hL,by linarith [hx.2]⟩,hR,?_⟩
  change baseSpeed u x=0
  unfold baseSpeed
  rw [hR,Real.sqrt_sq hrho0,huEq]
  have he : equilibriumDen ρ x/(2*x^2+2*x)*x^3-equilibriumDen ρ x/(2*x^2+2*x)*x=
      (x-1)*equilibriumDen ρ x/2 := by
    field_simp [show 2*x^2+2*x≠0 by positivity]
    ring
  unfold equilibriumPoly at hEq
  unfold equilibriumDen at he
  unfold equilibriumDen
  nlinarith only [he,hEq]

end StableSweep



namespace ConformalCoordinates

open TruthMines.VacuumTrappedSurfaces
open scoped Matrix

private def delta (i j : Fin 3) : ℝ := if i=j then 1 else 0

private def metric (l : Vec3→ℝ) : Sym2Field3 := fun X => (l X)^2 • (1:Matrix (Fin 3) (Fin 3) ℝ)
private def second (l : Vec3→ℝ) (H : Sym2Field3) : Sym2Field3 := fun X => (l X)^2 • H X

private theorem metric_inv {l : Vec3→ℝ} {X : Vec3} (hl : l X≠0) :
    (metric l X)⁻¹=((l X)^2)⁻¹ • (1:Matrix (Fin 3) (Fin 3) ℝ) := by
  apply Matrix.inv_eq_right_inv
  unfold metric
  rw [Matrix.smul_mul,Matrix.mul_smul,mul_one,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hl),one_smul]

private theorem metric_apply (l : Vec3→ℝ) (X : Vec3) (i j : Fin 3) :
    metric l X i j=(l X)^2*delta i j := by
  simp [metric,delta,Matrix.one_apply]

private theorem metric_inv_apply {l : Vec3→ℝ} {X : Vec3} (hl : l X≠0) (i j : Fin 3) :
    (metric l X)⁻¹ i j=((l X)^2)⁻¹*delta i j := by
  rw [metric_inv hl]
  simp [delta,Matrix.one_apply]

private theorem trace_eq {l : Vec3→ℝ} (H : Sym2Field3) {X : Vec3} (hl : l X≠0) :
    covTrace3 (metric l) (second l H) X=∑ i : Fin 3,H X i i := by
  unfold covTrace3 second
  simp_rw [metric_inv_apply hl,Matrix.smul_apply,smul_eq_mul]
  simp [Fin.sum_univ_three,delta]
  field_simp [hl]
  ring

private theorem norm_sq_eq {l : Vec3→ℝ} (H : Sym2Field3) {X : Vec3} (hl : l X≠0) :
    covNormSq3 (metric l) (second l H) X=∑ i : Fin 3,∑ j : Fin 3,(H X i j)^2 := by
  unfold covNormSq3 second
  simp_rw [metric_inv_apply hl,Matrix.smul_apply,smul_eq_mul]
  simp [Fin.sum_univ_three,delta]
  field_simp [hl]
  ring

private def christoffelExpr (q : Fin 3→ℝ) (k i j : Fin 3) : ℝ :=
  delta k i*q j+delta k j*q i-delta i j*q k

private theorem christoffel_eq {l : Vec3→ℝ} {X : Vec3} (hl : l X≠0)
    (hd : DifferentiableAt ℝ l X)
    (q : Fin 3→ℝ) (hq : ∀ i,pderiv3 i l X=l X*q i) (k i j : Fin 3) :
    christoffel3 (metric l) X k i j=christoffelExpr q k i j := by
  have hdm (a b c : Fin 3) :
      pderiv3 a (fun Y=>metric l Y b c) X=2*(l X)^2*q a*delta b c := by
    simp_rw [metric_apply]
    unfold pderiv3 at hq ⊢
    have h := ((hd.hasFDerivAt.pow 2).mul_const (delta b c)).fderiv
    rw [h]
    simp [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,hq]
    ring
  unfold christoffel3 christoffelExpr
  simp_rw [metric_inv_apply hl,hdm]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three,delta] <;> field_simp [hl] <;> ring

private theorem scalar_eq {l : Vec3→ℝ} {X : Vec3} (hl : l X≠0)
    (q : Fin 3→ℝ) (dq : Fin 3→Fin 3→ℝ)
    (hΓ : ∀ k i j,christoffel3 (metric l) X k i j=christoffelExpr q k i j)
    (hdΓ : ∀ a k i j,pderiv3 a (fun Y=>christoffel3 (metric l) Y k i j) X=
      delta k i*dq a j+delta k j*dq a i-delta i j*dq a k) :
    scalarCurvature3 (metric l) X =
      ((l X)^2)⁻¹*(-4*(∑ i:Fin 3,dq i i)-2*(∑ i:Fin 3,(q i)^2)) := by
  unfold scalarCurvature3 ricci3
  simp_rw [metric_inv_apply hl,hdΓ,hΓ,christoffelExpr]
  simp [Fin.sum_univ_three,delta]
  ring

/-- The vacuum momentum residual of g=l²δ, K=l²H is
div(H)-d tr(H)+3H(∇log l,·)-tr(H)d log l. -/
private theorem momentum_eq {l : Vec3→ℝ} {X : Vec3} (hl : l X≠0)
    (H : Sym2Field3) (hHsymm : ∀ i j,H X i j=H X j i)
    (q : Fin 3→ℝ) (dH : Fin 3→Fin 3→Fin 3→ℝ)
    (hΓ : ∀ k i j,christoffel3 (metric l) X k i j=christoffelExpr q k i j)
    (hdK : ∀ a b i,pderiv3 a (fun Y=>second l H Y b i) X =
      (l X)^2*(2*q a*H X b i+dH a b i))
    (hdtr : ∀ i,pderiv3 i (covTrace3 (metric l) (second l H)) X =
      ∑ j:Fin 3,dH i j j) (i : Fin 3) :
    covDiv3 (metric l) (second l H) X i -
      pderiv3 i (covTrace3 (metric l) (second l H)) X =
      (∑ a:Fin 3,dH a a i)-(∑ a:Fin 3,dH i a a)+
        3*(∑ a:Fin 3,q a*H X a i)-q i*(∑ a:Fin 3,H X a a) := by
  unfold covDiv3
  simp_rw [metric_inv_apply hl,hdK,hΓ,christoffelExpr,hdtr]
  dsimp only [second]
  simp only [Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;> simp [Fin.sum_univ_three,delta] <;> field_simp [hl] <;>
    simp only [hHsymm 1 0,hHsymm 2 0,hHsymm 2 1] <;> ring

end ConformalCoordinates


namespace WarpedTensorAlgebra

open ConformalCoordinates

private def Hmat (n b : Fin 3→ℝ) (θ k h V S : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j=>h*delta i j+(k-h)*n i*n j+V*θ*(n i*b j+b i*n j)-S*b i*b j

private theorem Hmat_symm (n b : Fin 3→ℝ) (θ k h V S : ℝ) (i j : Fin 3) :
    Hmat n b θ k h V S i j=Hmat n b θ k h V S j i := by
  have hd : delta i j=delta j i := by simp [delta,eq_comm]
  unfold Hmat
  rw [hd]
  ring

private theorem Hmat_trace {n b : Fin 3→ℝ} {θ : ℝ}
    (hn : ∑ i:Fin 3,(n i)^2=1) (hnb : ∑ i:Fin 3,n i*b i=0)
    (hb : ∑ i:Fin 3,(b i)^2=1-θ^2) (k h V S : ℝ) :
    (∑ i:Fin 3,Hmat n b θ k h V S i i)=k+2*h-S*(1-θ^2) := by
  have he : (∑ i:Fin 3,Hmat n b θ k h V S i i)=
      3*h+(k-h)*(∑ i:Fin 3,(n i)^2)+2*V*θ*(∑ i:Fin 3,n i*b i)-S*(∑ i:Fin 3,(b i)^2) := by
    simp [Hmat,Fin.sum_univ_three,delta]
    ring
  rw [he,hn,hnb,hb]
  ring

private theorem Hmat_norm_sq {n b : Fin 3→ℝ} {θ : ℝ}
    (hn : ∑ i:Fin 3,(n i)^2=1) (hnb : ∑ i:Fin 3,n i*b i=0)
    (hb : ∑ i:Fin 3,(b i)^2=1-θ^2) (k h V S : ℝ) :
    (∑ i:Fin 3,∑ j:Fin 3,(Hmat n b θ k h V S i j)^2)=
      k^2+2*(V*θ)^2*(1-θ^2)+2*h^2-2*h*S*(1-θ^2)+S^2*(1-θ^2)^2 := by
  let N := ∑ i:Fin 3,(n i)^2
  let B := ∑ i:Fin 3,(b i)^2
  let Q := ∑ i:Fin 3,n i*b i
  have hN : N=1 := hn
  have hB : B=1-θ^2 := hb
  have hQ : Q=0 := hnb
  have he : (∑ i:Fin 3,∑ j:Fin 3,(Hmat n b θ k h V S i j)^2)=
      3*h^2+(k-h)^2*N^2+2*(V*θ)^2*(N*B+Q^2)+S^2*B^2+
      2*h*(k-h)*N+4*h*V*θ*Q-2*h*S*B+
      4*(k-h)*V*θ*N*Q-2*(k-h)*S*Q^2-4*V*θ*S*Q*B := by
    simp [Hmat,N,B,Q,Fin.sum_univ_three,delta]
    ring
  rw [he,hN,hB,hQ]
  ring

private theorem Hmat_contraction {n b : Fin 3→ℝ}
    (hn : ∑ i:Fin 3,(n i)^2=1) (hnb : ∑ i:Fin 3,n i*b i=0)
    (θ k h V S : ℝ) (i : Fin 3) :
    (∑ a:Fin 3,n a*Hmat n b θ k h V S a i)=k*n i+V*θ*b i := by
  let N := ∑ a:Fin 3,(n a)^2
  let Q := ∑ a:Fin 3,n a*b a
  have hN : N=1 := hn
  have hQ : Q=0 := hnb
  have he : (∑ a:Fin 3,n a*Hmat n b θ k h V S a i)=
      h*n i+(k-h)*N*n i+V*θ*(N*b i+Q*n i)-S*Q*b i := by
    fin_cases i <;> simp [Hmat,N,Q,Fin.sum_univ_three,delta] <;> ring
  rw [he,hN,hQ]
  ring

private def Dn (n : Fin 3→ℝ) (a i : Fin 3) : ℝ := delta a i-n a*n i
private def Db (n b : Fin 3→ℝ) (θ : ℝ) (a i : Fin 3) : ℝ :=
  -b a*n i-θ*Dn n a i

/-- The derivative of H with respect to Cartesian coordinate a,
multiplied by the radial variable s. Dots are derivatives in τ
at fixed angular coordinate, and θ_a s=b_a. -/
private def Hjet (n b : Fin 3→ℝ) (θ k h V S kd hd Vd Sd A₂ E₂ : ℝ)
    (a i j : Fin 3) : ℝ :=
  let hDa := -n a*hd+2*E₂*θ*b a
  let kDa := -n a*kd+2*A₂*θ*b a
  let wDa := -n a*Vd*θ+V*b a
  let sDa := -n a*Sd
  hDa*delta i j+(kDa-hDa)*n i*n j+
    (k-h)*(Dn n a i*n j+n i*Dn n a j)+
    wDa*(n i*b j+b i*n j)+V*θ*(Dn n a i*b j+n i*Db n b θ a j+
      Db n b θ a i*n j+b i*Dn n a j)-
    sDa*b i*b j-S*(Db n b θ a i*b j+b i*Db n b θ a j)

private theorem Hjet_div {n b : Fin 3→ℝ} {θ : ℝ}
    (hn : ∑ i:Fin 3,(n i)^2=1) (hnb : ∑ i:Fin 3,n i*b i=0)
    (hb : ∑ i:Fin 3,(b i)^2=1-θ^2)
    (k h V S kd hd Vd Sd A₂ E₂ : ℝ) (i : Fin 3) :
    (∑ a:Fin 3,Hjet n b θ k h V S kd hd Vd Sd A₂ E₂ a a i)=
      (-kd+2*k-2*h+V*(1-3*θ^2)+S*(1-θ^2))*n i+
      (2*E₂-Vd+3*V+3*S)*θ*b i := by
  let N := ∑ a:Fin 3,(n a)^2
  let B := ∑ a:Fin 3,(b a)^2
  let Q := ∑ a:Fin 3,n a*b a
  have hN : N=1 := hn
  have hB : B=1-θ^2 := hb
  have hQ : Q=0 := hnb
  have he : (∑ a:Fin 3,Hjet n b θ k h V S kd hd Vd Sd A₂ E₂ a a i)=
      -n i*hd+2*E₂*θ*b i+
      (-(kd-hd)*N+2*(A₂-E₂)*θ*Q+(k-h)*(4-2*N))*n i+
      (-Vd*θ*N+V*Q)*b i+(-Vd*θ*Q+V*B)*n i+
      V*θ*((4-N)*b i+(-3*Q-θ*(4-2*N))*n i)+
      Sd*Q*b i+S*((Q+θ*(4-N))*b i+(B-θ*Q)*n i) := by
    fin_cases i <;> simp [Hjet,Dn,Db,N,B,Q,Fin.sum_univ_three,delta] <;> ring
  rw [he,hN,hB,hQ]
  ring

private theorem Hjet_trace {n b : Fin 3→ℝ} {θ : ℝ}
    (hn : ∑ i:Fin 3,(n i)^2=1) (hnb : ∑ i:Fin 3,n i*b i=0)
    (hb : ∑ i:Fin 3,(b i)^2=1-θ^2)
    (k h V S kd hd Vd Sd A₂ E₂ : ℝ) (i : Fin 3) :
    (∑ a:Fin 3,Hjet n b θ k h V S kd hd Vd Sd A₂ E₂ i a a)=
      (-kd-2*hd+Sd*(1-θ^2))*n i+2*(A₂+2*E₂+S)*θ*b i := by
  let N := ∑ a:Fin 3,(n a)^2
  let B := ∑ a:Fin 3,(b a)^2
  let Q := ∑ a:Fin 3,n a*b a
  have hN : N=1 := hn
  have hB : B=1-θ^2 := hb
  have hQ : Q=0 := hnb
  have he : (∑ a:Fin 3,Hjet n b θ k h V S kd hd Vd Sd A₂ E₂ i a a)=
      3*(-n i*hd+2*E₂*θ*b i)+
      (-(kd-hd)*n i+2*(A₂-E₂)*θ*b i)*N+
      2*(k-h)*(1-N)*n i+
      2*(-n i*Vd*θ+V*b i)*Q+
      2*V*θ*((1-N)*b i-(Q+θ*(1-N))*n i)+
      Sd*n i*B+2*S*((Q+θ)*b i-θ*Q*n i) := by
    fin_cases i <;> simp [Hjet,Dn,Db,N,B,Q,Fin.sum_univ_three,delta] <;> ring
  rw [he,hN,hB,hQ]
  ring

end WarpedTensorAlgebra

namespace RadialJets

open TruthMines.VacuumTrappedSurfaces
open ConformalCoordinates WarpedTensorAlgebra

private def radius (X : Vec3) : ℝ := ‖X‖
private def tau (X : Vec3) : ℝ := Real.log 6-Real.log (radius X)
private def normal (X : Vec3) (i : Fin 3) : ℝ := X i/radius X
private def polar (X : Vec3) : ℝ := normal X 2
private def angular (X : Vec3) (i : Fin 3) : ℝ := delta i 2-polar X*normal X i

/-- A scaled directional jet. Its differential is the genuine Cartesian
partial derivative, with the common nonzero radial denominator cleared. -/
private structure Jet (X : Vec3) (a : Fin 3) (f : Vec3→ℝ) (d : ℝ) : Prop where
  differentiable : DifferentiableAt ℝ f X
  derivative : radius X*pderiv3 a f X=d

variable {X : Vec3} {a : Fin 3} {f g : Vec3→ℝ} {df dg : ℝ}

private theorem Jet.const (c : ℝ) : Jet X a (fun _=>c) 0 :=
  ⟨differentiableAt_const _,by simp [pderiv3_const]⟩

private theorem Jet.add (hf : Jet X a f df) (hg : Jet X a g dg) :
    Jet X a (fun Y=>f Y+g Y) (df+dg) := by
  refine ⟨hf.differentiable.add hg.differentiable,?_⟩
  rw [pderiv3_add hf.differentiable hg.differentiable,mul_add,hf.derivative,hg.derivative]

private theorem Jet.comp {F : ℝ→ℝ} {F' : ℝ} (hf : Jet X a f df)
    (hF : HasDerivAt F F' (f X)) :
    Jet X a (fun Y=>F (f Y)) (F'*df) := by
  refine ⟨hF.differentiableAt.comp X hf.differentiable,?_⟩
  have h : pderiv3 a (fun Y=>F (f Y)) X=F'*pderiv3 a f X := by
    unfold pderiv3
    change fderiv ℝ (F ∘ f) X (basisVec3 a)=_
    rw [(hF.hasFDerivAt.comp X hf.differentiable.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm]
  rw [h,show radius X*(F'*pderiv3 a f X)=F'*(radius X*pderiv3 a f X) by ring,hf.derivative]

private theorem Jet.neg (hf : Jet X a f df) : Jet X a (fun Y=>-f Y) (-df) := by
  simpa using hf.comp ((hasDerivAt_id (f X)).neg)

private theorem Jet.sub (hf : Jet X a f df) (hg : Jet X a g dg) :
    Jet X a (fun Y=>f Y-g Y) (df-dg) := by simpa [sub_eq_add_neg] using hf.add hg.neg

private theorem Jet.mul (hf : Jet X a f df) (hg : Jet X a g dg) :
    Jet X a (fun Y=>f Y*g Y) (df*g X+f X*dg) := by
  refine ⟨hf.differentiable.mul hg.differentiable,?_⟩
  rw [pderiv3_mul hf.differentiable hg.differentiable]
  calc
    _=(radius X*pderiv3 a f X)*g X+f X*(radius X*pderiv3 a g X) := by ring
    _=_ := by rw [hf.derivative,hg.derivative]

private theorem Jet.inv (hf : Jet X a f df) (hn : f X≠0) :
    Jet X a (fun Y=>(f Y)⁻¹) (-((f X)^2)⁻¹*df) := by
  simpa using hf.comp (hasDerivAt_inv hn)

private theorem Jet.div (hf : Jet X a f df) (hg : Jet X a g dg) (hn : g X≠0) :
    Jet X a (fun Y=>f Y/g Y) ((df*g X-f X*dg)/(g X)^2) := by
  convert hf.mul (hg.inv hn) using 1
  · ext Y; exact div_eq_mul_inv _ _
  · field_simp [hn]
    ring

private theorem Jet.pow (hf : Jet X a f df) (n : ℕ) :
    Jet X a (fun Y=>(f Y)^n) ((n:ℝ)*(f X)^(n-1)*df) :=
  hf.comp (hasDerivAt_pow n (f X))

private theorem radius_pos {X : Vec3} (hX : X≠0) : 0<radius X :=
  norm_pos_iff.mpr hX

private theorem radius_jet (a : Fin 3) {X : Vec3} (hX : X≠0) :
    Jet X a radius (X a) := by
  have hnorm : DifferentiableAt ℝ (fun Y:Vec3=>‖Y‖^2) X :=
    (show ContDiff ℝ ∞ (fun Y:Vec3=>‖Y‖^2) from contDiff_norm_sq ℝ).differentiable (by simp : (∞:ℕ∞ω)≠0) X
  have hpart : pderiv3 a (fun Y:Vec3=>‖Y‖^2) X=2*X a := by
    simpa only [sub_zero] using pderiv3_norm_sq_sub a 0 X
  have hj : Jet X a (fun Y:Vec3=>‖Y‖^2) (radius X*(2*X a)) :=
    ⟨hnorm,by rw [hpart]⟩
  have hs := hj.comp (Real.hasDerivAt_sqrt (x:=‖X‖^2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hX)))
  have hf : (fun Y:Vec3=>Real.sqrt (‖Y‖^2))=radius :=
    funext fun Y=>Real.sqrt_sq (norm_nonneg Y)
  rw [hf,Real.sqrt_sq (norm_nonneg X)] at hs
  convert hs using 1
  change X a=1/(2*radius X)*(radius X*(2*X a))
  field_simp [(radius_pos hX).ne']

private theorem tau_jet (a : Fin 3) {X : Vec3} (hX : X≠0) :
    Jet X a tau (-normal X a) := by
  have h := (Jet.const (X:=X) (a:=a) (Real.log 6)).sub
    ((radius_jet a hX).comp (Real.hasDerivAt_log (radius_pos hX).ne'))
  convert h using 1
  · rfl
  · unfold normal; ring

private theorem normal_jet (a i : Fin 3) {X : Vec3} (hX : X≠0) :
    Jet X a (fun Y=>normal Y i) (Dn (normal X) a i) := by
  have hc : Jet X a (fun Y=>Y i) (radius X*delta a i) :=
    ⟨(coord3 i).differentiableAt,by
      rw [pderiv3_coord]
      simp [delta,eq_comm]⟩
  have h := hc.div (radius_jet a hX) (radius_pos hX).ne'
  convert h using 1
  unfold Dn normal
  field_simp [(radius_pos hX).ne']
  ring

private theorem polar_jet (a : Fin 3) {X : Vec3} (hX : X≠0) :
    Jet X a polar (angular X a) := by
  simpa [Dn,angular,polar,mul_comm] using normal_jet a 2 hX

private theorem angular_jet (a i : Fin 3) {X : Vec3} (hX : X≠0) :
    Jet X a (fun Y=>angular Y i) (Db (normal X) (angular X) (polar X) a i) := by
  have h := (Jet.const (X:=X) (a:=a) (delta i 2)).sub
    ((polar_jet a hX).mul (normal_jet a i hX))
  convert h using 1
  · rfl
  · unfold Db; ring

private theorem normal_unit {X : Vec3} (hX : X≠0) :
    ∑ i:Fin 3,(normal X i)^2=1 := by
  have hs : ∑ i:Fin 3,(X i)^2=(radius X)^2 := by
    unfold radius
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs,sq_abs]
  unfold normal
  simp_rw [div_pow]
  rw [←Finset.sum_div,hs,div_self (pow_ne_zero 2 (radius_pos hX).ne')]

private theorem angular_orthogonal {X : Vec3} (hX : X≠0) :
    ∑ i:Fin 3,normal X i*angular X i=0 := by
  have hn := normal_unit hX
  have he : (∑ i:Fin 3,normal X i*angular X i)=
      polar X-polar X*(∑ i:Fin 3,(normal X i)^2) := by
    simp [angular,polar,delta,Fin.sum_univ_three]
    ring
  rw [he,hn,mul_one,sub_self]

private theorem angular_norm_sq {X : Vec3} (hX : X≠0) :
    ∑ i:Fin 3,(angular X i)^2=1-(polar X)^2 := by
  have hn := normal_unit hX
  have he : (∑ i:Fin 3,(angular X i)^2)=
      1-2*(polar X)^2+(polar X)^2*(∑ i:Fin 3,(normal X i)^2) := by
    simp [angular,polar,delta,Fin.sum_univ_three]
    ring
  rw [he,hn]
  ring

end RadialJets


namespace ProfileGeometry

open TruthMines.VacuumTrappedSurfaces
open ConformalCoordinates WarpedTensorAlgebra RadialJets
open scoped Matrix

/-- Smooth scalar controls and state functions in the rescaled radial
parameter. The equation predicates below are proved by constructing
the controlled trajectory; they are not input to the final result. -/
private structure Profile where
  p : ℝ→ℝ
  v : ℝ→ℝ
  P : ℝ→ℝ
  T : ℝ→ℝ
  rho : ℝ→ℝ
  p_smooth : ContDiff ℝ ∞ p
  v_smooth : ContDiff ℝ ∞ v
  P_smooth : ContDiff ℝ ∞ P
  T_smooth : ContDiff ℝ ∞ T
  rho_smooth : ContDiff ℝ ∞ rho

private def Profile.r (F : Profile) (t : ℝ) : ℝ := 6*Real.exp (primitive F.p t)

private theorem Profile.r_pos (F : Profile) (t : ℝ) : 0<F.r t := by unfold Profile.r; positivity
private theorem Profile.r_smooth (F : Profile) : ContDiff ℝ ∞ F.r :=
  contDiff_const.mul (Real.contDiff_exp.comp (primitive_smooth F.p_smooth))
private theorem Profile.r_deriv (F : Profile) (t : ℝ) :
    HasDerivAt F.r (F.r t*F.p t) t := by
  convert ((primitive_deriv F.p_smooth.continuous t).exp).const_mul 6 using 1
  · rfl
  · unfold Profile.r; ring

private def Profile.SolvesAt (F : Profile) (t : ℝ) : Prop :=
  HasDerivAt F.p (velocityRate (F.r t) (F.p t) (F.v t) (F.P t) (F.T t) (F.rho t)) t ∧
  HasDerivAt F.v (amplitudeRate (F.p t) (F.v t) (F.T t) (F.rho t)) t ∧
  HasDerivAt F.P (piRate (F.p t) (F.P t) (F.T t) (F.rho t)) t ∧
  HasDerivAt F.T (torsionRate (F.p t) (F.T t) (F.rho t)) t

private def A0 (F : Profile) (t : ℝ) : ℝ := radial₀ (F.v t) (F.P t) (F.T t) (F.rho t)
private def A2 (F : Profile) (t : ℝ) : ℝ := radial₂ (F.v t) (F.T t) (F.rho t)
private def E0 (F : Profile) (t : ℝ) : ℝ := angular₀ (F.v t) (F.P t) (F.rho t)
private def E2 (F : Profile) (t : ℝ) : ℝ := angular₂ (F.v t) (F.rho t)
private def S2 (F : Profile) (t : ℝ) : ℝ := angularRank (F.v t) (F.rho t)
private def V (F : Profile) (t : ℝ) : ℝ := F.v t*F.T t

private theorem A0_smooth (F : Profile) : ContDiff ℝ ∞ (A0 F) := by
  have := F.v_smooth; have := F.P_smooth; have := F.T_smooth; have := F.rho_smooth
  unfold A0 radial₀; fun_prop
private theorem A2_smooth (F : Profile) : ContDiff ℝ ∞ (A2 F) := by
  have := F.v_smooth; have := F.T_smooth; have := F.rho_smooth
  unfold A2 radial₂; fun_prop
private theorem E0_smooth (F : Profile) : ContDiff ℝ ∞ (E0 F) := by
  have := F.v_smooth; have := F.P_smooth; have := F.rho_smooth
  unfold E0 angular₀; fun_prop
private theorem E2_smooth (F : Profile) : ContDiff ℝ ∞ (E2 F) := by
  have := F.v_smooth; have := F.rho_smooth
  unfold E2 angular₂; fun_prop
private theorem S2_smooth (F : Profile) : ContDiff ℝ ∞ (S2 F) := by
  have := F.v_smooth; have := F.rho_smooth
  unfold S2 angularRank; fun_prop
private theorem V_smooth (F : Profile) : ContDiff ℝ ∞ (V F) := F.v_smooth.mul F.T_smooth

private def lfun (F : Profile) (X : Vec3) := F.r (tau X)/radius X
private def qfun (F : Profile) (X : Vec3) (i : Fin 3) :=
  -(F.p (tau X)+1)*normal X i/radius X

private def K0 (F : Profile) (X : Vec3) : ℝ := A0 F (tau X)+A2 F (tau X)*(polar X)^2
private def H0 (F : Profile) (X : Vec3) : ℝ := E0 F (tau X)+E2 F (tau X)*(polar X)^2
private def Kdot (F : Profile) (X : Vec3) : ℝ :=
  deriv (A0 F) (tau X)+deriv (A2 F) (tau X)*(polar X)^2
private def Hdot (F : Profile) (X : Vec3) : ℝ :=
  deriv (E0 F) (tau X)+deriv (E2 F) (tau X)*(polar X)^2

private def Hfield (F : Profile) : Sym2Field3 := fun X=>
  Hmat (normal X) (angular X) (polar X) (K0 F X) (H0 F X)
    (V F (tau X)) (S2 F (tau X))

/-- Actual local Cartesian matrix fields on the punctured ball, with
No division by p (including the minimal sphere). -/
private def Profile.gCoord (F : Profile) : Sym2Field3 := ConformalCoordinates.metric (lfun F)
private def Profile.kCoord (F : Profile) : Sym2Field3 := ConformalCoordinates.second (lfun F) (Hfield F)

private theorem lfun_pos (F : Profile) {X : Vec3} (hX : X≠0) : 0<lfun F X :=
  div_pos (F.r_pos _) (radius_pos hX)

private theorem lfun_jet (F : Profile) {X : Vec3} (hX : X≠0) (a : Fin 3) :
    Jet X a (lfun F) (-(F.p (tau X)+1)*normal X a*lfun F X) := by
  have hR := (tau_jet a hX).comp (F.r_deriv (tau X))
  have H := hR.div (radius_jet a hX) (radius_pos hX).ne'
  convert H using 1
  · rfl
  · unfold lfun normal
    field_simp [(radius_pos hX).ne']
    ring

private theorem lfun_partial (F : Profile) {X : Vec3} (hX : X≠0) (a : Fin 3) :
    pderiv3 a (lfun F) X=lfun F X*qfun F X a := by
  have h := (lfun_jet F hX a).derivative
  apply mul_left_cancel₀ (radius_pos hX).ne'
  rw [h]
  unfold qfun
  field_simp [(radius_pos hX).ne'] <;> ring

private theorem qfun_jet (F : Profile) {X : Vec3} (hX : X≠0) (a i : Fin 3) :
    Jet X a (fun Y=>qfun F Y i)
      (((deriv F.p (tau X)+2*(F.p (tau X)+1))*normal X a*normal X i-
        (F.p (tau X)+1)*delta a i)/radius X) := by
  have hp := (tau_jet a hX).comp
    ((F.p_smooth.differentiable (by simp) (tau X)).hasDerivAt)
  have h1 := hp.add (Jet.const (X:=X) (a:=a) 1)
  have hn := normal_jet a i hX
  have hQ := (h1.mul hn).neg.div (radius_jet a hX) (radius_pos hX).ne'
  convert hQ using 1
  · funext Y; unfold qfun; ring
  · unfold Dn normal
    field_simp [(radius_pos hX).ne']
    ring

private def dqfun (F : Profile) (X : Vec3) (a i : Fin 3) : ℝ :=
  ((deriv F.p (tau X)+2*(F.p (tau X)+1))*normal X a*normal X i-
        (F.p (tau X)+1)*delta a i)/(radius X)^2

private theorem qfun_partial (F : Profile) {X : Vec3} (hX : X≠0) (a i : Fin 3) :
    pderiv3 a (fun Y=>qfun F Y i) X=dqfun F X a i := by
  have h := (qfun_jet F hX a i).derivative
  apply mul_left_cancel₀ (radius_pos hX).ne'
  rw [h]
  unfold dqfun
  field_simp [(radius_pos hX).ne']

private theorem gamma_eq (F : Profile) {X : Vec3} (hX : X≠0) (k i j : Fin 3) :
    christoffel3 F.gCoord X k i j=christoffelExpr (qfun F X) k i j :=
  christoffel_eq (lfun_pos F hX).ne' (lfun_jet F hX 0).differentiable
    (qfun F X) (lfun_partial F hX) k i j

private theorem gamma_partial (F : Profile) {X : Vec3} (hX : X≠0) (a k i j : Fin 3) :
    pderiv3 a (fun Y=>christoffel3 F.gCoord Y k i j) X=
      delta k i*dqfun F X a j+delta k j*dqfun F X a i-delta i j*dqfun F X a k := by
  have he : (fun Y=>christoffel3 F.gCoord Y k i j)=ᶠ[𝓝 X]
      (fun Y=>christoffelExpr (qfun F Y) k i j) :=
    eventually_of_mem ((isClosed_singleton : IsClosed ({0}:Set Vec3)).isOpen_compl.mem_nhds (by simpa using hX))
      (fun Y hY=>gamma_eq F hY k i j)
  rw [pderiv3_eq_of_eventuallyEq he]
  have hq (i : Fin 3) := qfun_jet F hX a i
  have c (v : ℝ) := Jet.const (X:=X) (a:=a) v
  have J := (((c (delta k i)).mul (hq j)).add ((c (delta k j)).mul (hq i))).sub
    ((c (delta i j)).mul (hq k))
  have H := J.derivative
  change radius X*pderiv3 a (fun Y=>christoffelExpr (qfun F Y) k i j) X=_ at H
  apply mul_left_cancel₀ (radius_pos hX).ne'
  rw [H]
  unfold dqfun
  field_simp [(radius_pos hX).ne']
  ring

private theorem scalar_exact (F : Profile) {X : Vec3} (hX : X≠0) :
    scalarCurvature3 F.gCoord X =
      2*(1-(F.p (tau X))^2-2*deriv F.p (tau X))/(F.r (tau X))^2 := by
  rw [show F.gCoord=ConformalCoordinates.metric (lfun F) from rfl,
    scalar_eq (lfun_pos F hX).ne' (qfun F X) (dqfun F X)
      (gamma_eq F hX) (gamma_partial F hX)]
  have hN := normal_unit hX
  let p:=F.p (tau X)
  let dp:=deriv F.p (tau X)
  let s:=radius X
  have hs : s≠0 := (radius_pos hX).ne'
  have hsum₁ : (∑ i:Fin 3,dqfun F X i i)=(dp-p-1)/s^2 := by
    have he : (∑ i:Fin 3,dqfun F X i i)=
        ((dp+2*(p+1))*(∑ i:Fin 3,(normal X i)^2)-3*(p+1))/s^2 := by
      simp [dqfun,p,dp,s,delta,Fin.sum_univ_three]
      ring
    rw [he,hN]
    ring
  have hsum₂ : (∑ i:Fin 3,(qfun F X i)^2)=(p+1)^2/s^2 := by
    have he : (∑ i:Fin 3,(qfun F X i)^2)=
        (p+1)^2*(∑ i:Fin 3,(normal X i)^2)/s^2 := by
      simp [qfun,p,s,Fin.sum_univ_three]
      ring
    rw [he,hN,mul_one]
  rw [hsum₁,hsum₂]
  unfold lfun
  change ((F.r (tau X)/s)^2)⁻¹*(-4*((dp-p-1)/s^2)-2*((p+1)^2/s^2))=
    2*(1-p^2-2*dp)/(F.r (tau X))^2
  field_simp [hs,(F.r_pos _).ne']
  ring

private def JH (F : Profile) (X : Vec3) (a i j : Fin 3) : ℝ :=
  Hjet (normal X) (angular X) (polar X) (K0 F X) (H0 F X)
    (V F (tau X)) (S2 F (tau X)) (Kdot F X) (Hdot F X)
    (deriv (V F) (tau X)) (deriv (S2 F) (tau X))
    (A2 F (tau X)) (E2 F (tau X)) a i j

private theorem Hfield_jet (F : Profile) {X : Vec3} (hX : X≠0) (a i j : Fin 3) :
    Jet X a (fun Y=>Hfield F Y i j) (JH F X a i j) := by
  let θ := polar_jet a hX
  let ni := normal_jet a i hX
  let nj := normal_jet a j hX
  let bi := angular_jet a i hX
  let bj := angular_jet a j hX
  let c (v : ℝ) := Jet.const (X:=X) (a:=a) v
  have jF (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) :=
    (tau_jet a hX).comp ((hf.differentiable (by simp) (tau X)).hasDerivAt)
  have jk := (jF (A0 F) (A0_smooth F)).add ((jF (A2 F) (A2_smooth F)).mul (θ.pow 2))
  have jh := (jF (E0 F) (E0_smooth F)).add ((jF (E2 F) (E2_smooth F)).mul (θ.pow 2))
  have jv := jF (V F) (V_smooth F)
  have js := jF (S2 F) (S2_smooth F)
  have J := (((jh.mul (c (delta i j))).add (((jk.sub jh).mul ni).mul nj)).add
      ((jv.mul θ).mul ((ni.mul bj).add (bi.mul nj)))).sub ((js.mul bi).mul bj)
  convert J using 1
  · rfl
  · unfold JH Hjet K0 H0 Kdot Hdot
    dsimp only [θ,ni,nj,bi,bj,c]
    ring

private theorem Hfield_partial (F : Profile) {X : Vec3} (hX : X≠0) (a i j : Fin 3) :
    pderiv3 a (fun Y=>Hfield F Y i j) X=JH F X a i j/radius X := by
  apply (eq_div_iff (radius_pos hX).ne').2
  rw [mul_comm,(Hfield_jet F hX a i j).derivative]

private theorem kCoord_partial (F : Profile) {X : Vec3} (hX : X≠0) (a i j : Fin 3) :
    pderiv3 a (fun Y=>F.kCoord Y i j) X=
      (lfun F X)^2*(2*qfun F X a*Hfield F X i j+JH F X a i j/radius X) := by
  have J := ((lfun_jet F hX a).pow 2).mul (Hfield_jet F hX a i j)
  have H := J.derivative
  have he : (fun Y=>F.kCoord Y i j)=(fun Y=>(lfun F Y)^2*Hfield F Y i j) := by
    funext Y; rfl
  rw [he]
  change radius X*pderiv3 a (fun Y=>(lfun F Y)^2*Hfield F Y i j) X=_ at H
  apply mul_left_cancel₀ (radius_pos hX).ne'
  rw [H]
  unfold qfun
  field_simp [(radius_pos hX).ne']
  ring

private theorem trace_partial (F : Profile) {X : Vec3} (hX : X≠0) (i : Fin 3) :
    pderiv3 i (covTrace3 F.gCoord F.kCoord) X =
      ∑ a:Fin 3,JH F X i a a/radius X := by
  have he : covTrace3 F.gCoord F.kCoord=ᶠ[𝓝 X]
      (fun Y=>∑ a:Fin 3,Hfield F Y a a) :=
    eventually_of_mem ((isClosed_singleton : IsClosed ({0}:Set Vec3)).isOpen_compl.mem_nhds (by simpa using hX))
      (fun Y hY=>trace_eq (Hfield F) (lfun_pos F hY).ne')
  rw [pderiv3_eq_of_eventuallyEq he]
  have hs : pderiv3 i (fun Y=>∑ a:Fin 3,Hfield F Y a a) X=
      ∑ a:Fin 3,pderiv3 i (fun Y=>Hfield F Y a a) X := by
    exact pderiv3_sum (f:=fun a Y=>Hfield F Y a a) Finset.univ
      (fun a _=>(Hfield_jet F hX i a a).differentiable) i
  rw [hs]
  simp_rw [Hfield_partial F hX]

private theorem hamiltonian_exact (F : Profile) {X : Vec3} (hX : X≠0)
    (hsol : F.SolvesAt (tau X)) :
    scalarCurvature3 F.gCoord X+(covTrace3 F.gCoord F.kCoord X)^2-
      covNormSq3 F.gCoord F.kCoord X=0 := by
  have hn:=normal_unit hX
  have hb:=angular_norm_sq hX
  have hnb:=angular_orthogonal hX
  rw [scalar_exact F hX,trace_eq (Hfield F) (lfun_pos F hX).ne',
    norm_sq_eq (Hfield F) (lfun_pos F hX).ne']
  simp_rw [Hfield]
  rw [Hmat_trace hn hnb hb,Hmat_norm_sq hn hnb hb]
  have hpol := hamiltonian_algebra (F.v (tau X)) (F.P (tau X))
    (F.T (tau X)) (F.rho (tau X)) (polar X)
  dsimp only at hpol
  change _+(_)^2-_=0
  rw [hsol.1.deriv]
  have hs := scalar_numerator (F.r (tau X)) (F.p (tau X)) (F.v (tau X))
    (F.P (tau X)) (F.T (tau X)) (F.rho (tau X))
  have hr : F.r (tau X)≠0 := (F.r_pos _).ne'
  simp only [K0,H0,A0,A2,E0,E2,S2,V] at *
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  field_simp [hr]
  nlinarith [hpol,hs]


private theorem momentum_exact (F : Profile) {X : Vec3} (hX : X≠0)
    (hsol : F.SolvesAt (tau X)) (i : Fin 3) :
    covDiv3 F.gCoord F.kCoord X i-pderiv3 i (covTrace3 F.gCoord F.kCoord) X=0 := by
  let t:=tau X
  let s:=radius X
  let θ:=polar X
  let n:=normal X
  let b:=angular X
  let k:=K0 F X
  let h:=H0 F X
  let Vt:=V F t
  let St:=S2 F t
  let kd:=Kdot F X
  let hd:=Hdot F X
  let Vd:=deriv (V F) t
  let Sd:=deriv (S2 F) t
  let p:=F.p t
  have hs : s≠0 := (radius_pos hX).ne'
  have hn : ∑ a:Fin 3,(n a)^2=1 := normal_unit hX
  have hnb : ∑ a:Fin 3,n a*b a=0 := angular_orthogonal hX
  have hb : ∑ a:Fin 3,(b a)^2=1-θ^2 := angular_norm_sq hX
  have hsym (a j : Fin 3) : Hfield F X a j=Hfield F X j a :=
    Hmat_symm _ _ _ _ _ _ _ _ _
  have hm := momentum_eq (lfun_pos F hX).ne' (Hfield F) hsym
    (qfun F X) (fun a j k=>JH F X a j k/radius X)
    (gamma_eq F hX) (kCoord_partial F hX) (trace_partial F hX) i
  change covDiv3 F.gCoord F.kCoord X i-pderiv3 i (covTrace3 F.gCoord F.kCoord) X=
      _ at hm
  rw [hm]
  have hdiv : (∑ a:Fin 3,JH F X a a i/radius X)=
      ((-kd+2*k-2*h+Vt*(1-3*θ^2)+St*(1-θ^2))*n i+
        (2*E2 F t-Vd+3*Vt+3*St)*θ*b i)/s := by
    rw [←Finset.sum_div]
    exact congrArg (fun v:ℝ=>v/s)
      (Hjet_div hn hnb hb k h Vt St kd hd Vd Sd (A2 F t) (E2 F t) i)
  have htrace : (∑ a:Fin 3,JH F X i a a/radius X)=
      ((-kd-2*hd+Sd*(1-θ^2))*n i+2*(A2 F t+2*E2 F t+St)*θ*b i)/s := by
    rw [←Finset.sum_div]
    exact congrArg (fun v:ℝ=>v/s)
      (Hjet_trace hn hnb hb k h Vt St kd hd Vd Sd (A2 F t) (E2 F t) i)
  have hsum : (∑ a:Fin 3,qfun F X a*Hfield F X a i)=
      -(p+1)/s*(k*n i+Vt*θ*b i) := by
    have hs' : (∑ a:Fin 3,qfun F X a*Hfield F X a i)=
        -(p+1)/s*(∑ a:Fin 3,n a*Hfield F X a i) := by
      simp [qfun,p,n,t,s,Fin.sum_univ_three]
      ring
    rw [hs']
    congr 1
    exact Hmat_contraction hn hnb θ k h Vt St i
  have htr : (∑ a:Fin 3,Hfield F X a a)=k+2*h-St*(1-θ^2) :=
    Hmat_trace hn hnb hb k h Vt St
  rw [hdiv,htrace,hsum,htr]
  change _- _+3*_-qfun F X i*_=0
  have hq : qfun F X i=-(p+1)*n i/s := rfl
  rw [hq]
  let vr:=amplitudeRate p (F.v t) (F.T t) (F.rho t)
  let Pr:=piRate p (F.P t) (F.T t) (F.rho t)
  let Tr:=torsionRate p (F.T t) (F.rho t)
  have hvd : HasDerivAt F.v vr t := hsol.2.1
  have hPd : HasDerivAt F.P Pr t := hsol.2.2.1
  have hTd : HasDerivAt F.T Tr t := hsol.2.2.2
  have hVd : Vd=vr*F.T t+F.v t*Tr :=
    (hvd.mul hTd).deriv
  have hE : 2*h-St*(1-θ^2)=F.v t*(F.P t-1)+F.v t*θ^2 := by
    unfold h St H0 S2 E0 E2 angular₀ angular₂ angularRank
    ring
  have hEd : 2*hd-Sd*(1-θ^2)=vr*(F.P t-1)+F.v t*Pr+vr*θ^2 := by
    have he : (fun z=>2*(E0 F z+E2 F z*θ^2)-S2 F z*(1-θ^2))=
        (fun z=>F.v z*(F.P z-1)+F.v z*θ^2) := by
      funext z
      unfold E0 E2 S2 angular₀ angular₂ angularRank
      ring
    have hE0 := ((E0_smooth F).differentiable (by simp) t).hasDerivAt
    have hE2 := ((E2_smooth F).differentiable (by simp) t).hasDerivAt
    have hS2 := ((S2_smooth F).differentiable (by simp) t).hasDerivAt
    have hleft := ((hE0.add (hE2.mul_const (θ^2))).const_mul 2).sub (hS2.mul_const (1-θ^2))
    have hright := (hvd.mul (hPd.sub_const 1)).add (hvd.mul_const (θ^2))
    rw [he] at hleft
    exact hleft.unique hright
  have hrad0 := momentum_radial₀ p (F.v t) (F.P t) (F.T t) (F.rho t)
  have hrad2 := momentum_radial₂ p (F.v t) (F.T t) (F.rho t)
  have hang := momentum_angular p (F.v t) (F.T t) (F.rho t)
  have hR :
      2*hd-Sd*(1-θ^2)-p*(2*k-2*h+St*(1-θ^2))+Vt*(1-3*θ^2)=0 := by
    rw [hEd,show 2*k-2*h+St*(1-θ^2)=2*k-(2*h-St*(1-θ^2)) by ring,hE]
    have h0 : vr*(F.P t-1)+F.v t*Pr-p*(2*A0 F t-F.v t*(F.P t-1))+Vt=0 := by
      unfold vr Pr A0 Vt V
      linarith [hrad0]
    have h2 : vr-p*(2*A2 F t-F.v t)-3*Vt=0 := by
      unfold vr A2 Vt V
      linarith [hrad2]
    have he : k=A0 F t+A2 F t*θ^2 := rfl
    rw [he]
    linear_combination h0+θ^2*h2
  have hA :
      -Vd-3*p*Vt-2*A2 F t-2*E2 F t+St=0 := by
    rw [hVd]
    unfold Vt V A2 E2 St S2 radial₂ angular₂ angularRank vr Tr
    linarith [hang]
  apply mul_left_cancel₀ hs
  field_simp [hs]
  linear_combination n i*hR+θ*b i*hA

/-- Actual coordinate vacuum equations in the conformal Cartesian chart
through the throat, with no division by radial velocity. -/
private theorem vacuum_constraints_at (F : Profile) {X : Vec3} (hX : X≠0)
    (hsol : F.SolvesAt (tau X)) :
    (F.gCoord X).PosDef ∧ (F.kCoord X).IsSymm ∧
      scalarCurvature3 F.gCoord X+(covTrace3 F.gCoord F.kCoord X)^2-
        covNormSq3 F.gCoord F.kCoord X=0 ∧
      ∀ i:Fin 3,covDiv3 F.gCoord F.kCoord X i-
        pderiv3 i (covTrace3 F.gCoord F.kCoord) X=0 := by
  refine ⟨posDef_smul Matrix.PosDef.one (sq_pos_of_pos (lfun_pos F hX)),?_,
    hamiltonian_exact F hX hsol,momentum_exact F hX hsol⟩
  ext i j
  change (lfun F X)^2*Hfield F X j i=(lfun F X)^2*Hfield F X i j
  rw [Hmat_symm]

end ProfileGeometry


section EntranceReconstruction

open BounceInterval ProfileGeometry

/-- The controlled feedback is exactly the original polynomial
system, with the positive amplitude sign of the locked Kasner collar.
The square roots occur only in construction of the freely chosen
control and a positive amplitude, never as division by p. -/
private theorem feedback_polynomial
    (r p pd x P z v : ℝ) (hP : 0<P) (hz : 0<z)
    (hv : r^2*v^2*P^2=576*z) (hR : 0≤feedbackRad p pd x P z) :
    let ρ := Real.sqrt (feedbackRad p pd x P z)
    velocityRate r p v P (-x) ρ=pd ∧
    amplitudeRate p v (-x) ρ =
      v*(feedbackZ p pd x P z/(2*z)-feedbackP p pd x P z/P-p) ∧
    piRate p P (-x) ρ=feedbackP p pd x P z ∧
    torsionRate p (-x) ρ= -feedbackX p pd x P z := by
  dsimp only
  let ρ:=Real.sqrt (feedbackRad p pd x P z)
  let K:=2*pd+p*p-1
  let d:=K/(576*z)
  have hr : ρ^2=x^2*(1-1/P)-d := by
    unfold ρ
    rw [Real.sq_sqrt hR]
    unfold feedbackRad d K
    ring
  have hpφ : P*(x^2-ρ^2)-x^2=P*d := by
    rw [hr]
    field_simp [hP.ne']
    ring
  have hzd : feedbackZ p pd x P z/(2*z)=2*p*d-p/2-2*x/P := by
    unfold feedbackZ d K
    field_simp [hP.ne',hz.ne']
    ring
  have hPd : feedbackP p pd x P z/P =
      2*p*x^2/P+4*p*d+3*x-2*x/P := by
    unfold feedbackP d K
    field_simp [hP.ne',hz.ne']
    ring
  refine ⟨?_,?_,?_,?_⟩
  · change velocityRate r p v P (-x) ρ=pd
    unfold velocityRate
    rw [neg_sq,hpφ]
    calc
      _=(1-p^2+(r^2*v^2*P^2)*d)/2 := by ring
      _=pd := by
        rw [hv]
        unfold d K
        field_simp [hz.ne']
        ring
  · rw [hzd,hPd]
    change amplitudeRate p v (-x) ρ=_
    unfold amplitudeRate
    rw [neg_sq,hr]
    ring
  · change piRate p P (-x) ρ=_
    unfold piRate feedbackP
    rw [neg_sq,hr]
    unfold d K
    field_simp [hP.ne',hz.ne']
    ring
  · change torsionRate p (-x) ρ=_
    unfold torsionRate feedbackX
    change _= -(p*x*(2*(x*x)/P+2*d-3/2)+3*(x*x)-2*(x*x)/P-2*d-4*ρ+1/2)
    rw [neg_sq,hr]
    ring

private def bounceProfile (y : ℝ→Vec3) (hy : ContDiff ℝ ∞ y) : Profile where
  p:=prescribedP
  v:=fun t=>24*Real.sqrt (safeZ (y t))/(safeP (y t)*(6*Real.exp (primitive prescribedP t)))
  P:=fun t=>safeP (y t)
  T:=fun t=>-y t 0
  rho:=fun t=>safeRho t (y t)
  p_smooth:=prescribedP_smooth
  v_smooth:=by
    have hz := safeZ_smooth.comp hy
    have hs := hz.sqrt (fun t=>(safeZ_pos (y t)).ne')
    have hp := safeP_smooth.comp hy
    have hr : ContDiff ℝ ∞ (fun t=>6*Real.exp (primitive prescribedP t)) :=
      contDiff_const.mul (Real.contDiff_exp.comp (primitive_smooth prescribedP_smooth))
    exact (contDiff_const.mul hs).div (hp.mul hr) (fun t=>mul_ne_zero (safeP_pos _).ne' (by positivity))
  P_smooth:=safeP_smooth.comp hy
  T_smooth:=((coord3 0).contDiff.comp hy).neg
  rho_smooth:=safeRho_smooth.comp (contDiff_id.prodMk hy)

private theorem bounceProfile_solvesAt (y : ℝ→Vec3) (hy : ContDiff ℝ ∞ y)
    {t : ℝ} (hd : HasDerivAt y (trueFeedback t (y t)) t)
    (hP : (13/10:ℝ)≤y t 1) (hz : (9/20:ℝ)≤y t 2)
    (hrad : (21/100:ℝ)≤feedbackRad (prescribedP t) (prescribedPD t) (y t 0) (y t 1) (y t 2)) :
    (bounceProfile y hy).SolvesAt t := by
  let F:=bounceProfile y hy
  let p:=prescribedP t
  let pd:=prescribedPD t
  let x:=y t 0
  let P:=y t 1
  let z:=y t 2
  let r:=F.r t
  have hP0 : 0<P := by linarith
  have hz0 : 0<z := by linarith
  have hr0 : 0<r := F.r_pos t
  have hs0 : 0<Real.sqrt z := Real.sqrt_pos.2 hz0
  have hPc : F.P t=P := regularize_eq (by norm_num) (by linarith)
  have hZc : safeZ (y t)=z := regularize_eq (by norm_num) (by linarith)
  have hρc : F.rho t=Real.sqrt (feedbackRad p pd x P z) := by
    change safeRho t (y t)=_
    unfold safeRho safeD feedbackRad
    rw [show safeP (y t)=P from hPc,hZc]
    simp only [pow_two]
    congr 1
    apply regularize_eq (by norm_num)
    simp only [pow_two] at hrad
    linarith
  have hv : F.v t=24*Real.sqrt z/(P*r) := by
    change 24*Real.sqrt (safeZ (y t))/(safeP (y t)*r)=_
    rw [show safeP (y t)=P from hPc,hZc]
  have hv2 : r^2*(F.v t)^2*P^2=576*z := by
    rw [hv]
    field_simp [hr0.ne',hP0.ne']
    nlinarith [Real.sq_sqrt hz0.le]
  have hdx : HasDerivAt (fun s=>y s 0) (feedbackX p pd x P z) t := by
    simpa [trueFeedback,p,pd,x,P,z] using (coord3 0).hasFDerivAt.comp_hasDerivAt t hd
  have hdP : HasDerivAt (fun s=>y s 1) (feedbackP p pd x P z) t := by
    simpa [trueFeedback,p,pd,x,P,z] using (coord3 1).hasFDerivAt.comp_hasDerivAt t hd
  have hdz : HasDerivAt (fun s=>y s 2) (feedbackZ p pd x P z) t := by
    simpa [trueFeedback,p,pd,x,P,z] using (coord3 2).hasFDerivAt.comp_hasDerivAt t hd
  have hPa : (fun u=>safeP (y u))=ᶠ[𝓝 t] (fun u=>y u 1) := by
    have hc := (coord3 1).continuous.comp hy.continuous
    filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds (show (1:ℝ)<y t 1 by linarith))] with u hu
    exact regularize_eq (by norm_num) (by linarith)
  have hZa : (fun u=>safeZ (y u))=ᶠ[𝓝 t] (fun u=>y u 2) := by
    have hc := (coord3 2).continuous.comp hy.continuous
    filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds (show (2/5:ℝ)<y t 2 by linarith))] with u hu
    exact regularize_eq (by norm_num) (by linarith)
  have hPd : HasDerivAt F.P (feedbackP p pd x P z) t :=
    hdP.congr_of_eventuallyEq hPa
  have hZd : HasDerivAt (fun u=>safeZ (y u)) (feedbackZ p pd x P z) t :=
    hdz.congr_of_eventuallyEq hZa
  have hvd : HasDerivAt F.v
      (F.v t*(feedbackZ p pd x P z/(2*z)-feedbackP p pd x P z/P-p)) t := by
    have hden := hPd.mul (F.r_deriv t)
    have hnum := (hZd.sqrt (safeZ_pos (y t)).ne').const_mul 24
    have hV := hnum.div hden (mul_ne_zero (by rw [hPc]; exact hP0.ne') hr0.ne')
    convert hV using 1
    rw [hv,hPc,hZc]
    change _=_
    field_simp [hP0.ne',hr0.ne',hz0.ne',hs0.ne']
    nlinarith [Real.sq_sqrt hz0.le]
  have halg := feedback_polynomial r p pd x P z (F.v t) hP0 hz0 hv2 (by linarith [hrad])
  dsimp only at halg
  refine ⟨?_,?_,?_,?_⟩
  · change HasDerivAt prescribedP (velocityRate r p (F.v t) (F.P t) (-x) (F.rho t)) t
    rw [hPc,hρc,halg.1]
    exact prescribedP_deriv t
  · change HasDerivAt F.v (amplitudeRate p (F.v t) (-x) (F.rho t)) t
    rw [hρc,halg.2.1]
    exact hvd
  · change HasDerivAt F.P (piRate p (F.P t) (-x) (F.rho t)) t
    rw [hPc,hρc,halg.2.2.1]
    exact hPd
  · change HasDerivAt (fun u=>-y u 0) (torsionRate p (-x) (F.rho t)) t
    rw [hρc,halg.2.2.2]
    exact hdx.neg

end EntranceReconstruction


namespace EntranceReconstruction

private theorem mkVec3_derivative {f₀ f₁ f₂ : ℝ→ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s=>mkVec3 (f₀ s) (f₁ s) (f₂ s)) (mkVec3 d₀ d₁ d₂) t :=
  ((h₀.smul_const (basisVec3' 0)).add (h₁.smul_const (basisVec3' 1))).add
    (h₂.smul_const (basisVec3' 2))

private def kasnerState (t : ℝ) : Vec3 := mkVec3 1 (4/3) (Real.exp (-2*t))

private theorem kasnerState_smooth : ContDiff ℝ ∞ kasnerState :=
  contDiff_mkVec3 contDiff_const contDiff_const
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private theorem prescribedPD_left {t : ℝ} (ht : t≤0) : prescribedPD t=0 := by
  unfold prescribedPD
  rw [smoothH_zero ht,smoothH_zero (by linarith)]
  ring

private theorem kasnerState_eq_field {t : ℝ} (ht : t≤0)
    (hz : (2/5:ℝ)≤Real.exp (-2*t))
    (hnorm : ‖kasnerState t‖^2≤15) :
    clampedFeedback t (kasnerState t)=mkVec3 0 0 (-2*Real.exp (-2*t)) := by
  have hP : safeP (kasnerState t)=(4/3:ℝ) := by
    unfold safeP kasnerState
    rw [mkVec3_one]
    exact regularize_eq (by norm_num) (by norm_num)
  have hZ : safeZ (kasnerState t)=Real.exp (-2*t) := by
    unfold safeZ kasnerState
    rw [mkVec3_two]
    exact regularize_eq (by norm_num) (by linarith)
  have hD : safeD t (kasnerState t)=0 := by
    unfold safeD
    rw [prescribedP_left ht,prescribedPD_left ht]
    norm_num
  have hR : safeRho t (kasnerState t)=1/2 := by
    unfold safeRho
    rw [hP,hD]
    simp only [kasnerState,mkVec3_zero]
    have h : (1:ℝ)^2*(1-1/(4/3))-0=1/4 := by norm_num
    rw [h,regularize_eq (by norm_num) (by norm_num)]
    rw [show (1/4:ℝ)=(1/2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  unfold clampedFeedback
  rw [cut_eq_one hnorm,one_smul,prescribedP_left ht,prescribedPD_left ht,hP,hZ,hD,hR]
  simp only [kasnerState,mkVec3_zero]
  congr <;> ring

private theorem kasnerState_ode {t : ℝ} (ht : t≤0)
    (hz : (2/5:ℝ)≤Real.exp (-2*t)) (hnorm : ‖kasnerState t‖^2≤15) :
    HasDerivAt kasnerState (clampedFeedback t (kasnerState t)) t := by
  rw [kasnerState_eq_field ht hz hnorm]
  convert mkVec3_derivative (hasDerivAt_const t (1:ℝ)) (hasDerivAt_const t (4/3:ℝ))
    (((hasDerivAt_id t).const_mul (-2)).exp) using 1
  congr 1
  ring

private theorem kasner_overlap {y : ℝ→Vec3} (hy0 : y 0=mkVec3 1 (4/3) 1)
    (hyd : ∀ t,HasDerivAt y (clampedFeedback t (y t)) t) :
    ∃ ε>0, ε≤1/100 ∧ EqOn y kasnerState (Icc (-ε) 0) := by
  have hnear : {t : ℝ | (2/5:ℝ)<Real.exp (-2*t) ∧ ‖kasnerState t‖^2<15}∈𝓝 0 := by
    apply ((isOpen_lt continuous_const (Real.continuous_exp.comp (continuous_const.mul continuous_id))).inter
      (isOpen_lt (kasnerState_smooth.continuous.norm.pow 2) continuous_const)).mem_nhds
    constructor
    · norm_num
    · rw [EuclideanSpace.norm_sq_eq]
      simp [kasnerState,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
      norm_num
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  let ε:=min (δ/2) (1/100)
  have hε : 0<ε := lt_min (by linarith) (by norm_num)
  have hε₁ : ε≤1/100 := min_le_right _ _
  have hε₂ : ε<δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hgood : ∀ t∈Icc (-ε) 0, (2/5:ℝ)≤Real.exp (-2*t) ∧ ‖kasnerState t‖^2≤15 := by
    intro t ht
    have hball : t∈Metric.ball 0 δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonpos ht.2]
      linarith [ht.1,hε₂]
    exact ⟨(hsub hball).1.le,(hsub hball).2.le⟩
  obtain ⟨_,L,_,hL⟩ := finite_slab_bounds clampedFeedback clampedFeedback_smooth
    4 (by norm_num) clampedFeedback_zero 1
  refine ⟨ε,hε,hε₁,?_⟩
  apply ODE_solution_unique_of_mem_Icc_left (v:=clampedFeedback) (s:=fun _=>univ) (K:=L)
  · intro t ht
    have hI : t∈Icc (-(1:ℝ)) 1 := by constructor <;> linarith [ht.1,ht.2,hε₁]
    exact (hL t (by simpa using hI)).lipschitzOnWith
  · exact fun t ht=>(hyd t).continuousAt.continuousWithinAt
  · exact fun t ht=>(hyd t).hasDerivWithinAt
  · intro t ht; trivial
  · exact kasnerState_smooth.continuous.continuousOn
  · intro t ht
    have H := hgood t ⟨ht.1.le,ht.2⟩
    exact (kasnerState_ode ht.2 H.1 H.2).hasDerivWithinAt
  · intro t ht; trivial
  · rw [hy0]
    simp [kasnerState]

private theorem primitive_prescribedP_left {t : ℝ} (ht : t≤0) :
    primitive prescribedP t= -t := by
  unfold primitive
  have h : (∫ u in (0:ℝ)..t,prescribedP u)=∫ u in (0:ℝ)..t,(-1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge ht]
    intro u hu
    exact prescribedP_left hu.2
  rw [h,intervalIntegral.integral_const]
  simp

private theorem bounce_kasner_data (y : ℝ→Vec3) (hy : ContDiff ℝ ∞ y)
    (hy0 : y 0=mkVec3 1 (4/3) 1) (hyd : ∀ t,HasDerivAt y (clampedFeedback t (y t)) t) :
    ∃ ε>0, ε≤1/100 ∧ ∀ t∈Icc (-ε) 0,
      let F:=bounceProfile y hy
      F.p t= -1 ∧ F.r t=6*Real.exp (-t) ∧ F.v t=3 ∧
      F.P t=4/3 ∧ F.T t= -1 ∧ F.rho t=1/2 := by
  obtain ⟨ε,hε,hε₁,hEq⟩ := kasner_overlap hy0 hyd
  refine ⟨ε,hε,hε₁,?_⟩
  intro t ht
  dsimp only
  have hp := prescribedP_left ht.2
  have hpd := prescribedPD_left ht.2
  have he := hEq ht
  have hP : safeP (y t)=4/3 := by
    rw [he]; unfold safeP kasnerState; rw [mkVec3_one]; exact regularize_eq (by norm_num) (by norm_num)
  have hz : safeZ (y t)=Real.exp (-2*t) := by
    rw [he]; unfold safeZ kasnerState; rw [mkVec3_two]
    exact regularize_eq (by norm_num) (by linarith [Real.one_le_exp (by linarith [ht.2] : 0≤ -2*t)])
  have hD : safeD t (y t)=0 := by unfold safeD; rw [hp,hpd]; norm_num
  have hρ : safeRho t (y t)=1/2 := by
    unfold safeRho
    rw [hP,hD,he]
    simp only [kasnerState,mkVec3_zero]
    rw [show (1:ℝ)^2*(1-1/(4/3))-0=1/4 by norm_num,
      regularize_eq (by norm_num) (by norm_num),show (1/4:ℝ)=(1/2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hr : (bounceProfile y hy).r t=6*Real.exp (-t) := by
    unfold Profile.r bounceProfile
    rw [primitive_prescribedP_left ht.2]
  refine ⟨hp,hr,?_,hP,?_,hρ⟩
  · change 24*Real.sqrt (safeZ (y t))/(safeP (y t)*(6*Real.exp (primitive prescribedP t)))=3
    rw [hP,hz,primitive_prescribedP_left ht.2,
      show -2*t=(-t)+(-t) by ring,Real.exp_add,←sq,Real.sqrt_sq (Real.exp_pos _).le]
    field_simp [(Real.exp_pos _).ne']
    norm_num
  · change -y t 0= -1
    rw [he]; simp [kasnerState]

end EntranceReconstruction
end ExteriorODE

end TruthMines.Results.CompactPastVacuumCauchyHorizon
