module

public import TruthMines.Results.CompactPastVacuumCauchyHorizon.ExteriorBounceCertificate
import TruthMines.Results.CompactPastVacuumCauchyHorizon.AutomaticCompleteness
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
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
open scoped Manifold ContDiff BigOperators NNReal InnerProductSpace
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
  let y : ℝ→V := fun t=>Y (Nat.ceil |t| +1) t
  have hy_eq {n : ℕ} {t : ℝ} (ht : t∈Icc (-((n+1:ℕ):ℝ)) ((n+1:ℕ):ℝ)) :
      y t=Y n t := by
    dsimp [y]
    set m := Nat.ceil |t| +1
    rcases le_total m n with hm | hm
    · have ht' : |t| ≤((m+1:ℕ):ℝ) := by
        have hc := Nat.le_ceil |t|
        dsimp [m]; push_cast; linarith
      exact hYe hm (abs_le.mp ht')
    · exact (hYe hm ht).symm
  have hd (t : ℝ) : HasDerivAt y (F t (y t)) t := by
    let n := Nat.ceil |t| +1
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
    have hdist : |y c i-y a i| ≤V i*(c-a) := by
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

private def rawSafeRad (t : ℝ) (Y : Vec3) : ℝ :=
  (Y 0)^2*(1-1/safeP Y)-safeD t Y

private theorem rawSafeRad_smooth : ContDiff ℝ ∞ (Function.uncurry rawSafeRad) := by
  have hx : ContDiff ℝ ∞ (fun z : ℝ×Vec3=>z.2 0) := (coord3 0).contDiff.comp contDiff_snd
  have hi : ContDiff ℝ ∞ (fun z : ℝ×Vec3=>1/safeP z.2) :=
    contDiff_const.div (safeP_smooth.comp contDiff_snd) (fun z=>(safeP_pos z.2).ne')
  exact ((hx.pow 2).mul (contDiff_const.sub hi)).sub safeD_smooth

private theorem rawSafeRad_eq (t : ℝ) (Y : Vec3)
    (hP : (1:ℝ)≤Y 1) (hz : (2/5:ℝ)≤Y 2) :
    rawSafeRad t Y=feedbackRad (prescribedP t) (prescribedPD t) (Y 0) (Y 1) (Y 2) := by
  unfold rawSafeRad safeD feedbackRad
  rw [show safeP Y=Y 1 from regularize_eq (by norm_num) (by linarith),
    show safeZ Y=Y 2 from regularize_eq (by norm_num) (by linarith)]
  ring

private theorem clampedFeedback_eq_of_safe (t : ℝ) (Y : Vec3)
    (hP : (1:ℝ)≤Y 1) (hz : (2/5:ℝ)≤Y 2)
    (hr : (1/5:ℝ)≤rawSafeRad t Y) (hn : ‖Y‖^2≤15) :
    clampedFeedback t Y=trueFeedback t Y := by
  have hP0 : safeP Y=Y 1 := regularize_eq (by norm_num) (by linarith)
  have hz0 : safeZ Y=Y 2 := regularize_eq (by norm_num) (by linarith)
  have hρ : safeRho t Y=Real.sqrt (feedbackRad (prescribedP t) (prescribedPD t) (Y 0) (Y 1) (Y 2)) := by
    change Real.sqrt (regularize (1/10) (rawSafeRad t Y))=_
    rw [regularize_eq (by norm_num) (by linarith),rawSafeRad_eq t Y hP hz]
  unfold clampedFeedback trueFeedback feedbackX feedbackP feedbackZ
  rw [cut_eq_one hn,one_smul,hP0,hz0,hρ]
  unfold safeD
  rw [hz0]
  simp only [pow_two]

private theorem extends_at (y : ℝ→Vec3) (hy : ContDiff ℝ ∞ y)
    {t : ℝ} (htP : 1<y t 1) (htZ : 2/5<y t 2) (htR : 1/5<rawSafeRad t (y t))
    (htN : ‖y t‖^2<15) :
    ∃ e>0, ∀ s∈Ioo (t-e) (t+e), 1<y s 1 ∧ 2/5<y s 2 ∧
      1/5<rawSafeRad s (y s) ∧ ‖y s‖^2<15 := by
  have hp : Continuous (fun s=>y s 1) := (coord3 1).continuous.comp hy.continuous
  have hz : Continuous (fun s=>y s 2) := (coord3 2).continuous.comp hy.continuous
  have hr : Continuous (fun s=>rawSafeRad s (y s)) :=
    rawSafeRad_smooth.continuous.comp (continuous_id.prodMk hy.continuous)
  have hN : Continuous (fun s=>‖y s‖^2) := hy.continuous.norm.pow 2
  have hopen : IsOpen {s:ℝ | 1<y s 1 ∧ 2/5<y s 2 ∧
      1/5<rawSafeRad s (y s) ∧ ‖y s‖^2<15} :=
    (isOpen_lt continuous_const hp).inter ((isOpen_lt continuous_const hz).inter
      ((isOpen_lt continuous_const hr).inter (isOpen_lt hN continuous_const)))
  have hmem := hopen.mem_nhds (show t∈{s:ℝ | 1<y s 1 ∧ 2/5<y s 2 ∧
      1/5<rawSafeRad s (y s) ∧ ‖y s‖^2<15} from ⟨htP,htZ,htR,htN⟩)
  obtain ⟨e,he,hsub⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨e,he,?_⟩
  intro s hs
  apply hsub
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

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
    have hh := intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
      (hk.intervalIntegrable (0:ℝ) a) (hk.intervalIntegrable a b)
    linarith
  change f b*Real.exp (-I b)=f a at e
  rw [← hI,← e,mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]


private theorem scalar_exp_forced_bound {f : ℝ→ℝ} {a b C : ℝ}
    (_ha : 0<a) (hab : a<b) (hC : 0≤C)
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
      · rfl
      · simp only [id_eq,mul_one]
        field_simp [hba.ne']
        ring
    · have hm := mul_le_mul_of_nonneg_right hd₂ (Real.exp_pos (a*s)).le
      rw [mul_assoc,mul_comm (Real.exp (-b*s)),hE] at hm
      linarith
  have hmono : AntitoneOn G (Icc (0:ℝ) t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · intro s hs
      obtain ⟨d,hd,hd'⟩ := hG s hs.1
      exact hd.continuousAt.continuousWithinAt
    · intro s hs
      have hs' : s∈Icc (0:ℝ) t := interior_subset hs
      obtain ⟨d,hd,_⟩ := hG s hs'.1
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s∈Icc (0:ℝ) t := interior_subset hs
      obtain ⟨d,hd,hd'⟩ := hG s hs'.1
      rw [hd.deriv]
      exact hd'
  have h := hmono (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  have hterm : 0≤C/(b-a)*Real.exp (-(b-a)*t) := by positivity
  have H : f t*Real.exp (a*t)≤f 0+C/(b-a) := by
    dsimp [G] at h
    simp only [mul_zero,Real.exp_zero,mul_one] at h
    linarith
  have hExp : (f 0+C/(b-a))*Real.exp (-a*t)=(f 0+C/(b-a))/Real.exp (a*t) := by
    rw [show -a*t=-(a*t) by ring,Real.exp_neg]
    exact (div_eq_mul_inv _ _).symm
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
      simpa only [Function.comp_def,neg_div,id_eq] using h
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
  by_contra H
  have hxlarge (s : ℝ) (hst : b≤s) : (1/5:ℝ)≤Y s 0 :=
    le_of_not_gt (fun hh=>H ⟨s,(le_max_right a _).trans hst,hh,(hdec s hst).1,(hdec s hst).2⟩)
  let F : ℝ→ℝ := fun s=>Y s 0+(2/5)*s
  have hF (s : ℝ) (hst : s∈Icc b (b+4)) :
      HasDerivAt F (zeroX (Y s 0) (Y s 1)+2/5) s := by
    have h := coordinate_solution hd 0 s (hb0.trans hst.1)
    have h' : HasDerivAt (fun s=>Y s 0) (zeroX (Y s 0) (Y s 1)) s := by simpa [field] using h
    convert h'.add ((hasDerivAt_id s).const_mul (2/5:ℝ)) using 1 <;> first | rfl | ring
  have hnonpos (s : ℝ) (hst : s∈Icc b (b+4)) : zeroX (Y s 0) (Y s 1)+2/5≤0 := by
    have h := region_closed (hr s (hb0.trans hst.1))
    have he := (hdec s hst.1).1
    have hn := zeroX_small_u ⟨hxlarge s hst.1,h.2.1⟩
      ⟨h.2.2.1,(he.le.trans (min_le_right _ _))⟩
    linarith
  have hmono : AntitoneOn F (Icc b (b+4)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s hst=>(hF s hst).continuousAt.continuousWithinAt)
    · intro s hst
      exact (hF s (interior_subset hst)).differentiableAt.differentiableWithinAt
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

private theorem B_bounds {u : ℝ} (hu : u∈Icc 0 uMax) : |B u| ≤3/4 := by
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
    (hε : ε≤δ) (hP : |p-1| ≤ε) (hH : |h| ≤ε) (hx : x∈Icc (wall u) (1/2)) :
    |rad u h p x-baseRad u x| ≤2*ε := by
  have hδ : 0≤ε := (abs_nonneg (p-1)).trans hP
  have hδ' : ε<1/2 := hε.trans_lt (by norm_num [δ])
  have hP' := abs_le.mp hP
  have hp : 1/2<p := by linarith
  have hp0 : 0<p := by linarith
  have him : |1/p-1| ≤2*ε := by
    rw [show 1/p-1=-(p-1)/p by field_simp [hp0.ne']; ring,abs_div,abs_neg,abs_of_pos hp0]
    exact (div_le_iff₀ hp0).2 (le_trans hP (by nlinarith [mul_nonneg hδ (show 0≤2*p-1 by linarith)]))
  have hx0 : 0≤x := (wall_spec hu).1.le.trans hx.1
  have hB := B_bounds hu
  have h₁ : |B u*x*(1/p-1)| ≤(3/4)*(1/2)*(2*ε) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hx0]
    exact mul_le_mul
      (mul_le_mul hB hx.2 hx0 (by norm_num))
      him (abs_nonneg _) (by positivity)
  have h₂ : |h/(4*p)| ≤ε/2 := by
    rw [abs_div,abs_of_pos (show 0<4*p by positivity)]
    apply (div_le_iff₀ (show 0<4*p by positivity)).2
    nlinarith [hH,mul_nonneg hδ (show 0≤2*p-1 by linarith)]
  have he : rad u h p x-baseRad u x=B u*x*(1/p-1)+h/(4*p) := by
    unfold rad baseRad
    field_simp [hp0.ne']
    ring
  rw [he]
  exact (abs_add_le ..).trans (by linarith)

private theorem rad_perturb {u h p x : ℝ} (hu : u∈Icc 0 uMax)
    (hP : |p-1| ≤δ) (hH : |h| ≤δ) (hx : x∈Icc (wall u) (1/2)) :
    |rad u h p x-baseRad u x| ≤2*δ := rad_perturb_of_bound hu le_rfl hP hH hx

private theorem rad_pos_in_region {u h p x : ℝ} (hu : u∈Icc 0 uMax)
    (hP : |p-1| ≤δ) (hH : |h| ≤δ) (hx : x∈Icc (wall u) (1/2)) :
    minRad/2≤rad u h p x := by
  have h := (abs_le.mp (rad_perturb hu hP hH hx)).1
  have hr := baseRad_lower hu hx.1
  unfold minRad δ at *
  linarith



private theorem sqrt_perturb_of_bound {u h p x ε : ℝ} (hu : u∈Icc 0 uMax)
    (hε : ε≤δ) (hP : |p-1| ≤ε) (hH : |h| ≤ε) (hx : x∈Icc (wall u) (1/2)) :
    |Real.sqrt (rad u h p x)-Real.sqrt (baseRad u x)| ≤2000*ε := by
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
  have hm : |a-b| *(a+b)≤2*ε := by
    rw [←abs_of_nonneg (show 0≤a+b by linarith),←abs_mul,show (a-b)*(a+b)=a^2-b^2 by ring,hasq,hbsq]
    exact rad_perturb_of_bound hu hε hP hH hx
  change |a-b| ≤2000*ε
  have hf := mul_le_mul_of_nonneg_left (show (1/1000:ℝ)≤a+b by linarith) (abs_nonneg (a-b))
  linarith

private theorem speed_perturb_of_bound {u h p x ε : ℝ} (hu : u∈Icc 0 uMax)
    (hε : ε≤δ) (hP : |p-1| ≤ε) (hH : |h| ≤ε) (hx : x∈Icc (wall u) (1/2)) :
    |speed u h p x-baseSpeed u x| ≤10000*ε := by
  have hδ : 0≤ε := (abs_nonneg (p-1)).trans hP
  have hδ' : ε<1/2 := hε.trans_lt (by norm_num [δ])
  have hp : 1/2<p := by linarith [(abs_le.mp hP).1]
  have hp0 : 0<p := by linarith
  have hInv : |1/p-1| ≤2*ε := by
    rw [show 1/p-1=-(p-1)/p by field_simp [hp0.ne']; ring,abs_div,abs_neg,abs_of_pos hp0]
    exact (div_le_iff₀ hp0).2 (le_trans hP (by nlinarith [mul_nonneg hδ (show 0≤2*p-1 by linarith)]))
  have hU := hu.2
  unfold uMax at hU
  have hx0 : 0≤x := (wall_spec hu).1.le.trans hx.1
  have huu : |u| ≤2 := by rw [abs_of_nonneg hu.1]; linarith
  have hxx : |x| ≤1/2 := by rw [abs_of_nonneg hx0]; exact hx.2
  have hxx3 : |x^3| ≤1/8 := by
    rw [abs_pow,show (1/8:ℝ)=(1/2)^3 by norm_num]
    exact pow_le_pow_left₀ (abs_nonneg x) hxx 3
  have hB := B_bounds hu
  have h4 : |3-2*u| ≤3 := by
    have h := hB
    unfold B at h
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)] at h
    linarith
  have H₁ : |(p-1)*u*x^3| ≤ε/4 := by
    rw [abs_mul,abs_mul]
    nlinarith only [mul_le_mul (mul_le_mul hP huu (abs_nonneg u) hδ)
      hxx3 (abs_nonneg _) (by positivity : 0≤ε*2)]
  have H₂ : |x*(3-2*u)/2*(1/p-1)| ≤(3/2)*ε := by
    rw [abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh : |x| * |3-2*u| /2≤3/4 := by
      have h := mul_le_mul hxx h4 (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2)
      linarith
    nlinarith only [mul_le_mul hh hInv (abs_nonneg _) (by norm_num : (0:ℝ)≤3/4)]
  have H₃ : |3*(p-1)*x/2| ≤(3/4)*ε := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<3)]
    nlinarith only [mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ)≤3))
      hxx (abs_nonneg x) (by positivity : 0≤3*ε)]
  have H₄ : |h/(2*p)| ≤ε := by
    rw [abs_div,abs_of_pos (show 0<2*p by positivity)]
    exact (div_le_iff₀ (show 0<2*p by positivity)).2 (hH.trans (by nlinarith [mul_nonneg hδ (show 0≤2*p-1 by linarith)]))
  have H₅ : |h*x/2| ≤ε/4 := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [mul_le_mul hH hxx (abs_nonneg _) hδ]
  have H₆ : |4*(Real.sqrt (rad u h p x)-Real.sqrt (baseRad u x))| ≤8000*ε := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
    nlinarith only [mul_le_mul_of_nonneg_left (sqrt_perturb_of_bound hu hε hP hH hx) (by norm_num : (0:ℝ)≤4)]
  have he : speed u h p x-baseSpeed u x=(p-1)*u*x^3+x*(3-2*u)/2*(1/p-1)
      -3*(p-1)*x/2+h/(2*p)-h*x/2-4*(Real.sqrt (rad u h p x)-Real.sqrt (baseRad u x)) := by
    unfold speed baseSpeed
    field_simp [hp0.ne']
    ring
  rw [he]
  have absSub (a b : ℝ) : |a-b| ≤|a| +|b| := by
    simpa using abs_sub_le a 0 b
  have H := absSub ((p-1)*u*x^3+x*(3-2*u)/2*(1/p-1)
      -3*(p-1)*x/2+h/(2*p)-h*x/2) (4*(Real.sqrt (rad u h p x)-Real.sqrt (baseRad u x)))
  have H' := absSub ((p-1)*u*x^3+x*(3-2*u)/2*(1/p-1)
      -3*(p-1)*x/2+h/(2*p)) (h*x/2)
  have H'' := abs_add_le ((p-1)*u*x^3+x*(3-2*u)/2*(1/p-1)
      -3*(p-1)*x/2) (h/(2*p))
  have H''' := absSub ((p-1)*u*x^3+x*(3-2*u)/2*(1/p-1)) (3*(p-1)*x/2)
  have H'''' := abs_add_le ((p-1)*u*x^3) (x*(3-2*u)/2*(1/p-1))
  linarith only [H,H',H'',H''',H'''',H₁,H₂,H₃,H₄,H₅,H₆,hδ]

private theorem speed_perturb {u h p x : ℝ} (hu : u∈Icc 0 uMax)
    (hP : |p-1| ≤δ) (hH : |h| ≤δ) (hx : x∈Icc (wall u) (1/2)) :
    |speed u h p x-baseSpeed u x| ≤10000*δ := speed_perturb_of_bound hu le_rfl hP hH hx

private theorem coefQ_neg {u h p x : ℝ} (hu : u∈Icc 0 uMax)
    (hP : |p-1| ≤δ) (hH : |h| ≤δ) (hx : x∈Icc (wall u) (1/2)) :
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
  norm_num [Pi.pow_apply] at hZ
  have hp := (wall_spec hu).2.2.2
  have hdst : deriv wall u=(wall u^2+wall u)/(2*(2*A u*wall u+B u)) := by
    apply (eq_div_iff (show 2*(2*A u*wall u+B u)≠0 by positivity)).2
    nlinarith only [hZ]
  rw [←hdst]
  exact hW

private theorem wall_derivative_bounded {u : ℝ} (hu : u∈Icc 0 uMax) :
    |deriv wall u| ≤1000 := by
  obtain ⟨hL0,hL1,_,hL⟩ := wall_spec hu
  rw [(wall_derivative hu).deriv]
  have hp : 0<2*(2*A u*wall u+B u) := by positivity
  have hA0 : 0<A u := lt_of_lt_of_le (by norm_num : (0:ℝ)<6/31) (A_bounds hu).1
  have hd0 : 0<minRad := by norm_num [minRad]
  have hD0 : 0≤B u^2+4*A u*minRad := by positivity
  have hL2 : (2*A u*wall u+B u)^2=B u^2+4*A u*minRad := by
    rw [(wall_identity hA0).2,Real.sq_sqrt hD0]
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
    (hP : |p-1| ≤δ) (hH : |h| ≤δ) (hx : x∈Icc (wall u) (1/2)) (hQ : |Q| ≤δ) :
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
  have hCoeff : |x^2-rad u h p x-u*x^2| ≤2 := by
    rw [abs_le]
    have hux := mul_le_mul_of_nonneg_right hu' (sq_nonneg x)
    have huu := mul_nonneg hu.1 (sq_nonneg x)
    constructor <;> nlinarith
  have hQ2 : Q^2≤δ^2 := by
    rw [←sq_abs Q]
    exact pow_le_pow_left₀ (abs_nonneg Q) hQ 2
  have hf : |Q^2/2*(x^2-rad u h p x-u*x^2)| ≤δ^2 := by
    rw [abs_mul,abs_of_nonneg (by positivity)]
    nlinarith only [mul_le_mul (show Q^2/2≤δ^2/2 by linarith) hCoeff (abs_nonneg _) (by positivity : 0≤δ^2/2)]
  have hF := abs_le.mp hf
  unfold speedP
  constructor <;> intro he <;> rw [he] at hF ⊢ <;>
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
    rw [he]
    fun_prop
  have h3 : ContDiff ℝ ∞ (fun z=>Q z*coefQ (U z) (H z) (p z) (x z)) := by unfold coefQ; fun_prop
  exact (BounceInterval.cut_smooth.comp contDiff_snd).smul (contDiff_mkVec3 h1 h2 h3)

private def closedRegion (u : ℝ) (Y : Vec3) : Prop :=
  |Y 0-1| ≤δ ∧ Y 1∈Icc (safeWall u) (1/2) ∧ Y 2∈Icc 0 δ
private def region (u : ℝ) (Y : Vec3) : Prop :=
  Y 0∈Ioo (1-δ) (1+δ) ∧ Y 1∈Ioo (safeWall u) (1/2) ∧ Y 2∈Ioo 0 δ

private theorem region_closed {u : ℝ} {Y : Vec3} (h : region u Y) : closedRegion u Y :=
  ⟨abs_le.mpr ⟨by linarith [h.1.1],by linarith [h.1.2]⟩,
    Ioo_subset_Icc_self h.2.1,Ioo_subset_Icc_self h.2.2⟩

private theorem clampedField_eq {u h : ℝ→ℝ} {t : ℝ} {Y : Vec3}
    (hu : u t∈Icc 0 uMax) (hh : |h t| ≤δ) (hY : closedRegion (u t) Y) :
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


private theorem clampedField_eq_safe {u h : ℝ→ℝ} {t : ℝ} {Y : Vec3}
    (hp : (1/2:ℝ)≤Y 0)
    (hr : minRad/2≤rad (u t) (h t) (Y 0) (Y 1))
    (hn : ‖Y‖^2≤15) :
    clampedField u h t Y=coreField (u t) (h t) (Y 0) (Y 1) (Y 2) := by
  have hpEq : regP (Y 0)=Y 0 := regularize_eq (by norm_num) (by linarith)
  have hrEq : regRad (u t) (h t) (Y 0) (Y 1)=rad (u t) (h t) (Y 0) (Y 1) := by
    unfold regRad
    rw [hpEq]
    exact regularize_eq (by norm_num [minRad]) (by linarith)
  unfold clampedField coreField speedP speed
  rw [BounceInterval.cut_eq_one hn,one_smul,hpEq,hrEq]

private def clampedWith (z : ℝ×ℝ×Vec3) : Vec3 :=
  clampedField (fun _=>z.1) (fun _=>z.2.1) 0 z.2.2

private theorem continuous_clampedWith : Continuous clampedWith := by
  let u : ℝ×ℝ×Vec3→ℝ := Prod.fst
  let h : ℝ×ℝ×Vec3→ℝ := Prod.fst ∘ Prod.snd
  let p : ℝ×ℝ×Vec3→ℝ := fun z=>z.2.2 0
  let x : ℝ×ℝ×Vec3→ℝ := fun z=>z.2.2 1
  let Q : ℝ×ℝ×Vec3→ℝ := fun z=>z.2.2 2
  let P := fun z=>regP (p z)
  let R := fun z=>regRad (u z) (h z) (p z) (x z)
  have hu : Continuous u := continuous_fst
  have hh : Continuous h := continuous_fst.comp continuous_snd
  have hp : Continuous p := (coord3 0).continuous.comp (continuous_snd.comp continuous_snd)
  have hx : Continuous x := (coord3 1).continuous.comp (continuous_snd.comp continuous_snd)
  have hQ : Continuous Q := (coord3 2).continuous.comp (continuous_snd.comp continuous_snd)
  have hP : Continuous P := (regularize_smooth _).continuous.comp hp
  have hP0 (z : ℝ×ℝ×Vec3) : 0<P z :=
    lt_of_lt_of_le (by norm_num) (regularize_ge (by norm_num) _)
  have hA : Continuous (fun z=>A (u z)) := by unfold A; fun_prop
  have hB : Continuous (fun z=>B (u z)) := by unfold B; fun_prop
  have hrad : Continuous (fun z=>rad (u z) (h z) (P z) (x z)) := by
    unfold rad
    exact ((hA.mul (hx.pow 2)).add ((hB.mul hx).div hP (fun z=>(hP0 z).ne'))).add
      (hh.div (continuous_const.mul hP) (fun z=>mul_ne_zero (by norm_num) (hP0 z).ne'))
  have hR : Continuous R := (regularize_smooth _).continuous.comp hrad
  have hsR : Continuous (fun z=>Real.sqrt (R z)) := Real.continuous_sqrt.comp hR
  have hi : Continuous (fun z=>1/P z) := continuous_const.div hP (fun z=>(hP0 z).ne')
  have h1 : Continuous (fun z=>(1-p z^2)/2+Q z^2/2*(x z^2-R z-u z*x z^2)) := by fun_prop
  have h2 : Continuous (fun z=>p z*u z*x z^3+3*x z^2/2+x z*(3-2*u z)/(2*P z)-3*p z*x z/2+
      h z/(2*P z)-h z*x z/2-4*Real.sqrt (R z)+1/2) := by
    have he : (fun z=>p z*u z*x z^3+3*x z^2/2+x z*(3-2*u z)/(2*P z)-3*p z*x z/2+
      h z/(2*P z)-h z*x z/2-4*Real.sqrt (R z)+1/2)=
      (fun z=>p z*u z*x z^3+3*x z^2/2+(x z*(3-2*u z)/2)*(1/P z)-3*p z*x z/2+
      (h z/2)*(1/P z)-h z*x z/2-4*Real.sqrt (R z)+1/2) := by
      funext z
      field_simp [(hP0 z).ne']
    rw [he]
    fun_prop
  have h3 : Continuous (fun z=>Q z*coefQ (u z) (h z) (p z) (x z)) := by unfold coefQ; fun_prop
  have hc : Continuous (fun z:ℝ×ℝ×Vec3=>BounceInterval.cut z.2.2) :=
    BounceInterval.cut_smooth.continuous.comp (continuous_snd.comp continuous_snd)
  have hv : Continuous (fun z=>mkVec3 ((1-p z^2)/2+Q z^2/2*(x z^2-R z-u z*x z^2))
    (p z*u z*x z^3+3*x z^2/2+x z*(3-2*u z)/(2*P z)-3*p z*x z/2+
      h z/(2*P z)-h z*x z/2-4*Real.sqrt (R z)+1/2)
    (Q z*coefQ (u z) (h z) (p z) (x z))) := by
    unfold mkVec3
    exact ((h1.smul continuous_const).add (h2.smul continuous_const)).add (h3.smul continuous_const)
  exact hc.smul hv

/-- The cutoff field has a single value bound for all short stop
controls, regardless of how quickly their derivatives change. -/
private theorem uniform_clamped_bound :
    ∃ M>0,∀ {u h : ℝ},u∈Icc 0 1→h∈Icc (-4:ℝ) 0→∀ Y:Vec3,‖clampedWith (u,h,Y)‖≤M := by
  let K : Set (ℝ×ℝ×Vec3) := Icc (0:ℝ) 1 ×ˢ (Icc (-4:ℝ) 0 ×ˢ Metric.closedBall (0:Vec3) 4)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn continuous_clampedWith.continuousOn
  let M := max C 1
  have hM : 0<M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨M,hM,?_⟩
  intro u h hu hh Y
  by_cases hY : ‖Y‖≤4
  · exact (hC (u,h,Y) ⟨hu,hh,by simpa [Metric.mem_closedBall,dist_zero_right] using hY⟩).trans (le_max_left _ _)
  · have hZ : clampedWith (u,h,Y)=0 := by
      unfold clampedWith
      simp [clampedField,BounceInterval.cut_eq_zero (le_of_not_ge hY)]
    rw [hZ,norm_zero]
    exact hM.le

private theorem stable_solution_region {u h : ℝ→ℝ} (huS : ContDiff ℝ ∞ u) (hhS : ContDiff ℝ ∞ h)
    (hu : ∀ t≥0,u t∈Icc 0 uMax) (hh : ∀ t≥0,|h t| ≤δ)
    (hud : ∀ t≥0,HasDerivAt u (u t*h t) t) (Y₀ : Vec3) (h₀ : region (u 0) Y₀)
    (Y : ℝ→Vec3) (hY0 : Y 0=Y₀) (hYs : ContDiff ℝ ∞ Y)
    (hYd : ∀ t,HasDerivAt Y (clampedField u h t (Y t)) t) :
    ∀ t≥0,region (u t) (Y t) := by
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
    have hQ : |Y c 2| ≤δ := by rw [abs_of_nonneg hC.2.2.1]; exact hC.2.2.2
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
      by_contra! hbad
      have he : Y c 1=safeWall (u c) := le_antisymm hbad hC.2.1.1
      let dL := (wall (u c)^2+wall (u c))/(2*(2*A (u c)*wall (u c)+B (u c)))
      have hLd : HasDerivAt (fun t=>safeWall (u t)) (u c*h c*dL) c := by
        convert (safeWall_derivative hux).comp c (hud c hc.1.le) using 1
        · rfl
        · dsimp [dL]
          ring
      have hbound : |u c*h c*dL| ≤2000*δ := by
        have hu2 : |u c| ≤2 := by rw [abs_of_nonneg hux.1]; have h:=hux.2; unfold uMax at h; linarith
        have hdL : |dL| ≤1000 := by
          change |(wall (u c)^2+wall (u c))/(2*(2*A (u c)*wall (u c)+B (u c)))| ≤1000
          rw [←(wall_derivative hux).deriv]
          exact wall_derivative_bounded hux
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
  exact hregion

private theorem exists_stable_solution {u h : ℝ→ℝ} (huS : ContDiff ℝ ∞ u) (hhS : ContDiff ℝ ∞ h)
    (hu : ∀ t≥0,u t∈Icc 0 uMax) (hh : ∀ t≥0,|h t| ≤δ)
    (hud : ∀ t≥0,HasDerivAt u (u t*h t) t) (Y₀ : Vec3) (h₀ : region (u 0) Y₀) :
    ∃ Y : ℝ→Vec3, Y 0=Y₀ ∧ ContDiff ℝ ∞ Y ∧
      (∀ t≥0,region (u t) (Y t)) ∧
      (∀ t≥0,HasDerivAt Y (coreField (u t) (h t) (Y t 0) (Y t 1) (Y t 2)) t) := by
  obtain ⟨Y,hY0,hYs,hYd⟩ := exists_smooth_boundedSupport_solution
    (clampedField u h) (smooth_clampedField huS hhS)
    4 (by norm_num) (fun t y hy=>by simp [clampedField,BounceInterval.cut_eq_zero hy]) Y₀
  have hregion := stable_solution_region huS hhS hu hh hud Y₀ h₀ Y hY0 hYs hYd
  refine ⟨Y,hY0,hYs,hregion,?_⟩
  intro t ht
  rw [←clampedField_eq (hu t ht) (hh t ht) (region_closed (hregion t ht))]
  exact hYd t

private theorem scalar_zero_rates {u x Q : ℝ} (_hu : 0≤u) (_hu' : u≤1) (hx : 0≤x) :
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
      ((hasDerivAt_id x).const_mul (B u)) using 1
    · rfl
    · simp only [id_eq]
      ring
  have hX : HasDerivAt (baseSpeed u)
      (3*u*x^2+3*x-u-4*((2*A u*x+B u)/(2*Real.sqrt (baseRad u x)))) x := by
    unfold baseSpeed
    have h₁ := ((hasDerivAt_id x).pow 3).const_mul u
    have h₂ := ((hasDerivAt_id x).pow 2).const_mul (3/2:ℝ)
    have h₃ := (hasDerivAt_id x).const_mul u
    have h₄ := (hDbase.sqrt hR.ne').const_mul 4
    convert (((h₁.add h₂).sub h₃).sub h₄).add_const (1/2) using 1
    · funext z
      simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply,id_eq]
      ring
    · simp only [id_eq]
      ring
  have hx0 := (wall_spec hu).1.le.trans hx.1
  have hx2 : x^2≤1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤x+1/2 by linarith)]
  exact ⟨hX,by nlinarith [mul_nonneg hu.1 (show 0≤1-3*x^2 by linarith),hRatio,hsA]⟩

private theorem baseSpeed_dissipative {u x y : ℝ} (hu : u∈Icc 0 uMax)
    (hx : x∈Icc (wall u) (1/2)) (hy : y∈Icc (wall u) (1/2)) :
    (x-y)*(baseSpeed u x-baseSpeed u y)≤ -(x-y)^2/4 := by
  let G : ℝ→ℝ := fun s=>baseSpeed u s+s/4
  have hG (s : ℝ) (hs : s∈Icc (wall u) (1/2)) :
      HasDerivAt G (3*u*s^2+3*s-u-4*((2*A u*s+B u)/(2*Real.sqrt (baseRad u s)))+1/4) s := by
    convert (baseSpeed_derivative hu hs).1.add ((hasDerivAt_id s).div_const 4) using 1
    rfl
  have hanti : AntitoneOn G (Icc (wall u) (1/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s hs=>(hG s hs).continuousAt.continuousWithinAt)
    · intro s hs
      exact (hG s (interior_subset hs)).differentiableAt.differentiableWithinAt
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
    change 1/((2*x^2+2*x)/equilibriumDen ρ x)=equilibriumDen ρ x/(2*x^2+2*x)
    rw [one_div_div]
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


private theorem force_coefficient_bound {u h p x : ℝ} (hu : u∈Icc 0 uMax)
    (hp : |p-1| ≤δ) (hh : |h| ≤δ) (hx : x∈Icc (wall u) (1/2)) :
    |x^2-rad u h p x-u*x^2| ≤2 := by
  have hx0 := (wall_spec hu).1.le.trans hx.1
  have hx2 : x^2≤1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤x+1/2 by linarith)]
  have hu' : u≤2 := by have h:=hu.2; unfold uMax at h; linarith
  have hR : 0≤rad u h p x :=
    (by norm_num [minRad] : (0:ℝ)≤minRad/2).trans (rad_pos_in_region hu hp hh hx)
  have hR' : rad u h p x≤1 := by
    have hbase : baseRad u x≤5/8 := by
      unfold baseRad
      have ha := mul_le_mul_of_nonneg_right (A_bounds hu).2 (sq_nonneg x)
      have hb := mul_le_mul_of_nonneg_right ((abs_le.mp (B_bounds hu)).2) hx0
      nlinarith
    have hb := (abs_le.mp (rad_perturb hu hp hh hx)).2
    unfold δ at hb
    linarith
  rw [abs_le]
  have hux := mul_le_mul_of_nonneg_right hu' (sq_nonneg x)
  have huu := mul_nonneg hu.1 (sq_nonneg x)
  constructor <;> nlinarith

private theorem square_to_abs {x A a t : ℝ} (hA : 0≤A)
    (h : x^2≤A*Real.exp (-a*t)) :
    |x| ≤Real.sqrt A*Real.exp (-a*t/2) := by
  have hR : (Real.sqrt A*Real.exp (-a*t/2))^2=A*Real.exp (-a*t) := by
    rw [mul_pow,Real.sq_sqrt hA,←Real.exp_nat_mul]
    congr 2
    norm_num
    ring
  have h0 : 0≤Real.sqrt A*Real.exp (-a*t/2) := by positivity
  by_contra! h'
  have hm := mul_pos (sub_pos.mpr h') (show 0 < |x| +Real.sqrt A*Real.exp (-a*t/2) by linarith [abs_nonneg x])
  nlinarith [sq_abs x]

private theorem zeroControl_coord {Y : ℝ→Vec3} {u : ℝ}
    (hd : ∀ t≥0,HasDerivAt Y (coreField u 0 (Y t 0) (Y t 1) (Y t 2)) t)
    (i : Fin 3) (t : ℝ) (ht : 0≤t) :
    HasDerivAt (fun s=>Y s i) (coreField u 0 (Y t 0) (Y t 1) (Y t 2) i) t := by
  convert (coord3 i).hasFDerivAt.comp_hasDerivAt t (hd t ht) using 1 <;> rfl

private theorem tail_exponential_convergence (α : Icc (0:ℝ) 1) {Y : ℝ→Vec3}
    (hs : ContDiff ℝ ∞ Y)
    (hr : ∀ t≥0,region (targetU α) (Y t))
    (hd : ∀ t≥0,HasDerivAt Y (coreField (targetU α) 0 (Y t 0) (Y t 1) (Y t 2)) t) :
    ∃ Cp Cx : ℝ, 0<Cp ∧ 0<Cx ∧
      ∀ t≥0, 0<Y t 2 ∧ Y t 2≤Y 0 2*Real.exp (-(2/5:ℝ)*t) ∧
        |Y t 0-1| ≤Cp*Real.exp (-t/2) ∧
        |Y t 1-targetX α| ≤Cx*Real.exp (-t/8) := by
  let u := targetU α
  let x₀ := targetX α
  have hu : u∈Icc 0 uMax := targetU_mem α
  have hx₀ := (targetEquilibrium α).1
  have hxe := (targetEquilibrium α).2.2
  have hL := safeWall_eq ((by norm_num : (1/10:ℝ)≤6/31).trans (A_bounds hu).1)
  have hzD : |(0:ℝ)| ≤δ := by norm_num [δ]
  have hR (t : ℝ) (ht : 0≤t) :
      |Y t 0-1| ≤δ ∧ Y t 1∈Icc (wall u) (1/2) ∧ Y t 2∈Icc 0 δ := by
    have h := region_closed (hr t ht)
    change |Y t 0-1| ≤δ ∧ Y t 1∈Icc (safeWall u) (1/2) ∧ Y t 2∈Icc 0 δ at h
    simpa only [hL] using h
  have hcont (i : Fin 3) : Continuous (fun t=>Y t i) := (coord3 i).continuous.comp hs.continuous
  let k (t : ℝ) := coefQ u 0 (Y t 0) (Y t 1)
  have hk : Continuous k := by unfold k coefQ; fun_prop
  have hQ (t : ℝ) (ht : 0≤t) : Y t 2≤Y 0 2*Real.exp (-(2/5:ℝ)*t) := by
    exact ScalarZeroPhase.scalar_linear_upper (f:=fun t=>Y t 2) (k:=k) (b:=-(2/5:ℝ)) ht
      (hr 0 le_rfl).2.2.1.le hk
      (fun s hst=>by simpa [coreField,k,mul_comm] using zeroControl_coord hd 2 s hst.1)
      (fun s hst=>by
        change coefQ u 0 (Y s 0) (Y s 1)≤ -(2/5:ℝ)
        linarith [coefQ_neg hu (hR s hst.1).1 hzD (hR s hst.1).2.1])
  have hQ4 (t : ℝ) (ht : 0≤t) :
      (Y t 2)^4≤(Y 0 2)^4*Real.exp (-(8/5:ℝ)*t) := by
    have h := pow_le_pow_left₀ (hr t ht).2.2.1.le (hQ t ht) 4
    rw [mul_pow,←Real.exp_nat_mul] at h
    convert h using 3
    ring
  let P : ℝ→ℝ := fun t=>(Y t 0-1)^2
  have hPf (t : ℝ) (ht : 0≤t) :
      ∃ d,HasDerivAt P d t ∧ d+P t≤(2*(Y 0 2)^4)*Real.exp (-(8/5:ℝ)*t) := by
    let p := Y t 0
    let x := Y t 1
    let q := Y t 2
    let F := x^2-rad u 0 p x-u*x^2
    have hD : HasDerivAt (fun t=>Y t 0) (speedP u 0 p x q) t := by
      simpa [coreField,p,x,q] using zeroControl_coord hd 0 t ht
    have hB := force_coefficient_bound hu (hR t ht).1 hzD (hR t ht).2.1
    have hp : 1/2≤p := by
      have H := (abs_le.mp (hR t ht).1).1
      unfold δ at H
      dsimp [p]; linarith
    have he : 2*(p-1)*speedP u 0 p x q=-(p+1)*(p-1)^2+(p-1)*q^2*F := by
      unfold speedP F
      ring
    have hprod : (p-1)*q^2*F≤2* |p-1| *q^2 := by
      calc
        _≤ |(p-1)*q^2*F| := le_abs_self _
        _= |p-1| *q^2* |F| := by rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg q)]
        _≤_ := by
          nlinarith only [mul_le_mul_of_nonneg_left hB (mul_nonneg (abs_nonneg (p-1)) (sq_nonneg q))]
    have hYoung : 2* |p-1| *q^2≤(p-1)^2/2+2*q^4 := by
      nlinarith [sq_nonneg (|p-1| -2*q^2),sq_abs (p-1)]
    have hpneg : (p+1)*(p-1)^2≥(3/2)*(p-1)^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    refine ⟨2*(p-1)*speedP u 0 p x q,?_,?_⟩
    · convert (hD.sub_const 1).pow 2 using 1
      ring
    · change 2*(p-1)*speedP u 0 p x q+(p-1)^2≤_
      rw [he]
      nlinarith only [hprod,hYoung,hpneg,hQ4 t ht]
  let A := P 0+2*(Y 0 2)^4/(3/5)
  have hA : 0<A := by
    dsimp [A,P]
    have hq := (hr 0 le_rfl).2.2.1
    positivity
  have hP2 (t : ℝ) (ht : 0≤t) : (Y t 0-1)^2≤A*Real.exp (-1*t) := by
    have H := scalar_exp_forced_bound (f:=P) (a:=1) (b:=8/5) (C:=2*(Y 0 2)^4)
      (by norm_num) (by norm_num) (by positivity) (by simpa only [one_mul] using hPf) ht
    convert H using 2
    norm_num [A,P]
  let E : ℝ→ℝ := fun t=>(Y t 1-x₀)^2
  have hEf (t : ℝ) (ht : 0≤t) :
      ∃ d,HasDerivAt E d t ∧ d+(1/4)*E t≤(400000000*A)*Real.exp (-1*t) := by
    let p:=Y t 0
    let x:=Y t 1
    have hdx : HasDerivAt (fun s=>Y s 1) (speed u 0 p x) t := by
      simpa [coreField,p,x] using zeroControl_coord hd 1 t ht
    have hdis := baseSpeed_dissipative hu (hR t ht).2.1 (Ioo_subset_Icc_self hx₀)
    rw [hxe,sub_zero] at hdis
    have hpert := speed_perturb_of_bound (u:=u) (h:=0) (p:=p) (x:=x) (ε:=|p-1|) hu (hR t ht).1
      le_rfl (by simpa only [abs_zero] using abs_nonneg (p-1)) (hR t ht).2.1
    have he : 2*(x-x₀)*(speed u 0 p x-baseSpeed u x)≤20000* |x-x₀| * |p-1| := by
      have h := mul_le_mul_of_nonneg_left hpert (show 0≤2* |x-x₀| by positivity)
      calc
        _≤ |2*(x-x₀)*(speed u 0 p x-baseSpeed u x)| := le_abs_self _
        _=2* |x-x₀| * |speed u 0 p x-baseSpeed u x| := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        _≤_ := by nlinarith only [h]
    have hy : 20000* |x-x₀| * |p-1| ≤(x-x₀)^2/4+400000000*(p-1)^2 := by
      nlinarith [sq_nonneg (|x-x₀| /2-20000* |p-1|),sq_abs (x-x₀),sq_abs (p-1)]
    refine ⟨2*(x-x₀)*speed u 0 p x,?_,?_⟩
    · convert (hdx.sub_const x₀).pow 2 using 1
      ring
    · change 2*(x-x₀)*speed u 0 p x+(1/4)*(x-x₀)^2≤_
      nlinarith only [hdis,he,hy,hP2 t ht]
  let B := E 0+(400000000*A)/(3/4)
  have hB : 0<B := by dsimp [B,E]; positivity
  have hE2 (t : ℝ) (ht : 0≤t) : (Y t 1-x₀)^2≤B*Real.exp (-(1/4:ℝ)*t) := by
    have H := scalar_exp_forced_bound (f:=E) (a:=1/4) (b:=1) (C:=400000000*A)
      (by norm_num) (by norm_num) (by positivity) hEf ht
    convert H using 2
    norm_num [B,E]
  refine ⟨Real.sqrt A,Real.sqrt B,Real.sqrt_pos.2 hA,Real.sqrt_pos.2 hB,?_⟩
  intro t ht
  refine ⟨(hr t ht).2.2.1,hQ t ht,?_,?_⟩
  · have H := square_to_abs hA.le (hP2 t ht)
    convert H using 3
    ring
  · have H := square_to_abs hB.le (hE2 t ht)
    convert H using 3
    ring


private theorem transition_deriv_outside {t : ℝ} (ht : t<0 ∨ 1<t) :
    deriv Real.smoothTransition t=0 := by
  rcases ht with ht|ht
  · have he : Real.smoothTransition=ᶠ[𝓝 t] (fun _=>0) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    exact ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he).deriv
  · have he : Real.smoothTransition=ᶠ[𝓝 t] (fun _=>1) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact Real.smoothTransition.one_of_one_le hs.le
    exact ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq he).deriv

private theorem exists_log_sweep {a b ε : ℝ} (ha : 0<a) (hb : 0<b) (hε : 0<ε) :
    ∃ T>0, ∃ u h : ℝ→ℝ,
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ h ∧ (∀ t,HasDerivAt u (u t*h t) t) ∧
      (∀ t,min a b≤u t ∧ u t≤max a b ∧ |h t| ≤ε) ∧
      (∀ t≤0,u t=a) ∧ (∀ t≤0,h t=0) ∧ (∀ t≥T,u t=b) ∧ (∀ t≥T,h t=0) := by
  have hD : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hD.continuous.continuousOn
  let M := max C 1
  have hM : 0<M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hDb (t : ℝ) : |deriv Real.smoothTransition t| ≤M := by
    by_cases ht : t∈Icc (0:ℝ) 1
    · have hc' : |deriv Real.smoothTransition t| ≤C := by simpa only [Real.norm_eq_abs] using hC t ht
      exact hc'.trans (le_max_left _ _)
    · have h' : t<0 ∨ 1<t := by
        rcases lt_or_ge t 0 with h|h
        · exact Or.inl h
        · rcases lt_or_ge 1 t with h'|h'
          · exact Or.inr h'
          · exact False.elim (ht ⟨h,h'⟩)
      rw [transition_deriv_outside h',abs_zero]
      exact hM.le
  let T := |Real.log b-Real.log a| *M/ε+1
  have hT : 0<T := by dsimp [T]; positivity
  let U : ℝ→ℝ := fun t=>Real.log a+(Real.log b-Real.log a)*Real.smoothTransition (t/T)
  let u : ℝ→ℝ := fun t=>Real.exp (U t)
  let h : ℝ→ℝ := fun t=>(Real.log b-Real.log a)/T*deriv Real.smoothTransition (t/T)
  have hU : ContDiff ℝ ∞ U := by
    unfold U
    exact contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.div_const T)))
  have hu : ContDiff ℝ ∞ u := Real.contDiff_exp.comp hU
  have hh : ContDiff ℝ ∞ h :=
    contDiff_const.mul (hD.comp (contDiff_id.div_const T))
  refine ⟨T,hT,u,h,hu,hh,?_,?_,?_,?_,?_,?_⟩
  · intro t
    have hθ := ((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) (t/T)).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const T)
    have hUd : HasDerivAt U (h t) t := by
      convert (hθ.const_mul (Real.log b-Real.log a)).const_add (Real.log a) using 1 <;> first | rfl | (unfold h; field_simp [hT.ne'])
    exact hUd.exp
  · intro t
    have hmin : min (Real.log a) (Real.log b)≤U t ∧ U t≤max (Real.log a) (Real.log b) := by
      have hs₀ := Real.smoothTransition.nonneg (t/T)
      have hs₁ := Real.smoothTransition.le_one (t/T)
      dsimp [U]
      rcases le_total (Real.log a) (Real.log b) with hb|hb
      · rw [min_eq_left hb,max_eq_right hb]
        have h := mul_nonneg (sub_nonneg.mpr hb) hs₀
        have h' := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hs₁)
        constructor <;> nlinarith
      · rw [min_eq_right hb,max_eq_left hb]
        have h := mul_nonneg (sub_nonneg.mpr hb) hs₀
        have h' := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hs₁)
        constructor <;> nlinarith
    have hemin : Real.exp (min (Real.log a) (Real.log b))=min a b := by
      rw [Monotone.map_min Real.exp_monotone,Real.exp_log ha,Real.exp_log hb]
    have hemax : Real.exp (max (Real.log a) (Real.log b))=max a b := by
      rw [Monotone.map_max Real.exp_monotone,Real.exp_log ha,Real.exp_log hb]
    refine ⟨by rw [←hemin]; exact Real.exp_le_exp.mpr hmin.1,
      by rw [←hemax]; exact Real.exp_le_exp.mpr hmin.2,?_⟩
    unfold h
    rw [abs_mul,abs_div,abs_of_pos hT]
    calc
      _≤ |Real.log b-Real.log a| /T*M :=
        mul_le_mul_of_nonneg_left (hDb (t/T)) (by positivity)
      _≤ε := by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hT).2
        dsimp [T]
        field_simp [hε.ne']
        nlinarith
  · intro t ht
    unfold u U
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hT.le),mul_zero,add_zero,Real.exp_log ha]
  · intro t ht
    have hclosed : IsClosed {t:ℝ|h t=0} := isClosed_eq hh.continuous continuous_const
    have hleft : Iio (0:ℝ)⊆{t:ℝ|h t=0} := by
      intro s hs
      change h s=0
      unfold h
      rw [transition_deriv_outside (Or.inl (div_neg_of_neg_of_pos hs hT)),mul_zero]
    have hsub : Iic (0:ℝ)⊆{t:ℝ|h t=0} := by
      rw [←closure_Iio]
      exact closure_minimal hleft hclosed
    exact hsub ht
  · intro t ht
    unfold u U
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hT).2 ht),mul_one]
    rw [show Real.log a+(Real.log b-Real.log a)=Real.log b by ring,Real.exp_log hb]
  · intro t ht
    have hclosed : IsClosed {t:ℝ|h t=0} := isClosed_eq hh.continuous continuous_const
    have hright : Ioi T⊆{t:ℝ|h t=0} := by
      intro s hs
      change h s=0
      unfold h
      rw [transition_deriv_outside (Or.inr ((lt_div_iff₀ hT).2 (by simpa using hs))),mul_zero]
    have hsub : Ici T⊆{t:ℝ|h t=0} := by
      rw [←closure_Ioi]
      exact closure_minimal hright hclosed
    exact hsub ht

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

private theorem norm_sq_eq {l : Vec3→ℝ} (H : Sym2Field3) {X : Vec3} (hl : l X≠0) :
    covNormSq3 (metric l) (second l H) X=∑ i : Fin 3,∑ j : Fin 3,(H X i j)^2 := by
  unfold covNormSq3 second
  simp_rw [metric_inv_apply hl,Matrix.smul_apply,smul_eq_mul]
  simp [Fin.sum_univ_three,delta]
  field_simp [hl]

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
    simp [smul_eq_mul,hq]
    ring
  unfold christoffel3 christoffelExpr
  simp_rw [metric_inv_apply hl,hdm]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [delta] <;> field_simp [hl]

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
  · rfl
  · unfold Dn normal
    field_simp [(radius_pos hX).ne']

private theorem polar_jet (a : Fin 3) {X : Vec3} (hX : X≠0) :
    Jet X a polar (angular X a) := by
  change Jet X a (fun Y=>normal Y 2) (angular X a)
  convert normal_jet a 2 hX using 1
  unfold angular polar Dn
  simp [delta,mul_comm]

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
  field_simp [(radius_pos hX).ne']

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
  rw [scalar_exact F hX]
  rw [show F.gCoord=metric (lfun F) from rfl,
    show F.kCoord=second (lfun F) (Hfield F) from rfl]
  rw [trace_eq (Hfield F) (lfun_pos F hX).ne',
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
    change HasDerivAt (fun z=>2*(E0 F z+E2 F z*θ^2)-S2 F z*(1-θ^2)) _ t at hleft
    change HasDerivAt (fun z=>F.v z*(F.P z-1)+F.v z*θ^2) _ t at hright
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
  unfold Hfield
  rw [Hmat_symm]


private theorem lfun_kasner (F : Profile) {X : Vec3} (hX : X≠0)
    (hr : F.r (tau X)=6*Real.exp (-tau X)) : lfun F X=1 := by
  have hs := radius_pos hX
  unfold lfun
  rw [hr]
  apply (div_eq_iff hs.ne').2
  unfold tau
  rw [show -(Real.log 6-Real.log (radius X))=Real.log (radius X)-Real.log 6 by ring,
    Real.exp_sub,Real.exp_log hs,Real.exp_log (by norm_num : (0:ℝ)<6)]
  ring

private theorem Hfield_kasner (F : Profile) {X : Vec3}
    (hv : F.v (tau X)=3) (hP : F.P (tau X)=4/3)
    (hT : F.T (tau X)= -1) (hR : F.rho (tau X)=1/2) (i j : Fin 3) :
    Hfield F X i j=2*delta i j-3*delta i 2*delta j 2 := by
  have he₁ : A0 F (tau X)=2 := by unfold A0 radial₀; rw [hv,hP,hT,hR]; norm_num
  have he₂ : A2 F (tau X)= -3 := by unfold A2 radial₂; rw [hv,hT,hR]; norm_num
  have he₃ : E0 F (tau X)=2 := by unfold E0 angular₀; rw [hv,hP,hR]; norm_num
  have he₄ : E2 F (tau X)=0 := by unfold E2 angular₂; rw [hv,hR]; norm_num
  have he₅ : S2 F (tau X)=3 := by unfold S2 angularRank; rw [hv,hR]; norm_num
  have he₆ : V F (tau X)= -3 := by unfold V; rw [hv,hT]; norm_num
  unfold Hfield Hmat K0 H0
  rw [he₁,he₂,he₃,he₄,he₅,he₆]
  unfold angular
  ring

private def matrixBilin (A : Matrix (Fin 3) (Fin 3) ℝ) : Vec3→L[ℝ] Vec3→L[ℝ] ℝ :=
  ∑ i:Fin 3, ∑ j:Fin 3, A i j • ((coord3 i).smulRight (coord3 j))

private theorem matrixBilin_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (v w : Vec3) :
    matrixBilin A v w=∑ i:Fin 3, ∑ j:Fin 3, A i j*v i*w j := by
  unfold matrixBilin
  simp only [sum_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>?_))
  change A i j*(v i*w j)=_
  ring

private theorem matrixBilin_symm (A : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ i j, A i j=A j i) (v w : Vec3) : matrixBilin A v w=matrixBilin A w v := by
  rw [matrixBilin_apply,matrixBilin_apply,Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _=>Finset.sum_congr rfl (fun i _=>?_))
  rw [h i j]
  ring

private theorem matrixBilin_basis (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    matrixBilin A (basisVec3 i) (basisVec3 j)=A i j := by
  rw [matrixBilin_apply]
  fin_cases i <;> fin_cases j <;> simp [basisVec3_apply]

private def gBilin (F : Profile) (X : Vec3) : Vec3→L[ℝ] Vec3→L[ℝ] ℝ :=
  (lfun F X)^2 • euclidBilin3

private def kBilin (F : Profile) (X : Vec3) : Vec3→L[ℝ] Vec3→L[ℝ] ℝ :=
  matrixBilin (F.kCoord X)

private theorem gBilin_basis (F : Profile) (X : Vec3) (i j : Fin 3) :
    gBilin F X (basisVec3 i) (basisVec3 j)=F.gCoord X i j := by
  rw [Profile.gCoord,ConformalCoordinates.metric_apply]
  unfold gBilin euclidBilin3
  simp only [_root_.smul_apply,smul_eq_mul]
  change (lfun F X)^2*⟪basisVec3 i,basisVec3 j⟫_ℝ=_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_trivial,basisVec3_apply,delta]
  fin_cases i <;> fin_cases j <;> simp

private theorem kBilin_basis (F : Profile) (X : Vec3) (i j : Fin 3) :
    kBilin F X (basisVec3 i) (basisVec3 j)=F.kCoord X i j :=
  matrixBilin_basis _ _ _

private theorem gBilin_positive (F : Profile) {X : Vec3} (hX : X≠0)
    {v : Vec3} (hv : v≠0) : 0<gBilin F X v v := by
  unfold gBilin euclidBilin3
  change 0<(lfun F X)^2*⟪v,v⟫_ℝ
  rw [real_inner_self_eq_norm_sq]
  have h:=lfun_pos F hX
  have h' := norm_pos_iff.mpr hv
  positivity

private theorem gBilin_symm (F : Profile) (X v w : Vec3) :
    gBilin F X v w=gBilin F X w v := by
  unfold gBilin euclidBilin3
  change (lfun F X)^2*⟪v,w⟫_ℝ=(lfun F X)^2*⟪w,v⟫_ℝ
  rw [real_inner_comm]

private theorem kBilin_symm (F : Profile) (X v w : Vec3) :
    kBilin F X v w=kBilin F X w v := by
  unfold kBilin
  apply matrixBilin_symm
  intro i j
  unfold Profile.kCoord ConformalCoordinates.second Hfield
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [Hmat_symm]

private theorem radius_smoothAt {X : Vec3} (hX : X≠0) : ContDiffAt ℝ ∞ radius X :=
  contDiffAt_norm ℝ hX

private theorem tau_smoothAt {X : Vec3} (hX : X≠0) : ContDiffAt ℝ ∞ tau X := by
  unfold tau
  exact contDiffAt_const.sub ((radius_smoothAt hX).log (radius_pos hX).ne')

private theorem normal_smoothAt {X : Vec3} (hX : X≠0) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun Y=>normal Y i) X :=
  (coord3 i).contDiff.contDiffAt.div (radius_smoothAt hX) (radius_pos hX).ne'

private theorem angular_smoothAt {X : Vec3} (hX : X≠0) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun Y=>angular Y i) X := by
  unfold angular polar
  exact contDiffAt_const.sub ((normal_smoothAt hX 2).mul (normal_smoothAt hX i))

private theorem lfun_smoothAt (F : Profile) {X : Vec3} (hX : X≠0) :
    ContDiffAt ℝ ∞ (lfun F) X :=
  (F.r_smooth.contDiffAt.comp X (tau_smoothAt hX)).div (radius_smoothAt hX) (radius_pos hX).ne'

private theorem gBilin_smoothAt (F : Profile) {X : Vec3} (hX : X≠0) :
    ContDiffAt ℝ ∞ (gBilin F) X :=
  by
  have hs : IsOpen ({0}ᶜ : Set Vec3) := isOpen_compl_singleton
  have h : ContDiffOn ℝ ∞ (gBilin F) ({0}ᶜ : Set Vec3) := by
    apply contDiffOn_clm_apply.mpr
    intro v
    apply contDiffOn_clm_apply.mpr
    intro w Y hY
    have hY' : Y≠0 := hY
    change ContDiffWithinAt ℝ ∞ (fun Z=>(lfun F Z)^2*euclidBilin3 v w) _ Y
    exact (((lfun_smoothAt F hY').pow 2).mul contDiffAt_const).contDiffWithinAt
  exact h.contDiffAt (hs.mem_nhds hX)

private theorem kCoord_smoothAt (F : Profile) {X : Vec3} (hX : X≠0) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun Y=>F.kCoord Y i j) X := by
  have hτ := tau_smoothAt hX
  have hz : ContDiffAt ℝ ∞ polar X := normal_smoothAt hX 2
  have hA0 := (A0_smooth F).contDiffAt.comp X hτ
  have hA2 := (A2_smooth F).contDiffAt.comp X hτ
  have hE0 := (E0_smooth F).contDiffAt.comp X hτ
  have hE2 := (E2_smooth F).contDiffAt.comp X hτ
  have hS := (S2_smooth F).contDiffAt.comp X hτ
  have hV := (V_smooth F).contDiffAt.comp X hτ
  have hi := normal_smoothAt hX i
  have hj := normal_smoothAt hX j
  have hbi := angular_smoothAt hX i
  have hbj := angular_smoothAt hX j
  have hlam := lfun_smoothAt F hX
  have hk : ContDiffAt ℝ ∞ (K0 F) X := hA0.add (hA2.mul (hz.pow 2))
  have hh : ContDiffAt ℝ ∞ (H0 F) X := hE0.add (hE2.mul (hz.pow 2))
  simp only [Profile.kCoord,ConformalCoordinates.second,Matrix.smul_apply,smul_eq_mul,Hfield,Hmat]
  fun_prop

private theorem kBilin_smoothAt (F : Profile) {X : Vec3} (hX : X≠0) :
    ContDiffAt ℝ ∞ (kBilin F) X := by
  have hs : IsOpen ({0}ᶜ : Set Vec3) := isOpen_compl_singleton
  have h : ContDiffOn ℝ ∞ (kBilin F) ({0}ᶜ : Set Vec3) := by
    apply contDiffOn_clm_apply.mpr
    intro v
    apply contDiffOn_clm_apply.mpr
    intro w Y hY
    have hY' : Y≠0 := hY
    simp only [kBilin,matrixBilin_apply]
    exact (ContDiffAt.sum (fun i _=>ContDiffAt.sum (fun j _=>
      ((kCoord_smoothAt F hY' i j).mul contDiffAt_const).mul contDiffAt_const))).contDiffWithinAt
  exact h.contDiffAt (hs.mem_nhds hX)

private theorem gBilin_kasner (F : Profile) {X : Vec3} (hX : X≠0)
    (hr : F.r (tau X)=6*Real.exp (-tau X)) : gBilin F X=euclidBilin3 := by
  unfold gBilin
  rw [lfun_kasner F hX hr]
  simp

private theorem kBilin_kasner (F : Profile) {X : Vec3} (hX : X≠0)
    (hr : F.r (tau X)=6*Real.exp (-tau X))
    (hv : F.v (tau X)=3) (hP : F.P (tau X)=4/3)
    (hT : F.T (tau X)= -1) (hR : F.rho (tau X)=1/2) :
    kBilin F X=flatKasnerBilin3 := by
  ext v w
  unfold kBilin
  rw [matrixBilin_apply,flatKasnerBilin3_apply]
  simp only [Profile.kCoord,ConformalCoordinates.second,lfun_kasner F hX hr,one_pow,one_smul]
  simp_rw [Hfield_kasner F hv hP hT hR]
  simp [Fin.sum_univ_three,delta]
  ring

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
    (hP : (1:ℝ)<y t 1) (hz : (2/5:ℝ)<y t 2)
    (hrad : (1/5:ℝ)≤feedbackRad (prescribedP t) (prescribedPD t) (y t 0) (y t 1) (y t 2)) :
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
    change (1/5:ℝ)≤feedbackRad p pd x P z at hrad
    unfold feedbackRad at hrad
    change (1/5:ℝ)≤x*x*(1-1/P)-(2*pd+p*p-1)/(576*z) at hrad
    change 2*(1/10:ℝ)≤x*x*(1-1/P)-(2*pd+p*p-1)/(576*z)
    linarith
  have hv : F.v t=24*Real.sqrt z/(P*r) := by
    change 24*Real.sqrt (safeZ (y t))/(safeP (y t)*r)=_
    rw [show safeP (y t)=P from hPc,hZc]
  have hv2 : r^2*(F.v t)^2*P^2=576*z := by
    rw [hv]
    field_simp [hr0.ne',hP0.ne']
    nlinarith [Real.sq_sqrt hz0.le]
  have hdx : HasDerivAt (fun s=>y s 0) (feedbackX p pd x P z) t := by
    convert (coord3 0).hasFDerivAt.comp_hasDerivAt t hd using 1
    · rfl
    · simp [trueFeedback,p,pd,x,P,z]
  have hdP : HasDerivAt (fun s=>y s 1) (feedbackP p pd x P z) t := by
    convert (coord3 1).hasFDerivAt.comp_hasDerivAt t hd using 1
    · rfl
    · simp [trueFeedback,p,pd,x,P,z]
  have hdz : HasDerivAt (fun s=>y s 2) (feedbackZ p pd x P z) t := by
    convert (coord3 2).hasFDerivAt.comp_hasDerivAt t hd using 1
    · rfl
    · simp [trueFeedback,p,pd,x,P,z]
  have hPa : (fun u=>safeP (y u))=ᶠ[𝓝 t] (fun u=>y u 1) := by
    have hc := (coord3 1).continuous.comp hy.continuous
    filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds (show (1:ℝ)<y t 1 by linarith))] with u hu
    change (1:ℝ)<y u 1 at hu
    exact regularize_eq (by norm_num) (by linarith)
  have hZa : (fun u=>safeZ (y u))=ᶠ[𝓝 t] (fun u=>y u 2) := by
    have hc := (coord3 2).continuous.comp hy.continuous
    filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds (show (2/5:ℝ)<y t 2 by linarith))] with u hu
    change (2/5:ℝ)<y u 2 at hu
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
    · rfl
    · change _=(24*(feedbackZ p pd x P z/(2*Real.sqrt (safeZ (y t))))*(F.P t*F.r t)-24*Real.sqrt (safeZ (y t))*(feedbackP p pd x P z*F.r t+F.P t*(F.r t*F.p t)))/(F.P t*F.r t)^2
      rw [hv,hPc,hZc,show F.p t=p from rfl]
      change _= (24*(feedbackZ p pd x P z/(2*Real.sqrt z))*(P*r)-24*Real.sqrt z*(feedbackP p pd x P z*r+P*(r*p)))/(P*r)^2
      field_simp [hP0.ne',hr0.ne',hz0.ne',hs0.ne']
      rw [Real.sq_sqrt hz0.le]
      ring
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



namespace ControlConstruction

open ProfileGeometry

section SmoothSplice

variable {V : Type}

private def splice (a : ℝ) (f g : ℝ→V) (t : ℝ) := if t≤a then f t else g t

private theorem splice_eventually_left {a t : ℝ} {f g : ℝ→V}
    (ht : t<a) : splice a f g=ᶠ[𝓝 t] f := by
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact ite_eq_left hs.le

private theorem splice_eventually_right {a t : ℝ} {f g : ℝ→V}
    (ht : a<t) : splice a f g=ᶠ[𝓝 t] g := by
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact ite_eq_right (not_le_of_gt hs)

private theorem splice_eventually_at {a e : ℝ} {f g : ℝ→V}
    (he : 0<e) (h : EqOn f g (Ioo (a-e) (a+e))) :
    splice a f g=ᶠ[𝓝 a] f ∧ splice a f g=ᶠ[𝓝 a] g := by
  have heq : f=ᶠ[𝓝 a] g :=
    eventually_of_mem (Ioo_mem_nhds (by linarith : a-e<a) (by linarith : a<a+e)) h
  have h₁ : splice a f g=ᶠ[𝓝 a] f := by
    filter_upwards [heq] with t ht
    unfold splice
    split
    · rfl
    · exact ht.symm
  exact ⟨h₁,h₁.trans heq⟩

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem splice_smooth {a e : ℝ} {f g : ℝ→V}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : 0<e) (h : EqOn f g (Ioo (a-e) (a+e))) :
    ContDiff ℝ ∞ (splice a f g) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_trichotomy t a with ht|rfl|ht
  · exact hf.contDiffAt.congr_of_eventuallyEq (splice_eventually_left ht)
  · exact hf.contDiffAt.congr_of_eventuallyEq (splice_eventually_at he h).1
  · exact hg.contDiffAt.congr_of_eventuallyEq (splice_eventually_right ht)

end SmoothSplice

/-- The four scale-free variables of the proper-distance polynomial
system. All components are genuine smooth scalar functions. The
positive inverse Pi is convenient for the scalar-zero and slow-control
stages. -/
private structure Control where
  p : ℝ→ℝ
  x : ℝ→ℝ
  u : ℝ→ℝ
  Q : ℝ→ℝ
  rho : ℝ→ℝ
  pS : ContDiff ℝ ∞ p
  xS : ContDiff ℝ ∞ x
  uS : ContDiff ℝ ∞ u
  QS : ContDiff ℝ ∞ Q
  rhoS : ContDiff ℝ ∞ rho
  uPos : ∀ t, 0<u t

private def pRate (p x u Q rho : ℝ) : ℝ :=
  (1-p^2)/2+Q^2*((1-u)*x^2-rho^2)/2
private def xRate (p x rho : ℝ) : ℝ :=
  2*p*x^3+x^2-(2*rho^2+3/2)*p*x+2*rho^2-4*rho+1/2
private def uRate (p x u rho : ℝ) : ℝ :=
  -u*((4*x^2-4*rho^2)*p+3*x)+u^2*(2*x^2*p+2*x)
private def QRate (p x u Q rho : ℝ) : ℝ :=
  Q*(p*(2*x^2-2*rho^2-1/2)-2*u*(x^2*p+x))

private def Control.SolvesAt (F : Control) (t : ℝ) : Prop :=
  HasDerivAt F.p (pRate (F.p t) (F.x t) (F.u t) (F.Q t) (F.rho t)) t ∧
  HasDerivAt F.x (xRate (F.p t) (F.x t) (F.rho t)) t ∧
  HasDerivAt F.u (uRate (F.p t) (F.x t) (F.u t) (F.rho t)) t ∧
  HasDerivAt F.Q (QRate (F.p t) (F.x t) (F.u t) (F.Q t) (F.rho t)) t

private def Control.radius (F : Control) (t : ℝ) : ℝ := 6*Real.exp (primitive F.p t)
private theorem Control.radius_pos (F : Control) (t : ℝ) : 0<F.radius t := by unfold Control.radius; positivity
private theorem Control.radius_smooth (F : Control) : ContDiff ℝ ∞ F.radius :=
  contDiff_const.mul (Real.contDiff_exp.comp (primitive_smooth F.pS))

private def Control.toProfile (F : Control) : Profile where
  p := F.p
  v := fun t=>F.Q t*F.u t/F.radius t
  P := fun t=>1/F.u t
  T := fun t=>-F.x t
  rho := F.rho
  p_smooth := F.pS
  v_smooth := (F.QS.mul F.uS).div F.radius_smooth (fun t=>(F.radius_pos t).ne')
  P_smooth := contDiff_const.div F.uS (fun t=>(F.uPos t).ne')
  T_smooth := F.xS.neg
  rho_smooth := F.rhoS

private theorem Control.profile_solves (F : Control) (t : ℝ) (h : F.SolvesAt t) :
    F.toProfile.SolvesAt t := by
  let r := F.radius t
  let p := F.p t
  let x := F.x t
  let u := F.u t
  let Q := F.Q t
  let rho := F.rho t
  have hr := F.radius_pos t
  have hu := F.uPos t
  have hrd : HasDerivAt F.radius (r*p) t := by
    convert ((primitive_deriv F.pS.continuous t).exp).const_mul 6 using 1
    · rfl
    · dsimp [r,p,Control.radius]
      ring
  obtain ⟨hp,hx,huD,hQ⟩ := h
  have hv := (hQ.mul huD).div hrd hr.ne'
  have hPi := (hasDerivAt_const t (1:ℝ)).div huD hu.ne'
  constructor
  · change HasDerivAt F.p (velocityRate r p (Q*u/r) (1/u) (-x) rho) t
    convert hp using 1
    unfold pRate velocityRate
    dsimp [r,p,x,u,Q,rho]
    field_simp [hr.ne',hu.ne']
    ring
  constructor
  · change HasDerivAt (fun t=>F.Q t*F.u t/F.radius t) (amplitudeRate p (Q*u/r) (-x) rho) t
    convert hv using 1
    change _=((QRate p x u Q rho*u+Q*uRate p x u rho)*r-Q*u*(r*p))/r^2
    unfold amplitudeRate uRate QRate
    field_simp [hr.ne',hu.ne']
    ring
  constructor
  · change HasDerivAt (fun t=>1/F.u t) (piRate p (1/u) (-x) rho) t
    convert hPi using 1
    unfold piRate uRate
    dsimp [p,x,u,rho]
    field_simp [hu.ne']
    ring
  · change HasDerivAt (fun t=>-F.x t) (torsionRate p (-x) rho) t
    convert hx.neg using 1
    unfold xRate torsionRate
    ring

private def Control.EqAt (F G : Control) (t : ℝ) : Prop :=
  F.p t=G.p t ∧ F.x t=G.x t ∧ F.u t=G.u t ∧ F.Q t=G.Q t ∧ F.rho t=G.rho t

private def Control.spliceAt (F G : Control) (a e : ℝ) (he : 0<e)
    (h : ∀ t∈Ioo (a-e) (a+e), F.EqAt G t) : Control where
  p := splice a F.p G.p
  x := splice a F.x G.x
  u := splice a F.u G.u
  Q := splice a F.Q G.Q
  rho := splice a F.rho G.rho
  pS := splice_smooth F.pS G.pS he (fun t ht=>(h t ht).1)
  xS := splice_smooth F.xS G.xS he (fun t ht=>(h t ht).2.1)
  uS := splice_smooth F.uS G.uS he (fun t ht=>(h t ht).2.2.1)
  QS := splice_smooth F.QS G.QS he (fun t ht=>(h t ht).2.2.2.1)
  rhoS := splice_smooth F.rhoS G.rhoS he (fun t ht=>(h t ht).2.2.2.2)
  uPos := fun t=>by unfold splice; split; exact F.uPos t; exact G.uPos t

private theorem Control.splice_solves_left (F G : Control) {a e t : ℝ} (he : 0<e)
    (h : ∀ t∈Ioo (a-e) (a+e),F.EqAt G t) (ht : t≤a) (hF : F.SolvesAt t) :
    (F.spliceAt G a e he h).SolvesAt t := by
  have H {f g : ℝ→ℝ} (hfg : EqOn f g (Ioo (a-e) (a+e))) :
      splice a f g=ᶠ[𝓝 t] f := by
    rcases lt_or_eq_of_le ht with hh|rfl
    · exact splice_eventually_left hh
    · exact (splice_eventually_at he hfg).1
  obtain ⟨hp,hx,hu,hQ⟩ := hF
  change _∧_∧_∧_
  simp only [Control.spliceAt,splice,ite_eq_left ht]
  exact ⟨hp.congr_of_eventuallyEq (H (fun s hs=>(h s hs).1)),
    hx.congr_of_eventuallyEq (H (fun s hs=>(h s hs).2.1)),
    hu.congr_of_eventuallyEq (H (fun s hs=>(h s hs).2.2.1)),
    hQ.congr_of_eventuallyEq (H (fun s hs=>(h s hs).2.2.2.1))⟩

private theorem Control.splice_solves_right (F G : Control) {a e t : ℝ} (he : 0<e)
    (h : ∀ t∈Ioo (a-e) (a+e),F.EqAt G t) (ht : a<t) (hG : G.SolvesAt t) :
    (F.spliceAt G a e he h).SolvesAt t := by
  obtain ⟨hp,hx,hu,hQ⟩ := hG
  change _∧_∧_∧_
  simp only [Control.spliceAt,splice,ite_eq_right (not_le_of_gt ht)]
  exact ⟨hp.congr_of_eventuallyEq (splice_eventually_right ht),
    hx.congr_of_eventuallyEq (splice_eventually_right ht),
    hu.congr_of_eventuallyEq (splice_eventually_right ht),
    hQ.congr_of_eventuallyEq (splice_eventually_right ht)⟩


private def Control.shift (F : Control) (a : ℝ) : Control where
  p := fun t=>F.p (t-a)
  x := fun t=>F.x (t-a)
  u := fun t=>F.u (t-a)
  Q := fun t=>F.Q (t-a)
  rho := fun t=>F.rho (t-a)
  pS := F.pS.comp (contDiff_id.sub contDiff_const)
  xS := F.xS.comp (contDiff_id.sub contDiff_const)
  uS := F.uS.comp (contDiff_id.sub contDiff_const)
  QS := F.QS.comp (contDiff_id.sub contDiff_const)
  rhoS := F.rhoS.comp (contDiff_id.sub contDiff_const)
  uPos := fun t=>F.uPos (t-a)

private theorem Control.shift_solves (F : Control) (a t : ℝ) (h : F.SolvesAt (t-a)) :
    (F.shift a).SolvesAt t := by
  obtain ⟨hp,hx,hu,hQ⟩ := h
  have d := (hasDerivAt_id t).sub_const a
  exact ⟨by simpa [Control.shift,Function.comp_def] using hp.comp t d,
    by simpa [Control.shift,Function.comp_def] using hx.comp t d,
    by simpa [Control.shift,Function.comp_def] using hu.comp t d,
    by simpa [Control.shift,Function.comp_def] using hQ.comp t d⟩

private def ofProfile (F : Profile) (hP : ∀ t, 0<F.P t) : Control where
  p := F.p
  x := fun t=>-F.T t
  u := fun t=>1/F.P t
  Q := fun t=>F.r t*F.v t*F.P t
  rho := F.rho
  pS := F.p_smooth
  xS := F.T_smooth.neg
  uS := contDiff_const.div F.P_smooth (fun t=>(hP t).ne')
  QS := (F.r_smooth.mul F.v_smooth).mul F.P_smooth
  rhoS := F.rho_smooth
  uPos := fun t=>one_div_pos.mpr (hP t)

private theorem ofProfile_solves (F : Profile) (hP : ∀ t,0<F.P t) {t : ℝ}
    (h : F.SolvesAt t) : (ofProfile F hP).SolvesAt t := by
  obtain ⟨hp,hv,hPi,hT⟩ := h
  have hr := F.r_pos t
  have hpos := hP t
  refine ⟨?_,?_,?_,?_⟩
  · change HasDerivAt F.p (pRate (F.p t) (-F.T t) (1/F.P t) (F.r t*F.v t*F.P t) (F.rho t)) t
    convert hp using 1
    unfold pRate velocityRate
    field_simp [hr.ne',hpos.ne']
    ring
  · change HasDerivAt (fun s=>-F.T s) (xRate (F.p t) (-F.T t) (F.rho t)) t
    convert hT.neg using 1
    unfold xRate torsionRate
    ring
  · change HasDerivAt (fun s=>1/F.P s) (uRate (F.p t) (-F.T t) (1/F.P t) (F.rho t)) t
    convert (hasDerivAt_const t (1:ℝ)).div hPi hpos.ne' using 1
    unfold uRate piRate
    field_simp [hpos.ne']
    ring
  · change HasDerivAt (fun s=>F.r s*F.v s*F.P s) (QRate (F.p t) (-F.T t) (1/F.P t) (F.r t*F.v t*F.P t) (F.rho t)) t
    convert ((F.r_deriv t).mul hv).mul hPi using 1
    unfold QRate amplitudeRate piRate
    simp only [Pi.mul_apply]
    field_simp [hpos.ne']
    ring


private def stableControl (u h : ℝ→ℝ) (Y : ℝ→Vec3)
    (huS : ContDiff ℝ ∞ u) (hhS : ContDiff ℝ ∞ h)
    (hup : ∀ t,0<u t) (hY : ContDiff ℝ ∞ Y) : Control where
  p := fun t=>Y t 0
  x := fun t=>Y t 1
  u := u
  Q := fun t=>Y t 2
  rho := fun t=>Real.sqrt (StableSweep.regRad (u t) (h t) (Y t 0) (Y t 1))
  pS := (coord3 0).contDiff.comp hY
  xS := (coord3 1).contDiff.comp hY
  uS := huS
  QS := (coord3 2).contDiff.comp hY
  rhoS := by
    have hP : ContDiff ℝ ∞ (fun t=>StableSweep.regP (Y t 0)) :=
      (regularize_smooth _).comp ((coord3 0).contDiff.comp hY)
    have hP0 (t : ℝ) : 0<StableSweep.regP (Y t 0) :=
      lt_of_lt_of_le (by norm_num) (regularize_ge (by norm_num) _)
    have hx : ContDiff ℝ ∞ (fun t=>Y t 1) := (coord3 1).contDiff.comp hY
    have hA : ContDiff ℝ ∞ (fun t=>StableSweep.A (u t)) := by unfold StableSweep.A; fun_prop
    have hB : ContDiff ℝ ∞ (fun t=>StableSweep.B (u t)) := by unfold StableSweep.B; fun_prop
    have hr : ContDiff ℝ ∞ (fun t=>StableSweep.rad (u t) (h t) (StableSweep.regP (Y t 0)) (Y t 1)) := by
      unfold StableSweep.rad
      exact ((hA.mul (hx.pow 2)).add ((hB.mul hx).div hP (fun t=>(hP0 t).ne'))).add
        (hhS.div (contDiff_const.mul hP) (fun t=>mul_ne_zero (by norm_num) (hP0 t).ne'))
    have hr' : ContDiff ℝ ∞ (fun t=>StableSweep.regRad (u t) (h t) (Y t 0) (Y t 1)) :=
      (regularize_smooth _).comp hr
    exact hr'.sqrt (fun t=>(lt_of_lt_of_le (by norm_num [minRad] : (0:ℝ)<minRad/4)
      (regularize_ge (by norm_num [minRad]) _)).ne')
  uPos := hup

private theorem stableControl_solves_of_safe {u h : ℝ→ℝ} {Y : ℝ→Vec3}
    (huS : ContDiff ℝ ∞ u) (hhS : ContDiff ℝ ∞ h)
    (hup : ∀ t,0<u t) (hY : ContDiff ℝ ∞ Y) {t : ℝ}
    (hp0 : (1/2:ℝ)≤Y t 0) (hR : minRad/2≤StableSweep.rad (u t) (h t) (Y t 0) (Y t 1))
    (hd : HasDerivAt Y (StableSweep.coreField (u t) (h t) (Y t 0) (Y t 1) (Y t 2)) t)
    (hud : HasDerivAt u (u t*h t) t) :
    (stableControl u h Y huS hhS hup hY).SolvesAt t := by
  let p:=Y t 0
  let x:=Y t 1
  let Q:=Y t 2
  let u0:=u t
  let h0:=h t
  have hp : 0<p := lt_of_lt_of_le (by norm_num) hp0
  have hR0 : 0≤StableSweep.rad u0 h0 p x :=
    (by norm_num [minRad] : (0:ℝ)≤minRad/2).trans hR
  have he : StableSweep.regRad u0 h0 p x=StableSweep.rad u0 h0 p x := by
    unfold StableSweep.regRad StableSweep.regP
    rw [regularize_eq (by norm_num : (0:ℝ)<1/4) (by linarith [hp0] : 2*(1/4:ℝ)≤p)]
    exact regularize_eq (by norm_num [minRad]) (by linarith)
  have hSq : ((stableControl u h Y huS hhS hup hY).rho t)^2=StableSweep.rad u0 h0 p x := by
    change (Real.sqrt (StableSweep.regRad u0 h0 p x))^2=_
    rw [he,Real.sq_sqrt hR0]
  have hrho : (stableControl u h Y huS hhS hup hY).rho t=Real.sqrt (StableSweep.rad u0 h0 p x) := by
    change Real.sqrt (StableSweep.regRad u0 h0 p x)=_
    rw [he]
  have hD (i : Fin 3) : HasDerivAt (fun s=>Y s i)
      (StableSweep.coreField u0 h0 p x Q i) t := by
    convert (coord3 i).hasFDerivAt.comp_hasDerivAt t hd using 1 <;> rfl
  have hP' : HasDerivAt (fun s=>Y s 0) (StableSweep.speedP u0 h0 p x Q) t := by
    simpa [StableSweep.coreField] using hD 0
  have hX' : HasDerivAt (fun s=>Y s 1) (StableSweep.speed u0 h0 p x) t := by
    simpa [StableSweep.coreField] using hD 1
  have hQ' : HasDerivAt (fun s=>Y s 2) (Q*StableSweep.coefQ u0 h0 p x) t := by
    simpa [StableSweep.coreField] using hD 2
  refine ⟨?_,?_,?_,?_⟩
  · change HasDerivAt (fun t=>Y t 0) (pRate p x u0 Q ((stableControl u h Y huS hhS hup hY).rho t)) t
    convert hP' using 1
    rw [pRate,hSq]
    unfold StableSweep.speedP
    ring
  · change HasDerivAt (fun t=>Y t 1) (xRate p x ((stableControl u h Y huS hhS hup hY).rho t)) t
    convert hX' using 1
    unfold xRate StableSweep.speed
    rw [hSq,hrho]
    unfold StableSweep.rad StableSweep.A StableSweep.B
    field_simp [hp.ne']
    ring
  · change HasDerivAt u (uRate p x u0 ((stableControl u h Y huS hhS hup hY).rho t)) t
    convert hud using 1
    unfold uRate
    rw [hSq]
    unfold StableSweep.rad StableSweep.A StableSweep.B
    field_simp [hp.ne']
    ring
  · change HasDerivAt (fun t=>Y t 2) (QRate p x u0 Q ((stableControl u h Y huS hhS hup hY).rho t)) t
    convert hQ' using 1
    unfold QRate StableSweep.coefQ
    rw [hSq]
    unfold StableSweep.rad StableSweep.A StableSweep.B
    field_simp [hp.ne']
    ring


private theorem stableControl_solves {u h : ℝ→ℝ} {Y : ℝ→Vec3}
    (huS : ContDiff ℝ ∞ u) (hhS : ContDiff ℝ ∞ h)
    (hup : ∀ t,0<u t) (hY : ContDiff ℝ ∞ Y) {t : ℝ}
    (hu : u t∈Icc 0 StableSweep.uMax) (hh : |h t| ≤StableSweep.δ)
    (hr : StableSweep.region (u t) (Y t))
    (hd : HasDerivAt Y (StableSweep.coreField (u t) (h t) (Y t 0) (Y t 1) (Y t 2)) t)
    (hud : HasDerivAt u (u t*h t) t) :
    (stableControl u h Y huS hhS hup hY).SolvesAt t := by
  have hc := StableSweep.region_closed hr
  have hL := StableSweep.safeWall_eq ((by norm_num : (1/10:ℝ)≤6/31).trans (StableSweep.A_bounds hu).1)
  have hx : Y t 1∈Icc (StableSweep.wall (u t)) (1/2) := by simpa only [hL] using hc.2.1
  have hp : (1/2:ℝ)≤Y t 0 := by have H := (abs_le.mp hc.1).1; unfold StableSweep.δ at H; linarith
  exact stableControl_solves_of_safe huS hhS hup hY hp (StableSweep.rad_pos_in_region hu hc.1 hh hx) hd hud


private def zeroControl (Y : ℝ→Vec3) (hY : ContDiff ℝ ∞ Y)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) : Control where
  p := fun _=>1
  x := fun t=>Y t 0
  u := fun t=>regularize a (Y t 1)
  Q := fun t=>24*Real.sqrt (regularize b (Y t 2))
  rho := fun t=>Y t 0*Real.sqrt (regularize (1/5) (1-regularize a (Y t 1)))
  pS := contDiff_const
  xS := (coord3 0).contDiff.comp hY
  uS := (regularize_smooth _).comp ((coord3 1).contDiff.comp hY)
  QS := by
    have hz := (regularize_smooth b).comp ((coord3 2).contDiff.comp hY)
    exact contDiff_const.mul (hz.sqrt (fun t=>(lt_of_lt_of_le hb (regularize_ge hb _)).ne'))
  rhoS := by
    have hx := (coord3 0).contDiff.comp hY
    have hu := (regularize_smooth a).comp ((coord3 1).contDiff.comp hY)
    have hR := (regularize_smooth (1/5)).comp ((contDiff_const (c:=(1:ℝ))).sub hu)
    exact hx.mul (hR.sqrt (fun t=>(lt_of_lt_of_le (by norm_num : (0:ℝ)<1/5)
      (regularize_ge (by norm_num) _)).ne'))
  uPos := fun t=>lt_of_lt_of_le ha (regularize_ge ha _)

private theorem zeroControl_solves {Y : ℝ→Vec3} (hY : ContDiff ℝ ∞ Y)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) {t : ℝ}
    (hr : ScalarZeroPhase.region (Y t)) (hu : 2*a<Y t 1) (hz : 2*b<Y t 2)
    (hd : HasDerivAt Y (ScalarZeroPhase.field (Y t)) t) :
    (zeroControl Y hY a b ha hb).SolvesAt t := by
  let x:=Y t 0
  let u:=Y t 1
  let z:=Y t 2
  let F:=zeroControl Y hY a b ha hb
  have hx0 : 0<x := by linarith [hr.1]
  have hu0 : 0<u := hr.2.2.1
  have hz0 : 0<z := hr.2.2.2.2.1
  have hu1 : u<53/100 := hr.2.2.2.1
  have hU : F.u t=u := regularize_eq ha hu.le
  have hQ : F.Q t=24*Real.sqrt z := by
    change 24*Real.sqrt (regularize b (Y t 2))=_
    rw [regularize_eq hb hz.le]
  have hρ : F.rho t=x*Real.sqrt (1-u) := by
    change x*Real.sqrt (regularize (1/5) (1-regularize a (Y t 1)))=_
    rw [show regularize a (Y t 1)=u from hU,regularize_eq (by norm_num) (by linarith)]
  have hρsq : (F.rho t)^2=x^2*(1-u) := by
    rw [hρ,mul_pow,Real.sq_sqrt (by linarith)]
  have hdx (i : Fin 3) : HasDerivAt (fun s=>Y s i) (ScalarZeroPhase.field (Y t) i) t := by
    convert (coord3 i).hasFDerivAt.comp_hasDerivAt t hd using 1 <;> rfl
  have hX : HasDerivAt (fun s=>Y s 0) (zeroX x u) t := by simpa [ScalarZeroPhase.field,x,u] using hdx 0
  have hU' : HasDerivAt (fun s=>Y s 1) (zeroU x u) t := by simpa [ScalarZeroPhase.field,x,u] using hdx 1
  have hZ' : HasDerivAt (fun s=>Y s 2) (zeroZ x u z) t := by simpa [ScalarZeroPhase.field,x,u,z] using hdx 2
  have heU : F.u=ᶠ[𝓝 t] (fun s=>Y s 1) := by
    have hc : Continuous (fun s=>Y s 1) := (coord3 1).continuous.comp hY.continuous
    filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hu)] with s hs
    exact regularize_eq ha hs.le
  have heZ : F.Q=ᶠ[𝓝 t] (fun s=>24*Real.sqrt (Y s 2)) := by
    have hc : Continuous (fun s=>Y s 2) := (coord3 2).continuous.comp hY.continuous
    filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hz)] with s hs
    change 24*Real.sqrt (regularize b (Y s 2))=_
    rw [regularize_eq hb hs.le]
  have hQ' := ((hZ'.sqrt hz0.ne').const_mul 24).congr_of_eventuallyEq heZ
  refine ⟨?_,?_,?_,?_⟩
  · change HasDerivAt (fun _=>1) (pRate 1 x (F.u t) (F.Q t) (F.rho t)) t
    convert hasDerivAt_const t (1:ℝ) using 1
    rw [pRate,hU,hρsq]
    ring
  · change HasDerivAt (fun s=>Y s 0) (xRate 1 x (F.rho t)) t
    convert hX using 1
    unfold xRate zeroX
    rw [hρsq,hρ]
    ring
  · change HasDerivAt F.u (uRate 1 x (F.u t) (F.rho t)) t
    convert hU'.congr_of_eventuallyEq heU using 1
    unfold uRate zeroU
    rw [hU,hρsq]
    ring
  · change HasDerivAt F.Q (QRate 1 x (F.u t) (F.Q t) (F.rho t)) t
    convert hQ' using 1
    unfold QRate
    rw [hU,hQ,hρsq]
    have hs := Real.sqrt_pos.2 hz0
    change 24*Real.sqrt z*(1*(2*x^2-2*(x^2*(1-u))-1/2)-2*u*(x^2*1+x))=24*(zeroZ x u z/(2*Real.sqrt z))
    unfold zeroZ
    field_simp [hs.ne']
    nlinarith [Real.sq_sqrt hz0.le]

private theorem exists_positive_floor {f : ℝ→ℝ} (hf : Continuous f) {L : ℝ}
    (hL : 0≤L) (hp : ∀ t∈Icc (0:ℝ) L,0<f t) :
    ∃ a>0, ∀ t∈Icc (0:ℝ) L,2*a<f t := by
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0,left_mem_Icc.2 hL⟩ hf.continuousOn
  refine ⟨f t/4,by linarith [hp t ht],?_⟩
  intro s hs
  have hle : f t≤f s := hmin hs
  linarith [hp t ht,hle]

end ControlConstruction
namespace EntranceReconstruction

open BounceInterval ProfileGeometry ControlConstruction MeasureTheory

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
  all_goals simp only [id_eq, mul_one]
  all_goals congr 1
  all_goals ring

private theorem kasner_overlap {y : ℝ→Vec3} (hy0 : y 0=mkVec3 1 (4/3) 1)
    (hyd : ∀ t,HasDerivAt y (clampedFeedback t (y t)) t) :
    ∃ ε>0, ε≤1/100 ∧ EqOn y kasnerState (Icc (-ε) 0) := by
  have hnear : {t : ℝ | (2/5:ℝ)<Real.exp (-2*t) ∧ ‖kasnerState t‖^2<15}∈𝓝 0 := by
    apply ((isOpen_lt continuous_const (Real.continuous_exp.comp (continuous_const.mul continuous_id))).inter
      (isOpen_lt (kasnerState_smooth.continuous.norm.pow 2) continuous_const)).mem_nhds
    constructor
    · norm_num
    · change ‖kasnerState 0‖^2<15
      rw [EuclideanSpace.norm_sq_eq]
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


private theorem endpoint_bounds {y : ℝ→Vec3} (h : contains checkpoint65 (y (501/2000))) :
    y (501/2000) 0∈Ioo (4/5:ℝ) (11/10) ∧
    y (501/2000) 1∈Ioo (19/10:ℝ) (21/10) ∧
    y (501/2000) 2∈Ioo (9/20:ℝ) 1 := by
  obtain ⟨hx,hp,hz⟩ := h
  change (((checkpoint65).x.lo:ℝ)≤y (501/2000) 0 ∧ y (501/2000) 0≤((checkpoint65).x.hi:ℝ)) at hx
  change (((checkpoint65).P.lo:ℝ)≤y (501/2000) 1 ∧ y (501/2000) 1≤((checkpoint65).P.hi:ℝ)) at hp
  change (((checkpoint65).z.lo:ℝ)≤y (501/2000) 2 ∧ y (501/2000) 2≤((checkpoint65).z.hi:ℝ)) at hz
  have hxl : (4/5:ℝ)<((checkpoint65).x.lo:ℝ) := by simpa using rat_lt_real (show (4/5:ℚ)<(checkpoint65).x.lo by norm_num [checkpoint65,gridBox,gridInterval,Ivl.lo,Ivl.hi,D])
  have hxh : ((checkpoint65).x.hi:ℝ)<11/10 := by simpa using rat_lt_real (show (checkpoint65).x.hi<(11/10:ℚ) by norm_num [checkpoint65,gridBox,gridInterval,Ivl.lo,Ivl.hi,D])
  have hpl : (19/10:ℝ)<((checkpoint65).P.lo:ℝ) := by simpa using rat_lt_real (show (19/10:ℚ)<(checkpoint65).P.lo by norm_num [checkpoint65,gridBox,gridInterval,Ivl.lo,Ivl.hi,D])
  have hph : ((checkpoint65).P.hi:ℝ)<21/10 := by simpa using rat_lt_real (show (checkpoint65).P.hi<(21/10:ℚ) by norm_num [checkpoint65,gridBox,gridInterval,Ivl.lo,Ivl.hi,D])
  have hzl : (9/20:ℝ)<((checkpoint65).z.lo:ℝ) := by simpa using rat_lt_real (show (9/20:ℚ)<(checkpoint65).z.lo by norm_num [checkpoint65,gridBox,gridInterval,Ivl.lo,Ivl.hi,D])
  have hzh : ((checkpoint65).z.hi:ℝ)<1 := by simpa using rat_lt_real (show (checkpoint65).z.hi<(1:ℚ) by norm_num [checkpoint65,gridBox,gridInterval,Ivl.lo,Ivl.hi,D])
  exact ⟨⟨hxl.trans_le hx.1,hx.2.trans_lt hxh⟩,⟨hpl.trans_le hp.1,hp.2.trans_lt hph⟩,
    ⟨hzl.trans_le hz.1,hz.2.trans_lt hzh⟩⟩

private theorem exists_extended_bounce :
    ∃ (F : Profile) (y : ℝ→Vec3) (e : ℝ),
      0<e ∧ e≤1/100 ∧ ContDiff ℝ ∞ y ∧ y 0=mkVec3 1 (4/3) 1 ∧
      F.p=prescribedP ∧ (∀ t,0<F.P t) ∧
      (∀ t∈Icc (-e) (501/2000+e),F.SolvesAt t) ∧
      (∀ t∈Icc (-e) 0,F.r t=6*Real.exp (-t)∧F.p t= -1∧F.v t=3∧F.P t=4/3∧F.T t= -1∧F.rho t=1/2) ∧
      (∀ t∈Icc (501/2000:ℝ) (501/2000+e),F.P t=y t 1 ∧ F.T t= -y t 0 ∧
        F.rho t=Real.sqrt (feedbackRad (prescribedP t) (prescribedPD t) (y t 0) (y t 1) (y t 2)) ∧
        F.v t=24*Real.sqrt (y t 2)/(y t 1*F.r t) ∧
        HasDerivAt y (trueFeedback t (y t)) t) ∧
      y (501/2000) 0∈Ioo (4/5:ℝ) (11/10) ∧ y (501/2000) 1∈Ioo (19/10:ℝ) (21/10) ∧
      y (501/2000) 2∈Ioo (9/20:ℝ) 1 := by
  obtain ⟨y,hy0,hy,hd,hEnd,hInside⟩ := exists_bounce
  let F := bounceProfile y hy
  obtain ⟨eK,heK,heK₁,hK⟩ := bounce_kasner_data y hy hy0 hd
  have hCheck0 := hInside 0 (by norm_num : (0:ℝ)∈Icc 0 (501/2000))
  have hP0 : (1:ℝ)<y 0 1 := by linarith [hCheck0.2.1]
  have hz0 : (2/5:ℝ)<y 0 2 := by linarith [hCheck0.2.2.1]
  have hr0 : (1/5:ℝ)<rawSafeRad 0 (y 0) := by
    rw [rawSafeRad_eq _ _ hP0.le hz0.le]
    linarith [hCheck0.2.2.2]
  have hn0 : ‖y 0‖^2<15 := by
    rw [hy0,EuclideanSpace.norm_sq_eq]
    norm_num [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
  obtain ⟨e₀,he₀,hExt0⟩ := extends_at y hy hP0 hz0 hr0 hn0
  have hBd := endpoint_bounds hEnd
  let b : ℝ := 501/2000
  have hCheckB := hInside b (by dsimp [b]; norm_num)
  have hpB : (1:ℝ)<y b 1 := by linarith [hBd.2.1.1]
  have hzB : (2/5:ℝ)<y b 2 := by linarith [hBd.2.2.1]
  have hrB : (1/5:ℝ)<rawSafeRad b (y b) := by
    rw [rawSafeRad_eq _ _ hpB.le hzB.le]
    linarith [hCheckB.2.2.2]
  have hnB : ‖y b‖^2<15 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
    nlinarith [(hBd.1.1),(hBd.1.2),hBd.2.1.1,hBd.2.1.2,hBd.2.2.1,hBd.2.2.2,
      mul_nonneg (sub_nonneg.mpr hBd.1.2.le) (show 0≤y b 0+11/10 by linarith [hBd.1.1]),
      mul_nonneg (sub_nonneg.mpr hBd.2.1.2.le) (show 0≤y b 1+21/10 by linarith [hBd.2.1.1]),
      mul_nonneg (sub_nonneg.mpr hBd.2.2.2.le) (show 0≤y b 2+1 by linarith [hBd.2.2.1])]
  obtain ⟨e₁,he₁,hExtB⟩ := extends_at y hy hpB hzB hrB hnB
  let e := min eK (min (e₀/2) (e₁/2))
  have he : 0<e := lt_min heK (lt_min (by linarith) (by linarith))
  have heK' : e≤eK := min_le_left _ _
  have he₀' : e<e₀ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have he₁' : e<e₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  have hTrue {t : ℝ} (hExt : 1<y t 1∧2/5<y t 2∧1/5<rawSafeRad t (y t)∧‖y t‖^2<15) :
      HasDerivAt y (trueFeedback t (y t)) t ∧ 1<y t 1 ∧ 2/5<y t 2 ∧
      (1/5:ℝ)≤feedbackRad (prescribedP t) (prescribedPD t) (y t 0) (y t 1) (y t 2) := by
    have hr := hExt.2.2.1
    rw [rawSafeRad_eq _ _ hExt.1.le hExt.2.1.le] at hr
    exact ⟨(clampedFeedback_eq_of_safe t (y t) hExt.1.le hExt.2.1.le
      hExt.2.2.1.le hExt.2.2.2.le) ▸ hd t,hExt.1,hExt.2.1,hr.le⟩
  refine ⟨F,y,e,he,heK'.trans heK₁,hy,hy0,rfl,fun t=>safeP_pos (y t),?_,?_,?_,hBd⟩
  · intro t ht
    have HH : HasDerivAt y (trueFeedback t (y t)) t ∧ 1<y t 1 ∧ 2/5<y t 2 ∧
        (1/5:ℝ)≤feedbackRad (prescribedP t) (prescribedPD t) (y t 0) (y t 1) (y t 2) := by
      by_cases h0 : t<0
      · exact hTrue (hExt0 t ⟨by linarith [ht.1],by linarith⟩)
      · by_cases h1 : t≤b
        · have H := hInside t ⟨by linarith,h1⟩
          exact ⟨H.1,by linarith [H.2.1],by linarith [H.2.2.1],by linarith [H.2.2.2]⟩
        · exact hTrue (hExtB t ⟨by linarith,by dsimp [b]; linarith [ht.2]⟩)
    exact bounceProfile_solvesAt y hy HH.1 HH.2.1 HH.2.2.1 HH.2.2.2
  · intro t ht
    have h := hK t ⟨by linarith [ht.1],ht.2⟩
    exact ⟨h.2.1,h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
  · intro t ht
    have H := hTrue (hExtB t ⟨by dsimp [b]; linarith [ht.1],by dsimp [b]; linarith [ht.2]⟩)
    have hP := regularize_eq (c:=(1/2:ℝ)) (by norm_num) (by linarith [H.2.1] : 2*(1/2:ℝ)≤y t 1)
    have hz := regularize_eq (c:=(1/5:ℝ)) (by norm_num) (by linarith [H.2.2.1] : 2*(1/5:ℝ)≤y t 2)
    have hr : safeRho t (y t)=Real.sqrt (feedbackRad (prescribedP t) (prescribedPD t) (y t 0) (y t 1) (y t 2)) := by
      change Real.sqrt (regularize (1/10) (rawSafeRad t (y t)))=_
      rw [rawSafeRad_eq _ _ H.2.1.le H.2.2.1.le,regularize_eq (by norm_num) (by linarith [H.2.2.2])]
    exact ⟨hP,rfl,hr,by change 24*Real.sqrt (safeZ (y t))/(safeP (y t)*F.r t)=_; rw [show safeP (y t)=_ from hP,show safeZ (y t)=_ from hz],H.1⟩


private theorem prescribedPD_right {t : ℝ} (ht : 501/2000≤t) : prescribedPD t=0 := by
  unfold prescribedPD
  rw [smoothH_one (by linarith),smoothH_one (by linarith)]
  norm_num

private theorem unique_zero_field_right {f g : ℝ→Vec3} {e : ℝ} (he : 0<e)
    (hf : ContinuousOn f (Icc 0 e)) (hg : ContinuousOn g (Icc 0 e))
    (hfd : ∀ t∈Icc 0 e,HasDerivAt f (ScalarZeroPhase.clamped (f t)) t)
    (hgd : ∀ t∈Icc 0 e,HasDerivAt g (ScalarZeroPhase.clamped (g t)) t)
    (h0 : f 0=g 0) : EqOn f g (Icc 0 e) := by
  obtain ⟨N,hN⟩ := exists_nat_gt e
  obtain ⟨_,K,_,hK⟩ := finite_slab_bounds
    (fun (_:ℝ) y=>ScalarZeroPhase.clamped y) (ScalarZeroPhase.smooth_clamped.comp contDiff_snd)
    4 (by norm_num) (fun _ y h=>by simp [ScalarZeroPhase.clamped,BounceInterval.cut_eq_zero h]) N
  apply ODE_solution_unique_of_mem_Icc_right
    (v:=fun (_:ℝ) y=>ScalarZeroPhase.clamped y) (s:=fun _=>univ) (K:=K)
  · intro t ht
    exact (hK t ⟨by linarith [ht.1,Nat.cast_nonneg (α:=ℝ) N],ht.2.le.trans hN.le⟩).lipschitzOnWith
  · exact hf
  · exact fun t ht=>(hfd t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt
  · intro t ht; trivial
  · exact hg
  · exact fun t ht=>(hgd t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt
  · intro t ht; trivial
  · exact h0

private theorem zero_initial_region {X P z : ℝ}
    (hx : X∈Ioo (4/5:ℝ) (11/10)) (hP : P∈Ioo (19/10:ℝ) (21/10))
    (hz : z∈Ioo (9/20:ℝ) 1) :
    ScalarZeroPhase.region (mkVec3 X (1/P) z) := by
  have hp : 0<P := by linarith [hP.1]
  have hu : 1/P<53/100 := (div_lt_iff₀ hp).2 (by linarith [hP.1])
  simp only [ScalarZeroPhase.region,mkVec3_zero,mkVec3_one,mkVec3_two]
  exact ⟨by linarith [hx.1],hx.2,one_div_pos.mpr hp,hu,by linarith [hz.1],hz.2⟩

/-- The prescribed bounce and the scalar-zero flow genuinely agree on
a nonempty open interval, rather than merely matching their initial
values. -/
private theorem scalar_zero_overlap {F : Profile} {y : ℝ→Vec3} (hy : ContDiff ℝ ∞ y)
    (hPpos : ∀ t,0<F.P t) (hpres : F.p=prescribedP)
    {e : ℝ} (he : 0<e)
    (hSol : ∀ t∈Icc (501/2000:ℝ) (501/2000+e),
      F.P t=y t 1 ∧ F.T t= -y t 0 ∧
      F.rho t=Real.sqrt (feedbackRad (prescribedP t) (prescribedPD t) (y t 0) (y t 1) (y t 2)) ∧
      F.v t=24*Real.sqrt (y t 2)/(y t 1*F.r t) ∧
      HasDerivAt y (trueFeedback t (y t)) t)
    (hB : y (501/2000) 0∈Ioo (4/5:ℝ) (11/10) ∧
      y (501/2000) 1∈Ioo (19/10:ℝ) (21/10) ∧ y (501/2000) 2∈Ioo (9/20:ℝ) 1)
    (hsF : ∀ t∈Icc (501/2000:ℝ) (501/2000+e),F.SolvesAt t) :
    ∃ Y : ℝ→Vec3, ContDiff ℝ ∞ Y ∧
      (∀ t≥0,ScalarZeroPhase.region (Y t)) ∧
      (∀ t≥0,HasDerivAt Y (ScalarZeroPhase.field (Y t)) t) ∧
      ∃ a>0, a≤e ∧
      ∀ t∈Icc (0:ℝ) a,
        Y t=mkVec3 (y (501/2000+t) 0) (1/F.P (501/2000+t)) (y (501/2000+t) 2) := by
  let b : ℝ := 501/2000
  let V : ℝ→Vec3 := fun t=>mkVec3 (y (b+t) 0) (1/F.P (b+t)) (y (b+t) 2)
  have hb : b∈Icc b (b+e) := ⟨le_rfl,by linarith⟩
  have hpB := (hSol b hb).1
  have hV0 : ScalarZeroPhase.region (V 0) := by
    unfold V
    rw [add_zero,hpB]
    exact zero_initial_region hB.1 hB.2.1 hB.2.2
  obtain ⟨Y,hY0,hYs,hYr,hYd⟩ := ScalarZeroPhase.exists_solution (V 0) hV0
  have hs : ContDiff ℝ ∞ V := by
    have hy' : ContDiff ℝ ∞ (fun t=>y (b+t)) := hy.comp (contDiff_const.add contDiff_id)
    have hP' : ContDiff ℝ ∞ (fun t=>F.P (b+t)) := F.P_smooth.comp (contDiff_const.add contDiff_id)
    exact contDiff_mkVec3 ((coord3 0).contDiff.comp hy')
      (contDiff_const.div hP' (fun t=>(hPpos _).ne')) ((coord3 2).contDiff.comp hy')
  have hcont (i : Fin 3) : Continuous (fun t=>V t i) := (coord3 i).continuous.comp hs.continuous
  have hopen : IsOpen {t:ℝ|ScalarZeroPhase.region (V t)} :=
    (isOpen_lt continuous_const (hcont 0)).inter ((isOpen_lt (hcont 0) continuous_const).inter
      ((isOpen_lt continuous_const (hcont 1)).inter ((isOpen_lt (hcont 1) continuous_const).inter
        ((isOpen_lt continuous_const (hcont 2)).inter (isOpen_lt (hcont 2) continuous_const)))))
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hV0)
  let a := min (ε/2) e
  have ha : 0<a := lt_min (by linarith) he
  have hae : a≤e := min_le_right _ _
  have haε : a<ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hVreg (t : ℝ) (ht : t∈Icc (0:ℝ) a) : ScalarZeroPhase.region (V t) := by
    apply hsub
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt haε
  have hVd (t : ℝ) (ht : t∈Icc (0:ℝ) a) : HasDerivAt V (ScalarZeroPhase.clamped (V t)) t := by
    have ht' : b+t∈Icc b (b+e) := ⟨by linarith [ht.1],by linarith [ht.2,hae]⟩
    obtain ⟨hPe,hTe,hre,hve,hyd⟩ := hSol (b+t) ht'
    obtain ⟨hpd,hvd,hPd,hTd⟩ := hsF (b+t) ht'
    have hp : prescribedP (b+t)=1 := prescribedP_right (by linarith [ht.1])
    have hpd' : prescribedPD (b+t)=0 := prescribedPD_right (by linarith [ht.1])
    let x:=y (b+t) 0
    let P:=y (b+t) 1
    let z:=y (b+t) 2
    let u:=1/P
    have hP0 : 0<P := by dsimp [P]; rw [←hPe]; exact hPpos _
    have hVr := hVreg t ht
    have hVr' : ScalarZeroPhase.region (mkVec3 x u z) := by
      change ScalarZeroPhase.region (mkVec3 (y (b+t) 0) (1/y (b+t) 1) (y (b+t) 2))
      rw [←hPe]
      exact hVr
    simp only [ScalarZeroPhase.region,mkVec3_zero,mkVec3_one,mkVec3_two] at hVr'
    have hx0 : 0<x := by linarith [hVr'.1]
    have hu0 : 0≤1-u := by linarith [hVr'.2.2.2.1]
    have hz0 := hVr'.2.2.2.2.1
    have hr : feedbackRad 1 0 x P z=x^2*(1-u) := by
      unfold feedbackRad
      simp [u,pow_two]
    have hsqrt : Real.sqrt (feedbackRad 1 0 x P z)=x*Real.sqrt (1-u) := by
      rw [hr,Real.sqrt_mul (sq_nonneg x),Real.sqrt_sq hx0.le]
    have hxD : HasDerivAt (fun s=>y s 0) (feedbackX 1 0 x P z) (b+t) := by
      have H := (coord3 0).hasFDerivAt.comp_hasDerivAt (b+t) hyd
      convert H using 1
      · rfl
      · simp [trueFeedback,hp,hpd',x,P,z]
    have hzD : HasDerivAt (fun s=>y s 2) (feedbackZ 1 0 x P z) (b+t) := by
      have H := (coord3 2).hasFDerivAt.comp_hasDerivAt (b+t) hyd
      convert H using 1
      · rfl
      · simp [trueFeedback,hp,hpd',x,P,z]
    have hX : feedbackX 1 0 x P z=zeroX x u := by
      unfold feedbackX
      rw [hsqrt]
      unfold zeroX u
      field_simp [hP0.ne',hz0.ne']
      ring
    have hZ : feedbackZ 1 0 x P z=zeroZ x u z := by
      unfold feedbackZ zeroZ u
      field_simp [hP0.ne']
      ring
    have hUi : HasDerivAt (fun s=>1/F.P s) (zeroU x u) (b+t) := by
      convert (hasDerivAt_const (b+t) (1:ℝ)).div hPd (hPpos _).ne' using 1
      rw [hpres,hp,hPe,hTe,hre,hp,hpd']
      change zeroU x u= (0*P-1*piRate 1 P (-x) (Real.sqrt (feedbackRad 1 0 x P z)))/P^2
      unfold piRate zeroU
      rw [hsqrt,mul_pow,Real.sq_sqrt hu0]
      unfold u
      field_simp [hP0.ne']
      ring
    have hshift := (hasDerivAt_id t).const_add b
    have hxT : HasDerivAt (fun s=>y (b+s) 0) (zeroX x u) t := by
      rw [←hX]
      simpa [Function.comp_def] using hxD.comp t hshift
    have hzT : HasDerivAt (fun s=>y (b+s) 2) (zeroZ x u z) t := by
      rw [←hZ]
      simpa [Function.comp_def] using hzD.comp t hshift
    have huT : HasDerivAt (fun s=>1/F.P (b+s)) (zeroU x u) t := by
      simpa [Function.comp_def] using hUi.comp t hshift
    rw [ScalarZeroPhase.clamped_eq (ScalarZeroPhase.region_closed (hVreg t ht))]
    change HasDerivAt V (ScalarZeroPhase.field (mkVec3 x (1/F.P (b+t)) z)) t
    rw [hPe]
    convert mkVec3_derivative hxT huT hzT using 1
    simp [ScalarZeroPhase.field,u,P]
  have hYc (t : ℝ) (ht : t∈Icc (0:ℝ) a) : HasDerivAt Y (ScalarZeroPhase.clamped (Y t)) t := by
    rw [ScalarZeroPhase.clamped_eq (ScalarZeroPhase.region_closed (hYr t ht.1))]
    exact hYd t ht.1
  have H := unique_zero_field_right ha hYs.continuous.continuousOn hs.continuous.continuousOn hYc hVd hY0
  exact ⟨Y,hYs,hYr,hYd,a,ha,hae,fun t ht=>H ht⟩


private theorem zeroControl_coordinates {Y : ℝ→Vec3} (hs : ContDiff ℝ ∞ Y)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) {t : ℝ}
    (hr : ScalarZeroPhase.region (Y t)) (hu : 2*a<Y t 1) (hz : 2*b<Y t 2) :
    let C:=zeroControl Y hs a b ha hb
    C.p t=1 ∧ C.x t=Y t 0 ∧ C.u t=Y t 1 ∧ C.Q t=24*Real.sqrt (Y t 2) ∧
    C.rho t=Y t 0*Real.sqrt (1-Y t 1) := by
  dsimp only [zeroControl]
  have hu' : regularize a (Y t 1)=Y t 1 := regularize_eq ha hu.le
  have hz' : regularize b (Y t 2)=Y t 2 := regularize_eq hb hz.le
  rw [hu',hz',regularize_eq (by norm_num : (0:ℝ)<1/5) (by linarith [hr.2.2.2.1])]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private structure EntrancePrefix where
  F : Control
  e : ℝ
  ePos : 0<e
  eSmall : e≤1/100
  Y : ℝ→Vec3
  yS : ContDiff ℝ ∞ Y
  yRegion : ∀ t≥0,ScalarZeroPhase.region (Y t)
  yDeriv : ∀ t≥0,HasDerivAt Y (ScalarZeroPhase.field (Y t)) t
  t₀ : ℝ
  t₀Large : 1≤t₀
  entryX : Y t₀ 0<1/5
  entryU : Y t₀ 1<1/10
  entryQ : 24*Real.sqrt (Y t₀ 2)<StableSweep.δ/4
  solve : ∀ t∈Icc (-e) (501/2000+t₀+1/2),F.SolvesAt t
  kasner : ∀ t∈Icc (-e) 0,
    F.p t= -1∧F.x t=1∧F.u t=3/4∧F.Q t=24*Real.exp (-t)∧F.rho t=1/2
  scalarCollar : ∀ s∈Icc (t₀-1/2) (t₀+1/2),
    F.p (501/2000+s)=1∧F.x (501/2000+s)=Y s 0∧
    F.u (501/2000+s)=Y s 1∧F.Q (501/2000+s)=24*Real.sqrt (Y s 2)∧
    F.rho (501/2000+s)=Y s 0*Real.sqrt (1-Y s 1)

private theorem exists_entrance_prefix : Nonempty EntrancePrefix := by
  obtain ⟨F,y,e,he,heSmall,hy,hy0,hpres,hPpos,hFS,hK,hSol,hB⟩ := exists_extended_bounce
  obtain ⟨Y,hYs,hYr,hYd,a,ha,hae,hEq⟩ := scalar_zero_overlap hy hPpos hpres he hSol hB
    (fun t ht=>hFS t ⟨by linarith [ht.1],ht.2⟩)
  have hδ : 0<StableSweep.δ := by norm_num [StableSweep.δ]
  obtain ⟨t₀,ht₀,hx₀,hu₀,hz₀⟩ := ScalarZeroPhase.entry_late hYs hYr hYd (a+1) (1/10)
    ((StableSweep.δ/96)^2) (by norm_num) (by positivity)
  have ht₀' : a+1≤t₀ := (le_max_right _ _).trans ht₀
  have ht₀0 : 0≤t₀ := by linarith
  have hu₀' : Y t₀ 1<1/10 := hu₀.trans_le (min_le_right _ _)
  have hQ₀ : 24*Real.sqrt (Y t₀ 2)<StableSweep.δ/4 := by
    have h := (Real.sqrt_lt' (by positivity : 0<StableSweep.δ/96)).2 hz₀
    linarith
  have hcU : Continuous (fun t=>Y t 1) := (coord3 1).continuous.comp hYs.continuous
  have hcZ : Continuous (fun t=>Y t 2) := (coord3 2).continuous.comp hYs.continuous
  obtain ⟨d,hd,hfloor⟩ := exists_positive_floor hcU (show 0≤t₀+1 by linarith)
    (fun t ht=>(hYr t ht.1).2.2.1)
  obtain ⟨c,hc,hfloorZ⟩ := exists_positive_floor hcZ (show 0≤t₀+1 by linarith)
    (fun t ht=>(hYr t ht.1).2.2.2.2.1)
  let b : ℝ := 501/2000
  let A := ofProfile F hPpos
  let G := zeroControl Y hYs d c hd hc
  let B := G.shift b
  let spliceT := b+a/2
  let spliceE := a/4
  have he' : 0<spliceE := by dsimp [spliceE]; positivity
  have hGE (s : ℝ) (hs : s∈Icc (0:ℝ) (t₀+1)) :
      G.p s=1∧G.x s=Y s 0∧G.u s=Y s 1∧G.Q s=24*Real.sqrt (Y s 2)∧G.rho s=Y s 0*Real.sqrt (1-Y s 1) :=
    zeroControl_coordinates hYs hd hc (hYr s hs.1) (hfloor s hs) (hfloorZ s hs)
  have hAB : ∀ s∈Ioo (spliceT-spliceE) (spliceT+spliceE),A.EqAt B s := by
    intro s hs
    let t:=s-b
    have ht : t∈Icc (0:ℝ) a := by
      change b+a/2-a/4<s ∧ s<b+a/2+a/4 at hs
      change 0≤s-b ∧ s-b≤a
      have ha' : 0<a := ha
      have hs₁ : b+a/2-a/4<s := hs.1
      have hs₂ : s<b+a/2+a/4 := hs.2
      have ha4 : 0≤a/4 := div_nonneg ha'.le (by norm_num)
      have h1 : b≤b+a/2-a/4 := by
        rw [show b+a/2-a/4=b+a/4 by ring]
        exact le_add_of_nonneg_right ha4
      have h2 : b+a/2+a/4≤b+a := by
        rw [show b+a/2+a/4=b+a-a/4 by ring]
        exact sub_le_self _ ha4
      exact ⟨sub_nonneg.mpr (h1.trans hs₁.le),(sub_le_iff_le_add).2 (by simpa [add_comm] using hs₂.le.trans h2)⟩
    have ht' : t∈Icc (0:ℝ) (t₀+1) := ⟨ht.1,by linarith [ht.2,ht₀']⟩
    have hs' : s∈Icc b (b+e) := by dsimp [t] at ht; exact ⟨by linarith [ht.1],by linarith [ht.2,hae]⟩
    have hbt : b+t=s := by dsimp [t]; ring
    have hYeq := hEq t ht
    rw [hbt] at hYeq
    have H := hGE t ht'
    obtain ⟨hP,hT,hρ,hv,hdY⟩ := hSol s hs'
    have hp : prescribedP s=1 := prescribedP_right hs'.1
    have hpd : prescribedPD s=0 := prescribedPD_right hs'.1
    have hP0 : 0<y s 1 := by rw [←hP]; exact hPpos _
    have hX0 : 0<y s 0 := by
      have hR := (hYr t ht.1).1
      rw [hYeq,mkVec3_zero] at hR
      linarith
    have hu0 : 0≤1-1/F.P s := by
      have hR := (hYr t ht.1).2.2.2.1
      rw [hYeq,mkVec3_one] at hR
      linarith
    have hQr : F.r s*F.v s*F.P s=24*Real.sqrt (y s 2) := by
      rw [hv,hP]
      field_simp [(F.r_pos s).ne',hP0.ne']
    have hρr : F.rho s=y s 0*Real.sqrt (1-1/F.P s) := by
      rw [hρ,hp,hpd,←hP]
      have hr : feedbackRad 1 0 (y s 0) (F.P s) (y s 2)=(y s 0)^2*(1-1/F.P s) := by
        simp [feedbackRad,pow_two]
      rw [hr,Real.sqrt_mul (sq_nonneg (y s 0)),Real.sqrt_sq hX0.le]
    change F.p s=G.p t ∧ -F.T s=G.x t ∧ 1/F.P s=G.u t ∧
      F.r s*F.v s*F.P s=G.Q t ∧ F.rho s=G.rho t
    rw [H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2,hYeq,mkVec3_zero,mkVec3_one,mkVec3_two,hpres,hp,hT,hQr,hρr]
    norm_num
  let C := A.spliceAt B spliceT spliceE he' hAB
  refine ⟨⟨C,e,he,heSmall,Y,hYs,hYr,hYd,t₀,by linarith, hx₀,hu₀',hQ₀,?_,?_,?_⟩⟩
  · intro t ht
    by_cases h : t≤spliceT
    · exact A.splice_solves_left B he' hAB h
        (ofProfile_solves F hPpos (hFS t ⟨ht.1,by dsimp [spliceT,b] at *; linarith [hae]⟩))
    · have ht' : t-b∈Icc (0:ℝ) (t₀+1) := by
        dsimp [spliceT,b] at *
        constructor <;> linarith [ht.2]
      have hG := zeroControl_solves hYs hd hc (hYr (t-b) ht'.1)
        (hfloor _ ht') (hfloorZ _ ht') (hYd _ ht'.1)
      exact A.splice_solves_right B he' hAB (lt_of_not_ge h) (G.shift_solves b t hG)
  · intro t ht
    have h : t≤spliceT := by dsimp [spliceT,b]; linarith [ht.2,ha]
    obtain ⟨hr,hp,hv,hPi,hT,hρ⟩ := hK t ht
    change splice spliceT A.p B.p t= -1∧splice spliceT A.x B.x t=1∧
      splice spliceT A.u B.u t=3/4∧splice spliceT A.Q B.Q t=24*Real.exp (-t)∧
      splice spliceT A.rho B.rho t=1/2
    simp only [splice,ite_eq_left h,A,ofProfile,hp,hT,hPi,hr,hv,hρ]
    norm_num
    ring
  · intro s hs
    have ht : s∈Icc (0:ℝ) (t₀+1) := ⟨by linarith [hs.1,ht₀'],by linarith [hs.2]⟩
    have h : spliceT<b+s := by dsimp [spliceT]; linarith [hs.1,ht₀',ha]
    have heq : b+s-b=s := by ring
    change splice spliceT A.p B.p (b+s)=1∧splice spliceT A.x B.x (b+s)=Y s 0∧
      splice spliceT A.u B.u (b+s)=Y s 1∧splice spliceT A.Q B.Q (b+s)=24*Real.sqrt (Y s 2)∧
      splice spliceT A.rho B.rho (b+s)=Y s 0*Real.sqrt (1-Y s 1)
    simp only [splice,ite_eq_right (not_le_of_gt h),B,Control.shift,heq]
    exact hGE s ht


private def stopTime (e : ℝ) : ℝ→ℝ :=
  primitive (fun t=>1-Real.smoothTransition (t/e))

private theorem stopTime_smooth (e : ℝ) : ContDiff ℝ ∞ (stopTime e) :=
  primitive_smooth (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.div_const e)))

private theorem stopTime_deriv (e t : ℝ) : HasDerivAt (stopTime e)
    (1-Real.smoothTransition (t/e)) t :=
  primitive_deriv (continuous_const.sub (Real.smoothTransition.continuous.comp (continuous_id.div_const e))) t

private theorem stopTime_left {e t : ℝ} (he : 0<e) (ht : t≤0) : stopTime e t=t := by
  unfold stopTime primitive
  have H : (∫ u in (0:ℝ)..t, (1-Real.smoothTransition (u/e)))=∫ u in (0:ℝ)..t,(1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge ht]
    intro u hu
    change 1-Real.smoothTransition (u/e)=1
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu.2 he.le),sub_zero]
  rw [H,intervalIntegral.integral_const]
  simp

private theorem stopTime_right {e t : ℝ} (he : 0<e) (ht : e≤t) : stopTime e t=stopTime e e := by
  let f : ℝ→ℝ := fun t=>1-Real.smoothTransition (t/e)
  have hf : Continuous f := continuous_const.sub (Real.smoothTransition.continuous.comp (continuous_id.div_const e))
  have heq : (∫ s in e..t,f s)=0 := by
    calc
      _=(∫ s in e..t,(0:ℝ)) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht]
        intro s hs
        unfold f
        rw [Real.smoothTransition.one_of_one_le ((one_le_div he).2 hs.1),sub_self]
      _=0 := by simp
  have H := intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    (hf.intervalIntegrable 0 e) (hf.intervalIntegrable e t)
  rw [heq,add_zero] at H
  exact H.symm

private theorem stopTime_between {e t : ℝ} (he : 0<e) (ht : 0≤t) :
    0≤stopTime e t∧stopTime e t≤e := by
  have hmono : Monotone (stopTime e) := monotone_of_deriv_nonneg
    (fun t=>(stopTime_deriv e t).differentiableAt)
    (fun t=>by rw [(stopTime_deriv e t).deriv]; exact sub_nonneg.mpr (Real.smoothTransition.le_one _))
  have hun : Monotone (fun t=>t-stopTime e t) := monotone_of_deriv_nonneg
    (fun t=>((hasDerivAt_id t).sub (stopTime_deriv e t)).differentiableAt)
    (fun t=>by
      change 0≤deriv (fun s=> s-stopTime e s) t
      have hd : HasDerivAt (fun s=>s-stopTime e s) _ t := (hasDerivAt_id t).sub (stopTime_deriv e t)
      rw [hd.deriv]
      linarith [Real.smoothTransition.nonneg (t/e)])
  have h0 : stopTime e 0=0 := stopTime_left he le_rfl
  have h1 := hmono ht
  rw [h0] at h1
  have he' := hun he.le
  simp only [h0,sub_self] at he'
  have h2 : stopTime e e≤e := by linarith
  refine ⟨h1,?_⟩
  rcases le_total t e with ht'|ht'
  · exact (hmono ht').trans h2
  · rw [stopTime_right he ht']; exact h2

private theorem stopTime_abs {e t : ℝ} (he : 0<e) (ht : |t| ≤e) :
    |stopTime e t| ≤e := by
  rcases le_total t 0 with h|h
  · rw [stopTime_left he h]; exact ht
  · obtain ⟨h0,h1⟩ := stopTime_between he h
    rw [abs_of_nonneg h0]; exact h1

private def oldCoef (Y : Vec3) : ℝ := -3*Y 0+2*Y 0*(1-Y 0)*Y 1

private theorem oldCoef_bounds {Y : Vec3} (hr : ScalarZeroPhase.region Y) :
    oldCoef Y∈Icc (-4:ℝ) 0 := by
  obtain ⟨hxl,hxh,hul,huh,_,_⟩ := ScalarZeroPhase.region_closed hr
  have hx0 : 0≤Y 0 := by linarith
  have h1 : -(53/1000:ℝ)≤(1-Y 0)*Y 1 := by
    have he := mul_le_mul_of_nonneg_right (show -(1/10:ℝ)≤1-Y 0 by linarith) hul
    have hf := mul_le_mul_of_nonpos_left huh (show -(1/10:ℝ)≤0 by norm_num)
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0≤2*Y 0 by positivity)
  exact ⟨by unfold oldCoef; nlinarith [h2,hxh], (zeroU_coeff ⟨hxl,hxh⟩ ⟨hul,huh⟩).trans (by norm_num)⟩

private def stopU (E : EntrancePrefix) (a e : ℝ) : ℝ→ℝ :=
  fun t=>regularize a (E.Y (E.t₀+stopTime e t) 1)
private theorem stopU_pos (E : EntrancePrefix) {a e : ℝ} (ha : 0<a) (t : ℝ) :
    0<stopU E a e t := lt_of_lt_of_le ha (regularize_ge ha _)
private theorem stopU_smooth (E : EntrancePrefix) (a e : ℝ) : ContDiff ℝ ∞ (stopU E a e) :=
  (regularize_smooth _).comp ((coord3 1).contDiff.comp
    (E.yS.comp (contDiff_const.add (stopTime_smooth e))))

private def stopH (E : EntrancePrefix) (a e : ℝ) : ℝ→ℝ :=
  fun t=>deriv (stopU E a e) t/stopU E a e t
private theorem stopH_smooth (E : EntrancePrefix) {a e : ℝ} (ha : 0<a) :
    ContDiff ℝ ∞ (stopH E a e) :=
  (contDiff_infty_iff_deriv.mp (stopU_smooth E a e)).2.div
    (stopU_smooth E a e) (fun t=>(stopU_pos E ha t).ne')
private theorem stopU_ode (E : EntrancePrefix) {a e : ℝ} (ha : 0<a) (t : ℝ) :
    HasDerivAt (stopU E a e) (stopU E a e t*stopH E a e t) t := by
  have hd := ((stopU_smooth E a e).differentiable (by simp) t).hasDerivAt
  convert hd using 1
  unfold stopH
  field_simp [(stopU_pos E ha t).ne']

private theorem stopU_at (E : EntrancePrefix) {a e t : ℝ} (ha : 0<a)
    (hT : 0≤E.t₀+stopTime e t) (ha' : 2*a<E.Y (E.t₀+stopTime e t) 1) :
    stopU E a e t=E.Y (E.t₀+stopTime e t) 1∧
    stopH E a e t=(1-Real.smoothTransition (t/e))*oldCoef (E.Y (E.t₀+stopTime e t)) := by
  let s:=E.t₀+stopTime e t
  have hY : HasDerivAt (fun v=>E.Y v 1) (zeroU (E.Y s 0) (E.Y s 1)) s := by
    simpa [ScalarZeroPhase.field,s] using ScalarZeroPhase.coordinate_solution E.yDeriv 1 s hT
  have hT' := (stopTime_deriv e t).const_add E.t₀
  have hcomp := hY.comp t hT'
  have hc : Continuous (fun v=>E.Y (E.t₀+stopTime e v) 1) :=
    (coord3 1).continuous.comp (E.yS.continuous.comp (continuous_const.add (stopTime_smooth e).continuous))
  have hEq : stopU E a e=ᶠ[𝓝 t] (fun v=>E.Y (E.t₀+stopTime e v) 1) := by
    filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds ha')] with v hv
    exact regularize_eq ha hv.le
  have hd := hcomp.congr_of_eventuallyEq hEq
  have hu : stopU E a e t=E.Y s 1 := regularize_eq ha ha'.le
  refine ⟨hu,?_⟩
  unfold stopH
  rw [hd.deriv,hu]
  unfold zeroU oldCoef
  have hpos := (E.yRegion s hT).2.2.1
  field_simp [hpos.ne']
  ring


private def entryState (E : EntrancePrefix) : Vec3 :=
  mkVec3 1 (E.Y E.t₀ 0) (24*Real.sqrt (E.Y E.t₀ 2))

private def scalarState (E : EntrancePrefix) (t : ℝ) : Vec3 :=
  mkVec3 1 (E.Y t 0) (24*Real.sqrt (E.Y t 2))

private theorem scalarState_continuous (E : EntrancePrefix) : Continuous (scalarState E) := by
  unfold scalarState mkVec3
  have h0 : Continuous (fun _ : ℝ=>(1:ℝ) • basisVec3' 0) := continuous_const
  have hx : Continuous (fun t=>E.Y t 0) := (coord3 0).continuous.comp E.yS.continuous
  have hz : Continuous (fun t=>24*Real.sqrt (E.Y t 2)) := continuous_const.mul
    (Real.continuous_sqrt.comp ((coord3 2).continuous.comp E.yS.continuous))
  exact (h0.add (hx.smul continuous_const)).add (hz.smul continuous_const)

private theorem small_u_wall {u : ℝ} (hu : u∈Icc (0:ℝ) (1/10)) :
    StableSweep.wall u<1/20 := by
  have hU : u∈Icc 0 StableSweep.uMax := ⟨hu.1,hu.2.trans (by norm_num [StableSweep.uMax])⟩
  have ⟨hL0,hL1,hR,hD⟩ := StableSweep.wall_spec hU
  have hA : 0<StableSweep.A u := by linarith [(StableSweep.A_bounds hU).1]
  have hB : 0<StableSweep.B u := by unfold StableSweep.B; linarith [hu.2]
  have hr : minRad<StableSweep.baseRad u (1/20) := by
    unfold minRad StableSweep.baseRad StableSweep.A StableSweep.B
    nlinarith [hu.2]
  by_contra! H
  have hp : 0≤(StableSweep.wall u-1/20)*
      (StableSweep.A u*(StableSweep.wall u+1/20)+StableSweep.B u) :=
    mul_nonneg (sub_nonneg.mpr H) (by positivity)
  unfold StableSweep.baseRad at hR hr
  nlinarith only [hp,hR,hr]

private theorem entryState_region (E : EntrancePrefix) :
    StableSweep.region (E.Y E.t₀ 1) (entryState E) := by
  have hR := E.yRegion E.t₀ (by linarith [E.t₀Large])
  have hu : E.Y E.t₀ 1∈Icc (0:ℝ) (1/10) := ⟨hR.2.2.1.le,E.entryU.le⟩
  have hU : E.Y E.t₀ 1∈Icc 0 StableSweep.uMax := ⟨hu.1,hu.2.trans (by norm_num [StableSweep.uMax])⟩
  have hL := small_u_wall hu
  have he := StableSweep.safeWall_eq ((by norm_num : (1/10:ℝ)≤6/31).trans (StableSweep.A_bounds hU).1)
  unfold StableSweep.region entryState
  simp only [mkVec3_zero,mkVec3_one,mkVec3_two,he]
  exact ⟨⟨by norm_num [StableSweep.δ],by norm_num [StableSweep.δ]⟩,
    ⟨hL.trans hR.1,E.entryX.trans (by norm_num)⟩,
    ⟨by have hz:=hR.2.2.2.2.1; positivity,E.entryQ.trans_le (by norm_num [StableSweep.δ])⟩⟩

private def safeStopRegion (E : EntrancePrefix) (z : ℝ×Vec3) : Prop :=
  StableSweep.region (E.Y z.1 1) z.2 ∧
  minRad/2<StableSweep.rad (E.Y z.1 1) (oldCoef (E.Y z.1))
    (StableSweep.regP (z.2 0)) (z.2 1) ∧ ‖z.2‖^2<15

private theorem safeStopRegion_open (E : EntrancePrefix) : IsOpen {z:ℝ×Vec3|safeStopRegion E z} := by
  let u : ℝ×Vec3→ℝ := fun z=>E.Y z.1 1
  let p : ℝ×Vec3→ℝ := fun z=>z.2 0
  let x : ℝ×Vec3→ℝ := fun z=>z.2 1
  let Q : ℝ×Vec3→ℝ := fun z=>z.2 2
  let k : ℝ×Vec3→ℝ := fun z=>oldCoef (E.Y z.1)
  let P : ℝ×Vec3→ℝ := fun z=>StableSweep.regP (p z)
  have hu : Continuous u := (coord3 1).continuous.comp (E.yS.continuous.comp continuous_fst)
  have hp : Continuous p := (coord3 0).continuous.comp continuous_snd
  have hx : Continuous x := (coord3 1).continuous.comp continuous_snd
  have hQ : Continuous Q := (coord3 2).continuous.comp continuous_snd
  have hXold : Continuous (fun z:ℝ×Vec3=>E.Y z.1 0) := (coord3 0).continuous.comp (E.yS.continuous.comp continuous_fst)
  have hk : Continuous k := by
    change Continuous (fun z=> -3*(E.Y z.1 0)+2*(E.Y z.1 0)*(1-(E.Y z.1 0))*(u z))
    have h3 : Continuous (fun _ : ℝ×Vec3=>(-3:ℝ)) := continuous_const
    have h2 : Continuous (fun _ : ℝ×Vec3=>(2:ℝ)) := continuous_const
    have h1 : Continuous (fun _ : ℝ×Vec3=>(1:ℝ)) := continuous_const
    exact (h3.mul hXold).add (((h2.mul hXold).mul (h1.sub hXold)).mul hu)
  have hP : Continuous P := (regularize_smooth _).continuous.comp hp
  have hP0 (z : ℝ×Vec3) : 0<P z :=
    lt_of_lt_of_le (by norm_num) (regularize_ge (by norm_num) _)
  have hA : Continuous (fun z=>StableSweep.A (u z)) :=
    continuous_const.sub (hu.div_const 2)
  have hB : Continuous (fun z=>StableSweep.B (u z)) :=
    (continuous_const.sub (continuous_const.mul hu)).div_const 4
  have hR : Continuous (fun z=>StableSweep.rad (u z) (k z) (P z) (x z)) := by
    change Continuous (fun z=>StableSweep.A (u z)*(x z)^2+StableSweep.B (u z)*x z/P z+k z/(4*P z))
    exact ((hA.mul (hx.pow 2)).add ((hB.mul hx).div hP (fun z=>(hP0 z).ne'))).add
      (hk.div ((continuous_const (y:=(4:ℝ))).mul hP) (fun z=>mul_ne_zero (by norm_num) (hP0 z).ne'))
  have hW := StableSweep.safeWall_smooth.continuous.comp hu
  have hN : Continuous (fun z:ℝ×Vec3=>‖z.2‖^2) := continuous_snd.norm.pow 2
  exact (((isOpen_lt continuous_const hp).inter (isOpen_lt hp continuous_const)).inter
      (((isOpen_lt hW hx).inter (isOpen_lt hx continuous_const)).inter
        ((isOpen_lt continuous_const hQ).inter (isOpen_lt hQ continuous_const)))).inter
      ((isOpen_lt continuous_const hR).inter (isOpen_lt hN continuous_const))

private theorem entryState_safe (E : EntrancePrefix) :
    safeStopRegion E (E.t₀,entryState E) := by
  have hR := E.yRegion E.t₀ (by linarith [E.t₀Large])
  have hp0 : StableSweep.regP (entryState E 0)=1 := by
    unfold entryState StableSweep.regP
    rw [mkVec3_zero,regularize_eq (by norm_num) (by norm_num)]
  have hR' := (StableSweep.scalar_zero_rates (u:=E.Y E.t₀ 1) (x:=E.Y E.t₀ 0) (Q:=entryState E 2) hR.2.2.1.le
      (by linarith [hR.2.2.2.1]) (by linarith [hR.1])).1
  have hx : (1/20:ℝ)<E.Y E.t₀ 0 := hR.1
  have hu : E.Y E.t₀ 1<1/10 := E.entryU
  have hq : 24*Real.sqrt (E.Y E.t₀ 2)<StableSweep.δ/4 := E.entryQ
  refine ⟨entryState_region E,?_,?_⟩
  · change minRad/2<StableSweep.rad (E.Y E.t₀ 1) (oldCoef (E.Y E.t₀))
      (StableSweep.regP (entryState E 0)) (entryState E 1)
    rw [hp0,show entryState E 1=E.Y E.t₀ 0 from mkVec3_one _ _ _]
    rw [show oldCoef (E.Y E.t₀)=-3*E.Y E.t₀ 0+2*E.Y E.t₀ 0*(1-E.Y E.t₀ 0)*E.Y E.t₀ 1 from rfl,hR']
    have hx2 : (1/400:ℝ)≤(E.Y E.t₀ 0)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (show 0≤E.Y E.t₀ 0+1/20 by linarith)]
    have hu' : (9/10:ℝ)≤1-E.Y E.t₀ 1 := by linarith
    unfold minRad
    nlinarith [mul_le_mul hx2 hu' (by norm_num : (0:ℝ)≤9/10) (sq_nonneg (E.Y E.t₀ 0))]
  · unfold entryState
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three,mkVec3_zero,mkVec3_one,mkVec3_two,Real.norm_eq_abs,sq_abs]
    have hx' := E.entryX
    have hq0 : 0≤24*Real.sqrt (E.Y E.t₀ 2) := by positivity
    have hq1 : 24*Real.sqrt (E.Y E.t₀ 2)≤1 := by unfold StableSweep.δ at hq; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hx'.le) (show 0≤E.Y E.t₀ 0+1/5 by linarith),
      mul_nonneg (sub_nonneg.mpr hq1) (show 0≤24*Real.sqrt (E.Y E.t₀ 2)+1 by linarith)]

private theorem exists_stop_neighborhood (E : EntrancePrefix) :
    ∃ ε>0, ∀ s Z, |s-E.t₀|<ε→‖Z-entryState E‖<ε→safeStopRegion E (s,Z) := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp
    ((safeStopRegion_open E).mem_nhds (entryState_safe E))
  refine ⟨ε,hε,?_⟩
  intro s Z hs hZ
  apply hsub
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,dist_eq_norm]
  exact ⟨hs,hZ⟩


private theorem unique_clamped_left {u h : ℝ→ℝ} (hu : ContDiff ℝ ∞ u) (hh : ContDiff ℝ ∞ h)
    {f g : ℝ→Vec3} {e : ℝ} (he : 0<e)
    (hf : ContinuousOn f (Icc (-e) 0)) (hg : ContinuousOn g (Icc (-e) 0))
    (hfd : ∀ t∈Icc (-e) 0,HasDerivAt f (StableSweep.clampedField u h t (f t)) t)
    (hgd : ∀ t∈Icc (-e) 0,HasDerivAt g (StableSweep.clampedField u h t (g t)) t)
    (h0 : f 0=g 0) : EqOn f g (Icc (-e) 0) := by
  obtain ⟨N,hN⟩ := exists_nat_gt e
  obtain ⟨_,K,_,hK⟩ := finite_slab_bounds (StableSweep.clampedField u h)
    (StableSweep.smooth_clampedField hu hh) 4 (by norm_num)
    (fun t y hy=>by simp [StableSweep.clampedField,BounceInterval.cut_eq_zero hy]) N
  apply ODE_solution_unique_of_mem_Icc_left
    (v:=StableSweep.clampedField u h) (s:=fun _=>univ) (K:=K)
  · intro t ht
    exact (hK t ⟨by linarith [ht.1],by linarith [ht.2,Nat.cast_nonneg (α:=ℝ) N]⟩).lipschitzOnWith
  · exact hf
  · exact fun t ht=>(hfd t ⟨ht.1.le,ht.2⟩).hasDerivWithinAt
  · intro t ht; trivial
  · exact hg
  · exact fun t ht=>(hgd t ⟨ht.1.le,ht.2⟩).hasDerivWithinAt
  · intro t ht; trivial
  · exact h0

private theorem scalarState_derivative (E : EntrancePrefix) {s : ℝ} (hs : 0≤s) :
    HasDerivAt (scalarState E)
      (StableSweep.coreField (E.Y s 1) (oldCoef (E.Y s)) 1 (E.Y s 0)
        (24*Real.sqrt (E.Y s 2))) s := by
  let x:=E.Y s 0
  let u:=E.Y s 1
  let z:=E.Y s 2
  let Q:=24*Real.sqrt z
  have hR := E.yRegion s hs
  have hz : 0<z := hR.2.2.2.2.1
  have hx : 0≤x := by linarith [hR.1]
  have hu : 0≤u := hR.2.2.1.le
  have hu' : u≤1 := by linarith [hR.2.2.2.1]
  have hX : HasDerivAt (fun t=>E.Y t 0) (zeroX x u) s := by
    simpa [ScalarZeroPhase.field,x,u] using ScalarZeroPhase.coordinate_solution E.yDeriv 0 s hs
  have hZ : HasDerivAt (fun t=>E.Y t 2) (zeroZ x u z) s := by
    simpa [ScalarZeroPhase.field,x,u,z] using ScalarZeroPhase.coordinate_solution E.yDeriv 2 s hs
  have hQ : HasDerivAt (fun t=>24*Real.sqrt (E.Y t 2)) (Q*(-(1/2+2*x*u))) s := by
    convert (hZ.sqrt hz.ne').const_mul 24 using 1
    change Q*(-(1/2+2*x*u))=24*(zeroZ x u z/(2*Real.sqrt z))
    unfold Q zeroZ
    have hq := Real.sqrt_pos.2 hz
    field_simp [hq.ne']
    rw [Real.sq_sqrt hz.le]
    ring
  have h := StableSweep.scalar_zero_rates (Q:=Q) hu hu' hx
  unfold StableSweep.coreField
  rw [show oldCoef (E.Y s)=-3*x+2*x*(1-x)*u from rfl,h.2.1,h.2.2.1,h.2.2.2]
  exact mkVec3_derivative (hasDerivAt_const s (1:ℝ)) hX hQ

private theorem stop_control_constant (E : EntrancePrefix) {a e : ℝ} (_ha : 0<a) (he : 0<e)
    (h₀ : stopH E a e e=0) :
    ∀ t≥e,stopU E a e t=stopU E a e e∧stopH E a e t=0 := by
  intro t ht
  have hU (s : ℝ) (hs : e≤s) : stopU E a e s=stopU E a e e := by
    unfold stopU
    rw [stopTime_right he hs]
  refine ⟨hU t ht,?_⟩
  rcases eq_or_lt_of_le ht with rfl|ht'
  · exact h₀
  · have hEq : stopU E a e=ᶠ[𝓝 t] (fun _=>stopU E a e e) :=
      eventually_of_mem (Ioi_mem_nhds ht') (fun s hs=>hU s hs.le)
    have hd := ((hasDerivAt_const t (stopU E a e e)).congr_of_eventuallyEq hEq).deriv
    unfold stopH
    rw [hd,zero_div]


private structure StablePiece where
  F : Control
  e : ℝ
  ePos : 0<e
  eSmall : e≤1/100
  solve : ∀ t≥ -e,F.SolvesAt t
  kasner : ∀ t∈Icc (-e) 0,F.p t= -1∧F.x t=1∧F.u t=3/4∧F.Q t=24*Real.exp (-t)∧F.rho t=1/2
  start : ℝ
  startPos : 0<start
  u₀ : ℝ
  uPos : 0<u₀
  uMax : u₀≤StableSweep.uMax
  Y : ℝ→Vec3
  yS : ContDiff ℝ ∞ Y
  yRegion : ∀ t≥0,StableSweep.region u₀ (Y t)
  yDeriv : ∀ t≥0,HasDerivAt Y (StableSweep.coreField u₀ 0 (Y t 0) (Y t 1) (Y t 2)) t
  tail : ∀ t≥0,F.p (start+t)=Y t 0∧F.x (start+t)=Y t 1∧F.u (start+t)=u₀∧
    F.Q (start+t)=Y t 2∧F.rho (start+t)=Real.sqrt (StableSweep.rad u₀ 0 (Y t 0) (Y t 1))

private theorem exists_stopped_tail (E : EntrancePrefix) : Nonempty StablePiece := by
  obtain ⟨M,hM,hMbound⟩ := StableSweep.uniform_clamped_bound
  obtain ⟨ε,hε,hN⟩ := exists_stop_neighborhood E
  have hnearOld : {s:ℝ|‖scalarState E s-entryState E‖<ε}∈𝓝 E.t₀ := by
    have hc : Continuous (fun s=>‖scalarState E s-entryState E‖) :=
      ((scalarState_continuous E).sub continuous_const).norm
    have he : ‖scalarState E E.t₀-entryState E‖=0 := by simp [scalarState,entryState]
    exact hc.continuousAt.eventually (Iio_mem_nhds (by change ‖scalarState E E.t₀-entryState E‖<ε; rw [he]; exact hε))
  obtain ⟨η,hη,hηsub⟩ := Metric.mem_nhds_iff.mp hnearOld
  let d := min (1/4) (min (η/2) (ε/(2*(M+1))))
  have hd : 0<d := lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  have hd₁ : d≤1/4 := min_le_left _ _
  have hdη : d<η := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hdM : d≤ε/(2*(M+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hdε : d<ε := by
    have H := (le_div_iff₀ (show 0<2*(M+1) by positivity)).1 hdM
    nlinarith [mul_pos hM hd]
  have hMd : M*d<ε := by
    have H := (le_div_iff₀ (show 0<2*(M+1) by positivity)).1 hdM
    nlinarith [mul_pos hM hd]
  obtain ⟨a,ha,hfloor⟩ := exists_positive_floor ((coord3 1).continuous.comp E.yS.continuous)
    (show 0≤E.t₀+1 by linarith [E.t₀Large]) (fun t ht=>(E.yRegion t ht.1).2.2.1)
  let u := stopU E a d
  let h := stopH E a d
  have huS := stopU_smooth E a d
  have hhS := stopH_smooth E (e:=d) ha
  have hup (t : ℝ) : 0<u t := stopU_pos E ha t
  have hud (t : ℝ) : HasDerivAt u (u t*h t) t := stopU_ode E ha t
  have hParam (t : ℝ) (ht : |t| ≤d) :
      let s:=E.t₀+stopTime d t
      s∈Icc 0 (E.t₀+1) ∧ |s-E.t₀|<ε ∧ |s-E.t₀|<η ∧
      u t=E.Y s 1 ∧ h t=(1-Real.smoothTransition (t/d))*oldCoef (E.Y s) ∧
      u t∈Icc (0:ℝ) 1∧h t∈Icc (-4:ℝ) 0 := by
    dsimp only
    let s:=E.t₀+stopTime d t
    have hAbs := stopTime_abs hd ht
    have hb := abs_le.mp hAbs
    have hs : s∈Icc 0 (E.t₀+1) := by dsimp [s]; constructor <;> linarith [E.t₀Large,hd₁]
    have hSe : |s-E.t₀| ≤d := by dsimp [s]; rw [add_sub_cancel_left]; exact hAbs
    have H := stopU_at E ha hs.1 (hfloor s hs)
    have hR := E.yRegion s hs.1
    have hk := oldCoef_bounds hR
    have hθ : 1-Real.smoothTransition (t/d)∈Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),by linarith [Real.smoothTransition.nonneg (t/d)]⟩
    refine ⟨hs,hSe.trans_lt hdε,hSe.trans_lt hdη,H.1,H.2,?_,?_⟩
    · change stopU E a d t∈Icc 0 1
      rw [H.1]
      exact ⟨hR.2.2.1.le,by linarith [hR.2.2.2.1]⟩
    · change stopH E a d t∈Icc (-4) 0
      rw [H.2]
      exact ⟨by
        have he := mul_le_mul_of_nonpos_right hθ.2 hk.2
        nlinarith [hk.1,he],mul_nonpos_of_nonneg_of_nonpos hθ.1 hk.2⟩
  obtain ⟨Z,hZ0,hZS,hZd⟩ := exists_smooth_boundedSupport_solution
    (StableSweep.clampedField u h) (StableSweep.smooth_clampedField huS hhS)
    4 (by norm_num) (fun t y hy=>by simp [StableSweep.clampedField,BounceInterval.cut_eq_zero hy]) (entryState E)
  let dZ := fun t=>StableSweep.clampedField u h t (Z t)
  have hBound (t : ℝ) (ht : |t| ≤d) : ‖dZ t‖≤M :=
    hMbound (hParam t ht).2.2.2.2.2.1 (hParam t ht).2.2.2.2.2.2 (Z t)
  have hNear (t : ℝ) (ht : |t| ≤d) : ‖Z t-entryState E‖<ε := by
    have hD := abs_le.mp ht
    have H : ‖Z t-Z 0‖≤M* |t| := by
      rcases le_total 0 t with ht0|ht0
      · rw [abs_of_nonneg ht0]
        have H := norm_image_sub_le_of_norm_deriv_le_segment'
          (f:=Z) (f':=dZ) (a:=0) (b:=t) (fun s hs=>(hZd s).hasDerivWithinAt)
          (fun s hs=>hBound s (abs_le.mpr ⟨by linarith [hs.1],hs.2.le.trans hD.2⟩))
          t ⟨ht0,le_rfl⟩
        simpa using H
      · rw [abs_of_nonpos ht0,norm_sub_rev]
        have H := norm_image_sub_le_of_norm_deriv_le_segment'
          (f:=Z) (f':=dZ) (a:=t) (b:=0) (fun s hs=>(hZd s).hasDerivWithinAt)
          (fun s hs=>hBound s (abs_le.mpr ⟨hD.1.trans hs.1,by linarith [hs.2]⟩))
          0 ⟨ht0,le_rfl⟩
        simpa using H
    rw [←hZ0]
    exact (H.trans (mul_le_mul_of_nonneg_left ht hM.le)).trans_lt hMd
  have hSafe (t : ℝ) (V : Vec3) (ht : |t| ≤d) (hv : ‖V-entryState E‖<ε) :
      StableSweep.region (u t) V ∧ (1/2:ℝ)≤V 0 ∧
      minRad/2≤StableSweep.rad (u t) (h t) (V 0) (V 1) ∧ ‖V‖^2≤15 := by
    let s:=E.t₀+stopTime d t
    obtain ⟨hs,hSe,hSη,hu',hh',huR,hhR⟩ := hParam t ht
    have hOld := hN s V hSe hv
    have hreg : StableSweep.region (u t) V := by rw [hu']; exact hOld.1
    have hp : (1/2:ℝ)≤V 0 := by have h:=hreg.1.1; unfold StableSweep.δ at h; linarith
    have hRe : StableSweep.regP (V 0)=V 0 := regularize_eq (by norm_num) (by linarith)
    have hrad := hOld.2.1
    change minRad/2<StableSweep.rad (E.Y s 1) (oldCoef (E.Y s)) (StableSweep.regP (V 0)) (V 1) at hrad
    rw [hRe,←hu'] at hrad
    have hθ := Real.smoothTransition.nonneg (t/d)
    have hk := (oldCoef_bounds (E.yRegion s hs.1)).2
    have hhK : oldCoef (E.Y s)≤h t := by
      rw [hh']
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ hk]
    have hRle : StableSweep.rad (u t) (oldCoef (E.Y s)) (V 0) (V 1)≤
        StableSweep.rad (u t) (h t) (V 0) (V 1) := by
      have hh := div_le_div_of_nonneg_right hhK (show 0≤4*V 0 by linarith)
      unfold StableSweep.rad
      linarith
    exact ⟨hreg,hp,hrad.le.trans hRle,hOld.2.2.le⟩
  have hZcore (t : ℝ) (ht : |t| ≤d) :
      HasDerivAt Z (StableSweep.coreField (u t) (h t) (Z t 0) (Z t 1) (Z t 2)) t := by
    have H := hSafe t (Z t) ht (hNear t ht)
    rw [←StableSweep.clampedField_eq_safe H.2.1 H.2.2.1 H.2.2.2]
    exact hZd t
  have hHend : h d=0 := by
    have H := (hParam d (by rw [abs_of_pos hd])).2.2.2.2.1
    rw [H,div_self hd.ne',Real.smoothTransition.one,sub_self,zero_mul]
  have hConst := stop_control_constant E ha hd hHend
  let U := u d
  have hU0 : 0<U := hup d
  have hUMax : U≤StableSweep.uMax := (hParam d (by rw [abs_of_pos hd])).2.2.2.2.2.1.2.trans
    (by norm_num [StableSweep.uMax])
  let Y := fun t=>Z (d+t)
  let us := fun t=>u (d+t)
  let hs := fun t=>h (d+t)
  have hY0 : Y 0=Z d := by dsimp [Y]; rw [add_zero]
  have hYs : ContDiff ℝ ∞ Y := hZS.comp (contDiff_const.add contDiff_id)
  have hus : ContDiff ℝ ∞ us := huS.comp (contDiff_const.add contDiff_id)
  have hhs : ContDiff ℝ ∞ hs := hhS.comp (contDiff_const.add contDiff_id)
  have hShiftU (t : ℝ) (ht : 0≤t) : us t=U := (hConst (d+t) (by linarith)).1
  have hShiftH (t : ℝ) (ht : 0≤t) : hs t=0 := (hConst (d+t) (by linarith)).2
  have hYd (t : ℝ) : HasDerivAt Y (StableSweep.clampedField us hs t (Y t)) t := by
    have hshift : HasDerivAt (fun s=>d+s) 1 t := (hasDerivAt_id t).const_add d
    have H := (hZd (d+t)).scomp t hshift
    simpa [us,hs,Y,StableSweep.clampedField,Function.comp_def] using H
  have huSd (t : ℝ) (ht : 0≤t) : HasDerivAt us (us t*hs t) t := by
    have hshift : HasDerivAt (fun s=>d+s) 1 t := (hasDerivAt_id t).const_add d
    convert (hud (d+t)).comp t hshift using 1 <;> first | rfl | ring
  have huSreg (t : ℝ) (ht : 0≤t) : us t∈Icc 0 StableSweep.uMax := by rw [hShiftU t ht]; exact ⟨hU0.le,hUMax⟩
  have hhSreg (t : ℝ) (ht : 0≤t) : |hs t| ≤StableSweep.δ := by rw [hShiftH t ht,abs_zero]; norm_num [StableSweep.δ]
  have hInit : StableSweep.region (us 0) (Z d) := by
    have H := hSafe d (Z d) (by rw [abs_of_pos hd]) (hNear d (by rw [abs_of_pos hd]))
    rw [hShiftU 0 le_rfl]
    exact H.1
  have hYreg0 := StableSweep.stable_solution_region hus hhs huSreg hhSreg huSd (Z d) hInit Y hY0 hYs hYd
  have hYreg (t : ℝ) (ht : 0≤t) : StableSweep.region U (Y t) := by
    have H := hYreg0 t ht
    rwa [hShiftU t ht] at H
  have hYcore (t : ℝ) (ht : 0≤t) :
      HasDerivAt Y (StableSweep.coreField U 0 (Y t 0) (Y t 1) (Y t 2)) t := by
    have H := hYd t
    rw [StableSweep.clampedField_eq (huSreg t ht) (hhSreg t ht) (StableSweep.region_closed (hYreg0 t ht)),
      hShiftU t ht,hShiftH t ht] at H
    exact H
  have hZreg (t : ℝ) (ht : d≤t) : StableSweep.region (u t) (Z t) := by
    have H := hYreg (t-d) (sub_nonneg.mpr ht)
    have eq : d+(t-d)=t := by ring
    change StableSweep.region U (Z (d+(t-d))) at H
    rw [eq] at H
    change StableSweep.region (stopU E a d t) (Z t)
    rw [(hConst t ht).1]
    exact H
  have hZtail (t : ℝ) (ht : d≤t) :
      HasDerivAt Z (StableSweep.coreField (u t) (h t) (Z t 0) (Z t 1) (Z t 2)) t := by
    have huT : u t∈Icc 0 StableSweep.uMax := by change stopU E a d t∈_; rw [(hConst t ht).1]; exact ⟨hU0.le,hUMax⟩
    have hhT : |h t| ≤StableSweep.δ := by change |stopH E a d t| ≤_; rw [(hConst t ht).2,abs_zero]; norm_num [StableSweep.δ]
    rw [←StableSweep.clampedField_eq huT hhT (StableSweep.region_closed (hZreg t ht))]
    exact hZd t
  let C := stableControl u h Z huS hhS hup hZS
  have hCS (t : ℝ) (ht : -d≤t) : C.SolvesAt t := by
    by_cases htd : t≤d
    · have habs : |t| ≤d := abs_le.mpr ⟨ht,htd⟩
      have H := hSafe t (Z t) habs (hNear t habs)
      exact stableControl_solves_of_safe huS hhS hup hZS H.2.1 H.2.2.1 (hZcore t habs) (hud t)
    · have htd' := le_of_not_ge htd
      exact stableControl_solves huS hhS hup hZS
        (by rw [(hConst t htd').1]; exact ⟨hU0.le,hUMax⟩)
        (by rw [(hConst t htd').2,abs_zero]; norm_num [StableSweep.δ])
        (hZreg t htd') (hZtail t htd') (hud t)
  let O := fun t=>scalarState E (E.t₀+t)
  have hOd (t : ℝ) (ht : t∈Icc (-d) 0) :
      HasDerivAt O (StableSweep.clampedField u h t (O t)) t := by
    have hAbs : |t| ≤d := abs_le.mpr ⟨ht.1,by linarith [ht.2,hd]⟩
    have hLeft := stopTime_left hd ht.2
    have HP := hParam t hAbs
    rw [hLeft] at HP
    obtain ⟨hs,hSe,hSη,hu',hh',_,_⟩ := HP
    have hh'' : h t=oldCoef (E.Y (E.t₀+t)) := by
      rw [hh',Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht.2 hd.le),sub_zero,one_mul]
    have hOldNear : ‖O t-entryState E‖<ε := hηsub (by
      rw [Metric.mem_ball,Real.dist_eq]
      exact hSη)
    have HS := hSafe t (O t) hAbs hOldNear
    rw [StableSweep.clampedField_eq_safe HS.2.1 HS.2.2.1 HS.2.2.2,hu',hh'']
    have hshift : HasDerivAt (fun s=>E.t₀+s) 1 t := (hasDerivAt_id t).const_add E.t₀
    have H := (scalarState_derivative E hs.1).scomp t hshift
    convert H using 1
    · rfl
    · simp [O,scalarState,mkVec3_zero,mkVec3_one,mkVec3_two]
  have hZO : EqOn Z O (Icc (-d) 0) :=
    unique_clamped_left huS hhS hd hZS.continuous.continuousOn
      ((scalarState_continuous E).comp (continuous_const.add continuous_id)).continuousOn
      (fun t _=>hZd t) hOd (by rw [hZ0]; simp [O,scalarState,entryState])
  let L : ℝ := 501/2000+E.t₀
  let B := C.shift L
  let T := L-d/2
  let η' := d/4
  have hη' : 0<η' := by dsimp [η']; positivity
  have hAB : ∀ t∈Ioo (T-η') (T+η'),E.F.EqAt B t := by
    intro t ht
    let s:=t-L
    have hs : s∈Icc (-d) 0 := by dsimp [T,η',s] at ht ⊢; constructor <;> linarith [ht.1,ht.2]
    have hsAbs : |s| ≤d := abs_le.mpr ⟨hs.1,by linarith [hs.2,hd]⟩
    have hCOL := E.scalarCollar (E.t₀+s) ⟨by linarith [hs.1,hd₁],by linarith [hs.2]⟩
    have heqT : 501/2000+(E.t₀+s)=t := by dsimp [s,L]; ring
    rw [heqT] at hCOL
    have HP := hParam s hsAbs
    rw [stopTime_left hd hs.2] at HP
    obtain ⟨_,_,_,hu',hh',_,_⟩ := HP
    have hh'' : h s=oldCoef (E.Y (E.t₀+s)) := by
      rw [hh',Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs.2 hd.le),sub_zero,one_mul]
    have hZ := hZO hs
    have H := hSafe s (Z s) hsAbs (hNear s hsAbs)
    have hRE : StableSweep.regRad (u s) (h s) (Z s 0) (Z s 1)=StableSweep.rad (u s) (h s) (Z s 0) (Z s 1) := by
      unfold StableSweep.regRad StableSweep.regP
      rw [regularize_eq (by norm_num : (0:ℝ)<1/4) (by linarith [H.2.1])]
      exact regularize_eq (by norm_num [minRad]) (by linarith [H.2.2.1])
    have hROld := E.yRegion (E.t₀+s) (by linarith [E.t₀Large,hs.1,hd₁])
    have hρ : C.rho s=E.Y (E.t₀+s) 0*Real.sqrt (1-E.Y (E.t₀+s) 1) := by
      change Real.sqrt (StableSweep.regRad (u s) (h s) (Z s 0) (Z s 1))=_
      rw [hRE,hZ,hu',hh'']
      simp only [O,scalarState,mkVec3_zero,mkVec3_one]
      have H := (StableSweep.scalar_zero_rates (u:=E.Y (E.t₀+s) 1) (x:=E.Y (E.t₀+s) 0) (Q:=(Z s 2)) hROld.2.2.1.le
        (by linarith [hROld.2.2.2.1]) (by linarith [hROld.1])).1
      rw [show oldCoef (E.Y (E.t₀+s))=-3*E.Y (E.t₀+s) 0+2*E.Y (E.t₀+s) 0*(1-E.Y (E.t₀+s) 0)*E.Y (E.t₀+s) 1 from rfl,H,
        Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by linarith [hROld.1] : 0≤E.Y (E.t₀+s) 0)]
    change E.F.p t=C.p s∧E.F.x t=C.x s∧E.F.u t=C.u s∧E.F.Q t=C.Q s∧E.F.rho t=C.rho s
    rw [hρ,hCOL.1,hCOL.2.1,hCOL.2.2.1,hCOL.2.2.2.1,hCOL.2.2.2.2]
    change 1=Z s 0∧E.Y (E.t₀+s) 0=Z s 1∧E.Y (E.t₀+s) 1=u s∧
      24*Real.sqrt (E.Y (E.t₀+s) 2)=Z s 2∧_
    rw [hZ,hu']
    simp [O,scalarState]
  let F := E.F.spliceAt B T η' hη' hAB
  let start:=L+d
  have hStart : 0<start := by dsimp [start,L]; linarith [E.t₀Large,hd]
  refine ⟨⟨F,E.e,E.ePos,E.eSmall,?_,?_,start,hStart,U,hU0,hUMax,Y,hYs,hYreg,hYcore,?_⟩⟩
  · intro t ht
    by_cases h' : t≤T
    · exact E.F.splice_solves_left B hη' hAB h'
        (E.solve t ⟨ht,by dsimp [T,L] at h'; linarith [hd]⟩)
    · have ht' : -d≤t-L := by dsimp [T] at h'; linarith [hd]
      exact E.F.splice_solves_right B hη' hAB (lt_of_not_ge h') (C.shift_solves L t (hCS (t-L) ht'))
  · intro t ht
    have h' : t≤T := by dsimp [T,L]; linarith [ht.2,E.t₀Large,hd₁]
    change splice T E.F.p B.p t= -1∧splice T E.F.x B.x t=1∧splice T E.F.u B.u t=3/4∧
      splice T E.F.Q B.Q t=24*Real.exp (-t)∧splice T E.F.rho B.rho t=1/2
    simpa only [splice,ite_eq_left h'] using E.kasner t ht
  · intro t ht
    have h' : T<start+t := by dsimp [T,start]; linarith
    have eq : start+t-L=d+t := by dsimp [start]; ring
    have hD : d≤d+t := by linarith
    obtain ⟨huc,hhc⟩ := hConst (d+t) hD
    have hR := hYreg t ht
    have HC := StableSweep.region_closed hR
    have hL := StableSweep.safeWall_eq ((by norm_num : (1/10:ℝ)≤6/31).trans
      (StableSweep.A_bounds ⟨hU0.le,hUMax⟩).1)
    have hX : Y t 1∈Icc (StableSweep.wall U) (1/2) := by simpa only [hL] using HC.2.1
    have hp : (1/2:ℝ)≤Y t 0 := by have H:=hR.1.1; unfold StableSweep.δ at H; linarith
    have hr := StableSweep.rad_pos_in_region (h:=0) ⟨hU0.le,hUMax⟩ HC.1 (by norm_num [StableSweep.δ]) hX
    have hRE : StableSweep.regRad U 0 (Y t 0) (Y t 1)=StableSweep.rad U 0 (Y t 0) (Y t 1) := by
      unfold StableSweep.regRad StableSweep.regP
      rw [regularize_eq (by norm_num : (0:ℝ)<1/4) (by linarith)]
      exact regularize_eq (by norm_num [minRad]) (by linarith)
    change splice T E.F.p B.p (start+t)=Y t 0∧splice T E.F.x B.x (start+t)=Y t 1∧
      splice T E.F.u B.u (start+t)=U∧splice T E.F.Q B.Q (start+t)=Y t 2∧
      splice T E.F.rho B.rho (start+t)=_
    simp only [splice,ite_eq_right (not_le_of_gt h'),B,Control.shift,eq,C,stableControl]
    change Z (d+t) 0=Y t 0 ∧ Z (d+t) 1=Y t 1 ∧ u (d+t)=U ∧ Z (d+t) 2=Y t 2 ∧ _
    exact ⟨rfl,rfl,huc,rfl,by change Real.sqrt (StableSweep.regRad (u (d+t)) (h (d+t)) (Y t 0) (Y t 1))=_; have hu' : u (d+t)=U := huc; have hh' : h (d+t)=0 := hhc; rw [hu',hh',hRE]⟩


/-- A stable tail may be changed to any other allowed positive control
arbitrarily far out, with exact agreement on the prescribed entire
earlier time interval. -/
private theorem sweep_tail (P : StablePiece) (b L : ℝ)
    (hb : 0<b) (hbMax : b≤StableSweep.uMax) :
    ∃ Q : StablePiece, Q.u₀=b ∧ Q.e=P.e ∧ L<Q.start ∧
      (∀ t≤L,P.F.EqAt Q.F t) ∧ (∀ t≥P.start,(1/2:ℝ)<Q.F.p t) := by
  let T := max (P.start+1) (L+1)
  let k := T-P.start
  have hk : 1≤k := by dsimp [k,T]; linarith [le_max_left (P.start+1) (L+1)]
  have hLT : L+1≤T := le_max_right _ _
  have hT0 : 0<T := by linarith [hk,P.startPos]
  have hδ : 0<StableSweep.δ := by norm_num [StableSweep.δ]
  obtain ⟨S,hS,u,h,huS,hhS,hud,hRange,hUL,hHL,hUR,hHR⟩ :=
    StableSweep.exists_log_sweep P.uPos hb hδ
  have hup (t : ℝ) : 0<u t := (lt_min P.uPos hb).trans_le (hRange t).1
  have huR (t : ℝ) (_ht : 0≤t) : u t∈Icc 0 StableSweep.uMax :=
    ⟨(hup t).le,(hRange t).2.1.trans (max_le P.uMax hbMax)⟩
  have hhR (t : ℝ) (_ht : 0≤t) : |h t| ≤StableSweep.δ := (hRange t).2.2
  have hInit : StableSweep.region (u 0) (P.Y k) := by
    rw [hUL 0 le_rfl]
    exact P.yRegion k (by linarith)
  obtain ⟨Z,hZ0,hZS,hZd⟩ := exists_smooth_boundedSupport_solution (StableSweep.clampedField u h)
    (StableSweep.smooth_clampedField huS hhS) 4 (by norm_num)
    (fun t y hy=>by simp [StableSweep.clampedField,BounceInterval.cut_eq_zero hy]) (P.Y k)
  have hZreg := StableSweep.stable_solution_region huS hhS huR hhR (fun t _=>hud t)
    (P.Y k) hInit Z hZ0 hZS hZd
  have hZcore (t : ℝ) (ht : 0≤t) :
      HasDerivAt Z (StableSweep.coreField (u t) (h t) (Z t 0) (Z t 1) (Z t 2)) t := by
    rw [←StableSweep.clampedField_eq (huR t ht) (hhR t ht) (StableSweep.region_closed (hZreg t ht))]
    exact hZd t
  let A := fun t=>P.Y (k+t)
  have hAd (t : ℝ) (ht : t∈Icc (-(1/2):ℝ) 0) :
      HasDerivAt A (StableSweep.clampedField u h t (A t)) t := by
    have ht' : 0≤k+t := by linarith [ht.1,hk]
    have hshift : HasDerivAt (fun s=>k+s) 1 t := (hasDerivAt_id t).const_add k
    have H := (P.yDeriv (k+t) ht').scomp t hshift
    have hreg : StableSweep.region (u t) (A t) := by rw [hUL t ht.2]; exact P.yRegion _ ht'
    have hU : u t∈Icc 0 StableSweep.uMax := by rw [hUL t ht.2]; exact ⟨P.uPos.le,P.uMax⟩
    rw [StableSweep.clampedField_eq hU (hRange t).2.2 (StableSweep.region_closed hreg),
      hUL t ht.2,hHL t ht.2]
    simpa [A,Function.comp_def] using H
  have hZA : EqOn Z A (Icc (-(1/2):ℝ) 0) :=
    unique_clamped_left huS hhS (by norm_num) hZS.continuous.continuousOn
      (P.yS.continuous.comp (continuous_const.add continuous_id)).continuousOn
      (fun t _=>hZd t) hAd (by rw [hZ0]; simp [A])
  have hZregExt (t : ℝ) (ht : -(1/2:ℝ)≤t) : StableSweep.region (u t) (Z t) := by
    by_cases h' : 0≤t
    · exact hZreg t h'
    · rw [hUL t (le_of_not_ge h'),hZA ⟨ht,le_of_not_ge h'⟩]
      exact P.yRegion _ (by linarith)
  have hZcoreExt (t : ℝ) (ht : -(1/2:ℝ)≤t) :
      HasDerivAt Z (StableSweep.coreField (u t) (h t) (Z t 0) (Z t 1) (Z t 2)) t := by
    have hU : u t∈Icc 0 StableSweep.uMax :=
      ⟨(hup t).le,(hRange t).2.1.trans (max_le P.uMax hbMax)⟩
    rw [←StableSweep.clampedField_eq hU (hRange t).2.2 (StableSweep.region_closed (hZregExt t ht))]
    exact hZd t
  let C := stableControl u h Z huS hhS hup hZS
  have hCS (t : ℝ) (ht : -(1/2:ℝ)≤t) : C.SolvesAt t :=
    stableControl_solves huS hhS hup hZS
      ⟨(hup t).le,(hRange t).2.1.trans (max_le P.uMax hbMax)⟩
      (hRange t).2.2 (hZregExt t ht) (hZcoreExt t ht) (hud t)
  let B := C.shift T
  let a:=T-1/4
  let e : ℝ:=1/8
  have hEq : ∀ t∈Ioo (a-e) (a+e),P.F.EqAt B t := by
    intro t ht
    let s:=t-T
    have hs : s∈Icc (-(1/2):ℝ) 0 := by dsimp [a,e,s] at ht ⊢; constructor <;> linarith [ht.1,ht.2]
    have hs' : 0≤k+s := by linarith [hk,hs.1]
    have hPt := P.tail (k+s) hs'
    have hEqT : P.start+(k+s)=t := by dsimp [k,s]; ring
    rw [hEqT] at hPt
    have hZu := hUL s hs.2
    have hZh := hHL s hs.2
    have hZeq := hZA hs
    have hR := StableSweep.region_closed (hZregExt s hs.1)
    have hU : u s∈Icc 0 StableSweep.uMax := ⟨(hup s).le,(hRange s).2.1.trans (max_le P.uMax hbMax)⟩
    have hL' := StableSweep.safeWall_eq ((by norm_num : (1/10:ℝ)≤6/31).trans (StableSweep.A_bounds hU).1)
    have hx : Z s 1∈Icc (StableSweep.wall (u s)) (1/2) := by simpa only [hL'] using hR.2.1
    have hp : (1/2:ℝ)≤Z s 0 := by have h:=(hZregExt s hs.1).1.1; unfold StableSweep.δ at h; linarith
    have hr := StableSweep.rad_pos_in_region hU hR.1 (hRange s).2.2 hx
    have hRE : StableSweep.regRad (u s) (h s) (Z s 0) (Z s 1)=StableSweep.rad (u s) (h s) (Z s 0) (Z s 1) := by
      unfold StableSweep.regRad StableSweep.regP
      rw [regularize_eq (by norm_num : (0:ℝ)<1/4) (by linarith)]
      exact regularize_eq (by norm_num [minRad]) (by linarith)
    change P.F.p t=Z s 0∧P.F.x t=Z s 1∧P.F.u t=u s∧P.F.Q t=Z s 2∧
      P.F.rho t=Real.sqrt (StableSweep.regRad (u s) (h s) (Z s 0) (Z s 1))
    rw [hRE,hZu,hZh,hZeq]
    exact hPt
  have he : 0<e := by dsimp [e]; norm_num
  let F := P.F.spliceAt B a e he hEq
  let Y:=fun t=>Z (S+t)
  have hYs : ContDiff ℝ ∞ Y := hZS.comp (contDiff_const.add contDiff_id)
  have hYr (t : ℝ) (ht : 0≤t) : StableSweep.region b (Y t) := by
    have H := hZreg (S+t) (by linarith)
    rwa [hUR (S+t) (by linarith)] at H
  have hYd (t : ℝ) (ht : 0≤t) :
      HasDerivAt Y (StableSweep.coreField b 0 (Y t 0) (Y t 1) (Y t 2)) t := by
    have hshift : HasDerivAt (fun s=>S+s) 1 t := (hasDerivAt_id t).const_add S
    have H := (hZcore (S+t) (by linarith)).scomp t hshift
    rw [hUR (S+t) (by linarith),hHR (S+t) (by linarith)] at H
    simpa [Y,Function.comp_def] using H
  let start := T+S
  have hstart : 0<start := by dsimp [start]; linarith
  have hApos : 0<a := by dsimp [a]; linarith [hk,P.startPos]
  let Q : StablePiece := {
    F:=F,e:=P.e,ePos:=P.ePos,eSmall:=P.eSmall,
    solve:=by
      intro t ht
      by_cases h : t≤a
      · exact P.F.splice_solves_left B he hEq h (P.solve t ht)
      · exact P.F.splice_solves_right B he hEq (lt_of_not_ge h)
          (C.shift_solves T t (hCS (t-T) (by dsimp [a] at h; linarith)))
    kasner:=by
      intro t ht
      have h : t≤a := ht.2.trans hApos.le
      change splice a P.F.p B.p t= -1∧splice a P.F.x B.x t=1∧splice a P.F.u B.u t=3/4∧
        splice a P.F.Q B.Q t=24*Real.exp (-t)∧splice a P.F.rho B.rho t=1/2
      simpa only [splice,ite_eq_left h] using P.kasner t ht
    start:=start,startPos:=hstart,u₀:=b,uPos:=hb,uMax:=hbMax,
    Y:=Y,yS:=hYs,yRegion:=hYr,yDeriv:=hYd,
    tail:=by
      intro t ht
      have hh : a<start+t := by dsimp [a,start]; linarith
      have heT : start+t-T=S+t := by dsimp [start]; ring
      have heS : S≤S+t := by linarith
      have hR := StableSweep.region_closed (hYr t ht)
      have hU : b∈Icc 0 StableSweep.uMax := ⟨hb.le,hbMax⟩
      have hL' := StableSweep.safeWall_eq ((by norm_num : (1/10:ℝ)≤6/31).trans (StableSweep.A_bounds hU).1)
      have hx : Y t 1∈Icc (StableSweep.wall b) (1/2) := by simpa only [hL'] using hR.2.1
      have hp : (1/2:ℝ)≤Y t 0 := by have H:=(hYr t ht).1.1; unfold StableSweep.δ at H; linarith
      have hr := StableSweep.rad_pos_in_region (h:=0) hU hR.1 (by norm_num [StableSweep.δ]) hx
      have hre : StableSweep.regRad b 0 (Y t 0) (Y t 1)=StableSweep.rad b 0 (Y t 0) (Y t 1) := by
        unfold StableSweep.regRad StableSweep.regP
        rw [regularize_eq (by norm_num : (0:ℝ)<1/4) (by linarith)]
        exact regularize_eq (by norm_num [minRad]) (by linarith)
      change splice a P.F.p B.p (start+t)=Y t 0∧splice a P.F.x B.x (start+t)=Y t 1∧
        splice a P.F.u B.u (start+t)=b∧splice a P.F.Q B.Q (start+t)=Y t 2∧
        splice a P.F.rho B.rho (start+t)=_
      simp only [splice,ite_eq_right (not_le_of_gt hh),B,Control.shift,heT,C,stableControl]
      exact ⟨rfl,rfl,hUR (S+t) heS,rfl,by change Real.sqrt (StableSweep.regRad (u (S+t)) (h (S+t)) (Y t 0) (Y t 1))=_; rw [hUR (S+t) heS,hHR (S+t) heS,hre]⟩ }
  refine ⟨Q,rfl,rfl,by dsimp [Q,start]; linarith,?_,?_⟩
  · intro t ht
    have h : t≤a := by dsimp [a]; linarith
    change P.F.p t=splice a P.F.p B.p t∧P.F.x t=splice a P.F.x B.x t∧
      P.F.u t=splice a P.F.u B.u t∧P.F.Q t=splice a P.F.Q B.Q t∧P.F.rho t=splice a P.F.rho B.rho t
    simp [splice,h]
  · intro t ht
    change (1/2:ℝ)<splice a P.F.p B.p t
    by_cases h : t≤a
    · rw [splice,ite_eq_left h]
      have H := (P.tail (t-P.start) (sub_nonneg.mpr ht)).1
      rw [show P.start+(t-P.start)=t by ring] at H
      rw [H]
      have hp := (P.yRegion (t-P.start) (sub_nonneg.mpr ht)).1.1
      unfold StableSweep.δ at hp
      linarith
    · rw [splice,ite_eq_right h]
      have hs : -(1/2:ℝ)≤t-T := by dsimp [a] at h; linarith
      have hp := (hZregExt (t-T) hs).1.1
      change (1/2:ℝ)<Z (t-T) 0
      unfold StableSweep.δ at hp
      linarith


private theorem exponential_integral_bound {f : ℝ→ℝ} (hf : Continuous f) {a C : ℝ}
    (ha : 0<a) (hC : 0≤C) (h : ∀ t≥0,|f t| ≤C*Real.exp (-a*t))
    {t : ℝ} (ht : 0≤t) : |∫ s in (0:ℝ)..t,f s| ≤C/a := by
  have hGcont : Continuous (fun s=>C*Real.exp (-a*s)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hI := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) ht
    (hf.abs.intervalIntegrable 0 t) (hGcont.intervalIntegrable 0 t)
    (fun s hs=>h s hs.1)
  let G : ℝ→ℝ := fun s=> -(C/a)*Real.exp (-a*s)
  have hG (s : ℝ) : HasDerivAt G (C*Real.exp (-a*s)) s := by
    convert (((hasDerivAt_id s).const_mul (-a)).exp).const_mul (-(C/a)) using 1
    · rfl
    · change C*Real.exp (-a*s)=-(C/a)*(Real.exp (-a*s)*(-a*1))
      field_simp [ha.ne']
  have hGI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun s _=>(hG s).continuousAt.continuousWithinAt) (fun s _=>hG s)
    (hGcont.intervalIntegrable 0 t)
  have he : G t-G 0≤C/a := by
    dsimp [G]
    simp only [mul_zero,Real.exp_zero,mul_one]
    have hpos : 0≤C/a*Real.exp (-a*t) := by positivity
    linarith
  have hGbound : (∫ s in (0:ℝ)..t,C*Real.exp (-a*s))≤C/a := by rw [hGI]; exact he
  exact (intervalIntegral.abs_integral_le_integral_abs (μ:=MeasureTheory.volume) ht).trans
    (hI.trans hGbound)

private theorem integral_exp_linear {f : ℝ→ℝ} (hf : Continuous f) (k C a : ℝ)
    (ha : 0<a) (hC : 0≤C) (h : ∀ t≥0,|f t-k| ≤C*Real.exp (-a*t))
    {t : ℝ} (ht : 0≤t) :
    Real.exp (-(C/a))*Real.exp (k*t)≤Real.exp (∫ s in (0:ℝ)..t,f s) ∧
    Real.exp (∫ s in (0:ℝ)..t,f s)≤Real.exp (C/a)*Real.exp (k*t) := by
  have hI := exponential_integral_bound (f:=fun s=>f s-k) (hf.sub continuous_const) ha hC h ht
  change |∫ s in (0:ℝ)..t,(f s-k)| ≤C/a at hI
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable 0 t) (intervalIntegrable_const (μ:=MeasureTheory.volume)),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hI
  have hb := abs_le.mp hI
  constructor
  · rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hb.1])
  · rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hb.2])

private theorem coefficient_equilibrium (α : Icc (0:ℝ) 1) :
    StableSweep.coefQ (StableSweep.targetU α) 0 1 (targetX α)= -(targetSigma α-1) := by
  let x:=targetX α
  let rho:=targetRho α
  let u:=StableSweep.targetU α
  have hR := (StableSweep.targetEquilibrium α).2.1
  change StableSweep.baseRad u x=rho^2 at hR
  unfold StableSweep.baseRad StableSweep.A StableSweep.B at hR
  change StableSweep.coefQ u 0 1 x= -(3/2+2*x^2-2*rho^2+3*x-1)
  unfold StableSweep.coefQ
  nlinarith only [hR]

private theorem coefQ_continuity_bound {u p x x₀ : ℝ} (hu : u∈Icc 0 StableSweep.uMax)
    (_hp : |p-1| ≤StableSweep.δ) (hx : x∈Icc (0:ℝ) (1/2)) (hx₀ : x₀∈Icc (0:ℝ) (1/2)) :
    |StableSweep.coefQ u 0 p x-StableSweep.coefQ u 0 1 x₀| ≤
      10*(|p-1| +|x-x₀|) := by
  have hu2 : u≤2 := by have h:=hu.2; unfold StableSweep.uMax at h; linarith
  have hU : |u| ≤2 := by rw [abs_of_nonneg hu.1]; exact hu2
  have hx2 : x^2≤1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0≤x+1/2)]
  have hB : |u*x^2+1/2| ≤1 := by
    have hp0 : 0≤u*x^2+1/2 := by linarith [mul_nonneg hu.1 (sq_nonneg x)]
    rw [abs_of_nonneg hp0]
    have he := mul_le_mul hu2 hx2 (sq_nonneg x) (by norm_num : (0:ℝ)≤2)
    nlinarith
  have hA : |3/2+u| ≤7/2 := by rw [abs_of_nonneg (by linarith [hu.1])]; linarith
  have hs : |x+x₀| ≤1 := by rw [abs_of_nonneg (by linarith [hx.1,hx₀.1])]; linarith [hx.2,hx₀.2]
  have hSquare : |x^2-x₀^2| ≤ |x-x₀| := by
    rw [show x^2-x₀^2=(x-x₀)*(x+x₀) by ring,abs_mul]
    exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans_eq (mul_one _)
  have he : StableSweep.coefQ u 0 p x-StableSweep.coefQ u 0 1 x₀=
      -(3/2+u)*(x-x₀)-(p-1)*(u*x^2+1/2)-u*(x^2-x₀^2) := by
    unfold StableSweep.coefQ
    ring
  have H₁ : |(-(3/2+u))*(x-x₀)| ≤(7/2)* |x-x₀| := by
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_right hA (abs_nonneg _)
  have H₂ : |(p-1)*(u*x^2+1/2)| ≤ |p-1| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hB (abs_nonneg _)).trans_eq (mul_one _)
  have H₃ : |u*(x^2-x₀^2)| ≤2* |x-x₀| := by
    rw [abs_mul]
    exact mul_le_mul hU hSquare (abs_nonneg _) (by norm_num)
  have htri (a b:ℝ) : |a-b| ≤ |a|+|b| := by simpa using (abs_sub_le a 0 b)
  rw [he]
  calc
    _ ≤ |(-(3/2+u))*(x-x₀)-(p-1)*(u*x^2+1/2)| + |u*(x^2-x₀^2)| := htri _ _
    _ ≤ |(-(3/2+u))*(x-x₀)| + |(p-1)*(u*x^2+1/2)| + |u*(x^2-x₀^2)| := add_le_add_left (htri _ _) _
    _ ≤ _ := by linarith only [H₁,H₂,H₃,abs_nonneg (p-1),abs_nonneg (x-x₀)]

private theorem radius_tail_solution (P : StablePiece) {t : ℝ} (ht : 0≤t) :
    P.F.radius (P.start+t)=P.F.radius P.start*
      Real.exp (∫ s in (0:ℝ)..t,P.Y s 0) := by
  let f : ℝ→ℝ := fun t=>P.F.radius (P.start+t)
  let k : ℝ→ℝ := fun t=>P.Y t 0
  have hk : Continuous k := (coord3 0).continuous.comp P.yS.continuous
  have hd (s : ℝ) (hs : s∈Icc (0:ℝ) t) : HasDerivAt f (k s*f s) s := by
    have H := ((P.F.toProfile.r_deriv (P.start+s))).comp s ((hasDerivAt_id s).const_add P.start)
    change HasDerivAt (fun s=>P.F.radius (P.start+s)) (P.F.radius (P.start+s)*P.F.p (P.start+s)*1) s at H
    rw [(P.tail s hs.1).1,mul_comm (P.F.radius (P.start+s)) (P.Y s 0),mul_one] at H
    exact H
  have H := scalar_linear_solution ht f k hk hd
  simpa [f,k] using H

private structure TailRates (P : StablePiece) (α : Icc (0:ℝ) 1) where
  rLo : ℝ
  rHi : ℝ
  qLo : ℝ
  qHi : ℝ
  rLoPos : 0<rLo
  rHiPos : 0<rHi
  qLoPos : 0<qLo
  qHiPos : 0<qHi
  Cp : ℝ
  Cx : ℝ
  CpPos : 0<Cp
  CxPos : 0<Cx
  radial : ∀ t≥0,rLo*Real.exp t≤P.F.radius (P.start+t) ∧
    P.F.radius (P.start+t)≤rHi*Real.exp t
  amplitude : ∀ t≥0,qLo*Real.exp (-(targetSigma α-1)*t)≤P.Y t 2∧
    P.Y t 2≤qHi*Real.exp (-(targetSigma α-1)*t)
  convergence : ∀ t≥0,|P.Y t 0-1| ≤Cp*Real.exp (-t/2) ∧
    |P.Y t 1-targetX α| ≤Cx*Real.exp (-t/8)

private theorem tail_rates (P : StablePiece) (α : Icc (0:ℝ) 1)
    (hU : P.u₀=StableSweep.targetU α) : Nonempty (TailRates P α) := by
  have hu : P.u₀∈Icc 0 StableSweep.uMax := ⟨P.uPos.le,P.uMax⟩
  have hreg (t : ℝ) (ht : 0≤t) : StableSweep.region (StableSweep.targetU α) (P.Y t) := by
    rw [←hU]; exact P.yRegion t ht
  have hD (t : ℝ) (ht : 0≤t) :
      HasDerivAt P.Y (StableSweep.coreField (StableSweep.targetU α) 0 (P.Y t 0) (P.Y t 1) (P.Y t 2)) t := by
    rw [←hU]; exact P.yDeriv t ht
  obtain ⟨Cp,Cx,hCp,hCx,hDecay⟩ := StableSweep.tail_exponential_convergence α P.yS hreg hD
  let D := 10*(Cp+Cx)
  have hD0 : 0<D := by dsimp [D]; positivity
  let k : ℝ→ℝ := fun t=>StableSweep.coefQ P.u₀ 0 (P.Y t 0) (P.Y t 1)
  have hpC : Continuous (fun t=>P.Y t 0) := (coord3 0).continuous.comp P.yS.continuous
  have hxC : Continuous (fun t=>P.Y t 1) := (coord3 1).continuous.comp P.yS.continuous
  have hk : Continuous k := by
    have H : Continuous (fun t=> -(3/2+P.u₀)*P.Y t 1-P.Y t 0*(P.u₀*(P.Y t 1)^2+1/2)) :=
      (continuous_const.mul hxC).sub (hpC.mul ((continuous_const.mul (hxC.pow 2)).add continuous_const))
    simpa [k,StableSweep.coefQ] using H
  have hkErr (t : ℝ) (ht : 0≤t) :
      |k t-(-(targetSigma α-1))| ≤D*Real.exp (-(1/8:ℝ)*t) := by
    have hc := StableSweep.region_closed (P.yRegion t ht)
    have hL := StableSweep.safeWall_eq ((by norm_num : (1/10:ℝ)≤6/31).trans (StableSweep.A_bounds hu).1)
    have hx : P.Y t 1∈Icc (0:ℝ) (1/2) := by
      have h := hc.2.1.1
      rw [hL] at h
      exact ⟨(StableSweep.wall_spec hu).1.le.trans h,hc.2.1.2⟩
    have hx₀ : targetX α∈Icc (0:ℝ) (1/2) := by
      have H := (targetX_spec α).1
      exact ⟨by linarith [H.1],by linarith [H.2]⟩
    have H := coefQ_continuity_bound hu hc.1 hx hx₀
    rw [hU,coefficient_equilibrium] at H
    have HP := (hDecay t ht).2.2.1
    have HX := (hDecay t ht).2.2.2
    have hExp : Real.exp (-t/2)≤Real.exp (-(1/8:ℝ)*t) := Real.exp_le_exp.mpr (by linarith)
    have hp' := HP.trans (mul_le_mul_of_nonneg_left hExp hCp.le)
    change |k t-(-(targetSigma α-1))| ≤_
    have He : |k t-(-(targetSigma α-1))| ≤10*(|P.Y t 0-1| +|P.Y t 1-targetX α|) := by
      simpa [k,hU] using H
    dsimp [D]
    have HX' : |P.Y t 1-targetX α| ≤Cx*Real.exp (-(1/8:ℝ)*t) := by convert HX using 3; ring
    nlinarith only [He,hp',HX']
  have hQsol (t : ℝ) (ht : 0≤t) : P.Y t 2=P.Y 0 2*Real.exp (∫ s in (0:ℝ)..t,k s) := by
    exact scalar_linear_solution ht (fun t=>P.Y t 2) k hk
      (fun s hs=>by simpa [StableSweep.coreField,k,mul_comm,hU] using StableSweep.zeroControl_coord hD 2 s hs.1)
  let R₀ := P.F.radius P.start
  let Q₀ := P.Y 0 2
  have hR₀ : 0<R₀ := P.F.radius_pos _
  have hQ₀ : 0<Q₀ := (P.yRegion 0 le_rfl).2.2.1
  let rLo:=R₀*Real.exp (-(Cp/(1/2)))
  let rHi:=R₀*Real.exp (Cp/(1/2))
  let qLo:=Q₀*Real.exp (-(D/(1/8)))
  let qHi:=Q₀*Real.exp (D/(1/8))
  refine ⟨⟨rLo,rHi,qLo,qHi,by dsimp [rLo]; positivity,by dsimp [rHi]; positivity,
    by dsimp [qLo]; positivity,by dsimp [qHi]; positivity,Cp,Cx,hCp,hCx,?_,?_,?_⟩⟩
  · intro t ht
    have hpBound (s : ℝ) (hs : 0≤s) : |P.Y s 0-1| ≤Cp*Real.exp (-(1/2:ℝ)*s) := by
      convert (hDecay s hs).2.2.1 using 3
      ring
    have H := integral_exp_linear hpC 1 Cp (1/2) (by norm_num) hCp.le hpBound ht
    rw [radius_tail_solution P ht]
    constructor
    · dsimp [rLo,R₀]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa using H.1) hR₀.le
    · dsimp [rHi,R₀]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa using H.2) hR₀.le
  · intro t ht
    have H := integral_exp_linear hk (-(targetSigma α-1)) D (1/8)
      (by norm_num) hD0.le hkErr ht
    rw [hQsol t ht]
    constructor
    · dsimp [qLo]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left H.1 hQ₀.le
    · dsimp [qHi]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left H.2 hQ₀.le
  · intro t ht
    exact (hDecay t ht).2.2


private theorem tail_w_bound {P : StablePiece} {α : Icc (0:ℝ) 1}
    (R : TailRates P α) :
    ∃ C>0,∀ t≥0,
      |(P.Y t 0)^2-1| *P.F.radius (P.start+t)≤C := by
  let p : ℝ→ℝ := fun t=>P.Y t 0
  let x : ℝ→ℝ := fun t=>P.Y t 1
  let q : ℝ→ℝ := fun t=>P.Y t 2
  let r : ℝ→ℝ := fun t=>P.F.radius (P.start+t)
  let w : ℝ→ℝ := fun t=>(p t)^2-1
  let G : ℝ→ℝ := fun t=>r t*w t
  let f : ℝ→ℝ := fun t=>(x t)^2-StableSweep.regRad P.u₀ 0 (p t) (x t)-P.u₀*(x t)^2
  let J : ℝ→ℝ := fun t=>r t*p t*(q t)^2*f t
  have hpC : ContDiff ℝ ∞ p := (coord3 0).contDiff.comp P.yS
  have hxC : ContDiff ℝ ∞ x := (coord3 1).contDiff.comp P.yS
  have hqC : ContDiff ℝ ∞ q := (coord3 2).contDiff.comp P.yS
  have hrC : ContDiff ℝ ∞ r := P.F.radius_smooth.comp (contDiff_const.add contDiff_id)
  have hP : Continuous (fun t=>StableSweep.regP (p t)) :=
    (regularize_smooth _).continuous.comp hpC.continuous
  have hP0 (t : ℝ) : 0<StableSweep.regP (p t) :=
    lt_of_lt_of_le (by norm_num) (regularize_ge (by norm_num) _)
  have hrr : Continuous (fun t=>StableSweep.rad P.u₀ 0 (StableSweep.regP (p t)) (x t)) := by
    unfold StableSweep.rad
    exact (((continuous_const.mul (hxC.continuous.pow 2)).add
      ((continuous_const.mul hxC.continuous).div hP (fun t=>(hP0 t).ne'))).add
      (continuous_const.div (continuous_const.mul hP) (fun t=>mul_ne_zero (by norm_num) (hP0 t).ne')))
  have hRegR : Continuous (fun t=>StableSweep.regRad P.u₀ 0 (p t) (x t)) :=
    (regularize_smooth _).continuous.comp hrr
  have hfC : Continuous f := ((hxC.continuous.pow 2).sub hRegR).sub (continuous_const.mul (hxC.continuous.pow 2))
  have hJC : Continuous J := ((hrC.continuous.mul hpC.continuous).mul (hqC.continuous.pow 2)).mul hfC
  have hu : P.u₀∈Icc 0 StableSweep.uMax := ⟨P.uPos.le,P.uMax⟩
  have hL := StableSweep.safeWall_eq ((by norm_num : (1/10:ℝ)≤6/31).trans (StableSweep.A_bounds hu).1)
  have hδ : |(0:ℝ)| ≤StableSweep.δ := by norm_num [StableSweep.δ]
  have hF (t : ℝ) (ht : 0≤t) :
      f t=(x t)^2-StableSweep.rad P.u₀ 0 (p t) (x t)-P.u₀*(x t)^2∧|f t| ≤2 := by
    have hc := StableSweep.region_closed (P.yRegion t ht)
    have hx : x t∈Icc (StableSweep.wall P.u₀) (1/2) := by simpa [x,hL] using hc.2.1
    have hp : (1/2:ℝ)≤p t := by have h:=(P.yRegion t ht).1.1; dsimp [p]; unfold StableSweep.δ at h; linarith
    have hr := StableSweep.rad_pos_in_region hu hc.1 hδ hx
    have he : StableSweep.regRad P.u₀ 0 (p t) (x t)=StableSweep.rad P.u₀ 0 (p t) (x t) := by
      unfold StableSweep.regRad StableSweep.regP
      rw [regularize_eq (by norm_num : (0:ℝ)<1/4) (by linarith)]
      exact regularize_eq (by norm_num [minRad]) (by linarith)
    unfold f
    rw [he]
    exact ⟨rfl,StableSweep.force_coefficient_bound hu hc.1 hδ hx⟩
  have hG (t : ℝ) (ht : 0≤t) : HasDerivAt G (J t) t := by
    have hpd : HasDerivAt p (StableSweep.speedP P.u₀ 0 (p t) (x t) (q t)) t := by
      simpa [p,x,q,StableSweep.coreField] using StableSweep.zeroControl_coord P.yDeriv 0 t ht
    have hrd : HasDerivAt r (r t*p t) t := by
      have H := (P.F.toProfile.r_deriv (P.start+t)).comp t ((hasDerivAt_id t).const_add P.start)
      convert H using 1
      · rfl
      · change r t*p t=r t*P.F.p (P.start+t)*1
        rw [(P.tail t ht).1,mul_one]
    convert hrd.mul ((hpd.pow 2).sub_const 1) using 1
    unfold StableSweep.speedP J
    simp only [Pi.pow_apply]
    rw [(hF t ht).1]
    ring
  let a:=2*(targetSigma α-1)-1
  have ha : 0<a := by dsimp [a]; linarith [targetSigma_gt_two α]
  let D:=4*R.rHi*R.qHi^2
  have hD : 0<D := by dsimp [D]; exact mul_pos (mul_pos (by norm_num) R.rHiPos) (sq_pos_of_pos R.qHiPos)
  have hJb (t : ℝ) (ht : 0≤t) : |J t| ≤D*Real.exp (-a*t) := by
    have hr0 : 0≤r t := (P.F.radius_pos _).le
    have hp : |p t| ≤2 := by
      have hc := (P.yRegion t ht).1
      have hp0 : 0≤p t := by dsimp [p]; unfold StableSweep.δ at hc; linarith [hc.1]
      rw [abs_of_nonneg hp0]
      dsimp [p]
      unfold StableSweep.δ at hc
      linarith [hc.2]
    have hq0 : 0≤q t := (P.yRegion t ht).2.2.1.le
    have hq2 := pow_le_pow_left₀ hq0 (R.amplitude t ht).2 2
    rw [mul_pow,←Real.exp_nat_mul] at hq2
    have hq2' : (q t)^2≤R.qHi^2*Real.exp (-(2*(targetSigma α-1))*t) := by
      convert hq2 using 3
      ring
    unfold J
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hr0]
    rw [show |(q t)^2|=(q t)^2 from abs_of_nonneg (sq_nonneg _)]
    calc
      _≤(R.rHi*Real.exp t)*2*(R.qHi^2*Real.exp (-(2*(targetSigma α-1))*t))*2 := by
        exact mul_le_mul
          (mul_le_mul (mul_le_mul (R.radial t ht).2 hp (abs_nonneg _) (mul_nonneg R.rHiPos.le (Real.exp_pos _).le)) hq2'
            (sq_nonneg _) (mul_nonneg (mul_nonneg R.rHiPos.le (Real.exp_pos _).le) (by norm_num))) (hF t ht).2 (abs_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg R.rHiPos.le (Real.exp_pos _).le) (by norm_num)) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
      _=D*Real.exp (-a*t) := by
        have he : Real.exp t*Real.exp (-(2*(targetSigma α-1))*t)=Real.exp (-a*t) := by
          rw [←Real.exp_add]; congr 1; dsimp [a]; ring
        unfold D
        calc
          _=4*R.rHi*R.qHi^2*(Real.exp t*Real.exp (-(2*(targetSigma α-1))*t)) := by ring
          _=_ := by rw [he]
  let C:= |G 0| +D/a
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro t ht
  have hI := exponential_integral_bound hJC ha hD.le hJb ht
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun s hs=>(hG s hs.1).continuousAt.continuousWithinAt)
    (fun s hs=>hG s hs.1.le) (hJC.intervalIntegrable 0 t)
  rw [he] at hI
  have H : |G t| ≤C := by
    have heq : G t=G t-G 0+G 0 := by ring
    nth_rw 1 [heq]
    exact (abs_add_le ..).trans (by dsimp [C]; linarith)
  unfold G w at H
  rw [abs_mul,abs_of_nonneg (show 0≤r t from (P.F.radius_pos _).le)] at H
  change |(p t)^2-1| *r t≤C
  simpa [mul_comm] using H


private structure MonotoneRadius where
  F : Control
  start : ℝ
  positive : ∀ t≥start,(1/2:ℝ)<F.p t

private def StablePiece.monotoneRadius (P : StablePiece) : MonotoneRadius where
  F:=P.F
  start:=P.start
  positive:=by
    intro t ht
    have H := (P.tail (t-P.start) (sub_nonneg.mpr ht)).1
    rw [show P.start+(t-P.start)=t by ring] at H
    rw [H]
    have hp := (P.yRegion (t-P.start) (sub_nonneg.mpr ht)).1.1
    unfold StableSweep.δ at hp
    linarith

private def logRadius (P : MonotoneRadius) (t : ℝ) : ℝ :=
  Real.log (P.F.radius (P.start+t))

private theorem logRadius_smooth (P : MonotoneRadius) : ContDiff ℝ ∞ (logRadius P) :=
  (P.F.radius_smooth.comp (contDiff_const.add contDiff_id)).log (fun _t=>(P.F.radius_pos _).ne')

private theorem logRadius_derivative (P : MonotoneRadius) {t : ℝ} (_ht : 0≤t) :
    HasDerivAt (logRadius P) (P.F.p (P.start+t)) t := by
  have H := ((P.F.toProfile.r_deriv (P.start+t)).comp t ((hasDerivAt_id t).const_add P.start)).log
    (P.F.radius_pos _).ne'
  convert H using 1
  · rfl
  · change P.F.p (P.start+t)=P.F.radius (P.start+t)*P.F.p (P.start+t)*1/P.F.radius (P.start+t)
    field_simp [(P.F.radius_pos _).ne']

private theorem logRadius_positive (P : MonotoneRadius) {t : ℝ} (ht : 0≤t) : (1/2:ℝ)<P.F.p (P.start+t) := by
  exact P.positive (P.start+t) (by linarith)

private theorem logRadius_strictMono (P : MonotoneRadius) : StrictMonoOn (logRadius P) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (logRadius_smooth P).continuous.continuousOn
  intro t ht
  have ht' : 0≤t := interior_subset ht
  rw [(logRadius_derivative P ht').deriv]
  linarith [logRadius_positive P ht']

private theorem logRadius_lower (P : MonotoneRadius) {t : ℝ} (ht : 0≤t) :
    logRadius P 0+t/2≤logRadius P t := by
  rcases eq_or_lt_of_le ht with rfl|ht'
  · simp
  · obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (logRadius P) (fun t=>P.F.p (P.start+t)) ht'
      (logRadius_smooth P).continuous.continuousOn (fun s hs=>logRadius_derivative P hs.1.le)
    have H := logRadius_positive P hs.1.le
    have he' := (eq_div_iff ht'.ne').1 (by simpa using he)
    nlinarith [mul_pos (sub_pos.mpr H) ht']

private theorem exists_log_radius (P : MonotoneRadius) {z : ℝ} (hz : logRadius P 0<z) :
    ∃ t>0,logRadius P t=z := by
  let T:=2*(z-logRadius P 0)+1
  have hT : 0<T := by dsimp [T]; linarith
  have hB : z<logRadius P T := by have h:=logRadius_lower P hT.le; dsimp [T] at *; linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hT.le (logRadius_smooth P).continuous.continuousOn
    (show z∈Icc (logRadius P 0) (logRadius P T) from ⟨hz.le,hB.le⟩)
  have ht' : 0<t := by
    by_contra! h
    have h0 : t=0 := le_antisymm h ht.1
    rw [h0] at he
    linarith
  exact ⟨t,ht',he⟩

private def invLogRadius (P : MonotoneRadius) (z : ℝ) : ℝ := by
  classical
  exact if h : logRadius P 0<z then Classical.choose (exists_log_radius P h) else 0

private theorem invLogRadius_spec (P : MonotoneRadius) {z : ℝ} (hz : logRadius P 0<z) :
    0 < invLogRadius P z ∧ logRadius P (invLogRadius P z)=z := by
  classical
  unfold invLogRadius
  rw [dite_eq_left hz]
  exact Classical.choose_spec (exists_log_radius P hz)

private theorem invLogRadius_left (P : MonotoneRadius) {t : ℝ} (ht : 0<t) :
    invLogRadius P (logRadius P t)=t := by
  have hz := logRadius_strictMono P (show (0:ℝ)∈Ici 0 from le_rfl) ht.le ht
  obtain ⟨hs,he⟩ := invLogRadius_spec P hz
  exact (logRadius_strictMono P).injOn hs.le ht.le he

private theorem invLogRadius_smoothAt (P : MonotoneRadius) {z : ℝ} (hz : logRadius P 0<z) :
    ContDiffAt ℝ ∞ (invLogRadius P) z := by
  let t:=invLogRadius P z
  obtain ⟨ht,he⟩ := invLogRadius_spec P hz
  have hp : 0<P.F.p (P.start+t) := by linarith [logRadius_positive P ht.le]
  let L : ℝ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ (P.F.p (P.start+t)) hp.ne').toContinuousLinearEquiv
  have hL : HasFDerivAt (logRadius P) (L:ℝ→L[ℝ]ℝ) t := by
    convert (logRadius_derivative P ht.le).hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro v
    change P.F.p (P.start+t)*v=v*P.F.p (P.start+t)
    ring
  have hF := (logRadius_smooth P).contDiffAt (x:=t)
  let e := hF.toOpenPartialHomeomorph (logRadius P) hL (by simp : (∞:ℕ∞ω)≠0)
  have hzT : z∈e.target := by rw [←he]; exact hF.image_mem_toOpenPartialHomeomorph_target hL (by simp)
  have hsource : t∈e.source := hF.mem_toOpenPartialHomeomorph_source hL (by simp)
  have h0 : e.symm z=t := by
    rw [←he]
    exact e.left_inv hsource
  have hpos : {v:ℝ | 0<e.symm v}∈𝓝 z :=
    (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hzT)).eventually
      (Ioi_mem_nhds (by rw [h0]; exact ht))
  have hEq : invLogRadius P=ᶠ[𝓝 z] e.symm := by
    filter_upwards [Ioi_mem_nhds hz,e.open_target.mem_nhds hzT,hpos] with v hv hT hp'
    obtain ⟨hi,hei⟩ := invLogRadius_spec P hv
    have hright : logRadius P (e.symm v)=v := e.right_inv hT
    exact (logRadius_strictMono P).injOn hi.le hp'.le (hei.trans hright.symm)
  have hsm : ContDiffAt ℝ ∞ e.symm z := by
    rw [←he]
    exact hF.to_localInverse hL (by simp)
  exact hsm.congr_of_eventuallyEq hEq

private theorem invLogRadius_derivative (P : MonotoneRadius) {z : ℝ} (hz : logRadius P 0<z) :
    HasDerivAt (invLogRadius P) (1/P.F.p (P.start+invLogRadius P z)) z := by
  have hspec := invLogRadius_spec P hz
  have hp : 0<P.F.p (P.start+invLogRadius P z) := by linarith [logRadius_positive P hspec.1.le]
  have hD := ((invLogRadius_smoothAt P hz).differentiableAt (by simp)).hasDerivAt
  have hC := (logRadius_derivative P hspec.1.le).comp z hD
  have hEq : logRadius P∘invLogRadius P=ᶠ[𝓝 z] (fun v=>v) :=
    eventually_of_mem (Ioi_mem_nhds hz) (fun v hv=>(invLogRadius_spec P hv).2)
  have he := (hC.congr_of_eventuallyEq hEq.symm).deriv
  change deriv id z=_ at he
  rw [deriv_id] at he
  have hh : deriv (invLogRadius P) z=1/P.F.p (P.start+invLogRadius P z) := by
    apply (eq_div_iff hp.ne').2
    nlinarith [he]
  rwa [←hh]


private def punctureRadius (P : MonotoneRadius) : ℝ := 6*Real.exp (-P.start)
private def outerRadius (P : MonotoneRadius) : ℝ := P.F.radius P.start
private theorem punctureRadius_pos (P : MonotoneRadius) : 0<punctureRadius P := by unfold punctureRadius; positivity
private theorem outerRadius_pos (P : MonotoneRadius) : 0<outerRadius P := P.F.radius_pos _

private def radialSource (P : MonotoneRadius) : Set Vec3 := {X | 0<‖X‖∧‖X‖<punctureRadius P}
private def radialTarget (P : MonotoneRadius) : Set Vec3 := {Y | outerRadius P<‖Y‖}

private def radialForward (P : MonotoneRadius) (X : Vec3) : Vec3 :=
  (P.F.radius (RadialJets.tau X)/‖X‖) • X
private def radialBackward (P : MonotoneRadius) (Y : Vec3) : Vec3 :=
  (6*Real.exp (-(P.start+invLogRadius P (Real.log ‖Y‖)))/‖Y‖) • Y

private theorem tau_at_norm {X : Vec3} {t : ℝ} (h : ‖X‖=6*Real.exp (-t)) :
    RadialJets.tau X=t := by
  unfold RadialJets.tau RadialJets.radius
  rw [h,Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
  ring

private theorem tau_gt_start (P : MonotoneRadius) {X : Vec3} (hX : X∈radialSource P) :
    P.start<RadialJets.tau X := by
  have hlog := Real.log_lt_log hX.1 hX.2
  unfold punctureRadius at hlog
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hlog
  unfold RadialJets.tau RadialJets.radius
  linarith

private theorem radialForward_norm (P : MonotoneRadius) {X : Vec3} (hX : 0<‖X‖) :
    ‖radialForward P X‖=P.F.radius (RadialJets.tau X) := by
  unfold radialForward
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (P.F.radius_pos _) hX)]
  field_simp [hX.ne']

private theorem radialBackward_norm (P : MonotoneRadius) {Y : Vec3} (hY : 0<‖Y‖) :
    ‖radialBackward P Y‖=6*Real.exp (-(P.start+invLogRadius P (Real.log ‖Y‖))) := by
  unfold radialBackward
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp [hY.ne']

private theorem radialForward_mem (P : MonotoneRadius) {X : Vec3} (hX : X∈radialSource P) :
    radialForward P X∈radialTarget P := by
  have ht := tau_gt_start P hX
  let t:=RadialJets.tau X-P.start
  have ht0 : 0<t := by dsimp [t]; linarith
  have H := logRadius_strictMono P (show (0:ℝ)∈Ici 0 from le_rfl) ht0.le ht0
  unfold logRadius at H
  rw [add_zero,show P.start+t=RadialJets.tau X by dsimp [t]; ring] at H
  change outerRadius P<‖radialForward P X‖
  rw [radialForward_norm P hX.1]
  exact (Real.log_lt_log_iff (outerRadius_pos P) (P.F.radius_pos _)).1 H

private theorem radialBackward_mem (P : MonotoneRadius) {Y : Vec3} (hY : Y∈radialTarget P) :
    radialBackward P Y∈radialSource P := by
  have hy : 0<‖Y‖ := (outerRadius_pos P).trans hY
  have hz : logRadius P 0<Real.log ‖Y‖ := by
    unfold logRadius
    rw [add_zero]
    exact Real.log_lt_log (outerRadius_pos P) hY
  have ht := (invLogRadius_spec P hz).1
  change 0<‖radialBackward P Y‖∧‖radialBackward P Y‖<punctureRadius P
  rw [radialBackward_norm P hy]
  exact ⟨by positivity,mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)⟩

private theorem radial_left (P : MonotoneRadius) {X : Vec3} (hX : X∈radialSource P) :
    radialBackward P (radialForward P X)=X := by
  let t:=RadialJets.tau X-P.start
  have ht : 0<t := sub_pos.mpr (tau_gt_start P hX)
  have he : P.start+t=RadialJets.tau X := by dsimp [t]; ring
  have hz : Real.log ‖radialForward P X‖=logRadius P t := by
    rw [radialForward_norm P hX.1]
    unfold logRadius
    rw [he]
  have hXnorm : 6*Real.exp (-RadialJets.tau X)=‖X‖ := by
    unfold RadialJets.tau RadialJets.radius
    rw [show -(Real.log 6-Real.log ‖X‖)=Real.log ‖X‖-Real.log 6 by ring,
      Real.exp_sub,Real.exp_log hX.1,Real.exp_log (by norm_num : (0:ℝ)<6)]
    ring
  unfold radialBackward
  rw [hz,invLogRadius_left P ht,he,hXnorm,radialForward_norm P hX.1]
  unfold radialForward
  rw [smul_smul,show ‖X‖/P.F.radius (RadialJets.tau X)*(P.F.radius (RadialJets.tau X)/‖X‖)=1 by
    field_simp [hX.1.ne',(P.F.radius_pos _).ne'],one_smul]

private theorem radial_right (P : MonotoneRadius) {Y : Vec3} (hY : Y∈radialTarget P) :
    radialForward P (radialBackward P Y)=Y := by
  let t:=invLogRadius P (Real.log ‖Y‖)
  have hy : 0<‖Y‖ := (outerRadius_pos P).trans hY
  have hz : logRadius P 0<Real.log ‖Y‖ := by
    unfold logRadius
    rw [add_zero]
    exact Real.log_lt_log (outerRadius_pos P) hY
  have ht := (invLogRadius_spec P hz).1
  have he : RadialJets.tau (radialBackward P Y)=P.start+t :=
    tau_at_norm (radialBackward_norm P hy)
  have hR : P.F.radius (P.start+t)=‖Y‖ := by
    have H := (invLogRadius_spec P hz).2
    change Real.log (P.F.radius (P.start+t))=Real.log ‖Y‖ at H
    exact Real.log_injOn_pos (P.F.radius_pos _) hy H
  unfold radialForward radialBackward
  rw [show RadialJets.tau ((6*Real.exp (-(P.start+t))/‖Y‖) • Y)=P.start+t from he]
  rw [hR]
  have hn : ‖(6*Real.exp (-(P.start+t))/‖Y‖) • Y‖=6*Real.exp (-(P.start+t)) :=
    radialBackward_norm P hy
  rw [hn,smul_smul,show ‖Y‖/(6*Real.exp (-(P.start+t)))*(6*Real.exp (-(P.start+t))/‖Y‖)=1 by
    field_simp [hy.ne',(show 6*Real.exp (-(P.start+t))≠0 by positivity)],one_smul]

private theorem radialForward_smoothAt (P : MonotoneRadius) {X : Vec3} (hX : X∈radialSource P) :
    ContDiffAt ℝ ∞ (radialForward P) X := by
  have hx : X≠0 := norm_pos_iff.mp hX.1
  unfold radialForward
  exact ((P.F.radius_smooth.contDiffAt.comp X (ProfileGeometry.tau_smoothAt hx)).div
    (contDiffAt_norm ℝ hx) hX.1.ne').smul contDiffAt_id

private theorem radialBackward_smoothAt (P : MonotoneRadius) {Y : Vec3} (hY : Y∈radialTarget P) :
    ContDiffAt ℝ ∞ (radialBackward P) Y := by
  have hy : 0<‖Y‖ := (outerRadius_pos P).trans hY
  have hyn : Y≠0 := norm_pos_iff.mp hy
  have hz : logRadius P 0<Real.log ‖Y‖ := by
    unfold logRadius; rw [add_zero]
    exact Real.log_lt_log (outerRadius_pos P) hY
  have hlog : ContDiffAt ℝ ∞ (fun Y : Vec3=>Real.log ‖Y‖) Y := (contDiffAt_norm ℝ hyn).log hy.ne'
  have hinv := (invLogRadius_smoothAt P hz).comp Y hlog
  unfold radialBackward
  exact ((contDiffAt_const.mul ((contDiffAt_const.add hinv).neg.exp)).div
    (contDiffAt_norm ℝ hyn) hy.ne').smul contDiffAt_id

private def radialChart (P : MonotoneRadius) : OpenPartialHomeomorph Vec3 Vec3 where
  toFun := radialForward P
  invFun := radialBackward P
  source := radialSource P
  target := radialTarget P
  map_source' _ h := radialForward_mem P h
  map_target' _ h := radialBackward_mem P h
  left_inv' _ h := radial_left P h
  right_inv' _ h := radial_right P h
  open_source := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  open_target := isOpen_lt continuous_const continuous_norm
  continuousOn_toFun := fun _ h=>(radialForward_smoothAt P h).continuousAt.continuousWithinAt
  continuousOn_invFun := fun _ h=>(radialBackward_smoothAt P h).continuousAt.continuousWithinAt

end EntranceReconstruction

namespace NativeExteriorPatch

open TruthMines.VacuumTrappedSurfaces TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
open TruthMines.Core.Geometry.Lorentzian
open scoped Matrix Manifold ContDiff Topology

local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "Bilin" => (Vec3→L[ℝ] Vec3→L[ℝ] ℝ)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]

private def chartPull (c : OpenPartialHomeomorph S Vec3) (B : Vec3→Bilin) (s : S) :
    TangentSpace I₃ s→L[ℝ] TangentSpace I₃ s→L[ℝ] ℝ :=
  (B (c s)).bilinearComp (mfderiv I₃ I₃ c s) (mfderiv I₃ I₃ c s)

omit [IsManifold I₃ ∞ S] in
private theorem chart_md {c : OpenPartialHomeomorph S Vec3}
    (hc : c∈IsManifold.maximalAtlas I₃ ∞ S) : c.MDifferentiable I₃ I₃ :=
  ⟨fun s hs=>((contMDiffAt_of_mem_maximalAtlas hc hs).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
    fun y hy=>((contMDiffAt_symm_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩

private theorem chartPull_bilin_eq {c : OpenPartialHomeomorph S Vec3}
    (hc : c∈IsManifold.maximalAtlas I₃ ∞ S) (B : Vec3→Bilin) {X : Vec3}
    (hX : X∈c.target) : chartBilin3 c (chartPull c B) X=B X := by
  ext v w
  unfold chartBilin3 chartPull
  simp only [ContinuousLinearMap.bilinearComp_apply,c.right_inv hX]
  have h := (chart_md hc).comp_symm_deriv hX
  have hv : mfderiv I₃ I₃ c (c.symm X) (mfderiv I₃ I₃ c.symm X v)=v := by
    exact DFunLike.congr_fun h v
  have hw : mfderiv I₃ I₃ c (c.symm X) (mfderiv I₃ I₃ c.symm X w)=w := by
    exact DFunLike.congr_fun h w
  change B X ((mfderiv I₃ I₃ c (c.symm X)) ((mfderiv I₃ I₃ c.symm X) v)) ((mfderiv I₃ I₃ c (c.symm X)) ((mfderiv I₃ I₃ c.symm X) w))= B X v w
  rw [hv,hw]

private theorem chartPull_pair_smooth {c d : OpenPartialHomeomorph S Vec3}
    (hc : c∈IsManifold.maximalAtlas I₃ ∞ S) (hd : d∈IsManifold.maximalAtlas I₃ ∞ S)
    {s : S} (hs : s∈c.source) (hsd : s∈d.source)
    (B : Vec3→Bilin) (hB : ContDiffAt ℝ ∞ B (c s)) (u v : Vec3) :
    ContMDiffAt I₃ 𝓘(ℝ,ℝ) ∞
      (fun q=>chartPull c B q (AtlasChart.field d u q) (AtlasChart.field d v q)) s := by
  have hbc := hB.contMDiffAt.comp s (contMDiffAt_of_mem_maximalAtlas hc hs)
  have push (w : Vec3) : ContMDiffAt I₃ I₃ ∞
      (fun q=>mfderiv I₃ I₃ c q (AtlasChart.field d w q)) s := by
    let X : TangentBundle I₃ S := ⟨s,AtlasChart.field d w s⟩
    have ht : ContMDiffAt (I₃).tangent (I₃).tangent ∞ (tangentMap I₃ I₃ c) X :=
      (contMDiffAt_of_mem_maximalAtlas hc hs).contMDiffAt_tangentMap (by simp)
    have hmid := ht.comp s (AtlasChart.field_smooth d hd w hsd)
    have ho := (contMDiff_snd_tangentBundle_modelSpace (n:=∞) Vec3 I₃).contMDiffAt
      (x:=tangentMap I₃ I₃ c X)
    exact ho.comp s hmid
  exact (hbc.clm_apply (push u)).clm_apply (push v)

private theorem old_pair_smooth
    (B : ∀ s : S,TangentSpace I₃ s→L[ℝ] TangentSpace I₃ s→L[ℝ] ℝ)
    (hb : ContMDiff I₃ (ModelWithCorners.prod I₃ 𝓘(ℝ,Bilin)) ∞ (fun s=>TotalSpace.mk' Bilin s (B s)))
    {c : OpenPartialHomeomorph S Vec3} (hc : c∈IsManifold.maximalAtlas I₃ ∞ S)
    {s : S} (hs : s∈c.source) (u v : Vec3) :
    ContMDiffAt I₃ 𝓘(ℝ,ℝ) ∞
      (fun q=>B q (AtlasChart.field c u q) (AtlasChart.field c v q)) s := by
  have hp := (hb.contMDiffAt (x:=s)).clm_bundle_apply₂ (F₃:=ℝ) (E₃:=Bundle.Trivial S ℝ)
    (AtlasChart.field_smooth c hc u hs) (AtlasChart.field_smooth c hc v hs)
  have hcoord := (Bundle.contMDiffAt_totalSpace.mp hp).2
  simpa only [Trivial.fiberBundle_trivializationAt',Trivial.trivialization_apply] using hcoord

private def patchForm (c : OpenPartialHomeomorph S Vec3) (B : Vec3→Bilin)
    (old : ∀ s : S,TangentSpace I₃ s→L[ℝ] TangentSpace I₃ s→L[ℝ] ℝ) (s : S) :
    TangentSpace I₃ s→L[ℝ] TangentSpace I₃ s→L[ℝ] ℝ :=
  by
    classical
    exact if h : s∈c.source then chartPull c B s else old s

omit [IsManifold I₃ ∞ S] in
private theorem patchForm_on_U {c : OpenPartialHomeomorph S Vec3} {B : Vec3→Bilin}
    {old : ∀ s : S,TangentSpace I₃ s→L[ℝ] TangentSpace I₃ s→L[ℝ] ℝ} {U : Set S}
    (he : ∀ s∈U∩c.source,chartPull c B s=old s) {s : S} (hs : s∈U) :
    patchForm c B old s=old s := by
  unfold patchForm
  split_ifs with h
  · exact he s ⟨hs,h⟩
  · rfl

private theorem patchForm_smooth {c : OpenPartialHomeomorph S Vec3}
    (hc : c∈IsManifold.maximalAtlas I₃ ∞ S) {U : Set S} (ho : IsOpen U)
    (hcover : ∀ s:S,s∈U∨s∈c.source) (B : Vec3→Bilin)
    (hB : ∀ X∈c.target,ContDiffAt ℝ ∞ B X)
    (old : ∀ s : S,TangentSpace I₃ s→L[ℝ] TangentSpace I₃ s→L[ℝ] ℝ)
    (hOld : ContMDiff I₃ (ModelWithCorners.prod I₃ 𝓘(ℝ,Bilin)) ∞ (fun s=>TotalSpace.mk' Bilin s (old s)))
    (hEq : ∀ s∈U∩c.source,chartPull c B s=old s) :
    ContMDiff I₃ (ModelWithCorners.prod I₃ 𝓘(ℝ,Bilin)) ∞ (fun s=>TotalSpace.mk' Bilin s (patchForm c B old s)) := by
  apply AtlasChart.bilinearSection_smooth_of_fields
  intro d hd s hs u v
  rcases hcover s with hU|hV
  · have h := old_pair_smooth old hOld hd hs u v
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hU] with q hq
    rw [patchForm_on_U hEq hq]
  · have h := chartPull_pair_smooth hc hd hV hs B (hB (c s) (c.map_source hV)) u v
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hV] with q hq
    simp [patchForm,hq]

private theorem formCoordinates_eq_chartBilin (c : OpenPartialHomeomorph S Vec3)
    (hc : c∈IsManifold.maximalAtlas I₃ ∞ S)
    (B : ∀ s:S,TangentSpace I₃ s→L[ℝ] TangentSpace I₃ s→L[ℝ] ℝ)
    {X : Vec3} (hX : X∈c.target) (i j : Fin 3) :
    formCoordinates c B X i j=chartBilin3 c B X (basisVec3 i) (basisVec3 j) := by
  unfold formCoordinates chartBilin3
  change B (c.symm X) (AtlasChart.field c (basisVec3 i) (c.symm X))
    (AtlasChart.field c (basisVec3 j) (c.symm X))=_
  rw [AtlasChart.field_eq_inverse_derivative c hc hX,AtlasChart.field_eq_inverse_derivative c hc hX]
  rfl

private def coordMat (B : Vec3→Bilin) : Sym2Field3 :=
  fun X i j=>B X (basisVec3 i) (basisVec3 j)

private theorem patchForm_coords_on_source {c : OpenPartialHomeomorph S Vec3}
    (hc : c∈IsManifold.maximalAtlas I₃ ∞ S) (B : Vec3→Bilin)
    (old : ∀ s:S,TangentSpace I₃ s→L[ℝ] TangentSpace I₃ s→L[ℝ] ℝ) :
    EqOn (formCoordinates c (patchForm c B old)) (coordMat B) c.target := by
  intro X hX
  ext i j
  rw [formCoordinates_eq_chartBilin c hc _ hX]
  have he : chartBilin3 c (patchForm c B old) X=chartBilin3 c (chartPull c B) X := by
    unfold chartBilin3
    have hp : patchForm c B old (c.symm X)=chartPull c B (c.symm X) := by
      unfold patchForm
      exact dite_eq_left (c.map_target hX)
    exact congrArg (fun L : TangentSpace I₃ (c.symm X)→L[ℝ] TangentSpace I₃ (c.symm X)→L[ℝ] ℝ=>
      L.bilinearComp (mfderiv I₃ I₃ c.symm X) (mfderiv I₃ I₃ c.symm X)) hp
  rw [he,chartPull_bilin_eq hc B hX]
  rfl

private theorem local_constraints_congr {g₁ k₁ g₂ k₂ : Sym2Field3} {U : Set Vec3}
    (hU : IsOpen U) (hg : EqOn g₁ g₂ U) (hk : EqOn k₁ k₂ U)
    (h1 : SatisfiesVacuumConstraints3 g₁ k₁ U) :
    SatisfiesVacuumConstraints3 g₂ k₂ U where
  riemannian x hx := hg hx ▸ h1.riemannian x hx
  symExtrinsic x hx := hk hx ▸ h1.symExtrinsic x hx
  hamiltonian x hx := by
    have hchris : ∀ z ∈ U, ∀ c a b : Fin 3,
        christoffel3 g₁ z c a b=christoffel3 g₂ z c a b :=
      fun z hz c a b=>christoffel3_eq_of_eqOn_open hU hg hz c a b
    have hric : ∀ i j : Fin 3,ricci3 g₁ x i j=ricci3 g₂ x i j := by
      intro i j
      unfold ricci3
      congr 1
      · refine Finset.sum_congr rfl fun m _=>?_
        have he₁ : (fun y=>christoffel3 g₁ y m i j)=ᶠ[𝓝 x](fun y=>christoffel3 g₂ y m i j) :=
          eventuallyEq_of_mem (hU.mem_nhds hx) fun z hz=>hchris z hz m i j
        have he₂ : (fun y=>christoffel3 g₁ y m i m)=ᶠ[𝓝 x](fun y=>christoffel3 g₂ y m i m) :=
          eventuallyEq_of_mem (hU.mem_nhds hx) fun z hz=>hchris z hz m i m
        rw [pderiv3_eq_of_eventuallyEq he₁ m,pderiv3_eq_of_eventuallyEq he₂ j]
      · refine Finset.sum_congr rfl fun m _=>Finset.sum_congr rfl fun l _=>?_
        rw [hchris x hx m m l,hchris x hx l i j,hchris x hx m j l,hchris x hx l i m]
    have hscal : scalarCurvature3 g₁ x=scalarCurvature3 g₂ x := by
      unfold scalarCurvature3
      rw [hg hx]
      exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by rw [hric i j]
    have htr : covTrace3 g₁ k₁ x=covTrace3 g₂ k₂ x := by unfold covTrace3; rw [hg hx,hk hx]
    have hnorm : covNormSq3 g₁ k₁ x=covNormSq3 g₂ k₂ x := by unfold covNormSq3; rw [hg hx,hk hx]
    rw [←hscal,←htr,←hnorm]
    exact h1.hamiltonian x hx
  momentum x hx idx := by
    have hchris : ∀ c a b:Fin 3,christoffel3 g₁ x c a b=christoffel3 g₂ x c a b :=
      fun c a b=>christoffel3_eq_of_eqOn_open hU hg hx c a b
    have hdiv : covDiv3 g₁ k₁ x idx=covDiv3 g₂ k₂ x idx := by
      unfold covDiv3
      rw [hg hx,hk hx]
      refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>?_
      have hev : (fun y=>k₁ y b idx)=ᶠ[𝓝 x](fun y=>k₂ y b idx) :=
        eventuallyEq_of_mem (hU.mem_nhds hx) fun z hz=>by rw [hk hz]
      have hs₁ : (∑ c:Fin 3,christoffel3 g₁ x c a b*k₂ x c idx)=
          ∑ c:Fin 3,christoffel3 g₂ x c a b*k₂ x c idx :=
        Finset.sum_congr rfl fun c _=>by rw [hchris c a b]
      have hs₂ : (∑ c:Fin 3,christoffel3 g₁ x c a idx*k₂ x b c)=
          ∑ c:Fin 3,christoffel3 g₂ x c a idx*k₂ x b c :=
        Finset.sum_congr rfl fun c _=>by rw [hchris c a idx]
      rw [pderiv3_eq_of_eventuallyEq hev a,hs₁,hs₂]
    have hev_tr : covTrace3 g₁ k₁=ᶠ[𝓝 x]covTrace3 g₂ k₂ :=
      eventuallyEq_of_mem (hU.mem_nhds hx) fun z hz=>by unfold covTrace3; rw [hg hz,hk hz]
    rw [←hdiv,←pderiv3_eq_of_eventuallyEq hev_tr idx]
    exact h1.momentum x hx idx

private structure LocalPatch (D : VacuumInitialData Vec3 S) where
  U : Set S
  openU : IsOpen U
  c : OpenPartialHomeomorph S Vec3
  cAtlas : c∈IsManifold.maximalAtlas I₃ ∞ S
  cover : ∀ s:S,s∈U∨s∈c.source
  g : Vec3→Bilin
  K : Vec3→Bilin
  gS : ∀ X∈c.target,ContDiffAt ℝ ∞ g X
  kS : ∀ X∈c.target,ContDiffAt ℝ ∞ K X
  gPos : ∀ X∈c.target,∀ v:Vec3,v≠0→0<g X v v
  gSym : ∀ X∈c.target,∀ v w:Vec3,g X v w=g X w v
  kSym : ∀ X∈c.target,∀ v w:Vec3,K X v w=K X w v
  constraints : SatisfiesVacuumConstraints3 (coordMat g) (coordMat K) c.target
  gOverlap : ∀ s∈U∩c.source,chartPull c g s=D.metric.form s
  kOverlap : ∀ s∈U∩c.source,chartPull c K s=D.second s

private def LocalPatch.newMetric {D : VacuumInitialData Vec3 S} (P : LocalPatch D) :
    PseudoRiemannianMetric I₃ S where
  form := patchForm P.c P.g D.metric.form
  smooth_form := patchForm_smooth P.cAtlas P.openU P.cover P.g P.gS D.metric.form D.metric.smooth_form P.gOverlap
  symmetric s v w := by
    by_cases hs : s∈P.c.source
    · simp only [patchForm,dite_eq_left hs,chartPull,ContinuousLinearMap.bilinearComp_apply]
      exact P.gSym (P.c s) (P.c.map_source hs) _ _
    · simp only [patchForm,dite_eq_right hs]
      exact D.metric.symmetric s v w
  nondegenerate s := by
    intro v w he
    by_contra h
    have hz : patchForm P.c P.g D.metric.form s (v-w) (v-w)=0 := by
      have h0 : patchForm P.c P.g D.metric.form s (v-w)=0 := by rw [map_sub,he,sub_self]
      rw [h0,zero_apply]
    by_cases hs : s∈P.c.source
    · have hv := (AtlasChart.deriv_invertible P.c P.cAtlas hs).injective
      have hn : mfderiv I₃ I₃ P.c s (v-w)≠0 := fun he=>sub_ne_zero.mpr h (hv (by simpa using he))
      have H := P.gPos (P.c s) (P.c.map_source hs) _ hn
      simp only [patchForm,dite_eq_left hs,chartPull,ContinuousLinearMap.bilinearComp_apply] at hz
      exact (ne_of_gt H) hz
    · simp only [patchForm,dite_eq_right hs] at hz
      exact (ne_of_gt (D.positive s (v-w) (sub_ne_zero.mpr h))) hz

private theorem LocalPatch.local_constraints {D : VacuumInitialData Vec3 S} (P : LocalPatch D) (s : S) :
    ∃ c : OpenPartialHomeomorph S Vec3,c∈IsManifold.maximalAtlas I₃ ∞ S∧s∈c.source∧
      let g := formCoordinates c P.newMetric.form
      let k := formCoordinates c (patchForm P.c P.K D.second)
      (g (c s)).PosDef∧scalarCurvature3 g (c s)+(covTrace3 g k (c s))^2-covNormSq3 g k (c s)=0∧
      ∀ i:Fin 3,covDiv3 g k (c s) i-pderiv3 i (covTrace3 g k) (c s)=0 := by
  rcases P.cover s with hU|hV
  · let c := chartAt Vec3 s
    have hc : c∈IsManifold.maximalAtlas I₃ ∞ S := IsManifold.chart_mem_maximalAtlas _
    have hs : s∈c.source := mem_chart_source _ _
    let W := c.target∩c.symm ⁻¹' P.U
    have hw : IsOpen W := c.continuousOn_symm.isOpen_inter_preimage c.open_target P.openU
    have hX : c s∈W := ⟨c.map_source hs,by rw [mem_preimage,c.left_inv hs]; exact hU⟩
    have hOld := (InitialDataChart.chart_constraints D c hc).mono (show W⊆c.target from fun _ h=>h.1)
    have hg : EqOn (formCoordinates c D.metric.form) (formCoordinates c P.newMetric.form) W := by
      intro X hX'
      ext i j
      rw [formCoordinates_eq_chartBilin c hc _ hX'.1,formCoordinates_eq_chartBilin c hc _ hX'.1]
      unfold chartBilin3
      have H : P.newMetric.form (c.symm X)=D.metric.form (c.symm X) := patchForm_on_U P.gOverlap hX'.2
      exact congrArg (fun L : TangentSpace I₃ (c.symm X)→L[ℝ] TangentSpace I₃ (c.symm X)→L[ℝ] ℝ=>
        L (mfderiv I₃ I₃ c.symm X (basisVec3 i)) (mfderiv I₃ I₃ c.symm X (basisVec3 j))) H.symm
    have hk : EqOn (formCoordinates c D.second) (formCoordinates c (patchForm P.c P.K D.second)) W := by
      intro X hX'
      ext i j
      rw [formCoordinates_eq_chartBilin c hc _ hX'.1,formCoordinates_eq_chartBilin c hc _ hX'.1]
      unfold chartBilin3
      exact congrArg (fun L : TangentSpace I₃ (c.symm X)→L[ℝ] TangentSpace I₃ (c.symm X)→L[ℝ] ℝ=>
        L (mfderiv I₃ I₃ c.symm X (basisVec3 i)) (mfderiv I₃ I₃ c.symm X (basisVec3 j)))
        (patchForm_on_U P.kOverlap hX'.2).symm
    have H := local_constraints_congr hw hg hk hOld
    exact ⟨c,hc,hs,H.riemannian _ hX,H.hamiltonian _ hX,H.momentum _ hX⟩
  · have hg := patchForm_coords_on_source P.cAtlas P.g D.metric.form
    have hk := patchForm_coords_on_source P.cAtlas P.K D.second
    have H := local_constraints_congr P.c.open_target hg.symm hk.symm P.constraints
    have hX := P.c.map_source hV
    exact ⟨P.c,P.cAtlas,hV,H.riemannian _ hX,H.hamiltonian _ hX,H.momentum _ hX⟩

private def LocalPatch.data {D : VacuumInitialData Vec3 S} (P : LocalPatch D) :
    VacuumInitialData Vec3 S :=
  vacuumInitialData3_of_local_charts P.newMetric (patchForm P.c P.K D.second)
    (patchForm_smooth P.cAtlas P.openU P.cover P.K P.kS D.second D.second_smooth P.kOverlap)
    (fun s v w=>by
      by_cases hs : s∈P.c.source
      · simp only [patchForm,dite_eq_left hs,chartPull,ContinuousLinearMap.bilinearComp_apply]
        exact P.kSym (P.c s) (P.c.map_source hs) _ _
      · simp only [patchForm,dite_eq_right hs]
        exact D.second_symmetric s v w)
    P.local_constraints

private theorem LocalPatch.preserve {D : VacuumInitialData Vec3 S} (P : LocalPatch D) {s : S} (hs : s∈P.U) :
    P.data.metric.form s=D.metric.form s∧P.data.second s=D.second s :=
  ⟨patchForm_on_U P.gOverlap hs,patchForm_on_U P.kOverlap hs⟩


private theorem chartPull_of_coordinates {c : OpenPartialHomeomorph S Vec3}
    (hc : c∈IsManifold.maximalAtlas I₃ ∞ S)
    (B : Vec3→Bilin)
    (old : ∀ s:S,TangentSpace I₃ s→L[ℝ] TangentSpace I₃ s→L[ℝ] ℝ)
    {s : S} (hs : s∈c.source) (he : chartBilin3 c old (c s)=B (c s)) :
    chartPull c B s=old s := by
  ext v w
  unfold chartPull
  rw [←he]
  unfold chartBilin3
  simp only [ContinuousLinearMap.bilinearComp_apply]
  have h := (chart_md hc).symm_comp_deriv hs
  have hv : mfderiv I₃ I₃ c.symm (c s) (mfderiv I₃ I₃ c s v)=v := DFunLike.congr_fun h v
  have hw : mfderiv I₃ I₃ c.symm (c s) (mfderiv I₃ I₃ c s w)=w := DFunLike.congr_fun h w
  calc
    _=old (c.symm (c s)) v w := congrArg₂ (fun a b : Vec3=>old (c.symm (c s)) a b) hv hw
    _=old s v w := congrArg (fun q=>old q v w) (c.left_inv hs)

end NativeExteriorPatch

namespace CompleteCollar

open ControlConstruction EntranceReconstruction ProfileGeometry NativeExteriorPatch WarpedTensorAlgebra RadialJets
open TruthMines.VacuumTrappedSurfaces TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
open scoped Matrix Manifold ContDiff Topology
local notation "I₃" => 𝓘(ℝ,Vec3)

private def kasnerControl : Control where
  p := fun _=> -1
  x := fun _=>1
  u := fun _=>3/4
  Q := fun t=>24*Real.exp (-t)
  rho := fun _=>1/2
  pS := contDiff_const
  xS := contDiff_const
  uS := contDiff_const
  QS := contDiff_const.mul (Real.contDiff_exp.comp contDiff_id.neg)
  rhoS := contDiff_const
  uPos := fun _=>by norm_num

private theorem kasner_solves (t : ℝ) : kasnerControl.SolvesAt t := by
  refine ⟨?_,?_,?_,?_⟩
  · change HasDerivAt (fun _=> -1) (pRate (-1) 1 (3/4) (24*Real.exp (-t)) (1/2)) t
    have h : pRate (-1) 1 (3/4) (24*Real.exp (-t)) (1/2)=0 := by norm_num [pRate]
    rw [h]
    exact hasDerivAt_const t (-1:ℝ)
  · change HasDerivAt (fun _=>1) (xRate (-1) 1 (1/2)) t
    have h : xRate (-1) 1 (1/2)=0 := by norm_num [xRate]
    rw [h]; exact hasDerivAt_const t (1:ℝ)
  · change HasDerivAt (fun _=>3/4) (uRate (-1) 1 (3/4) (1/2)) t
    have h : uRate (-1) 1 (3/4) (1/2)=0 := by norm_num [uRate]
    rw [h]; exact hasDerivAt_const t (3/4:ℝ)
  · have H := ((hasDerivAt_id t).neg.exp).const_mul (24:ℝ)
    convert H using 1 <;> norm_num [kasnerControl,QRate,id_eq]

private theorem kasner_overlap_control (P : StablePiece) :
    ∀ t∈Ioo (-P.e/2-P.e/4) (-P.e/2+P.e/4),kasnerControl.EqAt P.F t := by
  intro t ht
  have ht' : t∈Icc (-P.e) 0 := by
    change -P.e/2-P.e/4<t ∧ t< -P.e/2+P.e/4 at ht
    exact ⟨by linarith only [ht.1,P.ePos],by linarith only [ht.2,P.ePos]⟩
  obtain ⟨hp,hx,hu,hQ,hr⟩ := P.kasner t ht'
  exact ⟨hp.symm,hx.symm,hu.symm,hQ.symm,hr.symm⟩

private def completeControl (P : StablePiece) : Control :=
  kasnerControl.spliceAt P.F (-P.e/2) (P.e/4) (by exact div_pos P.ePos (by norm_num)) (kasner_overlap_control P)

private theorem completeControl_solves (P : StablePiece) (t : ℝ) :
    (completeControl P).SolvesAt t := by
  have he : 0<P.e/4 := by exact div_pos P.ePos (by norm_num)
  by_cases ht : t≤ -P.e/2
  · exact kasnerControl.splice_solves_left P.F he (kasner_overlap_control P) ht (kasner_solves t)
  · exact kasnerControl.splice_solves_right P.F he (kasner_overlap_control P) (lt_of_not_ge ht)
      (P.solve t (by linarith [P.ePos]))

private theorem completeControl_agrees (P : StablePiece) {t : ℝ} (ht : 0≤t) :
    (completeControl P).EqAt P.F t := by
  have h : ¬t≤ -P.e/2 := by linarith [P.ePos]
  unfold completeControl Control.EqAt Control.spliceAt
  simp [splice,h]

private theorem completeControl_kasner (P : StablePiece) {t : ℝ} (ht : t≤0) :
    (completeControl P).p t= -1∧(completeControl P).x t=1∧
    (completeControl P).u t=3/4∧(completeControl P).Q t=24*Real.exp (-t)∧
    (completeControl P).rho t=1/2 := by
  by_cases h : t≤ -P.e/2
  · simp [completeControl,Control.spliceAt,splice,h,kasnerControl]
  · have h' : t∈Icc (-P.e) 0 := ⟨by linarith [P.ePos],ht⟩
    simpa only [completeControl,Control.spliceAt,splice,ite_eq_right h] using P.kasner t h'

private theorem radius_eq_of_agree {F G : Control} {t : ℝ}
    (he : ∀ s∈uIcc 0 t,F.p s=G.p s) : F.radius t=G.radius t := by
  unfold Control.radius primitive
  rw [intervalIntegral.integral_congr he]

private theorem completeControl_radius (P : StablePiece) {t : ℝ} (ht : 0≤t) :
    (completeControl P).radius t=P.F.radius t := by
  apply radius_eq_of_agree
  rw [uIcc_of_le ht]
  exact fun s hs=>(completeControl_agrees P hs.1).1

private theorem completeControl_radius_kasner (P : StablePiece) {t : ℝ} (ht : t≤0) :
    (completeControl P).radius t=6*Real.exp (-t) := by
  unfold Control.radius primitive
  have H : (∫ s in (0:ℝ)..t,(completeControl P).p s)=∫ s in (0:ℝ)..t,(-1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge ht]
    exact fun s hs=>(completeControl_kasner P hs.2).1
  rw [H,intervalIntegral.integral_const]
  simp

private theorem completeProfile_kasner (P : StablePiece) {t : ℝ} (ht : t≤0) :
    let F := (completeControl P).toProfile
    F.r t=6*Real.exp (-t)∧F.v t=3∧F.P t=4/3∧F.T t= -1∧F.rho t=1/2 := by
  let C := completeControl P
  have h := completeControl_kasner P ht
  have hr := completeControl_radius_kasner P ht
  change C.radius t=6*Real.exp (-t)∧C.Q t*C.u t/C.radius t=3∧1/C.u t=4/3∧ -C.x t= -1∧C.rho t=1/2
  rw [hr,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
  norm_num
  field_simp [(Real.exp_pos (-t)).ne']
  norm_num

private theorem profile_constraints (P : StablePiece) :
    SatisfiesVacuumConstraints3 (coordMat (gBilin (completeControl P).toProfile))
      (coordMat (kBilin (completeControl P).toProfile)) ({0}ᶜ : Set Vec3) := by
  let F := (completeControl P).toProfile
  have hg : coordMat (gBilin F)=F.gCoord := by funext X i j; exact gBilin_basis F X i j
  have hk : coordMat (kBilin F)=F.kCoord := by funext X i j; exact kBilin_basis F X i j
  change SatisfiesVacuumConstraints3 (coordMat (gBilin F)) (coordMat (kBilin F)) _
  rw [hg,hk]
  have h (X : Vec3) (hX : X≠0) := vacuum_constraints_at F hX
    ((completeControl P).profile_solves (RadialJets.tau X) (completeControl_solves P _))
  exact ⟨fun X hX=>(h X hX).1,fun X hX=>(h X hX).2.1,
    fun X hX=>(h X hX).2.2.1,fun X hX=>(h X hX).2.2.2⟩

private def bridgeU (B : PuncturedBridgePackage3) : Set B.space.S :=
  (B.c_punc.symm '' {X:Vec3 | 0<‖X‖ ∧ ‖X‖≤6})ᶜ

private theorem bridgeU_open (B : PuncturedBridgePackage3) : IsOpen (bridgeU B) :=
  (B.isClosed_puncClosedBall 6 (by norm_num) (by norm_num)).isOpen_compl

private theorem bridgeU_cover (B : PuncturedBridgePackage3) (s : B.space.S) :
    s∈bridgeU B∨s∈B.c_punc.source := by
  by_cases h : s∈B.c_punc.source
  · exact Or.inr h
  · left
    rintro ⟨X,hX,rfl⟩
    apply h
    apply B.c_punc.map_target
    rw [B.hc_punc_tgt]
    exact ⟨hX.1,hX.2.trans_lt (by norm_num)⟩

private theorem bridgeU_K₀ (B : PuncturedBridgePackage3) : B.K₀⊆bridgeU B := by
  intro s hs
  rintro ⟨X,hX,rfl⟩
  apply Set.disjoint_left.mp B.hK₀_disj_punc hs
  apply B.c_punc.map_target
  rw [B.hc_punc_tgt]
  exact ⟨hX.1,hX.2.trans_lt (by norm_num)⟩

private theorem bridgeOverlap_norm (B : PuncturedBridgePackage3) {s : B.space.S}
    (hs : s∈bridgeU B∩B.c_punc.source) : 6<‖B.c_punc s‖ ∧ ‖B.c_punc s‖<7 := by
  have ht := B.c_punc.map_source hs.2
  rw [B.hc_punc_tgt] at ht
  refine ⟨lt_of_not_ge ?_,ht.2⟩
  intro h
  exact hs.1 ⟨B.c_punc s,⟨ht.1,h⟩,B.c_punc.left_inv hs.2⟩

private def basePatch (B : PuncturedBridgePackage3) (P : StablePiece) :
    LocalPatch B.D_bridge where
  U := bridgeU B
  openU := bridgeU_open B
  c := B.c_punc
  cAtlas := B.hc_punc_atlas
  cover := bridgeU_cover B
  g := gBilin (completeControl P).toProfile
  K := kBilin (completeControl P).toProfile
  gS := fun X hX=>gBilin_smoothAt _ (by rw [B.hc_punc_tgt] at hX; exact norm_pos_iff.mp hX.1)
  kS := fun X hX=>kBilin_smoothAt _ (by rw [B.hc_punc_tgt] at hX; exact norm_pos_iff.mp hX.1)
  gPos := fun X hX v hv=>gBilin_positive _ (by rw [B.hc_punc_tgt] at hX; exact norm_pos_iff.mp hX.1) hv
  gSym := fun X _ v w=>gBilin_symm _ X v w
  kSym := fun X _ v w=>kBilin_symm _ X v w
  constraints := (profile_constraints P).mono (by
    intro X hX
    rw [B.hc_punc_tgt] at hX
    exact norm_pos_iff.mp hX.1)
  gOverlap := by
    intro s hs
    obtain ⟨hX,hX'⟩ := bridgeOverlap_norm B hs
    have h0 : 0<‖B.c_punc s‖ := by linarith
    have ht : RadialJets.tau (B.c_punc s)≤0 := by
      unfold RadialJets.tau RadialJets.radius
      exact sub_nonpos.mpr (Real.log_le_log (by norm_num) hX.le)
    apply chartPull_of_coordinates B.hc_punc_atlas _ _ hs.2
    rw [B.hD_punc_met _ h0 hX',gBilin_kasner _ (norm_pos_iff.mp h0) (completeProfile_kasner P ht).1]
  kOverlap := by
    intro s hs
    obtain ⟨hX,hX'⟩ := bridgeOverlap_norm B hs
    have h0 : 0<‖B.c_punc s‖ := by linarith
    have ht : RadialJets.tau (B.c_punc s)≤0 := by
      unfold RadialJets.tau RadialJets.radius
      exact sub_nonpos.mpr (Real.log_le_log (by norm_num) hX.le)
    obtain ⟨hr,hv,hPi,hT,hρ⟩ := completeProfile_kasner P ht
    apply chartPull_of_coordinates B.hc_punc_atlas _ _ hs.2
    rw [B.hD_punc_sec _ h0 hX',kBilin_kasner _ (norm_pos_iff.mp h0) hr hv hPi hT hρ]

private def baseData (B : PuncturedBridgePackage3) (P : StablePiece) :
    VacuumInitialData Vec3 B.space.S := (basePatch B P).data

private theorem baseData_preserves (B : PuncturedBridgePackage3) (P : StablePiece) {s : B.space.S}
    (hs : s∈B.K₀) :
    (baseData B P).metric.form s=B.D_bridge.metric.form s ∧
      (baseData B P).second s=B.D_bridge.second s :=
  (basePatch B P).preserve (bridgeU_K₀ B hs)


private theorem punctureRadius_lt_seven {A : MonotoneRadius} (hA : 0<A.start) :
    punctureRadius A<7 := by
  have he : Real.exp (-A.start)<1 := by rw [←Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  unfold punctureRadius
  linarith

private theorem rawSource_in_chart (B : PuncturedBridgePackage3) {A : MonotoneRadius}
    (hA : 0<A.start) : radialSource A⊆B.c_punc.target := by
  intro X hX
  rw [B.hc_punc_tgt]
  exact ⟨hX.1,hX.2.trans (punctureRadius_lt_seven hA)⟩

private def commonEndChart (B : PuncturedBridgePackage3) (A : MonotoneRadius) :
    OpenPartialHomeomorph B.space.S Vec3 := B.c_punc.trans (radialChart A)

private theorem commonEndChart_target (B : PuncturedBridgePackage3) {A : MonotoneRadius}
    (hA : 0<A.start) : (commonEndChart B A).target=radialTarget A := by
  unfold commonEndChart
  rw [OpenPartialHomeomorph.trans_target]
  apply inter_eq_left.mpr
  exact fun Y hY=>rawSource_in_chart B hA (radialBackward_mem A hY)

private theorem commonEndChart_atlas (B : PuncturedBridgePackage3) {A : MonotoneRadius}
    (hA : 0<A.start) : commonEndChart B A∈IsManifold.maximalAtlas I₃ ∞ B.space.S := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro s hs
    change s∈B.c_punc.source ∧ B.c_punc s∈radialSource A at hs
    exact ((radialForward_smoothAt A hs.2).contMDiffAt.comp s
      (contMDiffAt_of_mem_maximalAtlas B.hc_punc_atlas hs.1)).contMDiffWithinAt
  · intro Y hY
    have hy : Y∈radialTarget A := by rwa [commonEndChart_target B hA] at hY
    have hs : radialBackward A Y∈B.c_punc.target :=
      rawSource_in_chart B hA (radialBackward_mem A hy)
    exact ((contMDiffAt_symm_of_mem_maximalAtlas B.hc_punc_atlas hs).comp Y
      (radialBackward_smoothAt A hy).contMDiffAt).contMDiffWithinAt

private theorem invLogRadius_tendsto (A : MonotoneRadius) : Tendsto (invLogRadius A) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_gt_atTop (logRadius A (max M 0)),
    eventually_gt_atTop (logRadius A 0)] with z hz hz₀
  have h := invLogRadius_spec A hz₀
  have ht : max M 0 < invLogRadius A z := by
    by_contra! H
    have H' := (logRadius_strictMono A).monotoneOn h.1.le (le_max_right M 0) H
    rw [h.2] at H'
    exact (not_le_of_gt hz) H'
  exact (le_max_left M 0).trans ht.le

private theorem radialBackward_escape (A : MonotoneRadius) :
    Tendsto (radialBackward A) (cocompact Vec3) (𝓝[≠] (0:Vec3)) := by
  have hNorm : Tendsto (fun Y:Vec3=>‖Y‖) (cocompact Vec3) atTop := tendsto_norm_cocompact_atTop
  have hLog : Tendsto (fun Y:Vec3=>Real.log ‖Y‖) (cocompact Vec3) atTop :=
    Real.tendsto_log_atTop.comp hNorm
  have hInv : Tendsto (fun Y:Vec3=>invLogRadius A (Real.log ‖Y‖)) (cocompact Vec3) atTop :=
    (invLogRadius_tendsto A).comp hLog
  have hAdd : Tendsto (fun Y:Vec3=>A.start+invLogRadius A (Real.log ‖Y‖)) (cocompact Vec3) atTop :=
    tendsto_atTop_add_const_left _ A.start hInv
  have hn : Tendsto (fun Y:Vec3=> -(A.start+invLogRadius A (Real.log ‖Y‖))) (cocompact Vec3) atBot :=
    tendsto_neg_atTop_atBot.comp hAdd
  have hR : Tendsto (fun Y:Vec3=>6*Real.exp (-(A.start+invLogRadius A (Real.log ‖Y‖))))
      (cocompact Vec3) (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hn).const_mul (6:ℝ)
  have hEq : (fun Y:Vec3=>‖radialBackward A Y‖)=ᶠ[cocompact Vec3]
      (fun Y=>6*Real.exp (-(A.start+invLogRadius A (Real.log ‖Y‖)))) := by
    filter_upwards [(tendsto_atTop.1 hNorm 1)] with Y hY
    exact radialBackward_norm A (by linarith)
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact hR.congr' hEq.symm
  · filter_upwards [tendsto_atTop.1 hNorm (outerRadius A+1)] with Y hY
    have hY' : Y∈radialTarget A := by change outerRadius A<‖Y‖; linarith
    exact norm_pos_iff.mp (radialBackward_mem A hY').1

private theorem commonEndChart_escape (B : PuncturedBridgePackage3) (A : MonotoneRadius) :
    Tendsto (commonEndChart B A).symm (cocompact Vec3) (cocompact B.space.S) :=
  B.tendsto_punc_symm_cocompact.comp (radialBackward_escape A)

private theorem commonEndCore (B : PuncturedBridgePackage3) {A : MonotoneRadius} (hA : 0<A.start) :
    ∃ C : Set B.space.S,IsCompact C ∧
      Cᶜ⊆(commonEndChart B A).symm '' {Y:Vec3 | outerRadius A+1<‖Y‖} := by
  have hR : 0<outerRadius A := outerRadius_pos A
  have hR' : logRadius A 0<Real.log (outerRadius A+2) := by
    unfold logRadius
    rw [add_zero]
    change Real.log (outerRadius A)<Real.log (outerRadius A+2)
    exact Real.log_lt_log hR (lt_add_of_pos_right _ (by norm_num))
  obtain ⟨T,hT,hET⟩ := exists_log_radius A hR'
  have hET' : A.F.radius (A.start+T)=outerRadius A+2 := by
    unfold logRadius at hET
    exact Real.log_injOn_pos (A.F.radius_pos _) (add_pos hR (by norm_num)) hET
  let d := 6*Real.exp (-(A.start+T))
  have hd : 0<d := by dsimp [d]; positivity
  have hd' : d<punctureRadius A := by
    unfold d punctureRadius
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)
  have hd7 := hd'.trans (punctureRadius_lt_seven hA)
  let C := Set.univ \ (B.c_punc.symm '' {X:Vec3|0<‖X‖ ∧ ‖X‖<d})
  refine ⟨C,B.isCompact_compl_puncBall d hd hd7,?_⟩
  intro s hs
  have H : s∈B.c_punc.symm '' {X:Vec3|0<‖X‖ ∧ ‖X‖<d} := by
    by_contra h
    exact hs ⟨mem_univ s,h⟩
  obtain ⟨X,hX,rfl⟩ := H
  have hXS : X∈radialSource A := ⟨hX.1,hX.2.trans hd'⟩
  have hxT : A.start+T<RadialJets.tau X := by
    unfold RadialJets.tau RadialJets.radius
    have h := Real.log_lt_log hX.1 hX.2
    have hdL : Real.log d=Real.log 6-(A.start+T) := by
      unfold d
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
      ring
    rw [hdL] at h
    linarith
  let Y := radialForward A X
  have hYr : ‖Y‖=A.F.radius (RadialJets.tau X) := radialForward_norm A hX.1
  have hY : outerRadius A+1<‖Y‖ := by
    rw [hYr]
    have hM := logRadius_strictMono A hT.le (show 0≤RadialJets.tau X-A.start by linarith)
      (show T<RadialJets.tau X-A.start by linarith)
    unfold logRadius at hM
    rw [show A.start+(RadialJets.tau X-A.start)=RadialJets.tau X by ring] at hM
    have hL := (Real.log_lt_log_iff (A.F.radius_pos _) (A.F.radius_pos _)).mp hM
    rw [hET'] at hL
    linarith
  refine ⟨Y,hY,?_⟩
  change B.c_punc.symm (radialBackward A Y)=B.c_punc.symm X
  rw [radial_left A hXS]

private def commonEnd (B : PuncturedBridgePackage3) {A : MonotoneRadius} (hA : 0<A.start) :
    AsymptoticallyFlatStructure3 B.space.S where
  numEnds := 1
  one_le_numEnds := le_rfl
  R₀ := outerRadius A
  hR₀_pos := outerRadius_pos A
  core := Classical.choose (commonEndCore B hA)
  isCompact_core := (Classical.choose_spec (commonEndCore B hA)).1
  endChart := fun _=>commonEndChart B A
  endChart_mem := fun _=>commonEndChart_atlas B hA
  endChart_target := fun _=>commonEndChart_target B hA
  endChart_disjoint := by intro a b hne; exact (hne (Subsingleton.elim a b)).elim
  compl_core_subset := by
    intro s hs
    exact mem_iUnion.mpr ⟨0,(Classical.choose_spec (commonEndCore B hA)).2 hs⟩
  endChart_cocompact := fun _=>commonEndChart_escape B A



private theorem radial_agree_of_prefix {P Q : StablePiece} {L : ℝ}
    (he : ∀ t≤L,P.F.EqAt Q.F t) {t : ℝ} (ht : 0≤t) (hL : t≤L) :
    P.F.radius t=Q.F.radius t := by
  apply radius_eq_of_agree
  rw [uIcc_of_le ht]
  exact fun s hs=>(he s (hs.2.trans hL)).1

private theorem completeProfile_agrees {P Q : StablePiece} {L t : ℝ}
    (he : ∀ t≤L,P.F.EqAt Q.F t) (ht : 0≤t) (hL : t≤L) :
    let F := (completeControl P).toProfile
    let G := (completeControl Q).toProfile
    F.r t=G.r t∧F.p t=G.p t∧F.v t=G.v t∧F.P t=G.P t∧F.T t=G.T t∧F.rho t=G.rho t := by
  let F := completeControl P
  let G := completeControl Q
  have H := he t hL
  have HP := completeControl_agrees P ht
  have HQ := completeControl_agrees Q ht
  have hr : F.radius t=G.radius t := (completeControl_radius P ht).trans
    ((radial_agree_of_prefix he ht hL).trans (completeControl_radius Q ht).symm)
  change F.radius t=G.radius t ∧ F.p t=G.p t ∧
    F.Q t*F.u t/F.radius t=G.Q t*G.u t/G.radius t∧1/F.u t=1/G.u t∧ -F.x t= -G.x t∧F.rho t=G.rho t
  have hp := HP.1.trans (H.1.trans HQ.1.symm)
  have hx := HP.2.1.trans (H.2.1.trans HQ.2.1.symm)
  have hu := HP.2.2.1.trans (H.2.2.1.trans HQ.2.2.1.symm)
  have hQ := HP.2.2.2.1.trans (H.2.2.2.1.trans HQ.2.2.2.1.symm)
  have hρ := HP.2.2.2.2.trans (H.2.2.2.2.trans HQ.2.2.2.2.symm)
  exact ⟨hr,hp,by rw [hQ,hu,hr],by rw [hu],by rw [hx],hρ⟩

private theorem profile_bilins_agree {P Q : StablePiece} {L : ℝ}
    (he : ∀ t≤L,P.F.EqAt Q.F t) {X : Vec3} (ht : 0≤RadialJets.tau X)
    (hL : RadialJets.tau X≤L) :
    gBilin (completeControl P).toProfile X=gBilin (completeControl Q).toProfile X∧
      kBilin (completeControl P).toProfile X=kBilin (completeControl Q).toProfile X := by
  obtain ⟨hr,hp,hv,hPi,hT,hρ⟩ := completeProfile_agrees he ht hL
  constructor
  · unfold gBilin lfun
    rw [hr]
  · unfold kBilin Profile.kCoord ConformalCoordinates.second Hfield Hmat K0 H0
    unfold lfun A0 A2 E0 E2 V S2
    rw [hr,hv,hPi,hT,hρ]

private theorem equal_radialTargets {P Q : StablePiece} {L : ℝ}
    (he : ∀ t≤L,P.F.EqAt Q.F t) (hL : P.start≤L)
    (hq : ∀ t≥P.start,(1/2:ℝ)<Q.F.p t) :
    radialTarget P.monotoneRadius=radialTarget (⟨Q.F,P.start,hq⟩ : MonotoneRadius) := by
  have hr := radial_agree_of_prefix he P.startPos.le hL
  unfold radialTarget outerRadius
  change {Y : Vec3|P.F.radius P.start<‖Y‖}={Y : Vec3|Q.F.radius P.start<‖Y‖}
  rw [hr]

private def variantChart (B : PuncturedBridgePackage3) (P Q : StablePiece)
    (hq : ∀ t≥P.start,(1/2:ℝ)<Q.F.p t) :
    OpenPartialHomeomorph B.space.S Vec3 :=
  (commonEndChart B P.monotoneRadius).trans (radialChart (⟨Q.F,P.start,hq⟩ : MonotoneRadius)).symm

private theorem variantChart_target (B : PuncturedBridgePackage3) {P Q : StablePiece} {L : ℝ}
    (he : ∀ t≤L,P.F.EqAt Q.F t) (hL : P.start≤L)
    (hq : ∀ t≥P.start,(1/2:ℝ)<Q.F.p t) :
    (variantChart B P Q hq).target=radialSource P.monotoneRadius := by
  unfold variantChart
  rw [OpenPartialHomeomorph.trans_target]
  change radialSource P.monotoneRadius ∩
    radialForward (⟨Q.F,P.start,hq⟩ : MonotoneRadius) ⁻¹' (commonEndChart B P.monotoneRadius).target = _
  rw [commonEndChart_target B P.startPos,equal_radialTargets he hL hq]
  exact inter_eq_left.mpr (fun X hX=>radialForward_mem (⟨Q.F,P.start,hq⟩ : MonotoneRadius) hX)

private theorem variantChart_source (B : PuncturedBridgePackage3) {P Q : StablePiece} {L : ℝ}
    (he : ∀ t≤L,P.F.EqAt Q.F t) (hL : P.start≤L)
    (hq : ∀ t≥P.start,(1/2:ℝ)<Q.F.p t) :
    (variantChart B P Q hq).source=(commonEndChart B P.monotoneRadius).source := by
  unfold variantChart
  rw [OpenPartialHomeomorph.trans_source]
  apply inter_eq_left.mpr
  intro s hs
  change commonEndChart B P.monotoneRadius s∈radialTarget (⟨Q.F,P.start,hq⟩ : MonotoneRadius)
  rw [←equal_radialTargets he hL hq,←commonEndChart_target B P.startPos]
  exact (commonEndChart B P.monotoneRadius).map_source hs

private theorem variantChart_atlas (B : PuncturedBridgePackage3) {P Q : StablePiece} {L : ℝ}
    (he : ∀ t≤L,P.F.EqAt Q.F t) (hL : P.start≤L)
    (hq : ∀ t≥P.start,(1/2:ℝ)<Q.F.p t) :
    variantChart B P Q hq∈IsManifold.maximalAtlas I₃ ∞ B.space.S := by
  let c := commonEndChart B P.monotoneRadius
  let A : MonotoneRadius := ⟨Q.F,P.start,hq⟩
  have hc := commonEndChart_atlas B (A:=P.monotoneRadius) P.startPos
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro s hs
    have hs' : s∈c.source := (variantChart_source B he hL hq) ▸ hs
    have hY : c s∈radialTarget A := by
      change c s∈radialTarget (⟨Q.F,P.start,hq⟩ : MonotoneRadius)
      rw [←equal_radialTargets he hL hq,←commonEndChart_target B P.startPos]
      exact c.map_source hs'
    exact ((radialBackward_smoothAt A hY).contMDiffAt.comp s
      (contMDiffAt_of_mem_maximalAtlas hc hs')).contMDiffWithinAt
  · intro X hX
    have hX' : X∈radialSource A := (variantChart_target B he hL hq) ▸ hX
    have hY : radialForward A X∈c.target := by
      change radialForward A X∈(commonEndChart B P.monotoneRadius).target
      rw [commonEndChart_target B P.startPos,equal_radialTargets he hL hq]
      exact radialForward_mem A hX'
    exact ((contMDiffAt_symm_of_mem_maximalAtlas hc hY).comp X
      (radialForward_smoothAt A hX').contMDiffAt).contMDiffWithinAt

private theorem variantChart_raw_on_prefix (B : PuncturedBridgePackage3) {P Q : StablePiece}
    {L : ℝ} (he : ∀ t≤L,P.F.EqAt Q.F t)
    (hq : ∀ t≥P.start,(1/2:ℝ)<Q.F.p t)
    {s : B.space.S} (hs : s∈(commonEndChart B P.monotoneRadius).source)
    (hL : RadialJets.tau (B.c_punc s)≤L) :
    variantChart B P Q hq s=B.c_punc s := by
  let X := B.c_punc s
  let A' : MonotoneRadius := ⟨Q.F,P.start,hq⟩
  have hX : X∈radialSource P.monotoneRadius := hs.2
  have ht : P.start<RadialJets.tau X := tau_gt_start P.monotoneRadius hX
  have hr := radial_agree_of_prefix he (P.startPos.trans ht).le hL
  have hf : radialForward P.monotoneRadius X=radialForward A' X := by
    unfold radialForward
    change (P.F.radius (RadialJets.tau X)/‖X‖) • X=(Q.F.radius (RadialJets.tau X)/‖X‖) • X
    rw [hr]
  change radialBackward A' (radialForward P.monotoneRadius X)=X
  rw [hf,radial_left A' hX]

private theorem variantChart_locally_raw (B : PuncturedBridgePackage3) {P Q : StablePiece}
    {L : ℝ} (he : ∀ t≤L,P.F.EqAt Q.F t)
    (hq : ∀ t≥P.start,(1/2:ℝ)<Q.F.p t)
    {s : B.space.S} (hs : s∈(commonEndChart B P.monotoneRadius).source)
    (hL : RadialJets.tau (B.c_punc s)<L) :
    (variantChart B P Q hq : B.space.S→Vec3)=ᶠ[𝓝 s] B.c_punc := by
  have hsm := (contMDiffAt_of_mem_maximalAtlas B.hc_punc_atlas hs.1).continuousAt
  have hx := norm_pos_iff.mp (show 0<‖B.c_punc s‖ from hs.2.1)
  have ht := (tau_smoothAt hx).continuousAt.comp hsm
  filter_upwards [(commonEndChart B P.monotoneRadius).open_source.mem_nhds hs,
    ht.eventually (Iio_mem_nhds hL)] with q hq' hq''
  exact variantChart_raw_on_prefix B he hq hq' hq''.le



private def cutRadius (L : ℝ) : ℝ := 6*Real.exp (-L)

private def protectU (B : PuncturedBridgePackage3) (L : ℝ) : Set B.space.S :=
  (B.c_punc.symm '' {X : Vec3|0<‖X‖ ∧ ‖X‖≤cutRadius L})ᶜ

private theorem protectU_open (B : PuncturedBridgePackage3) {L : ℝ} (hL : 0<L) : IsOpen (protectU B L) := by
  have h0 : 0<cutRadius L := by unfold cutRadius; positivity
  have he : Real.exp (-L)<1 := by rw [←Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have h7 : cutRadius L<7 := by unfold cutRadius; linarith
  exact (B.isClosed_puncClosedBall _ h0 h7).isOpen_compl

private theorem exists_protect_cut (B : PuncturedBridgePackage3) (P : StablePiece)
    (C : Set B.space.S) (hC : IsCompact C) :
    ∃ L : ℝ,P.start+1<L ∧ C⊆protectU B L := by
  have hn := B.tendsto_punc_symm_cocompact hC.compl_mem_cocompact
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hn
  let L := max (P.start+2) (Real.log (6/(δ/2))+1)
  have hL : P.start+1<L := by dsimp [L]; linarith [le_max_left (P.start+2) (Real.log (6/(δ/2))+1)]
  have hδ' : 0<δ/2 := by positivity
  have hD : cutRadius L<δ := by
    have H : -L< -(Real.log (6/(δ/2))) := by dsimp [L]; linarith [le_max_right (P.start+2) (Real.log (6/(δ/2))+1)]
    have hE := Real.exp_lt_exp.mpr H
    rw [Real.exp_neg (Real.log (6/(δ/2))),Real.exp_log (by positivity : (0:ℝ)<6/(δ/2))] at hE
    unfold cutRadius
    have hEq : 6*(6/(δ/2))⁻¹=δ/2 := by field_simp [hδ.ne']
    linarith [mul_lt_mul_of_pos_left hE (by norm_num : (0:ℝ)<6),hEq]
  refine ⟨L,hL,?_⟩
  intro s hs
  rintro ⟨X, hX,rfl⟩
  have hx : X≠0 := norm_pos_iff.mp hX.1
  apply hsub (show X∈Metric.ball 0 δ∩({0}ᶜ : Set Vec3) from
    ⟨by rw [Metric.mem_ball,dist_zero_right]; exact hX.2.trans_lt hD,hx⟩)
  exact hs

private theorem protectU_cover (B : PuncturedBridgePackage3) {P : StablePiece} {L : ℝ}
    (hL : P.start<L) (s : B.space.S) :
    s∈protectU B L∨s∈(commonEndChart B P.monotoneRadius).source := by
  by_cases h : s∈protectU B L
  · exact Or.inl h
  · right
    have H : s∈B.c_punc.symm '' {X:Vec3|0<‖X‖ ∧ ‖X‖≤cutRadius L} := by
      exact Classical.not_not.mp h
    obtain ⟨X,hX,rfl⟩ := H
    have hD : cutRadius L<punctureRadius P.monotoneRadius := by
      change 6*Real.exp (-L)<6*Real.exp (-P.start)
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)
    have hXs : X∈radialSource P.monotoneRadius := ⟨hX.1,hX.2.trans_lt hD⟩
    have hXt := rawSource_in_chart B (A:=P.monotoneRadius) P.startPos hXs
    change B.c_punc.symm X∈B.c_punc.source ∧ B.c_punc (B.c_punc.symm X)∈radialSource P.monotoneRadius
    exact ⟨B.c_punc.map_target hXt,by rwa [B.c_punc.right_inv hXt]⟩

private theorem protect_overlap_time (B : PuncturedBridgePackage3) {P : StablePiece} {L : ℝ}
    {s : B.space.S} (hs : s∈protectU B L∩(commonEndChart B P.monotoneRadius).source) :
    0<RadialJets.tau (B.c_punc s) ∧ RadialJets.tau (B.c_punc s)<L := by
  have hX : B.c_punc s∈radialSource P.monotoneRadius := hs.2.2
  have ht := tau_gt_start P.monotoneRadius hX
  have hCut : cutRadius L<‖B.c_punc s‖ := by
    by_contra! h
    exact hs.1 ⟨B.c_punc s,⟨hX.1,h⟩,B.c_punc.left_inv hs.2.1⟩
  have hD : Real.log (cutRadius L)=Real.log 6-L := by
    unfold cutRadius
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
    ring
  have H := Real.log_lt_log (show 0<cutRadius L from by unfold cutRadius; positivity) hCut
  rw [hD] at H
  refine ⟨P.startPos.trans ht,?_⟩
  unfold RadialJets.tau RadialJets.radius
  linarith

private theorem variantChart_same_deriv (B : PuncturedBridgePackage3) {P Q : StablePiece}
    {L : ℝ} (he : ∀ t≤L,P.F.EqAt Q.F t)
    (hq : ∀ t≥P.start,(1/2:ℝ)<Q.F.p t) {s : B.space.S}
    (hs : s∈(commonEndChart B P.monotoneRadius).source)
    (hL : RadialJets.tau (B.c_punc s)<L) :
    @Eq (Vec3→L[ℝ] Vec3) (mfderiv I₃ I₃ (variantChart B P Q hq) s) (mfderiv I₃ I₃ B.c_punc s) := by
  have H := (variantChart_locally_raw B he hq hs hL).mfderiv_eq (I:=I₃) (I':=I₃)
  exact H

private def familyPatch (B : PuncturedBridgePackage3) (P Q : StablePiece) {L : ℝ}
    (hL : P.start+1<L) (he : ∀ t≤L,P.F.EqAt Q.F t)
    (hq : ∀ t≥P.start,(1/2:ℝ)<Q.F.p t) : LocalPatch (baseData B P) where
  U := protectU B L
  openU := protectU_open B (by linarith [P.startPos])
  c := variantChart B P Q hq
  cAtlas := variantChart_atlas B he (by linarith) hq
  cover := fun s=>by
    rw [variantChart_source B he (by linarith) hq]
    exact protectU_cover B (by linarith) s
  g := gBilin (completeControl Q).toProfile
  K := kBilin (completeControl Q).toProfile
  gS := fun X hX=>gBilin_smoothAt _ (norm_pos_iff.mp ((variantChart_target B he (by linarith) hq ▸ hX).1))
  kS := fun X hX=>kBilin_smoothAt _ (norm_pos_iff.mp ((variantChart_target B he (by linarith) hq ▸ hX).1))
  gPos := fun X hX v hv=>gBilin_positive _ (norm_pos_iff.mp ((variantChart_target B he (by linarith) hq ▸ hX).1)) hv
  gSym := fun X _ v w=>gBilin_symm _ X v w
  kSym := fun X _ v w=>kBilin_symm _ X v w
  constraints := (profile_constraints Q).mono (by
    intro X hX
    rw [variantChart_target B he (by linarith) hq] at hX
    exact norm_pos_iff.mp hX.1)
  gOverlap := by
    intro s hs
    have hs' : s∈protectU B L∩(commonEndChart B P.monotoneRadius).source :=
      ⟨hs.1,variantChart_source B he (by linarith) hq ▸ hs.2⟩
    obtain ⟨h0,hL'⟩ := protect_overlap_time B hs'
    have hval := variantChart_raw_on_prefix B he hq hs'.2 hL'.le
    have hmd := variantChart_same_deriv B he hq hs'.2 hL'
    have hb := (profile_bilins_agree he h0.le hL'.le).1
    have hraw : s∈B.c_punc.source := hs'.2.1
    unfold baseData LocalPatch.data
    change chartPull (variantChart B P Q hq) (gBilin (completeControl Q).toProfile) s=
      patchForm B.c_punc (gBilin (completeControl P).toProfile) B.D_bridge.metric.form s
    unfold patchForm
    rw [dite_eq_left hraw]
    ext v w
    unfold chartPull
    simp only [ContinuousLinearMap.bilinearComp_apply]
    rw [hval,←hb]
    exact congrArg (fun D : Vec3→L[ℝ] Vec3=>gBilin (completeControl P).toProfile (B.c_punc s) (D v) (D w)) hmd
  kOverlap := by
    intro s hs
    have hs' : s∈protectU B L∩(commonEndChart B P.monotoneRadius).source :=
      ⟨hs.1,variantChart_source B he (by linarith) hq ▸ hs.2⟩
    obtain ⟨h0,hL'⟩ := protect_overlap_time B hs'
    have hval := variantChart_raw_on_prefix B he hq hs'.2 hL'.le
    have hmd := variantChart_same_deriv B he hq hs'.2 hL'
    have hb := (profile_bilins_agree he h0.le hL'.le).2
    have hraw : s∈B.c_punc.source := hs'.2.1
    change chartPull (variantChart B P Q hq) (kBilin (completeControl Q).toProfile) s=
      patchForm B.c_punc (kBilin (completeControl P).toProfile) B.D_bridge.second s
    unfold patchForm
    rw [dite_eq_left hraw]
    ext v w
    unfold chartPull
    simp only [ContinuousLinearMap.bilinearComp_apply]
    rw [hval,←hb]
    exact congrArg (fun D : Vec3→L[ℝ] Vec3=>kBilin (completeControl P).toProfile (B.c_punc s) (D v) (D w)) hmd



end CompleteCollar

namespace LogSymbols

open ControlConstruction EntranceReconstruction
open scoped ContDiff BigOperators
open MeasureTheory

private def tailLogStart (P : StablePiece) : ℝ := logRadius P.monotoneRadius 0
private def tailTime (P : StablePiece) (z : ℝ) : ℝ := invLogRadius P.monotoneRadius z
private def tailState (P : StablePiece) (z : ℝ) : Vec3 := P.Y (tailTime P z)

private theorem tailTime_pos (P : StablePiece) {z : ℝ} (hz : tailLogStart P < z) :
    0 < tailTime P z := (invLogRadius_spec P.monotoneRadius hz).1

private theorem tailRadius_eq (P : StablePiece) {z : ℝ} (hz : tailLogStart P < z) :
    P.F.radius (P.start+tailTime P z)=Real.exp z := by
  have h := (invLogRadius_spec P.monotoneRadius hz).2
  change Real.log (P.F.radius (P.start+tailTime P z))=z at h
  exact (Real.exp_log (P.F.radius_pos _)).symm.trans (congrArg Real.exp h)

private theorem tailState_smoothAt (P : StablePiece) {z : ℝ} (hz : tailLogStart P < z) :
    ContDiffAt ℝ ∞ (tailState P) z :=
  P.yS.contDiffAt.comp z (invLogRadius_smoothAt P.monotoneRadius hz)

private theorem stableP_half (P : StablePiece) {t : ℝ} (ht : 0≤t) :
    (1/2:ℝ)≤P.Y t 0 := by
  have h := (P.yRegion t ht).1.1
  unfold StableSweep.δ at h
  linarith

private theorem stableRad_lower (P : StablePiece) {t : ℝ} (ht : 0≤t) :
    minRad/2≤StableSweep.rad P.u₀ 0 (P.Y t 0) (P.Y t 1) := by
  have hu : P.u₀∈Icc 0 StableSweep.uMax := ⟨P.uPos.le,P.uMax⟩
  have hc := StableSweep.region_closed (P.yRegion t ht)
  have hWall := StableSweep.safeWall_eq ((by norm_num : (1/10:ℝ)≤6/31).trans (StableSweep.A_bounds hu).1)
  have hx : P.Y t 1∈Icc (StableSweep.wall P.u₀) (1/2) := by simpa only [hWall] using hc.2.1
  exact StableSweep.rad_pos_in_region hu hc.1 (by norm_num [StableSweep.δ]) hx

private theorem stableRegP_eq (P : StablePiece) {t : ℝ} (ht : 0≤t) :
    StableSweep.regP (P.Y t 0)=P.Y t 0 :=
  regularize_eq (by norm_num) (by linarith [stableP_half P ht])

private theorem stableRegRad_eq (P : StablePiece) {t : ℝ} (ht : 0≤t) :
    StableSweep.regRad P.u₀ 0 (P.Y t 0) (P.Y t 1)=StableSweep.rad P.u₀ 0 (P.Y t 0) (P.Y t 1) := by
  unfold StableSweep.regRad
  rw [stableRegP_eq P ht]
  exact regularize_eq (by norm_num [minRad]) (by linarith [stableRad_lower P ht])

private def radialVector (P : StablePiece) (Y : Vec3) : Vec3 :=
  (1/StableSweep.regP (Y 0)) • StableSweep.clampedField (fun _=>P.u₀) (fun _=>0) 0 Y

private theorem radial_clamped_smooth (u : ℝ) :
    ContDiff ℝ ∞ (fun Y:Vec3=>StableSweep.clampedField (fun _=>u) (fun _=>0) 0 Y) := by
  have hc : ContDiff ℝ ∞ (fun _ : ℝ=>u) := contDiff_const
  have hz : ContDiff ℝ ∞ (fun _ : ℝ=>(0:ℝ)) := contDiff_const
  have H := StableSweep.smooth_clampedField hc hz
  have hPair : ContDiff ℝ ∞ (fun Y:Vec3=>((0:ℝ),Y)) := contDiff_const.prodMk contDiff_id
  simpa only [Function.comp_def,Function.uncurry] using H.comp hPair

private theorem radial_inv_smooth :
    ContDiff ℝ ∞ (fun Y:Vec3=>1/StableSweep.regP (Y 0)) := by
  have hp : ContDiff ℝ ∞ (fun Y:Vec3=>StableSweep.regP (Y 0)) :=
    (regularize_smooth _).comp (coord3 0).contDiff
  have hp0 (Y : Vec3) : 0<StableSweep.regP (Y 0) := lt_of_lt_of_le (by norm_num) (regularize_ge (by norm_num) _)
  exact contDiff_const.div hp (fun Y=>(hp0 Y).ne')

private theorem radialVector_smooth (P : StablePiece) : ContDiff ℝ ∞ (radialVector P) := by
  unfold radialVector
  exact radial_inv_smooth.smul (radial_clamped_smooth P.u₀)

private theorem tailState_derivative (P : StablePiece) {z : ℝ} (hz : tailLogStart P < z) :
    HasDerivAt (tailState P) (radialVector P (tailState P z)) z := by
  let t := tailTime P z
  have ht : 0<t := tailTime_pos P hz
  have hP := (P.tail t ht.le).1
  have hL := invLogRadius_derivative P.monotoneRadius hz
  have H := (P.yDeriv t ht.le).scomp z hL
  have hu : P.u₀∈Icc 0 StableSweep.uMax := ⟨P.uPos.le,P.uMax⟩
  have hh : |(0:ℝ)| ≤StableSweep.δ := by norm_num [StableSweep.δ]
  have he := StableSweep.clampedField_eq (u:=fun _=>P.u₀) (h:=fun _=>0) (t:=0) hu hh
    (StableSweep.region_closed (P.yRegion t ht.le))
  change HasDerivAt (tailState P)
    ((1/P.F.p (P.start+t)) • StableSweep.coreField P.u₀ 0 (P.Y t 0) (P.Y t 1) (P.Y t 2)) z at H
  change HasDerivAt (tailState P) ((1/StableSweep.regP (P.Y t 0)) •
    StableSweep.clampedField (fun _=>P.u₀) (fun _=>0) 0 (P.Y t)) z
  rw [stableRegP_eq P ht.le,he]
  rw [hP] at H
  exact H

private def tailV (P : StablePiece) (z : ℝ) : ℝ := P.u₀*(tailState P z 2)/Real.exp z
private def tailW (P : StablePiece) (z : ℝ) : ℝ := (tailState P z 0)^2-1
private def tailQsq (P : StablePiece) (z : ℝ) : ℝ := (tailState P z 2)^2

private def qFactor (P : StablePiece) (Y : Vec3) : ℝ :=
  StableSweep.coefQ P.u₀ 0 (Y 0) (Y 1)/StableSweep.regP (Y 0)

private def wForce (P : StablePiece) (Y : Vec3) : ℝ :=
  (Y 1)^2-StableSweep.regRad P.u₀ 0 (Y 0) (Y 1)-P.u₀*(Y 1)^2

private theorem qFactor_smooth (P : StablePiece) : ContDiff ℝ ∞ (qFactor P) := by
  have hp : ContDiff ℝ ∞ (fun Y:Vec3=>Y 0) := (coord3 0).contDiff
  have hx : ContDiff ℝ ∞ (fun Y:Vec3=>Y 1) := (coord3 1).contDiff
  have hp' : ContDiff ℝ ∞ (fun Y:Vec3=>StableSweep.regP (Y 0)) :=
    (regularize_smooth _).comp hp
  have hp0 (Y : Vec3) : 0<StableSweep.regP (Y 0) := lt_of_lt_of_le (by norm_num) (regularize_ge (by norm_num) _)
  unfold qFactor
  apply ContDiff.div _ hp' (fun Y=>(hp0 Y).ne')
  unfold StableSweep.coefQ
  fun_prop

private theorem regRad_smooth_state (P : StablePiece) :
    ContDiff ℝ ∞ (fun Y:Vec3=>StableSweep.regRad P.u₀ 0 (Y 0) (Y 1)) := by
  have hp : ContDiff ℝ ∞ (fun Y:Vec3=>StableSweep.regP (Y 0)) :=
    (regularize_smooth _).comp (coord3 0).contDiff
  have hp0 (Y : Vec3) : 0<StableSweep.regP (Y 0) := lt_of_lt_of_le (by norm_num) (regularize_ge (by norm_num) _)
  have hx : ContDiff ℝ ∞ (fun Y : Vec3=>Y 1) := (coord3 1).contDiff
  unfold StableSweep.regRad
  apply (regularize_smooth _).comp
  unfold StableSweep.rad
  exact ((contDiff_const.mul (hx.pow 2)).add ((contDiff_const.mul hx).div hp (fun Y=>(hp0 Y).ne'))).add
    (contDiff_const.div (contDiff_const.mul hp) (fun Y=>mul_ne_zero (by norm_num) (hp0 Y).ne'))

private theorem wForce_smooth (P : StablePiece) : ContDiff ℝ ∞ (wForce P) :=
  (((coord3 1).contDiff.pow 2).sub (regRad_smooth_state P)).sub
    (contDiff_const.mul ((coord3 1).contDiff.pow 2))

private theorem tailState_coord_derivative (P : StablePiece) {z : ℝ} (hz : tailLogStart P < z) (i : Fin 3) :
    HasDerivAt (fun z=>tailState P z i)
      ((StableSweep.coreField P.u₀ 0 (tailState P z 0) (tailState P z 1) (tailState P z 2) i)/
        (tailState P z 0)) z := by
  have ht := (tailTime_pos P hz).le
  have hD := (coord3 i).hasFDerivAt.comp_hasDerivAt z (tailState_derivative P hz)
  have hU : P.u₀∈Icc 0 StableSweep.uMax := ⟨P.uPos.le,P.uMax⟩
  have he := StableSweep.clampedField_eq (u:=fun _=>P.u₀) (h:=fun _=>0) (t:=0)
    hU (by norm_num [StableSweep.δ]) (StableSweep.region_closed (P.yRegion (tailTime P z) ht))
  convert hD using 1
  · rfl
  · change _=(radialVector P (tailState P z)) i
    unfold radialVector
    change _=((1/StableSweep.regP (P.Y (tailTime P z) 0)) •
      StableSweep.clampedField (fun _=>P.u₀) (fun _=>0) 0 (P.Y (tailTime P z))) i
    rw [stableRegP_eq P ht,he]
    simp only [PiLp.smul_apply,smul_eq_mul,tailState]
    ring

private theorem tailQ_derivative (P : StablePiece) {z : ℝ} (hz : tailLogStart P < z) :
    HasDerivAt (fun z=>tailState P z 2)
      (tailState P z 2*qFactor P (tailState P z)) z := by
  have H := tailState_coord_derivative P hz 2
  unfold qFactor
  change HasDerivAt _ (tailState P z 2*(StableSweep.coefQ P.u₀ 0 (tailState P z 0)
    (tailState P z 1)/StableSweep.regP (P.Y (tailTime P z) 0))) z
  rw [stableRegP_eq P (tailTime_pos P hz).le]
  convert H using 1
  simp [StableSweep.coreField,tailState]
  ring

private theorem tailV_derivative (P : StablePiece) {z : ℝ} (hz : tailLogStart P < z) :
    HasDerivAt (tailV P) (tailV P z*(qFactor P (tailState P z)-1)) z := by
  have H := ((tailQ_derivative P hz).const_mul P.u₀).div (Real.hasDerivAt_exp z) (Real.exp_pos z).ne'
  convert H using 1
  · rfl
  · unfold tailV
    field_simp [(Real.exp_pos z).ne']

private theorem tailW_derivative (P : StablePiece) {z : ℝ} (hz : tailLogStart P < z) :
    HasDerivAt (tailW P) (-tailW P z+tailQsq P z*wForce P (tailState P z)) z := by
  have H := ((tailState_coord_derivative P hz 0).pow 2).sub_const 1
  convert H using 1
  · rfl
  · unfold tailW tailQsq wForce tailState
    rw [stableRegRad_eq P (tailTime_pos P hz).le]
    simp only [StableSweep.coreField,mkVec3_zero,StableSweep.speedP,Nat.cast_ofNat]
    have hp : 0<P.Y (tailTime P z) 0 := by linarith [stableP_half P (tailTime_pos P hz).le]
    field_simp [hp.ne']
    ring

private theorem tailQsq_derivative (P : StablePiece) {z : ℝ} (hz : tailLogStart P < z) :
    HasDerivAt (tailQsq P) (tailQsq P z*(2*qFactor P (tailState P z))) z := by
  convert (tailQ_derivative P hz).pow 2 using 1
  · rfl
  · unfold tailQsq; ring

private def LieRate (P : StablePiece) (f : Vec3→ℝ) (Y : Vec3) : ℝ :=
  fderiv ℝ f Y (radialVector P Y)

private theorem LieRate_smooth (P : StablePiece) {f : Vec3→ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (LieRate P f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply (radialVector_smooth P)

private theorem alongState_derivative (P : StablePiece) {f : Vec3→ℝ} (hf : ContDiff ℝ ∞ f)
    {z : ℝ} (hz : tailLogStart P < z) :
    HasDerivAt (fun z=>f (tailState P z)) (LieRate P f (tailState P z)) z := by
  exact ((hf.differentiable (by simp) (tailState P z)).hasFDerivAt).comp_hasDerivAt z (tailState_derivative P hz)

private theorem weightedJets (P : StablePiece) {w : ℝ→ℝ} {b f : Vec3→ℝ}
    (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (hw : ∀ z>tailLogStart P,HasDerivAt w (w z*b (tailState P z)) z) (m : ℕ) :
    ∃ A : Vec3→ℝ,ContDiff ℝ ∞ A ∧ ∀ z>tailLogStart P,
      iteratedDeriv m (fun z=>w z*f (tailState P z)) z=w z*A (tailState P z) := by
  induction m with
  | zero => exact ⟨f,hf,by simp⟩
  | succ m ih =>
    obtain ⟨A,hA,hEq⟩ := ih
    let D : Vec3→ℝ := fun Y=>b Y*A Y+LieRate P A Y
    have hD : ContDiff ℝ ∞ D := (hb.mul hA).add (LieRate_smooth P hA)
    refine ⟨D,hD,?_⟩
    intro z hz
    have he : iteratedDeriv m (fun z=>w z*f (tailState P z))=ᶠ[𝓝 z]
        (fun z=>w z*A (tailState P z)) := eventually_of_mem (Ioi_mem_nhds hz) hEq
    rw [iteratedDeriv_succ,he.deriv_eq]
    have H : HasDerivAt (fun z=>w z*A (tailState P z)) _ z :=
      (hw z hz).mul (alongState_derivative P hA hz)
    rw [H.deriv]
    unfold D
    ring

private theorem mixedJets (P : StablePiece) {f g : Vec3→ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    ∃ A B : Vec3→ℝ,ContDiff ℝ ∞ A∧ContDiff ℝ ∞ B∧∀ z>tailLogStart P,
      iteratedDeriv m (fun z=>tailW P z*f (tailState P z)+tailQsq P z*g (tailState P z)) z=
        tailW P z*A (tailState P z)+tailQsq P z*B (tailState P z) := by
  induction m with
  | zero => exact ⟨f,g,hf,hg,by simp⟩
  | succ m ih =>
    obtain ⟨A,B,hA,hB,hEq⟩ := ih
    let F : Vec3→ℝ := fun Y=> -A Y+LieRate P A Y
    let G : Vec3→ℝ := fun Y=>wForce P Y*A Y+2*qFactor P Y*B Y+LieRate P B Y
    have hF : ContDiff ℝ ∞ F := hA.neg.add (LieRate_smooth P hA)
    have hG : ContDiff ℝ ∞ G := ((wForce_smooth P).mul hA).add
      ((contDiff_const.mul (qFactor_smooth P)).mul hB) |>.add (LieRate_smooth P hB)
    refine ⟨F,G,hF,hG,?_⟩
    intro z hz
    have he : iteratedDeriv m (fun z=>tailW P z*f (tailState P z)+tailQsq P z*g (tailState P z))=ᶠ[𝓝 z]
        (fun z=>tailW P z*A (tailState P z)+tailQsq P z*B (tailState P z)) :=
      eventually_of_mem (Ioi_mem_nhds hz) hEq
    rw [iteratedDeriv_succ,he.deriv_eq]
    have H : HasDerivAt (fun z=>tailW P z*A (tailState P z)+tailQsq P z*B (tailState P z)) _ z :=
      ((tailW_derivative P hz).mul (alongState_derivative P hA hz)).add
        ((tailQsq_derivative P hz).mul (alongState_derivative P hB hz))
    rw [H.deriv]
    unfold F G
    ring

private theorem tailState_bounded (P : StablePiece) {z : ℝ} (hz : tailLogStart P < z) :
    tailState P z∈Metric.closedBall 0 4 := by
  let t := tailTime P z
  have H := StableSweep.region_closed (P.yRegion t (tailTime_pos P hz).le)
  have hp := abs_le.mp H.1
  have hU : P.u₀∈Icc 0 StableSweep.uMax := ⟨P.uPos.le,P.uMax⟩
  have hWall := StableSweep.safeWall_eq ((by norm_num : (1/10:ℝ)≤6/31).trans (StableSweep.A_bounds hU).1)
  have hx0 := H.2.1.1
  rw [hWall] at hx0
  have hx := (StableSweep.wall_spec hU).1.le.trans hx0
  have hQ := H.2.2
  have hpa : (P.Y t 0)≤2 := by unfold StableSweep.δ at hp; linarith [hp.2]
  have hpb : 0≤P.Y t 0 := (stableP_half P (tailTime_pos P hz).le).trans' (by norm_num)
  have h1 : (P.Y t 0)^2≤4 := by
    have h := pow_le_pow_left₀ hpb hpa 2
    norm_num at h
    exact h
  have h2 : (P.Y t 1)^2≤1 := by
    have h := pow_le_pow_left₀ hx (H.2.1.2.trans (by norm_num : (1/2:ℝ)≤1)) 2
    simpa using h
  have h3 : (P.Y t 2)^2≤1 := by
    have hQ1 : StableSweep.δ≤(1:ℝ) := by norm_num [StableSweep.δ]
    have h := pow_le_pow_left₀ hQ.1 (hQ.2.trans hQ1) 2
    simpa using h
  rw [Metric.mem_closedBall,dist_zero_right]
  change ‖P.Y t‖≤4
  have Hsq : ‖P.Y t‖^2=(P.Y t 0)^2+(P.Y t 1)^2+(P.Y t 2)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (P.Y t)]

private theorem stateFunction_bound (P : StablePiece) {f : Vec3→ℝ} (hf : Continuous f) :
    ∃ M : ℝ,0≤M∧∀ z>tailLogStart P,|f (tailState P z)| ≤M := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Vec3) 4).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max M 0,le_max_right _ _,fun z hz=>by
    have H := hM (tailState P z) (tailState_bounded P hz)
    simpa [Real.norm_eq_abs] using H.trans (le_max_left M 0)⟩

private theorem tail_weights (P : StablePiece) (α : Icc (0:ℝ) 1)
    (R : TailRates P α) :
    ∃ C : ℝ,0<C∧∀ z>tailLogStart P,
      |tailV P z| ≤C*Real.exp (-2*z) ∧
      |tailW P z| ≤C*Real.exp (-z) ∧
      |tailQsq P z| ≤C*Real.exp (-z) := by
  obtain ⟨W,hW,hWb⟩ := tail_w_bound R
  let A := P.u₀*R.qHi*R.rHi
  let B := R.qHi^2*R.rHi
  let C := A+B+W+1
  have hA : 0<A := mul_pos (mul_pos P.uPos R.qHiPos) R.rHiPos
  have hB : 0<B := mul_pos (sq_pos_of_pos R.qHiPos) R.rHiPos
  have hC : 0<C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro z hz
  let t:=tailTime P z
  have ht : 0≤t := (tailTime_pos P hz).le
  have hRz := tailRadius_eq P hz
  have hq : 0<P.Y t 2 := (P.yRegion t ht).2.2.1
  have hqB := (R.amplitude t ht).2
  have hrB := (R.radial t ht).2
  change P.F.radius (P.start+t)=Real.exp z at hRz
  rw [hRz] at hrB
  have hSigma : 2<targetSigma α := targetSigma_gt_two α
  have hExp₁ : Real.exp (-(targetSigma α-1)*t)*Real.exp t≤1 := by
    rw [←Real.exp_add]
    calc
      _≤Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (show 0≤targetSigma α-2 by linarith) ht])
      _=1 := Real.exp_zero
  have hExp₂ : Real.exp (-(targetSigma α-1)*t)^2*Real.exp t≤1 := by
    rw [←Real.exp_nat_mul,←Real.exp_add]
    calc
      _≤Real.exp 0 := Real.exp_le_exp.mpr (by norm_num; nlinarith [mul_nonneg (show 0≤targetSigma α-2 by linarith) ht])
      _=1 := Real.exp_zero
  have hVr : P.u₀*P.Y t 2*Real.exp z≤A := by
    calc
      _ ≤ P.u₀*(R.qHi*Real.exp (-(targetSigma α-1)*t))*(R.rHi*Real.exp t) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hqB P.uPos.le) hrB (Real.exp_pos _).le
          (mul_nonneg P.uPos.le (mul_nonneg R.qHiPos.le (Real.exp_pos _).le))
      _ = A*(Real.exp (-(targetSigma α-1)*t)*Real.exp t) := by unfold A; ring
      _ ≤ A := by simpa using mul_le_mul_of_nonneg_left hExp₁ hA.le
  have hQr : (P.Y t 2)^2*Real.exp z≤B := by
    have hq2 := pow_le_pow_left₀ hq.le hqB 2
    calc
      _ ≤ (R.qHi*Real.exp (-(targetSigma α-1)*t))^2*(R.rHi*Real.exp t) :=
        mul_le_mul hq2 hrB (Real.exp_pos _).le (sq_nonneg _)
      _ = B*(Real.exp (-(targetSigma α-1)*t)^2*Real.exp t) := by unfold B; ring
      _ ≤ B := by simpa using mul_le_mul_of_nonneg_left hExp₂ hB.le
  have hWr := hWb t ht
  rw [hRz] at hWr
  have hV0 : 0≤tailV P z := by unfold tailV tailState; positivity [P.uPos,hq]
  refine ⟨?_,?_,?_⟩
  · have hE : Real.exp (-2*z)=1/(Real.exp z)^2 := by
      rw [show -2*z=-(2*z) by ring,Real.exp_neg,one_div,←Real.exp_nat_mul]
      norm_num
    rw [abs_of_nonneg hV0,hE,mul_one_div]
    apply (le_div_iff₀ (show 0<(Real.exp z)^2 from sq_pos_of_pos (Real.exp_pos _))).2
    have he : tailV P z*(Real.exp z)^2=P.u₀*P.Y t 2*Real.exp z := by
      unfold tailV tailState
      change P.u₀*P.Y t 2/Real.exp z*(Real.exp z)^2=_
      field_simp [(Real.exp_pos z).ne']
    rw [he]
    exact hVr.trans (by dsimp [C]; linarith)
  · rw [Real.exp_neg,←div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos z)).2 (hWr.trans (by dsimp [C]; linarith))
  · rw [abs_of_nonneg (sq_nonneg _),Real.exp_neg,←div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos z)).2 (hQr.trans (by dsimp [C]; linarith))

private theorem vSymbol_log (P : StablePiece) (α : Icc (0:ℝ) 1) (R : TailRates P α)
    {f : Vec3→ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ∃ C≥0,∀ z>tailLogStart P,
      |iteratedDeriv m (fun z=>tailV P z*f (tailState P z)) z| ≤C*Real.exp (-2*z) := by
  obtain ⟨A,hA,hEq⟩ := weightedJets P (w:=tailV P) (b:=fun Y=>qFactor P Y-1) (f:=f)
    ((qFactor_smooth P).sub contDiff_const) hf (fun z hz=>tailV_derivative P hz) m
  obtain ⟨M,hM,hMb⟩ := stateFunction_bound P hA.continuous
  obtain ⟨K,hK,hKb⟩ := tail_weights P α R
  refine ⟨K*M,mul_nonneg hK.le hM,?_⟩
  intro z hz
  rw [hEq z hz,abs_mul]
  calc
    _ ≤ (K*Real.exp (-2*z))*M := mul_le_mul (hKb z hz).1 (hMb z hz) (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem wSymbol_log (P : StablePiece) (α : Icc (0:ℝ) 1) (R : TailRates P α)
    {f g : Vec3→ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    ∃ C≥0,∀ z>tailLogStart P,
      |iteratedDeriv m (fun z=>tailW P z*f (tailState P z)+tailQsq P z*g (tailState P z)) z| ≤C*Real.exp (-z) := by
  obtain ⟨A,B,hA,hB,hEq⟩ := mixedJets P hf hg m
  obtain ⟨M,hM,hMb⟩ := stateFunction_bound P hA.continuous
  obtain ⟨N,hN,hNb⟩ := stateFunction_bound P hB.continuous
  obtain ⟨K,hK,hKb⟩ := tail_weights P α R
  refine ⟨K*(M+N),mul_nonneg hK.le (add_nonneg hM hN),?_⟩
  intro z hz
  rw [hEq z hz]
  calc
    _ ≤ |tailW P z*A (tailState P z)|+|tailQsq P z*B (tailState P z)| := abs_add_le _ _
    _ ≤ (K*Real.exp (-z))*M+(K*Real.exp (-z))*N := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hKb z hz).2.1 (hMb z hz) (abs_nonneg _) (by positivity))
        (mul_le_mul (hKb z hz).2.2 (hNb z hz) (abs_nonneg _) (by positivity))
    _ = _ := by ring


end LogSymbols

namespace CartesianSymbols

open scoped ContDiff BigOperators

private def punctured : Set Vec3 := ({0}ᶜ : Set Vec3)
private theorem punctured_open : IsOpen punctured := isOpen_compl_singleton
private def logNorm (X : Vec3) : ℝ := Real.log ‖X‖

private theorem logNorm_smoothAt {X : Vec3} (hx : X≠0) : ContDiffAt ℝ ∞ logNorm X :=
  (contDiffAt_norm ℝ hx).log (norm_pos_iff.mpr hx).ne'

private theorem scaleSymbol {f : Vec3→ℝ} (hf : ∀ X≠0,ContDiffAt ℝ ∞ f X)
    (m : ℕ)
    (hscale : ∀ a : ℝ,0<a → ∃ c : ℝ, (m≠0∨c=0) ∧ ∀ X≠0,f (a • X)=f X+c) :
    ∃ C : ℝ,0≤C∧∀ X≠0,‖X‖^m*‖iteratedFDeriv ℝ m f X‖≤C := by
  have hC : ContinuousOn (iteratedFDeriv ℝ m f) (Metric.sphere (0:Vec3) 1) := by
    intro X hx
    have hn : ‖X‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hx
    exact ((hf X (norm_ne_zero_iff.mp (by rw [hn]; norm_num))).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨C,hCB⟩ := (isCompact_sphere (0:Vec3) 1).exists_bound_of_continuousOn hC
  let M:=max C 0
  have hM : 0≤M := le_max_right _ _
  refine ⟨M,hM,?_⟩
  intro X hx
  let r := ‖X‖
  have hr : 0<r := norm_pos_iff.mpr hx
  let a:=r⁻¹
  have ha : 0<a := inv_pos.mpr hr
  let L : Vec3≃L[ℝ]Vec3 := (LinearEquiv.smulOfNeZero ℝ Vec3 a ha.ne').toContinuousLinearEquiv
  let Y:=L X
  have hYnorm : ‖Y‖=1 := by
    change ‖a • X‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact inv_mul_cancel₀ hr.ne'
  have hYs : Y∈Metric.sphere (0:Vec3) 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hYnorm
  have hY : Y≠0 := norm_ne_zero_iff.mp (by rw [hYnorm]; norm_num)
  obtain ⟨c,hc,hEq⟩ := hscale a ha
  have hSet : L ⁻¹' punctured=punctured := by
    ext Z
    change L Z≠0 ↔ Z≠0
    constructor
    · intro h hZ
      exact h (hZ ▸ L.map_zero)
    · intro h hL
      apply h
      apply L.injective
      rw [hL,L.map_zero]
  have hd := L.iteratedFDerivWithin_comp_right f punctured_open.uniqueDiffOn (x:=X) hY m
  rw [hSet] at hd
  have hcomp : EqOn (f ∘ (L : Vec3→Vec3)) (fun Z=>f Z+c) punctured := fun Z hZ=>hEq Z hZ
  have hD : iteratedFDerivWithin ℝ m (f ∘ (L : Vec3→Vec3)) punctured X=iteratedFDerivWithin ℝ m f punctured X := by
    rw [iteratedFDerivWithin_congr hcomp hx m]
    rcases hc with hm|rfl
    · change iteratedFDerivWithin ℝ m (f+(fun _=>c)) punctured X=_
      rw [iteratedFDerivWithin_add_apply ((hf X hx).of_le (by simp)).contDiffWithinAt
        contDiffWithinAt_const punctured_open.uniqueDiffOn hx,
        iteratedFDerivWithin_const_of_ne hm,Pi.zero_apply,add_zero]
    · simp
  rw [hD] at hd
  rw [iteratedFDerivWithin_of_isOpen m punctured_open hx,
    iteratedFDerivWithin_of_isOpen m punctured_open hY] at hd
  have hL : ‖(L:Vec3→L[ℝ]Vec3)‖≤a := by
    change ‖a • ContinuousLinearMap.id ℝ Vec3‖≤a
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=Vec3))
  have hB : ‖iteratedFDeriv ℝ m f Y‖≤M := (hCB Y hYs).trans (le_max_left _ _)
  have hnorm : ‖iteratedFDeriv ℝ m f X‖≤M*a^m := by
    rw [hd]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact mul_le_mul hB (pow_le_pow_left₀ (norm_nonneg _) hL m) (by positivity) hM)
  calc
    _ ≤ r^m*(M*a^m) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _=M := by dsimp [a]; rw [inv_pow]; field_simp [pow_ne_zero m hr.ne']

private theorem angularSymbol {f : Vec3→ℝ} (hf : ∀ X≠0,ContDiffAt ℝ ∞ f X)
    (hscale : ∀ a : ℝ,0<a → ∀ X≠0,f (a • X)=f X) (m : ℕ) :
    ∃ C : ℝ,0≤C∧∀ X≠0,‖X‖^m*‖iteratedFDeriv ℝ m f X‖≤C :=
  scaleSymbol hf m (fun a ha=>⟨0,Or.inr rfl,fun X hx=>by rw [hscale a ha X hx,add_zero]⟩)

private theorem logNormSymbol (m : ℕ) (hm : m≠0) :
    ∃ C : ℝ,0≤C∧∀ X≠0,‖X‖^m*‖iteratedFDeriv ℝ m logNorm X‖≤C := by
  apply scaleSymbol (fun X hx=>logNorm_smoothAt hx) m
  intro a ha
  refine ⟨Real.log a,Or.inl hm,?_⟩
  intro X hx
  unfold logNorm
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,Real.log_mul ha.ne' (norm_pos_iff.mpr hx).ne']
  ring

private def shell (a : ℝ) : Set Vec3 := {X : Vec3 | Real.exp a<‖X‖}
private theorem shell_open (a : ℝ) : IsOpen (shell a) := isOpen_lt continuous_const continuous_norm
private theorem shell_ne {a : ℝ} {X : Vec3} (hX : X∈shell a) : X≠0 :=
  norm_pos_iff.mp ((Real.exp_pos a).trans hX)
private theorem shell_log {a : ℝ} {X : Vec3} (hX : X∈shell a) : a<logNorm X := by
  have h := Real.log_lt_log (Real.exp_pos a) hX
  rw [Real.log_exp] at h
  exact h

private theorem radialSymbol {a : ℝ} {k : ℕ} {f : ℝ→ℝ}
    (hf : ∀ z>a,ContDiffAt ℝ ∞ f z)
    (hb : ∀ m : ℕ,∃ C≥0,∀ z>a,|iteratedDeriv m f z| ≤C*Real.exp (-(k:ℝ)*z))
    (m : ℕ) :
    ∃ C≥0,∀ X∈shell a,‖X‖^(m+k)*‖iteratedFDeriv ℝ m (f∘logNorm) X‖≤C := by
  classical
  choose M hM hMb using hb
  have hL : ∀ i : ℕ,∃ N≥0, ∀ X≠0,
      i≠0→‖X‖^i*‖iteratedFDeriv ℝ i logNorm X‖≤N := by
    intro i
    by_cases hi : i=0
    · exact ⟨0,le_rfl,fun X hX hh=>(hh hi).elim⟩
    · obtain ⟨N,hN,hNb⟩ := logNormSymbol i hi
      exact ⟨N,hN,fun X hX _=>hNb X hX⟩
  choose N hN hNb using hL
  let Msum:=∑ i∈Finset.range (m+1),M i
  let Nsum:=1+∑ i∈Finset.range (m+1),N i
  have hMs : 0≤Msum := Finset.sum_nonneg (fun i _=>hM i)
  have hNs : 1≤Nsum := by dsimp [Nsum]; linarith [Finset.sum_nonneg (s:=Finset.range (m+1)) (fun i _=>hN i)]
  let C := (m.factorial:ℝ)*Msum*Nsum^m
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro X hX
  let r:=‖X‖
  have hr : 0<r := (Real.exp_pos a).trans hX
  have hX₀ := shell_ne hX
  have hXz := shell_log hX
  let z:=logNorm X
  have hfOn : ContDiffOn ℝ ∞ f (Ioi a) := fun u hu=>(hf u hu).contDiffWithinAt
  have hlogOn : ContDiffOn ℝ ∞ logNorm (shell a) := fun u hu=>(logNorm_smoothAt (shell_ne hu)).contDiffWithinAt
  have he : Real.exp (-(k:ℝ)*z)=1/r^k := by
    rw [show -(k:ℝ)*z=-((k:ℝ)*z) by ring,Real.exp_neg,Real.exp_nat_mul]
    change (Real.exp (Real.log r)^k)⁻¹=1/r^k
    rw [Real.exp_log hr,one_div]
  have hMB (i : ℕ) (hi : i≤m) :
      ‖iteratedFDerivWithin ℝ i f (Ioi a) z‖≤Msum/r^k := by
    rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi hXz,norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    have H := hMb i z hXz
    rw [he] at H
    have hMi : M i≤Msum := Finset.single_le_sum (fun j _=>hM j) (Finset.mem_range.mpr (by omega))
    exact H.trans (by rw [mul_one_div]; exact div_le_div_of_nonneg_right hMi (by positivity))
  have hNB (i : ℕ) (hi₀ : 1 ≤ i) (hi : i≤m) :
      ‖iteratedFDerivWithin ℝ i logNorm (shell a) X‖≤(Nsum/r)^i := by
    rw [iteratedFDerivWithin_of_isOpen i (shell_open a) hX,div_pow]
    apply (le_div_iff₀ (pow_pos hr _)).2
    have H := hNb i X hX₀ (by omega)
    have hNi : N i≤Nsum := by
      have h := Finset.single_le_sum (fun j _=>hN j) (Finset.mem_range.mpr (show i<m+1 by omega))
      dsimp [Nsum]; linarith
    have hpow : Nsum≤Nsum^i := by simpa using pow_le_pow_right₀ hNs hi₀
    exact (by simpa [mul_comm] using H.trans (hNi.trans hpow))
  have h := norm_iteratedFDerivWithin_comp_le hfOn hlogOn (n:=m) (by simp)
    isOpen_Ioi.uniqueDiffOn (shell_open a).uniqueDiffOn (fun u hu=>shell_log hu) hX hMB hNB
  rw [iteratedFDerivWithin_of_isOpen m (shell_open a) hX] at h
  change r^(m+k)*‖iteratedFDeriv ℝ m (f∘logNorm) X‖≤C
  calc
    _ ≤ r^(m+k)*((m.factorial:ℝ)*(Msum/r^k)*(Nsum/r)^m) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _=C := by unfold C; rw [div_pow,pow_add]; field_simp [pow_ne_zero m hr.ne',pow_ne_zero k hr.ne']

private theorem log_comp_smoothAt {a : ℝ} {f : ℝ→ℝ}
    (hf : ∀ z>a,ContDiffAt ℝ ∞ f z) {X : Vec3} (hX : X∈shell a) :
    ContDiffAt ℝ ∞ (f∘logNorm) X :=
  (hf (logNorm X) (shell_log hX)).comp X (logNorm_smoothAt (shell_ne hX))

private theorem productSymbol {a : ℝ} {k : ℕ} {f g : Vec3→ℝ}
    (hf : ∀ X∈shell a,ContDiffAt ℝ ∞ f X)
    (hg : ∀ X∈shell a,ContDiffAt ℝ ∞ g X)
    (hb : ∀ m,∃ C≥0,∀ X∈shell a,‖X‖^(m+k)*‖iteratedFDeriv ℝ m f X‖≤C)
    (hc : ∀ m,∃ C≥0,∀ X∈shell a,‖X‖^m*‖iteratedFDeriv ℝ m g X‖≤C)
    (m : ℕ) :
    ∃ C≥0,∀ X∈shell a,‖X‖^(m+k)*‖iteratedFDeriv ℝ m (fun X=>f X*g X) X‖≤C := by
  classical
  choose A hA hAb using hb
  choose B hB hBb using hc
  let C:=∑ i∈Finset.range (m+1),(m.choose i:ℝ)*A i*B (m-i)
  have hC : 0≤C := Finset.sum_nonneg (fun i _=>mul_nonneg (mul_nonneg (by positivity) (hA i)) (hB _))
  refine ⟨C,hC,?_⟩
  intro X hX
  let r:=‖X‖
  have hr : 0<r := (Real.exp_pos a).trans hX
  have hd := norm_iteratedFDerivWithin_mul_le
    (fun Y hY=>(hf Y hY).contDiffWithinAt) (fun Y hY=>(hg Y hY).contDiffWithinAt)
    (shell_open a).uniqueDiffOn hX (n:=m) (by simp)
  simp_rw [iteratedFDerivWithin_of_isOpen _ (shell_open a) hX] at hd
  calc
    _ ≤ r^(m+k)*(∑ i∈Finset.range (m+1),(m.choose i:ℝ)*
        ‖iteratedFDeriv ℝ i f X‖*‖iteratedFDeriv ℝ (m-i) g X‖) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = ∑ i∈Finset.range (m+1),r^(m+k)*((m.choose i:ℝ)*
        ‖iteratedFDeriv ℝ i f X‖*‖iteratedFDeriv ℝ (m-i) g X‖) := by rw [Finset.mul_sum]
    _ ≤ C := by
      apply Finset.sum_le_sum
      intro i hi
      have him : i≤m := by have :=Finset.mem_range.mp hi; omega
      have hEq : m+k=(i+k)+(m-i) := by omega
      rw [hEq,pow_add]
      calc
        _=(m.choose i:ℝ)*(r^(i+k)*‖iteratedFDeriv ℝ i f X‖)*
          (r^(m-i)*‖iteratedFDeriv ℝ (m-i) g X‖) := by ring
        _≤_ := mul_le_mul (mul_le_mul_of_nonneg_left (hAb i X hX) (by positivity))
          (hBb (m-i) X hX) (by positivity) (mul_nonneg (by positivity) (hA i))

private theorem angularSymbol_on_shell {a : ℝ} {f : Vec3→ℝ}
    (hf : ∀ X≠0,ContDiffAt ℝ ∞ f X) (hs : ∀ r : ℝ,0<r → ∀ X≠0,f (r • X)=f X) :
    ∀ m,∃ C≥0,∀ X∈shell a,‖X‖^m*‖iteratedFDeriv ℝ m f X‖≤C := by
  intro m
  obtain ⟨C,hC,hB⟩ := angularSymbol hf hs m
  exact ⟨C,hC,fun X hX=>hB X (shell_ne hX)⟩


end CartesianSymbols

namespace AreaCoordinates

open ControlConstruction EntranceReconstruction ProfileGeometry CompleteCollar
open TruthMines.VacuumTrappedSurfaces TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
open RadialJets WarpedTensorAlgebra ConformalCoordinates NativeExteriorPatch
open scoped Manifold ContDiff Matrix InnerProductSpace
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "Bilin" => (Vec3→L[ℝ] Vec3→L[ℝ] ℝ)

private def normalVec (Y : Vec3) : Vec3 := (‖Y‖)⁻¹ • Y
private def normalCLM (Y : Vec3) : Vec3→L[ℝ]ℝ := (‖Y‖)⁻¹ • innerSL ℝ Y

private theorem normalVec_apply (Y : Vec3) (i : Fin 3) :
    normalVec Y i=normal Y i := by
  unfold normalVec normal radius
  simp only [PiLp.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

private theorem norm_derivative {Y : Vec3} (hY : Y≠0) :
    HasFDerivAt (fun Y:Vec3=>‖Y‖) (normalCLM Y) Y := by
  have h0 := norm_pos_iff.mpr hY
  have H := (hasStrictFDerivAt_norm_sq Y).hasFDerivAt.sqrt (pow_ne_zero _ h0.ne')
  have he : (fun Y:Vec3=>Real.sqrt (‖Y‖^2))=(fun Y=>‖Y‖) :=
    funext fun Z=>Real.sqrt_sq (norm_nonneg Z)
  rw [he,Real.sqrt_sq (norm_nonneg Y)] at H
  convert! H using 1
  unfold normalCLM
  ext v
  simp only [_root_.smul_apply,smul_eq_mul]
  field_simp [h0.ne']
  ring

private theorem normalCLM_basis (Y : Vec3) (i : Fin 3) :
    normalCLM Y (basisVec3 i)=normal Y i := by
  unfold normalCLM normal radius
  change ‖Y‖⁻¹*⟪Y,basisVec3 i⟫_ℝ=Y i/‖Y‖
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_trivial,basisVec3_apply]
  fin_cases i <;> simp [div_eq_mul_inv,mul_comm]

private def areaTime (A : MonotoneRadius) (Y : Vec3) : ℝ :=
  A.start+invLogRadius A (Real.log ‖Y‖)

private theorem areaTime_gt_start (A : MonotoneRadius) {Y : Vec3} (hY : Y∈radialTarget A) :
    A.start<areaTime A Y := by
  have h0 : 0<‖Y‖ := (outerRadius_pos A).trans hY
  have hz : logRadius A 0<Real.log ‖Y‖ := by
    unfold logRadius
    rw [add_zero]
    exact Real.log_lt_log (outerRadius_pos A) hY
  have h := (invLogRadius_spec A hz).1
  unfold areaTime
  linarith

private theorem areaTime_radius (A : MonotoneRadius) {Y : Vec3} (hY : Y∈radialTarget A) :
    A.F.radius (areaTime A Y)=‖Y‖ := by
  have hz : logRadius A 0<Real.log ‖Y‖ := by
    unfold logRadius
    rw [add_zero]
    exact Real.log_lt_log (outerRadius_pos A) hY
  have h := (invLogRadius_spec A hz).2
  change Real.log (A.F.radius (areaTime A Y))=Real.log ‖Y‖ at h
  exact Real.log_injOn_pos (A.F.radius_pos _) ((outerRadius_pos A).trans hY) h

private theorem areaTime_tau (A : MonotoneRadius) {Y : Vec3} (hY : Y∈radialTarget A) :
    tau (radialBackward A Y)=areaTime A Y :=
  tau_at_norm (radialBackward_norm A ((outerRadius_pos A).trans hY))

private theorem areaTime_smoothAt (A : MonotoneRadius) {Y : Vec3} (hY : Y∈radialTarget A) :
    ContDiffAt ℝ ∞ (areaTime A) Y := by
  have hz : logRadius A 0<Real.log ‖Y‖ := by
    unfold logRadius; rw [add_zero]; exact Real.log_lt_log (outerRadius_pos A) hY
  unfold areaTime
  have hf : ContDiffAt ℝ ∞ (fun Y:Vec3=>invLogRadius A (Real.log ‖Y‖)) Y := by
    change ContDiffAt ℝ ∞ (invLogRadius A ∘ CartesianSymbols.logNorm) Y
    exact (invLogRadius_smoothAt A hz).comp Y (CartesianSymbols.logNorm_smoothAt (norm_pos_iff.mp ((outerRadius_pos A).trans hY)))
  exact contDiffAt_const.add hf

private theorem areaTime_derivative (A : MonotoneRadius) {Y : Vec3} (hY : Y∈radialTarget A) :
    HasFDerivAt (areaTime A) ((1/(A.F.p (areaTime A Y)*‖Y‖)) • normalCLM Y) Y := by
  have hy : 0<‖Y‖ := (outerRadius_pos A).trans hY
  have hz : logRadius A 0<Real.log ‖Y‖ := by
    unfold logRadius; rw [add_zero]; exact Real.log_lt_log (outerRadius_pos A) hY
  have h := (invLogRadius_derivative A hz).comp_hasFDerivAt Y ((norm_derivative (norm_pos_iff.mp hy)).log hy.ne')
  have H := h.const_add A.start
  convert H using 1
  · rfl
  · rw [smul_smul]
    congr 1
    unfold areaTime
    ring

private def rawRadius (A : MonotoneRadius) (Y : Vec3) : ℝ := 6*Real.exp (-areaTime A Y)

private theorem rawRadius_pos (A : MonotoneRadius) (Y : Vec3) : 0<rawRadius A Y := by
  unfold rawRadius; positivity

private theorem radialBackward_eq (A : MonotoneRadius) (Y : Vec3) :
    radialBackward A Y=(rawRadius A Y/‖Y‖) • Y := rfl

private theorem rawRadius_derivative (A : MonotoneRadius) {Y : Vec3} (hY : Y∈radialTarget A) :
    HasFDerivAt (rawRadius A) ((-rawRadius A Y/(A.F.p (areaTime A Y)*‖Y‖)) • normalCLM Y) Y := by
  have H := ((areaTime_derivative A hY).neg.exp).const_mul 6
  convert! H using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.smul_apply,neg_apply,smul_eq_mul,rawRadius,Pi.neg_apply]
  ring

private theorem radialBackward_derivative_apply (A : MonotoneRadius) {Y : Vec3}
    (hY : Y∈radialTarget A) (v : Vec3) :
    fderiv ℝ (radialBackward A) Y v=
      (rawRadius A Y/‖Y‖) • (v-((1+1/A.F.p (areaTime A Y))*normalCLM Y v) • normalVec Y) := by
  let r:=‖Y‖
  let s:=rawRadius A Y
  let p:=A.F.p (areaTime A Y)
  have hr : 0<r := (outerRadius_pos A).trans hY
  have hp : 0<p := by
    have H := A.positive (areaTime A Y) (areaTime_gt_start A hY).le
    dsimp [p]; linarith
  have hInv : HasFDerivAt (fun X:Vec3=>‖X‖⁻¹)
      (-(r^2)⁻¹ • normalCLM Y) Y :=
    (hasDerivAt_inv hr.ne').comp_hasFDerivAt Y (norm_derivative (norm_pos_iff.mp hr))
  have H := ((rawRadius_derivative A hY).mul hInv).smul (hasFDerivAt_id Y)
  have Hfun : (fun X:Vec3=>(rawRadius A X*‖X‖⁻¹) • X)=radialBackward A := by
    funext X
    rw [radialBackward_eq,div_eq_mul_inv]
  change HasFDerivAt (fun X:Vec3=>(rawRadius A X*‖X‖⁻¹) • X) _ Y at H
  rw [Hfun] at H
  rw [H.fderiv]
  simp only [add_apply,_root_.smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,Pi.mul_apply,id_eq]
  change (s*r⁻¹) • v+(s*(-(r^2)⁻¹*normalCLM Y v)+r⁻¹*((-s/(p*r))*normalCLM Y v)) • Y =
    (s/r) • (v-((1+1/p)*normalCLM Y v) • (r⁻¹ • Y))
  rw [smul_sub,smul_smul,smul_smul,sub_eq_add_neg,←neg_smul,div_eq_mul_inv s]
  congr 1
  field_simp [hp.ne',hr.ne']
  ring

private theorem raw_normal_eq (A : MonotoneRadius) {Y : Vec3} (hY : Y∈radialTarget A) (i : Fin 3) :
    normal (radialBackward A Y) i=normal Y i := by
  have hr : 0<‖Y‖ := (outerRadius_pos A).trans hY
  unfold normal radius
  rw [show ‖radialBackward A Y‖=rawRadius A Y from radialBackward_norm A hr,radialBackward_eq]
  simp only [PiLp.smul_apply,smul_eq_mul]
  field_simp [(rawRadius_pos A Y).ne',hr.ne']

private theorem raw_polar_eq (A : MonotoneRadius) {Y : Vec3} (hY : Y∈radialTarget A) :
    polar (radialBackward A Y)=polar Y := raw_normal_eq A hY 2

private theorem raw_angular_eq (A : MonotoneRadius) {Y : Vec3} (hY : Y∈radialTarget A) (i : Fin 3) :
    angular (radialBackward A Y) i=angular Y i := by
  unfold angular
  rw [raw_polar_eq A hY,raw_normal_eq A hY]

private theorem chart_bilin_transform {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S]
    [IsManifold I₃ ∞ S]
    (e c : OpenPartialHomeomorph S Vec3)
    (he : e∈IsManifold.maximalAtlas I₃ ∞ S) (hc : c∈IsManifold.maximalAtlas I₃ ∞ S)
    (B : Vec3→Bilin)
    (old : ∀ s:S,TangentSpace I₃ s→L[ℝ] TangentSpace I₃ s→L[ℝ] ℝ)
    (A : MonotoneRadius)
    (_hT : e.target=radialTarget A)
    (hS : ∀ Y∈e.target,e.symm Y∈c.source)
    (hEq : ∀ Y∈e.target,c (e.symm Y)=radialBackward A Y)
    {Y : Vec3} (hY : Y∈e.target) :
    chartBilin3 e (patchForm c B old) Y =
      (B (radialBackward A Y)).bilinearComp (fderiv ℝ (radialBackward A) Y)
        (fderiv ℝ (radialBackward A) Y) := by
  let s:=e.symm Y
  have hs := hS Y hY
  have hN : (c∘e.symm : Vec3→Vec3)=ᶠ[𝓝 Y]radialBackward A :=
    eventually_of_mem (e.open_target.mem_nhds hY) hEq
  have hd : @Eq (Vec3→L[ℝ]Vec3) (mfderiv I₃ I₃ (c∘e.symm) Y) (fderiv ℝ (radialBackward A) Y) := by
    have H := hN.mfderiv_eq (I:=I₃) (I':=I₃)
    exact H.trans (mfderiv_eq_fderiv (f:=radialBackward A) (x:=Y))
  have hComp : @Eq (Vec3→L[ℝ]Vec3) (mfderiv I₃ I₃ (c∘e.symm) Y)
      ((mfderiv I₃ I₃ c s).comp (mfderiv I₃ I₃ e.symm Y)) :=
    mfderiv_comp Y ((contMDiffAt_of_mem_maximalAtlas hc hs).mdifferentiableAt (by simp))
      ((contMDiffAt_symm_of_mem_maximalAtlas he hY).mdifferentiableAt (by simp))
  have hPair : (patchForm c B old s)=(chartPull c B s) := by
    unfold patchForm
    exact dite_eq_left hs
  unfold chartBilin3
  change (patchForm c B old s).bilinearComp (mfderiv I₃ I₃ e.symm Y) (mfderiv I₃ I₃ e.symm Y)=_
  calc
    _=(chartPull c B s).bilinearComp (mfderiv I₃ I₃ e.symm Y) (mfderiv I₃ I₃ e.symm Y) :=
      congrArg (fun L : TangentSpace I₃ s→L[ℝ] TangentSpace I₃ s→L[ℝ]ℝ=>
        L.bilinearComp (mfderiv I₃ I₃ e.symm Y) (mfderiv I₃ I₃ e.symm Y)) hPair
    _=_ := by
      ext v w
      unfold chartPull
      simp only [ContinuousLinearMap.bilinearComp_apply]
      have hv : (mfderiv I₃ I₃ c s) ((mfderiv I₃ I₃ e.symm Y) v)=fderiv ℝ (radialBackward A) Y v :=
        DFunLike.congr_fun (hComp.symm.trans hd) v
      have hw : (mfderiv I₃ I₃ c s) ((mfderiv I₃ I₃ e.symm Y) w)=fderiv ℝ (radialBackward A) Y w :=
        DFunLike.congr_fun (hComp.symm.trans hd) w
      exact congrArg₂ (fun a b : Vec3=>B (c s) a b) hv hw |>.trans
        (congrArg (fun X=>B X (fderiv ℝ (radialBackward A) Y v) (fderiv ℝ (radialBackward A) Y w)) (hEq Y hY))

private theorem base_bilin_area (B : PuncturedBridgePackage3) (P : StablePiece)
    {Y : Vec3} (hY : Y∈radialTarget P.monotoneRadius) :
    let e:=commonEndChart B P.monotoneRadius
    let F:=(completeControl P).toProfile
    let A:=P.monotoneRadius
    chartBilin3 e (baseData B P).metric.form Y =
      (gBilin F (radialBackward A Y)).bilinearComp (fderiv ℝ (radialBackward A) Y)
        (fderiv ℝ (radialBackward A) Y) ∧
    chartBilin3 e (baseData B P).second Y =
      (kBilin F (radialBackward A Y)).bilinearComp (fderiv ℝ (radialBackward A) Y)
        (fderiv ℝ (radialBackward A) Y) := by
  let A:=P.monotoneRadius
  let e:=commonEndChart B A
  have he := commonEndChart_atlas B (A:=A) P.startPos
  have hT := commonEndChart_target B (A:=A) P.startPos
  have hS (Z : Vec3) (hZ : Z∈e.target) : e.symm Z∈B.c_punc.source := by
    have hR : Z∈radialTarget A := hT ▸ hZ
    change B.c_punc.symm (radialBackward A Z)∈B.c_punc.source
    exact B.c_punc.map_target (rawSource_in_chart B P.startPos (radialBackward_mem A hR))
  have hEq (Z : Vec3) (hZ : Z∈e.target) : B.c_punc (e.symm Z)=radialBackward A Z := by
    have hR : Z∈radialTarget A := hT ▸ hZ
    change B.c_punc (B.c_punc.symm (radialBackward A Z))=_
    exact B.c_punc.right_inv (rawSource_in_chart B P.startPos (radialBackward_mem A hR))
  exact ⟨chart_bilin_transform e B.c_punc he B.hc_punc_atlas _ _ A hT hS hEq (hT.symm ▸ hY),
    chart_bilin_transform e B.c_punc he B.hc_punc_atlas _ _ A hT hS hEq (hT.symm ▸ hY)⟩

private theorem family_bilin_area (B : PuncturedBridgePackage3) {P Q : StablePiece} {L : ℝ}
    (hL : P.start+1<L) (he : ∀ t≤L,P.F.EqAt Q.F t)
    (hq : ∀ t≥P.start,(1/2:ℝ)<Q.F.p t)
    {Y : Vec3} (hY : Y∈radialTarget P.monotoneRadius) :
    let e:=commonEndChart B P.monotoneRadius
    let F:=(completeControl Q).toProfile
    let A:MonotoneRadius:=⟨Q.F,P.start,hq⟩
    let D:=(familyPatch B P Q hL he hq).data
    chartBilin3 e D.metric.form Y =
      (gBilin F (radialBackward A Y)).bilinearComp (fderiv ℝ (radialBackward A) Y)
        (fderiv ℝ (radialBackward A) Y) ∧
    chartBilin3 e D.second Y =
      (kBilin F (radialBackward A Y)).bilinearComp (fderiv ℝ (radialBackward A) Y)
        (fderiv ℝ (radialBackward A) Y) := by
  let A : MonotoneRadius := ⟨Q.F,P.start,hq⟩
  let e:=commonEndChart B P.monotoneRadius
  let c:=variantChart B P Q hq
  have hE := commonEndChart_atlas B (A:=P.monotoneRadius) P.startPos
  have hC := variantChart_atlas B he (by linarith) hq
  have hT : e.target=radialTarget A := (commonEndChart_target B P.startPos).trans
    (equal_radialTargets he (by linarith) hq)
  have hS (Z : Vec3) (hZ : Z∈e.target) : e.symm Z∈c.source := by
    rw [variantChart_source B he (by linarith) hq]
    exact e.map_target hZ
  have hEq (Z : Vec3) (hZ : Z∈e.target) : c (e.symm Z)=radialBackward A Z := by
    change radialBackward A (e (e.symm Z))=_
    rw [e.right_inv hZ]
  have hY' : Y∈e.target := (commonEndChart_target B (A:=P.monotoneRadius) P.startPos).symm ▸ hY
  exact ⟨chart_bilin_transform e c hE hC _ _ A hT hS hEq hY',
    chart_bilin_transform e c hE hC _ _ A hT hS hEq hY'⟩


private def Dentry (n : Fin 3→ℝ) (c : ℝ) (i j : Fin 3) :=
  delta j i-c*n i*n j

private theorem Dentry_dot {n : Fin 3→ℝ} (hn : ∑ i:Fin 3,(n i)^2=1) (c : ℝ) (i j : Fin 3) :
    (∑ k:Fin 3,Dentry n c i k*Dentry n c j k)=delta i j+(c^2-2*c)*n i*n j := by
  have he : (∑ k:Fin 3,Dentry n c i k*Dentry n c j k)=
      delta i j+(c^2*(∑ k:Fin 3,(n k)^2)-2*c)*n i*n j := by
    fin_cases i <;> fin_cases j <;> simp [Dentry,delta,Fin.sum_univ_three] <;> ring
  rw [he,hn]
  ring

private theorem Dentry_n {n : Fin 3→ℝ} (hn : ∑ i:Fin 3,(n i)^2=1) (c : ℝ) (i : Fin 3) :
    (∑ k:Fin 3,n k*Dentry n c i k)=(1-c)*n i := by
  have he : (∑ k:Fin 3,n k*Dentry n c i k)=n i-c*n i*(∑ k:Fin 3,(n k)^2) := by
    fin_cases i <;> simp [Dentry,delta,Fin.sum_univ_three] <;> ring
  rw [he,hn]
  ring

private theorem Dentry_b {n b : Fin 3→ℝ} (hnb : ∑ i:Fin 3,n i*b i=0) (c : ℝ) (i : Fin 3) :
    (∑ k:Fin 3,b k*Dentry n c i k)=b i := by
  have he : (∑ k:Fin 3,b k*Dentry n c i k)=b i-c*n i*(∑ k:Fin 3,n k*b k) := by
    fin_cases i <;> simp [Dentry,delta,Fin.sum_univ_three] <;> ring
  rw [he,hnb]
  ring

private theorem Dentry_H {n b : Fin 3→ℝ} (hn : ∑ i:Fin 3,(n i)^2=1)
    (hnb : ∑ i:Fin 3,n i*b i=0) {p : ℝ} (hp : p≠0) (θ k h V S : ℝ) (i j : Fin 3) :
    let c:=1+1/p
    (∑ a:Fin 3,∑ b':Fin 3,Hmat n b θ k h V S a b' * Dentry n c i a * Dentry n c j b')=
      h*delta i j+(k/p^2-h)*n i*n j-V/p*θ*(n i*b j+b i*n j)-S*b i*b j := by
  let c:=1+1/p
  dsimp only
  change (∑ a:Fin 3,∑ b':Fin 3,Hmat n b θ k h V S a b' * Dentry n c i a*Dentry n c j b')=_
  let Ui:=(∑ a:Fin 3,n a*Dentry n c i a)
  let Uj:=(∑ a:Fin 3,n a*Dentry n c j a)
  let Bi:=(∑ a:Fin 3,b a*Dentry n c i a)
  let Bj:=(∑ a:Fin 3,b a*Dentry n c j a)
  have he : (∑ a:Fin 3,∑ b':Fin 3,Hmat n b θ k h V S a b' * Dentry n c i a*Dentry n c j b')=
      h*(∑ a:Fin 3,Dentry n c i a*Dentry n c j a)+(k-h)*Ui*Uj+V*θ*(Ui*Bj+Bi*Uj)-S*Bi*Bj := by
    simp [Hmat,Ui,Uj,Bi,Bj,Fin.sum_univ_three,delta]
    ring
  rw [he,Dentry_dot hn]
  have hi : Ui=(1-c)*n i := Dentry_n hn c i
  have hj : Uj=(1-c)*n j := Dentry_n hn c j
  have hBi : Bi=b i := Dentry_b hnb c i
  have hBj : Bj=b j := Dentry_b hnb c j
  rw [hi,hj,hBi,hBj]
  unfold c
  field_simp [hp]
  ring

private def dVector (Y : Vec3) (p : ℝ) (i : Fin 3) : Vec3 :=
  basisVec3 i-((1+1/p)*normal Y i) • normalVec Y

private theorem dVector_apply (Y : Vec3) (p : ℝ) (i j : Fin 3) :
    dVector Y p i j=Dentry (normal Y) (1+1/p) i j := by
  unfold dVector Dentry
  simp [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,basisVec3_apply,delta,normalVec_apply]

private theorem backward_basis (A : MonotoneRadius) {Y : Vec3} (hY : Y∈radialTarget A) (i : Fin 3) :
    fderiv ℝ (radialBackward A) Y (basisVec3 i)=
      (rawRadius A Y/‖Y‖) • dVector Y (A.F.p (areaTime A Y)) i := by
  rw [radialBackward_derivative_apply A hY,normalCLM_basis]
  rfl

private theorem profileAreaValues (P : StablePiece) {A : MonotoneRadius} (hF : A.F=P.F)
    (hA : 0<A.start) {Y : Vec3} (hY : Y∈radialTarget A) :
    let F:=(completeControl P).toProfile
    F.r (tau (radialBackward A Y))=‖Y‖ ∧
      F.p (tau (radialBackward A Y))=A.F.p (areaTime A Y) := by
  have ht : 0≤areaTime A Y := (hA.trans (areaTime_gt_start A hY)).le
  rw [areaTime_tau A hY]
  change (completeControl P).radius (areaTime A Y)=‖Y‖ ∧
    (completeControl P).p (areaTime A Y)=A.F.p (areaTime A Y)
  exact ⟨(completeControl_radius P ht).trans (by rw [←hF]; exact areaTime_radius A hY),
    (completeControl_agrees P ht).1.trans (by rw [hF])⟩

private theorem gArea_component (P : StablePiece) {A : MonotoneRadius} (hF : A.F=P.F)
    (hA : 0<A.start) {Y : Vec3} (hY : Y∈radialTarget A) (i j : Fin 3) :
    let F:=(completeControl P).toProfile
    let p:=A.F.p (areaTime A Y)
    ((gBilin F (radialBackward A Y)).bilinearComp (fderiv ℝ (radialBackward A) Y)
      (fderiv ℝ (radialBackward A) Y)) (basisVec3 i) (basisVec3 j)=
      delta i j+(1/p^2-1)*normal Y i*normal Y j := by
  let F:=(completeControl P).toProfile
  let p:=A.F.p (areaTime A Y)
  let r:=‖Y‖
  let s:=rawRadius A Y
  have hr : 0<r := (outerRadius_pos A).trans hY
  have hs : 0<s := rawRadius_pos A Y
  have hp : 0<p := by dsimp [p]; linarith [A.positive _ (areaTime_gt_start A hY).le]
  have hLam : lfun F (radialBackward A Y)=r/s := by
    unfold lfun radius
    rw [(profileAreaValues P hF hA hY).1,radialBackward_norm A hr]
    rfl
  have hn := normal_unit (norm_pos_iff.mp hr)
  simp only [ContinuousLinearMap.bilinearComp_apply,backward_basis A hY]
  change gBilin F (radialBackward A Y) ((s/r) • dVector Y p i) ((s/r) • dVector Y p j)=_
  simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  unfold gBilin euclidBilin3
  change (s/r)*((s/r)*((lfun F (radialBackward A Y))^2*
    ⟪dVector Y p i,dVector Y p j⟫_ℝ))=_
  rw [hLam,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_trivial,dVector_apply]
  rw [Dentry_dot hn]
  have hδ : delta j i=delta i j := by simp [delta,eq_comm]
  rw [hδ]
  change (s/r)*((s/r)*((r/s)^2*(delta i j+((1+1/p)^2-2*(1+1/p))*normal Y j*normal Y i)))=
    delta i j+(1/p^2-1)*normal Y i*normal Y j
  field_simp [hp.ne',hr.ne',hs.ne']
  ring

private theorem kArea_component (P : StablePiece) {A : MonotoneRadius} (hF : A.F=P.F)
    (hA : 0<A.start) {Y : Vec3} (hY : Y∈radialTarget A) (i j : Fin 3) :
    let F:=(completeControl P).toProfile
    let p:=A.F.p (areaTime A Y)
    let t:=areaTime A Y
    let θ:=polar Y
    let k:=A0 F t+A2 F t*θ^2
    let h:=E0 F t+E2 F t*θ^2
    ((kBilin F (radialBackward A Y)).bilinearComp (fderiv ℝ (radialBackward A) Y)
      (fderiv ℝ (radialBackward A) Y)) (basisVec3 i) (basisVec3 j)=
      h*delta i j+(k/p^2-h)*normal Y i*normal Y j-
        V F t/p*θ*(normal Y i*angular Y j+angular Y i*normal Y j)-
        S2 F t*angular Y i*angular Y j := by
  let F:=(completeControl P).toProfile
  let p:=A.F.p (areaTime A Y)
  let t:=areaTime A Y
  let r:=‖Y‖
  let s:=rawRadius A Y
  let θ:=polar Y
  let k:=A0 F t+A2 F t*θ^2
  let h:=E0 F t+E2 F t*θ^2
  have hr : 0<r := (outerRadius_pos A).trans hY
  have hs : 0<s := rawRadius_pos A Y
  have hp : 0<p := by dsimp [p]; linarith [A.positive _ (areaTime_gt_start A hY).le]
  have hLam : lfun F (radialBackward A Y)=r/s := by
    unfold lfun radius
    rw [(profileAreaValues P hF hA hY).1,radialBackward_norm A hr]
    rfl
  have hn := normal_unit (norm_pos_iff.mp hr)
  have hnb := angular_orthogonal (norm_pos_iff.mp hr)
  have hH : Hfield F (radialBackward A Y)=Hmat (normal Y) (angular Y) θ k h (V F t) (S2 F t) := by
    unfold Hfield K0 H0 t θ k h
    rw [areaTime_tau A hY,raw_polar_eq A hY]
    have hN : normal (radialBackward A Y)=normal Y := funext (raw_normal_eq A hY)
    have hB : angular (radialBackward A Y)=angular Y := funext (raw_angular_eq A hY)
    rw [hN,hB]
  simp only [ContinuousLinearMap.bilinearComp_apply,backward_basis A hY]
  change kBilin F (radialBackward A Y) ((s/r) • dVector Y p i) ((s/r) • dVector Y p j)=_
  simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  unfold kBilin
  rw [matrixBilin_apply]
  simp only [Profile.kCoord,ConformalCoordinates.second,Matrix.smul_apply,smul_eq_mul,hLam,hH,dVector_apply]
  have hsum : (∑ a:Fin 3,∑ b:Fin 3,(r/s)^2*Hmat (normal Y) (angular Y) θ k h (V F t) (S2 F t) a b *
      Dentry (normal Y) (1+1/p) i a*Dentry (normal Y) (1+1/p) j b)=
      (r/s)^2*(∑ a:Fin 3,∑ b:Fin 3,Hmat (normal Y) (angular Y) θ k h (V F t) (S2 F t) a b *
      Dentry (normal Y) (1+1/p) i a*Dentry (normal Y) (1+1/p) j b) := by
    simp [Fin.sum_univ_three]
    ring
  rw [hsum]
  have he := Dentry_H hn hnb hp.ne' θ k h (V F t) (S2 F t) i j
  rw [he]
  let H := h*delta i j+(k/p^2-h)*normal Y i*normal Y j-
        V F t/p*θ*(normal Y i*angular Y j+angular Y i*normal Y j)-S2 F t*angular Y i*angular Y j
  change (s/r)*((s/r)*((r/s)^2*H))=H
  field_simp [hr.ne',hs.ne']

private def areaMetric (_P : StablePiece) (A : MonotoneRadius) (Y : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j=>delta i j+(1/(A.F.p (areaTime A Y))^2-1)*normal Y i*normal Y j

private def areaSecond (P : StablePiece) (A : MonotoneRadius) (Y : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let F:=(completeControl P).toProfile
  let t:=areaTime A Y
  let θ:=polar Y
  let p:=A.F.p t
  let k:=A0 F t+A2 F t*θ^2
  let h:=E0 F t+E2 F t*θ^2
  fun i j=>h*delta i j+(k/p^2-h)*normal Y i*normal Y j-
    V F t/p*θ*(normal Y i*angular Y j+angular Y i*normal Y j)-
    S2 F t*angular Y i*angular Y j

private theorem bilin_eq_of_basis {g k : Bilin} (h : ∀ i j:Fin 3,g (basisVec3 i) (basisVec3 j)=k (basisVec3 i) (basisVec3 j)) :
    g=k := by
  let b:=EuclideanSpace.basisFun (Fin 3) ℝ
  ext v w
  nth_rw 1 [←b.sum_repr v,←b.sum_repr w]
  nth_rw 2 [←b.sum_repr v,←b.sum_repr w]
  simp only [map_sum,sum_apply,map_smul,_root_.smul_apply,smul_eq_mul]
  simp_rw [show ∀ i,b i=basisVec3 i from EuclideanSpace.basisFun_apply (Fin 3) ℝ,h]

private theorem gArea_eq (P : StablePiece) {A : MonotoneRadius} (hF : A.F=P.F)
    (hA : 0<A.start) {Y : Vec3} (hY : Y∈radialTarget A) :
    let F:=(completeControl P).toProfile
    (gBilin F (radialBackward A Y)).bilinearComp (fderiv ℝ (radialBackward A) Y)
      (fderiv ℝ (radialBackward A) Y)=matrixBilin (areaMetric P A Y) := by
  apply bilin_eq_of_basis
  intro i j
  rw [matrixBilin_basis]
  exact gArea_component P hF hA hY i j

private theorem kArea_eq (P : StablePiece) {A : MonotoneRadius} (hF : A.F=P.F)
    (hA : 0<A.start) {Y : Vec3} (hY : Y∈radialTarget A) :
    let F:=(completeControl P).toProfile
    (kBilin F (radialBackward A Y)).bilinearComp (fderiv ℝ (radialBackward A) Y)
      (fderiv ℝ (radialBackward A) Y)=matrixBilin (areaSecond P A Y) := by
  apply bilin_eq_of_basis
  intro i j
  rw [matrixBilin_basis]
  exact kArea_component P hF hA hY i j



private theorem native_chart_values {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S]
    [IsManifold I₃ ∞ S] {D : VacuumInitialData Vec3 S}
    (P : LocalPatch D) {X : Vec3} (hX : X∈P.c.target) :
    chartBilin3 P.c P.data.metric.form X=P.g X ∧
      chartBilin3 P.c P.data.second X=P.K X := by
  have h (B : Vec3→Bilin) (old : ∀ s:S,TangentSpace I₃ s→L[ℝ] TangentSpace I₃ s→L[ℝ]ℝ) :
      chartBilin3 P.c (patchForm P.c B old) X=B X := by
    let s:=P.c.symm X
    have hp : patchForm P.c B old s=chartPull P.c B s := by unfold patchForm; exact dite_eq_left (P.c.map_target hX)
    calc
      _=chartBilin3 P.c (chartPull P.c B) X :=
        congrArg (fun L : TangentSpace I₃ s→L[ℝ] TangentSpace I₃ s→L[ℝ]ℝ=>
          L.bilinearComp (mfderiv I₃ I₃ P.c.symm X) (mfderiv I₃ I₃ P.c.symm X)) hp
      _=B X := chartPull_bilin_eq P.cAtlas B hX
  exact ⟨h P.g D.metric.form,h P.K D.second⟩

private theorem native_scalar_from_profile {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S]
    [IsManifold I₃ ∞ S] (D : VacuumInitialData Vec3 S)
    (c : OpenPartialHomeomorph S Vec3) (hc : c∈IsManifold.maximalAtlas I₃ ∞ S)
    (F : Profile) {X : Vec3} (hX : X∈c.target) (hX0 : X≠0)
    (hg : chartBilin3 c D.metric.form X=gBilin F X)
    (hk : chartBilin3 c D.second X=kBilin F X) :
    let s:=c.symm X
    ∃ b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I₃ s))) ℝ (TangentSpace I₃ s),
      (∀ i j,D.metric.form s (b i) (b j)=if i=j then 1 else 0) ∧
      (∑ i,∑ j,(D.second s (b i) (b j))^2)-(D.metric.meanCurvature D.second s)^2=
        -2*(F.v (tau X))^2*(F.P (tau X))*
          (F.P (tau X)*((F.T (tau X))^2-(F.rho (tau X))^2)-(F.T (tau X))^2) := by
  let s:=c.symm X
  let lam0:=lfun F X
  have hl : 0<lam0 := lfun_pos F hX0
  obtain ⟨b₀,hb₀,_⟩ := AtlasChart.tangentBasis_of_chart InitialDataChart.basis3 c hc (c.map_target hX)
  have hb₀' (i : Fin 3) : b₀ i=mfderiv I₃ I₃ c.symm X (basisVec3 i) := by
    have hb : InitialDataChart.basis3 i=basisVec3 i := EuclideanSpace.basisFun_apply (Fin 3) ℝ i
    rw [hb₀ i,hb,AtlasChart.field_eq_inverse_derivative c hc hX]
  let b₁ := b₀.map (LinearEquiv.smulOfNeZero ℝ (TangentSpace I₃ s) lam0⁻¹ (inv_ne_zero hl.ne'))
  have hb₁ (i : Fin 3) : b₁ i=lam0⁻¹ • b₀ i := rfl
  have hg₀ (i j : Fin 3) : D.metric.form s (b₀ i) (b₀ j)=lam0^2*delta i j := by
    rw [hb₀',hb₀']
    change chartBilin3 c D.metric.form X (basisVec3 i) (basisVec3 j)=_
    rw [hg,gBilin_basis]
    change ConformalCoordinates.metric (lfun F) X i j=lam0^2*delta i j
    exact ConformalCoordinates.metric_apply _ _ _ _
  have hk₀ (i j : Fin 3) : D.second s (b₀ i) (b₀ j)=lam0^2*Hfield F X i j := by
    rw [hb₀',hb₀']
    change chartBilin3 c D.second X (basisVec3 i) (basisVec3 j)=_
    rw [hk,kBilin_basis]
    rfl
  have hG (i j : Fin 3) : D.metric.form s (b₁ i) (b₁ j)=if i=j then 1 else 0 := by
    rw [hb₁,hb₁]
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,hg₀]
    unfold delta
    split <;> field_simp [hl.ne']
  have hK (i j : Fin 3) : D.second s (b₁ i) (b₁ j)=Hfield F X i j := by
    rw [hb₁,hb₁]
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,hk₀]
    field_simp [hl.ne']
  have hn := normal_unit hX0
  have hb := angular_norm_sq hX0
  have hnb := angular_orthogonal hX0
  have hTrace := D.metric.meanCurvature_eq_sum D.second s b₁ hG
  have hAlg :
      (∑ i:Fin 3,∑ j:Fin 3,(D.second s (b₁ i) (b₁ j))^2)-
        (D.metric.meanCurvature D.second s)^2=
        -2*(F.v (tau X))^2*(F.P (tau X))*
          (F.P (tau X)*((F.T (tau X))^2-(F.rho (tau X))^2)-(F.T (tau X))^2) := by
    simp_rw [hTrace,hK,Hfield]
    rw [Hmat_norm_sq hn hnb hb,Hmat_trace hn hnb hb]
    exact hamiltonian_algebra (F.v (tau X)) (F.P (tau X)) (F.T (tau X)) (F.rho (tau X)) (polar X)
  have hDim : Module.finrank ℝ (TangentSpace I₃ s)=3 := by
    simpa using (Module.finrank_eq_card_basis b₁)
  change ∃ b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I₃ s))) ℝ (TangentSpace I₃ s),
    (∀ i j,D.metric.form s (b i) (b j)=if i=j then 1 else 0)∧
    (∑ i,∑ j,(D.second s (b i) (b j))^2)-(D.metric.meanCurvature D.second s)^2=_
  rw [hDim]
  exact ⟨b₁,hG,hAlg⟩

private theorem areaTime_tail (P : StablePiece) {A : MonotoneRadius} (hF : A.F=P.F)
    (hA : A.start≤P.start) {Y : Vec3} (hY : Y∈CartesianSymbols.shell (LogSymbols.tailLogStart P)) :
    areaTime A Y=P.start+LogSymbols.tailTime P (Real.log ‖Y‖) := by
  let z:=Real.log ‖Y‖
  let t:=LogSymbols.tailTime P z
  have hz : LogSymbols.tailLogStart P<z := CartesianSymbols.shell_log hY
  have ht := LogSymbols.tailTime_pos P hz
  have hT : 0<P.start+t-A.start := by linarith
  have he : logRadius A (P.start+t-A.start)=z := by
    unfold logRadius
    rw [show A.start+(P.start+t-A.start)=P.start+t by ring,hF,LogSymbols.tailRadius_eq P hz,Real.log_exp]
  unfold areaTime
  change A.start+invLogRadius A z=P.start+t
  rw [←he,invLogRadius_left A hT]
  ring

private theorem tailShell_in_area (P : StablePiece) {A : MonotoneRadius} (hF : A.F=P.F)
    (hA : A.start≤P.start) {Y : Vec3} (hY : Y∈CartesianSymbols.shell (LogSymbols.tailLogStart P)) :
    Y∈radialTarget A := by
  have H := (logRadius_strictMono A).monotoneOn (show (0:ℝ)∈Ici 0 from le_rfl)
    (show P.start-A.start∈Ici 0 from sub_nonneg.mpr hA) (sub_nonneg.mpr hA)
  unfold logRadius at H
  rw [add_zero,show A.start+(P.start-A.start)=P.start by ring,hF] at H
  have h0 := A.F.radius_pos A.start
  have h1 := P.F.radius_pos P.start
  have hR : outerRadius A≤P.F.radius P.start := by
    unfold outerRadius
    rw [hF]
    exact (Real.log_le_log_iff (P.F.radius_pos _) h1).mp H
  change outerRadius A<‖Y‖
  have hY' : P.F.radius P.start<‖Y‖ := by
    change Real.exp (Real.log (P.F.radius (P.start+0)))<‖Y‖ at hY
    rwa [add_zero,Real.exp_log h1] at hY
  exact hR.trans_lt hY'

private theorem tailAreaValues (P : StablePiece) {A : MonotoneRadius} (hF : A.F=P.F)
    (hA : 0<A.start) (hA' : A.start≤P.start) {Y : Vec3}
    (hY : Y∈CartesianSymbols.shell (LogSymbols.tailLogStart P)) :
    let F:=(completeControl P).toProfile
    let z:=Real.log ‖Y‖
    let t:=areaTime A Y
    F.v t=LogSymbols.tailV P z ∧ F.P t=1/P.u₀ ∧ F.T t= -LogSymbols.tailState P z 1 ∧
      F.rho t=Real.sqrt (StableSweep.regRad P.u₀ 0 (LogSymbols.tailState P z 0) (LogSymbols.tailState P z 1)) ∧
      A.F.p t=StableSweep.regP (LogSymbols.tailState P z 0) := by
  let z:=Real.log ‖Y‖
  let t:=LogSymbols.tailTime P z
  let F:=completeControl P
  have hz : LogSymbols.tailLogStart P<z := CartesianSymbols.shell_log hY
  have ht : 0≤t := (LogSymbols.tailTime_pos P hz).le
  have ht' : 0≤P.start+t := by linarith [P.startPos]
  obtain ⟨hp,hx,hu,hQ,hρ⟩ := P.tail t ht
  obtain ⟨hp',hx',hu',hQ',hρ'⟩ := completeControl_agrees P ht'
  have hr := (completeControl_radius P ht').trans (LogSymbols.tailRadius_eq P hz)
  rw [areaTime_tail P hF hA' hY]
  change F.Q (P.start+t)*F.u (P.start+t)/F.radius (P.start+t)=P.u₀*P.Y t 2/Real.exp z ∧
    1/F.u (P.start+t)=1/P.u₀∧ -F.x (P.start+t)= -P.Y t 1 ∧
    F.rho (P.start+t)=Real.sqrt (StableSweep.regRad P.u₀ 0 (P.Y t 0) (P.Y t 1))∧
    A.F.p (P.start+t)=StableSweep.regP (P.Y t 0)
  rw [hQ',hu',hx',hρ',hQ,hu,hx,hρ,hr,LogSymbols.stableRegRad_eq P ht,hF,hp,LogSymbols.stableRegP_eq P ht]
  exact ⟨by ring,rfl,rfl,rfl,rfl⟩



end AreaCoordinates

namespace AreaSymbols

open ControlConstruction EntranceReconstruction ProfileGeometry CompleteCollar
open RadialJets WarpedTensorAlgebra ConformalCoordinates NativeExteriorPatch
open LogSymbols CartesianSymbols AreaCoordinates
open TruthMines.VacuumTrappedSurfaces
open scoped Matrix ContDiff
local notation "Bilin" => (Vec3→L[ℝ]Vec3→L[ℝ]ℝ)

private theorem symbolSum {ι : Type*} [Fintype ι] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {a : ℝ} {k : ℕ} (f : ι→Vec3→V)
    (hs : ∀ i,∀ X∈shell a,ContDiffAt ℝ ∞ (f i) X)
    (hb : ∀ i m,∃ C≥0,∀ X∈shell a,‖X‖^(m+k)*‖iteratedFDeriv ℝ m (f i) X‖≤C)
    (m : ℕ) :
    ∃ C≥0,∀ X∈shell a,‖X‖^(m+k)*‖iteratedFDeriv ℝ m (fun X=>∑ i,f i X) X‖≤C := by
  classical
  choose C hC hB using hb
  refine ⟨∑ i,C i m,Finset.sum_nonneg (fun i _=>hC i m),?_⟩
  intro X hX
  rw [iteratedFDeriv_fun_sum_apply (fun i _=>(hs i X hX).of_le (by simp))]
  calc
    _ ≤ ‖X‖^(m+k)*(∑ i,‖iteratedFDeriv ℝ m (f i) X‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _=∑ i,‖X‖^(m+k)*‖iteratedFDeriv ℝ m (f i) X‖ := by rw [Finset.mul_sum]
    _≤_ := Finset.sum_le_sum (fun i _=>hB i m X hX)

private theorem symbolCongr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : ℝ} {f g : Vec3→V} (he : EqOn f g (shell a)) {X : Vec3} (hX : X∈shell a) (m : ℕ) :
    iteratedFDeriv ℝ m f X=iteratedFDeriv ℝ m g X := by
  rw [←iteratedFDerivWithin_of_isOpen m (shell_open a) hX,
    ←iteratedFDerivWithin_of_isOpen m (shell_open a) hX,
    iteratedFDerivWithin_congr he hX m]

private theorem normal_smul {r : ℝ} (hr : 0<r) {X : Vec3} (hX : X≠0) (i : Fin 3) :
    normal (r • X) i=normal X i := by
  unfold normal radius
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  simp only [PiLp.smul_apply,smul_eq_mul]
  field_simp [hr.ne',(norm_pos_iff.mpr hX).ne']

private theorem polar_smul {r : ℝ} (hr : 0<r) {X : Vec3} (hX : X≠0) :
    polar (r • X)=polar X := normal_smul hr hX 2

private theorem angular_smul {r : ℝ} (hr : 0<r) {X : Vec3} (hX : X≠0) (i : Fin 3) :
    angular (r • X) i=angular X i := by
  unfold angular
  rw [normal_smul hr hX i,polar_smul hr hX]

private def metricAngular (i j : Fin 3) (Y : Vec3) : ℝ := normal Y i*normal Y j

private theorem metricAngular_smooth (i j : Fin 3) {Y : Vec3} (hY : Y≠0) :
    ContDiffAt ℝ ∞ (metricAngular i j) Y :=
  (normal_smoothAt hY i).mul (normal_smoothAt hY j)

private theorem metricAngular_scale (i j : Fin 3) {r : ℝ} (hr : 0<r) {Y : Vec3} (hY : Y≠0) :
    metricAngular i j (r • Y)=metricAngular i j Y := by
  unfold metricAngular
  rw [normal_smul hr hY,normal_smul hr hY]

private def secondAngular (l : Fin 6) (i j : Fin 3) (Y : Vec3) : ℝ :=
  ![delta i j,(polar Y)^2*delta i j,normal Y i*normal Y j,
    (polar Y)^2*normal Y i*normal Y j,
    polar Y*(normal Y i*angular Y j+angular Y i*normal Y j),
    angular Y i*angular Y j] l

private theorem secondAngular_smooth (l : Fin 6) (i j : Fin 3) {Y : Vec3} (hY : Y≠0) :
    ContDiffAt ℝ ∞ (secondAngular l i j) Y := by
  have hi := normal_smoothAt hY i
  have hj := normal_smoothAt hY j
  have hz : ContDiffAt ℝ ∞ polar Y := normal_smoothAt hY 2
  have hBi := angular_smoothAt hY i
  have hBj := angular_smoothAt hY j
  fin_cases l
  · exact contDiffAt_const
  · exact (hz.pow 2).mul contDiffAt_const
  · exact hi.mul hj
  · exact ((hz.pow 2).mul hi).mul hj
  · exact hz.mul ((hi.mul hBj).add (hBi.mul hj))
  · exact hBi.mul hBj

private theorem secondAngular_scale (l : Fin 6) (i j : Fin 3) {r : ℝ} (hr : 0<r) {Y : Vec3} (hY : Y≠0) :
    secondAngular l i j (r • Y)=secondAngular l i j Y := by
  fin_cases l <;> simp [secondAngular,normal_smul hr hY,polar_smul hr hY,angular_smul hr hY]

private def stateRho (P : StablePiece) (Y : Vec3) : ℝ :=
  Real.sqrt (StableSweep.regRad P.u₀ 0 (Y 0) (Y 1))

private theorem stateRho_smooth (P : StablePiece) : ContDiff ℝ ∞ (stateRho P) :=
  (regRad_smooth_state P).sqrt (fun Y=>(lt_of_lt_of_le
    (by norm_num [minRad] : 0<minRad/4) (regularize_ge (by norm_num [minRad]) _)).ne')

private def regPSqInv (Y : Vec3) : ℝ := 1/(StableSweep.regP (Y 0))^2
private theorem regPSqInv_smooth : ContDiff ℝ ∞ regPSqInv := by
  have H := radial_inv_smooth.pow 2
  convert H using 1
  funext Y
  unfold regPSqInv
  rw [div_pow,one_pow]

private def secondState (P : StablePiece) (l : Fin 6) (Y : Vec3) : ℝ :=
  let ρ:=stateRho P Y
  let p:=StableSweep.regP (Y 0)
  let T:= -Y 1
  let Pi:=1/P.u₀
  ![angular₀ 1 Pi ρ,angular₂ 1 ρ,
    radial₀ 1 Pi T ρ/p^2-angular₀ 1 Pi ρ,
    radial₂ 1 T ρ/p^2-angular₂ 1 ρ,
    -T/p,-angularRank 1 ρ] l

private theorem secondState_smooth (P : StablePiece) (l : Fin 6) :
    ContDiff ℝ ∞ (secondState P l) := by
  have hr := stateRho_smooth P
  have hx : ContDiff ℝ ∞ (fun Y:Vec3=> -Y 1) := (coord3 1).contDiff.neg
  have hInv := radial_inv_smooth
  have hInv2 := regPSqInv_smooth
  have h0 : ContDiff ℝ ∞ (fun Y=>angular₀ 1 (1/P.u₀) (stateRho P Y)) := by unfold angular₀; fun_prop
  have h2 : ContDiff ℝ ∞ (fun Y=>angular₂ 1 (stateRho P Y)) := by unfold angular₂; fun_prop
  have ha : ContDiff ℝ ∞ (fun Y=>radial₀ 1 (1/P.u₀) (-Y 1) (stateRho P Y)) := by unfold radial₀; fun_prop
  have hb : ContDiff ℝ ∞ (fun Y=>radial₂ 1 (-Y 1) (stateRho P Y)) := by unfold radial₂; fun_prop
  have hS : ContDiff ℝ ∞ (fun Y=> -angularRank 1 (stateRho P Y)) := by unfold angularRank; fun_prop
  fin_cases l
  · exact h0
  · exact h2
  · have H := (ha.mul hInv2).sub h0
    change ContDiff ℝ ∞ (fun Y=>radial₀ 1 (1/P.u₀) (-Y 1) (stateRho P Y)/(StableSweep.regP (Y 0))^2-angular₀ 1 (1/P.u₀) (stateRho P Y))
    simpa only [regPSqInv,div_eq_mul_inv,one_mul] using H
  · have H := (hb.mul hInv2).sub h2
    change ContDiff ℝ ∞ (fun Y=>radial₂ 1 (-Y 1) (stateRho P Y)/(StableSweep.regP (Y 0))^2-angular₂ 1 (stateRho P Y))
    simpa only [regPSqInv,div_eq_mul_inv,one_mul] using H
  · have H := hx.neg.mul hInv
    change ContDiff ℝ ∞ (fun Y:Vec3=> -(-Y 1)/StableSweep.regP (Y 0))
    simpa only [div_eq_mul_inv,one_mul] using H
  · exact hS

private def logMetricCoefficient (P : StablePiece) (z : ℝ) : ℝ :=
  tailW P z*(-regPSqInv (tailState P z))

private def logSecondCoefficient (P : StablePiece) (l : Fin 6) (z : ℝ) : ℝ :=
  tailV P z*secondState P l (tailState P z)

private theorem logMetric_smooth (P : StablePiece) {z : ℝ} (hz : tailLogStart P<z) :
    ContDiffAt ℝ ∞ (logMetricCoefficient P) z :=
  (((coord3 0).contDiff.contDiffAt.comp z (tailState_smoothAt P hz)).pow 2 |>.sub contDiffAt_const).mul
    ((regPSqInv_smooth.contDiffAt.comp z (tailState_smoothAt P hz)).neg)

private theorem logSecond_smooth (P : StablePiece) (l : Fin 6) {z : ℝ} (hz : tailLogStart P<z) :
    ContDiffAt ℝ ∞ (logSecondCoefficient P l) z := by
  have hs := tailState_smoothAt P hz
  have hv : ContDiffAt ℝ ∞ (tailV P) z :=
    (contDiffAt_const.mul ((coord3 2).contDiff.contDiffAt.comp z hs)).div
      Real.contDiff_exp.contDiffAt (Real.exp_pos z).ne'
  exact hv.mul ((secondState_smooth P l).contDiffAt.comp z hs)

private theorem logMetric_bound (P : StablePiece) (α : Icc (0:ℝ) 1) (R : TailRates P α) :
    ∀ m,∃ C≥0,∀ z>tailLogStart P,
      |iteratedDeriv m (logMetricCoefficient P) z| ≤C*Real.exp (-(1:ℝ)*z) := by
  intro m
  obtain ⟨C,hC,hB⟩ := wSymbol_log P α R regPSqInv_smooth.neg (contDiff_const (c:=(0:ℝ))) m
  refine ⟨C,hC,?_⟩
  intro z hz
  have he : (fun z=>tailW P z*(-regPSqInv (tailState P z))+tailQsq P z*0)=logMetricCoefficient P := by funext z; simp [logMetricCoefficient]
  rw [←he]
  simpa only [neg_mul,one_mul] using hB z hz

private theorem logSecond_bound (P : StablePiece) (α : Icc (0:ℝ) 1) (R : TailRates P α) (l : Fin 6) :
    ∀ m,∃ C≥0,∀ z>tailLogStart P,
      |iteratedDeriv m (logSecondCoefficient P l) z| ≤C*Real.exp (-(2:ℝ)*z) :=
  vSymbol_log P α R (secondState_smooth P l)

private def metricCorrection (_P : StablePiece) (A : MonotoneRadius) (Y : Vec3) (i j : Fin 3) : ℝ :=
  (1/(A.F.p (areaTime A Y))^2-1)*normal Y i*normal Y j

private theorem metricCorrection_tail (P : StablePiece) {A : MonotoneRadius} (hF : A.F=P.F)
    (hA : 0<A.start) (hA' : A.start≤P.start) (i j : Fin 3) :
    EqOn (fun Y=>metricCorrection P A Y i j)
      (fun Y=>logMetricCoefficient P (logNorm Y)*metricAngular i j Y) (shell (tailLogStart P)) := by
  intro Y hY
  have hz := shell_log hY
  obtain ⟨_,_,_,_,hp'⟩ := tailAreaValues P hF hA hA' hY
  change (1/(A.F.p (areaTime A Y))^2-1)*normal Y i*normal Y j=_
  rw [hp']
  unfold logMetricCoefficient metricAngular tailW regPSqInv logNorm
  have hp : 0<StableSweep.regP (tailState P (Real.log ‖Y‖) 0) := by
    exact lt_of_lt_of_le (by norm_num) (regularize_ge (by norm_num) _)
  have hpe : StableSweep.regP (tailState P (Real.log ‖Y‖) 0)=tailState P (Real.log ‖Y‖) 0 :=
    stableRegP_eq P (tailTime_pos P hz).le
  rw [hpe] at hp
  simp only [hpe]
  field_simp [hp.ne']
  ring

private theorem second_tail (P : StablePiece) {A : MonotoneRadius} (hF : A.F=P.F)
    (hA : 0<A.start) (hA' : A.start≤P.start) (i j : Fin 3) :
    EqOn (fun Y=>areaSecond P A Y i j)
      (fun Y=>∑ l:Fin 6,logSecondCoefficient P l (logNorm Y)*secondAngular l i j Y) (shell (tailLogStart P)) := by
  intro Y hY
  obtain ⟨hv,hPi,hT,hρ,hp⟩ := tailAreaValues P hF hA hA' hY
  change areaSecond P A Y i j=_
  unfold areaSecond A0 A2 E0 E2 V S2
  rw [hv,hPi,hT,hρ,hp]
  simp [logSecondCoefficient,secondState,secondAngular,Fin.sum_univ_six,stateRho,logNorm,
    radial₀,radial₂,angular₀,angular₂,angularRank,Matrix.cons_val_zero]
  ring

private theorem metricCorrection_bound (P : StablePiece) (α : Icc (0:ℝ) 1) (R : TailRates P α)
    {A : MonotoneRadius} (hF : A.F=P.F) (hA : 0<A.start) (hA' : A.start≤P.start) (i j : Fin 3) (m : ℕ) :
    ∃ C≥0,∀ Y∈shell (tailLogStart P),‖Y‖^(m+1)*
      ‖iteratedFDeriv ℝ m (fun Y=>metricCorrection P A Y i j) Y‖≤C := by
  have hR := radialSymbol (a:=tailLogStart P) (k:=1) (f:=logMetricCoefficient P)
    (fun z hz=>logMetric_smooth P hz) (by simpa using logMetric_bound P α R)
  have hA₀ := angularSymbol_on_shell (a:=tailLogStart P) (f:=metricAngular i j)
    (fun Y hY=>metricAngular_smooth i j hY) (fun r hr Y hY=>metricAngular_scale i j hr hY)
  have hProd := productSymbol (f:=logMetricCoefficient P∘logNorm)
    (g:=metricAngular i j) (a:=tailLogStart P) (k:=1)
    (fun Y hY=>log_comp_smoothAt (fun z hz=>logMetric_smooth P hz) hY)
    (fun Y hY=>metricAngular_smooth i j (shell_ne hY)) hR hA₀ m
  obtain ⟨C,hC,hCB⟩ := hProd
  exact ⟨C,hC,fun Y hY=>by rw [symbolCongr (metricCorrection_tail P hF hA hA' i j) hY m]; exact hCB Y hY⟩

private theorem second_bound (P : StablePiece) (α : Icc (0:ℝ) 1) (R : TailRates P α)
    {A : MonotoneRadius} (hF : A.F=P.F) (hA : 0<A.start) (hA' : A.start≤P.start) (i j : Fin 3) (m : ℕ) :
    ∃ C≥0,∀ Y∈shell (tailLogStart P),‖Y‖^(m+2)*
      ‖iteratedFDeriv ℝ m (fun Y=>areaSecond P A Y i j) Y‖≤C := by
  let f : Fin 6→Vec3→ℝ := fun l Y=>logSecondCoefficient P l (logNorm Y)*secondAngular l i j Y
  have hs (l : Fin 6) (Y : Vec3) (hY : Y∈shell (tailLogStart P)) : ContDiffAt ℝ ∞ (f l) Y :=
    (log_comp_smoothAt (fun z hz=>logSecond_smooth P l hz) hY).mul
      (secondAngular_smooth l i j (shell_ne hY))
  have hb (l : Fin 6) (n : ℕ) :
      ∃ C≥0,∀ Y∈shell (tailLogStart P),‖Y‖^(n+2)*‖iteratedFDeriv ℝ n (f l) Y‖≤C :=
    productSymbol (f:=logSecondCoefficient P l∘logNorm) (g:=secondAngular l i j)
      (a:=tailLogStart P) (k:=2)
      (fun Y hY=>log_comp_smoothAt (fun z hz=>logSecond_smooth P l hz) hY)
      (fun Y hY=>secondAngular_smooth l i j (shell_ne hY))
      (radialSymbol (fun z hz=>logSecond_smooth P l hz) (by simpa using logSecond_bound P α R l))
      (angularSymbol_on_shell (fun Y hY=>secondAngular_smooth l i j hY)
        (fun r hr Y hY=>secondAngular_scale l i j hr hY)) n
  obtain ⟨C,hC,hB⟩ := symbolSum f hs hb m
  exact ⟨C,hC,fun Y hY=>by rw [symbolCongr (second_tail P hF hA hA' i j) hY m]; exact hB Y hY⟩

private theorem metricCorrection_smooth (P : StablePiece) (A : MonotoneRadius) {Y : Vec3}
    (hY : Y∈radialTarget A) (i j : Fin 3) : ContDiffAt ℝ ∞ (fun Y=>metricCorrection P A Y i j) Y := by
  have hi := normal_smoothAt (norm_pos_iff.mp ((outerRadius_pos A).trans hY)) i
  have hj := normal_smoothAt (norm_pos_iff.mp ((outerRadius_pos A).trans hY)) j
  have hp := A.F.pS.contDiffAt.comp Y (areaTime_smoothAt A hY)
  have hp0 : 0<A.F.p (areaTime A Y) := by linarith [A.positive _ (areaTime_gt_start A hY).le]
  unfold metricCorrection
  exact (((contDiffAt_const.div (hp.pow 2) (pow_ne_zero _ hp0.ne')).sub contDiffAt_const).mul hi).mul hj

private theorem areaSecond_smooth (P : StablePiece) (A : MonotoneRadius) {Y : Vec3}
    (hY : Y∈radialTarget A) (i j : Fin 3) : ContDiffAt ℝ ∞ (fun Y=>areaSecond P A Y i j) Y := by
  let F:=(completeControl P).toProfile
  have hY0 := norm_pos_iff.mp ((outerRadius_pos A).trans hY)
  have ht := areaTime_smoothAt A hY
  have hp : ContDiffAt ℝ ∞ (fun Y=>A.F.p (areaTime A Y)) Y := A.F.pS.contDiffAt.comp Y ht
  have hp0 : 0<A.F.p (areaTime A Y) := by linarith [A.positive _ (areaTime_gt_start A hY).le]
  have hInv : ContDiffAt ℝ ∞ (fun Y=>1/A.F.p (areaTime A Y)) Y := contDiffAt_const.div hp hp0.ne'
  have hInv2 : ContDiffAt ℝ ∞ (fun Y=>1/(A.F.p (areaTime A Y))^2) Y :=
    contDiffAt_const.div (hp.pow 2) (pow_ne_zero _ hp0.ne')
  have ha : ContDiffAt ℝ ∞ (fun Y=>A0 F (areaTime A Y)) Y := (A0_smooth F).contDiffAt.comp Y ht
  have ha' : ContDiffAt ℝ ∞ (fun Y=>A2 F (areaTime A Y)) Y := (A2_smooth F).contDiffAt.comp Y ht
  have he : ContDiffAt ℝ ∞ (fun Y=>E0 F (areaTime A Y)) Y := (E0_smooth F).contDiffAt.comp Y ht
  have he' : ContDiffAt ℝ ∞ (fun Y=>E2 F (areaTime A Y)) Y := (E2_smooth F).contDiffAt.comp Y ht
  have hv : ContDiffAt ℝ ∞ (fun Y=>V F (areaTime A Y)) Y := (V_smooth F).contDiffAt.comp Y ht
  have hs : ContDiffAt ℝ ∞ (fun Y=>S2 F (areaTime A Y)) Y := (S2_smooth F).contDiffAt.comp Y ht
  have hz : ContDiffAt ℝ ∞ polar Y := normal_smoothAt hY0 2
  have hi := normal_smoothAt hY0 i
  have hj := normal_smoothAt hY0 j
  have hBi := angular_smoothAt hY0 i
  have hBj := angular_smoothAt hY0 j
  unfold areaSecond
  change ContDiffAt ℝ ∞ (fun Y=>
    (E0 F (areaTime A Y)+E2 F (areaTime A Y)*(polar Y)^2)*delta i j+
      ((A0 F (areaTime A Y)+A2 F (areaTime A Y)*(polar Y)^2)/(A.F.p (areaTime A Y))^2-
      (E0 F (areaTime A Y)+E2 F (areaTime A Y)*(polar Y)^2))*normal Y i*normal Y j-
      V F (areaTime A Y)/A.F.p (areaTime A Y)*polar Y*(normal Y i*angular Y j+angular Y i*normal Y j)-
      S2 F (areaTime A Y)*angular Y i*angular Y j) Y
  have hpNe : A.F.p (areaTime A Y)≠0 := hp0.ne'
  have hSqNe : (A.F.p (areaTime A Y))^2≠0 := pow_ne_zero _ hpNe
  simp only [div_eq_mul_inv] at hInv hInv2 ⊢
  fun_prop

private theorem scalarBilin_smooth
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Vec3→ℝ} {Y : Vec3} (hf : ContDiffAt ℝ ∞ f Y) (K : V) :
    ContDiffAt ℝ ∞ (fun X=>f X • K) Y :=
  hf.smul_const K

private theorem scalarBilin_derivBound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Vec3→ℝ} {Y : Vec3} (hf : ContDiffAt ℝ ∞ f Y) (K : V) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun X=>f X • K) Y‖≤‖K‖*‖iteratedFDeriv ℝ n f Y‖ := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight K
  have H := L.norm_iteratedFDeriv_comp_left hf (n:=n) (by simp)
  have hL : ‖L‖=‖K‖ := by
    simp [L,ContinuousLinearMap.norm_smulRight_apply]
  rw [hL] at H
  exact H

private theorem matrixBilin_smoothAt {f : Vec3→Matrix (Fin 3) (Fin 3) ℝ} {Y : Vec3}
    (hf : ∀ i j,ContDiffAt ℝ ∞ (fun X=>f X i j) Y) :
    ContDiffAt ℝ ∞ (fun X=>matrixBilin (f X)) Y := by
  unfold matrixBilin
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact scalarBilin_smooth (hf i j) ((coord3 i).smulRight (coord3 j))

private theorem matrixBilin_symbol {a : ℝ} {k : ℕ} {f : Vec3→Matrix (Fin 3) (Fin 3) ℝ}
    (hs : ∀ i j,∀ Y∈shell a,ContDiffAt ℝ ∞ (fun X=>f X i j) Y)
    (hb : ∀ i j m,∃ C≥0,∀ Y∈shell a,‖Y‖^(m+k)*‖iteratedFDeriv ℝ m (fun X=>f X i j) Y‖≤C)
    (m : ℕ) :
    ∃ C≥0,∀ Y∈shell a,‖Y‖^(m+k)*‖iteratedFDeriv ℝ m (fun X=>matrixBilin (f X)) Y‖≤C := by
  let B : Fin 3×Fin 3→Bilin := fun l=>(coord3 l.1).smulRight (coord3 l.2)
  let g : Fin 3×Fin 3→Vec3→Bilin := fun l Y=>f Y l.1 l.2 • B l
  have hG (l : Fin 3×Fin 3) (Y : Vec3) (hY : Y∈shell a) : ContDiffAt ℝ ∞ (g l) Y :=
    scalarBilin_smooth (hs l.1 l.2 Y hY) (B l)
  have hB (l : Fin 3×Fin 3) (n : ℕ) :
      ∃ C≥0,∀ Y∈shell a,‖Y‖^(n+k)*‖iteratedFDeriv ℝ n (g l) Y‖≤C := by
    obtain ⟨C,hC,hBound⟩ := hb l.1 l.2 n
    refine ⟨‖B l‖*C,mul_nonneg (B l).opNorm_nonneg hC,?_⟩
    intro Y hY
    have H := scalarBilin_derivBound (hs l.1 l.2 Y hY) (B l) n
    calc
      _≤‖Y‖^(n+k)*(‖B l‖*‖iteratedFDeriv ℝ n (fun X=>f X l.1 l.2) Y‖) :=
        mul_le_mul_of_nonneg_left H (by positivity)
      _=‖B l‖*(‖Y‖^(n+k)*‖iteratedFDeriv ℝ n (fun X=>f X l.1 l.2) Y‖) := by ring
      _≤_ := mul_le_mul_of_nonneg_left (hBound Y hY) (B l).opNorm_nonneg
  obtain ⟨C,hC,hB'⟩ := symbolSum g hG hB m
  have he : (fun X=>matrixBilin (f X))=(fun X=>∑ l,g l X) := by
    funext X
    unfold matrixBilin g B
    rw [Fintype.sum_prod_type]
  rw [he]
  exact ⟨C,hC,hB'⟩

private theorem areaMetric_minusEuclid (P : StablePiece) (A : MonotoneRadius) (Y : Vec3) :
    matrixBilin (areaMetric P A Y)-euclidBilin3=matrixBilin (metricCorrection P A Y) := by
  apply bilin_eq_of_basis
  intro i j
  simp only [sub_apply,matrixBilin_basis]
  have he : euclidBilin3 (basisVec3 i) (basisVec3 j)=delta i j := by
    unfold euclidBilin3
    change ⟪basisVec3 i,basisVec3 j⟫_ℝ=_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;> simp [dotProduct,basisVec3_apply,delta]
  rw [he]
  unfold areaMetric metricCorrection
  ring

private theorem extendSymbol {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R a : ℝ} (_hR : 0<R)
    {f : Vec3→V} (hs : ∀ X:Vec3,R<‖X‖→ContDiffAt ℝ ∞ f X)
    (k m : ℕ) (hb : ∃ C≥0,∀ X∈shell a,‖X‖^(m+k)*‖iteratedFDeriv ℝ m f X‖≤C) :
    ∃ C≥0,∀ X:Vec3,R+1≤‖X‖→‖X‖^(m+k)*‖iteratedFDeriv ℝ m f X‖≤C := by
  obtain ⟨C,hC,hB⟩ := hb
  let r:=max (Real.exp a+1) (R+1)
  let K:=Metric.closedBall (0:Vec3) r∩{X:Vec3|R+1≤‖X‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hCont : ContinuousOn (fun X:Vec3=>‖X‖^(m+k)*‖iteratedFDeriv ℝ m f X‖) K := by
    apply (continuous_norm.pow _).continuousOn.mul
    apply ContinuousOn.norm
    intro X hX
    exact ((hs X (by have H:=hX.2; change R+1≤‖X‖ at H; linarith)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hCont
  refine ⟨max C M,(hC.trans (le_max_left _ _)),?_⟩
  intro X hX
  by_cases h : ‖X‖≤r
  · have hx : X∈K := ⟨by rw [Metric.mem_closedBall,dist_zero_right]; exact h,hX⟩
    have hb' := hM X hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hb'
    exact hb'.trans (le_max_right _ _)
  · have hx : X∈shell a := by
      change Real.exp a<‖X‖
      exact (lt_add_of_pos_right _ (by norm_num)).trans ((le_max_left (Real.exp a+1) (R+1)).trans_lt (lt_of_not_ge h))
    exact (hB X hx).trans (le_max_left _ _)


private theorem endDecay_of_area (B : PuncturedBridgePackage3) (P : StablePiece)
    (α : Icc (0:ℝ) 1) (R : TailRates P α)
    {A₀ A : MonotoneRadius} (hA₀ : 0<A₀.start)
    (hF : A.F=P.F) (hA : 0<A.start) (hA' : A.start≤P.start)
    (hTarget : radialTarget A₀=radialTarget A)
    (D : VacuumInitialData Vec3 B.space.S)
    (hg : ∀ Y∈radialTarget A₀,chartBilin3 (commonEndChart B A₀) D.metric.form Y=matrixBilin (areaMetric P A Y))
    (hk : ∀ Y∈radialTarget A₀,chartBilin3 (commonEndChart B A₀) D.second Y=matrixBilin (areaSecond P A Y)) :
    ∀ (a : Fin (commonEnd B hA₀).numEnds) (m : ℕ),∃ C≥0,∀ Y:Vec3,
      (commonEnd B hA₀).R₀+1≤‖Y‖→‖Y‖^(m+1)*‖iteratedFDeriv ℝ m
        (fun Z=>chartBilin3 ((commonEnd B hA₀).endChart a) D.metric.form Z-euclidBilin3) Y‖≤C ∧
      ‖Y‖^(m+2)*‖iteratedFDeriv ℝ m
        (chartBilin3 ((commonEnd B hA₀).endChart a) D.second) Y‖≤C := by
  intro a m
  let f : Vec3→Bilin := fun Y=>chartBilin3 (commonEndChart B A₀) D.metric.form Y-euclidBilin3
  let g : Vec3→Bilin := chartBilin3 (commonEndChart B A₀) D.second
  let f₀ : Vec3→Bilin := fun Y=>matrixBilin (metricCorrection P A Y)
  let g₀ : Vec3→Bilin := fun Y=>matrixBilin (areaSecond P A Y)
  have hEqf : EqOn f f₀ (radialTarget A₀) := by
    intro Y hY
    change chartBilin3 (commonEndChart B A₀) D.metric.form Y-euclidBilin3=_
    rw [hg Y hY]
    exact areaMetric_minusEuclid P A Y
  have hEqg : EqOn g g₀ (radialTarget A₀) := hk
  have hOpen : IsOpen (radialTarget A₀) := (radialChart A₀).open_target
  have hf₀ (Y : Vec3) (hY : Y∈radialTarget A₀) : ContDiffAt ℝ ∞ f₀ Y :=
    matrixBilin_smoothAt (fun i j=>metricCorrection_smooth P A (hTarget ▸ hY) i j)
  have hg₀ (Y : Vec3) (hY : Y∈radialTarget A₀) : ContDiffAt ℝ ∞ g₀ Y :=
    matrixBilin_smoothAt (fun i j=>areaSecond_smooth P A (hTarget ▸ hY) i j)
  have hf (Y : Vec3) (hY : outerRadius A₀<‖Y‖) : ContDiffAt ℝ ∞ f Y :=
    (hf₀ Y hY).congr_of_eventuallyEq ((eventually_of_mem (hOpen.mem_nhds hY) hEqf))
  have hgs (Y : Vec3) (hY : outerRadius A₀<‖Y‖) : ContDiffAt ℝ ∞ g Y :=
    (hg₀ Y hY).congr_of_eventuallyEq ((eventually_of_mem (hOpen.mem_nhds hY) hEqg))
  have hShell : shell (tailLogStart P)⊆radialTarget A₀ :=
    fun Y hY=>hTarget.symm ▸ tailShell_in_area P hF hA' hY
  have hfS := matrixBilin_symbol (a:=tailLogStart P) (k:=1) (f:=metricCorrection P A)
    (fun i j Y hY=>metricCorrection_smooth P A (tailShell_in_area P hF hA' hY) i j)
    (fun i j n=>metricCorrection_bound P α R hF hA hA' i j n) m
  have hgS := matrixBilin_symbol (a:=tailLogStart P) (k:=2) (f:=areaSecond P A)
    (fun i j Y hY=>areaSecond_smooth P A (tailShell_in_area P hF hA' hY) i j)
    (fun i j n=>second_bound P α R hF hA hA' i j n) m
  obtain ⟨Cf,hCf,hCBf⟩ := hfS
  obtain ⟨Cg,hCg,hCBg⟩ := hgS
  have hboundf : ∃ C≥0,∀ Y∈shell (tailLogStart P),‖Y‖^(m+1)*‖iteratedFDeriv ℝ m f Y‖≤C :=
    ⟨Cf,hCf,fun Y hY=>by rw [symbolCongr (hEqf.mono hShell) hY m]; exact hCBf Y hY⟩
  have hboundg : ∃ C≥0,∀ Y∈shell (tailLogStart P),‖Y‖^(m+2)*‖iteratedFDeriv ℝ m g Y‖≤C :=
    ⟨Cg,hCg,fun Y hY=>by rw [symbolCongr (hEqg.mono hShell) hY m]; exact hCBg Y hY⟩
  obtain ⟨Mf,hMf,hMfb⟩ := extendSymbol (outerRadius_pos A₀) hf 1 m hboundf
  obtain ⟨Mg,hMg,hMgb⟩ := extendSymbol (outerRadius_pos A₀) hgs 2 m hboundg
  exact ⟨max Mf Mg,hMf.trans (le_max_left _ _),fun Y hY=>
    ⟨(hMfb Y hY).trans (le_max_left _ _),(hMgb Y hY).trans (le_max_right _ _)⟩⟩

private def baseAFData (B : PuncturedBridgePackage3) (P : StablePiece)
    (α : Icc (0:ℝ) 1) (R : TailRates P α) :
    AsymptoticallyFlatVacuumData3 (commonEnd B (A:=P.monotoneRadius) P.startPos) :=
  AsymptoticallyFlatVacuumData3.ofEndDecay _ (baseData B P)
    (endDecay_of_area B P α R P.startPos rfl P.startPos le_rfl rfl _
      (fun _Y hY=>(base_bilin_area B P hY).1.trans (gArea_eq P rfl P.startPos hY))
      (fun _Y hY=>(base_bilin_area B P hY).2.trans (kArea_eq P rfl P.startPos hY)))

private def familyAFData (B : PuncturedBridgePackage3) (P Q : StablePiece)
    (α : Icc (0:ℝ) 1) (R : TailRates Q α) {L : ℝ}
    (hL : P.start+1<L) (hEq : ∀ t≤L,P.F.EqAt Q.F t)
    (hq : ∀ t≥P.start,(1/2:ℝ)<Q.F.p t) (hStart : P.start≤Q.start) :
    AsymptoticallyFlatVacuumData3 (commonEnd B (A:=P.monotoneRadius) P.startPos) :=
  AsymptoticallyFlatVacuumData3.ofEndDecay _ (familyPatch B P Q hL hEq hq).data
    (endDecay_of_area B Q α R (A₀:=P.monotoneRadius) (A:=⟨Q.F,P.start,hq⟩)
      P.startPos rfl P.startPos hStart (equal_radialTargets hEq (show P.start≤L from by linarith) hq) _
      (fun Y hY=>(family_bilin_area B hL hEq hq hY).1.trans
        (gArea_eq Q (A:=⟨Q.F,P.start,hq⟩) rfl P.startPos (equal_radialTargets hEq (by linarith) hq ▸ hY)))
      (fun Y hY=>(family_bilin_area B hL hEq hq hY).2.trans
        (kArea_eq Q (A:=⟨Q.F,P.start,hq⟩) rfl P.startPos (equal_radialTargets hEq (by linarith) hq ▸ hY))))

end AreaSymbols

namespace CurvatureAsymptotics

open ControlConstruction EntranceReconstruction ProfileGeometry CompleteCollar
open LogSymbols CartesianSymbols AreaCoordinates AreaSymbols NativeExteriorPatch
open RadialJets WarpedTensorAlgebra
open MeasureTheory
open scoped Real Manifold ContDiff

private def scalarFactor (P : StablePiece) (Y : Vec3) : ℝ :=
  2/P.u₀*((Y 1)^2-(1/P.u₀)*((Y 1)^2-StableSweep.regRad P.u₀ 0 (Y 0) (Y 1)))

private def scalarLimit (α : Icc (0:ℝ) 1) : ℝ :=
  2*targetPi α*((targetX α)^2-targetPi α*((targetX α)^2-(targetRho α)^2))

private theorem scalarLimit_pos (α : Icc (0:ℝ) 1) : 0<scalarLimit α := by
  unfold scalarLimit
  exact mul_pos (mul_pos (by norm_num) (by linarith [(targetPi_bounds α).1])) (targetScalarCoefficient_pos α)

private theorem tail_scalar_limit (P : StablePiece) (α : Icc (0:ℝ) 1)
    (hU : P.u₀=StableSweep.targetU α) (R : TailRates P α) :
    Tendsto (fun t=>scalarFactor P (P.Y t)) atTop (𝓝 (scalarLimit α)) := by
  have hpc : Tendsto (fun t=>P.Y t 0) atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have he := (tendsto_atTop_add_const_left atTop (0:ℝ) tendsto_id)
    have hx : Tendsto (fun t:ℝ=> -t/2) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1/2:ℝ)<0)).congr' (Filter.Eventually.of_forall (fun t=>by simp only [id_eq]; ring))
    have hE := (Real.tendsto_exp_atBot.comp hx).const_mul R.Cp
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ (by simpa using hE)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa [Real.norm_eq_abs] using (R.convergence t ht).1
  have hxc : Tendsto (fun t=>P.Y t 1) atTop (𝓝 (targetX α)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have hx : Tendsto (fun t:ℝ=> -t/8) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1/8:ℝ)<0)).congr' (Filter.Eventually.of_forall (fun t=>by simp only [id_eq]; ring))
    have hE := (Real.tendsto_exp_atBot.comp hx).const_mul R.Cx
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ (by simpa using hE)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa [Real.norm_eq_abs] using (R.convergence t ht).2
  let f : ℝ×ℝ→ℝ := fun z=>2/P.u₀*(z.2^2-(1/P.u₀)*(z.2^2-StableSweep.regRad P.u₀ 0 z.1 z.2))
  have hF : Continuous f := by
    have hR : Continuous (fun z:ℝ×ℝ=>StableSweep.regRad P.u₀ 0 z.1 z.2) := by
      have hp : Continuous (fun z:ℝ×ℝ=>StableSweep.regP z.1) := (regularize_smooth _).continuous.comp continuous_fst
      have hp0 (z : ℝ×ℝ) : 0<StableSweep.regP z.1 := lt_of_lt_of_le (by norm_num) (regularize_ge (by norm_num) _)
      unfold StableSweep.regRad
      apply (regularize_smooth _).continuous.comp
      unfold StableSweep.rad
      exact ((continuous_const.mul (continuous_snd.pow 2)).add ((continuous_const.mul continuous_snd).div hp (fun z=>(hp0 z).ne'))).add
        (continuous_const.div (continuous_const.mul hp) (fun z=>mul_ne_zero (by norm_num) (hp0 z).ne'))
    unfold f
    fun_prop
  have H := hF.continuousAt.tendsto.comp (hpc.prodMk_nhds hxc)
  have he : f (1,targetX α)=scalarLimit α := by
    unfold f scalarLimit
    rw [hU]
    have hu : 1/StableSweep.targetU α=targetPi α := by unfold StableSweep.targetU; rw [one_div_one_div]
    have hR : StableSweep.regRad (StableSweep.targetU α) 0 1 (targetX α)=(targetRho α)^2 := by
      unfold StableSweep.regRad StableSweep.regP
      rw [regularize_eq (c:=1/4) (by norm_num) (by norm_num)]
      have H := (StableSweep.targetEquilibrium α).2.1
      have hr : StableSweep.rad (StableSweep.targetU α) 0 1 (targetX α)=
        StableSweep.baseRad (StableSweep.targetU α) (targetX α) := by unfold StableSweep.rad StableSweep.baseRad; ring
      rw [hr,H]
      exact regularize_eq (by norm_num [minRad]) (by
        have hp := (targetRho_bounds α).1
        unfold minRad
        nlinarith [sq_nonneg (targetRho α-11/200)])
    rw [hR,hu,show 2/StableSweep.targetU α=2*(1/StableSweep.targetU α) by ring,hu]
  rw [he] at H
  exact H

private theorem scalarFactor_bounds (P : StablePiece) (α : Icc (0:ℝ) 1)
    (hU : P.u₀=StableSweep.targetU α) (R : TailRates P α) :
    ∃ T≥0,∀ t≥T,scalarLimit α/2≤scalarFactor P (P.Y t) ∧ scalarFactor P (P.Y t)≤2*scalarLimit α := by
  have hS := scalarLimit_pos α
  have hm := tail_scalar_limit P α hU R
  have H := hm.eventually (Ioo_mem_nhds (show scalarLimit α/2<scalarLimit α by linarith)
    (show scalarLimit α<2*scalarLimit α by linarith))
  obtain ⟨T,hT⟩ := eventually_atTop.1 H
  exact ⟨max T 0,le_max_right _ _,fun t ht=>
    ⟨(hT t ((le_max_left _ _).trans ht)).1.le,(hT t ((le_max_left _ _).trans ht)).2.le⟩⟩

private theorem volumeAmplitude_power (P : StablePiece) (α : Icc (0:ℝ) 1)
    (R : TailRates P α) :
    ∃ L H : ℝ,0<L∧L≤H∧∀ t≥0,
      L≤(P.u₀*P.Y t 2)*(P.F.radius (P.start+t))^(targetSigma α-1) ∧
      (P.u₀*P.Y t 2)*(P.F.radius (P.start+t))^(targetSigma α-1)≤H := by
  let d:=targetSigma α-1
  have hd : 0<d := by dsimp [d]; linarith [targetSigma_gt_two α]
  let L:=P.u₀*R.qLo*R.rLo^d
  let H:=P.u₀*R.qHi*R.rHi^d
  have hL : 0<L := mul_pos (mul_pos P.uPos R.qLoPos) (Real.rpow_pos_of_pos R.rLoPos _)
  have hB (t : ℝ) (ht : 0≤t) :
      L≤(P.u₀*P.Y t 2)*(P.F.radius (P.start+t))^d ∧
      (P.u₀*P.Y t 2)*(P.F.radius (P.start+t))^d≤H := by
    have hr0 := P.F.radius_pos (P.start+t)
    have hq0 := (P.yRegion t ht).2.2.1
    have hRL := Real.rpow_le_rpow (mul_nonneg R.rLoPos.le (Real.exp_pos _).le) (R.radial t ht).1 hd.le
    have hRH := Real.rpow_le_rpow hr0.le (R.radial t ht).2 hd.le
    rw [Real.mul_rpow R.rLoPos.le (Real.exp_pos _).le,←Real.exp_mul] at hRL
    rw [Real.mul_rpow R.rHiPos.le (Real.exp_pos _).le,←Real.exp_mul] at hRH
    have hCanc : Real.exp (-d*t)*Real.exp (t*d)=1 := by rw [←Real.exp_add,show -d*t+t*d=0 by ring,Real.exp_zero]
    have hqL : R.qLo*Real.exp (-d*t)≤P.Y t 2 := (R.amplitude t ht).1
    have hqH : P.Y t 2≤R.qHi*Real.exp (-d*t) := (R.amplitude t ht).2
    constructor
    · calc
        L=(P.u₀*(R.qLo*Real.exp (-d*t)))*(R.rLo^d*Real.exp (t*d)) := by
          unfold L; rw [show P.u₀*(R.qLo*Real.exp (-d*t))*(R.rLo^d*Real.exp (t*d))=
            P.u₀*R.qLo*R.rLo^d*(Real.exp (-d*t)*Real.exp (t*d)) by ring,hCanc,mul_one]
        _≤_ := mul_le_mul (mul_le_mul_of_nonneg_left hqL P.uPos.le) hRL
          (mul_nonneg (Real.rpow_nonneg R.rLoPos.le _) (Real.exp_pos _).le) (mul_nonneg P.uPos.le hq0.le)
    · calc
        _≤(P.u₀*(R.qHi*Real.exp (-d*t)))*(R.rHi^d*Real.exp (t*d)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hqH P.uPos.le) hRH (Real.rpow_nonneg hr0.le _)
            (mul_nonneg P.uPos.le (mul_nonneg R.qHiPos.le (Real.exp_pos _).le))
        _=H := by
          unfold H; rw [show P.u₀*(R.qHi*Real.exp (-d*t))*(R.rHi^d*Real.exp (t*d))=
            P.u₀*R.qHi*R.rHi^d*(Real.exp (-d*t)*Real.exp (t*d)) by ring,hCanc,mul_one]
  exact ⟨L,H,hL,(hB 0 le_rfl).1.trans (hB 0 le_rfl).2,hB⟩

private theorem scalarPowerOnEnd (P : StablePiece) (α : Icc (0:ℝ) 1)
    (hU : P.u₀=StableSweep.targetU α) (R : TailRates P α)
    {A : MonotoneRadius} (hF : A.F=P.F) (hA : 0<A.start) (hA' : A.start≤P.start) :
    ∃ R₁ cLo cHi : ℝ,outerRadius A+1≤R₁∧0<cLo∧cLo≤cHi ∧
      ∀ Y : Vec3,R₁≤‖Y‖ →
        let F:=(completeControl P).toProfile
        let t:=areaTime A Y
        let s:= -2*(F.v t)^2*F.P t*(F.P t*((F.T t)^2-(F.rho t)^2)-(F.T t)^2)
        cLo*‖Y‖^(-(2*targetSigma α))≤s∧s≤cHi*‖Y‖^(-(2*targetSigma α)) := by
  obtain ⟨T,hT,hTB⟩ := scalarFactor_bounds P α hU R
  obtain ⟨Vlo,Vhi,hVlo,hVh,hVB⟩ := volumeAmplitude_power P α R
  let R₁ := max (outerRadius A+1) (P.F.radius (P.start+T)+1)
  let cLo := scalarLimit α/2*Vlo^2
  let cHi := 2*scalarLimit α*Vhi^2
  have hS := scalarLimit_pos α
  have hClo : 0<cLo := mul_pos (by linarith) (sq_pos_of_pos hVlo)
  have hChi : cLo≤cHi := by
    unfold cLo cHi
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ hVlo.le hVh 2) (sq_nonneg _) (by linarith)
  refine ⟨R₁,cLo,cHi,le_max_left _ _,hClo,hChi,?_⟩
  intro Y hY
  have hsmall : Y∈shell (tailLogStart P) := by
    have hmono := (logRadius_strictMono P.monotoneRadius).monotoneOn (show (0:ℝ)∈Ici 0 from le_rfl) (show T∈Ici 0 from hT) hT
    -- The comparison starts from the actual radius at t = T, not an asymptotic proxy.
    have hR0 : P.F.radius P.start≤P.F.radius (P.start+T) := by
      change logRadius P.monotoneRadius 0≤logRadius P.monotoneRadius T at hmono
      unfold logRadius at hmono
      simp only [StablePiece.monotoneRadius,add_zero] at hmono
      exact (Real.log_le_log_iff (P.F.radius_pos _) (P.F.radius_pos _)).mp hmono
    change Real.exp (Real.log (P.F.radius (P.start+0)))<‖Y‖
    rw [add_zero,Real.exp_log (P.F.radius_pos _)]
    linarith [le_max_right (outerRadius A+1) (P.F.radius (P.start+T)+1),hY]
  let z:=Real.log ‖Y‖
  let t:=tailTime P z
  have hz := shell_log hsmall
  have ht : 0≤t := (tailTime_pos P hz).le
  have hr : 0<‖Y‖ := (Real.exp_pos _).trans hsmall
  have hRz := tailRadius_eq P hz
  change P.F.radius (P.start+t)=Real.exp z at hRz
  unfold z at hRz
  rw [Real.exp_log hr] at hRz
  have htT : T≤t := by
    by_contra! H
    have hh := logRadius_strictMono P.monotoneRadius ht hT H
    unfold logRadius at hh
    simp only [StablePiece.monotoneRadius] at hh
    rw [hRz] at hh
    have hContr := (Real.log_lt_log_iff hr (P.F.radius_pos _)).mp hh
    linarith [le_max_right (outerRadius A+1) (P.F.radius (P.start+T)+1),hY]
  obtain ⟨hv,hPi,hT',hρ,_⟩ := tailAreaValues P hF hA hA' hsmall
  let v := tailV P z
  let d:=targetSigma α
  have hv' : v=P.u₀*P.Y t 2/‖Y‖ := by
    unfold v tailV tailState z t
    rw [Real.exp_log hr]
  have hQ := hVB t ht
  rw [hRz] at hQ
  have hvr : v*‖Y‖^d=(P.u₀*P.Y t 2)*‖Y‖^(d-1) := by
    rw [hv',show ‖Y‖^d=‖Y‖^(d-1)*‖Y‖ by nth_rw 1 [show d=(d-1)+1 by ring]; rw [Real.rpow_add hr,Real.rpow_one]]
    field_simp [hr.ne']
  have hvrb : Vlo≤v*‖Y‖^d ∧ v*‖Y‖^d≤Vhi := by rw [hvr]; exact hQ
  have hV : 0<v*‖Y‖^d := hVlo.trans_le hvrb.1
  have hVs : Vlo^2≤(v*‖Y‖^d)^2 ∧ (v*‖Y‖^d)^2≤Vhi^2 :=
    ⟨pow_le_pow_left₀ hVlo.le hvrb.1 2,pow_le_pow_left₀ hV.le hvrb.2 2⟩
  have hFactor := hTB t htT
  let F:=(completeControl P).toProfile
  let f:= -2*(F.v (areaTime A Y))^2*F.P (areaTime A Y)*
    (F.P (areaTime A Y)*((F.T (areaTime A Y))^2-(F.rho (areaTime A Y))^2)-(F.T (areaTime A Y))^2)
  have hf : f=scalarFactor P (P.Y t)*v^2 := by
    unfold f scalarFactor
    rw [hv,hPi,hT',hρ,Real.sq_sqrt (by
      exact (lt_of_lt_of_le (by norm_num [minRad] : 0<minRad/4)
        (regularize_ge (by norm_num [minRad]) _)).le)]
    change _=2/P.u₀*((P.Y t 1)^2-1/P.u₀*((P.Y t 1)^2-StableSweep.regRad P.u₀ 0 (P.Y t 0) (P.Y t 1)))*(tailV P z)^2
    dsimp only [tailState,z,t]
    ring
  have hMul : f*‖Y‖^(2*d)=scalarFactor P (P.Y t)*(v*‖Y‖^d)^2 := by
    rw [hf,show 2*d=d+d by ring,Real.rpow_add hr,mul_pow]
    ring
  have hB₁ : cLo≤f*‖Y‖^(2*d) := by
    rw [hMul]
    exact mul_le_mul hFactor.1 hVs.1 (sq_nonneg _) (by linarith [hFactor.1,hS])
  have hB₂ : f*‖Y‖^(2*d)≤cHi := by
    rw [hMul]
    exact mul_le_mul hFactor.2 hVs.2 (sq_nonneg _) (by linarith [hS])
  change cLo*‖Y‖^(-(2*d))≤f∧f≤cHi*‖Y‖^(-(2*d))
  rw [Real.rpow_neg hr.le,←div_eq_mul_inv,←div_eq_mul_inv]
  exact ⟨(div_le_iff₀ (Real.rpow_pos_of_pos hr _)).2 hB₁,
    (le_div_iff₀ (Real.rpow_pos_of_pos hr _)).2 hB₂⟩


private theorem family_scalar_bounds (B : PuncturedBridgePackage3) {P Q : StablePiece}
    (α : Icc (0:ℝ) 1) (hU : Q.u₀=StableSweep.targetU α)
    (R : TailRates Q α) {L : ℝ} (hL : P.start+1<L)
    (hEq : ∀ t≤L,P.F.EqAt Q.F t)
    (hq : ∀ t≥P.start,(1/2:ℝ)<Q.F.p t) (hStart : P.start≤Q.start) :
    ∃ R₁ cLo cHi : ℝ,
      HasVacuumScalarCurvatureBoundsOnEnd3 (commonEnd B (A:=P.monotoneRadius) P.startPos)
        (familyAFData B P Q α R hL hEq hq hStart)
        (2*targetSigma α) R₁ cLo cHi := by
  let A : MonotoneRadius := ⟨Q.F,P.start,hq⟩
  let e := commonEndChart B P.monotoneRadius
  let c := variantChart B P Q hq
  let W := familyPatch B P Q hL hEq hq
  let D := W.data
  let F := (completeControl Q).toProfile
  obtain ⟨R₁,cLo,cHi,hR₁,hLo,hHi,hB⟩ := scalarPowerOnEnd Q α hU R (A:=A) rfl P.startPos hStart
  have hRad : outerRadius P.monotoneRadius=outerRadius A :=
    radial_agree_of_prefix hEq P.startPos.le (show P.start≤L by linarith)
  have hE : e.target=radialTarget A :=
    (commonEndChart_target B (A:=P.monotoneRadius) P.startPos).trans (equal_radialTargets hEq (show P.start≤L by linarith) hq)
  refine ⟨R₁,cLo,cHi,?_,?_,hLo,hHi,?_⟩
  · linarith [targetSigma_gt_two α]
  · change outerRadius P.monotoneRadius+1≤R₁
    rwa [hRad]
  · intro Y hY
    have hYT : Y∈radialTarget A := by
      change outerRadius A<‖Y‖
      linarith
    have hYt : Y∈e.target := hE.symm ▸ hYT
    let X := radialBackward A Y
    have hX0 : X≠0 := norm_pos_iff.mp (radialBackward_mem A hYT).1
    have hS : e.symm Y∈c.source := by
      rw [variantChart_source B hEq (by linarith) hq]
      exact e.map_target hYt
    have hXeq : c (e.symm Y)=X := by
      change radialBackward A (e (e.symm Y))=X
      rw [e.right_inv hYt]
    have hXt : X∈c.target := hXeq ▸ c.map_source hS
    have hsEq : c.symm X=e.symm Y := by
      rw [←hXeq,c.left_inv hS]
    have hChart := native_chart_values W hXt
    obtain ⟨b,hG,hScalar⟩ := native_scalar_from_profile D c W.cAtlas F hXt hX0 hChart.1 hChart.2
    have hTau : tau X=areaTime A Y := areaTime_tau A hYT
    rw [hTau] at hScalar
    obtain ⟨hLower,hUpper⟩ := hB Y hY
    change ∃ b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ,Vec3) (e.symm Y)))) ℝ
        (TangentSpace 𝓘(ℝ,Vec3) (e.symm Y)),
      (∀ i j,D.metric.form (e.symm Y) (b i) (b j)=if i=j then 1 else 0) ∧
      cLo*‖Y‖^(-(2*targetSigma α))≤
        (∑ i,∑ j,(D.second (e.symm Y) (b i) (b j))^2)-
          (D.metric.meanCurvature D.second (e.symm Y))^2 ∧
      (∑ i,∑ j,(D.second (e.symm Y) (b i) (b j))^2)-
        (D.metric.meanCurvature D.second (e.symm Y))^2≤cHi*‖Y‖^(-(2*targetSigma α))
    rw [←hsEq]
    exact ⟨b,hG,hLower.trans_eq hScalar.symm,hScalar.trans_le hUpper⟩

end CurvatureAsymptotics

namespace Assembly

open EntranceReconstruction ControlConstruction CompleteCollar AreaSymbols CurvatureAsymptotics

private theorem stableTarget (α : Icc (0:ℝ) 1) : ∃ P : StablePiece,P.u₀=StableSweep.targetU α := by
  obtain ⟨E⟩ := exists_entrance_prefix
  obtain ⟨P⟩ := exists_stopped_tail E
  have hu := StableSweep.targetU_mem α
  have hPos : 0<StableSweep.targetU α := by
    unfold StableSweep.targetU
    exact one_div_pos.mpr (by linarith [(targetPi_bounds α).1])
  obtain ⟨Q,hQ,_,_,_,_⟩ := sweep_tail P (StableSweep.targetU α) 0 hPos hu.2
  exact ⟨Q,hQ⟩

private theorem family_of_compact (B : PuncturedBridgePackage3) (P : StablePiece)
    (α₀ : Icc (0:ℝ) 1) (R₀ : TailRates P α₀)
    (C : Set B.space.S) (hC : IsCompact C) :
    ∃ (family : Icc (0:ℝ) 1→AsymptoticallyFlatVacuumData3 (commonEnd B (A:=P.monotoneRadius) P.startPos))
      (expFn R_fn cLoFn cHiFn : Icc (0:ℝ) 1→ℝ),
      StrictMono expFn ∧
      (∀ α, family α∈protectedFiber3 _ C (baseAFData B P α₀ R₀)) ∧
      (∀ α,HasVacuumScalarCurvatureBoundsOnEnd3 _ (family α) (expFn α) (R_fn α) (cLoFn α) (cHiFn α)) := by
  classical
  obtain ⟨L,hL,hCU⟩ := exists_protect_cut B P C hC
  have hForall (α : Icc (0:ℝ) 1) :
      ∃ Q : StablePiece, Q.u₀=StableSweep.targetU α∧P.start≤Q.start∧
        (∀ t≤L,P.F.EqAt Q.F t)∧(∀ t≥P.start,(1/2:ℝ)<Q.F.p t) := by
    have hu := StableSweep.targetU_mem α
    have hPos : 0<StableSweep.targetU α := by
      unfold StableSweep.targetU
      exact one_div_pos.mpr (by linarith [(targetPi_bounds α).1])
    obtain ⟨Q,hQ,_,hLQ,hEq,hq⟩ := sweep_tail P (StableSweep.targetU α) L hPos hu.2
    exact ⟨Q,hQ,by linarith,hEq,hq⟩
  choose Q hQ hStart hEq hq using hForall
  have hRates (α : Icc (0:ℝ) 1) : Nonempty (TailRates (Q α) α) := tail_rates (Q α) α (hQ α)
  let R : (α:Icc (0:ℝ) 1)→TailRates (Q α) α := fun α=>Classical.choice (hRates α)
  let family := fun α=>familyAFData B P (Q α) α (R α) hL (hEq α) (hq α) (hStart α)
  have hp (α : Icc (0:ℝ) 1) : family α∈protectedFiber3 _ C (baseAFData B P α₀ R₀) := by
    refine ⟨?_,?_⟩
    · intro s hs
      exact ((familyPatch B P (Q α) hL (hEq α) (hq α)).preserve (hCU hs)).1
    · intro s hs
      exact ((familyPatch B P (Q α) hL (hEq α) (hq α)).preserve (hCU hs)).2
  have hB (α : Icc (0:ℝ) 1) :
      ∃ R₁ cLo cHi,HasVacuumScalarCurvatureBoundsOnEnd3 _ (family α) (2*targetSigma α) R₁ cLo cHi :=
    family_scalar_bounds B α (hQ α) (R α) hL (hEq α) (hq α) (hStart α)
  choose R_fn cLoFn cHiFn hBounds using hB
  exact ⟨family,fun α=>2*targetSigma α,R_fn,cLoFn,cHiFn,
    fun a b hab=>mul_lt_mul_of_pos_left (targetSigma_strictMono hab) (by norm_num),hp,hBounds⟩

private def exteriorPackage (B : PuncturedBridgePackage3) : ExteriorFamilyPackage3 B := by
  let α₀ : Icc (0:ℝ) 1 := ⟨0,by norm_num⟩
  let P := Classical.choose (stableTarget α₀)
  have hU : P.u₀=StableSweep.targetU α₀ := Classical.choose_spec (stableTarget α₀)
  let R := Classical.choice (tail_rates P α₀ hU)
  refine {
    E:=commonEnd B (A:=P.monotoneRadius) P.startPos
    hEnds:=rfl
    D₀:=baseAFData B P α₀ R
    hD₀_on_K₀_met:=fun s hs=>(baseData_preserves B P hs).1
    hD₀_on_K₀_sec:=fun s hs=>(baseData_preserves B P hs).2
    familyOfCompact:=fun C hC _=>family_of_compact B P α₀ R C hC }

theorem exteriorPackage_nonempty (B : PuncturedBridgePackage3) : Nonempty (ExteriorFamilyPackage3 B) := ⟨exteriorPackage B⟩

end Assembly

end ExteriorODE

/-- The exterior package for the frozen punctured-bridge interface:
unconditional smooth polynomial vacuum exterior data, one fixed area-radius
end, automatic completeness from full symbol order decay, and a strictly
monotone continuum of positive scalar-curvature decay exponents preserving
every prescribed compact core. -/
def exteriorFamilyOfBridge3 (B : PuncturedBridgePackage3) : ExteriorFamilyPackage3 B :=
  Classical.choice (ExteriorODE.Assembly.exteriorPackage_nonempty B)


end TruthMines.Results.CompactPastVacuumCauchyHorizon
