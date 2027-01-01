/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.ConductivityEstimates
public import TruthMines.Core.Analysis.FlatTaylor
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Connected.Clopen

/-! # Strong unique continuation for smooth scalar conductivity equations

If a scalar smooth solution of div(a grad u)=0 with smooth positive
coefficient a has a flat centered jet at an interior point, the solution
is constant on its connected domain. This is the isotropic smooth-coefficient case of the frequency
method of Garofalo--Lin (1986, Theorem 1.2(i) and §3, via Theorem 2.1 in §2): the frequency is bounded at small
radii, giving finite power lower bounds for the true height, whereas a
vanishing Taylor jet gives arbitrarily high power upper bounds.

The ball proof uses globally smooth extensions only as a local device.
The final result assumes regularity and positivity solely on the given
open domain.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal ContDiff
namespace TruthMines.Core.Analysis.EllipticRegularity.Frequency

open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.MeasureTheory.SphereMeasure
variable {n : ℕ}

private theorem ray_iteratedDeriv {u : E n → ℝ} (hu : ContDiff ℝ ∞ u)
    (v : E n) (m : ℕ) (r : ℝ) :
    iteratedDeriv m (fun t : ℝ => u (t • v)) r =
      iteratedFDeriv ℝ m u (r • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] E n := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have h := L.iteratedFDeriv_comp_right hu r (i:=m) (by simp)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have he : (fun t : ℝ => u (t • v)) = u ∘ L := by
    funext t
    simp [L]
  rw [he,h]
  simp [L,ContinuousMultilinearMap.compContinuousLinearMap_apply]

/-- Uniform Taylor bound on every unit radial direction when the jets
through order k vanish at the origin. -/
theorem uniform_ray_power_upper_of_jets {u : E n → ℝ} (hu : ContDiff ℝ ∞ u)
    {R : ℝ} (hR : 0 < R) (k : ℕ) (hflat : ∀ j ≤ k, iteratedFDeriv ℝ j u 0 = 0) :
    ∃ C ≥ 0, ∀ r ∈ Icc (0:ℝ) R, ∀ w : UnitSphere n, |u (r • (w:E n))| ≤ C*r^(k+1) := by
  have hc := hu.continuous_iteratedFDeriv (m:=k+1) (by simp)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E n) R).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun r hr w => ?_⟩
  let v : E n := w
  have hv : ‖v‖ = 1 := unitSphere_norm w
  have hcu : ContDiff ℝ (k+1:ℕ) (fun t : ℝ => u (t • v)) :=
    (hu.comp (contDiff_id.smul contDiff_const)).of_le (by simp)
  have hzero j (hj : j ≤ k) : iteratedDeriv j (fun t : ℝ => u (t • v)) 0 = 0 := by
    rw [ray_iteratedDeriv hu,zero_smul,hflat j hj]
    rfl
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) R) : ‖iteratedDeriv (k+1) (fun s : ℝ => u (s • v)) t‖ ≤ max M 0 := by
    rw [ray_iteratedDeriv hu]
    have hop := (iteratedFDeriv ℝ (k+1) u (t • v)).le_opNorm (fun _ => v)
    simp only [hv,Finset.prod_const_one,mul_one] at hop
    exact hop.trans ((hM _ (smul_unitSphere_mem_closedBall w ht.1 ht.2)).trans (le_max_left _ _))
  exact TruthMines.Core.Analysis.FlatTaylor.norm_le_mul_pow_of_zero_jets hR
    (le_max_right _ _) hcu hr hzero hb

/-- Uniform Taylor bound on every unit radial direction at a flat point. -/
theorem uniform_ray_power_upper {u : E n → ℝ} (hu : ContDiff ℝ ∞ u)
    (hflat : ∀ j : ℕ, iteratedFDeriv ℝ j u 0 = 0) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ∃ C ≥ 0, ∀ r ∈ Icc (0:ℝ) R, ∀ w : UnitSphere n, |u (r • (w:E n))| ≤ C*r^(k+1) :=
  uniform_ray_power_upper_of_jets hu hR k (fun j _ => hflat j)

theorem conductivity_height_flat_upper {a u : E n → ℝ} (ha : ContDiff ℝ ∞ a)
    (hu : ContDiff ℝ ∞ u) (hflat : ∀ j : ℕ, iteratedFDeriv ℝ j u 0 = 0) :
    ∀ m : ℕ, ∃ δ > 0, ∃ A ≥ 0, ∀ r ∈ Ioc 0 δ, conductivityHeight a u r ≤ A*r^m := by
  intro m
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E n) 1).exists_bound_of_continuousOn ha.continuous.continuousOn
  obtain ⟨C,hC,hb⟩ := uniform_ray_power_upper hu hflat (R:=1) (by norm_num) m
  let A := (surfaceMeasure n).real univ * (max M 0 * C^2)
  refine ⟨1,by norm_num,A,by unfold A; positivity,fun r hr => ?_⟩
  unfold conductivityHeight sphereIntegral
  have hc : Continuous (fun w : UnitSphere n => a (r • (w:E n))*u (r • (w:E n))^2) :=
    (radial_continuous ha.continuous r).mul ((radial_continuous hu.continuous r).pow 2)
  have hle : ∀ w : UnitSphere n, a (r • (w:E n))*u (r • (w:E n))^2 ≤
      max M 0*C^2*r^m := by
    intro w
    have hx := smul_unitSphere_mem_closedBall w hr.1.le hr.2
    have ha' : a (r • (w:E n)) ≤ max M 0 :=
      (le_abs_self _).trans ((hM _ hx).trans (le_max_left _ _))
    have hu' := hb r ⟨hr.1.le,hr.2⟩ w
    have hp : r^(m+1) ≤ r^m := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr.1.le _) hr.2
    have hp' : r^(m+1) ≤ 1 := (pow_le_one₀ hr.1.le hr.2)
    have hs : u (r • (w:E n))^2 ≤ C^2*r^m := by
      have huv := calc
        |u (r • (w:E n))|^2 ≤ (C*r^(m+1))^2 := by
          exact pow_le_pow_left₀ (abs_nonneg _) hu' 2
        _ = C^2*(r^(m+1)*r^(m+1)) := by ring
        _ ≤ C^2*r^m := mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_right (pow_nonneg hr.1.le _) hp').trans hp) (sq_nonneg _)
      simpa [sq_abs] using huv
    calc
      a (r • (w:E n))*u (r • (w:E n))^2 ≤ max M 0 * u (r • (w:E n))^2 :=
        mul_le_mul_of_nonneg_right ha' (sq_nonneg _)
      _ ≤ max M 0*(C^2*r^m) := mul_le_mul_of_nonneg_left hs (le_max_right _ _)
      _ = _ := by ring
  have hi := integral_mono (sphere_integrable hc)
    (integrable_const (μ:=surfaceMeasure n) (max M 0*C^2*r^m)) hle
  rw [integral_const,smul_eq_mul] at hi
  convert hi using 1
  unfold A
  ring

/-- A flat solution at the origin is identically zero on a neighborhood.
All PDE and positivity assumptions concern only the indicated ball. -/
theorem conductivity_locally_zero_at_origin (hn : 2 ≤ n) {a u : E n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) {R : ℝ} (hR : 0 < R)
    (hpos : ∀ x ∈ closedBall (0:E n) R, 0 < a x)
    (hpde : ∀ x ∈ ball (0:E n) R, conductivityDiv a u x = 0)
    (hflat : ∀ j : ℕ, iteratedFDeriv ℝ j u 0 = 0) :
    u =ᶠ[𝓝 (0:E n)] 0 := by
  have h0 : u 0 = 0 := by
    have h := congrArg (fun A : (E n) [×0]→L[ℝ] ℝ => A (fun i => Fin.elim0 i)) (hflat 0)
    simpa [iteratedFDeriv_zero_apply] using h
  by_contra hnz
  have hnc : ∀ r ∈ Ioo (0:ℝ) R, ∃ x ∈ ball (0:E n) r, u x ≠ u 0 := by
    intro r hr
    by_contra! hz
    apply hnz
    filter_upwards [ball_mem_nhds (0:E n) hr.1] with x hx
    exact (hz x hx).trans h0
  obtain ⟨r₀,hr₀,k,d,hd,hl⟩ := conductivity_height_power_lower hn ha hu hR hpos hpde hnc
  exact not_flat_of_height_power_lower hr₀.1 hd hl (conductivity_height_flat_upper ha hu hflat)

/-- Local equality of both inputs preserves the true differential operator. -/
theorem conductivityDiv_congr_of_eventuallyEq {a a' u u' : E n → ℝ} {p : E n}
    (ha : a =ᶠ[𝓝 p] a') (hu : u =ᶠ[𝓝 p] u') :
    conductivityDiv a u p = conductivityDiv a' u' p := by
  unfold conductivityDiv
  apply Finset.sum_congr rfl
  intro i _
  have hdu : partialDeriv i u =ᶠ[𝓝 p] partialDeriv i u' :=
    hu.fderiv (𝕜:=ℝ) |>.mono (fun x hx => congrArg (fun L : E n →L[ℝ] ℝ => L (stdBasis i)) hx)
  exact congrArg (fun L : E n →L[ℝ] ℝ => L (stdBasis i))
    ((ha.mul hdu).fderiv_eq (𝕜:=ℝ))

theorem conductivityDiv_translate (a u : E n → ℝ) (p x : E n) :
    conductivityDiv (fun y => a (p+y)) (fun y => u (p+y)) x = conductivityDiv a u (p+x) := by
  have h i : partialDeriv i (fun y => u (p+y)) = fun y => partialDeriv i u (p+y) := by
    funext y
    simp [partialDeriv,fderiv_comp_add_left]
  unfold conductivityDiv
  simp_rw [h]
  apply Finset.sum_congr rfl
  intro i _
  unfold partialDeriv
  change fderiv ℝ (fun y => (fun z => a z * fderiv ℝ u z (stdBasis i)) (p+y)) x (stdBasis i) = _
  exact congrArg (fun L : E n →L[ℝ] ℝ => L (stdBasis i))
    (fderiv_comp_add_left (𝕜:=ℝ) (f:=fun z => a z * fderiv ℝ u z (stdBasis i)) (x:=x) p)

theorem conductivityDiv_sub_const (a u : E n → ℝ) (c : ℝ) :
    conductivityDiv a (fun y => u y-c) = conductivityDiv a u := by
  have h i : partialDeriv i (fun y => u y-c) = partialDeriv i u := by
    funext y
    simp [partialDeriv,fderiv_sub_const]
  funext x
  simp [conductivityDiv,h]

/-- A locally smooth scalar germ has a globally smooth extension agreeing near the base point. -/
theorem smooth_local_extension {U : Set (E n)} (hU : IsOpen U) {p : E n}
    (hp : p∈U) {u : E n → ℝ} (hu : ContDiffOn ℝ ∞ u U) :
    ∃ v : E n → ℝ, ContDiff ℝ ∞ v ∧ v =ᶠ[𝓝 p] u := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU p hp
  let χ : ContDiffBump p := ⟨r/4,r/2,by positivity,by linarith⟩
  let v (x : E n) := χ x*u x
  refine ⟨v,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x∈U
    · exact χ.contDiffAt.mul (hu.contDiffAt (hU.mem_nhds hx))
    · have hnot : x∉tsupport χ := by
        rw [χ.tsupport_eq]
        exact fun h => hx (hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp h).trans_lt (by dsimp [χ]; linarith))))
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      have ho : IsOpen (tsupport (χ : E n → ℝ))ᶜ := isClosed_closure.isOpen_compl
      filter_upwards [ho.mem_nhds hnot] with y hy
      have hχ : χ y = 0 := by
        by_contra hne
        exact hy (subset_tsupport (χ : E n → ℝ) hne)
      simp [v,hχ]
  · filter_upwards [χ.eventuallyEq_one] with x hx
    simp [v,hx]

/-- Local strong continuation on an arbitrary open domain with no global
smoothness or global positivity requirement. -/
theorem conductivity_locally_zero (hn : 2 ≤ n) {U : Set (E n)} (hU : IsOpen U)
    {a u : E n → ℝ} (ha : ContDiffOn ℝ ∞ a U) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ x∈U, 0 < a x) (hpde : ∀ x∈U, conductivityDiv a u x = 0)
    {p : E n} (hp : p∈U) (hflat : ∀ j : ℕ, iteratedFDeriv ℝ j u p = 0) :
    u =ᶠ[𝓝 p] 0 := by
  obtain ⟨A,hA,hAe⟩ := smooth_local_extension hU hp ha
  obtain ⟨V,hV,hVe⟩ := smooth_local_extension hU hp hu
  have he : {x | A x = a x ∧ V x = u x ∧ x ∈ U} ∈ 𝓝 p :=
    hAe.and (hVe.and (hU.mem_nhds hp))
  obtain ⟨S,hS,hSe⟩ := Metric.mem_nhds_iff.mp he
  let R := S/2
  have hR : 0 < R := by dsimp [R]; positivity
  have hAp : ∀ x ∈ closedBall (0:E n) R, 0 < A (p+x) := by
    intro x hx
    have hb : p+x ∈ ball p S := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
      have hn : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
      dsimp [R] at hn
      linarith
    obtain ⟨heA,_,hU'⟩ := hSe hb
    rw [heA]
    exact hpos _ hU'
  have hVp : ∀ x∈ball (0:E n) R,
      conductivityDiv (fun y => A (p+y)) (fun y => V (p+y)) x = 0 := by
    intro x hx
    rw [conductivityDiv_translate]
    have hb : p+x ∈ ball p S := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
      have hn : ‖x‖ < R := by simpa [Metric.mem_ball,dist_zero_right] using hx
      dsimp [R] at hn
      linarith
    have hea : A =ᶠ[𝓝 (p+x)] a :=
      mem_of_superset (isOpen_ball.mem_nhds hb) fun y hy => (hSe hy).1
    have hev : V =ᶠ[𝓝 (p+x)] u :=
      mem_of_superset (isOpen_ball.mem_nhds hb) fun y hy => (hSe hy).2.1
    rw [conductivityDiv_congr_of_eventuallyEq hea hev]
    exact hpde _ (hSe hb).2.2
  have hf : ∀ j : ℕ, iteratedFDeriv ℝ j (fun y => V (p+y)) 0 = 0 := by
    intro j
    rw [iteratedFDeriv_comp_add_left,add_zero,
      (hVe.iteratedFDeriv ℝ j).eq_of_nhds,hflat j]
  have hz := conductivity_locally_zero_at_origin hn
    (hA.comp (contDiff_const.add contDiff_id))
    (hV.comp (contDiff_const.add contDiff_id)) hR hAp hVp hf
  have ht : Tendsto (fun x : E n => x-p) (𝓝 p) (𝓝 0) := by
    have hc : Continuous (fun x : E n => x-p) := continuous_id.sub continuous_const
    simpa only [sub_self] using hc.continuousAt (x:=p).tendsto
  have hz' : V =ᶠ[𝓝 p] 0 := by
    filter_upwards [ht.eventually hz] with y hy
    simpa [add_comm p,sub_add_cancel] using hy
  exact hVe.symm.trans hz'

/-- Strong unique continuation for the actual scalar equation
div(a grad u)=0 on an open preconnected Euclidean domain. This formulation
uses vanishing of the entire native Fréchet Taylor jet, hence does not
postulate any frequency or continuation property of the solution. -/
theorem conductivity_strong_unique_continuation (hn : 2 ≤ n) {U : Set (E n)} (hU : IsOpen U)
    (hconn : IsPreconnected U) {a u : E n → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ x∈U, 0 < a x) (hpde : ∀ x∈U, conductivityDiv a u x = 0)
    {p : E n} (hp : p∈U)
    (hflat : ∀ j : ℕ, iteratedFDeriv ℝ j (fun x => u x-u p) p = 0) :
    ∀ q∈U, u q = u p := by
  let v : E n → ℝ := fun x => u x-u p
  have hv : ContDiffOn ℝ ∞ v U := hu.sub contDiffOn_const
  have hpd : ∀ x∈U, conductivityDiv a v x = 0 := by
    unfold v
    rw [conductivityDiv_sub_const]
    exact hpde
  let F : Set U := {x | ∀ j : ℕ, iteratedFDeriv ℝ j v x = 0}
  have hclosed : IsClosed F := by
    have he : F = ⋂ j : ℕ, {x : U | iteratedFDeriv ℝ j v x = 0} := by
      ext x; simp [F]
    rw [he]
    apply isClosed_iInter
    intro j
    apply isClosed_eq _ continuous_const
    have hc := hv.continuousOn_iteratedFDerivWithin (m:=j) (by simp) hU.uniqueDiffOn
    apply continuousOn_iff_continuous_domRestrict.mp
    apply hc.congr
    intro x hx
    exact (iteratedFDerivWithin_of_isOpen (𝕜:=ℝ) (f:=v) j hU hx).symm
  have hopen : IsOpen F := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hh := conductivity_locally_zero hn hU ha hv hpos hpd x.property hx
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hh
    have hm : {y : U | (y:E n) ∈ ball (x:E n) r} ∈ 𝓝 x :=
      (isOpen_ball.preimage continuous_subtype_val).mem_nhds (mem_ball_self hr)
    apply mem_of_superset hm
    intro y hy j
    have hzero : v =ᶠ[𝓝 (y:E n)] 0 :=
      mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz => hb hz
    rw [(hzero.iteratedFDeriv ℝ j).eq_of_nhds]
    simp
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hconn
  have hne : F.Nonempty := ⟨⟨p,hp⟩,hflat⟩
  have hF : F = univ := IsClopen.eq_univ ⟨hclosed,hopen⟩ hne
  intro q hq
  have hq' : (⟨q,hq⟩ : U) ∈ F := by rw [hF]; trivial
  have hz := hq' 0
  have hh := congrArg (fun A : (E n) [×0]→L[ℝ] ℝ => A (fun i => Fin.elim0 i)) hz
  simpa [iteratedFDeriv_zero_apply,v,sub_eq_zero] using hh

/-- A nonconstant smooth solution has a finite nonzero Taylor derivative
of its centered value at every interior point. -/
theorem conductivity_finite_order (hn : 2 ≤ n) {U : Set (E n)} (hU : IsOpen U)
    (hconn : IsPreconnected U) {a u : E n → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ x∈U, 0 < a x) (hpde : ∀ x∈U, conductivityDiv a u x = 0)
    {p : E n} (hp : p∈U) (hnc : ∃ q∈U, u q ≠ u p) :
    ∃ j : ℕ, iteratedFDeriv ℝ j (fun x => u x-u p) p ≠ 0 := by
  by_contra! h
  obtain ⟨q,hq,hq'⟩ := hnc
  exact hq' (conductivity_strong_unique_continuation hn hU hconn ha hu hpos hpde hp h q hq)

end TruthMines.Core.Analysis.EllipticRegularity.Frequency
end
