/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakSchauderHolder
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakSchauderUniqueness
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.EuclideanResolvent

/-! # Local Schauder regularity from the actual weak Poisson equation

A smooth cutoff of a locally C¹ function gives a global C¹ field.
Its true shifted weak equation has a bounded Hölder right hand side
when the local source and first derivative are Hölder. The adopted
whole-space Euclidean Schauder resolvent solves that equation in the
actual bounded C² Hölder space. Weak bounded uniqueness identifies
this solution with the cutoff, and hence with the original function
on the interior ball.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.EllipticRegularity.Schauder
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem exists_C1_disk_extension {u:Plane→ℝ} {c:Plane} {r R:ℝ}
    (hr:0<r) (hrR:r<R) (hu:ContDiffOn ℝ 1 u (ball c R)) :
    ∃ a:Plane→ℝ,ContDiff ℝ 1 a∧EqOn a u (closedBall c r) := by
  let η : ContDiffBump c := ⟨r,(r+R)/2,hr,by linarith⟩
  let a (x:Plane) := η x*u x
  have he : EqOn a u (closedBall c r) := by
    intro x hx
    simp [a,η.one_of_mem_closedBall (show x∈closedBall c η.rIn from hx)]
  refine ⟨a,?_,he⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ball c R
  · exact η.contDiffAt.mul (hu.contDiffAt (isOpen_ball.mem_nhds hx))
  · have hn : x∉tsupport η := by
      rw [η.tsupport_eq]
      exact fun h=>hx (mem_ball.mpr ((mem_closedBall.mp h).trans_lt (by dsimp [η]; linarith)))
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    simp [a,image_eq_zero_of_notMem_tsupport hy]

private theorem integral_shifted_strong {U g:Plane→ℝ}
    (hU:ContDiff ℝ 2 U) (hg:∀ x,U x-Laplacian.laplacian U x=g x)
    (φ:Plane→ℝ) (hφ:IsSmoothTestOn (univ:Set Plane) φ) :
    (∫ x,U x*(φ x-Laplacian.laplacian φ x))=∫ x,g x*φ x := by
  have φ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by simp)
  have h₁ : Integrable (fun x=>U x*φ x) :=
    (hU.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  have h₂ : Integrable (fun x=>U x*Laplacian.laplacian φ x) :=
    (hU.continuous.mul (weakSchauder_laplacian_continuous φ2)).integrable_of_hasCompactSupport
      (weakSchauder_laplacian_compact hφ.2.1).mul_left
  have h₃ : Integrable (fun x=>Laplacian.laplacian U x*φ x) :=
    ((weakSchauder_laplacian_continuous hU).mul hφ.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  simp_rw [mul_sub]
  rw [integral_sub h₁ h₂,weakSchauder_integral_green_second hU φ2 hφ.2.1,←integral_sub h₁ h₃]
  apply integral_congr_ae
  filter_upwards with x
  rw [←sub_mul,hg x]

/-- The actual local weak-to-classical Schauder theorem. A C¹ function
with a local Hölder first derivative and local Hölder source, solving
Poisson's equation against genuine smooth compact tests on the outer
disk, agrees on the inner disk with a native bounded Holder C² member
whose actual Laplacian is the source there. -/
theorem local_weak_poisson_schauder {α Cf Cd:ℝ≥0} (hα:0<α) (hα₁:α<1)
    {R:ℝ} (hR:0<R) (c:Plane) (u f:Plane→ℝ)
    (hu:ContDiffOn ℝ 1 u (ball c (2*R)))
    (hf:HolderOnWith Cf α f (closedBall c (3*R/2)))
    (hdu:HolderOnWith Cd α (fderiv ℝ u) (closedBall c (3*R/2)))
    (hweak:∀ φ,IsSmoothTestOn (ball c (2*R)) φ→
      (∫ x,u x*Laplacian.laplacian φ x)=∫ x,f x*φ x) :
    ∃ U:BoundedHolder Plane ℝ 2 α, EqOn (U:Plane→ℝ) u (ball c R)∧
      ∀ x∈ball c R,Laplacian.laplacian (U:Plane→ℝ) x=f x := by
  obtain ⟨a,ha,hea⟩ := exists_C1_disk_extension
    (by positivity : 0<7*R/4) (by linarith : 7*R/4<2*R) hu
  let b : ContDiffBump c := ⟨R,5*R/4,hR,by linarith⟩
  let χ : Plane→ℝ := b
  have hχ : ContDiff ℝ ∞ χ := b.contDiff
  have hs : tsupport χ⊆closedBall c (5*R/4) := by
    change tsupport b⊆_
    rw [b.tsupport_eq]
  have hdea (x:Plane) (hx:x∈closedBall c (3*R/2)) : fderiv ℝ a x=fderiv ℝ u x := by
    have hxin : x∈ball c (7*R/4) := closedBall_subset_ball (by linarith) hx
    have e : a=ᶠ[𝓝 x] u := by
      filter_upwards [isOpen_ball.mem_nhds hxin] with y hy
      exact hea (ball_subset_closedBall hy)
    exact e.fderiv_eq
  have hda : HolderOnWith Cd α (fderiv ℝ a) (closedBall c (3*R/2)) := by
    intro x hx y hy
    rw [hdea x hx,hdea y hy]
    exact hdu x hx y hy
  obtain ⟨hfχ,hg⟩ := weakSchauder_cutoff_rhs_holder hα hα₁.le
    (by linarith : 5*R/4<3*R/2) hχ ha hs hf hda
  have hwext (φ:Plane→ℝ) (hφ:IsSmoothTestOn (univ:Set Plane) φ) :
      (∫ x,a x*Laplacian.laplacian (fun y=>χ y*φ y) x)=∫ x,(χ x*f x)*φ x := by
    let ψ (y:Plane) := χ y*φ y
    have hsup : tsupport ψ⊆closedBall c (5*R/4) :=
      (tsupport_mul_subset_left (f:=χ) (g:=φ)).trans hs
    have ht : IsSmoothTestOn (ball c (2*R)) ψ :=
      ⟨hχ.mul hφ.1,hφ.2.1.mul_left,hsup.trans (closedBall_subset_ball (by linarith))⟩
    have h := hweak ψ ht
    have e : (∫ x,a x*Laplacian.laplacian ψ x)=∫ x,u x*Laplacian.laplacian ψ x := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx:x∈closedBall c (7*R/4)
      · rw [hea hx]
      · have hzero : Laplacian.laplacian ψ x=0 :=
          image_eq_zero_of_notMem_tsupport (fun hm=>hx (closedBall_subset_closedBall (by linarith)
            (hsup (weakSchauder_laplacian_tsupport_subset ψ hm))))
        rw [hzero,mul_zero,mul_zero]
    rw [←e] at h
    simpa [ψ,mul_left_comm,mul_comm,mul_assoc] using h
  let g := weakSchauderCutoffRhs χ a f
  let G : BoundedHolder Plane ℝ 0 α := BoundedHolder.ofFun g hg
  let e := euclideanSchauderEquiv (E:=Plane) (F:=ℝ) (m:=0) (lam:=1) one_pos hα hα₁
  let U : BoundedHolder Plane ℝ 2 α := e.symm G
  have hU : ContDiff ℝ 2 (U:Plane→ℝ) := U.contDiff
  have hEq (x:Plane) : U x-Laplacian.laplacian (U:Plane→ℝ) x=g x := by
    have H := congrArg (fun A:BoundedHolder Plane ℝ 0 α=>A x) (e.apply_symm_apply G)
    change e U x=G x at H
    rw [show e U x=(1:ℝ) • U x-Laplacian.laplacian (U:Plane→ℝ) x from
      euclideanSchauderEquiv_apply one_pos hα hα₁ U x,one_smul] at H
    simpa [G] using H
  let W (x:Plane) := χ x*a x-U x
  have hW : Continuous W := (hχ.continuous.mul ha.continuous).sub hU.continuous
  have hcχ : HasCompactSupport χ :=
    (isCompact_closedBall c (5*R/4)).of_isClosed_subset isClosed_closure hs
  obtain ⟨B,hB⟩ := (hcχ.mul_right (f':=a)).exists_bound_of_continuous (hχ.continuous.mul ha.continuous)
  have hBw (x:Plane) : |W x|≤max B 0+‖U‖ := by
    have H := hB x
    change ‖χ x*a x‖≤B at H
    rw [Real.norm_eq_abs] at H
    change |χ x*a x-U x|≤max B 0+‖U‖
    have hU' := U.norm_apply_le x
    rw [Real.norm_eq_abs] at hU'
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (H.trans (le_max_left B 0)) hU'
  have hWweak (φ:Plane→ℝ) (hφ:IsSmoothTestOn (univ:Set Plane) φ) :
      (∫ x,W x*(φ x-Laplacian.laplacian φ x))=0 := by
    have H := weakSchauder_cutoff_identity ha hχ hfχ hwext φ hφ
    have H' := integral_shifted_strong hU hEq φ hφ
    have hc : Continuous (fun x=>φ x-Laplacian.laplacian φ x) :=
      hφ.continuous.sub (weakSchauder_laplacian_continuous (hφ.1.of_le (by simp)))
    have hcs : HasCompactSupport (fun x=>φ x-Laplacian.laplacian φ x) :=
      hφ.2.1.sub (weakSchauder_laplacian_compact hφ.2.1)
    have hi : Integrable (fun x=>(χ x*a x)*(φ x-Laplacian.laplacian φ x)) :=
      ((hχ.continuous.mul ha.continuous).mul hc).integrable_of_hasCompactSupport hcs.mul_left
    have hj : Integrable (fun x=>U x*(φ x-Laplacian.laplacian φ x)) :=
      (hU.continuous.mul hc).integrable_of_hasCompactSupport hcs.mul_left
    simp_rw [W,sub_mul]
    rw [integral_sub hi hj,H,H',sub_self]
  have hzero (x:Plane) : W x=0 := bounded_weak_shifted_poisson_zero hW
    (by positivity) hBw hWweak x
  have heU (x:Plane) (hx:x∈ball c R) : U x=u x := by
    have hχ1 : χ x=1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
    have ha' := hea (closedBall_subset_closedBall (by linarith : R≤7*R/4) (ball_subset_closedBall hx))
    have H := hzero x
    dsimp [W] at H
    rw [hχ1,one_mul,ha'] at H
    linarith
  refine ⟨U,heU,?_⟩
  intro x hx
  have hχn : χ=ᶠ[𝓝 x](fun _=>1) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact b.one_of_mem_closedBall (ball_subset_closedBall hy)
  have hχ1 := hχn.eq_of_nhds
  have hdχ (i:Fin 2) : partialDeriv i χ x=0 := by
    unfold partialDeriv
    rw [hχn.fderiv_eq]; simp
  have hΔχ : Laplacian.laplacian χ x=0 := by
    rw [(InnerProductSpace.laplacian_congr_nhds hχn).eq_of_nhds]; simp
  have H := hEq x
  have ha' := hea (closedBall_subset_closedBall (by linarith : R≤7*R/4) (ball_subset_closedBall hx))
  simp [g,weakSchauderCutoffRhs,hχ1,hdχ,hΔχ,ha',heU x hx] at H
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
