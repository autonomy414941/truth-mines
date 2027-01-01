/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakSchauderGreen
public import TruthMines.Core.Analysis.HolderSpaces.Inclusion

/-! # Genuine bounded Hölder data after localization

A compactly supported Hölder expression on a slightly larger disk
extends by its actual zero values to a global bounded Hölder function.
The positive distance to the outer boundary controls pairs straddling
the localization disk. The cutoff right hand side uses the actual
function, first derivatives, and smooth cutoff derivatives.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private def LocalControl (α:ℝ≥0) (K:Set Plane) (u:Plane→ℝ) : Prop :=
  ∃ C:ℝ,0≤C∧(∀x∈K,|u x|≤C)∧
    ∀x∈K,∀y∈K,|u x-u y|≤C*(dist x y)^(α:ℝ)

private theorem control_holder {α C:ℝ≥0} {K:Set Plane} {u:Plane→ℝ}
    (hα:0<α) (hK:IsCompact K) (hu:HolderOnWith C α u K) : LocalControl α K u := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hu.continuousOn hα)
  refine ⟨max B C,(C.coe_nonneg.trans (le_max_right _ _)),?_,?_⟩
  · intro x hx
    exact (by simpa [Real.norm_eq_abs] using hB x hx : |u x|≤B).trans (le_max_left _ _)
  · intro x hx y hy
    have H := hu.dist_le hx hy
    rw [Real.dist_eq] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))

private theorem control_const (α:ℝ≥0) (K:Set Plane) (a:ℝ) : LocalControl α K (fun _=>a) :=
  ⟨|a|,abs_nonneg _,fun _ _=>le_rfl,fun _ _ _ _=>by simp; positivity⟩

private theorem control_add {α:ℝ≥0} {K:Set Plane} {u v:Plane→ℝ}
    (hu:LocalControl α K u) (hv:LocalControl α K v) : LocalControl α K (fun x=>u x+v x) := by
  obtain ⟨C,hC,hCv,hCh⟩ := hu
  obtain ⟨D,hD,hDv,hDh⟩ := hv
  refine ⟨C+D,add_nonneg hC hD,fun x hx=>(abs_add_le _ _).trans (add_le_add (hCv x hx) (hDv x hx)),?_⟩
  intro x hx y hy
  rw [show u x+v x-(u y+v y)=(u x-u y)+(v x-v y) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (hCh x hx y hy) (hDh x hx y hy)).trans_eq (by ring))

private theorem control_neg {α:ℝ≥0} {K:Set Plane} {u:Plane→ℝ}
    (hu:LocalControl α K u) : LocalControl α K (fun x=>-u x) := by
  obtain ⟨C,hC,hCv,hCh⟩ := hu
  exact ⟨C,hC,fun x hx=>by simpa using hCv x hx,
    fun x hx y hy=>by rw [show -u x- -u y=-(u x-u y) by ring,abs_neg]; exact hCh x hx y hy⟩

private theorem control_sub {α:ℝ≥0} {K:Set Plane} {u v:Plane→ℝ}
    (hu:LocalControl α K u) (hv:LocalControl α K v) : LocalControl α K (fun x=>u x-v x) := by
  simpa [sub_eq_add_neg] using control_add hu (control_neg hv)

private theorem control_mul {α:ℝ≥0} {K:Set Plane} {u v:Plane→ℝ}
    (hu:LocalControl α K u) (hv:LocalControl α K v) : LocalControl α K (fun x=>u x*v x) := by
  obtain ⟨C,hC,hCv,hCh⟩ := hu
  obtain ⟨D,hD,hDv,hDh⟩ := hv
  refine ⟨2*C*D,by positivity,?_,?_⟩
  · intro x hx
    rw [abs_mul]
    exact (mul_le_mul (hCv x hx) (hDv x hx) (abs_nonneg _) hC).trans
      (by nlinarith [mul_nonneg hC hD])
  · intro x hx y hy
    rw [show u x*v x-u y*v y=u x*(v x-v y)+(u x-u y)*v y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add
      (mul_le_mul (hCv x hx) (hDh x hx y hy) (abs_nonneg _) hC)
      (mul_le_mul (hCh x hx y hy) (hDv y hy) (abs_nonneg _) (by positivity))).trans_eq (by ring)

private theorem control_C1 {α:ℝ≥0} (hα:α≤1) (c:Plane) (R:ℝ)
    {u:Plane→ℝ} (hu:ContDiff ℝ 1 u) : LocalControl α (closedBall c R) u := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn
    (hu.continuous_fderiv one_ne_zero).continuousOn
  let C:=2*(max B 0+max D 0)
  have hC : 0≤C := by dsimp [C]; positivity
  have hBC : B≤C := by dsimp [C]; linarith [le_max_left B 0,le_max_right B 0,le_max_right D 0]
  have hDC : D≤C := by dsimp [C]; linarith [le_max_left D 0,le_max_right B 0,le_max_right D 0]
  have hB2 : 2*B≤C := by dsimp [C]; linarith [le_max_left B 0,le_max_right D 0]
  refine ⟨C,hC,fun x hx=>(by simpa [Real.norm_eq_abs] using hB x hx : |u x|≤B).trans hBC,?_⟩
  intro x hx y hy
  by_cases hxy : x=y
  · subst y; simp; positivity
  have hp := dist_pos.mpr hxy
  have hα' : (α:ℝ)≤1 := by exact_mod_cast hα
  by_cases hd : dist x y≤1
  · have H := (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le
        (fun z _=>hu.differentiable one_ne_zero z) hD hy hx
    rw [Real.norm_eq_abs,←dist_eq_norm] at H
    have hh : dist x y≤(dist x y)^(α:ℝ) := by
      calc
        dist x y = (dist x y)^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hp hd hα'
    exact H.trans ((mul_le_mul_of_nonneg_right hDC dist_nonneg).trans
      (mul_le_mul_of_nonneg_left hh hC))
  · have hh : 1≤(dist x y)^(α:ℝ) := Real.one_le_rpow (le_of_not_ge hd) α.coe_nonneg
    have hxy' : |u x-u y|≤|u x|+|u y| := by
      rw [sub_eq_add_neg]
      simpa using abs_add_le (u x) (-u y)
    have hsx : |u x|≤B := by simpa [Real.norm_eq_abs] using hB x hx
    have hsy : |u y|≤B := by simpa [Real.norm_eq_abs] using hB y hy
    have hbound : |u x|+|u y|≤2*B := by linarith
    exact (hxy'.trans hbound).trans (hB2.trans (by simpa using mul_le_mul_of_nonneg_left hh hC))

private theorem control_partial {α D:ℝ≥0} {K:Set Plane} {a:Plane→ℝ}
    (hK:IsCompact K) (ha:ContDiff ℝ 1 a) (hda:HolderOnWith D α (fderiv ℝ a) K) (i:Fin 2) :
    LocalControl α K (partialDeriv i a) := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (weakSchauder_partial_continuous ha i).continuousOn
  refine ⟨max B D,D.coe_nonneg.trans (le_max_right _ _),?_,?_⟩
  · intro x hx
    exact (by simpa [Real.norm_eq_abs] using hB x hx : |partialDeriv i a x|≤B).trans (le_max_left _ _)
  · intro x hx y hy
    have H := hda.dist_le hx hy
    rw [dist_eq_norm] at H
    have HH := ContinuousLinearMap.le_opNorm (fderiv ℝ a x-fderiv ℝ a y) (stdBasis i)
    rw [norm_stdBasis,mul_one] at HH
    change ‖(fderiv ℝ a x-fderiv ℝ a y) (stdBasis i)‖≤_ at HH
    rw [ContinuousLinearMap.sub_apply,Real.norm_eq_abs] at HH
    exact HH.trans (H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)))

private theorem extend_control {α:ℝ≥0} (hα:0<α) {c:Plane} {s R:ℝ}
    (hsR:s<R) {g:Plane→ℝ} (hg:LocalControl α (closedBall c R) g)
    (hz:∀x,x∉closedBall c s→g x=0) : HasBoundedHolder 0 α g := by
  obtain ⟨B,hB,hbv,hbh⟩ := hg
  let m:=R-s
  have hm : 0<m := sub_pos.mpr hsR
  have hpow : 0<m^(α:ℝ) := Real.rpow_pos_of_pos hm _
  let C:ℝ≥0 := ⟨max B (B/(m^(α:ℝ))), le_trans hB (le_max_left _ _)⟩
  have hCB : B≤(C:ℝ) := le_max_left _ _
  have hCm : B/(m^(α:ℝ))≤(C:ℝ) := le_max_right _ _
  have hb (x:Plane) : |g x|≤C := by
    by_cases hx:x∈closedBall c R
    · exact (hbv x hx).trans hCB
    · rw [hz x (fun h=>hx (closedBall_subset_closedBall hsR.le h)),abs_zero]
      exact C.coe_nonneg
  have hfar (x y:Plane) (hx:x∈closedBall c R) (hy:y∉closedBall c R) :
      |g x-g y|≤(C:ℝ)*(dist x y)^(α:ℝ) := by
    have hys : y∉closedBall c s := fun h=>hy (closedBall_subset_closedBall hsR.le h)
    rw [hz y hys,sub_zero]
    by_cases hxs:x∈closedBall c s
    · have hd : m≤dist x y := by
        have hy' : R<dist y c := lt_of_not_ge (by simpa [mem_closedBall] using hy)
        have hxs' := mem_closedBall.mp hxs
        dsimp [m]; linarith [dist_triangle y x c,dist_comm y x]
      calc
        _ ≤ B := hbv x hx
        _ ≤ (C:ℝ)*m^(α:ℝ) := (div_le_iff₀ hpow).mp hCm
        _ ≤ (C:ℝ)*(dist x y)^(α:ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le hd α.coe_nonneg) C.coe_nonneg
    · rw [hz x hxs,abs_zero]
      positivity
  have hall (x y:Plane) : |g x-g y|≤(C:ℝ)*(dist x y)^(α:ℝ) := by
    by_cases hx:x∈closedBall c R <;> by_cases hy:y∈closedBall c R
    · exact (hbh x hx y hy).trans (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg dist_nonneg _))
    · exact hfar x y hx hy
    · rw [abs_sub_comm,dist_comm]; exact hfar y x hy hx
    · rw [hz x (fun h=>hx (closedBall_subset_closedBall hsR.le h)),
        hz y (fun h=>hy (closedBall_subset_closedBall hsR.le h)),sub_self,abs_zero]
      positivity
  have hH : HolderWith C α g := by
    apply (holderWith_iff_differenceQuotient_le C α g).2
    intro z
    have hp : 0<(dist z.val.1 z.val.2)^(α:ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr z.property) _
    change ‖((dist z.val.1 z.val.2)^(α:ℝ))⁻¹ • (g z.val.1-g z.val.2)‖≤(C:ℝ)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),Real.norm_eq_abs,mul_comm,←div_eq_mul_inv]
    exact (div_le_iff₀ hp).mpr (hall _ _)
  refine ⟨contDiff_zero.mpr (hH.continuous hα),C,?_,?_⟩
  · intro n hn x
    have he : n=0 := by omega
    subst n
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact hb x
  · rw [iteratedFDeriv_zero_eq_comp]
    have hk : HolderWith 1 1 ((continuousMultilinearCurryFin0 ℝ Plane ℝ).symm :
      ℝ→ContinuousMultilinearMap ℝ (fun _ : Fin 0=>Plane) ℝ) :=
        (continuousMultilinearCurryFin0 ℝ Plane ℝ).symm.isometry.lipschitz.holderWith
    simpa using hk.comp hH

/-- The compactly supported weak cutoff data really belong to the global
zeroth-order bounded Hölder space. No regularity of f outside the larger
disk is needed. -/
theorem weakSchauder_cutoff_rhs_holder {α Cf Cd:ℝ≥0}
    (hα:0<α) (hα₁:α≤1) {c:Plane} {s R:ℝ} (hsR:s<R)
    {χ a f:Plane→ℝ} (hχ:ContDiff ℝ ∞ χ) (ha:ContDiff ℝ 1 a)
    (hs:tsupport χ⊆closedBall c s)
    (hf:HolderOnWith Cf α f (closedBall c R))
    (hda:HolderOnWith Cd α (fderiv ℝ a) (closedBall c R)) :
    Continuous (fun x=>χ x*f x)∧HasBoundedHolder 0 α (weakSchauderCutoffRhs χ a f) := by
  let K:=closedBall c R
  have hcK : IsCompact K := isCompact_closedBall _ _
  have hχc := control_C1 hα₁ c R (hχ.of_le (by simp))
  have hac := control_C1 hα₁ c R ha
  have hfc := control_holder hα hcK hf
  have hdχc (i:Fin 2) := control_C1 hα₁ c R ((partialDeriv_smooth hχ i).of_le (by simp))
  have hdac (i:Fin 2) := control_partial hcK ha hda i
  have hlap : ContDiff ℝ 1 (Laplacian.laplacian χ) := by
    have he : Laplacian.laplacian χ=(fun x=>∑i:Fin 2,partialDeriv i (partialDeriv i χ) x) :=
      funext (weakSchauder_laplacian_eq_sum (hχ.of_le (by simp)))
    rw [he]
    exact ContDiff.sum (fun i _=>(partialDeriv_smooth (partialDeriv_smooth hχ i) i).of_le (by simp))
  have hgc : LocalControl α K (weakSchauderCutoffRhs χ a f) := by
    have H : LocalControl α K (fun x=>∑i:Fin 2,partialDeriv i χ x*partialDeriv i a x) := by
      simpa [Fin.sum_univ_two] using control_add (control_mul (hdχc 0) (hdac 0))
        (control_mul (hdχc 1) (hdac 1))
    exact control_sub (control_sub (control_sub (control_mul hχc hac) (control_mul hχc hfc))
      (control_mul (control_const α K 2) H)) (control_mul hac (control_C1 hα₁ c R hlap))
  have zχ (x:Plane) (hx:x∉closedBall c s) : χ x=0 :=
    image_eq_zero_of_notMem_tsupport (fun h=>hx (hs h))
  have zg (x:Plane) (hx:x∉closedBall c s) : weakSchauderCutoffRhs χ a f x=0 := by
    have zd (i:Fin 2) : partialDeriv i χ x=0 :=
      image_eq_zero_of_notMem_tsupport (fun h=>hx (hs (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport χ i h)))
    have zl : Laplacian.laplacian χ x=0 :=
      image_eq_zero_of_notMem_tsupport (fun h=>hx (hs (weakSchauder_laplacian_tsupport_subset χ h)))
    simp [weakSchauderCutoffRhs,zχ x hx,zd,zl]
  refine ⟨(contDiff_zero.mp (extend_control hα hsR (control_mul hχc hfc)
    (fun x hx=>by rw [zχ x hx,zero_mul])).1),extend_control hα hsR hgc zg⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
