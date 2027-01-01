/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSemilinearHolder

/-! # First local gain for a genuine semilinear weak system

The first jet is locally Hölder: the value is Lipschitz by its actual
first derivative, and that derivative is Hölder by hypothesis. The
smooth nonlinear source is Lipschitz on a sufficiently small compact
target ball. The proved scalar weak Schauder theorem applies to each
actual component, and canonical bounded Hölder assembly gives a true
local C² Hölder representative of the vector field.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

abbrev SemilinearJet (n:ℕ) := SemilinearField n × (Plane→L[ℝ]SemilinearField n)

def actualSemilinearJet {n:ℕ} (u:Plane→SemilinearField n) (x:Plane) : SemilinearJet n :=
  (u x,fderiv ℝ u x)

theorem actualSemilinearJet_continuousOn {n:ℕ} {Ω:Set Plane} (hΩ:IsOpen Ω)
    {u:Plane→SemilinearField n} (hu:ContDiffOn ℝ 1 u Ω) :
    ContinuousOn (actualSemilinearJet u) Ω := by
  have H : ContDiffOn ℝ (0+1:ℕ∞ω) u Ω := by simpa using hu
  have hd := ((contDiffOn_succ_iff_fderiv_of_isOpen hΩ).mp H).2.2
  exact hu.continuousOn.prodMk (contDiffOn_zero.mp hd)

private theorem holder_from_dist {C α:ℝ≥0} {K:Set Plane} {A:Type*} [PseudoMetricSpace A]
    {g:Plane→A} (h:∀x∈K,∀y∈K,dist (g x) (g y)≤(C:ℝ)*(dist x y)^(α:ℝ)) :
    HolderOnWith C α g K := by
  intro x hx y hy
  rw [edist_nndist,edist_nndist,←ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ←ENNReal.coe_mul,ENNReal.coe_le_coe]
  exact_mod_cast h x hx y hy

theorem semilinear_component_fderiv {n:ℕ} {u:Plane→SemilinearField n} {x:Plane}
    (hu:DifferentiableAt ℝ u x) (i:Fin n) :
    fderiv ℝ (fun y=>u y i) x=(EuclideanSpace.proj (𝕜:=ℝ) i).comp (fderiv ℝ u x) := by
  let P := EuclideanSpace.proj (𝕜:=ℝ) i
  have h := P.hasFDerivAt.comp x hu.hasFDerivAt
  exact h.fderiv

/-- Local C² Hölder representative of the actual weak solution at any
point, using only its genuine C¹/Hölder first derivative and the local
smoothness of the nonlinear source. -/
theorem local_semilinear_initial_holder {n:ℕ} {Ω:Set Plane} (hΩ:IsOpen Ω)
    {V:Set (SemilinearJet n)} (hV:IsOpen V) {F:SemilinearJet n→SemilinearField n}
    (hF:ContDiffOn ℝ ∞ F V) {α:ℝ≥0} (hα:0<α) (hα₁:α<1)
    {u:Plane→SemilinearField n} (hu:ContDiffOn ℝ 1 u Ω)
    (hlocal:∀z∈Ω,∃ r>0, closedBall z r⊆Ω ∧
      ∃ C:ℝ≥0,HolderOnWith C α (fderiv ℝ u) (closedBall z r))
    (hmap:∀z∈Ω,actualSemilinearJet u z∈V)
    (hw:∀i:Fin n,∀φ,IsSmoothTestOn Ω φ→
      (∫x,(u x i)*Laplacian.laplacian φ x)=∫x,F (actualSemilinearJet u x) i*φ x)
    {z:Plane} (hz:z∈Ω) :
    ∃ r>0,ball z r⊆Ω∧∃ U:BoundedHolder Plane (SemilinearField n) 2 α,
      EqOn (U:Plane→SemilinearField n) u (ball z r) := by
  let : FiniteDimensional ℝ (Plane→L[ℝ]SemilinearField n) := ContinuousLinearMap.finiteDimensional
  let J := actualSemilinearJet u
  obtain ⟨r,hr,hrΩ,Cd,hd⟩ := hlocal z hz
  obtain ⟨t,ht,htV⟩ := Metric.isOpen_iff.mp hV (J z) (hmap z hz)
  let Kt := closedBall (J z) (t/2)
  have hKt : Kt⊆V := (closedBall_subset_ball (by linarith : t/2<t)).trans htV
  have hJ := actualSemilinearJet_continuousOn hΩ hu
  have hJz := hJ.continuousAt (hΩ.mem_nhds hz)
  obtain ⟨δ,hδ,hδJ⟩ := Metric.continuousAt_iff.mp hJz (t/2) (by positivity)
  let R := min (r/4) (δ/4)
  have hR : 0<R := by dsimp [R]; positivity
  have hRr : R≤r/4 := min_le_left _ _
  have hRδ : R≤δ/4 := min_le_right _ _
  have hΩ' : ball z (2*R)⊆Ω := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith : 2*R≤r))).trans hrΩ
  let K := closedBall z (3*R/2)
  have hKr : K⊆closedBall z r := closedBall_subset_closedBall (by linarith)
  have hKΩ : K⊆Ω := hKr.trans hrΩ
  have hKJ (x:Plane) (hx:x∈K) : J x∈Kt := by
    apply mem_closedBall.mpr
    exact (hδJ ((mem_closedBall.mp hx).trans_lt (by linarith : 3*R/2<δ))).le
  have hduOn : ContinuousOn (fderiv ℝ u) Ω := by
    have H : ContDiffOn ℝ (0+1:ℕ∞ω) u Ω := by simpa using hu
    exact contDiffOn_zero.mp ((contDiffOn_succ_iff_fderiv_of_isOpen hΩ).mp H).2.2
  obtain ⟨D₀,hD₀⟩ := (isCompact_closedBall z (3*R/2)).exists_bound_of_continuousOn
    (hduOn.mono hKΩ)
  let D := max D₀ 0
  have hD : 0≤D := le_max_right _ _
  have hUL (x y:Plane) (hx:x∈K) (hy:y∈K) : dist (u x) (u y)≤D*dist x y := by
    simp only [dist_eq_norm]
    exact (convex_closedBall z (3*R/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp=>(hu.contDiffAt (hΩ.mem_nhds (hKΩ hp))).differentiableAt (by norm_num))
      (fun p hp=>(hD₀ p hp).trans (le_max_left _ _)) hy hx
  let B := D*max 1 (3*R)+Cd
  have hB : 0≤B := by dsimp [B]; positivity
  have hJholder (x y:Plane) (hx:x∈K) (hy:y∈K) :
      dist (J x) (J y)≤B*(dist x y)^(α:ℝ) := by
    have hdmax : dist x y≤3*R := by
      linarith [dist_triangle x z y,mem_closedBall.mp hx,mem_closedBall.mp hy,dist_comm z y]
    have hdα : dist x y≤max 1 (3*R)*(dist x y)^(α:ℝ) := by
      by_cases he:x=y
      · subst y; simp; positivity
      have hp := dist_pos.mpr he
      by_cases hd1:dist x y≤1
      · have hh : dist x y≤(dist x y)^(α:ℝ) := by
          calc
            _ = (dist x y)^(1:ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hp hd1 (by exact_mod_cast hα₁.le)
        exact hh.trans (by
          have H := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (3*R)) (Real.rpow_nonneg (dist_nonneg (x:=x) (y:=y)) (α:ℝ))
          simpa using H)
      · have hh : 1≤(dist x y)^(α:ℝ) := Real.one_le_rpow (le_of_not_ge hd1) α.coe_nonneg
        calc
          _ ≤ max 1 (3*R) := hdmax.trans (le_max_right 1 (3*R))
          _ ≤ _ := by
            have H := mul_le_mul_of_nonneg_left hh (le_trans (by norm_num : (0:ℝ)≤1) (le_max_left 1 (3*R)))
            simpa using H
    change dist (u x,fderiv ℝ u x) (u y,fderiv ℝ u y)≤_
    rw [Prod.dist_eq,max_le_iff]
    constructor
    · calc
        _ ≤ D*dist x y := hUL x y hx hy
        _ ≤ D*(max 1 (3*R)*(dist x y)^(α:ℝ)) := mul_le_mul_of_nonneg_left hdα hD
        _ = (D*max 1 (3*R))*(dist x y)^(α:ℝ) := by ring
        _ ≤ B*(dist x y)^(α:ℝ) := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith [Cd.coe_nonneg]) (Real.rpow_nonneg dist_nonneg _)
    · exact (hd.dist_le (hKr hx) (hKr hy)).trans
        (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith [mul_nonneg hD (le_trans (by norm_num : (0:ℝ)≤1) (le_max_left 1 (3*R)))] : (Cd:ℝ)≤B)
          (Real.rpow_nonneg dist_nonneg _))
  have hFd : ContinuousOn (fderiv ℝ F) V :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hV).mp hF).2.continuousOn
  have hKtc : IsCompact Kt := isCompact_closedBall (J z) (t/2)
  have hFdK : ContinuousOn (fderiv ℝ F) Kt := hFd.mono hKt
  have hnorm : ContinuousOn (fun p : SemilinearJet n=>‖fderiv ℝ F p‖) Kt := hFdK.norm
  obtain ⟨L₀,hL₀'⟩ := hKtc.exists_bound_of_continuousOn hnorm
  have hL₀ (p:SemilinearJet n) (hp:p∈Kt) : ‖fderiv ℝ F p‖≤L₀ := by
    simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hL₀' p hp
  let L := max L₀ 0
  have hL : 0≤L := le_max_right _ _
  have hFL (p q:SemilinearJet n) (hp:p∈Kt) (hq:q∈Kt) : dist (F p) (F q)≤L*dist p q := by
    simp only [dist_eq_norm]
    exact (convex_closedBall (J z) (t/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp=>(hF.contDiffAt (hV.mem_nhds (hKt hp))).differentiableAt (by simp))
      (fun p hp=>(hL₀ p hp).trans (le_max_left _ _)) hq hp
  let f (x:Plane) := F (J x)
  let Cf : ℝ≥0 := ⟨L*B,mul_nonneg hL hB⟩
  have hf (i:Fin n) : HolderOnWith Cf α (fun x=>f x i) K := by
    apply holder_from_dist
    intro x hx y hy
    rw [Real.dist_eq]
    have hc : |f x i-f y i|≤‖f x-f y‖ := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (f x-f y) i)
    have H := (hFL (J x) (J y) (hKJ x hx) (hKJ y hy)).trans
      (mul_le_mul_of_nonneg_left (hJholder x y hx hy) hL)
    rw [dist_eq_norm] at H
    exact hc.trans (H.trans_eq (by dsimp [Cf,f]; ring))
  have hu_i (i:Fin n) : ContDiffOn ℝ 1 (fun x=>u x i) (ball z (2*R)) :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp_contDiffOn (hu.mono hΩ')
  have hdu_i (i:Fin n) : HolderOnWith (‖EuclideanSpace.proj (𝕜:=ℝ) i‖₊*Cd) α
      (fderiv ℝ (fun x=>u x i)) K := by
    let P := EuclideanSpace.proj (𝕜:=ℝ) i
    apply holder_from_dist
    intro x hx y hy
    have e (p:Plane) (hp:p∈K) :=
      semilinear_component_fderiv ((hu.contDiffAt (hΩ.mem_nhds (hKΩ hp))).differentiableAt (by norm_num)) i
    rw [dist_eq_norm,e x hx,e y hy,←ContinuousLinearMap.comp_sub]
    have H := hd.dist_le (hKr hx) (hKr hy)
    rw [dist_eq_norm] at H
    refine (ContinuousLinearMap.opNorm_comp_le P _).trans ?_
    exact (mul_le_mul_of_nonneg_left H (norm_nonneg P)).trans_eq (by dsimp [P]; rw [NNReal.coe_mul,coe_nnnorm]; ring)
  have hw_i (i:Fin n) (φ:Plane→ℝ) (hφ:IsSmoothTestOn (ball z (2*R)) φ) :
      (∫x,u x i*Laplacian.laplacian φ x)=∫x,f x i*φ x := hw i φ (hφ.mono hΩ')
  choose U hU _hLap using fun i:Fin n=>local_weak_poisson_schauder hα hα₁ hR z
    (fun x=>u x i) (fun x=>f x i) (hu_i i) (hf i) (hdu_i i) (hw_i i)
  refine ⟨R,hR,(ball_subset_ball (by linarith : R≤2*R)).trans hΩ',assembleHolderField U,?_⟩
  intro x hx
  ext i
  rw [assembleHolderField_apply,hU i hx]

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
