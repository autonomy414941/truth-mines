/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonCompactTranslation
public import TruthMines.Core.Analysis.HolderSpaces.Basic

/-! # Quantitative first-derivative Hölder estimate for signed Poisson data

The actual translation-difference estimate has terms d/r and sqrt r.
Taking r=d^(2/3) gives a common exponent 1/3 for close pairs; more distant
pairs are controlled by the uniform derivative bound. The same actual
HolderOnWith bound passes to every genuine uniform first-derivative limit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem holderOnWith_of_real_bound {C α:ℝ≥0} {K:Set Plane}
    {F : Type*} [PseudoMetricSpace F] {f:Plane→F}
    (h : ∀x∈K,∀y∈K,dist (f x) (f y)≤(C:ℝ)*(dist x y)^(α:ℝ)) :
    HolderOnWith C α f K := by
  intro x hx y hy
  rw [edist_nndist,edist_nndist,←ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ←ENNReal.coe_mul,ENNReal.coe_le_coe]
  exact_mod_cast h x hx y hy

private theorem bounded_poisson_global_derivative_holder {R M N:ℝ}
    (hR:0<R) (hM:0≤M) (hN:0≤N) :
    ∃ C:ℝ≥0, ∀(c:Plane)(u:Plane→ℝ),ContDiff ℝ ∞ u→
      (∀x∈closedBall c (3*R),|u x|≤M)→
      diskFourthNorm (Laplacian.laplacian u) c (3*R)≤N→
      HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ u) (closedBall c R) := by
  obtain ⟨D,hD,hDb⟩ := bounded_poisson_fderiv_inner hR hM hN
  have hmass := surfaceMass_pos
  let B := 4*(surfaceMass/2)^(3/4:ℝ)/(surfaceMass/2)
  have hB : 0≤B := by dsimp [B]; positivity
  let t := (R/2)^(3/2:ℝ)
  have ht : 0<t := Real.rpow_pos_of_pos (by positivity) _
  let C:ℝ≥0 := ⟨max (4*D+B*(2*N)) (2*D/t^(1/3:ℝ)),le_trans (by positivity) (le_max_left _ _)⟩
  have hC₁ : 4*D+B*(2*N)≤(C:ℝ) := le_max_left _ _
  have hC₂ : 2*D/t^(1/3:ℝ)≤(C:ℝ) := le_max_right _ _
  refine ⟨C,?_⟩
  intro c u hu hsup hn
  have hgrad := hDb c u hu hsup hn
  apply holderOnWith_of_real_bound
  intro x hx z hz
  change dist (fderiv ℝ u x) (fderiv ℝ u z)≤(C:ℝ)*(dist x z)^(1/3:ℝ)
  by_cases he:x=z
  · subst z
    simp only [dist_self,Real.zero_rpow (by norm_num : (1/3:ℝ)≠0),mul_zero]
    rfl
  let d := dist x z
  have hd : 0<d := dist_pos.mpr he
  by_cases hdt:d≤t
  · let r := d^(2/3:ℝ)
    have hr : 0<r := Real.rpow_pos_of_pos hd _
    have hrR : r≤R/2 := by
      calc
        r ≤ t^(2/3:ℝ) := Real.rpow_le_rpow hd.le hdt (by norm_num)
        _ = R/2 := by
          dsimp [t]
          rw [←Real.rpow_mul (by positivity : 0≤R/2)]
          norm_num
    have hs : Real.sqrt r=d^(1/3:ℝ) := by
      dsimp [r]
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hd.le]
      norm_num
    have hdiv : d/r=d^(1/3:ℝ) := by
      dsimp [r]
      calc
        d/d^(2/3:ℝ) = d^(1:ℝ)/d^(2/3:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_sub hd]; norm_num
    have H := bounded_poisson_translation_derivative_bound hR hN hD hr hrR hu hgrad hn hx hz
    change dist (fderiv ℝ u x) (fderiv ℝ u z)≤(2*(surfaceMass/r)/(surfaceMass/2))*(D*d)+B*Real.sqrt r*(2*N) at H
    calc
      _ ≤ _ := H
      _ = (4*D+B*(2*N))*d^(1/3:ℝ) := by
        have e : (2*(surfaceMass/r)/(surfaceMass/2))*(D*d)=4*D*(d/r) := by
          field_simp [hr.ne',surfaceMass_pos.ne']; ring
        rw [e,hs,hdiv]
        ring
      _ ≤ (C:ℝ)*d^(1/3:ℝ) :=
        mul_le_mul_of_nonneg_right hC₁ (Real.rpow_nonneg hd.le _)
  · have htp : 0<t^(1/3:ℝ) := Real.rpow_pos_of_pos ht _
    have hdp : t^(1/3:ℝ)≤d^(1/3:ℝ) := Real.rpow_le_rpow ht.le (le_of_not_ge hdt) (by norm_num)
    have hx' : x∈closedBall c (2*R) := closedBall_subset_closedBall (by linarith) hx
    have hz' : z∈closedBall c (2*R) := closedBall_subset_closedBall (by linarith) hz
    rw [dist_eq_norm]
    calc
      _ ≤ ‖fderiv ℝ u x‖+‖fderiv ℝ u z‖ := norm_sub_le _ _
      _ ≤ 2*D := by linarith [hgrad x hx',hgrad z hz']
      _ ≤ (C:ℝ)*t^(1/3:ℝ) := (div_le_iff₀ htp).1 hC₂
      _ ≤ (C:ℝ)*d^(1/3:ℝ) := mul_le_mul_of_nonneg_left hdp C.coe_nonneg

/-- Uniform actual derivative Holder exponent 1/3 for locally smooth
planar functions with sup and L⁴ bounds on the actual Laplacian. -/
theorem bounded_poisson_local_derivative_holder {R M N:ℝ}
    (hR:0<R) (hM:0≤M) (hN:0≤N) :
    ∃ C:ℝ≥0, ∀(c:Plane)(u:Plane→ℝ),ContDiffOn ℝ ∞ u (ball c (4*R))→
      (∀x∈closedBall c (3*R),|u x|≤M)→
      MemLp (Laplacian.laplacian u) 4 (volume.restrict (ball c (3*R)))→
      lpNorm (Laplacian.laplacian u) 4 (volume.restrict (ball c (3*R)))≤N→
      HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ u) (closedBall c R) := by
  obtain ⟨C,hC⟩ := bounded_poisson_global_derivative_holder hR hM hN
  refine ⟨C,?_⟩
  intro c u hu hsup hm hN'
  obtain ⟨v,hv,he,hlap⟩ := exists_smooth_disk_extension (by positivity : 0<3*R)
    (by linarith : 3*R<4*R) hu
  have hvs (x:Plane) (hx:x∈closedBall c (3*R)) : |v x|≤M := by rw [he hx]; exact hsup x hx
  have hEq : diskFourthNorm (Laplacian.laplacian v) c (3*R)=
      lpNorm (Laplacian.laplacian u) 4 (volume.restrict (ball c (3*R))) := by
    rw [←diskFourthNorm_eq_lpNorm hm.aestronglyMeasurable]
    unfold diskFourthNorm
    congr 1
    exact setIntegral_congr_fun measurableSet_ball (fun x hx=>by rw [hlap hx])
  have h := hC c v hv hvs (hEq.trans_le hN')
  have eq (x:Plane) (hx:x∈closedBall c R) : fderiv ℝ v x=fderiv ℝ u x := by
    have hxin : x∈ball c (3*R) := closedBall_subset_ball (by linarith) hx
    have e : v=ᶠ[𝓝 x] u := by
      filter_upwards [isOpen_ball.mem_nhds hxin] with y hy
      exact he (ball_subset_closedBall hy)
    exact e.fderiv_eq
  intro x hx y hy
  rw [←eq x hx,←eq y hy]
  exact h x hx y hy

/-- The same uniform true derivative Holder control passes to the
actual first derivative of a uniform C¹ limit on the closed inner disk. -/
theorem bounded_poisson_C1_limit_holder {R M N:ℝ}
    (hR:0<R) (hM:0≤M) (hN:0≤N) (c:Plane) (q:ℕ→Plane→ℝ) (u:Plane→ℝ)
    (hlocal : ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (q n) (ball c (4*R))∧
      (∀ x∈closedBall c (3*R),|q n x|≤M)∧
      MemLp (Laplacian.laplacian (q n)) 4 (volume.restrict (ball c (3*R)))∧
      lpNorm (Laplacian.laplacian (q n)) 4 (volume.restrict (ball c (3*R)))≤N)
    (hlim:TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) (fderiv ℝ u) atTop (closedBall c R)) :
    ∃ C:ℝ≥0, HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ u) (closedBall c R) := by
  obtain ⟨C,hC⟩ := bounded_poisson_local_derivative_holder hR hM hN
  refine ⟨C,holderOnWith_of_real_bound ?_⟩
  intro x hx y hy
  have ht := (hlim.tendsto_at hx).dist (hlim.tendsto_at hy)
  have hb : ∀ᶠ n in atTop, dist (fderiv ℝ (q n) x) (fderiv ℝ (q n) y)≤
      (C:ℝ)*(dist x y)^((1/3:ℝ≥0):ℝ) := by
    filter_upwards [hlocal] with n hn
    exact (hC c (q n) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2).dist_le hx hy
  exact le_of_tendsto ht hb

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
