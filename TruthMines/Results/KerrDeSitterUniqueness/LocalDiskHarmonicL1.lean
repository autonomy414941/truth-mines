/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHarmonicLimit

/-! # True area and straight-line L¹ convergence to the local harmonic limit

The previously proved disk and line Green-error estimates control the
difference between each original function and its radial mean. Uniform
convergence of the means therefore gives both volume and every fixed
unit-speed diameter's L¹ convergence along the very same subsequence.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem setIntegral_abs_uniform_tendsto_zero {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {s : Set A} (hs : MeasurableSet s) (hfinite : μ s≠⊤)
    {u : ℕ→A→ℝ} {h : A→ℝ}
    (hi : ∀ n, IntegrableOn (fun x => |u n x-h x|) s μ)
    (hu : TendstoUniformlyOn u h atTop s) :
    Tendsto (fun n => ∫ x in s, |u n x-h x| ∂μ) atTop (𝓝 0) := by
  let : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hfinite
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(μ.real s+1)
  have hδ : 0<δ := by dsimp [δ]; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hn
  have hb (x : A) (hx : x∈s) : |u n x-h x|≤δ := by
    have hh := hn x hx
    rw [Real.dist_eq,abs_sub_comm] at hh
    exact hh.le
  have hle := setIntegral_mono_on (hi n) (integrable_const δ) hs hb
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at hle
  have hnneg : 0≤∫ x in s, |u n x-h x| ∂μ :=
    setIntegral_nonneg hs (fun _ _ => abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnneg]
  refine hle.trans_lt ?_
  dsimp [δ]
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ (by positivity : 0<μ.real s+1)).2 (by nlinarith)

theorem setIntegral_abs_sub_via_mean {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {s : Set A} (hs : MeasurableSet s) (hfinite : μ s≠⊤)
    {u v : ℕ→A→ℝ} {h : A→ℝ}
    (hi : ∀ n, IntegrableOn (fun x => |u n x-v n x|) s μ)
    (hj : ∀ n, IntegrableOn (fun x => |v n x-h x|) s μ)
    (hk : ∀ n, IntegrableOn (fun x => |u n x-h x|) s μ)
    (herr : Tendsto (fun n => ∫ x in s, |u n x-v n x| ∂μ) atTop (𝓝 0))
    (huni : TendstoUniformlyOn v h atTop s) :
    Tendsto (fun n => ∫ x in s, |u n x-h x| ∂μ) atTop (𝓝 0) := by
  have hlim := setIntegral_abs_uniform_tendsto_zero hs hfinite hj huni
  refine squeeze_zero (fun n => setIntegral_nonneg hs (fun _ _ => abs_nonneg _))
    (fun n => ?_) (by simpa using herr.add hlim)
  have hle := setIntegral_mono_on (hk n) ((hi n).add (hj n)) hs
    (fun x _ => abs_sub_le (u n x) (v n x) (h x))
  simpa only [Pi.add_apply,integral_add (hi n) (hj n)] using hle

theorem radialSmoothMean_area_error_inner {q : Plane→ℝ} {R : ℝ} (hR : 0<R) (c : Plane)
    (hq : ContDiffOn ℝ ∞ q (ball c (3*R)))
    (hneg : ∀ y∈ball c (3*R),Laplacian.laplacian q y≤0) :
    IntegrableOn (fun x => |q x-radialSmoothMean R q x|) (ball c (R/2)) ∧
      (∫ x in ball c (R/2),|q x-radialSmoothMean R q x|) ≤
        smoothMeanAreaErrorConstant R*(∫ y in ball c (2*R),-Laplacian.laplacian q y) := by
  have hh := (radialSmoothMean_local_error hR c hq hneg).2.1
  have hsub : ball c (R/2)⊆ball c R := ball_subset_ball (by linarith)
  exact ⟨hh.1.mono_set hsub,(setIntegral_mono_set hh.1
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall hsub)).trans hh.2⟩

theorem radialSmoothMean_line_error_inner {q : Plane→ℝ} {R : ℝ} (hR : 0<R) (c e : Plane)
    (he : ‖e‖=1) (hq : ContDiffOn ℝ ∞ q (ball c (3*R)))
    (hneg : ∀ y∈ball c (3*R),Laplacian.laplacian q y≤0) :
    IntegrableOn (fun t : ℝ => |q (c+t • e)-radialSmoothMean R q (c+t • e)|)
      (Ioo (-(R/2)) (R/2)) ∧
      (∫ t in Ioo (-(R/2)) (R/2), |q (c+t • e)-radialSmoothMean R q (c+t • e)|) ≤
        smoothMeanLineErrorConstant R*(∫ y in ball c (2*R),-Laplacian.laplacian q y) := by
  have hh := (radialSmoothMean_local_error hR c hq hneg).2.2 e he
  have hsub : Ioo (-(R/2)) (R/2)⊆Ioo (-R) R := Ioo_subset_Ioo (by linarith) (by linarith)
  exact ⟨hh.1.mono_set hsub,(setIntegral_mono_set hh.1
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall hsub)).trans hh.2⟩

/-- The same actual subsequence converges to a harmonic function in local
area L¹ and on every fixed line segment through the center in local L¹. -/
theorem local_superharmonic_harmonic_limit {R M : ℝ} (hR : 0<R) (hM : 0≤M)
    (c : Plane) (q : ℕ→Plane→ℝ)
    (hq : ∀ n, ContDiffOn ℝ ∞ (q n) (ball c (3*R)))
    (hmass : ∀ n, (∫ y in ball c (2*R),|q n y|)≤M)
    (hneg : ∀ n y, y∈ball c (3*R)→Laplacian.laplacian (q n) y≤0)
    (hsource : Tendsto (fun n => ∫ y in ball c (2*R),-Laplacian.laplacian (q n) y)
      atTop (𝓝 0)) :
    ∃ ψ : ℕ→ℕ, StrictMono ψ ∧ ∃ h : Plane→ℝ,
      ContinuousOn h (closedBall c (R/2)) ∧
      InnerProductSpace.HarmonicOnNhd h (ball c (R/2)) ∧
      Tendsto (fun n => ∫ x in ball c (R/2),|q (ψ n) x-h x|) atTop (𝓝 0) ∧
      ∀ e : Plane, ‖e‖=1 →
        Tendsto (fun n => ∫ t in Ioo (-(R/2)) (R/2), |q (ψ n) (c+t • e)-h (c+t • e)|)
          atTop (𝓝 0) := by
  obtain ⟨ψ,hψ,h,hh,hharm,huni⟩ :=
    radialSmoothMean_local_harmonic_subseq hR hM c q hq hmass hneg hsource
  let K := closedBall c (R/2)
  let U := ball c (R/2)
  let v (n : ℕ) := radialSmoothMean R (q (ψ n))
  have hK : K⊆ball c R := closedBall_subset_ball (by linarith)
  have hKR : K⊆ball c (3*R) := hK.trans (ball_subset_ball (by linarith))
  have hk : IsCompact K := isCompact_closedBall _ _
  obtain ⟨C,_,hb⟩ := radialSmoothMean_local_derivative_bounds hR
  have hv (n : ℕ) : ContinuousOn (v n) K := ((hb _ _ (hq (ψ n))).1.continuousOn).mono hK
  have hq' (n : ℕ) : ContinuousOn (q (ψ n)) K := (hq (ψ n)).continuousOn.mono hKR
  have hsource' : Tendsto (fun n => ∫ y in ball c (2*R),-Laplacian.laplacian (q (ψ n)) y)
      atTop (𝓝 0) := hsource.comp hψ.tendsto_atTop
  refine ⟨ψ,hψ,h,hh,hharm,?_,?_⟩
  · have herr (n : ℕ) := radialSmoothMean_area_error_inner hR c (hq (ψ n)) (hneg (ψ n))
    apply setIntegral_abs_sub_via_mean (s:=U) measurableSet_ball measure_ball_lt_top.ne
      (fun n => (herr n).1)
      (fun n => ((hv n).sub hh).abs.integrableOn_compact hk |>.mono_set ball_subset_closedBall)
      (fun n => ((hq' n).sub hh).abs.integrableOn_compact hk |>.mono_set ball_subset_closedBall)
    · exact squeeze_zero (fun n => setIntegral_nonneg measurableSet_ball (fun _ _ => abs_nonneg _))
        (fun n => (herr n).2) (by simpa using hsource'.const_mul (smoothMeanAreaErrorConstant R))
    · exact huni.mono ball_subset_closedBall
  · intro e he
    let I := Ioo (-(R/2)) (R/2)
    let Ic := Icc (-(R/2)) (R/2)
    let l (t : ℝ) := c+t • e
    have hmap : MapsTo l Ic K := by
      intro t ht
      rw [mem_closedBall,dist_eq_norm]
      change ‖c+t • e-c‖≤R/2
      rw [show c+t • e-c=t • e by abel,norm_smul,Real.norm_eq_abs,he,mul_one]
      exact abs_le.mpr ht
    have hl : Continuous l := by fun_prop
    have hvl (n : ℕ) : ContinuousOn (v n ∘ l) Ic := (hv n).comp hl.continuousOn hmap
    have hql (n : ℕ) : ContinuousOn (q (ψ n) ∘ l) Ic := (hq' n).comp hl.continuousOn hmap
    have hhl : ContinuousOn (h ∘ l) Ic := hh.comp hl.continuousOn hmap
    have herr (n : ℕ) := radialSmoothMean_line_error_inner hR c e he (hq (ψ n)) (hneg (ψ n))
    apply setIntegral_abs_sub_via_mean (s:=I) (u:=fun n=>q (ψ n) ∘ l)
      (v:=fun n=>v n ∘ l) (h:=h∘l) measurableSet_Ioo (measure_Ioo_lt_top.ne)
      (fun n => (herr n).1)
      (fun n => ((hvl n).sub hhl).abs.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self)
      (fun n => ((hql n).sub hhl).abs.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self)
    · exact squeeze_zero (fun n => setIntegral_nonneg measurableSet_Ioo (fun _ _ => abs_nonneg _))
        (fun n => (herr n).2) (by simpa using hsource'.const_mul (smoothMeanLineErrorConstant R))
    · exact (huni.comp l).mono (fun t ht => hmap (Ioo_subset_Icc_self ht))

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
