/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonWeakLimit
import Mathlib.Tactic

/-! # Weak superharmonic passage and disappearance of source mass

Strong local (L^1) convergence against bounded compact tests passes the
superharmonic sign by the actual planar Green identity. If the limit is
almost everywhere constant, nonnegative cutoff tests imply that the
nonnegative Laplacian source of the approximating fields has vanishing
mass on every smaller disk (and every interior compact set).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem compact_inside_ball {K : Set Plane} (hK : IsCompact K)
    {c : Plane} {R : ℝ} (hR : 0 < R) (hs : K ⊆ ball c R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ K ⊆ ball c r := by
  by_cases hn : K.Nonempty
  · obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hn
      ((continuous_id.dist continuous_const : Continuous (fun y : Plane => dist y c))).continuousOn
    have hxR := mem_ball.mp (hs hx)
    refine ⟨(dist x c+R)/2,by positivity,by linarith,?_⟩
    intro y hy
    have H : dist y c ≤ dist x c := hmax hy
    exact mem_ball.mpr (by linarith)
  · refine ⟨R/2,by positivity,by linarith,?_⟩
    intro y hy
    exact (hn ⟨y,hy⟩).elim

private theorem disk_int_smaller {q : Plane → ℝ} {c : Plane} {r R : ℝ}
    (hrR : r < R) (hq : ContDiffOn ℝ ∞ q (ball c R)) :
    IntegrableOn q (ball c r) volume :=
  ((hq.continuousOn.mono (closedBall_subset_ball hrR)).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

private theorem disk_laplacian_int_smaller {q : Plane → ℝ} {c : Plane} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hq : ContDiffOn ℝ ∞ q (ball c R)) :
    IntegrableOn (Laplacian.laplacian q) (ball c r) volume := by
  obtain ⟨Q,hQ,_,hE⟩ := exists_smooth_disk_extension hr hrR hq
  have H : IntegrableOn (Laplacian.laplacian Q) (closedBall c r) volume :=
    (weakSchauder_laplacian_continuous (hQ.of_le (by simp))).continuousOn.integrableOn_compact
      (isCompact_closedBall c r)
  exact (H.mono_set ball_subset_closedBall).congr
    ((ae_restrict_mem measurableSet_ball).mono fun x hx => hE hx)

/-- Pairing with a bounded continuous compactly supported function passes
actual (L^1) convergence on a set containing its support. -/
theorem integral_weighted_L1_limit {K : Set Plane} (hK : MeasurableSet K)
    (q : ℕ → Plane → ℝ) (v g : Plane → ℝ)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hs : tsupport g ⊆ K)
    (hq : ∀ n, IntegrableOn (q n) K volume) (hv : IntegrableOn v K volume)
    (hlim : Tendsto (fun n => ∫ x in K, |q n x-v x|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x,q n x*g x) atTop (𝓝 (∫ x,v x*g x)) := by
  obtain ⟨B,hB⟩ := hgc.exists_bound_of_continuous hg
  let C := max B 1
  have hC : 0 ≤ C := (by norm_num : (0:ℝ)≤1).trans (le_max_right _ _)
  have hCb (x : Plane) : ‖g x‖ ≤ C := (hB x).trans (le_max_left _ _)
  have eq (w : Plane → ℝ) : (∫ x in K,w x*g x)=∫ x,w x*g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),mul_zero]
  have hvG : IntegrableOn (fun x => v x*g x) K volume :=
    hv.mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hCb)
  have hqG (n : ℕ) : IntegrableOn (fun x => q n x*g x) K volume :=
    (hq n).mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hCb)
  have bound (n : ℕ) : dist (∫ x,q n x*g x) (∫ x,v x*g x) ≤
      C*(∫ x in K,|q n x-v x|) := by
    rw [Real.dist_eq,←eq (q n),←eq v,←integral_sub (hqG n) hvG]
    have E : (fun x=>q n x*g x-v x*g x)=fun x=>(q n x-v x)*g x := by
      funext x
      ring
    rw [E]
    have L := norm_integral_le_integral_norm
      (μ := (volume : Measure Plane).restrict K) (fun x=>(q n x-v x)*g x)
    simp only [Real.norm_eq_abs] at L
    have J := setIntegral_mono_on
      (f := fun x => |(q n x-v x)*g x|) (g := fun x => C*|q n x-v x|)
      (((hq n).sub hv).mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hCb)).abs
      (((hq n).sub hv).abs.const_mul C) hK (fun x _ => by
        rw [abs_mul,mul_comm C]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hCb x)
          (abs_nonneg _))
    rw [integral_const_mul] at J
    exact L.trans J
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) bound
  simpa using hlim.const_mul C

private theorem local_weighted_L1_limit {c : Plane} {R : ℝ} (hR : 0 < R)
    (q : ℕ → Plane → ℝ) (v g : Plane → ℝ)
    (hq : ∀ n, ContDiffOn ℝ ∞ (q n) (ball c R))
    (hg : Continuous g) (hgc : HasCompactSupport g) (hs : tsupport g ⊆ ball c R)
    (hv : ∀ r, 0<r → r<R → IntegrableOn v (ball c r) volume)
    (hlim : ∀ r, 0<r → r<R →
      Tendsto (fun n => ∫ x in ball c r, |q n x-v x|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x,q n x*g x) atTop (𝓝 (∫ x,v x*g x)) := by
  obtain ⟨r,hr,hrR,hrs⟩ := compact_inside_ball hgc hR hs
  exact integral_weighted_L1_limit measurableSet_ball q v g hg hgc hrs
    (fun n => disk_int_smaller hrR (hq n)) (hv r hr hrR) (hlim r hr hrR)

/-- Actual local Green identity, obtained by the existing smooth interior
extension. The tested Laplacian is integrable on the whole plane. -/
theorem local_green_compact_test {c : Plane} {R : ℝ} (hR : 0 < R)
    {q φ : Plane → ℝ} (hq : ContDiffOn ℝ ∞ q (ball c R))
    (hφ : IsSmoothTestOn (ball c R) φ) :
    Integrable (fun x => Laplacian.laplacian q x*φ x) volume ∧
      (∫ x,q x*Laplacian.laplacian φ x) = ∫ x,Laplacian.laplacian q x*φ x := by
  obtain ⟨r,hr,hrR,hrs⟩ := compact_inside_ball hφ.2.1 hR hφ.2.2
  obtain ⟨Q,hQ,hE,hΔ⟩ := exists_smooth_disk_extension hr hrR hq
  have φ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by simp)
  have hsΔ := (weakSchauder_laplacian_tsupport_subset φ).trans hrs
  have E₁ (x : Plane) : q x*Laplacian.laplacian φ x=Q x*Laplacian.laplacian φ x := by
    by_cases hx : x∈ball c r
    · rw [hE (ball_subset_closedBall hx)]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsΔ h)),mul_zero,mul_zero]
  have E₂ (x : Plane) : Laplacian.laplacian q x*φ x=Laplacian.laplacian Q x*φ x := by
    by_cases hx : x∈ball c r
    · rw [hΔ hx]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hrs h)),mul_zero,mul_zero]
  refine ⟨?_,?_⟩
  · have hc : Continuous (fun x=>Laplacian.laplacian Q x*φ x) :=
      (weakSchauder_laplacian_continuous (hQ.of_le (by simp))).mul hφ.continuous
    have H : Integrable (fun x=>Laplacian.laplacian Q x*φ x) volume :=
      hc.integrable_of_hasCompactSupport hφ.2.1.mul_left
    exact H.congr (Eventually.of_forall fun x => (E₂ x).symm)
  · rw [integral_congr_ae (Eventually.of_forall E₁),
      integral_congr_ae (Eventually.of_forall E₂)]
    exact weakSchauder_integral_green_second (hQ.of_le (by simp)) φ2 hφ.2.1

/-- Local strong (L^1) convergence preserves the distributional
superharmonic sign against every actual nonnegative compact smooth test. -/
theorem weak_superharmonic_of_L1_limit {c : Plane} {R : ℝ} (hR : 0 < R)
    (q : ℕ → Plane → ℝ) (v : Plane → ℝ)
    (hq : ∀ n, ContDiffOn ℝ ∞ (q n) (ball c R))
    (hneg : ∀ n x, x∈ball c R → Laplacian.laplacian (q n) x≤0)
    (hv : ∀ r, 0<r → r<R → IntegrableOn v (ball c r) volume)
    (hlim : ∀ r, 0<r → r<R →
      Tendsto (fun n => ∫ x in ball c r, |q n x-v x|) atTop (𝓝 0)) :
    ∀ φ : Plane → ℝ, IsSmoothTestOn (ball c R) φ → (∀ x, 0≤φ x) →
      (∫ x,v x*Laplacian.laplacian φ x)≤0 := by
  intro φ hφ hφpos
  have H := local_weighted_L1_limit hR q v (Laplacian.laplacian φ) hq
    (weakSchauder_laplacian_continuous (hφ.1.of_le (by simp)))
    (weakSchauder_laplacian_compact hφ.2.1)
    ((weakSchauder_laplacian_tsupport_subset φ).trans hφ.2.2) hv hlim
  apply le_of_tendsto H
  filter_upwards with n
  rw [(local_green_compact_test hR (hq n) hφ).2]
  apply integral_nonpos
  intro x
  change Laplacian.laplacian (q n) x*φ x ≤ 0
  by_cases hx : x∈ball c R
  · exact mul_nonpos_of_nonpos_of_nonneg (hneg n x hx) (hφpos x)
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)),mul_zero]

private theorem integral_laplacian_test_zero {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x,Laplacian.laplacian φ x)=0 := by
  have H := weakSchauder_integral_green_second (a := fun _ => (1:ℝ))
    contDiff_const (hφ.of_le (by simp)) hc
  simpa using H

/-- Source mass on an interior ball disappears if the local strong
(L^1) limit is a.e. constant. The cutoff is an actual smooth bump. -/
theorem disk_source_mass_vanish_of_constant_L1 {c : Plane} {r R : ℝ}
    (hr : 0<r) (hrR : r<R) (q : ℕ → Plane → ℝ) (v : Plane → ℝ)
    (hq : ∀ n, ContDiffOn ℝ ∞ (q n) (ball c R))
    (hneg : ∀ n x, x∈ball c R → Laplacian.laplacian (q n) x≤0)
    (hv : ∀ s, 0<s → s<R → IntegrableOn v (ball c s) volume)
    (hlim : ∀ s, 0<s → s<R →
      Tendsto (fun n => ∫ x in ball c s, |q n x-v x|) atTop (𝓝 0))
    {C : ℝ} (hconst : v=ᵐ[(volume : Measure Plane).restrict (ball c R)] (fun _=>C)) :
    Tendsto (fun n => ∫ x in ball c r, -Laplacian.laplacian (q n) x) atTop (𝓝 0) := by
  have hR := hr.trans hrR
  let b : ContDiffBump c := ⟨r,(r+R)/2,hr,by linarith⟩
  let φ : Plane → ℝ := b
  have hφ : IsSmoothTestOn (ball c R) φ := by
    refine ⟨b.contDiff,b.hasCompactSupport,?_⟩
    change tsupport (b : Plane → ℝ) ⊆ ball c R
    rw [b.tsupport_eq]
    apply closedBall_subset_ball
    dsimp [b]
    linarith
  have φpos (x : Plane) : 0≤φ x := b.nonneg
  have φone (x : Plane) (hx : x∈ball c r) : φ x=1 :=
    b.one_of_mem_closedBall (ball_subset_closedBall hx)
  let g := Laplacian.laplacian φ
  have hs : tsupport g⊆ball c R := (weakSchauder_laplacian_tsupport_subset φ).trans hφ.2.2
  have L := local_weighted_L1_limit hR q v g hq
    (weakSchauder_laplacian_continuous (hφ.1.of_le (by simp)))
    (weakSchauder_laplacian_compact hφ.2.1) hs hv hlim
  have eq (w : Plane→ℝ) : (∫ x in ball c R,w x*g x)=∫ x,w x*g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),mul_zero]
  have Z : (∫ x,v x*g x)=0 := by
    rw [←eq v]
    have E : (fun x=>v x*g x)=ᵐ[(volume : Measure Plane).restrict (ball c R)]
        (fun x=>C*g x) := hconst.mono fun x hx => by
      change v x*g x=C*g x
      change v x=C at hx
      rw [hx]
    rw [integral_congr_ae E, eq (fun _ => C),integral_const_mul]
    change C*(∫ x,Laplacian.laplacian φ x)=0
    rw [integral_laplacian_test_zero hφ.1 hφ.2.1,mul_zero]
  rw [Z] at L
  have H : Tendsto (fun n => -(∫ x,q n x*g x)) atTop (𝓝 0) := by
    simpa using L.neg
  apply squeeze_zero (fun n => setIntegral_nonneg measurableSet_ball
    (fun x hx => neg_nonneg.mpr (hneg n x (ball_subset_ball hrR.le hx)))) ?_ H
  intro n
  have J := local_green_compact_test hR (hq n) hφ
  have hi : Integrable (fun x => -Laplacian.laplacian (q n) x*φ x) volume := by
    simp_rw [neg_mul]
    exact J.1.neg
  have nn (x : Plane) : 0≤-Laplacian.laplacian (q n) x*φ x := by
    by_cases hx : x∈ball c R
    · exact mul_nonneg (neg_nonneg.mpr (hneg n x hx)) (φpos x)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)),mul_zero]
  have B := setIntegral_le_integral hi (Eventually.of_forall nn)
    (s := ball c r)
  have E : (∫ x in ball c r,-Laplacian.laplacian (q n) x*φ x)=
      ∫ x in ball c r,-Laplacian.laplacian (q n) x :=
    setIntegral_congr_fun measurableSet_ball (fun x hx => by rw [φone x hx,mul_one])
  rw [E] at B
  have Q : (∫ x,-Laplacian.laplacian (q n) x*φ x) = -(∫ x,q n x*g x) := by
    simp_rw [neg_mul, integral_neg]
    exact congrArg Neg.neg J.2.symm
  exact B.trans_eq Q

/-- The source mass vanishes on every compact subset of the open disk,
not just on the concentric smaller balls. -/
theorem compact_source_mass_vanish_of_constant_L1 {c : Plane} {R : ℝ} (hR : 0<R)
    (q : ℕ → Plane → ℝ) (v : Plane → ℝ)
    (hq : ∀ n, ContDiffOn ℝ ∞ (q n) (ball c R))
    (hneg : ∀ n x, x∈ball c R → Laplacian.laplacian (q n) x≤0)
    (hv : ∀ s, 0<s → s<R → IntegrableOn v (ball c s) volume)
    (hlim : ∀ s, 0<s → s<R →
      Tendsto (fun n => ∫ x in ball c s, |q n x-v x|) atTop (𝓝 0))
    {C : ℝ} (hconst : v=ᵐ[(volume : Measure Plane).restrict (ball c R)] (fun _=>C))
    {K : Set Plane} (hK : IsCompact K) (hs : K ⊆ ball c R) :
    Tendsto (fun n => ∫ x in K, -Laplacian.laplacian (q n) x) atTop (𝓝 0) := by
  obtain ⟨r,hr,hrR,hKr⟩ := compact_inside_ball hK hR hs
  apply squeeze_zero (fun n => setIntegral_nonneg hK.measurableSet
    (fun x hx => neg_nonneg.mpr (hneg n x (hs hx)))) ?_
    (disk_source_mass_vanish_of_constant_L1 hr hrR q v hq hneg hv hlim hconst)
  intro n
  have hi := (disk_laplacian_int_smaller hr hrR (hq n)).neg
  exact setIntegral_mono_set hi
    ((ae_restrict_mem measurableSet_ball).mono fun x hx =>
      neg_nonneg.mpr (hneg n x (ball_subset_ball hrR.le hx)))
    (Eventually.of_forall fun _ hx => hKr hx)

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
