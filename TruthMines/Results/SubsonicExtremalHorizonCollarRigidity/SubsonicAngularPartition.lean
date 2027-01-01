/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicHelicalFrameGeometry
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Finite angular charts and radially constant smooth weights

The actual compact horizon section has a finite normal-chart cover. A
smooth partition of unity in the ambient Euclidean space, restricted to
the section and pulled back by the eikonal retraction, gives weights
constant in both affine radius and generator time. Their supports have
a common positive normal-chart strip thickness.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Function Metric
open scoped ContDiff Manifold Topology BigOperators

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace HorizonShell4

variable (S : HorizonShell4)

/-- The shell gradient is a unit vector for the frozen Euclidean
quadratic form, and hence has sup norm at most one. -/
lemma norm_gradR_le_one {q : E4} (hq : q ∈ S.U_shell) : ‖S.gradR q‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro a
  have hsum : ∑ b : I4, S.gradR q b ^ 2 = 1 := by
    simpa [dot4, gradR, pow_two] using S.eikonal q hq
  have hle : S.gradR q a ^ 2 ≤ ∑ b : I4, S.gradR q b ^ 2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg (S.gradR q b)) (mem_univ a)
  rw [hsum] at hle
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

/-- The true normal rays move at most their affine parameter in the
coordinate sup norm. -/
lemma dist_normalRay_le {q : E4} (hq : q ∈ S.U_shell) (r : ℝ) :
    dist (S.normalRay r q) q ≤ |r| := by
  rw [dist_eq_norm, normalRay, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (S.norm_gradR_le_one hq)

/-- Closed finite angular chart data, obtained below from the actual
compact horizon section. -/
structure AngularPartition where
  n : ℕ
  chart : Fin n → NormalChart4 S
  weight : Fin n → E4 → ℝ
  radius : ℝ
  rad_pos : 0 < radius
  rad_le : radius ≤ S.r₀
  smooth : ∀ i, ContDiff ℝ ∞ (weight i)
  nonneg : ∀ i q, 0 ≤ weight i q
  sum_one : ∀ q ∈ S.crossSection, ∑ i : Fin n, weight i q = 1
  subordinate_strip : ∀ i q, q ∈ S.crossSection → q ∈ tsupport (weight i) →
    ∀ r : ℝ, |r| < radius → S.normalRay r q ∈ (chart i).coord.source

/-- Construct the finite smooth angular partition with one positive
strip thickness, using actual normal charts and ambient smooth
partitions of unity. -/
theorem exists_angularPartition : Nonempty (S.AngularPartition) := by
  classical
  have hlocal (q : S.crossSection) :
      ∃ (c : NormalChart4 S) (ρ : ℝ), 0 < ρ ∧
      ball (q : E4) (2 * ρ) ⊆ c.coord.source := by
    obtain ⟨c, hc⟩ := exists_normalChart4 S q.2
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp c.coord.open_source _ hc
    refine ⟨c, η / 2, by linarith, ?_⟩
    rw [show 2 * (η / 2) = η by ring]
    exact hball
  choose chart radius hpos hball using hlocal
  have hcover : S.crossSection ⊆ ⋃ q : S.crossSection, ball (q : E4) (radius q) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hpos ⟨x, hx⟩)⟩
  obtain ⟨J, hJ⟩ := S.compact_section.elim_finite_subcover
    (fun q : S.crossSection => ball (q : E4) (radius q)) (fun _ => isOpen_ball) hcover
  let n := Fintype.card (↥J)
  let ix : Fin n ≃ ↥J := (Fintype.equivFin _).symm
  let q (i : Fin n) : S.crossSection := (ix i).1
  let U (i : Fin n) : Set E4 := ball (q i : E4) (radius (q i))
  have hU : S.crossSection ⊆ ⋃ i : Fin n, U i := by
    intro x hx
    obtain ⟨y, hyJ, hxy⟩ := mem_iUnion₂.mp (hJ hx)
    refine mem_iUnion.mpr ⟨ix.symm ⟨y, hyJ⟩, ?_⟩
    simpa [U, q] using hxy
  obtain ⟨w, hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, E4)) S.compact_section.isClosed U (fun _ => isOpen_ball) hU
  let A : Finset ℝ := insert S.r₀ (univ.image fun i : Fin n => radius (q i))
  have hA : A.Nonempty := ⟨S.r₀, mem_insert_self ..⟩
  let ε := A.min' hA
  have hε : 0 < ε := by
    have hm : ε ∈ A := A.min'_mem hA
    rcases mem_insert.mp hm with h | h
    · simpa [h] using S.rad_pos
    · obtain ⟨i, _, hi⟩ := mem_image.mp h
      exact hi ▸ hpos (q i)
  have hεS : ε ≤ S.r₀ := A.min'_le _ (mem_insert_self ..)
  have hεi (i : Fin n) : ε ≤ radius (q i) :=
    A.min'_le _ (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, rfl⟩))
  refine ⟨⟨n, fun i => chart (q i), fun i x => w i x, ε, hε, hεS, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    exact (w i).contMDiff.contDiff
  · exact w.nonneg
  · intro x hx
    simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one hx
  · intro i x hx hs r hr
    have hxu : x ∈ U i := hw i hs
    apply hball (q i)
    change dist (S.normalRay r x) (q i : E4) < 2 * radius (q i)
    have hdist : dist x (q i : E4) < radius (q i) := hxu
    have hd := S.dist_normalRay_le hx.1 r
    have htriangle := dist_triangle (S.normalRay r x) x (q i : E4)
    linarith [hεi i]

namespace AngularPartition

variable {S : HorizonShell4} (p : S.AngularPartition)

/-- A genuine angular weight on the shell, pulled back by the
specified normal retraction. -/
def liftedWeight (i : Fin p.n) (X : E4) : ℝ :=
  p.weight i (S.normalProjection X)

lemma liftedWeight_smooth (i : Fin p.n) :
    ContDiffOn ℝ ∞ (p.liftedWeight i) S.U_shell :=
  (p.smooth i).comp_contDiffOn S.normalProjection_smooth

lemma liftedWeight_sum_one {X : E4} (hX : X ∈ S.U_shell) :
    ∑ i : Fin p.n, p.liftedWeight i X = 1 :=
  p.sum_one _ (S.normalProjection_mem hX)

lemma liftedWeight_nonneg (i : Fin p.n) (X : E4) : 0 ≤ p.liftedWeight i X :=
  p.nonneg i _

lemma liftedWeight_normalRay (i : Fin p.n) {q : E4} (hq : q ∈ S.crossSection)
    {r : ℝ} (hr : |r| < S.r₀) :
    p.liftedWeight i (S.normalRay r q) = p.weight i q := by
  rw [liftedWeight, S.normalProjection_normalRay hq hr]

theorem liftedWeight_fderiv_radial (i : Fin p.n) {X : E4} (hX : X ∈ S.U_shell) :
    fderiv ℝ (p.liftedWeight i) X (S.gradR X) = 0 := by
  have hP : DifferentiableAt ℝ S.normalProjection X :=
    (S.normalProjection_smooth.contDiffAt
      (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)
  have hw := (p.smooth i).differentiable (by simp) (S.normalProjection X)
  change fderiv ℝ (p.weight i ∘ S.normalProjection) X (S.gradR X) = 0
  rw [fderiv_comp X hw hP, ContinuousLinearMap.comp_apply,
    S.normalProjection_fderiv_radial hX, map_zero]

theorem liftedWeight_active_chart (i : Fin p.n) {X : E4} (hX : X ∈ S.U_shell)
    (hr : |S.r_fn X| < p.radius) (hw : p.liftedWeight i X ≠ 0) :
    X ∈ (p.chart i).coord.source := by
  have hs : S.normalProjection X ∈ tsupport (p.weight i) :=
    subset_tsupport _ hw
  have h := p.subordinate_strip i (S.normalProjection X)
    (S.normalProjection_mem hX) hs (S.r_fn X) hr
  rwa [S.normalProjection_ray hX] at h

/-- Pull the same angular partition back to the actual spacetime collar. -/
def spacetimeWeight (i : Fin p.n) (z : E) : ℝ := p.liftedWeight i (proj4 z)

lemma spacetimeWeight_smooth (i : Fin p.n) (ε : ℝ) :
    ContDiffOn ℝ ∞ (p.spacetimeWeight i) (S.collar ε) :=
  (p.liftedWeight_smooth i).comp contDiff_proj4.contDiffOn (fun _ hz => hz.1)

lemma spacetimeWeight_sum_one {ε : ℝ} {z : E} (hz : z ∈ S.collar ε) :
    ∑ i : Fin p.n, p.spacetimeWeight i z = 1 :=
  p.liftedWeight_sum_one hz.1

lemma spacetimeWeight_time_translate (i : Fin p.n) (t : ℝ) (z : E) :
    p.spacetimeWeight i (HorizonShell4.vTranslationFlow t z) = p.spacetimeWeight i z := by
  simp [spacetimeWeight, HorizonShell4.vTranslationFlow]

theorem spacetimeWeight_radialDeriv (i : Fin p.n) {ε : ℝ} {z : E}
    (hz : z ∈ S.collar ε) : S.radialDeriv (p.spacetimeWeight i) z = 0 := by
  have hw : DifferentiableAt ℝ (p.liftedWeight i) (proj4 z) :=
    ((p.liftedWeight_smooth i).contDiffAt (S.isOpen_shell.mem_nhds hz.1)).differentiableAt
      (by simp)
  rw [S.radialDeriv_eq_fderiv]
  change fderiv ℝ (p.liftedWeight i ∘ proj4CLM) z (S.radialDir z) = 0
  have hw' : DifferentiableAt ℝ (p.liftedWeight i) (proj4CLM z) := hw
  have hd : fderiv ℝ (p.liftedWeight i ∘ ⇑proj4CLM) z =
      (fderiv ℝ (p.liftedWeight i) (proj4CLM z)).comp proj4CLM := by
    rw [fderiv_comp z hw' proj4CLM.differentiableAt, proj4CLM.fderiv]
  rw [hd, ContinuousLinearMap.comp_apply, proj4CLM_apply, proj4CLM_apply,
    radialDir, proj4_embed4, p.liftedWeight_fderiv_radial i hz.1]

/-- The closed radial strip obtained as the image of a compact
section times a bounded interval. -/
def compactStrip (S : HorizonShell4) (a : ℝ) : Set E4 :=
  (fun t : ℝ × E4 => S.normalRay t.1 t.2) '' (Icc (-a) a ×ˢ S.crossSection)

lemma compactStrip_compact (S : HorizonShell4) (a : ℝ) : IsCompact (compactStrip S a) := by
  apply (isCompact_Icc.prod S.compact_section).image_of_continuousOn
  have hm : MapsTo (Prod.snd : ℝ × E4 → E4) (Icc (-a) a ×ˢ S.crossSection) S.U_shell :=
    fun _ ht => ht.2.1
  exact continuous_snd.continuousOn.add
    (continuous_fst.continuousOn.smul (S.gradR_contDiffOn.continuousOn.comp
      continuous_snd.continuousOn hm))

lemma compactStrip_sub_shell (S : HorizonShell4) {a : ℝ} (ha : a < S.r₀) :
    compactStrip S a ⊆ S.U_shell := by
  rintro X ⟨⟨r, q⟩, ⟨hr, hq⟩, rfl⟩
  exact S.normalRay_mem hq (abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩)

/-- The first angular-weight derivative is uniformly bounded on any
strictly smaller closed normal strip. Compactness supplies one bound
for the entire finite family. -/
theorem liftedWeight_derivative_bound {a : ℝ} (ha : a < S.r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : Fin p.n, ∀ X ∈ compactStrip S a,
      ‖fderiv ℝ (p.liftedWeight i) X‖ ≤ C := by
  classical
  have hb (i : Fin p.n) : ∃ C : ℝ, ∀ X ∈ compactStrip S a,
      ‖fderiv ℝ (p.liftedWeight i) X‖ ≤ C := by
    apply (compactStrip_compact S a).exists_bound_of_continuousOn
    exact ((p.liftedWeight_smooth i).fderiv_of_isOpen S.isOpen_shell
      (m := 0) (by simp)).continuousOn.mono (compactStrip_sub_shell S ha)
  choose C hC using hb
  refine ⟨∑ i : Fin p.n, max 0 (C i), sum_nonneg (fun _ _ => le_max_left ..), ?_⟩
  intro i X hX
  exact (hC i X hX).trans ((le_max_right _ _).trans
    (single_le_sum (fun j _ => le_max_left 0 (C j)) (mem_univ i)))

end AngularPartition
end HorizonShell4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
