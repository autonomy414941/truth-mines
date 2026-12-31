/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonLapseRicci

/-!
# Native lapse comparison from two lower horizon jets

The comparison is between two actual smooth vacuum Gaussian-null
collars on the same shell. Equality of their section forms and radial
twists at generator time zero implies equality of the second radial
lapse jets. This is the missing calibration in the positive-spin
reference specialization; it is not part of the input assumptions.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma form_time_eq_sum (m : Matrix I I ℝ) (u : E) :
    form m (e 0) u = ∑ i : I, m 0 i * u i := by
  simp [form, e, Pi.single_apply]

/-- At a radius-zero point the entire generator covector is determined
by the affine Gaussian-null identities. -/
lemma horizon_time_covector_eq {S : HorizonShell4} {Ω : ℝ} {g g' : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hg' : GaussianNullVacuumData4 S Ω g')
    {x : E} (hx : x ∈ S.horizon) (u : E) :
    form (g x) (e 0) u = form (g' x) (e 0) u := by
  have hxc : x ∈ S.collar S.r₀ := ⟨hx.1, by rw [hx.2, abs_zero]; exact S.rad_pos⟩
  let n := S.gradR (proj4 x)
  let a := dot4 n (proj4 u)
  let w := proj4 u - a • n
  have hn : dot4 n n = 1 := S.eikonal _ hx.1
  have hw : dot4 n w = 0 := by
    unfold w
    rw [dot4_eq_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      ← dot4_eq_dotProduct, ← dot4_eq_dotProduct, hn, mul_one]
    exact sub_self a
  have hu : u = u 0 • e 0 + (a • S.radialDir x + embed4 0 w) := by
    have he : a • n + w = proj4 u := by dsimp only [w]; abel
    rw [show S.radialDir x = embed4 0 n from rfl, ← embed4_zero_smul, ← embed4_zero_add, he]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [e]
    · simp [e, proj4]
  have hnull : form (g x) (e 0) (e 0) = 0 := by rw [form_basis, hg.horizon_null x hx]
  have hnull' : form (g' x) (e 0) (e 0) = 0 := by rw [form_basis, hg'.horizon_null x hx]
  rw [form_symm (hg.symmetric x hxc), form_symm (hg'.symmetric x hxc), hu,
    form_add_left, form_smul_left, form_add_left, form_smul_left,
    hg.gaussian_null x hxc, form_symm (hg.symmetric x hxc) (embed4 0 w) (e 0),
    hg.horizon_orthog x hx w hw, hnull,
    form_add_left, form_smul_left, form_add_left, form_smul_left,
    hg'.gaussian_null x hxc, form_symm (hg'.symmetric x hxc) (embed4 0 w) (e 0),
    hg'.horizon_orthog x hx w hw, hnull']

namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

lemma radial_deriv_composed {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f (S.collar S.r₀))
    {z : E} (hz : z ∈ c.spacetimeDomain) :
    D 1 (f ∘ c.spacetimeInverse) z = S.radialDeriv f (c.spacetimeInverse z) := by
  have hF := (c.spacetimeInverse_smooth.contDiffAt
    (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hd := (hf.contDiffAt ((S.collar_isOpen S.r₀).mem_nhds
    (c.spacetimeInverse_mapsTo hz))).differentiableAt (by simp)
  unfold D Coordinate.partialAlong
  rw [fderiv_comp z hd hF, ContinuousLinearMap.comp_apply,
    c.spacetimeInverse_fderiv_radial hz, S.radialDeriv_eq_fderiv]

lemma radial_lapse_second_deriv {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E} (hz : z ∈ c.spacetimeDomain) :
    D 1 (D 1 (fun y => c.metric g y 0 0)) z =
      S.radialDeriv (S.radialDeriv (fun y => g y 0 0)) (c.spacetimeInverse z) := by
  have hs : ContDiffOn ℝ ∞ (S.radialDeriv (fun y => g y 0 0)) (S.collar S.r₀) := by
    have he : S.radialDeriv (fun y => g y 0 0) =
        fun y => fderiv ℝ (fun z => g z 0 0) y (S.radialDir y) :=
      funext (S.radialDeriv_eq_fderiv (fun y => g y 0 0))
    rw [he]
    exact ((hg.smooth 0 0).fderiv_of_isOpen (S.collar_isOpen S.r₀) (by simp)).clm_apply
      (S.radialDir_contDiffOn S.r₀)
  have he : D 1 (fun y => c.metric g y 0 0) =ᶠ[𝓝 z]
      S.radialDeriv (fun y => g y 0 0) ∘ c.spacetimeInverse := by
    filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
    exact c.metric_radial_time_time_deriv hg hy
  rw [D_congr_nhds he]
  exact c.radial_deriv_composed hs hz

lemma horizon_angularMetric_comparison_at_time_zero {g g' : MetricField}
    (hq : ∀ q ∈ S.crossSection, ∀ u w : E4,
      dot4 (S.gradR q) u = 0 → dot4 (S.gradR q) w = 0 →
      sectionForm g q u w = sectionForm g' q u w)
    {z : E} (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (ht : z 0 = 0)
    (a b : Fin 3) : c.angularMetric g z a b = c.angularMetric g' z a b := by
  obtain ⟨u, hu, htu, _⟩ := c.inverse_fderiv_angular hz (e (angularIndex a))
    (by simp [e, angularIndex]) (by fin_cases a <;> simp [e, angularIndex])
  obtain ⟨w, hw, htw, _⟩ := c.inverse_fderiv_angular hz (e (angularIndex b))
    (by simp [e, angularIndex]) (by fin_cases b <;> simp [e, angularIndex])
  let q := c.coord.symm (proj4 z)
  have hq' : q ∈ S.crossSection := ⟨c.inverse_mem_shell hz, (c.inverse_radius hz).trans h0⟩
  have ht' : c.spacetimeInverse z = embed4 0 q := by simp [spacetimeInverse, ht, q]
  have he := hq q hq' u w (by simpa only [ht', proj4_embed4] using htu)
    (by simpa only [ht', proj4_embed4] using htw)
  unfold angularMetric metric
  rw [hu, hw, ht']
  exact he

/-- Matching native radial twists implies matching chart twists: the
moving angular frame contributes no difference because the complete
generator covectors agree at radius zero. -/
lemma horizon_twist_comparison_at_time_zero {Ω : ℝ} {g g' : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hg' : GaussianNullVacuumData4 S Ω g')
    (hh : ∀ q ∈ S.crossSection, ∀ w : E4, dot4 (S.gradR q) w = 0 →
      S.radialDeriv (fun y => form (g y) (e 0) (embed4 0 w)) (embed4 0 q) =
      S.radialDeriv (fun y => form (g' y) (e 0) (embed4 0 w)) (embed4 0 q))
    {z : E} (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (ht : z 0 = 0)
    (a : Fin 3) : c.horizonTwist g a z = c.horizonTwist g' a z := by
  let A := angularIndex a
  let V := fun y : E => fderiv ℝ c.spacetimeInverse y (e A)
  let x := c.spacetimeInverse z
  let F := fun i : I => fun y : E => g y 0 i - g' y 0 i
  let B := fun i : I => F i ∘ c.spacetimeInverse
  let P := fun y : E => ∑ i : I, B i y * V y i
  let Q := fun y : E => ∑ i : I, B i y * V z i
  let M := fun y : E => c.metric g y 0 A - c.metric g' y 0 A
  have hF (i : I) : ContDiffOn ℝ ∞ (F i) (S.collar S.r₀) :=
    (hg.smooth 0 i).sub (hg'.smooth 0 i)
  have hB (i : I) : DifferentiableAt ℝ (B i) z :=
    (((hF i).comp c.spacetimeInverse_smooth c.spacetimeInverse_mapsTo).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hv : ContDiffOn ℝ ∞ V c.spacetimeDomain :=
    (c.spacetimeInverse_smooth.fderiv_of_isOpen c.spacetimeDomain_open (by simp)).clm_apply contDiffOn_const
  have hV (i : I) : DifferentiableAt ℝ (fun y => V y i) z :=
    (((contDiffOn_pi.mp hv) i).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hzero (i : I) : B i z = 0 := by
    change g x 0 i - g' x 0 i = 0
    have h := horizon_time_covector_eq hg hg' (c.inverse_horizon hz h0) (e i)
    exact sub_eq_zero.mpr (by simpa only [form_basis] using h)
  have he : M =ᶠ[𝓝 z] P := by
    filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
    unfold M P B F V metric
    rw [c.spacetimeInverse_fderiv_time hy, form_time_eq_sum, form_time_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp_apply]; ring
  have hDPQ : D 1 P z = D 1 Q z := by
    change Coordinate.partialAlong e 1 P z = Coordinate.partialAlong e 1 Q z
    unfold P Q
    rw [Coordinate.partialAlong_sum e Finset.univ (fun i _ => (hB i).fun_mul (hV i)),
      Coordinate.partialAlong_sum e Finset.univ (fun i _ => (hB i).fun_mul (differentiableAt_const _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Coordinate.partialAlong_mul e (hB i) (hV i), Coordinate.partialAlong_mul e (hB i) (differentiableAt_const _),
      hzero i, zero_mul, zero_mul, add_zero]
  obtain ⟨w, hw, htw, _⟩ := c.inverse_fderiv_angular hz (e A)
    (by simp [A, e, angularIndex]) (by fin_cases a <;> simp [A, e, angularIndex])
  let q := c.coord.symm (proj4 z)
  have hq' : q ∈ S.crossSection := ⟨c.inverse_mem_shell hz, (c.inverse_radius hz).trans h0⟩
  have hx : x = embed4 0 q := by simp [x, spacetimeInverse, ht, q]
  have htw' : dot4 (S.gradR q) w = 0 := by
    simpa only [show c.spacetimeInverse z = x from rfl, hx, proj4_embed4] using htw
  let f := fun y : E => form (g y) (e 0) (embed4 0 w)
  let f' := fun y : E => form (g' y) (e 0) (embed4 0 w)
  have hfs : ContDiffOn ℝ ∞ f (S.collar S.r₀) := by
    simp only [f, form_time_eq_sum]
    exact ContDiffOn.sum fun i _ => (hg.smooth 0 i).mul contDiffOn_const
  have hfs' : ContDiffOn ℝ ∞ f' (S.collar S.r₀) := by
    simp only [f', form_time_eq_sum]
    exact ContDiffOn.sum fun i _ => (hg'.smooth 0 i).mul contDiffOn_const
  have hQ : Q = (fun y => f y - f' y) ∘ c.spacetimeInverse := by
    funext y
    simp only [Q, B, F, V, hw, Function.comp_apply, f, f', form_time_eq_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hDM : D 1 M z = c.horizonTwist g a z - c.horizonTwist g' a z := by
    change Coordinate.partialAlong e 1 M z = _
    unfold M
    have hd : DifferentiableAt ℝ (fun y => c.metric g y 0 A) z :=
      ((c.metric_smooth hg 0 A).contDiffAt (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
    have hd' : DifferentiableAt ℝ (fun y => c.metric g' y 0 A) z :=
      ((c.metric_smooth hg' 0 A).contDiffAt (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
    rw [Coordinate.partialAlong_sub e hd hd']
    rfl
  have hD := (D_congr_nhds he 1).trans hDPQ
  rw [hDM, hQ, c.radial_deriv_composed (hfs.sub hfs') hz] at hD
  change _ = S.radialDeriv (fun y => f y - f' y) x at hD
  have hxc : x ∈ S.collar S.r₀ := c.spacetimeInverse_mapsTo hz
  rw [S.radialDeriv_eq_fderiv, fderiv_fun_sub
    ((hfs.contDiffAt ((S.collar_isOpen S.r₀).mem_nhds hxc)).differentiableAt (by simp))
    ((hfs'.contDiffAt ((S.collar_isOpen S.r₀).mem_nhds hxc)).differentiableAt (by simp)),
    _root_.sub_apply, ← S.radialDeriv_eq_fderiv, ← S.radialDeriv_eq_fderiv, hx,
    hh q hq' w htw', sub_self] at hD
  exact sub_eq_zero.mp hD

theorem horizon_lapse_comparison_chart {Ω : ℝ} {g g' : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hg' : GaussianNullVacuumData4 S Ω g') (hΩ : Ω ≠ 0)
    (hq : ∀ q ∈ S.crossSection, ∀ u w : E4,
      dot4 (S.gradR q) u = 0 → dot4 (S.gradR q) w = 0 →
      sectionForm g q u w = sectionForm g' q u w)
    (hh : ∀ q ∈ S.crossSection, ∀ w : E4, dot4 (S.gradR q) w = 0 →
      S.radialDeriv (fun y => form (g y) (e 0) (embed4 0 w)) (embed4 0 q) =
      S.radialDeriv (fun y => form (g' y) (e 0) (embed4 0 w)) (embed4 0 q))
    {z : E} (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) :
    D 1 (D 1 (fun y => c.metric g y 0 0)) z =
      D 1 (D 1 (fun y => c.metric g' y 0 0)) z := by
  have hcq (x : E) (hx : x ∈ c.spacetimeDomain) (hx0 : x 1 = 0) :
      c.angularMetric g x = c.angularMetric g' x := by
    let y := HorizonShell4.vTranslationFlow (-x 0) x
    have hy : y ∈ c.spacetimeDomain := hx
    have hy0 : y 1 = 0 := hx0
    have hyt : y 0 = 0 := by simp [y, HorizonShell4.vTranslationFlow]
    ext a b
    have h1 := c.horizon_angularMetric_invariant hg hΩ a b (-x 0) x hx hx0
    have h2 := c.horizon_angularMetric_invariant hg' hΩ a b (-x 0) x hx hx0
    change c.angularMetric g y a b = c.angularMetric g x a b at h1
    change c.angularMetric g' y a b = c.angularMetric g' x a b at h2
    exact h1.symm.trans ((c.horizon_angularMetric_comparison_at_time_zero hq hy hy0 hyt a b).trans h2)
  have hct (x : E) (hx : x ∈ c.spacetimeDomain) (hx0 : x 1 = 0) (a : Fin 3) :
      c.horizonTwist g a x = c.horizonTwist g' a x := by
    let y := HorizonShell4.vTranslationFlow (-x 0) x
    have hy : y ∈ c.spacetimeDomain := hx
    have hy0 : y 1 = 0 := hx0
    have hyt : y 0 = 0 := by simp [y, HorizonShell4.vTranslationFlow]
    have h1 := c.horizon_twist_invariant hg hΩ a (-x 0) x hx hx0
    have h2 := c.horizon_twist_invariant hg' hΩ a (-x 0) x hx hx0
    change c.horizonTwist g a y = c.horizonTwist g a x at h1
    change c.horizonTwist g' a y = c.horizonTwist g' a x at h2
    rw [← h1, ← h2]
    exact c.horizon_twist_comparison_at_time_zero hg hg' hh hy hy0 hyt a
  have hcu (x : E) (hx : x ∈ c.spacetimeDomain) (hx0 : x 1 = 0) (a : Fin 3) :
      c.raisedHorizonTwist g a x = c.raisedHorizonTwist g' a x := by
    unfold raisedHorizonTwist
    simp_rw [hcq x hx hx0, hct x hx hx0]
  have hDq (a b d : Fin 3) :
      angularD d (fun y => c.angularMetric g y a b) z =
        angularD d (fun y => c.angularMetric g' y a b) z :=
    D_tangent_congr c.spacetimeDomain_open
      (c.metric_smooth hg (angularIndex a) (angularIndex b))
      (c.metric_smooth hg' (angularIndex a) (angularIndex b))
      (fun y hy hr => congrFun (congrFun (hcq y hy hr) a) b) hz h0 (angularIndex_ne_radial d)
  have hΓ (a b d : Fin 3) : c.angularConnection g z a b d = c.angularConnection g' z a b d := by
    unfold angularConnection Coordinate.christoffel
    simp_rw [hcq z hz h0, hDq]
  have hDu (a : Fin 3) : angularD a (c.raisedHorizonTwist g a) z =
      angularD a (c.raisedHorizonTwist g' a) z :=
    D_tangent_congr c.spacetimeDomain_open (c.raisedHorizonTwist_smooth hg a)
      (c.raisedHorizonTwist_smooth hg' a) (fun y hy hr => hcu y hy hr a)
      hz h0 (angularIndex_ne_radial a)
  have hnorm : c.horizonTwistNormSq g z = c.horizonTwistNormSq g' z := by
    unfold horizonTwistNormSq
    simp_rw [hct z hz h0, hcu z hz h0]
  have hdiv : c.horizonTwistDivergence g z = c.horizonTwistDivergence g' z := by
    unfold horizonTwistDivergence
    simp_rw [hDu, hΓ, hcu z hz h0]
  rw [c.horizon_radial_lapse_eq hg hΩ hz h0, c.horizon_radial_lapse_eq hg' hΩ hz h0,
    hnorm, hdiv]

end NormalChart4

/-- Coordinate-independent equality of the second radial lapse jets
for two true periodic vacuum collars with the same horizon section
metric and the same first radial twist. In particular the hypothesis
of a calibrated lapse can be recovered from the actual reference
metric without supplying it as a third matching condition. -/
theorem horizon_radial_lapse_comparison {S : HorizonShell4} {Ω : ℝ} {g g' : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hg' : GaussianNullVacuumData4 S Ω g') (hΩ : Ω ≠ 0)
    (hq : ∀ q ∈ S.crossSection, ∀ u w : E4,
      dot4 (S.gradR q) u = 0 → dot4 (S.gradR q) w = 0 →
      sectionForm g q u w = sectionForm g' q u w)
    (hh : ∀ q ∈ S.crossSection, ∀ w : E4, dot4 (S.gradR q) w = 0 →
      S.radialDeriv (fun y => form (g y) (e 0) (embed4 0 w)) (embed4 0 q) =
      S.radialDeriv (fun y => form (g' y) (e 0) (embed4 0 w)) (embed4 0 q))
    (q : E4) (h : q ∈ S.crossSection) :
    S.radialDeriv (S.radialDeriv (fun y => g y 0 0)) (embed4 0 q) =
      S.radialDeriv (S.radialDeriv (fun y => g' y 0 0)) (embed4 0 q) := by
  obtain ⟨c, hc⟩ := exists_normalChart4 S h
  let z := embed4 0 (c.coord q)
  have hz : z ∈ c.spacetimeDomain := by
    change proj4 z ∈ c.coord.target
    rw [proj4_embed4]
    exact c.coord.map_source hc
  have h0 : z 1 = 0 := by
    change c.coord q 0 = 0
    rw [c.fromNormal, HorizonShell4.normalCoordinates_zero]
    exact h.2
  have hx : c.spacetimeInverse z = embed4 0 q := by
    simp only [NormalChart4.spacetimeInverse, z, embed4_zero_coord, proj4_embed4,
      c.coord.left_inv hc]
  have he := c.horizon_lapse_comparison_chart hg hg' hΩ hq hh hz h0
  rw [c.radial_lapse_second_deriv hg hz, c.radial_lapse_second_deriv hg' hz, hx] at he
  exact he

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
