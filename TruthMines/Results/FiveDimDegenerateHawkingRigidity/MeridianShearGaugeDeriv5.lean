/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianShearGauge5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

namespace MeridianShear5

variable {S : CompactT2HorizonShell3} (Q : MeridianShear5 S)

lemma forward_deriv_time {x : Vec5} (hx : x∈S.collarDomain5) (v : Vec5) :
    fderiv ℝ Q.forward x v 0=v 0 := by
  have hd := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))
  have h := (proj5CLM 0).hasFDerivAt.comp x hd.hasFDerivAt
  have he : (fun z => (proj5CLM 0) (Q.forward z))=fun z => (proj5CLM 0) z :=
    funext fun z => Q.forward_time z
  change HasFDerivAt (fun z => (proj5CLM 0) (Q.forward z)) _ x at h
  rw [he] at h
  exact DFunLike.congr_fun (h.unique (proj5CLM 0).hasFDerivAt) v

lemma forward_deriv_radialCovector {x : Vec5} (hx : x∈S.collarDomain5) (v : Vec5) :
    radialCovector5 S (Q.forward x) (fderiv ℝ Q.forward x v)=radialCovector5 S x v := by
  let r := fun z : Vec5 => S.r_fn (proj4 z)
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) r S.collarDomain5 :=
    S.smooth_r.comp contDiff_proj4.contDiffOn (fun _ h => h)
  have hd := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))
  have hR := ((hr.contDiffAt (S.isOpen_collarDomain5.mem_nhds (Q.forward_maps hx))).differentiableAt (by simp))
  have h := hR.hasFDerivAt.comp x hd.hasFDerivAt
  have he : (r ∘ Q.forward)=ᶠ[𝓝 x] r := by
    filter_upwards [S.isOpen_collarDomain5.mem_nhds hx] with z hz
    exact Q.forward_r hz
  have hdx := ((hr.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))
  have hh := DFunLike.congr_fun ((h.congr_of_eventuallyEq he.symm).unique hdx.hasFDerivAt) v
  exact hh

/-- Time lines are fixed up to a time-independent change of spatial
coordinates, so the actual affine generator is preserved. -/
lemma forward_deriv_K {x : Vec5} (hx : x∈S.collarDomain5) :
    fderiv ℝ Q.forward x (horizonNullGen5 x)=horizonNullGen5 (Q.forward x) := by
  let γ := fun t : ℝ => embed4_5 (x 0+t) (proj4 x)
  have hγ : HasDerivAt γ (basisVec5 0) 0 := by
    apply hasDerivAt_vec5_of_coords
    intro i; fin_cases i
    · simpa [γ,embed4_5,mkVec5,basisVec5,EuclideanSpace.single] using
        (hasDerivAt_id (0:ℝ)).const_add (x 0)
    all_goals simp [γ,embed4_5,mkVec5,basisVec5,EuclideanSpace.single]
    all_goals exact hasDerivAt_const _ _
  have h0 : γ 0=x := by simp [γ,embed4_5_proj4]
  have hd := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))
  have hd' : DifferentiableAt ℝ Q.forward (γ 0) := by rwa [h0]
  have hh := hd'.hasFDerivAt.comp_hasDerivAt 0 hγ
  have he : (Q.forward ∘ γ)=fun t => embed4_5 (Q.forward x 0+t) (proj4 (Q.forward x)) := by
    funext t
    change Q.forward (γ t)=_
    unfold γ
    rw [show Q.forward x 0=x 0 from Q.forward_time x,Q.forward_proj]
    unfold forward
    rw [proj4_embed4_5]
    simp [embed4_5_zero]
  have hr : HasDerivAt (fun t : ℝ => embed4_5 (Q.forward x 0+t) (proj4 (Q.forward x)))
      (basisVec5 0) 0 := by
    apply hasDerivAt_vec5_of_coords
    intro i; fin_cases i
    · simpa [embed4_5,mkVec5,basisVec5,EuclideanSpace.single] using
        (hasDerivAt_id (0:ℝ)).const_add (Q.forward x 0)
    all_goals simp [embed4_5,mkVec5,basisVec5,EuclideanSpace.single]
    all_goals exact hasDerivAt_const _ _
  rw [he,h0] at hh
  exact hh.unique hr

lemma ray_at_time_deriv (u : ℝ) (q : Vec4) (r : ℝ) :
    HasDerivAt (fun t : ℝ => embed4_5 u (radialRay S t q)) (embed4_5 0 (S.gradR4 q)) r := by
  apply hasDerivAt_vec5_of_coords
  intro i
  fin_cases i
  · exact hasDerivAt_const _ _
  · change HasDerivAt (fun t : ℝ=>q 0+t*S.gradR4 q 0) (S.gradR4 q 0) r
    simpa using ((hasDerivAt_id r).mul_const (S.gradR4 q 0)).const_add (q 0)
  · change HasDerivAt (fun t : ℝ=>q 1+t*S.gradR4 q 1) (S.gradR4 q 1) r
    simpa using ((hasDerivAt_id r).mul_const (S.gradR4 q 1)).const_add (q 1)
  · change HasDerivAt (fun t : ℝ=>q 2+t*S.gradR4 q 2) (S.gradR4 q 2) r
    simpa using ((hasDerivAt_id r).mul_const (S.gradR4 q 2)).const_add (q 2)
  · change HasDerivAt (fun t : ℝ=>q 3+t*S.gradR4 q 3) (S.gradR4 q 3) r
    simpa using ((hasDerivAt_id r).mul_const (S.gradR4 q 3)).const_add (q 3)

/-- The real radial null field is preserved everywhere because the
meridian invariant is constant on the tubular Euclidean rays. -/
lemma forward_deriv_radial {x : Vec5} (hx : x∈S.collarDomain5) :
    fderiv ℝ Q.forward x (S.radialDir5 x)=S.radialDir5 (Q.forward x) := by
  let q := retractSection S (proj4 x)
  let r := S.r_fn (proj4 x)
  let a := Q.χ₁ (S.y_fn q)
  let b := Q.χ₂ (S.y_fn q)
  let q' := rotT2_4 a b q
  let γ := fun t : ℝ => embed4_5 (x 0) (radialRay S t q)
  let δ := fun t : ℝ => embed4_5 (x 0) (radialRay S t q')
  have hq := retractSection_mem S hx
  have hq' := crossSection_rot S hq a b
  have hr : r∈Ioo (-S.r₀) S.r₀ := abs_lt.mp (S.r_bounds _ hx)
  have hγ0 : γ r=x := by
    change embed4_5 (x 0) (radialRay S r q)=x
    rw [show radialRay S r q=proj4 x from S.retract_ray_eq _ hx]
    exact embed4_5_proj4 x
  have hγ := ray_at_time_deriv (S:=S) (x 0) q r
  have hδ := ray_at_time_deriv (S:=S) (x 0) q' r
  have he (t : ℝ) (ht : t∈Ioo (-S.r₀) S.r₀) :
      Q.forward (γ t)=δ t := by
    have hyt := S.ray_y_fn q hq.1 hq.2 t ht
    unfold γ δ forward
    rw [proj4_embed4_5,show S.y_fn (radialRay S t q)=S.y_fn q from hyt]
    change embed4_5 (x 0) (rotT2_4 a b (q+t • S.gradR4 q))=
      embed4_5 (x 0) (rotT2_4 a b q+t • S.gradR4 q')
    rw [rotT2_4_linear_add,rotT2_4_linear_smul,←S.gradR4_rotT2_4 a b hq.1]
  have hev : (Q.forward ∘ γ)=ᶠ[𝓝 r] δ := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact he t ht
  have hd := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))
  have hd' : DifferentiableAt ℝ Q.forward (γ r) := by rwa [hγ0]
  have hh := hd'.hasFDerivAt.comp_hasDerivAt r hγ
  have h := (hh.congr_of_eventuallyEq hev.symm).unique hδ
  have hγr : S.radialDir5 x=embed4_5 0 (S.gradR4 q) := by
    rw [←hγ0]
    unfold γ CompactT2HorizonShell3.radialDir5
    rw [proj4_embed4_5]
    unfold radialRay
    rw [S.gradR4_ray_eq hq.1 hq.2 hr]
  have hδ0 : Q.forward x=δ r := by rw [←hγ0]; exact he r hr
  have hδr : S.radialDir5 (Q.forward x)=embed4_5 0 (S.gradR4 q') := by
    rw [hδ0]
    unfold δ CompactT2HorizonShell3.radialDir5
    rw [proj4_embed4_5]
    unfold radialRay
    rw [S.gradR4_ray_eq hq'.1 hq'.2 hr]
  rw [hγ0] at h
  rwa [hγr,hδr]

lemma metric_gaussian_null_gauge {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {x : Vec5} (hx : x∈S.collarDomain5) (v : Vec5) :
    bilinForm5 (Q.metric g x) (S.radialDir5 x) v=v 0 := by
  have hd := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))
  rw [metric,bilinForm5_pullback hd,Q.forward_deriv_radial hx,
    D.gaussian_null_gauge _ (Q.forward_maps hx),Q.forward_deriv_time hx]

end MeridianShear5
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
