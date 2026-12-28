/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianShearScalars5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

namespace MeridianShear5

variable {S : CompactT2HorizonShell3} (Q : MeridianShear5 S)

def timeTranslate (t : ℝ) (x : Vec5) : Vec5 := x+t • basisVec5 0

lemma timeTranslate_eq_embed (t : ℝ) (x : Vec5) :
    timeTranslate t x=embed4_5 (x 0+t) (proj4 x) := by
  ext i; fin_cases i <;> simp [timeTranslate,embed4_5,mkVec5,proj4,mkVec4,basisVec5,EuclideanSpace.single]

lemma timeTranslate_maps (t : ℝ) : MapsTo (timeTranslate t) S.collarDomain5 S.collarDomain5 := by
  intro x hx
  change proj4 (timeTranslate t x)∈S.U_shell
  rwa [timeTranslate_eq_embed,proj4_embed4_5]

lemma forward_commutes_timeTranslate (t : ℝ) (x : Vec5) :
    Q.forward (timeTranslate t x)=timeTranslate t (Q.forward x) := by
  rw [timeTranslate_eq_embed,timeTranslate_eq_embed]
  rw [Q.forward_time,Q.forward_proj]
  unfold forward
  rw [proj4_embed4_5,embed4_5_zero]

lemma forward_deriv_timeTranslate (t : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) :
    fderiv ℝ Q.forward (timeTranslate t x)=fderiv ℝ Q.forward x := by
  have hd := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))
  have hd' := ((Q.forward_smooth.contDiffAt
    (S.isOpen_collarDomain5.mem_nhds (timeTranslate_maps (S:=S) t hx))).differentiableAt (by simp))
  have hτ (y : Vec5) : HasFDerivAt (timeTranslate t) (ContinuousLinearMap.id ℝ Vec5) y :=
    (hasFDerivAt_id y).add_const (t • basisVec5 0)
  have hl := hd'.hasFDerivAt.comp x (hτ x)
  have hr := (hτ (Q.forward x)).comp x hd.hasFDerivAt
  have he : (Q.forward ∘ timeTranslate t)=timeTranslate t ∘ Q.forward :=
    funext (Q.forward_commutes_timeTranslate t)
  rw [he] at hl
  simpa using hl.unique hr

lemma timeTranslate_deriv (x : Vec5) :
    HasDerivAt (fun t : ℝ => timeTranslate t x) (basisVec5 0) 0 := by
  have h := (hasDerivAt_id (0:ℝ)).smul_const (basisVec5 0)
  simpa [timeTranslate] using h.const_add x

/-- Nonexpansion is pulled back on the actual horizon tangents. The
time-independent shear leaves the tangent differential constant along
the complete affine generator lines. -/
lemma metric_nonexpanding {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {x : Vec5} (hx : x∈S.horizonSet5)
    {u v : Vec4} (hu : @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) u=0)
    (hv : @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) v=0) :
    pderiv5 0 (fun z => bilinForm5 (Q.metric g z) (embed4_5 0 u) (embed4_5 0 v)) x=0 := by
  let y := Q.forward x
  let U := fderiv ℝ Q.forward x (embed4_5 0 u)
  let V := fderiv ℝ Q.forward x (embed4_5 0 v)
  have hy := Q.forward_horizon hx
  have hU0 : U 0=0 := by unfold U; rw [Q.forward_deriv_time hx.1]; simp [embed4_5,mkVec5]
  have hV0 : V 0=0 := by unfold V; rw [Q.forward_deriv_time hx.1]; simp [embed4_5,mkVec5]
  have hue : U=embed4_5 0 (proj4 U) := by rw [←hU0,embed4_5_proj4]
  have hve : V=embed4_5 0 (proj4 V) := by rw [←hV0,embed4_5_proj4]
  have hu' : @inner ℝ Vec4 _ (S.gradR4 (proj4 y)) (proj4 U)=0 := by
    rw [←radialCovector5_eval hy.1,show U=fderiv ℝ Q.forward x (embed4_5 0 u) from rfl,
      Q.forward_deriv_radialCovector hx.1,radialCovector5_eval hx.1,proj4_embed4_5,hu]
  have hv' : @inner ℝ Vec4 _ (S.gradR4 (proj4 y)) (proj4 V)=0 := by
    rw [←radialCovector5_eval hy.1,show V=fderiv ℝ Q.forward x (embed4_5 0 v) from rfl,
      Q.forward_deriv_radialCovector hx.1,radialCovector5_eval hx.1,proj4_embed4_5,hv]
  have he : (fun t : ℝ => bilinForm5 (Q.metric g (timeTranslate t x)) (embed4_5 0 u) (embed4_5 0 v))=
      fun t => bilinForm5 (g (timeTranslate t y)) U V := by
    funext t
    have hxt := timeTranslate_maps (S:=S) t hx.1
    have hd := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hxt)).differentiableAt (by simp))
    unfold metric
    rw [bilinForm5_pullback hd,Q.forward_commutes_timeTranslate,Q.forward_deriv_timeTranslate t hx.1]
  have hx0 : timeTranslate 0 x=x := by simp [timeTranslate]
  have hy0 : timeTranslate 0 y=y := by simp [timeTranslate]
  have hdL : DifferentiableAt ℝ (fun z => bilinForm5 (Q.metric g z) (embed4_5 0 u) (embed4_5 0 v)) (timeTranslate 0 x) := by
    rw [hx0]
    exact ((metricPair_smooth (Q.metric_vacuum D.vacuum) _ _).contDiffAt
      (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp)
  have hdR : DifferentiableAt ℝ (fun z => bilinForm5 (g z) U V) (timeTranslate 0 y) := by
    rw [hy0]
    exact ((metricPair_smooth D.vacuum _ _).contDiffAt
      (S.isOpen_collarDomain5.mem_nhds hy.1)).differentiableAt (by simp)
  have hl := hdL.hasFDerivAt.comp_hasDerivAt 0 (timeTranslate_deriv x)
  have hr := hdR.hasFDerivAt.comp_hasDerivAt 0 (timeTranslate_deriv y)
  change HasDerivAt (fun t => bilinForm5 (Q.metric g (timeTranslate t x)) (embed4_5 0 u) (embed4_5 0 v)) _ 0 at hl
  rw [he,hx0] at hl
  rw [hy0] at hr
  have h := hl.unique hr
  change pderiv5 0 (fun z => bilinForm5 (Q.metric g z) (embed4_5 0 u) (embed4_5 0 v)) x=
    pderiv5 0 (fun z => bilinForm5 (g z) U V) y at h
  rw [h,hue,hve,D.non_expanding _ hy _ _ hu' hv']

/-- All input fields for the native jet theorem are preserved by an
actual translation- and torus-equivariant meridian change. -/
lemma metric_unadapted_data {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    (hκ : ∀ x∈S.horizonSet5,S.horizonSurfaceGravity5 g x=0) :
    FiveDimUnadaptedDegenerateHorizonData S (Q.metric g) Ω₁ Ω₂ where
  vacuum := Q.metric_vacuum D.vacuum
  nonzero_angular_velocity := D.nonzero_angular_velocity
  killing_T := Q.metric_killing D
  gaussian_null_gauge := fun _ h v => Q.metric_gaussian_null_gauge D h v
  horizon_generator_null := fun _ h => Q.metric_generator_null D h
  horizon_null_normal := fun _ h _ h0 h1 => Q.metric_null_normal D h h0 h1
  section_spacelike := fun _ h _ h0 h1 => Q.metric_section_spacelike D h h0 h1
  non_expanding := fun _ h _ _ h0 h1 => Q.metric_nonexpanding D h h0 h1
  zero_mean_surface_gravity := S.totalSurfaceGravityIntegral_eq_zero_of_pointwise _ fun _ h =>
    (Q.metric_surfaceGravity D.vacuum h.1).trans (hκ _ (Q.forward_horizon h))

lemma metric_jet_data {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁))
    (hκ : ∀ x∈S.horizonSet5,S.horizonSurfaceGravity5 g x=0) :
    FiveDimJetHorizonCollarData S (Q.metric g) Ω₁ Ω₂ :=
  UnadaptedReslicing.jet_data_of_affine (Q.metric_unadapted_data D hκ) hΩ₁ hIrr
    (fun _ h => (Q.metric_surfaceGravity D.vacuum h.1).trans (hκ _ (Q.forward_horizon h)))

end MeridianShear5
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
