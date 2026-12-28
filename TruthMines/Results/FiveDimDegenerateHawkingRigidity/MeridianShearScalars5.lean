/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianShearGaugeDeriv5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

namespace MeridianShear5

variable {S : CompactT2HorizonShell3} (Q : MeridianShear5 S)

lemma forward_deriv_injective {x : Vec5} (hx : x∈S.collarDomain5) :
    Function.Injective (fderiv ℝ Q.forward x) := by
  have hh (v : Vec5) := derivative_inverse_right S.isOpen_collarDomain5 S.isOpen_collarDomain5
    Q.reversed.forward_smooth Q.forward_smooth Q.reversed.forward_maps Q.forward_maps
    (fun _ h => Q.forward_reversed h) (fun _ h => Q.reversed_forward h) (Q.forward_maps hx) v
  intro v w he
  rw [Q.reversed_forward hx] at hh
  exact (hh v).symm.trans ((congr_arg (fderiv ℝ Q.reversed.forward (Q.forward x)) he).trans (hh w))

/-- The full radial derivative of a scalar, not a coordinate surrogate. -/
lemma radialDeriv5_eq_fderiv (S : CompactT2HorizonShell3) {f : Vec5→ℝ} {x : Vec5} :
    S.radialDeriv5 f x=fderiv ℝ f x (S.radialDir5 x) := by
  unfold CompactT2HorizonShell3.radialDeriv5 pderiv5 Coordinate.partialAlong
  conv_rhs => rw [vec5_eq_sum_proj_basis (S.radialDir5 x)]
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

lemma radialDeriv5_pullback_scalar {f F : Vec5→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.collarDomain5)
    (he : ∀ z∈S.collarDomain5,F z=f (Q.forward z)) {x : Vec5} (hx : x∈S.collarDomain5) :
    S.radialDeriv5 F x=S.radialDeriv5 f (Q.forward x) := by
  have hdf := ((hf.contDiffAt (S.isOpen_collarDomain5.mem_nhds (Q.forward_maps hx))).differentiableAt (by simp))
  have hdQ := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))
  have hev : F=ᶠ[𝓝 x] f ∘ Q.forward := by
    filter_upwards [S.isOpen_collarDomain5.mem_nhds hx] with z hz
    exact he z hz
  rw [radialDeriv5_eq_fderiv S,radialDeriv5_eq_fderiv S,hev.fderiv_eq,
    fderiv_comp x hdf hdQ,ContinuousLinearMap.comp_apply,Q.forward_deriv_radial hx]

lemma metric_zero_zero {g : Sym2Field5} {x : Vec5} (hx : x∈S.collarDomain5) :
    Q.metric g x 0 0=g (Q.forward x) 0 0 := by
  have hd := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))
  have h := bilinForm5_pullback hd g (horizonNullGen5 x) (horizonNullGen5 x)
  rw [Q.forward_deriv_K hx] at h
  simpa [metric,bilinForm5,horizonNullGen5,basisVec5,EuclideanSpace.single,Fin.sum_univ_five] using h

lemma metric_surfaceGravity {g : Sym2Field5} (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    S.horizonSurfaceGravity5 (Q.metric g) x=S.horizonSurfaceGravity5 g (Q.forward x) := by
  change -(1/2:ℝ)*S.radialDeriv5 (fun z => Q.metric g z 0 0) x=
    -(1/2:ℝ)*S.radialDeriv5 (fun z => g z 0 0) (Q.forward x)
  rw [Q.radialDeriv5_pullback_scalar (hg.smooth 0 0)
    (fun _ h => Q.metric_zero_zero h) hx]

lemma metric_lapseQuad {g : Sym2Field5} (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    S.horizonLapseQuad5 (Q.metric g) x=S.horizonLapseQuad5 g (Q.forward x) := by
  unfold CompactT2HorizonShell3.horizonLapseQuad5
  rw [Q.radialDeriv5_pullback_scalar (contDiffOn_radialDeriv5 S (hg.smooth 0 0))
    (fun _ h => Q.radialDeriv5_pullback_scalar (hg.smooth 0 0)
      (fun _ h => Q.metric_zero_zero h) h) hx]
  rfl

lemma metric_generator_null {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {x : Vec5} (hx : x∈S.horizonSet5) :
    quadForm5 (Q.metric g x) (horizonNullGen5 x)=0 := by
  have hd := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp))
  unfold quadForm5 metric
  rw [bilinForm5_pullback hd,Q.forward_deriv_K hx.1]
  exact D.horizon_generator_null _ (Q.forward_horizon hx)

lemma metric_null_normal {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {x : Vec5} (hx : x∈S.horizonSet5)
    {v : Vec5} (h0 : v 0=0) (ht : @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) (proj4 v)=0) :
    bilinForm5 (Q.metric g x) (horizonNullGen5 x) v=0 := by
  have hd := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp))
  unfold metric
  rw [bilinForm5_pullback hd,Q.forward_deriv_K hx.1]
  apply D.horizon_null_normal _ (Q.forward_horizon hx)
  · rw [Q.forward_deriv_time hx.1,h0]
  · rw [←radialCovector5_eval (Q.forward_maps hx.1),Q.forward_deriv_radialCovector hx.1,
      radialCovector5_eval hx.1,ht]

lemma metric_section_spacelike {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {q : Vec4} (hq : q∈S.crossSectionSet3)
    {v : Vec4} (ht : @inner ℝ Vec4 _ (S.gradR4 q) v=0) (hv : v≠0) :
    0<quadForm5 (Q.metric g (embed4_5 0 q)) (embed4_5 0 v) := by
  let x := embed4_5 0 q
  let y := Q.forward x
  let w := fderiv ℝ Q.forward x (embed4_5 0 v)
  have hx : x∈S.horizonSet5 := by change proj4 x∈S.crossSectionSet3; rw [show proj4 x=q from proj4_embed4_5 _ _]; exact hq
  have hy := Q.forward_horizon hx
  have hy0 : y 0=0 := by simp [y,x,embed4_5,mkVec5]
  have hw0 : w 0=0 := by rw [show w=fderiv ℝ Q.forward x (embed4_5 0 v) from rfl,Q.forward_deriv_time hx.1]; simp [embed4_5,mkVec5]
  have hwt : @inner ℝ Vec4 _ (S.gradR4 (proj4 y)) (proj4 w)=0 := by
    rw [←radialCovector5_eval hy.1,Q.forward_deriv_radialCovector hx.1,
      radialCovector5_eval hx.1,show proj4 x=q from proj4_embed4_5 _ _,proj4_embed4_5,ht]
  have hwe : w=embed4_5 0 (proj4 w) := by rw [←hw0,embed4_5_proj4]
  have hwn : proj4 w≠0 := by
    intro hz
    have hwz : w=0 := by rw [hwe,hz]; ext i; fin_cases i <;> simp [embed4_5,mkVec5]
    apply hv
    have he : embed4_5 0 v=0 := Q.forward_deriv_injective hx.1 (by change w=fderiv ℝ Q.forward x 0; rw [hwz,map_zero])
    have h := congr_arg proj4 he
    rw [proj4_embed4_5] at h
    rw [show proj4 (0:Vec5)=0 from by ext i; fin_cases i <;> rfl] at h
    exact h
  have hd := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp))
  unfold quadForm5 metric
  rw [bilinForm5_pullback hd]
  change 0<quadForm5 (g y) w
  have hye : embed4_5 0 (proj4 y)=y := by rw [←hy0,embed4_5_proj4]
  rw [hwe]
  have h := D.section_spacelike (proj4 y) hy (proj4 w) hwt hwn
  rw [hye] at h
  exact h

end MeridianShear5
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
