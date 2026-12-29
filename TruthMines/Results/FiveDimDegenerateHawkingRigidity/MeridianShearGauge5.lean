/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianShearOrthogonality5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.GivenAffineReslicing5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- Genuine torus-equivariant angular shear on the entire ambient
collar. Angles are functions of the globally smooth meridian invariant. -/
structure MeridianShear5 (S : CompactT2HorizonShell3) where
  χ₁ : ℝ→ℝ
  χ₂ : ℝ→ℝ
  smooth₁ : ContDiffOn ℝ (⊤ : ℕ∞) χ₁ (Icc (-1:ℝ) 1)
  smooth₂ : ContDiffOn ℝ (⊤ : ℕ∞) χ₂ (Icc (-1:ℝ) 1)

namespace MeridianShear5

variable {S : CompactT2HorizonShell3} (Q : MeridianShear5 S)

def forward (x : Vec5) : Vec5 :=
  embed4_5 (x 0) (rotT2_4 (Q.χ₁ (S.y_fn (proj4 x))) (Q.χ₂ (S.y_fn (proj4 x))) (proj4 x))

def reversed : MeridianShear5 S where
  χ₁ := -Q.χ₁
  χ₂ := -Q.χ₂
  smooth₁ := Q.smooth₁.neg
  smooth₂ := Q.smooth₂.neg

@[simp] lemma forward_time (x : Vec5) : Q.forward x 0=x 0 := by simp [forward,embed4_5,mkVec5]

@[simp] lemma forward_proj (x : Vec5) :
    proj4 (Q.forward x)=rotT2_4 (Q.χ₁ (S.y_fn (proj4 x))) (Q.χ₂ (S.y_fn (proj4 x))) (proj4 x) := by
  unfold forward; rw [proj4_embed4_5]

lemma forward_maps : MapsTo Q.forward S.collarDomain5 S.collarDomain5 := by
  intro x hx; change proj4 (Q.forward x)∈S.U_shell
  rw [Q.forward_proj]
  exact S.rot_invariant_shell _ _ hx

lemma forward_r {x : Vec5} (hx : x∈S.collarDomain5) :
    S.r_fn (proj4 (Q.forward x))=S.r_fn (proj4 x) := by
  rw [Q.forward_proj,S.rot_invariant_r _ _ _ hx]

lemma forward_y {x : Vec5} (hx : x∈S.collarDomain5) :
    S.y_fn (proj4 (Q.forward x))=S.y_fn (proj4 x) := by
  rw [Q.forward_proj,S.rot_invariant_y _ _ _ hx]

lemma forward_horizon {x : Vec5} (hx : x∈S.horizonSet5) : Q.forward x∈S.horizonSet5 :=
  ⟨Q.forward_maps hx.1,(Q.forward_r hx.1).trans hx.2⟩

lemma forward_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Q.forward S.collarDomain5 := by
  have hy := S.smooth_y.comp contDiff_proj4.contDiffOn (fun _ h => h)
  have hm : MapsTo (fun x : Vec5 => S.y_fn (proj4 x)) S.collarDomain5 (Icc (-1:ℝ) 1) :=
    fun _ hx => S.y_bounds _ hx
  exact contDiff_embed4_5.comp_contDiffOn (((proj5CLM 0).contDiff.contDiffOn).prodMk
    (contDiff_rotT2_4.comp_contDiffOn ((Q.smooth₁.comp hy hm).prodMk
      ((Q.smooth₂.comp hy hm).prodMk contDiff_proj4.contDiffOn))))

lemma reversed_forward {x : Vec5} (hx : x∈S.collarDomain5) :
    Q.reversed.forward (Q.forward x)=x := by
  change embed4_5 (Q.forward x 0) (rotT2_4 (-(Q.χ₁ (S.y_fn (proj4 (Q.forward x)))))
    (-(Q.χ₂ (S.y_fn (proj4 (Q.forward x))))) (proj4 (Q.forward x)))=x
  rw [Q.forward_time,Q.forward_y hx,Q.forward_proj,rotT2_4_comp]
  simp [rotT2_4_zero,embed4_5_proj4]

lemma forward_reversed {x : Vec5} (hx : x∈S.collarDomain5) :
    Q.forward (Q.reversed.forward x)=x := by
  change embed4_5 (Q.reversed.forward x 0) (rotT2_4 (Q.χ₁ (S.y_fn (proj4 (Q.reversed.forward x))))
    (Q.χ₂ (S.y_fn (proj4 (Q.reversed.forward x)))) (proj4 (Q.reversed.forward x)))=x
  rw [Q.reversed.forward_time,Q.reversed.forward_y hx,Q.reversed.forward_proj,rotT2_4_comp]
  simp [reversed,rotT2_4_zero,embed4_5_proj4]

lemma forward_commutes_rot (a b : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) :
    Q.forward (rotT2_5 a b x)=rotT2_5 a b (Q.forward x) := by
  simp only [rotT2_5,forward,proj4_embed4_5]
  rw [S.rot_invariant_y a b _ hx,rotT2_4_comp,rotT2_4_comp]
  simp [embed4_5,mkVec5,add_comm]

lemma forward_commutes_stationary (Ω₁ Ω₂ t : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) :
    Q.forward (stationaryFlow5 Ω₁ Ω₂ t x)=stationaryFlow5 Ω₁ Ω₂ t (Q.forward x) := by
  simp only [stationaryFlow5,forward,proj4_embed4_5]
  rw [S.rot_invariant_y _ _ _ hx,rotT2_4_comp,rotT2_4_comp]
  simp [embed4_5,mkVec5,add_comm]

def metric (g : Sym2Field5) : Sym2Field5 := pullbackSym2_5 Q.forward g

lemma metric_vacuum {g : Sym2Field5} (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    SatisfiesEinsteinVacuum5 (Q.metric g) S.collarDomain5 :=
  pullback_vacuum_of_inverse S.isOpen_collarDomain5 Q.forward_smooth Q.reversed.forward_smooth
    Q.forward_maps Q.reversed.forward_maps (fun _ h => Q.reversed_forward h)
    (fun _ h => Q.forward_reversed h) hg

lemma metric_stationary {g : Sym2Field5} {Ω₁ Ω₂ : ℝ} (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    (t : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) :
    pullbackSym2_5 (stationaryFlow5 Ω₁ Ω₂ t) (Q.metric g) x=Q.metric g x := by
  let F := stationaryFlow5 Ω₁ Ω₂ t
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (stationaryFlow5_joint_smooth Ω₁ Ω₂).comp (contDiff_const.prodMk contDiff_id)
  have hmap : MapsTo F S.collarDomain5 S.collarDomain5 := by
    intro z hz
    exact S.rot_invariant_shell _ _ hz
  have hcomp1 := pullbackSym2_5_comp S.isOpen_collarDomain5 S.isOpen_collarDomain5
    hF.contDiffOn hmap Q.forward_smooth g hx
  have hcomp2 := pullbackSym2_5_comp S.isOpen_collarDomain5 S.isOpen_collarDomain5
    Q.forward_smooth Q.forward_maps hF.contDiffOn g hx
  have hev : (Q.forward ∘ F)=ᶠ[𝓝 x] F ∘ Q.forward := by
    filter_upwards [S.isOpen_collarDomain5.mem_nhds hx] with z hz
    exact Q.forward_commutes_stationary Ω₁ Ω₂ t hz
  have he : pullbackSym2_5 (Q.forward ∘ F) g x=pullbackSym2_5 (F ∘ Q.forward) g x := by
    have heq : (Q.forward ∘ F) x=(F ∘ Q.forward) x := hev.eq_of_nhds
    have hh (i j : Fin 5) : jacobianMat5 (Q.forward ∘ F) x i j=
        jacobianMat5 (F ∘ Q.forward) x i j := by
      unfold jacobianMat5 Coordinate.jacobian
      apply pderiv5_congr_nhds
      exact hev.fun_comp fun v : Vec5 => v i
    have hJ : jacobianMat5 (Q.forward ∘ F) x=jacobianMat5 (F ∘ Q.forward) x := by ext i j; exact hh i j
    unfold pullbackSym2_5
    rw [heq,hJ]
  change pullbackSym2_5 F (pullbackSym2_5 Q.forward g) x=_
  rw [←hcomp1,he,hcomp2]
  change (jacobianMat5 Q.forward x).transpose * pullbackSym2_5 F g (Q.forward x) * jacobianMat5 Q.forward x =
    (jacobianMat5 Q.forward x).transpose * g (Q.forward x) * jacobianMat5 Q.forward x
  rw [pullbackSym2_5_stationaryFlow5_eq S S.isOpen_collarDomain5 D.vacuum.smooth D.killing_T t
    (Q.forward x) (Q.forward_maps hx)]

lemma metric_killing {g : Sym2Field5} {Ω₁ Ω₂ : ℝ} (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) :
    IsKillingField5 (stationaryGen5 Ω₁ Ω₂) (Q.metric g) S.collarDomain5 :=
  isKillingField5_of_smooth_flow_isometry (ΦZ:=stationaryFlow5 Ω₁ Ω₂) S.isOpen_collarDomain5
    (Q.metric_vacuum D.vacuum).smooth (stationaryFlow5_joint_smooth Ω₁ Ω₂).contDiffOn
    (fun x _ => stationaryFlow5_zero Ω₁ Ω₂ x)
    (fun x _ i => hasDerivAt_stationaryFlow5_zero Ω₁ Ω₂ x i)
    (fun t _ hx => Q.metric_stationary D t hx)

end MeridianShear5
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
