/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeHawkingCollarRestriction5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKKilling5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

/-- Differentiation of actual equivariant flow pullbacks, for the smooth
meridian shear on the genuine collar. -/
theorem nativeShear_lieDerivMetric5 (Q : MeridianShear5 S)
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) (a b : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    lieDerivMetric5 (torusLinGen5 a b) (Q.metric g) x=
      pullbackSym2_5 Q.forward (lieDerivMetric5 (torusLinGen5 a b) g) x := by
  let Φ := Q.forward
  let R := fun t : ℝ=>rotT2_5 (a*t) (b*t)
  let U := S.collarDomain5
  have hU := S.isOpen_collarDomain5
  have hR (t : ℝ) : ContDiff ℝ ∞ (R t) :=
    contDiff_rotT2_5.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hRm (t : ℝ) : MapsTo (R t) U U := by
    intro z hz
    change proj4 (rotT2_5 (a*t) (b*t) z)∈S.U_shell
    unfold rotT2_5
    rw [proj4_embed4_5]
    exact S.rot_invariant_shell _ _ hz
  have hEq (t : ℝ) : pullbackSym2_5 (R t) (Q.metric g) x=
      pullbackSym2_5 Φ (pullbackSym2_5 (R t) g) x := by
    have h₁ := pullbackSym2_5_comp hU hU (hR t).contDiffOn (hRm t) Q.forward_smooth g hx
    have h₂ := pullbackSym2_5_comp hU hU Q.forward_smooth Q.forward_maps (hR t).contDiffOn g hx
    have hev : (Φ ∘ R t)=ᶠ[𝓝 x] R t ∘ Φ := by
      filter_upwards [hU.mem_nhds hx] with z hz
      exact Q.forward_commutes_rot (a*t) (b*t) hz
    have he : pullbackSym2_5 (Φ ∘ R t) g x=pullbackSym2_5 (R t ∘ Φ) g x := by
      unfold pullbackSym2_5
      rw [hev.eq_of_nhds,jacobianMat5_congr_nhds hev]
    exact h₁.symm.trans (he.trans h₂)
  ext i j
  have hleft := hasDerivAt_pullbackSym2_rotT2_5_zero S (Q.metric_vacuum hg).smooth a b hx i j
  have hright : HasDerivAt (fun t=>pullbackSym2_5 Φ (pullbackSym2_5 (R t) g) x i j)
      (pullbackSym2_5 Φ (lieDerivMetric5 (torusLinGen5 a b) g) x i j) 0 := by
    have h (k l : Fin 5) := hasDerivAt_pullbackSym2_rotT2_5_zero S hg.smooth a b (Q.forward_maps hx) k l
    have hs := HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun k _=>
      HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun l _=>
        ((h k l).mul_const (jacobianMat5 Φ x k i)).mul_const (jacobianMat5 Φ x l j)
    convert hs using 1
    · ext t
      exact Coordinate.pullback_entry (pullbackSym2_5 (R t) g (Φ x)) (jacobianMat5 Φ x) i j
    · exact Coordinate.pullback_entry (lieDerivMetric5 (torusLinGen5 a b) g (Φ x)) (jacobianMat5 Φ x) i j
  change HasDerivAt (fun t=>pullbackSym2_5 (R t) (Q.metric g) x i j)
    (lieDerivMetric5 (torusLinGen5 a b) (Q.metric g) x i j) 0 at hleft
  rw [funext (fun t=>congr_fun (congr_fun (hEq t) i) j)] at hleft
  exact hleft.unique hright

/-- Undo the meridian orthogonalizing shear on the same radius.
Its true equivariance and invertible Jacobian transfer the torus
Killing identity; the given stationary identity gives the null one. -/
theorem nativeShear_killing_exit5 (Q : MeridianShear5 S)
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {r : ℝ}
    (hK : IsKillingField5 horizonNullGen5 (Q.metric g) (S.subcollarSet5 r)) :
    IsKillingField5 horizonNullGen5 g (S.subcollarSet5 r) := by
  let Z := torusLinGen5 Ω₁ Ω₂
  have hshearT := Q.metric_killing D
  intro y hy i j
  let x := Q.reversed.forward y
  have hx : x∈S.collarDomain5 := Q.reversed.forward_maps hy.1
  have hxy : Q.forward x=y := Q.forward_reversed hy.1
  have hxR : x∈S.subcollarSet5 r := ⟨hx,by
    change |S.r_fn (proj4 (Q.reversed.forward y))|<r
    rw [Q.reversed.forward_r hy.1]
    exact hy.2⟩
  have hZ0 : lieDerivMetric5 Z (Q.metric g) x=0 := by
    ext k l
    have ht := hshearT x hx k l
    have hk := hK x hxR k l
    rw [lieDerivMetric5_horizonNullGen5_eq] at hk
    rw [lieDerivMetric5_stationaryGen5_split,hk,zero_add] at ht
    exact ht
  rw [nativeShear_lieDerivMetric5 Q D.vacuum Ω₁ Ω₂ hx] at hZ0
  let H : Sym2Field5 := fun z=>lieDerivMetric5 Z g z
  have hJ0 : (jacobianMat5 Q.forward x).transpose*H (Q.forward x)*jacobianMat5 Q.forward x=0 := hZ0
  rw [hxy] at hJ0
  have hj : (jacobianMat5 Q.forward x).det≠0 := by
    have hdet := ((Q.metric_vacuum D.vacuum).lorentzian x hx).det_neg.ne
    change ((jacobianMat5 Q.forward x).transpose*g (Q.forward x)*jacobianMat5 Q.forward x).det≠0 at hdet
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at hdet
    exact (mul_ne_zero_iff.mp hdet).2
  have hz : H y=0 := nativeCongruence_zero5 hj hJ0
  have ht := D.killing_T y hy.1 i j
  rw [lieDerivMetric5_stationaryGen5_split] at ht
  have hz' : lieDerivMetric5 Z g y i j=0 := congrFun (congrFun hz i) j
  rw [hz',add_zero] at ht
  rw [lieDerivMetric5_horizonNullGen5_eq]
  exact ht

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
