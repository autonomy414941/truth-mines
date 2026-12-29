module
public import TruthMines.Results.MyersPerryRigidity.TransportedFields
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Null Gauss lemma for arbitrary tangential fields transported along the rays. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
open Congruence
open LC
namespace Tube.Affine
variable {m : Sym2Field5} {G : Set E} {N X Y : VecField5} {x : Vec5}
  (T : Affine m G N)

theorem constant {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : Vec5 → B}
    (hs : ContDiffOn ℝ ∞ f T.region) (hf : ∀ y ∈ T.region, fderiv ℝ f y (T.L y) = 0)
    (hx : x ∈ T.region) : f x = f (T.foot x) := by
  have hp := T.base hx
  have hd (s) (ha : s ∈ Ioo (-T.width) T.width) :
      HasDerivAt (fun t => f (T.chart (t,T.foot x))) 0 s := by
    have hm := T.coordinates (show (s,T.foot x) ∈ Ioo (-T.width) T.width ×ˢ horizon from ⟨ha,hp⟩)
    have h := (regular T.open_region hm hs).hasFDerivAt.comp_hasDerivAt s (T.travels _ hp _ ha)
    exact h.congr_deriv (hf _ hm)
  have h₀ : (0:ℝ) ∈ Ioo (-T.width) T.width := ⟨neg_lt_zero.mpr T.pos,T.pos⟩
  have he := Crossing.constant hd (T.valid hx) h₀
  rwa [T.recover_point hx,T.zero _ hp] at he

theorem affine (hx : x ∈ T.region) : nabla m T.L x (T.L x) = 0 :=
  (LC.along m (regular T.open_region hx T.smooth) _).trans (T.geodesic _ hx)

theorem nullity (M : Patch m T.region) (hn : ∀ p ∈ horizon, quadForm5 (m p) (N p) = 0)
    (hx : x ∈ T.region) : LC.inner m T.L T.L x = 0 := by
  have he (y) (hy : y ∈ T.region) : fderiv ℝ (LC.inner m T.L T.L) y (T.L y) = 0 := by
    rw [metric_deriv M hy T.smooth T.smooth,T.affine hy,zero_left,zero_right,add_zero]
  rw [T.constant (smooth_inner M.hg T.smooth T.smooth) he hx,LC.inner,T.initial (T.base hx)]
  exact hn _ (T.base hx)

theorem geodesic_pair (M : Patch m T.region) (hn : ∀ p ∈ horizon, quadForm5 (m p) (N p) = 0)
    (hX : T.Transported X) (hx : x ∈ T.region) :
    fderiv ℝ (LC.inner m T.L X) x (T.L x) = 0 := by
  have he := hX.commutes _ hx
  rw [torsion M hx,sub_eq_zero] at he
  rw [metric_deriv M hx T.smooth hX.smooth,T.affine hx,zero_left,zero_add,he]
  have hh := DFunLike.congr_fun (zero_rate T.open_region hx (fun y hy => T.nullity M hn hy)) (X x)
  change fderiv ℝ (LC.inner m T.L T.L) x (X x) = 0 at hh
  rw [metric_deriv M hx T.smooth T.smooth,bilinForm5_symm (M.hs _ hx)
    (nabla m T.L x (X x)) (T.L x)] at hh
  linarith only [hh]

theorem gauss (M : Patch m T.region) (hn : ∀ p ∈ horizon, quadForm5 (m p) (N p) = 0)
    (hX : T.Transported X) (hx : x ∈ T.region) :
    LC.inner m T.L X x = bilinForm5 (m (T.foot x)) (N (T.foot x)) (X (T.foot x)) := by
  rw [T.constant (smooth_inner M.hg T.smooth hX.smooth)
    (fun _ hy => T.geodesic_pair M hn hX hy) hx,LC.inner,T.initial (T.base hx)]

theorem cross_constant (M : Patch m T.region) (hn : ∀ p ∈ horizon, quadForm5 (m p) (N p) = 0)
    (hX : T.Transported X) (hY : T.Transported Y) (hx : x ∈ T.region) :
    fderiv ℝ (fun y => fderiv ℝ (LC.inner m T.L X) y (Y y)) x (T.L x) = 0 := by
  have ha := smooth_inner M.hg T.smooth hX.smooth
  rw [deriv_switch T.open_region hx ha T.smooth hY.smooth,hY.commutes _ hx,map_zero,add_zero]
  have he := zero_rate (F := fun y => fderiv ℝ (LC.inner m T.L X) y (T.L y))
    T.open_region hx (fun _ hy => T.geodesic_pair M hn hX hy)
  rw [he,_root_.zero_apply]

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
