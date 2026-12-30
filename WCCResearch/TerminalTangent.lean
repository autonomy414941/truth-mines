module
public import WCCResearch.IntegerTrials

/-!
# Uniqueness of the marked foot from a final tangent

If two future causal affine pieces start on the marking and reach
a common point with positively proportional final tangents, they
started at the same point of the marking.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

open TruthMines.Core.Geometry.Lorentzian.MGHD
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TopologicalSpace

namespace Rays

variable {a : Data} (D : Development a)
local notation "I₄" => 𝓘(ℝ, Model)
local notation "Σ₀" => range D.marking.map

theorem synchronized {p q z : D.M} (hp : p ∈ Σ₀) (hq : q ∈ Σ₀)
    (c : SmoothCurvePiece I₄ p z) (d : SmoothCurvePiece I₄ q z)
    (hc : c.IsFutureCausal D.orient) (hd : d.IsFutureCausal D.orient)
    (gc : c.IsAffineGeodesic (Transfer.conn D))
    (gd : d.IsAffineGeodesic (Transfer.conn D))
    (fc : c.finish = 0) (fd : d.finish = 0)
    (hv : (curveVelocity (I := I₄) c.curve 0 : Model) =
           curveVelocity (I := I₄) d.curve 0) : p = q := by
  have hc0 : c.curve 0 = z := fc ▸ c.finish_eq
  have hd0 : d.curve 0 = z := fd ▸ d.finish_eq
  have he : tangentLift (E := Model) d.curve 0 = tangentLift (E := Model) c.curve 0 :=
    TotalSpace.ext (hd0.trans hc0.symm) (heq_of_eq hv.symm)
  obtain ⟨b,e,hb,hec,gc⟩ := gc
  obtain ⟨r,s,hr,hsd,gd⟩ := gd
  have pc := c.ordered
  have pd := d.ordered
  rw [fc] at pc hec
  rw [fd] at pd hsd
  have ec := (maximalGeodesic_maximal (Transfer.conn D) (Transfer.reg D)
    (tangentLift (E := Model) c.curve 0) isOpen_Ioo ordConnected_Ioo
    ⟨hb.trans pc,hec⟩ gc rfl).2
  have ed := (maximalGeodesic_maximal (Transfer.conn D) (Transfer.reg D)
    _ isOpen_Ioo ordConnected_Ioo ⟨hr.trans pd,hsd⟩ gd he).2
  rcases le_total c.start d.start with h|h
  · have hcq : c.curve d.start = q :=
      ((ec (show d.start ∈ Ioo b e from ⟨hb.trans_le h,pd.trans hec⟩)).symm.trans
        (ed (show d.start ∈ Ioo r s from ⟨hr,pd.trans hsd⟩))).trans d.start_eq
    have ho := (c.causal_between hc (show d.start ∈ Icc c.start c.finish from
      ⟨h,by rw [fc]; exact pd.le⟩)).1
    rw [hcq] at ho
    exact marked_acausal D hp hq ho
  · have hdp : d.curve c.start = p :=
      ((ed (show c.start ∈ Ioo r s from ⟨hr.trans_le h,pc.trans hsd⟩)).symm.trans
        (ec (show c.start ∈ Ioo b e from ⟨hb,pc.trans hec⟩))).trans c.start_eq
    have ho := (d.causal_between hd (show c.start ∈ Icc d.start d.finish from
      ⟨h,by rw [fd]; exact pc.le⟩)).1
    rw [hdp] at ho
    exact (marked_acausal D hq hp ho).symm

theorem same_foot {p q z : D.M} (hp : p ∈ Σ₀) (hq : q ∈ Σ₀)
    (c : SmoothCurvePiece I₄ p z) (d : SmoothCurvePiece I₄ q z)
    (hc : c.IsFutureCausal D.orient) (hd : d.IsFutureCausal D.orient)
    (gc : c.IsAffineGeodesic (Transfer.conn D))
    (gd : d.IsAffineGeodesic (Transfer.conn D))
    (u : ℝ) (hu : 0 < u)
    (hv : (curveVelocity (I := I₄) d.curve d.finish : Model) =
           u • (curveVelocity (I := I₄) c.curve c.finish : Model)) : p = q := by
  let f := c.affineReparam u c.finish hu
  let g := d.affineReparam 1 d.finish zero_lt_one
  have hf : f.finish = 0 := by simp [f,SmoothCurvePiece.affineReparam]
  have hg : g.finish = 0 := by simp [g,SmoothCurvePiece.affineReparam]
  apply synchronized D hp hq f g
    (c.affineReparam_causal hc _ _ _) (d.affineReparam_causal hd _ _ _)
    (c.affineReparam_geodesic gc _ _ _) (d.affineReparam_geodesic gd _ _ _) hf hg
  have hf0 : (0 : ℝ) ∈ Icc f.start f.finish := hf ▸ right_mem_Icc.mpr f.ordered.le
  have hg0 : (0 : ℝ) ∈ Icc g.start g.finish := hg ▸ right_mem_Icc.mpr g.ordered.le
  have ef := c.affineReparam_velocity u c.finish hu hf0
  have eg := d.affineReparam_velocity 1 d.finish zero_lt_one hg0
  have ec : (curveVelocity (I := I₄) f.curve 0 : Model) =
      u • (curveVelocity (I := I₄) c.curve (u*0+c.finish) : Model) := ef
  have ed : (curveVelocity (I := I₄) g.curve 0 : Model) =
      (1 : ℝ) • (curveVelocity (I := I₄) d.curve (1*0+d.finish) : Model) := eg
  rw [mul_zero,zero_add] at ec
  rw [mul_zero,zero_add,one_smul] at ed
  exact ec.trans (hv.symm.trans ed.symm)

end Rays


end Weighted
end TruthMines.Results.WeakCosmicCensorship
