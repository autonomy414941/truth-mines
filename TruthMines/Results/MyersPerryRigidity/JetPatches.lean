module
public import TruthMines.Results.MyersPerryRigidity.VaryingFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Propagate convergence of normalized displacements to a smooth vector field on the whole tube. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Returns

open Rigid

variable {D : Tube} {F : ℕ → VecField5} {e : Scale} {x : Vec5}

def limitSet (e : Scale) (F : ℕ → VecField5) :=
  {y | ∃ v, Rise e (fun n => jet (F n) y) (base y) v}

theorem identity_preserves (m : Sym2Field5) (U : Set Vec5) : Preserves m U id := by
  refine ⟨contDiffOn_id,mapsTo_id _,fun x _ u v => ?_⟩
  rw [fderiv_id]
  rfl

theorem uniform_patch (hF : ∀ n, Central D (F n)) (hx : x ∈ D.region) (e : Scale) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ D.region ∧
      (∀ y ∈ U, y ∈ limitSet e F → ∃ X, ContDiffOn ℝ ∞ X U ∧
        ∀ z ∈ U, Rise e (fun n => jet (F n) z) (base z) (jet X z)) := by
  obtain ⟨H,hH⟩ := model D.regular hx (j := base x) hx
  obtain ⟨A,hA,R,hR,hsub⟩ := mem_nhds_prod_iff.mp hH
  obtain ⟨S,hS,V,hV,hinc⟩ := mem_nhds_prod_iff.mp hA
  let U := D.region ∩ interior S ∩ interior R ∩ base ⁻¹' interior V
  have hb : Continuous base := continuous_id.prodMk continuous_const
  have hu : IsOpen U := ((D.open_region.inter isOpen_interior).inter isOpen_interior).inter
    (isOpen_interior.preimage hb)
  have hp : x ∈ U := ⟨⟨⟨hx,mem_interior_iff_mem_nhds.mpr hS⟩,
    mem_interior_iff_mem_nhds.mpr hR⟩,mem_interior_iff_mem_nhds.mpr hV⟩
  refine ⟨U,hu,hp,fun _ hy => hy.1.1.1,fun y hy ⟨v,hv⟩ => ?_⟩
  let P := fun q : Frame × Vec5 => (H ((y,q.1),q.2)).1
  have hreg {j z} (hj : j ∈ interior V) (hz : z ∈ U) :=
    hsub (show ((y,j),z) ∈ A ×ˢ R from
      ⟨hinc ⟨interior_subset hy.1.1.2,interior_subset hj⟩,interior_subset hz.1.2⟩)
  have hP : ContDiffOn ℝ ∞ P (interior V ×ˢ U) := by
    intro q hq
    have hc : ContDiffAt ℝ ∞ (fun w : Frame × Vec5 => ((y,w.1),w.2)) q := by fun_prop
    exact (((hreg hq.1 hq.2).1.comp q hc).fst).contDiffWithinAt
  have he : EqOn (fun z => P (base y,z)) id U := by
    intro z hz
    have hh := (hreg hy.2 hz).2 id (identity_preserves _ _) (by simp [base,jet])
    exact congrArg Prod.fst hh
  have hd : ∀ᶠ n in atTop, EqOn (fun z => P (jet (F n) y,z)) (F n) U := by
    filter_upwards [hv.limit (isOpen_interior.mem_nhds hy.2)] with n hn z hz
    exact congrArg Prod.fst ((hreg hn hz).2 (F n) (hF n).toPreserves rfl)
  exact ⟨_,variation_on hu isOpen_interior hy.2 hP he hd hv⟩

theorem limit_cover (hF : ∀ n, Central D (F n)) (hx : x ∈ D.region) (hp : x ∈ limitSet e F) :
    D.region ⊆ limitSet e F := by
  let S := D.region ∩ limitSet e F
  have ho : IsOpen S := by
    refine isOpen_iff_forall_mem_open.mpr (fun y hy => ?_)
    obtain ⟨U,hu,hyu,hU,hd⟩ := uniform_patch hF hy.1 e
    obtain ⟨X,_,hX⟩ := hd y hyu hy.2
    exact ⟨U,fun z hz => ⟨hU hz,_,hX z hz⟩,hu,hyu⟩
  have hc : closure S ∩ D.region ⊆ S := by
    intro y hy
    obtain ⟨U,hu,hyu,_,hd⟩ := uniform_patch hF hy.2 e
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hy.1 _ (hu.mem_nhds hyu)
    obtain ⟨X,_,hX⟩ := hd z hz hz'.2
    exact ⟨hy.2,_,hX y hyu⟩
  exact (D.connected.subset_of_closure_inter_subset ho ⟨x,hx,hx,hp⟩ hc).trans inter_subset_right

theorem variation (hF : ∀ n, Central D (F n)) (hx : x ∈ D.region) (hp : x ∈ limitSet e F) :
    ∃ X, ContDiffOn ℝ ∞ X D.region ∧
      ∀ y ∈ D.region, Rise e (fun n => jet (F n) y) (base y) (jet X y) := by
  classical
  have hd := limit_cover hF hx hp
  let X : VecField5 := fun y => if hy : y ∈ D.region then (hd hy).choose.1 else 0
  have hl (y) (hy : y ∈ D.region) :
      ContDiffAt ℝ ∞ X y ∧ Rise e (fun n => jet (F n) y) (base y) (jet X y) := by
    obtain ⟨U,hu,hyu,hU,ha⟩ := uniform_patch hF hy e
    obtain ⟨Y,hm,hY⟩ := ha y hyu (hd hy)
    have he : EqOn X Y U := by
      intro z hz
      dsimp only [X]
      rw [dite_eq_left (hU hz)]
      exact congrArg Prod.fst ((hd (hU hz)).choose_spec.unique (hY z hz))
    have he' := he.eventuallyEq_of_mem (hu.mem_nhds hyu)
    refine ⟨(hm.contDiffAt (hu.mem_nhds hyu)).congr_of_eventuallyEq he',?_⟩
    rw [jet,he'.fderiv_eq,he hyu]
    exact hY y hyu
  exact ⟨X,fun y hy => (hl y hy).1.contDiffWithinAt,fun y hy => (hl y hy).2⟩

end Returns

end TruthMines.Results.MyersPerryRigidity
