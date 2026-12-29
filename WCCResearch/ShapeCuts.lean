module
public import WCCResearch.ShapeSpace
public import WCCResearch.RoundCuts
import Mathlib.Tactic.FieldSimp

/-!
# Realizing arbitrary smooth reference domains for every vacuum datum

The normal is the normalized inverse-metric image of the defining differential.
This recovers the original normal exactly on the whole boundary. No condition
is imposed on any extension of the normal off that boundary.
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

namespace Domains

open TopologicalSpace Metric

abbrev Covector := Space →L[ℝ] ℝ

def dual (a : Data) (x : Space) (α : Covector) : Space :=
  (firstField a.datum x).inverse α

theorem dual_spec (a : Data) (x : Space) (α : Covector) :
    firstField a.datum x (dual a x α) = α :=
  (show (firstField a.datum x).IsInvertible from
    a.datum.metric.form_isInvertible x).self_apply_inverse α

theorem dual_ne (a : Data) (x : Space) {α : Covector} (ha : α ≠ 0) : dual a x α ≠ 0 := by
  intro h
  have he := dual_spec a x α
  rw [h,map_zero] at he
  exact ha he.symm

def size (a : Data) (x : Space) (α : Covector) : ℝ :=
  Real.sqrt (firstField a.datum x (dual a x α) (dual a x α))

def unit (a : Data) (x : Space) (α : Covector) : Space :=
  (size a x α)⁻¹ • dual a x α

theorem outward (a : Data) (x : Space) {α : Covector} (ha : α ≠ 0) :
    firstField a.datum x (unit a x α) (unit a x α) = 1 ∧
    ∃ c : ℝ, 0 < c ∧ ∀ v : Space, α v = c * firstField a.datum x (unit a x α) v := by
  have hp := a.datum.positive x _ (dual_ne a x ha)
  have hs : 0 < size a x α := Real.sqrt_pos.mpr hp
  have he : firstField a.datum x (dual a x α) (dual a x α) = size a x α ^ 2 :=
    (Real.sq_sqrt hp.le).symm
  refine ⟨?_,size a x α,hs,?_⟩
  · unfold unit
    rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,he]
    field_simp
  · intro v
    rw [unit,map_smul,smul_apply,smul_eq_mul,dual_spec]
    field_simp

theorem unit_unique (a : Data) (x n : Space) (α : Covector)
    (hn : firstField a.datum x n n = 1)
    {c : ℝ} (hc : 0 < c) (h : ∀ v : Space, α v = c * firstField a.datum x n v) :
    unit a x α = n := by
  have hi : (firstField a.datum x).IsInvertible := a.datum.metric.form_isInvertible x
  have hd : dual a x α = c • n := by
    have he : α = firstField a.datum x (c • n) := by
      ext v
      rw [map_smul,smul_apply,smul_eq_mul,h]
    rw [dual,he,hi.inverse_apply_self]
  have hs : size a x α = c := by
    rw [size,hd,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,hn,mul_one,
      ← sq,Real.sqrt_sq hc.le]
  rw [unit,hs,hd,inv_smul_smul₀ hc.ne']

def cut (a : Data) (y : Shape) : Cut a where
  region := domain y
  connected := domain_connected y
  compact := domain_compact y
  edge := domain_edge y
  defining := fn y
  smooth := domain_smooth y
  inside := rfl
  boundary := domain_boundary y
  normal := fun x => unit a x (fderiv ℝ (fn y) x)
  outward := by
    intro x hx
    rw [domain_boundary] at hx
    exact outward a x (regular_zero y hx)

theorem old_regular {a : Data} (R : Cut a) {x : Space} (hx : R.defining x = 0) :
    fderiv ℝ R.defining x ≠ 0 := by
  obtain ⟨hn,c,hc,h⟩ := R.outward x (by rw [R.boundary]; exact hx)
  intro h0
  have he := h (R.normal x)
  rw [hn,h0,mul_one,zero_apply] at he
  exact hc.ne he

theorem has_shape {a : Data} (R : Cut a) : ∃ y : Shape, fn y = R.defining := by
  let f : Scalar := ⟨scalarJets R.defining R.smooth, R.defining,R.smooth,rfl⟩
  have he : value f = R.defining := scalarValue_eq R.defining R.smooth
  have hs : negative f = R.region := by rw [negative,he,← R.inside]
  have hc : clean f := by
    intro x
    by_cases h : value f x = 0
    · exact Or.inr (mt (first_zero f x).mp (by rw [he]; exact old_regular R (he ▸ h)))
    · exact Or.inl h
  obtain ⟨x,hx⟩ := R.edge
  rw [R.boundary] at hx
  obtain ⟨r,hr⟩ := R.compact.isBounded.subset_ball (0 : Space)
  have ho : outside (f,x,r) := by
    intro z
    refine or_iff_not_imp_left.mpr fun hz => ?_
    change 0 < value f z
    rw [he]
    have h : z ∉ closure R.region := fun hz' =>
      hz (by simpa only [mem_ball,dist_zero_right] using hr hz')
    rcases lt_trichotomy (R.defining z) 0 with hn|heq|hp
    · exact (h (subset_closure (by rw [R.inside]; exact hn))).elim
    · exact (h (frontier_subset_closure (by rw [R.boundary]; exact heq))).elim
    · exact hp
  have hv : (f,x,r) ∈ valid :=
    ⟨⟨⟨show IsConnected (negative f) by rw [hs]; exact R.connected,hc⟩,show value f x = 0 by rw [he]; exact hx⟩,ho⟩
  exact ⟨⟨(f,x,r),hv⟩,he⟩

def agrees {a : Data} (R Q : Cut a) : Prop :=
  R.region = Q.region ∧ ∀ x ∈ frontier R.region, R.normal x = Q.normal x

theorem shape_represents {a : Data} (R : Cut a) :
    ∃ y : Shape, agrees R (cut a y) := by
  obtain ⟨y,hy⟩ := has_shape R
  refine ⟨y,?_,?_⟩
  · rw [R.inside, (cut a y).inside]
    exact congrArg (fun f : Space → ℝ => {x | f x < 0}) hy.symm
  · intro x hx
    obtain ⟨hu,c,hc,h⟩ := R.outward x hx
    change R.normal x = unit a x (fderiv ℝ (fn y) x)
    rw [hy]
    exact (unit_unique a x _ _ hu hc h).symm

theorem transfer_reference {a : Data} {R Q : Cut a} (h : agrees R Q)
    {D : Development a} {n : ℕ} (ht : trial D R n) : trial D Q n := by
  obtain ⟨hR,B,hsub,hB⟩ := ht
  refine ⟨?_,B,?_,?_⟩
  · intro x hx t htt
    rw [← h.1] at hx
    rw [← h.2 x hx]
    unfold outgoingFront
    rw [← h.1]
    exact hR x hx t htt
  · rwa [← h.1]
  · unfold outgoingFront
    rw [← h.1]
    exact hB

end Domains

end Weighted
end TruthMines.Results.WeakCosmicCensorship
