module
public import WCCResearch.DomainTopology

/-!
# A Polish parameter space for all reference domains

Each parameter consists of the unrestricted smooth defining function, one
marked zero, and a radius outside which the function is positive. Neither
the mark nor the radius enters the affine tests.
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

theorem all_space_gdelta {A : Type*} [TopologicalSpace A] {P : A → Space → Prop}
    (hP : IsOpen {z : A × Space | P z.1 z.2}) :
    IsGδ {a : A | ∀ x, P a x} := by
  let S (i : ℕ) := {a : A | ∀ x ∈ closedBall (0 : Space) (i : ℝ), P a x}
  refine isGδ_iff_eq_iInter_nat.mpr ⟨S,fun i => compact_open hP (isCompact_closedBall ..),?_⟩
  ext a
  rw [mem_iInter]
  refine ⟨fun h i x _ => h x,fun h x => ?_⟩
  obtain ⟨i,hi⟩ := exists_nat_gt (dist x (0 : Space))
  exact h i x (mem_closedBall.mpr hi.le)

abbrev Parameters := Scalar × Space × ℝ

def clean (f : Scalar) : Prop :=
  ∀ x, value f x ≠ 0 ∨ f.val 1 x ≠ 0

theorem clean_gdelta : IsGδ {f : Scalar | clean f} := by
  apply all_space_gdelta (P := fun f x => value f x ≠ 0 ∨ f.val 1 x ≠ 0)
  exact (isOpen_ne_fun eval_joint continuous_const).union
    (isOpen_ne_fun (jet_joint 1) continuous_const)

def outside (p : Parameters) : Prop :=
  ∀ x, ‖x‖ < p.2.2 ∨ 0 < value p.1 x

theorem outside_gdelta : IsGδ {p : Parameters | outside p} := by
  apply all_space_gdelta (A := Parameters) (P := fun p x => ‖x‖ < p.2.2 ∨ 0 < value p.1 x)
  exact (isOpen_lt continuous_snd.norm (continuous_fst.snd.snd)).union
    (isOpen_lt continuous_const
      (eval_joint.comp (continuous_fst.fst.prodMk continuous_snd)))

def valid : Set Parameters :=
  {p | IsConnected (negative p.1)} ∩ {p | clean p.1} ∩
    {p | value p.1 p.2.1 = 0} ∩ {p | outside p}

theorem valid_gdelta : IsGδ valid := by
  let _ := smooth_polish
  exact (((connected_gdelta.preimage continuous_fst).inter
      (clean_gdelta.preimage continuous_fst)).inter
      (isClosed_eq (eval_joint.comp
        (continuous_fst.prodMk continuous_snd.fst)) continuous_const).isGδ).inter outside_gdelta

abbrev Shape := ↥valid

theorem shape_polish : PolishSpace Shape := by
  let _ := smooth_polish
  have hg : IsGδ (range (Subtype.val : Shape → Parameters)) := by
    rw [Subtype.range_coe]
    exact valid_gdelta
  let _ := complete_of_embedding_gdelta IsEmbedding.subtypeVal hg
  exact PolishSpace.mk

def fn (y : Shape) := value y.val.1

def domain (y : Shape) := negative y.val.1

theorem domain_open (y : Shape) : IsOpen (domain y) := negative_open _

theorem domain_connected (y : Shape) : IsConnected (domain y) := y.property.1.1.1

theorem domain_compact (y : Shape) : IsCompact (closure (domain y)) := by
  have h : domain y ⊆ closedBall (0 : Space) y.val.2.2 := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact ((y.property.2 x).resolve_right (not_lt.mpr (le_of_lt hx))).le
  exact (isCompact_closedBall ..).of_isClosed_subset isClosed_closure
    (closure_minimal h isClosed_closedBall)

theorem domain_smooth (y : Shape) : ContDiff ℝ ∞ (fn y) := smooth _

theorem regular_zero (y : Shape) {x : Space} (h : fn y x = 0) :
    fderiv ℝ (fn y) x ≠ 0 :=
  mt (first_zero _ x).mpr ((y.property.1.1.2 x).resolve_left (not_not.mpr h))

theorem domain_boundary (y : Shape) : frontier (domain y) = {x | fn y x = 0} := by
  rw [frontier,(domain_open y).interior_eq]
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    have hsub : domain y ⊆ {z | fn y z ≤ 0} := by
      intro z hz
      exact (show fn y z < 0 from hz).le
    exact le_antisymm (closure_minimal hsub
      (isClosed_le (domain_smooth y).continuous continuous_const) hx) (le_of_not_gt hx')
  · intro h
    change fn y x = 0 at h
    refine ⟨?_,not_lt.mpr h.ge⟩
    by_contra hc
    have hl : IsLocalMin (fn y) x := by
      change ∀ᶠ z in 𝓝 x, fn y x ≤ fn y z
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with z hz
      rw [h]
      exact le_of_not_gt (fun h' => hz (subset_closure h'))
    exact regular_zero y h hl.fderiv_eq_zero

theorem domain_edge (y : Shape) : (frontier (domain y)).Nonempty := by
  rw [domain_boundary]
  exact ⟨y.val.2.1,y.property.1.2⟩

end Domains

end Weighted
end TruthMines.Results.WeakCosmicCensorship
