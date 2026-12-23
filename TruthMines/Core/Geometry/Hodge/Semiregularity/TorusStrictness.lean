module

public import TruthMines.Core.Geometry.Hodge.Semiregularity.TorusRepresentatives

/-!
# Filtered primitives on the full smooth de Rham complex of a torus

An exact form in any step of the holomorphic filtration has a
primitive in that same step. The proof removes the lowest layer of
a primitive by the genuine smooth Dolbeault contraction and proceeds
by induction. The holomorphic boundary is included.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity.Torus

open TorusHodge TorusHodge.Spectral Forms
open scoped ContDiff Manifold

attribute [local instance] torusChartedSpace torus_isRealManifold torus_isManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {k p : ℕ}

local notation "X" => ComplexTorus L
local notation "Ω" => SmoothExteriorRing E X
local notation "ins" => DirectSum.of (SmoothForm E X)
local notation "entry" => DirectSum.component ℝ ℕ (SmoothForm E X)

omit [IsZLattice ℝ L] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem diff_sub_closed (a b : SmoothForm E X k) (hb : b.exteriorDerivative = 0) :
    (a-b).exteriorDerivative = a.exteriorDerivative := by
  have e : a - b + b = a := SmoothForm.ext (sub_add_cancel a.field b.field)
  have h := congrArg (SmoothForm.exteriorDerivativeLinear (E := E) (M := X) k) e
  rw [map_add] at h
  change (a-b).exteriorDerivative + b.exteriorDerivative = a.exteriorDerivative at h
  rwa [hb,add_zero] at h

omit [IsZLattice ℝ L] [FiniteDimensional ℝ E] in
private theorem beyond {a : SmoothForm E X k} (hp : k < p)
    (ha : InFiltration p a) : InFiltration (p+1) a := by
  intro x
  have h : (a.field x : Alt k E) = 0 := by
    refine (ha x).induction (P := fun v => v = 0) rfl ?_ ?_
    · intro v w hv hw
      rw [hv,hw,zero_add]
    · intro j hj hj' _ _
      exact (Nat.not_le.mpr hp (hj.trans hj')).elim
  rw [h]
  exact Filtered.zero _

/-- Holomorphic filtration of a primitive can be raised one step
whenever the differential already belongs to that step. -/
theorem raise_primitive (a : SmoothForm E X k) (ha : InFiltration p a)
    (hd : InFiltration (p+1) a.exteriorDerivative) :
    ∃ b : SmoothForm E X k, InFiltration (p+1) b ∧ b.exteriorDerivative = a.exteriorDerivative := by
  rcases lt_trichotomy p k with h | rfl | h
  · cases k with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ k =>
      obtain ⟨c,u,_,hu⟩ := layer_representative L (Nat.le_of_lt_succ h) a ha hd
      refine ⟨_,hu,?_⟩
      exact (diff_sub_closed L _ _ (SmoothForm.ext u.exteriorDerivative_exteriorDerivative)).trans
        (diff_sub_closed L _ _ (invariant_closed L c))
  · obtain ⟨c,hc⟩ := boundary_representative L a ha hd
    exact ⟨_,hc,diff_sub_closed L _ _ (invariant_closed L c)⟩
  · exact ⟨a,beyond L h ha,rfl⟩

theorem filtered_primitive (a : SmoothForm E X k) (hd : InFiltration p a.exteriorDerivative) :
    ∃ b : SmoothForm E X k, InFiltration p b ∧ b.exteriorDerivative = a.exteriorDerivative := by
  induction p with
  | zero => exact ⟨a,fun _ _ h => (Nat.not_lt_zero _ h).elim,rfl⟩
  | succ p ih =>
    obtain ⟨b,hb,e⟩ := ih (fun x i hi => hd x i (Nat.lt_succ_of_lt hi))
    obtain ⟨c,hc,f⟩ := raise_primitive L b hb (by rwa [e])
    exact ⟨c,hc,f.trans e⟩

/-- Strictness for every degree at once, on the actual exterior ring. -/
theorem strict_hodge (p : ℕ) :
    (filtration E X p).sub ⊓ LinearMap.range d ≤ (filtration E X p).sub.map d := by
  rintro _ ⟨h,⟨x,rfl⟩⟩
  classical
  have he : FilteredSum p (smoothExteriorDifferential x) := h
  rw [← DirectSum.sum_support_of x,map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  have hd := he (k+1)
  change InFiltration p (entry (k+1) (smoothExteriorDifferential x)) at hd
  rw [smoothExteriorDifferential_component_succ] at hd
  obtain ⟨b,hb,e⟩ := filtered_primitive L (entry k x) hd
  refine ⟨ins k b,FilteredSum.of_form hb,?_⟩
  change smoothExteriorDifferential (ins k b) =
    smoothExteriorDifferential (ins k (entry k x))
  rw [smoothExteriorDifferential_of,smoothExteriorDifferential_of,e]

end TruthMines.Core.Geometry.Hodge.Semiregularity.Torus
