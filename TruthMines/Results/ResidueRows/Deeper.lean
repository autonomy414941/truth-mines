module

public import TruthMines.Results.ResidueRows.Statement


/-! The second presentation by simultaneous lifting. -/

@[expose] public section

namespace TruthMines.Results.ResidueRows

open LinearMap Submodule

variable {k U V W U' V' W' : Type*}
  [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U'] [Module k U']
  [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

namespace Rows

variable (R : Rows k U V W U' V' W')

theorem L_lift (u : U') : R.L (R.lift u) = R.j u :=
  R.L.apply_symm_apply _

theorem lift_A (u : U) : R.lift (R.A u) = R.i u :=
  R.L.injective ((R.L_lift _).trans (R.left u).symm)

theorem lift_mem (u : U') : R.lift u ∈ R.cycles := by
  change R.B (R.d (R.lift u)) = 0
  rw [R.right, R.L_lift, R.ej]

/-- Simultaneous lift, with codomain restricted to cycles. -/
def chosen : U' →ₗ[k] R.cycles :=
  R.lift.codRestrict R.cycles R.lift_mem

theorem onto_chosen (h : R.j.range = R.e.ker) : Function.Surjective R.chosen := by
  intro v
  have hv : R.L v.val ∈ R.j.range := by
    rw [h, LinearMap.mem_ker, ← R.right]
    exact v.property
  obtain ⟨u, hu⟩ := hv
  exact ⟨u, Subtype.ext (R.L.injective ((R.L_lift u).trans hu))⟩

/-- Simultaneous lift modulo incoming boundaries. -/
def deeperMap : U' →ₗ[k] R.T := R.boundaries.mkQ.comp R.chosen

theorem onto_deeper (h : R.j.range = R.e.ker) : Function.Surjective R.deeperMap := by
  intro t
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective R.boundaries t
  obtain ⟨u, rfl⟩ := R.onto_chosen h v
  exact ⟨u, rfl⟩

theorem relations_eq : R.relations = R.deeperMap.ker := by
  ext u
  rw [LinearMap.mem_ker]
  change u ∈ R.A.range ⊔ R.j.ker ↔ Submodule.Quotient.mk (R.chosen u) = (0 : R.T)
  rw [Submodule.mem_sup, Submodule.Quotient.mk_eq_zero]
  change _ ↔ R.lift u ∈ R.i.range
  constructor
  · rintro ⟨x, ⟨b, rfl⟩, z, hz, rfl⟩
    refine ⟨b, R.L.injective ?_⟩
    rw [R.left, R.L_lift, map_add, LinearMap.mem_ker.mp hz, add_zero]
  · rintro ⟨b, hb⟩
    refine ⟨R.A b, ⟨b, rfl⟩, u - R.A b, ?_, by rw [add_comm, sub_add_cancel]⟩
    rw [LinearMap.mem_ker, map_sub, ← R.left, hb, R.L_lift, sub_self]

/-- The full deeper presentation, retaining both sources of ambiguity. -/
noncomputable def deeper (h : R.j.range = R.e.ker) :
    (U' ⧸ R.relations) ≃ₗ[k] R.T :=
  (Submodule.quotEquivOfEq _ _ R.relations_eq).trans
    (R.deeperMap.quotKerEquivOfSurjective (R.onto_deeper h))

theorem deeper_mk (h : R.j.range = R.e.ker) (u : U') :
    R.deeper h (R.relations.mkQ u) = R.boundaries.mkQ (R.chosen u) := by
  change R.deeper h (Submodule.Quotient.mk u) = _
  rw [deeper, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

theorem deeper_iff (h : R.j.range = R.e.ker) (u : U') (v : R.cycles) :
    R.deeper h (R.relations.mkQ u) = R.boundaries.mkQ v ↔
      R.j u - R.L v.val ∈ (R.j.comp R.A).range := by
  rw [R.deeper_mk]
  change Submodule.Quotient.mk (R.chosen u) = (Submodule.Quotient.mk v : R.T) ↔ _
  rw [Submodule.Quotient.eq]
  change R.lift u - v.val ∈ R.i.range ↔ _
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [LinearMap.comp_apply, ← R.left, hb, map_sub, R.L_lift]
  · rintro ⟨b, hb⟩
    refine ⟨b, R.L.injective ?_⟩
    rw [R.left, map_sub, R.L_lift]
    exact hb

end Rows

end TruthMines.Results.ResidueRows
