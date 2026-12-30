module

public import TruthMines.Results.ResidueRows.Statement


/-! The outgoing differential on section cycles. -/

@[expose] public section

namespace TruthMines.Results.ResidueRows

open LinearMap Submodule

variable {k U V W U' V' W' : Type*}
  [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U'] [Module k U']
  [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

namespace Rows

variable (R : Rows k U V W U' V' W')

/-- The outgoing map hits exactly the obtainable primitive elements. -/
def out : R.cycles →ₗ[k] R.primitive :=
  (R.d.comp R.cycles.subtype).codRestrict R.primitive (fun v =>
    ⟨⟨v.val, rfl⟩, v.property⟩)

theorem onto_out : Function.Surjective R.out := by
  rintro ⟨w, hw, hw'⟩
  obtain ⟨v, hv⟩ := hw
  subst w
  exact ⟨⟨v, hw'⟩, rfl⟩

theorem out_ker (h : R.i.range = R.d.ker) : R.boundaries = R.out.ker := by
  ext v
  change v.val ∈ R.i.range ↔ R.out v = 0
  rw [h, LinearMap.mem_ker]
  exact ⟨fun hv => Subtype.ext hv, fun hv => congrArg Subtype.val hv⟩

/-- The first presentation, as an actual equivalence on quotient spaces. -/
noncomputable def outgoing (h : R.i.range = R.d.ker) : R.T ≃ₗ[k] R.primitive :=
  (Submodule.quotEquivOfEq _ _ (R.out_ker h)).trans
    (R.out.quotKerEquivOfSurjective R.onto_out)

theorem outgoing_mk (h : R.i.range = R.d.ker) (v : R.cycles) :
    (R.outgoing h (R.boundaries.mkQ v)).val = R.d v.val := by
  change (R.outgoing h (Submodule.Quotient.mk v)).val = _
  rw [outgoing, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

end Rows

end TruthMines.Results.ResidueRows
