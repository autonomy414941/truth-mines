module

public import TruthMines.Results.ResidueRows.Statement
import TruthMines.Results.ResidueRows.Primitive
import TruthMines.Results.ResidueRows.Residues

/-! Two presentations of the section row and the exact support obstruction. -/

public section

namespace TruthMines.Results.ResidueRows

open LinearMap Submodule

theorem primitive : Claim.primitive := by
  intro k U V W U' V' W' _ _ _ _ _ _ _ _ _ _ _ _ _ R h
  exact ⟨R.outgoing h, R.outgoing_mk h⟩

theorem deeper : Claim.deeper := by
  intro k U V W U' V' W' _ _ _ _ _ _ _ _ _ _ _ _ _ R h
  exact ⟨R.deeper h, R.deeper_iff h⟩

theorem comparison : Claim.comparison := by
  intro k U V W U' V' W' _ _ _ _ _ _ _ _ _ _ _ _ _ R h
  refine ⟨(R.deeper h.2).trans (R.outgoing h.1), fun u => ?_⟩
  rw [LinearEquiv.trans_apply, R.deeper_mk, R.outgoing_mk]
  rfl

theorem residues : Claim.residues := by
  intro k U V W U' V' W' _ _ _ _ _ _ _ _ _ _ _ _ _ R h N P hN hP
  exact ⟨R.shallow N hN, R.deep P h hP, R.shallow_mk N hN,
    R.deep_eq P h hP, R.deep_onto P h hP, R.same_kernel N P h hN hP⟩

theorem support : Claim.support := by
  intro k U V W U' V' W' _ _ _ _ _ _ _ _ _ _ _ _ _ R h N P Q hN hP hL hj
  have step : ∀ u, R.lift u ∈ N → u ∈ P := by
    intro u hu
    apply hj
    rw [← R.L_lift u]
    exact hL _ hu
  refine ⟨R.shallow N hN, R.deep P h hP, R.shallow_mk N hN,
    R.deep_eq P h hP, R.deep_onto P h hP, ?_, R.excess N P h hN hP, ?_⟩
  · intro t ht
    obtain ⟨u, rfl⟩ := R.onto_deeper h t
    exact (R.deep_zero P h hP u).mpr (step u ((R.shallow_zero N hN u).mp ht))
  · rw [R.same_kernel]
    exact ⟨fun H u => (H u).mpr, fun H u => ⟨step u, H u⟩⟩

end TruthMines.Results.ResidueRows
