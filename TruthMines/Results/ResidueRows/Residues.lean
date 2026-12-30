module

public import TruthMines.Results.ResidueRows.Statement
public import TruthMines.Results.ResidueRows.Deeper

/-! The residue maps on the quotient and their kernels. -/

@[expose] public section

namespace TruthMines.Results.ResidueRows

open LinearMap Submodule

variable {k U V W U' V' W' : Type*}
  [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U'] [Module k U']
  [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

namespace Rows

variable (R : Rows k U V W U' V' W')

variable (N : Submodule k V) (P : Submodule k U')

/-- Reading a cycle modulo the chosen support space. -/
def shallow (hN : R.i.range ≤ N) : R.T →ₗ[k] V ⧸ N :=
  R.boundaries.liftQ (N.mkQ.comp R.cycles.subtype) (by
    intro v hv
    apply LinearMap.mem_ker.mpr
    exact (Submodule.Quotient.mk_eq_zero N).mpr (hN hv))

theorem shallow_mk (hN : R.i.range ≤ N) (v : R.cycles) :
    R.shallow N hN (R.boundaries.mkQ v) = N.mkQ v.val := rfl

/-- Read a deeper representative using the second presentation. -/
noncomputable def deep (h : R.j.range = R.e.ker) (hP : R.relations ≤ P) :
    R.T →ₗ[k] U' ⧸ P :=
  (R.relations.liftQ P.mkQ (by
    intro u hu
    exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero P).mpr
      (hP hu)))).comp (R.deeper h).symm.toLinearMap

theorem deep_mk (h : R.j.range = R.e.ker) (hP : R.relations ≤ P) (u : U') :
    R.deep P h hP (R.boundaries.mkQ (R.chosen u)) = P.mkQ u := by
  rw [← R.deeper_mk h u, deep, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rfl

theorem deep_eq (h : R.j.range = R.e.ker) (hP : R.relations ≤ P)
    (u : U') (v : R.cycles) (hv : R.j u = R.L v.val) :
    R.deep P h hP (R.boundaries.mkQ v) = P.mkQ u := by
  have hh : R.chosen u = v := Subtype.ext (R.L.injective ((R.L_lift u).trans hv))
  rw [← hh, R.deep_mk]

theorem deep_onto (h : R.j.range = R.e.ker) (hP : R.relations ≤ P) :
    Function.Surjective (R.deep P h hP) := by
  intro x
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective P x
  exact ⟨_, R.deep_mk P h hP u⟩

theorem shallow_zero (hN : R.i.range ≤ N) (u : U') :
    R.deeperMap u ∈ (R.shallow N hN).ker ↔ R.lift u ∈ N := by
  rw [LinearMap.mem_ker]
  exact Submodule.Quotient.mk_eq_zero N

theorem deep_zero (h : R.j.range = R.e.ker) (hP : R.relations ≤ P) (u : U') :
    R.deeperMap u ∈ (R.deep P h hP).ker ↔ u ∈ P := by
  rw [LinearMap.mem_ker, deeperMap, LinearMap.comp_apply, R.deep_mk]
  exact Submodule.Quotient.mk_eq_zero P

theorem same_kernel (h : R.j.range = R.e.ker) (hN : R.i.range ≤ N)
    (hP : R.relations ≤ P) :
    (R.shallow N hN).ker = (R.deep P h hP).ker ↔
      ∀ u, R.lift u ∈ N ↔ u ∈ P := by
  constructor
  · intro hh u
    rw [← R.shallow_zero N hN, hh, R.deep_zero]
  · intro hh
    ext t
    obtain ⟨u, rfl⟩ := R.onto_deeper h t
    rw [R.shallow_zero, R.deep_zero]
    exact hh u

theorem excess (h : R.j.range = R.e.ker) (hN : R.i.range ≤ N)
    (hP : R.relations ≤ P) :
    (R.deep P h hP).ker.map (R.shallow N hN) = P.map (N.mkQ.comp R.lift) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨u, rfl⟩ := R.onto_deeper h t
    exact ⟨u, (R.deep_zero P h hP u).mp ht, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, (R.deep_zero P h hP u).mpr hu, rfl⟩

end Rows

end TruthMines.Results.ResidueRows
