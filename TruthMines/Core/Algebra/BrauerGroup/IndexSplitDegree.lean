/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.DivisionRepresentative
public import TruthMines.Core.Algebra.CentralSimple.SeparableSplitting

/-!
# The least finite separable splitting degree

For each native Brauer class consider the degrees of actual finite
separable field extensions killing it. The existing finite Galois
splitting theorem makes this set nonempty. Its least element is
characterized as the degree of the central division representative
by the separable maximal-subfield theorem.
-/

@[expose] public noncomputable section

open TruthMines.Core.Algebra.CentralSimple

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K : Type u} [Field K]

/-- A degree of an actual finite separable splitting field of a
native Brauer class, without restricting the field to be Galois. -/
def IsSeparableSplittingDegree (x : _root_.BrauerGroup.{u,u} K) (n : ℕ) : Prop :=
  ∃ (E : Type u) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
    (_ : Algebra.IsSeparable K E),
    Module.finrank K E = n ∧ brauerBaseChange (K := K) (L := E) x = 1

/-- The set of finite separable splitting degrees is nonempty. -/
theorem exists_separableSplittingDegree (x : _root_.BrauerGroup.{u,u} K) :
    ∃ n, IsSeparableSplittingDegree x n := by
  obtain ⟨A,hA⟩ := Quotient.exists_rep x
  obtain ⟨E,hE,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField K A
  let : FiniteDimensional K E := hE
  let : IsGalois K E := hG
  have h : brauerBaseChange (K := K) (L := E) x = 1 := by
    rw [← hA]
    exact (brauerBaseChange_eq_one_iff_split A).2 ⟨n,hn,⟨e⟩⟩
  exact ⟨Module.finrank K E,E,inferInstance,inferInstance,hE,inferInstance,rfl,h⟩

/-- The least positive degree of a finite separable splitting field,
an intrinsic definition on the native Brauer classes. -/
def brauerIndex (x : _root_.BrauerGroup.{u,u} K) : ℕ := by
  classical
  exact Nat.find (exists_separableSplittingDegree x)

theorem brauerIndex_spec (x : _root_.BrauerGroup.{u,u} K) :
    IsSeparableSplittingDegree x (brauerIndex x) := by
  classical
  exact Nat.find_spec (exists_separableSplittingDegree x)

theorem brauerIndex_pos (x : _root_.BrauerGroup.{u,u} K) :
    0 < brauerIndex x := by
  obtain ⟨E,hE,hA,hFin,hSep,hd,hs⟩ := brauerIndex_spec x
  let : Field E := hE
  let : Algebra K E := hA
  let : FiniteDimensional K E := hFin
  rw [← hd]
  exact Module.finrank_pos

theorem brauerIndex_le_of_splitDegree (x : _root_.BrauerGroup.{u,u} K) {n : ℕ}
    (h : IsSeparableSplittingDegree x n) : brauerIndex x ≤ n := by
  classical
  exact Nat.find_min' (exists_separableSplittingDegree x) h

section Division

variable {D : Type u} [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D]

/-- Every actual finite separable splitting degree of a central
division representative is divisible by that representative's degree. -/
theorem divisionDegree_dvd_separableSplitDegree {d n : ℕ}
    (hd : Module.finrank K D = d^2)
    (h : IsSeparableSplittingDegree (Quotient.mk _ (divisionCSA K D)) n) : d ∣ n := by
  obtain ⟨E,hE,hA,hFin,hSep,he,hx⟩ := h
  let : Field E := hE
  let : Algebra K E := hA
  let : FiniteDimensional K E := hFin
  rw [← he]
  exact divisionDegree_dvd_of_split hd hx

/-- As soon as the degree of the actual division representative is
realized as a separable splitting degree, it is the intrinsic index. -/
theorem brauerIndex_eq_of_division_splitDegree {d : ℕ}
    (hd : Module.finrank K D = d^2)
    (h : IsSeparableSplittingDegree (Quotient.mk _ (divisionCSA K D)) d) :
    brauerIndex (Quotient.mk _ (divisionCSA K D)) = d := by
  apply Nat.le_antisymm (brauerIndex_le_of_splitDegree _ h)
  exact Nat.le_of_dvd (brauerIndex_pos _)
    (divisionDegree_dvd_separableSplitDegree hd (brauerIndex_spec _))

end Division

end TruthMines.Core.Algebra.BrauerGroup
