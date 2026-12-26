/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.IndexSplitDegree
public import TruthMines.Core.Algebra.CentralSimple.SeparableMaximalSubfield
public import TruthMines.Core.Algebra.BrauerGroup.SplittingAnnihilation

/-!
# Characterization of the Brauer index

A central division representative has a genuine finite separable
splitting field of degree equal to its degree. Every finite
splitting degree is divisible by that degree, even for inseparable
splitting fields. The index of the native Brauer class is therefore
the degree of its division representative, the least separable
splitting degree, and their greatest common divisor. The period
divides that index.
-/

@[expose] public noncomputable section

open TruthMines.Core.Algebra.CentralSimple

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K : Type u} [Field K]

section Division

variable {D : Type u} [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D]

/-- The degree of the actual division algebra occurs as a finite
separable splitting-field degree, by a genuine separable maximal
subfield and the existing full-degree embedding splitting theorem. -/
theorem divisionCSA_exists_separableSplitDegree :
    ∃ d : ℕ, Module.finrank K D = d^2 ∧
      IsSeparableSplittingDegree (Quotient.mk _ (divisionCSA K D)) d := by
  obtain ⟨S,hc,hs,hd,hcent⟩ := exists_separable_maximal_subfield K D
  let : IsMulCommutative S := hc
  let : Field S := finiteCommutativeSubalgebraField S
  let : Algebra.IsSeparable K S := hs
  obtain ⟨n,hn,⟨e⟩⟩ := split_of_embedded_full_degree S.val hd
  have h : brauerBaseChange (K := K) (L := S) (Quotient.mk _ (divisionCSA K D)) = 1 :=
    (brauerBaseChange_eq_one_iff_split (divisionCSA K D)).2 ⟨n,hn,⟨e⟩⟩
  exact ⟨_,hd,S,inferInstance,inferInstance,inferInstance,hs,rfl,h⟩

/-- The actual index of every central division algebra's class is
its degree, expressed by the exact square dimension. This applies
to every division representative, not just a selected one. -/
theorem brauerIndex_sq_divisionCSA :
    brauerIndex (Quotient.mk _ (divisionCSA K D)) ^ 2 = Module.finrank K D := by
  obtain ⟨d,hd,h⟩ := divisionCSA_exists_separableSplitDegree (K := K) (D := D)
  rw [brauerIndex_eq_of_division_splitDegree hd h,hd]

end Division

/-- Every native Brauer class has a genuine central division
representative of square dimension equal to the square of its
intrinsic index. -/
theorem exists_centralDivisionRepresentative_index (x : _root_.BrauerGroup.{u,u} K) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra K D) (_ : FiniteDimensional K D)
      (_ : Algebra.IsCentral K D),
      Module.finrank K D = brauerIndex x ^ 2 ∧ x = Quotient.mk _ (divisionCSA K D) := by
  obtain ⟨D,hD,hA,hFin,hCent,hx⟩ := exists_centralDivisionRepresentative x
  let : DivisionRing D := hD
  let : Algebra K D := hA
  let : FiniteDimensional K D := hFin
  let : Algebra.IsCentral K D := hCent
  obtain ⟨d,hd,h⟩ := divisionCSA_exists_separableSplitDegree (K := K) (D := D)
  have he : brauerIndex x = d := by rw [hx]; exact brauerIndex_eq_of_division_splitDegree hd h
  exact ⟨D,hD,hA,hFin,hCent,by rw [he]; exact hd,hx⟩

/-- Every finite splitting field degree is divisible by the native
Brauer index. No separability assumption is needed for this direction. -/
theorem brauerIndex_dvd_of_split {E : Type u} [Field E] [Algebra K E]
    [FiniteDimensional K E] (x : _root_.BrauerGroup.{u,u} K)
    (hx : brauerBaseChange (K := K) (L := E) x = 1) :
    brauerIndex x ∣ Module.finrank K E := by
  obtain ⟨D,hD,hA,hFin,hCent,hd,hx'⟩ := exists_centralDivisionRepresentative_index x
  let : DivisionRing D := hD
  let : Algebra K D := hA
  let : FiniteDimensional K D := hFin
  let : Algebra.IsCentral K D := hCent
  rw [hx'] at hx
  exact divisionDegree_dvd_of_split hd hx

theorem brauerIndex_dvd_splitDegree (x : _root_.BrauerGroup.{u,u} K) {n : ℕ}
    (h : IsSeparableSplittingDegree x n) : brauerIndex x ∣ n := by
  obtain ⟨E,hE,hA,hFin,hSep,he,hx⟩ := h
  let : Field E := hE
  let : Algebra K E := hA
  let : FiniteDimensional K E := hFin
  rw [← he]
  exact brauerIndex_dvd_of_split x hx

/-- Gille–Szamuely, Proposition 4.5.8: the index is the greatest
common divisor of the degrees of all finite separable splitting
fields, expressed by the exact universal divisibility property. -/
theorem brauerIndex_gcd_characterization (x : _root_.BrauerGroup.{u,u} K) (d : ℕ) :
    d ∣ brauerIndex x ↔ ∀ n, IsSeparableSplittingDegree x n → d ∣ n := by
  exact ⟨fun h n hn => h.trans (brauerIndex_dvd_splitDegree x hn),
    fun h => h _ (brauerIndex_spec x)⟩

/-- Brauer's period–index divisibility theorem: the order of the
actual Brauer class divides the degree of its division representative. -/
theorem brauerPeriod_dvd_index (x : _root_.BrauerGroup.{u,u} K) :
    orderOf x ∣ brauerIndex x := by
  obtain ⟨E,hE,hA,hFin,hSep,he,hx⟩ := brauerIndex_spec x
  let : Field E := hE
  let : Algebra K E := hA
  let : FiniteDimensional K E := hFin
  let : Algebra.IsSeparable K E := hSep
  rw [← he]
  exact brauerGroup_order_dvd_of_separable_split x hx

end TruthMines.Core.Algebra.BrauerGroup
