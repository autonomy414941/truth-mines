/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries
public import TruthMines.Core.NumberTheory.Automorphic.WeylGroup
import Mathlib.Order.Fin.Basic

/-!
# Unitriangular subgroups in the standard representation of GL(n)

The upper subgroup is the kernel of the diagonal map on the actual upper Borel.
Reversing the coordinate order gives the lower subgroup. Both are actual
subgroups of Mathlib's general linear group.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix

noncomputable section

variable {F : Type*} [Field F] {n : ℕ}

/-- The kernel of the existing Borel diagonal map. -/
abbrev UpperUnipotent (F : Type*) [Field F] (n : ℕ) := (upperBorelDiagonal (F := F) n).ker

/-- The upper unipotent inclusion into the original group. -/
def upperUnipotentInclusion (F : Type*) [Field F] (n : ℕ) :
    UpperUnipotent F n →* GeneralLinearGroup (Fin n) F :=
  (upperBorel (F := F) n).subtype.comp (UpperUnipotent F n).subtype

/-- The upper unitriangular subgroup of GL(n). -/
def upperUnipotentSubgroup (F : Type*) [Field F] (n : ℕ) :
    Subgroup (GeneralLinearGroup (Fin n) F) :=
  (upperUnipotentInclusion F n).range

theorem mem_upperUnipotentSubgroup_iff (g : GeneralLinearGroup (Fin n) F) :
    g ∈ upperUnipotentSubgroup F n ↔
      (∀ a b : Fin n, b < a → g.val a b = 0) ∧ ∀ a : Fin n, g.val a a = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun a b h => u.val.property.1 h, fun a => ?_⟩
    have hd : upperBorelDiagonal n u.val = 1 := u.property
    change (upperBorelDiagonal n u.val a : F) = 1
    rw [hd]
    rfl
  · rintro ⟨hu, hd⟩
    let b : upperBorel (F := F) n := ⟨g, mem_upperBorel_of_triangular g hu⟩
    have h : upperBorelDiagonal n b = 1 := by
      funext a
      apply Units.ext
      change g.val a a = 1
      exact hd a
    exact ⟨⟨b, h⟩,rfl⟩

/-- The lower unitriangular subgroup is obtained using the same reversal permutation
in the same general linear group. -/
def lowerUnipotentSubgroup (F : Type*) [Field F] (n : ℕ) :
    Subgroup (GeneralLinearGroup (Fin n) F) :=
  (upperUnipotentSubgroup F n).comap
    (MulAut.conj (weylRepresentative F (Fin.revPerm : Equiv.Perm (Fin n)))).toMonoidHom

theorem mem_lowerUnipotentSubgroup_iff (g : GeneralLinearGroup (Fin n) F) :
    g ∈ lowerUnipotentSubgroup F n ↔
      (∀ a b : Fin n, a < b → g.val a b = 0) ∧ ∀ a : Fin n, g.val a a = 1 := by
  let P := weylRepresentative F (Fin.revPerm : Equiv.Perm (Fin n))
  change P * g * P⁻¹ ∈ upperUnipotentSubgroup F n ↔ _
  rw [mem_upperUnipotentSubgroup_iff]
  simp only [P, weylRepresentative_conj_apply, Fin.revPerm_symm, Fin.revPerm_apply]
  constructor
  · rintro ⟨hu, hd⟩
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · simpa only [Fin.rev_rev] using hu a.rev b.rev (by simpa only [Fin.rev_lt_rev] using hab)
    · simpa only [Fin.rev_rev] using hd a.rev
  · rintro ⟨hu, hd⟩
    exact ⟨fun a b hab => hu a.rev b.rev (by simpa only [Fin.rev_lt_rev] using hab),
      fun a => hd a.rev⟩

end

end TruthMines.Core.NumberTheory.Automorphic
