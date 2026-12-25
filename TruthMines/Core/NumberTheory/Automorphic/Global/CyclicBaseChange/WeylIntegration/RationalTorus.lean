/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.Matrix.RegularCentralizer
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The actual rational maximal torus and its Weyl group

For a regular semisimple matrix, its ordinary matrix centralizer is a
maximal torus. Its rational Weyl group is the quotient of the rational
normalizer by this centralizer, with no split-torus assumption.
-/

@[expose] public section
noncomputable section

open Matrix Set
open TruthMines.Core.LinearAlgebra.Matrix.RegularCentralizer

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {F : Type*} [Field F] {n : ℕ}
local notation "B" => GeneralLinearGroup (Fin n) F

/-- The group of rational points of the centralizer of a matrix. -/
abbrev rationalTorus (u : B) : Subgroup B := Subgroup.centralizer ({u} : Set B)

/-- The centralizer of a regular semisimple matrix is commutative. -/
theorem commute_rationalTorus {u : B} (hu : u.val.charpoly.Separable)
    {x y : B} (hx : x ∈ rationalTorus u) (hy : y ∈ rationalTorus u) : Commute x y := by
  have hx' : Commute x.val u.val := congrArg Units.val
    (Subgroup.mem_centralizer_singleton_iff.mp hx)
  have hy' : Commute y.val u.val := congrArg Units.val
    (Subgroup.mem_centralizer_singleton_iff.mp hy)
  exact Units.ext (commute_matrix_of_charpoly_separable _ _ _ hu hx' hy').eq

/-- A regular member of a regular torus has exactly that centralizer. -/
theorem rationalTorus_eq_of_mem {u t : B} (hu : u.val.charpoly.Separable)
    (ht : t.val.charpoly.Separable) (hmem : t ∈ rationalTorus u) :
    rationalTorus t = rationalTorus u := by
  have hmem' : u ∈ rationalTorus t :=
    Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_singleton_iff.mp hmem).symm
  exact le_antisymm
    (fun x hx => Subgroup.mem_centralizer_singleton_iff.mpr (commute_rationalTorus ht hx hmem').eq)
    (fun x hx => Subgroup.mem_centralizer_singleton_iff.mpr (commute_rationalTorus hu hx hmem).eq)

/-- The genuine rational Weyl group (the quotient of the rational normalizer
by the rational torus), not a chosen subgroup of a permutation group. -/
abbrev rationalWeylGroup (u : B) :=
  (Subgroup.normalizer (rationalTorus u : Set B)) ⧸ (rationalTorus u).subgroupOf (Subgroup.normalizer (rationalTorus u : Set B))

private theorem normalizer_conj_mem (u : B) (g : (Subgroup.normalizer (rationalTorus u : Set B))) :
    g.val * u * g.val⁻¹ ∈ rationalTorus u :=
  (Subgroup.mem_normalizer_iff.mp g.prop u).mp
    (Subgroup.mem_centralizer_singleton_iff.mpr rfl)

private theorem normalizer_conj_eq_iff (u : B) (g h : (Subgroup.normalizer (rationalTorus u : Set B))) :
    g.val * u * g.val⁻¹ = h.val * u * h.val⁻¹ ↔
      g.val⁻¹ * h.val ∈ rationalTorus u := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro he
    calc
      (g.val⁻¹ * h.val) * u = g.val⁻¹ * (h.val * u * h.val⁻¹) * h.val := by group
      _ = g.val⁻¹ * (g.val * u * g.val⁻¹) * h.val := by rw [he]
      _ = u * (g.val⁻¹ * h.val) := by group
  · intro hc
    calc
      g.val * u * g.val⁻¹ = g.val * (u * (g.val⁻¹ * h.val)) * h.val⁻¹ := by group
      _ = g.val * ((g.val⁻¹ * h.val) * u) * h.val⁻¹ := by rw [hc]
      _ = h.val * u * h.val⁻¹ := by group

/-- The ordinary rational Weyl quotient is finite, including nonsplit tori.
The conjugate of one regular element determines the quotient element. -/
theorem finite_rationalWeylGroup (u : B) (hu : u.val.charpoly.Separable) :
    Finite (rationalWeylGroup u) := by
  classical
  let T := rationalTorus u
  let : Finite {A : Matrix (Fin n) (Fin n) F //
    Commute A u.val ∧ A.charpoly = u.val.charpoly} :=
    finite_commuting_matrix_same_charpoly u.val hu
  let f : rationalWeylGroup u → {A : Matrix (Fin n) (Fin n) F //
      Commute A u.val ∧ A.charpoly = u.val.charpoly} := fun q =>
    let g : (Subgroup.normalizer (T : Set B)) := Quotient.out q
    ⟨(g.val * u * g.val⁻¹).val,
      congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp (normalizer_conj_mem u g)),
      by
        simp only [Units.val_mul,Matrix.GeneralLinearGroup.coe_inv]
        exact Matrix.charpoly_units_conj g.val u.val⟩
  apply Finite.of_injective f
  intro q r he
  let g : (Subgroup.normalizer (T : Set B)) := Quotient.out q
  let h : (Subgroup.normalizer (T : Set B)) := Quotient.out r
  have hc : g.val * u * g.val⁻¹ = h.val * u * h.val⁻¹ :=
    Units.ext (congrArg Subtype.val he)
  have hc' := (normalizer_conj_eq_iff u g h).mp hc
  have hq : (g : rationalWeylGroup u) = q := Quotient.out_eq' q
  have hr : (h : rationalWeylGroup u) = r := Quotient.out_eq' r
  rw [← hq,← hr,QuotientGroup.eq]
  exact hc'

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
