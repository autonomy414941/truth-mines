/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Thesis.HeightCompact
public import TruthMines.Core.NumberTheory.Automorphic.Global.NormOne
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Order.Compact

/-! # Compact matrix boxes in the determinant-module-one adelic group -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global

section
open Matrix Set Topology NumberField
open scoped Classical
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) (Adele K)
local notation "G" => AdelicGL n K

/-- Matrix adjugation is polynomial in the matrix entries. -/
private theorem continuous_adjugate : Continuous (fun A : M => A.adjugate) := by
  apply continuous_matrix
  intro i j
  simp_rw [Matrix.adjugate_apply]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro a b
  simp_rw [Matrix.updateRow_apply]
  split_ifs with h
  · exact continuous_const
  · exact (continuous_apply b).comp (continuous_apply a)

/-- A compact box of adelic matrix entries cuts out a compact set on the
determinant-module-one group. Its inverse entries remain in a compact box,
because the idelic inverse determinant has the same global height. -/
theorem isCompact_normOne_entries {D : Set M} (hD : IsCompact D) :
    IsCompact {g : G | g.val ∈ D ∧ determinantModulus n K g = 1} := by
  obtain ⟨B,hB⟩ := hD.bddAbove_image (f := fun A : M => A.det.height)
    (Adele.continuous_height.comp continuous_id.matrix_det).continuousOn
  let C : Set (Adele K) := {x | x.height ≤ B}
  have hC : IsCompact C := isCompact_height_le B
  let E : Set M := (fun p : Adele K × M => p.1 • p.2.adjugate) '' (C ×ˢ D)
  have hE : IsCompact E := (hC.prod hD).image
    (continuous_fst.smul ((continuous_adjugate n).comp continuous_snd))
  let X : Set G := (Units.embedProduct M) ⁻¹'
    (D ×ˢ (MulOpposite.opHomeomorph '' E))
  have hX : IsCompact X := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hD.prod (hE.image MulOpposite.opHomeomorph.continuous))
  refine hX.of_isClosed_subset
    ((hD.isClosed.preimage Units.continuous_val).inter
      (isClosed_eq (continuous_determinantModulus (K:=K) n) continuous_const)) ?_
  intro g hg
  refine ⟨hg.1, ?_⟩
  let t : Idele K := Idele.unitsEquiv.symm (GeneralLinearGroup.det g)
  have ht : Idele.moduleCharacter t = 1 := hg.2
  have he : (Idele.toAdele t⁻¹).height ≤ B := by
    rw [height_inv, ht, inv_one, mul_one]
    exact hB ⟨g.val, hg.1, rfl⟩
  refine ⟨↑g⁻¹, ?_, rfl⟩
  refine ⟨(Idele.toAdele t⁻¹,g.val), ⟨he,hg.1⟩, ?_⟩
  change Idele.toAdele t⁻¹ • g.val.adjugate = ↑g⁻¹
  have hu : IsUnit g.val.det := ⟨GeneralLinearGroup.det g,rfl⟩
  rw [GeneralLinearGroup.coe_inv]
  have hu' : hu.unit = GeneralLinearGroup.det g := Units.ext hu.unit_spec
  have h := (Matrix.nonsing_inv_apply (A:=g.val) hu).symm
  rw [hu'] at h
  exact h
end

end TruthMines.Core.NumberTheory.Automorphic.Global
