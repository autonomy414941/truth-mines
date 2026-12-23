/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Unipotent
public import TruthMines.Core.NumberTheory.Automorphic.LocalMeasure
public import TruthMines.Core.NumberTheory.Arith.Thesis.Local
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.InversionRoots
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# The actual inversion subgroup and its Haar normalization

The subgroup is `U ∩ w U⁻ w⁻¹` inside the same general linear group as the
normalized induction. Its Haar measure assigns mass one to its compact open
intersection with the hyperspecial group.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open Matrix MeasureTheory Topology
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {F : Type*} [Field F] {n : ℕ}

def inversionUnipotent (F : Type*) [Field F] (w : Equiv.Perm (Fin n)) :
    Subgroup (GeneralLinearGroup (Fin n) F) :=
  upperUnipotentSubgroup F n ⊓
    (lowerUnipotentSubgroup F n).comap (MulAut.conj (weylRepresentative F w⁻¹)).toMonoidHom

theorem mem_inversionUnipotent_iff (w : Equiv.Perm (Fin n))
    (g : GeneralLinearGroup (Fin n) F) :
    g ∈ inversionUnipotent F w ↔
      (∀ a b : Fin n, b < a → g.val a b = 0) ∧ (∀ a : Fin n, g.val a a = 1) ∧
        (∀ a b : Fin n, w.symm a < w.symm b → g.val a b = 0) := by
  let P := weylRepresentative F w⁻¹
  change (g ∈ upperUnipotentSubgroup F n ∧ P * g * P⁻¹ ∈ lowerUnipotentSubgroup F n) ↔ _
  rw [mem_upperUnipotentSubgroup_iff, mem_lowerUnipotentSubgroup_iff]
  simp only [P, weylRepresentative_conj_apply, Equiv.Perm.inv_def, Equiv.symm_symm]
  constructor
  · rintro ⟨⟨hg,hd⟩,hw,_⟩
    refine ⟨hg,hd,fun a b hab => ?_⟩
    simpa only [Equiv.apply_symm_apply] using hw (w.symm a) (w.symm b) hab
  · rintro ⟨hg,hd,hw⟩
    refine ⟨⟨hg,hd⟩,fun a b hab => hw (w a) (w b) ?_,fun a => hd (w a)⟩
    simpa only [Equiv.symm_apply_apply] using hab

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v

theorem continuous_finitePlaceGL_entry (a b : Fin n) :
    Continuous (fun g : Gv => g.val a b) := by
  have hv : Continuous (fun g : Gv => (g.val : Matrix (Fin n) (Fin n) Fv)) :=
    Units.continuous_val
  exact (continuous_apply b).comp ((continuous_apply a).comp hv)

theorem inversionUnipotent_isClosed (w : Equiv.Perm (Fin n)) :
    IsClosed (inversionUnipotent Fv w : Set Gv) := by
  have he : (inversionUnipotent Fv w : Set Gv) = {g |
      (∀ a b : Fin n, b < a → g.val a b = 0) ∧ (∀ a : Fin n, g.val a a = 1) ∧
        ∀ a b : Fin n, w.symm a < w.symm b → g.val a b = 0} := Set.ext
    (fun g => mem_inversionUnipotent_iff w g)
  rw [he, Set.ofPred_and, Set.ofPred_and]
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun a => isClosed_iInter (fun b =>
      isClosed_iInter (fun _ => isClosed_eq (continuous_finitePlaceGL_entry v a b) continuous_const)))
  · apply IsClosed.inter
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun a => isClosed_eq (continuous_finitePlaceGL_entry v a a) continuous_const)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun a => isClosed_iInter (fun b =>
        isClosed_iInter (fun _ => isClosed_eq (continuous_finitePlaceGL_entry v a b) continuous_const)))

theorem inversionUnipotent_subtype_isClosedEmbedding (w : Equiv.Perm (Fin n)) :
    IsClosedEmbedding ((inversionUnipotent Fv w).subtype) := by
  exact IsClosedEmbedding.subtypeVal (inversionUnipotent_isClosed v w)

/-- The integral points of the actual inversion subgroup. -/
def inversionUnipotentIntegers (w : Equiv.Perm (Fin n)) :
    Subgroup (inversionUnipotent Fv w) :=
  (finitePlaceIntegralSubgroup n v).comap (inversionUnipotent Fv w).subtype

theorem inversionUnipotentIntegers_isCompact (w : Equiv.Perm (Fin n)) :
    IsCompact (inversionUnipotentIntegers v w : Set (inversionUnipotent Fv w)) :=
  (inversionUnipotent_subtype_isClosedEmbedding v w).isCompact_preimage
    (finitePlaceIntegralSubgroup_isCompact n v)

theorem inversionUnipotentIntegers_isOpen (w : Equiv.Perm (Fin n)) :
    IsOpen (inversionUnipotentIntegers v w : Set (inversionUnipotent Fv w)) :=
  (finitePlaceIntegralSubgroup_isOpen n v).preimage
    (inversionUnipotent_subtype_isClosedEmbedding v w).continuous

def inversionUnipotentPositiveCompact (w : Equiv.Perm (Fin n)) :
    TopologicalSpace.PositiveCompacts (inversionUnipotent Fv w) :=
  ⟨⟨inversionUnipotentIntegers v w, inversionUnipotentIntegers_isCompact v w⟩, by
    rw [(inversionUnipotentIntegers_isOpen v w).interior_eq]
    exact ⟨1, (inversionUnipotentIntegers v w).one_mem⟩⟩

instance inversionUnipotent_secondCountable (w : Equiv.Perm (Fin n)) :
    SecondCountableTopology (inversionUnipotent Fv w) := by
  let _ : SecondCountableTopology Gv := generalLinearGroup_secondCountable n
  exact (inversionUnipotent_subtype_isClosedEmbedding v w).isEmbedding.secondCountableTopology

/-- The standard Haar measure used in the spherical intertwining integral. -/
def inversionUnipotentHaar (w : Equiv.Perm (Fin n)) :
    Measure (inversionUnipotent Fv w) :=
  Measure.haarMeasure (inversionUnipotentPositiveCompact v w)

instance inversionUnipotentHaar_isHaar (w : Equiv.Perm (Fin n)) :
    Measure.IsHaarMeasure (inversionUnipotentHaar v w) := by
  unfold inversionUnipotentHaar
  infer_instance

@[simp] theorem inversionUnipotentHaar_integers (w : Equiv.Perm (Fin n)) :
    inversionUnipotentHaar v w (inversionUnipotentIntegers v w) = 1 :=
  Measure.haarMeasure_self (K₀ := inversionUnipotentPositiveCompact v w)

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining
