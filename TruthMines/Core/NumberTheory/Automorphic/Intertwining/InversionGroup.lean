/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.WeylGroup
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
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {F : Type*} [Field F] {n : ℕ}

/-- The actual subgroup `U ∩ w U⁻ w⁻¹`, realized by the canonical root-pattern subgroup. -/
abbrev inversionUnipotent (F : Type*) [Field F] (w : Equiv.Perm (Fin n)) :
    Subgroup (GeneralLinearGroup (Fin n) F) := (inversionRootPattern w).grp F

theorem mem_inversionUnipotent_iff (w : Equiv.Perm (Fin n))
    (g : GeneralLinearGroup (Fin n) F) :
    g ∈ inversionUnipotent F w ↔
      (∀ a b : Fin n, b < a → g.val a b = 0) ∧ (∀ a : Fin n, g.val a a = 1) ∧
        (∀ a b : Fin n, w.symm a < w.symm b → g.val a b = 0) := by
  rw [Pattern.mem_grp]
  constructor
  · intro hg
    refine ⟨fun a b hab => ?_, hg.diag, fun a b hab => ?_⟩
    · exact (hg (fun he => hab.asymm he.1)).trans (Matrix.one_apply_ne hab.ne')
    · exact (hg (fun he => hab.asymm he.2)).trans
        (Matrix.one_apply_ne (fun he => hab.ne (congrArg w.symm he)))
  · rintro ⟨hu,hd,hw⟩ a b hn
    by_cases hab : a = b
    · subst b
      rw [Matrix.one_apply_eq]
      exact hd a
    · rw [Matrix.one_apply_ne hab]
      rcases lt_or_gt_of_ne hab with h | h
      · apply hw
        have h' : w.symm a ≠ w.symm b := fun he => hab (w.symm.injective he)
        exact (lt_or_gt_of_ne h').resolve_right (fun he => hn ⟨h,he⟩)
      · exact hu a b h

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

instance inversionUnipotent_locallyCompact (w : Equiv.Perm (Fin n)) :
    LocallyCompactSpace (inversionUnipotent Fv w) := by
  let _ : LocallyCompactSpace (Matrix (Fin n) (Fin n) Fv) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → Fv))
  exact (inversionUnipotent_subtype_isClosedEmbedding v w).locallyCompactSpace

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
