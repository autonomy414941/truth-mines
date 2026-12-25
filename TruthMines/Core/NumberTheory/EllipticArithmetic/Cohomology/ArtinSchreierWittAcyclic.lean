/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierWittRepresentation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierSequence

/-!
# Acyclicity along the truncated Witt filtration

The native continuous long exact sequence and the equivariant
Verschiebung filtration carry additive-field acyclicity to each
truncated Witt module.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

local notation "AG" => (L ≃ₐ[K] L)
local notation "V" n => truncatedWittGaloisRep (K := K) (L := L) p n

private theorem truncatedWittZeroCohomology (q : ℕ) :
    Subsingleton (continuousCohomology (q+1) (discreteTopRep (V 0))) := by
  let A := V 0
  let C := equivariantTupleComplex A AG
  have he : (C.sc (q+1)).Exact := by
    apply (ShortComplex.exact_iff_of_iso (C.isoSc' (i := q) (j := q+1) (k := q+2)
      (CochainComplex.prev_nat_succ q) (CochainComplex.next ℕ (q+1)))).2
    apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    change Function.Exact (C.d q (q+1)) (C.d (q+1) (q+2))
    intro x
    constructor
    · intro _
      refine ⟨0,?_⟩
      apply Subtype.ext
      funext v
      exact TruncatedWittVector.ext (p := p) (fun i => Fin.elim0 i)
    · rintro ⟨y,rfl⟩
      exact congrArg (fun f => f y) (C.d_comp_d q (q+1) (q+2))
  have h := (ModuleCat.isZero_iff_subsingleton).1
    ((C.sc (q+1)).exact_iff_isZero_homology.1 he)
  let e := nativeContinuousTupleCohomologyEquiv A (q+1)
  exact ⟨fun a b => e.injective (h.elim _ _)⟩

private theorem truncatedWittCohomology_of_additive
    (hB : ∀ q : ℕ, Subsingleton (continuousCohomology (q+1)
      (discreteTopRep (Rep.ofAlgebraAut K L)))) (n q : ℕ) :
    Subsingleton (continuousCohomology (q+1) (discreteTopRep (V n))) := by
  induction n with
  | zero => exact truncatedWittZeroCohomology p q
  | succ n ih =>
    let hS := truncatedWittFiltration_shortExact (K := K) (L := L) p n
    let hV := truncatedWittGaloisRep_orbit (K := K) (L := L) p (n+1)
    have he := (nativeContinuousLongExact hS hV (q+1)).1
    have hz (a : continuousCohomology (q+1) (discreteTopRep (V (n+1)))) : a = 0 := by
      obtain ⟨x,hx⟩ := (he a).1 ((hB q).elim _ _)
      rw [ih.elim x 0,map_zero] at hx
      exact hx.symm
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩


/-- The actual additive truncated Witt-vector Galois module is acyclic
in every positive degree, over any Galois extension and at every length. -/
theorem truncatedWittGaloisCohomology_succ_subsingleton (n q : ℕ) :
    Subsingleton (continuousCohomology (q+1) (discreteTopRep (V n))) :=
  truncatedWittCohomology_of_additive p (additiveGaloisCohomology_succ_subsingleton K L) n q

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
