-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.MonogenicTraceDual4

/-! The actual power basis of a monic polynomial quotient is compatible
with extension of coefficients. This identifies the embedded integral
lattice by integral coordinates, which will bound the finite conductor
quotient in Yun's local order calculation. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set Module
open scoped Classical BigOperators Polynomial

namespace TruthMines.Results.GL4BeyondEndoscopy

section Base

variable {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
variable (i : R →+* S) (P : R[X]) (hP : P.Monic)

def monogenicMappedBasis4 :
    Basis (Fin P.natDegree) S (AdjoinRoot (P.map i)) :=
  (AdjoinRoot.powerBasisAux' (hP.map i)).reindex (finCongr (hP.natDegree_map i))

theorem monogenicMappedBasis4_apply (j : Fin P.natDegree) :
    monogenicMappedBasis4 i P hP j = AdjoinRoot.root (P.map i) ^ j.val := by
  unfold monogenicMappedBasis4
  rw [Basis.reindex_apply]
  exact (AdjoinRoot.powerBasis' (hP.map i)).basis_eq_pow _

theorem monogenicBaseMap4_basis (j : Fin P.natDegree) :
    monogenicBaseMap4 i P ((AdjoinRoot.powerBasisAux' hP) j) =
      monogenicMappedBasis4 i P hP j := by
  have hb : AdjoinRoot.powerBasisAux' hP j = AdjoinRoot.root P ^ j.val :=
    (AdjoinRoot.powerBasis' hP).basis_eq_pow j
  rw [hb,monogenicMappedBasis4_apply,map_pow]
  change (monogenicBaseMap4 i P (AdjoinRoot.root P)) ^ j.val = _
  rw [monogenicBaseMap4,AdjoinRoot.map_root]

/-- Coordinate extension is literal: the same representative
coefficients are mapped by the given ring homomorphism. -/
theorem monogenicBaseMap4_repr (x : AdjoinRoot P) (j : Fin P.natDegree) :
    (monogenicMappedBasis4 i P hP).repr (monogenicBaseMap4 i P x) j =
      i ((AdjoinRoot.powerBasisAux' hP).repr x j) := by
  let b := (AdjoinRoot.powerBasisAux' hP)
  let b' := monogenicMappedBasis4 i P hP
  let φ := monogenicBaseMap4 i P
  have hsum : φ x = ∑ j, i (b.repr x j) • b' j := by
    calc
      _ = φ (∑ j, b.repr x j • b j) := congrArg φ (b.sum_repr x).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [Algebra.smul_def,Algebra.smul_def,map_mul]
        have hCoeff (a : R) :
            φ (algebraMap R (AdjoinRoot P) a) =
              algebraMap S (AdjoinRoot (P.map i)) (i a) := by
          change monogenicBaseMap4 i P (AdjoinRoot.of P a) = AdjoinRoot.of _ (i a)
          rw [monogenicBaseMap4,AdjoinRoot.map_of]
        rw [hCoeff,show φ (b k) = b' k from monogenicBaseMap4_basis i P hP k]
  have he : φ x = b'.equivFun.symm (fun j => i (b.repr x j)) := by
    rw [Basis.equivFun_symm_apply]
    exact hsum
  have hh := congrArg b'.equivFun he
  rw [LinearEquiv.apply_symm_apply] at hh
  exact congrFun hh j

/-- Membership in the actual embedded order is equivalent to every
coefficient in its power basis lying in the image of the integral ring,
with no missing saturation condition. -/
theorem monogenicBaseMap4_mem_range_iff (x : AdjoinRoot (P.map i)) :
    x ∈ Set.range (monogenicBaseMap4 i P) ↔
      ∀ j : Fin P.natDegree, (monogenicMappedBasis4 i P hP).repr x j ∈ Set.range i := by
  constructor
  · rintro ⟨u,rfl⟩ j
    exact ⟨(AdjoinRoot.powerBasisAux' hP).repr u j,(monogenicBaseMap4_repr i P hP u j).symm⟩
  · intro hx
    choose a ha using hx
    let b := (AdjoinRoot.powerBasisAux' hP)
    let b' := monogenicMappedBasis4 i P hP
    let u := b.equivFun.symm a
    refine ⟨u,b'.repr.injective ?_⟩
    ext j
    rw [show b'.repr (monogenicBaseMap4 i P u) j = i (b.repr u j) from monogenicBaseMap4_repr i P hP u j]
    exact (congrArg i (show b.repr u j = a j from congrFun (b.equivFun.apply_symm_apply a) j)).trans (ha j)

end Base

end TruthMines.Results.GL4BeyondEndoscopy
