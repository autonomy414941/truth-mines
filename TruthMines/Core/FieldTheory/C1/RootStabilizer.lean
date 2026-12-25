/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.PadicHodge.GaloisKummer
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The prime-to-p index of a primitive root stabilizer

The subgroup fixing a primitive p-th root in an algebraic Galois
extension is open. Its index is the size of its actual orbit, which
omits the identity among the p roots, hence is positive and less than p.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.PadicHodge
open MulAction

namespace TruthMines.Core.FieldTheory.C1

variable (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L]
variable (p : ℕ) [Fact p.Prime]

/-- The actual open subgroup fixing the given p-th root. -/
def rootStabilizer (ζ : rootsOfUnity p L) :
    OpenSubgroup (L ≃ₐ[K] L) := by
  refine ⟨MulAction.stabilizer _ ζ,?_⟩
  have hc := (roots_rep_orbit_locallyConstant (K := K) (L := L) p
      (Additive.ofMul ζ)).comp Additive.toMul
  exact hc.isOpen_fiber ζ

theorem rootStabilizer_fixes (ζ : rootsOfUnity p L) (g : rootStabilizer K L p ζ) :
    g.val • ζ = ζ := g.prop

/-- A primitive root stabilizer has index prime to p, by the orbit formula
and the fact that a primitive root cannot be sent to the identity. -/
theorem rootStabilizer_coprime_index (ζ : rootsOfUnity p L)
    (hζ : IsPrimitiveRoot (ζ : Lˣ) p) :
    Nat.Coprime p (rootStabilizer K L p ζ).toSubgroup.index := by
  classical
  let S := rootStabilizer K L p ζ
  let O := MulAction.orbit (L ≃ₐ[K] L) ζ
  have hone : (1 : rootsOfUnity p L) ∉ O := by
    rintro ⟨g,hg⟩
    have h := MulAction.injective g (hg.trans (smul_one g).symm)
    exact hζ.ne_one (Fact.out : p.Prime).one_lt (congrArg Subtype.val h)
  letI : Fintype (rootsOfUnity p L) := Fintype.ofFinite _
  letI : Fintype O := Fintype.ofFinite _
  have hlt : Nat.card O < Nat.card (rootsOfUnity p L) := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_not_surjective
      (Subtype.val : O → rootsOfUnity p L) Subtype.val_injective
    intro h
    obtain ⟨a,ha⟩ := h 1
    exact hone (ha ▸ a.prop)
  have hcard : Nat.card (rootsOfUnity p L) = p := hζ.card_rootsOfUnity'
  rw [hcard] at hlt
  have hidx : S.toSubgroup.index = Nat.card O := by
    exact (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer
      (L ≃ₐ[K] L) ζ)).symm
  have hpos : 0 < Nat.card O :=
    Finite.card_pos_iff.2 ⟨⟨ζ,MulAction.mem_orbit_self ζ⟩⟩
  have hnd : ¬ p ∣ S.toSubgroup.index := by
    rw [hidx]
    intro h
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos h)
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hnd

end TruthMines.Core.FieldTheory.C1
