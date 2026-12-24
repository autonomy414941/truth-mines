/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.CFT.Lower
public import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import TruthMines.Core.NumberTheory.Arith.Prime.Chebotarev
import TruthMines.Core.NumberTheory.Arith.Adele.Global
import TruthMines.Core.NumberTheory.Arith.Herbrand
import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal

/-!
# Hasse cyclic norm theorem

The exact S-unit index factorization and the upper norm bound identify
the locally normable S-units with global norms. Exhausting the finite
sets of places gives the actual local-global norm principle.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Arith.CFT
open MAction Place Filter Function
open scoped Classical
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] {s : Set Nat.Primes}

/-- For an adequately large set of primes, a locally normable S-unit of a
cyclic number-field extension is already an S-unit norm. -/
public theorem sUnit_idelicNorm_eq_norm [IsCyclic Gal(L/K)] (hs : s.Finite)
    (hc : Idele.Clears K s) (hc' : Idele.Clears L s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1) :
    (Idele.normMap (algebraMap K L)).range.comap
      (Idele.diag.comp (SUnits K s).subtype) =
        (SUnits.norm (S := s) (L := L) K).range := by
  let z (v : Place K) : Above (algebraMap K L) v := Classical.ofNonempty
  let U v := (normMap (z v).property).range
  have hu : (Idele.normMap (algebraMap K L)).range = Idele.box U := norm_idelic_box z
  have lower := NormBound.assemblyStep K L
  have hi (v : Place K) : (U v).index = (z v).val.relDeg (algebraMap K L) :=
    lower.localIndex v (z v).val (z v).property
  have ho (v) (hv : v ∉ places K s) : v.subgroup ≤ U v :=
    unit_norm_outside z he units_unramified_norm v hv
  obtain ⟨e,hj,hk⟩ := sUnit_idelicNorm_index_product hs hc hc' he z U hu hi ho
  let J := (Idele.normMap (algebraMap K L)).range.comap (Idele.diag.comp (SUnits K s).subtype)
  let N := (SUnits.norm (S := s) (L := L) K).range
  let k := ((Idele.diag (K := K)).range ⊔ (Idele.normMap (algebraMap K L)).range).index
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have hk_eq : k = Module.finrank K L := by
    apply le_antisymm (UpperNorm.assemblyStep K L lower.isOpen)
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hk) lower.index.2
  change J.index * k = N.index * Module.finrank K L at e
  rw [hk_eq] at e
  have heq : J.index = N.index := Nat.eq_of_mul_eq_mul_right (Module.finrank_pos) e
  have hle : N ≤ J := sUnitNorm_range_le_idelicNorm
  apply le_antisymm ?_ hle
  rw [← Subgroup.relIndex_eq_one]
  exact mul_right_cancel₀ hj ((Subgroup.relIndex_mul_index hle).trans (heq.symm.trans (one_mul _).symm))

/-- Hasse's cyclic norm theorem, for actual units and ideles of arbitrary
number fields, without a selected model in an algebraic closure. -/
public theorem cyclic_norm_iff_idelic_norm [IsCyclic Gal(L/K)] (x : Kˣ) :
    x ∈ (Units.map (Algebra.norm K) : Lˣ →* Kˣ).range ↔
      Idele.diag x ∈ (Idele.normMap (algebraMap K L)).range := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨Idele.diag y, Idele.normMap_diag K y⟩
  · intro hx
    obtain ⟨k,hfk,hck⟩ := Idele.exists_clears K
    obtain ⟨l,hfl,hcl⟩ := Idele.exists_clears L
    obtain ⟨t,hft,ht⟩ := Idele.exists_restricted (Idele.diag x)
    let r := {w : FinPlace L | w.relE (algebraMap K L) ≠ 1}
    have hr : r.Finite := FinPlace.eventually_relE _
    let s := k ∪ l ∪ t ∪ FinPlace.resPrime '' r
    have hs : s.Finite := ((hfk.union hfl).union hft).union (hr.image FinPlace.resPrime)
    have hK : Idele.Clears K s := hck.mono (fun _ h ↦ .inl (.inl (.inl h)))
    have hL : Idele.Clears L s := hcl.mono (fun _ h ↦ .inl (.inl (.inr h)))
    have he (w : FinPlace L) (hw : w.resPrime ∉ s) : w.relE (algebraMap K L) = 1 :=
      by_contra fun h ↦ hw (.inr ⟨w,h,rfl⟩)
    have hxS : x ∈ SUnits K s := (Idele.diag_mem_restricted s x).mp
      ((Idele.restricted_mono (show t ⊆ s from fun _ h ↦ .inl (.inr h))) ht)
    have hxJ : (⟨x,hxS⟩ : SUnits K s) ∈
        (Idele.normMap (algebraMap K L)).range.comap (Idele.diag.comp (SUnits K s).subtype) := hx
    rw [sUnit_idelicNorm_eq_norm hs hK hL he] at hxJ
    obtain ⟨y,hy⟩ := hxJ
    exact ⟨y.val, congrArg Subtype.val hy⟩

/-- Local formulation of Hasse's cyclic norm theorem at every place,
including archimedean and split places. -/
public theorem cyclic_norm_iff_every_local_norm [IsCyclic Gal(L/K)] (x : Kˣ) :
    x ∈ (Units.map (Algebra.norm K) : Lˣ →* Kˣ).range ↔
      ∀ v w (h : (w : Place L).comap (algebraMap K L) = v),
        Idele.diag x v ∈ (Place.normMap h).range :=
  (cyclic_norm_iff_idelic_norm x).trans (mem_norm_id _)

end TruthMines.Core.NumberTheory.Arith.CFT
