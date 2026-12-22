import CasselsIdeleClassH2Scratch
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith.Local
open CategoryTheory groupCohomology
open scoped Classical

set_option autoImplicit false
noncomputable section
namespace CasselsCyclicClassNormCharacterScratch

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- The already-proved reciprocity match has the exact cyclic idèle norm
kernel, not only inclusion. This is the bridge to the native H² comparison. -/
theorem norm_kernel_of_matched_character (χ : GalChar K) :
    Descent.norms χ = χ.hecke.ker := by
  let : Full := TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  let ψ := χ.hecke
  have hMatch : Match χ ψ := χ.match_hecke
  have hle : Descent.norms χ ≤ ψ.ker := Descent.matched_mem hMatch
  have hIdx : (Descent.norms χ).index = orderOf χ := by
    have h := CasselsHasseNormScratch.cyclic_norm_index (K := K) (L := χ.H)
    change (Descent.norms χ).index = Module.finrank K χ.H at h
    exact h.trans χ.finrank_H
  have hPos : 0 < orderOf χ := χ.orderOf_pos
  have hMul := Subgroup.relIndex_mul_index hle
  have hCK : ψ.ker.index ≠ 0 := by
    intro hn
    rw [hn,mul_zero,hIdx] at hMul
    exact hPos.ne' hMul.symm
  have hψ : ψ.ker.index = orderOf χ := by
    calc
      _ = orderOf ψ.toChar := (ψ.toChar.orderOf_eq ⟨hCK⟩).symm
      _ = orderOf ψ := ψ.orderOf_toChar
      _ = orderOf χ := (hMatch.order_eq NormBound.assemblyStep).symm
  rw [hψ,hIdx] at hMul
  have hRel : (Descent.norms χ).relIndex ψ.ker = 1 :=
    Nat.eq_of_mul_eq_mul_right hPos (hMul.trans (one_mul _).symm)
  exact le_antisymm hle (Subgroup.relIndex_eq_one.mp hRel)

local instance (χ : GalChar K) : CommGroup Gal(χ.H/K) := IsCyclic.commGroup

/-- The native cyclic idèle-class H² identifies with the image of the
already matched global reciprocity character. No arbitrary character is
assumed to be faithful beyond its actual cut-out field. -/
def cyclicH2EquivCharacterRange (χ : GalChar K) (g : Gal(χ.H/K))
    (hg : ∀ s : Gal(χ.H/K), s ∈ Subgroup.zpowers g) :
    Multiplicative (groupCohomology (CasselsIdeleClassH90Scratch.ideleClassRep K χ.H) 2) ≃*
      χ.hecke.toChar.toUnits.range := by
  let e := CasselsIdeleClassH90Scratch.cyclicGlobalH2EquivNormQuotient g hg
  have hK : Descent.norms χ = χ.hecke.toChar.toUnits.ker :=
    (norm_kernel_of_matched_character χ).trans χ.hecke.toChar.ker_toUnits.symm
  exact e.symm.trans ((QuotientGroup.quotientMulEquivOfEq hK).trans
    (QuotientGroup.quotientKerEquivRange χ.hecke.toChar.toUnits))

/-- The cohomology-to-character isomorphism sends the base-idèle
cyclic-resolution cycle to the actual matched character value. -/
theorem cyclicH2EquivCharacterRange_apply (χ : GalChar K) (g : Gal(χ.H/K))
    (hg : ∀ s : Gal(χ.H/K), s ∈ Subgroup.zpowers g) (x : Idele K) :
    ((cyclicH2EquivCharacterRange χ g hg
      (CasselsIdeleClassH90Scratch.cyclicGlobalClassMul g hg x)).val : qbar) =
      χ.hecke x := by
  let e := CasselsIdeleClassH90Scratch.cyclicGlobalH2EquivNormQuotient g hg
  let N := (Idele.diag (K := K)).range ⊔ (Idele.normMap (algebraMap K χ.H)).range
  let xQ : Idele K ⧸ N := QuotientGroup.mk x
  have he : e xQ = CasselsIdeleClassH90Scratch.cyclicGlobalClassMul g hg x := rfl
  rw [← he]
  have hK : N = χ.hecke.toChar.toUnits.ker :=
    (norm_kernel_of_matched_character χ).trans χ.hecke.toChar.ker_toUnits.symm
  let e' := (QuotientGroup.quotientMulEquivOfEq hK).trans
    (QuotientGroup.quotientKerEquivRange χ.hecke.toChar.toUnits)
  change ((e' (e.symm (e xQ))).val : qbar) = _
  rw [e.symm_apply_apply]
  rfl

/-- The sign convention of the actual character evaluation is arithmetic
Frobenius on a uniformizer at an unramified finite place. -/
theorem cyclicH2_character_uniformizer (χ : GalChar K) (g : Gal(χ.H/K))
    (hg : ∀ s : Gal(χ.H/K), s ∈ Subgroup.zpowers g) {p : ℕ} [Fact p.Prime]
    (ι : qbar →+* Qpbar p) (s : GK K) (hs : IsGeoFrobK K ι s⁻¹)
    (hU : χ.hecke.Unramified (finPlace K ι)) :
    ((cyclicH2EquivCharacterRange χ g hg
      (CasselsIdeleClassH90Scratch.cyclicGlobalClassMul g hg
        (Idele.single (Place.fin (finPlace K ι)) (finPlace K ι).uniformizer))).val : qbar) =
      χ s := by
  rw [cyclicH2EquivCharacterRange_apply]
  let : Full := TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  exact hU.euler_eq.symm.trans (χ.match_hecke.euler ι hU hs)

/-- The local matched character kills the actual completion norm; no
condition on ramification is needed. -/
theorem local_matched_character_of_norm (χ : GalChar K)
    {v : Place K} {w : Place χ.H}
    (h : w.comap (algebraMap K χ.H) = v) (x : w.Completionˣ) :
    χ.hecke.component v (Place.normMap h x) = 1 := by
  change χ.hecke (Idele.single v (Place.normMap h x)) = 1
  rw [← Idele.normMap_single h]
  apply χ.hecke.mem_ker.mp
  rw [← norm_kernel_of_matched_character χ]
  exact Subgroup.mem_sup_right ⟨Idele.single w x,rfl⟩

/-- The principal product formula in the multiplicative character model
of the cyclic comparison. This is not yet the absolute Brauer sum. -/
theorem local_matched_character_principal_product (χ : GalChar K) (a : Kˣ) :
    (∏ᶠ v : Place K, χ.hecke.component v (Idele.diag a v)) = 1 :=
  (χ.hecke.finprod_component (Idele.diag a)).trans (χ.hecke.principal a)

/-- At a finite completion the matched value depends only on the
restriction of the absolute Galois character to that completion. -/
theorem local_matched_character_eq_of_restriction (χ η : GalChar K)
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    (h : ∀ s : localGal K ι, χ (resK K ι s) = η (resK K ι s)) :
    χ.hecke.component (Place.fin (finPlace K ι)) =
      η.hecke.component (Place.fin (finPlace K ι)) := by
  let : Full := TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  let v := Place.fin (finPlace K ι)
  have hm := (χ.match_hecke.div η.match_hecke).localInfo ι
  apply TruthMines.Core.NumberTheory.Arith.CFT.Char.ext
  intro x
  have hx : ((χ.hecke / η.hecke).component v) x ∈
      Set.range (fun s : localGal K ι => (χ / η) (resK K ι s)) := by
    rw [hm.decomposition]
    exact ⟨x,rfl⟩
  obtain ⟨s,hs⟩ := hx
  have hs' : (χ / η) (resK K ι s) = 1 := by
    rw [Char.div_apply,h s,div_self (η.ne_zero _)]
  have hquot := hs.symm.trans hs'
  rw [Hecke.component_apply,Hecke.div_apply] at hquot
  exact (div_eq_one_iff_eq (η.hecke.ne_zero _)).mp hquot

#print axioms norm_kernel_of_matched_character
#print axioms cyclicH2EquivCharacterRange
#print axioms cyclicH2_character_uniformizer
#print axioms local_matched_character_of_norm
#print axioms local_matched_character_principal_product
#print axioms local_matched_character_eq_of_restriction

end CasselsCyclicClassNormCharacterScratch
