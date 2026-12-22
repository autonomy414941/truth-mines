import CasselsRelativeBrauerLocalizationCochainScratch
import CasselsBrauerBocksteinScratch

set_option autoImplicit false
noncomputable section

namespace CasselsRelativeBrauerCharacterLocalizationScratch

open TruthMines.Core.NumberTheory.Arith
open CasselsRelativeBrauerDetectionScratch CasselsRelativeBrauerLocalizationCochainScratch
open CasselsRationalCircleTorsionScratch CasselsBrauerBocksteinScratch
open CategoryTheory Rep groupCohomology MulAction

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]

local notation "i" => algebraMap K L

private abbrev V (w : Place L) := w.comap i

private abbrev placeAlg (w : Place L) := Place.mapAlgebra i (w := w) (v := V (K := K) w) rfl

/-- The canonical inclusion of the decomposition group, with its
source written as the Galois group of the actual completion extension. -/
def placeAutToGlobal (w : Place L) :
    letI := placeAlg (K := K) w
    Gal(w.Completion/(V (K := K) w).Completion) →* Gal(L/K) := by
  let := placeAlg (K := K) w
  let e := Place.stabilizerEquiv (K := K) (L := L) (w := w) (v := V (K := K) w) rfl
  exact (stabilizer Gal(L/K) w).subtype.comp e.symm.toMonoidHom

private abbrev A := Rep.ofAlgebraAutOnUnits K L

private abbrev B (w : Place L) :=
  letI := placeAlg (K := K) w
  Rep.ofAlgebraAutOnUnits (V (K := K) w).Completion w.Completion

/-- Coefficient inclusion on actual field units after restricting to
the decomposition group. -/
def completionUnitCoeff (w : Place L) :
    letI := placeAlg (K := K) w
    Rep.res (placeAutToGlobal (K := K) w) (A (K := K) (L := L)) ⟶ B (K := K) w := by
  let := placeAlg (K := K) w
  let e := Place.stabilizerEquiv (K := K) (L := L) (w := w) (v := V (K := K) w) rfl
  refine Rep.ofHom ⟨(Units.map (algebraMap L w.Completion).toMonoidHom).toAdditive.toIntLinearMap,
    fun s => ?_⟩
  apply LinearMap.ext
  intro x
  let u : Additive Lˣ := x
  let t := e.symm s
  apply Additive.toMul.injective
  apply Units.ext
  change algebraMap L w.Completion (t.val u.toMul.val) =
    s (algebraMap L w.Completion u.toMul.val)
  calc
    _ = Place.map (t.val : L →+* L) (Place.stabilizer_comap t)
        (algebraMap L w.Completion u.toMul.val) := (Place.map_algebraMap ..).symm
    _ = e t (algebraMap L w.Completion u.toMul.val) := rfl
    _ = _ := congrArg (fun r : Gal(w.Completion/(V (K := K) w).Completion) =>
      r (algebraMap L w.Completion u.toMul.val)) (e.apply_symm_apply s)

set_option maxHeartbeats 500000 in
/-- The idelic definition of localization agrees with its intrinsic
native cohomology map, not only on classes selected by a cyclic chart. -/
theorem relativeLocalization_eq_native_map (w : Place L) :
    letI := placeAlg (K := K) w
    relativeBrauerLocalization (K := K) w =
      groupCohomology.map (placeAutToGlobal (K := K) w) (completionUnitCoeff (K := K) w) 2 := by
  let := placeAlg (K := K) w
  let U := A (K := K) (L := L)
  let M := B (K := K) w
  let f := placeAutToGlobal (K := K) w
  let p := completionUnitCoeff (K := K) w
  let r : H2 U ⟶ H2 M := relativeBrauerLocalization (K := K) w
  let t : H2 U ⟶ H2 M := groupCohomology.map f p 2
  change r = t
  refine ModuleCat.hom_ext (LinearMap.ext (fun (x : H2 U) => ?_))
  change r x = t x
  refine H2_induction_on x (fun z => ?_)
  let d : cocycles₂ M := mapCocycles₂ f p z
  obtain ⟨c,hc,hval⟩ := relativeBrauerLocalization_from_cocycle (K := K) w z
  have hcd : (show cocycles₂ M from c) = d := by
    refine cocycles₂_ext (fun s t => ?_)
    apply Additive.toMul.injective
    exact hval s t
  exact hc.trans ((congrArg (fun u : cocycles₂ M => H2π M u) hcd).trans
    (H2π_comp_map_apply f p z).symm)

/-- Cyclic classes localize to the class of the restricted character
and the actual completed scalar. This is the finite-level connector
between the analytic norm character and the Brauer comparison. -/
theorem relativeLocalization_of_characterClass (w : Place L)
    (χ : Gal(L/K) →* Multiplicative rationalModIntegers)
    (a : A (K := K) (L := L)) (ha : ∀ g, (A (K := K) (L := L)).ρ g a = a) :
    letI := placeAlg (K := K) w
    let f := placeAutToGlobal (K := K) w
    let p := completionUnitCoeff (K := K) w
    let b := p.hom a
    ∃ hb : ∀ g, (B (K := K) w).ρ g b = b,
      relativeBrauerLocalization w (characterBrauer Gal(L/K) (A (K := K) (L := L)) a ha χ).toAdd =
        (characterBrauer Gal(w.Completion/(V (K := K) w).Completion) (B (K := K) w) b hb (χ.comp f)).toAdd := by
  let := placeAlg (K := K) w
  let f := placeAutToGlobal (K := K) w
  let p := completionUnitCoeff (K := K) w
  have hb (g : Gal(w.Completion/(V (K := K) w).Completion)) : (B (K := K) w).ρ g (p.hom a) = p.hom a := by
    have h := hom_comm_apply p g a
    change p.hom ((A (K := K) (L := L)).ρ (f g) a) = (B (K := K) w).ρ g (p.hom a) at h
    rw [ha] at h
    exact h.symm
  refine ⟨hb,?_⟩
  rw [relativeLocalization_eq_native_map]
  exact characterBrauer_restrict _ f p χ a ha hb

#print axioms completionUnitCoeff
#print axioms relativeLocalization_eq_native_map
#print axioms relativeLocalization_of_characterClass

end CasselsRelativeBrauerCharacterLocalizationScratch
