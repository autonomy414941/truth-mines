import CasselsRelativeBrauerDetectionScratch
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

set_option autoImplicit false
noncomputable section

namespace CasselsRelativeBrauerLocalizationCochainScratch

open TruthMines.Core.NumberTheory.Arith
open CasselsActualIdeleSequenceScratch CasselsIdeleH2DetectionScratch
open CasselsRelativeBrauerDetectionScratch
open CategoryTheory groupCohomology Rep MulAction

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]

local notation "i" => algebraMap K L
local notation "G" => Gal(L/K)

private theorem completionH2Iso_from_cocycle {v : Place K} {w : Place L} (hw : w.comap i = v)
    (z : cocycles₂ (localRep (K := K) w)) :
    letI := Place.mapAlgebra _ hw
    let B := Rep.ofAlgebraAutOnUnits v.Completion w.Completion
    let e := Place.stabilizerEquiv hw
    ∃ c : cocycles₂ B,
      (completionH2Iso hw).hom (H2π _ z) = H2π B c ∧
      ∀ (a b : Gal(w.Completion/v.Completion)),
        (show Additive w.Completionˣ from c (a,b)) =
          (show Additive w.Completionˣ from z (e.symm a,e.symm b)) := by
  let := Place.mapAlgebra _ hw
  let B := Rep.ofAlgebraAutOnUnits v.Completion w.Completion
  let ε := Place.stabilizerEquiv hw
  let f := ε.symm.toMonoidHom
  let φ : Rep.res f (localRep (K := K) w) ⟶ B :=
    Rep.ofHom ⟨(LinearMap.id : Additive w.Completionˣ →ₗ[ℤ] Additive w.Completionˣ),
      fun g => by
        apply LinearMap.ext
        intro x
        let x₀ : Additive w.Completionˣ := x
        change Additive.ofMul (Place.mapUnits (Place.stabilizer_comap (ε.symm g)) x₀.toMul) =
          Additive.ofMul (g • x₀.toMul)
        exact congrArg (fun s : Gal(w.Completion/v.Completion) =>
          Additive.ofMul (s • x₀.toMul)) (ε.apply_symm_apply g)⟩
  have he : (completionH2Iso hw).hom = groupCohomology.map f φ 2 := rfl
  let c := mapCocycles₂ f φ z
  exact ⟨c,by rw [he]; exact H2π_comp_map_apply _ _ z,fun _ _ => rfl⟩

/-- The relative localization evaluated on an actual field-units
cocycle is precisely restriction along the decomposition group,
with the coefficient sent by the global-to-completion algebra map. -/
theorem relativeBrauerLocalization_from_cocycle (w : Place L)
    (z : cocycles₂ (Rep.ofAlgebraAutOnUnits K L)) :
    let v := w.comap i
    letI := Place.mapAlgebra i (w := w) (v := v) rfl
    let B := Rep.ofAlgebraAutOnUnits v.Completion w.Completion
    let e := Place.stabilizerEquiv (K := K) (L := L) (w := w) (v := v) rfl
    ∃ c : cocycles₂ B,
      relativeBrauerLocalization w (H2π _ z) = H2π B c ∧
      ∀ (a b : Gal(w.Completion/v.Completion)),
        (show Additive w.Completionˣ from c (a,b)).toMul =
          Units.map (algebraMap L w.Completion).toMonoidHom
            (show Additive Lˣ from z ((e.symm a).val,(e.symm b).val)).toMul := by
  let v := w.comap i
  letI := Place.mapAlgebra i (w := w) (v := v) rfl
  let A := Rep.ofAlgebraAutOnUnits K L
  let J := ideleRep K L
  let M := localRep (K := K) w
  let p : A ⟶ J := principalRepMap
  let z₁ : cocycles₂ J := mapCocycles₂ (MonoidHom.id G) p z
  let z₂ : cocycles₂ M := mapCocycles₂ (D (K := K) w).subtype (evalRep w) z₁
  have h₁ : ((groupCohomology.functor ℤ G 2).map p) (H2π A z) = H2π J z₁ :=
    H2π_comp_map_apply _ _ z
  have h₂ : localize w (H2π J z₁) = H2π M z₂ :=
    H2π_comp_map_apply _ _ z₁
  obtain ⟨c,hc,hVal⟩ := completionH2Iso_from_cocycle (w := w) (v := v) rfl z₂
  refine ⟨c,?_,?_⟩
  · change (completionH2Iso (K := K) (L := L) (w := w) (v := v) rfl).hom
      (localize w (((groupCohomology.functor ℤ G 2).map p) (H2π A z))) = _
    rw [h₁,h₂,hc]
  · intro a b
    exact congrArg (Additive.toMul : Additive w.Completionˣ → w.Completionˣ) (hVal a b)

#print axioms relativeBrauerLocalization_from_cocycle

end CasselsRelativeBrauerLocalizationCochainScratch
