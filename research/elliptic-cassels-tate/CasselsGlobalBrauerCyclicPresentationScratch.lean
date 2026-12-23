import CasselsPointedLocalizedBrauerSplittingScratch
import CasselsScalarBrauerFiniteSupportScratch

set_option autoImplicit false
noncomputable section

namespace CasselsGlobalBrauerCyclicPresentationScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Transcendence
open CasselsRelativeBrauerDetectionScratch CasselsRelativeBrauerSemilinearScratch
open CasselsBrauerCompletionBaseChangeScratch CasselsBrauerLocalizationCompositeScratch
open CasselsBrauerGlobalAuxiliaryScratch CasselsScalarBrauerFiniteSupportScratch
open CasselsPointedLocalizedBrauerSplittingScratch
open CasselsPAdicCanonicalComparisonStageScratch
open CasselsRelativeLocalCharacterScratch CasselsH2ActualGaloisTowerScratch
open CategoryTheory Filter
open scoped Classical

section Generic

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]

private theorem relative_detected_at_explicit_places (x : relativeH2 K L)
    (h : ∀ w : Place L, ∃ (v : Place K) (e : w.comap (algebraMap K L) = v),
      relativeLocalizationAt w v e x = 0) : x = 0 := by
  apply relativeBrauer_detected_at_completions
  intro w
  obtain ⟨v,e,hv⟩ := h w
  exact (relativeLocalizationAt_eq_zero_iff w v e x).1 hv

private theorem relative_eventually_zero_explicit (x : relativeH2 K L) :
    ∀ᶠ w : FinPlace L in cofinite, ∀ (v : Place K)
      (e : (Place.fin w).comap (algebraMap K L) = v), relativeLocalizationAt (Place.fin w) v e x = 0 := by
  filter_upwards [relativeLocalization_eventually_zero x] with w h v e
  exact (relativeLocalizationAt_eq_zero_iff (Place.fin w) v e x).2 h

end Generic

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (hKL : K ≤ L) [(GKrel K L).Normal]

/-- Equality on the actual common finite Galois compositum, not merely
equality of local invariants. The left class comes from a cyclic cutout. -/
def CyclicScalarPresentation (x : letI := incAlg hKL; relativeH2 K L) (χ : GalChar K)
    (c : relativeH2 K χ.H) : Prop :=
  let W := L ⊔ χ.H
  letI : Algebra K L := incAlg hKL
  letI : Algebra K W := incAlg (hKL.trans le_sup_left)
  letI : Algebra L W := incAlg le_sup_left
  letI : Algebra χ.H W := incAlg le_sup_right
  letI := tower_inc hKL (show L ≤ W from le_sup_left)
  letI := tower_inc χ.le_H (show χ.H ≤ W from le_sup_right)
  letI : IsGalois K L := galoisRel hKL
  towerInflation K χ.H W c = towerInflation K L W x

set_option maxHeartbeats 150000 in
/-- Every scalar class on an actual finite Galois number-field stage
is inflated from a cyclic field, up to passage to their compositum.
Choose a single cyclic extension whose genuine residue degrees contain
the charts of the exceptional places and which is totally complex. -/
theorem exists_cyclic_scalar_presentation
    (x : letI := incAlg hKL; relativeH2 K L) :
    ∃ (χ : GalChar K) (c : relativeH2 K χ.H), CyclicScalarPresentation hKL x χ c := by
  letI : Algebra K L := incAlg hKL
  letI : IsGalois K L := galoisRel hKL
  let P (u : FinPlace L) : Prop := ∀ (v : Place K)
    (e : (Place.fin u).comap (algebraMap K L) = v), relativeLocalizationAt (Place.fin u) v e x = 0
  have hco : ∀ᶠ u : FinPlace L in cofinite, P u := relative_eventually_zero_explicit x
  have hBad : {v : FinPlace K | ¬ ∀ u : FinPlace.Above (inc hKL) v, P u.val}.Finite :=
    FinPlace.eventually_above (inc hKL) hco
  let S := hBad.toFinset
  let n := Module.finrank K L
  obtain ⟨χ,hAux,hArch⟩ := exists_cutout_for_finite_base_set S n Module.finrank_pos.ne'
  let C := χ.H
  let W := L ⊔ C
  let hKC : K ≤ C := χ.le_H
  let hLW : L ≤ W := le_sup_left
  let hCW : C ≤ W := le_sup_right
  let hKW : K ≤ W := hKL.trans hLW
  letI : NumberField W := inferInstanceAs (NumberField ↥(L ⊔ χ.H))
  letI : (GKrel K C).Normal := inferInstanceAs (GKrel K χ.H).Normal
  letI : (GKrel K W).Normal := by
    change (GKrel K (L ⊔ C)).Normal
    rw [GKrel_sup]
    infer_instance
  letI : Algebra K C := incAlg hKC
  letI : Algebra K W := incAlg hKW
  letI : Algebra L W := incAlg hLW
  letI : Algebra C W := incAlg hCW
  let := tower_inc hKL hLW
  let := tower_inc hKC hCW
  letI : IsGalois K C := galoisRel hKC
  letI : IsGalois K W := galoisRel hKW
  letI : IsGalois C W := IsGalois.tower_top_of_isGalois K C W
  letI : FiniteDimensional C W := FiniteDimensional.right K C W
  let z := towerInflation K L W x
  let y := towerRestriction K C W z
  have hy : y = 0 := by
    apply relative_detected_at_explicit_places
    intro u
    cases u with
    | inf u =>
      let v := u.comap (algebraMap C W)
      let h : (Place.inf u).comap (algebraMap C W) = Place.inf v := rfl
      exact ⟨Place.inf v,h,archRelative_zero_of_complex h (hArch v) _⟩
    | fin u =>
      let ι := pointAt u
      let v := finPlace K ι
      let s := finPlace L ι
      have hEither :
          relativeLocalizationAt (pointedPlace ι L) (pointedPlace ι K)
            (completionsOver ι hKL) x = 0 ∨
          relativeDegree u.resPrime (localField K ι) (localField L ι)
            (localField_monotone ι hKL) ∣ (finPlace C ι).relF (inc hKC) := by
        by_cases hv : v ∈ S
        · exact Or.inr ((pointedDegree_dvd_global ι hKL).trans (hAux ι hv))
        · have hv' : ∀ s' : FinPlace.Above (inc hKL) v, P s'.val :=
            not_not.mp (fun h => hv (hBad.mem_toFinset.mpr h))
          exact Or.inl (hv' ⟨s,comap_finPlace ι hKL⟩ (pointedPlace ι K) (completionsOver ι hKL))
      have hz₀ : ∃ (v' : Place C) (e : (pointedPlace ι W).comap (algebraMap C W) = v'),
          relativeLocalizationAt (pointedPlace ι W) v' e y = 0 :=
        ⟨pointedPlace ι C,completionsOver ι hCW,
          pointed_localized_inflate_restrict_zero hKL hKC hKW hLW hCW ι x hEither⟩
      exact (finPlace_pointAt u) ▸ hz₀
  obtain ⟨c,hc⟩ := ((actual_tower_H2_inflation_restriction K C W).2 z).1 hy
  exact ⟨χ,c,hc⟩

#print axioms exists_cyclic_scalar_presentation

end CasselsGlobalBrauerCyclicPresentationScratch
