import CasselsSimultaneousGlobalSplittingScratch
import CasselsArchRelativeBrauerInvariantScratch
import CasselsPointedFiniteBrauerInvariantScratch
import TruthMines.Core.NumberTheory.Arith.Local.Pointed

set_option autoImplicit false
noncomputable section

namespace CasselsBrauerGlobalAuxiliaryScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Arith.Place.Infinity
open TruthMines.Core.NumberTheory.Transcendence
open CasselsSimultaneousGlobalSplittingScratch CasselsRelativeBrauerSemilinearScratch
open CasselsPAdicCanonicalComparisonStageScratch CasselsPointedFiniteBrauerInvariantScratch
open CasselsArchRelativeBrauerInvariantScratch CasselsRelativeLocalCharacterScratch
open CategoryTheory groupCohomology MulAction
open scoped Classical

section Archimedean

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable {v : NumberField.InfinitePlace K} {w : NumberField.InfinitePlace L}
variable (h : (Place.inf w).comap (algebraMap K L) = Place.inf v)

local notation "F" => Place.Completion (Place.inf v)
local notation "E" => Place.Completion (Place.inf w)

/-- Over an actual complex completion the native relative class is
zero. Norm surjectivity follows from the trivial real sign of a
complex base, not from a special choice of over-place. -/
theorem archRelative_zero_of_complex (hv : v.IsComplex) :
    letI := Place.mapAlgebra (algebraMap K L) h
    ∀ x : relativeH2 F E, x = 0 := by
  let := Place.mapAlgebra (algebraMap K L) h
  let := Place.mapAlgebra_finite (algebraMap K L) h
  let := Place.mapAlgebra_isGalois h
  let := archCompletion_isCyclic h
  change ∀ x : relativeH2 F E, x = 0
  intro x
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(E/F))
  obtain ⟨a,ha⟩ := relativeClassMul_surjective F E g hg (Multiplicative.ofAdd x)
  have hn : a ∈ (Place.normMap h).range :=
    (mem_range_normMap h a).2 (fun _ => sign_complex hv a)
  have hn' : a ∈ (Units.map (Algebra.norm F (S := E))).range := hn
  have hz : relativeClassMul F E g hg a = 1 := by
    change a ∈ (relativeClassMul F E g hg).ker
    rwa [relativeClassMul_ker]
  exact congrArg Multiplicative.toAdd (ha.symm.trans hz)

end Archimedean

section ResidueDegree

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]

/-- The actual residue degree depends only on the place of the base
when the extension is Galois. -/
theorem residueDegree_eq_of_same_base {w z : FinPlace L}
    (h : w.comap (algebraMap K L) = z.comap (algebraMap K L)) :
    w.relF (algebraMap K L) = z.relF (algebraMap K L) := by
  have hb : (Place.fin w).comap (algebraMap K L) =
      (Place.fin z).comap (algebraMap K L) := congrArg Place.fin h
  obtain ⟨g,hg⟩ := Place.exists_smul (K := K) (y := Place.fin w) (z := Place.fin z) hb
  have h' : g • w = z := Place.fin.inj hg
  rw [← h',FinPlace.relF_smul]

end ResidueDegree

section LocalDegree

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (h : K ≤ L)
variable [(GKrel K L).Normal]

set_option maxHeartbeats 90000 in
/-- The true model completion degree divides the global degree: its
automorphisms are precisely a decomposition subgroup. -/
theorem pointedDegree_dvd_global :
    relativeDegree p (localField K ι) (localField L ι) (localField_monotone ι h) ∣
      (letI := incAlg h; Module.finrank K L) := by
  let F := localField K ι
  let E := localField L ι
  let v := Place.fin (finPlace K ι)
  let w := Place.fin (finPlace L ι)
  let B := v.Completion
  let T := w.Completion
  let t := localField_monotone ι h
  letI : Algebra K L := incAlg h
  letI : IsGalois K L := galoisRel h
  letI : Algebra B T := (Place.mapAlgebra (inc h) (completionsOver ι h)).toAlgebra
  letI : Algebra F E := (inclusionAlgebra t).toAlgebra
  letI : IsGalois F E := pointed_isGalois ι h
  letI : IsScalarTower ℚ_[p] F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : FiniteDimensional ℚ_[p] E := inferInstanceAs (FiniteDimensional ℚ_[p] (localField L ι))
  letI : FiniteDimensional F E := FiniteDimensional.right ℚ_[p] F E
  let r : B ≃+* F := (completionEquiv K ι).toRingEquiv
  let u : T ≃+* E := (completionEquiv L ι).toRingEquiv
  let e : Gal(T/B) ≃* Gal(E/F) :=
    semilinearAutEquiv r u (completionEquiv_commutes ι h)
  let s : stabilizer Gal(L/K) w ≃* Gal(T/B) := Place.stabilizerEquiv (completionsOver ι h)
  let D := stabilizer Gal(L/K) w
  have he : Nat.card Gal(E/F) = Nat.card D := (Nat.card_congr (s.trans e).toEquiv).symm
  change Module.finrank F E ∣ Module.finrank K L
  rw [← IsGalois.card_aut_eq_finrank F E, ← IsGalois.card_aut_eq_finrank K L, he]
  exact ⟨D.index, (D.index_mul_card).symm.trans (Nat.mul_comm ..)⟩

end LocalDegree

section Auxiliary

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- One genuine cyclic extension realizes a common residue-degree
divisor at every upper place above a finite set and is totally complex.
The conclusion does not depend on the chosen p-adic embeddings. -/
theorem exists_cutout_for_finite_base_set (S : Finset (FinPlace K))
    (n : ℕ) (hn : n ≠ 0) :
    ∃ χ : GalChar K,
      (∀ {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p),
        finPlace K ι ∈ S → n ∣ (finPlace χ.H ι).relF (inc χ.le_H)) ∧
      (∀ w : NumberField.InfinitePlace χ.H, w.IsComplex) := by
  let u (v : S) : FrobPoint := ⟨v.val.resPrime, pointAt v.val⟩
  obtain ⟨χ,hdeg,hArch⟩ := exists_global_cutout_with_residue_degrees (K := K)
    (↥S) u (fun _ => n) (fun _ => hn)
  refine ⟨χ,?_,?_⟩
  · intro p hp ι hv
    let v := finPlace K ι
    let κ := pointAt v
    have hb : (finPlace χ.H κ).comap (inc χ.le_H) = (finPlace χ.H ι).comap (inc χ.le_H) :=
      (comap_finPlace κ χ.le_H).trans ((finPlace_pointAt v).trans (comap_finPlace ι χ.le_H).symm)
    have hdeg' : n ∣ (finPlace χ.H κ).relF (inc χ.le_H) := hdeg ⟨v,hv⟩
    exact (residueDegree_eq_of_same_base (K := K) hb) ▸ hdeg'
  · intro w
    by_contra hw
    have hr : w.IsReal := not_not.mp ((NumberField.InfinitePlace.not_isReal_iff_isComplex (w := w)).not.2 hw)
    exact hw (hArch (w.comap (algebraMap K χ.H)) w rfl (hr.comap _))

end Auxiliary

#print axioms archRelative_zero_of_complex
#print axioms pointedDegree_dvd_global
#print axioms exists_cutout_for_finite_base_set

end CasselsBrauerGlobalAuxiliaryScratch
