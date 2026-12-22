import CasselsCyclicClassNormCharacterScratch

set_option autoImplicit false
noncomputable section

namespace CasselsLocalMatchedNormKernelScratch

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Arith.CFT TruthMines.Core.NumberTheory.Transcendence
open CasselsCyclicClassNormCharacterScratch

variable {K : IntermediateField ℚ ℂ} [NumberField K]

private theorem component_range_eq (χ : GalChar K) {p : ℕ} [Fact p.Prime]
    (ι : qbar →+* Qpbar p) :
    (χ.hecke.component (Place.fin (finPlace K ι))).toUnits.range =
      (decompAt K ι).map χ.toUnits := by
  let : Full := TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  let v := Place.fin (finPlace K ι)
  let ψ := χ.hecke.component v
  have he := (χ.match_hecke.localInfo ι).decomposition
  ext x
  change (∃ a : v.Completionˣ, ψ.toUnits a = x) ↔
    ∃ g : GK K, g ∈ decompAt K ι ∧ χ.toUnits g = x
  constructor
  · rintro ⟨a,rfl⟩
    have ha : ψ a ∈ Set.range (fun g : localGal K ι => χ (resK K ι g)) :=
      he.symm.subset ⟨a,rfl⟩
    obtain ⟨g,hg⟩ := ha
    exact ⟨resK K ι g,⟨g,rfl⟩,Units.ext hg⟩
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨s,rfl⟩ := hg
    have hs : χ (resK K ι s) ∈ Set.range ψ := he.subset ⟨s,rfl⟩
    obtain ⟨a,ha⟩ := hs
    exact ⟨a,Units.ext ha⟩

/-- At every actual finite completion, the locally matched analytic
character has exactly the completion norm kernel of its cut-out field.
No unramified hypothesis is needed. -/
theorem matched_component_kernel_eq_norm (χ : GalChar K) {p : ℕ} [Fact p.Prime]
    (ι : qbar →+* Qpbar p) :
    let w := finPlace χ.H ι
    let v := finPlace K ι
    let h : (Place.fin w).comap (algebraMap K χ.H) = Place.fin v :=
      FinPlace.over (comap_finPlace ι χ.le_H)
    (χ.hecke.component (Place.fin v)).toUnits.ker = (Place.normMap h).range := by
  let v := finPlace K ι
  let w := finPlace χ.H ι
  let h : (Place.fin w).comap (algebraMap K χ.H) = Place.fin v :=
    FinPlace.over (comap_finPlace ι χ.le_H)
  let ψ := χ.hecke.component (Place.fin v)
  let N := (Place.normMap h).range
  have hle : N ≤ ψ.toUnits.ker := by
    rintro _ ⟨x,rfl⟩
    rw [Char.ker_toUnits,Char.mem_ker]
    exact local_matched_character_of_norm χ h x
  have hi : ψ.toUnits.ker.index = (Place.fin w).relDeg (algebraMap K χ.H) := by
    rw [Subgroup.index_ker,component_range_eq,← Subgroup.relIndex_ker,
      Char.ker_toUnits,← χ.GKrel_H]
    exact relIndex_GKrel_decompAt χ.le_H ι
  have hN : N.index = (Place.fin w).relDeg (algebraMap K χ.H) :=
    index_fin_norm h
  have hPos : 0 < N.index := by
    rw [hN,← Place.card_stabilizer]
    exact Nat.card_pos
  have hI := Subgroup.relIndex_mul_index hle
  rw [hi,← hN] at hI
  have hOne : N.relIndex ψ.toUnits.ker = 1 :=
    Nat.eq_of_mul_eq_mul_right hPos (hI.trans (one_mul _).symm)
  exact le_antisymm (Subgroup.relIndex_eq_one.mp hOne) hle

#print axioms matched_component_kernel_eq_norm

end CasselsLocalMatchedNormKernelScratch
