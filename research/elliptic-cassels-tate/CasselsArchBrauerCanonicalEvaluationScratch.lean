import CasselsArchRelativeBrauerInvariantScratch

set_option autoImplicit false
noncomputable section

namespace CasselsArchBrauerCanonicalEvaluationScratch

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Place.Infinity
open CasselsArchRelativeBrauerInvariantScratch CasselsRelativeLocalCharacterScratch
open CasselsRationalCircleTorsionScratch
open CategoryTheory groupCohomology MulAction
open scoped Classical

private theorem signToHalf_injective : Function.Injective signToHalf := by
  have hHalf : rationalClass (1/2 : ℚ) ≠ 0 := by
    intro h
    have h1 : finiteInvariantIntoRationalModIntegers 2 (1 : ZMod 2) = 0 := by
      rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by norm_num,
        finiteInvariantIntoRationalModIntegers_intCast]
      exact h
    exact one_ne_zero ((finiteInvariantIntoRationalModIntegers_injective 2)
      (h1.trans (map_zero _).symm))
  have hn : signToHalf (-1 : ℤˣ) ≠ 1 := by
    intro h
    change (if (-1 : ℤˣ) = 1 then 1 else Multiplicative.ofAdd (rationalClass (1/2 : ℚ))) = 1 at h
    rw [if_neg (by decide)] at h
    exact hHalf (congrArg Multiplicative.toAdd h)
  intro a b h
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
  · rfl
  · exact (hn (h.symm.trans (map_one _))).elim
  · exact (hn (h.trans (map_one _))).elim
  · rfl

private theorem unique_generator_of_card_le_two {G : Type} [Group G] [Finite G]
    (hcard : Nat.card G ≤ 2) {g k : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hk : ∀ x, x ∈ Subgroup.zpowers k) : g = k := by
  by_cases hg1 : g = 1
  · subst g
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (hg k)
    simpa only [one_zpow] using hi
  by_cases hk1 : k = 1
  · subst k
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (hk g)
    simpa only [one_zpow] using hi.symm
  by_contra he
  letI : Fintype G := Fintype.ofFinite G
  have hc : (insert g ({1,k} : Finset G)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hg1,he]),Finset.card_pair (fun heq => hk1 heq.symm)]
  have hl := Finset.card_le_univ (insert g ({1,k} : Finset G))
  rw [hc,← Nat.card_eq_fintype_card] at hl
  omega

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable {v : NumberField.InfinitePlace K} {w : NumberField.InfinitePlace L}
variable (h : (Place.inf w).comap (algebraMap K L) = Place.inf v)
local notation "F" => Place.Completion (Place.inf v)
local notation "E" => Place.Completion (Place.inf w)

private theorem archCyclicGenerator_exists :
    letI := Place.mapAlgebra (algebraMap K L) h
    ∃ g : Gal(E/F), ∀ s, s ∈ Subgroup.zpowers g := by
  let := Place.mapAlgebra (algebraMap K L) h
  let := archCompletion_isCyclic h
  exact IsCyclic.exists_generator (α := Gal(E/F))

private def archGen :
    letI := Place.mapAlgebra (algebraMap K L) h
    Gal(E/F) :=
  (archCyclicGenerator_exists h).choose

private theorem archGen_spec :
    letI := Place.mapAlgebra (algebraMap K L) h
    ∀ s, s ∈ Subgroup.zpowers (archGen h) :=
  (archCyclicGenerator_exists h).choose_spec

/-- The intrinsic normalized invariant on finite archimedean relative
H², positive scalar norms giving zero and the nontrivial real sign
giving the class of one half. -/
def archRelativeInvariant :
    letI := Place.mapAlgebra (algebraMap K L) h
    Multiplicative (relativeH2 F E) →* Multiplicative rationalModIntegers :=
  letI := Place.mapAlgebra (algebraMap K L) h
  let := Place.mapAlgebra_finite (algebraMap K L) h
  let := Place.mapAlgebra_isGalois h
  let := archCompletion_isCyclic h
  (exists_unique_arch_relative_evaluation h (archGen h) (archGen_spec h)).exists.choose

theorem archRelativeInvariant_on_scalar (a : Fˣ) :
    letI := Place.mapAlgebra (algebraMap K L) h
    letI := Place.mapAlgebra_finite (algebraMap K L) h
    letI := Place.mapAlgebra_isGalois h
    letI := archCompletion_isCyclic h
    ∀ (g : Gal(E/F)) (hg : ∀ s, s ∈ Subgroup.zpowers g),
      archRelativeInvariant h (relativeClassMul F E g hg a) = archValueOnScalar v w a := by
  let := Place.mapAlgebra (algebraMap K L) h
  let := Place.mapAlgebra_finite (algebraMap K L) h
  let := Place.mapAlgebra_isGalois h
  let := archCompletion_isCyclic h
  change ∀ (g : Gal(E/F)) (hg : ∀ s, s ∈ Subgroup.zpowers g), _
  intro g hg
  have hc : Nat.card Gal(E/F) ≤ 2 := by
    rw [← Nat.card_congr (Place.stabilizerEquiv h).toEquiv, Place.card_stabilizer, relDeg_inf h]
    split <;> decide
  have he : g = archGen h := unique_generator_of_card_le_two hc hg (archGen_spec h)
  subst g
  exact (exists_unique_arch_relative_evaluation h (archGen h) (archGen_spec h)).exists.choose_spec a

theorem archRelativeInvariant_injective :
    Function.Injective (archRelativeInvariant h) := by
  let := Place.mapAlgebra (algebraMap K L) h
  let := Place.mapAlgebra_finite (algebraMap K L) h
  let := Place.mapAlgebra_isGalois h
  let := archCompletion_isCyclic h
  apply (injective_iff_map_eq_one _).2
  intro z hz
  obtain ⟨a,rfl⟩ := relativeClassMul_surjective F E (archGen h) (archGen_spec h) z
  rw [archRelativeInvariant_on_scalar] at hz
  have hn : a ∈ (Place.normMap h).range := (mem_range_normMap h a).2 (by
    intro hw
    apply signToHalf_injective
    rw [map_one]
    simpa only [archValueOnScalar, if_pos hw, MonoidHom.comp_apply] using hz)
  have hn' : a ∈ (Units.map (Algebra.norm F (S := E))).range := hn
  change a ∈ (relativeClassMul F E (archGen h) (archGen_spec h)).ker
  rwa [relativeClassMul_ker]

#print axioms archRelativeInvariant_on_scalar
#print axioms archRelativeInvariant_injective

end CasselsArchBrauerCanonicalEvaluationScratch
