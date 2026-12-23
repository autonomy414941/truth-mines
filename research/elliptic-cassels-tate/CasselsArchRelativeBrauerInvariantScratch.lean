import CasselsRelativeLocalCharacterScratch
import CasselsRationalCircleTorsionScratch
import TruthMines.Core.NumberTheory.Arith.Place.BaseField

set_option autoImplicit false
noncomputable section

namespace CasselsArchRelativeBrauerInvariantScratch

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Place
open TruthMines.Core.NumberTheory.Arith.Place.Infinity
open CasselsRelativeLocalCharacterScratch CasselsRationalCircleTorsionScratch
open CategoryTheory groupCohomology MulAction
open scoped Classical

private abbrev half : Multiplicative rationalModIntegers :=
  Multiplicative.ofAdd (rationalClass (1/2 : ℚ))

private theorem half_mul_half : half * half = 1 := by
  change rationalClass (1/2 : ℚ) + rationalClass (1/2 : ℚ) = 0
  rw [← map_add,show (1/2+1/2 : ℚ) = 1 by norm_num]
  exact (QuotientAddGroup.eq_zero_iff _).2 ⟨1,by simp⟩

/-- The real sign records the half-integer class, not an unoriented
choice of order-two generator. -/
def signToHalf : ℤˣ →* Multiplicative rationalModIntegers where
  toFun s := if s = 1 then 1 else half
  map_one' := if_pos rfl
  map_mul' x y := by
    rcases Int.units_eq_one_or x with rfl | rfl <;>
      rcases Int.units_eq_one_or y with rfl | rfl <;> simp [half_mul_half]

private theorem isCyclic_of_small_card {G : Type} [Group G] [Finite G]
    (h : Nat.card G ≤ 2) : IsCyclic G := by
  letI : Fintype G := Fintype.ofFinite G
  have h' : Fintype.card G ≤ 2 := by rwa [Nat.card_eq_fintype_card] at h
  by_cases he : ∃ g : G, g ≠ 1
  · obtain ⟨g,hg⟩ := he
    refine ⟨g,fun x => ?_⟩
    by_cases h₁ : x = 1
    · exact h₁ ▸ (Subgroup.zpowers g).one_mem
    by_cases h₂ : x = g
    · exact h₂ ▸ Subgroup.mem_zpowers g
    have hx : x ∉ ({1,g} : Finset G) := by simp [h₁,h₂]
    have h₀ : (insert x ({1,g} : Finset G)).card = 3 := by
      rw [Finset.card_insert_of_notMem hx,Finset.card_pair hg.symm]
    have hlim := Finset.card_le_univ (insert x ({1,g} : Finset G))
    rw [h₀] at hlim
    omega
  · refine ⟨1,fun x => ?_⟩
    have hx : x = 1 := by by_contra e; exact he ⟨x,e⟩
    exact hx ▸ (Subgroup.zpowers (1:G)).one_mem

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable {v : NumberField.InfinitePlace K} {w : NumberField.InfinitePlace L}
variable (h : (Place.inf w).comap (algebraMap K L) = Place.inf v)
local notation "F" => Place.Completion (Place.inf v)
local notation "E" => Place.Completion (Place.inf w)

theorem archCompletion_isCyclic :
    letI := Place.mapAlgebra (algebraMap K L) h
    IsCyclic Gal(E/F) := by
  letI := Place.mapAlgebra (algebraMap K L) h
  letI := Place.mapAlgebra_finite (algebraMap K L) h
  letI := Place.mapAlgebra_isGalois h
  apply isCyclic_of_small_card
  rw [← Nat.card_congr (Place.stabilizerEquiv h).toEquiv,Place.card_stabilizer,relDeg_inf h]
  split <;> decide

def archValueOnScalar (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace L) :
    (Place.inf v).Completionˣ →* Multiplicative rationalModIntegers :=
  if w.IsComplex then signToHalf.comp (sign v) else 1

private theorem archValueOnNorm (x : Eˣ) :
    archValueOnScalar v w (normMap h x) = 1 := by
  by_cases hw : w.IsComplex
  · simp [archValueOnScalar,hw,sign_normMap h,sign_complex hw,signToHalf]
  · simp [archValueOnScalar,hw]

/-- At a genuine archimedean completion the normalized evaluation
takes cyclic scalar classes to the actual sign, with the positive
half-integer convention and zero on all norm values. -/
theorem exists_unique_arch_relative_evaluation :
    letI := Place.mapAlgebra (algebraMap K L) h
    letI := Place.mapAlgebra_finite (algebraMap K L) h
    letI := Place.mapAlgebra_isGalois h
    letI := archCompletion_isCyclic h
    ∀ (g : Gal(E/F)) (hg : ∀ s, s ∈ Subgroup.zpowers g),
      ∃! f : Multiplicative (relativeH2 F E) →* Multiplicative rationalModIntegers,
        ∀ x, f (relativeClassMul F E g hg x) = archValueOnScalar v w x := by
  letI := Place.mapAlgebra (algebraMap K L) h
  letI := Place.mapAlgebra_finite (algebraMap K L) h
  letI := Place.mapAlgebra_isGalois h
  letI := archCompletion_isCyclic h
  intro g hg
  apply exists_unique_relative_evaluation F E g hg (archValueOnScalar v w)
  rintro _ ⟨x,rfl⟩
  exact archValueOnNorm h x

#print axioms archCompletion_isCyclic
#print axioms exists_unique_arch_relative_evaluation

end CasselsArchRelativeBrauerInvariantScratch
