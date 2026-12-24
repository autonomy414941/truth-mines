module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TestVectors
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The ordinary smeared fields are cyclic

The entire all-test polynomial domain is retained. Density of the
separated test products implies that the usual one-field smears alone
are cyclic. The common domain fields themselves are linear in their
full Schwartz smearing parameters and continuous in matrix elements.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped SchwartzMap Topology InnerProductSpace

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open Schwinger

variable {W : DistributionFamily} (d : PositiveData W)

private theorem quantize_single (x : Word) (a : ℂ) :
    quantize d (Finsupp.single x a) = a • (wordVector d x : Hilbert d) := by
  change quantize d (Finsupp.single x a) = a • quantize d (basis x)
  rw [← map_smul]
  simp [basis]

theorem field_add_test {n : ℕ} (f g : Test n) :
    field d ⟨n,f+g⟩ = field d ⟨n,f⟩ + field d ⟨n,g⟩ := by
  apply LinearMap.ext
  intro v
  obtain ⟨p,rfl⟩ := domainVector_surjective d v
  apply Subtype.ext
  change ((field d ⟨n,f+g⟩ (domainVector d p) : Domain d) : Hilbert d) =
    ((field d ⟨n,f⟩ (domainVector d p) : Domain d) : Hilbert d) +
      ((field d ⟨n,g⟩ (domainVector d p) : Domain d) : Hilbert d)
  simp only [field_domainVector, domainVector_coe]
  have he : (quantize d).comp (leftMultiply ⟨n,f+g⟩) =
      (quantize d).comp (leftMultiply ⟨n,f⟩) + (quantize d).comp (leftMultiply ⟨n,g⟩) := by
    apply Finsupp.lhom_ext
    intro x a
    simp only [LinearMap.comp_apply, LinearMap.add_apply, leftMultiply_single, quantize_single]
    have e : (Word.mk n (f+g)).tensor x =
        Word.mk (n+x.degree) (combineTests f x.test + combineTests g x.test) := by
      apply congrArg (Word.mk (n+x.degree))
      ext y
      simp [Word.tensor, combineTests_apply, add_mul]
    rw [e]
    change a • quantize d (basis ⟨n+x.degree,combineTests f x.test + combineTests g x.test⟩) =
      a • quantize d (basis ((Word.mk n f).tensor x)) +
        a • quantize d (basis ((Word.mk n g).tensor x))
    rw [testVector_add d, smul_add]
    rfl
  exact LinearMap.congr_fun he p

theorem field_smul_test {n : ℕ} (a : ℂ) (f : Test n) :
    field d ⟨n,a • f⟩ = a • field d ⟨n,f⟩ := by
  apply LinearMap.ext
  intro v
  obtain ⟨p,rfl⟩ := domainVector_surjective d v
  apply Subtype.ext
  change ((field d ⟨n,a • f⟩ (domainVector d p) : Domain d) : Hilbert d) =
    a • ((field d ⟨n,f⟩ (domainVector d p) : Domain d) : Hilbert d)
  simp only [field_domainVector, domainVector_coe]
  have he : (quantize d).comp (leftMultiply ⟨n,a • f⟩) =
      a • ((quantize d).comp (leftMultiply ⟨n,f⟩)) := by
    apply Finsupp.lhom_ext
    intro x b
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, leftMultiply_single, quantize_single]
    have e : (Word.mk n (a • f)).tensor x =
        Word.mk (n+x.degree) (a • combineTests f x.test) := by
      apply congrArg (Word.mk (n+x.degree))
      ext y
      simp [Word.tensor, combineTests_apply, smul_eq_mul, mul_assoc]
    rw [e]
    change b • quantize d (basis ⟨n+x.degree,a • combineTests f x.test⟩) =
      a • (b • quantize d (basis ((Word.mk n f).tensor x)))
    rw [testVector_smul d, smul_comm]
    rfl
  exact LinearMap.congr_fun he p

def fieldLinear (n : ℕ) : Test n →ₗ[ℂ] (Domain d →ₗ[ℂ] Domain d) where
  toFun f := field d ⟨n,f⟩
  map_add' := field_add_test d
  map_smul' := field_smul_test d

/-- Strong continuity of the full smearing map on each vector of the
common polynomial domain. This in particular gives the usual
operator-valued tempered-distribution matrix elements. -/
theorem field_test_continuous (n : ℕ) (v : Domain d) :
    Continuous (fun f : Test n => (field d ⟨n,f⟩ v : Hilbert d)) := by
  obtain ⟨p,rfl⟩ := domainVector_surjective d v
  induction p using Finsupp.induction_linear with
  | zero =>
      simpa [field_domainVector, domainVector_coe] using
        (continuous_const : Continuous (fun _ : Test n => (0 : Hilbert d)))
  | add p q hp hq =>
      have h := hp.add hq
      simp only [field_domainVector, domainVector_coe, map_add] at h ⊢
      convert h using 1
  | single y a =>
      have h := (testVector_continuous d (n+y.degree)).comp (continuous_combineTests_left y.test)
      have hs := (continuous_const (y:=a)).smul h
      simp only [Function.comp_def, field_domainVector, domainVector_coe, leftMultiply_single,
        quantize_single, testVectorLinear_apply, Word.tensor] at hs ⊢
      convert hs using 1

def generatedSector : Submodule ℂ (Hilbert d) :=
  Submodule.span ℂ (Set.range fun A : fieldMonoid d => (A.val (vacuum d) : Hilbert d))

/-- The vacuum is cyclic for the ordinary one-field smears, not merely
for abstract full-test labels. -/
theorem vacuum_cyclic : (generatedSector d).topologicalClosure = ⊤ := by
  have hbot : (generatedSector d)ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    have hztest (n : ℕ) (f : Test n) : inner ℂ z (testVector d n f) = 0 := by
      let T := (innerSL ℂ z).comp (testVector d n)
      apply product_tests_determine n T _ f
      intro p
      let A : fieldMonoid d := ⟨field d ⟨n,productTest n p⟩, field_productTest_mem d n p⟩
      have hmem : testVector d n (productTest n p) ∈ generatedSector d :=
        Submodule.subset_span ⟨A, by
          change (field d ⟨n,productTest n p⟩ (vacuum d) : Hilbert d) = _
          rw [field_vacuum]
          rfl⟩
      exact Submodule.inner_left_of_mem_orthogonal hmem hz
    have hall (p : Polynomial) : inner ℂ z (quantize d p) = 0 := by
      induction p using Finsupp.induction_linear with
      | zero => simp
      | add p q hp hq => rw [map_add, inner_add_right, hp, hq, add_zero]
      | single x a =>
          rw [quantize_single, inner_smul_right]
          have h := hztest x.degree x.test
          change inner ℂ z (wordVector d x : Hilbert d) = 0 at h
          simp [h]
    have hzz : inner ℂ z z = 0 :=
      (denseRange_quantize d).induction_on
        (p := fun w => inner ℂ z w = 0) z
        (isClosed_eq (innerSL ℂ z).continuous continuous_const) hall
    exact (Submodule.mem_bot ℂ).mpr ((inner_self_eq_zero (𝕜 := ℂ)).mp hzz)
  rw [← Submodule.orthogonal_orthogonal_eq_closure, hbot, Submodule.bot_orthogonal_eq_top]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
