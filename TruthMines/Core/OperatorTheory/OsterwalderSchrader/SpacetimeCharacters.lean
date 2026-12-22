module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeModel
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Fourier–Hausdorff polynomials on the transfer interval and spatial torus

Signed integer spatial exponents provide the adjoints needed by Stone–Weierstrass.
The zeroth time power, including every spatial character at that time, is retained.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

open MeasureTheory
open scoped Pointwise BigOperators

theorem character_apply (a : Fin 3 → ℤ) (p : SpectralBox) :
    character a p = ((∏ i, (p.2 i)^(a i) : Circle) : ℂ) := rfl

@[simp] theorem character_zero : character 0 = 1 := by
  ext p
  simp [character_apply]

theorem character_add (a b : Fin 3 → ℤ) : character (a+b) = character a * character b := by
  ext p
  simp only [character_apply, ContinuousMap.mul_apply, Pi.add_apply, zpow_add,
    Finset.prod_mul_distrib, Circle.coe_mul]

theorem star_character (a : Fin 3 → ℤ) : star (character a) = character (-a) := by
  ext p
  change star ((∏ i, (p.2 i)^(a i) : Circle) : ℂ) =
    ((∏ i, (p.2 i)^((-a) i) : Circle) : ℂ)
  calc
    _ = (((∏ i, (p.2 i)^(a i) : Circle)⁻¹ : Circle) : ℂ) := (Circle.coe_inv_eq_conj _).symm
    _ = _ := by simp [Finset.prod_inv_distrib]

theorem character_basis (i : Fin 3) (p : SpectralBox) :
    character (Pi.single i (1 : ℤ)) p = (p.2 i : ℂ) := by
  rw [character_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem star_lambda : star lambda = lambda := by
  ext p
  exact Complex.conj_ofReal _

@[simp] theorem kernel_zero : kernel 0 0 = 1 := by simp [kernel]

theorem kernel_mul (n m : ℕ) (a b : Fin 3 → ℤ) :
    kernel n a * kernel m b = kernel (n+m) (a+b) := by
  simp only [kernel, pow_add, character_add]
  ring

theorem star_kernel (n : ℕ) (a : Fin 3 → ℤ) : star (kernel n a) = kernel n (-a) := by
  simp [kernel, star_lambda, star_character, mul_comm]

abbrev Index := ℕ × (Fin 3 → ℤ)

def atom (i : Index) : C(SpectralBox, ℂ) := kernel i.1 i.2

private def monomials : Submonoid C(SpectralBox, ℂ) where
  carrier := Set.range atom
  one_mem' := ⟨(0,0), kernel_zero⟩
  mul_mem' := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨(i.1+j.1,i.2+j.2), (kernel_mul i.1 j.1 i.2 j.2).symm⟩

private theorem star_monomials : star (monomials : Set C(SpectralBox, ℂ)) = monomials := by
  ext f
  change star f ∈ Set.range atom ↔ f ∈ Set.range atom
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨(i.1,-i.2), (star_kernel i.1 i.2).symm.trans
      ((congrArg star hi).trans (star_star f))⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(i.1,-i.2), (star_kernel i.1 i.2).symm⟩

private theorem monomials_separate :
    (StarAlgebra.adjoin ℂ (monomials : Set C(SpectralBox, ℂ))).SeparatesPoints := by
  intro x y hxy
  by_cases h : x.1 = y.1
  · have h₂ : x.2 ≠ y.2 := fun e => hxy (Prod.ext h e)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h₂
    let f := kernel 0 (Pi.single i (1:ℤ))
    have hf : f ∈ monomials := ⟨(0,Pi.single i 1), rfl⟩
    refine ⟨f, ⟨f, StarAlgebra.subset_adjoin ℂ _ hf, rfl⟩, ?_⟩
    intro e
    apply hi
    apply Circle.ext
    simpa [f, kernel, character_basis] using e
  · let f := kernel 1 0
    have hf : f ∈ monomials := ⟨(1,0), rfl⟩
    refine ⟨f, ⟨f, StarAlgebra.subset_adjoin ℂ _ hf, rfl⟩, ?_⟩
    intro e
    apply h
    apply Subtype.ext
    exact Complex.ofReal_injective (by simpa [f, kernel, lambda] using e)

/-- Finite linear combinations of all joint Fourier–Hausdorff monomials approximate
every continuous complex function of transfer and momentum uniformly. -/
theorem continuous_atoms_dense : DenseRange (Finsupp.linearCombination ℂ atom) := by
  let A := StarAlgebra.adjoin ℂ (monomials : Set C(SpectralBox, ℂ))
  have hA : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A monomials_separate
  have hspan : A.toSubalgebra.toSubmodule = Submodule.span ℂ (Set.range atom) := by
    rw [show A = StarAlgebra.adjoin ℂ (monomials : Set C(SpectralBox, ℂ)) from rfl,
      StarAlgebra.adjoin_eq_span, star_monomials, Set.union_self, Submonoid.closure_eq]
    rfl
  rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination, ← hspan]
  change Dense (A : Set C(SpectralBox, ℂ))
  rw [dense_iff_closure_eq]
  exact congrArg (fun B : StarSubalgebra ℂ C(SpectralBox, ℂ) => (B : Set C(SpectralBox, ℂ))) hA

theorem lp_atoms_dense (ν : Measure SpectralBox) [IsFiniteMeasure ν] :
    DenseRange (Finsupp.linearCombination ℂ
      fun i : Index => ContinuousMap.toLp 2 ν ℂ (atom i)) := by
  let L : C(SpectralBox, ℂ) →L[ℂ] Lp ℂ 2 ν := ContinuousMap.toLp 2 ν ℂ
  have hd := ContinuousMap.toLp_denseRange ℂ ν ℂ (by norm_num : (2 : ENNReal) ≠ ⊤)
  have he := hd.comp continuous_atoms_dense L.continuous
  change DenseRange (Finsupp.linearCombination ℂ (L.toLinearMap ∘ atom))
  rw [Finsupp.linearCombination_linear_comp]
  exact he

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
