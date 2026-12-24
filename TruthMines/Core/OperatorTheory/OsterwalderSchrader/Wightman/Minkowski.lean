module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Domain
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.LinearAlgebra.Determinant

/-!
# Minkowski symmetries and Wightman distribution axioms

The coordinate norm used for Schwartz topology remains Euclidean; causal
and spectral assertions use the actual four-dimensional Minkowski form.
The translation spectrum is stated in the distributional partial-momentum
form, not merely as positivity of the time Hamiltonian.
-/

@[expose] public section

set_option autoImplicit false

open scoped SchwartzMap FourierTransform Topology BigOperators
open Filter Set MeasureTheory

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open Schwinger

/-- Mostly-minus Minkowski square (not the Euclidean Schwartz norm). -/
def minkowskiSq (x : Euclidean4) : ℝ :=
  x 0 ^ 2 - (∑ i ∈ Finset.univ.erase (0 : Fin 4), x i ^ 2)

def forwardCone : Set Euclidean4 :=
  {x | 0 ≤ x 0 ∧ 0 ≤ minkowskiSq x}

def spacelike (x y : Euclidean4) : Prop := minkowskiSq (x-y) < 0

/-- Actual proper orthochronous Lorentz transformation, acting on the
real Minkowski coordinates. Preserving the forward cone is the
orthochronous requirement. -/
structure Lorentz where
  linear : Euclidean4 ≃L[ℝ] Euclidean4
  metric : ∀ x : Euclidean4, minkowskiSq (linear x) = minkowskiSq x
  proper : LinearMap.det linear.toLinearMap = 1
  future : ∀ x : Euclidean4, linear x ∈ forwardCone ↔ x ∈ forwardCone

def Lorentz.identity : Lorentz where
  linear := ContinuousLinearEquiv.refl ℝ Euclidean4
  metric _ := rfl
  proper := LinearMap.det_id
  future _ := Iff.rfl

def Lorentz.comp (a b : Lorentz) : Lorentz where
  linear := b.linear.trans a.linear
  metric x := (a.metric _).trans (b.metric x)
  proper := by
    change LinearMap.det (a.linear.toLinearMap.comp b.linear.toLinearMap) = 1
    rw [LinearMap.det_comp, a.proper, b.proper, mul_one]
  future x := (a.future _).trans (b.future x)

def Lorentz.inverse (a : Lorentz) : Lorentz where
  linear := a.linear.symm
  metric x := by simpa using (a.metric (a.linear.symm x)).symm
  proper := by
    have h : a.linear.toLinearMap.comp a.linear.symm.toLinearMap = LinearMap.id := by
      ext x
      simp
    have hh := congrArg LinearMap.det h
    rw [LinearMap.det_comp, a.proper, one_mul, LinearMap.det_id] at hh
    exact hh
  future x := by simpa using (a.future (a.linear.symm x)).symm

/-- A Poincare transformation with its actual translation and Lorentz part. -/
structure Poincare where
  lorentz : Lorentz
  translation : Euclidean4

def Poincare.apply (g : Poincare) (x : Euclidean4) : Euclidean4 :=
  g.lorentz.linear x + g.translation

def Poincare.identity : Poincare := ⟨Lorentz.identity, 0⟩

def Poincare.comp (g h : Poincare) : Poincare :=
  ⟨g.lorentz.comp h.lorentz, g.lorentz.linear h.translation + g.translation⟩

def Poincare.inverse (g : Poincare) : Poincare :=
  ⟨g.lorentz.inverse, -(g.lorentz.linear.symm g.translation)⟩

def Poincare.translate (a : Euclidean4) : Poincare := ⟨Lorentz.identity, a⟩

@[simp] theorem Poincare.identity_apply (x : Euclidean4) :
    Poincare.identity.apply x = x := by simp [Poincare.apply, Poincare.identity, Lorentz.identity]

@[simp] theorem Poincare.comp_apply (g h : Poincare) (x : Euclidean4) :
    (g.comp h).apply x = g.apply (h.apply x) := by
  simp [Poincare.comp, Poincare.apply, Lorentz.comp, add_assoc]

theorem Poincare.inverse_apply (g : Poincare) (x : Euclidean4) :
    g.inverse.apply x = g.lorentz.linear.symm (x-g.translation) := by
  simp [Poincare.inverse, Poincare.apply, Lorentz.inverse, sub_eq_add_neg]

@[simp] theorem Poincare.apply_inverse_apply (g : Poincare) (x : Euclidean4) :
    g.apply (g.inverse.apply x) = x := by
  rw [Poincare.inverse_apply]
  simp [Poincare.apply]

@[simp] theorem Poincare.inverse_apply_apply (g : Poincare) (x : Euclidean4) :
    g.inverse.apply (g.apply x) = x := by
  rw [Poincare.inverse_apply]
  simp [Poincare.apply]

/-- Actual inverse-coordinate pullback on every spacetime slot. -/
noncomputable def actTest (g : Poincare) (n : ℕ) : Test n →L[ℂ] Test n :=
  (SchwartzMap.compSubConstCLM ℂ (fun _ : Fin n => g.translation)).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.piCongrRight fun _ : Fin n => g.lorentz.linear.symm))

@[simp] theorem actTest_apply (g : Poincare) (n : ℕ) (f : Test n)
    (x : Fin n → Euclidean4) :
    actTest g n f x = f (fun i => g.inverse.apply (x i)) := by
  simp only [actTest, ContinuousLinearMap.comp_apply, SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Poincare.inverse_apply]
  apply congrArg f
  funext i
  rfl

@[simp] theorem actTest_identity (n : ℕ) (f : Test n) :
    actTest Poincare.identity n f = f := by
  ext x
  simp [actTest_apply, Poincare.inverse_apply, Poincare.identity, Lorentz.identity]

theorem Poincare.injective (g : Poincare) : Function.Injective g.apply :=
  Function.LeftInverse.injective (Poincare.inverse_apply_apply g)

@[simp] theorem Poincare.inverse_inverse_apply (g : Poincare) (x : Euclidean4) :
    g.inverse.inverse.apply x = g.apply x := by
  apply g.inverse.injective
  simp

theorem actTest_comp (g h : Poincare) (n : ℕ) (f : Test n) :
    actTest g n (actTest h n f) = actTest (g.comp h) n f := by
  ext x
  simp only [actTest_apply]
  congr 1
  funext i
  apply (g.comp h).injective
  simp

theorem actTest_inv (g : Poincare) (n : ℕ) (f : Test n) :
    actTest g n (actTest g.inverse n f) = f := by
  ext x
  simp

theorem actTest_inv' (g : Poincare) (n : ℕ) (f : Test n) :
    actTest g.inverse n (actTest g n f) = f := by
  ext x
  simp

noncomputable def Word.act (g : Poincare) (x : Word) : Word :=
  ⟨x.degree, actTest g x.degree x.test⟩

theorem Word.act_tensor (g : Poincare) (x y : Word) :
    (x.tensor y).act g = (x.act g).tensor (y.act g) := by
  rcases x with ⟨m,f⟩
  rcases y with ⟨n,h⟩
  change Word.mk (m+n) (actTest g (m+n) (combineTests f h)) =
    Word.mk (m+n) (combineTests (actTest g m f) (actTest g n h))
  apply congrArg (Word.mk (m+n))
  ext x
  simp [actTest_apply, combineTests_apply]

theorem Word.act_adjoint (g : Poincare) (x : Word) :
    x.adjoint.act g = (x.act g).adjoint := by
  rcases x with ⟨n,f⟩
  let θ := LinearIsometryEquiv.refl ℝ Euclidean4
  change Word.mk n (actTest g n (reflectedAdjoint θ f)) =
    Word.mk n (reflectedAdjoint θ (actTest g n f))
  apply congrArg (Word.mk n)
  ext x
  simp [actTest_apply, reflectedAdjoint_apply, θ]

@[simp] theorem Word.act_vacuum (g : Poincare) : vacuumWord.act g = vacuumWord := by
  change Word.mk 0 (actTest g 0 vacuumTest) = Word.mk 0 vacuumTest
  apply congrArg (Word.mk 0)
  ext x
  rw [actTest_apply]
  rfl

theorem Word.act_comp (g h : Poincare) (x : Word) :
    (x.act h).act g = x.act (g.comp h) := by
  rcases x with ⟨n,f⟩
  change Word.mk n (actTest g n (actTest h n f)) = Word.mk n (actTest (g.comp h) n f)
  exact congrArg (Word.mk n) (actTest_comp g h n f)

@[simp] theorem Word.act_inv (g : Poincare) (x : Word) : (x.act g.inverse).act g = x := by
  rcases x with ⟨n,f⟩
  change Word.mk n (actTest g n (actTest g.inverse n f)) = Word.mk n f
  exact congrArg (Word.mk n) (actTest_inv g n f)

@[simp] theorem Word.act_inv' (g : Poincare) (x : Word) : (x.act g).act g.inverse = x := by
  rcases x with ⟨n,f⟩
  change Word.mk n (actTest g.inverse n (actTest g n f)) = Word.mk n f
  exact congrArg (Word.mk n) (actTest_inv' g n f)

/-- Simultaneous translation of only the last block of a full genuine
Schwartz test, the dual variable to its partial total momentum. -/
noncomputable def suffixTranslation (m n : ℕ) (a : Euclidean4) :
    Test (m+n) →L[ℂ] Test (m+n) :=
  SchwartzMap.compSubConstCLM ℂ
    (Fin.append (0 : Fin m → Euclidean4) (fun _ : Fin n => a))

@[simp] theorem suffixTranslation_apply (m n : ℕ) (a : Euclidean4)
    (f : Test (m+n)) (x : Fin (m+n) → Euclidean4) :
    suffixTranslation m n a f x =
      f (x - Fin.append (0 : Fin m → Euclidean4) (fun _ : Fin n => a)) := rfl

def adjacentFirst (m n : ℕ) : Fin (m+2+n) := ⟨m, by omega⟩
def adjacentSecond (m n : ℕ) : Fin (m+2+n) := ⟨m+1, by omega⟩

/-- Locality in its full distributional support form, at each adjacent pair. -/
def DistributionLocality (W : DistributionFamily) : Prop :=
  ∀ (m n : ℕ) (f : Test (m+2+n)),
    (∀ x ∈ tsupport (f : (Fin (m+2+n) → Euclidean4) → ℂ),
      spacelike (x (adjacentFirst m n)) (x (adjacentSecond m n))) →
    W (m+2+n) f =
      W (m+2+n) (permutationTest _ (Equiv.swap (adjacentFirst m n) (adjacentSecond m n)) f)

/-- Standard spectral condition in the smeared partial-momentum formulation:
the Fourier distribution in the translation of each suffix block is
supported in the closed *Minkowski* forward cone. The four-dimensional
Fourier convention is Mathlib's (the factors of 2π do not change the cone). -/
def DistributionSpectrum (W : DistributionFamily) : Prop :=
  ∀ (m n : ℕ) (f : Test (m+n)) (g : 𝓢(Euclidean4,ℂ)),
    tsupport (g : Euclidean4 → ℂ) ⊆ forwardConeᶜ →
      ∫ a : Euclidean4, W (m+n) (suffixTranslation m n a f) * (𝓕 g) a = 0

/-- The standard spacelike cluster condition, using the actual full
Schwartz factors; it will imply uniqueness of the invariant vacuum. -/
def DistributionCluster (W : DistributionFamily) : Prop :=
  ∀ (m n : ℕ) (f : Test m) (g : Test n) (b : Euclidean4), minkowskiSq b < 0 →
    Tendsto (fun t : ℝ => W (m+n) (combineTests f (actTest (Poincare.translate (t • b)) n g)))
      atTop (𝓝 (W m f * W n g))

structure Axioms (W : DistributionFamily) : Prop extends PositiveData W where
  covariance : ∀ (g : Poincare) (n : ℕ) (f : Test n), W n (actTest g n f) = W n f
  locality : DistributionLocality W
  spectrum : DistributionSpectrum W
  cluster : DistributionCluster W

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
