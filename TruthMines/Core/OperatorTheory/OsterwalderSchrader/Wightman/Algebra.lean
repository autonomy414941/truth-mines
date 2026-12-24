module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerScaleLimit
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Completion

/-!
# Scalar Wightman distribution algebra

The actual all-coordinate Schwartz tests of the Schwinger construction are
used on real Minkowski spacetime, with reversal/conjugation but no Euclidean
time reflection. Finite linear combinations may retain redundant test
symbols; quotienting the positive form identifies their distributional
linear relations.
-/

@[expose] public section

set_option autoImplicit false

open scoped SchwartzMap Topology

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open Schwinger

/-- The full neutral scalar tempered distributions on Minkowski coordinates. -/
abbrev DistributionFamily := (n : ℕ) → 𝓢'(Fin n → Euclidean4, ℂ)

structure Word where
  degree : ℕ
  test : Test degree

abbrev Polynomial := Word →₀ ℂ

noncomputable def Word.tensor (x y : Word) : Word :=
  ⟨x.degree + y.degree, combineTests x.test y.test⟩

noncomputable def Word.adjoint (x : Word) : Word :=
  ⟨x.degree, reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) x.test⟩

noncomputable def vacuumWord : Word := ⟨0, vacuumTest⟩

@[simp] theorem Word.adjoint_test_apply (x : Word) (a : Fin x.degree → Euclidean4) :
    x.adjoint.test a = star (x.test (fun i => a (Fin.rev i))) := by
  change reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) x.test a = _
  rw [reflectedAdjoint_apply]
  rfl

@[simp] theorem Word.tensor_test_apply (x y : Word)
    (a : Fin (x.degree + y.degree) → Euclidean4) :
    (x.tensor y).test a =
      x.test (fun i => a (Fin.castAdd y.degree i)) *
        y.test (fun j => a (Fin.natAdd x.degree j)) :=
  combineTests_apply _ _ _

private theorem word_eq_of_test {m n : ℕ} {f : Test m} {g : Test n}
    (h : m = n) (hf : ∀ a : Fin n → Euclidean4, f (fun i => a (Fin.cast h i)) = g a) :
    Word.mk m f = Word.mk n g := by
  subst n
  congr 1
  ext a
  exact hf a

@[simp] theorem Word.adjoint_adjoint (x : Word) : x.adjoint.adjoint = x := by
  rcases x with ⟨n,f⟩
  apply word_eq_of_test rfl
  intro a
  change Fin n → Euclidean4 at a
  change (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4)
    (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f)) a = f a
  rw [reflectedAdjoint_apply, reflectedAdjoint_apply]
  simp

theorem Word.tensor_assoc (x y z : Word) :
    (x.tensor y).tensor z = x.tensor (y.tensor z) := by
  rcases x with ⟨m,f⟩
  rcases y with ⟨n,g⟩
  rcases z with ⟨k,h⟩
  apply word_eq_of_test (Nat.add_assoc m n k)
  intro a
  simp only [Word.tensor, combineTests_apply]
  have e₁ (i : Fin m) :
      Fin.cast (Nat.add_assoc m n k) (Fin.castAdd k (Fin.castAdd n i)) =
        Fin.castAdd (n+k) i := by ext; rfl
  have e₂ (i : Fin n) :
      Fin.cast (Nat.add_assoc m n k) (Fin.castAdd k (Fin.natAdd m i)) =
        Fin.natAdd m (Fin.castAdd k i) := by ext; rfl
  have e₃ (i : Fin k) :
      Fin.cast (Nat.add_assoc m n k) (Fin.natAdd (m+n) i) =
        Fin.natAdd m (Fin.natAdd n i) := by ext; simp [Nat.add_assoc]
  simp_rw [e₁, e₂, e₃]
  exact mul_assoc _ _ _

@[simp] theorem Word.adjoint_tensor (x y : Word) :
    (x.tensor y).adjoint = y.adjoint.tensor x.adjoint := by
  rcases x with ⟨m,f⟩
  rcases y with ⟨n,g⟩
  apply word_eq_of_test (Nat.add_comm m n)
  intro a
  simp only [Word.adjoint, Word.tensor, reflectedAdjoint_apply, combineTests_apply]
  have e₁ (i : Fin m) :
      Fin.cast (Nat.add_comm m n) (Fin.rev (Fin.castAdd n i)) =
        Fin.natAdd n (Fin.rev i) := by
    ext
    simp [Fin.rev]
    omega
  have e₂ (i : Fin n) :
      Fin.cast (Nat.add_comm m n) (Fin.rev (Fin.natAdd m i)) =
        Fin.castAdd m (Fin.rev i) := by
    ext
    simp [Fin.rev]
    omega
  simp_rw [e₁, e₂]
  rw [star_mul]

@[simp] theorem Word.tensor_vacuum (x : Word) : x.tensor vacuumWord = x := by
  rcases x with ⟨m,f⟩
  apply word_eq_of_test (Nat.add_zero m)
  intro a
  simp only [vacuumWord, combineTests_apply]
  have e (i : Fin m) : Fin.cast (Nat.add_zero m) (Fin.castAdd 0 i) = i := by ext; rfl
  simp_rw [e]
  change f a * 1 = f a
  simp

@[simp] theorem Word.vacuum_tensor (x : Word) : vacuumWord.tensor x = x := by
  rcases x with ⟨m,f⟩
  apply word_eq_of_test (Nat.zero_add m)
  intro a
  simp only [vacuumWord, combineTests_apply]
  have e (i : Fin m) : Fin.cast (Nat.zero_add m) (Fin.natAdd 0 i) = i := by ext; simp
  simp_rw [e]
  change 1 * f a = f a
  simp

@[simp] theorem Word.adjoint_vacuum : vacuumWord.adjoint = vacuumWord := by
  apply word_eq_of_test rfl
  intro a
  change Fin 0 → Euclidean4 at a
  change reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) vacuumTest a = vacuumTest a
  rw [reflectedAdjoint_apply]
  change star (1 : ℂ) = 1
  simp

noncomputable def evaluate (W : DistributionFamily) (x : Word) : ℂ :=
  W x.degree x.test

noncomputable def realize {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : Word → V) : Polynomial →ₗ[ℂ] V :=
  Finsupp.linearCombination ℂ v

@[simp] theorem realize_single {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : Word → V) (x : Word) (a : ℂ) :
    realize v (Finsupp.single x a) = a • v x :=
  Finsupp.linearCombination_single ℂ a x

noncomputable def kernel (W : DistributionFamily) (x y : Word) : ℂ :=
  evaluate W (x.adjoint.tensor y)

noncomputable def pair (W : DistributionFamily) (p q : Polynomial) : ℂ :=
  star (realize (fun x => star (realize (kernel W x) q)) p)

@[simp] theorem pair_single (W : DistributionFamily) (x y : Word) (a b : ℂ) :
    pair W (Finsupp.single x a) (Finsupp.single y b) = star a * b * kernel W x y := by
  simp [pair, smul_eq_mul, star_mul, mul_assoc]
  ring

/-- The standard normalization, Hermiticity, and Wightman positivity on
arbitrary finite families of full Schwartz tests. -/
structure PositiveData (W : DistributionFamily) : Prop where
  normalized : evaluate W vacuumWord = 1
  hermitian : ∀ p q : Polynomial, star (pair W q p) = pair W p q
  nonnegative : ∀ p : Polynomial, 0 ≤ (pair W p p).re

@[instance_reducible] noncomputable def form {W : DistributionFamily}
    (d : PositiveData W) : PreInnerProductSpace.Core ℂ Polynomial where
  inner := pair W
  conj_inner_symm := d.hermitian
  re_inner_nonneg := d.nonnegative
  add_left := by
    intro p q r
    simp [pair, map_add]
  smul_left := by
    intro p q a
    simp [pair, map_smul, smul_eq_mul, star_mul]
    ring

abbrev Hilbert {W : DistributionFamily} (d : PositiveData W) :=
  FormDomain.PhysicalHilbert (form d)

noncomputable def quantize {W : DistributionFamily} (d : PositiveData W) :
    Polynomial →ₗ[ℂ] Hilbert d :=
  FormDomain.quantize (form d)

@[simp] theorem inner_quantize {W : DistributionFamily} (d : PositiveData W)
    (p q : Polynomial) :
    inner ℂ (quantize d p) (quantize d q) = pair W p q :=
  FormDomain.inner_quantize (form d) p q

theorem denseRange_quantize {W : DistributionFamily} (d : PositiveData W) :
    DenseRange (quantize d) := FormDomain.denseRange_quantize (form d)

noncomputable def basis (x : Word) : Polynomial := Finsupp.single x 1

noncomputable def leftMultiply (x : Word) : Polynomial →ₗ[ℂ] Polynomial :=
  realize (fun y => basis (x.tensor y))

@[simp] theorem leftMultiply_basis (x y : Word) :
    leftMultiply x (basis y) = basis (x.tensor y) := by
  simp [leftMultiply, basis]

theorem kernel_left_adjoint (W : DistributionFamily) (x y z : Word) :
    kernel W (x.tensor y) z = kernel W y (x.adjoint.tensor z) := by
  simp only [kernel, Word.adjoint_tensor, Word.tensor_assoc]

theorem realize_add_fun (f g : Word → ℂ) (p : Polynomial) :
    realize (fun x => f x + g x) p = realize f p + realize g p := by
  classical
  simp [realize, Finsupp.linearCombination_apply, Finsupp.sum, mul_add,
    Finset.sum_add_distrib]

@[simp] theorem realize_zero_fun (p : Polynomial) : realize (fun _ => (0 : ℂ)) p = 0 := by
  classical
  simp [realize, Finsupp.linearCombination_apply, Finsupp.sum]

@[simp] theorem pair_zero_left (W : DistributionFamily) (q : Polynomial) :
    pair W 0 q = 0 := by simp [pair]

@[simp] theorem pair_zero_right (W : DistributionFamily) (p : Polynomial) :
    pair W p 0 = 0 := by simp [pair]

theorem pair_add_left (W : DistributionFamily) (p r q : Polynomial) :
    pair W (p+r) q = pair W p q + pair W r q := by simp [pair]

theorem pair_add_right (W : DistributionFamily) (p q r : Polynomial) :
    pair W p (q+r) = pair W p q + pair W p r := by
  simp only [pair, map_add, star_add, realize_add_fun]

@[simp] theorem leftMultiply_single (x y : Word) (a : ℂ) :
    leftMultiply x (Finsupp.single y a) = Finsupp.single (x.tensor y) a := by
  simp [leftMultiply, basis]

theorem pair_left_adjoint (W : DistributionFamily) (x : Word) (p q : Polynomial) :
    pair W (leftMultiply x p) q = pair W p (leftMultiply x.adjoint q) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p r hp hr =>
      rw [map_add, pair_add_left, pair_add_left, hp, hr]
  | single y a =>
      induction q using Finsupp.induction_linear with
      | zero => simp
      | add q r hq hr =>
          rw [map_add, pair_add_right, pair_add_right, hq, hr]
      | single z b =>
          simp [kernel_left_adjoint]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
