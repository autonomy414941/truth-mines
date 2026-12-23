module

public import TruthMines.KugaSatakeContractions.Periods

/-!
# Rational coefficients of the period tensor

Extract rational coefficients using linear functionals on the real scalars.
For a rational operator that is a common scalar on both axes, these
coefficients balance its action on the two factors. The scalar need not
be rational.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- A scalar coefficient, with no continuity requirement. -/
abbrev Coeff := ℝ →ₗ[ℚ] ℚ

/-- Apply a rational functional only to the real scalar. -/
def cut (φ : Coeff) : Space V →ₗ[ℚ] V :=
  (TensorProduct.lid ℚ V).toLinearMap.comp (φ.rTensor V)

@[simp] theorem cut_tmul (φ : Coeff) (a : ℝ) (v : V) :
    cut φ (a ⊗ₜ[ℚ] v) = φ a • v := by
  simp [cut]

theorem cut_natural (φ : Coeff) (f : V →ₗ[ℚ] W) (x : Space V) :
    cut φ (f.baseChange ℝ x) = f (cut φ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a v => rw [LinearMap.baseChange_tmul, cut_tmul, cut_tmul, map_smul]

/-- Index type for a rational basis of the field of real numbers. -/
abbrev I := Module.Free.ChooseBasisIndex ℚ ℝ

def basis : Module.Basis I ℚ ℝ := Module.Free.chooseBasis ℚ ℝ

theorem scalar_expansion (a : ℝ) (s : Finset I) (hs : (basis.repr a).support ⊆ s) :
    ∑ i ∈ s, basis.coord i a • basis i = a := by
  simp only [Module.Basis.coord_apply]
  rw [← Finsupp.sum_of_support_subset _ hs (fun i r => r • basis i) (by simp)]
  exact basis.linearCombination_repr a

theorem finite_support (x : Space V) :
    ∃ S : Finset I, ∀ t : Finset I, S ⊆ t →
      ∑ i ∈ t, basis i • inc (cut (basis.coord i) x) = x := by
  classical
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨u, hu⟩ := hy
    refine ⟨s ∪ u, fun t ht => ?_⟩
    simp only [map_add, smul_add, Finset.sum_add_distrib,
      hs t (Finset.union_subset_iff.mp ht).1, hu t (Finset.union_subset_iff.mp ht).2]
  | tmul a v =>
    refine ⟨(basis.repr a).support, fun t ht => ?_⟩
    have e := congrArg (fun c : ℝ => c ⊗ₜ[ℚ] v) (scalar_expansion a t ht)
    simp only [smul_inc, cut_tmul, TensorProduct.tmul_smul, TensorProduct.sum_tmul,
      ← TensorProduct.smul_tmul'] at e ⊢
    exact e

theorem cut_ext {x y : Space V} (h : ∀ φ : Coeff, cut φ x = cut φ y) : x = y := by
  obtain ⟨S, hS⟩ := finite_support (x - y)
  apply sub_eq_zero.mp
  rw [← hS S (Finset.Subset.refl _)]
  simp [map_sub, h]

/-- The reconstruction is simultaneous on every input of a map with
finite dimensional domain. -/
theorem finite_expansion [FiniteDimensional ℚ V] (L : V →ₗ[ℚ] Space W) :
    ∃ S : Finset I, ∀ v, ∑ i ∈ S, basis i • inc (cut (basis.coord i) (L v)) = L v := by
  classical
  let b := Module.finBasis ℚ V
  choose s hs using fun j => finite_support (L (b j))
  let S := Finset.univ.biUnion s
  let f : V →ₗ[ℚ] Space W := ∑ i ∈ S,
    basis i • (inc.comp ((cut (basis.coord i)).comp L))
  have e : f = L := by
    apply b.ext
    intro j
    simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    exact hs j S (Finset.subset_biUnion_of_mem s (Finset.mem_univ j))
  refine ⟨S, fun v => ?_⟩
  simpa only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply] using
    DFunLike.congr_fun e v

end Descent

end KS

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

open TensorProduct.AlgebraTensorModule

/-- The rational two-tensor cut out by one functional on the reals. -/
def part (φ : Coeff) (x y : Space V) : V ⊗[ℚ] V :=
  cut φ ((distribBaseChange ℚ ℝ V V).symm (x ⊗ₜ[ℝ] y))

theorem part_tmul (φ : Coeff) (a b : ℝ) (v w : V) :
    part φ (a ⊗ₜ[ℚ] v) (b ⊗ₜ[ℚ] w) = φ (a * b) • (v ⊗ₜ[ℚ] w) := by
  rw [part, distribBaseChange_symm_tmul, cut_tmul]

theorem part_add_left (φ : Coeff) (x y z : Space V) :
    part φ (x + y) z = part φ x z + part φ y z := by
  rw [part, TensorProduct.add_tmul, map_add, map_add]
  rfl

theorem part_add_right (φ : Coeff) (x y z : Space V) :
    part φ x (y + z) = part φ x y + part φ x z := by
  rw [part, TensorProduct.tmul_add, map_add, map_add]
  rfl

theorem part_scalar (φ : Coeff) (x y : Space V) (a : ℝ) :
    part φ (a • x) y = part φ x (a • y) := by
  rw [part, part, TensorProduct.smul_tmul]

theorem part_left (φ : Coeff) (A : Module.End ℚ V) (x y : Space V) :
    A.rTensor V (part φ x y) = part φ (A.baseChange ℝ x) y := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => rw [part_add_left, map_add, map_add, part_add_left, hx, hz]
  | tmul a v =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [part_add_right, map_add, part_add_right, hy, hz]
    | tmul b w =>
      rw [LinearMap.baseChange_tmul, part_tmul, part_tmul, map_smul, LinearMap.rTensor_tmul]

theorem part_right (φ : Coeff) (A : Module.End ℚ V) (x y : Space V) :
    A.lTensor V (part φ x y) = part φ x (A.baseChange ℝ y) := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => rw [part_add_right, map_add, map_add, part_add_right, hy, hz]
  | tmul b w =>
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => rw [part_add_left, map_add, part_add_left, hx, hz]
    | tmul a v =>
      rw [LinearMap.baseChange_tmul, part_tmul, part_tmul, map_smul, LinearMap.lTensor_tmul]

/-- Operators with scalar action on both period vectors. -/
def ScalarAt (x y : Space V) (A : Module.End ℚ V) : Prop :=
  ∃ a : ℝ, A.baseChange ℝ x = a • x ∧ A.baseChange ℝ y = a • y

theorem ScalarAt.balance {x y : Space V} {A : Module.End ℚ V}
    (h : ScalarAt x y A) (φ : Coeff) :
    A.rTensor V (part φ x y) = A.lTensor V (part φ x y) := by
  obtain ⟨a, hx, hy⟩ := h
  rw [part_left, part_right, hx, hy, part_scalar]

theorem ScalarAt.pow {x y : Space V} {A : Module.End ℚ V}
    (h : ScalarAt x y A) (n : ℕ) : ScalarAt x y (A ^ n) := by
  obtain ⟨a, hx, hy⟩ := h
  refine ⟨a ^ n, ?_⟩
  induction n with
  | zero => rw [pow_zero, pow_zero, LinearMap.baseChange_one, one_smul, one_smul]; exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [pow_succ', LinearMap.baseChange_mul, Module.End.mul_apply, Module.End.mul_apply,
      ih.1, ih.2, map_smul, map_smul, hx, hy, smul_smul, smul_smul, pow_succ]
    exact ⟨rfl, rfl⟩

end Descent

end KS

end TruthMines.KugaSatakeContractions
