module

public import TruthMines.HodgeChernLifting.Dihedral
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# Counting fixed trace-free Dolbeault classes by their mixed block

The ambient real covectors are not assumed complex multilinear. The
Hodge weight determines how they transform under complex scalars.
Consequently the symmetric mixed block on a complex basis determines
the entire class.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting.Torus

open TruthMines.Core.Geometry.Hodge
open TorusHodge TorusHodge.Spectral Module
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Space (ι : Type*) := ι → ℂ

def axis (i : ι) : Space ι := fun j => if i = j then 1 else 0

theorem anti_axis (f : Space ι →L[ℝ] ℂ)
    (h : ∀ x, f (Complex.I • x) = -Complex.I * f x) (x : Space ι) :
    f x = ∑ i, conj (x i) * f (axis i) := by
  have hs (z : ℂ) (v : Space ι) : f (z • v) = conj z * f v := by
    have e : z • v = z.re • v + z.im • Complex.I • v := by
      rw [← IsScalarTower.algebraMap_smul ℂ z.re v,
        ← IsScalarTower.algebraMap_smul ℂ z.im (Complex.I • v),
        smul_smul, ← add_smul]
      exact congrArg (fun a : ℂ => a • v) (Complex.re_add_im z).symm
    rw [e, map_add, map_smul, map_smul, h, Complex.real_smul, Complex.real_smul]
    have hz : conj z = (z.re:ℂ) - (z.im:ℂ)*Complex.I := by
      have ht := congrArg (starRingEnd ℂ) (Complex.re_add_im z).symm
      simpa only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, sub_eq_add_neg] using ht
    rw [hz]
    ring
  refine (congrArg f (pi_eq_sum_univ x)).trans ?_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact hs (x i) (axis i)

variable {L : Submodule ℤ (Space ι × Space ι)} [DiscreteTopology L] [IsZLattice ℝ L]

theorem block_expand (a : Mat (H L 2)) (x y : Space ι) :
    block a x y = ∑ i, conj (y i) * block a x (axis i) := by
  let f := (functional ((rep (a 0 1)).curryLeft (left x))).comp
    ((0 : Space ι →L[ℝ] Space ι).prod (ContinuousLinearMap.id ℝ _))
  have hf (z : Space ι) : f z = block a x z := by
    change functional ((rep (a 0 1)).curryLeft (left x)) (right z) = _
    rw [functional_apply]
    rfl
  have h (v : Space ι) : f (Complex.I • v) = -Complex.I * f v := by
    rw [hf, hf, block, block]
    have hv : right (Complex.I • v) = Complex.I • right v := by simp [right]
    rw [hv]
    exact two_anti _ (rep_mem _) _ _
  simpa only [hf] using anti_axis f h y

theorem fixed_axis_ext {a b : Mat (H L 2)}
    (ha : Fixed a) (ha' : a.trace = 0) (hb : Fixed b) (hb' : b.trace = 0)
    (he : ∀ i j, block a (axis i) (axis j) = block b (axis i) (axis j)) : a = b := by
  apply fixed_ext ha ha' hb hb'
  intro x y
  rw [block_expand a, block_expand b]
  apply Finset.sum_congr rfl
  intro i _
  rw [block_symm ha ha', block_symm hb hb', block_expand a, block_expand b]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [he]

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  (g : D →ₗ[ℂ] Mat (H L 2)) (hg : ∀ z, Fixed (g z)) (ht : ∀ z, (g z).trace = 0)

/-- The actual mixed coefficients in a symmetric array. -/
def coordinates (g : D →ₗ[ℂ] Mat (H L 2)) (hg : ∀ z, Fixed (g z))
    (ht : ∀ z, (g z).trace = 0) : D →ₗ[ℂ] (Sym2 ι → ℂ) where
  toFun z := Sym2.lift ⟨fun i j => block (g z) (axis i) (axis j),
    fun i j => block_symm (hg z) (ht z) _ _⟩
  map_add' z w := by
    funext s
    induction s using Sym2.ind with
    | _ i j => simp [Sym2.lift_mk, block]
  map_smul' c z := by
    funext s
    induction s using Sym2.ind with
    | _ i j => simp [Sym2.lift_mk, block]

theorem coordinates_injective (hi : Function.Injective g) :
    Function.Injective (coordinates g hg ht) := by
  intro z w h
  apply hi
  exact fixed_axis_ext (hg z) (ht z) (hg w) (ht w) (fun i j => congrFun h s(i,j))

include hg ht in
theorem fixed_bound (hi : Function.Injective g) :
    FiniteDimensional ℂ D ∧ finrank ℂ D ≤ (Fintype.card ι + 1).choose 2 := by
  have hinj := coordinates_injective g hg ht hi
  let _ := FiniteDimensional.of_injective _ hinj
  exact ⟨inferInstance,by simpa only [finrank_pi, Sym2.card] using
    LinearMap.finrank_le_finrank_of_injective hinj⟩

end TruthMines.HodgeChernLifting.Torus
