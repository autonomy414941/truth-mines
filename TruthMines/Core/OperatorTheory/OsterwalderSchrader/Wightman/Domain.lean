module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Algebra
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicGram
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Reconstruction on the common invariant polynomial domain

Left multiplication is descended through the true positive-form radical.
The resulting fields act on a dense invariant linear domain, not on the
whole Hilbert space as bounded operators.
-/

@[expose] public section

set_option autoImplicit false

open scoped SchwartzMap Topology

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open Schwinger

variable {W : DistributionFamily} (d : PositiveData W)

noncomputable abbrev Domain := LinearMap.range (quantize d)

noncomputable def domainVector (p : Polynomial) : Domain d :=
  ⟨quantize d p, ⟨p, rfl⟩⟩

@[simp] theorem domainVector_coe (p : Polynomial) :
    (domainVector d p : Hilbert d) = quantize d p := rfl

theorem domainVector_surjective : Function.Surjective (domainVector d) := by
  rintro ⟨y, p, hp⟩
  exact ⟨p, Subtype.ext hp⟩

theorem domain_dense : Dense (Domain d : Set (Hilbert d)) := denseRange_quantize d

/-- The radical of the Wightman form is invariant under every
Borchers-algebra left multiplication; no boundedness of a field is used. -/
theorem radical_left_invariant (x : Word) :
    LinearMap.ker (quantize d) ≤
      Submodule.comap (leftMultiply x) (LinearMap.ker (quantize d)) := by
  intro p hp
  change quantize d (leftMultiply x p) = 0
  have h : quantize d p = 0 := LinearMap.mem_ker.mp hp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_quantize, pair_left_adjoint, ← inner_quantize d, h, inner_zero_left]

/-- The (generally unbounded in Hilbert norm) smeared polynomial
field acting only on the common invariant dense domain. -/
noncomputable def field (x : Word) : Domain d →ₗ[ℂ] Domain d :=
  let Q := quantize d
  Q.quotKerEquivRange.toLinearMap.comp
    (((LinearMap.ker Q).mapQ (LinearMap.ker Q) (leftMultiply x)
      (radical_left_invariant d x)).comp Q.quotKerEquivRange.symm.toLinearMap)

@[simp] theorem field_domainVector (x : Word) (p : Polynomial) :
    field d x (domainVector d p) = domainVector d (leftMultiply x p) := by
  let Q := quantize d
  have h : Q.quotKerEquivRange (Submodule.Quotient.mk p) = domainVector d p :=
    Subtype.ext (Q.quotKerEquivRange_apply_mk p)
  rw [← h]
  apply Subtype.ext
  change (Q.quotKerEquivRange
    (((LinearMap.ker Q).mapQ (LinearMap.ker Q) (leftMultiply x)
      (radical_left_invariant d x)) (Q.quotKerEquivRange.symm
        (Q.quotKerEquivRange (Submodule.Quotient.mk p)))) : Hilbert d) =
        Q (leftMultiply x p)
  simp

/-- The usual one-variable operator-valued field, evaluated on a genuine
one-argument Schwartz test. -/
noncomputable def smearedField (f : Test 1) : Domain d →ₗ[ℂ] Domain d :=
  field d ⟨1, f⟩

noncomputable def wordVector (x : Word) : Domain d := domainVector d (basis x)

noncomputable def vacuum : Domain d := wordVector d vacuumWord

@[simp] theorem field_wordVector (x y : Word) :
    field d x (wordVector d y) = wordVector d (x.tensor y) := by
  simp [wordVector]

@[simp] theorem field_vacuum (x : Word) :
    field d x (vacuum d) = wordVector d x := by simp [vacuum]

theorem leftMultiply_tensor (x y : Word) :
    (leftMultiply x).comp (leftMultiply y) = leftMultiply (x.tensor y) := by
  apply Finsupp.lhom_ext
  intro z b
  simp [LinearMap.comp_apply, Word.tensor_assoc]

theorem field_tensor (x y : Word) :
    (field d x).comp (field d y) = field d (x.tensor y) := by
  apply LinearMap.ext
  intro v
  obtain ⟨p, rfl⟩ := domainVector_surjective d v
  simp only [LinearMap.comp_apply, field_domainVector]
  exact congrArg (domainVector d) (LinearMap.congr_fun (leftMultiply_tensor x y) p)

theorem field_adjoint (x : Word) (v w : Domain d) :
    inner ℂ (field d x v : Hilbert d) (w : Hilbert d) =
      inner ℂ (v : Hilbert d) (field d x.adjoint w : Hilbert d) := by
  obtain ⟨p, rfl⟩ := domainVector_surjective d v
  obtain ⟨q, rfl⟩ := domainVector_surjective d w
  simp only [field_domainVector, domainVector_coe, inner_quantize]
  exact pair_left_adjoint W x p q

theorem kernel_wordVector (x y : Word) :
    inner ℂ (wordVector d x : Hilbert d) (wordVector d y : Hilbert d) =
      kernel W x y := by
  simp [wordVector, basis]

theorem vacuum_expectation (x : Word) :
    inner ℂ (vacuum d : Hilbert d) (field d x (vacuum d) : Hilbert d) =
      evaluate W x := by
  rw [field_vacuum, vacuum, kernel_wordVector]
  simp [kernel]

theorem vacuum_norm : ‖(vacuum d : Hilbert d)‖ = 1 := by
  have h : inner ℂ (vacuum d : Hilbert d) (vacuum d : Hilbert d) = 1 := by
    rw [vacuum, kernel_wordVector]
    simpa [kernel] using d.normalized
  have hsq : ‖(vacuum d : Hilbert d)‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), h]
    norm_num
  nlinarith [norm_nonneg (vacuum d : Hilbert d)]

/-- A test vector is evaluated by its exact distribution kernel against
any finite polynomial. Equality of these pairings suffices for equality
in the reconstructed Hilbert space. -/
theorem quantize_eq_of_pair (p q : Polynomial)
    (h : ∀ r : Polynomial, pair W r p = pair W r q) :
    quantize d p = quantize d q := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  calc
    inner ℂ (quantize d (p-q)) (quantize d (p-q)) =
        inner ℂ (quantize d (p-q)) (quantize d p - quantize d q) := by
          rw [map_sub (quantize d) p q]
    _ = pair W (p-q) p - pair W (p-q) q := by
      rw [inner_sub_right, inner_quantize, inner_quantize]
    _ = 0 := sub_eq_zero.mpr (h (p-q))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
