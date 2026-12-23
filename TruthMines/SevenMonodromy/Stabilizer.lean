module

public import TruthMines.SevenMonodromy.Span
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.LinearCombination

/-!
# The rational stabilizer of a general period

At all but countably many parameters the entire rational endomorphism
ring preserving the period line equals the quadratic field. The proof
uses finiteness of the eigenvalue set, then separates rational linear
functionals by the conic.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Period

abbrev RatMat := Matrix (Fin 6) (Fin 6) ℚ

def extend (M : RatMat) : Matrix (Fin 6) (Fin 6) ℂ := (Rat.castHom ℂ).mapMatrix M

def Preserves (M : RatMat) (z : ℂ) : Prop := ∃ a : ℂ, extend M *ᵥ line z = a • line z

def Multiplication (M : RatMat) : Prop := ∃ x y : ℚ, M = x • 1 + y • scalar ℚ unit

theorem extend_apply (M : RatMat) (i j : Fin 6) : extend M i j = (M i j : ℂ) := rfl

theorem extend_field (x y : ℚ) (z : ℂ) :
    extend (x • (1 : RatMat) + y • scalar ℚ unit) *ᵥ line z =
      ((x : ℂ) + (y : ℂ)*α) • line z := by
  have e : extend (x • (1 : RatMat) + y • scalar ℚ unit) =
      (x : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) + (y : ℂ) • scalar ℂ unit := by
    ext i j
    by_cases h : i = j <;>
      simp [extend_apply, Matrix.smul_apply, scalar_apply, h]
  rw [e, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, eigen_line, smul_smul, add_smul]

theorem sub_vanishes {A : Set ℂ} (ha : A.Infinite) (M : RatMat)
    (h : ∀ z ∈ A, extend M *ᵥ line z = 0) : M = 0 := by
  ext i j
  have e : M i = 0 := by
    apply rational_span ha
    intro z hz
    exact congrFun (h z hz) i
  exact congrFun e j

theorem scalar_on_conic {A : Set ℂ} (ha : A.Infinite) (M : RatMat) (a : ℂ)
    (h : ∀ z ∈ A, extend M *ᵥ line z = a • line z) : Multiplication M := by
  let v := extend M 0 - a • (1 : Matrix (Fin 6) (Fin 6) ℂ) 0
  have hv : ∀ z ∈ A, v ⬝ᵥ line z = 0 := by
    intro z hz
    have he := congrFun (h z hz) 0
    unfold v
    rw [sub_dotProduct, smul_dotProduct]
    change (extend M *ᵥ line z) 0 - a • (((1 : Matrix (Fin 6) (Fin 6) ℂ) *ᵥ line z) 0) = 0
    rw [he, one_mulVec, Pi.smul_apply, sub_self]
  have ht := (period_span ha v hv).1
  simp [test, v, extend_apply] at ht
  have e : (M 0 0 : ℂ) + ((-M 0 1 : ℚ) : ℂ)*α = a := by
    rw [Rat.cast_neg]
    linear_combination ht
  refine ⟨M 0 0, -M 0 1, sub_eq_zero.mp ?_⟩
  apply sub_vanishes ha
  intro z hz
  have hs (B : RatMat) : extend (M - B) = extend M - extend B := map_sub _ _ _
  rw [hs, sub_mulVec, h z hz, extend_field, e, sub_self]

theorem finite_extra (M : RatMat) (hM : ¬Multiplication M) :
    {z : ℂ | Preserves M z}.Finite := by
  let f : Module.End ℂ (Fin 6 → ℂ) := (extend M).mulVecLin
  let B (a : ℂ) := {z : ℂ | extend M *ᵥ line z = a • line z}
  have fin (a : ℂ) (_ : f.HasEigenvalue a) : (B a).Finite := by
    by_contra ha
    exact hM (scalar_on_conic ha M a (fun _ hz => hz))
  apply (f.finite_hasEigenvalue.biUnion fin).subset
  rintro z ⟨a,ha⟩
  have he : f.HasEigenvalue a := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := line z)
    exact ⟨Module.End.mem_eigenspace_iff.mpr ha, nonzero z⟩
  exact Set.mem_biUnion he ha

theorem generic_stabilizer :
    {z : ℂ | ¬ ∀ M : RatMat, Preserves M z ↔ Multiplication M}.Countable := by
  let D (M : RatMat) := {z : ℂ | Preserves M z ∧ ¬ Multiplication M}
  have small (M : RatMat) : (D M).Countable := by
    by_cases h : Multiplication M
    · simp [D, h]
    exact (finite_extra M h).countable.mono (fun _ hz => hz.1)
  let _ : Countable RatMat := inferInstanceAs (Countable (Fin 6 → Fin 6 → ℚ))
  apply (Set.countable_iUnion small).mono
  intro z hz
  by_contra hn
  apply hz
  intro M
  constructor
  · intro hp
    by_contra hh
    exact hn (Set.mem_iUnion.mpr ⟨M, hp, hh⟩)
  · rintro ⟨x,y,rfl⟩
    exact ⟨_, extend_field x y z⟩

end Period

end

end TruthMines.SevenMonodromy
