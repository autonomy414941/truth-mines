import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-!
# Unimodular bases for a cluster of rational points

For a centre and a finite family of satellites, use the affine coordinates
`1, x₀, x₁, …`. The usual frames can complement an arbitrary collection of
entries about 1. One extra frame fixes 1 and the centre and takes all
satellites to their differences from the centre.

The same reflection calculation works for all these frames. It is
important that the exceptional equation is tested on the original
coordinates, which have no affine relation.
-/

noncomputable section

namespace AbcCounting

variable {ι : Type}

/-- An extra coordinate for 1, then the centre, then the satellites. -/
abbrev Axis (ι : Type) := Option (Option ι)

/-- The extra frame `none` measures differences from the centre. -/
abbrev Choice (ι : Type) := Option (Option ι → Bool)

/-- Indices for 1, pairs of complementary coordinates, and differences. -/
abbrev Label (ι : Type) := Option (Option ι × Bool) ⊕ ι

def values {K : Type} [Ring K] (x : Option ι → K) : Label ι → K
  | .inl none => 1
  | .inl (some (i, false)) => x i
  | .inl (some (i, true)) => 1 - x i
  | .inr i => x none - x (some i)

def index : Choice ι → Axis ι → Label ι
  | _, none => .inl none
  | some b, some i => .inl (some (i, b i))
  | none, some none => .inl (some (none, false))
  | none, some (some i) => .inr i

def identityFrame : Choice ι := some fun _ => false

lemma values_ne {K : Type} [Field K] {x : Option ι → K}
    (h₀ : ∀ i, x i ≠ 0) (h₁ : ∀ i, x i ≠ 1)
    (hd : ∀ i, x none ≠ x (some i)) (j : Label ι) :
    values x j ≠ 0 := by
  rcases j with (_ | ⟨i, _ | _⟩) | i
  · exact one_ne_zero
  · exact h₀ i
  · exact sub_ne_zero.mpr (h₁ i).symm
  · exact sub_ne_zero.mpr (hd i)

private def pivot : Choice ι → Axis ι → Option (Axis ι)
  | _, none => none
  | some b, some i => if b i then some none else none
  | none, some none => none
  | none, some (some _) => some (some none)

private lemma pivot_fixed {b : Choice ι} {i j : Axis ι} (h : pivot b i = some j) :
    pivot b j = none := by
  rcases i with _ | (_ | i) <;> cases b <;> simp [pivot] at h
  · rw [← h.2]; rfl
  · rw [← h]; rfl
  · rw [← h.2]; rfl

variable [DecidableEq ι]

private def reflection (R : Type) [Ring R] (b : Choice ι) : Matrix (Axis ι) (Axis ι) R :=
  Matrix.of fun i j =>
    match pivot b i with
    | none => if i = j then 1 else 0
    | some k => (if k = j then 1 else 0) - (if i = j then 1 else 0)

private lemma reflection_cast (R : Type) [Ring R] (b : Choice ι) :
    (reflection ℤ b).map (Int.castRingHom R) = reflection R b := by
  ext i j
  cases h : pivot b i <;> simp [reflection, h]

variable [Fintype ι]

private lemma act {R : Type} [Ring R] (b : Choice ι) (v : Axis ι → R) (i : Axis ι) :
    (reflection R b).mulVec v i = (pivot b i).elim (v i) (fun k => v k - v i) := by
  cases h : pivot b i <;>
    simp [Matrix.mulVec, dotProduct, reflection, h, sub_mul, ite_mul, Finset.sum_sub_distrib]

private lemma involution (b : Choice ι) : reflection ℤ b * reflection ℤ b = 1 := by
  refine Matrix.ext_of_mulVec_single fun _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  funext i
  rw [act]
  cases h : pivot b i with
  | none => simp [act, h]
  | some j => simp [act, h, pivot_fixed h]

def frames (b : Choice ι) : (Matrix (Axis ι) (Axis ι) ℤ)ˣ :=
  ⟨_, _, involution b, involution b⟩

lemma frames_apply {K : Type} [Field K] (x : Option ι → K) (b : Choice ι) :
    ((frames b).val.map (Int.castRingHom K)).mulVec (values x ∘ index b) =
      values x ∘ index identityFrame := by
  change ((reflection ℤ b).map _).mulVec _ = _
  rw [reflection_cast]
  funext i
  rw [act]
  rcases i with _ | i
  · simp [pivot, index, values, identityFrame]
  cases b with
  | none => cases i <;> simp [pivot, index, values, identityFrame]
  | some b => cases h : b i <;> simp [pivot, h, index, values, identityFrame]

end AbcCounting
