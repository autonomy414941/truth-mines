module

public import TruthMines.Results.LexicographicSpectrum.Weights
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Choose

/-!
# Large independent subfamilies of tensor words

At each step retain the largest fibres of the first letter. Independence
between fibres is supplied by the first factor, and independence within
each fibre by the remaining factors.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.LexicographicSpectrum

variable {X Y Z D E F : Type}

/-- Any family of distinct indices contains an independent subfamily
of size at least its cardinality raised to our fixed exponent. -/
def Wide (v : X → E → ℂ) : Prop :=
  ∀ (J : Type) [Fintype J] (w : J → X), Function.Injective w →
    ∃ (I : Type) (_ : Fintype I) (g : I → J),
      (Fintype.card J : ℝ) ^ exponent ≤ Fintype.card I ∧
        LinearIndependent ℂ (fun i => v (w (g i)))

theorem independent_blocks {A : Type} [Fintype A] {B : A → Type} [∀ a, Fintype (B a)]
    {u : A → D → ℂ} {v : (a : A) → B a → E → ℂ} {w : Sigma B → F → ℂ}
    (hu : LinearIndependent ℂ u) (hv : ∀ a, LinearIndependent ℂ (v a))
    (index : D → E → F)
    (fac : ∀ a i d e, w ⟨a,i⟩ (index d e) = u a d * v a i e) :
    LinearIndependent ℂ w := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc
  rw [Fintype.sum_sigma] at hc
  have vanish (e : E) (x : A) : (∑ i, c ⟨x,i⟩ * v x i e) = 0 := by
    refine Fintype.linearIndependent_iff.mp hu (fun a => ∑ i, c ⟨a,i⟩ * v a i e) ?_ x
    funext d
    have eq := congrFun hc (index d e)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fac, Pi.zero_apply] at eq
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, Pi.zero_apply]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using eq
  rintro ⟨a,i⟩
  refine Fintype.linearIndependent_iff.mp (hv a) (fun j => c ⟨a,j⟩) ?_ i
  funext e
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using vanish e a

/-- Prepend an alphabet on which any d vectors are independent. -/
theorem wide_step [Fintype X] (u : X → D → ℂ) (v : Y → E → ℂ) (w : Z → F → ℂ)
    (p : Z → X) (q : Z → Y) (inj : Function.Injective (fun z => (p z, q z)))
    (index : D → E → F) (fac : ∀ z i j, w z (index i j) = u (p z) i * v (q z) j)
    (d : ℕ) (hd : Fintype.card X = d ∨ (512 ^ 16 ≤ d ∧ Fintype.card X = 18 * d))
    (hu : ∀ s : Finset X, #s ≤ d → LinearIndependent ℂ (fun i : ↥s => u i))
    (hv : Wide v) : Wide w := by
  intro J hJ f hf
  let T (a : X) := { j : J // p (f j) = a }
  let y (a : X) (j : T a) := q (f j)
  have hy (a : X) : Function.Injective (y a) := by
    intro i j h
    exact Subtype.ext (hf (inj (Prod.ext (i.property.trans j.property.symm) h)))
  choose I inst g many ind using fun a => hv (T a) (y a) (hy a)
  let m := fun a => (Fintype.card (T a) : ℝ)
  have total : ∑ a, m a = (Fintype.card J : ℝ) := by
    have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun j => p (f j)))
    rw [Fintype.card_sigma] at hc
    dsimp only [m,T]
    exact_mod_cast hc
  obtain ⟨s, cs, mass⟩ := select_weights m (fun _ => Nat.cast_nonneg _) d hd
  refine ⟨(a : ↥s) × I a, inferInstance, fun z => (g z.1 z.2).val, ?_, ?_⟩
  · rw [← total, Fintype.card_sigma, Nat.cast_sum]
    refine mass.trans ?_
    rw [← sum_coe_sort]
    exact sum_le_sum fun a _ => many a
  · refine independent_blocks (hu s cs) (fun a => ind a) index ?_
    intro a i j k
    exact (fac _ j k).trans (by rw [(g a i).property])

end TruthMines.Results.LexicographicSpectrum
