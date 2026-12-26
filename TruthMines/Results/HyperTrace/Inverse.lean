module

public import TruthMines.Results.HyperTrace.Model

/-!
# A linear inverse on tuples of index lists

The masks are independent across axes. Linearity allows the outer
inverse to pass through the expectation over the remaining masks.
-/

@[expose] public section

namespace TruthMines.Results.HyperTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace MatrixTrace
open scoped ComplexConjugate

variable {p : Parameter} {d n m k : ℕ}
variable {I J : Axes d} {f g : Axes d → ℂ} {α β z : ℂ}

def inverse (p : Parameter) : (d : ℕ) → (Axes d → ℂ) → Axes d → ℂ
  | 0, f, _ => f ()
  | d+1, f, (I,J) => invTest p (fun L => inverse p d (fun K => f (L,K)) J) I

lemma inverse_mix (p : Parameter) (d : ℕ) (I : Axes d) (f g : Axes d → ℂ) (α β : ℂ) :
    inverse p d (fun J => α*f J+β*g J) I = α*inverse p d f I+β*inverse p d g I := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨I,J⟩ := I
    rw [inverse,inverse,inverse]
    simp_rw [ih J (fun K => f (_,K)) (fun K => g (_,K))]
    exact inv_mix _ _ _ _ _ _

lemma inverse_const (p : Parameter) (d : ℕ) (I : Axes d) (z : ℂ) :
    inverse p d (fun _ => z) I = z := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨I,J⟩ := I
    rw [inverse]
    simp_rw [ih]
    have hh := inv_geometric p 1 z I
    rwa [show weighted 1 (fun _ : List ℕ => z) = fun _ => z by
      funext x; simp [weighted],inverse_one,one_pow,one_mul] at hh

lemma inverse_exact (p : Parameter) (d : ℕ) (I : Axes d) (f : Axes d → ℂ) :
    cm (masks p d I) (inverse p d f) = f I := by
  induction d with
  | zero => cases I; rfl
  | succ d ih =>
    obtain ⟨I,J⟩ := I
    have hh : cm (masks p (d+1) (I,J)) (inverse p (d+1) f) =
        cm (masks p d J) (fun K => cm (trace p I) (fun L => inverse p (d+1) f (L,K))) := by
      apply Complex.ext
      · exact switch (trace p I) (masks p d J) (fun L K => (inverse p (d+1) f (L,K)).re)
      exact switch (trace p I) (masks p d J) (fun L K => (inverse p (d+1) f (L,K)).im)
    rw [hh]
    have he (K : Axes d) : cm (trace p I) (fun L => inverse p (d+1) f (L,K)) =
        inverse p d (fun Z => f (I,Z)) K :=
      unbiased p (fun L => inverse p d (fun Z => f (L,Z)) K) I
    simp_rw [he]
    exact ih J _

end

end TruthMines.Results.HyperTrace
