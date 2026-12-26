module

public import TruthMines.Results.AverageTrace.Product

/-!
# A triangular inverse to the deletion channel
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace
open scoped ComplexConjugate

variable {ι : Type} {x y w : List ι} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : List ι → ℂ} {α β γ : ℂ}

/-- Unbiased estimator of an arbitrary source functional. All norm
estimates will be on the special family built out of stable states. -/
def invTest (p : Parameter) (f : List ι → ℂ) (x : List ι) : ℂ :=
  List.reverseRec (motive := fun _ : List ι => (List ι → ℂ) → ℂ) (fun g => g [])
    (fun _ b h g => (h (fun l => g (l++[b]))-p.d*h g)/rate p) x f

@[simp] lemma inv_nil (p : Parameter) (f : List ι → ℂ) : invTest p f [] = f [] := by simp [invTest]

lemma inv_append (p : Parameter) (f : List ι → ℂ) (x : List ι) (b : ι) :
    invTest p f (x++[b]) = (invTest p (fun l => f (l++[b])) x - p.d*invTest p f x)/rate p := by
  simp [invTest]

lemma inv_mix (p : Parameter) (f g : List ι → ℂ) (x : List ι) (α β : ℂ) :
    invTest p (fun w => α*f w+β*g w) x = α*invTest p f x + β*invTest p g x := by
  induction x using List.reverseRecOn generalizing f g with
  | nil => simp
  | append_singleton x b ih =>
    rw [inv_append,ih (fun l => f (l++[b])) (fun l => g (l++[b])),ih,inv_append,inv_append]
    ring

lemma inv_dynamic (p : Parameter) (f g : List ι → ℂ) (x : List ι) (b : ι)
    (h : ∀ l, f (l++[b]) = z*f l+α*g l) :
    invTest p f (x++[b]) = inverseStep p z * invTest p f x +
      (α / rate p) * invTest p g x := by
  rw [inv_append,show (fun l => f (l++[b])) = (fun l => z*f l+α*g l) by funext l; rw [h],
    inv_mix,inverseStep]
  ring

lemma inverse_one (p : Parameter) : inverseStep p 1 = 1 := by
  have hp : (rate p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rate_pos p).ne'
  unfold inverseStep
  rw [show (1:ℂ)-p.d = (rate p:ℂ) by unfold rate; push_cast; rfl,div_self hp]

end

end TruthMines.Results.AverageTrace
