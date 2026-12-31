module

public import TruthMines.Results.AverageTrace.Product
public import TruthMines.Core.InformationTheory.DeletionChannel.TraceComplex

/-!
# A triangular inverse to the deletion channel
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {ι : Type} {x y w : List ι} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : List ι → ℂ} {α β γ : ℂ}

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
