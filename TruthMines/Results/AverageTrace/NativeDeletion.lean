module

public import TruthMines.Results.AverageTrace.Channel
public import TruthMines.Core.InformationTheory.DeletionChannel

/-!
# Native finite mask specialization

The existing deletion parameter gives exactly the same two Boolean masses as
the ordinary trace experiment. Use that native finite law for the shared
triangular inverse rather than keeping a second recursion.
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open MultiTrace

/-- The weights of the original toss experiment, as a native finite law. -/
def nativeMaskLaw (p : Parameter) : TruthMines.Core.InformationTheory.Law Bool where
  w := p.bit
  nonneg b := (p.bit_pos b).le
  total := p.bit_sum

/-- The old inverse-test vocabulary specializes the shared native inverse. -/
abbrev invTest {ι : Type} (p : Parameter) (f : List ι → ℂ) (x : List ι) : ℂ :=
  TruthMines.Core.InformationTheory.DeletionChannel.inverseTest (nativeMaskLaw p) f x

@[simp] lemma inv_nil {ι : Type} (p : Parameter) (f : List ι → ℂ) :
    invTest p f [] = f [] :=
  TruthMines.Core.InformationTheory.DeletionChannel.inverse_nil (nativeMaskLaw p) f

lemma inv_append {ι : Type} (p : Parameter) (f : List ι → ℂ) (x : List ι) (b : ι) :
    invTest p f (x ++ [b]) =
      (invTest p (fun l => f (l ++ [b])) x - p.d * invTest p f x) / rate p :=
  TruthMines.Core.InformationTheory.DeletionChannel.inverse_append (nativeMaskLaw p) f x b

lemma inv_mix {ι : Type} (p : Parameter) (f g : List ι → ℂ) (x : List ι) (c d : ℂ) :
    invTest p (fun l => c * f l + d * g l) x =
      c * invTest p f x + d * invTest p g x :=
  TruthMines.Core.InformationTheory.DeletionChannel.inverse_mix (nativeMaskLaw p) f g x c d

lemma inv_const {ι : Type} (p : Parameter) (c : ℂ) (x : List ι) :
    invTest p (fun _ => c) x = c :=
  TruthMines.Core.InformationTheory.DeletionChannel.inverse_const
    (nativeMaskLaw p) (rate_pos p) c x

end

end TruthMines.Results.AverageTrace
