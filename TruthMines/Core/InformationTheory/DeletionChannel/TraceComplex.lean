module

public import TruthMines.Core.InformationTheory.DeletionChannel.Trace
public import TruthMines.Core.InformationTheory.FiniteExperiment.ComplexExpectation
public import TruthMines.Core.InformationTheory.DeletionChannel

/-!
# Complex tests of the deletion trace

The independent-mask experiment agrees with the existing native Law.iid
and DeletionChannel mean on every test. The original inverse is specialized
from the Core triangular inverse, including exact deconvolution.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory.DeletionChannel.Trace

open Finset Real TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words
open scoped ComplexConjugate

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

section
variable {ι : Type}

lemma trace_empty (p : Parameter) (f : List ι → ℝ) : (trace p []).E f = f [] := rfl

private lemma selectBits_zip (u : List Bool) (x : List ι) :
    selectBits u x = (u.zip x).filterMap (fun ba => if ba.1 then some ba.2 else none) := by
  induction u generalizing x with
  | nil => cases x <;> simp [selectBits]
  | cons b u ih =>
    cases x with
    | nil => simp [selectBits]
    | cons a x => cases b <;> simp [selectBits, ih]

private lemma sample_mask_native (p : Parameter) (n : ℕ) (f : List Bool → ℝ) :
    (sample (toss p) n).E f = ((nativeMaskLaw p).iid n).mean (fun m => f (List.ofFn m)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [sample_succ, coin_mean, TruthMines.Core.InformationTheory.Law.iid_step,
      TruthMines.Core.InformationTheory.Law.mean]
    simp [List.ofFn_succ, ih, nativeMaskLaw, Parameter.bit, rate, add_comm]

private lemma trace_native_mean (p : Parameter) (x : List ι) (f : List ι → ℝ) :
    (trace p x).E f = TruthMines.Core.InformationTheory.DeletionChannel.mean
      (nativeMaskLaw p) x f := by
  unfold trace TruthMines.Core.InformationTheory.DeletionChannel.mean
  rw [eval_push, sample_mask_native]
  simp only [selectBits_zip, TruthMines.Core.InformationTheory.DeletionChannel.masked]

lemma trace_cons (p : Parameter) (a : ι) (x : List ι) (f : List ι → ℝ) :
    (trace p (a :: x)).E f = p.d * (trace p x).E f +
      rate p * (trace p x).E (fun y => f (a :: y)) := by
  rw [trace_native_mean, TruthMines.Core.InformationTheory.DeletionChannel.mean_cons,
    trace_native_mean, trace_native_mean]
  rfl

/-- The ordinary trace experiment agrees with the native iid mask law on
every complex test, including alphabets that are not finite. The comparison
uses the actual iid Boolean sample and equality of retained lists. -/
lemma cm_trace_native (p : Parameter) (f : List ι → ℂ) (x : List ι) :
    cm (trace p x) f =
      TruthMines.Core.InformationTheory.DeletionChannel.complexMean (nativeMaskLaw p) x f := by
  apply Complex.ext <;> exact trace_native_mean p x _

lemma cm_cons (p : Parameter) (a : ι) (x : List ι) (f : List ι → ℂ) :
    cm (trace p (a :: x)) f =
      p.d * cm (trace p x) f + rate p * cm (trace p x) (fun y => f (a :: y)) := by
  rw [cm_trace_native, TruthMines.Core.InformationTheory.DeletionChannel.complexMean_cons,
    cm_trace_native, cm_trace_native]
  rfl

lemma cm_append (p : Parameter) (x : List ι) (a : ι) (g : List ι → ℂ) :
    cm (trace p (x ++ [a])) g = cm (trace p x)
      (fun l => p.d * g l + rate p * g (l ++ [a])) := by
  rw [cm_trace_native,
    TruthMines.Core.InformationTheory.DeletionChannel.complexMean_append_singleton,
    cm_trace_native]
  rfl

lemma unbiased (p : Parameter) (f : List ι → ℂ) (x : List ι) :
    cm (trace p x) (invTest p f) = f x := by
  rw [cm_trace_native]
  exact TruthMines.Core.InformationTheory.DeletionChannel.inverse_unbiased
    (nativeMaskLaw p) (rate_pos p) f x

end

end TruthMines.Core.InformationTheory.DeletionChannel.Trace
