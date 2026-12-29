module

public import TruthMines.Results.AverageTrace.NativeDeletion

/-!
# Complex tests and exact deconvolution
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace
open scoped ComplexConjugate

variable {ι : Type} {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : Bits → ℂ} {α β γ : ℂ}

lemma trace_empty (p : Parameter) (f : List ι → ℝ) : (trace p []).E f = f [] := rfl

def cm (P : Experiment ι) (f : ι → ℂ) : ℂ :=
  ⟨P.E fun x => (f x).re,P.E fun x => (f x).im⟩

lemma cm_sub (P : Experiment ι) (f g : ι → ℂ) :
    cm P (fun x => f x-g x) = cm P f-cm P g := by
  apply Complex.ext <;> simp [cm,P.sub]

lemma cm_bound {P : Experiment ι} {f : ι → ℂ} (h : ∀ x, 0 < P.mass x → ‖f x‖ ≤ B) :
    ‖cm P f‖ ≤ B := by
  obtain ⟨s,hs⟩ := P.expand
  have he : cm P f = ∑ x ∈ s, (P.mass x:ℂ)*f x := by
    apply Complex.ext <;> simp [cm,hs,Complex.re_sum,Complex.im_sum]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  conv_rhs => rw [← P.const B,hs]
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.mass_nonneg _)]
  rcases (P.mass_nonneg x).eq_or_lt with hn | hp
  · rw [← hn,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h x hp) hp.le

def observed (p : Parameter) (f : Bits → ℂ) (k : ℕ) (x : Bits) :=
  cm (trace p x) (fun u => f (u.drop k))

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

lemma observed_cons (p : Parameter) (f : Bits → ℂ) (k : ℕ) (x : Bits) (a : Sym) :
    observed p f (k+1) (a :: x) =
      p.d * observed p f (k+1) x + rate p * observed p f k x := by
  simp only [observed, cm_cons, List.drop_succ_cons]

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

@[simp] lemma observed_zero (p : Parameter) (f : Bits → ℂ) (x : Bits) :
    observed p (invTest p f) 0 x = f x := by simp [observed,unbiased]

end

end TruthMines.Results.AverageTrace
