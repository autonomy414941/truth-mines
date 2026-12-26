module

public import TruthMines.Results.AverageTrace.Weighted
public import TruthMines.Results.AverageTrace.Comparison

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

lemma trace_cons (p : Parameter) (a : ι) (x : List ι) (f : List ι → ℝ) :
    (trace p (a::x)).E f = p.d * (trace p x).E f +
      rate p * (trace p x).E (fun y => f (a::y)) := by
  simp [trace,eval_push,sample_succ,coin_mean,selectBits]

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
  rw [norm_rmul _ (P.mass_nonneg _)]
  rcases (P.mass_nonneg x).eq_or_lt with hn | hp
  · rw [← hn,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h x hp) hp.le

def observed (p : Parameter) (f : Signal) (k : ℕ) (x : Bits) :=
  cm (trace p x) (fun u => f (u.drop k))

lemma observed_cons (p : Parameter) (f : Signal) (k : ℕ) (x : Bits) (a : Sym) :
    observed p f (k+1) (a::x) =
      p.d * observed p f (k+1) x + rate p * observed p f k x := by
  apply Complex.ext <;> simp only [observed,cm,trace_cons,List.drop_succ_cons,Complex.add_re,Complex.add_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul]

lemma cm_append (p : Parameter) (x : List ι) (a : ι) (g : List ι → ℂ) :
    cm (trace p (x++[a])) g = cm (trace p x)
      (fun l => p.d*g l + rate p*g (l++[a])) := by
  apply Complex.ext <;> simp only [cm,trace_append,trace_cons,trace_empty,List.append_nil,
    Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]

lemma unbiased (p : Parameter) (f : List ι → ℂ) (x : List ι) :
    cm (trace p x) (invTest p f) = f x := by
  induction x using List.reverseRecOn generalizing f with
  | nil => apply Complex.ext <;> simp [cm,trace_empty]
  | append_singleton x b ih =>
    rw [cm_append]
    have hp : (rate p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rate_pos p).ne'
    simp_rw [inv_append p f _ b,mul_div_cancel₀ _ hp,add_sub_cancel]
    exact ih (fun l => f (l++[b]))

@[simp] lemma observed_zero (p : Parameter) (f : Signal) (x : Bits) :
    observed p (invTest p f) 0 x = f x := by simp [observed,unbiased]

end

end TruthMines.Results.AverageTrace
