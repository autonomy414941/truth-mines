module

public import TruthMines.Results.RoundAverage.Population

/-!
# Transferring the local set of permitted short words
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open TruthMines.Core.InformationTheory.UniformAverage (ind ind_nonneg ind_le_one)
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

def vocabulary (N l : ℕ) (V : Bits) := (range (N+1)).image (fun i => slice i l V)

def foreign (N l : ℕ) (V x : Bits) := x.take l ∉ vocabulary N l V

lemma word_size (hv : N+l ≤ V.length) (h : w ∈ vocabulary N l V) : w.length = l := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have := mem_range.mp hi
  rw [slice,List.length_take,List.length_drop]
  omega

lemma word_sum (hv : N+l ≤ V.length) (x : Bits) :
    ind (foreign N l V x) + ∑ w ∈ vocabulary N l V, ind (startsWith w x) = 1 := by
  have he (w : Bits) (hw : w ∈ vocabulary N l V) :
      ind (startsWith w x) = if x.take l = w then (1:ℝ) else 0 := by
    by_cases h : x.take l = w <;> simp [ind,startsWith,word_size hv hw,h]
  rw [sum_congr rfl he]
  by_cases h : x.take l ∈ vocabulary N l V <;> simp [ind,foreign,h]

lemma foreign_sum (P : Experiment Bits) (hv : N+l ≤ V.length) :
    prob P (foreign N l V) + ∑ w ∈ vocabulary N l V, prob P (startsWith w) = 1 := by
  simp only [prob]
  rw [← P.sum,← P.add]
  simp only [word_sum hv,P.const]

lemma Accuracy.dictionary (h : Accuracy p l E ε) (hp : within P n) (hq : within Q n)
    (hv : N+l ≤ V.length) (ht : ∀ w : Bits, w.length = l → ∀ i ≤ n,
      |(P.bind (trace p)).E (tally w i) - (Q.bind (trace p)).E (tally w i)| ≤ ε) :
    prob Q (foreign N l V) ≤ prob P (foreign N l V) + (↑N+1)*exp (-E) := by
  have hh : ∑ w ∈ vocabulary N l V, prob P (startsWith w) ≤
      ∑ w ∈ vocabulary N l V, (prob Q (startsWith w) + exp (-E)) := by
    refine sum_le_sum fun w hw => ?_
    have hl := word_size hv hw
    linarith [(abs_le.mp (h.recover hp hq hl (ht w hl))).2]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  have hc : ((vocabulary N l V).card:ℝ) ≤ N+1 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_le.mpr (card_image_le.trans_eq (card_range _))
  linarith only [hh,foreign_sum P hv,foreign_sum Q hv,
    mul_le_mul_of_nonneg_right hc (exp_pos (-E)).le]

lemma skip_vocabulary (p : Parameter) (hr : (r:ℝ) ≤ rate p / 2 * N)
    (hv : N+l ≤ V.length) (u : Bits) :
    prob (skip p r (V++u)) (foreign N l V) ≤ exp (-(rate p / 2)^2*N/8) := by
  let a := V.take N
  let b := V.drop N ++ u
  have ha : a.length = N := List.length_take_of_le (by omega)
  have he : a++b = V++u := by simp [a,b,← List.append_assoc]
  have hh (i : ℕ) (hi : i ≤ a.length) : ¬ foreign N l V (a.drop i ++ b) := by
    rw [← List.drop_append_of_le_length hi,he]
    intro hn
    apply hn
    refine mem_image.mpr ⟨i,mem_range.mpr (by omega),?_⟩
    exact (slice_first (v := u) (by omega : i+l ≤ V.length)).symm
  rw [← he]
  refine (skip_safe p r hh).trans ?_
  have h := short_tail p a (b := r) (by rwa [ha])
  rwa [ha] at h

namespace MarkerStop

variable (b : Marker p)

lemma reference_safe (hr : (↑(r+2*(k*b.C)):ℝ) ≤ rate p / 2 * N)
    (hv : N+l ≤ V.length) (a u : Bits) :
    prob (reference b k r a (V++u)) (foreign N l V) ≤ exp (-(rate p / 2)^2*N/8) := by
  rw [prob,reference,Experiment.bind_eval]
  refine le_trans ?_ ((b.shiftLaw k a).const _).le
  apply Experiment.mono_mass
  intro j hj
  exact skip_vocabulary p ((Nat.cast_le.mpr
    (Nat.add_le_add_left (b.shift_spread k a _ hj) r)).trans hr) hv u

lemma proxy_safe (hn : 0 < n) (hx : x.length = n) (he : x = U++(V++u))
    (hr : (↑(r+2*(k*b.C)):ℝ) ≤ rate p / 2 * N) (hv : N+l ≤ V.length) :
    prob (proxy b hn k r x U) (foreign N l V) ≤
      exp (-(rate p / 2)^2*N/8) + 2*(↑(U.length+V.length):ℝ)/n := by
  have hR : U.length + V.length ≤ n := by rw [he] at hx; simp only [List.length_append] at hx; omega
  rw [prob,proxy,Experiment.bind_eval]
  refine le_trans (le_abs_self _) (average_error hn hR (exp_pos _).le ?_ ?_)
  · intro i
    exact abs_mean _ fun y _ => by rw [abs_of_nonneg (ind_nonneg _)]; linarith [ind_le_one (foreign N l V y)]
  intro i _ hi
  have h : (x.take i).drop U.length = V ++ u.take (i-U.length-V.length) := by
    rw [he,List.drop_take,List.drop_append_length,List.take_append,
      List.take_of_length_le (by omega : V.length ≤ i-U.length)]
  rw [h,abs_of_nonneg (Experiment.nonneg _ fun _ => ind_nonneg _)]
  exact reference_safe b hr hv _ _

end MarkerStop

end

end TruthMines.Results.RoundAverage
