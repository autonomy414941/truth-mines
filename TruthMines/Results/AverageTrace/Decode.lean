module

public import TruthMines.Results.AverageTrace.Blocks

/-!
# Sharing empirical tests across all candidate strings
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real TruthMines.Core.InformationTheory.DeletionChannel.Words
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

namespace Scale

variable {p : Parameter} (s : Scale p) {x y : Bits} {n t : ℕ}

abbrev Index := ℕ × Bits × Bits

def tests (n : ℕ) := range n ×ˢ words 2 (s.D+s.B) ×ˢ words 2 (s.D+s.B)

variable (v : Bits)

/-- Average over simulated traces of both known padding blocks. -/
def test (x : Bits) (a : Index) : Test :=
  fun z => (trace p v).E fun y => (trace p s.pad).E fun r =>
    s.witness ((v ++ x).take (s.D + a.1)) a.2.1 a.2.2 (y ++ (z ++ r))

lemma test_bound (x : Bits) (a : Index) : bounded (s.test v x a) :=
  fun _ => abs_mean _ fun _ _ => abs_mean _ fun _ _ => s.witness_bound _ _ _ _

lemma test_mean (x : Bits) (a : Index) :
    (trace p x).E (s.test v x a) =
      (trace p ((v ++ x) ++ s.pad)).E
        (s.witness ((v ++ x).take (s.D+a.1)) a.2.1 a.2.2) := by
  rw [List.append_assoc,trace_append]
  simp only [trace_append]
  exact switch _ _ _

lemma common_test (hv : v.length = 2*s.D) (h : ¬ s.exceptional)
    (hg : s.b.good s.k s.eta (v ++ x)) (hx : x.length = n) (hy : y.length = n)
    (hne : x ≠ y) :
    ∃ a ∈ s.tests n, s.test v x a = s.test v y a ∧
      gap s.m / 2 < |(trace p x).E (s.test v x a) - (trace p y).E (s.test v y a)| := by
  obtain ⟨i,hi,hs⟩ := split_exists hx hy hne
  have h₁ : 2*s.D+i < (v ++ x).length := by simp [hv,hx,hi]
  have h₂ : 2*s.D+i < (v ++ y).length := by simp [hv,hy,hi]
  have hd := hs.prepend v
  rw [hv] at hd
  let a : Index := (i,s.chunk (v ++ x) i,s.chunk (v ++ y) i)
  have he := hd.common (show s.D+i ≤ 2*s.D+i by omega)
  refine ⟨a,?_,?_,?_⟩
  · simp [tests,a,hi,s.chunk_size h₁,s.chunk_size h₂]
  · funext z; simp only [test,a,he]
  obtain ⟨w,hw⟩ := s.chunk_decomp h₁
  obtain ⟨r,hr⟩ := s.chunk_decomp h₂
  rw [s.test_mean,s.test_mean]
  simp only [a,hw,hr,← he]
  exact (s.witness_ok (s.chunk_witness h hg h₁ h₂ hd)).2 w r

def radius := gap s.m / 8

def accepts (n t : ℕ) (r : List Bits) (x : Bits) :=
  x.length = n ∧ s.b.good s.k s.eta (v ++ x) ∧ ∀ a ∈ s.tests n,
    |total (s.test v x a) r - t * (trace p x).E (s.test v x a)| < s.radius * t

lemma unique (hv : v.length = 2*s.D) (h : ¬ s.exceptional) {r : List Bits}
    (hx : s.accepts v n t r x) (hy : s.accepts v n t r y) : x = y := by
  by_contra hn
  obtain ⟨a,ha,he,hg⟩ := s.common_test v hv h hx.2.1 hx.1 hy.1 hn
  have h₁ := abs_lt.mp (hx.2.2 a ha)
  have h₂ := abs_lt.mp (hy.2.2 a ha)
  have hb := mul_le_mul_of_nonneg_left hg.le (Nat.cast_nonneg (α := ℝ) t)
  rw [← he] at h₂ hb
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t),← abs_mul,mul_sub] at hb
  simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t)] at hb
  unfold radius at h₁ h₂
  have hp := mul_nonneg (gap_pos s.m).le (Nat.cast_nonneg (α := ℝ) t)
  rcases le_abs.mp hb with hh | hh <;> linarith

open scoped Classical

def decoder (n t : ℕ) (r : List Bits) : Bits :=
  if h : ∃ x, s.accepts v n t r x then h.choose else List.replicate n 0

def testError (n t : ℕ) :=
  ((n:ℝ) * (2^(s.D+s.B) * 2^(s.D+s.B))) * (2 * exp (-(s.radius^2)*t/8))

lemma test_error (hv : v.length = 2*s.D) (h : ¬ s.exceptional) (hx : x.length = n)
    (hg : s.b.good s.k s.eta (v ++ x)) (t : ℕ) :
    prob (sample (trace p x) t) (fun r => s.decoder v n t r ≠ x) ≤ s.testError n t := by
  have h₁ : 0 ≤ s.radius := div_nonneg (gap_pos _).le (by norm_num)
  have h₂ : s.radius ≤ 2 := by unfold radius; linarith [gap_le s.m]
  have hu := prob_union (sample (trace p x) t) (s.tests n)
    (fun a r => s.radius*t ≤ |total (s.test v x a) r - t * (trace p x).E (s.test v x a)|)
    (fun a _ => sample_tail _ (s.test_bound v x a) h₁ h₂ t)
  simp only [tests,card_product,card_words,card_range,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat] at hu
  refine (prob_mono ?_).trans hu
  intro r _ hn
  by_contra! hh
  have hc : s.accepts v n t r x := ⟨hx,hg,hh⟩
  have he : ∃ y, s.accepts v n t r y := ⟨x,hc⟩
  rw [decoder,dite_eq_left he] at hn
  exact hn (s.unique v hv h he.choose_spec hc)

end Scale

end

end TruthMines.Results.AverageTrace
