module

public import TruthMines.Results.AverageTrace.Tone

/-!
# From a localized discrepancy to a low total frequency
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {σ : Type} [Inhabited σ] [Marks σ]
variable {x y w : List σ} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : List σ → ℂ} {α β γ : ℂ}
variable {P Q : MarkOn σ}
variable {W : ℕ → ℝ}

def mask (W : ℕ → ℝ) (F : Row) : Row := fun i => W i*F i

omit [Marks σ] in
lemma visible_norm (h : Pairing x y N d) (W : ℕ → ℝ) (P : MarkOn σ) (hz : ‖z‖ = 1) :
    ‖(Tone.mk P z).value W x N - (Tone.mk P z).value W y N‖ =
      ‖series N d (mask W (diff P x y)) z‖ := by
  have he := series_expand (F := mask W (diff P x y)) h.proper.le
    (fun i hi => by rw [mask,h.zero P hi,mul_zero]) z
  simp only [Tone.value,Tone.term,← sum_sub_distrib,← mul_sub]
  rw [show (∑ i ∈ range N, z^i*(W i*(readAt P x i-readAt P y i))) =
      z^d*series N d (mask W (diff P x y)) z from he,norm_mul,norm_pow,hz,one_pow,one_mul]

lemma masked_le (h : Pairing x y N d) (H : Room p a δ R N B)
    (hP : Live a δ r P) (hr : r ≤ R) (hw : ∀ i, |W i| ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖series N d (mask W (diff P x y)) z‖ ≤ 2*N*B^r := by
  have hb := H.base
  refine (series_le (by positivity : 0 ≤ 2*B^r) ?_ hz).trans_eq (by ring)
  intro i _ _
  rw [mask,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw i)).trans (h.diff_le H hP hr i)

lemma localized (h : Pairing x y N d) (H : Room p a δ R N B)
    (hP : Live a δ r P) (hr : r ≤ R) (hw : ∀ i, |W i| ≤ 1)
    (ha : 10*a ≤ 1) (hE : 1 ≤ E) (hs : 2*N*B^r ≤ exp E)
    (hb : exp (-E) ≤ b) (hv : ‖v‖ = 1) (hf : ‖1-v‖ ≤ 10^7*a)
    (hg : exp (-E) ≤ ‖series N d (mask W (diff P x y)) ((exp (-a):ℂ)*v)‖) :
    Detect W x y N a b δ r (10^20*E) := by
  have hL : 10 ≤ 10^20*E := by linarith
  have hEL : E ≤ 10^20*E := by linarith
  let M := visible W x y N P a (10^20*E)
  have hm : Abundant M a := by
    refine ⟨fun hz => hz.1,?_⟩
    intro t u ht htf hu huf
    obtain ⟨Q,hQ⟩ := series_polynomial N d (mask W (diff P x y)) 1
    simp only [one_mul] at hQ
    have hupp (z : ℂ) (hz : ‖z‖ = 1) : ‖Q.eval z‖ ≤ exp E := by
      rw [hQ]
      exact (masked_le h H hP hr hw hz.le).trans hs
    obtain ⟨z,hz,hf',h₁,h₂,h₃⟩ := arc_triple H.pos H.small hE ht hu
      (by linarith [H.pos]) hv (by linarith [H.pos]) hf Q hupp (by rw [hQ]; exact hg)
    have hm' (w : ℂ) (hw' : ‖w‖ = 1) (hfreq : ‖1-w‖ ≤ 32*a)
        (hh : exp (-(10^20*E)) ≤ ‖Q.eval w‖) : M w := by
      refine ⟨hw',hfreq,?_⟩
      rwa [visible_norm h W P hw',← hQ]
    exact ⟨z,hm' z hz (by linarith [H.pos]) h₁,hf',
      hm' _ (by rw [norm_mul,ht,hz,one_mul]) ((freq_mul ht).trans (by linarith [H.pos])) h₂,
      hm' _ (by rw [norm_mul,hu,hz,one_mul]) ((freq_mul hu).trans (by linarith [H.pos])) h₃⟩
  by_contra hn
  refine phase_test hm H.pos ha hL ((exp_le_exp.mpr (neg_le_neg hEL)).trans hb)
    (F := fun z => (Tone.mk P z).value W x N) (G := fun z => (Tone.mk P z).value W y N)
    (fun _ hz => hz.2.2) ?_ (no_detection hn hP ((exp_pos _).le.trans hb))
  intro z hz
  have hb' := H.base
  refine le_trans (b := N*B^r) ?_ ?_
  · apply sum_norm_range
    intro i _
    rw [Tone.term,norm_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simp only [hz.1,one_pow,one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw i)).trans (hP.bound H hr h.left.le i)
  exact (show (N:ℝ)*B^r ≤ exp E by linarith [exp_pos E]).trans (exp_le_exp.mpr hEL)

end

end TruthMines.Results.AverageTrace
