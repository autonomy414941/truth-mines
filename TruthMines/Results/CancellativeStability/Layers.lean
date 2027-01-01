module

public import TruthMines.Results.CancellativeDensity.Growth
public import TruthMines.Core.Combinatorics.CancellativeFamily

/-!
# Two unequal layers of parity checks

Use one assignment of labels for each layer. Keep the independent
sets of that layer and impose a common vector sum using the labels
of the other layer. This implements the unequal-weight construction
underlying the inner bound of Tolhuizen.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Stability

open Finset Real Filter
open TruthMines.Core.Combinatorics.CancellativeFamily
open scoped Classical

open Density

variable {n k l : ℕ}

private theorem layer (n k : ℕ) :
    ∃ (f : Fin n → Label k) (F : Finset (Finset (Fin n))),
      (∀ a ∈ F, Free f a) ∧ n.choose k ≤ 2*F.card := by
  let S := (univ : Finset (Fin n)).powersetCard k
  obtain ⟨f,h⟩ := many_free (k := k) S (fun a ha ↦ (mem_powersetCard.mp ha).2)
  exact ⟨f,S.filter (Free f),fun _ ha ↦ (mem_filter.mp ha).2,
    by simpa only [S,card_powersetCard,card_univ,Fintype.card_fin] using h⟩

private theorem finite (n k l : ℕ) :
    ∃ F G : Finset (Finset (Fin n)), Decodes F G ∧ Decodes G F ∧
      n.choose k ≤ 4*2^l*F.card ∧ n.choose l ≤ 4*2^k*G.card := by
  obtain ⟨f,S,hf,hs⟩ := layer n k
  obtain ⟨g,T,hg,ht⟩ := layer n l
  obtain ⟨F,hF,h₁,h₂⟩ := large_fiber S g
  obtain ⟨G,hG,h₃,h₄⟩ := large_fiber T f
  refine ⟨F,G,fun a ha b hb c hc ↦ decode (hg c (hG hc)) (h₂ a ha b hb),
    fun a ha b hb c hc ↦ decode (hf c (hF hc)) (h₄ a ha b hb),?_,?_⟩
  · exact hs.trans ((Nat.mul_le_mul_left 2 h₁).trans_eq (by rw [pow_succ]; ring))
  exact ht.trans ((Nat.mul_le_mul_left 2 h₃).trans_eq (by rw [pow_succ]; ring))

private theorem estimate {F : Finset (Finset (Fin n))} (hn : 0 < n) (hk : 2*k ≤ n)
    (hc : n.choose k ≤ 4*2^l*F.card) :
    F.Nonempty ∧ (n:ℝ)*binEntropy ((k:ℝ)/n) - l*log 2 - log (4*((n:ℝ)+1)) ≤ log F.card := by
  have hp := Nat.pos_of_mul_pos_left ((Nat.choose_pos (show k ≤ n by omega)).trans_le hc)
  refine ⟨card_pos.mp hp,?_⟩
  let p := (k:ℝ)/n
  have he : n*p = k := mul_div_cancel₀ _ (by positivity)
  have ht := (mode hk).2.2
  have hs : 1 ≤ ((n:ℝ)+1)*(4*2^l*F.card)*(p^k*(1-p)^(n-k)) := by
    refine ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (n.choose k:ℝ) ≤ 4*2^l*F.card by exact_mod_cast hc) (by positivity)) ?_)
    have hh : 2*p ≤ 1 := (mode hk).2.1
    have hu : 0 ≤ 1-p := by linarith
    have hz : 0 ≤ p := by unfold p; positivity
    positivity
  have hh : 0 < p^k*(1-p)^(n-k) :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hs) (by positivity)
  have hx : 0 < p^k := pos_of_mul_pos_left hh
    (pow_nonneg (by linarith only [show 2*p ≤ 1 from (mode hk).2.1]) _)
  have hy : 0 < (1-p)^(n-k) := pos_of_mul_pos_right hh hx.le
  have h := log_le_log zero_lt_one hs
  rw [log_one,log_mul (by positivity) hh.ne',log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_mul hx.ne' hy.ne',log_pow,log_pow,Nat.cast_sub (show k ≤ n by omega)] at h
  change n*binEntropy p - _ - _ ≤ _
  rw [log_mul (by norm_num) (by positivity),binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    negMulLog_def]
  rw [← he] at h
  linarith only [h]

theorem layers (hn : 0 < n) (hk : 2*k ≤ n) (hl : 2*l ≤ n) :
    ∃ F G : Finset (Finset (Fin n)), F.Nonempty ∧ G.Nonempty ∧ Decodes F G ∧ Decodes G F ∧
      (n:ℝ)*binEntropy ((k:ℝ)/n) - l*log 2 - log (4*((n:ℝ)+1)) ≤ log F.card ∧
      (n:ℝ)*binEntropy ((l:ℝ)/n) - k*log 2 - log (4*((n:ℝ)+1)) ≤ log G.card := by
  obtain ⟨F,G,hd,hd',hf,hg⟩ := finite n k l
  obtain ⟨hF,h₁⟩ := estimate hn hk hf
  obtain ⟨hG,h₂⟩ := estimate hn hl hg
  exact ⟨F,G,hF,hG,hd,hd',h₁,h₂⟩


end TruthMines.Cancellative.Stability
