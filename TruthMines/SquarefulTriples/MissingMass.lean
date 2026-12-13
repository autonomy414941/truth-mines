import TruthMines.SquarefulTriples.PrimeMass
import TruthMines.SquarefulTriples.PrimeBlock

/-!
# A lower bound on weighted total variation

When X = B^(1/6), the primes in (2X, 4X] all produce missing labels
of comparable size. Their masses add without cancellation.
-/

open Filter Finset Real Topology

noncomputable section

namespace SquarefulTriples.Gap

variable {p : ℕ} {σ X : ℝ}

lemma missing (hp : p ∈ block X) (hX : 0 < X) (hσ : 0 ≤ σ) :
    X^σ * √(X^3) / (16*π) ≤ error σ (X^6) (label p (mem_block hp).1.pos) := by
  obtain ⟨h,ho,hl,hh⟩ := mem_block hp
  have he : √(X^6) = X^3 := by rw [show (6:ℕ) = 3*2 by decide,pow_mul,sqrt_sq (by positivity)]
  have hs : √((p:ℝ)^3) ≤ 8*√(X^3) := by
    refine (sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) hh 3)).trans_eq ?_
    rw [mul_pow,sqrt_mul (by norm_num)]
    rw [show (4:ℝ)^3 = 8^2 by norm_num,sqrt_sq (by norm_num)]
  have ht := h.pos
  have hm := mass h ho
  have hm' : 0 ≤ (label p h.pos).coefficient := le_trans (by positivity) hm
  have hc : 2*√(X^6) < (p:ℝ)^3 := by rw [he]; nlinarith [pow_pos hX 3,pow_lt_pow_left₀ hl (by positivity) (by decide : 3 ≠ 0)]
  rw [error,no_points h ho hc,card_empty,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity),
    label_weight,he]
  have hu : 1/(2*π*(8*√(X^3))) ≤ (label p h.pos).coefficient := by
    refine le_trans ?_ hm
    gcongr
  calc
    _ = X^σ * (1/(2*π*(8*√(X^3)))*X^3) := by
      have hq := sq_sqrt (show 0 ≤ X^3 by positivity)
      field_simp
      nlinarith
    _ ≤ _ := by gcongr; linarith

def tag (p : ℕ) := label (max p 1) (by omega)

lemma tag_eq (hp : p.Prime) : tag p = label p hp.pos := by
  unfold tag
  congr 1
  exact max_eq_left hp.pos

lemma error_sum (hσ : 0 ≤ σ) (hs : σ < 1/2) (hX : 1 ≤ X) :
    (#(block X) : ℝ) * (X^σ * √(X^3) / (16*π)) ≤ ∑' f, error σ (X^6) f := by
  obtain ⟨_,_,hh⟩ := variation hσ (show 0 < (1/2-σ)/288 by linarith) (by linarith)
  have he := (hh (X^6) (one_le_pow₀ hX)).1
  have hi : Set.InjOn tag (block X : Set ℕ) := by
    intro p hp q hq h
    rw [tag_eq (mem_block hp).1,tag_eq (mem_block hq).1] at h
    exact congrArg Form.a h
  refine le_trans ?_ (he.sum_le_tsum ((block X).image tag) (fun f _ => error_nonneg _ _ _))
  rw [sum_image hi,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  rw [tag_eq (mem_block hp).1]
  exact missing hp (zero_lt_one.trans_le hX) hσ

end SquarefulTriples.Gap
