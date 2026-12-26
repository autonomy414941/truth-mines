module

public import TruthMines.Results.BernoulliEndpoint.Cauchy
public import TruthMines.Results.BernoulliEndpoint.Distortion

/-!
# A support bound for any law on the character group
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

variable {G ι : Type} [AddCommGroup G] [Fintype G]

lemma partition_upper (χ : ι → AddChar G ℂ) (b : ι → ℝ) (s : Finset ι)
    (U : Finset (Finset ι)) (hs : U ⊆ s.powerset) (hi : Set.InjOn (label χ) U)
    (hb : ∀ i, 0 < b i) :
    (U.card : ℝ)^2 * (∑ x, exp (-(∑ i ∈ s, loss (χ i) (b i) x))) ≤
      exp (32 * ∑ i ∈ s, b i) * ((Fintype.card G : ℝ) * U.card) := by
  rw [mul_sum]
  refine (sum_le_sum (s := univ) (fun x _ ↦ pointwise χ b s U hs hb x)).trans ?_
  rw [sum_comm]
  have hw (i) : 0 ≤ 32 * b i := mul_nonneg (by norm_num) (hb i).le
  have he : ∑ T ∈ s.powerset, weight b T ≤ exp (32 * ∑ i ∈ s, b i) := by
    rw [mul_sum]
    exact prod_exp s _ hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity))
  rw [sum_mul]
  exact sum_le_sum fun T _ ↦ by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (packet_sum χ U hi T)
      (prod_nonneg fun i _ ↦ hw i)

lemma log_card_le (p : Law G) (χ : ι → AddChar G ℂ) (b : ι → ℝ) (s : Finset ι)
    (U : Finset (Finset ι)) (hs : U ⊆ s.powerset) (hi : Set.InjOn (label χ) U)
    (hu : U.Nonempty) (hb : ∀ i, 0 < b i) (he : ∀ i, energy p (χ i) ≤ b i) :
    log U.card ≤ 512 * gap p + 64 * ∑ i ∈ s, b i := by
  have hp : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr hu
  have hq := partition_positive (fun x ↦ ∑ i ∈ s, loss (χ i) (b i) x)
  have ha := log_le_log (mul_pos (pow_pos hp _) hq) (partition_upper χ b s U hs hi hb)
  rw [log_mul (pow_pos hp _).ne' hq.ne', log_pow, log_mul (exp_pos _).ne'
    (mul_pos (cardR_pos G) hp).ne', log_exp, log_mul (cardR_pos G).ne' hp.ne'] at ha
  norm_num at ha
  linarith [partition_lower p χ b s hb he]

lemma support_bound (p : Law G) (χ : ι → AddChar G ℂ) (s : Finset ι)
    (U : Finset (Finset ι)) (hs : U ⊆ s.powerset) (hi : Set.InjOn (label χ) U)
    (hu : U.Nonempty) :
    log U.card ≤ 512 * gap p + 64 * ∑ i ∈ s, energy p (χ i) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (64 * ((s.card : ℝ)+1))
  have hd : 0 < δ := by unfold δ; positivity
  have he := log_card_le p χ (fun i ↦ energy p (χ i)+δ) s U hs hi hu
    (fun i ↦ add_pos_of_nonneg_of_pos (energy_nn ..) hd)
    (fun i ↦ le_add_of_nonneg_right hd.le)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at he
  have hv : δ * (64 * ((s.card : ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

end TruthMines.Results.BernoulliEndpoint
