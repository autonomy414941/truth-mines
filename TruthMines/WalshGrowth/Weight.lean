module

public import TruthMines.WalshGrowth.Coloring
public import TruthMines.WalshGrowth.Mixture

/-!
# Level weights and aggregate gain from a balanced coloring
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical BigOperators

/-- The factor exp(−200/r) pays for losses at small levels. -/
def scale (L r : ℝ) := exp ((3/2 + 100/L) * log r - 200/r)

theorem scale_pos (L r : ℝ) : 0 < scale L r := exp_pos _

private theorem scale_gain {r s L t : ℝ} (hL : 1000 ≤ L)
    (hs : 2 ≤ s) (ht : 0 ≤ t) (h : s + t = r) (hb : t ≤ s) :
    r+1 + (200/L + 392/r)*t - 4/r*t^2 ≤ s+1 + cost (scale L) r s := by
  have hp : 0 < L := by linarith
  have hr : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s-1 := by linarith
  have hk : t/r ≤ log r - log s := by
    have hh := log_le_sub_one_of_pos (div_pos hs0 hr)
    rw [log_div hs0.ne' hr.ne'] at hh
    linarith [show t/r = 1 - s/r by field_simp; linarith]
  have hn : -(2/(s-1)) ≤ log (noise s) := by
    have hh := log_le_sub_one_of_pos (div_pos (by linarith : 0 < s+1) hs1)
    rw [log_div (by positivity) hs1.ne'] at hh
    rw [noise, log_div hs1.ne' (by positivity)]
    linarith [show (s+1)/(s-1) = 1 + 2/(s-1) by field_simp; ring]
  have h2 : s * (t * log (noise s)) ≥ -2*t - 8*t/r := by
    have hh : 2/(s-1) ≤ 8/r := by field_simp; linarith
    have hz := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn ht) hs0.le
    rw [show s * (t * -(2/(s-1))) = -2*t - t*(2/(s-1)) by field_simp; ring] at hz
    linarith [mul_le_mul_of_nonneg_left hh ht, show t*(8/r)=8*t/r by ring]
  have h3 : 200/L ≤ 1 := by rw [div_le_one hp]; linarith
  have hz : (3+200/L)*t - 4/r*t^2 ≤ s * ((3+200/L) * (log r - log s)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 3+200/L)) hs0.le)
    rw [show s = r-t by linarith]
    have hi := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ t^2/r)
    field_simp at hi ⊢
    linarith
  have h4 : s * (2 * (200/s - 200/r)) = 400 * t/r := by
    field_simp
    linarith
  rw [cost, scale, scale, log_exp, log_exp, show r-s=t by linarith]
  simp only [div_eq_mul_inv] at hz h4 h2 ⊢
  linarith

variable {ι J : Type*} [DecidableEq ι] [DecidableEq J] [Fintype J]

def block (U : Finset ι) (c : ι → J) (j : J) := U.filter fun i => c i = j

omit [DecidableEq ι] [Fintype J] in
lemma block_disjoint (U : Finset ι) (c : ι → J) (i j : J) (h : i ≠ j) :
    Disjoint (block U c i) (block U c j) := by
  rw [disjoint_left]
  exact fun _ hx hy => h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

omit [Fintype J] in
lemma size_drop {U S : Finset ι} (hS : S ⊆ U) (c : ι → J) (j : J) :
    ((S \ block U c j).card:ℝ) + count S c j = S.card := by
  have he : S.filter (fun i => c i = j) = S ∩ block U c j := by
    ext x
    simp only [mem_filter, mem_inter, block]
    exact ⟨fun h => ⟨h.1,hS h.1,h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩
  rw [count, he, ← Nat.cast_add, card_sdiff_add_card_inter]

omit [Fintype J] in
lemma size_two {U S : Finset ι} (hS : S ⊆ U) (hs : 3 ≤ S.card)
    {c : ι → J} (hc : balanced S c) (j : J) : 2 ≤ (S \ block U c j).card := by
  have h : (3:ℝ) ≤ S.card := by exact_mod_cast hs
  have hh : (1:ℝ) < (S \ block U c j).card := by linarith [hc j, size_drop hS c j]
  exact_mod_cast hh

theorem aggregate_gain {S U : Finset ι} (hS : S ⊆ U) (hs : 3 ≤ S.card)
    {L : ℝ} (hL : 1000 ≤ L) (hl : (Fintype.card J:ℝ) = L)
    {c : ι → J} (hc : balanced S c) :
    credit L S.card (second S c) (third S c) ≤
      ∑ j : J, (((S \ block U c j).card:ℝ) + 1 +
        cost (scale L) S.card (S \ block U c j).card) := by
  have hr : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hp : 0 < L := by linarith
  have hx : 0 ≤ third S c := sum_nonneg fun j _ => third_nn S c j
  have hc' (j : J) := scale_gain hL
    (show (2:ℝ) ≤ (S \ block U c j).card by exact_mod_cast (size_two hS hs hc j))
    (count_nn S c j) (size_drop hS c j) (by linarith [hc j, size_drop hS c j])
  apply le_trans _ (sum_le_sum (s := univ) (fun j _ => hc' j))
  rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, hl, ← mul_sum,
    count_sum, ← mul_sum]
  unfold credit second
  rw [add_mul (200/L), div_mul_cancel₀ _ hr.ne']
  linarith [show 200/L * (S.card:ℝ) = 200*S.card/L by ring,
    mul_nonneg (by positivity : 0 ≤ 32*L/(S.card:ℝ)^2) hx]

end TruthMines.WalshGrowth
