module

public import TruthMines.WalshGrowth.Noise
public import TruthMines.WalshGrowth.Projection

/-!
# The projection cost on each coefficient fibre
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical BigOperators

private theorem mix_log {Ω : Type*} (F : Finset Ω) (w b : Ω → ℝ)
    (hw : ∀ i ∈ F, 0 < w i) (hb : ∀ i ∈ F, 0 < b i)
    {s : ℝ} (hs : 0 < s) {B : ℝ} (hB : 0 ≤ B) (hL : ∑ i ∈ F, b i ≤ B) :
    ∑ i ∈ F, w i * (s+1 + s * (log (b i) - log (w i)) - log (∑ j ∈ F, w j))
      ≤ (s+1)* B^(s/(s+1)) := by
  rcases F.eq_empty_or_nonempty with hf|hf
  · rw [hf, sum_empty]; positivity
  let m := ∑ i ∈ F, w i
  have hm : 0 < m := sum_pos hw hf
  have hB' := lt_of_lt_of_le (sum_pos hb hf) hL
  let z := B^(s/(s+1))
  have hz : 0 < z := by unfold z; positivity
  have h1 (i : Ω) (hi : i ∈ F) :
      w i * (s+1+s*(log (b i)-log (w i))-log m) ≤
        w i * (s+1+s*(log B-log m)-log m) + s * ((m/B)*b i - w i) := by
    have hu := hw i hi
    have hv := hb i hi
    have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hm hv) (mul_pos hB' hu))
    rw [log_div (by positivity) (by positivity), log_mul hm.ne' hv.ne', log_mul hB'.ne' hu.ne'] at h
    have hh := mul_le_mul_of_nonneg_left h hu.le
    rw [mul_sub (w i) (_ / _), mul_one,
      show w i * (m*b i/(B*w i)) = m/B * b i by field_simp] at hh
    linarith [mul_le_mul_of_nonneg_left hh hs.le]
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, ← mul_sum]
  have low : (m/B) * ∑ i ∈ F, b i ≤ m := by
    exact (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ m/B)).trans_eq (div_mul_cancel₀ _ hB'.ne')
  have hv := mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr low)
  apply (add_le_of_nonpos_right hv).trans
  have hh := Real.log_le_sub_one_of_pos (div_pos hz hm)
  rw [log_div hz.ne' hm.ne', show log z = s/(s+1)*log B from log_rpow hB' _] at hh
  have hy := mul_le_mul_of_nonneg_left hh (show 0 ≤ m*(s+1) by positivity)
  rw [mul_sub (m * (s+1)) (_ / _), mul_one, show m*(s+1)*(z/m)=(s+1)*z by field_simp,
    mul_sub (m * (s+1)) _ (log m), show m*(s+1)*(s/(s+1)*log B) = m*s*log B by field_simp] at hy
  change m * _ ≤ (s+1)*z
  linarith

variable {ι : Type*}

/-- Positive weights are applied before taking the level-dependent power. -/
def atom (V : ℝ → ℝ) (a : Finset ι → ℝ) (S : Finset ι) :=
  (|a S| / V S.card) ^ pr S.card

def focus (U : Finset ι) := U.powerset.filter fun S => 2 ≤ S.card

def potential (V : ℝ → ℝ) (U : Finset ι) (a : Finset ι → ℝ) :=
  ∑ S ∈ focus U, (S.card + 1 : ℝ) * atom V a S

def cost (V : ℝ → ℝ) (r s : ℝ) :=
  s * (2 * (log (V r) - log (V s)) + (r-s)*log (noise s))

lemma atom_nn {V : ℝ → ℝ} (hV : ∀ r, 0 < V r) (a : Finset ι → ℝ) (S : Finset ι) :
    0 ≤ atom V a S := Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hV _).le) _

lemma atom_pos {V : ℝ → ℝ} (hV : ∀ r, 0 < V r) {a : Finset ι → ℝ} {S : Finset ι}
    (h : a S ≠ 0) : 0 < atom V a S :=
  Real.rpow_pos_of_pos (div_pos (abs_pos.mpr h) (hV _)) _

variable [DecidableEq ι] [Fintype ι]

def energy (a : Finset ι → ℝ) (V : ℝ → ℝ) (D S : Finset ι) (s : ℝ) :=
  (a S / V s)^2 * (noise s)^(S ∩ D).card

omit [Fintype ι] in
theorem energy_log {V : ℝ → ℝ} (hV : ∀ r, 0 < V r) {a : Finset ι → ℝ}
    {D S : Finset ι} (ha : a S ≠ 0) (hr : 0 < S.card)
    {s : ℝ} (hs : 1 < s) (ht : ((S \ D).card : ℝ) = s) :
    s * (log (energy a V D S s) - log (atom V a S)) =
      s/S.card * log (atom V a S) + cost V S.card s := by
  have hn := noise_pos hs
  have h1 := hV s
  have h2 := hV S.card
  have hr' : 0 < (S.card:ℝ) := by exact_mod_cast hr
  have hh : ((S ∩ D).card : ℝ) = S.card - s := by
    rw [← ht, eq_sub_iff_add_eq, ← Nat.cast_add, add_comm, card_sdiff_add_card_inter]
  rw [energy, log_mul (by positivity) (by positivity), log_pow, log_pow, log_div ha h1.ne',
    atom, log_rpow (by positivity), log_div (abs_pos.mpr ha).ne' h2.ne', log_abs, hh]
  unfold cost pr
  push_cast
  field_simp
  ring

omit [Fintype ι] in
theorem energy_sum {V : ℝ → ℝ} {a : Finset ι → ℝ} (F : Finset (Finset ι))
    (D T : Finset ι) (s : ℝ) (hs : 1 < s) :
    ∑ S ∈ F with S \ D = T, energy a V D S s ≤
      ∑ W ∈ D.powerset, (a (T ∪ W) / V s)^2 * (noise s)^W.card := by
  have hn := noise_pos hs
  apply sum_le_sum_of_injOn (fun S => S ∩ D)
  · intro S hS Q hQ he
    have h := (mem_filter.mp hS).2.trans (mem_filter.mp hQ).2.symm
    dsimp only at he
    rw [← sdiff_union_inter S D, h, he, sdiff_union_inter]
  · intro W h
    obtain ⟨S,_,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr inter_subset_right
  · intro S hS
    rw [energy, ← (mem_filter.mp hS).2, sdiff_union_inter]
  · intros; positivity

variable {V : ℝ → ℝ} {a : Finset ι → ℝ} {F : Finset (Finset ι)}

def projected (V : ℝ → ℝ) (w : Finset ι → ℝ) (F : Finset (Finset ι))
    (D S : Finset ι) :=
  let r : ℝ := S.card
  let s : ℝ := (S \ D).card
  w S * (s+1 + s/r * log (w S) - log (cell F w D S) + cost V r s)

theorem one_fibre (hV : ∀ r, 0 < V r) (ha : ∀ S ∈ F, a S ≠ 0)
    (D T : Finset ι) (ht : 2 ≤ T.card) :
    ∑ S ∈ F with S \ D = T, projected V (atom V a) F D S ≤
      𝔼 y, ((T.card+1:ℝ) * atom V (fixBlock D a (sign ∘ y)) T) := by
  let s : ℝ := T.card
  have hs : 1 < s := by unfold s; exact_mod_cast (show 1 < T.card by omega)
  have hv := hV s
  have hn := noise_pos hs
  have hw (S : Finset ι) (hS : S ∈ F.filter (fun S => S \ D = T)) : 0 < atom V a S :=
    atom_pos hV (ha S (mem_filter.mp hS).1)
  have he (S : Finset ι) (hS : S ∈ F.filter (fun S => S \ D = T)) :
      0 < energy a V D S s := by
    have := ha S (mem_filter.mp hS).1
    unfold energy
    positivity
  have h := mix_log _ _ _ hw he (by linarith : 0 < s) (by positivity)
    (energy_sum F D T s hs)
  refine Eq.trans_le ?_ (h.trans ?_)
  · refine sum_congr rfl fun S hS => ?_
    obtain ⟨hS,hst⟩ := mem_filter.mp hS
    have hcard := card_le_card (sdiff_subset (s := S) (t := D))
    rw [hst] at hcard
    have hh := energy_log hV (ha S hS) (by omega) hs (D := D) (by rw [hst])
    rw [projected, cell, marginal]
    rw [hst, hh]
    unfold s
    ring
  · have hc := weighted_cube D (fun W => a (T ∪ W) / V s) hs
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ s+1)).trans_eq ?_
    rw [mul_expect]
    refine expect_congr rfl fun y _ => ?_
    have heq : poly D (fun W => a (T ∪ W) / V s) (sign ∘ y) =
        fixBlock D a (sign ∘ y) T / V s := by
      unfold fixBlock poly
      rw [sum_div]
      exact sum_congr rfl fun _ _ => by ring
    rw [heq, abs_div, abs_of_pos hv]
    rfl

theorem block_projection (hV : ∀ r, 0 < V r) (ha : ∀ S ∈ F, a S ≠ 0)
    (D U : Finset ι) (hF : ∀ S ∈ F, S \ D ∈ focus (U \ D)) :
    ∑ S ∈ F, projected V (atom V a) F D S ≤
      𝔼 y, potential V (U \ D) (fixBlock D a (sign ∘ y)) := by
  unfold potential
  rw [← sum_fiberwise_of_maps_to hF, expect_sum_comm]
  exact sum_le_sum fun T hT => one_fibre hV ha _ _ (mem_filter.mp hT).2

end TruthMines.WalshGrowth
