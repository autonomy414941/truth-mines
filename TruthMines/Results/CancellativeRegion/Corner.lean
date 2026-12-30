module

public import TruthMines.Results.CancellativeRegion.Weighted

/-!
# A linear upper bound at the two one-way endpoints

Each erasure set costs the other family at least its cardinality
in bits. The weighted inequality turns this into a bound for the
whole family of erasure sets, removing the logarithmic factor in
the estimate obtained just by counting sets of bounded size.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative

open Finset Filter Real
open TruthMines.Core.Combinatorics.CancellativeFamily
open scoped Classical
variable {I : Type*} [DecidableEq I] {F G : Finset (Finset I)} {s : Finset I}

theorem Decodes.projection (h : Decodes G F) (hg : G ⊆ s.powerset) {a : Finset I}
    (ha : a ∈ F) : G.card ≤ 2 ^ (s \ a).card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun b ↦ b \ a)
  · intro b hb
    refine mem_powerset.mpr ?_
    exact sdiff_subset_sdiff (mem_powerset.mp (hg hb)) (Subset.refl _)
  exact fun b hb c hc ↦ h b hb c hc a ha

private def x : ℝ := 449/1600

private theorem fourth {a : ℝ} (ha : 0 ≤ a) : (a ^ (7/4:ℝ))^4 = a^7 := by
  rw [← rpow_mul_natCast ha,show (7/4:ℝ) * (↑(4:ℕ):ℝ) = ↑(7:ℕ) by norm_num,rpow_natCast]

private theorem at_two : max (1+(1:ℝ)) ((1+x)^(7/4:ℝ)*(1+1/2^(7/4:ℝ))) = 2 := by
  have hd : 1 / (2:ℝ)^(7/4:ℝ) ≤ 297302/1000000 := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
    rw [div_pow,fourth (by norm_num)]
    norm_num
  have hu : (1+x)^(7/4:ℝ)*(1+1/2^(7/4:ℝ)) ≤ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right hd 1) (by unfold x; positivity)) ?_
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
    rw [mul_pow,fourth (by unfold x; positivity)]
    norm_num [x]
  rw [show (1:ℝ)+1=2 by norm_num,max_eq_left hu]

private theorem cost : -(11:ℝ)*log 2 ≤ 6*log x := by
  have he : (1:ℝ)/2^11 ≤ x^6 := by norm_num [x]
  have hh := log_le_log (by positivity) he
  rw [log_div one_ne_zero (by positivity),log_one,log_pow,log_pow] at hh
  push_cast at hh
  linarith

/-- A bound for the two rates on every finite ground set, in nats. -/
theorem corner_bound (h : Decodes F G) (h' : Decodes G F)
    (hf : F ⊆ s.powerset) (hg : G ⊆ s.powerset)
    (ha : F.Nonempty) (hb : G.Nonempty) :
    42 * log F.card ≤ 101 * (s.card * log 2 - log G.card) := by
  obtain ⟨a,ha',hm⟩ := F.exists_max_image Finset.card ha
  have hx : 0 < x := by norm_num [x]
  have hx' : x ≤ 1 := by norm_num [x]
  have he := Decodes.enumerators (t := 7/4) (by norm_num) hx.le hx' zero_le_one h hf hg
  rw [at_two] at he
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  have hl : (F.card : ℝ) * x^a.card ≤ ∑ b ∈ F, x^b.card := by
    simpa using sum_le_sum (s := F) (fun b hb ↦ pow_le_pow_of_le_one hx.le hx' (hm b hb))
  have h₀ : 0 < (F.card:ℝ) := Nat.cast_pos.mpr ha.card_pos
  have h₁ : 0 < (G.card:ℝ) := Nat.cast_pos.mpr hb.card_pos
  have h₂ := (mul_le_mul_of_nonneg_right
    (rpow_le_rpow (by positivity) hl (by norm_num : (0:ℝ) ≤ 7/4)) h₁.le).trans he
  have h₃ := log_le_log (by positivity) h₂
  rw [log_mul (by positivity) h₁.ne',log_rpow (by positivity),
    log_mul h₀.ne' (by positivity),log_pow,log_pow] at h₃
  have hu : (G.card:ℝ) ≤ 2 ^ (s \ a).card := by exact_mod_cast Decodes.projection h' hg ha'
  have hv := log_le_log h₁ hu
  have hs := mem_powerset.mp (hf ha')
  rw [log_pow,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)] at hv
  linarith only [h₃,hv,mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α := ℝ) a.card)]

/-- Cardinality form, including empty families. -/
theorem corner_bound_nat (h : Decodes F G) (h' : Decodes G F)
    (hf : F ⊆ s.powerset) (hg : G ⊆ s.powerset) :
    F.card^42 * G.card^101 ≤ 2^(101*s.card) := by
  rcases F.eq_empty_or_nonempty with h₀|h₀
  · simp [h₀]
  rcases G.eq_empty_or_nonempty with h₁|h₁
  · simp [h₁]
  have ha := Nat.cast_pos (α := ℝ) |>.mpr h₀.card_pos
  have hb := Nat.cast_pos (α := ℝ) |>.mpr h₁.card_pos
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    ← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow]
  push_cast
  linarith only [corner_bound h h' hf hg h₀ h₁]


end TruthMines.Cancellative
