module

public import TruthMines.Results.SidonNoise.Blocks

/-!
# Interpolation of two additive noise bounds at arbitrary proportions
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonNoise

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory Filter
open TruthMines.Core.InformationTheory.Law (variance)

/-- Natural logarithmic rate, with one threshold for all codes at each length. -/
def RateLE (q : ℕ) (R : ℝ) : Prop :=
  ∀ r : ℝ, R < r → ∀ᶠ n : ℕ in atTop, ∀ C : Finset (Word q n), Sidon C →
    (C.card : ℝ) ≤ exp (n*r)

private theorem small_error (V B : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, B + √(n * V) ≤ n * a := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 * B / a)), tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4 * V / a ^ 2))] with n hn hm
  have hn' := (div_le_iff₀ ha).mp hn
  have hm' := (div_le_iff₀ (sq_pos_of_pos ha)).mp hm
  have he : √(n * V) ≤ n * a / 2 := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α := ℝ) n)]⟩
  linarith

private theorem round_blocks {a x y b : ℝ} {n m : ℕ}
    (h : a*x + (1-a)*y ≤ b) (h1 : n ≤ ((n:ℝ)+m)*a) (h2 : ((n:ℝ)+m)*a ≤ n+1) :
    (n:ℝ)*x + m*y ≤ (n+m)*b + |x-y| := by
  have he := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)+m)
  rcases le_total x y with hxy|hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hxy)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hxy)]

private theorem split_length {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (N : ℕ) :
    ∃ n m : ℕ, N = n+m ∧ n ≤ ((n:ℝ)+m)*a ∧ ((n:ℝ)+m)*a ≤ n+1 := by
  let k := ⌊N*a⌋₊
  have hl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) ha)
  have he : k ≤ N := Nat.cast_le.mp (hl.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) N]))
  refine ⟨k,N-k,(Nat.add_sub_of_le he).symm,?_⟩
  rw [← Nat.cast_add, Nat.add_sub_of_le he]
  exact ⟨hl, (Nat.lt_floor_add_one _).le⟩

private theorem variance_bound (n m : ℕ) (P Q : ℝ) :
    √((n:ℝ)*P + m*Q) ≤ √(((n:ℝ)+m) * (|P|+|Q|)) := by
  apply sqrt_le_sqrt
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((le_abs_self P).trans (le_add_of_nonneg_right (abs_nonneg Q))) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left ((le_abs_self Q).trans
      (le_add_of_nonneg_left (abs_nonneg P))) (Nat.cast_nonneg _))

variable {q L M : ℕ} {Z W : Type} [Fintype Z] [Fintype W]
  {s : Shifts q L Z} {t : Shifts q M W} {p : Law Z} {r : Law W}
  {u v : ℕ → ℝ} {U V R a : ℝ}

theorem mix_bound (hp : ∀ i, 0 < p.w i) (hr : ∀ i, 0 < r.w i)
    (hu : Budget s p u U) (hv : Budget t r v V) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hc : a * log U + (1-a) * log V ≤ 2 * R)
    (hd : a * p.entropy + (1-a) * r.entropy ≥ R) : RateLE q R := by
  intro b hb
  have h2 : a * (log U - p.entropy) + (1-a) * (log V - r.entropy) ≤ R := by
    linarith
  let X := |log U - log V|
  let Y := |(log U - p.entropy) - (log V - r.entropy)|
  filter_upwards [small_error (|variance p|+|variance r|) (X + Y + log 2)
    (sub_pos.mpr hb)] with N he
  obtain ⟨n,m,rfl,h1,h3⟩ := split_length ha ha' N
  intro C hC
  rcases C.eq_empty_or_nonempty with h|h
  · subst C
    simpa using (exp_pos (((n+m:ℕ):ℝ)*b)).le
  have hvar := variance_bound n m (variance p) (variance r)
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr h))).mp
  have hX : 0 ≤ X := abs_nonneg _
  have hY : 0 ≤ Y := abs_nonneg _
  have hn := mul_le_mul_of_nonneg_left hb.le (by positivity : 0 ≤ (n:ℝ)+m)
  rw [Nat.cast_add] at he ⊢
  rcases min_le_iff.mp (block_bound hu hv hp hr hC h) with h'|h'
  · have hh : (n:ℝ)*log U + m*log V ≤ (n+m)*(2*R) + X := round_blocks hc h1 h3
    linarith
  · have hh : (n:ℝ)*(log U - p.entropy) + m*(log V - r.entropy) ≤
        (n+m)*R + Y := round_blocks h2 h1 h3
    linarith

end TruthMines.Results.SidonNoise
