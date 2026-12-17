module

public import TruthMines.CollatzNonDescent.Orbit
import TruthMines.CollatzNonDescent.Radical

/-!
# Uniqueness of collision shifts

Consider two endpoint collisions at the same odd count. If their
starting differences agree modulo 2ʳ, take the difference of the two
differences. It is convenient to formulate this with two sums of
nonnegative integers. This is the separation step in the approach of
Nashida and Hughes. Here the two-place bound comes from arithmetic
tensor geometry.
-/

@[expose] public section

noncomputable section

namespace TruthMines.CollatzNonDescent

open Real

/-- A start sum and its corresponding endpoint sum. -/
structure Fits (k s n y : ℕ) : Prop where
  size : n ≤ 2*2^k
  low : 3^s * n ≤ 2^k * y
  high : 2^k * y ≤ 3^s * (n + 2*k)

def Rigid (r b c s : ℕ) : Prop :=
  ∀ n n' y y' : ℕ, Fits (r+b) s n y → Fits (r+b) s n' y' →
    n ≡ n' [MOD 2^r] → y ≡ y' [MOD 2^c] → n = n'

private theorem wrap {r b c s n n' y y' : ℕ}
    (h : Fits (r+b) s n y) (h' : Fits (r+b) s n' y')
    (hi : n ≡ n' [MOD 2^r]) (ho : y ≡ y' [MOD 2^c]) (hlt : n < n')
    (hr : 2*(r+b) < 2^r) :
    ∃ a t : ℕ, 0 < a ∧ 0 < t ∧ a ≤ 3^(s+1) ∧ t ≤ 2^(b+1) ∧
      2^r*(2^(b+c)*a) ≤ 2^r*(3^s*t) + 3^s*(2*(r+b)) ∧
      2^r*(3^s*t) ≤ 2^r*(2^(b+c)*a) + 3^s*(2*(r+b)) := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hi
  have hn : n' = n + 2^r*t := by omega
  have ht₀ : 0 < t := by by_contra! hh; simp [show t = 0 by omega] at hn; omega
  have hns : n + 2*(r+b) < n' := by
    have := Nat.le_mul_of_pos_right (2^r) ht₀
    omega
  have hy : y < y' := Nat.lt_of_mul_lt_mul_left
    (h.high.trans_lt ((Nat.mul_lt_mul_of_pos_left hns (by positivity)).trans_le h'.low))
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' hy.le).mp ho
  have hy' : y' = y + 2^c*a := by omega
  have ha₀ : 0 < a := by by_contra! hh; simp [show a = 0 by omega] at hy'; omega
  refine ⟨a,t,ha₀,ht₀,?_,?_,?_,?_⟩
  · have hsize : n' + 2*(r+b) ≤ 3*2^(r+b) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right r b)
      have := h'.size
      omega
    calc
      a ≤ 2^c*a := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ y' := by omega
      _ ≤ 3^(s+1) := by
        apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(r+b))
        refine h'.high.trans ((Nat.mul_le_mul_left _ hsize).trans_eq ?_)
        rw [pow_succ]
        ring
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^r)
    calc
      _ ≤ n' := by omega
      _ ≤ _ := h'.size
      _ = _ := by rw [pow_add,pow_succ]; ring
  · have hh := h'.high
    rw [hn,hy'] at hh
    simp only [pow_add] at hh ⊢
    have hl := h.low
    rw [pow_add] at hl
    linarith only [hh,hl]
  · have hh := h'.low
    rw [hn,hy'] at hh
    simp only [pow_add] at hh ⊢
    have hl := h.high
    rw [pow_add] at hl
    linarith only [hh,hl]

private theorem no_exact {b c s a t : ℕ} (hc : 2 ≤ c) (ht : 0 < t) (ht' : t ≤ 2^(b+1)) :
    2^(b+c)*a ≠ 3^s*t := by
  intro he
  have hp := ((show Nat.Coprime 2 3 by decide).pow_left (b+c)).pow_right s
  have hd : 2^(b+c) ∣ t := hp.dvd_of_dvd_mul_left ⟨a,he.symm⟩
  exact (not_lt_of_ge ((Nat.le_of_dvd ht hd).trans ht'))
    (Nat.pow_lt_pow_right (by decide) (by omega))

/-- The window length needs only logarithmic overhead and a small
linear slack above the valuation threshold. -/
theorem rigid_windows :
    ∃ D : ℝ, ∀ r b c s : ℕ, 0 < r+b → 2*(r+b) < 2^r → 2 ≤ c → s ≤ r+b →
      s * log 3 + 0.00001*((r:ℝ)+b) + 2*log (2*((r:ℝ)+b)) + D ≤
        ((r:ℝ)+c) * log 2 → Rigid r b c s := by
  obtain ⟨K,hK⟩ := two_place_gap 0.000001 (by norm_num)
  refine ⟨K+20,?_⟩
  intro r b c s hk hr hc hs hroom
  have hk' : (1:ℝ) ≤ (r:ℝ)+b := by exact_mod_cast hk
  let E := (3:ℝ)^s * (2*((r:ℝ)+b)) / 2^r
  have hE : 0 < E := by
    have : 0 < (r:ℝ)+b := by linarith
    unfold E
    positivity
  suffices hh : ∀ n n' y y', Fits (r+b) s n y → Fits (r+b) s n' y' →
      n ≡ n' [MOD 2^r] → y ≡ y' [MOD 2^c] → n < n' → False by
    intro n n' y y' h h' hi ho
    exact le_antisymm (le_of_not_gt (hh n' n y' y h' h hi.symm ho.symm))
      (le_of_not_gt (hh n n' y y' h h' hi ho))
  intro n n' y y' h h' hi ho hn
  obtain ⟨a,t,ha,ht,ha',ht',h₁,h₂⟩ := wrap h h' hi ho hn hr
  have scale (x y : ℕ) (h : 2^r*x ≤ 2^r*y + 3^s*(2*(r+b))) :
      (x : ℝ) ≤ (y : ℝ) + E := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^r)
    rw [mul_add,show (2:ℝ)^r * E = _ from mul_div_cancel₀ _ (by positivity : (2:ℝ)^r ≠ 0)]
    exact_mod_cast h
  have h₃ := scale _ _ h₁
  have h₄ := scale _ _ h₂
  push_cast at h₃ h₄
  have hgap := hK (b+c) s a t E ha ht hE (no_exact hc ht ht') h₃ h₄
  have la := log_le_log (by positivity : 0 < (a:ℝ))
    (show (a:ℝ) ≤ 3^(s+1) by exact_mod_cast ha')
  have lt := log_le_log (by positivity : 0 < (t:ℝ))
    (show (t:ℝ) ≤ 2^(b+1) by exact_mod_cast ht')
  rw [log_pow] at la lt
  have hpos : (0:ℝ) < (r:ℝ)+b := by linarith
  unfold E at hgap
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow] at hgap
  push_cast at hgap la lt
  have h₅ : (s:ℝ) ≤ (r:ℝ)+b := by exact_mod_cast hs
  have h₂' := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₃' := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  linarith only [hgap,hroom,la,lt,log_nonneg (by linarith : (1:ℝ) ≤ 2*((r:ℝ)+b)),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6),h₂',h₃',
    mul_le_mul_of_nonneg_left h₃' (Nat.cast_nonneg (α := ℝ) s),
    mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg (α := ℝ) b),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)),h₅,
    Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) b]

end TruthMines.CollatzNonDescent
