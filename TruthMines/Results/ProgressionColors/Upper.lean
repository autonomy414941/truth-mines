module

public import TruthMines.Results.ProgressionColors.Construction
public import TruthMines.Results.ProgressionColors.Cost
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A log-palette exponent of 32/43 for Erdős problem 160 -/

@[expose] public section

namespace TruthMines.Results.ProgressionColors

open Filter Real

variable {j t k m n D q p e r l N : ℕ}

private theorem Shell.capacity (h : Shell j t k m n D q p) (he : t^e ≤ D*k) :
    ((4:ℝ)^e)^j ≤ log ((q^D : ℕ) : ℝ) := by
  have hq : (4:ℝ)^k ≤ q := by exact_mod_cast h.base.2.1
  have hk : (k:ℝ) ≤ log q := by
    apply le_trans _ (log_le_log (by positivity) hq)
    rw [log_pow]
    exact le_mul_of_one_le_right (by positivity) log_four_bounds.1
  rw [Nat.cast_pow,log_pow,←pow_mul,mul_comm e j,pow_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg D))
  rw [h.ht] at he
  exact_mod_cast he

theorem Shell.interval (h : Shell j t k m n D q p) {β : Type} [Fintype β]
    (hN : 0 < N) (hL : log N < ((4:ℝ)^e)^j) (he : t^e ≤ D*k)
    (hc : 288^D * (D*q^2+1) * Fintype.card β ≤ 2^(10^30*t^r*j^l))
    (hcol : ∃ g : (Fin D → Fin q) → β, AvoidsNested g) :
    ∃ K : ℕ, (K:ℝ) ≤ exp (10^30*((4:ℝ)^j)^r*(j:ℝ)^l) ∧
      ∃ f : ℕ → Fin K, ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3*d ≤ N →
        3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset (Fin K)).card := by
  have hq : 0 < q := by rw [h.hq]; omega
  have hN' : N ≤ q^D := by
    have := (log_lt_log_iff (by positivity) (by positivity)).mp (hL.trans_le (h.capacity he))
    exact_mod_cast this.le
  obtain ⟨g,hg⟩ := hcol
  obtain ⟨f,hf⟩ := digitColoring g hg h.base.1
  refine ⟨_,?_,f,fun x y hx hy hx' => hf x y hx hy (hx'.trans hN')⟩
  apply (Nat.cast_le (α:=ℝ) |>.mpr hc).trans
  rw [Nat.cast_pow, Nat.cast_ofNat]
  apply (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) _).trans
  rw [←exp_nat_mul,mul_one,h.ht]
  push_cast
  norm_num

/-- Interpolate the interval bound from a geometric sequence of capacities. -/
theorem interpolate {e r l : ℕ} (he : 0 < e)
    (build : ∀ {j N : ℕ}, 1 ≤ j → 0 < N → log N < ((4:ℝ)^e)^j →
      ∃ K : ℕ, (K:ℝ) ≤ exp (10^30*((4:ℝ)^j)^r*(j:ℝ)^l) ∧
        ∃ f : ℕ → Fin K, ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3*d ≤ N →
          3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset (Fin K)).card) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ K : ℕ,
      (K : ℝ) ≤ exp (C * log (N:ℝ) ^ ((r:ℝ)/e) * log (log (N:ℝ)) ^ l) ∧
      ∃ f : ℕ → Fin K, ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3*d ≤ N →
        3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset (Fin K)).card := by
  refine ⟨10^30*4^r*2^l, by positivity, ?_⟩
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (exp ((4:ℝ)^e))
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have h₁ : exp ((4:ℝ)^e) < N := h₀.trans_le (by exact_mod_cast hN)
  have hNpos := (exp_pos _).trans h₁
  have h₂ : (4:ℝ)^e < log N := (lt_log_iff_exp_lt hNpos).mpr h₁
  have h₃ : (1:ℝ) < 4^e := one_lt_pow₀ (by norm_num) he.ne'
  obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near (h₃.trans h₂).le h₃
  have hj : 1 ≤ j := by
    by_contra! h
    rw [show j = 0 by omega, zero_add,pow_one] at hhi
    exact h₂.not_ge hhi.le
  obtain ⟨K,hK,hf⟩ := build (by omega : 1 ≤ j+1) (by exact_mod_cast hNpos) hhi
  refine ⟨K,hK.trans (exp_le_exp.mpr ?_),hf⟩
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjL : (j:ℝ) ≤ log (log N) := by
    apply le_trans _ (log_le_log (by positivity) hlo)
    rw [log_pow,log_pow]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast he) log_four_bounds.1)
  rw [←pow_mul,mul_comm e j,pow_mul] at hlo
  have ht := rpow_le_rpow (by positivity) hlo (by positivity : (0:ℝ) ≤ (r:ℝ)/e)
  rw [←rpow_natCast_mul (by positivity), show (e:ℝ)*((r:ℝ)/e) = (r:ℝ) by field_simp,
    rpow_natCast] at ht
  have hj₂ : ((↑(j+1:ℕ):ℝ))^l ≤ (2*log (log N))^l :=
    pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
  rw [pow_succ (4:ℝ) j, mul_pow]
  calc
    _ ≤ 10^30*(log (N:ℝ) ^ ((r:ℝ)/e)*4^r)*(2*log (log N))^l := by gcongr
    _ = _ := by rw [mul_pow]; ring

set_option synthInstance.maxSize 1024 in
/-- An upper bound for the minimum number of colors forcing three distinct
colors on every proper four-term arithmetic progression in [1,N]. -/
theorem upper_aux :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ K : ℕ,
      (K : ℝ) ≤ exp (C * log (N:ℝ) ^ (32/43:ℝ) * log (log (N:ℝ)) ^ 2) ∧
      ∃ f : ℕ → Fin K, ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3*d ≤ N →
        3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset (Fin K)).card := by
  apply interpolate (e:=43) (r:=32) (l:=2) (by decide)
  intro j N hj hN hL
  obtain ⟨t,k,m,n,D,q,p,a,b,d,h⟩ :
      ∃ t k m n D q p a b d, Params j t k m n D q p a b d :=
    ⟨_,_,_,_,_,_,_,_,_,_,hj,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have he : t^43 ≤ D*k := by
    rw [h.hD, h.hm, h.hn, h.hk, show t^10*(10^8*(t^11)^2)*t^11 = 10^8*t^43 by ring]
    exact Nat.le_mul_of_pos_left _ (by norm_num)
  exact h.shell.interval hN hL he h.cost h.coloring

end TruthMines.Results.ProgressionColors
