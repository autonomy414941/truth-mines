module

public import TruthMines.Results.GraphMean.Model
public import TruthMines.Results.AverageTrace.Scales

/-!
# A common fourth-root scale for both directions
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

open Filter

structure Window (n s : ℕ) : Prop where
  large : 200 ≤ s
  lower : 4*s^4 ≤ n
  upper : n ≤ 64*s^4
  overhead : 2*(n:ℝ)^5 ≤ exp s

lemma window_eventually (N : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ s, Window n s ∧ N ≤ s := by
  have hu := (tendsto_exp_div_pow_atTop 20).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hu.eventually (eventually_ge_atTop (2*64^5)))
  filter_upwards [eventually_ge_atTop (4*(200+M+N)^4)] with n hn
  let s := Nat.sqrt (Nat.sqrt (n/4))
  have hs : 200+M+N ≤ s := by
    rw [show (200+M+N)^4 = ((200+M+N)*(200+M+N))*((200+M+N)*(200+M+N)) by ring,
      Nat.mul_comm 4] at hn
    exact Nat.le_sqrt.mpr (Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr hn))
  have hl : 4*s^4 ≤ n := by
    have hh : s*s*(s*s) ≤ n/4 :=
      (Nat.mul_le_mul (Nat.sqrt_le _) (Nat.sqrt_le _)).trans (Nat.sqrt_le _)
    rw [Nat.mul_comm,show s^4 = s*s*(s*s) by ring]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mp hh
  have hr : n ≤ 64*s^4 := by
    have hh : n/4 < (2*s)*(2*s)*((2*s)*(2*s)) := by
      rw [← Nat.sqrt_lt,← Nat.sqrt_lt]
      change s < 2*s
      omega
    rw [show 64*s^4 = 4*((2*s)*(2*s)*((2*s)*(2*s))) by ring]
    omega
  refine ⟨s,⟨by omega,hl,hr,?_⟩,by omega⟩
  have hsp : 0 < s := by omega
  have hh : (2*64^5:ℝ) ≤ exp s / (s:ℝ)^20 := hM s (by omega)
  calc
    _ ≤ 2*(64*(s:ℝ)^4)^5 := by
      gcongr
      exact_mod_cast hr
    _ = 2*64^5*(s:ℝ)^20 := by ring
    _ ≤ _ := (le_div_iff₀ (by positivity)).mp hh

namespace Window

variable (h : Window n s)
include h

lemma pos : 0 < s := by have := h.large; omega

lemma one : 1 ≤ (s:ℝ) := by exact_mod_cast h.pos

lemma sq : (s:ℝ) ≤ (s:ℝ)^2 := by nlinarith [h.one]

lemma npos : 0 < n := by have := h.pos; exact lt_of_lt_of_le (by positivity) h.lower

lemma upper_real : (n:ℝ) ≤ 64*(s:ℝ)^4 := by exact_mod_cast h.upper

lemma sqrt_bounds : (s:ℝ)^2 ≤ √(n:ℝ) ∧ √(n:ℝ) ≤ 8*(s:ℝ)^2 := by
  have hl : 4*(s:ℝ)^4 ≤ n := by exact_mod_cast h.lower
  constructor
  · rw [le_sqrt (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((s:ℝ)^2)]
  rw [sqrt_le_iff]
  exact ⟨by positivity,by linarith [h.upper_real]⟩

lemma square_le : (n:ℝ)^2 ≤ exp s := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast h.npos
  have hu := pow_le_pow_right₀ hn (by decide : 2 ≤ 5)
  linarith [h.overhead,sq_nonneg (n:ℝ)]

end Window

end

end TruthMines.Results.GraphMean
