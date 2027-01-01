module

public import TruthMines.Results.FractionalSpectrum.Balance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In every conversion, even allowing joined copies on both sides,
the ratio of input to output multiplicities is exponentially small. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel
namespace TruthMines.Results.FractionalSpectrum

open TruthMines.Core.Combinatorics.GraphSpectrum

variable {d n a b q m : ℕ} {u r : ℝ} {f : Input d a n → Output d b n}

theorem ratio_bound (hd : Large d q) (h : Choice d m u r)
    (ha : 0 < a) (hb : 0 < b) (hf : Reflects f) :
    a/(b : ℝ) ≤ r^n * (3 + b/(a : ℝ)) := by
  have v := vol_pos hd.pos ha n
  have w := rate_pos hd.pos
  have x : total (inputTerm f u) / inRate d u ^ n ≤ vol d a n :=
    (div_le_iff₀ (pow_pos (inRate_pos hd.pos h.u_pos) n)).mpr
      (input_bound hd.pos hf h.lower (by linarith [h.upper,beta_ub]))
  have y : total (sample f (beta/u)) / outRate d u ^ n ≤ vol d a n :=
    (div_le_iff₀ (pow_pos (outRate_pos hd.pos h.u_pos) n)).mpr
      (output_bound hd.three hf h.output_low h.output_high)
  have z : total (tokenTerm f) / tokenRate d ^ n ≤ (1+b/(a : ℝ))*vol d a n :=
    (div_le_iff₀ (pow_pos (tokenRate_pos hd.pos) n)).mpr (token_bound hd ha hf)
  have p := (sample_lower hd.pos hb f).trans (combined_bound hd.pos h f)
  have h₁ := p.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add x y) z)
    (pow_nonneg (mul_pos h.pos w).le n))
  apply (mul_le_mul_iff_left₀ (mul_pos v (pow_pos w n))).mp
  rw [← mul_assoc]
  refine h₁.trans (le_of_eq ?_)
  rw [mul_pow]
  ring

theorem conversion_bound (hd : Large d q) (h : Choice d m u r) (ha : 0 < a) (hab : a ≤ b)
    (p : ((Graph.clique a).prod ((source d).power n)).Maps
      ((Graph.clique b).prod ((target d).power n))) :
    (a : ℝ)^2 ≤ 4 * (b : ℝ)^2 * r^n := by
  have hb := ha.trans_le hab
  obtain ⟨f,hf⟩ := reflects_of_maps p
  have e := ratio_bound hd h ha hb hf
  have hp : (0 : ℝ) < a := by exact_mod_cast ha
  have hq : (0 : ℝ) < b := by exact_mod_cast hb
  have h₁ : 1 ≤ b/(a : ℝ) := by
    rw [le_div_iff₀ hp,one_mul]
    exact_mod_cast hab
  have h₂ : (a : ℝ)/b ≤ r^n * (4*(b/(a : ℝ))) :=
    e.trans (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg h.pos.le _))
  field_simp at h₂
  nlinarith

theorem exponential_obstruction (hd : Large d q) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ n a b : ℕ, 0 < a → a ≤ b →
      ((Graph.clique a).prod ((source d).power n)).Maps
        ((Graph.clique b).prod ((target d).power n)) →
          (a : ℝ)^2 ≤ 4 * (b : ℝ)^2 * r^n := by
  obtain ⟨m,u,r,h⟩ := choose hd.pos
  exact ⟨r,h.pos,h.lt,fun _ _ _ => conversion_bound hd h⟩

private theorem scale {r : ℝ} (hr' : r < 1) :
    ∃ c : ℕ, 0 < c ∧ r * (((c : ℝ)+1)/c)^4 < 1 := by
  obtain ⟨s,hs,hs₁,hs₂⟩ := exists_pow_btwn (show 4 ≠ 0 by decide) hr' zero_lt_one
  have h : s < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by simpa using hs₂)
  obtain ⟨c,hc⟩ := exists_nat_gt (s/(1-s))
  have p : 0 < (c : ℝ) := (div_pos hs (by linarith : 0 < 1-s)).trans hc
  refine ⟨c, Nat.cast_pos.mp p, ?_⟩
  have e : s * (((c : ℝ)+1)/c) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ p]
    rw [div_lt_iff₀ (by linarith : 0 < 1-s)] at hc
    linarith
  have w := pow_le_one₀ (by positivity) e (n := 4)
  rw [mul_pow] at w
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hs₁ (by positivity)) w

theorem barrier (hd : Large d q) :
    ∃ c : ℕ, 0 < c ∧ ∀ B : ℕ, ¬∀ n : ℕ,
      ((Graph.clique ((c*c)^n)).prod ((source d).power n)).Maps
        ((Graph.clique (B*((c+1)*(c+1))^n)).prod ((target d).power n)) := by
  obtain ⟨r,_,hr',h⟩ := exponential_obstruction hd
  obtain ⟨c,hc,hc'⟩ := scale hr'
  refine ⟨c,hc,fun B hp => ?_⟩
  have hb : 0 < B := by
    obtain ⟨f,_⟩ := reflects_of_maps (hp 0)
    have h₀ := (f (⟨0,by simp⟩, Fin.elim0)).1.isLt
    simp at h₀
    omega
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < 1 / (4*(B : ℝ)^2)) hc'
  have hab : (c*c)^n ≤ B*((c+1)*(c+1))^n := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ hb)
    gcongr <;> omega
  have w := h n _ _ (by positivity) hab (hp n)
  push_cast at w
  rw [lt_div_iff₀ (by positivity)] at hn
  have he : (((c : ℝ)*c)^n)^2 * ((r*((c+1 : ℝ)/c)^4)^n * (4*(B : ℝ)^2)) =
      4*((B : ℝ)*((c+1)*(c+1))^n)^2 * r^n := by
    generalize (c+1 : ℝ) = v
    simp only [mul_pow,div_pow]
    field_simp
    ring
  exact (not_lt_of_ge w) (he ▸ (mul_lt_of_lt_one_right (by positivity) hn))

end TruthMines.Results.FractionalSpectrum
