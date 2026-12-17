module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TruthMines.Core.NumberTheory.ABC.Main

/-!
# Archimedean separation of two valuations

We use OpenAI/math, Family 383, through the in-repository proof of
`ABC.abc.variants.lt_constant_mul`. Removing a common divisor costs
nothing here because that divisor also divides the small difference.
The application will take the two supported powers to be 2ᵐ and 3ˢ.
-/

@[expose] public section

noncomputable section

namespace TruthMines.CollatzNonDescent

open Real UniqueFactorizationMonoid
open TruthMines.Core.NumberTheory

private theorem pairwise_add {a b : ℕ} (h : Nat.Coprime a b) :
    ({a,b,a+b} : Set ℕ).Pairwise Nat.Coprime := by
  have ha := Nat.coprime_self_add_right.mpr h
  have hb := Nat.coprime_add_self_right.mpr h.symm
  intro x hx y hy hne
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | exact h | exact h.symm | exact ha | exact ha.symm | exact hb | exact hb.symm |
      exact (hne rfl).elim

private theorem radical_gap (e : ℝ) (he : 0 < e) :
    ∃ K : ℝ, 0 < K ∧ ∀ x d : ℕ, 0 < x → 0 < d →
      (x : ℝ) + d ≤ K * (((radical x : ℕ) : ℝ) * radical (x+d) * d) ^ (1+e) := by
  obtain ⟨K,hK⟩ := ABC.abc.variants.lt_constant_mul e he
  let L := max K 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine ⟨L,hL,?_⟩
  intro x d hx hd
  let g := Nat.gcd x d
  let a := x/g
  let b := d/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hx
  have gx : g ∣ x := Nat.gcd_dvd_left ..
  have gd : g ∣ d := Nat.gcd_dvd_right ..
  have ga : g*a = x := Nat.mul_div_cancel' gx
  have gb : g*b = d := Nat.mul_div_cancel' gd
  have gc : g*(a+b) = x+d := by rw [mul_add,ga,gb]
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hx gx) hg
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hd gd) hg
  have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have hm := hK a b (a+b) ha hb (by positivity) (pairwise_add hab) rfl
  rw [ABC.radical_eq] at hm
  have hr : radical (a*b*(a+b)) ∣ radical x * radical (x+d) * b := by
    rw [mul_right_comm (radical x)]
    exact radical_mul_dvd.trans (mul_dvd_mul
      (radical_mul_dvd.trans (mul_dvd_mul (radical_dvd_radical
        (Nat.div_dvd_of_dvd gx) hx.ne') radical_dvd_self))
      (radical_dvd_radical (show a+b ∣ x+d from ⟨g,by rw [mul_comm, gc]⟩)
        (by positivity)))
  have hr' : ((radical (a*b*(a+b)) : ℕ) : ℝ) ≤ ((radical x : ℕ) : ℝ)*radical (x+d)*b := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.radical_pos _)
      (Nat.radical_pos _)) hb) hr
  have hg' : 1 ≤ (g : ℝ) := by exact_mod_cast hg
  calc
    _ = (g : ℝ)*((a+b : ℕ) : ℝ) := by exact_mod_cast gc.symm
    _ ≤ (g : ℝ)^(1+e) * (L * (((radical x : ℕ) : ℝ)*radical (x+d)*b)^(1+e)) := by
      exact mul_le_mul (self_le_rpow_of_one_le hg' (by linarith))
        (hm.le.trans (mul_le_mul (le_max_left ..) (rpow_le_rpow (by positivity)
          hr' (by positivity)) (by positivity) hL.le)) (by positivity) (by positivity)
    _ = _ := by
      have hh : ((radical x : ℕ) : ℝ)*radical (x+d)*d =
          g*(((radical x : ℕ) : ℝ)*radical (x+d)*b) := by
        have hgb : (g : ℝ)*b = d := by exact_mod_cast gb
        rw [← hgb]
        ring
      rw [hh,mul_rpow (x := (g : ℝ)) (by positivity) (by positivity)]
      ring

private theorem radical_power_bound (p n a : ℕ) (hp : 0 < p) (ha : 0 < a) :
    ((radical (p^n*a) : ℕ) : ℝ) ≤ (p : ℝ)*a := by
  exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hp ha)
    (radical_mul_dvd.trans (mul_dvd_mul ((radical_pow_dvd (n := n)).trans radical_dvd_self)
      radical_dvd_self))

/-- The factor `a` on the dyadic side is charged only at rate `e`. -/
theorem two_place_gap (e : ℝ) (he : 0 < e) :
    ∃ K : ℝ, ∀ m s a b : ℕ, ∀ E : ℝ, 0 < a → 0 < b → 0 < E →
      2^m*a ≠ 3^s*b →
      (2:ℝ)^m*a ≤ 3^s*b + E → (3:ℝ)^s*b ≤ 2^m*a + E →
      m * log 2 ≤ K + e * log a + (1+e)*(log 6 + log b + log E) := by
  obtain ⟨K,hK,h⟩ := radical_gap _ he
  refine ⟨log K,?_⟩
  intro m s a b E ha hb hE hne hxy hyx
  let x := 2^m*a
  let y := 3^s*b
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hxy' : (x : ℝ) ≤ y + E := by unfold x y; push_cast; exact hxy
  have hyx' : (y : ℝ) ≤ x + E := by unfold x y; push_cast; exact hyx
  have gap : (x : ℝ) ≤ K * (((radical x : ℕ) : ℝ)*radical y*E)^(1+e) := by
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · obtain ⟨d,hd,hy'⟩ := exists_pos_add_of_lt (show x < y from hlt)
      have hd' : (d : ℝ) ≤ E := by rw [← hy',Nat.cast_add] at hyx'; linarith
      rw [← hy']
      exact (le_add_of_nonneg_right (by positivity)).trans ((h x d hx hd).trans
        (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hd' (by positivity)) (by positivity)) hK.le))
    · obtain ⟨d,hd,hx'⟩ := exists_pos_add_of_lt (show y < x from hlt)
      have hd' : (d : ℝ) ≤ E := by rw [← hx',Nat.cast_add] at hxy'; linarith
      rw [← hx',Nat.cast_add,mul_comm ((radical (y+d) : ℕ) : ℝ)]
      exact (h y d hy hd).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hd' (by positivity)) (by positivity)) hK.le)
  have hc : (x : ℝ) ≤ K * ((a : ℝ)*(6*b*E))^(1+e) := by
    refine gap.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) ?_
      (by positivity)) hK.le)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul
      (radical_power_bound 2 m a (by decide) ha)
      (radical_power_bound 3 s b (by decide) hb) (by positivity) (by positivity)) hE.le).trans_eq ?_
    push_cast
    ring
  have hl := log_le_log (by positivity : 0 < (x : ℝ)) hc
  unfold x at hl
  push_cast at hl
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul hK.ne' (by positivity),
    log_rpow (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) hE.ne',log_mul (by positivity) (by positivity)] at hl
  linarith only [hl]

end TruthMines.CollatzNonDescent
