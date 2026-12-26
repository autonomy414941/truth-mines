module

public import TruthMines.Results.ThreeAdic.Statement
public import TruthMines.Results.ThreeAdic.Parity
public import TruthMines.Core.NumberTheory.TotallyPadic.Hensel
public import TruthMines.Core.NumberTheory.TotallyPadic.Local

/-!
# Adelic lower bound for an integral argument

For F of degree at most d and coefficient sum L (in absolute value),
the contribution at infinity is bounded by log L + 2d h(x). If F(x²)
is nonzero and divisible by 3^m at every embedding above 3, this
contribution must be at least m log 3.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ThreeAdic

open Core.NumberTheory.Arith Emb Core.NumberTheory.TotallyPadic Real TruthMines.Results.ThreeAdic.Dense
open scoped Classical



private lemma arch_bound (s : List ℤ) (x : A) (v : Emb A) (hv : v.base = none)
    (b : ℝ) (hb : 1 ≤ b) (hx : v.abv x ≤ b) (d : ℕ) (hd : s.length ≤ d+1) :
    v.abv (atPoint x s) ≤ mass s * b^d := by
  induction s generalizing d with
  | nil => simp [atPoint,mass]
  | cons a t ih =>
    rw [atPoint, mass, Nat.cast_add, add_mul]
    refine (v.abv.add_le ..).trans (add_le_add ?_ ?_)
    · rw [v.abv_intCast_of_base hv, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb)
    · rw [map_mul]
      cases d with
      | zero =>
        have ht : t = [] := by simpa using hd
        simp [ht,atPoint,mass]
      | succ d =>
        have hi := ih d (by simp at hd; omega)
        refine (mul_le_mul hx hi (v.abv.nonneg _) (by linarith)).trans_eq ?_
        ring

private lemma cost (x : A) : Budget (localHeight x) (height x) :=
  Budget.logsAff Set.finite_range_const

private lemma all_places {s : List ℤ} {x : A} (hx : IsIntegral ℤ x) (hs : 0 < mass s)
    (d : ℕ) (hd : s.length = d+1) (v : Emb A) :
    v.abv (atPoint (x^2) s) ≤ exp (v.arch (log (mass s)) + (2*d : ℝ) * localHeight x v) := by
  by_cases hv : v.base = none
  · have hb := one_le_exp ((cost x).nonneg v)
    have h : v.abv x ≤ exp (localHeight x v) := v.abv_le_exp_logsAff Set.finite_range_const ()
    refine (arch_bound s (x^2) v hv _ (one_le_pow₀ hb (n := 2)) ?_ d hd.le).trans_eq ?_
    · rw [map_pow]
      exact pow_le_pow_left₀ (v.abv.nonneg _) h _
    · rw [arch, ite_eq_left hv, exp_add, exp_log (by positivity), ← exp_nat_mul,
        ← exp_nat_mul]
      push_cast
      congr 2
      ring
  · refine ((Emb.isIntegral_iff _).mp (integral_atPoint (hx.pow 2) s) v hv).trans ?_
    rw [arch, ite_eq_right hv, zero_add]
    exact one_le_exp (mul_nonneg (by positivity) ((cost x).nonneg v))

lemma integral_image {x : A} (hp : x ∈ totallyPadic three) (hi : IsIntegral ℤ x)
    (σ : A →+* PadicAlgCl 3) : ∃ z : ℤ_[3], includeInt 3 z = σ x := by
  obtain ⟨u,hu⟩ := mem_totallyPadic.mp hp σ
  have hb : ‖σ x‖ ≤ 1 :=
    (Emb.isIntegral_iff _).mp hi ⟨some three,σ⟩ (by simp)
  have ht : ‖u‖ ≤ 1 := by rw [← norm_algebraMap' (PadicAlgCl 3), hu]; exact hb
  exact ⟨⟨u,ht⟩,hu⟩

private def charge (m : ℕ) (v : Emb A) := if v.base = some three then m * log 3 else 0

theorem height_lower {s : List ℤ} {x : A} (hi : IsIntegral ℤ x) (hs : 0 < mass s)
    (d : ℕ) (hd : s.length = d+1) (m : ℕ)
    (hn : atPoint (x^2) s ≠ 0)
    (hp : ∀ σ : A →+* PadicAlgCl 3, ‖σ (atPoint (x^2) s)‖ ≤ ((3:ℝ)^m)⁻¹) :
    m * log 3 ≤ log (mass s) + (2*d : ℝ) * height x := by
  have hb := ((Budget.arch (K := A) (log_nonneg (show 1 ≤ (mass s:ℝ) by exact_mod_cast hs))).add
    ((cost x).mul (show 0 ≤ (2*d : ℝ) by positivity))).sub_log (all_places hi hs d hd)
  have hc : light (charge m) := by
    refine light_of_supported (some three) |(m:ℝ)*log 3| ?_ (fun _ he ↦ ite_eq_right he)
    intro v
    unfold charge
    split <;> simp
    positivity
  have he : mean A (charge m) = m * log 3 := by
    rw [mean_eq_of_supported (f := charge m) (some three) (fun _ h ↦ ite_eq_right h)]
    simp [charge]
    exact localMean_const _
  refine he.symm.trans_le ((mean_mono hc hb.light ?_).trans hb.cost)
  intro v
  unfold charge
  split
  · rename_i hv
    obtain ⟨b, σ⟩ := v
    change b = some three at hv
    subst b
    rw [le_sub_comm]
    apply (log_le_iff_le_exp (AbsoluteValue.pos _ hn)).mpr
    refine (hp σ).trans ?_
    rw [exp_sub, exp_nat_mul, exp_log (by norm_num), inv_eq_one_div]
    refine div_le_div_of_nonneg_right (one_le_exp ?_) (by positivity)
    rw [arch, ite_eq_right (by simp), zero_add]
    exact mul_nonneg (by positivity) ((cost x).nonneg _)
  · exact hb.nonneg v

end TruthMines.Results.ThreeAdic
