module

public import TruthMines.MahlerCount.Quantitative
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Subexponential growth for bounded Mahler measure

For fixed `T ≥ 1` the number of degree-`d` integer polynomials of Mahler
measure at most `T` is at most `exp (ε d)` for every `ε > 0` and all
sufficiently large `d`. Multiplicities are allowed, as are both signs of the
leading coefficient and roots at zero.
-/

@[expose] public section

noncomputable section
namespace TruthMines.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


open Filter

private theorem room_eventually (C : ℝ) (hc : 0 < C) (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ⌈C * Real.log d⌉₊ ^ k ≤ d := by
  have hlog : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ha := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hlog).const_mul ((C+1)^k)
  have he := ha.eventually_lt_const (show (C+1)^k * 0 < 1 by simp)
  filter_upwards [he, hlog.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0]
      with d hd hl hd0
  have hd' : (0:ℝ) < d := by positivity
  change (C+1)^k * ((Real.log d)^k * Real.exp (-Real.log d)) < 1 at hd
  rw [Real.exp_neg, Real.exp_log hd', ← mul_assoc, ← div_eq_mul_inv,
    div_lt_one hd', ← mul_pow] at hd
  have hle : (⌈C*Real.log d⌉₊:ℝ) ≤ (C+1)*Real.log d := by
    have := Nat.ceil_lt_add_one (mul_nonneg hc.le (show 0 ≤ Real.log d by linarith))
    linarith
  exact_mod_cast (pow_le_pow_left₀ (by positivity) hle k).trans hd.le

private theorem rate {d N J : ℕ} {T ε : ℝ} (hJ : 0 < J)
    (hj : 352*Real.log T ≤ ε*J) (hn : 0 < N)
    (hs : 8816*Real.log d ≤ ε*N) (hl : 1 ≤ Real.log d) :
    176*d*Real.log T/J + 2204*(d/N)*(1+Real.log d) ≤ ε*d := by
  have ha : 176*d*Real.log T/J ≤ ε*d/2 := by
    rw [div_le_iff₀ (show (0:ℝ) < J by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) d)]
  have hb : 2204*((d:ℝ)/N)*(1+Real.log d) ≤ ε*d/2 := by
    have hh : 4408 * (1+Real.log d) ≤ ε*N := by linarith
    have hn' : 0 < (N:ℝ) := by positivity
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hn']
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) d)]
  linarith

/-- Subexponential counting at any fixed Mahler cap.
The family consists of *all* integer polynomials of exact degree `d`. -/
theorem subexponential (T : ℝ) (hT : 1 ≤ T) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, (family d T).Finite ∧
      ((family d T).ncard:ℝ) ≤ Real.exp (ε*d) := by
  obtain ⟨J,hj⟩ := exists_nat_gt (352*Real.log T/ε)
  have hj0 : (0:ℝ) < J := lt_of_le_of_lt
    (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hT)) he.le) hj
  have hj' : 0 < J := by exact_mod_cast hj0
  rw [div_lt_iff₀ he, mul_comm (J:ℝ)] at hj
  let C := 40 + 4*T^3 + 8816/ε
  have ht : 0 ≤ T^3 := pow_nonneg (zero_le_one.trans hT) _
  have he' : 0 < 8816/ε := by positivity
  have hc : 36 ≤ C := by unfold C; linarith
  have hc0 : 0 < C := by linarith
  have hlog : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [room_eventually C hc0 (9*2^J), hlog.eventually (eventually_ge_atTop 1)]
      with d hd hl
  let N := ⌈C*Real.log d⌉₊
  have hn : C*Real.log d ≤ (N:ℝ) := Nat.le_ceil _
  have hn' : C ≤ (N:ℝ) := (le_mul_of_one_le_right hc0.le hl).trans hn
  have hs : 36*Real.log d ≤ N := (mul_le_mul_of_nonneg_right hc (by linarith)).trans hn
  have hw : Window d N J T :=
    ⟨hT, hj', by exact_mod_cast (by linarith : (10:ℝ) ≤ N), hd, by
      unfold C at hn'; linarith, hs⟩
  have hε : 8816*Real.log d ≤ ε*N := by
    have hh : 8816/ε ≤ C := by unfold C; linarith
    have hr := (mul_le_mul_of_nonneg_right hh (show 0 ≤ Real.log d by linarith)).trans hn
    rw [div_mul_eq_mul_div, div_le_iff₀ he, mul_comm (N:ℝ)] at hr
    exact hr
  obtain ⟨hf,hh⟩ := quantitative hw
  exact ⟨hf, hh.trans (Real.exp_le_exp.mpr (rate hj' hj.le hw.pos hε hl))⟩

/-- Nonzero integer polynomials of degree *at most* `d` under the same bound. -/
def upTo (d : ℕ) (T : ℝ) : Set (Polynomial ℤ) :=
  {p | p ≠ 0 ∧ p.natDegree ≤ d ∧ (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ T}

private theorem padding {d : ℕ} {T : ℝ} (hf : (family d T).Finite) :
    (upTo d T).Finite ∧ (upTo d T).ncard ≤ (d+1)*(family d T).ncard := by
  let f (p : Polynomial ℤ) := (p.natDegree, p * Polynomial.X^(d-p.natDegree))
  have hm : Set.MapsTo f (upTo d T) ((↑(range (d+1)) : Set ℕ) ×ˢ family d T) := by
    rintro p ⟨hp, hd, ht⟩
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le hd), ?_, ?_⟩
    · simp only [f, Polynomial.natDegree_mul hp (pow_ne_zero _ Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow, Nat.add_sub_of_le hd]
    · have hX (k : ℕ) : ((Polynomial.X : Polynomial ℂ)^k).mahlerMeasure = 1 := by
        have h1 : (Polynomial.X : Polynomial ℂ).mahlerMeasure = 1 := by
          simpa using Polynomial.mahlerMeasure_X_sub_C 0
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, Polynomial.mahlerMeasure_mul, h1, ih, one_mul]
      simpa only [f, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.mahlerMeasure_mul, hX, mul_one] using ht
  have hi : Set.InjOn f (upTo d T) := by
    intro p _ q _ he
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨h,hh⟩ := he
    rw [h] at hh
    exact mul_right_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hh
  have hfin := (range (d+1)).finite_toSet.prod hf
  have hcard := Set.ncard_le_ncard_of_injOn f (fun _ hx => hm hx) hi hfin
  exact ⟨Set.Finite.of_injOn hm hi hfin, by
    rwa [Set.ncard_prod, Set.ncard_coe_finset, card_range] at hcard⟩

/-- The subexponential estimate in the degree-at-most convention. -/
theorem subexponential_upTo (T : ℝ) (hT : 1 ≤ T) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, (upTo d T).Finite ∧
      ((upTo d T).ncard:ℝ) ≤ Real.exp (ε*d) := by
  filter_upwards [subexponential T hT (ε/2) (by positivity),
    room_eventually (4/ε) (by positivity) 1, eventually_ge_atTop 2] with d hd hr hd2
  obtain ⟨hf,hh⟩ := padding hd.1
  refine ⟨hf, ?_⟩
  rw [pow_one, Nat.ceil_le, div_mul_eq_mul_div, div_le_iff₀ he] at hr
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hc : ((d+1:ℕ):ℝ) ≤ Real.exp (ε/2*d) := by
    calc
      _ ≤ (d:ℝ)^2 := by exact_mod_cast (show d+1 ≤ d^2 by nlinarith)
      _ = Real.exp (↑(2:ℕ)*Real.log d) := by rw [Real.exp_nat_mul, Real.exp_log hp]
      _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith)
  apply (Nat.cast_le.mpr hh).trans
  rw [Nat.cast_mul]
  exact (mul_le_mul hc hd.2 (by positivity) (by positivity)).trans (le_of_eq (by
    rw [← Real.exp_add]; congr 1; ring))

end TruthMines.MahlerCount
