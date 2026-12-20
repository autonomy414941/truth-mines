module

public import TruthMines.PrimeProgressionUnion.Incidences
public import TruthMines.Core.NumberTheory.Arith.Prime.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A power improvement for Green's problem 43
-/

@[expose] public noncomputable section

open Filter Finset
open scoped Classical

namespace PrimeProgressionUnion

/-- The union in [1,N] of one arbitrary residue class for each prime
in the half-open interval [N^0.51, 2 N^0.51). -/
def covered (N : ℕ) (a : ℕ → ℤ) : Finset ℤ :=
  (Icc (1 : ℤ) N).filter fun n => ∃ p : ℕ, p.Prime ∧
    (N : ℝ) ^ (0.51 : ℝ) ≤ p ∧ (p : ℝ) < 2 * (N : ℝ) ^ (0.51 : ℝ) ∧ (p : ℤ) ∣ n - a p

open Chebyshev Real TruthMines.Core.NumberTheory.Arith.Prime

private def interval (u : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊1.5 * u⌋₊ \ Nat.primesLE ⌊u⌋₊

private theorem mem_interval {p : ℕ} {u : ℝ} (hu : 0 ≤ u) (hp : p ∈ interval u) :
    p.Prime ∧ u < p ∧ (p : ℝ) ≤ 1.5 * u := by
  obtain ⟨hl,hh⟩ := mem_sdiff.mp hp
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hl
  refine ⟨hpr, lt_of_not_ge (fun h => hh ?_), (Nat.le_floor_iff (by positivity)).mp hle⟩
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hu).mpr h, hpr⟩

private theorem interval_upper {u : ℝ} (hu : 0 ≤ u) : (#(interval u) : ℝ) ≤ 2 * u := by
  have h : interval u ⊆ Icc 1 ⌊1.5 * u⌋₊ := by
    intro p hp
    obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
    exact mem_Icc.mpr ⟨hp'.pos, hle⟩
  have hc : #(interval u) ≤ ⌊1.5 * u⌋₊ := (card_le_card h).trans (by simp)
  exact (Nat.cast_le.mpr hc).trans ((Nat.floor_le (by positivity)).trans (by linarith))

private theorem interval_lower :
    ∀ᶠ u : ℝ in atTop, ∀ n : ℝ, 1.5 * u ≤ n →
      u / 4 ≤ (#(interval u) : ℝ) * log n := by
  have ht := theta_ratio.comp ((tendsto_id : Tendsto id (atTop : Filter ℝ) atTop).const_mul_atTop
    (show (0 : ℝ) < 1.5 by norm_num))
  filter_upwards [eventually_gt_atTop 0, theta_ratio.eventually_le_const
      (show (1 : ℝ) < 1.1 by norm_num), ht.eventually_const_le
      (show (0.9 : ℝ) < 1 by norm_num)] with u hu h₁ h₂
  intro n hn
  change θ u / u ≤ 1.1 at h₁
  change 0.9 ≤ θ (1.5*u) / (1.5*u) at h₂
  have hl : u / 4 ≤ θ (1.5*u) - θ u := by
    linarith [(div_le_iff₀ hu).mp h₁, (le_div_iff₀ (by positivity : 0 < 1.5*u)).mp h₂]
  rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE, ← sum_sdiff
    (Nat.primesLE_mono (Nat.floor_mono (by linarith : u ≤ 1.5*u))), add_sub_cancel_right] at hl
  refine hl.trans ?_
  change ∑ p ∈ interval u, log p ≤ _
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  have h := mem_interval hu.le hp
  exact log_le_log (hu.trans h.2.1) (h.2.2.trans hn)

/-- The balancing identity is R^52 Y^51 = U^51 for U = N^0.51,
Y = N^0.49 and R = U^(1/26). -/
private theorem parameters {U Y R : ℝ} {t m K : ℕ}
    (hu : 0 < U) (hy : 0 < Y) (hr : 0 < R)
    (ht : (t : ℝ) ≤ 2*U) (hm : 2000*R ≤ m) (hk : Y/20 ≤ K)
    (he : R^26 = U) (he' : U ≤ R^2*Y) (he'' : R^52*Y^51 = U^51) :
    t ≤ m^26 ∧ 26*t ≤ m^2*K ∧ momentConstant * t^51 < m^52*K^51 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (t : ℝ) ≤ (m : ℝ)^26 := calc
      _ ≤ 2*U := ht
      _ ≤ 2000^26 * R^26 := by rw [he]; gcongr; norm_num
      _ = (2000*R)^26 := by rw [mul_pow]
      _ ≤ _ := by gcongr
    exact_mod_cast h
  · have h : 26 * (t : ℝ) ≤ (m : ℝ)^2 * K := calc
      _ ≤ 26 * (2*U) := by gcongr
      _ ≤ (2000*R)^2 * (Y/20) := by linarith
      _ ≤ _ := by gcongr
    exact_mod_cast h
  · have hc : (momentConstant : ℝ) * 2^51 < (2000:ℝ)^52 / 20^51 := by
      rw [lt_div_iff₀ (by norm_num)]
      exact_mod_cast (show momentConstant * 2^51 * 20^51 < 2000^52 by decide)
    have h : (momentConstant : ℝ) * (t : ℝ)^51 < (m : ℝ)^52 * K^51 := calc
      _ ≤ (momentConstant : ℝ) * (2*U)^51 := by gcongr
      _ = (momentConstant : ℝ) * 2^51 * U^51 := by rw [mul_pow, mul_assoc]
      _ < (2000:ℝ)^52 / 20^51 * U^51 := by gcongr
      _ = (2000*R)^52 * (Y/20)^51 := by rw [← he'', mul_pow, div_pow]; ring
      _ ≤ _ := by gcongr
    exact_mod_cast h

private theorem ranges {N : ℕ} {U Y : ℝ} (hu : 52 ≤ U) (hy : 20 ≤ Y)
    (he : U * Y = N) (hyu : Y ≤ U) :
    N ≤ ⌈U⌉₊ ^ 2 ∧ ∀ p ∈ interval U, p.Prime ∧ ⌈U⌉₊ ≤ p ∧ p ≤ ⌈U⌉₊^2 ∧
      5*⌈Y/20⌉₊*p ≤ N ∧ N ≤ 20*⌈Y/20⌉₊*p := by
  have hu' := Nat.le_ceil U
  have hK := Nat.le_ceil (Y/20)
  have hK' : (⌈Y/20⌉₊ : ℝ) ≤ Y/10 := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Y/20)]
  have hn : (N : ℝ) ≤ (⌈U⌉₊ : ℝ)^2 := by
    rw [← he, sq]
    exact mul_le_mul hu' (hyu.trans hu') (by linarith) (by positivity)
  refine ⟨by exact_mod_cast hn, ?_⟩
  intro p hp
  obtain ⟨hpr,hlo,hhi⟩ := mem_interval (by linarith) hp
  have hpN : (p : ℝ) ≤ N := by nlinarith
  refine ⟨hpr, Nat.ceil_le.mpr hlo.le, by exact_mod_cast hpN.trans hn, ?_, ?_⟩
  · have h : 5 * (⌈Y/20⌉₊ : ℝ) * p ≤ (N : ℝ) := calc
      _ ≤ 5 * (Y/10) * (1.5*U) := by gcongr
      _ ≤ _ := by nlinarith
    exact_mod_cast h
  · have h : (N : ℝ) ≤ 20 * (⌈Y/20⌉₊ : ℝ) * p := calc
      _ = 20 * (Y/20) * U := by linarith
      _ ≤ _ := by have : 0 ≤ U := by linarith
                  gcongr
    exact_mod_cast h

/-- A lower bound uniform in the residue classes, with exponent 2549/2600 > 0.98. -/
theorem green43_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
      c * (N : ℝ) ^ (2549 / 2600 : ℝ) ≤ Real.log N * (covered N a).card := by
  refine ⟨1 / (80 * 2001), by norm_num, ?_⟩
  have tu := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.51)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ty := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.49)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, tu.eventually (eventually_ge_atTop 52),
    ty.eventually (eventually_ge_atTop 20), tu.eventually interval_lower] with N hN hu hy hl
  intro a
  let U := (N : ℝ) ^ (0.51 : ℝ)
  let Y := (N : ℝ) ^ (0.49 : ℝ)
  let R := (N : ℝ) ^ (51/2600 : ℝ)
  let K := ⌈Y/20⌉₊
  let m := ⌈2000*R⌉₊
  change 52 ≤ U at hu
  change 20 ≤ Y at hy
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < N := by linarith
  have hr : 1 ≤ R := one_le_rpow hn (by norm_num)
  have hu' : 0 < U := by linarith
  have hy' : 0 < Y := by linarith
  have hr' : 0 < R := by linarith
  have he : U*Y = N := by
    unfold U Y
    rw [← Real.rpow_add hn']
    norm_num
  have he₁ : R^26 = U := by
    unfold R U
    rw [← rpow_mul_natCast hn'.le]
    norm_num
  have he₂ : U ≤ R^2*Y := by
    unfold R U Y
    rw [← rpow_mul_natCast hn'.le, ← Real.rpow_add hn']
    exact rpow_le_rpow_of_exponent_le hn (by norm_num)
  have he₃ : R^52*Y^51 = U^51 := by
    unfold R U Y
    simp only [← rpow_mul_natCast hn'.le, ← Real.rpow_add hn']
    norm_num
  have hk : Y/20 ≤ K := Nat.le_ceil _
  have hm : 2000*R ≤ m := Nat.le_ceil _
  obtain ⟨ht,hd,hs⟩ := parameters hu' hy' hr' (interval_upper hu'.le) hm hk he₁ he₂ he₃
  obtain ⟨hp,hq⟩ := ranges hu hy he (rpow_le_rpow_of_exponent_le hn (by norm_num))
  have hP : 52 ≤ ⌈U⌉₊ := by exact_mod_cast (show (52 : ℝ) ≤ ⌈U⌉₊ from hu.trans (Nat.le_ceil _))
  have hK : 1 ≤ K := by exact_mod_cast (show (1 : ℝ) ≤ K by linarith)
  have hcov : ∀ p ∈ interval U, ∀ x ∈ Icc (1 : ℤ) N, (p : ℤ) ∣ x - a p → x ∈ covered N a := by
    intro p hpi x hx hdv
    obtain ⟨hpr,hlo,hhi⟩ := mem_interval hu'.le hpi
    have hupp : (p : ℝ) < 2 * U := by linarith
    exact mem_filter.mpr ⟨hx, p, hpr, hlo.le, hupp, hdv⟩
  have hb : (#(interval U) : ℝ) * K ≤ (#(covered N a) : ℝ) * m := by
    exact_mod_cast finite_bound (filter_subset _ _) hcov hP hK hq hp ht hd hs
  have ha : U / 4 ≤ (#(interval U) : ℝ) * log N := hl N (show 1.5*U ≤ N by nlinarith)
  have hm' : (m : ℝ) ≤ 2001*R := by
    have h : (m : ℝ) < 2000*R + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hlog := log_nonneg hn
  have hlim : (N : ℝ) ^ (2549 / 2600 : ℝ) * R = N := by
    unfold R
    rw [← Real.rpow_add hn']
    norm_num
  apply le_of_mul_le_mul_right _ (show 0 < 2001 * R by positivity)
  calc
    _ = U / 4 * (Y / 20) := by
      rw [mul_mul_mul_comm, hlim, ← he]
      ring
    _ ≤ (#(interval U) : ℝ) * log N * K := by gcongr
    _ = (#(interval U) : ℝ) * K * log N := by ring
    _ ≤ (#(covered N a) : ℝ) * m * log N := by gcongr
    _ ≤ (#(covered N a) : ℝ) * (2001*R) * log N := by gcongr
    _ = _ := by ring

end PrimeProgressionUnion
