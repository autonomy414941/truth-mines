module

public import TruthMines.Core.RingTheory.LocalHomological.WeightedMean
public import Mathlib.Data.Nat.Dist

@[expose] public section

namespace TruthMines.Core.RingTheory.LocalHomological

open Filter Finset
open scoped Topology

/-- Betti sequence after removing its exponential rate. -/
noncomputable def normalized (b : ℕ → ℝ) (r : ℝ) (n : ℕ) : ℝ := b n / r ^ n

/-- A geometric window centered at N. -/
def window (t : ℝ) (N n : ℕ) : ℝ := t ^ Nat.dist n N

/-- The normalization factor of a geometric window. -/
noncomputable def mass (b : ℕ → ℝ) (r t : ℝ) (N : ℕ) : ℝ :=
  ∑' n, normalized b r n * window t N n

/-- The actual averaging weights. -/
noncomputable def coefficient (b : ℕ → ℝ) (r t : ℝ) (N n : ℕ) : ℝ :=
  window t N n / (r ^ n * mass b r t N)

theorem normalized_nonneg {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ normalized b r n :=
  div_nonneg (hb n) (pow_nonneg hr n)

theorem window_nonneg {t : ℝ} (ht : 0 ≤ t) (N n : ℕ) :
    0 ≤ window t N n := pow_nonneg ht _

theorem window_le_one {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (N n : ℕ) :
    window t N n ≤ 1 := pow_le_one₀ ht ht'

theorem window_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (N n : ℕ) :
    window t N n ≤ t ^ n / t ^ N := by
  by_cases h : N ≤ n
  · rw [window, Nat.dist_eq_sub_of_le_right h]
    apply le_of_eq
    rw [eq_div_iff (pow_ne_zero _ ht.ne')]
    rw [← pow_add, Nat.sub_add_cancel h]
  · have hle : n ≤ N := by omega
    apply (window_le_one ht.le ht' N n).trans
    rw [le_div_iff₀ (pow_pos ht _), one_mul]
    calc
      t^N = t^n * t^(N-n) := by rw [← pow_add, Nat.add_sub_of_le hle]
      _ ≤ t^n * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le ht') (pow_nonneg ht.le _)
      _ = t^n := mul_one _

/-- The defining normalized sequence has subexponential upper growth. -/
def SubexpUpper (v : ℕ → ℝ) : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, v n ≤ C * γ ^ n

theorem summable_mass {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (ht' : t < 1)
    (hg : SubexpUpper (normalized b r)) (N : ℕ) :
    Summable (fun n => normalized b r n * window t N n) := by
  let γ := (1 + t⁻¹)/2
  have hinv : 1 < t⁻¹ := (one_lt_inv₀ ht).mpr ht'
  have hγ : 1 < γ := by dsimp [γ]; linarith
  have htγ : γ*t < 1 := by
    have h : t⁻¹*t = 1 := inv_mul_cancel₀ ht.ne'
    dsimp [γ]
    nlinarith
  obtain ⟨C,hC,hCb⟩ := hg γ hγ
  have hh : Summable (fun n => (C/t^N)*(γ*t)^n) :=
    (summable_geometric_of_lt_one (by positivity : 0 ≤ γ*t) htγ).mul_left _
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (normalized_nonneg hb hr.le n) (window_nonneg ht.le N n))
    (fun n => ?_) hh
  calc
    _ ≤ (C*γ^n)*(t^n/t^N) := mul_le_mul (hCb n)
      (window_bound ht ht'.le N n) (window_nonneg ht.le N n) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem mass_ge_center {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (ht' : t < 1)
    (hg : SubexpUpper (normalized b r)) (N : ℕ) :
    normalized b r N ≤ mass b r t N := by
  have hs := summable_mass hb hr ht ht' hg N
  have h := hs.le_tsum N (fun n _ =>
    mul_nonneg (normalized_nonneg hb hr.le n) (window_nonneg ht.le N n))
  simpa [mass, window] using h

theorem mass_pos {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (ht' : t < 1)
    (hg : SubexpUpper (normalized b r)) (N : ℕ) : 0 < mass b r t N := by
  apply lt_of_lt_of_le _ (mass_ge_center (fun n => (hb n).le) hr ht ht' hg N)
  exact div_pos (hb N) (pow_pos hr _)

theorem coefficient_mul {b : ℕ → ℝ} {r t : ℝ} (_hr : 0 < r)
    (N n : ℕ) :
    coefficient b r t N n * b n =
      (normalized b r n * window t N n)/mass b r t N := by
  unfold coefficient normalized
  ring

theorem coefficient_summable {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (ht' : t < 1)
    (hg : SubexpUpper (normalized b r)) (N : ℕ) :
    Summable (fun n => coefficient b r t N n * b n) := by
  simp_rw [coefficient_mul hr]
  exact (summable_mass hb hr ht ht' hg N).div_const _

theorem coefficient_total {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (ht' : t < 1)
    (hg : SubexpUpper (normalized b r)) (N : ℕ) :
    (∑' n, coefficient b r t N n * b n) = 1 := by
  simp_rw [coefficient_mul hr]
  rw [tsum_div_const, ← mass, div_self (mass_pos hb hr ht ht' hg N).ne']

theorem coefficient_nonneg {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (ht' : t < 1)
    (hg : SubexpUpper (normalized b r)) (N n : ℕ) :
    0 ≤ coefficient b r t N n := by
  unfold coefficient
  exact div_nonneg (window_nonneg ht.le _ _) (mul_nonneg (pow_nonneg hr.le _)
    (mass_pos hb hr ht ht' hg N).le)

/-- Adjacent coefficients differ from multiplication by the prescribed rate
by a relative error tending to zero as the window parameter tends to one. -/
theorem coefficient_step {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (ht' : t < 1)
    (hg : SubexpUpper (normalized b r)) (N n : ℕ) :
    |coefficient b r t N n - r * coefficient b r t N (n+1)| ≤
      r * (t⁻¹ - 1) * coefficient b r t N (n+1) := by
  have hp := (mass_pos hb hr ht ht' hg N).ne'
  have hnonneg := coefficient_nonneg hb hr ht ht' hg N (n+1)
  by_cases hn : n < N
  · have hd : Nat.dist n N = Nat.dist (n+1) N + 1 := by
      rw [Nat.dist_eq_sub_of_le hn.le, Nat.dist_eq_sub_of_le (by omega : n+1≤N)]
      omega
    have he : coefficient b r t N n = r*t*coefficient b r t N (n+1) := by
      unfold coefficient window
      rw [hd, pow_succ, pow_succ r]
      field_simp [hr.ne', hp]
    rw [he]
    rw [show r*t*coefficient b r t N (n+1) - r*coefficient b r t N (n+1) =
      r*(t-1)*coefficient b r t N (n+1) by ring, abs_mul, abs_mul,
      abs_of_nonneg hr.le, abs_of_nonneg hnonneg, abs_of_nonpos (sub_nonpos.mpr ht'.le)]
    apply mul_le_mul_of_nonneg_right _ hnonneg
    apply mul_le_mul_of_nonneg_left _ hr.le
    have hinv : 1 < t⁻¹ := (one_lt_inv₀ ht).mpr ht'
    have htinv : t*t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    nlinarith [mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hinv.le)]
  · have hd : Nat.dist (n+1) N = Nat.dist n N + 1 := by
      rw [Nat.dist_eq_sub_of_le_right (by omega : N ≤ n+1),
        Nat.dist_eq_sub_of_le_right (by omega : N≤n)]
      omega
    have he : coefficient b r t N n = r*t⁻¹*coefficient b r t N (n+1) := by
      unfold coefficient window
      rw [hd, pow_succ, pow_succ r]
      field_simp [hr.ne', hp, ht.ne']
    rw [he, show r*t⁻¹*coefficient b r t N (n+1) - r*coefficient b r t N (n+1) =
      r*(t⁻¹-1)*coefficient b r t N (n+1) by ring, abs_mul, abs_mul,
      abs_of_nonneg hr.le, abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr ((one_lt_inv₀ ht).mpr ht').le)]

end TruthMines.Core.RingTheory.LocalHomological
