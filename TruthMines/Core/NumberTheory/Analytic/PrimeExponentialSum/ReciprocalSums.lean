module

public import Mathlib.Analysis.Fourier.AddCircle
public import TruthMines.Core.NumberTheory.Sieve.DivisorHarmonicBounds

/-!
# Linear exponential sums and rational approximation

Write `‖β‖` for the distance from `β` to the nearest integer, that is, the norm of `β` in Mathlib's
`UnitAddCircle`. A linear exponential sum of length `M` is at most `min (M, 1 / (2 ‖β‖))`
(`norm_sum_fourierChar_le`). This file bounds sums of this minimum when `|α - a / q| ≤ 1 / q²` with
`(a, q) = 1`:

* `sum_recipBound_le`: `∑_{t ≤ D} min (M, 1 / (2 ‖α t + β‖)) ≤
  (2 D / q + 1) (2 M + 2 q (1 + log q))`;
* `sum_recipBound_div_le`: `∑_{t ≤ T} min (X / t, 1 / (2 ‖α t‖)) ≤
  4 X / q (1 + log T) + (4 T + 2 q) (1 + log q)`.

## References

* H. Davenport, *Multiplicative Number Theory*, §25.
* H. Iwaniec, E. Kowalski, *Analytic Number Theory*, §13.5.
-/

@[expose] public section

open Finset
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

/-- The quantity `min (M, 1 / (2 ‖β‖))`, where `‖β‖` is the distance from `β` to the nearest
integer. It is written as a single quotient so that it equals `M` when `β` is an integer; see
`recipBound_eq_min`. -/
noncomputable def recipBound (M β : ℝ) : ℝ := M / max 1 (2 * M * ‖(β : UnitAddCircle)‖)

theorem recipBound_nonneg {M : ℝ} (hM : 0 ≤ M) (β : ℝ) : 0 ≤ recipBound M β := by
  unfold recipBound
  positivity

theorem recipBound_le_left {M : ℝ} (hM : 0 ≤ M) (β : ℝ) : recipBound M β ≤ M :=
  div_le_self hM (le_max_left _ _)

theorem recipBound_le_inv (M : ℝ) {β : ℝ} (hβ : 0 < ‖(β : UnitAddCircle)‖) :
    recipBound M β ≤ 1 / (2 * ‖(β : UnitAddCircle)‖) := by
  rw [recipBound, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc M * (2 * ‖(β : UnitAddCircle)‖) = 2 * M * ‖(β : UnitAddCircle)‖ := by ring
    _ ≤ _ := le_max_right _ _

theorem recipBound_eq_min {M β : ℝ} (hM : 0 ≤ M) (hβ : 0 < ‖(β : UnitAddCircle)‖) :
    recipBound M β = min M (1 / (2 * ‖(β : UnitAddCircle)‖)) := by
  refine le_antisymm (le_min (recipBound_le_left hM β) (recipBound_le_inv M hβ)) ?_
  rcases hM.eq_or_lt with rfl | hM'
  · simp [recipBound]
  · rw [recipBound, le_div_iff₀ (by positivity)]
    rcases max_choice 1 (2 * M * ‖(β : UnitAddCircle)‖) with h | h <;> rw [h]
    · rw [mul_one]
      exact min_le_left _ _
    · calc _ ≤ 1 / (2 * ‖(β : UnitAddCircle)‖) * (2 * M * ‖(β : UnitAddCircle)‖) := by
            gcongr
            exact min_le_right _ _
        _ = M := by field_simp

theorem recipBound_mono {M M' : ℝ} (hM : 0 ≤ M) (hMM : M ≤ M') (β : ℝ) :
    recipBound M β ≤ recipBound M' β := by
  have hM' : 0 ≤ M' := hM.trans hMM
  rw [recipBound, recipBound, div_le_div_iff₀ (by positivity) (by positivity),
    mul_max_of_nonneg _ _ hM, mul_max_of_nonneg _ _ hM']
  refine max_le ?_ ?_
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (le_of_eq (by ring))

theorem recipBound_neg (M β : ℝ) : recipBound M (-β) = recipBound M β := by
  rw [recipBound, recipBound, AddCircle.coe_neg, norm_neg]

private lemma four_mul_norm_le (β : ℝ) :
    4 * ‖(β : UnitAddCircle)‖ ≤ ‖(𝐞 β : ℂ) - 1‖ := by
  have h1 : (𝐞 β : ℂ) = 𝐞 (β - round β) := by
    rw [AddChar.map_sub_eq_div, Circle.coe_div]
    have : (𝐞 (round β : ℝ) : ℂ) = 1 := by
      rw [Real.fourierChar_apply, Complex.exp_eq_one_iff]
      exact ⟨round β, by push_cast; ring⟩
    rw [this, div_one]
  have h2 : ‖(β : UnitAddCircle)‖ = |β - round β| := UnitAddCircle.norm_eq
  have h3 := abs_sub_round β
  rw [h1, h2, Real.fourierChar_apply, mul_comm (Complex.ofReal _) Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    show 2 * Real.pi * (β - round β) / 2 = Real.pi * (β - round β) by ring]
  set x := β - round β
  have h4 : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |x|) := by
    rcases abs_cases x with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, abs_of_nonneg]
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [h] at h3
      nlinarith [Real.pi_pos]
    · rw [h, mul_neg, Real.sin_neg, abs_of_nonpos]
      refine Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_
      · nlinarith [Real.pi_pos]
      · rw [h] at h3
        nlinarith [Real.pi_pos]
  rw [h4]
  have h5 : 2 / Real.pi * (Real.pi * |x|) ≤ Real.sin (Real.pi * |x|) := by
    refine Real.mul_le_sin (by positivity) ?_
    nlinarith [Real.pi_pos]
  have h6 : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by
    field_simp
  linarith

/-- A linear exponential sum over `M` consecutive integers is at most `min (M, 1 / (2 ‖β‖))`. -/
theorem norm_sum_fourierChar_le (β : ℝ) (A B : ℕ) :
    ‖∑ n ∈ Ioc A B, (𝐞 (β * n) : ℂ)‖ ≤ recipBound (B - A : ℕ) β := by
  have h1 : ‖∑ n ∈ Ioc A B, (𝐞 (β * n) : ℂ)‖ ≤ (B - A : ℕ) := by
    refine (norm_sum_le _ _).trans ?_
    simp
  rw [recipBound, le_div_iff₀ (by positivity)]
  rcases max_choice 1 (2 * ((B - A : ℕ) : ℝ) * ‖(β : UnitAddCircle)‖) with h | h <;> rw [h]
  · rwa [mul_one]
  · have h2 : ‖∑ n ∈ Ioc A B, (𝐞 (β * n) : ℂ)‖ * ‖(𝐞 β : ℂ) - 1‖ ≤ 2 := by
      rw [← norm_mul, sum_mul]
      rcases le_total A B with hAB | hAB
      · have h3 : ∑ n ∈ Ioc A B, (𝐞 (β * n) : ℂ) * ((𝐞 β : ℂ) - 1) =
            (𝐞 (β * (B + 1 : ℕ)) : ℂ) - 𝐞 (β * (A + 1 : ℕ)) := by
          clear h1 h
          induction B, hAB using Nat.le_induction with
          | base => simp
          | succ B hAB ih =>
            rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hAB, sum_insert (by simp), ih, mul_sub,
              ← Circle.coe_mul, ← AddChar.map_add_eq_mul, mul_one,
              show β * (B + 1 : ℕ) + β = β * (B + 1 + 1 : ℕ) by push_cast; ring]
            ring
        rw [h3]
        refine (norm_sub_le _ _).trans ?_
        rw [Circle.norm_coe, Circle.norm_coe]
        norm_num
      · rw [Ioc_eq_empty_of_le hAB]
        simp
    have h4 := four_mul_norm_le β
    have h5 : ‖∑ n ∈ Ioc A B, (𝐞 (β * n) : ℂ)‖ * (4 * ‖(β : UnitAddCircle)‖) ≤ 2 :=
      (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)).trans h2
    have h6 : (0 : ℝ) ≤ (B - A : ℕ) := Nat.cast_nonneg _
    nlinarith [norm_nonneg (β : UnitAddCircle)]

section RationalApproximation

variable {α : ℝ} {a : ℤ} {q : ℕ}

/-- Multiples of `α` by `0 < |k| ≤ q / 2` stay at distance `1 / (2 q)` from the integers. -/
theorem one_div_le_abs_mul_sub_int (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {k : ℤ} (hk : k ≠ 0) (hkq : 2 * |k| ≤ q) (m : ℤ) :
    1 / (2 * (q : ℝ)) ≤ |α * k - m| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : a * k - m * q ≠ 0 := by
    intro h
    have h2 : (q : ℤ) ∣ a * k := ⟨m, by linarith⟩
    have h3 : (q : ℤ) ∣ k := ha.symm.dvd_of_dvd_mul_left h2
    have h4 := Int.le_of_dvd (abs_pos.2 hk) ((dvd_abs _ _).2 h3)
    have h5 : (0 : ℤ) < q := by exact_mod_cast hq
    omega
  have h2 : (1 : ℝ) ≤ |(a * k - m * q : ℝ)| := by
    exact_mod_cast Int.one_le_abs h1
  have h3 : |(k : ℝ)| ≤ q / 2 := by
    have : (2 * |(k : ℝ)|) ≤ q := by exact_mod_cast hkq
    linarith
  have h4 : α * k - m = (a * k - m * q) / q + (α - a / q) * k := by
    field_simp
    ring
  have h5 : |(α - a / q) * k| ≤ 1 / (2 * (q : ℝ)) := by
    rw [abs_mul]
    calc _ ≤ 1 / (q : ℝ) ^ 2 * (q / 2) := by gcongr
      _ = _ := by field_simp
  have h6 : 1 / (q : ℝ) ≤ |((a * k - m * q) / q : ℝ)| := by
    rw [abs_div, abs_of_pos hq']
    gcongr
  have h7 : 1 / (q : ℝ) = 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) := by
    field_simp
    norm_num
  rw [h4]
  have h8 := abs_sub_abs_le_abs_add ((a * k - m * q) / q : ℝ) ((α - a / q) * k)
  linarith

/-- One block: on a set of diameter at most `q / 2`, the points `α t + β` are `1 / (2 q)`-separated
modulo one, so each value of `⌊2 q ‖α t + β‖⌋` is taken at most twice. -/
private lemma sum_block_le (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (β : ℝ) (s : Finset ℕ)
    (hs : ∀ t ∈ s, ∀ u ∈ s, 2 * |(t : ℤ) - u| ≤ q) (F : ℕ → ℝ) (G : ℕ → ℝ) (hG : ∀ j, 0 ≤ G j)
    (hF : ∀ t ∈ s, F t ≤ G ⌊2 * q * ‖((α * t + β : ℝ) : UnitAddCircle)‖⌋₊) :
    ∑ t ∈ s, F t ≤ 2 * ∑ j ∈ range (q + 1), G j := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set x : ℕ → ℝ := fun t ↦ α * t + β - round (α * t + β) with hx
  have hnorm : ∀ t : ℕ, ‖((α * t + β : ℝ) : UnitAddCircle)‖ = |x t| := fun t ↦
    UnitAddCircle.norm_eq
  have hx2 : ∀ t, |x t| ≤ 1 / 2 := fun t ↦ abs_sub_round _
  have key : ∀ s' ⊆ s, (∀ t ∈ s', ∀ u ∈ s', |x t - x u| = |(|x t| - |x u|)|) →
      ∑ t ∈ s', F t ≤ ∑ j ∈ range (q + 1), G j := by
    intro s' hs' hsign
    refine sum_le_sum_of_injOn (fun t ↦ ⌊2 * q * |x t|⌋₊) ?_ ?_ ?_ (fun j _ _ ↦ hG j)
    · intro t ht u hu htu
      by_contra hne
      dsimp only at htu
      have h1 : (t : ℤ) - u ≠ 0 := by omega
      have h2 := one_div_le_abs_mul_sub_int hq ha hα h1 (hs t (hs' ht) u (hs' hu))
        (round (α * t + β) - round (α * u + β))
      have h3 : α * ((t : ℤ) - u : ℤ) - (round (α * t + β) - round (α * u + β) : ℤ) =
          x t - x u := by
        simp only [hx]
        push_cast
        ring
      rw [h3, hsign t ht u hu] at h2
      have h4 : |2 * q * (|x t|) - 2 * q * (|x u|)| < 1 := by
        have h5 := Nat.floor_le (by positivity : 0 ≤ 2 * q * (|x t|))
        have h6 := Nat.floor_le (by positivity : 0 ≤ 2 * q * (|x u|))
        have h7 := Nat.lt_floor_add_one (2 * q * (|x t|))
        have h8 := Nat.lt_floor_add_one (2 * q * (|x u|))
        rw [htu] at h5 h7
        rw [abs_lt]
        constructor <;> linarith
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * q)] at h4
      rw [div_le_iff₀ (by positivity)] at h2
      linarith
    · intro j hj
      rw [mem_image] at hj
      obtain ⟨t, _, rfl⟩ := hj
      rw [mem_range, Nat.lt_succ_iff]
      refine Nat.floor_le_of_le ?_
      nlinarith [hx2 t]
    · intro t ht
      rw [← hnorm t]
      exact hF t (hs' ht)
  rw [← sum_filter_add_sum_filter_not s (fun t ↦ 0 ≤ x t), two_mul]
  refine add_le_add (key _ (filter_subset _ _) ?_) (key _ (filter_subset _ _) ?_)
  · intro t ht u hu
    rw [mem_filter] at ht hu
    rw [abs_of_nonneg ht.2, abs_of_nonneg hu.2]
  · intro t ht u hu
    rw [mem_filter, not_le] at ht hu
    rw [abs_of_neg ht.2, abs_of_neg hu.2, ← abs_neg]
    ring_nf

private lemma sum_Ioc_zero_eq (f : ℕ → ℝ) (D : ℕ) :
    ∑ t ∈ Ioc 0 D, f t = ∑ t ∈ range D, f (t + 1) := by
  rw [range_eq_Ico, sum_Ico_add' f 0 D 1]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext t
  simp only [mem_Ioc, mem_Ico]
  omega

private lemma sum_Icc_one_eq (f : ℕ → ℝ) (D : ℕ) :
    ∑ t ∈ Icc 1 D, f t = ∑ t ∈ range D, f (t + 1) := by
  rw [← sum_Ioc_zero_eq]
  rfl

private lemma sum_range_ite_le (hq : 0 < q) (M : ℝ) :
    ∑ j ∈ range (q + 1), (if j = 0 then M else (q : ℝ) / j) ≤ M + q * (1 + Real.log q) := by
  rw [sum_range_succ', add_comm]
  simp only [ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
  gcongr
  calc ∑ j ∈ range q, (q : ℝ) / (j + 1 : ℕ) = q * ∑ d ∈ Icc 1 q, (d : ℝ)⁻¹ := by
        rw [sum_Icc_one_eq, mul_sum]
        exact sum_congr rfl fun j _ ↦ div_eq_mul_inv _ _
    _ ≤ _ := by
        gcongr
        exact Sieve.sum_inv_le_log q hq

private lemma recipBound_le_ite (hq : 0 < q) {M M' : ℝ} (hM : 0 ≤ M) (hMM : M ≤ M') (β : ℝ) :
    recipBound M β ≤
      (fun j : ℕ ↦ if j = 0 then M' else (q : ℝ) / j) ⌊2 * q * ‖(β : UnitAddCircle)‖⌋₊ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  dsimp only
  split_ifs with h
  · exact (recipBound_le_left hM β).trans hMM
  · have h1 : (0 : ℝ) < (⌊2 * q * ‖(β : UnitAddCircle)‖⌋₊ : ℕ) := by
      exact_mod_cast Nat.pos_of_ne_zero h
    have h2 : ((⌊2 * q * ‖(β : UnitAddCircle)‖⌋₊ : ℕ) : ℝ) ≤ 2 * q * ‖(β : UnitAddCircle)‖ :=
      Nat.floor_le (by positivity)
    have h3 : 0 < ‖(β : UnitAddCircle)‖ := by
      by_contra h4
      have h5 : ‖(β : UnitAddCircle)‖ = 0 := le_antisymm (not_lt.1 h4) (norm_nonneg _)
      rw [h5, mul_zero] at h2
      rw [h5, mul_zero] at h1
      exact h1.not_ge h2
    refine (recipBound_le_inv M h3).trans ?_
    rw [div_le_div_iff₀ (by positivity) h1]
    linarith

private lemma sum_range_mul_eq {F : ℕ → ℝ} (K J : ℕ) :
    ∑ t ∈ range (J * K), F t = ∑ j ∈ range J, ∑ r ∈ range K, F (j * K + r) := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ← ih, Nat.succ_mul, sum_range_add]

private lemma sum_block_eq (K j : ℕ) (F : ℕ → ℝ) :
    ∑ r ∈ range K, F (j * K + r) = ∑ t ∈ Ico (j * K) (j * K + K), F t := by
  rw [sum_Ico_eq_sum_range]
  simp

private lemma block_diam (q j : ℕ) :
    ∀ t ∈ Ico (j * (q / 2 + 1)) (j * (q / 2 + 1) + (q / 2 + 1)),
      ∀ u ∈ Ico (j * (q / 2 + 1)) (j * (q / 2 + 1) + (q / 2 + 1)), 2 * |(t : ℤ) - u| ≤ q := by
  intro t ht u hu
  rw [mem_Ico] at ht hu
  generalize j * (q / 2 + 1) = c at ht hu
  rcases abs_cases ((t : ℤ) - u) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega

private lemma div_block_le (hq : 0 < q) (D : ℕ) : ((D / (q / 2 + 1) : ℕ) : ℝ) ≤ 2 * D / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine Nat.cast_div_le.trans ?_
  have h1 : (q : ℝ) ≤ 2 * ((q / 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : q ≤ 2 * (q / 2 + 1))
  rw [div_le_div_iff₀ (by positivity) hq']
  have h2 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  nlinarith

/-- **Reciprocal sums over an interval** (Davenport, §25): if `|α - a / q| ≤ 1 / q²` and
`(a, q) = 1`, then
`∑_{t ≤ D} min (M, 1 / (2 ‖α t + β‖)) ≤ (2 D / q + 1) (2 M + 2 q (1 + log q))`. -/
theorem sum_recipBound_le (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {M : ℝ} (hM : 0 ≤ M) (β : ℝ) (D : ℕ) :
    ∑ t ∈ Ioc 0 D, recipBound M (α * t + β) ≤
      (2 * D / q + 1) * (2 * M + 2 * q * (1 + Real.log q)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  set K := q / 2 + 1 with hK
  have h1 : ∑ t ∈ Ioc 0 D, recipBound M (α * t + β) =
      ∑ t ∈ range D, recipBound M (α * t + (α + β)) := by
    rw [sum_Ioc_zero_eq fun t ↦ recipBound M (α * t + β)]
    refine sum_congr rfl fun t _ ↦ ?_
    congr 1
    push_cast
    ring
  have h2 : range D ⊆ range ((D / K + 1) * K) := by
    rw [range_subset_range]
    have := Nat.lt_mul_div_succ D (by omega : 0 < K)
    rw [mul_comm]
    exact this.le
  rw [h1]
  refine (sum_le_sum_of_subset_of_nonneg h2 fun t _ _ ↦ recipBound_nonneg hM _).trans ?_
  rw [sum_range_mul_eq]
  have h3 : ∀ j ∈ range (D / K + 1),
      ∑ r ∈ range K, recipBound M (α * (j * K + r : ℕ) + (α + β)) ≤
        2 * M + 2 * q * (1 + Real.log q) := by
    intro j _
    rw [sum_block_eq K j fun t ↦ recipBound M (α * t + (α + β))]
    refine (sum_block_le hq ha hα (α + β) _ (block_diam q j) _
      (fun j ↦ if j = 0 then M else (q : ℝ) / j) (fun j ↦ by split_ifs <;> positivity)
      fun t _ ↦ recipBound_le_ite hq hM le_rfl _).trans ?_
    linarith [sum_range_ite_le hq M]
  refine (sum_le_sum h3).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  push_cast
  linarith [div_block_le hq D]

/-- **Type I reciprocal sums** (Davenport, §25): if `|α - a / q| ≤ 1 / q²` and `(a, q) = 1`, then
`∑_{t ≤ T} min (X / t, 1 / (2 ‖α t‖)) ≤ 4 X / q (1 + log T) + (4 T + 2 q) (1 + log q)`. -/
theorem sum_recipBound_div_le (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {X : ℝ} (hX : 0 ≤ X) (T : ℕ) :
    ∑ t ∈ Ioc 0 T, recipBound (X / t) (α * t) ≤
      4 * X / q * (1 + Real.log T) + (4 * T + 2 * q) * (1 + Real.log q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hlogT : 0 ≤ Real.log T := Real.log_natCast_nonneg T
  set K := q / 2 + 1 with hK
  have hKpos : 0 < K := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  set F : ℕ → ℝ := fun t ↦ if t = 0 then 0 else recipBound (X / t) (α * t) with hF
  have hF0 : ∀ t, 0 ≤ F t := by
    intro t
    simp only [hF]
    split_ifs
    · exact le_rfl
    · exact recipBound_nonneg (by positivity) _
  have h1 : ∑ t ∈ Ioc 0 T, recipBound (X / t) (α * t) = ∑ t ∈ Ioc 0 T, F t := by
    refine sum_congr rfl fun t ht ↦ ?_
    rw [mem_Ioc] at ht
    simp only [hF]
    rw [ite_eq_right (by omega)]
  have h2 : Ioc 0 T ⊆ range ((T / K + 1) * K) := by
    intro t ht
    rw [mem_Ioc] at ht
    rw [mem_range, mul_comm]
    exact ht.2.trans_lt (Nat.lt_mul_div_succ T hKpos)
  rw [h1]
  refine (sum_le_sum_of_subset_of_nonneg h2 fun t _ _ ↦ hF0 t).trans ?_
  rw [sum_range_mul_eq, sum_range_succ']
  have hfirst : ∑ r ∈ range K, F (0 * K + r) ≤ 2 * q * (1 + Real.log q) := by
    rw [sum_block_eq K 0 F]
    refine (sum_block_le hq ha hα 0 _ (block_diam q 0) _
      (fun j ↦ if j = 0 then 0 else (q : ℝ) / j) (fun j ↦ by split_ifs <;> positivity)
      fun t ht ↦ ?_).trans ?_
    · rw [mem_Ico] at ht
      simp only [hF]
      rw [add_zero]
      split_ifs with h3 h4 h4
      · exact le_rfl
      · positivity
      · exfalso
        have h5 := one_div_le_abs_mul_sub_int hq ha hα (k := t) (by omega)
          (by rw [abs_of_nonneg (by omega)]; omega) (round (α * t))
        have h6 : ‖((α * t : ℝ) : UnitAddCircle)‖ = |α * t - round (α * t)| :=
          UnitAddCircle.norm_eq
        rw [Nat.floor_eq_zero, h6] at h4
        push_cast at h5
        rw [div_le_iff₀ (by positivity)] at h5
        linarith
      · have := recipBound_le_ite hq (by positivity : 0 ≤ X / t) le_rfl (α * t)
        dsimp only at this
        rwa [ite_eq_right h4] at this
    · linarith [sum_range_ite_le hq 0]
  have hrest : ∀ j ∈ range (T / K), ∑ r ∈ range K, F ((j + 1) * K + r) ≤
      2 * X / K * ((j + 1 : ℕ) : ℝ)⁻¹ + 2 * q * (1 + Real.log q) := by
    intro j _
    rw [sum_block_eq K (j + 1) F]
    have hjK : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * K := by positivity
    refine (sum_block_le hq ha hα 0 _ (block_diam q (j + 1)) _
      (fun i ↦ if i = 0 then X / (((j + 1 : ℕ) : ℝ) * K) else (q : ℝ) / i)
      (fun i ↦ by split_ifs <;> positivity) fun t ht ↦ ?_).trans ?_
    · rw [mem_Ico] at ht
      have h3 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      simp only [hF]
      rw [ite_eq_right h3.ne', add_zero]
      refine recipBound_le_ite hq (by positivity) ?_ _
      gcongr
      exact_mod_cast ht.1
    · refine (mul_le_mul_of_nonneg_left (sum_range_ite_le hq _) zero_le_two).trans (le_of_eq ?_)
      field_simp
  refine (add_le_add (sum_le_sum hrest) hfirst).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have h4 : ∑ j ∈ range (T / K), ((j + 1 : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log T := by
    rcases Nat.eq_zero_or_pos (T / K) with h5 | h5
    · rw [h5]
      simp only [range_zero, sum_empty]
      positivity
    · have h6 : ∑ j ∈ range (T / K), ((j + 1 : ℕ) : ℝ)⁻¹ = ∑ d ∈ Icc 1 (T / K), (d : ℝ)⁻¹ :=
        (sum_Icc_one_eq (fun d ↦ (d : ℝ)⁻¹) _).symm
      rw [h6]
      refine (Sieve.sum_inv_le_log _ h5).trans ?_
      gcongr
      exact Nat.div_le_self _ _
  have h7 : 2 * X / K ≤ 4 * X / q := by
    rw [div_le_div_iff₀ hKr hq']
    have h8 : (q : ℝ) ≤ 2 * K := by exact_mod_cast (by omega : q ≤ 2 * K)
    nlinarith
  have h9 := div_block_le hq T
  rw [← hK] at h9
  have h10 : 2 * X / K * ∑ j ∈ range (T / K), ((j + 1 : ℕ) : ℝ)⁻¹ ≤
      4 * X / q * (1 + Real.log T) := by
    refine mul_le_mul h7 h4 (sum_nonneg fun j _ ↦ by positivity) (by positivity)
  have h11 : ((T / K : ℕ) : ℝ) * (2 * q * (1 + Real.log q)) ≤ 4 * T * (1 + Real.log q) := by
    refine (mul_le_mul_of_nonneg_right h9 (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  linarith

end RationalApproximation

end TruthMines.Core.NumberTheory.Analytic
