module

public import TruthMines.LacunarySeries.Profile

/-!
# Sublinear heights and the cost of the prefix

Even after multiplying coefficients by fixed powers of the exponents,
their logarithmic heights remain sublinear. For exponents with Hadamard
gaps this gives a height bound on each finite prefix linear in its last
exponent, with no factor counting its terms.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K]

variable {u : ℕ → ℕ} {ρ : ℝ} {s : Scale} {c : ℕ → K} {α : K} {σ : K →+* ℂ}


/-- Logarithmic Weil heights of the nonzero terms' coefficients are
little-oh of their exponents. -/
def Small (u : ℕ → ℕ) (c : ℕ → K) : Prop :=
  Tendsto (fun n => height (c n) / (u n : ℝ)) atTop (𝓝 0)

/-- Coefficients of an Euler derivative, with the exponent kept separate. -/
def weight (u : ℕ → ℕ) (c : ℕ → K) (l k : ℕ) : K := (u k : K) ^ l * c k

/-- Value of the `l`-th Euler derivative at the specified embedding. -/
def moment (σ : K →+* ℂ) (α : K) (u : ℕ → ℕ) (c : ℕ → K) (l : ℕ) : ℂ :=
  ∑' k, σ (weight u c l k * α ^ u k)

private theorem height_nat (m : ℕ) : height (m : K) ≤ log m := by
  simpa using height_sum_le (Finset.range m) (fun _ => (1 : K))

theorem Small.weight (hc : Small u c) (hu : Hadamard u ρ) (l : ℕ) :
    Small u (weight u c l) := by
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_log_atTop.comp hu.grows)
  have he : Tendsto (fun n => log (u n) / (u n : ℝ)) atTop (𝓝 0) := by
    refine ht.congr' (.of_forall fun n => ?_)
    simp only [Function.comp_apply, pow_one, exp_neg, exp_log (Nat.cast_pos.mpr (hu.pos n)),
      div_eq_mul_inv]
  have h := (he.const_mul (l : ℝ)).add (show Tendsto _ _ _ from hc)
  rw [mul_zero, zero_add] at h
  refine squeeze_zero (fun n => div_nonneg (height_nonneg _) (Nat.cast_nonneg _)) ?_ h
  intro n
  rw [← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ((height_mul_le _ _).trans ?_) (Nat.cast_nonneg _)
  rw [height_pow]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (height_nat _) (Nat.cast_nonneg l)) _

theorem Small.at_label (hc : Small u c) (hu : Hadamard u ρ) {r : ℝ}
    (hr : r ∈ profile u s) :
    Tendsto (fun n => height (c (index u s r n)) / s.t n) s.along (𝓝 0) := by
  have ht := ((show Tendsto _ _ _ from hc).comp (hu.index_grows hr)).mul (normalized hr)
  rw [zero_mul] at ht
  refine ht.congr' (.of_forall fun n => ?_)
  exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (hu.pos (index u s r n)).ne')

theorem Hadamard.cut_exists (hu : Hadamard u ρ) (x : ℝ) : ∃ n, x < u n :=
  (hu.grows.eventually (eventually_gt_atTop x)).exists

/-- First index with exponent strictly greater than `x`. -/
def Hadamard.cut (hu : Hadamard u ρ) (x : ℝ) : ℕ := Nat.find (hu.cut_exists x)

theorem Hadamard.lt_cut (hu : Hadamard u ρ) {k : ℕ} {x : ℝ} :
    k < hu.cut x ↔ (u k : ℝ) ≤ x := by
  constructor
  · intro h
    exact le_of_not_gt (Nat.find_min (hu.cut_exists x) h)
  · intro h
    exact lt_of_not_ge fun h' => (Nat.find_spec (hu.cut_exists x)).not_ge
      ((Nat.cast_le.mpr (hu.strictMono.monotone h')).trans h)

def Hadamard.prefix (hu : Hadamard u ρ) (α : K) (c : ℕ → K) (x : ℝ) : K :=
  ∑ k ∈ Finset.range (hu.cut x), c k * α ^ u k

theorem Small.prefix (hc : Small u c) (hu : Hadamard u ρ) (α : K) :
    ∃ H : ℝ, 0 < H ∧ ∀ x : ℝ, 0 ≤ x → height (hu.prefix α c x) ≤ H * x := by
  obtain ⟨M,hM⟩ := (show Tendsto _ _ _ from hc).bddAbove_range
  have hM' : 0 ≤ M :=
    (div_nonneg (height_nonneg _) (Nat.cast_nonneg _)).trans (hM (Set.mem_range_self 0))
  let C := log 2 + M + height α
  have hC : 0 < C := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (log_pos (by norm_num)) hM') (height_nonneg _)
  have hρ := sub_pos.mpr hu.gt
  let H := C / (ρ - 1)
  have hH : 0 < H := div_pos hC hρ
  have he : H + C = H * ρ := by
    have := div_mul_cancel₀ C hρ.ne'
    unfold H
    linarith
  have hstep (n : ℕ) : log 2 + height (c n * α ^ u n) ≤ C * u n := by
    refine (add_le_add_right (height_mul_le _ _) _).trans ?_
    rw [height_pow]
    have hn : (1 : ℝ) ≤ u n := by exact_mod_cast hu.pos n
    have hl := le_mul_of_one_le_right (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hn
    have hm := (div_le_iff₀ (Nat.cast_pos.mpr (hu.pos n))).mp (hM (Set.mem_range_self n))
    unfold C
    linarith
  have hs (n : ℕ) :
      height (∑ k ∈ Finset.range (n+1), c k * α ^ u k) ≤ (H+C) * u n := by
    rw [Finset.sum_range_succ]
    refine (height_add_le _ _).trans ?_
    rw [add_mul]
    have h : height (∑ k ∈ Finset.range n, c k * α ^ u k) ≤ H * u n := by
      induction n with
      | zero => simp [mul_nonneg hH.le]
      | succ n ih =>
        rw [Finset.sum_range_succ]
        refine (height_add_le _ _).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (hu.step n) hH.le))
        rw [← mul_assoc, ← he, add_mul]
        linarith only [ih, hstep n]
    linarith only [h, hstep n]
  refine ⟨H+C, by positivity, fun x hx => ?_⟩
  unfold Hadamard.prefix
  cases h : hu.cut x with
  | zero => simp [mul_nonneg (add_pos hH hC).le hx]
  | succ n =>
    exact (hs n).trans (mul_le_mul_of_nonneg_left
      (hu.lt_cut.mp (by rw [h]; omega)) (add_pos hH hC).le)

end TruthMines.LacunarySeries
