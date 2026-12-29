module

public import TruthMines.Results.ExponentialSubspace.Lift

/-! # Weighted subspace theorem over the field of exponential sums -/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Matrix Module Finset Filter

variable {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ} {b : ι → ℕ} {B : ℕ}

/-- A fixed rational exceptional space on a discrete sequence of scales,
for each choice of integral weights with a strict volume saving. -/
def DiscreteBoxes (M : Matrix ι ι ℂ) : Prop :=
  ∀ ⦃b : ι → ℕ⦄ ⦃B : ℕ⦄, ∑ l, b l < B * Fintype.card ι →
    ∃ R : ℕ, 0 < R ∧ ∃ W : Submodule ℚ (ι → ℚ), W ≠ ⊤ ∧
      ∀ᶠ n : ℕ in atTop, ∀ x : ι → ℤ,
        (∀ l, (n : ℝ)^(R*n*B) * ‖(M *ᵥ fun i => x i) l‖ ≤ (n : ℝ)^(R*n*b l)) →
        (fun i => (x i : ℚ)) ∈ W

theorem discrete_boxes (hM : LinearIndependent ℂ M.row)
    (hE : ∀ i j, M i j ∈ exponentialField) : DiscreteBoxes M := by
  intro b B hb
  obtain ⟨a, s, u, _, hu⟩ := columns M hM hE
  obtain ⟨D, hD⟩ := exists_grid s hb
  let t := grid s (D+1)
  let r := grid s D
  let e := finBasis ℚ (space t)
  let f := liftedRows (grid_add s D) u e
  obtain ⟨K, hK⟩ := Finite.bddAbove_range (fun j => ‖(e j).val Complex.exp / a‖)
  obtain ⟨R, hR, W, hW, h⟩ := weighted_boxes (f := f) (system_split ι r)
    (system_detects ι r) (lift_cost ι b hD) (le_max_left 0 K)
  refine ⟨R, hR, W, hW, ?_⟩
  filter_upwards [h] with n hn
  intro x hx
  let y := M *ᵥ fun i => (x i : ℂ)
  apply hn x (liftedValues e a y)
  · exact represents_lifted (grid_add s D) u e (hu (fun i => x i))
  intro j
  have he : liftedValues e a y j = (e j.2).val Complex.exp / a * y j.1 := by
    unfold liftedValues
    ring
  have hk : ‖(e j.2).val Complex.exp / a‖ ≤ max 0 K :=
    (hK (Set.mem_range_self _)).trans (le_max_right _ _)
  rw [he, norm_mul, mul_left_comm]
  exact mul_le_mul hk (hx j.1) (by positivity) (le_max_left _ _)

/-- We can interpolate the discrete scales n^(Rn) at the cost of one
unit of slack in each weight. -/
private lemma next_power (w R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((n+1 : ℕ) : ℝ)^(R*(n+1)*w) ≤ (n : ℝ)^(R*n*(w+1)) := by
  filter_upwards [eventually_ge_atTop (2*w+1), eventually_ge_atTop (2^(3*w) : ℕ)] with n hn hn'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he : (n+1)*w ≤ 3*w*(n-w) := by
    rw [mul_right_comm 3 w]
    exact Nat.mul_le_mul_right w (by omega)
  have h2 : (2 : ℝ)^((n+1)*w) ≤ (n : ℝ)^(n-w) :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he).trans (by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn') _)
  rw [mul_assoc, mul_assoc R n, mul_comm R, mul_comm R, pow_mul _ _ R, pow_mul _ _ R]
  apply pow_le_pow_left₀ (by positivity)
  have h3 : ((n+1 : ℕ) : ℝ) ≤ 2 * n := by push_cast; linarith
  refine (pow_le_pow_left₀ (by positivity) h3 _).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
  rw [← pow_add, add_mul, one_mul, mul_add n w, mul_one]
  exact le_of_eq (congrArg ((n : ℝ) ^ ·) (show n-w + (n*w+w) = n*w+n by omega))


private lemma bracket {R : ℕ} (hR : 0 < R) (N : ℕ) {q : ℝ} (hq : (N : ℝ)^(R*N) ≤ q) :
    ∃ n : ℕ, N ≤ n ∧ (n : ℝ)^(R*n) ≤ q ∧ q < ((n+1 : ℕ) : ℝ)^(R*(n+1)) := by
  have hex : ∃ n : ℕ, N ≤ n ∧ q < (n : ℝ)^(R*n) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) q)
    have hN : N < n := by exact_mod_cast (max_lt_iff.mp hn).1
    have hn' := Nat.zero_lt_of_lt hN
    exact ⟨n, hN.le, (max_lt_iff.mp hn).2.trans_le (le_self_pow₀ (by exact_mod_cast hn')
      (Nat.mul_pos hR hn').ne')⟩
  have h := Nat.find_spec hex
  have hN : N < Nat.find hex :=
    h.1.lt_of_ne (fun he => by rw [he] at hq; exact h.2.not_ge hq)
  refine ⟨Nat.find hex - 1, by omega, ?_, by rw [Nat.sub_add_cancel (by omega)]; exact h.2⟩
  exact le_of_not_gt fun hh => Nat.find_min hex (m := Nat.find hex - 1)
    (by omega) ⟨by omega, hh⟩

/-- All sufficiently large real dilations of the same box give a single
exceptional rational subspace. -/
theorem DiscreteBoxes.real_boxes (hD : DiscreteBoxes M)
    (hb : ∑ l, (b l + 1) < B * Fintype.card ι) :
    ∃ W : Submodule ℚ (ι → ℚ), W ≠ ⊤ ∧
      ∀ᶠ q : ℝ in atTop, ∀ x : ι → ℤ,
        (∀ l, q^B * ‖(M *ᵥ fun i => x i) l‖ ≤ q^(b l)) →
        (fun i => (x i : ℚ)) ∈ W := by
  obtain ⟨R, hR, W, hW, h⟩ := hD hb
  have he := eventually_all.mpr (fun l => next_power (b l) R)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and he)
  refine ⟨W, hW, ?_⟩
  filter_upwards [eventually_ge_atTop ((N : ℝ)^(R*N))] with q hq
  intro x hx
  obtain ⟨n, hn, hnq, hqn⟩ := bracket hR N hq
  refine (hN n hn).1 x fun l => ?_
  rw [pow_mul]
  have hq' := (show (0 : ℝ) ≤ (n : ℝ)^(R*n) by positivity).trans hnq
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnq _) (norm_nonneg _))
    (le_trans (hx l) ?_)
  refine (pow_le_pow_left₀ hq' hqn.le (b l)).trans ?_
  rw [← pow_mul]
  exact (hN n hn).2 l

/-- All sufficiently large real dilations of the same box give a single
exceptional rational subspace. -/
theorem real_boxes (hM : LinearIndependent ℂ M.row)
    (hE : ∀ i j, M i j ∈ exponentialField)
    (hb : ∑ l, (b l + 1) < B * Fintype.card ι) :
    ∃ W : Submodule ℚ (ι → ℚ), W ≠ ⊤ ∧
      ∀ᶠ q : ℝ in atTop, ∀ x : ι → ℤ,
        (∀ l, q^B * ‖(M *ᵥ fun i => x i) l‖ ≤ q^(b l)) →
        (fun i => (x i : ℚ)) ∈ W :=
  (discrete_boxes hM hE).real_boxes hb

end TruthMines.ExponentialSubspace
