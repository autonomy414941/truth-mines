-- SPDX-License-Identifier: MIT
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Rat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Discrete exceptional boxes imply the Archimedean linear-form inequality

The already used generic implication from exceptional spaces at discrete
scales to real boxes, finitely many rounded product boxes and the
Archimedean product conclusion. The actual construction of discrete boxes
for a coefficient field remains with its corresponding proof.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Shared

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

section Rounding

variable {A : ℕ} {q : ℝ} {w : ι → ℕ} {v : ι → ℝ}

/-- If rounding reaches the lower cutoff anywhere, even the largest
permitted values of all other coordinates are harmless. -/
private lemma clipped (hB : (A+1) * Fintype.card ι < B) (hw : ∀ i, w i ≤ B + A)
    {i : ι} (hi : w i = 0) : ∑ l, (w l + 1) < B * Fintype.card ι := by
  classical
  have hh : (∑ l, (w l + 1)) + (B+A) ≤ ∑ _l : ι, (B+A+1) := by
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun _ : ι => B+A+1) (mem_univ i),
      add_assoc, hi, zero_add, add_comm 1]
    exact Nat.add_le_add_right (sum_le_sum fun l _ => Nat.add_le_add_right (hw l) _) _
  rw [sum_const, card_univ, smul_eq_mul, mul_comm, add_assoc B, add_mul] at hh
  omega

private lemma uncut (hq : 1 < q)
    (hp : q^(2 * Fintype.card ι) * (∏ i, v i) < 1)
    (hm : ∀ i, q^(w i) ≤ q * (q^B * v i)) :
    ∑ i, (w i + 1) < B * Fintype.card ι := by
  have hq' := zero_lt_one.trans hq
  apply (pow_lt_pow_iff_right₀ hq).mp
  rw [← prod_pow_eq_pow_sum]
  have h (i : ι) : q^(w i + 1) ≤ q^2 * (q^B * v i) := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (hm i) hq'.le).trans (by ring_nf; exact le_rfl)
  refine (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h i).trans_lt ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, ← pow_mul, ← pow_mul,
    mul_left_comm]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hp
    (show 0 < q^(B * Fintype.card ι) by positivity)

private lemma round_weights (hB : (A+1) * Fintype.card ι < B) (hq : 1 < q)
    (hv : ∀ i, v i ≤ q^A) (hp : q^(2 * Fintype.card ι) * (∏ i, v i) < 1) :
    ∃ w : ι → ℕ, (∀ i, w i ≤ B+A) ∧ (∑ i, (w i + 1) < B * Fintype.card ι) ∧
      ∀ i, q^B * v i ≤ q^(w i) := by
  classical
  have hq' := zero_lt_one.trans hq
  have ht (i) : q^B * v i ≤ q^(B+A) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (hv i) (by positivity)
  have he (i) : ∃ n : ℕ, q^B * v i ≤ q^n := ⟨_, ht i⟩
  let w (i) := Nat.find (he i)
  have hw (i) : w i ≤ B+A := Nat.find_min' (he i) (ht i)
  refine ⟨w, hw, ?_, fun i => Nat.find_spec (he i)⟩
  by_cases hz : ∃ i, w i = 0
  · obtain ⟨i, hi⟩ := hz
    exact clipped hB hw hi
  refine uncut hq hp fun i => ?_
  have hi : w i ≠ 0 := fun h => hz ⟨i,h⟩
  have hh : q^(w i - 1) < q^B * v i :=
    lt_of_not_ge (Nat.find_min (he i) (m := w i - 1) (by change w i - 1 < w i; omega))
  nth_rw 1 [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left hh.le hq'.le


/-- The subspaces can be fixed simultaneously for all boxes, at all
sufficiently large scales. -/
theorem DiscreteBoxes.product_boxes (hD : DiscreteBoxes M) (A : ℕ) :
    ∃ W : Finset (Submodule ℚ (ι → ℚ)), (∀ w ∈ W, w ≠ ⊤) ∧
      ∀ᶠ q : ℝ in atTop, ∀ x : ι → ℤ,
        (∀ l, ‖(M *ᵥ fun i => x i) l‖ ≤ q^A) →
        q^(2 * Fintype.card ι) * (∏ i, ‖(M *ᵥ fun j => x j) i‖) < 1 →
        ∃ w ∈ W, (fun i => (x i : ℚ)) ∈ w := by
  classical
  let B := (A+1) * Fintype.card ι + 1
  let T : Finset (ι → ℕ) := (Fintype.piFinset (fun _ => range (B+A+1))).filter
    (fun b => ∑ i, (b i + 1) < B * Fintype.card ι)
  have hc (b : T) : ∑ i, (b.val i + 1) < B * Fintype.card ι :=
    (mem_filter.mp b.property).2
  choose W hW hw using fun b : T => hD.real_boxes (hc b)
  refine ⟨univ.image W, ?_, ?_⟩
  · intro w hw
    obtain ⟨b, _, rfl⟩ := mem_image.mp hw
    exact hW b
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_all.mpr hw] with q hq h
  intro x hx hp
  obtain ⟨b, hb, hs, he⟩ := round_weights (B := B) (Nat.lt_succ_self _) hq hx hp
  have ht : b ∈ T := mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
    mem_range.mpr (Nat.lt_succ_of_le (hb i)), hs⟩
  exact ⟨_, mem_image_of_mem W (mem_univ ⟨b, ht⟩), h ⟨b, ht⟩ x he⟩

end Rounding

private lemma forms_bound (x : ι → ℤ) (i : ι) (h : ∑ j, ‖M i j‖ ≤ ‖x‖) :
    ‖(M *ᵥ fun j => x j) i‖ ≤ ‖x‖^2 := by
  rw [sq]
  refine (norm_sum_le _ (fun j => M i j * (x j : ℂ))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [norm_mul, Complex.norm_intCast, ← Int.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg _)

private lemma power_saving {H ε P : ℝ} {k L : ℕ} (hH : 1 < H) (hL : (k : ℝ) < ε * L)
    (hp : P ≤ H^(-ε)) : (H^((L : ℝ)⁻¹))^k * P < 1 := by
  have hH' : 0 < H := zero_lt_one.trans hH
  have hL' : (0 : ℝ) < L := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg _)
    rw [hz, mul_zero] at hL
    exact (Nat.cast_nonneg _).not_gt hL
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp (by positivity)) ?_
  rw [Real.rpow_neg hH'.le, ← div_eq_mul_inv, div_lt_one (by positivity),
    ← Real.rpow_mul_natCast hH'.le, inv_mul_eq_div]
  exact Real.rpow_lt_rpow_of_exponent_lt hH ((div_lt_iff₀ hL').mpr hL)

private lemma large_vectors (hD : DiscreteBoxes M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Finset (Submodule ℚ (ι → ℚ))) (H : ℝ), (∀ w ∈ W, w ≠ ⊤) ∧
      ∀ x : ι → ℤ, H ≤ ‖x‖ → (∏ i, ‖(M *ᵥ fun j => x j) i‖) ≤ ‖x‖ ^ (-ε) →
        ∃ w ∈ W, (fun j => (x j : ℚ)) ∈ w := by
  let k := 2 * Fintype.card ι
  obtain ⟨L, hL⟩ := exists_nat_gt ((k : ℝ) / ε)
  have hL' : 0 < L := by exact_mod_cast lt_of_le_of_lt (by positivity : 0 ≤ (k : ℝ) / ε) hL
  have hL'' : (k : ℝ) < ε * L := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hL
  obtain ⟨W, hW, h⟩ := hD.product_boxes (2*L)
  have hh := (tendsto_rpow_atTop (by positivity : 0 < (L : ℝ)⁻¹)).eventually h
  have hm := eventually_all.mpr fun i => eventually_ge_atTop (∑ j, ‖M i j‖)
  obtain ⟨H, hH⟩ := eventually_atTop.1 ((eventually_gt_atTop (1 : ℝ)).and (hm.and hh))
  refine ⟨W, H, hW, fun x hx hp => ?_⟩
  obtain ⟨h1, hm', hh'⟩ := hH ‖x‖ hx
  refine hh' x (fun i => ?_) (power_saving h1 hL'' hp)
  rw [mul_comm 2 L, pow_mul, Real.rpow_inv_natCast_pow (norm_nonneg _) hL'.ne']
  exact forms_bound x i (hm' i)

/-- Discrete weighted boxes imply the Archimedean product inequality. -/
theorem DiscreteBoxes.subspace_theorem (hD : DiscreteBoxes M) (hd : 2 ≤ Fintype.card ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Finset (Submodule ℚ (ι → ℚ)), (∀ w ∈ W, w ≠ ⊤) ∧
      ∀ x : ι → ℤ, x ≠ 0 → (∏ i, ‖(M *ᵥ fun j => x j) i‖) ≤ ‖x‖ ^ (-ε) →
        ∃ w ∈ W, (fun j => (x j : ℚ)) ∈ w := by
  classical
  obtain ⟨W, H, hW, h⟩ := large_vectors hD hε
  let T := (isCompact_closedBall (0 : ι → ℤ) H).finite_of_discrete.toFinset
  let V (x : ι → ℤ) : Submodule ℚ (ι → ℚ) := ℚ ∙ (fun j => (x j : ℚ))
  refine ⟨W ∪ T.image V, ?_, ?_⟩
  · intro w hw
    rcases mem_union.mp hw with hw|hw
    · exact hW w hw
    obtain ⟨x, _, rfl⟩ := mem_image.mp hw
    have hs : finrank ℚ (V x) ≤ 1 :=
      finrank_span_le_card ({fun j => (x j : ℚ)} : Set (ι → ℚ))
    intro he
    rw [he, finrank_top] at hs
    have : Fintype.card ι ≤ 1 := by simpa using hs
    omega
  · intro x _ hp
    rcases le_total H ‖x‖ with hx|hx
    · obtain ⟨w, hw, hmem⟩ := h x hx hp
      exact ⟨w, mem_union_left _ hw, hmem⟩
    · have ht : x ∈ T := by simpa [T, Metric.mem_closedBall] using hx
      exact ⟨V x, mem_union_right _ (mem_image_of_mem V ht), Submodule.mem_span_singleton_self _⟩

end TruthMines.Core.NumberTheory.Transcendence.Shared
