module

public import TruthMines.Results.Green87LowerMeasure.Atoms

/-! Two estimates for adding entries to the list. We exclude every collision
in the sparse prefix, and only control the average number in the tail. -/
@[expose] public section

noncomputable section
namespace TruthMines.Results.Green87LowerMeasure
open Finset

def overlap (a : List ℤ) (x : ℤ) : Finset ℤ :=
  sums a ∩ (sums a).image (x + ·)

lemma sums_cons (x : ℤ) (a : List ℤ) :
    (sums (x :: a)).card + (overlap a x).card = 2 * (sums a).card := by
  rw [sums, overlap, card_union_add_card_inter, card_image_of_injective _ (add_right_injective x)]
  omega

lemma sums_bound (a : List ℤ) : (sums a).card ≤ 2 ^ a.length := by
  induction a with
  | nil => simp [sums]
  | cons x a ih =>
    rw [List.length_cons, pow_succ]
    have := sums_cons x a
    omega

lemma tau_le (a : List ℤ) : tau a ≤ 1 := by
  rw [tau, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast sums_bound a

private lemma overlap_eq (a : List ℤ) (x : ℤ) :
    ((overlap a x).card : ℝ) = ∑ u ∈ sums a,
      if x ∈ (sums a).image (u - ·) then (1:ℝ) else 0 := by
  rw [sum_boole]
  suffices overlap a x = (sums a).filter (fun u => x ∈ (sums a).image (u - ·)) by rw [this]
  ext u
  simp only [overlap, mem_inter, mem_image, mem_filter]
  exact and_congr_right fun _ => exists_congr fun v => and_congr_right fun _ => by omega

lemma expected_overlap (i : ℕ) (a : List ℤ) :
    ∑ k ∈ range (2^(i+1)), atom i k * ((overlap a ((k:ℤ)+1)).card : ℝ)
      ≤ (2:ℝ)^a.length * (2^a.length * (8 / 2^i)) := by
  simp_rw [overlap_eq, Finset.mul_sum]
  rw [sum_comm]
  have h : ((sums a).card : ℝ) ≤ 2 ^ a.length := by exact_mod_cast sums_bound a
  calc
    _ ≤ ∑ _u ∈ sums a, ((2:ℝ)^a.length * (8 / 2^i)) := by
      apply sum_le_sum
      intro u _
      simp only [mul_ite, mul_one, mul_zero]
      refine (mass_le i _).trans ?_
      gcongr
      exact le_trans (Nat.cast_le.mpr card_image_le) h
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      gcongr

def cost (i : ℕ) (a : List ℤ) : ℝ := 2^a.length * (8 / (2:ℝ)^i)

lemma expected_tau (i : ℕ) (a : List ℤ) :
    tau a - cost i a ≤ ∑ k ∈ range (2^(i+1)), atom i k * tau (((k:ℤ)+1) :: a) := by
  have he (x : ℤ) : tau (x :: a) =
      tau a - (overlap a x).card / ((2:ℝ)^a.length * 2) := by
    have hh : ((sums (x :: a)).card:ℝ) + (overlap a x).card = 2 * (sums a).card :=
      by exact_mod_cast sums_cons x a
    rw [tau, tau, List.length_cons, pow_succ]
    field_simp
    linarith
  simp_rw [he, mul_sub, ← mul_div_assoc]
  rw [sum_sub_distrib, ← Finset.sum_mul, atom_total, one_mul, ← Finset.sum_div]
  refine sub_le_sub le_rfl ?_
  rw [div_le_iff₀ (by positivity)]
  refine (expected_overlap i a).trans ?_
  unfold cost
  have hp : 0 ≤ (2:ℝ)^a.length * (2^a.length * (8 / 2^i)) := by positivity
  linarith

lemma draws_affine (i j : ℕ) (f : List ℤ → ℝ) (a : List ℤ) (v b : ℝ)
    (hb : 0 ≤ b) (hf : ∀ a' : List ℤ, a'.length = a.length + j →
      v - b * (1 - tau a') ≤ f a') :
    v - b * (1 - tau a + ((2:ℝ)^j - 1) * cost i a) ≤ draws i f j a := by
  induction j generalizing a with
  | zero => simpa [draws] using hf a rfl
  | succ j ih =>
    rw [draws]
    let w := v - b * (1 + ((2:ℝ)^j - 1) * (2 * cost i a))
    calc
      _ = 1 * w + b * (tau a - cost i a) := by rw [pow_succ]; unfold w; ring
      _ ≤ (∑ k ∈ range (2^(i+1)), atom i k) * w +
          b * ∑ k ∈ range (2^(i+1)), atom i k * tau (((k:ℤ)+1)::a) := by
        rw [atom_total]
        gcongr
        exact expected_tau i a
      _ ≤ _ := by
        rw [Finset.sum_mul, Finset.mul_sum, ← sum_add_distrib]
        apply sum_le_sum
        intro k _
        let x : ℤ := k + 1
        have h := ih (x :: a) (by intro a' h'; apply hf; simp only [List.length_cons] at h'; omega)
        have he : cost i (x :: a) = 2 * cost i a := by
          simp only [cost, List.length_cons, pow_succ]
          ring
        rw [he] at h
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (atom_nonneg i k))
        unfold w x
        ring

end TruthMines.Results.Green87LowerMeasure
