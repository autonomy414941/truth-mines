module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

/-!
The nonvanishing induction for a deletion recursion with a different
remaining set for each discovered block. In AdaptiveStrip.md, a(S)
is the exponential of minus the total price of supports in S, times
the fixed price coefficient in the exponent. The geometric construction
of the recursion and the Wilson moment estimates are separate inputs.
-/

namespace AdaptiveDeletion

variable {ι κ : Type*} [DecidableEq ι]

/-- Abstract step. A short deletion T and a finite family of longer
    deletions indexed by k are compared at a positive test function. -/
public theorem step (s : Finset κ) (w z : κ → ℂ) (u : κ → ℝ)
    {a b : ℝ} (hb : 0 < b) {x y : ℂ}
    (he : x = y + ∑ k ∈ s, w k * z k)
    (ht : ∑ k ∈ s, ‖w k‖ * u k ≤ b - a)
    (hi : ∀ k ∈ s, ‖z k‖ * b ≤ ‖y‖ * u k) :
    ‖y‖ * a ≤ ‖x‖ * b := by
  have h1 : ‖y‖ ≤ ‖x‖ + ∑ k ∈ s, ‖w k * z k‖ := by
    calc
      _ = ‖x - ∑ k ∈ s, w k * z k‖ := by rw [he, add_sub_cancel_right]
      _ ≤ ‖x‖ + ‖∑ k ∈ s, w k * z k‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add_right (norm_sum_le _ _) _
  have h2 : (∑ k ∈ s, ‖w k * z k‖) * b ≤ ‖y‖ * (b - a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (norm_nonneg y))
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Complex.norm_mul]
    linarith only [mul_le_mul_of_nonneg_left (hi k hk) (norm_nonneg (w k))]
  linarith only [h2, mul_le_mul_of_nonneg_right h1 hb.le]

/-- The ratio of the modulus to the positive test function increases
    under enlargement. All block choices may depend on the allowed set
    and the selected face. -/
public theorem monotone_modulus (P : Finset ι → ℂ) (a : Finset ι → ℝ)
    (blocks : Finset ι → ι → Finset κ)
    (w : Finset ι → ι → κ → ℂ) (rest : Finset ι → ι → κ → Finset ι)
    (ha : ∀ S, 0 < a S)
    (hr : ∀ S p, p ∈ S → ∀ k ∈ blocks S p, rest S p k ⊆ S.erase p)
    (he : ∀ S p, p ∈ S →
      P S = P (S.erase p) + ∑ k ∈ blocks S p, w S p k * P (rest S p k))
    (ht : ∀ S p, p ∈ S →
      ∑ k ∈ blocks S p, ‖w S p k‖ * a (rest S p k) ≤ a (S.erase p) - a S)
    (S R : Finset ι) (h : R ⊆ S) : ‖P R‖ * a S ≤ ‖P S‖ * a R := by
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    by_cases hS : R = S
    · subst R
      exact le_rfl
    obtain ⟨p, hp, hn⟩ := (Finset.ssubset_iff_of_subset h).mp
      (show R ⊂ S from ⟨h, fun g => hS (Finset.Subset.antisymm h g)⟩)
    have small := ih (S.erase p) (Finset.erase_ssubset hp)
    have hR := small R (Finset.subset_erase.mpr ⟨h, hn⟩)
    have hT := step (blocks S p) (w S p) (fun k => P (rest S p k))
      (fun k => a (rest S p k)) (ha _) (he S p hp) (ht S p hp)
      (fun k hk => small _ (hr S p hp k hk))
    apply le_of_mul_le_mul_right _ (ha (S.erase p))
    linarith only [mul_le_mul_of_nonneg_right hR (ha S).le,
      mul_le_mul_of_nonneg_right hT (ha R).le]

/-- The normalized partition is nonzero throughout any parameter set
    satisfying the same recursion and majorant hypotheses. -/
public theorem nonzero (P : Finset ι → ℂ) (a : Finset ι → ℝ)
    (blocks : Finset ι → ι → Finset κ)
    (w : Finset ι → ι → κ → ℂ) (rest : Finset ι → ι → κ → Finset ι)
    (h0 : P ∅ = 1) (ha : ∀ S, 0 < a S)
    (hr : ∀ S p, p ∈ S → ∀ k ∈ blocks S p, rest S p k ⊆ S.erase p)
    (he : ∀ S p, p ∈ S →
      P S = P (S.erase p) + ∑ k ∈ blocks S p, w S p k * P (rest S p k))
    (ht : ∀ S p, p ∈ S →
      ∑ k ∈ blocks S p, ‖w S p k‖ * a (rest S p k) ≤ a (S.erase p) - a S)
    (S : Finset ι) : P S ≠ 0 := by
  intro hz
  have h := monotone_modulus P a blocks w rest ha hr he ht S ∅ (Finset.empty_subset S)
  rw [h0, hz, norm_zero, zero_mul] at h
  exact (mul_pos (norm_pos_iff.mpr (one_ne_zero : (1 : ℂ) ≠ 0)) (ha S)).not_ge h

end AdaptiveDeletion
