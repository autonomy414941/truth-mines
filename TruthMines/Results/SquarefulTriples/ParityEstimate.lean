module

public import TruthMines.Results.SquarefulTriples.ParityErrors

/-!
# The estimates used by additive convolution
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

structure Expansion (P : ℕ → Prop) (a b L R : ℝ) : Prop where
  pos : 0 < L
  cap : L ≤ R
  first : |a| ≤ L
  next : |b| ≤ L
  crude : ∀ t : ℝ, 0 ≤ t → total P t ≤ L*t^((1:ℝ)/2)
  estimate : ∀ t : ℝ, 0 ≤ t → |total P t - a*t^((1:ℝ)/2) - b*t^((1:ℝ)/3)| ≤ R*t^((1:ℝ)/5)

lemma lead_pos (e : Bool) (d : ℕ) : 0 < lead e d :=
  mul_pos (mul_pos leading_pos (mass_pos _ _)) (parity_pos e (by norm_num))

lemma next_neg (e : Bool) (d : ℕ) : nextTerm e d < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos second_neg (mass_pos _ _)) (parity_pos e (by norm_num))

lemma cap_by_parity {r a : ℝ} (e : Bool) {d : ℕ} (hr : 0 < r) (hu : r ≤ 1)
    (ha : |a| ≤ majorant * weight mainWeight d) : |a * parity e r| ≤ sizeCap d := by
  rw [abs_mul,abs_of_pos (parity_pos e hr),sizeCap]
  refine (mul_le_mul ha (parity_le e hr hu) (parity_pos e hr).le
    (mul_pos majorant_pos (main_pos d)).le).trans ?_
  linarith [mul_pos majorant_pos (main_pos d)]

theorem side_expansion (e : Bool) {d : ℕ} (hd : Squarefree d) (hc : Nat.Coprime 2 d) :
    Expansion (side e d) (lead e d) (nextTerm e d) (sizeCap d) (errorCap d) where
  pos := sizeCap_pos d
  cap := sizeCap_le d
  first := cap_by_parity e (by norm_num) (by norm_num)
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (coeffs_bound d))
  next := cap_by_parity e (by norm_num) (by norm_num)
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (coeffs_bound d))
  crude _ := side_bound hd hc e
  estimate _ := error_bound hd hc e

end SquarefulTriples.Hyperbola
