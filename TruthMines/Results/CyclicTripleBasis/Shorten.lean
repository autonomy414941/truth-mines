module

public import TruthMines.Results.CyclicTripleBasis.Window

/-! # Short representatives by an integral carry

Use the minimum total absolute value, as in the simultaneous directions
argument, now for an arbitrary feasible set stable under the indicated
integer moves.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.CyclicTripleBasis

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cost (x : ι → ℤ) := ∑ i, |x i|

lemma small_digits (P B : ℕ) (hP : B < P) (F : (ι → ℤ) → Prop)
    (hf : ∃ x, F x)
    (move : ∀ i : ι, ∃ c : ι → ℤ, cost c ≤ B ∧
      ∀ x, F x → ∀ e : ℤ, F (x - e • (Pi.single i (P : ℤ) + c))) :
    ∃ x, F x ∧ ∀ i, 2 * |x i| ≤ (P : ℤ) + B := by
  classical
  let G (n : ℕ) := ∃ x, F x ∧ cost x ≤ n
  have hg : ∃ n, G n := by
    obtain ⟨x, hx⟩ := hf
    exact ⟨(cost x).toNat, x, hx, Int.self_le_toNat _⟩
  obtain ⟨x, hx, hcost⟩ := Nat.find_spec hg
  refine ⟨x, hx, fun i => ?_⟩
  obtain ⟨c, hc, hm⟩ := move i
  let e : ℤ := if x i < 0 then -1 else 1
  let r := x - e • (Pi.single i (P : ℤ) : ι → ℤ)
  let y := r - e • c
  have hy : F y := by simpa only [smul_add, ← sub_sub] using hm x hx e
  have hl : cost x ≤ cost y := by
    have := Nat.find_min' hg (m := (cost y).toNat) ⟨y, hy, Int.self_le_toNat _⟩
    have hpos : 0 ≤ cost y := sum_nonneg fun _ _ => abs_nonneg _
    omega
  have hu : cost y ≤ cost r + cost c := by
    unfold cost
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have he : |e| = 1 := by unfold e; split <;> simp
    exact (abs_sub _ _).trans (by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, he, one_mul, le_refl])
  have hd : cost x - cost r = |x i| - |x i - e * P| := by
    unfold cost
    rw [← sum_sub_distrib, sum_eq_single i]
    · simp [r]
    · intro j _ hj
      simp [r, Pi.single_eq_of_ne hj]
    · simp
  by_cases h : x i < 0
  · rw [show e = -1 from ite_eq_left h, neg_one_mul, abs_of_neg h] at hd
    rw [abs_of_neg h]
    rcases le_total 0 (x i - -(P : ℤ)) with h' | h'
    · rw [abs_of_nonneg h'] at hd
      omega
    · rw [abs_of_nonpos h'] at hd
      omega
  · rw [show e = 1 from ite_eq_right h, one_mul, abs_of_nonneg (le_of_not_gt h)] at hd
    rw [abs_of_nonneg (le_of_not_gt h)]
    rcases le_total 0 (x i - (P : ℤ)) with h' | h'
    · rw [abs_of_nonneg h'] at hd
      omega
    · rw [abs_of_nonpos h'] at hd
      omega

/-- Translate signed representatives to an alphabet of the prescribed width. -/
def signed {W : ℕ} (u : Fin W) : ℤ := (u.val : ℤ) - (W / 2 : ℕ)

lemma signed_range {W : ℕ} {x : ℤ} (h : 2 * |x| < W) : ∃ u : Fin W, signed u = x := by
  have := le_abs_self x
  have := neg_le_abs x
  exact ⟨⟨(x + (W / 2 : ℕ)).toNat, by omega⟩, by unfold signed; dsimp; omega⟩

end TruthMines.Results.CyclicTripleBasis
