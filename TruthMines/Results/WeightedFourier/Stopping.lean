module

public import TruthMines.Results.WeightedFourier.Modulus

/-!
# The first annulus where the moment alone suffices
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

open Finset

/-- At the last radius the weighted moment controls the tail. Every earlier
annulus requires information from the observed discrepancy. -/
structure Stop (W : Profile) (F : ℝ) (k : ℕ) : Prop where
  pos : 0 < F
  last : 1 ≤ F * W.atLevel k
  earlier : ∀ i < k, F * W.atLevel i < 1

structure Cut (W : Profile) (u D F : ℝ) (k : ℕ) : Prop extends Stop W F k where
  budget : D * W.partialSum u k ≤ F ^ (1+u)

namespace Profile

variable (W : Profile) {u D : ℝ}

lemma prefix_length (hu : 0 < u) (hD : 0 < D) (n : ℕ)
    (h : W.modulus u D * W.atLevel n < 1) :
    (n:ℝ) ≤ W.modulus u D / D := by
  let F := W.modulus u D
  have hf : 0 < F := W.modulus_pos u hD
  have hl : (n:ℝ) * F^u ≤ W.partialSum u (n+1) := by
    calc
      _ ≤ ∑ _i ∈ range (n+1), F^u := by
        rw [sum_const,card_range,nsmul_eq_mul]
        gcongr; omega
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
        have hw : F * W.atLevel i ≤ 1 :=
          (mul_le_mul_of_nonneg_left (W.level_mono hi') hf.le).trans h.le
        have hx := (le_div_iff₀ (W.level_pos i)).mpr hw
        rw [Real.rpow_neg (W.level_pos _).le,← one_div,← Real.one_rpow u,
          ← Real.div_rpow zero_le_one (W.level_pos _).le]
        exact Real.rpow_le_rpow hf.le hx hu.le
  have he : D * (n * F^u) ≤ F^(1+u) :=
    (mul_le_mul_of_nonneg_left hl hD.le).trans (W.prefix_cap hu hD n h)
  rw [← mul_assoc,Real.rpow_add hf,Real.rpow_one] at he
  rw [le_div_iff₀' hD]
  exact le_of_mul_le_mul_right he (by positivity)

theorem cut (hu : 0 < u) (hD : 0 < D) :
    ∃ k : ℕ, Cut W u D (W.modulus u D) k := by
  have he : ∃ k : ℕ, 1 ≤ W.modulus u D * W.atLevel k := by
    obtain ⟨n,hn⟩ := exists_nat_gt (W.modulus u D / D)
    exact ⟨n,le_of_not_gt fun h => hn.not_ge (W.prefix_length hu hD n h)⟩
  let k := Nat.find he
  have hl (i : ℕ) (hi : i < k) : W.modulus u D * W.atLevel i < 1 :=
    lt_of_not_ge (Nat.find_min he hi)
  refine ⟨k,⟨W.modulus_pos u hD,Nat.find_spec he,hl⟩,?_⟩
  cases hk : k with
  | zero =>
    simp only [partialSum,range_zero,sum_empty,mul_zero]
    exact Real.rpow_nonneg (W.modulus_pos u hD).le _
  | succ n => exact W.prefix_cap hu hD n (hl n (by rw [hk]; omega))

end Profile

end TruthMines.WeightedFourier
