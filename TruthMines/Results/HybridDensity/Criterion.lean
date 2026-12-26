module

public import TruthMines.Results.HybridDensity.Exponents
public import TruthMines.Results.HybridDensity.SampleError
import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.ZeroFree

/-!
# A simultaneous first moment criterion

The zero-free input for the correlation matrix is discharged here using
Core's theorem for arbitrary finite order Dirichlet characters. The
resulting estimate applies to both coefficient choices without further
analytic assumptions.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open TruthMines.Core.NumberTheory.Analytic

private theorem take_square {P E e J D M X Y W : ℝ} (hE : 1 ≤ E) (he : 0 ≤ e) (he' : e ≤ E)
    (hJ : 0 ≤ J) (hD : 0 < D) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hP : P ^ 2 ≤ e * (J * (D * (J * X + Y))))
    (hx : X ≤ W ^ 2) (hy : Y ≤ J * W ^ 2 * M) :
    P ≤ (1 + E * D * (1 + M)) * J * W := by
  let L := E * D * (1 + M)
  have hl : 0 ≤ L := by unfold L; positivity
  have h0 : 0 ≤ (1 + L) * J * W := by positivity
  have hle : P ^ 2 ≤ ((1 + L) * J * W) ^ 2 := by
    calc
      _ ≤ e * (J * (D * (J * X + Y))) := hP
      _ ≤ e * (J * (D * (J * W ^ 2 + J * W ^ 2 * M))) := by gcongr
      _ ≤ E * (J * (D * (J * W ^ 2 + J * W ^ 2 * M))) := by gcongr
      _ = L * (J * W) ^ 2 := by unfold L; ring
      _ ≤ (1 + L) ^ 2 * (J * W) ^ 2 := by gcongr; nlinarith
      _ = _ := by ring
  exact le_of_sq_le_sq hle h0

variable {d k : ℕ} {F : Family d} {η ε σ₀ : ℝ}

/-- The two coefficient sequences and every height shift are covered by a
single constant. The two scalar inequalities describe the contributions
of the displaced line and of the residue respectively. -/
def bandCriterion (F : Family d) (k : ℕ) (η C : ℝ) : Prop :=
  ∀ (S : Finset Mark) (T σ : ℝ), Sample F S T σ → auxiliary η ≤ σ →
    ∀ (b : Mark → ℝ) (β v X Y W : ℝ) (a : ℕ → ℂ),
    auxiliary η ≤ β → (∀ p ∈ S, β ≤ b p ∧ b p ≤ 1) →
    1 ≤ X → X ≤ Y → 0 ≤ W →
    (a = ⇑F.a ∨ a = remainderCoeff F.a F.b X) →
    X ^ (-η) * T ^ (2 * saving η) ≤ W ^ 2 →
    Y ^ residueExp β η * T ^ η ≤ S.card * W ^ 2 →
    bandSum S b v a k X Y ≤ C * S.card * W

theorem band_criterion (hf : F.Admissible) (hp : Margins d η σ₀ ε) (hk : 5 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ bandCriterion F k η C := by
  have hη := hp.pos
  obtain ⟨D, hD, hd⟩ := gram_bound (ι := Mark) hη (by linarith [hp.small])
    (by exact mul_pos (by norm_num) (saving_pos hp.pos)) hp.loss_le_one hk
    (fun _ _ χ _ hw => poleFreeLFunction_ne_zero χ hw)
  obtain ⟨E, hE, hea, hec⟩ := hf.energy_bound hη
  obtain ⟨A, hA, hg, hl⟩ := hf.strip_bound
  let M := rowConstant * ((Real.log (A * 4 ^ (2 * d) * A) + ((2 * d : ℕ) : ℝ) / η) /
    Real.log (30 / 29))
  have hm : 0 ≤ M := by
    have hx : 1 ≤ A * 4 ^ (2 * d) * A :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by norm_num))) hA
    exact mul_nonneg rowConstant_nonneg (div_nonneg
      (add_nonneg (Real.log_nonneg hx) (by positivity)) (Real.log_nonneg (by norm_num)))
  refine ⟨1 + E * D * (1 + M), le_add_of_nonneg_right (by positivity), ?_⟩
  intro S T σ hs hσ b β v X Y W a hβ hb hX hXY hW ha hw1 hw2
  have ht := hs.height
  have hy := hX.trans hXY
  have hc (j : Mark) (_ : j ∈ S) : crowd S Prod.fst ordinate j ≤ M * T ^ η := by
    refine crowd_bound (F := F.L) (m := 2 * d) ht hA hη hs.budget ?_
      hs.index (fun p hj => hf.differentiable_L (hs.member p hj))
      (fun p hj => hl _ (hs.member p hj)) (fun p hj => hg _ (hs.member p hj)) j
    exact fun p hj => ⟨by linarith [hp.alpha_lower, (hs.strip p hj).1], (hs.strip p hj).2⟩
  have hu := hd S Prod.fst ordinate b T (M * T ^ η) β ht hβ hs.level_le hs.height_le
    hb hc v a ⌈Y⌉₊ X Y hX hXY (Nat.le_ceil Y)
  have he : energy a η ⌈Y⌉₊ ≤ E := by
    rcases ha with rfl | rfl
    · exact hea _
    · exact hec _ _
  have he0 : 0 ≤ energy a η ⌈Y⌉₊ := Finset.sum_nonneg fun _ _ => by positivity
  refine take_square hE he0 he (by positivity) hD hm hW hu hw1 ?_
  rw [mul_comm M, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw2 hm

end TruthMines.Results.HybridDensity

