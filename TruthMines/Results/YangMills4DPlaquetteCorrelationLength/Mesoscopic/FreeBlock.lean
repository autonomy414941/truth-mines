module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.JointCoupling
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.TimeBlocks
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.AveragedRows

/-!
# Free moments of a normalized block

The Gaussian mean at each plaquette is D/4 for D independent
colours. After centering, each block of m distinct plaquettes has
bounded variance with normalization 1/√m, uniformly in m.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

variable {m : ℕ} {b : Fin 4 → ℕ}

def colourDim (N : ℕ) : ℝ := ((N ^ 2 - 1 : ℕ) : ℝ)

theorem colourDim_nonneg (N : ℕ) : 0 ≤ colourDim N := Nat.cast_nonneg _

/-- The free covariance for N² − 1 independent Maxwell colours. -/
def wickValue (N : ℕ) (p q : BoxPlaquette b) : ℝ :=
  (colourDim N / 2) * infMaxwellEntry p q ^ 2

/-- Subtract the free one-site mean before summing. -/
def centerBlock (N m : ℕ) := block m (colourDim N / 4)

private theorem mean_value (N : ℕ) (p : Slots m → BoxPlaquette b) (i : Slots m) :
    maxwellTest N p (fun x => x i) = colourDim N / 4 := by
  unfold maxwellTest gaussianEnergies colourDim
  rw [integral_gaussianHalfNormSq]
  simp_rw [fun t : ℝ => sq t, maxwellFactor_gram, maxwell_entry_diag]
  ring

theorem free_block_mean (N : ℕ) (p : Slots m → BoxPlaquette b) (a : Fin 2) :
    maxwellTest N p (fun x => centerBlock N m x a) = 0 := by
  let D := N ^ 2 - 1
  let X := gaussianEnergies D (fun i => maxwellFactor b (p i))
  let P := stdNormalPi (BoxPlaquette b × Fin D)
  change (∫ ω, block m (colourDim N / 4) (X ω) a ∂P) = _
  have hi (i : Slots m) : Integrable (fun ω => X ω i) P :=
    integrable_gaussianHalfNormSq D _
  rw [block_expectation _ _ hi]
  have he (i : Fin m) : (∫ ω, X ω (a, i) ∂P) = colourDim N / 4 := mean_value N p (a, i)
  simp [he]

theorem free_block_product (N : ℕ) (p : Slots m → BoxPlaquette b) (a d : Fin 2) :
    maxwellTest N p (fun x => centerBlock N m x a * centerBlock N m x d) =
      (∑ i : Fin m, ∑ j : Fin m, wickValue N (p (a, i)) (p (d, j))) / m := by
  let D := N ^ 2 - 1
  let X := gaussianEnergies D (fun i => maxwellFactor b (p i))
  let P := stdNormalPi (BoxPlaquette b × Fin D)
  have hi (i : Slots m) : Integrable (fun ω => X ω i) P :=
    integrable_gaussianHalfNormSq D _
  have hp (i j : Slots m) : Integrable (fun ω => X ω i * X ω j) P :=
    integrable_gaussianHalfNormSq_mul D _ _
  have hc := block_covariance (colourDim N / 4) a d hi hp
  have he (z : Fin 2) : (∫ ω, block m (colourDim N / 4) (X ω) z ∂P) = 0 :=
    free_block_mean N p z
  rw [he a, zero_mul, sub_zero] at hc
  refine hc.trans ?_
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hw := cov_gaussianHalfNormSq_eq_wick D (maxwellFactor b (p (a, i)))
    (maxwellFactor b (p (d, j)))
  rw [maxwellFactor_gram] at hw
  exact hw

/-- Distinctness is required within a block. The blocks may overlap. -/
theorem free_block_second (N : ℕ) (p : Slots m → BoxPlaquette b)
    (hp : ∀ a, Function.Injective (fun i => p (a, i))) (hm : 0 < m) (a : Fin 2) :
    maxwellTest N p (fun x => centerBlock N m x a ^ 2) ≤ colourDim N := by
  simp_rw [fun t : ℝ => sq t]
  rw [free_block_product, div_le_iff₀ (by positivity)]
  have hd := colourDim_nonneg N
  have hl (i : Fin m) : (∑ j : Fin m, wickValue N (p (a, i)) (p (a, j))) ≤ colourDim N := by
    unfold wickValue
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (row_sum _ (hp a) (p (a, i)))
      (by positivity : 0 ≤ colourDim N / 2)).trans ?_
    linarith only [hd]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm (colourDim N)] using Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
