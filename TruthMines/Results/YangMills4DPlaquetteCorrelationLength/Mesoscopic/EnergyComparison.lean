module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.MatrixComparison
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.TileEntropyAndGaussianCoupling
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.MaxwellRestriction

/-!
# Joint curvature comparison in a Wilson tile

The error controlled by entropy is relative to the box projection. Changing
the Gaussian rows to the exact infinite-lattice covariance on the same
probability space adds only a surface term.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {N n : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {β C : ℝ}

private theorem su_linear_sub (N : ℕ) (g f : Fin (N ^ 2 - 1) → ℝ) :
    suLinearPlaquetteMap N g - suLinearPlaquetteMap N f = suLinearPlaquetteMap N (g - f) := by
  unfold suLinearPlaquetteMap
  rw [suAlgOfCoord_sub, smul_sub, smul_sub]

/-- Mean squared errors for any choice of Maxwell rows in the coupled tile. -/
def curvatureCost (T : WilsonTileCoupling N L n β C)
    (W : BoxPlaquette (tileSide L n T.idx) →
      Fin (Fintype.card (BoxNonTreeLink (tileSide L n T.idx))) → ℝ)
    (p : BoxPlaquette (tileSide L n T.idx)) : ℝ :=
  matrixError T.P T.normal (suLinearPlaquetteMap N)
    (fun ω => boxPlaqScaledMat β _ (T.sample ω) p) (W p)

theorem curvatureCost_nonneg (T : WilsonTileCoupling N L n β C) (W) (p) :
    0 ≤ curvatureCost T W p := matrixError_nonneg

/-- One realization gives the full Maxwell covariance and an averaged
mean-square curvature approximation for the exact Wilson law. -/
theorem coupled_maxwell (T : WilsonTileCoupling N L n β C) (hN : 1 ≤ N)
    (hβ : Real.exp 1 < β) :
    let m := tileSide L n T.idx
    ∃ W : BoxPlaquette m → Fin (Fintype.card (BoxNonTreeLink m)) → ℝ,
      (∀ p q, ∑ k, W p k * W q k = infMaxwellEntry p q) ∧
      (∑ p, curvatureCost T W p) ≤
        (2 * C + 34 * ((N ^ 2 - 1 : ℕ) : ℝ)) * (n : ℝ) ^ 3 * Real.log β := by
  intro m
  have hm := tileSide_pos T.hn T.hL T.idx
  obtain ⟨W, hw, hwerr⟩ := maxwell_rows hm (tileSide_le_two_mul T.hn T.hL T.idx)
  refine ⟨W, hw, ?_⟩
  obtain ⟨hu, hb, _⟩ := boxPlaqScaledMat_control hN ((Real.exp_pos 1).trans hβ) T.sample_meas
  let D := ((N ^ 2 - 1 : ℕ) : ℝ)
  let V := fun (p : BoxPlaquette m) k => boxImBasisVec hm k p
  have hcost (p : BoxPlaquette m) : curvatureCost T W p ≤
      2 * curvatureCost T V p + 2 * D * ∑ k, (V p k - W p k) ^ 2 :=
    matrixError_change hN T.normal_mp (continuous_suLinearPlaquetteMap N)
      (hsNormSq_suLinearPlaquetteMap hN) (su_linear_sub N) (hu p) (hb p) (V p) (W p)
  refine (Finset.sum_le_sum fun p _ => hcost p).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hv : (∑ p, curvatureCost T V p) ≤ C * (n : ℝ) ^ 3 * Real.log β := T.error
  have hlog : 1 ≤ Real.log β := by
    simpa using (Real.log_le_log (Real.exp_pos 1) hβ.le)
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast T.hn
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn
  have h34 : 16 * (n : ℝ) ^ 3 + 1 ≤ 17 * (n : ℝ) ^ 3 * Real.log β := by
    have h1 := le_mul_of_one_le_right (by positivity : 0 ≤ 17 * (n : ℝ) ^ 3) hlog
    linarith only [h1, hn3]
  have hd : (∑ p, ∑ k, (V p k - W p k) ^ 2) ≤ 17 * (n : ℝ) ^ 3 * Real.log β :=
    hwerr.trans h34
  have hD : 0 ≤ D := Nat.cast_nonneg _
  change _ ≤ (2 * C + 34 * D) * (n : ℝ) ^ 3 * Real.log β
  linarith only [hv, mul_le_mul_of_nonneg_left hd hD]

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
