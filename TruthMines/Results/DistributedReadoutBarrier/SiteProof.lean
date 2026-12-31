module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.SiteBound
public import TruthMines.Results.DistributedReadoutBarrier.PhysicalProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A full-space low-energy witness from site weights and the four encoding branches. -/

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

open Layer
open scoped Matrix.Norms.L2Operator

private theorem squared {α : Type} [Fintype α] [DecidableEq α]
    {H : Op α} {δ : ℝ} (h : ‖H‖ ≤ δ) (v : α → ℂ) :
    vectorNormSq (H *ᵥ v) ≤ δ ^ 2 * vectorNormSq v := by
  rw [Matrix.cstar_norm_def] at h
  have h1 := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α) H).le_of_opNorm_le h (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mass, Matrix.ofLp_toEuclideanCLM, mul_pow, mass] at h2
  exact h2

public theorem site_load_verified : Claim.site_load := by
  intro α σ _ _ _ G F L a ε η k he hg hf hc hw hl
  classical
  have hn (b c : Fin 2) :=
    Layer.load_bound (G := G b) (F := F c) he (hg b) (hf c) (hc b c)
  have hz : 2 * Real.sqrt (k * η / 8 / Real.sqrt 2) =
      Real.sqrt (k * η / (2 * Real.sqrt 2)) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  rw [← hz]
  exact mixed_witness_verified α _ _ _ _ _ _ (fun b => half_hermitian (G b))
    (fun c => half_hermitian (F c)) hw hl (by positivity) (fun b c => squared (hn b c))

end
end TruthMines.Results.DistributedReadoutBarrier
