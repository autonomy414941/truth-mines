module

public import TruthMines.Results.VacuumCumulativeContinuation.Adapted
import Mathlib.Tactic.Ring

/-! # Reconstructing spacetime currents from the moving axes -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

variable {g : Sym2Field4} {U : Set V} {p : V} {F : V → Idx → ℝ}

def vector (g : Sym2Field4) (F : V → Idx → ℝ) (q : V) (μ : Idx) :=
  ∑ b, adapted g q b μ * F q b

def divergence (g : Sym2Field4) (Y : V → Idx → ℝ) (p : V) :=
  ∑ i, covDerivVec4 g Y p i i

theorem Region.smooth_vector (h : Region g U)
    (hf : ∀ a, ContDiffOn ℝ 1 (fun q => F q a) U) (μ : Idx) :
    ContDiffOn ℝ 1 (fun q => vector g F q μ) U :=
  ContDiffOn.sum fun b _ => ((h.axes b μ).of_le (by simp)).mul (hf b)

theorem Region.cov_vector (h : Region g U) (hp : p ∈ U)
    (hf : ∀ b, DifferentiableAt ℝ (fun q => F q b) p) (μ ν : Idx) :
    covDerivVec4 g (vector g F) p μ ν =
      ∑ b, (adapted g p b ν * pderivE4 μ (fun q => F q b) p +
        covDerivVec4 g (fun q => adapted g q b) p μ ν * F p b) := by
  unfold covDerivVec4 vector
  have hd (b : Idx) := h.diff hp (h.axes b ν)
  rw [pderivE4_finset_sum _ (fun b _ => (hd b).fun_mul (hf b))]
  simp_rw [fun b => pderivE4_mul (hd b) (hf b),Finset.mul_sum]
  rw [Finset.sum_comm (f := fun κ b => christoffel4 g p ν μ κ * (adapted g p b κ * F p b)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [← mul_assoc (christoffel4 g p ν μ _),← Finset.sum_mul]
  ring

theorem Region.div_axes (h : Region g U) (hp : p ∈ U) (b : Idx) :
    (∑ μ, covDerivVec4 g (fun q => adapted g q b) p μ μ) =
      ∑ a, gamma g p a b a := by
  unfold gamma
  rw [Finset.sum_comm (f := fun a μ => adapted g p a μ * omega g p μ b a)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp_rw [mul_comm (adapted g p _ μ)]
  exact h.recover hp _ μ

theorem Region.div_components (h : Region g U) (hp : p ∈ U)
    (hf : ∀ b, DifferentiableAt ℝ (fun q => F q b) p) :
    divergence g (vector g F) p =
      ∑ a, (derivAlong g p a (fun q => F q a) + ∑ b, gamma g p a b a * F p b) := by
  unfold divergence
  simp_rw [h.cov_vector hp hf]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,h.div_axes hp,derivAlong]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun b a => gamma g p a b a * F p b)]

theorem Region.div_density (h : Region g U) (hp : p ∈ U)
    (hf : ∀ b, ContDiffOn ℝ 1 (fun q => F q b) U) :
    ∑ μ, pderivE4 μ (fun q => Real.sqrt (- (g q).det) * vector g F q μ) p =
      Real.sqrt (- (g p).det) * divergence g (vector g F) p :=
  pderiv_sqrt_neg_det_mul_vec_eq_covDiv4 h.domain
    (fun i j => (h.smooth i j).of_le (by simp)) h.vacuum.lorentzian hp
    (fun μ => ((h.smooth_vector hf μ).contDiffAt
      (h.domain.mem_nhds hp)).differentiableAt one_ne_zero)

end TruthMines.Results.VacuumCumulativeContinuation
