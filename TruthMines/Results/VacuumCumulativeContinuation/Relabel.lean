module

public import TruthMines.Results.VacuumCumulativeContinuation.Adapted
import Mathlib.Tactic.Ring

/-! # Preservation of signed slot permutations by covariant differentiation -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ}

abbrev jet := iteratedCovRiemannGen4

def field (g : Sym2Field4) (m : ℕ) := components g (jet g m)

theorem Region.reg (h : Region g U) (m n : ℕ) (I : Fin (m+4) → Idx) :
    ContDiffOn ℝ n (fun q => jet g m q I) U :=
  contDiffOn_iteratedCovRiemannGen4 h.domain h.vacuum.lorentzian m n
    (fun i j => (h.smooth i j).of_le (by simp)) I

theorem Region.diff_jet (h : Region g U) (hp : p ∈ U) (m : ℕ) (I : Fin (m+4) → Idx) :
    DifferentiableAt ℝ (fun q => jet g m q I) p :=
  differentiableAt_of_contDiffOn h.domain (le_refl 1) (h.reg m 1 I) hp

theorem Region.reg_field (h : Region g U) (m n : ℕ) (I : Fin (m+4) → Idx) :
    ContDiffOn ℝ n (fun q => field g m q I) U :=
  smooth_view (e := adapted g) (fun i j => (h.axes i j).of_le (by simp)) (h.reg m n) I

def permutes (σ : Equiv.Perm (Fin r)) (c : ℝ) (A : GenTensorVal4 r) : Prop :=
  ∀ I, A (I ∘ σ) = c * A I

theorem permutes.view {σ : Equiv.Perm (Fin r)} {c : ℝ} {A : GenTensorVal4 r}
    (h : permutes σ c A) (e : Axes) : permutes σ c (view e A) := by
  have he : reindexVal4 σ A = (fun I => c * A I) := funext h
  intro I
  unfold VacuumCumulativeContinuation.view
  rw [← genFrameTransform4_reindexVal4,he,genFrameTransform4_smul]

theorem Region.permutes_cov (h : Region g U) (hp : p ∈ U)
    {σ : Equiv.Perm (Fin r)} {c : ℝ} {A : GenTensorField4 r}
    (ha : ∀ q ∈ U, permutes σ c (A q)) :
    permutes (liftHeadEquiv4 σ) c (covDerivGen4 g A p) := by
  intro I
  change reindexVal4 (liftHeadEquiv4 σ) (covDerivGen4 g A p) I = _
  rw [← covDerivGen4_reindexGen4]
  have he (K : Fin r → Idx) : (fun q => reindexGen4 σ A q K) =ᶠ[𝓝 p]
      fun q => c * A q K := (h.domain.eventually_mem hp).mono fun q hq => ha q hq K
  have hed (K : Fin r → Idx) (μ : Idx) :
      pderivE4 μ (fun q => reindexGen4 σ A q K) p =
      c * pderivE4 μ (fun q => A q K) p := by
    rw [← pderivE4_const_mul]
    exact congrArg (fun d : V →L[ℝ] ℝ => d (basisE4 μ)) (he K).fderiv_eq
  unfold covDerivGen4
  rw [hed,mul_sub]
  simp_rw [fun K => (he K).self_of_nhds,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem permutes.row {σ : Equiv.Perm (Fin r)} {c : ℝ} {A : GenTensorVal4 (r+1)}
    (h : permutes (liftHeadEquiv4 σ) c A) (a : Idx) : permutes σ c (row A a) := by
  intro I
  have eq : ((Fin.cons a I : Fin (r+1) → Idx) ∘ liftHeadEquiv4 σ) =
      (Fin.cons a (I ∘ σ) : Fin (r+1) → Idx) := by
    funext k
    cases k using Fin.cases <;> rfl
  exact (congrArg A eq.symm).trans (h (Fin.cons a I))

theorem Region.deriv_zero (h : Region g U) (hp : p ∈ U) {A : GenTensorField4 r}
    (ha : ∀ q ∈ U, ∀ I, A q I = 0) (μ : Idx) (I : Fin r → Idx) :
    covDerivGen4 g A p (Fin.cons μ I) = 0 := by
  rw [covDerivGen4_cons]
  have he : (fun q => A q I) =ᶠ[𝓝 p] fun _ => 0 :=
    (h.domain.eventually_mem hp).mono fun q hq => ha q hq I
  unfold pderivE4
  rw [he.fderiv_eq]
  simp [ha p hp,fderiv_const_apply]

end TruthMines.Results.VacuumCumulativeContinuation
