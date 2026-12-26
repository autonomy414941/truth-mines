/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.SpinThree.DiracLichnerowicz
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Expansion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Real Dirac energy current

The divergence is the ordinary trace of the genuine metric connection.
The Bochner and Dirac-current identities follow from the local
Lichnerowicz formula and metric and Clifford compatibility. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set
open scoped ContDiff Manifold Topology BigOperators RealInnerProductSpace
namespace TruthMines.Core.Geometry.Lorentzian.SpinThree
open scoped TruthMines.Core.Geometry.Lorentzian.SpinThree

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "SmoothSpin" f => ContMDiff I₀ 𝓘(ℝ,Spinor) ∞ f
local notation "SmoothReal" f => ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f

theorem inner_smooth (ψ φ : M → Spinor) (hp : SmoothSpin ψ) (hf : SmoothSpin φ) :
    SmoothReal (fun q => ⟪ψ q,φ q⟫) := by
  have h : ContDiff ℝ ∞ (fun x : Spinor × Spinor => ⟪x.1,x.2⟫) :=
    contDiff_fst.inner ℝ contDiff_snd
  exact h.contMDiff.comp (hp.prodMk_space hf)

namespace FramedGeometry
variable (A : FramedGeometry E M)

/-- Reconstruct a spatial tangent field from its ordinary frame coordinates. -/
def fieldOf (v : Fin 3 → M → ℝ) : Field :=
  fun p => ∑ i, v i p • A.frame i p

theorem component_fieldOf (v : Fin 3 → M → ℝ) (p : M) (i : Fin 3) :
    A.component p (A.fieldOf v p) i = v i p := by
  simp [component_eq_coord,fieldOf,frame,map_sum,map_smul,Module.Basis.coord_apply,smul_eq_mul,Finsupp.single_apply]

theorem fieldOf_smooth (v : Fin 3 → M → ℝ) (hv : ∀ i, SmoothReal (v i)) :
    CMDiff ∞ (T% (A.fieldOf v)) := by
  have h (i : Fin 3) : CMDiff ∞ (T% (fun p => v i p • A.frame i p)) :=
    ContMDiff.smul_section (hv i) (A.frame_smooth i)
  have hh := ContMDiff.add_section (ContMDiff.add_section (h 0) (h 1)) (h 2)
  change CMDiff ∞ (T% (fun p => v 0 p • A.frame 0 p + v 1 p • A.frame 1 p +
      v 2 p • A.frame 2 p)) at hh
  simpa only [fieldOf,Fin.sum_univ_three] using hh

/-- Divergence of the genuine tangent field in a moving orthonormal
frame. The second term is exactly the real Levi-Civita correction. -/
theorem divergence_components (V : Field) (hV : CMDiff ∞ (T% V)) (p : M) :
    NullOptics.expansion A.cov V p =
      ∑ i, (dir (A.frame i) (fun q => A.component q (V q) i) p +
        ∑ j, A.gamma p (A.frame i p) i j * A.component p (V p) j) := by
  unfold NullOptics.expansion
  rw [LinearMap.trace_eq_matrix_trace ℝ (A.basis p)]
  change (∑ i, LinearMap.toMatrix (A.basis p) (A.basis p) (A.cov V p).toLinearMap i i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply]
  change (A.basis p).coord i (A.cov V p (A.frame i p)) = _
  rw [← A.component_eq_coord]
  change _ = mfderiv I₀ 𝓘(ℝ,ℝ) (A.g.pairField V (A.frame i)) p (A.frame i p) + _
  have hf : MDiffAt (T% (A.frame i)) p := (A.frame_smooth i p).mdifferentiableAt (by simp)
  have ha := A.compatible p V (A.frame i) ((hV p).mdifferentiableAt (by simp)) hf (A.frame i p)
  rw [ha]
  change A.component p (A.cov V p (A.frame i p)) i =
    A.component p (A.cov V p (A.frame i p)) i +
      A.g.form p (A.cov (A.frame i) p (A.frame i p)) (V p) + _
  rw [A.metric_components p (A.cov (A.frame i) p (A.frame i p)) (V p)]
  have hc : (∑ j, A.gamma p (A.frame i p) j i * A.component p (V p) j) =
      - ∑ j, A.gamma p (A.frame i p) i j * A.component p (V p) j := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [A.gamma_skew p (A.frame i p) j i,neg_mul]
  change _ = _ + (∑ j, A.gamma p (A.frame i p) j i * A.component p (V p) j) + _
  rw [hc]
  ring

/-- Weighted divergence is the actual covariant divergence with the
ordinary scalar product rule. -/
theorem divergence_fieldOf (v : Fin 3 → M → ℝ) (hv : ∀ i, SmoothReal (v i)) (p : M) :
    NullOptics.expansion A.cov (A.fieldOf v) p =
      ∑ i, (dir (A.frame i) (v i) p + ∑ j, A.gamma p (A.frame i p) i j * v j p) := by
  rw [A.divergence_components _ (A.fieldOf_smooth v hv)]
  simp only [A.component_fieldOf]

/-- Spin divergence of a spatial covector with spinor values, expressed
in the orthonormal frame. -/
def spinDivergence (B : Fin 3 → M → Spinor) (p : M) : Spinor :=
  ∑ i, (A.spinAlong (A.frame i) (B i) p +
    ∑ j, A.gamma p (A.frame i p) i j • B j p)

theorem spinDivergence_add (B C : Fin 3 → M → Spinor)
    (hB : ∀ i, SmoothSpin (B i)) (hC : ∀ i, SmoothSpin (C i)) (p : M) :
    A.spinDivergence (fun i q => B i q + C i q) p =
      A.spinDivergence B p + A.spinDivergence C p := by
  simp only [spinDivergence,A.spinAlong_add _ _ _ (hB _) (hC _), smul_add,Finset.sum_add_distrib]
  abel

theorem spinDivergence_gradient (ψ : M → Spinor) (p : M) :
    A.spinDivergence (fun i => A.spinAlong (A.frame i) ψ) p = - A.roughLaplacian ψ p := by
  rw [roughLaplacian,neg_neg]
  unfold spinDivergence spinHessian
  apply Finset.sum_congr rfl
  intro i _
  rw [A.spinAt_frame_components]
  have h : (∑ j, A.gamma p (A.frame i p) i j • A.spinAlong (A.frame j) ψ p) =
      - ∑ j, A.gamma p (A.frame i p) j i • A.spinAlong (A.frame j) ψ p := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [A.gamma_skew p (A.frame i p) i j,neg_smul]
  change _ + _ = _ - ∑ j, A.gamma p (A.frame i p) j i • A.spinAlong (A.frame j) ψ p
  rw [h,sub_eq_add_neg]

theorem spinDivergence_cliff (ψ : M → Spinor) (hψ : SmoothSpin ψ) (p : M) :
    A.spinDivergence (fun i q => cliff i * ψ q) p = A.dirac ψ p := by
  unfold spinDivergence dirac
  apply Finset.sum_congr rfl
  intro i _
  rw [A.spinAlong_cliff (A.frame i) i ψ hψ]
  have h : (∑ j, A.gamma p (A.frame i p) j i • cliff j) * ψ p =
      - ∑ j, A.gamma p (A.frame i p) i j • (cliff j * ψ p) := by
    rw [Finset.sum_mul,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [A.gamma_skew p (A.frame i p) j i,neg_smul,neg_mul,smul_mul_assoc]
  rw [h]
  abel

/-- Current divergence by the genuine metric and spin product rules. -/
theorem pairing_divergence (B : Fin 3 → M → Spinor) (hB : ∀ i, SmoothSpin (B i))
    (ψ : M → Spinor) (hψ : SmoothSpin ψ) (p : M) :
    NullOptics.expansion A.cov (A.fieldOf (fun i q => ⟪B i q,ψ q⟫)) p =
      ⟪A.spinDivergence B p,ψ p⟫ +
        ∑ i, ⟪B i p,A.spinAlong (A.frame i) ψ p⟫ := by
  rw [A.divergence_fieldOf _ (fun i => inner_smooth _ _ (hB i) hψ)]
  unfold spinDivergence
  simp only [A.spinAlong_inner _ _ _ (hB _) hψ, sum_inner,inner_add_left,real_inner_smul_left,
    Finset.sum_add_distrib]
  ring

def spinNormSq (ψ : M → Spinor) (p : M) : ℝ := ⟪ψ p,ψ p⟫

def gradientNormSq (ψ : M → Spinor) (p : M) : ℝ :=
  ∑ i, ⟪A.spinAlong (A.frame i) ψ p,A.spinAlong (A.frame i) ψ p⟫

/-- The unweighted current dU+2b, b_i=Re⟨C_i Dψ,ψ⟩. -/
def currentComponent (ψ : M → Spinor) (i : Fin 3) (p : M) : ℝ :=
  dir (A.frame i) (spinNormSq ψ) p + 2 * ⟪cliff i * A.dirac ψ p,ψ p⟫

def diracCurrent (ψ : M → Spinor) : Field := A.fieldOf (A.currentComponent ψ)

theorem normSq_dir (ψ : M → Spinor) (hψ : SmoothSpin ψ) (p : M) (i : Fin 3) :
    dir (A.frame i) (spinNormSq ψ) p = 2 * ⟪A.spinAlong (A.frame i) ψ p,ψ p⟫ := by
  unfold spinNormSq
  rw [A.spinAlong_inner _ _ _ hψ hψ,real_inner_comm (ψ p)]
  ring

theorem currentComponent_eq (ψ : M → Spinor) (hψ : SmoothSpin ψ) (i : Fin 3) (p : M) :
    A.currentComponent ψ i p =
      2 * ⟪A.spinAlong (A.frame i) ψ p + cliff i * A.dirac ψ p,ψ p⟫ := by
  rw [currentComponent,A.normSq_dir ψ hψ,inner_add_left]
  ring

theorem currentComponent_smooth (ψ : M → Spinor) (hψ : SmoothSpin ψ) (i : Fin 3) :
    SmoothReal (A.currentComponent ψ i) := by
  have h : SmoothSpin (fun p => A.spinAlong (A.frame i) ψ p + cliff i * A.dirac ψ p) := by
    change SmoothSpin (A.spinAlong (A.frame i) ψ + (fun _ => cliff i) * A.dirac ψ)
    exact (A.spinAlong_smooth _ (A.frame_smooth i) ψ hψ).add
      (contMDiff_const.mul (A.dirac_smooth ψ hψ))
  have h2 : SmoothReal (fun p => 2 * ⟪A.spinAlong (A.frame i) ψ p + cliff i * A.dirac ψ p,ψ p⟫) :=
    contMDiff_const.mul (inner_smooth _ _ h hψ)
  have he : A.currentComponent ψ i =
      fun p => 2 * ⟪A.spinAlong (A.frame i) ψ p + cliff i * A.dirac ψ p,ψ p⟫ :=
    funext fun p => A.currentComponent_eq ψ hψ i p
  rw [he]
  exact h2

/-- Twice the classical Witten current-divergence identity, as in
Chruściel, *Lectures on Energy in General Relativity*, equations (3.2.2),
(3.2.13), and (3.2.14), including the genuine
scalar curvature term and the ordinary covariant divergence. -/
theorem unweighted_dirac_energy (ψ : M → Spinor) (hψ : SmoothSpin ψ) (p : M) :
    NullOptics.expansion A.cov (A.diracCurrent ψ) p =
      2 * A.gradientNormSq ψ p - 2 * spinNormSq (A.dirac ψ) p +
        A.scalarCurvature p / 2 * spinNormSq ψ p := by
  let C (i : Fin 3) := A.spinAlong (A.frame i) ψ
  let B (i : Fin 3) := fun q => cliff i * A.dirac ψ q
  have hC (i : Fin 3) : SmoothSpin (C i) := A.spinAlong_smooth _ (A.frame_smooth i) ψ hψ
  have hB (i : Fin 3) : SmoothSpin (B i) := contMDiff_const.mul (A.dirac_smooth ψ hψ)
  let v (i : Fin 3) := fun q => ⟪C i q+B i q,ψ q⟫
  have hv (i : Fin 3) : SmoothReal (v i) := inner_smooth _ _ ((hC i).add (hB i)) hψ
  have hpair := A.pairing_divergence (fun i q => C i q+B i q)
    (fun i => (hC i).add (hB i)) ψ hψ p
  change NullOptics.expansion A.cov (A.fieldOf v) p = _ at hpair
  rw [A.spinDivergence_add C B hC hB] at hpair
  have hG : A.spinDivergence C p = - A.roughLaplacian ψ p := A.spinDivergence_gradient ψ p
  have hD : A.spinDivergence B p = A.dirac (A.dirac ψ) p :=
    A.spinDivergence_cliff (A.dirac ψ) (A.dirac_smooth ψ hψ) p
  rw [hG,hD,A.lichnerowicz ψ hψ] at hpair
  simp only [neg_add_cancel_left,real_inner_smul_left] at hpair
  have hcross : ∑ i, ⟪B i p,C i p⟫ = - spinNormSq (A.dirac ψ) p := by
    simp only [B,cliff_skew,C,spinNormSq]
    rw [Finset.sum_neg_distrib,← inner_sum]
    rfl
  have hj : A.diracCurrent ψ = A.fieldOf (fun i q => 2 * v i q) := by
    unfold diracCurrent
    congr 1
    funext i q
    exact A.currentComponent_eq ψ hψ i q
  have hv2 (i : Fin 3) : SmoothReal (fun q => 2*v i q) := by
    change SmoothReal ((fun _ : M => (2:ℝ)) * v i)
    exact contMDiff_const.mul (hv i)
  rw [hj,A.divergence_fieldOf _ hv2]
  have hd (i : Fin 3) : dir (A.frame i) (fun q => 2 * v i q) p = 2 * dir (A.frame i) (v i) p := by
    simpa [smul_eq_mul,dir_const] using dir_smul (A.frame i) (fun _ => (2:ℝ)) (v i)
      contMDiff_const (hv i) p
  simp only [hd]
  have he : (∑ i, (2 * dir (A.frame i) (v i) p +
      ∑ j, A.gamma p (A.frame i p) i j * (2 * v j p))) =
      2 * NullOptics.expansion A.cov (A.fieldOf v) p := by
    rw [A.divergence_fieldOf v hv,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,hpair]
  simp only [inner_add_left,Finset.sum_add_distrib, hcross, C, gradientNormSq,spinNormSq]
  ring

end FramedGeometry
end TruthMines.Core.Geometry.Lorentzian.SpinThree
end
