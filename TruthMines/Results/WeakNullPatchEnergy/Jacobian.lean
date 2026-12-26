module

public import TruthMines.Results.WeakNullPatchEnergy.Statement.Optical
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Angular Jacobians of longitudinal averages

An integration by parts identity on two-dimensional cuts. Averaging is done
*before* taking the determinant. We polarize the identity and use Fubini, so
there is no regularity assumption on a longitudinal average at a limiting cut.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy



lemma smooth_D {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (e : Plane) :
    ContDiff ℝ ∞ (D e f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma compact_D {f : Plane → ℝ} (hf : HasCompactSupport f) (e : Plane) :
    HasCompactSupport (D e f) :=
  (hf.fderiv ℝ).comp_left (g := fun L : Plane →L[ℝ] ℝ => L e) rfl

lemma D_comm {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (e b : Plane) (x : Plane) :
    D e (D b f) x = D b (D e f) x := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  unfold D
  rw [fderiv_clm_apply h (differentiableAt_const b),
    fderiv_clm_apply h (differentiableAt_const e)]
  simpa using (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) e b

lemma D_parts {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport f) (e : Plane) :
    (∫ x, f x * D e g x) = - ∫ x, D e f x * g x := by
  let : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((smooth_D hf e).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (compact_D hs e).mul_right)
    ((hf.continuous.mul (smooth_D hg e).continuous).integrable_of_hasCompactSupport hs.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_right)
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)

lemma D_pair {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport f) (e b : Plane) :
    (∫ x, D e f x * D b g x) = ∫ x, D b f x * D e g x := by
  rw [D_parts (smooth_D hf e) hg (compact_D hs e) b,
      D_parts (smooth_D hf b) hg (compact_D hs b) e]
  simp_rw [D_comm hf b e]


variable {U : Set ℝ} {X : Set Plane}

lemma mean_product (hU : IsCompact U) (hX : IsCompact X)
    (A B : Plane → ℝ → ℝ)
    (hA : ContinuousOn (Function.uncurry A) (X ×ˢ U))
    (hB : ContinuousOn (Function.uncurry B) (X ×ˢ U)) :
    (∫ x in X, (∫ u in U, A x u) * ∫ u in U, B x u) =
      ∫ z in U ×ˢ U, ∫ x in X, A x z.1 * B x z.2 := by
  let F (x : Plane) (z : Plane) := A x z.1 * B x z.2
  have hc : ContinuousOn (Function.uncurry F) (X ×ˢ (U ×ˢ U)) := by
    exact (hA.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (fun _ hx => ⟨hx.1, hx.2.1⟩)).mul
      (hB.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
      (fun _ hx => ⟨hx.1, hx.2.2⟩))
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict X).prod (volume.restrict (U ×ˢ U))) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (hX.prod (hU.prod hU))
  refine Eq.trans ?_ (integral_integral_swap hi)
  apply setIntegral_congr_fun hX.measurableSet
  intro x _
  exact (setIntegral_prod_mul (μ := volume) (ν := volume) (A x) (B x) U U).symm

/-- The two product terms in the determinant of the averaged Jacobian have equal
integral, even for different first and second rows. -/
lemma mean_jacobian (hU : IsCompact U) (hX : IsCompact X)
    (f g : ℝ → Plane → ℝ)
    (hf : ∀ u ∈ U, ContDiff ℝ ∞ (f u)) (hg : ∀ u ∈ U, ContDiff ℝ ∞ (g u))
    (hs : ∀ u ∈ U, tsupport (f u) ⊆ X)
    (hc : ∀ e, ContinuousOn (fun p : Plane × ℝ => D e (f p.2) p.1) (X ×ˢ U))
    (hd : ∀ e, ContinuousOn (fun p : Plane × ℝ => D e (g p.2) p.1) (X ×ˢ U))
    (e b : Plane) :
    (∫ x in X, (∫ u in U, D e (f u) x) * ∫ u in U, D b (g u) x) =
      ∫ x in X, (∫ u in U, D b (f u) x) * ∫ u in U, D e (g u) x := by
  rw [mean_product hU hX (fun x u => D e (f u) x) (fun x u => D b (g u) x) (hc e) (hd b),
    mean_product hU hX (fun x u => D b (f u) x) (fun x u => D e (g u) x) (hc b) (hd e)]
  apply setIntegral_congr_fun (hU.prod hU).measurableSet
  intro z hz
  have hs' := hs z.1 hz.1
  have hcf : HasCompactSupport (f z.1) := hX.of_isClosed_subset (isClosed_tsupport _) hs'
  have hz' (i j : Plane) (x : Plane) (hx : x ∉ X) :
      D i (f z.1) x * D j (g z.2) x = 0 := by
    simp [D, fderiv_of_notMem_tsupport ℝ (mt (@hs' x) hx)]
  dsimp only
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hz' e b),
    setIntegral_eq_integral_of_forall_compl_eq_zero (hz' b e)]
  exact D_pair (hf z.1 hz.1) (hg z.2 hz.2) hcf e b

end TruthMines.Results.WeakNullPatchEnergy
