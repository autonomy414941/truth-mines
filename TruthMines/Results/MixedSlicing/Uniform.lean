module

public import TruthMines.Results.MixedSlicing.Beam
public import TruthMines.Results.MixedSlicing.Slab

/-!
# A uniform Lipschitz bound in terms of support radius and height
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}
variable {f g h : ℝ → ℂ} {F G : 𝓢(Space d,ℂ)} {C D : ℝ}

def gradient (F G : 𝓢(Space d,ℂ)) (e : Space d) (s : ℝ) :=
  ∫ y, G y * ridgeGrad F e (s-⟪y,e⟫)

lemma beam_deriv (hd : 1 ≤ d) (he : ‖e‖ = 1) (hf : Damped (ridgeGrad F e) B)
    (G : 𝓢(Space d,ℂ)) (s : ℝ) : HasDerivAt (beam F G e) (gradient F G e s) s := by
  obtain ⟨A,C,D,h⟩ := traces F d
  have ha := (h e he).1.bound (d-1) (Nat.sub_le ..)
  have hc := ridge_cont he F
  have hi : Integrable (fun y => G y * ridge F e (s-⟪y,e⟫)) :=
    G.integrable.mul_bdd (by fun_prop) (ae_of_all _ (fun y => ha.osc _))
  rw [show beam F G e = _ from funext (beam_kernel F G he)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u y => G y * ridge F e (u-⟪y,e⟫))
    (F' := fun u y => G y * ridgeGrad F e (u-⟪y,e⟫))
    (x₀ := s) univ_mem (Eventually.of_forall fun _ => by fun_prop) hi
    (by have := hf.cont; fun_prop)
    (ae_of_all _ fun y u _ => ?_) (G.integrable.norm.mul_const B)
    (ae_of_all _ fun y u _ => ?_)).2
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hf.uniform _) (norm_nonneg _)
  have hv := (ridge_deriv hd he F (u-⟪y,e⟫)).scomp u
    ((hasDerivAt_id' u).sub_const ⟪y,e⟫)
  rw [one_smul] at hv
  exact hv.const_mul (G y)

lemma gradient_bound (hd : 1 ≤ d) (he : ‖e‖ = 1) (hf : Damped (ridgeGrad F e) B)
    (hR : 0 < R) (hL : 0 ≤ L) (hs : ∀ y, R < ‖y‖ → G y = 0)
    (hg : ∀ y, ‖G y‖ ≤ L) (s : ℝ) :
    ‖gradient F G e s‖ ≤ B * slabFactor d * R^(d-1) * L := by
  let k (y : Space d) := G y * ridgeGrad F e (s-⟪y,e⟫)
  have hc : Continuous k := by have := hf.cont; unfold k; fun_prop
  have hi : Continuous (fun y : Space d => L*B*shade (s-⟪y,e⟫)) := by fun_prop
  have h0 (y : Space d) (hy : y ∉ closedBall (0 : Space d) R) : k y = 0 := by
    simp only [mem_closedBall,dist_zero_right,not_le] at hy
    unfold k
    rw [hs _ hy,zero_mul]
  change ‖∫ y, k y‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    (hc.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (hi.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) measurableSet_closedBall
    fun y _ => ?_).trans ?_)
  · unfold k
    rw [norm_mul,mul_assoc]
    exact mul_le_mul (hg _) (hf.bound _) (norm_nonneg _) hL
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (slab hd he hR s) (mul_nonneg hL hf.nn)).trans_eq (by ring)

def LipschitzTest (f : ℝ → ℂ) (L : ℝ) : Prop :=
  ∀ s t, ‖f s - f t‖ ≤ L * |s-t|

lemma lipschitz_of_gradient (h : ∀ s, HasDerivAt f (g s) s) (hb : ∀ s, ‖g s‖ ≤ L) :
    LipschitzTest f L := by
  intro s t
  rw [← Real.norm_eq_abs]
  exact (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (h s).hasDerivWithinAt) (fun s _ => hb s) (mem_univ t) (mem_univ s)

lemma uniform_lip (hd : 2 ≤ d) (F : 𝓢(Space d,ℂ)) :
    ∃ B, 0 ≤ B ∧ ∀ {e}, ‖e‖ = 1 → ∀ {R L : ℝ}, 0 < R → 0 ≤ L →
      ∀ {G : 𝓢(Space d,ℂ)}, (∀ y, R < ‖y‖ → G y = 0) → (∀ y, ‖G y‖ ≤ L) →
        LipschitzTest (beam F G e) (B * R^(d-1) * L) := by
  obtain ⟨B,hB,h⟩ := ridgeGrad_bound hd F
  refine ⟨B * slabFactor d, mul_nonneg hB (slabFactor_nn _),fun {e} he R L hR hL G hs hg =>
    lipschitz_of_gradient (beam_deriv (by omega) he (h e he) G)
      (gradient_bound (by omega) he (h e he) hR hL hs hg)⟩

end TruthMines.MixedSlicing
