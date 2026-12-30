/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.VonMisesFisherPoincare.Latitude
public import TruthMines.Core.Probability.VonMisesFisherPoincare.PolarCoordinates
public import TruthMines.Core.Probability.VonMisesFisherPoincare.PolarDecomposition
public import TruthMines.Core.MeasureTheory.OrthogonalHaar
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHaarProbability

/-!
# Exact sphere disintegration at the polar latitude

Averaging over the rotations of the last coordinates disintegrates
normalized spherical surface measure into uniform transversal spheres.
The radial marginal is the actual cap-law latitude measure.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Probability.VonMisesFisher

open Real Set Filter _root_.MeasureTheory
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
open TruthMines.Core.Geometry.SphericalRotationalAverage
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section

local notation "E" => EuclideanSpace ℝ

/-- The actual orthogonal action on the sphere. -/
def orthSphereAct {n : ℕ} (g : Orth n) (x : Metric.sphere (0 : E (Fin n)) 1) :
    Metric.sphere (0 : E (Fin n)) 1 :=
  sphereMap (orthToLinearIsometryEquiv g) x

theorem orthSphereAct_val {n : ℕ} (g : Orth n) (x : Metric.sphere (0 : E (Fin n)) 1) :
    (orthSphereAct g x).1 = orthApply g x.1 := by
  exact orthToLinearIsometryEquiv_apply g x.1

theorem continuous_orthSphereAct (n : ℕ) :
    Continuous (fun p : Orth n × Metric.sphere (0 : E (Fin n)) 1 =>
      orthSphereAct p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : Orth n × Metric.sphere (0 : E (Fin n)) 1 =>
    orthApply p.1 p.2.1)
  exact continuous_orthApply.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- The Haar orbit average is the normalized sphere integral, for
any starting point of the orbit. -/
theorem integral_orthSphereAct {n : ℕ} [NeZero n]
    {F : Metric.sphere (0 : E (Fin n)) 1 → ℝ} (hF : Continuous F)
    (x : Metric.sphere (0 : E (Fin n)) 1) :
    (∫ g, F (orthSphereAct g x) ∂orthHaar n) =
      ∫ y, F y ∂uniformSphere (E (Fin n)) := by
  let μ := orthHaar n
  let ν := uniformSphere (E (Fin n))
  let : μ.IsMulRightInvariant := compactProbability_isMulRightInvariant μ
  have hnorm (y : Metric.sphere (0 : E (Fin n)) 1) : ‖y.1‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using y.2
  have hconst (y : Metric.sphere (0 : E (Fin n)) 1) :
      (∫ g, F (orthSphereAct g y) ∂μ) = ∫ g, F (orthSphereAct g x) ∂μ := by
    obtain ⟨g₀,hg₀⟩ := exists_orth_apply_eq (hnorm x) (hnorm y)
    have hpoint : ∀ g, orthSphereAct g y = orthSphereAct (g * g₀) x := by
      intro g
      apply Subtype.ext
      simp only [orthSphereAct_val,orthApply_mul,hg₀]
    simp_rw [hpoint]
    exact integral_mul_right_eq_self (μ := μ) (fun g : Orth n => F (orthSphereAct g x)) g₀
  have hinv (g : Orth n) :
      (∫ y, F (orthSphereAct g y) ∂ν) = ∫ y, F y ∂ν := by
    have hm := (continuous_sphereMap (orthToLinearIsometryEquiv g)).measurable
    have h := integral_map hm.aemeasurable
      (hF.aestronglyMeasurable (μ := ν.map (sphereMap (orthToLinearIsometryEquiv g))))
    rw [map_uniformSphere] at h
    exact h.symm
  have hprod : Integrable (fun p : Orth n × Metric.sphere (0 : E (Fin n)) 1 =>
      F (orthSphereAct p.1 p.2)) (μ.prod ν) :=
    (hF.comp (continuous_orthSphereAct n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ _y : Metric.sphere (0 : E (Fin n)) 1,
        (∫ g, F (orthSphereAct g x) ∂μ) ∂ν := by simp [μ,ν]
    _ = ∫ y, (∫ g, F (orthSphereAct g y) ∂μ) ∂ν :=
      integral_congr_ae (ae_of_all _ fun y => (hconst y).symm)
    _ = ∫ g, (∫ y, F (orthSphereAct g y) ∂ν) ∂μ :=
      (integral_integral_swap hprod).symm
    _ = _ := by simp [hinv,μ,ν]

/-- Extend an orthogonal map by the identity in the first coordinate. -/
def blockOrthogonal {n : ℕ} (R : E (Fin n) ≃ₗᵢ[ℝ] E (Fin n)) :
    E (Fin (n + 1)) ≃ₗᵢ[ℝ] E (Fin (n + 1)) where
  toFun x := joinCoord n (x 0) (R (splitCoord n x).2)
  invFun x := joinCoord n (x 0) (R.symm (splitCoord n x).2)
  left_inv x := by
    simp only [splitCoord_joinCoord,joinCoord_zero,LinearIsometryEquiv.symm_apply_apply]
    exact joinCoord_splitCoord n x
  right_inv x := by
    simp only [splitCoord_joinCoord,joinCoord_zero,LinearIsometryEquiv.apply_symm_apply]
    exact joinCoord_splitCoord n x
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have hs : (splitCoord n (x + y)).2 =
          (splitCoord n x).2 + (splitCoord n y).2 := rfl
      simp only [joinCoord_succ, hs, map_add, PiLp.add_apply]
  map_smul' r x := by
    apply WithLp.ofLp_injective 2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have hs : (splitCoord n (r • x)).2 =
          r • (splitCoord n x).2 := rfl
      simp only [joinCoord_succ, hs, map_smul, PiLp.smul_apply, RingHom.id_apply]
  norm_map' x := by
    have h := norm_sq_joinCoord n (x 0) (R (splitCoord n x).2)
    rw [R.norm_map, ← norm_sq_splitCoord] at h
    change ‖joinCoord n (x 0) (R (splitCoord n x).2)‖ = ‖x‖
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def blockSphereAct {n : ℕ} (g : Orth n)
    (x : Metric.sphere (0 : E (Fin (n + 1))) 1) : Metric.sphere (0 : E (Fin (n + 1))) 1 :=
  sphereMap (blockOrthogonal (orthToLinearIsometryEquiv g)) x

theorem blockSphereAct_val {n : ℕ} (g : Orth n)
    (x : Metric.sphere (0 : E (Fin (n + 1))) 1) :
    (blockSphereAct g x).1 = joinCoord n (x.1 0) (orthApply g (splitCoord n x.1).2) := by
  rfl

theorem continuous_blockSphereAct (n : ℕ) :
    Continuous (fun p : Orth n × Metric.sphere (0 : E (Fin (n + 1))) 1 =>
      blockSphereAct p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : Orth n × Metric.sphere (0 : E (Fin (n + 1))) 1 =>
    joinCoord n (p.2.1 0) (orthApply p.1 (splitCoord n p.2.1).2))
  exact (joinCoordCLM n).continuous.comp
    (((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_orthApply.comp (continuous_fst.prodMk
        (continuous_snd.comp ((continuous_splitCoord n).comp
          (continuous_subtype_val.comp continuous_snd))))))

theorem blockSphereAct_polarSphere (n : ℕ) (g : Orth n) (θ : ℝ)
    (y : Metric.sphere (0 : E (Fin n)) 1) :
    blockSphereAct g (polarSphere n θ y) = polarSphere n θ (orthSphereAct g y) := by
  apply Subtype.ext
  rw [blockSphereAct_val]
  change joinCoord n (joinCoord n (Real.cos θ) (Real.sin θ • y.1) 0)
      (orthApply g (splitCoord n (joinCoord n (Real.cos θ) (Real.sin θ • y.1))).2) =
      joinCoord n (Real.cos θ) (Real.sin θ • (orthSphereAct g y).1)
  rw [joinCoord_zero,splitCoord_joinCoord,orthApply_smul,orthSphereAct_val]

theorem exists_polarSphere_latitude (n : ℕ) (x : Metric.sphere (0 : E (Fin (n + 2))) 1) :
    ∃ y : Metric.sphere (0 : E (Fin (n + 1))) 1,
      polarSphere (n + 1) (sphereLatitude n x) y = x := by
  let z := (splitCoord (n + 1) x.1).2
  let θ := sphereLatitude n x
  have hx : ‖x.1‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using x.2
  have hcoord := abs_le.mp ((abs_coord_le_norm x.1 0).trans_eq hx)
  have hcos : Real.cos θ = x.1 0 := Real.cos_arccos hcoord.1 hcoord.2
  have hθ : θ ∈ Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have hnorm : ‖z‖ = Real.sin θ := by
    have h := norm_sq_splitCoord (n + 1) x.1
    rw [hx,one_pow] at h
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    apply (sq_eq_sq₀ (norm_nonneg z) hsin).mp
    rw [← hcos] at h
    exact (by linarith [Real.sin_sq_add_cos_sq θ] : ‖z‖ ^ 2 = Real.sin θ ^ 2)
  obtain ⟨y,hy,hyz⟩ : ∃ y : E (Fin (n + 1)), ‖y‖ = 1 ∧ ‖z‖ • y = z := by
    by_cases hz : z = 0
    · exact ⟨e0 (n+1),norm_e0 _,by simp [hz]⟩
    · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hn]
      · rw [smul_smul,mul_inv_cancel₀ hn,one_smul]
  refine ⟨⟨y,by simpa only [Metric.mem_sphere,dist_zero_right] using hy⟩,?_⟩
  apply Subtype.ext
  change joinCoord (n + 1) (Real.cos θ) (Real.sin θ • y) = x.1
  rw [hcos,← hnorm,hyz]
  exact joinCoord_splitCoord (n+1) x.1

/-- Full latitude/angular integral decomposition for the native surface
measure. No independence hypothesis is assumed for a point of the sphere. -/
theorem integral_uniformSphere_polar (n : ℕ)
    {F : Metric.sphere (0 : E (Fin (n + 2))) 1 → ℝ} (hF : Continuous F) :
    (∫ x, F x ∂uniformSphere (E (Fin (n + 2)))) =
      ∫ θ, (∫ y, F (polarSphere (n + 1) θ y) ∂uniformSphere (E (Fin (n + 1))))
        ∂uniformLatitude n := by
  let μ := orthHaar (n+1)
  let ν := uniformSphere (E (Fin (n+2)))
  let H : ℝ × Metric.sphere (0 : E (Fin (n+1))) 1 → ℝ :=
    fun p => F (polarSphere (n+1) p.1 p.2)
  let A := polarAverage (uniformSphere (E (Fin (n+1)))) H
  have hA : Continuous A := continuous_polarAverage _ (hF.comp (continuous_polarSphere _))
  have hx (x : Metric.sphere (0 : E (Fin (n+2))) 1) :
      (∫ g, F (blockSphereAct g x) ∂μ) = A (sphereLatitude n x) := by
    obtain ⟨y,hy⟩ := exists_polarSphere_latitude n x
    calc
      _ = ∫ g, F (polarSphere (n+1) (sphereLatitude n x) (orthSphereAct g y)) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun g => congrArg F
          ((congrArg (blockSphereAct g) hy.symm).trans
            (blockSphereAct_polarSphere (n+1) g (sphereLatitude n x) y))
      _ = _ := integral_orthSphereAct
        (hF.comp ((continuous_polarSphere (n+1)).comp (continuous_const.prodMk continuous_id))) y
  have hinv (g : Orth (n+1)) :
      (∫ x, F (blockSphereAct g x) ∂ν) = ∫ x, F x ∂ν := by
    let R := blockOrthogonal (orthToLinearIsometryEquiv g)
    have hm := (continuous_sphereMap R).measurable
    have h := integral_map hm.aemeasurable
      (hF.aestronglyMeasurable (μ := ν.map (sphereMap R)))
    rw [map_uniformSphere] at h
    exact h.symm
  have hi : Integrable (fun p : Orth (n+1) × Metric.sphere (0 : E (Fin (n+2))) 1 =>
      F (blockSphereAct p.1 p.2)) (μ.prod ν) :=
    (hF.comp (continuous_blockSphereAct _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ g, (∫ x, F (blockSphereAct g x) ∂ν) ∂μ := by simp [hinv,μ,ν]
    _ = ∫ x, (∫ g, F (blockSphereAct g x) ∂μ) ∂ν := integral_integral_swap hi
    _ = ∫ x, A (sphereLatitude n x) ∂ν := integral_congr_ae (ae_of_all _ hx)
    _ = ∫ θ, A θ ∂uniformLatitude n := by
      rw [← integral_map (continuous_sphereLatitude n).measurable.aemeasurable hA.aestronglyMeasurable,
        map_sphereLatitude_uniformSphere]

end
end TruthMines.Core.Probability.VonMisesFisher
