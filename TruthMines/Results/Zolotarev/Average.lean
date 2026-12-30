module

public import TruthMines.Results.Zolotarev.Directional

/-!
# A cap estimate uniform in dimension and derivative order
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open scoped ContDiff

section
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]

lemma integrable_sections {f : X → Y → ℝ} {a : X → ℝ}
    (hm : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν))
    (hf : ∀ x y, 0 ≤ f x y)
    (hi : ∀ x, Integrable (f x) ν)
    (ha : Integrable a μ) (hb : ∀ᵐ x ∂μ, (∫ y, f x y ∂ν) ≤ a x) :
    Integrable (Function.uncurry f) (μ.prod ν) := by
  refine (integrable_prod_iff hm).mpr
    ⟨ae_of_all _ hi,ha.mono' hm.norm.integral_prod_right' ?_⟩
  filter_upwards [hb] with x hx
  simp only [Function.uncurry,Real.norm_of_nonneg (hf _ _),
    Real.norm_of_nonneg (integral_nonneg (hf x))]
  exact hx

end

variable {d n : ℕ} {R L : ℝ} {v ξ : Space d}

lemma cap (ξ : Space d) :
    ∃ c : Space d, ball c (1/4) ⊆ ball 0 1 ∧ ∀ v ∈ ball c (1/4), ‖ξ‖/2 ≤ |⟪ξ,v⟫| := by
  by_cases hz : ξ = 0
  · exact ⟨0,ball_subset_ball (by norm_num),by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  let c := (3 / (4 * ‖ξ‖)) • ξ
  have hc : ‖c‖ = 3/4 := by
    unfold c
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp
  have he : ⟪ξ,c⟫ = 3/4 * ‖ξ‖ := by
    unfold c
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨c,fun v hv => ?_,fun v hv => ?_⟩
  · rw [mem_ball,dist_zero_right]
    rw [mem_ball,dist_eq_norm] at hv
    linarith [norm_le_norm_sub_add v c]
  · have hs := abs_real_inner_le_norm ξ (c-v)
    rw [inner_sub_right,he,norm_sub_rev] at hs
    rw [mem_ball,dist_eq_norm] at hv
    refine le_trans ?_ (le_abs_self _)
    nlinarith [(le_abs_self _).trans hs]

def powerEnergy (f : 𝓢(Space d, ℂ)) (p : ℕ) (ξ : Space d) :=
  freq ξ ^ p * ‖𝓕 f ξ‖

lemma powerEnergy_nn (f : 𝓢(Space d, ℂ)) (p : ℕ) (ξ : Space d) : 0 ≤ powerEnergy f p ξ :=
  mul_nonneg (pow_nonneg (freq_nonneg _) _) (norm_nonneg _)

lemma cap_energy (f : 𝓢(Space d, ℂ)) (p : ℕ) (ξ : Space d) :
    (1/4:ℝ)^d * unitVolume (Space d) * (powerEnergy f p ξ / 2^p)^2 ≤
      ∫ v in ball (0:Space d) 1, ray f p v ξ := by
  obtain ⟨c,hs,hb⟩ := cap ξ
  have hi : IntegrableOn (fun v => ray f p v ξ) (ball (0:Space d) 1) volume :=
    ((show Continuous (fun v => ray f p v ξ) by unfold ray; fun_prop).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  refine le_trans ?_ (setIntegral_mono_set hi (ae_of_all _ (fun _ => sq_nonneg _))
    (ae_of_all _ fun _ => @hs _))
  have hk : IntegrableOn (fun _ => (powerEnergy f p ξ / 2^p)^2) (ball c (1/4)) volume :=
    integrableOn_const measure_ball_lt_top.ne
  refine le_trans ?_ (setIntegral_mono_on hk (hi.mono_set hs) measurableSet_ball ?_)
  · rw [setIntegral_const,smul_eq_mul,ball_real _ _ (by norm_num),finrank_euclideanSpace_fin]
  intro v hv
  unfold ray powerEnergy freq
  rw [mul_div_right_comm,← div_pow,mul_div_assoc]
  gcongr
  exact hb _ hv

theorem power_estimate {f : Space d → ℝ} (h : Smooth f n L) (hR : 0 < R)
    (hs : vanishes f R) :
    let F := pack (supp hs) h.regular
    Integrable (fun ξ => powerEnergy F n ξ ^ 2) ∧
    (∫ ξ, powerEnergy F n ξ ^ 2) ≤ (2^n * L)^2 * ((8*R)^d * unitVolume (Space d)) := by
  intro F
  let V := unitVolume (Space d)
  let A := L^2 * ((2*R)^d * V)
  let B := ball (0:Space d) 1
  let μ : Measure (Space d) := volume.restrict B
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hb : ∀ᵐ v ∂μ, (∫ ξ, ray F n v ξ) ≤ A := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := B) measurableSet_ball] with v hv
    exact ray_bound h hR hs (mem_ball_zero_iff.mp hv).le
  have hi : Integrable (Function.uncurry (ray F n)) (μ.prod volume) :=
    integrable_sections (by unfold Function.uncurry ray; fun_prop) (fun _ _ => sq_nonneg _)
      (ray_int F n) (integrable_const A) hb
  have hv : 0 < V := unitVolume_pos _
  let M := (4:ℝ)^d / V * (2^n)^2
  have hm : 0 ≤ M := by unfold M; positivity
  have hc : Integrable (fun ξ => M * ∫ v, ray F n v ξ ∂μ) :=
    hi.integral_prod_right.const_mul M
  have hl (ξ : Space d) : powerEnergy F n ξ ^ 2 ≤ M * ∫ v, ray F n v ξ ∂μ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap_energy F n ξ) hm)
    change _ ≤ (4^d/V*(2^n)^2) * ((1/4:ℝ)^d * V * _)
    rw [div_pow (1:ℝ),one_pow]
    field_simp
    exact le_rfl
  have hg : Integrable (fun ξ => powerEnergy F n ξ ^ 2) :=
    hc.mono' (by unfold powerEnergy freq; fun_prop)
      (ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hl ξ)
  refine ⟨hg,(integral_mono hg hc hl).trans ?_⟩
  rw [integral_const_mul,← integral_integral_swap hi]
  refine (mul_le_mul_of_nonneg_left (integral_mono_ae hi.integral_prod_left
    (integrable_const A) hb) hm).trans_eq ?_
  have he : μ.real Set.univ = V := by simp [μ,B,Measure.real,unitVolume,V]
  rw [integral_const,he,smul_eq_mul]
  change 4^d / V * (2^n)^2 * (V * (L^2 * ((2*R)^d * V))) =
    (2^n * L)^2 * ((8*R)^d * V)
  rw [show (8:ℝ)*R = 4*(2*R) by ring,mul_pow (4:ℝ)]
  field_simp

end TruthMines.Zolotarev
