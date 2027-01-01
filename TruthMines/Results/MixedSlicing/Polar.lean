module

public import TruthMines.Results.MixedSlicing.Statement
public import TruthMines.Results.MixedSlicing.Square

/-!
# Polar integration with the same Haar law used for projection distances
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

def surface (d : ℕ) := (d:ℝ) * unitVolume (Space d)

variable [NeZero d]

lemma surface_pos (d : ℕ) [NeZero d] : 0 < surface d :=
  mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) (unitVolume_pos _)

@[fun_prop] lemma axis_cont : Continuous (axis (d := d)) := by unfold axis; fun_prop

lemma axis_norm (g : Orth d) : ‖axis g‖ = 1 := by rw [axis,LinearIsometryEquiv.norm_map,norm_e0]

lemma angular_integral {H : Space d → ℝ} (hc : Continuous H) (hi : Integrable H) :
    (∫ ξ, H ξ) = ∫ ξ : Space d, ∫ g, H (‖ξ‖ • axis g) ∂orthHaar d := by
  let f (g : Orth d) (ξ : Space d) := H (turn g ξ)
  have he (g : Orth d) (h : Space d → ℝ) :
      (∫ ξ, h (turn g ξ)) = ∫ ξ, h ξ :=
    (turn g).measurePreserving.integral_comp (turn g).toHomeomorph.measurableEmbedding h
  have hj : Integrable (Function.uncurry f) ((orthHaar d).prod volume) := by
    refine (integrable_prod_iff (by unfold Function.uncurry f; fun_prop)).mpr
      ⟨ae_of_all _ (fun g => (turn g).measurePreserving.integrable_comp_of_integrable hi),?_⟩
    have hu (g : Orth d) : (∫ ξ, ‖f g ξ‖) = ∫ ξ, ‖H ξ‖ := he g fun ξ => ‖H ξ‖
    simp only [Function.uncurry,hu]
    exact integrable_const _
  calc
    _ = ∫ g, ∫ ξ, f g ξ ∂volume ∂orthHaar d := by simp [f,he]
    _ = ∫ ξ, ∫ g, f g ξ ∂orthHaar d ∂volume := integral_integral_swap hj
    _ = _ := integral_congr_ae (ae_of_all _ fun ξ => by
      simpa only [f,axis,orbit,sqrt_sq (norm_nonneg ξ)] using spin H ξ)

def polarDensity (H : Space d → ℝ) (g : Orth d) (t : ℝ) :=
  |t|^(d-1) * H (t • axis g)

def spoke (H : Space d → ℝ) (g : Orth d) :=
  ∫ t in Set.Ioi (0 : ℝ), polarDensity H g t

lemma polar {H : Space d → ℝ} (hc : Continuous H) (hi : Integrable H)
    (hb : ∀ g t, |polarDensity H g t| ≤ B * shade t) :
    Integrable (spoke H) (orthHaar d) ∧ (∫ ξ, H ξ) = surface d * ∫ g, spoke H g ∂orthHaar d := by
  let f := polarDensity H
  have hj : Integrable (Function.uncurry f)
      ((orthHaar d).prod (volume.restrict (Set.Ioi 0))) := by
    refine ((shade_int.const_mul B).integrableOn.comp_snd (orthHaar d)).mono'
      (by unfold Function.uncurry f polarDensity; fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact hb z.1 z.2
  refine ⟨hj.integral_prod_left,?_⟩
  rw [angular_integral hc hi,integral_fun_norm_addHaar (volume : Measure (Space d))
    (fun t => ∫ g, H (t • axis g) ∂orthHaar d),finrank_euclideanSpace_fin]
  unfold surface unitVolume spoke
  simp only [nsmul_eq_mul,smul_eq_mul,← mul_assoc]
  rw [integral_integral_swap (f := f) hj]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [f,polarDensity,abs_of_pos (show 0 < t from ht),integral_const_mul]

lemma polar_energy (F : 𝓢(Space d,ℂ)) :
    Integrable (fun g => rayEnergy (d-1) (𝓕 F) (axis g)) (orthHaar d) ∧
    (∫ ξ, ‖F ξ‖^2) = surface d * ∫ g, rayEnergy (d-1) (𝓕 F) (axis g) ∂orthHaar d := by
  obtain ⟨B,hB,h⟩ := rayPower_bound (d-1) (𝓕 F)
  rw [← SchwartzMap.integral_norm_sq_fourier]
  refine polar (B := B) (H := fun ξ => ‖𝓕 F ξ‖^2) (by fun_prop)
    ((𝓕 F).memLp 2 |>.integrable_norm_pow (by simp)) ?_
  intro g t
  change |rayPower (d-1) (𝓕 F) (axis g) t| ≤ _
  rw [abs_of_nonneg (rayPower_nn ..)]
  exact h (axis_norm g) t

end TruthMines.MixedSlicing
