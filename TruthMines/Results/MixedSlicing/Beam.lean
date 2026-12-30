module

public import TruthMines.Results.MixedSlicing.RidgeBound

/-!
# One directional test in frequency and physical space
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

def density (F G : 𝓢(Space d,ℂ)) (e : Space d) (t : ℝ) :=
  weightedRay (d-1) (along F e) t * along (𝓕 G) e t

def beam (F G : 𝓢(Space d,ℂ)) (e : Space d) := osc (density F G e)

lemma density_bound (F G : 𝓢(Space d,ℂ)) :
    ∃ B, 0 ≤ B ∧ ∀ e, ‖e‖ = 1 → Damped (density F G e) B := by
  obtain ⟨B,C,D,h⟩ := traces F d
  obtain ⟨A,T,U,hG⟩ := traces (𝓕 G) d
  refine ⟨|B| * |A|,by positivity,fun e he =>
    ⟨by unfold density weightedRay along; fun_prop,by positivity,fun t => ?_⟩⟩
  have ha := ((h e he).1.bound (d-1) (Nat.sub_le ..)).bound t
  have hb := ((hG e he).1.bound 0 (Nat.zero_le _)).uniform t
  simp only [weightedRay,pow_zero,one_mul] at hb
  rw [density,norm_mul,mul_right_comm |B|]
  exact mul_le_mul (ha.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (shade_pos _).le))
    (hb.trans (le_abs_self A)) (norm_nonneg _) (mul_nonneg (abs_nonneg _) (shade_pos _).le)

lemma fourier_along (G : 𝓢(Space d,ℂ)) (e : Space d) (t : ℝ) :
    along (𝓕 G) e t = ∫ y, wave (-⟪y,e⟫) t * G y := by
  rw [along,SchwartzMap.fourier_coe,Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [real_inner_smul_right,smul_eq_mul,wave,show -2 * π * (t * ⟪y,e⟫) =
    2 * π * (-⟪y,e⟫) * t by ring]

lemma beam_kernel (F G : 𝓢(Space d,ℂ)) (he : ‖e‖ = 1) (s : ℝ) :
    beam F G e s = ∫ y, G y * ridge F e (s-⟪y,e⟫) := by
  obtain ⟨B,C,D,h⟩ := traces F d
  let f := weightedRay (d-1) (along F e)
  have hf : Damped f B := (h e he).1.bound _ (Nat.sub_le ..)
  let k (t : ℝ) (y : Space d) := G y * (f t * wave (s-⟪y,e⟫) t)
  have hk : Continuous (Function.uncurry k) := by
    have hc := hf.cont
    unfold Function.uncurry k wave
    fun_prop
  have hi : Integrable (Function.uncurry k) ((volume.restrict (Set.Ioi 0)).prod volume) := by
    refine (hf.int.norm.integrableOn.mul_prod G.integrable.norm).mono'
      hk.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry,k,norm_mul,wave_unit,one_mul,mul_comm,le_refl]
  trans ∫ t in Set.Ioi (0 : ℝ), ∫ y, k t y
  · unfold beam osc
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [density,fourier_along,← integral_const_mul,← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    unfold k f
    rw [wave_sub]
    ring
  rw [integral_integral_swap (f := k) hi]
  exact integral_congr_ae (ae_of_all _ fun y => integral_const_mul _ _)

end TruthMines.MixedSlicing
