module

public import TruthMines.Core.MeasureTheory.GaugeTheory.AdaptiveSecantGrid
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCornerHaar
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCompactWindow

/-!
# Continuous supporting slopes for periodic Wilson pressures

The tangent inequality follows from the scalar exponential bound on
the actual Haar integrand. On an SU(2) torus of periods at least two,
the total slope change at positive couplings costs at most the number
of plaquettes by the one-link Haar projection.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.AdaptiveSecant

open _root_.MeasureTheory WilsonShapeTwo WilsonCorner

variable (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]

def pressure (b : ℝ) := Real.log (partitionFunction N L b)

def tilt (b : ℝ) :=
  ∫ U : GaugeConfig N L, boltzmannWeight b U * (-wilsonAction 1 U) ∂configHaar N L

def slope (b : ℝ) := tilt N L b / partitionFunction N L b

theorem slope_continuous : Continuous (slope N L) := by
  have hf : Continuous (fun p : ℝ × GaugeConfig N L => p.1 * wilsonAction 1 p.2) :=
    continuous_fst.mul ((continuous_wilsonAction 1).comp continuous_snd)
  have h : Continuous (Function.uncurry
      (fun b (U : GaugeConfig N L) => boltzmannWeight b U * (-wilsonAction 1 U))) := by
    convert (Real.continuous_exp.comp hf.neg).mul
      ((continuous_wilsonAction 1).comp continuous_snd).neg using 1
    funext x
    simp [Function.uncurry, boltzmannWeight, wilsonAction]
  have hi := continuous_parametric_integral_of_continuous (μ := configHaar N L) h isCompact_univ
  simp only [setIntegral_univ] at hi
  exact hi.div (continuous_partition N L) (fun x => (partitionFunction_pos N L x).ne')

private theorem tilt_lower (a b t : ℝ) (U : GaugeConfig N L) :
    boltzmannWeight a U + (b-a) *
        (boltzmannWeight a U * (-wilsonAction 1 U) - t * boltzmannWeight a U) ≤
      Real.exp (-(t*(b-a))) * boltzmannWeight b U := by
  let r := (b-a)*(-wilsonAction 1 U-t)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp r) (boltzmannWeight_pos a U).le
  have he : boltzmannWeight a U * Real.exp r =
      Real.exp (-(t*(b-a))) * boltzmannWeight b U := by
    rw [boltzmannWeight, boltzmannWeight, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [r,wilsonAction]
    ring
  rw [he] at h
  dsimp only [r] at h
  linarith only [h]

theorem supported : Supports (pressure N L) (slope N L) := by
  intro a b
  let t := slope N L a
  have ha : Integrable (fun U : GaugeConfig N L => boltzmannWeight a U) (configHaar N L) :=
    (continuous_boltzmannWeight a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : Integrable (fun U : GaugeConfig N L => boltzmannWeight b U) (configHaar N L) :=
    (continuous_boltzmannWeight b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : Integrable (fun U : GaugeConfig N L => boltzmannWeight a U * (-wilsonAction 1 U))
      (configHaar N L) :=
    ((continuous_boltzmannWeight a).mul (continuous_wilsonAction 1).neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he := integral_mono (ha.add ((hc.sub (ha.const_mul t)).const_mul (b-a)))
    (hb.const_mul (Real.exp (-(t*(b-a))))) (tilt_lower N L a b t)
  simp only [Pi.add_apply, Pi.sub_apply] at he
  have hsub : Integrable (fun U : GaugeConfig N L => boltzmannWeight a U *
      (-wilsonAction 1 U) - t * boltzmannWeight a U) (configHaar N L) := hc.sub (ha.const_mul t)
  rw [integral_add ha (hsub.const_mul (b-a)), integral_const_mul,
    integral_sub hc (ha.const_mul t), integral_const_mul, integral_const_mul] at he
  change partitionFunction N L a + (b-a) * (tilt N L a - t * partitionFunction N L a) ≤
    Real.exp (-(t*(b-a))) * partitionFunction N L b at he
  have hzero : t * partitionFunction N L a = tilt N L a :=
    div_mul_cancel₀ _ (partitionFunction_pos N L a).ne'
  rw [hzero, sub_self, mul_zero, add_zero] at he
  have hg := Real.log_le_log (partitionFunction_pos N L a) he
  rw [Real.log_mul (Real.exp_pos _).ne' (partitionFunction_pos N L b).ne', Real.log_exp] at hg
  change Real.log (partitionFunction N L a) + t*(b-a) ≤ Real.log (partitionFunction N L b)
  linarith only [hg]

theorem slope_nonpos (hN : 1 ≤ N) (a : ℝ) : slope N L a ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (partitionFunction_pos N L a).le
  apply integral_nonpos
  intro U
  have hp : 0 ≤ wilsonAction 1 U :=
    mul_nonneg zero_le_one (Finset.sum_nonneg fun p _ => plaquetteDefect_nonneg hN U p)
  exact mul_nonpos_of_nonneg_of_nonpos (boltzmannWeight_pos a U).le (neg_nonpos.mpr hp)

theorem slope_zero (hL : ∀ i, 2 ≤ L i) :
    slope 2 L 0 = -(Fintype.card (Plaquette4D L) : ℝ) := by
  have hz (p : Plaquette4D L) : ∫ U, u p U ∂configHaar 2 L = 0 := by
    have he := project hL (left_mem p) (f := fun _ => (1:ℝ)) continuous_const
      (fun _ _ => rfl) id continuous_id
    simpa [mean_zero] using he
  have hf (p : Plaquette4D L) : Integrable (u p) (configHaar 2 L) :=
    (continuous_u p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (U : GaugeConfig 2 L) : -wilsonAction 1 U =
      (∑ p : Plaquette4D L, u p U) - (Fintype.card (Plaquette4D L) : ℝ) := by
    simp [wilsonAction, Finset.sum_sub_distrib, u, SU2WilsonBessel.halfTrace]
  have hw (U : GaugeConfig 2 L) : boltzmannWeight 0 U = 1 := by
    simp [boltzmannWeight,wilsonAction]
  have hi : Integrable (fun U => ∑ p, u p U) (configHaar 2 L) :=
    integrable_finsetSum _ fun p _ => hf p
  simp only [slope, tilt, partitionFunction, hw, he, one_mul]
  rw [integral_sub hi (integrable_const _), integral_finsetSum _ (fun p _ => hf p)]
  simp [hz]

theorem slope_span (hL : ∀ i, 2 ≤ L i) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    slope 2 L b - slope 2 L a ≤ Fintype.card (Plaquette4D L) := by
  have hl := (supported 2 L).mono ha
  rw [slope_zero L hL] at hl
  linarith only [hl, slope_nonpos 2 L (by decide) b]

end TruthMines.Core.MeasureTheory.GaugeTheory.AdaptiveSecant
