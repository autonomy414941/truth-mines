import Mathlib.MeasureTheory.Group.Prod
import TruthMines.InhomogeneousLandauCoulomb.LinearFlow

/-!
# The flow of the self-similar change of variables

The profile equation contains the derivative along `(y, w)' = ((1+b) y + w, b w)`. Its flow scales
the volume of `V × V` by `exp ((3+6b) s)`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

/-- Generator of the similarity flow. -/
def simGen (b : ℝ) (z : V × V) : V × V := ((1 + b) • z.1 + z.2, b • z.2)

/-- The similarity flow. -/
def simFlow (b s : ℝ) (z : V × V) : V × V :=
  (Real.exp ((1 + b) * s) • z.1 + (Real.exp (b * s) * (Real.exp s - 1)) • z.2, Real.exp (b * s) • z.2)

lemma continuous_simGen (b : ℝ) : Continuous (simGen b) := by unfold simGen; fun_prop

lemma continuous_simFlow (b : ℝ) : Continuous (Function.uncurry (simFlow b)) := by
  unfold Function.uncurry simFlow; fun_prop

lemma hasDerivAt_simFlow (b s : ℝ) (z : V × V) :
    HasDerivAt (fun s => simFlow b s z) (simGen b (simFlow b s z)) s := by
  have e : ∀ c : ℝ, HasDerivAt (fun s => Real.exp (c * s)) (c * Real.exp (c * s)) s := fun c => by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp
  have h1 := ((e (1 + b)).smul_const z.1).add
    (((e b).mul ((Real.hasDerivAt_exp s).sub_const 1)).smul_const z.2)
  have h2 := (e b).smul_const z.2
  refine (h1.prodMk h2).congr_deriv ?_
  simp only [simGen, simFlow]
  refine Prod.ext ?_ ?_
  · simp only [smul_add, smul_smul]
    rw [add_assoc, ← add_smul]
    congr 2
    ring
  · simp only [smul_smul]

lemma measurePreserving_shear (c : ℝ) :
    MeasurePreserving (fun z : V × V => (z.1 + c • z.2, z.2))
      ((volume : Measure V).prod volume) ((volume : Measure V).prod volume) := by
  have h1 : MeasurePreserving (fun z : V × V => (z.1, z.2 + c • z.1))
      ((volume : Measure V).prod volume) ((volume : Measure V).prod volume) :=
    (MeasurePreserving.id (volume : Measure V)).skew_product
      (g := fun x y => y + c • x) (by fun_prop)
      (ae_of_all _ fun x => (measurePreserving_add_right (volume : Measure V) (c • x)).map_eq)
  exact (Measure.measurePreserving_swap (μ := (volume : Measure V)) (ν := volume)).comp
    (h1.comp (Measure.measurePreserving_swap (μ := (volume : Measure V)) (ν := volume)))

lemma map_smul_volume (c : ℝ) : Measure.map (fun v : V => Real.exp c • v) volume
    = ENNReal.ofReal (Real.exp (-3 * c)) • (volume : Measure V) := by
  rw [Measure.map_addHaar_smul _ (Real.exp_pos c).ne']
  congr 2
  rw [finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity), ← Real.exp_nat_mul,
    ← Real.exp_neg]
  congr 1; push_cast; ring

lemma map_simFlow (b s : ℝ) : Measure.map (simFlow b s) ((volume : Measure V).prod volume)
    = ENNReal.ofReal (Real.exp (-(3 + 6 * b) * s)) • (volume : Measure V).prod volume := by
  have hf : simFlow b s = (fun z : V × V => (z.1 + (Real.exp s - 1) • z.2, z.2)) ∘
      Prod.map (fun v : V => Real.exp ((1 + b) * s) • v) (fun v : V => Real.exp (b * s) • v) := by
    funext z
    simp only [simFlow, Function.comp_apply, Prod.map, smul_smul]
    rw [mul_comm (Real.exp s - 1)]
  have hs := measurePreserving_shear (Real.exp s - 1)
  rw [hf, ← Measure.map_map hs.measurable (by fun_prop), ← Measure.map_prod_map _ _ (by fun_prop)
    (by fun_prop), map_smul_volume, map_smul_volume, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    (hs.smul_measure _).map_eq]
  congr 3
  ring

/-- **Integral of the similarity derivative.** -/
theorem integral_simGen {b : ℝ} {G : V × V → ℝ} (hG : ContDiff ℝ 1 G)
    (hGi : Integrable G ((volume : Measure V).prod volume))
    (hHi : Integrable (fun z => fderiv ℝ G z (simGen b z)) ((volume : Measure V).prod volume)) :
    ∫ z, fderiv ℝ G z (simGen b z) ∂((volume : Measure V).prod volume)
      = -(3 + 6 * b) * ∫ z, G z ∂((volume : Measure V).prod volume) := by
  have hH : Continuous fun z => fderiv ℝ G z (simGen b z) :=
    (hG.continuous_fderiv (by norm_num)).clm_apply (continuous_simGen b)
  exact integral_flow_deriv (continuous_simFlow b).measurable (fun z => by simp [simFlow])
    (map_simFlow b) hH.measurable hGi hHi
    (fun z s => ((hG.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_simFlow b s z))
    (fun z => hH.comp ((continuous_simFlow b).comp (by fun_prop : Continuous fun s : ℝ => (s, z))))

end TruthMines.LandauCoulomb
