import TruthMines.PlanarPhoton.Reciprocity
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Square-integrable kernels on a unit interval

The operator associated to a kernel has norm at most its L² norm. We use
real scalars throughout.
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real
open scoped InnerProductSpace

abbrev H := Lp ℝ 2 unit
abbrev Kernel := ℝ → ℝ → ℝ
abbrev Sq (k : Kernel) := MemLp (Function.uncurry k) 2 square

theorem inner_int {α : Type*} [MeasurableSpace α] {μ : Measure α} (f g : Lp ℝ 2 μ) :
    ⟪f, g⟫_ℝ = ∫ s, f s * g s ∂μ := by simp only [L2.inner_def, Real.inner_apply]

theorem norm_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : MemLp f 2 μ) : ‖h.toLp f‖ ^ 2 = ∫ s, f s ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_int]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with s hs
  rw [hs, sq]

theorem inner_toLp {f : ℝ → ℝ} (hf : MemLp f 2 unit) (g : H) :
    ⟪hf.toLp f, g⟫_ℝ = ∫ s, f s * g s ∂unit := by
  rw [inner_int]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with s hs
  rw [hs]

theorem mixed_mem {f g : ℝ → ℝ} (hf : MemLp f 2 unit) (hg : MemLp g 2 unit) :
    MemLp (fun p : ℝ × ℝ => f p.1 * g p.2) 2 square := by
  apply (memLp_two_iff_integrable_sq
    ((hf.comp_measurePreserving (measurePreserving_fst (ν := unit))).aestronglyMeasurable.mul
      (hg.comp_measurePreserving (measurePreserving_snd (μ := unit))).aestronglyMeasurable)).mpr
  simp only [Pi.mul_apply, Function.comp_apply, mul_pow]
  exact
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).mul_prod
      ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg)

namespace Sq

variable {k : Kernel} (hk : Sq k)
include hk

theorem transpose : Sq (fun x y => k y x) :=
  hk.comp_measurePreserving Measure.measurePreserving_swap

theorem row_mem : ∀ᵐ x ∂unit, MemLp (k x) 2 unit := by
  have ha := (memLp_two_iff_integrable_sq hk.aestronglyMeasurable).mp hk
  filter_upwards [ha.prod_right_ae, hk.aestronglyMeasurable.prodMk_left] with x hx hm
  exact (memLp_two_iff_integrable_sq hm).mpr hx

theorem row_norm : Integrable (fun x => ∫ s, k x s ^ 2 ∂unit) unit :=
  ((memLp_two_iff_integrable_sq hk.aestronglyMeasurable).mp hk).integral_prod_left

theorem row_mul (g : H) :
    Integrable (fun p : ℝ × ℝ => k p.1 p.2 * g p.2) square :=
  hk.integrable_mul ((Lp.memLp g).comp_measurePreserving measurePreserving_snd)

omit hk in
def action (k : Kernel) (g : H) (x : ℝ) : ℝ := ∫ y, k x y * g y ∂unit

theorem action_bound (g : H) :
    ∀ᵐ x ∂unit, action k g x ^ 2 ≤ (∫ y, k x y ^ 2 ∂unit) * ‖g‖^2 := by
  filter_upwards [row_mem hk] with x hx
  unfold action
  rw [← inner_toLp hx, ← norm_int hx, ← mul_pow]
  exact sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
                         exact norm_inner_le_norm (𝕜 := ℝ) _ _)

theorem action_mem (g : H) : MemLp (action k g) 2 unit := by
  have hm : Integrable (action k g) unit := (row_mul hk g).integral_prod_left
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply ((row_norm hk).mul_const (‖g‖ ^ 2)).mono' (hm.aestronglyMeasurable.pow _)
  filter_upwards [action_bound hk g] with x hx
  simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_pow, sq_abs] using hx

theorem action_norm_le (g : H) :
    ‖(action_mem hk g).toLp _‖ ≤ ‖hk.toLp _‖ * ‖g‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_int, mul_pow, norm_int, integral_prod _
    ((memLp_two_iff_integrable_sq hk.aestronglyMeasurable).mp hk), ← integral_mul_const]
  exact integral_mono_ae ((memLp_two_iff_integrable_sq
    (action_mem hk g).aestronglyMeasurable).mp (action_mem hk g))
    ((row_norm hk).mul_const _) (action_bound hk g)

def op (hk : Sq k) : H →L[ℝ] H := by
  let L : H →ₗ[ℝ] H := {
    toFun := fun g => (action_mem hk g).toLp _
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [(action_mem hk (f+g)).coeFn_toLp, Lp.coeFn_add
        ((action_mem hk f).toLp _) ((action_mem hk g).toLp _),
        (action_mem hk f).coeFn_toLp, (action_mem hk g).coeFn_toLp, row_mem hk] with x a b c d hx
      rw [a,b,Pi.add_apply,c,d]
      simp only [action, ← inner_toLp hx, inner_add_right]
    map_smul' := by
      intro r g
      apply Lp.ext
      filter_upwards [(action_mem hk (r • g)).coeFn_toLp,
        Lp.coeFn_smul r ((action_mem hk g).toLp _), (action_mem hk g).coeFn_toLp,
        row_mem hk] with x a b c hx
      rw [RingHom.id_apply, a,b,Pi.smul_apply,c]
      simp only [action, ← inner_toLp hx, real_inner_smul_right, smul_eq_mul] }
  exact L.mkContinuous ‖hk.toLp _‖ (action_norm_le hk)

theorem op_apply (g : H) : ⇑(op hk g) =ᵐ[unit] action k g :=
  (action_mem hk g).coeFn_toLp

end Sq

end TruthMines.PlanarPhoton
