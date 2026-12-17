import TruthMines.PlanarPhoton.Density
import TruthMines.PlanarPhoton.Spectral

/-!
# Strict negativity of logarithmic energy on mean-zero functions

Adding one-variable terms to the logarithm leaves its mean-zero quadratic
form unchanged. This converts the form into a sum of the chordal moments.
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real
open scoped InnerProductSpace

theorem distinct : ∀ᵐ p ∂square, p.1 ≠ p.2 := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (s := {p : ℝ × ℝ | p.1 ≠ p.2})
    (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).mpr
  exact Eventually.of_forall fun x => (unit.ae_ne x).mono fun _ he => Ne.symm he

namespace Curve

variable {z : ℝ → ℂ} (h : Curve z)
include h

theorem distinct_image : ∀ᵐ p ∂square, z p.1 ≠ z p.2 := by
  filter_upwards [distinct, in_square] with p ne hp
  exact fun eq => ne (h.inj hp.1 hp.2 eq)

private theorem convert_energy (f : H) (hf : ⟪f,oneVec⟫_ℝ = 0) :
    Integrable (fun p => chordLog (z p.1) (z p.2) * (f p.1 * f p.2)) square ∧
    (∫ p, chordLog (z p.1) (z p.2) * (f p.1 * f p.2) ∂square) = -2 * ⟪h.L f,f⟫_ℝ := by
  let w : C(ℂ, ℝ) := ⟨fun x => Real.log (scale x),
    scale_cont.log (fun x => (scale_pos x).ne')⟩
  let g (t : ℝ) := w (z t) * f t
  let A (p : ℝ × ℝ) := g p.1 * f p.2
  let B (p : ℝ × ℝ) := f p.1 * g p.2
  let D (p : ℝ × ℝ) := logChord z p.1 p.2 * (f p.1 * f p.2)
  have he : (fun p => chordLog (z p.1) (z p.2) * (f p.1 * f p.2)) =ᵐ[square]
      fun p => A p + B p - 2*D p := by
    filter_upwards [h.distinct_image] with p hp
    rw [chordLog_eq hp]
    dsimp [A,B,D,g,w,logChord]
    ring
  have fi := (Lp.memLp f).integrable (by norm_num)
  have gi := h.weighted fi w
  have ai : Integrable A square := gi.mul_prod fi
  have bi : Integrable B square := fi.mul_prod gi
  have di : Integrable D square := Sq.form_int (k := logChord z) h.log_mem f f
  refine ⟨((ai.add bi).sub (di.const_mul 2)).congr he.symm, ?_⟩
  erw [integral_congr_ae he, integral_sub (ai.add bi) (di.const_mul 2), integral_add ai bi,
    integral_const_mul, show (∫ p, D p ∂square) = ⟪h.L f,f⟫_ℝ from
      (Sq.form (k := logChord z) h.log_mem f f).symm]
  rw [one_inner] at hf
  unfold A B square
  rw [integral_prod_mul g f, integral_prod_mul f g, hf]
  ring

private theorem series (f : H) (hf : ⟪f,oneVec⟫_ℝ = 0) :
    HasSum (fun n : ℕ => energy z f (n+1) / (n+1:ℝ)) (-2 * ⟪h.L f,f⟫_ℝ) := by
  let G (n : ℕ) (p : ℝ × ℝ) := gram (z p.1) (z p.2) ^ (n+1) / (n+1:ℝ)
  let F (n : ℕ) (p : ℝ × ℝ) := G n p * (f p.1 * f p.2)
  let W (p : ℝ × ℝ) := chordLog (z p.1) (z p.2) * (f p.1 * f p.2)
  have fi := (Lp.memLp f).integrable (by norm_num)
  have ei (n : ℕ) := h.energy_int fi (n+1)
  have he (n : ℕ) (p : ℝ × ℝ) : F n p =
      (gram (z p.1) (z p.2) ^ (n+1) * (f p.1 * f p.2)) / (n+1:ℝ) := by
    dsimp only [F,G]
    ring
  obtain ⟨wi,we⟩ := h.convert_energy f hf
  have row : ∀ᵐ p ∂square, HasSum (fun n => F n p) (W p) ∧
      HasSum (fun n => ‖F n p‖) ‖W p‖ := by
    filter_upwards [h.distinct_image] with p hp
    have hg : HasSum (fun n => G n p) (chordLog (z p.1) (z p.2)) := chordLog_series hp
    have nonneg (n : ℕ) : 0 ≤ G n p := div_nonneg (pow_nonneg (gram_nonneg _ _) _) (by positivity)
    refine ⟨hg.mul_right _, ?_⟩
    rw [show ‖W p‖ = chordLog (z p.1) (z p.2) * ‖f p.1 * f p.2‖ by
      unfold W
      rw [norm_mul, Real.norm_of_nonneg (hg.nonneg nonneg)]]
    exact (hg.mul_right _).congr_fun fun n => by
      unfold F
      rw [norm_mul, Real.norm_of_nonneg (nonneg n)]
  have sum : HasSum (fun n => ∫ p, F n p ∂square) (∫ p, W p ∂square) := by
    apply hasSum_integral_of_dominated_convergence (fun n p => ‖F n p‖)
    · intro n
      change AEStronglyMeasurable (fun p => F n p) square
      simp_rw [he]
      exact ((ei n).div_const _).aestronglyMeasurable
    · exact fun _ => Eventually.of_forall fun _ => le_rfl
    · exact row.mono fun _ hr => hr.2.summable
    · exact wi.norm.congr (row.mono fun _ hr => hr.2.tsum_eq.symm)
    · exact row.mono fun _ hr => hr.1
  rw [← we]
  exact sum.congr_fun fun n => by simp_rw [he]; rw [integral_div]; rfl

theorem negative : h.Negative := by
  intro f hf hn
  by_contra! hge
  have sum := h.series f hf
  have fi := (Lp.memLp f).integrable (by norm_num)
  have hz (n : ℕ) : energy z f n = 0 := by
    cases n with
    | zero => rw [energy_zero, ← one_inner, hf, zero_pow (by decide)]
    | succ k =>
      have he := sum.summable.le_tsum k (fun j _ =>
        div_nonneg (h.energy_nonneg fi _) (by positivity))
      rw [sum.tsum_eq, div_le_iff₀ (by positivity)] at he
      exact le_antisymm (he.trans (mul_nonpos_of_nonpos_of_nonneg
        (by linarith) (by positivity))) (h.energy_nonneg fi _)
  apply hn
  exact Lp.ext ((h.moments_injective fi hz).trans (Lp.coeFn_zero _ _ _).symm)

end Curve

end TruthMines.PlanarPhoton
