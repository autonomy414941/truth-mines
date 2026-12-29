module

public import TruthMines.Results.RepeatChannel.Expectation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Complex expectation and bounded real tests

Share the existing complex expectation on RepeatChannel.Experiment.
Its finite support need not have a finite ambient alphabet. The algebra
and support-sensitive norm/congruence bounds work on the original
experiment, and rotating a nonzero complex expectation gap gives a real
test bounded everywhere by one with the exact scaled gap.
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped ComplexConjugate

namespace TruthMines.Results.AverageTrace

open RepeatChannel

variable {α : Type}

/-- The original coordinatewise complex expectation of a finite experiment. -/
def cm (P : Experiment α) (f : α → ℂ) : ℂ :=
  ⟨P.E fun a => (f a).re, P.E fun a => (f a).im⟩

lemma expand_cm {P : Experiment α} {s : Finset α}
    (hs : ∀ f : α → ℝ, P.E f = ∑ a ∈ s, P.mass a * f a) (f : α → ℂ) :
    cm P f = ∑ a ∈ s, (P.mass a:ℂ)*f a := by
  apply Complex.ext <;> simp [cm,hs,Complex.re_sum,Complex.im_sum]

lemma cm_add (P : Experiment α) (f g : α → ℂ) :
    cm P (fun a => f a + g a) = cm P f + cm P g := by
  apply Complex.ext <;> simp [cm,P.add]

lemma cm_sub (P : Experiment α) (f g : α → ℂ) :
    cm P (fun a => f a-g a) = cm P f-cm P g := by
  apply Complex.ext <;> simp [cm,P.sub]

lemma cm_mul (P : Experiment α) (z : ℂ) (f : α → ℂ) :
    cm P (fun a => z*f a) = z * cm P f := by
  apply Complex.ext <;> simp [cm,Complex.mul_re,Complex.mul_im,P.add,P.sub,P.mul]

lemma cm_mul' (P : Experiment α) (f : α → ℂ) (z : ℂ) :
    cm P (fun a => f a*z) = cm P f * z := by
  simp_rw [mul_comm _ z, cm_mul]

lemma cm_const (P : Experiment α) (z : ℂ) : cm P (fun _ => z) = z := by
  apply Complex.ext <;> simp [cm]

lemma cm_real (P : Experiment α) (f : α → ℝ) :
    cm P (fun a => (f a:ℂ)) = (P.E f:ℂ) := by
  apply Complex.ext <;> simp [cm]

lemma cm_congr (P : Experiment α) (f g : α → ℂ)
    (h : ∀ a, 0 < P.mass a → f a = g a) : cm P f = cm P g := by
  apply Complex.ext <;> simp only [cm] <;> apply le_antisymm <;>
    apply P.mono_mass <;> intro a ha <;> rw [h a ha]

lemma cm_sum {β : Type} (P : Experiment α) (s : Finset β) (f : α → β → ℂ) :
    cm P (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, cm P (fun a => f a i) := by
  apply Complex.ext <;> simp [cm,Complex.re_sum,Complex.im_sum,P.sum]

lemma cm_norm (P : Experiment α) (f : α → ℂ) : ‖cm P f‖ ≤ P.E (fun a => ‖f a‖) := by
  obtain ⟨s,hs⟩ := P.expand
  rw [expand_cm hs,hs]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun a _ => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.mass_nonneg a)])

lemma cm_bound {P : Experiment α} {f : α → ℂ} {B : ℝ}
    (h : ∀ a, 0 < P.mass a → ‖f a‖ ≤ B) : ‖cm P f‖ ≤ B :=
  (cm_norm P f).trans ((P.mono_mass h).trans_eq (P.const B))

/-- Rotate a complex expectation gap onto the real axis. The global clipping
does not alter either expectation, since the original bounds are only required
at points of positive mass. -/
lemma exists_real_test_of_cm_gap (P Q : Experiment α) {f : α → ℂ} {B : ℝ}
    (hB : 0 < B) (hp : ∀ a, 0 < P.mass a → ‖f a‖ ≤ B)
    (hq : ∀ a, 0 < Q.mass a → ‖f a‖ ≤ B)
    (hg : 0 < ‖cm P f - cm Q f‖) :
    ∃ T : α → ℝ, (∀ a, |T a| ≤ 1) ∧
      P.E T - Q.E T = B⁻¹ * ‖cm P f - cm Q f‖ := by
  let z := cm P f - cm Q f
  let v := conj (NormedSpace.normalize z)
  have hunit : ‖NormedSpace.normalize z‖ = 1 :=
    NormedSpace.norm_normalize (norm_pos_iff.mp hg)
  have hv : ‖v‖ = 1 := (Complex.norm_conj _).trans hunit
  have hscale : (‖z‖ : ℂ) * NormedSpace.normalize z = z := by
    simpa only [Complex.real_smul] using NormedSpace.norm_smul_normalize z
  have hunitinv : v * NormedSpace.normalize z = 1 := by
    change conj (NormedSpace.normalize z) * NormedSpace.normalize z = 1
    rw [← Complex.inv_eq_conj hunit]
    apply inv_mul_cancel₀
    intro h
    simp [h] at hunit
  have hz : v * z = (‖z‖:ℂ) := by
    calc
      _ = v * ((‖z‖:ℂ) * NormedSpace.normalize z) := by rw [hscale]
      _ = _ := by rw [mul_left_comm,hunitinv,mul_one]
  let T (a : α) := if ‖f a‖ ≤ B then B⁻¹ * (v*f a).re else 0
  have he (R : Experiment α) (hr : ∀ a, 0 < R.mass a → ‖f a‖ ≤ B) :
      R.E T = B⁻¹ * (v*cm R f).re := by
    rw [show R.E T = R.E (fun a => B⁻¹ * (v*f a).re) from
      le_antisymm (R.mono_mass fun a ha => by simp [T,hr a ha])
        (R.mono_mass fun a ha => by simp [T,hr a ha])]
    simp only [Complex.mul_re,R.mul,R.sub,cm]
  refine ⟨T, fun a => ?_, ?_⟩
  · unfold T
    split
    next ha =>
      rw [abs_mul, abs_of_pos (inv_pos.mpr hB)]
      refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (inv_nonneg.mpr hB.le)).trans ?_
      rw [norm_mul,hv,one_mul]
      exact (mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr hB.le)).trans_eq (inv_mul_cancel₀ hB.ne')
    simp
  rw [he P hp,he Q hq,←mul_sub,←Complex.sub_re,←mul_sub,hz,Complex.ofReal_re]

end TruthMines.Results.AverageTrace
