module

public import TruthMines.Results.ZetaMultiplicity.Approximation
public import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Resolvents, powers and continuous observables

Compactify the half-line with the coordinate `u = 1 / (1 + t²)`.
A difference of two resolvents is a scalar times their product.
This gives convergence on the powers of `u` by taking the second
resolvent parameter to one. Polynomial approximation then suffices.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Real Topology

namespace TruthMines.ZetaMultiplicity.Tauberian

theorem continuous_kernel {b : ℝ} (hb : 0 < b) : Continuous (kernel b) :=
  (continuous_const.add (continuous_id.pow 2)).inv₀ (fun t => by
    change b + t ^ 2 ≠ 0
    positivity)

private lemma resolvent {b : ℝ} (hb : 0 < b) (t : ℝ) :
    kernel 1 t - kernel b t = (b - 1) * kernel 1 t * kernel b t := by
  unfold kernel
  field_simp
  ring

namespace LogLaw

variable {ι : Type*} {l : Filter ι} {A : ι → (ℝ → ℝ) →ₗ[ℝ] ℝ} {d : ℝ}
  (h : LogLaw l A d)

include h

theorem moments (n : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    Matches l A d (fun t => kernel 1 t ^ n * kernel b t) := by
  induction n generalizing b with
  | zero => simpa using h.kernel_matches (zero_lt_one.trans_le hb)
  | succ n ih =>
    have step {c : ℝ} (hc : 1 < c) :
        Matches l A d (fun t => kernel 1 t ^ (n + 1) * kernel c t) := by
      have hd := ((ih le_rfl).sub (ih hc.le)).smul (c - 1)⁻¹
      convert hd using 1
      funext t
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← mul_sub]
      rw [resolvent (zero_lt_one.trans hc)]
      have := sub_pos.mpr hc
      field_simp
      ring
    rcases hb.eq_or_lt with rfl | hb
    · have hcont := continuous_kernel zero_lt_one
      apply h.approx ((hcont.pow _).mul hcont)
      intro ε hε
      have he : 1 < 1 + ε := by linarith
      refine ⟨_, step he, ?_⟩
      intro t _
      have h₁ := kernel_pos zero_lt_one t
      have h₂ := kernel_pos (zero_lt_one.trans he) t
      simp only [Pi.mul_apply, Pi.pow_apply]
      rw [← mul_sub, resolvent (zero_lt_one.trans he), add_sub_cancel_left,
        abs_of_nonneg (by positivity)]
      calc
        _ ≤ ε * kernel 1 t * kernel (1 + ε) t :=
          mul_le_of_le_one_left (by positivity) (pow_le_one₀ h₁.le (kernel_le_one le_rfl _))
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (kernel_le_one he.le _)
    · exact step hb

theorem polynomial (p : Polynomial ℝ) :
    Matches l A d (fun t => kernel 1 t * p.eval (kernel 1 t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    funext t
    rw [Polynomial.eval_add, mul_add, Pi.add_apply]
  | monomial n a =>
    convert (h.moments n le_rfl).smul a using 1
    funext t
    rw [Polynomial.eval_monomial, Pi.smul_apply, smul_eq_mul]
    ring

theorem continuous {F : ℝ → ℝ} (hF : Continuous F) :
    Matches l A d (fun t => kernel 1 t * F (kernel 1 t)) := by
  have hc := continuous_kernel zero_lt_one
  apply h.approx (hc.mul (hF.comp hc))
  intro ε hε
  let f : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x => F x, hF.comp continuous_subtype_val⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f ε hε
  refine ⟨_, h.polynomial p, ?_⟩
  intro t _
  have hu := kernel_pos zero_lt_one t
  let u : Icc (0 : ℝ) 1 := ⟨kernel 1 t, hu.le, kernel_le_one le_rfl t⟩
  have ha : ‖p.eval (kernel 1 t) - F (kernel 1 t)‖ ≤ ε :=
    ((p.toContinuousMapOn _ - f).norm_coe_le_norm u).trans hp.le
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [← mul_sub, abs_mul, abs_of_pos hu, abs_sub_comm, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using ha) hu.le

end LogLaw

end TruthMines.ZetaMultiplicity.Tauberian
