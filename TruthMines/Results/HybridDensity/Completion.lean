module

public import TruthMines.Results.HybridDensity.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Completion, real reflection and multiplicities

The ordinary function is recovered by multiplication by an entire
factor. Its zeros coincide with those of the completion, with the
same orders, strictly to the right of the critical line.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open Complex Finset
open scoped ComplexConjugate

variable {d : ℕ} {F : Family d} {x : Twist}

def ordinaryFactor (F : Family d) (x : Twist) (s : ℂ) : ℂ :=
  (F.conductor x : ℂ) ^ (-s / 2) * ∏ j : Fin d, (Gammaℝ (s + F.shift x j))⁻¹

theorem familyL_eq (F : Family d) (x : Twist) : F.L x = F.Λ x * ordinaryFactor F x := by
  funext z
  rw [Family.L, Pi.mul_apply, ordinaryFactor, mul_assoc]

namespace Family.Admissible

theorem level_pos (h : F.Admissible) (hx : x ∈ F.twists) : 0 < F.conductor x := by
  obtain ⟨_, _, hA⟩ := h.level
  exact (hA _ hx).1

theorem arch_pos (h : F.Admissible) (hx : x ∈ F.twists) (j : Fin d) :
    -1 / 2 < (F.shift x j).re := by
  obtain ⟨_, hS⟩ := h.arch
  exact (hS _ hx j).2

theorem differentiable_factor (h : F.Admissible) (hx : x ∈ F.twists) :
    Differentiable ℂ (ordinaryFactor F x) := by
  have hp := ofReal_ne_zero.mpr (h.level_pos hx).ne'
  apply Differentiable.mul
  · exact (differentiable_id.neg.div_const _).const_cpow (.inl hp)
  · exact Differentiable.fun_finsetProd (fun j _ =>
      differentiable_Gammaℝ_inv.comp (differentiable_id.add_const (F.shift x j)))

theorem differentiable_L (h : F.Admissible) (hx : x ∈ F.twists) :
    Differentiable ℂ (F.L x) := by
  rw [familyL_eq]
  exact (h.entire x hx).mul (h.differentiable_factor hx)

theorem gamma_nonzero (h : F.Admissible) (hx : x ∈ F.twists)
    {s : ℂ} (hs : 1 / 2 < s.re) (j : Fin d) : Gammaℝ (s + F.shift x j) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (by rw [add_re]; linarith [h.arch_pos hx j])

theorem multiplicity (h : F.Admissible) (hx : x ∈ F.twists)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    analyticOrderNatAt (F.L x) s = analyticOrderNatAt (F.Λ x) s := by
  have hp := ofReal_ne_zero.mpr (h.level_pos hx).ne'
  have hn : ordinaryFactor F x s ≠ 0 := by
    unfold ordinaryFactor
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hp))
      (prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (h.gamma_nonzero hx hs j))
  have ha := (h.differentiable_factor hx).analyticAt s
  rw [familyL_eq, analyticOrderNatAt, analyticOrderAt_mul ((h.entire x hx).analyticAt s) ha,
    ha.analyticOrderAt_eq_zero.mpr hn, add_zero]
  rfl

private theorem norm_L (h : F.Admissible) (hx : x ∈ F.twists) (s : ℂ) :
    ‖F.L x s‖ = ‖F.Λ x s‖ * (F.conductor x) ^ (-s.re / 2) *
      (∏ j : Fin d, ‖Gammaℝ (s + F.shift x j)‖)⁻¹ := by
  rw [Family.L, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos (h.level_pos hx),
    prod_inv_distrib, norm_inv, norm_prod]
  simp

theorem norm_reflection (h : F.Admissible) (hx : x ∈ F.twists)
    {s : ℂ} (hs : s.re < 1 / 2) :
    ‖F.L x s‖ = (F.conductor x) ^ (1 / 2 - s.re) *
      (∏ j : Fin d, ‖Gammaℝ (1 - conj s + F.shift x j) / Gammaℝ (s + F.shift x j)‖) *
        ‖F.L x (1 - conj s)‖ := by
  let w := 1 - conj s
  have hw : 1 / 2 < w.re := by simp [w]; linarith
  have hP : (∏ j : Fin d, ‖Gammaℝ (w + F.shift x j)‖) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => norm_ne_zero_iff.mpr (h.gamma_nonzero hx hw j)
  have he : -s.re / 2 = (1 / 2 - s.re) + (-w.re / 2) := by simp [w]; ring
  rw [h.norm_L hx, h.reflection x hx s, norm_mul, h.unit x hx, one_mul,
    norm_conj, h.norm_L hx, he, Real.rpow_add (h.level_pos hx)]
  simp_rw [norm_div, Finset.prod_div_distrib]
  change ‖F.Λ x w‖ * (_ * _) * _ =
    _ * ((∏ j : Fin d, ‖Gammaℝ (w + F.shift x j)‖) / _) * (‖F.Λ x w‖ * _ * _)
  simp only [div_eq_mul_inv]
  dsimp only [w] at hP ⊢
  field_simp [hP]

end Family.Admissible

end TruthMines.Results.HybridDensity
