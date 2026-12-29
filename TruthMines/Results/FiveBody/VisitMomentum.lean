module

public import TruthMines.Results.FiveBody.VisitEnergy

/-!
# Kinetic control of Jacobi momentum in a closest-pair chart
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) {q u : ℝ → Config ι} {t d E : ℝ}

lemma labeled_kinetic (q u : ℝ → Config ι) (t : ℝ) :
    let m := labelMasses M hm p
    let X := labeled q u p
    ‖X.innerMomentum m t‖^2 / (2*m.pair.μ) + ‖X.momentum m t‖^2 / (2*m.triple.μ)
      ≤ kinetic M (u t) := by
  let m := labelMasses M hm p
  let b := pack p (q t,u t)
  have he : fiveTerms kineticTerm m b = kinetic M (u t) := terms_eq hm p _ _
  rw [← he,inner_split (h := .triple) kinetic_split]
  refine le_add_of_nonneg_left ?_
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (half_pos (weights_pos m .triple i)).le (sq_nonneg _)

def momentumLimit (E : ℝ) :=
  let m := labelMasses M hm p
  (2*(m.pair.μ + m.triple.μ)) * (E*m.extent + (∑ i, M i)^2/2)

lemma momentumLimit_nonneg (hE : 0 ≤ E) : 0 ≤ momentumLimit hm p E := by
  let m := labelMasses M hm p
  exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg m.pair.μ_pos.le m.triple.μ_pos.le))
    (add_nonneg (mul_nonneg hE m.extent_pos.le) (div_nonneg (sq_nonneg _) (by norm_num)))

private lemma inner_products {x y z : Space} {a b k H : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hk : ‖z‖^2/(2*a)+‖y‖^2/(2*b) ≤ k) (hh : k*‖x‖ ≤ H) :
    ‖x‖*‖y‖^2 ≤ 2*(a+b)*H ∧ ‖x‖*‖z‖^2 ≤ 2*(a+b)*H := by
  have hy : 0 ≤ ‖y‖^2/(2*b) := by positivity
  have hz : 0 ≤ ‖z‖^2/(2*a) := by positivity
  have hn := (add_nonneg hz hy).trans hk
  have h₁ := (div_le_iff₀' (by positivity : 0 < 2*b)).mp
    ((le_add_of_nonneg_left hz).trans hk)
  have h₂ := (div_le_iff₀' (by positivity : 0 < 2*a)).mp
    ((le_add_of_nonneg_right hy).trans hk)
  have h₃ : ‖x‖*(2*(a+b)*k) ≤ 2*(a+b)*H := by
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(a+b) by positivity)]
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (h₁.trans (by gcongr; linarith)) (norm_nonneg _)) h₃,
    le_trans (mul_le_mul_of_nonneg_left (h₂.trans (by gcongr; linarith)) (norm_nonneg _)) h₃⟩

theorem labeled_momentum
    (hi : (labeled q u p).Isolated (labelMasses M hm p) d t)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t)
    (hx : (labeled q u p).x.q t ≠ 0) (he : |totalEnergy M (q t) (u t)| ≤ E) :
    let m := labelMasses M hm p
    let X := labeled q u p
    ‖X.x.q t‖*‖X.momentum m t‖^2 ≤ momentumLimit hm p E ∧
    ‖X.x.q t‖*‖X.innerMomentum m t‖^2 ≤ momentumLimit hm p E :=
  inner_products (labelMasses M hm p).pair.μ_pos (labelMasses M hm p).triple.μ_pos
    (labeled_kinetic hm p q u t)
    (kinetic_separated hm (labeled_separation hm p hi hc) (norm_pos_iff.mpr hx)
      (System.extent_bound hi.size).1 he)

end TruthMines.FiveBody
