module

public import TruthMines.Results.PolynomialPegs.Miranda
public import TruthMines.Results.PolynomialPegs.Anchor

@[expose] public noncomputable section
namespace TruthMines.PolynomialPegs
open Set
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {δ T M μ : ℝ} {r θ f : ℝ → ℝ} {B : Weights ι}
    {τ : B.Tolerance δ} {P : Pattern f B.p B.q τ.ρ T (margin ι M) μ}

namespace Times
variable (D : Times P)

def eqns (r θ : ℝ → ℝ) (α : (ι → ℝ) → ι → ℝ) (x : Option ι → ℝ) :
    Option ι → ℝ
  | none => B.value (D.measure r x)
  | some i => clock P (x none) + B.offset τ P i + D.c i + α (D.relative r x) i - D.adjusted θ x i

theorem eqns_cont (h : Winding r θ f M μ)
    {α : (ι → ℝ) → ι → ℝ} (hc : Continuous α) : Continuous (D.eqns r θ α) := by
  apply continuous_pi
  rintro (_|i)
  · change Continuous (fun x => ∑ i, B.w i * (r (D.run x i))^2)
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((h.rad.comp (D.run_cont i)).pow 2)
  · have hh : Continuous (fun x => α (D.relative r x) i) :=
      (continuous_apply i).comp (hc.comp (D.relative_cont h))
    have ht := D.adjusted_cont h.ang i
    simp only [eqns]
    exact (((show Continuous (fun x : Option ι → ℝ =>
      clock P (x none) + B.offset τ P i + D.c i) by unfold clock; fun_prop).add hh).sub ht)

theorem simultaneous (h : Winding r θ f M μ) (hT : 0 ≤ T)
    {α : (ι → ℝ) → ι → ℝ} (hc : Continuous α)
    (hb : ∀ y i, |α y i| ≤ Real.pi) :
    ∃ x, (∀ j, |x j| ≤ 1) ∧ B.value (D.measure r x) = 0 ∧
      ∀ i, D.adjusted θ x i =
        clock P (x none) + B.offset τ P i + D.c i + α (D.relative r x) i := by
  have hl (x : Option ι → ℝ) (hx : ∀ j, |x j| ≤ 1) (j : Option ι)
      (hj : x j = -1) : 0 < D.eqns r θ α x j := by
    cases j with
    | none =>
      have he := D.bands h hT hx
      rw [hj,show clock P (-1) = P.x by unfold clock; ring] at he
      exact B.at_start τ P _ he
    | some i =>
      have ht := (abs_le.mp (D.adjusted_bd θ h.width x i)).2
      have hh := (abs_le.mp (hb (D.relative r x) i)).1
      have he : D.run x i = clock P (x none) + B.offset τ P i + D.c i - phaseRadius M := by
        unfold run; rw [hj]; ring
      rw [eqns]
      linarith only [ht,hh,he,show phaseRadius M = M + Real.pi + 1 from rfl]
  have hr (x : Option ι → ℝ) (hx : ∀ j, |x j| ≤ 1) (j : Option ι)
      (hj : x j = 1) : D.eqns r θ α x j < 0 := by
    cases j with
    | none =>
      have he := D.bands h hT hx
      rw [hj,show clock P 1 = P.y by unfold clock; ring] at he
      exact B.at_end τ P _ he
    | some i =>
      have ht := (abs_le.mp (D.adjusted_bd θ h.width x i)).1
      have hh := (abs_le.mp (hb (D.relative r x) i)).2
      have he : D.run x i = clock P (x none) + B.offset τ P i + D.c i + phaseRadius M := by
        unfold run; rw [hj]; ring
      rw [eqns]
      linarith only [ht,hh,he,show phaseRadius M = M + Real.pi + 1 from rfl]
  obtain ⟨x,hx,he⟩ := box_zero _ (D.eqns_cont h hc) hl hr
  exact ⟨x,hx,he none,fun i => (sub_eq_zero.mp (he (some i))).symm⟩

end Times

end TruthMines.PolynomialPegs
