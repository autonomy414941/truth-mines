module

public import TruthMines.Results.PolynomialPegs.Trial

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {δ T M μ : ℝ} {r θ f : ℝ → ℝ} {B : Weights ι}
    {τ : B.Tolerance δ} {P : Pattern f B.p B.q τ.ρ T (margin ι M) μ}

namespace Times
variable (D : Times P)

/-- Subtract one common phase before using the box theorem. At the final
balance all radii will be comparable, so clipping is then inactive. -/
def anchor (θ : ℝ → ℝ) (x : Option ι → ℝ) := θ (D.run x B.a) - D.run x B.a

def adjusted (θ : ℝ → ℝ) (x : Option ι → ℝ) (i : ι) :=
  D.run x i + max (-M) (min M (θ (D.run x i) - D.run x i - D.anchor θ x))

theorem adjusted_cont (hc : Continuous θ) (i : ι) :
    Continuous (fun x => D.adjusted θ x i) := by
  have ha : Continuous (D.anchor θ) :=
    (hc.comp (D.run_cont B.a)).sub (D.run_cont B.a)
  exact (D.run_cont i).add (continuous_const.max (continuous_const.min
    (((hc.comp (D.run_cont i)).sub (D.run_cont i)).sub ha)))

theorem adjusted_bd (θ : ℝ → ℝ) (hm : 0 ≤ M) (x : Option ι → ℝ) (i : ι) :
    |D.adjusted θ x i - D.run x i| ≤ M := by
  unfold adjusted
  rw [add_sub_cancel_left]
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem adjusted_eq (h : Winding r θ f M μ) (hT : 0 ≤ T)
    {x : Option ι → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |D.relative r x i - 1| ≤ 1/2)
    (i : ι) : θ (D.run x i) = D.anchor θ x + D.adjusted θ x i := by
  have hp (j : ι) := hT.trans (D.after h.width hx j)
  have hc (j l : ι) : r (D.run x j) ≤ 2*r (D.run x l) := by
    have hu : D.relative r x j ≤ 4 * D.relative r x l := by
      linarith [(abs_le.mp (hy j)).2,(abs_le.mp (hy l)).1]
    unfold relative measure at hu
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right (h.slow.pos _)] at hu
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (h.positive _ (hp l)).le)
    linarith
  have hb : |θ (D.run x i) - D.run x i - D.anchor θ x| ≤ M :=
    h.turn _ (hp _) _ (hp _) (hc _ _) (hc _ _)
  unfold adjusted
  rw [min_eq_right (abs_le.mp hb).2, max_eq_right (abs_le.mp hb).1]
  ring

end Times

end TruthMines.PolynomialPegs
