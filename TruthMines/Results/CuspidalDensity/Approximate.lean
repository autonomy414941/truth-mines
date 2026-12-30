module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.CuspidalDensity.PolyShift

/-! # An approximate functional equation with a common sharp cutoff -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re line_im intBound norm_vertical_le)

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {q : Scale} {u v : ℕ → ℂ} {N δ T e R t : ℝ} {M : ℕ}
  {s : ℂ} {V f : ℂ → ℂ}

def rootLength (T e δ : ℝ) := T ^ (e/2+δ)

theorem rootLength_ge (hT : 1 ≤ T) (he : 0 ≤ e) (hδ : 0 < δ) :
    1 ≤ rootLength T e δ := Real.one_le_rpow hT (by positivity)

theorem TestBound.remainder (hv : TestBound V T e δ R t M)
    (hu : Small q u δ T) (hv' : Small q v δ T) (hf : ∀ w : ℂ, 1 < w.re →
      HasSum (pairTerm q u v w) (f w)) (hs : s.re = 1/2)
    (hT : 1 ≤ T) (he : 0 ≤ e) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hR : 2 ≤ R) (hc : e/2 + 3*δ ≤ δ*R) (w : ℂ) (hw : w.re = R) :
    ‖weighted V s f w - weighted V s (initial q u v (rootLength T e δ)) w‖ ≤
      2 * (1+|t|)^M / (1+|w.im|)^2 := by
  have ht : 0 < T := by linarith
  have hs' : R + 1/2 ≤ (s + w).re := by rw [add_re]; linarith
  have htail := outer_tail hu hv' hδ' (rootLength_ge hT he hδ) hR hs'
    (hf _ (by linarith))
  have hw' := hv.2 w (by linarith) hw.le
  rw [hw] at hw'
  have hn : 1 ≤ ‖w‖ := le_trans (by linarith) (re_le_norm w)
  rw [weighted,weighted,← sub_div,← mul_sub,norm_div,norm_mul]
  refine (div_le_self (by positivity) hn).trans ?_
  refine (mul_le_mul hw' htail (by positivity) (by positivity)).trans ?_
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (tail_cost hT hc) (by positivity)) (by positivity))
  exact le_of_eq (by unfold rootLength; ring)

theorem TestBound.approx (hv : TestBound V T e δ R t M)
    (hu : Small q u δ T) (hv' : Small q v δ T) (hd : Differentiable ℂ f)
    (hf : ∀ w : ℂ, 1 < w.re → HasSum (pairTerm q u v w) (f w)) (hs : s.re = 1/2)
    (hT : 1 ≤ T) (he : 0 ≤ e) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hR : 2 ≤ R) (hc : e/2 + 3*δ ≤ δ*R) :
    ‖verticalIntegral (weighted V s f) R‖ ≤
    ‖verticalIntegral (weighted V s (initial q u v (rootLength T e δ))) δ‖ +
      intBound * (2 * (1+|t|)^M) := by
  let P := initial q u v (rootLength T e δ)
  let E := fun w => weighted V s f w - weighted V s P w
  have hl : δ ≤ R := by linarith
  have hb (w : ℂ) (hw : w.re = R) :
      ‖E w‖ ≤ 2 * (1+|t|)^M / (1+|w.im|)^2 :=
    hv.remainder hu hv' hf hs hT he hδ hδ' hR hc w hw
  have hdw (g : ℂ → ℂ) (hg : Differentiable ℂ g) :
      DifferentiableOn ℂ (weighted V s g) {w | R ≤ w.re ∧ w.re ≤ R} :=
    ((hv.1.mono fun w hw => ⟨hl.trans hw.1,hw.2⟩).mul
      ((hg.comp ((differentiable_const s).add differentiable_id)).differentiableOn)).div
      differentiableOn_id (fun w hw =>
        norm_pos_iff.mp (lt_of_lt_of_le (by linarith [hw.1]) (re_le_norm w)))
  have hde : DifferentiableOn ℂ E {w | R ≤ w.re ∧ w.re ≤ R} :=
    (hdw _ hd).sub (hdw _ (initial_differentiable _ _ _ _))
  have ihe := (vertical_shift_regular le_rfl (by positivity : 0 ≤ 2 * (1+|t|)^M)
    hde (fun w hw hw' => hb w (le_antisymm hw' hw))).1
  obtain ⟨_,ihp,hp⟩ := hv.poly_shift hT he hδ hl q u v (rootLength T e δ) s
  have heq : verticalIntegral (weighted V s f) R =
      verticalIntegral (weighted V s P) R + verticalIntegral E R := by
    change Integrable (fun y : ℝ => weighted V s P ((R : ℂ) + (y : ℂ) * I)) at ihp
    unfold verticalIntegral
    rw [← mul_add,← integral_add ihp ihe]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    simp [E,P]
  rw [heq,hp]
  refine (norm_add_le _ _).trans (add_le_add le_rfl (norm_vertical_le ?_))
  intro y
  simpa only [line_im] using hb (line R y) (line_re _ _)

end TruthMines.Results.CuspidalDensity
