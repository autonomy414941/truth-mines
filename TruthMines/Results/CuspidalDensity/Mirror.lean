module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.CuspidalDensity.Statement

/-! # Two right-hand integrals from a weighted functional equation -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re)

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {R T e δ t : ℝ} {M : ℕ} {f : ℂ → ℂ} {s : ℂ}

private theorem move_outer {H : ℂ → ℂ} {C a b : ℝ}
    (hC : 0 ≤ C) (hab : a ≤ b) (ha : -R ≤ a) (hb : b ≤ R)
    (hsep : b ≤ -1 ∨ 1 ≤ a)
    (hd : DifferentiableOn ℂ H {w | -R ≤ w.re ∧ w.re ≤ R})
    (hg : ∀ w : ℂ, -R ≤ w.re → w.re ≤ R → ‖H w‖ ≤ C / (1+|w.im|)^2) :
    verticalIntegral (fun w => H w / w) a = verticalIntegral (fun w => H w / w) b := by
  have hl (w : ℂ) (h : a ≤ w.re ∧ w.re ≤ b) : 1 ≤ ‖w‖ := by
    rcases hsep with he | he
    · linarith [(abs_le.mp (abs_re_le_norm w)).1, h.2]
    · linarith [re_le_norm w, h.1]
  have hne (w : ℂ) (h : w ∈ {w : ℂ | a ≤ w.re ∧ w.re ≤ b}) : w ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le (hl w h))
  have h1 := (hd.mono (s := {w : ℂ | a ≤ w.re ∧ w.re ≤ b})
    (fun w hw => ⟨ha.trans hw.1,hw.2.trans hb⟩)).div differentiableOn_id hne
  refine (vertical_shift_regular hab hC h1 ?_).2.2
  intro w h1 h2
  change ‖H w / w‖ ≤ _
  rw [norm_div]
  exact (div_le_self (norm_nonneg _) (hl w ⟨h1,h2⟩)).trans (hg w (ha.trans h1) (h2.trans hb))

theorem center_residue {H : ℂ → ℂ} {C : ℝ} (hR : 2 ≤ R)
    (hd : DifferentiableOn ℂ H {w | -R ≤ w.re ∧ w.re ≤ R})
    (hC : 0 ≤ C)
    (hg : ∀ w : ℂ, -R ≤ w.re → w.re ≤ R → ‖H w‖ ≤ C / (1+|w.im|)^2) :
    verticalIntegral (fun w => H w / w) R =
      verticalIntegral (fun w => H w / w) (-R) + H 0 := by
  rw [← move_outer (a := 1) hC (by linarith) (by linarith) le_rfl (.inr le_rfl) hd hg,
    move_outer (b := -1) hC (by linarith) le_rfl (by linarith) (.inl le_rfl) hd hg]
  exact (vertical_shift_single_pole (by norm_num) (by norm_num) (by norm_num)
    hC (hd.mono fun w hw => ⟨by linarith [hw.1],by linarith [hw.2]⟩)
    (fun w h1 h2 => hg w (by linarith) (by linarith))).2.2

def weighted (V : ℂ → ℂ) (s : ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ := V w * f (s+w) / w

theorem mirror_integral (H V : ℂ → ℂ) (s : ℂ)
    (he : ∀ w : ℂ, w.re = R → star (H (-star w)) = V w * f (s+w)) :
    conj (verticalIntegral (fun w => H w / w) (-R)) = -verticalIntegral (weighted V s f) R := by
  have hh (y : ℝ) : conj (H (line (-R) y) / line (-R) y) = -weighted V s f (line R y) := by
    have hl : line (-R) y = -conj (line R y) := by
      apply Complex.ext <;> simp
    have hm := he (line R y) (line_re _ _)
    simp only [Complex.star_def] at hm
    rw [weighted,hl,map_div₀,hm,map_neg,starRingEnd_self_apply,div_neg]
  unfold verticalIntegral
  rw [map_mul, map_inv₀,map_mul,map_ofNat,conj_ofReal, ← integral_conj]
  change _ * ∫ y : ℝ, conj (H (line (-R) y) / line (-R) y) = _
  simp_rw [hh]
  rw [integral_neg,mul_neg]
  rfl

theorem two_integrals (h : FunctionalEquation f s T e δ R t M)
    (hR : 2 ≤ R) (hδ : δ ≤ 1/4) :
    ∃ U V, TestBound U T e δ R t M ∧ TestBound V T e δ R t M ∧
      ‖f s‖ ≤ ‖verticalIntegral (weighted U s f) R‖ + ‖verticalIntegral (weighted V s f) R‖ := by
  obtain ⟨H,U,V,h0,hu,⟨C,hC,hg⟩,h1,h2,h3⟩ := h
  refine ⟨U,V,h1,h2,?_⟩
  have he := center_residue hR hu hC hg
  have hpos : verticalIntegral (fun w => H w / w) R =
      verticalIntegral (weighted U s f) R := by
    unfold verticalIntegral
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    change H (line R y) / _ = _
    rw [(h3 (line R y) (by rw [line_re]; linarith) (line_re _ _).le).1]
    rfl
  rw [hpos,h0] at he
  have ht := mirror_integral (R := R) (f := f) H V s (fun w hw => (h3 w (by linarith) hw.le).2)
  have hn := congrArg norm ht
  rw [RCLike.norm_conj,norm_neg] at hn
  have hh := norm_sub_le (verticalIntegral (weighted U s f) R)
    (verticalIntegral (fun w => H w / w) (-R))
  rw [hn] at hh
  rw [he,add_sub_cancel_left] at hh
  rw [he]
  exact hh

end TruthMines.Results.CuspidalDensity
