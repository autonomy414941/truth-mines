module

public import TruthMines.Results.PositiveTwists.Linear
public import TruthMines.Results.PositiveTwists.CloseLoop

/-! # The delta residue gives exactly the two vertical Cauchy integrals -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

open scoped Classical

variable {z : ℂ} {u : ι → ℂ → ℂ}

def principal (i : ι) (z : ℂ) (j : ι) (w : ℂ) :=
  if i = j then (z-w)⁻¹ else 0

theorem principal_bound (D : Rows ι) (i : ι) (hz : 1/8 < z.re) :
    D.KernelBound (z.re-1/8)⁻¹ (principal i z) := by
  have hd := sub_pos.mpr hz
  have hm (w : ℂ) (hw : |w.re| = 1/8) : z.re-1/8 ≤ |z.re-w.re| := by
    linarith [le_abs_self w.re, le_abs_self (z.re-w.re)]
  have hc (j : ι) (v : ℝ → ℂ) (hv : Continuous v) (h : ∀ t, |(v t).re| = 1/8) :
      Continuous (fun t => principal i z j (v t)) := by
    unfold principal
    split
    · exact (continuous_const.sub hv).inv₀ (fun t => avoid_line hd (hm _ (h t)))
    · exact continuous_const
  refine ⟨by positivity, fun j => hc j _ (line_cont _) (by intro; norm_num),
    fun j => hc j _ (line_cont _).neg (by intro; norm_num), ?_⟩
  intro j w hw
  have hh := D.height_one (le_refl 1) j w.im
  apply le_trans _ (le_mul_of_one_le_right (by positivity) hh)
  unfold principal
  split
  · rw [norm_inv]
    apply inv_anti₀ hd
    apply (hm w hw).trans
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  · rw [norm_zero]; positivity

variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem principal_layer (D : Rows ι) (h : ∀ i, Window (u i)) (hf : D.Boundary (edge u))
    (i : ι) (hz : 1/8 < z.re) :
    D.layer (edge u) (principal i z) = D.polar (1/8) u i z := by
  rw [layer, line_sum ((D.principal_bound i hz).int hf), tsum_eq_single i]
  · have hv : (1/8 : ℝ) ∈ Icc (1/9) (1/8) := by norm_num
    have h1 := (h i).integrable hv hz.ne'
    have h2 := (h (D.dual i)).integrable hv
      (show (-z).re ≠ 1/8 by rw [Complex.neg_re]; linarith)
    rw [polar, cauchy, cauchy, verticalIntegral, verticalIntegral, ← mul_add]
    congr 1
    refine Eq.trans ?_ (integral_add h1 h2)
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [density, edge, principal, ↓reduceIte, sub_neg_eq_add]
    rw [show ∀ y : ℂ, -z - y = -(z + y) by intro; ring, div_neg, div_eq_mul_inv,
      div_eq_mul_inv, sub_eq_add_neg]
    rfl
  · intro j hj
    simp [density, principal, Ne.symm hj]

end Rows

end TruthMines.Results.PositiveTwists
