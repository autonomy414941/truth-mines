module
public import TruthMines.Results.SubextremalKerrHorizonGluing.SubextremalTeukolskyInvert

/-! The oblate horizon parameter covers the entire open physical spin interval. -/

@[expose] public section
noncomputable section

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

lemma exists_unitKerrSpin_eq (χ : ℝ) (hχ : |χ|<1) :
    ∃ b : ℝ,|b|<1 ∧ unitKerrSpin b=χ := by
  let d:=Real.sqrt (1-χ^2)
  have hχ2 : χ^2<1 := by
    have h:=abs_lt.mp hχ
    nlinarith [mul_pos (by linarith [h.1] : 0<1+χ) (by linarith [h.2] : 0<1-χ)]
  have hdp : 0<d := Real.sqrt_pos.mpr (by linarith)
  have hd : d^2=1-χ^2 := Real.sq_sqrt (by linarith)
  let b:=χ/(1+d)
  have hden : 0<1+d := by linarith
  refine ⟨b,?_,?_⟩
  · rw [show b=χ/(1+d) from rfl,abs_div,abs_of_pos hden,div_lt_iff₀ hden]
    linarith
  · unfold unitKerrSpin b
    have hb : 0<1+(χ/(1+d))^2 := by positivity
    apply (div_eq_iff hb.ne').mpr
    field_simp [hden.ne'] <;> nlinarith [congrArg (χ*·) hd]

end TruthMines.SubextremalKerrHorizonGluing
