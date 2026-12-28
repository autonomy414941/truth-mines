module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeKerr

/-! # Separated incident shear and lapse -/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet
open TruthMines.BlackHoleUniqueness Filter Set Topology


abbrev Interior (c : ℝ → ℂ) := ContDiffOn ℝ smoothOrder c (Ioo (-1 : ℝ) 1)
abbrev Polar (c : ℝ → ℂ) := ContDiffOn ℝ smoothOrder c (Icc (-1 : ℝ) 1)

def angular (κ : ℝ) (m : ℤ) {c : ℝ → ℂ} (h : Interior c) :
    Symbol κ 0 m (azimModeRe m c) (azimModeIm m c) := by
  refine ⟨base c, ?_⟩
  apply Represents.independent
  · intro x hx
    filter_upwards [isOpen_cylBand4.mem_nhds (memCyl hx)] with y hy
    have hy' : y 2 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hy
    have ha := (h.contDiffAt (isOpen_Ioo.mem_nhds hy')).comp y
      ((coordCLM4 2).contDiff.contDiffAt)
    have he : ContDiffAt ℝ smoothOrder
        (fun w : Vec4 => Complex.exp (Complex.I * (m : ℂ) * (w 3 : ℂ))) y :=
      (contDiffAt_const.mul
        (Complex.ofRealCLM.contDiff.comp (coordCLM4 3).contDiff).contDiffAt).cexp
    exact ha.mul he
  · intro x _
    change c (x 2) * Complex.exp (Complex.I * (m : ℂ) * (x 3 : ℂ)) = _
    simp [phase, mul_comm]
  · intro x _ t
    simp [join, azimModeRe, azimModeIm, line, basisVec4_apply]

def boost (b a : ℝ) : Background (unitKerrKappa b) (a * unitKerrKappa b)
    (kerrExpWeight b a) :=
  backgroundCoeff (a := fun _ => 1)
    (Real.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul ((contDiffOn_coord4 1 _).sub contDiffOn_const)))
    (fun _ => (mul_one _).symm)

def shearInput (b : ℝ) (m : ℤ) {c : ℝ → ℂ} (h : Interior c) :=
  ((boost b (-2)).scale (unitKerrKappa b)).left (angular _ m h) (add_zero _)

def firstInput (b : ℝ) (m : ℤ) {c : ℝ → ℂ} (h : Interior c) :=
  (boost b (-1)).left (angular _ m h) (γ := -unitKerrKappa b) (by ring)

def lapseInput (b : ℝ) (m : ℤ) {c : ℝ → ℂ} (h : Interior c) :=
  ((boost b (-1/2)).scale (1/2)).left (angular _ m h)
    (γ := -unitKerrKappa b + unitKerrKappa b / 2) (by ring)

variable {c d e : ℝ → ℂ} (b : ℝ) (m : ℤ)

def pWave (hc : Interior c) (hd : Interior d) (he : Interior e) :
    Wave (unitKerrKappa b) (-2 * unitKerrKappa b) m
      (cylPSubInitJet b (azimModeRe m c) (azimModeRe m d) (azimModeRe m e))
      (cylPSubInitJet b (azimModeIm m c) (azimModeIm m d) (azimModeIm m e)) :=
  ⟨Symbol.zero _ _ _, shearInput b m hc, shearInput b m hd, shearInput b m he,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

def qWave (hc : Interior c) (hd : Interior d) (he : Interior e) :
    Wave (unitKerrKappa b) (-unitKerrKappa b) m
      (cylQShearSym2InitJet b (azimModeRe m c) (azimModeRe m d) (azimModeRe m e))
      (cylQShearSym2InitJet b (azimModeIm m c) (azimModeIm m d) (azimModeIm m e)) :=
  ⟨Symbol.zero _ _ _, firstInput b m hc, firstInput b m hd, firstInput b m he,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

def ωWave (hc : Interior c) :
    Wave (unitKerrKappa b) (-unitKerrKappa b) m
      (cylQShearOmegaInitJet b (azimModeRe m c))
      (cylQShearOmegaInitJet b (azimModeIm m c)) :=
  ⟨lapseInput b m hc, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

end TruthMines.SubextremalKerrHorizonGluing.ModeJet
