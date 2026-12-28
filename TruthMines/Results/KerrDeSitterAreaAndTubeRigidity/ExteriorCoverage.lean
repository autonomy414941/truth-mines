module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.IsothermalAngles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-! # The separated chart covers every point of the open exterior -/
@[expose] public section
noncomputable section
open Set
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background

theorem polar_onto {f : ℝ→ℝ} {m M : ℝ} (C : Clock f m M) {u : ℝ} (h : |u|<1) :
    ∃ t∈Ioo 0 (C.time Real.pi), Real.cos (C.time.symm t)=u := by
  obtain ⟨lo,hi⟩:=abs_lt.mp h
  refine ⟨C.time (Real.arccos u),⟨?_,C.time.strictMono (Real.arccos_lt_pi.mpr lo)⟩,?_⟩
  · simpa only [C.zero] using C.time.strictMono (Real.arccos_pos.mpr hi)
  · rw [C.time.symm_apply_apply,Real.cos_arccos lo.le hi.le]

theorem radial_onto {f : ℝ→ℝ} {m M rp rc r : ℝ} (C : Clock f m M) (lo : rp<r) (hi : r<rc) :
    ∃ t∈Ioo 0 (C.time Real.pi), angleR rp rc (C.time.symm t)=r := by
  have g:=lo.trans hi;have den:=sub_pos.mpr g
  let u:=(rp+rc-2*r)/(rc-rp)
  have h : |u|<1 := abs_lt.mpr ⟨(lt_div_iff₀ den).mpr (by linarith),(div_lt_iff₀ den).mpr (by linarith)⟩
  obtain ⟨t,ht,eu⟩:=polar_onto C h
  refine ⟨t,ht,?_⟩
  rw [angleR,eu]
  dsimp only [u]
  field_simp [den.ne'] <;> ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
