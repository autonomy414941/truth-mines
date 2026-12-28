module

public import TruthMines.Results.FiveBody.CellFactor
public import TruthMines.Results.FiveBody.ShellRounding

/-!
# Unrounded tests imply membership in the rounded cells
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

def aligned (s : Shell) (y u : Space) : Test → Prop
  | .incoming => s.D = ‖y‖
  | .tube _ _ => s.W = ‖u‖
  | _ => True

lemma detail_round {m : Masses} {e : Arrangement} {s t : Shell} {F v : ℝ}
    {o : Exterior} {y u x z : Space} {j : Test} (h : s.Rounds t)
    (hd : detail m e s F v o y u x z j) (ha : aligned s y u j) :
    detail m e t F v o y u x z j := by
  obtain ⟨_,_,_,_,_,hd',hw,hl,hb,hj⟩ := h
  cases j with
  | incoming =>
    obtain ⟨h₁,_,h₃,h₄,h₅⟩ := hd
    change s.D = ‖y‖ at ha
    exact ⟨h₁.trans hb.1,by linarith only [ha,hd'.2],h₃.trans hd'.1,h₄.trans hw.1,h₅.trans hl.1⟩
  | tube i b =>
    obtain ⟨h₁,h₂,h₃,h₄,_,h₆,h₇⟩ := hd
    change s.W = ‖u‖ at ha
    exact ⟨h₁,le_trans h₂ hj.1,h₃,h₄.trans hd'.1,by linarith only [ha,hw.2],
      h₆.trans hw.1,h₇.trans hl.1⟩
  | direct => exact ⟨hd.1.trans hd'.1,hd.2.trans hw.1⟩
  | double => exact hd

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

lemma cell_round {s t : Shell} {F v : ℝ} {a : FullPhase ι} {j : Test}
    (h : s.Rounds t) (ha : a ∈ cell hm p e s F v j)
    (hb : let d := jacobi hm p j.group e a
          aligned s d.2.2.1.1 d.2.2.1.2 j) :
    a ∈ cell hm p e t F v j := by
  obtain ⟨hc,⟨he,hg,hr,hq,h₁,h₂,hx,hz⟩,hd⟩ := ha
  have hd' := detail_round h hd hb
  obtain ⟨hv,hQ,hR,hr',hn,_⟩ := h
  exact ⟨hc,⟨he,hg,hr.trans hR.1,hq.trans hQ.1,h₁.trans hv.1,h₂.trans hv.1,
    hx.trans hr'.1,hz.trans hn.1⟩,hd'⟩

end PhaseChange
end TruthMines.FiveBody
