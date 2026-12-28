module

public import TruthMines.Results.FiveBody.SlabLoss

/-!
# Scalar costs of the angular and targeting alternatives
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

def angularShell (F r D w l B : ℝ) : Shell :=
  ⟨F*r^20,F*r^20,F*r^20,F/(r^20)^2,F/r^20,D,w,tolerance F r l,B,1⟩

def tubeShell (F r D w l Q : ℝ) : Shell :=
  ⟨F*r^20,Q,F*r^20,F/(r^20)^2,F/r^20,D,w-1,tolerance F r l,1,F*r^22/Q⟩

namespace Slab

variable {F k r D w l : ℝ} (h : Slab F k r D w l)
include h

lemma angle_raw {B : ℝ} (hb : 0 ≤ B) :
    slabRate F w l * (angularShell F r D w l B).Price F (k^2000) .incoming * (2^18*k) ≤
      2^23 * F^9 * k^22 * B / r^20 * (w^2 * loss F r w l) := by
  let L := tolerance F r l
  have hk := h.large.kpos
  have hf := h.large.pos
  have hr := h.pos
  have hw := h.wpos
  have hl := h.tpos
  have hs := h.spin
  have hd := h.size
  have hd' := h.dpos
  have ht : F+L ≤ 2*k^7 := by linarith only [h.twide,h.large.at_least (by decide : 1 ≤ 7)]
  have he : L+F/r^20 ≤ 2*L := by linarith only [show F/r^20 ≤ L from le_max_right _ _]
  have hm := min_le_left (F/r^20) L
  simp only [angularShell,Shell.Price,slabRate]
  calc
    _ ≤ F*w/(1+w*l)^3 * ((F*r^20)^2 * (2*k^7)^3 * B * (F*r^20) * (F*r^20) *
        F * w * (2*L)^2 * (F/r^20) * (F/(r^20)^2)^2) * (2^18*k) := by
      unfold L at ht he hm ⊢
      gcongr
    _ = _ := by unfold loss L; field_simp

lemma tube_raw {Q : ℝ} (hq : 0 < Q) (hw : 2 ≤ w) (i : Fin 3) (b : Bool) :
    slabRate F w l * (tubeShell F r D w l Q).Price F (k^2000) (.tube i b) * (2^18*k) ≤
      2^24 * F^11 * k^22 * (r^24 * loss F r w l) := by
  let L := tolerance F r l
  have hk := h.large.kpos
  have hf := h.large.pos
  have hr := h.pos
  have hw' := h.wpos
  have hl := h.tpos
  have hs := h.spin
  have hd := h.size
  have hd' := h.dpos
  have ht : F+L ≤ 2*k^7 := by linarith only [h.twide,h.large.at_least (by decide : 1 ≤ 7)]
  have he : L+F/r^20 ≤ 2*L := by linarith only [show F/r^20 ≤ L from le_max_right _ _]
  have hm := min_le_left (F/r^20) L
  have hh : w/2 ≤ w-1 := by linarith
  have hh' : 0 < w-1 := by linarith
  simp only [tubeShell,Shell.Price,slabRate]
  calc
    _ ≤ F*w/(1+w*l)^3 * ((F*r^20)^3 * (2*k^7)^3 * Q^2 * (F*r^20) *
        F * (2*L)^2 * (F*r^22/Q)^2 / (w/2) * (F/r^20) * (F/(r^20)^2)^2) * (2^18*k) := by
      unfold L at ht he hm ⊢
      gcongr
    _ = _ := by unfold loss L; field_simp

end Slab

end PhaseChange
end TruthMines.FiveBody
