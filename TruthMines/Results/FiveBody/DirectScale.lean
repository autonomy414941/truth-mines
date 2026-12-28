module

public import TruthMines.Results.FiveBody.PowerScale

/-!
# Scalar bounds for the directly negligible tests

D is an upper radius for the distance to the third particle, W for
its relative momentum and P for one exterior separation.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

def directShell (F v D W P : ℝ) : Shell :=
  ⟨F*v,P,F*v,F/v^2,F/v,D,W,1,1,1⟩

def directRate (F v D : ℝ) := F / (v^5 * D^4)

structure Direct (F k D W P : ℝ) : Prop where
  lower : 1 / (k^2000)^2 ≤ D
  upper : D ≤ k^3000
  speed : 1 ≤ W
  momentum : W ≤ F*k^2000
  distance : 1 ≤ P
  length : P ≤ F*k^2000
  cases : P ≤ F*k^800 ∨ 1/k^1996 ≤ D ∨ (1/k^3000 ≤ D ∧ W ≤ F*k^1500)

variable {F k D W P v : ℝ}

lemma direct_range (h : Large F k)
    (hd : InRange k D) (hw : InRange k W) (hp : InRange k P) :
    (directShell F (k^2000) D W P).Bounded k := by
  have hv := one_le_pow₀ (n := 2000) h.base
  have hm := h.times (by decide : 2000+1 ≤ 10000) hv le_rfl
  exact ⟨hm,hp,hm,h.ratio (by decide : 4000 ≤ 10000) (one_le_pow₀ hv)
    (by rw [← pow_mul]),h.ratio (by decide : 2000 ≤ 10000) hv le_rfl,
    hd,hw,h.const_range,h.const_range,h.const_range⟩

lemma Direct.range (hd : Direct F k D W P) (h : Large F k) :
    (directShell F (k^2000) D W P).Bounded k := by
  apply direct_range h
  · apply h.between (by decide : 4000 ≤ 10000) (by decide : 3000 ≤ 10000) _ hd.upper
    simpa only [← pow_mul] using hd.lower
  · exact h.simple (by decide) hd.speed (hd.momentum.trans h.scaled)
  · exact h.simple (by decide) hd.distance (hd.length.trans h.scaled)

lemma double_range (h : Large F k) (hl : 1 / (k^2000)^2 ≤ D) (hu : D ≤ k^3000) :
    (directShell F (k^2000) D 1 (F*D)).Bounded k := by
  rw [← pow_mul] at hl
  exact direct_range h (h.between (by decide) (by decide) hl hu) h.const_range
    (h.short (by decide) (by decide) hl hu)

lemma direct_raw (hf : 0 < F) (hv : 1 ≤ v) (hd : 0 < D) (hw : 0 ≤ W) (hk : 0 < k) :
    directRate F v D * (directShell F v D W P).Price F v .direct * (2^18*k) ≤
      2^21 * F^11 * k * W^3 * P^2 / (v^6 * D) := by
  have hv' : 0 < v := by linarith
  have he : F+F/v ≤ 2*F := by linarith [div_le_self hf.le hv]
  simp only [directRate,directShell,Shell.Price]
  calc
    _ ≤ F / (v^5 * D^4) * (D^3 * W^3 * (F*v)^3 * (2*F)^3 * P^2 *
        (F*v) * (F/v) * (F/v^2)^2) * (2^18*k) := by gcongr
    _ = _ := by field_simp

lemma double_raw (hf : 0 < F) (hv : 1 ≤ v) (hd : 0 < D) (hk : 0 < k) :
    directRate F v D * (directShell F v D 1 (F*D)).Price F v .double * (2^18*k) ≤
      2^21 * F^13 * k / (v^9 * D^2) := by
  have hv' : 0 < v := by linarith
  have he : F+F/v ≤ 2*F := by linarith [div_le_self hf.le hv]
  simp only [directRate,directShell,Shell.Price]
  calc
    _ ≤ F / (v^5 * D^4) * (1/v^3 * (F*v)^3 * (2*F)^3 * (F*D)^2 *
        (F*v) * (F/v) * (F/v^2)^2) * (2^18*k) := by gcongr
    _ = _ := by field_simp

end PhaseChange
end TruthMines.FiveBody
