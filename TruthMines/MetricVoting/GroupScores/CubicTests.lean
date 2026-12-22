module

public import TruthMines.MetricVoting.GroupScores.ScalarGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cubic test for small groups

After clearing the denominator of `smallWeight`, one copy of the rounding
supplies a size and the other two copies supply the packed score and area.
The test sums over all three choices of the size.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores.Tables

variable (f : Tables)

def cubicTerm (X fee : ℝ → ℝ) (a b c : Point) : ℝ :=
  100 * a.s * f.packedMix X b c -
    (100 + 891 * a.s) * (f.areaMix b c + (fee b.s + fee c.s)/2)

def triple (X fee : ℝ → ℝ) (a b c : Point) : ℝ :=
  f.cubicTerm X fee a b c + f.cubicTerm X fee b a c + f.cubicTerm X fee c a b

def CubicTests (m : Mesh) (X : ℝ → ℝ) : Prop :=
  ∀ a b c, Point.Pair m a b → Point.Pair m a c → Point.Pair m b c →
    a.s ≤ 1/4 → b.s ≤ 1/4 → c.s ≤ 1/4 →
    f.triple X f.h a b c ≤ 0 ∧
      (a.z = 1 → b.z = 1 → c.z = 1 → f.triple X (fun _ => 0) a b c ≤ 0)

private theorem symm_avg (E : Mean) (g : Shift → Shift → Shift → ℝ)
    (h : ∀ a b c, g a b c + g b a c + g c a b ≤ 0) :
    E.avg (fun a => E.avg (fun b => E.avg (fun c => g a b c))) ≤ 0 := by
  have hc : E.avg (fun a => E.avg (fun b =>
      E.avg (fun c => g a b c + g b a c + g c a b))) ≤ 0 :=
    E.upper fun a => E.upper fun b => E.upper (h a b)
  have he (a) : E.avg (fun b => E.avg (fun c => g c a b)) =
      E.avg (fun c => E.avg (fun b => g c a b)) := E.swap _
  simp only [E.add, he] at hc
  rw [E.swap (fun a b => E.avg (fun c => g b a c))] at hc
  linarith only [hc]

variable {f} {X H : ℝ → ℝ} {m : Mesh}

theorem CubicTests.estimate (ht : f.CubicTests m X) (hf : Pieces f m X H)
    (q s z : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1/4) (hq : 0 ≤ q) (hb : q ≤ 1-s)
    (hz : 1-s ≤ z) (h1 : z ≤ 1) :
    smallWeight s * f.packed q (1-s) z -
      (f.J q - f.J (q+z-(1-s)) + f.J z - f.J 1) ≤ if z = 1 then 0 else f.h s := by
  let p : Point := ⟨q,1-s,z⟩
  have hp : p.Legal := ⟨hq,hb,hz,h1⟩
  have hps : p.s = s := sub_sub_cancel 1 s
  obtain ⟨E,v,hv⟩ := Point.draw m hp
  have hu (t) : (v t).s ≤ 1/4 := (hv.size.atShift t).upper hf.quarter (hps.trans_le hs1)
  let fee : ℝ → ℝ := if z = 1 then fun _ => 0 else f.h
  have hj : E.avg (fun t => fee (v t).s) = fee p.s := by
    unfold fee
    split
    · exact E.const 0
    · exact hv.size.linear hf.h
  have hh (a b c : Shift) : f.triple X fee (v a) (v b) (v c) ≤ 0 := by
    have hc := ht _ _ _ (hv.pair hp a b) (hv.pair hp a c) (hv.pair hp b c)
      (hu a) (hu b) (hu c)
    unfold fee
    split
    next he =>
      have hz' (t) : (v t).z = 1 := (hv.top.atShift t).eq (show m.knot z from he.symm ▸ m.one)
        |>.trans he
      exact hc.2 (hz' a) (hz' b) (hz' c)
    next => exact hc.1
  have hi := symm_avg E (fun a b c => f.cubicTerm X fee (v a) (v b) (v c)) hh
  simp only [cubicTerm, E.add, E.sub, E.div, E.mulLeft, E.mulRight, E.const, hj,
    packed_avg hf hv, area_avg hf hv, hv.size.mean, hps] at hi
  have he : fee s = if z = 1 then 0 else f.h s := by unfold fee; split <;> rfl
  rw [← he, sub_le_iff_le_add, smallWeight, div_mul_eq_mul_div,
    div_le_iff₀ (show 0 < 100 + 891*s by linarith)]
  simp only [Point.y, p] at hi
  linarith only [hi]

end TruthMines.MetricVoting.GroupScores.Tables
