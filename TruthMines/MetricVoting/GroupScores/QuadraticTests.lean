module

public import TruthMines.MetricVoting.GroupScores.ScalarGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two quadratic tests for the metric guarantee

Each grid check pairs two points from a common cell. The multiplier terms
use the outside mass from one point and the ranks from the other.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores.Tables

variable (f : Tables)

def firstTerm (H : ℝ → ℝ) (b : ℝ) (p : Point) : ℝ :=
  f.c b * f.A p.q - f.t b * f.e p.q - f.d b * (p.q + f.W p.q - f.L) -
    f.D * (f.d b - f.t b) * H p.q

def secondTerm (b : ℝ) (p : Point) : ℝ :=
  f.c b * f.A p.z - f.t b * f.e p.z - f.d b * (p.q + f.W p.q - f.W p.z)

def pairValue (X : ℝ → ℝ) (g : ℝ → Point → ℝ) (a b : Point) :=
  f.packedMix X a b + (g a.b b + g b.b a)/2

structure QuadraticTests (m : Mesh) (X H : ℝ → ℝ) : Prop where
  first : ∀ a b, Point.Pair m a b → a.z = 1 → b.z = 1 →
    0 ≤ f.pairValue X (f.firstTerm H) a b
  second : ∀ a b, Point.Pair m a b → 0 ≤ f.pairValue X f.secondTerm a b

variable {f} {m : Mesh} {X H : ℝ → ℝ} {E : Mean} {p : Point} {v : Shift → Point}

private theorem from_pairs (hf : Pieces f m X H) (hv : Point.Draw m E p v)
    (g : ℝ → Point → ℝ)
    (hl : E.avg (fun u => E.avg (fun t => g (v u).b (v t))) = g p.b p)
    (h : ∀ u t, 0 ≤ f.pairValue X g (v u) (v t)) :
    0 ≤ f.packed p.q p.b p.z + g p.b p := by
  have hh : 0 ≤ E.avg (fun u => E.avg (fun t => f.pairValue X g (v u) (v t))) :=
    E.lower fun u => E.lower (h u)
  have hr := (E.swap (fun u t => g (v u).b (v t))).symm.trans hl
  simp only [pairValue, E.add, E.div, packed_avg hf hv, hl, hr] at hh
  linarith only [hh]

theorem QuadraticTests.estimateOne (ht : f.QuadraticTests m X H) (hf : Pieces f m X H)
    (hD : 0 ≤ f.D) (q b : ℝ) (hq : 0 ≤ q) (hb : q ≤ b) (h1 : b ≤ 1) (htb : f.t b ≤ f.d b) :
    f.d b * (q + f.W q - f.L) ≤
      f.packed q b 1 + f.c b * f.A q - f.t b * f.e q -
        f.D * (f.d b - f.t b) * max (f.A q) 0 := by
  let p : Point := ⟨q,b,1⟩
  have hp : p.Legal := ⟨hq,hb,h1,le_rfl⟩
  obtain ⟨E,v,hv⟩ := Point.draw m hp
  have hz (t) : (v t).z = 1 := (hv.top.atShift t).eq m.one
  have hl : E.avg (fun u => E.avg (fun t => f.firstTerm H (v u).b (v t))) =
      f.firstTerm H p.b p := by
    simp only [firstTerm, E.add, E.sub, E.mulLeft, E.mulRight, E.const,
      hv.bottom.linear hf.A, hv.bottom.linear hf.e, hv.bottom.linear hf.W,
      hv.bottom.linear hf.pos, hv.bottom.mean, hv.outside.linear hf.d, hv.outside.linear hf.c,
      hv.outside.linear hf.t]
  have h := from_pairs hf hv _ hl (fun u t => ht.first _ _ (hv.pair hp u t) (hz u) (hz t))
  have hpos (t) : H (v t).q = max (f.A (v t).q) 0 :=
    hf.major _ ((hv.bottom.atShift t).lower m.zero hq)
      ((hv.bottom.atShift t).upper m.one (hb.trans h1)) (hv.bottom.atShift t).1
  have hle : max (f.A q) 0 ≤ H q := by
    change max (f.A p.q) 0 ≤ H p.q
    rw [← hv.bottom.linear hf.pos, ← hv.bottom.linear hf.A]
    exact max_le (E.mono fun t => (le_max_left _ _).trans_eq (hpos t).symm)
      (E.lower fun t => (le_max_right _ _).trans_eq (hpos t).symm)
  simp only [firstTerm, p] at h
  linarith only [h, mul_le_mul_of_nonneg_left hle (mul_nonneg hD (sub_nonneg.mpr htb))]

theorem QuadraticTests.estimateTwo (ht : f.QuadraticTests m X H) (hf : Pieces f m X H)
    (q b z : ℝ) (hq : 0 ≤ q) (hb : q ≤ b) (hz : b ≤ z) (h1 : z ≤ 1) :
    f.d b * (q + f.W q - f.W z) ≤
      f.packed q b z + f.c b * f.A z - f.t b * f.e z := by
  let p : Point := ⟨q,b,z⟩
  have hp : p.Legal := ⟨hq,hb,hz,h1⟩
  obtain ⟨E,v,hv⟩ := Point.draw m hp
  have hl : E.avg (fun u => E.avg (fun t => f.secondTerm (v u).b (v t))) =
      f.secondTerm p.b p := by
    simp only [secondTerm, E.add, E.sub, E.mulLeft, E.mulRight,
      hv.top.linear hf.A, hv.top.linear hf.e, hv.bottom.linear hf.W,
      hv.top.linear hf.W, hv.bottom.mean, hv.outside.linear hf.d, hv.outside.linear hf.c,
      hv.outside.linear hf.t]
  have h := from_pairs hf hv _ hl (fun u t => ht.second _ _ (hv.pair hp u t))
  simp only [secondTerm, p] at h
  linarith only [h]

end TruthMines.MetricVoting.GroupScores.Tables
