module

public import TruthMines.Results.MatchedSpinEnds.Comparison
import Mathlib.Tactic.NormNum

/-! Three exteriors obstruct all choices of asymptotic chirality. -/
@[expose] public noncomputable section
open Complex
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds


variable {m n u v : ℕ} {A : Law m n} {g : Action m n} {p : Angular n}
    {B : Law u v} {l : Action u v} {q : Angular v}

theorem three_ends (h : Natural A g) (hp : Intertwines p g)
    (h' : Natural B l) (hq : Intertwines q l) {a b x y z x' y' z' : ℝ}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (xy' : x' ≠ y') (xz' : x' ≠ z') (yz' : y' ≠ z')
    (hx : Compatible A p a x ∨ Compatible B q b x')
    (hy : Compatible A p a y ∨ Compatible B q b y')
    (hz : Compatible A p a z ∨ Compatible B q b z') : False := by
  rcases hx with hx | hx
  · exact yz' (h'.unique hq (hy.resolve_left fun t => xy (h.unique hp hx t))
      (hz.resolve_left fun t => xz (h.unique hp hx t)))
  · exact yz (h.unique hp (hy.resolve_right fun t => xy' (h'.unique hq hx t))
      (hz.resolve_right fun t => xz' (h'.unique hq hx t)))

/-- Mass parameter 5, rotation parameters −1/14 and −29/14.
The rows are in order of increasing ring parameter after Myers–Perry. -/
theorem matched_example (h : Natural A g) (hp : Intertwines p g)
    (h' : Natural B l) (hq : Intertwines q l)
    (hx : Compatible A p (-15/7) (-2250/49) ∨ Compatible B q 2 (-40))
    (hy : Compatible A p (-15/7) (-2090/49) ∨ Compatible B q 2 (-320/9))
    (hz : Compatible A p (-15/7) (-4475/98) ∨ Compatible B q 2 (-79/2)) : False := by
  apply three_ends h hp h' hq _ _ _ _ _ _ hx hy hz <;> norm_num

end TruthMines.Results.MatchedSpinEnds
