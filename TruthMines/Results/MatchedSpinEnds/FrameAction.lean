module

public import TruthMines.Results.MatchedSpinEnds.Statement.Frames
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp

/-! Covariance of connection derivatives in a rotated parallel frame. -/
@[expose] public noncomputable section
open Complex
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

variable {m n : ℕ}

namespace Rotation

variable (g : Rotation m n)

def low (x : Low) : Low := fun i => g.sign i • x (g.back i)

def mid (x : Even m) : Even m := (g.even x.1, fun i j =>
  g.sign i • g.sign j • x.2 (g.back i) (g.back j))

def next (x : Odd m n) : Odd m n :=
  (g.odd x.1, fun i => g.sign i • g.even (x.2 (g.back i)))

def top (x : Top n) : Top n := fun i => g.sign i • g.odd (x (g.back i))

def point (p : Point m n) : Point m n :=
  (p.1, g.low p.2.1, g.mid p.2.2.1, g.next p.2.2.2.1, g.top p.2.2.2.2)

lemma acts (p : Point m n) : value (g.point p) = g.input (value p) := rfl

lemma derivative (p : Point m n) (i : Ix) :
    velocity (g.point p) i = g.sign i • g.input (velocity p (g.back i)) := rfl

lemma along (x y : Input m n) (t : ℝ) :
    g.input (x + t • y) = g.input x + t • g.input y := by
  ext <;> simp [input, mul_left_comm]

end Rotation

lemma scalar_along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E → ℂ}
    (ha : Differentiable ℝ a) (x y : E) :
    HasDerivAt (fun t : ℝ => a (x + t • y)) (fderiv ℝ a x y) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x)
  simpa [Function.comp_def] using
    (ha _).hasFDerivAt.comp_hasDerivAt (0:ℝ) h

variable {A : Law m n} {g : Rotation m n}

def diff (A : Law m n) (v : Bool) (i j : Ix) (p : Point m n) (k : Ix) : ℂ :=
  fderiv ℝ (A v i j) (value p) (velocity p k)

lemma Covariant.diff_eq (h : Covariant A g) (ha : ∀ v i j, ContDiff ℝ 3 (A v i j))
    (v : Bool) (i j : Ix) (p : Point m n) (k : Ix) :
    diff A v i j (g.point p) k = (g.sign k : ℂ) *
      (g.phase v * g.spin i / g.spin j * diff A v i j p (g.back k)) := by
  have hd := (ha v i j).differentiable (by decide)
  have hr (x y : Input m n) :
      fderiv ℝ (A v i j) (g.input x) (g.input y) =
        g.phase v * g.spin i / g.spin j * fderiv ℝ (A v i j) x y := by
    apply (scalar_along hd _ _).unique
    apply ((scalar_along hd x y).const_mul _).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun t => by dsimp only; rw [← g.along, h]
  rw [diff, g.acts, g.derivative, map_smul, hr, Complex.real_smul]
  rfl

end TruthMines.Results.MatchedSpinEnds
