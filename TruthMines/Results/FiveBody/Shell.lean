module

public import TruthMines.Results.FiveBody.PhysicalAimed
public import TruthMines.Results.FiveBody.PhysicalDouble

/-!
# Four families of phase windows

The ten lengths are bounds on exterior momentum, two exterior distances,
binary separation, binary separation times momentum, the two messenger
variables, triple spin, exterior pair spin and transverse aiming error.
The price of a window omits only scale-independent factors.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

inductive Test
  | incoming
  | tube (i : Fin 3) (b : Bool)
  | direct
  | double
  deriving Fintype

def Test.group : Test → Grouping
  | .double => .two
  | _ => .triple

structure Shell where
  V : ℝ
  Q : ℝ
  R : ℝ
  r : ℝ
  N : ℝ
  D : ℝ
  W : ℝ
  L : ℝ
  B : ℝ
  J : ℝ

namespace Shell

def Pos (s : Shell) :=
  0 < s.V ∧ 0 < s.Q ∧ 0 < s.R ∧ 0 < s.r ∧ 0 < s.N ∧ 0 < s.D ∧ 0 < s.W ∧ 0 < s.L ∧ 0 < s.B ∧ 0 < s.J

def Price (s : Shell) (F v : ℝ) : Test → ℝ
  | .incoming =>
    s.V^2 * (F+s.L)^3 * s.B * s.Q * s.R * s.D * s.W * (s.L+s.N)^2 *
      min s.N s.L * s.r^2
  | .tube _ _ =>
    s.V^3 * (F+s.L)^3 * s.Q^2 * s.R * s.D * (s.L+s.N)^2 * s.J^2 / s.W *
      min s.N s.L * s.r^2
  | .direct => s.D^3 * s.W^3 * s.V^3 * (F+s.N)^3 * s.Q^2 * s.R * s.N * s.r^2
  | .double => 1/v^3 * s.V^3 * (F+s.N)^3 * s.Q^2 * s.R * s.N * s.r^2

lemma Pos.price {s : Shell} {F v : ℝ} (hs : s.Pos) (hF : 0 < F)
    (hv : 0 < v) (j : Test) : 0 < s.Price F v j := by
  obtain ⟨hV,hQ,hR,hr,hN,hD,hW,hL,hB,hJ⟩ := hs
  cases j <;> unfold Price <;> positivity

end Shell

/-- Only the displacement and velocity relative to center zero enter
the tube. The reconstruction here uses a zero free center. -/
def axis (m : Masses) (e : Arrangement) (i : Fin 3) (o : Exterior) : PairPhase :=
  let z := (exterior (firstOuter m .triple e) (lastOuter m .triple e) e).symm (0,o)
  z i - z 0

def slope (m : Masses) (b : Bool) : ℝ :=
  if b then 1/m.pair.total else -(1/m.third)

def detail (m : Masses) (e : Arrangement) (s : Shell) (F v : ℝ)
    (o : Exterior) (y u x z : Space) : Test → Prop
  | .incoming =>
    ‖spin o.2.1.1 o.2.1.2‖ ≤ s.B ∧ s.D/2 ≤ ‖y‖ ∧ ‖y‖ ≤ s.D ∧ ‖u‖ ≤ s.W ∧
    ‖spin x z + spin y u‖ ≤ s.L
  | .tube i b =>
    (axis m e i o).1 ≠ 0 ∧ aimed (axis m e i o).1 (axis m e i o).2 u (slope m b) s.J ∧
    y ≠ 0 ∧ ‖y‖ ≤ s.D ∧ s.W/2 ≤ ‖u‖ ∧ ‖u‖ ≤ s.W ∧ ‖spin x z + spin y u‖ ≤ s.L
  | .direct => ‖y‖ ≤ s.D ∧ ‖u‖ ≤ s.W
  | .double => 0 < ‖y‖ ∧ v^2*‖y‖ ≤ F ∧ ‖u‖^2 * ‖y‖ ≤ F

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

def cell (s : Shell) (F v : ℝ) (j : Test) : Set (FullPhase ι) :=
  {a | let d := jacobi hm p j.group e a
       let w := d.1
       let o := d.2.1
       let y := d.2.2.1
       let x := d.2.2.2
       ‖w‖ ≤ F ∧ physicalTest hm p s.V s.Q s.R F s.r s.N F a w o x.1 x.2 ∧
       detail (labelMasses M hm p) e s F v o y.1 y.2 x.1 x.2 j}

def weight (v : ℝ) (j : Test) (a : FullPhase ι) : ℝ :=
  match j with
  | .double => 1 + ‖(jacobi hm p .two e a).2.2.1.2‖/v
  | _ => 1

omit [Fintype ι] in
lemma weight_nonneg {v : ℝ} (hv : 0 < v) (j : Test) (a : FullPhase ι) :
    0 ≤ weight hm p e v j a := by
  cases j <;> simp only [weight] <;> positivity

end PhaseChange
end TruthMines.FiveBody
