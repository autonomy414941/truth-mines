module

public import TruthMines.Results.WilsonElectricTail.Statement.Star

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

/-- Rectangular periodic boxes with lengths
`2*(m+2) + (if odd then 1 else 0), y+5, z+5, t+5`.
The measured bond is in the first spatial direction. -/
structure Box where
  m : ℕ
  odd : Bool
  y : ℕ
  z : ℕ
  t : ℕ

namespace Box

variable (B : Box)

abbrev V := ZMod (B.y+5) × ZMod (B.z+5) × ZMod (B.t+5)

abbrev Layer := B.V × Fin 3 → G

/-- Edges in layers 0 through m+1, bonds joining successive layers, and two
boundary variables per transverse site. At the measured cut the seven
variables replaced by the star coordinates are unused Haar dummies. -/
abbrev Half :=
  ((Fin (B.m+2) × B.V × Fin 3) ⊕ (Fin (B.m+3) × B.V)) → G

abbrev dh : Measure B.Half := Measure.pi fun _ => dg

abbrev dl : Measure B.Layer := Measure.pi fun _ => dg

def vec (a : Fin 3) : B.V := ![(1,0,0),(0,1,0),(0,0,1)] a

def layer (x : B.Half) (j : Fin (B.m+2)) : B.Layer := fun p => x (.inl (j,p))

def line (x : B.Half) (j : Fin (B.m+3)) (p : B.V) := x (.inr (j,p))

def last (x : B.Half) := B.layer x (Fin.last (B.m+1))

def terminal (x : B.Half) := B.line x (Fin.last (B.m+2))

/-- A transverse plaquette and the three unordered axis pairs. -/
def surface (U : B.Layer) (v : B.V) (i j : Fin 3) :=
  U (v,i) * U (v+B.vec i,j) * (U (v+B.vec j,i))⁻¹ * (U (v,j))⁻¹

def layerWeight (b : ℝ) (U : B.Layer) : ℝ :=
  ∏ v : B.V, W b (B.surface U v 0 1) * W b (B.surface U v 0 2) * W b (B.surface U v 1 2)

/-- The plaquettes joining two complete transverse layers. -/
def joinWeight (b : ℝ) (U V : B.Layer) (q : B.V → G) : ℝ :=
  ∏ p : B.V × Fin 3, W b (q p.1 * V p * (q (p.1+B.vec p.2))⁻¹ * (U p)⁻¹)

def inside (b : ℝ) (x : B.Half) : ℝ :=
  (∏ i : Fin (B.m+2), B.layerWeight b (B.layer x i)) *
  (∏ j : Fin (B.m+1), B.joinWeight b (B.layer x j.castSucc) (B.layer x j.succ)
    (B.line x j.succ.castSucc))

/-- In an odd box the far reflection plane is a shared site layer. -/
def cap (b : ℝ) (U : B.Layer) (x : B.Half) :=
  B.layerWeight (b/2) U * B.joinWeight b (B.last x) U (B.terminal x)

/-- Half of a plaquette crossing a reflection plane through bonds. -/
def arch (U : B.Layer) (q : B.V → G) (p : B.V × Fin 3) :=
  (q p.1)⁻¹ * U p * q (p.1+B.vec p.2)

def far (p : B.V × Fin 3) (x : B.Half) := B.arch (B.last x) (B.terminal x) p

def near (p : B.V × Fin 3) (x : B.Half) := B.arch (B.layer x 0) (B.line x 0) p

def opposite (b : ℝ) (l r : B.Half) :=
  if B.odd then ∫ U, B.cap b U l * B.cap b U r ∂B.dl
  else ∏ p, W b (B.far p l * (B.far p r)⁻¹)

end Box

end TruthMines.Results.WilsonElectricTail
