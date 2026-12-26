module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt

/-!
# A quantitative obstruction to chiral equality on a ring

The quotient of (-1,1) × (ℝ³ \\ {0}) by positive dyadic dilations
is a collar of S¹ × S², with circle coordinate log₂ |x| modulo one.
The connection may differ from Levi-Civita by any smooth tensor, even
one that is only defined upstairs. Only the metric has to descend.

A nonzero parallel ordinary half-spinor provides a parallel orthogonal triple.
The claim concerns the triple directly. Its equations are imposed only on
the open positive side. For every constant c there is a point off the locus where Dν is scalar
on tangent vectors and the tangential torsion lowers to a three-form.
At that point there is a single orthonormal pair witnessing a gap larger
than |c| / 48 simultaneously for all comparisons with shape k and signed
torsion 2(c−k) times the cross product in the induced orientation.

In particular a smooth umbilic face excludes a Levi-Civita triple, even
after a smooth positive conformal rescaling. For a connection with Dν
still scalar, arbitrary three-form torsion is also excluded.

A model with nonzero torsion is the metric ds² + |x|⁻² dx², where |·|
is the Euclidean length. Declare (∂s, |x| ∂₁, |x| ∂₂, |x| ∂₃) parallel
and use constant quaternion units in that frame. This gives Dν = 0.
The torsion on the last three fields is the negative of their bracket
xᵢ ∂ⱼ − xⱼ ∂ᵢ, nonzero for some pair at every point.

For context on the exact case see Jentsch, Moroianu and Semmelmann,
arXiv:1107.1603, Theorem 1.2 and §3.3, and the taut contact sphere
classification in Geiges and Gonzalo Pérez, arXiv:math/0110106, Theorem 3.
Here even the induced coframe on the cover need not descend.
-/

@[expose] public section
noncomputable section

open Set Filter VectorField TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology

namespace TruthMines.Results.RingChiralObstruction

abbrev E := Fin 3 → ℝ
def U : Set E := {0}ᶜ
abbrev A := ℝ × E
abbrev EndA := A →L[ℝ] A
abbrev Form := A →L[ℝ] A →L[ℝ] ℝ

def tube : Set A := Ioo (-1) 1 ×ˢ U
def side : Set A := Ioo 0 1 ×ˢ U
def N : A := (1,0)
def tanMap : E →L[ℝ] A := ContinuousLinearMap.inr ℝ ℝ E
def deck (n : ℤ) : EndA :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod ((2 : ℝ)^n • ContinuousLinearMap.snd ℝ ℝ E)

abbrev Ix := Fin (Module.finrank ℝ A)
def axes := Module.finBasis ℝ A
def gram (g : A → Form) (p : A) : Matrix Ix Ix ℝ :=
  Matrix.of fun i j => g p (axes i) (axes j)
def coord (i : Ix) : A →L[ℝ] ℝ := (axes.coord i).toContinuousLinearMap

/-- Smooth Riemannian metric and an arbitrary smooth correction tensor P.
Only the face itself is required to have adapted normal coordinates. -/
structure Collar where
  g : A → Form
  P : A → A →L[ℝ] EndA
  smooth : ContDiffOn ℝ ∞ g tube
  smoothP : ContDiffOn ℝ ∞ P tube
  symm : ∀ p ∈ tube, ∀ v w, g p v w = g p w v
  pos : ∀ p ∈ tube, ∀ v, v ≠ 0 → 0 < g p v v
  invariant : ∀ n p, p ∈ tube → ∀ v w, g (deck n p) (deck n v) (deck n w) = g p v w
  normal : ∀ x ∈ U, ∀ v, g (0,x) N v = v.1

/-- The connection D = ∇ + P. Expand the shared Christoffel formula
in any one fixed linear coordinate basis of the lifted product. -/
def Collar.Γ (H : Collar) (p : A) : A →L[ℝ] EndA :=
  (∑ i, ∑ j, ∑ a,
    Coordinate.christoffel (Coordinate.partialAlong axes) (gram H.g) p a i j •
      (coord i).smulRight ((coord j).smulRight (axes a))) + H.P p

/-- Imaginary quaternion units, skew in the metric. -/
def QuaternionAt (g : Form) (J : Fin 3 → EndA) : Prop :=
  (∀ i v w, g (J i v) w = -g v (J i w)) ∧
  (∀ i v, J i (J i v) = -v) ∧
  (∀ v, J 0 (J 1 v) = J 2 v)

/-- The covariant derivative equation for a field of endomorphisms. -/
def ParallelAt (H : Collar) (Q : A → EndA) (p : A) : Prop :=
  ∀ v, fderiv ℝ Q p v = (Q p).comp (H.Γ p v) - (H.Γ p v).comp (Q p)

/-- Conditions only on the positive side of the cover. There is no assumption
that any member of the triple descends to the ring. -/
def ParallelTriple (H : Collar) (Q : Fin 3 → A → EndA) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (Q i) side) ∧
  (∀ p ∈ side, QuaternionAt (H.g p) (fun i => Q i p)) ∧
  (∀ i p, p ∈ side → ParallelAt H (Q i) p)

/-- Traces obtained by one-sided normal limits. The proof establishes
their existence, smoothness and parallel equations on the face. -/
def traceQ (Q : A → EndA) (x : E) :=
  limUnder (𝓝[>] (0 : ℝ)) (fun s => Q (s,x))

def J (Q : Fin 3 → A → EndA) (x : E) (i : Fin 3) := traceQ (Q i) x

namespace Collar

variable (H : Collar)

def size (x : E) (v : A) := Real.sqrt (H.g (0,x) v v)

def unit (x u : E) : Prop := H.g (0,x) (tanMap u) (tanMap u) = 1

/-- In adapted coordinates N is constant along the face, so this is Dᵤ N. -/
def normalRate (x u : E) : A := H.Γ (0,x) (tanMap u) N

/-- Torsion of D on tangent pairs. This is independent of coordinate choices. -/
def torsion (x u v : E) : A :=
  H.P (0,x) (tanMap u) (tanMap v) - H.P (0,x) (tanMap v) (tanMap u)

/-- The normal derivative is scalar, and lowering the tangential torsion
on tangent triples gives an alternating form. Torsion is already skew
in the first two slots, so only the last two need to be tested. -/
def pureAt (x : E) : Prop :=
  (∃ k : ℝ, ∀ u : E, H.normalRate x u = k • tanMap u) ∧
    ∀ u v : E, H.g (0,x) (H.torsion x u v) (tanMap v) = 0

/-- Tangent vector product, embedded in the ambient space. The orientation
is the one in which (J₀ N, J₁ N, J₂ N) is positive. -/
def product (Q : Fin 3 → A → EndA) (x u v : E) : A :=
  (∑ i, H.g (0,x) (J Q x i N) (tanMap u) • J Q x i (tanMap v)) +
    H.g (0,x) (tanMap u) (tanMap v) • N

def defect (Q : Fin 3 → A → EndA) (c k : ℝ) (x u v : E) : ℝ :=
  H.size x (H.normalRate x u - k • tanMap u) +
  H.size x (H.normalRate x v - k • tanMap v) +
  H.size x (H.torsion x u v - (2 * (c-k)) • H.product Q x u v)

end Collar

/-- A uniform first-order gap, witnessed off the pure locus. The choice of
c is arbitrary. There is no bound on derivatives of the connection. -/
def Claim.chiralRingGap : Prop :=
  ∀ H : Collar, ∀ Q : Fin 3 → A → EndA, ParallelTriple H Q → ∀ c : ℝ,
    ∃ x ∈ U, ¬ H.pureAt x ∧ ∃ u v : E, H.unit x u ∧ H.unit x v ∧
      H.g (0,x) (tanMap u) (tanMap v) = 0 ∧ ∀ k : ℝ, |c| / 48 < H.defect Q c k x u v

end TruthMines.Results.RingChiralObstruction
