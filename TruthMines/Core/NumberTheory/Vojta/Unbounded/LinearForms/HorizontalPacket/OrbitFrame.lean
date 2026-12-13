-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Group the definitions and proofs from
-- HorizontalPacket.NormalForm, HorizontalPacket.OrbitFrame.
module

public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.WeightComparison
public import TruthMines.Core.NumberTheory.ABC.Witt.Defs

/-!
# Normal-form space interface for packets

The coordinates before translation are the variables indexed by `Slot`,
including `centerVar`. For each unitriangular group element require a
translated generic point, unitriangular in Carnot degree.
Additionally require

* access to the central coordinates after undoing a mask;
* paths for horizontal polynomial curves, with change of increment preserving
  through-weight jet equalities.

We anchor each path at a prescribed Witt parameter rather than
appealing separately to independence from a choice of lift.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open TruthMines.Core.LinearAlgebra MvPolynomial TruthMines.Core.NumberTheory.ABC.Witt
open TruthMines.Core.NumberTheory.ABC.Decoder (G central)
variable {d s : ℕ}

/-- Central vector of the generic point. -/
def centerVar (p : ℕ) (B : Shape d s) [NeZero d] :
    W p s (MvPolynomial (Slot B) (ZMod p)) :=
  W.mk fun j => X (Slot.central B j)

/-- Family of polynomial shifts to be realized by unitriangular action. -/
structure Orbit (p : ℕ) (B : Shape d s) [NeZero d] [Fact p.Prime] [NeZero s] where
  /-- Point obtained by translating generic normal coordinates. -/
  point : Reduct d s p → Slot B → MvPolynomial (Slot B) (ZMod p)

  /-- Translation unitriangular wrt Carnot weight. -/
  tri g (n m : Slot B →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      (aeval (point g) (monomial n (1 : ZMod p))).coeff m = if n = m then 1 else 0
  /-- Reading the center after undoing a mask. -/
  center (g : Reduct d s p) : ∃ θ : W p s (MvPolynomial (Slot B) (ZMod p)),
    WDeg (carnot p) d θ ∧ ∀ y : W p s (ZMod p),
      W.map (aeval (point (g * central d y))) θ
        = W.map C y + centerVar p B
  /-- Path anchored at parameter `t`, controlled locally about each parameter `x`. -/
  curve (g : G d (Polynomial (W p s (ZMod p)))) (D : ℕ) (hg : Horizontal B g D)
      (t : W p s (ZMod p)) :
    ∃ path : Slot B → MvPolynomial (Option (Slot B)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (D * carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (W.base t)) X) (path v) =
        point (Unitriangular.map (Polynomial.evalRingHom t) g) v) ∧
      ∀ x : W p s (ZMod p), ∃ change : Slot B → MvPolynomial (Option (Slot B)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (W.base x) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point (Unitriangular.map (Polynomial.evalRingHom x) g) v)

end TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

/-!
# Interface between an orbit and the decoder

A frame picks a section of the common projection for each mask. Its defining
property `liftAmbient` tracks how to write functionals as combinations of
translated coefficient functionals. This is used at both ordinary channels
(where the input comes from the section) and unrestricted channels.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open TruthMines.Core.NumberTheory.ABC MvPolynomial

variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s]

/-- Rows indexed by ambient test monomials, columns by translated coefficient
functionals. -/
def Orbit.pointMat (o : Orbit p B) (q : ℕ) (g : Reduct d s p) :
    Matrix (Ambient p B q) (Ambient p B q) (ZMod p) :=
  .of fun u v => (aeval (o.point g) (monomial u.val (1 : ZMod p))).coeff v.val

/-- Projection selecting the common test coordinates. -/
def testProj (p : ℕ) (B : Shape d s) (q : ℕ) (a : ℝ) :
    Matrix (Aperture p B q a) (Ambient p B q) (ZMod p) :=
  .of fun b v => if b.val = v.val then 1 else 0

omit [NeZero d] [NeZero s] in
theorem testProj_apply {q : ℕ} {a : ℝ} (ha : a ≤ 1)
    (b : Aperture p B q a) (v : Ambient p B q) :
    testProj p B q a b v = if Aperture.embed ha b = v then 1 else 0 := by
  rw [testProj, Matrix.of_apply]
  exact if_congr (Subtype.coe_inj (a := Aperture.embed ha b)) rfl rfl

structure FrameData (o : Orbit p B) (q : ℕ) (a : ℝ) where
  nonempty : Nonempty (Aperture p B q a)
  frame : Reduct d s p → Matrix (Ambient p B q) (Aperture p B q a) (ZMod p)
  left_inv (g : Reduct d s p) : testProj p B q a * frame g = 1
  /-- Any input can be written in translated coefficients. For the section,
  this uses only coefficients in the prescribed aperture. -/
  liftAmbient (g : Reduct d s p)
      (P : Matrix (Ambient p B q) (Aperture p B q a) (ZMod p)) :
    ∃ Q, P = o.pointMat q g * Q ∧
      (P = frame g → ∀ v : Ambient p B q,
        a * q * (p : ℝ)^(s-1) < Finsupp.weight (smallWt p) v.val → ∀ b, Q v b = 0)

def FrameData.packet {o : Orbit p B} {q : ℕ} {a : ℝ}
    (fr : FrameData o q a) : Decoder.Packet (Reduct d s p) p where
  V := Ambient p B q
  B := Aperture p B q a
  inhB := fr.nonempty
  π := testProj p B q a
  F := fr.frame
  left_inv := fr.left_inv

end TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
