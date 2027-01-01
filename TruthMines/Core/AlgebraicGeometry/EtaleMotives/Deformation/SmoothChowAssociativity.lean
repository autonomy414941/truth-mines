/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.DiagonalExteriorFace
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.TripleExteriorSwap
/-! # Associativity of integral Chow intersection
Interchange of the first-second and first-third diagonal cuts on the actual
triple product, applied to three arbitrary classes. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (d : ℕ)
  [SmoothOfRelativeDimension d s] [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
  [_root_.AlgebraicGeometry.IsNoetherian X]
local notation "t" => pullback.fst s s≫s
local notation "w" => pullback.fst (t) s≫(t)
attribute [local instance] squareNoetherian
attribute [local instance] tripleProductNoetherian

/- Keep the evaluation pointwise: no coercion through a composite additive
homomorphism on iterated quotient groups is needed for transitivity. -/
local notation "cutEval[" m "]" =>
  (fun v ↦ diagonalPull s d m (m+d) rfl (cutFirstFace s d (m+d) (m+d+d) rfl v))

private theorem iteratedCut_flip (m : ℤ) (v : ChowGroup (.ofField (w)) (m+d+d)) :
    cutEval[m] v = cutEval[m]
      (properChowPushOver (tripleFlip s) (w) (w) (tripleFlip_overField s) (m+d+d) v) :=
  (diagonalTower_interchange s d m (m+d+d) rfl v).symm.trans
    (congrArg (diagonalPull s d m (m+d) rfl) (cutOtherFace_via_flip s d (m+d) (m+d+d) rfl v))

private theorem iteratedCut_shuffle (p q r i j m : ℤ) (hpq : i+d=p+q) (hpr : j+d=p+r)
    (hA : m+d=i+r) (hB : m+d=j+q)
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField s) q) (z : ChowGroup (.ofField s) r) :
    cutEval[m] (exteriorAtField (t) s (i+d) r (m+d+d) (firstFace_inputDegree d i r (m+d) (m+d+d) hA rfl) (exteriorAtField s s p q (i+d) hpq x y) z) =
    cutEval[m] (exteriorAtField (t) s (j+d) q (m+d+d) (firstFace_inputDegree d j q (m+d) (m+d+d) hB rfl) (exteriorAtField s s p r (j+d) hpr x z) y) :=
  (iteratedCut_flip s d m _).trans (congrArg (cutEval[m])
    (chowExterior_last_swap s p q r (i+d) (j+d) (m+d+d) hpq hpr (firstFace_inputDegree d i r (m+d) (m+d+d) hA rfl) (firstFace_inputDegree d j q (m+d) (m+d+d) hB rfl) x y z))

private theorem oneValue (p q r n : ℤ) (e : n=p+q) (h : n=r+d)
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField s) q) :
    intersectionAt s d p q r n e h x y =
      diagonalPull s d r n h (exteriorAtField s s p q n e x y) := rfl

private theorem cut_value (i r m : ℤ) (hA : m+d=i+r)
    (x : ChowGroup (.ofField (t)) (i+d)) (z : ChowGroup (.ofField s) r) :
    cutEval[m] (exteriorAtField (t) s (i+d) r (m+d+d) (firstFace_inputDegree d i r (m+d) (m+d+d) hA rfl) x z) =
      intersectionAt s d i r m (m+d) hA rfl (diagonalPull s d i (i+d) rfl x) z :=
  (congrArg (diagonalPull s d m (m+d) rfl)
    (cutFirstFace_exterior s d i r (m+d) (m+d+d) hA rfl x z)).trans
    (oneValue s d i r m (m+d) hA rfl _ z).symm

private theorem nested_value (p q r i m : ℤ) (hpq : i+d=p+q) (hA : m+d=i+r)
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField s) q) (z : ChowGroup (.ofField s) r) :
    cutEval[m] (exteriorAtField (t) s (i+d) r (m+d+d) (firstFace_inputDegree d i r (m+d) (m+d+d) hA rfl) (exteriorAtField s s p q (i+d) hpq x y) z) =
      intersectionAt s d i r m (m+d) hA rfl (intersectionAt s d p q i (i+d) hpq rfl x y) z :=
  (cut_value s d i r m hA (exteriorAtField s s p q (i+d) hpq x y) z).trans
    (congrArg (fun v ↦ intersectionAt s d i r m (m+d) hA rfl v z)
      (oneValue s d p q i (i+d) hpq rfl x y).symm)

private def right_factors (p q r i j m : ℤ) (hpq : i+d=p+q) (hpr : j+d=p+r)
    (hA : m+d=i+r) (hB : m+d=j+q)
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField s) q) (z : ChowGroup (.ofField s) r) :=
  (nested_value s d p q r i m hpq hA x y z).symm.trans
    ((iteratedCut_shuffle s d p q r i j m hpq hpr hA hB x y z).trans (nested_value s d p r q j m hpr hB x z y))

/-- Fulton §8.1, Stacks §42.62: geometric intersection is associative on a
smooth separated scheme of constant dimension over an arbitrary field.
The auxiliary integer indices avoid transports of Chow classes. -/
theorem intersection_assoc (p q r i j m : ℤ) (hpq : i+d=p+q) (hqr : j+d=q+r)
    (hA : m+d=i+r) (hB : m+d=p+j)
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField s) q) (z : ChowGroup (.ofField s) r) :
    intersectionAt s d i r m (m+d) hA rfl (intersectionAt s d p q i (i+d) hpq rfl x y) z =
    intersectionAt s d p j m (m+d) hB rfl x (intersectionAt s d q r j (j+d) hqr rfl y z) := by
  have c := right_factors s d q p r i j m (by omega) hqr hA (by omega) y x z
  rw [intersection_comm s d p q i (i+d) hpq (by omega) rfl x y]
  exact c.trans (intersection_comm s d j p m (m+d) (by omega) hB rfl _ _)
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
