/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.FultonCorrespondenceAdjointness
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.NumericalChowRing
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.FultonCorrespondenceNormalization

/-! # Action of rational correspondences on numerical Chow groups

Degree adjointness implies that every rational correspondence
preserves numerical equivalence, and gives the induced rational-linear
action and transpose adjointness on numerical Chow groups. This is
the numerical-equivalence compatibility of Fulton, Remark 16.1(iii)
and Example 19.3.9, for the genuine Chow action. The correspondence
argument here remains a rational Chow class; this does not construct
a category of numerical motives or a Weil cohomology realization. -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open NormalDeformation NormalDeformation.ChangeAmbient ChowPush
@[expose] public noncomputable section
universe u

section NumericalCorrespondenceAction

variable {k : Type u} [Field k]

theorem rationalIntersectionDegree_transport_right {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [_root_.AlgebraicGeometry.IsNoetherian X]
    (p q₁ q₂ : ℤ) (hq : q₁ = q₂) (h₁ : p + q₁ = d) (h₂ : p + q₂ = d)
    (a : RationalChowGroup (.ofField s) p) (b : RationalChowGroup (.ofField s) q₁) :
    rationalIntersectionDegree s d p q₂ h₂ a (rationalChowIndexTransport s q₁ q₂ hq b) =
      rationalIntersectionDegree s d p q₁ h₁ a b := by
  unfold rationalChowIndexTransport
  subst hq
  rfl

theorem rationalSquareCodimAction_eq {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [_root_.AlgebraicGeometry.IsNoetherian X]
    (c i j : ℤ) (hj : j = i + c - (d : ℤ))
    (Γ : RationalSquareCodimGroup s d c) (w : RationalCodimGroup s d i) :
    rationalSquareCodimAction s d c i j hj Γ w =
      rationalChowIndexTransport s
        ((((2 * d : ℕ) : ℤ) - c) + ((d : ℤ) - i) - (d : ℤ)) ((d : ℤ) - j) (by omega)
        (rationalCorrespondenceAction s s d (((2 * d : ℕ) : ℤ) - c) ((d : ℤ) - i) Γ w) := by
  unfold rationalSquareCodimAction
  rfl

theorem rationalSquareTranspose_eq {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (d : ℕ) (c : ℤ) (Γ : RationalSquareCodimGroup s d c) :
    rationalSquareTranspose s d c Γ =
      rationalCorrespondenceTranspose s s (((2 * d : ℕ) : ℤ) - c) Γ := by
  unfold rationalSquareTranspose
  rfl

/-- Every rational correspondence `Γ ∈ CH_p(X ×_k Y)_ℚ` preserves numerical equivalence
and therefore descends to a linear operator on `NumericalChowGroup`s. -/
theorem ker_numerical_le_rationalCorrespondenceAction {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX dY : ℕ) [SmoothOfRelativeDimension dX sX] [SmoothOfRelativeDimension dY sY]
    (p q : ℤ) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    ∀ Γ : RationalChowGroup (.ofField (prodStructureMorphism sX sY)) p,
      LinearMap.ker (rationalIntersectionDegree sX dX q ((dX : ℤ) - q) (by omega)) ≤
        LinearMap.ker ((Submodule.mkQ
          (LinearMap.ker (rationalIntersectionDegree sY dY (p + q - (dX : ℤ))
            ((dY : ℤ) - (p + q - (dX : ℤ))) (by omega)))).comp
          (rationalCorrespondenceAction sX sY dX p q Γ)) := by
  let := noetherianOverField sX
  let := noetherianOverField sY
  let := noetherianOverField (prodStructureMorphism sX sY)
  let := noetherianOverField (prodStructureMorphism sY sX)
  intro Γ w hw
  rw [LinearMap.mem_ker] at hw ⊢
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  apply LinearMap.ext
  intro u
  rw [LinearMap.zero_apply,
      rationalCorrespondenceAction_adjoint sX sY dX dY p q
        ((dY : ℤ) - (p + q - (dX : ℤ))) (by omega) (by omega) Γ w u]
  let u' := rationalChowIndexTransport sX
    (p + ((dY : ℤ) - (p + q - (dX : ℤ))) - (dY : ℤ)) ((dX : ℤ) - q) (by omega)
    (rationalCorrespondenceAction sY sX dY p ((dY : ℤ) - (p + q - (dX : ℤ)))
      (rationalCorrespondenceTranspose sX sY p Γ) u)
  have htr := rationalIntersectionDegree_transport_right sX dX q
    (p + ((dY : ℤ) - (p + q - (dX : ℤ))) - (dY : ℤ)) ((dX : ℤ) - q) (by omega)
    (by omega) (by omega) w
    (rationalCorrespondenceAction sY sX dY p ((dY : ℤ) - (p + q - (dX : ℤ)))
      (rationalCorrespondenceTranspose sX sY p Γ) u)
  rw [← htr]
  exact DFunLike.congr_fun hw u'

/-- **Rational correspondence action on numerical Chow groups**:
Canonical descent of Fulton's `rationalCorrespondenceAction` to numerical
equivalence groups `NumericalChowGroup sX dX q →ₗ[ℚ] NumericalChowGroup sY dY (p + q - dX)`. -/
def numericalCorrespondenceAction {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX dY : ℕ) [SmoothOfRelativeDimension dX sX] [SmoothOfRelativeDimension dY sY]
    (p q : ℤ) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    RationalChowGroup (.ofField (prodStructureMorphism sX sY)) p →ₗ[ℚ]
      NumericalChowGroup sX dX q →ₗ[ℚ]
      NumericalChowGroup sY dY (p + q - (dX : ℤ)) :=
  letI := noetherianOverField sX
  letI := noetherianOverField sY
  letI := noetherianOverField (prodStructureMorphism sX sY)
  { toFun := fun Γ ↦ Submodule.liftQ _
      ((Submodule.mkQ _).comp (rationalCorrespondenceAction sX sY dX p q Γ))
      (ker_numerical_le_rationalCorrespondenceAction sX sY dX dY p q Γ)
    map_add' := fun Γ₁ Γ₂ ↦ by
      apply LinearMap.ext
      intro wbar
      induction wbar using Submodule.Quotient.induction_on with
      | _ w =>
        simp only [LinearMap.add_apply, Submodule.liftQ_apply, LinearMap.comp_apply, map_add]
    map_smul' := fun c Γ ↦ by
      apply LinearMap.ext
      intro wbar
      induction wbar using Submodule.Quotient.induction_on with
      | _ w =>
        simp only [LinearMap.smul_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
          map_smul, RingHom.id_apply] }

/-- The descended operation evaluates on a representative as the genuine rational action. -/
theorem numericalCorrespondenceAction_mk {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX dY : ℕ) [SmoothOfRelativeDimension dX sX] [SmoothOfRelativeDimension dY sY]
    (p q : ℤ) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    ∀ (Γ : RationalChowGroup (.ofField (prodStructureMorphism sX sY)) p)
      (w : RationalChowGroup (.ofField sX) q),
      numericalCorrespondenceAction sX sY dX dY p q Γ (Submodule.Quotient.mk w) =
        Submodule.Quotient.mk (rationalCorrespondenceAction sX sY dX p q Γ w) := by
  let := noetherianOverField sX
  let := noetherianOverField sY
  let := noetherianOverField (prodStructureMorphism sX sY)
  intro Γ w
  rfl

/-- General numerical transpose adjointness for arbitrary smooth proper schemes X and Y. -/
theorem numericalCorrespondenceAction_adjoint {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX dY : ℕ) [SmoothOfRelativeDimension dX sX] [SmoothOfRelativeDimension dY sY]
    (p q r : ℤ)
    (hY : (p + q - (dX : ℤ)) + r = (dY : ℤ))
    (hX : q + (p + r - (dY : ℤ)) = (dX : ℤ)) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (prodStructureMorphism sY sX)
    ∀ (Γ : RationalChowGroup (.ofField (prodStructureMorphism sX sY)) p)
      (w : NumericalChowGroup sX dX q) (u : NumericalChowGroup sY dY r),
      numericalPairing sY dY (p+q-(dX:ℤ)) r hY
        (numericalCorrespondenceAction sX sY dX dY p q Γ w) u =
      numericalPairing sX dX q (p+r-(dY:ℤ)) hX w
        (numericalCorrespondenceAction sY sX dY dX p r
          (rationalCorrespondenceTranspose sX sY p Γ) u) := by
  let := noetherianOverField sX
  let := noetherianOverField sY
  let := noetherianOverField (prodStructureMorphism sX sY)
  let := noetherianOverField (prodStructureMorphism sY sX)
  intro Γ w u
  induction w using Submodule.Quotient.induction_on with
  | _ w =>
    induction u using Submodule.Quotient.induction_on with
    | _ u =>
      rw [numericalCorrespondenceAction_mk, numericalCorrespondenceAction_mk,
        numericalPairing_mk, numericalPairing_mk]
      exact rationalCorrespondenceAction_adjoint sX sY dX dY p q r hY hX Γ w u

/-- Canonical index transport for the same numerical Chow group. -/
def numericalChowIndexTransport {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [_root_.AlgebraicGeometry.IsNoetherian X] (p q : ℤ) (h : p=q) :
    NumericalChowGroup s d p →ₗ[ℚ] NumericalChowGroup s d q := by
  subst h
  exact LinearMap.id

theorem numericalChowIndexTransport_mk {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [_root_.AlgebraicGeometry.IsNoetherian X] (p q : ℤ) (h : p=q)
    (x : RationalChowGroup (.ofField s) p) :
    numericalChowIndexTransport s d p q h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (rationalChowIndexTransport s p q h x) := by
  subst h
  unfold numericalChowIndexTransport rationalChowIndexTransport
  rfl

private theorem numericalPairing_transport_left {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [_root_.AlgebraicGeometry.IsNoetherian X] (p₁ p₂ q : ℤ) (hp : p₁=p₂)
    (h₁ : p₁+q=d) (h₂ : p₂+q=d) (a : NumericalChowGroup s d p₁)
    (b : NumericalChowGroup s d q) :
    numericalPairing s d p₂ q h₂ (numericalChowIndexTransport s d p₁ p₂ hp a) b =
      numericalPairing s d p₁ q h₁ a b := by
  subst p₂
  unfold numericalChowIndexTransport
  rfl

private theorem numericalPairing_transport_right {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [_root_.AlgebraicGeometry.IsNoetherian X] (p q₁ q₂ : ℤ) (hq : q₁=q₂)
    (h₁ : p+q₁=d) (h₂ : p+q₂=d) (a : NumericalChowGroup s d p)
    (b : NumericalChowGroup s d q₁) :
    numericalPairing s d p q₂ h₂ a (numericalChowIndexTransport s d q₁ q₂ hq b) =
      numericalPairing s d p q₁ h₁ a b := by
  subst q₂
  unfold numericalChowIndexTransport
  rfl

/-- The square action is just the general numerical action with its codimension reindexing. -/
def numericalSquareCodimAction {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [_root_.AlgebraicGeometry.IsNoetherian X]
    (c i j : ℤ) (hj : j = i + c - (d : ℤ)) :
    RationalSquareCodimGroup s d c →ₗ[ℚ]
      NumericalCodimGroup s d i →ₗ[ℚ]
      NumericalCodimGroup s d j :=
  letI := noetherianOverField (prodStructureMorphism s s)
  (numericalCorrespondenceAction s s d d (((2 * d : ℕ) : ℤ) - c) ((d : ℤ) - i)).compr₂
    (numericalChowIndexTransport s d
      ((((2 * d : ℕ) : ℤ) - c) + ((d : ℤ) - i) - (d : ℤ))
      ((d : ℤ) - j) (by omega))

theorem numericalSquareCodimAction_mk {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [_root_.AlgebraicGeometry.IsNoetherian X]
    (c i j : ℤ) (hj : j = i + c - (d : ℤ))
    (Γ : RationalSquareCodimGroup s d c)
    (w : RationalCodimGroup s d i) :
    numericalSquareCodimAction s d c i j hj Γ (mkNumericalCodim s d i w) =
      mkNumericalCodim s d j (rationalSquareCodimAction s d c i j hj Γ w) := by
  let := noetherianOverField (prodStructureMorphism s s)
  unfold numericalSquareCodimAction
  change numericalChowIndexTransport s d _ _ (by omega)
    (numericalCorrespondenceAction s s d d (((2 * d : ℕ) : ℤ) - c) ((d : ℤ) - i)
       Γ (Submodule.Quotient.mk w)) = Submodule.Quotient.mk (rationalSquareCodimAction s d c i j hj Γ w)
  have H := numericalCorrespondenceAction_mk s s d d (((2*d:ℕ):ℤ)-c) ((d:ℤ)-i) Γ w
  refine (congrArg (numericalChowIndexTransport s d _ _ (by omega)) H).trans ?_
  refine (numericalChowIndexTransport_mk s d _ _ (by omega) _).trans ?_
  exact congrArg Submodule.Quotient.mk (rationalSquareCodimAction_eq s d c i j hj Γ w).symm

theorem numericalSquareCodimAction_adjoint {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [_root_.AlgebraicGeometry.IsNoetherian X]
    (c i j j' i' : ℤ)
    (hj : j = i + c - (d : ℤ))
    (hjj' : j + j' = (d : ℤ))
    (hi' : i' = j' + c - (d : ℤ))
    (hii' : i + i' = (d : ℤ))
    (Γ : RationalSquareCodimGroup s d c)
    (wbar : NumericalCodimGroup s d i)
    (ubar : NumericalCodimGroup s d j') :
    numericalCodimPairing s d j j' hjj'
      (numericalSquareCodimAction s d c i j hj Γ wbar) ubar =
    numericalCodimPairing s d i i' hii'
      wbar (numericalSquareCodimAction s d c j' i' hi' (rationalSquareTranspose s d c Γ) ubar) := by
  let := noetherianOverField (prodStructureMorphism s s)
  let p : ℤ := ((2*d:ℕ):ℤ)-c
  let q : ℤ := (d:ℤ)-i
  let r : ℤ := (d:ℤ)-j'
  change numericalPairing s d ((d:ℤ)-j) r (by omega)
    (numericalChowIndexTransport s d (p+q-d) ((d:ℤ)-j) (by dsimp [p,q]; omega)
      (numericalCorrespondenceAction s s d d p q Γ wbar)) ubar =
    numericalPairing s d q ((d:ℤ)-i') (by omega) wbar
      (numericalChowIndexTransport s d (p+r-d) ((d:ℤ)-i') (by dsimp [p,r]; omega)
        (numericalCorrespondenceAction s s d d p r (rationalSquareTranspose s d c Γ) ubar))
  have hY : (p+q-d)+r=d := by dsimp [p,q,r]; omega
  have hX : q+(p+r-d)=d := by dsimp [p,q,r]; omega
  refine (numericalPairing_transport_left s d (p+q-d) ((d:ℤ)-j) r
    (by dsimp [p,q]; omega) hY (by omega) _ ubar).trans ?_
  have hT : rationalSquareTranspose s d c Γ = rationalCorrespondenceTranspose s s p Γ :=
    rationalSquareTranspose_eq s d c Γ
  refine (numericalCorrespondenceAction_adjoint s s d d p q r hY hX Γ wbar ubar).trans ?_
  rw [hT]
  exact (numericalPairing_transport_right s d q (p+r-d) ((d:ℤ)-i')
    (by dsimp [p,r]; omega) hX (by omega) wbar _).symm

/-- Degree adjointness in the genuine codimension-graded numerical algebra. -/
theorem numericalSquareCodimAction_ringDegree_adjoint {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [_root_.AlgebraicGeometry.IsNoetherian X]
    (c i j j' i' : ℤ) (hj : j = i + c - (d : ℤ)) (hjj' : j + j' = (d : ℤ))
    (hi' : i' = j' + c - (d : ℤ)) (hii' : i + i' = (d : ℤ))
    (Γ : RationalSquareCodimGroup s d c)
    (w : NumericalCodimGroup s d i) (u : NumericalCodimGroup s d j') :
    numericalRingDeg s d
      (DirectSum.of (NumericalCodimGroup s d) j (numericalSquareCodimAction s d c i j hj Γ w) *
        DirectSum.of (NumericalCodimGroup s d) j' u) =
    numericalRingDeg s d
      (DirectSum.of (NumericalCodimGroup s d) i w *
        DirectSum.of (NumericalCodimGroup s d) i'
          (numericalSquareCodimAction s d c j' i' hi' (rationalSquareTranspose s d c Γ) u)) := by
  rw [numericalRingDeg_of_mul s d j j' hjj', numericalRingDeg_of_mul s d i i' hii']
  exact numericalSquareCodimAction_adjoint s d c i j j' i' hj hjj' hi' hii' Γ w u

/-- Diagonal normalization survives passage to numerical classes in every degree. -/
theorem numericalDiagonalAction {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    (q : ℤ) :
    letI := noetherianOverField s
    letI := noetherianOverField (prodStructureMorphism s s)
    ∀ z : NumericalChowGroup s d q,
    numericalChowIndexTransport s d ((d:ℤ)+q-d) q (by omega)
      (numericalCorrespondenceAction s s d d d q
        ((1 : ℚ) ⊗ₜ[ℤ] chowGraphClass s s (𝟙 X) (Category.id_comp s) d) z) = z := by
  let := noetherianOverField s
  let := noetherianOverField (prodStructureMorphism s s)
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ w =>
    rw [numericalCorrespondenceAction_mk, numericalChowIndexTransport_mk]
    exact congrArg Submodule.Quotient.mk (DFunLike.congr_fun (rationalDiagonalAction s d q) w)

/-- The full graded rational Chow space action of a homogeneous correspondence. -/
def rationalChowRingAction {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [_root_.AlgebraicGeometry.IsNoetherian X] (c : ℤ) (Γ : RationalSquareCodimGroup s d c) :
    rationalChowRing s d →ₗ[ℚ] rationalChowRing s d :=
  DirectSum.toModule ℚ ℤ (rationalChowRing s d) fun i =>
    (DirectSum.lof ℚ ℤ (RationalCodimGroup s d) (i+c-d)).comp
      (rationalSquareCodimAction s d c i (i+c-d) rfl Γ)

/-- The corresponding full graded-space action on the numerical Chow algebra.
No multiplicativity of a general correspondence is asserted. -/
def numericalChowRingAction {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [_root_.AlgebraicGeometry.IsNoetherian X] (c : ℤ) (Γ : RationalSquareCodimGroup s d c) :
    NumericalChowRing s d →ₗ[ℚ] NumericalChowRing s d :=
  DirectSum.toModule ℚ ℤ (NumericalChowRing s d) fun i =>
    (DirectSum.lof ℚ ℤ (NumericalCodimGroup s d) (i+c-d)).comp
      (numericalSquareCodimAction s d c i (i+c-d) rfl Γ)

@[simp] theorem rationalChowRingAction_of {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [_root_.AlgebraicGeometry.IsNoetherian X] (c i : ℤ) (Γ : RationalSquareCodimGroup s d c)
    (z : RationalCodimGroup s d i) :
    rationalChowRingAction s d c Γ (DirectSum.of (RationalCodimGroup s d) i z) =
      DirectSum.of (RationalCodimGroup s d) (i+c-d)
        (rationalSquareCodimAction s d c i (i+c-d) rfl Γ z) :=
  DirectSum.toModule_lof _ _ _

@[simp] theorem numericalChowRingAction_of {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [_root_.AlgebraicGeometry.IsNoetherian X] (c i : ℤ) (Γ : RationalSquareCodimGroup s d c)
    (z : NumericalCodimGroup s d i) :
    numericalChowRingAction s d c Γ (DirectSum.of (NumericalCodimGroup s d) i z) =
      DirectSum.of (NumericalCodimGroup s d) (i+c-d)
        (numericalSquareCodimAction s d c i (i+c-d) rfl Γ z) :=
  DirectSum.toModule_lof _ _ _

/-- The canonical graded algebra projection intertwines the genuine rational
and descended numerical correspondence actions on the entire direct sums. -/
theorem rationalToNumerical_intertwines {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [_root_.AlgebraicGeometry.IsNoetherian X] (c : ℤ) (Γ : RationalSquareCodimGroup s d c) :
    (rationalToNumerical s d).toLinearMap.comp (rationalChowRingAction s d c Γ) =
      (numericalChowRingAction s d c Γ).comp (rationalToNumerical s d).toLinearMap := by
  apply LinearMap.ext
  intro z
  change rationalToNumerical s d (rationalChowRingAction s d c Γ z) =
    numericalChowRingAction s d c Γ (rationalToNumerical s d z)
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of i z =>
    rw [rationalChowRingAction_of, rationalToNumerical_of, rationalToNumerical_of,
      numericalChowRingAction_of, numericalSquareCodimAction_mk]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

end NumericalCorrespondenceAction

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
