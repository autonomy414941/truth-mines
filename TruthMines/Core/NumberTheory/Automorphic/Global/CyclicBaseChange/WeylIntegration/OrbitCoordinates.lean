/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.OrbitDerivative

/-!
# The genuine norm and orbit maps in local coordinates

The two coordinate maps are actual degree powers and actual twisted
conjugation. Their strict derivatives are compared in the same adapted
vector spaces, allowing the degree normalization to cancel.
-/

@[expose] public section
noncomputable section

open Matrix Module Metric Set
open scoped Matrix.Norms.Operator
open TruthMines.Core.NumberTheory.Automorphic.Shintani

open TruthMines.Core.MeasureTheory.NonarchimedeanHaar

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {F E : Type*} [NontriviallyNormedField F] [NontriviallyNormedField E]
variable [NormedAlgebra F E] [CompleteSpace F] [CompleteSpace E] [FiniteDimensional F E] [IsGalois F E] [CharZero F]
variable [IsUltrametricDist F] [ProperSpace F]
variable {n : ℕ}
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "ME" => Matrix (Fin n) (Fin n) E
local notation "φ" => GeneralLinearGroup.map (algebraMap F E)

abbrev TorusCoordsSpace (u : B) := Fin (finrank F (torusAlgebra u)) → F
abbrev ComplementCoordsSpace (σ : Gal(E/F)) (δ : G) := Fin (finrank F (twistedComplement σ δ)) → F

section Power

def torusPowerCoordinate (u : B) (d : ℕ) (x : (TorusCoordsSpace (F:=F) (n:=n) u)) : (TorusCoordsSpace (F:=F) (n:=n) u) :=
  (torusCoords (F:=F) (n:=n) u).symm ((1+torusCoords (F:=F) (n:=n) u x)^d-1)

private theorem strictPowerCoordinate {k A X : Type*} [NontriviallyNormedField k]
    [NormedRing A] [NormedAlgebra k A] [NormedAddCommGroup X] [NormedSpace k X]
    (e : X≃L[k] A) (d : ℕ) :
    HasStrictFDerivAt (fun x => e.symm ((1+e x)^d-1)) ((d:k) • ContinuousLinearMap.id k X) 0 := by
  have h₁ : HasStrictFDerivAt (fun x : X => 1+e x) e.toContinuousLinearMap 0 :=
    e.hasStrictFDerivAt.const_add 1
  have h₂ : HasStrictFDerivAt (fun x : A => x^d)
      ((d:k) • ContinuousLinearMap.id k A) (1+e 0) := by
    simpa only [map_zero,add_zero] using strictDerivative_pow_one (k:=k) (A:=A) d
  have hd := e.symm.hasStrictFDerivAt.comp 0 ((h₂.comp 0 h₁).sub_const 1)
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro x
  change e.symm ((d:k) • e x) = (d:k) • x
  rw [map_smul,e.symm_apply_apply]

omit [CharZero F] [IsUltrametricDist F] [ProperSpace F] in
theorem torusPowerCoordinate_strictDerivative (u : B) (d : ℕ) :
    HasStrictFDerivAt (torusPowerCoordinate u d) ((d:F) • ContinuousLinearMap.id F (TorusCoordsSpace (F:=F) (n:=n) u)) 0 :=
  strictPowerCoordinate (torusCoords (F:=F) (n:=n) u) d

theorem torusPowerCoordinate_unit (u : B) {r : ℝ} (h : SmallUnitBallData (torusCoords (F:=F) (n:=n) u) r)
    (d : ℕ) {x : (TorusCoordsSpace (F:=F) (n:=n) u)} (hx : x∈closedBall 0 r) :
    torusPowerCoordinate u d x = unitCoord (torusCoords (F:=F) (n:=n) u) ((coordUnit (torusCoords (F:=F) (n:=n) u) x)^d) := by
  let : UniformSpace (torusAlgebra u) := PseudoMetricSpace.toUniformSpace
  let : CompleteSpace (torusAlgebra u) := FiniteDimensional.complete F _
  let e := torusCoords (F:=F) (n:=n) u
  change e.symm ((1+e x)^d-1)=e.symm (((coordUnit e x)^d).val-1)
  have he : ((coordUnit e x)^d).val = (coordUnit e x).val^d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [pow_succ,Units.val_mul,ih,pow_succ]
  rw [he,coordUnit_val _ h hx]
  rfl

end Power

section Orbit

/-- The strict orbit chart expressed in the domain and range in the same
adapted coordinate space. -/
def orbitCoordinate (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ=⊤) (δ : G) (u : B)
    (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ=φ u) (p : (TorusCoordsSpace (F:=F) (n:=n) u)×(ComplementCoordsSpace (F:=F) (E:=E) (n:=n) σ δ)) : (TorusCoordsSpace (F:=F) (n:=n) u)×(ComplementCoordsSpace (F:=F) (E:=E) (n:=n) σ δ) :=
  (adaptedTorusCoords σ hσ δ u hu hN).symm (orbitMatrixChart σ δ ((adaptedTorusCoords σ hσ δ u hu hN) p))

def orbitCoordinateEquiv (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ=⊤) (δ : G) (u : B)
    (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ=φ u) : ((TorusCoordsSpace (F:=F) (n:=n) u)×(ComplementCoordsSpace (F:=F) (E:=E) (n:=n) σ δ)) ≃L[F] ((TorusCoordsSpace (F:=F) (n:=n) u)×(ComplementCoordsSpace (F:=F) (E:=E) (n:=n) σ δ)) :=
  (adaptedTorusCoords σ hσ δ u hu hN).trans ((orbitDifferentialEquiv σ hσ δ u hu hN).trans (adaptedTorusCoords σ hσ δ u hu hN).symm)

private theorem strictCoordinateTransport {k X A : Type*} [NontriviallyNormedField k]
    [NormedAddCommGroup X] [NormedSpace k X] [NormedAddCommGroup A] [NormedSpace k A]
    (e : X≃L[k] A) {f : A→A} (D : A≃L[k] A)
    (hf : HasStrictFDerivAt f D.toContinuousLinearMap 0) :
    HasStrictFDerivAt (fun x => e.symm (f (e x))) (e.trans (D.trans e.symm)).toContinuousLinearMap 0 := by
  have hd : HasStrictFDerivAt f D.toContinuousLinearMap (e 0) := by rwa [map_zero]
  exact e.symm.hasStrictFDerivAt.comp 0 (hd.comp 0 e.hasStrictFDerivAt)

omit [CompleteSpace E] [IsUltrametricDist F] [ProperSpace F] in
theorem orbitCoordinate_strictDerivative (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ=⊤) (δ : G) (u : B)
    (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ=φ u) :
    HasStrictFDerivAt (orbitCoordinate σ hσ δ u hu hN)
      (orbitCoordinateEquiv σ hσ δ u hu hN).toContinuousLinearMap 0 := by
  unfold orbitCoordinate orbitCoordinateEquiv
  apply strictCoordinateTransport
  exact orbitMatrixChart_strictDerivative σ δ

omit [CompleteSpace E] [IsUltrametricDist F] [ProperSpace F] in
theorem orbitCoordinate_det (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ=⊤) (δ : G) (u : B)
    (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ=φ u) :
    LinearMap.det (orbitCoordinateEquiv σ hσ δ u hu hN).toLinearEquiv.toLinearMap =
      twistedWeylDiscriminant σ δ := by
  rw [← orbitDifferential_det]
  exact LinearMap.det_conj (orbitDifferential σ δ) (adaptedTorusCoords σ hσ δ u hu hN).symm.toLinearEquiv

omit [CompleteSpace E] [CharZero F] [IsUltrametricDist F] [ProperSpace F] in
theorem fixedProjection_adapted (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ=⊤) (δ : G) (u : B)
    (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ=φ u) (p : (TorusCoordsSpace (F:=F) (n:=n) u)×(ComplementCoordsSpace (F:=F) (E:=E) (n:=n) σ δ)) :
    fixedProjection σ δ ((adaptedTorusCoords σ hσ δ u hu hN) p) = matrixScalarExtension (E:=E) (torusCoords (F:=F) (n:=n) u p.1).val := by
  rw [adaptedTorusCoords_apply,map_add]
  have h₁ : matrixScalarExtension (E:=E) (torusCoords (F:=F) (n:=n) u p.1).val∈twistedLieTorus σ δ :=
    scalarExtension_mem_twistedLieTorus σ δ u hu hN _
      ((mem_lieTorus_iff _ _).mpr ((mem_torusAlgebra_iff _ _).mp (torusCoords (F:=F) (n:=n) u p.1).prop))
  have h₂ : (complementCoords σ δ p.2).val∈twistedComplement σ δ := (complementCoords σ δ p.2).prop
  rw [show fixedProjection σ δ (matrixScalarExtension (E:=E) (torusCoords (F:=F) (n:=n) u p.1).val) =
    matrixScalarExtension (E:=E) (torusCoords (F:=F) (n:=n) u p.1).val from Submodule.projection_apply_of_mem_left _ h₁]
  rw [show fixedProjection σ δ (complementCoords σ δ p.2).val = 0 from
    Submodule.projection_apply_of_mem_right _ h₂,add_zero]

omit [CompleteSpace E] [CharZero F] [IsUltrametricDist F] [ProperSpace F] in
theorem transverseProjection_adapted (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ=⊤) (δ : G) (u : B)
    (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ=φ u) (p : (TorusCoordsSpace (F:=F) (n:=n) u)×(ComplementCoordsSpace (F:=F) (E:=E) (n:=n) σ δ)) :
    transverseProjection σ δ ((adaptedTorusCoords σ hσ δ u hu hN) p) = (complementCoords σ δ p.2).val := by
  rw [transverseProjection,LinearMap.sub_apply,LinearMap.id_apply,fixedProjection_adapted σ hσ δ u hu hN,
    adaptedTorusCoords_apply,add_sub_cancel_left]

/-- On a sufficiently small product ball, the analytic chart is the
actual twisted conjugation of the exact norm lift, followed by right
translation and the small-unit coordinate map. -/
theorem orbitCoordinate_unit (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ=⊤) (δ : G) (u : B)
    (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ=φ u) {r : ℝ} (h : SmallUnitBallData (adaptedTorusCoords σ hσ δ u hu hN) r)
    (ht : SmallUnitBallData (torusCoords (F:=F) (n:=n) u) r) {p : (TorusCoordsSpace (F:=F) (n:=n) u)×(ComplementCoordsSpace (F:=F) (E:=E) (n:=n) σ δ)} (hp : p∈closedBall 0 r) :
    orbitCoordinate σ hσ δ u hu hN p =
      unitCoord (adaptedTorusCoords σ hσ δ u hu hN) (twistedOrbitValue σ (δ * φ
        (torusAlgebraUnitsEquiv u (coordUnit (torusCoords (F:=F) (n:=n) u) p.1)).val)
          (coordUnit (adaptedTorusCoords σ hσ δ u hu hN) (0,-p.2))⁻¹ * δ⁻¹) := by
  let : UniformSpace ME := PseudoMetricSpace.toUniformSpace
  let : CompleteSpace ME := FiniteDimensional.complete F ME
  let : UniformSpace (torusAlgebra u) := PseudoMetricSpace.toUniformSpace
  let : CompleteSpace (torusAlgebra u) := FiniteDimensional.complete F _
  have hp' : p.1∈closedBall (0:(TorusCoordsSpace (F:=F) (n:=n) u)) r ∧ p.2∈closedBall (0:(ComplementCoordsSpace (F:=F) (E:=E) (n:=n) σ δ)) r := by
    rwa [show (0:(TorusCoordsSpace (F:=F) (n:=n) u)×(ComplementCoordsSpace (F:=F) (E:=E) (n:=n) σ δ))=(0,0) from rfl,← closedBall_prod_same] at hp
  have hp₂ : ((0:(TorusCoordsSpace (F:=F) (n:=n) u)),-p.2)∈closedBall (0:(TorusCoordsSpace (F:=F) (n:=n) u)×(ComplementCoordsSpace (F:=F) (E:=E) (n:=n) σ δ)) r := by
    rw [show (0:(TorusCoordsSpace (F:=F) (n:=n) u)×(ComplementCoordsSpace (F:=F) (E:=E) (n:=n) σ δ))=(0,0) from rfl,← closedBall_prod_same]
    exact ⟨mem_closedBall_self h.pos.le,by simpa [mem_closedBall,dist_zero_right,norm_neg] using hp'.2⟩
  let a := coordUnit (torusCoords (F:=F) (n:=n) u) p.1
  let b := (torusAlgebraUnitsEquiv u a).val
  let g := coordUnit (adaptedTorusCoords σ hσ δ u hu hN) (0,-p.2)
  let P := matrixScalarExtension (E:=E) (torusCoords (F:=F) (n:=n) u p.1).val
  let Q := (complementCoords σ δ p.2).val
  have hP : fixedProjection σ δ ((adaptedTorusCoords σ hσ δ u hu hN) p)=P := fixedProjection_adapted σ hσ δ u hu hN p
  have hQ : transverseProjection σ δ ((adaptedTorusCoords σ hσ δ u hu hN) p)=Q := transverseProjection_adapted σ hσ δ u hu hN p
  have hb : (φ b).val=1+P := by
    change (a.val.val).map (algebraMap F E)=_
    rw [show a.val=1+torusCoords (F:=F) (n:=n) u p.1 from coordUnit_val _ ht hp'.1]
    change (1+(torusCoords (F:=F) (n:=n) u p.1).val).map (algebraMap F E)=_
    rw [Matrix.map_add,Matrix.map_one] <;> simp [P,matrixScalarExtension]
  have hg : g.val=1-Q := by
    rw [show g.val=1+(adaptedTorusCoords σ hσ δ u hu hN) (0,-p.2) from coordUnit_val _ h hp₂,adaptedTorusCoords_apply]
    simp [Q,matrixScalarExtension,sub_eq_add_neg]
  have hfix : twistedAdjoint σ δ P=P :=
    twistedAdjoint_fixes_lieTorus σ δ P
      (scalarExtension_mem_twistedLieTorus σ δ u hu hN _
        ((mem_lieTorus_iff _ _).mpr ((mem_torusAlgebra_iff _ _).mp (torusCoords (F:=F) (n:=n) u p.1).prop)))
  have hPmap : P.map σ.toRingHom=P := by
    ext i j
    exact σ.commutes ((torusCoords (F:=F) (n:=n) u p.1).val i j)
  have hcomm : δ.val*(1+P)*δ⁻¹.val=1+P := by
    rw [Matrix.mul_add,Matrix.add_mul,mul_one,Units.mul_inv,
      ← show twistedAdjoint σ δ P = δ.val*P*δ⁻¹.val by rw [twistedAdjoint_apply,hPmap],hfix]
  have hT : δ.val * g.val.map σ.toRingHom * δ⁻¹.val =
      1-twistedAdjoint σ δ Q := by
    rw [hg,Matrix.map_sub,Matrix.map_one,Matrix.mul_sub,Matrix.sub_mul,mul_one,
      Units.mul_inv,twistedAdjoint_apply] <;> simp
  change (adaptedTorusCoords σ hσ δ u hu hN).symm (orbitMatrixChart σ δ ((adaptedTorusCoords σ hσ δ u hu hN) p)) =
    (adaptedTorusCoords σ hσ δ u hu hN).symm ((g⁻¹ * (δ * φ b) * glCoefficients n σ g * δ⁻¹).val-1)
  rw [orbitMatrixChart,hP,hQ,← hg,Ring.inverse_unit g]
  congr 1
  change g⁻¹.val*(1+P)*(1-twistedAdjoint σ δ Q)-1 =
    g⁻¹.val*(δ.val*(φ b).val)*(g.val.map σ.toRingHom)*δ⁻¹.val-1
  rw [← hT,← hcomm,← hb]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc δ⁻¹.val δ.val,Units.inv_mul,one_mul]

end Orbit
end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
