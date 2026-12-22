import CasselsWeierstrassGenericPointScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassFunctionFieldMapScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassGenericPointScratch

variable {K F T U : Type} [Field K] [Field F] [Field T] [Field U]
variable [Algebra K F] [Algebra K T] [Algebra K U]
variable (W : WeierstrassCurve.Affine K)
local notation "C₁" => Affine.CoordinateRing (W.baseChange F)
local notation "C₂" => Affine.CoordinateRing (W.baseChange T)
local notation "L₁" => Affine.FunctionField (W.baseChange F)
local notation "L₂" => Affine.FunctionField (W.baseChange T)

/-- Apply a scalar extension map to the coefficients of a rational
function on the same actual Weierstrass curve. -/
def coordinateMap (f : F →ₐ[K] T) : C₁ →+* C₂ :=
  AdjoinRoot.lift (f := Affine.polynomial (W.baseChange F))
    ((AdjoinRoot.of _).comp (Polynomial.mapRingHom f.toRingHom))
    (AdjoinRoot.root (Affine.polynomial (W.baseChange T))) (by
      have hp : (Affine.polynomial (W.baseChange F)).map (Polynomial.mapRingHom f.toRingHom) =
          Affine.polynomial (W.baseChange T) := (W.baseChange_polynomial f).symm
      rw [← Polynomial.eval₂_map,hp,AdjoinRoot.eval₂_root])

@[simp]
theorem coordinateMap_poly (f : F →ₐ[K] T) (p : F[X]) :
    coordinateMap W f (algebraMap F[X] C₁ p) =
      algebraMap T[X] C₂ (p.map f.toRingHom) := by
  unfold coordinateMap
  rw [show (algebraMap F[X] C₁) = AdjoinRoot.of _ from rfl,AdjoinRoot.lift_of]
  rfl

@[simp]
theorem coordinateMap_Y (f : F →ₐ[K] T) :
    coordinateMap W f (AdjoinRoot.root (Affine.polynomial (W.baseChange F))) =
      AdjoinRoot.root (Affine.polynomial (W.baseChange T)) := by
  unfold coordinateMap
  rw [AdjoinRoot.lift_root]

private theorem coordinateMap_smul (f : F →ₐ[K] T) (p : F[X]) (z : C₁) :
    coordinateMap W f (p • z) = p.map f.toRingHom • coordinateMap W f z := by
  rw [Algebra.smul_def,map_mul,coordinateMap_poly,Algebra.smul_def]

theorem coordinateMap_injective (f : F →ₐ[K] T) : Function.Injective (coordinateMap W f) := by
  apply (injective_iff_map_eq_zero (coordinateMap W f)).2
  intro z hz
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  simp only [map_add,coordinateMap_smul,map_one] at hz
  change p.map f.toRingHom • (1 : C₂) +
    q.map f.toRingHom • coordinateMap W f (AdjoinRoot.root _) = 0 at hz
  rw [coordinateMap_Y] at hz
  obtain ⟨hp,hq⟩ := CoordinateRing.smul_basis_eq_zero hz
  rw [(Polynomial.map_eq_zero_iff f.injective).1 hp,
    (Polynomial.map_eq_zero_iff f.injective).1 hq,zero_smul,zero_smul,zero_add]

private def liftFieldMap {A B P Q : Type} [CommRing A] [CommRing B] [Field P] [Field Q]
    [Algebra A P] [IsFractionRing A P] [Algebra B Q] [IsFractionRing B Q]
    (f : A →+* B) (hf : Function.Injective f) : P →+* Q :=
  let g : A →+* Q := (algebraMap B Q).comp f
  have hg : Function.Injective g := (IsFractionRing.injective B Q).comp hf
  IsFractionRing.lift (K := P) hg

private theorem liftFieldMap_algebraMap {A B P Q : Type} [CommRing A] [CommRing B]
    [Field P] [Field Q] [Algebra A P] [IsFractionRing A P] [Algebra B Q] [IsFractionRing B Q]
    (f : A →+* B) (hf : Function.Injective f) (z : A) :
    liftFieldMap f hf (algebraMap A P z) = algebraMap B Q (f z) := by
  have h : Function.Injective ((algebraMap B Q).comp f) :=
    (IsFractionRing.injective B Q).comp hf
  exact IsFractionRing.lift_algebraMap (K := P) (g := (algebraMap B Q).comp f) h z

/-- Native function fields base-change functorially, not just the
coordinate rings. In particular a Galois automorphism acts on the
function field itself. -/
def functionFieldMap (f : F →ₐ[K] T) : L₁ →+* L₂ :=
  liftFieldMap (A := C₁) (B := C₂) (P := L₁) (Q := L₂)
    (coordinateMap W f) (coordinateMap_injective W f)

private theorem functionFieldMap_coord (f : F →ₐ[K] T) (z : C₁) :
    functionFieldMap W f (algebraMap C₁ L₁ z) =
      algebraMap C₂ L₂ (coordinateMap W f z) :=
  liftFieldMap_algebraMap (coordinateMap W f) (coordinateMap_injective W f) z

@[simp]
theorem functionFieldMap_X (f : F →ₐ[K] T) :
    functionFieldMap W f (genericX (W.baseChange F)) = genericX (W.baseChange T) := by
  simp only [genericX,functionFieldMap_coord,coordinateMap_poly,Polynomial.map_X]

@[simp]
theorem functionFieldMap_Y (f : F →ₐ[K] T) :
    functionFieldMap W f (genericY (W.baseChange F)) = genericY (W.baseChange T) := by
  simp only [genericY,functionFieldMap_coord,coordinateMap_Y]

@[simp]
theorem functionFieldMap_coefficient (f : F →ₐ[K] T) (a : F) :
    functionFieldMap W f (algebraMap F L₁ a) = algebraMap T L₂ (f a) := by
  rw [IsScalarTower.algebraMap_apply F C₁ L₁,IsScalarTower.algebraMap_apply T C₂ L₂,
    functionFieldMap_coord,IsScalarTower.algebraMap_apply F F[X] C₁,
    IsScalarTower.algebraMap_apply T T[X] C₂]
  congr 1
  change coordinateMap W f (algebraMap F[X] C₁ (C a)) = algebraMap T[X] C₂ (C (f a))
  rw [coordinateMap_poly,Polynomial.map_C]
  rfl

private theorem fieldMap_ext {r s : L₁ →+* U}
    (hc : ∀ a : F, r (algebraMap F L₁ a) = s (algebraMap F L₁ a))
    (hx : r (genericX (W.baseChange F)) = s (genericX (W.baseChange F)))
    (hy : r (genericY (W.baseChange F)) = s (genericY (W.baseChange F))) : r = s := by
  apply IsFractionRing.ringHom_ext (A := C₁)
  let i := algebraMap C₁ L₁
  have h : r.comp i = s.comp i := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change r (algebraMap C₁ L₁ (algebraMap F C₁ a)) =
          s (algebraMap C₁ L₁ (algebraMap F C₁ a))
        rw [← IsScalarTower.algebraMap_apply F C₁ L₁]; exact hc a
      · exact hx
    · exact hy
  intro z
  exact congrArg (fun j : C₁ →+* U => j z) h

theorem functionFieldMap_id : functionFieldMap W (AlgHom.id K F) = RingHom.id L₁ := by
  apply fieldMap_ext W
  · intro a; rw [functionFieldMap_coefficient]; rfl
  · rw [functionFieldMap_X]; rfl
  · rw [functionFieldMap_Y]; rfl

theorem functionFieldMap_comp (f : F →ₐ[K] T) (g : T →ₐ[K] U) :
    functionFieldMap W (g.comp f) = (functionFieldMap W g).comp (functionFieldMap W f) := by
  apply fieldMap_ext W
  · intro a; simp only [functionFieldMap_coefficient,RingHom.comp_apply,AlgHom.comp_apply]
  · simp only [functionFieldMap_X,RingHom.comp_apply]
  · simp only [functionFieldMap_Y,RingHom.comp_apply]

#print axioms functionFieldMap_coefficient
#print axioms functionFieldMap_comp

end CasselsWeierstrassFunctionFieldMapScratch
