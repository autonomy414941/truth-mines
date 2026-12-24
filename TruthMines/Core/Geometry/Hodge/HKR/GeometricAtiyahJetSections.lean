module

public import TruthMines.Core.Geometry.Hodge.HKR.GeometricAtiyahSquareChart

/-! # The two scalar actions on geometric first jets
Both embeddings have the same reduction, but need not coincide on the
thickening. No left-right identification of their ring morphisms is used.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)

abbrev jetsOver (V : X.Opens) := Γ(geometricFirstNeighborhood f, firstJetRight f ⁻¹ᵁ V)

/-- The right endpoint supplies the coefficient algebra on the chart of jets. -/
abbrev rightScalars (V : X.Opens) : Γ(X, V) ⟶ jetsOver f V := (firstJetRight f).app V

/-- The other endpoint uses the topological identification of opens, not
an identification of the two morphisms of schemes. -/
def leftScalars [IsSeparated f] (V : X.Opens) : Γ(X, V) ⟶ jetsOver f V :=
  (firstJetLeft f).appLE V _ (firstJet_preimages_eq f V).ge

theorem diagonal_right_preimage (V : X.Opens) :
    diagonalToFirstNeighborhood f ⁻¹ᵁ (firstJetRight f ⁻¹ᵁ V) = V := by
  ext x
  have h := congrArg (fun t : X ⟶ X => t x) (diagonalToFirstNeighborhood_right f)
  change firstJetRight f (diagonalToFirstNeighborhood f x) = x at h
  exact iff_of_eq (congrArg (fun z : X => z ∈ V) h)

/-- Restriction from the thickening to the diagonal in the same open of the source. -/
def jetReduction (V : X.Opens) : jetsOver f V ⟶ Γ(X, V) :=
  (diagonalToFirstNeighborhood f).appLE _ V (diagonal_right_preimage f V).ge

private theorem sectionReduction_id {Y : Scheme.{u}} (s : X ⟶ Y) (p : Y ⟶ X)
    (h : s ≫ p = 𝟙 X) (V : X.Opens) (W : Y.Opens) (hp : W ≤ p ⁻¹ᵁ V) (hs : V ≤ s ⁻¹ᵁ W) :
    p.appLE V W hp ≫ s.appLE W V hs = 𝟙 _ := by
  rw [Scheme.Hom.appLE_comp_appLE]
  generalize_proofs H
  revert H
  rw [h]
  intro H
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  change X.presheaf.map (𝟙 (Opposite.op V)) = 𝟙 _
  exact X.presheaf.map_id _

@[reassoc, simp] theorem leftScalars_reduction [IsSeparated f] (V : X.Opens) :
    leftScalars f V ≫ jetReduction f V = 𝟙 _ :=
  sectionReduction_id _ _ (diagonalToFirstNeighborhood_left f) _ _ _ _

@[reassoc, simp] theorem rightScalars_reduction (V : X.Opens) :
    rightScalars f V ≫ jetReduction f V = 𝟙 _ := by
  rw [rightScalars, Scheme.Hom.app_eq_appLE]
  exact sectionReduction_id _ _ (diagonalToFirstNeighborhood_right f) _ _ _ _

/-- The difference of the geometric endpoint embeddings is an actual section
of the augmentation ideal. Its sign is left minus right. -/
def geometricDifference [IsSeparated f] (V : X.Opens) (a : Γ(X, V)) :
    RingHom.ker (jetReduction f V).hom :=
  ⟨leftScalars f V a - rightScalars f V a, by
    rw [RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr ((ConcreteCategory.congr_hom (leftScalars_reduction f V) a).trans
      (ConcreteCategory.congr_hom (rightScalars_reduction f V) a).symm)⟩

section ChartMaps

variable {X' Y' Y : Scheme.{u}}
  (c : X' ⟶ X) (j : Y' ⟶ Y) [IsOpenImmersion c] [IsOpenImmersion j]
  (p : X ⟶ Y) (q : X' ⟶ Y') (h : c ≫ p = q ≫ j)

include h in
private theorem chart_le : c ''ᵁ ⊤ ≤ p ⁻¹ᵁ (j ''ᵁ ⊤) := by
  rintro x ⟨z, _, rfl⟩
  refine ⟨q z, trivial, ?_⟩
  exact (congrArg (fun t : X' ⟶ Y => t z) h).symm

private theorem chartAppLE_congr {T Z : Scheme.{u}} {a b : T ⟶ Z} (hab : a = b)
    (U : Z.Opens) (V : T.Opens) (ha : V ≤ a ⁻¹ᵁ U) (hb : V ≤ b ⁻¹ᵁ U) :
    a.appLE U V ha = b.appLE U V hb := by subst hab; rfl

/-- Restricting an ambient morphism to compatible open chart coordinates
gives exactly the original map on global sections of the chart. -/
private theorem chartAppLE :
    p.appLE (j ''ᵁ ⊤) (c ''ᵁ ⊤) (chart_le c j p q h) ≫ (c.appIso ⊤).hom =
      (j.appIso ⊤).hom ≫ q.appTop := by
  rw [c.appIso_hom', j.appIso_hom']
  change _ = _ ≫ q.app ⊤
  rw [q.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact chartAppLE_congr h _ _ _ _

end ChartMaps

open scoped TensorProduct
variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  (e : Spec (.of R) ≅ S) (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
  (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ e.hom)

/-- Canonical coordinates on the original affine chart. -/
abbrev sourceChartAlgebra : Γ(X, j ''ᵁ ⊤) ≅ CommRingCat.of A :=
  j.appIso ⊤ ≪≫ Scheme.ΓSpecIso _

/-- Coordinate change intertwines the two actual geometric projections with
the two inclusions of tensor factors; no ring identification is imposed. -/
private theorem chartProjection_coordinates
    (p : pullback f f ⟶ X) (i : A →+* Envelope R A)
    (h : diagonalSquareChart R A f e j hj ≫ p = Spec.map (CommRingCat.ofHom i) ≫ j) :
    p.appLE (j ''ᵁ ⊤) (squareChartOpen R A f e j hj : (pullback f f).Opens)
      (chart_le _ j p _ h) ≫ (squareChartAlgebra R A f e j hj).hom =
        (sourceChartAlgebra A j).hom ≫ CommRingCat.ofHom i := by
  let c := diagonalSquareChart R A f e j hj
  change p.appLE (j ''ᵁ ⊤) (c ''ᵁ ⊤) _ ≫ (c.appIso ⊤).hom ≫ (Scheme.ΓSpecIso _).hom =
    ((j.appIso ⊤).hom ≫ _) ≫ _
  rw [← Category.assoc, chartAppLE _ j p _ h, Category.assoc, Scheme.ΓSpecIso_naturality,
    Category.assoc]

theorem jetChartOpens [IsSeparated f] :
    firstNeighborhoodι f ⁻¹ᵁ (squareChartOpen R A f e j hj : (pullback f f).Opens) =
      firstJetRight f ⁻¹ᵁ (j ''ᵁ ⊤) := by
  rw [j.image_top_eq_opensRange, neighborhood_preimage_squareChart]

/-- First jets over the original affine chart, with the open on the source
expressed using the right projection. -/
def jetChart [IsSeparated f] :
    jetsOver f (j ''ᵁ ⊤) ≅ CommRingCat.of (principalParts R A) :=
  (geometricFirstNeighborhood f).presheaf.mapIso
    (eqToIso (jetChartOpens f R A e j hj)).op ≪≫ geometricToPrincipalParts R A f e j hj

private theorem jetChart_scalars [IsSeparated f]
    (p : pullback f f ⟶ X) (i : A →+* Envelope R A)
    (h : diagonalSquareChart R A f e j hj ≫ p = Spec.map (CommRingCat.ofHom i) ≫ j)
    (hp : firstJetRight f ⁻¹ᵁ (j ''ᵁ ⊤) ≤ (firstNeighborhoodι f ≫ p) ⁻¹ᵁ (j ''ᵁ ⊤))
    (a : Γ(X, j ''ᵁ ⊤)) :
    (jetChart f R A e j hj).hom
      ((firstNeighborhoodι f ≫ p).appLE _ _ hp a) =
      Ideal.Quotient.mk _ (i ((sourceChartAlgebra A j).hom a)) := by
  let U := squareChartOpen R A f e j hj
  let V := j ''ᵁ ⊤
  let c := diagonalSquareChart R A f e j hj
  let t := firstNeighborhoodι f
  let hp' : (U : (pullback f f).Opens) ≤ p ⁻¹ᵁ V := chart_le c j p _ h
  let ht := jetChartOpens f R A e j hj
  have hh : (t ≫ p).appLE V _ hp ≫
      (geometricFirstNeighborhood f).presheaf.map (eqToHom ht).op =
      p.appLE V U hp' ≫ t.app U := by
    rw [Scheme.Hom.appLE_map, t.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have ha := ConcreteCategory.congr_hom hh a
  change (geometricToPrincipalParts R A f e j hj).hom
    (((t ≫ p).appLE V _ hp ≫ (geometricFirstNeighborhood f).presheaf.map (eqToHom ht).op) a) = _
  rw [ha]
  change (geometricToPrincipalParts R A f e j hj).hom
    (t.app U (p.appLE V U hp' a)) = _
  rw [geometricToPrincipalParts_ambient]
  exact congrArg (Ideal.Quotient.mk _) (ConcreteCategory.congr_hom
    (chartProjection_coordinates f R A e j hj p i h) a)

theorem jetChart_left [IsSeparated f] (a : Γ(X, j ''ᵁ ⊤)) :
    (jetChart f R A e j hj).hom (leftScalars f (j ''ᵁ ⊤) a) =
      Ideal.Quotient.mk _ (((sourceChartAlgebra A j).hom a) ⊗ₜ[R] (1 : A)) :=
  jetChart_scalars f R A e j hj (pullback.fst f f) Algebra.TensorProduct.includeLeftRingHom
    (diagonalSquareChart_fst R A f e j hj) _ a

theorem jetChart_right [IsSeparated f] (a : Γ(X, j ''ᵁ ⊤)) :
    (jetChart f R A e j hj).hom (rightScalars f (j ''ᵁ ⊤) a) =
      Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[R] (sourceChartAlgebra A j).hom a) := by
  rw [rightScalars, Scheme.Hom.app_eq_appLE]
  exact jetChart_scalars f R A e j hj (pullback.snd f f)
    Algebra.TensorProduct.includeRight.toRingHom (diagonalSquareChart_snd R A f e j hj) _ a

/-- The genuine difference of geometric endpoint sections pulls back to the
same injection of Kähler generators used in the affine extension. -/
theorem jetChart_difference [IsSeparated f] (a : Γ(X, j ''ᵁ ⊤)) :
    (jetChart f R A e j hj).hom (geometricDifference f (j ''ᵁ ⊤) a).1 =
      conormalInclusion R A (KaehlerDifferential.D R A ((sourceChartAlgebra A j).hom a)) := by
  change (jetChart f R A e j hj).hom (leftScalars _ _ a - rightScalars _ _ a) = _
  rw [map_sub, jetChart_left, jetChart_right, conormalInclusion_D, map_sub]

/-- The reduction on the actual geometric chart is multiplication after
quotienting by the square; the proof uses the two distinct endpoint maps. -/
theorem jetChart_reduction [IsSeparated f] (b : jetsOver f (j ''ᵁ ⊤)) :
    principalAugmentation R A ((jetChart f R A e j hj).hom b) =
      (sourceChartAlgebra A j).hom (jetReduction f (j ''ᵁ ⊤) b) := by
  let C := jetChart f R A e j hj
  let E := sourceChartAlgebra A j
  let V := j ''ᵁ ⊤
  let red := jetReduction f V
  let L := leftScalars f V
  let U := rightScalars f V
  have h₁ (a : A) : C.hom (L (E.inv a)) = Ideal.Quotient.mk _ (a ⊗ₜ[R] (1 : A)) := by
    have h := jetChart_left f R A e j hj (E.inv a)
    change C.hom (L (E.inv a)) = Ideal.Quotient.mk _ (E.hom (E.inv a) ⊗ₜ[R] (1 : A)) at h
    rwa [CommRingCat.hom_inv_apply] at h
  have h₂ (a : A) : C.hom (U (E.inv a)) = Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[R] a) := by
    have h := jetChart_right f R A e j hj (E.inv a)
    change C.hom (U (E.inv a)) = Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[R] E.hom (E.inv a)) at h
    rwa [CommRingCat.hom_inv_apply] at h
  have hl (a : A) : red (L (E.inv a)) = E.inv a :=
    ConcreteCategory.congr_hom (leftScalars_reduction f V) _
  have hu (a : A) : red (U (E.inv a)) = E.inv a :=
    ConcreteCategory.congr_hom (rightScalars_reduction f V) _
  have h : (C.inv ≫ red ≫ E.hom).hom =
      (Algebra.TensorProduct.lmul' R (S := A)).kerSquareLift.toRingHom := by
    apply Ideal.Quotient.ringHom_ext
    apply Algebra.TensorProduct.ringHom_ext
    · apply RingHom.ext
      intro a
      change E.hom (red (C.inv (Ideal.Quotient.mk _ (a ⊗ₜ[R] (1 : A))))) =
        Algebra.TensorProduct.lmul' R (a ⊗ₜ[R] (1 : A))
      rw [← h₁, CommRingCat.inv_hom_apply, hl, CommRingCat.hom_inv_apply,
        Algebra.TensorProduct.lmul'_apply_tmul, mul_one]
    · apply RingHom.ext
      intro a
      change E.hom (red (C.inv (Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[R] a)))) =
        Algebra.TensorProduct.lmul' R ((1 : A) ⊗ₜ[R] a)
      rw [← h₂, CommRingCat.inv_hom_apply, hu, CommRingCat.hom_inv_apply,
        Algebra.TensorProduct.lmul'_apply_tmul, one_mul]
  have hb := RingHom.congr_fun h (C.hom b)
  change E.hom (red (C.inv (C.hom b))) = principalAugmentation R A (C.hom b) at hb
  rw [CommRingCat.inv_hom_apply] at hb
  exact hb.symm

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
