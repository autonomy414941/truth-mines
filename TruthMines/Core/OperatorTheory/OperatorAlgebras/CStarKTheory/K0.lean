module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.K0Unital

/-!
# The `K₀` group of a general (possibly non-unital) C*-algebra

Using Mathlib's `Unitization ℂ A` and `K0Unital`, this file constructs:

* `unitizationProjHom A : Unitization ℂ A →⋆ₐ[ℂ] ℂ`: the scalar quotient map `π`.
* `K0 A := (K0Unital.map (unitizationProjHom A)).ker`: the standard definition of `K₀(A)` for
  any (possibly non-unital) complex C*-algebra `A` (with no order parameters).
* Functoriality `K0.map`, `K0.map_id`, `K0.map_comp`, and isomorphism `K0.ofNonUnitalStarAlgEquiv`.
* **Homotopy invariance** `K0.map_eq_of_homotopic`.
* **Agreement with unital `K₀`** `K0.equivK0Unital : K0 A ≃+ K0Unital A` (natural in `A`).
* Standard picture `K0.classOfSubScalar` and `K0.exists_eq_classOfSubScalar`.
* Path-component unitary lifting `unitary_lift_pathComponentOne` across surjective unital
  `⋆`-homomorphisms (via `Unitary.mem_pathComponentOne_iff`).
* **Half-exactness** `K0.halfExact` and **split-exactness** `K0.splitExactEquiv`
  for short exact sequences `0 → I → A → B → 0` of C*-algebras.

## References

* M. Rørdam, F. Larsen, N. J. Laustsen, *An Introduction to K-Theory for C*-Algebras*,
  Cambridge University Press, 2000, Ch. 4 (Definition 4.1.1, Propositions 4.1.2, 4.1.4, 4.1.5,
  4.3.2, 4.3.3).
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press, 1998,
  Ch. V.
* N. E. Wegge-Olsen, *K-Theory and C*-Algebras*, Oxford University Press, 1993, Ch. 6.
-/

@[expose] public section

open scoped Matrix

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

section UnitizationMaps

variable (A : Type*) [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]

/-- The scalar quotient `⋆`-homomorphism `π : Unitization ℂ A →⋆ₐ[ℂ] ℂ`. -/
def unitizationProjHom : Unitization ℂ A →⋆ₐ[ℂ] ℂ where
  toAlgHom := Unitization.fstHom ℂ A
  map_star' := Unitization.fst_star

/-- The scalar inclusion `⋆`-homomorphism `ℂ →⋆ₐ[ℂ] Unitization ℂ A`. -/
def unitizationInlHom : ℂ →⋆ₐ[ℂ] Unitization ℂ A where
  toAlgHom := Algebra.ofId ℂ (Unitization ℂ A)
  map_star' r := by
    change Unitization.inl (star r) = star (Unitization.inl r)
    exact Unitization.inl_star (A := A) r

/-- The scalar retraction `s = inl ∘ π : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ A`. -/
def unitizationScalarHom : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ A :=
  (unitizationInlHom A).comp (unitizationProjHom A)

omit [StarModule ℂ A] in
@[simp]
lemma unitizationProjHom_apply (x : Unitization ℂ A) :
    unitizationProjHom A x = x.fst := rfl

omit [StarModule ℂ A] in
@[simp]
lemma unitizationInlHom_apply (c : ℂ) :
    unitizationInlHom A c = Unitization.inl c := rfl

omit [StarModule ℂ A] in
@[simp]
lemma unitizationScalarHom_apply (x : Unitization ℂ A) :
    unitizationScalarHom A x = Unitization.inl x.fst := rfl

omit [StarModule ℂ A] in
lemma unitizationProjHom_comp_starMap {B : Type*} [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
    (φ : A →⋆ₙₐ[ℂ] B) :
    (unitizationProjHom B).comp (Unitization.starMap φ) = unitizationProjHom A := by
  apply StarAlgHom.ext; intro x
  cases x using Unitization.ind with
  | inl_add_inr c a =>
    simp [map_add,       Unitization.algebraMap_eq_inl]

omit [StarModule ℂ A] in
lemma unitizationScalarHom_comp_starMap {B : Type*} [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
    (φ : A →⋆ₙₐ[ℂ] B) :
    (unitizationScalarHom B).comp (Unitization.starMap φ) =
      (Unitization.starMap φ).comp (unitizationScalarHom A) := by
  apply StarAlgHom.ext; intro x
  cases x using Unitization.ind with
  | inl_add_inr c a =>
    simp [map_add,       Unitization.algebraMap_eq_inl]

omit [StarModule ℂ A] in
lemma unitizationScalarHom_idem :
    (unitizationScalarHom A).comp (unitizationScalarHom A) = unitizationScalarHom A := by
  apply StarAlgHom.ext; intro x
  simp

end UnitizationMaps

/-- The `K₀` group of a general (possibly non-unital) C*-algebra `A`, defined as
`ker(K₀(π) : K₀(Unitization ℂ A) →+ K₀(ℂ))` (Rørdam Def. 4.1.1). -/
abbrev K0 (A : Type*) [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A] : Type _ :=
  (K0Unital.map (unitizationProjHom A)).ker

namespace K0

section Basic

variable {A B C : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
  [NonUnitalRing C] [StarRing C] [Module ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] [StarModule ℂ C]

/-- Functoriality `K₀(φ) : K0 A →+ K0 B` for a non-unital `⋆`-homomorphism `φ`. -/
noncomputable def map (φ : A →⋆ₙₐ[ℂ] B) : K0 A →+ K0 B where
  toFun x := ⟨K0Unital.map (Unitization.starMap φ) x.1, by
    change K0Unital.map (unitizationProjHom B) (K0Unital.map (Unitization.starMap φ) x.1) = 0
    have hc := congrFun (congrArg DFunLike.coe
      (K0Unital.map_comp (unitizationProjHom B) (Unitization.starMap φ))) x.1
    rw [show K0Unital.map (unitizationProjHom B) (K0Unital.map (Unitization.starMap φ) x.1) =
      K0Unital.map ((unitizationProjHom B).comp (Unitization.starMap φ)) x.1 from hc.symm,
      unitizationProjHom_comp_starMap A φ]
    exact x.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)

@[simp]
lemma map_id : map (NonUnitalStarAlgHom.id ℂ A) = AddMonoidHom.id (K0 A) := by
  ext x
  change K0Unital.map (Unitization.starMap (NonUnitalStarAlgHom.id ℂ A)) x.1 = x.1
  rw [Unitization.starMap_id, K0Unital.map_id]; rfl

lemma map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  ext x
  change K0Unital.map (Unitization.starMap (ψ.comp φ)) x.1 =
    K0Unital.map (Unitization.starMap ψ) (K0Unital.map (Unitization.starMap φ) x.1)
  rw [Unitization.starMap_comp, K0Unital.map_comp]; rfl

/-- Additive group isomorphism induced by a non-unital `⋆`-algebra isomorphism. -/
noncomputable def ofNonUnitalStarAlgEquiv (e : A ≃⋆ₐ[ℂ] B) : K0 A ≃+ K0 B :=
  AddMonoidHom.toAddEquiv (map e.toNonUnitalStarAlgHom) (map e.symm.toNonUnitalStarAlgHom)
    (by
      rw [← map_comp]
      have : e.symm.toNonUnitalStarAlgHom.comp e.toNonUnitalStarAlgHom =
          NonUnitalStarAlgHom.id ℂ A := by ext a; exact e.left_inv a
      rw [this, map_id])
    (by
      rw [← map_comp]
      have : e.toNonUnitalStarAlgHom.comp e.symm.toNonUnitalStarAlgHom =
          NonUnitalStarAlgHom.id ℂ B := by ext b; exact e.right_inv b
      rw [this, map_id])

/-- The standard picture element `[p]_0 - [s(p)]_0 ∈ K0 A` for a projection
`p ∈ Mat n (Unitization ℂ A)`. -/
noncomputable def classOfSubScalar {n : ℕ} (p : Mat n (Unitization ℂ A))
    (hp : IsStarProjection p) : K0 A :=
  ⟨K0Unital.classOf p hp -
    K0Unital.classOf (mapMat n (unitizationScalarHom A) p)
      (isStarProjection_map (mapMat n (unitizationScalarHom A)) hp), by
    change K0Unital.map (unitizationProjHom A) _ = 0
    rw [map_sub, K0Unital.map_classOf, K0Unital.map_classOf]
    have hs : mapMat n (unitizationProjHom A) (mapMat n (unitizationScalarHom A) p) =
        mapMat n (unitizationProjHom A) p := by
      ext i j
      simp [mapMat_apply]
    simp only [hs, sub_self]⟩

lemma map_classOfSubScalar (φ : A →⋆ₙₐ[ℂ] B) {n : ℕ} (p : Mat n (Unitization ℂ A))
    (hp : IsStarProjection p) :
    map φ (classOfSubScalar p hp) =
      classOfSubScalar (mapMat n (Unitization.starMap φ) p)
        (isStarProjection_map (mapMat n (Unitization.starMap φ)) hp) := by
  apply Subtype.ext
  change K0Unital.map (Unitization.starMap φ)
    (K0Unital.classOf p hp - K0Unital.classOf (mapMat n (unitizationScalarHom A) p)
      (isStarProjection_map (mapMat n (unitizationScalarHom A)) hp)) =
    K0Unital.classOf (mapMat n (Unitization.starMap φ) p) _ -
      K0Unital.classOf (mapMat n (unitizationScalarHom B) (mapMat n (Unitization.starMap φ) p)) _
  rw [map_sub, K0Unital.map_classOf, K0Unital.map_classOf]
  have hs : mapMat n (Unitization.starMap φ) (mapMat n (unitizationScalarHom A) p) =
      mapMat n (unitizationScalarHom B) (mapMat n (Unitization.starMap φ) p) :=
    Matrix.ext fun i j =>
      (congrFun (congrArg DFunLike.coe (unitizationScalarHom_comp_starMap A φ)) (p i j)).symm
  simp only [hs]

/-- Standard picture of `K₀` (Rørdam Prop. 4.1.4): every element `x ∈ K0 A` equals
`[p]_0 - [s(p)]_0` for some projection `p ∈ Mat n (Unitization ℂ A)`. -/
theorem exists_eq_classOfSubScalar (x : K0 A) :
    ∃ (n : ℕ) (p : Mat n (Unitization ℂ A)) (hp : IsStarProjection p),
      x = classOfSubScalar p hp := by
  obtain ⟨n, p, q, hp, hq, hx⟩ := K0Unital.exists_eq_classOf_sub x.1
  have hker : K0Unital.classOf (mapMat n (unitizationProjHom A) p)
      (isStarProjection_map (mapMat n (unitizationProjHom A)) hp) =
      K0Unital.classOf (mapMat n (unitizationProjHom A) q)
        (isStarProjection_map (mapMat n (unitizationProjHom A)) hq) := by
    have h0 : K0Unital.map (unitizationProjHom A) x.1 = 0 := x.2
    rw [hx, map_sub, K0Unital.map_classOf, K0Unital.map_classOf, sub_eq_zero] at h0
    exact h0
  obtain ⟨k, hk⟩ := (K0Unital.classOf_eq_iff_exists_add_one
    (isStarProjection_map (mapMat n (unitizationProjHom A)) hp)
    (isStarProjection_map (mapMat n (unitizationProjHom A)) hq)).mp hker
  let p₁ : Mat (n + k) (Unitization ℂ A) := diagSum p (1 : Mat k (Unitization ℂ A))
  let q₁ : Mat (n + k) (Unitization ℂ A) := diagSum q (1 : Mat k (Unitization ℂ A))
  have hp₁ : IsStarProjection p₁ := isStarProjection_diagSum hp isStarProjection_one_mat
  have hq₁ : IsStarProjection q₁ := isStarProjection_diagSum hq isStarProjection_one_mat
  have hmv : MvNEq (mapMat (n + k) (unitizationProjHom A) p₁)
      (mapMat (n + k) (unitizationProjHom A) q₁) := by
    obtain ⟨v, hv1, hv2⟩ := hk
    refine ⟨v, ?_, ?_⟩
    · have h1 : mapMat (n + k) (unitizationProjHom A) p₁ =
          diagSum (mapMat n (unitizationProjHom A) p) (1 : Mat k ℂ) := by
        rw [diagSum_mapMat]; simp [map_one]
      rw [h1]; exact hv1
    · have h2 : mapMat (n + k) (unitizationProjHom A) q₁ =
          diagSum (mapMat n (unitizationProjHom A) q) (1 : Mat k ℂ) := by
        rw [diagSum_mapMat]; simp [map_one]
      rw [h2]; exact hv2
  have hunit : UnitaryEq
      (diagSum (mapMat (n + k) (unitizationProjHom A) p₁) (0 : Mat (n + k) ℂ))
      (diagSum (mapMat (n + k) (unitizationProjHom A) q₁) (0 : Mat (n + k) ℂ)) :=
    hmv.unitaryEq_diagSum_zero
      (isStarProjection_map (mapMat (n + k) (unitizationProjHom A)) hp₁)
      (isStarProjection_map (mapMat (n + k) (unitizationProjHom A)) hq₁)
  obtain ⟨w, hw⟩ := hunit
  let w' : unitary (Mat ((n + k) + (n + k)) (Unitization ℂ A)) :=
    unitaryMapMat (unitizationInlHom A) w
  let p₂ : Mat ((n + k) + (n + k)) (Unitization ℂ A) :=
    (w' : Mat _ _) * diagSum p₁ (0 : Mat (n + k) (Unitization ℂ A)) * star (w' : Mat _ _)
  let q₂ : Mat ((n + k) + (n + k)) (Unitization ℂ A) :=
    diagSum q₁ (0 : Mat (n + k) (Unitization ℂ A))
  have hp₂ : IsStarProjection p₂ :=
    isStarProjection_conj_unitary (isStarProjection_diagSum hp₁ isStarProjection_zero_mat) w'
  have hq₂ : IsStarProjection q₂ := isStarProjection_diagSum hq₁ isStarProjection_zero_mat
  have hs_eq : mapMat ((n + k) + (n + k)) (unitizationScalarHom A) p₂ =
      mapMat ((n + k) + (n + k)) (unitizationScalarHom A) q₂ := by
    have hpi : mapMat ((n + k) + (n + k)) (unitizationProjHom A) p₂ =
        mapMat ((n + k) + (n + k)) (unitizationProjHom A) q₂ := by
      rw [show p₂ = (w' : Mat _ _) * diagSum p₁ 0 * star (w' : Mat _ _) from rfl]
      rw [map_mul, map_mul, map_star]
      have hw_map : mapMat ((n + k) + (n + k)) (unitizationProjHom A) (w' : Mat _ _) =
          (w : Mat _ _) := by
        ext i j; simp [w', coe_unitaryMapMat, mapMat_apply]
      rw [hw_map]
      rw [show mapMat ((n + k) + (n + k)) (unitizationProjHom A) (diagSum p₁ 0) =
            diagSum (mapMat (n + k) (unitizationProjHom A) p₁) 0 by rw [diagSum_mapMat, map_zero],
          show mapMat ((n + k) + (n + k)) (unitizationProjHom A) q₂ =
            diagSum (mapMat (n + k) (unitizationProjHom A) q₁) 0 by rw [diagSum_mapMat, map_zero]]
      exact hw
    have : mapMat ((n + k) + (n + k)) (unitizationScalarHom A) =
        (mapMat ((n + k) + (n + k)) (unitizationInlHom A)).comp
          (mapMat ((n + k) + (n + k)) (unitizationProjHom A)) :=
      mapMat_comp ((n + k) + (n + k)) (unitizationInlHom A) (unitizationProjHom A)
    rw [this]
    exact congrArg (mapMat ((n + k) + (n + k)) (unitizationInlHom A)) hpi
  let N := ((n + k) + (n + k)) + ((n + k) + (n + k))
  let r : Mat N (Unitization ℂ A) := diagSum p₂ (1 - q₂)
  have hr : IsStarProjection r := isStarProjection_diagSum hp₂ (isStarProjection_one_sub hq₂)
  refine ⟨N, r, hr, Subtype.ext ?_⟩
  have hsr : mapMat N (unitizationScalarHom A) r =
      diagSum (mapMat _ (unitizationScalarHom A) q₂)
        (1 - mapMat _ (unitizationScalarHom A) q₂) := by
    change mapMat (((n + k) + (n + k)) + ((n + k) + (n + k))) (unitizationScalarHom A)
      (diagSum p₂ (1 - q₂)) = _
    rw [diagSum_mapMat, hs_eq, map_sub, map_one]
  change x.1 = K0Unital.classOf r hr -
    K0Unital.classOf (mapMat N (unitizationScalarHom A) r)
      (isStarProjection_map (mapMat N (unitizationScalarHom A)) hr)
  have hsr_eq : K0Unital.classOf (mapMat N (unitizationScalarHom A) r)
      (isStarProjection_map (mapMat N (unitizationScalarHom A)) hr) =
      K0Unital.classOf (1 : Mat ((n + k) + (n + k)) (Unitization ℂ A)) isStarProjection_one_mat := by
    have := K0Unital.classOf_diagSum
      (mapMat _ (unitizationScalarHom A) q₂)
      (isStarProjection_map (mapMat _ (unitizationScalarHom A)) hq₂)
      (1 - mapMat _ (unitizationScalarHom A) q₂)
      (isStarProjection_one_sub (isStarProjection_map (mapMat _ (unitizationScalarHom A)) hq₂))
    have hsum := K0Unital.classOf_add_one_sub
      (mapMat _ (unitizationScalarHom A) q₂)
      (isStarProjection_map (mapMat _ (unitizationScalarHom A)) hq₂)
    simpa only [hsr] using this.trans hsum
  rw [hsr_eq]
  have hr_split : K0Unital.classOf r hr =
      K0Unital.classOf (diagSum p₂ (1 - q₂))
        (isStarProjection_diagSum hp₂ (isStarProjection_one_sub hq₂)) := rfl
  rw [hr_split, K0Unital.classOf_diagSum p₂ hp₂ (1 - q₂) (isStarProjection_one_sub hq₂)]
  have hp₂_eq : K0Unital.classOf p₂ hp₂ = K0Unital.classOf p₁ hp₁ := by
    have hu : MvNEq p₂ (diagSum p₁ (0 : Mat (n + k) (Unitization ℂ A))) :=
      (UnitaryEq.mvNEq (isStarProjection_diagSum hp₁ isStarProjection_zero_mat) ⟨w', rfl⟩).symm
    have := congrArg K0Unital.of (Quotient.sound (ProjZeroEq.of_mvNEq hp₂
      (isStarProjection_diagSum hp₁ isStarProjection_zero_mat) hu))
    exact this.trans (K0Unital.classOf_diagSum_zero_right (n + k) p₁ hp₁)
  have hq₂_eq : K0Unital.classOf q₂ hq₂ = K0Unital.classOf q₁ hq₁ :=
    K0Unital.classOf_diagSum_zero_right (n + k) q₁ hq₁
  have h1q₂ : K0Unital.classOf (1 - q₂) (isStarProjection_one_sub hq₂) -
      K0Unital.classOf (1 : Mat ((n + k) + (n + k)) (Unitization ℂ A)) isStarProjection_one_mat =
      -K0Unital.classOf q₂ hq₂ := by
    have h := K0Unital.classOf_add_one_sub q₂ hq₂
    calc K0Unital.classOf (1 - q₂) (isStarProjection_one_sub hq₂) -
          K0Unital.classOf (1 : Mat ((n + k) + (n + k)) (Unitization ℂ A)) isStarProjection_one_mat
        = K0Unital.classOf (1 - q₂) (isStarProjection_one_sub hq₂) -
            (K0Unital.classOf q₂ hq₂ + K0Unital.classOf (1 - q₂) (isStarProjection_one_sub hq₂)) := by
          rw [h]
      _ = -K0Unital.classOf q₂ hq₂ := by abel
  have hp₁q₁ : K0Unital.classOf p₁ hp₁ - K0Unital.classOf q₁ hq₁ =
      K0Unital.classOf p hp - K0Unital.classOf q hq := by
    rw [K0Unital.classOf_diagSum p hp (1 : Mat k (Unitization ℂ A)) isStarProjection_one_mat,
      K0Unital.classOf_diagSum q hq (1 : Mat k (Unitization ℂ A)) isStarProjection_one_mat]
    abel
  rw [hx, ← hp₁q₁, ← hp₂_eq, ← hq₂_eq, add_sub_assoc, h1q₂, sub_eq_add_neg]

end Basic

section Homotopy

/-- Pointwise-continuous homotopy of non-unital `⋆`-homomorphisms. -/
def NonUnitalStarAlgHomHomotopic {A B : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B] [TopologicalSpace B]
    (φ ψ : A →⋆ₙₐ[ℂ] B) : Prop :=
  ∃ H : unitInterval → A →⋆ₙₐ[ℂ] B,
    H 0 = φ ∧ H 1 = ψ ∧ ∀ a : A, Continuous fun t => H t a

/-- **Homotopy invariance of `K₀` for general C*-algebras** (Rørdam Prop. 4.1.2). -/
theorem map_eq_of_homotopic {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {φ ψ : A →⋆ₙₐ[ℂ] B} (h : NonUnitalStarAlgHomHomotopic φ ψ) :
    map φ = map ψ := by
  obtain ⟨H, h0, h1, hcont⟩ := h
  have hhom : K0Unital.StarAlgHomHomotopic (Unitization.starMap φ) (Unitization.starMap ψ) := by
    refine ⟨fun t => Unitization.starMap (H t), by dsimp; rw [h0], by dsimp; rw [h1], fun x => ?_⟩
    cases x using Unitization.ind with
    | inl_add_inr c a =>
      have hinr : Continuous (fun b : B => (b : Unitization ℂ B)) :=
        (AddMonoidHomClass.isometry_of_norm (Unitization.inrNonUnitalStarAlgHom ℂ B)
          (Unitization.norm_inr)).continuous
      have hfun : (fun t => Unitization.starMap (H t) (Unitization.inl c + (a : Unitization ℂ A))) =
          fun t => Unitization.inl c + (H t a : Unitization ℂ B) := by
        funext t
        rw [map_add, Unitization.starMap_inl, Unitization.starMap_inr]; rfl
      rw [hfun]
      exact continuous_const.add (hinr.comp (hcont a))
  ext x
  exact congrFun (congrArg DFunLike.coe (K0Unital.map_eq_of_homotopic hhom)) x.1

end Homotopy

section UnitalAgreement

/-- For a unital `⋆`-algebra `A`, `Unitization ℂ A ≃⋆ₐ[ℂ] ℂ × A` via `(c, a) ↦ (c, c·1 + a)`. -/
def unitizationSplitEquiv (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] :
    Unitization ℂ A ≃⋆ₐ[ℂ] ℂ × A where
  toFun x := (x.fst, algebraMap ℂ A x.fst + x.snd)
  invFun p := Unitization.inl p.1 + Unitization.inr (p.2 - algebraMap ℂ A p.1)
  left_inv x := by
    apply Unitization.ext
    · simp
    · simp
  right_inv p := by
    ext
    · simp
    · simp
  map_mul' x y := by
    ext
    · simp [Unitization.fst_mul]
    · simp only [Prod.snd_mul, Unitization.fst_mul, Unitization.snd_mul, Algebra.smul_def,
        map_mul, mul_add, add_mul]
      rw [← Algebra.commutes y.fst x.snd]
      abel
  map_add' x y := by
    ext
    · simp
    · simp [map_add]; abel
  map_smul' c x := by
    ext
    · simp
    · simp [Algebra.smul_def, Unitization.algebraMap_eq_inl, mul_add]
  map_star' x := by
    ext
    · simp [Unitization.fst_star]
    · simp only [Prod.snd_star, Unitization.fst_star, Unitization.snd_star, star_add]
      rw [show star (algebraMap ℂ A x.fst) = algebraMap ℂ A (star x.fst) by
        rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, Algebra.algebraMap_eq_smul_one]]

lemma fst_comp_unitizationSplitEquiv (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] :
    (StarAlgHom.fst ℂ ℂ A).comp (unitizationSplitEquiv A).toStarAlgHom =
      unitizationProjHom A := by
  ext x; rfl

/-- When `A` is unital, the general definition `K0 A` is canonically isomorphic to `K0Unital A`
(Rørdam Prop. 4.1.3). -/
noncomputable def equivK0Unital (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] :
    K0 A ≃+ K0Unital A :=
  let e : K0Unital (Unitization ℂ A) ≃+ K0Unital ℂ × K0Unital A :=
    (K0Unital.ofStarAlgEquiv (unitizationSplitEquiv A)).trans (K0Unital.prodEquiv ℂ A)
  have hfst : ∀ x : K0Unital (Unitization ℂ A), (e x).1 = K0Unital.map (unitizationProjHom A) x := by
    intro x
    change K0Unital.map (StarAlgHom.fst ℂ ℂ A)
      (K0Unital.map (unitizationSplitEquiv A).toStarAlgHom x) = _
    have hc := congrFun (congrArg DFunLike.coe
      (K0Unital.map_comp (StarAlgHom.fst ℂ ℂ A) (unitizationSplitEquiv A).toStarAlgHom)) x
    rw [← fst_comp_unitizationSplitEquiv A]
    exact hc.symm
  AddMonoidHom.toAddEquiv
    { toFun := fun x => (e x.1).2
      map_zero' := by simp
      map_add' := fun x y => by simp }
    { toFun := fun y => ⟨e.symm (0, y), by
        change K0Unital.map (unitizationProjHom A) (e.symm (0, y)) = 0
        rw [← hfst, e.apply_symm_apply]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun y₁ y₂ => Subtype.ext (by
        change e.symm (0, y₁ + y₂) = e.symm (0, y₁) + e.symm (0, y₂)
        rw [← map_add]; simp) }
    (by
      ext x
      change (e.symm (0, (e x.1).2)) = x.1
      have h1 : (e x.1).1 = 0 := (hfst x.1).trans x.2
      have hpair : ((0 : K0Unital ℂ), (e x.1).2) = e x.1 := Prod.ext h1.symm rfl
      rw [hpair, e.symm_apply_apply])
    (by
      ext y
      change (e (e.symm (0, y))).2 = y
      rw [e.apply_symm_apply])

/-- Naturality of `K0.equivK0Unital` for unital `⋆`-homomorphisms. -/
lemma equivK0Unital_naturality {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] (φ : A →⋆ₐ[ℂ] B) (x : K0 A) :
    equivK0Unital B (map φ.toNonUnitalStarAlgHom x) = K0Unital.map φ (equivK0Unital A x) := by
  change K0Unital.map (StarAlgHom.snd ℂ ℂ B)
    (K0Unital.map (unitizationSplitEquiv B).toStarAlgHom
      (K0Unital.map (Unitization.starMap φ.toNonUnitalStarAlgHom) x.1)) =
    K0Unital.map φ (K0Unital.map (StarAlgHom.snd ℂ ℂ A)
      (K0Unital.map (unitizationSplitEquiv A).toStarAlgHom x.1))
  have hL := K0Unital.map_comp
    ((StarAlgHom.snd ℂ ℂ B).comp (unitizationSplitEquiv B).toStarAlgHom)
    (Unitization.starMap φ.toNonUnitalStarAlgHom)
  have hR := K0Unital.map_comp φ
    ((StarAlgHom.snd ℂ ℂ A).comp (unitizationSplitEquiv A).toStarAlgHom)
  have hcomm : ((StarAlgHom.snd ℂ ℂ B).comp (unitizationSplitEquiv B).toStarAlgHom).comp
      (Unitization.starMap φ.toNonUnitalStarAlgHom) =
      φ.comp ((StarAlgHom.snd ℂ ℂ A).comp (unitizationSplitEquiv A).toStarAlgHom) := by
    apply StarAlgHom.ext; intro a
    cases a using Unitization.ind with
    | inl_add_inr c b =>
      simp [unitizationSplitEquiv, map_add, Unitization.algebraMap_eq_inl, map_zero]
      exact (φ.commutes c).symm
  have hL1 := congrFun (congrArg DFunLike.coe hL) x.1
  have hL2 := congrFun (congrArg DFunLike.coe
    (K0Unital.map_comp (StarAlgHom.snd ℂ ℂ B) (unitizationSplitEquiv B).toStarAlgHom))
    (K0Unital.map (Unitization.starMap φ.toNonUnitalStarAlgHom) x.1)
  have hR1 := congrFun (congrArg DFunLike.coe hR) x.1
  have hR2 := congrFun (congrArg DFunLike.coe
    (K0Unital.map_comp (StarAlgHom.snd ℂ ℂ A) (unitizationSplitEquiv A).toStarAlgHom)) x.1
  rw [show K0Unital.map (StarAlgHom.snd ℂ ℂ B)
      (K0Unital.map (unitizationSplitEquiv B).toStarAlgHom
        (K0Unital.map (Unitization.starMap φ.toNonUnitalStarAlgHom) x.1)) =
      K0Unital.map ((StarAlgHom.snd ℂ ℂ B).comp (unitizationSplitEquiv B).toStarAlgHom)
        (K0Unital.map (Unitization.starMap φ.toNonUnitalStarAlgHom) x.1) from hL2.symm,
    show K0Unital.map ((StarAlgHom.snd ℂ ℂ B).comp (unitizationSplitEquiv B).toStarAlgHom)
        (K0Unital.map (Unitization.starMap φ.toNonUnitalStarAlgHom) x.1) =
      K0Unital.map (((StarAlgHom.snd ℂ ℂ B).comp (unitizationSplitEquiv B).toStarAlgHom).comp
        (Unitization.starMap φ.toNonUnitalStarAlgHom)) x.1 from hL1.symm,
    hcomm,
    show K0Unital.map (φ.comp ((StarAlgHom.snd ℂ ℂ A).comp (unitizationSplitEquiv A).toStarAlgHom)) x.1 =
      K0Unital.map φ (K0Unital.map ((StarAlgHom.snd ℂ ℂ A).comp (unitizationSplitEquiv A).toStarAlgHom) x.1) from hR1,
    show K0Unital.map ((StarAlgHom.snd ℂ ℂ A).comp (unitizationSplitEquiv A).toStarAlgHom) x.1 =
      K0Unital.map (StarAlgHom.snd ℂ ℂ A) (K0Unital.map (unitizationSplitEquiv A).toStarAlgHom x.1) from hR2]

end UnitalAgreement

section Exactness

/-- Lifting a self-adjoint element along a surjective unital `⋆`-homomorphism. -/
private lemma exists_selfAdjoint_lift {C D : Type*} [Ring C] [StarRing C] [Algebra ℂ C]
    [StarModule ℂ C] [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
    {π : C →⋆ₐ[ℂ] D} (hπ : Function.Surjective π)
    (h : selfAdjoint D) :
    ∃ c : selfAdjoint C, π c.1 = h.1 := by
  obtain ⟨a, ha⟩ := hπ h.1
  let c : C := ((2⁻¹ : ℝ) : ℂ) • (a + star a)
  have hcsa : c ∈ selfAdjoint C := by
    change star c = c
    simp only [c, star_smul, star_add, star_star, Complex.star_def, Complex.conj_ofReal]
    rw [add_comm]
  refine ⟨⟨c, hcsa⟩, ?_⟩
  simp only [c, map_smul, map_add, map_star, ha, h.2.star_eq]
  rw [← two_smul ℂ h.1, smul_smul]
  norm_num

/-- Any unitary in `pathComponent 1` lifts across a surjective unital `⋆`-homomorphism of
C*-algebras (via `Unitary.mem_pathComponentOne_iff`). -/
theorem unitary_lift_pathComponentOne {C D : Type*} [CStarAlgebra C] [CStarAlgebra D]
    {π : C →⋆ₐ[ℂ] D} (hπ : Function.Surjective π)
    {u : unitary D} (hu : u ∈ pathComponent 1) :
    ∃ v : unitary C, v ∈ pathComponent 1 ∧ π v.1 = u.1 := by
  obtain ⟨l, hl⟩ := Unitary.mem_pathComponentOne_iff.mp hu
  have hexp : ∀ h : selfAdjoint D, ∃ c : selfAdjoint C,
      π (selfAdjoint.expUnitary c).1 = (selfAdjoint.expUnitary h).1 := by
    intro h
    obtain ⟨c, hc⟩ := exists_selfAdjoint_lift hπ h
    refine ⟨c, ?_⟩
    rw [selfAdjoint.expUnitary_coe, selfAdjoint.expUnitary_coe]
    let _ : NormedAlgebra ℚ C := NormedAlgebra.restrictScalars ℚ ℂ C
    let _ : NormedAlgebra ℚ D := NormedAlgebra.restrictScalars ℚ ℂ D
    have hmap := NormedSpace.map_exp π (starAlgHom_continuous π) (Complex.I • c.1)
    rw [hmap, map_smul, hc]
  induction l generalizing u with
  | nil =>
    exact ⟨1, mem_pathComponent_self 1, by simp [← hl]⟩
  | cons h hs ih =>
    obtain ⟨c, hc⟩ := hexp h
    have hhs_pc : (hs.map selfAdjoint.expUnitary).prod ∈ pathComponent 1 :=
      Unitary.mem_pathComponentOne_iff.mpr ⟨hs, rfl⟩
    obtain ⟨v', hv'_pc, hv'_eq⟩ := ih hhs_pc rfl
    refine ⟨selfAdjoint.expUnitary c * v', ?_, ?_⟩
    · change Joined 1 (selfAdjoint.expUnitary c * v')
      simpa only [one_mul] using (selfAdjoint.joined_one_expUnitary c).mul hv'_pc
    · rw [Submonoid.coe_mul, map_mul, hc, hv'_eq, ← hl]
      simp [List.map_cons, List.prod_cons, Submonoid.coe_mul]

/-- Lifting a matrix in `M_N(A⁺¹)` whose image under `ψ⁺` equals a scalar matrix into `M_N(I⁺¹)`. -/
private lemma lift_mat_of_exact {I A B : Type*}
    [NonUnitalRing I] [StarRing I] [Module ℂ I] [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [StarModule ℂ I]
    [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
    {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hψφ : Function.Exact φ ψ) {N : ℕ}
    (M : Mat N (Unitization ℂ A))
    (hM : mapMat N (Unitization.starMap ψ) M =
      mapMat N (unitizationScalarHom B) (mapMat N (Unitization.starMap ψ) M)) :
    ∃ M₀ : Mat N (Unitization ℂ I), mapMat N (Unitization.starMap φ) M₀ = M := by
  have hentry : ∀ i j : Fin N, ∃ x : Unitization ℂ I, Unitization.starMap φ x = M i j := by
    intro i j
    have h0 := congrFun (congrFun hM i) j
    have hsnd : ψ (M i j).snd = 0 := by
      have := congrArg (fun x => x.snd) h0
      cases hval : M i j using Unitization.ind with
      | inl_add_inr c a =>
        simp [hval, map_add,           Unitization.algebraMap_eq_inl] at this
        simpa [hval] using this
    obtain ⟨r, hr⟩ := (hψφ (M i j).snd).mp hsnd
    refine ⟨Unitization.inl (M i j).fst + (r : Unitization ℂ I), ?_⟩
    cases hval : M i j using Unitization.ind with
    | inl_add_inr c a =>
      simp only [hval, Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr,
        zero_add] at hr
      simp [map_add, hr,
        Unitization.algebraMap_eq_inl]
  choose M₀ hM₀ using hentry
  exact ⟨M₀, Matrix.ext fun i j => hM₀ i j⟩

/-- **Half-exactness of `K₀`** (Rørdam Prop. 4.1.5): for a short exact sequence
`0 → I → A → B → 0` of C*-algebras, `Function.Exact (K0.map φ) (K0.map ψ)`. -/
theorem halfExact {I A B : Type*}
    [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hφ : Function.Injective φ) (hψ : Function.Surjective ψ)
    (hex : Function.Exact φ ψ) :
    Function.Exact (map φ) (map ψ) := by
  intro x
  constructor
  · intro hx
    obtain ⟨n, p, hp, rfl⟩ := exists_eq_classOfSubScalar x
    have hψp : K0Unital.classOf (mapMat n (Unitization.starMap ψ) p)
        (isStarProjection_map (mapMat n (Unitization.starMap ψ)) hp) =
        K0Unital.classOf (mapMat n (unitizationScalarHom B)
          (mapMat n (Unitization.starMap ψ) p))
          (isStarProjection_map (mapMat n (unitizationScalarHom B))
            (isStarProjection_map (mapMat n (Unitization.starMap ψ)) hp)) := by
      have h0 : (map ψ (classOfSubScalar p hp)).1 = 0 := congrArg Subtype.val hx
      rw [map_classOfSubScalar] at h0
      exact sub_eq_zero.mp h0
    obtain ⟨k, hk⟩ := (K0Unital.classOf_eq_iff_exists_add_one
      (isStarProjection_map (mapMat n (Unitization.starMap ψ)) hp)
      (isStarProjection_map (mapMat n (unitizationScalarHom B))
        (isStarProjection_map (mapMat n (Unitization.starMap ψ)) hp))).mp hψp
    let N := n + k
    let p₁ : Mat N (Unitization ℂ A) := diagSum p (1 : Mat k (Unitization ℂ A))
    let q₁ : Mat N (Unitization ℂ A) := mapMat N (unitizationScalarHom A) p₁
    have hp₁ : IsStarProjection p₁ := isStarProjection_diagSum hp isStarProjection_one_mat
    have hq₁ : IsStarProjection q₁ := isStarProjection_map (mapMat N (unitizationScalarHom A)) hp₁
    have hmv : MvNEq (mapMat N (Unitization.starMap ψ) p₁)
        (mapMat N (Unitization.starMap ψ) q₁) := by
      obtain ⟨v, hv1, hv2⟩ := hk
      refine ⟨v, ?_, ?_⟩
      · have h1 : mapMat N (Unitization.starMap ψ) p₁ =
            diagSum (mapMat n (Unitization.starMap ψ) p) (1 : Mat k (Unitization ℂ B)) := by
          rw [diagSum_mapMat]; simp [map_one]
        rw [h1]; exact hv1
      · have h2 : mapMat N (Unitization.starMap ψ) q₁ =
            diagSum (mapMat n (unitizationScalarHom B) (mapMat n (Unitization.starMap ψ) p))
              (1 : Mat k (Unitization ℂ B)) := by
          have hc : mapMat N (Unitization.starMap ψ) q₁ =
              mapMat N (unitizationScalarHom B) (mapMat N (Unitization.starMap ψ) p₁) :=
            Matrix.ext fun i j =>
              (congrFun (congrArg DFunLike.coe (unitizationScalarHom_comp_starMap A ψ)) (p₁ i j)).symm
          rw [hc, diagSum_mapMat, diagSum_mapMat]; simp [map_one]
        rw [h2]; exact hv2
    let _ : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing _
    let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
    obtain ⟨u, hu⟩ := hmv.unitaryEq_diagSum_zero
      (isStarProjection_map (mapMat N (Unitization.starMap ψ)) hp₁)
      (isStarProjection_map (mapMat N (Unitization.starMap ψ)) hq₁)
    let U : unitary (Mat ((N + N) + (N + N)) (Unitization ℂ B)) := unitaryDiagSum u (star u)
    have hU_pc : U ∈ pathComponent 1 := by
      have hwh : Joined U 1 := whitehead_joined u
      exact hwh.symm
    let πM : Mat ((N + N) + (N + N)) (Unitization ℂ A) →⋆ₐ[ℂ]
        Mat ((N + N) + (N + N)) (Unitization ℂ B) :=
      mapMat ((N + N) + (N + N)) (Unitization.starMap ψ)
    have hπM_surj : Function.Surjective πM := by
      intro M
      choose f hf using fun i j => Unitization.starMap_surjective hψ (M i j)
      exact ⟨f, Matrix.ext fun i j => hf i j⟩
    let eA := toCStarMatrix (n := (N + N) + (N + N)) (A := Unitization ℂ A)
    let eB := toCStarMatrix (n := (N + N) + (N + N)) (A := Unitization ℂ B)
    let πC : CStarMatrix (Fin ((N + N) + (N + N))) (Fin ((N + N) + (N + N))) (Unitization ℂ A) →⋆ₐ[ℂ]
        CStarMatrix (Fin ((N + N) + (N + N))) (Fin ((N + N) + (N + N))) (Unitization ℂ B) :=
      eB.toStarAlgHom.comp (πM.comp eA.symm.toStarAlgHom)
    have hπC_surj : Function.Surjective πC :=
      eB.surjective.comp (hπM_surj.comp eA.symm.surjective)
    let UC : unitary (CStarMatrix (Fin ((N + N) + (N + N))) (Fin ((N + N) + (N + N)))
        (Unitization ℂ B)) := ⟨eB U.1, by
      rw [Unitary.mem_iff]; exact ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp U.2).1, map_one],
        by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp U.2).2, map_one]⟩⟩
    have hUC_pc : UC ∈ pathComponent 1 := by
      obtain ⟨γ⟩ := hU_pc
      exact ⟨{
        toFun := fun t => ⟨eB (γ t).1, by
          rw [Unitary.mem_iff]
          exact ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (γ t).2).1, map_one],
            by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (γ t).2).2, map_one]⟩⟩
        continuous_toFun :=
          Continuous.subtype_mk (continuous_toCStarMatrix.comp
            (continuous_subtype_val.comp γ.continuous)) (fun t => by
            rw [Unitary.mem_iff]
            dsimp only [Function.comp_apply]
            exact ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (γ t).2).1, map_one],
              by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (γ t).2).2, map_one]⟩)
        source' := Subtype.ext (by simp [γ.source])
        target' := Subtype.ext (by simp [γ.target, UC]) }⟩
    obtain ⟨WC, _, hWC⟩ := unitary_lift_pathComponentOne hπC_surj hUC_pc
    let W : unitary (Mat ((N + N) + (N + N)) (Unitization ℂ A)) := ⟨eA.symm WC.1, by
      rw [Unitary.mem_iff]
      exact ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp WC.2).1, map_one],
        by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp WC.2).2, map_one]⟩⟩
    have hW : πM W.1 = U.1 := by
      have := congrArg eB.symm hWC
      simpa [πC, W, UC] using this
    let W' : unitary (Mat ((N + N) + (N + N)) (Unitization ℂ A)) :=
      star (unitaryMapMat (unitizationScalarHom A) W) * W
    let M := (N + N) + (N + N)
    let P : Mat M (Unitization ℂ A) := diagSum (diagSum p₁ (0 : Mat N (Unitization ℂ A)))
      (0 : Mat (N + N) (Unitization ℂ A))
    let Q : Mat M (Unitization ℂ A) := diagSum (diagSum q₁ (0 : Mat N (Unitization ℂ A)))
      (0 : Mat (N + N) (Unitization ℂ A))
    have hP : IsStarProjection P :=
      isStarProjection_diagSum (isStarProjection_diagSum hp₁ isStarProjection_zero_mat)
        isStarProjection_zero_mat
    have hQ : IsStarProjection Q :=
      isStarProjection_diagSum (isStarProjection_diagSum hq₁ isStarProjection_zero_mat)
        isStarProjection_zero_mat
    have hsP : mapMat M (unitizationScalarHom A) P = Q := by
      change mapMat ((N + N) + (N + N)) (unitizationScalarHom A)
        (diagSum (diagSum p₁ (0 : Mat N (Unitization ℂ A))) (0 : Mat (N + N) (Unitization ℂ A))) =
        diagSum (diagSum q₁ (0 : Mat N (Unitization ℂ A))) (0 : Mat (N + N) (Unitization ℂ A))
      rw [diagSum_mapMat, diagSum_mapMat, map_zero, map_zero]
    let R : Mat M (Unitization ℂ A) := W'.1 * P * star W'.1
    have hR : IsStarProjection R := isStarProjection_conj_unitary hP W'
    have hsW' : mapMat M (unitizationScalarHom A) W'.1 = 1 := by
      change mapMat M (unitizationScalarHom A)
        (star (mapMat M (unitizationScalarHom A) W.1) * W.1) = 1
      rw [map_mul, map_star]
      have hidem : mapMat M (unitizationScalarHom A) (mapMat M (unitizationScalarHom A) W.1) =
          mapMat M (unitizationScalarHom A) W.1 :=
        Matrix.ext fun i j => congrFun (congrArg DFunLike.coe (unitizationScalarHom_idem A)) (W.1 i j)
      rw [hidem]
      exact (Unitary.mem_iff.mp (unitaryMapMat (unitizationScalarHom A) W).2).1
    have hsR : mapMat M (unitizationScalarHom A) R = Q := by
      simp only [R, map_mul, map_star, hsW', one_mul, star_one, mul_one, hsP]
    have hU_conj : U.1 * πM P * star U.1 = πM Q := by
      have hUP : U.1 * πM P * star U.1 =
          diagSum (u.1 * diagSum (mapMat N (Unitization.starMap ψ) p₁) 0 * star u.1)
            (star u.1 * 0 * u.1) := by
        change diagSum u.1 (star u.1) *
            mapMat ((N + N) + (N + N)) (Unitization.starMap ψ) (diagSum (diagSum p₁ 0) 0) *
            star (diagSum u.1 (star u.1)) = _
        rw [diagSum_mapMat, diagSum_mapMat, map_zero, map_zero, diagSum_star, star_star, diagSum_mul, diagSum_mul]
      rw [hUP, show star u.1 * 0 * u.1 = 0 by simp, hu]
      simp [Q, q₁, πM, diagSum_mapMat, map_zero]
    have hψR_eq_sR : πM R = mapMat M (unitizationScalarHom B) (πM R) := by
      have hψR : πM R = πM Q := by
        change πM ((star (mapMat M (unitizationScalarHom A) W.1) * W.1) * P *
          star (star (mapMat M (unitizationScalarHom A) W.1) * W.1)) = πM Q
        have hcomm_s : πM (mapMat M (unitizationScalarHom A) W.1) =
            mapMat M (unitizationScalarHom B) U.1 := by
          rw [← hW]
          exact Matrix.ext fun i j =>
            (congrFun (congrArg DFunLike.coe (unitizationScalarHom_comp_starMap A ψ)) (W.1 i j)).symm
        have hQs : mapMat M (unitizationScalarHom B) (πM Q) = πM Q := by
          have : mapMat M (unitizationScalarHom B) (πM Q) =
              πM (mapMat M (unitizationScalarHom A) Q) :=
            Matrix.ext fun i j =>
              congrFun (congrArg DFunLike.coe (unitizationScalarHom_comp_starMap A ψ)) (Q i j)
          rw [this, ← hsP]
          exact congrArg πM (Matrix.ext fun i j => congrFun (congrArg DFunLike.coe (unitizationScalarHom_idem A)) (P i j))
        have hUs_comm : mapMat M (unitizationScalarHom B) U.1 * πM Q *
            star (mapMat M (unitizationScalarHom B) U.1) = πM Q := by
          have h1 := congrArg (mapMat M (unitizationScalarHom B)) hU_conj
          rw [map_mul, map_mul, map_star, hQs] at h1
          have hPs : mapMat M (unitizationScalarHom B) (πM P) = πM Q := by
            have hc : mapMat M (unitizationScalarHom B) (πM P) =
                πM (mapMat M (unitizationScalarHom A) P) :=
              Matrix.ext fun i j =>
                congrFun (congrArg DFunLike.coe (unitizationScalarHom_comp_starMap A ψ)) (P i j)
            rw [hc, hsP]
          rwa [hPs] at h1
        have hUs_unit : star (mapMat M (unitizationScalarHom B) U.1) *
            mapMat M (unitizationScalarHom B) U.1 = 1 :=
          (Unitary.mem_iff.mp (unitaryMapMat (unitizationScalarHom B) U).2).1
        have hUs_unit' : mapMat M (unitizationScalarHom B) U.1 *
            star (mapMat M (unitizationScalarHom B) U.1) = 1 :=
          (Unitary.mem_iff.mp (unitaryMapMat (unitizationScalarHom B) U).2).2
        simp only [map_mul, map_star, star_mul, star_star, hcomm_s, hW]
        calc star (mapMat M (unitizationScalarHom B) U.1) * U.1 * πM P *
              (star U.1 * mapMat M (unitizationScalarHom B) U.1)
            = star (mapMat M (unitizationScalarHom B) U.1) * (U.1 * πM P * star U.1) *
              mapMat M (unitizationScalarHom B) U.1 := by simp only [mul_assoc]
          _ = star (mapMat M (unitizationScalarHom B) U.1) * πM Q *
              mapMat M (unitizationScalarHom B) U.1 := by rw [hU_conj]
          _ = star (mapMat M (unitizationScalarHom B) U.1) *
              (mapMat M (unitizationScalarHom B) U.1 * πM Q *
                star (mapMat M (unitizationScalarHom B) U.1)) *
              mapMat M (unitizationScalarHom B) U.1 := by rw [hUs_comm]
          _ = (star (mapMat M (unitizationScalarHom B) U.1) *
                mapMat M (unitizationScalarHom B) U.1) * πM Q *
              (star (mapMat M (unitizationScalarHom B) U.1) *
                mapMat M (unitizationScalarHom B) U.1) := by simp only [mul_assoc]
          _ = πM Q := by rw [hUs_unit, one_mul, mul_one]
      rw [hψR]
      have hQs : mapMat M (unitizationScalarHom B) (πM Q) = πM Q := by
        have hc : mapMat M (unitizationScalarHom B) (πM Q) =
            πM (mapMat M (unitizationScalarHom A) Q) :=
          Matrix.ext fun i j =>
            congrFun (congrArg DFunLike.coe (unitizationScalarHom_comp_starMap A ψ)) (Q i j)
        rw [hc, ← hsP]
        exact congrArg πM (Matrix.ext fun i j => congrFun (congrArg DFunLike.coe (unitizationScalarHom_idem A)) (P i j))
      exact hQs.symm
    obtain ⟨R₀, hR₀_map⟩ := lift_mat_of_exact hex R hψR_eq_sR
    have hφM_inj : Function.Injective (mapMat M (Unitization.starMap φ)) :=
      fun _ _ hXY => Matrix.ext fun i j =>
        Unitization.starMap_injective hφ (congrFun (congrFun hXY i) j)
    have hR₀ : IsStarProjection R₀ := by
      rw [isStarProjection_iff]
      constructor
      · apply hφM_inj; rw [map_mul, hR₀_map]; exact hR.isIdempotentElem.eq
      · apply hφM_inj; rw [map_star, hR₀_map]; exact hR.isSelfAdjoint.star_eq
    refine ⟨classOfSubScalar R₀ hR₀, Subtype.ext ?_⟩
    rw [map_classOfSubScalar]
    change K0Unital.classOf (mapMat M (Unitization.starMap φ) R₀) _ -
      K0Unital.classOf (mapMat M (unitizationScalarHom A) (mapMat M (Unitization.starMap φ) R₀)) _ =
      K0Unital.classOf p hp - K0Unital.classOf (mapMat n (unitizationScalarHom A) p) _
    simp only [hR₀_map, hsR]
    have hR_eq : K0Unital.classOf R hR = K0Unital.classOf P hP := by
      have hu : MvNEq R P := (UnitaryEq.mvNEq hP ⟨W', rfl⟩).symm
      exact congrArg K0Unital.of (Quotient.sound (ProjZeroEq.of_mvNEq hR hP hu))
    rw [hR_eq]
    have hP_eq : K0Unital.classOf P hP = K0Unital.classOf p₁ hp₁ :=
      (K0Unital.classOf_diagSum_zero_right (N + N) (diagSum p₁ (0 : Mat N (Unitization ℂ A)))
        (isStarProjection_diagSum hp₁ isStarProjection_zero_mat)).trans
        (K0Unital.classOf_diagSum_zero_right N p₁ hp₁)
    have hQ_eq : K0Unital.classOf Q hQ = K0Unital.classOf q₁ hq₁ :=
      (K0Unital.classOf_diagSum_zero_right (N + N) (diagSum q₁ (0 : Mat N (Unitization ℂ A)))
        (isStarProjection_diagSum hq₁ isStarProjection_zero_mat)).trans
        (K0Unital.classOf_diagSum_zero_right N q₁ hq₁)
    rw [hP_eq, hQ_eq]
    have hsq₁ : mapMat N (unitizationScalarHom A) p₁ =
        diagSum (mapMat n (unitizationScalarHom A) p) (1 : Mat k (Unitization ℂ A)) := by
      rw [diagSum_mapMat]; simp [map_one]
    have hq₁_eq : K0Unital.classOf q₁ hq₁ =
        K0Unital.classOf (diagSum (mapMat n (unitizationScalarHom A) p) (1 : Mat k (Unitization ℂ A)))
          (isStarProjection_diagSum (isStarProjection_map (mapMat n (unitizationScalarHom A)) hp)
            isStarProjection_one_mat) := by
      congr 1
    rw [hq₁_eq, K0Unital.classOf_diagSum p hp (1 : Mat k (Unitization ℂ A)) isStarProjection_one_mat,
      K0Unital.classOf_diagSum (mapMat n (unitizationScalarHom A) p)
        (isStarProjection_map (mapMat n (unitizationScalarHom A)) hp)
        (1 : Mat k (Unitization ℂ A)) isStarProjection_one_mat]
    abel
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    change K0Unital.map (Unitization.starMap ψ) (K0Unital.map (Unitization.starMap φ) y.1) = 0
    have hc := congrFun (congrArg DFunLike.coe
      (K0Unital.map_comp (Unitization.starMap ψ) (Unitization.starMap φ))) y.1
    rw [show K0Unital.map (Unitization.starMap ψ) (K0Unital.map (Unitization.starMap φ) y.1) =
      K0Unital.map ((Unitization.starMap ψ).comp (Unitization.starMap φ)) y.1 from hc.symm]
    have hcomp : ψ.comp φ = 0 := by
      ext a
      exact hex.apply_apply_eq_zero a
    have hmap : Unitization.starMap (ψ.comp φ) =
        (unitizationInlHom B).comp (unitizationProjHom I) := by
      apply StarAlgHom.ext; intro x
      cases x using Unitization.ind with
      | inl_add_inr c a =>
        simp [map_add,           Unitization.algebraMap_eq_inl, hcomp]
    rw [← Unitization.starMap_comp, hmap, K0Unital.map_comp]
    change K0Unital.map (unitizationInlHom B) (K0Unital.map (unitizationProjHom I) y.1) = 0
    rw [y.2, map_zero]

/-- **Split-exactness of `K₀`** (injectivity of `K₀(φ)` for a split short exact sequence
`0 → I → A → B → 0` of C*-algebras). -/
theorem map_injective_of_splitExact {I A B : Type*}
    [NonUnitalRing I] [StarRing I] [Module ℂ I] [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [StarModule ℂ I]
    [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
    {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B} {s : B →⋆ₙₐ[ℂ] A}
    (hφ : Function.Injective φ) (hex : Function.Exact φ ψ)
    (hs : ψ.comp s = NonUnitalStarAlgHom.id ℂ B) :
    Function.Injective (map φ) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨n, p, hp, rfl⟩ := exists_eq_classOfSubScalar y
  have h0 : (map φ (classOfSubScalar p hp)).1 = 0 := congrArg Subtype.val hy
  rw [map_classOfSubScalar] at h0
  have heq : K0Unital.classOf (mapMat n (Unitization.starMap φ) p)
      (isStarProjection_map (mapMat n (Unitization.starMap φ)) hp) =
      K0Unital.classOf (mapMat n (unitizationScalarHom A) (mapMat n (Unitization.starMap φ) p))
        (isStarProjection_map (mapMat n (unitizationScalarHom A))
          (isStarProjection_map (mapMat n (Unitization.starMap φ)) hp)) :=
    sub_eq_zero.mp h0
  obtain ⟨k, hk⟩ := (K0Unital.classOf_eq_iff_exists_add_one
    (isStarProjection_map (mapMat n (Unitization.starMap φ)) hp)
    (isStarProjection_map (mapMat n (unitizationScalarHom A))
      (isStarProjection_map (mapMat n (Unitization.starMap φ)) hp))).mp heq
  let N := n + k
  let P : Mat N (Unitization ℂ I) := diagSum p (1 : Mat k (Unitization ℂ I))
  let Q : Mat N (Unitization ℂ I) := mapMat N (unitizationScalarHom I) P
  have hP : IsStarProjection P := isStarProjection_diagSum hp isStarProjection_one_mat
  have hQ : IsStarProjection Q := isStarProjection_map (mapMat N (unitizationScalarHom I)) hP
  obtain ⟨v, hv1, hv2⟩ := hk
  have hφP : diagSum (mapMat n (Unitization.starMap φ) p) (1 : Mat k (Unitization ℂ A)) =
      mapMat N (Unitization.starMap φ) P := by
    rw [diagSum_mapMat]; simp [map_one]
  have hφQ : diagSum (mapMat n (unitizationScalarHom A) (mapMat n (Unitization.starMap φ) p))
      (1 : Mat k (Unitization ℂ A)) = mapMat N (Unitization.starMap φ) Q := by
    have hc : mapMat N (Unitization.starMap φ) Q =
        mapMat N (unitizationScalarHom A) (mapMat N (Unitization.starMap φ) P) :=
      Matrix.ext fun i j =>
        (congrFun (congrArg DFunLike.coe (unitizationScalarHom_comp_starMap I φ)) (P i j)).symm
    rw [hc, diagSum_mapMat, diagSum_mapMat]; simp [map_one]
  change vᴴ * v = diagSum (mapMat n (Unitization.starMap φ) p) (1 : Mat k (Unitization ℂ A)) at hv1
  change v * vᴴ = diagSum (mapMat n (unitizationScalarHom A) (mapMat n (Unitization.starMap φ) p))
    (1 : Mat k (Unitization ℂ A)) at hv2
  rw [hφP] at hv1
  rw [hφQ] at hv2
  let σ : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ A :=
    (Unitization.starMap s).comp (Unitization.starMap ψ)
  have hψφP : mapMat N (Unitization.starMap ψ) (mapMat N (Unitization.starMap φ) P) =
      mapMat N (unitizationInlHom B) (mapMat N (unitizationProjHom I) P) :=
    Matrix.ext fun i j => by
      change Unitization.starMap ψ (Unitization.starMap φ (P i j)) = Unitization.inl (P i j).fst
      cases hval : P i j using Unitization.ind with
      | inl_add_inr c a =>
        simp [map_add, Unitization.algebraMap_eq_inl, hex.apply_apply_eq_zero a]
  have hψφQ : mapMat N (Unitization.starMap ψ) (mapMat N (Unitization.starMap φ) Q) =
      mapMat N (unitizationInlHom B) (mapMat N (unitizationProjHom I) P) :=
    Matrix.ext fun i j => by
      change Unitization.starMap ψ (Unitization.starMap φ (Unitization.inl (P i j).fst)) =
        Unitization.inl (P i j).fst
      simp [Unitization.algebraMap_eq_inl]
  have hσ_φQ : mapMat N σ (mapMat N (Unitization.starMap φ) Q) =
      mapMat N (Unitization.starMap φ) Q :=
    Matrix.ext fun i j => by
      change σ (Unitization.starMap φ (Unitization.inl (P i j).fst)) =
        Unitization.starMap φ (Unitization.inl (P i j).fst)
      simp [σ, Unitization.algebraMap_eq_inl]
  let w : Mat N (Unitization ℂ A) := mapMat N σ v
  have hw1 : wᴴ * w = mapMat N (Unitization.starMap φ) Q := by
    change star (mapMat N σ v) * mapMat N σ v = _
    rw [← map_star, ← map_mul, show star v * v = vᴴ * v from rfl, hv1]
    refine Matrix.ext fun i j => ?_
    have h := congrFun (congrFun hψφP i) j
    have h2 := congrFun (congrFun hψφQ i) j
    have heq : mapMat N (Unitization.starMap ψ) (mapMat N (Unitization.starMap φ) P) i j =
        mapMat N (Unitization.starMap ψ) (mapMat N (Unitization.starMap φ) Q) i j := h.trans h2.symm
    change Unitization.starMap s (Unitization.starMap ψ (mapMat N (Unitization.starMap φ) P i j)) =
      mapMat N (Unitization.starMap φ) Q i j
    rw [show Unitization.starMap ψ (mapMat N (Unitization.starMap φ) P i j) =
      Unitization.starMap ψ (mapMat N (Unitization.starMap φ) Q i j) from heq]
    exact congrFun (congrFun hσ_φQ i) j
  have hw2 : w * wᴴ = mapMat N (Unitization.starMap φ) Q := by
    change mapMat N σ v * star (mapMat N σ v) = _
    rw [← map_star, ← map_mul, show v * star v = v * vᴴ from rfl, hv2, hσ_φQ]
  let v' : Mat N (Unitization ℂ A) := wᴴ * v
  have hv'1 : v'ᴴ * v' = mapMat N (Unitization.starMap φ) P := by
    have h1 : v'ᴴ * v' = vᴴ * (w * wᴴ) * v := by
      simp only [v', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
    rw [h1, hw2, ← hv2]
    calc vᴴ * (v * vᴴ) * v = (vᴴ * v) * (vᴴ * v) := by simp only [mul_assoc]
      _ = mapMat N (Unitization.starMap φ) P * mapMat N (Unitization.starMap φ) P := by rw [hv1]
      _ = mapMat N (Unitization.starMap φ) P := by
        rw [← map_mul, hP.isIdempotentElem.eq]
  have hv'2 : v' * v'ᴴ = mapMat N (Unitization.starMap φ) Q := by
    have h1 : v' * v'ᴴ = wᴴ * (v * vᴴ) * w := by
      simp only [v', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
    calc v' * v'ᴴ = wᴴ * (v * vᴴ) * w := h1
      _ = wᴴ * mapMat N (Unitization.starMap φ) Q * w := by rw [hv2]
      _ = wᴴ * (w * wᴴ) * w := by rw [hw2]
      _ = (wᴴ * w) * (wᴴ * w) := by simp only [mul_assoc]
      _ = mapMat N (Unitization.starMap φ) Q * mapMat N (Unitization.starMap φ) Q := by rw [hw1]
      _ = mapMat N (Unitization.starMap φ) Q := by
        rw [← map_mul, hQ.isIdempotentElem.eq]
  have hψv' : mapMat N (Unitization.starMap ψ) v' =
      mapMat N (unitizationScalarHom B) (mapMat N (Unitization.starMap ψ) v') := by
    have hψσ : (Unitization.starMap ψ).comp σ = Unitization.starMap ψ := by
      change (Unitization.starMap ψ).comp
        ((Unitization.starMap s).comp (Unitization.starMap ψ)) = Unitization.starMap ψ
      rw [← StarAlgHom.comp_assoc, ← Unitization.starMap_comp, hs, Unitization.starMap_id,
        StarAlgHom.id_comp]
    have hψv'_eq : mapMat N (Unitization.starMap ψ) v' =
        mapMat N (unitizationInlHom B) (mapMat N (unitizationProjHom I) P) := by
      change mapMat N (Unitization.starMap ψ) (star (mapMat N σ v) * v) = _
      rw [map_mul, map_star]
      have hψw : mapMat N (Unitization.starMap ψ) (mapMat N σ v) =
          mapMat N (Unitization.starMap ψ) v :=
        Matrix.ext fun i j => congrFun (congrArg DFunLike.coe hψσ) (v i j)
      rw [hψw, ← map_star, ← map_mul, show star v * v = vᴴ * v from rfl, hv1, hψφP]
    rw [hψv'_eq]
    exact Matrix.ext fun i j => by simp
  obtain ⟨v₀, hv₀⟩ := lift_mat_of_exact hex v' hψv'
  have hφM_inj : Function.Injective (mapMat N (Unitization.starMap φ)) :=
    fun _ _ hXY => Matrix.ext fun i j =>
      Unitization.starMap_injective hφ (congrFun (congrFun hXY i) j)
  have hmv : MvNEq P Q := ⟨v₀,
    hφM_inj (by
      change mapMat N (Unitization.starMap φ) (star v₀ * v₀) = _
      rw [map_mul, map_star, hv₀]; exact hv'1),
    hφM_inj (by
      change mapMat N (Unitization.starMap φ) (v₀ * star v₀) = _
      rw [map_mul, map_star, hv₀]; exact hv'2)⟩
  have hPQ : K0Unital.classOf P hP = K0Unital.classOf Q hQ :=
    congrArg K0Unital.of (Quotient.sound (ProjZeroEq.of_mvNEq hP hQ hmv))
  apply Subtype.ext
  change K0Unital.classOf p hp - K0Unital.classOf (mapMat n (unitizationScalarHom I) p) _ = 0
  have hQ_eq : Q = diagSum (mapMat n (unitizationScalarHom I) p) (1 : Mat k (Unitization ℂ I)) := by
    change mapMat (n + k) (unitizationScalarHom I) (diagSum p 1) = _
    rw [diagSum_mapMat, map_one]
  have hadd : K0Unital.classOf p hp + K0Unital.classOf (1 : Mat k (Unitization ℂ I))
      isStarProjection_one_mat =
      K0Unital.classOf (mapMat n (unitizationScalarHom I) p)
        (isStarProjection_map (mapMat n (unitizationScalarHom I)) hp) +
      K0Unital.classOf (1 : Mat k (Unitization ℂ I)) isStarProjection_one_mat := by
    rw [← K0Unital.classOf_diagSum p hp (1 : Mat k (Unitization ℂ I)) isStarProjection_one_mat,
      ← K0Unital.classOf_diagSum (mapMat n (unitizationScalarHom I) p)
        (isStarProjection_map (mapMat n (unitizationScalarHom I)) hp)
        (1 : Mat k (Unitization ℂ I)) isStarProjection_one_mat]
    exact hPQ.trans (by congr 1)
  exact sub_eq_zero.mpr (add_right_cancel hadd)

/-- **Split-exactness isomorphism for `K₀`**: a split short exact sequence
`0 → I → A → B → 0` of C*-algebras gives `K0 A ≃+ K0 I × K0 B`. -/
noncomputable def splitExactEquiv {I A B : Type*}
    [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B} {s : B →⋆ₙₐ[ℂ] A}
    (hφ : Function.Injective φ) (hψ : Function.Surjective ψ)
    (hex : Function.Exact φ ψ)
    (hs : ψ.comp s = NonUnitalStarAlgHom.id ℂ B) :
    K0 A ≃+ K0 I × K0 B :=
  let hφ_inj := map_injective_of_splitExact hφ hex hs
  let hex_K0 := halfExact hφ hψ hex
  have hψs : ∀ z : K0 B, map ψ (map s z) = z := fun z => by
    have := congrFun (congrArg DFunLike.coe (map_comp ψ s)) z
    change map ψ (map s z) = z
    rw [show map ψ (map s z) = map (ψ.comp s) z from this.symm, hs, map_id]; rfl
  let projFun : K0 A → K0 I := fun x =>
    Classical.choose ((hex_K0 (x - map s (map ψ x))).mp (by rw [map_sub, hψs, sub_self]))
  have hφ_projFun : ∀ x : K0 A, map φ (projFun x) = x - map s (map ψ x) := fun x =>
    Classical.choose_spec ((hex_K0 (x - map s (map ψ x))).mp (by rw [map_sub, hψs, sub_self]))
  let projI : K0 A →+ K0 I :=
    { toFun := projFun
      map_zero' := hφ_inj (by rw [hφ_projFun]; simp)
      map_add' := fun x y => hφ_inj (by
        rw [hφ_projFun, map_add (map φ), hφ_projFun, hφ_projFun, map_add, map_add]; abel) }
  have hφ_projI : ∀ x : K0 A, map φ (projI x) = x - map s (map ψ x) := hφ_projFun
  AddMonoidHom.toAddEquiv (projI.prod (map ψ)) ((map φ).coprod (map s))
    (by
      ext x
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.prod_apply, AddMonoidHom.coprod_apply,
        AddMonoidHom.id_apply, hφ_projI]
      abel_nf)
    (by
      apply AddMonoidHom.ext
      rintro ⟨y, z⟩
      apply Prod.ext
      · apply hφ_inj
        change map φ (projI (map φ y + map s z)) = map φ y
        rw [hφ_projI, map_add, (hex_K0 (map φ y)).mpr ⟨y, rfl⟩, hψs, zero_add]; abel_nf
      · change map ψ (map φ y + map s z) = z
        rw [map_add, (hex_K0 (map φ y)).mpr ⟨y, rfl⟩, hψs, zero_add])

end Exactness

end K0

end TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory
