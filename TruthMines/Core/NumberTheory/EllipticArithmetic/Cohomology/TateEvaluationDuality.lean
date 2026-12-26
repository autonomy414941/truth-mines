/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.GroupEvaluationDuality
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic

/-! Evaluation duality for every degree of the actual norm-connected Tate
complex (Brown, *Cohomology of Groups*, VI §7). The two finite bar complexes
are paired by evaluation; the connecting norm is self-adjoint for the
contragredient action. Injectivity of the rational circle gives character duality on all
the resulting homology groups, with nondegeneracy in both arguments. -/

@[expose] public noncomputable section

open CategoryTheory Opposite HomologicalComplex groupCohomology groupHomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] [Fintype G] (A : Rep ℤ G)

-- Since the index set of each finite-group bar term is finite, the bar
-- chains and cochains at a fixed degree have the same underlying tuples.
def barChainFunctionIso (n : ℕ) :
    (inhomogeneousChains A).X n ≅ (inhomogeneousCochains A).X n :=
  (Finsupp.addEquivFunOnFinite.toIntLinearEquiv
    (modM := ((inhomogeneousChains A).X n).isModule)
    (modM₂ := ((inhomogeneousCochains A).X n).isModule)).toModuleIso

/-- The finite-support chains of the dual representation evaluate on the
ordinary cochains, by the same coordinatewise pairing as ordinary bar
evaluation. -/
def finiteBarEvaluation (n : ℕ) :
    ((inhomogeneousChains (rationalCircleCharacterRep A)).X n : Type) ≃ₗ[ℤ]
      (rationalCircleDualFunctor.obj (op ((inhomogeneousCochains A).X n)) : Type) :=
  ((barChainFunctionIso (rationalCircleCharacterRep A) n).toLinearEquiv.trans
    (ordinaryBarEvaluation A n)).trans
      (rationalCircleDualFunctor.mapIso (barChainFunctionIso A n).op.symm).toLinearEquiv

theorem finiteBarEvaluation_single (n : ℕ)
    (g : Fin n → G) (χ : rationalCircleCharacterRep A)
    (f : (inhomogeneousCochains A).X n) :
    (finiteBarEvaluation A n (Finsupp.single g χ)).hom f =
      characterValue A χ (f g) := by
  classical
  change Finsupp.liftAddHom (fun t => (characterValue A (Finsupp.single g χ t)).toAddMonoidHom)
    (Finsupp.equivFunOnFinite.symm f) = _
  rw [Finsupp.liftAddHom_apply, Finsupp.sum_fintype _ _ (fun _ => map_zero _)]
  rw [Finset.sum_eq_single g]
  · rw [Finsupp.single_eq_same]
    rfl
  · intro t ht hne
    rw [Finsupp.single_eq_of_ne hne]
    rfl
  · simp

/-- Evaluation as an additive pairing in both variables on the
finite direct-sum and direct-product terms. -/
def finiteBarPair (n : ℕ) :
    ((inhomogeneousChains (rationalCircleCharacterRep A)).X n : Type) →+
      CharacterModule ((inhomogeneousCochains A).X n) :=
  (rationalCircleDualCharacterEquiv ((inhomogeneousCochains A).X n)).toAddMonoidHom.comp
    (finiteBarEvaluation A n).toAddMonoidHom

def ordinaryBarPair (n : ℕ) :
    ((inhomogeneousCochains (rationalCircleCharacterRep A)).X n : Type) →+
      CharacterModule ((inhomogeneousChains A).X n) :=
  (rationalCircleDualCharacterEquiv ((inhomogeneousChains A).X n)).toAddMonoidHom.comp
    (ordinaryBarEvaluation A n).toAddMonoidHom

theorem finiteBarPair_single (n : ℕ)
    (g : Fin n → G) (χ : rationalCircleCharacterRep A)
    (f : (inhomogeneousCochains A).X n) :
    finiteBarPair A n (Finsupp.single g χ) f = characterValue A χ (f g) :=
  finiteBarEvaluation_single A n g χ f

omit [Fintype G] in
theorem ordinaryBarPair_single (n : ℕ)
    (f : (inhomogeneousCochains (rationalCircleCharacterRep A)).X n)
    (g : Fin n → G) (a : A) :
    ordinaryBarPair A n f (Finsupp.single g a) = characterValue A (f g) a :=
  ordinaryBarEvaluation_single A n f g a

omit [Fintype G] in
/-- The action on characters is the actual inverse-action evaluation
rule for the internal Hom. -/
theorem characterValue_action (g : G) (χ : rationalCircleCharacterRep A) (a : A) :
    characterValue A ((rationalCircleCharacterRep A).ρ g χ) a =
      characterValue A χ (A.ρ g⁻¹ a) := rfl

/-- On the other half of the norm-glued bar complex, the cochain
differentials are adjoint to the chain differentials with dual
coefficients. -/
theorem finiteBarEvaluation_adjoint (n : ℕ)
    (z : (inhomogeneousChains (rationalCircleCharacterRep A)).X (n+1))
    (f : (inhomogeneousCochains A).X n) :
    (finiteBarEvaluation A n
      ((inhomogeneousChains (rationalCircleCharacterRep A)).d (n+1) n z)).hom f =
      (finiteBarEvaluation A (n+1) z).hom ((inhomogeneousCochains A).d n (n+1) f) := by
  classical
  change finiteBarPair A n ((inhomogeneousChains (rationalCircleCharacterRep A)).d (n+1) n z) f =
    finiteBarPair A (n+1) z ((inhomogeneousCochains A).d n (n+1) f)
  induction z using Finsupp.induction_linear with
  | zero => simp; rfl
  | add z₁ z₂ h₁ h₂ =>
    rw [map_add,map_add,map_add]
    exact congrArg₂ (·+·) h₁ h₂
  | single g χ =>
    rw [inhomogeneousChains.d_def, inhomogeneousChains.d_single,
      map_add, map_sum]
    change finiteBarPair A n _ f + (∑ j : Fin (n+1), finiteBarPair A n _) f = _
    rw [AddMonoidHom.finsetSum_apply, finiteBarPair_single, finiteBarPair_single]
    have hd :
        ((inhomogeneousCochains A).d n (n+1) f) g =
          A.ρ (g 0) (f fun i => g i.succ) + ∑ j : Fin (n+1),
            A.hV2.smul ((-1 : ℤ)^((j : ℕ)+1)) (f (Fin.contractNth j (·*·) g)) := by
      rw [inhomogeneousCochains.d_def]
      rfl
    rw [hd, map_add, map_sum]
    congr 1
    · rw [characterValue_action, inv_inv]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [int_smul_eq_zsmul A.hV2]
      let r : ℤ := (-1 : ℤ)^((j : ℕ)+1)
      let y := Finsupp.single (Fin.contractNth j (·*·) g) χ
      have hs : (Finsupp.module (Fin n → G) (rationalCircleCharacterRep A)).smul r y =
          r • y := int_smul_eq_zsmul _ _ _
      change finiteBarPair A n ((Finsupp.module (Fin n → G) (rationalCircleCharacterRep A)).smul r y) f = _
      rw [hs]
      rw [(finiteBarPair A n).map_zsmul]
      change r • finiteBarPair A n (Finsupp.single (Fin.contractNth j (·*·) g) χ) f =
        (characterValue A χ).toAddMonoidHom
          (r • f (Fin.contractNth j (·*·) g))
      rw [finiteBarPair_single, map_zsmul]
      rfl

/-- The norm is adjoint to the dual norm at the splice of the two bar
complexes. Inversion permutes the finite group, which exactly matches
the inverse in the contragredient action. -/
theorem tateNormEvaluation_adjoint
    (z : (inhomogeneousChains A).X 0)
    (w : (inhomogeneousChains (rationalCircleCharacterRep A)).X 0) :
    (ordinaryBarEvaluation A 0 ((rationalCircleCharacterRep A).tateNorm w)).hom z =
      (finiteBarEvaluation A 0 w).hom (A.tateNorm z) := by
  classical
  change ordinaryBarPair A 0 ((rationalCircleCharacterRep A).tateNorm w) z =
    finiteBarPair A 0 w (A.tateNorm z)
  induction w using Finsupp.induction_linear with
  | zero => simp; rfl
  | add w₁ w₂ hw₁ hw₂ =>
    rw [map_add, map_add, map_add]
    exact congrArg₂ (·+·) hw₁ hw₂
  | single g χ =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
    | single h a =>
      rw [ordinaryBarPair_single, finiteBarPair_single]
      have hn (B : Rep ℤ G) (i j : Fin 0 → G) (b : B) :
          B.tateNorm (Finsupp.single i b) j = B.ρ.norm b := by
        rw [Rep.tateNorm_eq]
        change ((Finsupp.single i b).sum fun _ c => fun _ : Fin 0 → G => B.ρ.norm c) j = _
        rw [Finsupp.sum_single_index]
        funext k
        exact map_zero B.ρ.norm
      rw [hn, hn]
      let e : (rationalCircleCharacterRep A : Type) →+ CharacterModule A :=
        (@rationalCircleLinearCharacterEquiv A A.hV1 A.hV2).toAddMonoidHom
      change e ((∑ k : G, (rationalCircleCharacterRep A).ρ k) χ) a =
        e χ ((∑ k : G, A.ρ k) a)
      rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum, AddMonoidHom.finsetSum_apply, map_sum]
      exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun k => characterValue_action A k χ a)

/-- The order-reversing degree reflection of the norm-glued complex. -/
def tateEvaluationReflect : ℤ → ℤ
  | .ofNat n => .negSucc n
  | .negSucc n => .ofNat n

theorem tateEvaluationReflect_eq (i : ℤ) : tateEvaluationReflect i = -i-1 := by
  cases i with
  | ofNat n =>
    simp [tateEvaluationReflect, Int.negSucc_eq]
    omega
  | negSucc n => simp [tateEvaluationReflect, Int.negSucc_eq]

/-- Degreewise evaluation on the actual Tate terms, including both
halves across the norm. -/
def tateBarEvaluation (i : ℤ) :
    ((tateComplex (rationalCircleCharacterRep A)).X (tateEvaluationReflect i) : Type) ≃ₗ[ℤ]
      (rationalCircleDualFunctor.obj (op ((tateComplex A).X i)) : Type) :=
  match i with
  | .ofNat n => finiteBarEvaluation A n
  | .negSucc n => ordinaryBarEvaluation A n

theorem tateBarEvaluation_adjoint (i j : ℤ) (h : i+1=j)
    (w : (tateComplex (rationalCircleCharacterRep A)).X (tateEvaluationReflect j))
    (z : (tateComplex A).X i) :
    (tateBarEvaluation A i
      ((tateComplex (rationalCircleCharacterRep A)).d
        (tateEvaluationReflect j) (tateEvaluationReflect i) w)).hom z =
      (tateBarEvaluation A j w).hom ((tateComplex A).d i j z) := by
  subst j
  cases i with
  | ofNat n =>
    exact finiteBarEvaluation_adjoint A n w z
  | negSucc n =>
    cases n with
    | zero => exact tateNormEvaluation_adjoint A z w
    | succ n => exact ordinaryBarEvaluation_adjoint A n w z

/-- The adjacent Tate differentials at reflected degrees are precisely
the actual opposite short complex followed by the character functor. -/
def tateEvaluationShortIso (n : ℤ) :
    (tateComplex (rationalCircleCharacterRep A)).sc'
      (tateEvaluationReflect (n+1)) (tateEvaluationReflect n)
      (tateEvaluationReflect (n-1)) ≅
    (((tateComplex A).sc' (n-1) n (n+1)).op.map rationalCircleDualFunctor) :=
  ShortComplex.isoMk (tateBarEvaluation A (n+1)).toModuleIso
    (tateBarEvaluation A n).toModuleIso (tateBarEvaluation A (n-1)).toModuleIso
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact (tateBarEvaluation_adjoint A n (n+1) rfl w z).symm)
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact (tateBarEvaluation_adjoint A (n-1) n (by omega) w z).symm)

/-- All-integer Tate evaluation duality on Mathlib's actual norm-connected
Tate complex, for an arbitrary finite group and arbitrary integral
representation. In particular no positive-degree restriction or
finiteness condition on A is needed. -/
def tateGroupEvaluationDualityReflected (n : ℤ) :
    (tateCohomology (rationalCircleCharacterRep A) (tateEvaluationReflect n) : Type) ≃ₗ[ℤ]
      CharacterModule (tateCohomology A n) := by
  let S := (tateComplex A).sc' (n-1) n (n+1)
  let E := (tateComplex (rationalCircleCharacterRep A)).homologyIsoSc'
    (tateEvaluationReflect (n+1)) (tateEvaluationReflect n)
    (tateEvaluationReflect (n-1))
    (by rw [CochainComplex.prev]; simp only [tateEvaluationReflect_eq]; omega)
    (by rw [CochainComplex.next]; simp only [tateEvaluationReflect_eq]; omega)
  let E' := (tateComplex A).homologyIsoSc' (n-1) n (n+1)
    (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)
  exact (E ≪≫ ShortComplex.homologyMapIso (tateEvaluationShortIso A n) ≪≫
    rationalCircleDualHomologyIso S ≪≫
    rationalCircleDualFunctor.mapIso E'.op).toLinearEquiv.trans
      (rationalCircleDualCharacterEquiv (tateCohomology A n))

/-- Tate evaluation duality in the usual integer notation. -/
def tateGroupEvaluationDuality (n : ℤ) :
    (tateCohomology (rationalCircleCharacterRep A) (-n-1) : Type) ≃ₗ[ℤ]
      CharacterModule (tateCohomology A n) :=
  cast (congrArg (fun k : ℤ =>
    (tateCohomology (rationalCircleCharacterRep A) k : Type) ≃ₗ[ℤ]
      CharacterModule (tateCohomology A n)) (tateEvaluationReflect_eq n))
    (tateGroupEvaluationDualityReflected A n)

/-- The two degree notations identify the exact same evaluation map. -/
theorem tateGroupEvaluationDuality_reflected_apply (n : ℤ)
    (x : tateCohomology (rationalCircleCharacterRep A) (tateEvaluationReflect n))
    (z : tateCohomology A n) :
    tateGroupEvaluationDuality A n
      (cast (congrArg (fun k : ℤ => (tateCohomology (rationalCircleCharacterRep A) k : Type))
        (tateEvaluationReflect_eq n)) x) z =
    tateGroupEvaluationDualityReflected A n x z := by
  have hcast {i j : ℤ} (h : i = j)
      (e : (tateCohomology (rationalCircleCharacterRep A) i : Type) ≃ₗ[ℤ]
        CharacterModule (tateCohomology A n))
      (x : tateCohomology (rationalCircleCharacterRep A) i) :
      (cast (congrArg (fun k : ℤ =>
        (tateCohomology (rationalCircleCharacterRep A) k : Type) ≃ₗ[ℤ]
          CharacterModule (tateCohomology A n)) h) e)
        (cast (congrArg (fun k : ℤ => (tateCohomology (rationalCircleCharacterRep A) k : Type)) h) x) z
        = e x z := by
    subst j
    rfl
  exact hcast (tateEvaluationReflect_eq n) (tateGroupEvaluationDualityReflected A n) x

/-- The Tate evaluation duality on the classes of two actual Tate cocycles,
including the two degrees at the norm splice. -/
theorem tateGroupEvaluationDualityReflected_classes (n : ℤ)
    (x : (tateComplex (rationalCircleCharacterRep A)).cycles (tateEvaluationReflect n))
    (z : (tateComplex A).cycles n) :
    tateGroupEvaluationDualityReflected A n
      ((tateComplex (rationalCircleCharacterRep A)).homologyπ (tateEvaluationReflect n) x)
      ((tateComplex A).homologyπ n z) =
    (tateBarEvaluation A n
      ((tateComplex (rationalCircleCharacterRep A)).iCycles (tateEvaluationReflect n) x)).hom
      ((tateComplex A).iCycles n z) := by
  let K := tateComplex A
  let L := tateComplex (rationalCircleCharacterRep A)
  let S := K.sc' (n-1) n (n+1)
  let T := L.sc' (tateEvaluationReflect (n+1)) (tateEvaluationReflect n)
    (tateEvaluationReflect (n-1))
  let hi : (ComplexShape.up ℤ).prev (tateEvaluationReflect n) = tateEvaluationReflect (n+1) := by
    rw [CochainComplex.prev]
    simp only [tateEvaluationReflect_eq]
    omega
  let hk : (ComplexShape.up ℤ).next (tateEvaluationReflect n) = tateEvaluationReflect (n-1) := by
    rw [CochainComplex.next]
    simp only [tateEvaluationReflect_eq]
    omega
  let E := L.homologyIsoSc' _ _ _ hi hk
  let E' := K.homologyIsoSc' _ _ _ (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)
  let x' : T.cycles := (L.cyclesIsoSc' _ _ _ hi hk).hom x
  let z' : S.cycles := (K.cyclesIsoSc' _ _ _ (CochainComplex.prev ℤ n)
    (CochainComplex.next ℤ n)).hom z
  have hx : E.hom (L.homologyπ (tateEvaluationReflect n) x) = T.homologyπ x' :=
    congrArg (fun f => f x) (L.π_homologyIsoSc'_hom _ _ _ hi hk)
  have hz : E'.hom (K.homologyπ n z) = S.homologyπ z' :=
    congrArg (fun f => f z) (K.π_homologyIsoSc'_hom _ _ _ (CochainComplex.prev ℤ n)
      (CochainComplex.next ℤ n))
  have hix : T.iCycles x' = L.iCycles (tateEvaluationReflect n) x :=
    congrArg (fun f => f x) (L.cyclesIsoSc'_hom_iCycles _ _ _ hi hk)
  have hiz : S.iCycles z' = K.iCycles n z :=
    congrArg (fun f => f z) (K.cyclesIsoSc'_hom_iCycles _ _ _ (CochainComplex.prev ℤ n)
      (CochainComplex.next ℤ n))
  change ((ShortComplex.homologyMapIso (tateEvaluationShortIso A n) ≪≫
    rationalCircleDualHomologyIso S).hom (E.hom (L.homologyπ (tateEvaluationReflect n) x))).hom
    (E'.hom (K.homologyπ n z)) = _
  rw [hx, hz]
  exact (shortComplexCharacterEvaluation S T (tateEvaluationShortIso A n) x' z').trans (by
    change (tateBarEvaluation A n (T.iCycles x')).hom (S.iCycles z') = _
    rw [hix,hiz])

/-- The usual degree -n-1 equivalence satisfies the cycle-evaluation
formula via the equality of the two degree notations. -/
theorem tateGroupEvaluationDuality_classes (n : ℤ)
    (x : (tateComplex (rationalCircleCharacterRep A)).cycles (tateEvaluationReflect n))
    (z : (tateComplex A).cycles n) :
    tateGroupEvaluationDuality A n
      (cast (congrArg (fun k : ℤ => (tateCohomology (rationalCircleCharacterRep A) k : Type))
        (tateEvaluationReflect_eq n))
        ((tateComplex (rationalCircleCharacterRep A)).homologyπ (tateEvaluationReflect n) x))
      ((tateComplex A).homologyπ n z) =
    (tateBarEvaluation A n
      ((tateComplex (rationalCircleCharacterRep A)).iCycles (tateEvaluationReflect n) x)).hom
      ((tateComplex A).iCycles n z) := by
  rw [tateGroupEvaluationDuality_reflected_apply, tateGroupEvaluationDualityReflected_classes]

theorem tateGroupEvaluationDuality_left_nondegenerate (n : ℤ)
    (x : tateCohomology (rationalCircleCharacterRep A) (-n-1))
    (h : ∀ z : tateCohomology A n, tateGroupEvaluationDuality A n x z = 0) : x = 0 := by
  apply (tateGroupEvaluationDuality A n).injective
  rw [map_zero]
  ext z
  change _ = 0
  exact h z

theorem tateGroupEvaluationDuality_right_nondegenerate (n : ℤ)
    (z : tateCohomology A n)
    (h : ∀ x : tateCohomology (rationalCircleCharacterRep A) (-n-1),
      tateGroupEvaluationDuality A n x z = 0) : z = 0 := by
  apply CharacterModule.eq_zero_of_character_apply
  intro c
  obtain ⟨x, rfl⟩ := (tateGroupEvaluationDuality A n).surjective c
  exact h x

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
