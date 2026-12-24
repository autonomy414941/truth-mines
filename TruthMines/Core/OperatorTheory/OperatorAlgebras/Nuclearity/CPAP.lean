module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Hom
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarGNS.CompletePositivity
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarGNS.Representation
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarGNS.States
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarGNS.Stinespring

/-!
# Completely positive maps and the completely positive approximation property (CPAP)

This module builds directly on Mathlib's `CompletelyPositiveMap` (`A →CP B`), `CStarMatrix`, and
`TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarGNS` (`States`, `CompletePositivity`,
`Stinespring`, `Representation`) to develop:

- Order reflection for injective unital `*`-homomorphisms (`starAlgHom_map_nonneg_iff_of_injective`)
  and the universal-GNS positivity criterion for completely positive maps between arbitrary unital
  C*-algebras (`cpOfUniversalKernel`).
- Basic algebra of `CompletelyPositiveMap`: identity (`cpId`), composition (`cpComp`), addition
  (`cpAdd`), nonnegative real scaling (`cpSMul`), zero (`cpZero`), embedding of `*`-homomorphisms
  (`cpOfStarAlgHom`), rank-one maps (`cpRankOne`), conjugation (`cpConj`), and pointwise-norm limits
  (`cpOfTendsto`).
- Automatic boundedness `‖φ a‖ ≤ ‖φ 1‖ * ‖a‖` for arbitrary unital C*-algebra codomains
  (`cpNorm_apply_le_norm_one_mul`), via `universalGNSRep` and Stinespring's bound.
- Completely positive contractive (`IsCPC`) and unital completely positive (`IsUCP`) predicates,
  with `isCPC_iff_norm_one_le_one` and `isCPC_iff_map_one_le_one`.
- Nested matrix `*`-isomorphism (`cstarMatrixNestedEquiv`) and matrix amplification
  (`cpMapMatrix k φ : CStarMatrix (Fin k) (Fin k) A →CP CStarMatrix (Fin k) (Fin k) B`),
  preserving `IsCPC` and `IsUCP`.
- Matrix diagonal vector states (`diagState`, `normTraceState`).
- The completely positive approximation property (`HasCPAP`) and its unital version (`HasUCPAP`)
  for unital C*-algebras, together with their unconditional equivalence `hasCPAP_iff_hasUCPAP`.

## References

* M.-D. Choi and E. G. Effros, *Nuclear C*-algebras and the approximation property*, Amer. J. Math.
  100 (1978), 61–79.
* N. P. Brown and N. Ozawa, *C*-Algebras and Finite-Dimensional Approximations*, Grad. Stud. Math.
  88, AMS, 2008, Sections 1.5, 2.2, and 2.3 (Proposition 2.2.1, Definition 2.3.1, Remark 2.3.2).
* B. Blackadar, *Operator Algebras*, Encyclopaedia Math. Sci. 122, Springer, 2006, Section IV.3.1.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped BigOperators ComplexOrder InnerProductSpace CStarAlgebra

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.Nuclearity

section OrderAndUniversal

/-- An injective unital `*`-homomorphism between unital C*-algebras reflects and preserves
nonnegativity. -/
theorem starAlgHom_map_nonneg_iff_of_injective
    {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (π : A →⋆ₐ[ℂ] B) (hπ : Function.Injective π) {a : A} :
    0 ≤ π a ↔ 0 ≤ a := by
  constructor
  · intro h
    have hsa_B : IsSelfAdjoint (π a) := IsSelfAdjoint.of_nonneg h
    have hsa_A : IsSelfAdjoint a := by
      rw [IsSelfAdjoint]
      exact hπ (by simpa [map_star] using hsa_B.star_eq)
    rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) a hsa_A]
    have hspec : spectrum ℝ (π a) = spectrum ℝ a :=
      hsa_A.map_spectrum_real π hπ (map_continuous π)
    rw [← hspec]
    exact (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) (π a) hsa_B).mp h
  · exact map_nonneg π

/-- Lift a unital `*`-homomorphism between unital C*-algebras to `CStarMatrix (Fin k)`. -/
def cstarMatrixMapStarAlgHom (k : ℕ)
    {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (π : A →⋆ₐ[ℂ] B) :
    CStarMatrix (Fin k) (Fin k) A →⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) B where
  toFun M := M.map π
  map_one' := by
    ext i j
    simp only [CStarMatrix.map_apply, CStarMatrix.one_apply]
    split_ifs <;> simp
  map_mul' M N := by
    ext i j
    simp [CStarMatrix.mul_apply, map_sum, map_mul]
  map_zero' := by ext i j; simp
  map_add' M N := by ext i j; simp
  commutes' c := by
    ext i j
    simp only [CStarMatrix.map_apply, CStarMatrix.algebraMap_apply]
    split_ifs
    · exact AlgHom.commutes π.toAlgHom c
    · simp [map_zero]
  map_star' M := by
    ext i j
    simp [CStarMatrix.star_apply, map_star]

@[simp]
theorem cstarMatrixMapStarAlgHom_apply (k : ℕ)
    {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (π : A →⋆ₐ[ℂ] B) (M : CStarMatrix (Fin k) (Fin k) A) (i j : Fin k) :
    cstarMatrixMapStarAlgHom k π M i j = π (M i j) := rfl

/-- An injective unital `*`-representation `π : B →⋆ₐ[ℂ] (H →L[ℂ] H)` detects matrix positivity. -/
theorem cstarMatrix_nonneg_iff_of_injective_rep (k : ℕ)
    {B H : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π)
    (M : CStarMatrix (Fin k) (Fin k) B) :
    0 ≤ M ↔ ∀ v : Fin k → H, 0 ≤ ∑ i : Fin k, ∑ j : Fin k, ⟪v i, π (M i j) (v j)⟫_ℂ := by
  let πk : CStarMatrix (Fin k) (Fin k) B →⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H) :=
    { toFun := fun N => N.map π
      map_one' := by
        ext i j
        simp only [CStarMatrix.map_apply, CStarMatrix.one_apply]
        split_ifs <;> simp
      map_mul' := fun N₁ N₂ => by
        ext i j; simp [CStarMatrix.mul_apply, map_sum, map_mul]
      map_zero' := by ext i j; simp
      map_add' := fun N₁ N₂ => by ext i j; simp
      commutes' := fun c => by
        ext i j
        simp only [CStarMatrix.map_apply, CStarMatrix.algebraMap_apply]
        split_ifs
        · rw [show π (algebraMap ℂ B c) = algebraMap ℂ (H →L[ℂ] H) c from
            AlgHom.commutes π.toAlgHom c]
        · simp [map_zero]
      map_star' := fun N => by
        ext i j
        simp only [CStarMatrix.map_apply, CStarMatrix.star_apply, map_star] }
  have hinj : Function.Injective πk := by
    intro M₁ M₂ h
    ext i j
    exact hπ (congr_arg (fun N => N i j) h)
  rw [← starAlgHom_map_nonneg_iff_of_injective πk hinj]
  exact cstarMatrix_clm_nonneg_iff (πk M)

/-- Construct a `CompletelyPositiveMap` into an arbitrary unital C*-algebra `B` from the
Stinespring positivity kernel composed with `universalGNSRep B`. -/
def cpOfUniversalKernel
    {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →ₗ[ℂ] B)
    (hker : ∀ (k : ℕ) (a : Fin k → A) (v : Fin k → UniversalGNSSpace B),
      0 ≤ ∑ i : Fin k, ∑ j : Fin k, ⟪v i, universalGNSRep B (φ (star (a i) * a j)) (v j)⟫_ℂ) :
    A →CP B where
  toLinearMap := φ
  map_cstarMatrix_nonneg' k M hM := by
    rw [cstarMatrix_nonneg_iff_of_injective_rep k (universalGNSRep B) injective_universalGNSRep]
    have hcp : IsCompletelyPositive ((universalGNSRep B).toLinearMap.comp φ) :=
      (isCompletelyPositive_iff_sum_inner_nonneg _).mpr hker
    exact (cstarMatrix_clm_nonneg_iff _).mp (hcp k M hM)

/-- Scalar multiplication representation `ℂ →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ)`. -/
def complexToCLMStarAlgHom : ℂ →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) where
  toFun z := z • ContinuousLinearMap.id ℂ ℂ
  map_one' := by ext; simp
  map_mul' z w := by ext; simp
  map_zero' := by ext; simp
  map_add' z w := by ext; simp
  commutes' z := by ext; simp
  map_star' z := by
    refine (ContinuousLinearMap.eq_adjoint_iff
      (star z • ContinuousLinearMap.id ℂ ℂ) (z • ContinuousLinearMap.id ℂ ℂ)).mpr ?_
    intro x y
    simp [RCLike.inner_apply]
    ring

/-- Positivity characterization for complex matrices in `CStarMatrix (Fin k) (Fin k) ℂ`. -/
theorem cstarMatrix_complex_nonneg_iff {k : ℕ} (M : CStarMatrix (Fin k) (Fin k) ℂ) :
    0 ≤ M ↔ ∀ z : Fin k → ℂ, 0 ≤ ∑ i : Fin k, ∑ j : Fin k, star (z i) * M i j * z j := by
  have hinj : Function.Injective complexToCLMStarAlgHom := by
    intro w₁ w₂ h
    have := congr_arg (fun T : ℂ →L[ℂ] ℂ => T 1) h
    simpa [complexToCLMStarAlgHom] using this
  rw [cstarMatrix_nonneg_iff_of_injective_rep k complexToCLMStarAlgHom hinj]
  refine forall_congr' fun z => ?_
  have heq : ∑ i : Fin k, ∑ j : Fin k, ⟪z i, complexToCLMStarAlgHom (M i j) (z j)⟫_ℂ =
      ∑ i : Fin k, ∑ j : Fin k, star (z i) * M i j * z j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [complexToCLMStarAlgHom, RCLike.inner_apply]
    ring
  rw [heq]

/-- Compose a `CompletelyPositiveMap` with a unital `*`-representation into bounded Hilbert-space
operators. -/
def cpCompRep {A B H : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (φ : A →CP B) : A →CP (H →L[ℂ] H) where
  toLinearMap := π.toLinearMap.comp φ.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have hmap : M.map (π.toLinearMap.comp φ.toLinearMap) = (M.map φ.toLinearMap).map π := by
      ext i j; rfl
    rw [hmap]
    exact NonUnitalStarAlgHomClass.instCompletelyPositiveMapClass.map_cstarMatrix_nonneg'
      π k (M.map φ.toLinearMap) (φ.map_cstarMatrix_nonneg' k M hM)

@[simp]
theorem cpCompRep_apply {A B H : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (φ : A →CP B) (a : A) :
    cpCompRep π φ a = π (φ a) := rfl

end OrderAndUniversal

section BasicCP

variable {A B C : Type*}
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- The identity completely positive map on a C*-algebra. -/
def cpId (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : A →CP A where
  toLinearMap := LinearMap.id
  map_cstarMatrix_nonneg' _ M hM := by simpa [CStarMatrix.map_id'] using hM

@[simp]
theorem cpId_apply (a : A) : cpId A a = a := rfl

/-- Composition of completely positive maps. -/
def cpComp (ψ : B →CP C) (φ : A →CP B) : A →CP C where
  toLinearMap := ψ.toLinearMap.comp φ.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have h : M.map (ψ.toLinearMap.comp φ.toLinearMap) = (M.map φ.toLinearMap).map ψ.toLinearMap := by
      ext i j; rfl
    rw [h]
    exact ψ.map_cstarMatrix_nonneg' k (M.map φ.toLinearMap) (φ.map_cstarMatrix_nonneg' k M hM)

@[simp]
theorem cpComp_apply (ψ : B →CP C) (φ : A →CP B) (a : A) :
    cpComp ψ φ a = ψ (φ a) := rfl

/-- The zero completely positive map. -/
def cpZero (A B : Type*)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] : A →CP B where
  toLinearMap := 0
  map_cstarMatrix_nonneg' k M _ := by
    have h : M.map (0 : A →ₗ[ℂ] B) = 0 := by ext i j; rfl
    rw [h]

@[simp]
theorem cpZero_apply (a : A) : cpZero A B a = 0 := rfl

/-- Sum of two completely positive maps. -/
def cpAdd (φ ψ : A →CP B) : A →CP B where
  toLinearMap := φ.toLinearMap + ψ.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have h : M.map (φ.toLinearMap + ψ.toLinearMap) = M.map φ.toLinearMap + M.map ψ.toLinearMap := by
      ext i j; rfl
    rw [h]
    exact add_nonneg (φ.map_cstarMatrix_nonneg' k M hM) (ψ.map_cstarMatrix_nonneg' k M hM)

@[simp]
theorem cpAdd_apply (φ ψ : A →CP B) (a : A) :
    cpAdd φ ψ a = φ a + ψ a := rfl

/-- Nonnegative real scalar multiple of a completely positive map. -/
def cpSMul (r : ℝ) (hr : 0 ≤ r) (φ : A →CP B) : A →CP B where
  toLinearMap := (r : ℂ) • φ.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have h : M.map ((r : ℂ) • φ.toLinearMap) = (r : ℂ) • M.map φ.toLinearMap := by
      ext i j; rfl
    rw [h]
    exact smul_nonneg (Complex.zero_le_real.mpr hr) (φ.map_cstarMatrix_nonneg' k M hM)

@[simp]
theorem cpSMul_apply (r : ℝ) (hr : 0 ≤ r) (φ : A →CP B) (a : A) :
    cpSMul r hr φ a = (r : ℂ) • φ a := rfl

/-- View a unital `*`-homomorphism as a `CompletelyPositiveMap`, reusing Mathlib's
`NonUnitalStarAlgHomClass.instCompletelyPositiveMapClass`. -/
def cpOfStarAlgHom (π : A →⋆ₐ[ℂ] B) : A →CP B :=
  CompletelyPositiveMapClass.toCompletelyPositiveLinearMap π

@[simp]
theorem cpOfStarAlgHom_apply (π : A →⋆ₐ[ℂ] B) (a : A) :
    cpOfStarAlgHom π a = π a := rfl

private theorem inner_rep_star_mul {B H : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (c : B) (x y : H) :
    ⟪x, π (star c * c) y⟫_ℂ = ⟪π c x, π c y⟫_ℂ := by
  rw [map_mul π, map_star π, ContinuousLinearMap.star_eq_adjoint,
    mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]

private theorem inner_rep_conj {B H : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (c b : B) (x y : H) :
    ⟪x, π (star c * b * c) y⟫_ℂ = ⟪π c x, π b (π c y)⟫_ℂ := by
  rw [map_mul π, map_mul π, map_star π, ContinuousLinearMap.star_eq_adjoint,
    mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right]

/-- Rank-one completely positive map `a ↦ f a • b` for a positive linear functional `f` and
`0 ≤ b`. -/
def cpRankOne (f : A →ₚ[ℂ] ℂ) {b : B} (hb : 0 ≤ b) : A →CP B :=
  let φlin : A →ₗ[ℂ] B :=
    { toFun := fun a => f a • b
      map_add' := fun a₁ a₂ => by simp [add_smul]
      map_smul' := fun c a => by simp [mul_smul] }
  cpOfUniversalKernel φlin fun k a v => by
      obtain ⟨c, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb
      let w : Fin k → UniversalGNSSpace B := fun i => universalGNSRep B c (v i)
      let G : CStarMatrix (Fin k) (Fin k) ℂ := CStarMatrix.ofMatrix fun i j => ⟪w i, w j⟫_ℂ
      have hG : 0 ≤ G := by
        rw [cstarMatrix_complex_nonneg_iff]
        intro z
        have hsum : ∑ i : Fin k, ∑ j : Fin k, star (z i) * G i j * z j =
            ⟪∑ i : Fin k, z i • w i, ∑ j : Fin k, z j • w j⟫_ℂ := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          change starRingEnd ℂ (z i) * ⟪w i, w j⟫_ℂ * z j = ⟪z i • w i, z j • w j⟫_ℂ
          rw [inner_smul_left, inner_smul_right]
          ring
        rw [hsum, inner_self_eq_norm_sq_to_K,
          show ((RCLike.ofReal ‖∑ i : Fin k, z i • w i‖ : ℂ) ^ 2) =
            ((‖∑ i : Fin k, z i • w i‖ ^ 2 : ℝ) : ℂ) by
              rw [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]]
        exact Complex.zero_le_real.mpr (sq_nonneg _)
      have hcl : G ∈ AddSubmonoid.closure
          (Set.range fun R : CStarMatrix (Fin k) (Fin k) ℂ => star R * R) :=
        StarOrderedRing.nonneg_iff.mp hG
      have hsum_nonneg : ∀ N : CStarMatrix (Fin k) (Fin k) ℂ,
          N ∈ AddSubmonoid.closure
            (Set.range fun R : CStarMatrix (Fin k) (Fin k) ℂ => star R * R) →
          0 ≤ ∑ i : Fin k, ∑ j : Fin k, f (star (a i) * a j) * N i j := by
        intro N hN
        induction hN using AddSubmonoid.closure_induction with
        | mem _ hmem =>
          obtain ⟨R, rfl⟩ := hmem
          have hrew : ∑ i : Fin k, ∑ j : Fin k, f (star (a i) * a j) * (star R * R) i j =
              ∑ l : Fin k,
                f (star (∑ i : Fin k, R l i • a i) * (∑ j : Fin k, R l j • a j)) := by
            have hent : ∀ i j : Fin k,
                (star R * R) i j = ∑ l : Fin k, star (R l i) * R l j := fun i j => by
              rw [CStarMatrix.mul_apply]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [CStarMatrix.star_apply]
            have hterm_l : ∀ l : Fin k,
                f (star (∑ i : Fin k, R l i • a i) * (∑ j : Fin k, R l j • a j)) =
                ∑ i : Fin k, ∑ j : Fin k,
                  f (star (a i) * a j) * (star (R l i) * R l j) := fun l => by
              rw [star_sum, Finset.sum_mul, map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, map_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, smul_eq_mul,
                mul_comm]
            calc ∑ i : Fin k, ∑ j : Fin k, f (star (a i) * a j) * (star R * R) i j
                = ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
                  f (star (a i) * a j) * (star (R l i) * R l j) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                    rw [hent i j, Finset.mul_sum]
              _ = ∑ i : Fin k, ∑ l : Fin k, ∑ j : Fin k,
                  f (star (a i) * a j) * (star (R l i) * R l j) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ l : Fin k, ∑ i : Fin k, ∑ j : Fin k,
                  f (star (a i) * a j) * (star (R l i) * R l j) := Finset.sum_comm
              _ = ∑ l : Fin k,
                  f (star (∑ i : Fin k, R l i • a i) * (∑ j : Fin k, R l j • a j)) :=
                  Finset.sum_congr rfl fun l _ => (hterm_l l).symm
          rw [hrew]
          exact Finset.sum_nonneg fun l _ => map_star_mul_self_nonneg f _
        | zero => simp
        | add X Y _ _ hX hY =>
          have hadd : ∑ i : Fin k, ∑ j : Fin k, f (star (a i) * a j) * (X + Y) i j =
              (∑ i : Fin k, ∑ j : Fin k, f (star (a i) * a j) * X i j) +
              (∑ i : Fin k, ∑ j : Fin k, f (star (a i) * a j) * Y i j) := by
            simp only [CStarMatrix.add_apply, mul_add, Finset.sum_add_distrib]
          rw [hadd]
          exact add_nonneg hX hY
      have hterm : ∑ i : Fin k, ∑ j : Fin k,
          ⟪v i, universalGNSRep B (φlin (star (a i) * a j)) (v j)⟫_ℂ =
          ∑ i : Fin k, ∑ j : Fin k, f (star (a i) * a j) * G i j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change ⟪v i, universalGNSRep B (f (star (a i) * a j) • (star c * c)) (v j)⟫_ℂ =
          f (star (a i) * a j) * ⟪w i, w j⟫_ℂ
        rw [map_smul (universalGNSRep B), smul_apply, inner_smul_right,
          inner_rep_star_mul (universalGNSRep B) c (v i) (v j)]
      rw [hterm]
      exact hsum_nonneg G hcl

@[simp]
theorem cpRankOne_apply (f : A →ₚ[ℂ] ℂ) {b : B} (hb : 0 ≤ b) (a : A) :
    cpRankOne f hb a = f a • b := rfl

/-- Two-sided conjugation `a ↦ star c * φ a * c` preserves complete positivity. -/
def cpConj (c : B) (φ : A →CP B) : A →CP B :=
  let φlin : A →ₗ[ℂ] B :=
    { toFun := fun a => star c * φ a * c
      map_add' := fun a₁ a₂ => by simp [mul_add, add_mul]
      map_smul' := fun r a => by simp }
  cpOfUniversalKernel φlin fun k a v => by
    have hker := cpMap_sum_inner_nonneg (cpCompRep (universalGNSRep B) φ) k a
      (fun i => universalGNSRep B c (v i))
    have heq : ∑ i : Fin k, ∑ j : Fin k,
        ⟪v i, universalGNSRep B (φlin (star (a i) * a j)) (v j)⟫_ℂ =
        ∑ i : Fin k, ∑ j : Fin k,
        ⟪universalGNSRep B c (v i),
          cpCompRep (universalGNSRep B) φ (star (a i) * a j) (universalGNSRep B c (v j))⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change ⟪v i, universalGNSRep B (star c * φ (star (a i) * a j) * c) (v j)⟫_ℂ = _
      exact inner_rep_conj (universalGNSRep B) c (φ (star (a i) * a j)) (v i) (v j)
    rw [heq]
    exact hker

@[simp]
theorem cpConj_apply (c : B) (φ : A →CP B) (a : A) :
    cpConj c φ a = star c * φ a * c := rfl

/-- Automatic boundedness of completely positive maps between arbitrary unital C*-algebras:
`‖φ a‖ ≤ ‖φ 1‖ * ‖a‖`, proved via `universalGNSRep` and Stinespring's bound. -/
theorem cpNorm_apply_le_norm_one_mul (φ : A →CP B) (a : A) :
    ‖φ a‖ ≤ ‖φ 1‖ * ‖a‖ := by
  have h := cpMap_norm_apply_le_norm_one_mul (cpCompRep (universalGNSRep B) φ) a
  simpa [cpCompRep_apply, norm_universalGNSRep] using h

theorem cpMap_map_one_nonneg (φ : A →CP B) : 0 ≤ φ 1 := by
  simpa [map_zero] using map_nonneg φ (zero_le_one : (0 : A) ≤ 1)

/-- A completely positive map `φ : A →CP B` is **contractive** (CPC) if `‖φ a‖ ≤ ‖a‖` for all
`a : A`. -/
def IsCPC (φ : A →CP B) : Prop := ∀ a : A, ‖φ a‖ ≤ ‖a‖

/-- A completely positive map `φ : A →CP B` is **unital** (UCP) if `φ 1 = 1`. -/
def IsUCP (φ : A →CP B) : Prop := φ 1 = 1

theorem isCPC_iff_norm_one_le_one (φ : A →CP B) : IsCPC φ ↔ ‖φ 1‖ ≤ 1 := by
  constructor
  · intro h
    refine (h 1).trans ?_
    rcases subsingleton_or_nontrivial A with _ | _
    · rw [Subsingleton.elim (1 : A) 0, norm_zero]; norm_num
    · exact norm_one.le
  · intro h a
    calc ‖φ a‖ ≤ ‖φ 1‖ * ‖a‖ := cpNorm_apply_le_norm_one_mul φ a
      _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right h (norm_nonneg a)
      _ = ‖a‖ := one_mul _

theorem isCPC_iff_map_one_le_one (φ : A →CP B) : IsCPC φ ↔ φ 1 ≤ 1 := by
  rw [isCPC_iff_norm_one_le_one]
  exact CStarAlgebra.norm_le_one_iff_of_nonneg (φ 1) (cpMap_map_one_nonneg φ)

theorem IsUCP.isCPC {φ : A →CP B} (h : IsUCP φ) : IsCPC φ :=
  (isCPC_iff_map_one_le_one φ).mpr (by rw [h])

theorem IsCPC.id : IsCPC (cpId A) := fun _ => le_rfl
theorem IsUCP.id : IsUCP (cpId A) := rfl

theorem IsCPC.zero : IsCPC (cpZero A B) := fun a => by simp [norm_nonneg]

theorem IsCPC.comp {ψ : B →CP C} {φ : A →CP B} (hψ : IsCPC ψ) (hφ : IsCPC φ) :
    IsCPC (cpComp ψ φ) := fun a => (hψ (φ a)).trans (hφ a)

theorem IsUCP.comp {ψ : B →CP C} {φ : A →CP B} (hψ : IsUCP ψ) (hφ : IsUCP φ) :
    IsUCP (cpComp ψ φ) := by
  change ψ (φ 1) = 1
  rw [hφ, hψ]

theorem IsCPC.ofStarAlgHom (π : A →⋆ₐ[ℂ] B) : IsCPC (cpOfStarAlgHom π) :=
  fun a => NonUnitalStarAlgHom.norm_apply_le π a

theorem IsUCP.ofStarAlgHom (π : A →⋆ₐ[ℂ] B) : IsUCP (cpOfStarAlgHom π) := map_one π

/-- A pointwise-norm limit of completely positive maps is completely positive. -/
def cpOfTendsto {φ : ℕ → A →CP B} {f : A → B}
    (htend : ∀ a : A, Tendsto (fun m => φ m a) atTop (𝓝 (f a))) :
    A →CP B :=
  cpOfUniversalKernel
    { toFun := f
      map_add' := fun a b => by
        have h1 : Tendsto (fun m => φ m (a + b)) atTop (𝓝 (f (a + b))) := htend (a + b)
        have h2 : Tendsto (fun m => φ m a + φ m b) atTop (𝓝 (f a + f b)) :=
          (htend a).add (htend b)
        exact tendsto_nhds_unique h1 (by simpa [map_add] using h2)
      map_smul' := fun c a => by
        have h1 : Tendsto (fun m => φ m (c • a)) atTop (𝓝 (f (c • a))) := htend (c • a)
        have h2 : Tendsto (fun m => c • φ m a) atTop (𝓝 (c • f a)) :=
          (htend a).const_smul c
        exact tendsto_nhds_unique h1 (by simpa [map_smul] using h2) }
    fun k a v => by
      have ht : Tendsto
          (fun m => ∑ i : Fin k, ∑ j : Fin k,
            ⟪v i, universalGNSRep B (φ m (star (a i) * a j)) (v j)⟫_ℂ)
          atTop
          (𝓝 (∑ i : Fin k, ∑ j : Fin k,
            ⟪v i, universalGNSRep B (f (star (a i) * a j)) (v j)⟫_ℂ)) := by
        refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
        have hev : Tendsto (fun m => universalGNSRep B (φ m (star (a i) * a j)) (v j))
            atTop (𝓝 (universalGNSRep B (f (star (a i) * a j)) (v j))) :=
          ((ContinuousLinearMap.apply ℂ (UniversalGNSSpace B) (v j)).continuous.comp
            (map_continuous (universalGNSRep B))).continuousAt.tendsto.comp (htend _)
        exact tendsto_const_nhds.inner hev
      have hge : ∀ m, 0 ≤ ∑ i : Fin k, ∑ j : Fin k,
          ⟪v i, universalGNSRep B (φ m (star (a i) * a j)) (v j)⟫_ℂ := fun m =>
        cpMap_sum_inner_nonneg (cpCompRep (universalGNSRep B) (φ m)) k a v
      have hre : 0 ≤ (∑ i : Fin k, ∑ j : Fin k,
          ⟪v i, universalGNSRep B (f (star (a i) * a j)) (v j)⟫_ℂ).re :=
        ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
          (Eventually.of_forall fun m => (Complex.nonneg_iff.mp (hge m)).1)
      have him : (∑ i : Fin k, ∑ j : Fin k,
          ⟪v i, universalGNSRep B (f (star (a i) * a j)) (v j)⟫_ℂ).im = 0 :=
        tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp ht)
          (tendsto_const_nhds.congr fun m => (Complex.nonneg_iff.mp (hge m)).2)
      exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

@[simp]
theorem cpOfTendsto_apply {φ : ℕ → A →CP B} {f : A → B}
    (htend : ∀ a : A, Tendsto (fun m => φ m a) atTop (𝓝 (f a))) (a : A) :
    cpOfTendsto htend a = f a := rfl

end BasicCP

section MatrixAPI

/-- Unital `*`-algebra isomorphism identifying `m × m` matrices over `k × k` matrices over `A` with
`(m × k) × (m × k)` matrices over `A`. -/
def cstarMatrixNestedEquiv (m k : ℕ) (A : Type*)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    CStarMatrix (Fin m) (Fin m) (CStarMatrix (Fin k) (Fin k) A) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin m × Fin k) (Fin m × Fin k) A where
  toFun M := CStarMatrix.ofMatrix fun p q => M p.1 q.1 p.2 q.2
  invFun N := CStarMatrix.ofMatrix fun i j => CStarMatrix.ofMatrix fun r s => N (i, r) (j, s)
  left_inv M := by ext i j r s; rfl
  right_inv N := by ext ⟨i, r⟩ ⟨j, s⟩; rfl
  map_mul' M N := by
    refine CStarMatrix.ext fun ⟨i, r⟩ ⟨j, s⟩ => ?_
    have hlhs : (CStarMatrix.ofMatrix fun p q : Fin m × Fin k => (M * N) p.1 q.1 p.2 q.2)
        (i, r) (j, s) = ∑ l : Fin m, ∑ t : Fin k, M i l r t * N l j t s := by
      have h1 : (CStarMatrix.ofMatrixRingEquiv (n := Fin k) (A := A)).symm
            (∑ l : Fin m, M i l * N l j) =
          ∑ l : Fin m, (CStarMatrix.ofMatrixRingEquiv (n := Fin k) (A := A)).symm
            (M i l * N l j) := map_sum _ _ _
      have h2 := congr_fun (congr_fun h1 r) s
      rw [Matrix.sum_apply] at h2
      have hmul : (M * N) i j = ∑ l : Fin m, M i l * N l j := CStarMatrix.mul_apply
      change ((CStarMatrix.ofMatrixRingEquiv (n := Fin k) (A := A)).symm ((M * N) i j)) r s = _
      rw [hmul]
      exact h2.trans (Finset.sum_congr rfl fun l _ => CStarMatrix.mul_apply)
    have hrhs : ((CStarMatrix.ofMatrix fun p q : Fin m × Fin k => M p.1 q.1 p.2 q.2) *
        (CStarMatrix.ofMatrix fun p q : Fin m × Fin k => N p.1 q.1 p.2 q.2)) (i, r) (j, s) =
        ∑ l : Fin m, ∑ t : Fin k, M i l r t * N l j t s := by
      rw [CStarMatrix.mul_apply, Fintype.sum_prod_type]
      rfl
    exact hlhs.trans hrhs.symm
  map_add' M N := by ext ⟨i, r⟩ ⟨j, s⟩; rfl
  map_smul' c M := by ext ⟨i, r⟩ ⟨j, s⟩; rfl
  map_star' M := by ext ⟨i, r⟩ ⟨j, s⟩; rfl

/-- Matrix amplification `φ^{(k)} : M_k(A) →CP M_k(B)` of a completely positive map `φ : A →CP B`. -/
def cpMapMatrix (k : ℕ) {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →CP B) :
    CStarMatrix (Fin k) (Fin k) A →CP CStarMatrix (Fin k) (Fin k) B where
  toLinearMap := CStarMatrix.mapₗ φ.toLinearMap
  map_cstarMatrix_nonneg' m M hM := by
    have hM' : 0 ≤ cstarMatrixNestedEquiv m k A M := map_nonneg _ hM
    have hmap' : 0 ≤ (cstarMatrixNestedEquiv m k A M).map φ :=
      φ.map_cstarMatrix_nonneg (cstarMatrixNestedEquiv m k A M) hM'
    have heq : M.map (CStarMatrix.mapₗ φ.toLinearMap) =
        (cstarMatrixNestedEquiv m k B).symm ((cstarMatrixNestedEquiv m k A M).map φ) := by
      apply CStarMatrix.ext; intro i j
      apply CStarMatrix.ext; intro r s; rfl
    rw [heq]
    exact map_nonneg _ hmap'

@[simp]
theorem cpMapMatrix_apply (k : ℕ) {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →CP B) (M : CStarMatrix (Fin k) (Fin k) A) (i j : Fin k) :
    cpMapMatrix k φ M i j = φ (M i j) := rfl

theorem IsUCP.mapMatrix (k : ℕ) {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {φ : A →CP B} (hφ : IsUCP φ) : IsUCP (cpMapMatrix k φ) := by
  ext i j
  change φ ((1 : CStarMatrix (Fin k) (Fin k) A) i j) = (1 : CStarMatrix (Fin k) (Fin k) B) i j
  simp only [CStarMatrix.one_apply]
  split_ifs
  · exact hφ
  · exact map_zero φ

theorem IsCPC.mapMatrix (k : ℕ) {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {φ : A →CP B} (hφ : IsCPC φ) : IsCPC (cpMapMatrix k φ) := by
  rw [isCPC_iff_map_one_le_one] at hφ ⊢
  obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hφ)
  let D : CStarMatrix (Fin k) (Fin k) B := CStarMatrix.ofMatrix (Matrix.diagonal fun _ => c)
  have hdiff : (1 : CStarMatrix (Fin k) (Fin k) B) - cpMapMatrix k φ 1 = star D * D := by
    ext i j
    change (1 : CStarMatrix (Fin k) (Fin k) B) i j - φ ((1 : CStarMatrix (Fin k) (Fin k) A) i j) =
      ∑ l : Fin k, star (D l i) * D l j
    rw [CStarMatrix.one_apply, CStarMatrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, hc]
      rw [Finset.sum_eq_single i]
      · simp [D]
      · intro l _ hl; simp [D, hl]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [ite_eq_right hij, ite_eq_right hij, map_zero, sub_zero]
      refine (Finset.sum_eq_zero fun l _ => ?_).symm
      by_cases hli : l = i
      · subst hli; simp [D, hij]
      · simp [D, hli]
  rw [← sub_nonneg, hdiff]
  exact star_mul_self_nonneg D

/-- Reindexing isomorphism `CStarMatrix (Fin (m * k)) ≃⋆ₐ[ℂ] CStarMatrix (Fin m × Fin k)`. -/
def cstarMatrixProdEquiv (m k : ℕ) :
    CStarMatrix (Fin (m * k)) (Fin (m * k)) ℂ ≃⋆ₐ[ℂ]
      CStarMatrix (Fin m × Fin k) (Fin m × Fin k) ℂ :=
  CStarMatrix.reindexₐ ℂ ℂ finProdFinEquiv.symm

/-- Entrywise norm bound `‖M‖ ≤ ∑ i, ∑ j, ‖M i j‖` in `CStarMatrix`. -/
theorem cstarMatrix_norm_le_sum_norm {k : ℕ} {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (M : CStarMatrix (Fin k) (Fin k) A) :
    ‖M‖ ≤ ∑ i : Fin k, ∑ j : Fin k, ‖M i j‖ := by
  have heq : M = ∑ i : Fin k, ∑ j : Fin k, CStarMatrix.ofMatrix (Matrix.single i j (M i j)) := by
    have hmat : CStarMatrix.ofMatrix.symm M =
        ∑ i : Fin k, ∑ j : Fin k, Matrix.single i j (M i j) := by
      ext r s
      simp only [Matrix.sum_apply]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp [CStarMatrix.ofMatrix]; rfl
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ s) h
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ => by simp [hi]
      · intro h; exact absurd (Finset.mem_univ r) h
    have hlin := congr_arg (CStarMatrix.ofMatrixₗ (R := ℂ) (m := Fin k) (n := Fin k) (A := A)) hmat
    simp only [map_sum] at hlin
    exact hlin
  conv_lhs => rw [heq]
  calc ‖∑ i : Fin k, ∑ j : Fin k, CStarMatrix.ofMatrix (Matrix.single i j (M i j))‖
      ≤ ∑ i : Fin k, ‖∑ j : Fin k, CStarMatrix.ofMatrix (Matrix.single i j (M i j))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, ‖CStarMatrix.ofMatrix (Matrix.single i j (M i j))‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, ‖M i j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hle : ‖CStarMatrix.ofMatrix (Matrix.single i j (M i j))‖ ≤ (‖M i j‖₊ : NNReal) := by
          refine CStarMatrix.norm_le_of_forall_inner_le fun v w => ?_
          open CStarModule in
          have hinner :
              ⟪w, CStarMatrix.toCLM (CStarMatrix.ofMatrix (Matrix.single i j (M i j))) v⟫_A =
              (v i * M i j) * star (w j) := by
            rw [WithCStarModule.pi_inner]
            rw [Finset.sum_eq_single j]
            · rw [CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.equiv_symm_pi_apply,
                WithCStarModule.inner_def]
              congr 1
              simp only [CStarMatrix.ofMatrix_apply]
              rw [Finset.sum_eq_single i]
              · simp
              · intro r _ hr; simp [Matrix.single, hr.symm]
              · intro h; exact absurd (Finset.mem_univ i) h
            · intro s _ hs
              rw [CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.equiv_symm_pi_apply,
                WithCStarModule.inner_def]
              simp only [CStarMatrix.ofMatrix_apply]
              exact mul_eq_zero_of_left
                (Finset.sum_eq_zero fun r _ => by simp [Matrix.single, hs.symm]) _
            · intro h; exact absurd (Finset.mem_univ j) h
          open CStarModule in
          calc ‖⟪w, CStarMatrix.toCLM (CStarMatrix.ofMatrix (Matrix.single i j (M i j))) v⟫_A‖
              = ‖(v i * M i j) * star (w j)‖ := by rw [hinner]
            _ ≤ ‖v i * M i j‖ * ‖star (w j)‖ := norm_mul_le _ _
            _ ≤ (‖v i‖ * ‖M i j‖) * ‖w j‖ := by
                rw [norm_star]
                exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
            _ = ‖M i j‖ * ‖v i‖ * ‖w j‖ := by ring
            _ ≤ ‖M i j‖ * ‖v‖ * ‖w‖ := by
                have hv := WithCStarModule.norm_apply_le_norm v i
                have hw := WithCStarModule.norm_apply_le_norm w j
                gcongr
        exact hle

/-- Diagonal entry functional `M ↦ M i i` as a state on `CStarMatrix (Fin n) (Fin n) ℂ`. -/
def diagState {n : ℕ} (i : Fin n) : CStarMatrix (Fin n) (Fin n) ℂ →ₚ[ℂ] ℂ where
  toFun M := M i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  monotone' M N hMN := by
    change M i i ≤ N i i
    rw [← sub_nonneg]
    have h0 := (cstarMatrix_complex_nonneg_iff (N - M)).mp (sub_nonneg.mpr hMN)
      (Pi.single i (1 : ℂ))
    rw [Finset.sum_eq_single i] at h0
    · rw [Finset.sum_eq_single i] at h0
      · simpa [Pi.single_eq_same] using h0
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro r _ hr
      exact Finset.sum_eq_zero fun j _ => by simp [Pi.single_eq_of_ne hr]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem isState_diagState {n : ℕ} (i : Fin n) : IsState (diagState i) := by
  change (1 : CStarMatrix (Fin n) (Fin n) ℂ) i i = 1
  exact CStarMatrix.one_apply_eq i

/-- Normalized trace state `M ↦ (n + 1)⁻¹ ∑ i, M i i` on `CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ`. -/
def normTraceState (n : ℕ) : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₚ[ℂ] ℂ where
  toFun M := (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin (n + 1), M i i
  map_add' M N := by
    change (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin (n + 1), (M i i + N i i) = _
    rw [Finset.sum_add_distrib, mul_add]
  map_smul' c M := by
    change (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin (n + 1), (c * M i i) =
      c * ((((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin (n + 1), M i i)
    rw [← Finset.mul_sum, mul_left_comm]
  monotone' M N hMN := by
    change (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i, M i i ≤ (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i, N i i
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (diagState i).monotone' hMN) ?_
    exact Complex.zero_le_real.mpr (by positivity)

theorem isState_normTraceState (n : ℕ) : IsState (normTraceState n) := by
  change (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) *
    ∑ i : Fin (n + 1), (1 : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i i = 1
  simp only [CStarMatrix.one_apply_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hne : ((n + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Complex.ofReal_inv]
  push_cast at hne ⊢
  exact inv_mul_cancel₀ hne

end MatrixAPI

section CPAPDef

/-- A unital C*-algebra `A` has the **completely positive approximation property (CPAP)** if
for every finite subset `F ⊆ A` and every `ε > 0`, there exist `n : ℕ` and completely positive
contractive (CPC) maps `φ : A →CP M_n(ℂ)` and `ψ : M_n(ℂ) →CP A` such that
`‖ψ (φ a) - a‖ < ε` for all `a ∈ F`. -/
def HasCPAP (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∀ (F : Finset A) {ε : ℝ}, 0 < ε →
    ∃ (n : ℕ) (φ : A →CP CStarMatrix (Fin n) (Fin n) ℂ)
      (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A),
      IsCPC φ ∧ IsCPC ψ ∧ ∀ a ∈ F, ‖ψ (φ a) - a‖ < ε

/-- Unital variant of CPAP requiring both factoring maps to be unital completely positive (UCP). -/
def HasUCPAP (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∀ (F : Finset A) {ε : ℝ}, 0 < ε →
    ∃ (n : ℕ) (φ : A →CP CStarMatrix (Fin n) (Fin n) ℂ)
      (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A),
      IsUCP φ ∧ IsUCP ψ ∧ ∀ a ∈ F, ‖ψ (φ a) - a‖ < ε

theorem HasUCPAP.hasCPAP {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (h : HasUCPAP A) : HasCPAP A := fun F _ hε =>
  let ⟨n, φ, ψ, hφ, hψ, happ⟩ := h F hε
  ⟨n, φ, ψ, hφ.isCPC, hψ.isCPC, happ⟩

/-- **Equivalence of CPC and UCP approximation properties** (Brown–Ozawa Proposition 2.2.1 /
Remark 2.3.2): a unital C*-algebra satisfies `HasCPAP` if and only if it satisfies `HasUCPAP`. -/
theorem hasCPAP_iff_hasUCPAP {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    HasCPAP A ↔ HasUCPAP A := by
  classical
  refine ⟨?_, HasUCPAP.hasCPAP⟩
  intro hcp F ε hε
  have hsub0 : Subsingleton (CStarMatrix (Fin 0) (Fin 0) ℂ) :=
    ⟨fun M N => CStarMatrix.ext fun i _ => i.elim0⟩
  rcases subsingleton_or_nontrivial A with _ | _
  · refine ⟨0, cpZero _ _, cpZero _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, ?_⟩
    intro a _; rw [Subsingleton.elim (cpZero _ _ _ - a) 0, norm_zero]; exact hε
  obtain ⟨ω_clm, hω_mem⟩ := stateSet_nonempty (A := A)
  let ω : A →ₚ[ℂ] ℂ := toPositiveLinearMap hω_mem.1
  have hω1 : ω 1 = 1 := hω_mem.2
  have hω_norm : ∀ a : A, ‖ω a‖ ≤ ‖a‖ := fun a => by
    simpa [hω1] using norm_map_le_map_one_re_mul_norm ω a
  let B : ℝ := 1 + (F.sup fun a => ‖a‖₊ : NNReal)
  have hB_pos : 0 < B := by positivity
  have hB_ge : ∀ a ∈ F, ‖a‖ ≤ B := fun a ha => by
    have hle : (‖a‖₊ : ℝ) ≤ (F.sup fun x => ‖x‖₊ : NNReal) :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun x => ‖x‖₊) ha)
    change (‖a‖₊ : ℝ) ≤ 1 + (F.sup fun x => ‖x‖₊ : NNReal)
    linarith
  let δ : ℝ := min (ε / (4 * B)) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
  obtain ⟨n, φ, ψ, hφ_cpc, hψ_cpc, happ⟩ := hcp (insert 1 F) hδ_pos
  have h1_err : ‖(1 : A) - ψ (φ 1)‖ < δ := by
    rw [norm_sub_rev]
    exact happ 1 (Finset.mem_insert_self 1 F)
  by_cases hn : n = 0
  · subst hn
    have hφ1 : φ 1 = 0 := Subsingleton.elim _ _
    rw [hφ1, map_zero, sub_zero, norm_one] at h1_err
    have hδ_le_one : δ ≤ 1 := min_le_right _ _
    linarith
  · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hφ1_le : φ 1 ≤ 1 := (isCPC_iff_map_one_le_one φ).mp hφ_cpc
    have hψ1_le : ψ 1 ≤ 1 := (isCPC_iff_map_one_le_one ψ).mp hψ_cpc
    let φ' : A →CP CStarMatrix (Fin n) (Fin n) ℂ :=
      cpAdd φ (cpRankOne ω (sub_nonneg.mpr hφ1_le))
    have hφ'_ucp : IsUCP φ' := by
      change φ 1 + ω 1 • (1 - φ 1) = 1
      simp [hω1]
    let ψ' : CStarMatrix (Fin n) (Fin n) ℂ →CP A :=
      cpAdd ψ (cpRankOne (diagState i0) (sub_nonneg.mpr hψ1_le))
    have hψ'_ucp : IsUCP ψ' := by
      change ψ 1 + diagState i0 1 • (1 - ψ 1) = 1
      simp [(isState_diagState i0).map_one]
    have hdiff1 : ‖ψ (1 - φ 1)‖ ≤ ‖(1 : A) - ψ (φ 1)‖ := by
      refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_ (map_nonneg ψ (sub_nonneg.mpr hφ1_le))
      rw [map_sub]
      exact sub_le_sub_right hψ1_le (ψ (φ 1))
    have hdiff2 : ‖(1 : A) - ψ 1‖ ≤ ‖(1 : A) - ψ (φ 1)‖ := by
      refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_ (sub_nonneg.mpr hψ1_le)
      exact sub_le_sub_left (OrderHomClass.mono ψ hφ1_le) 1
    refine ⟨n, φ', ψ', hφ'_ucp, hψ'_ucp, fun a ha => ?_⟩
    have ha_err : ‖ψ (φ a) - a‖ < δ := happ a (Finset.mem_insert_of_mem ha)
    have ha_norm : ‖a‖ ≤ B := hB_ge a ha
    have hτ_norm : ‖diagState i0 (φ' a)‖ ≤ ‖a‖ := by
      have h1 := norm_map_le_map_one_re_mul_norm (diagState i0) (φ' a)
      rw [(isState_diagState i0).map_one, Complex.one_re, one_mul] at h1
      exact h1.trans (hφ'_ucp.isCPC a)
    have hdecomp : ψ' (φ' a) - a =
        (ψ (φ a) - a) + ω a • ψ (1 - φ 1) + diagState i0 (φ' a) • (1 - ψ 1) := by
      simp only [φ', ψ', cpAdd_apply, cpRankOne_apply, map_add, map_smul]
      module
    rw [hdecomp]
    calc ‖(ψ (φ a) - a) + ω a • ψ (1 - φ 1) + diagState i0 (φ' a) • (1 - ψ 1)‖
        ≤ ‖(ψ (φ a) - a) + ω a • ψ (1 - φ 1)‖ + ‖diagState i0 (φ' a) • (1 - ψ 1)‖ :=
          norm_add_le _ _
      _ ≤ ‖ψ (φ a) - a‖ + ‖ω a • ψ (1 - φ 1)‖ + ‖diagState i0 (φ' a) • (1 - ψ 1)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = ‖ψ (φ a) - a‖ + ‖ω a‖ * ‖ψ (1 - φ 1)‖ +
          ‖diagState i0 (φ' a)‖ * ‖(1 : A) - ψ 1‖ := by
          simp [norm_smul]
      _ ≤ δ + B * δ + B * δ := by
          have h1 : ‖ω a‖ * ‖ψ (1 - φ 1)‖ ≤ B * δ :=
            mul_le_mul ((hω_norm a).trans ha_norm) (hdiff1.trans h1_err.le)
              (norm_nonneg _) hB_pos.le
          have h2 : ‖diagState i0 (φ' a)‖ * ‖(1 : A) - ψ 1‖ ≤ B * δ :=
            mul_le_mul (hτ_norm.trans ha_norm) (hdiff2.trans h1_err.le)
              (norm_nonneg _) hB_pos.le
          linarith
      _ < ε := by
          have hB1 : 1 ≤ B := by
            have : (0 : ℝ) ≤ (F.sup fun x => ‖x‖₊ : NNReal) := NNReal.coe_nonneg _
            linarith
          have h3 : δ + B * δ + B * δ ≤ 3 * B * δ := by nlinarith
          have hδ_le : δ ≤ ε / (4 * B) := min_le_left _ _
          have h4 : 3 * B * δ ≤ 3 / 4 * ε := by
            calc 3 * B * δ ≤ 3 * B * (ε / (4 * B)) :=
                  mul_le_mul_of_nonneg_left hδ_le (by positivity)
              _ = 3 / 4 * ε := by field_simp
          linarith

end CPAPDef

end TruthMines.Core.OperatorTheory.OperatorAlgebras.Nuclearity
