module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Topology.PartitionOfUnity
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.Nuclearity.Arveson

/-!
# Examples and permanence properties of CPAP

This module establishes the fundamental examples and closure properties of the completely positive
approximation property (`HasCPAP` / `HasUCPAP`):

- **Finite-dimensional matrix algebras**: `hasUCPAP_matrix` and `hasCPAP_matrix`.
- **Isomorphism invariance**: `hasUCPAP_of_starAlgEquiv` and `hasCPAP_of_starAlgEquiv`.
- **CPC retracts and conditional expectations**: `hasCPAP_of_retract`, `hasUCPAP_of_retract`, and
  `hasCPAP_of_conditionalExpectation`.
- **Finite direct sums**: `hasCPAP_pi`, `hasUCPAP_pi`, `hasCPAP_prod`, `hasUCPAP_prod`, and
  `hasUCPAP_pi_matrix` (every finite direct sum of matrix algebras).
- **Commutative C*-algebras** (Brown–Ozawa Proposition 2.4.2): `hasUCPAP_continuousMap` for every
  compact Hausdorff space `X` (via `PartitionOfUnity.exists_isSubordinate`), and
  `hasUCPAP_of_commCStarAlgebra` for every unital commutative C*-algebra `A` (via Mathlib's
  `gelfandStarTransform`).
- **Matrix amplifications**: `hasCPAP_matrix_amplification` (`M_k(A)` inherits CPAP from `A`).
- **Directed unions / AF-type inductive limits**: `hasCPAP_of_dense_directed_union` (any unital
  C*-algebra containing a dense directed union of closed unital `*`-subalgebras with CPAP has
  CPAP), proved via `arveson_extension_matrix_of_subalgebra`.
- **Continuous function algebras `C(X, A)`**: `hasCPAP_continuousMap_of_hasCPAP` for compact
  Hausdorff `X` and `HasCPAP A`, via `PartitionOfUnity.exists_isSubordinate` and `hasCPAP_pi`.

## References

* N. P. Brown and N. Ozawa, *C*-Algebras and Finite-Dimensional Approximations*, Grad. Stud. Math.
  88, AMS, 2008, Sections 2.3 and 2.4 (Proposition 2.4.2).
* B. Blackadar, *Operator Algebras*, Encyclopaedia Math. Sci. 122, Springer, 2006, Section IV.3.1.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped BigOperators ComplexOrder CStarAlgebra

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.Nuclearity

section BasicPermanence

/-- Every finite-dimensional matrix algebra `M_n(ℂ)` satisfies `HasUCPAP`. -/
theorem hasUCPAP_matrix (n : ℕ) : HasUCPAP (CStarMatrix (Fin n) (Fin n) ℂ) :=
  fun _ _ hε => ⟨n, cpId _, cpId _, IsUCP.id, IsUCP.id, fun _ _ => by simpa using hε⟩

/-- Every finite-dimensional matrix algebra `M_n(ℂ)` satisfies `HasCPAP`. -/
theorem hasCPAP_matrix (n : ℕ) : HasCPAP (CStarMatrix (Fin n) (Fin n) ℂ) :=
  (hasUCPAP_matrix n).hasCPAP

/-- `HasUCPAP` transfers along any unital `*`-algebra isomorphism `A ≃⋆ₐ[ℂ] B`. -/
theorem hasUCPAP_of_starAlgEquiv {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) (hA : HasUCPAP A) : HasUCPAP B := by
  classical
  intro F ε hε
  obtain ⟨n, φ, ψ, hφ, hψ, happ⟩ := hA (F.image e.symm) hε
  refine ⟨n, cpComp φ (cpOfStarAlgHom e.symm.toStarAlgHom),
    cpComp (cpOfStarAlgHom e.toStarAlgHom) ψ,
    hφ.comp (IsUCP.ofStarAlgHom _), (IsUCP.ofStarAlgHom _).comp hψ, fun b hb => ?_⟩
  have hnorm : ‖e (ψ (φ (e.symm b))) - b‖ = ‖ψ (φ (e.symm b)) - e.symm b‖ := by
    have : e (ψ (φ (e.symm b))) - b = e (ψ (φ (e.symm b)) - e.symm b) := by
      rw [map_sub, e.apply_symm_apply]
    rw [this]
    exact NonUnitalStarAlgHom.norm_map e.toNonUnitalStarAlgHom e.injective _
  change ‖e (ψ (φ (e.symm b))) - b‖ < ε
  rw [hnorm]
  exact happ (e.symm b) (Finset.mem_image_of_mem e.symm hb)

/-- `HasCPAP` transfers along any unital `*`-algebra isomorphism `A ≃⋆ₐ[ℂ] B`. -/
theorem hasCPAP_of_starAlgEquiv {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) (hA : HasCPAP A) : HasCPAP B :=
  hasCPAP_iff_hasUCPAP.mpr (hasUCPAP_of_starAlgEquiv e (hasCPAP_iff_hasUCPAP.mp hA))

/-- `HasCPAP` passes to CPC retracts (`E ∘ ι = id`). -/
theorem hasCPAP_of_retract {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (ι : B →CP A) (E : A →CP B) (hι : IsCPC ι) (hE : IsCPC E)
    (hret : ∀ b : B, E (ι b) = b) (hA : HasCPAP A) : HasCPAP B := by
  classical
  intro F ε hε
  obtain ⟨n, φ, ψ, hφ, hψ, happ⟩ := hA (F.image ι) hε
  refine ⟨n, cpComp φ ι, cpComp E ψ, hφ.comp hι, hE.comp hψ, fun b hb => ?_⟩
  have heq : E (ψ (φ (ι b))) - b = E (ψ (φ (ι b)) - ι b) := by
    rw [map_sub, hret b]
  change ‖E (ψ (φ (ι b))) - b‖ < ε
  rw [heq]
  exact (hE _).trans_lt (happ (ι b) (Finset.mem_image_of_mem ι hb))

/-- `HasUCPAP` passes to UCP retracts (`E ∘ ι = id`). -/
theorem hasUCPAP_of_retract {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (ι : B →CP A) (E : A →CP B) (hι : IsUCP ι) (hE : IsUCP E)
    (hret : ∀ b : B, E (ι b) = b) (hA : HasUCPAP A) : HasUCPAP B := by
  classical
  intro F ε hε
  obtain ⟨n, φ, ψ, hφ, hψ, happ⟩ := hA (F.image ι) hε
  refine ⟨n, cpComp φ ι, cpComp E ψ, hφ.comp hι, hE.comp hψ, fun b hb => ?_⟩
  have heq : E (ψ (φ (ι b))) - b = E (ψ (φ (ι b)) - ι b) := by
    rw [map_sub, hret b]
  change ‖E (ψ (φ (ι b))) - b‖ < ε
  rw [heq]
  exact (hE.isCPC _).trans_lt (happ (ι b) (Finset.mem_image_of_mem ι hb))

/-- A closed unital `*`-subalgebra `B ⊆ A` admitting a CPC conditional expectation `E : A →CP B`
inherits `HasCPAP` from `A`. -/
theorem hasCPAP_of_conditionalExpectation {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] [PartialOrder B] [StarOrderedRing B]
    (E : A →CP B) (hE : IsCPC E) (hfix : ∀ b : B, E b = b) (hA : HasCPAP A) :
    HasCPAP B :=
  hasCPAP_of_retract (cpOfStarAlgHom B.subtype) E (IsCPC.ofStarAlgHom _) hE hfix hA

end BasicPermanence

section FiniteDirectSums

private def blockDiagHom {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)
    (e : Fin (Fintype.card (Σ i : ι, Fin (n i))) ≃ Σ i : ι, Fin (n i)) :
    (∀ i : ι, CStarMatrix (Fin (n i)) (Fin (n i)) ℂ) →⋆ₐ[ℂ]
      CStarMatrix (Fin (Fintype.card (Σ i : ι, Fin (n i))))
        (Fin (Fintype.card (Σ i : ι, Fin (n i)))) ℂ :=
  let toMat : (∀ i : ι, CStarMatrix (Fin (n i)) (Fin (n i)) ℂ) →⋆ₐ[ℂ]
      (∀ i : ι, Matrix (Fin (n i)) (Fin (n i)) ℂ) :=
    { toFun := fun M i => (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (n i)) (A := ℂ)).symm (M i)
      map_one' := funext fun i => map_one _
      map_mul' := fun M N => funext fun i => map_mul _ (M i) (N i)
      map_zero' := funext fun i => map_zero _
      map_add' := fun M N => funext fun i => map_add _ (M i) (N i)
      commutes' := fun c => funext fun i =>
        AlgEquiv.commutes (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (n i)) (A := ℂ)).symm.toAlgEquiv c
      map_star' := fun M => funext fun i => map_star _ (M i) }
  let bdMat : (∀ i : ι, Matrix (Fin (n i)) (Fin (n i)) ℂ) →⋆ₐ[ℂ]
      Matrix (Σ i : ι, Fin (n i)) (Σ i : ι, Fin (n i)) ℂ :=
    { Matrix.blockDiagonal'RingHom (fun i => Fin (n i)) ℂ with
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one]
        change Matrix.blockDiagonal' (c • (1 : ∀ i : ι, Matrix (Fin (n i)) (Fin (n i)) ℂ)) =
          c • (1 : Matrix (Σ i : ι, Fin (n i)) (Σ i : ι, Fin (n i)) ℂ)
        rw [Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one]
      map_star' := fun M => (Matrix.blockDiagonal'_conjTranspose M).symm }
  (CStarMatrix.reindexₐ ℂ ℂ e.symm).toStarAlgHom.comp
    ((CStarMatrix.ofMatrixStarAlgEquiv (n := Σ i : ι, Fin (n i)) (A := ℂ)).toStarAlgHom.comp
      (bdMat.comp toMat))

private theorem blockDiagHom_apply_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)
    (e : Fin (Fintype.card (Σ i : ι, Fin (n i))) ≃ Σ i : ι, Fin (n i))
    (M : ∀ i : ι, CStarMatrix (Fin (n i)) (Fin (n i)) ℂ) (i : ι) (r s : Fin (n i)) :
    blockDiagHom n e M (e.symm ⟨i, r⟩) (e.symm ⟨i, s⟩) = M i r s := by
  change Matrix.blockDiagonal'
    (fun j => (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (n j)) (A := ℂ)).symm (M j))
    (e (e.symm ⟨i, r⟩)) (e (e.symm ⟨i, s⟩)) = M i r s
  rw [e.apply_symm_apply, e.apply_symm_apply]
  exact Matrix.blockDiagonal'_apply_eq
    (fun j => (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (n j)) (A := ℂ)).symm (M j)) i r s

/-- Helper: a matrix over a finite product of C*-algebras is nonnegative when each coordinate
matrix is nonnegative. -/
private theorem cstarMatrix_pi_nonneg_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ι → Type*} [∀ i, CStarAlgebra (B i)] [∀ i, PartialOrder (B i)]
    [∀ i, StarOrderedRing (B i)] {k : ℕ}
    (X : CStarMatrix (Fin k) (Fin k) (∀ i : ι, B i))
    (hX : ∀ i : ι, 0 ≤ CStarMatrix.ofMatrix fun p q : Fin k => X p q i) : 0 ≤ X := by
  let emb : ∀ i : ι, CStarMatrix (Fin k) (Fin k) (B i) →⋆ₙₐ[ℂ]
      CStarMatrix (Fin k) (Fin k) (∀ j : ι, B j) := fun i =>
    { toFun := fun M => CStarMatrix.ofMatrix fun p q => Pi.single i (M p q)
      map_mul' := fun M N => by
        ext p q j
        rw [CStarMatrix.mul_apply]
        change Pi.single i ((M * N) p q) j = (∑ r : Fin k, Pi.single i (M p r) * Pi.single i (N r q)) j
        rw [Finset.sum_apply, CStarMatrix.mul_apply]
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      map_zero' := by
        ext p q j
        change Pi.single i (0 : B i) j = 0
        simp
      map_add' := fun M N => by
        ext p q j
        change Pi.single i (M p q + N p q) j = Pi.single i (M p q) j + Pi.single i (N p q) j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      map_smul' := fun c M => by
        ext p q j
        change Pi.single i (c • M p q) j = c • Pi.single i (M p q) j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      map_star' := fun M => by
        ext p q j
        change Pi.single i (star (M q p)) j = star (Pi.single i (M q p) j)
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj] }
  have hsum : X = ∑ i : ι, emb i (CStarMatrix.ofMatrix fun p q => X p q i) := by
    ext p q j
    change X p q j = (∑ i : ι, emb i (CStarMatrix.ofMatrix fun r s => X r s i)) p q j
    have hsum_apply : ∀ S : Finset ι,
        (∑ i ∈ S, emb i (CStarMatrix.ofMatrix fun r s => X r s i)) p q j =
          ∑ i ∈ S, (emb i (CStarMatrix.ofMatrix fun r s => X r s i)) p q j := by
      intro S
      induction S using Finset.cons_induction with
      | empty => rfl
      | cons a S ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact congr_arg ((emb a _ p q j) + ·) ih
    rw [hsum_apply, Finset.sum_eq_single j]
    · change X p q j = Pi.single j (X p q j) j; simp
    · intro i _ hi
      change Pi.single i (X p q i) j = 0
      exact Pi.single_eq_of_ne (Ne.symm hi) _
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsum]
  exact Finset.sum_nonneg fun i _ => map_nonneg (emb i) (hX i)

private def blockCompressCP {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)
    (e : Fin (Fintype.card (Σ i : ι, Fin (n i))) ≃ Σ i : ι, Fin (n i)) :
    CStarMatrix (Fin (Fintype.card (Σ i : ι, Fin (n i))))
      (Fin (Fintype.card (Σ i : ι, Fin (n i)))) ℂ →CP
      (∀ i : ι, CStarMatrix (Fin (n i)) (Fin (n i)) ℂ) where
  toLinearMap :=
    { toFun := fun M i => CStarMatrix.ofMatrix fun r s =>
        M (e.symm ⟨i, r⟩) (e.symm ⟨i, s⟩)
      map_add' := fun M N => by funext i; ext r s; rfl
      map_smul' := fun c M => by funext i; ext r s; rfl }
  map_cstarMatrix_nonneg' k M hM := by
    refine cstarMatrix_pi_nonneg_of_forall _ fun i => ?_
    open scoped MatrixOrder in
    let N := Fintype.card (Σ j : ι, Fin (n j))
    let flatN : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin N) (Fin N) ℂ) →⋆ₐ[ℂ]
        Matrix (Fin k × Fin N) (Fin k × Fin N) ℂ :=
      (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin k × Fin N) (A := ℂ)).symm.toStarAlgHom.comp
        (cstarMatrixNestedEquiv k N ℂ).toStarAlgHom
    let unflatI : Matrix (Fin k × Fin (n i)) (Fin k × Fin (n i)) ℂ →⋆ₐ[ℂ]
        CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin (n i)) (Fin (n i)) ℂ) :=
      (cstarMatrixNestedEquiv k (n i) ℂ).symm.toStarAlgHom.comp
        (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin k × Fin (n i)) (A := ℂ)).toStarAlgHom
    let idx : Fin k × Fin (n i) → Fin k × Fin N := fun p => (p.1, e.symm ⟨i, p.2⟩)
    have hX_eq : unflatI ((flatN M).submatrix idx idx) =
        CStarMatrix.ofMatrix fun p q =>
          CStarMatrix.ofMatrix fun r s => M p q (e.symm ⟨i, r⟩) (e.symm ⟨i, s⟩) := by
      ext p q r s; rfl
    have hpsd : (flatN M).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (map_nonneg flatN hM)
    have hnn : 0 ≤ unflatI ((flatN M).submatrix idx idx) :=
      map_nonneg unflatI (Matrix.nonneg_iff_posSemidef.mpr (hpsd.submatrix idx))
    rwa [hX_eq] at hnn

/-- Any finite product of unital C*-algebras with `HasUCPAP` has `HasUCPAP`. -/
theorem hasUCPAP_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Type*) [∀ i, CStarAlgebra (A i)] [∀ i, PartialOrder (A i)]
    [∀ i, StarOrderedRing (A i)]
    (hA : ∀ i : ι, HasUCPAP (A i)) : HasUCPAP (∀ i : ι, A i) := by
  classical
  intro F ε hε
  have hstep : ∀ i : ι, ∃ (n : ℕ) (φ : A i →CP CStarMatrix (Fin n) (Fin n) ℂ)
      (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A i),
      IsUCP φ ∧ IsUCP ψ ∧ ∀ a ∈ F, ‖ψ (φ (a i)) - a i‖ < ε := fun i =>
    hA i (F.image fun a => a i) hε |> fun ⟨n, φ, ψ, hφ, hψ, happ⟩ =>
      ⟨n, φ, ψ, hφ, hψ, fun a ha => happ (a i) (Finset.mem_image_of_mem _ ha)⟩
  choose n φ ψ hφ hψ happ using hstep
  let e := (Fintype.equivFin (Σ i : ι, Fin (n i))).symm
  let N := Fintype.card (Σ i : ι, Fin (n i))
  let φ_pi : (∀ i : ι, A i) →CP (∀ i : ι, CStarMatrix (Fin (n i)) (Fin (n i)) ℂ) :=
    { toLinearMap :=
        { toFun := fun a i => φ i (a i)
          map_add' := fun a b => by funext i; exact map_add (φ i) (a i) (b i)
          map_smul' := fun c a => by funext i; exact map_smul (φ i) c (a i) }
      map_cstarMatrix_nonneg' := fun k M hM =>
        cstarMatrix_pi_nonneg_of_forall _ fun i =>
          (φ i).map_cstarMatrix_nonneg' k (CStarMatrix.ofMatrix fun p q => M p q i)
            (map_nonneg (cstarMatrixMapStarAlgHom k (Pi.evalStarAlgHom ℂ A i)) hM) }
  let ψ_pi : (∀ i : ι, CStarMatrix (Fin (n i)) (Fin (n i)) ℂ) →CP (∀ i : ι, A i) :=
    { toLinearMap :=
        { toFun := fun M i => ψ i (M i)
          map_add' := fun M N => by funext i; exact map_add (ψ i) (M i) (N i)
          map_smul' := fun c M => by funext i; exact map_smul (ψ i) c (M i) }
      map_cstarMatrix_nonneg' := fun k M hM =>
        cstarMatrix_pi_nonneg_of_forall _ fun i =>
          (ψ i).map_cstarMatrix_nonneg' k (CStarMatrix.ofMatrix fun p q => M p q i)
            (map_nonneg (cstarMatrixMapStarAlgHom k
              (Pi.evalStarAlgHom ℂ (fun j => CStarMatrix (Fin (n j)) (Fin (n j)) ℂ) i)) hM) }
  let Φ : (∀ i : ι, A i) →CP CStarMatrix (Fin N) (Fin N) ℂ :=
    cpComp (cpOfStarAlgHom (blockDiagHom n e)) φ_pi
  let Ψ : CStarMatrix (Fin N) (Fin N) ℂ →CP (∀ i : ι, A i) :=
    cpComp ψ_pi (blockCompressCP n e)
  have hΦ : IsUCP Φ := by
    change blockDiagHom n e (fun i => φ i 1) = 1
    have : (fun i => φ i 1) = 1 := funext hφ
    rw [this, map_one]
  have hΨ : IsUCP Ψ := by
    funext i
    change ψ i (CStarMatrix.ofMatrix fun r s =>
      (1 : CStarMatrix (Fin N) (Fin N) ℂ) (e.symm ⟨i, r⟩) (e.symm ⟨i, s⟩)) = 1
    have h1 : (CStarMatrix.ofMatrix fun r s : Fin (n i) =>
        (1 : CStarMatrix (Fin N) (Fin N) ℂ) (e.symm ⟨i, r⟩) (e.symm ⟨i, s⟩)) = 1 := by
      ext r s
      simp [CStarMatrix.one_apply, e.symm.injective.eq_iff]
      rfl
    rw [h1, hψ i]
  refine ⟨N, Φ, Ψ, hΦ, hΨ, fun a ha => ?_⟩
  rw [pi_norm_lt_iff hε]
  intro i
  have hcoord : Ψ (Φ a) i = ψ i (φ i (a i)) := by
    change ψ i (CStarMatrix.ofMatrix fun r s =>
      blockDiagHom n e (fun j => φ j (a j)) (e.symm ⟨i, r⟩) (e.symm ⟨i, s⟩)) = _
    congr 1
    ext r s
    exact blockDiagHom_apply_symm n e (fun j => φ j (a j)) i r s
  change ‖Ψ (Φ a) i - a i‖ < ε
  rw [hcoord]
  exact happ i a ha

/-- Any finite product of unital C*-algebras with `HasCPAP` has `HasCPAP`. -/
theorem hasCPAP_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Type*) [∀ i, CStarAlgebra (A i)] [∀ i, PartialOrder (A i)]
    [∀ i, StarOrderedRing (A i)]
    (hA : ∀ i : ι, HasCPAP (A i)) : HasCPAP (∀ i : ι, A i) :=
  (hasUCPAP_pi A fun i => hasCPAP_iff_hasUCPAP.mp (hA i)).hasCPAP

/-- Every finite direct sum of matrix algebras satisfies `HasUCPAP`. -/
theorem hasUCPAP_pi_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    HasUCPAP (∀ i : ι, CStarMatrix (Fin (n i)) (Fin (n i)) ℂ) :=
  hasUCPAP_pi _ fun i => hasUCPAP_matrix (n i)

/-- Binary product permanence for `HasUCPAP` (universe-polymorphic). -/
theorem hasUCPAP_prod {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : HasUCPAP A) (hB : HasUCPAP B) : HasUCPAP (A × B) := by
  classical
  intro F ε hε
  obtain ⟨nA, φA, ψA, hφA, hψA, happA⟩ := hA (F.image Prod.fst) hε
  obtain ⟨nB, φB, ψB, hφB, hψB, happB⟩ := hB (F.image Prod.snd) hε
  let n : Bool → ℕ := fun b => if b then nA else nB
  let e := (Fintype.equivFin (Σ b : Bool, Fin (n b))).symm
  let N := Fintype.card (Σ b : Bool, Fin (n b))
  let pairToPi : (A × B) →CP (∀ b : Bool, CStarMatrix (Fin (n b)) (Fin (n b)) ℂ) :=
    { toLinearMap :=
        { toFun := fun p b => match b with | true => φA p.1 | false => φB p.2
          map_add' := fun p q => by funext b; cases b <;> simp [map_add]
          map_smul' := fun c p => by funext b; cases b <;> simp [map_smul] }
      map_cstarMatrix_nonneg' := fun k M hM =>
        cstarMatrix_pi_nonneg_of_forall _ fun b => by
          cases b
          · exact φB.map_cstarMatrix_nonneg' k (CStarMatrix.ofMatrix fun p q => (M p q).2)
              (map_nonneg (cstarMatrixMapStarAlgHom k (StarAlgHom.snd ℂ A B)) hM)
          · exact φA.map_cstarMatrix_nonneg' k (CStarMatrix.ofMatrix fun p q => (M p q).1)
              (map_nonneg (cstarMatrixMapStarAlgHom k (StarAlgHom.fst ℂ A B)) hM) }
  let piToProd : (∀ b : Bool, CStarMatrix (Fin (n b)) (Fin (n b)) ℂ) →CP (A × B) :=
    { toLinearMap :=
        { toFun := fun M => (ψA (M true), ψB (M false))
          map_add' := fun M N => by ext <;> simp [map_add]
          map_smul' := fun c M => by ext <;> simp [map_smul] }
      map_cstarMatrix_nonneg' := fun k M hM => by
        let M1 := CStarMatrix.ofMatrix fun p q => ψA (M p q true)
        let M2 := CStarMatrix.ofMatrix fun p q => ψB (M p q false)
        have hM1 : 0 ≤ M1 :=
          ψA.map_cstarMatrix_nonneg' k (CStarMatrix.ofMatrix fun p q => M p q true)
            (map_nonneg (cstarMatrixMapStarAlgHom k (Pi.evalStarAlgHom ℂ _ true)) hM)
        have hM2 : 0 ≤ M2 :=
          ψB.map_cstarMatrix_nonneg' k (CStarMatrix.ofMatrix fun p q => M p q false)
            (map_nonneg (cstarMatrixMapStarAlgHom k (Pi.evalStarAlgHom ℂ _ false)) hM)
        let emb1 : CStarMatrix (Fin k) (Fin k) A →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) (A × B) :=
          CStarMatrix.mapₙₐ (NonUnitalStarAlgHom.inl ℂ A B)
        let emb2 : CStarMatrix (Fin k) (Fin k) B →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) (A × B) :=
          CStarMatrix.mapₙₐ (NonUnitalStarAlgHom.inr ℂ A B)
        have heq : M.map (fun f => (ψA (f true), ψB (f false))) = emb1 M1 + emb2 M2 := by
          ext p q
          · change ψA (M p q true) = ψA (M p q true) + 0; simp
          · change ψB (M p q false) = 0 + ψB (M p q false); simp
        change M.map (fun f => (ψA (f true), ψB (f false))) ≥ 0
        rw [heq]
        exact add_nonneg (map_nonneg emb1 hM1) (map_nonneg emb2 hM2) }
  let Φ := cpComp (cpOfStarAlgHom (blockDiagHom n e)) pairToPi
  let Ψ := cpComp piToProd (blockCompressCP n e)
  have hΦ : IsUCP Φ := by
    have hp1 : pairToPi (1, 1) = (1 : ∀ b : Bool, CStarMatrix (Fin (n b)) (Fin (n b)) ℂ) := by
      funext b
      cases b
      · exact hφB
      · exact hφA
    change blockDiagHom n e (pairToPi (1, 1)) = 1
    rw [hp1, map_one]
  have hΨ : IsUCP Ψ := by
    have hone : ∀ b : Bool, (CStarMatrix.ofMatrix fun r s : Fin (n b) =>
        (1 : CStarMatrix (Fin N) (Fin N) ℂ) (e.symm ⟨b, r⟩) (e.symm ⟨b, s⟩)) = 1 := fun b => by
      ext r s; simp [CStarMatrix.one_apply, e.symm.injective.eq_iff]; rfl
    change (ψA (CStarMatrix.ofMatrix fun r s : Fin (n true) =>
        (1 : CStarMatrix (Fin N) (Fin N) ℂ) (e.symm ⟨true, r⟩) (e.symm ⟨true, s⟩)),
      ψB (CStarMatrix.ofMatrix fun r s : Fin (n false) =>
        (1 : CStarMatrix (Fin N) (Fin N) ℂ) (e.symm ⟨false, r⟩) (e.symm ⟨false, s⟩))) = (1, 1)
    rw [hone true, hone false, hψA, hψB]
  refine ⟨N, Φ, Ψ, hΦ, hΨ, fun p hp => ?_⟩
  have hcomp : ∀ b : Bool, (CStarMatrix.ofMatrix fun r s : Fin (n b) =>
      blockDiagHom n e (pairToPi p) (e.symm ⟨b, r⟩) (e.symm ⟨b, s⟩)) = pairToPi p b := fun b => by
    ext r s
    exact blockDiagHom_apply_symm n e (pairToPi p) b r s
  change max ‖ψA (CStarMatrix.ofMatrix fun r s : Fin (n true) =>
      blockDiagHom n e (pairToPi p) (e.symm ⟨true, r⟩) (e.symm ⟨true, s⟩)) - p.1‖
    ‖ψB (CStarMatrix.ofMatrix fun r s : Fin (n false) =>
      blockDiagHom n e (pairToPi p) (e.symm ⟨false, r⟩) (e.symm ⟨false, s⟩)) - p.2‖ < ε
  rw [hcomp true, hcomp false]
  exact max_lt (happA p.1 (Finset.mem_image_of_mem _ hp)) (happB p.2 (Finset.mem_image_of_mem _ hp))

/-- Binary product permanence for `HasCPAP`. -/
theorem hasCPAP_prod {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : HasCPAP A) (hB : HasCPAP B) : HasCPAP (A × B) :=
  (hasUCPAP_prod (hasCPAP_iff_hasUCPAP.mp hA) (hasCPAP_iff_hasUCPAP.mp hB)).hasCPAP

end FiniteDirectSums

section Commutative

/-- For any compact Hausdorff space `X` and `C(X, ℂ)` with its C*-order, nonnegative real-valued
continuous functions are nonnegative in `C(X, ℂ)`. -/
private theorem continuousMap_ofReal_nonneg {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [PartialOrder C(X, ℂ)] [StarOrderedRing C(X, ℂ)]
    (h : X → ℝ) (hcont : Continuous h) (hnn : ∀ x, 0 ≤ h x) :
    0 ≤ (⟨fun x => (h x : ℂ), Complex.continuous_ofReal.comp hcont⟩ : C(X, ℂ)) := by
  let g : C(X, ℂ) := ⟨fun x => (Real.sqrt (h x) : ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hcont)⟩
  have heq : (⟨fun x => (h x : ℂ), Complex.continuous_ofReal.comp hcont⟩ : C(X, ℂ)) =
      star g * g := by
    ext x
    change (h x : ℂ) = star (Real.sqrt (h x) : ℂ) * (Real.sqrt (h x) : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hnn x)]
  rw [heq]
  exact star_mul_self_nonneg g

/-- **Commutative C*-algebras have CPAP** (Brown–Ozawa Proposition 2.4.2): for every compact
Hausdorff space `X`, `C(X, ℂ)` satisfies `HasUCPAP`, proved using a continuous partition of unity
subordinate to a finite open cover. -/
theorem hasUCPAP_continuousMap (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder C(X, ℂ)] [StarOrderedRing C(X, ℂ)] :
    HasUCPAP C(X, ℂ) := by
  classical
  intro F ε hε
  by_cases hX : IsEmpty X
  · have : Subsingleton C(X, ℂ) :=
      ⟨fun f g => ContinuousMap.ext fun x => hX.elim x⟩
    have : Subsingleton (CStarMatrix (Fin 0) (Fin 0) ℂ) :=
      ⟨fun M N => CStarMatrix.ext fun i _ => i.elim0⟩
    refine ⟨0, cpZero _ _, cpZero _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, ?_⟩
    intro f _; rw [Subsingleton.elim (cpZero _ _ _ - f) 0, norm_zero]; exact hε
  have : Nonempty X := not_isEmpty_iff.mp hX
  let U : X → Set X := fun x => {y : X | ∀ f ∈ F, ‖f y - f x‖ < ε / 2}
  have hU_open : ∀ x : X, IsOpen (U x) := fun x => by
    have : U x = ⋂ f ∈ F, {y : X | ‖f y - f x‖ < ε / 2} := by ext y; simp [U]
    rw [this]
    exact isOpen_biInter_finset fun f _ =>
      isOpen_lt ((f.continuous.sub continuous_const).norm) continuous_const
  have hU_mem : ∀ x : X, x ∈ U x := fun x f _ => by
    simp only [sub_self, norm_zero]; positivity
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hU_mem x⟩)
  let n : ℕ := t.card
  let e : Fin n ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  have hcov : (Set.univ : Set X) ⊆ ⋃ i : Fin n, U (e i).1 := by
    intro y hy
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨x, hxt⟩, by simpa using hyx⟩
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : Fin n => U (e i).1) (fun i => hU_open (e i).1) hcov
  let φ_hom : C(X, ℂ) →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    { toFun := fun f => CStarMatrix.ofMatrix (Matrix.diagonal fun i => f (e i).1)
      map_one' := by
        ext i j
        change Matrix.diagonal (fun _ => (1 : ℂ)) i j = (1 : CStarMatrix (Fin n) (Fin n) ℂ) i j
        simp [Matrix.diagonal_apply, CStarMatrix.one_apply]
      map_mul' := fun f g => by
        ext i j
        change Matrix.diagonal (fun k => f (e k).1 * g (e k).1) i j =
          ∑ k : Fin n, Matrix.diagonal (fun l => f (e l).1) i k *
            Matrix.diagonal (fun l => g (e l).1) k j
        rw [Finset.sum_eq_single i]
        · simp [Matrix.diagonal_apply]
        · intro k _ hk; simp [Matrix.diagonal_apply, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      map_zero' := by ext i j; simp
      map_add' := fun f g => by
        ext i j; by_cases hij : i = j <;> simp [hij]
      commutes' := fun c => by
        ext i j
        change Matrix.diagonal (fun _ => c) i j =
          (algebraMap ℂ (CStarMatrix (Fin n) (Fin n) ℂ) c) i j
        simp [Matrix.diagonal_apply, CStarMatrix.algebraMap_apply]
      map_star' := fun f => by
        ext i j
        change Matrix.diagonal (fun k => star (f (e k).1)) i j =
          star (Matrix.diagonal (fun k => f (e k).1) j i)
        simp [Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij] }
  let hfun : Fin n → C(X, ℂ) := fun i =>
    ⟨fun y => (ρ i y : ℂ), Complex.continuous_ofReal.comp (ρ i).continuous⟩
  have hh_nonneg : ∀ i : Fin n, 0 ≤ hfun i := fun i =>
    continuousMap_ofReal_nonneg (ρ i) (ρ i).continuous (ρ.nonneg i)
  let ψ_fin : Fin n → CStarMatrix (Fin n) (Fin n) ℂ →CP C(X, ℂ) := fun i =>
    cpRankOne (diagState i) (hh_nonneg i)
  let ψlin : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] C(X, ℂ) :=
    ∑ i : Fin n, (ψ_fin i).toLinearMap
  let ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP C(X, ℂ) :=
    { toLinearMap := ψlin
      map_cstarMatrix_nonneg' := fun k M hM => by
        have hsum : M.map ψlin = ∑ i : Fin n, M.map (ψ_fin i).toLinearMap := by
          ext p q y
          change (∑ i : Fin n, (ψ_fin i).toLinearMap) (M p q) y =
            (∑ i : Fin n, M.map (ψ_fin i).toLinearMap) p q y
          rw [LinearMap.sum_apply]
          have hev_mat : ∀ (s : Finset (Fin n)),
              (∑ i ∈ s, ψ_fin i (M p q)) y = (∑ i ∈ s, M.map (ψ_fin i).toLinearMap) p q y := by
            intro s
            induction s using Finset.cons_induction with
            | empty => rfl
            | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.sum_cons, ContinuousMap.add_apply, ih]
              rfl
          exact hev_mat Finset.univ
        rw [hsum]
        exact Finset.sum_nonneg fun i _ => (ψ_fin i).map_cstarMatrix_nonneg' k M hM }
  have hψ_apply : ∀ (M : CStarMatrix (Fin n) (Fin n) ℂ) (y : X),
      ψ M y = ∑ i : Fin n, (ρ i y : ℂ) * M i i := by
    intro M y
    change (∑ i : Fin n, (ψ_fin i).toLinearMap) M y = _
    rw [LinearMap.sum_apply]
    have hsum_ev : (∑ i : Fin n, (ψ_fin i).toLinearMap M) y = ∑ i : Fin n, ψ_fin i M y := by
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ContinuousMap.add_apply, ih]
        rfl
    rw [hsum_ev]
    refine Finset.sum_congr rfl fun i _ => ?_
    change M i i * (ρ i y : ℂ) = (ρ i y : ℂ) * M i i
    ring
  have hψ_ucp : IsUCP ψ := by
    ext y
    rw [hψ_apply]
    have hsum1 : ∑ i : Fin n, ρ i y = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (Set.mem_univ y)
    simp only [CStarMatrix.one_apply_eq, mul_one]
    change (∑ i : Fin n, (ρ i y : ℂ)) = 1
    exact_mod_cast hsum1
  refine ⟨n, cpOfStarAlgHom φ_hom, ψ, IsUCP.ofStarAlgHom _, hψ_ucp, fun f hf => ?_⟩
  have hle : ‖ψ (cpOfStarAlgHom φ_hom f) - f‖ ≤ ε / 2 := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro y
    rw [ContinuousMap.sub_apply, hψ_apply]
    have hsum1 : ∑ i : Fin n, ρ i y = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (Set.mem_univ y)
    have hrew : (∑ i : Fin n, (ρ i y : ℂ) * φ_hom f i i) - f y =
        ∑ i : Fin n, (ρ i y : ℂ) * (f (e i).1 - f y) := by
      have hdiag : ∀ i : Fin n, φ_hom f i i = f (e i).1 := fun i => by
        simp [φ_hom]
      simp_rw [hdiag, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hsum1c : ∑ i : Fin n, (ρ i y : ℂ) = 1 := by exact_mod_cast hsum1
      rw [hsum1c, one_mul]
    change ‖(∑ i : Fin n, (ρ i y : ℂ) * φ_hom f i i) - f y‖ ≤ ε / 2
    rw [hrew]
    calc ‖∑ i : Fin n, (ρ i y : ℂ) * (f (e i).1 - f y)‖
        ≤ ∑ i : Fin n, ‖(ρ i y : ℂ) * (f (e i).1 - f y)‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, ρ i y * ‖f (e i).1 - f y‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ρ.nonneg i y)]
      _ ≤ ∑ i : Fin n, ρ i y * (ε / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hpos : ρ i y = 0
          · simp [hpos]
          · have hmem : y ∈ U (e i).1 := hρ_sub i (subset_tsupport _ (Function.mem_support.mpr hpos))
            have hlt : ‖f y - f (e i).1‖ < ε / 2 := hmem f hf
            rw [norm_sub_rev] at hlt
            exact mul_le_mul_of_nonneg_left hlt.le (ρ.nonneg i y)
      _ = (∑ i : Fin n, ρ i y) * (ε / 2) := (Finset.sum_mul _ _ _).symm
      _ = ε / 2 := by rw [hsum1, one_mul]
  linarith

/-- Every unital commutative C*-algebra satisfies `HasUCPAP`, via Gelfand duality
(`gelfandStarTransform`) and `hasUCPAP_continuousMap`. -/
theorem hasUCPAP_of_commCStarAlgebra (A : Type*) [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : HasUCPAP A := by
  let : PartialOrder C(WeakDual.characterSpace ℂ A, ℂ) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing C(WeakDual.characterSpace ℂ A, ℂ) := CStarAlgebra.spectralOrderedRing _
  exact hasUCPAP_of_starAlgEquiv (gelfandStarTransform A).symm
    (hasUCPAP_continuousMap (WeakDual.characterSpace ℂ A))

/-- Every unital commutative C*-algebra satisfies `HasCPAP`. -/
theorem hasCPAP_of_commCStarAlgebra (A : Type*) [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : HasCPAP A :=
  (hasUCPAP_of_commCStarAlgebra A).hasCPAP

end Commutative

section MatrixAmplification

/-- Matrix amplification preserves `HasCPAP`: if `A` has CPAP, then `M_k(A)` has CPAP for every
`k : ℕ`. -/
theorem hasCPAP_matrix_amplification {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : HasCPAP A) (k : ℕ) : HasCPAP (CStarMatrix (Fin k) (Fin k) A) := by
  classical
  intro F ε hε
  let F' : Finset A := F.biUnion fun M => Finset.univ.biUnion fun i =>
    Finset.univ.image fun j => M i j
  let δ : ℝ := ε / ((k : ℝ) ^ 2 + 1)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨n, φ, ψ, hφ, hψ, happ⟩ := hA F' hδ_pos
  let e1 := cstarMatrixNestedEquiv k n ℂ
  let e2 := cstarMatrixProdEquiv k n
  let Φ : CStarMatrix (Fin k) (Fin k) A →CP CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ :=
    cpComp (cpOfStarAlgHom (e2.symm.toStarAlgHom.comp e1.toStarAlgHom)) (cpMapMatrix k φ)
  let Ψ : CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ →CP CStarMatrix (Fin k) (Fin k) A :=
    cpComp (cpMapMatrix k ψ) (cpOfStarAlgHom (e1.symm.toStarAlgHom.comp e2.toStarAlgHom))
  refine ⟨k * n, Φ, Ψ,
    (IsCPC.ofStarAlgHom _).comp (hφ.mapMatrix k),
    (hψ.mapMatrix k).comp (IsCPC.ofStarAlgHom _), fun M hM => ?_⟩
  have hbound : ‖Ψ (Φ M) - M‖ ≤ ∑ i : Fin k, ∑ j : Fin k, ‖ψ (φ (M i j)) - M i j‖ := by
    have hent : ∀ i j : Fin k, (Ψ (Φ M) - M) i j = ψ (φ (M i j)) - M i j := fun i j => by
      change ψ ((e1.symm (e2 (e2.symm (e1 (cpMapMatrix k φ M))))) i j) - M i j = _
      simp
    have := cstarMatrix_norm_le_sum_norm (Ψ (Φ M) - M)
    convert this using 2 with i
    exact Finset.sum_congr rfl fun j _ => by rw [hent i j]
  have hsum_lt : ∑ i : Fin k, ∑ j : Fin k, ‖ψ (φ (M i j)) - M i j‖ < ε := by
    have hle : ∑ i : Fin k, ∑ j : Fin k, ‖ψ (φ (M i j)) - M i j‖ ≤
        ∑ _i : Fin k, ∑ _j : Fin k, δ := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hmem : M i j ∈ F' :=
        Finset.mem_biUnion.mpr ⟨M, hM,
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩⟩
      exact (happ (M i j) hmem).le
    have hval : (∑ _i : Fin k, ∑ _j : Fin k, δ) = (k : ℝ) ^ 2 * δ := by
      simp [sq]; ring
    have hlt : (k : ℝ) ^ 2 * δ < ε := by
      simp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact hle.trans_lt (hval ▸ hlt)
  exact hbound.trans_lt hsum_lt

/-- Matrix amplification preserves `HasUCPAP`. -/
theorem hasUCPAP_matrix_amplification {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : HasUCPAP A) (k : ℕ) : HasUCPAP (CStarMatrix (Fin k) (Fin k) A) :=
  hasCPAP_iff_hasUCPAP.mp (hasCPAP_matrix_amplification hA.hasCPAP k)

end MatrixAmplification

section DirectedUnions

/-- **Dense directed unions (AF-type inductive limits) preserve CPAP**: if `A` contains a directed
family `{B i}_{i ∈ ι}` of closed unital `*`-subalgebras with dense union such that every `B i` has
CPAP, then `A` has CPAP. Proved directly using `arveson_extension_matrix_of_subalgebra`. -/
theorem hasCPAP_of_dense_directed_union {A ι : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Nonempty ι]
    (B : ι → StarSubalgebra ℂ A) [∀ i, IsClosed (B i : Set A)]
    [∀ i, PartialOrder (B i)] [∀ i, StarOrderedRing (B i)]
    (hdir : Directed (· ≤ ·) B)
    (hdense : Dense (⋃ i : ι, (B i : Set A)))
    (hB : ∀ i : ι, HasCPAP (B i)) : HasCPAP A := by
  classical
  intro F ε hε
  have happrox : ∀ a ∈ F, ∃ (i : ι) (b : B i), ‖a - (b : A)‖ < ε / 3 := by
    intro a _
    obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp (hdense a) (ε / 3) (by positivity)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy_mem
    exact ⟨i, ⟨y, hi⟩, by rwa [dist_eq_norm] at hy_dist⟩
  have hfin_i : ∀ S : Finset A, (∀ a ∈ S, ∃ (i : ι) (b : B i), ‖a - (b : A)‖ < ε / 3) →
      ∃ i : ι, ∀ a ∈ S, ∃ b : B i, ‖a - (b : A)‖ < ε / 3 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨i0⟩ := ‹Nonempty ι›
      exact ⟨i0, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert a s _ ih =>
      intro hS
      obtain ⟨i1, hi1⟩ := ih fun x hx => hS x (Finset.mem_insert_of_mem hx)
      obtain ⟨i2, b2, hb2⟩ := hS a (Finset.mem_insert_self a s)
      obtain ⟨i, h1, h2⟩ := hdir i1 i2
      refine ⟨i, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact ⟨⟨b2.1, h2 b2.2⟩, hb2⟩
      · obtain ⟨bx, hbx⟩ := hi1 x hxs
        exact ⟨⟨bx.1, h1 bx.2⟩, hbx⟩
  obtain ⟨i, hi⟩ := hfin_i F happrox
  have hb_ex : ∀ a : F, ∃ b : B i, ‖(a : A) - (b : A)‖ < ε / 3 := fun a => hi a.1 a.2
  choose b hb using hb_ex
  let G : Finset (B i) := Finset.univ.image b
  obtain ⟨n, φ, ψ, hφ, hψ, happ⟩ := hB i G (by positivity : 0 < ε / 3)
  obtain ⟨φ_ext, hφ_ext⟩ := arveson_extension_matrix_of_subalgebra (B i) n φ
  have hφ_ext_cpc : IsCPC φ_ext := by
    rw [isCPC_iff_norm_one_le_one]
    have h1 : φ_ext 1 = φ 1 := hφ_ext 1
    rw [h1]
    exact (isCPC_iff_norm_one_le_one φ).mp hφ
  let ψ_A : CStarMatrix (Fin n) (Fin n) ℂ →CP A := cpComp (cpOfStarAlgHom (B i).subtype) ψ
  have hψ_A_cpc : IsCPC ψ_A := (IsCPC.ofStarAlgHom _).comp hψ
  refine ⟨n, φ_ext, ψ_A, hφ_ext_cpc, hψ_A_cpc, fun a ha => ?_⟩
  let ba : B i := b ⟨a, ha⟩
  have hba_err : ‖a - (ba : A)‖ < ε / 3 := hb ⟨a, ha⟩
  have hmid : ‖ψ_A (φ_ext ba) - (ba : A)‖ < ε / 3 := by
    have heq : ψ_A (φ_ext ba) - (ba : A) = ((ψ (φ ba) - ba : B i) : A) := by
      change (ψ (φ_ext ba) : A) - (ba : A) = _
      rw [hφ_ext ba]; rfl
    rw [heq]
    exact happ ba (Finset.mem_image_of_mem b (Finset.mem_univ _))
  have hdecomp : ψ_A (φ_ext a) - a =
      ψ_A (φ_ext (a - ba)) + (ψ_A (φ_ext ba) - ba) + ((ba : A) - a) := by
    rw [map_sub, map_sub]; abel
  rw [hdecomp]
  calc ‖ψ_A (φ_ext (a - ba)) + (ψ_A (φ_ext ba) - ba) + ((ba : A) - a)‖
      ≤ ‖ψ_A (φ_ext (a - ba)) + (ψ_A (φ_ext ba) - ba)‖ + ‖(ba : A) - a‖ := norm_add_le _ _
    _ ≤ ‖ψ_A (φ_ext (a - ba))‖ + ‖ψ_A (φ_ext ba) - ba‖ + ‖(ba : A) - a‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖a - ba‖ + ‖ψ_A (φ_ext ba) - ba‖ + ‖a - ba‖ := by
        have h1 : ‖ψ_A (φ_ext (a - ba))‖ ≤ ‖a - ba‖ := (hψ_A_cpc.comp hφ_ext_cpc) (a - ba)
        rw [norm_sub_rev (ba : A) a]
        linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end DirectedUnions

section ContinuousMapAlgebra

/-- If `X` is compact Hausdorff and `A` has `HasCPAP`, then `C(X, A)` has `HasCPAP`, proved via a
continuous partition of unity factoring approximately through a finite product `∏_{i=1}^n A`. -/
theorem hasCPAP_continuousMap_of_hasCPAP (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [PartialOrder C(X, A)] [StarOrderedRing C(X, A)]
    (hA : HasCPAP A) : HasCPAP C(X, A) := by
  classical
  intro F ε hε
  by_cases hX : IsEmpty X
  · have : Subsingleton C(X, A) :=
      ⟨fun f g => ContinuousMap.ext fun x => hX.elim x⟩
    refine ⟨0, cpZero _ _, cpZero _ _, IsCPC.zero, IsCPC.zero, ?_⟩
    intro f _; rw [Subsingleton.elim (cpZero _ _ _ - f) 0, norm_zero]; exact hε
  have : Nonempty X := not_isEmpty_iff.mp hX
  let U : X → Set X := fun x => {y : X | ∀ f ∈ F, ‖f y - f x‖ < ε / 4}
  have hU_open : ∀ x : X, IsOpen (U x) := fun x => by
    have : U x = ⋂ f ∈ F, {y : X | ‖f y - f x‖ < ε / 4} := by ext y; simp [U]
    rw [this]
    exact isOpen_biInter_finset fun f _ =>
      isOpen_lt ((f.continuous.sub continuous_const).norm) continuous_const
  have hU_mem : ∀ x : X, x ∈ U x := fun x f _ => by
    simp only [sub_self, norm_zero]; positivity
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hU_mem x⟩)
  let m : ℕ := t.card
  let e : Fin m ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  have hcov : (Set.univ : Set X) ⊆ ⋃ i : Fin m, U (e i).1 := by
    intro y hy
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨x, hxt⟩, by simpa using hyx⟩
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : Fin m => U (e i).1) (fun i => hU_open (e i).1) hcov
  let evHom : C(X, A) →⋆ₐ[ℂ] (Fin m → A) :=
    { toFun := fun f i => f (e i).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  let liftLin : (Fin m → A) →ₗ[ℂ] C(X, A) :=
    { toFun := fun g =>
        ⟨fun y => ∑ i : Fin m, (ρ i y : ℂ) • g i,
          continuous_finsetSum _ fun i _ =>
            (Complex.continuous_ofReal.comp (ρ i).continuous).smul continuous_const⟩
      map_add' := fun g₁ g₂ => by
        ext y; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun (c : ℂ) g => by
        ext y
        change ∑ i : Fin m, (ρ i y : ℂ) • (c • g i) = c • ∑ i : Fin m, (ρ i y : ℂ) • g i
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => smul_comm _ _ _ }
  let liftCP : (Fin m → A) →CP C(X, A) :=
    { toLinearMap := liftLin
      map_cstarMatrix_nonneg' := fun k M hM => by
        have hM_i : ∀ i : Fin m, 0 ≤ CStarMatrix.ofMatrix (fun p q : Fin k => M p q i) := fun i =>
          map_nonneg (cstarMatrixMapStarAlgHom k (Pi.evalStarAlgHom ℂ (fun _ => A) i)) hM
        have hterm : ∀ i : Fin m,
            0 ≤ CStarMatrix.ofMatrix (fun p q : Fin k =>
              (⟨fun y => (ρ i y : ℂ) • M p q i,
                (Complex.continuous_ofReal.comp (ρ i).continuous).smul continuous_const⟩ :
                C(X, A))) := by
          intro i
          let scale : CStarMatrix (Fin k) (Fin k) A →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) C(X, A) :=
            { toFun := fun N => CStarMatrix.ofMatrix fun p q =>
                ⟨fun y => (ρ i y : ℂ) • N p q,
                  (Complex.continuous_ofReal.comp (ρ i).continuous).smul continuous_const⟩
              map_add' := fun N₁ N₂ => by
                ext p q y
                change (ρ i y : ℂ) • (N₁ p q + N₂ p q) = (ρ i y : ℂ) • N₁ p q + (ρ i y : ℂ) • N₂ p q
                rw [smul_add]
              map_smul' := fun (c : ℂ) N => by
                ext p q y; change (ρ i y : ℂ) • (c • N p q) = c • ((ρ i y : ℂ) • N p q); rw [smul_comm] }
          have hscale_pos : ∀ Y : CStarMatrix (Fin k) (Fin k) A, 0 ≤ Y → 0 ≤ scale Y := by
            intro Y hX
            have hcl := StarOrderedRing.nonneg_iff.mp hX
            clear hX
            induction hcl using AddSubmonoid.closure_induction with
            | mem _ hm =>
              obtain ⟨R, rfl⟩ := hm
              let S : CStarMatrix (Fin k) (Fin k) C(X, A) :=
                CStarMatrix.ofMatrix fun p q =>
                  ⟨fun y => (Real.sqrt (ρ i y) : ℂ) • R p q,
                    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (ρ i).continuous)).smul
                      continuous_const⟩
              have heq : scale (star R * R) = star S * S := by
                ext p q y
                rw [CStarMatrix.mul_apply]
                change (ρ i y : ℂ) • (star R * R) p q =
                  (∑ l : Fin k, star (S l p) * S l q) y
                have hsum_y : (∑ l : Fin k, star (S l p) * S l q) y =
                    ∑ l : Fin k, star ((Real.sqrt (ρ i y) : ℂ) • R l p) *
                      ((Real.sqrt (ρ i y) : ℂ) • R l q) := by
                  rw [ContinuousMap.coe_sum, Finset.sum_apply]
                  exact Finset.sum_congr rfl fun l _ => rfl
                rw [hsum_y, CStarMatrix.mul_apply, Finset.smul_sum]
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm,
                  smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (ρ.nonneg i y)]
                rfl
              rw [heq]
              exact star_mul_self_nonneg S
            | zero => rw [map_zero]
            | add _ _ _ _ h1 h2 => rw [map_add]; exact add_nonneg h1 h2
          exact hscale_pos _ (hM_i i)
        have hsum_eq : M.map liftLin =
            ∑ i : Fin m, CStarMatrix.ofMatrix (fun p q : Fin k =>
              (⟨fun y => (ρ i y : ℂ) • M p q i,
                (Complex.continuous_ofReal.comp (ρ i).continuous).smul continuous_const⟩ :
                C(X, A))) := by
          ext p q y
          change ∑ i : Fin m, (ρ i y : ℂ) • M p q i = _
          induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
          | empty => rfl
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact congr_arg ((ρ a y : ℂ) • M p q a + ·) ih
        rw [hsum_eq]
        exact Finset.sum_nonneg fun i _ => hterm i }
  have hlift_ucp : IsUCP liftCP := by
    ext y
    change ∑ i : Fin m, (ρ i y : ℂ) • (1 : A) = 1
    rw [← Finset.sum_smul]
    have hsum1 : ∑ i : Fin m, ρ i y = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (Set.mem_univ y)
    have hsum1c : ∑ i : Fin m, (ρ i y : ℂ) = 1 := by exact_mod_cast hsum1
    rw [hsum1c, one_smul]
  have hpi : HasCPAP (Fin m → A) := hasCPAP_pi (fun _ => A) (fun _ => hA)
  obtain ⟨n, φ, ψ, hφ, hψ, happ⟩ := hpi (F.image evHom) (by positivity : 0 < ε / 2)
  refine ⟨n, cpComp φ (cpOfStarAlgHom evHom), cpComp liftCP ψ,
    hφ.comp (IsCPC.ofStarAlgHom _), hlift_ucp.isCPC.comp hψ, fun f hf => ?_⟩
  have h1 : ‖liftCP (ψ (φ (evHom f))) - liftCP (evHom f)‖ < ε / 2 := by
    rw [← map_sub]
    exact (hlift_ucp.isCPC _).trans_lt (happ (evHom f) (Finset.mem_image_of_mem _ hf))
  have h2 : ‖liftCP (evHom f) - f‖ ≤ ε / 4 := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro y
    change ‖(∑ i : Fin m, (ρ i y : ℂ) • f (e i).1) - f y‖ ≤ ε / 4
    have hsum1 : ∑ i : Fin m, ρ i y = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (Set.mem_univ y)
    have hsum1c : ∑ i : Fin m, (ρ i y : ℂ) = 1 := by exact_mod_cast hsum1
    have hrew : (∑ i : Fin m, (ρ i y : ℂ) • f (e i).1) - f y =
        ∑ i : Fin m, (ρ i y : ℂ) • (f (e i).1 - f y) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1c, one_smul]
    rw [hrew]
    calc ‖∑ i : Fin m, (ρ i y : ℂ) • (f (e i).1 - f y)‖
        ≤ ∑ i : Fin m, ‖(ρ i y : ℂ) • (f (e i).1 - f y)‖ := norm_sum_le _ _
      _ = ∑ i : Fin m, ρ i y * ‖f (e i).1 - f y‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ρ.nonneg i y)]
      _ ≤ ∑ i : Fin m, ρ i y * (ε / 4) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hpos : ρ i y = 0
          · simp [hpos]
          · have hmem : y ∈ U (e i).1 := hρ_sub i (subset_tsupport _ (Function.mem_support.mpr hpos))
            have hlt : ‖f y - f (e i).1‖ < ε / 4 := hmem f hf
            rw [norm_sub_rev] at hlt
            exact mul_le_mul_of_nonneg_left hlt.le (ρ.nonneg i y)
      _ = (∑ i : Fin m, ρ i y) * (ε / 4) := (Finset.sum_mul _ _ _).symm
      _ = ε / 4 := by rw [hsum1, one_mul]
  have htri : ‖liftCP (ψ (φ (evHom f))) - f‖ ≤
      ‖liftCP (ψ (φ (evHom f))) - liftCP (evHom f)‖ + ‖liftCP (evHom f) - f‖ := by
    have : liftCP (ψ (φ (evHom f))) - f =
        (liftCP (ψ (φ (evHom f))) - liftCP (evHom f)) + (liftCP (evHom f) - f) := by abel
    rw [this]; exact norm_add_le _ _
  change ‖liftCP (ψ (φ (evHom f))) - f‖ < ε
  linarith

end ContinuousMapAlgebra

end TruthMines.Core.OperatorTheory.OperatorAlgebras.Nuclearity
