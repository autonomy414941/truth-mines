module

public import TruthMines.Core.OperatorTheory.OperatorAlgebras.Nuclearity.CPAP
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.Nuclearity.Quasicentral

/-!
# The Choi–Effros Lifting Theorem

This module proves the Choi–Effros lifting theorem (Choi–Effros 1976, Theorem 3.10;
Arveson 1977, Theorem 6; Brown–Ozawa, Theorem C.3) for separable unital C*-algebras with the
completely positive approximation property (`HasCPAP`), with respect to any surjective unital
`*`-homomorphism `π : B →⋆ₐ[ℂ] Q` between unital C*-algebras.

Because Mathlib `v4.35.0` does not equip noncommutative C*-algebra quotients `B ⧸ J` with a
`CStarAlgebra` instance, the lifting theorems are stated for an arbitrary surjective unital
`*`-homomorphism `π : B →⋆ₐ[ℂ] Q` between unital C*-algebras (whose kernel is the closed
two-sided `*`-ideal `kerIdeal π`).

## Main Results

* `choi_effros_lift_matrix_cpc`: every CPC map `CStarMatrix (Fin n) (Fin n) ℂ →CP Q` lifts to a
  CPC map into `B` along a surjective `π : B →⋆ₐ[ℂ] Q`.
* `choi_effros_lift_matrix_ucp`: every UCP map `CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ →CP Q`
  lifts to a UCP map into `B` along a surjective `π : B →⋆ₐ[ℂ] Q`.
* `choi_effros_lifting_cpc`: every CPC map `φ : A →CP Q` from a separable unital C*-algebra with
  `HasCPAP A` lifts to a CPC map `Φ : A →CP B` with `π (Φ a) = φ a` for all `a`.
* `choi_effros_lifting_ucp`: every UCP map `φ : A →CP Q` from a separable unital C*-algebra with
  `HasCPAP A` into a nontrivial unital C*-algebra `Q` lifts to a UCP map `Φ : A →CP B` with
  `π (Φ a) = φ a` for all `a`.
* `choi_effros_lifting_starAlgHom`: every unital `*`-homomorphism `σ : A →⋆ₐ[ℂ] Q` from a
  separable unital C*-algebra with `HasCPAP A` into a nontrivial unital C*-algebra `Q` lifts to a
  UCP map `Φ : A →CP B` with `π (Φ a) = σ a` for all `a`.

## References

* M.-D. Choi and E. G. Effros, *The completely positive lifting problem for C*-algebras*,
  Ann. of Math. (2) 104 (1976), 585–609.
* W. Arveson, *Notes on extensions of C*-algebras*, Duke Math. J. 44 (1977), 329–355.
* N. P. Brown and N. Ozawa, *C*-Algebras and Finite-Dimensional Approximations*, Theorem C.3.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped BigOperators ComplexOrder InnerProductSpace CStarAlgebra

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.Nuclearity

open TruthMines.Core.OperatorTheory.OperatorAlgebras

section MatrixLifting

variable {B Q : Type*}
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]

/-- Unnormalized completely positive lift of `θ : CStarMatrix (Fin n) (Fin n) ℂ →CP Q` along a
surjective unital `*`-homomorphism `π : B →⋆ₐ[ℂ] Q`, via lifting the Choi matrix `C = x* x`. -/
private theorem exists_cp_lift_matrix {n : ℕ} (π : B →⋆ₐ[ℂ] Q) (hπ : Function.Surjective π)
    (θ : CStarMatrix (Fin n) (Fin n) ℂ →CP Q) :
    ∃ θ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP B,
      ∀ M : CStarMatrix (Fin n) (Fin n) ℂ, π (θ₀ M) = θ M := by
  let E : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin n) (Fin n) ℂ) :=
    CStarMatrix.ofMatrix fun i j => CStarMatrix.ofMatrix (Matrix.single i j (1 : ℂ))
  have hE_nonneg : 0 ≤ E := by
    let e := cstarMatrixNestedEquiv n n ℂ
    let peq := (cstarMatrixProdEquiv n n).symm
    rw [← NonUnitalStarAlgHom.map_le_map_iff (peq.toStarAlgHom.comp e.toStarAlgHom)
      (peq.injective.comp e.injective), map_zero, cstarMatrix_complex_nonneg_iff]
    intro z'
    let z : Fin n × Fin n → ℂ := fun p => z' (finProdFinEquiv p)
    have hre : ∑ a : Fin (n * n), ∑ b : Fin (n * n),
        star (z' a) * peq (e E) a b * z' b =
        ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
          star (z p) * e E p q * z q := by
      rw [← Equiv.sum_comp finProdFinEquiv]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Equiv.sum_comp finProdFinEquiv]
      refine Finset.sum_congr rfl fun q _ => ?_
      change star (z p) * e E (finProdFinEquiv.symm (finProdFinEquiv p))
          (finProdFinEquiv.symm (finProdFinEquiv q)) * z q =
        star (z p) * e E p q * z q
      simp
    have hsum : ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
        star (z p) * (e E) p q * z q =
        star (∑ i : Fin n, z (i, i)) * (∑ j : Fin n, z (j, j)) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i r : Fin n,
          ∑ q : Fin n × Fin n, star (z (i, r)) * (e E) (i, r) q * z q =
          if i = r then ∑ j : Fin n, star (z (i, i)) * z (j, j) else 0 := fun i r => by
        rw [Fintype.sum_prod_type]
        by_cases hir : i = r
        · subst hir
          rw [ite_eq_left rfl]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · change star (z (i, i)) * Matrix.single i j (1 : ℂ) i j * z (j, j) = _
            simp
          · intro s _ hsj
            change star (z (i, i)) * Matrix.single i j (1 : ℂ) i s * z (j, s) = 0
            simp [Matrix.single, hsj.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · rw [ite_eq_right hir]
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => ?_
          change star (z (i, r)) * Matrix.single i j (1 : ℂ) r s * z (j, s) = 0
          simp [Matrix.single, hir]
      calc ∑ i : Fin n, ∑ r : Fin n, ∑ q : Fin n × Fin n,
              star (z (i, r)) * (e E) (i, r) q * z q
          = ∑ i : Fin n, ∑ r : Fin n,
              if i = r then ∑ j : Fin n, star (z (i, i)) * z (j, j) else 0 :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => hinner i r
        _ = ∑ i : Fin n, ∑ j : Fin n, star (z (i, i)) * z (j, j) :=
            Finset.sum_congr rfl fun i _ => by simp
        _ = star (∑ i : Fin n, z (i, i)) * (∑ j : Fin n, z (j, j)) := by
            rw [star_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    change 0 ≤ ∑ a : Fin (n * n), ∑ b : Fin (n * n), star (z' a) * peq (e E) a b * z' b
    rw [hre, hsum]
    exact star_mul_self_nonneg _
  let C : CStarMatrix (Fin n) (Fin n) Q := E.map θ
  have hC_nonneg : 0 ≤ C := θ.map_cstarMatrix_nonneg E hE_nonneg
  have hcp_gram : ∀ y : CStarMatrix (Fin n) (Fin n) B,
      ∃ η : CStarMatrix (Fin n) (Fin n) ℂ →CP B,
        ∀ M : CStarMatrix (Fin n) (Fin n) ℂ,
          η M = ∑ i : Fin n, ∑ j : Fin n, M i j • (star y * y) i j := fun y => by
    let D : CStarMatrix (Fin n) (Fin n) B := star y * y
    let ηlin : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] B :=
      { toFun := fun M => ∑ i : Fin n, ∑ j : Fin n, M i j • D i j
        map_add' := fun M N => by
          simp only [CStarMatrix.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c M => by
          simp only [RingHom.id_apply, Finset.smul_sum, CStarMatrix.smul_apply, smul_eq_mul,
            mul_smul] }
    have hD_ent : ∀ i j : Fin n, D i j = ∑ l : Fin n, star (y l i) * y l j := fun i j => by
      dsimp only [D]
      rw [CStarMatrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => by rw [CStarMatrix.star_apply]
    refine ⟨cpOfUniversalKernel ηlin fun k M v => ?_, fun _ => rfl⟩
    suffices hgen : ∀ {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (ρ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : Fin k → H),
        0 ≤ ∑ p : Fin k, ∑ q : Fin k, ⟪v p, ρ (ηlin (star (M p) * M q)) (v q)⟫_ℂ from
      hgen (universalGNSRep B) v
    intro H _ _ _ ρ v
    have hterm : ∀ p q : Fin k,
        ⟪v p, ρ (ηlin (star (M p) * M q)) (v q)⟫_ℂ =
        ∑ l : Fin n, ∑ r : Fin n,
          ⟪∑ i : Fin n, M p r i • ρ (y l i) (v p),
            ∑ j : Fin n, M q r j • ρ (y l j) (v q)⟫_ℂ := fun p q => by
      have hM_ent : ∀ i j : Fin n,
          (star (M p) * M q) i j = ∑ r : Fin n, star (M p r i) * M q r j := fun i j => by
        rw [CStarMatrix.mul_apply]
        exact Finset.sum_congr rfl fun r _ => by rw [CStarMatrix.star_apply]
      change ⟪v p, ρ (∑ i : Fin n, ∑ j : Fin n, (star (M p) * M q) i j • D i j) (v q)⟫_ℂ = _
      rw [map_sum ρ, sum_apply, inner_sum]
      calc ∑ i : Fin n, ⟪v p, (ρ (∑ j : Fin n, (star (M p) * M q) i j • D i j)) (v q)⟫_ℂ
          = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ r : Fin n,
              star (M p r i) * M q r j * ⟪ρ (y l i) (v p), ρ (y l j) (v q)⟫_ℂ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum ρ, sum_apply, inner_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul ρ, smul_apply, inner_smul_right, hD_ent i j, map_sum ρ, sum_apply,
              inner_sum, hM_ent i j, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
            have hinner : ⟪v p, ρ (star (y l i) * y l j) (v q)⟫_ℂ =
                ⟪ρ (y l i) (v p), ρ (y l j) (v q)⟫_ℂ := by
              rw [map_mul ρ, map_star ρ, ContinuousLinearMap.star_eq_adjoint,
                mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
            rw [hinner]
        _ = ∑ l : Fin n, ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              star (M p r i) * M q r j * ⟪ρ (y l i) (v p), ρ (y l j) (v q)⟫_ℂ := by
            calc ∑ i, ∑ j, ∑ l, ∑ r,
                    star (M p r i) * M q r j * ⟪ρ (y l i) (v p), ρ (y l j) (v q)⟫_ℂ
                = ∑ i, ∑ l, ∑ j, ∑ r,
                    star (M p r i) * M q r j * ⟪ρ (y l i) (v p), ρ (y l j) (v q)⟫_ℂ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ l, ∑ i, ∑ j, ∑ r,
                    star (M p r i) * M q r j * ⟪ρ (y l i) (v p), ρ (y l j) (v q)⟫_ℂ :=
                  Finset.sum_comm
              _ = ∑ l, ∑ i, ∑ r, ∑ j,
                    star (M p r i) * M q r j * ⟪ρ (y l i) (v p), ρ (y l j) (v q)⟫_ℂ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ l, ∑ r, ∑ i, ∑ j,
                    star (M p r i) * M q r j * ⟪ρ (y l i) (v p), ρ (y l j) (v q)⟫_ℂ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l : Fin n, ∑ r : Fin n,
              ⟪∑ i : Fin n, M p r i • ρ (y l i) (v p),
                ∑ j : Fin n, M q r j • ρ (y l j) (v q)⟫_ℂ := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
            rw [sum_inner]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [inner_smul_left, inner_smul_right]
            change star (M p r i) * M q r j * _ = star (M p r i) * (M q r j * _)
            ring
    have hrew : ∑ p : Fin k, ∑ q : Fin k, ⟪v p, ρ (ηlin (star (M p) * M q)) (v q)⟫_ℂ =
        ∑ l : Fin n, ∑ r : Fin n,
          ⟪∑ p : Fin k, ∑ i : Fin n, M p r i • ρ (y l i) (v p),
            ∑ q : Fin k, ∑ j : Fin n, M q r j • ρ (y l j) (v q)⟫_ℂ := by
      calc ∑ p, ∑ q, ⟪v p, ρ (ηlin (star (M p) * M q)) (v q)⟫_ℂ
          = ∑ p, ∑ q, ∑ l, ∑ r,
              ⟪∑ i, M p r i • ρ (y l i) (v p), ∑ j, M q r j • ρ (y l j) (v q)⟫_ℂ :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hterm p q
        _ = ∑ l, ∑ r, ∑ p, ∑ q,
              ⟪∑ i, M p r i • ρ (y l i) (v p), ∑ j, M q r j • ρ (y l j) (v q)⟫_ℂ := by
            calc ∑ p, ∑ q, ∑ l, ∑ r,
                    ⟪∑ i, M p r i • ρ (y l i) (v p), ∑ j, M q r j • ρ (y l j) (v q)⟫_ℂ
                = ∑ p, ∑ l, ∑ q, ∑ r,
                    ⟪∑ i, M p r i • ρ (y l i) (v p), ∑ j, M q r j • ρ (y l j) (v q)⟫_ℂ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ l, ∑ p, ∑ q, ∑ r,
                    ⟪∑ i, M p r i • ρ (y l i) (v p), ∑ j, M q r j • ρ (y l j) (v q)⟫_ℂ :=
                  Finset.sum_comm
              _ = ∑ l, ∑ p, ∑ r, ∑ q,
                    ⟪∑ i, M p r i • ρ (y l i) (v p), ∑ j, M q r j • ρ (y l j) (v q)⟫_ℂ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ l, ∑ r, ∑ p, ∑ q,
                    ⟪∑ i, M p r i • ρ (y l i) (v p), ∑ j, M q r j • ρ (y l j) (v q)⟫_ℂ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l, ∑ r,
              ⟪∑ p, ∑ i, M p r i • ρ (y l i) (v p),
                ∑ q, ∑ j, M q r j • ρ (y l j) (v q)⟫_ℂ :=
            Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => by
              rw [sum_inner]
              exact Finset.sum_congr rfl fun p _ => (inner_sum _ _ _).symm
    rw [hrew]
    exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun r _ =>
      Complex.le_def.mpr ⟨inner_self_nonneg (𝕜 := ℂ), by
        simpa using (inner_self_im (𝕜 := ℂ) (∑ p : Fin k, ∑ i : Fin n, M p r i • ρ (y l i) (v p))).symm⟩
  have hlift : ∀ X : CStarMatrix (Fin n) (Fin n) Q, 0 ≤ X →
      ∃ θ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP B,
        ∀ M : CStarMatrix (Fin n) (Fin n) ℂ,
          π (θ₀ M) = ∑ i : Fin n, ∑ j : Fin n, M i j • X i j := fun X hX => by
    have hcl := StarOrderedRing.nonneg_iff.mp hX
    clear hX
    induction hcl using AddSubmonoid.closure_induction with
    | mem _ hmem =>
      obtain ⟨x, rfl⟩ := hmem
      have hy_ex : ∀ i j : Fin n, ∃ b : B, π b = x i j := fun i j => hπ (x i j)
      choose y_fn hy_fn using hy_ex
      let y : CStarMatrix (Fin n) (Fin n) B := CStarMatrix.ofMatrix y_fn
      obtain ⟨θ₀, hθ₀_eq⟩ := hcp_gram y
      refine ⟨θ₀, fun M => ?_⟩
      rw [hθ₀_eq M, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      congr 1
      change π ((star y * y) i j) = (star x * x) i j
      rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [CStarMatrix.star_apply, CStarMatrix.star_apply, map_mul, map_star]
      change star (π (y_fn l i)) * π (y_fn l j) = star (x l i) * x l j
      rw [hy_fn l i, hy_fn l j]
    | zero =>
      exact ⟨cpZero _ B, fun _ => by simp⟩
    | add X₁ X₂ _ _ h1 h2 =>
      obtain ⟨θ₁, hθ₁⟩ := h1
      obtain ⟨θ₂, hθ₂⟩ := h2
      refine ⟨cpAdd θ₁ θ₂, fun M => ?_⟩
      change π (θ₁ M + θ₂ M) = _
      rw [map_add, hθ₁ M, hθ₂ M]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      change M i j • X₁ i j + M i j • X₂ i j = M i j • (X₁ i j + X₂ i j)
      rw [smul_add]
  obtain ⟨θ₀, hθ₀⟩ := hlift C hC_nonneg
  refine ⟨θ₀, fun M => ?_⟩
  rw [hθ₀ M]
  have hM_sum : M = ∑ i : Fin n, ∑ j : Fin n, M i j • E i j := by
    ext p q
    have hsum_pq : ∀ (s : Finset (Fin n)) (f : Fin n → CStarMatrix (Fin n) (Fin n) ℂ),
        (∑ i ∈ s, f i) p q = ∑ i ∈ s, f i p q := fun s f => by
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact congr_arg ((f a p q) + ·) ih
    rw [hsum_pq]
    simp_rw [hsum_pq]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · change M p q = M p q * Matrix.single p q (1 : ℂ) p q; simp
      · intro j _ hj
        change M p j * Matrix.single p j (1 : ℂ) p q = 0; simp [Matrix.single, hj]
      · intro h; exact absurd (Finset.mem_univ q) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by
        change M i j * Matrix.single i j (1 : ℂ) p q = 0; simp [Matrix.single, hi]
    · intro h; exact absurd (Finset.mem_univ p) h
  calc ∑ i : Fin n, ∑ j : Fin n, M i j • C i j
      = ∑ i : Fin n, ∑ j : Fin n, M i j • θ (E i j) := rfl
    _ = θ (∑ i : Fin n, ∑ j : Fin n, M i j • E i j) := by
        simp only [map_sum, map_smul]
    _ = θ M := by rw [← hM_sum]

/-- **Matrix CPC lifting**: every CPC map `θ : CStarMatrix (Fin n) (Fin n) ℂ →CP Q` lifts to a
CPC map into `B` along any surjective unital `*`-homomorphism `π : B →⋆ₐ[ℂ] Q`. -/
theorem choi_effros_lift_matrix_cpc {n : ℕ} (π : B →⋆ₐ[ℂ] Q) (hπ : Function.Surjective π)
    (θ : CStarMatrix (Fin n) (Fin n) ℂ →CP Q) (hθ : IsCPC θ) :
    ∃ θ₁ : CStarMatrix (Fin n) (Fin n) ℂ →CP B,
      IsCPC θ₁ ∧ ∀ M : CStarMatrix (Fin n) (Fin n) ℂ, π (θ₁ M) = θ M := by
  obtain ⟨θ₀, hθ₀⟩ := exists_cp_lift_matrix π hπ θ
  let d : B := θ₀ 1
  have hd0 : 0 ≤ d := cpMap_map_one_nonneg θ₀
  have hπd_le : π d ≤ 1 := by
    rw [hθ₀ 1]
    exact (isCPC_iff_map_one_le_one θ).mp hθ
  have hπd0 : 0 ≤ π d := map_nonneg π hd0
  let f : ℝ → ℝ := fun t => (Real.sqrt (max t 1))⁻¹
  have hf_cont : Continuous f := by
    refine Continuous.inv₀ (by fun_prop) fun t => ?_
    exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right t 1)))
  let c : B := cfc f d
  have hc_sa : star c = c := by change star (cfc f d) = cfc f d; rw [← cfc_star]; simp
  have hπc : π c = 1 := by
    rcases subsingleton_or_nontrivial Q with _ | _
    · exact Subsingleton.elim _ _
    change π (cfc f d) = 1
    rw [π.map_cfc f d (ha := hd0.isSelfAdjoint) (hφa := hπd0.isSelfAdjoint)]
    have hcongr : cfc f (π d) = cfc (fun _ : ℝ => (1 : ℝ)) (π d) :=
      cfc_congr fun t ht => by
        have ht1 : t ≤ 1 :=
          (le_abs_self t).trans <| by
            rw [← Real.norm_eq_abs]
            exact (spectrum.norm_le_norm_of_mem ht).trans
              ((CStarAlgebra.norm_le_one_iff_of_nonneg (π d) hπd0).mpr hπd_le)
        simp [f, max_eq_right ht1]
    rw [hcongr, cfc_const_one ℝ (π d)]
  let θ₁ : CStarMatrix (Fin n) (Fin n) ℂ →CP B := cpConj c θ₀
  refine ⟨θ₁, ?_, fun M => ?_⟩
  · rw [isCPC_iff_map_one_le_one]
    have heq : θ₁ 1 = cfc (fun t : ℝ => f t * t * f t) d := by
      have hid : cfc (id : ℝ → ℝ) d = d := cfc_id ℝ d
      have h1 : c * d = cfc (fun t : ℝ => f t * t) d := by
        calc c * d = cfc f d * cfc (id : ℝ → ℝ) d := by rw [hid]
          _ = cfc (fun t : ℝ => f t * t) d :=
            (cfc_mul f id d hf_cont.continuousOn continuous_id.continuousOn).symm
      change star c * d * c = _
      rw [hc_sa, h1]
      exact (cfc_mul (fun t : ℝ => f t * t) f d
        (hf_cont.mul continuous_id).continuousOn hf_cont.continuousOn).symm
    rw [heq, ← sub_nonneg, ← cfc_const_one ℝ d,
      ← cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => f t * t * f t) d
        continuous_const.continuousOn ((hf_cont.mul continuous_id).mul hf_cont).continuousOn]
    refine cfc_nonneg fun t ht => ?_
    have ht0 : 0 ≤ t := (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) d hd0.isSelfAdjoint).mp hd0 t ht
    have hmax_pos : 0 < max t 1 := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
    have hsq : f t * f t = (max t 1)⁻¹ := by
      dsimp only [f]
      rw [← mul_inv, Real.mul_self_sqrt hmax_pos.le]
    have hprod : f t * t * f t = t * (max t 1)⁻¹ := by
      calc f t * t * f t = t * (f t * f t) := by ring
        _ = t * (max t 1)⁻¹ := by rw [hsq]
    rw [hprod]
    have hle : t * (max t 1)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hmax_pos, one_mul]
      exact le_max_left t 1
    linarith
  · change π (star c * θ₀ M * c) = θ M
    rw [map_mul, map_mul, map_star, hπc, star_one, one_mul, mul_one, hθ₀ M]

/-- **Matrix UCP lifting**: every UCP map `θ : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ →CP Q`
lifts to a UCP map into `B` along any surjective unital `*`-homomorphism `π : B →⋆ₐ[ℂ] Q`. -/
theorem choi_effros_lift_matrix_ucp {n : ℕ} (π : B →⋆ₐ[ℂ] Q) (hπ : Function.Surjective π)
    (θ : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ →CP Q) (hθ : IsUCP θ) :
    ∃ θ₁ : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ →CP B,
      IsUCP θ₁ ∧ ∀ M : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ, π (θ₁ M) = θ M := by
  obtain ⟨θ₀, hθ₀⟩ := exists_cp_lift_matrix π hπ θ
  let d : B := θ₀ 1
  have hd0 : 0 ≤ d := cpMap_map_one_nonneg θ₀
  have hπd : π d = 1 := by rw [hθ₀ 1]; exact hθ
  let r : B := 1 - d
  have hr_sa : IsSelfAdjoint r := (IsSelfAdjoint.one B).sub hd0.isSelfAdjoint
  have hπr : π r = 0 := by change π (1 - d) = 0; rw [map_sub, map_one, hπd, sub_self]
  let rpos : B := cfc (fun t : ℝ => max t 0) r
  let rneg : B := cfc (fun t : ℝ => max (-t) 0) r
  have hrpos0 : 0 ≤ rpos := cfc_nonneg fun t _ => le_max_right t 0
  have hrneg0 : 0 ≤ rneg := cfc_nonneg fun t _ => le_max_right (-t) 0
  have hπrpos : π rpos = 0 := by
    rcases subsingleton_or_nontrivial Q with _ | _
    · exact Subsingleton.elim _ _
    change π (cfc (fun t : ℝ => max t 0) r) = 0
    rw [π.map_cfc (fun t : ℝ => max t 0) r (ha := hr_sa) (hφa := by rw [hπr]; exact IsSelfAdjoint.zero Q), hπr]
    have hcongr : cfc (fun t : ℝ => max t 0) (0 : Q) = cfc (fun _ : ℝ => (0 : ℝ)) (0 : Q) :=
      cfc_congr fun t ht => by
        have ht0 : t = 0 := by
          rw [spectrum.zero_eq] at ht
          exact Set.mem_singleton_iff.mp ht
        simp [ht0]
    rw [hcongr, cfc_const_zero]
  let h : B := d + rpos
  have hh_ge_one : (1 : B) ≤ h := by
    have hdiff : rpos - r = rneg := by
      have hrew : cfc (fun t : ℝ => max t 0) r - r =
          cfc (fun t : ℝ => max t 0) r - cfc (id : ℝ → ℝ) r := by
        rw [cfc_id ℝ r]
      change cfc (fun t : ℝ => max t 0) r - r = cfc (fun t : ℝ => max (-t) 0) r
      rw [hrew, ← cfc_sub (fun t : ℝ => max t 0) id r
        (continuous_id.max continuous_const).continuousOn continuous_id.continuousOn]
      refine cfc_congr fun t _ => ?_
      change max t 0 - t = max (-t) 0
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht, max_eq_left (by linarith)]; ring
      · rw [max_eq_left ht, max_eq_right (by linarith)]; ring
    have heq : h - 1 = rneg := by
      dsimp only [h, r] at hdiff ⊢
      calc d + rpos - 1 = rpos - (1 - d) := by abel
        _ = rneg := hdiff
    rw [← sub_nonneg, heq]
    exact hrneg0
  have hh_spec : ∀ t ∈ spectrum ℝ h, 1 ≤ t := fun t ht => by
    have hmem : t - 1 ∈ spectrum ℝ (h - 1) := by
      rw [spectrum.mem_iff] at ht ⊢
      have heq : algebraMap ℝ B (t - 1) - (h - 1) = algebraMap ℝ B t - h := by
        simp only [Algebra.algebraMap_eq_smul_one, sub_smul, one_smul]
        abel
      rwa [heq]
    have hnn := (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) (h - 1) (sub_nonneg.mpr hh_ge_one).isSelfAdjoint).mp
      (sub_nonneg.mpr hh_ge_one) (t - 1) hmem
    linarith
  have hh0 : 0 ≤ h := zero_le_one.trans hh_ge_one
  let f : ℝ → ℝ := fun t => (Real.sqrt (max t 1))⁻¹
  have hf_cont : Continuous f := by
    refine Continuous.inv₀ (by fun_prop) fun t => ?_
    exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right t 1)))
  let c : B := cfc f h
  have hc_sa : star c = c := by change star (cfc f h) = cfc f h; rw [← cfc_star]; simp
  have hπh : π h = 1 := by change π (d + rpos) = 1; rw [map_add, hπd, hπrpos, add_zero]
  have hπc : π c = 1 := by
    rcases subsingleton_or_nontrivial Q with _ | _
    · exact Subsingleton.elim _ _
    change π (cfc f h) = 1
    rw [π.map_cfc f h (hf := hf_cont.continuousOn) (ha := hh0.isSelfAdjoint) (hφa := by rw [hπh]; exact IsSelfAdjoint.one Q), hπh]
    have hcongr : cfc f (1 : Q) = cfc (fun _ : ℝ => (1 : ℝ)) (1 : Q) :=
      cfc_congr fun t ht => by
        have ht1 : t = 1 := by
          rw [spectrum.mem_iff] at ht
          by_contra hne
          apply ht
          rw [show algebraMap ℝ Q t - 1 = algebraMap ℝ Q (t - 1) by rw [map_sub, map_one]]
          exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map (algebraMap ℝ Q)
        simp [f, ht1]
    rw [hcongr, cfc_const_one ℝ (1 : Q)]
  have hc_rpos_nonneg : 0 ≤ star c * rpos * c := by
    obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hrpos0
    have heq : star c * rpos * c = star (s * c) * (s * c) := by
      rw [hs, star_mul]; noncomm_ring
    rw [heq]
    exact star_mul_self_nonneg _
  let θ₁ : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ →CP B :=
    cpAdd (cpConj c θ₀) (cpRankOne (normTraceState n) hc_rpos_nonneg)
  refine ⟨θ₁, ?_, fun M => ?_⟩
  · change star c * d * c + normTraceState n 1 • (star c * rpos * c) = 1
    rw [(isState_normTraceState n).map_one, one_smul]
    have hsum : star c * d * c + star c * rpos * c = star c * h * c := by
      dsimp only [h]; rw [mul_add, add_mul]
    have hmul_eq : c * h * c = cfc (fun t : ℝ => f t * t * f t) h := by
      have hid : cfc (id : ℝ → ℝ) h = h := cfc_id ℝ h
      have h1 : c * h = cfc (fun t : ℝ => f t * t) h := by
        calc c * h = cfc f h * cfc (id : ℝ → ℝ) h := by rw [hid]
          _ = cfc (fun t : ℝ => f t * t) h :=
            (cfc_mul f id h hf_cont.continuousOn continuous_id.continuousOn).symm
      rw [h1]
      exact (cfc_mul (fun t : ℝ => f t * t) f h
        (hf_cont.mul continuous_id).continuousOn hf_cont.continuousOn).symm
    rw [hsum, hc_sa, hmul_eq]
    have hcongr : cfc (fun t : ℝ => f t * t * f t) h = cfc (fun _ : ℝ => (1 : ℝ)) h :=
      cfc_congr fun t ht => by
        have ht1 : 1 ≤ t := hh_spec t ht
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
        dsimp only [f]
        rw [max_eq_left ht1]
        have hsq : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt ht_pos.le]
        calc (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹ = t * ((Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) := by
              ring
          _ = t * t⁻¹ := by rw [hsq]
          _ = 1 := mul_inv_cancel₀ ht_pos.ne'
    rw [hcongr, cfc_const_one ℝ h (ha := hh0.isSelfAdjoint)]
  · change π (star c * θ₀ M * c + normTraceState n M • (star c * rpos * c)) = θ M
    rw [map_add, map_mul, map_mul, map_star, map_smul, map_mul, map_mul, map_star,
      hπc, hπrpos, star_one, one_mul, mul_one, mul_zero, zero_mul, smul_zero, add_zero, hθ₀ M]

end MatrixLifting

section LiftingTheorem

variable {A B Q : Type*}
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]

/-- Arveson's telescopic lifting engine (Arveson 1977, Theorem 6): for a separable unital
C*-algebra `A` and a surjective unital `*`-homomorphism `π : B →⋆ₐ[ℂ] Q`, any CPC map `φ : A →CP Q`
in the pointwise-norm closure of CPC-liftable (resp. UCP-liftable) maps admits a global CPC (resp.
UCP) lift `Φ : A →CP B` with `π (Φ a) = φ a` for all `a : A`. -/
private theorem choi_effros_lift_of_approx
    [TopologicalSpace.SeparableSpace A]
    (π : B →⋆ₐ[ℂ] Q) (φ : A →CP Q) (hφ : IsCPC φ)
    (unital : Bool)
    (happrox : ∀ (F : Finset A) {ε : ℝ}, 0 < ε →
      ∃ ψ : A →CP B, (if unital then IsUCP ψ else IsCPC ψ) ∧
        ∀ a ∈ F, ‖π (ψ a) - φ a‖ < ε) :
    ∃ Φ : A →CP B, (if unital then IsUCP Φ else IsCPC Φ) ∧ ∀ a : A, π (Φ a) = φ a := by
  have : Nonempty A := ⟨0⟩
  obtain ⟨a_seq, hdense⟩ := TopologicalSpace.exists_dense_seq A
  have hψ_cpc : ∀ ψ : A →CP B, (if unital then IsUCP ψ else IsCPC ψ) → IsCPC ψ := by
    intro ψ hψ
    cases unital
    · exact hψ
    · exact hψ.isCPC
  let η_step : ℕ → ℝ := fun m => (2 : ℝ)⁻¹ ^ (m + 2)
  have hη_pos : ∀ m : ℕ, 0 < η_step m := fun m => by dsimp only [η_step]; positivity
  -- Choose approximating lifts `ψ m` with `‖π (ψ m (a_seq k)) - φ (a_seq k)‖ < 2^{-(m+2)}` for `k ≤ m`.
  have hψ_ex : ∀ m : ℕ, ∃ ψ : A →CP B, (if unital then IsUCP ψ else IsCPC ψ) ∧
      ∀ k ≤ m, ‖π (ψ (a_seq k)) - φ (a_seq k)‖ < η_step m := fun m => by
    classical
    obtain ⟨ψ, hψ, hψ_app⟩ := happrox ((Finset.range (m + 1)).image a_seq) (hη_pos m)
    exact ⟨ψ, hψ, fun k hk => hψ_app _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))⟩
  choose ψ hψ_prop hψ_app using hψ_ex
  -- Inductive step: given `ρ_m`, build `ρ_{m+1}` via a quasicentral approximate unit element `e_m`.
  have hstep_ex : ∀ (m : ℕ) (ρm : A →CP B),
      (if unital then IsUCP ρm else IsCPC ρm) →
      (∀ k ≤ m, ‖π (ρm (a_seq k)) - φ (a_seq k)‖ < η_step m) →
      ∃ ρnext : A →CP B,
        (if unital then IsUCP ρnext else IsCPC ρnext) ∧
        (∀ k ≤ m + 1, ‖π (ρnext (a_seq k)) - φ (a_seq k)‖ < η_step (m + 1)) ∧
        (∀ k ≤ m, ‖ρnext (a_seq k) - ρm (a_seq k)‖ ≤ 2 * (2 : ℝ)⁻¹ ^ m) := by
    intro m ρm hρm_prop hρm_app
    classical
    let g1 : ℝ → ℝ := fun t => Real.sqrt (1 - t)
    let g2 : ℝ → ℝ := Real.sqrt
    have hg1_cont : ContinuousOn g1 (Set.Icc 0 1) := by fun_prop
    have hg2_cont : ContinuousOn g2 (Set.Icc 0 1) := by fun_prop
    have hj_ex : ∀ k : Fin (m + 1), ∃ (j₀ : kerIdeal π) (η : ℝ), 0 < η ∧
        ∀ e : kerIdeal π, 0 ≤ e → ‖e‖ ≤ 1 → ‖((1 : B) - (e : B)) * (j₀ : B)‖ < η →
          ‖cfc g1 (e : B) * (ψ (m + 1) (a_seq k.1) - ρm (a_seq k.1)) * cfc g1 (e : B)‖ ≤
            ‖π (ψ (m + 1) (a_seq k.1) - ρm (a_seq k.1))‖ + η_step m := fun k =>
      norm_sqrt_one_sub_mul_le π (ψ (m + 1) (a_seq k.1) - ρm (a_seq k.1)) (hη_pos m)
    choose j_fn η_j hη_j_pos hnorm_j using hj_ex
    have hc1_ex : ∀ k : Fin (m + 1), ∃ δ > 0,
        ∀ e : B, 0 ≤ e → ‖e‖ ≤ 1 → ‖e * ρm (a_seq k.1) - ρm (a_seq k.1) * e‖ < δ →
          ‖cfc g1 e * ρm (a_seq k.1) - ρm (a_seq k.1) * cfc g1 e‖ < η_step m := fun k =>
      cfc_commutator_lt (ρm (a_seq k.1)) hg1_cont (hη_pos m)
    choose δ1 hδ1_pos hc1 using hc1_ex
    have hc2_ex : ∀ k : Fin (m + 1), ∃ δ > 0,
        ∀ e : B, 0 ≤ e → ‖e‖ ≤ 1 → ‖e * ρm (a_seq k.1) - ρm (a_seq k.1) * e‖ < δ →
          ‖cfc g2 e * ρm (a_seq k.1) - ρm (a_seq k.1) * cfc g2 e‖ < η_step m := fun k =>
      cfc_commutator_lt (ρm (a_seq k.1)) hg2_cont (hη_pos m)
    choose δ2 hδ2_pos hc2 using hc2_ex
    let ε_k : Fin (m + 1) → ℝ := fun k => min (η_j k) (min (δ1 k) (δ2 k))
    have hε_k_pos : ∀ k : Fin (m + 1), 0 < ε_k k := fun k =>
      lt_min (hη_j_pos k) (lt_min (hδ1_pos k) (hδ2_pos k))
    let ε_m : ℝ := Finset.univ.inf' Finset.univ_nonempty ε_k
    have hε_m_pos : 0 < ε_m := by
      rw [Finset.lt_inf'_iff]
      exact fun k _ => hε_k_pos k
    let F : Finset B := Finset.univ.image fun k : Fin (m + 1) => ρm (a_seq k.1)
    let FJ : Finset (kerIdeal π) := Finset.univ.image j_fn
    obtain ⟨e, _, he0, he1, heFJ, _, heF⟩ :=
      exists_quasicentral_approx π F FJ (u₀ := 0) le_rfl (by simp) hε_m_pos
    let s : B := cfc g1 (e : B)
    let t : B := cfc g2 (e : B)
    rcases subsingleton_or_nontrivial B with _ | _
    · have : Subsingleton Q :=
        subsingleton_of_zero_eq_one (by rw [← map_zero π, ← map_one π, Subsingleton.elim (0 : B) 1])
      exact ⟨cpZero A B, by
          cases unital
          · intro a; change ‖(0 : B)‖ ≤ ‖a‖; rw [norm_zero]; exact norm_nonneg a
          · exact Subsingleton.elim _ _,
        fun _ _ => by rw [Subsingleton.elim (π (cpZero A B _) - φ _) 0, norm_zero]; exact hη_pos (m + 1),
        fun _ _ => by rw [Subsingleton.elim (cpZero A B _ - ρm _) 0, norm_zero]; positivity⟩
    have he0B : (0 : B) ≤ (e : B) := he0
    have hspec_e : spectrum ℝ (e : B) ⊆ Set.Icc 0 1 := fun u hu =>
      ⟨(StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) (e : B) he0B.isSelfAdjoint).mp he0B u hu,
        (le_abs_self u).trans <| by
          simpa [Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem hu).trans he1⟩
    have hg1_cont' : Continuous g1 := by fun_prop
    have hg2_cont' : Continuous g2 := by fun_prop
    have hs_sa : star s = s := by change star (cfc g1 (e : B)) = cfc g1 (e : B); rw [← cfc_star]; simp
    have ht_sa : star t = t := by change star (cfc g2 (e : B)) = cfc g2 (e : B); rw [← cfc_star]; simp
    have hs_sq : s * s = 1 - (e : B) := by
      have h1 : cfc g1 (e : B) * cfc g1 (e : B) = cfc (fun u : ℝ => g1 u * g1 u) (e : B) :=
        (cfc_mul g1 g1 (e : B) hg1_cont'.continuousOn hg1_cont'.continuousOn).symm
      have h2 : cfc (fun u : ℝ => g1 u * g1 u) (e : B) = cfc (fun u : ℝ => (1 : ℝ) - id u) (e : B) :=
        cfc_congr fun u hu => Real.mul_self_sqrt (sub_nonneg.mpr (hspec_e hu).2)
      calc s * s = cfc (fun u : ℝ => (1 : ℝ) - id u) (e : B) := h1.trans h2
        _ = cfc (fun _ : ℝ => (1 : ℝ)) (e : B) - cfc (id : ℝ → ℝ) (e : B) :=
            cfc_sub (fun _ : ℝ => (1 : ℝ)) id (e : B) continuous_const.continuousOn continuous_id.continuousOn
        _ = 1 - (e : B) := by rw [cfc_const_one ℝ (e : B) (ha := he0B.isSelfAdjoint), cfc_id ℝ (e : B) (ha := he0B.isSelfAdjoint)]
    have ht_sq : t * t = (e : B) := by
      have h1 : cfc g2 (e : B) * cfc g2 (e : B) = cfc (fun u : ℝ => g2 u * g2 u) (e : B) :=
        (cfc_mul g2 g2 (e : B) hg2_cont'.continuousOn hg2_cont'.continuousOn).symm
      have h2 : cfc (fun u : ℝ => g2 u * g2 u) (e : B) = cfc (id : ℝ → ℝ) (e : B) :=
        cfc_congr fun u hu => Real.mul_self_sqrt (hspec_e hu).1
      exact (h1.trans h2).trans (cfc_id ℝ (e : B) (ha := he0B.isSelfAdjoint))
    have hs_norm : ‖s‖ ≤ 1 := by
      refine norm_cfc_le zero_le_one fun u hu => ?_
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (by linarith [(hspec_e hu).1])
    have ht_norm : ‖t‖ ≤ 1 := by
      refine norm_cfc_le zero_le_one fun u hu => ?_
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (hspec_e hu).2
    have hπs : π s = 1 := by
      rcases subsingleton_or_nontrivial Q with _ | _
      · exact Subsingleton.elim _ _
      change π (cfc g1 (e : B)) = 1
      rw [π.map_cfc g1 (e : B) (ha := he0B.isSelfAdjoint) (hφa := by rw [show π (e : B) = 0 from e.2]; exact IsSelfAdjoint.zero Q), show π (e : B) = 0 from e.2]
      have hcongr : cfc g1 (0 : Q) = cfc (fun _ : ℝ => (1 : ℝ)) (0 : Q) :=
        cfc_congr fun u hu => by
          have : u = 0 := by
            rw [spectrum.zero_eq] at hu
            exact Set.mem_singleton_iff.mp hu
          simp [g1, this]
      rw [hcongr, cfc_const_one ℝ (0 : Q)]
    have hπt : π t = 0 := by
      rcases subsingleton_or_nontrivial Q with _ | _
      · exact Subsingleton.elim _ _
      change π (cfc g2 (e : B)) = 0
      rw [π.map_cfc g2 (e : B) (ha := he0B.isSelfAdjoint) (hφa := by rw [show π (e : B) = 0 from e.2]; exact IsSelfAdjoint.zero Q), show π (e : B) = 0 from e.2]
      have hcongr : cfc g2 (0 : Q) = cfc (fun _ : ℝ => (0 : ℝ)) (0 : Q) :=
        cfc_congr fun u hu => by
          have : u = 0 := by
            rw [spectrum.zero_eq] at hu
            exact Set.mem_singleton_iff.mp hu
          simp [g2, this]
      rw [hcongr, cfc_const_zero]
    let ρnext : A →CP B := cpAdd (cpConj s (ψ (m + 1))) (cpConj t ρm)
    have hρnext_prop : if unital then IsUCP ρnext else IsCPC ρnext := by
      cases hu : unital
      · rw [isCPC_iff_map_one_le_one]
        have h1 : ψ (m + 1) 1 ≤ 1 := (isCPC_iff_map_one_le_one _).mp (by have h := hψ_prop (m + 1); rw [hu] at h; exact h)
        have h2 : ρm 1 ≤ 1 := (isCPC_iff_map_one_le_one _).mp (by have h := hρm_prop; rw [hu] at h; exact h)
        change star s * ψ (m + 1) 1 * s + star t * ρm 1 * t ≤ 1
        have hle1 : star s * ψ (m + 1) 1 * s ≤ star s * (1 : B) * s := by
          rw [← sub_nonneg]
          obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr h1)
          rw [show star s * 1 * s - star s * ψ (m + 1) 1 * s = star (c * s) * (c * s) by
            rw [← sub_mul, ← mul_sub, hc, star_mul]; noncomm_ring]
          exact star_mul_self_nonneg _
        have hle2 : star t * ρm 1 * t ≤ star t * (1 : B) * t := by
          rw [← sub_nonneg]
          obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr h2)
          rw [show star t * 1 * t - star t * ρm 1 * t = star (c * t) * (c * t) by
            rw [← sub_mul, ← mul_sub, hc, star_mul]; noncomm_ring]
          exact star_mul_self_nonneg _
        calc star s * ψ (m + 1) 1 * s + star t * ρm 1 * t
            ≤ star s * 1 * s + star t * 1 * t := add_le_add hle1 hle2
          _ = s * s + t * t := by rw [hs_sa, ht_sa, mul_one, mul_one]
          _ = (1 - (e : B)) + (e : B) := by rw [hs_sq, ht_sq]
          _ = 1 := by abel
      · change star s * ψ (m + 1) 1 * s + star t * ρm 1 * t = 1
        have h1 : ψ (m + 1) 1 = 1 := (by have h := hψ_prop (m + 1); rw [hu] at h; exact h)
        have h2 : ρm 1 = 1 := (by have h := hρm_prop; rw [hu] at h; exact h)
        rw [h1, h2, hs_sa, ht_sa, mul_one, mul_one, hs_sq, ht_sq, sub_add_cancel]
    have hρnext_π : ∀ a : A, π (ρnext a) = π (ψ (m + 1) a) := fun a => by
      change π (star s * ψ (m + 1) a * s + star t * ρm a * t) = π (ψ (m + 1) a)
      rw [map_add, map_mul, map_mul, map_star, map_mul, map_mul, map_star,
        hπs, hπt, star_one, one_mul, mul_one, star_zero, zero_mul, zero_mul, add_zero]
    refine ⟨ρnext, hρnext_prop, fun k hk => by rw [hρnext_π]; exact hψ_app (m + 1) k hk, ?_⟩
    intro k hk
    let kf : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hε_le : ε_m ≤ ε_k kf := Finset.inf'_le _ (Finset.mem_univ kf)
    have hjej : ‖((1 : B) - (e : B)) * (j_fn kf : B)‖ < η_j kf := by
      have heq : ((1 : B) - (e : B)) * (j_fn kf : B) = -((e : B) * (j_fn kf : B) - (j_fn kf : B)) := by
        noncomm_ring
      rw [heq, norm_neg]
      exact (heFJ (j_fn kf) (Finset.mem_image_of_mem _ (Finset.mem_univ kf))).trans_le
        (hε_le.trans (min_le_left _ _))
    have hcomm_e : ‖(e : B) * ρm (a_seq k) - ρm (a_seq k) * (e : B)‖ < min (δ1 kf) (δ2 kf) :=
      (heF (ρm (a_seq k)) (Finset.mem_image_of_mem _ (Finset.mem_univ kf))).trans_le
        (hε_le.trans (min_le_right _ _))
    have hcs1 : ‖s * ρm (a_seq k) - ρm (a_seq k) * s‖ < η_step m :=
      hc1 kf (e : B) he0 he1 (hcomm_e.trans_le (min_le_left _ _))
    have hcs2 : ‖t * ρm (a_seq k) - ρm (a_seq k) * t‖ < η_step m :=
      hc2 kf (e : B) he0 he1 (hcomm_e.trans_le (min_le_right _ _))
    have hq_norm : ‖s * (ψ (m + 1) (a_seq k) - ρm (a_seq k)) * s‖ ≤
        ‖π (ψ (m + 1) (a_seq k) - ρm (a_seq k))‖ + η_step m :=
      hnorm_j kf e he0 he1 hjej
    have hπ_diff : ‖π (ψ (m + 1) (a_seq k) - ρm (a_seq k))‖ ≤ η_step (m + 1) + η_step m := by
      rw [map_sub]
      calc ‖π (ψ (m + 1) (a_seq k)) - π (ρm (a_seq k))‖
          = ‖(π (ψ (m + 1) (a_seq k)) - φ (a_seq k)) - (π (ρm (a_seq k)) - φ (a_seq k))‖ := by abel_nf
        _ ≤ ‖π (ψ (m + 1) (a_seq k)) - φ (a_seq k)‖ + ‖π (ρm (a_seq k)) - φ (a_seq k)‖ :=
            norm_sub_le _ _
        _ ≤ η_step (m + 1) + η_step m :=
            add_le_add (hψ_app (m + 1) k (Nat.le_succ_of_le hk)).le (hρm_app k hk).le
    have hdecomp : ρnext (a_seq k) - ρm (a_seq k) =
        s * (ψ (m + 1) (a_seq k) - ρm (a_seq k)) * s +
        s * (ρm (a_seq k) * s - s * ρm (a_seq k)) +
        t * (ρm (a_seq k) * t - t * ρm (a_seq k)) := by
      change star s * ψ (m + 1) (a_seq k) * s + star t * ρm (a_seq k) * t - ρm (a_seq k) = _
      rw [hs_sa, ht_sa]
      have h1 : s * (ρm (a_seq k) * s) + t * (ρm (a_seq k) * t) - ρm (a_seq k) =
          s * (ρm (a_seq k) * s - s * ρm (a_seq k)) +
          t * (ρm (a_seq k) * t - t * ρm (a_seq k)) := by
        calc s * (ρm (a_seq k) * s) + t * (ρm (a_seq k) * t) - ρm (a_seq k)
            = s * (ρm (a_seq k) * s) + t * (ρm (a_seq k) * t) -
              ((s * s + t * t) * ρm (a_seq k)) := by
                rw [hs_sq, ht_sq, sub_add_cancel, one_mul]
          _ = s * (ρm (a_seq k) * s - s * ρm (a_seq k)) +
              t * (ρm (a_seq k) * t - t * ρm (a_seq k)) := by noncomm_ring
      calc s * ψ (m + 1) (a_seq k) * s + t * ρm (a_seq k) * t - ρm (a_seq k)
          = s * (ψ (m + 1) (a_seq k) - ρm (a_seq k)) * s +
            (s * (ρm (a_seq k) * s) + t * (ρm (a_seq k) * t) - ρm (a_seq k)) := by noncomm_ring
        _ = _ := by rw [h1]; abel
    have ht1 : ‖s * (ρm (a_seq k) * s - s * ρm (a_seq k))‖ ≤ η_step m := by
      calc ‖s * (ρm (a_seq k) * s - s * ρm (a_seq k))‖
          ≤ ‖s‖ * ‖ρm (a_seq k) * s - s * ρm (a_seq k)‖ := norm_mul_le _ _
        _ ≤ 1 * η_step m := by
            rw [norm_sub_rev]
            exact mul_le_mul hs_norm hcs1.le (norm_nonneg _) zero_le_one
        _ = η_step m := one_mul _
    have ht2 : ‖t * (ρm (a_seq k) * t - t * ρm (a_seq k))‖ ≤ η_step m := by
      calc ‖t * (ρm (a_seq k) * t - t * ρm (a_seq k))‖
          ≤ ‖t‖ * ‖ρm (a_seq k) * t - t * ρm (a_seq k)‖ := norm_mul_le _ _
        _ ≤ 1 * η_step m := by
            rw [norm_sub_rev]
            exact mul_le_mul ht_norm hcs2.le (norm_nonneg _) zero_le_one
        _ = η_step m := one_mul _
    rw [hdecomp]
    calc ‖s * (ψ (m + 1) (a_seq k) - ρm (a_seq k)) * s +
            s * (ρm (a_seq k) * s - s * ρm (a_seq k)) +
            t * (ρm (a_seq k) * t - t * ρm (a_seq k))‖
        ≤ ‖s * (ψ (m + 1) (a_seq k) - ρm (a_seq k)) * s‖ +
          ‖s * (ρm (a_seq k) * s - s * ρm (a_seq k))‖ +
          ‖t * (ρm (a_seq k) * t - t * ρm (a_seq k))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (η_step (m + 1) + η_step m + η_step m) + η_step m + η_step m :=
          add_le_add (add_le_add (hq_norm.trans (add_le_add hπ_diff le_rfl)) ht1) ht2
      _ ≤ 2 * (2 : ℝ)⁻¹ ^ m := by
          dsimp only [η_step]
          have : (2 : ℝ)⁻¹ ^ m > 0 := by positivity
          have h1 : (2 : ℝ)⁻¹ ^ (m + 2) = (4⁻¹ : ℝ) * (2 : ℝ)⁻¹ ^ m := by ring
          have h2 : (2 : ℝ)⁻¹ ^ (m + 1 + 2) = (8⁻¹ : ℝ) * (2 : ℝ)⁻¹ ^ m := by ring
          rw [h1, h2]
          linarith
  -- Construct the sequence `ρ : ℕ → A →CP B` inductively using `Subtype`.
  let Step (m : ℕ) :=
    {ρ : A →CP B // (if unital then IsUCP ρ else IsCPC ρ) ∧
      ∀ k ≤ m, ‖π (ρ (a_seq k)) - φ (a_seq k)‖ < η_step m}
  let recSeq : ∀ m : ℕ, Step m := fun m =>
    Nat.rec
      ⟨ψ 0, hψ_prop 0, hψ_app 0⟩
      (fun m prev =>
        let h := hstep_ex m prev.1 prev.2.1 prev.2.2
        ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩)
      m
  let ρ : ℕ → A →CP B := fun m => (recSeq m).1
  have hρ_prop : ∀ m : ℕ, if unital then IsUCP (ρ m) else IsCPC (ρ m) := fun m => (recSeq m).2.1
  have hρ_cpc : ∀ m : ℕ, IsCPC (ρ m) := fun m => hψ_cpc (ρ m) (hρ_prop m)
  have hρ_πapp : ∀ m k : ℕ, k ≤ m → ‖π (ρ m (a_seq k)) - φ (a_seq k)‖ < η_step m :=
    fun m k hk => (recSeq m).2.2 k hk
  have hρ_step : ∀ m k : ℕ, k ≤ m → ‖ρ (m + 1) (a_seq k) - ρ m (a_seq k)‖ ≤ 2 * (2 : ℝ)⁻¹ ^ m :=
    fun m k hk => (hstep_ex m (recSeq m).1 (recSeq m).2.1 (recSeq m).2.2).choose_spec.2.2 k hk
  -- Cauchy on the dense sequence `{a_seq k}`.
  have hcauchy_seq : ∀ k : ℕ, CauchySeq (fun m => ρ m (a_seq k)) := fun k => by
    have hshift : CauchySeq (fun n => ρ (k + n) (a_seq k)) := by
      refine cauchySeq_of_le_geometric (2⁻¹ : ℝ) (2 * (2 : ℝ)⁻¹ ^ k) (by norm_num) fun n => ?_
      rw [dist_eq_norm, norm_sub_rev]
      calc ‖ρ (k + n + 1) (a_seq k) - ρ (k + n) (a_seq k)‖
          ≤ 2 * (2 : ℝ)⁻¹ ^ (k + n) := hρ_step (k + n) k (Nat.le_add_right k n)
        _ = 2 * (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ n := by rw [pow_add]; ring
    rw [Metric.cauchySeq_iff] at hshift ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hshift ε hε
    refine ⟨k + N, fun m₁ hm₁ m₂ hm₂ => ?_⟩
    have h1 : m₁ = k + (m₁ - k) := (Nat.add_sub_cancel' (by omega)).symm
    have h2 : m₂ = k + (m₂ - k) := (Nat.add_sub_cancel' (by omega)).symm
    rw [h1, h2]
    exact hN (m₁ - k) (by omega) (m₂ - k) (by omega)
  -- Cauchy everywhere on `A` by uniform contractivity `‖ρ m‖ ≤ 1`.
  have hcauchy_all : ∀ a : A, CauchySeq (fun m => ρ m a) := fun a => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := hdense.exists_dist_lt a (ε := ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hcauchy_seq k) (ε / 3) (by positivity)
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ => ?_⟩
    have hd : ‖a - a_seq k‖ < ε / 3 := by rwa [dist_eq_norm] at hk
    have h1 : ‖ρ m₁ a - ρ m₁ (a_seq k)‖ ≤ ‖a - a_seq k‖ := by
      rw [← map_sub]; exact hρ_cpc m₁ _
    have h2 : ‖ρ m₂ (a_seq k) - ρ m₂ a‖ ≤ ‖a - a_seq k‖ := by
      rw [← map_sub, norm_sub_rev]; exact hρ_cpc m₂ _
    have hmid : ‖ρ m₁ (a_seq k) - ρ m₂ (a_seq k)‖ < ε / 3 := by
      rw [← dist_eq_norm]; exact hN m₁ hm₁ m₂ hm₂
    rw [dist_eq_norm]
    calc ‖ρ m₁ a - ρ m₂ a‖
        = ‖(ρ m₁ a - ρ m₁ (a_seq k)) + (ρ m₁ (a_seq k) - ρ m₂ (a_seq k)) +
            (ρ m₂ (a_seq k) - ρ m₂ a)‖ := by abel_nf
      _ ≤ ‖ρ m₁ a - ρ m₁ (a_seq k)‖ + ‖ρ m₁ (a_seq k) - ρ m₂ (a_seq k)‖ +
            ‖ρ m₂ (a_seq k) - ρ m₂ a‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hlim_ex : ∀ a : A, ∃ b : B, Tendsto (fun m => ρ m a) atTop (𝓝 b) := fun a =>
    cauchySeq_tendsto_of_complete (hcauchy_all a)
  choose Φ_fn hΦ_tend using hlim_ex
  let Φ : A →CP B := cpOfTendsto hΦ_tend
  have hΦ_prop : if unital then IsUCP Φ else IsCPC Φ := by
    cases hu : unital
    · intro a
      exact le_of_tendsto (hΦ_tend a).norm (Eventually.of_forall fun m => hψ_cpc (ρ m) (hu ▸ hρ_prop m) a)
    · have h1 : ∀ m : ℕ, ρ m 1 = 1 := fun m => by have hm := hρ_prop m; rw [hu] at hm; exact hm
      exact tendsto_nhds_unique (hΦ_tend 1) (by simp only [h1]; exact tendsto_const_nhds)
  have hπ_cont : Continuous π :=
    AddMonoidHomClass.continuous_of_bound π 1 fun b => by
      simpa [one_mul] using NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom b
  have hΦ_cpc : IsCPC Φ := by
    cases hu : unital
    · rw [hu] at hΦ_prop; exact hΦ_prop
    · rw [hu] at hΦ_prop; exact IsUCP.isCPC hΦ_prop
  have hΦ_cont : Continuous Φ :=
    AddMonoidHomClass.continuous_of_bound Φ 1 fun a => by
      simpa [one_mul] using hΦ_cpc a
  have hφ_cont : Continuous φ :=
    AddMonoidHomClass.continuous_of_bound φ 1 fun a => by simpa [one_mul] using hφ a
  have hΦ_eq_seq : ∀ k : ℕ, π (Φ (a_seq k)) = φ (a_seq k) := fun k => by
    have h1 : Tendsto (fun m => π (ρ m (a_seq k))) atTop (𝓝 (π (Φ (a_seq k)))) :=
      hπ_cont.continuousAt.tendsto.comp (hΦ_tend (a_seq k))
    have h2 : Tendsto (fun m => π (ρ m (a_seq k))) atTop (𝓝 (φ (a_seq k))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (eventually_atTop.mpr ⟨k, fun m hm => (hρ_πapp m k hm).le⟩) ?_
      have hgeom : Tendsto (fun m : ℕ => (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have heq : (fun m : ℕ => η_step m) = fun m : ℕ => (4⁻¹ : ℝ) * (2 : ℝ)⁻¹ ^ m :=
        funext fun m => by dsimp only [η_step]; ring
      change Tendsto (fun m : ℕ => η_step m) atTop (𝓝 0)
      rw [heq]
      simpa using hgeom.const_mul (4⁻¹ : ℝ)
    exact tendsto_nhds_unique h1 h2
  refine ⟨Φ, hΦ_prop, fun a => ?_⟩
  have hclosed : IsClosed {x : A | π (Φ x) = φ x} :=
    isClosed_eq (hπ_cont.comp hΦ_cont) hφ_cont
  have hsub : Set.range a_seq ⊆ {x : A | π (Φ x) = φ x} := by
    rintro _ ⟨k, rfl⟩
    exact hΦ_eq_seq k
  exact (closure_minimal hsub hclosed) (hdense a)

/-- **Choi–Effros Lifting Theorem (CPC form)** (Choi–Effros 1976, Theorem 3.10; Arveson 1977,
Theorem 6; Brown–Ozawa, Theorem C.3): every CPC map `φ : A →CP Q` from a separable unital
C*-algebra with `HasCPAP A` lifts to a CPC map `Φ : A →CP B` along any surjective unital
`*`-homomorphism `π : B →⋆ₐ[ℂ] Q`. -/
theorem choi_effros_lifting_cpc
    [TopologicalSpace.SeparableSpace A]
    (hcp : HasCPAP A) (π : B →⋆ₐ[ℂ] Q) (hπ : Function.Surjective π)
    (φ : A →CP Q) (hφ : IsCPC φ) :
    ∃ Φ : A →CP B, IsCPC Φ ∧ ∀ a : A, π (Φ a) = φ a := by
  have h := choi_effros_lift_of_approx π φ hφ false fun F ε hε => by
    obtain ⟨n, α, β, hα, hβ, happ⟩ := hcp F hε
    let θ : CStarMatrix (Fin n) (Fin n) ℂ →CP Q := cpComp φ β
    have hθ : IsCPC θ := hφ.comp hβ
    obtain ⟨θ₁, hθ₁, hθ₁_π⟩ := choi_effros_lift_matrix_cpc π hπ θ hθ
    refine ⟨cpComp θ₁ α, hθ₁.comp hα, fun a ha => ?_⟩
    change ‖π (θ₁ (α a)) - φ a‖ < ε
    rw [hθ₁_π (α a)]
    have hsub : ‖φ (β (α a)) - φ a‖ ≤ ‖β (α a) - a‖ := by
      rw [← map_sub]; exact hφ _
    exact hsub.trans_lt (happ a ha)
  simpa using h

/-- **Choi–Effros Lifting Theorem (UCP form)** (Choi–Effros 1976, Theorem 3.10; Arveson 1977,
Theorem 6; Brown–Ozawa, Theorem C.3): every UCP map `φ : A →CP Q` from a separable unital
C*-algebra with `HasCPAP A` into a nontrivial unital C*-algebra `Q` lifts to a UCP map
`Φ : A →CP B` along any surjective unital `*`-homomorphism `π : B →⋆ₐ[ℂ] Q`. -/
theorem choi_effros_lifting_ucp
    [TopologicalSpace.SeparableSpace A] [Nontrivial Q]
    (hcp : HasCPAP A) (π : B →⋆ₐ[ℂ] Q) (hπ : Function.Surjective π)
    (φ : A →CP Q) (hφ : IsUCP φ) :
    ∃ Φ : A →CP B, IsUCP Φ ∧ ∀ a : A, π (Φ a) = φ a := by
  have hucp : HasUCPAP A := hasCPAP_iff_hasUCPAP.mp hcp
  have h := choi_effros_lift_of_approx π φ hφ.isCPC true fun F ε hε => by
    obtain ⟨n, α, β, hα, hβ, happ⟩ := hucp F hε
    cases n with
    | zero =>
      have hsub0 : Subsingleton (CStarMatrix (Fin 0) (Fin 0) ℂ) :=
        ⟨fun M N => CStarMatrix.ext fun i _ => i.elim0⟩
      have h10 : (1 : Q) = 0 := by
        have hβ1 : β 1 = 1 := hβ
        have h0 : (1 : CStarMatrix (Fin 0) (Fin 0) ℂ) = 0 := hsub0.elim _ _
        rw [h0, map_zero] at hβ1
        rw [← hφ, ← hβ1, map_zero]
      exact absurd h10 one_ne_zero
    | succ m =>
      let θ : CStarMatrix (Fin (m + 1)) (Fin (m + 1)) ℂ →CP Q := cpComp φ β
      have hθ : IsUCP θ := hφ.comp hβ
      obtain ⟨θ₁, hθ₁, hθ₁_π⟩ := choi_effros_lift_matrix_ucp π hπ θ hθ
      refine ⟨cpComp θ₁ α, hθ₁.comp hα, fun a ha => ?_⟩
      change ‖π (θ₁ (α a)) - φ a‖ < ε
      rw [hθ₁_π (α a)]
      have hsub : ‖φ (β (α a)) - φ a‖ ≤ ‖β (α a) - a‖ := by
        rw [← map_sub]; exact hφ.isCPC _
      exact hsub.trans_lt (happ a ha)
  simpa using h

/-- Corollary of `choi_effros_lifting_ucp`: every unital `*`-homomorphism `σ : A →⋆ₐ[ℂ] Q` from a
separable unital C*-algebra with `HasCPAP A` into a nontrivial unital C*-algebra `Q` admits a UCP
lift `Φ : A →CP B` along any surjective unital `*`-homomorphism `π : B →⋆ₐ[ℂ] Q`. -/
theorem choi_effros_lifting_starAlgHom
    [TopologicalSpace.SeparableSpace A] [Nontrivial Q]
    (hcp : HasCPAP A) (π : B →⋆ₐ[ℂ] Q) (hπ : Function.Surjective π)
    (σ : A →⋆ₐ[ℂ] Q) :
    ∃ Φ : A →CP B, IsUCP Φ ∧ ∀ a : A, π (Φ a) = σ a :=
  choi_effros_lifting_ucp hcp π hπ (cpOfStarAlgHom σ) (map_one σ)

end LiftingTheorem

end TruthMines.Core.OperatorTheory.OperatorAlgebras.Nuclearity
