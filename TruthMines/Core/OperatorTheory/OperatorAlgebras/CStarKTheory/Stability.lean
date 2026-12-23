module

public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.ComplexK

/-!
# Matrix stability of `K₀` and `K₁`

For every `n ≥ 1`, this file establishes stability of `K₀` and `K₁` under passage to `n × n`
matrices `M_n(A)`:

* `cornerHom n hn : A →⋆ₙₐ[ℂ] Mat n A`: the top-left corner embedding `a ↦ a · e_{0,0}`.
* `vMonoidStabilityEquiv n hn : VMonoid (Mat n A) ≃+ VMonoid A`.
* `K0Unital.stabilityEquiv n hn : K0Unital (Mat n A) ≃+ K0Unital A` (natural in `A`).
* `K0.stabilityEquiv n hn : K0 (Mat n A) ≃+ K0 A` for any (possibly non-unital) C*-algebra `A`
  (proved via `unitizationMatInclRaw : Unitization ℂ (Mat n A) →⋆ₐ[ℂ] Mat n (Unitization ℂ A)`
  and `K0Unital.stabilityEquiv`).
* `K1Unital.stabilityEquiv n hn : K1Unital (Mat n A) ≃+ K1Unital A` (using path-connectedness
  `unitary_complex_joined_one` to contract permutation-matrix conjugations to the identity).
* `K1.stabilityEquiv n hn : K1 (CStarMatrix (Fin n) (Fin n) A) ≃+ K1 A` for any (possibly
  non-unital) C*-algebra `A` (comparing `Unitization ℂ (M_n(A))` with `M_n(Unitization ℂ A)`
  via `unitary_complex_joined_one`).

## References

* M. Rørdam, F. Larsen, N. J. Laustsen, *An Introduction to K-Theory for C*-Algebras*,
  Cambridge University Press, 2000, Ch. 6 (Proposition 6.4.1), Ch. 8 (Section 8.2).
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press, 1998,
  Ch. V, VIII.
* N. E. Wegge-Olsen, *K-Theory and C*-Algebras*, Oxford University Press, 1993, Ch. 6–7.
-/

@[expose] public section

open scoped Matrix

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

section Corner

/-- The top-left corner `⋆`-embedding `a ↦ a · e_{0,0}` from `A` into `Mat n A` for `n > 0`. -/
def cornerHom {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    (n : ℕ) (hn : 0 < n) : A →⋆ₙₐ[ℂ] Mat n A where
  toFun a := Matrix.of fun i j => if i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩ then a else 0
  map_smul' c a := by ext i j; by_cases h : i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩ <;> simp [h]
  map_zero' := by ext i j; simp
  map_add' a b := by ext i j; by_cases h : i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩ <;> simp [h]
  map_mul' a b := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases h : i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩
    · rcases h with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp
      · intro k _ hk; simp [hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [Matrix.of_apply, ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hi : i = ⟨0, hn⟩
      · have hj : j ≠ ⟨0, hn⟩ := fun hj' => h ⟨hi, hj'⟩
        simp [hj]
      · simp [hi]
  map_star' a := by
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    by_cases h : i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (j = ⟨0, hn⟩ ∧ i = ⟨0, hn⟩) := fun ⟨hj, hi⟩ => h ⟨hi, hj⟩
      simp [h, h']

lemma cornerHom_apply {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    (n : ℕ) (hn : 0 < n) (a : A) (i j : Fin n) :
    cornerHom n hn a i j = if i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩ then a else 0 := rfl

end Corner

section K0Stability

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B]

/-- The matrix-unflattening isomorphism `V(Mat n A) ≃+ V(A)` for `n > 0`. -/
def vMonoidStabilityEquiv (n : ℕ) (hn : 0 < n) : VMonoid (Mat n A) ≃+ VMonoid A :=
  let toF : VMonoid (Mat n A) →+ VMonoid A :=
    { toFun := Quotient.lift
        (fun p => VMonoid.mk (matMulEquiv p.1 n p.2.1)
          ⟨by rw [IsIdempotentElem, ← map_mul, p.2.2.isIdempotentElem.eq],
           by rw [IsSelfAdjoint, ← map_star, p.2.2.isSelfAdjoint.star_eq]⟩)
        fun p q ⟨v, hv1, hv2⟩ => by
          let v' : Matrix (Fin (q.1 * n)) (Fin (p.1 * n)) A :=
            fun i j => v (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
              (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
          refine Quotient.sound ⟨v', ?_, ?_⟩
          · ext i j
            have h := congrFun (congrFun (congrFun (congrFun hv1
              (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm j).1)
              (finProdFinEquiv.symm i).2) (finProdFinEquiv.symm j).2
            rw [Matrix.mul_apply] at h
            change ∑ k : Fin (q.1 * n), star (v' k i) * v' k j =
              p.2.1 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
                (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
            rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
            have h' : ∑ k₁ : Fin q.1, ∑ k₂ : Fin n,
                star (v k₁ (finProdFinEquiv.symm i).1 k₂ (finProdFinEquiv.symm i).2) *
                  v k₁ (finProdFinEquiv.symm j).1 k₂ (finProdFinEquiv.symm j).2 =
                p.2.1 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
                  (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply] using h
            simpa only [v', Equiv.symm_apply_apply] using h'
          · ext i j
            have h := congrFun (congrFun (congrFun (congrFun hv2
              (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm j).1)
              (finProdFinEquiv.symm i).2) (finProdFinEquiv.symm j).2
            rw [Matrix.mul_apply] at h
            change ∑ k : Fin (p.1 * n), v' i k * star (v' j k) =
              q.2.1 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
                (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
            rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
            have h' : ∑ k₁ : Fin p.1, ∑ k₂ : Fin n,
                v (finProdFinEquiv.symm i).1 k₁ (finProdFinEquiv.symm i).2 k₂ *
                  star (v (finProdFinEquiv.symm j).1 k₁ (finProdFinEquiv.symm j).2 k₂) =
                q.2.1 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
                  (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply] using h
            simpa only [v', Equiv.symm_apply_apply] using h'
      map_zero' := by
        change VMonoid.mk (matMulEquiv 0 n 0) _ = 0
        have h0 : matMulEquiv 0 n (0 : Mat 0 (Mat n A)) = 0 := map_zero _
        simpa [h0] using VMonoid.mk_zero_eq_zero (A := A) (0 * n)
      map_add' := Quotient.ind fun p => Quotient.ind fun q => by
        change VMonoid.mk (matMulEquiv (p.1 + q.1) n (diagSum p.2.1 q.2.1)) _ =
          VMonoid.mk (diagSum (matMulEquiv p.1 n p.2.1) (matMulEquiv q.1 n q.2.1)) _
        have h1 := matMulEquiv_diagSum p.2.1 q.2.1
        have hpq : IsStarProjection (diagSum (matMulEquiv p.1 n p.2.1) (matMulEquiv q.1 n q.2.1)) :=
          isStarProjection_diagSum
            ⟨by rw [IsIdempotentElem, ← map_mul, p.2.2.isIdempotentElem.eq],
             by rw [IsSelfAdjoint, ← map_star, p.2.2.isSelfAdjoint.star_eq]⟩
            ⟨by rw [IsIdempotentElem, ← map_mul, q.2.2.isIdempotentElem.eq],
             by rw [IsSelfAdjoint, ← map_star, q.2.2.isSelfAdjoint.star_eq]⟩
        have hcast := projZeroEq_reindex (finCongr (Nat.add_mul p.1 q.1 n).symm) hpq
        have hcast_eq : Matrix.reindex (finCongr (Nat.add_mul p.1 q.1 n).symm)
            (finCongr (Nat.add_mul p.1 q.1 n).symm)
            (diagSum (matMulEquiv p.1 n p.2.1) (matMulEquiv q.1 n q.2.1)) =
            matMulEquiv (p.1 + q.1) n (diagSum p.2.1 q.2.1) := h1.symm
        have hsrc : (⟨(p.1 + q.1) * n,
            ⟨matMulEquiv (p.1 + q.1) n (diagSum p.2.1 q.2.1),
              ⟨by rw [IsIdempotentElem, ← map_mul, (isStarProjection_diagSum p.2.2 q.2.2).isIdempotentElem.eq],
               by rw [IsSelfAdjoint, ← map_star, (isStarProjection_diagSum p.2.2 q.2.2).isSelfAdjoint.star_eq]⟩⟩⟩ : ProjInf A) =
            ⟨(p.1 + q.1) * n,
              ⟨Matrix.reindex (finCongr (Nat.add_mul p.1 q.1 n).symm)
                (finCongr (Nat.add_mul p.1 q.1 n).symm)
                (diagSum (matMulEquiv p.1 n p.2.1) (matMulEquiv q.1 n q.2.1)),
                isStarProjection_reindex _ hpq⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (Subtype.ext hcast_eq.symm))
        exact Quotient.sound ((projZeroEq_of_eq hsrc).trans hcast.symm) }
  let invF : VMonoid A →+ VMonoid (Mat n A) :=
    { toFun := Quotient.lift
        (fun p => VMonoid.mk (mapMatNU p.1 (cornerHom n hn) p.2.1)
          ⟨by rw [IsIdempotentElem, ← map_mul, p.2.2.isIdempotentElem.eq],
           by rw [IsSelfAdjoint, ← map_star, p.2.2.isSelfAdjoint.star_eq]⟩)
        fun p q hmv => by
          obtain ⟨v, hv1, hv2⟩ := hmv
          let φ : A →⋆ₙₐ[ℂ] Mat n A := cornerHom n hn
          let w : Matrix (Fin q.1) (Fin p.1) (Mat n A) := Matrix.of fun i j => φ (v i j)
          refine Quotient.sound ⟨w, ?_, ?_⟩
          · apply Matrix.ext; intro i j
            have hij := congrArg φ (congrFun (congrFun hv1 i) j)
            rw [Matrix.mul_apply, map_sum] at hij
            change (∑ k : Fin q.1, star (φ (v k i)) * φ (v k j)) = φ (p.2.1 i j)
            simpa only [Matrix.conjTranspose_apply, map_mul, map_star] using hij
          · apply Matrix.ext; intro i j
            have hij := congrArg φ (congrFun (congrFun hv2 i) j)
            rw [Matrix.mul_apply, map_sum] at hij
            change (∑ k : Fin p.1, φ (v i k) * star (φ (v j k))) = φ (q.2.1 i j)
            simpa only [Matrix.conjTranspose_apply, map_mul, map_star] using hij
      map_zero' := by
        let φ : A →⋆ₙₐ[ℂ] Mat n A := cornerHom n hn
        change VMonoid.mk (mapMatNU 0 φ 0) _ = 0
        have h0 : mapMatNU 0 φ (0 : Mat 0 A) = 0 := map_zero _
        simpa [h0] using VMonoid.mk_zero_eq_zero (A := Mat n A) 0
      map_add' := Quotient.ind fun p => Quotient.ind fun q => Quotient.sound (projZeroEq_of_eq
        (Sigma.ext rfl (heq_of_eq (Subtype.ext (diagSum_mapMatNU (cornerHom n hn) p.2.1 q.2.1))))) }
  AddMonoidHom.toAddEquiv toF invF
    (by
      ext x
      refine Quotient.inductionOn x fun ⟨m, p, hp⟩ => ?_
      change VMonoid.mk (mapMatNU (m * n) (cornerHom n hn) (matMulEquiv m n p)) _ = VMonoid.mk p hp
      let v : Matrix (Fin m) (Fin (m * n)) (Mat n A) :=
        Matrix.of fun i k => Matrix.of fun r s =>
          if s = ⟨0, hn⟩ then p i (finProdFinEquiv.symm k).1 r (finProdFinEquiv.symm k).2 else 0
      refine Quotient.sound ⟨v, ?_, ?_⟩
      · ext k₁ k₂ r s
        have hmul : ∑ i : Fin m, ∑ t : Fin n,
            star (p i (finProdFinEquiv.symm k₁).1 t (finProdFinEquiv.symm k₁).2) *
              p i (finProdFinEquiv.symm k₂).1 t (finProdFinEquiv.symm k₂).2 =
            p (finProdFinEquiv.symm k₁).1 (finProdFinEquiv.symm k₂).1
              (finProdFinEquiv.symm k₁).2 (finProdFinEquiv.symm k₂).2 := by
          have h := congrFun (congrFun (congrFun (congrFun
            (show pᴴ * p = p by rw [← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq,
              hp.isIdempotentElem.eq]) (finProdFinEquiv.symm k₁).1) (finProdFinEquiv.symm k₂).1)
            (finProdFinEquiv.symm k₁).2) (finProdFinEquiv.symm k₂).2
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply] using h
        rw [Matrix.mul_apply]
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, mapMatNU_apply]
        rw [cornerHom_apply]
        by_cases hr : r = ⟨0, hn⟩ <;> by_cases hs : s = ⟨0, hn⟩
        · simp only [hr, hs, and_self, ↓reduceIte, v, matMulEquiv_apply]
          exact hmul
        · simp only [hr, hs, and_false, ↓reduceIte]
          exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => by
            simp [v, hs]
        · simp only [hr, hs, false_and, ↓reduceIte]
          exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => by
            simp [v, hr]
        · simp only [hr, hs, and_false, ↓reduceIte]
          exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => by
            simp [v, hs]
      · ext i₁ i₂ r s
        have hmul : ∑ i : Fin m, ∑ j : Fin n,
            p i₁ i r j * star (p i₂ i s j) = p i₁ i₂ r s := by
          have h := congrFun (congrFun (congrFun (congrFun
            (show p * pᴴ = p by rw [← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq,
              hp.isIdempotentElem.eq]) i₁) i₂) r) s
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply] using h
        rw [Matrix.mul_apply]
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.star_eq_conjTranspose]
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        rw [show (∑ i : Fin m, ∑ j : Fin n, ∑ t : Fin n,
            v i₁ (finProdFinEquiv (i, j)) r t * star (v i₂ (finProdFinEquiv (i, j)) s t)) =
            ∑ i : Fin m, ∑ j : Fin n, p i₁ i r j * star (p i₂ i s j) from
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [Finset.sum_eq_single ⟨0, hn⟩]
            · have hpij := finProdFinEquiv.symm_apply_apply (i, j)
              rw [finProdFinEquiv_symm_apply] at hpij
              have hdiv : (finProdFinEquiv (i, j)).divNat = i := congrArg Prod.fst hpij
              have hmod : (finProdFinEquiv (i, j)).modNat = j := congrArg Prod.snd hpij
              simp [v, hdiv, hmod]
            · intro t _ ht; simp [v, ht]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem]
        exact hmul)
    (by
      ext x
      refine Quotient.inductionOn x fun ⟨m, p, hp⟩ => ?_
      change VMonoid.mk (matMulEquiv m n (mapMatNU m (cornerHom n hn) p)) _ = VMonoid.mk p hp
      let v : Matrix (Fin m) (Fin (m * n)) A :=
        fun i k => if (finProdFinEquiv.symm k).2 = ⟨0, hn⟩ then p i (finProdFinEquiv.symm k).1 else 0
      refine Quotient.sound ⟨v, ?_, ?_⟩
      · ext k₁ k₂
        have hmul : ∑ i : Fin m, star (p i (finProdFinEquiv.symm k₁).1) *
            p i (finProdFinEquiv.symm k₂).1 =
            p (finProdFinEquiv.symm k₁).1 (finProdFinEquiv.symm k₂).1 := by
          have h := congrFun (congrFun
            (show pᴴ * p = p by rw [← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq,
              hp.isIdempotentElem.eq]) (finProdFinEquiv.symm k₁).1) (finProdFinEquiv.symm k₂).1
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
        change ∑ i : Fin m, star (v i k₁) * v i k₂ =
          cornerHom n hn (p (finProdFinEquiv.symm k₁).1 (finProdFinEquiv.symm k₂).1)
            (finProdFinEquiv.symm k₁).2 (finProdFinEquiv.symm k₂).2
        rw [cornerHom_apply]
        simp only [finProdFinEquiv_symm_apply] at hmul ⊢
        by_cases h1 : k₁.modNat = ⟨0, hn⟩ <;>
        by_cases h2 : k₂.modNat = ⟨0, hn⟩
        · simp only [h1, h2, and_self, ↓reduceIte, v, finProdFinEquiv_symm_apply]; exact hmul
        · simp [h1, h2, v, finProdFinEquiv_symm_apply]
        · simp [h1, h2, v, finProdFinEquiv_symm_apply]
        · simp [h1, h2, v, finProdFinEquiv_symm_apply]
      · ext i₁ i₂
        have hmul : ∑ i : Fin m, p i₁ i * star (p i₂ i) = p i₁ i₂ := by
          have h := congrFun (congrFun
            (show p * pᴴ = p by rw [← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq,
              hp.isIdempotentElem.eq]) i₁) i₂
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
        change ∑ k : Fin (m * n), v i₁ k * star (v i₂ k) = p i₁ i₂
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        rw [show (∑ i : Fin m, ∑ j : Fin n,
            v i₁ (finProdFinEquiv (i, j)) * star (v i₂ (finProdFinEquiv (i, j)))) =
            ∑ i : Fin m, p i₁ i * star (p i₂ i) from
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_eq_single ⟨0, hn⟩]
            · have hp := finProdFinEquiv.symm_apply_apply (i, (⟨0, hn⟩ : Fin n))
              rw [finProdFinEquiv_symm_apply] at hp
              have hdiv : (finProdFinEquiv (i, (⟨0, hn⟩ : Fin n))).divNat = i :=
                congrArg Prod.fst hp
              have hmod : (finProdFinEquiv (i, (⟨0, hn⟩ : Fin n))).modNat = ⟨0, hn⟩ :=
                congrArg Prod.snd hp
              simp [v, finProdFinEquiv_symm_apply, hdiv, hmod]
            · intro j _ hj
              have hp := finProdFinEquiv.symm_apply_apply (i, j)
              rw [finProdFinEquiv_symm_apply] at hp
              have hmod : (finProdFinEquiv (i, j)).modNat = j :=
                congrArg Prod.snd hp
              simp [v, finProdFinEquiv_symm_apply, hmod, hj]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem]
        exact hmul)

/-- **Matrix stability of `K₀` for unital C*-algebras** (Rørdam Prop. 6.4.1):
`K0Unital (Mat n A) ≃+ K0Unital A` for every `n > 0`. -/
noncomputable def K0Unital.stabilityEquiv (n : ℕ) (hn : 0 < n) :
    K0Unital (Mat n A) ≃+ K0Unital A :=
  let e := vMonoidStabilityEquiv (A := A) n hn
  AddMonoidHom.toAddEquiv
    (K0Unital.lift (K0Unital.of.comp e.toAddMonoidHom))
    (K0Unital.lift (K0Unital.of.comp e.symm.toAddMonoidHom))
    (by
      apply K0Unital.lift.symm.injective; ext x
      exact (congrArg (K0Unital.lift (K0Unital.of.comp e.symm.toAddMonoidHom))
        (K0Unital.lift_of (K0Unital.of.comp e.toAddMonoidHom) x)).trans
        ((K0Unital.lift_of (K0Unital.of.comp e.symm.toAddMonoidHom) (e x)).trans
          (congrArg K0Unital.of (e.symm_apply_apply x))))
    (by
      apply K0Unital.lift.symm.injective; ext x
      exact (congrArg (K0Unital.lift (K0Unital.of.comp e.toAddMonoidHom))
        (K0Unital.lift_of (K0Unital.of.comp e.symm.toAddMonoidHom) x)).trans
        ((K0Unital.lift_of (K0Unital.of.comp e.toAddMonoidHom) (e.symm x)).trans
          (congrArg K0Unital.of (e.apply_symm_apply x))))

lemma K0Unital.stabilityEquiv_naturality (n : ℕ) (hn : 0 < n) (φ : A →⋆ₐ[ℂ] B)
    (x : K0Unital (Mat n A)) :
    K0Unital.stabilityEquiv n hn (K0Unital.map (mapMat n φ) x) =
      K0Unital.map φ (K0Unital.stabilityEquiv n hn x) := by
  have hcomp : (K0Unital.stabilityEquiv (A := B) n hn).toAddMonoidHom.comp (K0Unital.map (mapMat n φ)) =
      (K0Unital.map φ).comp (K0Unital.stabilityEquiv (A := A) n hn).toAddMonoidHom := by
    apply K0Unital.lift.symm.injective; ext y
    refine Quotient.inductionOn y fun ⟨m, p, hp⟩ => ?_
    change K0Unital.stabilityEquiv n hn (K0Unital.map (mapMat n φ) (K0Unital.classOf p hp)) =
      K0Unital.map φ (K0Unital.stabilityEquiv n hn (K0Unital.classOf p hp))
    have hp1 : IsStarProjection (matMulEquiv m n p) :=
      ⟨by rw [IsIdempotentElem, ← map_mul, hp.isIdempotentElem.eq],
       by rw [IsSelfAdjoint, ← map_star, hp.isSelfAdjoint.star_eq]⟩
    have hp2 : IsStarProjection (matMulEquiv m n (mapMat m (mapMat n φ) p)) :=
      ⟨by rw [IsIdempotentElem, ← map_mul, ← map_mul, hp.isIdempotentElem.eq],
       by rw [IsSelfAdjoint, ← map_star, ← map_star, hp.isSelfAdjoint.star_eq]⟩
    have h1 : K0Unital.stabilityEquiv n hn (K0Unital.map (mapMat n φ) (K0Unital.classOf p hp)) =
        K0Unital.classOf (matMulEquiv m n (mapMat m (mapMat n φ) p)) hp2 := by
      rw [K0Unital.map_classOf]
      exact K0Unital.lift_of (K0Unital.of.comp (vMonoidStabilityEquiv (A := B) n hn).toAddMonoidHom) _
    have h2 : K0Unital.map φ (K0Unital.stabilityEquiv n hn (K0Unital.classOf p hp)) =
        K0Unital.classOf (mapMat (m * n) φ (matMulEquiv m n p))
          (isStarProjection_map (mapMat (m * n) φ) hp1) := by
      have hst : K0Unital.stabilityEquiv n hn (K0Unital.classOf p hp) =
          K0Unital.classOf (matMulEquiv m n p) hp1 :=
        K0Unital.lift_of (K0Unital.of.comp (vMonoidStabilityEquiv (A := A) n hn).toAddMonoidHom) _
      rw [hst]
      exact K0Unital.map_classOf φ _ _
    rw [h1, h2]
    have heq : matMulEquiv m n (mapMat m (mapMat n φ) p) =
        mapMat (m * n) φ (matMulEquiv m n p) := by ext i j; rfl
    exact congrArg K0Unital.of (Quotient.sound (projZeroEq_of_eq
      (Sigma.ext rfl (heq_of_eq (Subtype.ext heq)))))
  exact congrFun (congrArg DFunLike.coe hcomp) x

/-- Canonical inclusion `Unitization ℂ (Mat n C) →⋆ₐ[ℂ] Mat n (Unitization ℂ C)` sending
`inl c + inr M ↦ c • 1 + inr M` (no `CStarMatrix` order assumptions required). -/
def unitizationMatInclRaw {C : Type*} [NonUnitalRing C] [StarRing C] [Module ℂ C]
    [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] [StarModule ℂ C] (n : ℕ) :
    Unitization ℂ (Mat n C) →⋆ₐ[ℂ] Mat n (Unitization ℂ C) where
  toFun x := Matrix.of fun i j =>
    (if i = j then Unitization.inl x.fst else 0) + (x.snd i j : Unitization ℂ C)
  map_one' := by
    ext i j
    · by_cases h : i = j <;> simp [Matrix.of_apply, Matrix.one_apply, Unitization.inl_one, h]
    · by_cases h : i = j <;>
        simp [Matrix.of_apply, Matrix.one_apply, Unitization.inl_one, h, Unitization.snd_one]
  map_mul' x y := by
    apply Matrix.ext; intro i j
    simp only [Matrix.of_apply, Unitization.fst_mul, Unitization.snd_mul, Matrix.mul_apply]
    simp only [Finset.sum_add_distrib, add_mul, mul_add]
    have h1 : (∑ k : Fin n, (if i = k then Unitization.inl x.fst else (0 : Unitization ℂ C)) *
        (if k = j then Unitization.inl y.fst else 0)) =
        if i = j then Unitization.inl (x.fst * y.fst) else 0 := by
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij, Unitization.inl_mul]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have h2 : (∑ k : Fin n, (if i = k then Unitization.inl x.fst else (0 : Unitization ℂ C)) *
        (y.snd k j : Unitization ℂ C)) = Unitization.inr (x.fst • y.snd i j) := by
      rw [Finset.sum_eq_single i]
      · simp [Unitization.inl_mul_inr]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have h3 : (∑ k : Fin n, (x.snd i k : Unitization ℂ C) *
        (if k = j then Unitization.inl y.fst else 0)) = Unitization.inr (y.fst • x.snd i j) := by
      rw [Finset.sum_eq_single j]
      · simp [Unitization.inr_mul_inl]
      · intro k _ hk; simp [hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have h4 : (∑ k : Fin n, (x.snd i k : Unitization ℂ C) * (y.snd k j : Unitization ℂ C)) =
        Unitization.inr (∑ k : Fin n, x.snd i k * y.snd k j) := by
      change (∑ k : Fin n, Unitization.inrNonUnitalStarAlgHom ℂ C (x.snd i k) *
        Unitization.inrNonUnitalStarAlgHom ℂ C (y.snd k j)) =
        Unitization.inrNonUnitalStarAlgHom ℂ C (∑ k : Fin n, x.snd i k * y.snd k j)
      simp only [map_sum, map_mul]
    rw [h1, h2, h3, h4]
    change _ +
      Unitization.inr (x.fst • y.snd i j + y.fst • x.snd i j + ∑ k : Fin n, x.snd i k * y.snd k j) = _
    simp only [Unitization.inr_add, Unitization.inr_smul]
    abel
  map_zero' := by
    ext i j <;> simp [Matrix.of_apply, Unitization.inl_zero, Unitization.inr_zero]
  map_add' x y := by
    ext i j
    · by_cases h : i = j <;> simp [Matrix.of_apply, h, Unitization.inl_add, Unitization.inr_add]
    · by_cases h : i = j <;> simp [Matrix.of_apply, h, Unitization.inl_add, Unitization.inr_add]
  commutes' c := by
    ext i j
    · by_cases h : i = j <;>
        simp [Matrix.of_apply, h, Unitization.algebraMap_eq_inl, Matrix.algebraMap_eq_diagonal]
    · by_cases h : i = j <;>
        simp [Matrix.of_apply, h, Unitization.algebraMap_eq_inl, Matrix.algebraMap_eq_diagonal,
          Unitization.snd_inl]
  map_star' x := by
    apply Matrix.ext; intro i j
    apply Unitization.ext
    · by_cases h : i = j
      · subst h; simp [Matrix.of_apply, Unitization.fst_star]
      · simp [Matrix.of_apply, h, Ne.symm h, Unitization.fst_star]
    · by_cases h : i = j
      · subst h; simp [Matrix.of_apply, Unitization.snd_star]
      · simp [Matrix.of_apply, h, Ne.symm h, Unitization.snd_star]

lemma unitizationMatInclRaw_apply {C : Type*} [NonUnitalRing C] [StarRing C] [Module ℂ C]
    [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] [StarModule ℂ C] (n : ℕ)
    (x : Unitization ℂ (Mat n C)) (i j : Fin n) :
    unitizationMatInclRaw n x i j =
      (if i = j then Unitization.inl x.fst else 0) + (x.snd i j : Unitization ℂ C) := rfl

lemma unitizationMatInclRaw_injective {C : Type*} [NonUnitalRing C] [StarRing C] [Module ℂ C]
    [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] [StarModule ℂ C] {n : ℕ} (hn : 0 < n) :
    Function.Injective (unitizationMatInclRaw (C := C) n) := by
  intro a b hab
  apply Unitization.ext
  · have h := congrArg (fun z : Unitization ℂ C => z.fst)
      (congrFun (congrFun hab ⟨0, hn⟩) ⟨0, hn⟩)
    rw [unitizationMatInclRaw_apply, unitizationMatInclRaw_apply] at h
    simpa [Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr] using h
  · ext r s
    have h := congrArg (fun z : Unitization ℂ C => z.snd)
      (congrFun (congrFun hab r) s)
    rw [unitizationMatInclRaw_apply, unitizationMatInclRaw_apply] at h
    by_cases hrs : r = s <;>
      simpa [hrs, Unitization.snd_add, Unitization.snd_inl, Unitization.snd_zero,
        Unitization.snd_inr] using h

def stdProjℂ (N r : ℕ) : Mat N ℂ :=
  Matrix.diagonal fun i : Fin N => if i.val < r then (1 : ℂ) else 0

lemma isStarProjection_stdProjℂ (N r : ℕ) : IsStarProjection (stdProjℂ N r) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, stdProjℂ, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; by_cases h : i.val < r <;> simp [h]
  · rw [IsSelfAdjoint, stdProjℂ, Matrix.star_eq_conjTranspose]
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases h : i.val < r <;> simp [Matrix.conjTranspose_apply, h]
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]

lemma exists_unitary_conj_eq_stdProjℂ {N : ℕ} {q : Mat N ℂ} (hq : IsStarProjection q) :
    ∃ (r : ℕ) (u : unitary (Mat N ℂ)), r ≤ N ∧ u.1 * q * star u.1 = stdProjℂ N r := by
  have hH : q.IsHermitian := hq.isSelfAdjoint.star_eq
  let U := hH.eigenvectorUnitary
  have heig := proj_complex_eigenvalues_zero_or_one hq
  let S : Finset (Fin N) := Finset.univ.filter fun i => hH.eigenvalues i = 1
  let r := S.card
  let T : Finset (Fin N) := Finset.univ.filter fun i => i.val < r
  have hr : r ≤ N := by
    calc r = S.card := rfl
      _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ S
      _ = N := Fintype.card_fin N
  have hTcard : T.card = r := by
    have hbij : {i : Fin N // i ∈ T} ≃ Fin r :=
      { toFun := fun ⟨i, hi⟩ => ⟨i.val, (Finset.mem_filter.mp hi).2⟩
        invFun := fun k => ⟨⟨k.val, lt_of_lt_of_le k.isLt hr⟩, by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact k.isLt⟩
        left_inv := fun ⟨i, _⟩ => Subtype.ext (Fin.ext rfl)
        right_inv := fun k => Fin.ext rfl }
    rw [← Fintype.card_coe T, Fintype.card_congr hbij, Fintype.card_fin]
  have hS_eq : S.card = T.card := by rw [hTcard]
  let fST : {i // i ∈ S} ≃ {i // i ∈ T} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hS_eq])
  let fc : {i : Fin N // i ∉ S} ≃ {i : Fin N // i ∉ T} :=
    Fintype.equivOfCardEq (by
      have hc : ∀ U : Finset (Fin N), Fintype.card {i : Fin N // i ∉ U} = N - U.card := fun U => by
        have hbij : {i : Fin N // i ∉ U} ≃ {i : Fin N // i ∈ Uᶜ} :=
          { toFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_compl.mpr hi⟩
            invFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_compl.mp hi⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr hbij, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
      rw [hc S, hc T, hS_eq])
  let e : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr fST fc).trans (Equiv.sumCompl (· ∈ T)))
  let P : unitary (Mat N ℂ) := ⟨Matrix.of fun i j => if i = e j then 1 else 0, by
    rw [Unitary.mem_iff]; constructor
    · ext i j
      rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply]
      rw [Finset.sum_eq_single (e i)]
      · simp [Matrix.conjTranspose_apply, e.injective.eq_iff]
      · intro k _ hk; simp [Matrix.conjTranspose_apply]; intro _; exact hk
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · ext i j
      rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply]
      rw [Finset.sum_eq_single (e.symm i)]
      · by_cases hij : i = j
        · subst hij; simp [Matrix.conjTranspose_apply]
        · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
      · intro k _ hk
        have hne : i ≠ e k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
        simp [Matrix.conjTranspose_apply, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem⟩
  refine ⟨r, P * star U, hr, ?_⟩
  have hD : Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) =
      Matrix.diagonal (fun j => if j ∈ S then (1 : ℂ) else 0) := by
    congr 1; ext j
    rcases heig j with h0 | h1
    · simp [S, h0]
    · simp [S, h1]
  have hconjU : star U.1 * q * U.1 = Matrix.diagonal (fun j => if j ∈ S then (1 : ℂ) else 0) := by
    have hU : star U.1 * U.1 = 1 := (Unitary.mem_iff.mp U.2).1
    calc star U.1 * q * U.1
        = star U.1 * (U.1 * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * star U.1) * U.1 := by
          congr 1; congr 1
          simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
      _ = (star U.1 * U.1) * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) *
          (star U.1 * U.1) := by simp only [mul_assoc]
      _ = Matrix.diagonal (fun j => if j ∈ S then (1 : ℂ) else 0) := by
          rw [hU, one_mul, mul_one, hD]
  have hstep : (P * star U).1 * q * star (P * star U).1 =
      P.1 * Matrix.diagonal (fun j => if j ∈ S then (1 : ℂ) else 0) * star P.1 := by
    change (P.1 * star U.1) * q * star (P.1 * star U.1) = _
    rw [star_mul, star_star, ← hconjU]
    simp only [mul_assoc]
  rw [hstep]
  ext i j
  rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose]
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · by_cases hij : i = j
      · subst hij
        have hmem_iff : e.symm i ∈ S ↔ i.val < r := by
          have hi_iff : i ∈ T ↔ e.symm i ∈ S := by
            constructor
            · intro hi
              have h := congrArg e.symm (show e (fST.symm ⟨i, hi⟩).1 = i by simp [e, (fST.symm ⟨i, hi⟩).2])
              rw [Equiv.symm_apply_apply] at h; rw [← h]; exact (fST.symm ⟨i, hi⟩).2
            · intro hi
              have h : e (e.symm i) ∈ T := by
                simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi,
                  Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
                exact (fST ⟨e.symm i, hi⟩).2
              rwa [Equiv.apply_symm_apply] at h
          simpa [T] using hi_iff.symm
        simp [P, stdProjℂ, Matrix.conjTranspose_apply, hmem_iff]
      · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
        simp [P, stdProjℂ, Matrix.conjTranspose_apply, hij, hne]
    · intro k _ hk
      have hne : i ≠ e k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [P, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro k _ hk
    have hne : j ≠ e k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
    simp [P, Matrix.conjTranspose_apply, hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma isStarProjection_unitary_conj {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    (u : unitary (Mat m R)) {p : Mat m R} (hp : IsStarProjection p) :
    IsStarProjection (u.1 * p * star u.1) := by
  have hu : star u.1 * u.1 = 1 := (Unitary.mem_iff.mp u.2).1
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    calc (u.1 * p * star u.1) * (u.1 * p * star u.1)
        = u.1 * (p * (star u.1 * u.1) * p) * star u.1 := by simp only [mul_assoc]
      _ = u.1 * (p * p) * star u.1 := by rw [hu, mul_one]
      _ = u.1 * p * star u.1 := by rw [hp.isIdempotentElem.eq]
  · rw [IsSelfAdjoint, star_mul, star_mul, star_star, hp.isSelfAdjoint.star_eq, mul_assoc]

lemma classOf_unitary_conj {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] {m : ℕ}
    (u : unitary (Mat m R)) {p : Mat m R} (hp : IsStarProjection p) :
    K0Unital.classOf (u.1 * p * star u.1) (isStarProjection_unitary_conj u hp) =
      K0Unital.classOf p hp := by
  have hu1 : star u.1 * u.1 = 1 := (Unitary.mem_iff.mp u.2).1
  apply congrArg K0Unital.of
  refine Quotient.sound (ProjZeroEq.of_mvNEq hp (isStarProjection_unitary_conj u hp)
    ⟨u.1 * p, ?_, ?_⟩).symm
  · change star (u.1 * p) * (u.1 * p) = p
    rw [star_mul, hp.isSelfAdjoint.star_eq]
    calc p * star u.1 * (u.1 * p)
        = p * (star u.1 * u.1) * p := by simp only [mul_assoc]
      _ = p := by rw [hu1, mul_one, hp.isIdempotentElem.eq]
  · change (u.1 * p) * star (u.1 * p) = u.1 * p * star u.1
    rw [star_mul, hp.isSelfAdjoint.star_eq]
    calc (u.1 * p) * (p * star u.1)
        = u.1 * (p * p) * star u.1 := by simp only [mul_assoc]
      _ = u.1 * p * star u.1 := by rw [hp.isIdempotentElem.eq]

lemma complex_mat_eq_zero_of_mul_conjTranspose_eq_zero {N : ℕ} {M : Mat N ℂ}
    (h : M * Mᴴ = 0) : M = 0 := by
  ext i j
  have hdiag := congrArg Complex.re (congrFun (congrFun h i) i)
  rw [Matrix.mul_apply, Matrix.zero_apply, Complex.zero_re, Complex.re_sum] at hdiag
  have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ (M i k * Mᴴ k i).re := fun k _ => by
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, mul_neg, sub_neg_eq_add]
    nlinarith
  have hk := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiag j (Finset.mem_univ j)
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, mul_neg, sub_neg_eq_add] at hk
  exact Complex.ext (by rw [Matrix.zero_apply, Complex.zero_re]; nlinarith)
    (by rw [Matrix.zero_apply, Complex.zero_im]; nlinarith)

def scalarMatHomℂ (n : ℕ) : ℂ →⋆ₐ[ℂ] Mat n ℂ :=
  { toAlgHom := Algebra.ofId ℂ (Mat n ℂ)
    map_star' := fun c => by
      ext i j
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      by_cases h : i = j <;> simp [Matrix.algebraMap_eq_diagonal, h, eq_comm] }

lemma mapMat_proj_comp_unitizationMatInclRaw {C : Type*} [NonUnitalRing C] [StarRing C]
    [Module ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] [StarModule ℂ C] (n : ℕ) :
    (mapMat n (unitizationProjHom C)).comp (unitizationMatInclRaw n) =
      (scalarMatHomℂ n).comp (unitizationProjHom (Mat n C)) := by
  apply StarAlgHom.ext; intro x; apply Matrix.ext; intro i j
  change (unitizationMatInclRaw n x i j).fst = (Algebra.ofId ℂ (Mat n ℂ) x.fst) i j
  rw [unitizationMatInclRaw_apply]
  by_cases h : i = j <;> simp [Matrix.algebraMap_eq_diagonal, h]

noncomputable def k0StabMap {C : Type*} [NonUnitalCStarAlgebra C] (n : ℕ) (hn : 0 < n) :
    K0 (Mat n C) →+ K0 C :=
  let ι : Unitization ℂ (Mat n C) →⋆ₐ[ℂ] Mat n (Unitization ℂ C) := unitizationMatInclRaw n
  let eA : K0Unital (Mat n (Unitization ℂ C)) ≃+ K0Unital (Unitization ℂ C) :=
    K0Unital.stabilityEquiv n hn
  let eC : K0Unital (Mat n ℂ) ≃+ K0Unital ℂ := K0Unital.stabilityEquiv n hn
  { toFun := fun x => ⟨eA (K0Unital.map ι x.1), by
      change K0Unital.map (unitizationProjHom C) (eA (K0Unital.map ι x.1)) = 0
      have hnat_ψ := K0Unital.stabilityEquiv_naturality n hn (unitizationProjHom C) (K0Unital.map ι x.1)
      change eC (K0Unital.map (mapMat n (unitizationProjHom C)) (K0Unital.map ι x.1)) =
        K0Unital.map (unitizationProjHom C) (eA (K0Unital.map ι x.1)) at hnat_ψ
      rw [← hnat_ψ, ← AddMonoidHom.comp_apply, ← K0Unital.map_comp,
        mapMat_proj_comp_unitizationMatInclRaw,
        K0Unital.map_comp, AddMonoidHom.comp_apply, x.2, map_zero, map_zero]⟩
    map_zero' := Subtype.ext (by simp only [ZeroMemClass.coe_zero, map_zero])
    map_add' := fun x y => Subtype.ext (by simp only [AddSubgroup.coe_add, map_add]) }

lemma k0StabMap_surjective {C : Type*} [NonUnitalCStarAlgebra C] (n : ℕ) (hn : 0 < n) :
    Function.Surjective (k0StabMap (C := C) n hn) := by
  let ι : Unitization ℂ (Mat n C) →⋆ₐ[ℂ] Mat n (Unitization ℂ C) := unitizationMatInclRaw n
  let eA : K0Unital (Mat n (Unitization ℂ C)) ≃+ K0Unital (Unitization ℂ C) :=
    K0Unital.stabilityEquiv n hn
  have hι_inj : Function.Injective ι := unitizationMatInclRaw_injective hn
  intro y
  ·
    obtain ⟨m, p, hp, hy⟩ := K0.exists_eq_classOfSubScalar y
    let q : Mat m ℂ := mapMat m (unitizationProjHom C) p
    have hq : IsStarProjection q := isStarProjection_map _ hp
    let r : ℕ := q.rank
    let k : ℕ := (n - r % n) % n
    let d : ℕ := m + n
    let N : ℕ := d * n
    have hr_le : r ≤ m := by
      have := q.rank_le_width
      simpa using this
    have hk_lt : k < n := Nat.mod_lt _ hn
    have hmk_le : m + k ≤ N := by
      have h1 : m ≤ m * n := Nat.le_mul_of_pos_right m hn
      have h2 : k ≤ n * n := le_trans (le_of_lt hk_lt) (Nat.le_mul_of_pos_right n hn)
      calc m + k ≤ m * n + n * n := Nat.add_le_add h1 h2
        _ = (m + n) * n := (Nat.add_mul m n n).symm
    have hdiv_n : n ∣ r + k := by
      have h1 : (r + k) % n = 0 := by
        dsimp only [k]
        rw [Nat.add_mod, Nat.mod_mod]
        by_cases h0 : r % n = 0
        · simp [h0]
        · have hlt : r % n < n := Nat.mod_lt r hn
          have hsub : n - r % n < n := by omega
          rw [Nat.mod_eq_of_lt hsub, Nat.add_sub_cancel' (le_of_lt hlt), Nat.mod_self]
      exact Nat.dvd_of_mod_eq_zero h1
    let t : ℕ := (r + k) / n
    have htn : t * n = r + k := Nat.div_mul_cancel hdiv_n
    let rem : ℕ := N - (m + k)
    have hN_eq : m + k + rem = N := Nat.add_sub_cancel' hmk_le
    let p_pad : Mat (m + k + rem) (Unitization ℂ C) :=
      diagSum (diagSum p (1 : Mat k (Unitization ℂ C))) (0 : Mat rem (Unitization ℂ C))
    have hp_pad : IsStarProjection p_pad :=
      isStarProjection_diagSum (isStarProjection_diagSum hp isStarProjection_one_mat)
        isStarProjection_zero_mat
    let sC : Unitization ℂ C →⋆ₐ[ℂ] Unitization ℂ C := unitizationScalarHom C
    have hy_pad : y.1 = K0Unital.classOf p_pad hp_pad -
        K0Unital.classOf (mapMat (m + k + rem) sC p_pad) (isStarProjection_map _ hp_pad) := by
      rw [hy]
      have hy0 : (K0.classOfSubScalar p hp).1 =
          K0Unital.classOf p hp - K0Unital.classOf (mapMat m sC p) (isStarProjection_map _ hp) := rfl
      rw [hy0]
      have h1 : K0Unital.classOf p_pad hp_pad =
          K0Unital.classOf p hp + K0Unital.classOf (1 : Mat k (Unitization ℂ C))
            isStarProjection_one_mat := by
        rw [K0Unital.classOf_diagSum _ (isStarProjection_diagSum hp isStarProjection_one_mat)
              _ isStarProjection_zero_mat,
            K0Unital.classOf_zero, add_zero,
            K0Unital.classOf_diagSum _ hp _ isStarProjection_one_mat]
      have h2 : K0Unital.classOf (mapMat (m + k + rem) sC p_pad)
          (isStarProjection_map _ hp_pad) =
          K0Unital.classOf (mapMat m sC p) (isStarProjection_map _ hp) +
            K0Unital.classOf (1 : Mat k (Unitization ℂ C)) isStarProjection_one_mat := by
        have hmap_eq : mapMat (m + k + rem) sC p_pad =
            diagSum (diagSum (mapMat m sC p) (1 : Mat k (Unitization ℂ C)))
              (0 : Mat rem (Unitization ℂ C)) := by
          change mapMat (m + k + rem) sC (diagSum (diagSum p 1) 0) = _
          rw [diagSum_mapMat, diagSum_mapMat, map_one, map_zero]
        have hcl : K0Unital.classOf (mapMat (m + k + rem) sC p_pad)
            (isStarProjection_map _ hp_pad) =
            K0Unital.classOf
              (diagSum (diagSum (mapMat m sC p) (1 : Mat k (Unitization ℂ C)))
                (0 : Mat rem (Unitization ℂ C)))
              (isStarProjection_diagSum
                (isStarProjection_diagSum (isStarProjection_map _ hp) isStarProjection_one_mat)
                isStarProjection_zero_mat) :=
          congrArg K0Unital.of (Quotient.sound (projZeroEq_of_eq
            (Sigma.ext rfl (heq_of_eq (Subtype.ext hmap_eq)))))
        rw [hcl,
            K0Unital.classOf_diagSum _ (isStarProjection_diagSum (isStarProjection_map _ hp)
              isStarProjection_one_mat) _ isStarProjection_zero_mat,
            K0Unital.classOf_zero, add_zero,
            K0Unital.classOf_diagSum _ (isStarProjection_map _ hp) _ isStarProjection_one_mat]
      rw [h1, h2]; abel
    let p₁ : Mat N (Unitization ℂ C) :=
      Matrix.reindex (finCongr hN_eq) (finCongr hN_eq) p_pad
    have hp₁ : IsStarProjection p₁ := isStarProjection_reindex (finCongr hN_eq) hp_pad
    have hy₁ : y.1 = K0Unital.classOf p₁ hp₁ -
        K0Unital.classOf (mapMat N sC p₁) (isStarProjection_map _ hp₁) := by
      rw [hy_pad]
      have hre1 : K0Unital.classOf p₁ hp₁ = K0Unital.classOf p_pad hp_pad :=
        congrArg K0Unital.of (Quotient.sound (projZeroEq_reindex (finCongr hN_eq) hp_pad).symm)
      have hre2 : K0Unital.classOf (mapMat N sC p₁) (isStarProjection_map _ hp₁) =
          K0Unital.classOf (mapMat (m + k + rem) sC p_pad) (isStarProjection_map _ hp_pad) := by
        have hm : mapMat N sC p₁ =
            Matrix.reindex (finCongr hN_eq) (finCongr hN_eq) (mapMat (m + k + rem) sC p_pad) := by
          apply Matrix.ext; intro i j; rfl
        have hcl : K0Unital.classOf (mapMat N sC p₁) (isStarProjection_map _ hp₁) =
            K0Unital.classOf
              (Matrix.reindex (finCongr hN_eq) (finCongr hN_eq) (mapMat (m + k + rem) sC p_pad))
              (isStarProjection_reindex (finCongr hN_eq) (isStarProjection_map _ hp_pad)) :=
          congrArg K0Unital.of (Quotient.sound (projZeroEq_of_eq
            (Sigma.ext rfl (heq_of_eq (Subtype.ext hm)))))
        rw [hcl]
        exact congrArg K0Unital.of
          (Quotient.sound (projZeroEq_reindex (finCongr hN_eq) (isStarProjection_map _ hp_pad)).symm)
      rw [hre1, hre2]
    let q₁ : Mat N ℂ := mapMat N (unitizationProjHom C) p₁
    have hq₁ : IsStarProjection q₁ := isStarProjection_map _ hp₁
    obtain ⟨r₁, u, hr₁_le, hu_conj⟩ := exists_unitary_conj_eq_stdProjℂ hq₁
    have hr₁_eq : r₁ = t * n := by
      have htr1 : q₁.trace = (r₁ : ℂ) := by
        have h1 : q₁.trace = (stdProjℂ N r₁).trace := by
          rw [← hu_conj, Matrix.trace_mul_cycle, (Unitary.mem_iff.mp u.2).1, one_mul]
        have h2 : (stdProjℂ N r₁).trace = (r₁ : ℂ) := by
          rw [stdProjℂ, Matrix.trace_diagonal]
          simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_one]
          have hcard : (Finset.univ.filter fun i : Fin N => i.val < r₁).card = r₁ := by
            have hbij : {i : Fin N // i ∈ Finset.univ.filter fun i : Fin N => i.val < r₁} ≃ Fin r₁ :=
              { toFun := fun ⟨i, hi⟩ => ⟨i.val, (Finset.mem_filter.mp hi).2⟩
                invFun := fun j => ⟨⟨j.val, lt_of_lt_of_le j.isLt hr₁_le⟩, by simp [j.isLt]⟩
                left_inv := fun _ => Subtype.ext (Fin.ext rfl)
                right_inv := fun _ => Fin.ext rfl }
            rw [← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_fin]
          rw [hcard]
        exact h1.trans h2
      have htr2 : q₁.trace = ((r + k : ℕ) : ℂ) := by
        have hre : q₁.trace = (mapMat (m + k + rem) (unitizationProjHom C) p_pad).trace := by
          change (Matrix.reindex (finCongr hN_eq) (finCongr hN_eq)
            (mapMat (m + k + rem) (unitizationProjHom C) p_pad)).trace = _
          rw [Matrix.trace, Matrix.trace]
          exact (finCongr hN_eq).symm.sum_comp
            (Matrix.diag (mapMat (m + k + rem) (unitizationProjHom C) p_pad))
        rw [hre]
        have hmp : mapMat (m + k + rem) (unitizationProjHom C) p_pad =
            diagSum (diagSum q (1 : Mat k ℂ)) (0 : Mat rem ℂ) := by
          change mapMat (m + k + rem) (unitizationProjHom C) (diagSum (diagSum p 1) 0) = _
          rw [diagSum_mapMat, diagSum_mapMat, map_one, map_zero]
        rw [hmp]
        have htr_diag : ∀ {a b : ℕ} (X : Mat a ℂ) (Y : Mat b ℂ),
            (diagSum X Y).trace = X.trace + Y.trace := fun {a b} X Y => by
          rw [Matrix.trace, Matrix.trace, Matrix.trace, Fin.sum_univ_add]
          simp [Matrix.diag, diagSum_apply_castAdd, diagSum_apply_natAdd]
        rw [htr_diag, htr_diag, Matrix.trace_one, Fintype.card_fin, Matrix.trace_zero, add_zero,
          proj_complex_trace_eq_rank hq]
        push_cast; rfl
      have hceq : (r₁ : ℂ) = ((r + k : ℕ) : ℂ) := htr1.symm.trans htr2
      have hneq : r₁ = r + k := by exact_mod_cast hceq
      rw [hneq, htn]
    rw [hr₁_eq] at hu_conj
    let uL : unitary (Mat N (Unitization ℂ C)) := unitaryMapMat (unitizationInlHom C) u
    let p₂ : Mat N (Unitization ℂ C) := uL.1 * p₁ * star uL.1
    have hp₂ : IsStarProjection p₂ := isStarProjection_unitary_conj uL hp₁
    have hy₂ : y.1 = K0Unital.classOf p₂ hp₂ -
        K0Unital.classOf (mapMat N sC p₂) (isStarProjection_map _ hp₂) := by
      rw [hy₁, classOf_unitary_conj uL hp₁]
      have hs_conj : mapMat N sC p₂ = uL.1 * mapMat N sC p₁ * star uL.1 := by
        change mapMat N sC (uL.1 * p₁ * star uL.1) = _
        rw [map_mul, map_mul, map_star]
        have hsu : mapMat N sC uL.1 = uL.1 := by
          apply Matrix.ext; intro i j; simp [uL, sC]
        rw [hsu]
      have hcl : K0Unital.classOf (mapMat N sC p₂) (isStarProjection_map _ hp₂) =
          K0Unital.classOf (uL.1 * mapMat N sC p₁ * star uL.1)
            (isStarProjection_unitary_conj uL (isStarProjection_map _ hp₁)) :=
        congrArg K0Unital.of (Quotient.sound (projZeroEq_of_eq
          (Sigma.ext rfl (heq_of_eq (Subtype.ext hs_conj)))))
      rw [hcl, classOf_unitary_conj uL (isStarProjection_map _ hp₁)]
    have hq₂ : mapMat N (unitizationProjHom C) p₂ = stdProjℂ N (t * n) := by
      change mapMat N (unitizationProjHom C) (uL.1 * p₁ * star uL.1) = stdProjℂ N (t * n)
      rw [map_mul, map_mul, map_star]
      have hπu : mapMat N (unitizationProjHom C) uL.1 = u.1 := by
        ext i j; simp [uL]
      rw [hπu, hu_conj]
    let eM := matMulEquiv d n (A := Unitization ℂ C)
    let P_mat : Mat d (Mat n (Unitization ℂ C)) := eM.symm p₂
    have hP_mat : IsStarProjection P_mat := isStarProjection_map eM.symm.toStarAlgHom hp₂
    have hψP_mat : ∀ i j r' s', (P_mat i j r' s').fst =
        if i = j then if i.val < t then if r' = s' then 1 else 0 else 0 else 0 := fun i j r' s' => by
      have h := congrFun (congrFun hq₂ (finProdFinEquiv (i, r'))) (finProdFinEquiv (j, s'))
      have hL : mapMat N (unitizationProjHom C) p₂ (finProdFinEquiv (i, r')) (finProdFinEquiv (j, s')) =
          (P_mat i j r' s').fst := by
        change (p₂ (finProdFinEquiv (i, r')) (finProdFinEquiv (j, s'))).fst = _
        have heq : P_mat i j r' s' = p₂ (finProdFinEquiv (i, r')) (finProdFinEquiv (j, s')) := rfl
        rw [heq]
      rw [hL] at h
      rw [h, stdProjℂ, Matrix.diagonal_apply]
      have hiff_eq : finProdFinEquiv (i, r') = finProdFinEquiv (j, s') ↔ i = j ∧ r' = s' := by
        rw [finProdFinEquiv.injective.eq_iff, Prod.ext_iff]
      have hlt_iff : (finProdFinEquiv (i, r')).val < t * n ↔ i.val < t := by
        have hp := finProdFinEquiv.symm_apply_apply (i, r')
        rw [finProdFinEquiv_symm_apply] at hp
        have hdiv : (finProdFinEquiv (i, r')).val / n = i.val := congrArg (fun p => p.1.val) hp
        exact (Nat.div_lt_iff_lt_mul hn).symm.trans (by rw [hdiv])
      simp only [hiff_eq, hlt_iff]
      by_cases hij : i = j <;> by_cases hrs : r' = s' <;> by_cases hit : i.val < t <;>
        simp [hij, hrs]
    let P : Mat d (Unitization ℂ (Mat n C)) :=
      Matrix.of fun i j =>
        Unitization.inl (if i = j ∧ i.val < t then (1 : ℂ) else 0) +
          Unitization.inr (Matrix.of fun r' s' => (P_mat i j r' s').snd)
    have hιP : mapMat d ι P = P_mat := by
      apply Matrix.ext; intro i j; apply Matrix.ext; intro r' s'
      rw [mapMat_apply, unitizationMatInclRaw_apply]
      have hfst := hψP_mat i j r' s'
      apply Unitization.ext
      · rw [hfst]
        by_cases hij : i = j <;> by_cases hrs : r' = s' <;> by_cases hit : i.val < t <;>
          simp [P, hij, hrs, hit]
      · by_cases hrs : r' = s' <;> simp [P, hrs, Unitization.snd_inl]
    have hιd_inj : Function.Injective (mapMat d ι) := fun X Y hXY => by
      apply Matrix.ext; intro i j; exact hι_inj (congrFun (congrFun hXY i) j)
    have hP : IsStarProjection P :=
      ⟨hιd_inj (by rw [map_mul, hιP, hP_mat.isIdempotentElem.eq]),
       hιd_inj (by rw [map_star, hιP, hP_mat.isSelfAdjoint.star_eq])⟩
    refine ⟨K0.classOfSubScalar P hP, ?_⟩
    apply Subtype.ext
    change eA (K0Unital.map ι (K0Unital.classOf P hP -
      K0Unital.classOf (mapMat d (unitizationScalarHom (Mat n C)) P)
        (isStarProjection_map _ hP))) = y.1
    rw [map_sub, map_sub, K0Unital.map_classOf, K0Unital.map_classOf, hy₂]
    have h1 : eA (K0Unital.classOf (mapMat d ι P) (isStarProjection_map _ hP)) =
        K0Unital.classOf p₂ hp₂ := by
      have hc : K0Unital.classOf (mapMat d ι P) (isStarProjection_map _ hP) =
          K0Unital.classOf P_mat hP_mat :=
        congrArg K0Unital.of (Quotient.sound (projZeroEq_of_eq
          (Sigma.ext rfl (heq_of_eq (Subtype.ext hιP)))))
      rw [hc]
      have hst : eA (K0Unital.classOf P_mat hP_mat) =
          K0Unital.classOf (eM P_mat) (isStarProjection_map eM.toStarAlgHom hP_mat) :=
        K0Unital.lift_of (K0Unital.of.comp (vMonoidStabilityEquiv (A := Unitization ℂ C) n hn).toAddMonoidHom) _
      rw [hst]
      exact congrArg K0Unital.of (Quotient.sound (projZeroEq_of_eq
        (Sigma.ext rfl (heq_of_eq (Subtype.ext (eM.apply_symm_apply p₂))))))
    have h2 : eA (K0Unital.classOf (mapMat d ι (mapMat d (unitizationScalarHom (Mat n C)) P))
        (isStarProjection_map _ (isStarProjection_map _ hP))) =
        K0Unital.classOf (mapMat N sC p₂) (isStarProjection_map _ hp₂) := by
      have hsc_eq : mapMat d ι (mapMat d (unitizationScalarHom (Mat n C)) P) =
          eM.symm (mapMat N sC p₂) := by
        apply Matrix.ext; intro i j; apply Matrix.ext; intro r' s'
        rw [mapMat_apply, unitizationMatInclRaw_apply]
        have hfst := hψP_mat i j r' s'
        have hrhs : eM.symm (mapMat N sC p₂) i j r' s' = Unitization.inl (P_mat i j r' s').fst := rfl
        rw [hrhs]
        apply Unitization.ext
        · rw [hfst]
          by_cases hij : i = j <;> by_cases hrs : r' = s' <;> by_cases hit : i.val < t <;>
            simp [P, hij, hrs, hit]
        · by_cases hrs : r' = s' <;> simp [P, hrs, Unitization.snd_inl]
      have hc : K0Unital.classOf (mapMat d ι (mapMat d (unitizationScalarHom (Mat n C)) P))
          (isStarProjection_map _ (isStarProjection_map _ hP)) =
          K0Unital.classOf (eM.symm (mapMat N sC p₂))
            (isStarProjection_map eM.symm.toStarAlgHom (isStarProjection_map (mapMat N sC) hp₂)) :=
        congrArg K0Unital.of (Quotient.sound (projZeroEq_of_eq
          (Sigma.ext rfl (heq_of_eq (Subtype.ext hsc_eq)))))
      rw [hc]
      have hps : IsStarProjection (eM.symm (mapMat N sC p₂)) :=
        isStarProjection_map eM.symm.toStarAlgHom (isStarProjection_map (mapMat N sC) hp₂)
      have hst : eA (K0Unital.classOf (eM.symm (mapMat N sC p₂)) hps) =
          K0Unital.classOf (eM (eM.symm (mapMat N sC p₂)))
            (isStarProjection_map eM.toStarAlgHom hps) :=
        K0Unital.lift_of (K0Unital.of.comp (vMonoidStabilityEquiv (A := Unitization ℂ C) n hn).toAddMonoidHom) _
      rw [hst]
      exact congrArg K0Unital.of (Quotient.sound (projZeroEq_of_eq
        (Sigma.ext rfl (heq_of_eq (Subtype.ext (eM.apply_symm_apply _))))))
    rw [h1, h2]
lemma k0StabMap_injective {C : Type*} [NonUnitalCStarAlgebra C] (n : ℕ) (hn : 0 < n) :
    Function.Injective (k0StabMap (C := C) n hn) := by
  let ι : Unitization ℂ (Mat n C) →⋆ₐ[ℂ] Mat n (Unitization ℂ C) := unitizationMatInclRaw n
  let π₁ : Unitization ℂ (Mat n C) →⋆ₐ[ℂ] ℂ := unitizationProjHom (Mat n C)
  let σ₁ : ℂ →⋆ₐ[ℂ] Unitization ℂ (Mat n C) := unitizationInlHom (Mat n C)
  let ψ : Mat n (Unitization ℂ C) →⋆ₐ[ℂ] Mat n ℂ := mapMat n (unitizationProjHom C)
  let σ : Mat n ℂ →⋆ₐ[ℂ] Mat n (Unitization ℂ C) := mapMat n (unitizationInlHom C)
  let α : ℂ →⋆ₐ[ℂ] Mat n ℂ := scalarMatHomℂ n
  let eA : K0Unital (Mat n (Unitization ℂ C)) ≃+ K0Unital (Unitization ℂ C) :=
    K0Unital.stabilityEquiv n hn
  have hψι : ψ.comp ι = α.comp π₁ := mapMat_proj_comp_unitizationMatInclRaw n
  have hι_inj : Function.Injective ι := unitizationMatInclRaw_injective hn
  rw [injective_iff_map_eq_zero]
  intro x hx
  ·
    have hιx : K0Unital.map ι x.1 = 0 := eA.injective (by
      rw [map_zero]; exact congrArg Subtype.val hx)
    obtain ⟨d, P, hP, hx_eq⟩ := K0.exists_eq_classOfSubScalar x
    let q : Mat d ℂ := mapMat d π₁ P
    have hq : IsStarProjection q := isStarProjection_map _ hP
    obtain ⟨t, u, ht_le, hu_conj⟩ := exists_unitary_conj_eq_stdProjℂ hq
    let uL : unitary (Mat d (Unitization ℂ (Mat n C))) := unitaryMapMat σ₁ u
    let P' : Mat d (Unitization ℂ (Mat n C)) := uL.1 * P * star uL.1
    have hP' : IsStarProjection P' := isStarProjection_unitary_conj uL hP
    let Q₀ : Mat d (Unitization ℂ (Mat n C)) := mapMat d σ₁ (stdProjℂ d t)
    have hQ₀ : IsStarProjection Q₀ := isStarProjection_map _ (isStarProjection_stdProjℂ d t)
    have hx_eq' : x.1 = K0Unital.classOf P' hP' - K0Unital.classOf Q₀ hQ₀ := by
      have hx0 : (K0.classOfSubScalar P hP).1 =
          K0Unital.classOf P hP - K0Unital.classOf (mapMat d (unitizationScalarHom (Mat n C)) P)
            (isStarProjection_map _ hP) := rfl
      rw [hx_eq, hx0, classOf_unitary_conj uL hP]
      have hs_eq : mapMat d (unitizationScalarHom (Mat n C)) P =
          (star uL).1 * Q₀ * star (star uL).1 := by
        have h1 : mapMat d (unitizationScalarHom (Mat n C)) P = mapMat d σ₁ q := by
          apply Matrix.ext; intro i j; rfl
        rw [h1]
        have hq_eq : q = star u.1 * stdProjℂ d t * u.1 := by
          rw [← hu_conj]
          calc q = (star u.1 * u.1) * q * (star u.1 * u.1) := by
                rw [(Unitary.mem_iff.mp u.2).1, one_mul, mul_one]
            _ = star u.1 * (u.1 * q * star u.1) * u.1 := by simp only [mul_assoc]
        rw [hq_eq, map_mul, map_mul, map_star]
        change star uL.1 * Q₀ * uL.1 = star uL.1 * Q₀ * star (star uL.1)
        rw [star_star]
      have hcl : K0Unital.classOf (mapMat d (unitizationScalarHom (Mat n C)) P)
          (isStarProjection_map _ hP) =
          K0Unital.classOf ((star uL).1 * Q₀ * star (star uL).1)
            (isStarProjection_unitary_conj (star uL) hQ₀) :=
        congrArg K0Unital.of (Quotient.sound (projZeroEq_of_eq
          (Sigma.ext rfl (heq_of_eq (Subtype.ext hs_eq)))))
      rw [hcl, classOf_unitary_conj (star uL) hQ₀]
    have heq_ι : K0Unital.classOf (mapMat d ι P') (isStarProjection_map _ hP') =
        K0Unital.classOf (mapMat d ι Q₀) (isStarProjection_map _ hQ₀) := by
      rw [hx_eq', map_sub, K0Unital.map_classOf, K0Unital.map_classOf] at hιx
      exact sub_eq_zero.mp hιx
    obtain ⟨k, v, hv1, hv2⟩ := (K0Unital.classOf_eq_iff_exists_add_one
      (isStarProjection_map _ hP') (isStarProjection_map _ hQ₀)).mp heq_ι
    let E : Mat (d + k) (Mat n ℂ) :=
      diagSum (mapMat d α (stdProjℂ d t)) (1 : Mat k (Mat n ℂ))
    have hE_proj : IsStarProjection E :=
      isStarProjection_diagSum (isStarProjection_map _ (isStarProjection_stdProjℂ d t))
        isStarProjection_one_mat
    have hπP' : mapMat d π₁ P' = stdProjℂ d t := by
      change mapMat d π₁ (uL.1 * P * star uL.1) = stdProjℂ d t
      rw [map_mul, map_mul, map_star]
      have hπu : mapMat d π₁ uL.1 = u.1 := by ext i j; simp [uL, π₁, σ₁]
      rw [hπu, hu_conj]
    have hψ_ιP' : mapMat d ψ (mapMat d ι P') = mapMat d α (stdProjℂ d t) := by
      have hc : mapMat d ψ (mapMat d ι P') = mapMat d (ψ.comp ι) P' :=
        (congrFun (congrArg DFunLike.coe (mapMat_comp d ψ ι)) P').symm
      rw [hc, hψι, mapMat_comp, StarAlgHom.comp_apply, hπP']
    have hψ_ιQ₀ : mapMat d ψ (mapMat d ι Q₀) = mapMat d α (stdProjℂ d t) := by
      have hc : mapMat d ψ (mapMat d ι Q₀) = mapMat d (ψ.comp ι) Q₀ :=
        (congrFun (congrArg DFunLike.coe (mapMat_comp d ψ ι)) Q₀).symm
      rw [hc, hψι, mapMat_comp, StarAlgHom.comp_apply]
      have : mapMat d π₁ Q₀ = stdProjℂ d t := by ext i j; simp [Q₀, π₁, σ₁]
      rw [this]
    let v₀ : Mat (d + k) (Mat n ℂ) := mapMat (d + k) ψ v
    have hv₀1 : v₀ᴴ * v₀ = E := by
      change star (mapMat (d + k) ψ v) * mapMat (d + k) ψ v = E
      rw [← map_star, ← map_mul, show star v * v = vᴴ * v from rfl, hv1, diagSum_mapMat,
        hψ_ιP', map_one]
    have hv₀2 : v₀ * v₀ᴴ = E := by
      change mapMat (d + k) ψ v * star (mapMat (d + k) ψ v) = E
      rw [← map_star, ← map_mul, show v * star v = v * vᴴ from rfl, hv2, diagSum_mapMat,
        hψ_ιQ₀, map_one]
    have hve : v₀ * E = v₀ := by
      let z := v₀ - v₀ * E
      let eMat := matMulEquiv (d + k) n (A := ℂ)
      have hz0 : z * zᴴ = 0 := by
        change (v₀ - v₀ * E) * star (v₀ - v₀ * E) = 0
        rw [star_sub, star_mul, hE_proj.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub]
        have ha : v₀ * v₀ᴴ = E := hv₀2
        have hb : v₀ * (E * v₀ᴴ) = E := by
          calc v₀ * (E * v₀ᴴ) = v₀ * ((v₀ᴴ * v₀) * v₀ᴴ) := by rw [hv₀1]
            _ = (v₀ * v₀ᴴ) * (v₀ * v₀ᴴ) := by simp only [mul_assoc]
            _ = E * E := by rw [hv₀2]
            _ = E := hE_proj.isIdempotentElem.eq
        have hc : v₀ * E * v₀ᴴ = E := by rw [mul_assoc, hb]
        have hd : v₀ * E * (E * v₀ᴴ) = E := by
          calc v₀ * E * (E * v₀ᴴ) = v₀ * (E * E) * v₀ᴴ := by simp only [mul_assoc]
            _ = v₀ * E * v₀ᴴ := by rw [hE_proj.isIdempotentElem.eq]
            _ = E := hc
        change v₀ * v₀ᴴ - v₀ * (E * v₀ᴴ) - (v₀ * E * v₀ᴴ - v₀ * E * (E * v₀ᴴ)) = 0
        rw [ha, hb, hc, hd, sub_self]
      have hz_eq : eMat z = 0 := complex_mat_eq_zero_of_mul_conjTranspose_eq_zero
        (by rw [show (eMat z)ᴴ = eMat zᴴ from (map_star eMat z).symm, ← map_mul, hz0, map_zero])
      exact (sub_eq_zero.mp (eMat.injective (show eMat z = eMat 0 by rw [hz_eq, map_zero]))).symm
    have hev : E * v₀ = v₀ := by
      have : v₀ᴴ * E = v₀ᴴ := by
        let z := v₀ᴴ - v₀ᴴ * E
        let eMat := matMulEquiv (d + k) n (A := ℂ)
        have hz0 : z * zᴴ = 0 := by
          change (v₀ᴴ - v₀ᴴ * E) * star (v₀ᴴ - v₀ᴴ * E) = 0
          rw [star_sub, star_mul, hE_proj.isSelfAdjoint.star_eq,
            show star v₀ᴴ = v₀ from star_star v₀, sub_mul, mul_sub, mul_sub]
          have ha : v₀ᴴ * v₀ = E := hv₀1
          have hb : v₀ᴴ * (E * v₀) = E := by
            calc v₀ᴴ * (E * v₀) = v₀ᴴ * ((v₀ * v₀ᴴ) * v₀) := by rw [hv₀2]
              _ = (v₀ᴴ * v₀) * (v₀ᴴ * v₀) := by simp only [mul_assoc]
              _ = E * E := by rw [hv₀1]
              _ = E := hE_proj.isIdempotentElem.eq
          have hc : v₀ᴴ * E * v₀ = E := by rw [mul_assoc, hb]
          have hd : v₀ᴴ * E * (E * v₀) = E := by
            calc v₀ᴴ * E * (E * v₀) = v₀ᴴ * (E * E) * v₀ := by simp only [mul_assoc]
              _ = v₀ᴴ * E * v₀ := by rw [hE_proj.isIdempotentElem.eq]
              _ = E := hc
          rw [ha, hb, hc, hd, sub_self]
        have hz_eq : eMat z = 0 := complex_mat_eq_zero_of_mul_conjTranspose_eq_zero
          (by rw [show (eMat z)ᴴ = eMat zᴴ from (map_star eMat z).symm, ← map_mul, hz0, map_zero])
        exact (sub_eq_zero.mp (eMat.injective (show eMat z = eMat 0 by rw [hz_eq, map_zero]))).symm
      have hst := congrArg star this
      rw [star_mul, hE_proj.isSelfAdjoint.star_eq] at hst
      change E * star (star v₀) = star (star v₀) at hst
      rwa [star_star] at hst
    let w : Mat (d + k) (Mat n ℂ) := v₀ + (1 - E)
    have hE_idem : E * E = E := hE_proj.isIdempotentElem.eq
    have hE_sa : star E = E := hE_proj.isSelfAdjoint.star_eq
    have hw_star : star w = v₀ᴴ + (1 - E) := by simp only [w, star_add, star_sub, star_one, hE_sa]; rfl
    have h1E_v₀ : (1 - E) * v₀ = 0 := by rw [sub_mul, one_mul, hev, sub_self]
    have hv₀_1E : v₀ * (1 - E) = 0 := by rw [mul_sub, mul_one, hve, sub_self]
    have hv₀h_1E : v₀ᴴ * (1 - E) = 0 := by
      have := congrArg star h1E_v₀; rwa [star_mul, star_sub, star_one, hE_sa, star_zero] at this
    have h1E_v₀h : (1 - E) * v₀ᴴ = 0 := by
      have := congrArg star hv₀_1E
      rw [star_mul, star_sub, star_one, hE_sa, star_zero] at this
      exact this
    have h1E_sq : (1 - E) * (1 - E) = 1 - E := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hE_idem]; abel
    have hw1 : star w * w = 1 := by
      rw [hw_star]; dsimp only [w]
      rw [add_mul, mul_add, mul_add, show v₀ᴴ * v₀ = E from hv₀1, hv₀h_1E, h1E_v₀, h1E_sq]
      abel
    have hw2 : w * star w = 1 := by
      rw [hw_star]; dsimp only [w]
      rw [add_mul, mul_add, mul_add, show v₀ * v₀ᴴ = E from hv₀2, hv₀_1E, h1E_v₀h, h1E_sq]
      abel
    let v' : Mat (d + k) (Unitization ℂ (Mat n C)) :=
      Matrix.of fun i j =>
        Unitization.inl (if i = j then if h : i.val < d then if i.val < t then 1 else 0 else 1 else 0) +
          Unitization.inr (Matrix.of fun r' s' => ((mapMat (d + k) σ (star w) * v) i j r' s').snd)
    have hψv' : mapMat (d + k) ψ (mapMat (d + k) σ (star w) * v) = E := by
      rw [map_mul]
      have hψσ : mapMat (d + k) ψ (mapMat (d + k) σ (star w)) = star w := by
        ext i j r' s'; simp [ψ, σ]
      rw [hψσ, hw_star, add_mul, show v₀ᴴ * v₀ = E from hv₀1, h1E_v₀, add_zero]
    have hιv' : mapMat (d + k) ι v' = mapMat (d + k) σ (star w) * v := by
      apply Matrix.ext; intro i j; apply Matrix.ext; intro r' s'
      have h0 := congrFun (congrFun (congrFun (congrFun hψv' i) j) r') s'
      have hE_entry : E i j r' s' =
          if i = j then if i.val < d then if i.val < t then if r' = s' then 1 else 0 else 0
            else if r' = s' then 1 else 0 else 0 := by
        by_cases hi : i.val < d <;> by_cases hj : j.val < d
        · have hi' : i = Fin.castAdd k ⟨i.val, hi⟩ := Fin.ext rfl
          have hj' : j = Fin.castAdd k ⟨j.val, hj⟩ := Fin.ext rfl
          rw [hi', hj', show E (Fin.castAdd k ⟨i.val, hi⟩) (Fin.castAdd k ⟨j.val, hj⟩) =
            mapMat d α (stdProjℂ d t) ⟨i.val, hi⟩ ⟨j.val, hj⟩ from diagSum_apply_castAdd _ _ _ _]
          have hfin : (⟨i.val, hi⟩ : Fin d) = ⟨j.val, hj⟩ ↔ i = j := by
            simp [Fin.ext_iff]
          by_cases hij : i = j
          · subst hij
            by_cases hit : i.val < t <;> by_cases hrs : r' = s' <;>
              simp [α, scalarMatHomℂ, stdProjℂ, Matrix.algebraMap_eq_diagonal,
                hrs, hit, hi]
          · have hfij : (⟨i.val, hi⟩ : Fin d) ≠ ⟨j.val, hj⟩ := mt hfin.mp hij
            simp [stdProjℂ, hij, hfij]
        · have hi' : i = Fin.castAdd k ⟨i.val, hi⟩ := Fin.ext rfl
          have hj' : j = Fin.natAdd d ⟨j.val - d, by omega⟩ := Fin.ext (by simp; omega)
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          have hE0 : E i j = 0 := by
            rw [hi', hj']; exact diagSum_apply_castAdd_natAdd _ _ _ _
          simp [hE0, hij]
        · have hi' : i = Fin.natAdd d ⟨i.val - d, by omega⟩ := Fin.ext (by simp; omega)
          have hj' : j = Fin.castAdd k ⟨j.val, hj⟩ := Fin.ext rfl
          have hij : i ≠ j := fun h => hi (h ▸ hj)
          have hE0 : E i j = 0 := by
            rw [hi', hj']; exact diagSum_apply_natAdd_castAdd _ _ _ _
          simp [hE0, hij]
        · have hi' : i = Fin.natAdd d ⟨i.val - d, by omega⟩ := Fin.ext (by simp; omega)
          have hj' : j = Fin.natAdd d ⟨j.val - d, by omega⟩ := Fin.ext (by simp; omega)
          rw [hi', hj', show E (Fin.natAdd d ⟨i.val - d, by omega⟩)
            (Fin.natAdd d ⟨j.val - d, by omega⟩) =
            (1 : Mat k (Mat n ℂ)) ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩ from
            diagSum_apply_natAdd _ _ _ _]
          have hfin : (⟨i.val - d, by omega⟩ : Fin k) = ⟨j.val - d, by omega⟩ ↔ i = j := by
            constructor
            · intro h; exact Fin.ext (by have hv := congrArg Fin.val h; simp only at hv; omega)
            · intro h; exact Fin.ext (by subst h; rfl)
          by_cases hij : i = j
          · subst hij
            by_cases hrs : r' = s' <;>
              simp [Matrix.one_apply, hrs]
          · have hfij : (⟨i.val - d, by omega⟩ : Fin k) ≠ ⟨j.val - d, by omega⟩ := mt hfin.mp hij
            simp [hfij]
            intro heq; exact absurd (Fin.ext heq) hfij
      rw [hE_entry] at h0
      have h0' : ((mapMat (d + k) σ (star w) * v) i j r' s').fst =
          if i = j then if i.val < d then if i.val < t then if r' = s' then 1 else 0 else 0
            else if r' = s' then 1 else 0 else 0 := h0
      rw [mapMat_apply, unitizationMatInclRaw_apply]
      apply Unitization.ext
      · rw [h0']
        by_cases hij : i = j
        · subst hij
          by_cases hid : i.val < d
          · by_cases hit : i.val < t <;> by_cases hrs : r' = s' <;>
              simp [v', hid, hit, hrs]
          · by_cases hrs : r' = s' <;> simp [v', hid, hrs]
        · by_cases hrs : r' = s' <;> simp [v', hij, hrs]
      · by_cases hrs : r' = s' <;> simp [v', hrs, Unitization.snd_inl]
    have hιdk_inj : Function.Injective (mapMat (d + k) ι) := fun X Y hXY => by
      apply Matrix.ext; intro i j; exact hι_inj (congrFun (congrFun hXY i) j)
    have hσE : mapMat (d + k) σ E = diagSum (mapMat d ι Q₀) (1 : Mat k (Mat n (Unitization ℂ C))) := by
      change mapMat (d + k) σ (diagSum (mapMat d α (stdProjℂ d t)) 1) = _
      rw [diagSum_mapMat, map_one]
      congr 1
      apply Matrix.ext; intro i j; apply Matrix.ext; intro r' s'
      rw [mapMat_apply, mapMat_apply, mapMat_apply, mapMat_apply, unitizationMatInclRaw_apply]
      apply Unitization.ext
      · by_cases hij : i = j
        · subst hij
          by_cases hit : i.val < t <;> by_cases hrs : r' = s' <;>
            simp [α, scalarMatHomℂ, Q₀, σ₁, stdProjℂ,
              Matrix.algebraMap_eq_diagonal, hit, hrs]
        · by_cases hrs : r' = s' <;>
            simp [α, scalarMatHomℂ, Q₀, σ₁, stdProjℂ, hij, hrs]
      · by_cases hrs : r' = s' <;> simp [α, scalarMatHomℂ, Q₀, σ₁, hrs, Unitization.snd_inl]
    have hv'1 : v'ᴴ * v' = diagSum P' (1 : Mat k (Unitization ℂ (Mat n C))) :=
      hιdk_inj (by
        rw [show v'ᴴ * v' = star v' * v' from rfl, map_mul, map_star, hιv',
          diagSum_mapMat, map_one, star_mul, ← map_star, star_star]
        calc star v * mapMat (d + k) σ w * (mapMat (d + k) σ (star w) * v)
            = star v * (mapMat (d + k) σ w * mapMat (d + k) σ (star w)) * v := by
              simp only [mul_assoc]
          _ = star v * mapMat (d + k) σ (w * star w) * v := by rw [← map_mul]
          _ = vᴴ * v := by rw [hw2, map_one, mul_one]; rfl
          _ = diagSum (mapMat d ι P') 1 := hv1)
    have hv'2 : v' * v'ᴴ = diagSum Q₀ (1 : Mat k (Unitization ℂ (Mat n C))) :=
      hιdk_inj (by
        rw [show v' * v'ᴴ = v' * star v' from rfl, map_mul, map_star, hιv',
          diagSum_mapMat, map_one, ← hσE, star_mul, ← map_star, star_star]
        calc mapMat (d + k) σ (star w) * v * (star v * mapMat (d + k) σ w)
            = mapMat (d + k) σ (star w) * (v * vᴴ) * mapMat (d + k) σ w := by
              simp only [mul_assoc]; rfl
          _ = mapMat (d + k) σ (star w * E * w) := by
              have hv2' : v * vᴴ = diagSum (mapMat d ι Q₀) 1 := hv2
              rw [hv2', ← hσE, ← map_mul, ← map_mul]
          _ = mapMat (d + k) σ E := by
              have hwew : star w * E * w = E := by
                rw [hw_star, add_mul, sub_mul, one_mul, hE_idem, sub_self, add_zero]
                dsimp only [w]
                rw [mul_add, mul_sub, mul_one,
                  show v₀ᴴ * E = v₀ᴴ by
                    have := congrArg star hev
                    rwa [star_mul, hE_sa] at this,
                  hv₀1, show v₀ᴴ - v₀ᴴ * E = v₀ᴴ * (1 - E) by rw [mul_sub, mul_one],
                  hv₀h_1E, add_zero]
              rw [hwew])
    have heqPQ : K0Unital.classOf P' hP' = K0Unital.classOf Q₀ hQ₀ :=
      (K0Unital.classOf_eq_iff_exists_add_one hP' hQ₀).mpr ⟨k, v', hv'1, hv'2⟩
    apply Subtype.ext
    rw [hx_eq', heqPQ, sub_self]; rfl
/-- **Matrix stability of `K₀` for general (possibly non-unital) C*-algebras**:
`K0 (Mat n C) ≃+ K0 C` for every `n > 0`. -/
noncomputable def K0.stabilityEquiv {C : Type*} [NonUnitalCStarAlgebra C] (n : ℕ) (hn : 0 < n) :
    K0 (Mat n C) ≃+ K0 C :=
  AddEquiv.ofBijective (k0StabMap n hn) ⟨k0StabMap_injective n hn, k0StabMap_surjective n hn⟩

end K0Stability

section K1Stability

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- The unital `⋆`-homomorphism `ℂ →⋆ₐ[ℂ] A` given by `algebraMap`. -/
private def algMapStarHom (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] :
    ℂ →⋆ₐ[ℂ] A where
  toAlgHom := Algebra.ofId ℂ A
  map_star' c := by
    change algebraMap ℂ A (star c) = star (algebraMap ℂ A c)
    simp [Algebra.algebraMap_eq_smul_one, star_smul]

/-- Permutation unitary matrix `P i j = 1` if `e j = i` else `0`. -/
private def permUnitary {k : ℕ} (e : Fin k ≃ Fin k) : unitary (Mat k ℂ) :=
  ⟨Matrix.of fun i j => if e j = i then 1 else 0, by
    rw [Unitary.mem_iff]
    constructor <;> (ext i j; rw [Matrix.mul_apply, Matrix.one_apply])
    · rw [Finset.sum_eq_single (e i)]
      · simp [e.injective.eq_iff, eq_comm]
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single (e.symm i)]
      · simp [Equiv.apply_symm_apply, eq_comm]
      · intro r _ hr
        have : e r ≠ i := fun h => hr (by rw [← h, Equiv.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- Any permutation conjugation of a unitary matrix over a C*-algebra is joined to itself
by a continuous path (using `unitary_complex_joined_one`). -/
private lemma joined_perm_conj {C : Type*} [CStarAlgebra C] {k : ℕ} (e : Fin k ≃ Fin k)
    (u : unitary (Mat k C)) :
    Joined (⟨Matrix.of fun i j => u.1 (e.symm i) (e.symm j), by
      rw [Unitary.mem_iff]
      constructor
      · ext i j; rw [Matrix.mul_apply, ← e.sum_comp]
        have h := congrFun (congrFun (Unitary.mem_iff.mp u.2).1 (e.symm i)) (e.symm j)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          e.symm.injective.eq_iff] using h
      · ext i j; rw [Matrix.mul_apply, ← e.sum_comp]
        have h := congrFun (congrFun (Unitary.mem_iff.mp u.2).2 (e.symm i)) (e.symm j)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          e.symm.injective.eq_iff] using h⟩ : unitary (Mat k C)) u := by
  let P : unitary (Mat k C) := unitaryMapMat (algMapStarHom C) (permUnitary e)
  have hP_eq : P * u * star P = ⟨Matrix.of fun i j => u.1 (e.symm i) (e.symm j), by
    rw [Unitary.mem_iff]
    constructor
    · ext i j; rw [Matrix.mul_apply, ← e.sum_comp]
      have h := congrFun (congrFun (Unitary.mem_iff.mp u.2).1 (e.symm i)) (e.symm j)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        e.symm.injective.eq_iff] using h
    · ext i j; rw [Matrix.mul_apply, ← e.sum_comp]
      have h := congrFun (congrFun (Unitary.mem_iff.mp u.2).2 (e.symm i)) (e.symm j)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        e.symm.injective.eq_iff] using h⟩ := by
    apply Subtype.ext; ext i j
    change ((P.1 * u.1) * P.1ᴴ) i j = u.1 (e.symm i) (e.symm j)
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i)]
      · simp [P, unitaryMapMat, permUnitary, algMapStarHom, Matrix.conjTranspose_apply,
          Equiv.apply_symm_apply]
      · intro r _ hr
        have : e r ≠ i := fun h => hr (by rw [← h, Equiv.symm_apply_apply])
        simp [P, unitaryMapMat, permUnitary, algMapStarHom, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr
      have : e r ≠ j := fun h => hr (by rw [← h, Equiv.symm_apply_apply])
      simp [P, unitaryMapMat, permUnitary, algMapStarHom, Matrix.conjTranspose_apply, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨γ⟩ := unitary_complex_joined_one (permUnitary e)
  have hcont : Continuous (unitaryMapMat (n := k) (algMapStarHom C)) :=
    Continuous.subtype_mk
      (continuous_pi fun i => continuous_pi fun j =>
        (starAlgHom_continuous (algMapStarHom C)).comp
          ((continuous_apply j).comp ((continuous_apply i).comp
            (continuous_subtype_val : Continuous (Subtype.val : unitary (Mat k ℂ) → Mat k ℂ))))) _
  refine ⟨{
    toFun := fun t => unitaryMapMat (algMapStarHom C) (γ t) * u *
      star (unitaryMapMat (algMapStarHom C) (γ t))
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have hc := continuous_subtype_val.comp (hcont.comp γ.continuous)
      exact (hc.mul continuous_const).mul (continuous_star.comp hc)
    source' := by rw [γ.source, hP_eq]
    target' := by rw [γ.target, map_one, one_mul, star_one, mul_one] }⟩

/-- Corner unitary embedding `U_m(A) →* U_m(Mat n A)` placing `u` in the `(0, 0)` entry and `1`
on the remaining diagonal. -/
def cornerUnitaryMap (n : ℕ) (hn : 0 < n) (m : ℕ) :
    unitary (Mat m A) →* unitary (Mat m (Mat n A)) where
  toFun u := ⟨Matrix.of fun i j => Matrix.of fun r s =>
    if r = ⟨0, hn⟩ ∧ s = ⟨0, hn⟩ then u.1 i j
    else if i = j ∧ r = s then 1 else 0, by
    rw [Unitary.mem_iff]
    constructor
    · ext i j r s
      rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [show (if i = j then (1 : Mat n A) else 0) r s =
          if i = j then if r = s then 1 else 0 else 0 by by_cases hij : i = j <;> simp [hij, Matrix.one_apply]]
      by_cases hr : r = ⟨0, hn⟩ <;> by_cases hs : s = ⟨0, hn⟩
      · subst hr; subst hs
        have h := congrFun (congrFun (Unitary.mem_iff.mp u.2).1 i) j
        rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply] at h
        simp only [Matrix.conjTranspose_apply] at h
        trans (∑ k : Fin m, star (u.1 k i) * u.1 k j)
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp
          · intro t _ ht; simp [ht]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simpa using h
      · rw [show (if i = j then if r = s then (1 : A) else 0 else 0) = 0 by
          have hrs : r ≠ s := fun h => hs (h ▸ hr); simp [hrs]]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : t = ⟨0, hn⟩
        · subst ht; simp [hs, Ne.symm hs]
        · simp [ht, hr]
      · rw [show (if i = j then if r = s then (1 : A) else 0 else 0) = 0 by
          have hrs : r ≠ s := fun h => hr (h.symm ▸ hs); simp [hrs]]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : t = ⟨0, hn⟩
        · subst ht; simp [hr, Ne.symm hr]
        · simp [ht, hs]
      · rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single r]
          · by_cases hij : i = j <;> by_cases hrs : r = s <;> simp [hr, hs, hij, hrs]
          · intro t _ ht; simp [hr, ht]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro k _ hk
          refine Finset.sum_eq_zero fun t _ => ?_
          simp [hr, hk]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · ext i j r s
      rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [show (if i = j then (1 : Mat n A) else 0) r s =
          if i = j then if r = s then 1 else 0 else 0 by by_cases hij : i = j <;> simp [hij, Matrix.one_apply]]
      by_cases hr : r = ⟨0, hn⟩ <;> by_cases hs : s = ⟨0, hn⟩
      · subst hr; subst hs
        have h := congrFun (congrFun (Unitary.mem_iff.mp u.2).2 i) j
        rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply] at h
        simp only [Matrix.conjTranspose_apply] at h
        trans (∑ k : Fin m, u.1 i k * star (u.1 j k))
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp
          · intro t _ ht; simp [ht, Ne.symm ht]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simpa using h
      · rw [show (if i = j then if r = s then (1 : A) else 0 else 0) = 0 by
          have hrs : r ≠ s := fun h => hs (h ▸ hr); simp [hrs]]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : t = ⟨0, hn⟩
        · subst ht; simp [hs]
        · simp [ht, hr, Ne.symm ht]
      · rw [show (if i = j then if r = s then (1 : A) else 0 else 0) = 0 by
          have hrs : r ≠ s := fun h => hr (h.symm ▸ hs); simp [hrs]]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : t = ⟨0, hn⟩
        · subst ht; simp [hr]
        · simp [ht, hs, Ne.symm ht]
      · rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single r]
          · by_cases hij : i = j <;> by_cases hrs : r = s <;> simp [hr, hs, hij, hrs, eq_comm]
          · intro t _ ht; simp [hr, Ne.symm ht]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro k _ hk
          refine Finset.sum_eq_zero fun t _ => ?_
          simp [hr, Ne.symm hk]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem⟩
  map_one' := by
    apply Subtype.ext; ext i j r s
    by_cases h1 : r = ⟨0, hn⟩ ∧ s = ⟨0, hn⟩ <;> by_cases h2 : i = j <;>
      simp [h1, h2, Matrix.one_apply]
  map_mul' u v := by
    apply Subtype.ext; ext i j r s
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Matrix.sum_apply, Matrix.of_apply]
    by_cases hr : r = ⟨0, hn⟩ <;> by_cases hs : s = ⟨0, hn⟩
    · subst hr; subst hs
      simp only [and_self, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp
      · intro t _ ht; simp [ht]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hs, and_false, ↓reduceIte, show r ≠ s from fun h => hs (h ▸ hr)]
      symm; refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
      by_cases ht : t = ⟨0, hn⟩
      · subst ht; simp [Ne.symm hs]
      · simp [ht, hr, Ne.symm ht]
    · simp only [hr, false_and, ↓reduceIte, show r ≠ s from fun h => hr (h.symm ▸ hs),
        and_false]
      symm; refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
      by_cases ht : t = ⟨0, hn⟩
      · subst ht; simp [hr]
      · simp [ht, hs]
    · symm
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single r]
        · by_cases hij : i = j <;> by_cases hrs : r = s <;> simp [hr, hs, hij, hrs]
        · intro t _ ht; simp [hr, Ne.symm ht]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro k _ hk; refine Finset.sum_eq_zero fun t _ => ?_; simp [hr, Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma cornerUnitaryMap_embedTo {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C]
    (n : ℕ) (hn : 0 < n) {m k : ℕ} (hm : m ≤ k) (w : unitary (Mat m C)) :
    unitaryEmbedTo hm (cornerUnitaryMap (A := C) n hn m w) =
      cornerUnitaryMap (A := C) n hn k (unitaryEmbedTo hm w) := by
  apply Subtype.ext; ext i j r s
  rw [coe_unitaryEmbedTo_apply]
  have hL : (if h : i.val < m then
    if h' : j.val < m then (cornerUnitaryMap (A := C) n hn m w).1 ⟨i.val, h⟩ ⟨j.val, h'⟩ r s
    else 0
    else (if i = j then (1 : Mat n C) else 0) r s) =
    if r = ⟨0, hn⟩ ∧ s = ⟨0, hn⟩ then
      (if h : i.val < m then if h' : j.val < m then w.1 ⟨i.val, h⟩ ⟨j.val, h'⟩ else 0
       else if i = j then 1 else 0)
    else if i = j ∧ r = s then 1 else 0 := by
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [hi, hj, ↓reduceDIte, cornerUnitaryMap, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.of_apply, Fin.mk.injEq, ← Fin.ext_iff]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      by_cases hrs : r = ⟨0, hn⟩ ∧ s = ⟨0, hn⟩ <;> simp [hi, hj, hij, hrs]
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      by_cases hrs : r = ⟨0, hn⟩ ∧ s = ⟨0, hn⟩ <;> simp [hi, hij, hrs]
    · simp only [hi, ↓reduceDIte]
      by_cases hij : i = j
      · subst hij
        by_cases hr : r = ⟨0, hn⟩ <;> by_cases hs : s = ⟨0, hn⟩
        · subst hr; subst hs; simp
        · subst hr; simp [hs, Ne.symm hs, Matrix.one_apply_ne (Ne.symm hs)]
        · subst hs; simp [hr, Matrix.one_apply_ne hr]
        · by_cases hrs : r = s <;> simp [hr, hrs, Matrix.one_apply]
      · by_cases hrs : r = ⟨0, hn⟩ ∧ s = ⟨0, hn⟩ <;> simp [hij, hrs]
  have hR : (cornerUnitaryMap (A := C) n hn k (unitaryEmbedTo hm w)).1 i j r s =
    if r = ⟨0, hn⟩ ∧ s = ⟨0, hn⟩ then
      (if h : i.val < m then if h' : j.val < m then w.1 ⟨i.val, h⟩ ⟨j.val, h'⟩ else 0
       else if i = j then 1 else 0)
    else if i = j ∧ r = s then 1 else 0 := by
    change (if r = ⟨0, hn⟩ ∧ s = ⟨0, hn⟩ then (unitaryEmbedTo hm w).1 i j
      else if i = j ∧ r = s then 1 else 0) = _
    rw [coe_unitaryEmbedTo_apply]
  have hL' : (if h : i.val < m then
    if h' : j.val < m then (cornerUnitaryMap (A := C) n hn m w).1 ⟨i.val, h⟩ ⟨j.val, h'⟩
    else 0
    else if i = j then (1 : Mat n C) else 0) r s =
    if h : i.val < m then
      if h' : j.val < m then (cornerUnitaryMap (A := C) n hn m w).1 ⟨i.val, h⟩ ⟨j.val, h'⟩ r s
      else 0
    else (if i = j then (1 : Mat n C) else 0) r s := by
    by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp [hi, hj]
  exact hL'.trans (hL.trans hR.symm)

def k1StabToU {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C] (n m : ℕ) :
    unitary (Mat m (Mat n C)) →* unitary (Mat (m * n) C) :=
  { toFun := fun u => ⟨matMulEquiv m n u.1, by
      rw [Unitary.mem_iff]
      exact ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp u.2).1, map_one],
        by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp u.2).2, map_one]⟩⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun u v => Subtype.ext (map_mul _ _ _) }

noncomputable def k1StabToF {C : Type*} [CStarAlgebra C] (n : ℕ) (hn : 0 < n) :
    K1Unital (Mat n C) →+ K1Unital C :=
  let toU := k1StabToU (C := C) n
  { toFun := Quotient.lift (fun u => K1Unital.classOf (toU u.1 u.2))
        fun u v ⟨k, hu, hv, hj⟩ => by
          refine Quotient.sound ⟨k * n, Nat.mul_le_mul_right n hu, Nat.mul_le_mul_right n hv, ?_⟩
          have hcomm : ∀ {m : ℕ} (hm : m ≤ k) (w : unitary (Mat m (Mat n C))),
              unitaryEmbedTo (Nat.mul_le_mul_right n hm) (toU m w) =
                toU k (unitaryEmbedTo hm w) := fun {m} hm w => by
            apply Subtype.ext; ext i j
            have hi := finProdFinEquiv_symm_eq hn i
            have hj := finProdFinEquiv_symm_eq hn j
            rw [coe_unitaryEmbedTo_apply]
            change _ = (unitaryEmbedTo hm w).1 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
              (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
            rw [coe_unitaryEmbedTo_apply]
            have hlt_i : i.val < m * n ↔ i.val / n < m := (Nat.div_lt_iff_lt_mul hn).symm
            have hlt_j : j.val < m * n ↔ j.val / n < m := (Nat.div_lt_iff_lt_mul hn).symm
            have hdiv_eq : i.divNat = j.divNat ↔ i.val / n = j.val / n := by
              simp [Fin.ext_iff, Fin.divNat]
            have hmod_eq : i.modNat = j.modNat ↔ i.val % n = j.val % n := by
              simp [Fin.ext_iff, Fin.modNat]
            by_cases hi' : i.val < m * n <;> by_cases hj' : j.val < m * n
            · have hi1 : i.val / n < m := hlt_i.mp hi'
              have hj1 : j.val / n < m := hlt_j.mp hj'
              rw [dite_eq_left hi', dite_eq_left hj', hi, hj]
              simp only [hi1, hj1, ↓reduceDIte, toU]
              rfl
            · have hi1 : i.val / n < m := hlt_i.mp hi'
              have hj1 : ¬ j.val / n < m := mt hlt_j.mpr hj'
              rw [dite_eq_left hi', dite_eq_right hj', hi, hj]
              simp only [hi1, hj1, ↓reduceDIte]; rfl
            · have hi1 : ¬ i.val / n < m := mt hlt_i.mpr hi'
              have hj1 : j.val / n < m := hlt_j.mp hj'
              have hij : i ≠ j := fun h => hi' (h ▸ hj')
              have hne : (⟨i.val / n, (Nat.div_lt_iff_lt_mul hn).mpr i.isLt⟩ : Fin k) ≠
                  ⟨j.val / n, (Nat.div_lt_iff_lt_mul hn).mpr j.isLt⟩ := fun h => by
                have hv : i.val / n = j.val / n := congrArg Fin.val h
                exact hi1 (hv ▸ hj1)
              rw [dite_eq_right hi', ite_eq_right hij, hi, hj]
              simp only [hi1, hne, ↓reduceDIte, ↓reduceIte]; rfl
            · have hi1 : ¬ i.val / n < m := mt hlt_i.mpr hi'
              rw [dite_eq_right hi', hi, hj]
              by_cases hij : i = j
              · subst hij
                simp only [hi1, ↓reduceDIte, ↓reduceIte]
                exact (Matrix.one_apply_eq _).symm
              · by_cases hd : i.divNat = j.divNat
                · have hdv : i.val / n = j.val / n := hdiv_eq.mp hd
                  have hfeq : (⟨i.val / n, (Nat.div_lt_iff_lt_mul hn).mpr i.isLt⟩ : Fin k) =
                      ⟨j.val / n, (Nat.div_lt_iff_lt_mul hn).mpr j.isLt⟩ := Fin.ext hdv
                  have hm' : (⟨i.val % n, Nat.mod_lt _ hn⟩ : Fin n) ≠ ⟨j.val % n, Nat.mod_lt _ hn⟩ :=
                    fun hmod => hij (finProdFinEquiv.symm.injective (by
                      rw [hi, hj]
                      exact Prod.ext (Fin.ext hdv) hmod))
                  simp only [hij, hi1, hfeq, ↓reduceDIte, ↓reduceIte]
                  exact (Matrix.one_apply_ne hm').symm
                · have hne : (⟨i.val / n, (Nat.div_lt_iff_lt_mul hn).mpr i.isLt⟩ : Fin k) ≠
                      ⟨j.val / n, (Nat.div_lt_iff_lt_mul hn).mpr j.isLt⟩ := fun h =>
                    hd (hdiv_eq.mpr (congrArg Fin.val h))
                  simp only [hij, hi1, hne, ↓reduceDIte, ↓reduceIte]; rfl
          rw [hcomm hu u.2, hcomm hv v.2]
          obtain ⟨γ⟩ := hj
          exact ⟨γ.map (Continuous.subtype_mk
            ((continuous_matMulEquiv k n).comp continuous_subtype_val) _)⟩
    map_zero' := by
      change K1Unital.classOf (toU 0 1) = 0
      rw [map_one, K1Unital.classOf_one]
    map_add' := Quotient.ind fun u => Quotient.ind fun v => by
        change K1Unital.classOf (toU (u.1 + v.1) (unitaryDiagSum u.2 v.2)) =
          K1Unital.classOf (unitaryDiagSum (toU u.1 u.2) (toU v.1 v.2))
        have h := matMulEquiv_diagSum u.2.1 v.2.1
        rw [← K1Unital.classOf_cast (Nat.add_mul u.1 v.1 n).symm
          (unitaryDiagSum (toU u.1 u.2) (toU v.1 v.2))]
        congr 1; apply Subtype.ext; exact h }
lemma continuous_cornerUnitaryMap {C : Type*} [CStarAlgebra C] (n : ℕ) (hn : 0 < n) (k : ℕ) :
    Continuous (cornerUnitaryMap (A := C) n hn k) :=
  Continuous.subtype_mk
    (continuous_pi fun i => continuous_pi fun j =>
      continuous_pi fun r => continuous_pi fun s => by
        by_cases hrs : r = ⟨0, hn⟩ ∧ s = ⟨0, hn⟩
        · have hc : Continuous fun w : unitary (Mat k C) => w.1 i j :=
            (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
          refine hc.congr fun w => ?_
          change w.1 i j = if r = ⟨0, hn⟩ ∧ s = ⟨0, hn⟩ then w.1 i j
            else if i = j ∧ r = s then 1 else 0
          rw [ite_eq_left hrs]
        · refine (continuous_const (y := if i = j ∧ r = s then (1 : C) else 0)).congr fun w => ?_
          change (if i = j ∧ r = s then (1 : C) else 0) =
            if r = ⟨0, hn⟩ ∧ s = ⟨0, hn⟩ then w.1 i j
            else if i = j ∧ r = s then 1 else 0
          rw [ite_eq_right hrs]) _

lemma cornerUnitaryMap_diagSum {C : Type*} [CStarAlgebra C]
    (n : ℕ) (hn : 0 < n) {m₁ m₂ : ℕ} (u : unitary (Mat m₁ C)) (v : unitary (Mat m₂ C)) :
    (cornerUnitaryMap (A := C) n hn (m₁ + m₂) (unitaryDiagSum u v)).1 =
      (unitaryDiagSum (cornerUnitaryMap (A := C) n hn m₁ u)
        (cornerUnitaryMap (A := C) n hn m₂ v)).1 := by
  apply Matrix.ext; intro i j; apply Matrix.ext; intro r s
  change (if r = ⟨0, hn⟩ ∧ s = ⟨0, hn⟩ then diagSum u.1 v.1 i j
    else if i = j ∧ r = s then 1 else 0) =
    diagSum (cornerUnitaryMap n hn m₁ u).1 (cornerUnitaryMap n hn m₂ v).1 i j r s
  by_cases hi : i.val < m₁
  · have hi' : i = Fin.castAdd m₂ ⟨i.val, hi⟩ := Fin.ext rfl
    by_cases hj : j.val < m₁
    · have hj' : j = Fin.castAdd m₂ ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hi', hj', diagSum_apply_castAdd, diagSum_apply_castAdd]
      simp only [cornerUnitaryMap, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
        Fin.ext_iff, Fin.val_castAdd]
    · have hj' : j = Fin.natAdd m₁ ⟨j.val - m₁, by omega⟩ :=
        Fin.ext (by change j.val = m₁ + (j.val - m₁); omega)
      rw [hi', hj', diagSum_apply_castAdd_natAdd, diagSum_apply_castAdd_natAdd]
      have hne : Fin.castAdd m₂ ⟨i.val, hi⟩ ≠ Fin.natAdd m₁ ⟨j.val - m₁, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
      simp only [hne, false_and, ite_false, Matrix.zero_apply, ite_self]
  · have hi' : i = Fin.natAdd m₁ ⟨i.val - m₁, by omega⟩ :=
      Fin.ext (by change i.val = m₁ + (i.val - m₁); omega)
    by_cases hj : j.val < m₁
    · have hj' : j = Fin.castAdd m₂ ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hi', hj', diagSum_apply_natAdd_castAdd, diagSum_apply_natAdd_castAdd]
      have hne : Fin.natAdd m₁ ⟨i.val - m₁, by omega⟩ ≠ Fin.castAdd m₂ ⟨j.val, hj⟩ := by
        intro h; have hv := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
      simp only [hne, false_and, ite_false, Matrix.zero_apply, ite_self]
    · have hj' : j = Fin.natAdd m₁ ⟨j.val - m₁, by omega⟩ :=
        Fin.ext (by change j.val = m₁ + (j.val - m₁); omega)
      rw [hi', hj', diagSum_apply_natAdd, diagSum_apply_natAdd]
      have heq : i.val - m₁ = j.val - m₁ ↔ m₁ + (i.val - m₁) = m₁ + (j.val - m₁) := by omega
      simp only [cornerUnitaryMap, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
        Fin.ext_iff, Fin.val_natAdd, heq]

lemma k1StabInvF_wellDef {C : Type*} [CStarAlgebra C] (n : ℕ) (hn : 0 < n)
    (u v : UInf C) (h : UOneEq u v) :
    K1Unital.classOf (cornerUnitaryMap (A := C) n hn u.1 u.2) =
      K1Unital.classOf (cornerUnitaryMap (A := C) n hn v.1 v.2) := by
  obtain ⟨k, hu, hv, hj⟩ := h
  refine Quotient.sound ⟨k, hu, hv, ?_⟩
  have h1 := cornerUnitaryMap_embedTo (C := C) n hn hu u.2
  have h2 := cornerUnitaryMap_embedTo (C := C) n hn hv v.2
  obtain ⟨γ⟩ := hj
  exact ⟨{
    toFun := fun t => cornerUnitaryMap (A := C) n hn k (γ t)
    continuous_toFun := (continuous_cornerUnitaryMap n hn k).comp γ.continuous
    source' := (congrArg (cornerUnitaryMap (A := C) n hn k) γ.source).trans h1.symm
    target' := (congrArg (cornerUnitaryMap (A := C) n hn k) γ.target).trans h2.symm }⟩

noncomputable def k1StabInvF {C : Type*} [CStarAlgebra C] (n : ℕ) (hn : 0 < n) :
    K1Unital C →+ K1Unital (Mat n C) :=
  { toFun := Quotient.lift (s := uOneSetoid C)
      (fun u => K1Unital.classOf (cornerUnitaryMap (A := C) n hn u.1 u.2))
      (k1StabInvF_wellDef n hn)
    map_zero' := by
      have h : cornerUnitaryMap (A := C) n hn 0 1 = 1 := map_one _
      exact (congrArg K1Unital.classOf h).trans (K1Unital.classOf_one 0)
    map_add' := Quotient.ind fun u => Quotient.ind fun v => by
      exact congrArg K1Unital.classOf (Subtype.ext (cornerUnitaryMap_diagSum n hn u.2 v.2)) }
lemma k1Stab_invF_toF_perm_joined {C : Type*} [CStarAlgebra C] (n : ℕ) (hn : 0 < n)
    (m : ℕ) (u : unitary (Mat m (Mat n C))) :
    Joined (k1StabToU (C := C) n (m * n) (cornerUnitaryMap n hn (m * n) (k1StabToU n m u)))
      (k1StabToU n (m * n) (unitaryEmbedTo (Nat.le_mul_of_pos_right m hn) u)) := by
  let toU := k1StabToU (C := C) n
  have hm_le : m ≤ m * n := Nat.le_mul_of_pos_right m hn
  -- Map both sides to U_{(m*n)*n}(C) via `toU (m * n)` and apply `joined_perm_conj`.
  let lhs := toU (m * n) (cornerUnitaryMap n hn (m * n) (toU m u))
  let rhs := toU (m * n) (unitaryEmbedTo hm_le u)
  let S₁ : Finset (Fin ((m * n) * n)) :=
    Finset.univ.filter fun k => (finProdFinEquiv.symm k).2 = ⟨0, hn⟩
  let S₂ : Finset (Fin ((m * n) * n)) :=
    Finset.univ.filter fun k => (finProdFinEquiv.symm k).1.val < m
  let f₁₂ : {k // k ∈ S₁} ≃ {k // k ∈ S₂} :=
    { toFun := fun ⟨k, hk⟩ =>
        let p := finProdFinEquiv.symm (finProdFinEquiv.symm k).1
        ⟨finProdFinEquiv (⟨p.1.val, by omega⟩, p.2), by
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact p.1.isLt⟩
      invFun := fun ⟨k, hk⟩ =>
        let q := finProdFinEquiv.symm k
        have hq : q.1.val < m := (Finset.mem_filter.mp hk).2
        ⟨finProdFinEquiv (finProdFinEquiv (⟨q.1.val, hq⟩, q.2), ⟨0, hn⟩), by
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]⟩
      left_inv := fun ⟨k, hk⟩ => by
        apply Subtype.ext
        have hk2 : (finProdFinEquiv.symm k).2 = ⟨0, hn⟩ := (Finset.mem_filter.mp hk).2
        simp only [Equiv.symm_apply_apply, Fin.eta, Prod.mk.eta, Equiv.apply_symm_apply]
        conv_rhs => rw [← finProdFinEquiv.apply_symm_apply k,
          ← Prod.mk.eta (p := finProdFinEquiv.symm k), hk2]
      right_inv := fun ⟨k, hk⟩ => by
        apply Subtype.ext
        simp only [Equiv.symm_apply_apply, Fin.eta, Prod.mk.eta, Equiv.apply_symm_apply] }
  have hcard_c : (S₁ᶜ : Finset (Fin ((m * n) * n))).card =
      (S₂ᶜ : Finset (Fin ((m * n) * n))).card := by
    have h12 : S₁.card = S₂.card := by
      rw [← Fintype.card_coe S₁, ← Fintype.card_coe S₂]
      exact Fintype.card_congr f₁₂
    rw [Finset.card_compl, Finset.card_compl, h12]
  let fc : {k // k ∈ S₁ᶜ} ≃ {k // k ∈ S₂ᶜ} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_c])
  let fc_not : {k // k ∉ S₁} ≃ {k // k ∉ S₂} :=
    (Equiv.subtypeEquivRight fun k => (Finset.mem_compl (s := S₁)).symm).trans
      (fc.trans (Equiv.subtypeEquivRight fun k => Finset.mem_compl (s := S₂)))
  let e : Fin ((m * n) * n) ≃ Fin ((m * n) * n) :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans ((Equiv.sumCongr f₁₂ fc_not).trans (Equiv.sumCompl (· ∈ S₂)))
  have he_eq : ∀ i j, rhs.1 (e i) (e j) = lhs.1 i j := by
    intro i j
    by_cases hi : i ∈ S₁ <;> by_cases hj : j ∈ S₁
    · have hi2 : (finProdFinEquiv.symm i).2 = ⟨0, hn⟩ := (Finset.mem_filter.mp hi).2
      have hj2 : (finProdFinEquiv.symm j).2 = ⟨0, hn⟩ := (Finset.mem_filter.mp hj).2
      have hei : e i = (f₁₂ ⟨i, hi⟩).1 := by simp [e, hi]
      have hej : e j = (f₁₂ ⟨j, hj⟩).1 := by simp [e, hj]
      rw [hei, hej]
      change (unitaryEmbedTo hm_le u).1
          (finProdFinEquiv.symm (f₁₂ ⟨i, hi⟩).1).1
          (finProdFinEquiv.symm (f₁₂ ⟨j, hj⟩).1).1
          (finProdFinEquiv.symm (f₁₂ ⟨i, hi⟩).1).2
          (finProdFinEquiv.symm (f₁₂ ⟨j, hj⟩).1).2 =
        (cornerUnitaryMap n hn (m * n) (toU m u)).1
          (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
          (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      rw [coe_unitaryEmbedTo_apply]
      have hi_lt : (finProdFinEquiv.symm (f₁₂ ⟨i, hi⟩).1).1.val < m := by
        simp only [f₁₂, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
        exact (finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1.isLt
      have hj_lt : (finProdFinEquiv.symm (f₁₂ ⟨j, hj⟩).1).1.val < m := by
        simp only [f₁₂, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
        exact (finProdFinEquiv.symm (finProdFinEquiv.symm j).1).1.isLt
      simp only [f₁₂, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
        (finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1.isLt,
        (finProdFinEquiv.symm (finProdFinEquiv.symm j).1).1.isLt,
        dite_true, cornerUnitaryMap, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
        hi2, hj2, and_self, ite_true, toU, k1StabToU, matMulEquiv_apply, Fin.eta]
    · have hi2 : (finProdFinEquiv.symm i).2 = ⟨0, hn⟩ := (Finset.mem_filter.mp hi).2
      have hj2 : (finProdFinEquiv.symm j).2 ≠ ⟨0, hn⟩ := by simpa [S₁] using hj
      have hei_m : (finProdFinEquiv.symm (e i)).1.val < m := by
        have := (f₁₂ ⟨i, hi⟩).2
        have hei : e i = (f₁₂ ⟨i, hi⟩).1 := by simp [e, hi]
        rw [hei]; exact (Finset.mem_filter.mp this).2
      have hej_m : ¬ (finProdFinEquiv.symm (e j)).1.val < m := by
        have hej : e j = (fc_not ⟨j, hj⟩).1 := by simp [e, hj]
        rw [hej]; simpa [S₂] using (fc_not ⟨j, hj⟩).2
      change (unitaryEmbedTo hm_le u).1
          (finProdFinEquiv.symm (e i)).1 (finProdFinEquiv.symm (e j)).1
          (finProdFinEquiv.symm (e i)).2 (finProdFinEquiv.symm (e j)).2 =
        (cornerUnitaryMap n hn (m * n) (toU m u)).1
          (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
          (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      rw [coe_unitaryEmbedTo_apply]
      have h1 : (e i).val / n < m := by simpa [finProdFinEquiv_symm_apply] using hei_m
      have h2 : ¬ (e j).val / n < m := by simpa [finProdFinEquiv_symm_apply] using hej_m
      have hjm : j.modNat ≠ ⟨0, hn⟩ := by simpa [finProdFinEquiv_symm_apply] using hj2
      have hne_m : i.modNat ≠ j.modNat := by
        rw [show i.modNat = ⟨0, hn⟩ by simpa [finProdFinEquiv_symm_apply] using hi2]
        exact Ne.symm hjm
      simp [h1, h2, hjm, hne_m, cornerUnitaryMap]
    · have hi2 : (finProdFinEquiv.symm i).2 ≠ ⟨0, hn⟩ := by simpa [S₁] using hi
      have hj2 : (finProdFinEquiv.symm j).2 = ⟨0, hn⟩ := (Finset.mem_filter.mp hj).2
      have hei_m : ¬ (finProdFinEquiv.symm (e i)).1.val < m := by
        have hei : e i = (fc_not ⟨i, hi⟩).1 := by simp [e, hi]
        rw [hei]; simpa [S₂] using (fc_not ⟨i, hi⟩).2
      have hej_m : (finProdFinEquiv.symm (e j)).1.val < m := by
        have := (f₁₂ ⟨j, hj⟩).2
        have hej : e j = (f₁₂ ⟨j, hj⟩).1 := by simp [e, hj]
        rw [hej]; exact (Finset.mem_filter.mp this).2
      change (unitaryEmbedTo hm_le u).1
          (finProdFinEquiv.symm (e i)).1 (finProdFinEquiv.symm (e j)).1
          (finProdFinEquiv.symm (e i)).2 (finProdFinEquiv.symm (e j)).2 =
        (cornerUnitaryMap n hn (m * n) (toU m u)).1
          (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
          (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      have hne_ei_ej : (finProdFinEquiv.symm (e i)).1 ≠ (finProdFinEquiv.symm (e j)).1 :=
        fun h => hei_m (h ▸ hej_m)
      have hne_2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := by
        rw [hj2]; exact hi2
      rw [coe_unitaryEmbedTo_apply]
      have h1 : ¬ (e i).val / n < m := by simpa [finProdFinEquiv_symm_apply] using hei_m
      have hne_d : (e i).divNat ≠ (e j).divNat := by simpa [finProdFinEquiv_symm_apply] using hne_ei_ej
      have him : i.modNat ≠ ⟨0, hn⟩ := by simpa [finProdFinEquiv_symm_apply] using hi2
      have hne_m : i.modNat ≠ j.modNat := by simpa [finProdFinEquiv_symm_apply] using hne_2
      simp [h1, hne_d, him, hne_m, cornerUnitaryMap]
    · have hi2 : (finProdFinEquiv.symm i).2 ≠ ⟨0, hn⟩ := by simpa [S₁] using hi
      have hj2 : (finProdFinEquiv.symm j).2 ≠ ⟨0, hn⟩ := by simpa [S₁] using hj
      have hei_m : ¬ (finProdFinEquiv.symm (e i)).1.val < m := by
        have hei : e i = (fc_not ⟨i, hi⟩).1 := by simp [e, hi]
        rw [hei]; simpa [S₂] using (fc_not ⟨i, hi⟩).2
      have hej_m : ¬ (finProdFinEquiv.symm (e j)).1.val < m := by
        have hej : e j = (fc_not ⟨j, hj⟩).1 := by simp [e, hj]
        rw [hej]; simpa [S₂] using (fc_not ⟨j, hj⟩).2
      change (unitaryEmbedTo hm_le u).1
          (finProdFinEquiv.symm (e i)).1 (finProdFinEquiv.symm (e j)).1
          (finProdFinEquiv.symm (e i)).2 (finProdFinEquiv.symm (e j)).2 =
        (cornerUnitaryMap n hn (m * n) (toU m u)).1
          (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
          (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      rw [coe_unitaryEmbedTo_apply]
      simp only [cornerUnitaryMap, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
        hi2, false_and, ite_false, hei_m, dite_false]
      have hiff : ((finProdFinEquiv.symm (e i)).1 = (finProdFinEquiv.symm (e j)).1 ∧
            (finProdFinEquiv.symm (e i)).2 = (finProdFinEquiv.symm (e j)).2) ↔
          ((finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
            (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2) := by
        rw [← Prod.ext_iff, ← Prod.ext_iff,
          finProdFinEquiv.symm.injective.eq_iff,
          finProdFinEquiv.symm.injective.eq_iff,
          e.injective.eq_iff]
      by_cases h1 : (finProdFinEquiv.symm (e i)).1 = (finProdFinEquiv.symm (e j)).1 <;>
      by_cases h2 : (finProdFinEquiv.symm (e i)).2 = (finProdFinEquiv.symm (e j)).2 <;>
      by_cases h3 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 <;>
      by_cases h4 : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 <;>
      simp_all [Matrix.one_apply]
  have := joined_perm_conj e.symm rhs
  convert this using 1
  apply Subtype.ext; ext i j
  exact (he_eq i j).symm

lemma joined_of_joined_k1StabToU {C : Type*} [CStarAlgebra C] (n k : ℕ)
    {a b : unitary (Mat k (Mat n C))}
    (hj : Joined (k1StabToU (C := C) n k a) (k1StabToU n k b)) :
    Joined a b := by
  let eMat := matMulEquiv k n (A := C)
  obtain ⟨γ⟩ := hj
  have hmem : ∀ t, eMat.symm (γ t).1 ∈ unitary (Mat k (Mat n C)) := fun t => by
    rw [Unitary.mem_iff]
    exact ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (γ t).2).1, map_one],
      by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (γ t).2).2, map_one]⟩
  exact ⟨{
    toFun := fun t => ⟨eMat.symm (γ t).1, hmem t⟩
    continuous_toFun := Continuous.subtype_mk
      ((continuous_matMulEquiv_symm k n).comp γ.continuous.subtype_val) hmem
    source' := Subtype.ext ((congrArg (fun w : unitary (Mat (k * n) C) => eMat.symm w.1) γ.source).trans
      (eMat.symm_apply_apply a.1))
    target' := Subtype.ext ((congrArg (fun w : unitary (Mat (k * n) C) => eMat.symm w.1) γ.target).trans
      (eMat.symm_apply_apply b.1)) }⟩

lemma k1StabToF_classOf {C : Type*} [CStarAlgebra C] (n : ℕ) (hn : 0 < n) {m : ℕ}
    (u : unitary (Mat m (Mat n C))) :
    k1StabToF n hn (K1Unital.classOf u) = K1Unital.classOf (k1StabToU n m u) := rfl

lemma k1StabInvF_classOf {C : Type*} [CStarAlgebra C] (n : ℕ) (hn : 0 < n) {m : ℕ}
    (u : unitary (Mat m C)) :
    k1StabInvF n hn (K1Unital.classOf u) =
      K1Unital.classOf (cornerUnitaryMap (A := C) n hn m u) := by
  have h : Quotient.lift (s := uOneSetoid C)
      (fun v : UInf C => K1Unital.classOf (cornerUnitaryMap (A := C) n hn v.1 v.2))
      (k1StabInvF_wellDef n hn) (Quotient.mk (uOneSetoid C) ⟨m, u⟩) =
      K1Unital.classOf (cornerUnitaryMap (A := C) n hn m u) :=
    Quotient.lift_mk (s := uOneSetoid C) _ _ ⟨m, u⟩
  exact h

lemma k1Stab_invF_toF_apply {C : Type*} [CStarAlgebra C] (n : ℕ) (hn : 0 < n) {m : ℕ}
    (u : unitary (Mat m (Mat n C))) :
    k1StabInvF n hn (k1StabToF n hn (K1Unital.classOf u)) = K1Unital.classOf u := by
  rw [k1StabToF_classOf, k1StabInvF_classOf]
  have hm_le : m ≤ m * n := Nat.le_mul_of_pos_right m hn
  have hjM : Joined (cornerUnitaryMap (A := C) n hn (m * n) (k1StabToU (C := C) n m u))
      (unitaryEmbedTo hm_le u) :=
    joined_of_joined_k1StabToU n (m * n) (k1Stab_invF_toF_perm_joined n hn m u)
  have hq : K1Unital.classOf (cornerUnitaryMap (A := C) n hn (m * n) (k1StabToU (C := C) n m u)) =
      K1Unital.classOf (unitaryEmbedTo hm_le u) :=
    Quotient.sound (UOneEq.of_joined hjM)
  exact hq.trans (K1Unital.classOf_embedTo hm_le u)

lemma k1Stab_invF_toF {C : Type*} [CStarAlgebra C] (n : ℕ) (hn : 0 < n) :
    (k1StabInvF (C := C) n hn).comp (k1StabToF n hn) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  refine Quotient.inductionOn x fun ⟨m, u⟩ => ?_
  exact k1Stab_invF_toF_apply n hn u

lemma k1Stab_toF_invF {C : Type*} [CStarAlgebra C] (n : ℕ) (hn : 0 < n) :
    (k1StabToF (C := C) n hn).comp (k1StabInvF n hn) = AddMonoidHom.id _ := by
  let toU := k1StabToU (C := C) n
  ext x
  refine Quotient.inductionOn x fun ⟨m, u⟩ => ?_
  change K1Unital.classOf (toU m (cornerUnitaryMap n hn m u)) = K1Unital.classOf u
  have hm_le : m ≤ m * n := Nat.le_mul_of_pos_right m hn
  let S₁ : Finset (Fin (m * n)) :=
    Finset.univ.filter fun k => (finProdFinEquiv.symm k).2 = ⟨0, hn⟩
  let S₂ : Finset (Fin (m * n)) := Finset.univ.filter fun k => k.val < m
  let f₁₂ : {k // k ∈ S₁} ≃ {k // k ∈ S₂} :=
    { toFun := fun ⟨k, _⟩ => ⟨⟨(finProdFinEquiv.symm k).1.val, by omega⟩, by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (finProdFinEquiv.symm k).1.isLt⟩
      invFun := fun ⟨k, hk⟩ => ⟨finProdFinEquiv (⟨k.val, (Finset.mem_filter.mp hk).2⟩, ⟨0, hn⟩), by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]⟩
      left_inv := fun ⟨k, hk⟩ => by
        apply Subtype.ext
        have hk2 : (finProdFinEquiv.symm k).2 = ⟨0, hn⟩ := (Finset.mem_filter.mp hk).2
        change finProdFinEquiv (⟨(finProdFinEquiv.symm k).1.val, (finProdFinEquiv.symm k).1.isLt⟩, ⟨0, hn⟩) = k
        rw [Fin.eta, ← hk2, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun ⟨k, hk⟩ => by
        apply Subtype.ext; ext; simp [Equiv.symm_apply_apply] }
  have hcard_c : (S₁ᶜ : Finset (Fin (m * n))).card = (S₂ᶜ : Finset (Fin (m * n))).card := by
    have h12 : S₁.card = S₂.card := by
      rw [← Fintype.card_coe S₁, ← Fintype.card_coe S₂]
      exact Fintype.card_congr f₁₂
    rw [Finset.card_compl, Finset.card_compl, h12]
  let fc : {k // k ∈ S₁ᶜ} ≃ {k // k ∈ S₂ᶜ} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_c])
  let fc_not : {k // k ∉ S₁} ≃ {k // k ∉ S₂} :=
    (Equiv.subtypeEquivRight fun k => (Finset.mem_compl (s := S₁)).symm).trans
      (fc.trans (Equiv.subtypeEquivRight fun k => Finset.mem_compl (s := S₂)))
  let e : Fin (m * n) ≃ Fin (m * n) :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans ((Equiv.sumCongr f₁₂ fc_not).trans (Equiv.sumCompl (· ∈ S₂)))
  have hj := joined_perm_conj e.symm (unitaryEmbedTo hm_le u)
  have heq : (⟨Matrix.of fun i j => (unitaryEmbedTo hm_le u).1 (e i) (e j), by
    rw [Unitary.mem_iff]; constructor
    · ext i j; rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose]
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [e.sum_comp (fun x => star ((unitaryEmbedTo hm_le u).1 x (e i)) * (unitaryEmbedTo hm_le u).1 x (e j))]
      have h := congrFun (congrFun (Unitary.mem_iff.mp (unitaryEmbedTo hm_le u).2).1 (e i)) (e j)
      rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose] at h
      simp only [Matrix.conjTranspose_apply] at h
      simpa only [Matrix.one_apply, e.injective.eq_iff] using h
    · ext i j; rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose]
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [e.sum_comp (fun x => (unitaryEmbedTo hm_le u).1 (e i) x * star ((unitaryEmbedTo hm_le u).1 (e j) x))]
      have h := congrFun (congrFun (Unitary.mem_iff.mp (unitaryEmbedTo hm_le u).2).2 (e i)) (e j)
      rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose] at h
      simp only [Matrix.conjTranspose_apply] at h
      simpa only [Matrix.one_apply, e.injective.eq_iff] using h⟩ : unitary (Mat (m * n) C)) =
      toU m (cornerUnitaryMap n hn m u) := by
    apply Subtype.ext; ext i j
    change (unitaryEmbedTo hm_le u).1 (e i) (e j) =
      if (finProdFinEquiv.symm i).2 = ⟨0, hn⟩ ∧ (finProdFinEquiv.symm j).2 = ⟨0, hn⟩
      then u.1 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
      else if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
        (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 then 1 else 0
    rw [coe_unitaryEmbedTo_apply]
    by_cases hi : i ∈ S₁ <;> by_cases hj : j ∈ S₁
    · have hi2 : (finProdFinEquiv.symm i).2 = ⟨0, hn⟩ := (Finset.mem_filter.mp hi).2
      have hj2 : (finProdFinEquiv.symm j).2 = ⟨0, hn⟩ := (Finset.mem_filter.mp hj).2
      have hei : (e i).val = (finProdFinEquiv.symm i).1.val := by simp [e, hi, f₁₂]
      have hej : (e j).val = (finProdFinEquiv.symm j).1.val := by simp [e, hj, f₁₂]
      have him : i.modNat = ⟨0, hn⟩ := by simpa [finProdFinEquiv_symm_apply] using hi2
      have hjm : j.modNat = ⟨0, hn⟩ := by simpa [finProdFinEquiv_symm_apply] using hj2
      have hi_div : i.val / n < m := (Nat.div_lt_iff_lt_mul hn).mpr i.isLt
      have hj_div : j.val / n < m := (Nat.div_lt_iff_lt_mul hn).mpr j.isLt
      simp only [finProdFinEquiv_symm_apply] at hei hej
      simp [hei, hej, him, hjm, hi_div, hj_div]; rfl
    · have hi2 : (finProdFinEquiv.symm i).2 = ⟨0, hn⟩ := (Finset.mem_filter.mp hi).2
      have hj2 : (finProdFinEquiv.symm j).2 ≠ ⟨0, hn⟩ := by simpa [S₁] using hj
      have hei : (e i).val < m := by
        have hei_eq : e i = (f₁₂ ⟨i, hi⟩).1 := by simp [e, hi]
        rw [hei_eq]; exact (Finset.mem_filter.mp (f₁₂ ⟨i, hi⟩).2).2
      have hej : ¬ (e j).val < m := by
        have hej_eq : e j = (fc_not ⟨j, hj⟩).1 := by simp [e, hj]
        rw [hej_eq]; simpa [S₂] using (fc_not ⟨j, hj⟩).2
      have him : i.modNat = ⟨0, hn⟩ := by simpa [finProdFinEquiv_symm_apply] using hi2
      have hjm : j.modNat ≠ ⟨0, hn⟩ := by simpa [finProdFinEquiv_symm_apply] using hj2
      have hne_m : i.modNat ≠ j.modNat := by rw [him]; exact Ne.symm hjm
      simp [hei, hej, hjm, hne_m]
    · have hi2 : (finProdFinEquiv.symm i).2 ≠ ⟨0, hn⟩ := by simpa [S₁] using hi
      have hj2 : (finProdFinEquiv.symm j).2 = ⟨0, hn⟩ := (Finset.mem_filter.mp hj).2
      have hei : ¬ (e i).val < m := by
        have hei_eq : e i = (fc_not ⟨i, hi⟩).1 := by simp [e, hi]
        rw [hei_eq]; simpa [S₂] using (fc_not ⟨i, hi⟩).2
      have hej : (e j).val < m := by
        have hej_eq : e j = (f₁₂ ⟨j, hj⟩).1 := by simp [e, hj]
        rw [hej_eq]; exact (Finset.mem_filter.mp (f₁₂ ⟨j, hj⟩).2).2
      have hne : e i ≠ e j := fun h => hei (h ▸ hej)
      have him : i.modNat ≠ ⟨0, hn⟩ := by simpa [finProdFinEquiv_symm_apply] using hi2
      have hjm : j.modNat = ⟨0, hn⟩ := by simpa [finProdFinEquiv_symm_apply] using hj2
      simp [hei, hne, him, hjm]
    · have hi2 : (finProdFinEquiv.symm i).2 ≠ ⟨0, hn⟩ := by simpa [S₁] using hi
      have hei : ¬ (e i).val < m := by
        have hei_eq : e i = (fc_not ⟨i, hi⟩).1 := by simp [e, hi]
        rw [hei_eq]; simpa [S₂] using (fc_not ⟨i, hi⟩).2
      have him : i.modNat ≠ ⟨0, hn⟩ := by simpa [finProdFinEquiv_symm_apply] using hi2
      have hij_eq : e i = e j ↔ i.divNat = j.divNat ∧ i.modNat = j.modNat := by
        have h : e i = e j ↔ (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
            (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 := by
          rw [e.injective.eq_iff, ← Prod.ext_iff, finProdFinEquiv.symm.injective.eq_iff]
        simpa [finProdFinEquiv_symm_apply] using h
      simp [hei, him, hij_eq]
  have hj' : Joined (toU m (cornerUnitaryMap n hn m u)) (unitaryEmbedTo hm_le u) := by
    simpa only [Equiv.symm_symm, heq] using hj
  exact (Quotient.sound (UOneEq.of_joined hj')).trans (K1Unital.classOf_embedTo hm_le u)

/-- **Matrix stability of `K₁` for unital C*-algebras** (Rørdam Section 8.2):
`K1Unital (Mat n A) ≃+ K1Unital A` for every `n > 0`. -/
noncomputable def K1Unital.stabilityEquiv {C : Type*} [CStarAlgebra C] (n : ℕ) (hn : 0 < n) :
    K1Unital (Mat n C) ≃+ K1Unital C :=
  AddMonoidHom.toAddEquiv (k1StabToF n hn) (k1StabInvF n hn)
    (k1Stab_invF_toF n hn) (k1Stab_toF_invF n hn)

/-- Canonical inclusion `Unitization ℂ (M_n(A)) →⋆ₐ[ℂ] M_n(Unitization ℂ A)` sending
`inl c + inr M ↦ c • 1 + inr M`. -/
def unitizationMatIncl {C : Type*} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (n : ℕ) :
    Unitization ℂ (CStarMatrix (Fin n) (Fin n) C) →⋆ₐ[ℂ] Mat n (Unitization ℂ C) where
  toFun x := Matrix.of fun i j =>
    (if i = j then Unitization.inl x.fst else 0) + (x.snd i j : Unitization ℂ C)
  map_one' := by
    ext i j
    · by_cases h : i = j <;> simp [Matrix.of_apply, Matrix.one_apply, Unitization.inl_one, h]
    · by_cases h : i = j <;> simp [Matrix.of_apply, Matrix.one_apply, Unitization.inl_one, h, Unitization.snd_one]
  map_mul' x y := by
    apply Matrix.ext; intro i j
    simp only [Matrix.of_apply, Unitization.fst_mul, Unitization.snd_mul, Matrix.mul_apply]
    simp only [Finset.sum_add_distrib, add_mul, mul_add]
    have h1 : (∑ k : Fin n, (if i = k then Unitization.inl x.fst else 0) *
        (if k = j then Unitization.inl y.fst else 0) : Unitization ℂ C) =
        if i = j then Unitization.inl (x.fst * y.fst) else 0 := by
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij, Unitization.inl_mul]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ k : Fin n, (if i = k then Unitization.inl x.fst else 0) *
        (y.snd k j : Unitization ℂ C) : Unitization ℂ C) =
        (x.fst • y.snd i j : Unitization ℂ C) := by
      rw [Finset.sum_eq_single i]
      · simp [Unitization.inl_mul_inr]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h3 : (∑ k : Fin n, (x.snd i k : Unitization ℂ C) *
        (if k = j then Unitization.inl y.fst else 0) : Unitization ℂ C) =
        (y.fst • x.snd i j : Unitization ℂ C) := by
      rw [Finset.sum_eq_single j]
      · simp [Unitization.inr_mul_inl]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h4 : (∑ k : Fin n, (x.snd i k : Unitization ℂ C) * (y.snd k j : Unitization ℂ C) :
        Unitization ℂ C) = ((∑ k : Fin n, x.snd i k * y.snd k j : C) : Unitization ℂ C) := by
      change ∑ k : Fin n, (Unitization.inrNonUnitalStarAlgHom ℂ C (x.snd i k)) *
        (Unitization.inrNonUnitalStarAlgHom ℂ C (y.snd k j)) =
        Unitization.inrNonUnitalStarAlgHom ℂ C (∑ k : Fin n, x.snd i k * y.snd k j)
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => (map_mul (Unitization.inrNonUnitalStarAlgHom ℂ C) _ _).symm
    rw [h1, h2, h3, h4]
    change (if i = j then Unitization.inl (x.fst * y.fst) else 0) +
      Unitization.inr (x.fst • y.snd i j + y.fst • x.snd i j + ∑ k : Fin n, x.snd i k * y.snd k j) = _
    simp only [Unitization.inr_add, Unitization.inr_smul]
    abel
  map_zero' := by
    ext i j <;> simp [Matrix.of_apply, Unitization.inl_zero, Unitization.inr_zero]
  map_add' x y := by
    ext i j
    · by_cases h : i = j <;> simp [Matrix.of_apply, h, Unitization.inl_add, Unitization.inr_add]
    · by_cases h : i = j <;> simp [Matrix.of_apply, h, Unitization.inl_add, Unitization.inr_add]
  commutes' c := by
    ext i j
    · by_cases h : i = j <;> simp [Matrix.of_apply, h, Unitization.algebraMap_eq_inl,
        Matrix.algebraMap_eq_diagonal]
    · by_cases h : i = j <;> simp [Matrix.of_apply, h, Unitization.algebraMap_eq_inl,
        Matrix.algebraMap_eq_diagonal, Unitization.snd_inl]
  map_star' x := by
    apply Matrix.ext; intro i j
    apply Unitization.ext
    · by_cases h : i = j
      · subst h; simp [Matrix.of_apply, Unitization.fst_star]
      · simp [Matrix.of_apply, h, Ne.symm h, Unitization.fst_star]
    · by_cases h : i = j
      · subst h; simp [Matrix.of_apply, Unitization.snd_star]; rfl
      · simp [Matrix.of_apply, h, Ne.symm h, Unitization.snd_star]; rfl

private lemma unitizationMatIncl_apply {C : Type*} [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] (n : ℕ) (x : Unitization ℂ (CStarMatrix (Fin n) (Fin n) C)) (i j : Fin n) :
    unitizationMatIncl n x i j =
      (if i = j then Unitization.inl x.fst else 0) + (x.snd i j : Unitization ℂ C) := rfl

private lemma unitizationMatIncl_injective {C : Type*} [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {n : ℕ} (hn : 0 < n) :
    Function.Injective (unitizationMatIncl (C := C) n) := by
  intro a b hab
  apply Unitization.ext
  · have h := congrArg (fun z : Unitization ℂ C => z.fst)
      (congrFun (congrFun hab ⟨0, hn⟩) ⟨0, hn⟩)
    rw [unitizationMatIncl_apply, unitizationMatIncl_apply] at h
    simpa [Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr] using h
  · ext r s
    have h := congrArg (fun z : Unitization ℂ C => z.snd)
      (congrFun (congrFun hab r) s)
    rw [unitizationMatIncl_apply, unitizationMatIncl_apply] at h
    by_cases hrs : r = s <;>
      simpa [hrs, Unitization.snd_add, Unitization.snd_inl, Unitization.snd_zero,
        Unitization.snd_inr] using h

lemma continuous_unitizationMatIncl {C : Type*} [NonUnitalCStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (n : ℕ) :
    Continuous (unitizationMatIncl (C := C) n) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h1 : Continuous fun x : Unitization ℂ (CStarMatrix (Fin n) (Fin n) C) =>
      if i = j then (Unitization.inl x.fst : Unitization ℂ C) else 0 := by
    by_cases h : i = j
    · simp only [h, ite_true]
      exact (starAlgHom_continuous (unitizationInlHom C)).comp Unitization.continuous_fst
    · simp only [h, ite_false]
      exact continuous_const
  have hentry : Continuous fun M : CStarMatrix (Fin n) (Fin n) C => M i j := by
    let f : CStarMatrix (Fin n) (Fin n) C →+ C :=
      { toFun := fun M => M i j
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact AddMonoidHomClass.continuous_of_bound f 1 fun M => by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact CStarMatrix.norm_entry_le_norm (M := M) (i := i) (j := j)
  have hinr : Continuous fun c : C => (c : Unitization ℂ C) :=
    (AddMonoidHomClass.isometry_of_norm (Unitization.inrNonUnitalStarAlgHom ℂ C)
      Unitization.norm_inr).continuous
  exact h1.add (hinr.comp (hentry.comp Unitization.continuous_snd))

lemma unitizationMatIncl_k1_surj {C : Type*} [NonUnitalCStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (n : ℕ) (hn : 0 < n) :
    Function.Surjective (K1Unital.map (unitizationMatIncl (C := C) n) (continuous_unitizationMatIncl n)) := by
  let ι := unitizationMatIncl (C := C) n
  let π : Mat n (Unitization ℂ C) →⋆ₐ[ℂ] Mat n ℂ := mapMat n (unitizationProjHom C)
  let σ : Mat n ℂ →⋆ₐ[ℂ] Mat n (Unitization ℂ C) := mapMat n (unitizationInlHom C)
  have hι_cont : Continuous ι := continuous_unitizationMatIncl n
  let hι_map := K1Unital.map ι hι_cont
  ·
    intro y
    refine Quotient.inductionOn y fun ⟨m, u⟩ => ?_
    let vℂ : unitary (Mat (m * n) ℂ) :=
      ⟨matMulEquiv m n (mapMat m π u.1), by
        rw [Unitary.mem_iff]
        exact ⟨by rw [← map_star, ← map_mul, ← map_star, ← map_mul, (Unitary.mem_iff.mp u.2).1,
            map_one, map_one],
          by rw [← map_star, ← map_mul, ← map_star, ← map_mul, (Unitary.mem_iff.mp u.2).2,
            map_one, map_one]⟩⟩
    obtain ⟨γ⟩ := unitary_complex_joined_one vℂ
    let eM := matMulEquiv m n (A := ℂ)
    let wPath : unitInterval → unitary (Mat m (Mat n (Unitization ℂ C))) := fun t =>
      unitaryMapMat σ ⟨eM.symm (γ t).1, by
        rw [Unitary.mem_iff]
        exact ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (γ t).2).1, map_one],
          by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (γ t).2).2, map_one]⟩⟩
    let w := wPath 0
    let u' : unitary (Mat m (Mat n (Unitization ℂ C))) := star w * u
    have hu'_eq : K1Unital.classOf u' = K1Unital.classOf u :=
      Quotient.sound (UOneEq.of_joined ⟨{
        toFun := fun t => star (wPath t) * u
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          have hc : Continuous (fun t => (wPath t).1) :=
            (continuous_pi fun i => continuous_pi fun j =>
              continuous_pi fun r => continuous_pi fun s =>
                (starAlgHom_continuous (unitizationInlHom C)).comp
                  ((continuous_apply s).comp ((continuous_apply r).comp
                    ((continuous_apply j).comp ((continuous_apply i).comp
                      ((continuous_matMulEquiv_symm m n).comp
                        (γ.continuous.subtype_val)))))))
          exact (continuous_star.comp hc).mul continuous_const
        source' := rfl
        target' := by
          apply Subtype.ext
          have h1 : (wPath 1).1 = 1 := by
            simp [wPath, γ.target, map_one]
          change star (wPath 1).1 * u.1 = u.1
          rw [h1, star_one, one_mul] }⟩)
    have hπu' : mapMat m π u'.1 = 1 := by
      change mapMat m π (star w.1 * u.1) = 1
      rw [map_mul, map_star]
      have hπw : mapMat m π w.1 = mapMat m π u.1 := by
        ext i j r s
        rw [mapMat_apply, mapMat_apply, mapMat_apply, mapMat_apply]
        have : (w.1 i j r s) = Unitization.inl ((eM.symm (γ 0).1) i j r s) := rfl
        rw [this, γ.source]
        change (Unitization.inl ((eM.symm (eM (mapMat m π u.1))) i j r s) : Unitization ℂ C).fst =
          (mapMat m π u.1) i j r s
        simp [eM]
      rw [hπw]
      exact (Unitary.mem_iff.mp (unitaryMapMat π u).2).1
    let liftU : Mat m (Unitization ℂ (CStarMatrix (Fin n) (Fin n) C)) :=
      Matrix.of fun i j => Unitization.inl (if i = j then 1 else 0) +
        Unitization.inr (CStarMatrix.ofMatrix (Matrix.of fun r s => (u'.1 i j r s).snd))
    have hlift_map : mapMat m ι liftU = u'.1 := by
      apply Matrix.ext; intro i j; apply Matrix.ext; intro r s
      have h0 := congrFun (congrFun (congrFun (congrFun hπu' i) j) r) s
      rw [mapMat_apply, mapMat_apply] at h0
      have h0' : (u'.1 i j r s).fst = if i = j then if r = s then 1 else 0 else 0 := by
        have h0'' : (u'.1 i j r s).fst = (1 : Mat m (Mat n ℂ)) i j r s := h0
        by_cases hij : i = j <;> by_cases hrs : r = s <;>
          simpa [Matrix.one_apply, hij, hrs] using h0''
      rw [mapMat_apply]
      apply Unitization.ext
      · by_cases hij : i = j <;> by_cases hrs : r = s
        · subst hij; subst hrs; simpa [liftU, ι, unitizationMatIncl] using h0'.symm
        · subst hij; simpa [liftU, ι, unitizationMatIncl, hrs] using h0'.symm
        · subst hrs; simpa [liftU, ι, unitizationMatIncl, hij] using h0'.symm
        · simpa [liftU, ι, unitizationMatIncl, hij, hrs] using h0'.symm
      · by_cases hrs : r = s <;> simp [liftU, ι, unitizationMatIncl, hrs, Unitization.snd_inl]
    have hι_inj : Function.Injective ι := unitizationMatIncl_injective hn
    have hlift_unit : liftU ∈ unitary (Mat m (Unitization ℂ (CStarMatrix (Fin n) (Fin n) C))) := by
      have hinjM : Function.Injective (mapMat m ι) := fun X Y hXY => by
        apply Matrix.ext; intro i j; exact hι_inj (congrFun (congrFun hXY i) j)
      rw [Unitary.mem_iff]
      exact ⟨hinjM (by rw [map_mul, map_star, hlift_map, map_one]; exact (Unitary.mem_iff.mp u'.2).1),
        hinjM (by rw [map_mul, map_star, hlift_map, map_one]; exact (Unitary.mem_iff.mp u'.2).2)⟩
    refine ⟨K1Unital.classOf ⟨liftU, hlift_unit⟩, ?_⟩
    change hι_map (K1Unital.classOf ⟨liftU, hlift_unit⟩) = K1Unital.classOf u
    rw [← hu'_eq]
    change K1Unital.classOf (unitaryMapMat ι ⟨liftU, hlift_unit⟩) = K1Unital.classOf u'
    congr 1; exact Subtype.ext hlift_map
lemma continuous_unitizationMatIncl_liftPath {C : Type*} [NonUnitalCStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (n k : ℕ) {a b : unitary (Mat k (Mat n (Unitization ℂ C)))}
    (γ : Path a b)
    (hlift_unit : ∀ t,
      (Matrix.of fun i j => Unitization.inl (if i = j then (1 : ℂ) else 0) +
        Unitization.inr (CStarMatrix.ofMatrix (Matrix.of fun r s =>
          ((star (unitaryMapMat ((mapMat n (unitizationInlHom C)).comp
            (mapMat n (unitizationProjHom C))) (γ t)) * γ t).1 i j r s).snd))) ∈
        unitary (Mat k (Unitization ℂ (CStarMatrix (Fin n) (Fin n) C)))) :
    Continuous (fun t => (⟨Matrix.of fun i j => Unitization.inl (if i = j then (1 : ℂ) else 0) +
        Unitization.inr (CStarMatrix.ofMatrix (Matrix.of fun r s =>
          ((star (unitaryMapMat ((mapMat n (unitizationInlHom C)).comp
            (mapMat n (unitizationProjHom C))) (γ t)) * γ t).1 i j r s).snd)),
        hlift_unit t⟩ :
      unitary (Mat k (Unitization ℂ (CStarMatrix (Fin n) (Fin n) C))))) := by
  let π : Mat n (Unitization ℂ C) →⋆ₐ[ℂ] Mat n ℂ := mapMat n (unitizationProjHom C)
  let σ : Mat n ℂ →⋆ₐ[ℂ] Mat n (Unitization ℂ C) := mapMat n (unitizationInlHom C)
  have hδ_cont : Continuous (fun t => (star (unitaryMapMat (σ.comp π) (γ t)) * γ t).1) := by
    have hγc : Continuous (fun t => (γ t).1) := γ.continuous.subtype_val
    have hσπc : Continuous (fun t => mapMat k (σ.comp π) (γ t).1) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_pi fun r => continuous_pi fun s =>
          (starAlgHom_continuous (unitizationInlHom C)).comp
            (Unitization.continuous_fst.comp
              ((continuous_apply s).comp ((continuous_apply r).comp
                ((continuous_apply j).comp ((continuous_apply i).comp hγc)))))
    exact (continuous_star.comp hσπc).mul hγc
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hsnd : Continuous (fun M : Mat n (Unitization ℂ C) =>
      (fun r s => (M r s).snd : CStarMatrix (Fin n) (Fin n) C)) :=
    continuous_pi fun r => continuous_pi fun s =>
      Unitization.continuous_snd.comp ((continuous_apply s).comp (continuous_apply r))
  have hinr : Continuous (fun M : CStarMatrix (Fin n) (Fin n) C =>
      (M : Unitization ℂ (CStarMatrix (Fin n) (Fin n) C))) :=
    (AddMonoidHomClass.isometry_of_norm
      (Unitization.inrNonUnitalStarAlgHom ℂ (CStarMatrix (Fin n) (Fin n) C))
      (Unitization.norm_inr)).continuous
  exact continuous_const.add
    (hinr.comp (hsnd.comp ((continuous_apply j).comp ((continuous_apply i).comp hδ_cont))))

lemma unitizationMatIncl_lift_h0 {C : Type*} [NonUnitalCStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (n : ℕ) {m k : ℕ} (hm : m ≤ k)
    (u' : unitary (Mat m (Unitization ℂ (CStarMatrix (Fin n) (Fin n) C))))
    (hπu' : mapMat m (mapMat n (unitizationProjHom C)) (mapMat m (unitizationMatIncl (C := C) n) u'.1) = 1)
    (g0 : unitary (Mat k (Mat n (Unitization ℂ C))))
    (hg0 : g0 = unitaryEmbedTo hm (unitaryMapMat (unitizationMatIncl (C := C) n) u')) :
    star (mapMat k ((mapMat n (unitizationInlHom C)).comp (mapMat n (unitizationProjHom C))) g0.1) * g0.1 =
      mapMat k (unitizationMatIncl (C := C) n) (unitaryEmbedTo hm u').1 := by
  let ι := unitizationMatIncl (C := C) n
  let π : Mat n (Unitization ℂ C) →⋆ₐ[ℂ] Mat n ℂ := mapMat n (unitizationProjHom C)
  let σ : Mat n ℂ →⋆ₐ[ℂ] Mat n (Unitization ℂ C) := mapMat n (unitizationInlHom C)
  rw [hg0]
  have hσπ_src : mapMat k (σ.comp π) (unitaryEmbedTo hm (unitaryMapMat ι u')).1 = 1 := by
    change (unitaryMapMat (σ.comp π) (unitaryEmbedTo hm (unitaryMapMat ι u'))).1 = 1
    rw [unitaryMapMat_unitaryEmbedTo hm (σ.comp π) (unitaryMapMat ι u')]
    have h1 : mapMat m (σ.comp π) (mapMat m ι u'.1) = 1 := by
      rw [mapMat_comp, StarAlgHom.comp_apply, hπu', map_one]
    have hu1 : unitaryMapMat (σ.comp π) (unitaryMapMat ι u') = 1 := Subtype.ext h1
    rw [hu1, unitaryEmbedTo_one]; rfl
  calc star (mapMat k (σ.comp π) (unitaryEmbedTo hm (unitaryMapMat ι u')).1) *
          (unitaryEmbedTo hm (unitaryMapMat ι u')).1
      = star (1 : Mat k (Mat n (Unitization ℂ C))) * (unitaryEmbedTo hm (unitaryMapMat ι u')).1 := by
          rw [hσπ_src]
    _ = (unitaryEmbedTo hm (unitaryMapMat ι u')).1 := by rw [star_one, one_mul]
    _ = (unitaryMapMat ι (unitaryEmbedTo hm u')).1 :=
          (congrArg Subtype.val (unitaryMapMat_unitaryEmbedTo hm ι u')).symm
    _ = mapMat k ι (unitaryEmbedTo hm u').1 := rfl

lemma unitizationMatIncl_lift_joined_one {C : Type*} [NonUnitalCStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (n : ℕ) (hn : 0 < n) {m : ℕ}
    (u' : unitary (Mat m (Unitization ℂ (CStarMatrix (Fin n) (Fin n) C))))
    (hιu'_zero : K1Unital.classOf (unitaryMapMat (unitizationMatIncl (C := C) n) u') = 0)
    (hπu' : mapMat m (mapMat n (unitizationProjHom C)) (mapMat m (unitizationMatIncl (C := C) n) u'.1) = 1) :
    (K1Unital.classOf u' : K1 (CStarMatrix (Fin n) (Fin n) C)) = 0 := by
  let ι := unitizationMatIncl (C := C) n
  let π : Mat n (Unitization ℂ C) →⋆ₐ[ℂ] Mat n ℂ := mapMat n (unitizationProjHom C)
  let σ : Mat n ℂ →⋆ₐ[ℂ] Mat n (Unitization ℂ C) := mapMat n (unitizationInlHom C)
  obtain ⟨k, hm, _, hj⟩ := Quotient.exact hιu'_zero
  rw [unitaryEmbedTo_one] at hj
  obtain ⟨γ⟩ := hj
  -- Form `δ(t) = (σ(π(γ(t))))⁻¹ * γ(t)`, which satisfies `π(δ(t)) = 1` for all `t`.
  let δ : unitInterval → unitary (Mat k (Mat n (Unitization ℂ C))) := fun t =>
    star (unitaryMapMat (σ.comp π) (γ t)) * γ t
  have hπδ : ∀ t, mapMat k π (δ t).1 = 1 := fun t => by
    change mapMat k π (star (mapMat k (σ.comp π) (γ t).1) * (γ t).1) = 1
    rw [map_mul, map_star]
    have hπσ : mapMat k π (mapMat k (σ.comp π) (γ t).1) = mapMat k π (γ t).1 := by
      ext i j r s; simp [σ, π, mapMat_apply]
    rw [hπσ]
    exact (Unitary.mem_iff.mp (unitaryMapMat π (γ t)).2).1
  let liftPath : unitInterval → Mat k (Unitization ℂ (CStarMatrix (Fin n) (Fin n) C)) :=
    fun t => Matrix.of fun i j => Unitization.inl (if i = j then 1 else 0) +
      Unitization.inr (CStarMatrix.ofMatrix (Matrix.of fun r s => ((δ t).1 i j r s).snd))
  have hlift_map : ∀ t, mapMat k ι (liftPath t) = (δ t).1 := fun t => by
    apply Matrix.ext; intro i j; apply Matrix.ext; intro r s
    have h0 := congrFun (congrFun (congrFun (congrFun (hπδ t) i) j) r) s
    rw [mapMat_apply, mapMat_apply] at h0
    have h0' : ((δ t).1 i j r s).fst = if i = j then if r = s then 1 else 0 else 0 := by
      have h0'' : ((δ t).1 i j r s).fst = (1 : Mat k (Mat n ℂ)) i j r s := h0
      by_cases hij : i = j <;> by_cases hrs : r = s <;>
        simpa [Matrix.one_apply, hij, hrs] using h0''
    rw [mapMat_apply]
    apply Unitization.ext
    · by_cases hij : i = j <;> by_cases hrs : r = s
      · subst hij; subst hrs; simpa [liftPath, ι, unitizationMatIncl] using h0'.symm
      · subst hij; simpa [liftPath, ι, unitizationMatIncl, hrs] using h0'.symm
      · subst hrs; simpa [liftPath, ι, unitizationMatIncl, hij] using h0'.symm
      · simpa [liftPath, ι, unitizationMatIncl, hij, hrs] using h0'.symm
    · by_cases hrs : r = s <;> simp [liftPath, ι, unitizationMatIncl, hrs, Unitization.snd_inl]
  have hι_inj : Function.Injective ι := unitizationMatIncl_injective hn
  have hinjM : Function.Injective (mapMat k ι) := fun X Y hXY => by
    apply Matrix.ext; intro i j
    have hij : ι (X i j) = ι (Y i j) := congrFun (congrFun hXY i) j
    exact hι_inj hij
  have hlift_unit : ∀ t,
      liftPath t ∈ unitary (Mat k (Unitization ℂ (CStarMatrix (Fin n) (Fin n) C))) := fun t => by
    rw [Unitary.mem_iff]
    exact ⟨hinjM (by rw [map_mul, map_star, hlift_map, map_one]; exact (Unitary.mem_iff.mp (δ t).2).1),
      hinjM (by rw [map_mul, map_star, hlift_map, map_one]; exact (Unitary.mem_iff.mp (δ t).2).2)⟩
  have hcont_lift : Continuous (fun t => (⟨liftPath t, hlift_unit t⟩ :
      unitary (Mat k (Unitization ℂ (CStarMatrix (Fin n) (Fin n) C))))) :=
    continuous_unitizationMatIncl_liftPath n k γ hlift_unit
  have h0 : liftPath 0 = (unitaryEmbedTo hm u').1 :=
    hinjM ((hlift_map 0).trans (unitizationMatIncl_lift_h0 n hm u' hπu' (γ 0) γ.source))
  have h1 : liftPath 1 = 1 := by
    apply hinjM
    rw [hlift_map 1, map_one]
    change star (mapMat k (σ.comp π) (γ 1).1) * (γ 1).1 = 1
    rw [γ.target, Submonoid.coe_one, map_one, star_one, one_mul]
  have hj_u : Joined (unitaryEmbedTo hm u') 1 := ⟨{
    toFun := fun t => ⟨liftPath t, hlift_unit t⟩
    continuous_toFun := hcont_lift
    source' := Subtype.ext h0
    target' := Subtype.ext h1 }⟩
  exact Quotient.sound ⟨k, hm, Nat.zero_le k, by rwa [unitaryEmbedTo_one]⟩

lemma unitizationMatIncl_k1_inj {C : Type*} [NonUnitalCStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (n : ℕ) (hn : 0 < n) :
    Function.Injective (K1Unital.map (unitizationMatIncl (C := C) n) (continuous_unitizationMatIncl n)) := by
  let ι := unitizationMatIncl (C := C) n
  let π : Mat n (Unitization ℂ C) →⋆ₐ[ℂ] Mat n ℂ := mapMat n (unitizationProjHom C)
  let σ : Mat n ℂ →⋆ₐ[ℂ] Mat n (Unitization ℂ C) := mapMat n (unitizationInlHom C)
  have hι_cont : Continuous ι := continuous_unitizationMatIncl n
  let hι_map := K1Unital.map ι hι_cont
  rw [injective_iff_map_eq_zero]
  intro x hx
  ·
    refine Quotient.inductionOn x (fun ⟨m, u⟩ hx => ?_) hx
    have hx' : K1Unital.classOf (unitaryMapMat ι u) = 0 := by
      have hm := K1Unital.map_classOf ι hι_cont u
      exact hm.symm.trans hx
    -- Shift `u` by its scalar part so `π(ι(u')) = 1` without changing the `K₁` class.
    let α : unitary (Mat m ℂ) :=
      unitaryMapMat (unitizationProjHom (CStarMatrix (Fin n) (Fin n) C)) u
    obtain ⟨γα⟩ := unitary_complex_joined_one α
    let wPath : unitInterval → unitary (Mat m (Unitization ℂ (CStarMatrix (Fin n) (Fin n) C))) :=
      fun t => unitaryMapMat (unitizationInlHom (CStarMatrix (Fin n) (Fin n) C)) (γα t)
    let u' : unitary (Mat m (Unitization ℂ (CStarMatrix (Fin n) (Fin n) C))) := star (wPath 0) * u
    have hu'_eq : (Quotient.mk (uOneSetoid _) ⟨m, u'⟩ : K1 (CStarMatrix (Fin n) (Fin n) C)) =
        Quotient.mk (uOneSetoid _) ⟨m, u⟩ :=
      Quotient.sound (UOneEq.of_joined ⟨{
        toFun := fun t => star (wPath t) * u
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          have hc : Continuous (fun t => (wPath t).1) :=
            continuous_pi fun i => continuous_pi fun j =>
              (starAlgHom_continuous (unitizationInlHom (CStarMatrix (Fin n) (Fin n) C))).comp
                ((continuous_apply j).comp ((continuous_apply i).comp
                  (γα.continuous.subtype_val)))
          exact (continuous_star.comp hc).mul continuous_const
        source' := rfl
        target' := by
          apply Subtype.ext
          have h1 : (wPath 1).1 = 1 := by simp [wPath, γα.target, map_one]
          change star (wPath 1).1 * u.1 = u.1
          rw [h1, star_one, one_mul] }⟩)
    have hιu'_zero : K1Unital.classOf (unitaryMapMat ι u') = 0 := by
      have h1 : hι_map (Quotient.mk (uOneSetoid _) ⟨m, u'⟩) = hι_map (Quotient.mk (uOneSetoid _) ⟨m, u⟩) :=
        congrArg hι_map hu'_eq
      exact h1.trans hx'
    have hπu' : mapMat m π (mapMat m ι u'.1) = 1 := by
      have hfst : mapMat m (unitizationProjHom (CStarMatrix (Fin n) (Fin n) C)) u'.1 = 1 := by
        change mapMat m (unitizationProjHom _) (star (wPath 0).1 * u.1) = 1
        rw [map_mul, map_star]
        have hw : mapMat m (unitizationProjHom _) (wPath 0).1 = α.1 := by
          ext i j
          change (Unitization.inl ((γα 0).1 i j) :
            Unitization ℂ (CStarMatrix (Fin n) (Fin n) C)).fst = α.1 i j
          simp [γα.source]
        rw [hw]
        exact (Unitary.mem_iff.mp α.2).1
      ext i j r s
      have h := congrFun (congrFun hfst i) j
      change (u'.1 i j).fst = if i = j then 1 else 0 at h
      by_cases hij : i = j <;> by_cases hrs : r = s <;>
        simp [mapMat_apply, π, ι, unitizationMatIncl, hij, hrs, Matrix.one_apply] <;>
        simpa [hij] using h
    rw [← hu'_eq]
    exact unitizationMatIncl_lift_joined_one n hn u' hιu'_zero hπu'
/-- **Matrix stability of `K₁` for general (possibly non-unital) C*-algebras**:
`K1 (CStarMatrix (Fin n) (Fin n) C) ≃+ K1 C` for every `n > 0`. -/
noncomputable def K1.stabilityEquiv {C : Type*} [NonUnitalCStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (n : ℕ) (hn : 0 < n) :
    K1 (CStarMatrix (Fin n) (Fin n) C) ≃+ K1 C :=
  (AddEquiv.ofBijective
    (K1Unital.map (unitizationMatIncl (C := C) n) (continuous_unitizationMatIncl n))
    ⟨unitizationMatIncl_k1_inj n hn, unitizationMatIncl_k1_surj n hn⟩).trans
    (K1Unital.stabilityEquiv n hn)

end K1Stability

end TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory
