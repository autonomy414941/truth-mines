module

public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.Projections

/-!
# The `K₀` group of a unital C*-algebra

Using Mathlib's `Algebra.GrothendieckAddGroup`, this file constructs:

* `VMonoid A`: the Murray–von Neumann commutative monoid of equivalence classes of projections
  across all matrix sizes `ProjInf A / ProjZeroEq` under block-diagonal direct sum `diagSum`.
* `K0Unital A := Algebra.GrothendieckAddGroup (VMonoid A)`: the Grothendieck group `K₀(A)` for
  any unital C*-algebra `A` (with no order typeclass parameters in the signature).
* Universal property `K0Unital.lift`, element map `K0Unital.classOf`, and standard picture
  lemmas (`K0Unital.exists_eq_classOf_sub`, `K0Unital.classOf_eq_iff_exists_add_one`).
* Functoriality `K0Unital.map`, `K0Unital.map_id`, `K0Unital.map_comp`, and isomorphism
  `K0Unital.ofStarAlgEquiv`.
* **Homotopy invariance** `K0Unital.map_eq_of_homotopic`: pointwise-continuous homotopic unital
  `⋆`-homomorphisms induce the same group homomorphism on `K₀`.
* **Finite products** `K0Unital.prodEquiv : K0Unital (A × B) ≃+ K0Unital A × K0Unital B`.

## References

* M. Rørdam, F. Larsen, N. J. Laustsen, *An Introduction to K-Theory for C*-Algebras*,
  Cambridge University Press, 2000, Ch. 3 (Definitions 3.1.1, Propositions 3.1.4–3.1.7, 3.2.2).
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press, 1998,
  Ch. V.
-/

@[expose] public section

open scoped Matrix

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

section VMonoid

variable {A B C : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B]
  [Ring C] [StarRing C] [Algebra ℂ C]

omit [Algebra ℂ A] in
lemma isStarProjection_zero_mat {n : ℕ} : IsStarProjection (0 : Mat n A) :=
  (isStarProjection_iff _).mpr ⟨show (0 : Mat n A) * 0 = 0 by simp, show star (0 : Mat n A) = 0 by simp⟩

omit [Algebra ℂ A] in
lemma isStarProjection_one_mat {n : ℕ} : IsStarProjection (1 : Mat n A) :=
  (isStarProjection_iff _).mpr ⟨show (1 : Mat n A) * 1 = 1 by simp, show star (1 : Mat n A) = 1 by simp⟩

omit [Algebra ℂ A] in
lemma isStarProjection_reindex {m n : ℕ} (e : Fin m ≃ Fin n) {p : Mat m A}
    (hp : IsStarProjection p) : IsStarProjection (p.reindex e e) := by
  rw [isStarProjection_iff] at hp ⊢
  constructor
  · show p.reindex e e * p.reindex e e = p.reindex e e
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    exact congrFun (congrFun hp.1.eq (e.symm i)) (e.symm j)
  · show star (p.reindex e e) = p.reindex e e
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply]
    exact congrFun (congrFun hp.2.star_eq (e.symm i)) (e.symm j)

omit [Algebra ℂ A] in
/-- Any reindexing `p.reindex e e` of a projection is `∼_0`-equivalent to `p`. -/
lemma projZeroEq_reindex {m n : ℕ} (e : Fin m ≃ Fin n) {p : Mat m A} (hp : IsStarProjection p) :
    ProjZeroEq ⟨m, p, hp⟩ ⟨n, p.reindex e e, isStarProjection_reindex e hp⟩ := by
  let v : Matrix (Fin n) (Fin m) A := fun i j => p (e.symm i) j
  have hps : pᴴ = p := by rw [← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq]
  have hp2 : p * p = p := hp.isIdempotentElem.eq
  have hmul : pᴴ * p = p := by rw [hps, hp2]
  have hmul' : p * pᴴ = p := by rw [hps, hp2]
  refine ⟨v, ?_, ?_⟩
  · ext i j
    change ∑ x, star (v x i) * v x j = p i j
    rw [← e.sum_comp]
    have := congrFun (congrFun hmul i) j
    rw [Matrix.mul_apply] at this
    simpa only [v, Matrix.conjTranspose_apply, Equiv.symm_apply_apply] using this
  · ext i j
    change ∑ x, v i x * star (v j x) = p (e.symm i) (e.symm j)
    have := congrFun (congrFun hmul' (e.symm i)) (e.symm j)
    rw [Matrix.mul_apply] at this
    simpa only [v, Matrix.conjTranspose_apply] using this

omit [Algebra ℂ A] in
lemma projZeroEq_of_eq {p q : ProjInf A} (h : p = q) : ProjZeroEq p q := by
  subst h; exact ProjZeroEq.refl p

/-- Direct sum of two projections in `ProjInf A`. -/
abbrev projSum (p q : ProjInf A) : ProjInf A :=
  ⟨p.1 + q.1, diagSum p.2.1 q.2.1, isStarProjection_diagSum p.2.2 q.2.2⟩

/-- Rectangular block-diagonal direct sum of partial isometries. -/
def rectDiagSum {m₁ n₁ m₂ n₂ : ℕ}
    (v : Matrix (Fin n₁) (Fin m₁) A) (w : Matrix (Fin n₂) (Fin m₂) A) :
    Matrix (Fin (n₁ + n₂)) (Fin (m₁ + m₂)) A :=
  (Matrix.fromBlocks v 0 0 w).reindex finSumFinEquiv finSumFinEquiv

omit [Algebra ℂ A] in
lemma rectDiagSum_conjTranspose {m₁ n₁ m₂ n₂ : ℕ}
    (v : Matrix (Fin n₁) (Fin m₁) A) (w : Matrix (Fin n₂) (Fin m₂) A) :
    (rectDiagSum v w)ᴴ = rectDiagSum vᴴ wᴴ := by
  ext i j
  cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j <;>
    simp [rectDiagSum, Matrix.reindex_apply, Matrix.conjTranspose_apply, h1, h2]

omit [StarRing A] [Algebra ℂ A] in
lemma rectDiagSum_mul {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (u₁ : Matrix (Fin n₁) (Fin k₁) A) (u₂ : Matrix (Fin n₂) (Fin k₂) A)
    (v₁ : Matrix (Fin k₁) (Fin m₁) A) (v₂ : Matrix (Fin k₂) (Fin m₂) A) :
    rectDiagSum u₁ u₂ * rectDiagSum v₁ v₂ = rectDiagSum (u₁ * v₁) (u₂ * v₂) := by
  ext i j
  simp only [rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j <;>
    simp [Matrix.mul_apply]

omit [Algebra ℂ A] in
lemma projZeroEq_projSum {p₁ p₂ q₁ q₂ : ProjInf A}
    (hp : ProjZeroEq p₁ p₂) (hq : ProjZeroEq q₁ q₂) :
    ProjZeroEq (projSum p₁ q₁) (projSum p₂ q₂) := by
  obtain ⟨v, hv1, hv2⟩ := hp
  obtain ⟨w, hw1, hw2⟩ := hq
  refine ⟨rectDiagSum v w, ?_, ?_⟩
  · change (rectDiagSum v w)ᴴ * rectDiagSum v w = diagSum p₁.2.1 q₁.2.1
    rw [rectDiagSum_conjTranspose, rectDiagSum_mul, hv1, hw1]; rfl
  · change rectDiagSum v w * (rectDiagSum v w)ᴴ = diagSum p₂.2.1 q₂.2.1
    rw [rectDiagSum_conjTranspose, rectDiagSum_mul, hv2, hw2]; rfl

omit [Algebra ℂ A] in
private lemma proj_conjTranspose_mul {n : ℕ} {p : Mat n A} (hp : IsStarProjection p) :
    pᴴ * p = p := by
  rw [← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]

omit [Algebra ℂ A] in
private lemma proj_mul_conjTranspose {n : ℕ} {p : Mat n A} (hp : IsStarProjection p) :
    p * pᴴ = p := by
  rw [← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]

omit [Algebra ℂ A] in
lemma projZeroEq_zero_add (p : ProjInf A) :
    ProjZeroEq (projSum ⟨0, 0, isStarProjection_zero_mat⟩ p) p := by
  let v : Matrix (Fin p.1) (Fin (0 + p.1)) A :=
    fun i j => p.2.1 i (finCongr (Nat.zero_add p.1) j)
  refine ⟨v, ?_, ?_⟩
  · ext i j
    have hi : i = Fin.natAdd 0 (finCongr (Nat.zero_add p.1) i) :=
      Fin.ext (show i.val = 0 + i.val by omega)
    have hj : j = Fin.natAdd 0 (finCongr (Nat.zero_add p.1) j) :=
      Fin.ext (show j.val = 0 + j.val by omega)
    change ∑ x, star (v x i) * v x j = diagSum (0 : Mat 0 A) p.2.1 i j
    have hdiag : diagSum (0 : Mat 0 A) p.2.1 i j =
        p.2.1 (finCongr (Nat.zero_add p.1) i) (finCongr (Nat.zero_add p.1) j) := by
      conv_lhs => rw [hi, hj]
      exact diagSum_apply_natAdd _ _ _ _
    rw [hdiag]
    have hmul := congrFun (congrFun (proj_conjTranspose_mul p.2.2)
      (finCongr (Nat.zero_add p.1) i)) (finCongr (Nat.zero_add p.1) j)
    rw [Matrix.mul_apply] at hmul
    simpa only [Matrix.conjTranspose_apply, v] using hmul
  · ext i j
    change ∑ x, v i x * star (v j x) = p.2.1 i j
    rw [← (finCongr (Nat.zero_add p.1)).symm.sum_comp]
    have hmul := congrFun (congrFun (proj_mul_conjTranspose p.2.2) i) j
    rw [Matrix.mul_apply] at hmul
    simpa only [Matrix.conjTranspose_apply, v, Equiv.apply_symm_apply] using hmul

omit [Algebra ℂ A] in
lemma projZeroEq_add_zero (p : ProjInf A) :
    ProjZeroEq (projSum p ⟨0, 0, isStarProjection_zero_mat⟩) p := by
  let v : Matrix (Fin p.1) (Fin (p.1 + 0)) A :=
    fun i j => p.2.1 i (finCongr (Nat.add_zero p.1) j)
  refine ⟨v, ?_, ?_⟩
  · ext i j
    have hi : i = Fin.castAdd 0 (finCongr (Nat.add_zero p.1) i) :=
      Fin.ext rfl
    have hj : j = Fin.castAdd 0 (finCongr (Nat.add_zero p.1) j) :=
      Fin.ext rfl
    change ∑ x, star (v x i) * v x j = diagSum p.2.1 (0 : Mat 0 A) i j
    have hdiag : diagSum p.2.1 (0 : Mat 0 A) i j =
        p.2.1 (finCongr (Nat.add_zero p.1) i) (finCongr (Nat.add_zero p.1) j) := by
      conv_lhs => rw [hi, hj]
      exact diagSum_apply_castAdd _ _ _ _
    rw [hdiag]
    have hmul := congrFun (congrFun (proj_conjTranspose_mul p.2.2)
      (finCongr (Nat.add_zero p.1) i)) (finCongr (Nat.add_zero p.1) j)
    rw [Matrix.mul_apply] at hmul
    simpa only [Matrix.conjTranspose_apply, v] using hmul
  · ext i j
    change ∑ x, v i x * star (v j x) = p.2.1 i j
    rw [← (finCongr (Nat.add_zero p.1)).symm.sum_comp]
    have hmul := congrFun (congrFun (proj_mul_conjTranspose p.2.2) i) j
    rw [Matrix.mul_apply] at hmul
    simpa only [Matrix.conjTranspose_apply, v, Equiv.apply_symm_apply] using hmul

omit [Algebra ℂ A] in
lemma projZeroEq_add_comm (p q : ProjInf A) :
    ProjZeroEq (projSum p q) (projSum q p) := by
  let e : Fin (p.1 + q.1) ≃ Fin (q.1 + p.1) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  refine (projZeroEq_reindex e (projSum p q).2.2).trans (projZeroEq_of_eq ?_)
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  ext i j
  cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j <;>
    simp [diagSum, e, Matrix.reindex_apply, h1, h2]

omit [Algebra ℂ A] in
lemma projZeroEq_add_assoc (p q r : ProjInf A) :
    ProjZeroEq (projSum (projSum p q) r) (projSum p (projSum q r)) := by
  let e : Fin ((p.1 + q.1) + r.1) ≃ Fin (p.1 + (q.1 + r.1)) :=
    finSumFinEquiv.symm.trans <|
      (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans <|
        (Equiv.sumAssoc _ _ _).trans <|
          (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  refine (projZeroEq_reindex e (projSum (projSum p q) r).2.2).trans (projZeroEq_of_eq ?_)
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  ext i j
  cases h1 : finSumFinEquiv.symm i with
  | inl i₁ =>
    cases h2 : finSumFinEquiv.symm j with
    | inl j₁ => simp [diagSum, e, Matrix.reindex_apply, h1, h2]
    | inr j₂ =>
      cases h2' : finSumFinEquiv.symm j₂ <;>
        simp [projSum, diagSum, e, Matrix.reindex_apply, h1, h2, h2']
  | inr i₂ =>
    cases h1' : finSumFinEquiv.symm i₂ with
    | inl i₂₁ =>
      cases h2 : finSumFinEquiv.symm j with
      | inl j₁ => simp [projSum, diagSum, e, Matrix.reindex_apply, h1, h1', h2]
      | inr j₂ =>
        cases h2' : finSumFinEquiv.symm j₂ <;>
          simp [projSum, diagSum, e, Matrix.reindex_apply, h1, h1', h2, h2']
    | inr i₂₂ =>
      cases h2 : finSumFinEquiv.symm j with
      | inl j₁ => simp [projSum, diagSum, e, Matrix.reindex_apply, h1, h1', h2]
      | inr j₂ =>
        cases h2' : finSumFinEquiv.symm j₂ <;>
          simp [projSum, diagSum, e, Matrix.reindex_apply, h1, h1', h2, h2']

omit [Algebra ℂ A] in
lemma projZeroEq_diagSum_zero_right {m : ℕ} (k : ℕ) {p : Mat m A} (hp : IsStarProjection p) :
    ProjZeroEq ⟨m + k, diagSum p 0, isStarProjection_diagSum hp isStarProjection_zero_mat⟩
      ⟨m, p, hp⟩ := by
  let v : Matrix (Fin m) (Fin (m + k)) A :=
    fun i j =>
      match finSumFinEquiv.symm j with
      | Sum.inl j₁ => p i j₁
      | Sum.inr _ => 0
  have hmul : pᴴ * p = p := proj_conjTranspose_mul hp
  have hmul' : p * pᴴ = p := proj_mul_conjTranspose hp
  refine ⟨v, ?_, ?_⟩
  · ext i j
    change ∑ x, star (v x i) * v x j = diagSum p (0 : Mat k A) i j
    cases h1 : finSumFinEquiv.symm i with
    | inl i₁ =>
      cases h2 : finSumFinEquiv.symm j with
      | inl j₁ =>
        have h := congrFun (congrFun hmul i₁) j₁
        rw [Matrix.mul_apply] at h
        simpa [v, diagSum, Matrix.reindex_apply, Matrix.conjTranspose_apply, h1, h2] using h
      | inr j₂ =>
        simp [v, diagSum, Matrix.reindex_apply, h1, h2]
    | inr i₂ =>
      cases h2 : finSumFinEquiv.symm j with
      | inl j₁ =>
        simp [v, diagSum, Matrix.reindex_apply, h1, h2]
      | inr j₂ =>
        simp [v, diagSum, Matrix.reindex_apply, h1, h2]
  · ext i j
    change ∑ x, v i x * star (v j x) = p i j
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have h := congrFun (congrFun hmul' i) j
    rw [Matrix.mul_apply] at h
    simpa [v, Matrix.conjTranspose_apply, Equiv.symm_apply_apply] using h

/-- The Murray–von Neumann semigroup `V(A) = P_∞(A) / ∼_0` of a unital `⋆`-algebra. -/
def VMonoid (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] : Type _ :=
  Quotient (projZeroSetoid A)

namespace VMonoid

/-- The equivalence class of a projection `p ∈ Mat n A` in `VMonoid A`. -/
def mk {n : ℕ} (p : Mat n A) (hp : IsStarProjection p) : VMonoid A :=
  Quotient.mk (projZeroSetoid A) ⟨n, p, hp⟩

instance : Zero (VMonoid A) where
  zero := Quotient.mk (projZeroSetoid A) ⟨0, 0, isStarProjection_zero_mat⟩

instance : Add (VMonoid A) where
  add := Quotient.lift₂ (fun p q => Quotient.mk (projZeroSetoid A) (projSum p q))
    fun _ _ _ _ h1 h2 => Quotient.sound (projZeroEq_projSum h1 h2)

instance : AddCommMonoid (VMonoid A) where
  zero_add := Quotient.ind fun p => Quotient.sound (projZeroEq_zero_add p)
  add_zero := Quotient.ind fun p => Quotient.sound (projZeroEq_add_zero p)
  add_assoc := Quotient.ind fun p => Quotient.ind fun q => Quotient.ind fun r =>
    Quotient.sound (projZeroEq_add_assoc p q r)
  add_comm := Quotient.ind fun p => Quotient.ind fun q =>
    Quotient.sound (projZeroEq_add_comm p q)
  nsmul := nsmulRec

lemma mk_zero_eq_zero (n : ℕ) : mk (0 : Mat n A) isStarProjection_zero_mat = 0 :=
  Quotient.sound ⟨(0 : Matrix (Fin 0) (Fin n) A), by simp, by simp⟩

lemma mk_diagSum {m n : ℕ} {p : Mat m A} {q : Mat n A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    mk (diagSum p q) (isStarProjection_diagSum hp hq) = mk p hp + mk q hq := rfl

lemma mk_diagSum_zero_right {m : ℕ} (k : ℕ) {p : Mat m A} (hp : IsStarProjection p) :
    mk (diagSum p (0 : Mat k A)) (isStarProjection_diagSum hp isStarProjection_zero_mat) = mk p hp :=
  Quotient.sound (projZeroEq_diagSum_zero_right k hp)

lemma mk_add_one_sub {n : ℕ} {p : Mat n A} (hp : IsStarProjection p) :
    mk p hp + mk (1 - p) (isStarProjection_one_sub hp) = mk (1 : Mat n A) isStarProjection_one_mat := by
  let v : Matrix (Fin n) (Fin (n + n)) A :=
    fun i j =>
      match finSumFinEquiv.symm j with
      | Sum.inl j₁ => p i j₁
      | Sum.inr j₂ => (1 - p) i j₂
  have hps : pᴴ = p := by rw [← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq]
  have hp2 : p * p = p := hp.isIdempotentElem.eq
  have h1ps : (1 - p)ᴴ = 1 - p := by
    rw [← Matrix.star_eq_conjTranspose, (isStarProjection_one_sub hp).isSelfAdjoint.star_eq]
  have h1p2 : (1 - p) * (1 - p) = 1 - p := (isStarProjection_one_sub hp).isIdempotentElem.eq
  have hp1p : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp2, sub_self]
  have h1pp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp2, sub_self]
  refine Quotient.sound ⟨v, ?_, ?_⟩
  · ext i j
    change ∑ x, star (v x i) * v x j = diagSum p (1 - p) i j
    cases h1 : finSumFinEquiv.symm i with
    | inl i₁ =>
      cases h2 : finSumFinEquiv.symm j with
      | inl j₁ =>
        have h := congrFun (congrFun (by rw [hps, hp2] : pᴴ * p = p) i₁) j₁
        rw [Matrix.mul_apply] at h
        rw [show diagSum p (1 - p) i j = p i₁ j₁ by
          simp [diagSum, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]]
        simpa [v, Matrix.conjTranspose_apply, h1, h2] using h
      | inr j₂ =>
        have h := congrFun (congrFun (by rw [hps, hp1p] : pᴴ * (1 - p) = 0) i₁) j₂
        rw [Matrix.mul_apply] at h
        rw [show diagSum p (1 - p) i j = 0 by
          simp [diagSum, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]]
        simpa [v, Matrix.conjTranspose_apply, h1, h2] using h
    | inr i₂ =>
      cases h2 : finSumFinEquiv.symm j with
      | inl j₁ =>
        have h := congrFun (congrFun (by rw [h1ps, h1pp] : (1 - p)ᴴ * p = 0) i₂) j₁
        rw [Matrix.mul_apply] at h
        rw [show diagSum p (1 - p) i j = 0 by
          simp [diagSum, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]]
        simpa [v, Matrix.conjTranspose_apply, h1, h2] using h
      | inr j₂ =>
        have h := congrFun (congrFun (by rw [h1ps, h1p2] : (1 - p)ᴴ * (1 - p) = 1 - p) i₂) j₂
        rw [Matrix.mul_apply] at h
        rw [show diagSum p (1 - p) i j = (1 - p) i₂ j₂ by
          simp [diagSum, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]]
        simpa [v, Matrix.conjTranspose_apply, h1, h2] using h
  · ext i j
    change ∑ x, v i x * star (v j x) = (1 : Mat n A) i j
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hL : ∀ x : Fin n,
        (finSumFinEquiv (m := n) (n := n)).symm (finSumFinEquiv (Sum.inl x)) = Sum.inl x :=
      fun x => Equiv.symm_apply_apply (finSumFinEquiv (m := n) (n := n)) (Sum.inl x)
    have hR : ∀ x : Fin n,
        (finSumFinEquiv (m := n) (n := n)).symm (finSumFinEquiv (Sum.inr x)) = Sum.inr x :=
      fun x => Equiv.symm_apply_apply (finSumFinEquiv (m := n) (n := n)) (Sum.inr x)
    simp only [v, hL, hR]
    have hs : p * pᴴ + (1 - p) * (1 - p)ᴴ = 1 := by
      rw [hps, h1ps, hp2, h1p2]; abel
    have h := congrFun (congrFun hs i) j
    simp only [Matrix.add_apply, Matrix.mul_apply] at h
    simpa only [Matrix.conjTranspose_apply, Matrix.sub_apply, star_sub] using h

/-- Functoriality on `VMonoid` induced by a unital `⋆`-algebra homomorphism. -/
def map (φ : A →⋆ₐ[ℂ] B) : VMonoid A →+ VMonoid B where
  toFun := Quotient.lift
    (fun p => mk (mapMat p.1 φ p.2.1) (isStarProjection_map (mapMat p.1 φ) p.2.2))
    fun p q ⟨v, hv1, hv2⟩ => Quotient.sound ⟨v.map φ,
      by
        have h : (v.map φ)ᴴ * v.map φ = (vᴴ * v).map φ := by
          ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul, map_star]
        rw [h, hv1]; rfl,
      by
        have h : v.map φ * (v.map φ)ᴴ = (v * vᴴ).map φ := by
          ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul, map_star]
        rw [h, hv2]; rfl⟩
  map_zero' := by
    change mk (mapMat 0 φ 0) _ = 0
    have h0 : mapMat 0 φ 0 = 0 := map_zero _
    simpa [h0] using mk_zero_eq_zero (A := B) 0
  map_add' := Quotient.ind fun p => Quotient.ind fun q => Quotient.sound (by
    change ProjZeroEq
      ⟨p.1 + q.1, mapMat (p.1 + q.1) φ (diagSum p.2.1 q.2.1), _⟩
      (projSum ⟨p.1, mapMat p.1 φ p.2.1, _⟩ ⟨q.1, mapMat q.1 φ q.2.1, _⟩)
    exact projZeroEq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext (diagSum_mapMat φ p.2.1 q.2.1)))))

lemma map_id : map (StarAlgHom.id ℂ A) = AddMonoidHom.id (VMonoid A) := by
  ext x
  refine Quotient.inductionOn x fun p => ?_
  exact Quotient.sound (projZeroEq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext rfl))))

lemma map_comp (ψ : B →⋆ₐ[ℂ] C) (φ : A →⋆ₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  ext x
  refine Quotient.inductionOn x fun _ => rfl

end VMonoid

end VMonoid

/-- The `K₀` group of a unital C*-algebra `A`, defined as the Grothendieck group of its
Murray–von Neumann monoid `VMonoid A` (reusing Mathlib's `Algebra.GrothendieckAddGroup`). -/
abbrev K0Unital (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] : Type _ :=
  Algebra.GrothendieckAddGroup (VMonoid A)

namespace K0Unital

section Basic

variable {A B C : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B]
  [Ring C] [StarRing C] [Algebra ℂ C]

/-- Canonical map `VMonoid A →+ K0Unital A`. -/
noncomputable abbrev of : VMonoid A →+ K0Unital A := Algebra.GrothendieckAddGroup.of

/-- The `K₀`-class `[p]_0` of a projection `p ∈ Mat n A`. -/
noncomputable def classOf {n : ℕ} (p : Mat n A) (hp : IsStarProjection p) : K0Unital A :=
  of (VMonoid.mk p hp)

/-- Universal property of `K0Unital A`. -/
noncomputable def lift {G : Type*} [AddCommGroup G] :
    (VMonoid A →+ G) ≃ (K0Unital A →+ G) :=
  Algebra.GrothendieckAddGroup.lift

@[simp]
lemma lift_of {G : Type*} [AddCommGroup G] (f : VMonoid A →+ G) (x : VMonoid A) :
    lift f (of x) = f x :=
  congrFun (congrArg DFunLike.coe ((Algebra.GrothendieckAddGroup.lift (G := G)).left_inv f)) x

lemma classOf_zero (n : ℕ) : classOf (0 : Mat n A) isStarProjection_zero_mat = 0 := by
  rw [classOf, VMonoid.mk_zero_eq_zero, map_zero]

lemma classOf_diagSum {m n : ℕ} (p : Mat m A) (hp : IsStarProjection p)
    (q : Mat n A) (hq : IsStarProjection q) :
    classOf (diagSum p q) (isStarProjection_diagSum hp hq) = classOf p hp + classOf q hq := by
  rw [classOf, VMonoid.mk_diagSum, map_add, classOf, classOf]

lemma classOf_diagSum_zero_right {m : ℕ} (k : ℕ) (p : Mat m A) (hp : IsStarProjection p) :
    classOf (diagSum p (0 : Mat k A)) (isStarProjection_diagSum hp isStarProjection_zero_mat) =
      classOf p hp := by
  rw [classOf, VMonoid.mk_diagSum_zero_right, classOf]

lemma classOf_add_one_sub {n : ℕ} (p : Mat n A) (hp : IsStarProjection p) :
    classOf p hp + classOf (1 - p) (isStarProjection_one_sub hp) =
      classOf (1 : Mat n A) isStarProjection_one_mat := by
  rw [classOf, classOf, ← map_add, VMonoid.mk_add_one_sub, classOf]

/-- Functoriality `K₀(φ) : K0Unital A →+ K0Unital B` for a unital `⋆`-homomorphism `φ`. -/
noncomputable def map (φ : A →⋆ₐ[ℂ] B) : K0Unital A →+ K0Unital B :=
  lift (of.comp (VMonoid.map φ))

@[simp]
lemma map_of (φ : A →⋆ₐ[ℂ] B) (x : VMonoid A) :
    map φ (of x) = of (VMonoid.map φ x) :=
  lift_of _ x

@[simp]
lemma map_classOf (φ : A →⋆ₐ[ℂ] B) {n : ℕ} (p : Mat n A) (hp : IsStarProjection p) :
    map φ (classOf p hp) = classOf (mapMat n φ p) (isStarProjection_map (mapMat n φ) hp) :=
  map_of φ (VMonoid.mk p hp)

@[simp]
lemma map_id : map (StarAlgHom.id ℂ A) = AddMonoidHom.id (K0Unital A) := by
  apply lift.symm.injective
  ext x
  change map (StarAlgHom.id ℂ A) (of x) = of x
  rw [map_of, VMonoid.map_id]; rfl

lemma map_comp (ψ : B →⋆ₐ[ℂ] C) (φ : A →⋆ₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  apply lift.symm.injective
  ext x
  change map (ψ.comp φ) (of x) = map ψ (map φ (of x))
  rw [map_of, map_of, map_of, VMonoid.map_comp]; rfl

/-- Additive group isomorphism induced by a unital `⋆`-algebra isomorphism. -/
noncomputable def ofStarAlgEquiv (e : A ≃⋆ₐ[ℂ] B) : K0Unital A ≃+ K0Unital B :=
  AddMonoidHom.toAddEquiv (map e.toStarAlgHom) (map e.symm.toStarAlgHom)
    (by
      rw [← map_comp]
      have : e.symm.toStarAlgHom.comp e.toStarAlgHom = StarAlgHom.id ℂ A := by
        ext a; exact e.left_inv a
      rw [this, map_id])
    (by
      rw [← map_comp]
      have : e.toStarAlgHom.comp e.symm.toStarAlgHom = StarAlgHom.id ℂ B := by
        ext b; exact e.right_inv b
      rw [this, map_id])

/-- Every element of `K0Unital A` is `[p]_0 - [q]_0` for two projections `p, q` of the same
matrix size `n` (Rørdam Prop. 3.1.7(i)). -/
theorem exists_eq_classOf_sub (x : K0Unital A) :
    ∃ (n : ℕ) (p q : Mat n A) (hp : IsStarProjection p) (hq : IsStarProjection q),
      x = classOf p hp - classOf q hq := by
  induction x using AddLocalization.ind with
  | H ab =>
    obtain ⟨a, b⟩ := ab
    obtain ⟨⟨m, p, hp⟩, ha⟩ := Quotient.exists_rep a
    obtain ⟨⟨n, q, hq⟩, hb⟩ := Quotient.exists_rep b.1
    refine ⟨m + n, diagSum p (0 : Mat n A),
      castMat (Nat.add_comm n m) (diagSum q (0 : Mat m A)),
      isStarProjection_diagSum hp isStarProjection_zero_mat,
      isStarProjection_castMat (Nat.add_comm n m) (isStarProjection_diagSum hq isStarProjection_zero_mat), ?_⟩
    have hq_cast : classOf (castMat (Nat.add_comm n m) (diagSum q (0 : Mat m A)))
        (isStarProjection_castMat (Nat.add_comm n m) (isStarProjection_diagSum hq isStarProjection_zero_mat)) =
        classOf (diagSum q (0 : Mat m A)) (isStarProjection_diagSum hq isStarProjection_zero_mat) := by
      rw [classOf, classOf]
      congr 1
      exact Quotient.sound (projZeroEq_reindex (finCongr (Nat.add_comm n m))
        (isStarProjection_diagSum hq isStarProjection_zero_mat)).symm
    rw [classOf_diagSum_zero_right n p hp, hq_cast, classOf_diagSum_zero_right m q hq]
    have hx : (AddLocalization.mk a b : K0Unital A) = of a - of b.1 := by
      change AddLocalization.mk a b = AddLocalization.mk a 0 - AddLocalization.mk b.1 0
      rw [Algebra.GrothendieckAddGroup.mk_sub_mk]
      simp [add_zero, zero_add]
    rw [hx, ← ha, ← hb]
    rfl

/-- Stable equality criterion in `K0Unital A` (Rørdam Prop. 3.1.7(iii)):
`[p]_0 = [q]_0` iff there exists `k` with `p ⊕ 1_k ∼_0 q ⊕ 1_k`. -/
theorem classOf_eq_iff_exists_add_one {m n : ℕ} {p : Mat m A} {q : Mat n A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    classOf p hp = classOf q hq ↔
      ∃ k : ℕ, ProjZeroEq
        (projSum ⟨m, p, hp⟩ ⟨k, 1, isStarProjection_one_mat⟩)
        (projSum ⟨n, q, hq⟩ ⟨k, 1, isStarProjection_one_mat⟩) := by
  constructor
  · intro h
    have hloc : (AddLocalization.mk (VMonoid.mk p hp) 0 : K0Unital A) =
        AddLocalization.mk (VMonoid.mk q hq) 0 := h
    rw [AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists] at hloc
    obtain ⟨⟨r, _⟩, hr⟩ := hloc
    simp only at hr
    obtain ⟨⟨k, s, hs⟩, hrs⟩ := Quotient.exists_rep r
    refine ⟨k, ?_⟩
    have hadd : VMonoid.mk p hp + VMonoid.mk s hs + VMonoid.mk (1 - s) (isStarProjection_one_sub hs) =
        VMonoid.mk q hq + VMonoid.mk s hs + VMonoid.mk (1 - s) (isStarProjection_one_sub hs) := by
      have hr' : VMonoid.mk p hp + VMonoid.mk s hs = VMonoid.mk q hq + VMonoid.mk s hs := by
        have h1 : VMonoid.mk s hs = r := hrs
        rw [h1]
        simpa [add_comm] using hr
      exact congrArg (· + VMonoid.mk (1 - s) (isStarProjection_one_sub hs)) hr'
    rw [add_assoc, add_assoc, VMonoid.mk_add_one_sub] at hadd
    exact Quotient.exact hadd
  · rintro ⟨k, hk⟩
    have hadd : classOf p hp + classOf (1 : Mat k A) isStarProjection_one_mat =
        classOf q hq + classOf (1 : Mat k A) isStarProjection_one_mat := by
      rw [classOf, classOf, classOf, ← map_add, ← map_add]
      exact congrArg of (Quotient.sound hk)
    exact add_right_cancel hadd

end Basic

section HomotopyAndProducts

/-- Pointwise-continuous homotopy of unital `⋆`-homomorphisms. -/
def StarAlgHomHomotopic {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [TopologicalSpace B]
    (φ ψ : A →⋆ₐ[ℂ] B) : Prop :=
  ∃ H : unitInterval → A →⋆ₐ[ℂ] B,
    H 0 = φ ∧ H 1 = ψ ∧ ∀ a : A, Continuous fun t => H t a

/-- **Homotopy invariance of `K₀` for unital C*-algebras** (Rørdam Prop. 4.1.2):
if `φ, ψ : A →⋆ₐ[ℂ] B` are homotopic, then `K0Unital.map φ = K0Unital.map ψ`. -/
theorem map_eq_of_homotopic {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {φ ψ : A →⋆ₐ[ℂ] B} (h : StarAlgHomHomotopic φ ψ) :
    map φ = map ψ := by
  obtain ⟨H, h0, h1, hcont⟩ := h
  apply lift.symm.injective
  ext x
  refine Quotient.inductionOn x fun ⟨n, p, hp⟩ => ?_
  change map φ (classOf p hp) = map ψ (classOf p hp)
  rw [map_classOf, map_classOf, classOf, classOf]
  congr 1
  refine Quotient.sound (ProjZeroEq.of_projHomotopic _ _ ?_)
  refine ⟨{
    toFun := fun t => mapMat n (H t) p
    continuous_toFun := continuous_mapMat_eval H hcont p
    source' := by simp [h0]
    target' := by simp [h1] }, fun t => isStarProjection_map (mapMat n (H t)) hp⟩

/-- Pair projections `p ∈ Mat m A` and `q ∈ Mat n B` into `Mat (m + n) (A × B)`. -/
abbrev pairProj {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] (p : ProjInf A) (q : ProjInf B) : ProjInf (A × B) :=
  let p' : Mat (p.1 + q.1) A := diagSum p.2.1 0
  let q' : Mat (p.1 + q.1) B := diagSum 0 q.2.1
  let M : Mat (p.1 + q.1) (A × B) := fun i j => (p' i j, q' i j)
  have hp' := isStarProjection_diagSum p.2.2 (isStarProjection_zero_mat (A := A) (n := q.1))
  have hq' := isStarProjection_diagSum (isStarProjection_zero_mat (A := B) (n := p.1)) q.2.2
  ⟨p.1 + q.1, M,
    (isStarProjection_iff M).mpr ⟨show M * M = M by
      ext i j
      · have h := congrFun (congrFun hp'.isIdempotentElem.eq i) j
        rw [Matrix.mul_apply] at h ⊢
        simpa [M, Prod.fst_sum] using h
      · have h := congrFun (congrFun hq'.isIdempotentElem.eq i) j
        rw [Matrix.mul_apply] at h ⊢
        simpa [M, Prod.snd_sum] using h,
    show star M = M by
      ext i j
      · exact congrFun (congrFun hp'.isSelfAdjoint.star_eq i) j
      · exact congrFun (congrFun hq'.isSelfAdjoint.star_eq i) j⟩⟩

/-- `VMonoid` preserves finite products: `V(A × B) ≃+ V(A) × V(B)`. -/
def vMonoidProdEquiv (A B : Type*) [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] :
    VMonoid (A × B) ≃+ VMonoid A × VMonoid B :=
  let toF : VMonoid (A × B) →+ VMonoid A × VMonoid B :=
    (VMonoid.map (StarAlgHom.fst ℂ A B)).prod (VMonoid.map (StarAlgHom.snd ℂ A B))
  let invF : VMonoid A × VMonoid B →+ VMonoid (A × B) :=
    { toFun := fun pair =>
        Quotient.liftOn₂ pair.1 pair.2
          (fun p q => Quotient.mk (projZeroSetoid (A × B)) (pairProj p q))
          fun p₁ q₁ p₂ q₂ ⟨v, hv1, hv2⟩ ⟨w, hw1, hw2⟩ => by
            let uA : Matrix (Fin (p₂.1 + q₂.1)) (Fin (p₁.1 + q₁.1)) A :=
              rectDiagSum v (0 : Matrix (Fin q₂.1) (Fin q₁.1) A)
            let uB : Matrix (Fin (p₂.1 + q₂.1)) (Fin (p₁.1 + q₁.1)) B :=
              rectDiagSum (0 : Matrix (Fin p₂.1) (Fin p₁.1) B) w
            let u : Matrix (Fin (p₂.1 + q₂.1)) (Fin (p₁.1 + q₁.1)) (A × B) :=
              fun i j => (uA i j, uB i j)
            refine Quotient.sound ⟨u, ?_, ?_⟩
            · have hA : uAᴴ * uA = diagSum p₁.2.1 (0 : Mat q₁.1 A) := by
                simp only [uA, rectDiagSum_conjTranspose, rectDiagSum_mul, hv1,
                  Matrix.conjTranspose_zero, Matrix.mul_zero]; rfl
              have hB : uBᴴ * uB = diagSum (0 : Mat p₁.1 B) q₁.2.1 := by
                simp only [uB, rectDiagSum_conjTranspose, rectDiagSum_mul, hw1,
                  Matrix.conjTranspose_zero, Matrix.mul_zero]; rfl
              ext i j
              · have h := congrFun (congrFun hA i) j
                change (∑ x, star (u x i) * u x j).1 = diagSum p₁.2.1 (0 : Mat q₁.1 A) i j
                rw [Prod.fst_sum]
                simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, u,
                  Prod.fst_mul, Prod.fst_star] using h
              · have h := congrFun (congrFun hB i) j
                change (∑ x, star (u x i) * u x j).2 = diagSum (0 : Mat p₁.1 B) q₁.2.1 i j
                rw [Prod.snd_sum]
                simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, u,
                  Prod.snd_mul, Prod.snd_star] using h
            · have hA : uA * uAᴴ = diagSum p₂.2.1 (0 : Mat q₂.1 A) := by
                simp only [uA, rectDiagSum_conjTranspose, rectDiagSum_mul, hv2,
                  Matrix.conjTranspose_zero, Matrix.mul_zero]; rfl
              have hB : uB * uBᴴ = diagSum (0 : Mat p₂.1 B) q₂.2.1 := by
                simp only [uB, rectDiagSum_conjTranspose, rectDiagSum_mul, hw2,
                  Matrix.conjTranspose_zero, Matrix.mul_zero]; rfl
              ext i j
              · have h := congrFun (congrFun hA i) j
                change (∑ x, u i x * star (u j x)).1 = diagSum p₂.2.1 (0 : Mat q₂.1 A) i j
                rw [Prod.fst_sum]
                simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, u,
                  Prod.fst_mul, Prod.fst_star] using h
              · have h := congrFun (congrFun hB i) j
                change (∑ x, u i x * star (u j x)).2 = diagSum (0 : Mat p₂.1 B) q₂.2.1 i j
                rw [Prod.snd_sum]
                simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, u,
                  Prod.snd_mul, Prod.snd_star] using h
      map_zero' := Quotient.sound (projZeroEq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext
        (by ext i j <;> exact Fin.elim0 i)))))
      map_add' := fun x y => by
        rcases x with ⟨x₁, x₂⟩
        rcases y with ⟨y₁, y₂⟩
        refine Quotient.inductionOn₂ x₁ x₂ fun p₁ q₁ =>
          Quotient.inductionOn₂ y₁ y₂ fun p₂ q₂ => ?_
        let e : Fin ((p₁.1 + p₂.1) + (q₁.1 + q₂.1)) ≃ Fin ((p₁.1 + q₁.1) + (p₂.1 + q₂.1)) :=
          finSumFinEquiv.symm.trans <|
            ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
              (Equiv.sumSumSumComm _ _ _ _)).trans <|
              (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv
        change Quotient.mk (projZeroSetoid (A × B)) (pairProj (projSum p₁ p₂) (projSum q₁ q₂)) =
          Quotient.mk (projZeroSetoid (A × B)) (projSum (pairProj p₁ q₁) (pairProj p₂ q₂))
        refine Quotient.sound ((projZeroEq_reindex e
          (pairProj (projSum p₁ p₂) (projSum q₁ q₂)).2.2).trans (projZeroEq_of_eq ?_))
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        let f : (Fin p₁.1 ⊕ Fin q₁.1) ⊕ (Fin p₂.1 ⊕ Fin q₂.1) →
            Fin ((p₁.1 + q₁.1) + (p₂.1 + q₂.1)) :=
          fun s => finSumFinEquiv (Sum.map finSumFinEquiv finSumFinEquiv s)
        let g : (Fin p₁.1 ⊕ Fin q₁.1) ⊕ (Fin p₂.1 ⊕ Fin q₂.1) →
            Fin ((p₁.1 + p₂.1) + (q₁.1 + q₂.1))
          | Sum.inl (Sum.inl a) => finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl a)))
          | Sum.inl (Sum.inr c) => finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl c)))
          | Sum.inr (Sum.inl b) => finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr b)))
          | Sum.inr (Sum.inr d) => finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr d)))
        have he_fg : ∀ s, e.symm (f s) = g s := by
          rintro ((a | c) | (b | d)) <;> simp [e, f, g]
        have hsurj : Function.Surjective f :=
          finSumFinEquiv.surjective.comp (Sum.map_surjective.mpr
            ⟨finSumFinEquiv.surjective, finSumFinEquiv.surjective⟩)
        have hentry : ∀ si sj,
            (pairProj (projSum p₁ p₂) (projSum q₁ q₂)).2.1 (g si) (g sj) =
              (projSum (pairProj p₁ q₁) (pairProj p₂ q₂)).2.1 (f si) (f sj) := by
          rintro ((a | c) | (b | d)) ((a' | c') | (b' | d')) <;>
            simp [f, g, pairProj, diagSum, projSum, Matrix.reindex_apply, Matrix.fromBlocks,
              Matrix.zero_apply]
        ext i j
        · obtain ⟨si, rfl⟩ := hsurj i
          obtain ⟨sj, rfl⟩ := hsurj j
          change ((pairProj (projSum p₁ p₂) (projSum q₁ q₂)).2.1
            (e.symm (f si)) (e.symm (f sj))).1 = _
          rw [he_fg si, he_fg sj, hentry si sj]
        · obtain ⟨si, rfl⟩ := hsurj i
          obtain ⟨sj, rfl⟩ := hsurj j
          change ((pairProj (projSum p₁ p₂) (projSum q₁ q₂)).2.1
            (e.symm (f si)) (e.symm (f sj))).2 = _
          rw [he_fg si, he_fg sj, hentry si sj] }
  AddMonoidHom.toAddEquiv toF invF
    (by
      ext x
      refine Quotient.inductionOn x fun ⟨n, p, hp⟩ => ?_
      let pA : Mat n A := p.map Prod.fst
      let pB : Mat n B := p.map Prod.snd
      have hpA : IsStarProjection pA := isStarProjection_map (mapMat n (StarAlgHom.fst ℂ A B)) hp
      have hpB : IsStarProjection pB := isStarProjection_map (mapMat n (StarAlgHom.snd ℂ A B)) hp
      let v : Matrix (Fin n) (Fin (n + n)) (A × B) := fun i j =>
        match finSumFinEquiv.symm j with
        | Sum.inl j₁ => (pA i j₁, 0)
        | Sum.inr j₂ => (0, pB i j₂)
      refine Quotient.sound ⟨v, ?_, ?_⟩
      · ext i j
        · change (∑ x, star (v x i) * v x j).1 = diagSum pA (0 : Mat n A) i j
          rw [Prod.fst_sum]
          change ∑ x, star (v x i).1 * (v x j).1 = diagSum pA (0 : Mat n A) i j
          cases h1 : finSumFinEquiv.symm i with
          | inl i₁ =>
            cases h2 : finSumFinEquiv.symm j with
            | inl j₁ =>
              have h := congrFun (congrFun (proj_conjTranspose_mul hpA) i₁) j₁
              rw [Matrix.mul_apply] at h
              simpa [v, diagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
                Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁, h1, h2] using h
            | inr j₂ =>
              simp [v, diagSum, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]
          | inr i₂ =>
            cases h2 : finSumFinEquiv.symm j with
            | inl j₁ =>
              simp [v, diagSum, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]
            | inr j₂ =>
              simp [v, diagSum, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]
        · change (∑ x, star (v x i) * v x j).2 = diagSum (0 : Mat n B) pB i j
          rw [Prod.snd_sum]
          change ∑ x, star (v x i).2 * (v x j).2 = diagSum (0 : Mat n B) pB i j
          cases h1 : finSumFinEquiv.symm i with
          | inl i₁ =>
            cases h2 : finSumFinEquiv.symm j with
            | inl j₁ =>
              simp [v, diagSum, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]
            | inr j₂ =>
              simp [v, diagSum, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]
          | inr i₂ =>
            cases h2 : finSumFinEquiv.symm j with
            | inl j₁ =>
              simp [v, diagSum, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]
            | inr j₂ =>
              have h := congrFun (congrFun (proj_conjTranspose_mul hpB) i₂) j₂
              rw [Matrix.mul_apply] at h
              simpa [v, diagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
                Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₂₂, h1, h2] using h
      · have hL : ∀ x : Fin n,
            (finSumFinEquiv (m := n) (n := n)).symm (finSumFinEquiv (Sum.inl x)) = Sum.inl x :=
          fun x => Equiv.symm_apply_apply (finSumFinEquiv (m := n) (n := n)) (Sum.inl x)
        have hR : ∀ x : Fin n,
            (finSumFinEquiv (m := n) (n := n)).symm (finSumFinEquiv (Sum.inr x)) = Sum.inr x :=
          fun x => Equiv.symm_apply_apply (finSumFinEquiv (m := n) (n := n)) (Sum.inr x)
        ext i j
        · change (∑ x, v i x * star (v j x)).1 = pA i j
          rw [Prod.fst_sum]
          change ∑ x, (v i x).1 * star (v j x).1 = pA i j
          rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
          simp only [v, hL, hR]
          have h := congrFun (congrFun (proj_mul_conjTranspose hpA) i) j
          rw [Matrix.mul_apply] at h
          simpa only [Matrix.conjTranspose_apply, star_zero, mul_zero, Finset.sum_const_zero, add_zero] using h
        · change (∑ x, v i x * star (v j x)).2 = pB i j
          rw [Prod.snd_sum]
          change ∑ x, (v i x).2 * star (v j x).2 = pB i j
          rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
          simp only [v, hL, hR]
          have h := congrFun (congrFun (proj_mul_conjTranspose hpB) i) j
          rw [Matrix.mul_apply] at h
          simpa only [Matrix.conjTranspose_apply, zero_mul, Finset.sum_const_zero, zero_add] using h)
    (by
      apply AddMonoidHom.ext
      rintro ⟨x, y⟩
      obtain ⟨p, hp⟩ := Quotient.exists_rep x
      obtain ⟨q, hq⟩ := Quotient.exists_rep y
      rw [← hp, ← hq]
      apply Prod.ext
      · change VMonoid.mk (mapMat (p.1 + q.1) (StarAlgHom.fst ℂ A B) (pairProj p q).2.1) _ =
          VMonoid.mk p.2.1 p.2.2
        have hmap : mapMat (p.1 + q.1) (StarAlgHom.fst ℂ A B) (pairProj p q).2.1 =
            diagSum p.2.1 (0 : Mat q.1 A) := by ext i j; rfl
        simp only [hmap]
        exact VMonoid.mk_diagSum_zero_right q.1 p.2.2
      · change VMonoid.mk (mapMat (p.1 + q.1) (StarAlgHom.snd ℂ A B) (pairProj p q).2.1) _ =
          VMonoid.mk q.2.1 q.2.2
        exact Quotient.sound ((projZeroEq_add_comm ⟨p.1, 0, isStarProjection_zero_mat⟩ q).trans
          (projZeroEq_diagSum_zero_right p.1 q.2.2)))

/-- `K0Unital` preserves finite products: `K0Unital (A × B) ≃+ K0Unital A × K0Unital B`. -/
noncomputable def prodEquiv (A B : Type*) [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] :
    K0Unital (A × B) ≃+ K0Unital A × K0Unital B :=
  let e := vMonoidProdEquiv A B
  let toF : K0Unital (A × B) →+ K0Unital A × K0Unital B :=
    (map (StarAlgHom.fst ℂ A B)).prod (map (StarAlgHom.snd ℂ A B))
  let invA : K0Unital A →+ K0Unital (A × B) :=
    lift (of.comp (e.symm.toAddMonoidHom.comp (AddMonoidHom.inl (VMonoid A) (VMonoid B))))
  let invB : K0Unital B →+ K0Unital (A × B) :=
    lift (of.comp (e.symm.toAddMonoidHom.comp (AddMonoidHom.inr (VMonoid A) (VMonoid B))))
  let invF : K0Unital A × K0Unital B →+ K0Unital (A × B) := invA.coprod invB
  have he_apply : ∀ x : VMonoid (A × B),
      e x = (VMonoid.map (StarAlgHom.fst ℂ A B) x, VMonoid.map (StarAlgHom.snd ℂ A B) x) :=
    fun _ => rfl
  AddMonoidHom.toAddEquiv toF invF
    (by
      apply lift.symm.injective
      ext x
      change invA (map (StarAlgHom.fst ℂ A B) (of x)) +
             invB (map (StarAlgHom.snd ℂ A B) (of x)) = of x
      rw [map_of, map_of]
      simp only [invA, invB, lift_of, AddMonoidHom.comp_apply, AddMonoidHom.inl_apply,
        AddMonoidHom.inr_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, ← map_add]
      have h : (VMonoid.map (StarAlgHom.fst ℂ A B) x, (0 : VMonoid B)) +
          ((0 : VMonoid A), VMonoid.map (StarAlgHom.snd ℂ A B) x) = e x := by
        rw [he_apply]; apply Prod.ext <;> simp
      rw [h, e.symm_apply_apply])
    (by
      apply AddMonoidHom.ext
      rintro ⟨a, b⟩
      have ha : ∀ a : K0Unital A, toF (invA a) = (a, 0) := by
        intro a
        have hcomp : toF.comp invA = AddMonoidHom.inl (K0Unital A) (K0Unital B) := by
          apply lift.symm.injective
          ext x
          · change (toF (invA (of x))).1 = of x
            simp only [invA, lift_of, AddMonoidHom.comp_apply, AddMonoidHom.inl_apply,
              AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, toF,
              AddMonoidHom.prod_apply, map_of]
            have h1 : VMonoid.map (StarAlgHom.fst ℂ A B) (e.symm (x, 0)) = x := by
              have := congrArg Prod.fst (e.apply_symm_apply (x, 0))
              rwa [he_apply] at this
            rw [h1]
          · change (toF (invA (of x))).2 = 0
            simp only [invA, lift_of, AddMonoidHom.comp_apply, AddMonoidHom.inl_apply,
              AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, toF,
              AddMonoidHom.prod_apply, map_of]
            have h2 : VMonoid.map (StarAlgHom.snd ℂ A B) (e.symm (x, 0)) = 0 := by
              have := congrArg Prod.snd (e.apply_symm_apply (x, 0))
              rwa [he_apply] at this
            rw [h2, map_zero]
        exact congrFun (congrArg DFunLike.coe hcomp) a
      have hb : ∀ b : K0Unital B, toF (invB b) = (0, b) := by
        intro b
        have hcomp : toF.comp invB = AddMonoidHom.inr (K0Unital A) (K0Unital B) := by
          apply lift.symm.injective
          ext x
          · change (toF (invB (of x))).1 = 0
            simp only [invB, lift_of, AddMonoidHom.comp_apply, AddMonoidHom.inr_apply,
              AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, toF,
              AddMonoidHom.prod_apply, map_of]
            have h1 : VMonoid.map (StarAlgHom.fst ℂ A B) (e.symm (0, x)) = 0 := by
              have := congrArg Prod.fst (e.apply_symm_apply (0, x))
              rwa [he_apply] at this
            rw [h1, map_zero]
          · change (toF (invB (of x))).2 = of x
            simp only [invB, lift_of, AddMonoidHom.comp_apply, AddMonoidHom.inr_apply,
              AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, toF,
              AddMonoidHom.prod_apply, map_of]
            have h2 : VMonoid.map (StarAlgHom.snd ℂ A B) (e.symm (0, x)) = x := by
              have := congrArg Prod.snd (e.apply_symm_apply (0, x))
              rwa [he_apply] at this
            rw [h2]
        exact congrFun (congrArg DFunLike.coe hcomp) b
      change toF (invA a + invB b) = (a, b)
      rw [map_add, ha a, hb b]
      ext <;> simp)

end HomotopyAndProducts

end K0Unital

end TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory
