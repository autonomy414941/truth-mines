module

public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.K0

/-!
# The `K₁` group of a C*-algebra

Using the block-diagonal direct sums and Whitehead rotation paths from `MatrixBasic.lean` and
`Unitization ℂ A`, this file constructs:

* `UInf A := Σ n : ℕ, unitary (Mat n A)` and stabilized path-component equivalence `UOneEq`.
* `K1Unital A := Quotient (uOneSetoid A)` with its `AddCommGroup` structure (via the Whitehead
  lemma `whitehead_joined` and block-swap homotopy `unitaryDiagSum_comm_joined`).
* Product-to-sum identity `K1Unital.classOf_mul : classOf (u * v) = classOf u + classOf v`
  (via `unitaryDiagSum_mul_one_joined`).
* Functoriality `K1Unital.map`, `K1Unital.map_id`, `K1Unital.map_comp`, isomorphism
  `K1Unital.ofStarAlgEquiv`.
* **Homotopy invariance** `K1Unital.map_eq_of_homotopic`.
* **Finite products** `K1Unital.prodEquiv : K1Unital (A × B) ≃+ K1Unital A × K1Unital B`.
* General (possibly non-unital) `K1 A := K1Unital (Unitization ℂ A)` with `K1.map`,
  `K1.map_id`, `K1.map_comp`, `K1.ofNonUnitalStarAlgEquiv`, and **homotopy invariance**
  `K1.map_eq_of_homotopic`.

## References

* M. Rørdam, F. Larsen, N. J. Laustsen, *An Introduction to K-Theory for C*-Algebras*,
  Cambridge University Press, 2000, Ch. 8 (Definition 8.1.1, Lemmas 8.1.2, 8.1.5,
  Proposition 8.1.6).
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press, 1998,
  Ch. VIII.
* N. E. Wegge-Olsen, *K-Theory and C*-Algebras*, Oxford University Press, 1993, Ch. 7.
-/

@[expose] public section

open scoped Matrix

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

section UInf

variable {A B C : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B]
  [Ring C] [StarRing C] [Algebra ℂ C]

/-- The disjoint union `⋃_{n} U_n(A)` of unitary groups over matrix sizes. -/
abbrev UInf (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] : Type _ :=
  Σ n : ℕ, unitary (Mat n A)

omit [StarRing A] [Algebra ℂ A] in
private lemma diagSum_apply_if {m n : ℕ} (a : Mat m A) (b : Mat n A) (i j : Fin (m + n)) :
    diagSum a b i j =
      if hi : i.val < m then
        if hj : j.val < m then a ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if hj : j.val < m then 0
      else b ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩ := by
  by_cases hi : i.val < m
  · have hi' : i = Fin.castAdd n ⟨i.val, hi⟩ := Fin.ext rfl
    by_cases hj : j.val < m
    · have hj' : j = Fin.castAdd n ⟨j.val, hj⟩ := Fin.ext rfl
      rw [dite_eq_left hi, dite_eq_left hj]
      conv_lhs => rw [hi', hj']
      exact diagSum_apply_castAdd a b ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have hj' : j = Fin.natAdd m ⟨j.val - m, by omega⟩ :=
        Fin.ext (by change j.val = m + (j.val - m); omega)
      rw [dite_eq_left hi, dite_eq_right hj]
      conv_lhs => rw [hi', hj']
      exact diagSum_apply_castAdd_natAdd a b ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩
  · have hi' : i = Fin.natAdd m ⟨i.val - m, by omega⟩ :=
      Fin.ext (by change i.val = m + (i.val - m); omega)
    by_cases hj : j.val < m
    · have hj' : j = Fin.castAdd n ⟨j.val, hj⟩ := Fin.ext rfl
      rw [dite_eq_right hi, dite_eq_left hj]
      conv_lhs => rw [hi', hj']
      exact diagSum_apply_natAdd_castAdd a b ⟨i.val - m, by omega⟩ ⟨j.val, hj⟩
    · have hj' : j = Fin.natAdd m ⟨j.val - m, by omega⟩ :=
        Fin.ext (by change j.val = m + (j.val - m); omega)
      rw [dite_eq_right hi, dite_eq_right hj]
      conv_lhs => rw [hi', hj']
      exact diagSum_apply_natAdd a b ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩

lemma unitaryCast_apply {m n : ℕ} (h : m = n) (u : unitary (Mat m A)) (i j : Fin n) :
    (unitaryCast h u : Mat n A) i j = u.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := rfl

lemma unitaryCast_trans {m n k : ℕ} (h1 : m = n) (h2 : n = k) (u : unitary (Mat m A)) :
    unitaryCast h2 (unitaryCast h1 u) = unitaryCast (h1.trans h2) u := by
  apply Subtype.ext; ext i j; rfl

lemma unitaryCast_refl {m : ℕ} (u : unitary (Mat m A)) :
    unitaryCast rfl u = u := by
  apply Subtype.ext; ext i j; rfl

lemma unitaryCast_joined [TopologicalSpace A] {m n : ℕ} (h : m = n)
    {u v : unitary (Mat m A)} (hj : Joined u v) :
    Joined (unitaryCast h u) (unitaryCast h v) := by
  obtain ⟨γ⟩ := hj
  exact ⟨γ.map (continuous_unitaryCast h)⟩

omit [Algebra ℂ A] in
lemma unitaryDiagSum_joined [TopologicalSpace A] {m n : ℕ}
    {u₁ u₂ : unitary (Mat m A)} {v₁ v₂ : unitary (Mat n A)}
    (hu : Joined u₁ u₂) (hv : Joined v₁ v₂) :
    Joined (unitaryDiagSum u₁ v₁) (unitaryDiagSum u₂ v₂) := by
  obtain ⟨γ₁⟩ := hu
  obtain ⟨γ₂⟩ := hv
  exact ⟨{
    toFun := fun t => unitaryDiagSum (γ₁ t) (γ₂ t)
    continuous_toFun := continuous_unitaryDiagSum.comp (γ₁.continuous.prodMk γ₂.continuous)
    source' := by simp [γ₁.source, γ₂.source]
    target' := by simp [γ₁.target, γ₂.target] }⟩

lemma unitaryDiagSum_assoc {m n k : ℕ} (u : unitary (Mat m A)) (v : unitary (Mat n A))
    (w : unitary (Mat k A)) :
    unitaryDiagSum (unitaryDiagSum u v) w =
      unitaryCast (Nat.add_assoc m n k).symm (unitaryDiagSum u (unitaryDiagSum v w)) := by
  apply Subtype.ext; ext i j
  change diagSum (diagSum u.1 v.1) w.1 i j =
    diagSum u.1 (diagSum v.1 w.1) ((finCongr _).symm i) ((finCongr _).symm j)
  rw [diagSum_apply_if, diagSum_apply_if]
  dsimp only [finCongr_symm_apply]
  by_cases him : i.val < m
  · have himn : i.val < m + n := by omega
    by_cases hjm : j.val < m
    · have hjmn : j.val < m + n := by omega
      simp [him, hjm, himn, hjmn, diagSum_apply_if]
    · by_cases hjmn : j.val < m + n
      · simp [him, hjm, himn, hjmn, diagSum_apply_if]
      · have hj' : ¬ j.val - m < n := by omega
        simp [him, hjm, himn, hjmn]
  · by_cases himn : i.val < m + n
    · have hi' : i.val - m < n := by omega
      by_cases hjm : j.val < m
      · have hjmn : j.val < m + n := by omega
        simp [him, hjm, himn, hjmn, diagSum_apply_if]
      · by_cases hjmn : j.val < m + n
        · have hj' : j.val - m < n := by omega
          simp [him, hjm, himn, hjmn, hi', hj', diagSum_apply_if]
        · have hj' : ¬ j.val - m < n := by omega
          simp [him, hjm, himn, hjmn, hi', hj', diagSum_apply_if]
    · have hi' : ¬ i.val - m < n := by omega
      by_cases hjm : j.val < m
      · have hjmn : j.val < m + n := by omega
        simp [him, hjm, himn, hjmn]
      · by_cases hjmn : j.val < m + n
        · have hj' : j.val - m < n := by omega
          simp [him, hjm, himn, hjmn, hi', hj', diagSum_apply_if]
        · have hj' : ¬ j.val - m < n := by omega
          simp only [him, hjm, himn, hjmn, ↓reduceDIte, diagSum_apply_if, Fin.val_cast, hi', hj']
          exact congrArg₂ w.1 (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

lemma unitaryDiagSum_cast_right {m n₁ n₂ : ℕ} (h : n₁ = n₂)
    (u : unitary (Mat m A)) (v : unitary (Mat n₁ A)) :
    unitaryDiagSum u (unitaryCast h v) =
      unitaryCast (congrArg (m + ·) h) (unitaryDiagSum u v) := by
  subst h; simp only [unitaryCast_refl]

lemma unitaryDiagSum_cast_left {m₁ m₂ n : ℕ} (h : m₁ = m₂)
    (u : unitary (Mat m₁ A)) (v : unitary (Mat n A)) :
    unitaryDiagSum (unitaryCast h u) v =
      unitaryCast (congrArg (· + n) h) (unitaryDiagSum u v) := by
  subst h; simp only [unitaryCast_refl]

/-- Stabilization embedding `u ↦ u ⊕ 1_{k - m}` from `U_m(A)` to `U_k(A)` for `m ≤ k`. -/
def unitaryEmbedTo {m k : ℕ} (h : m ≤ k) : unitary (Mat m A) →* unitary (Mat k A) :=
  (unitaryCast (Nat.add_sub_of_le h)).toMonoidHom.comp (unitaryEmbed m (k - m))

lemma coe_unitaryEmbedTo_apply {m k : ℕ} (h : m ≤ k) (u : unitary (Mat m A)) (i j : Fin k) :
    (unitaryEmbedTo h u : Mat k A) i j =
      if hi : i.val < m then
        if hj : j.val < m then u.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if i = j then 1 else 0 := by
  change diagSum u.1 (1 : Mat (k - m) A)
    ((finCongr (Nat.add_sub_of_le h)).symm i) ((finCongr (Nat.add_sub_of_le h)).symm j) = _
  rw [diagSum_apply_if]
  have hi_v : ((finCongr (Nat.add_sub_of_le h)).symm i).val = i.val := rfl
  have hj_v : ((finCongr (Nat.add_sub_of_le h)).symm j).val = j.val := rfl
  simp only [hi_v, hj_v]
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · simp [hi, hj]
    · simp [hi, hj]
  · by_cases hj : j.val < m
    · have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp [hi, hj, hne]
    · have heq_iff : (⟨i.val - m, by omega⟩ : Fin (k - m)) = ⟨j.val - m, by omega⟩ ↔ i = j := by
        constructor
        · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro h; subst h; rfl
      by_cases hij : i = j <;> simp [hi, hj, hij, heq_iff, Matrix.one_apply]

lemma unitaryEmbedTo_refl {m : ℕ} (u : unitary (Mat m A)) :
    unitaryEmbedTo le_rfl u = u := by
  apply Subtype.ext; ext i j
  rw [coe_unitaryEmbedTo_apply]; simp [i.isLt, j.isLt]

lemma unitaryEmbedTo_trans {m n k : ℕ} (h1 : m ≤ n) (h2 : n ≤ k) (u : unitary (Mat m A)) :
    unitaryEmbedTo h2 (unitaryEmbedTo h1 u) = unitaryEmbedTo (h1.trans h2) u := by
  apply Subtype.ext; ext i j
  rw [coe_unitaryEmbedTo_apply, coe_unitaryEmbedTo_apply]
  by_cases him : i.val < m
  · have hin : i.val < n := lt_of_lt_of_le him h1
    by_cases hjm : j.val < m
    · have hjn : j.val < n := lt_of_lt_of_le hjm h1
      simp [him, hjm, hin, hjn, coe_unitaryEmbedTo_apply]
    · by_cases hjn : j.val < n
      · simp [him, hjm, hin, hjn, coe_unitaryEmbedTo_apply]
      · simp [him, hjm, hin, hjn]
  · by_cases hin : i.val < n
    · by_cases hjm : j.val < m
      · have hjn : j.val < n := lt_of_lt_of_le hjm h1
        simp [him, hin, hjn, coe_unitaryEmbedTo_apply, Fin.ext_iff]
      · by_cases hjn : j.val < n
        · have heq_iff : (⟨i.val, hin⟩ : Fin n) = ⟨j.val, hjn⟩ ↔ i = j := by
            simp [Fin.ext_iff]
          by_cases hij : i = j <;> simp [him, hin, hjn, hij, heq_iff, coe_unitaryEmbedTo_apply]
        · have hne : i ≠ j := fun h => hjn (h ▸ hin)
          simp [him, hin, hjn, hne]
    · by_cases hjm : j.val < m
      · have hne : i ≠ j := fun h => him (h ▸ hjm)
        simp [him, hin, hne]
      · by_cases hij : i = j
        · subst hij; simp [him, hin]
        · simp [him, hin, hij]

lemma unitaryEmbedTo_one {m k : ℕ} (h : m ≤ k) :
    unitaryEmbedTo (A := A) h 1 = 1 :=
  map_one _

lemma continuous_unitaryEmbedTo [TopologicalSpace A] {m k : ℕ} (h : m ≤ k) :
    Continuous (unitaryEmbedTo (A := A) h) :=
  (continuous_unitaryCast _).comp (continuous_unitaryEmbed m (k - m))

lemma unitaryEmbedTo_diagSum_eq_cast {m₁ m₂ k₁ k₂ : ℕ} (h1 : m₁ ≤ k₁) (h2 : m₂ ≤ k₂)
    (u : unitary (Mat m₁ A)) (v : unitary (Mat m₂ A)) :
    unitaryEmbedTo (Nat.add_le_add h1 h2) (unitaryDiagSum u v) =
      unitaryCast (by omega : ((m₁ + m₂) + (k₁ - m₁)) + (k₂ - m₂) = k₁ + k₂)
        (unitaryDiagSum (unitaryDiagSum (unitaryDiagSum u v) (1 : unitary (Mat (k₁ - m₁) A)))
          (1 : unitary (Mat (k₂ - m₂) A))) := by
  apply Subtype.ext; ext i j
  rw [coe_unitaryEmbedTo_apply, unitaryCast_apply]
  change _ = diagSum (diagSum (diagSum u.1 v.1) (1 : Mat (k₁ - m₁) A))
    (1 : Mat (k₂ - m₂) A) _ _
  rw [diagSum_apply_if]
  dsimp only
  by_cases hi : i.val < m₁ + m₂
  · have hi1 : i.val < (m₁ + m₂) + (k₁ - m₁) := by omega
    by_cases hj : j.val < m₁ + m₂
    · have hj1 : j.val < (m₁ + m₂) + (k₁ - m₁) := by omega
      simp [hi, hj, hi1, hj1, diagSum_apply_if]
    · have hne : i ≠ j := fun h => hj (h ▸ hi)
      by_cases hj1 : j.val < (m₁ + m₂) + (k₁ - m₁)
      · simp [hi, hj, hi1, hj1, diagSum_apply_if]
      · simp [hi, hj, hi1, hj1]
  · by_cases hi1 : i.val < (m₁ + m₂) + (k₁ - m₁)
    · by_cases hj : j.val < m₁ + m₂
      · have hj1 : j.val < (m₁ + m₂) + (k₁ - m₁) := by omega
        have hne : i ≠ j := fun h => hi (h ▸ hj)
        simp [hi, hj, hi1, hj1, diagSum_apply_if]
        exact fun h => absurd h hne
      · by_cases hj1 : j.val < (m₁ + m₂) + (k₁ - m₁)
        · have heq_iff : (⟨i.val - (m₁ + m₂), by omega⟩ : Fin (k₁ - m₁)) =
              ⟨j.val - (m₁ + m₂), by omega⟩ ↔ i = j := by
            constructor
            · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
            · intro h; subst h; rfl
          by_cases hij : i = j <;> simp [hi, hj, hi1, hj1, hij, heq_iff, diagSum_apply_if]
        · have hne : i ≠ j := fun h => hj1 (h ▸ hi1)
          simp [hi, hi1, hj1, hne]
    · by_cases hj : j.val < m₁ + m₂
      · have hj1 : j.val < (m₁ + m₂) + (k₁ - m₁) := by omega
        have hne : i ≠ j := fun h => hi1 (h ▸ hj1)
        simp [hi, hi1, hj1, hne]
      · by_cases hj1 : j.val < (m₁ + m₂) + (k₁ - m₁)
        · have hne : i ≠ j := fun h => hi1 (h ▸ hj1)
          simp [hi, hi1, hj1, hne]
        · have heq_iff : (⟨i.val - ((m₁ + m₂) + (k₁ - m₁)), by omega⟩ : Fin (k₂ - m₂)) =
              ⟨j.val - ((m₁ + m₂) + (k₁ - m₁)), by omega⟩ ↔ i = j := by
            constructor
            · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
            · intro h; subst h; rfl
          by_cases hij : i = j <;> simp [hi, hj, hi1, hj1, hij, heq_iff, Matrix.one_apply]

lemma unitaryDiagSum_embedTo_eq_cast {m₁ m₂ k₁ k₂ : ℕ} (h1 : m₁ ≤ k₁) (h2 : m₂ ≤ k₂)
    (u : unitary (Mat m₁ A)) (v : unitary (Mat m₂ A)) :
    unitaryDiagSum (unitaryEmbedTo h1 u) (unitaryEmbedTo h2 v) =
      unitaryCast (by omega : ((m₁ + (k₁ - m₁)) + m₂) + (k₂ - m₂) = k₁ + k₂)
        (unitaryDiagSum (unitaryDiagSum (unitaryDiagSum u (1 : unitary (Mat (k₁ - m₁) A))) v)
          (1 : unitary (Mat (k₂ - m₂) A))) := by
  have h1' : unitaryEmbedTo h1 u =
      unitaryCast (Nat.add_sub_of_le h1) (unitaryDiagSum u (1 : unitary (Mat (k₁ - m₁) A))) := rfl
  have h2' : unitaryEmbedTo h2 v =
      unitaryCast (Nat.add_sub_of_le h2) (unitaryDiagSum v (1 : unitary (Mat (k₂ - m₂) A))) := rfl
  rw [h1', h2', unitaryDiagSum_cast_left, unitaryDiagSum_cast_right, unitaryCast_trans]
  rw [unitaryDiagSum_assoc, unitaryCast_trans]
  apply Subtype.ext; ext i j
  rw [unitaryCast_apply, unitaryCast_apply]
  change diagSum u.1 (diagSum (1 : Mat (k₁ - m₁) A) (diagSum v.1 (1 : Mat (k₂ - m₂) A))) _ _ =
    diagSum (diagSum (diagSum u.1 (1 : Mat (k₁ - m₁) A)) v.1) (1 : Mat (k₂ - m₂) A) _ _
  have hcast := congrArg (fun w : unitary (Mat (((m₁ + (k₁ - m₁)) + m₂) + (k₂ - m₂)) A) =>
    w.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
    (unitaryDiagSum_assoc (unitaryDiagSum u (1 : unitary (Mat (k₁ - m₁) A))) v (1 : unitary (Mat (k₂ - m₂) A)))
  have hcast2 := congrArg (fun w : unitary (Mat ((m₁ + (k₁ - m₁)) + (m₂ + (k₂ - m₂))) A) =>
    w.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
    (unitaryDiagSum_assoc u (1 : unitary (Mat (k₁ - m₁) A)) (unitaryDiagSum v (1 : unitary (Mat (k₂ - m₂) A))))
  exact hcast2.symm.trans hcast.symm

/-- Signed permutation index for swapping blocks of sizes `m` and `n`. -/
private def shiftPerm (m n : ℕ) (i : Fin (m + n)) : Fin (m + n) :=
  if h : i.val < n then ⟨m + i.val, by omega⟩ else ⟨i.val - n, by omega⟩

/-- Sign factor for swapping blocks of sizes `m` and `n` while keeping determinant `+1`. -/
private def shiftSign (m n : ℕ) (i : Fin (m + n)) : ℂ :=
  if i.val < n then (-1 : ℂ) ^ m else 1

private lemma shiftPerm_bijective (m n : ℕ) : Function.Bijective (shiftPerm m n) := by
  let inv : Fin (m + n) → Fin (m + n) := fun j =>
    if h : j.val < m then ⟨j.val + n, by omega⟩ else ⟨j.val - m, by omega⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun i => ?_, fun j => ?_⟩
  · apply Fin.ext
    by_cases h : i.val < n
    · have hnm : ¬ m + i.val < m := by omega
      simp [shiftPerm, inv, h, hnm]
    · have hlm : i.val - n < m := by omega
      simp [shiftPerm, inv, h, hlm]; omega
  · apply Fin.ext
    by_cases h : j.val < m
    · have hnn : ¬ j.val + n < n := by omega
      simp [shiftPerm, inv, h, hnn]
    · have hln : j.val - m < n := by omega
      simp [shiftPerm, inv, h, hln]; omega

private lemma shiftSign_star (m n : ℕ) (i : Fin (m + n)) :
    star (shiftSign m n i) = shiftSign m n i := by
  unfold shiftSign
  split_ifs <;> simp

private lemma shiftSign_mul_self (m n : ℕ) (i : Fin (m + n)) :
    shiftSign m n i * shiftSign m n i = 1 := by
  unfold shiftSign
  split_ifs
  · rw [← pow_add, ← two_mul, pow_mul]; norm_num
  · simp

private lemma shiftSign_eq_of_lt (m n : ℕ) {i j : Fin (m + n)} (hi : i.val < n) (hj : j.val < n) :
    shiftSign m n i * star (shiftSign m n j) = 1 := by
  rw [shiftSign_star]; simp [shiftSign, hi, hj, ← pow_add, ← two_mul, pow_mul]

omit [Algebra ℂ A] in
private lemma unitary_joined_mul [TopologicalSpace A] [IsTopologicalRing A] {n : ℕ}
    {u₁ u₂ v₁ v₂ : unitary (Mat n A)} (hu : Joined u₁ u₂) (hv : Joined v₁ v₂) :
    Joined (u₁ * v₁) (u₂ * v₂) := by
  obtain ⟨γ₁⟩ := hu
  obtain ⟨γ₂⟩ := hv
  have hcont : Continuous (fun t : unitInterval => (γ₁ t * γ₂ t : Mat n A)) :=
    continuous_pi fun i => continuous_pi fun j => by
      simp_rw [Matrix.mul_apply]
      exact continuous_finsetSum Finset.univ fun x _ =>
        ((continuous_apply x).comp ((continuous_apply i).comp γ₁.continuous.subtype_val)).mul
        ((continuous_apply j).comp ((continuous_apply x).comp γ₂.continuous.subtype_val))
  exact ⟨{
    toFun := fun t => γ₁ t * γ₂ t
    continuous_toFun := hcont.subtype_mk _
    source' := by simp [γ₁.source, γ₂.source]
    target' := by simp [γ₁.target, γ₂.target] }⟩

private def monomialMat (n : ℕ) (π : Fin n → Fin n) (c : Fin n → ℂ) : Mat n A :=
  fun i j => if j = π i then c i • (1 : A) else 0

private lemma monomialMat_mul [StarModule ℂ A] {n : ℕ}
    (π₁ π₂ : Fin n → Fin n) (c₁ c₂ : Fin n → ℂ) :
    monomialMat (A := A) n π₁ c₁ * monomialMat n π₂ c₂ =
      monomialMat n (π₂ ∘ π₁) (fun i => c₁ i * c₂ (π₁ i)) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single (π₁ i)]
  · simp [monomialMat, Function.comp_apply, smul_smul, mul_comm]
  · intro x hx
    simp [monomialMat, hx]

private lemma monomialMat_mem_unitary [StarModule ℂ A] {n : ℕ}
    (π : Fin n → Fin n) (c : Fin n → ℂ)
    (hπ : Function.Bijective π) (hc : ∀ i, c i * star (c i) = 1) :
    monomialMat (A := A) n π c ∈ unitary (Mat n A) := by
  rw [Unitary.mem_iff]
  constructor
  · ext i j
    rw [Matrix.mul_apply]
    change ∑ x, star (monomialMat (A := A) n π c x i) * monomialMat n π c x j =
      (1 : Mat n A) i j
    obtain ⟨x₀, hx₀⟩ := hπ.surjective i
    rw [Fintype.sum_eq_single x₀]
    · simp only [monomialMat, hx₀, ↓reduceIte, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, star_smul, star_one, smul_mul_smul_comm, mul_one, mul_comm, hc x₀,
          one_smul, ite_eq_left rfl]
      · simp [hij, Ne.symm hij]
    · intro x hx
      have hix : i ≠ π x := fun h => hx (hπ.injective (h.symm.trans hx₀.symm))
      simp [monomialMat, hix]
  · ext i j
    rw [Matrix.mul_apply]
    change ∑ x, monomialMat (A := A) n π c i x * star (monomialMat n π c j x) =
      (1 : Mat n A) i j
    rw [Fintype.sum_eq_single (π i)]
    · simp only [monomialMat, ↓reduceIte, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, star_smul, star_one, smul_mul_smul_comm, mul_one, hc i, one_smul,
          ite_eq_left rfl]
      · have hne : π i ≠ π j := fun h => hij (hπ.injective h)
        simp [hne, hij]
    · intro x hx
      simp [monomialMat, hx]

/-- Signed block-swap unitary moving block `m` past block `n`, with determinant `+1`. -/
private def shiftSwap [StarModule ℂ A] (m n : ℕ) : unitary (Mat (m + n) A) :=
  ⟨monomialMat (m + n) (shiftPerm m n) (shiftSign m n),
    monomialMat_mem_unitary _ _ (shiftPerm_bijective m n) (fun i => by
      rw [shiftSign_star, shiftSign_mul_self])⟩

private lemma shiftSwap_zero_right [StarModule ℂ A] (m : ℕ) :
    shiftSwap (A := A) m 0 = 1 := by
  apply Subtype.ext; ext i j
  change monomialMat (m + 0) (shiftPerm m 0) (shiftSign m 0) i j = (1 : Mat (m + 0) A) i j
  have hi : ¬ i.val < 0 := Nat.not_lt_zero _
  have hp : shiftPerm m 0 i = i := Fin.ext (by simp [shiftPerm, hi])
  have hs : shiftSign m 0 i = 1 := by simp [shiftSign, hi]
  simp [monomialMat, hp, hs, Matrix.one_apply, eq_comm]

private lemma shiftSwap_zero_left [StarModule ℂ A] (n : ℕ) :
    shiftSwap (A := A) 0 n = 1 := by
  apply Subtype.ext; ext i j
  change monomialMat (0 + n) (shiftPerm 0 n) (shiftSign 0 n) i j = (1 : Mat (0 + n) A) i j
  have hi : i.val < n := by omega
  have hp : shiftPerm 0 n i = i := Fin.ext (by simp [shiftPerm, hi])
  have hs : shiftSign 0 n i = 1 := by simp [shiftSign, hi]
  simp [monomialMat, hp, hs, Matrix.one_apply, eq_comm]

private lemma adjSwap_apply [StarModule ℂ A] (m : ℕ) (i j : Fin ((0 + (1 + 1)) + m)) :
    (unitaryDiagSum (unitaryDiagSum (1 : unitary (Mat 0 A)) (rotPath (A := A) 1 1))
      (1 : unitary (Mat m A)) : Mat ((0 + (1 + 1)) + m) A) i j =
    monomialMat ((0 + (1 + 1)) + m)
      (fun k => if k.val = 0 then ⟨1, by omega⟩ else if k.val = 1 then ⟨0, by omega⟩ else k)
      (fun k => if k.val = 0 then (-1 : ℂ) else 1) i j := by
  change diagSum (diagSum (1 : Mat 0 A) (rotPath (A := A) 1 1 : Mat (1 + 1) A)) (1 : Mat m A) i j = _
  rw [diagSum_apply_if]
  have hrot : ∀ a b : Fin (1 + 1),
      (rotPath (A := A) 1 1 : Mat (1 + 1) A) a b =
        if a.val = 0 ∧ b.val = 1 then (-1 : ℂ) • (1 : A)
        else if a.val = 1 ∧ b.val = 0 then (1 : A) else 0 := fun a b => by
    change rotMat (A := A) 1 (Real.pi / 2 * 1) a b = _
    rw [mul_one]
    unfold rotMat
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul]
    fin_cases a <;> fin_cases b <;> simp [finSumFinEquiv, Fin.addCases]
  by_cases hi2 : i.val < 2
  · have hi' : i.val < 0 + (1 + 1) := by omega
    by_cases hj2 : j.val < 2
    · have hj' : j.val < 0 + (1 + 1) := by omega
      simp only [hi', hj', ↓reduceDIte]
      rw [diagSum_apply_if]
      simp only [Nat.not_lt_zero, ↓reduceDIte, hrot]
      by_cases hi0 : i.val = 0
      · by_cases hj1 : j.val = 1
        · simp [monomialMat, hi0, hj1, Fin.ext_iff]
        · have : j.val = 0 := by omega
          simp [monomialMat, hi0, this, Fin.ext_iff]
      · have hi1 : i.val = 1 := by omega
        by_cases hj0 : j.val = 0
        · simp [monomialMat, hi1, hj0, Fin.ext_iff]
        · have : j.val = 1 := by omega
          simp [monomialMat, hi1, this, Fin.ext_iff]
    · have hj' : ¬ j.val < 0 + (1 + 1) := by omega
      have hne : j ≠ (if i.val = 0 then ⟨1, by omega⟩ else if i.val = 1 then ⟨0, by omega⟩ else i) := by
        intro h; have hv := congrArg Fin.val h
        split_ifs at hv <;> (dsimp at hv; omega)
      simp only [hi', hj', ↓reduceDIte, monomialMat, ite_eq_right hne]
  · have hi' : ¬ i.val < 0 + (1 + 1) := by omega
    have hi0 : i.val ≠ 0 := by omega
    have hi1 : i.val ≠ 1 := by omega
    by_cases hj2 : j.val < 2
    · have hj' : j.val < 0 + (1 + 1) := by omega
      have hne : j ≠ i := fun h => by subst h; exact hi2 hj2
      simp only [hi', hj', ↓reduceDIte, monomialMat, hi0, hi1, ↓reduceIte, ite_eq_right hne]
    · have hj' : ¬ j.val < 0 + (1 + 1) := by omega
      simp only [hi', hj', ↓reduceDIte, monomialMat, hi0, hi1, ↓reduceIte, one_smul, Matrix.one_apply]
      have : (⟨i.val - (0 + (1 + 1)), by omega⟩ : Fin m) = ⟨j.val - (0 + (1 + 1)), by omega⟩ ↔
          j = i := by
        constructor
        · intro h; apply Fin.ext; have := congrArg Fin.val h; simp only at this; omega
        · intro h; subst h; rfl
      by_cases hji : j = i <;> simp [hji, this]

private lemma shiftSwap_one_joined_one [TopologicalSpace A] [IsTopologicalRing A]
    [ContinuousStar A] [ContinuousSMul ℂ A] [StarModule ℂ A] (m : ℕ) :
    Joined (1 : unitary (Mat (m + 1) A)) (shiftSwap (A := A) m 1) := by
  induction m with
  | zero => rw [shiftSwap_zero_left]
  | succ m ih =>
    let adj : unitary (Mat ((m + 1) + 1) A) :=
      unitaryCast (by omega : (0 + (1 + 1)) + m = (m + 1) + 1)
        (unitaryDiagSum (unitaryDiagSum (1 : unitary (Mat 0 A)) (rotPath (A := A) 1 1))
          (1 : unitary (Mat m A)))
    let rhs : unitary (Mat ((m + 1) + 1) A) :=
      unitaryCast (by omega : 1 + (m + 1) = (m + 1) + 1)
        (unitaryDiagSum (1 : unitary (Mat 1 A)) (shiftSwap (A := A) m 1))
    have hadj : Joined 1 adj := by
      have hrot : Joined (1 : unitary (Mat (1 + 1) A)) (rotPath (A := A) 1 1) :=
        ⟨{ toFun := rotPath 1, continuous_toFun := continuous_rotPath 1,
           source' := rotPath_zero 1, target' := rfl }⟩
      have h := unitaryCast_joined (by omega : (0 + (1 + 1)) + m = (m + 1) + 1)
        (unitaryDiagSum_joined (unitaryDiagSum_joined (Joined.refl (1 : unitary (Mat 0 A))) hrot) (Joined.refl (1 : unitary (Mat m A))))
      rwa [unitaryDiagSum_one, unitaryDiagSum_one, map_one] at h
    have hrhs : Joined 1 rhs := by
      have h := unitaryCast_joined (by omega : 1 + (m + 1) = (m + 1) + 1)
        (unitaryDiagSum_joined (Joined.refl (1 : unitary (Mat 1 A))) ih)
      rwa [unitaryDiagSum_one, map_one] at h
    have hmul : adj * rhs = shiftSwap (A := A) (m + 1) 1 := by
      have hA : (adj : Mat ((m + 1) + 1) A) =
          monomialMat ((m + 1) + 1)
            (fun k => if k.val = 0 then ⟨1, by omega⟩ else if k.val = 1 then ⟨0, by omega⟩ else k)
            (fun k => if k.val = 0 then (-1 : ℂ) else 1) := by
        ext i j
        rw [unitaryCast_apply, adjSwap_apply]
        simp only [monomialMat, Fin.ext_iff]
        split_ifs <;> simp_all
      have hB : (rhs : Mat ((m + 1) + 1) A) =
          monomialMat ((m + 1) + 1)
            (fun k => if k.val = 0 then ⟨0, by omega⟩
              else if k.val = 1 then ⟨m + 1, by omega⟩
              else ⟨k.val - 1, by omega⟩)
            (fun k => if k.val = 1 then (-1 : ℂ) ^ m else 1) := by
        ext i j
        rw [unitaryCast_apply]
        change diagSum (1 : Mat 1 A) (shiftSwap (A := A) m 1).1 _ _ = _
        rw [diagSum_apply_if]
        by_cases hi0 : i.val = 0
        · have hi' : i.val < 1 := by omega
          by_cases hj0 : j.val = 0
          · simp [hi0, hj0, monomialMat, Matrix.one_apply, Fin.ext_iff]
          · have hj' : ¬ j.val < 1 := by omega
            simp [hi0, hj0, monomialMat, Fin.ext_iff]
        · have hi' : ¬ i.val < 1 := by omega
          by_cases hj0 : j.val = 0
          · have hj' : j.val < 1 := by omega
            have hne : j ≠ (if i.val = 0 then ⟨0, by omega⟩ else if i.val = 1 then ⟨m + 1, by omega⟩ else ⟨i.val - 1, by omega⟩) := by
              intro h; have hv := congrArg Fin.val h
              simp only [hi0, ↓reduceIte] at hv
              split_ifs at hv <;> (dsimp at hv; omega)
            simp only [hi', hj', ↓reduceDIte, monomialMat, ite_eq_right hne]
          · have hj' : ¬ j.val < 1 := by omega
            simp only [hi', hj', ↓reduceDIte, shiftSwap, monomialMat, shiftPerm, shiftSign,
              hi0, ↓reduceIte, Fin.ext_iff]
            by_cases hi1 : i.val = 1
            · simp only [hi1, show 1 - 1 < 1 by omega, ↓reduceDIte, ↓reduceIte]
              have hval : j.val - 1 = m + 0 ↔ j.val = m + 1 := by omega
              by_cases hj1 : j.val = m + 1 <;> simp [hj1, show j.val - 1 = m ↔ j.val = m + 1 by omega]
            · have hge : ¬ i.val - 1 < 1 := by omega
              simp only [hi1, hge, ↓reduceDIte, ↓reduceIte]
              have hval : j.val - 1 = i.val - 1 - 1 ↔ j.val = i.val - 1 := by omega
              by_cases hje : j.val = i.val - 1 <;> simp [hje, hval]
      apply Subtype.ext
      change (adj : Mat ((m + 1) + 1) A) * (rhs : Mat ((m + 1) + 1) A) =
        monomialMat ((m + 1) + 1) (shiftPerm (m + 1) 1) (shiftSign (m + 1) 1)
      rw [hA, hB, monomialMat_mul]
      ext i j
      simp only [monomialMat, Function.comp_apply, shiftPerm, shiftSign, Fin.ext_iff]
      by_cases hi0 : i.val = 0
      · simp [hi0, pow_succ']
      · by_cases hi1 : i.val = 1
        · simp [hi1]
        · have hge : ¬ i.val < 1 := by omega
          simp [hi0, hi1, hge]
    rw [← hmul]
    simpa only [one_mul] using unitary_joined_mul hadj hrhs

private lemma shiftSwap_joined_one [TopologicalSpace A] [IsTopologicalRing A]
    [ContinuousStar A] [ContinuousSMul ℂ A] [StarModule ℂ A] (m n : ℕ) :
    Joined (1 : unitary (Mat (m + n) A)) (shiftSwap (A := A) m n) := by
  induction n with
  | zero => rw [shiftSwap_zero_right]
  | succ n ih =>
    let lhs : unitary (Mat (m + (n + 1)) A) :=
      unitaryCast (by omega : n + (m + 1) = m + (n + 1))
        (unitaryDiagSum (1 : unitary (Mat n A)) (shiftSwap (A := A) m 1))
    let rhs : unitary (Mat (m + (n + 1)) A) :=
      unitaryCast (by omega : (m + n) + 1 = m + (n + 1))
        (unitaryDiagSum (shiftSwap (A := A) m n) (1 : unitary (Mat 1 A)))
    have hlhs : Joined 1 lhs := by
      have h := unitaryCast_joined (by omega : n + (m + 1) = m + (n + 1))
        (unitaryDiagSum_joined (Joined.refl (1 : unitary (Mat n A)))
          (shiftSwap_one_joined_one (A := A) m))
      rwa [unitaryDiagSum_one, map_one] at h
    have hrhs : Joined 1 rhs := by
      have h := unitaryCast_joined (by omega : (m + n) + 1 = m + (n + 1))
        (unitaryDiagSum_joined ih (Joined.refl (1 : unitary (Mat 1 A))))
      rwa [unitaryDiagSum_one, map_one] at h
    have hmul : lhs * rhs = shiftSwap (A := A) m (n + 1) := by
      have hL : (lhs : Mat (m + (n + 1)) A) =
          monomialMat (m + (n + 1))
            (fun k => if k.val < n then k
              else if k.val = n then ⟨m + n, by omega⟩
              else ⟨k.val - 1, by omega⟩)
            (fun k => if k.val = n then (-1 : ℂ) ^ m else 1) := by
        ext i j
        rw [unitaryCast_apply]
        change diagSum (1 : Mat n A) (shiftSwap (A := A) m 1).1 _ _ = _
        rw [diagSum_apply_if]
        by_cases hin : i.val < n
        · have hine : i.val ≠ n := by omega
          by_cases hjn : j.val < n
          · simp [hin, hjn, hine, monomialMat, Matrix.one_apply, Fin.ext_iff, eq_comm]
          · simp [hin, hjn, hine, monomialMat, Fin.ext_iff]
            omega
        · by_cases hjn : j.val < n
          · simp only [hin, hjn, ↓reduceDIte, monomialMat, Fin.ext_iff]
            split_ifs <;> simp_all; try omega
          · simp only [hin, hjn, ↓reduceDIte, shiftSwap, monomialMat, shiftPerm, shiftSign,
              Fin.ext_iff]
            by_cases hie : i.val = n
            · simp only [hie, show n - n < 1 by omega, ↓reduceDIte, ↓reduceIte]
              by_cases hjm : j.val = m + n
              · simp [hjm]
              · have hne : j.val - n ≠ m := by omega
                simp [hjm, hne]
            · have hgt : ¬ i.val - n < 1 := by omega
              simp only [hie, hgt, ↓reduceDIte, ↓reduceIte]
              have hval : j.val - n = i.val - n - 1 ↔ j.val = i.val - 1 := by omega
              by_cases hje : j.val = i.val - 1
              · simp [hje, show i.val - 1 - n = i.val - n - 1 by omega]
              · simp [hje, hval]
      have hR : (rhs : Mat (m + (n + 1)) A) =
          monomialMat (m + (n + 1))
            (fun k => if h1 : k.val < n then ⟨m + k.val, by omega⟩
              else if h2 : k.val < m + n then ⟨k.val - n, by omega⟩
              else k)
            (fun k => if k.val < n then (-1 : ℂ) ^ m else 1) := by
        ext i j
        rw [unitaryCast_apply]
        change diagSum (shiftSwap (A := A) m n).1 (1 : Mat 1 A) _ _ = _
        rw [diagSum_apply_if]
        by_cases himn : i.val < m + n
        · by_cases hjmn : j.val < m + n
          · simp only [himn, hjmn, ↓reduceDIte, shiftSwap, monomialMat, shiftPerm, shiftSign,
              Fin.ext_iff]
            split_ifs <;> simp_all
          · simp only [himn, hjmn, ↓reduceDIte, monomialMat, Fin.ext_iff]
            split_ifs <;> simp_all; try omega
        · by_cases hjmn : j.val < m + n
          · have hni : ¬ i.val < n := by omega
            have hne : j.val ≠ i.val := by omega
            simp only [himn, hjmn, ↓reduceDIte, monomialMat, hni, ↓reduceIte, Fin.ext_iff, hne]
          · have hnj : ¬ j.val < n := by omega
            have heq : i.val = j.val := by omega
            simp [hjmn, monomialMat, hnj, Matrix.one_apply, Fin.ext_iff, heq]
      apply Subtype.ext
      change (lhs : Mat (m + (n + 1)) A) * (rhs : Mat (m + (n + 1)) A) =
        monomialMat (m + (n + 1)) (shiftPerm m (n + 1)) (shiftSign m (n + 1))
      rw [hL, hR, monomialMat_mul]
      ext i j
      simp only [monomialMat, Function.comp_apply, shiftPerm, shiftSign, Fin.ext_iff]
      by_cases hin : i.val < n
      · have hlt : i.val < n + 1 := by omega
        have hne : i.val ≠ n := by omega
        simp [hin, hlt, hne]
      · by_cases hie : i.val = n
        · have hlt : i.val < n + 1 := by omega
          have hnm : ¬ m + n < n := by omega
          have hmn : ¬ m + n < m + n := Nat.lt_irrefl _
          simp [hie, hnm]
        · have hge : ¬ i.val < n + 1 := by omega
          have h1 : ¬ i.val - 1 < n := by omega
          have h2 : i.val - 1 < m + n := by omega
          have hsub : i.val - (n + 1) = i.val - 1 - n := by omega
          simp [hin, hie, hge, h1, h2, hsub]
    rw [← hmul]
    simpa only [one_mul] using unitary_joined_mul hlhs hrhs

/-- General block-swap homotopy: `u ⊕ v` is joined to `v ⊕ u` in `unitary (Mat (n + m) A)`
for arbitrary sizes `m, n : ℕ`. -/
lemma unitaryDiagSum_comm_joined_gen [TopologicalSpace A] [IsTopologicalRing A]
    [ContinuousStar A] [ContinuousSMul ℂ A] [StarModule ℂ A] {m n : ℕ}
    (u : unitary (Mat m A)) (v : unitary (Mat n A)) :
    Joined (unitaryCast (Nat.add_comm m n) (unitaryDiagSum u v)) (unitaryDiagSum v u) := by
  have hconj : unitaryCast (Nat.add_comm m n)
      (shiftSwap (A := A) m n * unitaryDiagSum u v * star (shiftSwap (A := A) m n)) =
      unitaryDiagSum v u := by
    apply Subtype.ext; ext i j
    rw [unitaryCast_apply]
    let S : Mat (m + n) A := monomialMat (m + n) (shiftPerm m n) (shiftSign m n)
    change (S * diagSum u.1 v.1 * star S) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = diagSum v.1 u.1 i j
    let i' : Fin (m + n) := ⟨i.val, by omega⟩
    let j' : Fin (m + n) := ⟨j.val, by omega⟩
    rw [Matrix.mul_apply, Fintype.sum_eq_single (shiftPerm m n j')]
    · rw [Matrix.mul_apply, Fintype.sum_eq_single (shiftPerm m n i')]
      · change S i' (shiftPerm m n i') *
          diagSum u.1 v.1 (shiftPerm m n i') (shiftPerm m n j') *
          star (S j' (shiftPerm m n j')) =
          diagSum v.1 u.1 i j
        simp only [S, monomialMat, ↓reduceIte, star_smul, star_one, smul_mul_assoc, one_mul,
          mul_smul_comm, mul_one, smul_smul]
        rw [diagSum_apply_if, diagSum_apply_if]
        by_cases hi : i.val < n
        · by_cases hj : j.val < n
          · have hpi : (shiftPerm m n i').val = m + i.val := by simp [shiftPerm, i', hi]
            have hpj : (shiftPerm m n j').val = m + j.val := by simp [shiftPerm, j', hj]
            have hs : shiftSign m n i' * star (shiftSign m n j') = 1 :=
              shiftSign_eq_of_lt m n (by simpa [i'] using hi) (by simpa [j'] using hj)
            have hnm_i : ¬ (shiftPerm m n i').val < m := by omega
            have hnm_j : ¬ (shiftPerm m n j').val < m := by omega
            simp only [hi, hj, hnm_i, hnm_j, ↓reduceDIte]
            have hsub_i : (⟨(shiftPerm m n i').val - m, by omega⟩ : Fin n) = ⟨i.val, hi⟩ :=
              Fin.ext (by dsimp; omega)
            have hsub_j : (⟨(shiftPerm m n j').val - m, by omega⟩ : Fin n) = ⟨j.val, hj⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hsub_i, hsub_j, mul_comm, hs, one_smul]
          · have hpi : ¬ (shiftPerm m n i').val < m := by simp [shiftPerm, i', hi]
            have hpj : (shiftPerm m n j').val < m := by simp [shiftPerm, j', hj]; omega
            simp [hi, hj, hpi, hpj]
        · by_cases hj : j.val < n
          · have hpi : (shiftPerm m n i').val < m := by simp [shiftPerm, i', hi]; omega
            have hpj : ¬ (shiftPerm m n j').val < m := by simp [shiftPerm, j', hj]
            simp [hi, hj, hpi, hpj]
          · have hpi : (shiftPerm m n i').val = i.val - n := by simp [shiftPerm, i', hi]
            have hpj : (shiftPerm m n j').val = j.val - n := by simp [shiftPerm, j', hj]
            have hpmi : (shiftPerm m n i').val < m := by rw [hpi]; omega
            have hpmj : (shiftPerm m n j').val < m := by rw [hpj]; omega
            have hsi : shiftSign m n i' = 1 := by simp [shiftSign, i', hi]
            have hsj : shiftSign m n j' = 1 := by simp [shiftSign, j', hj]
            simp only [hi, hj, hpmi, hpmj, hsi, hsj, ↓reduceDIte, star_one, mul_one, one_smul]
            simp only [show (⟨(shiftPerm m n i').val, hpmi⟩ : Fin m) = ⟨i.val - n, by omega⟩ from
                Fin.ext (by dsimp; exact hpi),
              show (⟨(shiftPerm m n j').val, hpmj⟩ : Fin m) = ⟨j.val - n, by omega⟩ from
                Fin.ext (by dsimp; exact hpj)]
      · intro x hx
        change S i' x * diagSum u.1 v.1 x (shiftPerm m n j') = 0
        simp [S, monomialMat, hx]
    · intro y hy
      change _ * star (S j' y) = 0
      simp [S, monomialMat, hy]
  obtain ⟨γ⟩ := shiftSwap_joined_one (A := A) m n
  have hstar_cont : Continuous (fun t : unitInterval => star (γ t)) :=
    Continuous.subtype_mk
      (continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp
          (γ.continuous.subtype_val)))) _
  refine ⟨{
    toFun := fun t => unitaryCast (Nat.add_comm m n) (γ t * unitaryDiagSum u v * star (γ t))
    continuous_toFun := (continuous_unitaryCast _).comp
      ((γ.continuous.mul continuous_const).mul hstar_cont)
    source' := by simp [γ.source]
    target' := by simp [γ.target, hconj] }⟩

/-- `(u ⊕ v) ⊕ (1_{k₁-m₁} ⊕ 1_{k₂-m₂})` is joined to `(u ⊕ 1_{k₁-m₁}) ⊕ (v ⊕ 1_{k₂-m₂})`. -/
lemma unitaryEmbedTo_diagSum_joined [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A]
    [ContinuousSMul ℂ A] [StarModule ℂ A] {m₁ m₂ k₁ k₂ : ℕ} (h1 : m₁ ≤ k₁) (h2 : m₂ ≤ k₂)
    (u : unitary (Mat m₁ A)) (v : unitary (Mat m₂ A)) :
    Joined
      (unitaryEmbedTo (Nat.add_le_add h1 h2) (unitaryDiagSum u v))
      (unitaryDiagSum (unitaryEmbedTo h1 u) (unitaryEmbedTo h2 v)) := by
  rw [unitaryEmbedTo_diagSum_eq_cast h1 h2 u v, unitaryDiagSum_embedTo_eq_cast h1 h2 u v]
  have hswap : Joined
      (unitaryCast (Nat.add_comm m₂ (k₁ - m₁))
        (unitaryDiagSum v (1 : unitary (Mat (k₁ - m₁) A))))
      (unitaryDiagSum (1 : unitary (Mat (k₁ - m₁) A)) v) :=
    unitaryDiagSum_comm_joined_gen v (1 : unitary (Mat (k₁ - m₁) A))
  have hinner : Joined
      (unitaryDiagSum u (unitaryCast (Nat.add_comm m₂ (k₁ - m₁))
        (unitaryDiagSum v (1 : unitary (Mat (k₁ - m₁) A)))))
      (unitaryDiagSum u (unitaryDiagSum (1 : unitary (Mat (k₁ - m₁) A)) v)) :=
    unitaryDiagSum_joined (Joined.refl u) hswap
  have hleft : unitaryDiagSum (unitaryDiagSum u v) (1 : unitary (Mat (k₁ - m₁) A)) =
      unitaryCast (by omega : m₁ + ((k₁ - m₁) + m₂) = (m₁ + m₂) + (k₁ - m₁))
        (unitaryDiagSum u (unitaryCast (Nat.add_comm m₂ (k₁ - m₁))
          (unitaryDiagSum v (1 : unitary (Mat (k₁ - m₁) A))))) := by
    rw [unitaryDiagSum_assoc, unitaryDiagSum_cast_right, unitaryCast_trans]
  have hright : unitaryCast (by omega : m₁ + ((k₁ - m₁) + m₂) = (m₁ + m₂) + (k₁ - m₁))
      (unitaryDiagSum u (unitaryDiagSum (1 : unitary (Mat (k₁ - m₁) A)) v)) =
      unitaryCast (by omega : (m₁ + (k₁ - m₁)) + m₂ = (m₁ + m₂) + (k₁ - m₁))
        (unitaryDiagSum (unitaryDiagSum u (1 : unitary (Mat (k₁ - m₁) A))) v) := by
    rw [unitaryDiagSum_assoc, unitaryCast_trans]
  have hcore : Joined
      (unitaryDiagSum (unitaryDiagSum u v) (1 : unitary (Mat (k₁ - m₁) A)))
      (unitaryCast (by omega : (m₁ + (k₁ - m₁)) + m₂ = (m₁ + m₂) + (k₁ - m₁))
        (unitaryDiagSum (unitaryDiagSum u (1 : unitary (Mat (k₁ - m₁) A))) v)) := by
    rw [hleft, ← hright]
    exact unitaryCast_joined _ hinner
  have houter := unitaryDiagSum_joined hcore (Joined.refl (1 : unitary (Mat (k₂ - m₂) A)))
  have hfinal := unitaryCast_joined (by omega : ((m₁ + m₂) + (k₁ - m₁)) + (k₂ - m₂) = k₁ + k₂) houter
  rwa [unitaryDiagSum_cast_left, unitaryCast_trans] at hfinal

lemma unitaryMapMat_unitaryEmbedTo {m k : ℕ} (h : m ≤ k) (φ : A →⋆ₐ[ℂ] B)
    (u : unitary (Mat m A)) :
    unitaryMapMat φ (unitaryEmbedTo h u) = unitaryEmbedTo h (unitaryMapMat φ u) := by
  apply Subtype.ext; ext i j
  change φ ((unitaryEmbedTo h u : Mat k A) i j) = (unitaryEmbedTo h (unitaryMapMat φ u) : Mat k B) i j
  rw [coe_unitaryEmbedTo_apply, coe_unitaryEmbedTo_apply]
  split_ifs <;> simp [map_zero, map_one, coe_unitaryMapMat, mapMat_apply]

end UInf

section K1Unital

variable {A B C : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B]
  [Ring C] [StarRing C] [Algebra ℂ C]

/-- Stabilized homotopy equivalence on `UInf A`: `u ∼_1 v` iff for some `k ≥ max(m, n)`,
`u ⊕ 1_{k-m}` and `v ⊕ 1_{k-n}` are joined by a continuous path in `U_k(A)`. -/
def UOneEq [TopologicalSpace A] (u v : UInf A) : Prop :=
  ∃ (k : ℕ) (hu : u.1 ≤ k) (hv : v.1 ≤ k),
    Joined (unitaryEmbedTo hu u.2) (unitaryEmbedTo hv v.2)

lemma UOneEq.refl [TopologicalSpace A] (u : UInf A) : UOneEq u u :=
  ⟨u.1, le_rfl, le_rfl, Joined.refl _⟩

lemma UOneEq.symm [TopologicalSpace A] {u v : UInf A} (h : UOneEq u v) : UOneEq v u := by
  obtain ⟨k, hu, hv, hj⟩ := h
  exact ⟨k, hv, hu, hj.symm⟩

lemma UOneEq.trans [TopologicalSpace A] {u v w : UInf A} (h1 : UOneEq u v) (h2 : UOneEq v w) :
    UOneEq u w := by
  obtain ⟨k₁, hu₁, hv₁, hj₁⟩ := h1
  obtain ⟨k₂, hv₂, hw₂, hj₂⟩ := h2
  let k := max k₁ k₂
  have hk1 : k₁ ≤ k := le_max_left _ _
  have hk2 : k₂ ≤ k := le_max_right _ _
  refine ⟨k, hu₁.trans hk1, hw₂.trans hk2, ?_⟩
  have h1' : Joined (unitaryEmbedTo (hu₁.trans hk1) u.2) (unitaryEmbedTo (hv₁.trans hk1) v.2) := by
    rw [← unitaryEmbedTo_trans hu₁ hk1, ← unitaryEmbedTo_trans hv₁ hk1]
    obtain ⟨γ⟩ := hj₁
    exact ⟨γ.map (continuous_unitaryEmbedTo hk1)⟩
  have h2' : Joined (unitaryEmbedTo (hv₂.trans hk2) v.2) (unitaryEmbedTo (hw₂.trans hk2) w.2) := by
    rw [← unitaryEmbedTo_trans hv₂ hk2, ← unitaryEmbedTo_trans hw₂ hk2]
    obtain ⟨γ⟩ := hj₂
    exact ⟨γ.map (continuous_unitaryEmbedTo hk2)⟩
  exact h1'.trans h2'

lemma UOneEq.of_joined [TopologicalSpace A] {n : ℕ} {u v : unitary (Mat n A)} (h : Joined u v) :
    UOneEq ⟨n, u⟩ ⟨n, v⟩ :=
  ⟨n, le_rfl, le_rfl, by simpa only [unitaryEmbedTo_refl] using h⟩

/-- The setoid defining `K1Unital A`. -/
def uOneSetoid (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [TopologicalSpace A] :
    Setoid (UInf A) where
  r := UOneEq
  iseqv := ⟨UOneEq.refl, UOneEq.symm, UOneEq.trans⟩

/-- The `K₁` group of a unital C*-algebra `A` (Rørdam Def. 8.1.1). -/
def K1Unital (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [TopologicalSpace A] : Type _ :=
  Quotient (uOneSetoid A)

namespace K1Unital

/-- The class `[u]_1 ∈ K1Unital A` of a unitary `u ∈ Mat n A`. -/
def classOf [TopologicalSpace A] {n : ℕ} (u : unitary (Mat n A)) : K1Unital A :=
  Quotient.mk (uOneSetoid A) ⟨n, u⟩

instance [TopologicalSpace A] : Zero (K1Unital A) where
  zero := Quotient.mk (uOneSetoid A) ⟨0, 1⟩

instance [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A] [ContinuousSMul ℂ A]
    [StarModule ℂ A] : Add (K1Unital A) where
  add := Quotient.lift₂
    (fun u v => Quotient.mk (uOneSetoid A) ⟨u.1 + v.1, unitaryDiagSum u.2 v.2⟩)
    fun u₁ u₂ v₁ v₂ ⟨k₁, hu₁, hv₁, hj₁⟩ ⟨k₂, hu₂, hv₂, hj₂⟩ =>
      Quotient.sound ⟨k₁ + k₂, Nat.add_le_add hu₁ hu₂, Nat.add_le_add hv₁ hv₂,
        (unitaryEmbedTo_diagSum_joined hu₁ hu₂ u₁.2 u₂.2).trans <|
          (unitaryDiagSum_joined hj₁ hj₂).trans
            (unitaryEmbedTo_diagSum_joined hv₁ hv₂ v₁.2 v₂.2).symm⟩

instance [TopologicalSpace A] [ContinuousStar A] : Neg (K1Unital A) where
  neg := Quotient.lift
    (fun u => Quotient.mk (uOneSetoid A) ⟨u.1, star u.2⟩)
    fun u v ⟨k, hu, hv, hj⟩ => by
      refine Quotient.sound ⟨k, hu, hv, ?_⟩
      obtain ⟨γ⟩ := hj
      have hstar : ∀ {m : ℕ} (hm : m ≤ k) (w : unitary (Mat m A)),
          unitaryEmbedTo hm (star w) = star (unitaryEmbedTo hm w) := fun {m} hm w => by
        apply Subtype.ext; ext i j
        change (unitaryEmbedTo hm (star w) : Mat k A) i j =
          star ((unitaryEmbedTo hm w : Mat k A) j i)
        rw [coe_unitaryEmbedTo_apply, coe_unitaryEmbedTo_apply]
        by_cases hi : i.val < m
        · by_cases hj : j.val < m
          · simp [hi, hj]
          · have hne : j ≠ i := fun h => hj (h ▸ hi)
            simp [hi, hj, hne]
        · by_cases hj : j.val < m
          · have hne : i ≠ j := fun h => hi (h ▸ hj)
            simp [hi, hj, hne]
          · by_cases hij : i = j
            · subst hij; simp [hi]
            · simp [hi, hj, hij, Ne.symm hij]
      rw [hstar hu u.2, hstar hv v.2]
      exact ⟨{
        toFun := fun t => star (γ t)
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact continuous_pi fun i => continuous_pi fun j =>
            continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp
              (γ.continuous.subtype_val)))
        source' := by simp [γ.source]
        target' := by simp [γ.target] }⟩

lemma classOf_one [TopologicalSpace A] (n : ℕ) :
    classOf (1 : unitary (Mat n A)) = 0 :=
  Quotient.sound ⟨n, le_rfl, Nat.zero_le n, by
    rw [unitaryEmbedTo_refl, unitaryEmbedTo_one]⟩

lemma classOf_embedTo [TopologicalSpace A] {m k : ℕ} (h : m ≤ k) (u : unitary (Mat m A)) :
    classOf (unitaryEmbedTo h u) = classOf u :=
  Quotient.sound ⟨k, le_rfl, h, by rw [unitaryEmbedTo_refl]⟩

lemma classOf_cast [TopologicalSpace A] {m n : ℕ} (h : m = n) (u : unitary (Mat m A)) :
    classOf (unitaryCast h u) = classOf u := by
  subst h; simp [unitaryCast_refl]

lemma classOf_diagSum_one_right [TopologicalSpace A] {m d : ℕ} (u : unitary (Mat m A)) :
    classOf (unitaryDiagSum u (1 : unitary (Mat d A))) = classOf u := by
  have heq : unitaryDiagSum u (1 : unitary (Mat d A)) = unitaryEmbedTo (Nat.le_add_right m d) u := by
    apply Subtype.ext; ext i j
    rw [coe_unitaryEmbedTo_apply]
    change diagSum u.1 (1 : Mat d A) i j = _
    rw [diagSum_apply_if]
    by_cases hi : i.val < m
    · by_cases hj : j.val < m <;> simp [hi, hj]
    · by_cases hj : j.val < m
      · have hne : i ≠ j := fun h => hi (h ▸ hj)
        simp [hi, hj, hne]
      · simp only [hi, hj, ↓reduceDIte, Matrix.one_apply]
        have heq_iff : (⟨i.val - m, by omega⟩ : Fin d) = ⟨j.val - m, by omega⟩ ↔ i = j := by
          constructor
          · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro h; subst h; rfl
        by_cases hij : i = j <;> simp [hij, heq_iff]
  rw [heq, classOf_embedTo]

lemma classOf_diagSum [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A]
    [ContinuousSMul ℂ A] [StarModule ℂ A] {m n : ℕ} (u : unitary (Mat m A)) (v : unitary (Mat n A)) :
    classOf (unitaryDiagSum u v) = classOf u + classOf v := rfl

/-- The abelian group structure on `K1Unital A` (Rørdam Prop. 8.1.4). -/
instance [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A] [ContinuousSMul ℂ A]
    [StarModule ℂ A] : AddCommGroup (K1Unital A) where
  zero_add := Quotient.ind fun u => by
    change classOf (unitaryDiagSum (1 : unitary (Mat 0 A)) u.2) = classOf u.2
    have hsw : Joined
        (unitaryCast (Nat.add_comm u.1 0) (unitaryDiagSum u.2 (1 : unitary (Mat 0 A))))
        (unitaryDiagSum (1 : unitary (Mat 0 A)) u.2) :=
      unitaryDiagSum_comm_joined_gen u.2 (1 : unitary (Mat 0 A))
    have h : classOf (unitaryCast (Nat.add_comm u.1 0) (unitaryDiagSum u.2 (1 : unitary (Mat 0 A)))) = classOf (unitaryDiagSum (1 : unitary (Mat 0 A)) u.2) := Quotient.sound (s := uOneSetoid A) (UOneEq.of_joined hsw)
    have h := h.symm
    rw [classOf_cast] at h
    exact h.trans (classOf_diagSum_one_right u.2)
  add_zero := Quotient.ind fun u => by
    change classOf (unitaryDiagSum u.2 (1 : unitary (Mat 0 A))) = classOf u.2
    exact classOf_diagSum_one_right u.2
  add_assoc := Quotient.ind fun u => Quotient.ind fun v => Quotient.ind fun w => by
    change classOf (unitaryDiagSum (unitaryDiagSum u.2 v.2) w.2) =
      classOf (unitaryDiagSum u.2 (unitaryDiagSum v.2 w.2))
    rw [unitaryDiagSum_assoc, classOf_cast]
  add_comm := Quotient.ind fun u => Quotient.ind fun v => by
    change classOf (unitaryDiagSum u.2 v.2) = classOf (unitaryDiagSum v.2 u.2)
    have hsw := unitaryDiagSum_comm_joined_gen u.2 v.2
    rw [← classOf_cast (Nat.add_comm u.1 v.1) (unitaryDiagSum u.2 v.2)]
    exact Quotient.sound (UOneEq.of_joined hsw)
  neg_add_cancel := Quotient.ind fun u => by
    change classOf (unitaryDiagSum (star u.2) u.2) = 0
    have hwh : Joined (unitaryDiagSum (star u.2) u.2) 1 := by
      have h := whitehead_joined (star u.2)
      have hs : star (star u.2) = u.2 := star_star u.2
      rwa [show (star u.2)⁻¹ = u.2 from by
        apply Subtype.ext; exact star_star u.2.1] at h
    exact (Quotient.sound (UOneEq.of_joined hwh)).trans (classOf_one _)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- **Product-to-sum identity** in `K1Unital A` (Rørdam Lemma 8.1.2):
`[u * v]_1 = [u]_1 + [v]_1`. -/
theorem classOf_mul [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A]
    [ContinuousSMul ℂ A] [StarModule ℂ A] {n : ℕ} (u v : unitary (Mat n A)) :
    classOf (u * v) = classOf u + classOf v := by
  have h := unitaryDiagSum_mul_one_joined u v
  have hq : classOf (unitaryDiagSum (u * v) (1 : unitary (Mat n A))) =
      classOf (unitaryDiagSum u v) := Quotient.sound (UOneEq.of_joined h)
  rw [classOf_diagSum_one_right (u * v)] at hq
  exact hq

/-- Functoriality `K₁(φ) : K1Unital A →+ K1Unital B` for a continuous unital `⋆`-homomorphism. -/
def map [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A] [ContinuousSMul ℂ A]
    [StarModule ℂ A]
    [TopologicalSpace B] [IsTopologicalRing B] [ContinuousStar B] [ContinuousSMul ℂ B]
    [StarModule ℂ B]
    (φ : A →⋆ₐ[ℂ] B) (hφ : Continuous φ) : K1Unital A →+ K1Unital B where
  toFun := Quotient.lift
    (fun u => classOf (unitaryMapMat φ u.2))
    fun u v ⟨k, hu, hv, hj⟩ => by
      refine Quotient.sound ⟨k, hu, hv, ?_⟩
      rw [← unitaryMapMat_unitaryEmbedTo hu φ u.2, ← unitaryMapMat_unitaryEmbedTo hv φ v.2]
      obtain ⟨γ⟩ := hj
      have hcont : Continuous (unitaryMapMat (n := k) φ) := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_pi fun i => continuous_pi fun j =>
          hφ.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
      exact ⟨γ.map hcont⟩
  map_zero' := by
    change classOf (unitaryMapMat φ (1 : unitary (Mat 0 A))) = 0
    rw [map_one, classOf_one]
  map_add' := Quotient.ind fun u => Quotient.ind fun v => by
    change classOf (unitaryMapMat φ (unitaryDiagSum u.2 v.2)) =
      classOf (unitaryDiagSum (unitaryMapMat φ u.2) (unitaryMapMat φ v.2))
    rw [unitaryMapMat_unitaryDiagSum]

@[simp]
lemma map_classOf [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A] [ContinuousSMul ℂ A]
    [StarModule ℂ A]
    [TopologicalSpace B] [IsTopologicalRing B] [ContinuousStar B] [ContinuousSMul ℂ B]
    [StarModule ℂ B]
    (φ : A →⋆ₐ[ℂ] B) (hφ : Continuous φ) {n : ℕ} (u : unitary (Mat n A)) :
    map φ hφ (classOf u) = classOf (unitaryMapMat φ u) := rfl

lemma map_id [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A] [ContinuousSMul ℂ A]
    [StarModule ℂ A] :
    map (StarAlgHom.id ℂ A) continuous_id = AddMonoidHom.id (K1Unital A) := by
  ext x
  exact Quotient.inductionOn x fun ⟨n, u⟩ => rfl

lemma map_comp [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A] [ContinuousSMul ℂ A]
    [StarModule ℂ A]
    [TopologicalSpace B] [IsTopologicalRing B] [ContinuousStar B] [ContinuousSMul ℂ B]
    [StarModule ℂ B]
    [TopologicalSpace C] [IsTopologicalRing C] [ContinuousStar C] [ContinuousSMul ℂ C]
    [StarModule ℂ C]
    (ψ : B →⋆ₐ[ℂ] C) (hψ : Continuous ψ) (φ : A →⋆ₐ[ℂ] B) (hφ : Continuous φ) :
    map (ψ.comp φ) (hψ.comp hφ) = (map ψ hψ).comp (map φ hφ) := by
  ext x
  exact Quotient.inductionOn x fun ⟨n, u⟩ => rfl

/-- Additive group isomorphism on `K1Unital` induced by a continuous unital `⋆`-isomorphism. -/
def ofStarAlgEquiv [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A] [ContinuousSMul ℂ A]
    [StarModule ℂ A]
    [TopologicalSpace B] [IsTopologicalRing B] [ContinuousStar B] [ContinuousSMul ℂ B]
    [StarModule ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) (he : Continuous e) (hes : Continuous e.symm) :
    K1Unital A ≃+ K1Unital B :=
  let he' : Continuous e.toStarAlgHom := he
  let hes' : Continuous e.symm.toStarAlgHom := hes
  AddMonoidHom.toAddEquiv (map e.toStarAlgHom he') (map e.symm.toStarAlgHom hes')
    (by
      rw [← map_comp]
      have h : e.symm.toStarAlgHom.comp e.toStarAlgHom = StarAlgHom.id ℂ A := by
        ext a; exact e.left_inv a
      simp only [h, map_id])
    (by
      rw [← map_comp]
      have h : e.toStarAlgHom.comp e.symm.toStarAlgHom = StarAlgHom.id ℂ B := by
        ext b; exact e.right_inv b
      simp only [h, map_id])

/-- **Homotopy invariance of `K₁` for unital C*-algebras** (Rørdam Prop. 8.1.6). -/
theorem map_eq_of_homotopic {D E : Type*} [CStarAlgebra D] [CStarAlgebra E]
    {φ ψ : D →⋆ₐ[ℂ] E} (h : K0Unital.StarAlgHomHomotopic φ ψ) :
    map φ (starAlgHom_continuous φ) = map ψ (starAlgHom_continuous ψ) := by
  obtain ⟨H, h0, h1, hcont⟩ := h
  ext x
  refine Quotient.inductionOn x fun ⟨n, u⟩ => ?_
  change classOf (unitaryMapMat φ u) = classOf (unitaryMapMat ψ u)
  exact Quotient.sound (UOneEq.of_joined ⟨{
    toFun := fun t => unitaryMapMat (H t) u
    continuous_toFun := Continuous.subtype_mk (continuous_mapMat_eval H hcont u.1) _
    source' := by simp [h0]
    target' := by simp [h1] }⟩)

/-- Helper embedding `U_n(A) → U_n(A × B)` via `u ↦ (u, 1)`. -/
def unitaryProdInl {D E : Type*} [Ring D] [StarRing D] [Ring E] [StarRing E]
    {n : ℕ} (u : unitary (Mat n D)) : unitary (Mat n (D × E)) :=
  ⟨Matrix.of fun i j => (u.1 i j, (1 : Mat n E) i j), by
    refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
    · ext i j
      · have h := congrFun (congrFun (Unitary.mem_iff.mp u.2).1 i) j
        rw [Matrix.mul_apply] at h
        change (∑ x, star (u.1 x i, (1 : Mat n E) x i) * (u.1 x j, (1 : Mat n E) x j)).1 = _
        rw [Prod.fst_sum]
        by_cases hij : i = j <;> simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply, hij] using h
      · change (∑ x, star (u.1 x i, (1 : Mat n E) x i) * (u.1 x j, (1 : Mat n E) x j)).2 = _
        rw [Prod.snd_sum]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, eq_comm]
    · ext i j
      · have h := congrFun (congrFun (Unitary.mem_iff.mp u.2).2 i) j
        rw [Matrix.mul_apply] at h
        change (∑ x, (u.1 i x, (1 : Mat n E) i x) * star (u.1 j x, (1 : Mat n E) j x)).1 = _
        rw [Prod.fst_sum]
        by_cases hij : i = j <;> simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply, hij] using h
      · change (∑ x, (u.1 i x, (1 : Mat n E) i x) * star (u.1 j x, (1 : Mat n E) j x)).2 = _
        rw [Prod.snd_sum]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, eq_comm]⟩

/-- Helper embedding `U_n(B) → U_n(A × B)` via `v ↦ (1, v)`. -/
def unitaryProdInr {D E : Type*} [Ring D] [StarRing D] [Ring E] [StarRing E]
    {n : ℕ} (v : unitary (Mat n E)) : unitary (Mat n (D × E)) :=
  ⟨Matrix.of fun i j => ((1 : Mat n D) i j, v.1 i j), by
    refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
    · ext i j
      · change (∑ x, star ((1 : Mat n D) x i, v.1 x i) * ((1 : Mat n D) x j, v.1 x j)).1 = _
        rw [Prod.fst_sum]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, eq_comm]
      · have h := congrFun (congrFun (Unitary.mem_iff.mp v.2).1 i) j
        rw [Matrix.mul_apply] at h
        change (∑ x, star ((1 : Mat n D) x i, v.1 x i) * ((1 : Mat n D) x j, v.1 x j)).2 = _
        rw [Prod.snd_sum]
        by_cases hij : i = j <;> simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply, hij] using h
    · ext i j
      · change (∑ x, ((1 : Mat n D) i x, v.1 i x) * star ((1 : Mat n D) j x, v.1 j x)).1 = _
        rw [Prod.fst_sum]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, eq_comm]
      · have h := congrFun (congrFun (Unitary.mem_iff.mp v.2).2 i) j
        rw [Matrix.mul_apply] at h
        change (∑ x, ((1 : Mat n D) i x, v.1 i x) * star ((1 : Mat n D) j x, v.1 j x)).2 = _
        rw [Prod.snd_sum]
        by_cases hij : i = j <;> simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply, hij] using h⟩

/-- `K1Unital` preserves finite products: `K1Unital (A × B) ≃+ K1Unital A × K1Unital B`. -/
def prodEquiv (A B : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A] [ContinuousSMul ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [TopologicalSpace B] [IsTopologicalRing B] [ContinuousStar B] [ContinuousSMul ℂ B] :
    K1Unital (A × B) ≃+ K1Unital A × K1Unital B :=
  let toF : K1Unital (A × B) →+ K1Unital A × K1Unital B :=
    (map (StarAlgHom.fst ℂ A B) continuous_fst).prod (map (StarAlgHom.snd ℂ A B) continuous_snd)
  let invA : K1Unital A →+ K1Unital (A × B) :=
    { toFun := Quotient.lift (fun u => classOf (unitaryProdInl (D := A) (E := B) u.2))
        fun u v ⟨k, hu, hv, hj⟩ => by
          refine Quotient.sound ⟨k, hu, hv, ?_⟩
          have hcomm : ∀ {m : ℕ} (hm : m ≤ k) (w : unitary (Mat m A)),
              unitaryEmbedTo hm (unitaryProdInl (D := A) (E := B) w) =
                unitaryProdInl (D := A) (E := B) (unitaryEmbedTo hm w) := fun {m} hm w => by
            apply Subtype.ext; ext i j
            · change ((unitaryEmbedTo hm (unitaryProdInl (D := A) (E := B) w)).1 i j).1 =
                (unitaryEmbedTo hm w).1 i j
              rw [coe_unitaryEmbedTo_apply, coe_unitaryEmbedTo_apply]
              by_cases h1 : i.val < m <;> by_cases h2 : j.val < m <;>
                by_cases h3 : i = j <;> simp [h1, h2, h3, unitaryProdInl]
            · change ((unitaryEmbedTo hm (unitaryProdInl (D := A) (E := B) w)).1 i j).2 = (1 : Mat k B) i j
              rw [coe_unitaryEmbedTo_apply]
              by_cases h1 : i.val < m <;> by_cases h2 : j.val < m <;> (
                by_cases h3 : i = j
                · subst h3; simp [h1, unitaryProdInl, Matrix.one_apply]
                · have hv : i.val ≠ j.val := fun hv => h3 (Fin.ext hv)
                  simp [h1, h2, h3, hv, unitaryProdInl, Matrix.one_apply])
          rw [hcomm hu u.2, hcomm hv v.2]
          obtain ⟨γ⟩ := hj
          exact ⟨{
            toFun := fun t => unitaryProdInl (D := A) (E := B) (γ t)
            continuous_toFun := Continuous.subtype_mk
              (continuous_pi fun i => continuous_pi fun j =>
                ((continuous_apply j).comp ((continuous_apply i).comp
                  γ.continuous.subtype_val)).prodMk continuous_const) _
            source' := by simp [γ.source]
            target' := by simp [γ.target] }⟩
      map_zero' := by
        change classOf (unitaryProdInl (D := A) (E := B) (1 : unitary (Mat 0 A))) = 0
        have : unitaryProdInl (D := A) (E := B) (1 : unitary (Mat 0 A)) = 1 :=
          Subtype.ext (by ext i j <;> exact Fin.elim0 i)
        rw [this, classOf_one]
      map_add' := Quotient.ind fun u => Quotient.ind fun v => by
        change classOf (unitaryProdInl (D := A) (E := B) (unitaryDiagSum u.2 v.2)) =
          classOf (unitaryDiagSum (unitaryProdInl (D := A) (E := B) u.2) (unitaryProdInl (D := A) (E := B) v.2))
        congr 1; apply Subtype.ext; ext i j
        · change diagSum u.2.1 v.2.1 i j = (diagSum (unitaryProdInl (D := A) (E := B) u.2).1 (unitaryProdInl (D := A) (E := B) v.2).1 i j).1
          rw [diagSum_apply_if, diagSum_apply_if]; split_ifs <;> rfl
        · change (1 : Mat (u.1 + v.1) B) i j =
            (diagSum (unitaryProdInl (D := A) (E := B) u.2).1 (unitaryProdInl (D := A) (E := B) v.2).1 i j).2
          rw [diagSum_apply_if]
          by_cases h1 : i.val < u.1 <;> by_cases h2 : j.val < u.1
          · simp [h1, h2, unitaryProdInl, Matrix.one_apply, Fin.ext_iff]
          · simp [h1, h2, show i ≠ j from fun h => h2 (h ▸ h1)]
          · simp [h1, h2, show i ≠ j from fun h => h1 (h ▸ h2)]
          · simp only [h1, h2, ↓reduceDIte, unitaryProdInl, Matrix.one_apply]
            have : (⟨i.val - u.1, by omega⟩ : Fin v.1) = ⟨j.val - u.1, by omega⟩ ↔ i = j := by
              constructor
              · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
              · intro h; exact Fin.ext (by subst h; rfl)
            by_cases hij : i = j <;> simp [hij, this] }
  let invB : K1Unital B →+ K1Unital (A × B) :=
    { toFun := Quotient.lift (fun v => classOf (unitaryProdInr (D := A) (E := B) v.2))
        fun u v ⟨k, hu, hv, hj⟩ => by
          refine Quotient.sound ⟨k, hu, hv, ?_⟩
          have hcomm : ∀ {m : ℕ} (hm : m ≤ k) (w : unitary (Mat m B)),
              unitaryEmbedTo hm (unitaryProdInr (D := A) (E := B) w) =
                unitaryProdInr (D := A) (E := B) (unitaryEmbedTo hm w) := fun {m} hm w => by
            apply Subtype.ext; ext i j
            · change ((unitaryEmbedTo hm (unitaryProdInr (D := A) (E := B) w)).1 i j).1 = (1 : Mat k A) i j
              rw [coe_unitaryEmbedTo_apply]
              by_cases h1 : i.val < m <;> by_cases h2 : j.val < m <;> (
                by_cases h3 : i = j
                · subst h3; simp [h1, unitaryProdInr, Matrix.one_apply]
                · have hv : i.val ≠ j.val := fun hv => h3 (Fin.ext hv)
                  simp [h1, h2, h3, hv, unitaryProdInr, Matrix.one_apply])
            · change ((unitaryEmbedTo hm (unitaryProdInr (D := A) (E := B) w)).1 i j).2 =
                (unitaryEmbedTo hm w).1 i j
              rw [coe_unitaryEmbedTo_apply, coe_unitaryEmbedTo_apply]
              by_cases h1 : i.val < m <;> by_cases h2 : j.val < m <;>
                by_cases h3 : i = j <;> simp [h1, h2, h3, unitaryProdInr]
          rw [hcomm hu u.2, hcomm hv v.2]
          obtain ⟨γ⟩ := hj
          exact ⟨{
            toFun := fun t => unitaryProdInr (D := A) (E := B) (γ t)
            continuous_toFun := Continuous.subtype_mk
              (continuous_pi fun i => continuous_pi fun j =>
                continuous_const.prodMk ((continuous_apply j).comp ((continuous_apply i).comp
                  γ.continuous.subtype_val))) _
            source' := by simp [γ.source]
            target' := by simp [γ.target] }⟩
      map_zero' := by
        change classOf (unitaryProdInr (D := A) (E := B) (1 : unitary (Mat 0 B))) = 0
        have : unitaryProdInr (D := A) (E := B) (1 : unitary (Mat 0 B)) = 1 :=
          Subtype.ext (by ext i j <;> exact Fin.elim0 i)
        rw [this, classOf_one]
      map_add' := Quotient.ind fun u => Quotient.ind fun v => by
        change classOf (unitaryProdInr (D := A) (E := B) (unitaryDiagSum u.2 v.2)) =
          classOf (unitaryDiagSum (unitaryProdInr (D := A) (E := B) u.2) (unitaryProdInr (D := A) (E := B) v.2))
        congr 1; apply Subtype.ext; ext i j
        · change (1 : Mat (u.1 + v.1) A) i j =
            (diagSum (unitaryProdInr (D := A) (E := B) u.2).1 (unitaryProdInr (D := A) (E := B) v.2).1 i j).1
          rw [diagSum_apply_if]
          by_cases h1 : i.val < u.1 <;> by_cases h2 : j.val < u.1
          · simp [h1, h2, unitaryProdInr, Matrix.one_apply, Fin.ext_iff]
          · simp [h1, h2, show i ≠ j from fun h => h2 (h ▸ h1)]
          · simp [h1, h2, show i ≠ j from fun h => h1 (h ▸ h2)]
          · simp only [h1, h2, ↓reduceDIte, unitaryProdInr, Matrix.one_apply]
            have : (⟨i.val - u.1, by omega⟩ : Fin v.1) = ⟨j.val - u.1, by omega⟩ ↔ i = j := by
              constructor
              · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
              · intro h; exact Fin.ext (by subst h; rfl)
            by_cases hij : i = j <;> simp [hij, this]
        · change diagSum u.2.1 v.2.1 i j = (diagSum (unitaryProdInr (D := A) (E := B) u.2).1 (unitaryProdInr (D := A) (E := B) v.2).1 i j).2
          rw [diagSum_apply_if, diagSum_apply_if]; split_ifs <;> rfl }
  AddMonoidHom.toAddEquiv toF (invA.coprod invB)
    (by
      apply AddMonoidHom.ext
      intro x
      refine Quotient.inductionOn x fun ⟨n, w⟩ => ?_
      change classOf (unitaryProdInl (D := A) (E := B) (unitaryMapMat (StarAlgHom.fst ℂ A B) w)) +
        classOf (unitaryProdInr (D := A) (E := B) (unitaryMapMat (StarAlgHom.snd ℂ A B) w)) = classOf w
      rw [← classOf_mul]
      congr 1; apply Subtype.ext; ext i j
      · change (∑ x, ((w.1 i x).1, (1 : Mat n B) i x) * ((1 : Mat n A) x j, (w.1 x j).2)).1 = (w.1 i j).1
        rw [Prod.fst_sum]; simp [Matrix.one_apply]
      · change (∑ x, ((w.1 i x).1, (1 : Mat n B) i x) * ((1 : Mat n A) x j, (w.1 x j).2)).2 = (w.1 i j).2
        rw [Prod.snd_sum]; simp [Matrix.one_apply])
    (by
      apply AddMonoidHom.ext
      rintro ⟨x, y⟩
      have hx : toF (invA x) = (x, 0) := by
        refine Quotient.inductionOn x fun ⟨n, u⟩ => ?_
        apply Prod.ext
        · change classOf (unitaryMapMat (StarAlgHom.fst ℂ A B) (unitaryProdInl (D := A) (E := B) u)) = classOf u
          congr 1
        · change classOf (unitaryMapMat (StarAlgHom.snd ℂ A B) (unitaryProdInl (D := A) (E := B) u)) = 0
          have : unitaryMapMat (StarAlgHom.snd ℂ A B) (unitaryProdInl (D := A) (E := B) u) = 1 :=
            Subtype.ext (by ext i j; rfl)
          rw [this, classOf_one]
      have hy : toF (invB y) = (0, y) := by
        refine Quotient.inductionOn y fun ⟨n, v⟩ => ?_
        apply Prod.ext
        · change classOf (unitaryMapMat (StarAlgHom.fst ℂ A B) (unitaryProdInr (D := A) (E := B) v)) = 0
          have : unitaryMapMat (StarAlgHom.fst ℂ A B) (unitaryProdInr (D := A) (E := B) v) = 1 :=
            Subtype.ext (by ext i j; rfl)
          rw [this, classOf_one]
        · change classOf (unitaryMapMat (StarAlgHom.snd ℂ A B) (unitaryProdInr (D := A) (E := B) v)) = classOf v
          congr 1
      change toF (invA x + invB y) = (x, y)
      rw [map_add, hx, hy]; ext <;> simp)

end K1Unital

end K1Unital

/-- The `K₁` group of a general (possibly non-unital) C*-algebra `A`, defined as
`K1Unital (Unitization ℂ A)` (Rørdam Def. 8.1.1). -/
abbrev K1 (A : Type*) [NonUnitalCStarAlgebra A] : Type _ :=
  K1Unital (Unitization ℂ A)

namespace K1

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- Functoriality `K₁(φ) : K1 A →+ K1 B` for a non-unital `⋆`-homomorphism `φ`. -/
noncomputable def map (φ : A →⋆ₙₐ[ℂ] B) : K1 A →+ K1 B :=
  K1Unital.map (Unitization.starMap φ) (starAlgHom_continuous (Unitization.starMap φ))

@[simp]
lemma map_id : map (NonUnitalStarAlgHom.id ℂ A) = AddMonoidHom.id (K1 A) := by
  simp only [map, Unitization.starMap_id]
  ext x
  exact Quotient.inductionOn x fun ⟨n, u⟩ => rfl

lemma map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  simp only [map, Unitization.starMap_comp]
  ext x
  exact Quotient.inductionOn x fun ⟨n, u⟩ => rfl

/-- Additive group isomorphism on `K1` induced by a `⋆`-algebra isomorphism. -/
noncomputable def ofNonUnitalStarAlgEquiv (e : A ≃⋆ₐ[ℂ] B) : K1 A ≃+ K1 B :=
  AddMonoidHom.toAddEquiv (map e.toNonUnitalStarAlgHom) (map e.symm.toNonUnitalStarAlgHom)
    (by
      rw [← map_comp]
      have h : e.symm.toNonUnitalStarAlgHom.comp e.toNonUnitalStarAlgHom =
          NonUnitalStarAlgHom.id ℂ A := by ext a; exact e.left_inv a
      rw [h, map_id])
    (by
      rw [← map_comp]
      have h : e.toNonUnitalStarAlgHom.comp e.symm.toNonUnitalStarAlgHom =
          NonUnitalStarAlgHom.id ℂ B := by ext b; exact e.right_inv b
      rw [h, map_id])

/-- **Homotopy invariance of `K₁` for general C*-algebras** (Rørdam Prop. 8.1.6). -/
theorem map_eq_of_homotopic {φ ψ : A →⋆ₙₐ[ℂ] B}
    (h : K0.NonUnitalStarAlgHomHomotopic φ ψ) :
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
        rw [map_add, Unitization.starMap_inl, Unitization.starMap_inr]
        rfl
      rw [hfun]
      exact continuous_const.add (hinr.comp (hcont a))
  exact K1Unital.map_eq_of_homotopic hhom

end K1

end TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory
