/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BooleanQuadraticCascades.Statement
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Algebraic Normal Form Calculus and Dickson Symplectic Decomposition Over `𝔽₂`

Internal infrastructure shared across the four headline proofs of
`TruthMines.Results.BooleanQuadraticCascades`:
1. Möbius Algebraic Normal Form (`anfCoeff`, `anfDegree`) expansion, uniqueness, subadditivity
   under multiplication (`w² = w` over `𝔽₂`), affine pullback invariance, and exact characterizations
   of `anfDegree ≤ 1` (`AffineForm`) and `anfDegree ≤ 2` (`BoolQuadPoly`);
2. Dickson's symplectic pairing theorem (`dickson_symplectic_decomposition`) decomposing any
   `Q : BoolQuadPoly m` into an affine form plus `ρ = Q.polarMat.rank / 2` products of affine forms
   with `2 * ρ = Q.polarMat.rank`, together with rank bounds for top-left-zero alternating matrices
   and rank-`≤ 2` single-product forms.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical BigOperators

namespace TruthMines.Results.BooleanQuadraticCascades

/-! ## Elementary `ZMod 2` Identities -/

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_sq (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

/-! ## Möbius Algebraic Normal Form (`anfCoeff`, `anfDegree`) -/

lemma subsetVec_filter_ones {n : ℕ} (x : Fin n → ZMod 2) :
    subsetVec (Finset.univ.filter fun i : Fin n => x i = 1) = x := by
  ext i
  unfold subsetVec
  rcases zmod2_eq_zero_or_one (x i) with h0 | h1
  · simp [h0]
  · simp [h1]

lemma prod_eq_ite_subset_filter_ones {n : ℕ} (I : Finset (Fin n)) (x : Fin n → ZMod 2) :
    (∏ i ∈ I, x i) = if I ⊆ Finset.univ.filter (fun j : Fin n => x j = 1) then 1 else 0 := by
  split_ifs with hsub
  · refine Finset.prod_eq_one fun i hi => ?_
    exact (Finset.mem_filter.mp (hsub hi)).2
  · rw [Finset.not_subset] at hsub
    rcases hsub with ⟨i, hi, hnot⟩
    refine Finset.prod_eq_zero hi ?_
    rcases zmod2_eq_zero_or_one (x i) with h0 | h1
    · exact h0
    · exfalso
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)

lemma prod_subsetVec_eq {n : ℕ} (K J : Finset (Fin n)) :
    (∏ i ∈ K, subsetVec J i) = if K ⊆ J then 1 else 0 := by
  have hfilter : Finset.univ.filter (fun j : Fin n => subsetVec J j = 1) = J := by
    ext j
    simp [subsetVec]
  rw [prod_eq_ite_subset_filter_ones, hfilter]

lemma sum_powerset_superset_zmod2 {α : Type*} [DecidableEq α] {A B : Finset α} (hBA : B ⊆ A) :
    (∑ I ∈ A.powerset, if B ⊆ I then (1 : ZMod 2) else 0) = if B = A then 1 else 0 := by
  have hbij : (A.powerset.filter fun I => B ⊆ I).card = 2 ^ (A \ B).card := by
    rw [← Finset.card_powerset (A \ B)]
    refine Finset.card_bij (fun I _ => I \ B) ?_ ?_ ?_
    · intro I hI
      rw [Finset.mem_powerset]
      have hIA : I ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
      exact Finset.sdiff_subset_sdiff hIA (Finset.Subset.refl B)
    · intro I₁ hI₁ I₂ hI₂ heq
      have hB₁ : B ⊆ I₁ := (Finset.mem_filter.mp hI₁).2
      have hB₂ : B ⊆ I₂ := (Finset.mem_filter.mp hI₂).2
      rw [← Finset.sdiff_union_of_subset hB₁, ← Finset.sdiff_union_of_subset hB₂, heq]
    · intro D hD
      have hDA : D ⊆ A \ B := Finset.mem_powerset.mp hD
      refine ⟨D ∪ B, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_right⟩
        exact Finset.union_subset ( subset_trans hDA Finset.sdiff_subset ) hBA
      · have hdisj : Disjoint D B :=
          Finset.disjoint_of_subset_left hDA Finset.sdiff_disjoint
        exact Finset.union_sdiff_cancel_right hdisj
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hbij, Nat.cast_pow, Nat.cast_ofNat]
  have hzero2 : (2 : ZMod 2) = 0 := rfl
  rw [hzero2]
  split_ifs with hEq
  · subst hEq
    simp
  ·
    have hne : (A \ B).Nonempty := by
      rw [Finset.sdiff_nonempty]
      exact fun hAB => hEq (Finset.Subset.antisymm hBA hAB)
    have hpos : (A \ B).card ≠ 0 := Finset.card_ne_zero.mpr hne
    exact zero_pow hpos

/-- Every Boolean function `f : 𝔽₂ⁿ → 𝔽₂` equals its Möbius Algebraic Normal Form expansion. -/
theorem anf_eval_eq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    f x = ∑ I : Finset (Fin n), anfCoeff f I * ∏ i ∈ I, x i := by
  let Sx : Finset (Fin n) := Finset.univ.filter fun j : Fin n => x j = 1
  have h1 : (∑ I : Finset (Fin n), anfCoeff f I * ∏ i ∈ I, x i) =
      ∑ I ∈ Sx.powerset, ∑ J ∈ I.powerset, f (subsetVec J) := by
    calc (∑ I : Finset (Fin n), anfCoeff f I * ∏ i ∈ I, x i)
        = ∑ I : Finset (Fin n), if I ⊆ Sx then anfCoeff f I else 0 := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [prod_eq_ite_subset_filter_ones]
            split_ifs <;> simp
      _ = ∑ I ∈ Finset.univ.filter (fun I => I ⊆ Sx), anfCoeff f I := by
            rw [Finset.sum_filter]
      _ = ∑ I ∈ Sx.powerset, ∑ J ∈ I.powerset, f (subsetVec J) := by
            congr 1
            ext I
            simp [Finset.mem_powerset]
  rw [h1]
  have h2 : (∑ I ∈ Sx.powerset, ∑ J ∈ I.powerset, f (subsetVec J)) =
      ∑ J ∈ Sx.powerset,
        (∑ I ∈ Sx.powerset, if J ⊆ I then (1 : ZMod 2) else 0) * f (subsetVec J) := by
    calc (∑ I ∈ Sx.powerset, ∑ J ∈ I.powerset, f (subsetVec J))
        = ∑ I ∈ Sx.powerset, ∑ J ∈ Sx.powerset, if J ⊆ I then f (subsetVec J) else 0 := by
            refine Finset.sum_congr rfl fun I hI => ?_
            have hIS : I ⊆ Sx := Finset.mem_powerset.mp hI
            rw [← Finset.sum_filter]
            congr 1
            ext J
            simp only [Finset.mem_powerset, Finset.mem_filter]
            exact ⟨fun h => ⟨subset_trans h hIS, h⟩, fun h => h.2⟩
      _ = ∑ J ∈ Sx.powerset, ∑ I ∈ Sx.powerset, if J ⊆ I then f (subsetVec J) else 0 :=
            Finset.sum_comm
      _ = ∑ J ∈ Sx.powerset,
            (∑ I ∈ Sx.powerset, if J ⊆ I then (1 : ZMod 2) else 0) * f (subsetVec J) := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun I _ => ?_
            split_ifs <;> simp
  rw [h2]
  have h3 : (∑ J ∈ Sx.powerset,
      (∑ I ∈ Sx.powerset, if J ⊆ I then (1 : ZMod 2) else 0) * f (subsetVec J)) =
      f (subsetVec Sx) := by
    rw [Finset.sum_eq_single Sx]
    · rw [sum_powerset_superset_zmod2 (Finset.Subset.refl Sx)]
      simp
    · intro J hJ hJS
      rw [sum_powerset_superset_zmod2 (Finset.mem_powerset.mp hJ)]
      simp [hJS]
    · intro hnot
      exact False.elim (hnot (Finset.mem_powerset.mpr (Finset.Subset.refl Sx)))
  rw [h3, subsetVec_filter_ones]

lemma anfCoeff_add {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) (I : Finset (Fin n)) :
    anfCoeff (fun x => f x + g x) I = anfCoeff f I + anfCoeff g I := by
  unfold anfCoeff
  exact Finset.sum_add_distrib

lemma anfCoeff_sum {n : ℕ} {α : Type*} (s : Finset α)
    (F : α → (Fin n → ZMod 2) → ZMod 2) (I : Finset (Fin n)) :
    anfCoeff (fun x => ∑ a ∈ s, F a x) I = ∑ a ∈ s, anfCoeff (F a) I := by
  unfold anfCoeff
  exact Finset.sum_comm

lemma anfCoeff_const_mul {n : ℕ} (c : ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2)
    (I : Finset (Fin n)) :
    anfCoeff (fun x => c * f x) I = c * anfCoeff f I := by
  unfold anfCoeff
  rw [Finset.mul_sum]

lemma anfCoeff_monomial {n : ℕ} (K I : Finset (Fin n)) :
    anfCoeff (fun x => ∏ i ∈ K, x i) I = if I = K then 1 else 0 := by
  unfold anfCoeff
  simp only [prod_subsetVec_eq]
  by_cases hKI : K ⊆ I
  · rw [sum_powerset_superset_zmod2 hKI]
    by_cases hEq : K = I
    · subst hEq; simp
    · have hIK : I ≠ K := fun h => hEq h.symm
      simp [hEq, hIK]
  · have hIK : I ≠ K := fun hEq => hKI (by rw [hEq])
    simp only [hIK, ↓reduceIte]
    refine Finset.sum_eq_zero fun J hJ => ?_
    have hJI : J ⊆ I := Finset.mem_powerset.mp hJ
    have hnot : ¬ K ⊆ J := fun hKJ => hKI (subset_trans hKJ hJI)
    simp [hnot]

/-- Uniqueness of ANF coefficients: any multilinear expansion over `𝔽₂` recovers `anfCoeff`. -/
lemma anfCoeff_of_expansion {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    {c : Finset (Fin n) → ZMod 2}
    (h : ∀ x, f x = ∑ K : Finset (Fin n), c K * ∏ i ∈ K, x i)
    (I : Finset (Fin n)) :
    anfCoeff f I = c I := by
  have hfun : f = fun x => ∑ K : Finset (Fin n), c K * ∏ i ∈ K, x i := funext h
  rw [hfun, anfCoeff_sum]
  simp only [anfCoeff_const_mul, anfCoeff_monomial]
  rw [Finset.sum_eq_single I]
  · simp
  · intro K _ hKI
    have hIK : I ≠ K := fun h => hKI h.symm
    simp [hIK]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ I))

lemma anfDegree_le_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} {k : ℕ} :
    anfDegree f ≤ k ↔ ∀ I : Finset (Fin n), k < I.card → anfCoeff f I = 0 := by
  unfold anfDegree
  rw [Finset.sup_le_iff]
  constructor
  · intro h I hcard
    by_contra hne
    have hle := h I (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hne⟩)
    omega
  · intro h I hI
    have hne := (Finset.mem_filter.mp hI).2
    by_contra hgt
    exact hne (h I (by omega))

lemma le_anfDegree_of_anfCoeff_ne_zero {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    {I : Finset (Fin n)} (h : anfCoeff f I ≠ 0) :
    I.card ≤ anfDegree f :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ I, h⟩)

lemma anfDegree_const {n : ℕ} (c : ZMod 2) :
    anfDegree (fun _ : Fin n → ZMod 2 => c) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [anfDegree_le_iff]
  intro I hI
  have hexp : ∀ x : Fin n → ZMod 2,
      c = ∑ K : Finset (Fin n), (if K = ∅ then c else 0) * ∏ i ∈ K, x i := by
    intro x
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro K _ hK; simp [hK]
    · simp
  rw [anfCoeff_of_expansion hexp I]
  have hne : I ≠ ∅ := by
    intro h0; subst h0; simp at hI
  simp [hne]

lemma anfDegree_add_le {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    anfDegree (fun x => f x + g x) ≤ max (anfDegree f) (anfDegree g) := by
  rw [anfDegree_le_iff]
  intro I hI
  rw [anfCoeff_add]
  have hf : anfCoeff f I = 0 :=
    anfDegree_le_iff.mp le_rfl I (lt_of_le_of_lt (le_max_left _ _) hI)
  have hg : anfCoeff g I = 0 :=
    anfDegree_le_iff.mp le_rfl I (lt_of_le_of_lt (le_max_right _ _) hI)
  rw [hf, hg, add_zero]

lemma anfDegree_sum_le {n : ℕ} {α : Type*} (s : Finset α)
    (F : α → (Fin n → ZMod 2) → ZMod 2) :
    anfDegree (fun x => ∑ a ∈ s, F a x) ≤ s.sup (fun a => anfDegree (F a)) := by
  rw [anfDegree_le_iff]
  intro I hI
  rw [anfCoeff_sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hle : anfDegree (F a) ≤ s.sup (fun b => anfDegree (F b)) :=
    Finset.le_sup (f := fun b => anfDegree (F b)) ha
  exact anfDegree_le_iff.mp le_rfl I (lt_of_le_of_lt hle hI)

lemma prod_union_zmod2 {n : ℕ} (I₁ I₂ : Finset (Fin n)) (x : Fin n → ZMod 2) :
    (∏ i ∈ I₁, x i) * (∏ i ∈ I₂, x i) = ∏ i ∈ I₁ ∪ I₂, x i := by
  rw [← Finset.prod_union_inter]
  have hinter : (∏ i ∈ I₁ ∩ I₂, x i) = 1 ∨
      ((∏ i ∈ I₁ ∪ I₂, x i) = 0 ∧ (∏ i ∈ I₁ ∩ I₂, x i) = 0) := by
    by_cases h1 : ∀ i ∈ I₁ ∩ I₂, x i = 1
    · left
      exact Finset.prod_eq_one h1
    · right
      push Not at h1
      rcases h1 with ⟨i, hi, hne1⟩
      have hi0 : x i = 0 := by
        rcases zmod2_eq_zero_or_one (x i) with h0 | h1'
        · exact h0
        · exact False.elim (hne1 h1')
      have hiu : i ∈ I₁ ∪ I₂ :=
        Finset.mem_union_left I₂ (Finset.mem_inter.mp hi).1
      exact ⟨Finset.prod_eq_zero hiu hi0, Finset.prod_eq_zero hi hi0⟩
  rcases hinter with h1 | ⟨h0u, h0i⟩
  · rw [h1, mul_one]
  · rw [h0u, h0i, mul_zero]

lemma anfDegree_monomial_le {n : ℕ} (K : Finset (Fin n)) :
    anfDegree (fun x : Fin n → ZMod 2 => ∏ i ∈ K, x i) ≤ K.card := by
  rw [anfDegree_le_iff]
  intro I hI
  rw [anfCoeff_monomial]
  have hne : I ≠ K := fun h => by subst h; omega
  simp [hne]

lemma anfDegree_const_mul_le {n : ℕ} (c : ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2) :
    anfDegree (fun x => c * f x) ≤ anfDegree f := by
  rw [anfDegree_le_iff]
  intro I hI
  rw [anfCoeff_const_mul, anfDegree_le_iff.mp le_rfl I hI, mul_zero]

/-- Over `𝔽₂`, Boolean multiplication satisfies `anfDegree (f * g) ≤ anfDegree f + anfDegree g`. -/
theorem anfDegree_mul_le {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    anfDegree (fun x => f x * g x) ≤ anfDegree f + anfDegree g := by
  have hexp : (fun x => f x * g x) = fun x =>
      ∑ I₁ : Finset (Fin n), ∑ I₂ : Finset (Fin n),
        (anfCoeff f I₁ * anfCoeff g I₂) * ∏ i ∈ I₁ ∪ I₂, x i := by
    ext x
    rw [anf_eval_eq f x, anf_eval_eq g x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I₂ _ => ?_
    rw [← prod_union_zmod2 I₁ I₂ x]
    ring
  rw [hexp]
  refine le_trans (anfDegree_sum_le Finset.univ _) ?_
  rw [Finset.sup_le_iff]
  intro I₁ _
  refine le_trans (anfDegree_sum_le Finset.univ _) ?_
  rw [Finset.sup_le_iff]
  intro I₂ _
  by_cases h0 : anfCoeff f I₁ * anfCoeff g I₂ = 0
  · simp [h0, anfDegree_const]
  · have hf1 : anfCoeff f I₁ ≠ 0 := left_ne_zero_of_mul h0
    have hg1 : anfCoeff g I₂ ≠ 0 := right_ne_zero_of_mul h0
    have hc1 : I₁.card ≤ anfDegree f := le_anfDegree_of_anfCoeff_ne_zero hf1
    have hc2 : I₂.card ≤ anfDegree g := le_anfDegree_of_anfCoeff_ne_zero hg1
    refine le_trans (anfDegree_const_mul_le _ _) ?_
    refine le_trans (anfDegree_monomial_le (I₁ ∪ I₂)) ?_
    exact le_trans (Finset.card_union_le I₁ I₂) (Nat.add_le_add hc1 hc2)

lemma anfDegree_prod_le {n : ℕ} {α : Type*} (s : Finset α)
    (F : α → (Fin n → ZMod 2) → ZMod 2) :
    anfDegree (fun x => ∏ a ∈ s, F a x) ≤ ∑ a ∈ s, anfDegree (F a) := by
  induction s using Finset.cons_induction with
  | empty =>
      simp [anfDegree_const]
  | cons a s ha ih =>
      simp only [Finset.prod_cons, Finset.sum_cons]
      exact le_trans (anfDegree_mul_le (F a) (fun x => ∏ b ∈ s, F b x)) (Nat.add_le_add_left ih _)

lemma anfDegree_coord_le_one {n : ℕ} (i : Fin n) :
    anfDegree (fun x : Fin n → ZMod 2 => x i) ≤ 1 := by
  have h : (fun x : Fin n → ZMod 2 => x i) = fun x => ∏ j ∈ ({i} : Finset (Fin n)), x j := by
    ext x; simp
  rw [h]
  simpa using anfDegree_monomial_le ({i} : Finset (Fin n))

lemma anfDegree_affineForm_le_one {n : ℕ} (a : AffineForm n) :
    anfDegree a.eval ≤ 1 := by
  unfold AffineForm.eval
  refine le_trans (anfDegree_add_le _ _) ?_
  rw [max_le_iff]
  refine ⟨?_, by rw [anfDegree_const]; omega⟩
  refine le_trans (anfDegree_sum_le Finset.univ _) ?_
  rw [Finset.sup_le_iff]
  intro i _
  exact le_trans (anfDegree_const_mul_le (a.coeffs i) _) (anfDegree_coord_le_one i)

/-- Precomposing `f : 𝔽₂ᵐ → 𝔽₂` with affine forms `A : Fin m → AffineForm n` cannot increase
`anfDegree`. -/
theorem anfDegree_comp_affine_le {n m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2)
    (A : Fin m → AffineForm n) :
    anfDegree (fun x => f (fun j => (A j).eval x)) ≤ anfDegree f := by
  have hexp : (fun x => f (fun j => (A j).eval x)) = fun x =>
      ∑ I : Finset (Fin m), anfCoeff f I * ∏ j ∈ I, (A j).eval x := by
    ext x
    exact anf_eval_eq f (fun j => (A j).eval x)
  rw [hexp]
  refine le_trans (anfDegree_sum_le Finset.univ _) ?_
  rw [Finset.sup_le_iff]
  intro I _
  by_cases h0 : anfCoeff f I = 0
  · simp [h0, anfDegree_const]
  · have hcard : I.card ≤ anfDegree f := le_anfDegree_of_anfCoeff_ne_zero h0
    refine le_trans (anfDegree_const_mul_le _ _) ?_
    refine le_trans (anfDegree_prod_le I (fun j x => (A j).eval x)) ?_
    have hsum : (∑ j ∈ I, anfDegree (A j).eval) ≤ ∑ _j ∈ I, 1 :=
      Finset.sum_le_sum fun j _ => anfDegree_affineForm_le_one (A j)
    have hsum' : (∑ j ∈ I, anfDegree (A j).eval) ≤ I.card := by simpa using hsum
    exact le_trans hsum' hcard

theorem anfDegree_le_one_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    anfDegree f ≤ 1 ↔ ∃ a : AffineForm n, ∀ x, a.eval x = f x := by
  constructor
  · intro hf
    refine ⟨{ coeffs := fun i => anfCoeff f {i}, const := anfCoeff f ∅ }, fun x => ?_⟩
    unfold AffineForm.eval
    rw [anf_eval_eq f x]
    symm
    have hsplit : (Finset.univ : Finset (Finset (Fin n))) =
        insert (∅ : Finset (Fin n)) (Finset.univ.erase ∅) := by
      rw [Finset.insert_erase (Finset.mem_univ ∅)]
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase ∅ _), Finset.prod_empty, mul_one, add_comm]
    congr 1
    have himg : (Finset.univ : Finset (Fin n)).image (fun i => ({i} : Finset (Fin n))) ⊆
        Finset.univ.erase ∅ := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty i, Finset.mem_univ _⟩
    rw [← Finset.sum_subset himg]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun i _ => by simp
      · intro i₁ _ i₂ _ hEq
        exact Finset.singleton_injective hEq
    · intro I hI hnot
      have hne0 : I ≠ ∅ := (Finset.mem_erase.mp hI).1
      have hgt1 : 1 < I.card := by
        by_contra hle1
        have hpos : 0 < I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
        have hc1 : I.card = 1 := by omega
        rcases Finset.card_eq_one.mp hc1 with ⟨i, rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      rw [anfDegree_le_iff.mp hf I hgt1, zero_mul]
  · rintro ⟨a, ha⟩
    have hfun : f = a.eval := funext fun x => (ha x).symm
    rw [hfun]
    exact anfDegree_affineForm_le_one a

theorem anfDegree_boolQuadPoly_le_two {m : ℕ} (Q : BoolQuadPoly m) :
    anfDegree Q.eval ≤ 2 := by
  unfold BoolQuadPoly.eval
  refine le_trans (anfDegree_add_le _ _) ?_
  rw [max_le_iff]
  constructor
  · refine le_trans (anfDegree_add_le _ _) ?_
    rw [max_le_iff]
    refine ⟨by rw [anfDegree_const]; omega, ?_⟩
    refine le_trans (anfDegree_sum_le Finset.univ _) ?_
    rw [Finset.sup_le_iff]
    intro i _
    exact le_trans (anfDegree_const_mul_le _ _) (le_trans (anfDegree_coord_le_one i) (by omega))
  · refine le_trans (anfDegree_sum_le Finset.univ _) ?_
    rw [Finset.sup_le_iff]
    intro i _
    refine le_trans (anfDegree_sum_le Finset.univ _) ?_
    rw [Finset.sup_le_iff]
    intro j _
    have hmul : (fun z : Fin m → ZMod 2 => Q.quad i j * z i * z j) =
        fun z => Q.quad i j * (z i * z j) := by ext z; ring
    rw [hmul]
    refine le_trans (anfDegree_const_mul_le _ _) ?_
    refine le_trans (anfDegree_mul_le (fun z => z i) (fun z => z j)) ?_
    have hi := anfDegree_coord_le_one i
    have hj := anfDegree_coord_le_one j
    omega

/-- Every Boolean function of ANF degree `≤ 2` is realized by a canonical upper-triangular
`BoolQuadPoly`. -/
theorem exists_boolQuadPoly_of_anfDegree_le_two {m : ℕ} {f : (Fin m → ZMod 2) → ZMod 2}
    (hf : anfDegree f ≤ 2) :
    ∃ Q : BoolQuadPoly m,
      (∀ i j : Fin m, ¬ i < j → Q.quad i j = 0) ∧ ∀ z, Q.eval z = f z := by
  refine ⟨{
    const := anfCoeff f ∅
    lin := fun i => anfCoeff f {i}
    quad := fun i j => if i < j then anfCoeff f {i, j} else 0
  }, fun i j hij => by simp [hij], fun z => ?_⟩
  unfold BoolQuadPoly.eval
  rw [anf_eval_eq f z]
  let S0 : Finset (Finset (Fin m)) := {∅}
  let S1 : Finset (Finset (Fin m)) := Finset.univ.filter fun I : Finset (Fin m) => I.card = 1
  let S2 : Finset (Finset (Fin m)) := Finset.univ.filter fun I : Finset (Fin m) => I.card = 2
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro I h0 h1
    rw [Finset.mem_singleton] at h0
    subst h0
    exact absurd (Finset.mem_filter.mp h1).2 (by simp)
  have hdisj01_2 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro I h01 h2
    have hc2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · rw [Finset.mem_singleton] at h0; subst h0; simp at hc2
    · have hc1 := (Finset.mem_filter.mp h1).2; omega
  have hsub : S0 ∪ S1 ∪ S2 ⊆ (Finset.univ : Finset (Finset (Fin m))) := Finset.subset_univ _
  symm
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_union hdisj01_2, Finset.sum_union hdisj01]
    congr 1
    · congr 1
      · simp [S0]
      · have himg1 : S1 = (Finset.univ : Finset (Fin m)).image (fun i => ({i} : Finset (Fin m))) := by
          ext I
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hc; rcases Finset.card_eq_one.mp hc with ⟨i, rfl⟩; exact ⟨i, rfl⟩
          · rintro ⟨i, rfl⟩; simp
        rw [himg1, Finset.sum_image]
        · refine Finset.sum_congr rfl fun i _ => by simp
        · intro i₁ _ i₂ _ hEq; exact Finset.singleton_injective hEq
    · let pairs : Finset (Fin m × Fin m) :=
        Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2
      have hS2_eq : S2 = pairs.image (fun p => ({p.1, p.2} : Finset (Fin m))) := by
        ext I
        simp only [S2, pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.exists]
        constructor
        · intro hc2
          rcases Finset.card_eq_two.mp hc2 with ⟨a, b, hab, rfl⟩
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨a, b, hlt, rfl⟩
          · refine ⟨b, a, hgt, ?_⟩
            exact Finset.pair_comm b a
        · rintro ⟨a, b, hlt, rfl⟩
          exact Finset.card_pair (ne_of_lt hlt)
      rw [hS2_eq, Finset.sum_image]
      · have hpair_sum :
            (∑ i : Fin m, ∑ j : Fin m,
              (if i < j then anfCoeff f {i, j} else 0) * z i * z j) =
            ∑ p ∈ pairs, anfCoeff f {p.1, p.2} * (z p.1 * z p.2) := by
          have hprod : (∑ p : Fin m × Fin m,
              (if p.1 < p.2 then anfCoeff f {p.1, p.2} else 0) * z p.1 * z p.2) =
              ∑ i : Fin m, ∑ j : Fin m,
                (if i < j then anfCoeff f {i, j} else 0) * z i * z j :=
            Fintype.sum_prod_type fun p : Fin m × Fin m =>
              (if p.1 < p.2 then anfCoeff f {p.1, p.2} else 0) * z p.1 * z p.2
          rw [← hprod, ← Finset.sum_subset (Finset.subset_univ pairs)]
          · refine Finset.sum_congr rfl fun p hp => ?_
            have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
            simp only [hlt, ↓reduceIte]
            ring
          · intro p _ hp
            have hnot : ¬ p.1 < p.2 := fun hlt =>
              hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlt⟩)
            simp [hnot]
        rw [hpair_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
        rw [Finset.prod_pair hne]
      · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hEq
        dsimp only at hEq
        have h1 : a₁ < b₁ := (Finset.mem_filter.mp hp₁).2
        have h2 : a₂ < b₂ := (Finset.mem_filter.mp hp₂).2
        have hm1 : a₁ ∈ ({a₂, b₂} : Finset (Fin m)) := by
          rw [← hEq]; exact Finset.mem_insert_self _ _
        have hm2 : b₁ ∈ ({a₂, b₂} : Finset (Fin m)) := by
          rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        have ha : a₁ = a₂ := by
          rcases hm1 with rfl | rfl
          · rfl
          · rcases hm2 with rfl | rfl
            · exact False.elim (lt_asymm h1 h2)
            · exact False.elim (lt_irrefl _ h1)
        subst ha
        have hb : b₁ = b₂ := by
          rcases hm2 with rfl | rfl
          · exact False.elim (lt_irrefl _ h1)
          · rfl
        subst hb
        rfl
  · intro I _ hnot
    have hgt2 : 2 < I.card := by
      by_contra hle2
      have hcases : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · rw [Finset.card_eq_zero] at h0
        exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h0)))
      · exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ I, h1⟩)))
      · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ I, h2⟩))
    rw [anfDegree_le_iff.mp hf I hgt2, zero_mul]

/-! ## Polarization Matrix and Dickson Symplectic Decomposition Over `𝔽₂` -/

lemma BoolQuadPoly.polarMat_apply {m : ℕ} (Q : BoolQuadPoly m) (i j : Fin m) :
    Q.polarMat i j = if i = j then 0 else Q.quad i j + Q.quad j i := by
  unfold BoolQuadPoly.polarMat
  split_ifs with hij
  · subst hij
    have h0 : (Pi.single i (1 : ZMod 2) + Pi.single i 1 : Fin m → ZMod 2) = 0 := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [zmod2_add_self]
      · simp [Pi.single_eq_of_ne hki]
    rw [h0]
    have h1 := zmod2_add_self (Q.eval 0)
    have h2 := zmod2_add_self (Q.eval (Pi.single i 1))
    calc Q.eval 0 + Q.eval (Pi.single i 1) + Q.eval (Pi.single i 1) + Q.eval 0
        = (Q.eval 0 + Q.eval 0) + (Q.eval (Pi.single i 1) + Q.eval (Pi.single i 1)) := by ring
      _ = 0 := by rw [h1, h2, add_zero]
  · have eval_zero : Q.eval 0 = Q.const := by simp [BoolQuadPoly.eval]
    have eval_single : ∀ a : Fin m, Q.eval (Pi.single a 1) = Q.const + Q.lin a + Q.quad a a := by
      intro a
      unfold BoolQuadPoly.eval
      congr 1
      · congr 1
        rw [Finset.sum_eq_single a]
        · simp
        · intro k _ hka; simp [Pi.single_eq_of_ne hka]
        · simp
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro k _ hka; simp [Pi.single_eq_of_ne hka]
          · simp
        · intro k _ hka
          exact Finset.sum_eq_zero fun l _ => by simp [Pi.single_eq_of_ne hka]
        · simp
    let eij : Fin m → ZMod 2 := Pi.single i 1 + Pi.single j 1
    have heij_i : eij i = 1 := by
      dsimp [eij]; simp [Pi.single_eq_of_ne hij]
    have heij_j : eij j = 1 := by
      dsimp [eij]; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    have heij_other : ∀ k : Fin m, k ≠ i → k ≠ j → eij k = 0 := by
      intro k hki hkj; dsimp [eij]; simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
    have eval_pair : Q.eval eij =
        Q.const + (Q.lin i + Q.lin j) +
          (Q.quad i i + Q.quad i j + Q.quad j i + Q.quad j j) := by
      unfold BoolQuadPoly.eval
      have hlin : (∑ k : Fin m, Q.lin k * eij k) = Q.lin i + Q.lin j := by
        rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hij, heij_i, heij_j, mul_one, mul_one]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [heij_other k hk.1 hk.2, mul_zero]
      have hquad : (∑ a : Fin m, ∑ b : Fin m, Q.quad a b * eij a * eij b) =
          Q.quad i i + Q.quad i j + Q.quad j i + Q.quad j j := by
        rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hij]
          have hrow : ∀ a : Fin m,
              (∑ b : Fin m, Q.quad a b * eij a * eij b) =
              Q.quad a i * eij a + Q.quad a j * eij a := by
            intro a
            rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hij, heij_i, heij_j, mul_one, mul_one]
            · intro b _ hb
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
              rw [heij_other b hb.1 hb.2, mul_zero]
          rw [hrow i, hrow j, heij_i, heij_j]
          ring
        · intro a _ ha
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [heij_other a ha.1 ha.2, mul_zero, zero_mul]
      rw [hlin, hquad]
    change Q.eval eij + Q.eval (Pi.single i 1) + Q.eval (Pi.single j 1) + Q.eval 0 = _
    rw [eval_pair, eval_single i, eval_single j, eval_zero]
    have hc := zmod2_add_self Q.const
    have hli := zmod2_add_self (Q.lin i)
    have hlj := zmod2_add_self (Q.lin j)
    have hqii := zmod2_add_self (Q.quad i i)
    have hqjj := zmod2_add_self (Q.quad j j)
    calc (Q.const + (Q.lin i + Q.lin j) +
            (Q.quad i i + Q.quad i j + Q.quad j i + Q.quad j j)) +
          (Q.const + Q.lin i + Q.quad i i) +
          (Q.const + Q.lin j + Q.quad j j) + Q.const
        = (Q.const + Q.const) + (Q.const + Q.const) +
            (Q.lin i + Q.lin i) + (Q.lin j + Q.lin j) +
            (Q.quad i i + Q.quad i i) + (Q.quad j j + Q.quad j j) +
            (Q.quad i j + Q.quad j i) := by ring
      _ = Q.quad i j + Q.quad j i := by
            rw [hc, hli, hlj, hqii, hqjj]
            ring

lemma BoolQuadPoly.polarMat_symm {m : ℕ} (Q : BoolQuadPoly m) (i j : Fin m) :
    Q.polarMat i j = Q.polarMat j i := by
  rw [Q.polarMat_apply, Q.polarMat_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', add_comm]

lemma BoolQuadPoly.polarMat_bilin {m : ℕ} (Q : BoolQuadPoly m) (u v : Fin m → ZMod 2) :
    Q.eval (u + v) + Q.eval u + Q.eval v + Q.eval 0 =
      ∑ i : Fin m, ∑ j : Fin m, u i * Q.polarMat i j * v j := by
  have heval0 : Q.eval 0 = Q.const := by simp [BoolQuadPoly.eval]
  rw [heval0]
  unfold BoolQuadPoly.eval
  have hconst : Q.const + Q.const + Q.const + Q.const = 0 := by
    calc Q.const + Q.const + Q.const + Q.const
        = (Q.const + Q.const) + (Q.const + Q.const) := by ring
      _ = 0 := by rw [zmod2_add_self]
  have hlin : (∑ i : Fin m, Q.lin i * (u i + v i)) +
      (∑ i : Fin m, Q.lin i * u i) + (∑ i : Fin m, Q.lin i * v i) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    calc Q.lin i * (u i + v i) + Q.lin i * u i + Q.lin i * v i
        = (Q.lin i * u i + Q.lin i * u i) + (Q.lin i * v i + Q.lin i * v i) := by ring
      _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]
  have hquad :
      (∑ i : Fin m, ∑ j : Fin m, Q.quad i j * (u i + v i) * (u j + v j)) +
      (∑ i : Fin m, ∑ j : Fin m, Q.quad i j * u i * u j) +
      (∑ i : Fin m, ∑ j : Fin m, Q.quad i j * v i * v j) =
      (∑ i : Fin m, ∑ j : Fin m, Q.quad i j * u i * v j) +
      (∑ i : Fin m, ∑ j : Fin m, Q.quad i j * v i * u j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc Q.quad i j * (u i + v i) * (u j + v j) + Q.quad i j * u i * u j + Q.quad i j * v i * v j
        = (Q.quad i j * u i * u j + Q.quad i j * u i * u j) +
            (Q.quad i j * v i * v j + Q.quad i j * v i * v j) +
            (Q.quad i j * u i * v j + Q.quad i j * v i * u j) := by ring
      _ = Q.quad i j * u i * v j + Q.quad i j * v i * u j := by
            rw [zmod2_add_self, zmod2_add_self]
            ring
  have hswap : (∑ i : Fin m, ∑ j : Fin m, Q.quad i j * v i * u j) =
      ∑ i : Fin m, ∑ j : Fin m, Q.quad j i * u i * v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  calc (Q.const + (∑ i, Q.lin i * (u i + v i)) + ∑ i, ∑ j, Q.quad i j * (u i + v i) * (u j + v j)) +
        (Q.const + (∑ i, Q.lin i * u i) + ∑ i, ∑ j, Q.quad i j * u i * u j) +
        (Q.const + (∑ i, Q.lin i * v i) + ∑ i, ∑ j, Q.quad i j * v i * v j) + Q.const
      = (Q.const + Q.const + Q.const + Q.const) +
          ((∑ i, Q.lin i * (u i + v i)) + (∑ i, Q.lin i * u i) + (∑ i, Q.lin i * v i)) +
          ((∑ i, ∑ j, Q.quad i j * (u i + v i) * (u j + v j)) +
            (∑ i, ∑ j, Q.quad i j * u i * u j) +
            (∑ i, ∑ j, Q.quad i j * v i * v j)) := by ring
    _ = (∑ i : Fin m, ∑ j : Fin m, Q.quad i j * u i * v j) +
          (∑ i : Fin m, ∑ j : Fin m, Q.quad j i * u i * v j) := by
          rw [hconst, hlin, hquad, hswap, zero_add, zero_add]
    _ = ∑ i : Fin m, ∑ j : Fin m, (Q.quad i j + Q.quad j i) * u i * v j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin m, ∑ j : Fin m, u i * Q.polarMat i j * v j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Q.polarMat_apply]
          split_ifs with hij
          · subst hij
            rw [zmod2_add_self]
            ring
          · ring

/-- **Dickson's Symplectic Decomposition Theorem Over `𝔽₂`**:
Every quadratic Boolean polynomial `Q : BoolQuadPoly m` decomposes as an affine form `a₀` plus
`ρ` products of affine forms `(L k).eval z * (R k).eval z`, where `2 * ρ = Q.polarMat.rank`
(hence `ρ = Q.polarMat.rank / 2 ≤ m / 2` and `Q.polarMat.rank` is always even). -/
theorem dickson_symplectic_decomposition {m : ℕ} (Q : BoolQuadPoly m) :
    ∃ (ρ : ℕ) (a₀ : AffineForm m) (L R : Fin ρ → AffineForm m),
      2 * ρ = Q.polarMat.rank ∧
      ∀ z : Fin m → ZMod 2,
        Q.eval z = a₀.eval z + ∑ k : Fin ρ, (L k).eval z * (R k).eval z := by
  suffices hmain : ∀ (rk : ℕ) (Q : BoolQuadPoly m), Q.polarMat.rank = rk →
      ∃ (ρ : ℕ) (a₀ : AffineForm m) (L R : Fin ρ → AffineForm m),
        2 * ρ = rk ∧
        ∀ z : Fin m → ZMod 2,
          Q.eval z = a₀.eval z + ∑ k : Fin ρ, (L k).eval z * (R k).eval z from
    hmain Q.polarMat.rank Q rfl
  intro rk
  induction rk using Nat.strong_induction_on with
  | h rk ih =>
    intro Q hrk
    let B := Q.polarMat
    by_cases hB0 : B = 0
    · have hrk0 : rk = 0 := by
        rw [← hrk]; change B.rank = 0; rw [hB0, Matrix.rank_zero]
      refine ⟨0, { coeffs := fun i => Q.eval (Pi.single i 1) + Q.eval 0, const := Q.eval 0 },
        Fin.elim0, Fin.elim0, by omega, fun z => ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      unfold AffineForm.eval
      have hadd : ∀ u v : Fin m → ZMod 2,
          (Q.eval (u + v) + Q.eval 0) = (Q.eval u + Q.eval 0) + (Q.eval v + Q.eval 0) := by
        intro u v
        have hb := Q.polarMat_bilin u v
        change Q.eval (u + v) + Q.eval u + Q.eval v + Q.eval 0 =
          ∑ i, ∑ j, u i * B i j * v j at hb
        rw [hB0] at hb
        simp only [Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero] at hb
        have hu := zmod2_add_self (Q.eval u)
        have hv := zmod2_add_self (Q.eval v)
        have h0 := zmod2_add_self (Q.eval 0)
        calc Q.eval (u + v) + Q.eval 0
            = Q.eval (u + v) + Q.eval 0 + (Q.eval u + Q.eval u) +
                (Q.eval v + Q.eval v) + (Q.eval 0 + Q.eval 0) := by
                rw [hu, hv, h0]; ring
          _ = (Q.eval (u + v) + Q.eval u + Q.eval v + Q.eval 0) +
                ((Q.eval u + Q.eval 0) + (Q.eval v + Q.eval 0)) := by ring
          _ = (Q.eval u + Q.eval 0) + (Q.eval v + Q.eval 0) := by
                rw [hb, zero_add]
      let φ : (Fin m → ZMod 2) → ZMod 2 := fun u => Q.eval u + Q.eval 0
      have hφ0 : φ 0 = 0 := zmod2_add_self (Q.eval 0)
      have hφ_sum : ∀ (s : Finset (Fin m)),
          φ (∑ i ∈ s, z i • Pi.single i 1) = ∑ i ∈ s, φ (Pi.single i 1) * z i := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [hφ0]
        | cons a s ha ihs =>
            rw [Finset.sum_cons, Finset.sum_cons]
            dsimp only [φ] at ihs ⊢
            have hstep := hadd (z a • Pi.single a 1) (∑ x ∈ s, z x • Pi.single x 1)
            rw [hstep, ihs]
            congr 1
            rcases zmod2_eq_zero_or_one (z a) with h0 | h1
            · rw [h0, zero_smul, zmod2_add_self, mul_zero]
            · rw [h1, one_smul, mul_one]
      have hz_eq : (∑ i : Fin m, z i • Pi.single i (1 : ZMod 2)) = z := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      have hfinal := hφ_sum Finset.univ
      rw [hz_eq] at hfinal
      calc Q.eval z
          = Q.eval z + (Q.eval 0 + Q.eval 0) := by rw [zmod2_add_self, add_zero]
        _ = φ z + Q.eval 0 := by dsimp [φ]; ring
        _ = (∑ i : Fin m, (Q.eval (Pi.single i 1) + Q.eval 0) * z i) + Q.eval 0 := by
              rw [hfinal]
    · have hex : ∃ i₀ j₀ : Fin m, B i₀ j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hB0 (Matrix.ext hall)
      rcases hex with ⟨i₀, j₀, hBij_ne⟩
      have hBij : B i₀ j₀ = 1 := by
        rcases zmod2_eq_zero_or_one (B i₀ j₀) with h0 | h1
        · exact False.elim (hBij_ne h0)
        · exact h1
      have hBji : B j₀ i₀ = 1 := by
        dsimp [B] at hBij ⊢
        rw [Q.polarMat_symm j₀ i₀, hBij]
      have hij_ne : i₀ ≠ j₀ := by
        intro hEq
        subst hEq
        have hdiag : B i₀ i₀ = 0 := by
          dsimp [B]; rw [Q.polarMat_apply]; simp
        rw [hdiag] at hBij
        exact zero_ne_one hBij
      let αForm : AffineForm m := { coeffs := fun k => B j₀ k, const := 0 }
      let βForm : AffineForm m := { coeffs := fun k => B i₀ k, const := 0 }
      let Q' : BoolQuadPoly m := {
        const := Q.const
        lin := Q.lin
        quad := fun i j => Q.quad i j + B j₀ i * B i₀ j
      }
      have hQ'_eval : ∀ z : Fin m → ZMod 2,
          Q'.eval z = Q.eval z + αForm.eval z * βForm.eval z := by
        intro z
        unfold BoolQuadPoly.eval AffineForm.eval
        dsimp only [Q', αForm, βForm]
        rw [add_zero, add_zero]
        have hprod : (∑ i : Fin m, B j₀ i * z i) * (∑ j : Fin m, B i₀ j * z j) =
            ∑ i : Fin m, ∑ j : Fin m, (B j₀ i * B i₀ j) * z i * z j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hprod]
        have hsplit : (∑ i : Fin m, ∑ j : Fin m,
            (Q.quad i j + B j₀ i * B i₀ j) * z i * z j) =
            (∑ i : Fin m, ∑ j : Fin m, Q.quad i j * z i * z j) +
              ∑ i : Fin m, ∑ j : Fin m, (B j₀ i * B i₀ j) * z i * z j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit]
        ring
      have hQ_from_Q' : ∀ z : Fin m → ZMod 2,
          Q.eval z = Q'.eval z + αForm.eval z * βForm.eval z := by
        intro z
        rw [hQ'_eval z, add_assoc, zmod2_add_self, add_zero]
      let B' := Q'.polarMat
      have hB'_entry : ∀ i j : Fin m, B' i j = B i j + (B j₀ i * B i₀ j + B i₀ i * B j₀ j) := by
        intro i j
        dsimp [B', B]
        rw [Q'.polarMat_apply, Q.polarMat_apply]
        split_ifs with hij
        · subst hij
          rw [zero_add]
          symm
          calc B j₀ i * B i₀ i + B i₀ i * B j₀ i
              = B j₀ i * B i₀ i + B j₀ i * B i₀ i := by ring
            _ = 0 := zmod2_add_self _
        · dsimp only [Q']
          ring
      let T : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) := Matrix.mulVecLin B
      let T' : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) := Matrix.mulVecLin B'
      let e_i : Fin m → ZMod 2 := Pi.single i₀ 1
      let e_j : Fin m → ZMod 2 := Pi.single j₀ 1
      let P : Submodule (ZMod 2) (Fin m → ZMod 2) := Submodule.span (ZMod 2) {e_i, e_j}
      have hmul_single : ∀ (k r : Fin m), (B.mulVec (Pi.single k 1)) r = B r k := by
        intro k r
        change ∑ x : Fin m, B r x * (Pi.single k (1 : ZMod 2) : Fin m → ZMod 2) x = B r k
        rw [Finset.sum_eq_single k]
        · simp
        · intro x _ hxk; simp [Pi.single_eq_of_ne hxk]
        · simp
      have hBii : B i₀ i₀ = 0 := by dsimp [B]; rw [Q.polarMat_apply]; simp
      have hBjj : B j₀ j₀ = 0 := by dsimp [B]; rw [Q.polarMat_apply]; simp
      have hmulVec_B' : ∀ z : Fin m → ZMod 2, ∀ a : Fin m,
          (B'.mulVec z) a = (B.mulVec z) a + B j₀ a * (B.mulVec z) i₀ +
            B i₀ a * (B.mulVec z) j₀ := by
        intro z a
        simp only [Matrix.mulVec, dotProduct, hB'_entry]
        calc (∑ k : Fin m, (B a k + (B j₀ a * B i₀ k + B i₀ a * B j₀ k)) * z k)
            = (∑ k, B a k * z k) + (∑ k, B j₀ a * (B i₀ k * z k)) +
                (∑ k, B i₀ a * (B j₀ k * z k)) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = (∑ k, B a k * z k) + B j₀ a * (∑ k, B i₀ k * z k) +
                B i₀ a * (∑ k, B j₀ k * z k) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hei_ker : e_i ∈ LinearMap.ker T' := by
        rw [LinearMap.mem_ker]
        ext a
        change (B'.mulVec e_i) a = 0
        rw [hmulVec_B' e_i a]
        have h1 : ∀ r : Fin m, (B.mulVec e_i) r = B r i₀ := hmul_single i₀
        rw [h1 a, h1 i₀, h1 j₀, hBii, hBji, mul_zero, add_zero, mul_one]
        have hsym : B a i₀ = B i₀ a := Q.polarMat_symm a i₀
        rw [hsym, zmod2_add_self]
      have hej_ker : e_j ∈ LinearMap.ker T' := by
        rw [LinearMap.mem_ker]
        ext a
        change (B'.mulVec e_j) a = 0
        rw [hmulVec_B' e_j a]
        have h1 : ∀ r : Fin m, (B.mulVec e_j) r = B r j₀ := hmul_single j₀
        rw [h1 a, h1 i₀, h1 j₀, hBij, hBjj, mul_one, mul_zero, add_zero]
        have hsym : B a j₀ = B j₀ a := Q.polarMat_symm a j₀
        rw [hsym, zmod2_add_self]
      have hP_le : P ≤ LinearMap.ker T' := by
        rw [Submodule.span_le]
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hsingle
        · exact hei_ker
        · rw [Set.mem_singleton_iff.mp hsingle]; exact hej_ker
      have hker_le : LinearMap.ker T ≤ LinearMap.ker T' := by
        intro z hz
        rw [LinearMap.mem_ker] at hz ⊢
        ext a
        change (B'.mulVec z) a = 0
        rw [hmulVec_B' z a]
        have hz_apply : ∀ r : Fin m, (B.mulVec z) r = 0 := fun r => congrFun hz r
        rw [hz_apply a, hz_apply i₀, hz_apply j₀]
        simp
      have hsup_eq : P ⊔ LinearMap.ker T = LinearMap.ker T' := by
        apply le_antisymm (sup_le hP_le hker_le)
        intro z hz
        rw [LinearMap.mem_ker] at hz
        let c_i : ZMod 2 := (B.mulVec z) j₀
        let c_j : ZMod 2 := (B.mulVec z) i₀
        let p : Fin m → ZMod 2 := c_i • e_i + c_j • e_j
        let w : Fin m → ZMod 2 := z + p
        have hp_mem : p ∈ P :=
          Submodule.add_mem P
            (Submodule.smul_mem P c_i (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem P c_j (Submodule.subset_span
              (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        have hw_kerT' : w ∈ LinearMap.ker T' :=
          Submodule.add_mem _ hz (hP_le hp_mem)
        have hw_i0 : (B.mulVec w) i₀ = 0 := by
          have hmul_add : B.mulVec w = B.mulVec z + c_i • B.mulVec e_i + c_j • B.mulVec e_j := by
            dsimp [w, p]
            rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
              add_assoc]
          have hval := congrFun hmul_add i₀
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hval
          have hei_i0 : (B.mulVec e_i) i₀ = B i₀ i₀ := by exact hmul_single i₀ _
          have hej_i0 : (B.mulVec e_j) i₀ = B i₀ j₀ := by exact hmul_single j₀ _
          rw [hei_i0, hej_i0, hBii, hBij, mul_zero, add_zero, mul_one] at hval
          rw [hval]
          exact zmod2_add_self ((B.mulVec z) i₀)
        have hw_j0 : (B.mulVec w) j₀ = 0 := by
          have hmul_add : B.mulVec w = B.mulVec z + c_i • B.mulVec e_i + c_j • B.mulVec e_j := by
            dsimp [w, p]
            rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
              add_assoc]
          have hval := congrFun hmul_add j₀
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hval
          have hei_j0 : (B.mulVec e_i) j₀ = B j₀ i₀ := by exact hmul_single i₀ _
          have hej_j0 : (B.mulVec e_j) j₀ = B j₀ j₀ := by exact hmul_single j₀ _
          rw [hei_j0, hej_j0, hBji, hBjj, mul_one, mul_zero, add_zero] at hval
          rw [hval]
          exact zmod2_add_self ((B.mulVec z) j₀)
        have hw_kerT : w ∈ LinearMap.ker T := by
          rw [LinearMap.mem_ker] at hw_kerT' ⊢
          ext a
          have ha' : (B'.mulVec w) a = 0 := congrFun hw_kerT' a
          rw [hmulVec_B' w a, hw_i0, hw_j0, mul_zero, mul_zero, add_zero, add_zero] at ha'
          exact ha'
        have hz_sum : z = p + w := by
          dsimp [w]
          ext k
          simp only [Pi.add_apply]
          calc z k = (p k + p k) + z k := by rw [zmod2_add_self, zero_add]
            _ = p k + (z k + p k) := by ring
        rw [hz_sum]
        exact Submodule.add_mem_sup hp_mem hw_kerT
      have hinf_bot : P ⊓ LinearMap.ker T = ⊥ := by
        rw [eq_bot_iff]
        intro v hv
        rcases hv with ⟨hvP, hvK⟩
        change v ∈ Submodule.span (ZMod 2) {e_i, e_j} at hvP
        rw [Submodule.mem_span_pair] at hvP
        rcases hvP with ⟨a, b, rfl⟩
        change T (a • e_i + b • e_j) = 0 at hvK
        have hv_i0 := congrFun hvK i₀
        have hv_j0 := congrFun hvK j₀
        change (B.mulVec (a • e_i + b • e_j)) i₀ = 0 at hv_i0
        change (B.mulVec (a • e_i + b • e_j)) j₀ = 0 at hv_j0
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hv_i0 hv_j0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv_i0 hv_j0
        have hei_i0 : (B.mulVec e_i) i₀ = B i₀ i₀ := by exact hmul_single i₀ _
        have hej_i0 : (B.mulVec e_j) i₀ = B i₀ j₀ := by exact hmul_single j₀ _
        have hei_j0 : (B.mulVec e_i) j₀ = B j₀ i₀ := by exact hmul_single i₀ _
        have hej_j0 : (B.mulVec e_j) j₀ = B j₀ j₀ := by exact hmul_single j₀ _
        rw [hei_i0, hej_i0, hBii, hBij, mul_zero, zero_add, mul_one] at hv_i0
        rw [hei_j0, hej_j0, hBji, hBjj, mul_one, mul_zero, add_zero] at hv_j0
        rw [hv_j0, hv_i0, zero_smul, zero_smul, add_zero]
        exact Submodule.zero_mem ⊥
      have hdimP : Module.finrank (ZMod 2) P = 2 := by
        let φP : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] P := {
          toFun := fun ab => ⟨ab.1 • e_i + ab.2 • e_j,
            Submodule.add_mem P
              (Submodule.smul_mem P ab.1 (Submodule.subset_span (Set.mem_insert _ _)))
              (Submodule.smul_mem P ab.2 (Submodule.subset_span
                (Set.mem_insert_of_mem _ (Set.mem_singleton _))))⟩
          map_add' := fun x y => by ext k; simp [add_mul]; ring
          map_smul' := fun c x => by ext k; simp [mul_assoc]
        }
        have hbij : Function.Bijective φP := by
          refine ⟨?_, ?_⟩
          · intro x y hxy
            have hval : x.1 • e_i + x.2 • e_j = y.1 • e_i + y.2 • e_j :=
              congrArg Subtype.val hxy
            have hi := congrFun hval i₀
            have hj := congrFun hval j₀
            simp [e_i, e_j, Pi.single_eq_of_ne hij_ne, Pi.single_eq_of_ne (Ne.symm hij_ne)] at hi hj
            exact Prod.ext hi hj
          · rintro ⟨v, hv⟩
            rw [Submodule.mem_span_pair] at hv
            rcases hv with ⟨a, b, rfl⟩
            exact ⟨(a, b), rfl⟩
        have heq := LinearEquiv.ofBijective φP hbij
        rw [← heq.finrank_eq, Module.finrank_prod, Module.finrank_self]
      have hker_dim :
          Module.finrank (ZMod 2) (LinearMap.ker T') =
            2 + Module.finrank (ZMod 2) (LinearMap.ker T) := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq P (LinearMap.ker T)
        rw [hsup_eq, hinf_bot, finrank_bot, add_zero, hdimP] at h
        exact h
      have hV_dim : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by
        simp
      have hrn_T := LinearMap.finrank_range_add_finrank_ker T
      have hrn_T' := LinearMap.finrank_range_add_finrank_ker T'
      have hrk_T : Module.finrank (ZMod 2) (LinearMap.range T) = rk := by
        rw [← hrk]; rfl
      have hrk_T' : B'.rank + 2 = rk := by
        have h1 : Module.finrank (ZMod 2) (LinearMap.range T') = B'.rank := rfl
        rw [hV_dim] at hrn_T hrn_T'
        omega
      obtain ⟨ρ', a₀, L', R', h2ρ', hQ'_decomp⟩ := ih B'.rank (by omega) Q' rfl
      refine ⟨ρ' + 1, a₀,
        Fin.snoc L' αForm, Fin.snoc R' βForm, by omega, fun z => ?_⟩
      rw [hQ_from_Q' z, hQ'_decomp z, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      ring

/-- An alternating `(n + r) × (n + r)` matrix over `𝔽₂` whose top-left `n × n` block vanishes has
rank at most `2 * r`. -/
lemma polarMat_rank_le_two_mul_of_topLeft_zero {n r : ℕ} (Q : BoolQuadPoly (n + r))
    (h0 : ∀ i j : Fin n, Q.polarMat (Fin.castAdd r i) (Fin.castAdd r j) = 0) :
    Q.polarMat.rank ≤ 2 * r := by
  let B := Q.polarMat
  let T : (Fin (n + r) → ZMod 2) →ₗ[ZMod 2] (Fin (n + r) → ZMod 2) := Matrix.mulVecLin B
  let Φ : (Fin (n + r) → ZMod 2) →ₗ[ZMod 2] ((Fin r → ZMod 2) × (Fin r → ZMod 2)) := {
    toFun := fun z => (fun k => z (Fin.natAdd n k), fun k => (B.mulVec z) (Fin.natAdd n k))
    map_add' := fun x y => by
      ext k <;> simp [Matrix.mulVec_add]
    map_smul' := fun c x => by
      ext k <;> simp [Matrix.mulVec_smul]
  }
  have hker_le : LinearMap.ker Φ ≤ LinearMap.ker T := by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    have hz1 : ∀ k : Fin r, z (Fin.natAdd n k) = 0 := congrFun (congrArg Prod.fst hz)
    have hz2 : ∀ k : Fin r, (B.mulVec z) (Fin.natAdd n k) = 0 := congrFun (congrArg Prod.snd hz)
    ext idx
    refine Fin.addCases (fun i => ?_) (fun k => hz2 k) idx
    change ∑ u : Fin (n + r), B (Fin.castAdd r i) u * z u = 0
    rw [Fin.sum_univ_add]
    have hleft : (∑ j : Fin n, B (Fin.castAdd r i) (Fin.castAdd r j) * z (Fin.castAdd r j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by dsimp only [B]; rw [h0 i j, zero_mul]
    have hright : (∑ k : Fin r, B (Fin.castAdd r i) (Fin.natAdd n k) * z (Fin.natAdd n k)) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hz1 k, mul_zero]
    rw [hleft, hright, add_zero]
  have hcod_dim : Module.finrank (ZMod 2) ((Fin r → ZMod 2) × (Fin r → ZMod 2)) = 2 * r := by
    rw [Module.finrank_prod]
    simp
    omega
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ 2 * r := by
    rw [← hcod_dim]
    exact Submodule.finrank_le (LinearMap.range Φ)
  have hker_dim_le :
      Module.finrank (ZMod 2) (LinearMap.ker Φ) ≤ Module.finrank (ZMod 2) (LinearMap.ker T) :=
    Submodule.finrank_mono hker_le
  have hrn_Φ := LinearMap.finrank_range_add_finrank_ker Φ
  have hrn_T := LinearMap.finrank_range_add_finrank_ker T
  have hrk : Module.finrank (ZMod 2) (LinearMap.range T) = Q.polarMat.rank := rfl
  omega

/-- A single product of two affine forms `L * R` has polarization half-rank `≤ 1`. -/
lemma polarMat_halfRank_le_one_of_mul_affine {m : ℕ} (L R : AffineForm m) :
    (BoolQuadPoly.mk (L.const * R.const)
      (fun i => L.coeffs i * R.const + L.const * R.coeffs i)
      (fun i j => L.coeffs i * R.coeffs j)).polarMat.rank / 2 ≤ 1 := by
  let Q : BoolQuadPoly m := {
    const := L.const * R.const
    lin := fun i => L.coeffs i * R.const + L.const * R.coeffs i
    quad := fun i j => L.coeffs i * R.coeffs j
  }
  change Q.polarMat.rank / 2 ≤ 1
  let B := Q.polarMat
  let T : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) := Matrix.mulVecLin B
  let S : Submodule (ZMod 2) (Fin m → ZMod 2) := Submodule.span (ZMod 2) {L.coeffs, R.coeffs}
  have hrange_le : LinearMap.range T ≤ S := by
    rintro _ ⟨z, rfl⟩
    let cR : ZMod 2 := ∑ j : Fin m, R.coeffs j * z j
    let cL : ZMod 2 := ∑ j : Fin m, L.coeffs j * z j
    have heq : T z = cR • L.coeffs + cL • R.coeffs := by
      ext i
      change (∑ j : Fin m, B i j * z j) = cR * L.coeffs i + cL * R.coeffs i
      have hterm : ∀ j : Fin m,
          B i j * z j = L.coeffs i * (R.coeffs j * z j) + R.coeffs i * (L.coeffs j * z j) := by
        intro j
        dsimp [B]
        rw [Q.polarMat_apply]
        split_ifs with hij
        · subst hij
          rw [zero_mul]
          symm
          calc L.coeffs i * (R.coeffs i * z i) + R.coeffs i * (L.coeffs i * z i)
              = L.coeffs i * (R.coeffs i * z i) + L.coeffs i * (R.coeffs i * z i) := by ring
            _ = 0 := zmod2_add_self _
        · dsimp only [Q]
          ring
      simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp [cR, cL]
      ring
    rw [heq]
    exact Submodule.add_mem S
      (Submodule.smul_mem S cR (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem S cL (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hS_le : Module.finrank (ZMod 2) S ≤ 2 := by
    have hfs : S = Submodule.span (ZMod 2) (({L.coeffs, R.coeffs} : Finset _) : Set _) := by
      simp [S]
    rw [hfs]
    exact le_trans (finrank_span_finset_le_card ({L.coeffs, R.coeffs} : Finset _))
      Finset.card_le_two
  have hrk : Q.polarMat.rank ≤ 2 := le_trans (Submodule.finrank_mono hrange_le) hS_le
  omega

end TruthMines.Results.BooleanQuadraticCascades
