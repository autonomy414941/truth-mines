module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Matrix.Mul
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Linear Variable Substitution, Chain Rule, and Subspace Vanishing for Multivariate Forms

This module provides the polynomial algebra lemmas underlying `p`-adic lattice minimization of
degree-`d` homogeneous forms:

1. **Linear variable substitution** (`substLinear T P := P(T y)`): evaluation (`eval_substLinear`),
   matrix composition (`substLinear_comp`), scalar/ring-hom compatibility (`map_substLinear`),
   homogeneity preservation (`substLinear_isHomogeneous`), scalar-action homogeneity
   (`isHomogeneous_eval_smul`), and the multivariate chain rule (`pderiv_substLinear`).
2. **Low-degree vanishing over finite fields** (`eq_zero_of_totalDegree_lt_card`): any
   `P : MvPolynomial (Fin s) F` with `P.totalDegree < Fintype.card F` that vanishes everywhere on
   `Fin s → F` is identically `0`.
3. **Subspace Taylor-jet vanishing** (`coeff_eq_zero_of_subspace_singular_vanishing`): if `f₁` has
   total degree `< Fintype.card F` and both `f₁` and its partial derivatives `pderiv i f₁`
   (`i.val < k`) vanish on the coordinate subspace `{ w : Fin N → F | ∀ i, i.val < k → w i = 0 }`,
   then every monomial `m` whose degree in the first `k` variables is `≤ 1` has `f₁.coeff m = 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.PadicQuinticArtin

open Finset MvPolynomial

section LinearSubstitution

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {N : ℕ}

/-- Linear change of variables `P(T y)` on `MvPolynomial (Fin N) R`. -/
noncomputable def substLinear (T : Matrix (Fin N) (Fin N) R)
    (P : MvPolynomial (Fin N) R) : MvPolynomial (Fin N) R :=
  eval₂ C (fun i => ∑ j : Fin N, C (T i j) * X j) P

/-- Ring-homomorphism form of `substLinear T`. -/
noncomputable def substLinearHom (T : Matrix (Fin N) (Fin N) R) :
    MvPolynomial (Fin N) R →+* MvPolynomial (Fin N) R :=
  eval₂Hom C (fun i => ∑ j : Fin N, C (T i j) * X j)

lemma substLinear_eq_hom (T : Matrix (Fin N) (Fin N) R) (P : MvPolynomial (Fin N) R) :
    substLinear T P = substLinearHom T P := rfl

@[simp]
lemma substLinear_zero (T : Matrix (Fin N) (Fin N) R) :
    substLinear T (0 : MvPolynomial (Fin N) R) = 0 :=
  map_zero (substLinearHom T)

@[simp]
lemma substLinear_C (T : Matrix (Fin N) (Fin N) R) (c : R) :
    substLinear T (C c) = C c := by
  simp [substLinear]

@[simp]
lemma substLinear_X (T : Matrix (Fin N) (Fin N) R) (i : Fin N) :
    substLinear T (X i) = ∑ j : Fin N, C (T i j) * X j := by
  simp [substLinear]

lemma substLinear_add (T : Matrix (Fin N) (Fin N) R) (P Q : MvPolynomial (Fin N) R) :
    substLinear T (P + Q) = substLinear T P + substLinear T Q :=
  map_add (substLinearHom T) P Q

lemma substLinear_mul (T : Matrix (Fin N) (Fin N) R) (P Q : MvPolynomial (Fin N) R) :
    substLinear T (P * Q) = substLinear T P * substLinear T Q :=
  map_mul (substLinearHom T) P Q

lemma substLinear_C_mul (T : Matrix (Fin N) (Fin N) R) (c : R) (P : MvPolynomial (Fin N) R) :
    substLinear T (C c * P) = C c * substLinear T P := by
  rw [substLinear_mul, substLinear_C]

@[simp]
lemma substLinear_one_matrix (P : MvPolynomial (Fin N) R) :
    substLinear (1 : Matrix (Fin N) (Fin N) R) P = P := by
  have h : substLinearHom (1 : Matrix (Fin N) (Fin N) R) = RingHom.id _ := by
    apply ringHom_ext
    · intro c; simp [substLinearHom]
    · intro i
      simp [substLinearHom, Matrix.one_apply]
  exact congr_fun (congr_arg DFunLike.coe h) P

lemma eval_substLinear (T : Matrix (Fin N) (Fin N) R)
    (P : MvPolynomial (Fin N) R) (y : Fin N → R) :
    eval y (substLinear T P) = eval (T.mulVec y) P := by
  unfold substLinear
  rw [eval_eval₂]
  have h1 : (eval y).comp C = RingHom.id R := by
    ext r; simp
  have h2 : (fun i => eval y (∑ j : Fin N, C (T i j) * X j)) = T.mulVec y := by
    ext i
    simp [map_sum, Matrix.mulVec, dotProduct]
  rw [h1, h2]
  rfl

lemma substLinear_comp (T₁ T₂ : Matrix (Fin N) (Fin N) R) (P : MvPolynomial (Fin N) R) :
    substLinear T₂ (substLinear T₁ P) = substLinear (T₁ * T₂) P := by
  have h : (substLinearHom T₂).comp (substLinearHom T₁) = substLinearHom (T₁ * T₂) := by
    apply ringHom_ext
    · intro c; simp [substLinearHom]
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, substLinearHom, eval₂Hom_X', map_sum,
        map_mul, eval₂Hom_C, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← C_mul]
  exact congr_fun (congr_arg DFunLike.coe h) P

lemma map_substLinear (φ : R →+* S) (T : Matrix (Fin N) (Fin N) R)
    (P : MvPolynomial (Fin N) R) :
    MvPolynomial.map φ (substLinear T P) =
      substLinear (T.map φ) (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      simp
  | add P₁ P₂ ih₁ ih₂ =>
      simp [substLinear_add, ih₁, ih₂]
  | mul_X Q i ih =>
      simp [substLinear_mul, ih, Matrix.map_apply]

lemma finsupp_weight_one_eq_sum (m : Fin N →₀ ℕ) : (Finsupp.weight 1) m = ∑ i : Fin N, m i := by
  rw [Finsupp.weight_apply,
    Finsupp.sum_of_support_subset m (Finset.subset_univ _) _ (fun i _ => zero_smul ℕ ((1 : Fin N → ℕ) i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

lemma substLinear_isHomogeneous {d : ℕ} (T : Matrix (Fin N) (Fin N) R)
    {P : MvPolynomial (Fin N) R} (hP : P.IsHomogeneous d) :
    (substLinear T P).IsHomogeneous d := by
  classical
  rw [P.as_sum, substLinear_eq_hom, map_sum]
  refine IsHomogeneous.sum _ _ d fun m hm => ?_
  have hdeg : (∑ i : Fin N, m i) = d :=
    (finsupp_weight_one_eq_sum m).symm.trans (hP (mem_support_iff.mp hm))
  unfold substLinearHom
  rw [eval₂Hom_monomial, Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  have hprod : (∏ i : Fin N, (∑ j : Fin N, C (T i j) * X j) ^ m i).IsHomogeneous d := by
    rw [← hdeg]
    refine IsHomogeneous.prod _ _ (fun i => m i) fun i _ => ?_
    have hlin : (∑ j : Fin N, C (T i j) * X j).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ 1 fun j _ => isHomogeneous_C_mul_X (T i j) j
    simpa only [one_mul] using hlin.pow (m i)
  exact hprod.C_mul (P.coeff m)

/-- Homogeneous evaluation scaling law `P(c • x) = c ^ d * P(x)`. -/
lemma isHomogeneous_eval_smul {d : ℕ} {P : MvPolynomial (Fin N) R}
    (hP : P.IsHomogeneous d) (c : R) (x : Fin N → R) :
    eval (c • x) P = c ^ d * eval x P := by
  classical
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : (∑ i : Fin N, m i) = d :=
    (finsupp_weight_one_eq_sum m).symm.trans (hP (mem_support_iff.mp hm))
  have hprod : (∏ i : Fin N, (c * x i) ^ m i) = c ^ d * ∏ i : Fin N, x i ^ m i := by
    calc
      (∏ i : Fin N, (c * x i) ^ m i)
          = ∏ i : Fin N, (c ^ m i * x i ^ m i) := by
              refine Finset.prod_congr rfl fun i _ => mul_pow c (x i) (m i)
      _ = (∏ i : Fin N, c ^ m i) * ∏ i : Fin N, x i ^ m i := Finset.prod_mul_distrib
      _ = c ^ (∑ i : Fin N, m i) * ∏ i : Fin N, x i ^ m i := by rw [Finset.prod_pow_eq_pow_sum]
      _ = c ^ d * ∏ i : Fin N, x i ^ m i := by rw [hdeg]
  simp only [Pi.smul_apply, smul_eq_mul, hprod]
  rw [← mul_assoc, mul_comm (P.coeff m) (c ^ d), mul_assoc]

/-- Multivariate chain rule for `pderiv` under `substLinear T`. -/
lemma pderiv_substLinear {R : Type*} [CommRing R] {N : ℕ}
    (T : Matrix (Fin N) (Fin N) R) (P : MvPolynomial (Fin N) R) (j : Fin N) :
    pderiv j (substLinear T P) = ∑ i : Fin N, C (T i j) * substLinear T (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      simp
  | add P₁ P₂ ih₁ ih₂ =>
      simp only [substLinear_add, map_add, ih₁, ih₂, ← Finset.sum_add_distrib, mul_add]
  | mul_X Q k ih =>
      rw [substLinear_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
      have hX_der : pderiv j (substLinear T (X k)) = C (T k j) := by
        rw [substLinear_X, map_sum]
        have hterm : ∀ l : Fin N, pderiv j (C (T k l) * X l) = if l = j then C (T k l) else 0 := by
          intro l
          rw [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
          by_cases hlj : l = j
          · subst hlj; simp
          · simp [hlj]
        simp [hterm]
      rw [hX_der]
      have hRHS :
          (∑ i : Fin N, C (T i j) * substLinear T (pderiv i (Q * X k))) =
            substLinear T Q * C (T k j) +
              substLinear T (X k) * (∑ i : Fin N, C (T i j) * substLinear T (pderiv i Q)) := by
        have hsplit : ∀ i : Fin N,
            C (T i j) * substLinear T (pderiv i (Q * X k)) =
              (if i = k then substLinear T Q * C (T i j) else 0) +
                substLinear T (X k) * (C (T i j) * substLinear T (pderiv i Q)) := by
          intro i
          rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, substLinear_add,
            substLinear_mul, substLinear_mul]
          by_cases hik : i = k
          · subst hik
            simp only [Pi.single_eq_same, map_one, substLinear_eq_hom, mul_one, ite_true, mul_add]
            congr 1
            · rw [mul_comm]
            · rw [← mul_assoc, mul_comm (C (T i j)) ((substLinearHom T) (X i)), mul_assoc]
          · have hki : k ≠ i := Ne.symm hik
            simp only [hik, ite_false, zero_add, Pi.single_eq_of_ne hki,
              substLinear_zero, mul_zero, zero_add]
            rw [← mul_assoc, mul_comm (C (T i j)) (substLinear T (X k)), mul_assoc]
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          ← Finset.mul_sum]
      exact hRHS.symm

lemma isHomogeneous_pderiv {R : Type*} [CommSemiring R] {N d : ℕ}
    {P : MvPolynomial (Fin N) R} (hP : P.IsHomogeneous (d + 1)) (i : Fin N) :
    (pderiv i P).IsHomogeneous d := by
  intro m hm
  rw [coeff_pderiv] at hm
  have hP_ne : P.coeff (m + Finsupp.single i 1) ≠ 0 := fun h0 => hm (by simp [h0])
  have hdeg := hP hP_ne
  rw [finsupp_weight_one_eq_sum] at hdeg ⊢
  have hadd : (∑ j : Fin N, ((m + Finsupp.single i 1 : Fin N →₀ ℕ) j)) = (∑ j : Fin N, m j) + 1 := by
    simp [Finset.sum_add_distrib]
  omega

lemma eval_zero_of_isHomogeneous_pos {R : Type*} [CommSemiring R] {N d : ℕ}
    {P : MvPolynomial (Fin N) R} (hP : P.IsHomogeneous d) (hd : 1 ≤ d) :
    eval (0 : Fin N → R) P = 0 := by
  classical
  rw [eval_eq']
  refine Finset.sum_eq_zero fun m hm => ?_
  have hdeg : (∑ i : Fin N, m i) = d :=
    (finsupp_weight_one_eq_sum m).symm.trans (hP (mem_support_iff.mp hm))
  obtain ⟨i, hi⟩ : ∃ i : Fin N, 0 < m i := by
    by_contra hall
    have hsum0 : (∑ j : Fin N, m j) = 0 :=
      Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_not_pos fun hpos => hall ⟨j, hpos⟩
    omega
  have hprod0 : (∏ j : Fin N, ((0 : Fin N → R) j) ^ m j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow (by omega))
  rw [hprod0, mul_zero]

end LinearSubstitution

section FiniteFieldLowDegreeVanishing

/-- Any polynomial `P : MvPolynomial (Fin s) F` of total degree `< Fintype.card F` over a finite
field `F` that vanishes at every point of `Fin s → F` is the zero polynomial. -/
theorem eq_zero_of_totalDegree_lt_card {F : Type*} [Field F] [Fintype F] :
    ∀ {s : ℕ} (P : MvPolynomial (Fin s) F),
      P.totalDegree < Fintype.card F →
      (∀ z : Fin s → F, eval z P = 0) →
      P = 0
  | 0, P, _, hzero => by
      ext m
      have hm0 : m = 0 := Subsingleton.elim m 0
      subst hm0
      have hev := hzero Fin.elim0
      rw [eval_eq'] at hev
      by_cases h0 : (0 : Fin 0 →₀ ℕ) ∈ P.support
      · have hsupp : P.support = {0} := by
          ext d; simp [Subsingleton.elim d 0, h0]
        rw [hsupp, Finset.sum_singleton] at hev
        simpa using hev
      · exact notMem_support_iff.mp h0
  | s + 1, P, hdeg, hzero => by
      classical
      by_contra hP_ne
      let Q : Polynomial (MvPolynomial (Fin s) F) := finSuccEquiv F s P
      have hQ_ne : Q ≠ 0 := fun h0 => hP_ne ((finSuccEquiv F s).injective (by simpa [Q] using h0))
      let k := Q.natDegree
      have hCk_ne : Q.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
      have hCk_deg_add : (Q.coeff k).totalDegree + k ≤ P.totalDegree :=
        totalDegree_coeff_finSuccEquiv_add_le P k hCk_ne
      have hk_lt : k < Fintype.card F := lt_of_le_of_lt (Nat.le_add_left k _)
        (lt_of_le_of_lt hCk_deg_add hdeg)
      have hCk_lt : (Q.coeff k).totalDegree < Fintype.card F :=
        lt_of_le_of_lt (Nat.le_add_right _ k) (lt_of_le_of_lt hCk_deg_add hdeg)
      have hex_z : ∃ z' : Fin s → F, eval z' (Q.coeff k) ≠ 0 := by
        by_contra hall
        exact hCk_ne (eq_zero_of_totalDegree_lt_card (Q.coeff k) hCk_lt fun z' =>
          by_contra fun hne => hall ⟨z', hne⟩)
      rcases hex_z with ⟨z', hz'⟩
      let pz : Polynomial F := Polynomial.map (eval z') Q
      have hpz_ne : pz ≠ 0 := by
        intro h0
        have : pz.coeff k = 0 := by simp [h0]
        rw [Polynomial.coeff_map] at this
        exact hz' this
      have hpz_deg : pz.natDegree ≤ k := Polynomial.natDegree_map_le
      have hroots_all : (Finset.univ : Finset F) ⊆ pz.roots.toFinset := by
        intro y _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpz_ne]
        have hev := hzero (Fin.cons y z')
        rwa [eval_eq_eval_mv_eval'] at hev
      have hcard_le : Fintype.card F ≤ k := by
        calc
          Fintype.card F = (Finset.univ : Finset F).card := Finset.card_univ.symm
          _ ≤ pz.roots.toFinset.card := Finset.card_le_card hroots_all
          _ ≤ pz.roots.card := Multiset.toFinset_card_le _
          _ ≤ pz.natDegree := Polynomial.card_roots' pz
          _ ≤ k := hpz_deg
      omega

/-- Degree of a monomial `m : Fin N →₀ ℕ` in the first `k` coordinates (`i.val < k`). -/
def degFirstBlock {N : ℕ} (k : ℕ) (m : Fin N →₀ ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k), m i

/-- Restriction homomorphism setting the first `k` coordinates (`i.val < k`) to `0` and
mapping the remaining `N - k` coordinates to `X 0, ..., X (N - k - 1)`. -/
noncomputable def restrictTailHom {F : Type*} [CommSemiring F] {N : ℕ} (k : ℕ) (hk : k ≤ N) :
    MvPolynomial (Fin N) F →+* MvPolynomial (Fin (N - k)) F :=
  eval₂Hom C (fun i : Fin N =>
    if h : k ≤ i.val then X ⟨i.val - k, by omega⟩ else 0)

/-- Extension of `z : Fin (N - k) → F` by `0` on the first `k` coordinates. -/
def extendTailZero {F : Type*} [Zero F] {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (z : Fin (N - k) → F) (i : Fin N) : F :=
  if h : k ≤ i.val then z ⟨i.val - k, by omega⟩ else 0

lemma extendTailZero_eq_zero_of_lt {F : Type*} [Zero F] {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (z : Fin (N - k) → F) {i : Fin N} (hi : i.val < k) :
    extendTailZero k hk z i = 0 := by
  unfold extendTailZero
  exact dite_eq_right_iff.mpr fun h => (Nat.not_le_of_lt hi h).elim

lemma eval_restrictTailHom {F : Type*} [CommSemiring F] {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (Q : MvPolynomial (Fin N) F) (z : Fin (N - k) → F) :
    eval z (restrictTailHom k hk Q) = eval (extendTailZero k hk z) Q := by
  unfold restrictTailHom
  change eval z (eval₂ C _ Q) = _
  rw [eval_eval₂]
  have h1 : (eval z).comp C = RingHom.id F := by ext r; simp
  have h2 : (fun i : Fin N =>
      eval z (if h : k ≤ i.val then X ⟨i.val - k, by omega⟩ else 0)) =
      extendTailZero k hk z := by
    ext i
    unfold extendTailZero
    split_ifs with h <;> simp
  rw [h1, h2]
  rfl

/-- Lift a tail monomial `m' : Fin (N - k) →₀ ℕ` by `0` on the first `k` coordinates. -/
noncomputable def liftTailMonomial {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (m' : Fin (N - k) →₀ ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin N =>
    if h : k ≤ i.val then m' ⟨i.val - k, by omega⟩ else 0

lemma restrictTailHom_monomial {F : Type*} [CommSemiring F] {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (m : Fin N →₀ ℕ) (c : F) :
    restrictTailHom k hk (monomial m c) =
      if ∃ i : Fin N, i.val < k ∧ m i ≠ 0 then 0
      else monomial (Finsupp.equivFunOnFinite.symm fun l : Fin (N - k) => m ⟨l.val + k, by omega⟩) c := by
  classical
  unfold restrictTailHom
  rw [eval₂Hom_monomial]
  split_ifs with hvan
  · rcases hvan with ⟨i, hik, hmi⟩
    have hprod0 : (m.prod fun j e =>
        (if h : k ≤ j.val then (X ⟨j.val - k, by omega⟩ : MvPolynomial (Fin (N - k)) F) else 0) ^ e) = 0 := by
      rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hneg : ¬ k ≤ i.val := by omega
      rw [dite_eq_right_iff.mpr fun h => (hneg h).elim, zero_pow hmi]
    rw [hprod0, mul_zero]
  · have hzero : ∀ i : Fin N, i.val < k → m i = 0 := fun i hik =>
      by_contra fun hne => hvan ⟨i, hik, hne⟩
    let m_proj : Fin (N - k) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun l : Fin (N - k) => m ⟨l.val + k, by omega⟩
    have hmon : (m.prod fun j e =>
        (if h : k ≤ j.val then (X ⟨j.val - k, by omega⟩ : MvPolynomial (Fin (N - k)) F) else 0) ^ e) =
        monomial m_proj 1 := by
      rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      let emb : Fin (N - k) ↪ Fin N :=
        ⟨fun l => ⟨l.val + k, by omega⟩, fun l₁ l₂ h => by
          ext; have := congr_arg Fin.val h; dsimp at this; omega⟩
      have hemb_val : ∀ l : Fin (N - k), (emb l).val = l.val + k := fun _ => rfl
      rw [← Finset.prod_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
      · rw [Finset.prod_map]
        have h1 : (∏ l : Fin (N - k),
            (if h : k ≤ (emb l).val then (X ⟨(emb l).val - k, by omega⟩ : MvPolynomial (Fin (N - k)) F) else 0) ^ m (emb l)) =
            ∏ l : Fin (N - k), (X l : MvPolynomial (Fin (N - k)) F) ^ m_proj l := by
          refine Finset.prod_congr rfl fun l _ => ?_
          have hkl : k ≤ (emb l).val := by rw [hemb_val]; omega
          split_ifs
          · have hidx : (⟨(emb l).val - k, by omega⟩ : Fin (N - k)) = l := by
              ext; dsimp; rw [hemb_val]; omega
            rw [hidx]; rfl
        rw [h1, monomial_eq, C_1, one_mul,
          Finsupp.prod_of_support_subset m_proj (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      · intro j _ hj_not
        by_cases hkj : k ≤ j.val
        · exfalso; apply hj_not; rw [Finset.mem_map]
          refine ⟨⟨j.val - k, by omega⟩, Finset.mem_univ _, ?_⟩
          ext; rw [hemb_val]; dsimp; omega
        · rw [hzero j (by omega), pow_zero]
    rw [hmon, C_mul_monomial, mul_one]

lemma totalDegree_restrictTailHom_le {F : Type*} [CommSemiring F] {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (Q : MvPolynomial (Fin N) F) :
    (restrictTailHom k hk Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun m hm => ?_
  have hm_le : (m.sum fun _ e => e) ≤ Q.totalDegree :=
    Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) hm
  refine le_trans ?_ hm_le
  rw [restrictTailHom_monomial]
  split_ifs with hvan
  · simp
  · refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl),
      Finsupp.sum_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => rfl)]
    dsimp [id]
    let emb : Fin (N - k) ↪ Fin N :=
      ⟨fun l => ⟨l.val + k, by omega⟩, fun l₁ l₂ h => by
        ext; have := congr_arg Fin.val h; dsimp at this; omega⟩
    calc
      (∑ l : Fin (N - k), (Finsupp.equivFunOnFinite.symm fun l : Fin (N - k) => m ⟨l.val + k, by omega⟩) l)
          = ∑ l : Fin (N - k), m (emb l) := Finset.sum_congr rfl fun _ _ => rfl
      _ = ∑ j ∈ Finset.univ.map emb, m j := (Finset.sum_map _ _ _).symm
      _ ≤ ∑ j : Fin N, m j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma coeff_restrictTailHom {F : Type*} [CommSemiring F] {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (Q : MvPolynomial (Fin N) F) (m' : Fin (N - k) →₀ ℕ) :
    (restrictTailHom k hk Q).coeff m' = Q.coeff (liftTailMonomial k hk m') := by
  classical
  conv_lhs => rw [Q.as_sum, map_sum]
  rw [coeff_sum]
  have hterm : ∀ m ∈ Q.support,
      (restrictTailHom k hk (monomial m (Q.coeff m))).coeff m' =
        if m = liftTailMonomial k hk m' then Q.coeff m else 0 := by
    intro m _
    rw [restrictTailHom_monomial]
    by_cases hvan : ∃ i : Fin N, i.val < k ∧ m i ≠ 0
    · rw [ite_eq_left_iff.mpr fun h => (h hvan).elim]
      rcases hvan with ⟨i, hik, hmi⟩
      have hne : m ≠ liftTailMonomial k hk m' := by
        intro hmeq
        have : (liftTailMonomial k hk m') i = 0 := by
          change (if h : k ≤ i.val then m' ⟨i.val - k, by omega⟩ else 0) = 0
          have hneg : ¬ k ≤ i.val := by omega
          exact dite_eq_right_iff.mpr fun h => (hneg h).elim
        rw [← hmeq] at this
        exact hmi this
      simp [hne]
    · rw [ite_eq_right_iff.mpr fun h => (hvan h).elim]
      by_cases hmeq : m = liftTailMonomial k hk m'
      · subst hmeq
        rw [coeff_monomial]
        have hproj_eq :
            (Finsupp.equivFunOnFinite.symm fun l : Fin (N - k) =>
              (liftTailMonomial k hk m') ⟨l.val + k, by omega⟩) = m' := by
          ext l
          change (if h : k ≤ l.val + k then m' ⟨l.val + k - k, by omega⟩ else 0) = m' l
          split_ifs
          · congr 1; ext; dsimp; omega
          · omega
        simp [hproj_eq]
      · rw [coeff_monomial]
        have hproj_ne :
            (Finsupp.equivFunOnFinite.symm fun l : Fin (N - k) => m ⟨l.val + k, by omega⟩) ≠ m' := by
          intro hmp
          apply hmeq
          have hzero : ∀ i : Fin N, i.val < k → m i = 0 := fun i hik =>
            by_contra fun hne => hvan ⟨i, hik, hne⟩
          ext j
          change m j = if h : k ≤ j.val then m' ⟨j.val - k, by omega⟩ else 0
          split_ifs with hkj
          · rw [← hmp]
            change m j = m ⟨j.val - k + k, by omega⟩
            congr 1; ext; dsimp; omega
          · exact hzero j (by omega)
        simp [hmeq, hproj_ne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : liftTailMonomial k hk m' ∈ Q.support
  · rw [Finset.sum_ite_eq' Q.support (liftTailMonomial k hk m'),
      ite_eq_left_iff.mpr fun h => (h hmem).elim]
  · rw [Finset.sum_ite_eq' Q.support (liftTailMonomial k hk m'),
      ite_eq_right_iff.mpr fun h => (hmem h).elim]
    exact (notMem_support_iff.mp hmem).symm

/-- **Subspace 1-Jet Coefficient Vanishing**: If `f₁ : MvPolynomial (Fin N) F` has
`f₁.totalDegree < Fintype.card F` and both `f₁` and `pderiv i f₁` (`i.val < k`) vanish at every
vector `w : Fin N → F` whose first `k` coordinates are zero, then `f₁.coeff m = 0` for every
monomial `m` with `degFirstBlock k m ≤ 1`. -/
theorem coeff_eq_zero_of_subspace_singular_vanishing {F : Type*} [Field F] [Fintype F]
    {N k : ℕ} (hk : k ≤ N) (f₁ : MvPolynomial (Fin N) F)
    (hdeg : f₁.totalDegree < Fintype.card F)
    (hf_van : ∀ w : Fin N → F, (∀ i : Fin N, i.val < k → w i = 0) → eval w f₁ = 0)
    (hder_van : ∀ (i : Fin N), i.val < k →
      ∀ w : Fin N → F, (∀ j : Fin N, j.val < k → w j = 0) → eval w (pderiv i f₁) = 0)
    {m : Fin N →₀ ℕ} (hm : degFirstBlock k m ≤ 1) :
    f₁.coeff m = 0 := by
  let m' : Fin (N - k) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun l : Fin (N - k) => m ⟨l.val + k, by omega⟩
  have hdeg0_or_1 : degFirstBlock k m = 0 ∨ degFirstBlock k m = 1 := by omega
  rcases hdeg0_or_1 with h0 | h1
  · have hm_zero : ∀ i : Fin N, i.val < k → m i = 0 := by
      intro i hik
      have hmem : i ∈ Finset.univ.filter (fun j : Fin N => j.val < k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩
      have hle : m i ≤ degFirstBlock k m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      omega
    have hm_eq : m = liftTailMonomial k hk m' := by
      ext j
      change m j = if h : k ≤ j.val then m ⟨j.val - k + k, by omega⟩ else 0
      split_ifs with hkj
      · congr 1; ext; dsimp; omega
      · exact hm_zero j (by omega)
    have hrest_zero : restrictTailHom k hk f₁ = 0 := by
      refine eq_zero_of_totalDegree_lt_card _ ((totalDegree_restrictTailHom_le k hk f₁).trans_lt hdeg) ?_
      intro z
      rw [eval_restrictTailHom]
      exact hf_van _ (fun i hi => extendTailZero_eq_zero_of_lt k hk z hi)
    rw [hm_eq, ← coeff_restrictTailHom k hk f₁ m', hrest_zero]
    simp
  · let S := Finset.univ.filter (fun i : Fin N => i.val < k)
    obtain ⟨i₀, hi₀S, hmi₀_pos⟩ : ∃ i₀ ∈ S, 0 < m i₀ := by
      by_contra hall
      have : degFirstBlock k m = 0 :=
        Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_not_pos fun hpos => hall ⟨i, hi, hpos⟩
      omega
    have hi₀_lt : i₀.val < k := (Finset.mem_filter.mp hi₀S).2
    have hmi₀_le : m i₀ ≤ degFirstBlock k m :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi₀S
    have hmi₀_eq : m i₀ = 1 := by omega
    have hother_zero : ∀ j ∈ S, j ≠ i₀ → m j = 0 := by
      intro j hjS hjne
      have hpair : m i₀ + m j ≤ degFirstBlock k m := by
        have hsub : ({i₀, j} : Finset (Fin N)) ⊆ S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxj
          · exact hi₀S
          · rw [Finset.mem_singleton.mp hxj]; exact hjS
        calc
          m i₀ + m j = ∑ x ∈ ({i₀, j} : Finset (Fin N)), m x := by
            rw [Finset.sum_pair hjne.symm]
          _ ≤ ∑ x ∈ S, m x := Finset.sum_le_sum_of_subset hsub
      omega
    have hm_eq : m = liftTailMonomial k hk m' + Finsupp.single i₀ 1 := by
      ext j
      rw [Finsupp.add_apply]
      change m j = (if h : k ≤ j.val then m ⟨j.val - k + k, by omega⟩ else 0) +
        Finsupp.single i₀ 1 j
      split_ifs with hkj
      · have hjne : i₀ ≠ j := fun h => by subst h; omega
        simp only [Finsupp.single_apply, hjne, ite_false, add_zero]
        congr 1; ext; dsimp; omega
      · by_cases hji : j = i₀
        · subst hji; simp [hmi₀_eq]
        · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hne' : i₀ ≠ j := Ne.symm hji
          simp [hother_zero j hjS hji, hne']
    have hder_deg : (pderiv i₀ f₁).totalDegree < Fintype.card F := by
      refine lt_of_le_of_lt (Finset.sup_le fun d hd => ?_) hdeg
      rw [mem_support_iff, coeff_pderiv] at hd
      have hf_ne : f₁.coeff (d + Finsupp.single i₀ 1) ≠ 0 := fun h0 => hd (by simp [h0])
      have hle : ((d + Finsupp.single i₀ 1).sum fun _ e => e) ≤ f₁.totalDegree :=
        Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) (mem_support_iff.mpr hf_ne)
      have hadd : ((d + Finsupp.single i₀ 1).sum fun _ e => e) = (d.sum fun _ e => e) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      omega
    have hrest_der_zero : restrictTailHom k hk (pderiv i₀ f₁) = 0 := by
      refine eq_zero_of_totalDegree_lt_card _
        ((totalDegree_restrictTailHom_le k hk _).trans_lt hder_deg) ?_
      intro z
      rw [eval_restrictTailHom]
      exact hder_van i₀ hi₀_lt _ (fun j hj => extendTailZero_eq_zero_of_lt k hk z hj)
    have hcoeff0 : (pderiv i₀ f₁).coeff (liftTailMonomial k hk m') = 0 := by
      rw [← coeff_restrictTailHom k hk (pderiv i₀ f₁) m', hrest_der_zero]
      simp
    have hlift_i₀ : (liftTailMonomial k hk m') i₀ = 0 := by
      change (if h : k ≤ i₀.val then m' ⟨i₀.val - k, by omega⟩ else 0) = 0
      have hneg : ¬ k ≤ i₀.val := by omega
      exact dite_eq_right_iff.mpr fun h => (hneg h).elim
    rw [coeff_pderiv, hlift_i₀, Nat.cast_zero, zero_add, mul_one, ← hm_eq] at hcoeff0
    exact hcoeff0

end FiniteFieldLowDegreeVanishing

end TruthMines.Results.PadicQuinticArtin
