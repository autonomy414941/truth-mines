import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.Perm
import TruthMines.CholletBipartiteCorrelations.Defs
import TruthMines.CholletBipartiteCorrelations.ScalarGap

/-!
# Gram Lower Bound via Fischer Inner Product and Factorial Moments (Lemma 1)

For a positive semidefinite bipartite block correlation matrix `B = bipartiteBlock X`, we prove:

* `bipartiteBlock_permanent_im`: `B.permanent.im = 0`.
* `one_le_bipartiteBlock_permanent_re`: `1 ≤ B.permanent.re`.
* `log_bipartiteBlock_permanent_ge` (Lemma 1):
  ```
  ∑ i, (rowWeightSum X i * Real.log 2 -
    ((rowWeightSum X i) ^ 2 - rowWeightSqSum X i) * Real.log (4 / 3))
    ≤ Real.log B.permanent.re.
  ```

The proof constructs a Gram realization `B = G` using a square root of the Schur complement
`1 - Xᴴ * X ≥ 0`, identifies the permanent of any Gram matrix with the Fischer inner product of
products of linear forms in `MvPolynomial (α ⊕ β) ℂ`, writes `B.permanent` as the expectation of
`∏ i, (1 + ν (inl i))` under the probability distribution `prob ν = ‖q.coeff ν‖² · ν!` of
`q = ∏ j, linForm (w j)`, computes the first and second factorial moments of `ν (inl i)` via
`MvPolynomial.pderiv`, and combines `log_one_add_ge_nat` with Jensen's inequality for `Real.log`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.CholletBipartiteCorrelations

section FischerSpace

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Standard sesquilinear inner product on `κ → ℂ`, conjugate-linear in the first argument. -/
def gram (v w : κ → ℂ) : ℂ :=
  ∑ k : κ, star (v k) * w k

/-- Multi-index factorial `ν! = ∏ k, (ν k)!`. -/
def multiFact (ν : κ →₀ ℕ) : ℕ :=
  ∏ k : κ, (ν k).factorial

omit [DecidableEq κ] in
lemma multiFact_pos (ν : κ →₀ ℕ) : 0 < multiFact ν :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

lemma multiFact_add_single (ν : κ →₀ ℕ) (k : κ) :
    multiFact (ν + Finsupp.single k 1) = (ν k + 1) * multiFact ν := by
  unfold multiFact
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun x => (ν x).factorial) (Finset.mem_univ k)]
  have hrest :
      ∏ x ∈ Finset.univ.erase k, ((ν + Finsupp.single k (1 : ℕ)) x).factorial =
        ∏ x ∈ Finset.univ.erase k, (ν x).factorial := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hne : x ≠ k := (Finset.mem_erase.mp hx).1
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
  rw [hrest, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  ring

lemma multiFact_sub_single_mul {ν : κ →₀ ℕ} {k : κ} (hk : 1 ≤ ν k) :
    ν k * multiFact (ν - Finsupp.single k 1) = multiFact ν := by
  have hadd : (ν - Finsupp.single k 1) + Finsupp.single k 1 = ν := by
    ext x
    by_cases hx : x = k
    · subst hx
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp [Finsupp.single_eq_of_ne hx]
  have h := multiFact_add_single (ν - Finsupp.single k 1) k
  rw [hadd] at h
  have hval : (ν - Finsupp.single k (1 : ℕ)) k + 1 = ν k := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  rw [hval] at h
  exact h.symm

lemma multiFact_sub_two_mul {ν : κ →₀ ℕ} {k : κ} (hk : 2 ≤ ν k) :
    ν k * (ν k - 1) * multiFact (ν - Finsupp.single k 2) = multiFact ν := by
  have h1 : 1 ≤ ν k := by omega
  have h2 : 1 ≤ (ν - Finsupp.single k (1 : ℕ)) k := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  have hsub : ν - Finsupp.single k 1 - Finsupp.single k 1 = ν - Finsupp.single k 2 := by
    ext x
    by_cases hx : x = k
    · subst hx
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp [Finsupp.single_eq_of_ne hx]
  have ha := multiFact_sub_single_mul h1
  have hb := multiFact_sub_single_mul h2
  rw [hsub] at hb
  have hval : (ν - Finsupp.single k (1 : ℕ)) k = ν k - 1 := by
    simp [Finsupp.tsub_apply, Finsupp.single_eq_same]
  rw [hval] at hb
  calc
    ν k * (ν k - 1) * multiFact (ν - Finsupp.single k 2)
        = ν k * ((ν k - 1) * multiFact (ν - Finsupp.single k 2)) := by ring
    _ = ν k * multiFact (ν - Finsupp.single k 1) := by rw [hb]
    _ = multiFact ν := ha

/-- The Fischer (Bargmann–Fock) inner product on `MvPolynomial κ ℂ`, conjugate-linear in the
first argument. -/
noncomputable def fischerInner (f g : MvPolynomial κ ℂ) : ℂ :=
  ∑ ν ∈ f.support, star (f.coeff ν) * g.coeff ν * (multiFact ν : ℂ)

/-- Squared Fischer norm of a polynomial. -/
noncomputable def fischerNormSq (f : MvPolynomial κ ℂ) : ℝ :=
  ∑ ν ∈ f.support, ‖f.coeff ν‖ ^ 2 * (multiFact ν : ℝ)

omit [DecidableEq κ] in
lemma fischerInner_eq_sum_of_subset {f g : MvPolynomial κ ℂ} {S : Finset (κ →₀ ℕ)}
    (hS : f.support ⊆ S) :
    fischerInner f g = ∑ ν ∈ S, star (f.coeff ν) * g.coeff ν * (multiFact ν : ℂ) := by
  unfold fischerInner
  refine Finset.sum_subset hS fun ν _ hnot => ?_
  have h0 : f.coeff ν = 0 := MvPolynomial.notMem_support_iff.mp hnot
  simp [h0]

omit [DecidableEq κ] in
lemma fischerInner_self (f : MvPolynomial κ ℂ) :
    fischerInner f f = (fischerNormSq f : ℂ) := by
  unfold fischerInner fischerNormSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [star_mul_self_eq_ofReal_norm_sq]
  push_cast
  rfl

omit [DecidableEq κ] in
lemma fischerInner_zero_left (g : MvPolynomial κ ℂ) : fischerInner 0 g = 0 := by
  simp [fischerInner]

omit [DecidableEq κ] in
lemma fischerInner_zero_right (f : MvPolynomial κ ℂ) : fischerInner f 0 = 0 := by
  simp [fischerInner]

lemma fischerInner_add_left (f₁ f₂ g : MvPolynomial κ ℂ) :
    fischerInner (f₁ + f₂) g = fischerInner f₁ g + fischerInner f₂ g := by
  let S := f₁.support ∪ f₂.support
  have hsub : (f₁ + f₂).support ⊆ S := MvPolynomial.support_add
  rw [fischerInner_eq_sum_of_subset hsub,
    fischerInner_eq_sum_of_subset Finset.subset_union_left,
    fischerInner_eq_sum_of_subset Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hadd : (f₁ + f₂).coeff ν = f₁.coeff ν + f₂.coeff ν := by
    simp
  rw [hadd, star_add]
  ring

omit [DecidableEq κ] in
lemma fischerInner_add_right (f g₁ g₂ : MvPolynomial κ ℂ) :
    fischerInner f (g₁ + g₂) = fischerInner f g₁ + fischerInner f g₂ := by
  unfold fischerInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hadd : (g₁ + g₂).coeff ν = g₁.coeff ν + g₂.coeff ν := by
    simp
  rw [hadd]
  ring

lemma fischerInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial κ ℂ)
    (g : MvPolynomial κ ℂ) :
    fischerInner (∑ a ∈ s, f a) g = ∑ a ∈ s, fischerInner (f a) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischerInner_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fischerInner_add_left, ih, Finset.sum_insert ha]

omit [DecidableEq κ] in
lemma fischerInner_sum_right {ι : Type*} (s : Finset ι) (f : MvPolynomial κ ℂ)
    (g : ι → MvPolynomial κ ℂ) :
    fischerInner f (∑ a ∈ s, g a) = ∑ a ∈ s, fischerInner f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischerInner_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fischerInner_add_right, ih, Finset.sum_insert ha]

omit [DecidableEq κ] in
lemma fischerInner_C_mul_left (c : ℂ) (f g : MvPolynomial κ ℂ) :
    fischerInner (MvPolynomial.C c * f) g = star c * fischerInner f g := by
  have hsub : (MvPolynomial.C c * f).support ⊆ f.support := by
    intro ν hν
    rw [MvPolynomial.mem_support_iff] at hν ⊢
    rw [MvPolynomial.coeff_C_mul] at hν
    exact right_ne_zero_of_mul hν
  rw [fischerInner_eq_sum_of_subset hsub]
  unfold fischerInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [MvPolynomial.coeff_C_mul, star_mul]
  ring

omit [DecidableEq κ] in
lemma fischerInner_C_mul_right (c : ℂ) (f g : MvPolynomial κ ℂ) :
    fischerInner f (MvPolynomial.C c * g) = c * fischerInner f g := by
  unfold fischerInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [MvPolynomial.coeff_C_mul]
  ring

lemma fischerInner_monomial (μ ν : κ →₀ ℕ) (a b : ℂ) :
    fischerInner (MvPolynomial.monomial μ a) (MvPolynomial.monomial ν b) =
      if μ = ν then star a * b * (multiFact μ : ℂ) else 0 := by
  have hsub : (MvPolynomial.monomial μ a).support ⊆ {μ} := MvPolynomial.support_monomial_subset
  rw [fischerInner_eq_sum_of_subset hsub, Finset.sum_singleton, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial]
  simp only [↓reduceIte]
  by_cases h : ν = μ
  · subst h; simp
  · have h' : μ ≠ ν := Ne.symm h
    simp [h, h']

/-- Linear form `∑ k, v k · X_k` associated with a vector `v : κ → ℂ`. -/
noncomputable def linForm (v : κ → ℂ) : MvPolynomial κ ℂ :=
  ∑ k : κ, MvPolynomial.C (v k) * MvPolynomial.X k

omit [DecidableEq κ] in
lemma linForm_eq_sum_monomial (v : κ → ℂ) :
    linForm v = ∑ k : κ, MvPolynomial.monomial (Finsupp.single k 1) (v k) := by
  unfold linForm
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]

/-- Multi-index counting multiplicities of a tuple `φ : ι → κ`. -/
noncomputable def countVec {ι : Type*} [Fintype ι] (φ : ι → κ) : κ →₀ ℕ :=
  ∑ a : ι, Finsupp.single (φ a) 1

omit [Fintype κ] in
lemma countVec_apply {ι : Type*} [Fintype ι] (φ : ι → κ) (k : κ) :
    countVec φ k = (Finset.univ.filter fun a => φ a = k).card := by
  unfold countVec
  rw [Finsupp.finsetSum_apply]
  have hterm : ∀ a : ι, Finsupp.single (φ a) 1 k = if φ a = k then 1 else 0 := by
    intro a
    by_cases h : φ a = k
    · simp [h]
    · simp [Finsupp.single_eq_of_ne (Ne.symm h), h]
  simp_rw [hterm]
  simp

omit [Fintype κ] [DecidableEq κ] in
lemma prod_monomial_eq {ι : Type*} (s : Finset ι) (e : ι → (κ →₀ ℕ)) (c : ι → ℂ) :
    ∏ a ∈ s, MvPolynomial.monomial (e a) (c a) =
      MvPolynomial.monomial (∑ a ∈ s, e a) (∏ a ∈ s, c a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial, Finset.sum_insert ha,
      Finset.prod_insert ha]

omit [DecidableEq κ] in
lemma prod_linForm_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → (κ → ℂ)) :
    ∏ a : ι, linForm (v a) =
      ∑ φ : ι → κ, MvPolynomial.monomial (countVec φ) (∏ a : ι, v a (φ a)) := by
  simp_rw [linForm_eq_sum_monomial]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [prod_monomial_eq]
  rfl

omit [Fintype κ] [DecidableEq κ] in
lemma countVec_comp_perm {ι : Type*} [Fintype ι] (φ : ι → κ) (σ : Equiv.Perm ι) :
    countVec (φ ∘ σ) = countVec φ := by
  unfold countVec
  exact Equiv.sum_comp σ (fun a => Finsupp.single (φ a) 1)

lemma card_perm_comp_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (φ ψ : ι → κ)
    (heq : countVec φ = countVec ψ) :
    Fintype.card {σ : Equiv.Perm ι // ∀ b : ι, φ (σ b) = ψ b} = multiFact (countVec φ) := by
  classical
  let e : {σ : Equiv.Perm ι // ∀ b : ι, φ (σ b) = ψ b} ≃
      (∀ k : κ, {b : ι // ψ b = k} ≃ {a : ι // φ a = k}) :=
    { toFun := fun ⟨σ, hσ⟩ k =>
        { toFun := fun ⟨b, hb⟩ => ⟨σ b, by rw [hσ b, hb]⟩
          invFun := fun ⟨a, ha⟩ => ⟨σ.symm a, by rw [← hσ (σ.symm a), Equiv.apply_symm_apply, ha]⟩
          left_inv := fun ⟨b, _⟩ => by ext; simp
          right_inv := fun ⟨a, _⟩ => by ext; simp }
      invFun := fun f =>
        ⟨(Equiv.sigmaFiberEquiv ψ).symm.trans
            ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv φ)),
         fun b => (f (ψ b) ⟨b, rfl⟩).2⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        ext b
        rfl
      right_inv := fun f => by
        funext k
        ext ⟨b, hb⟩
        subst hb
        rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  unfold multiFact
  refine Finset.prod_congr rfl fun k _ => ?_
  have hcard_φ : Fintype.card {a : ι // φ a = k} = countVec φ k := by
    rw [countVec_apply, Fintype.card_subtype]
  have hcard_ψ : Fintype.card {b : ι // ψ b = k} = countVec ψ k := by
    rw [countVec_apply, Fintype.card_subtype]
  have hcard_eq : Fintype.card {b : ι // ψ b = k} = Fintype.card {a : ι // φ a = k} := by
    rw [hcard_ψ, hcard_φ, heq]
  let e₀ : {b : ι // ψ b = k} ≃ {a : ι // φ a = k} := Fintype.equivOfCardEq hcard_eq
  have hequiv : ({b : ι // ψ b = k} ≃ {a : ι // φ a = k}) ≃ Equiv.Perm {a : ι // φ a = k} :=
    Equiv.equivCongr e₀ (Equiv.refl _)
  rw [Fintype.card_congr hequiv, Fintype.card_perm, hcard_φ]

/-- **Master Gram–Fischer permanent identity**: the Fischer inner product of two products of
linear forms equals the permanent of their Gram matrix. -/
theorem fischerInner_prod_linForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v w : ι → (κ → ℂ)) :
    fischerInner (∏ a : ι, linForm (v a)) (∏ b : ι, linForm (w b)) =
      (Matrix.of fun a b : ι => gram (v a) (w b)).permanent := by
  classical
  -- Expand LHS in monomials.
  rw [prod_linForm_eq v, prod_linForm_eq w, fischerInner_sum_left]
  simp_rw [fischerInner_sum_right, fischerInner_monomial]
  -- Expand RHS permanent over permutations and index choices.
  have hrhs :
      (Matrix.of fun a b : ι => gram (v a) (w b)).permanent =
        ∑ φ : ι → κ, ∑ ψ : ι → κ,
          if countVec φ = countVec ψ then
            star (∏ a : ι, v a (φ a)) * (∏ b : ι, w b (ψ b)) * (multiFact (countVec φ) : ℂ)
          else 0 := by
    unfold Matrix.permanent
    simp only [Matrix.of_apply, gram]
    have h1 :
        (∑ σ : Equiv.Perm ι, ∏ b : ι, ∑ k : κ, star (v (σ b) k) * w b k) =
          ∑ σ : Equiv.Perm ι, ∑ ψ : ι → κ,
            star (∏ a : ι, v a (ψ (σ.symm a))) * (∏ b : ι, w b (ψ b)) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [Finset.prod_mul_distrib, star_prod]
      congr 1
      have hre : ∏ b : ι, star (v (σ b) (ψ b)) = ∏ a : ι, star (v a (ψ (σ.symm a))) := by
        simpa using (Equiv.prod_comp σ.symm (fun b => star (v (σ b) (ψ b)))).symm
      rw [hre]
    rw [h1]
    have h2 :
        (∑ σ : Equiv.Perm ι, ∑ ψ : ι → κ,
          star (∏ a : ι, v a (ψ (σ.symm a))) * (∏ b : ι, w b (ψ b))) =
        ∑ φ : ι → κ, ∑ ψ : ι → κ,
          ∑ σ : Equiv.Perm ι,
            if ∀ b : ι, φ (σ b) = ψ b then
              star (∏ a : ι, v a (φ a)) * (∏ b : ι, w b (ψ b))
            else 0 := by
      calc
        (∑ σ : Equiv.Perm ι, ∑ ψ : ι → κ,
            star (∏ a : ι, v a (ψ (σ.symm a))) * (∏ b : ι, w b (ψ b)))
            = ∑ σ : Equiv.Perm ι, ∑ ψ : ι → κ, ∑ φ : ι → κ,
                if φ = ψ ∘ σ.symm then
                  star (∏ a : ι, v a (φ a)) * (∏ b : ι, w b (ψ b))
                else 0 := by
              refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ψ _ => ?_
              rw [Finset.sum_ite_eq' Finset.univ (ψ ∘ σ.symm)]
              simp [Function.comp]
        _ = ∑ σ : Equiv.Perm ι, ∑ φ : ι → κ, ∑ ψ : ι → κ,
              if ∀ b : ι, φ (σ b) = ψ b then
                star (∏ a : ι, v a (φ a)) * (∏ b : ι, w b (ψ b))
              else 0 := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun ψ _ => ?_
              have hiff : φ = ψ ∘ σ.symm ↔ ∀ b : ι, φ (σ b) = ψ b := by
                constructor
                · rintro rfl b; simp
                · intro h; funext a; simpa using h (σ.symm a)
              simp [hiff]
        _ = ∑ φ : ι → κ, ∑ σ : Equiv.Perm ι, ∑ ψ : ι → κ,
              if ∀ b : ι, φ (σ b) = ψ b then
                star (∏ a : ι, v a (φ a)) * (∏ b : ι, w b (ψ b))
              else 0 := Finset.sum_comm
        _ = ∑ φ : ι → κ, ∑ ψ : ι → κ, ∑ σ : Equiv.Perm ι,
              if ∀ b : ι, φ (σ b) = ψ b then
                star (∏ a : ι, v a (φ a)) * (∏ b : ι, w b (ψ b))
              else 0 := Finset.sum_congr rfl fun φ _ => Finset.sum_comm
    rw [h2]
    refine Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun ψ _ => ?_
    by_cases heq : countVec φ = countVec ψ
    · simp only [heq, ↓reduceIte]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun σ : Equiv.Perm ι => ∀ b : ι, φ (σ b) = ψ b).card =
          multiFact (countVec φ) := by
        rw [← Fintype.card_subtype]
        exact card_perm_comp_eq φ ψ heq
      rw [hcard, heq, mul_comm]
    · simp only [heq, ↓reduceIte]
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hne : ¬ (∀ b : ι, φ (σ b) = ψ b) := by
        intro h
        have hcomp : φ ∘ σ = ψ := funext h
        apply heq
        rw [← hcomp, countVec_comp_perm]
      simp [hne]
  rw [hrhs]

/-- First-derivative Fischer norm identity:
`‖∂_k f‖_F² = ∑_ν (ν k) · ‖f_ν‖² · ν!`. -/
theorem fischerNormSq_pderiv (k : κ) (f : MvPolynomial κ ℂ) :
    fischerNormSq (MvPolynomial.pderiv k f) =
      ∑ ν ∈ f.support, (ν k : ℝ) * (‖f.coeff ν‖ ^ 2 * (multiFact ν : ℝ)) := by
  have hrepr : MvPolynomial.pderiv k f =
      ∑ ν ∈ f.support.filter (fun ν => ν k ≠ 0),
        MvPolynomial.monomial (ν - Finsupp.single k 1) (f.coeff ν * (ν k : ℂ)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    have hstep : ∀ ν ∈ f.support,
        MvPolynomial.pderiv k (MvPolynomial.monomial ν (f.coeff ν)) =
          if ν k ≠ 0 then
            MvPolynomial.monomial (ν - Finsupp.single k 1) (f.coeff ν * (ν k : ℂ))
          else 0 := by
      intro ν _
      rw [MvPolynomial.pderiv_monomial]
      by_cases hk : ν k = 0
      · simp [hk]
      · simp [hk]
    rw [Finset.sum_congr rfl hstep, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hinner : fischerInner (MvPolynomial.pderiv k f) (MvPolynomial.pderiv k f) =
      ((∑ ν ∈ f.support, (ν k : ℝ) * (‖f.coeff ν‖ ^ 2 * (multiFact ν : ℝ)) : ℝ) : ℂ) := by
    rw [hrepr, fischerInner_sum_left]
    simp_rw [fischerInner_sum_right, fischerInner_monomial]
    have hdiag : ∀ ν ∈ f.support.filter (fun ν => ν k ≠ 0),
        (∑ μ ∈ f.support.filter (fun ν => ν k ≠ 0),
          if ν - Finsupp.single k 1 = μ - Finsupp.single k 1 then
            star (f.coeff ν * (ν k : ℂ)) * (f.coeff μ * (μ k : ℂ)) *
              (multiFact (ν - Finsupp.single k 1) : ℂ)
          else 0) =
        (((ν k : ℝ) * (‖f.coeff ν‖ ^ 2 * (multiFact ν : ℝ)) : ℝ) : ℂ) := by
      intro ν hν
      have hνk : 1 ≤ ν k := Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hν).2
      have hinj : ∀ μ ∈ f.support.filter (fun ν => ν k ≠ 0),
          (ν - Finsupp.single k 1 = μ - Finsupp.single k 1) ↔ μ = ν := by
        intro μ hμ
        have hμk : 1 ≤ μ k := Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hμ).2
        constructor
        · intro heq
          ext x
          have hx := DFunLike.congr_fun heq x
          by_cases hxk : x = k
          · subst hxk
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hx
            omega
          · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hxk, tsub_zero] at hx
            exact hx.symm
        · rintro rfl; rfl
      have hsum_eq :
          (∑ μ ∈ f.support.filter (fun ν => ν k ≠ 0),
            if ν - Finsupp.single k 1 = μ - Finsupp.single k 1 then
              star (f.coeff ν * (ν k : ℂ)) * (f.coeff μ * (μ k : ℂ)) *
                (multiFact (ν - Finsupp.single k 1) : ℂ)
            else 0) =
          ∑ μ ∈ f.support.filter (fun ν => ν k ≠ 0),
            if μ = ν then
              star (f.coeff ν * (ν k : ℂ)) * (f.coeff μ * (μ k : ℂ)) *
                (multiFact (ν - Finsupp.single k 1) : ℂ)
            else 0 :=
        Finset.sum_congr rfl fun μ hμ => by simp [hinj μ hμ]
      rw [hsum_eq, Finset.sum_ite_eq' _ ν]
      simp only [hν, ↓reduceIte]
      have hmf : (ν k : ℂ) * (multiFact (ν - Finsupp.single k 1) : ℂ) = (multiFact ν : ℂ) := by
        exact_mod_cast multiFact_sub_single_mul hνk
      calc
        star (f.coeff ν * (ν k : ℂ)) * (f.coeff ν * (ν k : ℂ)) *
            (multiFact (ν - Finsupp.single k 1) : ℂ)
            = (ν k : ℂ) * (star (f.coeff ν) * f.coeff ν) *
                ((ν k : ℂ) * (multiFact (ν - Finsupp.single k 1) : ℂ)) := by
              rw [star_mul, Complex.star_def, map_natCast]
              ring
        _ = (ν k : ℂ) * ((‖f.coeff ν‖ ^ 2 : ℝ) : ℂ) * (multiFact ν : ℂ) := by
              rw [star_mul_self_eq_ofReal_norm_sq, hmf]
        _ = (((ν k : ℝ) * (‖f.coeff ν‖ ^ 2 * (multiFact ν : ℝ)) : ℝ) : ℂ) := by
              push_cast; ring
    rw [Finset.sum_congr rfl hdiag, Complex.ofReal_sum]
    refine Finset.sum_subset (Finset.filter_subset (fun ν => ν k ≠ 0) f.support) fun ν hν hnot => ?_
    have hk0 : ν k = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hν, hne⟩)
    simp [hk0]
  rw [fischerInner_self] at hinner
  exact Complex.ofReal_injective hinner

/-- Second-derivative Fischer norm identity:
`‖∂_k² f‖_F² = ∑_ν (ν k) (ν k - 1) · ‖f_ν‖² · ν!`. -/
theorem fischerNormSq_pderiv_pderiv (k : κ) (f : MvPolynomial κ ℂ) :
    fischerNormSq (MvPolynomial.pderiv k (MvPolynomial.pderiv k f)) =
      ∑ ν ∈ f.support, (ν k : ℝ) * ((ν k : ℝ) - 1) * (‖f.coeff ν‖ ^ 2 * (multiFact ν : ℝ)) := by
  have hrepr : MvPolynomial.pderiv k (MvPolynomial.pderiv k f) =
      ∑ ν ∈ f.support.filter (fun ν => 2 ≤ ν k),
        MvPolynomial.monomial (ν - Finsupp.single k 2)
          (f.coeff ν * (ν k : ℂ) * ((ν k - 1 : ℕ) : ℂ)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum, map_sum]
    have hstep : ∀ ν ∈ f.support,
        MvPolynomial.pderiv k (MvPolynomial.pderiv k (MvPolynomial.monomial ν (f.coeff ν))) =
          if 2 ≤ ν k then
            MvPolynomial.monomial (ν - Finsupp.single k 2)
              (f.coeff ν * (ν k : ℂ) * ((ν k - 1 : ℕ) : ℂ))
          else 0 := by
      intro ν _
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
      have hval : (ν - Finsupp.single k (1 : ℕ)) k = ν k - 1 := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      have hsub : ν - Finsupp.single k 1 - Finsupp.single k 1 = ν - Finsupp.single k 2 := by
        ext x
        by_cases hx : x = k
        · subst hx; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hx]
      rw [hval, hsub]
      by_cases h2 : 2 ≤ ν k
      · simp [h2]
      · have h01 : ν k = 0 ∨ ν k = 1 := by omega
        rcases h01 with h0 | h1
        · simp [h0]
        · simp [h1]
    rw [Finset.sum_congr rfl hstep, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hinner :
      fischerInner (MvPolynomial.pderiv k (MvPolynomial.pderiv k f))
        (MvPolynomial.pderiv k (MvPolynomial.pderiv k f)) =
      ((∑ ν ∈ f.support,
        (ν k : ℝ) * ((ν k : ℝ) - 1) * (‖f.coeff ν‖ ^ 2 * (multiFact ν : ℝ)) : ℝ) : ℂ) := by
    rw [hrepr, fischerInner_sum_left]
    simp_rw [fischerInner_sum_right, fischerInner_monomial]
    have hdiag : ∀ ν ∈ f.support.filter (fun ν => 2 ≤ ν k),
        (∑ μ ∈ f.support.filter (fun ν => 2 ≤ ν k),
          if ν - Finsupp.single k 2 = μ - Finsupp.single k 2 then
            star (f.coeff ν * (ν k : ℂ) * ((ν k - 1 : ℕ) : ℂ)) *
              (f.coeff μ * (μ k : ℂ) * ((μ k - 1 : ℕ) : ℂ)) *
              (multiFact (ν - Finsupp.single k 2) : ℂ)
          else 0) =
        (((ν k : ℝ) * ((ν k : ℝ) - 1) * (‖f.coeff ν‖ ^ 2 * (multiFact ν : ℝ)) : ℝ) : ℂ) := by
      intro ν hν
      have hνk : 2 ≤ ν k := (Finset.mem_filter.mp hν).2
      have hinj : ∀ μ ∈ f.support.filter (fun ν => 2 ≤ ν k),
          (ν - Finsupp.single k 2 = μ - Finsupp.single k 2) ↔ μ = ν := by
        intro μ hμ
        have hμk : 2 ≤ μ k := (Finset.mem_filter.mp hμ).2
        constructor
        · intro heq
          ext x
          have hx := DFunLike.congr_fun heq x
          by_cases hxk : x = k
          · subst hxk
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hx
            omega
          · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hxk, tsub_zero] at hx
            exact hx.symm
        · rintro rfl; rfl
      have hsum_eq :
          (∑ μ ∈ f.support.filter (fun ν => 2 ≤ ν k),
            if ν - Finsupp.single k 2 = μ - Finsupp.single k 2 then
              star (f.coeff ν * (ν k : ℂ) * ((ν k - 1 : ℕ) : ℂ)) *
                (f.coeff μ * (μ k : ℂ) * ((μ k - 1 : ℕ) : ℂ)) *
                (multiFact (ν - Finsupp.single k 2) : ℂ)
            else 0) =
          ∑ μ ∈ f.support.filter (fun ν => 2 ≤ ν k),
            if μ = ν then
              star (f.coeff ν * (ν k : ℂ) * ((ν k - 1 : ℕ) : ℂ)) *
                (f.coeff μ * (μ k : ℂ) * ((μ k - 1 : ℕ) : ℂ)) *
                (multiFact (ν - Finsupp.single k 2) : ℂ)
            else 0 :=
        Finset.sum_congr rfl fun μ hμ => by simp [hinj μ hμ]
      rw [hsum_eq, Finset.sum_ite_eq' _ ν]
      simp only [hν, ↓reduceIte]
      have hmf : (ν k : ℂ) * ((ν k - 1 : ℕ) : ℂ) * (multiFact (ν - Finsupp.single k 2) : ℂ) =
          (multiFact ν : ℂ) := by
        exact_mod_cast multiFact_sub_two_mul hνk
      have hsub_castC : ((ν k - 1 : ℕ) : ℂ) = (ν k : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ ν k), Nat.cast_one]
      calc
        star (f.coeff ν * (ν k : ℂ) * ((ν k - 1 : ℕ) : ℂ)) *
            (f.coeff ν * (ν k : ℂ) * ((ν k - 1 : ℕ) : ℂ)) *
            (multiFact (ν - Finsupp.single k 2) : ℂ)
            = (ν k : ℂ) * ((ν k - 1 : ℕ) : ℂ) * (star (f.coeff ν) * f.coeff ν) *
                ((ν k : ℂ) * ((ν k - 1 : ℕ) : ℂ) *
                  (multiFact (ν - Finsupp.single k 2) : ℂ)) := by
              rw [star_mul, star_mul, Complex.star_def, map_natCast, map_natCast]
              ring
        _ = (ν k : ℂ) * ((ν k : ℂ) - 1) * ((‖f.coeff ν‖ ^ 2 : ℝ) : ℂ) * (multiFact ν : ℂ) := by
              rw [star_mul_self_eq_ofReal_norm_sq, hmf, hsub_castC]
        _ = (((ν k : ℝ) * ((ν k : ℝ) - 1) * (‖f.coeff ν‖ ^ 2 * (multiFact ν : ℝ)) : ℝ) : ℂ) := by
              push_cast; ring
    rw [Finset.sum_congr rfl hdiag, Complex.ofReal_sum]
    refine Finset.sum_subset (Finset.filter_subset (fun ν => 2 ≤ ν k) f.support) fun ν hν hnot => ?_
    have hlt : ν k < 2 := by
      by_contra hge
      exact hnot (Finset.mem_filter.mpr ⟨hν, Nat.le_of_not_lt hge⟩)
    have h01 : ν k = 0 ∨ ν k = 1 := by omega
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [fischerInner_self] at hinner
  exact Complex.ofReal_injective hinner

omit [Fintype κ] [DecidableEq κ] in
lemma pderiv_prod {ι : Type*} [DecidableEq ι] (k : κ) (s : Finset ι)
    (g : ι → MvPolynomial κ ℂ) :
    MvPolynomial.pderiv k (∏ j ∈ s, g j) =
      ∑ j ∈ s, MvPolynomial.pderiv k (g j) * ∏ j' ∈ s.erase j, g j' := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih, Finset.mul_sum, Finset.sum_insert ha,
      Finset.erase_insert ha]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    have ha_erase : a ∉ s.erase j := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert ha_erase]
    ring

end FischerSpace

section GramLowerBound

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Square-root factorization of a positive semidefinite complex matrix `M = Rᴴ * R`. -/
private lemma exists_conjTranspose_mul_self {M : Matrix β β ℂ} (hM : M.PosSemidef) :
    ∃ R : Matrix β β ℂ, Rᴴ * R = M := by
  let U : Matrix β β ℂ := (hM.1.eigenvectorUnitary : Matrix β β ℂ)
  let D : Matrix β β ℂ := Matrix.diagonal fun k => (Real.sqrt (hM.1.eigenvalues k) : ℂ)
  refine ⟨D * Uᴴ, ?_⟩
  have hD_herm : Dᴴ = D := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [D, Matrix.conjTranspose_apply]
    · simp [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hjk,
        Matrix.diagonal_apply_ne _ (Ne.symm hjk)]
  have hD_sq : D * D = Matrix.diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    have hnn : 0 ≤ hM.1.eigenvalues k := hM.eigenvalues_nonneg k
    change ((Real.sqrt (hM.1.eigenvalues k) : ℂ) * (Real.sqrt (hM.1.eigenvalues k) : ℂ)) =
      (hM.1.eigenvalues k : ℂ)
    exact_mod_cast Real.mul_self_sqrt hnn
  have hspec := hM.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  calc
    (D * Uᴴ)ᴴ * (D * Uᴴ) = U * Dᴴ * (D * Uᴴ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = U * (D * D) * Uᴴ := by rw [hD_herm]; simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) * Uᴴ := by rw [hD_sq]
    _ = M := by
      simpa [U, Matrix.star_eq_conjTranspose] using hspec.symm

/-- **Occupation representation and Lemma 1 (Gram lower bound)** for `bipartiteBlock X`:
`B.permanent` is real and at least `1`, and its logarithm satisfies the second-factorial-moment
lower bound. -/
theorem bipartiteBlock_permanent_and_log_bound {X : Matrix α β ℂ}
    (hB : (bipartiteBlock X).PosSemidef) :
    (bipartiteBlock X).permanent.im = 0 ∧
    1 ≤ (bipartiteBlock X).permanent.re ∧
    ∑ i : α, (rowWeightSum X i * Real.log 2 -
      ((rowWeightSum X i) ^ 2 - rowWeightSqSum X i) * Real.log (4 / 3)) ≤
      Real.log (bipartiteBlock X).permanent.re := by
  -- Step 1: Gram realization `bipartiteBlock X = Gram(u, w)` in `α ⊕ β → ℂ`.
  obtain ⟨R, hR⟩ := exists_conjTranspose_mul_self (one_sub_conjTranspose_mul_posSemidef hB)
  let u : α → (α ⊕ β → ℂ) := fun i => Pi.single (Sum.inl i) (1 : ℂ)
  let w : β → (α ⊕ β → ℂ) := fun j => Sum.elim (fun i => X i j) (fun k => R k j)
  have hgram_uu : ∀ i i' : α, gram (u i) (u i') = (1 : Matrix α α ℂ) i i' := by
    intro i i'
    unfold gram
    rw [Fintype.sum_sum_type]
    have hR0 : ∑ j : β, star (u i (Sum.inr j)) * u i' (Sum.inr j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [u]
    rw [hR0, add_zero]
    by_cases h : i = i'
    · subst h
      rw [Finset.sum_eq_single i]
      · simp [u]
      · intro k _ hki
        simp [u, Pi.single_eq_of_ne (fun heq => hki (Sum.inl.inj heq))]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · rw [Matrix.one_apply_ne h]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k = i
      · subst hki
        simp [u, Pi.single_eq_of_ne (fun heq => h (Sum.inl.inj heq))]
      · simp [u, Pi.single_eq_of_ne (fun heq => hki (Sum.inl.inj heq))]
  have hgram_uw : ∀ i : α, ∀ j : β, gram (u i) (w j) = X i j := by
    intro i j
    unfold gram w
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hR0 : ∑ k : β, star (u i (Sum.inr k)) * R k j = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [u]
    rw [hR0, add_zero, Finset.sum_eq_single i]
    · simp [u]
    · intro k _ hki
      simp [u, Pi.single_eq_of_ne (fun heq => hki (Sum.inl.inj heq))]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hgram_wu : ∀ j : β, ∀ i : α, gram (w j) (u i) = Xᴴ j i := by
    intro j i
    unfold gram w
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hR0 : ∑ k : β, star (R k j) * u i (Sum.inr k) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [u]
    rw [hR0, add_zero, Finset.sum_eq_single i]
    · simp [u, Matrix.conjTranspose_apply]
    · intro k _ hki
      simp [u, Pi.single_eq_of_ne (fun heq => hki (Sum.inl.inj heq))]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hgram_ww : ∀ j j' : β, gram (w j) (w j') = (1 : Matrix β β ℂ) j j' := by
    intro j j'
    have hentry : (Xᴴ * X + Rᴴ * R) j j' = (1 : Matrix β β ℂ) j j' := by
      rw [hR]
      simp
    rw [← hentry]
    unfold gram w
    rw [Fintype.sum_sum_type]
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hgram_block :
      Matrix.of (fun x y : α ⊕ β => gram (Sum.elim u w x) (Sum.elim u w y)) = bipartiteBlock X := by
    ext (i | j) (i' | j')
    · simpa [bipartiteBlock] using hgram_uu i i'
    · simpa [bipartiteBlock] using hgram_uw i j'
    · simpa [bipartiteBlock] using hgram_wu j i'
    · simpa [bipartiteBlock] using hgram_ww j j'
  -- Step 2: Subset orthonormality for products of `linForm (w j)`.
  have hsub_ortho : ∀ S T : Finset β, S.card = T.card →
      fischerInner (∏ j ∈ S, linForm (w j)) (∏ j ∈ T, linForm (w j)) =
        if S = T then 1 else 0 := by
    intro S T hcard
    by_cases hST : S = T
    · subst hST
      simp only [↓reduceIte]
      have hprodS : ∏ j ∈ S, linForm (w j) = ∏ a : S, linForm (w a.1) :=
        (Finset.prod_coe_sort S fun j => linForm (w j)).symm
      rw [hprodS, fischerInner_prod_linForm]
      have hmat : (Matrix.of fun a b : S => gram (w a.1) (w b.1)) = (1 : Matrix S S ℂ) := by
        ext a b
        rw [Matrix.of_apply, hgram_ww]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
          simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne hne]
      rw [hmat, Matrix.permanent_one]
    · simp only [hST, ↓reduceIte]
      have hcard_coe : Fintype.card S = Fintype.card T := by simp [hcard]
      let eST : S ≃ T := Fintype.equivOfCardEq hcard_coe
      have hprodS : ∏ j ∈ S, linForm (w j) = ∏ a : S, linForm (w a.1) :=
        (Finset.prod_coe_sort S fun j => linForm (w j)).symm
      have hprodT : ∏ j ∈ T, linForm (w j) = ∏ a : S, linForm (w (eST a).1) := by
        rw [← Finset.prod_coe_sort T fun j => linForm (w j)]
        exact (Equiv.prod_comp eST fun b : T => linForm (w b.1)).symm
      rw [hprodS, hprodT, fischerInner_prod_linForm]
      have hnot_sub : ¬ S ⊆ T := fun hsub =>
        hST (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm))
      obtain ⟨j₀, hj₀S, hj₀T⟩ := Finset.not_subset.mp hnot_sub
      refine TruthMines.Core.permanent_eq_zero_of_row_zero _ ⟨j₀, hj₀S⟩ fun b => ?_
      rw [Matrix.of_apply, hgram_ww]
      have hne : j₀ ≠ (eST b).1 := fun h => hj₀T (h ▸ (eST b).2)
      exact Matrix.one_apply_ne hne
  -- Step 3: Define `q = ∏ j, linForm (w j)` and occupation probabilities `prob ν`.
  let q : MvPolynomial (α ⊕ β) ℂ := ∏ j : β, linForm (w j)
  let prob : ((α ⊕ β) →₀ ℕ) → ℝ := fun ν => ‖q.coeff ν‖ ^ 2 * (multiFact ν : ℝ)
  have hprob_nonneg : ∀ ν, 0 ≤ prob ν := fun ν =>
    mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hq_norm : ∑ ν ∈ q.support, prob ν = 1 := by
    have h1 : fischerInner q q = 1 := by
      simpa [q] using hsub_ortho Finset.univ Finset.univ rfl
    rw [fischerInner_self] at h1
    exact Complex.ofReal_injective h1
  -- Step 4: Occupation formula for `(bipartiteBlock X).permanent`.
  let δL : (α ⊕ β) →₀ ℕ := ∑ i : α, Finsupp.single (Sum.inl i) 1
  have hlin_u : ∀ i : α, linForm (u i) = MvPolynomial.X (Sum.inl i) := by
    intro i
    unfold linForm
    rw [Fintype.sum_sum_type]
    have hR0 : (∑ j : β, MvPolynomial.C (u i (Sum.inr j)) *
        MvPolynomial.X (Sum.inr j : α ⊕ β) : MvPolynomial (α ⊕ β) ℂ) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [u]
    rw [hR0, add_zero, Finset.sum_eq_single i]
    · simp [u]
    · intro k _ hki
      simp [u, Pi.single_eq_of_ne (fun heq => hki (Sum.inl.inj heq))]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hprod_u : ∏ i : α, linForm (u i) = MvPolynomial.monomial δL (1 : ℂ) := by
    have h1 : ∏ i : α, linForm (u i) = ∏ i : α, MvPolynomial.monomial (Finsupp.single (Sum.inl i) 1) 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hlin_u i, MvPolynomial.X]
    rw [h1, prod_monomial_eq]
    simp [δL]
  have hmf_shift : ∀ ν : (α ⊕ β) →₀ ℕ,
      multiFact (δL + ν) = multiFact ν * ∏ i : α, (1 + ν (Sum.inl i)) := by
    intro ν
    unfold multiFact
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    have hL : ∀ i : α, (δL + ν) (Sum.inl i) = ν (Sum.inl i) + 1 := by
      intro i
      simp only [Finsupp.add_apply, δL, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single i]
      · simp [add_comm]
      · intro k _ hki
        simp [Finsupp.single_eq_of_ne (fun heq => hki (Sum.inl.inj heq).symm)]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hR' : ∀ j : β, (δL + ν) (Sum.inr j) = ν (Sum.inr j) := by
      intro j
      simp only [Finsupp.add_apply, δL, Finsupp.finsetSum_apply]
      have h0 : ∑ i : α, Finsupp.single (Sum.inl i) (1 : ℕ) (Sum.inr j) = 0 :=
        Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne Sum.inr_ne_inl
      rw [h0, zero_add]
    have hprodL : ∏ i : α, ((δL + ν) (Sum.inl i)).factorial =
        (∏ i : α, (ν (Sum.inl i)).factorial) * (∏ i : α, (1 + ν (Sum.inl i))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hL i, Nat.factorial_succ]
      ring
    have hprodR : ∏ j : β, ((δL + ν) (Sum.inr j)).factorial =
        ∏ j : β, (ν (Sum.inr j)).factorial :=
      Finset.prod_congr rfl fun j _ => by rw [hR' j]
    rw [hprodL, hprodR]
    ring
  have hperm_eq : (bipartiteBlock X).permanent =
      ((∑ ν ∈ q.support, prob ν * ∏ i : α, (1 + (ν (Sum.inl i) : ℝ)) : ℝ) : ℂ) := by
    have h1 : (bipartiteBlock X).permanent =
        fischerInner (MvPolynomial.monomial δL 1 * q) (MvPolynomial.monomial δL 1 * q) := by
      rw [← hgram_block, ← fischerInner_prod_linForm]
      have hprod : ∏ x : α ⊕ β, linForm (Sum.elim u w x) = MvPolynomial.monomial δL 1 * q := by
        rw [Fintype.prod_sum_type]
        simp [hprod_u, q]
      rw [hprod]
    rw [h1]
    have hexp : MvPolynomial.monomial δL 1 * q =
        ∑ ν ∈ q.support, MvPolynomial.monomial (δL + ν) (q.coeff ν) := by
      conv_lhs => rw [q.as_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hexp, fischerInner_sum_left]
    simp_rw [fischerInner_sum_right, fischerInner_monomial]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    have hinj : ∀ μ ∈ q.support, (δL + ν = δL + μ) ↔ μ = ν := fun μ _ => by
      constructor
      · intro h; exact (add_left_cancel h).symm
      · rintro rfl; rfl
    have hsum_eq :
        (∑ μ ∈ q.support,
          if δL + ν = δL + μ then
            star (q.coeff ν) * q.coeff μ * (multiFact (δL + ν) : ℂ)
          else 0) =
        ∑ μ ∈ q.support,
          if μ = ν then
            star (q.coeff ν) * q.coeff μ * (multiFact (δL + ν) : ℂ)
          else 0 :=
      Finset.sum_congr rfl fun μ hμ => by simp [hinj μ hμ]
    rw [hsum_eq, Finset.sum_ite_eq' _ ν]
    simp only [hν, ↓reduceIte]
    rw [hmf_shift ν, star_mul_self_eq_ofReal_norm_sq]
    simp only [prob, Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
    push_cast
    ring
  have hperm_im : (bipartiteBlock X).permanent.im = 0 := by
    rw [hperm_eq, Complex.ofReal_im]
  have hperm_re : (bipartiteBlock X).permanent.re =
      ∑ ν ∈ q.support, prob ν * ∏ i : α, (1 + (ν (Sum.inl i) : ℝ)) := by
    rw [hperm_eq, Complex.ofReal_re]
  have hperm_ge1 : 1 ≤ (bipartiteBlock X).permanent.re := by
    calc
      (1 : ℝ) = ∑ ν ∈ q.support, prob ν := hq_norm.symm
      _ ≤ ∑ ν ∈ q.support, prob ν * ∏ i : α, (1 + (ν (Sum.inl i) : ℝ)) := by
        refine Finset.sum_le_sum fun ν _ => ?_
        have hnat : 1 ≤ ∏ i : α, (1 + ν (Sum.inl i)) :=
          Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => by omega)
        have hprod_ge1 : (1 : ℝ) ≤ ∏ i : α, (1 + (ν (Sum.inl i) : ℝ)) := by
          exact_mod_cast hnat
        nlinarith [hprob_nonneg ν]
      _ = (bipartiteBlock X).permanent.re := hperm_re.symm
  -- Step 5: Compute first and second factorial moments of `ν (Sum.inl i)` via `pderiv`.
  have hpderiv_w : ∀ i : α, ∀ j : β,
      MvPolynomial.pderiv (Sum.inl i) (linForm (w j)) = MvPolynomial.C (X i j) := by
    intro i j
    unfold linForm
    rw [map_sum, Fintype.sum_sum_type]
    have hR0 : ∑ k : β, MvPolynomial.pderiv (Sum.inl i)
        (MvPolynomial.C (w j (Sum.inr k)) * MvPolynomial.X (Sum.inr k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne Sum.inr_ne_inl, mul_zero]
    rw [hR0, add_zero, Finset.sum_eq_single i]
    · rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self, mul_one]
      rfl
    · intro k _ hki
      rw [MvPolynomial.pderiv_C_mul,
        MvPolynomial.pderiv_X_of_ne (fun heq => hki (Sum.inl.inj heq)), mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hfirst_moment : ∀ i : α,
      ∑ ν ∈ q.support, (ν (Sum.inl i) : ℝ) * prob ν = rowWeightSum X i := by
    intro i
    have hpd : MvPolynomial.pderiv (Sum.inl i) q =
        ∑ j : β, MvPolynomial.C (X i j) * ∏ j' ∈ Finset.univ.erase j, linForm (w j') := by
      dsimp only [q]
      rw [pderiv_prod]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpderiv_w i j]
    have hnorm_alg : fischerNormSq (MvPolynomial.pderiv (Sum.inl i) q) = rowWeightSum X i := by
      have hinner : fischerInner (MvPolynomial.pderiv (Sum.inl i) q)
          (MvPolynomial.pderiv (Sum.inl i) q) = (rowWeightSum X i : ℂ) := by
        rw [hpd, fischerInner_sum_left]
        simp_rw [fischerInner_sum_right, fischerInner_C_mul_left, fischerInner_C_mul_right]
        have hterm : ∀ j : β,
            (∑ j' : β, star (X i j) * (X i j' *
              fischerInner (∏ k ∈ Finset.univ.erase j, linForm (w k))
                (∏ k ∈ Finset.univ.erase j', linForm (w k)))) =
            ((‖X i j‖ ^ 2 : ℝ) : ℂ) := by
          intro j
          have hstep : ∀ j' : β,
              star (X i j) * (X i j' *
                fischerInner (∏ k ∈ Finset.univ.erase j, linForm (w k))
                  (∏ k ∈ Finset.univ.erase j', linForm (w k))) =
              if j' = j then star (X i j) * X i j' else 0 := by
            intro j'
            have hcard : (Finset.univ.erase j).card = (Finset.univ.erase j').card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j),
                Finset.card_erase_of_mem (Finset.mem_univ j')]
            rw [hsub_ortho _ _ hcard]
            have hiff : Finset.univ.erase j = Finset.univ.erase j' ↔ j' = j := by
              constructor
              · intro heq
                by_contra hne
                have hmem : j' ∈ Finset.univ.erase j :=
                  Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j'⟩
                rw [heq] at hmem
                exact (Finset.mem_erase.mp hmem).1 rfl
              · rintro rfl; rfl
            simp [hiff]
          rw [Finset.sum_congr rfl fun j' _ => hstep j', Finset.sum_ite_eq' Finset.univ j]
          simp only [Finset.mem_univ, ↓reduceIte]
          exact star_mul_self_eq_ofReal_norm_sq (X i j)
        rw [Finset.sum_congr rfl fun j _ => hterm j]
        simp [rowWeightSum, Complex.ofReal_sum]
      rw [fischerInner_self] at hinner
      exact Complex.ofReal_injective hinner
    rw [← hnorm_alg, fischerNormSq_pderiv]
  have hsecond_moment : ∀ i : α,
      ∑ ν ∈ q.support, (ν (Sum.inl i) : ℝ) * ((ν (Sum.inl i) : ℝ) - 1) * prob ν =
        2 * ((rowWeightSum X i) ^ 2 - rowWeightSqSum X i) := by
    intro i
    have hpd1 : MvPolynomial.pderiv (Sum.inl i) q =
        ∑ j : β, MvPolynomial.C (X i j) * ∏ j' ∈ Finset.univ.erase j, linForm (w j') := by
      dsimp only [q]
      rw [pderiv_prod]
      exact Finset.sum_congr rfl fun j _ => by rw [hpderiv_w i j]
    have hpd2 : MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inl i) q) =
        ∑ j : β, ∑ j' ∈ Finset.univ.erase j,
          MvPolynomial.C (X i j * X i j') *
            ∏ m ∈ (Finset.univ.erase j).erase j', linForm (w m) := by
      rw [hpd1, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MvPolynomial.pderiv_C_mul, pderiv_prod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [hpderiv_w i j', ← mul_assoc, ← map_mul]
    have hnorm_alg :
        fischerNormSq (MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inl i) q)) =
          2 * ((rowWeightSum X i) ^ 2 - rowWeightSqSum X i) := by
      have hinner :
          fischerInner (MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inl i) q))
            (MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inl i) q)) =
          ((2 * ((rowWeightSum X i) ^ 2 - rowWeightSqSum X i) : ℝ) : ℂ) := by
        rw [hpd2, fischerInner_sum_left]
        simp_rw [fischerInner_sum_left, fischerInner_sum_right, fischerInner_C_mul_left,
          fischerInner_C_mul_right]
        have hpair : ∀ j₁ : β, ∀ j₁' ∈ Finset.univ.erase j₁,
            (∑ j₂ : β, ∑ j₂' ∈ Finset.univ.erase j₂,
              star (X i j₁ * X i j₁') * (X i j₂ * X i j₂' *
                fischerInner (∏ m ∈ (Finset.univ.erase j₁).erase j₁', linForm (w m))
                  (∏ m ∈ (Finset.univ.erase j₂).erase j₂', linForm (w m)))) =
            ((2 * (‖X i j₁‖ ^ 2 * ‖X i j₁'‖ ^ 2) : ℝ) : ℂ) := by
          intro j₁ j₁' hj₁'
          have hne1 : j₁' ≠ j₁ := (Finset.mem_erase.mp hj₁').1
          have hcard1 : ((Finset.univ.erase j₁).erase j₁').card = Fintype.card β - 2 := by
            rw [Finset.card_erase_of_mem hj₁', Finset.card_erase_of_mem (Finset.mem_univ j₁),
              Finset.card_univ, Nat.sub_sub]
          have hinner_j2 : ∀ j₂ : β,
              (∑ j₂' ∈ Finset.univ.erase j₂,
                star (X i j₁ * X i j₁') * (X i j₂ * X i j₂' *
                  fischerInner (∏ m ∈ (Finset.univ.erase j₁).erase j₁', linForm (w m))
                    (∏ m ∈ (Finset.univ.erase j₂).erase j₂', linForm (w m)))) =
              if j₂ = j₁ then ((‖X i j₁‖ ^ 2 * ‖X i j₁'‖ ^ 2 : ℝ) : ℂ)
              else if j₂ = j₁' then ((‖X i j₁‖ ^ 2 * ‖X i j₁'‖ ^ 2 : ℝ) : ℂ)
              else 0 := by
            intro j₂
            have hstep : ∀ j₂' ∈ Finset.univ.erase j₂,
                star (X i j₁ * X i j₁') * (X i j₂ * X i j₂' *
                  fischerInner (∏ m ∈ (Finset.univ.erase j₁).erase j₁', linForm (w m))
                    (∏ m ∈ (Finset.univ.erase j₂).erase j₂', linForm (w m))) =
                if (j₂ = j₁ ∧ j₂' = j₁') ∨ (j₂ = j₁' ∧ j₂' = j₁) then
                  star (X i j₁ * X i j₁') * (X i j₂ * X i j₂')
                else 0 := by
              intro j₂' hj₂'
              have hne2 : j₂' ≠ j₂ := (Finset.mem_erase.mp hj₂').1
              have hcard2 : ((Finset.univ.erase j₂).erase j₂').card = Fintype.card β - 2 := by
                rw [Finset.card_erase_of_mem hj₂', Finset.card_erase_of_mem (Finset.mem_univ j₂),
                  Finset.card_univ, Nat.sub_sub]
              rw [hsub_ortho _ _ (hcard1.trans hcard2.symm)]
              have hiff : (Finset.univ.erase j₁).erase j₁' = (Finset.univ.erase j₂).erase j₂' ↔
                  (j₂ = j₁ ∧ j₂' = j₁') ∨ (j₂ = j₁' ∧ j₂' = j₁) := by
                constructor
                · intro heq
                  have hj₂_not : j₂ ∉ (Finset.univ.erase j₁).erase j₁' := by
                    rw [heq]; simp
                  have hj₂'_not : j₂' ∉ (Finset.univ.erase j₁).erase j₁' := by
                    rw [heq]; simp
                  have hj₂_or : j₂ = j₁' ∨ j₂ = j₁ := by
                    simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and_or,
                      not_not] at hj₂_not
                    exact hj₂_not
                  have hj₂'_or : j₂' = j₁' ∨ j₂' = j₁ := by
                    simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and_or,
                      not_not] at hj₂'_not
                    exact hj₂'_not
                  rcases hj₂_or with rfl | rfl <;> rcases hj₂'_or with rfl | rfl
                  · exact False.elim (hne2 rfl)
                  · exact Or.inr ⟨rfl, rfl⟩
                  · exact Or.inl ⟨rfl, rfl⟩
                  · exact False.elim (hne2 rfl)
                · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · rfl
                  · ext m; simp [and_comm]
              simp [hiff]
            rw [Finset.sum_congr rfl hstep]
            by_cases h21 : j₂ = j₁
            · subst j₂
              simp only [↓reduceIte, true_and, hne1.symm, false_and, or_false]
              rw [Finset.sum_ite_eq' _ j₁']
              simp only [hj₁', ↓reduceIte]
              rw [star_mul]
              calc
                star (X i j₁') * star (X i j₁) * (X i j₁ * X i j₁')
                    = (star (X i j₁) * X i j₁) * (star (X i j₁') * X i j₁') := by ring
                _ = ((‖X i j₁‖ ^ 2 * ‖X i j₁'‖ ^ 2 : ℝ) : ℂ) := by
                    rw [star_mul_self_eq_ofReal_norm_sq, star_mul_self_eq_ofReal_norm_sq]
                    push_cast; rfl
            · by_cases h21' : j₂ = j₁'
              · subst j₂
                simp only [h21, ↓reduceIte, false_and, true_and, false_or]
                have hj₁_mem : j₁ ∈ Finset.univ.erase j₁' :=
                  Finset.mem_erase.mpr ⟨hne1.symm, Finset.mem_univ j₁⟩
                rw [Finset.sum_ite_eq' _ j₁]
                simp only [hj₁_mem, ↓reduceIte]
                rw [star_mul]
                calc
                  star (X i j₁') * star (X i j₁) * (X i j₁' * X i j₁)
                      = (star (X i j₁) * X i j₁) * (star (X i j₁') * X i j₁') := by ring
                  _ = ((‖X i j₁‖ ^ 2 * ‖X i j₁'‖ ^ 2 : ℝ) : ℂ) := by
                      rw [star_mul_self_eq_ofReal_norm_sq, star_mul_self_eq_ofReal_norm_sq]
                      push_cast; rfl
              · simp [h21, h21']
          rw [Finset.sum_congr rfl fun j₂ _ => hinner_j2 j₂]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
          have hj₁'_mem : j₁' ∈ Finset.univ.erase j₁ := hj₁'
          rw [← Finset.add_sum_erase (Finset.univ.erase j₁) _ hj₁'_mem]
          have hrest :
              ∑ j₂ ∈ (Finset.univ.erase j₁).erase j₁',
                (if j₂ = j₁ then ((‖X i j₁‖ ^ 2 * ‖X i j₁'‖ ^ 2 : ℝ) : ℂ)
                else if j₂ = j₁' then ((‖X i j₁‖ ^ 2 * ‖X i j₁'‖ ^ 2 : ℝ) : ℂ)
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun j₂ hj₂ => ?_
            have hne_a : j₂ ≠ j₁' := (Finset.mem_erase.mp hj₂).1
            have hne_b : j₂ ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1
            simp [hne_a, hne_b]
          rw [hrest, add_zero]
          simp only [↓reduceIte, hne1]
          push_cast
          ring
        have houter :
            (∑ j₁ : β, ∑ j₁' ∈ Finset.univ.erase j₁,
              ((2 * (‖X i j₁‖ ^ 2 * ‖X i j₁'‖ ^ 2) : ℝ) : ℂ)) =
            ((2 * ((rowWeightSum X i) ^ 2 - rowWeightSqSum X i) : ℝ) : ℂ) := by
          have hreal :
              (∑ j₁ : β, ∑ j₁' ∈ Finset.univ.erase j₁,
                2 * (‖X i j₁‖ ^ 2 * ‖X i j₁'‖ ^ 2)) =
              2 * ((rowWeightSum X i) ^ 2 - rowWeightSqSum X i) := by
            have hsplit : ∀ j₁ : β,
                ∑ j₁' ∈ Finset.univ.erase j₁, ‖X i j₁‖ ^ 2 * ‖X i j₁'‖ ^ 2 =
                  ‖X i j₁‖ ^ 2 * rowWeightSum X i - (‖X i j₁‖ ^ 2) ^ 2 := by
              intro j₁
              have hfull :
                  ‖X i j₁‖ ^ 2 * ‖X i j₁‖ ^ 2 +
                    ∑ j₁' ∈ Finset.univ.erase j₁, ‖X i j₁‖ ^ 2 * ‖X i j₁'‖ ^ 2 =
                  ∑ j₁' : β, ‖X i j₁‖ ^ 2 * ‖X i j₁'‖ ^ 2 :=
                Finset.add_sum_erase Finset.univ (fun j₁' => ‖X i j₁‖ ^ 2 * ‖X i j₁'‖ ^ 2)
                  (Finset.mem_univ j₁)
              have hrhs : (∑ j₁' : β, ‖X i j₁‖ ^ 2 * ‖X i j₁'‖ ^ 2) =
                  ‖X i j₁‖ ^ 2 * rowWeightSum X i := by
                rw [← Finset.mul_sum]
                rfl
              rw [hrhs] at hfull
              linarith [sq (‖X i j₁‖ ^ 2)]
            have hfactor :
                (∑ j₁ : β, ∑ j₁' ∈ Finset.univ.erase j₁,
                  2 * (‖X i j₁‖ ^ 2 * ‖X i j₁'‖ ^ 2)) =
                2 * ∑ j₁ : β, (‖X i j₁‖ ^ 2 * rowWeightSum X i - (‖X i j₁‖ ^ 2) ^ 2) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j₁ _ => ?_
              rw [← Finset.mul_sum, hsplit j₁]
            rw [hfactor, Finset.sum_sub_distrib, ← Finset.sum_mul]
            change 2 * (rowWeightSum X i * rowWeightSum X i - rowWeightSqSum X i) =
              2 * ((rowWeightSum X i) ^ 2 - rowWeightSqSum X i)
            ring
          rw [← hreal]
          simp [Complex.ofReal_sum]
        rw [Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl (hpair j₁), houter]
      rw [fischerInner_self] at hinner
      exact Complex.ofReal_injective hinner
    rw [← hnorm_alg, fischerNormSq_pderiv_pderiv]
  -- Step 6: Apply Jensen's inequality for `Real.log` and `log_one_add_ge_nat`.
  have hlog_ge :
      ∑ i : α, (rowWeightSum X i * Real.log 2 -
        ((rowWeightSum X i) ^ 2 - rowWeightSqSum X i) * Real.log (4 / 3)) ≤
      Real.log (bipartiteBlock X).permanent.re := by
    have hmem : ∀ ν ∈ q.support,
        (∏ i : α, (1 + (ν (Sum.inl i) : ℝ))) ∈ Set.Ioi (0 : ℝ) := fun ν _ =>
      Set.mem_Ioi.mpr (Finset.prod_pos fun i _ => by positivity)
    have hjensen :
        ∑ ν ∈ q.support, prob ν * Real.log (∏ i : α, (1 + (ν (Sum.inl i) : ℝ))) ≤
          Real.log (∑ ν ∈ q.support, prob ν * ∏ i : α, (1 + (ν (Sum.inl i) : ℝ))) := by
      simpa [smul_eq_mul] using
        strictConcaveOn_log_Ioi.concaveOn.le_map_sum
          (fun ν _ => hprob_nonneg ν) hq_norm hmem
    rw [← hperm_re] at hjensen
    have hlog_prod : ∀ ν ∈ q.support,
        Real.log (∏ i : α, (1 + (ν (Sum.inl i) : ℝ))) =
          ∑ i : α, Real.log (1 + (ν (Sum.inl i) : ℝ)) := fun ν _ =>
      Real.log_prod fun i _ => by positivity
    have hpointwise :
        ∑ i : α, (rowWeightSum X i * Real.log 2 -
          ((rowWeightSum X i) ^ 2 - rowWeightSqSum X i) * Real.log (4 / 3)) ≤
        ∑ ν ∈ q.support, prob ν * Real.log (∏ i : α, (1 + (ν (Sum.inl i) : ℝ))) := by
      have hlhs :
          ∑ i : α, (rowWeightSum X i * Real.log 2 -
            ((rowWeightSum X i) ^ 2 - rowWeightSqSum X i) * Real.log (4 / 3)) =
          ∑ i : α, ∑ ν ∈ q.support,
            prob ν * ((ν (Sum.inl i) : ℝ) * Real.log 2 -
              ((ν (Sum.inl i) : ℝ) * ((ν (Sum.inl i) : ℝ) - 1) / 2) * Real.log (4 / 3)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 := hfirst_moment i
        have h2 := hsecond_moment i
        have hcalc :
            ∑ ν ∈ q.support,
              prob ν * ((ν (Sum.inl i) : ℝ) * Real.log 2 -
                ((ν (Sum.inl i) : ℝ) * ((ν (Sum.inl i) : ℝ) - 1) / 2) * Real.log (4 / 3)) =
            (∑ ν ∈ q.support, (ν (Sum.inl i) : ℝ) * prob ν) * Real.log 2 -
              ((∑ ν ∈ q.support, (ν (Sum.inl i) : ℝ) * ((ν (Sum.inl i) : ℝ) - 1) * prob ν) / 2) *
                Real.log (4 / 3) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ν _ => by ring
          · rw [Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ν _ => by ring
        rw [hcalc, h1, h2]
        ring
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_le_sum fun ν hν => ?_
      rw [hlog_prod ν hν, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_left (log_one_add_ge_nat (ν (Sum.inl i))) (hprob_nonneg ν)
    exact le_trans hpointwise hjensen
  exact ⟨hperm_im, hperm_ge1, hlog_ge⟩

theorem bipartiteBlock_permanent_im {X : Matrix α β ℂ} (hB : (bipartiteBlock X).PosSemidef) :
    (bipartiteBlock X).permanent.im = 0 :=
  (bipartiteBlock_permanent_and_log_bound hB).1

theorem one_le_bipartiteBlock_permanent_re {X : Matrix α β ℂ}
    (hB : (bipartiteBlock X).PosSemidef) :
    1 ≤ (bipartiteBlock X).permanent.re :=
  (bipartiteBlock_permanent_and_log_bound hB).2.1

/-- **Lemma 1 (Gram lower bound)**: for a positive semidefinite bipartite block correlation matrix
`B = bipartiteBlock X`,
`∑ i, (r_i log 2 - (r_i^2 - s_i) log (4 / 3)) ≤ log (per B).re`. -/
theorem log_bipartiteBlock_permanent_ge {X : Matrix α β ℂ}
    (hB : (bipartiteBlock X).PosSemidef) :
    ∑ i : α, (rowWeightSum X i * Real.log 2 -
      ((rowWeightSum X i) ^ 2 - rowWeightSqSum X i) * Real.log (4 / 3)) ≤
      Real.log (bipartiteBlock X).permanent.re :=
  (bipartiteBlock_permanent_and_log_bound hB).2.2

end GramLowerBound

end TruthMines.CholletBipartiteCorrelations
