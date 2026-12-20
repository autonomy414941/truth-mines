module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Symmetric Torus Polynomial Approximations and Dual Nullspace Framework

Formalizes the symmetric torus polynomial approximation model of Bhrushundi, Hosseini, Lovett, and
Rao (*ITCS 2019*) and the symmetric LP-duality / binomial-moment nullspace framework of Krishan and
Vishwanathan (*ITCS 2026*; full version `arXiv:2607.12346`, Section 2 and Section 5).

For a Boolean function `f : {0, 1}^n → {0, 1}`, a symmetric real polynomial
`P ∈ ℝ[X₁, ..., Xₙ]` of total degree at most `d` `ε`-approximates `f` on the torus `𝕋 = ℝ / ℤ`
(`IsSymmetricTorusApprox f d ε`) when there exists an integer lift `Z : {0, 1}^n → ℤ` such that
`|P(x) - (1 / 2) f(x) - Z(x)| ≤ ε` at every embedded Boolean point `x ∈ {0, 1}^n ⊆ ℝ^n`, matching
the `P(x) - f(x) / 2 ∈ [-ε, ε] + ℤ` formulation of Bhrushundi et al. and Krishan–Vishwanathan.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.TorusPolynomialBounds

/-- The `n`-dimensional Boolean cube `{0, 1}^n`. -/
abbrev Cube (n : ℕ) : Type := Fin n → Bool

/-- Standard `{0, 1} ⊆ ℝ` embedding of a Boolean point. -/
def boolToReal {n : ℕ} (x : Cube n) : Fin n → ℝ :=
  fun i => if x i then 1 else 0

/-- Set of `1`-coordinates of a Boolean point `x ∈ {0, 1}^n`. -/
def onesFinset {n : ℕ} (x : Cube n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => x i = true)

/-- Hamming weight `|x|` of `x ∈ {0, 1}^n`. -/
def hammingWeight {n : ℕ} (x : Cube n) : ℕ :=
  (onesFinset x).card

/-- Canonical Boolean point `{0, ..., i - 1}` of Hamming weight `i` (for `i ≤ n`). -/
def canonPoint (n : ℕ) (i : Fin (n + 1)) : Cube n :=
  fun k => decide (k.1 < i.1)

lemma hammingWeight_canonPoint (n : ℕ) (i : Fin (n + 1)) :
    hammingWeight (canonPoint n i) = i.1 := by
  unfold hammingWeight onesFinset canonPoint
  have hEq :
      Finset.univ.filter (fun k : Fin n => decide (k.1 < i.1) = true) =
        (Finset.range i.1).attach.map
          ⟨fun a => ⟨a.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp a.2) (Nat.le_of_lt_succ i.2)⟩,
           by intro a b h; cases a; cases b; simpa [Fin.ext_iff] using h⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_map, Finset.mem_attach, Subtype.exists]
    constructor
    · intro hk
      exact ⟨k.1, Finset.mem_range.mpr hk, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact Finset.mem_range.mp ha
  rw [hEq, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- The `n`-bit Boolean `AND` function (`1` iff all coordinates are `true`). -/
def boolAnd (n : ℕ) (x : Cube n) : Bool :=
  decide (hammingWeight x = n)

/-- Permutation invariance of a multivariate polynomial `P ∈ ℝ[X₁, ..., Xₙ]`. -/
def IsSymmetricMvPoly {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ P = P

/-- Symmetric torus polynomial `ε`-approximation of total degree at most `d`: a permutation-invariant
real polynomial `P ∈ ℝ[X₁, ..., Xₙ]` with `P.totalDegree ≤ d` and an integer lift `Z : {0, 1}^n → ℤ`
such that `|P(boolToReal x) - (1 / 2) f(x) - Z(x)| ≤ ε` at every `x ∈ {0, 1}^n`, i.e., `P(x)`
approximates `(1 / 2) f(x) mod ℤ` within `ε` on `{0, 1}^n ⊆ ℝ^n`. -/
noncomputable def IsSymmetricTorusApprox {n : ℕ} (f : Cube n → Bool) (d : ℕ) (ε : ℝ) : Prop :=
  ∃ (P : MvPolynomial (Fin n) ℝ) (Z : Cube n → ℤ),
    P.totalDegree ≤ d ∧
    IsSymmetricMvPoly P ∧
    ∀ x : Cube n,
      |MvPolynomial.eval (boolToReal x) P - (if f x then (1 : ℝ) / 2 else 0) - (Z x : ℝ)| ≤ ε

/-- Integer nullspace `nullspace(M̂(n, d)) ∩ ℤ^{n+1}` of Krishan and Vishwanathan's `(d + 1) × (n + 1)`
binomial matrix `M̂(n, d)_{j, i} = C(i, j)` (`arXiv:2607.12346`, Construction 5). -/
def InSymNullspace (n d : ℕ) (ψ : Fin (n + 1) → ℤ) : Prop :=
  ∀ j : Fin (d + 1), ∑ i : Fin (n + 1), (Nat.choose i.1 j.1 : ℤ) * ψ i = 0

/-- The `ℓ₁`-norm `‖ψ‖₁ = ∑_{i=0}^n |ψ_i|` of an integer vector `ψ ∈ ℤ^{n+1}`. -/
def l1Norm {m : ℕ} (ψ : Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, |ψ i|

/-- Conjecture 4 of Krishan and Vishwanathan (`arXiv:2607.12346`, Section 5.1, p. 22). -/
def KVConjecture4 : Prop :=
  ∀ (n d : ℕ), 0 < n → d < n →
    ∃ ψ : Fin (n + 1) → ℤ,
      ψ ≠ 0 ∧
      InSymNullspace n d ψ ∧
      ψ ⟨n, Nat.lt_succ_self n⟩ = 1 ∧
      ∀ φ : Fin (n + 1) → ℤ, φ ≠ 0 → InSymNullspace n d φ → l1Norm ψ ≤ l1Norm φ

/-! ## Permutation invariance, binomial-moment annihilation, and dual lower bounds -/

lemma exists_perm_of_hammingWeight_eq {n : ℕ} {x y : Cube n}
    (hxy : hammingWeight x = hammingWeight y) :
    ∃ σ : Equiv.Perm (Fin n), y ∘ σ = x := by
  have h1 : (onesFinset x).card = (onesFinset y).card := hxy
  have h2 : (onesFinset x)ᶜ.card = (onesFinset y)ᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, h1]
  let e1 : {i : Fin n // i ∈ onesFinset x} ≃ {i : Fin n // i ∈ onesFinset y} :=
    Finset.equivOfCardEq h1
  let e2 : {i : Fin n // i ∈ (onesFinset x)ᶜ} ≃ {i : Fin n // i ∈ (onesFinset y)ᶜ} :=
    Finset.equivOfCardEq h2
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i =>
        if hi : i ∈ onesFinset x then (e1 ⟨i, hi⟩).1
        else (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1
      invFun := fun j =>
        if hj : j ∈ onesFinset y then (e1.symm ⟨j, hj⟩).1
        else (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
      left_inv := by
        intro i
        by_cases hi : i ∈ onesFinset x
        · have hy : (e1 ⟨i, hi⟩).1 ∈ onesFinset y := (e1 ⟨i, hi⟩).2
          simp [hi, hy]
        · have hy : (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ onesFinset y :=
            Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2
          simp [hi, hy]
      right_inv := by
        intro j
        by_cases hj : j ∈ onesFinset y
        · have hx : (e1.symm ⟨j, hj⟩).1 ∈ onesFinset x := (e1.symm ⟨j, hj⟩).2
          simp [hj, hx]
        · have hx : (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ onesFinset x :=
            Finset.mem_compl.mp (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
          simp [hj, hx] }
  refine ⟨σ, ?_⟩
  funext i
  change y (σ i) = x i
  by_cases hi : i ∈ onesFinset x
  · have hy : σ i ∈ onesFinset y := by
      simp [σ, hi]
    simp only [onesFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi hy
    rw [hi, hy]
  · have hy : σ i ∉ onesFinset y := by
      simpa [σ, hi] using Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2
    simp only [onesFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi hy
    cases hxi : x i <;> cases hyi : y (σ i) <;> simp_all

lemma eval_eq_of_isSymmetricMvPoly_of_hammingWeight_eq {n : ℕ}
    {P : MvPolynomial (Fin n) ℝ} (hSym : IsSymmetricMvPoly P)
    {x y : Cube n} (hxy : hammingWeight x = hammingWeight y) :
    MvPolynomial.eval (boolToReal x) P = MvPolynomial.eval (boolToReal y) P := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_hammingWeight_eq hxy
  have hb : boolToReal x = boolToReal y ∘ σ := by
    funext i; simp [boolToReal, ← congrFun hσ i]
  rw [hb, ← MvPolynomial.eval_rename, hSym σ]

lemma card_powersetCard_filter_subset {n : ℕ} (S : Finset (Fin n)) (i : ℕ) :
    (((Finset.univ : Finset (Fin n)).powersetCard i).filter (fun T => S ⊆ T)).card *
      Nat.choose n S.card =
    Nat.choose n i * Nat.choose i S.card := by
  set k := S.card
  by_cases hki : k ≤ i
  · have hbij :
        (((Finset.univ : Finset (Fin n)).powersetCard i).filter (fun T => S ⊆ T)).card =
          (Sᶜ.powersetCard (i - k)).card := by
      refine Finset.card_bij (fun T _ => T \ S) ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
        rw [Finset.mem_powersetCard]
        refine ⟨?_, by rw [Finset.card_sdiff_of_subset hT.2, hT.1]⟩
        intro a ha
        rw [Finset.mem_sdiff] at ha
        exact Finset.mem_compl.mpr ha.2
      · intro T₁ hT₁ T₂ hT₂ hEq
        simp only [Finset.mem_filter] at hT₁ hT₂
        rw [← Finset.union_sdiff_of_subset hT₁.2, hEq, Finset.union_sdiff_of_subset hT₂.2]
      · intro U hU
        rw [Finset.mem_powersetCard] at hU
        have hdisj : Disjoint S U := by
          rw [Finset.disjoint_left]
          intro a haS haU
          exact (Finset.mem_compl.mp (hU.1 haU)) haS
        refine ⟨S ∪ U, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          refine ⟨?_, Finset.subset_union_left⟩
          rw [Finset.card_union_of_disjoint hdisj, hU.2]
          exact Nat.add_sub_of_le hki
        · exact Finset.union_sdiff_cancel_left hdisj
    rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
    rw [mul_comm, ← Nat.choose_mul hki]
  · have hlt : i < k := Nat.lt_of_not_ge hki
    have hempty :
        ((Finset.univ : Finset (Fin n)).powersetCard i).filter (fun T => S ⊆ T) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T hT hST
      rw [Finset.mem_powersetCard] at hT
      exact Nat.not_le_of_lt hlt (hT.2 ▸ Finset.card_le_card hST)
    rw [hempty, Finset.card_empty, zero_mul, Nat.choose_eq_zero_of_lt hlt, mul_zero]

lemma cubeEquivFinset_card_filter_weight {n : ℕ} (S : Finset (Fin n)) (i : ℕ) :
    ((Finset.univ : Finset (Cube n)).filter
      (fun x => hammingWeight x = i ∧ S ⊆ onesFinset x)).card =
    (((Finset.univ : Finset (Fin n)).powersetCard i).filter (fun T => S ⊆ T)).card := by
  refine Finset.card_bij (fun x _ => onesFinset x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact hx
  · intro x₁ _ x₂ _ hEq
    funext a
    have hmem : (a ∈ onesFinset x₁) ↔ (a ∈ onesFinset x₂) := by rw [hEq]
    simp only [onesFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases hx1 : x₁ a <;> cases hx2 : x₂ a <;> simp_all
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
    let x : Cube n := fun a => decide (a ∈ T)
    have hones : onesFinset x = T := by
      ext a; simp [onesFinset, x]
    refine ⟨x, ?_, hones⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [hammingWeight, hones, hT.1], by rw [hones]; exact hT.2⟩

lemma eval_monomial_boolToReal {n : ℕ} (x : Cube n) (m : Fin n →₀ ℕ) (c : ℝ) :
    MvPolynomial.eval (boolToReal x) (MvPolynomial.monomial m c) =
      if m.support ⊆ onesFinset x then c else 0 := by
  rw [MvPolynomial.eval_monomial]
  split_ifs with hsub
  · have hprod : (∏ i ∈ m.support, boolToReal x i ^ m i) = 1 := by
      refine Finset.prod_eq_one (fun i hi => ?_)
      have hxi : x i = true := by
        simpa [onesFinset] using hsub hi
      simp [boolToReal, hxi]
    simp [Finsupp.prod, hprod]
  · rw [Finset.not_subset] at hsub
    obtain ⟨i, hi, hnot⟩ := hsub
    have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hxi : x i = false := by
      simp only [onesFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      cases h : x i <;> simp_all
    have hzero : boolToReal x i ^ m i = 0 := by
      simp [boolToReal, hxi, zero_pow hmi]
    have hprod : (∏ a ∈ m.support, boolToReal x a ^ m a) = 0 :=
      Finset.prod_eq_zero hi hzero
    simp [Finsupp.prod, hprod]

lemma eval_canonPoint_of_isSymmetricMvPoly {n : ℕ}
    {P : MvPolynomial (Fin n) ℝ} (hSym : IsSymmetricMvPoly P) (i : Fin (n + 1)) :
    MvPolynomial.eval (boolToReal (canonPoint n i)) P =
      ∑ m ∈ P.support,
        (P.coeff m / (Nat.choose n m.support.card : ℝ)) *
          (Nat.choose i.1 m.support.card : ℝ) := by
  have hi : i.1 ≤ n := Nat.le_of_lt_succ i.2
  let W : Finset (Cube n) := Finset.univ.filter (fun x : Cube n => hammingWeight x = i.1)
  have hW_card : W.card = Nat.choose n i.1 := by
    have h1 := cubeEquivFinset_card_filter_weight (n := n) ∅ i.1
    simp only [Finset.empty_subset, and_true] at h1
    simpa [W] using h1
  have hchoose_i_pos : (0 : ℝ) < (Nat.choose n i.1 : ℝ) := by
    exact_mod_cast Nat.choose_pos hi
  have hsum_L :
      (∑ x ∈ W, MvPolynomial.eval (boolToReal x) P) =
        (Nat.choose n i.1 : ℝ) * MvPolynomial.eval (boolToReal (canonPoint n i)) P := by
    have hcongr :
        ∀ x ∈ W, MvPolynomial.eval (boolToReal x) P =
          MvPolynomial.eval (boolToReal (canonPoint n i)) P := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact eval_eq_of_isSymmetricMvPoly_of_hammingWeight_eq hSym
        (hx.2.trans (hammingWeight_canonPoint n i).symm)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hW_card, nsmul_eq_mul]
  have hsum_R :
      (∑ x ∈ W, MvPolynomial.eval (boolToReal x) P) =
        (Nat.choose n i.1 : ℝ) *
          ∑ m ∈ P.support,
            (P.coeff m / (Nat.choose n m.support.card : ℝ)) *
              (Nat.choose i.1 m.support.card : ℝ) := by
    conv_lhs =>
      arg 2
      ext x
      rw [P.as_sum, map_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have hmk : m.support.card ≤ n := by
      simpa using (Finset.card_le_univ m.support)
    have hchoose_k_ne : (Nat.choose n m.support.card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hmk).ne'
    have hinner :
        (∑ x ∈ W, MvPolynomial.eval (boolToReal x) (MvPolynomial.monomial m (P.coeff m))) =
          (((Finset.univ : Finset (Cube n)).filter
            (fun x => hammingWeight x = i.1 ∧ m.support ⊆ onesFinset x)).card : ℝ) * P.coeff m := by
      simp only [eval_monomial_boolToReal]
      rw [← Finset.sum_filter]
      have hflt :
          W.filter (fun x => m.support ⊆ onesFinset x) =
            (Finset.univ : Finset (Cube n)).filter
              (fun x => hammingWeight x = i.1 ∧ m.support ⊆ onesFinset x) := by
        ext x; simp [W]
      rw [hflt, Finset.sum_const, nsmul_eq_mul]
    rw [hinner, cubeEquivFinset_card_filter_weight]
    have hcard_id :
        ((((Finset.univ : Finset (Fin n)).powersetCard i.1).filter
          (fun T => m.support ⊆ T)).card : ℝ) * (Nat.choose n m.support.card : ℝ) =
        (Nat.choose n i.1 : ℝ) * (Nat.choose i.1 m.support.card : ℝ) := by
      exact_mod_cast card_powersetCard_filter_subset m.support i.1
    apply mul_right_cancel₀ hchoose_k_ne
    have hdiv :
        P.coeff m / (Nat.choose n m.support.card : ℝ) * (Nat.choose n m.support.card : ℝ) =
          P.coeff m := div_mul_cancel₀ _ hchoose_k_ne
    calc
      ((((Finset.univ : Finset (Fin n)).powersetCard i.1).filter
          (fun T => m.support ⊆ T)).card : ℝ) * P.coeff m * (Nat.choose n m.support.card : ℝ)
        = ((((Finset.univ : Finset (Fin n)).powersetCard i.1).filter
            (fun T => m.support ⊆ T)).card : ℝ) * (Nat.choose n m.support.card : ℝ) * P.coeff m := by
            ring
      _ = (Nat.choose n i.1 : ℝ) * (Nat.choose i.1 m.support.card : ℝ) * P.coeff m := by
            rw [hcard_id]
      _ = (Nat.choose n i.1 : ℝ) * (Nat.choose i.1 m.support.card : ℝ) *
            (P.coeff m / (Nat.choose n m.support.card : ℝ) *
              (Nat.choose n m.support.card : ℝ)) := by rw [hdiv]
      _ = (Nat.choose n i.1 : ℝ) *
            (P.coeff m / (Nat.choose n m.support.card : ℝ) *
              (Nat.choose i.1 m.support.card : ℝ)) *
            (Nat.choose n m.support.card : ℝ) := by ring
  exact mul_left_cancel₀ hchoose_i_pos.ne' (hsum_L.symm.trans hsum_R)

lemma support_card_le_totalDegree {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    {m : Fin n →₀ ℕ} (hm : m ∈ P.support) :
    m.support.card ≤ P.totalDegree := by
  have h1 : m.support.card ≤ m.sum (fun _ e => e) := by
    unfold Finsupp.sum
    calc
      m.support.card = ∑ _ ∈ m.support, 1 := by simp
      _ ≤ ∑ i ∈ m.support, m i := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have h2 : m.sum (fun _ e => e) ≤ P.totalDegree :=
    Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e)) hm
  exact h1.trans h2

lemma sum_eval_canonPoint_mul_nullspace_eq_zero {n d : ℕ}
    {P : MvPolynomial (Fin n) ℝ} (hdeg : P.totalDegree ≤ d) (hSym : IsSymmetricMvPoly P)
    {ψ : Fin (n + 1) → ℤ} (hψ : InSymNullspace n d ψ) :
    (∑ i : Fin (n + 1), MvPolynomial.eval (boolToReal (canonPoint n i)) P * (ψ i : ℝ)) = 0 := by
  simp_rw [eval_canonPoint_of_isSymmetricMvPoly hSym, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun m hm => ?_)
  have hmd : m.support.card ≤ d := (support_card_le_totalDegree hm).trans hdeg
  have hnull : (∑ i : Fin (n + 1), (Nat.choose i.1 m.support.card : ℝ) * (ψ i : ℝ)) = 0 := by
    have h0 := hψ ⟨m.support.card, Nat.lt_succ_of_le hmd⟩
    exact_mod_cast h0
  calc
    (∑ i : Fin (n + 1),
        P.coeff m / (Nat.choose n m.support.card : ℝ) *
          (Nat.choose i.1 m.support.card : ℝ) * (ψ i : ℝ))
      = (P.coeff m / (Nat.choose n m.support.card : ℝ)) *
          ∑ i : Fin (n + 1), (Nat.choose i.1 m.support.card : ℝ) * (ψ i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring
    _ = 0 := by rw [hnull, mul_zero]

/-- Lemma 5.2 of Krishan and Vishwanathan (`arXiv:2607.12346`, Section 5). -/
theorem not_isSymmetricTorusApprox_of_odd_dual {n d : ℕ}
    (f : Cube n → Bool) {ε : ℝ}
    {ψ : Fin (n + 1) → ℤ} (hψ : InSymNullspace n d ψ)
    (hOdd : Odd (∑ i : Fin (n + 1), (if f (canonPoint n i) then (1 : ℤ) else 0) * ψ i))
    (hBound : 2 * ε * (l1Norm ψ : ℝ) < 1) :
    ¬ IsSymmetricTorusApprox f d ε := by
  rintro ⟨P, Z, hdeg, hSym, hApprox⟩
  have hAnn := sum_eval_canonPoint_mul_nullspace_eq_zero hdeg hSym hψ
  let b : Fin (n + 1) → ℤ := fun i => if f (canonPoint n i) then 1 else 0
  let z : Fin (n + 1) → ℤ := fun i => Z (canonPoint n i)
  let N_int : ℤ := ∑ i : Fin (n + 1), (2 * z i + b i) * ψ i
  have hN_odd : Odd N_int := by
    have hsplit : N_int = 2 * (∑ i : Fin (n + 1), z i * ψ i) + ∑ i : Fin (n + 1), b i * ψ i := by
      unfold N_int
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [hsplit]
    exact Even.add_odd (even_two_mul _) hOdd
  have hN_ne : N_int ≠ 0 := by
    intro h0
    rw [h0] at hN_odd
    exact Int.not_odd_zero hN_odd
  have hN_ge_one : (1 : ℝ) ≤ |(N_int : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |N_int| := Int.one_le_abs hN_ne
    exact_mod_cast h1
  have hN_eq :
      (N_int : ℝ) =
        -2 * ∑ i : Fin (n + 1),
          (MvPolynomial.eval (boolToReal (canonPoint n i)) P -
            (if f (canonPoint n i) then (1 : ℝ) / 2 else 0) - (z i : ℝ)) * (ψ i : ℝ) := by
    have hcast : (N_int : ℝ) = ∑ i : Fin (n + 1), (2 * (z i : ℝ) + (b i : ℝ)) * (ψ i : ℝ) := by
      unfold N_int; push_cast; rfl
    rw [hcast]
    have hb_eq :
        ∀ i : Fin (n + 1),
          (if f (canonPoint n i) then (1 : ℝ) / 2 else 0) = (b i : ℝ) / 2 := by
      intro i; unfold b; split_ifs <;> norm_num
    simp_rw [hb_eq]
    have hlin :
        (∑ i : Fin (n + 1),
          (MvPolynomial.eval (boolToReal (canonPoint n i)) P - (b i : ℝ) / 2 - (z i : ℝ)) *
            (ψ i : ℝ)) =
        (∑ i : Fin (n + 1), MvPolynomial.eval (boolToReal (canonPoint n i)) P * (ψ i : ℝ)) -
          (1 / 2 : ℝ) * ∑ i : Fin (n + 1), (2 * (z i : ℝ) + (b i : ℝ)) * (ψ i : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [hlin, hAnn]
    ring
  have hN_lt_one : |(N_int : ℝ)| < 1 := by
    rw [hN_eq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have hsum_le :
        |∑ i : Fin (n + 1),
          (MvPolynomial.eval (boolToReal (canonPoint n i)) P -
            (if f (canonPoint n i) then (1 : ℝ) / 2 else 0) - (z i : ℝ)) * (ψ i : ℝ)| ≤
        ε * (l1Norm ψ : ℝ) := by
      calc
        |∑ i : Fin (n + 1),
          (MvPolynomial.eval (boolToReal (canonPoint n i)) P -
            (if f (canonPoint n i) then (1 : ℝ) / 2 else 0) - (z i : ℝ)) * (ψ i : ℝ)|
          ≤ ∑ i : Fin (n + 1),
              |(MvPolynomial.eval (boolToReal (canonPoint n i)) P -
                (if f (canonPoint n i) then (1 : ℝ) / 2 else 0) - (z i : ℝ)) * (ψ i : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (n + 1), ε * |(ψ i : ℝ)| := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hApprox (canonPoint n i)) (abs_nonneg _)
        _ = ε * (l1Norm ψ : ℝ) := by
            rw [← Finset.mul_sum]
            unfold l1Norm
            push_cast
            rfl
    linarith
  linarith

/-- Specialization of Lemma 5.2 to `boolAnd n`. -/
theorem not_isSymmetricTorusApprox_boolAnd_of_odd_last {n d : ℕ}
    {ε : ℝ} {ψ : Fin (n + 1) → ℤ} (hψ : InSymNullspace n d ψ)
    (hOdd : Odd (ψ ⟨n, Nat.lt_succ_self n⟩))
    (hBound : 2 * ε * (l1Norm ψ : ℝ) < 1) :
    ¬ IsSymmetricTorusApprox (boolAnd n) d ε := by
  refine not_isSymmetricTorusApprox_of_odd_dual (boolAnd n) hψ ?_ hBound
  have hsum :
      (∑ i : Fin (n + 1), (if boolAnd n (canonPoint n i) then (1 : ℤ) else 0) * ψ i) =
        ψ ⟨n, Nat.lt_succ_self n⟩ := by
    rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
    · simp [boolAnd, hammingWeight_canonPoint]
    · intro i _ hne
      have hi_ne : i.1 ≠ n := fun h => hne (Fin.ext h)
      simp [boolAnd, hammingWeight_canonPoint, hi_ne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hsum]
  exact hOdd

end TruthMines.TorusPolynomialBounds
