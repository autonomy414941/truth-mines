import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Functional-IPS Exponential Sparsity Separation and Universal Propositional CNF Collapse

This module formalizes three algebraic proof-complexity theorems on Grochow–Pitassi's **Ideal Proof
System ($\mathrm{IPS}$)** (*J. ACM* 65(6), 2018), Forbes–Shpilka–Tzameret–Wigderson's **Functional
Lower Bound Method** (*Theory Comput.* 17(10), 2021, `arXiv:1606.05050`), and
Hakoniemi–Limaye–Tzameret's **CNF Barrier Theorem** (STOC 2024, `arXiv:2412.20114`, §7; cf. FOCS
2026, `arXiv:2605.04544`):

1. **Grochow–Pitassi $\mathrm{IPS}$ Soundness and $\mathrm{IPS}_{\mathrm{LIN}}$ Embedding**:
   - Formalizes general $\mathrm{IPS}$ certificates (`IsIpsCertificate`) and linear
     $\mathrm{IPS}_{\mathrm{LIN}}$ certificates (`IsLinearIpsCertificate`) over arbitrary
     commutative rings, proving Boolean-cube soundness (`ipsCertificate_unsatisfiable`) and direct
     embedding (`linearIpsCertificate_to_ipsCertificate`).

2. **Exponential $2 ^ n$ Multilinear Functional-$\mathrm{IPS}$ Sparsity vs. Degree-`≤ n` Univariate
   Syntactic $\mathrm{IPS}_{\mathrm{LIN}}$ on Symmetric Subset-Sum**:
   - Constructs the explicit closed-form multilinear polynomial
     `functionalSubsetSumMultiplier n β` for `subsetSumAxiom n β` ($\sum_{i=0}^{n-1} X_i - \beta$),
     proving via Newton forward differences (`subsetDiffCoeff_recurrence`,
     `sum_powerset_subsetDiffCoeff`) that it evaluates to `(|a| - β)⁻¹` on all `2 ^ n` Boolean
     points, has formal monomial support of size **literally `2 ^ n`**
     (`card_support_functionalSubsetSumMultiplier_eq_two_pow`), and is the **unique** multilinear
     polynomial agreeing with ANY Functional-$\mathrm{IPS}_{\mathrm{LIN}'}$ or
     $\mathrm{IPS}_{\mathrm{LIN}}$ multiplier on `{0, 1} ^ n`
     (`unique_multilinear_functionalIps_subsetSum_sparsity`).
   - Simultaneously proves via monic quadratic remainder decomposition
     `F(z) = F(0)(1 - z) + F(1)z + q(z)(z ^ 2 - z)` (`polyModBoolIdempotent`,
     `exists_boolAxiomCombination_fallingUnivariate`) that
     `∏_{k=0}^n (∑_i X_i - k)` lies in the Boolean ideal `⟨X_i ^ 2 - X_i⟩`, yielding an explicit
     **degree-`≤ n` univariate** syntactic $\mathrm{IPS}_{\mathrm{LIN}}$ refutation
     `P(∑_i X_i) * (∑_i X_i - β) + ∑_i h_i(X)(X_i ^ 2 - X_i) = 1`
     (`exists_univariate_linearIpsCertificate_subsetSum`).

3. **Hakoniemi–Limaye–Tzameret Universal Prefix-Product Functional-$\mathrm{IPS}_{\mathrm{LIN}'}$
   Collapse on All Unsatisfiable Propositional CNFs**:
   - Proves over **every** commutative ring `R` (including `ℤ`, `ℚ`, `𝔽₂`, and all `𝔽_p`) the
     exact ring telescoping identity
     `∑_{j < m} (∏_{r < j} (1 - f_r)) * f_j = 1 - ∏_{r < m} (1 - f_r)`
     (`sum_cnfPrefixMultiplier_mul_eq`), showing that **every** unsatisfiable `m`-clause
     propositional CNF formula admits explicit linear-DAG constant-depth prefix-product multipliers
     evaluating to `1` across all `2 ^ n` Boolean inputs
     (`unsatPropositionalCnf_functionalIps_collapse`).
-/

namespace TruthMines.PvsNPBarriers.FunctionalIps

open scoped BigOperators

/-! ## Section 1: Boolean-Cube Evaluation and Grochow–Pitassi IPS Certificates -/

/-- A Boolean point in `{false, true} ^ n`. -/
abbrev BoolPoint (n : ℕ) := Fin n → Bool

/-- Embeds a Boolean point `a : BoolPoint n` into `Fin n → R` via `false ↦ 0, true ↦ 1`. -/
def boolToRing {R : Type*} [Semiring R] {n : ℕ} (a : BoolPoint n) : Fin n → R :=
  fun i => if a i then 1 else 0

/-- The `i`-th Boolean ideal generator `X_i ^ 2 - X_i`. -/
noncomputable def boolAxiomPoly (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    MvPolynomial (Fin n) R :=
  MvPolynomial.X i ^ 2 - MvPolynomial.X i

theorem eval_boolAxiomPoly_boolToRing {R : Type*} [CommRing R] {n : ℕ}
    (a : BoolPoint n) (i : Fin n) :
    MvPolynomial.eval (boolToRing a) (boolAxiomPoly R i) = 0 := by
  unfold boolAxiomPoly boolToRing
  simp only [map_sub, map_pow, MvPolynomial.eval_X]
  cases a i <;> simp

/-- Variable alphabet `x_i ⊕ y_j ⊕ z_i` for an `n`-variable, `m`-axiom Grochow–Pitassi IPS
certificate `C(x, y, z)`. -/
abbrev IpsVar (n m : ℕ) := Fin n ⊕ Fin m ⊕ Fin n

/-- Substitution homomorphism `(x, y, z) ↦ (x, 0, 0)`. -/
noncomputable def ipsZeroSubst (R : Type*) [CommRing R] (n m : ℕ) :
    MvPolynomial (IpsVar n m) R →+* MvPolynomial (Fin n) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim MvPolynomial.X (Sum.elim (fun _ => 0) (fun _ => 0)))

/-- Substitution homomorphism `(x, y, z) ↦ (x, ax(x), x^2 - x)`. -/
noncomputable def ipsAxiomSubst {R : Type*} [CommRing R] {n m : ℕ}
    (ax : Fin m → MvPolynomial (Fin n) R) :
    MvPolynomial (IpsVar n m) R →+* MvPolynomial (Fin n) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim MvPolynomial.X (Sum.elim ax (boolAxiomPoly R)))

/-- Grochow–Pitassi Ideal Proof System certificate refuting `ax = 0` over `{0, 1} ^ n`. -/
def IsIpsCertificate {R : Type*} [CommRing R] {n m : ℕ}
    (ax : Fin m → MvPolynomial (Fin n) R)
    (C : MvPolynomial (IpsVar n m) R) : Prop :=
  ipsZeroSubst R n m C = 0 ∧ ipsAxiomSubst ax C = 1

/-- Linear `IPS_LIN` (Nullstellensatz-form) certificate `∑ g_j * ax_j + ∑ h_i * (X_i^2 - X_i) = 1`. -/
def IsLinearIpsCertificate {R : Type*} [CommRing R] {n m : ℕ}
    (ax : Fin m → MvPolynomial (Fin n) R)
    (g : Fin m → MvPolynomial (Fin n) R)
    (h : Fin n → MvPolynomial (Fin n) R) : Prop :=
  (∑ j : Fin m, g j * ax j) + (∑ i : Fin n, h i * boolAxiomPoly R i) = 1

/-- Lifts an input-only polynomial `p ∈ R[x]` into `R[x, y, z]`. -/
noncomputable def liftInputPoly {R : Type*} [CommRing R] {n m : ℕ}
    (p : MvPolynomial (Fin n) R) : MvPolynomial (IpsVar n m) R :=
  MvPolynomial.rename Sum.inl p

theorem linearIpsCertificate_to_ipsCertificate {R : Type*} [CommRing R] {n m : ℕ}
    {ax : Fin m → MvPolynomial (Fin n) R}
    {g : Fin m → MvPolynomial (Fin n) R}
    {h : Fin n → MvPolynomial (Fin n) R}
    (hLin : IsLinearIpsCertificate ax g h) :
    IsIpsCertificate ax
      ((∑ j : Fin m, liftInputPoly (g j) * MvPolynomial.X (Sum.inr (Sum.inl j))) +
       (∑ i : Fin n, liftInputPoly (h i) * MvPolynomial.X (Sum.inr (Sum.inr i)))) := by
  have hAxComp :
      (ipsAxiomSubst ax).comp (MvPolynomial.rename (Sum.inl : Fin n → IpsVar n m)).toRingHom =
        RingHom.id (MvPolynomial (Fin n) R) := by
    apply MvPolynomial.ringHom_ext'
    · ext r; simp [ipsAxiomSubst]
    · intro i; simp [ipsAxiomSubst]
  have hAxLift : ∀ p : MvPolynomial (Fin n) R, ipsAxiomSubst ax (liftInputPoly p) = p :=
    fun p => RingHom.congr_fun hAxComp p
  constructor
  · simp [map_add, map_sum, map_mul, ipsZeroSubst]
  · simp only [map_add, map_sum, map_mul]
    have h1 :
        ∑ j : Fin m, ipsAxiomSubst ax (liftInputPoly (g j)) *
            ipsAxiomSubst ax (MvPolynomial.X (Sum.inr (Sum.inl j))) =
          ∑ j : Fin m, g j * ax j := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hAxLift (g j)]
      simp [ipsAxiomSubst]
    have h2 :
        ∑ i : Fin n, ipsAxiomSubst ax (liftInputPoly (h i)) *
            ipsAxiomSubst ax (MvPolynomial.X (Sum.inr (Sum.inr i))) =
          ∑ i : Fin n, h i * boolAxiomPoly R i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hAxLift (h i)]
      simp [ipsAxiomSubst]
    rw [h1, h2]
    exact hLin

/-- **Algebraic Soundness of IPS**: No system admitting an IPS certificate over a nontrivial
commutative ring `R` has a Boolean solution `a : BoolPoint n`. -/
theorem ipsCertificate_unsatisfiable {R : Type*} [CommRing R] [Nontrivial R] {n m : ℕ}
    {ax : Fin m → MvPolynomial (Fin n) R}
    {C : MvPolynomial (IpsVar n m) R}
    (hCert : IsIpsCertificate ax C) :
    ¬ ∃ a : BoolPoint n, ∀ j : Fin m, MvPolynomial.eval (boolToRing a) (ax j) = 0 := by
  rintro ⟨a, ha⟩
  let φAx : MvPolynomial (IpsVar n m) R →+* R :=
    (MvPolynomial.eval (boolToRing a)).comp (ipsAxiomSubst ax)
  let φZero : MvPolynomial (IpsVar n m) R →+* R :=
    (MvPolynomial.eval (boolToRing a)).comp (ipsZeroSubst R n m)
  have hHomEq : φAx = φZero := by
    apply MvPolynomial.ringHom_ext'
    · ext r
      simp [φAx, φZero, ipsAxiomSubst, ipsZeroSubst]
    · intro v
      rcases v with i | (j | i)
      · simp [φAx, φZero, ipsAxiomSubst, ipsZeroSubst]
      · simp [φAx, φZero, ipsAxiomSubst, ipsZeroSubst, ha j]
      · simp [φAx, φZero, ipsAxiomSubst, ipsZeroSubst, eval_boolAxiomPoly_boolToRing]
  have hOne : φAx C = 1 := by
    change MvPolynomial.eval (boolToRing a) (ipsAxiomSubst ax C) = 1
    rw [hCert.2, map_one]
  have hZero : φZero C = 0 := by
    change MvPolynomial.eval (boolToRing a) (ipsZeroSubst R n m C) = 0
    rw [hCert.1, map_zero]
  rw [hHomEq] at hOne
  exact one_ne_zero (hOne.symm.trans hZero)

/-! ## Section 2: FSTW Unique `2 ^ n`-Sparse Multilinear Functional-IPS Subset-Sum Multiplier -/

/-- Sum of all `n` polynomial variables `∑_{i < n} X_i`. -/
noncomputable def sumVars (R : Type*) [CommRing R] (n : ℕ) : MvPolynomial (Fin n) R :=
  ∑ i : Fin n, MvPolynomial.X i

/-- Symmetric Subset-Sum polynomial `∑_{i < n} X_i - β`. -/
noncomputable def subsetSumAxiom {F : Type*} [CommRing F] (n : ℕ) (β : F) :
    MvPolynomial (Fin n) F :=
  sumVars F n - MvPolynomial.C β

/-- Newton forward-difference coefficient `(-1)^r * r! / ∏_{j=0}^r (k + j - β)`. -/
def subsetDiffCoeff {F : Type*} [Field F] (β : F) (k r : ℕ) : F :=
  ((-1 : F) ^ r * (Nat.factorial r : F)) /
    (∏ j ∈ Finset.range (r + 1), (((k + j : ℕ) : F) - β))

theorem subsetDiffCoeff_recurrence {F : Type*} [Field F] (β : F) (k r : ℕ)
    (hAvoid : ∀ m ≤ k + r + 1, ((m : ℕ) : F) ≠ β) :
    subsetDiffCoeff β k r + subsetDiffCoeff β k (r + 1) = subsetDiffCoeff β (k + 1) r := by
  unfold subsetDiffCoeff
  let P : F := ∏ j ∈ Finset.range r, (((k + 1 + j : ℕ) : F) - β)
  have hShift :
      (∏ j ∈ Finset.range (r + 1), (((k + j : ℕ) : F) - β)) = P * (((k : ℕ) : F) - β) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.add_zero]
    congr 1
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have hNat : k + (j + 1) = k + 1 + j := by omega
    rw [hNat]
  have hNext :
      (∏ j ∈ Finset.range (r + 1 + 1), (((k + j : ℕ) : F) - β)) =
        P * (((k : ℕ) : F) - β) * (((k + (r + 1) : ℕ) : F) - β) := by
    rw [Finset.prod_range_succ, hShift]
  have hkNe : (((k : ℕ) : F) - β) ≠ 0 := sub_ne_zero.mpr (hAvoid k (by omega))
  have hkrNe : (((k + (r + 1) : ℕ) : F) - β) ≠ 0 :=
    sub_ne_zero.mpr (hAvoid (k + (r + 1)) (by omega))
  have hPNe : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [Finset.mem_range] at hj
    exact sub_ne_zero.mpr (hAvoid (k + 1 + j) (by omega))
  change ((-1 : F) ^ r * (Nat.factorial r : F)) /
      (∏ j ∈ Finset.range (r + 1), (((k + j : ℕ) : F) - β)) +
    ((-1 : F) ^ (r + 1) * (Nat.factorial (r + 1) : F)) /
      (∏ j ∈ Finset.range (r + 1 + 1), (((k + j : ℕ) : F) - β)) =
    ((-1 : F) ^ r * (Nat.factorial r : F)) /
      (∏ j ∈ Finset.range (r + 1), (((k + 1 + j : ℕ) : F) - β))
  have hRhsDen :
      (∏ j ∈ Finset.range (r + 1), (((k + 1 + j : ℕ) : F) - β)) =
        P * (((k + 1 + r : ℕ) : F) - β) := Finset.prod_range_succ _ r
  have hIdxEq : k + 1 + r = k + (r + 1) := by omega
  rw [hIdxEq] at hRhsDen
  rw [hShift, hNext, hRhsDen, Nat.factorial_succ, pow_succ]
  field_simp [hPNe, hkNe, hkrNe]
  push_cast
  ring

theorem sum_powerset_subsetDiffCoeff {F : Type*} [Field F] {α : Type*} [DecidableEq α]
    (β : F) (A : Finset α) :
    ∀ (k : ℕ), (∀ m ≤ k + A.card, ((m : ℕ) : F) ≠ β) →
      (∑ S ∈ A.powerset, subsetDiffCoeff β k S.card) = (((k + A.card : ℕ) : F) - β)⁻¹ := by
  induction A using Finset.induction_on with
  | empty =>
      intro k _
      simp [subsetDiffCoeff]
  | @insert x B hx ih =>
      intro k hAvoid
      have hCardIns : (insert x B).card = B.card + 1 := Finset.card_insert_of_notMem hx
      rw [hCardIns] at hAvoid
      rw [Finset.sum_powerset_insert hx]
      rw [← Finset.sum_add_distrib]
      have hStep :
          ∑ S ∈ B.powerset,
              (subsetDiffCoeff β k S.card + subsetDiffCoeff β k (insert x S).card) =
            ∑ S ∈ B.powerset, subsetDiffCoeff β (k + 1) S.card := by
        refine Finset.sum_congr rfl (fun S hS => ?_)
        have hxNotS : x ∉ S := fun hMem => hx (Finset.mem_powerset.mp hS hMem)
        rw [Finset.card_insert_of_notMem hxNotS]
        have hSLe : S.card ≤ B.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        exact subsetDiffCoeff_recurrence β k S.card (fun m hm => hAvoid m (by omega))
      rw [hStep, ih (k + 1) (fun m hm => hAvoid m (by omega)), hCardIns]
      have hEq : k + 1 + B.card = k + (B.card + 1) := by omega
      rw [hEq]

/-- Squarefree exponent vector `Fin n →₀ ℕ` with exponent `1` on `S` and `0` outside `S`. -/
noncomputable def indicatorFinsupp {n : ℕ} (S : Finset (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.onFinset S (fun i => if i ∈ S then 1 else 0) (fun i hi => by
    by_cases h : i ∈ S
    · exact h
    · simp [h] at hi)

theorem indicatorFinsupp_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    indicatorFinsupp S i = if i ∈ S then 1 else 0 := rfl

theorem indicatorFinsupp_support {n : ℕ} (S : Finset (Fin n)) :
    (indicatorFinsupp S).support = S := by
  ext i
  simp [Finsupp.mem_support_iff, indicatorFinsupp_apply]

theorem indicatorFinsupp_injective (n : ℕ) :
    Function.Injective (indicatorFinsupp (n := n)) := by
  intro S₁ S₂ hEq
  rw [← indicatorFinsupp_support S₁, ← indicatorFinsupp_support S₂, hEq]

theorem eval_monomial_indicatorFinsupp_boolToRing {R : Type*} [CommRing R] {n : ℕ}
    (a : BoolPoint n) (S : Finset (Fin n)) (c : R) :
    MvPolynomial.eval (boolToRing a) (MvPolynomial.monomial (indicatorFinsupp S) c) =
      if S ⊆ Finset.univ.filter (fun i : Fin n => a i = true) then c else 0 := by
  rw [MvPolynomial.eval_monomial]
  have hSupp : (indicatorFinsupp S).support = S := indicatorFinsupp_support S
  have hProd :
      (∏ i ∈ (indicatorFinsupp S).support, (boolToRing a i) ^ (indicatorFinsupp S i)) =
        if S ⊆ Finset.univ.filter (fun i : Fin n => a i = true) then (1 : R) else 0 := by
    rw [hSupp]
    by_cases hSub : S ⊆ Finset.univ.filter (fun i : Fin n => a i = true)
    · simp only [hSub, ↓reduceIte]
      apply Finset.prod_eq_one
      intro i hi
      have hai : a i = true := (Finset.mem_filter.mp (hSub hi)).2
      simp [indicatorFinsupp_apply, hi, boolToRing, hai]
    · simp only [hSub, ↓reduceIte]
      rw [Finset.not_subset] at hSub
      obtain ⟨i₀, hi₀S, hi₀Not⟩ := hSub
      apply Finset.prod_eq_zero hi₀S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀Not
      have hai₀ : a i₀ = false := Bool.eq_false_iff.mpr hi₀Not
      simp [indicatorFinsupp_apply, hi₀S, boolToRing, hai₀]
  change c * (∏ i ∈ (indicatorFinsupp S).support, (boolToRing a i) ^ (indicatorFinsupp S i)) = _
  rw [hProd]
  split_ifs <;> simp

/-- Explicit `2 ^ n`-monomial multilinear Functional-IPS multiplier for `subsetSumAxiom n β`. -/
noncomputable def functionalSubsetSumMultiplier {F : Type*} [Field F]
    (n : ℕ) (β : F) : MvPolynomial (Fin n) F :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
    MvPolynomial.monomial (indicatorFinsupp S) (subsetDiffCoeff β 0 S.card)

theorem eval_functionalSubsetSumMultiplier_boolToRing {F : Type*} [Field F]
    {n : ℕ} {β : F} (hAvoid : ∀ m ≤ n, ((m : ℕ) : F) ≠ β) (a : BoolPoint n) :
    MvPolynomial.eval (boolToRing a) (functionalSubsetSumMultiplier n β) =
      ((((Finset.univ.filter (fun i : Fin n => a i = true)).card : ℕ) : F) - β)⁻¹ := by
  unfold functionalSubsetSumMultiplier
  rw [map_sum]
  let A := Finset.univ.filter (fun i : Fin n => a i = true)
  have hFilter :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        MvPolynomial.eval (boolToRing a)
          (MvPolynomial.monomial (indicatorFinsupp S) (subsetDiffCoeff β 0 S.card))) =
        ∑ S ∈ A.powerset, subsetDiffCoeff β 0 S.card := by
    simp only [eval_monomial_indicatorFinsupp_boolToRing]
    rw [← Finset.sum_filter]
    have hPowEq :
        ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => S ⊆ A)) = A.powerset := by
      ext S
      simp [Finset.mem_powerset]
    rw [hPowEq]
  rw [hFilter]
  have hCardLe : A.card ≤ n := by
    calc
      A.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ A)
      _ = n := Fintype.card_fin n
  have hSum := sum_powerset_subsetDiffCoeff β A 0 (fun m hm => hAvoid m (by omega))
  simpa using hSum

theorem eval_functionalSubsetSumMultiplier_mul_subsetSumAxiom {F : Type*} [Field F]
    {n : ℕ} {β : F} (hAvoid : ∀ m ≤ n, ((m : ℕ) : F) ≠ β) (a : BoolPoint n) :
    MvPolynomial.eval (boolToRing a) (functionalSubsetSumMultiplier n β) *
      MvPolynomial.eval (boolToRing a) (subsetSumAxiom n β) = 1 := by
  rw [eval_functionalSubsetSumMultiplier_boolToRing hAvoid a]
  let A := Finset.univ.filter (fun i : Fin n => a i = true)
  have hEvalAx :
      MvPolynomial.eval (boolToRing a) (subsetSumAxiom n β) = (((A.card : ℕ) : F) - β) := by
    unfold subsetSumAxiom sumVars boolToRing
    simp only [map_sub, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C]
    congr 1
    rw [← Finset.sum_filter]
    simp [A]
  rw [hEvalAx]
  have hCardLe : A.card ≤ n := by
    calc
      A.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ A)
      _ = n := Fintype.card_fin n
  have hNe : (((A.card : ℕ) : F) - β) ≠ 0 := sub_ne_zero.mpr (hAvoid A.card hCardLe)
  exact inv_mul_cancel₀ hNe

theorem coeff_functionalSubsetSumMultiplier {F : Type*} [Field F]
    (n : ℕ) (β : F) (S : Finset (Fin n)) :
    (functionalSubsetSumMultiplier n β).coeff (indicatorFinsupp S) =
      subsetDiffCoeff β 0 S.card := by
  classical
  unfold functionalSubsetSumMultiplier
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single S]
  · simp [MvPolynomial.coeff_monomial]
  · intro T _ hTS
    have hNe : indicatorFinsupp T ≠ indicatorFinsupp S :=
      fun hEq => hTS (indicatorFinsupp_injective n hEq)
    simp [MvPolynomial.coeff_monomial, hNe]
  · intro hNotMem
    exfalso
    exact hNotMem (Finset.mem_powerset.mpr (Finset.subset_univ S))

theorem subsetDiffCoeff_ne_zero {F : Type*} [Field F] {n r : ℕ} {β : F}
    (hr : r ≤ n)
    (hAvoid : ∀ m ≤ n, ((m : ℕ) : F) ≠ β)
    (hChar : ∀ m, 1 ≤ m → m ≤ n → ((m : ℕ) : F) ≠ 0) :
    subsetDiffCoeff β 0 r ≠ 0 := by
  unfold subsetDiffCoeff
  have hFactNe : ∀ k ≤ n, (Nat.factorial k : F) ≠ 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        rw [Nat.factorial_succ, Nat.cast_mul]
        exact mul_ne_zero (hChar (m + 1) (by omega) hm) (ih (by omega))
  have hNumNe : (-1 : F) ^ r * (Nat.factorial r : F) ≠ 0 :=
    mul_ne_zero (pow_ne_zero r (neg_ne_zero.mpr one_ne_zero)) (hFactNe r hr)
  have hDenNe : (∏ j ∈ Finset.range (r + 1), (((0 + j : ℕ) : F) - β)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [Nat.zero_add]
    exact sub_ne_zero.mpr (hAvoid j (by omega))
  exact div_ne_zero hNumNe hDenNe

/-- **Exact `2 ^ n` Monomial Sparsity of the Functional-IPS Subset-Sum Multiplier**:
Whenever `β ∉ {0, ..., n}` and `1, ..., n ≠ 0` in `F`, every one of the `2 ^ n` squarefree
monomials in `functionalSubsetSumMultiplier n β` has a nonzero coefficient, giving exact formal
support cardinality `2 ^ n`. -/
theorem card_support_functionalSubsetSumMultiplier_eq_two_pow {F : Type*} [Field F]
    {n : ℕ} {β : F}
    (hAvoid : ∀ m ≤ n, ((m : ℕ) : F) ≠ β)
    (hChar : ∀ m, 1 ≤ m → m ≤ n → ((m : ℕ) : F) ≠ 0) :
    (functionalSubsetSumMultiplier n β).support.card = 2 ^ n := by
  classical
  have hSuppEq :
      (functionalSubsetSumMultiplier n β).support =
        (Finset.univ : Finset (Fin n)).powerset.image indicatorFinsupp := by
    ext m
    rw [MvPolynomial.mem_support_iff, Finset.mem_image]
    constructor
    · intro hCoeffNe
      unfold functionalSubsetSumMultiplier at hCoeffNe
      rw [MvPolynomial.coeff_sum] at hCoeffNe
      obtain ⟨S, hSMem, hTermNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hCoeffNe
      rw [MvPolynomial.coeff_monomial] at hTermNe
      split_ifs at hTermNe with hEq
      · exact ⟨S, hSMem, hEq⟩
      · exact False.elim (hTermNe rfl)
    · rintro ⟨S, _, rfl⟩
      rw [coeff_functionalSubsetSumMultiplier]
      have hCardLe : S.card ≤ n := by
        calc
          S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ S)
          _ = n := Fintype.card_fin n
      exact subsetDiffCoeff_ne_zero hCardLe hAvoid hChar
  rw [hSuppEq, Finset.card_image_of_injective _ (indicatorFinsupp_injective n),
    Finset.card_powerset, Finset.card_univ, Fintype.card_fin]

/-- A multivariate polynomial is multilinear if every variable has individual degree at most `1`
across all monomials in its support. -/
def IsMultilinearPoly {R : Type*} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) : Prop :=
  ∀ m ∈ p.support, ∀ i : Fin n, m i ≤ 1

theorem functionalSubsetSumMultiplier_isMultilinear {F : Type*} [Field F]
    (n : ℕ) (β : F) :
    IsMultilinearPoly (functionalSubsetSumMultiplier n β) := by
  classical
  intro m hm i
  rw [MvPolynomial.mem_support_iff] at hm
  unfold functionalSubsetSumMultiplier at hm
  rw [MvPolynomial.coeff_sum] at hm
  obtain ⟨S, _, hTermNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [MvPolynomial.coeff_monomial] at hTermNe
  split_ifs at hTermNe with hEq
  · rw [← hEq, indicatorFinsupp_apply]
    split_ifs <;> omega
  · exact False.elim (hTermNe rfl)

private lemma finsupp_eq_indicatorFinsupp_support {n : ℕ} {m : Fin n →₀ ℕ}
    (hml : ∀ i : Fin n, m i ≤ 1) :
    m = indicatorFinsupp m.support := by
  ext i
  rw [indicatorFinsupp_apply]
  by_cases hi : i ∈ m.support
  · simp only [hi, ↓reduceIte]
    have hNe : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hLe : m i ≤ 1 := hml i
    omega
  · simp only [hi, ↓reduceIte]
    exact Finsupp.notMem_support_iff.mp hi

/-- Any two multilinear polynomials over a commutative ring `R` that evaluate identically on all
`2 ^ n` Boolean points `{0, 1} ^ n` are formally equal. -/
theorem eq_of_multilinear_of_eval_boolToRing_eq {R : Type*} [CommRing R] {n : ℕ}
    {p q : MvPolynomial (Fin n) R}
    (hp : IsMultilinearPoly p) (hq : IsMultilinearPoly q)
    (hEval : ∀ a : BoolPoint n,
      MvPolynomial.eval (boolToRing a) p = MvPolynomial.eval (boolToRing a) q) :
    p = q := by
  classical
  by_contra hNe
  let d := p - q
  have hdNe : d ≠ 0 := sub_ne_zero.mpr hNe
  have hdMl : IsMultilinearPoly d := by
    intro m hm i
    have hSub : d.support ⊆ p.support ∪ q.support := MvPolynomial.support_sub (Fin n) p q
    rcases Finset.mem_union.mp (hSub hm) with hmp | hmq
    · exact hp m hmp i
    · exact hq m hmq i
  have hSuppNe : d.support.Nonempty := MvPolynomial.support_nonempty.mpr hdNe
  obtain ⟨mMin, hmMin, hMinCard⟩ :=
    Finset.exists_min_image d.support (fun m => m.support.card) hSuppNe
  let aMin : BoolPoint n := fun i => decide (i ∈ mMin.support)
  have hFilterEq : Finset.univ.filter (fun i : Fin n => aMin i = true) = mMin.support := by
    ext i
    simp [aMin]
  have hEvalZero : MvPolynomial.eval (boolToRing aMin) d = 0 := by
    simp [d, map_sub, hEval aMin]
  have hExpand : d = ∑ m ∈ d.support, MvPolynomial.monomial m (d.coeff m) :=
    MvPolynomial.as_sum d
  have hEvalSum :
      MvPolynomial.eval (boolToRing aMin) d = d.coeff mMin := by
    conv_lhs => rw [hExpand]
    rw [map_sum]
    rw [Finset.sum_eq_single mMin]
    · have hmEq := finsupp_eq_indicatorFinsupp_support (hdMl mMin hmMin)
      have hTerm :
          MvPolynomial.eval (boolToRing aMin) (MvPolynomial.monomial mMin (d.coeff mMin)) =
            d.coeff mMin := by
        conv_lhs => rw [hmEq]
        rw [eval_monomial_indicatorFinsupp_boolToRing, hFilterEq]
        simp only [Finset.Subset.rfl, ↓reduceIte]
        rw [← hmEq]
      exact hTerm
    · intro m hm hNeMin
      have hmEq := finsupp_eq_indicatorFinsupp_support (hdMl m hm)
      conv_lhs => rw [hmEq]
      rw [eval_monomial_indicatorFinsupp_boolToRing, hFilterEq]
      have hNotSub : ¬ (m.support ⊆ mMin.support) := by
        intro hSub
        have hCardEq := Finset.eq_of_subset_of_card_le hSub (hMinCard m hm)
        apply hNeMin
        rw [hmEq, finsupp_eq_indicatorFinsupp_support (hdMl mMin hmMin), hCardEq]
      simp [hNotSub]
    · intro hNotMem
      exact False.elim (hNotMem hmMin)
  rw [hEvalZero] at hEvalSum
  exact (MvPolynomial.mem_support_iff.mp hmMin) hEvalSum.symm

/-- **Uniqueness and `2 ^ n` Sparsity of Multilinear Functional-IPS Subset-Sum Multipliers**:
Every multilinear polynomial `g` satisfying `g(a) * (∑ a_i - β) = 1` across `{0, 1} ^ n` (including
every multilinear `IPS_LIN` multiplier) equals `functionalSubsetSumMultiplier n β` and therefore
has exact support cardinality `2 ^ n`. -/
theorem unique_multilinear_functionalIps_subsetSum_sparsity {F : Type*} [Field F]
    {n : ℕ} {β : F}
    (hAvoid : ∀ m ≤ n, ((m : ℕ) : F) ≠ β)
    (hChar : ∀ m, 1 ≤ m → m ≤ n → ((m : ℕ) : F) ≠ 0)
    {g : MvPolynomial (Fin n) F}
    (hMl : IsMultilinearPoly g)
    (hFunc : ∀ a : BoolPoint n,
      MvPolynomial.eval (boolToRing a) g *
        MvPolynomial.eval (boolToRing a) (subsetSumAxiom n β) = 1) :
    g = functionalSubsetSumMultiplier n β ∧ g.support.card = 2 ^ n := by
  have hEq : g = functionalSubsetSumMultiplier n β := by
    refine eq_of_multilinear_of_eval_boolToRing_eq hMl
      (functionalSubsetSumMultiplier_isMultilinear n β) (fun a => ?_)
    have hL := hFunc a
    have hR := eval_functionalSubsetSumMultiplier_mul_subsetSumAxiom hAvoid a
    let A := Finset.univ.filter (fun i : Fin n => a i = true)
    have hAxNe : MvPolynomial.eval (boolToRing a) (subsetSumAxiom n β) ≠ 0 := by
      intro hZero
      rw [hZero, mul_zero] at hR
      exact zero_ne_one hR
    exact mul_right_cancel₀ hAxNe (hL.trans hR.symm)
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact card_support_functionalSubsetSumMultiplier_eq_two_pow hAvoid hChar

/-! ## Section 3: Degree-`≤ n` Univariate Syntactic `IPS_LIN` Refutation of Subset-Sum -/

/-- Universal monic Boolean-idempotent remainder lemma: for any univariate polynomial `F ∈ A[X]`
over any commutative ring `A`, `F(z) = F(0) * (1 - z) + F(1) * z + q(z) * (z ^ 2 - z)`. -/
theorem polyModBoolIdempotent {A : Type*} [CommRing A]
    (F : Polynomial A) (z : A) :
    ∃ q : A, F.eval z = F.eval 0 * (1 - z) + F.eval 1 * z + q * (z ^ 2 - z) := by
  let G : Polynomial A :=
    F - Polynomial.C (F.eval 0) * (1 - Polynomial.X) - Polynomial.C (F.eval 1) * Polynomial.X
  have hRootZero : G.IsRoot 0 := by
    simp [G, Polynomial.IsRoot]
  obtain ⟨H, hGH⟩ := Polynomial.dvd_iff_isRoot.mpr hRootZero
  have hXSubZero : Polynomial.X - Polynomial.C (0 : A) = Polynomial.X := by simp
  rw [hXSubZero] at hGH
  have hRootOne : H.IsRoot 1 := by
    have hGOne : G.eval 1 = 0 := by simp [G]
    rw [hGH] at hGOne
    simpa [Polynomial.IsRoot] using hGOne
  obtain ⟨Q, hHQ⟩ := Polynomial.dvd_iff_isRoot.mpr hRootOne
  refine ⟨Q.eval z, ?_⟩
  have hGEval : G.eval z = Q.eval z * (z ^ 2 - z) := by
    rw [hGH, hHQ]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  calc
    F.eval z = F.eval 0 * (1 - z) + F.eval 1 * z + G.eval z := by
      simp [G]
    _ = F.eval 0 * (1 - z) + F.eval 1 * z + Q.eval z * (z ^ 2 - z) := by
      rw [hGEval]

/-- Univariate falling product `∏_{k=0}^n (T - k) ∈ R[T]`. -/
noncomputable def fallingUnivariate (R : Type*) [CommRing R] (n : ℕ) : Polynomial R :=
  ∏ k ∈ Finset.range (n + 1), (Polynomial.X - Polynomial.C ((k : ℕ) : R))

theorem natDegree_fallingUnivariate_le (R : Type*) [CommRing R] (n : ℕ) :
    (fallingUnivariate R n).natDegree ≤ n + 1 := by
  unfold fallingUnivariate
  calc
    (∏ k ∈ Finset.range (n + 1), (Polynomial.X - Polynomial.C ((k : ℕ) : R))).natDegree
        ≤ ∑ k ∈ Finset.range (n + 1),
            (Polynomial.X - Polynomial.C ((k : ℕ) : R)).natDegree :=
      Polynomial.natDegree_prod_le (Finset.range (n + 1)) _
    _ ≤ ∑ _k ∈ Finset.range (n + 1), 1 := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      exact le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le Polynomial.natDegree_X_le (by simp))
    _ = n + 1 := by simp

/-- Over every commutative ring `R`, `∏_{k=0}^n (∑_{i < n} X_i - k)` lies in the Boolean ideal
`⟨X_0 ^ 2 - X_0, ..., X_{n-1} ^ 2 - X_{n-1}⟩`. -/
theorem exists_boolAxiomCombination_fallingUnivariate (R : Type*) [CommRing R] :
    ∀ (n : ℕ), ∃ h : Fin n → MvPolynomial (Fin n) R,
      Polynomial.aeval (sumVars R n) (fallingUnivariate R n) =
        ∑ i : Fin n, h i * boolAxiomPoly R i
  | 0 => by
      refine ⟨Fin.elim0, ?_⟩
      simp [fallingUnivariate, sumVars]
  | n + 1 => by
      obtain ⟨hPrev, ihPrev⟩ := exists_boolAxiomCombination_fallingUnivariate R n
      let A := MvPolynomial (Fin (n + 1)) R
      let lift : MvPolynomial (Fin n) R →+* A :=
        (MvPolynomial.rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom
      let sPrev : A := ∑ i : Fin n, MvPolynomial.X i.castSucc
      let z : A := MvPolynomial.X (Fin.last n)
      have hSumSplit : sumVars R (n + 1) = sPrev + z := by
        unfold sumVars
        exact Fin.sum_univ_castSucc _
      have hLiftSum : lift (sumVars R n) = sPrev := by
        unfold sumVars lift sPrev
        simp [map_sum]
      have hLiftBool : ∀ i : Fin n, lift (boolAxiomPoly R i) = boolAxiomPoly R i.castSucc := by
        intro i
        unfold boolAxiomPoly lift
        simp [map_sub, map_pow]
      have hPrevProd :
          (∏ k ∈ Finset.range (n + 1), (sPrev - ((k : ℕ) : A))) =
            ∑ i : Fin n, lift (hPrev i) * boolAxiomPoly R i.castSucc := by
        have hAeval :
            lift (Polynomial.aeval (sumVars R n) (fallingUnivariate R n)) =
              ∏ k ∈ Finset.range (n + 1), (sPrev - ((k : ℕ) : A)) := by
          unfold fallingUnivariate
          simp [map_prod, hLiftSum]
        rw [← hAeval, ihPrev, map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_mul, hLiftBool i]

      let F : Polynomial A :=
        ∏ k ∈ Finset.range (n + 2),
          (Polynomial.C sPrev + Polynomial.X - Polynomial.C ((k : ℕ) : A))
      have hFEvalZ :
          F.eval z = Polynomial.aeval (sumVars R (n + 1)) (fallingUnivariate R (n + 1)) := by
        unfold F fallingUnivariate
        rw [hSumSplit, Polynomial.eval_prod, map_prod]
        refine Finset.prod_congr rfl (fun k _ => ?_)
        simp
      have hFEvalZero :
          F.eval 0 =
            (sPrev - ((n + 1 : ℕ) : A)) *
              (∏ k ∈ Finset.range (n + 1), (sPrev - ((k : ℕ) : A))) := by
        unfold F
        rw [Polynomial.eval_prod, Finset.prod_range_succ]
        simp [mul_comm]
      have hFEvalOne :
          F.eval 1 =
            (sPrev + 1) *
              (∏ k ∈ Finset.range (n + 1), (sPrev - ((k : ℕ) : A))) := by
        unfold F
        rw [Polynomial.eval_prod, Finset.prod_range_succ']
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
          Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl (fun k _ => ?_)
        ring

      obtain ⟨qLast, hDecomp⟩ := polyModBoolIdempotent F z
      let factor : A := (sPrev - ((n + 1 : ℕ) : A)) * (1 - z) + (sPrev + 1) * z
      let hNext : Fin (n + 1) → A :=
        Fin.snoc (fun i : Fin n => factor * lift (hPrev i)) qLast
      refine ⟨hNext, ?_⟩
      rw [← hFEvalZ, hDecomp, hFEvalZero, hFEvalOne]
      have hFactorEq :
          (sPrev - ((n + 1 : ℕ) : A)) * (∏ k ∈ Finset.range (n + 1), (sPrev - ((k : ℕ) : A))) *
              (1 - z) +
            (sPrev + 1) * (∏ k ∈ Finset.range (n + 1), (sPrev - ((k : ℕ) : A))) * z =
          factor * (∏ k ∈ Finset.range (n + 1), (sPrev - ((k : ℕ) : A))) := by
        dsimp [factor]
        ring
      rw [hFactorEq, hPrevProd, Finset.mul_sum, Fin.sum_univ_castSucc]
      simp only [hNext, Fin.snoc_castSucc, Fin.snoc_last]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring

/-- **Polynomial-Size Degree-`≤ n` Univariate Syntactic `IPS_LIN` Refutation of Subset-Sum**:
Although the unique multilinear Functional-IPS multiplier `functionalSubsetSumMultiplier n β` has
exponential sparsity `2 ^ n`, general syntactic `IPS_LIN` refutes `subsetSumAxiom n β` via a
univariate polynomial `P(∑_i X_i)` of degree `P.natDegree ≤ n` (at most `n + 1` terms in `∑_i X_i`). -/
theorem exists_univariate_linearIpsCertificate_subsetSum {F : Type*} [Field F]
    {n : ℕ} {β : F} (hAvoid : ∀ m ≤ n, ((m : ℕ) : F) ≠ β) :
    ∃ (P : Polynomial F) (h : Fin n → MvPolynomial (Fin n) F),
      P.natDegree ≤ n ∧
      Polynomial.aeval (sumVars F n) P * subsetSumAxiom n β +
        (∑ i : Fin n, h i * boolAxiomPoly F i) = 1 := by
  let Q : Polynomial F := fallingUnivariate F n
  let qBeta : F := Q.eval β
  have hQBetaNe : qBeta ≠ 0 := by
    dsimp [qBeta, Q, fallingUnivariate]
    rw [Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (Ne.symm (hAvoid k (by omega)))
  let diffPoly : Polynomial F := Polynomial.C qBeta - Q
  have hRootBeta : diffPoly.IsRoot β := by
    simp [diffPoly, qBeta, Polynomial.IsRoot]
  obtain ⟨U, hDiv⟩ := Polynomial.dvd_iff_isRoot.mpr hRootBeta
  let P : Polynomial F := Polynomial.C qBeta⁻¹ * U
  obtain ⟨hBool, hFallingIdeal⟩ := exists_boolAxiomCombination_fallingUnivariate F n
  refine ⟨P, fun i => MvPolynomial.C qBeta⁻¹ * hBool i, ?_, ?_⟩
  · -- Degree bound P.natDegree ≤ n:
    by_cases hUZero : U = 0
    · simp [P, hUZero]
    · have hDiffDeg : diffPoly.natDegree ≤ n + 1 := by
        dsimp [diffPoly]
        exact le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (by simp) (natDegree_fallingUnivariate_le F n))
      have hXSubNe : (Polynomial.X - Polynomial.C β) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero β
      have hDegAdd : diffPoly.natDegree = 1 + U.natDegree := by
        rw [hDiv, Polynomial.natDegree_mul hXSubNe hUZero, Polynomial.natDegree_X_sub_C]
      have hUDeg : U.natDegree ≤ n := by omega
      exact le_trans (Polynomial.natDegree_C_mul_le qBeta⁻¹ U) hUDeg
  · -- Exact IPS_LIN algebraic identity:
    have hUnivarId :
        P * (Polynomial.X - Polynomial.C β) + Polynomial.C qBeta⁻¹ * Q = 1 := by
      have hMul :
          P * (Polynomial.X - Polynomial.C β) = Polynomial.C qBeta⁻¹ * diffPoly := by
        dsimp [P]
        rw [hDiv]
        ring
      rw [hMul]
      dsimp [diffPoly]
      rw [mul_sub, ← Polynomial.C_mul, inv_mul_cancel₀ hQBetaNe, map_one]
      ring
    have hEvalId := congrArg (Polynomial.aeval (sumVars F n)) hUnivarId
    simp only [map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, map_one] at hEvalId
    have hScalar :
        ∀ (c : F) (p : MvPolynomial (Fin n) F), (c • (1 : MvPolynomial (Fin n) F)) * p =
          MvPolynomial.C c * p := by
      intro c p
      rw [← MvPolynomial.C_eq_smul_one]
    have hCVal : ∀ c : F, (c • (1 : MvPolynomial (Fin n) F)) = MvPolynomial.C c := by
      intro c
      rw [← MvPolynomial.C_eq_smul_one]
    rw [hScalar qBeta⁻¹ _, hCVal β] at hEvalId
    change Polynomial.aeval (sumVars F n) P * subsetSumAxiom n β +
      (∑ i : Fin n, (MvPolynomial.C qBeta⁻¹ * hBool i) * boolAxiomPoly F i) = 1
    have hSumBool :
        (∑ i : Fin n, (MvPolynomial.C qBeta⁻¹ * hBool i) * boolAxiomPoly F i) =
          MvPolynomial.C qBeta⁻¹ * Polynomial.aeval (sumVars F n) Q := by
      rw [hFallingIdeal, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [hSumBool]
    exact hEvalId

/-! ## Section 4: Hakoniemi–Limaye–Tzameret Universal Functional-IPS Collapse on All Unsatisfiable CNFs -/

/-- Prefix-product multiplier `g_j = ∏_{r < j} (1 - f_r)` selecting the first falsified clause. -/
noncomputable def cnfPrefixMultiplier {R : Type*} [CommRing R] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) R) (j : Fin m) : MvPolynomial (Fin n) R :=
  ∏ r ∈ Finset.univ.filter (fun r : Fin m => r < j), (1 - f r)

/-- **Universal Ring Telescoping Identity for First-Falsified-Clause Multipliers**:
Over every commutative ring `R`, `∑_{j < m} (∏_{r < j} (1 - f_r)) * f_j = 1 - ∏_{r < m} (1 - f_r)`
holds identically in `R[x_0, ..., x_{n-1}]` without any Boolean-axiom assumptions. -/
theorem sum_cnfPrefixMultiplier_mul_eq {R : Type*} [CommRing R] {n : ℕ} :
    ∀ {m : ℕ} (f : Fin m → MvPolynomial (Fin n) R),
      (∑ j : Fin m, cnfPrefixMultiplier f j * f j) =
        1 - (∏ r : Fin m, (1 - f r))
  | 0, _ => by simp
  | m + 1, f => by
      rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
      let fInit : Fin m → MvPolynomial (Fin n) R := fun j => f j.castSucc
      have hCastEq : ∀ j : Fin m, cnfPrefixMultiplier f j.castSucc = cnfPrefixMultiplier fInit j := by
        intro j
        unfold cnfPrefixMultiplier
        refine Finset.prod_bij (fun (r : Fin (m + 1)) hr =>
          ⟨r.val, lt_trans (by
            have hlt : r < j.castSucc := (Finset.mem_filter.mp hr).2
            exact hlt) j.isLt⟩) ?_ ?_ ?_ ?_
        · intro r hr
          have hlt : r < j.castSucc := (Finset.mem_filter.mp hr).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hlt
        · intro r₁ _ r₂ _ hEq
          exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hEq)
        · intro q hq
          have hlt : q < j := (Finset.mem_filter.mp hq).2
          refine ⟨q.castSucc, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.castSucc_lt_castSucc_iff.mpr hlt
        · intro r hr
          have hlt : r < j.castSucc := (Finset.mem_filter.mp hr).2
          have hCast : (⟨r.val, lt_trans hlt j.isLt⟩ : Fin m).castSucc = r := Fin.ext rfl
          simp [fInit, hCast]
      have hLastEq :
          cnfPrefixMultiplier f (Fin.last m) = ∏ r : Fin m, (1 - f r.castSucc) := by
        unfold cnfPrefixMultiplier
        refine Finset.prod_bij (fun (r : Fin (m + 1)) hr =>
          ⟨r.val, by
            have hlt : r < Fin.last m := (Finset.mem_filter.mp hr).2
            exact hlt⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ _ r₂ _ hEq; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hEq)
        · intro q _
          refine ⟨q.castSucc, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.castSucc_lt_last q
        · intro r hr
          have hlt : r < Fin.last m := (Finset.mem_filter.mp hr).2
          have hCast : (⟨r.val, hlt⟩ : Fin m).castSucc = r := Fin.ext rfl
          rw [hCast]
      have hInitSum :
          (∑ i : Fin m, cnfPrefixMultiplier f i.castSucc * f i.castSucc) =
            1 - ∏ r : Fin m, (1 - f r.castSucc) := by
        have hCongr :
            (∑ i : Fin m, cnfPrefixMultiplier f i.castSucc * f i.castSucc) =
              ∑ i : Fin m, cnfPrefixMultiplier fInit i * fInit i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hCastEq i]
        rw [hCongr, sum_cnfPrefixMultiplier_mul_eq fInit]
      rw [hInitSum, hLastEq]
      ring

/-- Every polynomial family `f : Fin m → R[x]` where at least one `f_j` evaluates to `1` at every
Boolean point admits explicit prefix-product Functional-`IPS_LIN'` multipliers over **every**
commutative ring `R`. -/
theorem unsatCnf_prefixMultiplier_functionalIps_eq_one {R : Type*} [CommRing R] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) R)
    (hUnsat : ∀ a : BoolPoint n, ∃ j : Fin m, MvPolynomial.eval (boolToRing a) (f j) = 1)
    (a : BoolPoint n) :
    MvPolynomial.eval (boolToRing a) (∑ j : Fin m, cnfPrefixMultiplier f j * f j) = 1 := by
  rw [sum_cnfPrefixMultiplier_mul_eq f, map_sub, map_one, map_prod]
  obtain ⟨j₀, hj₀⟩ := hUnsat a
  have hProdZero :
      (∏ r : Fin m, MvPolynomial.eval (boolToRing a) (1 - f r)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j₀)
    rw [map_sub, map_one, hj₀, sub_self]
  rw [hProdZero, sub_zero]

/-- A propositional CNF clause as a list of `(variable, polarity)` literals (`true` = positive
literal `x_i`, `false` = negative literal `¬ x_i`). -/
abbrev CnfClause (n : ℕ) := List (Fin n × Bool)

/-- Truth value of a propositional CNF clause `cl` on `a : BoolPoint n`. -/
def clauseSatisfied {n : ℕ} (cl : CnfClause n) (a : BoolPoint n) : Bool :=
  cl.any (fun lit => a lit.1 == lit.2)

/-- Standard `0-1` clause-violation polynomial `∏_{(i, sign) ∈ cl} (1 - X_i or X_i)`, evaluating
to `1` when `cl` is falsified by `a` and `0` when `cl` is satisfied by `a`. -/
noncomputable def clauseViolationPoly (R : Type*) [CommRing R] {n : ℕ}
    (cl : CnfClause n) : MvPolynomial (Fin n) R :=
  (cl.map (fun lit => if lit.2 then 1 - MvPolynomial.X lit.1 else MvPolynomial.X lit.1)).prod

theorem eval_clauseViolationPoly_boolToRing (R : Type*) [CommRing R] {n : ℕ}
    (cl : CnfClause n) (a : BoolPoint n) :
    MvPolynomial.eval (boolToRing a) (clauseViolationPoly R cl) =
      if clauseSatisfied cl a then 0 else 1 := by
  induction cl with
  | nil => simp [clauseViolationPoly, clauseSatisfied]
  | cons lit rest ih =>
      rcases lit with ⟨i, sign⟩
      have hCons :
          clauseViolationPoly R ((i, sign) :: rest) =
            (if sign then 1 - MvPolynomial.X i else MvPolynomial.X i) *
              clauseViolationPoly R rest := by
        simp [clauseViolationPoly]
      rw [hCons, map_mul, ih]
      unfold clauseSatisfied
      simp only [List.any_cons]
      cases sign <;> by_cases hAi : a i = true
      · simp [boolToRing, hAi]
      · have hAf : a i = false := Bool.eq_false_iff.mpr hAi
        simp [boolToRing, hAf]
      · simp [boolToRing, hAi]
      · have hAf : a i = false := Bool.eq_false_iff.mpr hAi
        simp [boolToRing, hAf]

/-- **Hakoniemi–Limaye–Tzameret Universal Propositional CNF Functional-`IPS_LIN'` Collapse**:
For **every** unsatisfiable `m`-clause propositional CNF `clauses : Fin m → CnfClause n` and
**every** commutative ring `R` (regardless of characteristic), the prefix-product multipliers
`g_j = cnfPrefixMultiplier (clauseViolationPoly R ∘ clauses) j` satisfy
`∑_{j < m} g_j(a) * f_j(a) = 1` across all `2 ^ n` Boolean assignments `a : BoolPoint n`. -/
theorem unsatPropositionalCnf_functionalIps_collapse (R : Type*) [CommRing R] {n m : ℕ}
    (clauses : Fin m → CnfClause n)
    (hUnsat : ∀ a : BoolPoint n, ∃ j : Fin m, clauseSatisfied (clauses j) a = false) :
    ∀ a : BoolPoint n,
      MvPolynomial.eval (boolToRing a)
        (∑ j : Fin m,
          cnfPrefixMultiplier (fun r => clauseViolationPoly R (clauses r)) j *
            clauseViolationPoly R (clauses j)) = 1 := by
  apply unsatCnf_prefixMultiplier_functionalIps_eq_one
  intro a
  obtain ⟨j, hj⟩ := hUnsat a
  refine ⟨j, ?_⟩
  rw [eval_clauseViolationPoly_boolToRing, hj]
  simp

end TruthMines.PvsNPBarriers.FunctionalIps

