/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CompactHaarBounds
public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.PlanePeriods
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-!
# The actual all-forward Wilson Fourier coefficient

The determinant is lifted to the genuine group algebra of the link
frequency lattice. The top coefficient is isolated by the integer
degree in the first two forward directions. No assumption about
positivity of the other Fourier coefficients is used.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Matrix Finset MeasureTheory Set Filter OrderDual
open scoped BigOperators Matrix ENNReal ComplexConjugate Topology Pointwise
open TruthMines.Core.MeasureTheory.GaugeTheory

abbrev LinkFourier (ι : Type*) := AddMonoidAlgebra ℂ (ι → ℤ)

section Fourier

variable {ι : Type*} [Fintype ι]

def linkFourierChar (m : ι → ℤ) (θ : ι → ℝ) : ℂ :=
  boundaryCharacter (fun i => (m i : ℝ)) θ

def linkFourierEval (θ : ι → ℝ) : LinkFourier ι →+* ℂ :=
  (Pi.evalRingHom (fun _ : ι → ℝ => ℂ) θ).comp harmonicPolynomialEval.toRingHom

theorem linkFourierEval_single (θ : ι → ℝ) (m : ι → ℤ) (c : ℂ) :
    linkFourierEval θ (AddMonoidAlgebra.single m c) = c * linkFourierChar m θ := by
  change harmonicPolynomialEval (AddMonoidAlgebra.single m c) θ = _
  rw [harmonicPolynomialEval, AddMonoidAlgebra.lift_single]
  rfl

theorem linkFourierChar_add (m n : ι → ℤ) (θ : ι → ℝ) :
    linkFourierChar (m+n) θ = linkFourierChar m θ * linkFourierChar n θ :=
  congrFun (harmonicFrequencyHom.map_mul (Multiplicative.ofAdd m) (Multiplicative.ofAdd n)) θ

theorem linkFourierChar_norm (m : ι → ℤ) (θ : ι → ℝ) :
    ‖linkFourierChar m θ‖ = 1 := boundaryCharacter_norm _ _

theorem continuous_linkFourierChar (m : ι → ℤ) : Continuous (linkFourierChar m) := by
  unfold linkFourierChar boundaryCharacter
  fun_prop

theorem linkFourier_integral_coeff (p : LinkFourier ι) (m : ι → ℤ) :
    (∫ θ, linkFourierEval θ p * linkFourierChar (-m) θ ∂fullAngleProduct ι) = p.coeff m := by
  classical
  change (∫ θ, harmonicPolynomialEval p θ * linkFourierChar (-m) θ ∂fullAngleProduct ι) = _
  simp_rw [harmonicPolynomialEval_apply, Finset.sum_mul]
  have hterm (n : ι → ℤ) (θ : ι → ℝ) :
      (p.coeff n * boundaryCharacter (fun i => (n i : ℝ)) θ) * linkFourierChar (-m) θ =
        p.coeff n * linkFourierChar (n-m) θ := by
    rw [sub_eq_add_neg, linkFourierChar_add, ← mul_assoc]
    rfl
  simp_rw [hterm]
  rw [integral_finsetSum _]
  · simp_rw [integral_const_mul, linkFourierChar, fullAngleProduct_integral_character, sub_eq_zero]
    by_cases hm : m ∈ p.coeff.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hn; simp [hn]
      · exact fun h => (h hm).elim
    · rw [Finsupp.notMem_support_iff.mp hm]
      exact Finset.sum_eq_zero fun n hn => by
        have hnm : n ≠ m := fun h => hm (h ▸ hn)
        simp [hnm]
  · intro n _
    refine Integrable.of_bound (continuous_const.mul (continuous_linkFourierChar _)).aestronglyMeasurable
      ‖p.coeff n‖ (Filter.Eventually.of_forall fun θ => ?_)
    rw [norm_mul, linkFourierChar_norm, mul_one]

theorem continuous_linkFourierEval (p : LinkFourier ι) :
    Continuous (fun θ => linkFourierEval θ p) := by
  classical
  change Continuous (harmonicPolynomialEval p)
  simp_rw [show harmonicPolynomialEval p = fun x =>
      ∑ m ∈ p.coeff.support, p.coeff m * linkFourierChar m x by
    funext x; exact harmonicPolynomialEval_apply p x]
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_linkFourierChar m)

theorem linkFourierEval_bound (p : LinkFourier ι) (θ : ι → ℝ) :
    ‖linkFourierEval θ p‖ ≤ ∑ m ∈ p.coeff.support, ‖p.coeff m‖ := by
  classical
  change ‖harmonicPolynomialEval p θ‖ ≤ _
  rw [harmonicPolynomialEval_apply]
  exact (norm_sum_le _ _).trans (by
    simp_rw [norm_mul, boundaryCharacter_norm, mul_one]; rfl)

theorem linkFourier_coeff_norm_le_integral (p : LinkFourier ι) (m : ι → ℤ) :
    ‖p.coeff m‖ ≤ ∫ θ, ‖linkFourierEval θ p‖ ∂fullAngleProduct ι := by
  rw [← linkFourier_integral_coeff p m]
  exact (norm_integral_le_integral_norm _).trans_eq (by
    simp_rw [norm_mul, linkFourierChar_norm, mul_one])

theorem linkFourier_coeff_norm_pow_le_integral (p : LinkFourier ι) (m : ι → ℤ) (k : ℕ) :
    ‖p.coeff m‖ ^ k ≤ ∫ θ, ‖linkFourierEval θ p‖ ^ k ∂fullAngleProduct ι := by
  let f := fun θ => ‖linkFourierEval θ p‖
  have hf : Continuous f := (continuous_linkFourierEval p).norm
  let B := ∑ n ∈ p.coeff.support, ‖p.coeff n‖
  have hB : ∀ θ, f θ ≤ B := linkFourierEval_bound p
  have hfi : Integrable f (fullAngleProduct ι) :=
    fullAngleProduct_integrable_of_continuous_bound hf ⟨B, fun θ => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hB θ⟩
  have hgi : Integrable ((fun x : ℝ => x^k) ∘ f) (fullAngleProduct ι) :=
    fullAngleProduct_integrable_of_continuous_bound (hf.pow k) ⟨B^k, fun θ => by
      change |f θ ^ k| ≤ B^k
      rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB θ) k⟩
  have hJ := (convexOn_pow (𝕜 := ℝ) k).map_integral_le (continuous_pow k).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun θ => show f θ ∈ Ici (0 : ℝ) from norm_nonneg _)
    hfi hgi
  exact (pow_le_pow_left₀ (norm_nonneg _) (linkFourier_coeff_norm_le_integral p m) k).trans hJ

end Fourier

section Degree

variable {ι : Type*}

/-- The support bound uses an arbitrary additive integer degree. -/
private def degreeLE (d : (ι → ℤ) →+ ℤ) (a : ℤ) (p : LinkFourier ι) : Prop :=
  ∀ m, a < d m → p.coeff m = 0

private theorem degreeLE_zero (d : (ι → ℤ) →+ ℤ) (a : ℤ) :
    degreeLE d a (0 : LinkFourier ι) := by intro m _; simp

private theorem degreeLE_single (d : (ι → ℤ) →+ ℤ) (a : ℤ) (m : ι → ℤ) (c : ℂ)
    (hm : d m ≤ a) : degreeLE d a (AddMonoidAlgebra.single m c) := by
  classical
  intro n hn
  have hne : n ≠ m := fun h => by subst n; omega
  simp [hne]

private theorem degreeLE_const (d : (ι → ℤ) →+ ℤ) (c : ℂ) :
    degreeLE d 0 (algebraMap ℂ (LinkFourier ι) c) := by
  change degreeLE d 0 (AddMonoidAlgebra.single 0 c)
  exact degreeLE_single d 0 0 c (by simp)

private theorem degreeLE_mono {d : (ι → ℤ) →+ ℤ} {a b : ℤ} {p : LinkFourier ι}
    (h : degreeLE d a p) (hab : a ≤ b) : degreeLE d b p :=
  fun m hm => h m (hab.trans_lt hm)

private theorem degreeLE_add {d : (ι → ℤ) →+ ℤ} {a : ℤ} {p q : LinkFourier ι}
    (hp : degreeLE d a p) (hq : degreeLE d a q) : degreeLE d a (p+q) := by
  intro m hm
  simp [hp m hm, hq m hm]

private theorem degreeLE_neg {d : (ι → ℤ) →+ ℤ} {a : ℤ} {p : LinkFourier ι}
    (hp : degreeLE d a p) : degreeLE d a (-p) := by
  intro m hm
  simp [hp m hm]

private theorem degreeLE_sub {d : (ι → ℤ) →+ ℤ} {a : ℤ} {p q : LinkFourier ι}
    (hp : degreeLE d a p) (hq : degreeLE d a q) : degreeLE d a (p-q) :=
  sub_eq_add_neg p q ▸ degreeLE_add hp (degreeLE_neg hq)

private theorem degreeLE_mul {d : (ι → ℤ) →+ ℤ} {a b : ℤ} {p q : LinkFourier ι}
    (hp : degreeLE d a p) (hq : degreeLE d b q) : degreeLE d (a+b) (p*q) := by
  classical
  intro m hm
  by_contra hn
  have hmem : m ∈ (p*q).coeff.support := Finsupp.mem_support_iff.mpr hn
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset p q hmem)
  have hx' : d x ≤ a := le_of_not_gt fun hh => Finsupp.mem_support_iff.mp hx (hp x hh)
  have hy' : d y ≤ b := le_of_not_gt fun hh => Finsupp.mem_support_iff.mp hy (hq y hh)
  rw [← hxy, map_add] at hm
  omega

private theorem degreeLE_sum {β : Type*} {d : (ι → ℤ) →+ ℤ} {a : ℤ}
    (s : Finset β) (p : β → LinkFourier ι) (h : ∀ x ∈ s, degreeLE d a (p x)) :
    degreeLE d a (∑ x ∈ s, p x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degreeLE_zero d a
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact degreeLE_add (h x (Finset.mem_insert_self _ _))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

private theorem degreeLE_prod {β : Type*} {d : (ι → ℤ) →+ ℤ}
    (s : Finset β) (p : β → LinkFourier ι) (h : ∀ x ∈ s, degreeLE d 1 (p x)) :
    degreeLE d (s.card : ℤ) (∏ x ∈ s, p x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [map_one, Finset.prod_empty, Finset.card_empty, Nat.cast_zero] using degreeLE_const d 1
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, add_comm]
    exact degreeLE_mul (h x (Finset.mem_insert_self _ _))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

private theorem degreeLE_prod_sub {β : Type*} {d : (ι → ℤ) →+ ℤ}
    (s : Finset β) (p q : β → LinkFourier ι)
    (hp : ∀ x ∈ s, degreeLE d 1 (p x)) (hq : ∀ x ∈ s, degreeLE d 1 (q x))
    (hsub : ∀ x ∈ s, degreeLE d 0 (p x-q x)) :
    degreeLE d ((s.card : ℤ)-1) ((∏ x ∈ s, p x)-(∏ x ∈ s, q x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degreeLE_zero d (-1)
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    rw [show p x * (∏ y ∈ s, p y) - q x * (∏ y ∈ s, q y) =
      (p x-q x)*(∏ y ∈ s, p y)+q x*((∏ y ∈ s, p y)-(∏ y ∈ s, q y)) by ring]
    rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    apply degreeLE_add
    · simpa only [zero_add] using degreeLE_mul (hsub x (Finset.mem_insert_self _ _))
        (degreeLE_prod s p fun y hy => hp y (Finset.mem_insert_of_mem hy))
    · have hh := degreeLE_mul (hq x (Finset.mem_insert_self _ _))
        (ih (fun y hy => hp y (Finset.mem_insert_of_mem hy))
          (fun y hy => hq y (Finset.mem_insert_of_mem hy))
          (fun y hy => hsub y (Finset.mem_insert_of_mem hy)))
      rw [show 1 + ((s.card : ℤ)-1) = s.card by omega] at hh
      exact hh

private theorem degreeLE_det_sub {β : Type*} [Fintype β] [DecidableEq β]
    {d : (ι → ℤ) →+ ℤ} (P Q : Matrix β β (LinkFourier ι))
    (hp : ∀ i j, degreeLE d 1 (P i j)) (hq : ∀ i j, degreeLE d 1 (Q i j))
    (h : ∀ i j, degreeLE d 0 (P i j-Q i j)) :
    degreeLE d ((Fintype.card β : ℤ)-1) (P.det-Q.det) := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  apply degreeLE_sum
  intro σ _
  rw [← mul_sub]
  have hs : degreeLE d 0 (↑(Equiv.Perm.sign σ) : LinkFourier ι) := by
    simpa only [map_intCast] using degreeLE_const d (↑(Equiv.Perm.sign σ) : ℂ)
  simpa only [zero_add, Finset.card_univ] using degreeLE_mul hs
    (degreeLE_prod_sub Finset.univ (fun i => P (σ i) i) (fun i => Q (σ i) i)
      (fun i _ => hp _ _) (fun i _ => hq _ _) (fun i _ => h _ _))

end Degree

section LinkMonomials

variable {L : Fin 4 → ℕ}

/-- The coordinate frequency of the forward link. -/
def linkFrequency (p : Link4D L) : Link4D L → ℤ := Pi.single p 1

def linkMonomial (p : Link4D L) : LinkFourier (Link4D L) :=
  AddMonoidAlgebra.single (linkFrequency p) (antiperiodicSign p.1 p.2)

def reverseLinkMonomial (p : Link4D L) : LinkFourier (Link4D L) :=
  AddMonoidAlgebra.single (-linkFrequency p) (antiperiodicSign p.1 p.2)

variable [∀ μ, NeZero (L μ)]

theorem linkFourierEval_linkMonomial (θ : NoncompactGaugeConfig L) (p : Link4D L) :
    linkFourierEval θ (linkMonomial p) = antiperiodicLinks 1 θ p := by
  classical
  rw [linkMonomial, linkFourierEval_single]
  congr 1
  unfold linkFourierChar boundaryCharacter linkFrequency linkU1
  simp [Pi.single_apply, Finset.sum_ite_eq', one_mul]

theorem linkFourierEval_reverseLinkMonomial (θ : NoncompactGaugeConfig L) (p : Link4D L) :
    linkFourierEval θ (reverseLinkMonomial p) = star (antiperiodicLinks 1 θ p) := by
  classical
  rw [reverseLinkMonomial, linkFourierEval_single, antiperiodicLinks, star_mul, antiperiodicSign_star]
  rw [mul_comm (star (linkU1 1 θ p.1 p.2))]
  apply congrArg (fun z => antiperiodicSign p.1 p.2 * z)
  unfold linkFourierChar boundaryCharacter linkFrequency linkU1
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp [Pi.single_apply, Finset.sum_ite_eq', Finset.sum_neg_distrib, mul_neg, neg_mul]

/-- The determinant of the actual Wilson matrix as a finite Fourier polynomial. -/
def wilsonFourierMatrix (κ : ℝ) :
    Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) (LinkFourier (Link4D L)) :=
  fun p q => (if p = q then 1 else 0) -
    algebraMap ℂ _ (κ : ℂ) * ∑ μ : Fin 4,
      ((if q.1 = shiftSite p.1 μ then
          linkMonomial (p.1, μ) * algebraMap ℂ _ (((1 : Matrix (Fin 4) (Fin 4) ℂ) +
            euclideanGamma μ) p.2 q.2) else 0) +
       (if p.1 = shiftSite q.1 μ then
          reverseLinkMonomial (q.1, μ) * algebraMap ℂ _ (((1 : Matrix (Fin 4) (Fin 4) ℂ) -
            euclideanGamma μ) p.2 q.2) else 0))

theorem linkFourierEval_algebraMap (θ : NoncompactGaugeConfig L) (c : ℂ) :
    linkFourierEval θ (algebraMap ℂ (LinkFourier (Link4D L)) c) = c := by
  change harmonicPolynomialEval (algebraMap ℂ _ c) θ = c
  rw [AlgHom.commutes]
  rfl

theorem wilsonFourierMatrix_eval (κ : ℝ) (θ : NoncompactGaugeConfig L) :
    (wilsonFourierMatrix (L := L) κ).map (linkFourierEval θ) =
      wilsonLinkMatrix κ (antiperiodicLinks 1 θ) := by
  classical
  ext p q
  simp only [Matrix.map_apply, wilsonFourierMatrix, wilsonLinkMatrix, map_sub, map_mul, map_sum,
    map_add, apply_ite, map_one, map_zero, linkFourierEval_linkMonomial,
    linkFourierEval_reverseLinkMonomial, linkFourierEval_algebraMap]

end LinkMonomials


section SpinDeterminant

variable {S R : Type*} [Fintype S] [DecidableEq S] [CommRing R]

private def spinTop (A B : Matrix S S R) : Matrix (S × Fin 4) (S × Fin 4) R :=
  fun p q => A p.1 q.1 * (!![2,0,0,0;0,2,0,0;0,0,0,0;0,0,0,0] : Matrix (Fin 4) (Fin 4) R) p.2 q.2 +
    B p.1 q.1 * (!![1,0,0,1;0,1,1,0;0,1,1,0;1,0,0,1] : Matrix (Fin 4) (Fin 4) R) p.2 q.2

private def spinU : Matrix (Fin 4) (Fin 4) R :=
  !![1,0,0,-1;0,1,-1,0;0,0,1,0;0,0,0,1]

private theorem spinU_det : (spinU (R := R)).det = 1 := by
  have h : (spinU (R := R)).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [spinU]
  rw [Matrix.det_of_isUpperTriangular h]
  simp [spinU, Fin.prod_univ_four]

private def spinLeft : Matrix (S × Fin 4) (S × Fin 4) R :=
  Matrix.reindex (Equiv.prodComm (Fin 4) S) (Equiv.prodComm (Fin 4) S)
    (Matrix.blockDiagonal fun _ : S => spinU (R := R))

private theorem spinLeft_det : (spinLeft (S := S) (R := R)).det = 1 := by
  rw [spinLeft, Matrix.det_reindex_self, Matrix.det_blockDiagonal]
  simp [spinU_det]

omit [Fintype S] in
private theorem spinLeft_apply (x y : S) (i j : Fin 4) :
    spinLeft (R := R) (x,i) (y,j) = if x=y then spinU i j else 0 := by
  simp [spinLeft, Matrix.blockDiagonal_apply]

private theorem spinLeft_mul_entry (A B : Matrix S S R) (x y : S) (i j : Fin 4) :
    (spinLeft (S := S) (R := R) * spinTop A B) (x,i) (y,j) =
      (∑ k : Fin 4, spinU i k * spinTop A B (x,k) (y,j)) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [spinLeft_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

private theorem spinLeft_mul_above (A B : Matrix S S R) (x y : S) (i j : Fin 4)
    (h : i < j) : (spinLeft (S := S) (R := R) * spinTop A B) (x,i) (y,j) = 0 := by
  rw [spinLeft_mul_entry, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp_all [spinU, spinTop]

private theorem spinLeft_mul_diag (A B : Matrix S S R) (x y : S) (i : Fin 4) :
    (spinLeft (S := S) (R := R) * spinTop A B) (x,i) (y,i) = if i < 2 then 2 * A x y else B x y := by
  rw [spinLeft_mul_entry, Fin.sum_univ_four]
  fin_cases i <;> simp [spinU, spinTop] <;> ring

private theorem spinTop_det (A B : Matrix S S R) :
    (spinTop A B).det = ((2 : R)^Fintype.card S * A.det)^2 * B.det^2 := by
  let M := spinLeft (S := S) (R := R) * spinTop A B
  have htri : M.BlockTriangular (fun p : S × Fin 4 => toDual p.2) := by
    intro i j hij
    exact spinLeft_mul_above A B i.1 j.1 i.2 j.2 hij
  have hdet : M.det = (spinTop A B).det := by
    rw [show M = spinLeft (S := S) (R := R) * spinTop A B by rfl, Matrix.det_mul, spinLeft_det, one_mul]
  rw [← hdet, htri.det_fintype]
  have hblock (i : OrderDual (Fin 4)) :
      (M.toSquareBlock (fun p : S × Fin 4 => toDual p.2) i).det =
        if (ofDual i) < 2 then ((2 : R) • A).det else B.det := by
    let e : S ≃ {p : S × Fin 4 // toDual p.2 = i} :=
      { toFun := fun x => ⟨(x,ofDual i), rfl⟩
        invFun := fun p => p.1.1
        left_inv := fun _ => rfl
        right_inv := fun p => by rcases p with ⟨⟨x,j⟩,hj⟩; subst i; rfl }
    have he : Matrix.reindex e.symm e.symm (M.toSquareBlock (fun p : S × Fin 4 => toDual p.2) i) =
        if ofDual i < 2 then (2 : R) • A else B := by
      ext x y
      change (spinLeft (S := S) (R := R) * spinTop A B) (x,ofDual i) (y,ofDual i) = _
      rw [spinLeft_mul_diag]
      split <;> simp_all [Matrix.smul_apply, smul_eq_mul]
    rw [← Matrix.det_reindex_self e.symm, he]
    split <;> rfl
  simp_rw [hblock]
  change (∏ i : Fin 4, if i < 2 then ((2 : R) • A).det else B.det) = _
  rw [Fin.prod_univ_four, Matrix.det_smul]
  simp
  ring

end SpinDeterminant

section Winding

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private def windingDegree : (Link4D L → ℤ) →+ ℤ where
  toFun m := ∑ x : Site4D L, (m (x,0) + m (x,1))
  map_zero' := by simp
  map_add' m n := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring

private theorem windingDegree_linkFrequency (p : Link4D L) :
    windingDegree (linkFrequency p) = if p.2=0 ∨ p.2=1 then 1 else 0 := by
  classical
  rcases p with ⟨x,μ⟩
  unfold windingDegree linkFrequency
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.single_apply, Prod.mk.injEq,
    Finset.sum_add_distrib]
  fin_cases μ <;> simp [Finset.sum_ite_eq']

private def windingFrequency (μ : Fin 4) : Link4D L → ℤ :=
  ∑ x : Site4D L, linkFrequency (x,μ)

private def topWindingFrequency : Link4D L → ℤ :=
  (windingFrequency (L := L) 0 + windingFrequency 0) +
    (windingFrequency 1 + windingFrequency 1)

private theorem windingDegree_top :
    windingDegree (topWindingFrequency (L := L)) = 4 * (Fintype.card (Site4D L) : ℤ) := by
  simp [topWindingFrequency, windingFrequency, map_add, map_sum, windingDegree_linkFrequency]
  ring

private def forwardFourierSite (μ : Fin 4) :
    Matrix (Site4D L) (Site4D L) (LinkFourier (Link4D L)) :=
  fun x y => if y=shiftSite x μ then linkMonomial (x,μ) else 0

private def topWilsonFourier (κ : ℝ) :
    Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) (LinkFourier (Link4D L)) :=
  (-algebraMap ℂ (LinkFourier (Link4D L)) (κ : ℂ)) • spinTop (forwardFourierSite 0) (forwardFourierSite 1)

private def forwardEntry (μ : Fin 4) (p q : Site4D L × Fin 4) : LinkFourier (Link4D L) :=
  if q.1 = shiftSite p.1 μ then linkMonomial (p.1,μ) *
    algebraMap ℂ _ (((1 : Matrix (Fin 4) (Fin 4) ℂ)+euclideanGamma μ) p.2 q.2) else 0

private def reverseEntry (μ : Fin 4) (p q : Site4D L × Fin 4) : LinkFourier (Link4D L) :=
  if p.1 = shiftSite q.1 μ then reverseLinkMonomial (q.1,μ) *
    algebraMap ℂ _ (((1 : Matrix (Fin 4) (Fin 4) ℂ)-euclideanGamma μ) p.2 q.2) else 0

omit [∀ μ, NeZero (L μ)] in
private theorem topWilsonFourier_entry (κ : ℝ) (p q : Site4D L × Fin 4) :
    topWilsonFourier κ p q = -algebraMap ℂ _ (κ : ℂ) * (forwardEntry 0 p q + forwardEntry 1 p q) := by
  rcases p with ⟨x,i⟩
  rcases q with ⟨y,j⟩
  simp only [topWilsonFourier, Matrix.smul_apply, smul_eq_mul, spinTop, forwardFourierSite, forwardEntry]
  have h1 : AddMonoidAlgebra.single (0 : Link4D L → ℤ) (1 : ℂ) =
      (1 : LinkFourier (Link4D L)) := rfl
  fin_cases i <;> fin_cases j <;> simp [euclideanGamma, h1, ite_mul] <;>
    split_ifs <;> simp_all <;> ring_nf <;> simp

private theorem forwardEntry_degree (μ : Fin 4) (p q : Site4D L × Fin 4) :
    degreeLE windingDegree (if μ=0 ∨ μ=1 then 1 else 0) (forwardEntry μ p q) := by
  unfold forwardEntry
  by_cases hh : q.1=shiftSite p.1 μ
  · rw [ite_eq_left hh]
    have h := degreeLE_mul
      (degreeLE_single windingDegree (if μ=0 ∨ μ=1 then 1 else 0)
        (linkFrequency (p.1,μ)) (antiperiodicSign p.1 μ)
        (by rw [windingDegree_linkFrequency]))
      (degreeLE_const windingDegree (((1 : Matrix (Fin 4) (Fin 4) ℂ)+euclideanGamma μ) p.2 q.2))
    simpa only [add_zero, linkMonomial] using h
  · rw [ite_eq_right hh]
    exact degreeLE_zero _ _

private theorem reverseEntry_degree (μ : Fin 4) (p q : Site4D L × Fin 4) :
    degreeLE windingDegree 0 (reverseEntry μ p q) := by
  unfold reverseEntry
  split
  · have h := degreeLE_mul
      (degreeLE_single windingDegree 0 (-linkFrequency (q.1,μ)) (antiperiodicSign q.1 μ)
        (by rw [map_neg, windingDegree_linkFrequency]; split <;> omega))
      (degreeLE_const windingDegree (((1 : Matrix (Fin 4) (Fin 4) ℂ)-euclideanGamma μ) p.2 q.2))
    simpa only [zero_add, reverseLinkMonomial] using h
  · exact degreeLE_zero _ _

private theorem wilsonFourier_top_diff_degree (κ : ℝ) (p q : Site4D L × Fin 4) :
    degreeLE windingDegree 0 (wilsonFourierMatrix κ p q-topWilsonFourier κ p q) := by
  rw [topWilsonFourier_entry]
  change degreeLE windingDegree 0
    ((if p=q then 1 else 0)-algebraMap ℂ _ (κ : ℂ) *
      (∑ μ : Fin 4, (forwardEntry μ p q + reverseEntry μ p q)) -
      (-algebraMap ℂ _ (κ : ℂ))*(forwardEntry 0 p q+forwardEntry 1 p q))
  rw [Finset.sum_add_distrib, Fin.sum_univ_four (fun μ => forwardEntry μ p q)]
  rw [show (if p=q then 1 else 0)-algebraMap ℂ _ (κ : ℂ) *
      (forwardEntry 0 p q + forwardEntry 1 p q + forwardEntry 2 p q + forwardEntry 3 p q +
        ∑ μ : Fin 4, reverseEntry μ p q) -
        -algebraMap ℂ _ (κ : ℂ)*(forwardEntry 0 p q+forwardEntry 1 p q) =
      (if p=q then 1 else 0)-algebraMap ℂ _ (κ : ℂ) *
        (forwardEntry 2 p q + forwardEntry 3 p q + ∑ μ : Fin 4, reverseEntry μ p q) by ring]
  apply degreeLE_sub
  · split
    · simpa only [map_one] using degreeLE_const windingDegree 1
    · exact degreeLE_zero _ _
  · rw [← add_zero (0 : ℤ)]
    exact degreeLE_mul (degreeLE_const _ _)
      (degreeLE_add
        (degreeLE_add (by simpa using forwardEntry_degree 2 p q) (by simpa using forwardEntry_degree 3 p q))
        (degreeLE_sum Finset.univ _ fun μ _ => reverseEntry_degree μ p q))

private theorem topWilson_degree (κ : ℝ) (p q : Site4D L × Fin 4) :
    degreeLE windingDegree 1 (topWilsonFourier κ p q) := by
  rw [topWilsonFourier_entry]
  rw [← zero_add (1 : ℤ)]
  exact degreeLE_mul (degreeLE_neg (degreeLE_const _ _))
    (degreeLE_add (by simpa using forwardEntry_degree 0 p q) (by simpa using forwardEntry_degree 1 p q))

private theorem wilson_high_coeff (κ : ℝ) (n : Link4D L → ℤ)
    (hd : windingDegree (L := L) n = windingDegree (L := L) topWindingFrequency) :
    (wilsonFourierMatrix (L := L) κ).det.coeff n =
      (topWilsonFourier (L := L) κ).det.coeff n := by
  have hfull (p q : Site4D L × Fin 4) : degreeLE windingDegree 1 (wilsonFourierMatrix κ p q) := by
    rw [show wilsonFourierMatrix κ p q =
      (wilsonFourierMatrix κ p q-topWilsonFourier κ p q)+topWilsonFourier κ p q by ring]
    exact degreeLE_add (degreeLE_mono (wilsonFourier_top_diff_degree κ p q) (by norm_num))
      (topWilson_degree κ p q)
  have h := degreeLE_det_sub (wilsonFourierMatrix κ) (topWilsonFourier κ) hfull
    (topWilson_degree κ) (wilsonFourier_top_diff_degree κ)
  have hz := h n (by
    rw [hd, windingDegree_top, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    omega)
  simpa [sub_eq_zero] using hz

private theorem wilson_top_coeff (κ : ℝ) :
    (wilsonFourierMatrix (L := L) κ).det.coeff topWindingFrequency =
      (topWilsonFourier (L := L) κ).det.coeff topWindingFrequency :=
  wilson_high_coeff κ _ rfl

private theorem forwardFourierSite_det (μ : Fin 4) :
    ∃ c : ℂ, c^2=1 ∧ (forwardFourierSite (L := L) μ).det = AddMonoidAlgebra.single (windingFrequency μ) c := by
  classical
  let σ : Equiv.Perm (Site4D L) := Wegner.shiftEquiv μ
  have hmat : forwardFourierSite (L := L) μ =
      Matrix.diagonal (fun x => linkMonomial (x,μ)) * σ.permMatrix _ := by
    ext x y
    simp [forwardFourierSite, Matrix.diagonal_mul, PEquiv.toMatrix_apply, σ, eq_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation]
  simp_rw [linkMonomial]
  rw [AddMonoidAlgebra.prod_single]
  let c : ℂ := (∏ x : Site4D L, antiperiodicSign x μ) * (↑(Equiv.Perm.sign σ) : ℤ)
  refine ⟨c, ?_, ?_⟩
  · unfold c
    rw [mul_pow, ← Finset.prod_pow]
    simp only [antiperiodicSign_sq, Finset.prod_const_one, one_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · rw [show (↑(Equiv.Perm.sign σ) : LinkFourier (Link4D L)) =
        algebraMap ℂ _ (↑(Equiv.Perm.sign σ) : ℂ) by simp]
    change AddMonoidAlgebra.single (windingFrequency μ) _ * AddMonoidAlgebra.single 0 _ = _
    rw [AddMonoidAlgebra.single_mul_single, add_zero]
    rfl

private theorem topWilsonCoeff_norm (κ : ℝ) :
    ‖(topWilsonFourier (L := L) κ).det.coeff topWindingFrequency‖ =
      |κ|^(4*Fintype.card (Site4D L)) * 4^(Fintype.card (Site4D L)) := by
  classical
  obtain ⟨c₀,h₀,hd₀⟩ := forwardFourierSite_det (L := L) 0
  obtain ⟨c₁,h₁,hd₁⟩ := forwardFourierSite_det (L := L) 1
  rw [topWilsonFourier, Matrix.det_smul, spinTop_det, hd₀, hd₁]
  have htwo : (2 : LinkFourier (Link4D L)) = AddMonoidAlgebra.single 0 (2 : ℂ) := by
    change algebraMap ℂ _ (2 : ℂ) = _
    rfl
  have hk : -algebraMap ℂ (LinkFourier (Link4D L)) (κ : ℂ) =
      AddMonoidAlgebra.single 0 (-(κ : ℂ)) := by rw [AddMonoidAlgebra.single_neg]; rfl
  rw [htwo, hk]
  simp only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, nsmul_zero,
    zero_add, two_nsmul, topWindingFrequency, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  rw [mul_pow, h₀, h₁, mul_one, mul_one, norm_mul, norm_pow, norm_pow, norm_neg,
    Complex.norm_real, Real.norm_eq_abs]
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm (Fintype.card (Site4D L)) 4]
  have hn : ‖(2 : ℂ)^Fintype.card (Site4D L)‖ = 2^Fintype.card (Site4D L) := by norm_num
  rw [hn, ← pow_mul, mul_comm (Fintype.card (Site4D L)) 2, pow_mul (2 : ℝ)]
  norm_num

/-- The exact all-forward Wilson bound, with the frozen even-flavor weight. -/
theorem wilsonCompactHaarPartition_topWinding_lower (_hL : ∀ μ, 4 ≤ L μ) (Nf : ℕ) (κ : ℝ) :
    (16 * κ^8)^(Nf * Fintype.card (Site4D L)) ≤ wilsonCompactHaarPartition L (2*Nf) κ := by
  rw [wilsonCompactHaarPartition, ← fullAngleProduct_integral_real]
  have h := linkFourier_coeff_norm_pow_le_integral (wilsonFourierMatrix (L := L) κ).det
    topWindingFrequency (2*Nf)
  rw [wilson_top_coeff, topWilsonCoeff_norm] at h
  have he (θ : NoncompactGaugeConfig L) :
      linkFourierEval θ (wilsonFourierMatrix (L := L) κ).det =
        (wilsonDiracMatrix L κ 1 θ).det := by
    rw [RingHom.map_det]
    change ((wilsonFourierMatrix κ).map (linkFourierEval θ)).det = _
    rw [wilsonFourierMatrix_eval, wilsonDiracMatrix_eq_linkMatrix]
  simp_rw [he, ← wilson_even_weight_norm] at h
  convert h using 1
  simp only [mul_pow, ← pow_mul]
  rw [show 4*Fintype.card (Site4D L)*(2*Nf) = 8*(Nf*Fintype.card (Site4D L)) by ring,
    show Fintype.card (Site4D L)*(2*Nf) = 2*(Nf*Fintype.card (Site4D L)) by ring]
  rw [pow_mul |κ|, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ κ^8), pow_mul (4:ℝ)]
  norm_num
  ring

theorem wilsonCompactHaarPartition_positive (hL : ∀ μ, 4 ≤ L μ) (Nf : ℕ) (κ : ℝ) :
    0 < wilsonCompactHaarPartition L (2*Nf) κ := by
  by_cases hκ : κ = 0
  · subst κ
    have h := wilsonCompactHaarPartition_subcritical_lower (L := L) Nf 0 (by norm_num)
    norm_num at h
    linarith
  · exact lt_of_lt_of_le (by positivity : 0 < (16*κ^8)^(Nf*Fintype.card (Site4D L)))
      (wilsonCompactHaarPartition_topWinding_lower hL Nf κ)

end Winding


section FourierLine

variable {ι : Type*} [Fintype ι]

/-- Integer degree along an actual angular direction. -/
def angularDegree (v : ι → ℤ) : (ι → ℤ) →+ ℤ where
  toFun m := ∑ i, m i * v i
  map_zero' := by simp
  map_add' m n := by simp [add_mul, Finset.sum_add_distrib]

private theorem harmonicChar_norm (t : ℝ) (n : ℤ) : ‖harmonicCharacter t n‖=1 := by
  simp [harmonicCharacter, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem harmonicChar_analyticAt (t : ℝ) (n : ℤ) :
    AnalyticAt ℝ (fun s => harmonicCharacter s n) t := by
  have hc : AnalyticAt ℂ (fun z : ℂ => Complex.exp ((n : ℂ)*Complex.I*z)) (t : ℂ) :=
    (analyticAt_const.mul analyticAt_id).cexp'
  exact hc.restrictScalars.comp (Complex.ofRealCLM.analyticAt t)

private theorem linkFourierChar_line (m v : ι → ℤ) (θ : ι → ℝ) (t : ℝ) :
    linkFourierChar m (fun i => θ i+(v i : ℝ)*t) =
      linkFourierChar m θ * harmonicCharacter t (angularDegree v m) := by
  unfold linkFourierChar boundaryCharacter harmonicCharacter angularDegree
  rw [← Complex.exp_add]
  congr 1
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  push_cast
  simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  ring

/-- A unique nonzero Fourier coefficient in the projected angular
direction cannot vanish on any open interval along that line. -/
theorem linkFourier_nonzero_on_line (p : LinkFourier ι) (m v : ι → ℤ)
    (θ : ι → ℝ) (a b : ℝ) (hab : a<b) (hm : p.coeff m ≠ 0)
    (hu : ∀ n ∈ p.coeff.support, angularDegree v n=angularDegree v m → n=m) :
    ∃ t ∈ Ioo a b, linkFourierEval (fun i => θ i+(v i : ℝ)*t) p ≠ 0 := by
  classical
  let c := fun n : ι → ℤ => p.coeff n * linkFourierChar n θ
  let g := fun t : ℝ => ∑ n ∈ p.coeff.support, c n * harmonicCharacter t (angularDegree v n)
  have hg (t : ℝ) : linkFourierEval (fun i => θ i+(v i : ℝ)*t) p = g t := by
    change harmonicPolynomialEval p (fun i => θ i+(v i : ℝ)*t) = _
    rw [harmonicPolynomialEval_apply]
    apply Finset.sum_congr rfl
    intro n _
    change p.coeff n * linkFourierChar n _ = _
    rw [linkFourierChar_line]
    unfold c
    ring
  have ha : AnalyticOnNhd ℝ g Set.univ := by
    intro t _
    exact Finset.analyticAt_fun_sum _ fun n _ => analyticAt_const.mul (harmonicChar_analyticAt t _)
  have hproj (t : ℝ) :
      g t * harmonicCharacter t (-angularDegree v m) =
        ∑ n ∈ p.coeff.support, c n * harmonicCharacter t (angularDegree v n-angularDegree v m) := by
    unfold g
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [sub_eq_add_neg, harmonicCharacter_add, mul_assoc]
  have hI : (∫ t, g t * harmonicCharacter t (-angularDegree v m) ∂fullAngleMeasure) = c m := by
    simp_rw [hproj]
    rw [integral_finsetSum _]
    · simp_rw [integral_const_mul,fullAngleMeasure_integral_harmonic,sub_eq_zero]
      rw [Finset.sum_eq_single m]
      · simp
      · intro n hn hne
        simp [show angularDegree v n ≠ angularDegree v m from fun he => hne (hu n hn he)]
      · exact fun hn => (hn (Finsupp.mem_support_iff.mpr hm)).elim
    · intro n _
      have hc : Continuous (fun t => c n * harmonicCharacter t (angularDegree v n-angularDegree v m)) := by
        unfold harmonicCharacter
        fun_prop
      exact Integrable.of_bound hc.aestronglyMeasurable ‖c n‖
        (Filter.Eventually.of_forall fun t => by rw [norm_mul,harmonicChar_norm,mul_one])
  by_contra! h
  have hz : g =ᶠ[𝓝 ((a+b)/2)] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (a+b)/2 ∈ Ioo a b by constructor <;> linarith)] with t ht
    exact (hg t).symm.trans (h t ht)
  have hG := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) hz
  have hcM : c m ≠ 0 := by
    apply mul_ne_zero hm
    have hn := linkFourierChar_norm m θ
    exact fun h => by rw [h,norm_zero] at hn; norm_num at hn
  apply hcM
  rw [← hI]
  have hgg (t : ℝ) : g t = 0 := hG (Set.mem_univ t)
  simp [hgg]

end FourierLine

section FlatAngles

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The nonzero leading coefficient produces a flat field strictly
inside the four open harmonic intervals. -/
theorem linkFourier_exists_flatAngle (p : LinkFourier (Link4D L)) (m : Link4D L → ℤ)
    (v : Fin 4 → ℤ) (hv : ∀ μ, 0 ≤ v μ ∧ v μ ≤ 1)
    (hm : p.coeff m ≠ 0)
    (hu : ∀ n ∈ p.coeff.support,
      angularDegree (fun r : Link4D L => v r.2) n=angularDegree (fun r : Link4D L => v r.2) m → n=m) :
    ∃ a : Fin 4 → ℝ, (∀ μ, 0<a μ ∧ a μ<2*Real.pi/(L μ:ℝ)) ∧
      linkFourierEval (fun r : Link4D L => a r.2) p ≠ 0 := by
  let δ : ℝ := Real.pi / (1+∑ μ : Fin 4, (L μ : ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨t,ht,hn⟩ := linkFourier_nonzero_on_line p m (fun r => v r.2)
    (fun _ => δ) 0 δ hd hm hu
  refine ⟨fun μ => δ+(v μ : ℝ)*t, ?_, hn⟩
  intro μ
  have hμ : 0 < (L μ : ℝ) := by exact_mod_cast NeZero.pos (L μ)
  have hv0 : 0 ≤ (v μ : ℝ) := by exact_mod_cast (hv μ).1
  have hv1 : (v μ : ℝ) ≤ 1 := by exact_mod_cast (hv μ).2
  have hd2 : δ*2 < 2*Real.pi/(L μ : ℝ) := by
    unfold δ
    rw [div_mul_eq_mul_div, mul_comm Real.pi 2]
    apply (div_lt_div_iff_of_pos_left (by positivity) (by positivity) hμ).2
    linarith [Finset.single_le_sum (f := fun ν : Fin 4 => (L ν : ℝ))
      (fun ν _ => by positivity) (Finset.mem_univ μ)]
  constructor
  · linarith [mul_nonneg hv0 ht.1.le]
  · linarith [mul_le_mul_of_nonneg_right hv1 ht.1.le, ht.2, hd2]

/-- A constant physical angle field satisfying the strict mean
inequalities is in the actual open interior of the frozen domain. -/
theorem flatAngle_mem_interior (e₀ : ℝ) (he : 0<e₀) (a : Fin 4 → ℝ)
    (ha : ∀ μ, 0<a μ ∧ a μ<2*Real.pi/(L μ:ℝ)) :
    (fun p : Link4D L => a p.2/e₀) ∈ interior (zeroModeDomain L e₀) := by
  let g := fun μ : Fin 4 => fun A : NoncompactGaugeConfig L =>
    (∑ x : Site4D L, A (x,μ)) / (Fintype.card (Site4D L) : ℝ)
  let U := ⋂ μ, g μ ⁻¹' Ioo 0 (2*Real.pi/(e₀*(L μ:ℝ)))
  have hU : IsOpen U := isOpen_iInter_of_finite fun μ =>
    isOpen_Ioo.preimage (by unfold g; fun_prop)
  have hsub : U ⊆ zeroModeDomain L e₀ := by
    intro A hA
    change ∀ μ, g μ A ∈ Ico 0 (2*Real.pi/(e₀*(L μ:ℝ)))
    intro μ
    exact Ioo_subset_Ico_self (Set.mem_iInter.mp hA μ)
  apply interior_maximal hsub hU
  apply Set.mem_iInter.mpr
  intro μ
  change g μ (fun p => a p.2/e₀) ∈ Set.Ioo 0 (2*Real.pi/(e₀*(L μ:ℝ)))
  have hg : g μ (fun p => a p.2/e₀) = a μ/e₀ := by
    unfold g
    change (∑ _ : Site4D L, a μ/e₀) / (Fintype.card (Site4D L) : ℝ) = _
    have hc : (Fintype.card (Site4D L) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hc]
  rw [hg]
  have hμ : 0 < (L μ : ℝ) := by exact_mod_cast NeZero.pos (L μ)
  refine ⟨div_pos (ha μ).1 he, ?_⟩
  rw [div_lt_iff₀ he]
  rw [show 2*Real.pi/(e₀*(L μ:ℝ))*e₀ = 2*Real.pi/(L μ:ℝ) by field_simp]
  exact (ha μ).2

theorem flatAngle_wilson_eq (κ e₀ : ℝ) (he : 0<e₀) (a : Fin 4 → ℝ) :
    wilsonDiracMatrix L κ e₀ (fun p => a p.2/e₀) =
      wilsonDiracMatrix L κ 1 (fun p => a p.2) := by
  have h (x : Site4D L) (μ : Fin 4) :
      linkU1 e₀ (fun p : Link4D L => a p.2/e₀) x μ =
        linkU1 1 (fun p : Link4D L => a p.2) x μ := by
    unfold linkU1
    congr 2
    field_simp
  ext p q
  simp [wilsonDiracMatrix,h]

theorem flatAngle_staggered_eq (m e₀ : ℝ) (he : 0<e₀) (a : Fin 4 → ℝ) :
    staggeredDiracMatrix L m e₀ (fun p => a p.2/e₀) =
      staggeredDiracMatrix L m 1 (fun p => a p.2) := by
  have h (x : Site4D L) (μ : Fin 4) :
      linkU1 e₀ (fun p : Link4D L => a p.2/e₀) x μ =
        linkU1 1 (fun p : Link4D L => a p.2) x μ := by
    unfold linkU1
    congr 2
    field_simp
  ext x y
  simp [staggeredDiracMatrix,h]

end FlatAngles


section WilsonFlatWitness

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private def wilsonAngularDirection (μ : Fin 4) : ℤ := if μ=0 ∨ μ=1 then 1 else 0

private theorem wilsonAngularDegree_eq (m : Link4D L → ℤ) :
    angularDegree (fun p : Link4D L => wilsonAngularDirection p.2) m = windingDegree m := by
  unfold angularDegree windingDegree
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp [Fin.sum_univ_four, wilsonAngularDirection]

private theorem topWilson_det_single (κ : ℝ) :
    ∃ c : ℂ, (topWilsonFourier (L := L) κ).det =
      AddMonoidAlgebra.single topWindingFrequency c := by
  classical
  obtain ⟨c₀,_,hd₀⟩ := forwardFourierSite_det (L := L) 0
  obtain ⟨c₁,_,hd₁⟩ := forwardFourierSite_det (L := L) 1
  rw [topWilsonFourier, Matrix.det_smul, spinTop_det, hd₀, hd₁]
  have htwo : (2 : LinkFourier (Link4D L)) = AddMonoidAlgebra.single 0 (2 : ℂ) := rfl
  have hk : -algebraMap ℂ (LinkFourier (Link4D L)) (κ : ℂ) =
      AddMonoidAlgebra.single 0 (-(κ : ℂ)) := by rw [AddMonoidAlgebra.single_neg]; rfl
  rw [htwo,hk]
  simp only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, nsmul_zero,
    zero_add, two_nsmul, topWindingFrequency]
  exact ⟨_,rfl⟩

private theorem wilson_unique_high_freq (κ : ℝ) (n : Link4D L → ℤ)
    (hn : n ∈ (wilsonFourierMatrix (L := L) κ).det.coeff.support)
    (hd : windingDegree (L := L) n = windingDegree (L := L) topWindingFrequency) :
    n=topWindingFrequency := by
  obtain ⟨c,hc⟩ := topWilson_det_single (L := L) κ
  have he := wilson_high_coeff (L := L) κ n hd
  rw [hc] at he
  by_contra hne
  exact Finsupp.mem_support_iff.mp hn (he.trans (by simp [hne]))

/-- The actual Wilson weight has a flat strictly positive point in
the interior of the original harmonic domain. -/
theorem exists_wilson_flat_interior_positive (Nf : ℕ) (κ e₀ : ℝ) (he : 0<e₀) :
    ∃ a : Fin 4 → ℝ,
      (fun p : Link4D L => a p.2/e₀) ∈ interior (zeroModeDomain L e₀) ∧
      0 < ((wilsonDiracMatrix L κ e₀ (fun p => a p.2/e₀)).det^(2*Nf)).re := by
  by_cases hκ : κ=0
  · subst κ
    let a := fun μ : Fin 4 => Real.pi/(L μ:ℝ)
    have ha (μ : Fin 4) : 0<a μ ∧ a μ<2*Real.pi/(L μ:ℝ) := by
      have hμ : 0 < (L μ:ℝ) := by exact_mod_cast NeZero.pos (L μ)
      unfold a
      constructor
      · positivity
      · exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hμ
    refine ⟨a,flatAngle_mem_interior e₀ he a ha,?_⟩
    rw [show wilsonDiracMatrix L 0 e₀ (fun p => a p.2/e₀) = 1 by
      apply Matrix.ext; intro p q; simp [wilsonDiracMatrix,Matrix.one_apply]]
    simp
  · let p := (wilsonFourierMatrix (L := L) κ).det
    have hp : p.coeff topWindingFrequency ≠ 0 := by
      have hn := wilson_top_coeff (L := L) κ
      have hnorm := topWilsonCoeff_norm (L := L) κ
      rw [← hn] at hnorm
      have hh : 0 < ‖p.coeff topWindingFrequency‖ := by
        change 0 < ‖(wilsonFourierMatrix κ).det.coeff topWindingFrequency‖
        rw [hnorm]
        positivity
      exact fun h => by rw [h,norm_zero] at hh; exact (lt_irrefl 0 hh)
    obtain ⟨a,ha,hn⟩ := linkFourier_exists_flatAngle p topWindingFrequency wilsonAngularDirection
      (fun μ => by unfold wilsonAngularDirection; split <;> omega) hp
      (fun n hn hd => wilson_unique_high_freq κ n hn (by simpa only [wilsonAngularDegree_eq] using hd))
    refine ⟨a,flatAngle_mem_interior e₀ he a ha,?_⟩
    rw [flatAngle_wilson_eq κ e₀ he, wilson_even_weight_norm]
    have hd : (wilsonDiracMatrix L κ 1 (fun r => a r.2)).det ≠ 0 := by
      unfold p at hn
      rw [RingHom.map_det] at hn
      change ((wilsonFourierMatrix κ).map (linkFourierEval (fun r => a r.2))).det ≠ 0 at hn
      rw [wilsonFourierMatrix_eval, ← wilsonDiracMatrix_eq_linkMatrix] at hn
      exact hn
    positivity

/-- The public existential form used by the physical partition. -/
theorem exists_wilson_interior_positive (Nf : ℕ) (κ e₀ : ℝ) (he : 0<e₀) :
    ∃ A ∈ interior (zeroModeDomain L e₀),
      0 < ((wilsonDiracMatrix L κ e₀ A).det^(2*Nf)).re := by
  obtain ⟨a,ha,hp⟩ := exists_wilson_flat_interior_positive Nf κ e₀ he (L := L)
  exact ⟨fun p => a p.2/e₀,ha,hp⟩

end WilsonFlatWitness

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
