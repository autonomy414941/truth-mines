module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.ConnectionFirstJet
public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.Classification
public import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Actual first-jet polynomial invariants

The first-order Utiyama normal section substitutes zero for all
connection coefficients and half the signed curvature components for
the coordinate derivatives. The substitution is a native multivariate
polynomial homomorphism preserving engineering-degree bounds. This
reduces the first-connection-jet classification to the covariant
curvature-jet classification, without postulating a curvature
representation for the invariant polynomial.
-/

@[expose] public section

noncomputable section

open Module MvPolynomial

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

open Wegner

abbrev ConnectionSlot4 := Fin 4 ⊕ (Fin 4 × Fin 4)
abbrev ConnectionVar (ι : Type*) := ConnectionSlot4 × ι

def connectionWeight {ι : Type*} (v : ConnectionVar ι) : ℕ :=
  match v.1 with
  | .inl _ => 1
  | .inr _ => 2

variable {ι L : Type*} [LieRing L] [LieAlgebra ℝ L]

def connectionComponent (J : ConnectionFirstJet (Fin 4) L) : ConnectionSlot4 → L
  | .inl i => J.A i
  | .inr (i,j) => J.D i j

/-- Native polynomial evaluation on first connection jets, with
weight one for the connection and weight two for its derivative. -/
def evalConnectionPolynomial (b : Basis ι ℝ L)
    (p : MvPolynomial (ConnectionVar ι) ℝ) (J : ConnectionFirstJet (Fin 4) L) : ℝ :=
  MvPolynomial.eval (fun v ↦ b.coord v.2 (connectionComponent J v.1)) p

/-- Independent components of the genuine first-jet curvature. -/
def firstJetCurvature4 (J : ConnectionFirstJet (Fin 4) L) : Curvature4 L :=
  fun s ↦ firstJetCurvature J s.1.1 s.1.2

omit [LieAlgebra ℝ L] in
theorem skewExpand_firstJetCurvature4 (J : ConnectionFirstJet (Fin 4) L)
    (i j : Fin 4) : skewExpand (firstJetCurvature4 J) i j = firstJetCurvature J i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [skewExpand_lt _ h]; rfl
  · simp [firstJetCurvature]
  · rw [skewExpand_gt _ h]
    exact (firstJetCurvature_skew J j i).symm

/-- The Utiyama normal section on the independent antisymmetric
curvature components. -/
def normalCurvatureJet4 (F : Curvature4 L) : ConnectionFirstJet (Fin 4) L :=
  curvatureNormalJet ⟨skewExpand F,skewExpand_swap F⟩

theorem normalCurvatureJet4_firstJetCurvature4 (J : ConnectionFirstJet (Fin 4) L) :
    normalCurvatureJet4 (firstJetCurvature4 J) = curvatureNormalJet (formalJetCurvature J) := by
  apply ConnectionFirstJet.ext
  · rfl
  · funext i j
    change (1/2 : ℝ) • skewExpand (firstJetCurvature4 J) i j =
      (1/2 : ℝ) • firstJetCurvature J i j
    rw [skewExpand_firstJetCurvature4]

/-- On the normal section, a derivative coordinate is one half a
signed curvature coordinate (or zero on the diagonal). -/
def normalCurvatureVariable {ι : Type*} (v : ConnectionVar ι) : MvPolynomial (JetVar ι) ℝ :=
  match v.1 with
  | .inl _ => 0
  | .inr (i,j) =>
    if h : i < j then C (1/2 : ℝ) * X (Sum.inl ⟨(i,j),h⟩,v.2)
    else if h : j < i then C (-1/2 : ℝ) * X (Sum.inl ⟨(j,i),h⟩,v.2)
    else 0

/-- Restriction of a polynomial to the actual curvature normal section. -/
def restrictConnectionPolynomial {ι : Type*} (p : MvPolynomial (ConnectionVar ι) ℝ) :
    MvPolynomial (JetVar ι) ℝ :=
  MvPolynomial.bind₁ normalCurvatureVariable p

private theorem normalCurvatureVariable_homogeneous (v : ConnectionVar ι) :
    (normalCurvatureVariable v).IsWeightedHomogeneous jetWeight (connectionWeight v) := by
  rcases v with ⟨v,a⟩
  rcases v with i | ⟨i,j⟩
  · exact isWeightedHomogeneous_zero ℝ _ _
  · by_cases h : i < j
    · simp only [normalCurvatureVariable, dite_eq_left h, connectionWeight]
      exact (isWeightedHomogeneous_X (R := ℝ) jetWeight
        (Sum.inl ⟨(i,j),h⟩,a)).C_mul (1/2)
    · by_cases h' : j < i
      · simp only [normalCurvatureVariable, dite_eq_right h, dite_eq_left h', connectionWeight]
        exact (isWeightedHomogeneous_X (R := ℝ) jetWeight
          (Sum.inl ⟨(j,i),h'⟩,a)).C_mul (-1/2)
      · simp only [normalCurvatureVariable, dite_eq_right h, dite_eq_right h', connectionWeight]
        exact isWeightedHomogeneous_zero ℝ _ _

/-- The genuine polynomial substitution does not increase the
weighted degree; no assumed polynomial factor is supplied. -/
theorem restrictConnectionPolynomial_weightedTotalDegree_le
    (p : MvPolynomial (ConnectionVar ι) ℝ) :
    (restrictConnectionPolynomial p).weightedTotalDegree jetWeight ≤
      p.weightedTotalDegree connectionWeight := by
  classical
  have hsum : restrictConnectionPolynomial p =
      ∑ d ∈ p.support, bind₁ normalCurvatureVariable (monomial d (p.coeff d)) := by
    unfold restrictConnectionPolynomial
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  rw [weightedTotalDegree, Finset.sup_le_iff]
  intro m hm
  have hn := mem_support_iff.mp hm
  rw [hsum,coeff_sum] at hn
  by_contra! hgt
  apply hn
  apply Finset.sum_eq_zero
  intro d hd
  have hp := le_weightedTotalDegree connectionWeight hd
  have hh : (bind₁ normalCurvatureVariable (monomial d (p.coeff d))).IsWeightedHomogeneous
      jetWeight (Finsupp.weight connectionWeight d) := by
    rw [bind₁_monomial,Finsupp.weight_apply,Finsupp.sum]
    exact (IsWeightedHomogeneous.prod d.support
      (fun v ↦ normalCurvatureVariable v ^ d v) (fun v ↦ d v • connectionWeight v)
      (fun v _ ↦ (normalCurvatureVariable_homogeneous v).pow (d v))).C_mul _
  exact hh.coeff_eq_zero m (by omega)

private theorem eval_normalCurvatureVariable (b : Basis ι ℝ L) (J : Jet4 L)
    (v : ConnectionVar ι) :
    eval (fun w ↦ jetCoordinate b w J) (normalCurvatureVariable v) =
      b.coord v.2 (connectionComponent (normalCurvatureJet4 (curvaturePart J)) v.1) := by
  rcases v with ⟨v,a⟩
  rcases v with i | ⟨i,j⟩
  · simp [normalCurvatureVariable,connectionComponent,normalCurvatureJet4,curvatureNormalJet]
  · rcases lt_trichotomy i j with h | rfl | h
    · simp [normalCurvatureVariable,h,connectionComponent,normalCurvatureJet4,
        curvatureNormalJet,skewExpand_lt _ h,jetCoordinate,curvaturePart]
    · simp [normalCurvatureVariable,connectionComponent,normalCurvatureJet4,curvatureNormalJet]
    · simp [normalCurvatureVariable,not_lt_of_ge h.le,h,connectionComponent,normalCurvatureJet4,
        curvatureNormalJet,skewExpand_gt _ h,jetCoordinate,curvaturePart]
      ring

/-- Evaluation of the substituted polynomial is exactly evaluation
on the normal representative, in the native coefficient ring. -/
theorem eval_restrictConnectionPolynomial (b : Basis ι ℝ L)
    (p : MvPolynomial (ConnectionVar ι) ℝ) (J : Jet4 L) :
    evalJetPolynomial b (restrictConnectionPolynomial p) J =
      evalConnectionPolynomial b p (normalCurvatureJet4 (curvaturePart J)) := by
  change MvPolynomial.aeval (fun w ↦ jetCoordinate b w J)
      (bind₁ normalCurvatureVariable p) =
    MvPolynomial.eval (fun v ↦ b.coord v.2
      (connectionComponent (normalCurvatureJet4 (curvaturePart J)) v.1)) p
  rw [aeval_bind₁]
  have he : (fun v ↦ MvPolynomial.aeval (fun w ↦ jetCoordinate b w J)
      (normalCurvatureVariable v)) =
    fun v ↦ b.coord v.2 (connectionComponent (normalCurvatureJet4 (curvaturePart J)) v.1) := by
    funext v
    exact eval_normalCurvatureVariable b J v
  rw [he]
  rfl

/-- The adjoint direction at a connection first jet, for constant
infinitesimal gauge transformations. -/
def firstJetAdjointPath (x : L) (J : ConnectionFirstJet (Fin 4) L) (t : ℝ) :
    ConnectionFirstJet (Fin 4) L where
  A i := J.A i + t • ⁅x,J.A i⁆
  D i j := J.D i j + t • ⁅x,J.D i j⁆

def reflectFirstJet (k : Fin 4) (J : ConnectionFirstJet (Fin 4) L) :
    ConnectionFirstJet (Fin 4) L where
  A i := axisSign k i • J.A i
  D i j := (axisSign k i * axisSign k j) • J.D i j

def permuteFirstJet (σ : Equiv.Perm (Fin 4)) (J : ConnectionFirstJet (Fin 4) L) :
    ConnectionFirstJet (Fin 4) L where
  A i := J.A (σ i)
  D i j := J.D (σ i) (σ j)

private theorem normalCurvatureJet4_adjointPath (x : L) (J : Jet4 L) (t : ℝ) :
    normalCurvatureJet4 (curvaturePart (J+t • gaugeDirection x J)) =
      firstJetAdjointPath x (normalCurvatureJet4 (curvaturePart J)) t := by
  apply ConnectionFirstJet.ext
  · funext i; simp [normalCurvatureJet4,curvatureNormalJet,firstJetAdjointPath]
  · funext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [normalCurvatureJet4,curvatureNormalJet,firstJetAdjointPath,skewExpand_lt _ h,
        map_add,map_smul,curvaturePart_gaugeDirection,Pi.add_apply,Pi.smul_apply,
        gaugeCurvatureDirection,lie_smul]
      module
    · simp [normalCurvatureJet4,curvatureNormalJet,firstJetAdjointPath]
    · simp only [normalCurvatureJet4,curvatureNormalJet,firstJetAdjointPath,skewExpand_gt _ h,
        map_add,map_smul,curvaturePart_gaugeDirection,Pi.add_apply,Pi.smul_apply,
        gaugeCurvatureDirection,lie_smul,lie_neg]
      module

private theorem normalCurvatureJet4_reflect (k : Fin 4) (J : Jet4 L) :
    normalCurvatureJet4 (curvaturePart (reflectJet k J)) =
      reflectFirstJet k (normalCurvatureJet4 (curvaturePart J)) := by
  apply ConnectionFirstJet.ext
  · funext i; simp [normalCurvatureJet4,curvatureNormalJet,reflectFirstJet]
  · funext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [normalCurvatureJet4,curvatureNormalJet,reflectFirstJet,
        curvaturePart_reflectJet,skewExpand_lt _ h,reflectCurvature,pairSign]
      module
    · simp [normalCurvatureJet4,curvatureNormalJet,reflectFirstJet]
    · simp only [normalCurvatureJet4,curvatureNormalJet,reflectFirstJet,
        curvaturePart_reflectJet,skewExpand_gt _ h,reflectCurvature,pairSign]
      module

private theorem normalCurvatureJet4_permute (σ : Equiv.Perm (Fin 4)) (J : Jet4 L) :
    normalCurvatureJet4 (curvaturePart (permuteJet σ J)) =
      permuteFirstJet σ (normalCurvatureJet4 (curvaturePart J)) := by
  apply ConnectionFirstJet.ext
  · rfl
  · funext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [normalCurvatureJet4,curvatureNormalJet,permuteFirstJet,
        skewExpand_lt _ h,permuteCurvature]
    · simp [normalCurvatureJet4,curvatureNormalJet,permuteFirstJet]
    · simp only [normalCurvatureJet4,curvatureNormalJet,permuteFirstJet,
        curvaturePart_permuteJet,skewExpand_gt _ h,permuteCurvature]
      rw [skewExpand_swap (curvaturePart J) (σ i) (σ j),neg_neg]

/-- Linear coordinate pullback on first connection jets, with one
index for the connection coefficient and two for its derivative. -/
def linearPullbackFirstJet (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (J : ConnectionFirstJet (Fin 4) L) : ConnectionFirstJet (Fin 4) L where
  A i := ∑ a, Q a i • J.A a
  D i j := ∑ a, ∑ b, (Q a i * Q b j) • J.D a b

/-- Curvature of the genuine connection-jet pullback is exactly
the two-form pullback, including the nonlinear bracket contribution. -/
theorem firstJetCurvature_linearPullback (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (J : ConnectionFirstJet (Fin 4) L) (i j : Fin 4) :
    firstJetCurvature (linearPullbackFirstJet Q J) i j =
      twoFormPullback Q (firstJetCurvature4 J) i j := by
  have hs : (∑ a, ∑ b, (Q a j * Q b i) • J.D a b) =
      ∑ a, ∑ b, (Q a i * Q b j) • J.D b a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_comm]
  simp only [firstJetCurvature,linearPullbackFirstJet,twoFormPullback,
    skewExpand_firstJetCurvature4, sum_lie_sum,smul_lie,lie_smul,smul_smul,
    smul_add,smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hs]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm]

@[simp] theorem firstJetCurvature4_orthogonalPullback
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (J : ConnectionFirstJet (Fin 4) L) :
    firstJetCurvature4 (linearPullbackFirstJet Q.val J) =
      orthogonalCurvature Q (firstJetCurvature4 J) := by
  funext s
  exact firstJetCurvature_linearPullback Q.val J s.1.1 s.1.2

variable [LieAlgebra.IsSimple ℝ L] [FiniteDimensional ℝ L]

/-- Degree-four gauge- and hypercubic-invariant polynomials on
actual connection first jets. Invariance includes the inhomogeneous
gauge-jet kernel action, not just an adjoint action on postulated
curvature variables. The conclusion is the exact curvature-square
classification on every first connection jet. -/
theorem compactSimple_firstJet_hypercubic_polynomial_le_four
    (G : LinearMap.BilinForm ℝ L) (hGsym : ∀ x y, G x y = G y x)
    (hGpos : ∀ x, x ≠ 0 → 0 < G x x) (hGinv : G.lieInvariant L)
    (b : Basis ι ℝ L) (p : MvPolynomial (ConnectionVar ι) ℝ)
    (hp : p.weightedTotalDegree connectionWeight ≤ 4)
    (hkernel : ∀ u J, evalConnectionPolynomial b p (gaugeFirstJetAct u J) =
      evalConnectionPolynomial b p J)
    (hadj : ∀ x J, HasDerivAt
      (fun t : ℝ ↦ evalConnectionPolynomial b p (firstJetAdjointPath x J t)) 0 0)
    (href : ∀ k J, evalConnectionPolynomial b p (reflectFirstJet k J) =
      evalConnectionPolynomial b p J)
    (hperm : ∀ σ J, evalConnectionPolynomial b p (permuteFirstJet σ J) =
      evalConnectionPolynomial b p J) :
    ∃ c a : ℝ, ∀ J,
      evalConnectionPolynomial b p J =
        c + a * ∑ s : PlaneAxes, G (firstJetCurvature4 J s) (firstJetCurvature4 J s) := by
  let q := restrictConnectionPolynomial p
  have hqdeg := (restrictConnectionPolynomial_weightedTotalDegree_le p).trans hp
  have hqadj : InfinitesimalGaugeInvariant b q := by
    intro x J
    have h := hadj x (normalCurvatureJet4 (curvaturePart J))
    convert h using 1
    funext t
    rw [show q = restrictConnectionPolynomial p from rfl,
      eval_restrictConnectionPolynomial,normalCurvatureJet4_adjointPath]
  have hqh : HypercubicInvariant b q := by
    constructor
    · intro k J
      simp only [q,eval_restrictConnectionPolynomial,normalCurvatureJet4_reflect]
      exact href k _
    · intro σ J
      simp only [q,eval_restrictConnectionPolynomial,normalCurvatureJet4_permute]
      exact hperm σ _
  obtain ⟨c,a,h⟩ := compactSimple_hypercubic_polynomial_le_four G hGsym hGpos hGinv
    b q hqdeg hqadj hqh
  refine ⟨c,a,?_⟩
  intro J
  have hJ := h (curvatureJet (firstJetCurvature4 J))
  simp only [q,eval_restrictConnectionPolynomial,curvaturePart_curvatureJet,
    normalCurvatureJet4_firstJetCurvature4,← gaugeFirstJetAct_normalize J,
    hkernel] at hJ
  exact hJ

/-- The physical full orthogonal symmetry of degree-four first
connection-jet invariant polynomials: not merely invariance on
abstract curvature labels, but on all genuine connection and
derivative components under the linear coordinate pullback. -/
theorem compactSimple_firstJet_no_hypercubic_anisotropy_le_four
    (G : LinearMap.BilinForm ℝ L) (hGsym : ∀ x y, G x y = G y x)
    (hGpos : ∀ x, x ≠ 0 → 0 < G x x) (hGinv : G.lieInvariant L)
    (b : Basis ι ℝ L) (p : MvPolynomial (ConnectionVar ι) ℝ)
    (hp : p.weightedTotalDegree connectionWeight ≤ 4)
    (hkernel : ∀ u J, evalConnectionPolynomial b p (gaugeFirstJetAct u J) =
      evalConnectionPolynomial b p J)
    (hadj : ∀ x J, HasDerivAt
      (fun t : ℝ ↦ evalConnectionPolynomial b p (firstJetAdjointPath x J t)) 0 0)
    (href : ∀ k J, evalConnectionPolynomial b p (reflectFirstJet k J) =
      evalConnectionPolynomial b p J)
    (hperm : ∀ σ J, evalConnectionPolynomial b p (permuteFirstJet σ J) =
      evalConnectionPolynomial b p J) :
    ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (J : ConnectionFirstJet (Fin 4) L),
      evalConnectionPolynomial b p (linearPullbackFirstJet Q.val J) =
        evalConnectionPolynomial b p J := by
  obtain ⟨c,a,h⟩ := compactSimple_firstJet_hypercubic_polynomial_le_four
    G hGsym hGpos hGinv b p hp hkernel hadj href hperm
  intro Q J
  rw [h,h,firstJetCurvature4_orthogonalPullback,curvature_contraction_orthogonal]

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

end
