/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.Classification
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Lie.Semisimple.Basic

/-! # Full signed-permutation invariance at engineering dimensions four and five

The full hypercubic group is parametrized by the four independent signs
and the actual permutations of the coordinate axes. The 384 distinct
signed permutation matrices act by covariant pullback on the tensor
slots. No continuous rotational symmetry is imposed as a hypothesis.

The dimension-four statement uses the genuine compact-simple invariant
form classification (and its positive reference form). Dimension five
is excluded by the central inversion, which acts on each covariant jet
slot by the engineering-weight sign. The homogeneous classification does
not assert a replacement theorem for arbitrary higher connection jets.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Module MvPolynomial Finsupp
namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

open Wegner

/-- The full signed-permutation coordinate group, as its unique sign and
permutation parameters. -/
abbrev WB4 := (Fin 4→Bool) × Equiv.Perm (Fin 4)

theorem wb4_card : Fintype.card WB4 = 384 := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_perm]
  norm_num

def wb4Sign (w : WB4) (i : Fin 4) : ℝ := if w.1 i then -1 else 1

theorem wb4Sign_ne_zero (w : WB4) (i : Fin 4) : wb4Sign w i≠0 := by
  unfold wb4Sign
  split <;> norm_num

/-- The actual signed permutation matrix, not its abstract group label. -/
def wb4Matrix (w : WB4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if j=w.2 i then wb4Sign w i else 0

theorem wb4Matrix_injective : Function.Injective wb4Matrix := by
  intro a b hab
  have hp (i : Fin 4) : a.2 i=b.2 i := by
    by_contra hn
    have h := congrFun (congrFun hab i) (a.2 i)
    simp [wb4Matrix,hn] at h
    exact wb4Sign_ne_zero a i h
  apply Prod.ext
  · funext i
    have h := congrFun (congrFun hab i) (a.2 i)
    simp [wb4Matrix,hp i] at h
    unfold wb4Sign at h
    cases ha : a.1 i <;> cases hb : b.1 i <;> simp_all <;> norm_num at h
  · exact Equiv.ext hp

def wb4Matrices : Finset (Matrix (Fin 4) (Fin 4) ℝ) := by
  classical
  exact Finset.univ.image wb4Matrix

theorem wb4_signed_matrices_card : wb4Matrices.card = 384 := by
  classical
  unfold wb4Matrices
  rw [Finset.card_image_of_injective _ wb4Matrix_injective,Finset.card_univ,wb4_card]

variable {ι L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Composition of the actual coordinate reflections, after the coordinate
permutation. This is precisely covariant action by the signed permutation. -/
def wb4JetAction (w : WB4) (J : Jet4 L) : Jet4 L :=
  (if w.1 0 then reflectJet 0 else id)
    ((if w.1 1 then reflectJet 1 else id)
      ((if w.1 2 then reflectJet 2 else id)
        ((if w.1 3 then reflectJet 3 else id) (permuteJet w.2 J))))

theorem permuteJet_one (J : Jet4 L) : permuteJet 1 J=J := by
  funext s
  rcases s with p | (⟨i,p⟩ | ⟨i,j,p⟩)
  · simp [permuteJet,permuteCurvature,skewExpand_lt _ p.2,curvaturePart]
  · simp [permuteJet,skewExpand_lt _ p.2]
  · simp [permuteJet,skewExpand_lt _ p.2]

theorem hypercubicInvariant_wb4 {b : Basis ι ℝ L} {p : MvPolynomial (JetVar ι) ℝ}
    (h : HypercubicInvariant b p) : ∀ w J,
      evalJetPolynomial b p (wb4JetAction w J) = evalJetPolynomial b p J := by
  intro w J
  have hf (k : Fin 4) (ε : Bool) (Z : Jet4 L) :
      evalJetPolynomial b p ((if ε then reflectJet k else id) Z)=evalJetPolynomial b p Z := by
    cases ε
    · rfl
    · exact h.1 k Z
  unfold wb4JetAction
  rw [hf,hf,hf,hf,h.2]

theorem axisSign_all_product (i : Fin 4) :
    axisSign 0 i*axisSign 1 i*axisSign 2 i*axisSign 3 i = -1 := by
  fin_cases i <;> norm_num [axisSign]

def reverseAllJet (J : Jet4 L) : Jet4 L :=
  reflectJet 0 (reflectJet 1 (reflectJet 2 (reflectJet 3 J)))

theorem reverseAllJet_weight (J : Jet4 L) (s : JetSlot4) :
    reverseAllJet J s = (-1:ℝ)^(slotWeight s) • J s := by
  rcases s with p | (⟨i,p⟩ | ⟨i,j,p⟩)
  · change pairSign 0 p • (pairSign 1 p • (pairSign 2 p • (pairSign 3 p • J (Sum.inl p)))) = _
    simp only [pairSign,smul_smul,slotWeight]
    congr 1
    calc
      _ = (axisSign 0 p.1.1*axisSign 1 p.1.1*axisSign 2 p.1.1*axisSign 3 p.1.1)*
          (axisSign 0 p.1.2*axisSign 1 p.1.2*axisSign 2 p.1.2*axisSign 3 p.1.2) := by ring
      _ = _ := by rw [axisSign_all_product,axisSign_all_product];norm_num
  · simp only [reverseAllJet,reflectJet,pairSign,smul_smul,slotWeight]
    congr 1
    calc
      _ = (axisSign 0 i*axisSign 1 i*axisSign 2 i*axisSign 3 i)*
          (axisSign 0 p.1.1*axisSign 1 p.1.1*axisSign 2 p.1.1*axisSign 3 p.1.1)*
          (axisSign 0 p.1.2*axisSign 1 p.1.2*axisSign 2 p.1.2*axisSign 3 p.1.2) := by ring
      _ = _ := by simp [axisSign_all_product];norm_num
  · simp only [reverseAllJet,reflectJet,pairSign,smul_smul,slotWeight]
    congr 1
    calc
      _ = (axisSign 0 i*axisSign 1 i*axisSign 2 i*axisSign 3 i)*
          (axisSign 0 j*axisSign 1 j*axisSign 2 j*axisSign 3 j)*
          (axisSign 0 p.1.1*axisSign 1 p.1.1*axisSign 2 p.1.1*axisSign 3 p.1.1)*
          (axisSign 0 p.1.2*axisSign 1 p.1.2*axisSign 2 p.1.2*axisSign 3 p.1.2) := by ring
      _ = _ := by simp [axisSign_all_product];norm_num

/-- Engineering dilation identity, using the native weighted monomial
grading. Applies to any number of coordinate and color components. -/
theorem weightedHomogeneous_eval_dilate {V : Type*}
    (w : V→ℕ) {p : MvPolynomial V ℝ} {k : ℕ} (hp : p.IsWeightedHomogeneous w k)
    (t : ℝ) (z : V→ℝ) :
    MvPolynomial.eval (fun v => t^(w v)*z v) p = t^k*MvPolynomial.eval z p := by
  classical
  conv_lhs => rw [p.as_sum,map_sum]
  conv_rhs => rw [p.as_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [eval_monomial,eval_monomial]
  have hweight := hp (MvPolynomial.mem_support_iff.mp hd)
  simp only [Finsupp.prod,mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [Finsupp.weight_apply,Finsupp.sum] at hweight
  have hw : (∑ i ∈ d.support,w i*d i)=k := by
    simpa [nsmul_eq_mul,Nat.mul_comm] using hweight
  rw [hw]
  ring

theorem weightedHomogeneous_degree_le {V : Type*} (w : V→ℕ)
    {p : MvPolynomial V ℝ} {k : ℕ} (hp : p.IsWeightedHomogeneous w k) :
    p.weightedTotalDegree w≤k := by
  classical
  rw [weightedTotalDegree,Finset.sup_le_iff]
  intro d hd
  exact (hp (MvPolynomial.mem_support_iff.mp hd)).le

theorem evalJetPolynomial_reverseAll {b : Basis ι ℝ L} {p : MvPolynomial (JetVar ι) ℝ}
    {k : ℕ} (hp : p.IsWeightedHomogeneous jetWeight k) (J : Jet4 L) :
    evalJetPolynomial b p (reverseAllJet J) = (-1:ℝ)^k * evalJetPolynomial b p J := by
  unfold evalJetPolynomial
  rw [← weightedHomogeneous_eval_dilate jetWeight hp]
  have he : (fun v : JetVar ι => jetCoordinate b v (reverseAllJet J)) =
      (fun v => (-1:ℝ)^(jetWeight v)*jetCoordinate b v J) := by
    funext v
    simp [jetCoordinate,reverseAllJet_weight,jetWeight,smul_eq_mul]
  rw [he]

/-- Odd engineering degree is killed by the central inversion. This is
stronger than just excluding the dimension-five invariant sector within
the listed covariant jets. -/
theorem hypercubic_homogeneous_five_zero {b : Basis ι ℝ L}
    {p : MvPolynomial (JetVar ι) ℝ}
    (hp : p.IsWeightedHomogeneous jetWeight 5) (hh : HypercubicInvariant b p) :
    ∀ J, evalJetPolynomial b p J = 0 := by
  intro J
  have h := evalJetPolynomial_reverseAll (b:=b) hp J
  unfold reverseAllJet at h
  rw [hh.1,hh.1,hh.1,hh.1] at h
  norm_num at h
  linarith

/-- The homogeneous degree-four sector is exactly a single possible
curvature-square coupling, rather than constant plus such a coupling. -/
theorem compactSimple_hypercubic_homogeneous_four
    [LieAlgebra.IsSimple ℝ L] [FiniteDimensional ℝ L]
    (G : LinearMap.BilinForm ℝ L) (hGsym : ∀ x y, G x y=G y x)
    (hGpos : ∀ x, x≠0→0<G x x) (hGinv : G.lieInvariant L)
    (b : Basis ι ℝ L) (p : MvPolynomial (JetVar ι) ℝ)
    (hp : p.IsWeightedHomogeneous jetWeight 4) (hg : InfinitesimalGaugeInvariant b p)
    (hh : HypercubicInvariant b p) :
    ∃! a : ℝ, ∀ J, evalJetPolynomial b p J =
      a * ∑ s : PlaneAxes, G (curvaturePart J s) (curvaturePart J s) := by
  obtain ⟨c,a,ha⟩ := compactSimple_hypercubic_polynomial_le_four G hGsym hGpos hGinv
    b p (weightedHomogeneous_degree_le jetWeight hp) hg hh
  have h0 := weightedHomogeneous_eval_dilate jetWeight hp 0 (fun v=>jetCoordinate b v (0:Jet4 L))
  have hcoord : (fun v : JetVar ι => (0:ℝ)^(jetWeight v)*jetCoordinate b v 0) =
      (fun v => jetCoordinate b v 0) := by funext v; simp
  rw [hcoord] at h0
  have hc := ha 0
  have hc0 : c=0 := by
    unfold evalJetPolynomial at hc
    simp at h0 hc
    linarith
  refine ⟨a,fun J => by simpa [hc0] using ha J,?_⟩
  intro a' ha'
  let : Nontrivial L := LieAlgebra.IsSimple.nontrivial ℝ L
  obtain ⟨x,hx⟩ := exists_ne (0:L)
  let s : PlaneAxes := ⟨(0,1),by decide⟩
  let F : Curvature4 L := Pi.single s x
  have he := ha' (curvatureJet F)
  have he' := ha (curvatureJet F)
  have hsum : (∑ p : PlaneAxes, G (F p) (F p)) = G x x := by
    classical
    rw [Finset.sum_eq_single s]
    · simp [F]
    · intro p _ hp
      simp [F,Pi.single_eq_of_ne hp]
    · simp
  rw [curvaturePart_curvatureJet,hsum] at he he'
  rw [hc0,zero_add] at he'
  exact (mul_right_cancel₀ (hGpos x hx).ne') (he.symm.trans he')

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials
end
