module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.Jets
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Ring

/-!
# Degree-four power counting on actual covariant curvature jets

The polynomial ring is the native multivariate ring on the coefficients
of the covariant tensor slots. The engineering weights of curvature,
its first derivative and its second derivative are 2, 3 and 4.
The weighted-degree bound is sufficient, by itself, to derive the
constant + linear + symmetric quadratic-curvature decomposition.
-/

@[expose] public section

noncomputable section

open Module Finsupp MvPolynomial

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

open Wegner

abbrev JetVar (ι : Type*) := JetSlot4 × ι

def jetWeight {ι : Type*} (v : JetVar ι) : ℕ := slotWeight v.1

variable {ι L : Type*} [AddCommGroup L] [Module ℝ L]

/-- The coefficient of an actual jet tensor component in a chosen
basis for the color Lie algebra. -/
def jetCoordinate (b : Basis ι ℝ L) (v : JetVar ι) : Jet4 L →ₗ[ℝ] ℝ :=
  (b.coord v.2).comp (LinearMap.proj v.1)

/-- Native polynomial evaluation on actual tensors. -/
def evalJetPolynomial (b : Basis ι ℝ L) (p : MvPolynomial (JetVar ι) ℝ) (J : Jet4 L) : ℝ :=
  MvPolynomial.eval (fun v ↦ jetCoordinate b v J) p

private theorem weightedMonomial_le_four
    (d : JetVar ι →₀ ℕ) (hd : Finsupp.weight jetWeight d ≤ 4) :
    d = 0 ∨ (∃ a, d = Finsupp.single a 1) ∨
      ∃ a b, jetWeight a = 2 ∧ jetWeight b = 2 ∧
        d = Finsupp.single a 1 + Finsupp.single b 1 := by
  classical
  have htwo : 2*d.degree ≤ Finsupp.weight jetWeight d := by
    rw [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change 2*d i ≤ d i * jetWeight i
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (two_le_slotWeight i.1)
  have hdeg : d.degree ≤ 2 := by omega
  rcases eq_or_ne d.degree 0 with hz | hz
  · exact Or.inl ((Finsupp.degree_eq_zero_iff d).mp hz)
  rcases eq_or_ne d.degree 1 with h1 | h1
  · have h := (Set.ext_iff.mp (@Finsupp.range_single_one (JetVar ι)) d).mpr h1
    obtain ⟨a, ha⟩ := h
    exact Or.inr (Or.inl ⟨a,ha.symm⟩)
  have hd2 : d.degree = 2 := by omega
  have hdne : d ≠ 0 := by
    intro h
    subst d
    simp at hz
  have hnonempty : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hdne
  obtain ⟨a,ha⟩ := hnonempty
  let e := d - Finsupp.single a 1
  have he : e + Finsupp.single a 1 = d :=
    Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp ha)
  have hedeg := congrArg Finsupp.degree he
  rw [map_add,Finsupp.degree_single,hd2] at hedeg
  have he1 : e.degree = 1 := by omega
  obtain ⟨b,hb⟩ := (Set.ext_iff.mp (@Finsupp.range_single_one (JetVar ι)) e).mpr he1
  have hde : d = Finsupp.single a 1 + Finsupp.single b 1 := by
    rw [← he, ← hb, add_comm]
  have hw : jetWeight a + jetWeight b ≤ 4 := by
    simpa [hde, Finsupp.weight_single] using hd
  exact Or.inr (Or.inr ⟨a,b,by
    have ha' : 2 ≤ jetWeight a := two_le_slotWeight a.1
    have hb' : 2 ≤ jetWeight b := two_le_slotWeight b.1
    omega, by
    have ha' : 2 ≤ jetWeight a := two_le_slotWeight a.1
    have hb' : 2 ≤ jetWeight b := two_le_slotWeight b.1
    omega, hde⟩)

private def curvatureCoordinate (b : Basis ι ℝ L) (v : PlaneAxes × ι) :
    Curvature4 L →ₗ[ℝ] ℝ :=
  (b.coord v.2).comp (LinearMap.proj v.1)

/-- The symmetric bilinear form whose diagonal is the product of two
linear functionals. -/
private def symmetricProduct {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : V →ₗ[ℝ] ℝ) : LinearMap.BilinForm ℝ V :=
  (1/2 : ℝ) • (a.smulRight b + b.smulRight a)

private theorem symmetricProduct_symm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : V →ₗ[ℝ] ℝ) (x y : V) :
    symmetricProduct a b x y = symmetricProduct a b y x := by
  simp [symmetricProduct, LinearMap.smulRight_apply]
  ring

private theorem symmetricProduct_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : V →ₗ[ℝ] ℝ) (x : V) :
    symmetricProduct a b x x = a x * b x := by
  simp [symmetricProduct, LinearMap.smulRight_apply]
  ring

private theorem evalMonomial_le_four (b : Basis ι ℝ L) (d : JetVar ι →₀ ℕ)
    (c : ℝ) (hd : Finsupp.weight jetWeight d ≤ 4) :
    ∃ (a : ℝ) (l : Jet4 L →ₗ[ℝ] ℝ) (B : LinearMap.BilinForm ℝ (Curvature4 L)),
      (∀ F G, B F G = B G F) ∧
      ∀ J, evalJetPolynomial b (MvPolynomial.monomial d c) J =
        a + l J + B (curvaturePart J) (curvaturePart J) := by
  classical
  rcases weightedMonomial_le_four d hd with rfl | ⟨v,rfl⟩ |
    ⟨⟨v,i⟩,⟨w,j⟩,hv,hw,rfl⟩
  · refine ⟨c,0,0,by simp,?_⟩
    intro J
    simp [evalJetPolynomial]
  · refine ⟨0,c • jetCoordinate b v,0,by simp,?_⟩
    intro J
    simp [evalJetPolynomial,MvPolynomial.eval_monomial,Finsupp.prod_single_index]
  · obtain ⟨p,hp⟩ := (slotWeight_eq_two_iff v).mp hv
    obtain ⟨q,hq⟩ := (slotWeight_eq_two_iff w).mp hw
    subst v
    subst w
    let a := curvatureCoordinate b (p,i)
    let e := curvatureCoordinate b (q,j)
    refine ⟨0,0,c • symmetricProduct a e, ?_, ?_⟩
    · intro F G
      simp [symmetricProduct_symm]
    · intro J
      rw [evalJetPolynomial,MvPolynomial.eval_monomial,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      simp [Finsupp.prod_single_index, symmetricProduct_self, a,e,
        curvatureCoordinate,jetCoordinate,curvaturePart]

/-- Every actual polynomial of engineering degree at most four in
covariant curvature jets evaluates to a constant, a linear function
of the full jet, and a symmetric quadratic form of curvature alone.
The representation is proved from native weighted monomial support. -/
theorem evalJetPolynomial_le_four (b : Basis ι ℝ L) (p : MvPolynomial (JetVar ι) ℝ)
    (hp : p.weightedTotalDegree jetWeight ≤ 4) :
    ∃ (c : ℝ) (l : Jet4 L →ₗ[ℝ] ℝ) (B : LinearMap.BilinForm ℝ (Curvature4 L)),
      (∀ F G, B F G = B G F) ∧
      ∀ J, evalJetPolynomial b p J = c + l J + B (curvaturePart J) (curvaturePart J) := by
  classical
  have hw (d : JetVar ι →₀ ℕ) (hd : d ∈ p.support) :
      Finsupp.weight jetWeight d ≤ 4 :=
    (Finset.le_sup (f := Finsupp.weight jetWeight) hd).trans hp
  have haux (s : Finset (JetVar ι →₀ ℕ)) (hs : s ⊆ p.support) :
      ∃ (c : ℝ) (l : Jet4 L →ₗ[ℝ] ℝ) (B : LinearMap.BilinForm ℝ (Curvature4 L)),
        (∀ F G, B F G = B G F) ∧
        ∀ J, evalJetPolynomial b (∑ d ∈ s, MvPolynomial.monomial d (p.coeff d)) J =
          c + l J + B (curvaturePart J) (curvaturePart J) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨0,0,0,by simp, by intro J; simp [evalJetPolynomial]⟩
    | @insert d s hd ih =>
      obtain ⟨c,l,B,hB,he⟩ := ih (fun e he ↦ hs (Finset.mem_insert_of_mem he))
      obtain ⟨a,m,A,hA,ha⟩ :=
        evalMonomial_le_four b d (p.coeff d) (hw d (hs (Finset.mem_insert_self d s)))
      refine ⟨a+c,m+l,A+B,?_,?_⟩
      · intro F G; simp [hA F G,hB F G]
      · intro J
        rw [Finset.sum_insert hd]
        simp only [evalJetPolynomial, map_add] at ha he ⊢
        rw [ha,he]
        simp
        ring
  obtain ⟨c,l,B,hB,h⟩ := haux p.support (fun _ e ↦ e)
  exact ⟨c,l,B,hB,fun J ↦ (congrArg (fun q ↦ evalJetPolynomial b q J) p.as_sum).trans (h J)⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

end
