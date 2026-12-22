import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassResidueAvoidanceScratch

open WeierstrassCurve Affine Polynomial UniqueFactorizationMonoid

variable {k : Type} [Field k] (W : WeierstrassCurve.Affine k)

/-- A vertical line on the native affine chart cuts a binary
polynomial in y. Only its omitted point at infinity is excluded. -/
def verticalFiber (a : k) : k[X] :=
  X^2 + C (W.a₁*a+W.a₃)*X + C (-(a^3+W.a₂*a^2+W.a₄*a+W.a₆))

/-- A horizontal line gives the cubic in x, without a point at infinity. -/
def horizontalFiber (b : k) : k[X] :=
  X^3+C W.a₂*X^2+C (W.a₄-W.a₁*b)*X+C (W.a₆-b^2-W.a₃*b)

@[simp]
theorem verticalFiber_natDegree (a : k) : (verticalFiber W a).natDegree = 2 := by
  simpa only [verticalFiber,Polynomial.C_1,one_mul] using
    (Polynomial.natDegree_quadratic (a := (1:k)) (b := W.a₁*a+W.a₃)
      (c := -(a^3+W.a₂*a^2+W.a₄*a+W.a₆)) one_ne_zero)

@[simp]
theorem horizontalFiber_natDegree (b : k) : (horizontalFiber W b).natDegree = 3 := by
  simpa only [horizontalFiber,Polynomial.C_1,one_mul] using
    (Polynomial.natDegree_cubic (a := (1:k)) (b := W.a₂) (c := W.a₄-W.a₁*b)
      (d := W.a₆-b^2-W.a₃*b) one_ne_zero)

theorem verticalFiber_equation (a b : k) :
    (verticalFiber W a).eval b = 0 ↔ W.Equation a b := by
  rw [Affine.equation_iff']
  simp only [verticalFiber,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  rw [← sub_eq_add_neg,add_mul]
  simp only [add_assoc]

theorem horizontalFiber_equation (a b : k) :
    (horizontalFiber W b).eval a = 0 ↔ W.Equation a b := by
  rw [Affine.equation_iff']
  simp only [horizontalFiber,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  have h :
      a ^ 3 + W.a₂ * a ^ 2 + (W.a₄ - W.a₁*b)*a + (W.a₆-b^2-W.a₃*b) =
        -(b^2 + W.a₁*a*b + W.a₃*b - (a^3 + W.a₂*a^2 + W.a₄*a+W.a₆)) := by ring
  rw [h,neg_eq_zero]

/-- A field of cardinality larger than a finite geometric set of bad
coordinate values contains a coordinate missing that set. No lower
bound for the number of rational elliptic-curve points is used. -/
theorem exists_good_coordinate {F : Type} [Field F] [Algebra k F] [Fintype k]
    (bad : Finset F) (h : bad.card < Fintype.card k) :
    ∃ a : k, algebraMap k F a ∉ bad := by
  classical
  by_contra! ha
  have hs : Finset.univ.image (algebraMap k F) ⊆ bad := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    exact ha x
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ (RingHom.injective _),Finset.card_univ] at hc
  exact (not_le_of_gt h) hc

private theorem natDegree_nsmul_zero_of_factors {A : Type} [AddCommGroup A]
    (z : A) {p : k[X]} (hp : p ≠ 0)
    (hz : ∀ f : k[X], Irreducible f → f ∣ p → f.natDegree • z = 0) :
    p.natDegree • z = 0 := by
  by_cases hU : IsUnit p
  · rw [Polynomial.natDegree_eq_zero_of_isUnit hU,zero_nsmul]
  obtain ⟨s,hir,rfl,hneS⟩ := (WfDvdMonoid.not_isUnit_iff_exists_factors_eq p hp).mp hU
  have hfac (f : k[X]) (hf : f ∈ s) : f.natDegree • z = 0 :=
    hz f (hir f hf) (Multiset.dvd_prod hf)
  have hn : (0 : k[X]) ∉ s := fun h => (hir 0 h).ne_zero rfl
  rw [Polynomial.natDegree_multiset_prod s hn]
  clear hz hir hn hp hU hneS
  induction s using Multiset.induction_on with
  | empty => simp
  | cons f s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,add_nsmul,
      hfac f (Multiset.mem_cons_self _ _),ih (fun g hg => hfac g (Multiset.mem_cons_of_mem hg)),
      zero_add]

/-- Two actual affine fibers suffice to detect the zero Brauer
invariant if restriction to each of their closed residue points is
zero. A factor's degree is the degree of its residue extension.
The arithmetic conclusion uses the coprime total degrees 2 and 3,
including when either fiber has repetitions. -/
theorem zero_of_fiber_degree_annihilation {A : Type} [AddCommGroup A]
    (z : A) (a b : k)
    (hV : ∀ f : k[X], Irreducible f → f ∣ verticalFiber W a → f.natDegree • z = 0)
    (hH : ∀ f : k[X], Irreducible f → f ∣ horizontalFiber W b → f.natDegree • z = 0) :
    z = 0 := by
  have hp : verticalFiber W a ≠ 0 := by
    intro hc
    have hh := verticalFiber_natDegree W a
    rw [hc,Polynomial.natDegree_zero] at hh
    omega
  have hq : horizontalFiber W b ≠ 0 := by
    intro hc
    have hh := horizontalFiber_natDegree W b
    rw [hc,Polynomial.natDegree_zero] at hh
    omega
  have h₂ := natDegree_nsmul_zero_of_factors z hp hV
  have h₃ := natDegree_nsmul_zero_of_factors z hq hH
  rw [verticalFiber_natDegree W a] at h₂
  rw [horizontalFiber_natDegree W b,show (3 : ℕ) = 2+1 from rfl,add_nsmul,h₂,zero_add,one_nsmul] at h₃
  exact h₃

#print axioms exists_good_coordinate
#print axioms zero_of_fiber_degree_annihilation

end CasselsWeierstrassResidueAvoidanceScratch
