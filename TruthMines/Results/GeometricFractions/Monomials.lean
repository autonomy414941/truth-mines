module

public import TruthMines.Results.GeometricFractions.Limit
public import TruthMines.Results.GeometricFractions.Pade

/-!
# Homogeneous monomials in finite and infinite tails

Use one coordinate per exponent vector in a fixed box. Multiplication
by the same product of denominators preserves linear independence.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

variable {K I : Type} [Field K] [Fintype I]

structure Index (d : I → ℕ) where
  exp : I →₀ ℕ
  le : ∀ i, exp i ≤ d i

omit [Fintype I] in
theorem Index.inj {d : I → ℕ} : Function.Injective (Index.exp (d := d)) := by
  rintro ⟨e,h⟩ ⟨f,g⟩ rfl
  rfl

instance (d : I → ℕ) : Fintype (Index d) :=
  Fintype.ofInjective (fun s i => (⟨s.exp i,Nat.lt_succ_of_le (s.le i)⟩ : Fin (d i+1)))
    (fun _ _ h => Index.inj (Finsupp.ext fun i => congrArg Fin.val (congrFun h i)))

def basisTerm {R : Type} [CommRing R] {d : I → ℕ} (u v : I → R) (s : Index d) :=
  ∏ i, v i ^ s.exp i * u i ^ (d i - s.exp i)

theorem basisTerm_eq {R : Type} [CommRing R] {d : I → ℕ} (u v x : I → R)
    (hx : ∀ i, u i * x i = v i) (s : Index d) :
    basisTerm u v s = (∏ i, u i ^ d i) * ∏ i, x i ^ s.exp i := by
  rw [basisTerm,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← hx,mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le (s.le i)]

namespace Pattern

variable (b : Pattern I K) (d : I → ℕ)

def terms : Index d → K⟦X⟧ := basisTerm (b.H 0) (b.G 0)

def poly (k : ℕ) : Index d → K[X] :=
  basisTerm (fun i => (b.pair k 0 i).1) (fun i => (b.pair k 0 i).2)

theorem matches_poly (k : ℕ) (s : Index d) :
    Agree (k+1) (b.terms d s) (b.poly d k s : K⟦X⟧) := by
  unfold terms poly basisTerm
  rw [← Polynomial.coeToPowerSeries.ringHom_apply,map_prod]
  simp only [map_mul,map_pow,Polynomial.coeToPowerSeries.ringHom_apply]
  exact Agree.prod fun i => ((b.agree_g k 0 i).pow _).mul ((b.agree_h k 0 i).pow _)

theorem relation {W : Index d → K[X]} (he : ∑ j, (W j : K⟦X⟧) * b.terms d j = 0) :
    ∃ P : Form I K, read (b.y 0) P = 0 ∧ ∀ s : Index d, P.coeff s.exp = W s := by
  let P := ∑ s : Index d, monomial s.exp (W s)
  have hz : read (b.y 0) P = 0 := by
    apply mul_left_cancel₀ (show (∏ i, b.H 0 i ^ d i) ≠ 0 from
      prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (b.H_ne 0 i))
    unfold P
    rw [mul_zero,← he,map_sum,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [read,eval₂Hom_monomial,Finsupp.prod_pow,terms,basisTerm_eq _ _ _ (b.H_mul 0),mul_left_comm]
    rfl
  refine ⟨P,hz,fun s => ?_⟩
  simp [P,coeff_monomial,Index.inj.eq_iff]

theorem independent [CharZero K] [Infinite K] {σ : K →+* ℝ} (hd : Distinct σ b.t) :
    Independent (b.terms d) := by
  intro W hw he
  obtain ⟨P,hz,hP⟩ := b.relation d he
  have hp := Orbit.independent (o := b.orbit) hd 0 P hz
  apply hw
  funext s
  simp [← hP,hp]

end Pattern

end TruthMines.GeometricFractions
