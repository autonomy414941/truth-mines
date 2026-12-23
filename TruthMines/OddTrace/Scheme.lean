module

public import TruthMines.OddTrace.Cycles
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Zero-cycles on the affine double cover

The affine model over the full parameter line is the spectrum of
its coordinate ring, with an arbitrary polynomial in that parameter. A regular
field point gives the maximal ideal of evaluation there. Extending
these points by linearity gives a faithful map to algebraic cycles
with integral coefficients.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

open AlgebraicGeometry MvPolynomial
open scoped Classical

namespace Affine

variable {k : Type*} [Field k] {P : Polynomial k} {s σ : k}

abbrev ThreeVar (k : Type*) [Field k] := MvPolynomial (Fin 3) k

def equation (P : Polynomial k) (σ : k) : ThreeVar k :=
  X 1 ^ 2 - (X 0 + 2*C σ) * (X 0 ^ 5 - 5*X 0 ^ 3 + 5*X 0 + P.eval₂ C (X 2))

def equations (P : Polynomial k) (σ : k) := Ideal.span ({equation P σ} : Set (ThreeVar k))

abbrev Coord (P : Polynomial k) (σ : k) := ThreeVar k ⧸ equations P σ

abbrev model (P : Polynomial k) (σ : k) := Spec (CommRingCat.of (Coord P σ))

def coords (x : Surface (P.eval s) σ) (i : Fin 3) : k := if i = 0 then x.x else if i = 1 then x.y else s

theorem vanishes (x : Surface (P.eval s) σ) : eval (coords x) (equation P σ) = 0 := by
  have he : eval (coords x) (P.eval₂ C (X 2)) = P.eval s := by
    rw [Polynomial.hom_eval₂,eval_X]
    have eq : (eval (coords x)).comp C = RingHom.id k := by ext r; simp
    rw [eq,Polynomial.eval₂_id]
    simp [coords]
  simp only [equation,map_sub,map_pow,map_mul,map_add,eval_C,eval_X,map_ofNat,he]
  simpa [coords,dickson] using (sub_eq_zero.mpr x.eqn)

def atPoint (x : Surface (P.eval s) σ) : Coord P σ →+* k :=
  Ideal.Quotient.lift _ (eval (coords x)) (by
    intro f hf
    suffices h : equations P σ ≤ RingHom.ker (eval (coords x)) from h hf
    rw [equations,Ideal.span_le]
    exact Set.singleton_subset_iff.mpr (vanishes x))

@[simp] theorem atPoint_mk (x : Surface (P.eval s) σ) (f : ThreeVar k) :
    atPoint x (Ideal.Quotient.mk _ f) = eval (coords x) f := rfl

theorem onto (x : Surface (P.eval s) σ) : Function.Surjective (atPoint x) :=
  fun r => ⟨Ideal.Quotient.mk _ (C r), by rw [atPoint_mk,eval_C]⟩

def prime (x : Surface (P.eval s) σ) : PrimeSpectrum (Coord P σ) :=
  ⟨RingHom.ker (atPoint x),RingHom.ker_isPrime _⟩

theorem maxIdeal (x : Surface (P.eval s) σ) : (prime x).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (onto x)

def point (x : Surface (P.eval s) σ) : model P σ := prime x

theorem point_injective : Function.Injective (point (P := P) (s := s) (σ := σ)) := by
  intro x y e
  change prime x = prime y at e
  have h (i : Fin 3) : coords x i = coords y i := by
    let f := Ideal.Quotient.mk (equations P σ) (X i - C (coords y i))
    have hf : f ∈ (prime y).asIdeal := by
      change atPoint y f = 0
      simp [f]
    rw [← e] at hf
    change atPoint x f = 0 at hf
    simpa [f,sub_eq_zero] using hf
  apply Surface.ext
  · simpa [coords] using h 0
  · simpa [coords] using h 1

def realize (P : Polynomial k) (s σ : k) : Cycles (P.eval s) σ →ₗ[ℤ] AlgebraicCycle (model P σ) ℤ :=
  Finsupp.linearCombination ℤ (fun x => Function.locallyFinsuppWithin.single (point x) 1)

theorem realize_pt (x : Surface (P.eval s) σ) :
    realize P s σ (pt x) = Function.locallyFinsuppWithin.single (point x) 1 := by
  simp [realize,pt]

theorem realize_single (x : Surface (P.eval s) σ) (b : ℤ) :
    realize P s σ (Finsupp.single x b) = Function.locallyFinsuppWithin.single (point x) b := by
  rw [show Finsupp.single x b = b • pt x by simp [pt,Finsupp.smul_single],map_smul,realize_pt]
  ext y
  by_cases e : y = point x <;> simp [e]

theorem realize_coeff (a : Cycles (P.eval s) σ) (x : Surface (P.eval s) σ) :
    realize P s σ a (point x) = a x := by
  induction a using Finsupp.induction with
  | zero => simp
  | single_add y b a _ _ ih =>
    rw [map_add,realize_single]
    simp [ih,Pi.single_apply,point_injective.eq_iff,Finsupp.single_apply,eq_comm]

theorem faithful : Function.Injective (realize P s σ) := by
  intro a b h
  ext x
  rw [← realize_coeff a,← realize_coeff b,h]

end Affine

end Twist

end

end TruthMines.OddTrace
