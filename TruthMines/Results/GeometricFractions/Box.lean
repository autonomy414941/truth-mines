module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Relations in a fixed box of degrees

A relation is a polynomial over K[T] vanishing on a tuple of formal
power series. We keep a degree bound for each variable separately.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

variable {K I R : Type} [Field K] [CommRing R] {d : I → ℕ}

def InBox (d : I → ℕ) (P : MvPolynomial I R) : Prop :=
  ∀ i, P.degreeOf i ≤ d i

theorem inBox_iff {P : MvPolynomial I R} :
    InBox d P ↔ ∀ s ∈ P.support, ∀ i, s i ≤ d i :=
  ⟨fun h s hs i => degreeOf_le_iff.mp (h i) s hs,
    fun h i => degreeOf_le_iff.mpr fun s hs => h s hs i⟩

theorem inBox_self (P : MvPolynomial I R) :
    InBox (fun i => P.degreeOf i) P := fun _ => le_rfl

theorem InBox.add {P Q : MvPolynomial I R} (hp : InBox d P) (hq : InBox d Q) :
    InBox d (P + Q) :=
  fun i => (degreeOf_add_le ..).trans (max_le (hp i) (hq i))

theorem InBox.sum {J : Type} (s : Finset J) {p : J → MvPolynomial I R}
    (h : ∀ j ∈ s, InBox d (p j)) : InBox d (∑ j ∈ s, p j) := by
  induction s using Finset.induction_on with
  | empty => intro i; simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem InBox.of_support {S : Type} [CommRing S] {P : MvPolynomial I R} (h : InBox d P)
    {Q : MvPolynomial I S} (hs : Q.support ⊆ P.support) : InBox d Q :=
  inBox_iff.mpr fun s hq => inBox_iff.mp h s (hs hq)

theorem InBox.of_dvd [IsDomain R] {P Q : MvPolynomial I R} (h : InBox d P)
    (hp : P ≠ 0) (hd : Q ∣ P) : InBox d Q := by
  obtain ⟨A,rfl⟩ := hd
  rw [mul_ne_zero_iff] at hp
  intro i
  have hi := h i
  rw [degreeOf_mul_eq hp.1 hp.2] at hi
  exact le_trans (Nat.le_add_right _ _) hi

theorem of_degrees_zero {P : MvPolynomial I R} (h : ∀ i, P.degreeOf i = 0) :
    P = C (P.coeff 0) := by
  apply vars_eq_empty_iff_eq_C.mp
  exact eq_empty_iff_forall_notMem.mpr fun i hi => mem_vars_iff_degreeOf_ne_zero.mp hi (h i)

abbrev Form (I K : Type) [Field K] := MvPolynomial I K[X]

def read (y : I → K⟦X⟧) : Form I K →+* K⟦X⟧ :=
  eval₂Hom Polynomial.coeToPowerSeries.ringHom y

@[simp] theorem read_C (y : I → K⟦X⟧) (c : K[X]) : read y (C c) = (c : K⟦X⟧) :=
  eval₂Hom_C ..

@[simp] theorem read_X (y : I → K⟦X⟧) (i : I) : read y (X i) = y i :=
  eval₂Hom_X' ..

theorem prime_relation {P : Form I K} {y : I → K⟦X⟧} (hp : P ≠ 0)
    (hy : read y P = 0) : ∃ Q, Prime Q ∧ Q ∣ P ∧ read y Q = 0 := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hp rfl).elim
  | h₂ p hu => exact ((hu.map (read y)).ne_zero hy).elim
  | h₃ p q hq hpr ih =>
    rw [map_mul,mul_eq_zero] at hy
    rcases hy with he | he
    · exact ⟨q,hpr,dvd_mul_right ..,he⟩
    obtain ⟨Q,hQ,hdiv,hread⟩ := ih hq he
    exact ⟨Q,hQ,dvd_mul_of_dvd_right hdiv _,hread⟩

end TruthMines.GeometricFractions
