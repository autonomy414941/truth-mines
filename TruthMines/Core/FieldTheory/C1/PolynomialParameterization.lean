/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Polynomial parameterization for Tsen's theorem

A homogeneous form of degree d with coefficients of polynomial
degree at most r, after substitution of generic degree-at-most-N
polynomial coordinates, yields dN+r+1 homogeneous coefficient
equations of degree d in n(N+1) scalar parameters. The construction
is literal polynomial substitution and coefficient extraction.
-/

@[expose] public noncomputable section

open scoped Polynomial
open MvPolynomial

namespace TruthMines.Core.FieldTheory.C1

universe u v w
variable {K : Type u} [Field K] {ρ : Type v}

private def CoeffHomogeneous (p : (MvPolynomial ρ K)[X]) (d : ℕ) : Prop :=
  ∀ i, (p.coeff i).IsHomogeneous d

private theorem coeffHomogeneous_mul {p q : (MvPolynomial ρ K)[X]} {d e : ℕ}
    (hp : CoeffHomogeneous p d) (hq : CoeffHomogeneous q e) :
    CoeffHomogeneous (p*q) (d+e) := by
  intro i
  rw [Polynomial.coeff_mul]
  exact IsHomogeneous.sum _ _ _ (fun j _ => (hp j.1).mul (hq j.2))

private theorem coeffHomogeneous_one : CoeffHomogeneous (1 : (MvPolynomial ρ K)[X]) 0 := by
  intro i
  by_cases hi : i=0 <;> simp [Polynomial.coeff_one,hi,isHomogeneous_zero,isHomogeneous_one]

private theorem coeffHomogeneous_pow {p : (MvPolynomial ρ K)[X]} {d : ℕ}
    (hp : CoeffHomogeneous p d) (n : ℕ) :
    CoeffHomogeneous (p^n) (d*n) := by
  induction n with
  | zero => simpa using (coeffHomogeneous_one (K:=K) (ρ:=ρ))
  | succ n ih => rw [pow_succ,Nat.mul_succ]; exact coeffHomogeneous_mul ih hp

private theorem coeffHomogeneous_prod {I : Type w} (s : Finset I)
    (f : I → (MvPolynomial ρ K)[X]) (d : I → ℕ)
    (h : ∀ i ∈ s, CoeffHomogeneous (f i) (d i)) :
    CoeffHomogeneous (∏ i ∈ s,f i) (∑ i ∈ s,d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (coeffHomogeneous_one (K:=K) (ρ:=ρ))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact coeffHomogeneous_mul (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable {ι : Type v} (N : ℕ)

local notation "V" => ι × Fin (N+1)

/-- The actual generic univariate polynomial with N+1 independent
scalar coefficients for each coordinate. -/
def genericCoordinate (i : ι) : (MvPolynomial V K)[X] :=
  ∑ j : Fin (N+1), Polynomial.monomial j.val (X (R:=K) (i,j))

/-- Every coefficient of a generic coordinate is homogeneous
linear in the scalar parameters. -/
theorem genericCoordinate_coeff_homogeneous (i : ι) (j : ℕ) :
    ((genericCoordinate (K:=K) N i).coeff j).IsHomogeneous 1 := by
  rw [genericCoordinate,Polynomial.finsetSum_coeff]
  apply IsHomogeneous.sum
  intro t _
  rw [Polynomial.coeff_monomial]
  split
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_zero _ _ _

/-- The generic coordinate has univariate degree at most N. -/
theorem genericCoordinate_natDegree_le (i : ι) :
    (genericCoordinate (K:=K) N i).natDegree ≤ N := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)

/-- Substitute genuine generic polynomial coordinates into a
multivariate form with polynomial coefficients. -/
def parameterizedForm (g : MvPolynomial ι K[X]) : (MvPolynomial V K)[X] :=
  g.eval₂ (Polynomial.mapRingHom (MvPolynomial.C (σ:=V) (R:=K)))
    (genericCoordinate N)

private theorem monomial_degree_sum {d : ℕ} {g : MvPolynomial ι K[X]}
    (hg : g.IsHomogeneous d) {m : ι →₀ ℕ} (hm : m ∈ g.support) :
    (∑ i ∈ m.support, m i) = d := by
  have hh := hg (MvPolynomial.mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply,Finsupp.sum] using hh

/-- Every parameter equation is itself a homogeneous form of exactly
the intended degree, even for a zero coefficient. -/
theorem parameterizedForm_coeff_homogeneous {d : ℕ} {g : MvPolynomial ι K[X]}
    (hg : g.IsHomogeneous d) (j : ℕ) :
    ((parameterizedForm N g).coeff j).IsHomogeneous d := by
  rw [parameterizedForm,MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff]
  apply IsHomogeneous.sum
  intro m hm
  have hmD := monomial_degree_sum hg hm
  have hconstant : CoeffHomogeneous
      ((g.coeff m).map (MvPolynomial.C (σ:=V) (R:=K))) 0 := by
    intro t
    rw [Polynomial.coeff_map]
    exact isHomogeneous_C _ _
  have hprod : CoeffHomogeneous
      (∏ i ∈ m.support,(genericCoordinate (K:=K) N i)^(m i)) d := by
    have h := coeffHomogeneous_prod m.support
      (fun i => (genericCoordinate (K:=K) N i)^(m i)) (fun i => m i)
      (fun i _ => by
        simpa only [one_mul] using coeffHomogeneous_pow
          (fun j => genericCoordinate_coeff_homogeneous (K:=K) N i j) (m i))
    rwa [hmD] at h
  have h := coeffHomogeneous_mul hconstant hprod j
  simpa only [zero_add,Polynomial.coe_mapRingHom] using h

/-- The actual univariate degree is at most dN+r if the coefficients
of the original homogeneous form have univariate degree at most r. -/
theorem parameterizedForm_natDegree_le {d r : ℕ} {g : MvPolynomial ι K[X]}
    (hg : g.IsHomogeneous d) (hr : ∀ m ∈ g.support, (g.coeff m).natDegree ≤ r) :
    (parameterizedForm N g).natDegree ≤ d*N+r := by
  rw [parameterizedForm,MvPolynomial.eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hmD := monomial_degree_sum hg hm
  have hc : ((g.coeff m).map (MvPolynomial.C (σ:=V) (R:=K))).natDegree ≤ r :=
    Polynomial.natDegree_map_le.trans (hr m hm)
  have hp : (∏ i ∈ m.support,(genericCoordinate (K:=K) N i)^(m i)).natDegree ≤ d*N := by
    calc
      _ ≤ ∑ i ∈ m.support, ((genericCoordinate (K:=K) N i)^(m i)).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ i ∈ m.support, m i * N :=
        Finset.sum_le_sum (fun i _ => Polynomial.natDegree_pow_le_of_le _
          (genericCoordinate_natDegree_le (K:=K) N i))
      _ = d*N := by rw [← Finset.sum_mul,hmD]
  exact Polynomial.natDegree_mul_le.trans (by
    change ((g.coeff m).map (MvPolynomial.C (σ:=V) (R:=K))).natDegree +
      (∏ i ∈ m.support,(genericCoordinate (K:=K) N i)^(m i)).natDegree ≤ _
    omega)

/-- The generic family evaluated at a scalar vector. -/
def evaluatedCoordinate (c : V → K) (i : ι) : K[X] :=
  (genericCoordinate (K:=K) N i).map (MvPolynomial.eval c)

theorem evaluatedCoordinate_coeff (c : V → K) (i : ι) (j : Fin (N+1)) :
    (evaluatedCoordinate N c i).coeff j.val = c (i,j) := by
  rw [evaluatedCoordinate,genericCoordinate,Polynomial.map_sum,Polynomial.finsetSum_coeff]
  simp only [Polynomial.map_monomial,MvPolynomial.eval_X,Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro t _ hne
    have hn : (t:ℕ) ≠ (j:ℕ) := fun hh => hne (Fin.ext hh)
    simp [hn]
  · simp

/-- Parameterization commutes with evaluation of all scalar
coefficients. -/
theorem parameterizedForm_eval (g : MvPolynomial ι K[X]) (c : V → K) :
    (parameterizedForm N g).map (MvPolynomial.eval c) =
      MvPolynomial.eval (evaluatedCoordinate N c) g := by
  have hcomp :
      (Polynomial.mapRingHom (MvPolynomial.eval c)).comp
        (Polynomial.mapRingHom (MvPolynomial.C (σ:=V) (R:=K))) =
      RingHom.id K[X] := by
    rw [Polynomial.mapRingHom_comp]
    have he : (MvPolynomial.eval c).comp (MvPolynomial.C (σ:=V) (R:=K)) = RingHom.id K := by
      ext k; simp
    rw [he]
    ext <;> simp
  change Polynomial.mapRingHom (MvPolynomial.eval c)
    (MvPolynomial.eval₂Hom (Polynomial.mapRingHom (MvPolynomial.C (σ:=V) (R:=K)))
      (genericCoordinate N) g) = _
  rw [MvPolynomial.map_eval₂Hom,hcomp]
  rfl

end TruthMines.Core.FieldTheory.C1
