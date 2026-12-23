module

public import TruthMines.OddTrace.Sections
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Products of distinct point ideals on the curve

A polynomial section whose norm is a product of distinct linear factors
cuts out exactly the indicated effective divisor. No restriction to a
smaller open is used when comparing the ideals.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Divisors

open Polynomial Branch
open scoped Function

variable {k ι : Type*} [Field k] [Fintype ι] {g σ : k}

theorem product_dvd (x : ι → k) (hx : Function.Injective x) (p : k[X]) :
    (∏ i, (X-C (x i))) ∣ p ↔ ∀ i, p.eval (x i) = 0 := by
  constructor
  · intro h i
    exact dvd_iff_isRoot.mp ((Finset.dvd_prod_of_mem
      (fun j => X-C (x j)) (Finset.mem_univ i)).trans h)
  · intro h
    exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hx)
      (fun i => dvd_iff_isRoot.mpr (h i))

theorem section_product (x : ι → k) (hx : Function.Injective x)
    (q : k[X]) (J : ι → Ideal (Coord g σ))
    (hc : Pairwise (IsCoprime on J))
    (he : ∀ i f, f ∈ J i ↔ (substY q f).eval (x i) = 0)
    {u : k} (hu : u ≠ 0)
    (h : branch g σ - q^2 = C u * ∏ i, (X-C (x i))) :
    (∏ i, J i) = principal (line g σ q) := by
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (hc.set_pairwise _)]
  ext f
  rw [line_mem,h]
  have hi : IsUnit (C u) := hu.isUnit.map C
  simp only [Ideal.mem_iInf,Finset.mem_univ,forall_const,he]
  rw [← product_dvd x hx]
  constructor
  · intro h₁
    exact (mul_dvd_mul (hi.dvd : C u ∣ 1) (dvd_refl _)).trans (by rwa [one_mul])
  · exact fun h₁ => (dvd_mul_left _ _).trans h₁

def atBranch (g σ : k) : Coord g σ →+* k :=
  Graph.extend (Polynomial.evalRingHom (-(2*σ)))
    (a := branch g σ) (u := 0) (by
      change (0:k)^2 = (branch g σ).eval (-(2*σ))
      simp [branch])

def fixed (g σ : k) := RingHom.ker (atBranch g σ)

theorem atBranch_formula (f : Coord g σ) : atBranch g σ f = f.re.eval (-(2*σ)) := by
  rw [atBranch,Graph.extend_apply]
  simp

theorem fixed_coprime (p : Surface g σ) : IsCoprime (fixed g σ) (ideal p) := by
  have h : Function.Surjective (atBranch g σ) :=
    fun x => ⟨base g σ (C x),by simp [atBranch_formula,base]⟩
  have : (fixed g σ).IsMaximal := RingHom.ker_isMaximal_of_surjective _ h
  have := ideal_maximal p
  apply Ideal.isCoprime_of_isMaximal
  intro e
  have hm : ordinate g σ ∈ fixed g σ := by
    change atBranch g σ _ = 0
    simp [atBranch_formula,ordinate]
  rw [e] at hm
  exact p.nz ((eval_ordinate p).symm.trans hm)

end Divisors

end Twist

end

end TruthMines.OddTrace
