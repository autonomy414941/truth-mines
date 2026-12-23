/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.MinusculePresentation
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Clearing the central integer exponent in the polynomial/Laurent model
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open scoped BigOperators Classical

noncomputable section

def positivePresentationExponents (n : ℕ) : (Fin (n+1) →₀ ℕ) →+ SatakeExponents n where
  toFun a := (fun j => a j.rev.castSucc, a (Fin.last n))
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

theorem positivePresentationExponents_injective (n : ℕ) :
    Function.Injective (positivePresentationExponents n) := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  apply Finsupp.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change (a (Fin.last n) : ℤ) = (b (Fin.last n) : ℤ) at h₂
    exact_mod_cast h₂
  · have hj := congrFun h₁ j.rev
    change a j.rev.rev.castSucc = b j.rev.rev.castSucc at hj
    simpa using hj

theorem positivePresentationExponents_mem_range {n : ℕ} (a : SatakeExponents n)
    (h : 0 ≤ a.2) : a ∈ Set.range (positivePresentationExponents n) := by
  let f : Fin (n+1) → ℕ := Fin.lastCases a.2.toNat (fun i => a.1 i.rev)
  let z : Fin (n+1) →₀ ℕ := Finsupp.equivFunOnFinite.symm f
  have hz (i : Fin (n+1)) : z i = f i := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) i
  refine ⟨z,Prod.ext (funext fun j => ?_) ?_⟩
  · change z j.rev.castSucc = a.1 j
    rw [hz]
    simp [f]
  · change (z (Fin.last n) : ℤ) = a.2
    rw [hz]
    simp [f,Int.toNat_of_nonneg h]

def polynomialToExponents (n : ℕ) : MvPolynomial (Fin (n+1)) ℂ →ₐ[ℂ] SatakeExponentAlgebra n :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (positivePresentationExponents n)

theorem polynomialToExponents_injective (n : ℕ) : Function.Injective (polynomialToExponents n) :=
  AddMonoidAlgebra.mapDomain_injective (positivePresentationExponents_injective n)

def centralExponentMonomial (n : ℕ) (m : ℤ) : SatakeExponentAlgebra n :=
  AddMonoidAlgebra.single (0,m) 1

theorem centralExponentMonomial_add (n : ℕ) (m k : ℤ) :
    centralExponentMonomial n (m+k) = centralExponentMonomial n m * centralExponentMonomial n k := by
  simp only [centralExponentMonomial,AddMonoidAlgebra.single_mul_single,Prod.mk_add_mk,zero_add,one_mul]

theorem centralExponentMonomial_zero (n : ℕ) : centralExponentMonomial n 0 = 1 :=
  rfl

theorem polynomialToExponents_X_last (n : ℕ) :
    polynomialToExponents n (MvPolynomial.X (Fin.last n)) = centralExponentMonomial n 1 := by
  change AddMonoidAlgebra.mapDomain (positivePresentationExponents n)
    (AddMonoidAlgebra.single (Finsupp.single (Fin.last n) 1) 1) = AddMonoidAlgebra.single (0,1) 1
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  apply Prod.ext
  · funext j
    change Finsupp.single (Fin.last n) (1 : ℕ) j.rev.castSucc = 0
    exact Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j.rev)
  · simp [positivePresentationExponents]

theorem polynomialToExponents_X_castSucc {n : ℕ} (i : Fin n) :
    polynomialToExponents n (MvPolynomial.X i.castSucc) =
      AddMonoidAlgebra.single (Pi.single i.rev 1,0) 1 := by
  change AddMonoidAlgebra.mapDomain (positivePresentationExponents n)
    (AddMonoidAlgebra.single (Finsupp.single i.castSucc 1) 1) =
    AddMonoidAlgebra.single (Pi.single i.rev 1,0) 1
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  apply Prod.ext
  · funext j
    change Finsupp.single i.castSucc (1 : ℕ) j.rev.castSucc = (Pi.single i.rev 1 : Fin n → ℕ) j
    by_cases h : j = i.rev
    · subst j
      simp
    · have he : j.rev.castSucc ≠ i.castSucc := by
        intro hh
        apply h
        exact (Fin.rev_rev j).symm.trans (congrArg Fin.rev (Fin.castSucc_injective _ hh))
      rw [Finsupp.single_eq_of_ne he,Pi.single_eq_of_ne h]
  · change (Finsupp.single i.castSucc (1 : ℕ) (Fin.last n) : ℤ) = 0
    rw [Finsupp.single_eq_of_ne (Ne.symm (Fin.castSucc_ne_last i))]
    norm_num

theorem exponentAlgebra_clear {n : ℕ} (f : SatakeExponentAlgebra n) :
    ∃ m : ℕ, ∃ p : MvPolynomial (Fin (n+1)) ℂ,
      polynomialToExponents n p = centralExponentMonomial n (m:ℤ) * f := by
  let m := f.coeff.support.sup (fun a => (-a.2).toNat)
  let g := centralExponentMonomial n (m:ℤ) * f
  have hrange (a) (ha : a ∈ g.coeff.support) : a ∈ Set.range (positivePresentationExponents n) := by
    have hs : g.coeff.support ⊆ f.coeff.support.image (fun b => ((0,(m:ℤ)) : SatakeExponents n) + b) :=
      AddMonoidAlgebra.support_coeff_single_mul_subset f 1 (0,(m:ℤ))
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (hs ha)
    apply positivePresentationExponents_mem_range
    change 0 ≤ (m:ℤ) + b.2
    have hm : (-b.2).toNat ≤ m := Finset.le_sup (f := fun a => (-a.2).toNat) hb
    omega
  exact ⟨m, AddMonoidAlgebra.comapDomain _ (positivePresentationExponents_injective n) g,
    AddMonoidAlgebra.mapDomain_comapDomain hrange _⟩

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
