/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# The actual symmetric Laurent algebra and clearing a common denominator
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open scoped BigOperators Classical

noncomputable section

abbrev LaurentTorus (n : ℕ) := AddMonoidAlgebra ℂ (Fin n → ℤ)

def natTorusExponents (n : ℕ) : (Fin n →₀ ℕ) →+ (Fin n → ℤ) where
  toFun a i := a i
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp

theorem natTorusExponents_injective (n : ℕ) : Function.Injective (natTorusExponents n) := by
  intro a b h
  apply Finsupp.ext
  intro i
  have hi := congrFun h i
  change (a i : ℤ) = (b i : ℤ) at hi
  exact_mod_cast hi

theorem natTorusExponents_mem_range {n : ℕ} {a : Fin n → ℤ} (ha : ∀ i, 0 ≤ a i) :
    a ∈ Set.range (natTorusExponents n) := by
  let e : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (a i).toNat)
  refine ⟨e,funext (fun i => ?_)⟩
  change (e i : ℤ) = a i
  have h : e i = (a i).toNat :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j : Fin n => (a j).toNat)) i
  rw [h,Int.toNat_of_nonneg (ha i)]

def polynomialToLaurent (n : ℕ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] LaurentTorus n :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (natTorusExponents n)

theorem polynomialToLaurent_injective (n : ℕ) : Function.Injective (polynomialToLaurent n) :=
  AddMonoidAlgebra.mapDomain_injective (natTorusExponents_injective n)

theorem exists_polynomialToLaurent {n : ℕ} (f : LaurentTorus n)
    (h : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) :
    ∃ p : MvPolynomial (Fin n) ℂ, polynomialToLaurent n p = f :=
  ⟨AddMonoidAlgebra.comapDomain (natTorusExponents n) (natTorusExponents_injective n) f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun _ hm => natTorusExponents_mem_range (h _ hm)) _⟩

def permuteTorusExponents {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → ℤ) ≃+ (Fin n → ℤ) where
  toFun a i := a (σ.symm i)
  invFun a i := a (σ i)
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp
  map_add' _ _ := rfl

def permuteLaurent {n : ℕ} (σ : Equiv.Perm (Fin n)) : LaurentTorus n ≃ₐ[ℂ] LaurentTorus n :=
  AddMonoidAlgebra.domCongr ℂ ℂ (permuteTorusExponents σ)

def symmetricLaurentSubalgebra (n : ℕ) : Subalgebra ℂ (LaurentTorus n) where
  carrier := { f | ∀ σ, permuteLaurent σ f = f }
  algebraMap_mem' c σ := (permuteLaurent σ).commutes c
  mul_mem' hf hg σ := by rw [map_mul,hf σ,hg σ]
  add_mem' hf hg σ := by rw [map_add,hf σ,hg σ]

abbrev SymmetricLaurent (n : ℕ) := symmetricLaurentSubalgebra n

theorem permuteLaurent_polynomial {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) ℂ) :
    permuteLaurent σ (polynomialToLaurent n f) =
      polynomialToLaurent n (MvPolynomial.rename σ f) := by
  have h : (permuteLaurent σ).toAlgHom.comp (polynomialToLaurent n) =
      (polynomialToLaurent n).comp (MvPolynomial.rename σ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,MvPolynomial.rename_X]
    change permuteLaurent σ (AddMonoidAlgebra.mapDomain (natTorusExponents n)
      (AddMonoidAlgebra.single (Finsupp.single i 1) 1)) =
       AddMonoidAlgebra.mapDomain (natTorusExponents n)
        (AddMonoidAlgebra.single (Finsupp.single (σ i) 1) 1)
    simp only [AddMonoidAlgebra.mapDomain_single,permuteLaurent,AddMonoidAlgebra.domCongr_single]
    congr 1
    funext j
    change ((Finsupp.single i 1 : Fin n →₀ ℕ) (σ.symm j) : ℤ) =
      ((Finsupp.single (σ i) 1 : Fin n →₀ ℕ) j : ℤ)
    have hc : i = σ.symm j ↔ σ i = j := by
      constructor
      · intro h; rw [h,σ.apply_symm_apply]
      · intro h; exact σ.injective (h.trans (σ.apply_symm_apply j).symm)
    simp [Finsupp.single_apply,hc]
  exact congrArg (fun g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] LaurentTorus n => g f) h

theorem polynomialToLaurent_symmetric_iff {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    polynomialToLaurent n f ∈ symmetricLaurentSubalgebra n ↔
      f ∈ MvPolynomial.symmetricSubalgebra (Fin n) ℂ := by
  constructor
  · intro h σ
    apply polynomialToLaurent_injective n
    exact (permuteLaurent_polynomial σ f).symm.trans (h σ)
  · intro h σ
    rw [permuteLaurent_polynomial,h σ]

def symmetricPolynomialToLaurent (n : ℕ) :
    MvPolynomial.symmetricSubalgebra (Fin n) ℂ →ₐ[ℂ] SymmetricLaurent n :=
  ((polynomialToLaurent n).comp (MvPolynomial.symmetricSubalgebra (Fin n) ℂ).val).codRestrict
    (symmetricLaurentSubalgebra n) (fun f => (polynomialToLaurent_symmetric_iff f.val).mpr f.property)

theorem symmetricPolynomialToLaurent_injective (n : ℕ) :
    Function.Injective (symmetricPolynomialToLaurent n) :=
  fun _ _ h => Subtype.ext (polynomialToLaurent_injective n (congrArg Subtype.val h))

def uniformLaurent (n : ℕ) (m : ℤ) : SymmetricLaurent n :=
  ⟨AddMonoidAlgebra.single (fun _ : Fin n => m) 1,fun σ => by
    change permuteLaurent σ (AddMonoidAlgebra.single (fun _ : Fin n => m) 1) =
      AddMonoidAlgebra.single (fun _ : Fin n => m) 1
    rw [permuteLaurent,AddMonoidAlgebra.domCongr_single]
    rfl⟩

theorem uniformLaurent_add (n : ℕ) (m k : ℤ) :
    uniformLaurent n (m+k) = uniformLaurent n m * uniformLaurent n k := by
  apply Subtype.ext
  change AddMonoidAlgebra.single (fun _ : Fin n => m+k) (1:ℂ) =
    AddMonoidAlgebra.single (fun _ : Fin n => m) (1:ℂ) *
    AddMonoidAlgebra.single (fun _ : Fin n => k) (1:ℂ)
  rw [AddMonoidAlgebra.single_mul_single,one_mul]
  rfl

theorem uniformLaurent_zero (n : ℕ) : uniformLaurent n 0 = 1 := by
  apply Subtype.ext
  change AddMonoidAlgebra.single (0 : Fin n → ℤ) (1:ℂ) = 1
  rfl

/-- A symmetric Laurent polynomial becomes a symmetric ordinary polynomial
after multiplying by a sufficiently large power of the product variable. -/
theorem symmetricLaurent_clear {n : ℕ} (f : SymmetricLaurent n) :
    ∃ m : ℕ, ∃ p : MvPolynomial.symmetricSubalgebra (Fin n) ℂ,
      symmetricPolynomialToLaurent n p = uniformLaurent n (m:ℤ) * f := by
  let m := f.val.coeff.support.sup (fun a => Finset.univ.sup (fun i : Fin n => (-a i).toNat))
  let g := uniformLaurent n (m:ℤ) * f
  have hnonneg (a) (ha : a ∈ g.val.coeff.support) (i : Fin n) : 0 ≤ a i := by
    have hs : g.val.coeff.support ⊆
        f.val.coeff.support.image (fun b => (fun _ : Fin n => (m:ℤ)) + b) :=
      AddMonoidAlgebra.support_coeff_single_mul_subset f.val 1 (fun _ => (m:ℤ))
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (hs ha)
    have h₁ : (-b i).toNat ≤ Finset.univ.sup (fun j : Fin n => (-b j).toNat) :=
      Finset.le_sup (f := fun j : Fin n => (-b j).toNat) (Finset.mem_univ i)
    have h₂ : Finset.univ.sup (fun j : Fin n => (-b j).toNat) ≤ m :=
      Finset.le_sup (f := fun a => Finset.univ.sup (fun j : Fin n => (-a j).toNat)) hb
    change 0 ≤ (m:ℤ) + b i
    have hm := h₁.trans h₂
    omega
  obtain ⟨p,hp⟩ := exists_polynomialToLaurent g.val hnonneg
  have hp' : p ∈ MvPolynomial.symmetricSubalgebra (Fin n) ℂ :=
    (polynomialToLaurent_symmetric_iff p).mp (hp.symm ▸ g.property)
  exact ⟨m,⟨p,hp'⟩,Subtype.ext hp⟩

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
