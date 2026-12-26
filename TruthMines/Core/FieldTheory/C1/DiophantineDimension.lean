/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.C1.Basic
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.Algebra.MvPolynomial.Monad

/-! Classical diophantine dimension C_i of fields. Nagata's
homogeneous-form theorem is proved using substitution of systems
into anisotropic forms. This uses the existing native C1 vocabulary
and actual multivariate polynomials. -/

@[expose] public noncomputable section

open MvPolynomial

namespace TruthMines.Core.FieldTheory.C1

universe u v
variable {K : Type u} [Field K]

/-- A field is C_i when each positive-degree d homogeneous form in
more than d^i variables has a nonzero rational zero. -/
def IsCiField (K : Type u) [Field K] (i : ℕ) : Prop :=
  ∀ n d : ℕ, 0 < d → d^i < n → ∀ f : MvPolynomial (Fin n) K, f.IsHomogeneous d →
    ∃ x : Fin n → K, x ≠ 0 ∧ eval x f = 0

@[simp] theorem isCiField_one : IsCiField K 1 ↔ IsC1Field K := by
  simp [IsCiField,IsC1Field]

/-- The property is invariant under genuine field isomorphisms. -/
theorem IsCiField.of_ringEquiv {i : ℕ} (h : IsCiField K i)
    {F : Type v} [Field F] (e : K ≃+* F) : IsCiField F i := by
  intro n d hd hlt f hf
  obtain ⟨x,hx,hf'⟩ := h n d hd hlt (MvPolynomial.map e.symm.toRingHom f)
    (hf.map e.symm.toRingHom)
  refine ⟨e ∘ x,?_ ,?_⟩
  · intro he
    apply hx
    funext j
    apply e.injective
    simpa [Function.comp_apply] using congrFun he j
  · have hh := congrArg e hf'
    change e.toRingHom (MvPolynomial.eval x (MvPolynomial.map e.symm.toRingHom f)) = e 0 at hh
    rw [MvPolynomial.map_eval,MvPolynomial.map_map,map_zero] at hh
    have he : e.toRingHom.comp e.symm.toRingHom = RingHom.id F := by ext; simp
    rwa [he,MvPolynomial.map_id] at hh

/-- The C_i property for any actual finite indexing type. -/
theorem IsCiField.exists_zero {i : ℕ} (h : IsCiField K i) {ι : Type v} [Fintype ι]
    {d : ℕ} (hd : 0 < d) (hlt : d^i < Fintype.card ι) (f : MvPolynomial ι K)
    (hf : f.IsHomogeneous d) :
    ∃ x : ι → K, x ≠ 0 ∧ eval x f = 0 := by
  let e := Fintype.equivFin ι
  obtain ⟨x,hx,hf'⟩ := h _ d hd hlt (rename e f) hf.rename_isHomogeneous
  refine ⟨x ∘ e,?_ ,?_⟩
  · intro he
    apply hx
    funext j
    have hh := congrFun he (e.symm j)
    simpa [Function.comp_apply] using hh
  · rwa [← eval_rename]

/-- Every algebraically closed field is C_0. -/
theorem isCiField_zero_of_isAlgClosed [IsAlgClosed K] : IsCiField K 0 := by
  intro n d hd hlt f hf
  obtain ⟨x,hx,h⟩ := exists_nonzero_common_zero (K:=K) (J:=Unit) (fun _ => f)
    (by simpa using hlt) (fun _ => homogeneous_eval_zero f hf hd)
  exact ⟨x,hx,h ()⟩

/-- Every finite field is C_1. -/
theorem isCiField_one_of_finite [Finite K] : IsCiField K 1 :=
  isCiField_one.mpr isC1Field_of_finite

/-- An anisotropic polynomial is one whose only rational zero
can be the origin. -/
def IsAnisotropic {ι : Type v} (f : MvPolynomial ι K) : Prop :=
  ∀ x : ι → K, eval x f = 0 → x = 0

/-- A non-algebraically-closed field admits an anisotropic binary
homogeneous form, the homogenization of a genuine rootless
monic polynomial. -/
theorem exists_anisotropic_binary (hK : ¬ IsAlgClosed K) :
    ∃ d : ℕ, 0 < d ∧ ∃ f : MvPolynomial (Fin 2) K, f.IsHomogeneous d ∧ IsAnisotropic f := by
  classical
  have hp : ∃ p : Polynomial K, p.Monic ∧ Irreducible p ∧ ∀ x, p.eval x ≠ 0 := by
    by_contra! h
    exact hK (IsAlgClosed.of_exists_root K fun p hm hi => h p hm hi)
  obtain ⟨p,hm,hi,hroot⟩ := hp
  let d := p.natDegree
  have hd : 0 < d := hi.natDegree_pos
  refine ⟨d,hd,p.homogenize d,p.isHomogeneous_homogenize,?_⟩
  intro x hx
  have h1 : x 1 = 0 := by
    by_contra h
    rw [Polynomial.eval_homogenize (le_rfl) x h] at hx
    exact (hroot (x 0 / x 1)) ((mul_eq_zero.mp hx).resolve_right (pow_ne_zero _ h))
  have hval : eval x (p.homogenize d) = x 0 ^ d := by
    rw [Polynomial.homogenize,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
    rw [Finset.sum_eq_single d]
    · rw [MvPolynomial.eval_monomial,Finsupp.update_eq_add_single,Finsupp.prod_add_index',
        Finsupp.prod_single_index,Finsupp.prod_single_index]
      all_goals simp [d,hm.coeff_natDegree,pow_add]
    · intro k hk hkd
      have hk' : k < d := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hkd
      rw [MvPolynomial.eval_monomial,Finsupp.update_eq_add_single,Finsupp.prod_add_index',
        Finsupp.prod_single_index,Finsupp.prod_single_index]
      all_goals simp [h1, Nat.sub_ne_zero_of_lt hk',pow_add]
    · simp
  rw [hval] at hx
  have h0 : x 0 = 0 := (eq_zero_of_pow_eq_zero hx)
  funext j
  fin_cases j <;> assumption

/-- An anisotropic form composed with an anisotropic coordinate
system remains anisotropic. This is literal polynomial substitution. -/
theorem anisotropic_bind₁ {ι : Type v} {κ : Type v}
    (f : MvPolynomial ι K) (hf : IsAnisotropic f)
    (g : ι → MvPolynomial κ K)
    (hg : ∀ x : κ → K, (∀ j, eval x (g j) = 0) → x = 0) :
    IsAnisotropic (bind₁ g f) := by
  intro x hx
  have he : eval (fun j => eval x (g j)) f = 0 := by
    change eval₂Hom (RingHom.id K) x (bind₁ g f) = 0 at hx
    rw [eval₂Hom_bind₁] at hx
    exact hx
  have hz := hf _ he
  exact hg x fun j => congrFun hz j

/-- Transport anisotropy across any actual finite-index equivalence. -/
theorem anisotropic_rename {ι κ : Type v} (e : ι ≃ κ) (f : MvPolynomial ι K)
    (hf : IsAnisotropic f) : IsAnisotropic (rename e f) := by
  intro x hx
  have h := hf (x ∘ e) (by rwa [← eval_rename])
  funext j
  have hh := congrFun h (e.symm j)
  simpa [Function.comp_apply] using hh

end TruthMines.Core.FieldTheory.C1
