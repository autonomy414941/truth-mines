/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.C1.NagataSystems
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Nagata (1957), Theorem 2a in transcendence degree zero:
a C_i field remains C_i in every algebraic extension. The finite
case is the genuine coordinate decomposition of a homogeneous
form along the basis of the extension, followed by the system
theorem; the arbitrary algebraic case descends finitely many
coefficients. -/

@[expose] public noncomputable section
open MvPolynomial

namespace TruthMines.Core.FieldTheory.C1

universe u v w
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
variable {κ : Type w} [Fintype κ] [DecidableEq κ] {ι : Type w}

/-- The jth actual coordinate polynomial of a form over a finite
field extension with a chosen basis. -/
def coordinatePolynomial (b : Module.Basis κ K L) (j : κ) (f : MvPolynomial ι L) :
    MvPolynomial ι K :=
  ∑ m ∈ f.support, monomial m (b.equivFun (f.coeff m) j)

theorem coordinatePolynomial_homogeneous (b : Module.Basis κ K L) (j : κ)
    {f : MvPolynomial ι L} {d : ℕ} (hf : f.IsHomogeneous d) :
    (coordinatePolynomial b j f).IsHomogeneous d := by
  classical
  apply IsHomogeneous.sum
  intro m hm
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_weight_one]
  exact hf (mem_support_iff.mp hm)

theorem coordinatePolynomial_eval (b : Module.Basis κ K L) (j : κ)
    (f : MvPolynomial ι L) (x : ι → K) :
    eval x (coordinatePolynomial b j f) = b.equivFun (eval (algebraMap K L ∘ x) f) j := by
  classical
  have he : MvPolynomial.eval (algebraMap K L ∘ x) f =
      ∑ m ∈ f.support,(∏ i ∈ m.support,x i^m i) • f.coeff m := by
    rw [← MvPolynomial.eval₂_id,MvPolynomial.eval₂_eq]
    apply Finset.sum_congr rfl
    intro m _
    simp [Algebra.smul_def,map_prod,map_pow,mul_comm]
  rw [he,map_sum,coordinatePolynomial,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro m _
  simp [MvPolynomial.eval_monomial,Finsupp.prod,map_smul,mul_comm]

/-- The system theorem gives the finite-algebraic-extension
stability of all C_i properties, without separability. -/
theorem IsCiField.finiteExtension {i : ℕ} (hK : IsCiField K i) [FiniteDimensional K L] :
    IsCiField L i := by
  classical
  intro n d hd hn f hf
  let m := Module.finrank K L
  let b := Module.finBasis K L
  let V := Fin n × Fin m
  let y (j : Fin n) : MvPolynomial V L := ∑ a : Fin m, C (b a) * X (j,a)
  let q := bind₁ y f
  have hyh (j : Fin n) : (y j).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro a _
    exact isHomogeneous_C_mul_X _ _
  have hq : q.IsHomogeneous d := by
    simpa only [one_mul,MvPolynomial.aeval_eq_bind₁] using hf.aeval y hyh
  have hcard : Fintype.card (Fin m)*d^i < Fintype.card V := by
    simp only [V,Fintype.card_fin,Fintype.card_prod]
    rw [Nat.mul_comm n m]
    exact Nat.mul_lt_mul_of_pos_left hn Module.finrank_pos
  obtain ⟨c,hc,hcz⟩ := hK.exists_common_zero_finite hd hcard
    (fun j : Fin m => coordinatePolynomial b j q)
    (fun j => coordinatePolynomial_homogeneous b j hq)
  have hqz : eval (algebraMap K L ∘ c) q = 0 := by
    apply b.equivFun.injective
    funext j
    rw [← coordinatePolynomial_eval,map_zero,Pi.zero_apply]
    exact hcz j
  let z (j : Fin n) : L := b.equivFun.symm (fun a => c (j,a))
  have hy (j : Fin n) : eval (algebraMap K L ∘ c) (y j) = z j := by
    simp [y,z,Module.Basis.equivFun_symm_apply,Algebra.smul_def,mul_comm]
    rfl
  refine ⟨z,?_ ,?_⟩
  · intro hz
    apply hc
    funext p
    have he := congrArg b.equivFun (congrFun hz p.1)
    change b.equivFun (b.equivFun.symm (fun j => c (p.1,j))) = b.equivFun 0 at he
    rw [LinearEquiv.apply_symm_apply,map_zero] at he
    exact congrFun he p.2
  · change eval₂Hom (RingHom.id L) (algebraMap K L ∘ c) (bind₁ y f) = 0 at hqz
    rw [eval₂Hom_bind₁] at hqz
    change eval (fun j => eval (algebraMap K L ∘ c) (y j)) f = 0 at hqz
    have he : (fun j => eval (algebraMap K L ∘ c) (y j)) = z := funext hy
    rwa [he] at hqz

/-- All algebraic extensions, not just finite extensions, preserve C_i,
since a form has only finitely many actual coefficients. -/
theorem IsCiField.algebraicExtension {i : ℕ} (hK : IsCiField K i)
    [Algebra.IsAlgebraic K L] : IsCiField L i := by
  classical
  intro n d hd hn f hf
  let S := IntermediateField.adjoin K (f.coeffs : Set L)
  letI : Finite (f.coeffs : Set L) := Finite.of_fintype _
  letI : FiniteDimensional K S := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hS : IsCiField S i := hK.finiteExtension
  have he : f ∈ Set.range (MvPolynomial.map (algebraMap S L)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro z hz
    exact ⟨⟨z,IntermediateField.subset_adjoin K _ hz⟩,rfl⟩
  obtain ⟨g,hg⟩ := he
  have hgh : g.IsHomogeneous d := by
    intro m hm
    apply hf
    rw [← hg, MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ (algebraMap S L).injective).2 hm
  obtain ⟨x,hx,hxz⟩ := hS n d hd hn g hgh
  refine ⟨algebraMap S L ∘ x,?_ ,?_⟩
  · intro hh
    apply hx
    funext j
    apply (algebraMap S L).injective
    simpa using congrFun hh j
  · have hh := congrArg (algebraMap S L) hxz
    rw [MvPolynomial.map_eval,hg,map_zero] at hh
    exact hh

end TruthMines.Core.FieldTheory.C1
