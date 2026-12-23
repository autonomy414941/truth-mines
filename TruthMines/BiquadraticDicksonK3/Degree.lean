module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Fixed
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Degree bounds for two rational generators

Keep the ring map explicit, since several different maps have the
same domain and codomain. Count distinct endomorphisms for the lower
bound, and adjoin the two generators consecutively for the upper
bound.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial IntermediateField
open scoped IntermediateField

variable {K L M : Type*} [Field K] [Field L] [Field M]

def fieldDegree (i : K →+* L) : ℕ :=
  let _ := i.toAlgebra
  Module.finrank K L

theorem fieldDegree_mul (i : K →+* L) (j : L →+* M) :
    fieldDegree i * fieldDegree j = fieldDegree (j.comp i) := by
  let _ := i.toAlgebra
  let _ := j.toAlgebra
  let _ := (j.comp i).toAlgebra
  let _ : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  exact Module.finrank_mul_finrank K L M

theorem fieldDegree_algebraMap [Algebra K L] :
    fieldDegree (algebraMap K L) = Module.finrank K L := by
  have e : (algebraMap K L).toAlgebra = ‹Algebra K L› := by
    apply Algebra.algebra_ext
    intro x
    rfl
  unfold fieldDegree
  rw [e]

theorem fieldDegree_root (f : K[X]) [Fact (Irreducible f)] :
    fieldDegree (AdjoinRoot.of f) = f.natDegree := by
  rw [← AdjoinRoot.algebraMap_eq, fieldDegree_algebraMap]
  rw [(AdjoinRoot.powerBasis (Fact.out (p := Irreducible f)).ne_zero).finrank,
    AdjoinRoot.powerBasis_dim]

theorem card_le_fieldDegree {A : Type*} (i : K →+* L) (h : 0 < fieldDegree i)
    (f : A → L →+* L) (fixes : ∀ a k, f a (i k) = i k) (inj : Function.Injective f) :
    Nat.card A ≤ fieldDegree i := by
  let _ := i.toAlgebra
  let _ : Module.Finite K L := Module.finite_of_finrank_pos h
  let g (a : A) : L →ₐ[K] L := ⟨f a, fixes a⟩
  have hinj : Function.Injective g := by
    intro a b he
    exact inj (congrArg AlgHom.toRingHom he)
  exact (Nat.card_le_card_of_injective g hinj).trans (card_algHom_le_finrank K L L)

/-- A nonzero polynomial equation of degree at most `n`. -/
def Bound (i : K →+* L) (x : L) (n : ℕ) : Prop :=
  ∃ f : K[X], f ≠ 0 ∧ f.natDegree ≤ n ∧ f.eval₂ i x = 0

theorem Bound.power {i : K →+* L} {x : L} {n : ℕ} (hn : 0 < n) {a : K}
    (he : x ^ n = i a) : Bound i x n :=
  ⟨X ^ n - C a, (monic_X_pow_sub_C _ hn.ne').ne_zero, natDegree_X_pow_sub_C.le,
    by rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, he, sub_self]⟩

private theorem bound_simple [Algebra K L] {x : L} {n : ℕ}
    (h : Bound (algebraMap K L) x n) :
    0 < Module.finrank K K⟮x⟯ ∧ Module.finrank K K⟮x⟯ ≤ n := by
  obtain ⟨f, hf, hn, e⟩ := h
  rw [← aeval_def] at e
  have hx : IsAlgebraic K x := ⟨f, hf, e⟩
  let _ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  refine ⟨Module.finrank_pos, ?_⟩
  rw [IntermediateField.adjoin.finrank hx.isIntegral]
  exact (natDegree_le_of_dvd (minpoly.dvd K x e) hf).trans hn

theorem fieldDegree_bound (i : K →+* L) (x y : L) (n m : ℕ)
    (hx : Bound i x n)
    (hy : ∀ S : Subfield L, (∀ k, i k ∈ S) → x ∈ S → Bound S.subtype y m)
    (gen : ∀ S : Subfield L, (∀ k, i k ∈ S) → x ∈ S → y ∈ S → ∀ u, u ∈ S) :
    0 < fieldDegree i ∧ fieldDegree i ≤ n * m := by
  let _ := i.toAlgebra
  let A := K⟮x⟯
  have ha : x ∈ A := mem_adjoin_simple_self K x
  have hA := bound_simple (K := K) hx
  have hy' : Bound (algebraMap A L) y m := hy A.toSubfield A.algebraMap_mem ha
  have hB := bound_simple hy'
  have top : A⟮y⟯ = ⊤ := by
    apply top_unique
    intro u _
    exact gen A⟮y⟯.toSubfield (fun k => A⟮y⟯.algebraMap_mem (algebraMap K A k))
      (A⟮y⟯.algebraMap_mem (⟨x, ha⟩ : A)) (mem_adjoin_simple_self A y) u
  rw [top, IntermediateField.finrank_top'] at hB
  change 0 < Module.finrank K L ∧ Module.finrank K L ≤ n * m
  rw [← Module.finrank_mul_finrank K A L]
  exact ⟨Nat.mul_pos hA.1 hB.1, Nat.mul_le_mul hA.2 hB.2⟩


end TruthMines.BiquadraticDicksonK3
