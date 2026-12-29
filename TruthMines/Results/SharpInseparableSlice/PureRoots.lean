/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpInseparableSlice.PureBasis
import Mathlib.Tactic

/-! The actual field of p-power roots inside an algebraic closure,
with its full restricted monomial basis. -/

@[expose] public section
namespace TruthMines.Results.SharpInseparableSlice.PureRoots

open Finset Module PureBasis
open scoped Classical

noncomputable section

variable {K E : Type} [Field K] [Field E] [Algebra K E] {p : ℕ}
  [Fact p.Prime] [CharP K p] [CharP E p]

def rootField (K E : Type) [Field K] [Field E] [Algebra K E]
    (p : ℕ) [Fact p.Prime] [CharP K p] [CharP E p] (e : ℕ) :
    IntermediateField K E :=
  ((algebraMap K E).fieldRange.comap (iterateFrobenius E p e)).toIntermediateField
    (fun x => ⟨x^(p^e),by rw [iterateFrobenius_def,map_pow]⟩)

theorem mem_rootField {e : ℕ} {x : E} :
    x ∈ rootField K E p e ↔ ∃ a : K, x^(p^e)=algebraMap K E a := by
  change (∃ a : K, algebraMap K E a=iterateFrobenius E p e x) ↔ _
  simp [iterateFrobenius_def,eq_comm]

theorem rootField_mono {e f : ℕ} (h : e ≤ f) :
    rootField K E p e ≤ rootField K E p f := by
  intro x hx
  obtain ⟨a,ha⟩ := mem_rootField.mp hx
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  refine mem_rootField.mpr ⟨a^(p^k),?_⟩
  rw [pow_add,pow_mul,ha,map_pow]

/-- Test a linear combination of the root monomials by Frobenius,
obtaining precisely the coefficient expansion over the ground field. -/
theorem root_monomial_eval {r e : ℕ} (a : Fin r→ K)
    (u : Fin r→ rootField K E p e)
    (hu : ∀ i, ((u i : rootField K E p e) : E)^(p^e)=algebraMap K E (a i))
    (c : (Fin r→ Fin (p^e))→ K) :
    (iterateFrobenius E p e) ((∑ m, c m • monomial u m : rootField K E p e) : E) =
      algebraMap K E (expansion a c) := by
  let f : rootField K E p e →+* E :=
    (iterateFrobenius E p e).comp (rootField K E p e).val.toRingHom
  change f (∑ m, c m • monomial u m) = _
  simp only [map_sum]
  unfold expansion
  rw [map_sum]
  apply sum_congr rfl
  intro m _
  rw [Algebra.smul_def,map_mul]
  have hc : f (algebraMap K (rootField K E p e) (c m)) =
      algebraMap K E (c m ^ p^e) := by
    simp [f,iterateFrobenius_def,map_pow]
  have hm : f (monomial u m)=algebraMap K E (monomial a m) := by
    unfold monomial
    simp only [map_prod,map_pow]
    exact prod_congr rfl (fun i _ => by
      change ((iterateFrobenius E p e) (u i : E)) ^ (m i).val =
        (algebraMap K E (a i)) ^ (m i).val
      rw [iterateFrobenius_def,hu])
  rw [hc,hm,map_mul]

/-- In the actual q-root field the q-restricted monomials in roots of
the p-basis are a basis, not merely a spanning family. -/
theorem root_basis [IsAlgClosed E] {r : ℕ} (a : Fin r→ K)
    (ha : Function.Bijective (expansion (q:=p) a)) (e : ℕ) :
    ∃ (u : Fin r→ rootField K E p e) (b : Basis (Fin r→ Fin (p^e)) K (rootField K E p e)),
      (∀ i, ((u i : rootField K E p e) : E)^(p^e)=algebraMap K E (a i)) ∧
      ∀ m, b m=monomial u m := by
  let q := p^e
  have hq : 0<q := pow_pos (Fact.out : p.Prime).pos _
  choose v hv using fun i => IsAlgClosed.exists_pow_nat_eq (algebraMap K E (a i)) hq
  let R := rootField K E p e
  let u (i : Fin r) : R := ⟨v i,mem_rootField.mpr ⟨a i,hv i⟩⟩
  have hu (i : Fin r) : ((u i : R) : E)^q=algebraMap K E (a i) := hv i
  have hb := expansion_pow a ha e
  let g : (Fin r→ Fin q)→ R := monomial u
  have hli : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]
    intro c hz m
    have he : algebraMap K E (expansion a c)=0 := by
      rw [← root_monomial_eval a u hu c,show (∑ m, c m • monomial u m : R)=0 from hz]
      simp
    have he' : expansion a c=0 := (map_eq_zero_iff _ (algebraMap K E).injective).mp he
    have hzero : expansion a (fun _ : Fin r→ Fin q => (0:K))=0 := by
      simp [expansion,zero_pow hq.ne']
    exact congrFun (hb.1 (he'.trans hzero.symm)) m
  have hsp : ⊤ ≤ Submodule.span K (Set.range g) := by
    intro x _
    obtain ⟨y,hy⟩ := mem_rootField.mp x.prop
    obtain ⟨c,hc⟩ := hb.2 y
    have he : (∑ m, c m • g m)=x := by
      apply Subtype.ext
      apply (iterateFrobenius E p e).injective
      rw [root_monomial_eval a u hu c,hc,iterateFrobenius_def,hy]
    rw [← he]
    exact Submodule.sum_mem _ (fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m,rfl⟩))
  exact ⟨u,Basis.mk hli hsp,hu,fun m => Basis.mk_apply _ _ m⟩

end
end TruthMines.Results.SharpInseparableSlice.PureRoots
