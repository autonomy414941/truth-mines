import TruthMines.SliceBoundary.Generators
import Mathlib.FieldTheory.KummerPolynomial

/-! Independent p-th roots over a field not finitely generated over its p-th powers. -/

open IntermediateField Module Polynomial TruthMines.SliceBoundary

namespace TruthMines.CubicStrength

variable {K E : Type} [Field K] [Field E] [Algebra K E] {p : ℕ} [Fact p.Prime]

theorem root_degree [CharP E p] (L : IntermediateField K E) (x : K) (u : E)
    (hu : u^p = algebraMap K E x) (h : u ∉ L) :
    finrank L L⟮u⟯ = p := by
  let c := algebraMap K L x
  have hc : u^p = algebraMap L E c := hu.trans (IsScalarTower.algebraMap_apply K L E x)
  have hn (y : L) : y^p ≠ c := by
    intro hy
    have he : u = algebraMap L E y := (frobenius E p).injective (by
      simp only [frobenius_def, hc, ← map_pow, hy])
    exact h (he.symm ▸ y.property)
  have he : (aeval u) (X^p - C c) = 0 := by simp [hc]
  have hm := monic_X_pow_sub_C c (Fact.out : p.Prime).ne_zero
  have hint : IsIntegral L u := ⟨_, hm, he⟩
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic
    (X_pow_sub_C_irreducible_of_prime Fact.out hn) he hm, natDegree_X_pow_sub_C]

theorem independent_roots [CharP E p] [IsAlgClosed E]
    (h : ¬ ∃ b : List K, Generates p b) (n : ℕ) :
    ∃ t : Fin n → E, (∀ i, ∃ a : K, t i ^ p = algebraMap K E a) ∧
      finrank K (adjoin K (Set.range t)) = p^n := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    simp
  | succ n ih =>
    obtain ⟨t,ht,hd⟩ := ih
    choose b hb using ht
    let L := adjoin K (Set.range t)
    have hn : ¬ Generates p (List.ofFn b) := fun hg => h ⟨_,hg⟩
    unfold Generates at hn
    push Not at hn
    obtain ⟨F,hs,hb',x,hx⟩ := hn
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K E x) (Fact.out : p.Prime).pos
    have hout : u ∉ L := by
      intro hmem
      let S := F.map (algebraMap K E)
      have hp (v : E) (hv : v ∈ L) : v ^ p ∈ S := by
        change frobenius E p v ∈ S
        induction hv using IntermediateField.adjoin_induction with
        | mem y hy =>
          obtain ⟨i,rfl⟩ := hy
          exact ⟨b i, hb' _ (List.mem_ofFn.mpr ⟨i,rfl⟩), (hb i).symm⟩
        | algebraMap a => exact ⟨a^p,hs a,map_pow _ _ _⟩
        | add _ _ _ _ ha hc => rw [map_add]; exact S.add_mem ha hc
        | mul _ _ _ _ ha hc => rw [map_mul]; exact S.mul_mem ha hc
        | inv _ _ ha => rw [map_inv₀]; exact S.inv_mem ha
      obtain ⟨a,ha,he⟩ := hp u hmem
      exact hx ((algebraMap K E).injective (he.trans hu) ▸ ha)
    refine ⟨Fin.cons u t, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨x,hu⟩
      | succ i => exact ⟨b i,by simp [hb]⟩
    · have he : adjoin K (Set.range (Fin.cons u t : Fin (n+1) → E)) =
          (L⟮u⟯).restrictScalars K := by
        rw [Fin.range_cons, ← Set.singleton_union, adjoin_union, restrictScalars_adjoin_eq_sup,
          sup_comm]
      rw [he, pow_succ]
      change finrank K L⟮u⟯ = _
      rw [← finrank_mul_finrank K L L⟮u⟯, root_degree L x u hu hout, hd]

end TruthMines.CubicStrength
