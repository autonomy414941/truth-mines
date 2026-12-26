module

public import TruthMines.Results.DeligneEulerSums.Constants
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.LoopD.Qual
public import TruthMines.Core.NumberTheory.Transcendence.Shared.DenseNF

/-!
# Specializations preserving algebraic coefficients

Choose the number field after the finitely many coefficients of a
putative relation have been specified. The graph of paired evaluations
then includes the diagonal copy of this whole number field. Passage
to its absolute Galois group costs at most a positive power of each
element of the original Galois group.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence MixedTate.Hoffman.Arithmetic
open IntermediateField MvPolynomial

variable {K : IntermediateField ℚ ℂ}

theorem parameter_field (T : Finset qbar) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ Complex.I ∈ K ∧ ∀ z ∈ T, (z : ℂ) ∈ K := by
  classical
  let S : Finset ℂ := insert Complex.I (T.image fun z : qbar => (z:ℂ))
  have hi : ∀ x ∈ (S : Set ℂ), IsIntegral ℚ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact integral_I
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact (mem_algebraicClosure_iff.mp z.property).isIntegral
  have := finiteDimensional_adjoin hi
  refine ⟨IntermediateField.adjoin ℚ (S : Set ℂ), NumberField.of_module_finite ℚ _,
    IntermediateField.subset_adjoin _ _ (Finset.mem_insert_self ..), ?_⟩
  intro z hz
  exact IntermediateField.subset_adjoin _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz))

theorem fixes_power (K : IntermediateField ℚ ℂ) [NumberField K] (s : GQ) :
    ∃ n : ℕ, 0 < n ∧ s ^ n ∈ GK K := by
  obtain ⟨n, hn, -, he⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := GK K)) s
  exact ⟨n,hn,he⟩

/-- The arithmetic subgroup fixes both the roots of 2-power order
and the specified number field. -/
def stabilizer {A : Series₂} {F : IntermediateField ℚ ℂ} {flag : Bool}
    (r : MixedTate.Hoffman.Actor A ↥(GK F) flag) (K : IntermediateField ℚ ℂ) :
    Subgroup (GK F) where
  carrier := { s | r.χ s = 1 ∧ s.val ∈ GK K }
  one_mem' := ⟨map_one _, (GK K).one_mem⟩
  mul_mem' {s t} hs ht := ⟨by rw [map_mul,hs.1,ht.1,mul_one], (GK K).mul_mem hs.2 ht.2⟩
  inv_mem' {s} hs := by
    have e := congrArg r.χ (inv_mul_cancel s)
    rw [map_mul,hs.1,mul_one,map_one] at e
    exact ⟨e,(GK K).inv_mem hs.2⟩

theorem graph_over {ι : Type} (x y : ι → ℂ)
    (h : ∀ p : MvPolynomial ι K, aeval x p = 0 → aeval y p = 0) :
    ∃ G : Graph, (∀ i, G.edge (x i) (y i)) ∧ ∀ z : K, G.edge z.val z.val := by
  let S := ((aeval (R := K) x).prod (aeval y)).range
  let G : Graph := {
    edge a b := (a,b) ∈ S
    rat q := by simpa using S.algebraMap_mem (q : K)
    add ha hb := S.add_mem ha hb
    mul ha hb := S.mul_mem ha hb
    eq_zero := by
      rintro b ⟨p,hp⟩
      have e : (aeval x p, aeval y p) = (0,b) := hp
      exact (congrArg Prod.snd e).symm.trans (h p (congrArg Prod.fst e))
  }
  refine ⟨G, fun i => ?_, fun z => S.algebraMap_mem z⟩
  exact ⟨MvPolynomial.X i, Prod.ext (aeval_X _ _) (aeval_X _ _)⟩

end TruthMines.Results.DeligneEulerSums
