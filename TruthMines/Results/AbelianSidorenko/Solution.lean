module

public import TruthMines.Results.AbelianSidorenko.Statement
import TruthMines.Results.AbelianSidorenko.Sampling
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Proofs for the abelian Cayley counterexample to Sidorenko's inequality
-/

open OAI.SidorenkoCounterexample AbelianSidorenko Finset
noncomputable section

namespace TruthMines.Results.AbelianSidorenko

/-- There is a finite abelian group and a symmetric subset excluding zero
whose simple Cayley graph violates the Sidorenko bound. The sum counts all
maps from the incidence graph, allowing repeated vertex labels. -/
public theorem exists_abelian_cayley_counterexample : Claim.exists_abelian_cayley_counterexample := by
  classical
  obtain ⟨A, hA, fA, w, hw, hs, hm, ht⟩ := exists_abelian_counterexample
  let L : ℝ := 1 + ∑ x, w x
  have hL : 0 < L := by unfold L; rw [hm]; positivity
  let f (x : A) := L⁻¹ * w x
  have h0 (x : A) : 0 ≤ f x := mul_nonneg (inv_nonneg.mpr hL.le) (hw x)
  have h1 (x : A) : f x ≤ 1 := by
    rw [show f x = L⁻¹ * w x from rfl, inv_mul_le_iff₀ hL, mul_one]
    exact (single_le_sum (f := w) (fun i _ => hw i) (mem_univ x)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hgap : density f < (uniformMean f)^66 := by
    have hu : uniformMean w = 1 := (div_eq_one_iff_eq (by positivity)).mpr hm
    have hd : density w < 1 := by
      rw [density_eq, div_lt_iff₀ (by positivity), one_mul]
      exact ht
    have he : density f = (L⁻¹)^66 * density w := by
      unfold density f
      simp only [prod_mul_distrib, prod_const, card_univ,
        show Fintype.card ActCorner = 66 by decide, uniformMean_mul]
    rw [he, show uniformMean f = L⁻¹ * uniformMean w from uniformMean_mul _ _, hu, mul_one]
    exact mul_lt_of_lt_one_right (by positivity) hd
  obtain ⟨H, hH, fH, dH, S, hz, hsym, h⟩ := rounding f h0 h1 (fun x => by simp [f,hs]) hgap
  refine ⟨H,hH,fH,dH,S,hz,hsym,?_⟩
  rw [density_eq, div_lt_iff₀ (by positivity), mul_comm] at h
  exact h


private lemma edges {V : Type} [Fintype V] (C : SimpleGraph V) [DecidableRel C.Adj] :
    2 * Nat.card C.edgeSet = ∑ x, C.degree x := by
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    C.sum_degrees_eq_twice_card_edges]

private abbrev decideIncidence : DecidableRel H.Adj := by
  intro u v
  cases u <;> cases v <;> simp only [H, incidence] <;> infer_instance

private lemma pattern_size : Nat.card H.edgeSet = 66 := by
  let _ := decideIncidence
  have he := edges H
  have hs : ∑ x, H.degree x = 132 := by
    simp_rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter]
    decide +kernel
  omega

variable {G : Type} [AddCommGroup G] [Fintype G] {S : Finset G} {C : SimpleGraph G}

private lemma regular_density (ha : ∀ x y, C.Adj x y ↔ x-y ∈ S) :
    edgeDensity C = (S.card : ℝ) / Fintype.card G := by
  classical
  have hd (x : G) : C.degree x = S.card := by
    let e : C.neighborSet x ≃ S :=
      { toFun := fun y => ⟨x - y.val, (ha _ _).mp y.property⟩
        invFun := fun z => ⟨x - z.val, (ha _ _).mpr (by simp)⟩
        left_inv := fun y => Subtype.ext (sub_sub_cancel _ _)
        right_inv := fun z => Subtype.ext (sub_sub_cancel _ _) }
    rw [← C.card_neighborSet_eq_degree, Fintype.card_congr e, Fintype.card_coe]
  have h := edges C
  simp only [hd, sum_const, card_univ, smul_eq_mul] at h
  have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
  unfold edgeDensity
  rw [Nat.card_eq_fintype_card (α := G), ← Nat.cast_ofNat (R := ℝ) (n := 2),
    ← Nat.cast_mul, h, Nat.cast_mul]
  field_simp

private lemma count_density [DecidableEq G] (ha : ∀ x y, C.Adj x y ↔ x-y ∈ S) :
    homDensity H C = density (fun x => if x ∈ S then 1 else 0) := by
  classical
  let e := Equiv.sumArrowEquivProdArrow (Fin 13) (Fin 22) G
  let P (f : PatternVertex → G) := ∀ u v, H.Adj u v → C.Adj (f u) (f v)
  have he (f : PatternVertex → G) : P f ↔ ∀ k, obs (e f) k ∈ S := by
    constructor
    · exact fun h k => (ha _ _).mp (h (.inl (cornerPoint k)) (.inr k.1)
        (faceVertex_mem k.1 k.2))
    · intro h
      have hi (i : Fin 13) (j : Fin 22) (hij : i ∈ faces j) :
          C.Adj (f (.inl i)) (f (.inr j)) := by
        obtain ⟨a, rfl⟩ := faceVertex_surj _ _ hij
        exact (ha _ _).mpr (h (j,a))
      rintro (i|j) (i'|j') h'
      · exact False.elim h'
      · exact hi _ _ h'
      · exact (hi _ _ h').symm
      · exact False.elim h'
  rw [density, ← uniformMean_equiv e]
  have hc : homDensity H C = uniformMean (fun f => if P f then 1 else 0) := by
    rw [uniformMean_indicator]
    simp only [homDensity, homCount, P, Nat.card_eq_fintype_card, Fintype.card_fun, Nat.cast_pow]
  rw [hc]
  exact uniformMean_congr fun f => by simp only [Function.comp_apply, Fintype.prod_boole, he]

/-- A simple Cayley graph over a finite abelian group with strictly fewer
homomorphisms from the bipartite graph H than the Sidorenko bound.
The two summands of `PatternVertex` give the bipartition. By definition
`incidence` is false on pairs from the same summand. -/
public theorem exists_simple_graph : Claim.exists_simple_graph := by
  obtain ⟨A,hA,fA,dA,S,hz,hs,h⟩ := exists_abelian_cayley_counterexample
  let C : SimpleGraph A :=
    { Adj := fun x y => x-y ∈ S
      symm := ⟨fun x y hxy => by simpa using (hs (x-y)).mpr hxy⟩
      loopless := ⟨fun x => by simpa using hz⟩ }
  have ha (x y : A) : C.Adj x y ↔ x-y ∈ S := Iff.rfl
  refine ⟨A,hA,fA,S,C,hz,hs,ha,?_⟩
  rw [count_density ha, density_eq, regular_density ha, pattern_size,
    div_lt_iff₀ (by positivity), mul_comm]
  exact h

end TruthMines.Results.AbelianSidorenko
