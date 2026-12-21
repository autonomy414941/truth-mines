import TruthMines.AbelianSidorenko.Sampling
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
Translate the explicit count into homomorphism density with the graph
and normalizations of family 161. In particular the exponent below is the
actual number of edges of the pattern.
-/

open OAI.SidorenkoCounterexample Finset
noncomputable section
namespace AbelianSidorenko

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
theorem exists_simple_graph :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (S : Finset G) (C : SimpleGraph G),
      0 ∉ S ∧ (∀ x, -x ∈ S ↔ x ∈ S) ∧ (∀ x y, C.Adj x y ↔ x-y ∈ S) ∧
      homDensity H C < (edgeDensity C) ^ Nat.card H.edgeSet := by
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

end AbelianSidorenko
