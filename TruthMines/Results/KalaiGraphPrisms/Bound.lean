module

public import TruthMines.Results.KalaiGraphPrisms.Assignment
public import TruthMines.Results.KalaiGraphPrisms.Exposure
public import TruthMines.Results.KalaiGraphPrisms.Hull

/-!
# Kalai's face bound for graph prisms

The ambient dimension is the number of vertices plus one. The base contains
zero and all the coordinate unit vectors, and the two heights are distinct.
The input to the face construction is a ternary assignment on the vertices
and one additional ternary choice.
-/

@[expose] public section

namespace TruthMines.Results.KalaiGraphPrisms

variable {V : Type*}

private def input (q : Option Bool × (V → Option Bool)) : Option Bool × Set V × Set V :=
  (q.1, {i | q.2 i = some true}, {i | q.2 i = some false})

private theorem input_injective : Function.Injective (input (V := V)) := by
  rintro ⟨m,f⟩ ⟨n,g⟩ he
  simp only [input, Prod.mk.injEq] at he
  refine Prod.ext he.1 (funext fun i => ?_)
  have ht := Set.ext_iff.mp he.2.1 i
  have hf := Set.ext_iff.mp he.2.2 i
  change f i = g i
  change (f i = some true ↔ g i = some true) at ht
  change (f i = some false ↔ g i = some false) at hf
  generalize f i = a at ht hf ⊢
  generalize g i = b at ht hf ⊢
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> simp_all

variable [Fintype V] (G : SimpleGraph V)

/-- Kalai's conjectured minimum for the twisted prism over the fractional
stable-set polytope of an arbitrary finite simple graph. -/
theorem kalai_fractionalStable_proof :
    3 ^ (Fintype.card V + 1) ≤ (faces (twistedPrism (fractionalStable G))).ncard := by
  classical
  have build (q : Option Bool × (V → Option Bool)) :
      ∃ F ∈ faces (twistedPrism (fractionalStable G)), ∃ l : Label V,
        l.Valid G ∧ l.RealizedBy G F ∧ Assignment.read G l = input q := by
    have hd : Disjoint (input q).2.1 (input q).2.2 := by
      refine Set.disjoint_left.mpr ?_
      intro i hi hj
      change q.2 i = some true at hi
      change q.2 i = some false at hj
      exact Bool.noConfusion (Option.some.inj (hi.symm.trans hj))
    obtain ⟨l,hv,hr⟩ := Assignment.exists_label G q.1 hd
    obtain ⟨F,hF,h⟩ := hv.realization
    exact ⟨F,hF,l,hv,h,hr⟩
  choose f hf using build
  have hinj : Function.Injective f := by
    intro q r he
    obtain ⟨_,l,hv,h,hr⟩ := hf q
    obtain ⟨_,k,hv',h',hr'⟩ := hf r
    rw [he] at h
    exact input_injective (hr.symm.trans ((congrArg (Assignment.read G)
      (Label.eq_of_realizedBy hv hv' h h')).trans hr'))
  have h := Set.ncard_le_ncard_of_injOn (s := Set.univ) f (fun q _ => (hf q).1)
    hinj.injOn (faces_finite G)
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_option, Fintype.card_bool, pow_succ, Nat.mul_comm] using h

/-- For bipartite graphs this gives the face bound for the Hansen polytope. -/
theorem kalai_hansen_bipartite_proof (hG : G.IsBipartite) :
    3 ^ (Fintype.card V + 1) ≤ (faces (hansen G)).ncard := by
  rw [hansen, stableSetPolytope_eq_fractionalStable hG]
  exact kalai_fractionalStable_proof G

end TruthMines.Results.KalaiGraphPrisms
