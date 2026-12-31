module

public import TruthMines.Results.TuranSlice.Statement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace TruthMines.Results.TuranSlice

open SimpleGraph Finset
open scoped Classical

variable {I V : Type} {z : ℕ}

/-- Two prescribed coordinates remove a factor of z squared. The injection
stores two new symbols in those positions and recovers the old ones
from their common fixed values. -/
lemma two_pins [Fintype I] [DecidableEq I] (B : Finset (I → Fin z)) (i j : I) (ne : i ≠ j)
    (pin : ∀ x ∈ B, ∀ y ∈ B, x i = y i ∧ x j = y j) :
    B.card * (z * z) ≤ Fintype.card (I → Fin z) := by
  let pack (u : (I → Fin z) × (Fin z × Fin z)) :=
    Function.update (Function.update u.1 i u.2.1) j u.2.2
  have hinj : Set.InjOn pack ↑(B ×ˢ (univ : Finset (Fin z × Fin z))) := by
    rintro ⟨x,a,b⟩ hx ⟨y,c,d⟩ hy eq
    have aeq := congrFun eq i
    have beq := congrFun eq j
    simp only [pack, Function.update_of_ne ne, Function.update_self] at aeq beq
    have h := pin x (mem_product.mp hx).1 y (mem_product.mp hy).1
    have xy : x = y := by
      funext k
      by_cases ki : k = i
      · exact ki.symm ▸ h.1
      by_cases kj : k = j
      · exact kj.symm ▸ h.2
      have e := congrFun eq k
      simpa only [pack, Function.update_of_ne ki, Function.update_of_ne kj] using e
    exact Prod.ext xy (Prod.ext aeq beq)
  have le := card_le_card_of_injOn (t := univ) _ (fun _ _ => mem_univ _) hinj
  simpa using le

/-- The union bound for bad pair events in a uniform product. -/
lemma avoid_pairs [Fintype I] [DecidableEq I] {Y : Type} (L : Finset Y) (hz : 0 < z)
    (small : L.card < z * z) (B : Y → Finset (I → Fin z))
    (weight : ∀ e ∈ L, (B e).card * (z * z) ≤ Fintype.card (I → Fin z)) :
    ∃ x : I → Fin z, ∀ e ∈ L, x ∉ B e := by
  let M := Fintype.card (I → Fin z)
  have hp : 0 < M := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hz⟩⟩
  have le : (L.biUnion B).card * (z * z) < M * (z * z) := by
    calc
      _ ≤ (∑ e ∈ L, (B e).card) * (z * z) :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ e ∈ L, (B e).card * (z * z) := sum_mul _ _ _
      _ ≤ ∑ _e ∈ L, M := sum_le_sum (fun e he => weight e he)
      _ = L.card * M := sum_const_nat (fun _ _ => rfl)
      _ < _ := by rw [mul_comm M]; exact Nat.mul_lt_mul_of_pos_right small hp
  by_contra! bad
  have cover : (univ : Finset (I → Fin z)) ⊆ L.biUnion B := by
    intro x _
    obtain ⟨e, he, h⟩ := bad x
    exact mem_biUnion.mpr ⟨e, he, h⟩
  have h := card_le_card cover
  rw [card_univ] at h
  exact le.not_ge (Nat.mul_le_mul_right _ h)

def badEdges (G : SimpleGraph V) (S : Finset V) (f : V → I) : Finset (V × V) :=
  (S ×ˢ S).filter (fun e => f e.1 ≠ f e.2 ∧ ¬G.Adj e.1 e.2)

lemma bad_count (G : SimpleGraph V) (S : Finset V) (f : V → I) :
    (badEdges G S f).card = across G S f := by
  simp only [badEdges, card_filter, sum_product, across, mass]

lemma transversal {G : SimpleGraph V} {S : Finset V} {f : V → I} (J : Finset I)
    (C : I → Finset V)
    (good : ∀ i ∈ J, ∀ v ∈ C i, v ∈ S ∧ f v = i)
    (big : ∀ i ∈ J, z ≤ (C i).card) (small : across G S f < z * z) :
    ∃ T ⊆ S, T.card = J.card ∧ G.IsClique (T : Set V) ∧
      ∀ v ∈ T, f v ∈ J ∧ v ∈ C (f v) := by
  have hz : 0 < z := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at small
  have sub : ∀ i : ↥J, ∃ g : Fin z → V, Function.Injective g ∧ ∀ x, g x ∈ C i.val := by
    intro i
    have le : Fintype.card (Fin z) ≤ Fintype.card ↥(C i.val) := by
      simpa using big i i.property
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
    exact ⟨fun x => (e x).val, fun _ _ eq => e.injective (Subtype.ext eq),
      fun _ => (e _).property⟩
  choose g inj mem using sub
  let pick (x : ↥J → Fin z) (i : ↥J) := g i (x i)
  have own (x : ↥J → Fin z) (i : ↥J) : f (pick x i) = i :=
    (good _ i.property _ (mem i _)).2
  let B (e : V × V) := univ.filter (fun x : ↥J → Fin z =>
    (∃ i, pick x i = e.1) ∧ (∃ j, pick x j = e.2))
  have fixed (i : ↥J) (x y : ↥J → Fin z) (e : ∃ k, pick y k = pick x i) :
      y i = x i := by
    obtain ⟨k, eq⟩ := e
    have ki : k = i := Subtype.ext ((own y k).symm.trans
      ((congrArg f eq).trans (own x i)))
    subst k
    exact inj _ eq
  have bound (e : V × V) (he : e ∈ badEdges G S f) :
      (B e).card * (z * z) ≤ Fintype.card (↥J → Fin z) := by
    rcases (B e).eq_empty_or_nonempty with e0 | ⟨x,hx⟩
    · simp [e0]
    obtain ⟨⟨i,hi⟩,j,hj⟩ := (mem_filter.mp hx).2
    have ij : i ≠ j := by
      rintro rfl
      exact (mem_filter.mp he).2.1 (congrArg f (hi.symm.trans hj))
    apply two_pins _ i j ij
    intro u hu v hv
    have pu := (mem_filter.mp hu).2
    have pv := (mem_filter.mp hv).2
    rw [← hi, ← hj] at pu pv
    exact ⟨(fixed i x u pu.1).trans (fixed i x v pv.1).symm,
      (fixed j x u pu.2).trans (fixed j x v pv.2).symm⟩
  obtain ⟨x, hx⟩ := avoid_pairs (badEdges G S f) hz
    (by rw [bad_count]; exact small) B bound
  have place (i : ↥J) : pick x i ∈ S := (good _ i.property _ (mem i _)).1
  refine ⟨univ.image (pick x), ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact place i
  · have injx : Function.Injective (pick x) :=
      fun i j e => Subtype.ext (by rw [← own x i, ← own x j, e])
    rw [card_image_of_injective _ injx, card_univ, Fintype.card_coe]
  · intro v hv w hw ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hw
    by_contra hn
    apply hx (pick x i, pick x j)
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨place i, place j⟩,
        fun e => ne (congrArg (pick x) (Subtype.ext ((own x i).symm.trans
          (e.trans (own x j))))), hn⟩
    · exact mem_filter.mpr ⟨mem_univ _, ⟨i, rfl⟩, j, rfl⟩
  · intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    rw [own]
    exact ⟨i.property, mem _ _⟩

end TruthMines.Results.TuranSlice
