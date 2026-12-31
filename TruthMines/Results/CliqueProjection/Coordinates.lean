module

public import TruthMines.Results.CliqueProjection.Weights

@[expose] public section

noncomputable section

namespace TruthMines.Results.CliqueProjection

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] {h k u b d : ℕ}
  {F : Word h → Word h → SimpleGraph V} {E : V → V → Prop}

/-- Restriction to T is injective on the fiber if all other bits agree. -/
lemma fix_count (S : Finset (Word h)) (x : Word h) (T : Finset (Fin h))
    (hx : ∀ y ∈ S, ∀ i ∉ T, y i = x i) : S.card ≤ 2 ^ T.card := by
  let e : ↥S → (↥T → Bool) := fun y i => y.1 i.1
  have hi : Function.Injective e := by
    intro y z eq
    apply Subtype.ext
    funext i
    by_cases hT : i ∈ T
    · exact congrFun eq ⟨i, hT⟩
    · exact (hx _ y.2 i hT).trans (hx _ z.2 i hT).symm
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective e hi

def near (E : V → V → Prop) (v : V) : Finset V := univ.filter (E v)

def high (E : V → V → Prop) (d : ℕ) : Finset V :=
  univ.filter (fun v => d ≤ (near E v).card)

def signature (E : V → V → Prop) (d : ℕ) (C : Finset V) : Finset V := C ∩ high E d

def rest (E : V → V → Prop) (d : ℕ) (C : Finset V) : Finset V :=
  C \ signature E d C

def lowBits (E : V → V → Prop) (d : ℕ) (C : Finset V)
    (T : V → V → Finset (Fin h)) : Finset (Fin h) :=
  (rest E d C).biUnion (fun v => (near E v).biUnion (T v))

lemma light {C : Finset V} {v : V} (hv : v ∈ rest E d C) :
    (near E v).card < d := by
  have m := mem_sdiff.mp hv
  by_contra! ht
  exact m.2 (mem_inter.mpr ⟨m.1, mem_filter.mpr ⟨mem_univ v, ht⟩⟩)

lemma budget {C : Finset V} (T : V → V → Finset (Fin h))
    (ht : ∀ v w, (T v w).card ≤ b) (hc : C.card = k)
    (hm : (d - 1) * b < u) :
    (lowBits E d C T).card ≤ (u - 1) * (k - (signature E d C).card) := by
  have size : (rest E d C).card = k - (signature E d C).card := by
    have sub : signature E d C ⊆ C := inter_subset_left
    rw [rest, card_sdiff_of_subset sub, hc]
  rw [mul_comm, ← size]
  refine card_biUnion_le_card_mul _ _ _ (fun v hv => ?_)
  refine le_trans (card_biUnion_le_card_mul _ _ b (fun w _ => ht v w)) ?_
  have nv := light hv
  exact le_trans (Nat.mul_le_mul_right _ (show (near E v).card ≤ d - 1 by omega)) (by omega)

/-- With d = 1 there are no first-word positions incident to low vertices.
In that case only the dependence on the first word matters. -/
def Format (F : Word h → Word h → SimpleGraph V) (E : V → V → Prop)
    (d : ℕ) (T : V → V → Finset (Fin h)) : Prop :=
  ∀ v w, E v w → d ≠ 1 → ∀ x y z, (F x y).Adj v w →
    ((F z y).Adj v w ↔ ∀ i ∈ T v w, z i = x i)

omit [Fintype V] in
lemma choose_format (hcu : d = 1 ∨ Cubes F E b) :
    ∃ T : V → V → Finset (Fin h), (∀ v w, (T v w).card ≤ b) ∧ Format F E d T := by
  have t : ∀ v w : V, ∃ S : Finset (Fin h), S.card ≤ b ∧
      (E v w → d ≠ 1 → ∀ x y z, (F x y).Adj v w →
        ((F z y).Adj v w ↔ ∀ i ∈ S, z i = x i)) := by
    intro v w
    by_cases he : E v w
    · rcases hcu with hd|hu
      · exact ⟨∅, by simp, fun _ hne => (hne hd).elim⟩
      · obtain ⟨S, hs, ho⟩ := hu v w he
        exact ⟨S, hs, fun _ _ => ho⟩
    · exact ⟨∅, by simp, fun h' => (he h').elim⟩
  choose T ht hT using t
  exact ⟨T, ht, hT⟩

end TruthMines.Results.CliqueProjection
