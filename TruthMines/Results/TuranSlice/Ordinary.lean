module

public import TruthMines.Results.TuranSlice.Scales

@[expose] public section

noncomputable section

namespace TruthMines.Results.TuranSlice

open SimpleGraph Finset
open scoped Classical

variable {V I : Type} {G : SimpleGraph V} {S U : Finset V} {r a b t z c : ℕ} {f : V → I}

lemma enough_after [DecidableEq V] (S T : Finset V) (h : z + T.card ≤ S.card) :
    z ≤ (S \ T).card := by
  have sub : S ⊆ (S \ T) ∪ T := by
    intro v hv
    by_cases m : v ∈ T
    · exact mem_union_right _ m
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,m⟩)
  have k := (card_le_card sub).trans (card_union_le _ _)
  omega

lemma extend_size [Fintype V] (free : G.CliqueFree (r + 1))
    (cq : G.IsClique (U : Set V)) (J : Finset I) (C : I → Finset V)
    (good : ∀ i ∈ J, ∀ v ∈ C i, v ∈ S ∧ f v = i)
    (join : ∀ i ∈ J, ∀ v ∈ C i, ∀ x ∈ U, G.Adj x v)
    (big : ∀ i ∈ J, z ≤ (C i).card) (small : across G S f < z * z) :
    U.card + J.card ≤ r := by
  obtain ⟨T, _, sz, clique, nice⟩ := transversal J C good big small
  have cross : ∀ x ∈ U, ∀ y ∈ T, G.Adj x y := fun x hx y hy =>
    join _ (nice y hy).1 _ (nice y hy).2 _ hx
  have h := good_iff.mpr free _ (subset_univ _) (together cq clique cross)
  rw [card_union_of_disjoint (apart cross), sz] at h
  exact h

lemma holes_mono (G : SimpleGraph V) (f : V → I) (x : V) (h : S ⊆ U) :
    holes G S f x ⊆ holes G U f x := by
  intro y hy
  obtain ⟨h1,h2⟩ := in_holes.mp hy
  exact in_holes.mpr ⟨h h1,h2⟩

lemma across_mono (G : SimpleGraph V) (f : V → I) (h : S ⊆ U) :
    across G S f ≤ across G U f := by
  rw [across_sum, across_sum]
  exact (sum_le_sum (fun v _ => card_le_card (holes_mono G f v h))).trans
    (sum_le_sum_of_subset h)

lemma avoiding {x y : V} (hy : y ∈ S) (ne : f x ≠ f y)
    (out : y ∉ holes G S f x) : G.Adj x y :=
  by_contra fun no => out (in_holes.mpr ⟨hy,ne,no⟩)

variable [Fintype V] {f : V → Fin r}

lemma low_card (w : Witness G f a t z) (h : Usable G a t z c b) (i : Fin r) :
    a ≤ (cell (low G a b) f i).card + b := by
  have co : cell univ f i ⊆ cell (low G a b) f i ∪ high G a b := by
    intro v hv
    by_cases e : v ∈ low G a b
    · exact mem_union_left _ (in_cell.mpr ⟨e, (in_cell.mp hv).2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, e⟩)
  have le := (card_le_card co).trans (card_union_le _ _)
  have lo := (w.part i).1
  have sl := h.1
  omega

lemma low_defects (w : Witness G f a t z) (h : Usable G a t z c b)
    (v : V) (hv : v ∈ low G a b) : (holes G univ f v).card ≤ 3 * b := by
  have eq := row_univ G f v
  have lo := (w.part (f v)).1
  have le := in_low.mp hv
  have u := w.width_lt v
  have sl := h.1
  omega

lemma ordinary_independent (w : Witness G f a t z) (h : Usable G a t z c b)
    (gap : 4*t < z*z) (free : G.CliqueFree (r+1)) :
    ∀ u ∈ low G a b, ∀ v ∈ low G a b, f u = f v → ¬G.Adj u v := by
  intro x hx y hy eq edge
  let J := univ.erase (f x)
  let F := holes G univ f x ∪ holes G univ f y
  let C := fun i => cell univ f i \ F
  have cq : G.IsClique (↑({x,y} : Finset V) : Set V) := by
    rw [coe_insert, coe_singleton]
    exact (show G.IsClique ({y} : Set V) by simp).insert
      fun v hv _ => (show v = y from hv).symm ▸ edge
  have source : ∀ i ∈ J, ∀ v ∈ C i, v ∈ univ ∧ f v = i :=
    fun _ _ _ hv => in_cell.mp (mem_sdiff.mp hv).1
  have adj : ∀ i ∈ J, ∀ v ∈ C i, ∀ u ∈ ({x,y} : Finset V), G.Adj u v := by
    intro i hi v hv u hu
    have ne : f x ≠ f v := by rw [(source _ hi _ hv).2]; exact (mem_erase.mp hi).1.symm
    have out := (mem_sdiff.mp hv).2
    rcases mem_insert.mp hu with e|e
    · subst u
      exact avoiding (mem_univ _) ne (fun p => out (mem_union_left _ p))
    · have eu := mem_singleton.mp e
      subst u
      exact avoiding (mem_univ _) (eq ▸ ne) (fun p => out (mem_union_right _ p))
  have size : ∀ i ∈ J, z ≤ (C i).card := by
    intro i _
    apply enough_after
    have cost : F.card ≤ 3*b + 3*b :=
      (card_union_le _ _).trans (Nat.add_le_add (low_defects w h x hx) (low_defects w h y hy))
    have lo := (w.part i).1
    have s := h.1
    have s' := h.2.1
    omega
  have le := extend_size free cq J C source adj size (w.cost.trans_lt gap)
  have pos := (f x).isLt
  simp only [card_pair edge.ne, J, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin] at le
  omega

end TruthMines.Results.TuranSlice
