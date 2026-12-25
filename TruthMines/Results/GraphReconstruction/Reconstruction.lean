module

public import TruthMines.Results.GraphReconstruction.Isolation

/-!
# Reconstruction from a small set of distinguishing vertices

The distinguishing set is a hypothesis on one graph. No vertex labels,
distinguished subgraph or images of the set are given in the deck. There
may be arbitrarily many copies of its induced graph.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction

variable {V : Type*} {G H J K : SimpleGraph V} {A B W : Finset V}

/-- Every vertex outside A and B is identifiable among all vertices outside
A by its adjacencies to A. Vertices in B may have repeated signatures. -/
def Distinguishes (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ x ∉ A, x ∉ B → ∀ y ∉ A, signature G A x = signature G A y → x = y

private theorem fixed_outside (hd : Distinguishes G A B)
    {e f : Equiv.Perm V} (he : Anchored G (J.comap e) A) (hf : Anchored G (J.comap f) A)
    (hef : ∀ a ∈ A, e a = f a) {x : V} (hx : x ∉ B) : e x = f x := by
  by_cases ha : x ∈ A
  · exact hef x ha
  have hn : f.symm (e x) ∉ A := by
    intro hy
    apply ha
    have hh := hef _ hy
    rw [Equiv.apply_symm_apply] at hh
    rwa [← e.injective hh]
  have h : x = f.symm (e x) := by
    apply hd x ha hx _ hn
    refine signature_eq_iff.mpr fun a ha' => ?_
    rw [he a ha' x, hf a ha' (f.symm (e x)), comap_adj, comap_adj, hef a ha',
      Equiv.apply_symm_apply]
  exact (f.eq_symm_apply.mp h).symm

/-- Once signatures on B have stabilized, the host and the images on A
determine the whole labelled graph, even if the labelling is not unique. -/
private theorem determined [Fintype V] (hd : Distinguishes G A B)
    (hw : W ⊆ Bᶜ) {e f : Equiv.Perm V}
    (he : Anchored G (J.comap e) A) (hf : Anchored G (J.comap f) A)
    (hef : ∀ a ∈ A, e a = f a)
    (hag : Agree (J.comap e) (J.comap f) (B ∪ W))
    (hst : ∀ x ∈ B, ∀ y ∈ B, signature (J.comap f) W x = signature (J.comap f) W y →
        ∀ z ∉ B, (J.comap f).Adj z x ↔ (J.comap f).Adj z y) :
    J.comap e = J.comap f := by
  have hfix := fun {x : V} (hx : x ∉ B) => fixed_outside hd he hf hef hx
  have ho (z : V) (hz : z ∉ B) (x : V) : J.Adj (e z) (e x) ↔ J.Adj (f z) (f x) := by
    rw [hfix hz]
    by_cases hx : x ∈ B
    · let y := f.symm (e x)
      have hy : f y = e x := f.apply_symm_apply _
      have hyb : y ∈ B := by
        by_contra hn
        have hxy := e.injective ((hfix hn).trans hy)
        exact hn (hxy.symm ▸ hx)
      have hsig : signature (J.comap f) W y = signature (J.comap f) W x := by
        refine signature_eq_iff.mpr fun w hmem => ?_
        rw [comap_adj, hy, ← hfix (mem_compl.mp (hw hmem))]
        exact hag w (mem_union_right _ hmem) x (mem_union_left _ hx)
      have h := hst y hyb x hx hsig z hz
      rwa [comap_adj, hy, comap_adj] at h
    · rw [hfix hx]
  apply SimpleGraph.ext
  funext x y
  apply propext
  by_cases hx : x ∈ B
  · by_cases hy : y ∈ B
    · exact hag x (mem_union_left _ hx) y (mem_union_left _ hy)
    · rw [SimpleGraph.adj_comm, (J.comap f).adj_comm]
      exact ho y hy x
  · exact ho x hx y

private def host (G H : SimpleGraph V) (c : Bool) : SimpleGraph V := if c then H else G

private def Candidate (G H : SimpleGraph V) (A : Finset V) (K : SimpleGraph V) : Prop :=
  Anchored G K A ∧ ∃ c : Bool, ∃ e : Equiv.Perm V, K = (host G H c).comap e

variable [Fintype V]

private theorem candidate_bound (hd : Distinguishes G A B) (hw : W ⊆ Bᶜ)
    {T : Finset (SimpleGraph V)} (hc : ∀ K ∈ T, Candidate G H A K)
    (hag : ∀ K ∈ T, ∀ L ∈ T, Agree K L (B ∪ W))
    (hst : ∀ K ∈ T, ∀ x ∈ B, ∀ y ∈ B, signature K W x = signature K W y →
        ∀ z ∉ B, K.Adj z x ↔ K.Adj z y) :
    T.card ≤ 2 * Fintype.card V ^ A.card := by
  choose c e he using fun K : T => (hc K K.property).2
  let code : T → Bool × (A → V) := fun K => (c K, fun a => e K a)
  have hi : Function.Injective code := by
    intro K L h
    have hside : c K = c L := congrArg Prod.fst h
    have heq : ∀ a ∈ A, e K a = e L a := fun a ha =>
      congrFun (congrArg Prod.snd h) ⟨a, ha⟩
    have hk := (hc K K.property).1
    have hl := (hc L L.property).1
    have he' := hag K K.property L L.property
    have hs := hst L L.property
    apply Subtype.ext
    rw [he K, hside] at hk he' ⊢
    rw [he L] at hl he' hs ⊢
    exact determined hd hw hk hl heq he' hs
  simpa using Fintype.card_le_of_injective code hi

private theorem isolate_candidate (H : SimpleGraph V) (hd : Distinguishes G A B) :
    ∃ K : SimpleGraph V, ∃ D : Finset V,
      Candidate G H A K ∧ A ⊆ D ∧ B ⊆ D ∧
      D.card ≤ A.card + 2 * B.card + 2 * (2 + A.card * bits (Fintype.card V)) ∧
      ∀ J : SimpleGraph V, Candidate G H A J → Agree K J D → J = K := by
  let T := univ.filter (Candidate G H A)
  have ht (K : SimpleGraph V) : K ∈ T ↔ Candidate G H A K := by simp [T]
  have hT : T.Nonempty := by
    refine ⟨G, (ht _).mpr ⟨fun _ _ _ => Iff.rfl, false, Equiv.refl _, ?_⟩⟩
    rfl
  obtain ⟨L, hl, W, hw, hwcard, hs⟩ := stabilize T hT B
  let R := T.filter (fun K => Agree L K (B ∪ W))
  have hr : R.Nonempty := ⟨L, mem_filter.mpr ⟨hl, Agree.refl _ _⟩⟩
  have hb : R.card ≤ 2 * Fintype.card V ^ A.card := by
    apply candidate_bound (H := H) hd hw
    · exact fun K hk => (ht _).mp (mem_filter.mp hk).1
    · exact fun K hk J hj => (mem_filter.mp hk).2.symm.trans (mem_filter.mp hj).2
    · exact fun K hk => hs K (mem_filter.mp hk).1 (mem_filter.mp hk).2
  have hp : R.card < 2 ^ (2 + A.card * bits (Fintype.card V)) := by
    rw [pow_add, Nat.mul_comm A.card, pow_mul]
    apply lt_of_le_of_lt hb
    exact Nat.mul_lt_mul_of_lt_of_le (by decide)
      (Nat.pow_le_pow_left (le_two_pow_bits _) _) (by positivity)
  obtain ⟨K, hk, U, hu, hi⟩ := isolate _ _ hr hp
  obtain ⟨hkt, hak⟩ := mem_filter.mp hk
  let D := A ∪ (B ∪ W) ∪ U
  have had : A ⊆ D := fun _ h => mem_union_left _ (mem_union_left _ h)
  have hbw : B ∪ W ⊆ D := fun _ h => mem_union_left _ (mem_union_right _ h)
  have hud : U ⊆ D := fun _ h => mem_union_right _ h
  refine ⟨K, D, (ht _).mp hkt, had, fun _ h => hbw (mem_union_left _ h), ?_, ?_⟩
  · have := card_union_le B W
    have := card_union_le A (B ∪ W)
    have := card_union_le (A ∪ (B ∪ W)) U
    unfold D
    omega
  · intro J hJ hag
    exact hi J (mem_filter.mpr ⟨(ht _).mpr hJ, hak.trans (hag.mono hbw)⟩) (hag.mono hud)

theorem Matched.iso_of_distinguishes (hm : Matched G H) (hd : Distinguishes G A B)
    (hsize : 256 * (B.card + A.card * bits (Fintype.card V) + 2) ≤ Fintype.card V) :
    Nonempty (G ≃g H) := by
  obtain ⟨K, D, ⟨ha, c, e, he⟩, had, hbd, hcard, hu⟩ := isolate_candidate H hd
  have hs : Separates K A Dᶜ := by
    intro x hx y hy heq
    have hnx := mem_compl.mp hx
    have hny := mem_compl.mp hy
    refine hd x (mt (@had x) hnx) (mt (@hbd x) hnx) y (mt (@had y) hny)
      (signature_eq_iff.mpr fun a ha' => ?_)
    exact (ha a ha' x).trans ((heq a ha').trans (ha a ha' y).symm)
  have hsmall : 12 * (1 + A.card * bits (Fintype.card V) + 5 * D.card) ≤ Dᶜ.card := by
    have := Nat.le_mul_of_pos_right A.card (bits_pos (Fintype.card V))
    rw [card_compl]
    omega
  have hext := hm.extends_iff had hs hsmall
  have hone : Extends K (host G H c) A D := by
    refine ⟨e, ?_, ?_⟩ <;> rw [← he]
    · exact Agree.refl _ _
    · exact fun _ _ _ => Iff.rfl
  have hboth : Extends K G A D ∧ Extends K H A D := by
    cases c
    · exact ⟨hone, hext.mp hone⟩
    · exact ⟨hext.mpr hone, hone⟩
  have hiso (b : Bool) (hb : Extends K (host G H b) A D) : Nonempty (K ≃g host G H b) := by
    obtain ⟨f, hf, haf⟩ := hb
    have hcan : Candidate G H A ((host G H b).comap f) :=
      ⟨fun x hx y => (ha x hx y).trans (haf x hx y), b, f, rfl⟩
    rw [← hu _ hcan hf]
    exact ⟨SimpleGraph.Iso.comap f _⟩
  obtain ⟨i⟩ := hiso false hboth.1
  obtain ⟨j⟩ := hiso true hboth.2
  exact ⟨i.symm.trans j⟩

/-- A small set of vertices distinguishing all but a small fraction of
vertices suffices for reconstruction from the ordinary vertex deck. -/
theorem reconstructible_of_distinguishes (hd : Distinguishes G A B)
    (hsize : 256 * (B.card + A.card * bits (Fintype.card V) + 2) ≤ Fintype.card V) :
    Reconstructible G := by
  intro U _ H h
  obtain ⟨e, hm⟩ := h.matched
  obtain ⟨i⟩ := hm.iso_of_distinguishes hd hsize
  exact ⟨i.trans (SimpleGraph.Iso.comap e H)⟩

end TruthMines.Results.GraphReconstruction
