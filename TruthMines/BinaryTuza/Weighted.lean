module

public import TruthMines.BinaryTuza.Integral

/-!
# An integral 8/3 bound for weighted binary geometries without a Fano restriction

See K. Nomoto and J. van der Pol, *Tuza's Conjecture for Binary Geometries*,
SIAM J. Discrete Math. 38 (2024), [arXiv:2112.06385](https://arxiv.org/abs/2112.06385),
Conjecture 2, Theorem 3 and §2.4. The packing variables below are natural
numbers. For the cover a subset suffices, since any positive multiplicity
in an integral cover can be replaced by one.

The theorem applies to all nonnegative integer weights, including zero.
The choice of two scores, the parallel-copy exchanges and the cut argument
are explained in the accompanying README.
-/

@[expose] public section

namespace TruthMines.BinaryTuza

open Finset Geometry

variable {n : ℕ} (E : Finset (Point n)) (w : Point n → ℕ)

/-- A triangle is a three-element zero-sum subset. -/
def Triangle (t : Finset (Point n)) : Prop :=
  t ⊆ E ∧ t.card = 3 ∧ ∑ x ∈ t, x = 0

/-- An integral packing. The multiplicity of each triangle is unrestricted
except for the capacity constraints at its three points. -/
def WeightedPacking (m : Finset (Point n) → ℕ) : Prop :=
  (∀ t, m t ≠ 0 → Triangle E t) ∧
  ∀ x ∈ E, (∑ t : Finset (Point n) with x ∈ t, m t) ≤ w x

def HittingSet (C : Finset (Point n)) : Prop :=
  C ⊆ E ∧ ∀ t, Triangle E t → ¬ Disjoint t C

/-- Maximum cardinality of a multiset of triangles with point capacities `w`. -/
noncomputable def nu : ℕ :=
  sSup {k | ∃ m, WeightedPacking E w m ∧ k = ∑ t, m t}

/-- Minimum total weight of a set meeting every triangle. -/
noncomputable def tau : ℕ :=
  sInf {k | ∃ C, HittingSet E C ∧ k = ∑ x ∈ C, w x}

private lemma packing_bound :
    BddAbove {k | ∃ m, WeightedPacking E w m ∧ k = ∑ t, m t} := by
  refine ⟨∑ _ : Finset (Point n), ∑ x ∈ E, w x, ?_⟩
  rintro k ⟨m, hm, rfl⟩
  refine sum_le_sum fun t _ => ?_
  by_cases hn : m t = 0
  · rw [hn]; exact Nat.zero_le _
  obtain ⟨ht, hc, -⟩ := hm.1 t hn
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < t.card by omega)
  have he : m t ≤ ∑ u : Finset (Point n) with x ∈ u, m u :=
    single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ t, hx⟩)
  exact (he.trans (hm.2 _ (ht hx))).trans (single_le_sum (fun _ _ => Nat.zero_le _) (ht hx))

/-- Each unit of capacity has its own index. -/
private abbrev Copies := (x : E) × Fin (w x.val)

private def label (i : Copies E w) : Point n := i.1.val

private lemma copies_card (x : Point n) (hx : x ∈ E) :
    (univ.filter fun i => label E w i = x).card = w x := by
  symm
  conv_lhs => rw [← card_fin (w x)]
  refine card_bij (fun i _ => (⟨⟨x, hx⟩, i⟩ : Copies E w)) (fun _ _ =>
    mem_filter.mpr ⟨mem_univ _, rfl⟩) ?_ ?_
  · intro i _ j _ he
    exact eq_of_heq (Sigma.mk.inj he).2
  · rintro ⟨⟨y, hy⟩, i⟩ hi
    have he : y = x := (mem_filter.mp hi).2
    subst y
    exact ⟨i, mem_univ _, rfl⟩

private def expand (h0 : 0 ∉ E) (h : FanoFree (E : Set (Point n))) :
    Geometry n (Copies E w) where
  col := label E w
  nz i he := h0 (he ▸ i.1.property)
  free := by
    have sub : Set.range (label E w) ⊆ (E : Set (Point n)) := by
      rintro _ ⟨i, rfl⟩
      exact i.1.property
    intro a ha b hb c hc hab hac hbc habc
    exact h a (sub ha) b (sub hb) c (sub hc) (sub hab) (sub hac) (sub hbc) (sub habc)

variable {E w} {h0 : 0 ∉ E} {h : FanoFree (E : Set (Point n))}

private lemma project_triangle {t : Finset (Copies E w)} (ht : (expand E w h0 h).Line t) :
    Triangle E (t.image (label E w)) := by
  obtain ⟨i, j, k, ht, rfl⟩ := ht
  have he : label E w i + label E w j = label E w k := ht
  have hij : label E w i ≠ label E w j := ht.neCol
  have hik : label E w i ≠ label E w k := ht.flip.neCol
  have hjk : label E w j ≠ label E w k := ht.rot.neCol
  rw [image_insert, image_insert, image_singleton]
  refine ⟨?_, card_eq_three.mpr ⟨_, _, _, hij, hik, hjk, rfl⟩, ?_⟩
  · exact insert_subset_iff.mpr ⟨i.1.property, insert_subset_iff.mpr
      ⟨j.1.property, singleton_subset_iff.mpr k.1.property⟩⟩
  · rw [sum_insert (by simp [hij, hik]), sum_pair hjk, ← add_assoc, he, twice_eq_zero]

/-- Count how many of the disjoint index triples project to each triangle. -/
private lemma project_packing {P : Finset (Finset (Copies E w))}
    (hp : (expand E w h0 h).Packing P) :
    ∃ m, WeightedPacking E w m ∧ (∑ t, m t) = P.card := by
  let f := fun t : Finset (Copies E w) => t.image (label E w)
  let m := fun t => (P.filter fun u => f u = t).card
  refine ⟨m, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨u, hu0⟩ := card_pos.mp (Nat.pos_of_ne_zero ht)
    obtain ⟨hu, rfl⟩ := mem_filter.mp hu0
    exact project_triangle (hp.1 _ hu)
  · intro x hx
    let r := fun t : Finset (Copies E w) => t.filter (fun i => label E w i = x)
    let S := P.filter (fun t => x ∈ f t)
    have hd : (S : Set (Finset (Copies E w))).PairwiseDisjoint r := by
      intro t ht u hu ne
      exact (hp.2 (mem_filter.mp ht).1 (mem_filter.mp hu).1 ne).mono
        (filter_subset ..) (filter_subset ..)
    have hs : S.card ≤ (S.biUnion r).card := by
      rw [card_biUnion hd]
      have hle : (∑ _ ∈ S, 1) ≤ ∑ t ∈ S, (r t).card := by
        refine sum_le_sum fun t ht => card_pos.mpr ?_
        obtain ⟨i, hi, he⟩ := mem_image.mp (mem_filter.mp ht).2
        exact ⟨i, mem_filter.mpr ⟨hi, he⟩⟩
      simpa using hle
    have sub : S.biUnion r ⊆ univ.filter (fun i => label E w i = x) :=
      biUnion_subset.mpr fun _ _ => filter_subset_filter _ (subset_univ _)
    have he : (∑ t : Finset (Point n) with x ∈ t, m t) = S.card := by
      unfold m
      rw [sum_card_fiberwise_eq_card_filter]
      simp [S]
    rw [he, ← copies_card E w x hx]
    exact hs.trans (card_le_card sub)
  · exact (card_eq_sum_card_fiberwise (s := P) (t := univ) (f := f)
      (fun _ _ => mem_univ _)).symm

/-- Project only the points all of whose copies were paid. If a triangle
survived there would be a choice of three unpaid indices forming a line. -/
private lemma project_cover {D : Finset (Copies E w)} (hd : (expand E w h0 h).Covers D) :
    ∃ C, HittingSet E C ∧ (∑ x ∈ C, w x) ≤ D.card := by
  let C := E.filter (fun x => ∀ i, label E w i = x → i ∈ D)
  refine ⟨C, ⟨filter_subset .., ?_⟩, ?_⟩
  · rintro t ⟨hs, hc, hsum⟩ hdis
    have unpaid (x : Point n) (hx : x ∈ t) : ∃ i, label E w i = x ∧ i ∉ D := by
      by_contra! hcon
      exact disjoint_left.mp hdis hx (mem_filter.mpr ⟨hs hx, hcon⟩)
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hc
    obtain ⟨i, hi, hi'⟩ := unpaid x (by simp)
    obtain ⟨j, hj, hj'⟩ := unpaid y (by simp)
    obtain ⟨k, hk, hk'⟩ := unpaid z (by simp)
    rw [sum_insert (by simp [hxy, hxz]), sum_pair hyz, ← add_assoc] at hsum
    have ht : (expand E w h0 h).Triple i j k := by
      change label E w i + label E w j = label E w k
      rw [hi, hj, hk]
      exact add_right_cancel (hsum.trans (twice_eq_zero z).symm)
    exact hd _ ht.line (by simp [disjoint_insert_left, hi', hj', hk'])
  · have he : ∀ x ∈ C, w x = (D.filter fun i => label E w i = x).card := by
      intro x hx
      obtain ⟨hx, hD⟩ := mem_filter.mp hx
      rw [← copies_card E w x hx]
      apply congrArg Finset.card
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun he => ⟨hD i he, he⟩, And.right⟩
    rw [sum_congr rfl he, sum_card_fiberwise_eq_card_filter]
    exact card_filter_le ..

/-- For every finite Fano-restriction-free binary geometry and every choice
of nonnegative integral weights, the integral triangle transversal number
is at most eight thirds of the integral triangle packing number. -/
theorem weighted_tuza (E : Finset (Point n)) (w : Point n → ℕ) (h0 : 0 ∉ E)
    (h : FanoFree (E : Set (Point n))) : 3 * tau E w ≤ 8 * nu E w := by
  obtain ⟨P, D, hp, hd, hk⟩ := (expand E w h0 h).integral
  obtain ⟨m, hm, he⟩ := project_packing hp
  obtain ⟨C, hc, hcost⟩ := project_cover hd
  have ht : tau E w ≤ ∑ x ∈ C, w x := Nat.sInf_le ⟨C, hc, rfl⟩
  have hn : P.card ≤ nu E w := le_csSup (packing_bound E w) ⟨m, hm, he.symm⟩
  omega

end TruthMines.BinaryTuza
