module

public import TruthMines.Results.GraphReconstruction.Placements

/-!
# Isolating a labelled graph

We work with a finite family of possible labellings. Agreement on a small
induced graph will force the exceptional vertices with equal signatures on
a test set to have equal neighbourhoods outside the exceptional set. After
this preliminary step we can isolate one candidate with few binary tests.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction

variable {V : Type*} {K J L : SimpleGraph V} {D E : Finset V}

theorem Agree.refl (K : SimpleGraph V) (D : Finset V) : Agree K K D :=
  fun _ _ _ _ => Iff.rfl

theorem Agree.symm (h : Agree K J D) : Agree J K D :=
  fun _ hx _ hy => (h _ hx _ hy).symm

theorem Agree.trans (h : Agree K J D) (h' : Agree J L D) : Agree K L D :=
  fun _ hx _ hy => (h _ hx _ hy).trans (h' _ hx _ hy)

theorem Agree.mono (h : Agree K J D) (h' : E ⊆ D) : Agree K J E :=
  fun _ hx _ hy => h _ (h' hx) _ (h' hy)

/-- Signature of x as seen from the coordinate set W. -/
def signature (K : SimpleGraph V) (W : Finset V) (x : V) : Finset V :=
  W.filter fun z => K.Adj z x

theorem signature_eq_iff {W : Finset V} {x y : V} :
    signature K W x = signature K W y ↔ ∀ z ∈ W, K.Adj z x ↔ K.Adj z y := by
  constructor
  · intro h z hz
    have hh := Finset.ext_iff.mp h z
    simpa [signature, hz] using hh
  · intro h
    exact filter_congr h

private theorem split_signature {B W : Finset V} {x y z : V}
    (hx : x ∈ B) (hy : y ∈ B) (he : signature K W x = signature K W y)
    (hz : ¬(K.Adj z x ↔ K.Adj z y)) :
    (B.image (signature K W)).card < (B.image (signature K (insert z W))).card := by
  let f : Finset V → Finset V := fun S => W ∩ S
  have hf (i : V) : f (signature K (insert z W) i) = signature K W i := by
    ext a
    by_cases ha : a ∈ W <;> simp [f, signature, ha]
  have hmap : (B.image (signature K (insert z W))).image f = B.image (signature K W) := by
    rw [image_image]
    exact image_congr (fun i _ => hf i)
  rw [← hmap]
  apply lt_of_le_of_ne card_image_le
  intro hc
  have hxy := (card_image_iff.mp hc) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    (by rw [hf, hf, he])
  exact hz (signature_eq_iff.mp hxy z (mem_insert_self _ _))

/-- Pick a graph and at most one comparison coordinate per exceptional vertex.
Any graph agreeing on the retained positions has no further splits of the
resulting partition when all the outside coordinates are inspected. -/
theorem stabilize [Fintype V] (T : Finset (SimpleGraph V)) (hT : T.Nonempty)
    (B : Finset V) :
    ∃ K ∈ T, ∃ W ⊆ Bᶜ, W.card ≤ B.card ∧
      ∀ J ∈ T, Agree K J (B ∪ W) →
      ∀ x ∈ B, ∀ y ∈ B, signature J W x = signature J W y →
        ∀ z ∉ B, J.Adj z x ↔ J.Adj z y := by
  let score (p : SimpleGraph V × Finset V) := (B.image (signature p.1 p.2)).card
  let P := (T ×ˢ Bᶜ.powerset).filter fun p => p.2.card ≤ score p
  have hP : P.Nonempty := by
    obtain ⟨K, hK⟩ := hT
    exact ⟨(K, ∅), mem_filter.mpr ⟨mem_product.mpr ⟨hK, mem_powerset.mpr (empty_subset _)⟩,
      Nat.zero_le _⟩⟩
  obtain ⟨⟨K, W⟩, hp, hmax⟩ := exists_max_image P score hP
  obtain ⟨h, hle⟩ := mem_filter.mp hp
  obtain ⟨hK, hw⟩ := mem_product.mp h
  have hW : W ⊆ Bᶜ := mem_powerset.mp hw
  change W.card ≤ (B.image (signature K W)).card at hle
  refine ⟨K, hK, W, hW, hle.trans card_image_le, ?_⟩
  intro J hJ hag x hx y hy he z hz
  by_contra hne
  have hs : B.image (signature K W) = B.image (signature J W) := by
    refine image_congr fun i hi => filter_congr fun w hw => ?_
    exact hag w (mem_union_right _ hw) i (mem_union_left _ hi)
  have hlt : score (K, W) < score (J, insert z W) := by
    unfold score
    rw [hs]
    exact split_signature hx hy he hne
  apply (not_le_of_gt hlt)
  apply hmax
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hJ, mem_powerset.mpr
    (insert_subset (mem_compl.mpr hz) hW)⟩, ?_⟩
  exact (card_insert_le _ _).trans (Nat.succ_le_of_lt (lt_of_le_of_lt hle hlt))

/-- Fewer than 2^s distinct graphs can be reduced to a singleton by choosing
the minority answer to each of at most s adjacency queries. -/
theorem isolate (s : ℕ) (T : Finset (SimpleGraph V)) (hT : T.Nonempty)
    (hsmall : T.card < 2 ^ s) :
    ∃ K ∈ T, ∃ U : Finset V, U.card ≤ 2 * s ∧ ∀ J ∈ T, Agree K J U → J = K := by
  induction s generalizing T with
  | zero =>
    have := card_pos.mpr hT
    rw [pow_zero] at hsmall
    omega
  | succ s ih =>
    obtain ⟨K, hK⟩ := hT
    by_cases he : ∀ J ∈ T, J = K
    · exact ⟨K, hK, ∅, Nat.zero_le _, fun J hJ _ => he J hJ⟩
    obtain ⟨J, hJ, hne⟩ := not_forall₂.mp he
    have hdiff : ∃ x y, ¬(K.Adj x y ↔ J.Adj x y) := by
      by_contra! h
      exact hne (SimpleGraph.ext (funext fun x => funext fun y => propext (h x y).symm))
    obtain ⟨x, y, hxy⟩ := hdiff
    let P (G : SimpleGraph V) := K.Adj x y ↔ G.Adj x y
    have hp : (T.filter P).Nonempty := ⟨K, mem_filter.mpr ⟨hK, Iff.rfl⟩⟩
    have hn : (T.filter fun G => ¬P G).Nonempty := ⟨J, mem_filter.mpr ⟨hJ, hxy⟩⟩
    have step (Q : SimpleGraph V → Prop) [DecidablePred Q]
        (hQ : (T.filter Q).Nonempty) (hsize : (T.filter Q).card < 2 ^ s)
        (hconst : ∀ G H : SimpleGraph V, (G.Adj x y ↔ H.Adj x y) → Q G → Q H) :
        ∃ K ∈ T, ∃ U : Finset V, U.card ≤ 2 * (s + 1) ∧ ∀ J ∈ T, Agree K J U → J = K := by
      obtain ⟨L, hL, U, hu, hi⟩ := ih _ hQ hsize
      obtain ⟨hlt, hlq⟩ := mem_filter.mp hL
      refine ⟨L, hlt, insert x (insert y U), ?_, fun G hG hag => ?_⟩
      · have := card_insert_le x (insert y U)
        have := card_insert_le y U
        omega
      · have hxy' := hag x (mem_insert_self _ _) y (mem_insert_of_mem (mem_insert_self _ _))
        exact hi G (mem_filter.mpr ⟨hG, hconst L G hxy' hlq⟩)
          (hag.mono ((subset_insert y U).trans (subset_insert x _)))
    rw [pow_succ] at hsmall
    have hsum := card_filter_add_card_filter_not (s := T) P
    by_cases h : (T.filter P).card < 2 ^ s
    · exact step P hp h (fun _ _ h1 h2 => Iff.trans h2 h1)
    · exact step (fun G => ¬P G) hn (by omega)
        (fun _ _ h1 h2 h3 => h2 (Iff.trans h3 h1.symm))

end TruthMines.Results.GraphReconstruction
