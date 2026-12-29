module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import TruthMines.Core.Automata.MergeGraph
public import TruthMines.Results.TripleRendezvous.Agreement
public import TruthMines.Results.TripleRendezvous.Packing

/-!
# Lifting agreement from short images to arbitrary words

For each short word we record the agreements of its continuations up to a
shrinking horizon. Two inequivalent records force many edges between the two
images *before* taking the continuations. The packing bound therefore gives a
bounded list of representatives. The unions over each representative's class
grow monotonically and stabilize simultaneously at some step. This makes the
resulting family of sets closed under taking letter images up to containment.

The use of a bounded family and a common stabilization step is inspired by
Alex Gu, [Reset thresholds of synchronizing automata are at most
(1/8 − δ)n³](https://doi.org/10.5281/zenodo.25196201), §6. Here the equivalence
relation records choices within pairs of states.
-/

@[expose] public section

open TruthMines.Core.Automata
open Finset
open scoped Classical


namespace TruthMines.Results.TripleRendezvous

variable {Q α I : Type*} [Fintype Q] [DecidableEq Q]

lemma exists_representatives (P : I → Prop) (B : I → I → Prop) {K : ℕ}
    (hrefl : ∀ i, P i → B i i)
    (hsymm : ∀ i j, P i → P j → B i j → B j i)
    (hbound : ∀ S : Finset I, (∀ i ∈ S, P i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ B i j) → S.card ≤ K) :
    ∃ S : Finset I, S.card ≤ K ∧ (∀ i ∈ S, P i) ∧ ∀ i, P i → ∃ j ∈ S, B i j := by
  by_contra hn
  have grow (k : ℕ) : ∃ S : Finset I, S.card = k ∧ (∀ i ∈ S, P i) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ B i j := by
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨S, hsize, hs, hsep⟩ := ih
      have hbad : ¬ ∀ i, P i → ∃ j ∈ S, B i j :=
        fun h => hn ⟨S, hbound S hs hsep, hs, h⟩
      push Not at hbad
      obtain ⟨i, hi, hnone⟩ := hbad
      have hiS : i ∉ S := fun h => hnone i h (hrefl i hi)
      refine ⟨insert i S, by rw [card_insert_of_notMem hiS, hsize], ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hs _ hj
      · intro j hj l hl hjl
        rcases mem_insert.mp hj with rfl | hjS <;> rcases mem_insert.mp hl with rfl | hlS
        · exact False.elim (hjl rfl)
        · exact hnone _ hlS
        · exact fun h => hnone _ hjS (hsymm _ _ (hs _ hjS) hi h)
        · exact hsep _ hjS _ hlS hjl
  obtain ⟨S, hc, hp, hs⟩ := grow (K+1)
  have := hbound S hp hs
  omega

omit [DecidableEq Q] in
/-- Once a set becomes nonempty it has more than `q` points, so only
the last `n-q` increases (including activation) need to be counted. -/
lemma simultaneous_step_above {q : ℕ} (J : Finset I) (U : ℕ → I → Finset Q)
    (hmono : ∀ i j, U i j ⊆ U (i + 1) j)
    (hlarge : ∀ i j, j ∈ J → (U i j).Nonempty → q < #(U i j))
    {P : ℕ} (hP : J.card * (Fintype.card Q - q) < P) :
    ∃ i < P, ∀ j ∈ J, U (i+1) j = U i j := by
  let f := fun i => ∑ j ∈ J, (#(U i j) - q)
  have hinc (i : ℕ) (j : I) : #(U i j) - q ≤ #(U (i+1) j) - q :=
    Nat.sub_le_sub_right (card_le_card (hmono i j)) _
  have hle (i : ℕ) : f i ≤ f (i+1) := sum_le_sum fun j _ => hinc i j
  have hcap (i : ℕ) : f i ≤ J.card * (Fintype.card Q - q) := by
    simpa [f] using (sum_le_sum fun j (_ : j ∈ J) =>
      Nat.sub_le_sub_right (card_le_univ (U i j)) q)
  obtain ⟨i, hi, hd⟩ := exists_calm_step hle hcap (by omega : 1 ≤ P) 0 1
  simp only [zero_add, mul_one, Nat.div_eq_of_lt hP] at hd
  have heq : f i = f (i+1) := by have := hle i; omega
  have hcard := (sum_eq_sum_iff_of_le (s := J) (fun j _ => hinc i j)).mp heq
  refine ⟨i, hi, fun j hj => (eq_of_subset_of_card_le (hmono i j) ?_).symm⟩
  have := hcard j hj
  by_contra! h
  have := hlarge (i+1) j hj (card_pos.mp (by omega))
  omega

omit [DecidableEq Q] in
lemma simultaneous_step (J : Finset I) (U : ℕ → I → Finset Q)
    (hmono : ∀ i j, U i j ⊆ U (i + 1) j)
    {P : ℕ} (hP : J.card * Fintype.card Q < P) :
    ∃ i < P, ∀ j ∈ J, U (i+1) j = U i j := by
  exact simultaneous_step_above (q := 0) J U hmono (fun _ _ _ h => card_pos.mpr h) hP

variable (A : Automaton Q α)

omit [Fintype Q] in
private lemma cross_pullback (X Y : Finset Q) {t P : ℕ} {u : List α} (hu : u.length ≤ P) :
    #(Rel.interedges (A.AreMergedWithin t) (A.image X u) (A.image Y u)) ≤
    #(Rel.interedges (A.AreMergedWithin (t+P)) X Y) := by
  let f := fun z : Q × Q => (A.eval z.1 u, A.eval z.2 u)
  refine le_trans (card_le_card ?_) (card_image_le (f := f))
  rintro ⟨x, y⟩ hxy
  obtain ⟨hx, hy, hne, w, hw, he⟩ := Rel.mk_mem_interedges_iff.mp hxy
  obtain ⟨a, ha, rfl⟩ := A.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := A.mem_image.mp hy
  exact mem_image.mpr ⟨(a,b), Rel.mk_mem_interedges_iff.mpr ⟨ha, hb, fun h => hne (by rw [h]),
    u ++ w, by rw [List.length_append]; omega, by simpa using he⟩, rfl⟩

/-- Two words have the same record if their images agree after each common
continuation of length at most `P-i`. -/
private def SameRecord (R : Finset Q) (m : Q → Q) (C : Finset Q) (P i : ℕ)
    (u v : List α) : Prop :=
  ∀ w : List α, i + w.length ≤ P →
    Agree m C (A.image R (u ++ w)) (A.image R (v ++ w))

private noncomputable def classUnion (R : Finset Q) (m : Q → Q) (C : Finset Q)
    (P i : ℕ) (v : List α) : Finset Q :=
  univ.filter fun x => ∃ u : List α, u.length ≤ i ∧ SameRecord A R m C P i u v ∧
    x ∈ A.image R u

variable {A} {R C : Finset Q} {m : Q → Q} {e h b t P : ℕ}

private lemma mem_classUnion {i : ℕ} {v : List α} {x : Q} :
    x ∈ classUnion A R m C P i v ↔ ∃ u : List α, u.length ≤ i ∧
      SameRecord A R m C P i u v ∧ x ∈ A.image R u := by simp [classUnion]

private lemma records_cover
    (hn : 0 < Fintype.card Q) (hb : 0 < b) (herr : 2 * b ^ 2 * e ≤ Fintype.card Q)
    (hsep : 4 * Fintype.card Q ^ 2 ≤ b * h ^ 2)
    (hc : Core (A.AreMergedWithin t) m C e h)
    (hs : ∀ u : List α, u.length ≤ 2*P →
      Sparse (A.AreMergedWithin (t+P)) m e (A.image R u)) :
    ∃ J : Finset (List α), J.card ≤ b^b ∧ (∀ j ∈ J, j.length ≤ P) ∧
      ∀ u : List α, u.length ≤ P → ∃ j ∈ J, SameRecord A R m C P 0 u j := by
  have hs' (u : List α) (hu : u.length ≤ P) (w : List α) (hw : 0 + w.length ≤ P) :
      Sparse (A.AreMergedWithin t) m e (A.image R (u ++ w)) :=
    (hs _ (by rw [List.length_append]; omega)).mono
      (fun _ _ => A.areMergedWithin_mono (Nat.le_add_right t P))
  apply exists_representatives (fun u : List α => u.length ≤ P)
    (SameRecord A R m C P 0)
  · exact fun u hu w hw => hc.agree_self (hs' u hu w hw)
  · exact fun u v hu hv he w hw =>
      hc.agree_symm (hs' u hu w hw) (hs' v hv w hw) (he w hw)
  · intro S hS hdiff
    apply packing_bound (X := A.image R) (E := A.AreMergedWithin (t+P)) hn hb herr S
    · exact fun i hi => (hs i (by have := hS i hi; omega)).deg
    · intro u hu v hv hne
      refine hsep.trans (Nat.mul_le_mul_left b (le_of_not_gt ?_))
      intro hlt
      apply hdiff u hu v hv hne
      intro w hw
      apply hc.agree_of_cross (hs' u (hS _ hu) w hw) (hs' v (hS _ hv) w hw)
      rw [A.image_append, A.image_append]
      exact lt_of_le_of_lt (cross_pullback A _ _ (by omega)) hlt

/-- All images `Rw`, even for unbounded words, fit inside a bounded family of
containers. Each nonempty container contains a short sparse image and never
contains opposite choices on the core. -/
lemma containers
    (hn : 0 < Fintype.card Q) (hb : 0 < b) (herr : 2 * b ^ 2 * e ≤ Fintype.card Q)
    (hsep : 4 * Fintype.card Q ^ 2 ≤ b * h ^ 2)
    (hP : b^b * Fintype.card Q < P) (hR : R.Nonempty)
    (hc : Core (A.AreMergedWithin t) m C e h)
    (hs : ∀ u : List α, u.length ≤ 2*P →
      Sparse (A.AreMergedWithin (t+P)) m e (A.image R u)) :
    ∃ (J : Finset (List α)) (U : List α → Finset Q), J.card ≤ b^b ∧
      (∀ w : List α, ∃ j ∈ J, A.image R w ⊆ U j) ∧
      ∀ j ∈ J, Agree m C (U j) (U j) ∧ ((U j).Nonempty →
        ∃ X ⊆ U j, Sparse (A.AreMergedWithin t) m e X) := by
  obtain ⟨J, hJ, hlen, hcover⟩ := records_cover hn hb herr hsep hc hs
  let U := classUnion A R m C P
  have hmono (k : ℕ) (j : List α) : U k j ⊆ U (k+1) j := by
    intro x hx
    obtain ⟨u, hu, he, hx⟩ := mem_classUnion.mp hx
    exact mem_classUnion.mpr ⟨u, by omega, fun w hw => he w (by omega), hx⟩
  obtain ⟨i, hi, hstep⟩ := simultaneous_step J U hmono
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hJ) hP)
  have hs' (u : List α) (hu : u.length ≤ 2*P) :
      Sparse (A.AreMergedWithin t) m e (A.image R u) :=
    (hs u hu).mono (fun _ _ => A.areMergedWithin_mono (Nat.le_add_right t P))
  have agreeMembers {u v j : List α} (hu : u.length ≤ i) (hv : v.length ≤ i) (hj : j ∈ J)
      (heu : SameRecord A R m C P i u j) (hev : SameRecord A R m C P i v j) :
      SameRecord A R m C P i u v := by
    intro w hw
    have hu' := hs' (u ++ w) (by rw [List.length_append]; omega)
    have hv' := hs' (v ++ w) (by rw [List.length_append]; omega)
    have hj' := hs' (j ++ w) (by rw [List.length_append]; have := hlen j hj; omega)
    exact hc.agree_trans hu' hj' hv' (heu w hw) (hc.agree_symm hv' hj' (hev w hw))
  refine ⟨J, U i, hJ, ?_, ?_⟩
  · intro w
    induction w using List.reverseRecOn with
    | nil =>
      obtain ⟨j, hj, he⟩ := hcover [] (by simp)
      exact ⟨j, hj, fun x hx =>
        mem_classUnion.mpr ⟨[], by simp, fun z hz => he z (by omega), hx⟩⟩
    | append_singleton w a ih =>
      obtain ⟨j, hj, hsub⟩ := ih
      obtain ⟨x, hx⟩ := A.image_nonempty hR w
      obtain ⟨u, hu, heu, _⟩ := mem_classUnion.mp (hsub hx)
      obtain ⟨k, hk, hek⟩ := hcover (u ++ [a]) (by simp; omega)
      refine ⟨k, hk, ?_⟩
      rw [A.image_append, ← hstep k hk]
      intro z hz
      obtain ⟨y, hy, rfl⟩ := A.mem_image.mp hz
      obtain ⟨v, hv, hev, hy'⟩ := mem_classUnion.mp (hsub hy)
      refine mem_classUnion.mpr ⟨v ++ [a], by simpa using hv, ?_, ?_⟩
      · intro r hr
        have hrel := agreeMembers hv hu hj hev heu ([a] ++ r) (by simp; omega)
        rw [← List.append_assoc, ← List.append_assoc] at hrel
        apply hc.agree_trans (hs' _ (by simp; omega)) (hs' _ (by simp; omega))
          (hs' _ (by rw [List.length_append]; have := hlen k hk; omega))
          hrel (hek r (by omega))
      · rw [A.image_append]
        exact A.mem_image.mpr ⟨y, hy', rfl⟩
  · intro j hj
    constructor
    · intro x hxc hx hmx
      obtain ⟨u, hu, heu, hx'⟩ := mem_classUnion.mp hx
      obtain ⟨v, hv, hev, hmx'⟩ := mem_classUnion.mp hmx
      have he := agreeMembers hu hv hj heu hev [] (by simp; omega)
      rw [List.append_nil, List.append_nil] at he
      exact he x hxc hx' hmx'
    · rintro ⟨x, hx⟩
      obtain ⟨u, hu, heu, _⟩ := mem_classUnion.mp hx
      exact ⟨A.image R u, fun _ hy => mem_classUnion.mpr ⟨u, hu, heu, hy⟩, hs' u (by omega)⟩

end TruthMines.Results.TripleRendezvous
