import TruthMines.SubcubicSynchronization.Optimal
import TruthMines.CernyCubicResetBound.MergeGraphsAndBlockCap

/-!
# Fast merge graphs on a short image

We use the neighborhood expansion argument of A. Gu (doi:10.5281/zenodo.25217464,
section 4) on a smaller set `R = Qv`. Transport is through a single return to `R`.
The error is the number of points of `R` missed by the return, regardless
of how many points are outside `R`.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.SubcubicSynchronization

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

/-- At most `e` points of the image are lost on returning via `v`. -/
def Returns (A : Automaton Q α) (v : List α) (k e : ℕ) : Prop :=
  ∀ u : List α, u.length ≤ k → rank A v ≤ rank A (v ++ u ++ v) + e

noncomputable def degree (A : Automaton Q α) (R : Finset Q) (t : ℕ) (x : Q) : ℕ :=
  #(A.mergeNeighbors t x ∩ R)

noncomputable def topDegree (A : Automaton Q α) (R : Finset Q) (t : ℕ) : ℕ :=
  R.sup (degree A R t)

/-- The vertices of `R` with a fast merge partner in `S`. -/
noncomputable def fringe (A : Automaton Q α) (R S : Finset Q) (t : ℕ) : Finset Q :=
  R ∩ S.biUnion (A.mergeNeighbors t)

lemma mem_fringe {R S : Finset Q} {t : ℕ} {y : Q} :
    y ∈ fringe A R S t ↔ y ∈ R ∧ ∃ x ∈ S, y ∈ A.mergeNeighbors t x := by
  simp only [fringe, mem_inter, mem_biUnion]

lemma fringe_mono {R S : Finset Q} {a b : ℕ} (h : a ≤ b) :
    fringe A R S a ⊆ fringe A R S b := by
  intro y hy
  obtain ⟨hy, x, hx, hxy⟩ := mem_fringe.mp hy
  exact mem_fringe.mpr ⟨hy, x, hx, A.mergeNeighbors_mono h x hxy⟩

lemma degree_le_topDegree (A : Automaton Q α) (t : ℕ) {R : Finset Q} {x : Q}
    (hx : x ∈ R) : degree A R t x ≤ topDegree A R t :=
  le_sup (f := degree A R t) hx

lemma topDegree_le (A : Automaton Q α) (R : Finset Q) (t : ℕ) :
    topDegree A R t ≤ #R :=
  Finset.sup_le fun _ _ => card_le_card inter_subset_right

lemma topDegree_mono (A : Automaton Q α) (R : Finset Q) :
    Monotone (topDegree A R) := by
  intro a b hab
  refine Finset.sup_le fun x hx => le_trans ?_ (degree_le_topDegree A b hx)
  exact card_le_card (inter_subset_inter (A.mergeNeighbors_mono hab x) (Subset.refl _))

omit [DecidableEq Q] in
/-- A preimage of a distinct merge partner is a distinct merge partner. -/
lemma pull {u : List α} {x z p : Q} (hx : A.eval x u = z)
    {t b : ℕ} (ht : t + u.length ≤ b) (hp : A.eval p u ∈ A.mergeNeighbors t z) :
    p ∈ A.mergeNeighbors b x := by
  obtain ⟨hne,v,hv,heq⟩ := A.mem_mergeNeighbors.mp hp
  refine A.mem_mergeNeighbors.mpr ⟨fun h => hne (h ▸ hx.symm), u ++ v, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · rw [A.eval_append, A.eval_append, hx]
    exact heq

/-- A degree bound propagates forward to every short image. -/
lemma topDegree_image (R : Finset Q) (v : List α) {t b : ℕ} (ht : t + v.length ≤ b) :
    topDegree A (A.image R v) t ≤ topDegree A R b := by
  refine Finset.sup_le fun x hx => ?_
  obtain ⟨p,hp,rfl⟩ := A.mem_image.mp hx
  refine le_trans ?_ (degree_le_topDegree A b hp)
  refine le_trans (b := #(A.image (A.mergeNeighbors b p ∩ R) v))
    (card_le_card ?_) (A.card_image_le _ _)
  intro y hy
  obtain ⟨hxy,hy⟩ := mem_inter.mp hy
  obtain ⟨q,hq,rfl⟩ := A.mem_image.mp hy
  exact A.mem_image.mpr ⟨q,mem_inter.mpr ⟨pull rfl ht hxy,hq⟩,rfl⟩

lemma independent_image {S : Finset Q} {t b : ℕ} (hs : A.IsMergeIndependent b S)
    (v : List α) (ht : t + v.length ≤ b) :
    #(A.image S v) = #S ∧ A.IsMergeIndependent t (A.image S v) := by
  constructor
  · apply card_image_iff.mpr
    intro x hx y hy he
    by_contra hne
    exact hs x hx y hy (A.mem_mergeNeighbors.mpr ⟨hne,v,by omega,he⟩)
  · intro x hx y hy hxy
    obtain ⟨p,hp,rfl⟩ := A.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := A.mem_image.mp hy
    exact hs p hp q hq (pull rfl ht hxy)

private lemma pull_common {R : Finset Q} {u : List α} {x y z : Q}
    (hx : A.eval x u = z) (hy : A.eval y u = z) {t b : ℕ} (ht : t + u.length ≤ b) :
    #(A.mergeNeighbors t z ∩ A.image R u) ≤
      #((A.mergeNeighbors b x ∩ A.mergeNeighbors b y) ∩ R) := by
  refine le_trans (b := #(A.image ((A.mergeNeighbors b x ∩ A.mergeNeighbors b y) ∩ R) u))
    (card_le_card ?_) (A.card_image_le _ _)
  intro w hw
  obtain ⟨hp, hw⟩ := mem_inter.mp hw
  obtain ⟨p, hpr, rfl⟩ := A.mem_image.mp hw
  exact A.mem_image.mpr ⟨p,mem_inter.mpr
    ⟨mem_inter.mpr ⟨pull hx ht hp,pull hy ht hp⟩,hpr⟩,rfl⟩

/-- After a short merge, steer both states together to each possible
destination. This includes the case `x = y`. -/
lemma Returns.common {v : List α} {a e t b : ℕ} (hc : A.IsStronglyConnected)
    (hr : Returns A v (a + Fintype.card Q) e)
    (ht : t + a + Fintype.card Q + v.length ≤ b) {x y : Q}
    (hxy : ∃ w : List α, w.length ≤ a ∧ A.eval x w = A.eval y w) :
    let R := A.image univ v
    topDegree A R t ≤ #((A.mergeNeighbors b x ∩ A.mergeNeighbors b y) ∩ R) + e := by
  let R := A.image univ v
  obtain ⟨w, hw, he⟩ := hxy
  refine Finset.sup_le fun z hz => ?_
  obtain ⟨p, -, rfl⟩ := A.mem_image.mp hz
  obtain ⟨s,hs,hs'⟩ := A.exists_word_le_pred_card hc (A.eval x w) p
  let u := w ++ s ++ v
  have hx : A.eval x u = A.eval p v := by
    simp only [u,A.eval_append,hs']
  have hy : A.eval y u = A.eval p v := by
    simp only [u,A.eval_append,← he,hs']
  have htu : t + u.length ≤ b := by
    simp only [u,List.length_append]
    omega
  have hsub : A.image R u ⊆ R := by
    rw [show A.image R u = A.image (A.image R (w ++ s)) v from A.image_append _ _ _]
    exact A.image_subset_image (subset_univ _) _
  have hcard : #R ≤ #(A.image R u) + e := by
    have := hr (w ++ s) (by rw [List.length_append]; omega)
    unfold rank at this
    rw [List.append_assoc v, A.image_append univ v] at this
    exact this
  have hrem := card_sdiff_add_card_eq_card hsub
  have h : A.mergeNeighbors t (A.eval p v) ∩ R ⊆
      (A.mergeNeighbors t (A.eval p v) ∩ A.image R u) ∪ (R \ A.image R u) := by
    grind
  have := (card_le_card h).trans (card_union_le _ _)
  have := pull_common hx hy (R := R) htu
  change #(A.mergeNeighbors t (A.eval p v) ∩ R) ≤
    #((A.mergeNeighbors b x ∩ A.mergeNeighbors b y) ∩ R) + e
  omega

private lemma double_sum (R S : Finset Q) (t : ℕ) :
    ∑ x ∈ S, degree A R t x = ∑ y ∈ fringe A R S t, degree A S t y := by
  have he (X : Finset Q) (x : Q) : degree A X t x =
      ∑ y ∈ X, if y ∈ A.mergeNeighbors t x then 1 else 0 := by
    rw [degree,inter_comm,← filter_mem_eq_inter,card_eq_sum_ones,sum_filter]
  have hsub : fringe A R S t ⊆ R := inter_subset_left
  rw [sum_subset hsub]
  · simp_rw [he]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    simp only [A.mem_mergeNeighbors_symm (leftState := x) (rightState := y)]
  · intro y hy hyn
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hxy,hx⟩ := mem_inter.mp hx
    exact hyn (mem_fringe.mpr ⟨hy,x,hx,A.mem_mergeNeighbors_symm.mp hxy⟩)

/-- Count edges to `S` from two sets. The old fringe has mostly common
neighbors with a point of `S`, so it accounts for few edges. -/
private lemma expansion {R S : Finset Q} {a b d : ℕ} (hab : a ≤ b)
    (hsub : S ⊆ R) (hs : A.IsMergeIndependent b S)
    (hlo : ∀ x ∈ S, topDegree A R b ≤ degree A R b x + d)
    (hold : ∀ y ∈ fringe A R S a, degree A S b y ≤ d) :
    #S * topDegree A R b ≤
      #(fringe A R S b \ fringe A R S a) * topDegree A R b + #R * d := by
  let W := fringe A R S a
  let V := fringe A R S b
  let M := topDegree A R b
  have hwv : W ⊆ V := fringe_mono hab
  have hdis : Disjoint W S := by
    refine disjoint_left.mpr fun y hy hys => ?_
    obtain ⟨_,x,hx,hxy⟩ := mem_fringe.mp (hwv hy)
    exact hs x hx y hys hxy
  have hsum : #W + #S ≤ #R := by
    rw [← card_union_of_disjoint hdis]
    exact card_le_card (union_subset inter_subset_left hsub)
  have he : ∑ y ∈ V, degree A S b y ≤ #(V \ W)*M + #W*d := by
    rw [← sum_sdiff hwv]
    refine Nat.add_le_add ?_ ?_
    · rw [← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun y hy => ?_
      have hmem : y ∈ R := (mem_fringe.mp (mem_sdiff.mp hy).1).1
      exact (card_le_card (inter_subset_inter (Subset.refl _) hsub)).trans
        (degree_le_topDegree A b hmem)
    · simpa only [smul_eq_mul] using sum_le_card_nsmul W (degree A S b) d hold
  calc
    #S * M = ∑ _ ∈ S, M := by simp
    _ ≤ ∑ x ∈ S, (degree A R b x + d) := sum_le_sum hlo
    _ = (∑ y ∈ V, degree A S b y) + #S*d := by
      rw [sum_add_distrib, double_sum, sum_const, smul_eq_mul]
    _ ≤ _ := by
      have := Nat.mul_le_mul_right d hsum
      rw [Nat.add_mul] at this
      unfold V W M at *
      omega

/-- Finite expansion criterion for a return to a possibly small image.
If the return error and the change in maximum degree are small compared
with that degree, the fringe must grow by almost the size of `S`. -/
theorem Returns.expansion {v : List α} {a e t b : ℕ} (hc : A.IsStronglyConnected)
    (hr : Returns A v (a + Fintype.card Q) e)
    (ht : t + a + Fintype.card Q + v.length ≤ b)
    {S : Finset Q} (hsub : S ⊆ A.image univ v) (hs : A.IsMergeIndependent b S) :
    let R := A.image univ v
    #S * topDegree A R b ≤ #(fringe A R S b \ fringe A R S a) * topDegree A R b +
      #R * (topDegree A R b - topDegree A R t + e) := by
  let R := A.image univ v
  have hmono := topDegree_mono A R (by omega : t ≤ b)
  apply SubcubicSynchronization.expansion (by omega : a ≤ b) hsub hs
  · intro x _
    have h := hr.common hc ht (x := x) (y := x) ⟨[], Nat.zero_le _, rfl⟩
    rw [inter_self] at h
    change topDegree A R t ≤ degree A R b x + e at h
    change topDegree A R b ≤ degree A R b x + (topDegree A R b - topDegree A R t + e)
    omega
  · intro y hy
    obtain ⟨hyr, x, hx, hxy⟩ := mem_fringe.mp hy
    have hc' := hr.common hc ht (A.mem_mergeNeighbors.mp hxy).2
    let N := (A.mergeNeighbors b x ∩ A.mergeNeighbors b y) ∩ R
    have hd : Disjoint N (A.mergeNeighbors b y ∩ S) := by
      refine disjoint_left.mpr fun z hz hzs => ?_
      exact hs x hx z (mem_inter.mp hzs).2 (mem_inter.mp (mem_inter.mp hz).1).1
    have hcard : #N + degree A S b y ≤ topDegree A R b := by
      rw [degree, ← card_union_of_disjoint hd]
      refine (card_le_card ?_).trans (degree_le_topDegree A b hyr)
      exact union_subset (inter_subset_inter inter_subset_right (Subset.refl R))
        (inter_subset_inter (Subset.refl _) hsub)
    change topDegree A R t ≤ #N + e at hc'
    change degree A S b y ≤ topDegree A R b - topDegree A R t + e
    omega

end TruthMines.SubcubicSynchronization
