module

public import TruthMines.RankedReconstruction.RankTransport

/-!
# From marked facet graphs to vertex bijections

Assign corners by their omitted ridge and then glue the synchronized charts.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RankedReconstruction

variable {X V : Type*} [Fintype X] [DecidableEq X] [Fintype V] {n : ℕ}

private theorem diagonal_common_in {U V W : Finset X} {n : ℕ}
    (hW : W.card = n) (hU : (U ∩ W).card = n - 1)
    (hV : (V ∩ W).card = n - 1) (hUV : (U ∩ V).card ≤ n - 2) :
    U ∩ V ⊆ W := by
  let P := U ∩ W
  let Q := V ∩ W
  have hPU : P ⊆ U := Finset.inter_subset_left
  have hQV : Q ⊆ V := Finset.inter_subset_left
  have hPQ : P ∩ Q ⊆ U ∩ V := Finset.inter_subset_inter hPU hQV
  have hUnion : P ∪ Q ⊆ W := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hn := Finset.card_le_card hUnion
  have hc := Finset.card_union_add_card_inter P Q
  have hp : P.card = n-1 := hU
  have hq : Q.card = n-1 := hV
  have hEq : P ∩ Q = U ∩ V := Finset.eq_of_subset_of_card_le hPQ (by omega)
  rw [← hEq]
  exact Finset.Subset.trans Finset.inter_subset_left Finset.inter_subset_right

/-- In a chordless square of equal-sized facets, opposite ridge moves
omit the same vertex label. -/
private theorem checked_square_parallel_omission {P Q R S : Finset X} {n : ℕ}
    (hP : P.card = n) (hR : R.card = n)
    (hPQ : (P ∩ Q).card = n - 1) (hPR : (P ∩ R).card = n - 1)
    (hQS : (Q ∩ S).card = n - 1) (hRS : (R ∩ S).card = n - 1)
    (hPS : (P ∩ S).card ≤ n - 2) (hQR : (Q ∩ R).card ≤ n - 2)
    (hQ : Q.card = n) (hS : S.card = n) (hn : 2 ≤ n) :
    P \ Q = R \ S := by
  have hA : Q ∩ R ⊆ P := diagonal_common_in hP
    (by simpa only [Finset.inter_comm Q P] using hPQ)
    (by simpa only [Finset.inter_comm R P] using hPR) hQR
  have hB : Q ∩ R ⊆ S := diagonal_common_in hS hQS hRS hQR
  have hC : P ∩ S ⊆ Q := diagonal_common_in hQ hPQ
    (by simpa only [Finset.inter_comm S Q] using hQS) hPS
  have hD : P ∩ S ⊆ R := diagonal_common_in hR hPR
    (by simpa only [Finset.inter_comm S R] using hRS) hPS
  have hDiag : P ∩ S = Q ∩ R := Finset.eq_of_subset_of_card_le
    (Finset.subset_inter hC hD) (Finset.card_le_card (Finset.subset_inter hA hB))
  have hcPQ : (P \ Q).card = 1 := by rw [Finset.card_sdiff,hP,Finset.inter_comm Q P,hPQ]; omega
  have hcPR : (P \ R).card = 1 := by rw [Finset.card_sdiff,hP,Finset.inter_comm R P,hPR]; omega
  have hcRS : (R \ S).card = 1 := by rw [Finset.card_sdiff,hR,Finset.inter_comm S R,hRS]; omega
  apply Finset.eq_of_subset_of_card_le _ (by rw [hcPQ,hcRS])
  intro x hx
  have hp := Finset.mem_sdiff.mp hx
  have hxr : x ∈ R := by
    by_contra h
    have hx' : x ∈ P \ R := Finset.mem_sdiff.mpr ⟨hp.1,h⟩
    have heQ : P \ Q = {x} := by
      symm
      exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx) (by simp [hcPQ])
    have heR : P \ R = {x} := by
      symm
      exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx') (by simp [hcPR])
    have hsub : P.erase x ⊆ Q ∩ R := by
      intro y hy
      obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
      refine Finset.mem_inter.mpr ⟨?_,?_⟩
      · by_contra hq
        have hh := Finset.mem_sdiff.mpr ⟨hy,hq⟩
        simp [heQ,hne] at hh
      · by_contra hr
        have hh := Finset.mem_sdiff.mpr ⟨hy,hr⟩
        simp [heR,hne] at hh
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp.1,hP] at hcard
    omega
  refine Finset.mem_sdiff.mpr ⟨hxr,?_⟩
  intro hxs
  apply hp.2
  have hh : x ∈ P ∩ S := Finset.mem_inter.mpr ⟨hp.1,hxs⟩
  rw [hDiag] at hh
  exact (Finset.mem_inter.mp hh).1


variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The two facets on a ridge determine each other. -/
def UniqueRidgeNeighbor (f : V → Finset Y) (n : ℕ) : Prop :=
  ∀ t u v, (f t ∩ f u).card = n-1 → f t ∩ f u = f t ∩ f v → u = v

theorem chartFacet_card (chart : V → Fin n ↪ X) (t : V) :
    (chartFacet chart t).card = n := by
  rw [chartFacet,Finset.card_image_of_injective _ (chart t).injective,Finset.card_univ,Fintype.card_fin]

/-- Pull back the unique omitted target labels along the named ridge moves. -/
theorem target_charts_of_marking
    (f : V → Finset Y) (move : Fin n → V → V) (hn : 2 ≤ n)
    (hCard : ∀ t, (f t).card = n)
    (hAdj : ∀ t i, (f t ∩ f (move i t)).card = n-1)
    (hThin : UniqueRidgeNeighbor f n)
    (hMoveInj : ∀ t, Function.Injective (fun i => move i t)) :
    ∃ chart : V → Fin n ↪ Y, (∀ t, chartFacet chart t = f t) ∧
      ExactRidges chart move := by
  classical
  have hOmit (t : V) (i : Fin n) : ∃ y, f t \ f (move i t) = {y} := by
    apply Finset.card_eq_one.mp
    rw [Finset.card_sdiff,Finset.inter_comm,hAdj,hCard]
    omega
  choose y hy using hOmit
  have hY (t : V) (i : Fin n) : y t i ∈ f t \ f (move i t) := by
    rw [hy]
    simp
  have hR (t : V) (i : Fin n) : f t ∩ f (move i t) = (f t).erase (y t i) := by
    ext z
    simp only [Finset.mem_inter,Finset.mem_erase]
    have hD : z ∈ f t \ f (move i t) ↔ z = y t i := by rw [hy,Finset.mem_singleton]
    rw [Finset.mem_sdiff] at hD
    tauto
  let chart (t : V) : Fin n ↪ Y := ⟨y t,fun i j hij => by
    apply hMoveInj t
    apply hThin t _ _ (hAdj t i)
    rw [hR,hR,hij]⟩
  have hc (t : V) : chartFacet chart t = f t := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_sdiff.mp (hY t i)).1
    · rw [hCard,chartFacet_card]
  exact ⟨chart,hc,fun i t => by rw [hc,hc]; exact hR t i⟩

private theorem exactRidge_card (chart : V → Fin n ↪ X) (move : Fin n → V → V)
    (hR : ExactRidges chart move) (r : Fin n) (t : V) :
    (chartFacet chart t ∩ chartFacet chart (move r t)).card = n-1 := by
  rw [hR r t,Finset.card_erase_of_mem (chart_mem chart t r),chartFacet_card]

private theorem exactRidge_sdiff (chart : V → Fin n ↪ X) (move : Fin n → V → V)
    (hR : ExactRidges chart move) (r : Fin n) (t : V) :
    chartFacet chart t \ chartFacet chart (move r t) = {chart t r} := by
  ext x
  have he := Finset.ext_iff.mp (hR r t) x
  simp only [Finset.mem_inter,Finset.mem_erase] at he
  have hm := chart_mem chart t r
  simp only [Finset.mem_sdiff,Finset.mem_singleton]
  constructor
  · intro h
    by_contra hne
    exact h.2 ((he.mpr ⟨hne,h.1⟩).2)
  · rintro rfl
    exact ⟨hm,rank_omitted chart move hR r t⟩

private theorem small_diag_of_nonridge {A B : Finset Y}
    (hn : 2 ≤ n) (hA : A.card = n) (hB : B.card = n) (hne : A ≠ B)
    (hNR : (A ∩ B).card ≠ n-1) : (A ∩ B).card ≤ n-2 := by
  have hle := Finset.card_le_card (@Finset.inter_subset_left _ _ A B)
  by_contra! hlarge
  have hc : (A ∩ B).card = n := by omega
  have h1 : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have h2 : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (h1.symm.trans h2)

/-- Nonconsecutive moves form chordless quadrilaterals in the source. -/
def DistantSquares (f : V → Finset X) (move : Fin n → V → V) : Prop :=
  ∀ r s : Fin n, r.val+1 < s.val ∨ s.val+1 < r.val → ∀ t,
    move r (move s t) = move s (move r t) ∧
    (f t ∩ f (move s (move r t))).card ≤ n-2 ∧
    (f (move s t) ∩ f (move r t)).card ≤ n-2

/-- The opposite same-rank moves in a chordless square preserve the
corresponding matched label along the transverse move. -/
theorem squares_transport_far_ranks
    (src : V → Fin n ↪ X) (dst : V → Fin n ↪ Y) (move : Fin n → V → V)
    (hS : ExactRidges src move) (hD : ExactRidges dst move)
    (hn : 2 ≤ n) (hInj : Function.Injective (chartFacet dst))
    (hSame : ∀ t u, (chartFacet src t ∩ chartFacet src u).card = n-1 ↔
      (chartFacet dst t ∩ chartFacet dst u).card = n-1)
    (hSq : DistantSquares (chartFacet src) move) :
    ∀ r s : Fin n, r.val+1 < s.val ∨ s.val+1 < r.val →
      ∀ t, dst t s = dst (move r t) s := by
  intro r s hgap t
  obtain ⟨hComm,hP,hQ⟩ := hSq r s hgap t
  have hne (u v : V) (huv : (chartFacet src u ∩ chartFacet src v).card ≤ n-2) :
      chartFacet dst u ≠ chartFacet dst v := by
    intro he
    have h := hInj he
    subst v
    rw [Finset.inter_self,chartFacet_card] at huv
    omega
  have hSmall (u v : V) (huv : (chartFacet src u ∩ chartFacet src v).card ≤ n-2) :
      (chartFacet dst u ∩ chartFacet dst v).card ≤ n-2 :=
    small_diag_of_nonridge hn (chartFacet_card dst u) (chartFacet_card dst v)
      (hne u v huv) (fun e => by have hh := (hSame _ _).mpr e; omega)
  have hDiff := checked_square_parallel_omission
    (chartFacet_card dst t) (chartFacet_card dst (move r t))
    (exactRidge_card dst move hD s t) (exactRidge_card dst move hD r t)
    (by rw [← hComm]; exact exactRidge_card dst move hD r (move s t))
    (exactRidge_card dst move hD s (move r t))
    (hSmall _ _ hP) (hSmall _ _ hQ)
    (chartFacet_card dst (move s t)) (chartFacet_card dst (move s (move r t))) hn
  rw [exactRidge_sdiff dst move hD s t,exactRidge_sdiff dst move hD s (move r t)] at hDiff
  exact Finset.singleton_inj.mp hDiff

#print axioms target_charts_of_marking
#print axioms squares_transport_far_ranks


theorem omitting_erase {P Q : Finset X} {x : X}
    (h : P \ Q = {x}) : P ∩ Q = P.erase x := by
  ext z
  have he := Finset.ext_iff.mp h z
  simp only [Finset.mem_sdiff,Finset.mem_singleton] at he
  simp only [Finset.mem_inter,Finset.mem_erase]
  tauto

private theorem rank_moves_exhaust
    (src : V → Fin n ↪ X) (move : Fin n → V → V)
    (hn : 2 ≤ n) (hR : ExactRidges src move)
    (hThin : UniqueRidgeNeighbor (chartFacet src) n) :
    ∀ t u, (chartFacet src t ∩ chartFacet src u).card = n-1 →
      ∃ r, move r t = u := by
  intro t u hu
  have hDiff : (chartFacet src t \ chartFacet src u).card = 1 := by
    rw [Finset.card_sdiff,Finset.inter_comm,hu,chartFacet_card]
    omega
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hDiff
  have hxt : x ∈ chartFacet src t := by
    have h := Finset.mem_singleton_self x
    rw [←hx] at h
    exact (Finset.mem_sdiff.mp h).1
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hxt
  exact ⟨i,hThin t _ _ (exactRidge_card src move hR i t) (by
    rw [hR i t,omitting_erase hx,hi])⟩

/-- Adjacencies within the facet star of a label. -/
def StarStep (f : V → Finset X) (n : ℕ) (x : X) (t u : V) : Prop :=
  x ∈ f t ∧ x ∈ f u ∧ (f t ∩ f u).card = n-1

/-- Any two facets in a vertex star can be connected within that star. -/
def StarsJoined (f : V → Finset X) (n : ℕ) : Prop :=
  ∀ x t u, x ∈ f t → x ∈ f u → Relation.ReflTransGen (StarStep f n x) t u

/-- Vertices of the listed facet complex, without extraneous labels. -/
def UsedLabel (f : V → Finset X) := {x : X // ∃ t, x ∈ f t}

/-- A vertex bijection realizing the given facet marking. -/
def RealizesMarking (f : V → Finset X) (g : V → Finset Y)
    (e : UsedLabel f ≃ UsedLabel g) : Prop :=
  ∀ t x, x.val ∈ f t ↔ (e x).val ∈ g t

private theorem chart_star_coherence
    (src : V → Fin n ↪ X) (dst : V → Fin n ↪ Y) (move : Fin n → V → V)
    (hR : ExactRidges src move)
    (hNear : ∀ t u, (chartFacet src t ∩ chartFacet src u).card = n-1 → ∃ r, move r t = u)
    (hSF : ∀ r i : Fin n, i ≠ r → ∀ t, src t i = src (move r t) i)
    (hDF : ∀ r i : Fin n, i ≠ r → ∀ t, dst t i = dst (move r t) i)
    {x : X} {t u : V} (h : Relation.ReflTransGen (StarStep (chartFacet src) n x) t u) :
    ∀ i j : Fin n, src t i = x → src u j = x → dst t i = dst u j := by
  induction h with
  | refl =>
    intro i j hi hj
    rw [(src t).injective (hi.trans hj.symm)]
  | @tail b c _ hstep ih =>
    intro i j hi hj
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hstep.1
    refine (ih i k hi hk).trans ?_
    obtain ⟨r,hr⟩ := hNear _ _ hstep.2.2
    have hkr : k ≠ r := by
      intro he
      have hc := rank_omitted src move hR r b
      rw [hr,←he,hk] at hc
      exact hc hstep.2.1
    have he := hSF r k hkr b
    rw [hr] at he
    have hkj : k=j := (src c).injective (he.symm.trans (hk.trans hj.symm))
    simpa only [hr,hkj] using hDF r k hkr b

private theorem paired_unique
    (src : V → Fin n ↪ X) (dst : V → Fin n ↪ Y) (move : Fin n → V → V)
    (hR : ExactRidges src move)
    (hNear : ∀ t u, (chartFacet src t ∩ chartFacet src u).card = n-1 → ∃ r, move r t = u)
    (hSF : ∀ r i : Fin n, i ≠ r → ∀ t, src t i = src (move r t) i)
    (hDF : ∀ r i : Fin n, i ≠ r → ∀ t, dst t i = dst (move r t) i)
    (hStar : StarsJoined (chartFacet src) n)
    (t u : V) (i j : Fin n) (he : src t i = src u j) :
    dst t i = dst u j :=
  chart_star_coherence src dst move hR hNear hSF hDF
    (hStar (src t i) t u (chart_mem src t i) (he.symm ▸ chart_mem src u j))
    i j rfl he.symm

/-- Consistent charts on each marked ridge glue to the unique vertex lift. -/
theorem glue_ranked_vertex_lift
    (src : V → Fin n ↪ X) (dst : V → Fin n ↪ Y) (move : Fin n → V → V)
    (hSR : ExactRidges src move) (hDR : ExactRidges dst move)
    (hNear : ∀ t u, (chartFacet src t ∩ chartFacet src u).card = n-1 → ∃ r, move r t = u)
    (hSame : ∀ t u, (chartFacet src t ∩ chartFacet src u).card = n-1 ↔
      (chartFacet dst t ∩ chartFacet dst u).card = n-1)
    (hSF : ∀ r i : Fin n, i ≠ r → ∀ t, src t i = src (move r t) i)
    (hDF : ∀ r i : Fin n, i ≠ r → ∀ t, dst t i = dst (move r t) i)
    (hSStar : StarsJoined (chartFacet src) n) (hDStar : StarsJoined (chartFacet dst) n) :
    ∃! e : UsedLabel (chartFacet src) ≃ UsedLabel (chartFacet dst),
      RealizesMarking (chartFacet src) (chartFacet dst) e := by
  classical
  have hs (x : UsedLabel (chartFacet src)) : ∃ t i, src t i = x.val := by
    obtain ⟨t,ht⟩ := x.property
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ht
    exact ⟨t,i,hi⟩
  choose t0 i0 h0 using hs
  let forward (x : UsedLabel (chartFacet src)) : UsedLabel (chartFacet dst) :=
    ⟨dst (t0 x) (i0 x),⟨t0 x,chart_mem dst (t0 x) (i0 x)⟩⟩
  have hforward (x : UsedLabel (chartFacet src)) (t : V) (i : Fin n) (hx : src t i=x.val) :
      (forward x).val = dst t i :=
    paired_unique src dst move hSR hNear hSF hDF hSStar _ _ _ _ ((h0 x).trans hx.symm)
  have hback (t u : V) (i j : Fin n) (he : dst t i = dst u j) :
      src t i = src u j :=
    paired_unique dst src move hDR (fun t u h => hNear _ _ ((hSame t u).mpr h))
      hDF hSF hDStar t u i j he
  have hFij : Function.Bijective forward := by
    constructor
    · intro x y he
      apply Subtype.ext
      have hv : dst (t0 x) (i0 x) = dst (t0 y) (i0 y) := congrArg Subtype.val he
      exact ((h0 x).symm.trans (hback _ _ _ _ hv)).trans (h0 y)
    · intro y
      obtain ⟨t,ht⟩ := y.property
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ht
      let x : UsedLabel (chartFacet src) := ⟨src t i, ⟨t,chart_mem src t i⟩⟩
      exact ⟨x,Subtype.ext ((hforward x t i rfl).trans hi)⟩
  let e := Equiv.ofBijective forward hFij
  have hE : RealizesMarking (chartFacet src) (chartFacet dst) e := by
    intro t x
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      have he : (e x).val = dst t i := hforward x t i hi
      rw [he]
      exact chart_mem dst t i
    · intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      have hv : dst t i = dst (t0 x) (i0 x) := hi
      have he : src t i = x.val := (hback _ _ _ _ hv).trans (h0 x)
      rw [←he]
      exact chart_mem src t i
  refine ⟨e,hE,?_⟩
  intro e' he'
  ext x
  apply Subtype.ext
  let t := t0 x
  let i := i0 x
  have hxt : x.val ∈ chartFacet src t := (h0 x) ▸ chart_mem src t i
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ((he' t x).mp hxt)
  have hij : i=j := by
    by_contra hij
    have hMemS : x.val ∈ chartFacet src (move j t) :=
      (h0 x) ▸ rank_stays_in_ridge src move hSR j i t hij
    have hMemD := (he' (move j t) x).mp hMemS
    exact rank_omitted dst move hDR j t (hj.symm ▸ hMemD)
  have hh : (e x).val = dst t i := rfl
  rw [hh,hij,hj]

/-- Marked graph reconstruction from distant square residues, adjacent
hexagonal residues, and spherical triangle links in the comparator. -/
theorem ranked_graph_reconstruction
    (src : V → Fin n ↪ X) (f : V → Finset Y) (move : Fin n → V → V)
    (hn : 2 ≤ n) (hCard : ∀ t, (f t).card = n) (hInj : Function.Injective f)
    (hS : ExactRidges src move) (hI : ∀ i, Function.Involutive (move i))
    (hM : ∀ t, Function.Injective (fun i => move i t))
    (hThinS : UniqueRidgeNeighbor (chartFacet src) n)
    (hThinD : UniqueRidgeNeighbor f n)
    (hSF : ∀ r i : Fin n, i ≠ r → ∀ t, src t i = src (move r t) i)
    (hSame : ∀ t u, (chartFacet src t ∩ chartFacet src u).card = n-1 ↔
      (f t ∩ f u).card = n-1)
    (hSq : DistantSquares (chartFacet src) move)
    (hHex : ConsecutiveHexagons move)
    (hSStar : StarsJoined (chartFacet src) n) (hDStar : StarsJoined f n)
    (hSphere : ∀ t C, C ⊆ f t → (f t \ C).card = 3 →
      TriangleSphereData (((Finset.univ.image f).filter (fun s => C ⊆ s)).image (fun s => s \ C))) :
    ∃! e : UsedLabel (chartFacet src) ≃ UsedLabel f,
      RealizesMarking (chartFacet src) f e := by
  have hAdj (t : V) (i : Fin n) : (f t ∩ f (move i t)).card = n-1 :=
    (hSame _ _).mp (exactRidge_card src move hS i t)
  obtain ⟨dst,hd,hDR⟩ := target_charts_of_marking f move hn hCard hAdj hThinD hM
  have hEq : chartFacet dst = f := funext hd
  subst f
  have hFar := squares_transport_far_ranks src dst move hS hDR hn hInj hSame hSq
  have hDF := synchronize_ranked_ridges dst move hDR hI hSphere hFar hHex
  exact glue_ranked_vertex_lift src dst move hS hDR
    (rank_moves_exhaust src move hn hS hThinS) hSame hSF hDF hSStar hDStar

#print axioms ranked_graph_reconstruction

end TruthMines.RankedReconstruction
