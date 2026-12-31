module

public import TruthMines.Results.TuranSlice.Charges
public import TruthMines.Results.TuranSlice.Selection

@[expose] public section

noncomputable section

namespace TruthMines.Results.TuranSlice

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {L S T : Finset V}
  {g : V → V} {r a t z c b : ℕ}

lemma pool_in (v : V) (m : v ∈ pool G S L g a) :
    v ∈ L ∧ (∀ x ∈ S, G.Adj x v) ∧ g v ∈ poor G S L g a := by
  obtain ⟨h,m⟩ := mem_filter.mp m
  exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2,m⟩

lemma candidate_limit (core : Core G L g r b t)
    (free : G.CliqueFree (r + 1)) (gap : 4*t < z*z) (sz : z ≤ b)
    (cl : G.IsClique (S : Set V)) (ct : G.IsClique (T : Set V))
    (tied : T ⊆ pool G S L g (richCut c b)) (small : T.card ≤ c) :
    S.card + T.card ≤ (poor G S L g (richCut c b)).card := by
  let q := richCut c b
  let D := poor G S L g q
  let R := L.image g \ D
  let F := T.biUnion (holes G L g)
  let C := fun i => cell (common G S L) g i \ F
  have bridge : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y :=
    fun x hx y hy => (pool_in _ (tied hy)).2.1 _ hx
  have losses : F.card ≤ c*(3*b) := by
    have h := sum_le_sum (s := T) (fun v hv => core.row v (pool_in _ (tied hv)).1)
    rw [sum_const_nat (fun _ _ => rfl)] at h
    exact (card_biUnion_le.trans h).trans (Nat.mul_le_mul_right _ small)
  have dense : ∀ i ∈ R, z ≤ (C i).card := by
    intro i hi
    apply enough_after
    obtain ⟨inL, out⟩ := mem_sdiff.mp hi
    have big : q ≤ (cell (common G S L) g i).card :=
      le_of_not_gt (fun lt => out (mem_filter.mpr ⟨inL,lt⟩))
    apply le_trans _ big
    unfold q richCut
    nlinarith
  have at_i : ∀ i ∈ R, ∀ v ∈ C i, v ∈ L ∧ g v = i := by
    intro i _ v hv
    obtain ⟨m,e⟩ := in_cell.mp (mem_sdiff.mp hv).1
    exact ⟨(mem_filter.mp m).1,e⟩
  have adj : ∀ i ∈ R, ∀ v ∈ C i, ∀ u ∈ S ∪ T, G.Adj u v := by
    intro i hi v hv u hu
    obtain ⟨m, out⟩ := mem_sdiff.mp hv
    obtain ⟨m,e⟩ := in_cell.mp m
    obtain ⟨vl, all⟩ := mem_filter.mp m
    rcases mem_union.mp hu with us | ut
    · exact all _ us
    · have diff : g u ≠ g v := by
        intro eq
        have r := (pool_in u (tied ut)).2.2
        rw [eq, e] at r
        exact (mem_sdiff.mp hi).2 r
      apply avoiding vl diff
      exact fun bad => out (mem_biUnion.mpr ⟨u,ut,bad⟩)
  have bound := extend_size free (together cl ct bridge) R C at_i adj dense
    (core.loss.trans_lt gap)
  rw [card_union_of_disjoint (apart bridge)] at bound
  have count : R.card + D.card = r := (card_sdiff_add_card_eq_card
    (show D ⊆ L.image g from filter_subset _ _)).trans core.count
  change S.card + T.card ≤ D.card
  omega

lemma safe_negative (h : Usable G a t z c b) (layer : Layer G r a t)
    (core : Core G (low G a b) g r b t) (gap : 4 * t < z * z)
    (pos : 0 < c) (free : G.CliqueFree (r+1)) : Safe G r a t c b g := by
  refine ⟨core.count,core.clean,core.loss,?_⟩
  intro S hs _ cl D U
  refine ⟨num_poor h layer core hs pos, deficit layer h core hs, ?_⟩
  intro T ht n ct
  exact candidate_limit core free gap (by have := h.1; omega) cl ct ht n

/-- An actual clique defeats every purported negative certificate. This
direction needs no bound on the edge count or structural promises. -/
lemma safe_positive (safe : Safe G r a t c b g) : G.CliqueFree (r+1) := by
  let L := low G a b
  let B := high G a b
  let q := richCut c b
  obtain ⟨count,clean,_,guard⟩ := safe
  intro Z hZ
  let S := Z \ L
  let T := Z ∩ L
  have cl := hZ.isClique
  have sz : S.card + T.card = r+1 := (card_sdiff_add_card_inter Z L).trans hZ.card_eq
  have st : S ⊆ B := by
    intro v hv
    exact in_high.mpr (lt_of_not_ge (fun e => (mem_sdiff.mp hv).2 (in_low.mpr e)))
  have l : T ⊆ L := inter_subset_right
  have zt : T ⊆ Z := inter_subset_left
  have zs : S ⊆ Z := sdiff_subset
  have inj : Set.InjOn g (T : Set V) := fun x hx y hy e =>
    by_contra fun ne => clean _ (l hx) _ (l hy) e (cl (zt hx) (zt hy) ne)
  have le : T.card ≤ r := by
    rw [← card_image_iff.mpr inj]
    exact (card_le_card (image_mono g l)).trans count.le
  have nonempty : S.Nonempty := card_pos.mp (by omega)
  let D := poor G S L g q
  let U := pool G S L g q
  obtain ⟨cap,_,limit⟩ := guard _ st nonempty (restrict zs cl)
  change D.card < S.card + c at cap
  change ∀ A ⊆ U, A.card ≤ c → G.IsClique (A : Set V) → S.card + A.card ≤ D.card at limit
  have marked : T ⊆ common G S L := by
    intro y hy
    exact mem_filter.mpr ⟨l hy,fun x hx => cl (zs hx) (zt hy) (fun e =>
      (mem_sdiff.mp hx).2 (e.symm ▸ l hy))⟩
  have misses : T \ U ⊆ T := sdiff_subset
  have rem : (T \ U).card ≤ (L.image g \ D).card := by
    apply card_le_card_of_injOn g
    · intro v hv
      obtain ⟨m,out⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ (l m), fun e =>
        out (mem_filter.mpr ⟨marked m,e⟩)⟩
    · exact fun _ hx _ hy e => inj (misses hx) (misses hy) e
  have balance : (L.image g \ D).card + D.card = r := by
    rw [card_sdiff_add_card_eq_card (show D ⊆ L.image g from filter_subset _ _)]
    exact count
  have cut := card_sdiff_add_card_inter T U
  obtain ⟨A, sa, ca⟩ := exists_subset_card_eq (show min c (T ∩ U).card ≤
      (T ∩ U).card from min_le_right _ _)
  have upper := limit A (sa.trans inter_subset_right) (ca.le.trans (min_le_left _ _))
    (restrict (sa.trans (inter_subset_left.trans zt)) cl)
  omega

lemma criterion_layer : Claim.criterion := by
  intro V finite order G r a t z c B R A w hr ha hc gap layer scales acc
  constructor
  · intro free
    obtain ⟨f,_,cost,part,small⟩ := stable V G r a t z hr layer free gap
    have wit : Witness G f a t z := ⟨cost,part,small⟩
    refine ⟨scale_exists wit scales, ?_⟩
    intro i hi value
    exact safe_negative value layer (recover wit value ha gap free (acc i hi)) gap hc free
  · rintro ⟨⟨i,hi,value⟩,ok⟩
    exact safe_positive (ok i hi value)

end TruthMines.Results.TuranSlice
