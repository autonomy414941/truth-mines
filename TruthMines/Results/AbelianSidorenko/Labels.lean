module

public import TruthMines.Results.AbelianSidorenko.Rigidity
public import TruthMines.Results.AbelianSidorenko.RankLayer.Coefficients

@[expose] public section

/-!
Each endpoint gets one coordinate in a binary vector space. A rainbow
reassignment of the 66 differences must carry any four-cycle to a set of
four distinct edges with even incidence at each endpoint. Such a set is
itself a four-cycle. This gives a permutation of the 33 cycles, which
fixes them by rigidity of their intersection graph.
-/

open OAI.SidorenkoCounterexample Finset
namespace AbelianSidorenko

abbrev Bits := PatternVertex → ZMod 2
abbrev Draw (G : Type) := (Fin 13 → G) × (Fin 22 → G)
def obs {G : Type} [Sub G] (x : Draw G) (k : ActCorner) : G :=
  x.1 (cornerPoint k) - x.2 k.1

def basisDraw : Draw Bits :=
  (fun i v => if v = .inl i then 1 else 0, fun j v => if v = .inr j then 1 else 0)

lemma bit_neg (x : Bits) : -x = x := by
  funext v
  exact (by decide : ∀ z : ZMod 2, -z = z) (x v)

private lemma endpoints {k l : ActCorner} (h : cornerPoint k = cornerPoint l)
    (h' : k.1 = l.1) : k = l := by
  rcases k with ⟨j,a⟩
  rcases l with ⟨j',b⟩
  change j = j' at h'
  subst j'
  exact Prod.ext rfl (faceVertex_injective j h)

lemma distinct_tags : Function.Injective (obs basisDraw) := by
  intro k l h
  have hp := congrFun h (.inl (cornerPoint k))
  have hf := congrFun h (.inr k.1)
  simp [obs,basisDraw] at hp hf
  exact endpoints hp hf

private lemma cycle_zero (x : Draw Bits) (e : Fin 33) :
    ∑ k ∈ pairCorners e, obs x k = 0 := by
  have ep (i : Fin 2) := facePair_endpoints (pairFace e i) (faceSlot e i)
  simp_rw [faceSlot_correct] at ep
  have h (z : Bits) : z + z = 0 := by simpa only [bit_neg] using add_neg_cancel z
  rw [← pairCorner_image, sum_image (pairCorner_inj e).injOn, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, pairCorner, obs, cornerPoint, ite_true, ite_false,
    one_ne_zero, ← (ep 0).1, ← (ep 0).2, ← (ep 1).1, ← (ep 1).2]
  rw [← add_sub_add_comm, ← add_sub_add_comm, h, h, sub_zero, h]

private lemma has_mate {V : Type} [DecidableEq V] (f : ActCorner → V)
    (S : Finset ActCorner)
    (h : ∀ v, ∑ k ∈ S, (if v = f k then (1:ZMod 2) else 0) = 0)
    (k : ActCorner) (hk : k ∈ S) : ∃ l ∈ S, k ≠ l ∧ f k = f l := by
  by_contra! hno
  have he := h (f k)
  rw [sum_eq_single_of_mem k hk] at he
  · simp at he
  · intro l hl hn
    simp [hno l hl hn.symm]

private lemma small_image {V : Type} [DecidableEq V] (f : ActCorner → V)
    (S : Finset ActCorner) (hs : S.card = 4)
    (h : ∀ k ∈ S, ∃ l ∈ S, k ≠ l ∧ f k = f l) : (S.image f).card ≤ 2 := by
  have htwo : ∑ _v ∈ S.image f, 2 ≤ ∑ v ∈ S.image f, ∑ k ∈ S with f k = v, 1 := by
    refine sum_le_sum fun v hv => ?_
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    obtain ⟨l,hl,hne,hf⟩ := h k hk
    simp only [sum_const, smul_eq_mul, mul_one]
    exact one_lt_card.mpr ⟨k,mem_filter.mpr ⟨hk,rfl⟩,l,mem_filter.mpr ⟨hl,hf.symm⟩,hne⟩
  rw [sum_fiberwise_of_maps_to (fun k hk => mem_image_of_mem f hk)] at htwo
  simp [hs] at htwo
  omega

set_option maxHeartbeats 4000000 in
private lemma member (e : Fin 33) (k : ActCorner) :
    k ∈ pairCorners e ↔ cornerPoint k ∈ pairVertices e ∧ pairVertices e ⊆ faces k.1 := by
  rw [pairCorners_table]
  exact (by decide +kernel : ∀ i j, j ∈ pairCornerTable i ↔
    cornerPoint j ∈ pairVertices i ∧ pairVertices i ⊆ faces j.1) e k

private lemma recover_cycle (S : Finset ActCorner) (hs : S.card = 4)
    (hz : ∑ k ∈ S, obs basisDraw k = 0) : ∃ e, S = pairCorners e := by
  have hp := has_mate cornerPoint S (fun v => by
    simpa [Finset.sum_apply, obs, basisDraw] using congrFun hz (.inl v))
  have hf := has_mate Prod.fst S (fun v => by
    simpa [Finset.sum_apply, obs, basisDraw] using congrFun hz (.inr v))
  let P := S.image cornerPoint
  have hP : P.card ≤ 2 := small_image _ _ hs hp
  have hface (k : ActCorner) (hk : k ∈ S) : P ⊆ faces k.1 ∧ P.card = 2 := by
    obtain ⟨l,hl,hne,hkl⟩ := hf k hk
    have hn : cornerPoint k ≠ cornerPoint l := fun he => hne (endpoints he hkl)
    have hsub : {cornerPoint k, cornerPoint l} ⊆ P := by
      exact insert_subset (mem_image_of_mem _ hk) (singleton_subset_iff.mpr (mem_image_of_mem _ hl))
    have hcard : ({cornerPoint k, cornerPoint l} : Finset _).card = 2 := by simp [hn]
    rw [← eq_of_subset_of_card_le hsub (hP.trans_eq hcard.symm)]
    refine ⟨insert_subset (faceVertex_mem _ _) (singleton_subset_iff.mpr ?_),hcard⟩
    rw [hkl]
    exact faceVertex_mem _ _
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨e,he⟩ := modelPair_all P (mem_biUnion.mpr
    ⟨k.1,mem_univ _,mem_powersetCard.mpr (hface k hk)⟩)
  refine ⟨e,eq_of_subset_of_card_le ?_ (by rw [pairCorners_card,hs])⟩
  intro l hl
  rw [member, he]
  exact ⟨mem_image_of_mem _ hl, (hface l hl).1⟩

set_option maxHeartbeats 4000000 in
private lemma common (i j : Fin 33) :
    (pairCorners i ∩ pairCorners j).Nonempty ↔ ∃ a b, pairFace i a = pairFace j b := by
  rw [pairCorners_table, pairCorners_table]
  exact (by decide +kernel : ∀ e f, (pairCornerTable e ∩ pairCornerTable f).Nonempty ↔
    ∃ a b, pairFace e a = pairFace f b) i j

set_option maxHeartbeats 4000000 in
private lemma pair_inj : Function.Injective pairCorners := by
  simp_rw [Function.Injective, pairCorners_table]
  decide +kernel

theorem rigid_tags (x : Draw Bits) (σ : ActCorner ≃ ActCorner)
    (h : ∀ k, obs x k = obs basisDraw (σ k)) (k : ActCorner) : σ k = k := by
  have he (e : Fin 33) : ∃ f, (pairCorners e).image σ = pairCorners f := by
    apply recover_cycle
    · rw [card_image_of_injective _ σ.injective, pairCorners_card]
    rw [sum_image σ.injective.injOn]
    simp_rw [← h]
    exact cycle_zero x e
  choose p hp using he
  have hinj : Function.Injective p := by
    intro i j hij
    apply pair_inj
    exact (image_injective σ.injective) (by rw [hp, hp, hij])
  let π := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj)
  have heq (e : Fin 33) : (pairCorners e).image σ = pairCorners (π e) := hp e
  have fixed (e : Fin 33) : (pairCorners e).image σ = pairCorners e := by
    rw [heq, pair_rigid π _ e]
    intro i j
    rw [← common, ← common, ← heq, ← heq, ← image_inter _ _ σ.injective, image_nonempty]
  have hm (e : Fin 33) (hk : k ∈ pairCorners e) : σ k ∈ pairCorners e := by
    rw [← fixed e]
    exact mem_image_of_mem _ hk
  have := mem_inter.mpr ⟨hm _ (cornerPairL_mem k),hm _ (cornerPairR_mem k)⟩
  rwa [pairCorners_inter,mem_singleton] at this

end AbelianSidorenko
