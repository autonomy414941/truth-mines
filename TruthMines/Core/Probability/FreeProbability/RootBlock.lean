/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.Pairings
public import Mathlib.Combinatorics.Enumerative.Composition

/-! # Decomposition of noncrossing partitions at the first block

The left endpoints of a positive composition form exactly the block of
the initial point. Its open gaps carry independent noncrossing partitions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability.RootBlock
variable {n : ℕ}

/-- The initial point of each consecutive component. -/
def start (c : Composition n) (i : Fin c.length) : Fin n :=
  c.embedding i ⟨0,c.one_le_blocksFun i⟩

theorem index_start (c : Composition n) (i : Fin c.length) :
    c.index (start c i)=i := c.index_embedding _ _

/-- The block of starts, which will contain the initial point. -/
def rootSet (c : Composition n) : Finset (Fin n) :=
  univ.image (start c)

/-- The open part of an individual component, excluding its start. -/
def gapSet (c : Composition n) (i : Fin c.length) : Finset (Fin n) :=
  univ.filter (fun x=>c.index x=i ∧ 0<(c.invEmbedding x:ℕ))

theorem start_value (c : Composition n) (i : Fin c.length) :
    (start c i : ℕ)=c.sizeUpTo i := by simp [start]

theorem rootSet_mem (c : Composition n) (x : Fin n) :
    x∈rootSet c ↔ (c.invEmbedding x:ℕ)=0 := by
  rw [rootSet,mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact c.invEmbedding_comp _ _
  · intro hx
    refine ⟨c.index x,mem_univ _,?_⟩
    unfold start
    have h : (⟨0,c.one_le_blocksFun (c.index x)⟩ : Fin (c.blocksFun (c.index x)))=
        c.invEmbedding x := Fin.ext hx.symm
    rw [h,c.embedding_comp_inv]

theorem rootSet_card (c : Composition n) : (rootSet c).card=c.length := by
  rw [rootSet,Finset.card_image_of_injective]
  · simp
  · intro i j h
    simpa only [index_start] using congrArg c.index h

theorem rootSet_zero (c : Composition n) (hn : 0<n) : (⟨0,hn⟩ : Fin n)∈rootSet c := by
  have hc : 0<c.length := c.length_pos_iff.mpr hn
  refine mem_image.mpr ⟨⟨0,hc⟩,mem_univ _,?_⟩
  apply Fin.ext
  simp [start_value]

theorem gapSet_mem (c : Composition n) (i : Fin c.length) (x : Fin n) :
    x∈gapSet c i ↔ c.index x=i ∧ x∉rootSet c := by
  simp only [gapSet,mem_filter,mem_univ,true_and,rootSet_mem]
  omega

theorem gapSet_interval (c : Composition n) (i : Fin c.length) {x y z : Fin n}
    (hx : x∈gapSet c i) (hz : z∈gapSet c i) (hxy : x<y) (hyz : y<z) :
    y∈gapSet c i := by
  rw [gapSet_mem] at hx hz ⊢
  have hxL := (c.mem_range_embedding_iff.mp (c.mem_range_embedding_iff'.mpr hx.1.symm)).1
  have hzU := (c.mem_range_embedding_iff.mp (c.mem_range_embedding_iff'.mpr hz.1.symm)).2
  have hyRange : y∈Set.range (c.embedding i) :=
    c.mem_range_embedding_iff.mpr ⟨hxL.trans (le_of_lt ((show (x:ℕ)<(y:ℕ) from hxy))),((show (y:ℕ)<(z:ℕ) from hyz)).trans hzU⟩
  have hyI := (c.mem_range_embedding_iff'.mp hyRange).symm
  refine ⟨hyI,?_⟩
  rw [rootSet_mem,c.coe_invEmbedding,hyI]
  omega

theorem gapSet_card (c : Composition n) (i : Fin c.length) :
    (gapSet c i).card=c.blocksFun i-1 := by
  let t : Finset (Fin (c.blocksFun i)) := univ.filter (fun x=>(x:ℕ)≠0)
  have ht : t.map (c.embedding i).toEmbedding=gapSet c i := by
    ext x
    rw [mem_map,gapSet_mem]
    constructor
    · rintro ⟨j,hj,rfl⟩
      refine ⟨c.index_embedding _ _,?_⟩
      rw [rootSet_mem]
      change (c.invEmbedding (c.embedding i j):ℕ)≠0
      rw [c.invEmbedding_comp]
      simpa [t] using hj
    · rintro ⟨hi,hroot⟩
      have hj : (c.invEmbedding x:ℕ)≠0 := by simpa [rootSet_mem] using hroot
      have he := c.embedding_comp_inv x
      cases hi
      exact ⟨c.invEmbedding x,by simpa [t] using hj,he⟩
  rw [← ht,card_map]
  have hz : 0<c.blocksFun i := c.one_le_blocksFun i
  have he : t=(univ : Finset (Fin (c.blocksFun i))).erase ⟨0,hz⟩ := by
    ext x
    simp [t,Fin.ext_iff]
  rw [he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

/-- A genuine composition is recovered from its starts. -/
theorem rootSet_boundary (c : Composition n) (x : Fin n) :
    x∈rootSet c ↔ x.castSucc∈c.boundaries := by
  rw [rootSet,mem_image,Composition.boundaries,mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    refine ⟨i.castSucc,mem_univ _,?_⟩
    apply Fin.ext
    change c.sizeUpTo i=(start c i:ℕ)
    exact (start_value c i).symm
  · rintro ⟨j,_,hj⟩
    have hjv : c.sizeUpTo j=(x:ℕ) := congrArg Fin.val hj
    have hjlt : (j:ℕ)<c.length := by
      by_contra! h
      rw [c.sizeUpTo_ofLength_le _ h] at hjv
      omega
    refine ⟨⟨j,hjlt⟩,mem_univ _,?_⟩
    apply Fin.ext
    rw [start_value]
    exact hjv

theorem rootSet_injective : Function.Injective (rootSet (n:=n)) := by
  intro c d h
  apply (compositionEquiv n).injective
  apply CompositionAsSet.ext
  ext x
  by_cases hx : (x:ℕ)=n
  · have he : x=Fin.last n := Fin.ext hx
    subst x
    exact ⟨fun _=>d.toCompositionAsSet.getLast_mem,fun _=>c.toCompositionAsSet.getLast_mem⟩
  · let y : Fin n := ⟨x,by omega⟩
    have hy : y.castSucc=x := Fin.ext rfl
    change x∈c.boundaries ↔ x∈d.boundaries
    rw [← hy,← rootSet_boundary,← rootSet_boundary,h]

def fromRoot (B : Finset (Fin n)) (hn : 0<n) (hB : (⟨0,hn⟩ : Fin n)∈B) :
    Composition n :=
  ({ boundaries := insert (Fin.last n) (B.map Fin.castSuccEmb)
     zero_mem := by
       apply mem_insert_of_mem
       exact mem_map.mpr ⟨⟨0,hn⟩,hB,rfl⟩
     getLast_mem := mem_insert_self _ _ } : CompositionAsSet n).toComposition

theorem fromRoot_spec (B : Finset (Fin n)) (hn : 0<n) (hB : (⟨0,hn⟩ : Fin n)∈B) :
    rootSet (fromRoot B hn hB)=B := by
  ext x
  rw [rootSet_boundary,fromRoot,CompositionAsSet.toComposition_boundaries,mem_insert,mem_map]
  have hne : x.castSucc≠Fin.last n := by
    intro h
    have he := congrArg Fin.val h
    change (x:ℕ)=n at he
    omega
  simp only [hne,false_or]
  constructor
  · rintro ⟨y,hy,he⟩
    exact (Fin.castSucc_injective _ he) ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩


abbrev GapFamily (c : Composition n) := ∀ i : Fin c.length, NCPartition (gapSet c i)

def gluedParts (c : Composition n) (f : GapFamily c) : Finset (Finset (Fin n)) :=
  insert (rootSet c) (univ.biUnion (fun i=>(f i).val.parts))

theorem gapPart_not_root (c : Composition n) (f : GapFamily c) (i : Fin c.length)
    {B : Finset (Fin n)} (hB : B∈(f i).val.parts) :
    B≠rootSet c := by
  obtain ⟨x,hx⟩ := (f i).val.nonempty_of_mem_parts hB
  have hgap := (gapSet_mem c i x).mp ((f i).val.subset hB hx)
  intro h
  exact hgap.2 (h ▸ hx)

theorem gapParts_disjoint (c : Composition n) (f : GapFamily c) {i j : Fin c.length}
    (hij : i≠j) : Disjoint (f i).val.parts (f j).val.parts := by
  rw [Finset.disjoint_left]
  intro B hB hB'
  obtain ⟨x,hx⟩ := (f i).val.nonempty_of_mem_parts hB
  have hi := ((gapSet_mem c i x).mp ((f i).val.subset hB hx)).1
  have hj := ((gapSet_mem c j x).mp ((f j).val.subset hB' hx)).1
  exact hij (hi.symm.trans hj)

def gluePartition (c : Composition n) (hn : 0<n) (f : GapFamily c) :
    Finpartition (univ : Finset (Fin n)) := by
  refine Finpartition.ofExistsUnique (gluedParts c f) (by simp) ?_ ?_
  · intro x _
    by_cases hx : x∈rootSet c
    · refine ⟨rootSet c,⟨mem_insert_self _ _,hx⟩,?_⟩
      intro B hB
      rcases mem_insert.mp hB.1 with h|h
      · exact h
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact False.elim (((gapSet_mem c i x).mp ((f i).val.subset hi hB.2)).2 hx)
    · let i := c.index x
      have hg : x∈gapSet c i := (gapSet_mem _ _ _).mpr ⟨rfl,hx⟩
      refine ⟨(f i).val.part x,⟨mem_insert_of_mem (mem_biUnion.mpr
        ⟨i,mem_univ _,(f i).val.part_mem.mpr hg⟩),(f i).val.mem_part hg⟩,?_⟩
      intro B hB
      rcases mem_insert.mp hB.1 with he|he
      · exact False.elim (hx (he ▸ hB.2))
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
      have hi := ((gapSet_mem c j x).mp ((f j).val.subset hj hB.2)).1
      change i=j at hi
      subst j
      exact ((f i).val.part_eq_of_mem hj hB.2).symm
  · intro h
    rcases mem_insert.mp h with he|he
    · have hz := rootSet_zero c hn
      rw [← he] at hz
      simp at hz
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
      exact (f i).val.ne_empty hi rfl

theorem gluePartition_parts (c : Composition n) (hn : 0<n) (f : GapFamily c) :
    (gluePartition c hn f).parts=gluedParts c f := rfl

def glue (c : Composition n) (hn : 0<n) (f : GapFamily c) :
    NCPartition (univ : Finset (Fin n)) := by
  refine ⟨gluePartition c hn f,?_⟩
  rw [nc_blocks_iff]
  intro B C hB hC a b x y ha hx hb hy hab hbx hxy
  rw [gluePartition_parts,gluedParts,mem_insert] at hB hC
  rcases hB with rfl|hB
  · rcases hC with rfl|hC
    · rfl
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hC
      have hgap := gapSet_interval c i ((f i).val.subset hi hb) ((f i).val.subset hi hy) hbx hxy
      exact False.elim (((gapSet_mem c i x).mp hgap).2 hx)
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hB
    have hgap := gapSet_interval c i ((f i).val.subset hi ha) ((f i).val.subset hi hx) hab hbx
    rcases hC with rfl|hC
    · exact False.elim (((gapSet_mem c i b).mp hgap).2 hb)
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hC
      have he := ((gapSet_mem c i b).mp hgap).1.symm.trans
        ((gapSet_mem c j b).mp ((f j).val.subset hj hb)).1
      subst j
      exact (nc_blocks_iff _).mp (f i).property hi hj ha hx hb hy hab hbx hxy

theorem glue_root (c : Composition n) (hn : 0<n) (f : GapFamily c) :
    (glue c hn f).val.part ⟨0,hn⟩=rootSet c :=
  (gluePartition c hn f).part_eq_of_mem (mem_insert_self _ _) (rootSet_zero c hn)

theorem glued_restrict_parts (c : Composition n) (hn : 0<n) (f : GapFamily c)
    (i : Fin c.length) :
    ((glue c hn f).val.restrict (subset_univ (gapSet c i))).parts=(f i).val.parts := by
  have hclosed : ∀ B∈(glue c hn f).val.parts,(B∩gapSet c i).Nonempty→B⊆gapSet c i := by
    intro B hB hne
    obtain ⟨x,hx⟩ := hne
    have hxB := (mem_inter.mp hx).1
    have hxG := (mem_inter.mp hx).2
    change B∈gluedParts c f at hB
    rcases mem_insert.mp hB with rfl|hB
    · exact False.elim (((gapSet_mem c i x).mp hxG).2 hxB)
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hB
    have he := ((gapSet_mem c i x).mp hxG).1.symm.trans
      ((gapSet_mem c j x).mp ((f j).val.subset hj hxB)).1
    subst j
    exact (f i).val.subset hj
  rw [restrict_parts_closed _ _ hclosed]
  ext B
  rw [mem_filter]
  constructor
  · rintro ⟨hB,hsub⟩
    change B∈gluedParts c f at hB
    rcases mem_insert.mp hB with rfl|hB
    · have hx := rootSet_zero c hn
      exact False.elim (((gapSet_mem c i _).mp (hsub hx)).2 hx)
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hB
    obtain ⟨x,hx⟩ := (f j).val.nonempty_of_mem_parts hj
    have he := ((gapSet_mem c i x).mp (hsub hx)).1.symm.trans
      ((gapSet_mem c j x).mp ((f j).val.subset hj hx)).1
    subst j
    exact hj
  · intro hB
    exact ⟨mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,hB⟩),(f i).val.subset hB⟩


def ofPartition (P : NCPartition (univ : Finset (Fin n))) (hn : 0<n) : Composition n :=
  fromRoot (P.val.part ⟨0,hn⟩) hn (P.val.mem_part (mem_univ _))

theorem ofPartition_root (P : NCPartition (univ : Finset (Fin n))) (hn : 0<n) :
    rootSet (ofPartition P hn)=P.val.part ⟨0,hn⟩ :=
  fromRoot_spec _ _ _

theorem same_gap_of_mem_block (P : NCPartition (univ : Finset (Fin n))) (hn : 0<n)
    {B : Finset (Fin n)} (hB : B∈P.val.parts) (hBroot : B≠P.val.part ⟨0,hn⟩)
    {x y : Fin n} (hx : x∈B) (hy : y∈B) :
    (ofPartition P hn).index x=(ofPartition P hn).index y := by
  let c := ofPartition P hn
  let z0 : Fin n := ⟨0,hn⟩
  have hzroot : z0∈rootSet c := rootSet_zero c hn
  have hroot (v : Fin n) (hv : v∈B) : v∉rootSet c := by
    rw [ofPartition_root]
    intro h
    exact hBroot (P.val.eq_of_mem_parts hB (P.val.part_mem.mpr (mem_univ _)) hv h)
  have hcross {u v : Fin n} (hu : u∈B) (hv : v∈B) (hij : c.index u<c.index v) : False := by
    let z := start c (c.index v)
    have hz : z∈rootSet c := mem_image.mpr ⟨c.index v,mem_univ _,rfl⟩
    have hu0 : z0<u := by
      have hh : u≠z0 := fun he=>hroot u hu (he.symm ▸ hzroot)
      apply lt_of_le_of_ne (show z0≤u from Nat.zero_le _)
      exact hh.symm
    have huU := c.lt_sizeUpTo_index_succ u
    have hzL : c.sizeUpTo (c.index u).succ≤c.sizeUpTo (c.index v) :=
      c.monotone_sizeUpTo (Nat.succ_le_of_lt hij)
    have huz : u<z := by
      change (u:ℕ)<(z:ℕ)
      rw [start_value]
      exact huU.trans_le hzL
    have hvG : 0<(c.invEmbedding v:ℕ) := by
      exact Nat.pos_of_ne_zero (fun h=>hroot v hv ((rootSet_mem c v).mpr h))
    have hzv : z<v := by
      change (z:ℕ)<(v:ℕ)
      rw [start_value]
      rw [c.coe_invEmbedding] at hvG
      omega
    have hza : z∈P.val.part z0 := by rwa [← ofPartition_root]
    have hzEq := P.val.part_eq_of_mem (P.val.part_mem.mpr (mem_univ z0)) hza
    have huEq := P.val.part_eq_of_mem hB hu
    have hvEq := P.val.part_eq_of_mem hB hv
    have he := P.property (mem_univ z0) (mem_univ u) (mem_univ z) (mem_univ v)
      hu0 huz hzv hzEq.symm (huEq.trans hvEq.symm)
    exact hBroot (huEq.symm.trans he.symm)
  apply le_antisymm
  · exact le_of_not_gt (fun h=>hcross hy hx h)
  · exact le_of_not_gt (fun h=>hcross hx hy h)

theorem partition_gap_closed (P : NCPartition (univ : Finset (Fin n))) (hn : 0<n)
    (i : Fin (ofPartition P hn).length) :
    ∀ B∈P.val.parts,(B∩gapSet (ofPartition P hn) i).Nonempty→
      B⊆gapSet (ofPartition P hn) i := by
  let c := ofPartition P hn
  intro B hB hne
  obtain ⟨x,hx⟩ := hne
  have hxB := (mem_inter.mp hx).1
  have hxG := (gapSet_mem c i x).mp (mem_inter.mp hx).2
  have hneB : B≠P.val.part ⟨0,hn⟩ := by
    rw [← ofPartition_root]
    intro h; exact hxG.2 (h ▸ hxB)
  intro y hy
  apply (gapSet_mem c i y).mpr
  refine ⟨(same_gap_of_mem_block P hn hB hneB hy hxB).trans hxG.1,?_⟩
  rw [ofPartition_root]
  intro h
  exact hneB (P.val.eq_of_mem_parts hB (P.val.part_mem.mpr (mem_univ _)) hy h)

def split (P : NCPartition (univ : Finset (Fin n))) (hn : 0<n) :
    GapFamily (ofPartition P hn) := by
  intro i
  let t := gapSet (ofPartition P hn) i
  refine ⟨P.val.restrict (subset_univ t),?_⟩
  rw [nc_blocks_iff]
  intro B C hB hC a b x y ha hx hb hy hab hbx hxy
  rw [restrict_parts_closed _ _ (partition_gap_closed P hn i),mem_filter] at hB hC
  exact (nc_blocks_iff _).mp P.property hB.1 hC.1 ha hx hb hy hab hbx hxy

theorem glue_split (P : NCPartition (univ : Finset (Fin n))) (hn : 0<n) :
    glue (ofPartition P hn) hn (split P hn)=P := by
  let c := ofPartition P hn
  apply Subtype.ext
  apply Finpartition.ext
  ext B
  change B∈gluedParts c (split P hn) ↔ B∈P.val.parts
  rw [gluedParts,mem_insert,mem_biUnion,ofPartition_root]
  constructor
  · rintro (rfl|⟨i,_,hi⟩)
    · exact P.val.part_mem.mpr (mem_univ _)
    · change B∈(P.val.restrict (subset_univ (gapSet c i))).parts at hi
      rw [restrict_parts_closed _ _ (partition_gap_closed P hn i),mem_filter] at hi
      exact hi.1
  · intro hB
    by_cases he : B=P.val.part ⟨0,hn⟩
    · exact Or.inl he
    · obtain ⟨x,hx⟩ := P.val.nonempty_of_mem_parts hB
      have hxR : x∉rootSet c := by
        rw [ofPartition_root]
        intro h
        exact he (P.val.eq_of_mem_parts hB (P.val.part_mem.mpr (mem_univ _)) hx h)
      have hxG : x∈gapSet c (c.index x) := (gapSet_mem c _ x).mpr ⟨rfl,hxR⟩
      refine Or.inr ⟨c.index x,mem_univ _,?_⟩
      change B∈(P.val.restrict (subset_univ (gapSet c (c.index x)))).parts
      rw [restrict_parts_closed _ _ (partition_gap_closed P hn _),mem_filter]
      exact ⟨hB,partition_gap_closed P hn _ B hB ⟨x,mem_inter.mpr ⟨hx,hxG⟩⟩⟩

theorem glue_bijective (hn : 0<n) :
    Function.Bijective (fun x : Σ c : Composition n, GapFamily c=>glue x.1 hn x.2) := by
  constructor
  · rintro ⟨c,f⟩ ⟨d,g⟩ he
    have hc : c=d := rootSet_injective (by
      change glue c hn f=glue d hn g at he
      rw [← glue_root c hn f,← glue_root d hn g,he])
    subst d
    congr 1
    funext i
    apply Subtype.ext
    apply Finpartition.ext
    rw [← glued_restrict_parts c hn f i,← glued_restrict_parts c hn g i]
    exact congrArg (fun P : NCPartition (univ : Finset (Fin n))=>
      (P.val.restrict (subset_univ (gapSet c i))).parts) he
  · intro P
    exact ⟨⟨ofPartition P hn,split P hn⟩,glue_split P hn⟩

/-- The full root-block decomposition, with the gaps indexed by an actual
positive composition of the word length. -/
def rootDecomposition (hn : 0<n) :
    (Σ c : Composition n,GapFamily c)≃NCPartition (univ : Finset (Fin n)) :=
  Equiv.ofBijective _ (glue_bijective hn)

theorem glue_weight (c : Composition n) (hn : 0<n) (f : GapFamily c)
    (w : Finset (Fin n)→ℂ) :
    (∏ B∈(glue c hn f).val.parts,w B)=w (rootSet c)*∏ i,∏ B∈(f i).val.parts,w B := by
  change ∏ B∈gluedParts c f,w B=_
  rw [gluedParts,prod_insert]
  · rw [prod_biUnion]
    intro i _ j _ hij
    exact gapParts_disjoint c f hij
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact gapPart_not_root c f i hi rfl

/-- Root block factorization of any multiplicative weight on actual
noncrossing partitions. Each complementary gap is summed independently. -/
theorem sum_root_weights (hn : 0<n) (w : Finset (Fin n)→ℂ) :
    (∑ P : NCPartition (univ : Finset (Fin n)),∏ B∈P.val.parts,w B)=
      ∑ c : Composition n,w (rootSet c)*∏ i,∑ Q : NCPartition (gapSet c i),∏ B∈Q.val.parts,w B := by
  calc
    _ = ∑ x : Σ c : Composition n,GapFamily c,∏ B∈(glue x.1 hn x.2).val.parts,w B := by
      symm
      exact Fintype.sum_equiv (rootDecomposition hn) _ _ (fun _=>rfl)
    _ = _ := by
      simp only [glue_weight,Fintype.sum_sigma]
      apply sum_congr rfl
      intro c _
      rw [← mul_sum, Fintype.prod_sum]

end TruthMines.Core.Probability.FreeProbability.RootBlock
