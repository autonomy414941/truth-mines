module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterReplayRoot
public import TruthMines.Core.Complexity.SubexponentialSAT.IncidenceSlots

/-! Exact bridge between the signed-literal representation of the
actual replay machine and the signed pairs used to evaluate a sparse
leaf. No satisfiability or width is lost in reindexing. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset Sparsification
open scoped Classical

theorem unindexedFamily_width {d k : ℕ} {F : ClauseFamily (Fin (2*d))}
    (hw : ∀ c∈F,c.card≤k) : ∀ c∈unindexedFamily F,c.card≤k := by
  intro c hc
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hc
  simpa using hw f hf

theorem mem_unindexedClause {d : ℕ} (c : Finset (Fin (2*d))) (l : Fin d×Bool) :
    l∈c.map (signedIndex d).symm.toEmbedding ↔ signedIndex d l∈c := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := mem_map.mp h
    have h' : (signedIndex d).symm i=l := he
    rw [← h',(signedIndex d).apply_symm_apply]
    exact hi
  · intro h
    exact mem_map.mpr ⟨signedIndex d l,h,(signedIndex d).symm_apply_apply _⟩

theorem unindexedFamily_occ {d C : ℕ} {F : ClauseFamily (Fin (2*d))}
    (h : ∀ l : Fin (2*d),(F.filter fun c => l∈c).card≤C) :
    ∀ l : Fin d×Bool,((unindexedFamily F).filter fun c => l∈c).card≤C := by
  intro l
  have he : (unindexedFamily F).filter (fun c => l∈c) =
      (F.filter fun c => signedIndex d l∈c).image (fun c => c.map (signedIndex d).symm.toEmbedding) := by
    ext c
    simp only [unindexedFamily,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨f,hf,rfl⟩,hl⟩
      exact ⟨f,⟨hf,(mem_unindexedClause f l).mp hl⟩,rfl⟩
    · rintro ⟨f,⟨hf,hl⟩,rfl⟩
      exact ⟨⟨f,hf,rfl⟩,(mem_unindexedClause f l).mpr hl⟩
  rw [he]
  exact card_image_le.trans (h _)

theorem covers_indexed {d : ℕ} (G : ClauseFamily (Fin d×Bool)) (T : Finset (Fin d×Bool)) :
    Covers (indexedFamily G) (T.map (signedIndex d).toEmbedding) ↔ Covers G T := by
  constructor
  · intro h c hc
    obtain ⟨i,hi,ht⟩ := h (c.map (signedIndex d).toEmbedding) (mem_image.mpr ⟨c,hc,rfl⟩)
    obtain ⟨l,hl,hle⟩ := mem_map.mp hi
    obtain ⟨r,hr,hre⟩ := mem_map.mp ht
    exact ⟨l,hl,((signedIndex d).injective (hle.trans hre.symm)).symm ▸ hr⟩
  · intro h c hc
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hc
    obtain ⟨l,hl,ht⟩ := h f hf
    exact ⟨signedIndex d l,mem_map.mpr ⟨l,hl,rfl⟩,mem_map.mpr ⟨l,ht,rfl⟩⟩

theorem covers_unindexed {d : ℕ} (F : ClauseFamily (Fin (2*d))) (T : Finset (Fin d×Bool)) :
    Covers F (T.map (signedIndex d).toEmbedding) ↔ Covers (unindexedFamily F) T := by
  simpa only [indexed_unindexed] using covers_indexed (unindexedFamily F) T

theorem indexedFamily_nonempty {d : ℕ} {G : ClauseFamily (Fin d×Bool)}
    (h : ∀ c∈G,c.Nonempty) : ∀ c∈indexedFamily G,c.Nonempty := by
  intro c hc
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hc
  obtain ⟨l,hl⟩ := h f hf
  exact ⟨signedIndex d l,mem_map.mpr ⟨l,hl,rfl⟩⟩

theorem wordOfBits_bitsOfMask {D : ℕ} (H : Finset (Fin D)) :
    RegisterReplay.wordOfBits (bitsOfMask H)=wordOfMask H := by
  unfold RegisterReplay.wordOfBits bitsOfMask wordOfMask
  rw [List.map_ofFn]
  congr 1
  funext i
  by_cases hi : i∈H <;> simp [hi]

theorem replayWords_sat {a d k : ℕ} (ha : 1<a) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) (hn : ∀ c∈G,c.Nonempty)
    (T : Tree (thresholdFor a) (prune (indexedFamily G))) :
    (∃ x : Fin d→Bool,Covers G (trueLiterals x)) ↔
      ∃ xs∈validWords (introBudget a k*(2*d)) (k*(2*d)/a),
        ∃ F,treeReplay T (RegisterReplay.wordOfBits xs)=some F ∧
          ∃ x : Fin d→Bool,Covers (unindexedFamily F) (trueLiterals x) := by
  constructor
  · rintro ⟨x,hx⟩
    have hX := (covers_indexed G (trueLiterals x)).mpr hx
    have hRep := replay_covers ha (indexedFamily G) (indexedFamily_width hw) (indexedFamily_nonempty hn) T ((trueLiterals x).map (signedIndex d).toEmbedding)
    rw [Fintype.card_fin] at hRep
    obtain ⟨H,hH,F,hF,hC⟩ := hRep.mp hX
    refine ⟨bitsOfMask H,mem_image.mpr ⟨H,hH,rfl⟩,F,?_,x,(covers_unindexed F _).mp hC⟩
    simpa only [wordOfBits_bitsOfMask] using hF
  · rintro ⟨xs,hxs,F,hF,x,hx⟩
    obtain ⟨H,hH,rfl⟩ := mem_image.mp hxs
    rw [wordOfBits_bitsOfMask] at hF
    have hC := (covers_unindexed F (trueLiterals x)).mpr hx
    have hRep := replay_covers ha (indexedFamily G) (indexedFamily_width hw) (indexedFamily_nonempty hn) T ((trueLiterals x).map (signedIndex d).toEmbedding)
    rw [Fintype.card_fin] at hRep
    have hX := hRep.mpr ⟨H,hH,F,hF,hC⟩
    exact ⟨x,(covers_indexed G _).mp hX⟩

theorem replayWords_leaf {a d k : ℕ} (ha : 1<a) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) (hn : ∀ c∈G,c.Nonempty)
    (T : Tree (thresholdFor a) (prune (indexedFamily G))) (xs : List Bool)
    (F : ClauseFamily (Fin (2*d))) (hF : treeReplay T (RegisterReplay.wordOfBits xs)=some F) :
    (∀ c∈unindexedFamily F,c.card≤k) ∧ ∀ l : Fin d×Bool,
      ((unindexedFamily F).filter fun c => l∈c).card≤∑ j∈Icc 1 k,thresholdFor a (j-1) := by
  obtain ⟨hW,hO⟩ := replay_leaf_bounds ha (indexedFamily G) (indexedFamily_width hw)
    (indexedFamily_nonempty hn) T _ F hF
  exact ⟨unindexedFamily_width hW,unindexedFamily_occ hO⟩

end TruthMines.Core.Complexity.SubexponentialSAT
