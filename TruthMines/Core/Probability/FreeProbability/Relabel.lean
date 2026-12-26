/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.AlternatingWords
public import Mathlib.Data.Finset.Preimage

/-! # Order-preserving relabeling of noncrossing partitions and cumulants

An ordered finite word can be indexed either by any finite ordered set
or by the initial ordinal of the same cardinality. This module proves
that the actual partition cumulants do not depend on that choice.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {s : Finset α}
variable {A : Type*} [Ring A] [Algebra ℂ A]

def mapPartition (e : α ↪o β) (P : Finpartition s) : Finpartition (s.map e.toEmbedding) := by
  classical
  apply Finpartition.ofExistsUnique (P.parts.image (Finset.map e.toEmbedding))
  · rintro _ h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    exact Finset.map_subset_map.mpr (P.subset hB)
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hy
    obtain ⟨B,hB,hBa⟩ := P.exists_mem ha
    refine ⟨B.map e.toEmbedding,⟨mem_image.mpr ⟨B,hB,rfl⟩,mem_map_of_mem e.toEmbedding hBa⟩,?_⟩
    rintro D ⟨hD,hDa⟩
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hD
    have hc : a∈C := (mem_map' _).mp hDa
    rw [P.eq_of_mem_parts hC hB hc hBa]
  · intro h
    obtain ⟨B,hB,h⟩ := mem_image.mp h
    exact P.ne_empty hB (Finset.map_eq_empty.mp h)

theorem mapPartition_parts (e : α ↪o β) (P : Finpartition s) :
    (mapPartition e P).parts=P.parts.image (Finset.map e.toEmbedding) := rfl

theorem nc_mapPartition_iff (e : α ↪o β) (P : Finpartition s) :
    IsNoncrossing (mapPartition e P) ↔ IsNoncrossing P := by
  simp only [nc_blocks_iff]
  constructor
  · intro h B C hB hC a b c d ha hc hb hd h₁ h₂ h₃
    have hB' : B.map e.toEmbedding∈(mapPartition e P).parts := by
      rw [mapPartition_parts]; exact mem_image.mpr ⟨B,hB,rfl⟩
    have hC' : C.map e.toEmbedding∈(mapPartition e P).parts := by
      rw [mapPartition_parts]; exact mem_image.mpr ⟨C,hC,rfl⟩
    apply Finset.map_injective e.toEmbedding
    exact h hB' hC' (mem_map_of_mem _ ha) (mem_map_of_mem _ hc)
      (mem_map_of_mem _ hb) (mem_map_of_mem _ hd) (e.strictMono h₁) (e.strictMono h₂) (e.strictMono h₃)
  · intro h B C hB hC a b c d ha hc hb hd h₁ h₂ h₃
    rw [mapPartition_parts] at hB hC
    obtain ⟨B',hB',rfl⟩ := mem_image.mp hB
    obtain ⟨C',hC',rfl⟩ := mem_image.mp hC
    obtain ⟨a',ha',rfl⟩ := mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := mem_map.mp hb
    obtain ⟨c',hc',rfl⟩ := mem_map.mp hc
    obtain ⟨d',hd',rfl⟩ := mem_map.mp hd
    rw [h hB' hC' ha' hc' hb' hd' (e.lt_iff_lt.mp h₁) (e.lt_iff_lt.mp h₂) (e.lt_iff_lt.mp h₃)]

def mapNC (e : α ↪o β) (P : NCPartition s) : NCPartition (s.map e.toEmbedding) :=
  ⟨mapPartition e P,(nc_mapPartition_iff e P.val).2 P.property⟩

theorem mapNC_le_iff (e : α ↪o β) (P Q : NCPartition s) :
    mapNC e P≤mapNC e Q ↔ P≤Q := by
  constructor
  · intro h B hB
    have hm : B.map e.toEmbedding∈(mapNC e P).val.parts := by
      change B.map e.toEmbedding∈(mapPartition e P.val).parts
      rw [mapPartition_parts]; exact mem_image.mpr ⟨B,hB,rfl⟩
    obtain ⟨C,hC,hsub⟩ := h hm
    change C∈(mapPartition e Q.val).parts at hC
    rw [mapPartition_parts] at hC
    obtain ⟨C',hC',rfl⟩ := mem_image.mp hC
    exact ⟨C',hC',Finset.map_subset_map.mp hsub⟩
  · intro h B hB
    change B∈(mapPartition e P.val).parts at hB
    rw [mapPartition_parts] at hB
    obtain ⟨B',hB',rfl⟩ := mem_image.mp hB
    obtain ⟨C,hC,hsub⟩ := h hB'
    refine ⟨C.map e.toEmbedding,?_ ,Finset.map_subset_map.mpr hsub⟩
    change C.map e.toEmbedding∈(mapPartition e Q.val).parts
    rw [mapPartition_parts]
    exact mem_image.mpr ⟨C,hC,rfl⟩

private theorem mapNC_injective (e : α ↪o β) : Function.Injective (mapNC (s:=s) e) := by
  intro P Q h
  exact le_antisymm ((mapNC_le_iff e P Q).1 h.le) ((mapNC_le_iff e Q P).1 h.ge)

private theorem preimage_map_of_part_subset (e : α ↪o β) (B : Finset β)
    (hB : B⊆s.map e.toEmbedding) :
    (B.preimage e e.injective.injOn).map e.toEmbedding=B := by
  obtain ⟨C,_,rfl⟩ := Finset.subset_map_iff.mp hB
  exact congrArg (Finset.map e.toEmbedding) (Finset.preimage_map e.toEmbedding C)

def preimagePartition (e : α ↪o β) (Q : Finpartition (s.map e.toEmbedding)) : Finpartition s := by
  classical
  apply Finpartition.ofExistsUnique (Q.parts.image (fun B => B.preimage e e.injective.injOn))
  · rintro _ h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    exact Finset.preimage_subset (Q.subset hB)
  · intro a ha
    have hea : e a∈s.map e.toEmbedding := mem_map_of_mem _ ha
    obtain ⟨B,hB,haB⟩ := Q.exists_mem hea
    refine ⟨B.preimage e e.injective.injOn,
      ⟨mem_image.mpr ⟨B,hB,rfl⟩,mem_preimage.mpr haB⟩,?_⟩
    rintro C ⟨hC,hCa⟩
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hC
    rw [Q.eq_of_mem_parts hD hB (mem_preimage.mp hCa) haB]
  · intro h
    obtain ⟨B,hB,h⟩ := mem_image.mp h
    obtain ⟨C,_,rfl⟩ := Finset.subset_map_iff.mp (Q.subset hB)
    have he : (C.map e.toEmbedding).preimage e e.injective.injOn=C :=
      Finset.preimage_map e.toEmbedding C
    rw [he] at h
    exact Q.ne_empty hB (Finset.map_eq_empty.mpr h)

theorem preimagePartition_parts (e : α ↪o β) (Q : Finpartition (s.map e.toEmbedding)) :
    (preimagePartition e Q).parts=Q.parts.image (fun B => B.preimage e e.injective.injOn) := rfl

theorem map_preimagePartition (e : α ↪o β) (Q : Finpartition (s.map e.toEmbedding)) :
    mapPartition e (preimagePartition e Q)=Q := by
  apply Finpartition.ext
  rw [mapPartition_parts,preimagePartition_parts,Finset.image_image]
  ext B
  rw [mem_image]
  constructor
  · rintro ⟨C,hC,rfl⟩
    simpa [Function.comp_def,preimage_map_of_part_subset e C (Q.subset hC)] using hC
  · intro hB
    exact ⟨B,hB,preimage_map_of_part_subset e B (Q.subset hB)⟩

private theorem mapNC_surjective (e : α ↪o β) : Function.Surjective (mapNC (s:=s) e) := by
  intro Q
  let P := preimagePartition e Q.val
  have hp : IsNoncrossing P :=
    (nc_mapPartition_iff e P).1 (by rw [map_preimagePartition]; exact Q.property)
  exact ⟨⟨P,hp⟩,Subtype.ext (map_preimagePartition e Q.val)⟩

theorem mapNC_bijective (e : α ↪o β) : Function.Bijective (mapNC (s:=s) e) :=
  ⟨mapNC_injective e,mapNC_surjective e⟩

/-- Ordered relabeling is a bijection on noncrossing partitions. -/
def mapNCEquiv (e : α ↪o β) : NCPartition s ≃ NCPartition (s.map e.toEmbedding) :=
  Equiv.ofBijective (mapNC e) (mapNC_bijective e)

theorem wordProd_map (e : α ↪o β) (x : β→A) (B : Finset α) :
    wordProd (B.map e.toEmbedding) x=wordProd B (x ∘ e) := by
  unfold wordProd
  rw [← (e.strictMono.strictMonoOn (s:=↑B)).map_finsetSort,List.map_map]
  rfl

theorem momentPart_mapNC (e : α ↪o β) (φ : A→ₗ[ℂ] ℂ) (x : β→A) (P : NCPartition s) :
    momentPart φ x (mapNC e P)=momentPart φ (x ∘ e) P := by
  unfold momentPart
  change (∏ B∈(mapPartition e P.val).parts,φ (wordProd B x))=_
  rw [mapPartition_parts,Finset.prod_image (Finset.map_injective e.toEmbedding).injOn]
  exact Finset.prod_congr rfl (fun B _ => congrArg φ (wordProd_map e x B))

theorem cumulantPart_mapNC (e : α ↪o β) (φ : A→ₗ[ℂ] ℂ) (x : β→A) (P : NCPartition s) :
    cumulantPart φ x (mapNC e P)=cumulantPart φ (x ∘ e) P := by
  classical
  let F (Q : NCPartition s) := cumulantPart φ x (mapNC e Q)
  let G (Q : NCPartition s) := momentPart φ (x ∘ e) Q
  have h (Q : NCPartition s) : G Q=∑ R∈Iic Q,F R := by
    change momentPart φ (x ∘ e) Q=_
    rw [← momentPart_mapNC e φ x Q,momentPart_sum]
    symm
    apply Finset.sum_bij (fun R _ => mapNC e R)
    · intro R hR
      exact mem_Iic.mpr ((mapNC_le_iff e R Q).2 (mem_Iic.mp hR))
    · intro R _ T _ he
      exact mapNC_injective e he
    · intro T hT
      obtain ⟨R,rfl⟩ := mapNC_surjective e T
      exact ⟨R,mem_Iic.mpr ((mapNC_le_iff e R Q).1 (mem_Iic.mp hT)),rfl⟩
    · intro R _
      rfl
  exact IncidenceAlgebra.moebius_inversion_bot F G h P

theorem mapNC_top (e : α ↪o β) : mapNC e (⊤ : NCPartition s)=⊤ := by
  apply le_antisymm le_top
  obtain ⟨Q,hQ⟩ := mapNC_surjective (s:=s) e (⊤ : NCPartition (s.map e.toEmbedding))
  rw [← hQ]
  exact (mapNC_le_iff e Q ⊤).2 le_top

theorem freeCum_map (e : α ↪o β) (φ : A→ₗ[ℂ] ℂ) (x : β→A) (s : Finset α) :
    freeCum φ x (s.map e.toEmbedding)=freeCum φ (x ∘ e) s := by
  unfold freeCum
  rw [← mapNC_top (s:=s) e,cumulantPart_mapNC]

end TruthMines.Core.Probability.FreeProbability
