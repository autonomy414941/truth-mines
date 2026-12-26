module

public import TruthMines.Results.RankedTwoGroupSmith.Split
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.FieldTheory.Finiteness

/-! Rank jumps under the actual quotient by a retained direction. -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RankedTwoGroupSmith

open scoped Classical BigOperators
open Submodule

abbrev F₂ := ZMod 2

variable {G W : Type*} [AddCommGroup G] [Module F₂ G]
  [AddCommGroup W] [Module F₂ W]

def tailList {m : ℕ} (v : Fin (m+1) → G) : Fin m → G :=
  fun i => v i.succ

def projectedTail {m : ℕ} (e : G ≃ₗ[F₂] F₂ × W)
    (v : Fin (m+1) → G) : Fin m → W :=
  fun i => (e (v i.succ)).2

@[simp] theorem previousSpan_zero {m : ℕ} (v : Fin (m+1) → G) :
    previousSpan v 0 = ⊥ := by
  have hs : { x | ∃ i : Fin (m+1), i < 0 ∧ v i = x } = (∅ : Set G) := by
    ext x
    simp
  rw [previousSpan, hs, span_empty]

theorem previousSpan_tail_zero {m : ℕ} (v : Fin (m+1) → G) (hv : v 0 = 0)
    (j : Fin m) : previousSpan v j.succ = previousSpan (tailList v) j := by
  apply le_antisymm
  · refine span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    revert hi
    refine Fin.cases ?_ (fun k hk => ?_) i
    · intro _
      rw [hv]
      exact zero_mem _
    · exact subset_span ⟨k, by simpa using hk, rfl⟩
  · refine span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    exact subset_span ⟨i.succ, by simpa using hi, rfl⟩

theorem tail_spans_of_zero {m : ℕ} (v : Fin (m+1) → G) (hv : v 0 = 0)
    (hspan : span F₂ (Set.range v) = ⊤) :
    span F₂ (Set.range (tailList v)) = ⊤ := by
  apply top_unique
  rw [← hspan]
  refine span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [hv]
    exact zero_mem _
  · exact subset_span ⟨k, rfl⟩

/-- A span containing the split direction is the whole first coordinate
times the span of the remaining projected generators. -/
theorem previousSpan_map_split {m : ℕ} (v : Fin (m+1) → G)
    (e : G ≃ₗ[F₂] F₂ × W) (he : e (v 0) = (1,0)) (j : Fin m) :
    (previousSpan v j.succ).map e.toLinearMap =
      (⊤ : Submodule F₂ F₂).prod (previousSpan (projectedTail e v) j) := by
  let P := (previousSpan v j.succ).map e.toLinearMap
  let Q := previousSpan (projectedTail e v) j
  change P = (⊤ : Submodule F₂ F₂).prod Q
  have hgen (i : Fin (m+1)) (hi : i < j.succ) : e (v i) ∈ P :=
    ⟨v i, subset_span ⟨i, hi, rfl⟩, rfl⟩
  have hhead : (1,0) ∈ P := he ▸ hgen 0 (Fin.succ_pos j)
  have hfirst (a : F₂) : (a,0) ∈ P := by
    simpa using P.smul_mem a hhead
  apply le_antisymm
  · change (previousSpan v j.succ).map e.toLinearMap ≤ _
    rw [map_le_iff_le_comap]
    refine span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    change e (v i) ∈ (⊤ : Submodule F₂ F₂).prod Q
    rw [Submodule.mem_prod]
    refine ⟨mem_top, ?_⟩
    revert hi
    refine Fin.cases ?_ (fun k hk => ?_) i
    · intro _
      rw [he]
      exact zero_mem _
    · exact subset_span ⟨k, by simpa using hk, rfl⟩
  · rintro ⟨a,b⟩ hab
    have hb : b ∈ Q := (Submodule.mem_prod.mp hab).2
    clear hab
    have hs : (0,b) ∈ P := by
      change b ∈ span F₂ { x | ∃ i : Fin m, i < j ∧ projectedTail e v i = x } at hb
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        have hv := hgen i.succ (by simpa using hi)
        have hh := P.sub_mem hv (hfirst (e (v i.succ)).1)
        have heq : e (v i.succ) - ((e (v i.succ)).1, 0) =
            (0, (e (v i.succ)).2) := by
          apply Prod.ext <;> simp
        rw [heq] at hh
        exact hh
      | zero => exact P.zero_mem
      | add x y hx hy ihx ihy => simpa using P.add_mem ihx ihy
      | smul c x hx ih => simpa using P.smul_mem c ih
    simpa using P.add_mem (hfirst a) hs

theorem previousSpan_mem_projected {m : ℕ} (v : Fin (m+1) → G)
    (e : G ≃ₗ[F₂] F₂ × W) (he : e (v 0) = (1,0)) (j : Fin m) :
    v j.succ ∈ previousSpan v j.succ ↔
      projectedTail e v j ∈ previousSpan (projectedTail e v) j := by
  have hm := previousSpan_map_split v e he j
  constructor
  · intro h
    have hh : e (v j.succ) ∈ (previousSpan v j.succ).map e.toLinearMap :=
      ⟨_, h, rfl⟩
    rw [hm, Submodule.mem_prod] at hh
    exact hh.2
  · intro h
    have hh : e (v j.succ) ∈ (⊤ : Submodule F₂ F₂).prod
        (previousSpan (projectedTail e v) j) :=
      Submodule.mem_prod.mpr ⟨mem_top, h⟩
    rw [← hm] at hh
    obtain ⟨y, hy, hy'⟩ := hh
    exact e.injective hy' ▸ hy

theorem previousRank_projected {m : ℕ} [Finite G] [Finite W]
    (v : Fin (m+1) → G) (e : G ≃ₗ[F₂] F₂ × W) (he : e (v 0) = (1,0))
    (j : Fin m) :
    previousRank v j.succ = 1 + previousRank (projectedTail e v) j := by
  unfold previousRank
  rw [← LinearEquiv.finrank_map_eq e, previousSpan_map_split v e he j]
  rw [(Submodule.prodEquiv (⊤ : Submodule F₂ F₂) _).finrank_eq,
    Module.finrank_prod, finrank_top, Module.finrank_self]

theorem projectedTail_spans {m : ℕ} (v : Fin (m+1) → G)
    (e : G ≃ₗ[F₂] F₂ × W) (he : e (v 0) = (1,0))
    (hspan : span F₂ (Set.range v) = ⊤) :
    span F₂ (Set.range (projectedTail e v)) = ⊤ := by
  let Q := span F₂ (Set.range (projectedTail e v))
  apply top_unique
  intro b _
  let y := e.symm (0,b)
  have hy : y ∈ span F₂ (Set.range v) := by rw [hspan]; trivial
  have hproj : ∀ z ∈ span F₂ (Set.range v), (e z).2 ∈ Q := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      refine Fin.cases ?_ (fun k => ?_) i
      · rw [he]
        exact zero_mem _
      · exact subset_span ⟨k, rfl⟩
    | zero => simp [Q]
    | add x y hx hy ihx ihy => simpa using Q.add_mem ihx ihy
    | smul c x hx ih => simpa using Q.smul_mem c ih
  simpa [y, Q] using hproj y hy

theorem rank_split [Finite G] [Finite W] (e : G ≃ₗ[F₂] F₂ × W) :
    Module.finrank F₂ G = 1 + Module.finrank F₂ W := by
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

theorem card_binarySpace (G : Type*) [AddCommGroup G] [Module F₂ G] [Fintype G] :
    Fintype.card G = 2 ^ Module.finrank F₂ G := by
  rw [Module.card_eq_pow_finrank (K := F₂) (V := G), ZMod.card]

end TruthMines.Results.RankedTwoGroupSmith
