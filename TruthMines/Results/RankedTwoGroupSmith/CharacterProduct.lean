module

public import TruthMines.Results.RankedTwoGroupSmith.Characters
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Product over the entire character group and its exact integral discrepancy. -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RankedTwoGroupSmith

open scoped Classical BigOperators
open Submodule Matrix

variable {G W : Type*} [AddCommGroup G] [Module F₂ G]
  [AddCommGroup W] [Module F₂ W]

def characterExponent {m : ℕ} (g t n : ℕ)
    (v : Fin m → G) (a : Fin m → ℕ) : ℕ :=
  t*(n+1) + ∑ j, if v j ∈ previousSpan v j then 0 else
    t * 2 ^ (g-previousRank v j-1) * min (n+1) (a j+1)

theorem characterExponent_zero_head {m : ℕ} (g t n : ℕ)
    (v : Fin (m+1) → G) (a : Fin (m+1) → ℕ) (hv : v 0 = 0) :
    characterExponent g t n v a =
      characterExponent g t n (tailList v) (fun j => a j.succ) := by
  unfold characterExponent
  rw [Fin.sum_univ_succ]
  simp only [hv, zero_mem, if_true, zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hs := previousSpan_tail_zero v hv j
  have hr : previousRank v j.succ = previousRank (tailList v) j := by
    exact congrArg (fun P : Submodule F₂ G => Module.finrank F₂ P) hs
  rw [hs, hr]
  by_cases hh : v j.succ ∈ previousSpan (tailList v) j <;> simp [hh, tailList]

theorem characterExponent_pivot {m : ℕ} [Finite G] [Finite W]
    (t n : ℕ) (v : Fin (m+1) → G) (a : Fin (m+1) → ℕ)
    (e : G ≃ₗ[F₂] F₂ × W) (he : e (v 0) = (1,0)) (hv : v 0 ≠ 0) :
    characterExponent (Module.finrank F₂ G) t n v a =
      characterExponent (Module.finrank F₂ W) t n
        (projectedTail e v) (fun j => a j.succ) +
        2 ^ Module.finrank F₂ W * t * min (n+1) (a 0+1) := by
  have hmem : v 0 ∉ previousSpan v 0 := by simpa using hv
  have hr0 : previousRank v 0 = 0 := by simp [previousRank]
  unfold characterExponent
  rw [Fin.sum_univ_succ, if_neg hmem, hr0, rank_split e]
  have hs : 1 + Module.finrank F₂ W - 0 - 1 = Module.finrank F₂ W := by omega
  rw [hs]
  have htail : (∑ j : Fin m, if v j.succ ∈ previousSpan v j.succ then 0 else
      t * 2 ^ (1 + Module.finrank F₂ W - previousRank v j.succ - 1) *
        min (n+1) (a j.succ+1)) =
      ∑ j : Fin m, if projectedTail e v j ∈ previousSpan (projectedTail e v) j then 0 else
        t * 2 ^ (Module.finrank F₂ W - previousRank (projectedTail e v) j - 1) *
          min (n+1) (a j.succ+1) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [previousSpan_mem_projected v e he j, previousRank_projected v e he j]
    split
    · rfl
    · have hsub' : 1 + Module.finrank F₂ W -
          (1 + previousRank (projectedTail e v) j) - 1 =
          Module.finrank F₂ W - previousRank (projectedTail e v) j - 1 := by omega
      rw [hsub']
  rw [htail]
  ring

theorem dual_card (G : Type*) [AddCommGroup G] [Module F₂ G] [Fintype G] :
    letI : Fintype (G →ₗ[F₂] F₂) := Fintype.ofFinite _
    Fintype.card (G →ₗ[F₂] F₂) = 2 ^ Module.finrank F₂ G := by
  letI : Fintype (G →ₗ[F₂] F₂) := Fintype.ofFinite _
  rw [card_binarySpace, Module.finrank_linearMap_self]

def weightedCharacterProduct [Fintype G] {m : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (v : Fin m → G) (a : Fin m → ℕ)
    (C : Fin m → Matrix ι ι (RingAt n G)) : ℕ := by
  letI : Fintype (G →ₗ[F₂] F₂) := Fintype.ofFinite _
  exact ∏ χ : G →ₗ[F₂] F₂, kernelCard ((weighted n v a C).map (characterEval n χ))

private theorem weightedCharacterProduct_pivot [Fintype G] [Fintype W] {m : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (v : Fin (m+1) → G) (a : Fin (m+1) → ℕ)
    (C : Fin (m+1) → Matrix ι ι (RingAt n G))
    (e : G ≃ₗ[F₂] F₂ × W) (he : e (v 0) = (1,0)) (ha : StrictMono a)
    (hC : ((C 0).map (residualAugmentation n G)).det ≠ 0) :
    weightedCharacterProduct n v a C =
      weightedCharacterProduct n (projectedTail e v) (fun j => a j.succ)
        (fun j => (C j.succ).map (projectedRing e)) *
      2 ^ (2 ^ Module.finrank F₂ W * Fintype.card ι * min (n+1) (a 0+1)) := by
  letI : Fintype (G →ₗ[F₂] F₂) := Fintype.ofFinite _
  letI : Fintype (W →ₗ[F₂] F₂) := Fintype.ofFinite _
  let v' := projectedTail e v
  let C' := fun j : Fin m => (C j.succ).map (projectedRing e)
  have hz (ψ : W →ₗ[F₂] F₂) :
      (weighted n v a C).map (characterEval n ((dualSplit e).symm (0,ψ))) =
      (weighted n v' (fun j => a j.succ) C').map (characterEval n ψ) := by
    have h : (weighted n v a C).map (projectedRing e) =
        weighted n v' (fun j => a j.succ) C' := by
      rw [weighted_map_projected, weighted_head_zero]
      · rfl
      · simp [he]
    rw [← h]
    ext i j
    exact characterEval_zero_split n e ψ _
  have ho (ψ : W →ₗ[F₂] F₂) :
      kernelCard ((weighted n v a C).map (characterEval n ((dualSplit e).symm (1,ψ)))) =
      2 ^ (Fintype.card ι * min (n+1) (a 0+1)) :=
    weighted_character_first_nonzero n v a C ha hC _
      (by rw [dualSplit_eval_head e (v 0) he]; decide)
  let f (χ : G →ₗ[F₂] F₂) := kernelCard ((weighted n v a C).map (characterEval n χ))
  have hr : (∏ χ : G →ₗ[F₂] F₂, f χ) =
      ∏ p : F₂ × (W →ₗ[F₂] F₂), f ((dualSplit e).symm p) :=
    Fintype.prod_equiv (dualSplit e) _ _ (by simp)
  have hF₂ : (Finset.univ : Finset F₂) = {0,1} := by decide
  unfold weightedCharacterProduct
  change (∏ χ : G →ₗ[F₂] F₂, f χ) = _
  rw [hr, Fintype.prod_prod_type, hF₂, Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [f, hz, ho]
  rw [Finset.prod_const, Finset.card_univ, dual_card W, ← pow_mul]
  congr 1
  ring

theorem weightedCharacterProduct_profile {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) : ∀ {G : Type*} [AddCommGroup G] [Module F₂ G] [Fintype G]
      (n : ℕ) (v : Fin m → G) (a : Fin m → ℕ)
      (C : Fin m → Matrix ι ι (RingAt n G)),
      span F₂ (Set.range v) = ⊤ → StrictMono a →
      (∀ j, v j ∉ previousSpan v j →
        ((C j).map (residualAugmentation n G)).det ≠ 0) →
      weightedCharacterProduct n v a C =
        2 ^ characterExponent (Module.finrank F₂ G) (Fintype.card ι) n v a := by
  induction m with
  | zero =>
    intro G _ _ _ n v a C hs ha hC
    have he : (⊥ : Submodule F₂ G) = ⊤ := by simpa [Set.range_eq_empty] using hs
    have hg : Module.finrank F₂ G = 0 := by
      rw [← finrank_top, ← he, finrank_bot]
    letI : Fintype (G →ₗ[F₂] F₂) := Fintype.ofFinite _
    unfold weightedCharacterProduct characterExponent
    simp only [weighted, Finset.univ_eq_empty, Finset.sum_empty, Matrix.map_zero, add_zero]
    simp [coeff_zero_kernelCard, Finset.prod_const, dual_card G, hg]
  | succ m ih =>
    intro G _ _ _ n v a C hs ha hC
    by_cases hv : v 0 = 0
    · unfold weightedCharacterProduct
      simp only [weighted_head_zero n v a C hv]
      rw [← weightedCharacterProduct, characterExponent_zero_head _ _ _ v a hv]
      apply ih
      · exact tail_spans_of_zero v hv hs
      · exact ha.comp Fin.strictMono_succ
      · intro j hj
        apply hC j.succ
        simpa [previousSpan_tail_zero v hv j, tailList] using hj
    · obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one F₂ hv
      let W := LinearMap.ker f
      letI : Fintype W := Fintype.ofFinite W
      let e := splitLinear (v 0) f hf
      have he : e (v 0) = (1,0) := splitLinear_apply_head _ _ _
      have hc : ((C 0).map (residualAugmentation n G)).det ≠ 0 :=
        hC 0 (by simpa using hv)
      rw [weightedCharacterProduct_pivot n v a C e he ha hc]
      have htail : ∀ j : Fin m, projectedTail e v j ∉ previousSpan (projectedTail e v) j →
          (((C j.succ).map (projectedRing e)).map (residualAugmentation n W)).det ≠ 0 := by
        intro j hj
        have hm : (((C j.succ).map (projectedRing e)).map (residualAugmentation n W)) =
            (C j.succ).map (residualAugmentation n G) := by
          ext i l
          exact residualAug_projectedRing e _
        rw [hm]
        exact hC j.succ (fun h => hj ((previousSpan_mem_projected v e he j).mp h))
      rw [ih n (projectedTail e v) (fun j => a j.succ)
        (fun j => (C j.succ).map (projectedRing e))
        (projectedTail_spans v e he hs) (ha.comp Fin.strictMono_succ) htail,
        ← pow_add, characterExponent_pivot _ _ v a e he hv]

end TruthMines.Results.RankedTwoGroupSmith
