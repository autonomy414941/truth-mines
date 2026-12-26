module

public import TruthMines.Results.RankedTwoGroupSmith.Pivots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Induction over an ordered spanning list, including discarded directions. -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RankedTwoGroupSmith

open scoped Classical BigOperators
open Matrix Submodule

variable {G : Type*} [AddCommGroup G] [Module F₂ G]

/-- Singular-block exponent with an external scalar of weight k. -/
def singularExponent {m : ℕ} (g t n k : ℕ) (v : Fin m → G)
    (a : Fin m → ℕ) : ℕ :=
  t * (n+1) + ∑ j, if v j ∈ previousSpan v j then 0 else
    t * 2 ^ (g-previousRank v j-1) * min (n+1) (k+a j+previousRank v j)

theorem singularExponent_zero_head {m : ℕ}
    (g t n k : ℕ) (v : Fin (m+1) → G) (a : Fin (m+1) → ℕ) (hv : v 0 = 0) :
    singularExponent g t n k v a =
      singularExponent g t n k (tailList v) (fun j => a j.succ) := by
  unfold singularExponent
  rw [Fin.sum_univ_succ, hv, if_pos (zero_mem _), zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hs := previousSpan_tail_zero v hv j
  have hr : previousRank v j.succ = previousRank (tailList v) j := by
    exact congrArg (fun P : Submodule F₂ G => Module.finrank F₂ P) hs
  rw [hs, hr]
  by_cases hh : v j.succ ∈ previousSpan (tailList v) j <;> simp [hh, tailList]

theorem singularExponent_pivot {m : ℕ} {W : Type*} [AddCommGroup W] [Module F₂ W]
    [Finite G] [Finite W]
    (t n k : ℕ) (v : Fin (m+1) → G) (a : Fin (m+1) → ℕ)
    (e : G ≃ₗ[F₂] F₂ × W) (he : e (v 0) = (1,0)) (hv : v 0 ≠ 0) :
    singularExponent (Module.finrank F₂ G) t n k v a =
      2 ^ Module.finrank F₂ W * t * min (n+1) (k+a 0) +
        singularExponent (Module.finrank F₂ W) t n (k+1)
          (projectedTail e v) (fun j => a j.succ) := by
  have hg := rank_split e
  have hmem : v 0 ∉ previousSpan v 0 := by simpa using hv
  have hr0 : previousRank v 0 = 0 := by simp [previousRank]
  unfold singularExponent
  rw [Fin.sum_univ_succ, if_neg hmem, hr0, add_zero, hg]
  have hsub : 1 + Module.finrank F₂ W - 0 - 1 = Module.finrank F₂ W := by omega
  rw [hsub]
  have htail : (∑ j : Fin m, if v j.succ ∈ previousSpan v j.succ then 0 else
      t * 2 ^ (1 + Module.finrank F₂ W - previousRank v j.succ - 1) *
        min (n+1) (k+a j.succ+previousRank v j.succ)) =
      ∑ j : Fin m, if projectedTail e v j ∈ previousSpan (projectedTail e v) j then 0 else
        t * 2 ^ (Module.finrank F₂ W - previousRank (projectedTail e v) j - 1) *
          min (n+1) (k+1+a j.succ+previousRank (projectedTail e v) j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [previousSpan_mem_projected v e he j, previousRank_projected v e he j]
    split
    · rfl
    · have hsub' : 1 + Module.finrank F₂ W -
          (1 + previousRank (projectedTail e v) j) - 1 =
          Module.finrank F₂ W - previousRank (projectedTail e v) j - 1 := by omega
      have hadd : k+a j.succ+(1+previousRank (projectedTail e v) j) =
          k+1+a j.succ+previousRank (projectedTail e v) j := by omega
      rw [hsub', hadd]
  rw [htail]
  ring

theorem weighted_kernel_profile {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) : ∀ {G : Type*} [AddCommGroup G] [Module F₂ G] [Fintype G]
      (n k : ℕ) (v : Fin m → G) (a : Fin m → ℕ)
      (C : Fin m → Matrix ι ι (RingAt n G)),
      span F₂ (Set.range v) = ⊤ → StrictMono a →
      (∀ j, v j ∉ previousSpan v j →
        ((C j).map (residualAugmentation n G)).det ≠ 0) →
      kernelCard ((2 : RingAt n G)^k • weighted n v a C) =
        2 ^ singularExponent (Module.finrank F₂ G) (Fintype.card ι) n k v a := by
  induction m with
  | zero =>
    intro G _ _ _ n k v a C hs ha hC
    have hsub : Subsingleton G := by
      have he : (⊥ : Submodule F₂ G) = ⊤ := by
        simpa [Set.range_eq_empty] using hs
      refine ⟨fun x y => ?_⟩
      have hx : x ∈ (⊥ : Submodule F₂ G) := by rw [he]; trivial
      have hy : y ∈ (⊥ : Submodule F₂ G) := by rw [he]; trivial
      have hx' : x = 0 := by simpa using hx
      have hy' : y = 0 := by simpa using hy
      exact hx'.trans hy'.symm
    letI := hsub
    letI : Unique G := { default := 0, uniq := fun x => Subsingleton.elim _ _ }
    simp [weighted, singularExponent, kernelCard_zero, Fintype.card_unique]
  | succ m ih =>
    intro G _ _ _ n k v a C hs ha hC
    by_cases hv : v 0 = 0
    · rw [weighted_head_zero n v a C hv, singularExponent_zero_head _ _ _ _ v a hv]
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
      have hp := pivot_kernelCard n k e v a C he ha hc
      rw [hp]
      have htail : ∀ j : Fin m, projectedTail e v j ∉ previousSpan (projectedTail e v) j →
          (((C j.succ).map (projectedRing e)).map (residualAugmentation n W)).det ≠ 0 := by
        intro j hj
        have hm : (((C j.succ).map (projectedRing e)).map (residualAugmentation n W)) =
            (C j.succ).map (residualAugmentation n G) := by
          ext i l
          exact residualAug_projectedRing e _
        rw [hm]
        exact hC j.succ (fun h => hj ((previousSpan_mem_projected v e he j).mp h))
      rw [ih (n := n) (k := k+1) (projectedTail e v) (fun j => a j.succ)
        (fun j => (C j.succ).map (projectedRing e)) (projectedTail_spans v e he hs)
        (ha.comp Fin.strictMono_succ) htail, ← pow_add, card_binarySpace W]
      rw [singularExponent_pivot _ _ _ v a e he hv]

end TruthMines.Results.RankedTwoGroupSmith
