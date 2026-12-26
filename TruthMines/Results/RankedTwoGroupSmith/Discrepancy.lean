module

public import TruthMines.Results.RankedTwoGroupSmith.CharacterProduct
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-! Integral discrepancy between all character fibers and the full cokernel. -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RankedTwoGroupSmith

open scoped Classical BigOperators
open Matrix Submodule

variable {G W : Type*} [AddCommGroup G] [Module F₂ G]
  [AddCommGroup W] [Module F₂ W]

def pivotMultiplicity {m : ℕ} (g : ℕ) (v : Fin m → G) : ℕ :=
  ∑ j, if v j ∈ previousSpan v j then 0 else 2 ^ (g-previousRank v j-1)

theorem pivotMultiplicity_zero_head {m : ℕ} (g : ℕ) (v : Fin (m+1) → G) (hv : v 0 = 0) :
    pivotMultiplicity g v = pivotMultiplicity g (tailList v) := by
  unfold pivotMultiplicity
  rw [Fin.sum_univ_succ]
  simp only [hv, zero_mem, if_true, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  have hs := previousSpan_tail_zero v hv j
  have hr : previousRank v j.succ = previousRank (tailList v) j := by
    exact congrArg (fun P : Submodule F₂ G => Module.finrank F₂ P) hs
  rw [hs, hr]
  by_cases hh : v j.succ ∈ previousSpan (tailList v) j <;> simp [hh, tailList]

theorem pivotMultiplicity_pivot {m : ℕ} [Finite G] [Finite W]
    (v : Fin (m+1) → G) (e : G ≃ₗ[F₂] F₂ × W) (he : e (v 0) = (1,0))
    (hv : v 0 ≠ 0) :
    pivotMultiplicity (Module.finrank F₂ G) v =
      2 ^ Module.finrank F₂ W +
        pivotMultiplicity (Module.finrank F₂ W) (projectedTail e v) := by
  have hmem : v 0 ∉ previousSpan v 0 := by simpa using hv
  have hr0 : previousRank v 0 = 0 := by simp [previousRank]
  unfold pivotMultiplicity
  rw [Fin.sum_univ_succ, if_neg hmem, hr0, rank_split e]
  have hs : 1 + Module.finrank F₂ W - 0 - 1 = Module.finrank F₂ W := by omega
  rw [hs]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [previousSpan_mem_projected v e he j, previousRank_projected v e he j]
  split
  · rfl
  · congr 1
    omega

theorem pivotMultiplicity_eq (m : ℕ) : ∀ {G : Type*} [AddCommGroup G] [Module F₂ G]
    [Finite G] (v : Fin m → G), span F₂ (Set.range v) = ⊤ →
      pivotMultiplicity (Module.finrank F₂ G) v = 2 ^ Module.finrank F₂ G - 1 := by
  induction m with
  | zero =>
    intro G _ _ _ v hs
    have he : (⊥ : Submodule F₂ G) = ⊤ := by simpa [Set.range_eq_empty] using hs
    have hg : Module.finrank F₂ G = 0 := by rw [← finrank_top, ← he, finrank_bot]
    simp [pivotMultiplicity, hg]
  | succ m ih =>
    intro G _ _ _ v hs
    by_cases hv : v 0 = 0
    · rw [pivotMultiplicity_zero_head _ v hv, ih (tailList v) (tail_spans_of_zero v hv hs)]
    · obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one F₂ hv
      let e := splitLinear (v 0) f hf
      let W := LinearMap.ker f
      have he : e (v 0) = (1,0) := splitLinear_apply_head _ _ _
      rw [pivotMultiplicity_pivot v e he hv, ih (projectedTail e v)
        (projectedTail_spans v e he hs), rank_split e, pow_add, pow_one]
      have hp : 0 < 2 ^ Module.finrank F₂ W := by positivity
      omega

theorem singularExponent_shift_of_le {m : ℕ} [Finite G]
    (t n k : ℕ) (v : Fin m → G) (a : Fin m → ℕ)
    (hs : span F₂ (Set.range v) = ⊤)
    (hprec : ∀ j, k+1+a j+Module.finrank F₂ G ≤ n+1) :
    singularExponent (Module.finrank F₂ G) t n (k+1) v a =
      singularExponent (Module.finrank F₂ G) t n k v a +
        t*(2 ^ Module.finrank F₂ G-1) := by
  rw [← pivotMultiplicity_eq m v hs]
  unfold singularExponent pivotMultiplicity
  rw [Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : v j ∈ previousSpan v j
  · simp [h]
  · have hr : previousRank v j ≤ Module.finrank F₂ G := Submodule.finrank_le _
    have hp := hprec j
    simp only [if_neg h, min_eq_right (show k+1+a j+previousRank v j ≤ n+1 by omega),
      min_eq_right (show k+a j+previousRank v j ≤ n+1 by omega)]
    ring

theorem characterExponent_discrepancy (m : ℕ) :
    ∀ {G : Type*} [AddCommGroup G] [Module F₂ G] [Finite G]
      (t n : ℕ) (v : Fin m → G) (a : Fin m → ℕ),
      span F₂ (Set.range v) = ⊤ →
      (∀ j, a j + Module.finrank F₂ G + 1 ≤ n+1) →
      characterExponent (Module.finrank F₂ G) t n v a =
        Module.finrank F₂ G * t +
          singularExponent (Module.finrank F₂ G) t n 0 v a := by
  induction m with
  | zero =>
    intro G _ _ _ t n v a hs hp
    have he : (⊥ : Submodule F₂ G) = ⊤ := by simpa [Set.range_eq_empty] using hs
    have hg : Module.finrank F₂ G = 0 := by rw [← finrank_top, ← he, finrank_bot]
    simp [characterExponent, singularExponent, hg]
  | succ m ih =>
    intro G _ _ _ t n v a hs hp
    by_cases hv : v 0 = 0
    · rw [characterExponent_zero_head _ _ _ v a hv,
        singularExponent_zero_head _ _ _ _ v a hv]
      exact ih t n (tailList v) (fun j => a j.succ) (tail_spans_of_zero v hv hs)
        (fun j => hp j.succ)
    · obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one F₂ hv
      let W := LinearMap.ker f
      let e := splitLinear (v 0) f hf
      let v' := projectedTail e v
      let a' := fun j : Fin m => a j.succ
      let g' := Module.finrank F₂ W
      have he : e (v 0) = (1,0) := splitLinear_apply_head _ _ _
      have hg : Module.finrank F₂ G = 1+g' := rank_split e
      have hs' : span F₂ (Set.range v') = ⊤ := projectedTail_spans v e he hs
      have hp' j : a' j + g' + 1 ≤ n+1 := by
        have h := hp j.succ
        rw [hg] at h
        dsimp [a']
        omega
      have hshift := singularExponent_shift_of_le t n 0 v' a' hs' (fun j => by
        have h := hp' j
        omega)
      rw [characterExponent_pivot t n v a e he hv, singularExponent_pivot t n 0 v a e he hv,
        ih t n v' a' hs' hp', hg, hshift]
      have hprec := hp 0
      rw [hg] at hprec
      simp only [zero_add, min_eq_right (show a 0 + 1 ≤ n+1 by omega),
        min_eq_right (show a 0 ≤ n+1 by omega)]
      have hpos : 0 < 2^g' := by positivity
      have hpow : 2^g'-1+1 = 2^g' := by omega
      have hmul := congrArg (fun z : ℕ => t*z) hpow
      rw [Nat.mul_add, Nat.mul_one] at hmul
      nlinarith

theorem character_discrepancy_profile (g m r t n : ℕ) (e : Fin r → ℕ)
    (v : Fin m → Group g) (a : Fin m → ℕ)
    (C : Fin m → Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) (RingAt n (Group g)))
    (hs : span F₂ (Set.range v) = ⊤) (ha : StrictMono a)
    (he : ∀ i j, e i ≤ a j)
    (hC : ∀ j, v j ∉ previousSpan v j →
      (((C j).submatrix Sum.inr Sum.inr).map (residualAugmentation n (Group g))).det ≠ 0)
    (hp : ∀ j, a j + g + 1 ≤ n+1) :
    characterCokernels g n r t (presentation n e v a C) =
      2 ^ (g*t) * cokernelCard (presentation n e v a C) := by
  letI : Fintype (Group g →ₗ[F₂] F₂) := Fintype.ofFinite _
  have hg : Module.finrank F₂ (Group g) = g := by
    simp [Group, Module.finrank_fintype_fun_eq_card]
  obtain ⟨C', hr, hsplit⟩ := top_kernel_split n e v a C he
  have hC' j (hj : v j ∉ previousSpan v j) :
      ((C' j).map (residualAugmentation n (Group g))).det ≠ 0 := by rw [hr]; exact hC j hj
  have hp' : ∀ j, a j + Module.finrank F₂ (Group g) + 1 ≤ n+1 := by simpa [hg] using hp
  have hk := weightedCharacterProduct_profile m n v a C' hs ha hC'
  have hc := characterExponent_discrepancy m t n v a hs hp'
  have hdiag (χ : Group g →ₗ[F₂] F₂) :
      kernelCard (Matrix.diagonal fun i => characterEval n χ ((2 : RingAt n (Group g))^e i)) =
        2 ^ ∑ i, min (n+1) (e i) := by
    simpa using coeff_diagonal_kernelCard n e
  have hpCard :
      characterCokernels g n r t (presentation n e v a C) =
        2 ^ (2^g * ∑ i, min (n+1) (e i)) * weightedCharacterProduct n v a C' := by
    unfold characterCokernels weightedCharacterProduct
    simp_rw [matrixCokernelCard_eq_kernelCard, hsplit, hdiag]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, dual_card (Group g), hg,
      ← pow_mul, mul_comm (∑ i : Fin r, min (n+1) (e i))]
  rw [hpCard, hk, Fintype.card_fin, hg, ← pow_add,
    cokernelCard_eq_kernelCard, ranked_kernel_profile n e v a C hs ha he hC, hg, ← pow_add]
  rw [hg] at hc
  rw [hc]
  simp [profileExponent, singularExponent]
  ring

end TruthMines.Results.RankedTwoGroupSmith
