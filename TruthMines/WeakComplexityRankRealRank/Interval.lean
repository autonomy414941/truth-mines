module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Topology.UnitInterval

/-!
# Interval algebras with a common end block

For a permutation `W` of a finite set `K` and a subset `P` of `K`, `intervalAlgebra W P` consists of
the continuous paths `g` of matrices over `K` for which `g 0` and the matrix `g 1`, transported by
`W`, are block diagonal for `K = P ⊔ Pᶜ` and have the same block on `Pᶜ`. The blocks on `P` at the
two ends are unrelated.

The connecting map `connect v` sends `g` to a block diagonal path over `Slot v`. There are `v + 1`
forward copies and `v` backward copies of `g`, each cut into two halves. The ends are matched so that
the first new end block consists of `v + 1` copies of the old one and `v` copies of the second one,
and conversely for the second new end block.
-/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The unit interval. -/
local notation "I" => unitInterval

namespace TruthMines.WeakComplexityRankRealRank

/-- Square complex matrices, with the operator norm. -/
abbrev Mat (K : Type*) := Matrix K K ℂ

section Tools

variable {K S : Type*} [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]

/-- The diagonal projection onto the coordinates in `P`. -/
def pr (P : K → Bool) : Mat K := diagonal fun k => if P k then 1 else 0

/-- Transport of matrices by a permutation of the coordinates. -/
def tw (W : Equiv.Perm K) : Mat K →⋆ₐ[ℂ] Mat K where
  toFun M := M.submatrix W W
  map_one' := submatrix_one_equiv W
  map_mul' M N := (submatrix_mul_equiv M N W W W).symm
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    ext i j
    simp [Matrix.algebraMap_matrix_apply]
  map_star' _ := rfl

theorem tw_apply (W : Equiv.Perm K) (M : Mat K) (i j : K) : tw W M i j = M (W i) (W j) := rfl

/-- Block diagonal matrices, as a homomorphism. -/
def bd : (S → Mat K) →⋆ₐ[ℂ] Mat (K × S) where
  toFun M := blockDiagonal M
  map_one' := blockDiagonal_one
  map_mul' M N := blockDiagonal_mul M N
  map_zero' := blockDiagonal_zero
  map_add' M N := blockDiagonal_add M N
  commutes' c := by
    ext ⟨i, s⟩ ⟨j, t⟩
    by_cases hst : s = t
    · subst hst
      simp [blockDiagonal_apply, Matrix.algebraMap_matrix_apply]
    · simp [blockDiagonal_apply, Matrix.algebraMap_matrix_apply, hst]
  map_star' M := (blockDiagonal_conjTranspose M).symm

theorem bd_apply (M : S → Mat K) (i j : K × S) :
    bd M i j = if i.2 = j.2 then M i.2 i.1 j.1 else 0 := rfl

theorem norm_bd_le (M : S → Mat K) {r : ℝ} (hr : 0 ≤ r) (h : ∀ s, ‖M s‖ ≤ r) : ‖bd M‖ ≤ r :=
  (NonUnitalStarAlgHom.norm_apply_le (bd (K := K) (S := S)) M).trans ((pi_norm_le_iff_of_nonneg hr).2 h)

theorem continuous_bd : Continuous (bd : (S → Mat K) → Mat (K × S)) :=
  (bd : (S → Mat K) →⋆ₐ[ℂ] Mat (K × S)).toAlgHom.toLinearMap.continuous_of_finiteDimensional

theorem pr_mul_pr (P : K → Bool) : pr P * pr P = pr P := by
  simp [pr, diagonal_mul_diagonal]

omit [Fintype K] in
theorem star_pr (P : K → Bool) : star (pr P) = pr P := by
  rw [pr, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  ext k
  by_cases h : P k <;> simp [h]

theorem tw_pr (W : Equiv.Perm K) (P : K → Bool) : tw W (pr P) = pr (P ∘ W) := by
  ext i j
  simp [tw_apply, pr, diagonal_apply]

end Tools

section Ends

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Pairs of matrices that are block diagonal for `K = P ⊔ Pᶜ` with the same block on `Pᶜ`. -/
def endAlgebra (P : K → Bool) : StarSubalgebra ℂ (Mat K × Mat K) where
  carrier := {M | pr P * M.1 = M.1 * pr P ∧ pr P * M.2 = M.2 * pr P ∧
    (1 - pr P) * M.1 = (1 - pr P) * M.2}
  mul_mem' := by
    rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    simp only at h1 h2 h3 h4 h5 h6
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.mk_mul_mk]
      rw [← mul_assoc, h1, mul_assoc, h4, mul_assoc]
    · simp only [Prod.mk_mul_mk]
      rw [← mul_assoc, h2, mul_assoc, h5, mul_assoc]
    · have e1 : (1 - pr P) * a' = a' * (1 - pr P) := by rw [sub_mul, mul_sub, h2, one_mul, mul_one]
      simp only [Prod.mk_mul_mk]
      rw [← mul_assoc, h3, e1, mul_assoc, h6, ← mul_assoc, ← e1, mul_assoc]
  add_mem' := by
    rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    simp only at h1 h2 h3 h4 h5 h6
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.mk_add_mk, mul_add, add_mul, *]
  algebraMap_mem' c := by
    refine ⟨?_, ?_, rfl⟩ <;>
    · simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one,
        Prod.snd_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  star_mem' := by
    rintro ⟨a, a'⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    have e : star (1 - pr P) = 1 - pr P := by rw [star_sub, star_one, star_pr]
    have k1 : pr P * star a = star a * pr P := by
      have := congrArg star h1
      rwa [star_mul, star_mul, star_pr, eq_comm] at this
    have k2 : pr P * star a' = star a' * pr P := by
      have := congrArg star h2
      rwa [star_mul, star_mul, star_pr, eq_comm] at this
    refine ⟨k1, k2, ?_⟩
    have := congrArg star h3
    rw [star_mul, star_mul, e, mul_sub, mul_sub, mul_one, mul_one, ← k1, ← k2] at this
    simpa [sub_mul] using this

theorem mem_endAlgebra {P : K → Bool} {M N : Mat K} : (M, N) ∈ endAlgebra P ↔
    pr P * M = M * pr P ∧ pr P * N = N * pr P ∧ (1 - pr P) * M = (1 - pr P) * N := Iff.rfl

/-- Evaluation of a path at both ends, the second one transported by `W`. -/
def ends (W : Equiv.Perm K) : C(I, Mat K) →⋆ₐ[ℂ] Mat K × Mat K where
  toFun g := (g 0, tw W (g 1))
  map_one' := by simp
  map_mul' g h := by simp
  map_zero' := by simp
  map_add' g h := by simp
  commutes' c := by
    refine Prod.ext rfl ?_
    exact AlgHomClass.commutes (tw W) c
  map_star' g := by
    refine Prod.ext rfl ?_
    exact map_star (tw W) (g 1)

theorem ends_apply (W : Equiv.Perm K) (g : C(I, Mat K)) : ends W g = (g 0, tw W (g 1)) := rfl

/-- The paths whose ends are block diagonal for `K = P ⊔ Pᶜ` with a common block on `Pᶜ`. -/
def intervalAlgebra (W : Equiv.Perm K) (P : K → Bool) : StarSubalgebra ℂ C(I, Mat K) :=
  (endAlgebra P).comap (ends W)

theorem mem_intervalAlgebra {W : Equiv.Perm K} {P : K → Bool} {g : C(I, Mat K)} :
    g ∈ intervalAlgebra W P ↔ (g 0, tw W (g 1)) ∈ endAlgebra P := Iff.rfl

end Ends

section Connect

/-- Index set of the blocks of the connecting map: forward copies `inl i`, backward copies `inr j`,
each with a first half `false` and a second half `true`. -/
abbrev Slot (v : ℕ) := (Fin (v + 1) ⊕ Fin v) × Bool

/-- The matching between the slots at the two ends. -/
def slotPerm (v : ℕ) : Equiv.Perm (Slot v) where
  toFun
    | (.inl i, false) => (.inl i, true)
    | (.inr j, true) => (.inr j, false)
    | (.inl i, true) => Fin.cases (.inl 0, false) (fun j => (.inr j, true)) i
    | (.inr j, false) => (.inl j.succ, false)
  invFun
    | (.inl i, true) => (.inl i, false)
    | (.inr j, false) => (.inr j, true)
    | (.inr j, true) => (.inl j.succ, true)
    | (.inl i, false) => Fin.cases (.inl 0, true) (fun j => (.inr j, false)) i
  left_inv := by
    rintro ⟨i | j, _ | _⟩
    · rfl
    · induction i using Fin.cases <;> rfl
    · rfl
    · rfl
  right_inv := by
    rintro ⟨i | j, _ | _⟩
    · induction i using Fin.cases <;> rfl
    · rfl
    · rfl
    · rfl

variable {K : Type*}

/-- The permutation of `K` used on each slot. -/
def slotTwist (W : Equiv.Perm K) (v : ℕ) : Slot v → Equiv.Perm K
  | (.inl _, false) => W
  | (.inr _, true) => W⁻¹
  | (.inl _, true) => 1
  | (.inr _, false) => 1

/-- The end matching of the new interval algebra. -/
def nextPerm (W : Equiv.Perm K) (v : ℕ) : Equiv.Perm (K × Slot v) where
  toFun x := (slotTwist W v x.2 x.1, slotPerm v x.2)
  invFun x := ((slotTwist W v ((slotPerm v).symm x.2)).symm x.1, (slotPerm v).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The coordinates of the slot `σ` lying in the new end block. -/
def slotSet (W : Equiv.Perm K) (P : K → Bool) (v : ℕ) : Slot v → K → Bool
  | (.inl _, false) => P
  | (.inr _, true) => P ∘ (W⁻¹ : Equiv.Perm K)
  | (.inl _, true) => fun _ => false
  | (.inr _, false) => fun _ => false

/-- The new end block. -/
def nextSet (W : Equiv.Perm K) (P : K → Bool) (v : ℕ) (x : K × Slot v) : Bool :=
  slotSet W P v x.2 x.1

/-- The path followed by each slot. -/
def slotPath (v : ℕ) : Slot v → C(I, I)
  | (.inl _, false) => ⟨fun s => ⟨s / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩, by fun_prop⟩
  | (.inl _, true) =>
    ⟨fun s => ⟨(1 + s) / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩, by fun_prop⟩
  | (.inr _, false) =>
    ⟨fun s => ⟨(1 - s) / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩, by fun_prop⟩
  | (.inr _, true) =>
    ⟨fun s => ⟨1 - s / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩, by fun_prop⟩

theorem dist_slotPath (v : ℕ) (σ : Slot v) (s t : I) :
    2 * dist (slotPath v σ s) (slotPath v σ t) = dist s t := by
  rcases σ with ⟨i | j, _ | _⟩ <;>
    simp only [slotPath, ContinuousMap.coe_mk, Subtype.dist_eq, Real.dist_eq]
  · rw [show (s : ℝ) / 2 - t / 2 = (s - t) / 2 by ring, abs_div, abs_two]; ring
  · rw [show (1 + s : ℝ) / 2 - (1 + t) / 2 = (s - t) / 2 by ring, abs_div, abs_two]; ring
  · rw [show (1 - s : ℝ) / 2 - (1 - t) / 2 = (t - s) / 2 by ring, abs_div, abs_two, abs_sub_comm]
    ring
  · rw [show (1 - s / 2 : ℝ) - (1 - t / 2) = (t - s) / 2 by ring, abs_div, abs_two, abs_sub_comm]
    ring

variable [Fintype K] [DecidableEq K]

theorem tw_bd (W : Equiv.Perm K) (v : ℕ) (M : Slot v → Mat K) :
    tw (nextPerm W v) (bd M) = bd fun σ => tw (slotTwist W v σ) (M (slotPerm v σ)) := by
  ext ⟨i, s⟩ ⟨j, t⟩
  simp only [tw_apply, bd_apply, nextPerm, Equiv.coe_fn_mk, EmbeddingLike.apply_eq_iff_eq]
  split_ifs with h
  · rw [h]
  · rfl

theorem pr_nextSet (W : Equiv.Perm K) (P : K → Bool) (v : ℕ) :
    pr (nextSet W P v) = bd fun σ => pr (slotSet W P v σ) := by
  ext ⟨i, s⟩ ⟨j, t⟩
  by_cases hst : s = t
  · subst hst
    simp only [pr, bd_apply, diagonal_apply, nextSet, Prod.mk.injEq, and_true, ite_true]
    split_ifs <;> simp_all
  · simp [pr, bd_apply, hst]

/-- The connecting map. -/
def connect (v : ℕ) : C(I, Mat K) →⋆ₐ[ℂ] C(I, Mat (K × Slot v)) where
  toFun g := ⟨fun s => bd fun σ => g (slotPath v σ s),
    continuous_bd.comp (continuous_pi fun σ => g.continuous.comp (slotPath v σ).continuous)⟩
  map_one' := by ext1 s; exact map_one bd
  map_mul' g h := by
    ext1 s
    exact map_mul bd (fun σ => g (slotPath v σ s)) (fun σ => h (slotPath v σ s))
  map_zero' := by ext1 s; exact map_zero bd
  map_add' g h := by
    ext1 s
    exact map_add bd (fun σ => g (slotPath v σ s)) (fun σ => h (slotPath v σ s))
  commutes' c := by ext1 s; exact AlgHomClass.commutes bd c
  map_star' g := by ext1 s; exact map_star bd (fun σ => g (slotPath v σ s))

theorem connect_apply (v : ℕ) (g : C(I, Mat K)) (s : I) :
    connect v g s = bd fun σ => g (slotPath v σ s) := rfl

/-- A block diagonal pair lies in the new end algebra as soon as each block does. -/
theorem bd_mem_endAlgebra {W : Equiv.Perm K} {P : K → Bool} {v : ℕ} {M N : Slot v → Mat K}
    (h : ∀ σ, (M σ, N σ) ∈ endAlgebra (slotSet W P v σ)) :
    (bd M, bd N) ∈ endAlgebra (nextSet W P v) := by
  rw [mem_endAlgebra, pr_nextSet]
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_mul, ← map_mul]
    exact congrArg bd (funext fun σ => (h σ).1)
  · rw [← map_mul, ← map_mul]
    exact congrArg bd (funext fun σ => (h σ).2.1)
  · rw [← map_one bd, ← map_sub, ← map_mul, ← map_mul]
    exact congrArg bd (funext fun σ => (h σ).2.2)

omit [Fintype K] in
theorem pr_false : pr (fun _ : K => false) = 0 := by simp [pr]

theorem mem_endAlgebra_false {M : Mat K} : (M, M) ∈ endAlgebra (fun _ : K => false) := by
  simp [mem_endAlgebra, pr_false]

theorem tw_inv_tw (W : Equiv.Perm K) (M : Mat K) : tw W⁻¹ (tw W M) = M := by
  ext i j; simp [tw_apply]

theorem tw_one (M : Mat K) : tw 1 M = M := rfl

/-- Swapping the two ends of a pair and transporting back by `W`. -/
theorem swap_mem_endAlgebra {W : Equiv.Perm K} {P : K → Bool} {M N : Mat K}
    (h : (M, tw W N) ∈ endAlgebra P) :
    (N, tw W⁻¹ M) ∈ endAlgebra (P ∘ (W⁻¹ : Equiv.Perm K)) := by
  obtain ⟨h1, h2, h3⟩ := mem_endAlgebra.1 h
  rw [mem_endAlgebra, ← tw_pr]
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (tw W⁻¹) h2
    rwa [map_mul, map_mul, tw_inv_tw] at this
  · rw [← map_mul, h1, map_mul]
  · have := congrArg (tw W⁻¹) h3
    rw [map_mul, map_mul, tw_inv_tw, map_sub, map_one] at this
    exact this.symm

/-- Block criterion for the interval algebra at the next level. -/
theorem mem_intervalAlgebra_next {W : Equiv.Perm K} {P : K → Bool} {v : ℕ}
    {g : C(I, Mat (K × Slot v))} {M N : Slot v → Mat K} (h0 : g 0 = bd M) (h1 : g 1 = bd N)
    (hf : ∀ i, (M (.inl i, false), tw W (N (.inl i, true))) ∈ endAlgebra P)
    (hb : ∀ j, (N (.inr j, false), tw W (M (.inr j, true))) ∈ endAlgebra P)
    (h0' : M (.inl 0, true) = N (.inl 0, false))
    (hf' : ∀ j : Fin v, M (.inl j.succ, true) = N (.inr j, true))
    (hb' : ∀ j : Fin v, M (.inr j, false) = N (.inl j.succ, false)) :
    g ∈ intervalAlgebra (nextPerm W v) (nextSet W P v) := by
  rw [mem_intervalAlgebra, h0, h1, tw_bd]
  refine bd_mem_endAlgebra ?_
  rintro ⟨i | j, _ | _⟩
  · exact hf i
  · induction i using Fin.cases with
    | zero => rw [h0']; exact mem_endAlgebra_false
    | succ j => rw [hf' j]; exact mem_endAlgebra_false
  · rw [hb' j]; exact mem_endAlgebra_false
  · exact swap_mem_endAlgebra (hb j)

theorem slotPath_false_zero {v : ℕ} (i : Fin (v + 1)) : slotPath v (.inl i, false) 0 = 0 := by
  ext; simp [slotPath]

theorem slotPath_true_one {v : ℕ} (i : Fin (v + 1)) : slotPath v (.inl i, true) 1 = 1 := by
  ext; simp [slotPath]

theorem slotPath_inr_false_one {v : ℕ} (j : Fin v) : slotPath v (.inr j, false) 1 = 0 := by
  ext; simp [slotPath]

theorem slotPath_inr_true_zero {v : ℕ} (j : Fin v) : slotPath v (.inr j, true) 0 = 1 := by
  ext; simp [slotPath]

theorem connect_mem {W : Equiv.Perm K} {P : K → Bool} (v : ℕ) {g : C(I, Mat K)}
    (hg : g ∈ intervalAlgebra W P) :
    connect v g ∈ intervalAlgebra (nextPerm W v) (nextSet W P v) := by
  refine mem_intervalAlgebra_next (connect_apply v g 0) (connect_apply v g 1) (fun i => ?_)
    (fun j => ?_) ?_ (fun j => ?_) (fun j => ?_)
  · rw [slotPath_false_zero, slotPath_true_one]; exact hg
  · rw [slotPath_inr_false_one, slotPath_inr_true_zero]; exact hg
  all_goals
    congr 1
    ext
    simp [slotPath]
    try norm_num

/-- The connecting map halves the scale on which a path oscillates. -/
theorem connect_osc (v : ℕ) {g : C(I, Mat K)} {η δ : ℝ} (hδ : 0 ≤ δ)
    (hg : ∀ s t, dist s t ≤ η → ‖g s - g t‖ ≤ δ) (s t : I) (hst : dist s t ≤ 2 * η) :
    ‖connect v g s - connect v g t‖ ≤ δ := by
  rw [connect_apply, connect_apply, ← map_sub]
  refine norm_bd_le _ hδ fun σ => hg _ _ ?_
  have := dist_slotPath v σ s t
  linarith

end Connect

end TruthMines.WeakComplexityRankRealRank
