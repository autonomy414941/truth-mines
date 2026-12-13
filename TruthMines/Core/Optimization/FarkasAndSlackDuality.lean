-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
-- lean/OAI/Optimization/LinearProgramming/Farkas/{Sparse,Basic,Subspace}.lean)
-- under the Apache License 2.0 (see TruthMines/Core/LICENSE-APACHE and TruthMines/Core/NOTICE).

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Ordered-Field Farkas Alternatives, Carathéodory Sparsification, and Homogeneous Slack Duality

Establishes finite-dimensional linear inequality duality over **every** ordered field `K`
(`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`):

1. **Conic Carathéodory Sparsification (`independent_nonneg_sum_supported`,
   `sparse_nonneg_sum_supported`, `sparse_certificate_supported`, `sparse_certificate`)**:
   Every nonnegative linear combination in a finite-dimensional `K`-vector space is realized on a
   linearly independent subset of its original support; in particular, every Farkas certificate
   `0 ≤ y`, `Aᵀ y = 0`, `b ⬝ᵥ y < 0` reduces to a normalized certificate `b ⬝ᵥ z = -1` with
   support of cardinality at most `A.rank + 1`.
2. **Fourier–Motzkin Ordered-Field Farkas Lemma (`alternative`, `sparse_alternative`,
   `certificate_excludes_feasible`, `conic_farkas_alternative`)**:
   For every finite constraint system `A *ᵥ x ≤ b` over `K`, either `∃ x, A *ᵥ x ≤ b` or there
   exists a normalized `(rank A + 1)`-sparse certificate `0 ≤ y`, `Aᵀ *ᵥ y = 0`, `b ⬝ᵥ y = -1`,
   together with the conic alternative `∃ μ ≥ 0, Aᵀ *ᵥ μ = c` vs. `∃ v, A *ᵥ v ≤ 0 ∧ 0 < c ⬝ᵥ v`.
3. **Homogeneous Marked-Coordinate Subspace Duality (`subspace_coordinate_alternative`,
   `slackMap`, `slack_primal_iff`, `slack_orthogonal_iff`, `slack_dual_iff`)**:
   For any subspace `W ≤ (Fin n → K)` and coordinate `i : Fin n`, exactly one of `W` and
   `W.orthogonalBilin (dotProductBilin K K)` contains a nonnegative vector strictly positive at `i`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Optimization.Farkas

open Finset Matrix Module
open scoped BigOperators Matrix

universe u v

/-! ## Conic Carathéodory Sparsification -/

section Sparse

variable {K : Type v} {ι E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem reduce_nonneg_sum [AddCommGroup E] [Module K E]
    (v : ι → E) (c : ι → K)
    (hdir : ∀ (s : Finset ι), ¬LinearIndepOn K v (s : Set ι) →
      ∃ g : ι → K, (∑ i ∈ s, g i • v i) = 0 ∧ 0 ≤ ∑ i ∈ s, g i * c i ∧
        ∃ k ∈ s, 0 < g k)
    (s : Finset ι) (w : ι → K) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ (t : Finset ι) (z : ι → K), t ⊆ s ∧ LinearIndepOn K v (t : Set ι) ∧
      (∀ i ∈ t, 0 ≤ z i) ∧ (∑ i ∈ t, z i • v i) = ∑ i ∈ s, w i • v i ∧
      ∑ i ∈ t, z i * c i ≤ ∑ i ∈ s, w i * c i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with | _ s ih =>
  by_cases hind : LinearIndepOn K v (s : Set ι)
  · exact ⟨s, w, Subset.rfl, hind, hw, rfl, le_rfl⟩
  obtain ⟨g, hgz, hgc, k, hks, hk⟩ := hdir s hind
  let pos := s.filter fun i => 0 < g i
  obtain ⟨p, hp, hpmin⟩ := pos.exists_min_image (fun i => w i / g i)
    ⟨k, mem_filter.mpr ⟨hks, hk⟩⟩
  obtain ⟨hps, hpg⟩ := mem_filter.mp hp
  let a := w p / g p
  let w' := fun i => w i - a * g i
  have ha : 0 ≤ a := div_nonneg (hw p hps) hpg.le
  have hw' : ∀ i ∈ s, 0 ≤ w' i := by
    intro i hi
    apply sub_nonneg.mpr
    by_cases hgi : 0 < g i
    · exact (le_div_iff₀ hgi).mp (hpmin i (mem_filter.mpr ⟨hi, hgi⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hgi)).trans (hw i hi)
  have hpzero : w' p = 0 := by simp [w', a, hpg.ne']
  have heq : ∑ i ∈ s.erase p, w' i • v i = ∑ i ∈ s, w i • v i := by
    rw [sum_erase (f := fun i => w' i • v i) s (by simp [hpzero])]
    simp only [w', sub_smul, sum_sub_distrib, mul_smul, ← smul_sum, hgz, smul_zero, sub_zero]
  have hcost : ∑ i ∈ s.erase p, w' i * c i ≤ ∑ i ∈ s, w i * c i := by
    rw [sum_erase (f := fun i => w' i * c i) s (by simp [hpzero])]
    simp only [w', sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    exact sub_le_self _ (mul_nonneg ha hgc)
  obtain ⟨t, z, ht, hi, hz, hrep, hle⟩ := ih (s.erase p) (erase_ssubset hps) w'
    (fun i hi => hw' i (mem_of_mem_erase hi))
  exact ⟨t, z, ht.trans (erase_subset p s), hi, hz, hrep.trans heq, hle.trans hcost⟩

/-- Preserve a nonnegative sum on a linearly independent subset of its generators. -/
theorem independent_nonneg_sum_supported [Fintype ι] [AddCommGroup E] [Module K E]
    (v : ι → E) (w : ι → K) (hw : ∀ i, 0 ≤ w i) :
    ∃ z : ι → K, (∀ i, 0 ≤ z i) ∧ (∑ i, z i • v i) = ∑ i, w i • v i ∧
      LinearIndepOn K v (Function.support z) ∧ Function.support z ⊆ Function.support w := by
  classical
  have dir (s : Finset ι) (h : ¬LinearIndepOn K v (s : Set ι)) :
      ∃ g : ι → K, (∑ i ∈ s, g i • v i) = 0 ∧
        0 ≤ (∑ i ∈ s, g i * (0 : K)) ∧ ∃ k ∈ s, 0 < g k := by
    obtain ⟨u, hu, j, hj, hne⟩ := not_linearIndepOn_finset_iff.mp h
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact ⟨fun i => -u i, by simp [neg_smul, hu], by simp, j, hj, neg_pos.mpr hneg⟩
    · exact ⟨u, hu, by simp, j, hj, hpos⟩
  let S := univ.filter fun i => w i ≠ 0
  obtain ⟨t, z, htS, hind, hz, hrep, _⟩ := reduce_nonneg_sum v (fun _ => 0) dir S w
    (fun i _ => hw i)
  have hfull : (∑ i ∈ S, w i • v i) = ∑ i, w i • v i :=
    sum_filter_of_ne fun i _ hi hwz => hi (by simp [hwz])
  let z' := fun i => if i ∈ t then z i else 0
  have hsum : (∑ i, z' i • v i) = ∑ i ∈ t, z i • v i := by
    simp [z', ite_smul]
  have hsub : Function.support z' ⊆ (t : Set ι) := by
    intro i hi
    by_contra ht
    change i ∉ t at ht
    exact hi (by simp [z', ht])
  exact ⟨z', fun i => by dsimp [z']; split_ifs with hi; exacts [hz i hi, le_rfl],
    hsum.trans (hrep.trans hfull), hind.mono hsub,
    fun _ hi => (mem_filter.mp (htS (hsub hi))).2⟩

/-- A conic combination in finite dimension needs at most `finrank K E` active generators. -/
theorem sparse_nonneg_sum_supported [Fintype ι] [AddCommGroup E] [Module K E] [Module.Finite K E]
    (v : ι → E) (w : ι → K) (hw : ∀ i, 0 ≤ w i) :
    ∃ z : ι → K, (∀ i, 0 ≤ z i) ∧ (∑ i, z i • v i) = ∑ i, w i • v i ∧
      (univ.filter fun i => z i ≠ 0).card ≤ finrank K E ∧ Function.support z ⊆ Function.support w := by
  classical
  obtain ⟨z, hz, hsum, hind, hsup⟩ := independent_nonneg_sum_supported v w hw
  let t := univ.filter fun i => z i ≠ 0
  have h : LinearIndepOn K v (t : Set ι) := by simpa [t, Function.support] using hind
  exact ⟨z, hz, hsum, by simpa using h.fintype_card_le_finrank, hsup⟩

/-- Normalize and sparsify a Farkas certificate to `b ⬝ᵥ z = -1` and support size `≤ A.rank + 1`. -/
theorem sparse_certificate_supported {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) (b y : Fin m → K)
    (hy : 0 ≤ y) (hA : Aᵀ.mulVec y = 0) (hb : dotProduct b y < 0) :
    ∃ z : Fin m → K, 0 ≤ z ∧ Aᵀ.mulVec z = 0 ∧ dotProduct b z = -1 ∧
      (univ.filter fun i => z i ≠ 0).card ≤ A.rank + 1 ∧ Function.support z ⊆ Function.support y := by
  classical
  let W := Submodule.span K (Set.range A.row)
  let row (i : Fin m) : W := ⟨A.row i, Submodule.subset_span ⟨i, rfl⟩⟩
  let v (i : Fin m) := (row i, b i)
  let scale := (-dotProduct b y)⁻¹
  have hscale : 0 ≤ scale := (inv_pos.mpr (neg_pos.mpr hb)).le
  let w : Fin m → K := scale • y
  have hw (i : Fin m) : 0 ≤ w i := mul_nonneg hscale (hy i)
  have hAw : Aᵀ.mulVec w = 0 := by simp [w, Matrix.mulVec_smul, hA]
  have hbw : dotProduct b w = -1 := by
    rw [show w = scale • y from rfl, dotProduct_smul]
    simp [scale, hb.ne]
  obtain ⟨z, hz, hrep, hcard, hsupp⟩ := sparse_nonneg_sum_supported v w hw
  refine ⟨z, hz, ?_, ?_, ?_, ?_⟩
  · funext j
    let f : W × K →ₗ[K] K := (LinearMap.proj j).comp (W.subtype.comp (LinearMap.fst K W K))
    have h := congrArg f hrep
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change (∑ i, z i * A i j) = ∑ i, w i * A i j at h
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h.trans (by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hAw j)
  · have h := congrArg (LinearMap.snd K W K) hrep
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change (∑ i, z i * b i) = ∑ i, w i * b i at h
    simpa [dotProduct, mul_comm] using h.trans (by simpa [dotProduct, mul_comm] using hbw)
  · simpa [Module.finrank_prod, W, ← Matrix.rank_eq_finrank_span_row] using hcard
  · intro i hi hzero
    exact hsupp hi (by simp [w, hzero])

theorem sparse_certificate {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) (b y : Fin m → K)
    (hy : 0 ≤ y) (hA : Aᵀ.mulVec y = 0) (hb : dotProduct b y < 0) :
    ∃ z : Fin m → K, 0 ≤ z ∧ Aᵀ.mulVec z = 0 ∧ dotProduct b z = -1 ∧
      (univ.filter fun i => z i ≠ 0).card ≤ A.rank + 1 := by
  obtain ⟨z, hz, hA', hb', hc, _⟩ := sparse_certificate_supported A b y hy hA hb
  exact ⟨z, hz, hA', hb', hc⟩

end Sparse

/-! ## Fourier–Motzkin Ordered-Field Farkas Lemma -/

section Alternative

variable {K : Type v} [Field K] [LinearOrder K]

private noncomputable def weights {ι : Type u} [DecidableEq ι] (a : ι → K) :
    Matrix (ι ⊕ (ι × ι)) ι K := Matrix.of fun row =>
  match row with
  | .inl i => if a i = 0 then Pi.single i 1 else 0
  | .inr (i, j) => if a i < 0 ∧ 0 < a j
      then Pi.single i (-(a i)⁻¹) + Pi.single j (a j)⁻¹ else 0

private theorem weights_inl {ι : Type u} [Fintype ι] [DecidableEq ι] (a r : ι → K) (i : ι) :
    (weights a *ᵥ r) (.inl i) = if a i = 0 then r i else 0 := by
  change (if a i = 0 then Pi.single i 1 else 0) ⬝ᵥ r = _
  split <;> simp_all

private theorem weights_inr {ι : Type u} [Fintype ι] [DecidableEq ι] (a r : ι → K) (i j : ι) :
    (weights a *ᵥ r) (.inr (i, j)) = if a i < 0 ∧ 0 < a j then r j / a j - r i / a i else 0 := by
  change (if a i < 0 ∧ 0 < a j then Pi.single i (-(a i)⁻¹) + Pi.single j (a j)⁻¹ else 0) ⬝ᵥ r = _
  split <;> simp_all [add_dotProduct, div_eq_mul_inv, mul_comm, sub_eq_neg_add]

variable [IsStrictOrderedRing K]

private theorem weights_nonneg {ι : Type u} [DecidableEq ι] (a : ι → K)
    (q : ι ⊕ (ι × ι)) (i : ι) : 0 ≤ weights a q i := by
  rcases q with j | ⟨j, k⟩
  · by_cases hj : a j = 0
    · have hjpos : (0 : ι → K) ≤ Pi.single j 1 := Pi.single_nonneg.mpr zero_le_one
      simpa [weights, hj] using hjpos i
    · simp [weights, hj]
  · by_cases h : a j < 0 ∧ 0 < a k
    · simp only [weights, Matrix.of_apply, h]
      apply add_nonneg
      · have hj : (0 : ι → K) ≤ Pi.single j (-(a j)⁻¹) :=
          Pi.single_nonneg.mpr (neg_nonneg.mpr (inv_nonpos.mpr h.1.le))
        exact hj i
      · have hk : (0 : ι → K) ≤ Pi.single k (a k)⁻¹ :=
          Pi.single_nonneg.mpr (inv_nonneg.mpr h.2.le)
        exact hk i
    · simp [weights, h]

omit [IsStrictOrderedRing K] in
private theorem weights_annihilate {ι : Type u} [Fintype ι] [DecidableEq ι] (a : ι → K) :
    weights a *ᵥ a = 0 := by
  funext q
  rcases q with i | ⟨i, j⟩
  · by_cases h : a i = 0 <;> simp [weights_inl, h]
  · by_cases h : a i < 0 ∧ 0 < a j
    · simp [weights_inr, h, h.1.ne, h.2.ne']
    · simp [weights_inr, h]

private theorem choose_coordinate {ι : Type u} [Fintype ι] [DecidableEq ι] (a r : ι → K)
    (h : 0 ≤ weights a *ᵥ r) : ∃ t, ∀ i, a i * t ≤ r i := by
  classical
  have hz (i : ι) (hi : a i = 0) : 0 ≤ r i := by simpa [weights_inl, hi] using h (.inl i)
  have hp (i j : ι) (hi : a i < 0) (hj : 0 < a j) : r i / a i ≤ r j / a j := by
    simpa [weights_inr, hi, hj, sub_nonneg] using h (.inr (i, j))
  let L := Finset.univ.filter fun i => a i < 0
  by_cases hn : L.Nonempty
  · obtain ⟨i, hi, hmax⟩ := L.exists_max_image (fun i => r i / a i) hn
    have ai : a i < 0 := (Finset.mem_filter.mp hi).2
    refine ⟨r i / a i, fun j => ?_⟩
    rcases lt_trichotomy (a j) 0 with hj | hj | hj
    · have hji := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      simpa [mul_comm] using (div_le_iff_of_neg hj).mp hji
    · simpa [hj] using hz j hj
    · simpa [mul_comm] using (le_div_iff₀ hj).mp (hp i j ai hj)
  · let bounds := insert 0 (Finset.univ.image fun i => r i / a i)
    have hne : bounds.Nonempty := Finset.insert_nonempty _ _
    refine ⟨bounds.min' hne, fun j => ?_⟩
    rcases lt_trichotomy (a j) 0 with hj | hj | hj
    · exact (hn ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).elim
    · simpa [hj] using hz j hj
    · have hjb : r j / a j ∈ bounds :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      simpa [mul_comm] using (le_div_iff₀ hj).mp (bounds.min'_le _ hjb)

/-- Ordered-field Farkas alternative for `A *ᵥ x ≤ b` (valid for empty rows or variables as well). -/
theorem alternative (d : ℕ) : ∀ (ι : Type u) [Fintype ι] (A : Matrix ι (Fin d) K) (b : ι → K),
    (∃ x, A *ᵥ x ≤ b) ∨ (∃ y, 0 ≤ y ∧ A.transpose *ᵥ y = 0 ∧ b ⬝ᵥ y < 0) := by
  classical
  induction d with
  | zero =>
    intro ι _ A b
    by_cases h : ∀ i, 0 ≤ b i
    · refine Or.inl ⟨0, fun i => ?_⟩
      simpa [Matrix.mulVec, dotProduct] using h i
    · obtain ⟨i, hni⟩ := not_forall.mp h
      have hi := lt_of_not_ge hni
      refine Or.inr ⟨Pi.single i 1, ?_, Subsingleton.elim _ _, ?_⟩
      · intro j
        simp only [Pi.zero_apply, Pi.single_apply]
        split <;> simp
      · simpa using hi
  | succ d ih =>
    intro ι _ A b
    let a : ι → K := fun i => A i 0
    let B : Matrix ι (Fin d) K := Matrix.of fun i j => A i j.succ
    let W := weights a
    rcases ih (ι ⊕ (ι × ι)) (W * B) (W *ᵥ b) with ⟨x, hx⟩ | ⟨z, hz, hB, hb⟩
    · have h : 0 ≤ W *ᵥ (b - B *ᵥ x) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
        exact fun q => sub_nonneg.mpr (hx q)
      obtain ⟨t, ht⟩ := choose_coordinate a (b - B *ᵥ x) h
      refine Or.inl ⟨Fin.cons t x, fun i => ?_⟩
      change (∑ j, A i j * (Fin.cons t x : Fin (d + 1) → K) j) ≤ b i
      rw [Fin.sum_univ_succ]
      exact (le_sub_iff_add_le).mp (ht i)
    · let y := W.transpose *ᵥ z
      have hy : 0 ≤ y := fun i => dotProduct_nonneg_of_nonneg (fun j => weights_nonneg a j i) hz
      have hzero : a ⬝ᵥ y = 0 := by
        change a ⬝ᵥ (W.transpose *ᵥ z) = 0
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, weights_annihilate, zero_dotProduct]
      have htail : B.transpose *ᵥ y = 0 := by
        rw [Matrix.transpose_mul] at hB
        simpa only [y, Matrix.mulVec_mulVec] using hB
      refine Or.inr ⟨y, hy, funext (Fin.cases hzero (fun j => congrFun htail j)), ?_⟩
      change b ⬝ᵥ (W.transpose *ᵥ z) < 0
      simpa only [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] using hb

/-- Any Farkas certificate `0 ≤ y`, `Aᵀ y = 0`, `b ⬝ᵥ y < 0` excludes `A *ᵥ x ≤ b`. -/
theorem certificate_excludes_feasible {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ K) (b : ι → K) {y : ι → K} (hy : 0 ≤ y)
    (hA : A.transpose *ᵥ y = 0) (hb : b ⬝ᵥ y < 0) : ¬ ∃ x, A *ᵥ x ≤ b := by
  rintro ⟨x, hx⟩
  have h : 0 ≤ y ⬝ᵥ (b - A *ᵥ x) := dotProduct_nonneg_of_nonneg hy (fun i => sub_nonneg.mpr (hx i))
  rw [dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, zero_dotProduct,
    sub_zero, dotProduct_comm] at h
  exact (not_lt_of_ge h) hb

/-- Normalized sparse Farkas alternative (`b ⬝ᵥ y = -1`, support size `≤ A.rank + 1`). -/
theorem sparse_alternative {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    (∃ x, A *ᵥ x ≤ b) ∨
    (∃ y : Fin m → K, 0 ≤ y ∧ A.transpose *ᵥ y = 0 ∧ b ⬝ᵥ y = -1 ∧
      (Finset.univ.filter fun i => y i ≠ 0).card ≤ A.rank + 1) := by
  rcases alternative d (Fin m) A b with hx | ⟨y, hy, hA, hb⟩
  · exact Or.inl hx
  · exact Or.inr (sparse_certificate A b y hy hA hb)

/-- Homogeneous conic Farkas lemma over an ordered field `K`: for `A : Matrix (Fin m) (Fin d) K`
and `c : Fin d → K`, either `∃ μ ≥ 0, Aᵀ *ᵥ μ = c` or `∃ v, A *ᵥ v ≤ 0 ∧ 0 < c ⬝ᵥ v`. -/
theorem conic_farkas_alternative {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) (c : Fin d → K) :
    (∃ μ : Fin m → K, 0 ≤ μ ∧ A.transpose *ᵥ μ = c) ∨
    (∃ v : Fin d → K, A *ᵥ v ≤ 0 ∧ 0 < c ⬝ᵥ v) := by
  let M : Matrix ((Fin d ⊕ Fin d) ⊕ Fin m) (Fin m) K := Matrix.of fun r j =>
    match r with
    | .inl (.inl k) => A j k
    | .inl (.inr k) => -A j k
    | .inr i => if i = j then -1 else 0
  let rhs : (Fin d ⊕ Fin d) ⊕ Fin m → K := fun r =>
    match r with
    | .inl (.inl k) => c k
    | .inl (.inr k) => -c k
    | .inr _ => 0
  rcases alternative m ((Fin d ⊕ Fin d) ⊕ Fin m) M rhs with ⟨μ, hμ⟩ | ⟨y, hy0, hMy, hry⟩
  · refine Or.inl ⟨μ, fun i => ?_, funext fun k => ?_⟩
    · have hi := hμ (.inr i)
      have hval : (M *ᵥ μ) (.inr i) = -μ i := by
        simp [M, Matrix.mulVec, dotProduct]
      rw [hval] at hi
      exact neg_nonpos.mp hi
    · have h1 : (A.transpose *ᵥ μ) k ≤ c k := by
        simpa [M, rhs, Matrix.mulVec, Matrix.transpose_apply, dotProduct] using hμ (.inl (.inl k))
      have h2 : -(A.transpose *ᵥ μ) k ≤ -c k := by
        simpa [M, rhs, Matrix.mulVec, Matrix.transpose_apply, dotProduct, neg_mul] using
          hμ (.inl (.inr k))
      exact le_antisymm h1 (neg_le_neg_iff.mp h2)
  · let yPos : Fin d → K := fun k => y (.inl (.inl k))
    let yNeg : Fin d → K := fun k => y (.inl (.inr k))
    let ySlack : Fin m → K := fun i => y (.inr i)
    let v : Fin d → K := yNeg - yPos
    refine Or.inr ⟨v, fun j => ?_, ?_⟩
    · have hj := congrFun hMy j
      have hdecomp : (M.transpose *ᵥ y) j = (A *ᵥ yPos) j - (A *ᵥ yNeg) j - ySlack j := by
        change (∑ r : (Fin d ⊕ Fin d) ⊕ Fin m, M r j * y r) = _
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hS : (∑ i : Fin m, (if i = j then (-1 : K) else 0) * y (.inr i)) = -ySlack j := by
          simp [ySlack]
        simp only [M, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib, hS]
        change (A *ᵥ yPos) j + -(A *ᵥ yNeg) j + -ySlack j = _
        ring
      rw [hdecomp, Pi.zero_apply] at hj
      have hAv : (A *ᵥ v) j = -ySlack j := by
        change (A *ᵥ (yNeg - yPos)) j = -ySlack j
        rw [Matrix.mulVec_sub]
        dsimp
        linarith
      rw [hAv]
      exact neg_nonpos.mpr (hy0 (.inr j))
    · have hrdecomp : rhs ⬝ᵥ y = c ⬝ᵥ yPos - c ⬝ᵥ yNeg := by
        change (∑ r : (Fin d ⊕ Fin d) ⊕ Fin m, rhs r * y r) = _
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [rhs, neg_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_const_zero, add_zero]
        change c ⬝ᵥ yPos + -(c ⬝ᵥ yNeg) = c ⬝ᵥ yPos - c ⬝ᵥ yNeg
        ring
      rw [hrdecomp] at hry
      have hcv : c ⬝ᵥ v = c ⬝ᵥ yNeg - c ⬝ᵥ yPos := by
        dsimp [v]; rw [dotProduct_sub]
      linarith

end Alternative

/-! ## Homogeneous Marked-Coordinate Subspace Duality -/

section Subspace

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Exactly one of a subspace `W` and its dot-product orthogonal complement contains a nonnegative
vector strictly positive at coordinate `i`. -/
theorem subspace_coordinate_alternative {n : ℕ} (W : Submodule K (Fin n → K)) (i : Fin n) :
    (∃ x ∈ W, 0 ≤ x ∧ 0 < x i) ↔
      ¬ ∃ y ∈ W.orthogonalBilin (dotProductBilin K K), 0 ≤ y ∧ 0 < y i := by
  constructor
  · rintro ⟨x, hx, hx₀, hxi⟩ ⟨y, hy, hy₀, hyi⟩
    have hxy : 0 < x ⬝ᵥ y := Finset.sum_pos' (fun j _ => mul_nonneg (hx₀ j) (hy₀ j))
      ⟨i, Finset.mem_univ _, mul_pos hxi hyi⟩
    exact hxy.ne' (hy x hx)
  · intro hno
    let e := (Module.finBasis K W).equivFun
    let f := W.subtype.comp e.symm.toLinearMap
    let M := LinearMap.toMatrix' f
    let u : Fin n → K := Pi.single i 1
    rcases alternative (Module.finrank K W) (Fin n) (-M) (-u) with ⟨z, hz⟩ | ⟨y, hy, hM, hu⟩
    · have hdom : u ≤ M *ᵥ z := fun j => by
        simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hz j
      have hm : M *ᵥ z ∈ W := by rw [LinearMap.toMatrix'_mulVec]; exact (e.symm z).property
      have hu₀ : 0 ≤ u := Pi.single_nonneg.mpr zero_le_one
      have hui : (1 : K) ≤ (M *ᵥ z) i := by simpa [u] using hdom i
      exact ⟨_, hm, hu₀.trans hdom, zero_lt_one.trans_le hui⟩
    · apply False.elim ∘ hno
      have hM₀ : M.transpose *ᵥ y = 0 := by simpa [Matrix.neg_mulVec] using hM
      have hyi : 0 < y i := by simpa [u] using hu
      refine ⟨y, ?_, hy, hyi⟩
      intro x hx
      change x ⬝ᵥ y = 0
      have heq : M *ᵥ e ⟨x, hx⟩ = x := by simp [M, f]
      rw [← heq, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM₀,
        zero_dotProduct]

variable {m d : ℕ}

/-- Homogeneous slack parametrization `(β, u) ↦ (β, β b - A u)`. -/
def slackMap (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    (K × (Fin d → K)) →ₗ[K] (Fin (m + 1) → K) where
  toFun z := Fin.cons z.1 (z.1 • b - A *ᵥ z.2)
  map_add' z w := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [Matrix.mulVec_add, add_smul]
      ring
  map_smul' r z := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [Matrix.mulVec_smul, mul_sub, mul_assoc]

/-- A marked nonnegative slack vector is equivalent to a primal feasible point over `K`. -/
theorem slack_primal_iff (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    (∃ w ∈ LinearMap.range (slackMap A b), 0 ≤ w ∧ 0 < w 0) ↔ ∃ x, A *ᵥ x ≤ b := by
  constructor
  · rintro ⟨_, ⟨⟨β, u⟩, rfl⟩, hn, hp⟩
    change 0 < β at hp
    refine ⟨β⁻¹ • u, fun i => ?_⟩
    rw [Matrix.mulVec_smul]
    change β⁻¹ * (A *ᵥ u) i ≤ b i
    have hi : 0 ≤ β * b i - (A *ᵥ u) i := hn i.succ
    simpa only [div_eq_inv_mul] using
      (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using sub_nonneg.mp hi)
  · rintro ⟨x, hx⟩
    refine ⟨slackMap A b (1, x), ⟨_, rfl⟩, fun i => ?_, zero_lt_one⟩
    refine Fin.cases zero_le_one (fun j => ?_) i
    change 0 ≤ 1 * b j - (A *ᵥ x) j
    simpa only [one_mul, sub_nonneg] using hx j

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem slack_pairing (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (β q : K)
    (u : Fin d → K) (y : Fin m → K) :
    slackMap A b (β, u) ⬝ᵥ Fin.cons q y = β * (q + b ⬝ᵥ y) - (A.transpose *ᵥ y) ⬝ᵥ u := by
  change (Fin.cons β (β • b - A *ᵥ u) : Fin (m + 1) → K) ⬝ᵥ Fin.cons q y = _
  rw [show (Fin.cons β (β • b - A *ᵥ u) : Fin (m + 1) → K) ⬝ᵥ Fin.cons q y =
      β * q + (β • b - A *ᵥ u) ⬝ᵥ y from Fin.sum_univ_succ _]
  rw [sub_dotProduct, smul_dotProduct, dotProduct_comm (A *ᵥ u), Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, smul_eq_mul]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Orthogonality to the homogeneous slack subspace is equivalent to the Farkas equations. -/
theorem slack_orthogonal_iff (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (q : K)
    (y : Fin m → K) :
    (Fin.cons q y : Fin (m + 1) → K) ∈ (LinearMap.range (slackMap A b)).orthogonalBilin
        (dotProductBilin K K) ↔ A.transpose *ᵥ y = 0 ∧ b ⬝ᵥ y = -q := by
  constructor
  · intro h
    have hh (β : K) (u : Fin d → K) : β * (q + b ⬝ᵥ y) - (A.transpose *ᵥ y) ⬝ᵥ u = 0 :=
      (slack_pairing A b β q u y).symm.trans (h _ ⟨(β, u), rfl⟩)
    refine ⟨dotProduct_eq_zero _ (fun u => ?_), ?_⟩
    · simpa using hh 0 u
    · have hsum : q + b ⬝ᵥ y = 0 := by simpa using hh 1 0
      exact eq_neg_of_add_eq_zero_right hsum
  · rintro ⟨hne, heq⟩ _ ⟨⟨β, u⟩, rfl⟩
    change slackMap A b (β, u) ⬝ᵥ Fin.cons q y = 0
    simp [slack_pairing, hne, heq]

/-- A dual slack witness gives a Farkas certificate with strictly negative inner product `b ⬝ᵥ y`. -/
theorem slack_dual_iff (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    (∃ w ∈ (LinearMap.range (slackMap A b)).orthogonalBilin (dotProductBilin K K),
      0 ≤ w ∧ 0 < w 0) ↔ ∃ y : Fin m → K, 0 ≤ y ∧ A.transpose *ᵥ y = 0 ∧ b ⬝ᵥ y < 0 := by
  constructor
  · rintro ⟨w, hw, hn, hp⟩
    have ho := (slack_orthogonal_iff A b (w 0) (Fin.tail w)).mp (by simpa using hw)
    exact ⟨Fin.tail w, fun i => hn i.succ, ho.1, ho.2.trans_lt (neg_neg_of_pos hp)⟩
  · rintro ⟨y, hn, hA, hneg⟩
    refine ⟨Fin.cons (-(b ⬝ᵥ y)) y, (slack_orthogonal_iff _ _ _ _).mpr ⟨hA, by simp⟩,
      fun i => ?_, neg_pos.mpr hneg⟩
    exact Fin.cases (neg_pos.mpr hneg).le hn i

end Subspace

end TruthMines.Core.Optimization.Farkas
