module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TruthMines.Results.Conway99Graph.Basic
public import TruthMines.Results.Conway99Graph.CubicSurfaceCert
public import TruthMines.Results.Conway99Graph.SchlafliEmbedding

/-!
# Minimum Non-Binary Weight Obstruction and the `21`-Pure-Triangle Bound

Suppose `H₀ : SimpleGraph I₀` embeds as an induced subgraph into the `27`-line cubic-surface
intersection graph `cubicSurfaceLinesGraph` (`srg(27, 10, 1, 5)`) and its adjacency matrix `A₀`
admits a `{0, 1}`-valued matrix `C₀ : Matrix I₀ S ℝ` satisfying
`A₀ * A₀ + C₀ * C₀ᵀ = 6 • 1 + 6 • J - 5 • A₀`
(the exact pure-triangle structural equation arising from `(M_ours)|_{I₀ × I₀} = 0` in a
`33`-triangle partition of a putative Conway 99-graph).

This module proves:

* `cubicKMatrix_range_small_bad` (**Minimum Non-Binary Weight Theorem** on
  `range(K_sig) = range(1 + J - A_sig)`): every vector `y = K_sig *ᵥ z` on `Fin 27` having at most
  `5` coordinates outside `{0, 1}` is equal to `0`, `1`, `K_sig · w₀`, or `1 - K_sig · w₀` for some
  non-binary coordinate `w₀` (in particular, no vector in `range(K_sig)` has `2, 3, 4,` or `5`
  non-binary coordinates);
* `pure_binary_factorization_card_le_21`: any induced subgraph `H₀` of
  `cubicSurfaceLinesGraph` admitting such a `{0, 1}` factorization has **`Fintype.card I₀ ≤ 21`**.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.Conway99Graph

open scoped BigOperators Matrix

/-! ## Subspace inclusion from dot-product orthogonality -/

theorem submodule_le_of_dot_orth {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (U₁ U₂ : Submodule ℝ (I₀ → ℝ))
    (h : ∀ α : I₀ → ℝ, (∀ v ∈ U₂, ∑ i : I₀, α i * v i = 0) →
      ∀ v ∈ U₁, ∑ i : I₀, α i * v i = 0) :
    U₁ ≤ U₂ := by
  let e : (I₀ → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ I₀ := (WithLp.linearEquiv 2 ℝ (I₀ → ℝ)).symm
  let W₁ : Submodule ℝ (EuclideanSpace ℝ I₀) := U₁.map e.toLinearMap
  let W₂ : Submodule ℝ (EuclideanSpace ℝ I₀) := U₂.map e.toLinearMap
  have horth : W₂ᗮ ≤ W₁ᗮ := by
    intro α hα
    rw [Submodule.mem_orthogonal] at hα ⊢
    intro w hw
    rcases hw with ⟨v, hv, rfl⟩
    have hα2 : ∀ v₂ ∈ U₂, ∑ i : I₀, (e.symm α) i * v₂ i = 0 := by
      intro v₂ hv₂
      have h0 := hα (e v₂) ⟨v₂, hv₂, rfl⟩
      simpa [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using h0
    have h1 := h (e.symm α) hα2 v hv
    simpa [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using h1
  have hle : W₁ ≤ W₂ := by
    rw [← W₁.orthogonal_orthogonal, ← W₂.orthogonal_orthogonal]
    exact Submodule.orthogonal_le horth
  intro v hv
  have hm : e v ∈ W₂ := hle ⟨v, hv, rfl⟩
  rcases hm with ⟨v₂, hv₂, heq⟩
  rwa [← e.injective heq]

/-! ## Degree, common neighbors, and `5`-blade windmills of `cubicSurfaceLinesGraph` -/

theorem cubicSurfaceLinesGraph_adjMatrix_sq_apply_eq_common (u v : Fin 27) :
    (cubicSurfaceLinesGraph.adjMatrix ℝ * cubicSurfaceLinesGraph.adjMatrix ℝ) u v =
      ((cubicSurfaceLinesGraph.neighborFinset u ∩
        cubicSurfaceLinesGraph.neighborFinset v).card : ℝ) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ w : Fin 27,
      cubicSurfaceLinesGraph.adjMatrix ℝ u w * cubicSurfaceLinesGraph.adjMatrix ℝ w v =
        if w ∈ cubicSurfaceLinesGraph.neighborFinset u ∩
            cubicSurfaceLinesGraph.neighborFinset v then (1 : ℝ) else 0 := by
    intro w
    have hwv : cubicSurfaceLinesGraph.Adj w v ↔ cubicSurfaceLinesGraph.Adj v w :=
      cubicSurfaceLinesGraph.adj_comm w v
    by_cases huw : cubicSurfaceLinesGraph.Adj u w <;>
      by_cases hvw : cubicSurfaceLinesGraph.Adj v w <;>
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborFinset, huw, hvw, hwv]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  congr 2
  ext w
  simp

theorem cubicSurfaceLinesGraph_card_neighborFinset (u : Fin 27) :
    (cubicSurfaceLinesGraph.neighborFinset u).card = 10 := by
  have h1 := cubicSurfaceLinesGraph_adjMatrix_sq_apply_eq_common u u
  rw [Finset.inter_self, cubicSurfaceLinesGraph_adjMatrix_sq] at h1
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    onesMatrix_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte,
    smul_eq_mul] at h1
  have h2 : ((cubicSurfaceLinesGraph.neighborFinset u).card : ℝ) = ((10 : Nat) : ℝ) := by
    norm_num at h1 ⊢; linarith
  exact Nat.cast_injective h2

theorem cubicSurfaceLinesGraph_common_adj {u v : Fin 27}
    (hadj : cubicSurfaceLinesGraph.Adj u v) :
    (cubicSurfaceLinesGraph.neighborFinset u ∩
      cubicSurfaceLinesGraph.neighborFinset v).card = 1 := by
  have hne : u ≠ v := hadj.ne
  have h1 := cubicSurfaceLinesGraph_adjMatrix_sq_apply_eq_common u v
  rw [cubicSurfaceLinesGraph_adjMatrix_sq] at h1
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
    onesMatrix_apply, SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte, smul_eq_mul] at h1
  norm_num at h1
  exact_mod_cast h1.symm

theorem cubicSurfaceLinesGraph_common_nonadj {u v : Fin 27} (hne : u ≠ v)
    (hnon : ¬ cubicSurfaceLinesGraph.Adj u v) :
    (cubicSurfaceLinesGraph.neighborFinset u ∩
      cubicSurfaceLinesGraph.neighborFinset v).card = 5 := by
  have h1 := cubicSurfaceLinesGraph_adjMatrix_sq_apply_eq_common u v
  rw [cubicSurfaceLinesGraph_adjMatrix_sq] at h1
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
    onesMatrix_apply, SimpleGraph.adjMatrix_apply, hnon, ↓reduceIte, smul_eq_mul] at h1
  have h2 : ((cubicSurfaceLinesGraph.neighborFinset u ∩
      cubicSurfaceLinesGraph.neighborFinset v).card : ℝ) = ((5 : Nat) : ℝ) := by
    norm_num at h1 ⊢; linarith
  exact Nat.cast_injective h2

/-- Every vertex `v : Fin 27` of `cubicSurfaceLinesGraph` has `5` pairwise vertex-disjoint
triangles `(v, b₁ a, b₂ a)` (`a : Fin 5`). -/
theorem cubicSurfaceLinesGraph_exists_windmill (v : Fin 27) :
    ∃ b₁ b₂ : Fin 5 → Fin 27,
      (∀ a : Fin 5,
        cubicSurfaceLinesGraph.Adj v (b₁ a) ∧
        cubicSurfaceLinesGraph.Adj v (b₂ a) ∧
        cubicSurfaceLinesGraph.Adj (b₁ a) (b₂ a)) ∧
      (∀ a b : Fin 5, a ≠ b →
        b₁ a ≠ b₁ b ∧ b₁ a ≠ b₂ b ∧ b₂ a ≠ b₁ b ∧ b₂ a ≠ b₂ b) := by
  have h0 := checkCubicGraphProps_true
  unfold checkCubicGraphProps at h0
  simp only [Bool.and_eq_true] at h0
  have hw := list_all_range_mem h0.1.1.2 v.2
  simp only [Bool.and_eq_true] at hw
  have hall := hw.2
  let blades := listGet cubicWindmills v.1 []
  have hlt1 : ∀ a : Fin 5, (listGet blades a.1 (0, 0)).1 < 27 := by
    intro a
    have ha := list_all_range_mem hall a.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ha.1.1.1.1.1
  have hlt2 : ∀ a : Fin 5, (listGet blades a.1 (0, 0)).2 < 27 := by
    intro a
    have ha := list_all_range_mem hall a.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ha.1.1.1.1.2
  let b₁ : Fin 5 → Fin 27 := fun a => ⟨(listGet blades a.1 (0, 0)).1, hlt1 a⟩
  let b₂ : Fin 5 → Fin 27 := fun a => ⟨(listGet blades a.1 (0, 0)).2, hlt2 a⟩
  refine ⟨b₁, b₂, ?_, ?_⟩
  · intro a
    have ha := list_all_range_mem hall a.2
    simp only [Bool.and_eq_true] at ha
    exact ⟨ha.1.1.1.2, ha.1.1.2, ha.1.2⟩
  · intro a b hab
    have ha := list_all_range_mem hall a.2
    simp only [Bool.and_eq_true] at ha
    have hab_chk := list_all_range_mem ha.2 b.2
    have hneq_b : (a.1 == b.1) = false := beq_false_of_ne (Fin.val_ne_of_ne hab)
    simp only [hneq_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hab_chk
    exact ⟨fun h => hab_chk.1.1.1 (congr_arg Fin.val h),
           fun h => hab_chk.1.1.2 (congr_arg Fin.val h),
           fun h => hab_chk.1.2 (congr_arg Fin.val h),
           fun h => hab_chk.2 (congr_arg Fin.val h)⟩

/-- Pigeonhole on the `5` disjoint blades of `v`: if `< 5` neighbors of `v` lie in `B`, then `v`
has a blade `(p, q)` completely disjoint from `B`. -/
theorem exists_disjoint_blade_of_card_lt_five (v : Fin 27) (B : Finset (Fin 27))
    (hcard : (B ∩ cubicSurfaceLinesGraph.neighborFinset v).card < 5) :
    ∃ p q : Fin 27,
      cubicSurfaceLinesGraph.Adj v p ∧
      cubicSurfaceLinesGraph.Adj v q ∧
      cubicSurfaceLinesGraph.Adj p q ∧
      p ∉ B ∧ q ∉ B := by
  obtain ⟨b₁, b₂, htri, hdisj⟩ := cubicSurfaceLinesGraph_exists_windmill v
  by_contra hnone
  push Not at hnone
  have hhit : ∀ a : Fin 5, ∃ w : Fin 27,
      (w = b₁ a ∨ w = b₂ a) ∧ w ∈ B ∩ cubicSurfaceLinesGraph.neighborFinset v := by
    intro a
    obtain ⟨hv1, hv2, h12⟩ := htri a
    by_cases h1 : b₁ a ∈ B
    · exact ⟨b₁ a, Or.inl rfl,
        Finset.mem_inter.mpr ⟨h1, (cubicSurfaceLinesGraph.mem_neighborFinset _ _).mpr hv1⟩⟩
    · have h2 : b₂ a ∈ B := hnone (b₁ a) (b₂ a) hv1 hv2 h12 h1
      exact ⟨b₂ a, Or.inr rfl,
        Finset.mem_inter.mpr ⟨h2, (cubicSurfaceLinesGraph.mem_neighborFinset _ _).mpr hv2⟩⟩
  let pick : Fin 5 → Fin 27 := fun a => Classical.choose (hhit a)
  have hpick_inj : Function.Injective pick := by
    intro a b hab
    by_contra hne
    obtain ⟨d11, d12, d21, d22⟩ := hdisj a b hne
    have ha := (Classical.choose_spec (hhit a)).1
    have hb := (Classical.choose_spec (hhit b)).1
    change pick a = _ ∨ pick a = _ at ha
    change pick b = _ ∨ pick b = _ at hb
    rw [hab] at ha
    rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
    · exact d11 (ha1.symm.trans hb1)
    · exact d12 (ha1.symm.trans hb2)
    · exact d21 (ha2.symm.trans hb1)
    · exact d22 (ha2.symm.trans hb2)
  have himg_sub : Finset.univ.image pick ⊆ B ∩ cubicSurfaceLinesGraph.neighborFinset v := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩
    exact (Classical.choose_spec (hhit a)).2
  have h5 : 5 ≤ (B ∩ cubicSurfaceLinesGraph.neighborFinset v).card := by
    have hc := Finset.card_le_card himg_sub
    rwa [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- Every vertex `w ∈ B` with `B.card ≤ 5` has at least one blade `(p, q)` disjoint from `B`. -/
theorem exists_disjoint_blade_of_mem_le_five {B : Finset (Fin 27)} (hB : B.card ≤ 5)
    {w : Fin 27} (hw : w ∈ B) :
    ∃ p q : Fin 27,
      cubicSurfaceLinesGraph.Adj w p ∧
      cubicSurfaceLinesGraph.Adj w q ∧
      cubicSurfaceLinesGraph.Adj p q ∧
      p ∉ B ∧ q ∉ B := by
  apply exists_disjoint_blade_of_card_lt_five w B
  have hsub : B ∩ cubicSurfaceLinesGraph.neighborFinset w ⊆ B.erase w := by
    intro u hu
    obtain ⟨huB, huN⟩ := Finset.mem_inter.mp hu
    refine Finset.mem_erase.mpr ⟨?_, huB⟩
    intro heq
    subst heq
    exact cubicSurfaceLinesGraph.irrefl ((cubicSurfaceLinesGraph.mem_neighborFinset _ _).mp huN)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hw] at hle
  omega

/-- Whenever `B.card ≤ 5`, there exists a triangle `(v', p, q)` completely disjoint from `B`. -/
theorem exists_disjoint_triangle_of_card_le_five {B : Finset (Fin 27)} (hB : B.card ≤ 5) :
    ∃ v' p q : Fin 27,
      cubicSurfaceLinesGraph.Adj v' p ∧
      cubicSurfaceLinesGraph.Adj v' q ∧
      cubicSurfaceLinesGraph.Adj p q ∧
      v' ∉ B ∧ p ∉ B ∧ q ∉ B := by
  have hex_good : (Finset.univ \ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc : (Finset.univ \ B).card = 0 := by simp [hemp]
    have hsub : B ⊆ Finset.univ := Finset.subset_univ B
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨v₀, hv₀⟩ := hex_good
  have hv₀_not : v₀ ∉ B := (Finset.mem_sdiff.mp hv₀).2
  by_cases hlt : (B ∩ cubicSurfaceLinesGraph.neighborFinset v₀).card < 5
  · obtain ⟨p, q, hp1, hp2, hpq, hpB, hqB⟩ := exists_disjoint_blade_of_card_lt_five v₀ B hlt
    exact ⟨v₀, p, q, hp1, hp2, hpq, hv₀_not, hpB, hqB⟩
  · have h5 : (B ∩ cubicSurfaceLinesGraph.neighborFinset v₀).card = 5 := by
      have hle : (B ∩ cubicSurfaceLinesGraph.neighborFinset v₀).card ≤ B.card :=
        Finset.card_le_card Finset.inter_subset_left
      omega
    have hB_eq : B ∩ cubicSurfaceLinesGraph.neighborFinset v₀ = B :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hB_sub : B ⊆ cubicSurfaceLinesGraph.neighborFinset v₀ := by
      intro x hx
      rw [← hB_eq] at hx
      exact (Finset.mem_inter.mp hx).2
    have hN_sdiff : (cubicSurfaceLinesGraph.neighborFinset v₀ \ B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hc : (cubicSurfaceLinesGraph.neighborFinset v₀ \ B).card = 0 := by simp [hemp]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB_sub, cubicSurfaceLinesGraph_card_neighborFinset v₀] at hc
      omega
    obtain ⟨v₁, hv₁⟩ := hN_sdiff
    obtain ⟨hv₁N, hv₁_not⟩ := Finset.mem_sdiff.mp hv₁
    have hadj01 : cubicSurfaceLinesGraph.Adj v₀ v₁ := (cubicSurfaceLinesGraph.mem_neighborFinset _ _).mp hv₁N
    have hsub1 : B ∩ cubicSurfaceLinesGraph.neighborFinset v₁ ⊆
        cubicSurfaceLinesGraph.neighborFinset v₀ ∩ cubicSurfaceLinesGraph.neighborFinset v₁ := by
      intro x hx
      obtain ⟨hxB, hxN⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨hB_sub hxB, hxN⟩
    have hle1 : (B ∩ cubicSurfaceLinesGraph.neighborFinset v₁).card ≤ 1 := by
      rw [← cubicSurfaceLinesGraph_common_adj hadj01]
      exact Finset.card_le_card hsub1
    obtain ⟨p, q, hp1, hp2, hpq, hpB, hqB⟩ :=
      exists_disjoint_blade_of_card_lt_five v₁ B (by omega)
    exact ⟨v₁, p, q, hp1, hp2, hpq, hv₁_not, hpB, hqB⟩

/-! ## Positive-semidefiniteness, nullspace, triangle sum, and interpolation on `cubicKMatrix` -/

theorem three_smul_cubicKMatrix :
    (3 : ℝ) • cubicKMatrix = cubicGramMatrix + (2 : ℝ) • onesMatrix (Fin 27) := by
  rw [cubicKMatrix_eq, cubicGramMatrix_eq]
  ext u v
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, onesMatrix_apply, smul_eq_mul]
  ring

theorem cubicKMatrix_posSemidef_and_ker (x : Fin 27 → ℝ) :
    (0 ≤ ∑ u : Fin 27, ∑ v : Fin 27, x u * cubicKMatrix u v * x v) ∧
      ((∑ u : Fin 27, ∑ v : Fin 27, x u * cubicKMatrix u v * x v = 0) →
        cubicKMatrix *ᵥ x = 0) := by
  have hdecomp : (3 : ℝ) * (∑ u : Fin 27, ∑ v : Fin 27, x u * cubicKMatrix u v * x v) =
      (∑ u : Fin 27, ∑ v : Fin 27, x u * cubicGramMatrix u v * x v) +
        (2 : ℝ) * (∑ u : Fin 27, x u) ^ 2 := by
    have hentry : ∀ u v : Fin 27,
        (3 : ℝ) * cubicKMatrix u v = cubicGramMatrix u v + 2 := by
      intro u v
      have h := congr_fun (congr_fun three_smul_cubicKMatrix u) v
      simpa [Matrix.smul_apply, Matrix.add_apply, onesMatrix_apply, smul_eq_mul] using h
    calc
      (3 : ℝ) * (∑ u : Fin 27, ∑ v : Fin 27, x u * cubicKMatrix u v * x v)
        = ∑ u : Fin 27, ∑ v : Fin 27, x u * ((3 : ℝ) * cubicKMatrix u v) * x v := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
      _ = (∑ u : Fin 27, ∑ v : Fin 27, x u * cubicGramMatrix u v * x v) +
            (2 : ℝ) * ∑ u : Fin 27, ∑ v : Fin 27, x u * x v := by
            simp_rw [hentry]
            have hsplit : ∀ u : Fin 27,
                (∑ v : Fin 27, x u * (cubicGramMatrix u v + 2) * x v) =
                  (∑ v : Fin 27, x u * cubicGramMatrix u v * x v) +
                    (2 : ℝ) * ∑ v : Fin 27, x u * x v := by
              intro u
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => by ring
            simp_rw [hsplit]
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ u : Fin 27, ∑ v : Fin 27, x u * cubicGramMatrix u v * x v) +
            (2 : ℝ) * (∑ u : Fin 27, x u) ^ 2 := by
            congr 2
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
  have hG_nonneg := cubicGramMatrix_posSemidef x
  have hS_nonneg : 0 ≤ (2 : ℝ) * (∑ u : Fin 27, x u) ^ 2 := by positivity
  refine ⟨by linarith, fun hzero => ?_⟩
  have hG_zero : (∑ u : Fin 27, ∑ v : Fin 27, x u * cubicGramMatrix u v * x v) = 0 := by
    linarith
  have hsum_zero : (∑ u : Fin 27, x u) = 0 := by
    have hsq0 : (∑ u : Fin 27, x u) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq0
  have h18 : (18 : ℝ) * (∑ u : Fin 27, ∑ v : Fin 27, x u * cubicGramMatrix u v * x v) =
      ∑ w : Fin 27, (∑ u : Fin 27, cubicGramMatrix w u * x u) ^ 2 := by
    have hm_all : ∀ u v : Fin 27, (18 : ℝ) * cubicGramMatrix u v =
        ∑ w : Fin 27, cubicGramMatrix w u * cubicGramMatrix w v := by
      intro u v
      have hm := congr_fun (congr_fun cubicGramMatrix_mul_self u) v
      have hsym : ∀ w : Fin 27,
          cubicGramMatrix u w * cubicGramMatrix w v =
            cubicGramMatrix w u * cubicGramMatrix w v := by
        intro w
        have hwu : cubicGramMatrix u w = cubicGramMatrix w u :=
          congr_fun (congr_fun cubicGramMatrix_transpose w) u
        rw [hwu]
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul] at hm
      simp_rw [hsym] at hm
      exact hm.symm
    calc
      (18 : ℝ) * (∑ u : Fin 27, ∑ v : Fin 27, x u * cubicGramMatrix u v * x v)
        = ∑ u : Fin 27, ∑ v : Fin 27, x u * ((18 : ℝ) * cubicGramMatrix u v) * x v := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ u : Fin 27, ∑ v : Fin 27, ∑ w : Fin 27,
            (cubicGramMatrix w u * x u) * (cubicGramMatrix w v * x v) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [hm_all u v, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ w : Fin 27, (∑ u : Fin 27, cubicGramMatrix w u * x u) ^ 2 := by
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext u
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [sq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_mul]
  rw [hG_zero, mul_zero] at h18
  have hGw_zero : ∀ w : Fin 27, (∑ u : Fin 27, cubicGramMatrix w u * x u) = 0 := by
    intro w
    have hsq_w := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg _).mp h18.symm w
      (Finset.mem_univ w)
    exact sq_eq_zero_iff.mp hsq_w
  ext w
  change (∑ u : Fin 27, cubicKMatrix w u * x u) = 0
  have h3 : (3 : ℝ) * (∑ u : Fin 27, cubicKMatrix w u * x u) =
      (∑ u : Fin 27, cubicGramMatrix w u * x u) + (2 : ℝ) * ∑ u : Fin 27, x u := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h := congr_fun (congr_fun three_smul_cubicKMatrix w) u
    simp only [Matrix.smul_apply, Matrix.add_apply, onesMatrix_apply, smul_eq_mul] at h
    calc
      3 * (cubicKMatrix w u * x u) = (3 * cubicKMatrix w u) * x u := by ring
      _ = (cubicGramMatrix w u + 2 * 1) * x u := by rw [h]
      _ = cubicGramMatrix w u * x u + 2 * x u := by ring
  rw [hGw_zero w, hsum_zero] at h3
  linarith

theorem cubicKMatrix_triangle_col_sum {a b c : Fin 27}
    (hab : cubicSurfaceLinesGraph.Adj a b)
    (hac : cubicSurfaceLinesGraph.Adj a c)
    (hbc : cubicSurfaceLinesGraph.Adj b c) (w : Fin 27) :
    cubicKMatrix a w + cubicKMatrix b w + cubicKMatrix c w = 2 := by
  have hord : ∀ {x y z : Fin 27}, x.1 < y.1 → y.1 < z.1 →
      cubicSurfaceLinesGraph.Adj x y →
      cubicSurfaceLinesGraph.Adj x z →
      cubicSurfaceLinesGraph.Adj y z →
      cubicKMatrix x w + cubicKMatrix y w + cubicKMatrix z w = 2 := by
    intro x y z hxy hyz h1 h2 h3
    have h0 := checkCubicGraphProps_true
    unfold checkCubicGraphProps at h0
    simp only [Bool.and_eq_true] at h0
    have htri := h0.1.2
    have hx := list_all_range_mem htri x.2
    have hy := list_all_range_mem hx y.2
    have hc1 : (x.1 < y.1 && cubicAdjNat x.1 y.1) = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hxy, h1⟩
    simp only [hc1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hy
    have hz := list_all_range_mem hy z.2
    have hc2 : ((y.1 < z.1 && cubicAdjNat x.1 z.1) && cubicAdjNat y.1 z.1) = true :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hyz, h2⟩, h3⟩
    simp only [hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hz
    have hw := beq_iff_eq.mp (list_all_range_mem hz w.2)
    have hcast := congr_arg (Int.cast : Int → ℝ) hw
    push_cast at hcast
    simpa [cubicKMatrix] using hcast
  have hne_ab : a.1 ≠ b.1 := Fin.val_ne_of_ne hab.ne
  have hne_ac : a.1 ≠ c.1 := Fin.val_ne_of_ne hac.ne
  have hne_bc : b.1 ≠ c.1 := Fin.val_ne_of_ne hbc.ne
  rcases lt_or_gt_of_ne hne_ab with hab_lt | hba_lt <;>
    rcases lt_or_gt_of_ne hne_ac with hac_lt | hca_lt <;>
    rcases lt_or_gt_of_ne hne_bc with hbc_lt | hcb_lt
  · exact hord hab_lt hbc_lt hab hac hbc
  · have h := hord hac_lt hcb_lt hac hab hbc.symm; linarith
  · omega
  · have h := hord hca_lt hab_lt hac.symm hbc.symm hab; linarith
  · have h := hord hba_lt hac_lt hab.symm hbc hac; linarith
  · omega
  · have h := hord hbc_lt hca_lt hbc hab.symm hac.symm; linarith
  · have h := hord hcb_lt hba_lt hbc.symm hac.symm hab.symm; linarith

theorem cubicKMatrix_mulVec_triangle_sum (z : Fin 27 → ℝ) {a b c : Fin 27}
    (hab : cubicSurfaceLinesGraph.Adj a b)
    (hac : cubicSurfaceLinesGraph.Adj a c)
    (hbc : cubicSurfaceLinesGraph.Adj b c) :
    (cubicKMatrix *ᵥ z) a + (cubicKMatrix *ᵥ z) b + (cubicKMatrix *ᵥ z) c =
      (2 : ℝ) * ∑ w : Fin 27, z w := by
  change (∑ w, cubicKMatrix a w * z w) + (∑ w, cubicKMatrix b w * z w) +
      (∑ w, cubicKMatrix c w * z w) = _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  calc
    cubicKMatrix a w * z w + cubicKMatrix b w * z w + cubicKMatrix c w * z w
      = (cubicKMatrix a w + cubicKMatrix b w + cubicKMatrix c w) * z w := by ring
    _ = 2 * z w := by rw [cubicKMatrix_triangle_col_sum hab hac hbc w]

theorem cubicKMatrix_mulVec_total_sum (z : Fin 27 → ℝ) :
    (∑ u : Fin 27, (cubicKMatrix *ᵥ z) u) = (18 : ℝ) * ∑ w : Fin 27, z w := by
  change (∑ u : Fin 27, ∑ w : Fin 27, cubicKMatrix u w * z w) = _
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_mul]
  have hcol : (∑ u : Fin 27, cubicKMatrix u w) = 18 := by
    have hsym : ∀ u : Fin 27, cubicKMatrix u w = cubicKMatrix w u := fun u =>
      congr_fun (congr_fun cubicKMatrix_transpose w) u
    simp_rw [hsym]
    exact sum_cubicKMatrix_row w
  rw [hcol]

theorem cubicKMatrix_mulVec_const_one :
    cubicKMatrix *ᵥ (fun _ : Fin 27 => (1 / 18 : ℝ)) = fun _ : Fin 27 => (1 : ℝ) := by
  ext u
  change (∑ w : Fin 27, cubicKMatrix u w * (1 / 18 : ℝ)) = 1
  rw [← Finset.sum_mul, sum_cubicKMatrix_row u]
  norm_num

theorem cubicKMatrix_mulVec_interp (z : Fin 27 → ℝ) (u : Fin 27) :
    (2 : ℝ) * (cubicKMatrix *ᵥ z) u =
      ∑ p : Fin 7, ((listGet (listGet cubicInterpP2 u.1 []) p.1 0 : Int) : ℝ) *
        (cubicKMatrix *ᵥ z) ⟨p.1, by omega⟩ := by
  have h0 := checkCubicInterpAndAllBinary_true
  unfold checkCubicInterpAndAllBinary at h0
  simp only [Bool.and_eq_true] at h0
  have hu := list_all_range_mem h0.1.2 u.2
  simp only [Bool.and_eq_true] at hu
  have hcol : ∀ w : Fin 27,
      (2 : ℝ) * cubicKMatrix u w =
        ∑ p : Fin 7, ((listGet (listGet cubicInterpP2 u.1 []) p.1 0 : Int) : ℝ) *
          cubicKMatrix ⟨p.1, by omega⟩ w := by
    intro w
    have hw := beq_iff_eq.mp (list_all_range_mem hu.2 w.2)
    rw [list_foldl_range_eq_sum] at hw
    have hcast := congr_arg (Int.cast : Int → ℝ) hw.symm
    push_cast at hcast
    simpa [cubicKMatrix] using hcast
  change (2 : ℝ) * (∑ w : Fin 27, cubicKMatrix u w * z w) =
    ∑ p : Fin 7, ((listGet (listGet cubicInterpP2 u.1 []) p.1 0 : Int) : ℝ) *
      ∑ w : Fin 27, cubicKMatrix ⟨p.1, by omega⟩ w * z w
  rw [Finset.mul_sum]
  conv_rhs =>
    arg 2; ext p
    rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  calc
    2 * (cubicKMatrix u w * z w) = (2 * cubicKMatrix u w) * z w := by ring
    _ = (∑ p : Fin 7, ((listGet (listGet cubicInterpP2 u.1 []) p.1 0 : Int) : ℝ) *
          cubicKMatrix ⟨p.1, by omega⟩ w) * z w := by rw [hcol w]
    _ = ∑ p : Fin 7, ((listGet (listGet cubicInterpP2 u.1 []) p.1 0 : Int) : ℝ) *
          (cubicKMatrix ⟨p.1, by omega⟩ w * z w) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by ring

/-- Set of coordinates of `y : Fin 27 → ℝ` taking values outside `{0, 1}`. -/
noncomputable def badSet (y : Fin 27 → ℝ) : Finset (Fin 27) :=
  letI := Classical.decPred fun u : Fin 27 => y u ≠ 0 ∧ y u ≠ 1
  Finset.univ.filter fun u : Fin 27 => y u ≠ 0 ∧ y u ≠ 1

theorem mem_badSet_iff (y : Fin 27 → ℝ) (u : Fin 27) :
    u ∈ badSet y ↔ y u ≠ 0 ∧ y u ≠ 1 := by
  classical
  simp [badSet]

theorem notMem_badSet_iff (y : Fin 27 → ℝ) (u : Fin 27) :
    u ∉ badSet y ↔ y u = 0 ∨ y u = 1 := by
  rw [mem_badSet_iff]
  tauto

theorem badSet_one_sub (y : Fin 27 → ℝ) :
    badSet (fun u => (1 : ℝ) - y u) = badSet y := by
  ext u
  rw [mem_badSet_iff, mem_badSet_iff]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨fun hy0 => h1 (by linarith), fun hy1 => h0 (by linarith)⟩
  · rintro ⟨h0, h1⟩
    exact ⟨fun hy1 => h1 (by linarith), fun hy0 => h0 (by linarith)⟩

/-- All-binary vectors in `range(K_sig)` are `0` or `1`. -/
theorem cubicKMatrix_mulVec_all_binary (z : Fin 27 → ℝ)
    (hbin : badSet (cubicKMatrix *ᵥ z) = ∅) :
    (∀ u : Fin 27, (cubicKMatrix *ᵥ z) u = 0) ∨
      (∀ u : Fin 27, (cubicKMatrix *ᵥ z) u = 1) := by
  classical
  let y := cubicKMatrix *ᵥ z
  have hy01 : ∀ u : Fin 27, y u = 0 ∨ y u = 1 := by
    intro u
    rw [← notMem_badSet_iff, hbin]
    exact Finset.notMem_empty u
  let P : Fin 7 → Bool := fun p => decide (y ⟨p.1, by omega⟩ = 1)
  let mask : Nat := packBitMask P
  have hmask_lt : mask < 128 := by
    have hlt := packBitMask_lt P
    simpa using hlt
  have h0 := checkCubicInterpAndAllBinary_true
  unfold checkCubicInterpAndAllBinary at h0
  simp only [Bool.and_eq_true] at h0
  have hbin_chk := list_all_range_mem h0.2 hmask_lt
  have hp_eq : ∀ p : Fin 7,
      ((if ((mask >>> p.1) &&& 1) == 1 then (1 : Int) else 0 : Int) : ℝ) =
        y ⟨p.1, by omega⟩ := by
    intro p
    have htb : (((mask >>> p.1) &&& 1) == 1) = P p := packBitMask_testBit P p
    rw [htb]
    rcases hy01 ⟨p.1, by omega⟩ with h0p | h1p
    · have hpf : P p = false := decide_eq_false (by linarith)
      simp [hpf, h0p]
    · have hpt : P p = true := decide_eq_true h1p
      simp [hpt, h1p]
  split_ifs at hbin_chk with hallBin_true
  swap
  · exfalso
    apply hallBin_true
    rw [List.all_eq_true]
    intro u hu
    have hu_lt : u < 27 := List.mem_range.mp hu
    let uFin : Fin 27 := ⟨u, hu_lt⟩
    rw [list_foldl_range_eq_sum]
    set val2 : Int := ∑ p : Fin 7,
      listGet (listGet cubicInterpP2 uFin.1 []) p.1 0 *
        (if ((mask >>> p.1) &&& 1 == 1) = true then (1 : Int) else 0)
    have hval2_real : (val2 : ℝ) = 2 * y uFin := by
      change (val2 : ℝ) = 2 * (cubicKMatrix *ᵥ z) uFin
      rw [cubicKMatrix_mulVec_interp z uFin]
      push_cast [val2]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hp := hp_eq p
      push_cast at hp
      rw [hp]
    rcases hy01 uFin with hy0 | hy1
    · rw [hy0, mul_zero] at hval2_real
      have hv0 : val2 = 0 := by exact_mod_cast hval2_real
      change (val2 == 0 || val2 == 2) = true
      simp [hv0]
    · rw [hy1, mul_one] at hval2_real
      have hv2 : val2 = 2 := by exact_mod_cast hval2_real
      change (val2 == 0 || val2 == 2) = true
      simp [hv2]
  simp only [Bool.or_eq_true, beq_iff_eq] at hbin_chk
  rcases hbin_chk with hzero | h127
  · left
    intro u
    have hp0 : ∀ p : Fin 7, (cubicKMatrix *ᵥ z) ⟨p.1, by omega⟩ = 0 := by
      intro p
      have h := (hp_eq p).symm
      rw [hzero] at h
      have hsh : (((0 >>> p.1) &&& 1) == 1) = false := by
        fin_cases p <;> decide
      rw [hsh] at h
      simpa using h
    have hi := cubicKMatrix_mulVec_interp z u
    simp_rw [hp0, mul_zero, Finset.sum_const_zero] at hi
    linarith
  · right
    intro u
    have hp1 : ∀ p : Fin 7, (cubicKMatrix *ᵥ z) ⟨p.1, by omega⟩ = 1 := by
      intro p
      have h := (hp_eq p).symm
      rw [h127] at h
      have hsh : (((127 >>> p.1) &&& 1) == 1) = true := by
        fin_cases p <;> decide
      rw [hsh] at h
      simpa using h
    have hi_y := cubicKMatrix_mulVec_interp z u
    have hi_one := cubicKMatrix_mulVec_interp (fun _ => (1 / 18 : ℝ)) u
    rw [cubicKMatrix_mulVec_const_one] at hi_one
    simp_rw [hp1] at hi_y
    linarith

/-! ## Minimum Non-Binary Weight Proof: Cases `S₀ = 0` and `S₀ = 1` -/

/-- No vector `y = K_sig *ᵥ z` with `1 ≤ (badSet y).card ≤ 5` can have triangle sum `S₀ = 0`. -/
theorem cubicKMatrix_no_bad_one_to_five_sum_zero (z : Fin 27 → ℝ)
    (hpos : 1 ≤ (badSet (cubicKMatrix *ᵥ z)).card)
    (hle5 : (badSet (cubicKMatrix *ᵥ z)).card ≤ 5)
    (hS0 : (2 : ℝ) * (∑ w : Fin 27, z w) = 0) :
    False := by
  classical
  let y := cubicKMatrix *ᵥ z
  let B := badSet y
  change 1 ≤ B.card at hpos
  change B.card ≤ 5 at hle5
  have htri_zero : ∀ {a b c : Fin 27},
      cubicSurfaceLinesGraph.Adj a b →
      cubicSurfaceLinesGraph.Adj a c →
      cubicSurfaceLinesGraph.Adj b c →
      y a + y b + y c = 0 := by
    intro a b c hab hac hbc
    have h := cubicKMatrix_mulVec_triangle_sum z hab hac hbc
    change y a + y b + y c = _ at h
    linarith
  have htot_zero : (∑ u : Fin 27, y u) = 0 := by
    have h := cubicKMatrix_mulVec_total_sum z
    change (∑ u : Fin 27, y u) = _ at h
    linarith
  let G₁ : Finset (Fin 27) := Finset.univ.filter fun u : Fin 27 => u ∉ B ∧ y u = 1
  -- Step 1: Every `w ∈ B` has an all-good blade, forcing `G₁.Nonempty`.
  have hB_nonempty : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w_init, hw_init⟩ := hB_nonempty
  have hG₁_nonempty : G₁.Nonempty := by
    obtain ⟨p, q, hwp, hwq, hpq, hpB, hqB⟩ := exists_disjoint_blade_of_mem_le_five hle5 hw_init
    have hsum := htri_zero hwp hwq hpq
    rcases (notMem_badSet_iff y p).mp hpB with hp0 | hp1
    · rcases (notMem_badSet_iff y q).mp hqB with hq0 | hq1
      · have hyw : y w_init = 0 := by linarith
        exact (((mem_badSet_iff y w_init).mp hw_init).1 hyw).elim
      · exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqB, hq1⟩⟩
    · exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpB, hp1⟩⟩
  -- Step 2: Every `g ∈ G₁` forces `B.card = 5` and `B ⊆ neighborFinset g`.
  have hG₁_all_B : ∀ g ∈ G₁, B.card = 5 ∧ B ⊆ cubicSurfaceLinesGraph.neighborFinset g := by
    intro g hg
    obtain ⟨_, _, hyg⟩ := Finset.mem_filter.mp hg
    have hge5 : 5 ≤ (B ∩ cubicSurfaceLinesGraph.neighborFinset g).card := by
      by_contra hlt5
      push Not at hlt5
      obtain ⟨p, q, hgp, hgq, hpq, hpB, hqB⟩ := exists_disjoint_blade_of_card_lt_five g B hlt5
      have hsum := htri_zero hgp hgq hpq
      have hp_nn : 0 ≤ y p := by rcases (notMem_badSet_iff y p).mp hpB with h | h <;> linarith
      have hq_nn : 0 ≤ y q := by rcases (notMem_badSet_iff y q).mp hqB with h | h <;> linarith
      linarith
    have hle_B : (B ∩ cubicSurfaceLinesGraph.neighborFinset g).card ≤ B.card :=
      Finset.card_le_card Finset.inter_subset_left
    have hB5 : B.card = 5 := by omega
    have hEq : B ∩ cubicSurfaceLinesGraph.neighborFinset g = B :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    refine ⟨hB5, fun w hw => ?_⟩
    rw [← hEq] at hw
    exact (Finset.mem_inter.mp hw).2
  obtain ⟨g₀, hg₀⟩ := hG₁_nonempty
  have hB_card5 : B.card = 5 := (hG₁_all_B g₀ hg₀).1
  -- Step 3: `G₁` is an independent set (since `λ = 1 < 5`).
  have hG₁_indep : ∀ g₁ ∈ G₁, ∀ g₂ ∈ G₁, ¬ cubicSurfaceLinesGraph.Adj g₁ g₂ := by
    intro g₁ hg₁ g₂ hg₂ hadj
    have hsub1 := (hG₁_all_B g₁ hg₁).2
    have hsub2 := (hG₁_all_B g₂ hg₂).2
    have hsub : B ⊆ cubicSurfaceLinesGraph.neighborFinset g₁ ∩
        cubicSurfaceLinesGraph.neighborFinset g₂ :=
      Finset.subset_inter hsub1 hsub2
    have hle := Finset.card_le_card hsub
    rw [hB_card5, cubicSurfaceLinesGraph_common_adj hadj] at hle
    omega
  -- Step 4: Using the `5` blades of `g₀`, every `w ∈ B` has `y w = -1`!
  have hy_on_B : ∀ w ∈ B, y w = -1 := by
    intro w hw
    have hwN : w ∈ cubicSurfaceLinesGraph.neighborFinset g₀ := (hG₁_all_B g₀ hg₀).2 hw
    have hadj_gw : cubicSurfaceLinesGraph.Adj g₀ w := (cubicSurfaceLinesGraph.mem_neighborFinset _ _).mp hwN
    have hcomm_pos : 0 < (cubicSurfaceLinesGraph.neighborFinset g₀ ∩
        cubicSurfaceLinesGraph.neighborFinset w).card := by
      rw [cubicSurfaceLinesGraph_common_adj hadj_gw]
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hcomm_pos
    obtain ⟨hug₀, huw⟩ := Finset.mem_inter.mp hu
    have hadj_gu : cubicSurfaceLinesGraph.Adj g₀ u := (cubicSurfaceLinesGraph.mem_neighborFinset _ _).mp hug₀
    have hadj_wu : cubicSurfaceLinesGraph.Adj w u := (cubicSurfaceLinesGraph.mem_neighborFinset _ _).mp huw
    -- Could `u ∈ B`? If `u ∈ B`, then `B \ {w, u}` (`3` vertices) must hit at least `4` remaining
    -- blades of `g₀` — even simpler: if `u ∈ B`, look at `g₀`'s `5` disjoint blades: `B` (`card 5`)
    -- has AT LEAST ONE vertex in EVERY ONE of `g₀`'s `5` disjoint blades! Let's prove `¬ Adj w u`
    -- for `w, u ∈ B` directly from `g₀`'s `5` blades!
    obtain ⟨b₁, b₂, htri_g₀, hdisj_g₀⟩ := cubicSurfaceLinesGraph_exists_windmill g₀
    -- Each of the `5` disjoint pairs `{b₁ a, b₂ a}` contains at least one element of `B`.
    have hblade_hits : ∀ a : Fin 5, b₁ a ∈ B ∨ b₂ a ∈ B := by
      intro a
      obtain ⟨h1, h2, h12⟩ := htri_g₀ a
      by_contra hboth
      push Not at hboth
      have hsum := htri_zero h1 h2 h12
      have hyg₀ : y g₀ = 1 := (Finset.mem_filter.mp hg₀).2.2
      have hnn1 : 0 ≤ y (b₁ a) := by
        rcases (notMem_badSet_iff y (b₁ a)).mp hboth.1 with h | h <;> linarith
      have hnn2 : 0 ≤ y (b₂ a) := by
        rcases (notMem_badSet_iff y (b₂ a)).mp hboth.2 with h | h <;> linarith
      linarith
    let pickB : Fin 5 → Fin 27 := fun a =>
      if b₁ a ∈ B then b₁ a else b₂ a
    have hpickB_mem : ∀ a : Fin 5, pickB a ∈ B := by
      intro a
      dsimp only [pickB]
      split_ifs with h1
      · exact h1
      · exact (hblade_hits a).resolve_left h1
    have hpickB_inj : Function.Injective pickB := by
      intro a b hab
      by_contra hne
      obtain ⟨d11, d12, d21, d22⟩ := hdisj_g₀ a b hne
      dsimp only [pickB] at hab
      by_cases ha1 : b₁ a ∈ B <;> by_cases hb1 : b₁ b ∈ B <;> simp [ha1, hb1] at hab
      · exact d11 hab
      · exact d12 hab
      · exact d21 hab
      · exact d22 hab
    have hB_eq_img : Finset.univ.image pickB = B :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
          exact hpickB_mem a)
        (by
          rw [hB_card5, Finset.card_image_of_injective _ hpickB_inj, Finset.card_univ,
            Fintype.card_fin])
    have hw_img : w ∈ Finset.univ.image pickB := by rwa [hB_eq_img]
    rcases Finset.mem_image.mp hw_img with ⟨a₀, _, hpick_eq⟩
    -- The partner of `w = pickB a₀` in blade `a₀` is NOT in `B`!
    let partner : Fin 27 := if b₁ a₀ ∈ B then b₂ a₀ else b₁ a₀
    have hpartner_not_B : partner ∉ B := by
      intro hpB
      rw [← hB_eq_img] at hpB
      rcases Finset.mem_image.mp hpB with ⟨b, _, hb_eq⟩
      by_cases hab : a₀ = b
      · subst hab
        have hneq12 : b₁ a₀ ≠ b₂ a₀ := (htri_g₀ a₀).2.2.ne
        dsimp only [partner, pickB] at hb_eq
        by_cases h1 : b₁ a₀ ∈ B <;> simp [h1] at hb_eq
        · exact hneq12 hb_eq
        · exact hneq12 hb_eq.symm
      · obtain ⟨d11, d12, d21, d22⟩ := hdisj_g₀ a₀ b hab
        dsimp only [partner, pickB] at hb_eq
        by_cases ha1 : b₁ a₀ ∈ B <;> by_cases hb1 : b₁ b ∈ B <;> simp [ha1, hb1] at hb_eq
        · exact d21 hb_eq.symm
        · exact d22 hb_eq.symm
        · exact d11 hb_eq.symm
        · exact d12 hb_eq.symm
    have htri_a₀ := htri_g₀ a₀
    have hadj_g_part : cubicSurfaceLinesGraph.Adj g₀ partner := by
      dsimp only [partner]
      split_ifs <;> [exact htri_a₀.2.1; exact htri_a₀.1]
    have hsum_blade : y g₀ + y w + y partner = 0 := by
      rw [← hpick_eq]
      dsimp only [pickB, partner]
      by_cases h1 : b₁ a₀ ∈ B <;> simp [h1]
      · exact htri_zero htri_a₀.1 htri_a₀.2.1 htri_a₀.2.2
      · have hs := htri_zero htri_a₀.1 htri_a₀.2.1 htri_a₀.2.2
        linarith
    have hyg₀ : y g₀ = 1 := (Finset.mem_filter.mp hg₀).2.2
    rcases (notMem_badSet_iff y partner).mp hpartner_not_B with hp0 | hp1
    · linarith
    · have hpG₁ : partner ∈ G₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ partner, hpartner_not_B, hp1⟩
      exact (hG₁_indep g₀ hg₀ partner hpG₁ hadj_g_part).elim
  -- Step 5: Total sum `∑ u, y u = 0` yields `G₁.card = 5`.
  have hdisj_GB : Disjoint G₁ B := by
    rw [Finset.disjoint_left]
    intro u hu
    exact (Finset.mem_filter.mp hu).2.1
  have hG₁_card5 : G₁.card = 5 := by
    have hsplit_y : ∀ u : Fin 27,
        y u = (if u ∈ G₁ then (1 : ℝ) else 0) + (if u ∈ B then (-1 : ℝ) else 0) := by
      intro u
      by_cases huB : u ∈ B
      · have huG : u ∉ G₁ := Finset.disjoint_right.mp hdisj_GB huB
        simp [huB, huG, hy_on_B u huB]
      · rcases (notMem_badSet_iff y u).mp huB with hu0 | hu1
        · have huG : u ∉ G₁ := by
            intro h
            have h1 := (Finset.mem_filter.mp h).2.2
            linarith
          simp [huB, huG, hu0]
        · have huG : u ∈ G₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huB, hu1⟩
          simp [huB, huG, hu1]
    have hsum_calc : (∑ u : Fin 27, y u) = (G₁.card : ℝ) - (B.card : ℝ) := by
      simp_rw [hsplit_y]
      rw [Finset.sum_add_distrib]
      have hs1 : (∑ u : Fin 27, if u ∈ G₁ then (1 : ℝ) else 0) = (G₁.card : ℝ) := by
        simp
      have hs2 : (∑ u : Fin 27, if u ∈ B then (-1 : ℝ) else 0) = -(B.card : ℝ) := by
        have h : ∀ u : Fin 27,
            (if u ∈ B then (-1 : ℝ) else 0) = -(if u ∈ B then (1 : ℝ) else 0) := by
          intro u; split_ifs <;> ring
        simp_rw [h, Finset.sum_neg_distrib]
        simp
      rw [hs1, hs2]
      ring
    rw [htot_zero, hB_card5] at hsum_calc
    have hc : (G₁.card : ℝ) = (5 : Nat) := by linarith
    exact Nat.cast_injective hc
  -- Step 6: `B` is also an independent set (since `G₁ ⊆ N(w₁) ∩ N(w₂)` has card `5 > 1`).
  have hB_indep : ∀ w₁ ∈ B, ∀ w₂ ∈ B, ¬ cubicSurfaceLinesGraph.Adj w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂ hadj
    have hsub : G₁ ⊆ cubicSurfaceLinesGraph.neighborFinset w₁ ∩
        cubicSurfaceLinesGraph.neighborFinset w₂ := by
      intro g hg
      have hB_sub := (hG₁_all_B g hg).2
      exact Finset.mem_inter.mpr
        ⟨(cubicSurfaceLinesGraph.mem_neighborFinset _ _).mpr ((cubicSurfaceLinesGraph.mem_neighborFinset _ _).mp (hB_sub hw₁)).symm,
         (cubicSurfaceLinesGraph.mem_neighborFinset _ _).mpr ((cubicSurfaceLinesGraph.mem_neighborFinset _ _).mp (hB_sub hw₂)).symm⟩
    have hle := Finset.card_le_card hsub
    rw [hG₁_card5, cubicSurfaceLinesGraph_common_adj hadj] at hle
    omega
  -- Step 7: Test `cubicGramMatrix_posSemidef` on `x = 1_{G₁ ∪ B}`, obtaining `-20 ≥ 0`!
  let S_test : Finset (Fin 27) := G₁ ∪ B
  let x : Fin 27 → ℝ := fun u => if u ∈ S_test then 1 else 0
  have hpsd := cubicGramMatrix_posSemidef x
  have hS_card : S_test.card = 10 := by
    rw [Finset.card_union_of_disjoint hdisj_GB, hG₁_card5, hB_card5]
  have hx_sum : (∑ u : Fin 27, ∑ v : Fin 27, x u * cubicGramMatrix u v * x v) =
      ∑ u ∈ S_test, ∑ v ∈ S_test, cubicGramMatrix u v := by
    -- Direct indicator rewrite:
    have h1 : ∀ u : Fin 27,
        (∑ v : Fin 27, x u * cubicGramMatrix u v * x v) =
          if u ∈ S_test then ∑ v ∈ S_test, cubicGramMatrix u v else 0 := by
      intro u
      by_cases hu : u ∈ S_test
      · simp only [x, hu, ↓reduceIte, one_mul]
        rw [← Finset.sum_subset (Finset.subset_univ S_test)]
        · refine Finset.sum_congr rfl fun v hv => by simp [hv]
        · intro v _ hv; simp [hv]
      · simp [x, hu]
    simp_rw [h1]
    rw [← Finset.sum_subset (Finset.subset_univ S_test)]
    · refine Finset.sum_congr rfl fun u hu => by simp [hu]
    · intro u _ hu; simp [hu]
  -- Wait: avoid leaving dead `rw` above; let's compute `∑ u ∈ S_test, ∑ v ∈ S_test, cubicGramMatrix u v`
  -- cleanly by splitting `S_test = G₁ ∪ B`!
  rw [hx_sum] at hpsd
  rw [Finset.sum_union hdisj_GB] at hpsd
  have hGG : (∑ u ∈ G₁, ∑ v ∈ S_test, cubicGramMatrix u v) = -10 := by
    have hrow : ∀ u ∈ G₁, (∑ v ∈ S_test, cubicGramMatrix u v) = -2 := by
      intro u hu
      rw [Finset.sum_union hdisj_GB]
      have h1 : (∑ v ∈ G₁, cubicGramMatrix u v) = 8 := by
        rw [← Finset.add_sum_erase _ _ hu]
        have huu : cubicGramMatrix u u = 4 := by simp [cubicGramMatrix, cubicGramNat]
        have her : ∀ v ∈ G₁.erase u, cubicGramMatrix u v = 1 := by
          intro v hv
          obtain ⟨hne, hvG⟩ := Finset.mem_erase.mp hv
          have hnon : cubicAdjNat u.1 v.1 = false := by
            by_contra ht
            rw [Bool.not_eq_false] at ht
            exact hG₁_indep u hu v hvG ht
          have hnev : u.1 ≠ v.1 := Fin.val_ne_of_ne hne.symm
          simp [cubicGramMatrix, cubicGramNat, hnev, hnon]
        rw [huu, Finset.sum_congr rfl her, Finset.sum_const, Finset.card_erase_of_mem hu,
          hG₁_card5]
        norm_num
      have h2 : (∑ v ∈ B, cubicGramMatrix u v) = -10 := by
        have hall_adj : ∀ v ∈ B, cubicGramMatrix u v = -2 := by
          intro v hv
          have hadj : cubicSurfaceLinesGraph.Adj u v :=
            (cubicSurfaceLinesGraph.mem_neighborFinset _ _).mp ((hG₁_all_B u hu).2 hv)
          have hnev : u.1 ≠ v.1 := Fin.val_ne_of_ne hadj.ne
          have hadj_b : cubicAdjNat u.1 v.1 = true := hadj
          simp [cubicGramMatrix, cubicGramNat, hnev, hadj_b]
        rw [Finset.sum_congr rfl hall_adj, Finset.sum_const, hB_card5]
        norm_num
      linarith
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, hG₁_card5]
    norm_num
  have hBB : (∑ u ∈ B, ∑ v ∈ S_test, cubicGramMatrix u v) = -10 := by
    have hrow : ∀ u ∈ B, (∑ v ∈ S_test, cubicGramMatrix u v) = -2 := by
      intro u hu
      rw [Finset.sum_union hdisj_GB]
      have h1 : (∑ v ∈ G₁, cubicGramMatrix u v) = -10 := by
        have hall_adj : ∀ v ∈ G₁, cubicGramMatrix u v = -2 := by
          intro v hv
          have hadj : cubicSurfaceLinesGraph.Adj u v :=
            ((cubicSurfaceLinesGraph.mem_neighborFinset _ _).mp ((hG₁_all_B v hv).2 hu)).symm
          have hnev : u.1 ≠ v.1 := Fin.val_ne_of_ne hadj.ne
          have hadj_b : cubicAdjNat u.1 v.1 = true := hadj
          simp [cubicGramMatrix, cubicGramNat, hnev, hadj_b]
        rw [Finset.sum_congr rfl hall_adj, Finset.sum_const, hG₁_card5]
        norm_num
      have h2 : (∑ v ∈ B, cubicGramMatrix u v) = 8 := by
        rw [← Finset.add_sum_erase _ _ hu]
        have huu : cubicGramMatrix u u = 4 := by simp [cubicGramMatrix, cubicGramNat]
        have her : ∀ v ∈ B.erase u, cubicGramMatrix u v = 1 := by
          intro v hv
          obtain ⟨hne, hvB⟩ := Finset.mem_erase.mp hv
          have hnon : cubicAdjNat u.1 v.1 = false := by
            by_contra ht
            rw [Bool.not_eq_false] at ht
            exact hB_indep u hu v hvB ht
          have hnev : u.1 ≠ v.1 := Fin.val_ne_of_ne hne.symm
          simp [cubicGramMatrix, cubicGramNat, hnev, hnon]
        rw [huu, Finset.sum_congr rfl her, Finset.sum_const, Finset.card_erase_of_mem hu,
          hB_card5]
        norm_num
      linarith
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, hB_card5]
    norm_num
  linarith

/-- If `y = K_sig *ᵥ z` has `1 ≤ (badSet y).card ≤ 5` and triangle sum `S₀ = 1`, then
`badSet y = {w₀}` and `y = 1 - K_sig · w₀`. -/
theorem cubicKMatrix_bad_one_to_five_sum_one (z : Fin 27 → ℝ)
    (hpos : 1 ≤ (badSet (cubicKMatrix *ᵥ z)).card)
    (hle5 : (badSet (cubicKMatrix *ᵥ z)).card ≤ 5)
    (hS1 : (2 : ℝ) * (∑ w : Fin 27, z w) = 1) :
    ∃ w₀ ∈ badSet (cubicKMatrix *ᵥ z), ∀ u : Fin 27,
      (cubicKMatrix *ᵥ z) u = (1 : ℝ) - cubicKMatrix u w₀ := by
  classical
  let y := cubicKMatrix *ᵥ z
  let B := badSet y
  change 1 ≤ B.card at hpos
  change B.card ≤ 5 at hle5
  have htri_one : ∀ {a b c : Fin 27},
      cubicSurfaceLinesGraph.Adj a b →
      cubicSurfaceLinesGraph.Adj a c →
      cubicSurfaceLinesGraph.Adj b c →
      y a + y b + y c = 1 := by
    intro a b c hab hac hbc
    have h := cubicKMatrix_mulVec_triangle_sum z hab hac hbc
    change y a + y b + y c = _ at h
    linarith
  have htot_nine : (∑ u : Fin 27, y u) = 9 := by
    have h := cubicKMatrix_mulVec_total_sum z
    change (∑ u : Fin 27, y u) = _ at h
    linarith
  -- Step 1: Every `w ∈ B` has `y w = -1`.
  have hy_on_B : ∀ w ∈ B, y w = -1 := by
    intro w hw
    obtain ⟨p, q, hwp, hwq, hpq, hpB, hqB⟩ := exists_disjoint_blade_of_mem_le_five hle5 hw
    have hsum := htri_one hwp hwq hpq
    obtain ⟨hw0, hw1⟩ := (mem_badSet_iff y w).mp hw
    rcases (notMem_badSet_iff y p).mp hpB with hp0 | hp1 <;>
      rcases (notMem_badSet_iff y q).mp hqB with hq0 | hq1
    · exfalso; apply hw1; linarith
    · exfalso; apply hw0; linarith
    · exfalso; apply hw0; linarith
    · linarith
  -- Step 2: `B` is an independent set (otherwise a common neighbor `c` would satisfy `y c = 3`).
  have hB_indep : ∀ w₁ ∈ B, ∀ w₂ ∈ B, ¬ cubicSurfaceLinesGraph.Adj w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂ hadj
    have hc_pos : 0 < (cubicSurfaceLinesGraph.neighborFinset w₁ ∩
        cubicSurfaceLinesGraph.neighborFinset w₂).card := by
      rw [cubicSurfaceLinesGraph_common_adj hadj]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hc_pos
    obtain ⟨hc1, hc2⟩ := Finset.mem_inter.mp hc
    have hsum := htri_one hadj ((cubicSurfaceLinesGraph.mem_neighborFinset _ _).mp hc1)
      ((cubicSurfaceLinesGraph.mem_neighborFinset _ _).mp hc2)
    have hy1 := hy_on_B w₁ hw₁
    have hy2 := hy_on_B w₂ hw₂
    have hyc : y c = 3 := by linarith
    by_cases hcB : c ∈ B
    · have hcm := hy_on_B c hcB; linarith
    · rcases (notMem_badSet_iff y c).mp hcB with h | h <;> linarith
  -- Step 3: For every `w ∈ B` and every `u ∈ neighborFinset w`, `u ∉ B` and `y u = 1`.
  have hN_one : ∀ w ∈ B, ∀ u ∈ cubicSurfaceLinesGraph.neighborFinset w, u ∉ B ∧ y u = 1 := by
    intro w hw u hu
    have hadj_wu : cubicSurfaceLinesGraph.Adj w u := (cubicSurfaceLinesGraph.mem_neighborFinset _ _).mp hu
    have hu_not_B : u ∉ B := fun huB => hB_indep w hw u huB hadj_wu
    have hv_pos : 0 < (cubicSurfaceLinesGraph.neighborFinset w ∩
        cubicSurfaceLinesGraph.neighborFinset u).card := by
      rw [cubicSurfaceLinesGraph_common_adj hadj_wu]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hv_pos
    obtain ⟨hvw, hvu⟩ := Finset.mem_inter.mp hv
    have hadj_wv : cubicSurfaceLinesGraph.Adj w v := (cubicSurfaceLinesGraph.mem_neighborFinset _ _).mp hvw
    have hv_not_B : v ∉ B := fun hvB => hB_indep w hw v hvB hadj_wv
    have hsum := htri_one hadj_wu hadj_wv ((cubicSurfaceLinesGraph.mem_neighborFinset _ _).mp hvu)
    have hyw := hy_on_B w hw
    rcases (notMem_badSet_iff y u).mp hu_not_B with hu0 | hu1 <;>
      rcases (notMem_badSet_iff y v).mp hv_not_B with hv0 | hv1
    · linarith
    · linarith
    · exact ⟨hu_not_B, hu1⟩
    · exact ⟨hu_not_B, hu1⟩
  -- Step 4: `B.card = 1` (if `B.card ≥ 2`, `|N(w₁) ∪ N(w₂)| = 15` gives `∑ y ≥ 15 - 5 = 10 > 9`).
  have hB_card1 : B.card = 1 := by
    by_contra hne1
    have hge2 : 1 < B.card := by omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hw12_ne⟩ := Finset.one_lt_card.mp hge2
    have hnon12 : ¬ cubicSurfaceLinesGraph.Adj w₁ w₂ := hB_indep w₁ hw₁ w₂ hw₂
    let U₁₂ := cubicSurfaceLinesGraph.neighborFinset w₁ ∪ cubicSurfaceLinesGraph.neighborFinset w₂
    have hU_card : U₁₂.card = 15 := by
      have h := Finset.card_union_add_card_inter
        (cubicSurfaceLinesGraph.neighborFinset w₁)
        (cubicSurfaceLinesGraph.neighborFinset w₂)
      rw [cubicSurfaceLinesGraph_card_neighborFinset w₁,
        cubicSurfaceLinesGraph_card_neighborFinset w₂,
        cubicSurfaceLinesGraph_common_nonadj hw12_ne hnon12] at h
      dsimp only [U₁₂]
      omega
    have hdisj_UB : Disjoint U₁₂ B := by
      rw [Finset.disjoint_left]
      intro u hu
      rcases Finset.mem_union.mp hu with hu1 | hu2
      · exact (hN_one w₁ hw₁ u hu1).1
      · exact (hN_one w₂ hw₂ u hu2).1
    have hU_val : ∀ u ∈ U₁₂, y u = 1 := by
      intro u hu
      rcases Finset.mem_union.mp hu with hu1 | hu2
      · exact (hN_one w₁ hw₁ u hu1).2
      · exact (hN_one w₂ hw₂ u hu2).2
    let R := Finset.univ \ (U₁₂ ∪ B)
    have hR_nonneg : 0 ≤ ∑ u ∈ R, y u := by
      refine Finset.sum_nonneg fun u hu => ?_
      have hu_not_B : u ∉ B := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _ h)
      rcases (notMem_badSet_iff y u).mp hu_not_B with h0 | h1 <;> linarith
    have hpart : U₁₂ ∪ B ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hdisj_R : Disjoint (U₁₂ ∪ B) R := Finset.disjoint_sdiff
    have htot_split : (∑ u : Fin 27, y u) =
        (∑ u ∈ U₁₂, y u) + (∑ w ∈ B, y w) + (∑ u ∈ R, y u) := by
      conv_lhs => rw [← hpart]
      rw [Finset.sum_union hdisj_R, Finset.sum_union hdisj_UB]
    have hsum_U : (∑ u ∈ U₁₂, y u) = 15 := by
      rw [Finset.sum_congr rfl hU_val, Finset.sum_const, hU_card]
      norm_num
    have hsum_B : -(5 : ℝ) ≤ ∑ w ∈ B, y w := by
      rw [Finset.sum_congr rfl hy_on_B, Finset.sum_const]
      have hle_r : (B.card : ℝ) ≤ 5 := by exact_mod_cast hle5
      simp only [nsmul_eq_mul]
      linarith
    linarith
  obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hB_card1
  have hw₀_mem : w₀ ∈ B := by rw [hw₀_eq]; exact Finset.mem_singleton_self w₀
  refine ⟨w₀, hw₀_mem, fun u => ?_⟩
  -- Step 5: Identify `y` on `{w₀}`, `neighborFinset w₀`, and `Finset.univ \ insert w₀ (N(w₀))`.
  let N₀ := cubicSurfaceLinesGraph.neighborFinset w₀
  have hw₀_not_N : w₀ ∉ N₀ := SimpleGraph.notMem_neighborFinset_self cubicSurfaceLinesGraph w₀
  let R₀ := Finset.univ \ insert w₀ N₀
  have hR₀_zero : ∀ u ∈ R₀, y u = 0 := by
    have hR₀_nn : ∀ u ∈ R₀, 0 ≤ y u := by
      intro u hu
      have hu_ne : u ≠ w₀ := fun h =>
        (Finset.mem_sdiff.mp hu).2 (by rw [h]; exact Finset.mem_insert_self w₀ N₀)
      have hu_not_B : u ∉ B := by rw [hw₀_eq]; simp [hu_ne]
      rcases (notMem_badSet_iff y u).mp hu_not_B with h0 | h1 <;> linarith
    have hsum_R₀ : (∑ u ∈ R₀, y u) = 0 := by
      have hunion : insert w₀ N₀ ∪ R₀ = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have htot2 : (∑ u : Fin 27, y u) =
          y w₀ + (∑ v ∈ N₀, y v) + (∑ v ∈ R₀, y v) := by
        conv_lhs => rw [← hunion]
        rw [Finset.sum_union Finset.disjoint_sdiff, Finset.sum_insert hw₀_not_N]
      have hN_sum : (∑ v ∈ N₀, y v) = 10 := by
        have hv1 : ∀ v ∈ N₀, y v = 1 := fun v hv => (hN_one w₀ hw₀_mem v hv).2
        rw [Finset.sum_congr rfl hv1, Finset.sum_const,
          cubicSurfaceLinesGraph_card_neighborFinset w₀]
        norm_num
      have hyw₀ : y w₀ = -1 := hy_on_B w₀ hw₀_mem
      linarith
    exact fun u hu => (Finset.sum_eq_zero_iff_of_nonneg hR₀_nn).mp hsum_R₀ u hu
  by_cases huw : u = w₀
  · rw [huw]
    have hyw₀ : y w₀ = -1 := hy_on_B w₀ hw₀_mem
    have hKw₀ : cubicKMatrix w₀ w₀ = 2 := by simp [cubicKMatrix, cubicKNat]
    change y w₀ = 1 - cubicKMatrix w₀ w₀
    linarith
  · by_cases huN : u ∈ N₀
    · have hyu : y u = 1 := (hN_one w₀ hw₀_mem u huN).2
      have hadj : cubicSurfaceLinesGraph.Adj u w₀ :=
        ((cubicSurfaceLinesGraph.mem_neighborFinset _ _).mp huN).symm
      have hnev : u.1 ≠ w₀.1 := Fin.val_ne_of_ne huw
      have hadj_b : cubicAdjNat u.1 w₀.1 = true := hadj
      have hKu : cubicKMatrix u w₀ = 0 := by simp [cubicKMatrix, cubicKNat, hnev, hadj_b]
      change y u = 1 - cubicKMatrix u w₀
      linarith
    · have huR : u ∈ R₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [huw, huN]⟩
      have hyu : y u = 0 := hR₀_zero u huR
      have hnon : cubicAdjNat u.1 w₀.1 = false := by
        by_contra ht
        rw [Bool.not_eq_false] at ht
        have hadj : cubicSurfaceLinesGraph.Adj w₀ u :=
          (show cubicSurfaceLinesGraph.Adj u w₀ from ht).symm
        exact huN ((cubicSurfaceLinesGraph.mem_neighborFinset _ _).mpr hadj)
      have hnev : u.1 ≠ w₀.1 := Fin.val_ne_of_ne huw
      have hKu : cubicKMatrix u w₀ = 1 := by simp [cubicKMatrix, cubicKNat, hnev, hnon]
      change y u = 1 - cubicKMatrix u w₀
      linarith

/-- **Minimum Non-Binary Weight Theorem** on `range(cubicKMatrix)`:
every `y = cubicKMatrix *ᵥ z` with `(badSet y).card ≤ 5` is equal to `0`, `1`, `1 - K_sig · w₀`,
or `K_sig · w₀` for some `w₀ ∈ badSet y`. -/
theorem cubicKMatrix_range_small_bad (z : Fin 27 → ℝ)
    (hle5 : (badSet (cubicKMatrix *ᵥ z)).card ≤ 5) :
    (∀ u : Fin 27, (cubicKMatrix *ᵥ z) u = 0) ∨
      (∀ u : Fin 27, (cubicKMatrix *ᵥ z) u = 1) ∨
      (∃ w₀ ∈ badSet (cubicKMatrix *ᵥ z), ∀ u : Fin 27,
        (cubicKMatrix *ᵥ z) u = (1 : ℝ) - cubicKMatrix u w₀) ∨
      (∃ w₀ ∈ badSet (cubicKMatrix *ᵥ z), ∀ u : Fin 27,
        (cubicKMatrix *ᵥ z) u = cubicKMatrix u w₀) := by
  classical
  let y := cubicKMatrix *ᵥ z
  let B := badSet y
  by_cases hcard0 : B.card = 0
  · have hemp : B = ∅ := Finset.card_eq_zero.mp hcard0
    rcases cubicKMatrix_mulVec_all_binary z hemp with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
  · have hpos : 1 ≤ B.card := Nat.one_le_iff_ne_zero.mpr hcard0
    -- Triangle sum `S₀ = 2 * ∑ w, z w` belongs to `{0, 1, 2, 3}` via an all-good triangle.
    obtain ⟨v', p, q, hvp, hvq, hpq, hv'B, hpB, hqB⟩ :=
      exists_disjoint_triangle_of_card_le_five hle5
    have htri := cubicKMatrix_mulVec_triangle_sum z hvp hvq hpq
    set S₀ : ℝ := (2 : ℝ) * ∑ w : Fin 27, z w
    have hS0123 : S₀ = 0 ∨ S₀ = 1 ∨ S₀ = 2 ∨ S₀ = 3 := by
      rcases (notMem_badSet_iff y v').mp hv'B with hv0 | hv1 <;>
        rcases (notMem_badSet_iff y p).mp hpB with hp0 | hp1 <;>
        rcases (notMem_badSet_iff y q).mp hqB with hq0 | hq1
      · left; change y v' + y p + y q = S₀ at htri; linarith
      · right; left; change y v' + y p + y q = S₀ at htri; linarith
      · right; left; change y v' + y p + y q = S₀ at htri; linarith
      · right; right; left; change y v' + y p + y q = S₀ at htri; linarith
      · right; left; change y v' + y p + y q = S₀ at htri; linarith
      · right; right; left; change y v' + y p + y q = S₀ at htri; linarith
      · right; right; left; change y v' + y p + y q = S₀ at htri; linarith
      · right; right; right; change y v' + y p + y q = S₀ at htri; linarith
    -- Helper for `z' := (1/18) - z`, satisfying `K_sig *ᵥ z' = 1 - y` and `2 * ∑ z' = 3 - S₀`.
    let z' : Fin 27 → ℝ := fun w => (1 / 18 : ℝ) - z w
    have hy' : cubicKMatrix *ᵥ z' = fun u => (1 : ℝ) - y u := by
      ext u
      change (∑ w : Fin 27, cubicKMatrix u w * ((1 / 18 : ℝ) - z w)) = 1 - y u
      have hsub : ∀ w : Fin 27,
          cubicKMatrix u w * ((1 / 18 : ℝ) - z w) =
            cubicKMatrix u w * (1 / 18 : ℝ) - cubicKMatrix u w * z w := fun w => by ring
      simp_rw [hsub]
      rw [Finset.sum_sub_distrib]
      have h1 := congr_fun cubicKMatrix_mulVec_const_one u
      change (∑ w : Fin 27, cubicKMatrix u w * (1 / 18 : ℝ)) = 1 at h1
      rw [h1]
      rfl
    have hbad' : badSet (cubicKMatrix *ᵥ z') = B := by
      rw [hy', badSet_one_sub]
    have hS' : (2 : ℝ) * (∑ w : Fin 27, z' w) = (3 : ℝ) - S₀ := by
      dsimp only [z', S₀]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul]
      ring
    rcases hS0123 with h0 | h1 | h2 | h3
    · exact (cubicKMatrix_no_bad_one_to_five_sum_zero z hpos hle5 h0).elim
    · exact Or.inr (Or.inr (Or.inl (cubicKMatrix_bad_one_to_five_sum_one z hpos hle5 h1)))
    · have hpos' : 1 ≤ (badSet (cubicKMatrix *ᵥ z')).card := by rw [hbad']; exact hpos
      have hle5' : (badSet (cubicKMatrix *ᵥ z')).card ≤ 5 := by rw [hbad']; exact hle5
      have hS1' : (2 : ℝ) * (∑ w : Fin 27, z' w) = 1 := by linarith
      obtain ⟨w₀, hw₀B', heq'⟩ := cubicKMatrix_bad_one_to_five_sum_one z' hpos' hle5' hS1'
      rw [hbad'] at hw₀B'
      refine Or.inr (Or.inr (Or.inr ⟨w₀, hw₀B', fun u => ?_⟩))
      have hu' := heq' u
      rw [hy'] at hu'
      dsimp only at hu'
      linarith
    · have hpos' : 1 ≤ (badSet (cubicKMatrix *ᵥ z')).card := by rw [hbad']; exact hpos
      have hle5' : (badSet (cubicKMatrix *ᵥ z')).card ≤ 5 := by rw [hbad']; exact hle5
      have hS0' : (2 : ℝ) * (∑ w : Fin 27, z' w) = 0 := by linarith
      exact (cubicKMatrix_no_bad_one_to_five_sum_zero z' hpos' hle5' hS0').elim

/-! ## Rank-`7` pivot witness and the `21`-Pure-Triangle Bound -/

/-- Exact integer adjugate (`det = 8`) of the `7 × 7` leading submatrix `K_sig[0..6, 0..6]`. -/
def cubicPivotAdj7 : List (List Int) := [
  [12, -2, -2, -2, -2, -2, -6],
  [-2, 7, -1, -1, -1, -1, 1],
  [-2, -1, 7, -1, -1, -1, 1],
  [-2, -1, -1, 7, -1, -1, 1],
  [-2, -1, -1, -1, 7, -1, 1],
  [-2, -1, -1, -1, -1, 7, 1],
  [-6, 1, 1, 1, 1, 1, 7]
]

def checkCubicPivotAdj7 : Bool :=
  let pivs := List.range 7
  pivs.all fun b =>
    pivs.all fun a =>
      let s := pivs.foldl (fun acc p =>
        acc + cubicKNat b p * listGet (listGet cubicPivotAdj7 p []) a 0) 0
      s == (if b == a then 8 else 0)

theorem checkCubicPivotAdj7_true : checkCubicPivotAdj7 = true := by decide

/-- Any induced subgraph `H₀` of `cubicSurfaceLinesGraph` admitting a `{0, 1}`-valued matrix
`C₀ : Matrix I₀ S ℝ` with `A₀ * A₀ + C₀ * C₀ᵀ = 6 • 1 + 6 • J - 5 • A₀` has at most `21`
vertices. -/
theorem pure_binary_factorization_card_le_21 {I₀ S : Type*}
    [Fintype I₀] [DecidableEq I₀] [Fintype S] [DecidableEq S]
    (H₀ : SimpleGraph I₀) [DecidableRel H₀.Adj]
    (f : I₀ ↪ Fin 27)
    (hf : ∀ i j : I₀, H₀.Adj i j ↔ cubicSurfaceLinesGraph.Adj (f i) (f j))
    (C₀ : Matrix I₀ S ℝ)
    (hC_bin : ∀ (i : I₀) (u : S), C₀ i u = 0 ∨ C₀ i u = 1)
    (hAC : H₀.adjMatrix ℝ * H₀.adjMatrix ℝ + C₀ * C₀ᵀ =
      (6 : ℝ) • (1 : Matrix I₀ I₀ ℝ) + (6 : ℝ) • onesMatrix I₀ -
        (5 : ℝ) • H₀.adjMatrix ℝ) :
    Fintype.card I₀ ≤ 21 := by
  classical
  by_contra hgt21
  have hge22 : 22 ≤ Fintype.card I₀ := by omega
  let imgF : Finset (Fin 27) := Finset.univ.image f
  let W_del : Finset (Fin 27) := Finset.univ \ imgF
  have himg_card : imgF.card = Fintype.card I₀ := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
  have hW_card_le5 : W_del.card ≤ 5 := by
    have hc : W_del.card = 27 - imgF.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ imgF), Finset.card_univ, Fintype.card_fin]
    omega
  -- Step 1: Restrict `A_sig ^ 2 = 5 • 1 + 5 • J - 4 • A_sig` along `f` to obtain
  -- `(C₀ * C₀ᵀ) i j = cubicKMatrix (f i) (f j) + ∑ w ∈ W_del, A_sig (f i) w * A_sig (f j) w`.
  have hadj_f : ∀ i j : I₀,
      cubicSurfaceLinesGraph.adjMatrix ℝ (f i) (f j) = H₀.adjMatrix ℝ i j := by
    intro i j
    simp only [SimpleGraph.adjMatrix_apply, hf i j]
  have hCC_eq : ∀ i j : I₀,
      (C₀ * C₀ᵀ) i j =
        cubicKMatrix (f i) (f j) +
          ∑ w ∈ W_del, cubicSurfaceLinesGraph.adjMatrix ℝ (f i) w *
            cubicSurfaceLinesGraph.adjMatrix ℝ (f j) w := by
    intro i j
    have hsig := congr_fun (congr_fun cubicSurfaceLinesGraph_adjMatrix_sq (f i)) (f j)
    have hpart : imgF ∪ W_del = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ imgF)
    have hdisj : Disjoint imgF W_del := Finset.disjoint_sdiff
    have hlhs : (cubicSurfaceLinesGraph.adjMatrix ℝ * cubicSurfaceLinesGraph.adjMatrix ℝ)
        (f i) (f j) =
        (H₀.adjMatrix ℝ * H₀.adjMatrix ℝ) i j +
          ∑ w ∈ W_del, cubicSurfaceLinesGraph.adjMatrix ℝ (f i) w *
            cubicSurfaceLinesGraph.adjMatrix ℝ (f j) w := by
      rw [Matrix.mul_apply, ← hpart, Finset.sum_union hdisj]
      congr 1
      · rw [Finset.sum_image fun a _ b _ hab => f.injective hab, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hadj_f i k, hadj_f k j]
      · refine Finset.sum_congr rfl fun w _ => ?_
        have hsym : cubicSurfaceLinesGraph.adjMatrix ℝ w (f j) =
            cubicSurfaceLinesGraph.adjMatrix ℝ (f j) w := by
          simp only [SimpleGraph.adjMatrix_apply, cubicSurfaceLinesGraph.adj_comm w (f j)]
        rw [hsym]
    have hone_f : (1 : Matrix (Fin 27) (Fin 27) ℝ) (f i) (f j) =
        (1 : Matrix I₀ I₀ ℝ) i j := by
      by_cases hij : i = j
      · subst hij; simp
      · have hfne : f i ≠ f j := fun h => hij (f.injective h)
        simp [hij, hfne]
    rw [hlhs] at hsig
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hone_f,
      onesMatrix_apply, hadj_f, smul_eq_mul] at hsig
    have hAC_ij := congr_fun (congr_fun hAC i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      onesMatrix_apply, smul_eq_mul] at hAC_ij
    have hK_ij := congr_fun (congr_fun cubicKMatrix_eq (f i)) (f j)
    simp only [Matrix.sub_apply, Matrix.add_apply, hone_f, onesMatrix_apply, hadj_f] at hK_ij
    linarith
  -- Step 2: Define `V_K_res` and `V_C` in `I₀ → ℝ` and prove `V_C = V_K_res`!
  let resLin : (Fin 27 → ℝ) →ₗ[ℝ] (I₀ → ℝ) :=
    { toFun := fun y i => y (f i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let V_K : Submodule ℝ (Fin 27 → ℝ) := LinearMap.range cubicKMatrix.mulVecLin
  let V_K_res : Submodule ℝ (I₀ → ℝ) := V_K.map resLin
  let V_C : Submodule ℝ (I₀ → ℝ) :=
    Submodule.span ℝ (Set.range fun u : S => fun i : I₀ => C₀ i u)
  -- Quadratic form identity for `α : I₀ → ℝ` against `C₀ * C₀ᵀ`:
  have hquad_CC : ∀ α : I₀ → ℝ,
      (∑ u : S, (∑ i : I₀, α i * C₀ i u) ^ 2) =
        (∑ i : I₀, ∑ j : I₀, α i * cubicKMatrix (f i) (f j) * α j) +
          ∑ w ∈ W_del, (∑ i : I₀, α i * cubicSurfaceLinesGraph.adjMatrix ℝ (f i) w) ^ 2 := by
    intro α
    have hlhs : (∑ u : S, (∑ i : I₀, α i * C₀ i u) ^ 2) =
        ∑ i : I₀, ∑ j : I₀, α i * (C₀ * C₀ᵀ) i j * α j := by
      calc
        (∑ u : S, (∑ i : I₀, α i * C₀ i u) ^ 2)
          = ∑ u : S, ∑ i : I₀, ∑ j : I₀, (α i * C₀ i u) * (α j * C₀ j u) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
        _ = ∑ i : I₀, ∑ j : I₀, α i * (∑ u : S, C₀ i u * C₀ j u) * α j := by
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext i
                rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ i : I₀, ∑ j : I₀, α i * (C₀ * C₀ᵀ) i j * α j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hlhs]
    simp_rw [hCC_eq]
    have hsplit : ∀ i : I₀,
        (∑ j : I₀, α i * (cubicKMatrix (f i) (f j) +
          ∑ w ∈ W_del, cubicSurfaceLinesGraph.adjMatrix ℝ (f i) w *
            cubicSurfaceLinesGraph.adjMatrix ℝ (f j) w) * α j) =
        (∑ j : I₀, α i * cubicKMatrix (f i) (f j) * α j) +
          ∑ j : I₀, ∑ w ∈ W_del,
            (α i * cubicSurfaceLinesGraph.adjMatrix ℝ (f i) w) *
              (α j * cubicSurfaceLinesGraph.adjMatrix ℝ (f j) w) := by
      intro i
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm : α i * (cubicKMatrix (f i) (f j) +
          ∑ w ∈ W_del, cubicSurfaceLinesGraph.adjMatrix ℝ (f i) w *
            cubicSurfaceLinesGraph.adjMatrix ℝ (f j) w) * α j =
          α i * cubicKMatrix (f i) (f j) * α j +
            α i * (∑ w ∈ W_del, cubicSurfaceLinesGraph.adjMatrix ℝ (f i) w *
              cubicSurfaceLinesGraph.adjMatrix ℝ (f j) w) * α j := by ring
      rw [hm, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun w _ => by ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  -- Step 2a: `V_C ≤ V_K_res`.
  have hVC_le_VK : V_C ≤ V_K_res := by
    apply submodule_le_of_dot_orth
    intro α hα_orth
    have hK_orth : ∀ j : I₀, (∑ i : I₀, α i * cubicKMatrix (f i) (f j)) = 0 := by
      intro j
      let z_j : Fin 27 → ℝ := fun w => if w = f j then 1 else 0
      have hy_j : (fun i : I₀ => cubicKMatrix (f i) (f j)) ∈ V_K_res := by
        refine ⟨cubicKMatrix *ᵥ z_j, ⟨z_j, rfl⟩, ?_⟩
        ext i
        change (∑ w : Fin 27, cubicKMatrix (f i) w * z_j w) = cubicKMatrix (f i) (f j)
        simp [z_j]
      exact hα_orth _ hy_j
    have hA_orth : ∀ w ∈ W_del,
        (∑ i : I₀, α i * cubicSurfaceLinesGraph.adjMatrix ℝ (f i) w) = 0 := by
      intro w hw
      let z_w : Fin 27 → ℝ := fun v => (1 / 18 : ℝ) - if v = w then 1 else 0
      have hy_w : (fun i : I₀ => cubicSurfaceLinesGraph.adjMatrix ℝ (f i) w) ∈ V_K_res := by
        refine ⟨cubicKMatrix *ᵥ z_w, ⟨z_w, rfl⟩, ?_⟩
        ext i
        have hne_iw : f i ≠ w := by
          intro heq
          rw [← heq] at hw
          exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_image_of_mem f (Finset.mem_univ i))
        change (∑ v : Fin 27, cubicKMatrix (f i) v * z_w v) = _
        have hsub : ∀ v : Fin 27, cubicKMatrix (f i) v * z_w v =
            cubicKMatrix (f i) v * (1 / 18 : ℝ) -
              cubicKMatrix (f i) v * (if v = w then 1 else 0) := fun v => by
          dsimp only [z_w]; ring
        simp_rw [hsub]
        rw [Finset.sum_sub_distrib]
        have h1 := congr_fun cubicKMatrix_mulVec_const_one (f i)
        change (∑ v : Fin 27, cubicKMatrix (f i) v * (1 / 18 : ℝ)) = 1 at h1
        have h2 : (∑ v : Fin 27, cubicKMatrix (f i) v * (if v = w then 1 else 0)) =
            cubicKMatrix (f i) w := by simp
        rw [h1, h2]
        have hK := congr_fun (congr_fun cubicKMatrix_eq (f i)) w
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_ne hne_iw,
          onesMatrix_apply] at hK
        linarith
      exact hα_orth _ hy_w
    have hq0 : (∑ u : S, (∑ i : I₀, α i * C₀ i u) ^ 2) = 0 := by
      rw [hquad_CC α]
      have ht1 : (∑ i : I₀, ∑ j : I₀, α i * cubicKMatrix (f i) (f j) * α j) = 0 := by
        rw [Finset.sum_comm]
        have hj0 : ∀ j : I₀, (∑ i : I₀, α i * cubicKMatrix (f i) (f j) * α j) = 0 := by
          intro j
          rw [← Finset.sum_mul, hK_orth j, zero_mul]
        simp_rw [hj0, Finset.sum_const_zero]
      have ht2 : (∑ w ∈ W_del,
          (∑ i : I₀, α i * cubicSurfaceLinesGraph.adjMatrix ℝ (f i) w) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        rw [hA_orth w hw, sq, zero_mul]
      linarith
    have hu_orth : ∀ u : S, (∑ i : I₀, α i * C₀ i u) = 0 := by
      intro u
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg _).mp hq0 u
        (Finset.mem_univ u)
      exact sq_eq_zero_iff.mp hsq
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨u, rfl⟩
      exact hu_orth u
    · exact Finset.sum_eq_zero fun i _ => mul_zero (α i)
    · intro x y _ _ hx hy
      have ha : ∀ i : I₀, α i * (x + y) i = α i * x i + α i * y i := fun i => by
        simp only [Pi.add_apply]; ring
      simp_rw [ha]
      rw [Finset.sum_add_distrib, hx, hy, add_zero]
    · intro c x _ hx
      have hc : ∀ i : I₀, α i * (c • x) i = c * (α i * x i) := fun i => by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [hc, ← Finset.mul_sum, hx, mul_zero]
  -- Step 2b: `V_K_res ≤ V_C`.
  have hVK_le_VC : V_K_res ≤ V_C := by
    apply submodule_le_of_dot_orth
    intro α hα_orth
    have hqC0 : (∑ u : S, (∑ i : I₀, α i * C₀ i u) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      have hmem : (fun i : I₀ => C₀ i u) ∈ V_C :=
        Submodule.subset_span ⟨u, rfl⟩
      rw [hα_orth _ hmem, sq, zero_mul]
    rw [hquad_CC α] at hqC0
    -- Extend `α` by `0` outside `imgF` to `αExt : Fin 27 → ℝ`.
    let αExt : Fin 27 → ℝ := fun v =>
      if h : ∃ i : I₀, f i = v then α (Classical.choose h) else 0
    have hαExt_f : ∀ i : I₀, αExt (f i) = α i := by
      intro i
      have hex : ∃ k : I₀, f k = f i := ⟨i, rfl⟩
      simp only [αExt, hex, ↓reduceDIte]
      exact congr_arg α (f.injective (Classical.choose_spec hex))
    have hαExt_sum : ∀ g : Fin 27 → ℝ,
        (∑ v : Fin 27, αExt v * g v) = ∑ i : I₀, α i * g (f i) := by
      intro g
      have hpart : imgF ∪ W_del = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ imgF)
      rw [← hpart, Finset.sum_union Finset.disjoint_sdiff]
      have hW0 : (∑ v ∈ W_del, αExt v * g v) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hnot : ¬ ∃ i : I₀, f i = v := by
          rintro ⟨i, rfl⟩
          exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image_of_mem f (Finset.mem_univ i))
        simp [αExt, hnot]
      rw [hW0, add_zero, Finset.sum_image fun a _ b _ hab => f.injective hab]
      refine Finset.sum_congr rfl fun i _ => by rw [hαExt_f i]
    have hK_quad_eq : (∑ u : Fin 27, ∑ v : Fin 27, αExt u * cubicKMatrix u v * αExt v) =
        ∑ i : I₀, ∑ j : I₀, α i * cubicKMatrix (f i) (f j) * α j := by
      have h1 : ∀ u : Fin 27,
          (∑ v : Fin 27, αExt u * cubicKMatrix u v * αExt v) =
            αExt u * ∑ j : I₀, α j * cubicKMatrix u (f j) := by
        intro u
        have h2 := hαExt_sum (fun v => cubicKMatrix u v)
        calc
          (∑ v : Fin 27, αExt u * cubicKMatrix u v * αExt v)
            = αExt u * ∑ v : Fin 27, αExt v * cubicKMatrix u v := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => by ring
          _ = αExt u * ∑ j : I₀, α j * cubicKMatrix u (f j) := by rw [h2]
      simp_rw [h1]
      rw [hαExt_sum (fun u => ∑ j : I₀, α j * cubicKMatrix u (f j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    obtain ⟨hK_psd, hK_ker⟩ := cubicKMatrix_posSemidef_and_ker αExt
    have hW_nn : 0 ≤ ∑ w ∈ W_del,
        (∑ i : I₀, α i * cubicSurfaceLinesGraph.adjMatrix ℝ (f i) w) ^ 2 :=
      Finset.sum_nonneg fun w _ => sq_nonneg _
    have hK_zero : (∑ u : Fin 27, ∑ v : Fin 27, αExt u * cubicKMatrix u v * αExt v) = 0 := by
      linarith
    have hK_mul0 : cubicKMatrix *ᵥ αExt = 0 := hK_ker hK_zero
    rintro v ⟨y, ⟨z, rfl⟩, rfl⟩
    change (∑ i : I₀, α i * (cubicKMatrix *ᵥ z) (f i)) = 0
    rw [← hαExt_sum (cubicKMatrix *ᵥ z)]
    calc
      (∑ u : Fin 27, αExt u * (cubicKMatrix *ᵥ z) u)
        = ∑ u : Fin 27, ∑ w : Fin 27, αExt u * cubicKMatrix u w * z w := by
            refine Finset.sum_congr rfl fun u _ => ?_
            change αExt u * (∑ w : Fin 27, cubicKMatrix u w * z w) = _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ w : Fin 27, (cubicKMatrix *ᵥ αExt) w * z w := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.sum_mul]
            congr 1
            change (∑ u : Fin 27, αExt u * cubicKMatrix u w) =
              ∑ u : Fin 27, cubicKMatrix w u * αExt u
            refine Finset.sum_congr rfl fun u _ => ?_
            have hsym : cubicKMatrix u w = cubicKMatrix w u :=
              congr_fun (congr_fun cubicKMatrix_transpose w) u
            rw [hsym]; ring
      _ = 0 := by simp [hK_mul0]
  -- Step 3: Upper bound `Module.finrank ℝ V_C ≤ W_del.card + 1 ≤ 6` via `genLin`.
  let genLin : (Option { w : Fin 27 // w ∈ W_del } → ℝ) →ₗ[ℝ] (I₀ → ℝ) :=
    { toFun := fun c i =>
        c none + ∑ w : { w : Fin 27 // w ∈ W_del }, c (some w) * cubicKMatrix (f i) w.1
      map_add' := fun c₁ c₂ => by
        ext i
        simp only [Pi.add_apply]
        have hs : (∑ w : { w : Fin 27 // w ∈ W_del },
            (c₁ (some w) + c₂ (some w)) * cubicKMatrix (f i) w.1) =
            (∑ w, c₁ (some w) * cubicKMatrix (f i) w.1) +
              ∑ w, c₂ (some w) * cubicKMatrix (f i) w.1 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => by ring
        rw [hs]
        ring
      map_smul' := fun r c => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun w _ => by ring }
  have hVC_le_gen : V_C ≤ LinearMap.range genLin := by
    rw [Submodule.span_le]
    rintro col ⟨u, rfl⟩
    have hcol_VK : (fun i : I₀ => C₀ i u) ∈ V_K_res :=
      hVC_le_VK (Submodule.subset_span ⟨u, rfl⟩)
    rcases hcol_VK with ⟨y, ⟨z, rfl⟩, hy_res⟩
    have hy_on_f : ∀ i : I₀, (cubicKMatrix *ᵥ z) (f i) = C₀ i u := fun i =>
      congr_fun hy_res i
    have hbad_sub : badSet (cubicKMatrix *ᵥ z) ⊆ W_del := by
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
      intro himg
      rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
      obtain ⟨h0, h1⟩ := (mem_badSet_iff (cubicKMatrix *ᵥ z) (f i)).mp hv
      rw [hy_on_f i] at h0 h1
      rcases hC_bin i u with hc0 | hc1
      · exact h0 hc0
      · exact h1 hc1
    have hbad_le5 : (badSet (cubicKMatrix *ᵥ z)).card ≤ 5 :=
      le_trans (Finset.card_le_card hbad_sub) hW_card_le5
    rcases cubicKMatrix_range_small_bad z hbad_le5 with h0 | h1 | ⟨w₀, hw₀, hw1⟩ | ⟨w₀, hw₀, hwK⟩
    · refine ⟨0, ?_⟩
      ext i
      dsimp only
      rw [← hy_on_f i, h0 (f i)]
      simp [genLin]
    · refine ⟨fun o => match o with | none => 1 | some _ => 0, ?_⟩
      ext i
      dsimp only
      rw [← hy_on_f i, h1 (f i)]
      simp [genLin]
    · have hw₀_W : w₀ ∈ W_del := hbad_sub hw₀
      refine ⟨fun o => match o with
        | none => 1
        | some w => if w = ⟨w₀, hw₀_W⟩ then -1 else 0, ?_⟩
      ext i
      dsimp only
      rw [← hy_on_f i, hw1 (f i)]
      change (1 : ℝ) + ∑ w : { w : Fin 27 // w ∈ W_del },
        (if w = ⟨w₀, hw₀_W⟩ then (-1 : ℝ) else 0) * cubicKMatrix (f i) w.1 =
        1 - cubicKMatrix (f i) w₀
      simp
      ring
    · have hw₀_W : w₀ ∈ W_del := hbad_sub hw₀
      refine ⟨fun o => match o with
        | none => 0
        | some w => if w = ⟨w₀, hw₀_W⟩ then 1 else 0, ?_⟩
      ext i
      dsimp only
      rw [← hy_on_f i, hwK (f i)]
      change (0 : ℝ) + ∑ w : { w : Fin 27 // w ∈ W_del },
        (if w = ⟨w₀, hw₀_W⟩ then (1 : ℝ) else 0) * cubicKMatrix (f i) w.1 =
        cubicKMatrix (f i) w₀
      simp
  have hfinrank_gen_le6 : Module.finrank ℝ (LinearMap.range genLin) ≤ 6 := by
    have hle := LinearMap.finrank_range_le genLin
    rw [Module.finrank_pi, Fintype.card_option, Fintype.card_coe] at hle
    omega
  -- Step 4: Lower bound `7 ≤ Module.finrank ℝ V_K_res` via injectivity of `resLin` on `V_K`
  -- and the `7 × 7` pivot adjugate `cubicPivotAdj7`!
  have hres_inj_on_VK : ∀ z : Fin 27 → ℝ,
      (∀ i : I₀, (cubicKMatrix *ᵥ z) (f i) = 0) → cubicKMatrix *ᵥ z = 0 := by
    intro z hz0
    have hbad_sub : badSet (cubicKMatrix *ᵥ z) ⊆ W_del := by
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
      intro himg
      rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
      exact ((mem_badSet_iff _ _).mp hv).1 (hz0 i)
    have hbad_le5 : (badSet (cubicKMatrix *ᵥ z)).card ≤ 5 :=
      le_trans (Finset.card_le_card hbad_sub) hW_card_le5
    rcases cubicKMatrix_range_small_bad z hbad_le5 with h0 | h1 | ⟨w₀, _, hw1⟩ | ⟨w₀, _, hwK⟩
    · ext u; exact h0 u
    · have hne_I : Nonempty I₀ := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨i₀⟩ := hne_I
      have h01 := hz0 i₀
      rw [h1 (f i₀)] at h01
      norm_num at h01
    · -- `1 - cubicKMatrix u w₀ = 0` holds only on `Finset.univ \ insert w₀ (N(w₀))` (card `16`)!
      have hsub16 : imgF ⊆ Finset.univ \ insert w₀ (cubicSurfaceLinesGraph.neighborFinset w₀) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        have hval := hz0 i
        rw [hw1 (f i)] at hval
        have hK1 : cubicKMatrix (f i) w₀ = 1 := by linarith
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hins
        rcases Finset.mem_insert.mp hins with heq | hN
        · rw [heq] at hK1
          have h2 : cubicKMatrix w₀ w₀ = 2 := by simp [cubicKMatrix, cubicKNat]
          linarith
        · have hadj : cubicSurfaceLinesGraph.Adj (f i) w₀ :=
            ((cubicSurfaceLinesGraph.mem_neighborFinset _ _).mp hN).symm
          have hnev : (f i).1 ≠ w₀.1 := Fin.val_ne_of_ne hadj.ne
          have hadj_b : cubicAdjNat (f i).1 w₀.1 = true := hadj
          have h0 : cubicKMatrix (f i) w₀ = 0 := by
            simp [cubicKMatrix, cubicKNat, hnev, hadj_b]
          linarith
      have hcard16 :
          (Finset.univ \ insert w₀ (cubicSurfaceLinesGraph.neighborFinset w₀)).card = 16 := by
        have hsub : insert w₀ (cubicSurfaceLinesGraph.neighborFinset w₀) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hnotN : w₀ ∉ cubicSurfaceLinesGraph.neighborFinset w₀ :=
          SimpleGraph.notMem_neighborFinset_self cubicSurfaceLinesGraph w₀
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_fin,
          Finset.card_insert_of_notMem hnotN, cubicSurfaceLinesGraph_card_neighborFinset w₀]
      have hle16 := Finset.card_le_card hsub16
      omega
    · -- `cubicKMatrix u w₀ = 0` holds only on `neighborFinset w₀` (card `10`)!
      have hsub10 : imgF ⊆ cubicSurfaceLinesGraph.neighborFinset w₀ := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        have hval := hz0 i
        rw [hwK (f i)] at hval
        by_cases heq : f i = w₀
        · rw [heq] at hval
          have h2 : cubicKMatrix w₀ w₀ = 2 := by simp [cubicKMatrix, cubicKNat]
          linarith
        · have hnev : (f i).1 ≠ w₀.1 := Fin.val_ne_of_ne heq
          have hadj_b : cubicAdjNat (f i).1 w₀.1 = true := by
            by_contra hnon
            rw [Bool.not_eq_true] at hnon
            have h1 : cubicKMatrix (f i) w₀ = 1 := by
              simp [cubicKMatrix, cubicKNat, hnev, hnon]
            linarith
          have hadj : cubicSurfaceLinesGraph.Adj w₀ (f i) :=
            (show cubicSurfaceLinesGraph.Adj (f i) w₀ from hadj_b).symm
          exact (cubicSurfaceLinesGraph.mem_neighborFinset _ _).mpr hadj
      have hle10 := Finset.card_le_card hsub10
      rw [cubicSurfaceLinesGraph_card_neighborFinset w₀] at hle10
      omega
  -- Construct `7` linearly independent vectors in `V_K_res` using `cubicPivotAdj7`.
  let zPiv (a : Fin 7) : Fin 27 → ℝ := fun w =>
    if w.1 < 7 then ((listGet (listGet cubicPivotAdj7 w.1 []) a.1 0 : Int) : ℝ) else 0
  have hyPiv_eval : ∀ a b : Fin 7,
      (cubicKMatrix *ᵥ zPiv a) ⟨b.1, by omega⟩ = if b = a then (8 : ℝ) else 0 := by
    intro a b
    have h0 := checkCubicPivotAdj7_true
    unfold checkCubicPivotAdj7 at h0
    have hb := list_all_range_mem h0 b.2
    have hba := beq_iff_eq.mp (list_all_range_mem hb a.2)
    rw [list_foldl_range_eq_sum] at hba
    have hcast := congr_arg (Int.cast : Int → ℝ) hba
    push_cast at hcast
    change (∑ w : Fin 27, cubicKMatrix ⟨b.1, by omega⟩ w * zPiv a w) = _
    let emb7Fun : Fin 7 → Fin 27 := fun p => ⟨p.1, by omega⟩
    have hemb7_inj : Function.Injective emb7Fun := fun p q h =>
      Fin.ext (congr_arg (Fin.val : Fin 27 → Nat) h)
    have hsub7 : (∑ w : Fin 27, cubicKMatrix ⟨b.1, by omega⟩ w * zPiv a w) =
        ∑ p : Fin 7, cubicKMatrix ⟨b.1, by omega⟩ (emb7Fun p) * zPiv a (emb7Fun p) := by
      have h1 : (∑ w : Fin 27, cubicKMatrix ⟨b.1, by omega⟩ w * zPiv a w) =
          ∑ w ∈ Finset.univ.image emb7Fun, cubicKMatrix ⟨b.1, by omega⟩ w * zPiv a w := by
        refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
        intro w _ hw_not
        have hnot7 : ¬ w.1 < 7 := by
          intro h7
          exact hw_not (Finset.mem_image.mpr ⟨⟨w.1, h7⟩, Finset.mem_univ _, rfl⟩)
        simp [zPiv, hnot7]
      rw [h1, Finset.sum_image fun _ _ _ _ h => hemb7_inj h]
    rw [hsub7]
    have hlhs_eq : (∑ p : Fin 7, cubicKMatrix ⟨b.1, by omega⟩ (emb7Fun p) * zPiv a (emb7Fun p)) =
        ∑ p : Fin 7, (cubicKNat b.1 p.1 : ℝ) *
          ((listGet (listGet cubicPivotAdj7 p.1 []) a.1 0 : Int) : ℝ) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have hp7 : (emb7Fun p).1 < 7 := p.2
      simp [emb7Fun, cubicKMatrix, zPiv, hp7]
    rw [hlhs_eq]
    by_cases h : b = a
    · subst h; simpa using hcast
    · have hval : b.1 ≠ a.1 := Fin.val_ne_of_ne h
      simpa [h, hval] using hcast
  let bVec : Fin 7 → V_K_res := fun a =>
    ⟨resLin (cubicKMatrix *ᵥ zPiv a), ⟨cubicKMatrix *ᵥ zPiv a, ⟨zPiv a, rfl⟩, rfl⟩⟩
  have hli7 : LinearIndependent ℝ bVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval0 : ∀ i : I₀, (cubicKMatrix *ᵥ (∑ a : Fin 7, c a • zPiv a)) (f i) = 0 := by
      intro i
      have hi : (∑ a : Fin 7, c a • (bVec a : I₀ → ℝ)) i = 0 := by
        have hcoe : (↑(∑ a : Fin 7, c a • bVec a) : I₀ → ℝ) = 0 := by
          rw [hc]; rfl
        simpa using congr_fun hcoe i
      have hlin : cubicKMatrix *ᵥ (∑ a : Fin 7, c a • zPiv a) =
          ∑ a : Fin 7, c a • (cubicKMatrix *ᵥ zPiv a) := by
        change cubicKMatrix.mulVecLin (∑ a : Fin 7, c a • zPiv a) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => map_smul _ _ _
      rw [hlin]
      simpa [bVec, resLin] using hi
    have hzero_all := hres_inj_on_VK (∑ a : Fin 7, c a • zPiv a) hval0
    intro b
    have hb_eval := congr_fun hzero_all ⟨b.1, by omega⟩
    have hlin : (cubicKMatrix *ᵥ (∑ a : Fin 7, c a • zPiv a)) ⟨b.1, by omega⟩ =
        ∑ a : Fin 7, c a * (cubicKMatrix *ᵥ zPiv a) ⟨b.1, by omega⟩ := by
      change (cubicKMatrix.mulVecLin (∑ a : Fin 7, c a • zPiv a)) ⟨b.1, by omega⟩ = _
      rw [map_sum]
      simp [Finset.sum_apply, smul_eq_mul]
    rw [hlin] at hb_eval
    simp_rw [hyPiv_eval _ b] at hb_eval
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Pi.zero_apply] at hb_eval
    linarith
  have h7_le : 7 ≤ Module.finrank ℝ V_K_res := by
    simpa using hli7.fintype_card_le_finrank
  have hVK_le_gen : V_K_res ≤ LinearMap.range genLin := le_trans hVK_le_VC hVC_le_gen
  have hmono : Module.finrank ℝ V_K_res ≤ Module.finrank ℝ (LinearMap.range genLin) :=
    Submodule.finrank_mono hVK_le_gen
  omega

end TruthMines.Results.Conway99Graph
