module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TruthMines.Core.LinearAlgebra.GreedyBasis
import TruthMines.Core.Combinatorics.ThresholdSums
import Mathlib.Tactic.Linarith

/-!
# Weighted basis selection at every real threshold

The relative rank bound counts independent rows over a smaller field with
entries in a finite-dimensional coefficient space. Together with the
threshold-adapted greedy basis and finite threshold-sum comparison, it
gives the gain of a single basis simultaneously across all cuts.

The dual extremal-basis estimate controls the width of a dependency
when every weight window is independent.
-/

public section
noncomputable section

namespace TruthMines.Core.LinearAlgebra.ThresholdBasis

section RelativeRank
open Module
open scoped Classical

variable {K L I J : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype J]

theorem relative_rank (U : Submodule K L) [Module.Finite K U] (M : Matrix I J L)
    (hU : ∀ i j, M i j ∈ U) (hi : LinearIndependent K M.row) :
    Fintype.card I ≤ finrank K U * finrank L (Submodule.span L (Set.range M.row)) := by
  obtain ⟨b,hb,hb',hib⟩ := exists_linearIndependent L (Set.range M.col)
  let : Fintype b := ((Set.finite_range M.col).subset hb).fintype
  choose j hj using fun a : b => hb a.property
  let y (i : I) (a : b) : U := ⟨M i (j a),hU ..⟩
  have hy : LinearIndependent K y := by
    refine Fintype.linearIndependent_iff.mpr fun c he =>
      Fintype.linearIndependent_iff.mp hi c ?_
    let f : (I → L) →ₗ[L] L :=
      ∑ i, (algebraMap K L (c i)) • (LinearMap.proj i : (I → L) →ₗ[L] L)
    have hf (k : J) : f (M.col k) = ∑ i, c i • M i k := by
      simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        Matrix.col_apply, Algebra.smul_def, Algebra.algebraMap_self_apply]
    have hker : Submodule.span L (Set.range M.col) ≤ LinearMap.ker f := by
      rw [← hb']
      refine Submodule.span_le.mpr fun x hx => LinearMap.mem_ker.mpr ?_
      let a : b := ⟨x,hx⟩
      change f a.val = 0
      rw [← hj a, hf]
      have h := congrFun he a
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h
      simpa only [map_sum, map_smul, map_zero, Submodule.subtype_apply, y] using
        congrArg U.subtype h
    funext k
    have h := LinearMap.mem_ker.mp (hker (Submodule.subset_span (Set.mem_range_self k)))
    simpa only [hf, Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Pi.zero_apply] using h
  have h := hy.fintype_card_le_finrank
  rw [← M.rank_eq_finrank_span_row, M.rank_eq_finrank_span_cols, ← hb',
    ← Subtype.range_coe (s := b), finrank_span_eq_card hib]
  simpa [finrank_pi_fintype, Nat.mul_comm] using h

end RelativeRank

section RowSelection

open TruthMines.Core.Combinatorics.ThresholdSums (below total_gain)

open Module Finset Function
open scoped Classical

variable {K L I J : Type} [Field K] [Field L] [Algebra K L]
  [Fintype I] [Fintype J]

/-- The coordinate rows together with the proposed additional rows. -/
@[expose] def rows (M : I → J → L) : J ⊕ I → J → L :=
  Sum.elim (Pi.basisFun L J) M

/-- Auxiliary rows can become active at distinct thresholds. The coefficient
space controls the maximum rank loss on extending scalars. -/
theorem row_selection (U : Submodule K L) [Module.Finite K U] (M : I → J → L)
    (hU : ∀ i j, M i j ∈ U) (e : J → ℝ) (u : I → ℝ) (a c : ℝ)
    (hi : ∀ r, LinearIndependent K
      (fun i : {i // u i - a ≤ r ∧ r < u i - c} =>
        fun j : {j // r < e j} => M i j)) :
    ∃ f : J → J ⊕ I, LinearIndependent L (rows M ∘ f) ∧
      Fintype.card I * (a-c) ≤ finrank K U *
        ((∑ j, e j) - ∑ j, Sum.elim e (fun i => u i - a) (f j)) := by
  let w := Sum.elim e (fun i => u i - a)
  have htop : Submodule.span L (Set.range (rows M)) = ⊤ := by
    refine top_unique ?_
    rw [← (Pi.basisFun L J).span_eq]
    exact Submodule.span_mono fun _ ⟨j,hj⟩ => ⟨.inl j,hj⟩
  obtain ⟨f,hf,hspan⟩ := Core.LinearAlgebra.greedy_basis (rows M) w (K := L) (J := J)
    (by rw [htop,finrank_top,finrank_pi])
  refine ⟨f,hf,total_gain (finrank K U) (w ∘ f) e u a c fun r => ?_⟩
  let X := {i // u i - a ≤ r ∧ r < u i - c}
  let Y := {j // r < e j}
  let Z := {j // e j ≤ r}
  let B := {j // w (f j) ≤ r}
  let g := LinearMap.funLeft L L (Subtype.val : Y → J)
  let W := Submodule.span L (Set.range fun j : B => rows M (f j))
  let N : Matrix X Y L := Matrix.of fun i j => M i j
  have hmap : Submodule.span L (Set.range N.row) ≤ W.map g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨M i, hspan r (.inr i) i.property.1, rfl⟩
  have hk : Submodule.span L (Set.range ((Pi.basisFun L J) ∘ (Subtype.val : Z → J))) ≤
      W ⊓ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨hspan r (.inl j) j.property, LinearMap.mem_ker.mpr ?_⟩
    funext k
    change Pi.basisFun L J j.val k.val = 0
    rw [Pi.basisFun_apply, Pi.single_eq_of_ne]
    exact fun h => (j.property.trans_lt k.property).ne (congrArg e h.symm)
  have h1 := (relative_rank U N (fun i j => hU i j) (hi r)).trans
    (Nat.mul_le_mul_left _ (Submodule.finrank_mono hmap))
  have h2 := Submodule.finrank_mono hk
  rw [finrank_span_eq_card ((Pi.basisFun L J).linearIndependent.comp _ Subtype.val_injective)] at h2
  have h3 : finrank L W ≤ Fintype.card B := finrank_range_le_card _
  have hnull := (g.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq W, Submodule.map_comap_subtype] at hnull
  have ht := hnull.le.trans h3
  have h4 : finrank K U * Fintype.card Z + Fintype.card X ≤ finrank K U * Fintype.card B := by
    rw [add_comm]
    apply (Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2)).trans
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ ht
  simp only [X, Z, B, Fintype.card_subtype] at h4
  exact h4

end RowSelection

section Width

open TruthMines.Core.Combinatorics.ThresholdSums (below total_gain)

open Module Finset
open scoped Classical

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]
  [Fintype I] [Fintype J]

theorem width_gain (v : I → V) (w : I → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hc : Fintype.card J = finrank K (Submodule.span K (Set.range v)))
    (hw : ∀ r : ℝ, LinearIndependent K
      (fun i : {i // w i - d ≤ r ∧ r < w i} => v i)) :
    ∃ f g : J → I, LinearIndependent K (v ∘ f) ∧ LinearIndependent K (v ∘ g) ∧
      (Fintype.card I - (Fintype.card J : ℝ)) * d ≤ (∑ j, w (f j)) - ∑ j, w (g j) := by
  obtain ⟨f,hf,hf'⟩ := Core.LinearAlgebra.greedy_basis v (fun i => -w i) hc
  obtain ⟨g,hg,hg'⟩ := Core.LinearAlgebra.greedy_basis v w hc
  refine ⟨f,g,hf,hg,?_⟩
  suffices ∀ r, below (w ∘ f) r + #{i | w i - d ≤ r ∧ r < w i} ≤
      below (fun j => w (g j) - d) r by
    have h := total_gain 1 (fun j => w (g j) - d) (w ∘ f) w d 0
      (fun r => by simpa only [one_mul,sub_zero] using this r)
    simp only [one_mul,Nat.cast_one,sub_zero,Function.comp_apply,sum_sub_distrib,
      sum_const,card_univ,nsmul_eq_mul] at h
    linarith
  intro r
  let L := {j // w (g j) - d ≤ r}
  let H := {j // r < w (f j)}
  let M := {i // w i - d ≤ r ∧ r < w i}
  let X := Submodule.span K (Set.range fun j : L => v (g j))
  let Y := Submodule.span K (Set.range fun j : H => v (f j))
  have : Module.Finite K X := Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Module.Finite K Y := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hx (i) (hi : w i - d ≤ r) : v i ∈ X := by
    refine Submodule.span_mono ?_ (hg' (r+d) i (sub_le_iff_le_add.mp hi))
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j,sub_le_iff_le_add.mpr j.property⟩,rfl⟩
  have hy (i) (hi : r < w i) : v i ∈ Y := by
    refine Submodule.span_mono ?_ (hf' (-w i) i le_rfl)
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j,hi.trans_le (neg_le_neg_iff.mp j.property)⟩,rfl⟩
  have hsup : Submodule.span K (Set.range v) ≤ X ⊔ Y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases le_or_gt (w i) r with h|h
    · exact Submodule.mem_sup_left (hx i ((sub_le_self _ hd).trans h))
    · exact Submodule.mem_sup_right (hy i h)
  have hinf : Submodule.span K (Set.range fun i : M => v i) ≤ X ⊓ Y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨hx i i.property.1,hy i i.property.2⟩
  have h : Fintype.card J + Fintype.card M ≤ Fintype.card L + Fintype.card H := by
    have hh := Nat.add_le_add (Submodule.finrank_mono hsup) (Submodule.finrank_mono hinf)
    rw [← hc,finrank_span_eq_card (hw r),Submodule.finrank_sup_add_finrank_inf_eq] at hh
    exact hh.trans (Nat.add_le_add (finrank_range_le_card _) (finrank_range_le_card _))
  have h' := card_filter_add_card_filter_not (s := univ) (fun j => w (f j) ≤ r)
  simp only [L,H,M,Fintype.card_subtype] at h
  simp only [card_univ,not_le] at h'
  simp only [below,Function.comp_apply]
  omega

end Width

end TruthMines.Core.LinearAlgebra.ThresholdBasis
