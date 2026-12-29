/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.DegreeTest

/-!
# Absolute convergence after projecting the section
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

namespace Canonical

/-!
## Disintegration of the absolute integral into joint strata
-/

section

@[expose] public def totalAbs (f : Section v) (x : Base) :=
  ∫ c, ‖density v f x c‖ ∂law v x

@[expose] public def pieceAbs (f : Section v) (x : Base) (n : ℤ) :=
  ∫ c in stratum v x 1 n, ‖density v f x c‖ ∂law v x

variable {v} {f : Section v} {x : Base} {s : Label} {n : ℤ}

public lemma totalAbs_eq (hf : Admissible f) (x : Base) :
    totalAbs v f x = ‖coefficient v x‖ * fiberNorm v f x := by
  have he : (∫ c in rectangle v x.b, ‖density v f x c‖ ∂freeMeasure v) =
      ∫ c, ‖density v f x c‖ ∂freeMeasure v := by
    rw [← integral_indicator (rectangle_measurable v _)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun c => ?_
    by_cases h : c ∈ rectangle v x.b
    · exact Set.indicator_of_mem h _
    · have hz : density v f x c = 0 :=
        (congrFun (density_box x hf.support).symm c).trans (Set.indicator_of_notMem h _)
      simp only [Set.indicator_of_notMem h,hz,norm_zero]
  rw [totalAbs,law,integral_smul_measure,smul_eq_mul,he,coefficient,norm_mul,Q_norm,
    fiber_free x hf.support hf.regular hf.radial,mul_assoc]
  simp only [density,norm_mul,integral_const_mul]

public lemma absolute_split (hf : Admissible f) (hi : x.integral)
    {N : ℤ} (hn : upperBound x ≤ N) :
    totalAbs v f x = ∑ j ∈ Icc (lower (label x)) N, pieceAbs v f x j := by
  let F (j : ℤ) := (stratum v x 1 j).indicator (fun c => ‖density v f x c‖)
  have ht (j) : Integrable (F j) (law v x) :=
    (density_integrable x hf.support hf.regular).norm.indicator (stratum_measurable v _ _ _)
  calc
    _ = ∫ c, ∑ j ∈ Icc (lower (label x)) N, F j c ∂law v x := by
      apply integral_congr_ae
      filter_upwards [box_ae v x] with c hc
      obtain ⟨e,he,ha⟩ := stratum_exists v x 1 hi hc
      obtain ⟨hl,hu⟩ := mem_Icc.mp he
      rw [sum_eq_single_of_mem e (mem_Icc.mpr ⟨hl,hu.trans hn⟩)]
      · exact (Set.indicator_of_mem ha (fun c => ‖density v f x c‖)).symm
      · intro j hj hje
        exact Set.indicator_of_notMem (fun h => hje
          (stratum_unique v x 1 j (mem_Icc.mp hj).1 hl h ha)) _
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => ht j)]
      exact sum_congr rfl fun j _ => integral_indicator (stratum_measurable v _ _ _)

public lemma projected_pieceAbs (C : StratumValues) (hi : x.integral)
    (hn : lower (label x) ≤ n) :
    pieceAbs v (assemble v C) x n = share v x n * ‖C (label x) n‖ := by
  rw [pieceAbs,share,← smul_eq_mul,← setIntegral_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := law v x) (stratum_measurable v x 1 n),
    ae_restrict_of_ae (box_ae v x)] with c hc hb
  exact congrArg norm (assembled_density C hi hb hn hc)

end

/-!
## Projection contracts the whole absolute integral on each label
-/

section

variable {v} {f : Section v}

public lemma total_projected_piece (C : StratumValues) (s : Label) (n : ℤ)
    (hn : lower s ≤ n) :
    (∑ x ∈ members s, pieceAbs v (assemble v C) x n) =
    ‖∑ x ∈ members s, piece v (assemble v C) x n‖ := by
  have h₁ : ∑ x ∈ members s, pieceAbs v (assemble v C) x n =
      totalShare v s n * ‖C s n‖ := by
    rw [totalShare,sum_mul]
    apply sum_congr rfl
    intro x hx
    obtain ⟨hi,hx⟩ := mem_members.mp hx
    rw [projected_pieceAbs C hi (by rwa [hx]),hx]
  have h₂ : ∑ x ∈ members s, piece v (assemble v C) x n =
      (totalShare v s n : ℂ) * C s n := by
    rw [totalShare,Complex.ofReal_sum,sum_mul]
    apply sum_congr rfl
    intro x hx
    obtain ⟨hi,hx⟩ := mem_members.mp hx
    rw [projected_piece C hi (by rwa [hx]),hx]
  rw [h₁,h₂,norm_mul,Complex.norm_of_nonneg (total_nonneg _ _ _)]

public lemma abs_by_strata (hf : Admissible f) (s : Label) :
    ∑ x ∈ members s, totalAbs v f x =
      ∑ j ∈ Icc (lower s) (ceilingAt s), ∑ x ∈ members s, pieceAbs v f x j := by
  rw [sum_comm (s := Icc _ _)]
  apply sum_congr rfl
  intro x hx
  rw [absolute_split hf (mem_members.mp hx).1 (ceiling_bound hx),(mem_members.mp hx).2]

public lemma abs_projected (hf : Admissible f) (s : Label) :
    ∑ x ∈ members s, totalAbs v (project v f) x =
      ∑ j ∈ Icc (lower s) (ceilingAt s), ‖∑ x ∈ members s, piece v f x j‖ := by
  rw [project,abs_by_strata (admissible_assemble v _)]
  apply sum_congr rfl
  intro n hn
  exact (total_projected_piece (v := v) (averageOf v f) s n (mem_Icc.mp hn).1).trans
    (congrArg norm (projection_pieces hf s n (mem_Icc.mp hn).1))

public lemma contraction (hf : Admissible f) (s : Label) :
    ∑ x ∈ members s, totalAbs v (project v f) x ≤ ∑ x ∈ members s, totalAbs v f x := by
  rw [abs_projected hf,abs_by_strata hf]
  apply sum_le_sum
  intro j _
  exact (norm_sum_le _ _).trans (sum_le_sum fun x _ => norm_integral_le_integral_norm _)

end

/-!
## Absolute convergence and the period after projection
-/

section

@[expose] public def expenseAt (f : Section v) (P : Parameters) (α : Satake) (W : Functions v)
    (t : Indices) : ℝ := ‖weight v P α W t.1 t.2‖ * fiberNorm v f t.1

variable {v} {P : Parameters} {α : Satake} {W : Functions v} {ξ : Scale v}
  {f : Section v} {s : Label} {n : ℤ}

public lemma expense_nonneg (t : Indices) : 0 ≤ expenseAt v f P α W t :=
  mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

public lemma expense_active (hf : supported v f) (hw : unramified v ξ α W)
    (t : Indices) (h : ¬ active t) : expenseAt v f P α W t = 0 := by
  by_cases hn : weight v P α W t.1 t.2 = 0
  · rw [expenseAt,hn,norm_zero,zero_mul]
  · have he (w y d) : f t.1 w y d = 0 := by
      by_contra hz
      exact h ⟨(hf _ _ _ _ hz).1,weight_support v P hw hn⟩
    simp only [expenseAt,fiberNorm,onChart,he,norm_zero,integral_zero,mul_zero]

variable (hc : P.cone (rootQ v)) (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹)
  (hw : unramified v ξ α W)
include hc hD hw

public lemma expense_packet (hf : Admissible f) (hn : lower s ≤ n) :
    (∑ t ∈ packet s n, expenseAt v f P α W t) =
    ‖spectrum v P W s n‖ * ∑ x ∈ members s, totalAbs v f x := by
  rw [sum_packet,mul_sum]
  apply sum_congr rfl
  intro x hx
  have ht := active_frequency hx hn
  have he := weight_formula _ _ hc hD hw ht.1 ht.2
  simp only [atFrequency,frequency,orderAt,sub_add_cancel,(mem_members.mp hx).2] at he
  simp only [expenseAt,atFrequency,orderAt,he,totalAbs_eq hf,norm_mul,mul_assoc]

public lemma project_absolute (hf : Admissible f) (ha : absolute v f P α W) :
    absolute v (project v f) P α W := by
  have hg : Admissible (project v f) := admissible_assemble v _
  apply transfer_summable expense_nonneg expense_nonneg (expense_active hg.support hw)
    (expense_active hf.support hw) ha
  intro s n hn
  rw [expense_packet hc hD hw hg hn,expense_packet hc hD hw hf hn]
  exact mul_le_mul_of_nonneg_left (contraction hf s) (norm_nonneg _)

public lemma zeta_frequency (f : Section v) {x : Base} (hx : x ∈ members s)
    (hn : lower s ≤ n) : zeta v ξ f P α W (atFrequency n x) =
    spectrum v P W s n * observation v ξ f x n := by
  rw [zeta_tag hc hD hw (active_frequency hx hn),tagged,(mem_members.mp hx).2]
  rfl

public lemma zeta_packet (f : Section v) (hn : lower s ≤ n) :
    (∑ t ∈ packet s n, zeta v ξ f P α W t) =
    spectrum v P W s n * ∑ x ∈ members s, observation v ξ f x n := by
  rw [sum_packet,mul_sum]
  exact sum_congr rfl fun _ hx => zeta_frequency hc hD hw f hx hn

public lemma project_hasSum (hf : Admissible f) {a : ℂ}
    (hs : Summable (zeta v ξ (project v f) P α W)) (ht : HasSum (zeta v ξ f P α W) a) :
    HasSum (zeta v ξ (project v f) P α W) a := by
  have hg : Admissible (project v f) := admissible_assemble v _
  refine transfer_sum (fun _ => zeta_support hg.support hw)
    (fun _ => zeta_support hf.support hw) hs ht ?_
  intro s n hn
  rw [zeta_packet hc hD hw _ hn,zeta_packet hc hD hw _ hn,projection_observations hf ξ s n hn]

end

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
