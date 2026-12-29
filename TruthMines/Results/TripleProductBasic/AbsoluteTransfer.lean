/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Contraction
public import TruthMines.Results.TripleProductBasic.DegreeTest
public import TruthMines.Results.TripleProductBasic.PacketSums

/-!
# Absolute convergence and the period after projection
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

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

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
