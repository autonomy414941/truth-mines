module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Taylor coefficients on a complex chart

For the holomorphic maps between Kuga–Satake tori we need to count
the conditions imposed by vanishing on jets of a graph. The Taylor
coefficient is multilinear and need not be symmetric. Group its words
by multiplicities to get at most (d+1)^n coefficients through order d.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset Filter Asymptotics Metric
open scoped Topology

abbrev Chart (n : ℕ) := Fin n → ℂ
abbrev Index (n d : ℕ) := Fin n → Fin (d+1)
abbrev Word (n d : ℕ) := Σ k : Fin (d+1), Fin k → Fin n
abbrev Series (n : ℕ) := FormalMultilinearSeries ℂ (Chart n) ℂ

variable {n d k : ℕ}

def multi (a : Word n d) : Index n d := fun j =>
  ⟨#{i | a.2 i = j}, by
    have h := card_filter_le univ (fun i => a.2 i = j)
    rw [card_univ, Fintype.card_fin] at h
    exact lt_of_le_of_lt h a.1.isLt⟩

def mon (x : Chart n) (a : Index n d) : ℂ := ∏ i, x i ^ (a i).val

theorem mon_multi (x : Chart n) (a : Word n d) :
    mon x (multi a) = ∏ i, x (a.2 i) := by
  simpa [mon, multi] using (Finset.prod_fiberwise' univ a.2 x)

def vector (j : Fin n) : Chart n := Pi.single j 1

theorem multilinear_expansion (p : Series n) (x : Chart n) (k : ℕ) :
    p k (fun _ => x) = ∑ r : Fin k → Fin n,
      (∏ i, x (r i)) * p k (fun i => vector (r i)) := by
  have h : x = ∑ j, x j • vector j := by
    funext i
    simp [vector, Finset.sum_apply, Pi.single_apply, mul_ite]
  have e := (p k).map_sum (α := fun _ => Fin n) (fun _ j => x j • vector j)
  conv_lhs => rw [h]
  rw [e]
  apply Finset.sum_congr rfl
  intro r _
  exact (p k).map_smul_univ (fun i => x (r i)) (fun i => vector (r i))

def value (p : Series n) (a : Word n d) : ℂ := p a.1 (fun i => vector (a.2 i))

def jet (p : Series n) (d : ℕ) (a : Index n d) : ℂ :=
  ∑ w : Word n d with multi w = a, value p w

theorem jet_expansion (p : Series n) (d : ℕ) (x : Chart n) :
    p.partialSum (d+1) x = ∑ a : Index n d, mon x a * jet p d a := by
  calc
    _ = ∑ w : Word n d, mon x (multi w) * value p w := by
      rw [FormalMultilinearSeries.partialSum, ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      simp only [mon_multi, value, multilinear_expansion p x k]
    _ = _ := by
      rw [← Finset.sum_fiberwise univ (multi (n := n) (d := d))]
      apply Finset.sum_congr rfl
      intro a _
      rw [jet, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      rw [(mem_filter.mp hw).2]

theorem index_card (n d : ℕ) : Fintype.card (Index n d) = (d+1)^n := by
  simp [Index]

end Graph

end

end TruthMines.MixedRamification
