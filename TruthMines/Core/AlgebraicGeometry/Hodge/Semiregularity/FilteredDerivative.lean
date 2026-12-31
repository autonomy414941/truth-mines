module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.FilteredCovectors
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DolbeaultDifferential

/-!
# Exterior differentiation respects the holomorphic filtration locally

Project the Fréchet derivative to each of the finitely many Hodge
weights and split its extra argument into the complex-linear and
antilinear parts. This only needs a germ of the filtration condition.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Forms.Filtered

open TorusHodge TorusHodge.Spectral DerivativeTypes ContinuousAlternatingMap
open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {k q : ℕ}

theorem alternatize (B : E →L[ℝ] Alt k E) (hB : ∀ v, Filtered q (B v)) :
    Filtered q (alternatizeUncurryFin B) := by
  let C : ℕ → E →L[ℝ] Alt k E := fun t => ((boundedWeight t).restrictScalars ℝ).comp B
  have ev (t : ℕ) (v : E) : C t v = isolateWeight K k t (B v) := boundedWeight_eq _ _
  have hs : (∑ t ∈ Finset.range (k+1), C t) = B := by
    ext v : 1
    rw [_root_.sum_apply]
    simp only [ev]
    exact (K_split _).1
  rw [← hs]
  refine Finset.sum_induction _ (fun L => Filtered q (alternatizeUncurryFin L))
    (fun x y hx hy => ?_) ?_ ?_
  · rw [alternatizeUncurryFin_add]
    exact hx.add hy
  · change Filtered q (alternatizeUncurryFinCLM ℝ E ℂ (0 : E →L[ℝ] Alt k E))
    rw [_root_.map_zero]
    exact zero _
  · intro t ht
    have htk := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    by_cases h : t < q
    · have hC : C t = 0 := by
        ext v : 1
        rw [ev]
        exact hB v t h
      rw [hC]
      change Filtered q (alternatizeUncurryFinCLM ℝ E ℂ (0 : E →L[ℝ] Alt k E))
      rw [_root_.map_zero]
      exact zero _
    have he : ∀ v, K (C t v) = weight k t • C t v := by
      intro v
      rw [ev]
      exact (K_split _).2 _
    have hqt := Nat.le_of_not_gt h
    have hp := of_eigen (Nat.succ_le_succ htk) (Nat.le_succ_of_le hqt)
      (alternatize_plusPart_weight (C t) t he)
    have hm := of_eigen (Nat.le_succ_of_le htk) hqt (alternatize_minusPart_weight (C t) t he)
    have hsum := hp.add hm
    rw [← alternatizeUncurryFin_add, sum_parts] at hsum
    exact hsum

theorem extDeriv_mem {a : E → Alt k E} {x : E} (hd : DifferentiableAt ℝ a x)
    (h : ∀ᶠ y in 𝓝 x, Filtered q (a y)) : Filtered q (extDeriv a x) := by
  apply alternatize
  intro v t ht
  let L := (boundedWeight (k := k) (E := E) t).restrictScalars ℝ
  have he : (L ∘ a) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h] with y hy
    exact (boundedWeight_eq t (a y)).trans (hy t ht)
  have H := (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have hz : fderiv ℝ (fun _ : E => (0 : Alt k E)) x = 0 := by simp
  rw [he.fderiv_eq, hz] at H
  rw [← boundedWeight_eq]
  exact congrArg (fun g : E →L[ℝ] Alt k E => g v) H.symm

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Forms.Filtered
