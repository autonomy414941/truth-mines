module

public import TruthMines.Results.LatticeSpectralCondition.Wilson.Connected
public import TruthMines.Results.LatticeSpectralCondition.Wilson.Gram
public import TruthMines.Results.LatticeSpectralCondition.Wilson.Gibbs

/-!
# The diagonal reflected spaces of the Wilson law
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open MeasureTheory Filter
open scoped Topology ComplexOrder

variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)} {i : Fin 3}
  (hμ : IsEvenTimePeriodicLimit N β μ) (hr : DiagonalRP i (μ : Measure (InfiniteGaugeConfig N)))

include hμ hr in
/-- The odd diagonal step is covered by the adjacent integer mirror.
The change of origin is an ordinary unit time translation. -/
theorem diag_one {F : InfiniteGaugeConfig N → ℂ}
    (hc : Continuous F) (hd : DependsOn F (positive i)) :
    0 ≤ ∫ u, star (F (mirror i u)) * F (latticeTranslate (displacement (tilt i 1 0)) u)
      ∂(μ : Measure _) := by
  let d := unitStep 0
  have hd' : DependsOn (fun u => F (latticeTranslate d u)) (positive i) := by
    intro u v huv
    apply hd
    intro e he
    apply huv (e.1+d,e.2)
    rw [mem_positive_iff, height_add, height_unit, rise, ite_eq_left (show reversed i 0 from .inl rfl)]
    have hj := (mem_positive_iff i e).mp he
    omega
  have hp := hr _ (hc.comp (continuous_latticeTranslate d)) hd'
  rw [diag_step]
  let f (u : InfiniteGaugeConfig N) :=
    star (F (mirror i u)) * F (latticeTranslate (d - site i d) u)
  have hf : Continuous f :=
    (hc.comp (continuous_mirror i)).star.mul (hc.comp (continuous_latticeTranslate _))
  refine hp.trans_eq (Eq.trans ?_ (stationary_integral hμ (site i d) hf))
  simp only [d, Function.comp_apply, mirror_translate, site_site, latticeTranslate_add, sub_add_cancel]

include hμ hr in
theorem diag_positive (n : ℕ) (hn : n ≤ 1) :
    (Matrix.of fun x y : Local.ahead (N := N) (height i) =>
      (connectedField hμ).pair (x.val.diagonalReflect i)
        ((connectedField hμ).shift (tilt i n 0) y.val)).PosSemidef := by
  apply matrix_of_integrals (μ := (μ : Measure (InfiniteGaugeConfig N))) _ (fun x => center μ x.val)
    (continuous_mirror i) (continuous_latticeTranslate (displacement (tilt i n 0)))
  · intro x y
    exact connectedField_pair hμ (continuous_mirror i) _ x.val y.val _ (Local.diagonal_apply _ _)
  intro κ s f a
  let G := ∑ j ∈ s, a j • center μ (f j).val
  have hG : DependsOn G (positive i) := by
    intro u v huv
    simp only [G, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [center_depends (μ := μ) (Local.diagonal_ahead i (f j).property) huv]
  interval_cases n
  · have h0 : displacement (tilt i 0 0) = 0 := by
      funext k
      exact Fin.cases (by simp [tilt]) (fun j => by simp [tilt]) k
    simp only [h0, latticeTranslate_zero]
    exact hr G G.continuous hG
  · exact diag_one hμ hr G.continuous hG

def diagonalReflection : Reflection (connectedField hμ) (diagonal i) where
  future := Local.ahead (height i)
  reflect := Local.diagonalReflect i
  involution x := by
    apply Local.ext
    intro u
    rw [Local.diagonal_apply, Local.diagonal_apply, mirror_involutive i u]
  mirror n a x := by
    apply Local.ext
    intro u
    change (Local.diagonalReflect i (x.shift (displacement (tilt i n a)))).function u =
      ((x.diagonalReflect i).shift (displacement (tilt i 0 a - tilt i n 0))).function u
    rw [Local.diagonal_apply, Local.shift_apply, Local.shift_apply, Local.diagonal_apply,
      ← diag_displacement, mirror_translate, site_site]
  stable n a x hx := Local.shift_ahead (height_add i) (displacement (tilt i n a))
    (by rw [diag_height]; positivity) hx
  localize x := Local.eventual_ahead (height_add i) (fun n => displacement (tilt i n 0))
    (fun n => by rw [diag_height]; omega) x
  positive := diag_positive hμ hr

end TruthMines.LatticeSpectralCondition.Wilson
