module

public import TruthMines.Results.LatticeSpectralCondition.Wilson.Bridge
public import TruthMines.Results.LatticeSpectralCondition.Wilson.Weights

/-!
# Free boundaries on a finite reflection-invariant plaquette set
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

variable {N : ℕ} {i : Fin 3} {β : ℝ}

def pairCost (i : Fin 3) (p : Square) (u : InfiniteGaugeConfig N) : ℝ :=
  (p.energy u + (p.reflected i).energy u) / 2

theorem pairCost_reflected (p : Square) (u : InfiniteGaugeConfig N) :
    pairCost i (p.reflected i) u = pairCost i p u := by
  simp [pairCost, add_comm]

variable {μ : Measure (InfiniteGaugeConfig N)} [IsFiniteMeasure μ] {w : InfiniteGaugeConfig N → ℝ}

omit [IsFiniteMeasure μ] in
private theorem positive_half (hw : PositiveWeight i μ w)
    (p : Square) (hp : 0 ≤ height i p.corner) (β : ℝ) :
    PositiveWeight i μ (fun u => w u * Real.exp (-β * pairCost i p u)) := by
  let f (u : InfiniteGaugeConfig N) := Real.exp (-β * p.energy u / 2)
  have hf : Continuous f := Real.continuous_exp.comp
    ((continuous_const.mul p.continuous_energy).div_const _)
  have hd : DependsOn f (positive i) := by
    intro u v huv
    simp only [f, p.depends_energy i hp huv]
  have he (u : InfiniteGaugeConfig N) :
      Real.exp (-β * pairCost i p u) = f u * f (mirror i u) := by
    unfold f
    rw [pairCost, ← Real.exp_add, p.energy_mirror]
    congr 1
    ring
  simp_rw [he]
  exact hw.halves hf hd

/-- Each reflected pair can be inserted separately, including those squares
which cross the mirror and the fixed ones lying in it. -/
theorem positive_pair (hw : PositiveWeight i μ w) (hc : Continuous w) (p : Square)
    (hβ : 0 ≤ β) :
    PositiveWeight i μ (fun u => w u * Real.exp (-β * pairCost i p u)) := by
  by_cases h : 0 ≤ height i p.corner
  · exact positive_half hw p h β
  by_cases h' : 0 ≤ height i (p.reflected i).corner
  · simpa only [pairCost_reflected] using positive_half hw (p.reflected i) h' β
  obtain ⟨ha, hb, hs⟩ := p.crossing i (lt_of_not_ge h) (lt_of_not_ge h')
  have hh (u : InfiniteGaugeConfig N) :
      pairCost i p u = WilsonTransfer.wilsonKernelEnergy
        (bridge i p.corner u) (bridge i p.corner (mirror i u)) := by
    rw [pairCost, ← p.energy_mirror, Square.energy, Square.energy, ha, hb,
      cost_fixed i _ hs, ← cost_bridge i _ hs]
    ring
  simp_rw [hh]
  exact hw.paths hc hβ (continuous_bridge _ _) (depends_bridge _ _ hs)

/-- The free-boundary log weight for a finite set of plaquettes. -/
def logWeight (S : Finset Square) (β : ℝ) (u : InfiniteGaugeConfig N) : ℝ :=
  -β * ∑ p ∈ S, p.energy u

theorem continuous_logWeight (S : Finset Square) (β : ℝ) :
    Continuous (logWeight S β (N := N)) :=
  continuous_const.mul (continuous_finsetSum _ fun p _ => p.continuous_energy)

omit [IsFiniteMeasure μ] in
theorem positive_logWeight [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (S : Finset Square) (hS : S.image (fun p => p.reflected i) = S)
    (hβ : 0 ≤ β) : PositiveWeight i μ (fun u => Real.exp (logWeight S β u)) := by
  have hsum (u : InfiniteGaugeConfig N) : (∑ p ∈ S, pairCost i p u) = ∑ p ∈ S, p.energy u := by
    have hinj : Function.Injective (fun p : Square => p.reflected i) :=
      Function.Involutive.injective (fun p => p.reflected_reflected i)
    have he := Finset.sum_image (s := S) hinj.injOn (f := fun p => p.energy u)
    rw [hS] at he
    simp only [pairCost, ← Finset.sum_div, Finset.sum_add_distrib, ← he]
    ring
  simp_rw [logWeight, ← hsum]
  clear hsum hS
  induction S using Finset.induction_on with
  | empty => simpa using! haar_rp (G := SUN N) i μ
  | @insert p S hp ih =>
    simp_rw [Finset.sum_insert hp, add_comm (pairCost i p _), mul_add, Real.exp_add]
    refine positive_pair ih (Real.continuous_exp.comp (continuous_const.mul ?_)) p hβ
    exact continuous_finsetSum _ fun q _ =>
      (q.continuous_energy.add (q.reflected i).continuous_energy).div_const _

end TruthMines.LatticeSpectralCondition.Wilson
