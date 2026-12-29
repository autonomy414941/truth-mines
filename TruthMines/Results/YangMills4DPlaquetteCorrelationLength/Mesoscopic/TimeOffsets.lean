module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Connected
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.LimitLaw

/-!
# Pairs of magnetic plaquettes at an arbitrary time offset

Time translation invariance of the original periodic limit identifies
the correlation of the two actual insertions. The free covariance is
translation invariant by its Fourier representation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory
open InfiniteTransfer

variable {N d : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

private theorem translated_defect (t k : ℕ) (ω : InfiniteGaugeConfig N) :
    infinitePlaquetteDefect β (timeAxisSiteZ4 k) (translate (t : ℤ) ω) =
      infinitePlaquetteDefect β (timeAxisSiteZ4 (t + k)) ω := by
  have hs : timeSite (t : ℤ) (timeAxisSiteZ4 k) = timeAxisSiteZ4 (t + k) := by
    funext i
    by_cases hi : i = 0 <;> simp [timeSite, timeAxisSiteZ4, hi, add_comm]
  simp only [infinitePlaquetteDefect, infinitePlaquetteHolonomy, translate, timeSite_shiftSiteZ4, hs]

private theorem shifted_correlator (hμ : IsEvenTimePeriodicLimit N β μ) (t k : ℕ) :
    let f := fun r => infinitePlaquetteDefect (N := N) β (timeAxisSiteZ4 r)
    let P := (μ : Measure (InfiniteGaugeConfig N))
    (∫ ω, f t ω * f (t + k) ω ∂P) - (∫ ω, f t ω ∂P) * (∫ ω, f (t + k) ω ∂P) =
      plaquetteAxialCorrelator β μ k := by
  intro f P
  have he (g : InfiniteGaugeConfig N → ℝ) :
      (∫ ω, g (translate (t : ℤ) ω) ∂P) = ∫ ω, g ω ∂P :=
    (limit_preserves_translate hμ (t : ℤ)).integral_comp
      (translation (t : ℤ)).measurableEmbedding g
  have hf (k : ℕ) (ω : InfiniteGaugeConfig N) : f k (translate (t : ℤ) ω) = f (t + k) ω :=
    translated_defect _ _ _
  have h1 := he (f 0)
  have h2 := he (f k)
  have h3 := he (fun ω => f 0 ω * f k ω)
  simp_rw [hf, Nat.add_zero] at h1 h3
  simp_rw [hf] at h2
  rw [h1, h2, h3]
  rfl

def axisSite (hd : 2 ≤ d) (t : Fin d) : BoxSite (fun _ => d) :=
  fun i => if i = 0 then t else (⟨0, by omega⟩ : Fin d)

def magnetic (hd : 2 ≤ d) (t : Fin d) : BoxPlaquette (fun _ => d) :=
  boxAxialPlaq0 (axisSite hd t) (by simp [axisSite]; omega) (by simp [axisSite]; omega)

theorem magnetic_injective (hd : 2 ≤ d) : Function.Injective (magnetic hd) := by
  intro s t he
  have h := congrArg (fun p : BoxPlaquette (fun _ => d) => p.1.1 0) he
  simpa [magnetic, axisSite, boxAxialPlaq0] using h

private theorem magnetic_energy (hd : 2 ≤ d) (t : Fin d) (ω : InfiniteGaugeConfig N) :
    infiniteEnergy β (magnetic hd t) ω = infinitePlaquetteDefect β (timeAxisSiteZ4 t.val) ω := by
  have he : (fun i => (((magnetic hd t).1.1 i : ℕ) : ℤ)) = timeAxisSiteZ4 t.val := by
    funext i
    by_cases hi : i = 0 <;> simp [magnetic, boxAxialPlaq0, axisSite, timeAxisSiteZ4, hi]
  unfold infiniteEnergy
  rw [he]
  rfl

theorem magnetic_pair (hd : 2 ≤ d) (hμ : IsEvenTimePeriodicLimit N β μ)
    (t u : Fin d) (k : ℕ) (hk : t.val + k = u.val) :
    infiniteCovariance β μ (magnetic hd t) (magnetic hd u) = plaquetteAxialCorrelator β μ k ∧
      wickValue N (magnetic hd t) (magnetic hd u) = suNFreeMaxwellWickCovariance N k := by
  constructor
  · unfold infiniteCovariance
    simp_rw [magnetic_energy, ← hk]
    exact shifted_correlator hμ t.val k
  have h0 : ((axisSite hd t) 0 : ℕ) + k < d := by simp [axisSite, hk]
  have h1 : ((axisSite hd t) 1 : ℕ) + 1 < d := by simp [axisSite]; omega
  have h2 : ((axisSite hd t) 2 : ℕ) + 1 < d := by simp [axisSite]; omega
  have he : magnetic hd u = boxAxialPlaqR (axisSite hd t) k h0 h1 h2 := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    funext i
    apply Fin.ext
    by_cases hi : i = 0 <;> simp [magnetic, boxAxialPlaq0, boxAxialPlaqR, axisSite, hi, hk]
  rw [wickValue, he, ← infMaxwellBoxOp_entry]
  unfold magnetic
  rw [infMaxwellBoxOp_axial (axisSite hd t) k h0 h1 h2]
  rfl

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
