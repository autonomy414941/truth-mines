module

public import TruthMines.FourierTail.Mass

/-!
# A nearest point coupling minimizes every distance tail
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

variable {d : ℕ} {Y : Set (Space d)} {γ η : Measure (Space d × Space d)}
  {a b c : ℝ} {M : Budget a b} {t g : ℕ → ℝ}

def distTail (γ : Measure (Space d × Space d)) (r : ℝ) :=
  γ.real {z | r ≤ dist z.1 z.2}

def Least (γ : Measure (Space d × Space d)) : Prop :=
  ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η →
    η.fst = γ.fst → η.snd = γ.snd → ∀ r : ℝ, distTail γ r ≤ distTail η r

theorem nearest (hY : ∀ᵐ y ∂γ.snd, y ∈ Y)
    (h : ∀ᵐ z ∂γ, ∀ y ∈ Y, dist z.1 z.2 ≤ dist z.1 y) : Least γ := by
  intro η hη hl hr r
  let F := {x : Space d | ∀ y ∈ Y, r ≤ dist x y}
  have hf : MeasurableSet F := by
    unfold F
    simp_rw [Set.ofPred_forall]
    exact (isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)).measurableSet
  have he : γ (Prod.fst ⁻¹' F) = η (Prod.fst ⁻¹' F) := by
    rw [← Measure.fst_apply hf,← Measure.fst_apply hf,hl]
  refine ENNReal.toReal_mono (measure_ne_top η _) (le_trans ?_ (he.le.trans ?_))
  · apply measure_mono_ae
    filter_upwards [h] with z hz using fun hu y hy => le_trans hu (hz y hy)
  rw [← hr] at hY
  apply measure_mono_ae
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hY] with z hz
  exact fun hu => hu _ hz

variable (P : ℕ → Measure (Space d × Space d)) [∀ i, IsProbabilityMeasure (P i)]

theorem Admissible.tails (A : Admissible M d t g) (T : Grid t) (hc : 0 < c)
    (h : ∀ i, ∀ᵐ z ∂P i, dist z.1 z.2 = c * t i) (N : ℕ) :
    distTail (mix g P) (c * t N) = g N := by
  refine A.exact_mass (measurableSet_le measurable_const (by fun_prop))
    (not_le.mpr (by simpa using mul_pos hc (T.pos N))) N ?_
  intro i
  filter_upwards [h i] with z hz
  change c * t N ≤ dist z.1 z.2 ↔ _
  rw [hz,mul_le_mul_iff_right₀ hc,T.decreasing.le_iff_ge]

end TruthMines.FourierTail
