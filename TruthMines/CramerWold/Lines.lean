module

public import TruthMines.CramerWold.SpectralBound

/-!
# First Wasserstein distances along lines and their angular means
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

structure Scalar where
  f : ℝ → ℝ
  zero : f 0 = 0
  lip : ∀ x y, |f x - f y| ≤ |x-y|

instance : Inhabited Scalar := ⟨fun _ => 0,rfl,by simp [abs_nonneg]⟩

@[fun_prop] lemma Scalar.cont (p : Scalar) : Continuous p.f := by
  apply LipschitzWith.continuous (K := 1)
  exact LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq] using p.lip x y

lemma Scalar.bound (p : Scalar) (x : ℝ) : |p.f x| ≤ |x| := by
  simpa [p.zero] using p.lip x 0

variable {d : ℕ} (μ ν : Measure (Space d))

/-- The dual first distance after orthogonal projection onto a unit direction. -/
def line (e : Space d) := ⨆ p : Scalar, |gap μ ν (fun x => p.f ⟪x,e⟫)|

/-- The max-sliced first distance. -/
def peak := ⨆ e : sphere (0:Space d) 1, line μ ν e.val

/-- The root mean square of the projected first distances. -/
def rms [NeZero d] := √(∫ g, line μ ν (turn g (e0 d))^2 ∂orthHaar d)

variable {μ ν} {e : Space d}

def Scalar.probe (p : Scalar) (he : ‖e‖ = 1) : Probe d where
  f x := p.f ⟪x,e⟫
  zero := by simp [p.zero]
  lip x y := by
    refine (p.lip ..).trans ?_
    rw [← inner_sub_left,dist_eq_norm_sub]
    simpa [he] using abs_real_inner_le_norm (x-y) e

variable (hμ : First μ) (hν : First ν)
include hμ hν

lemma line_bdd (he : ‖e‖ = 1) :
    BddAbove (range fun p : Scalar => |gap μ ν (fun x => p.f ⟪x,e⟫)|) :=
  ⟨transport μ ν,forall_mem_range.mpr fun p => gap_le hμ hν (p.probe he)⟩

lemma scalar_le (he : ‖e‖ = 1) (p : Scalar) :
    |gap μ ν (fun x => p.f ⟪x,e⟫)| ≤ line μ ν e := le_ciSup (line_bdd hμ hν he) p

lemma line_nn (he : ‖e‖ = 1) : 0 ≤ line μ ν e :=
  (abs_nonneg _).trans (scalar_le hμ hν he default)

lemma line_le (he : ‖e‖ = 1) : line μ ν e ≤ transport μ ν :=
  ciSup_le fun p => gap_le hμ hν (p.probe he)

lemma line_peak (he : ‖e‖ = 1) : line μ ν e ≤ peak μ ν := by
  have hb : BddAbove (range fun v : sphere (0:Space d) 1 => line μ ν v.val) :=
    ⟨transport μ ν,forall_mem_range.mpr fun v => line_le hμ hν (by simp)⟩
  exact le_ciSup hb (⟨e,by simpa using he⟩ : sphere (0:Space d) 1)

lemma line_int (he : ‖e‖ = 1) :
    Integrable (fun g : Orth d => line μ ν (turn g e)^2) (orthHaar d) := by
  have hu (g : Orth d) : ‖turn g e‖ = 1 := by simp [he]
  have hc {ρ : Measure (Space d)} (hr : First ρ) (p : Scalar) :
      Continuous (fun g => ∫ x, p.f ⟪x,turn g e⟫ ∂ρ) :=
    continuous_of_dominated (fun g => by fun_prop)
      (fun g => ae_of_all _ fun x => (p.probe (hu g)).bound x) hr
      (ae_of_all _ fun x => by fun_prop)
  have hl : LowerSemicontinuous (fun g => line μ ν (turn g e)) :=
    lowerSemicontinuous_ciSup
      (f := fun p g => |gap μ ν (fun x => Scalar.f p ⟪x,turn g e⟫)|)
      (fun g => line_bdd hμ hν (hu g)) fun p =>
        ((hc hμ p).sub (hc hν p)).abs.lowerSemicontinuous
  refine Integrable.of_bound (hl.measurable.pow_const 2).aestronglyMeasurable
    (peak μ ν ^ 2) (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (line_nn hμ hν (hu _)) (line_peak hμ hν (hu _)) _

variable [NeZero d]

lemma peak_nn : 0 ≤ peak μ ν :=
  (line_nn hμ hν (norm_e0 d)).trans (line_peak hμ hν (norm_e0 d))

lemma rms_peak : rms μ ν ≤ peak μ ν := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨peak_nn hμ hν,(integral_mono (line_int hμ hν (norm_e0 d))
    (integrable_const (peak μ ν ^ 2)) fun g => ?_).trans_eq (by simp)⟩
  have he : ‖turn g (e0 d)‖ = 1 := by simp [norm_e0]
  exact pow_le_pow_left₀ (line_nn hμ hν he) (line_peak hμ hν he) _

end TruthMines.CramerWold
