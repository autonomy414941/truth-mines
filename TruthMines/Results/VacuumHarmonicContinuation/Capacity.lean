module

public import TruthMines.Results.VacuumHarmonicContinuation.MeanSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite prefixes and their two weighted energies -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s r B T' A k : ℝ}
  {x y : Vec3} {f : ℝ → ℝ}

def strip (R T' : ℝ) := {p | p ∈ outer R ∧ p 0 ≤ T'}

theorem strip_compact (R : ℝ) {T' : ℝ} (ht : T' < 0) : IsCompact (strip R T') := by
  let d : Set (ℝ × Vec3) := {z | z.1 ∈ Icc (-R) T' ∧ ‖z.2‖ ≤ 2*(-z.1)}
  have hd : IsCompact d := by
    refine ((show IsCompact (Icc (-R) T') from isCompact_Icc).prod (isCompact_closedBall (0 : Vec3) (2*R))).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_fst).inter
        (isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.neg))) ?_
    intro z hz
    refine ⟨hz.1,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith only [hz.1.1,hz.2]
  have he : strip R T' = (fun z : ℝ × Vec3 => point z.1 z.2) '' d := by
    ext p
    refine ⟨fun h => ⟨(p 0,space p),⟨⟨h.1.1,h.2⟩,h.1.2.2⟩,point_self p⟩,?_⟩
    rintro ⟨⟨t,x⟩,h,rfl⟩
    exact ⟨point_outer ⟨h.1.1,h.1.2.trans_lt ht⟩ (ball_iff.mpr h.2),h.1.2⟩
  rw [he]
  exact hd.image point_cont

theorem Patch.first_bound (b : Patch g U R Λ) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ strip R (-R/2), mag g n p ≤ C := by
  have h := strip_compact R (show -R/2 < 0 by linarith only [b.positive])
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn ((mag_cont b.geo n).mono
    (fun _ hp => b.mem hp.1))
  refine ⟨max 1 C,le_max_left _ _,fun p hp => ?_⟩
  exact (le_abs_self _).trans ((hC p hp).trans (le_max_right _ _))

/-- The same scale A covers both the fourth and the fifth jet. -/
structure Capacity (g : Sym2Field4) (R T' A : ℝ) : Prop where
  term : T' ∈ times R
  large : 2 + R ≤ A
  fourth : ∀ t ∈ Icc (-R) T', spent g 4 3 t ≤ A^4
  fifth : ∀ t ∈ Icc (-R) T', spent g 5 6 t ≤ A^8

def zoom (A d : ℝ) := Real.sqrt (Real.sqrt (A^4 / d^3))

def span (k : ℝ) := (k^2)⁻¹

theorem span_pos (hk : 0 < k) : 0 < span k := inv_pos.mpr (by positivity)

structure Scale (A d k : ℝ) : Prop where
  big : 1 ≤ k
  power : A^4 ≤ k^4*d^3

theorem Scale.pos {d : ℝ} (h : Scale A d k) : 0 < k := zero_lt_one.trans_le h.big

theorem Scale.mono {d u : ℝ} (h : Scale A d k) (hd : 0 ≤ d) (he : d ≤ u) :
    Scale A u k :=
  ⟨h.big,h.power.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hd he 3) (by positivity))⟩

theorem zoom_eq {d : ℝ} (hd : 0 < d) : zoom A d ^ 4 * d^3 = A^4 := by
  rw [zoom,show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (show 0 ≤ A^4/d^3 by positivity),div_mul_cancel₀ _ (pow_pos hd 3).ne']

theorem Scale.short {d : ℝ} (h : Scale A d k) (ha : 2 + R ≤ A)
    (hd : 0 < d) (hr : d ≤ R) : span k ≤ R/2 := by
  have hk := h.pos
  refine le_trans ?_ (show d/2 ≤ R/2 by linarith)
  rw [span,inv_le_iff_one_le_mul₀ (by positivity)]
  apply (sq_le_sq₀ zero_le_one (by positivity)).mp
  apply le_of_mul_le_mul_left _ hd
  have hv := pow_le_pow_left₀ (show 0 ≤ 2+d by positivity)
    (show 2+d ≤ A by linarith) 4
  nlinarith only [hv.trans h.power,sq_nonneg d,pow_nonneg hd.le 3,pow_nonneg hd.le 4,hd]

theorem zoom_scale {d : ℝ} (ha : 2 + R ≤ A) (hd : 0 < d) (hr : d ≤ R) :
    Scale A d (zoom A d) := by
  have he := zoom_eq (A := A) hd
  refine ⟨?_,he.ge⟩
  apply (pow_le_pow_iff_left₀ zero_le_one (show 0 ≤ zoom A d from Real.sqrt_nonneg _) (by decide : 4 ≠ 0)).mp
  apply le_of_mul_le_mul_right _ (show 0 < d^3 by positivity)
  rw [he,one_pow,one_mul]
  refine (pow_le_pow_left₀ hd.le (show d ≤ A by linarith) 3).trans ?_
  exact pow_le_pow_right₀ (by linarith : 1 ≤ A) (by decide)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
