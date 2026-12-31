module

public import TruthMines.Results.VacuumBlackLensNonexistence.Statement
public import TruthMines.Results.VacuumBlackLensNonexistence.LensTopology
public import TruthMines.Results.VacuumBlackLensNonexistence.WitnessBase
public import Mathlib.Geometry.Manifold.Instances.Sphere
import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.GlobalMaximum
import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full `SmoothVacuumBlackHoleExterior` witnesses (`a = 0` and `a = 1`)

Constructs `mpWitness a ha : SmoothVacuumBlackHoleExterior` for both `a = 0`
(5D Schwarzschild–Tangherlini, `κ = 1 > 0`) and `a = 1` (5D extremal equal-spin
Myers–Perry, `κ = 0`), establishing all strengthened V2 spacetime hypotheses:

1. Global hyperbolicity of `ℰ = {r > 1}` (`mpExterior_stronglyCausal` and
   `mpExterior_compactDiamonds`, via exact unified radial/speed causal-cone bounds
   and `GeodesicExponential.exists_compact_weight_graph`).
2. Simple connectedness `SimplyConnectedSpace ℰ` (`mpExterior_simplyConnected`).
3. Closed connected partial Cauchy slice `Σ = {x₀ = 0, r ≥ 1}` with smooth embedded
   `SpacelikeMarking` on `Σ ∩ ℰ` and empty torus-fixed-point set `axis_corners_finite`.
4. Full 4D future event horizon `ℋ⁺ ≃ ℝ × S³` as an intrinsic `KillingHorizon`
   (`HorizonGeometry.lean`) with constant surface gravity `κ` everywhere on `ℋ⁺`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ContDiff Manifold BigOperators Topology
open Set Filter Bundle Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.MyersPerryRigidity

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-- Dimensional witness `finrank ℝ Vec4 = 3 + 1` providing the standard smooth `3`-manifold
structure `ChartedSpace Vec3 S3` on `S³ ⊂ ℝ⁴`. -/
instance instFactFinrankVec4 : Fact (Module.finrank ℝ Vec4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Connectedness of the unit three-sphere `S³ ⊂ ℝ⁴`. -/
instance instConnectedSpaceS3 : ConnectedSpace S3 := by
  have hrank : (1 : Cardinal) < Module.rank ℝ Vec4 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact isConnected_iff_connectedSpace.mp (isConnected_sphere hrank (0 : Vec4) zero_le_one)

/-! ## Section 1: Global causal-cone bounds and strong causality on `ℰ = {r > 1}` -/

section GlobalHyperbolicity

/-- Unified pointwise causal-cone bounds on `ℰ = {r > 1}` for both `a = 0` and `a = 1`:
every future-causal vector `u` at `p` with `1 < r p.1` satisfies
`0 ≤ u 0`, `|dr| ≤ 2 u 0`, `dr ≤ 2 (r - 1) u 0`, and `|u k| ≤ 3 u 0` for all `k`. -/
lemma mpExterior_causal_vec_bounds (a : ℝ) (ha : a = 0 ∨ a = 1) {p : mpOpen}
    (hp : 1 < r p.1) {u : Coord5}
    (hc : (mpMetric a).FutureCausalAt ((mpTimeOrient a).field p) u) :
    0 ≤ u 0 ∧
    -(2 * u 0) ≤ Ref.n p.1 ⬝ᵥ u ∧
    Ref.n p.1 ⬝ᵥ u ≤ 2 * u 0 ∧
    Ref.n p.1 ⬝ᵥ u ≤ 2 * (r p.1 - 1) * u 0 ∧
    ∀ k : Fin 5, |u k| ≤ 3 * u 0 := by
  have hx : 0 < r p.1 := by linarith
  have hle : form (reference a a p.1) u u ≤ 0 := by
    rw [← matCLM_apply]; exact hc.1
  have hor : form (reference a a p.1) (mpTimeVec a p.1) u ≤ 0 := by
    rw [← matCLM_apply]; exact hc.2
  rw [form_mpTimeVec a hx] at hor
  have ht : 0 ≤ u 0 := by linarith
  let t : ℝ := u 0
  let dr : ℝ := Ref.n p.1 ⬝ᵥ u
  let sp : ℝ := Ref.spin a a p.1 ⬝ᵥ u
  let d1 : ℝ := Ref.dn p.1 1 ⬝ᵥ u
  let d2 : ℝ := Ref.dn p.1 2 ⬝ᵥ u
  let d3 : ℝ := Ref.dn p.1 3 ⬝ᵥ u
  let d4 : ℝ := Ref.dn p.1 4 ⬝ᵥ u
  let S : ℝ := d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have hdv : Ref.dv p.1 ⬝ᵥ u = t + dr := Ref.dv_apply p.1 u
  have heval : -(t + dr) ^ 2 + 2 * dr * (t + dr - sp) + (r p.1 ^ 2 + a ^ 2) * S +
      (Ref.mass a a / (r p.1 ^ 2 + a ^ 2)) * (t + dr - sp) ^ 2 ≤ 0 := by
    rw [Ref.evaluate, omega_equal a hx, hdv] at hle
    have : -(t + dr) * (t + dr) + dr * (t + dr - sp) + (t + dr - sp) * dr +
        (r p.1 ^ 2 + a ^ 2) * (d1 * d1 + d2 * d2) +
        (r p.1 ^ 2 + a ^ 2) * (d3 * d3 + d4 * d4) +
        Ref.mass a a / (r p.1 ^ 2 + a ^ 2) * ((t + dr - sp) * (t + dr - sp)) =
      -(t + dr) ^ 2 + 2 * dr * (t + dr - sp) + (r p.1 ^ 2 + a ^ 2) * S +
        (Ref.mass a a / (r p.1 ^ 2 + a ^ 2)) * (t + dr - sp) ^ 2 := by
      dsimp [S]; ring
    linarith
  have hspatial_sq : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 = dr ^ 2 + r p.1 ^ 2 * S := by
    have hdk (k : Fin 5) : r p.1 * (Ref.dn p.1 k ⬝ᵥ u) = u k - Ref.n p.1 k * dr := by
      dsimp [dr]; rw [Ref.dn_apply]; field_simp [hx.ne']
    have hdr_exp : dr = Ref.n p.1 1 * u 1 + Ref.n p.1 2 * u 2 +
        Ref.n p.1 3 * u 3 + Ref.n p.1 4 * u 4 := by
      simp [dr, dotProduct, Fin.sum_univ_five, Ref.n_time]
    have hu := Ref.unit hx
    have h1 := hdk 1; have h2 := hdk 2; have h3 := hdk 3; have h4 := hdk 4
    dsimp [S, d1, d2, d3, d4]
    linear_combination
      -(r p.1 * d1 + (u 1 - Ref.n p.1 1 * dr)) * h1 -
      (r p.1 * d2 + (u 2 - Ref.n p.1 2 * dr)) * h2 -
      (r p.1 * d3 + (u 3 - Ref.n p.1 3 * dr)) * h3 -
      (r p.1 * d4 + (u 4 - Ref.n p.1 4 * dr)) * h4 -
      2 * dr * hdr_exp - dr ^ 2 * hu
  have hcore : -(2 * t) ≤ dr ∧ dr ≤ 2 * t ∧ dr ≤ 2 * (r p.1 - 1) * t ∧ r p.1 ^ 2 * S ≤ t ^ 2 := by
    rcases ha with rfl | rfl
    · have hsp0 : sp = 0 := by simp [sp, Ref.spin_apply]
      rw [hsp0] at heval
      have hm : Ref.mass 0 0 = 1 := by unfold Ref.mass; norm_num
      rw [hm] at heval
      have hr2_pos : 0 < r p.1 ^ 2 := by positivity
      have hr21_pos : 0 < r p.1 ^ 2 + 1 := by positivity
      have hquad : ((r p.1 ^ 2 + 1) * dr - (r p.1 ^ 2 - 1) * t) * (dr + t) ≤ 0 := by
        have hSterm : 0 ≤ (r p.1 ^ 2 + 0 ^ 2) * S := by positivity
        have h1 : -(t + dr) ^ 2 + 2 * dr * (t + dr - 0) + (1 / (r p.1 ^ 2 + 0 ^ 2)) * (t + dr - 0) ^ 2 ≤ 0 := by
          linarith
        have h2 : r p.1 ^ 2 * (-(t + dr) ^ 2 + 2 * dr * (t + dr - 0) +
            (1 / (r p.1 ^ 2 + 0 ^ 2)) * (t + dr - 0) ^ 2) =
            ((r p.1 ^ 2 + 1) * dr - (r p.1 ^ 2 - 1) * t) * (dr + t) := by
          field_simp [hx.ne']; ring
        have h3 := mul_nonpos_of_nonneg_of_nonpos hr2_pos.le h1
        linarith
      have hlow : -t ≤ dr := by
        by_contra hlt; push Not at hlt
        have h1 : dr + t < 0 := by linarith
        have h2a : (r p.1 ^ 2 + 1) * dr < (r p.1 ^ 2 + 1) * (-t) :=
          mul_lt_mul_of_pos_left hlt hr21_pos
        have h2b : (r p.1 ^ 2 + 1) * (-t) ≤ (r p.1 ^ 2 - 1) * t := by
          have : 0 ≤ 2 * r p.1 ^ 2 * t := by positivity
          linarith
        have h2 : (r p.1 ^ 2 + 1) * dr - (r p.1 ^ 2 - 1) * t < 0 := by linarith
        have h3 := mul_pos_of_neg_of_neg h2 h1
        linarith
      have hup : (r p.1 ^ 2 + 1) * dr ≤ (r p.1 ^ 2 - 1) * t := by
        by_contra hgt; push Not at hgt
        have h1 : 0 < (r p.1 ^ 2 + 1) * dr - (r p.1 ^ 2 - 1) * t := by linarith
        have hr_sub : 0 ≤ r p.1 ^ 2 - 1 := by nlinarith
        have h2a : 0 ≤ (r p.1 ^ 2 - 1) * t := mul_nonneg hr_sub ht
        have h2b : 0 < (r p.1 ^ 2 + 1) * dr := by linarith
        have hdr_pos : 0 < dr := pos_of_mul_pos_right h2b hr21_pos.le
        have h2 : 0 < dr + t := by linarith
        have h3 := mul_pos h1 h2
        linarith
      refine ⟨by linarith, ?_, ?_, ?_⟩
      · have hcmp1 : r p.1 ^ 2 - 1 ≤ 2 * (r p.1 ^ 2 + 1) := by nlinarith
        have hmul1 : (r p.1 ^ 2 - 1) * t ≤ (r p.1 ^ 2 + 1) * (2 * t) := by
          have := mul_le_mul_of_nonneg_right hcmp1 ht; linarith
        exact le_of_mul_le_mul_left (hup.trans hmul1) hr21_pos
      · have hcmp : r p.1 ^ 2 - 1 ≤ 2 * (r p.1 - 1) * (r p.1 ^ 2 + 1) := by
          have hfac : 2 * (r p.1 - 1) * (r p.1 ^ 2 + 1) - (r p.1 ^ 2 - 1) =
              (r p.1 - 1) * (2 * r p.1 ^ 2 - r p.1 + 1) := by ring
          have hpos2 : 0 ≤ 2 * r p.1 ^ 2 - r p.1 + 1 := by nlinarith
          have hprod : 0 ≤ (r p.1 - 1) * (2 * r p.1 ^ 2 - r p.1 + 1) :=
            mul_nonneg (by linarith) hpos2
          linarith
        have hmul2 : (r p.1 ^ 2 - 1) * t ≤ (r p.1 ^ 2 + 1) * (2 * (r p.1 - 1) * t) := by
          have := mul_le_mul_of_nonneg_right hcmp ht; linarith
        exact le_of_mul_le_mul_left (hup.trans hmul2) hr21_pos
      · have hmass_nn : 0 ≤ (1 / (r p.1 ^ 2 + 0 ^ 2)) * (t + dr - 0) ^ 2 := by positivity
        have hrew : -(t + dr) ^ 2 + 2 * dr * (t + dr - 0) + (r p.1 ^ 2 + 0 ^ 2) * S =
            dr ^ 2 - t ^ 2 + r p.1 ^ 2 * S := by ring
        linarith [sq_nonneg dr]
    · have hsp_cs : sp ^ 2 ≤ S := by
        have hsp_eq : sp = Ref.n p.1 1 * d2 - Ref.n p.1 2 * d1 +
            Ref.n p.1 3 * d4 - Ref.n p.1 4 * d3 := by
          simp [sp, Ref.spin_apply, d1, d2, d3, d4]; ring
        have hu := Ref.unit hx
        have hlag : (Ref.n p.1 1 ^ 2 + Ref.n p.1 2 ^ 2 + Ref.n p.1 3 ^ 2 + Ref.n p.1 4 ^ 2) *
            (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2) - sp ^ 2 =
            (Ref.n p.1 1 * d1 + Ref.n p.1 2 * d2) ^ 2 +
            (Ref.n p.1 3 * d3 + Ref.n p.1 4 * d4) ^ 2 +
            (Ref.n p.1 1 * d3 + Ref.n p.1 4 * d2) ^ 2 +
            (Ref.n p.1 1 * d4 - Ref.n p.1 3 * d2) ^ 2 +
            (Ref.n p.1 2 * d3 - Ref.n p.1 4 * d1) ^ 2 +
            (Ref.n p.1 2 * d4 + Ref.n p.1 3 * d1) ^ 2 := by
          rw [hsp_eq]; ring
        have hnn : 0 ≤ (Ref.n p.1 1 ^ 2 + Ref.n p.1 2 ^ 2 + Ref.n p.1 3 ^ 2 + Ref.n p.1 4 ^ 2) *
            (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2) - sp ^ 2 := by
          rw [hlag]; positivity
        dsimp [S]
        rw [hu, one_mul] at hnn
        linarith
      have hr2S : r p.1 ^ 2 * S ≤ t ^ 2 := by
        have hmass_nn : 0 ≤ (Ref.mass 1 1 / (r p.1 ^ 2 + 1 ^ 2)) * (t + dr - sp) ^ 2 := by
          unfold Ref.mass; positivity
        have hrew : -(t + dr) ^ 2 + 2 * dr * (t + dr - sp) + (r p.1 ^ 2 + 1 ^ 2) * S =
            (dr - sp) ^ 2 - t ^ 2 + r p.1 ^ 2 * S + (S - sp ^ 2) := by ring
        linarith [sq_nonneg (dr - sp)]
      have hm : Ref.mass 1 1 = 4 := by unfold Ref.mass; norm_num
      rw [hm] at heval
      have hRa : 0 < r p.1 ^ 2 + 1 := by positivity
      have hmul : (r p.1 ^ 2 + 1) * (-(t + dr) ^ 2 + 2 * dr * (t + dr - sp)) +
          (r p.1 ^ 2 + 1) ^ 2 * sp ^ 2 + 4 * (t + dr - sp) ^ 2 ≤ 0 := by
        have hspS : (r p.1 ^ 2 + 1 ^ 2) * sp ^ 2 ≤ (r p.1 ^ 2 + 1 ^ 2) * S :=
          mul_le_mul_of_nonneg_left hsp_cs (by positivity)
        have h1 : -(t + dr) ^ 2 + 2 * dr * (t + dr - sp) + (r p.1 ^ 2 + 1) * sp ^ 2 +
            (4 / (r p.1 ^ 2 + 1)) * (t + dr - sp) ^ 2 ≤ 0 := by
          linarith
        have h2 : (r p.1 ^ 2 + 1) * (-(t + dr) ^ 2 + 2 * dr * (t + dr - sp) + (r p.1 ^ 2 + 1) * sp ^ 2 +
            (4 / (r p.1 ^ 2 + 1)) * (t + dr - sp) ^ 2) =
            (r p.1 ^ 2 + 1) * (-(t + dr) ^ 2 + 2 * dr * (t + dr - sp)) +
            (r p.1 ^ 2 + 1) ^ 2 * sp ^ 2 + 4 * (t + dr - sp) ^ 2 := by
          field_simp [hRa.ne']
        have h3 := mul_nonpos_of_nonneg_of_nonpos hRa.le h1
        linarith
      let A : ℝ := (r p.1 ^ 2 + 1) ^ 2 + 4
      have hA_pos : 0 < A := by dsimp [A]; positivity
      have hQ_ident : A * ((r p.1 ^ 2 + 1) * (-(t + dr) ^ 2 + 2 * dr * (t + dr - sp)) +
          (r p.1 ^ 2 + 1) ^ 2 * sp ^ 2 + 4 * (t + dr - sp) ^ 2) =
          (A * sp - ((r p.1 ^ 2 + 5) * dr + 4 * t)) ^ 2 +
          (r p.1 ^ 2 + 1) * (r p.1 ^ 2 * (r p.1 ^ 2 + 5) * dr ^ 2 + 8 * r p.1 ^ 2 * t * dr -
            (r p.1 ^ 2 - 1) ^ 2 * t ^ 2) := by
        dsimp [A]; ring
      have hQ : r p.1 ^ 2 * (r p.1 ^ 2 + 5) * dr ^ 2 + 8 * r p.1 ^ 2 * t * dr -
          (r p.1 ^ 2 - 1) ^ 2 * t ^ 2 ≤ 0 := by
        have hA_mul := mul_nonpos_of_nonneg_of_nonpos hA_pos.le hmul
        have hsq := sq_nonneg (A * sp - ((r p.1 ^ 2 + 5) * dr + 4 * t))
        have hprod : (r p.1 ^ 2 + 1) * (r p.1 ^ 2 * (r p.1 ^ 2 + 5) * dr ^ 2 + 8 * r p.1 ^ 2 * t * dr -
            (r p.1 ^ 2 - 1) ^ 2 * t ^ 2) ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_right hprod hRa
      have hlow : -(2 * t) ≤ dr := by
        by_contra hlt; push Not at hlt
        have hrew : r p.1 ^ 2 * (r p.1 ^ 2 + 5) * dr ^ 2 + 8 * r p.1 ^ 2 * t * dr -
            (r p.1 ^ 2 - 1) ^ 2 * t ^ 2 =
            r p.1 ^ 2 * (r p.1 ^ 2 + 5) * (dr + 2 * t) ^ 2 -
            4 * r p.1 ^ 2 * (r p.1 ^ 2 + 3) * t * (dr + 2 * t) +
            (3 * r p.1 ^ 4 + 6 * r p.1 ^ 2 - 1) * t ^ 2 := by ring
        have h1 : 0 < (dr + 2 * t) ^ 2 := sq_pos_of_neg (by linarith)
        have h2a : 0 ≤ 4 * r p.1 ^ 2 * (r p.1 ^ 2 + 3) * t * (-(dr + 2 * t)) :=
          mul_nonneg (by positivity) (by linarith)
        have h2 : 0 ≤ -(4 * r p.1 ^ 2 * (r p.1 ^ 2 + 3) * t * (dr + 2 * t)) := by linarith
        have h3a : 0 ≤ 3 * r p.1 ^ 4 + 6 * r p.1 ^ 2 - 1 := by
          have hr2 : 1 ≤ r p.1 ^ 2 := by nlinarith only [hp]
          nlinarith only [hr2]
        have h3 : 0 ≤ (3 * r p.1 ^ 4 + 6 * r p.1 ^ 2 - 1) * t ^ 2 :=
          mul_nonneg h3a (sq_nonneg t)
        have h4 : 0 < r p.1 ^ 2 * (r p.1 ^ 2 + 5) * (dr + 2 * t) ^ 2 :=
          mul_pos (by positivity) h1
        linarith
      have hup : dr ≤ 2 * t := by
        by_contra hgt; push Not at hgt
        have h1 : 4 * t ^ 2 < dr ^ 2 := by nlinarith only [hgt, ht]
        have hcoef : (r p.1 ^ 2 - 1) ^ 2 ≤ 4 * r p.1 ^ 2 * (r p.1 ^ 2 + 5) := by
          have hdiff : 4 * r p.1 ^ 2 * (r p.1 ^ 2 + 5) - (r p.1 ^ 2 - 1) ^ 2 =
              3 * r p.1 ^ 4 + 22 * r p.1 ^ 2 - 1 := by ring
          have hr2 : 1 ≤ r p.1 ^ 2 := by nlinarith only [hp]
          nlinarith only [hdiff, hr2]
        have hr5 : 0 < r p.1 ^ 2 * (r p.1 ^ 2 + 5) := by positivity
        have h2a : (r p.1 ^ 2 - 1) ^ 2 * t ^ 2 ≤ r p.1 ^ 2 * (r p.1 ^ 2 + 5) * (4 * t ^ 2) := by
          have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg t); linarith
        have h2b : r p.1 ^ 2 * (r p.1 ^ 2 + 5) * (4 * t ^ 2) < r p.1 ^ 2 * (r p.1 ^ 2 + 5) * dr ^ 2 :=
          mul_lt_mul_of_pos_left h1 hr5
        have h3 : 0 ≤ 8 * r p.1 ^ 2 * t * dr := by
          have : 0 < dr := by linarith
          positivity
        linarith
      have hbar : dr ≤ 2 * (r p.1 - 1) * t := by
        by_contra hgt; push Not at hgt
        have h0 : 0 ≤ 2 * (r p.1 - 1) * t := mul_nonneg (by linarith) ht
        have h1 : 4 * (r p.1 - 1) ^ 2 * t ^ 2 < dr ^ 2 := by nlinarith only [hgt, h0]
        have h2 : (r p.1 + 1) ^ 2 ≤ 4 * r p.1 ^ 2 * (r p.1 ^ 2 + 5) := by
          have hdiff : 4 * r p.1 ^ 2 * (r p.1 ^ 2 + 5) - (r p.1 + 1) ^ 2 =
              4 * r p.1 ^ 4 + 19 * r p.1 ^ 2 - 2 * r p.1 - 1 := by ring
          have hr2 : 1 ≤ r p.1 ^ 2 := by nlinarith only [hp]
          nlinarith only [hdiff, hr2, hp]
        have hr5 : 0 < r p.1 ^ 2 * (r p.1 ^ 2 + 5) := by positivity
        have h3a : (r p.1 - 1) ^ 2 * (r p.1 + 1) ^ 2 * t ^ 2 ≤
            r p.1 ^ 2 * (r p.1 ^ 2 + 5) * (4 * (r p.1 - 1) ^ 2 * t ^ 2) := by
          have := mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg (r p.1 - 1)) (sq_nonneg t))
          linarith
        have h3b := mul_lt_mul_of_pos_left h1 hr5
        have h3 : (r p.1 ^ 2 - 1) ^ 2 * t ^ 2 < r p.1 ^ 2 * (r p.1 ^ 2 + 5) * dr ^ 2 := by
          have hfac : (r p.1 ^ 2 - 1) ^ 2 * t ^ 2 = (r p.1 - 1) ^ 2 * (r p.1 + 1) ^ 2 * t ^ 2 := by ring
          linarith
        have h4 : 0 ≤ 8 * r p.1 ^ 2 * t * dr := by
          have : 0 < dr := by linarith
          positivity
        linarith
      exact ⟨hlow, hup, hbar, hr2S⟩
  refine ⟨ht, hcore.1, hcore.2.1, hcore.2.2.1, fun k => ?_⟩
  have hsum_le : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 ≤ 5 * t ^ 2 := by
    rw [hspatial_sq]
    have hdr_sq : dr ^ 2 ≤ 4 * t ^ 2 := by nlinarith only [hcore.1, hcore.2.1]
    linarith [hcore.2.2.2]
  have ht' : 0 ≤ t := ht
  fin_cases k
  · change |u 0| ≤ 3 * u 0; rw [abs_of_nonneg ht]; linarith
  · change |u 1| ≤ 3 * t
    have h1 : u 1 ^ 2 ≤ 9 * t ^ 2 := by linarith [sq_nonneg (u 2), sq_nonneg (u 3), sq_nonneg (u 4), sq_nonneg t]
    rw [abs_le]; constructor <;> nlinarith only [h1, ht']
  · change |u 2| ≤ 3 * t
    have h2 : u 2 ^ 2 ≤ 9 * t ^ 2 := by linarith [sq_nonneg (u 1), sq_nonneg (u 3), sq_nonneg (u 4), sq_nonneg t]
    rw [abs_le]; constructor <;> nlinarith only [h2, ht']
  · change |u 3| ≤ 3 * t
    have h3 : u 3 ^ 2 ≤ 9 * t ^ 2 := by linarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 4), sq_nonneg t]
    rw [abs_le]; constructor <;> nlinarith only [h3, ht']
  · change |u 4| ≤ 3 * t
    have h4 : u 4 ^ 2 ≤ 9 * t ^ 2 := by linarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3), sq_nonneg t]
    rw [abs_le]; constructor <;> nlinarith only [h4, ht']

/-- Quantitative bounds along a single future-causal piece staying inside `ℰ = {r > 1}`. -/
lemma mpExterior_causalPiece_bounds (a : ℝ) (ha : a = 0 ∨ a = 1) {p q : mpOpen}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p q)
    (hc : c.IsFutureCausal (mpTimeOrient a))
    (himg : ∀ t ∈ Icc c.start c.finish, 1 < r (c.curve t).1) :
    ∀ t ∈ Icc c.start c.finish,
      p.1 0 ≤ (c.curve t).1 0 ∧
      (c.curve t).1 0 ≤ q.1 0 ∧
      ‖(c.curve t).1 - p.1‖ ≤ 3 * ((c.curve t).1 0 - p.1 0) ∧
      r (c.curve t).1 - 2 * (c.curve t).1 0 ≤ r p.1 - 2 * p.1 0 ∧
      (r q.1 - 1) * Real.exp (-2 * q.1 0) ≤ (r (c.curve t).1 - 1) * Real.exp (-2 * (c.curve t).1 0) := by
  have hval_diff : ∀ s ∈ Icc c.start c.finish,
      HasDerivAt (fun τ => (c.curve τ).1) (curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve s) s := by
    intro s hs
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) c.curve s :=
      (c.smooth s hs).mdifferentiableAt (by simp)
    have hvd : DifferentiableAt ℝ (fun τ => (c.curve τ).1) s :=
      (((contMDiff_subtype_val (U := mpOpen) (n := ∞)).mdifferentiable (by simp) (c.curve s)).comp
        s hmd).differentiableAt
    rw [curveVelocity, mfderiv_real_mpOpen_eq_deriv s hvd]
    exact hvd.hasDerivAt
  have hcoord_deriv : ∀ k : Fin 5, ∀ s ∈ Icc c.start c.finish,
      HasDerivAt (fun τ => (c.curve τ).1 k) (curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve s k) s :=
    fun k s hs => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).hasFDerivAt.comp_hasDerivAt
      s (hval_diff s hs)
  have hr_deriv : ∀ s ∈ Icc c.start c.finish,
      HasDerivAt (fun τ => r (c.curve τ).1)
        (Ref.n (c.curve s).1 ⬝ᵥ curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve s) s := by
    intro s hs
    have hpos : 0 < r (c.curve s).1 := by linarith [himg s hs]
    exact (hasFDerivAt_r hpos).comp_hasDerivAt s (hval_diff s hs)
  have hmono_t : MonotoneOn (fun s => (c.curve s).1 0) (Icc c.start c.finish) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (hcoord_deriv 0 s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hcoord_deriv 0 s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    have hmem := interior_subset hs
    rw [(hcoord_deriv 0 s hmem).deriv]
    exact (mpExterior_causal_vec_bounds a ha (himg s hmem) (hc s hmem).1).1
  have hmono_plus (k : Fin 5) :
      MonotoneOn (fun s => (c.curve s).1 k + 3 * (c.curve s).1 0) (Icc c.start c.finish) := by
    have hd : ∀ s ∈ Icc c.start c.finish,
        HasDerivAt (fun τ => (c.curve τ).1 k + 3 * (c.curve τ).1 0)
          (curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve s k +
            3 * curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve s 0) s :=
      fun s hs => (hcoord_deriv k s hs).fun_add ((hcoord_deriv 0 s hs).const_mul 3)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    have hmem := interior_subset hs
    rw [(hd s hmem).deriv]
    have hbd := (mpExterior_causal_vec_bounds a ha (himg s hmem) (hc s hmem).1).2.2.2.2 k
    linarith [(abs_le.mp hbd).1]
  have hmono_minus (k : Fin 5) :
      MonotoneOn (fun s => 3 * (c.curve s).1 0 - (c.curve s).1 k) (Icc c.start c.finish) := by
    have hd : ∀ s ∈ Icc c.start c.finish,
        HasDerivAt (fun τ => 3 * (c.curve τ).1 0 - (c.curve τ).1 k)
          (3 * curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve s 0 -
            curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve s k) s :=
      fun s hs => ((hcoord_deriv 0 s hs).const_mul 3).fun_sub (hcoord_deriv k s hs)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    have hmem := interior_subset hs
    rw [(hd s hmem).deriv]
    have hbd := (mpExterior_causal_vec_bounds a ha (himg s hmem) (hc s hmem).1).2.2.2.2 k
    linarith [(abs_le.mp hbd).2]
  have hanti_r : AntitoneOn (fun s => r (c.curve s).1 - 2 * (c.curve s).1 0) (Icc c.start c.finish) := by
    have hd : ∀ s ∈ Icc c.start c.finish,
        HasDerivAt (fun τ => r (c.curve τ).1 - 2 * (c.curve τ).1 0)
          (Ref.n (c.curve s).1 ⬝ᵥ curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve s -
            2 * curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve s 0) s :=
      fun s hs => (hr_deriv s hs).fun_sub ((hcoord_deriv 0 s hs).const_mul 2)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    have hmem := interior_subset hs
    rw [(hd s hmem).deriv]
    have hbd := (mpExterior_causal_vec_bounds a ha (himg s hmem) (hc s hmem).1).2.2.1
    linarith
  have hanti_bar :
      AntitoneOn (fun s => (r (c.curve s).1 - 1) * Real.exp (-2 * (c.curve s).1 0))
        (Icc c.start c.finish) := by
    have hd : ∀ s ∈ Icc c.start c.finish,
        HasDerivAt (fun τ => (r (c.curve τ).1 - 1) * Real.exp (-2 * (c.curve τ).1 0))
          ((Ref.n (c.curve s).1 ⬝ᵥ curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve s -
            2 * (r (c.curve s).1 - 1) * curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve s 0) *
            Real.exp (-2 * (c.curve s).1 0)) s := by
      intro s hs
      have h1 : HasDerivAt (fun τ => r (c.curve τ).1 - 1)
          (Ref.n (c.curve s).1 ⬝ᵥ curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve s) s :=
        (hr_deriv s hs).sub_const 1
      have h2 : HasDerivAt (fun τ => Real.exp (-2 * (c.curve τ).1 0))
          (Real.exp (-2 * (c.curve s).1 0) * (-2 * curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve s 0)) s :=
        (Real.hasDerivAt_exp _).comp s ((hcoord_deriv 0 s hs).const_mul (-2))
      convert h1.fun_mul h2 using 1
      ring
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    have hmem := interior_subset hs
    rw [(hd s hmem).deriv]
    have hbd := (mpExterior_causal_vec_bounds a ha (himg s hmem) (hc s hmem).1).2.2.2.1
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  intro t ht
  have hstart : c.start ∈ Icc c.start c.finish := left_mem_Icc.mpr c.ordered.le
  have hfin : c.finish ∈ Icc c.start c.finish := right_mem_Icc.mpr c.ordered.le
  have ht1 : p.1 0 ≤ (c.curve t).1 0 := by simpa [c.start_eq] using hmono_t hstart ht ht.1
  have ht2 : (c.curve t).1 0 ≤ q.1 0 := by simpa [c.finish_eq] using hmono_t ht hfin ht.2
  refine ⟨ht1, ht2, ?_, ?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (by linarith)]
    intro k
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have hp1 := hmono_plus k hstart ht ht.1
    have hp2 := hmono_minus k hstart ht ht.1
    dsimp only at hp1 hp2
    rw [c.start_eq] at hp1 hp2
    exact ⟨by linarith, by linarith⟩
  · simpa [c.start_eq] using hanti_r hstart ht ht.1
  · simpa [c.finish_eq] using hanti_bar ht hfin ht.2

/-- Global quantitative bounds on every point of any `CausalChainWithin {r > 1} p q`. -/
lemma mpExterior_causalChain_bounds (a : ℝ) (ha : a = 0 ∨ a = 1) {p q : mpOpen}
    (P : (mpTimeOrient a).CausalChainWithin {x : mpOpen | 1 < r x.1} p q) :
    p.1 0 ≤ q.1 0 ∧
    ‖q.1 - p.1‖ ≤ 3 * (q.1 0 - p.1 0) ∧
    r q.1 - 2 * q.1 0 ≤ r p.1 - 2 * p.1 0 ∧
    (r q.1 - 1) * Real.exp (-2 * q.1 0) ≤ (r p.1 - 1) * Real.exp (-2 * p.1 0) ∧
    ∀ z ∈ P.image,
      p.1 0 ≤ z.1 0 ∧
      z.1 0 ≤ q.1 0 ∧
      ‖z.1 - p.1‖ ≤ 3 * (z.1 0 - p.1 0) ∧
      r z.1 - 2 * z.1 0 ≤ r p.1 - 2 * p.1 0 ∧
      (r q.1 - 1) * Real.exp (-2 * q.1 0) ≤ (r z.1 - 1) * Real.exp (-2 * z.1 0) := by
  induction P with
  | nil hp =>
    refine ⟨le_rfl, by simp, le_rfl, le_rfl, fun z hz => ?_⟩
    have hzp : z = p := by simpa [TimeOrientation.CausalChainWithin.image] using hz
    subst hzp
    exact ⟨le_rfl, le_rfl, by simp, le_rfl, le_rfl⟩
  | @snoc b q prev c hc hi ih =>
    have hpc := mpExterior_causalPiece_bounds a ha c hc hi
    have hfin := hpc c.finish (right_mem_Icc.mpr c.ordered.le)
    rw [c.finish_eq] at hfin
    have hpq0 : p.1 0 ≤ q.1 0 := ih.1.trans hfin.1
    have hpq_norm : ‖q.1 - p.1‖ ≤ 3 * (q.1 0 - p.1 0) := by
      calc ‖q.1 - p.1‖ = ‖(q.1 - b.1) + (b.1 - p.1)‖ := by congr 1; abel
        _ ≤ ‖q.1 - b.1‖ + ‖b.1 - p.1‖ := norm_add_le _ _
        _ ≤ 3 * (q.1 0 - b.1 0) + 3 * (b.1 0 - p.1 0) := add_le_add hfin.2.2.1 ih.2.1
        _ = 3 * (q.1 0 - p.1 0) := by ring
    have hpq_r : r q.1 - 2 * q.1 0 ≤ r p.1 - 2 * p.1 0 := hfin.2.2.2.1.trans ih.2.2.1
    have hstart := hpc c.start (left_mem_Icc.mpr c.ordered.le)
    rw [c.start_eq] at hstart
    have hpq_bar : (r q.1 - 1) * Real.exp (-2 * q.1 0) ≤ (r p.1 - 1) * Real.exp (-2 * p.1 0) :=
      hstart.2.2.2.2.trans ih.2.2.2.1
    refine ⟨hpq0, hpq_norm, hpq_r, hpq_bar, fun z hz => ?_⟩
    rcases (by simpa [TimeOrientation.CausalChainWithin.image] using hz) with hz_prev | ⟨t, ht, rfl⟩
    · have hzb := ih.2.2.2.2 z hz_prev
      exact ⟨hzb.1, hzb.2.1.trans hfin.1, hzb.2.2.1, hzb.2.2.2.1, hstart.2.2.2.2.trans hzb.2.2.2.2⟩
    · have hzt := hpc t ht
      refine ⟨ih.1.trans hzt.1, hzt.2.1, ?_, hzt.2.2.2.1.trans ih.2.2.1, hzt.2.2.2.2⟩
      calc ‖(c.curve t).1 - p.1‖ = ‖((c.curve t).1 - b.1) + (b.1 - p.1)‖ := by congr 1; abel
        _ ≤ ‖(c.curve t).1 - b.1‖ + ‖b.1 - p.1‖ := norm_add_le _ _
        _ ≤ 3 * ((c.curve t).1 0 - b.1 0) + 3 * (b.1 0 - p.1 0) := add_le_add hzt.2.2.1 ih.2.1
        _ = 3 * ((c.curve t).1 0 - p.1 0) := by ring

/-- Strong causality of `ℰ = {r > 1}` for both `a = 0` and `a = 1`. -/
theorem mpExterior_stronglyCausal (a : ℝ) (ha : a = 0 ∨ a = 1) :
    let E : Set mpOpen := {p : mpOpen | 1 < r p.1}
    ∀ x ∈ E, ∀ W : Set mpOpen, IsOpen W → x ∈ W →
      ∃ V : Set mpOpen, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∩ E ∧
        ∀ {p q : mpOpen}, p ∈ V → q ∈ V →
          ∀ P : (mpTimeOrient a).CausalChainWithin E p q, P.image ⊆ W := by
  intro E x hxE W hW hxW
  have hE_open : IsOpen E := isOpen_lt continuous_const (Ref.continuous_r.comp continuous_subtype_val)
  have hWE_open : IsOpen (W ∩ E) := hW.inter hE_open
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hWE_open x ⟨hxW, hxE⟩
  let V : Set mpOpen := Metric.ball x (ε / 8)
  refine ⟨V, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), ?_, ?_⟩
  · intro y hy
    refine hball (Metric.mem_ball.mpr ?_)
    have : dist y x < ε / 8 := Metric.mem_ball.mp hy
    linarith
  · intro p q hp hq P z hz
    have hbd := (mpExterior_causalChain_bounds a ha P).2.2.2.2 z hz
    have hpx : ‖p.1 - x.1‖ < ε / 8 := by
      simpa [Subtype.dist_eq, dist_eq_norm] using Metric.mem_ball.mp hp
    have hqx : ‖q.1 - x.1‖ < ε / 8 := by
      simpa [Subtype.dist_eq, dist_eq_norm] using Metric.mem_ball.mp hq
    have hp0 : |p.1 0 - x.1 0| < ε / 8 := lt_of_le_of_lt
      (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (p.1 - x.1) 0) hpx
    have hq0 : |q.1 0 - x.1 0| < ε / 8 := lt_of_le_of_lt
      (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q.1 - x.1) 0) hqx
    have hqp0 : q.1 0 - p.1 0 < ε / 4 := by
      linarith [(abs_lt.mp hp0).1, (abs_lt.mp hq0).2]
    have hzx : ‖z.1 - x.1‖ < ε := by
      calc ‖z.1 - x.1‖ = ‖(z.1 - p.1) + (p.1 - x.1)‖ := by congr 1; abel
        _ ≤ ‖z.1 - p.1‖ + ‖p.1 - x.1‖ := norm_add_le _ _
        _ ≤ 3 * (z.1 0 - p.1 0) + ‖p.1 - x.1‖ := by linarith [hbd.2.2.1]
        _ ≤ 3 * (q.1 0 - p.1 0) + ‖p.1 - x.1‖ := by linarith [hbd.2.1]
        _ < 3 * (ε / 4) + ε / 8 := by linarith
        _ < ε := by linarith
    exact (hball (by simpa [Subtype.dist_eq, dist_eq_norm] using hzx)).1

/-! ### Euclidean exterior manifold `mpExtEuc` and compactness of causal diamonds -/

/-- Five-dimensional Euclidean model space `ℝ⁵` with inner product, used to apply
`GeodesicExponential.exists_compact_weight_graph` to the open exterior `{r > 1}`. -/
abbrev Euc5 : Type := EuclideanSpace ℝ (Fin 5)

/-- Canonical continuous linear equivalence `Euc5 ≃L[ℝ] Coord5`. -/
def eucToCoord : Euc5 ≃L[ℝ] Coord5 :=
  EuclideanSpace.equiv (Fin 5) ℝ

/-- Open exterior manifold `{v ∈ Euc5 | 1 < r(v)}` modeled on `𝓘(ℝ, Euc5)`. -/
def mpExtEuc : TopologicalSpace.Opens Euc5 :=
  ⟨{v : Euc5 | 1 < r (eucToCoord v)},
    isOpen_lt continuous_const (Ref.continuous_r.comp eucToCoord.continuous)⟩

/-- Smooth inclusion `mpExtEuc → mpOpen` onto `{r > 1}`. -/
def eucToMp (v : mpExtEuc) : mpOpen :=
  ⟨eucToCoord v.1, by
    change 0 < spatialRadius (eucToCoord v.1)
    rw [spatialRadius_eq_r]
    have hv : 1 < r (eucToCoord v.1) := v.2
    linarith⟩

/-- Inverse map `{p : mpOpen | 1 < r p.1} → mpExtEuc`. -/
def mpToEuc (p : mpOpen) (hp : 1 < r p.1) : mpExtEuc :=
  ⟨eucToCoord.symm p.1, by change 1 < r (eucToCoord (eucToCoord.symm p.1)); simp [hp]⟩

private lemma eucToMp_gt1 (v : mpExtEuc) : 1 < r (eucToMp v).1 := v.2

private lemma eucToMp_mpToEuc (p : mpOpen) (hp : 1 < r p.1) :
    eucToMp (mpToEuc p hp) = p := by
  apply Subtype.ext; change eucToCoord (eucToCoord.symm p.1) = p.1; simp

private lemma mpToEuc_eucToMp (v : mpExtEuc) :
    mpToEuc (eucToMp v) (eucToMp_gt1 v) = v := by
  apply Subtype.ext; change eucToCoord.symm (eucToCoord v.1) = v.1; simp

private def eucChart : OpenPartialHomeomorph mpExtEuc Euc5 :=
  chartAt Euc5 ⟨eucToCoord.symm (Pi.single 1 2), by
    change 1 < r (eucToCoord (eucToCoord.symm (Pi.single 1 2)))
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    have : r (Pi.single 1 2) = 2 := by
      unfold r; rw [Fin.sum_univ_four]; simp
    rw [this]; norm_num⟩

private lemma eucChart_mem_source (v : mpExtEuc) : v ∈ eucChart.source :=
  ⟨trivial, mem_chart_source Euc5 v.1⟩

private lemma eucChart_mem_maximalAtlas :
    eucChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, Euc5) ∞ mpExtEuc :=
  IsManifold.chart_mem_maximalAtlas _

private lemma eucChart_target_eq : eucChart.target = (mpExtEuc : Set Euc5) := by
  ext y
  constructor
  · intro hy
    have hinv := eucChart.right_inv hy
    change (eucChart.symm y).1 = y at hinv
    rw [← hinv]; exact (eucChart.symm y).2
  · intro hy
    exact eucChart.map_source (eucChart_mem_source ⟨y, hy⟩)

private lemma eucChart_symm_val {y : Euc5} (hy : y ∈ eucChart.target) :
    (eucChart.symm y).1 = y :=
  eucChart.right_inv hy

private lemma mfderiv_mpExtEuc_val_apply (v : mpExtEuc) (w : Euc5) :
    mfderiv 𝓘(ℝ, Euc5) 𝓘(ℝ, Euc5) (Subtype.val : mpExtEuc → Euc5) v w = w := by
  have hmd : MDifferentiableAt 𝓘(ℝ, Euc5) 𝓘(ℝ, Euc5) (Subtype.val : mpExtEuc → Euc5) v :=
    (contMDiff_subtype_val (U := mpExtEuc) (n := ∞)).mdifferentiable (by simp) v
  have hev : ((Subtype.val : mpExtEuc → Euc5) ∘ (chartAt Euc5 v).symm) =ᶠ[𝓝 v.1] id := by
    filter_upwards [mpExtEuc.isOpen.mem_nhds v.2] with z hz
    change (eucChart.symm z).1 = z
    exact eucChart_symm_val (by rwa [eucChart_target_eq])
  simp only [mfderiv, hmd, ↓reduceIte, writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, chartAt_self_eq,
    Function.id_comp, Function.comp_id, range_id, fderivWithin_univ]
  rw [show (↑(OpenPartialHomeomorph.refl Euc5) : Euc5 → Euc5) = id from rfl,
    Function.id_comp, show (chartAt Euc5 v : mpExtEuc → Euc5) v = v.1 from rfl,
    hev.fderiv_eq, fderiv_id]
  rfl

private lemma mpExtEuc_triv_symmL (p q : mpExtEuc) (w : Euc5) :
    (trivializationAt Euc5 (TangentSpace 𝓘(ℝ, Euc5)) p).symmL ℝ q w = w := by
  have hq : q ∈ (chartAt Euc5 p).source := eucChart_mem_source q
  have hbq : q ∈ (trivializationAt Euc5 (TangentSpace 𝓘(ℝ, Euc5)) p).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hq
  let t := trivializationAt Euc5 (TangentSpace 𝓘(ℝ, Euc5)) p
  let e := t.continuousLinearEquivAt ℝ q hbq
  have hj : mvfderiv 𝓘(ℝ, Euc5) (chartAt Euc5 p) q = e.toContinuousLinearMap :=
    (AtlasConnection.mvfderiv_chart_trivialization p q hq).trans (t.coe_continuousLinearEquivAt_eq' hbq).symm
  have hid (x : TangentSpace 𝓘(ℝ, Euc5) q) : e x = x := by
    have h1 : (mvfderiv 𝓘(ℝ, Euc5) (chartAt Euc5 p) q) x = e x := DFunLike.congr_fun hj x
    rw [← h1]; exact mfderiv_mpExtEuc_val_apply q x
  have hv : t.symmL ℝ q = e.symm.toContinuousLinearMap :=
    (t.symm_continuousLinearEquivAt_eq' hbq).symm
  change t.symmL ℝ q w = w
  rw [hv]
  have h1 : e (e.symm w) = w := e.apply_symm_apply w
  rwa [hid (e.symm w)] at h1

private lemma mpExtEuc_triv_apply (p q : mpExtEuc) (w : TangentSpace 𝓘(ℝ, Euc5) q) :
    (trivializationAt Euc5 (TangentSpace 𝓘(ℝ, Euc5)) p ⟨q, w⟩).2 = w := by
  have hq : q ∈ (chartAt Euc5 p).source := eucChart_mem_source q
  have hbq : q ∈ (trivializationAt Euc5 (TangentSpace 𝓘(ℝ, Euc5)) p).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hq
  let t := trivializationAt Euc5 (TangentSpace 𝓘(ℝ, Euc5)) p
  let e := t.continuousLinearEquivAt ℝ q hbq
  have hj : mvfderiv 𝓘(ℝ, Euc5) (chartAt Euc5 p) q = e.toContinuousLinearMap :=
    (AtlasConnection.mvfderiv_chart_trivialization p q hq).trans (t.coe_continuousLinearEquivAt_eq' hbq).symm
  have h1 : (t ⟨q, w⟩).2 = e w := by
    change (t ⟨q, w⟩).2 = t.continuousLinearEquivAt ℝ q hbq w
    simp [Trivialization.continuousLinearEquivAt_apply]
  rw [show trivializationAt Euc5 (TangentSpace 𝓘(ℝ, Euc5)) p = t from rfl, h1]
  have h2 : (mvfderiv 𝓘(ℝ, Euc5) (chartAt Euc5 p) q) w = e w := DFunLike.congr_fun hj w
  rw [← h2]; exact mfderiv_mpExtEuc_val_apply q w

private lemma contMDiffAt_mpExtEuc_of_val {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {f : E' → mpExtEuc} {x : E'}
    (hf : ContDiffAt ℝ ∞ (fun y => (f y).1) x) :
    ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, Euc5) ∞ f x := by
  have hsymm : ContMDiffAt 𝓘(ℝ, Euc5) 𝓘(ℝ, Euc5) ∞ eucChart.symm (f x).1 :=
    contMDiffAt_symm_of_mem_maximalAtlas eucChart_mem_maximalAtlas
      (by rw [eucChart_target_eq]; exact (f x).2)
  have hcomp : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, Euc5) ∞ (eucChart.symm ∘ fun y => (f y).1) x :=
    hsymm.comp x hf.contMDiffAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards with y
  exact (eucChart.left_inv (eucChart_mem_source (f y))).symm

private lemma mfderiv_real_mpExtEuc_eq_deriv {γ : ℝ → mpExtEuc} (t : ℝ)
    (hγ : DifferentiableAt ℝ (fun s => (γ s).1) t) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc5) γ t (1 : ℝ) = deriv (fun s => (γ s).1) t := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, Euc5) 𝓘(ℝ, Euc5) eucChart.symm (γ t).1 :=
    (contMDiffAt_symm_of_mem_maximalAtlas eucChart_mem_maximalAtlas
      (by rw [eucChart_target_eq]; exact (γ t).2)).mdifferentiableAt (by simp)
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc5) γ t := by
    refine (hsymm.comp t hγ.mdifferentiableAt).congr_of_eventuallyEq ?_
    filter_upwards with y
    exact (eucChart.left_inv (eucChart_mem_source (γ y))).symm
  have hsub : MDifferentiableAt 𝓘(ℝ, Euc5) 𝓘(ℝ, Euc5) (Subtype.val : mpExtEuc → Euc5) (γ t) :=
    (contMDiff_subtype_val (U := mpExtEuc) (n := ∞)).mdifferentiable (by simp) (γ t)
  have h1 := DFunLike.congr_fun (mfderiv_comp t hsub hmd) (1 : ℝ)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc5) (fun s => (γ s).1) t (1 : ℝ) =
    mfderiv 𝓘(ℝ, Euc5) 𝓘(ℝ, Euc5) (Subtype.val : mpExtEuc → Euc5) (γ t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc5) γ t (1 : ℝ)) at h1
  rw [mfderiv_mpExtEuc_val_apply (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc5) γ t (1 : ℝ))] at h1
  rw [← h1, mfderiv_eq_fderiv]
  exact hγ.hasFDerivAt.hasDerivAt.deriv.symm

/-- Bilinear form on `Euc5` pulling back `matCLM A` along `eucToCoord`. -/
def eucMatCLM (A : Matrix (Fin 5) (Fin 5) ℝ) : Euc5 →L[ℝ] Euc5 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (matCLM A (eucToCoord u)).comp eucToCoord.toContinuousLinearMap
      map_add' := fun u₁ u₂ => by ext v; simp [map_add]
      map_smul' := fun c u => by ext v; simp [map_smul] }

/-- Pullback Lorentzian metric on `mpExtEuc`. -/
def eucMetric (a : ℝ) : LorentzianMetric 𝓘(ℝ, Euc5) mpExtEuc where
  form v := (eucMatCLM (reference a a (eucToCoord v.1)) :
    TangentSpace 𝓘(ℝ, Euc5) v →L[ℝ] TangentSpace 𝓘(ℝ, Euc5) v →L[ℝ] ℝ)
  smooth_form := by
    intro p
    let s : ∀ x : mpExtEuc, TangentSpace 𝓘(ℝ, Euc5) x →L[ℝ] TangentSpace 𝓘(ℝ, Euc5) x →L[ℝ] ℝ :=
      fun x => eucMatCLM (reference a a (eucToCoord x.1))
    change ContMDiffAt 𝓘(ℝ, Euc5) (𝓘(ℝ, Euc5).prod 𝓘(ℝ, Euc5 →L[ℝ] Euc5 →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (Euc5 →L[ℝ] Euc5 →L[ℝ] ℝ) x (s x)) p
    rw [contMDiffAt_section p]
    have hcd : ContDiffOn ℝ ∞ (fun x : Euc5 => eucMatCLM (reference a a (eucToCoord x)))
        (mpExtEuc : Set Euc5) := by
      apply contDiffOn_clm_apply.mpr; intro u
      apply contDiffOn_clm_apply.mpr; intro v
      have h : (fun x : Euc5 => eucMatCLM (reference a a (eucToCoord x)) u v) =
          fun x => ∑ i : Fin 5, ∑ j : Fin 5,
            eucToCoord u i * (reference a a (eucToCoord x) i j * eucToCoord v j) := by
        ext x; simp [eucMatCLM, matCLM, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [h]
      refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
      have hsm : ContDiffOn ℝ ∞ (fun x : Euc5 => reference a a (eucToCoord x) i j) (mpExtEuc : Set Euc5) :=
        (Ref.smooth a a i j).comp eucToCoord.contDiff.contDiffOn (fun x hx => by
          change 0 < r (eucToCoord x); linarith [show 1 < r (eucToCoord x) from hx])
      exact contDiffOn_const.mul (hsm.mul contDiffOn_const)
    have hmd : ContMDiffAt 𝓘(ℝ, Euc5) 𝓘(ℝ, Euc5 →L[ℝ] Euc5 →L[ℝ] ℝ) ∞
        (fun q : mpExtEuc => eucMatCLM (reference a a (eucToCoord q.1))) p :=
      (hcd.contDiffAt (mpExtEuc.isOpen.mem_nhds p.2)).contMDiffAt.comp p contMDiff_subtype_val.contMDiffAt
    refine hmd.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt Euc5 p).open_source.mem_nhds (mem_chart_source _ p)] with q hq
    ext u v
    have hbq : q ∈ (trivializationAt Euc5 (TangentSpace 𝓘(ℝ, Euc5)) p).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hq
    have hbase : q ∈ (trivializationAt (Euc5 →L[ℝ] ℝ)
        (fun x : mpExtEuc => TangentSpace 𝓘(ℝ, Euc5) x →L[ℝ] ℝ) p).baseSet := ⟨hbq, mem_univ _⟩
    change (ContinuousLinearMap.inCoordinates Euc5 (TangentSpace 𝓘(ℝ, Euc5))
        (Euc5 →L[ℝ] ℝ) (fun x : mpExtEuc => TangentSpace 𝓘(ℝ, Euc5) x →L[ℝ] ℝ) p q p q
        (eucMatCLM (reference a a (eucToCoord q.1)))) u v =
      eucMatCLM (reference a a (eucToCoord q.1)) u v
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
      hbase, hom_trivializationAt_apply, ite_true, mpExtEuc_triv_symmL]
    simp
    change (eucMatCLM (reference a a (eucToCoord q.1))
        ((trivializationAt Euc5 (TangentSpace 𝓘(ℝ, Euc5)) p).symmL ℝ q u)) v =
      eucMatCLM (reference a a (eucToCoord q.1)) u v
    rw [mpExtEuc_triv_symmL]
  symmetric p u v := (mpMetric a).symmetric (eucToMp p) (eucToCoord u) (eucToCoord v)
  nondegenerate p := by
    intro u₁ u₂ h
    have h' : (mpMetric a).form (eucToMp p) (eucToCoord u₁) =
        (mpMetric a).form (eucToMp p) (eucToCoord u₂) := by
      apply ContinuousLinearMap.ext; intro w
      let w' : Coord5 := w
      have hw : eucMatCLM (reference a a (eucToCoord p.1)) u₁ (eucToCoord.symm w') =
          eucMatCLM (reference a a (eucToCoord p.1)) u₂ (eucToCoord.symm w') :=
        DFunLike.congr_fun h (eucToCoord.symm w')
      change (mpMetric a).form (eucToMp p) (eucToCoord u₁) (eucToCoord (eucToCoord.symm w')) =
          (mpMetric a).form (eucToMp p) (eucToCoord u₂) (eucToCoord (eucToCoord.symm w')) at hw
      rwa [ContinuousLinearEquiv.apply_symm_apply] at hw
    exact eucToCoord.injective ((mpMetric a).nondegenerate (eucToMp p) h')
  index_one p := by
    obtain ⟨t, ht, horth⟩ := (mpMetric a).index_one (eucToMp p)
    let t' : Coord5 := t
    refine ⟨eucToCoord.symm t', ?_, fun u hu hne => ?_⟩
    · change (mpMetric a).form (eucToMp p) (eucToCoord (eucToCoord.symm t'))
          (eucToCoord (eucToCoord.symm t')) = -1
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact ht
    · let u' : Euc5 := u
      have hu' : (mpMetric a).form (eucToMp p) t (eucToCoord u') = 0 := by
        change (mpMetric a).form (eucToMp p) (eucToCoord (eucToCoord.symm t')) (eucToCoord u') = 0 at hu
        rwa [ContinuousLinearEquiv.apply_symm_apply] at hu
      have hne' : (eucToCoord u' : TangentSpace 𝓘(ℝ, Coord5) (eucToMp p)) ≠ 0 := by
        intro h0
        exact hne (eucToCoord.injective (h0.trans (map_zero eucToCoord).symm))
      exact horth (eucToCoord u') hu' hne'

/-- Pullback time orientation on `mpExtEuc`. -/
def eucTimeOrient (a : ℝ) : TimeOrientation (eucMetric a) where
  field p := eucToCoord.symm (mpTimeVec a (eucToCoord p.1))
  continuous := by
    have hcd : ContDiffOn ℝ ∞ (fun x : Euc5 => eucToCoord.symm (mpTimeVec a (eucToCoord x)))
        (mpExtEuc : Set Euc5) := by
      have hsub : Set.MapsTo eucToCoord (mpExtEuc : Set Euc5) {y : Coord5 | 0 < r y} :=
        fun x hx => by change 0 < r (eucToCoord x); linarith [show 1 < r (eucToCoord x) from hx]
      have hsm_n : ContDiffOn ℝ ∞ Ref.n {x : Coord5 | 0 < r x} := by
        refine contDiffOn_pi.mpr fun i => ?_
        by_cases hi : i = 0
        · simp [Ref.n, hi]; exact contDiffOn_const
        · simp only [Ref.n, ite_eq_right hi]
          exact ((ContinuousLinearMap.proj (R := ℝ) i).contDiff.contDiffOn).div Ref.smooth_r
            fun x hx => hx.ne'
      have hsm_ω : ContDiffOn ℝ ∞ (Ref.omega a a) {x : Coord5 | 0 < r x} :=
        ((Ref.smooth_r.pow 2).add contDiffOn_const).congr fun x hx => omega_equal a hx
      have hω_ne : ∀ x ∈ {x : Coord5 | 0 < r x}, Ref.omega a a x ≠ 0 := fun x hx =>
        (Ref.omega_pos hx a a).ne'
      have htv : ContDiffOn ℝ ∞ (mpTimeVec a) {x : Coord5 | 0 < r x} := by
        unfold mpTimeVec
        exact ((contDiffOn_const.add (contDiffOn_const.div hsm_ω hω_ne)).smul contDiffOn_const).sub
          ((contDiffOn_const.div hsm_ω hω_ne).smul hsm_n)
      exact eucToCoord.symm.contDiff.comp_contDiffOn (htv.comp eucToCoord.contDiff.contDiffOn hsub)
    let X : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Euc5) mpExtEuc :=
      fun p => eucToCoord.symm (mpTimeVec a (eucToCoord p.1))
    have hmd : ContMDiff 𝓘(ℝ, Euc5) (𝓘(ℝ, Euc5)).tangent ∞
        (fun p : mpExtEuc => TotalSpace.mk' Euc5 p (X p)) := by
      intro p
      rw [contMDiffAt_section p]
      have hbase : ContMDiffAt 𝓘(ℝ, Euc5) 𝓘(ℝ, Euc5) ∞
          (fun q : mpExtEuc => eucToCoord.symm (mpTimeVec a (eucToCoord q.1))) p :=
        (hcd.contDiffAt (mpExtEuc.isOpen.mem_nhds p.2)).contMDiffAt.comp p contMDiff_subtype_val.contMDiffAt
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards with q
      exact mpExtEuc_triv_apply p q (X q)
    exact hmd.continuous
  timelike p := by
    change (mpMetric a).form (eucToMp p) (eucToCoord (eucToCoord.symm (mpTimeVec a (eucToCoord p.1))))
        (eucToCoord (eucToCoord.symm (mpTimeVec a (eucToCoord p.1)))) < 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (mpTimeOrient a).timelike (eucToMp p)

private def pushCurvePiece {p q : mpExtEuc}
    (c : SmoothCurvePiece 𝓘(ℝ, Euc5) p q) :
    SmoothCurvePiece 𝓘(ℝ, Coord5) (eucToMp p) (eucToMp q) where
  start := c.start
  finish := c.finish
  ordered := c.ordered
  curve := fun t => eucToMp (c.curve t)
  start_eq := congrArg eucToMp c.start_eq
  finish_eq := congrArg eucToMp c.finish_eq
  smooth := fun t ht => by
    refine contMDiffAt_mpOpen_of_val ?_
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc5) ∞ (fun s => (c.curve s).1) t :=
      (contMDiff_subtype_val (U := mpExtEuc) (n := ∞)).contMDiffAt.comp t (c.smooth t ht)
    exact eucToCoord.contDiff.contDiffAt.comp t h1.contDiffAt

private lemma pushCurvePiece_causal {a : ℝ} {p q : mpExtEuc}
    {c : SmoothCurvePiece 𝓘(ℝ, Euc5) p q} (hc : c.IsFutureCausal (eucTimeOrient a)) :
    (pushCurvePiece c).IsFutureCausal (mpTimeOrient a) := by
  intro t ht
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc5) c.curve t :=
    (c.smooth t ht).mdifferentiableAt (by simp)
  have hvd : DifferentiableAt ℝ (fun s => (c.curve s).1) t :=
    (((contMDiff_subtype_val (U := mpExtEuc) (n := ∞)).mdifferentiable (by simp) (c.curve t)).comp
      t hmd).differentiableAt
  have hvel_euc : curveVelocity (I := 𝓘(ℝ, Euc5)) c.curve t = deriv (fun s => (c.curve s).1) t :=
    mfderiv_real_mpExtEuc_eq_deriv t hvd
  have hvel_mp : curveVelocity (I := 𝓘(ℝ, Coord5)) (pushCurvePiece c).curve t =
      eucToCoord (curveVelocity (I := 𝓘(ℝ, Euc5)) c.curve t) := by
    have hvd' : DifferentiableAt ℝ (fun s => eucToCoord (c.curve s).1) t :=
      eucToCoord.differentiableAt.comp t hvd
    rw [curveVelocity, mfderiv_real_mpOpen_eq_deriv t hvd', hvel_euc]
    exact (eucToCoord.hasFDerivAt.comp_hasDerivAt t hvd.hasDerivAt).deriv
  have hct := hc t ht
  let v_euc : Euc5 := curveVelocity (I := 𝓘(ℝ, Euc5)) c.curve t
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hvel_mp]; exact hct.1.1
  · rw [hvel_mp]
    have h2 : (mpMetric a).form (eucToMp (c.curve t))
        (eucToCoord (eucToCoord.symm (mpTimeVec a (eucToCoord (c.curve t).1))))
        (eucToCoord v_euc) ≤ 0 := hct.1.2
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h2
  · rw [hvel_mp]
    intro h0
    exact hct.2 (eucToCoord.injective (h0.trans (map_zero eucToCoord).symm))

private def pushCausalChain {a : ℝ} {p q : mpExtEuc}
    (P : (eucTimeOrient a).CausalChainWithin univ p q) :
    (mpTimeOrient a).CausalChainWithin {x : mpOpen | 1 < r x.1} (eucToMp p) (eucToMp q) :=
  match P with
  | .nil _ _ => .nil (eucToMp p) (eucToMp_gt1 p)
  | .snoc Q c hc _ =>
      .snoc (pushCausalChain Q) (pushCurvePiece c) (pushCurvePiece_causal hc)
        (show Set.MapsTo (pushCurvePiece c).curve (Icc (pushCurvePiece c).start (pushCurvePiece c).finish)
            {x : mpOpen | 1 < r x.1} from fun t _ => eucToMp_gt1 (c.curve t))

private lemma pushCausalChain_image {a : ℝ} {p q : mpExtEuc}
    (P : (eucTimeOrient a).CausalChainWithin univ p q) :
    (pushCausalChain P).image = eucToMp '' P.image := by
  induction P with
  | nil _ => simp [pushCausalChain, TimeOrientation.CausalChainWithin.image]
  | snoc Q c hc _ ih =>
    dsimp only [pushCausalChain]
    rw [TimeOrientation.CausalChainWithin.image.eq_2, TimeOrientation.CausalChainWithin.image.eq_2,
      ih, Set.image_union, ← Set.image_comp]
    rfl

private def liftCurvePiece {p q : mpOpen}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p q)
    (hi : ∀ t ∈ Icc c.start c.finish, 1 < r (c.curve t).1) :
    SmoothCurvePiece 𝓘(ℝ, Euc5)
      (mpToEuc p (by rw [← c.start_eq]; exact hi c.start (left_mem_Icc.mpr c.ordered.le)))
      (mpToEuc q (by rw [← c.finish_eq]; exact hi c.finish (right_mem_Icc.mpr c.ordered.le))) where
  start := c.start
  finish := c.finish
  ordered := c.ordered
  curve := fun t =>
    if h : 1 < r (c.curve t).1 then mpToEuc (c.curve t) h
    else mpToEuc p (by rw [← c.start_eq]; exact hi c.start (left_mem_Icc.mpr c.ordered.le))
  start_eq := by
    have hs : 1 < r (c.curve c.start).1 := hi c.start (left_mem_Icc.mpr c.ordered.le)
    simp only [hs, ↓reduceDIte]
    apply Subtype.ext; change eucToCoord.symm (c.curve c.start).1 = eucToCoord.symm p.1
    rw [c.start_eq]
  finish_eq := by
    have hf : 1 < r (c.curve c.finish).1 := hi c.finish (right_mem_Icc.mpr c.ordered.le)
    simp only [hf, ↓reduceDIte]
    apply Subtype.ext; change eucToCoord.symm (c.curve c.finish).1 = eucToCoord.symm q.1
    rw [c.finish_eq]
  smooth := fun t ht => by
    have hcont : ContinuousAt (fun s => r (c.curve s).1) t :=
      (Ref.continuous_r.comp continuous_subtype_val).continuousAt.comp
        (c.smooth t ht).continuousAt
    have hev : (fun s => (if h : 1 < r (c.curve s).1 then mpToEuc (c.curve s) h
        else mpToEuc p (by rw [← c.start_eq]; exact hi c.start (left_mem_Icc.mpr c.ordered.le))).1) =ᶠ[𝓝 t]
        fun s => eucToCoord.symm (c.curve s).1 := by
      filter_upwards [hcont.eventually (Ioi_mem_nhds (hi t ht))] with s hs
      simp [hs, mpToEuc]
    refine contMDiffAt_mpExtEuc_of_val ?_
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun s => (c.curve s).1) t :=
      (contMDiff_subtype_val (U := mpOpen) (n := ∞)).contMDiffAt.comp t (c.smooth t ht)
    exact (eucToCoord.symm.contDiff.contDiffAt.comp t h1.contDiffAt).congr_of_eventuallyEq hev

private lemma liftCurvePiece_causal {a : ℝ} {p q : mpOpen}
    {c : SmoothCurvePiece 𝓘(ℝ, Coord5) p q}
    (hc : c.IsFutureCausal (mpTimeOrient a))
    (hi : ∀ t ∈ Icc c.start c.finish, 1 < r (c.curve t).1) :
    (liftCurvePiece c hi).IsFutureCausal (eucTimeOrient a) := by
  intro t ht
  have hcont : ContinuousAt (fun s => r (c.curve s).1) t :=
    (Ref.continuous_r.comp continuous_subtype_val).continuousAt.comp
      (c.smooth t ht).continuousAt
  have hev : (fun s => ((liftCurvePiece c hi).curve s).1) =ᶠ[𝓝 t]
      fun s => eucToCoord.symm (c.curve s).1 := by
    filter_upwards [hcont.eventually (Ioi_mem_nhds (hi t ht))] with s hs
    simp [liftCurvePiece, hs, mpToEuc]
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) c.curve t :=
    (c.smooth t ht).mdifferentiableAt (by simp)
  have hvd : DifferentiableAt ℝ (fun s => (c.curve s).1) t :=
    (((contMDiff_subtype_val (U := mpOpen) (n := ∞)).mdifferentiable (by simp) (c.curve t)).comp
      t hmd).differentiableAt
  have hvd_euc : DifferentiableAt ℝ (fun s => ((liftCurvePiece c hi).curve s).1) t :=
    (eucToCoord.symm.differentiableAt.comp t hvd).congr_of_eventuallyEq hev
  let v_mp : Coord5 := curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve t
  have hvel_mp : v_mp = deriv (fun s => (c.curve s).1) t :=
    mfderiv_real_mpOpen_eq_deriv t hvd
  have hvel_euc : (curveVelocity (I := 𝓘(ℝ, Euc5)) (liftCurvePiece c hi).curve t : Euc5) =
      eucToCoord.symm v_mp := by
    rw [curveVelocity, mfderiv_real_mpExtEuc_eq_deriv t hvd_euc, hev.deriv_eq, hvel_mp]
    exact (eucToCoord.symm.hasFDerivAt.comp_hasDerivAt t hvd.hasDerivAt).deriv
  have hcur : eucToMp ((liftCurvePiece c hi).curve t) = c.curve t := by
    simp [liftCurvePiece, hi t ht, eucToMp_mpToEuc]
  have hct := hc t ht
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (mpMetric a).form (eucToMp ((liftCurvePiece c hi).curve t))
        (eucToCoord (curveVelocity (I := 𝓘(ℝ, Euc5)) (liftCurvePiece c hi).curve t))
        (eucToCoord (curveVelocity (I := 𝓘(ℝ, Euc5)) (liftCurvePiece c hi).curve t)) ≤ 0
    rw [hcur, hvel_euc, ContinuousLinearEquiv.apply_symm_apply]
    exact hct.1.1
  · have hx_eq : eucToCoord ((liftCurvePiece c hi).curve t).1 = (c.curve t).1 :=
      congrArg Subtype.val hcur
    change (mpMetric a).form (eucToMp ((liftCurvePiece c hi).curve t))
        (eucToCoord (eucToCoord.symm (mpTimeVec a (eucToCoord ((liftCurvePiece c hi).curve t).1))))
        (eucToCoord (curveVelocity (I := 𝓘(ℝ, Euc5)) (liftCurvePiece c hi).curve t)) ≤ 0
    rw [hvel_euc, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      hcur, hx_eq]
    exact hct.1.2
  · intro h0
    have h0' : (curveVelocity (I := 𝓘(ℝ, Euc5)) (liftCurvePiece c hi).curve t : Euc5) = 0 := h0
    rw [hvel_euc] at h0'
    exact hct.2 (eucToCoord.symm.injective (h0'.trans (map_zero eucToCoord.symm).symm))

private lemma eucCausal_iff_mpCausalWithin (a : ℝ) (p q : mpExtEuc) :
    (eucTimeOrient a).Causal p q ↔
      (mpTimeOrient a).CausalWithin {x : mpOpen | 1 < r x.1} (eucToMp p) (eucToMp q) := by
  constructor
  · intro h
    obtain ⟨P⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
      ((TimeOrientation.causalWithin_univ_iff (eucTimeOrient a)).2 h)
    exact TimeOrientation.causalWithin_iff_nonempty_chain.mpr ⟨pushCausalChain P⟩
  · intro h
    rcases h with ⟨hp, hrel⟩
    have hlift : ∀ {x y : mpOpen},
        Relation.ReflTransGen (fun u v => (mpTimeOrient a).CausalPieceWithin {z : mpOpen | 1 < r z.1} u v) x y →
        ∀ (hx : 1 < r x.1) (hy : 1 < r y.1), (eucTimeOrient a).Causal (mpToEuc x hx) (mpToEuc y hy) := by
      intro x y hxy
      induction hxy with
      | refl => intro hx hy; exact Relation.ReflTransGen.refl
      | @tail b y _ hby ih =>
        intro hx hy
        obtain ⟨c, hc, hi⟩ := hby
        have hi' : ∀ t ∈ Icc c.start c.finish, 1 < r (c.curve t).1 := fun t ht => hi ht
        have hb : 1 < r b.1 := by rw [← c.start_eq]; exact hi' c.start (left_mem_Icc.mpr c.ordered.le)
        have hstep : (eucTimeOrient a).Causal (mpToEuc b hb) (mpToEuc y hy) :=
          Relation.ReflTransGen.single ⟨liftCurvePiece c hi', liftCurvePiece_causal hc hi'⟩
        exact (ih hx hb).trans hstep
    have hres := hlift hrel (eucToMp_gt1 p) (eucToMp_gt1 q)
    rwa [mpToEuc_eucToMp p, mpToEuc_eucToMp q] at hres

/-- Compactness of causal diamonds inside `ℰ = {r > 1}` for both `a = 0` and `a = 1`. -/
theorem mpExterior_compactDiamonds (a : ℝ) (ha : a = 0 ∨ a = 1) :
    let E : Set mpOpen := {p : mpOpen | 1 < r p.1}
    ∀ p ∈ E, ∀ q ∈ E,
      IsCompact {x ∈ E | (mpTimeOrient a).CausalWithin E p x ∧ (mpTimeOrient a).CausalWithin E x q} := by
  intro E p hp q hq
  let p' : mpExtEuc := mpToEuc p hp
  let q' : mpExtEuc := mpToEuc q hq
  have heuc_strong : (eucTimeOrient a).StronglyCausal := by
    intro x W hW hxW
    have hcont_inv : Continuous (fun z : {y : mpOpen | 1 < r y.1} => mpToEuc z.1 z.2) :=
      Continuous.subtype_mk (eucToCoord.symm.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)) _
    let W_mp : Set mpOpen := eucToMp '' W
    have hW_mp_open : IsOpen W_mp := by
      have heq : W_mp = {y : mpOpen | ∃ hy : 1 < r y.1, mpToEuc y hy ∈ W} := by
        ext y; constructor
        · rintro ⟨v, hv, rfl⟩; exact ⟨eucToMp_gt1 v, by rwa [mpToEuc_eucToMp]⟩
        · rintro ⟨hy, hv⟩; exact ⟨mpToEuc y hy, hv, eucToMp_mpToEuc y hy⟩
      have hE_open : IsOpen E := isOpen_lt continuous_const (Ref.continuous_r.comp continuous_subtype_val)
      have hsub : IsOpen ((fun z : E => mpToEuc z.1 z.2) ⁻¹' W) := hW.preimage hcont_inv
      have himg : Subtype.val '' ((fun z : E => mpToEuc z.1 z.2) ⁻¹' W) = W_mp := by
        rw [heq]; ext y; constructor
        · rintro ⟨⟨y', hy'⟩, hv, rfl⟩; exact ⟨hy', hv⟩
        · rintro ⟨hy, hv⟩; exact ⟨⟨y, hy⟩, hv, rfl⟩
      rw [← himg]
      exact hE_open.isOpenMap_subtype_val _ hsub
    obtain ⟨V_mp, hV_mp_open, hxV, hV_sub, hcapt⟩ :=
      mpExterior_stronglyCausal a ha (eucToMp x) x.2 W_mp hW_mp_open ⟨x, hxW, rfl⟩
    have hcont_eucToMp : Continuous eucToMp :=
      Continuous.subtype_mk (eucToCoord.continuous.comp continuous_subtype_val) _
    refine ⟨eucToMp ⁻¹' V_mp, hV_mp_open.preimage hcont_eucToMp, hxV, ?_, ?_⟩
    · intro y hy
      obtain ⟨z, hzW, hzeq⟩ := (hV_sub hy).1
      have hzy : z = y := by
        have := congrArg Subtype.val hzeq
        exact Subtype.ext (eucToCoord.injective this)
      rwa [← hzy]
    · intro a₁ b₁ ha₁ hb₁ P y hy
      have himg := hcapt ha₁ hb₁ (pushCausalChain P)
      rw [pushCausalChain_image] at himg
      obtain ⟨z, hzW, hzeq⟩ := himg ⟨y, hy, rfl⟩
      have hzy : z = y := Subtype.ext (eucToCoord.injective (congrArg Subtype.val hzeq))
      rwa [← hzy]
  let δ : ℝ := (r q.1 - 1) * Real.exp (2 * (p.1 0 - q.1 0))
  have hδ_pos : 0 < δ := mul_pos (by linarith [show 1 < r q.1 from hq]) (Real.exp_pos _)
  let Rmax : ℝ := r p.1 + 2 * max 0 (q.1 0 - p.1 0)
  let B₀ : Set Euc5 := {v : Euc5 |
    p.1 0 ≤ eucToCoord v 0 ∧ eucToCoord v 0 ≤ q.1 0 ∧
    1 + δ ≤ r (eucToCoord v) ∧ r (eucToCoord v) ≤ Rmax}
  have hB₀_cpt : IsCompact B₀ := by
    have hcl : IsClosed B₀ :=
      (isClosed_le continuous_const ((continuous_apply 0).comp eucToCoord.continuous)).inter
        ((isClosed_le ((continuous_apply 0).comp eucToCoord.continuous) continuous_const).inter
          ((isClosed_le continuous_const (Ref.continuous_r.comp eucToCoord.continuous)).inter
            (isClosed_le (Ref.continuous_r.comp eucToCoord.continuous) continuous_const)))
    have hbdd : Bornology.IsBounded B₀ := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      let M : ℝ := max (|p.1 0| + |q.1 0|) (max 0 Rmax) + 1
      refine ⟨2 * M, fun v hv => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hv0 : |eucToCoord v 0| ≤ M := by
        have hp_le : -|p.1 0| ≤ p.1 0 := neg_abs_le _
        have hq_le : q.1 0 ≤ |q.1 0| := le_abs_self _
        rw [abs_le]; constructor <;>
          linarith [hv.1, hv.2.1, le_max_left (|p.1 0| + |q.1 0|) (max 0 Rmax), abs_nonneg (p.1 0), abs_nonneg (q.1 0)]
      have hrv : r (eucToCoord v) ≤ M := by
        linarith [hv.2.2.2, le_max_right (|p.1 0| + |q.1 0|) (max 0 Rmax), le_max_right (0 : ℝ) Rmax]
      have hsq : ‖v‖ ^ 2 ≤ (2 * M) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hr_sq := Ref.r_sq (eucToCoord v)
        have hrv_nn : 0 ≤ r (eucToCoord v) := by linarith [hv.2.2.1, hδ_pos]
        have hspatial : eucToCoord v 1 ^ 2 + eucToCoord v 2 ^ 2 +
            eucToCoord v 3 ^ 2 + eucToCoord v 4 ^ 2 ≤ M ^ 2 := by nlinarith
        have hv0_sq : eucToCoord v 0 ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs (eucToCoord v 0), abs_nonneg (eucToCoord v 0)]
        have hM_nn : 0 ≤ M := by
          have : 0 ≤ max (|p.1 0| + |q.1 0|) (max 0 Rmax) :=
            le_trans (le_max_left 0 Rmax) (le_max_right _ _)
          linarith
        simp only [Fin.sum_univ_five, Real.norm_eq_abs, sq_abs]
        change eucToCoord v 0 ^ 2 + eucToCoord v 1 ^ 2 + eucToCoord v 2 ^ 2 +
          eucToCoord v 3 ^ 2 + eucToCoord v 4 ^ 2 ≤ (2 * M) ^ 2
        nlinarith
      have hM_nn : 0 ≤ M := by
        have : 0 ≤ max (|p.1 0| + |q.1 0|) (max 0 Rmax) :=
          le_trans (le_max_left 0 Rmax) (le_max_right _ _)
        linarith
      nlinarith [norm_nonneg v]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbdd
  have hB₀_sub : B₀ ⊆ (mpExtEuc : Set Euc5) := fun v hv => by
    change 1 < r (eucToCoord v); linarith [hv.2.2.1]
  let B : Set mpExtEuc := Subtype.val ⁻¹' B₀
  have hB_cpt : IsCompact B := by
    have : Subtype.val '' B = B₀ := image_preimage_eq_of_subset (by simpa [Subtype.range_coe] using hB₀_sub)
    exact (Topology.IsInducing.subtypeVal.isCompact_iff).2 (this.symm ▸ hB₀_cpt)
  have hdiam_sub : (eucTimeOrient a).causalDiamond p' q' ⊆ B := by
    intro v ⟨hpv, hvq⟩
    obtain ⟨P1⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
      ((eucCausal_iff_mpCausalWithin a p' v).mp hpv)
    obtain ⟨P2⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
      ((eucCausal_iff_mpCausalWithin a v q').mp hvq)
    have hb1 := mpExterior_causalChain_bounds a ha P1
    have hb2 := mpExterior_causalChain_bounds a ha P2
    have h01 : p.1 0 ≤ eucToCoord v.1 0 := by
      have h := hb1.1; rwa [eucToMp_mpToEuc p hp] at h
    have h02 : eucToCoord v.1 0 ≤ q.1 0 := by
      have h := hb2.1; rwa [eucToMp_mpToEuc q hq] at h
    have hr_up : r (eucToCoord v.1) ≤ Rmax := by
      have h1 : r (eucToCoord v.1) - 2 * eucToCoord v.1 0 ≤ r p.1 - 2 * p.1 0 := by
        have h := hb1.2.2.1; rwa [eucToMp_mpToEuc p hp] at h
      have h2 : q.1 0 - p.1 0 ≤ max 0 (q.1 0 - p.1 0) := le_max_right _ _
      dsimp [Rmax]; linarith
    have hr_lo : 1 + δ ≤ r (eucToCoord v.1) := by
      have h1 : (r q.1 - 1) * Real.exp (-2 * q.1 0) ≤ (r (eucToCoord v.1) - 1) * Real.exp (-2 * eucToCoord v.1 0) := by
        have h := hb2.2.2.2.1; rwa [eucToMp_mpToEuc q hq] at h
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * eucToCoord v.1 0)).le
      have hexp1 : Real.exp (-2 * eucToCoord v.1 0) * Real.exp (2 * eucToCoord v.1 0) = 1 := by
        rw [← Real.exp_add]; simp
      have hexp2 : Real.exp (-2 * q.1 0) * Real.exp (2 * eucToCoord v.1 0) =
          Real.exp (2 * (eucToCoord v.1 0 - q.1 0)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp3 : Real.exp (2 * (p.1 0 - q.1 0)) ≤ Real.exp (2 * (eucToCoord v.1 0 - q.1 0)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [mul_assoc, mul_assoc, hexp1, mul_one, hexp2] at hmul
      have : δ ≤ (r q.1 - 1) * Real.exp (2 * (eucToCoord v.1 0 - q.1 0)) :=
        mul_le_mul_of_nonneg_left hexp3 (by linarith [show 1 < r q.1 from hq])
      linarith
    exact ⟨h01, h02, hr_lo, hr_up⟩
  obtain ⟨D, hmet, htor⟩ :=
    AtlasConnection.existsCompatibleTorsionFree (eucMetric a).toPseudoRiemannianMetric
  have hreg := (eucMetric a).toPseudoRiemannianMetric.compatible_torsionFree_smooth D hmet htor
  obtain ⟨V, hV_cpt, hV_real, hV_dom⟩ :=
    GeodesicExponential.exists_compact_weight_graph heuc_strong hreg hmet htor hB_cpt
  let R : Set (mpExtEuc × mpExtEuc) := (fun e : mpExtEuc × mpExtEuc × ℝ => (e.1, e.2.1)) '' V
  have hR_cl : IsClosed R :=
    (hV_cpt.image (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).isClosed
  have hdiam_eq : (eucTimeOrient a).causalDiamond p' q' = {v : mpExtEuc | (p', v) ∈ R ∧ (v, q') ∈ R} := by
    ext v; constructor
    · intro hv
      obtain ⟨P⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
        ((TimeOrientation.causalWithin_univ_iff (eucTimeOrient a)).2 hv.1)
      obtain ⟨Q⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
        ((TimeOrientation.causalWithin_univ_iff (eucTimeOrient a)).2 hv.2)
      have hP_sub : P.image ⊆ B := fun x hx =>
        hdiam_sub ⟨(P.image_subset_causalDiamond hx).1, (P.image_subset_causalDiamond hx).2.trans hv.2⟩
      have hQ_sub : Q.image ⊆ B := fun x hx =>
        hdiam_sub ⟨hv.1.trans (Q.image_subset_causalDiamond hx).1, (Q.image_subset_causalDiamond hx).2⟩
      obtain ⟨w₁, hw₁, _⟩ := hV_dom P hP_sub
      obtain ⟨w₂, hw₂, _⟩ := hV_dom Q hQ_sub
      exact ⟨⟨(p', v, w₁), hw₁, rfl⟩, ⟨(v, q', w₂), hw₂, rfl⟩⟩
    · rintro ⟨⟨⟨a₁, b₁, w₁⟩, hw₁, h1⟩, ⟨⟨a₂, b₂, w₂⟩, hw₂, h2⟩⟩
      have h1' : a₁ = p' ∧ b₁ = v := Prod.mk.inj h1
      have h2' : a₂ = v ∧ b₂ = q' := Prod.mk.inj h2
      obtain ⟨P, _, _⟩ := hV_real _ hw₁
      obtain ⟨Q, _, _⟩ := hV_real _ hw₂
      exact ⟨h1'.1 ▸ h1'.2 ▸ P.ambient_causal, h2'.1 ▸ h2'.2 ▸ Q.ambient_causal⟩
  have hdiam_cl : IsClosed ((eucTimeOrient a).causalDiamond p' q') := by
    rw [hdiam_eq]
    exact (hR_cl.preimage (continuous_const.prodMk continuous_id)).inter
      (hR_cl.preimage (continuous_id.prodMk continuous_const))
  have hdiam_cpt : IsCompact ((eucTimeOrient a).causalDiamond p' q') :=
    hB_cpt.of_isClosed_subset hdiam_cl hdiam_sub
  have himg_eq : eucToMp '' (eucTimeOrient a).causalDiamond p' q' =
      {x ∈ E | (mpTimeOrient a).CausalWithin E p x ∧ (mpTimeOrient a).CausalWithin E x q} := by
    ext x; constructor
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
      refine ⟨eucToMp_gt1 v, ?_, ?_⟩
      · have := (eucCausal_iff_mpCausalWithin a p' v).mp h1
        rwa [eucToMp_mpToEuc p hp] at this
      · have := (eucCausal_iff_mpCausalWithin a v q').mp h2
        rwa [eucToMp_mpToEuc q hq] at this
    · rintro ⟨hxE, h1, h2⟩
      refine ⟨mpToEuc x hxE, ⟨?_, ?_⟩, eucToMp_mpToEuc x hxE⟩
      · exact (eucCausal_iff_mpCausalWithin a p' (mpToEuc x hxE)).mpr
          (by rwa [eucToMp_mpToEuc p hp, eucToMp_mpToEuc x hxE])
      · exact (eucCausal_iff_mpCausalWithin a (mpToEuc x hxE) q').mpr
          (by rwa [eucToMp_mpToEuc x hxE, eucToMp_mpToEuc q hq])
  rw [← himg_eq]
  exact hdiam_cpt.image (Continuous.subtype_mk (eucToCoord.continuous.comp continuous_subtype_val) _)

end GlobalHyperbolicity

/-! ## Section 2: Simple connectedness of `ℰ = {r > 1}` -/

section SimplyConnectedExterior

/-- Explicit homeomorphism `{p : mpOpen | 1 < r p.1} ≃ₜ (ℝ × Set.Ioi (1 : ℝ)) × S3`. -/
def mpExteriorHomeo : {p : mpOpen | 1 < r p.1} ≃ₜ (ℝ × Set.Ioi (1 : ℝ)) × S3 where
  toFun p :=
    ((p.1.1 0, ⟨r p.1.1, p.2⟩),
      ⟨(WithLp.equiv 2 (Fin 4 → ℝ)).symm
        ![p.1.1 1 / r p.1.1, p.1.1 2 / r p.1.1, p.1.1 3 / r p.1.1, p.1.1 4 / r p.1.1], by
        have hr_pos : 0 < r p.1.1 := by have hp : 1 < r p.1.1 := p.2; linarith
        have hsq : ‖(WithLp.equiv 2 (Fin 4 → ℝ)).symm
            ![p.1.1 1 / r p.1.1, p.1.1 2 / r p.1.1, p.1.1 3 / r p.1.1, p.1.1 4 / r p.1.1]‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have h := Ref.r_sq p.1.1
          field_simp [hr_pos.ne']; linarith
        have hnorm : ‖(WithLp.equiv 2 (Fin 4 → ℝ)).symm
            ![p.1.1 1 / r p.1.1, p.1.1 2 / r p.1.1, p.1.1 3 / r p.1.1, p.1.1 4 / r p.1.1]‖ = 1 := by
          nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
            ![p.1.1 1 / r p.1.1, p.1.1 2 / r p.1.1, p.1.1 3 / r p.1.1, p.1.1 4 / r p.1.1])]
        rw [Metric.mem_sphere, dist_zero_right]; exact hnorm⟩)
  invFun z :=
    let t := z.1.1
    let ρ := z.1.2.1
    let y := z.2
    have hy : ‖y.1‖ = 1 := by simp
    have hysq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq y.1
      rw [hy, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
    have hρ_pos : 0 < ρ := by linarith [show 1 < ρ from z.1.2.2]
    have hr_eq : r ![t, ρ * y.1 0, ρ * y.1 1, ρ * y.1 2, ρ * y.1 3] = ρ := by
      unfold r
      have hsum : ∑ j : Fin 4, ((![t, ρ * y.1 0, ρ * y.1 1, ρ * y.1 2, ρ * y.1 3] : Coord5) j.succ) ^ 2 =
          ρ ^ 2 := by
        simp only [Fin.sum_univ_four]
        change (ρ * y.1 0) ^ 2 + (ρ * y.1 1) ^ 2 + (ρ * y.1 2) ^ 2 + (ρ * y.1 3) ^ 2 = ρ ^ 2
        linear_combination ρ ^ 2 * hysq
      rw [hsum, Real.sqrt_sq hρ_pos.le]
    ⟨⟨![t, ρ * y.1 0, ρ * y.1 1, ρ * y.1 2, ρ * y.1 3], by
      change 0 < spatialRadius _; rw [spatialRadius_eq_r, hr_eq]; exact hρ_pos⟩,
      by change 1 < r _; rw [hr_eq]; exact z.1.2.2⟩
  left_inv p := by
    have hr_pos : 0 < r p.1.1 := by have hp : 1 < r p.1.1 := p.2; linarith
    apply Subtype.ext; apply Subtype.ext; ext i
    fin_cases i
    · rfl
    · change r p.1.1 * (p.1.1 1 / r p.1.1) = p.1.1 1; exact mul_div_cancel₀ _ hr_pos.ne'
    · change r p.1.1 * (p.1.1 2 / r p.1.1) = p.1.1 2; exact mul_div_cancel₀ _ hr_pos.ne'
    · change r p.1.1 * (p.1.1 3 / r p.1.1) = p.1.1 3; exact mul_div_cancel₀ _ hr_pos.ne'
    · change r p.1.1 * (p.1.1 4 / r p.1.1) = p.1.1 4; exact mul_div_cancel₀ _ hr_pos.ne'
  right_inv z := by
    rcases z with ⟨⟨t, ⟨ρ, hρ⟩⟩, y⟩
    have hy : ‖y.1‖ = 1 := by simp
    have hysq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq y.1
      rw [hy, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
    have hρ_pos : 0 < ρ := by linarith [show 1 < ρ from hρ]
    have hr_eq : r ![t, ρ * y.1 0, ρ * y.1 1, ρ * y.1 2, ρ * y.1 3] = ρ := by
      unfold r
      have hsum : ∑ j : Fin 4, ((![t, ρ * y.1 0, ρ * y.1 1, ρ * y.1 2, ρ * y.1 3] : Coord5) j.succ) ^ 2 =
          ρ ^ 2 := by
        simp only [Fin.sum_univ_four]
        change (ρ * y.1 0) ^ 2 + (ρ * y.1 1) ^ 2 + (ρ * y.1 2) ^ 2 + (ρ * y.1 3) ^ 2 = ρ ^ 2
        linear_combination ρ ^ 2 * hysq
      rw [hsum, Real.sqrt_sq hρ_pos.le]
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Subtype.ext; exact hr_eq
    · apply Subtype.ext; ext i
      fin_cases i
      · change ρ * y.1 0 / r _ = y.1 0; rw [hr_eq, mul_div_cancel_left₀ _ hρ_pos.ne']
      · change ρ * y.1 1 / r _ = y.1 1; rw [hr_eq, mul_div_cancel_left₀ _ hρ_pos.ne']
      · change ρ * y.1 2 / r _ = y.1 2; rw [hr_eq, mul_div_cancel_left₀ _ hρ_pos.ne']
      · change ρ * y.1 3 / r _ = y.1 3; rw [hr_eq, mul_div_cancel_left₀ _ hρ_pos.ne']
  continuous_toFun := by
    have hr_cont : Continuous (fun p : {p : mpOpen | 1 < r p.1} => r p.1.1) :=
      Ref.continuous_r.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hr_ne : ∀ p : {p : mpOpen | 1 < r p.1}, r p.1.1 ≠ 0 := fun p => by
      have hp : 1 < r p.1.1 := p.2; linarith
    refine (((continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
      (hr_cont.subtype_mk _)).prodMk (Continuous.subtype_mk ?_ _)
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (((continuous_apply 1).comp (continuous_subtype_val.comp continuous_subtype_val)).div hr_cont hr_ne)
    · exact (((continuous_apply 2).comp (continuous_subtype_val.comp continuous_subtype_val)).div hr_cont hr_ne)
    · exact (((continuous_apply 3).comp (continuous_subtype_val.comp continuous_subtype_val)).div hr_cont hr_ne)
    · exact (((continuous_apply 4).comp (continuous_subtype_val.comp continuous_subtype_val)).div hr_cont hr_ne)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine continuous_pi fun i => ?_
    have ht : Continuous (fun z : (ℝ × Set.Ioi (1 : ℝ)) × S3 => z.1.1) := continuous_fst.comp continuous_fst
    have hρ : Continuous (fun z : (ℝ × Set.Ioi (1 : ℝ)) × S3 => z.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hy (k : Fin 4) : Continuous (fun z : (ℝ × Set.Ioi (1 : ℝ)) × S3 => z.2.1 k) :=
      (EuclideanSpace.proj k).continuous.comp (continuous_subtype_val.comp continuous_snd)
    fin_cases i
    · exact ht
    · exact hρ.mul (hy 0)
    · exact hρ.mul (hy 1)
    · exact hρ.mul (hy 2)
    · exact hρ.mul (hy 3)

/-- The domain of outer communications `ℰ = {r > 1}` is simply connected. -/
theorem mpExterior_simplyConnected :
    SimplyConnectedSpace {p : mpOpen | 1 < r p.1} := by
  have hS3 : SimplyConnectedSpace S3 := simplyConnectedSpace_S3
  have hIoi_sc : SimplyConnectedSpace (Set.Ioi (1 : ℝ)) := by
    have hconv : Convex ℝ (Set.Ioi (1 : ℝ)) := convex_Ioi 1
    have hne : (Set.Ioi (1 : ℝ)).Nonempty := ⟨2, by norm_num⟩
    have : ContractibleSpace (Set.Ioi (1 : ℝ)) := hconv.contractibleSpace hne
    exact SimplyConnectedSpace.ofContractible _
  have hR_sc : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  have hprod_sc : SimplyConnectedSpace ((ℝ × Set.Ioi (1 : ℝ)) × S3) := by
    rw [simply_connected_iff_loops_nullhomotopic]
    have hpc : PathConnectedSpace ((ℝ × Set.Ioi (1 : ℝ)) × S3) := inferInstance
    refine ⟨hpc, fun x γ => ?_⟩
    obtain ⟨F1⟩ := SimplyConnectedSpace.paths_homotopic
      (γ.map (continuous_fst.comp continuous_fst)) (Path.refl x.1.1)
    obtain ⟨F2⟩ := SimplyConnectedSpace.paths_homotopic
      (γ.map (continuous_snd.comp continuous_fst)) (Path.refl x.1.2)
    obtain ⟨F3⟩ := SimplyConnectedSpace.paths_homotopic
      (γ.map continuous_snd) (Path.refl x.2)
    exact ⟨{
      toFun := fun q => ((F1 q, F2 q), F3 q)
      continuous_toFun := (F1.continuous.prodMk F2.continuous).prodMk F3.continuous
      map_zero_left := fun t => Prod.ext (Prod.ext (F1.map_zero_left t) (F2.map_zero_left t)) (F3.map_zero_left t)
      map_one_left := fun t => Prod.ext (Prod.ext (F1.map_one_left t) (F2.map_one_left t)) (F3.map_one_left t)
      prop' := fun s t ht => Prod.ext (Prod.ext (F1.prop' s t ht) (F2.prop' s t ht)) (F3.prop' s t ht)
    }⟩
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨⟨⟨mpExteriorHomeo.symm ((0, ⟨2, by norm_num⟩), ⟨WithLp.toLp 2 ![1, 0, 0, 0], by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_four]⟩)⟩, fun a b => ?_⟩, fun x γ => ?_⟩
  · obtain ⟨p⟩ := PathConnectedSpace.joined (mpExteriorHomeo a) (mpExteriorHomeo b)
    exact ⟨(p.map mpExteriorHomeo.symm.continuous).cast
      (mpExteriorHomeo.symm_apply_apply a).symm (mpExteriorHomeo.symm_apply_apply b).symm⟩
  · have hhom := SimplyConnectedSpace.paths_homotopic
      (γ.map mpExteriorHomeo.continuous) (Path.refl (mpExteriorHomeo x))
    have hback := hhom.map ⟨mpExteriorHomeo.symm, mpExteriorHomeo.symm.continuous⟩
    have h1 : (γ.map mpExteriorHomeo.continuous).map mpExteriorHomeo.symm.continuous =
        γ.cast (mpExteriorHomeo.symm_apply_apply x) (mpExteriorHomeo.symm_apply_apply x) :=
      Path.ext (funext fun t => mpExteriorHomeo.symm_apply_apply (γ t))
    have h2 : (Path.refl (mpExteriorHomeo x)).map mpExteriorHomeo.symm.continuous =
        (Path.refl x).cast (mpExteriorHomeo.symm_apply_apply x) (mpExteriorHomeo.symm_apply_apply x) :=
      Path.ext (funext fun _ => mpExteriorHomeo.symm_apply_apply x)
    rw [h1, h2] at hback
    obtain ⟨F⟩ := hback
    exact ⟨{
      toFun := F
      continuous_toFun := F.continuous
      map_zero_left := F.map_zero_left
      map_one_left := F.map_one_left
      prop' := F.prop'
    }⟩

end SimplyConnectedExterior

/-! ## Section 3: Slice `Σ`, smooth `SpacelikeMarking`, and `KillingHorizon` -/

section SliceAndHorizon

/-- `U(1)²`-invariant acausal partial Cauchy slice `Σ = {x₀ = 0, r ≥ 1}`. -/
def mpSlice : Set mpOpen :=
  {p : mpOpen | p.1 0 = 0 ∧ 1 ≤ r p.1}

/-- Open spatial coordinate domain `{x ∈ ℝ⁴ | 1 < ‖x‖₂}` for the interior `Σ ∩ ℰ`. -/
def mpSliceInt : TopologicalSpace.Opens Coord4 :=
  ⟨{x : Coord4 | 1 < Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)},
    isOpen_lt continuous_const (Real.continuous_sqrt.comp (by
      have h (k : Fin 4) : Continuous (fun x : Coord4 => x k ^ 2) := (continuous_apply k).pow 2
      exact (((h 0).add (h 1)).add (h 2)).add (h 3)))⟩

/-- Smooth embedding of `mpSliceInt` onto `Σ ∩ ℰ`. -/
def mpSliceMap (x : mpSliceInt) : mpOpen :=
  ⟨![0, x.1 0, x.1 1, x.1 2, x.1 3], by
    change 0 < spatialRadius _
    unfold spatialRadius
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
    have hx : 1 < Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2) := x.2
    linarith⟩

private def sliceEmbedCLM : Coord4 →L[ℝ] Coord5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ![0, x 0, x 1, x 2, x 3]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

private def sliceSplitCLE : (Coord4 × ℝ) ≃L[ℝ] Coord5 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ![p.2, p.1 0, p.1 1, p.1 2, p.1 3]
      invFun := fun y => (![y 1, y 2, y 3, y 4], y 0)
      left_inv := fun ⟨x, t⟩ => Prod.ext (by ext i; fin_cases i <;> rfl) rfl
      right_inv := fun y => by ext i; fin_cases i <;> rfl
      map_add' := fun ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ => by ext i; fin_cases i <;> simp
      map_smul' := fun c ⟨x, t⟩ => by ext i; fin_cases i <;> simp }

lemma mpSliceMap_smoothEmbedding :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) ∞ mpSliceMap := by
  have hemb : Topology.IsEmbedding mpSliceMap := by
    have hval : (Subtype.val : mpOpen → Coord5) ∘ mpSliceMap =
        sliceSplitCLE ∘ (fun x : mpSliceInt => (x.1, (0 : ℝ))) := rfl
    have he1 : Topology.IsEmbedding (fun x : mpSliceInt => (x.1, (0 : ℝ))) :=
      ⟨Topology.IsInducing.of_comp (continuous_subtype_val.prodMk continuous_const)
          continuous_fst Topology.IsInducing.subtypeVal,
        fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩
    have hcomp : Topology.IsEmbedding ((Subtype.val : mpOpen → Coord5) ∘ mpSliceMap) := by
      rw [hval]; exact sliceSplitCLE.toHomeomorph.isEmbedding.comp he1
    exact (Topology.IsEmbedding.of_comp_iff Topology.IsEmbedding.subtypeVal).mp hcomp
  have himm : Manifold.IsImmersionOfComplement ℝ 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) ∞ mpSliceMap := by
    intro q
    apply Manifold.IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
      hemb.continuous.continuousAt sliceSplitCLE
    intro y hy
    have e := (extChartAt 𝓘(ℝ, Coord4) q).right_inv hy
    change ((extChartAt 𝓘(ℝ, Coord4) q).symm y : Coord4) = y at e
    change (![0, ((extChartAt 𝓘(ℝ, Coord4) q).symm y).1 0, ((extChartAt 𝓘(ℝ, Coord4) q).symm y).1 1,
      ((extChartAt 𝓘(ℝ, Coord4) q).symm y).1 2, ((extChartAt 𝓘(ℝ, Coord4) q).symm y).1 3] : Coord5) =
      sliceSplitCLE (y, 0)
    rw [e]; rfl
  exact ⟨himm.isImmersion, hemb⟩

private lemma mfderiv_mpSliceMap (q : mpSliceInt) (v : Coord4) :
    mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) mpSliceMap q v = sliceEmbedCLM v := by
  let vT : TangentSpace 𝓘(ℝ, Coord4) q := v
  have hmd : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) mpSliceMap q :=
    (mpSliceMap_smoothEmbedding.contMDiff q).mdifferentiableAt (by simp)
  have hsub : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) (mpSliceMap q) :=
    (contMDiff_subtype_val (U := mpOpen) (n := ∞)).mdifferentiable (by simp) (mpSliceMap q)
  have h1 := DFunLike.congr_fun (mfderiv_comp q hsub hmd) vT
  let w : Coord5 := mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) mpSliceMap q vT
  change mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) (sliceEmbedCLM ∘ (Subtype.val : mpSliceInt → Coord4)) q vT =
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) (mpSliceMap q) w at h1
  rw [mfderiv_mpOpen_val_apply (mpSliceMap q) w] at h1
  have hsub4 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (Subtype.val : mpSliceInt → Coord4) q :=
    (contMDiff_subtype_val (U := mpSliceInt) (n := ∞)).mdifferentiable (by simp) q
  rw [mfderiv_comp q sliceEmbedCLM.differentiableAt.mdifferentiableAt hsub4] at h1
  have hid4 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (Subtype.val : mpSliceInt → Coord4) q vT = v := by
    have hev : ((Subtype.val : mpSliceInt → Coord4) ∘ (chartAt Coord4 q).symm) =ᶠ[𝓝 q.1] id := by
      filter_upwards [mpSliceInt.isOpen.mem_nhds q.2] with z hz
      have hsrc : (⟨z, hz⟩ : mpSliceInt) ∈ (chartAt Coord4 q).source :=
        ⟨trivial, mem_chart_source Coord4 z⟩
      have hrt := (chartAt Coord4 q).right_inv ((chartAt Coord4 q).map_source hsrc)
      exact hrt
    simp only [mfderiv, hsub4, ↓reduceIte, writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, chartAt_self_eq,
      Function.id_comp, Function.comp_id, range_id, fderivWithin_univ]
    rw [show (↑(OpenPartialHomeomorph.refl Coord4) : Coord4 → Coord4) = id from rfl,
      Function.id_comp, show (chartAt Coord4 q : mpSliceInt → Coord4) q = q.1 from rfl,
      hev.fderiv_eq, fderiv_id]
    rfl
  change mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) sliceEmbedCLM q.1
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (Subtype.val : mpSliceInt → Coord4) q vT) = _ at h1
  rw [hid4, mfderiv_eq_fderiv, sliceEmbedCLM.fderiv] at h1
  exact h1.symm

/-- Smooth embedded `SpacelikeMarking` on the slice interior `Σ ∩ ℰ`. -/
def mpSliceMarking (a : ℝ) : SpacelikeMarking (mpMetric a) Coord4 mpSliceInt where
  map := mpSliceMap
  embedded := mpSliceMap_smoothEmbedding
  normal s :=
    (Real.sqrt (1 + Ref.mass a a / Ref.omega a a (mpSliceMap s).1))⁻¹ • mpTimeVec a (mpSliceMap s).1
  smoothNormal := by
    have hdom : (mpOpen : Set Coord5) = {x : Coord5 | 0 < r x} := by
      ext x; change 0 < spatialRadius x ↔ 0 < r x; rw [spatialRadius_eq_r]
    have hsm_n : ContDiffOn ℝ ∞ Ref.n {x : Coord5 | 0 < r x} := by
      refine contDiffOn_pi.mpr fun i => ?_
      by_cases hi : i = 0
      · simp [Ref.n, hi]; exact contDiffOn_const
      · simp only [Ref.n, ite_eq_right hi]
        exact ((ContinuousLinearMap.proj (R := ℝ) i).contDiff.contDiffOn).div Ref.smooth_r
          fun x hx => hx.ne'
    have hsm_ω : ContDiffOn ℝ ∞ (Ref.omega a a) {x : Coord5 | 0 < r x} :=
      ((Ref.smooth_r.pow 2).add contDiffOn_const).congr fun x hx => omega_equal a hx
    have hω_ne : ∀ x ∈ {x : Coord5 | 0 < r x}, Ref.omega a a x ≠ 0 := fun x hx =>
      (Ref.omega_pos hx a a).ne'
    have htv : ContDiffOn ℝ ∞ (mpTimeVec a) {x : Coord5 | 0 < r x} := by
      unfold mpTimeVec
      exact ((contDiffOn_const.add (contDiffOn_const.div hsm_ω hω_ne)).smul contDiffOn_const).sub
        ((contDiffOn_const.div hsm_ω hω_ne).smul hsm_n)
    have hc_pos : ∀ x ∈ {x : Coord5 | 0 < r x}, 0 < 1 + Ref.mass a a / Ref.omega a a x := fun x hx => by
      have hm : 0 < Ref.mass a a := by unfold Ref.mass; positivity
      have hω : 0 < Ref.omega a a x := Ref.omega_pos hx a a
      positivity
    let F : Coord5 → Coord5 :=
      fun x => (Real.sqrt (1 + Ref.mass a a / Ref.omega a a x))⁻¹ • mpTimeVec a x
    have hnorm_cd : ContDiffOn ℝ ∞ F (mpOpen : Set Coord5) := by
      rw [hdom]
      have hc_sm : ContDiffOn ℝ ∞ (fun x => 1 + Ref.mass a a / Ref.omega a a x) {x : Coord5 | 0 < r x} :=
        contDiffOn_const.add (contDiffOn_const.div hsm_ω hω_ne)
      have hsq_sm : ContDiffOn ℝ ∞ (fun x => Real.sqrt (1 + Ref.mass a a / Ref.omega a a x))
          {x : Coord5 | 0 < r x} :=
        fun x hx => (Real.contDiffAt_sqrt (hc_pos x hx).ne').comp_contDiffWithinAt x (hc_sm x hx)
      exact (hsq_sm.inv fun x hx => (Real.sqrt_pos.mpr (hc_pos x hx)).ne').smul htv
    exact (contMDiff_mpOpen_tangentField (X := fun p => F p.1) (fun _ => rfl) hnorm_cd).comp
      mpSliceMap_smoothEmbedding.contMDiff
  unit s := by
    have hx : 0 < r (mpSliceMap s).1 := (spatialRadius_eq_r (mpSliceMap s).1) ▸ (mpSliceMap s).2
    have hm : 0 < Ref.mass a a := by unfold Ref.mass; positivity
    have hω : 0 < Ref.omega a a (mpSliceMap s).1 := Ref.omega_pos hx a a
    let c : ℝ := 1 + Ref.mass a a / Ref.omega a a (mpSliceMap s).1
    have hc : 0 < c := by positivity
    change matCLM (reference a a (mpSliceMap s).1) ((Real.sqrt c)⁻¹ • mpTimeVec a (mpSliceMap s).1)
        ((Real.sqrt c)⁻¹ • mpTimeVec a (mpSliceMap s).1) = -1
    rw [matCLM_apply]
    simp only [Ref.form_dot, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← Ref.form_dot, form_mpTimeVec_self a hx]
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    calc (Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * -(1 + Ref.mass a a / Ref.omega a a (mpSliceMap s).1))
        = -(c / Real.sqrt c ^ 2) := by dsimp [c]; field_simp [hne]
      _ = -1 := by rw [hsq, div_self hc.ne']
  orth s v := by
    have hx : 0 < r (mpSliceMap s).1 := (spatialRadius_eq_r (mpSliceMap s).1) ▸ (mpSliceMap s).2
    rw [mfderiv_mpSliceMap s v]
    change matCLM (reference a a (mpSliceMap s).1)
        ((Real.sqrt (1 + Ref.mass a a / Ref.omega a a (mpSliceMap s).1))⁻¹ • mpTimeVec a (mpSliceMap s).1)
        (sliceEmbedCLM v) = 0
    rw [matCLM_apply, Ref.form_dot, smul_dotProduct, smul_eq_mul, ← Ref.form_dot,
      form_mpTimeVec a hx]
    simp [sliceEmbedCLM]
  spacelike s v hv := by
    have hx : 0 < r (mpSliceMap s).1 := (spatialRadius_eq_r (mpSliceMap s).1) ▸ (mpSliceMap s).2
    unfold LorentzianMetric.sliceFlat
    simp only [ContinuousLinearMap.comp_apply]
    rw [mfderiv_mpSliceMap s v]
    change 0 < matCLM (reference a a (mpSliceMap s).1) (sliceEmbedCLM v) (sliceEmbedCLM v)
    rw [matCLM_apply]
    refine Ref.spatial a a hx (sliceEmbedCLM v) rfl ?_
    intro h0
    let v' : Coord4 := v
    have hv' : v' = 0 := by
      ext i
      have hi := congrFun h0 i.succ
      fin_cases i <;> simpa [sliceEmbedCLM, v'] using hi
    exact hv hv'

/-- Embedding of `S³` as the horizon cross-section `Σ ∩ ℋ⁺`. -/
def mpHorizonEmb (y : S3) : mpOpen :=
  ⟨![0, y.1 0, y.1 1, y.1 2, y.1 3], by
    change 0 < spatialRadius _
    have hy : ‖y.1‖ = 1 := by simp
    have hsq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq y.1
      rw [hy, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
    unfold spatialRadius
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
    rw [hsq, Real.sqrt_one]; norm_num⟩

lemma mpHorizonEmb_r (y : S3) : r (mpHorizonEmb y).1 = 1 := by
  have hy : ‖y.1‖ = 1 := by simp
  have hsq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq y.1
    rw [hy, one_pow] at h1
    simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
  unfold r
  simp only [Fin.sum_univ_four]
  change Real.sqrt (y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2) = 1
  rw [hsq, Real.sqrt_one]

/-- Full 4D horizon map `HorizonCylinder S3 → mpOpen` sending `(s, y) ↦ stationFlow s (horizonEmb y)`. -/
def mpHorizonFlowMap (z : HorizonCylinder S3) : mpOpen :=
  mpStationFlow z.1 (mpHorizonEmb z.2)

lemma mpHorizonFlowMap_val (z : HorizonCylinder S3) :
    (mpHorizonFlowMap z).1 = ![z.1, z.2.1 0, z.2.1 1, z.2.1 2, z.2.1 3] := by
  have hsingle : (z.1 • Pi.single (0 : Fin 5) (1 : ℝ) : Coord5) = ![z.1, 0, 0, 0, 0] := by
    ext i; fin_cases i <;> simp
  ext i
  change (mpHorizonEmb z.2).1 i + (z.1 • Pi.single (0 : Fin 5) (1 : ℝ) : Coord5) i = _
  rw [hsingle]
  fin_cases i <;> simp [mpHorizonEmb]

lemma mpHorizonFlowMap_r (z : HorizonCylinder S3) : r (mpHorizonFlowMap z).1 = 1 := by
  change r (timeShift5 z.1 (mpHorizonEmb z.2).1) = 1
  rw [r_timeShift5, mpHorizonEmb_r]

private abbrev IoiOpen : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioi (-1 : ℝ), isOpen_Ioi⟩

private def mpPolarEquiv : (HorizonCylinder S3 × IoiOpen) ≃ₜ mpOpen where
  toFun q :=
    let s := q.1.1
    let y := q.1.2
    let t := q.2.1
    have hy : ‖y.1‖ = 1 := by simp
    have hysq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq y.1
      rw [hy, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
    have hpos : 0 < 1 + t := by linarith [show -1 < t from q.2.2]
    ⟨![s, (1 + t) * y.1 0, (1 + t) * y.1 1, (1 + t) * y.1 2, (1 + t) * y.1 3], by
      change 0 < spatialRadius _; rw [spatialRadius_eq_r]
      unfold r
      have hsum : ∑ j : Fin 4, ((![s, (1 + t) * y.1 0, (1 + t) * y.1 1,
          (1 + t) * y.1 2, (1 + t) * y.1 3] : Coord5) j.succ) ^ 2 = (1 + t) ^ 2 := by
        simp only [Fin.sum_univ_four]
        change ((1 + t) * y.1 0) ^ 2 + ((1 + t) * y.1 1) ^ 2 +
          ((1 + t) * y.1 2) ^ 2 + ((1 + t) * y.1 3) ^ 2 = (1 + t) ^ 2
        linear_combination (1 + t) ^ 2 * hysq
      rw [hsum, Real.sqrt_sq hpos.le]; exact hpos⟩
  invFun p :=
    have hx : 0 < r p.1 := (spatialRadius_eq_r p.1) ▸ p.2
    ((p.1 0, ⟨(WithLp.equiv 2 (Fin 4 → ℝ)).symm
      ![p.1 1 / r p.1, p.1 2 / r p.1, p.1 3 / r p.1, p.1 4 / r p.1], by
      have hsq : ‖(WithLp.equiv 2 (Fin 4 → ℝ)).symm
          ![p.1 1 / r p.1, p.1 2 / r p.1, p.1 3 / r p.1, p.1 4 / r p.1]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h := Ref.r_sq p.1
        field_simp [hx.ne']; linarith
      have hnorm : ‖(WithLp.equiv 2 (Fin 4 → ℝ)).symm
          ![p.1 1 / r p.1, p.1 2 / r p.1, p.1 3 / r p.1, p.1 4 / r p.1]‖ = 1 := by
        nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
          ![p.1 1 / r p.1, p.1 2 / r p.1, p.1 3 / r p.1, p.1 4 / r p.1])]
      rw [Metric.mem_sphere, dist_zero_right]; exact hnorm⟩),
     ⟨r p.1 - 1, by change -1 < r p.1 - 1; linarith⟩)
  left_inv q := by
    rcases q with ⟨⟨s, y⟩, ⟨t, ht⟩⟩
    have hy : ‖y.1‖ = 1 := by simp
    have hysq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq y.1
      rw [hy, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
    have hpos : 0 < 1 + t := by linarith [show -1 < t from ht]
    have hreq : r ![s, (1 + t) * y.1 0, (1 + t) * y.1 1, (1 + t) * y.1 2, (1 + t) * y.1 3] = 1 + t := by
      unfold r
      have hsum : ∑ j : Fin 4, ((![s, (1 + t) * y.1 0, (1 + t) * y.1 1,
          (1 + t) * y.1 2, (1 + t) * y.1 3] : Coord5) j.succ) ^ 2 = (1 + t) ^ 2 := by
        simp only [Fin.sum_univ_four]
        change ((1 + t) * y.1 0) ^ 2 + ((1 + t) * y.1 1) ^ 2 +
          ((1 + t) * y.1 2) ^ 2 + ((1 + t) * y.1 3) ^ 2 = (1 + t) ^ 2
        linear_combination (1 + t) ^ 2 * hysq
      rw [hsum, Real.sqrt_sq hpos.le]
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Subtype.ext; ext i
        fin_cases i
        · change (1 + t) * y.1 0 / r _ = y.1 0; rw [hreq, mul_div_cancel_left₀ _ hpos.ne']
        · change (1 + t) * y.1 1 / r _ = y.1 1; rw [hreq, mul_div_cancel_left₀ _ hpos.ne']
        · change (1 + t) * y.1 2 / r _ = y.1 2; rw [hreq, mul_div_cancel_left₀ _ hpos.ne']
        · change (1 + t) * y.1 3 / r _ = y.1 3; rw [hreq, mul_div_cancel_left₀ _ hpos.ne']
    · apply Subtype.ext; change r _ - 1 = t; rw [hreq]; ring
  right_inv p := by
    have hx : 0 < r p.1 := (spatialRadius_eq_r p.1) ▸ p.2
    apply Subtype.ext; ext i
    fin_cases i
    · rfl
    · change (1 + (r p.1 - 1)) * (p.1 1 / r p.1) = p.1 1; ring_nf; field_simp [hx.ne']
    · change (1 + (r p.1 - 1)) * (p.1 2 / r p.1) = p.1 2; ring_nf; field_simp [hx.ne']
    · change (1 + (r p.1 - 1)) * (p.1 3 / r p.1) = p.1 3; ring_nf; field_simp [hx.ne']
    · change (1 + (r p.1 - 1)) * (p.1 4 / r p.1) = p.1 4; ring_nf; field_simp [hx.ne']
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hs : Continuous (fun q : HorizonCylinder S3 × IoiOpen => q.1.1) :=
      continuous_fst.comp continuous_fst
    have ht : Continuous (fun q : HorizonCylinder S3 × IoiOpen => 1 + q.2.1) :=
      continuous_const.add (continuous_subtype_val.comp continuous_snd)
    have hy (k : Fin 4) : Continuous (fun q : HorizonCylinder S3 × IoiOpen => q.1.2.1 k) :=
      (EuclideanSpace.proj k).continuous.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    fin_cases i
    · exact hs
    · exact ht.mul (hy 0)
    · exact ht.mul (hy 1)
    · exact ht.mul (hy 2)
    · exact ht.mul (hy 3)
  continuous_invFun := by
    have hr_cont : Continuous (fun p : mpOpen => r p.1) := Ref.continuous_r.comp continuous_subtype_val
    have hr_ne : ∀ p : mpOpen, r p.1 ≠ 0 := fun p => by
      have hp : 0 < spatialRadius p.1 := p.2
      rw [spatialRadius_eq_r] at hp
      exact hp.ne'
    refine (((continuous_apply 0).comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _)).prodMk
      ((hr_cont.sub continuous_const).subtype_mk _)
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact ((continuous_apply 1).comp continuous_subtype_val).div hr_cont hr_ne
    · exact ((continuous_apply 2).comp continuous_subtype_val).div hr_cont hr_ne
    · exact ((continuous_apply 3).comp continuous_subtype_val).div hr_cont hr_ne
    · exact ((continuous_apply 4).comp continuous_subtype_val).div hr_cont hr_ne

private def cylSplitCLE : ((ℝ × Vec3) × ℝ) ≃L[ℝ] Coord5 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => ![q.1.1, q.1.2 0, q.1.2 1, q.1.2 2, q.2]
      invFun := fun y => ((y 0, (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![y 1, y 2, y 3]), y 4)
      left_inv := fun ⟨⟨s, v⟩, t⟩ => by
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · ext i; fin_cases i <;> rfl
        · rfl
      right_inv := fun y => by ext i; fin_cases i <;> rfl
      map_add' := fun ⟨⟨s₁, v₁⟩, t₁⟩ ⟨⟨s₂, v₂⟩, t₂⟩ => by ext i; fin_cases i <;> simp
      map_smul' := fun c ⟨⟨s, v⟩, t⟩ => by ext i; fin_cases i <;> simp }

private def cylToProd : HorizonCylinder S3 → ℝ × S3 := fun x => x

private def prodToCyl : ℝ × S3 → HorizonCylinder S3 := fun x => x

private lemma contMDiff_cylToProd :
    ContMDiff 𝓘(ℝ, ℝ × Vec3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) ∞ cylToProd := by
  have hcast : ∀ {I₁ I₂ : ModelWithCorners ℝ (ℝ × Vec3) (ℝ × Vec3)}, I₁ = I₂ →
      ContMDiff I₁ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) ∞ cylToProd →
      ContMDiff I₂ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) ∞ cylToProd := by
    rintro _ _ rfl h; exact h
  exact hcast (modelWithCornersSelf_prod (𝕜 := ℝ) (E := ℝ) (F := Vec3)).symm
    (contMDiff_id (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (M := ℝ × S3))

private lemma contMDiff_prodToCyl :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, ℝ × Vec3) ∞ prodToCyl := by
  have hcast : ∀ {I₁ I₂ : ModelWithCorners ℝ (ℝ × Vec3) (ℝ × Vec3)}, I₁ = I₂ →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) I₁ ∞ prodToCyl →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) I₂ ∞ prodToCyl := by
    rintro _ _ rfl h; exact h
  exact hcast (modelWithCornersSelf_prod (𝕜 := ℝ) (E := ℝ) (F := Vec3)).symm
    (contMDiff_id (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (M := ℝ × S3))

private lemma contMDiff_mpPolarEquiv :
    ContMDiff (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord5) ∞ mpPolarEquiv := by
  refine contMDiff_mpOpen_of_val_manifold ?_
  have hs : ContMDiff (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : HorizonCylinder S3 × IoiOpen => q.1.1) :=
    (contMDiff_fst.comp contMDiff_cylToProd).comp contMDiff_fst
  have ht : ContMDiff (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : HorizonCylinder S3 × IoiOpen => 1 + q.2.1) :=
    contMDiff_const.add ((contMDiff_subtype_val (U := IoiOpen) (n := ∞)).comp contMDiff_snd)
  have hy_vec : ContMDiff (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec4) ∞
      (fun q : HorizonCylinder S3 × IoiOpen => (q.1.2 : Vec4)) :=
    (contMDiff_coe_sphere (n := 3) (E := Vec4) (m := ∞)).comp
      ((contMDiff_snd.comp contMDiff_cylToProd).comp contMDiff_fst)
  have hy (k : Fin 4) : ContMDiff (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : HorizonCylinder S3 × IoiOpen => q.1.2.1 k) :=
    (EuclideanSpace.proj k).contDiff.contMDiff.comp hy_vec
  have hmul (f g : HorizonCylinder S3 × IoiOpen → ℝ)
      (hf : ContMDiff (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f)
      (hg : ContMDiff (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ g) :
      ContMDiff (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q => f q * g q) :=
    fun q => (hf.smul hg q).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [smul_eq_mul])
  rw [contMDiff_pi_module_iff]
  intro i
  fin_cases i
  · exact hs
  · exact hmul _ _ ht (hy 0)
  · exact hmul _ _ ht (hy 1)
  · exact hmul _ _ ht (hy 2)
  · exact hmul _ _ ht (hy 3)

private lemma contMDiff_mpPolarEquiv_symm :
    ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) ∞ mpPolarEquiv.symm := by
  have hdom : (mpOpen : Set Coord5) = {x : Coord5 | 0 < r x} := by
    ext x; change 0 < spatialRadius x ↔ 0 < r x; rw [spatialRadius_eq_r]
  have hr_md : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun p : mpOpen => r p.1) :=
    contMDiff_mpOpen_of_contDiffOn (by rw [hdom]; exact Ref.smooth_r)
  have h0_md : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun p : mpOpen => p.1 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 0).contDiff.contMDiff.comp
      (contMDiff_subtype_val (U := mpOpen) (n := ∞))
  have hvec_cd : ContDiffOn ℝ ∞ (fun x : Coord5 =>
      (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![x 1 / r x, x 2 / r x, x 3 / r x, x 4 / r x])
      (mpOpen : Set Coord5) := by
    rw [hdom]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 5)).contDiff.contDiffOn).div Ref.smooth_r fun x hx => hx.ne'
    · exact ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 5)).contDiff.contDiffOn).div Ref.smooth_r fun x hx => hx.ne'
    · exact ((ContinuousLinearMap.proj (R := ℝ) (3 : Fin 5)).contDiff.contDiffOn).div Ref.smooth_r fun x hx => hx.ne'
    · exact ((ContinuousLinearMap.proj (R := ℝ) (4 : Fin 5)).contDiff.contDiffOn).div Ref.smooth_r fun x hx => hx.ne'
  have hS3_md : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Vec3) ∞ (fun p : mpOpen => (mpPolarEquiv.symm p).1.2) :=
    ContMDiff.codRestrict_sphere (contMDiff_mpOpen_of_contDiffOn hvec_cd) _
  have hcyl_md : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ × Vec3) ∞ (fun p : mpOpen => (mpPolarEquiv.symm p).1) :=
    contMDiff_prodToCyl.comp (h0_md.prodMk hS3_md)
  have hIoi_md : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun p : mpOpen => (mpPolarEquiv.symm p).2) := by
    intro p
    have hval : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun q : mpOpen => r q.1 - 1) p :=
      (hr_md p).sub contMDiffAt_const
    have htgt : (chartAt ℝ (mpPolarEquiv.symm p).2).target = Set.Ioi (-1 : ℝ) := by
      ext y; constructor
      · intro hy
        have hinv := (chartAt ℝ (mpPolarEquiv.symm p).2).right_inv hy
        change ((chartAt ℝ (mpPolarEquiv.symm p).2).symm y).1 = y at hinv
        rw [← hinv]; exact ((chartAt ℝ (mpPolarEquiv.symm p).2).symm y).2
      · intro hy
        have hsrc : (⟨y, hy⟩ : IoiOpen) ∈ (chartAt ℝ (mpPolarEquiv.symm p).2).source :=
          ⟨trivial, mem_chart_source ℝ y⟩
        exact (chartAt ℝ (mpPolarEquiv.symm p).2).map_source hsrc
    have hr_pos : 0 < r p.1 := by
      have h := p.2; change 0 < spatialRadius p.1 at h; rwa [spatialRadius_eq_r] at h
    have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (chartAt ℝ (mpPolarEquiv.symm p).2).symm (r p.1 - 1) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
        (by rw [htgt]; change -1 < r p.1 - 1; linarith)
    refine (hc.comp p hval).congr_of_eventuallyEq ?_
    filter_upwards with q
    have hq : (mpPolarEquiv.symm q).2 ∈ (chartAt ℝ (mpPolarEquiv.symm p).2).source :=
      ⟨trivial, mem_chart_source ℝ (mpPolarEquiv.symm q).2.1⟩
    exact ((chartAt ℝ (mpPolarEquiv.symm p).2).left_inv hq).symm
  exact hcyl_md.prodMk hIoi_md

lemma mpHorizonFlowMap_smoothEmbedding :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) ∞ mpHorizonFlowMap := by
  have hfactor : ∀ z : HorizonCylinder S3,
      mpHorizonFlowMap z = mpPolarEquiv (z, (⟨0, by norm_num⟩ : IoiOpen)) := by
    intro z
    apply Subtype.ext
    rw [mpHorizonFlowMap_val]
    ext i; fin_cases i <;> simp [mpPolarEquiv]
  have hemb : Topology.IsEmbedding mpHorizonFlowMap := by
    have heq : mpHorizonFlowMap = mpPolarEquiv ∘ fun z : HorizonCylinder S3 => (z, (⟨0, by norm_num⟩ : IoiOpen)) :=
      funext hfactor
    rw [heq]
    have he1 : Topology.IsEmbedding (fun z : HorizonCylinder S3 => (z, (⟨0, by norm_num⟩ : IoiOpen))) :=
      ⟨Topology.IsInducing.of_comp (continuous_id.prodMk continuous_const)
          continuous_fst Topology.IsInducing.id,
        fun _ _ h => congrArg Prod.fst h⟩
    exact mpPolarEquiv.isEmbedding.comp he1
  have himm : Manifold.IsImmersionOfComplement ℝ 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) ∞ mpHorizonFlowMap := by
    intro z
    let domC : OpenPartialHomeomorph (HorizonCylinder S3) (ℝ × Vec3) := chartAt (ℝ × Vec3) z
    let ioiC : OpenPartialHomeomorph IoiOpen ℝ := chartAt ℝ (⟨0, by norm_num⟩ : IoiOpen)
    let codC : OpenPartialHomeomorph mpOpen Coord5 :=
      (mpPolarEquiv.symm.transOpenPartialHomeomorph (domC.prod ioiC)).transHomeomorph cylSplitCLE.toHomeomorph
    have hdom_mem : z ∈ domC.source := mem_chart_source _ z
    have hioi_mem : (⟨0, by norm_num⟩ : IoiOpen) ∈ ioiC.source := mem_chart_source _ _
    have hcod_mem : mpHorizonFlowMap z ∈ codC.source := by
      simp [codC, hfactor z, hdom_mem, hioi_mem]
    have hdom_atlas : domC ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × Vec3) ∞ (HorizonCylinder S3) :=
      IsManifold.chart_mem_maximalAtlas z
    have hioi_atlas : ioiC ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ IoiOpen :=
      IsManifold.chart_mem_maximalAtlas _
    have hcod_atlas : codC ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ mpOpen := by
      refine codC.mem_maximalAtlas_of_contMDiffOn ?_ ?_
      · have hprod_cd : ContMDiffOn (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ))
            (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) ∞ (domC.prod ioiC) (domC.prod ioiC).source :=
          (contMDiffOn_of_mem_maximalAtlas hdom_atlas).prodMap
            (contMDiffOn_of_mem_maximalAtlas hioi_atlas)
        have h1 : ContMDiffOn 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) ∞
            ((domC.prod ioiC) ∘ mpPolarEquiv.symm) codC.source :=
          hprod_cd.comp contMDiff_mpPolarEquiv_symm.contMDiffOn (fun p hp => hp)
        let L₁ : (ℝ × Vec3) →L[ℝ] Coord5 :=
          cylSplitCLE.toContinuousLinearMap.comp (.inl ℝ (ℝ × Vec3) ℝ)
        let L₂ : ℝ →L[ℝ] Coord5 :=
          cylSplitCLE.toContinuousLinearMap.comp (.inr ℝ (ℝ × Vec3) ℝ)
        have hL : ContMDiff (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord5) ∞ cylSplitCLE :=
          ((L₁.contDiff.contMDiff.comp contMDiff_fst).add
            (L₂.contDiff.contMDiff.comp contMDiff_snd)).congr fun ⟨a, b⟩ => by
              change cylSplitCLE (a, b) = L₁ a + L₂ b
              simp [L₁, L₂, ← map_add]
        exact hL.comp_contMDiffOn h1
      · have hprod_symm : ContMDiffOn (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ))
            (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) ∞ (domC.prod ioiC).symm (domC.prod ioiC).target :=
          (contMDiffOn_symm_of_mem_maximalAtlas hdom_atlas).prodMap
            (contMDiffOn_symm_of_mem_maximalAtlas hioi_atlas)
        have hL_symm : ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) ∞ cylSplitCLE.symm :=
          (((ContinuousLinearMap.fst ℝ (ℝ × Vec3) ℝ).comp
              cylSplitCLE.symm.toContinuousLinearMap).contDiff.contMDiff).prodMk
            (((ContinuousLinearMap.snd ℝ (ℝ × Vec3) ℝ).comp
              cylSplitCLE.symm.toContinuousLinearMap).contDiff.contMDiff)
        have h1 : ContMDiffOn 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) ∞
            ((domC.prod ioiC).symm ∘ cylSplitCLE.symm) codC.target :=
          hprod_symm.comp hL_symm.contMDiffOn (fun y hy => hy)
        exact contMDiff_mpPolarEquiv.comp_contMDiffOn h1
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
      hemb.continuous.continuousAt cylSplitCLE domC codC hdom_mem hcod_mem hdom_atlas hcod_atlas ?_
    intro w hw
    simp only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe, range_id, inter_univ] at hw
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq]
    have hinv : domC (domC.symm w) = w := domC.right_inv hw
    have h0 : ioiC (⟨0, by norm_num⟩ : IoiOpen) = 0 := rfl
    rw [hfactor (domC.symm w)]
    change cylSplitCLE ((domC.prod ioiC) (mpPolarEquiv.symm (mpPolarEquiv (domC.symm w, ⟨0, by norm_num⟩)))) =
      cylSplitCLE (w, 0)
    rw [mpPolarEquiv.symm_apply_apply]
    change cylSplitCLE (domC (domC.symm w), ioiC (⟨0, by norm_num⟩ : IoiOpen)) = cylSplitCLE (w, 0)
    rw [hinv, h0]
  exact ⟨himm.isImmersion, hemb⟩

/-- Horizon Killing generator `K_H = T + Ω (Φ₁ + Φ₂)` with `Ω = a / (1 + a²)`. -/
def mpHorizonGen (a : ℝ) : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) mpOpen :=
  fun p => mpT p + (a / (1 + a ^ 2)) • mpΦ₁ p + (a / (1 + a ^ 2)) • mpΦ₂ p

private lemma coord_killing_of_rot_isom (a : ℝ)
    (R : ℝ → Coord5 →L[ℝ] Coord5) (K_clm : Coord5 →L[ℝ] Coord5)
    (hR0 : R 0 = ContinuousLinearMap.id ℝ Coord5)
    (hR_deriv : ∀ u : Coord5, HasDerivAt (fun t => R t u) (K_clm u) 0)
    (hR_isom : ∀ (t : ℝ) (p : mpOpen) (u v : Coord5),
      form (reference a a (R t p.1)) (R t u) (R t v) = form (reference a a p.1) u v)
    (p : mpOpen) (i j : Fin 5) :
    fderiv ℝ (fun x => reference a a x i j) p.1 (K_clm p.1) +
      form (reference a a p.1) (K_clm (Pi.single i 1)) (Pi.single j 1) +
      form (reference a a p.1) (Pi.single i 1) (K_clm (Pi.single j 1)) = 0 := by
  have hx : 0 < r p.1 := (spatialRadius_eq_r p.1) ▸ p.2
  let u : Coord5 := Pi.single i 1
  let v : Coord5 := Pi.single j 1
  have hconst : (fun t : ℝ => form (reference a a (R t p.1)) (R t u) (R t v)) =
      fun _ => form (reference a a p.1) u v := by
    ext t; exact hR_isom t p u v
  have hterm : ∀ k l : Fin 5,
      HasDerivAt (fun t => R t u k * (reference a a (R t p.1) k l * R t v l))
        (K_clm u k * (reference a a p.1 k l * v l) +
          u k * (fderiv ℝ (fun x => reference a a x k l) p.1 (K_clm p.1) * v l +
            reference a a p.1 k l * K_clm v l)) 0 := by
    intro k l
    have hdu : HasDerivAt (fun t => R t u k) (K_clm u k) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).hasFDerivAt.comp_hasDerivAt 0 (hR_deriv u)
    have hdv : HasDerivAt (fun t => R t v l) (K_clm v l) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) l).hasFDerivAt.comp_hasDerivAt 0 (hR_deriv v)
    have hdg : HasDerivAt (fun t => reference a a (R t p.1) k l)
        (fderiv ℝ (fun x => reference a a x k l) p.1 (K_clm p.1)) 0 := by
      have hdiff : DifferentiableAt ℝ (fun x => reference a a x k l) p.1 :=
        ((Ref.smooth a a k l).contDiffAt (Ref.open_domain.mem_nhds hx)).differentiableAt (by simp)
      have hdiff' : HasFDerivAt (fun x => reference a a x k l)
          (fderiv ℝ (fun x => reference a a x k l) p.1) (R 0 p.1) := by
        simpa [hR0] using hdiff.hasFDerivAt
      exact hdiff'.comp_hasDerivAt 0 (hR_deriv p.1)
    have hprod := hdu.fun_mul (hdg.fun_mul hdv)
    simpa [hR0] using hprod
  have hsum : HasDerivAt (fun t => form (reference a a (R t p.1)) (R t u) (R t v))
      (∑ k : Fin 5, ∑ l : Fin 5,
        (K_clm u k * (reference a a p.1 k l * v l) +
          u k * (fderiv ℝ (fun x => reference a a x k l) p.1 (K_clm p.1) * v l +
            reference a a p.1 k l * K_clm v l))) 0 := by
    have heq : (fun t => form (reference a a (R t p.1)) (R t u) (R t v)) =
        fun t => ∑ k : Fin 5, ∑ l : Fin 5, R t u k * (reference a a (R t p.1) k l * R t v l) := by
      ext t; simp [Ref.form_dot, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [heq]
    exact HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => hterm k l
  rw [hconst] at hsum
  have h0 := (hasDerivAt_const (0 : ℝ) (form (reference a a p.1) u v)).unique hsum
  have hsimpl : (∑ k : Fin 5, ∑ l : Fin 5,
      (K_clm u k * (reference a a p.1 k l * v l) +
        u k * (fderiv ℝ (fun x => reference a a x k l) p.1 (K_clm p.1) * v l +
          reference a a p.1 k l * K_clm v l))) =
      fderiv ℝ (fun x => reference a a x i j) p.1 (K_clm p.1) +
        form (reference a a p.1) (K_clm u) v +
        form (reference a a p.1) u (K_clm v) := by
    simp only [Ref.form_dot, dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hA : ∑ k : Fin 5, ∑ l : Fin 5, u k * (fderiv ℝ (fun x => reference a a x k l) p.1 (K_clm p.1) * v l) =
        fderiv ℝ (fun x => reference a a x i j) p.1 (K_clm p.1) := by
      simp [u, v, Pi.single_apply]
    calc ∑ k : Fin 5, ∑ l : Fin 5,
            (K_clm u k * (reference a a p.1 k l * v l) +
              u k * (fderiv ℝ (fun x => reference a a x k l) p.1 (K_clm p.1) * v l +
                reference a a p.1 k l * K_clm v l))
        = (∑ k : Fin 5, ∑ l : Fin 5, u k * (fderiv ℝ (fun x => reference a a x k l) p.1 (K_clm p.1) * v l)) +
          (∑ k : Fin 5, ∑ l : Fin 5, K_clm u k * (reference a a p.1 k l * v l)) +
          (∑ k : Fin 5, ∑ l : Fin 5, u k * (reference a a p.1 k l * K_clm v l)) := by
            simp only [mul_add, Finset.sum_add_distrib]; ring
      _ = _ := by rw [hA]
  linarith

lemma mpHorizonGen_killing (a : ℝ) :
    (mpMetric a).toPseudoRiemannianMetric.IsIntrinsicKillingOn (mpHorizonGen a) Set.univ := by
  let Ω : ℝ := a / (1 + a ^ 2)
  let K_fun : Coord5 → Coord5 := fun x => Pi.single 0 1 + Ω • mpΦ₁CLM x + Ω • mpΦ₂CLM x
  have hK_sm : ContDiff ℝ ∞ K_fun :=
    ((contDiff_const (c := (Pi.single 0 1 : Coord5))).add
      (mpΦ₁CLM.contDiff.const_smul Ω)).add
      (mpΦ₂CLM.contDiff.const_smul Ω)
  refine isIntrinsicKilling_of_coord_eq a (mpHorizonGen a) K_fun (fun _ => rfl) hK_sm ?_
  intro p i j
  have hfd : fderiv ℝ K_fun p.1 = Ω • mpΦ₁CLM + Ω • mpΦ₂CLM := by
    have h1 : HasFDerivAt (fun _ : Coord5 => (Pi.single 0 1 : Coord5)) (0 : Coord5 →L[ℝ] Coord5) p.1 :=
      hasFDerivAt_const _ _
    have h2 : HasFDerivAt (fun x => Ω • mpΦ₁CLM x) (Ω • mpΦ₁CLM) p.1 := mpΦ₁CLM.hasFDerivAt.const_smul Ω
    have h3 : HasFDerivAt (fun x => Ω • mpΦ₂CLM x) (Ω • mpΦ₂CLM) p.1 := mpΦ₂CLM.hasFDerivAt.const_smul Ω
    have hsum := (h1.add h2).add h3
    rw [zero_add] at hsum
    exact hsum.fderiv
  have hx : 0 < r p.1 := (spatialRadius_eq_r p.1) ▸ p.2
  have hdiff_g : DifferentiableAt ℝ (fun x => reference a a x i j) p.1 :=
    ((Ref.smooth a a i j).contDiffAt (Ref.open_domain.mem_nhds hx)).differentiableAt (by simp)
  have hT0 : fderiv ℝ (fun x => reference a a x i j) p.1 (Pi.single 0 1) = 0 := by
    have hconst : (fun s : ℝ => reference a a (timeShift5 s p.1) i j) = fun _ => reference a a p.1 i j := by
      ext s; exact congrFun (congrFun (Ref.stationary a a s p.1) i) j
    have hline : HasDerivAt (fun s : ℝ => timeShift5 s p.1) (Pi.single 0 1) 0 := by
      simpa [timeShift5] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (0 : Fin 5) (1 : ℝ))).const_add p.1
    have h0 : timeShift5 0 p.1 = p.1 := by simp [timeShift5]
    have hdiff' : HasFDerivAt (fun x => reference a a x i j)
        (fderiv ℝ (fun x => reference a a x i j) p.1) (timeShift5 0 p.1) := by
      rw [h0]; exact hdiff_g.hasFDerivAt
    have hc := hdiff'.comp_hasDerivAt 0 hline
    change HasDerivAt (fun s : ℝ => reference a a (timeShift5 s p.1) i j) _ 0 at hc
    rw [hconst] at hc
    exact ((hasDerivAt_const (0 : ℝ) (reference a a p.1 i j)).unique hc).symm
  have h1 := coord_killing_of_rot_isom a (fun t => axialRotCLM t 0) mpΦ₁CLM
    (by ext u k; fin_cases k <;> simp [axialRotCLM, axialRot5])
    (fun u => by
      rw [hasDerivAt_pi]; intro k; fin_cases k
      · simpa [axialRotCLM, axialRot5, mpΦ₁CLM] using hasDerivAt_const (0 : ℝ) (u 0)
      · simpa [axialRotCLM, axialRot5, mpΦ₁CLM] using
          ((Real.hasDerivAt_cos 0).mul_const (u 1)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (u 2))
      · simpa [axialRotCLM, axialRot5, mpΦ₁CLM] using
          ((Real.hasDerivAt_sin 0).mul_const (u 1)).fun_add ((Real.hasDerivAt_cos 0).mul_const (u 2))
      · simpa [axialRotCLM, axialRot5, mpΦ₁CLM] using hasDerivAt_const (0 : ℝ) (u 3)
      · simpa [axialRotCLM, axialRot5, mpΦ₁CLM] using hasDerivAt_const (0 : ℝ) (u 4))
    (fun t q u v => form_axialRot5 a t 0 ((spatialRadius_eq_r q.1) ▸ q.2) u v) p i j
  have h2 := coord_killing_of_rot_isom a (fun t => axialRotCLM 0 t) mpΦ₂CLM
    (by ext u k; fin_cases k <;> simp [axialRotCLM, axialRot5])
    (fun u => by
      rw [hasDerivAt_pi]; intro k; fin_cases k
      · simpa [axialRotCLM, axialRot5, mpΦ₂CLM] using hasDerivAt_const (0 : ℝ) (u 0)
      · simpa [axialRotCLM, axialRot5, mpΦ₂CLM] using hasDerivAt_const (0 : ℝ) (u 1)
      · simpa [axialRotCLM, axialRot5, mpΦ₂CLM] using hasDerivAt_const (0 : ℝ) (u 2)
      · simpa [axialRotCLM, axialRot5, mpΦ₂CLM] using
          ((Real.hasDerivAt_cos 0).mul_const (u 3)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (u 4))
      · simpa [axialRotCLM, axialRot5, mpΦ₂CLM] using
          ((Real.hasDerivAt_sin 0).mul_const (u 3)).fun_add ((Real.hasDerivAt_cos 0).mul_const (u 4)))
    (fun t q u v => form_axialRot5 a 0 t ((spatialRadius_eq_r q.1) ▸ q.2) u v) p i j
  rw [hfd]
  simp only [K_fun, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, hT0, zero_add, Ref.form_dot, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct]
  simp only [Ref.form_dot] at h1 h2
  linear_combination Ω * h1 + Ω * h2

private lemma mem_mfderiv_mpHorizonFlowMap_range (z : HorizonCylinder S3)
    (u : TangentSpace 𝓘(ℝ, Coord5) (mpHorizonFlowMap z)) :
    u ∈ LinearMap.range (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpHorizonFlowMap z).toLinearMap ↔
      Ref.n (mpHorizonFlowMap z).1 ⬝ᵥ (u : Coord5) = 0 := by
  let L : (ℝ × Vec4) →L[ℝ] Coord5 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q => ![q.1, q.2 0, q.2 1, q.2 2, q.2 3]
        map_add' := fun ⟨s₁, v₁⟩ ⟨s₂, v₂⟩ => by ext i; fin_cases i <;> simp
        map_smul' := fun c ⟨s, v⟩ => by ext i; fin_cases i <;> simp }
  have hcoe_md : MDifferentiableAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec4) (Subtype.val : S3 → Vec4) z.2 :=
    (contMDiff_coe_sphere (n := 3) (E := Vec4) (m := ∞) z.2).mdifferentiableAt (by simp)
  have hcyl_md : MDifferentiableAt 𝓘(ℝ, ℝ × Vec3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) cylToProd z :=
    (contMDiff_cylToProd z).mdifferentiableAt (by simp)
  have hcyl_mfderiv (w : ℝ × Vec3) :
      mfderiv 𝓘(ℝ, ℝ × Vec3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) cylToProd z w = w := by
    have hcast : ∀ {I₁ I₂ : ModelWithCorners ℝ (ℝ × Vec3) (ℝ × Vec3)}, I₁ = I₂ →
        mfderiv I₁ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) cylToProd z w = w →
        mfderiv I₂ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) cylToProd z w = w := by
      rintro _ _ rfl h; exact h
    exact hcast (modelWithCornersSelf_prod (𝕜 := ℝ) (E := ℝ) (F := Vec3)).symm
      (DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (x := (z.1, z.2))) w)
  have hmf_eval (w : ℝ × Vec3) :
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpHorizonFlowMap z w : Coord5) =
        L (w.1, mvfderiv (𝓡 3) (Subtype.val : S3 → Vec4) z.2 w.2) := by
    have hmd := (mpHorizonFlowMap_smoothEmbedding.contMDiff z).mdifferentiableAt (by simp)
    have hsub : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) (mpHorizonFlowMap z) :=
      (contMDiff_subtype_val (U := mpOpen) (n := ∞)).mdifferentiable (by simp) (mpHorizonFlowMap z)
    have h1 := DFunLike.congr_fun (mfderiv_comp z hsub hmd) w
    let v' : Coord5 := mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpHorizonFlowMap z w
    change mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) ((Subtype.val : mpOpen → Coord5) ∘ mpHorizonFlowMap) z w =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) (mpHorizonFlowMap z) v' at h1
    rw [mfderiv_mpOpen_val_apply (mpHorizonFlowMap z) v'] at h1
    have hcomp_md : MDifferentiableAt 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5)
        ((Subtype.val : mpOpen → Coord5) ∘ mpHorizonFlowMap) z := hsub.comp z hmd
    have hproj (i : Fin 5) :
        v' i = mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ) (fun q : HorizonCylinder S3 => (mpHorizonFlowMap q).1 i) z w := by
      have hp := DFunLike.congr_fun
        (mfderiv_comp z
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).differentiableAt.mdifferentiableAt)
          hcomp_md) w
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hp
      change mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ) (fun q : HorizonCylinder S3 => (mpHorizonFlowMap q).1 i) z w =
        (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) ((Subtype.val : mpOpen → Coord5) ∘ mpHorizonFlowMap) z w) i at hp
      rw [h1] at hp
      exact hp.symm
    have hfst_md : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × S3 → ℝ) (z.1, z.2) :=
      (hasMFDerivAt_fst (z.1, z.2)).mdifferentiableAt
    have hsnd_md : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, Vec3) (Prod.snd : ℝ × S3 → S3) (z.1, z.2) :=
      (hasMFDerivAt_snd (z.1, z.2)).mdifferentiableAt
    have hsnd_cyl : MDifferentiableAt 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Vec3)
        ((Prod.snd : ℝ × S3 → S3) ∘ cylToProd) z :=
      MDifferentiableAt.comp (I := 𝓘(ℝ, ℝ × Vec3)) z hsnd_md hcyl_md
    have hstep (k : Fin 4) :
        mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ) (fun q : HorizonCylinder S3 => (mpHorizonFlowMap q).1 k.succ) z w =
          (mvfderiv (𝓡 3) (Subtype.val : S3 → Vec4) z.2 w.2) k := by
      let wT : TangentSpace 𝓘(ℝ, ℝ × Vec3) z := w
      have heq : (fun q : HorizonCylinder S3 => (mpHorizonFlowMap q).1 k.succ) =
          (EuclideanSpace.proj k) ∘ ((Subtype.val : S3 → Vec4) ∘
            ((Prod.snd : ℝ × S3 → S3) ∘ cylToProd)) := by
        funext q; rw [mpHorizonFlowMap_val]; fin_cases k <;> rfl
      have hfun : (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ) (fun q : HorizonCylinder S3 => (mpHorizonFlowMap q).1 k.succ) z wT : ℝ) =
          (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ)
            ((EuclideanSpace.proj k) ∘ ((Subtype.val : S3 → Vec4) ∘ ((Prod.snd : ℝ × S3 → S3) ∘ cylToProd))) z wT : ℝ) :=
        congrArg (fun f : HorizonCylinder S3 → ℝ => (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ) f z wT : ℝ)) heq
      have h1k := DFunLike.congr_fun
        (mfderiv_comp z (EuclideanSpace.proj k).differentiableAt.mdifferentiableAt (hcoe_md.comp z hsnd_cyl)) wT
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h1k
      have h2k := DFunLike.congr_fun (mfderiv_comp z hcoe_md hsnd_cyl) wT
      have h3k := DFunLike.congr_fun (mfderiv_comp z hsnd_md hcyl_md) wT
      change (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Vec3) ((Prod.snd : ℝ × S3 → S3) ∘ cylToProd) z wT : TangentSpace 𝓘(ℝ, Vec3) z.2) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, Vec3) (Prod.snd : ℝ × S3 → S3) (z.1, z.2)
          (mfderiv 𝓘(ℝ, ℝ × Vec3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) cylToProd z w) at h3k
      rw [hcyl_mfderiv w, mfderiv_snd] at h3k
      change mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Vec4) ((Subtype.val : S3 → Vec4) ∘ ((Prod.snd : ℝ × S3 → S3) ∘ cylToProd)) z wT =
        mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec4) (Subtype.val : S3 → Vec4) z.2
          (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Vec3) ((Prod.snd : ℝ × S3 → S3) ∘ cylToProd) z wT) at h2k
      rw [h3k] at h2k
      change (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ)
          ((EuclideanSpace.proj k) ∘ ((Subtype.val : S3 → Vec4) ∘ ((Prod.snd : ℝ × S3 → S3) ∘ cylToProd))) z wT : ℝ) =
        EuclideanSpace.proj k (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Vec4)
          ((Subtype.val : S3 → Vec4) ∘ ((Prod.snd : ℝ × S3 → S3) ∘ cylToProd)) z wT) at h1k
      rw [h2k] at h1k
      exact hfun.trans h1k
    change v' = L (w.1, mvfderiv (𝓡 3) (Subtype.val : S3 → Vec4) z.2 w.2)
    ext i
    rw [hproj i]
    fin_cases i
    · dsimp only
      change mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ) (fun q : HorizonCylinder S3 => (mpHorizonFlowMap q).1 0) z w = w.1
      have heq : (fun q : HorizonCylinder S3 => (mpHorizonFlowMap q).1 0) =
          (Prod.fst : ℝ × S3 → ℝ) ∘ cylToProd := by
        funext q; rw [mpHorizonFlowMap_val]; rfl
      rw [heq, mfderiv_comp z hfst_md hcyl_md]
      change mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × S3 → ℝ) (z.1, z.2)
          (mfderiv 𝓘(ℝ, ℝ × Vec3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) cylToProd z w) = w.1
      rw [hcyl_mfderiv w, mfderiv_fst]; rfl
    · exact hstep 0
    · exact hstep 1
    · exact hstep 2
    · exact hstep 3
  have hrng := range_mvfderiv_subtypeVal (n := 3) (E := Vec4) z.2
  have hn_val : ∀ k : Fin 4, Ref.n (mpHorizonFlowMap z).1 k.succ = z.2.1 k := by
    intro k
    simp only [Ref.n, Fin.succ_ne_zero, ↓reduceIte, mpHorizonFlowMap_r, div_one]
    rw [mpHorizonFlowMap_val]
    fin_cases k <;> rfl
  have hn1 : Ref.n (mpHorizonFlowMap z).1 1 = z.2.1 0 := hn_val 0
  have hn2 : Ref.n (mpHorizonFlowMap z).1 2 = z.2.1 1 := hn_val 1
  have hn3 : Ref.n (mpHorizonFlowMap z).1 3 = z.2.1 2 := hn_val 2
  have hn4 : Ref.n (mpHorizonFlowMap z).1 4 = z.2.1 3 := hn_val 3
  let u' : Coord5 := u
  constructor
  · rintro ⟨w, hw⟩
    have hwu : (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpHorizonFlowMap z w : Coord5) = u' := hw
    change Ref.n (mpHorizonFlowMap z).1 ⬝ᵥ u' = 0
    rw [← hwu, hmf_eval w]
    have hmem : mvfderiv (𝓡 3) (Subtype.val : S3 → Vec4) z.2 w.2 ∈ (ℝ ∙ (z.2 : Vec4))ᗮ := by
      rw [← hrng]; exact ⟨w.2, rfl⟩
    have hinner : @inner ℝ Vec4 _ (z.2 : Vec4) (mvfderiv (𝓡 3) (Subtype.val : S3 → Vec4) z.2 w.2) = 0 := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
      exact hmem
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_four] at hinner
    simp only [dotProduct, Fin.sum_univ_five, Ref.n_time, zero_mul, zero_add,
      hn1, hn2, hn3, hn4, L, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  · intro hu
    let v : Vec4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![u' 1, u' 2, u' 3, u' 4]
    have hv_orth : v ∈ (ℝ ∙ (z.2 : Vec4))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_four,
        v, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hu' : Ref.n (mpHorizonFlowMap z).1 ⬝ᵥ u' = 0 := hu
      simp only [dotProduct, Fin.sum_univ_five, Ref.n_time, zero_mul, zero_add,
        hn1, hn2, hn3, hn4] at hu'
      linarith
    rw [← hrng] at hv_orth
    obtain ⟨w₂, hw₂⟩ := hv_orth
    let w : TangentSpace 𝓘(ℝ, ℝ × Vec3) z := (u' 0, w₂)
    refine ⟨w, ?_⟩
    change (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpHorizonFlowMap z w : Coord5) = u'
    rw [hmf_eval w]
    have hw₂' : mvfderiv (𝓡 3) (Subtype.val : S3 → Vec4) z.2 w₂ = v := hw₂
    change L (u' 0, mvfderiv (𝓡 3) (Subtype.val : S3 → Vec4) z.2 w₂) = u'
    rw [hw₂']
    ext i; fin_cases i <;> rfl

/-- Full 4D future event horizon `ℋ⁺ ≃ ℝ × S³` as an intrinsic `KillingHorizon`
(`HorizonGeometry.lean`) for both `a = 0` and `a = 1`. -/
def mpKillingHorizon (a : ℝ) : KillingHorizon (X := ℝ × Vec3) (mpMetric a) (HorizonCylinder S3) where
  map := mpHorizonFlowMap
  embedded := mpHorizonFlowMap_smoothEmbedding
  generator := mpHorizonGen a
  smooth_generator := by
    let Ω : ℝ := a / (1 + a ^ 2)
    let K_fun : Coord5 → Coord5 := fun x => Pi.single 0 1 + Ω • mpΦ₁CLM x + Ω • mpΦ₂CLM x
    have hK_sm : ContDiff ℝ ∞ K_fun :=
      ((contDiff_const (c := (Pi.single 0 1 : Coord5))).add
        (mpΦ₁CLM.contDiff.const_smul Ω)).add
        (mpΦ₂CLM.contDiff.const_smul Ω)
    exact contMDiff_mpOpen_tangentField (fun _ => rfl) hK_sm.contDiffOn
  killing := mpHorizonGen_killing a
  generator_ne_zero z h0 := by
    have h00 := congrFun h0 0
    change (Pi.single (0 : Fin 5) (1 : ℝ) : Coord5) 0 + (a / (1 + a ^ 2)) * 0 + (a / (1 + a ^ 2)) * 0 = 0 at h00
    simp at h00
  generator_null z := by
    have hr1 := mpHorizonFlowMap_r z
    have hx : 0 < r (mpHorizonFlowMap z).1 := by rw [hr1]; norm_num
    let v : Coord5 := Pi.single 0 1 +
      (a / (1 + a ^ 2)) • ![0, -(mpHorizonFlowMap z).1 2, (mpHorizonFlowMap z).1 1, 0, 0] +
      (a / (1 + a ^ 2)) • ![0, 0, 0, -(mpHorizonFlowMap z).1 4, (mpHorizonFlowMap z).1 3]
    change matCLM (reference a a (mpHorizonFlowMap z).1) v v = 0
    rw [matCLM_apply]
    dsimp only [v]
    rw [mpHorizonGenerator_norm a hx, hr1]
    have h1a : 0 < 1 + a ^ 2 := by positivity
    field_simp [h1a.ne']
    ring
  tangent_normal z := by
    ext u
    rw [mem_mfderiv_mpHorizonFlowMap_range z u]
    let u' : Coord5 := u
    let v : Coord5 := Pi.single 0 1 +
      (a / (1 + a ^ 2)) • ![0, -(mpHorizonFlowMap z).1 2, (mpHorizonFlowMap z).1 1, 0, 0] +
      (a / (1 + a ^ 2)) • ![0, 0, 0, -(mpHorizonFlowMap z).1 4, (mpHorizonFlowMap z).1 3]
    change Ref.n (mpHorizonFlowMap z).1 ⬝ᵥ u' = 0 ↔
      matCLM (reference a a (mpHorizonFlowMap z).1) v u' = 0
    rw [matCLM_apply]
    dsimp only [v]
    rw [mpHorizonGenerator_dual a (mpHorizonFlowMap_r z) u']
    have hpos : (1 + a ^ 2 : ℝ) ≠ 0 := by positivity
    simp [mul_eq_zero, hpos]


/-- Smooth two-sided `U(1)²`-equivariant spacelike collar map `HorizonCylinder S3 → mpOpen`
sending `(ρ, y) ↦ (0, exp(ρ) y)`. -/
def mpSliceCollarMap (z : HorizonCylinder S3) : mpOpen :=
  ⟨![0, Real.exp z.1 * z.2.1 0, Real.exp z.1 * z.2.1 1,
      Real.exp z.1 * z.2.1 2, Real.exp z.1 * z.2.1 3], by
    change 0 < spatialRadius _
    rw [spatialRadius_eq_r]
    have hy : ‖z.2.1‖ = 1 := by simp
    have hysq : z.2.1 0 ^ 2 + z.2.1 1 ^ 2 + z.2.1 2 ^ 2 + z.2.1 3 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq z.2.1
      rw [hy, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
    unfold r
    have hsum : ∑ j : Fin 4, ((![0, Real.exp z.1 * z.2.1 0, Real.exp z.1 * z.2.1 1,
        Real.exp z.1 * z.2.1 2, Real.exp z.1 * z.2.1 3] : Coord5) j.succ) ^ 2 =
        (Real.exp z.1) ^ 2 := by
      simp only [Fin.sum_univ_four]
      change (Real.exp z.1 * z.2.1 0) ^ 2 + (Real.exp z.1 * z.2.1 1) ^ 2 +
        (Real.exp z.1 * z.2.1 2) ^ 2 + (Real.exp z.1 * z.2.1 3) ^ 2 = (Real.exp z.1) ^ 2
      linear_combination (Real.exp z.1) ^ 2 * hysq
    rw [hsum, Real.sqrt_sq (Real.exp_pos z.1).le]
    exact Real.exp_pos z.1⟩

lemma mpSliceCollarMap_val (z : HorizonCylinder S3) :
    (mpSliceCollarMap z).1 =
      ![0, Real.exp z.1 * z.2.1 0, Real.exp z.1 * z.2.1 1,
        Real.exp z.1 * z.2.1 2, Real.exp z.1 * z.2.1 3] := rfl

lemma mpSliceCollarMap_r (z : HorizonCylinder S3) :
    r (mpSliceCollarMap z).1 = Real.exp z.1 := by
  rw [mpSliceCollarMap_val]
  have hy : ‖z.2.1‖ = 1 := by simp
  have hysq : z.2.1 0 ^ 2 + z.2.1 1 ^ 2 + z.2.1 2 ^ 2 + z.2.1 3 ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq z.2.1
    rw [hy, one_pow] at h1
    simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
  unfold r
  have hsum : ∑ j : Fin 4, ((![0, Real.exp z.1 * z.2.1 0, Real.exp z.1 * z.2.1 1,
      Real.exp z.1 * z.2.1 2, Real.exp z.1 * z.2.1 3] : Coord5) j.succ) ^ 2 =
      (Real.exp z.1) ^ 2 := by
    simp only [Fin.sum_univ_four]
    change (Real.exp z.1 * z.2.1 0) ^ 2 + (Real.exp z.1 * z.2.1 1) ^ 2 +
      (Real.exp z.1 * z.2.1 2) ^ 2 + (Real.exp z.1 * z.2.1 3) ^ 2 = (Real.exp z.1) ^ 2
    linear_combination (Real.exp z.1) ^ 2 * hysq
  rw [hsum, Real.sqrt_sq (Real.exp_pos z.1).le]

private def mpCollarEquiv : (HorizonCylinder S3 × ℝ) ≃ₜ mpOpen where
  toFun q := mpPolarEquiv (prodToCyl (q.2, (cylToProd q.1).2),
    ⟨Real.exp (cylToProd q.1).1 - 1,
      by change -1 < Real.exp (cylToProd q.1).1 - 1; linarith [Real.exp_pos (cylToProd q.1).1]⟩)
  invFun p := (prodToCyl (Real.log (r p.1), (cylToProd (mpPolarEquiv.symm p).1).2), p.1 0)
  left_inv q := by
    rcases q with ⟨z, s⟩
    let ρ : ℝ := (cylToProd z).1
    let y : S3 := (cylToProd z).2
    let arg : HorizonCylinder S3 × IoiOpen :=
      (prodToCyl (s, y), ⟨Real.exp ρ - 1, by change -1 < Real.exp ρ - 1; linarith [Real.exp_pos ρ]⟩)
    have hinv : mpPolarEquiv.symm (mpPolarEquiv arg) = arg := mpPolarEquiv.symm_apply_apply arg
    have hr_eq : r (mpPolarEquiv arg).1 = Real.exp ρ := by
      have h2 := congrArg (fun u => u.2.1) hinv
      change r (mpPolarEquiv arg).1 - 1 = Real.exp ρ - 1 at h2
      linarith
    have hy_eq : (cylToProd (mpPolarEquiv.symm (mpPolarEquiv arg)).1).2 = y := by
      rw [hinv]; rfl
    apply Prod.ext
    · change prodToCyl (Real.log (r (mpPolarEquiv arg).1),
        (cylToProd (mpPolarEquiv.symm (mpPolarEquiv arg)).1).2) = z
      rw [hr_eq, Real.log_exp, hy_eq]
      rfl
    · rfl
  right_inv p := by
    have hx : 0 < r p.1 := by rw [← spatialRadius_eq_r]; exact p.2
    have hexp : Real.exp (Real.log (r p.1)) - 1 = (mpPolarEquiv.symm p).2.1 := by
      rw [Real.exp_log hx]; rfl
    have hpair : (prodToCyl (p.1 0, (cylToProd (mpPolarEquiv.symm p).1).2),
        (⟨Real.exp (Real.log (r p.1)) - 1,
          by change -1 < Real.exp (Real.log (r p.1)) - 1; linarith [Real.exp_pos (Real.log (r p.1))]⟩ :
          IoiOpen)) = mpPolarEquiv.symm p := by
      apply Prod.ext
      · rfl
      · exact Subtype.ext hexp
    change mpPolarEquiv (prodToCyl (p.1 0, (cylToProd (mpPolarEquiv.symm p).1).2),
        ⟨Real.exp (Real.log (r p.1)) - 1, _⟩) = p
    rw [hpair, mpPolarEquiv.apply_symm_apply]
  continuous_toFun := by
    refine mpPolarEquiv.continuous.comp ?_
    have h1 : Continuous (fun q : HorizonCylinder S3 × ℝ => prodToCyl (q.2, (cylToProd q.1).2)) :=
      continuous_snd.prodMk (continuous_snd.comp continuous_fst)
    have h2 : Continuous (fun q : HorizonCylinder S3 × ℝ =>
        (⟨Real.exp (cylToProd q.1).1 - 1,
          by change -1 < Real.exp (cylToProd q.1).1 - 1; linarith [Real.exp_pos (cylToProd q.1).1]⟩ :
          IoiOpen)) :=
      Continuous.subtype_mk
        ((Real.continuous_exp.comp (continuous_fst.comp continuous_fst)).sub continuous_const) _
    exact h1.prodMk h2
  continuous_invFun := by
    have hr_cont : Continuous (fun p : mpOpen => r p.1) := Ref.continuous_r.comp continuous_subtype_val
    have hr_ne : ∀ p : mpOpen, r p.1 ≠ 0 := fun p => by
      have hx : 0 < r p.1 := by rw [← spatialRadius_eq_r]; exact p.2
      exact hx.ne'
    have hlog : Continuous (fun p : mpOpen => Real.log (r p.1)) :=
      Continuous.log hr_cont hr_ne
    have hS3 : Continuous (fun p : mpOpen => (cylToProd (mpPolarEquiv.symm p).1).2) :=
      continuous_snd.comp (continuous_fst.comp mpPolarEquiv.symm.continuous)
    have h0 : Continuous (fun p : mpOpen => p.1 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    exact (hlog.prodMk hS3).prodMk h0

private lemma contMDiff_mpCollarEquiv :
    ContMDiff (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord5) ∞ mpCollarEquiv := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × Vec3) ∞
      (fun q : HorizonCylinder S3 × ℝ => prodToCyl (q.2, (cylToProd q.1).2)) :=
    contMDiff_prodToCyl.comp
      (contMDiff_snd.prodMk ((contMDiff_snd.comp contMDiff_cylToProd).comp contMDiff_fst))
  have h2 : ContMDiff (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : HorizonCylinder S3 × ℝ =>
        (⟨Real.exp (cylToProd q.1).1 - 1,
          by change -1 < Real.exp (cylToProd q.1).1 - 1; linarith [Real.exp_pos (cylToProd q.1).1]⟩ :
          IoiOpen)) := by
    intro q
    have hval : ContMDiffAt (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : HorizonCylinder S3 × ℝ => Real.exp (cylToProd z.1).1 - 1) q :=
      (Real.contDiff_exp.contMDiff.comp
        ((contMDiff_fst.comp contMDiff_cylToProd).comp contMDiff_fst) q).sub contMDiffAt_const
    let pt : IoiOpen :=
      ⟨Real.exp (cylToProd q.1).1 - 1,
        by change -1 < Real.exp (cylToProd q.1).1 - 1; linarith [Real.exp_pos (cylToProd q.1).1]⟩
    have htgt : (chartAt ℝ pt).target = Set.Ioi (-1 : ℝ) := by
      ext y; constructor
      · intro hy
        have hinv := (chartAt ℝ pt).right_inv hy
        change ((chartAt ℝ pt).symm y).1 = y at hinv
        rw [← hinv]; exact ((chartAt ℝ pt).symm y).2
      · intro hy
        exact (chartAt ℝ pt).map_source (⟨trivial, mem_chart_source ℝ y⟩ : (⟨y, hy⟩ : IoiOpen) ∈ (chartAt ℝ pt).source)
    have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (chartAt ℝ pt).symm (Real.exp (cylToProd q.1).1 - 1) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas pt)
        (by rw [htgt]; exact pt.2)
    refine (hc.comp q hval).congr_of_eventuallyEq ?_
    filter_upwards with z
    have hz : (⟨Real.exp (cylToProd z.1).1 - 1,
        by change -1 < Real.exp (cylToProd z.1).1 - 1; linarith [Real.exp_pos (cylToProd z.1).1]⟩ : IoiOpen) ∈
        (chartAt ℝ pt).source := ⟨trivial, mem_chart_source ℝ (Real.exp (cylToProd z.1).1 - 1)⟩
    exact ((chartAt ℝ pt).left_inv hz).symm
  exact contMDiff_mpPolarEquiv.comp (h1.prodMk h2)

private lemma contMDiff_mpCollarEquiv_symm :
    ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) ∞ mpCollarEquiv.symm := by
  have hdom : (mpOpen : Set Coord5) = {x : Coord5 | 0 < r x} := by
    ext x; change 0 < spatialRadius x ↔ 0 < r x; rw [spatialRadius_eq_r]
  have hr_md : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun p : mpOpen => r p.1) :=
    contMDiff_mpOpen_of_contDiffOn (by rw [hdom]; exact Ref.smooth_r)
  have hlog_md : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun p : mpOpen => Real.log (r p.1)) := by
    intro p
    have hx : 0 < r p.1 := by rw [← spatialRadius_eq_r]; exact p.2
    exact (Real.contDiffAt_log.mpr hx.ne').contMDiffAt.comp p (hr_md p)
  have hS3_md : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Vec3) ∞
      (fun p : mpOpen => (cylToProd (mpPolarEquiv.symm p).1).2) :=
    (contMDiff_snd.comp contMDiff_cylToProd).comp (contMDiff_fst.comp contMDiff_mpPolarEquiv_symm)
  have h0_md : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun p : mpOpen => p.1 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 0).contDiff.contMDiff.comp
      (contMDiff_subtype_val (U := mpOpen) (n := ∞))
  exact (contMDiff_prodToCyl.comp (hlog_md.prodMk hS3_md)).prodMk h0_md

lemma mpSliceCollarMap_smoothEmbedding :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) ∞ mpSliceCollarMap := by
  have hfactor : ∀ z : HorizonCylinder S3, mpSliceCollarMap z = mpCollarEquiv (z, 0) := fun z => by
    apply Subtype.ext; ext i; fin_cases i <;>
      simp [mpSliceCollarMap, mpCollarEquiv, mpPolarEquiv, prodToCyl, cylToProd]
  have hemb : Topology.IsEmbedding mpSliceCollarMap := by
    have heq : mpSliceCollarMap = mpCollarEquiv ∘ fun z : HorizonCylinder S3 => (z, (0 : ℝ)) :=
      funext hfactor
    rw [heq]
    have he1 : Topology.IsEmbedding (fun z : HorizonCylinder S3 => (z, (0 : ℝ))) :=
      ⟨Topology.IsInducing.of_comp (continuous_id.prodMk continuous_const)
          continuous_fst Topology.IsInducing.id,
        fun _ _ h => congrArg Prod.fst h⟩
    exact mpCollarEquiv.isEmbedding.comp he1
  have himm : Manifold.IsImmersionOfComplement ℝ 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) ∞ mpSliceCollarMap := by
    intro z
    let domC : OpenPartialHomeomorph (HorizonCylinder S3) (ℝ × Vec3) := chartAt (ℝ × Vec3) z
    let realC : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.refl ℝ
    let codC : OpenPartialHomeomorph mpOpen Coord5 :=
      (mpCollarEquiv.symm.transOpenPartialHomeomorph (domC.prod realC)).transHomeomorph cylSplitCLE.toHomeomorph
    have hdom_mem : z ∈ domC.source := mem_chart_source _ z
    have hcod_mem : mpSliceCollarMap z ∈ codC.source := by
      simp [codC, realC, hfactor z, hdom_mem]
    have hdom_atlas : domC ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × Vec3) ∞ (HorizonCylinder S3) :=
      IsManifold.chart_mem_maximalAtlas z
    have hreal_atlas : realC ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ ℝ :=
      IsManifold.chart_mem_maximalAtlas (0 : ℝ)
    have hcod_atlas : codC ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ mpOpen := by
      refine codC.mem_maximalAtlas_of_contMDiffOn ?_ ?_
      · have hprod_cd : ContMDiffOn (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ))
            (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) ∞ (domC.prod realC) (domC.prod realC).source :=
          (contMDiffOn_of_mem_maximalAtlas hdom_atlas).prodMap
            (contMDiffOn_of_mem_maximalAtlas hreal_atlas)
        have h1 : ContMDiffOn 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) ∞
            ((domC.prod realC) ∘ mpCollarEquiv.symm) codC.source :=
          hprod_cd.comp contMDiff_mpCollarEquiv_symm.contMDiffOn (fun p hp => hp)
        let L₁ : (ℝ × Vec3) →L[ℝ] Coord5 :=
          cylSplitCLE.toContinuousLinearMap.comp (.inl ℝ (ℝ × Vec3) ℝ)
        let L₂ : ℝ →L[ℝ] Coord5 :=
          cylSplitCLE.toContinuousLinearMap.comp (.inr ℝ (ℝ × Vec3) ℝ)
        have hL : ContMDiff (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord5) ∞ cylSplitCLE :=
          ((L₁.contDiff.contMDiff.comp contMDiff_fst).add
            (L₂.contDiff.contMDiff.comp contMDiff_snd)).congr fun ⟨a, b⟩ => by
              change cylSplitCLE (a, b) = L₁ a + L₂ b
              simp [L₁, L₂, ← map_add]
        exact hL.comp_contMDiffOn h1
      · have hprod_symm : ContMDiffOn (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ))
            (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) ∞ (domC.prod realC).symm (domC.prod realC).target :=
          (contMDiffOn_symm_of_mem_maximalAtlas hdom_atlas).prodMap
            (contMDiffOn_symm_of_mem_maximalAtlas hreal_atlas)
        have hL_symm : ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) ∞ cylSplitCLE.symm :=
          (((ContinuousLinearMap.fst ℝ (ℝ × Vec3) ℝ).comp
              cylSplitCLE.symm.toContinuousLinearMap).contDiff.contMDiff).prodMk
            (((ContinuousLinearMap.snd ℝ (ℝ × Vec3) ℝ).comp
              cylSplitCLE.symm.toContinuousLinearMap).contDiff.contMDiff)
        have h1 : ContMDiffOn 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) ∞
            ((domC.prod realC).symm ∘ cylSplitCLE.symm) codC.target :=
          hprod_symm.comp hL_symm.contMDiffOn (fun y hy => hy)
        exact contMDiff_mpCollarEquiv.comp_contMDiffOn h1
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
      hemb.continuous.continuousAt cylSplitCLE domC codC hdom_mem hcod_mem hdom_atlas hcod_atlas ?_
    intro w hw
    simp only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe, range_id, inter_univ] at hw
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq]
    have hinv : domC (domC.symm w) = w := domC.right_inv hw
    rw [hfactor (domC.symm w)]
    change cylSplitCLE ((domC.prod realC) (mpCollarEquiv.symm (mpCollarEquiv (domC.symm w, 0)))) =
      cylSplitCLE (w, 0)
    rw [mpCollarEquiv.symm_apply_apply]
    change cylSplitCLE (domC (domC.symm w), (0 : ℝ)) = cylSplitCLE (w, 0)
    rw [hinv]
  exact ⟨himm.isImmersion, hemb⟩

private lemma mfderiv_mpSliceCollarMap_zero (z : HorizonCylinder S3) (v : ℝ × Vec3) :
    (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpSliceCollarMap z v : Coord5) 0 = 0 := by
  let proj0 : Coord5 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 0
  let vT : TangentSpace 𝓘(ℝ, ℝ × Vec3) z := v
  have hmd1 : MDifferentiableAt 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpSliceCollarMap z :=
    (mpSliceCollarMap_smoothEmbedding.contMDiff z).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5)
      (mpSliceCollarMap z) :=
    (contMDiff_subtype_val (U := mpOpen) (n := ∞)).mdifferentiable (by simp) (mpSliceCollarMap z)
  have hmd3 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) proj0 (mpSliceCollarMap z).1 :=
    proj0.differentiableAt.mdifferentiableAt
  have hcomp_const : ((proj0 ∘ (Subtype.val : mpOpen → Coord5)) ∘ mpSliceCollarMap) = fun _ => (0 : ℝ) := by
    funext w; rfl
  have h1 := DFunLike.congr_fun (mfderiv_comp z (hmd3.comp (mpSliceCollarMap z) hmd2) hmd1) vT
  have h2 := DFunLike.congr_fun (mfderiv_comp (mpSliceCollarMap z) hmd3 hmd2)
    (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpSliceCollarMap z vT)
  rw [hcomp_const] at h1
  have hz : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ) (fun _ : HorizonCylinder S3 => (0 : ℝ)) z vT = 0 := by
    rw [mfderiv_const]; rfl
  rw [hz] at h1
  let w : Coord5 := mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpSliceCollarMap z vT
  have hval := mfderiv_mpOpen_val_apply (mpSliceCollarMap z) w
  have h3 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) proj0 (mpSliceCollarMap z).1
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) (mpSliceCollarMap z) w) =
      proj0 w := by
    rw [hval, mfderiv_eq_fderiv, proj0.fderiv]
    rfl
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  exact h3.symm.trans (h2.symm.trans h1.symm)

private lemma mfderiv_mpSliceCollarMap_injective (z : HorizonCylinder S3) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpSliceCollarMap z) := by
  intro v₁ v₂ hEq
  have hmd1 : MDifferentiableAt 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpSliceCollarMap z :=
    (mpSliceCollarMap_smoothEmbedding.contMDiff z).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ))
      mpCollarEquiv.symm (mpSliceCollarMap z) :=
    (contMDiff_mpCollarEquiv_symm (mpSliceCollarMap z)).mdifferentiableAt (by simp)
  have hmd3 : MDifferentiableAt (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × Vec3)
      Prod.fst (mpCollarEquiv.symm (mpSliceCollarMap z)) :=
    (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ × Vec3)) (I' := 𝓘(ℝ, ℝ))
      (mpCollarEquiv.symm (mpSliceCollarMap z))).mdifferentiableAt
  have hfactor : ∀ w : HorizonCylinder S3, mpSliceCollarMap w = mpCollarEquiv (w, 0) := fun w => by
    apply Subtype.ext; ext i; fin_cases i <;>
      simp [mpSliceCollarMap, mpCollarEquiv, mpPolarEquiv, prodToCyl, cylToProd]
  have hid : ((Prod.fst ∘ mpCollarEquiv.symm) ∘ mpSliceCollarMap) = id := by
    funext w; change (mpCollarEquiv.symm (mpSliceCollarMap w)).1 = w
    rw [hfactor w, mpCollarEquiv.symm_apply_apply]
  have hL (v : TangentSpace 𝓘(ℝ, ℝ × Vec3) z) :
      mfderiv (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × Vec3) Prod.fst
        (mpCollarEquiv.symm (mpSliceCollarMap z))
        (mfderiv 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ × Vec3).prod 𝓘(ℝ, ℝ)) mpCollarEquiv.symm
          (mpSliceCollarMap z) (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpSliceCollarMap z v)) = v := by
    have ha := DFunLike.congr_fun (mfderiv_comp z (hmd3.comp (mpSliceCollarMap z) hmd2) hmd1) v
    have hb := DFunLike.congr_fun (mfderiv_comp (mpSliceCollarMap z) hmd3 hmd2)
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpSliceCollarMap z v)
    rw [hid, mfderiv_id] at ha
    exact hb.symm.trans ha.symm
  rw [← hL v₁, ← hL v₂, hEq]

private lemma mfderiv_mpSliceCollarMap_radial (q : S3) :
    (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpSliceCollarMap (prodToCyl (0, q))
      ((1 : ℝ), (0 : Vec3)) : Coord5) = ![0, q.1 0, q.1 1, q.1 2, q.1 3] := by
  let z0 : HorizonCylinder S3 := prodToCyl (0, q)
  let γ0 : ℝ → ℝ × S3 := fun ρ => (ρ, q)
  let γ : ℝ → HorizonCylinder S3 := prodToCyl ∘ γ0
  have hγ0_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) γ0 0 :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (x := (0 : ℝ))).mdifferentiableAt.prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Vec3)) (c := q) (x := (0 : ℝ))).mdifferentiableAt
  have hpc_md : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, ℝ × Vec3) prodToCyl (0, q) :=
    (contMDiff_prodToCyl (0, q)).mdifferentiableAt (by simp)
  have hpc_mfderiv (w : ℝ × Vec3) :
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, ℝ × Vec3) prodToCyl (0, q) w = w := by
    have hcast : ∀ {I₁ I₂ : ModelWithCorners ℝ (ℝ × Vec3) (ℝ × Vec3)}, I₁ = I₂ →
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) I₁ prodToCyl (0, q) w = w →
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) I₂ prodToCyl (0, q) w = w := by
      rintro _ _ rfl h; exact h
    exact hcast (modelWithCornersSelf_prod (𝕜 := ℝ) (E := ℝ) (F := Vec3)).symm
      (DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (x := ((0 : ℝ), q))) w)
  let e1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
  let v10 : TangentSpace 𝓘(ℝ, ℝ × Vec3) z0 := ((1 : ℝ), (0 : Vec3))
  let v10p : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (γ0 0) := ((1 : ℝ), (0 : Vec3))
  have hγ_deriv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) γ 0 e1 = v10 := by
    have hc := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) hpc_md hγ0_md) e1
    have hmk : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) γ0 0
        ((ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))).prod
          (0 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, Vec3) q)) :=
      (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (x := (0 : ℝ))).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Vec3)) (c := q) (x := (0 : ℝ)))
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) γ0 0 e1 = v10p := by
      rw [hmk.mfderiv]; rfl
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) γ 0 e1 =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, ℝ × Vec3) prodToCyl (0, q)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) γ0 0 e1) at hc
    rw [hc, h1]
    exact hpc_mfderiv ((1 : ℝ), (0 : Vec3))
  have hmd_col : MDifferentiableAt 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpSliceCollarMap z0 :=
    (mpSliceCollarMap_smoothEmbedding.contMDiff z0).mdifferentiableAt (by simp)
  have hmd_sub : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5)
      (mpSliceCollarMap z0) :=
    (contMDiff_subtype_val (U := mpOpen) (n := ∞)).mdifferentiable (by simp) _
  have hmd_γ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) γ 0 := hpc_md.comp (0 : ℝ) hγ0_md
  have hchain := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) (hmd_sub.comp z0 hmd_col) hmd_γ) e1
  have hchain2_raw := DFunLike.congr_fun (mfderiv_comp z0 hmd_sub hmd_col) v10
  have hchain2 : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5)
      ((Subtype.val : mpOpen → Coord5) ∘ mpSliceCollarMap) z0 v10 =
      mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpSliceCollarMap z0 v10 :=
    hchain2_raw.trans (mfderiv_mpOpen_val_apply (mpSliceCollarMap z0) _)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (((Subtype.val : mpOpen → Coord5) ∘ mpSliceCollarMap) ∘ γ) 0 e1 =
    mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) ((Subtype.val : mpOpen → Coord5) ∘ mpSliceCollarMap) z0
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) γ 0 e1) at hchain
  rw [hγ_deriv] at hchain
  have hfun : (((Subtype.val : mpOpen → Coord5) ∘ mpSliceCollarMap) ∘ γ) =
      fun ρ : ℝ => ![0, Real.exp ρ * q.1 0, Real.exp ρ * q.1 1,
        Real.exp ρ * q.1 2, Real.exp ρ * q.1 3] := by
    funext ρ; rfl
  have hfd : HasDerivAt (fun ρ : ℝ => ![0, Real.exp ρ * q.1 0, Real.exp ρ * q.1 1,
      Real.exp ρ * q.1 2, Real.exp ρ * q.1 3]) ![0, q.1 0, q.1 1, q.1 2, q.1 3] 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa using (Real.hasDerivAt_exp 0).mul_const (q.1 0)
    · simpa using (Real.hasDerivAt_exp 0).mul_const (q.1 1)
    · simpa using (Real.hasDerivAt_exp 0).mul_const (q.1 2)
    · simpa using (Real.hasDerivAt_exp 0).mul_const (q.1 3)
  have hlhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (((Subtype.val : mpOpen → Coord5) ∘ mpSliceCollarMap) ∘ γ) 0 e1 =
      ![0, q.1 0, q.1 1, q.1 2, q.1 3] := by
    rw [hfun, mfderiv_eq_fderiv, hfd.hasFDerivAt.fderiv]
    change ContinuousLinearMap.toSpanSingleton ℝ ![0, q.1 0, q.1 1, q.1 2, q.1 3] (1 : ℝ) =
      ![0, q.1 0, q.1 1, q.1 2, q.1 3]
    simp
  exact (hchain2.symm.trans hchain.symm).trans hlhs

/-- Smooth two-sided `U(1)²`-equivariant spacelike collar extending `mpSlice` across `H = S³`. -/
def mpSliceCollar (a : ℝ) : SpacelikeMarking (mpMetric a) (ℝ × Vec3) (HorizonCylinder S3) where
  map := mpSliceCollarMap
  embedded := mpSliceCollarMap_smoothEmbedding
  normal s :=
    (Real.sqrt (1 + Ref.mass a a / Ref.omega a a (mpSliceCollarMap s).1))⁻¹ •
      mpTimeVec a (mpSliceCollarMap s).1
  smoothNormal := by
    have hdom : (mpOpen : Set Coord5) = {x : Coord5 | 0 < r x} := by
      ext x; change 0 < spatialRadius x ↔ 0 < r x; rw [spatialRadius_eq_r]
    have hsm_n : ContDiffOn ℝ ∞ Ref.n {x : Coord5 | 0 < r x} := by
      refine contDiffOn_pi.mpr fun i => ?_
      by_cases hi : i = 0
      · simp [Ref.n, hi]; exact contDiffOn_const
      · simp only [Ref.n, ite_eq_right hi]
        exact ((ContinuousLinearMap.proj (R := ℝ) i).contDiff.contDiffOn).div Ref.smooth_r
          fun x hx => hx.ne'
    have hsm_ω : ContDiffOn ℝ ∞ (Ref.omega a a) {x : Coord5 | 0 < r x} :=
      ((Ref.smooth_r.pow 2).add contDiffOn_const).congr fun x hx => omega_equal a hx
    have hω_ne : ∀ x ∈ {x : Coord5 | 0 < r x}, Ref.omega a a x ≠ 0 := fun x hx =>
      (Ref.omega_pos hx a a).ne'
    have htv : ContDiffOn ℝ ∞ (mpTimeVec a) {x : Coord5 | 0 < r x} := by
      unfold mpTimeVec
      exact ((contDiffOn_const.add (contDiffOn_const.div hsm_ω hω_ne)).smul contDiffOn_const).sub
        ((contDiffOn_const.div hsm_ω hω_ne).smul hsm_n)
    have hc_pos : ∀ x ∈ {x : Coord5 | 0 < r x}, 0 < 1 + Ref.mass a a / Ref.omega a a x := fun x hx => by
      have hm : 0 < Ref.mass a a := by unfold Ref.mass; positivity
      have hω : 0 < Ref.omega a a x := Ref.omega_pos hx a a
      positivity
    let F : Coord5 → Coord5 :=
      fun x => (Real.sqrt (1 + Ref.mass a a / Ref.omega a a x))⁻¹ • mpTimeVec a x
    have hnorm_cd : ContDiffOn ℝ ∞ F (mpOpen : Set Coord5) := by
      rw [hdom]
      have hc_sm : ContDiffOn ℝ ∞ (fun x => 1 + Ref.mass a a / Ref.omega a a x) {x : Coord5 | 0 < r x} :=
        contDiffOn_const.add (contDiffOn_const.div hsm_ω hω_ne)
      have hsq_sm : ContDiffOn ℝ ∞ (fun x => Real.sqrt (1 + Ref.mass a a / Ref.omega a a x))
          {x : Coord5 | 0 < r x} :=
        fun x hx => (Real.contDiffAt_sqrt (hc_pos x hx).ne').comp_contDiffWithinAt x (hc_sm x hx)
      exact (hsq_sm.inv fun x hx => (Real.sqrt_pos.mpr (hc_pos x hx)).ne').smul htv
    exact (contMDiff_mpOpen_tangentField (X := fun p => F p.1) (fun _ => rfl) hnorm_cd).comp
      mpSliceCollarMap_smoothEmbedding.contMDiff
  unit s := by
    have hx : 0 < r (mpSliceCollarMap s).1 := (spatialRadius_eq_r (mpSliceCollarMap s).1) ▸ (mpSliceCollarMap s).2
    have hm : 0 < Ref.mass a a := by unfold Ref.mass; positivity
    have hω : 0 < Ref.omega a a (mpSliceCollarMap s).1 := Ref.omega_pos hx a a
    let c : ℝ := 1 + Ref.mass a a / Ref.omega a a (mpSliceCollarMap s).1
    have hc : 0 < c := by positivity
    change matCLM (reference a a (mpSliceCollarMap s).1)
        ((Real.sqrt c)⁻¹ • mpTimeVec a (mpSliceCollarMap s).1)
        ((Real.sqrt c)⁻¹ • mpTimeVec a (mpSliceCollarMap s).1) = -1
    rw [matCLM_apply]
    simp only [Ref.form_dot, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← Ref.form_dot, form_mpTimeVec_self a hx]
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    calc (Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * -(1 + Ref.mass a a / Ref.omega a a (mpSliceCollarMap s).1))
        = -(c / Real.sqrt c ^ 2) := by dsimp [c]; field_simp [hne]
      _ = -1 := by rw [hsq, div_self hc.ne']
  orth s v := by
    have hx : 0 < r (mpSliceCollarMap s).1 := (spatialRadius_eq_r (mpSliceCollarMap s).1) ▸ (mpSliceCollarMap s).2
    let w : Coord5 := mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpSliceCollarMap s v
    change matCLM (reference a a (mpSliceCollarMap s).1)
        ((Real.sqrt (1 + Ref.mass a a / Ref.omega a a (mpSliceCollarMap s).1))⁻¹ •
          mpTimeVec a (mpSliceCollarMap s).1) w = 0
    rw [matCLM_apply, Ref.form_dot, smul_dotProduct, smul_eq_mul, ← Ref.form_dot,
      form_mpTimeVec a hx]
    dsimp only [w]
    rw [mfderiv_mpSliceCollarMap_zero s v]
    ring
  spacelike s v hv := by
    have hx : 0 < r (mpSliceCollarMap s).1 := (spatialRadius_eq_r (mpSliceCollarMap s).1) ▸ (mpSliceCollarMap s).2
    unfold LorentzianMetric.sliceFlat
    simp only [ContinuousLinearMap.comp_apply]
    let w : Coord5 := mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpSliceCollarMap s v
    change 0 < matCLM (reference a a (mpSliceCollarMap s).1) w w
    rw [matCLM_apply]
    refine Ref.spatial a a hx w (mfderiv_mpSliceCollarMap_zero s v) ?_
    intro h0
    have h0' : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpSliceCollarMap s v =
        mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpSliceCollarMap s 0 := by
      rw [map_zero]; exact h0
    exact hv (mfderiv_mpSliceCollarMap_injective s h0')

end SliceAndHorizon

/-! ## Section 4: Regular-orbit Gram signature and assembling `mpWitness` -/

section AssembleWitness

private lemma mp_gram_det_neg {a R z₁ z₂ w : ℝ} (ha : a = 0 ∨ a = 1)
    (hR : 1 < R) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hz_sum : z₁ + z₂ = 1)
    (hw : w = (1 + a ^ 2) ^ 2 / (R ^ 2 + a ^ 2)) :
    (w - 1) * ((R ^ 2 + a ^ 2) * z₁ + w * a ^ 2 * z₁ ^ 2) * ((R ^ 2 + a ^ 2) * z₂ + w * a ^ 2 * z₂ ^ 2) -
      (w - 1) * (w * a ^ 2 * z₁ * z₂) * (w * a ^ 2 * z₁ * z₂) -
      -w * a * z₁ * (-w * a * z₁) * ((R ^ 2 + a ^ 2) * z₂ + w * a ^ 2 * z₂ ^ 2) +
      -w * a * z₁ * (w * a ^ 2 * z₁ * z₂) * (-w * a * z₂) +
      -w * a * z₂ * (-w * a * z₁) * (w * a ^ 2 * z₁ * z₂) -
      -w * a * z₂ * ((R ^ 2 + a ^ 2) * z₁ + w * a ^ 2 * z₁ ^ 2) * (-w * a * z₂) < 0 := by
  have hRa_pos : 0 < R ^ 2 + a ^ 2 := by positivity
  have hfactor :
      (w - 1) * ((R ^ 2 + a ^ 2) * z₁ + w * a ^ 2 * z₁ ^ 2) * ((R ^ 2 + a ^ 2) * z₂ + w * a ^ 2 * z₂ ^ 2) -
        (w - 1) * (w * a ^ 2 * z₁ * z₂) * (w * a ^ 2 * z₁ * z₂) -
        -w * a * z₁ * (-w * a * z₁) * ((R ^ 2 + a ^ 2) * z₂ + w * a ^ 2 * z₂ ^ 2) +
        -w * a * z₁ * (w * a ^ 2 * z₁ * z₂) * (-w * a * z₂) +
        -w * a * z₂ * (-w * a * z₁) * (w * a ^ 2 * z₁ * z₂) -
        -w * a * z₂ * ((R ^ 2 + a ^ 2) * z₁ + w * a ^ 2 * z₁ ^ 2) * (-w * a * z₂) =
      z₁ * z₂ * (R ^ 2 + a ^ 2) * ((w - 1) * (R ^ 2 + a ^ 2) - w * a ^ 2 * (z₁ + z₂)) := by ring
  have hdet_eq :
      z₁ * z₂ * (R ^ 2 + a ^ 2) * ((w - 1) * (R ^ 2 + a ^ 2) - w * a ^ 2 * (z₁ + z₂)) =
      -(z₁ * z₂ * (R ^ 2 - 1) * (R ^ 2 - a ^ 4)) := by
    rw [hz_sum, hw]
    field_simp [hRa_pos.ne']
    ring
  rw [hfactor, hdet_eq]
  have h1 : 0 < R ^ 2 - 1 := by nlinarith
  have h2 : 0 < R ^ 2 - a ^ 4 := by rcases ha with rfl | rfl <;> nlinarith
  exact neg_lt_zero.mpr (by positivity)

/-- Regular-orbit Gram signature for `a ∈ {0, 1}` and `1 < r(p)`. -/
lemma mpRegularOrbitGram (a : ℝ) (ha : a = 0 ∨ a = 1) (p : mpOpen) (hp : 1 < r p.1)
    (hind : ∀ c : Fin 2 → ℝ, c 0 • mpΦ₁ p + c 1 • mpΦ₂ p = 0 → c = 0) :
    (∀ c : Fin 2 → ℝ, c ≠ 0 →
      0 < (mpMetric a).form p (c 0 • mpΦ₁ p + c 1 • mpΦ₂ p) (c 0 • mpΦ₁ p + c 1 • mpΦ₂ p)) ∧
    (Matrix.of fun i j : Fin 3 =>
      let K : Fin 3 → Coord5 := ![mpT p, mpΦ₁ p, mpΦ₂ p]
      (mpMetric a).form p (K i) (K j)).det < 0 := by
  have hx : 0 < r p.1 := by linarith
  let z₁ : ℝ := Ref.n p.1 1 ^ 2 + Ref.n p.1 2 ^ 2
  let z₂ : ℝ := Ref.n p.1 3 ^ 2 + Ref.n p.1 4 ^ 2
  have hz_sum : z₁ + z₂ = 1 := by dsimp [z₁, z₂]; have := Ref.unit hx; linarith
  have hz₁_pos : 0 < z₁ := by
    have hnn : 0 ≤ z₁ := by dsimp [z₁]; positivity
    rcases hnn.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hn1 : Ref.n p.1 1 = 0 := by nlinarith [sq_nonneg (Ref.n p.1 1), sq_nonneg (Ref.n p.1 2)]
      have hn2 : Ref.n p.1 2 = 0 := by nlinarith [sq_nonneg (Ref.n p.1 1), sq_nonneg (Ref.n p.1 2)]
      have hx1 : p.1 1 = 0 := by rw [n_component hx 1 (by decide), hn1, mul_zero]
      have hx2 : p.1 2 = 0 := by rw [n_component hx 2 (by decide), hn2, mul_zero]
      have hc : (![1, 0] : Fin 2 → ℝ) = 0 := hind ![1, 0] (by
        change (1 : ℝ) • ![0, -p.1 2, p.1 1, 0, 0] + (0 : ℝ) • ![0, 0, 0, -p.1 4, p.1 3] = 0
        rw [one_smul, zero_smul, add_zero]
        ext i; fin_cases i <;> simp [hx1, hx2])
      have := congrFun hc 0; norm_num at this
  have hz₂_pos : 0 < z₂ := by
    have hnn : 0 ≤ z₂ := by dsimp [z₂]; positivity
    rcases hnn.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hn3 : Ref.n p.1 3 = 0 := by nlinarith [sq_nonneg (Ref.n p.1 3), sq_nonneg (Ref.n p.1 4)]
      have hn4 : Ref.n p.1 4 = 0 := by nlinarith [sq_nonneg (Ref.n p.1 3), sq_nonneg (Ref.n p.1 4)]
      have hx3 : p.1 3 = 0 := by rw [n_component hx 3 (by decide), hn3, mul_zero]
      have hx4 : p.1 4 = 0 := by rw [n_component hx 4 (by decide), hn4, mul_zero]
      have hc : (![0, 1] : Fin 2 → ℝ) = 0 := hind ![0, 1] (by
        change (0 : ℝ) • ![0, -p.1 2, p.1 1, 0, 0] + (1 : ℝ) • ![0, 0, 0, -p.1 4, p.1 3] = 0
        rw [zero_smul, one_smul, zero_add]
        ext i; fin_cases i <;> simp [hx3, hx4])
      have := congrFun hc 1; norm_num at this
  obtain ⟨hTT, hT1, hT2, h11, h12, h22⟩ := mpKillingGram_entries a p
  let w : ℝ := Ref.mass a a / (r p.1 ^ 2 + a ^ 2)
  have hsym (u v : Coord5) : (mpMetric a).form p v u = (mpMetric a).form p u v :=
    (mpMetric a).symmetric p v u
  constructor
  · intro c hc
    have hbil : (mpMetric a).form p (c 0 • mpΦ₁ p + c 1 • mpΦ₂ p) (c 0 • mpΦ₁ p + c 1 • mpΦ₂ p) =
        c 0 ^ 2 * ((r p.1 ^ 2 + a ^ 2) * z₁ + w * a ^ 2 * z₁ ^ 2) +
        2 * c 0 * c 1 * (w * a ^ 2 * z₁ * z₂) +
        c 1 ^ 2 * ((r p.1 ^ 2 + a ^ 2) * z₂ + w * a ^ 2 * z₂ ^ 2) := by
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
        smul_eq_mul, hsym (mpΦ₁ p) (mpΦ₂ p), h11, h12, h22]
      ring
    rw [hbil]
    have hrewrite : c 0 ^ 2 * ((r p.1 ^ 2 + a ^ 2) * z₁ + w * a ^ 2 * z₁ ^ 2) +
        2 * c 0 * c 1 * (w * a ^ 2 * z₁ * z₂) +
        c 1 ^ 2 * ((r p.1 ^ 2 + a ^ 2) * z₂ + w * a ^ 2 * z₂ ^ 2) =
        (r p.1 ^ 2 + a ^ 2) * (c 0 ^ 2 * z₁ + c 1 ^ 2 * z₂) + w * a ^ 2 * (c 0 * z₁ + c 1 * z₂) ^ 2 := by
      ring
    rw [hrewrite]
    have hw_nn : 0 ≤ w := by dsimp [w, Ref.mass]; positivity
    have hne : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra hboth
      have h0 : c 0 = 0 := not_ne_iff.mp fun h => hboth (Or.inl h)
      have h1 : c 1 = 0 := not_ne_iff.mp fun h => hboth (Or.inr h)
      exact hc (by ext i; fin_cases i <;> simp [h0, h1])
    have hpos1 : 0 < c 0 ^ 2 * z₁ + c 1 ^ 2 * z₂ := by
      rcases hne with h0 | h1
      · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero h0) hz₁_pos) (by positivity)
      · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (sq_pos_of_ne_zero h1) hz₂_pos)
    have hRa : 0 < r p.1 ^ 2 + a ^ 2 := by positivity
    exact add_pos_of_pos_of_nonneg (mul_pos hRa hpos1) (by positivity)
  · rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply]
    change (mpMetric a).form p (mpT p) (mpT p) * (mpMetric a).form p (mpΦ₁ p) (mpΦ₁ p) * (mpMetric a).form p (mpΦ₂ p) (mpΦ₂ p) -
        (mpMetric a).form p (mpT p) (mpT p) * (mpMetric a).form p (mpΦ₁ p) (mpΦ₂ p) * (mpMetric a).form p (mpΦ₂ p) (mpΦ₁ p) -
        (mpMetric a).form p (mpT p) (mpΦ₁ p) * (mpMetric a).form p (mpΦ₁ p) (mpT p) * (mpMetric a).form p (mpΦ₂ p) (mpΦ₂ p) +
        (mpMetric a).form p (mpT p) (mpΦ₁ p) * (mpMetric a).form p (mpΦ₁ p) (mpΦ₂ p) * (mpMetric a).form p (mpΦ₂ p) (mpT p) +
        (mpMetric a).form p (mpT p) (mpΦ₂ p) * (mpMetric a).form p (mpΦ₁ p) (mpT p) * (mpMetric a).form p (mpΦ₂ p) (mpΦ₁ p) -
        (mpMetric a).form p (mpT p) (mpΦ₂ p) * (mpMetric a).form p (mpΦ₁ p) (mpΦ₁ p) * (mpMetric a).form p (mpΦ₂ p) (mpT p) < 0
    rw [hsym (mpT p) (mpΦ₁ p), hsym (mpT p) (mpΦ₂ p), hsym (mpΦ₁ p) (mpΦ₂ p),
      hTT, hT1, hT2, h11, h12, h22]
    exact mp_gram_det_neg ha hp hz₁_pos hz₂_pos hz_sum (by dsimp only [w, Ref.mass]; ring)

/-- Explicit smooth 5D pure-vacuum black hole exterior witness satisfying every V2 hypothesis
for `a = 0` (5D Schwarzschild–Tangherlini, `κ = 1 > 0`) and `a = 1` (5D extremal equal-spin
Myers–Perry, `κ = 0`). -/
def mpWitness (a : ℝ) (ha : a = 0 ∨ a = 1) : SmoothVacuumBlackHoleExterior where
  M := mpOpen
  g := mpMetric a
  vacuum := mpMetric_isVacuum a
  timeOrient := mpTimeOrient a
  stationFlow := mpStationFlow
  axialFlow := mpAxialFlow
  station_smooth := by
    refine contMDiff_mpOpen_of_val_manifold ?_
    exact ((contMDiff_subtype_val (U := mpOpen) (n := ∞)).comp contMDiff_snd).add
      (contMDiff_fst.smul contMDiff_const)
  axial_smooth := by
    refine contMDiff_mpOpen_of_val_manifold ?_
    have hθ₁ : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞
        (fun p : (ℝ × ℝ) × mpOpen => p.1.1) := contMDiff_fst.comp contMDiff_fst
    have hθ₂ : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞
        (fun p : (ℝ × ℝ) × mpOpen => p.1.2) := contMDiff_snd.comp contMDiff_fst
    have hx (k : Fin 5) : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞
        (fun p : (ℝ × ℝ) × mpOpen => p.2.1 k) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).contDiff.contMDiff.comp
        ((contMDiff_subtype_val (U := mpOpen) (n := ∞)).comp contMDiff_snd)
    have hmul (f g : (ℝ × ℝ) × mpOpen → ℝ)
        (hf : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ f)
        (hg : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ g) :
        ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ (fun p => f p * g p) :=
      fun p => (hf.smul hg p).congr_of_eventuallyEq (Eventually.of_forall fun q => by simp [smul_eq_mul])
    have hneg1 : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞
        (fun _ : (ℝ × ℝ) × mpOpen => (-1 : ℝ)) := contMDiff_const
    have hsub (f g : (ℝ × ℝ) × mpOpen → ℝ)
        (hf : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ f)
        (hg : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ g) :
        ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ (fun p => f p - g p) :=
      fun p => ((hf p).add ((hneg1 p).smul (hg p))).congr_of_eventuallyEq
        (Eventually.of_forall fun q => by simp [sub_eq_add_neg])
    rw [contMDiff_pi_module_iff]
    intro i
    fin_cases i
    · exact hx 0
    · exact hsub _ _ (hmul _ _ (Real.contDiff_cos.contMDiff.comp hθ₁) (hx 1))
        (hmul _ _ (Real.contDiff_sin.contMDiff.comp hθ₁) (hx 2))
    · exact ContMDiff.add (hmul _ _ (Real.contDiff_sin.contMDiff.comp hθ₁) (hx 1))
        (hmul _ _ (Real.contDiff_cos.contMDiff.comp hθ₁) (hx 2))
    · exact hsub _ _ (hmul _ _ (Real.contDiff_cos.contMDiff.comp hθ₂) (hx 3))
        (hmul _ _ (Real.contDiff_sin.contMDiff.comp hθ₂) (hx 4))
    · exact ContMDiff.add (hmul _ _ (Real.contDiff_sin.contMDiff.comp hθ₂) (hx 3))
        (hmul _ _ (Real.contDiff_cos.contMDiff.comp hθ₂) (hx 4))
  station_zero p := by apply Subtype.ext; simp [mpStationFlow, timeShift5]
  station_add s t p := by
    apply Subtype.ext; ext i; simp only [mpStationFlow, timeShift5, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply]
    by_cases hi : i = 0
    · simp [hi]; ring
    · simp [hi]
  axial_zero p := by apply Subtype.ext; ext i; fin_cases i <;> simp [mpAxialFlow, axialRot5]
  axial_add a₁ a₂ b₁ b₂ p := by
    apply Subtype.ext; ext i
    fin_cases i <;> simp [mpAxialFlow, axialRot5, Real.cos_add, Real.sin_add] <;> ring
  axial_period₁ θ₁ θ₂ p := by
    apply Subtype.ext; ext i
    fin_cases i <;> simp [mpAxialFlow, axialRot5, Real.cos_add_two_pi, Real.sin_add_two_pi]
  axial_period₂ θ₁ θ₂ p := by
    apply Subtype.ext; ext i
    fin_cases i <;> simp [mpAxialFlow, axialRot5, Real.cos_add_two_pi, Real.sin_add_two_pi]
  flow_comm s θ₁ θ₂ p := by
    have hsingle : (s • Pi.single (0 : Fin 5) (1 : ℝ) : Coord5) = ![s, 0, 0, 0, 0] := by
      ext i; fin_cases i <;> simp
    apply Subtype.ext; ext i
    simp only [mpStationFlow, mpAxialFlow, timeShift5, hsingle]
    fin_cases i <;> simp [axialRot5]
  station_isom s p u v := by
    let u' : Coord5 := u
    let v' : Coord5 := v
    have hmf (w : Coord5) : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (mpStationFlow s) p w = w := by
      rw [mfderiv_mpOpen_eq_fderiv_apply (F := timeShift5 s) (fun _ => rfl) p
        (by unfold timeShift5; fun_prop)]
      unfold timeShift5
      rw [fderiv_add_const, fderiv_fun_id]; rfl
    change matCLM (reference a a (timeShift5 s p.1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (mpStationFlow s) p u')
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (mpStationFlow s) p v') =
      matCLM (reference a a p.1) u' v'
    have hstat : reference a a (timeShift5 s p.1) = reference a a p.1 := Ref.stationary a a s p.1
    rw [hmf u', hmf v', matCLM_apply, matCLM_apply, hstat]
  axial_isom θ₁ θ₂ p u v := by
    let u' : Coord5 := u
    let v' : Coord5 := v
    have hmf (w : Coord5) : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (mpAxialFlow θ₁ θ₂) p w = axialRot5 θ₁ θ₂ w := by
      rw [mfderiv_mpOpen_eq_fderiv_apply (F := axialRotCLM θ₁ θ₂) (fun _ => rfl) p
        (axialRotCLM θ₁ θ₂).differentiableAt, (axialRotCLM θ₁ θ₂).fderiv]; rfl
    change matCLM (reference a a (axialRot5 θ₁ θ₂ p.1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (mpAxialFlow θ₁ θ₂) p u')
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (mpAxialFlow θ₁ θ₂) p v') =
      matCLM (reference a a p.1) u' v'
    rw [hmf u', hmf v', matCLM_apply, matCLM_apply]
    exact form_axialRot5 a θ₁ θ₂ ((spatialRadius_eq_r p.1) ▸ p.2) u' v'
  T := mpT
  Φ₁ := mpΦ₁
  Φ₂ := mpΦ₂
  T_gen p := by
    have hd : HasDerivAt (fun s => (mpStationFlow s p).1) (Pi.single 0 1) 0 := by
      change HasDerivAt (fun s => p.1 + s • Pi.single 0 1) (Pi.single 0 1) 0
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (0 : Fin 5) (1 : ℝ))).const_add p.1
    rw [mfderiv_real_mpOpen_eq_deriv 0 hd.differentiableAt, hd.deriv]; rfl
  Φ₁_gen p := by
    let v1 : Coord5 := mpΦ₁ p
    have hd : HasDerivAt (fun θ => (mpAxialFlow θ 0 p).1) v1 0 := by
      rw [hasDerivAt_pi]; intro i
      fin_cases i
      · simpa [mpAxialFlow, axialRot5, v1, mpΦ₁] using hasDerivAt_const (0 : ℝ) (p.1 0)
      · simpa [mpAxialFlow, axialRot5, v1, mpΦ₁] using
          ((Real.hasDerivAt_cos 0).mul_const (p.1 1)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (p.1 2))
      · simpa [mpAxialFlow, axialRot5, v1, mpΦ₁] using
          ((Real.hasDerivAt_sin 0).mul_const (p.1 1)).fun_add ((Real.hasDerivAt_cos 0).mul_const (p.1 2))
      · simpa [mpAxialFlow, axialRot5, v1, mpΦ₁] using hasDerivAt_const (0 : ℝ) (p.1 3)
      · simpa [mpAxialFlow, axialRot5, v1, mpΦ₁] using hasDerivAt_const (0 : ℝ) (p.1 4)
    rw [mfderiv_real_mpOpen_eq_deriv 0 hd.differentiableAt, hd.deriv]
  Φ₂_gen p := by
    let v2 : Coord5 := mpΦ₂ p
    have hd : HasDerivAt (fun θ => (mpAxialFlow 0 θ p).1) v2 0 := by
      rw [hasDerivAt_pi]; intro i
      fin_cases i
      · simpa [mpAxialFlow, axialRot5, v2, mpΦ₂] using hasDerivAt_const (0 : ℝ) (p.1 0)
      · simpa [mpAxialFlow, axialRot5, v2, mpΦ₂] using hasDerivAt_const (0 : ℝ) (p.1 1)
      · simpa [mpAxialFlow, axialRot5, v2, mpΦ₂] using hasDerivAt_const (0 : ℝ) (p.1 2)
      · simpa [mpAxialFlow, axialRot5, v2, mpΦ₂] using
          ((Real.hasDerivAt_cos 0).mul_const (p.1 3)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (p.1 4))
      · simpa [mpAxialFlow, axialRot5, v2, mpΦ₂] using
          ((Real.hasDerivAt_sin 0).mul_const (p.1 3)).fun_add ((Real.hasDerivAt_cos 0).mul_const (p.1 4))
    rw [mfderiv_real_mpOpen_eq_deriv 0 hd.differentiableAt, hd.deriv]
  T_killing := mpT_killing a
  Φ₁_killing := mpΦ₁_killing a
  Φ₂_killing := mpΦ₂_killing a
  R_end := 2
  R_end_pos := by norm_num
  α_decay := 2
  α_decay_ge := le_rfl
  endChart := mpEndChart a
  endChartInv := mpEndChartInv a
  endChart_smooth := mpEndChart_smooth a
  endChartInv_smooth := mpEndChartInv_smooth a
  endChart_left_inv x hx := mpEndChart_left_inv a hx
  endChart_right_inv p hp := by
    rw [endRegionOf, mpEndRegion_eq a] at hp
    exact mpEndChart_right_inv a hp
  endChart_open := by
    rw [endRegionOf, mpEndRegion_eq a]
    exact isOpen_lt continuous_const (Ref.continuous_r.comp continuous_subtype_val)
  endChart_station s x hx := mpEndChart_station a s x hx
  endChart_axial θ₁ θ₂ x hx := mpEndChart_axial a θ₁ θ₂ x hx
  endChart_decay i j := mpEndChart_asymptoticDecay a ha i j
  end_T_futureTimelike p hp := by
    rw [endRegionOf, mpEndRegion_eq a] at hp
    have hgt2 : 2 < r p.1 := hp
    have hx : 0 < r p.1 := by linarith
    obtain ⟨hTT, _, _, _, _, _⟩ := mpKillingGram_entries a p
    constructor
    · rw [hTT]
      unfold Ref.mass
      rcases ha with rfl | rfl
      · rw [sub_neg, div_lt_one (by positivity)]; nlinarith
      · rw [sub_neg, div_lt_one (by positivity)]; nlinarith
    · let vT : Coord5 := mpT p
      change matCLM (reference a a p.1) (mpTimeVec a p.1) vT < 0
      rw [matCLM_apply, form_mpTimeVec a hx]; simp [vT, mpT]
  exterior_stronglyCausal := by
    change let E := exteriorOf (mpTimeOrient a) (mpEndChart a) 2; _
    rw [mpExterior_eq a ha]
    exact mpExterior_stronglyCausal a ha
  exterior_compactDiamonds := by
    change let E := exteriorOf (mpTimeOrient a) (mpEndChart a) 2; _
    rw [mpExterior_eq a ha]
    exact mpExterior_compactDiamonds a ha
  exterior_simplyConnected := by
    rw [mpExterior_eq a ha]
    exact mpExterior_simplyConnected
  slice := mpSlice
  slice_closed :=
    (isClosed_eq ((continuous_apply 0).comp continuous_subtype_val) continuous_const).inter
      (isClosed_le continuous_const (Ref.continuous_r.comp continuous_subtype_val))
  slice_connected := by
    let f : Set.Ici (1 : ℝ) × S3 → mpOpen := fun q =>
      mpPolarEquiv ((0, q.2), ⟨q.1.1 - 1, by change -1 < q.1.1 - 1; linarith [show 1 ≤ q.1.1 from q.1.2]⟩)
    have hf_cont : Continuous f := by
      refine mpPolarEquiv.continuous.comp ((continuous_const.prodMk continuous_snd).prodMk ?_)
      exact ((continuous_subtype_val.comp continuous_fst).sub continuous_const).subtype_mk _
    have hf_range : Set.range f = mpSlice := by
      ext p; constructor
      · rintro ⟨⟨⟨ρ, hρ⟩, y⟩, rfl⟩
        have hy : ‖y.1‖ = 1 := by simp
        have hysq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
          have h1 := EuclideanSpace.norm_sq_eq y.1
          rw [hy, one_pow] at h1
          simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
        have hρ_pos : 0 < ρ := by linarith [show 1 ≤ ρ from hρ]
        refine ⟨rfl, ?_⟩
        change 1 ≤ r ![0, (1 + (ρ - 1)) * y.1 0, (1 + (ρ - 1)) * y.1 1,
          (1 + (ρ - 1)) * y.1 2, (1 + (ρ - 1)) * y.1 3]
        unfold r
        have hsum : ∑ j : Fin 4, ((![0, (1 + (ρ - 1)) * y.1 0, (1 + (ρ - 1)) * y.1 1,
            (1 + (ρ - 1)) * y.1 2, (1 + (ρ - 1)) * y.1 3] : Coord5) j.succ) ^ 2 = ρ ^ 2 := by
          simp only [Fin.sum_univ_four]
          change ((1 + (ρ - 1)) * y.1 0) ^ 2 + ((1 + (ρ - 1)) * y.1 1) ^ 2 +
            ((1 + (ρ - 1)) * y.1 2) ^ 2 + ((1 + (ρ - 1)) * y.1 3) ^ 2 = ρ ^ 2
          linear_combination ρ ^ 2 * hysq
        rw [hsum, Real.sqrt_sq hρ_pos.le]; exact hρ
      · rintro ⟨hp0, hpr⟩
        refine ⟨(⟨r p.1, hpr⟩, (mpPolarEquiv.symm p).1.2), ?_⟩
        have h0 : (mpPolarEquiv.symm p).1.1 = 0 := hp0
        have h2 : (mpPolarEquiv.symm p).2 = (⟨r p.1 - 1, by change -1 < r p.1 - 1; linarith⟩ : IoiOpen) := rfl
        have heq : (((0, (mpPolarEquiv.symm p).1.2) : HorizonCylinder S3),
            (⟨r p.1 - 1, by change -1 < r p.1 - 1; linarith⟩ : IoiOpen)) = mpPolarEquiv.symm p :=
          Prod.ext (Prod.ext h0.symm rfl) h2.symm
        exact (congrArg mpPolarEquiv heq).trans (mpPolarEquiv.apply_symm_apply p)
    have : ConnectedSpace (Set.Ici (1 : ℝ)) :=
      isConnected_iff_connectedSpace.mp isConnected_Ici
    have : ConnectedSpace (Set.Ici (1 : ℝ) × S3) := inferInstance
    rw [← hf_range]
    exact isConnected_range hf_cont
  slice_subset := by
    have hH : futureHorizonOf (mpTimeOrient a) (mpEndChart a) 2 = {p : mpOpen | r p.1 = 1} := by
      simpa [futureHorizonOf, exteriorOf, endRegionOf] using mpFutureHorizon_eq a ha
    rw [mpExterior_eq a ha, hH]
    rintro p ⟨_, hpr⟩
    rcases hpr.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr heq.symm
  slice_axial θ₁ θ₂ p hp := by
    refine ⟨?_, ?_⟩
    · change axialRot5 θ₁ θ₂ p.1 0 = 0; simp [axialRot5, hp.1]
    · change 1 ≤ r (axialRot5 θ₁ θ₂ p.1)
      rw [← spatialRadius_eq_r, spatialRadius_axialRot5, spatialRadius_eq_r]; exact hp.2
  slice_acausal p hp q hq hc := by
    rcases causal_time_lt_or_eq a hc with heq | hlt
    · exact heq
    · linarith [hp.1, hq.1]
  slice_compact_core := by
    have hdiff : mpSlice \ endRegionOf (mpEndChart a) 2 =
        {p : mpOpen | p.1 0 = 0 ∧ 1 ≤ r p.1 ∧ r p.1 ≤ 2} := by
      unfold endRegionOf
      rw [mpEndRegion_eq a]; ext p
      change ((p.1 0 = 0 ∧ 1 ≤ r p.1) ∧ ¬ 2 < r p.1) ↔ p.1 0 = 0 ∧ 1 ≤ r p.1 ∧ r p.1 ≤ 2
      rw [not_lt]; tauto
    rw [hdiff]
    let K : Set Coord5 := {x : Coord5 | x 0 = 0 ∧ 1 ≤ r x ∧ r x ≤ 2}
    have hK_compact : IsCompact K := by
      have hKc : IsClosed K :=
        (isClosed_eq (continuous_apply 0) continuous_const).inter
          ((isClosed_le continuous_const Ref.continuous_r).inter
            (isClosed_le Ref.continuous_r continuous_const))
      have hKb : Bornology.IsBounded K := by
        rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨2, fun x hx => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i
        have hsq := Ref.r_sq x
        have h4 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 ≤ 4 := by
          have hr1 : 0 ≤ r x := by linarith [hx.2.1]
          nlinarith [hx.2.2, hsq]
        fin_cases i
        · simp [hx.1]
        · change |x 1| ≤ 2; exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)], by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]⟩
        · change |x 2| ≤ 2; exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)], by nlinarith [sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]⟩
        · change |x 3| ≤ 2; exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 4)], by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 4)]⟩
        · change |x 4| ≤ 2; exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)], by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]⟩
      exact Metric.isCompact_of_isClosed_isBounded hKc hKb
    let lift : K → mpOpen := fun x => ⟨x.1, by change 0 < spatialRadius x.1; rw [spatialRadius_eq_r]; linarith [x.2.2.1]⟩
    have himg : Set.range lift = {p : mpOpen | p.1 0 = 0 ∧ 1 ≤ r p.1 ∧ r p.1 ≤ 2} := by
      ext p; constructor
      · rintro ⟨x, rfl⟩; exact x.2
      · intro hp; exact ⟨⟨p.1, hp⟩, rfl⟩
    rw [← himg]
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
    exact isCompact_range (Continuous.subtype_mk continuous_subtype_val _)
  slice_meets_orbits p hp := by
    rw [mpExterior_eq a ha] at hp
    refine ⟨-p.1 0, ⟨?_, ?_⟩, fun s hs => ?_⟩
    · change (timeShift5 (-p.1 0) p.1) 0 = 0; simp [timeShift5]
    · change 1 ≤ r (timeShift5 (-p.1 0) p.1); rw [r_timeShift5]; exact hp.le
    · have h0 : (timeShift5 s p.1) 0 = 0 := hs.1
      simp only [timeShift5, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at h0
      linarith
  SliceInt := mpSliceInt
  sliceMarking := mpSliceMarking a
  sliceMarking_range := by
    rw [mpExterior_eq a ha]
    dsimp only [mpSliceMarking]
    ext p; constructor
    · rintro ⟨x, rfl⟩
      have hrx : r (mpSliceMap x).1 = Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2) := by
        rw [← spatialRadius_eq_r]; rfl
      exact ⟨⟨rfl, by rw [hrx]; exact x.2.le⟩, by show 1 < r (mpSliceMap x).1; rw [hrx]; exact x.2⟩
    · rintro ⟨⟨hp0, _⟩, hpr⟩
      let y : Coord4 := ![p.1 1, p.1 2, p.1 3, p.1 4]
      have hy : 1 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
        have hsq := Ref.r_sq p.1
        have hpos : 0 ≤ r p.1 := by linarith
        have : Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) = r p.1 := by
          change Real.sqrt (p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 + p.1 4 ^ 2) = r p.1
          rw [← hsq, Real.sqrt_sq hpos]
        rw [this]; exact hpr
      refine ⟨⟨y, hy⟩, ?_⟩
      apply Subtype.ext; ext i
      fin_cases i <;> simp [mpSliceMap, y, hp0]
  slice_T_transverse q := by
    have hx : 0 < r (mpSliceMap q).1 := (spatialRadius_eq_r (mpSliceMap q).1) ▸ (mpSliceMap q).2
    have hm : 0 < Ref.mass a a := by unfold Ref.mass; positivity
    have hω : 0 < Ref.omega a a (mpSliceMap q).1 := Ref.omega_pos hx a a
    let c : ℝ := 1 + Ref.mass a a / Ref.omega a a (mpSliceMap q).1
    have hc : 0 < c := by positivity
    change matCLM (reference a a (mpSliceMap q).1)
        ((Real.sqrt c)⁻¹ • mpTimeVec a (mpSliceMap q).1) (Pi.single 0 1) ≠ 0
    rw [matCLM_apply, Ref.form_dot, smul_dotProduct, smul_eq_mul, ← Ref.form_dot,
      form_mpTimeVec a hx]
    simp only [Pi.single_eq_same, mul_neg, mul_one, neg_ne_zero]
    exact inv_ne_zero (Real.sqrt_pos.mpr hc).ne'
  slice_end_compat := by
    unfold endRegionOf
    rw [mpEndRegion_eq a]
    ext p; constructor
    · rintro ⟨⟨hp0, _⟩, hpr⟩
      have hrinv : r (mpEndChartInv a p) = r p.1 := by
        rw [← spatialRadius_eq_r, ← spatialRadius_eq_r]
        exact spatialRadius_axialRot5 (a / r p.1) (a / r p.1) p.1
      refine ⟨mpEndChartInv a p, ⟨?_, ?_⟩, mpEndChart_right_inv a hpr⟩
      · change 2 < spatialRadius (mpEndChartInv a p)
        rw [spatialRadius_eq_r, hrinv]; exact hpr
      · change (axialRot5 (a / r p.1) (a / r p.1) p.1) 0 = 0
        simp [axialRot5, hp0]
    · rintro ⟨x, ⟨hx2, hx0⟩, rfl⟩
      have hval := mpEndChart_val_of_mem a hx2
      have hrx : 2 < r (mpEndChart a x).1 := by
        rw [hval, r_mpEndChartFun, ← spatialRadius_eq_r]; exact hx2
      refine ⟨⟨?_, by linarith⟩, hrx⟩
      rw [hval]; change (axialRot5 (-a / r x) (-a / r x) x) 0 = 0
      simp [axialRot5, hx0]
  axis_corners_finite := by
    have hempty : {p ∈ mpSlice | mpΦ₁ p = 0 ∧ mpΦ₂ p = 0} = ∅ := by
      ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hp h1 h2
      have h1' : (mpΦ₁ p : Coord5) = (0 : Coord5) := h1
      have h2' : (mpΦ₂ p : Coord5) = (0 : Coord5) := h2
      have hx1 : p.1 1 = 0 := by have := congrFun h1' 2; simpa [mpΦ₁, Pi.zero_apply] using this
      have hx2 : p.1 2 = 0 := by have := congrFun h1' 1; simp [mpΦ₁] at this; exact this
      have hx3 : p.1 3 = 0 := by have := congrFun h2' 4; simpa [mpΦ₂, Pi.zero_apply] using this
      have hx4 : p.1 4 = 0 := by have := congrFun h2' 3; simp [mpΦ₂] at this; exact this
      have hsq := Ref.r_sq p.1
      rw [hx1, hx2, hx3, hx4] at hsq
      nlinarith [hp.2]
    rw [hempty]; exact finite_empty
  H := S3
  Ω₁ := a / (1 + a ^ 2)
  Ω₂ := a / (1 + a ^ 2)
  κ := if a = 0 then 1 else 0
  κ_nonneg := by split_ifs <;> norm_num
  horizonEmb := mpHorizonEmb
  horizonEmb_range := by
    have hfront : frontier (exteriorOf (mpTimeOrient a) (mpEndChart a) 2) = {p : mpOpen | r p.1 = 1} := by
      have h := mpFutureHorizon_eq a ha
      rw [mpChronologicalFuture_endRegion a, Set.inter_univ] at h
      simpa [exteriorOf, endRegionOf, mpChronologicalFuture_endRegion a] using h
    rw [hfront]
    ext p; constructor
    · rintro ⟨y, rfl⟩; exact ⟨⟨rfl, (mpHorizonEmb_r y).ge⟩, mpHorizonEmb_r y⟩
    · rintro ⟨⟨hp0, _⟩, hpr1⟩
      let v : Vec4 := WithLp.toLp 2 ![p.1 1, p.1 2, p.1 3, p.1 4]
      have hv : ‖v‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsq := Ref.r_sq p.1
        rw [hpr1, one_pow] at hsq
        simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
        change Real.sqrt (p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 + p.1 4 ^ 2) = 1
        rw [← hsq, Real.sqrt_one]
      refine ⟨⟨v, by simp [hv]⟩, ?_⟩
      apply Subtype.ext; ext i
      fin_cases i <;> simp [mpHorizonEmb, v, hp0]
  horizon := mpKillingHorizon a
  horizon_map_eq _ _ := rfl
  horizon_range := by
    have hH : futureHorizonOf (mpTimeOrient a) (mpEndChart a) 2 = {p : mpOpen | r p.1 = 1} := by
      simpa [futureHorizonOf, exteriorOf, endRegionOf] using mpFutureHorizon_eq a ha
    rw [hH]; dsimp only [mpKillingHorizon]
    ext p; constructor
    · rintro ⟨z, rfl⟩; exact mpHorizonFlowMap_r z
    · intro hpr1
      let v : Vec4 := WithLp.toLp 2 ![p.1 1, p.1 2, p.1 3, p.1 4]
      have hv : ‖v‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsq := Ref.r_sq p.1
        rw [hpr1, one_pow] at hsq
        simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
        change Real.sqrt (p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 + p.1 4 ^ 2) = 1
        rw [← hsq, Real.sqrt_one]
      let z0 : HorizonCylinder S3 := (p.1 0, ⟨v, by simp [hv]⟩)
      refine ⟨z0, ?_⟩
      apply Subtype.ext
      rw [mpHorizonFlowMap_val z0]
      ext i; fin_cases i <;> simp [z0, v]
  horizon_generator_eq _ := rfl
  horizon_surfaceGravity z v := by
    let p := mpHorizonFlowMap z
    have hr1 : r p.1 = 1 := mpHorizonFlowMap_r z
    have hx : 0 < r p.1 := by rw [hr1]; norm_num
    let Ω : ℝ := a / (1 + a ^ 2)
    let F : Coord5 → ℝ := fun x => -1 + (r x ^ 2 + a ^ 2) * Ω ^ 2 + 1 / (r x ^ 2 + a ^ 2)
    have hF_eq : ∀ q : mpOpen,
        (mpMetric a).form q (mpHorizonGen a q) (mpHorizonGen a q) = F q.1 := by
      intro q
      let gq : Coord5 := mpHorizonGen a q
      change matCLM (reference a a q.1) gq gq = F q.1
      rw [matCLM_apply]
      exact mpHorizonGenerator_norm a ((spatialRadius_eq_r q.1) ▸ q.2)
    have hF_deriv : HasFDerivAt F (LinearMap.toContinuousLinearMap
        { toFun := fun w : Coord5 => (2 * (a ^ 2 - 1) / (1 + a ^ 2) ^ 2) * (Ref.n p.1 ⬝ᵥ w)
          map_add' := fun w₁ w₂ => by rw [dotProduct_add]; ring
          map_smul' := fun (c : ℝ) (w : Coord5) => by simp [dotProduct_smul]; ring }) p.1 := by
      have hrr : HasFDerivAt (fun x : Coord5 => r x ^ 2) (LinearMap.toContinuousLinearMap
          { toFun := fun w : Coord5 => 2 * (Ref.n p.1 ⬝ᵥ w)
            map_add' := fun w₁ w₂ => by rw [dotProduct_add]; ring
            map_smul' := fun (c : ℝ) (w : Coord5) => by simp [dotProduct_smul]; ring }) p.1 := by
        have hsq_eq : (fun x : Coord5 => r x ^ 2) = fun x => x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
          ext x; exact Ref.r_sq x
        rw [hsq_eq]
        have hp (k : Fin 5) : HasFDerivAt (fun x : Coord5 => x k ^ 2)
            ((2 * p.1 k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k) p.1 := by
          simpa using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).hasFDerivAt.pow 2)
        have hsum := (((hp 1).add (hp 2)).add (hp 3)).add (hp 4)
        convert hsum using 1
        apply ContinuousLinearMap.ext; intro w
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          dotProduct, Fin.sum_univ_five, Ref.n_time, zero_mul, zero_add]
        rw [n_component hx 1 (by decide), n_component hx 2 (by decide),
          n_component hx 3 (by decide), n_component hx 4 (by decide), hr1]
        ring
      have hadd := hrr.add_const (a ^ 2)
      have h1a : 0 < 1 + a ^ 2 := by positivity
      have hterm1 := (hadd.mul_const (Ω ^ 2)).const_add (-1 : ℝ)
      have hterm2 := (hasDerivAt_inv (by rw [hr1, one_pow]; exact h1a.ne')).comp_hasFDerivAt p.1 hadd
      have hF_rw : F = (fun x => -1 + (r x ^ 2 + a ^ 2) * Ω ^ 2) +
          (fun y => y⁻¹) ∘ (fun x => r x ^ 2 + a ^ 2) := by
        ext x; simp [F, one_div]
      rw [hF_rw]
      convert hterm1.add hterm2 using 1
      apply ContinuousLinearMap.ext; intro w
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        _root_.add_apply, _root_.smul_apply, smul_eq_mul, hr1, Ω]
      field_simp [h1a.ne']; ring
    let vC : Coord5 := v
    dsimp only [mpKillingHorizon]
    change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ)
        (fun q => (mpMetric a).form q (mpHorizonGen a q) (mpHorizonGen a q)) p vC =
      (-2 * if a = 0 then 1 else 0) * (mpMetric a).form p (mpHorizonGen a p) vC
    rw [mfderiv_mpOpen_real_eq_fderiv_apply hF_eq p hF_deriv.differentiableAt vC, hF_deriv.fderiv]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    have hdual : (mpMetric a).form p (mpHorizonGen a p) vC =
        (1 / (1 + a ^ 2)) * (Ref.n p.1 ⬝ᵥ vC) := by
      let gp : Coord5 := mpHorizonGen a p
      change matCLM (reference a a p.1) gp vC = _
      rw [matCLM_apply]; exact mpHorizonGenerator_dual a hr1 vC
    rw [hdual]
    have hcalc : (2 * (a ^ 2 - 1) / (1 + a ^ 2) ^ 2) * (Ref.n p.1 ⬝ᵥ vC) =
        (-2 * if a = 0 then 1 else 0) * ((1 / (1 + a ^ 2)) * (Ref.n p.1 ⬝ᵥ vC)) := by
      rcases ha with rfl | rfl <;> norm_num
    exact hcalc
  horizon_generator_future z := by
    have hx : 0 < r (mpHorizonFlowMap z).1 := by rw [mpHorizonFlowMap_r z]; norm_num
    let gq : Coord5 := mpHorizonGen a (mpHorizonFlowMap z)
    change matCLM (reference a a (mpHorizonFlowMap z).1)
        (mpTimeVec a (mpHorizonFlowMap z).1) gq < 0
    rw [matCLM_apply, form_mpTimeVec a hx]
    have h0 : gq 0 = 1 := by
      change (Pi.single (0 : Fin 5) (1 : ℝ) : Coord5) 0 +
          (a / (1 + a ^ 2)) * (0 : ℝ) + (a / (1 + a ^ 2)) * (0 : ℝ) = 1
      simp
    rw [h0]; norm_num
  sliceCollar := mpSliceCollar a
  sliceCollar_zero q := by
    apply Subtype.ext
    ext i; fin_cases i <;> simp [mpSliceCollar, mpSliceCollarMap, mpHorizonEmb]
  sliceCollar_mem_slice_iff ρ q := by
    let z : HorizonCylinder S3 := prodToCyl (ρ, q)
    change (mpSliceCollarMap z).1 0 = 0 ∧ 1 ≤ r (mpSliceCollarMap z).1 ↔ 0 ≤ ρ
    rw [mpSliceCollarMap_r z]
    change (0 : ℝ) = 0 ∧ 1 ≤ Real.exp ρ ↔ 0 ≤ ρ
    simp [Real.one_le_exp_iff]
  sliceCollar_pos_mem_exterior ρ q hρ := by
    rw [mpExterior_eq a ha]
    let z : HorizonCylinder S3 := prodToCyl (ρ, q)
    change 1 < r (mpSliceCollarMap z).1
    rw [mpSliceCollarMap_r z]
    exact Real.one_lt_exp_iff.mpr hρ
  sliceCollar_nhds := by
    refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun p hp => ?_⟩
    rcases hp with ⟨_, hp0, _⟩
    let z : HorizonCylinder S3 := prodToCyl (Real.log (r p.1), (cylToProd (mpPolarEquiv.symm p).1).2)
    refine ⟨z, ?_⟩
    have hfactor : mpSliceCollarMap z = mpCollarEquiv (z, p.1 0) := by
      apply Subtype.ext; ext i; fin_cases i <;>
        simp [mpSliceCollarMap, mpCollarEquiv, mpPolarEquiv, prodToCyl, cylToProd, hp0]
    change mpSliceCollarMap z = p
    rw [hfactor]
    exact mpCollarEquiv.apply_symm_apply p
  sliceCollar_axial θ₁ θ₂ ρ q q' h := by
    have hval := congrArg Subtype.val h
    have h1 := congrFun hval 1
    have h2 := congrFun hval 2
    have h3 := congrFun hval 3
    have h4 := congrFun hval 4
    simp only [mpAxialFlow, mpHorizonEmb, axialRot5, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h1 h2 h3 h4
    apply Subtype.ext
    ext i
    change axialRot5 θ₁ θ₂ (mpSliceCollarMap (prodToCyl (ρ, q))).1 i =
      (mpSliceCollarMap (prodToCyl (ρ, q'))).1 i
    fin_cases i
    · rfl
    · change Real.cos θ₁ * (Real.exp ρ * q.1 0) - Real.sin θ₁ * (Real.exp ρ * q.1 1) =
        Real.exp ρ * q'.1 0
      linear_combination Real.exp ρ * h1
    · change Real.sin θ₁ * (Real.exp ρ * q.1 0) + Real.cos θ₁ * (Real.exp ρ * q.1 1) =
        Real.exp ρ * q'.1 1
      linear_combination Real.exp ρ * h2
    · change Real.cos θ₂ * (Real.exp ρ * q.1 2) - Real.sin θ₂ * (Real.exp ρ * q.1 3) =
        Real.exp ρ * q'.1 2
      linear_combination Real.exp ρ * h3
    · change Real.sin θ₂ * (Real.exp ρ * q.1 2) + Real.cos θ₂ * (Real.exp ρ * q.1 3) =
        Real.exp ρ * q'.1 3
      linear_combination Real.exp ρ * h4
  sliceCollar_transverse q := by
    have hr1 : r (mpHorizonEmb q).1 = 1 := mpHorizonEmb_r q
    have hderiv := mfderiv_mpSliceCollarMap_radial q
    have hy : ‖q.1‖ = 1 := by simp
    have hysq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq q.1
      rw [hy, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
    let v : Coord5 := mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) mpSliceCollarMap (prodToCyl (0, q))
      ((1 : ℝ), (0 : Vec3))
    let gp : Coord5 := mpHorizonGen a (mpHorizonEmb q)
    change matCLM (reference a a (mpHorizonEmb q).1) gp v ≠ 0
    rw [matCLM_apply]
    have hdual : form (reference a a (mpHorizonEmb q).1) gp v =
        (1 / (1 + a ^ 2)) * (Ref.n (mpHorizonEmb q).1 ⬝ᵥ v) :=
      mpHorizonGenerator_dual a hr1 v
    rw [hdual]
    dsimp only [v]
    rw [hderiv]
    have hdot : Ref.n (mpHorizonEmb q).1 ⬝ᵥ ![0, q.1 0, q.1 1, q.1 2, q.1 3] = 1 := by
      simp only [dotProduct, Fin.sum_univ_five, Ref.n, hr1, div_one, Fin.reduceEq, ↓reduceIte,
        zero_mul, zero_add]
      change q.1 0 * q.1 0 + q.1 1 * q.1 1 + q.1 2 * q.1 2 + q.1 3 * q.1 3 = 1
      linear_combination hysq
    rw [hdot, mul_one]
    positivity
  regular_orbit_gram p hp hind := by
    rw [mpExterior_eq a ha] at hp
    exact mpRegularOrbitGram a ha p hp hind

end AssembleWitness

end

end TruthMines.Results.VacuumBlackLensNonexistence
