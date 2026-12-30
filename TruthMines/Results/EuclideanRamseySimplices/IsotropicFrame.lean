module

public import TruthMines.Core.Geometry.SphericalRotationalAverage

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full `O(d)` Gram–Schmidt Orthonormal `d`-Frame Rotational Averaging

Constructs an `O(d)`-equivariant measurable family of isometric linear maps
`rotFrame p : Space d → Space d` (`p ∈ frameDomain d ⊆ Fin d → Space d`) via `d`-vector
Gram–Schmidt orthonormalization on `(B^d)^d`, proving without Haar measure on `O(d)` or
Gram–Schmidt Jacobians that for every `d ≥ 2` and every `ξ, v ∈ ℝ^d`:

`∫ p in frameDomain d, cos ⟨ξ, rotFrame p v⟩ = sphericalOmega d (‖ξ‖ * ‖v‖) * (volume (frameDomain d)).toReal`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

noncomputable section

open scoped ENNReal TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Filter Topology
open TruthMines.Core.Geometry.EuclideanPeriodization
open TruthMines.Core.Geometry.SphericalRotationalAverage

/-! ## Section 1: `d`-Step Gram–Schmidt Orthogonalization on `Fin d → Space d` -/

/-- Recursive Gram–Schmidt orthogonalized vectors `gsVec p k ∈ ℝ^d` (`k : ℕ`). -/
def gsVec {d : ℕ} (p : Fin d → Space d) : ℕ → Space d
  | 0 => if h : 0 < d then p ⟨0, h⟩ else 0
  | k + 1 =>
    let v : Space d := if h : k + 1 < d then p ⟨k + 1, h⟩ else 0
    v - ∑ j : Fin (k + 1),
      (inner ℝ (gsVec p j.val) v / ‖gsVec p j.val‖ ^ 2) • gsVec p j.val
termination_by k => k
decreasing_by exact j.isLt

/-- Normalized `i`-th Gram–Schmidt unit vector `u_i(p) ∈ ℝ^d`. -/
def gsUnit {d : ℕ} (p : Fin d → Space d) (i : Fin d) : Space d :=
  ‖gsVec p i.val‖⁻¹ • gsVec p i.val

/-- Isometric `d`-frame linear map `v ↦ ∑_i v_i u_i(p) ∈ ℝ^d`. -/
def rotFrame {d : ℕ} (p : Fin d → Space d) (v : Space d) : Space d :=
  ∑ i : Fin d, (v i) • gsUnit p i

/-- Positive-finite-measure `O(d)`-invariant domain of linearly independent `d`-tuples in `(B^d)^d`. -/
def frameDomain (d : ℕ) : Set (Fin d → Space d) :=
  {p | (∀ i : Fin d, ‖p i‖ ≤ 1) ∧ (∀ i : Fin d, gsVec p i.val ≠ 0)}

theorem measurable_gsVec (d : ℕ) : ∀ k : ℕ, Measurable (fun p : Fin d → Space d => gsVec p k)
  | 0 => by
    have h0 : (fun p : Fin d → Space d => gsVec p 0) =
        fun p => if h : 0 < d then p ⟨0, h⟩ else 0 := by
      ext p; rw [gsVec]
    rw [h0]
    by_cases h : 0 < d
    · simp only [h, ↓reduceDIte]
      exact measurable_pi_apply (⟨0, h⟩ : Fin d)
    · simp only [h, ↓reduceDIte]
      exact measurable_const
  | k + 1 => by
    have hv : Measurable (fun p : Fin d → Space d =>
        if h : k + 1 < d then p ⟨k + 1, h⟩ else (0 : Space d)) := by
      by_cases h : k + 1 < d
      · simp only [h, ↓reduceDIte]
        exact measurable_pi_apply (⟨k + 1, h⟩ : Fin d)
      · simp only [h, ↓reduceDIte]
        exact measurable_const
    have hsum : Measurable (fun p : Fin d → Space d =>
        ∑ j : Fin (k + 1),
          (inner ℝ (gsVec p j.val) (if h : k + 1 < d then p ⟨k + 1, h⟩ else 0) /
            ‖gsVec p j.val‖ ^ 2) • gsVec p j.val) := by
      refine Finset.measurable_sum Finset.univ fun j _ => ?_
      have hj : Measurable (fun p : Fin d → Space d => gsVec p j.val) := measurable_gsVec d j.val
      have hnum : Measurable (fun p : Fin d → Space d =>
          inner ℝ (gsVec p j.val) (if h : k + 1 < d then p ⟨k + 1, h⟩ else 0)) :=
        continuous_inner.measurable.comp (hj.prodMk hv)
      have hden : Measurable (fun p : Fin d → Space d => ‖gsVec p j.val‖ ^ 2) :=
        (continuous_norm.measurable.comp hj).pow_const 2
      exact (hnum.div hden).smul hj
    have heq : (fun p : Fin d → Space d => gsVec p (k + 1)) =
        fun p => (if h : k + 1 < d then p ⟨k + 1, h⟩ else 0) -
          ∑ j : Fin (k + 1),
            (inner ℝ (gsVec p j.val) (if h : k + 1 < d then p ⟨k + 1, h⟩ else 0) /
              ‖gsVec p j.val‖ ^ 2) • gsVec p j.val := by
      ext p; rw [gsVec]
    rw [heq]
    exact hv.sub hsum
termination_by k => k
decreasing_by exact j.isLt

theorem measurable_gsUnit (d : ℕ) (i : Fin d) :
    Measurable (fun p : Fin d → Space d => gsUnit p i) := by
  unfold gsUnit
  have hg := measurable_gsVec d i.val
  exact ((continuous_norm.measurable.comp hg).inv).smul hg

theorem measurable_rotFrame (d : ℕ) (v : Space d) :
    Measurable (fun p : Fin d → Space d => rotFrame p v) := by
  unfold rotFrame
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  exact (measurable_gsUnit d i).const_smul (v i)

theorem measurableSet_frameDomain (d : ℕ) : MeasurableSet (frameDomain d) := by
  have h1 : MeasurableSet {p : Fin d → Space d | ∀ i : Fin d, ‖p i‖ ≤ 1} := by
    have heq : {p : Fin d → Space d | ∀ i : Fin d, ‖p i‖ ≤ 1} =
        ⋂ i : Fin d, {p : Fin d → Space d | ‖p i‖ ≤ 1} := by
      ext p; simp
    rw [heq]
    refine MeasurableSet.iInter fun i => ?_
    exact (isClosed_le (continuous_norm.comp (continuous_apply i)) continuous_const).measurableSet
  have h2 : MeasurableSet {p : Fin d → Space d | ∀ i : Fin d, gsVec p i.val ≠ 0} := by
    have heq : {p : Fin d → Space d | ∀ i : Fin d, gsVec p i.val ≠ 0} =
        ⋂ i : Fin d, {p : Fin d → Space d | gsVec p i.val ≠ 0} := by
      ext p; simp
    rw [heq]
    refine MeasurableSet.iInter fun i => ?_
    exact ((measurableSet_singleton (0 : Space d)).preimage (measurable_gsVec d i.val)).compl
  exact h1.inter h2

theorem volume_frameDomain_lt_top (d : ℕ) : volume (frameDomain d) < ⊤ := by
  have hsub : frameDomain d ⊆
      Set.univ.pi (fun _ : Fin d => Metric.closedBall (0 : Space d) 1) := by
    intro p hp i _
    simpa using hp.1 i
  refine (measure_mono hsub).trans_lt ?_
  rw [MeasureTheory.volume_pi, Measure.pi_pi]
  exact ENNReal.prod_lt_top fun _ _ => measure_closedBall_lt_top

/-! ## Section 2: Strict Diagonal Dominance and Positive Volume of `frameDomain d` -/

private theorem gsVec_triangular_comb {d : ℕ} (p : Fin d → Space d) :
    ∀ (k : ℕ) (hk : k < d),
      ∃ β : Fin d → ℝ,
        β ⟨k, hk⟩ = 1 ∧
        (∀ r : Fin d, k < r.val → β r = 0) ∧
        gsVec p k = ∑ r : Fin d, β r • p r
  | 0, hk => by
    let idx0 : Fin d := ⟨0, hk⟩
    refine ⟨fun r => if r = idx0 then 1 else 0, by simp [idx0], ?_, ?_⟩
    · intro r hr
      have hne : r ≠ idx0 := fun h => by subst h; simp [idx0] at hr
      simp [hne]
    · rw [gsVec]
      simp only [hk, ↓reduceDIte, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, idx0]
  | k + 1, hk => by
    let idx1 : Fin d := ⟨k + 1, hk⟩
    let v : Space d := p idx1
    have hex : ∀ j : Fin (k + 1),
        ∃ βj : Fin d → ℝ,
          (∀ r : Fin d, j.val < r.val → βj r = 0) ∧
          gsVec p j.val = ∑ r : Fin d, βj r • p r := by
      intro j
      obtain ⟨βj, _, hzero, heq⟩ := gsVec_triangular_comb p j.val (by omega)
      exact ⟨βj, hzero, heq⟩
    choose βf hβ_zero hβ_eq using hex
    let α : Fin (k + 1) → ℝ := fun j =>
      inner ℝ (gsVec p j.val) v / ‖gsVec p j.val‖ ^ 2
    let β : Fin d → ℝ := fun r =>
      (if r = idx1 then 1 else 0) - ∑ j : Fin (k + 1), α j * βf j r
    refine ⟨β, ?_, ?_, ?_⟩
    · dsimp only [β, idx1]
      simp only [ite_true]
      have hsum0 : (∑ j : Fin (k + 1), α j * βf j idx1) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hβ_zero j idx1 j.isLt, mul_zero]
      linarith
    · intro r hr
      dsimp only [β]
      have hne : r ≠ idx1 := fun h => by subst h; dsimp [idx1] at hr; omega
      simp only [hne, ite_false]
      have hsum0 : (∑ j : Fin (k + 1), α j * βf j r) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hβ_zero j r (by omega), mul_zero]
      linarith
    · rw [gsVec]
      simp only [hk, ↓reduceDIte]
      change v - ∑ j : Fin (k + 1), α j • gsVec p j.val = ∑ r : Fin d, β r • p r
      have h1 : v = ∑ r : Fin d, (if r = idx1 then (1 : ℝ) else 0) • p r := by
        simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, v]
      have h2 : (∑ j : Fin (k + 1), α j • gsVec p j.val) =
          ∑ r : Fin d, (∑ j : Fin (k + 1), α j * βf j r) • p r := by
        simp_rw [hβ_eq, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_smul]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [β]
      rw [sub_smul]
termination_by k => k
decreasing_by exact j.isLt

theorem volume_frameDomain_toReal_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < (volume (frameDomain d)).toReal := by
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdR_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let ε : ℝ := 1 / (8 * (d : ℝ))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ 1 / 8 := by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
    linarith
  let e : Fin d → Space d := fun i => EuclideanSpace.single i (1 : ℝ)
  let B : Fin d → Set (Space d) := fun i => Metric.ball ((1 / 2 : ℝ) • e i) ε
  have hsub : Set.univ.pi B ⊆ frameDomain d := by
    intro p hp
    refine ⟨?_, ?_⟩
    · intro i
      have hpi : dist (p i) ((1 / 2 : ℝ) • e i) < ε := hp i trivial
      rw [dist_eq_norm] at hpi
      have he_norm : ‖e i‖ = 1 := by simp [e, PiLp.norm_single]
      calc ‖p i‖ = ‖(p i - (1 / 2 : ℝ) • e i) + (1 / 2 : ℝ) • e i‖ := by abel_nf
        _ ≤ ‖p i - (1 / 2 : ℝ) • e i‖ + ‖(1 / 2 : ℝ) • e i‖ := norm_add_le _ _
        _ ≤ ε + 1 / 2 := by
            rw [norm_smul, he_norm, Real.norm_eq_abs,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith
        _ ≤ 1 := by linarith
    · intro i hgs0
      obtain ⟨β, hβi, _, hgs_eq⟩ := gsVec_triangular_comb p i.val i.isLt
      have hcomb0 : (∑ r : Fin d, β r • p r) = 0 := by rw [← hgs_eq, hgs0]
      have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i, Finset.mem_univ i⟩
      obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun r => |β r|) hne_univ
      have hβ0_pos : 0 < |β i₀| := by
        have h1 : (1 : ℝ) ≤ |β i₀| := by
          have hi : ⟨i.val, i.isLt⟩ = i := Fin.ext rfl
          have := hmax i (Finset.mem_univ i)
          rw [hi] at hβi
          rw [hβi, abs_one] at this
          exact this
        linarith
      have hcoord0 : (∑ r : Fin d, β r * p r i₀) = 0 := by
        have h0 := congr_arg (fun w : Space d => w i₀) hcomb0
        simpa [PiLp.smul_apply] using h0
      have hsplit := Finset.add_sum_erase Finset.univ (fun r => β r * p r i₀) (Finset.mem_univ i₀)
      rw [hcoord0] at hsplit
      have hdiag_gt : 3 / 8 < p i₀ i₀ := by
        have hball : ‖p i₀ - (1 / 2 : ℝ) • e i₀‖ < ε := by
          have hmem : p i₀ ∈ B i₀ := hp i₀ trivial
          rwa [Metric.mem_ball, dist_eq_norm] at hmem
        have hc := TruthMines.Core.Geometry.EuclideanPeriodization.abs_coord_le_norm
          (p i₀ - (1 / 2 : ℝ) • e i₀) i₀
        have hval : (p i₀ - (1 / 2 : ℝ) • e i₀) i₀ = p i₀ i₀ - 1 / 2 := by
          simp [e, EuclideanSpace.single, PiLp.sub_apply, PiLp.smul_apply]
        rw [hval] at hc
        have hlt : |p i₀ i₀ - 1 / 2| < ε := lt_of_le_of_lt hc hball
        rw [abs_lt] at hlt
        linarith
      have hoff_le : ∀ r ∈ Finset.univ.erase i₀, |β r * p r i₀| ≤ |β i₀| * ε := by
        intro r hr
        have hr_ne : r ≠ i₀ := (Finset.mem_erase.mp hr).1
        have hball : ‖p r - (1 / 2 : ℝ) • e r‖ < ε := by
          have hmem : p r ∈ B r := hp r trivial
          rwa [Metric.mem_ball, dist_eq_norm] at hmem
        have hc := TruthMines.Core.Geometry.EuclideanPeriodization.abs_coord_le_norm
          (p r - (1 / 2 : ℝ) • e r) i₀
        have hval : (p r - (1 / 2 : ℝ) • e r) i₀ = p r i₀ := by
          simp [e, EuclideanSpace.single, PiLp.sub_apply, PiLp.smul_apply, hr_ne.symm]
        rw [hval] at hc
        have hpr : |p r i₀| ≤ ε := hc.trans hball.le
        rw [abs_mul]
        exact mul_le_mul (hmax r (Finset.mem_univ r)) hpr (abs_nonneg _) (abs_nonneg _)
      have hsum_off :
          |∑ r ∈ Finset.univ.erase i₀, β r * p r i₀| ≤ (1 / 8 : ℝ) * |β i₀| := by
        calc |∑ r ∈ Finset.univ.erase i₀, β r * p r i₀|
          _ ≤ ∑ r ∈ Finset.univ.erase i₀, |β r * p r i₀| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r ∈ Finset.univ.erase i₀, (|β i₀| * ε) := Finset.sum_le_sum hoff_le
          _ ≤ (d : ℝ) * (|β i₀| * ε) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              have hcard : ((Finset.univ.erase i₀).card : ℝ) ≤ (d : ℝ) := by
                have hc : (Finset.univ.erase i₀).card ≤ Fintype.card (Fin d) :=
                  Finset.card_le_univ _
                have hcast : ((Finset.univ.erase i₀).card : ℝ) ≤ (Fintype.card (Fin d) : ℝ) :=
                  Nat.cast_le.mpr hc
                rwa [Fintype.card_fin] at hcast
              exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hβ0_pos.le hε_pos.le)
          _ = (1 / 8 : ℝ) * |β i₀| := by
              dsimp only [ε]
              field_simp [hdR_pos.ne']
      have hdiag_abs : (3 / 8 : ℝ) * |β i₀| < |β i₀ * p i₀ i₀| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < p i₀ i₀)]
        nlinarith
      have heq_abs : |β i₀ * p i₀ i₀| = |∑ r ∈ Finset.univ.erase i₀, β r * p r i₀| := by
        have : β i₀ * p i₀ i₀ = -(∑ r ∈ Finset.univ.erase i₀, β r * p r i₀) := by linarith
        rw [this, abs_neg]
      linarith
  have hpos_pi : 0 < volume (Set.univ.pi B) := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      (Metric.measure_ball_pos volume _ hε_pos).ne')
  exact ENNReal.toReal_pos (hpos_pi.trans_le (measure_mono hsub)).ne'
    (volume_frameDomain_lt_top d).ne

/-! ## Section 3: Orthonormality, Isometry, and `O(d)` Equivariance -/

private theorem gsVec_orthogonal {d : ℕ} (p : Fin d → Space d) :
    ∀ n : ℕ, n < d → (∀ m < n, gsVec p m ≠ 0) →
      ∀ j < n, inner ℝ (gsVec p j) (gsVec p n) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hnz j hj
    rcases n with _ | k
    · omega
    · rw [gsVec]
      simp only [hn, ↓reduceDIte]
      set v : Space d := p ⟨k + 1, hn⟩
      rw [inner_sub_right, inner_sum]
      have hsum_eq :
          (∑ m : Fin (k + 1),
            inner ℝ (gsVec p j)
              ((inner ℝ (gsVec p m.val) v / ‖gsVec p m.val‖ ^ 2) • gsVec p m.val)) =
          inner ℝ (gsVec p j) v := by
        let jf : Fin (k + 1) := ⟨j, hj⟩
        rw [Finset.sum_eq_single jf]
        · dsimp only [jf]
          rw [inner_smul_right, real_inner_self_eq_norm_sq]
          have hj_ne : ‖gsVec p j‖ ^ 2 ≠ 0 :=
            pow_ne_zero 2 (norm_ne_zero_iff.mpr (hnz j hj))
          exact div_mul_cancel₀ _ hj_ne
        · intro m _ hmj
          have hmv_ne : m.val ≠ j := fun h => hmj (Fin.ext h)
          rw [inner_smul_right]
          have horth : inner ℝ (gsVec p j) (gsVec p m.val) = 0 := by
            rcases lt_or_gt_of_ne hmv_ne with hlt | hgt
            · rw [real_inner_comm]
              exact ih j hj (by omega) (fun r hr => hnz r (by omega)) m.val hlt
            · exact ih m.val m.isLt (by omega) (fun r hr => hnz r (by omega)) j hgt
          rw [horth, mul_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ jf))
      rw [hsum_eq, sub_self]

theorem gsUnit_orthonormal {d : ℕ} {p : Fin d → Space d} (hp : p ∈ frameDomain d) :
    (∀ i : Fin d, ‖gsUnit p i‖ = 1) ∧
    (∀ i j : Fin d, i ≠ j → inner ℝ (gsUnit p i) (gsUnit p j) = 0) := by
  refine ⟨?_, ?_⟩
  · intro i
    unfold gsUnit
    have hpos : 0 < ‖gsVec p i.val‖ := norm_pos_iff.mpr (hp.2 i)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  · intro i j hij
    unfold gsUnit
    rw [real_inner_smul_left, real_inner_smul_right]
    have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have horth : inner ℝ (gsVec p i.val) (gsVec p j.val) = 0 := by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact gsVec_orthogonal p j.val j.isLt (fun m hm => hp.2 ⟨m, by omega⟩) i.val hlt
      · rw [real_inner_comm]
        exact gsVec_orthogonal p i.val i.isLt (fun m hm => hp.2 ⟨m, by omega⟩) j.val hgt
    rw [horth, mul_zero, mul_zero]

theorem rotFrame_sub {d : ℕ} (p : Fin d → Space d) (v w : Space d) :
    rotFrame p (v - w) = rotFrame p v - rotFrame p w := by
  unfold rotFrame
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [PiLp.sub_apply, sub_smul]

theorem norm_rotFrame {d : ℕ} {p : Fin d → Space d} (hp : p ∈ frameDomain d) (v : Space d) :
    ‖rotFrame p v‖ = ‖v‖ := by
  rcases gsUnit_orthonormal hp with ⟨hunit, horth⟩
  have hsq : ‖rotFrame p v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold rotFrame
    rw [sum_inner]
    have hrow : ∀ i : Fin d,
        inner ℝ ((v i) • gsUnit p i) (∑ j : Fin d, (v j) • gsUnit p j) = (v i) ^ 2 := by
      intro i
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hunit i]
        ring
      · intro j _ hji
        rw [real_inner_smul_left, real_inner_smul_right, horth i j hji.symm]
        ring
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ i))
    simp_rw [hrow]
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (rotFrame p v), norm_nonneg v]

theorem dist_rotFrame {d : ℕ} {p : Fin d → Space d} (hp : p ∈ frameDomain d) (v w : Space d) :
    dist (rotFrame p v) (rotFrame p w) = dist v w := by
  rw [dist_eq_norm, ← rotFrame_sub, norm_rotFrame hp, dist_eq_norm]

private theorem gsVec_map {d : ℕ} (U : Space d ≃ₗᵢ[ℝ] Space d) (p : Fin d → Space d) :
    ∀ k : ℕ, gsVec (fun i => U (p i)) k = U (gsVec p k)
  | 0 => by
    rw [gsVec, gsVec]
    by_cases h : 0 < d <;> simp [h]
  | k + 1 => by
    rw [gsVec, gsVec]
    have hv : (if h : k + 1 < d then U (p ⟨k + 1, h⟩) else 0) =
        U (if h : k + 1 < d then p ⟨k + 1, h⟩ else 0) := by
      by_cases h : k + 1 < d <;> simp [h]
    simp only [hv, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gsVec_map U p j.val, U.inner_map_map, U.norm_map, map_smul]
termination_by k => k
decreasing_by exact j.isLt

theorem rotFrame_map {d : ℕ} (U : Space d ≃ₗᵢ[ℝ] Space d) (p : Fin d → Space d) (v : Space d) :
    rotFrame (fun i => U (p i)) v = U (rotFrame p v) := by
  unfold rotFrame gsUnit
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gsVec_map U p i.val, U.norm_map, map_smul, map_smul]

theorem preimage_map_frameDomain {d : ℕ} (U : Space d ≃ₗᵢ[ℝ] Space d) :
    (fun p : Fin d → Space d => fun i => U (p i)) ⁻¹' frameDomain d = frameDomain d := by
  ext p
  have h0 : ∀ w : Space d, U w = 0 ↔ w = 0 := fun w => by
    rw [← norm_eq_zero, U.norm_map, norm_eq_zero]
  simp only [mem_preimage, frameDomain, mem_ofPred_eq, U.norm_map, gsVec_map, ne_eq, h0]

/-! ## Section 4: Full `O(d)` Rotational Average Identity (`d ≥ 2`) -/

/-- **Full `O(d)` Frame Rotational Average Theorem in `ℝ^d`** (`d ≥ 2`):
`∫ p in frameDomain d, cos ⟨ξ, rotFrame p v⟩ = sphericalOmega d (‖ξ‖ * ‖v‖) * (volume (frameDomain d)).toReal`. -/
theorem setIntegral_frameDomain_cos_inner {d : ℕ} (hd : 2 ≤ d) (ξ v : Space d) :
    (∫ p in frameDomain d, Real.cos (inner ℝ ξ (rotFrame p v))) =
      sphericalOmega d (‖ξ‖ * ‖v‖) * (volume (frameDomain d)).toReal := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [Measure.real]
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let B : Set (Space d) := puncturedUnitBall d
    have hB_meas : MeasurableSet B := measurableSet_puncturedUnitBall d
    have hB_lt_top : volume B < ⊤ := volume_puncturedUnitBall_lt_top d
    have hB_pos : 0 < (volume B).toReal := volume_puncturedUnitBall_toReal_pos (by omega : 1 ≤ d)
    let Φ : Space d → ℝ := fun η => ∫ p in frameDomain d, Real.cos (inner ℝ η (rotFrame p v))
    have hΦ_inv : ∀ (U : Space d ≃ₗᵢ[ℝ] Space d) (η : Space d), Φ (U.symm η) = Φ η := by
      intro U η
      let ψ : (Fin d → Space d) → (Fin d → Space d) := fun p i => U (p i)
      have hmp : MeasurePreserving ψ volume volume :=
        MeasureTheory.measurePreserving_pi _ _ fun _ => U.measurePreserving
      have hemb : MeasurableEmbedding ψ :=
        (Homeomorph.piCongrRight fun _ : Fin d => U.toHomeomorph).measurableEmbedding
      dsimp only [Φ]
      have hset := hmp.setIntegral_preimage_emb hemb
        (fun q : Fin d → Space d => Real.cos (inner ℝ η (rotFrame q v))) (frameDomain d)
      rw [preimage_map_frameDomain U] at hset
      rw [← hset]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_frameDomain d) fun p _ => ?_
      change Real.cos (inner ℝ (U.symm η) (rotFrame p v)) =
        Real.cos (inner ℝ η (rotFrame (fun i => U (p i)) v))
      rw [rotFrame_map U p v, ← U.inner_map_map (U.symm η) (rotFrame p v), U.apply_symm_apply]
    have hΦ_ball : ∀ y ∈ B, Φ ξ = Φ (‖ξ‖ • (‖y‖⁻¹ • y)) := by
      intro y hy
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
      have ha : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos), inv_mul_cancel₀ hξ_pos.ne']
      have hb : ‖‖y‖⁻¹ • y‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']
      rcases exists_linearIsometryEquiv_unit_to_unit ha hb with ⟨U, hU⟩
      have hsymm : U.symm (‖ξ‖ • (‖y‖⁻¹ • y)) = ξ := by
        rw [map_smul, ← hU, U.symm_apply_apply, smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
      rw [← hΦ_inv U (‖ξ‖ • (‖y‖⁻¹ • y)), hsymm]
    let G : Space d × (Fin d → Space d) → ℝ :=
      fun yp => Real.cos (inner ℝ (‖ξ‖ • (‖yp.1‖⁻¹ • yp.1)) (rotFrame yp.2 v))
    have hG_meas : Measurable G := by
      refine Real.continuous_cos.measurable.comp ?_
      have hm1 : Measurable (fun yp : Space d × (Fin d → Space d) => ‖ξ‖ • (‖yp.1‖⁻¹ • yp.1)) :=
        ((continuous_norm.comp continuous_fst).measurable.inv.smul measurable_fst).const_smul ‖ξ‖
      have hm2 : Measurable (fun yp : Space d × (Fin d → Space d) => rotFrame yp.2 v) :=
        (measurable_rotFrame d v).comp measurable_snd
      exact continuous_inner.measurable.comp (hm1.prodMk hm2)
    have hprod_lt_top : (volume.prod volume) (B ×ˢ frameDomain d) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top hB_lt_top (volume_frameDomain_lt_top d)
    have hG_int : IntegrableOn G (B ×ˢ frameDomain d) (volume.prod volume) := by
      refine Measure.integrableOn_of_bounded hprod_lt_top.ne hG_meas.aestronglyMeasurable
        (M := 1) (Filter.Eventually.of_forall fun _ => ?_)
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have hG_swap_int : IntegrableOn (fun py : (Fin d → Space d) × Space d => G py.swap)
        (frameDomain d ×ˢ B) (volume.prod volume) := by
      have hswap_lt : (volume.prod volume) (frameDomain d ×ˢ B) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top (volume_frameDomain_lt_top d) hB_lt_top
      refine Measure.integrableOn_of_bounded hswap_lt.ne
        (hG_meas.comp measurable_swap).aestronglyMeasurable
        (M := 1) (Filter.Eventually.of_forall fun _ => ?_)
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have h_avg1 :
        (∫ yp in B ×ˢ frameDomain d, G yp ∂(volume.prod volume)) =
          Φ ξ * (volume B).toReal := by
      rw [MeasureTheory.setIntegral_prod G hG_int]
      have hcongr : EqOn (fun y : Space d => ∫ p in frameDomain d, G (y, p))
          (fun _ => Φ ξ) B := fun y hy => (hΦ_ball y hy).symm
      rw [MeasureTheory.setIntegral_congr_fun hB_meas hcongr,
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    have h_avg2 :
        (∫ yp in B ×ˢ frameDomain d, G yp ∂(volume.prod volume)) =
          (sphericalOmega d (‖ξ‖ * ‖v‖) * (volume (frameDomain d)).toReal) *
            (volume B).toReal := by
      rw [← MeasureTheory.setIntegral_prod_swap B (frameDomain d) G,
        MeasureTheory.setIntegral_prod _ hG_swap_int]
      have hcongr : EqOn (fun p : Fin d → Space d => ∫ y in B, G (Prod.swap (p, y)))
          (fun _ => sphericalOmega d (‖ξ‖ * ‖v‖) * (volume B).toReal)
          (frameDomain d) := by
        intro p hp
        have hin : ∀ y : Space d, G (y, p) =
            Real.cos (inner ℝ (‖ξ‖ • rotFrame p v) (‖y‖⁻¹ • y)) := by
          intro y
          dsimp only [G]
          congr 1
          rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm,
            real_inner_smul_left, real_inner_smul_right]
        simp_rw [Prod.swap_prod_mk, hin]
        rw [setIntegral_puncturedUnitBall_cos_unit hd (‖ξ‖ • rotFrame p v), norm_smul,
          norm_rotFrame hp, Real.norm_eq_abs, abs_of_pos hξ_pos]
      rw [MeasureTheory.setIntegral_congr_fun (measurableSet_frameDomain d) hcongr,
        MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
      ring
    exact mul_right_cancel₀ hB_pos.ne' (h_avg1.symm.trans h_avg2)

end

end TruthMines.Results.EuclideanRamseySimplices
