/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.EuclideanAngularJetConnection

/-!
# Quadratic connection terms preserve the stronger angular jet order

The two exceptional connection patterns from the preceding module
are paired in the actual Ricci contraction with genuinely vanishing
horizon coefficients. The existing flatness product rule therefore
restores the lost order, without replacing any curvature component
or treating an unproved estimate as an assumption.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity (Vec5 christoffel5 IsUFlatUpTo)

variable {S : HorizonShell4} (c : NormalChart4 S)

lemma euclideanConnection_angular_radial_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) {x : Vec5}
    (hx : x ∈ c.euclideanDomain) (hr : x 1 = 0) (a b : Fin 3) :
    christoffel5 (c.euclideanMetric g) x 1 (angularIndex a) (angularIndex b) = 0 := by
  rw [c.euclideanConnection_eq hg hx]
  exact c.horizon_connection_radial_angular_zero hg hΩ hx hr a b

lemma euclideanConnection_angular_generator_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) {x : Vec5}
    (hx : x ∈ c.euclideanDomain) (hr : x 1 = 0) (a b : Fin 3) :
    christoffel5 (c.euclideanMetric g) x (angularIndex a) 0 (angularIndex b) = 0 ∧
      christoffel5 (c.euclideanMetric g) x (angularIndex a) (angularIndex b) 0 = 0 := by
  rw [c.euclideanConnection_eq hg hx, c.euclideanConnection_eq hg hx]
  have h := c.horizon_connection_angular_time_zero hg hΩ hx hr a b
  exact ⟨h, (c.connection_symm_lower hg hx _ _ _).trans h⟩

lemma euclideanConnection_trace_generator_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) {x : Vec5}
    (hx : x ∈ c.euclideanDomain) (hr : x 1 = 0) (i : I) :
    christoffel5 (c.euclideanMetric g) x i i 0 = 0 := by
  rw [c.euclideanConnection_eq hg hx]
  fin_cases i
  · exact c.horizon_connection_generator_zero hg hx hr 0
  · exact (c.connection_symm_lower hg hx 1 1 0).trans
      (c.horizon_connection_radial_time_zero hg hx hr 1)
  · exact (c.connection_symm_lower hg hx 2 2 0).trans
      (c.horizon_connection_angular_time_zero hg hΩ hx hr 0 0)
  · exact (c.connection_symm_lower hg hx 3 3 0).trans
      (c.horizon_connection_angular_time_zero hg hΩ hx hr 1 1)
  · exact (c.connection_symm_lower hg hx 4 4 0).trans
      (c.horizon_connection_angular_time_zero hg hΩ hx hr 2 2)

lemma connectionSlot_radial_good (i j : I) : ¬ RadialAngularConnectionSlot 1 i j := by
  simp [RadialAngularConnectionSlot, IsAngularIndex]

lemma connectionSlot_generator_trace_good (i : I) : ¬ RadialAngularConnectionSlot i i 0 := by
  simp [RadialAngularConnectionSlot, IsAngularIndex]

lemma connectionSlot_angular_generator_good {a b : I}
    (ha : IsAngularIndex a) (hb : IsAngularIndex b) :
    ¬ RadialAngularConnectionSlot a 0 b ∧ ¬ RadialAngularConnectionSlot a b 0 := by
  simp [RadialAngularConnectionSlot, IsAngularIndex, ha.1, ha.2, hb.1, hb.2]

/-- The actual trace-product term in the angular Ricci equation
retains the refined order for each pair of contracted indices. -/
theorem euclideanAngular_traceProduct_flat {Ω : ℝ} {g : MetricField} {m : ℕ}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0)
    (h : c.RefinedGeneratorJets g m) (a b : Fin 3) (i j : I) :
    IsUFlatUpTo c.euclideanDomain (m + 1) (fun x =>
      christoffel5 (c.euclideanMetric g) x i i j *
        christoffel5 (c.euclideanMetric g) x j (angularIndex b) (angularIndex a)) := by
  have hO := c.euclideanDomain_open
  have hp := c.euclideanConnection_flat_pred hg h.flat
  have hf := c.euclideanConnection_flat_refined hg h
  have ha := angularIndex_isAngular a
  have hb := angularIndex_isAngular b
  by_cases h1 : RadialAngularConnectionSlot i i j
  · have hj : j = 1 := by
      rcases h1 with ⟨hi, hia, _⟩ | ⟨hi, hi'⟩
      · exact False.elim (hia.1 hi)
      · rcases hi' with ⟨hi1, _⟩ | ⟨hj, _⟩
        · exact False.elim (hi.2 hi1)
        · exact hj
    subst j
    refine ((hf 1 (angularIndex b) (angularIndex a) (connectionSlot_radial_good _ _)).mul_of_flat_succ_and_zero_hor
      hO (fun x hx hr => c.euclideanConnection_angular_radial_zero hg hΩ hx hr b a)
      (hp i i 1)).congr_on hO fun x _ => ?_
    exact mul_comm _ _
  · by_cases h2 : RadialAngularConnectionSlot j (angularIndex b) (angularIndex a)
    · have hj : j = 0 := by
        rcases h2 with ⟨hj, _, _⟩ | ⟨_, (⟨hb1, _⟩ | ⟨ha1, _⟩)⟩
        · exact hj
        · exact False.elim (hb.2 hb1)
        · exact False.elim (ha.2 ha1)
      subst j
      exact (hf i i 0 h1).mul_of_flat_succ_and_zero_hor hO
        (fun x hx hr => c.euclideanConnection_trace_generator_zero hg hΩ hx hr i)
        (hp 0 (angularIndex b) (angularIndex a))
    · exact (hf i i j h1).mul hO (hf j (angularIndex b) (angularIndex a) h2)

/-- The second actual quadratic angular Ricci contraction has the
same stronger order: each exceptional radial angular connection is
paired with a zero generator/angular or radial/angular connection. -/
theorem euclideanAngular_pairProduct_flat {Ω : ℝ} {g : MetricField} {m : ℕ}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0)
    (h : c.RefinedGeneratorJets g m) (a b : Fin 3) (i j : I) :
    IsUFlatUpTo c.euclideanDomain (m + 1) (fun x =>
      christoffel5 (c.euclideanMetric g) x i (angularIndex b) j *
        christoffel5 (c.euclideanMetric g) x j i (angularIndex a)) := by
  have hO := c.euclideanDomain_open
  have hp := c.euclideanConnection_flat_pred hg h.flat
  have hf := c.euclideanConnection_flat_refined hg h
  have ha := angularIndex_isAngular a
  have hb := angularIndex_isAngular b
  by_cases h1 : RadialAngularConnectionSlot i (angularIndex b) j
  · rcases h1 with ⟨rfl, _, hj⟩ | ⟨hi, hi'⟩
    · obtain ⟨d, rfl⟩ := exists_angularIndex_of_isAngular hj
      refine ((hf (angularIndex d) 0 (angularIndex a)
        (connectionSlot_angular_generator_good (angularIndex_isAngular d) ha).1).mul_of_flat_succ_and_zero_hor
        hO (fun x hx hr => (c.euclideanConnection_angular_generator_zero hg hΩ hx hr d a).1)
        (hp 0 (angularIndex b) (angularIndex d))).congr_on hO fun x _ => ?_
      exact mul_comm _ _
    · rcases hi' with ⟨hh, _⟩ | ⟨rfl, _⟩
      · exact False.elim (hb.2 hh)
      · obtain ⟨d, rfl⟩ := exists_angularIndex_of_isAngular hi
        refine ((hf 1 (angularIndex d) (angularIndex a) (connectionSlot_radial_good _ _)).mul_of_flat_succ_and_zero_hor
          hO (fun x hx hr => c.euclideanConnection_angular_radial_zero hg hΩ hx hr d a)
          (hp (angularIndex d) (angularIndex b) 1)).congr_on hO fun x _ => ?_
        exact mul_comm _ _
  · by_cases h2 : RadialAngularConnectionSlot j i (angularIndex a)
    · rcases h2 with ⟨rfl, hi, _⟩ | ⟨hj, hj'⟩
      · obtain ⟨d, rfl⟩ := exists_angularIndex_of_isAngular hi
        exact (hf (angularIndex d) (angularIndex b) 0 h1).mul_of_flat_succ_and_zero_hor hO
          (fun x hx hr => (c.euclideanConnection_angular_generator_zero hg hΩ hx hr d b).2)
          (hp 0 (angularIndex d) (angularIndex a))
      · rcases hj' with ⟨rfl, _⟩ | ⟨hh, _⟩
        · obtain ⟨d, rfl⟩ := exists_angularIndex_of_isAngular hj
          exact (hf 1 (angularIndex b) (angularIndex d) h1).mul_of_flat_succ_and_zero_hor hO
            (fun x hx hr => c.euclideanConnection_angular_radial_zero hg hΩ hx hr b d)
            (hp (angularIndex d) 1 (angularIndex a))
        · exact False.elim (ha.2 hh)
    · exact (hf i (angularIndex b) j h1).mul hO (hf j i (angularIndex a) h2)

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
