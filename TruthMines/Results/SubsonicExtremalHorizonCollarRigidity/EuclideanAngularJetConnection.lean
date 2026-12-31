/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.EuclideanRadialJetRecursion

/-!
# Refined generator-flatness of the affine null connection

After the radial vacuum equations upgrade the mixed and lapse
components, only the two possible locations of a first radial
derivative of the angular block can lose an order in the connection.
The actual inverse null rows force all other connection components
to retain the stronger flatness. These index facts replace
coordinate-by-coordinate expansions of the product terms in Ricci.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
  (Vec5 pderiv5 christoffel5 IsUFlatUpTo isUFlatUpTo_const isUFlatUpTo_matrix_inv_entry
   gncBlockInvMat5)

variable {S : HorizonShell4} (c : NormalChart4 S)

def IsAngularIndex (i : I) : Prop := i ≠ 0 ∧ i ≠ 1

lemma angularIndex_isAngular (a : Fin 3) : IsAngularIndex (angularIndex a) := by
  unfold IsAngularIndex
  fin_cases a <;> decide

lemma exists_angularIndex_of_isAngular {i : I} (hi : IsAngularIndex i) :
    ∃ a : Fin 3, angularIndex a = i := by
  fin_cases i
  · exact False.elim (hi.1 rfl)
  · exact False.elim (hi.2 rfl)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- Exactly the connection slots in which an unrestricted first
radial derivative of the angular metric may lose one flatness
order. -/
def RadialAngularConnectionSlot (a i j : I) : Prop :=
  (a = 0 ∧ IsAngularIndex i ∧ IsAngularIndex j) ∨
    (IsAngularIndex a ∧ ((i = 1 ∧ IsAngularIndex j) ∨ (j = 1 ∧ IsAngularIndex i)))

structure RefinedGeneratorJets (g : MetricField) (m : ℕ) : Prop where
  flat : ∀ i j : I, IsUFlatUpTo c.euclideanDomain (m + 1) (fun x => c.euclideanMetric g x i j)
  mixed : ∀ b : Fin 3,
    IsUFlatUpTo c.euclideanDomain (m + 2) (fun x => c.euclideanMetric g x 0 (angularIndex b)) ∧
    IsUFlatUpTo c.euclideanDomain (m + 2) (fun x => c.euclideanMetric g x (angularIndex b) 0)
  lapse : IsUFlatUpTo c.euclideanDomain (m + 2) (fun x => c.euclideanMetric g x 0 0)

lemma euclideanMetric_radial_flat_all {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (m : ℕ) (i : I) :
    IsUFlatUpTo c.euclideanDomain m (fun x => c.euclideanMetric g x 1 i) ∧
      IsUFlatUpTo c.euclideanDomain m (fun x => c.euclideanMetric g x i 1) := by
  have h := (isUFlatUpTo_const c.euclideanDomain_open m (e i 0)).congr_on
    c.euclideanDomain_open (fun _ hx => (c.euclideanMetric_radial_row hg hx i).symm)
  refine ⟨h, h.congr_on c.euclideanDomain_open ?_⟩
  intro x hx
  exact congrFun (congrFun (c.euclideanMetric_symmetric hg hx) i) 1

lemma RefinedGeneratorJets.time_flat {Ω : ℝ} {g : MetricField} {m : ℕ}
    (h : c.RefinedGeneratorJets g m) (hg : GaussianNullVacuumData4 S Ω g) (i : I) :
    IsUFlatUpTo c.euclideanDomain (m + 2) (fun x => c.euclideanMetric g x 0 i) ∧
      IsUFlatUpTo c.euclideanDomain (m + 2) (fun x => c.euclideanMetric g x i 0) := by
  fin_cases i
  · exact ⟨h.lapse, h.lapse⟩
  · exact ⟨(c.euclideanMetric_radial_flat_all hg (m + 2) 0).2,
      (c.euclideanMetric_radial_flat_all hg (m + 2) 0).1⟩
  · exact h.mixed 0
  · exact h.mixed 1
  · exact h.mixed 2

lemma euclideanMetric_inverse_null_angular_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : Vec5} (hx : x ∈ c.euclideanDomain)
    (hr : x 1 = 0) {a b : I} (ha : a = 0 ∨ a = 1) (hb : IsAngularIndex b) :
    (c.euclideanMetric g x)⁻¹ a b = 0 := by
  obtain ⟨j, rfl⟩ := exists_angularIndex_of_isAngular hb
  rcases ha with rfl | rfl
  · change (c.metric g (euclideanCoordinates5 x))⁻¹ 0 (angularIndex j) = 0
    rw [c.metric_inverse_time_row hg hx]
    fin_cases j <;> simp [e, angularIndex]
  · exact c.euclideanMetric_inverse_radial_angular_zero hg hx hr j

lemma euclideanMetric_inverse_radial_lower_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : Vec5} (hx : x ∈ c.euclideanDomain)
    (hr : x 1 = 0) {a : I} (ha : a ≠ 0) :
    (c.euclideanMetric g x)⁻¹ a 1 = 0 := by
  change (c.metric g (euclideanCoordinates5 x))⁻¹ a 1 = 0
  rw [c.metric_inverse_symmetric hg hx, c.horizon_inverse_radial_row hg hx hr]
  simp [e, Ne.symm ha]

/-- Every weighted first partial of the metric retains the stronger
flatness unless it is an angular-block radial derivative multiplied
by a genuinely nonzero horizon inverse coefficient. -/
lemma euclideanWeightedDerivative_flat {Ω : ℝ} {g : MetricField} {m : ℕ}
    (hg : GaussianNullVacuumData4 S Ω g) (h : c.RefinedGeneratorJets g m)
    (a b k i j : I)
    (hgood : k ≠ 1 ∨ ¬ IsAngularIndex i ∨ ¬ IsAngularIndex j ∨
      ∀ x ∈ c.euclideanDomain, x 1 = 0 → (c.euclideanMetric g x)⁻¹ a b = 0) :
    IsUFlatUpTo c.euclideanDomain (m + 1) (fun x =>
      (c.euclideanMetric g x)⁻¹ a b * pderiv5 k (fun y => c.euclideanMetric g y i j) x) := by
  have hO := c.euclideanDomain_open
  have hi := isUFlatUpTo_matrix_inv_entry hO (fun _ hx => c.euclideanMetric_det_ne_zero hg hx) h.flat
  rcases hgood with hk | hi' | hj' | hz
  · exact (hi a b).mul hO ((h.flat i j).pderiv_tangential hO hk)
  · have hnull : i = 0 ∨ i = 1 := by
      by_contra hh
      exact hi' ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩
    have hn : IsUFlatUpTo c.euclideanDomain (m + 2) (fun x => c.euclideanMetric g x i j) := by
      rcases hnull with rfl | rfl
      · exact (RefinedGeneratorJets.time_flat c h hg j).1
      · exact (c.euclideanMetric_radial_flat_all hg (m + 2) j).1
    by_cases hk : k = 1
    · subst k; exact (hi a b).mul hO (hn.pderiv_one hO)
    · exact (hi a b).mul hO ((h.flat i j).pderiv_tangential hO hk)
  · have hnull : j = 0 ∨ j = 1 := by
      by_contra hh
      exact hj' ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩
    have hn : IsUFlatUpTo c.euclideanDomain (m + 2) (fun x => c.euclideanMetric g x i j) := by
      rcases hnull with rfl | rfl
      · exact (RefinedGeneratorJets.time_flat c h hg i).2
      · exact (c.euclideanMetric_radial_flat_all hg (m + 2) i).2
    by_cases hk : k = 1
    · subst k; exact (hi a b).mul hO (hn.pderiv_one hO)
    · exact (hi a b).mul hO ((h.flat i j).pderiv_tangential hO hk)
  · by_cases hk : k = 1
    · subst k
      exact (hi a b).mul_of_flat_succ_and_zero_hor hO hz ((h.flat i j).pderiv_one hO)
    · exact (hi a b).mul hO ((h.flat i j).pderiv_tangential hO hk)

/-- All connection components outside the two specified slot
patterns are flat to the stronger transverse order. -/
theorem euclideanConnection_flat_refined {Ω : ℝ} {g : MetricField} {m : ℕ}
    (hg : GaussianNullVacuumData4 S Ω g) (h : c.RefinedGeneratorJets g m)
    (a i j : I) (hgood : ¬ RadialAngularConnectionSlot a i j) :
    IsUFlatUpTo c.euclideanDomain (m + 1) (fun x => christoffel5 (c.euclideanMetric g) x a i j) := by
  have hO := c.euclideanDomain_open
  have hFirst (k : I) := c.euclideanWeightedDerivative_flat hg h a k i j k (by
    by_cases hi : i = 1
    · by_cases hj : IsAngularIndex j
      · by_cases hk : IsAngularIndex k
        · right; right; right
          have ha : a = 0 ∨ a = 1 := by
            by_contra ha
            exact hgood (Or.inr ⟨⟨fun e => ha (Or.inl e), fun e => ha (Or.inr e)⟩,
              Or.inl ⟨hi, hj⟩⟩)
          exact fun x hx hr => c.euclideanMetric_inverse_null_angular_zero hg hx hr ha hk
        · exact Or.inr (Or.inr (Or.inl hk))
      · exact Or.inr (Or.inl hj)
    · exact Or.inl hi)
  have hSecond (k : I) := c.euclideanWeightedDerivative_flat hg h a k j i k (by
    by_cases hj : j = 1
    · by_cases hi : IsAngularIndex i
      · by_cases hk : IsAngularIndex k
        · right; right; right
          have ha : a = 0 ∨ a = 1 := by
            by_contra ha
            exact hgood (Or.inr ⟨⟨fun e => ha (Or.inl e), fun e => ha (Or.inr e)⟩,
              Or.inr ⟨hj, hi⟩⟩)
          exact fun x hx hr => c.euclideanMetric_inverse_null_angular_zero hg hx hr ha hk
        · exact Or.inr (Or.inr (Or.inl hk))
      · exact Or.inr (Or.inl hi)
    · exact Or.inl hj)
  have hThird (k : I) := c.euclideanWeightedDerivative_flat hg h a k k i j (by
    by_cases hk : k = 1
    · subst k
      by_cases hi : IsAngularIndex i
      · by_cases hj : IsAngularIndex j
        · right; right; right
          exact fun x hx hr => c.euclideanMetric_inverse_radial_lower_zero hg hx hr
            (fun ha => hgood (Or.inl ⟨ha, hi, hj⟩))
        · exact Or.inr (Or.inr (Or.inl hj))
      · exact Or.inr (Or.inl hi)
    · exact Or.inl hk)
  have hSum : IsUFlatUpTo c.euclideanDomain (m + 1) (fun x => (1 / 2 : ℝ) *
      ∑ k : I, ((c.euclideanMetric g x)⁻¹ a k * pderiv5 i (fun y => c.euclideanMetric g y j k) x +
        (c.euclideanMetric g x)⁻¹ a k * pderiv5 j (fun y => c.euclideanMetric g y i k) x -
        (c.euclideanMetric g x)⁻¹ a k * pderiv5 k (fun y => c.euclideanMetric g y i j) x)) :=
    (IsUFlatUpTo.sum Finset.univ hO fun k _ =>
      ((hFirst k).add hO (hSecond k)).sub hO (hThird k)).const_mul hO (1 / 2 : ℝ)
  refine hSum.congr_on hO fun x _ => ?_
  unfold christoffel5 Coordinate.christoffel
  simp only [mul_sub, mul_add]
  
end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
