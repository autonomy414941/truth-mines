/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.EuclideanAngularJetProducts

/-!
# Refined radial inverse and the principal angular Ricci term

The exact Gaussian-null block inverse gains one transverse order in
its radial row when the mixed and lapse metric jets have been
upgraded. Its radial-radial entry has a true double zero at the
degenerate horizon. Consequently the radial derivative of the
upper-radial angular connection differs from the principal mixed
second derivative only by terms of the stronger flatness order.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
  (Vec5 pderiv5 christoffel5 IsUFlatUpTo isUFlatUpTo_matrix_inv_entry gncBlockInvMat5
   pderiv5_congr_nhds pderiv5_add pderiv5_sub pderiv5_mul pderiv5_const_mul
   contDiffOn_pderiv5_of_isOpen)

variable {S : HorizonShell4} (c : NormalChart4 S)

lemma euclideanMetric_mixed_horizon_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : Vec5} (hx : x ∈ c.euclideanDomain)
    (hr : x 1 = 0) (a : Fin 3) : c.euclideanMetric g x 0 (angularIndex a) = 0 :=
  c.metric_horizon_time_angular hg hx hr a

lemma euclideanInverse_angular_eq {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : Vec5} (hx : x ∈ c.euclideanDomain)
    (a b : Fin 3) :
    (c.euclideanMetric g x)⁻¹ (angularIndex a) (angularIndex b) =
      (c.angularMetric g (euclideanCoordinates5 x))⁻¹ a b := by
  change (c.metric g (euclideanCoordinates5 x))⁻¹ (angularIndex a) (angularIndex b) = _
  rw [c.metric_inverse_eq_GNI hg hx]
  fin_cases a <;> fin_cases b <;> rfl

lemma euclideanInverse_radial_angular_flat {Ω : ℝ} {g : MetricField} {m : ℕ}
    (hg : GaussianNullVacuumData4 S Ω g) (h : c.RefinedGeneratorJets g m) (a : Fin 3) :
    IsUFlatUpTo c.euclideanDomain (m + 2) (fun x => (c.euclideanMetric g x)⁻¹ 1 (angularIndex a)) := by
  let G := c.euclideanMetric g
  have hO := c.euclideanDomain_open
  have hi := isUFlatUpTo_matrix_inv_entry hO (fun _ hx => c.euclideanMetric_det_ne_zero hg hx) h.flat
  refine ((IsUFlatUpTo.sum Finset.univ hO fun b _ =>
    ((h.mixed b).1).mul_of_flat_succ_and_zero_hor hO
      (fun _ hx hr => c.euclideanMetric_mixed_horizon_zero hg hx hr b)
      (hi (angularIndex b) (angularIndex a))).neg hO).congr_on hO fun x hx => ?_
  change -(∑ b : Fin 3, G x 0 (angularIndex b) * (G x)⁻¹ (angularIndex b) (angularIndex a)) =
    (G x)⁻¹ 1 (angularIndex a)
  dsimp only [G]
  simp_rw [c.euclideanInverse_angular_eq hg hx]
  change _ = (c.metric g (euclideanCoordinates5 x))⁻¹ 1 (angularIndex a)
  rw [c.metric_inverse_eq_GNI hg hx]
  fin_cases a <;> rfl

lemma euclideanInverse_radial_radial_flat {Ω : ℝ} {g : MetricField} {m : ℕ}
    (hg : GaussianNullVacuumData4 S Ω g) (h : c.RefinedGeneratorJets g m) :
    IsUFlatUpTo c.euclideanDomain (m + 2) (fun x => (c.euclideanMetric g x)⁻¹ 1 1) := by
  let G := c.euclideanMetric g
  have hO := c.euclideanDomain_open
  have hi := isUFlatUpTo_matrix_inv_entry hO (fun _ hx => c.euclideanMetric_det_ne_zero hg hx) h.flat
  have hprod (a : Fin 3) : IsUFlatUpTo c.euclideanDomain (m + 2)
      (fun x => G x 0 (angularIndex a) * ∑ b : Fin 3,
        (G x)⁻¹ (angularIndex a) (angularIndex b) * G x 0 (angularIndex b)) :=
    (h.mixed a).1.mul_of_flat_succ_and_zero_hor hO
      (fun _ hx hr => c.euclideanMetric_mixed_horizon_zero hg hx hr a)
      (IsUFlatUpTo.sum Finset.univ hO fun b _ => (hi (angularIndex a) (angularIndex b)).mul hO
        (((h.mixed b).1).mono_nat (Nat.le_succ _)))
  refine ((h.lapse.neg hO).add hO (IsUFlatUpTo.sum Finset.univ hO fun a _ => hprod a)).congr_on
    hO fun x hx => ?_
  change -G x 0 0 + (∑ a : Fin 3, G x 0 (angularIndex a) * ∑ b : Fin 3,
      (G x)⁻¹ (angularIndex a) (angularIndex b) * G x 0 (angularIndex b)) =
    (G x)⁻¹ 1 1
  dsimp only [G]
  simp_rw [c.euclideanInverse_angular_eq hg hx]
  exact (c.metric_inverse_radial_radial hg hx).symm

lemma euclideanInverse_radial_radial_deriv_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : Vec5} (hx : x ∈ c.euclideanDomain)
    (hr : x 1 = 0) : pderiv5 1 (fun y => (c.euclideanMetric g y)⁻¹ 1 1) x = 0 := by
  have hs := Coordinate.smooth_inv (c.metric_smooth hg) (fun _ hz => c.metric_det_ne_zero hg hz) 1 1
  have he := pderiv5_comp_euclideanCoordinates5
    ((hs.contDiffAt (c.spacetimeDomain_open.mem_nhds hx)).differentiableAt (by simp)) 1
  rw [show pderiv5 1 (fun y => (c.euclideanMetric g y)⁻¹ 1 1) x =
    D 1 (fun y => (c.metric g y)⁻¹ 1 1) (euclideanCoordinates5 x) from he]
  exact c.metric_inverse_radial_radial_deriv_zero hg hx hr

lemma euclidean_radialRadial_product_deriv_flat {Ω : ℝ} {g : MetricField} {m : ℕ}
    (hg : GaussianNullVacuumData4 S Ω g) (h : c.RefinedGeneratorJets g m)
    (a b : I) :
    IsUFlatUpTo c.euclideanDomain (m + 1) (pderiv5 1 (fun x =>
      (c.euclideanMetric g x)⁻¹ 1 1 * pderiv5 1 (fun y => c.euclideanMetric g y a b) x)) := by
  let G := c.euclideanMetric g
  have hO := c.euclideanDomain_open
  have hi := c.euclideanInverse_radial_radial_flat hg h
  have hz : ∀ x ∈ c.euclideanDomain, x 1 = 0 → (G x)⁻¹ 1 1 = 0 :=
    fun _ hx hr => c.euclideanMetric_inverse_radial_lower_zero hg hx hr (by decide : (1 : I) ≠ 0)
  have hd : ∀ x ∈ c.euclideanDomain, x 1 = 0 →
      pderiv5 1 (fun y => (G y)⁻¹ 1 1) x = 0 :=
    fun _ hx hr => c.euclideanInverse_radial_radial_deriv_zero hg hx hr
  have h1 := (hi.pderiv_one hO).mul_of_flat_succ_and_zero_hor hO hd
    ((h.flat a b).pderiv_one hO)
  have h2 := (hi.mono_nat (Nat.le_succ _)).mul_second_deriv_of_double_zero_hor hO
    (by omega : 1 ≤ m + 1) hz hd (h.flat a b)
  refine (h1.add hO h2).congr_on hO fun x hx => ?_
  exact (pderiv5_mul ((hi.1.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
    ((((h.flat a b).pderiv_one hO).1.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)) 1).symm

/-- The radial derivative of the upper-radial angular connection has
the stronger order after the exact principal mixed second derivative
is added back. -/
theorem euclidean_radialAngularConnection_principal_flat {Ω : ℝ} {g : MetricField} {m : ℕ}
    (hg : GaussianNullVacuumData4 S Ω g) (h : c.RefinedGeneratorJets g m)
    (a b : Fin 3) :
    IsUFlatUpTo c.euclideanDomain (m + 1) (fun x =>
      pderiv5 1 (fun y => christoffel5 (c.euclideanMetric g) y 1 (angularIndex b) (angularIndex a)) x +
      (1 / 2 : ℝ) * pderiv5 0 (pderiv5 1 (fun y =>
        c.euclideanMetric g y (angularIndex b) (angularIndex a))) x) := by
  let G := c.euclideanMetric g
  let A := angularIndex a
  let B := angularIndex b
  have hO := c.euclideanDomain_open
  let H := fun x : Vec5 => pderiv5 A (fun y => G y B 0) x + pderiv5 B (fun y => G y A 0) x
  let P := pderiv5 0 (fun y => G y B A)
  let M := fun x : Vec5 => (G x)⁻¹ 1 1 * pderiv5 1 (fun y => G y B A) x
  let Q := fun d : Fin 3 => fun x : Vec5 =>
    pderiv5 A (fun y => G y B (angularIndex d)) x +
      pderiv5 B (fun y => G y A (angularIndex d)) x -
      pderiv5 (angularIndex d) (fun y => G y B A) x
  let L := fun x : Vec5 => ∑ d : Fin 3, (G x)⁻¹ 1 (angularIndex d) * Q d x
  have hH : IsUFlatUpTo c.euclideanDomain (m + 2) H :=
    ((h.mixed b).2.pderiv_tangential hO (angularIndex_ne_radial a)).add hO
      ((h.mixed a).2.pderiv_tangential hO (angularIndex_ne_radial b))
  have hQ (d : Fin 3) : IsUFlatUpTo c.euclideanDomain (m + 1) (Q d) :=
    (((h.flat B (angularIndex d)).pderiv_tangential hO (angularIndex_ne_radial a)).add hO
      ((h.flat A (angularIndex d)).pderiv_tangential hO (angularIndex_ne_radial b))).sub hO
        ((h.flat B A).pderiv_tangential hO (angularIndex_ne_radial d))
  have hL : IsUFlatUpTo c.euclideanDomain (m + 2) L :=
    IsUFlatUpTo.sum Finset.univ hO fun d _ =>
      (c.euclideanInverse_radial_angular_flat hg h d).mul_of_flat_succ_and_zero_hor hO
        (fun _ hx hr => c.euclideanMetric_inverse_radial_angular_zero hg hx hr d) (hQ d)
  have hM := c.euclidean_radialRadial_product_deriv_flat hg h B A
  have hP := (h.flat B A).pderiv_tangential hO (by decide : (0 : I) ≠ 1)
  have hGood := (((hH.pderiv_one hO).sub hO hM).add hO (hL.pderiv_one hO)).const_mul hO (1 / 2 : ℝ)
  refine hGood.congr_on hO fun x hx => ?_
  have he : (fun y => christoffel5 G y 1 B A) =ᶠ[𝓝 x]
      fun y => (1 / 2 : ℝ) * ((H y - P y) - M y + L y) := by
    filter_upwards [hO.mem_nhds hx] with y hy
    unfold christoffel5 Coordinate.christoffel H P M L Q
    rw [Fin.sum_univ_five, Fin.sum_univ_three, c.euclideanMetric_inverse_radial_time hg hy,
      (c.euclideanMetric_radial_deriv_zero hg hy B A).2,
      (c.euclideanMetric_radial_deriv_zero hg hy A B).2]
    simp only [show (2 : I) = angularIndex 0 from rfl, show (3 : I) = angularIndex 1 from rfl,
      show (4 : I) = angularIndex 2 from rfl]
    ring
  have hdH := (hH.1.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hdP := (hP.1.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hInvSm := Coordinate.smooth_inv (c.euclideanMetric_smooth hg)
    (fun _ hz => c.euclideanMetric_det_ne_zero hg hz) 1 1
  have hdM : DifferentiableAt ℝ M x :=
    ((hInvSm.mul ((h.flat B A).pderiv_one hO).1).contDiffAt
      (hO.mem_nhds hx)).differentiableAt (by simp)
  have hdL := (hL.1.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hD := pderiv5_congr_nhds he 1
  rw [pderiv5_const_mul (1 / 2 : ℝ) (((hdH.fun_sub hdP).fun_sub hdM).fun_add hdL) 1,
    pderiv5_add ((hdH.fun_sub hdP).fun_sub hdM) hdL 1,
    pderiv5_sub (hdH.fun_sub hdP) hdM 1, pderiv5_sub hdH hdP 1] at hD
  have hc := Coordinate.partial_comm TruthMines.Results.FiveDimDegenerateHawkingRigidity.basisVec5
    hO (h.flat B A).1 hx 1 0
  change pderiv5 1 P x = pderiv5 0 (pderiv5 1 (fun y => G y B A)) x at hc
  rw [hc] at hD
  linarith

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
