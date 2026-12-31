/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.EuclideanHorizonFlatness
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonLapseRicci

/-!
# Radial vacuum equations in the common horizon-flatness calculus

The actual normal-chart metric has a constant affine null row.
The already verified arbitrary-order flatness calculus for
five-dimensional tensors applies to its literal inverse matrix and
Christoffel coefficients. The mixed radial and null Ricci equations
then upgrade the mixed metric and lapse components by one order.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
  (Vec5 IsUFlatUpTo pderiv5 christoffel5 riemann5 ricci5
   gncBlockInvMat5 contDiffOn_pderiv5_of_isOpen isUFlatUpTo_matrix_inv_entry
   pderiv5_congr_nhds pderiv5_const_mul pderiv5_add pderiv5_sum
   upgrade_of_pderiv1_sq_flat5)

variable {S : HorizonShell4} (c : NormalChart4 S)

lemma euclideanMetric_radial_deriv_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : Vec5} (hx : x ∈ c.euclideanDomain)
    (i j : I) :
    pderiv5 i (fun y => c.euclideanMetric g y 1 j) x = 0 ∧
      pderiv5 i (fun y => c.euclideanMetric g y j 1) x = 0 := by
  rw [c.euclideanMetric_partial hg hx, c.euclideanMetric_partial hg hx]
  exact c.metric_radial_deriv_zero hg hx i j

lemma euclideanMetric_inverse_radial_time {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : Vec5} (hx : x ∈ c.euclideanDomain) :
    (c.euclideanMetric g x)⁻¹ 1 0 = 1 := by
  change (c.metric g (euclideanCoordinates5 x))⁻¹ 1 0 = 1
  rw [c.metric_inverse_eq_GNI hg hx]
  rfl

lemma euclideanMetric_inverse_radial_angular_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : Vec5} (hx : x ∈ c.euclideanDomain)
    (hr : x 1 = 0) (a : Fin 3) :
    (c.euclideanMetric g x)⁻¹ 1 (angularIndex a) = 0 :=
  c.horizon_inverse_angular_radial_row_zero hg hx hr a

/-- Exact radial-slot Christoffel formula, valid at every point of
the actual affine null chart. -/
lemma euclideanConnection_radial {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : Vec5} (hx : x ∈ c.euclideanDomain)
    (a b : I) :
    christoffel5 (c.euclideanMetric g) x a b 1 = (1 / 2 : ℝ) * ∑ i : I,
      (c.euclideanMetric g x)⁻¹ a i * pderiv5 1 (fun y => c.euclideanMetric g y b i) x := by
  unfold christoffel5 Coordinate.christoffel
  have h (i : I) :
      pderiv5 b (fun y => c.euclideanMetric g y 1 i) x = 0 ∧
      pderiv5 i (fun y => c.euclideanMetric g y b 1) x = 0 :=
    ⟨(c.euclideanMetric_radial_deriv_zero hg hx b i).1,
      (c.euclideanMetric_radial_deriv_zero hg hx i b).2⟩
  simp_rw [(h _).1, (h _).2, zero_add, sub_zero]

lemma euclideanConnection_radial_upper_radial {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : Vec5} (hx : x ∈ c.euclideanDomain)
    (b : I) :
    christoffel5 (c.euclideanMetric g) x 1 b 1 =
      (1 / 2 : ℝ) * pderiv5 1 (fun y => c.euclideanMetric g y b 0) x +
      (1 / 2 : ℝ) * ∑ a : Fin 3, (c.euclideanMetric g x)⁻¹ 1 (angularIndex a) *
        pderiv5 1 (fun y => c.euclideanMetric g y b (angularIndex a)) x := by
  rw [c.euclideanConnection_radial hg hx, Fin.sum_univ_five, Fin.sum_univ_three,
    c.euclideanMetric_inverse_radial_time hg hx, (c.euclideanMetric_radial_deriv_zero hg hx 1 b).2]
  simp only [show (2 : I) = angularIndex 0 from rfl, show (3 : I) = angularIndex 1 from rfl,
    show (4 : I) = angularIndex 2 from rfl]
  ring

lemma euclideanConnection_flat_pred {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {m : ℕ}
    (hf : ∀ i j : I, IsUFlatUpTo c.euclideanDomain (m + 1) (fun x => c.euclideanMetric g x i j))
    (a i j : I) : IsUFlatUpTo c.euclideanDomain m (fun x => christoffel5 (c.euclideanMetric g) x a i j) := by
  have hO := c.euclideanDomain_open
  have hi := isUFlatUpTo_matrix_inv_entry hO (fun _ hx => c.euclideanMetric_det_ne_zero hg hx) hf
  have hd (k a b : I) : IsUFlatUpTo c.euclideanDomain m
      (pderiv5 k (fun x => c.euclideanMetric g x a b)) := by
    by_cases h : k = 1
    · subst k; exact (hf a b).pderiv_one hO
    · exact ((hf a b).pderiv_tangential hO h).mono_nat (Nat.le_succ _)
  unfold christoffel5 Coordinate.christoffel
  exact (IsUFlatUpTo.sum Finset.univ hO fun b _ =>
    ((hi a b).mono_nat (Nat.le_succ _)).mul hO
      (((hd i j b).add hO (hd j i b)).sub hO (hd b i j))).const_mul hO (1 / 2 : ℝ)

/-- The radial-null mixed metric field gains the next transverse
generator-jet order by the actual `Ric_{1,A}=0` equation. -/
theorem euclideanMetric_upgrade_mixed {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {m : ℕ}
    (hf : ∀ i j : I, IsUFlatUpTo c.euclideanDomain (m + 1) (fun x => c.euclideanMetric g x i j))
    (b : Fin 3) :
    IsUFlatUpTo c.euclideanDomain (m + 2) (fun x => c.euclideanMetric g x 0 (angularIndex b)) ∧
    IsUFlatUpTo c.euclideanDomain (m + 2) (fun x => c.euclideanMetric g x (angularIndex b) 0) := by
  let V := c.euclideanDomain
  let G := c.euclideanMetric g
  let B := angularIndex b
  have hO := c.euclideanDomain_open
  have hi := isUFlatUpTo_matrix_inv_entry hO (fun _ hx => c.euclideanMetric_det_ne_zero hg hx) hf
  have hΓ := c.euclideanConnection_flat_pred hg hf
  have hB : B ≠ 1 := angularIndex_ne_radial b
  let R := fun x : Vec5 =>
    (pderiv5 0 (fun y => christoffel5 G y 0 B 1) x +
      ∑ a : Fin 3, pderiv5 (angularIndex a) (fun y => christoffel5 G y (angularIndex a) B 1) x) -
    (∑ a : I, pderiv5 B (fun y => christoffel5 G y a a 1) x) +
    ∑ a : I, ∑ d : I, (christoffel5 G x a a d * christoffel5 G x d B 1 -
      christoffel5 G x a B d * christoffel5 G x d a 1)
  have hR : IsUFlatUpTo V m R :=
    ((((hΓ 0 B 1).pderiv_tangential hO (by decide)).add hO
      (IsUFlatUpTo.sum Finset.univ hO fun a _ =>
        (hΓ (angularIndex a) B 1).pderiv_tangential hO (angularIndex_ne_radial a))).sub hO
      (IsUFlatUpTo.sum Finset.univ hO fun a _ => (hΓ a a 1).pderiv_tangential hO hB)).add hO
      (IsUFlatUpTo.sum Finset.univ hO fun a _ => IsUFlatUpTo.sum Finset.univ hO fun d _ =>
        ((hΓ a a d).mul hO (hΓ d B 1)).sub hO ((hΓ a B d).mul hO (hΓ d a 1)))
  have hdΓ : IsUFlatUpTo V m (pderiv5 1 (fun x => christoffel5 G x 1 B 1)) := by
    refine (hR.neg hO).congr_on hO fun x hx => ?_
    have h := c.euclideanMetric_vacuum hg hx 1 B
    unfold ricci5 Coordinate.ricci riemann5 Coordinate.riemann at h
    rw [Fin.sum_univ_five] at h
    dsimp only [R, G]
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, show angularIndex 0 = (2 : I) from rfl,
      show angularIndex 1 = (3 : I) from rfl, show angularIndex 2 = (4 : I) from rfl] at h ⊢
    linarith
  let F := fun x : Vec5 => (1 / 2 : ℝ) * ∑ a : Fin 3,
    (G x)⁻¹ 1 (angularIndex a) * pderiv5 1 (fun y => G y B (angularIndex a)) x
  have hF : IsUFlatUpTo V (m + 1) F :=
    (IsUFlatUpTo.sum Finset.univ hO fun a _ =>
      (hi 1 (angularIndex a)).mul_of_flat_succ_and_zero_hor hO
        (fun x hx h0 => c.euclideanMetric_inverse_radial_angular_zero hg hx h0 a)
        ((hf B (angularIndex a)).pderiv_one hO)).const_mul hO (1 / 2 : ℝ)
  have hdd : IsUFlatUpTo V m (pderiv5 1 (pderiv5 1 (fun x => G x B 0))) := by
    refine ((hdΓ.sub hO (hF.pderiv_one hO)).const_mul hO 2).congr_on hO fun x hx => ?_
    have he : (fun y => christoffel5 G y 1 B 1) =ᶠ[𝓝 x]
        fun y => (1 / 2 : ℝ) * pderiv5 1 (fun z => G z B 0) y + F y := by
      filter_upwards [hO.mem_nhds hx] with y hy
      exact c.euclideanConnection_radial_upper_radial hg hy B
    have h1 := (contDiffOn_pderiv5_of_isOpen hO (hf B 0).1 1).contDiffAt (hO.mem_nhds hx)
    have h2 : DifferentiableAt ℝ (fun y => (1 / 2 : ℝ) * pderiv5 1 (fun z => G z B 0) y) x :=
      (contDiffAt_const.mul h1).differentiableAt (by simp)
    have h3 := (hF.1.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have he' := pderiv5_congr_nhds he 1
    rw [pderiv5_add h2 h3 1, pderiv5_const_mul (1 / 2 : ℝ) (h1.differentiableAt (by simp)) 1] at he'
    linarith
  have hup := upgrade_of_pderiv1_sq_flat5 hO (hf B 0) hdd
  exact ⟨hup.congr_on hO (fun x hx =>
    congrFun (congrFun (c.euclideanMetric_symmetric hg hx) 0) B), hup⟩

lemma euclideanGeneratorTrace_eq_angular {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : Vec5} (hx : x ∈ c.euclideanDomain) :
    (∑ i : I, christoffel5 (c.euclideanMetric g) x i i 0) =
      (1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
        (c.euclideanMetric g x)⁻¹ (angularIndex a) (angularIndex b) *
          pderiv5 0 (fun y => c.euclideanMetric g y (angularIndex a) (angularIndex b)) x := by
  have hi (a b : Fin 3) :
      (c.euclideanMetric g x)⁻¹ (angularIndex a) (angularIndex b) =
        (c.angularMetric g (euclideanCoordinates5 x))⁻¹ a b := by
    change (c.metric g (euclideanCoordinates5 x))⁻¹ (angularIndex a) (angularIndex b) = _
    rw [c.metric_inverse_eq_GNI hg hx]
    fin_cases a <;> fin_cases b <;> rfl
  simp_rw [c.euclideanConnection_eq hg hx, hi, c.euclideanMetric_partial hg hx]
  exact c.expansion_angular_trace hg hx

/-- The mixed null vacuum equation upgrades the lapse after the
mixed angular fields have gained the next transverse order. -/
theorem euclideanMetric_upgrade_lapse {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {m : ℕ}
    (hf : ∀ i j : I, IsUFlatUpTo c.euclideanDomain (m + 1) (fun x => c.euclideanMetric g x i j))
    (hmix : ∀ b : Fin 3,
      IsUFlatUpTo c.euclideanDomain (m + 2) (fun x => c.euclideanMetric g x 0 (angularIndex b))) :
    IsUFlatUpTo c.euclideanDomain (m + 2) (fun x => c.euclideanMetric g x 0 0) := by
  let V := c.euclideanDomain
  let G := c.euclideanMetric g
  have hO := c.euclideanDomain_open
  have hi := isUFlatUpTo_matrix_inv_entry hO (fun _ hx => c.euclideanMetric_det_ne_zero hg hx) hf
  have hΓ := c.euclideanConnection_flat_pred hg hf
  let T := fun x : Vec5 => ∑ i : I, christoffel5 G x i i 0
  have hT : IsUFlatUpTo V (m + 1) T := by
    have hs : IsUFlatUpTo V (m + 1) (fun x => ∑ a : Fin 3, ∑ b : Fin 3,
        (G x)⁻¹ (angularIndex a) (angularIndex b) *
          pderiv5 0 (fun y => G y (angularIndex a) (angularIndex b)) x) :=
      IsUFlatUpTo.sum Finset.univ hO fun a _ => IsUFlatUpTo.sum Finset.univ hO fun b _ =>
        (hi (angularIndex a) (angularIndex b)).mul hO
          ((hf (angularIndex a) (angularIndex b)).pderiv_tangential hO (by decide : (0 : I) ≠ 1))
    exact (hs.const_mul hO (1 / 2 : ℝ)).congr_on hO fun x hx =>
      (c.euclideanGeneratorTrace_eq_angular hg hx).symm
  let R := fun x : Vec5 =>
    (pderiv5 0 (fun y => christoffel5 G y 0 1 0) x +
      ∑ a : Fin 3, pderiv5 (angularIndex a) (fun y => christoffel5 G y (angularIndex a) 1 0) x) -
      pderiv5 1 T x +
    ∑ a : I, ∑ d : I, (christoffel5 G x a a d * christoffel5 G x d 1 0 -
      christoffel5 G x a 1 d * christoffel5 G x d a 0)
  have hR : IsUFlatUpTo V m R :=
    ((((hΓ 0 1 0).pderiv_tangential hO (by decide)).add hO
      (IsUFlatUpTo.sum Finset.univ hO fun a _ =>
        (hΓ (angularIndex a) 1 0).pderiv_tangential hO (angularIndex_ne_radial a))).sub hO
      (hT.pderiv_one hO)).add hO
      (IsUFlatUpTo.sum Finset.univ hO fun a _ => IsUFlatUpTo.sum Finset.univ hO fun d _ =>
        ((hΓ a a d).mul hO (hΓ d 1 0)).sub hO ((hΓ a 1 d).mul hO (hΓ d a 0)))
  have hdΓ : IsUFlatUpTo V m (pderiv5 1 (fun x => christoffel5 G x 1 1 0)) := by
    refine (hR.neg hO).congr_on hO fun x hx => ?_
    have h := c.euclideanMetric_vacuum hg hx 0 1
    have hdT : pderiv5 1 T x = ∑ a : I, pderiv5 1 (fun y => christoffel5 G y a a 0) x :=
      pderiv5_sum Finset.univ (fun a _ => ((hΓ a a 0).1.contDiffAt
        (hO.mem_nhds hx)).differentiableAt (by simp)) 1
    unfold ricci5 Coordinate.ricci riemann5 Coordinate.riemann at h
    rw [Fin.sum_univ_five] at h
    dsimp only [R]
    rw [hdT]
    dsimp only [G]
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, show angularIndex 0 = (2 : I) from rfl,
      show angularIndex 1 = (3 : I) from rfl, show angularIndex 2 = (4 : I) from rfl] at h ⊢
    linarith
  let F := fun x : Vec5 => (1 / 2 : ℝ) * ∑ a : Fin 3,
    (G x)⁻¹ 1 (angularIndex a) * pderiv5 1 (fun y => G y 0 (angularIndex a)) x
  have hF : IsUFlatUpTo V (m + 1) F :=
    (IsUFlatUpTo.sum Finset.univ hO fun a _ =>
      (hi 1 (angularIndex a)).mul hO ((hmix a).pderiv_one hO)).const_mul hO (1 / 2 : ℝ)
  have hdd : IsUFlatUpTo V m (pderiv5 1 (pderiv5 1 (fun x => G x 0 0))) := by
    refine ((hdΓ.sub hO (hF.pderiv_one hO)).const_mul hO 2).congr_on hO fun x hx => ?_
    have he : (fun y => christoffel5 G y 1 1 0) =ᶠ[𝓝 x]
        fun y => (1 / 2 : ℝ) * pderiv5 1 (fun z => G z 0 0) y + F y := by
      filter_upwards [hO.mem_nhds hx] with y hy
      have hs := Coordinate.christoffel_symm TruthMines.Results.FiveDimDegenerateHawkingRigidity.basisVec5
        hO (fun _ hw => c.euclideanMetric_symmetric hg hw) hy 1 1 0
      exact hs.trans (c.euclideanConnection_radial_upper_radial hg hy 0)
    have h1 := (contDiffOn_pderiv5_of_isOpen hO (hf 0 0).1 1).contDiffAt (hO.mem_nhds hx)
    have h2 : DifferentiableAt ℝ (fun y => (1 / 2 : ℝ) * pderiv5 1 (fun z => G z 0 0) y) x :=
      (contDiffAt_const.mul h1).differentiableAt (by simp)
    have h3 := (hF.1.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have he' := pderiv5_congr_nhds he 1
    rw [pderiv5_add h2 h3 1, pderiv5_const_mul (1 / 2 : ℝ) (h1.differentiableAt (by simp)) 1] at he'
    linarith
  exact upgrade_of_pderiv1_sq_flat5 hO (hf 0 0) hdd

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
