module

public import TruthMines.Results.KillingScreenRigidity.Alternating
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.DegenerateErgoregionKillingExtension (twistOneForm4 twistDualVec4)

namespace TruthMines.Results.KillingScreenRigidity

/-! # The Killing norm and the vacuum twist -/

def flat (g : Sym2Field4) (T : VecField4) (p : Vec4) : Vec4 :=
  lower (g p) (T p)

def twist (g : Sym2Field4) (T : VecField4) (p : Vec4) : Vec4 :=
  twistOneForm4 g T p

def density (g : Sym2Field4) (p : Vec4) := √(-(g p).det)

def jacobian (a : VecField4) (p : Vec4) : Mat :=
  Matrix.of fun i j => pderiv4 i (fun q => a q j) p

theorem expand_deriv (f : Vec4 → ℝ) (p V : Vec4) :
    fderiv ℝ f p V = ∑ i, V i * pderiv4 i f p := by
  have h : ∑ i, V i • basisVec4 i = V := by
    ext j
    simp [Finset.sum_apply, basisVec4]
  conv_lhs => rw [h.symm]
  simp only [map_sum, map_smul, smul_eq_mul, pderiv4]

theorem norm_eq (T : VecField4) (g : Sym2Field4) :
    killingNorm4 T g = fun p => ∑ i, T p i * flat g T p i :=
  funext fun p => (eval_lower (g p) (T p) (T p)).symm

structure Data (g : Sym2Field4) (T : VecField4) (U : Set Vec4) : Prop where
  vacuum : SatisfiesEinsteinVacuum4 g U
  killing : IsKillingField4 T g U

namespace Data

variable {g : Sym2Field4} {T : VecField4} {U : Set Vec4} {p : Vec4}
variable (h : Data g T U)
include h

theorem vac : TruthMines.DegenerateErgoregionKillingExtension.SatisfiesEinsteinVacuum4 g U :=
  ⟨⟨h.vacuum.open_domain, h.vacuum.smooth, fun x hx =>
    ⟨(h.vacuum.lorentzian x hx).symm, (h.vacuum.lorentzian x hx).det_neg,
      (h.vacuum.lorentzian x hx).timelike_split⟩⟩, h.vacuum.ricci_zero⟩

theorem kill : TruthMines.DegenerateErgoregionKillingExtension.IsKillingField4 T g U :=
  ⟨h.killing.smooth, h.killing.killing⟩

theorem sym (hp : p ∈ U) : (g p).IsSymm :=
  (h.vacuum.lorentzian p hp).symm

theorem metric (hp : p ∈ U) (i j : Idx) :
    ContDiffAt ℝ ∞ (fun x => g x i j) p :=
  (h.vacuum.smooth i j).contDiffAt (h.vacuum.open_domain.mem_nhds hp)

theorem field (hp : p ∈ U) (i : Idx) : ContDiffAt ℝ ∞ (fun x => T x i) p :=
  (h.killing.smooth i).contDiffAt (h.vacuum.open_domain.mem_nhds hp)

theorem smooth_flat (hp : p ∈ U) (i : Idx) :
    ContDiffAt ℝ ∞ (fun x => flat g T x i) p := by
  unfold flat lower
  exact ContDiffAt.sum fun j _ => (h.metric hp i j).mul (h.field hp j)

theorem smooth_twist (hp : p ∈ U) (i : Idx) :
    ContDiffAt ℝ ∞ (fun x => twist g T x i) p :=
  (TruthMines.DegenerateErgoregionKillingExtension.contDiffOn_twistOneForm4
    h.vac.toIsSmoothLorentzianMetric4 h.kill i).contDiffAt (h.vacuum.open_domain.mem_nhds hp)

theorem smooth_norm (hp : p ∈ U) : ContDiffAt ℝ ∞ (killingNorm4 T g) p := by
  rw [norm_eq]
  exact ContDiffAt.sum fun i _ => (h.field hp i).mul (h.smooth_flat hp i)

theorem smooth_jac (hp : p ∈ U) (i j : Idx) :
    ContDiffAt ℝ ∞ (fun x => jacobian (flat g T) x i j) p :=
  ((h.smooth_flat hp j).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem positive (hp : p ∈ U) : 0 < density g p :=
  Real.sqrt_pos.mpr (neg_pos.mpr (h.vacuum.lorentzian p hp).det_neg)

theorem smooth_density (hp : p ∈ U) : ContDiffAt ℝ ∞ (density g) p := by
  have hd : ContDiffAt ℝ ∞ (fun x => (g x).det) p :=
    TruthMines.DegenerateErgoregionKillingExtension.contDiffAt_matrix_det4 (h.metric hp)
  exact hd.neg.sqrt (neg_ne_zero.mpr (h.vacuum.lorentzian p hp).det_neg.ne)

theorem closed (hp : p ∈ U) (V W : Vec4) :
    wedge (jacobian (twist g T) p) V W = 0 := by
  have he : (jacobian (twist g T) p).IsSymm := by
    ext i j
    exact TruthMines.DegenerateErgoregionKillingExtension.pderiv4_twistOneForm4_comm_of_vacuum
      h.vac h.kill hp j i
  exact sub_eq_zero.mpr (sym_pair he V W)

private theorem curl_eq (hp : p ∈ U) (i j : Idx) :
    TruthMines.DegenerateErgoregionKillingExtension.covDerivCovec4 g T p i j - TruthMines.DegenerateErgoregionKillingExtension.covDerivCovec4 g T p j i =
      jacobian (flat g T) p i j - jacobian (flat g T) p j i := by
  have he := fun k => TruthMines.DegenerateErgoregionKillingExtension.christoffel4_symm_on
    (g := g) h.vacuum.open_domain (fun x hx => h.sym hx) hp k i j
  unfold TruthMines.DegenerateErgoregionKillingExtension.covDerivCovec4
  simp_rw [he]
  rw [sub_sub_sub_cancel_right]
  rfl

theorem twist_eq (hp : p ∈ U) (W : Vec4) :
    density g p * evaluate (twist g T p) W =
      -alt (lower (g p) W) (flat g T p) (jacobian (flat g T) p) := by
  let F : Mat := Matrix.of (TruthMines.DegenerateErgoregionKillingExtension.covDerivCovec4 g T p)
  have he : alt (lower (g p) W) (flat g T p) F =
      alt (lower (g p) W) (flat g T p) (jacobian (flat g T) p) := by
    rw [alt_eq, alt_eq]
    simp only [F, Matrix.of_apply, h.curl_eq hp]
  rw [← he]
  have hd : density g p * -(density g p)⁻¹ = -1 := by
    rw [mul_neg, mul_inv_cancel₀ (h.positive hp).ne']
  have hv : evaluate (twist g T p) W =
      -(density g p)⁻¹ * ∑ i, lower (g p) W i * twistDualVec4 g T p i := by
    unfold evaluate twist twistOneForm4 density lower
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(h.sym hp).apply i j]
    ring
  rw [hv, ← mul_assoc, hd, neg_one_mul]
  congr 1
  unfold alt twistDualVec4
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  change _ * (_ * flat g T p j * F k l) = _
  ring

private theorem diff_flat (hp : p ∈ U) (i j : Idx) :
    jacobian (flat g T) p i j = ∑ k,
      (pderiv4 i (fun q => g q j k) p * T p k +
        g p j k * pderiv4 i (fun q => T q k) p) := by
  let f := fun k (x : Vec4) => g x j k * T x k
  have hu := fun k => (h.metric hp j k).differentiableAt (by simp)
  have hv := fun k => (h.field hp k).differentiableAt (by simp)
  refine (TruthMines.DegenerateErgoregionKillingExtension.pderiv4_sum
    (f := f) Finset.univ (fun k _ => (hu k).mul (hv k)) i).trans ?_
  exact Finset.sum_congr rfl fun k _ =>
    TruthMines.DegenerateErgoregionKillingExtension.pderiv4_mul (hu k) (hv k) i

/-- The covector dual to the Killing field is invariant under its flow. -/
private theorem invariant_flat (hp : p ∈ U) (i : Idx) :
    (∑ j, T p j * jacobian (flat g T) p j i) +
    (∑ j, flat g T p j * pderiv4 i (fun q => T q j) p) = 0 := by
  have hk : (∑ j, T p j * lieDerivMetric4 T g p i j) = 0 := by
    simp [h.killing.killing p hp]
  rw [← hk]
  simp_rw [h.diff_flat hp]
  unfold flat lower lieDerivMetric4
  simp only [Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  rw [add_right_comm, Finset.sum_comm (f := fun j k =>
      T p j * (pderiv4 j (fun q => g q i k) p * T p k)),
    Finset.sum_comm (f := fun j k => g p j k * T p k * pderiv4 i (fun q => T q j) p)]
  congr 2
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem norm_partial (hp : p ∈ U) (i : Idx) :
    pderiv4 i (killingNorm4 T g) p =
      (∑ j, T p j * jacobian (flat g T) p i j) -
      (∑ j, T p j * jacobian (flat g T) p j i) := by
  let f := fun j (x : Vec4) => T x j * flat g T x j
  have hu := fun j => (h.field hp j).differentiableAt (by simp)
  have hv := fun j => (h.smooth_flat hp j).differentiableAt (by simp)
  rw [norm_eq]
  refine (TruthMines.DegenerateErgoregionKillingExtension.pderiv4_sum
    (f := f) Finset.univ (fun j _ => (hu j).mul (hv j)) i).trans ?_
  have he : ∀ j, TruthMines.DegenerateErgoregionKillingExtension.pderiv4 i (f j) p =
      flat g T p j * pderiv4 i (fun q => T q j) p +
      T p j * jacobian (flat g T) p i j := by
    intro j
    exact (TruthMines.DegenerateErgoregionKillingExtension.pderiv4_mul
      (hu j) (hv j) i).trans (by rw [mul_comm]; rfl)
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  linarith only [h.invariant_flat hp i]

theorem norm_deriv (hp : p ∈ U) (V : Vec4) :
    fderiv ℝ (killingNorm4 T g) p V = wedge (jacobian (flat g T) p) V (T p) := by
  rw [expand_deriv]
  simp_rw [h.norm_partial hp]
  unfold wedge bilinForm4
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Data

end TruthMines.Results.KillingScreenRigidity
end
