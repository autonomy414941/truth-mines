/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2QuaternionCoordinates
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Tactic

/-!
# The unit-quaternion group and SU(2)

The existing SU(2) sphere coordinates are conjugated to the Hamilton
multiplication convention. The resulting multiplicative parametrization
identifies SU(2) homeomorphically with the unit sphere in real dimension four.
See Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Chapter 1, Exercise 5 and Proposition 1.15.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Geometry.QuaternionRotation

open TruthMines.Core.MeasureTheory.GaugeTheory
open Matrix Set Filter Topology
open scoped Matrix

/-- Matrix representation of Hamilton quaternions in the standard conjugated
SU(2) coordinate convention. -/
noncomputable def qToMat (q : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  quatMat (qconj q).ofLp

/-- The unit quaternion of a special unitary matrix in Hamilton multiplication order. -/
noncomputable def qOfSU2 (u : SUN 2) : EuclideanSpace ℝ (Fin 4) :=
  qconj (quatVecOfSU2 u)

theorem qToMat_formula (q : EuclideanSpace ℝ (Fin 4)) :
    qToMat q = !![(q 0 : ℂ) - Complex.I * (q 3 : ℂ), -(q 2 : ℂ) - Complex.I * (q 1 : ℂ);
      (q 2 : ℂ) - Complex.I * (q 1 : ℂ), (q 0 : ℂ) + Complex.I * (q 3 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qToMat, quatMat, qconj] <;> ring

theorem qOfSU2_formula (u : SUN 2) :
    qOfSU2 u = mk4 (u.1 0 0).re (-(u.1 0 1).im) (-(u.1 0 1).re) (-(u.1 0 0).im) := rfl

theorem qconj_involutive (q : EuclideanSpace ℝ (Fin 4)) :
    qconj (qconj q) = q := by
  exact eq_of_coords4 rfl (neg_neg _) (neg_neg _) (neg_neg _)

theorem qconj_qmul (p q : EuclideanSpace ℝ (Fin 4)) :
    qconj (qmul p q) = qmul (qconj q) (qconj p) := by
  refine eq_of_coords4 ?_ ?_ ?_ ?_ <;> simp [qconj, qmul] <;> ring

theorem continuous_qconj : Continuous qconj := by
  change Continuous (fun q : EuclideanSpace ℝ (Fin 4) =>
    WithLp.toLp 2 ![q 0, -q 1, -q 2, -q 3])
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1).neg
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2).neg
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3).neg

theorem qToMat_mem_sun2 {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1) :
    qToMat q ∈ SUN 2 := by
  apply quatMat_mem_SUN_of_normSq_eq_one
  rw [quatNormSq_eq, ← norm_sq_eq_four (qconj q), qconj_norm, hq, one_pow]

/-- A unit Hamilton quaternion interpreted as a native special unitary matrix. -/
noncomputable def qToSU2 (q : EuclideanSpace ℝ (Fin 4)) (hq : ‖q‖ = 1) : SUN 2 :=
  ⟨qToMat q, qToMat_mem_sun2 hq⟩

theorem qToMat_qOfSU2 (u : SUN 2) : qToMat (qOfSU2 u) = u.1 := by
  rw [qToMat, qOfSU2, qconj_involutive]
  exact quatMat_quatOfMat_su2 u

theorem norm_qOfSU2 (u : SUN 2) : ‖qOfSU2 u‖ = 1 := by
  rw [qOfSU2, qconj_norm, norm_quatVecOfSU2]

theorem qToMat_qmul (p q : EuclideanSpace ℝ (Fin 4)) :
    qToMat p * qToMat q = qToMat (qmul p q) := by
  simp only [qToMat, qconj_qmul, quatMat_qmul_swap]

theorem qOfSU2_qToSU2 (q : EuclideanSpace ℝ (Fin 4)) (hq : ‖q‖ = 1) :
    qOfSU2 (qToSU2 q hq) = q := by
  refine eq_of_coords4 ?_ ?_ ?_ ?_ <;> simp [qOfSU2_formula, qToSU2, qToMat_formula]

theorem qToSU2_qOfSU2 (u : SUN 2) : qToSU2 (qOfSU2 u) (norm_qOfSU2 u) = u :=
  Subtype.ext (qToMat_qOfSU2 u)

theorem qToSU2_mul {p q : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    qToSU2 p hp * qToSU2 q hq = qToSU2 (qmul p q) (by rw [qmul_norm, hp, hq, mul_one]) :=
  Subtype.ext (qToMat_qmul p q)

theorem qToSU2_inv {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1) :
    (qToSU2 p hp)⁻¹ = qToSU2 (qconj p) (by rw [qconj_norm, hp]) := by
  have hsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by rw [← norm_sq_eq_four, hp]; norm_num
  refine inv_eq_of_mul_eq_one_right ((qToSU2_mul hp _).trans (Subtype.ext ?_))
  have h1 : qmul p (qconj p) = mk4 1 0 0 0 := eq_of_coords4 (by simp [qmul, qconj]; linear_combination hsq)
    (by simp [qmul, qconj]; ring) (by simp [qmul, qconj]; ring) (by simp [qmul, qconj]; ring)
  change qToMat (qmul p (qconj p)) = 1; rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> simp [qToMat_formula]


theorem qOfSU2_mul (u w : SUN 2) :
    qOfSU2 (u * w) = qmul (qOfSU2 u) (qOfSU2 w) := by
  calc
    qOfSU2 (u * w) =
        qOfSU2 (qToSU2 (qOfSU2 u) (norm_qOfSU2 u) *
          qToSU2 (qOfSU2 w) (norm_qOfSU2 w)) := by
      rw [qToSU2_qOfSU2, qToSU2_qOfSU2]
    _ = qmul (qOfSU2 u) (qOfSU2 w) := by rw [qToSU2_mul, qOfSU2_qToSU2]

theorem continuous_qOfSU2 : Continuous qOfSU2 :=
  continuous_qconj.comp (continuous_subtype_val.comp continuous_su2SphereCoordinate)

theorem continuous_qToMat : Continuous qToMat :=
  continuous_quatMat.comp ((PiLp.continuous_ofLp 2 _).comp continuous_qconj)

/-- The actual quaternionic homeomorphism between SU(2) and the unit
three-sphere. -/
noncomputable def su2HomeomorphSphere :
    SUN 2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun u := ⟨qOfSU2 u, by simp [norm_qOfSU2]⟩
  invFun q := qToSU2 q.1 (by simpa only [Metric.mem_sphere, dist_zero_right] using q.2)
  left_inv := qToSU2_qOfSU2
  right_inv q := Subtype.ext (qOfSU2_qToSU2 _ _)
  continuous_toFun := continuous_qOfSU2.subtype_mk (fun u => by simp [norm_qOfSU2])
  continuous_invFun := (continuous_qToMat.comp continuous_subtype_val).subtype_mk
    (fun q => qToMat_mem_sun2 (by simp))

theorem sun2_pathConnected : PathConnectedSpace (SUN 2) := by
  have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere h 0 zero_le_one)
  exact su2HomeomorphSphere.symm.pathConnectedSpace

theorem sun2_connected : ConnectedSpace (SUN 2) := by
  let := sun2_pathConnected
  infer_instance

private noncomputable def vOfQ (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) := mk3 (q 1) (q 2) (q 3)

theorem norm_mk4_one {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) : ‖mk4 a b c d‖ = 1 := by
  have h2 : ‖mk4 a b c d‖ ^ 2 = 1 := by rw [norm_sq_eq_four]; simpa using h
  nlinarith [norm_nonneg (mk4 a b c d)]

private lemma qmul_conj_eq {p q : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1) :
    qmul (qmul p q) (qconj p) = mk4 (q 0) (quatRotMap p (vOfQ q) 0) (quatRotMap p (vOfQ q) 1) (quatRotMap p (vOfQ q) 2) := by
  have hp2 : ‖p‖ ^ 2 = 1 := by rw [hp, one_pow]
  have hsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by rw [← norm_sq_eq_four]; exact hp2
  refine eq_of_coords4 ?_ ?_ ?_ ?_ <;> simp only [qmul, qconj, quatRotMap, vOfQ, hp2, div_one, mk4_0, mk4_1, mk4_2, mk4_3, mk3_0, mk3_1, mk3_2]
  · linear_combination q 0 * hsq
  · ring
  · ring
  · ring

/-- Conjugation by a unit Hamilton quaternion on the imaginary three-space. -/
theorem qmul_conj_pure {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    qmul (qmul p (mk4 0 (v 0) (v 1) (v 2))) (qconj p) =
      mk4 0 (quatRotMap p v 0) (quatRotMap p v 1) (quatRotMap p v 2) := by
  have hv : mk3 (v 0) (v 1) (v 2) = v := eq_of_coords3 rfl rfl rfl
  simpa [vOfQ, hv] using qmul_conj_eq (q := mk4 0 (v 0) (v 1) (v 2)) hp

theorem sun2_conj_of_re_eq {u w : SUN 2} (hre : (u.1 0 0).re = (w.1 0 0).re) : ∃ g : SUN 2, g * u * g⁻¹ = w := by
  have hsu : (qOfSU2 u) 0 ^ 2 + ‖vOfQ (qOfSU2 u)‖ ^ 2 = 1 := by
    rw [norm_sq_eq_three]; have h := norm_sq_eq_four (qOfSU2 u); rw [norm_qOfSU2, one_pow] at h; dsimp [vOfQ]; linarith
  have hsw : (qOfSU2 w) 0 ^ 2 + ‖vOfQ (qOfSU2 w)‖ ^ 2 = 1 := by
    rw [norm_sq_eq_three]; have h := norm_sq_eq_four (qOfSU2 w); rw [norm_qOfSU2, one_pow] at h; dsimp [vOfQ]; linarith
  have hc : (qOfSU2 u) 0 = (qOfSU2 w) 0 := hre
  have hr2 : ‖vOfQ (qOfSU2 u)‖ ^ 2 = ‖vOfQ (qOfSU2 w)‖ ^ 2 := by rw [← hc] at hsw; linarith
  have hr : ‖vOfQ (qOfSU2 u)‖ = ‖vOfQ (qOfSU2 w)‖ := by nlinarith [norm_nonneg (vOfQ (qOfSU2 u)), norm_nonneg (vOfQ (qOfSU2 w))]
  by_cases h0 : ‖vOfQ (qOfSU2 u)‖ = 0
  · refine ⟨1, ?_⟩; simp only [one_mul, inv_one, mul_one]
    have hu0 : vOfQ (qOfSU2 u) = 0 := norm_eq_zero.mp h0; have hw0 : vOfQ (qOfSU2 w) = 0 := norm_eq_zero.mp (hr ▸ h0)
    have hq : qOfSU2 u = qOfSU2 w := eq_of_coords4 hc (by simpa [vOfQ] using congrArg (· 0) (hu0.trans hw0.symm))
      (by simpa [vOfQ] using congrArg (· 1) (hu0.trans hw0.symm)) (by simpa [vOfQ] using congrArg (· 2) (hu0.trans hw0.symm))
    exact Subtype.ext (by rw [← qToMat_qOfSU2 u, ← qToMat_qOfSU2 w, hq])
  · set r := ‖vOfQ (qOfSU2 u)‖
    obtain ⟨p₁, hp₁, he₁⟩ := exists_unitQuat_rot_e3 (r⁻¹ • vOfQ (qOfSU2 u)) (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ h0])
    obtain ⟨p₂, hp₂, he₂⟩ := exists_unitQuat_rot_e3 (r⁻¹ • vOfQ (qOfSU2 w)) (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), ← hr, inv_mul_cancel₀ h0])
    have hp12 : ‖qmul p₂ (qconj p₁)‖ = 1 := by rw [qmul_norm, qconj_norm, hp₂, hp₁, mul_one]
    let g : SUN 2 := qToSU2 (qmul p₂ (qconj p₁)) hp12
    have hp1_ne : p₁ ≠ 0 := by intro h; simp [h] at hp₁
    have hp1c_ne : qconj p₁ ≠ 0 := by intro h; have := qconj_norm p₁; rw [h, norm_zero, hp₁] at this; norm_num at this
    have hp2_ne : p₂ ≠ 0 := by intro h; simp [h] at hp₂
    have hsmul (q : EuclideanSpace ℝ (Fin 4)) (hq : q ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) : quatRotMap q (r • v) = r • quatRotMap q v :=
      (quatRotLinearIsometry q hq).map_smul r v
    have hrot : quatRotMap (qmul p₂ (qconj p₁)) (vOfQ (qOfSU2 u)) = vOfQ (qOfSU2 w) := by
      rw [quatRotMap_mul hp2_ne hp1c_ne, show vOfQ (qOfSU2 u) = r • quatRotMap p₁ e3 by rw [he₁, smul_smul, mul_inv_cancel₀ h0, one_smul],
        hsmul _ hp1c_ne, quatRotMap_qconj_cancel hp1_ne, hsmul _ hp2_ne, he₂, smul_smul, mul_inv_cancel₀ h0, one_smul]
    refine ⟨g, Subtype.ext ?_⟩
    have hmul_eq : (g * u * g⁻¹).1 = qToMat (qmul (qmul (qmul p₂ (qconj p₁)) (qOfSU2 u)) (qconj (qmul p₂ (qconj p₁)))) := by
      change g.1 * u.1 * (g⁻¹ : SUN 2).1 = _
      rw [show g⁻¹ = qToSU2 (qconj (qmul p₂ (qconj p₁))) (by rw [qconj_norm, hp12]) from qToSU2_inv hp12, ← qToMat_qOfSU2 u]
      change qToMat (qmul p₂ (qconj p₁)) * qToMat (qOfSU2 u) * qToMat (qconj (qmul p₂ (qconj p₁))) = _
      rw [qToMat_qmul, qToMat_qmul]
    rw [hmul_eq, qmul_conj_eq hp12, ← qToMat_qOfSU2 w]; congr 1; rw [hrot, hc]; exact eq_of_coords4 rfl rfl rfl rfl


theorem sun2_noncommutative : ∃ g h : SUN 2, g * h ≠ h * g := by
  refine ⟨qToSU2 (mk4 0 1 0 0) (norm_mk4_one (by norm_num)), qToSU2 (mk4 0 0 1 0) (norm_mk4_one (by norm_num)), fun heq => ?_⟩
  have h00 := congrArg (fun m : SUN 2 => (m.1 0 0).im) heq
  rw [qToSU2_mul, qToSU2_mul] at h00; simp [qToSU2, qToMat_formula, qmul] at h00; linarith

/-- A normal subgroup of SU(2) either is the whole group or is contained
in the two scalar unit matrices. The proof uses conjugacy classes and connectedness,
not a closedness premise. -/
theorem sun2_normal_eq_top_or_subset (H : Subgroup (SUN 2)) (hNorm : H.Normal) :
    H = ⊤ ∨ (H : Set (SUN 2)) ⊆ {su2NegOne, 1} := by
  let := sun2_connected
  by_cases hall : ∀ u ∈ H, ‖vOfQ (qOfSU2 u)‖ = 0
  · right; intro u hu
    have hv0 : vOfQ (qOfSU2 u) = 0 := norm_eq_zero.mp (hall u hu)
    have h10 : (qOfSU2 u) 1 = 0 := congrArg (· 0) hv0
    have h20 : (qOfSU2 u) 2 = 0 := congrArg (· 1) hv0
    have h30 : (qOfSU2 u) 3 = 0 := congrArg (· 2) hv0
    have hc2 : (qOfSU2 u) 0 ^ 2 = 1 := by
      have h1 := norm_sq_eq_four (qOfSU2 u); rw [norm_qOfSU2, one_pow, h10, h20, h30] at h1; linarith
    rcases sq_eq_one_iff.mp hc2 with hc1 | hcm1
    · right; apply Subtype.ext; rw [← qToMat_qOfSU2 u, show qOfSU2 u = mk4 1 0 0 0 from eq_of_coords4 hc1 h10 h20 h30]
      ext i j; fin_cases i <;> fin_cases j <;> simp [qToMat_formula]
    · left; apply Subtype.ext; rw [← qToMat_qOfSU2 u, show qOfSU2 u = mk4 (-1) 0 0 0 from eq_of_coords4 hcm1 h10 h20 h30]
      ext i j; fin_cases i <;> fin_cases j <;> simp [qToMat_formula, su2NegOne]
  · left; push Not at hall; obtain ⟨u, huH, hr_ne⟩ := hall
    set c := (u.1 0 0).re; set r := ‖vOfQ (qOfSU2 u)‖
    have hcr : c ^ 2 + r ^ 2 = 1 := by
      change (qOfSU2 u) 0 ^ 2 + ‖vOfQ (qOfSU2 u)‖ ^ 2 = 1
      rw [norm_sq_eq_three]
      have h := norm_sq_eq_four (qOfSU2 u)
      rw [norm_qOfSU2, one_pow] at h
      simpa [vOfQ, add_assoc] using h.symm
    have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr_ne)
    let u₀ : SUN 2 := qToSU2 (mk4 c 0 0 r) (norm_mk4_one (by simpa using hcr))
    obtain ⟨g₀, hg₀⟩ := sun2_conj_of_re_eq (u := u) (w := u₀) (by simp [u₀, qToSU2, qToMat_formula, c])
    have hu₀H : u₀ ∈ H := hg₀ ▸ hNorm.conj_mem u huH g₀
    let gi : SUN 2 := qToSU2 (mk4 0 1 0 0) (norm_mk4_one (by norm_num))
    let ψ : SUN 2 → ℝ := fun g => (((g * u₀ * g⁻¹ * u₀⁻¹ : SUN 2).1 0 0).re)
    have hψ_cont : Continuous ψ := Complex.continuous_re.comp
      ((continuous_subtype_val.comp (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const)).matrix_elem 0 0)
    have hψ1 : ψ 1 = 1 := by
      have h1 : (1 : SUN 2) * u₀ * (1 : SUN 2)⁻¹ * u₀⁻¹ = 1 := by group
      show (((1 * u₀ * (1 : SUN 2)⁻¹ * u₀⁻¹ : SUN 2).1 0 0).re) = 1; rw [h1]; rfl
    have hψgi : ψ gi = 2 * c ^ 2 - 1 := by
      have hprod : gi * u₀ * gi⁻¹ * u₀⁻¹ =
          qToSU2 (qmul (qmul (qmul (mk4 0 1 0 0) (mk4 c 0 0 r)) (qconj (mk4 0 1 0 0))) (qconj (mk4 c 0 0 r)))
            (by rw [qmul_norm, qmul_norm, qmul_norm, qconj_norm, qconj_norm, norm_mk4_one (by norm_num), norm_mk4_one (by simpa using hcr)]; norm_num) := by
        dsimp [gi, u₀]; rw [qToSU2_inv, qToSU2_inv, qToSU2_mul, qToSU2_mul, qToSU2_mul]
      show (((gi * u₀ * gi⁻¹ * u₀⁻¹ : SUN 2).1 0 0).re) = _; rw [hprod]; simp [qToSU2, qToMat_formula, qmul, qconj]; linarith
    have hIcc : Set.Icc (2 * c ^ 2 - 1) 1 ⊆ ψ '' Set.univ :=
      (isPreconnected_univ.image ψ hψ_cont.continuousOn).Icc_subset ⟨gi, Set.mem_univ _, hψgi⟩ ⟨1, Set.mem_univ _, hψ1⟩
    let Uopen : Set (SUN 2) := {x | 2 * c ^ 2 - 1 < (x.1 0 0).re}
    have hUopen : IsOpen Uopen := isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 0 0))
    have h1U : (1 : SUN 2) ∈ Uopen := by change 2 * c ^ 2 - 1 < 1; nlinarith [hr_pos]
    have hUH : Uopen ⊆ (H : Set (SUN 2)) := fun x hx => by
      have hx1 : (x.1 0 0).re ≤ 1 := by
        have h1 := norm_sq_eq_four (qOfSU2 x); rw [norm_qOfSU2, one_pow] at h1
        simp only [qOfSU2_formula, mk4_0, mk4_1, mk4_2, mk4_3] at h1; nlinarith [sq_nonneg (x.1 0 1).im, sq_nonneg (x.1 0 1).re, sq_nonneg (x.1 0 0).im]
      obtain ⟨g, _, hgψ⟩ := hIcc ⟨le_of_lt hx, hx1⟩
      obtain ⟨k, hk⟩ := sun2_conj_of_re_eq (u := g * u₀ * g⁻¹ * u₀⁻¹) (w := x) hgψ
      exact hk ▸ hNorm.conj_mem _ (H.mul_mem (hNorm.conj_mem u₀ hu₀H g) (H.inv_mem hu₀H)) k
    have hOpenH : IsOpen (H : Set (SUN 2)) := H.isOpen_of_mem_nhds (g := 1) (hUopen.mem_nhds h1U |> Filter.mem_of_superset <| hUH)
    exact SetLike.ext' ((isClopen_iff.mp ⟨H.isClosed_of_isOpen hOpenH, hOpenH⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨1, H.one_mem⟩))


end TruthMines.Core.Geometry.QuaternionRotation
end
