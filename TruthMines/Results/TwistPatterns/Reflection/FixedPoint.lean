-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Contraction.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.TraceSpace

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate NNReal

namespace TruthMines.Results.TwistPatterns.Reflection
namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

open Classical in
def Phi (hS : A.Small) (k : St ι) : St ι :=
  if hk : k ∈ A.Kset then A.phiOf hS (A.ball_of_mem hk) else 0

lemma Phi_apply (hS : A.Small) {k : St ι} (hk : k ∈ A.Kset) (x : (Idx ι × Bool) × ℝ) :
    A.Phi hS k x = A.phiFun (A.Dk true k) (A.Dk false k) x := by
  simp only [Phi, hk, ↓reduceDIte]
  rfl

lemma T_seg (hS : A.Small) {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) (t : ℝ) :
    ‖A.T Dp Dm i (pt A.P.θ t) - A.T Dp Dm i (pt (-A.P.θ) t)‖ ≤
      2 * A.P.θ * A.P.r * A.Γ.ℓ i t := by
  have hθ := A.P.θ_pos
  set g : ℝ → ℂ := fun s => A.T Dp Dm i (pt (-A.P.θ + s * (2 * A.P.θ)) t)
  have hO : IsOpen {z : ℂ | A.lo < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g
      (deriv (A.T Dp Dm i) (pt (-A.P.θ + s * (2 * A.P.θ)) t) * (2 * A.P.θ : ℝ)) (Icc 0 1) s := by
    intro s hs
    have hre : -A.P.θ ≤ -A.P.θ + s * (2 * A.P.θ) := by nlinarith [hs.1]
    have hmem : pt (-A.P.θ + s * (2 * A.P.θ)) t ∈ {z : ℂ | A.lo < z.re} := by
      show A.lo < (pt _ t).re
      rw [pt_re, A.lo_eq]
      have := A.rc_pos
      linarith
    have h1 : HasDerivAt (fun s : ℝ => pt (-A.P.θ + s * (2 * A.P.θ)) t) ((2 * A.P.θ : ℝ) : ℂ) s := by
      have : (fun s : ℝ => pt (-A.P.θ + s * (2 * A.P.θ)) t) =
          fun s : ℝ => ((s : ℂ) * ((2 * A.P.θ : ℝ) : ℂ) + pt (-A.P.θ) t) := by
        funext s; unfold pt; push_cast; ring
      rw [this]
      have := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const ((2 * A.P.θ : ℝ) : ℂ)).add_const
        (pt (-A.P.θ) t)
      simpa using this
    have h2 := (((A.T_differentiableOn hS h i).differentiableAt
      (hO.mem_nhds hmem)).hasDerivAt).comp s h1
    exact h2.hasDerivWithinAt
  have hb : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖deriv (A.T Dp Dm i) (pt (-A.P.θ + s * (2 * A.P.θ)) t) * (2 * A.P.θ : ℝ)‖ ≤
        2 * A.P.θ * A.P.r * A.Γ.ℓ i t := by
    intro s hs
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have := A.T_deriv_le hS h i (z := pt (-A.P.θ + s * (2 * A.P.θ)) t)
      (by rw [pt_re]; nlinarith [hs.1])
    rw [pt_im] at this
    nlinarith [norm_nonneg (deriv (A.T Dp Dm i) (pt (-A.P.θ + s * (2 * A.P.θ)) t))]
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  simp only [g, one_mul, zero_mul, add_zero] at this
  rwa [show -A.P.θ + 2 * A.P.θ = A.P.θ by ring] at this

lemma Phi_maps (hS : A.Small) : MapsTo (A.Phi hS) A.Kset A.Kset := by
  intro k hk
  have hB := A.ball_of_mem hk
  refine ⟨fun i b t => ?_, fun i t => ?_⟩
  · rw [A.Phi_apply hS hk, A.Phi_apply hS hk]
    unfold phiFun
    simp only
    rw [map_div₀, Complex.conj_ofReal, A.Γ.ℓ_bar, A.Γ.ℓ_even, A.conj_T hB i
      (by simp; exact (A.lo_lt_xb b).le), conj_pt]
  · rw [A.Phi_apply hS hk, A.Phi_apply hS hk]
    unfold phiFun
    simp only
    have hℓ := A.Γ.ℓ_pos i t
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hℓ.le, div_le_iff₀ hℓ]
    have := A.T_seg hS hB i t
    simpa [xb] using this

lemma Phi_lip (hS : A.Small) {k k' : St ι} (hk : k ∈ A.Kset) (hk' : k' ∈ A.Kset) :
    dist (A.Phi hS k) (A.Phi hS k') ≤ 1 / 2 * dist k k' := by
  have hB := A.ball_of_mem hk
  have hB' := A.ball_of_mem hk'
  set ε := dist k k'
  have hε : 0 ≤ ε := dist_nonneg
  have hD : ∀ b j s, ‖A.Dk b k j s - A.Dk b k' j s‖ ≤ ε * A.Γ.ℓ j s := by
    intro b j s
    unfold Dk
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (A.Γ.ℓ_pos j s).le, mul_comm]
    gcongr
    · exact (A.Γ.ℓ_pos j s).le
    · rw [← Complex.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist _
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x => ?_
  rw [A.Phi_apply hS hk, A.Phi_apply hS hk', Complex.dist_eq]
  unfold phiFun
  have hℓ := A.Γ.ℓ_pos x.1.1 x.2
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hℓ.le, div_le_iff₀ hℓ]
  have := A.T_sub_bound hS hB hB' (hD true) (hD false) x.1.1 (z := pt (A.xb x.1.2) x.2)
    (by simp; exact (A.lo_lt_xb _).le)
  rw [pt_im] at this
  linarith

lemma Phi_contracting (hS : A.Small) :
    ContractingWith (1 / 2 : ℝ≥0) ((A.Phi_maps hS).restrict (A.Phi hS) A.Kset A.Kset) := by
  refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have := A.Phi_lip hS x.2 y.2
  simpa [Subtype.dist_eq] using this

def fixK (hS : A.Small) : St ι :=
  ContractingWith.efixedPoint' (A.Phi hS) A.Kset_closed.isComplete (A.Phi_maps hS)
    (A.Phi_contracting hS) 0 A.zero_mem (edist_ne_top _ _)

lemma fixK_mem (hS : A.Small) : A.fixK hS ∈ A.Kset :=
  ContractingWith.efixedPoint_mem' _ _ _ _ _

lemma fixK_eq (hS : A.Small) : A.Phi hS (A.fixK hS) = A.fixK hS :=
  (ContractingWith.efixedPoint_isFixedPt' _ _ _ _ _).eq

lemma fixK_T (hS : A.Small) (b : Bool) (i : ι) (t : ℝ) :
    A.T (A.Dk true (A.fixK hS)) (A.Dk false (A.fixK hS)) i (pt (A.xb b) t) =
      A.Dk b (A.fixK hS) i t := by
  have h1 : A.Phi hS (A.fixK hS) ((i, b), t) = A.fixK hS ((i, b), t) := by rw [A.fixK_eq hS]
  rw [A.Phi_apply hS (A.fixK_mem hS)] at h1
  unfold phiFun at h1
  have hℓ : (A.Γ.ℓ i t : ℂ) ≠ 0 := by exact_mod_cast (A.Γ.ℓ_pos i t).ne'
  show _ = (A.Γ.ℓ i t : ℂ) * A.fixK hS ((i, b), t)
  rw [← h1]
  field_simp

theorem fixed (hS : A.Small) : ∃ Dp Dm : ι → ℝ → ℂ, A.Γ.Ball Dp Dm ∧
    (∀ i t, A.T Dp Dm i (pt A.P.θ t) = Dp i t) ∧ (∀ i t, A.T Dp Dm i (pt (-A.P.θ) t) = Dm i t) :=
  ⟨_, _, A.ball_of_mem (A.fixK_mem hS), fun i t => A.fixK_T hS true i t,
    fun i t => A.fixK_T hS false i t⟩


end Data
end TruthMines.Results.TwistPatterns.Reflection
