/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.RadialPolynomial
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.RadialPatch
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.ScaledJetBounds
import Mathlib.Topology.ClusterPt
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Uniform derivative estimates for the radial lift of even functions

On the analytic class used in approximation, Taylor subtraction removes
all negative powers of the radius. The rescaled composition is estimated
on one fixed smooth patch.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped NNReal ContDiff Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ P] in
/-- Scaled radial extension commutes with the ordinary rescaling around
the axis. -/
theorem radial_scaledAt (f : ℝ × P → ℝ) (a : P) {r : ℝ} (hr : 0 ≤ r) (z : X × P) :
    radialExtend (scaledAt ((0:ℝ),a) r f) z =
      scaledAt ((0:X),a) r (radialExtend f) z := by
  simp [radialExtend,scaledAt,Prod.mk_add_mk,Prod.smul_mk,norm_smul,Real.norm_of_nonneg hr,
    smul_eq_mul]

/-- Equality of the rescaled genuine derivatives and derivatives of a
single smooth patch at any point in the central annulus. -/
theorem radialPatch_jet_transport {n : ℕ} {f : ℝ × P → ℝ}
    (hf : ContDiff ℝ n (radialExtend f : X × P → ℝ)) (a : P) {r : ℝ} (hr : 0 ≤ r)
    (z : X × P) (hx : (3:ℝ)/4 < ‖z.1‖) (hx' : ‖z.1‖ < 5/4) (hy : ‖z.2‖ < 1) :
    iteratedFDeriv ℝ n ((scaledAt ((0:ℝ),a) r f) ∘ radialPatch) z =
      r^n • iteratedFDeriv ℝ n (radialExtend f) (r • z+((0:X),a)) := by
  have hX : ∀ᶠ w in 𝓝 z, (3:ℝ)/4 < ‖(w:X × P).1‖ :=
    (isOpen_lt continuous_const continuous_fst.norm).mem_nhds hx
  have hX' : ∀ᶠ w in 𝓝 z, ‖(w:X × P).1‖ < 5/4 :=
    (isOpen_lt continuous_fst.norm continuous_const).mem_nhds hx'
  have hY : ∀ᶠ w in 𝓝 z, ‖(w:X × P).2‖ < 1 :=
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hy
  have he : (scaledAt ((0:ℝ),a) r f) ∘ (radialPatch : X × P → ℝ × P) =ᶠ[𝓝 z]
      scaledAt ((0:X),a) r (radialExtend f) := by
    filter_upwards [hX,hX',hY] with w hw hw' hw''
    rw [Function.comp_apply, radialPatch_eq hw hw' hw'']
    exact radial_scaledAt f a hr w
  rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds,iteratedFDeriv_scaledAt hf]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ P] in
/-- The normalized direction of a nonzero radial point lies in the
fixed patch, with zero parameter displacement. -/
theorem radialPoint_normalized {x : X} (hx : x ≠ 0) (a : P) :
    let r := ‖x‖
    let z : X × P := (r⁻¹ • x,0)
    ‖z.1‖ = 1 ∧ ‖z.2‖ = 0 ∧ r • z+((0:X),a) = (x,a) := by
  dsimp only
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨?_,norm_zero,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_cancel₀ hr.ne']
  · simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,zero_add,smul_smul,
      mul_inv_cancel₀ hr.ne',one_smul]

omit [FiniteDimensional ℝ X] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
private theorem radial_nonaxis_dense [Nontrivial X] :
    Dense {z : X × P | z.1 ≠ 0} := by
  have h := (dense_compl_singleton (0:X)).prod (dense_univ : Dense (univ : Set P))
  convert h using 1
  ext z
  simp

/-- A bound on the top derivative of an even analytic function controls
the same-order derivative of its actual radial lift. This is stated
on the smooth radial class; below the class is populated by actual
cosine polynomials, rather than by any big Hölder density assumption. -/
theorem exists_radial_top_bound (n : ℕ) [Nontrivial X] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : ℝ × P → ℝ}, ContDiff ℝ ω f →
      ContDiff ℝ n (radialExtend f : X × P → ℝ) →
      (∀ z : ℝ × P, f (-z.1,z.2) = f z) →
      ∀ {B : ℝ}, 0 ≤ B → (∀ z, ‖iteratedFDeriv ℝ n f z‖ ≤ B) →
      ∀ z : X × P, ‖iteratedFDeriv ℝ n (radialExtend f) z‖ ≤ K*B := by
  cases n with
  | zero =>
    refine ⟨1,zero_le_one,?_⟩
    intro f hf hF he B hB hb z
    simpa only [norm_iteratedFDeriv_zero,one_mul,radialExtend] using hb (‖z.1‖,z.2)
  | succ n =>
    obtain ⟨R,K,hR,hK,hcomp⟩ := exists_radialPatch_comp_bound
      (X := X) (P := P) (n+1) 0 zero_le_one
    refine ⟨2*K*R^(n+1),by positivity,?_⟩
    intro f hf hF he B hB hb
    have hf' : ContDiff ℝ (n+1 : ℕ) f := hf.of_le (by simp)
    have hpoly (a : P) := jetTaylor_degree f (0,a) n
    have hradpol (a : P) : JetDegreeLE n
        (radialExtend (jetTaylor f (0,a) n) : X × P → ℝ) :=
      radial_jetTaylor_degree n (hf.of_le (by simp)) he a
    have hnonaxis (x : X) (hx : x ≠ 0) (a : P) :
        ‖iteratedFDeriv ℝ (n+1) (radialExtend f) (x,a)‖ ≤ (2*K*R^(n+1))*B := by
      let g : ℝ × P → ℝ := fun z => f z-jetTaylor f (0,a) n z
      have hg : ContDiff ℝ (n+1 : ℕ) g := hf'.sub ((hpoly a).smooth.of_le (by simp))
      have hgF : ContDiff ℝ (n+1 : ℕ) (radialExtend g : X × P → ℝ) :=
        hF.sub ((hradpol a).smooth.of_le (by simp))
      have htop (z : ℝ × P) : iteratedFDeriv ℝ (n+1) g z = iteratedFDeriv ℝ (n+1) f z := by
        change iteratedFDeriv ℝ (n+1) (f-jetTaylor f (0,a) n) z = _
        rw [iteratedFDeriv_sub_apply hf'.contDiffAt ((hpoly a).smooth.of_le (by simp)).contDiffAt,
          (hpoly a).zero_of_lt _ (Nat.lt_succ_self _),sub_zero]
      have hzero (j : ℕ) (hj : j < n+1) : iteratedFDeriv ℝ j g (0,a) = 0 := by
        change iteratedFDeriv ℝ j (f-jetTaylor f (0,a) n) (0,a) = 0
        rw [iteratedFDeriv_sub_apply (hf.of_le (by simp)).contDiffAt ((hpoly a).smooth.of_le (by simp)).contDiffAt,
          iteratedFDeriv_jetTaylor_center hf.contDiffAt (by omega : j ≤ n),sub_self]
      have htopF : iteratedFDeriv ℝ (n+1) (radialExtend g) (x,a) =
          iteratedFDeriv ℝ (n+1) (radialExtend f) (x,a) := by
        change iteratedFDeriv ℝ (n+1) ((radialExtend f : X × P → ℝ) - radialExtend (jetTaylor f (0,a) n)) (x,a) = _
        rw [iteratedFDeriv_sub_apply hF.contDiffAt ((hradpol a).smooth.of_le (by simp)).contDiffAt,
          (hradpol a).zero_of_lt _ (Nat.lt_succ_self _),sub_zero]
      let r := ‖x‖
      have hr : 0 < r := norm_pos_iff.mpr hx
      let z : X × P := (r⁻¹ • x,0)
      obtain ⟨hz₁,hz₂,hz⟩ := radialPoint_normalized hx a
      change ‖z.1‖ = 1 at hz₁
      change ‖z.2‖ = 0 at hz₂
      change r • z+((0:X),a) = (x,a) at hz
      have hscaled := scaledAt_zero_jet_bounds (n := n+1) (α := 0) hg zero_le_one
        ((0:ℝ),a) (r := r) (R := R) (B := B) (H := 2*B) hr.le hR hB (by positivity)
        hzero (fun w _ => by rw [htop]; exact hb w)
        (fun v _ w _ => by
          rw [htop,htop]
          simp only [NNReal.coe_zero,Real.rpow_zero,mul_one]
          exact (_root_.norm_sub_le _ _).trans (by linarith [hb v,hb w]))
      let C := max (2*(r^(n+1)*B)*R^(n+1)) (r^(n+1)*(2*B)*r^((0:ℝ≥0):ℝ))
      have hC : 0 ≤ C := le_trans (by positivity : 0 ≤ 2*(r^(n+1)*B)*R^(n+1)) (le_max_left _ _)
      have h := (hcomp hC hscaled).norm_le (n+1) le_rfl z (mem_univ _)
      rw [radialPatch_jet_transport hgF a hr.le z (by rw [hz₁]; norm_num)
        (by rw [hz₁]; norm_num) (by rw [hz₂]; norm_num),hz,htopF,norm_smul,
        Real.norm_of_nonneg (pow_nonneg hr.le _)] at h
      have hC' : C = 2*(r^(n+1)*B)*R^(n+1) := by
        apply max_eq_left
        simp only [NNReal.coe_zero,Real.rpow_zero,mul_one]
        calc
          _ = 2*(r^(n+1)*B) := by ring
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)
      rw [hC'] at h
      apply le_of_mul_le_mul_left (a := r^(n+1)) _ (by positivity)
      convert h using 1
      ring
    have hclosed : IsClosed {z : X × P | ‖iteratedFDeriv ℝ (n+1) (radialExtend f) z‖ ≤ (2*K*R^(n+1))*B} :=
      isClosed_le hF.continuous_iteratedFDeriv'.norm continuous_const
    have hsub : {z : X × P | z.1 ≠ 0} ⊆
        {z : X × P | ‖iteratedFDeriv ℝ (n+1) (radialExtend f) z‖ ≤ (2*K*R^(n+1))*B} := by
      intro z hz
      exact hnonaxis z.1 hz z.2
    have hcl := closure_minimal hsub hclosed
    rw [radial_nonaxis_dense.closure_eq] at hcl
    exact fun z => hcl (mem_univ z)

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
