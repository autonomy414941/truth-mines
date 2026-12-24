module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.ThetaForm
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Convergence of the lattice Gaussians

A linear term in the exponent is allowed, to control the
multilinear power series of the exponential functions.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Theta

open TruthMines.Core.Geometry.Hodge
open Finset Filter Complex
open scoped Topology ComplexConjugate Real

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {L : Submodule ℤ V}
variable (H : HermitianPolarization L)

variable [FiniteDimensional ℂ V]

def functional (x : V) : V →L[ℂ] ℂ :=
  (Real.pi : ℂ) • (H.sesq x).toContinuousLinearMap

theorem functional_apply (x y : V) : functional H x y = herm H x y := rfl

def functionalMap : V →L[ℝ] (V →L[ℂ] ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := functional H
    map_add' := fun x y => by
      apply ContinuousLinearMap.ext;intro z
      rw [add_apply,functional_apply,functional_apply,functional_apply,
        herm_add_left]
    map_smul' := fun c x => by
      apply ContinuousLinearMap.ext;intro z
      rw [smul_apply,RingHom.id_apply,functional_apply,functional_apply,
        herm_real_left,Complex.real_smul] }

theorem functional_bound (x : V) :
    ‖functional H x‖ ≤ ‖functionalMap H‖ * ‖x‖ :=
  (functionalMap H).le_opNorm x

theorem continuous_herm : Continuous (fun z : V × V => herm H z.1 z.2) :=
  ((functionalMap H).continuous.comp continuous_fst).clm_apply continuous_snd

theorem continuous_size : Continuous (size H) :=
  Complex.continuous_re.comp ((continuous_herm H).comp (continuous_id.prodMk continuous_id))

theorem size_lower : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖^2 ≤ size H x := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  by_cases h : (Metric.sphere (0 : V) 1).Nonempty
  · obtain ⟨u,hu,he⟩ := (isCompact_sphere _ _).exists_isMinOn h (continuous_size H).continuousOn
    rw [Metric.mem_sphere,dist_zero_right] at hu
    have hu' : u ≠ 0 := by intro e; simp [e] at hu
    refine ⟨_,size_pos H hu',fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    have hn := norm_pos_iff.mpr hx
    have e : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : V) 1 := by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
        (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
    have hh : size H u ≤ size H (‖x‖⁻¹ • x) := he e
    rw [size_real,inv_pow,← div_eq_inv_mul] at hh
    exact (le_div_iff₀ (by positivity)).mp hh
  · refine ⟨1,one_pos,fun x => ?_⟩
    have hx : x = 0 := by
      by_contra hn
      have hp := norm_pos_iff.mpr hn
      apply h
      exact ⟨‖x‖⁻¹ • x,by rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']⟩
    simp [hx]

variable [DiscreteTopology L]

theorem norm_lattice (L : Submodule ℤ V) [DiscreteTopology L] :
    Tendsto (fun v : L => ‖v‖) cofinite atTop := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have h : IsClosed (L : Set V) := L.toAddSubgroup.isClosed_of_discreteTopology
  change Tendsto (fun v : L => ‖(v : V)‖) _ _
  exact tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding h.isClosedEmbedding_subtypeVal

theorem exp_lattice (L : Submodule ℤ V) [DiscreteTopology L] :
    Summable fun v : L => Real.exp (-‖v‖) := by
  let r := -(Module.finrank ℤ L : ℝ) - 1
  have hr : r < -(Module.finrank ℤ L : ℝ) := sub_lt_self _ one_pos
  refine Summable.of_norm_bounded_eventually (ZLattice.summable_norm_rpow L r hr) ?_
  have e := (isLittleO_exp_neg_mul_rpow_atTop one_pos r).bound one_pos
  filter_upwards [(norm_lattice L).eventually e] with v hv
  simpa only [neg_one_mul,one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg
    (norm_nonneg v) r)] using hv

theorem gaussian_linear {d : ℝ} (hd : 0 < d) {C : ℝ} (hc : 0 ≤ C) (a : V) :
    Summable fun v : L => Real.exp (C*‖a-v.val‖ - d*size H (a-v.val)) := by
  obtain ⟨b,hb,he⟩ := size_lower H
  let r := (C+2)/(d*b)
  refine Summable.of_norm_bounded_eventually (exp_lattice L) ?_
  filter_upwards [(norm_lattice L).eventually (eventually_ge_atTop (r+2*‖a‖))]
    with v hv
  have hr : 0 ≤ r := by unfold r;positivity
  have h₀ : ‖v‖ ≤ ‖a‖ + ‖a-v.val‖ := by
    change ‖v.val‖ ≤ _
    linarith [norm_sub_norm_le v.val a,norm_sub_rev v.val a]
  have hn : r ≤ ‖a-v.val‖ := by linarith [norm_nonneg a]
  have h₁ : C+2 ≤ ‖a-v.val‖*(d*b) := (div_le_iff₀ (mul_pos hd hb)).mp hn
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_monotone
  nlinarith [mul_le_mul_of_nonneg_right h₁ (norm_nonneg (a-v.val)),
    mul_le_mul_of_nonneg_left (he (a-v.val)) hd.le]

theorem gaussian {d : ℝ} (hd : 0 < d) (a : V) :
    Summable fun v : L => Real.exp (-d*size H (a-v.val)) := by
  simpa only [zero_mul,zero_sub,neg_mul] using gaussian_linear H hd (C := 0) le_rfl a

end Theta

end

end TruthMines.MixedRamification
