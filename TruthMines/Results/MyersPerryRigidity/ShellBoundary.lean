module
public import TruthMines.Results.MyersPerryRigidity.ShellTests
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.FinCases

/-! A stationary scalar submersive in the affine direction has regular
boundary levels on the time-zero section. No causal sign is involved. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open UnadaptedReslicing MeasureTheory
namespace Multiplier

def strip (V : Set Vec5) (R : Scalar) (a b : ℝ) :=
  {x | x ∈ V ∧ a < R x ∧ R x < b}

namespace strip

variable {m : Sym2Field5} {V K : Set Vec5} {R u : Scalar} {L : VecField5} {a b : ℝ}

theorem isOpen (h : Patch m V) (hr : ContDiffOn ℝ ∞ R V) (a b : ℝ) :
    IsOpen (strip V R a b) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hn := h.ho.mem_nhds hx.1
  have hc := hr.continuousOn.continuousAt hn
  exact inter_mem hn (hc.preimage_mem_nhds (Ioo_mem_nhds hx.2.1 hx.2.2))

theorem stable (ht : TimeInvariant V R) (hv : ∀ t, MapsTo (translate t) V V)
    (t : ℝ) : MapsTo (translate t) (strip V R a b) (strip V R a b) := by
  intro x hx
  refine ⟨hv t hx.1,?_⟩
  rw [ht x hx.1 t]
  exact hx.2

theorem closed_section {U : Set Vec5} (hk : IsCompact K) (hi : ∀ x ∈ U, x 0 = 0 → x ∈ K) :
    closure (embed04CLM ⁻¹' U) ⊆ embed04CLM ⁻¹' K ∧
    IsCompact (closure (embed04CLM ⁻¹' U)) := by
  have hc : closure (embed04CLM ⁻¹' U) ⊆ embed04CLM ⁻¹' K := by
    apply closure_minimal _ (hk.isClosed.preimage embed04CLM.continuous)
    intro X hx
    exact hi _ hx (by rw [embed04CLM_apply]; rfl)
  refine ⟨hc,(hk.image spatialProj45CLM.continuous).of_isClosed_subset isClosed_closure ?_⟩
  intro X hx
  refine ⟨embed04CLM X,hc hx,?_⟩
  rw [spatialProj45CLM_apply,embed04CLM_apply]
  ext i
  fin_cases i <;> rfl

theorem regular (h : Patch m V) (hr : ContDiffOn ℝ ∞ R V) (ht : TimeInvariant V R)
    (hi : K ⊆ V) (hd : ∀ x ∈ K, 0 < along L R x)
    (hc : closure (embed04CLM ⁻¹' strip V R a b) ⊆ embed04CLM ⁻¹' K) :
    (embed04CLM ⁻¹' strip V R a b)ᶜ ⊆
      closure (interior (embed04CLM ⁻¹' strip V R a b)ᶜ) := by
  let S := embed04CLM ⁻¹' strip V R a b
  let F := R ∘ embed04CLM
  intro X hx
  change X ∉ S at hx
  change X ∈ closure (interior Sᶜ)
  by_cases he : X ∈ closure S
  · have hy : embed04CLM X ∈ K := hc he
    have hz := hi hy
    have hf := diff h hz hr
    have hn : fderiv ℝ F X ≠ 0 := by
      intro h₀
      have hq (i : Fin 4) : pderiv5 i.succ R (embed04CLM X) = 0 := by
        have he' := DFunLike.congr_fun h₀ (basisVec4 i)
        rw [show F = R ∘ embed04CLM from rfl,fderiv_comp _ hf embed04CLM.differentiableAt,
          embed04CLM.fderiv,ContinuousLinearMap.comp_apply,embed04_basis] at he'
        exact he'
      apply (hd _ hy).ne'
      simp only [along,Fin.sum_univ_succ,time_deriv hf (ht _ hz),hq,mul_zero,
        Finset.sum_const_zero,add_zero]
    by_contra hh
    have ho := isClosed_closure.isOpen_compl.mem_nhds hh
    have hv : ∀ᶠ Y in 𝓝 X, embed04CLM Y ∈ V :=
      (h.ho.preimage embed04CLM.continuous).mem_nhds hz
    have hF (Y : Vec4) (hY : embed04CLM Y ∈ V) : ContinuousAt F Y :=
      (diff h hY hr).continuousAt.comp embed04CLM.continuous.continuousAt
    by_cases ha : a < F X
    · have hb : b ≤ F X := le_of_not_gt fun hb => hx ⟨hz,ha,hb⟩
      apply hn
      suffices H : IsLocalMax F X from H.fderiv_eq_zero
      filter_upwards [ho,hv] with Y hY hvY
      apply le_trans _ hb
      by_contra! hlt
      apply hY
      apply subset_closure
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [(hF Y hvY).eventually (Ioi_mem_nhds hlt)] with Z hZ
      exact fun h => (show b < F Z from hZ).not_ge h.2.2.le
    · apply hn
      suffices H : IsLocalMin F X from H.fderiv_eq_zero
      filter_upwards [ho,hv] with Y hY hvY
      apply le_trans (le_of_not_gt ha)
      by_contra! hlt
      apply hY
      apply subset_closure
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [(hF Y hvY).eventually (Iio_mem_nhds hlt)] with Z hZ
      exact fun h => (show F Z < a from hZ).not_ge h.2.1.le
  · apply subset_closure
    rw [interior_compl]
    exact he

theorem at_horizon (h : Patch m V) (hr : ContDiffOn ℝ ∞ R V) (hi : K ⊆ V)
    (hc : closure (embed04CLM ⁻¹' strip V R 0 b) ⊆ embed04CLM ⁻¹' K)
    (hu : ∀ x ∈ K, b ≤ R x → ∀ᶠ y in 𝓝 x, u y = 0) :
    cutoffBoundary (strip V R 0 b) R u := by
  intro X hx
  have hx' : embed04CLM X ∈ K := hc hx
  by_cases hb : R (embed04CLM X) < b
  · left
    have hn := h.ho.mem_nhds (hi hx')
    have hl := hr.continuousOn.continuousAt hn
    filter_upwards [hn,hl.eventually (Iio_mem_nhds hb)] with y hy hy'
    exact fun ha => ⟨hy,ha,hy'⟩
  · exact Or.inr (hu _ hx' (le_of_not_gt hb))

theorem at_regular (h : Patch m V) (hr : ContDiffOn ℝ ∞ R V) (hi : K ⊆ V)
    (hc : closure (embed04CLM ⁻¹' strip V R a b) ⊆ embed04CLM ⁻¹' K)
    (hu : ∀ x ∈ K, R x ≤ a ∨ b ≤ R x → ∀ᶠ y in 𝓝 x, u y = 0) :
    cutoffBoundary (strip V R a b) (fun _ => 1) u := by
  intro X hx
  have hx' : embed04CLM X ∈ K := hc hx
  by_cases he : R (embed04CLM X) ≤ a ∨ b ≤ R (embed04CLM X)
  · exact Or.inr (hu _ hx' he)
  · push Not at he
    left
    have hm : embed04CLM X ∈ strip V R a b := ⟨hi hx',he⟩
    filter_upwards [(isOpen h hr a b).mem_nhds hm] with y hy
    exact fun _ => hy

end strip

end Multiplier

end TruthMines.Results.MyersPerryRigidity
