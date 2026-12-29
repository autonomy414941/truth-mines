module
public import TruthMines.Results.MyersPerryRigidity.PairedEstimates
import Mathlib.Tactic.LinearCombination
public import TruthMines.Results.MyersPerryRigidity.RegularSelection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two scalar Carleman estimates with one cutoff region and one threshold. -/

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

variable {m : Sym2Field5} {V K : Set Vec5} {L : VecField5}
  {s f R γ : Scalar} {β c : ℝ}

namespace Horizon

/-- Choose K in the signed tube. The constants work on every sufficiently
thin positive sub-tube U whose time-zero section lies in K. The stationary
factor f is recovered on U, without dividing at the face. -/
theorem integrated_estimates (h : Patch m V) (ht : TimeInvariant V m)
    (hk : IsCompact K) (hne : K.Nonempty) (hi : K ⊆ V)
    (hs : ContDiffOn ℝ ∞ s V) (hts : TimeInvariant V s) (hf : ContDiffOn ℝ ∞ f V)
    (he : EqOn (pair m s s) (fun x => s x * f x) V)
    (hz : ∀ x ∈ K, s x = 0 → onFace m s f x)
    (hl : ContDiffOn ℝ ∞ L V) (htl : TimeInvariant V L) (hd : ∀ x ∈ K, along L s x = 1) :
    ∃ δ a b : ℝ, 0 < δ ∧ 0 < a ∧ 0 < b ∧ ∃ n₀ : ℕ,
      ∀ U : Set Vec5, IsOpen U → U ⊆ V → (∀ t, MapsTo (translate t) U U) →
      (∀ x ∈ U, 0 < s x) → (∀ x ∈ U, x 0 = 0 → x ∈ K ∧ s x < δ) →
      (embed04CLM ⁻¹' U)ᶜ ⊆ closure (interior (embed04CLM ⁻¹' U)ᶜ) →
      ∀ n : ℕ, n₀ ≤ n →
        estimates m U L s (sigma s n) (psi m s f n) (massTerm s f n) (logPower s n)
          (fun _ => (n:ℝ)*a) (fun x => (n:ℝ)^3/(4*s x^2)) (fun x => b*(n:ℝ)^2/s x^2) := by
  obtain ⟨δ,a,hδ,ha,p,hp⟩ := wave_lower h hk hi hs hf he hz
  obtain ⟨b,hb,q,hq⟩ := Transport.horizon h hk hne hi hl hs hd
  refine ⟨δ,a,b,hδ,ha,hb,max p q,?_⟩
  intro U ho hu hshift hpos hinside hreg n hn
  have h' := h.restrict ho hu
  have hs' := hs.mono hu
  have hf' := hf.mono hu
  have htf : TimeInvariant U f := by
    intro x hx t
    have h₀ := ht.pairing hts hts h.ho x (hu hx) t
    simp only [he (hu (hshift t hx)),he (hu hx),hts x (hu hx) t] at h₀
    exact mul_left_cancel₀ (hpos x hx).ne' h₀
  apply estimates_of_bounds h' (ht.restrict hu) (hl.mono hu) (htl.restrict hu)
    hs' (hts.restrict hu) (cd_sigma hs' hpos n) _ (cd_psi h' hs' hf' hpos n) _
    (cd_massTerm hs' hf' hpos n) _ (cd_logPower hs' hpos n) _ (logPower_law h' hs' hpos n)
    (μ := mu s f n) (fun x hx => splitting h' hx hs' hpos (he (hu hx)) n) hreg
    continuousOn_const
    (continuousOn_const.div (continuousOn_const.mul (hs'.continuousOn.pow 2))
      (fun x hx => by
        have := hpos x hx
        simp only [Pi.mul_apply,Pi.pow_apply]
        positivity))
    (continuousOn_const.div (hs'.continuousOn.pow 2) (fun x hx => by
        have := hpos x hx
        simp only [Pi.pow_apply]
        positivity))
  · intro x hx h0
    obtain ⟨hxK,hxδ⟩ := hinside x hx h0
    have hx' := hpos x hx
    simp only [Pi.div_apply,Pi.mul_apply,Pi.pow_apply]
    refine ⟨by positivity,by positivity,by positivity,?_,fun v _ => ?_⟩
    · rw [div_le_iff₀ (by positivity),mul_comm (transportPotential ..)]
      exact hq n (le_trans (le_max_right _ _) hn) x hxK hx'
    · simpa only [waveEnergy,Pi.div_apply,Pi.mul_apply,Pi.pow_apply,mul_assoc] using hp n (le_trans (le_max_left _ _) hn)
        x hxK hx' hxδ v
  · intro x hx t
    simp only [sigma,hts x (hu hx) t]
  · intro x hx t
    simp only [psi,coeff,hts x (hu hx) t,htf x hx t,ht.box hts h.ho x (hu hx) t]
  · intro x hx t
    simp only [massTerm,hts x (hu hx) t,htf x hx t]
  · intro x hx t
    simp only [logPower,hts x (hu hx) t]

end Horizon

namespace Regular

/-- The pointwise input on K is exactly the one produced near a
strict radial level by regular_selection. L is the affine field in
the continuation gauge and need not be the gradient of R. -/
theorem integrated_estimates (h : Patch m V) (ht : TimeInvariant V m)
    (hk : IsCompact K) (hne : K.Nonempty) (hi : K ⊆ V)
    (hr : ContDiffOn ℝ ∞ R V) (htr : TimeInvariant V R)
    (hg : ContDiffOn ℝ ∞ γ V) (htg : TimeInvariant V γ) (hβ : 0 < β) (hc : 0 < c)
    (hchoice : ∀ x ∈ K, 0 < cubic m R γ β x ∧
      ∀ l : ℝ, 0 ≤ l → ∀ v : Scalar, pderiv5 0 v x = 0 →
        sigma R β l x * (c * ‖vector m v x‖^2) ≤
          principal m R (sigma R β l) (mu R γ β l) v x)
    (hl : ContDiffOn ℝ ∞ L V) (htl : TimeInvariant V L) (hd : ∀ x ∈ K, 0 < along L R x) :
    ∃ a b d : ℝ, 0 < a ∧ 0 < b ∧ 0 < d ∧ ∃ n₀ : ℕ,
      ∀ U : Set Vec5, IsOpen U → U ⊆ V → (∀ x ∈ U, x 0 = 0 → x ∈ K) →
      (embed04CLM ⁻¹' U)ᶜ ⊆ closure (interior (embed04CLM ⁻¹' U)ᶜ) →
      ∀ n : ℕ, n₀ ≤ n →
        estimates m U L R (sigma R β n) (psi m R γ β n) (massTerm m R γ β n)
          (weight R β n) (fun _ => (n:ℝ)*a) (fun _ => b*(n:ℝ)^3) (fun _ => d*(n:ℝ)^2) := by
  obtain ⟨x₀,h₀,hmin⟩ := hk.exists_isMinOn hne ((cd_sigma hr β 1).continuousOn.mono hi)
  have ha : 0 < sigma R β 1 x₀ := by unfold sigma bump; positivity
  obtain ⟨b,hb,p,hp⟩ := compact_potential h hk hne hi hr hg hβ (fun _ hx => (hchoice _ hx).1)
  obtain ⟨d,hpos,q,hq⟩ := Transport.regular h hk hne hi hl hr hd hβ
  refine ⟨sigma R β 1 x₀ * c,b,d,mul_pos ha hc,hb,hpos,max p q,?_⟩
  intro U ho hu hinside hreg n hn
  have h' := h.restrict ho hu
  have hr' := hr.mono hu
  have hg' := hg.mono hu
  have hσ : TimeInvariant U (sigma R β n) := by
    intro x hx t
    simp only [sigma,bump,htr x (hu hx) t]
  apply estimates_of_bounds h' (ht.restrict hu) (hl.mono hu) (htl.restrict hu)
    hr' (htr.restrict hu) (cd_sigma hr' β n) hσ (cd_psi h' hr' hg' β n) _
    (cd_massTerm h' hr' hg' β n) _ (cd_weight hr' β n) _ (weight_law h' hr' β n)
    (μ := mu R γ β n) (fun x hx => splitting h' hx hr' γ β n) hreg
    continuousOn_const continuousOn_const continuousOn_const
  · intro x hx h0
    have hxK := hinside x hx h0
    refine ⟨by positivity,by positivity,by positivity,
      hq n (le_trans (le_max_right _ _) hn) x hxK,fun v hv => ?_⟩
    have he : (n:ℝ) * sigma R β 1 x = sigma R β n x := by unfold sigma; ring
    have hm : (n:ℝ) * sigma R β 1 x₀ ≤ sigma R β n x :=
      (mul_le_mul_of_nonneg_left (hmin hxK) (Nat.cast_nonneg n)).trans_eq he
    apply add_le_add _ (mul_le_mul_of_nonneg_right
      (hp n (le_trans (le_max_left _ _) hn) x hxK) (sq_nonneg _))
    refine le_trans ?_ ((hchoice x hxK).2 n (by positivity) v hv)
    rw [← mul_assoc (n:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  · intro x hx t
    simp only [psi,coeff,hσ x hx t,htg x (hu hx) t,ht.pairing htr htr h.ho x (hu hx) t,
      ht.box htr h.ho x (hu hx) t]
  · intro x hx t
    simp only [massTerm,hσ x hx t,htg x (hu hx) t,ht.pairing htr htr h.ho x (hu hx) t]
  · intro x hx t
    simp only [weight,bump,htr x (hu hx) t]

end Regular

end Multiplier

end TruthMines.Results.MyersPerryRigidity
