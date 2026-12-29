module
public import TruthMines.Results.MyersPerryRigidity.ShellBoundary
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.Positivity

/-! Full-section estimates for smooth stationary test fields. These
results require no separate hypotheses on the weighted currents. -/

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

def energyBounds (m : Sym2Field5) (U : Set Vec5) (L : VecField5)
    (w u a b d : Scalar) : Prop :=
  let v := fun x => w x * u x
  estimate m U (waveEnergy m a b v) (waveSource m w u) ∧
    estimate m U (transportEnergy d v) (transportSource L w u)

namespace Horizon

/-- The cutoff can meet s=0. Its signed quotient need only be smooth
at the chosen integer order. Constants precede both the strip and the
test functions. -/
theorem carleman (h : Patch m V) (ht : TimeInvariant V m)
    (hv : ∀ t, MapsTo (translate t) V V)
    (hk : IsCompact K) (hne : K.Nonempty) (hi : K ⊆ V)
    (hs : ContDiffOn ℝ ∞ s V) (hts : TimeInvariant V s) (hf : ContDiffOn ℝ ∞ f V)
    (he : EqOn (pair m s s) (fun x => s x * f x) V)
    (hz : ∀ x ∈ K, s x = 0 → onFace m s f x)
    (hl : ContDiffOn ℝ ∞ L V) (htl : TimeInvariant V L) (hd : ∀ x ∈ K, along L s x = 1) :
    ∃ δ a b : ℝ, 0 < δ ∧ 0 < a ∧ 0 < b ∧ ∃ n₀ : ℕ,
      ∀ r : ℝ, r ≤ δ →
      let U := strip V s 0 r
      (∀ x ∈ U, x 0 = 0 → x ∈ K) →
      ∀ n : ℕ, n₀ ≤ n → ∀ u : Scalar, ContDiffOn ℝ ∞ u V → TimeInvariant U u →
      (∀ x ∈ K, r ≤ s x → ∀ᶠ y in 𝓝 x, u y = 0) →
      HasPower V U s (n+3) u →
      energyBounds m U L (logPower s n) u (fun _ => (n:ℝ)*a)
        (fun x => (n:ℝ)^3/(4*s x^2)) (fun x => b*(n:ℝ)^2/s x^2) := by
  obtain ⟨δ,a,b,hδ,ha,hb,n₀,he'⟩ :=
    integrated_estimates h ht hk hne hi hs hts hf he hz hl htl hd
  refine ⟨δ,a,b,hδ,ha,hb,n₀,?_⟩
  intro r hr U hsub n hn u hu htu he0 hp
  obtain ⟨hK,hc⟩ := strip.closed_section hk hsub
  have ho := strip.isOpen h hs 0 r
  have huv : U ⊆ V := fun _ hx => hx.1
  have hh : Side m V U s := ⟨h,hs,ho,huv,fun _ hx => hx.2.1⟩
  have hreg := strip.regular h hs hts hi (L := L)
    (fun x hx => (hd x hx).symm ▸ one_pos) hK
  have htest := he' U ho huv (strip.stable hts hv) hh.pos
    (fun _ hx h0 => ⟨hsub _ hx h0,hx.2.2.trans_le hr⟩)
    hreg n hn u (hu.mono huv) htu
  have H := test_data hh hc (fun _ hx => hi (hK hx)) hf hl
    (strip.at_horizon h hs hi hK he0) hp
  exact ⟨htest.1 H.1,htest.2 H.2⟩

end Horizon

namespace Regular

/-- Regular full shell. Use regular_selection at the target level and
take K in its neighborhood. The test is zero near both strip edges. -/
theorem carleman (h : Patch m V) (ht : TimeInvariant V m)
    (hk : IsCompact K) (hne : K.Nonempty) (hi : K ⊆ V)
    (hr : ContDiffOn ℝ ∞ R V) (htr : TimeInvariant V R)
    (hg : ContDiffOn ℝ ∞ γ V) (htg : TimeInvariant V γ) (hβ : 0 < β) (hc : 0 < c)
    (hchoice : ∀ x ∈ K, 0 < cubic m R γ β x ∧
      ∀ l : ℝ, 0 ≤ l → ∀ v : Scalar, pderiv5 0 v x = 0 →
        sigma R β l x * (c * ‖vector m v x‖^2) ≤
          principal m R (sigma R β l) (mu R γ β l) v x)
    (hl : ContDiffOn ℝ ∞ L V) (htl : TimeInvariant V L) (hd : ∀ x ∈ K, 0 < along L R x) :
    ∃ a b d : ℝ, 0 < a ∧ 0 < b ∧ 0 < d ∧ ∃ n₀ : ℕ, ∀ r t : ℝ,
      let U := strip V R r t
      (∀ x ∈ U, x 0 = 0 → x ∈ K) →
      ∀ n : ℕ, n₀ ≤ n → ∀ u : Scalar, ContDiffOn ℝ ∞ u V → TimeInvariant U u →
      (∀ x ∈ K, R x ≤ r ∨ t ≤ R x → ∀ᶠ y in 𝓝 x, u y = 0) →
      energyBounds m U L (weight R β n) u (fun _ => (n:ℝ)*a)
        (fun _ => b*(n:ℝ)^3) (fun _ => d*(n:ℝ)^2) := by
  obtain ⟨a,b,d,ha,hb,hd',n₀,he⟩ :=
    integrated_estimates h ht hk hne hi hr htr hg htg hβ hc hchoice hl htl hd
  refine ⟨a,b,d,ha,hb,hd',n₀,?_⟩
  intro r t U hsub n hn u hu htu he0
  obtain ⟨hK,hU⟩ := strip.closed_section hk hsub
  have ho := strip.isOpen h hr r t
  have huv : U ⊆ V := fun _ hx => hx.1
  have hreg := strip.regular h hr htr hi hd hK
  have htest := he U ho huv hsub
    hreg n hn u (hu.mono huv) htu
  have H := test_data h ho huv hU (fun _ hx => hi (hK hx)) hr hg hl
    (strip.at_regular h hr hi hK he0) hu β n
  exact ⟨htest.1 H.1,htest.2 H.2⟩

end Regular

end Multiplier

end TruthMines.Results.MyersPerryRigidity
