module
public import TruthMines.Results.MyersPerryRigidity.CoupledAbsorption
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single integer controls the conjugated gradients and all transport
slots. Choose the separating weight level on the inner cutoff edge. -/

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

namespace Components

theorem choose_integer {k a b d : ℝ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (B : ℝ) (n₀ : ℕ) :
    ∃ n : ℕ, n₀ ≤ n ∧ ∀ t z : ℝ, 0 < t → t ≤ 1 → z^2 ≤ B →
      Coercive k ((n:ℝ)*z/t) ((n:ℝ)*a) (b*(n:ℝ)^3/t^2) (d*(n:ℝ)^2/t^2) := by
  obtain ⟨n,hn⟩ := exists_nat_gt
    (max (n₀:ℝ) (max 1 (max (k/a) (max (k/b) (max (k*B/b) (k/d))))))
  simp only [max_lt_iff] at hn
  obtain ⟨h₀,h₁,ha',hb',hB,hd'⟩ := hn
  have hn₀ : n₀ ≤ n := by exact_mod_cast h₀.le
  refine ⟨n,hn₀,fun t z ht ht' hz => ?_⟩
  have htt : t^2 ≤ 1 := by nlinarith
  have hn₂ : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have hn₃ : (n:ℝ) ≤ (n:ℝ)^3 := hn₂.trans (by
    nlinarith [mul_le_mul_of_nonneg_right h₁.le (sq_nonneg (n:ℝ))])
  refine ⟨hk,(div_le_iff₀ ha).mp ha'.le,?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have h₂ := (div_le_iff₀ hb).mp hb'.le
    nlinarith [mul_le_mul_of_nonneg_left hn₃ hb.le,mul_le_mul_of_nonneg_left htt hk.le]
  · rw [div_pow,mul_pow,← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
    have h₂ := (mul_le_mul_of_nonneg_left hz hk.le).trans ((div_le_iff₀ hb).mp hB.le)
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (n:ℝ))]
  · rw [le_div_iff₀ (by positivity)]
    have h₂ := (div_le_iff₀ hd).mp hd'.le
    nlinarith [mul_le_mul_of_nonneg_left hn₂ hd.le,mul_le_mul_of_nonneg_left htt hk.le]

/-- One condition for every cutoff wave and transport component. -/
def every (F : Components) (P : Scalar → Prop) : Prop :=
  (∀ i, P (F.wave i)) ∧ ∀ i, P (F.drift i)

end Components

variable {m : Sym2Field5} {V K : Set Vec5} {L : VecField5}
  {s f R γ : Scalar} {β c : ℝ}

namespace Horizon

theorem unbounded (h : Patch m V) (ht : TimeInvariant V m)
    (hv : ∀ t, MapsTo (translate t) V V)
    (hk : IsCompact K) (hne : K.Nonempty) (hi : K ⊆ V)
    (hs : ContDiffOn ℝ ∞ s V) (hts : TimeInvariant V s) (hf : ContDiffOn ℝ ∞ f V)
    (he : EqOn (pair m s s) (fun x => s x * f x) V)
    (hz : ∀ x ∈ K, s x = 0 → onFace m s f x)
    (hl : ContDiffOn ℝ ∞ L V) (htl : TimeInvariant V L) (hd : ∀ x ∈ K, along L s x = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r p : ℝ, r ≤ δ → 0 < p → p < r →
      let U := strip V s 0 r
      (∀ x ∈ U, x 0 = 0 → x ∈ K) → ∀ F : Components,
      F.every (fun u => ContDiffOn ℝ ∞ u V ∧ TimeInvariant U u ∧
        (∀ x ∈ K, r ≤ s x → ∀ᶠ y in 𝓝 x, u y = 0) ∧
        (∀ n : ℕ, HasPower V U s (n+3) u)) →
      F.unboundedEstimates m U (strip V s 0 p) s L := by
  obtain ⟨δ,a,b,hδ,ha,hb,n₀,H⟩ := carleman h ht hv hk hne hi hs hts hf he hz hl htl hd
  refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
  intro r p hr hp _ U hK F hF k hk'
  obtain ⟨n,hn,hco⟩ := Components.choose_integer hk' ha (by norm_num : (0:ℝ) < 1/4) hb 1 n₀
  have hh := H r (hr.trans (min_le_left _ _)) hK n hn
  have hu : U ⊆ V := fun _ hx => hx.1
  have hpos : ∀ x ∈ U, 0 < s x := fun _ hx => hx.2.1
  have ht' := h.restrict (strip.isOpen h hs 0 r) hu
  refine ⟨(1/p^n)^2,logPower s n,sigma s n,fun _ => (n:ℝ)*a,
    fun x => (n:ℝ)^3/(4*s x^2),fun x => b*(n:ℝ)^2/s x^2,
    by positivity,cd_logPower (hs.mono hu) hpos n,logPower_law ht' (hs.mono hu) hpos n,?_,?_⟩
  · intro x hx _
    have h₀ := hpos x hx
    refine ⟨?_,?_,?_⟩
    · have hw := hco (s x) 1 h₀ (hx.2.2.le.trans (hr.trans (min_le_right _ _))) (by norm_num)
      rw [mul_one,show 1/4*(n:ℝ)^3/s x^2 = (n:ℝ)^3/(4*s x^2) by ring] at hw
      exact hw
    · intro hin
      exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ h₀.le hin.2.2.le n)) _
    · intro hout
      have hs' : p ≤ s x := le_of_not_gt fun h => hout ⟨hx.1,h₀,h⟩
      exact pow_le_pow_left₀ (show 0 ≤ logPower s n x by unfold logPower; positivity)
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hs' n)) _
  · apply Components.total
    · intro i
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hF.1 i
      exact hh _ h₁ h₂ h₃ (h₄ n)
    · intro i
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hF.2 i
      exact hh _ h₁ h₂ h₃ (h₄ n)

end Horizon

namespace Regular

private theorem weight_mono {r t β l : ℝ} (hb : 0 < β) (hl : 0 ≤ l)
    (he : r ≤ t) :
    Real.exp (l * Real.exp (-β*t)) ≤ Real.exp (l * Real.exp (-β*r)) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hb.le))) hl)

theorem unbounded (h : Patch m V) (ht : TimeInvariant V m)
    (hk : IsCompact K) (hne : K.Nonempty) (hi : K ⊆ V)
    (hr : ContDiffOn ℝ ∞ R V) (htr : TimeInvariant V R)
    (hg : ContDiffOn ℝ ∞ γ V) (htg : TimeInvariant V γ) (hβ : 0 < β) (hc : 0 < c)
    (hchoice : ∀ x ∈ K, 0 < cubic m R γ β x ∧
      ∀ l : ℝ, 0 ≤ l → ∀ v : Scalar, pderiv5 0 v x = 0 →
        sigma R β l x * (c * ‖vector m v x‖^2) ≤
          principal m R (sigma R β l) (mu R γ β l) v x)
    (hl : ContDiffOn ℝ ∞ L V) (htl : TimeInvariant V L) (hd : ∀ x ∈ K, 0 < along L R x) :
    ∀ r p t : ℝ, r < p → p < t →
      let U := strip V R r t
      (∀ x ∈ U, x 0 = 0 → x ∈ K) → ∀ F : Components,
      F.every (fun u => ContDiffOn ℝ ∞ u V ∧ TimeInvariant U u ∧
        (∀ x ∈ K, R x ≤ r ∨ t ≤ R x → ∀ᶠ y in 𝓝 x, u y = 0)) →
      F.unboundedEstimates m U (strip V R r p) R L := by
  obtain ⟨a,b,d,ha,hb,hd',n₀,H⟩ := carleman h ht hk hne hi hr htr hg htg hβ hc hchoice hl htl hd
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (((cd_sigma hr β 1).continuousOn.pow 2).mono hi)
  intro r p t _ _ U hK F hF k hk'
  obtain ⟨n,hn,hco⟩ := Components.choose_integer hk' ha hb hd' B n₀
  have hh := H r t hK n hn
  have hu : U ⊆ V := fun _ hx => hx.1
  have ht' := h.restrict (strip.isOpen h hr r t) hu
  refine ⟨Real.exp ((n:ℝ)*Real.exp (-β*p))^2,weight R β n,sigma R β n,fun _ => (n:ℝ)*a,
    fun _ => b*(n:ℝ)^3,fun _ => d*(n:ℝ)^2,
    by positivity,cd_weight (hr.mono hu) β n,weight_law ht' (hr.mono hu) β n,?_,?_⟩
  · intro x hx ht₀
    have hb' := hB x (hK _ hx ht₀)
    change ‖sigma R β 1 x ^ 2‖ ≤ B at hb'
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hb'
    refine ⟨?_,?_,?_⟩
    · have hw := hco 1 _ one_pos le_rfl hb'
      simpa only [sigma,one_mul,one_pow,div_one,mul_assoc] using hw
    · intro hin
      exact pow_le_pow_left₀ (by positivity) (weight_mono hβ (Nat.cast_nonneg n) hin.2.2.le) _
    · intro hout
      have hr' : p ≤ R x := le_of_not_gt fun h => hout ⟨hx.1,hx.2.1,h⟩
      exact pow_le_pow_left₀ (show 0 ≤ weight R β n x by unfold weight; positivity)
        (weight_mono hβ (Nat.cast_nonneg n) hr') _
  · apply Components.total
    · intro i
      obtain ⟨h₁,h₂,h₃⟩ := hF.1 i
      exact hh _ h₁ h₂ h₃
    · intro i
      obtain ⟨h₁,h₂,h₃⟩ := hF.2 i
      exact hh _ h₁ h₂ h₃

end Regular

end Multiplier

end TruthMines.Results.MyersPerryRigidity
