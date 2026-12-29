module

public import TruthMines.Results.FiveBody.FastCharge

/-!
# From a fast reference point to the charge for an entire visit

L is half the spin magnitude at the reference point. A small change
in spin suffices. The incoming condition is used only where the labeled
binary is strictly closest, with messenger speed at least half the
reference speed. The short passage excludes exterior entry.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Real

def tripleSpin (x z y p : Space) := spin x z + spin y p

lemma spin_control {s : Set ℝ} {a L : ℝ} {P : ℝ → Space}
    (h : ‖P a‖ = 2*L) (hd : ∀ t ∈ s, ‖P t - P a‖ ≤ L) :
    ∀ t ∈ s, L ≤ ‖P t‖ ∧ ‖P t‖ ≤ 3*L := by
  intro t ht
  have he := abs_sub_le_iff.mp ((abs_norm_sub_norm_le _ _).trans (hd t ht))
  constructor <;> linarith [he.1,he.2]

theorem fast_visit {m : PairMass} {a b c t₀ v C w F L ρ q A Y Z : ℝ}
    {x y z p : ℝ → Space} {S d Q : ℝ → ℝ} {f g : ℝ → ENNReal}
    (hc : c ∈ Icc a b) (h₀ : t₀ ∈ Icc a b)
    (hw : 1 ≤ w) (hρ : 0 < ρ) (hA : 0 ≤ A) (hF : 0 ≤ F) (hL : 0 < L)
    (hv : 0 < v) (hC : 0 < C) (hwv : w ≤ C*v)
    (hK : 32*A < w*L) (hK' : 32*π*F < ρ*w*L) (hK₁ : 1 ≤ w*L)
    (hw₀ : ‖p t₀‖ = w) (hc₀ : margin m (x t₀) (y t₀) ≤ 0)
    (hcx : ContinuousOn x (Icc a b)) (hcp : ContinuousOn p (Icc a b))
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (ρ • p t) t)
    (hY : ∀ t ∈ Icc a b, ‖y t‖ ≤ Y)
    (hspin : ‖tripleSpin (x t₀) (z t₀) (y t₀) (p t₀)‖ = 2*L)
    (htorque : ∀ t ∈ Icc a b, ‖tripleSpin (x t) (z t) (y t) (p t) -
      tripleSpin (x t₀) (z t₀) (y t₀) (p t₀)‖ ≤ L)
    (he : ∀ t ∈ Icc a b, margin m (x t) (y t) ≤ 0 →
      ‖x t‖*‖p t‖^2 ≤ A ∧ ‖x t‖*‖z t‖^2 ≤ A)
    (hf : ∀ t ∈ Icc a b, margin m (x t) (y t) ≤ 0 →
      ∃ u, HasDerivAt p u t ∧ ‖u‖ ≤ F/‖y t‖^2)
    (hs : ∀ t ∈ Icc a b, HasDerivAt S (d t) t) (hd : ContinuousOn d (Icc a b))
    (hentry : S a = 2 ∨ Q a = q) (hsc : S c ≤ 1) (hqc : 4*q < Q c)
    (hz : 0 ≤ Z) (hsep : Q c - Q a ≤ Z*(c-a)) (hshort : Z * (4*Y/(ρ*w)) ≤ 3*q)
    (hwork : ∀ t ∈ Icc a b, margin m (x t) (y t) < 0 →
      f t ≤ ENNReal.ofReal (‖ρ • p t‖/‖y t‖^4/v^6))
    (hin : ∀ t ∈ Icc a b, margin m (x t) (y t) < 0 → w/2 ≤ ‖p t‖ →
      1 ≤ S t → d t < 0 → ENNReal.ofReal
        (incomingWeight (p t) ‖tripleSpin (x t) (z t) (y t) (p t)‖ * (-d t)) ≤ g t) :
    (∫⁻ t in Icc a b, f t) ≤ ENNReal.ofReal (512000*π*C^6) * ∫⁻ t in Icc a b, g t := by
  let P (t : ℝ) := tripleSpin (x t) (z t) (y t) (p t)
  have hl := spin_control (P := P) (a := t₀) hspin htorque
  have hw' : 0 < w := by linarith
  have H := fast_pass ordConnected_Icc h₀ hw' hρ hA hF hL hK hK' hw₀ hc₀ hcx hcp hy
    (fun t ht => (hl t ht).1) he hf
  have hD t ht := (H t ht).2.2.1
  have hp t ht := (H t ht).2.1.le
  have htime := (fast_segment (hc.1.trans hc.2) hw' hρ hL hw₀ hy hY hD hp).1
  have ha : S a = 2 := hentry.resolve_right fun heq => by
    have hu := hsep.trans ((mul_le_mul_of_nonneg_left
      ((by linarith [hc.2] : c-a ≤ b-a).trans htime) hz).trans hshort)
    linarith
  exact fast_charge (l := fun t => ‖P t‖) hc hw hρ hL hK₁ hv hC hwv hw₀ hy hD hp
    (fun t ht => ⟨norm_nonneg _,(hl t ht).2⟩) hs hd ha hsc
    (fun t ht => hwork t ht (H t ht).1)
    (fun t ht => hin t ht (H t ht).1 (fast_momentum hw₀ (hp t ht)).1)

end TruthMines.FiveBody
