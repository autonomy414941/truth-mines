module

public import TruthMines.ThermalPressure.Control

/-!
# Iterating the transfer step on a fixed spectral band
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {L : ℕ} [NeZero L]

/-- Neighborhood of a local insertion after k kinetic steps, including
the last layer of spatial weights. -/
def region (k : ℕ) (s : Finset (Edge L)) : Finset (Edge L) := (shell^[k+1]) s

theorem region_next (k : ℕ) (s : Finset (Edge L)) :
    region (k+1) s = region k (shell s) := Function.iterate_succ_apply ..

theorem interval_band {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ThermalTransfer H) {p : ℕ} (hp : 0 < p) (r q : ℝ) (A : H →L[ℂ] H) :
    intervalMass T p r q A ≤ band T p r A :=
  portion_mono T (fun z => r*T.value z.1 ≤ T.value z.2 ∧ T.value z.2 ≤ q*T.value z.1)
    (Q := fun z => r*T.value z.1 ≤ T.value z.2) (fun _ hz => hz.1) hp A

private theorem expand_step {d b e ε x y m n z : ℝ} {k : ℕ} (hd : 0 ≤ d) (hb : 0 ≤ b)
    (he : (1+d+2*d*(d*b)^k)*e = ε) (h1 : x ≤ d*y + e) (h2 : n ≤ b*m + e)
    (h3 : y ≤ e + 2*(d*b)^k*n + d^k*z) :
    x ≤ ε + 2*(d*b)^(k+1)*m + d^(k+1)*z := by
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*(d*b)^k by positivity)
  rw [← he, pow_succ (d*b), pow_succ d]
  linarith [mul_le_mul_of_nonneg_left h3 hd, mul_le_mul_of_nonneg_left h4 hd]

def loss (u q : ℝ) : ℝ := (1+u)*q^2
def growth (u : ℝ) : ℝ := (1+u)^3

set_option maxHeartbeats 750000 in
/-- Forward iteration. The same constants and supports apply simultaneously
to every face, volume and spectral interval with the given upper endpoint. -/
theorem iterate_step {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (q : ℝ) (k n : ℕ) (b : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ p₀ : ℕ, ∀ (L : ℕ) [NeZero L] (s : Finset (Edge L)) (X : Op L),
      s.card ≤ n → Inside s X → Tame X b →
      ∃ W : Op L, Inside (region k s) W ∧ ‖W‖ ≤ M ∧
        ∀ p : ℕ, p₀ ≤ p → ∀ r : ℝ,
          let T := transfer 2 (cube L) hβ.le
          intervalMass T p r q (star (dress β X)) ≤
            ε + 2*(loss u q * growth u)^k * thermalSq T p (dress β X) +
              (loss u q)^k * (band T p r (star W) - 2 * thermalSq T p W) := by
  induction k generalizing n b ε with
  | zero =>
    refine ⟨max 1 (dressedCost n β b), le_max_left .., 1, ?_⟩
    intro L inst s X hs hx ht
    refine ⟨dress β X, inside_dress hx _, (tame_dress hs hx ht β).norm_le.trans (le_max_right ..),
      ?_⟩
    intro p hp r
    have h := interval_band (transfer 2 (cube L) hβ.le) hp r q (star (dress β X))
    dsimp only
    rw [pow_zero, pow_zero, mul_one, one_mul]
    linarith
  | succ k ih =>
    let d := loss u q
    let a := growth u
    have hd : 0 ≤ d := by unfold d loss; positivity
    have ha : 0 ≤ a := by unfold a growth; positivity
    let e := ε / (1+d+2*d*(d*a)^k)
    have he' : 0 < e := by unfold e; positivity
    have heq : (1+d+2*d*(d*a)^k)*e = ε := by unfold e; field_simp
    obtain ⟨b',p₁,h₁⟩ := step_estimates hβ hu he' n b
    obtain ⟨M,hM,p₂,h₂⟩ := ih (n*321) b' he'
    refine ⟨M,hM,max p₁ p₂,?_⟩
    intro L inst s X hs hx ht
    obtain ⟨Y,hy,hY,hs₁⟩ := h₁ L s X hs hx ht
    obtain ⟨W,hw,hW,hs₂⟩ := h₂ L (shell s) Y
      ((shell_card s).trans (Nat.mul_le_mul_right _ hs)) hy hY
    rw [region_next]
    refine ⟨W,hw,hW,?_⟩
    intro p hp r
    obtain ⟨hP,hR⟩ := hs₁ p (by omega) r q
    exact expand_step hd ha heq hP hR (hs₂ p (by omega) r)

end TruthMines.ThermalPressure
