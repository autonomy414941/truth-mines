module

public import TruthMines.Results.WilsonElectricTail.Witness

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

def pledge (b : ℝ) (n : ℕ) :=
  Real.exp (-4*b - b^2/8) * ((b^n / n.factorial) / ((n : ℝ)+1)^7)

theorem probe_lower {b : ℝ} (hb : 0 < b) (n : ℕ) :
    pledge b n ^ 2 ≤ ∫ s, probe (b/2) n s ^ 2 ∂ds := by
  obtain ⟨m,hm,h⟩ := allocation hb n
  apply le_trans _ (witness_le _ _ m hm)
  apply pow_le_pow_left₀ (by unfold pledge; positivity)
  let t := Real.exp (-b - b^2/32)
  have he : Real.exp (-4*b - b^2/8) = ∏ _i : Fin 4, t := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    unfold t
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  have ha (i : Fin 4) : t * mainTerm (b/2) (m i) ≤ alpha (b/2) (m i) := by
    rw [alpha_eval (half_pos hb)]
    have hc := (half_pos hb).le
    apply le_trans _ (mul_le_mul (coeff_zero_ge hc) (ratio_lower hc (m i))
      (by unfold mainTerm; positivity) (wilsonCharacterCoeff_pos 0 (half_pos hb)).le)
    unfold t
    rw [← mul_assoc, ← Real.exp_add, show -2*(b/2) + -((b/2)^2/8) = -b - b^2/32 by ring]
  unfold pledge
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
  rw [he, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (by intros; unfold t mainTerm; positivity) fun i _ => ha i

/-- Remove only the two weights linking the measured bond to the adjacent
time slices. Their exterior neighbors are still integrated. -/
def reduced {X : Type} (b : ℝ) (n : ℕ) (F : Frame X) (l r : X) (u : Star) : ℝ :=
  outer b F l r u.1 u.2.2 *
    (((n : ℝ)+1) * χ n (u.2.1.1 * u.2.1.2⁻¹) *
      (fan (b/2) u.1 u.2.1.1 * fan (b/2) u.1 u.2.1.2))

variable {X : Type}

theorem reduced_slice (b : ℝ) (n : ℕ) (F : Frame X) (l r : X) (s : Space) :
    (∫ p : Ends × Ends, reduced b n F l r (s,p) ∂de.prod de) =
      (∫ t, outer b F l r s t ∂de) *
        project n (bouquet (b/2) s) (bouquet (b/2) s) := by
  unfold reduced
  simp only
  simp_rw [mul_comm (outer b F l r s _)]
  rw [integral_prod_mul (fun x : Ends => ((n : ℝ)+1) * χ n (x.1*x.2⁻¹) *
    (fan (b/2) s x.1 * fan (b/2) s x.2)) (outer b F l r s), mul_comm]
  simp_rw [mul_assoc ((n : ℝ)+1), integral_const_mul]
  rfl

end TruthMines.Results.WilsonElectricTail
