module

public import TruthMines.SpinResonance.Elimination
public import TruthMines.SpinResonance.Gram

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def target (v w : ℕ → ℝ) (n : ℕ) (E : ℝ) : ℝ :=
  E + shift v E n + shift w E (buffer n)

variable {H : F →ₗ[ℝ] F} {x z : ℕ → F} {v w : ℕ → ℝ} {n : ℕ} {W E D : ℝ}

/-- Join two eliminated chains at the well. Only its diagonal entry
must be tuned, to a fraction of the tunneling amplitude. -/
theorem well_transport (hW : 512 ≤ W) (hE : E ∈ Set.Icc (-2 : ℝ) 2)
    (hv : ∀ i < n, 256 ≤ v i ∧ v i ≤ W)
    (hw : ∀ i < buffer n, W / 2 ≤ w i)
    (S : Segment H x v n) (R : Segment H z w (buffer n))
    (h0 : z 0 = x 0) (hH : H (x 0) = D • x 0 - x 1 - z 1)
    (hD : |D - target v w n E| ≤ coupling v n / 128) :
    ∃ u, Transport H E (x 0) (x (n+1)) u := by
  let L : F →ₗ[ℝ] F := E • LinearMap.id - H
  obtain ⟨p,hp,hx⟩ := S.eliminate hE.2 (fun i hi => (hv i hi).1)
  obtain ⟨q,hq,hz⟩ := R.eliminate hE.2 (fun i hi => by linarith [hw i hi])
  rw [h0] at hz
  have ha := through_pos v E n
  have hc := coupling_le (fun i hi => (hv i hi).1) hE.1
  have hb := leakage_small hW hE.2 hv hw
  refine ⟨x 0 - (p + q), ?_, through v E n, ha, ?_⟩
  · rw [sub_sub_cancel_left, norm_neg]
    linarith [norm_add_le p q]
  · have key : L (x 0 - (p + q)) - through v E n • x (n+1) =
        -(D - target v w n E) • x 0 + through w E (buffer n) • z (buffer n + 1) := by
      have hh : L (x 0) = E • x 0 - (D • x 0 - x 1 - z 1) := by simp [L, hH]
      rw [map_sub, map_add, hh, hx, hz]
      unfold L target
      module
    rw [key]
    apply le_trans (norm_add_le _ _)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_of_pos (through_pos _ _ _)]
    have h₁ := mul_le_of_le_one_right (abs_nonneg (D - target v w n E)) (S.size 0 (by omega))
    have h₂ := mul_le_of_le_one_right (through_pos w E (buffer n)).le (R.size _ le_rfl)
    linarith

end TruthMines.SpinResonance
