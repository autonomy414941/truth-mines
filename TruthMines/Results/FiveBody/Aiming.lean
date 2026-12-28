module

public import TruthMines.Results.FiveBody.Flight
public import TruthMines.Results.FiveBody.Messenger

/-!
# Backward near encounter implies a tube in messenger momentum

X and u are relative position and velocity of an exterior single and
the triple center at the time of observation. Both velocities, u and
the velocity represented by p, use the backward time orientation.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open NormedSpace

def aimed (X u p : Space) (lam J : ℝ) : Prop :=
  ‖spin (normalize X) p - spin (normalize X) ((-lam⁻¹) • u)‖ ≤ J

lemma aimed_of_approach {X u p : Space} {lam Q U E t : ℝ} (hlam : lam ≠ 0)
    (hQ : 0 < Q) (_hU : 0 < U) (hE : 0 ≤ E) (he : 2*E ≤ Q)
    (hX : Q ≤ ‖X‖) (hu : ‖u + lam • p‖ ≤ U) (ht : 0 ≤ t)
    (ha : ‖X + t • (u + lam • p)‖ ≤ E) :
    aimed X u p lam (2*E*U/(Q*|lam|)) := by
  have hn := norm_pos_iff.mp (hQ.trans_le hX)
  have hlo : Q ≤ 2*t*U := by
    have hh := norm_sub_norm_le X (X + t • (u + lam • p))
    rw [sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at hh
    linarith [mul_le_mul_of_nonneg_left hu ht]
  have ht' : 0 < t := ht.lt_of_ne (by rintro rfl; simp at hlo; linarith)
  have hb : ‖X - t • (-u + (-lam) • p)‖ ≤ E := by
    simpa only [neg_smul, ← neg_add, smul_neg, sub_neg_eq_add] using ha
  have h := aim_of_flight hn (neg_ne_zero.mpr hlam) ht' hb
  rw [inv_neg,neg_neg,smul_neg,← neg_smul,abs_neg] at h
  refine h.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he' := mul_le_mul_of_nonneg_left hlo (mul_nonneg hE (abs_nonneg lam))
  linarith only [he']

lemma aim_from_motion {A B D Q U T t : ℝ} {Y : Motion} {X u p : Space} {lam : ℝ}
    (hlam : lam ≠ 0) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hQ : 0 < Q) (hU : 0 < U) (he : 2*(B + T^2*A + D) ≤ Q)
    (hX : Q ≤ ‖X‖) (hu : ‖Y.u 0‖ ≤ U) (hY : ‖X - Y.q 0‖ ≤ B)
    (hvel : Y.u 0 = u + lam • p) (ht : t ∈ Icc 0 T)
    (hmove : ∀ s ∈ Icc 0 t, Y.Controlled s A) (hnear : ‖Y.q t‖ ≤ D) :
    aimed X u p lam (2*(B + T^2*A + D)*U/(Q*|lam|)) := by
  refine aimed_of_approach hlam hQ hU (by positivity) he hX (by rwa [← hvel]) ht.1 ?_
  have hd := Motion.free_error hA ht hmove
  rw [← hvel,show X + t • Y.u 0 =
    ((X-Y.q 0) - (Y.q t - (Y.q 0 + t • Y.u 0))) + Y.q t by abel]
  exact (norm_add_le _ _).trans (add_le_add (norm_sub_le_of_le hY hd) hnear)

namespace PairMass
variable (m : PairMass)

/-- Relative velocity to the second group from the viewpoint of a single.
Here the two groups are the inner binary and messenger respectively. -/
lemma messenger_velocity (u b c : Space) :
    u - c = u - m.center b c + (-(1/m.b)) • (m.μ • (c-b)) := by
  have he : -(1/m.b) * m.μ = m.r := by
    have := m.hb
    unfold r μ
    field_simp
  rw [smul_smul,he,particle_two]

lemma binary_velocity (u b c : Space) :
    u - b = u - m.center b c + (1/m.a) • (m.μ • (c-b)) := by
  have he : 1/m.a * m.μ = m.l := by
    have := m.ha
    unfold l μ
    field_simp
  rw [smul_smul,he,particle_one]

end PairMass
end TruthMines.FiveBody
