module

public import TruthMines.ThermalPressure.Single
public import TruthMines.ThermalPressure.Selected
public import TruthMines.ThermalPressure.Prediction
public import TruthMines.ThermalPressure.Test

/-!
# Reading a family of localized contractions in sequence
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open scoped InnerProductSpace ComplexConjugate
open TruthMines.Core.InformationTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

namespace Ensemble

variable [CompleteSpace H] (R : Ensemble H I) (P : I → I → Prop) [DecidableRel P]
  {α η : ℝ}

open Measurement in
private theorem add_cell (ha : 0 ≤ α) (he : 0 ≤ η)
    (hp : ∀ i j, P i j → α * R.u i ≤ R.u j)
    (E : Measurement H X) (M : Test (R.marginal E))
    (A : H →L[ℂ] H) (hn : ‖A‖ ≤ 1)
    (hc : ∀ x y, Commute (E.op x) ((single A hn).op y)) :
    ∃ N : Test (R.marginal (E.joint (single A hn) hc)),
      2048 * M.score (R.jointLaw E) + α^2 * η * (R.selected P A - 2 * R.mass (star A) - η) ≤
        2048 * N.score (R.jointLaw (E.joint (single A hn) hc)) := by
  let F := single A hn
  let J := R.jointLaw (E.joint F hc)
  have hg (i) : ‖code i‖ ≤ 2 := (norm_code i).le
  let d : Test.Innovation (R.marginal E) (R.marginal (E.joint F hc)) :=
    { h := fun a => code a.2 - R.predict E F hc code a.1
      bound := fun a => (norm_sub_le _ _).trans (by
        linarith [hg a.2, R.predict_norm E F hc code hg a.1])
      marginal := R.marginal_joint E F hc
      center := R.predict_center E F hc code hg }
  have hm : d.coeff J = R.affinity (A - E.readout (R.predict E F hc code)) := by
    refine (R.readout_moment (E.joint F hc) d.h).trans ?_
    unfold d
    rw [E.joint_readout F hc, show F.readout code = A from single_readout A hn]
  have hb := R.predict_mass E F hc code hg
  rw [show F.readout code = A from single_readout A hn] at hb
  refine ⟨d.extend M J, ?_⟩
  have ht := d.extend_score M J (R.jointLaw E) (R.joint_reduce E F hc)
  rw [hm] at ht
  change _ ≤ 2048 * (d.extend M J).score J
  linarith [R.affinity_charge P ha he hp _ _ hb]

open Measurement

variable {Z : Type*} (A : Z → H →L[ℂ] H)

private theorem commute_effects {B D : H →L[ℂ] H} (hb : ‖B‖ ≤ 1) (hd : ‖D‖ ≤ 1)
    (h : Commute B D) (k : Commute B (star D)) (i j : Fin 4) :
    Commute ((single B hb).op i) ((single D hd).op j) := by
  apply Commute.symm
  apply commute_single hb
  · exact (commute_single hd h k j).symm
  · have e : Commute (star B) D := by
      simpa only [star_star] using k.star_star
    exact (commute_single hd e h.star_star j).symm

private theorem sequence_test (ha : 0 ≤ α) (he : 0 ≤ η)
    (hp : ∀ i j, P i j → α * R.u i ≤ R.u j)
    (hn : ∀ z, ‖A z‖ ≤ 1) (s : Finset Z)
    (hc : ∀ x ∈ s, ∀ z ∈ s, x ≠ z → Commute (A x) (A z) ∧ Commute (A x) (star (A z))) :
    ∃ (X : Type) (_inst : Fintype X) (E : Measurement H X) (M : Test (R.marginal E)),
      (∀ B : H →L[ℂ] H, (∀ z ∈ s, ∀ i, Commute ((single (A z) (hn z)).op i) B) →
        ∀ x, Commute (E.op x) B) ∧
      α^2 * η * (∑ z ∈ s, (R.selected P (A z) - 2 * R.mass (star (A z)) - η)) ≤
        2048 * M.score (R.jointLaw E) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let E : Measurement H Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
    let q := R.marginal E
    let M : Test q := ⟨fun _ _ => 1, fun _ _ => one_pos, by
      simp only [mul_one, ← Finset.mul_sum, q.total, le_refl]⟩
    refine ⟨Unit, inferInstance, E, M, fun B _ _ => Commute.one_left B, ?_⟩
    simp [M, Test.score]
  | @insert z s hz ih =>
    have hs := Finset.subset_insert z s
    obtain ⟨X, iX, E, M, hE, hM⟩ :=
      ih (fun x hx y hy => hc x (hs hx) y (hs hy))
    have hEF (x : X) (i : Fin 4) : Commute (E.op x) ((single (A z) (hn z)).op i) := by
      apply hE _ _ x
      intro y hy j
      have h := hc y (hs hy) z (Finset.mem_insert_self ..) (by rintro rfl; contradiction)
      exact commute_effects (hn y) (hn z) h.1 h.2 j i
    obtain ⟨N, hN⟩ := R.add_cell P ha he hp E M _ (hn z) hEF
    refine ⟨X × Fin 4, inferInstance, E.joint _ hEF, N, ?_, ?_⟩
    · intro B hB x
      exact (hE B (fun y hy => hB y (hs hy)) x.1).mul_left
        (hB z (Finset.mem_insert_self ..) x.2)
    rw [Finset.sum_insert hz]
    linarith

/-- For disjoint cells the *sum* of the one-way transition weights costs
entropy. No independence of the measured outcomes is required. -/
theorem selected_entropy (ha : 0 ≤ α) (he : 0 ≤ η)
    (hp : ∀ i j, P i j → α * R.u i ≤ R.u j)
    (hn : ∀ z, ‖A z‖ ≤ 1) (s : Finset Z)
    (hc : ∀ x ∈ s, ∀ z ∈ s, x ≠ z → Commute (A x) (A z) ∧ Commute (A x) (star (A z))) :
    α^2 * η * (∑ z ∈ s, (R.selected P (A z) - 2 * R.mass (star (A z)) - η)) ≤
      2048 * R.law.entropy := by
  obtain ⟨X, iX, E, M, _, hM⟩ := R.sequence_test P A ha he hp hn s hc
  exact hM.trans (mul_le_mul_of_nonneg_left (R.log_le_entropy E M.M M.pos M.total)
    (by norm_num))

end Ensemble

end TruthMines.ThermalPressure
