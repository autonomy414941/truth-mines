module

public import TruthMines.Results.Sandglass.Projection

/-!
# Charging the first message to its difference

Distinct first messages use disjoint sets of possible differences.
For each fixed first message, the global law of the difference
restricted to its outputs can therefore be normalized by multiplying
by the size of the first family. This predictor works under every
conditional distribution of the second message.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

namespace Scaled

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {X : Side I A} {Y : Side I B} (h : Scaled X Y)

def difference (X : Side I A) (Y : Side I B) (z : A × B) := cut X Y z.1 z.2

private def prediction (a : A) (d : Finset I) : ℝ :=
  if ∃ b, cut X Y a b = d then
    h.joint.cell (difference X Y) d * Fintype.card A else 0

omit [Nonempty B] in
private theorem normalized (hx : Recovers X Y) (a : A) : ∑ d, h.prediction a d = 1 := by
  let F (d : Finset I) : ℝ := if ∃ b, cut X Y a b = d then Fintype.card A else 0
  have he (z : A × B) : F (difference X Y z) = if a = z.1 then (Fintype.card A : ℝ) else 0 := by
    have hh : (∃ b, cut X Y a b = difference X Y z) ↔ a = z.1 := by
      constructor
      · rintro ⟨b,hb⟩
        exact hx a b z.1 z.2 hb
      · exact fun h ↦ ⟨z.2,by rw [h]; rfl⟩
    simp [F,hh]
  calc
    _ = (h.joint.observe (difference X Y)).mean F := by
      apply sum_congr rfl
      intro d _
      simp [Law.observe,F,prediction,mul_ite]
    _ = h.joint.mean (fun z ↦ F (difference X Y z)) := h.joint.mean_observe _ _
    _ = 1 := by
      simp_rw [he]
      rw [h.first_mean (fun a' ↦ if a = a' then (Fintype.card A : ℝ) else 0)]
      simp [Law.mean,Law.uniform,mul_ite,Fintype.card_ne_zero]

omit [Nonempty B] in
private theorem pack_row (hx : Recovers X Y) (a : A) (q : Law B) :
    log (Fintype.card A) + q.info (cut X Y a) ≤
      q.mean (fun b ↦ -log (h.joint.cell (difference X Y) (cut X Y a b))) := by
  have hp (b : B) : 0 < h.joint.cell (difference X Y) (cut X Y a b) :=
    h.joint.cell_pos (difference X Y) (h.joint_pos a b)
  have he (b : B) : h.prediction a (cut X Y a b) =
      h.joint.cell (difference X Y) (cut X Y a b) * Fintype.card A := by
    exact ite_eq_left (show ∃ b', cut X Y a b' = cut X Y a b from ⟨_,rfl⟩)
  have hh := q.code (cut X Y a) (h.prediction a) (fun d ↦ by
    unfold prediction
    split
    · exact mul_nonneg (h.joint.cell_nonneg _ _) (by positivity)
    · exact le_rfl) (h.normalized hx a).le
    (fun b _ ↦ by rw [he]; exact mul_pos (hp _) (by positivity))
  simp_rw [he,fun b ↦ log_mul (hp b).ne' (show (Fintype.card A : ℝ) ≠ 0 by positivity),neg_add] at hh
  rw [Law.add,Law.const] at hh
  linarith

theorem packed (hx : Recovers X Y) :
    log (Fintype.card A) + h.shown ≤ ∑ i, binEntropy (h.diff i) := by
  have hh : log (Fintype.card A) + h.shown ≤ h.joint.info (difference X Y) := by
    unfold shown
    refine le_trans ?_ (h.mixture (fun a b ↦ -log (h.joint.cell (difference X Y) (cut X Y a b)))).le
    have move (p : Law (Finset I)) (f : Finset I → ℝ) :
        log (Fintype.card A) + p.mean f = p.mean (fun c ↦ log (Fintype.card A) + f c) := by
      rw [Law.add,Law.const]
    rw [move]
    apply h.mask.mono
    intro c _
    have hj := (X.given c).mono (fun a _ ↦ h.pack_row hx a (Y.given c))
    rwa [Law.add,Law.const] at hj
  refine hh.trans ((h.joint.info_le_bits _).trans_eq ?_)
  apply sum_congr rfl
  intro i _
  rw [h.diff_eq]
  change binEntropy _ = binEntropy (h.joint.mean (fun z ↦ hit i (difference X Y z)))
  rw [Law.mean_hit,binEntropy_one_sub]

end Scaled

end TruthMines.Sandglass
