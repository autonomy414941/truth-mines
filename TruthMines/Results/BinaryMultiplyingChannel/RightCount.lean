module

public import TruthMines.Results.BinaryMultiplyingChannel.Triples
public import TruthMines.Results.BinaryMultiplyingChannel.Rectangle

/-!
# Disclosing the right heavy count

There are zero, one or two right heavy symbols in a group. With zero, the
left terminal discloses its heavy position, leaving two ordinary gaps.
With two, direct compression suffices. The middle case is treated separately.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset
open scoped Classical

variable {U T D : Type}

def number (z : Triple U T D) : Fin 3 :=
  match z.2.2.1, z.2.2.2 with
  | .inr _, .inr _ => 0
  | .inl _, .inl _ => 2
  | _, _ => 1

private theorem number_eq (z : Triple U T D) :
    (number z).val = weight ((fun a ↦ wide a = true) ∘ ay z) := by
  rcases z with ⟨i, a, b | c, d | e⟩ <;> rw [ay, weave_weight] <;> simp [ny, wide, number]

private theorem number_local : Local (ay : Triple U T D → _) number := by
  intro w v hw
  apply Fin.ext
  rw [number_eq, number_eq, hw]

private abbrev Zero (U T D : Type) := {z : Triple U T D // number z = 0}

private def pos (w : Zero U T D) : Fin 3 := w.val.1

private def place (i : Fin 3) (z : (D × U) × Gap U T × Gap U T) : Zero U T D :=
  ⟨(i, z.1, .inr z.2.1, .inr z.2.2), rfl⟩

private def putGaps (i : Fin 3) :
    (D × U) × Gap U T × Gap U T ≃ {w : Zero U T D // pos w = i} :=
  branchEquiv (place i)
    (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ he; simpa [place] using congrArg Subtype.val he)
    (fun _ ↦ rfl) (by
      rintro ⟨⟨j, a, b | c, d | e⟩, h⟩ hj <;> try simp [number] at h
      exact ⟨(a, c, e), by rw [← hj]; rfl⟩)

variable [Fintype U] [Fintype T] [Fintype D] [Nonempty U] [Nonempty T] [Nonempty D]

private theorem two_gaps (i : Fin 3) :
    2 * (mass D * mass U) * mass (Gap U T) * baseGain (mass U) (mass T) ≤
      total (piece pos i (piece number 0 (ax : Triple U T D → _)))
        (piece pos i (piece number 0 ay)) := by
  let a := Prod.map (Prod.fst : D × U → _) (Prod.map (gx : Gap U T → _) (gx : Gap U T → _))
  let b := Prod.map (Prod.snd : D × U → _) (Prod.map (gy : Gap U T → _) (gy : Gap U T → _))
  have he : total a b = total (piece pos i (piece number 0 (ax : Triple U T D → _)))
      (piece pos i (piece number 0 ay)) := by
    apply total_congr (putGaps i)
    · rintro ⟨⟨p, q⟩, v, w⟩ ⟨⟨r, s⟩, t, u⟩
      change a _ = a _ ↔ ax (i, (p, q), .inr v, .inr w) = ax (i, (r, s), .inr t, .inr u)
      simp [a, Prod.map, ax, nx]
    · rintro ⟨⟨p, q⟩, v, w⟩ ⟨⟨r, s⟩, t, u⟩
      change b _ = b _ ↔ ay (i, (p, q), .inr v, .inr w) = ay (i, (r, s), .inr t, .inr u)
      simp [b, Prod.map, ay, ny, weave_eq]
  have hc : 2 * credit (gx : Gap U T → _) gy ≤ credit a b := by
    have hh := (joint_rectangle D U).product_credit
      ((joint_gap (U := U) (T := T)).product (joint_gap (U := U) (T := T)))
    rw [rectangle_credit, zero_add] at hh
    rw [two_mul]
    exact (joint_gap.product_credit joint_gap).trans hh
  rw [← he, total, mass_prod, mass_prod D, mass_prod]
  have hg := gap_bound (U := U) (T := T)
  unfold total at hg
  have hp := mass_pos (D × U)
  rw [mass_prod] at hp
  have hq := mass_pos (Gap U T)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  linarith [mul_le_mul_of_nonneg_left hg (mul_pos hp hq).le]

private theorem zero_bound :
    6 * (mass D * mass U) * mass (Gap U T) * baseGain (mass U) (mass T) ≤
      total (piece number 0 (ax : Triple U T D → _)) (piece number 0 ay) := by
  have hl : Local (piece number 0 (ax : Triple U T D → _)) pos :=
    fun _ _ he ↦ congrArg (fun z : Fin 3 × D × (T ⊕ U) × (T ⊕ U) ↦ z.1) he
  refine le_trans ?_ ((joint_triple.on_piece number 0).free pos hl)
  rw [Fin.sum_univ_three]
  linarith [two_gaps (U := U) (T := T) (D := D) 0, two_gaps (U := U) (T := T) (D := D) 1,
    two_gaps (U := U) (T := T) (D := D) 2]

theorem triple_split :
    6 * (mass D * mass U) * mass (Gap U T) * baseGain (mass U) (mass T) +
      total (piece number 1 (ax : Triple U T D → _)) (piece number 1 ay) ≤
      total (ax : Triple U T D → _) ay := by
  refine le_trans ?_ (joint_triple.free_right number number_local)
  rw [Fin.sum_univ_three]
  exact (add_le_add_left zero_bound _).trans
    (le_add_of_nonneg_right ((joint_triple.on_piece number 2).nonneg))

end TruthMines.BMC
