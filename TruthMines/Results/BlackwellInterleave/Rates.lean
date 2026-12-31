module

public import TruthMines.Results.BlackwellInterleave.Interleave
public import TruthMines.Results.BlackwellCorner.Rectangle

/-!
# From the interleaved layout to an operational rate

Open the independent rectangle by testing noncentrality. A zero
leaves exactly the source treated by the two rearrangements. Combine
the positive total score with its reflection and use the minimum-time
argument to discharge all supplementary messages.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

private abbrev Root := Opening.Rect Hub Thin Big Unit

private def opening : Root → Bool := Opening.test

private theorem start_gain :
    ∃ d : ℝ, 0 < d ∧ Profit (Prod.fst : Root → _) Prod.snd d := by
  obtain ⟨e,hl,hr⟩ := Opening.zero_views (U := Hub) (T := Thin) (D := Big) (K := Unit)
  let a : Bend × Unit ≃ Bend := ⟨Prod.fst,fun z ↦ (z,()),fun _ ↦ rfl,fun _ ↦ rfl⟩
  have ha : Same a (mark Unit lx) lx := by
    intro w v
    simp [mark,a,Prod.map]
  have hb : Same a (forget Unit ly) ly := fun _ _ ↦ Iff.rfl
  have hz : Nonempty {w // opening w = false} := Nonempty.map e inferInstance
  let k (i : Bool) : ℝ := if i then 0 else 0.0446255
  have hp (i : Bool) (hi : Nonempty {w // opening w = i}) :
      Profit (piece opening i Prod.fst) (piece opening i Prod.snd) (k i) := by
    cases i
    · exact (bend_profit.relabel ha hb).relabel hl.symm hr.symm
    · exact Profit.inst (Profit.zero ((joint_rectangle _ _).on_piece opening true))
  have hg := Profit.query opening (fun z ↦ !central z.1) (fun z ↦ !central z) (fun _ ↦ rfl) hp
  have hm : mass Root = 841 := by norm_num [Root,Opening.Rect,Letter,Big,Hub,Thin,mass]
  have he : portion (fun w ↦ opening w = false) = 441/841 := by
    have hh := Pairs.portion_equiv (fun w ↦ opening w = false) e
    rw [hm,mass_prod,bend_size,show mass Unit = 1 by simp [mass]] at hh
    linarith
  have hc : avg (k ∘ opening) = 441/841 * 0.0446255 := by
    rw [← portion_average,Fintype.sum_bool,he]
    simp [k]
  have h₁ := Opening.left_info (U := Hub) (T := Thin) (D := Big) (K := Unit)
  have h₂ := Opening.right_info (U := Hub) (T := Thin) (D := Big) (K := Unit)
  unfold info at h₁ h₂
  rw [← Fintype.card_mul_expect,show (Fintype.card Root : ℝ) = 841 from hm,
    ← show opening = Opening.test by rfl] at h₁ h₂
  norm_num [mass,Big,Thin,Hub] at h₁ h₂
  refine ⟨_,profitable,hg.mono ?_⟩
  rw [hc]
  linarith

private theorem reflect {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {d : ℝ} (hd : 0 < d) (h : Profit (Prod.fst : A × B → A) Prod.snd d) :
    Rates target target 1 := by
  obtain ⟨t,r,s,ht,hg,hs⟩ := h
  let e : (A × B) × (B × A) ≃ (A × B) × (A × B) :=
    ⟨fun z ↦ ((z.1.1,z.2.1),(z.2.2,z.1.2)),
      fun z ↦ ((z.1.1,z.2.2),(z.1.2,z.2.1)),fun _ ↦ rfl,fun _ ↦ rfl⟩
  have he : Gain refPoint (Prod.fst : (A × B) × (B × A) → _) Prod.snd (t+t) (r+s) (s+r) :=
    (hg.product (flip_gain hg)).relabel (e := e) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
  let u := (r+s)/target
  have hu : t+t < u := by
    apply (lt_div_iff₀ target_pos).mpr
    unfold toll at hs
    linarith
  have heq : u*target = r+s := div_mul_cancel₀ _ target_pos.ne'
  exact bootstrap ((add_nonneg ht ht).trans_lt hu)
    (he.mono hu.le heq.le (heq.trans (add_comm _ _)).le)

theorem rates : Rates target target 1 := by
  obtain ⟨d,hd,h⟩ := start_gain
  exact reflect hd h

end TruthMines.BMC.Corner.Interleave
