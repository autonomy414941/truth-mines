module

public import TruthMines.Results.BlackwellSharp.Shares

/-!
# Pooling the right bits by weight

Only the number of right ones in k slots is publicly disclosed. The
remaining entropy, averaged over that disclosure, is at least k ln 2
minus ln(k+1). The slot alphabet and tape length are independent of
the rate of the exceptional rows.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

namespace Shares

variable {T : Type} {k : ℕ} {m : Fin (k+1)}

theorem log_bits (k : ℕ) : log (mass (Bits k)) = k * log 2 := by
  simp [mass,Bits,Word,log_pow]

theorem post_eq (m : Fin (k+1)) :
    posterior id size m = H (id : Slice m → _) := by
  unfold posterior
  refine (H.inst (s₂ := inferInstance) _).trans ?_
  apply H.same
  intro u v
  exact Subtype.ext_iff.symm

theorem pooled (k : ℕ) :
    k * log 2 - log (k+1) ≤ avg (posterior id (size (k := k)) ∘ size) := by
  have hh := H.loss (id : Bits k → _) size
  rw [H.uniform Function.injective_id,log_bits,show mass (Fin (k+1)) = k+1 by simp [mass]] at hh
  exact (le_add_of_nonneg_right (avg_nonneg (surprise_nonneg size id))).trans hh

variable {I U V : Type} [Fintype I] [DecidableEq I] [Fintype U] [Fintype V]
  [Nonempty I] [Nonempty U] [Nonempty V] {q β : ℝ} {P : Point} {n : ℕ}

theorem slice_gain [Nonempty (Slice m)] (he : q = 1/mass I) (hl : q ≤ 1/8)
    (hn : k*log 2 ≤ offset q n) :
    Use (offer I U V) P (Prod.fst : Table (Word (Mask I) n) k × Slice m → _) view
      (value q 0 (posterior id size m)) := by
  have hq : 0 < q := he ▸ one_div_pos.mpr (mass_pos I)
  rw [post_eq]
  by_cases hm : 0 < m.val
  · have hb : log (mass (Slice m)) ≤ offset q (0+n) := by
      rw [zero_add]
      refine le_trans ?_ hn
      rw [← log_bits]
      exact log_le_log (mass_pos _) (Nat.cast_le.mpr (Fintype.card_subtype_le _))
    exact Use.project (returns I U V (Slice m) P he hl n 0 hb (Slice m) id)
      joint (covers hm) left_full (right_full hm)
  · have hh (u : Slice m) : ones u.val = ∅ :=
      card_eq_zero.mp ((size_ones u).trans (Nat.eq_zero_of_not_pos hm))
    have hz : H (id : Slice m → _) = 0 := H.const _ (fun u v ↦
      Subtype.ext (ones_inj ((hh u).trans (hh v).symm)))
    rw [hz,value_zero hq (offset_pos hq _).le]
    exact Use.zero _ _ joint

abbrev Draw (T : Type) (k : ℕ) := Table T k × Bits k

def read [AddCommGroup T] (w : Draw T k) := (w.2,visible w.2 w.1)

theorem read_joint [AddCommGroup T] : Joint (Prod.fst : Draw T k → _) read :=
  fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1

def flag (w : Draw T k) : Fin (k+1) := size w.2

private def reveal (T : Type) (m : Fin (k+1)) :
    {w : Draw T k // flag w = m} ≃ Table T k × Slice m where
  toFun w := (w.val.1,⟨w.val.2,w.property⟩)
  invFun v := ⟨(v.1,v.2.val),v.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem draw_gain (he : q = 1/mass I) (hl : q ≤ 1/8)
    (hn : k*log 2 ≤ offset q n) (hb : 0 ≤ β)
    (hb' : charge q * (k*β) ≤ k*log 2 - log (k+1) - offset q 0) :
    Use (offer I U V) P (Prod.fst : Draw (Word (Mask I) n) k → _) read (k*β) := by
  have hq : 0 < q := he ▸ one_div_pos.mpr (mass_pos I)
  let g (m : Fin (k+1)) := value q 0 (posterior id size m)
  have he' : avg (g ∘ (flag (T := Word (Mask I) n))) = avg (g ∘ size) := by
    rw [avg_prod]
    exact avg_const (α := Table (Word (Mask I) n) k) (avg (g ∘ size))
  have hs : k*β ≤ avg (g ∘ (flag (T := Word (Mask I) n))) := by
    rw [he']
    apply le_of_mul_le_mul_left _ (charge_pos hq)
    have hh := avg_mono (fun b : Bits k ↦ value_bound hq 0 (posterior id size (size b)))
    rw [avg_sub _ (fun _ ↦ offset q 0),avg_const,avg_const_mul] at hh
    exact hb'.trans ((sub_le_sub (pooled k) le_rfl).trans hh)
  apply Use.thin _ read_joint (by positivity) hs
  apply right_split (g := g) (f := flag) (fun _ _ h ↦ congrArg size (Prod.mk.inj h).1)
  intro m hm
  have hne : Nonempty (Slice m) := hm.map (fun w ↦ ((reveal _ m) w).2)
  apply Use.inst
  apply Use.relabel (slice_gain he hl hn) (e := reveal _ m) (fun _ _ ↦ Iff.rfl)
  intro u v
  simp [piece,branch,view,reveal,Subtype.ext_iff]

end Shares

end TruthMines.BMC.Corner.Sharp
