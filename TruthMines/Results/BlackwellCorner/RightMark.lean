module

public import TruthMines.Results.BlackwellCorner.Pairs

/-!
# Which groups carry a query?

The two marked positions have independent fair right bits. Disclose
whether there is exactly one right one. This event has probability
one half even after the left choice is fixed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical

namespace Pairs

variable {M : Type}

abbrev Double (M : Type) := Choice M × (Bool → Bool)

def seen (w : Double M) (i : Slot M) : Bool :=
  Sum.elim w.2 (fun _ ↦ false) ((order w.1).symm i)

theorem at_mark (w : Double M) (b : Bool) : seen w (pos w.1 b) = w.2 b := by
  simp [seen,pos]

theorem double_joint : Joint (Prod.fst : Double M → Choice M) seen := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain ⟨rfl,hb⟩ := Prod.mk.inj (show (i,seen (i,a)) = (j,seen (j,b)) from h)
  refine Prod.ext rfl (funext fun l ↦ ?_)
  exact ((at_mark (i,a) l).symm.trans (congrFun hb (pos i l))).trans (at_mark (i,b) l)

def one (w : Double M) : Bool := w.2 true != w.2 false

def embed (w : Single M) : Double M := (w.1,fun b ↦ decide (b = w.2))

theorem seen_embed (w : Single M) (i : Slot M) :
    seen (embed w) i = true ↔ i = atPos w := by
  obtain ⟨j,rfl⟩ := (order w.1).surjective i
  cases j with
  | inl b => simp [seen,embed,atPos,pos]
  | inr m => simp [seen,embed,atPos,pos]

theorem embed_one (w : Single M) : one (embed w) = true := by
  rcases w with ⟨_,(_|_)⟩ <;> rfl

private def singleMap : Single M ≃ {w : Double M // one w = true} :=
  branchEquiv embed (by
    intro w z e
    have hh := congrArg seen e
    have hp : atPos w = atPos z := (seen_embed z (atPos w)).mp
      ((congrFun hh (atPos w)).symm.trans ((seen_embed w _).mpr rfl))
    exact single_joint (Prod.ext (show w.1 = z.1 from congrArg (@Prod.fst (Choice M) (Bool → Bool)) e) hp)) embed_one (by
    rintro ⟨c,u⟩ h
    refine ⟨(c,u true),Prod.ext rfl (funext ?_)⟩
    change (u true != u false) = true at h
    intro b
    change decide (b = u true) = u b
    cases b <;> cases ht : u true <;> cases hf : u false <;> simp_all)

private theorem same_seen :
    Same (singleMap (M := M)) atPos (piece one true seen) := by
  intro w z
  change atPos w = atPos z ↔ seen (embed w) = seen (embed z)
  constructor
  · intro h
    funext i
    exact Bool.eq_iff_iff.mpr (by rw [seen_embed,seen_embed,h])
  · intro h
    exact (seen_embed z (atPos w)).mp ((congrFun h (atPos w)).symm.trans
      ((seen_embed w _).mpr rfl))

variable [Fintype M]

private theorem local_one : Local (seen (M := M)) one := by
  have hw (w : Double M) :
      weight (fun i ↦ seen w i = true) = 1 ↔ one w = true := by
    rw [← weight_comp (fun i ↦ seen w i = true) (order w.1),weight_sum,
      Fintype.sum_sum_type]
    simp only [Function.comp_apply,seen,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    rw [Fintype.sum_bool]
    simp only [one, Bool.false_eq_true,↓reduceIte,sum_const_zero,add_zero]
    cases w.2 true <;> cases w.2 false <;> decide
  intro w v h
  exact Bool.eq_iff_iff.mpr (by rw [← hw,← hw,h])

omit [Fintype M] in
theorem portion_equiv {Ω Γ : Type} [Fintype Ω] [Fintype Γ] (f : Ω → Prop)
    (e : Γ ≃ Subtype f) : mass Ω * portion f = mass Γ := by
  rw [mass_portion,← mass_equiv e]

private theorem frequency : portion (fun w : Double M ↦ one w = true) = 1/2 := by
  apply mul_left_cancel₀ (mass_pos (Double M)).ne'
  rw [portion_equiv _ singleMap]
  simp [mass,Double,Single]
  ring

theorem both_bits [Nonempty M] (P : Point) :
    Gain P (Prod.fst : Double M → Choice M) seen (1/2)
      (ahead (mass M)/2) (back (mass M)/2) := by
  let priceAt (a : ℝ) (i : Bool) := if i then a else 0
  have hg := freeR (P := P) (x := Prod.fst) (u := priceAt 1)
    (l := priceAt (ahead (mass M))) (m := priceAt (back (mass M)))
    (local_one (M := M)) (by
      intro i hi
      cases i with
      | false => exact Gain.inst (finish_direct P (double_joint.on_piece one false))
      | true =>
        have hs : Same (singleMap (M := M)) Prod.fst (piece one true Prod.fst) :=
          fun _ _ ↦ Iff.rfl
        exact Gain.inst ((single P).relabel hs.symm same_seen.symm))
  simp only [Fintype.sum_bool,priceAt,↓reduceIte,Bool.false_eq_true,mul_zero,
    add_zero,frequency,mul_one] at hg
  exact hg.mono le_rfl (by linarith) (by linarith)

end Pairs

end TruthMines.BMC.Corner
