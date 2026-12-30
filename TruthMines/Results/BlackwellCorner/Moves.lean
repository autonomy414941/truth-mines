module

public import TruthMines.Results.BlackwellCorner.Compression

/-!
# Information earned by public observations

After both parties learn a flag, the remaining direct-compression
cost drops by its conditional information. Local disclosures match
this drop. A common AND costs one channel use.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω X Y J : Type} [Fintype Ω] {P : Point}
  {x : Ω → X} {y : Ω → Y} {f : Ω → J} {t r s : ℝ}

def Gain (P : Point) (x : Ω → X) (y : Ω → Y) (t r s : ℝ) : Prop :=
  Finish P x y t (r - avg (logCount y)) (s - avg (logCount x))

theorem Gain.mono {t' r' s' : ℝ} (h : Gain P x y t r s) (ht : t ≤ t')
    (hr : r' ≤ r) (hs : s' ≤ s) : Gain P x y t' r' s' :=
  Deal.mono h ht (by linarith) (by linarith)

theorem Gain.close (h : ∀ ε : ℝ, 0 < ε → Gain P x y (t+ε) (r-ε) (s-ε)) :
    Gain P x y t r s :=
  Deal.close fun ε hε ↦ Deal.mono (h ε hε) le_rfl (by linarith) (by linarith)

theorem paid (P : Point) (x : Ω → X) (y : Ω → Y) (f : Ω → Bool)
    (u : X → Bool) (v : Y → Bool) (hf : ∀ w, (u (x w) && v (y w)) = f w) :
    Deal P (fun n ↦ block n x) (fun n ↦ block n y) (state x f) (state y f) 1 0 0 := by
  apply Trade.deal
  apply Trade.of_within
  intro t ht ε hε
  filter_upwards with n
  have hh := talk_word n (fun a : Word X n ↦ u ∘ a) (fun b : Word Y n ↦ v ∘ b)
  refine ⟨n,by simpa using mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg n),
    (does_exact (hh.post Prod.mk Prod.mk) ?_ ?_).mono le_rfl hε.le⟩
  all_goals intro w; ext i <;> simp [state, block, both, hf]

private def blank (_ : Unit) : Unit := ()

private theorem silent : avg (surprise blank blank) = 0 := by
  have hh : Local blank blank := fun _ _ h ↦ h
  have he := hh.info_zero
  rw [Fintype.expect_eq_sum_div_card, ← show info blank blank = ∑ w, surprise blank blank w from rfl, he, zero_div]

variable [Nonempty Ω]

omit [Nonempty Ω] in
private theorem uniformL (n : ℕ) :
    Uniform (fun w : Word Ω n ↦ (w,fun _ : Fin n ↦ ())) := by
  intro g
  exact avg_equiv
    (show Word Ω n ≃ Word Ω n × Word Unit n from
      ⟨fun w ↦ (w,fun _ ↦ ()),Prod.fst, fun _ ↦ rfl, fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)⟩)
    _ _ (fun _ ↦ rfl)

omit [Nonempty Ω] in
private theorem uniformR (n : ℕ) :
    Uniform (fun w : Word Ω n ↦ ((fun _ : Fin n ↦ ()),w)) :=
  (uniform_equiv (Equiv.prodComm _ _)).comp (uniformL n)

theorem disclose [Fintype J] (P : Point) (h : Local x f) (y : Ω → Y) :
    Deal P (fun n ↦ block n x) (fun n ↦ block n y) (state x f) (state y f) 0
      (-avg (surprise f y)) 0 := by
  obtain ⟨g,hg⟩ := h.factor
  have j := (compress P f y blank blank).pull (uniformL (Ω := Ω))
  rw [silent, neg_zero] at j
  have hh := j.pre (c := fun n ↦ block n x) (d := fun n ↦ block n y)
    (fun _ a ↦ (g ∘ a,fun _ ↦ ())) (fun _ b ↦ (b,fun _ ↦ ()))
    (by intro n w; ext i; simp [block,hg]) (fun _ _ ↦ rfl)
  apply hh.post (fun _ a _ ↦ (a,g ∘ a)) (fun _ b v ↦ (b,v))
  all_goals intro n w; ext i <;> simp [state, both, block, hg]

theorem discloseR [Fintype J] (P : Point) (x : Ω → X) (h : Local y f) :
    Deal P (fun n ↦ block n x) (fun n ↦ block n y) (state x f) (state y f) 0
      0 (-avg (surprise f x)) := by
  obtain ⟨g,hg⟩ := h.factor
  have j := (compress P blank blank x f).pull (uniformR (Ω := Ω))
  rw [silent, neg_zero] at j
  have hh := j.pre (c := fun n ↦ block n x) (d := fun n ↦ block n y)
    (fun _ a ↦ (fun _ ↦ (),a)) (fun _ b ↦ (fun _ ↦ (),g ∘ b))
    (fun _ _ ↦ rfl) (by intro n w; ext i; simp [block,hg])
  apply hh.post (fun _ a v ↦ (a,v)) (fun _ b _ ↦ (b,g ∘ b))
  all_goals intro n w; ext i <;> simp [state, both, block, hg]

theorem finish_direct [Fintype X] [Fintype Y] (P : Point) (h : Joint x y) :
    Gain P x y 0 0 0 := by
  have ha := disclose P (x := x) (f := x) (fun _ _ h ↦ h) y
  have hb := discloseR P x (y := y) (f := y) (fun _ _ h ↦ h)
  rw [h.surprise_eq] at ha
  rw [h.swap.surprise_eq] at hb
  have hh := ha.parallel hb
  have e : Function.LeftInverse (Function.invFun (both x y)) (both x y) :=
    Function.leftInverse_invFun h
  simp only [zero_add, add_zero] at hh
  unfold Gain
  rw [zero_sub,zero_sub]
  apply hh.post
    (fun _ a z i ↦ Function.invFun (both x y) (a i,z.2.2 i))
    (fun _ b z i ↦ Function.invFun (both x y) (z.1.2 i,b i))
  all_goals intro n w; exact funext fun i ↦ e (w i)

end TruthMines.BMC.Corner
