module

public import TruthMines.Results.BernoulliEndpoint.Uniform

/-!
# The entropy increase from adding an independent signal
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

variable {A B G : Type}

def join (q : Law A) (v : Law B) : Law (A × B) := Law.combine q v Prod.mk

lemma E_join (q : Law A) (v : Law B) (g : A × B → ℝ) :
    (join q v).E g = q.E fun a ↦ v.E fun b ↦ g (a,b) := Law.E_combine ..

/-- Bound on the change of law in a log partition function. -/
def Transfer (q u : Law A) (t : A → A) (c : ℝ) : Prop :=
  ∀ g : A → ℝ, -log (u.E fun a ↦ exp (-g a)) ≤ c + q.E (fun y ↦ g (t y))

lemma transfer_inj (q u : Law A) (t : A → A) (ht : Function.Injective t)
    (hu : ∀ a ∈ q.s, t a ∈ u.s) :
    Transfer q u t (q.E (fun y ↦ -log (u.p (t y))) - q.H) := by
  intro g
  let f y := u.p (t y) * exp (-g (t y)) / q.p y
  have hp (y) (hy : y ∈ q.s) : 0 < f y :=
    div_pos (mul_pos (u.pos (hu y hy)) (exp_pos _)) (q.pos hy)
  have he : q.E f ≤ u.E fun a ↦ exp (-g a) := by
    refine le_trans (b := ∑ a ∈ q.s.image t, u.p a * exp (-g a)) (le_of_eq ?_)
      (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hu)
        fun a _ _ ↦ mul_nonneg (u.nn a) (exp_pos _).le)
    rw [sum_image ht.injOn]
    exact sum_congr rfl fun y hy ↦ mul_div_cancel₀ _ (q.pos hy).ne'
  have hm := (q.log_mean hp).trans (log_le_log (avg_pos q hp) he)
  refine (neg_le_neg hm).trans_eq ?_
  rw [← avg_neg, Law.H, ← q.sub, ← q.add]
  apply q.congr
  intro a ha
  have h := u.pos (hu a ha)
  dsimp [f]
  rw [log_div (mul_pos h (exp_pos _)).ne' (q.pos ha).ne', log_mul h.ne'
    (exp_pos _).ne', log_exp]
  ring

lemma Transfer.pair {q u : Law A} {v w : Law B} {t : A → A} {s : B → B} {c d : ℝ}
    (ht : Transfer q u t c) (hs : Transfer v w s d) :
    Transfer (join q v) (join u w) (Prod.map t s) (c+d) := by
  intro g
  let F a := -log (w.E fun b ↦ exp (-g (a,b)))
  have hh (a) : exp (-F a) = w.E fun b ↦ exp (-g (a,b)) := by
    rw [show -F a = _ from neg_neg _, exp_log (exp_mean_pos w _)]
  rw [E_join, E_join]
  have h := ht F
  simp only [hh] at h
  refine h.trans ?_
  rw [add_assoc, ← q.const d, ← q.add]
  exact add_le_add le_rfl (q.mono fun y _ ↦ hs (fun b ↦ g (t y,b)))

variable [AddCommGroup G]

/-- Channel output when the input is multiplied by m. -/
def output (p q : Law G) (m : ℕ) := Law.combine p q (fun x y ↦ m • x + y)

def charge (q u : Law G) (m : ℕ) (x : G) :=
  q.E (fun y ↦ -log (u.p (m • x + y))) - q.H

lemma transfer_signal (p q : Law G) (m : ℕ) (x : G) (hx : x ∈ p.s) :
    Transfer q (output p q m) (fun y ↦ m • x + y) (charge q (output p q m) m x) :=
  transfer_inj _ _ _ (fun _ _ h ↦ add_left_cancel h) (fun y hy ↦
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)

lemma charge_avg (p q : Law G) (m : ℕ) :
    p.E (charge q (output p q m) m) = (output p q m).H - q.H := by
  unfold charge
  rw [p.sub, p.const]
  unfold Law.H output
  rw [Law.E_combine]

end TruthMines.Results.BernoulliEndpoint
