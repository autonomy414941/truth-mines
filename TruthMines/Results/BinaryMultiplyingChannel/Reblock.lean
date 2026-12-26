module

public import TruthMines.Results.BinaryMultiplyingChannel.Moves

/-!
# Reblocking an exchange code

A code for blocks of length `k` also handles a stream whose length is not
a multiple of `k`. As in branch selection, the last partial block may be
filled with independent symbols and the fill then fixed by averaging.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω X Y : Type} {n m k : ℕ}

def block (k : ℕ) (x : Ω → X) (w : Word Ω k) : Word X k := x ∘ w

theorem Joint.block_joint {x : Ω → X} {y : Ω → Y} (h : Joint x y) (k : ℕ) :
    Joint (block k x) (block k y) := by
  intro u v e
  funext i
  exact h (Prod.ext (congrFun (congrArg Prod.fst e) i) (congrFun (congrArg Prod.snd e) i))

namespace Reblock

variable (e : Fin n ↪ Fin m × Fin k)

private def insertWord (w : Word Ω n) (z : Word (Word Ω k) m) : Word (Word Ω k) m :=
  fun i j ↦ Function.extend e w (Function.uncurry z) (i, j)

private def extract (z : Word (Word Ω k) m) : Word Ω n :=
  fun i ↦ z (e i).1 (e i).2

private theorem left_inverse (w : Word Ω n) (z : Word (Word Ω k) m) :
    extract e (insertWord e w z) = w :=
  funext fun i ↦ e.injective.extend_apply w _ i

private theorem double_insert (w : Word Ω n) (z : Word (Word Ω k) m) :
    insertWord e (extract e z) (insertWord e w z) = z := by
  funext i j
  unfold insertWord
  by_cases h : ∃ t, e t = (i, j)
  · obtain ⟨t, ht⟩ := h
    rw [← ht, e.injective.extend_apply, extract, ht]
  · rw [Function.extend_apply' _ _ _ h, Function.uncurry_apply_pair, Function.extend_apply' _ _ _ h]
    rfl

private def swap : Equiv.Perm (Word Ω n × Word (Word Ω k) m) :=
  Function.Involutive.toPerm
    (fun z ↦ (extract e z.2, insertWord e z.1 z.2))
    (fun z ↦ Prod.ext (left_inverse e z.1 z.2) (double_insert e z.1 z.2))

private theorem uniform_insert [Fintype Ω] [Nonempty Ω] :
    Uniform (fun z : Word Ω n × Word (Word Ω k) m ↦ insertWord e z.1 z.2) := by
  intro f
  refine (uniform_equiv (swap e) (fun z ↦ f z.2)).trans ?_
  rw [avg_prod]
  simp

private theorem observe (x : Ω → X) (w : Word Ω n) (z : Word (Word Ω k) m) :
    insertWord e (x ∘ w) (block k x ∘ z) = block k x ∘ insertWord e w z := by
  funext i j
  change Function.extend e _ _ (i, j) = x (Function.extend e _ _ (i, j))
  by_cases h : ∃ t, e t = (i, j)
  · obtain ⟨t, ht⟩ := h
    rw [← ht, e.injective.extend_apply, e.injective.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
    rfl

private def prepare (x : Ω → X) (y : Ω → Y) (z : Twin (Word Ω k) m)
    (a : Word X n × Word Y n) : Word (Word X k) m × Word (Word Y k) m :=
  (insertWord e a.1 (block k x ∘ z.1), insertWord e a.2 (block k y ∘ z.2))

include e in
theorem shorten [Fintype Ω] [Nonempty Ω] {l : ℕ} {ε : ℝ} {x : Ω → X} {y : Ω → Y}
    (h : Does (samples (block k x) (block k y) m) (samples (block k y) (block k x) m)
      id id l ε) :
    Does (samples x y n) (samples y x n) id id l ε := by
  have hb : avg (fun _ : Twin Ω n ↦ ind False) ≤ 0 := by simp
  rw [← add_zero ε]
  apply h.simulate (uniform_twins (uniform_insert e)) hb
    (prepare e x y) (prepare e y x) (fun _ ↦ Prod.map (extract e) (extract e))
    (fun _ ↦ Prod.map (extract e) (extract e))
  · intro w z
    exact Prod.ext (observe e x w.1 z.1) (observe e y w.2 z.2)
  · intro w z
    exact Prod.ext (observe e y w.1 z.1) (observe e x w.2 z.2)
  all_goals
    intro w z _
    exact Prod.ext (left_inverse e w.1 z.1) (left_inverse e w.2 z.2)

end Reblock

variable [Fintype Ω] [Nonempty Ω]

theorem Joint.reblock [Fintype X] [Fintype Y] {x : Ω → X} {y : Ω → Y}
    (h : Joint x y) (hk : 0 < k) :
    Exchange x y ((1 / k : ℝ) * cost (block k x) (block k y)) := by
  intro r hr ε hε
  have h₀ : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h₁ : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨s, t, hs, ht, hround⟩ :=
    round_budget h₁.le (cost_nonneg _ _) hr
  filter_upwards [hround, (scale_tendsto (h₁.trans hs)).eventually
    ((h.block_joint k).optimal _ ht _ hε)] with n hn hm
  obtain ⟨l, hl, hh⟩ := hm
  have ha : n ≤ ⌈n * s⌉₊ * k := by
    have := (mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg n)).trans (Nat.le_ceil _)
    rw [← mul_div_assoc, mul_one, div_le_iff₀ h₀] at this
    exact_mod_cast this
  have he : Nonempty (Fin n ↪ Fin ⌈n * s⌉₊ × Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  exact ⟨l, hl.trans hn, Reblock.shorten (Classical.choice he) hh⟩

end TruthMines.BMC
