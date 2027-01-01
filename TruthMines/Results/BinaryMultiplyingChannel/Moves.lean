module

public import TruthMines.Results.BinaryMultiplyingChannel.Accounting

/-!
# Two moves for earning credit

A flag determined by one observation can be compressed with the other as
side information. Its information exactly covers its cost in this accounting.
A simultaneous AND on the other hand costs two uses per paired sample, one
in each copy, irrespective of how much either side learns from it.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω X Y J : Type} {x : Ω → X} {y : Ω → Y} {f : Ω → J}

def Local (x : Ω → X) (f : Ω → J) : Prop := ∀ i j, x i = x j → f i = f j

theorem Local.factor [Nonempty Ω] (h : Local x f) : ∃ g : X → J, ∀ w, g (x w) = f w :=
  ⟨f ∘ Function.invFun x, fun w ↦ h _ _ (Function.invFun_eq ⟨w, rfl⟩)⟩

variable [Fintype Ω]

theorem Local.info_zero (h : Local x f) : info f x = 0 := by
  have he : logCount (both f x) = logCount x :=
    logCount_equiv fun i j ↦ ⟨fun h₀ ↦ congrArg Prod.snd h₀, fun h₀ ↦ Prod.ext (h i j h₀) h₀⟩
  simp [info, surprise, he]

private theorem disclose [Nonempty Ω] [Fintype J] (h : Local x f) (y : Ω → Y) :
    Within (samples x y) (samples y x) (known f x y) (known f y x)
      (price * avg (surprise f y)) := by
  obtain ⟨g, hg⟩ := h.factor
  have hh : Within (samples x y) (samples y x) (second f) (first f)
      (price * avg (surprise f y)) := by
    apply (communicate f y).pre (fun _ z ↦ (g ∘ z.1, z.2)) (fun _ z ↦ (z.1, g ∘ z.2))
    all_goals intro n z; ext i <;> simp [samples, hg]
  apply hh.post (fun _ a v ↦ (a, g ∘ a.1, v)) (fun _ a v ↦ (a, v, g ∘ a.2))
  all_goals intro n z; ext i <;> simp [known, both, samples, first, second, hg]

private theorem ask (x : Ω → X) (y : Ω → Y) (f : Ω → Bool)
    (u : X → Bool) (v : Y → Bool) (h : ∀ w, (u (x w) && v (y w)) = f w) :
    Within (samples x y) (samples y x) (known f x y) (known f y x) 2 := by
  intro r hr ε hε
  filter_upwards with n
  let A := Word X n × Word Y n
  let B := Word Y n × Word X n
  have hh := (talk_word n (fun a : A ↦ u ∘ a.1) (fun b : B ↦ v ∘ b.1)).parallel
    (talk_word n (fun a : A ↦ v ∘ a.2) (fun b : B ↦ u ∘ b.2))
  have hs (w : Ω) : (v (y w) && u (x w)) = f w := by rw [Bool.and_comm, h]
  refine ⟨n + n, ?_, Does.mono (does_exact (hh.post Prod.mk Prod.mk) ?_ ?_) le_rfl hε.le⟩
  · push_cast
    nlinarith [(show (0 : ℝ) ≤ n by positivity)]
  all_goals intro w; ext i <;> simp [known, both, samples, h, hs]

variable [Fintype X] [Fintype Y]

theorem Joint.free [Fintype J] [DecidableEq J] (h : Joint x y) (f : Ω → J) (hl : Local x f) :
    (∑ j, total (piece f j x) (piece f j y)) ≤ total x y := by
  cases isEmpty_or_nonempty Ω with
  | inl he => simp [total, mass]
  | inr hn =>
    have hh := h.split_dec f (disclose hl y)
    rw [hl.info_zero, zero_add, mul_left_comm (mass Ω), Fintype.card_mul_expect] at hh
    simpa [info] using hh

theorem Joint.free_right [Fintype J] [DecidableEq J] (h : Joint x y) (f : Ω → J) (hl : Local y f) :
    (∑ j, total (piece f j x) (piece f j y)) ≤ total x y := by
  rw [total_swap]
  exact (sum_congr rfl fun _ _ ↦ total_swap _ _).trans_le (h.swap.free f hl)

theorem Joint.paid (h : Joint x y) (f : Ω → Bool)
    (u : X → Bool) (v : Y → Bool) (hf : ∀ w, (u (x w) && v (y w)) = f w) :
    (∑ j, total (piece f j x) (piece f j y)) +
      price * (info f x + info f y) - 2 * mass Ω ≤ total x y := by
  cases isEmpty_or_nonempty Ω with
  | inl he => simp [total, mass, info]
  | inr hn =>
    rw [mul_comm 2]
    exact h.split_dec f (ask x y f u v hf)

end TruthMines.BMC
