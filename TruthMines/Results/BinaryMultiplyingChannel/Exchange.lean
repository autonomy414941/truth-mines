module

public import TruthMines.Results.BinaryMultiplyingChannel.Rates

/-!
# The cost of learning a pair of finite sources

Each sample has a left and a right observation. On an independent second
copy the observations are interchanged. The goal is for both terminals to
recover both complete blocks. The accounting unit is channel uses per
sample of this paired source. The credit is the saving over directly
compressing the two observations with the receiver's side information.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

variable {Ω Γ X Y A B : Type} [Fintype Ω] [Fintype Γ]

def Joint (x : Ω → X) (y : Ω → Y) : Prop := Function.Injective (both x y)

def Exchange (x : Ω → X) (y : Ω → Y) (r : ℝ) : Prop :=
  Within (samples x y) (samples y x) (fun _ ↦ id) (fun _ ↦ id) r

def cost (x : Ω → X) (y : Ω → Y) : ℝ := sInf {r | Exchange x y r}

def credit (x : Ω → X) (y : Ω → Y) : ℝ :=
  price * (avg (logCount x) + avg (logCount y)) - cost x y

theorem uniform_equiv (e : Γ ≃ Ω) : Uniform e :=
  fun f ↦ avg_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl)

theorem Uniform.prod {i : Ω → X} {j : Γ → Y} [Fintype X] [Fintype Y]
    (hi : Uniform i) (hj : Uniform j) : Uniform (Prod.map i j) := by
  intro f
  rw [avg_prod, avg_prod]
  simp only [Prod.map_apply]
  refine Eq.trans ?_ (hi (fun x ↦ avg (fun y ↦ f (x, y))))
  congr 1
  funext x
  exact hj (fun y ↦ f (i x, y))

theorem exchange_swap {x : Ω → X} {y : Ω → Y} {r : ℝ} (h : Exchange x y r) :
    Exchange y x r := by
  intro s hs ε hε
  filter_upwards [h s hs ε hε] with n hn
  obtain ⟨k, hk, h₁⟩ := hn
  have j := h₁.pull (uniform_equiv (Equiv.prodComm _ _))
  refine ⟨k, hk, ?_⟩
  have l := j.pre (c := samples y x n) (d := samples x y n) Prod.swap Prod.swap
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact l.post (fun _ ↦ Prod.swap) (fun _ ↦ Prod.swap) (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem cost_swap (x : Ω → X) (y : Ω → Y) : cost x y = cost y x := by
  unfold cost
  congr 1
  ext
  exact ⟨exchange_swap, exchange_swap⟩

theorem credit_swap (x : Ω → X) (y : Ω → Y) : credit x y = credit y x := by
  rw [credit, credit, cost_swap, add_comm]

theorem cost_le {x : Ω → X} {y : Ω → Y} {r : ℝ} (h : Exchange x y r) :
    cost x y ≤ r := csInf_le ⟨0, fun _ hj ↦ Within.nonneg hj⟩ h

theorem cost_nonneg (x : Ω → X) (y : Ω → Y) : 0 ≤ cost x y :=
  Real.sInf_nonneg fun _ h ↦ Within.nonneg h

variable [Nonempty Ω]

private theorem reverse_communicate [Fintype Y] (x : Ω → X) (y : Ω → Y) :
    Within (samples x y) (samples y x) (first y) (second y)
      (price * avg (surprise y x)) := by
  intro s hs ε hε
  filter_upwards [communicate y x s hs ε hε] with n hn
  obtain ⟨k, hk, h₁⟩ := hn
  have j := h₁.pull (uniform_equiv (Equiv.prodComm _ _))
  exact ⟨k, hk, j.pre Prod.swap Prod.swap (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

omit [Nonempty Ω] in
theorem logCount_equiv {x : Ω → X} {y : Ω → Y}
    (h : ∀ i j, x i = x j ↔ y i = y j) : logCount x = logCount y := by
  funext w
  unfold logCount count
  congr 3
  exact filter_congr fun z _ ↦ h z w

omit [Fintype Ω] [Nonempty Ω] in
theorem Joint.swap {x : Ω → X} {y : Ω → Y} (h : Joint x y) : Joint y x :=
  fun _ _ e ↦ h (congrArg Prod.swap e)

omit [Nonempty Ω] in
theorem count_inj {x : Ω → X} (h : Function.Injective x) (w : Ω) : count x (x w) = 1 := by
  have hh : ({v | x v = x w} : Finset Ω) = {w} := by
    ext z
    simp [h.eq_iff]
  rw [count, hh, card_singleton]

omit [Nonempty Ω] in
theorem Joint.surprise_eq {x : Ω → X} {y : Ω → Y} (h : Joint x y) :
    surprise x y = logCount y := by
  funext w
  simp [surprise, logCount, count_inj (show Function.Injective (both x y) from h)]

variable [Fintype X] [Fintype Y] {x : Ω → X} {y : Ω → Y}

theorem Joint.direct (h : Joint x y) :
    Exchange x y (price * (avg (logCount x) + avg (logCount y))) := by
  have j := (communicate x y).parallel (reverse_communicate x y)
  rw [h.surprise_eq, h.swap.surprise_eq, ← mul_add, add_comm] at j
  let d := Function.invFun (both x y)
  have hd : ∀ i, d (x i, y i) = i := Function.leftInverse_invFun h
  apply j.post (fun _ a v ↦ (fun i ↦ d (a.1 i, v.2 i), fun i ↦ d (v.1 i, a.2 i)))
    (fun _ b v ↦ (fun i ↦ d (v.1 i, b.1 i), fun i ↦ d (b.2 i, v.2 i)))
  · intro n z
    ext i <;> exact hd _
  · intro n z
    ext i <;> exact hd _

theorem Joint.credit_nonneg (h : Joint x y) : 0 ≤ credit x y :=
  sub_nonneg.mpr (cost_le h.direct)

theorem Joint.optimal (h : Joint x y) : Exchange x y (cost x y) := by
  intro s hs ε hε
  obtain ⟨r, hr, hrs⟩ := exists_lt_of_csInf_lt
    (show {r | Exchange x y r}.Nonempty from ⟨_, h.direct⟩) hs
  exact (show Exchange x y r from hr) s hrs ε hε

end TruthMines.BMC
