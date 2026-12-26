module

public import TruthMines.Results.BlackwellCorner.Balance

/-!
# Counting useful queries at fixed directional yields

For the larger groups the number of usable queries is random. A ticket
records the two information gains of one such query. Independent time
sharing allows us to discard surplus opportunities.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

structure Ticket where
  forward : ℝ
  reverse : ℝ
  hf : 0 ≤ forward
  hr : 0 ≤ reverse

variable {Ω Γ X Y A B : Type} [Fintype Ω] {P : Point} {Z : Ticket}
  {x : Ω → X} {y : Ω → Y} {a : Γ → A} {b : Γ → B} {u t : ℝ}

def Use (Z : Ticket) (P : Point) (x : Ω → X) (y : Ω → Y) (t : ℝ) :=
  Gain P x y t (t*Z.forward) (t*Z.reverse)

theorem Use.inst {Δ U V : Type} {s₁ s₂ : Fintype Δ} {l : Δ → U} {r : Δ → V}
    (h : @Use Δ U V s₁ Z P l r t) : @Use Δ U V s₂ Z P l r t := by
  rwa [Subsingleton.elim s₂ s₁]

theorem Use.relabel [Fintype Γ] [Nonempty Ω] (h : Use Z P a b t)
    {e : Ω ≃ Γ} (hx : Same e x a) (hy : Same e y b) : Use Z P x y t :=
  Gain.relabel h hx hy

theorem Use.product [Fintype Γ] [Nonempty Ω] [Nonempty Γ] (h : Use Z P x y t)
    (j : Use Z P a b u) : Use Z P (Prod.map x a) (Prod.map y b) (t+u) := by
  unfold Use
  rw [add_mul,add_mul]
  exact Gain.product h j

theorem Use.zero [Fintype X] [Fintype Y] [Nonempty Ω] (Z : Ticket) (P : Point)
    (h : Joint x y) : Use Z P x y 0 := by
  unfold Use
  rw [zero_mul,zero_mul]
  exact finish_direct P h

theorem Use.unmark [Fintype Γ] [Nonempty Γ] [Nonempty Ω]
    (h : Use Z P (mark Γ x) (forget Γ y) t) : Use Z P x y t := Gain.unmark h

theorem Use.replicate [Fintype X] [Fintype Y] [Nonempty Ω] (h : Use Z P x y t) (k : ℕ) :
    Use Z P (block k x) (block k y) (k*t) := by
  unfold Use
  rw [mul_assoc,mul_assoc]
  exact Gain.replicate h k

theorem Use.unblock [Nonempty Ω] {k : ℕ} (h : Use Z P (block k x) (block k y) t) (hk : 0 < k) :
    Use Z P x y (t/k) := by
  have hh := Gain.unblock h hk
  unfold Use
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact hh

variable [Nonempty Ω]

private def join (Ω : Type) (k l : ℕ) (n : ℕ) (e : Fin k ⊕ Fin l ≃ Fin n) :
    Word Ω n ≃ Word Ω k × Word Ω l where
  toFun w := (fun i ↦ w (e (.inl i)),fun j ↦ w (e (.inr j)))
  invFun v := Sum.elim v.1 v.2 ∘ e.symm
  left_inv w := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j <;> simp
  right_inv _ := by ext <;> simp

omit [Fintype Ω] [Nonempty Ω] in
private theorem join_same {k l n : ℕ} (e : Fin k ⊕ Fin l ≃ Fin n) (x : Ω → X) :
    Same (join Ω k l n e) (block n x) (Prod.map (block k x) (block l x)) := by
  intro i j
  constructor
  · intro h
    exact Prod.ext (funext fun a ↦ congrFun h (e (.inl a))) (funext fun b ↦ congrFun h (e (.inr b)))
  · intro h
    funext u
    obtain ⟨v,rfl⟩ := e.surjective u
    cases v with
    | inl a => exact congrFun (congrArg Prod.fst h) a
    | inr b => exact congrFun (congrArg Prod.snd h) b

theorem Use.thin [Fintype X] [Fintype Y] (h : Use Z P x y t) (hj : Joint x y)
    (hu : 0 ≤ u) (ht : u ≤ t) : Use Z P x y u := by
  rcases hu.eq_or_lt with he | hp
  · rw [← he]; exact zero Z P hj
  have hpos := hp.trans_le ht
  apply Gain.close
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (t/ε)
  have hn' := (div_pos hpos hε).trans hn
  have hn₀ : 0 < n := Nat.cast_pos.mp hn'
  let k := ⌈n*u/t⌉₊
  have hk : k ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ hpos).mpr
    (mul_le_mul_of_nonneg_left ht hn'.le))
  let e := Fintype.equivOfCardEq (α := Fin k ⊕ Fin (n-k)) (β := Fin n)
    (by simp [Nat.add_sub_of_le hk])
  have hg := (h.replicate k).product (zero Z P (hj.block_joint (n-k)))
  rw [add_zero] at hg
  have hh := (hg.relabel (join_same e x) (join_same e y)).unblock hn₀
  have h₁ : u ≤ k*t/(n:ℝ) := (le_div_iff₀ hn').mpr
    (by linarith [(div_le_iff₀ hpos).mp (show n*u/t ≤ (k:ℝ) from Nat.le_ceil _)])
  have h₂ : (k:ℝ)*t/n ≤ u+ε := by
    have hc : (k:ℝ) < n*u/t + 1 := Nat.ceil_lt_add_one (by positivity)
    have hd := mul_lt_mul_of_pos_right hc hpos
    rw [add_mul,div_mul_cancel₀ _ hpos.ne'] at hd
    apply (div_le_iff₀ hn').mpr
    linarith [(div_lt_iff₀ hε).mp hn]
  exact Gain.mono hh h₂ ((sub_le_self _ hε.le).trans (mul_le_mul_of_nonneg_right h₁ Z.hf))
    ((sub_le_self _ hε.le).trans (mul_le_mul_of_nonneg_right h₁ Z.hr))

variable {J : Type} [Fintype J] {f : Ω → J}

theorem left_split {g : J → ℝ} (hf : Local x f)
    (h : ∀ i, Nonempty {w // f w = i} → Use Z P (piece f i x) (piece f i y) (g i)) :
    Use Z P x y (avg (g ∘ f)) := by
  have hh := free (u := g) (l := fun i ↦ g i*Z.forward) (m := fun i ↦ g i*Z.reverse) hf h
  simp_rw [← mul_assoc,← sum_mul,portion_average] at hh
  exact hh

theorem right_split {g : J → ℝ} (hf : Local y f)
    (h : ∀ i, Nonempty {w // f w = i} → Use Z P (piece f i x) (piece f i y) (g i)) :
    Use Z P x y (avg (g ∘ f)) := by
  have hh := freeR (u := g) (l := fun i ↦ g i*Z.forward) (m := fun i ↦ g i*Z.reverse) hf h
  simp_rw [← mul_assoc,← sum_mul,portion_average] at hh
  exact hh

end TruthMines.BMC.Corner.Sharp
