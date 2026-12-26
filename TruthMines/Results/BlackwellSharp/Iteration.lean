module

public import TruthMines.Results.BlackwellSharp.Budget
public import Mathlib.Data.ZMod.Basic

/-!
# Adaptive use of the tape

The same finite length works for every posterior whose hidden alphabet
has the given size. Private row and coin alphabets can be chosen anew
on each branch. The yielding ticket stays fixed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

abbrev Mask (I : Type) := Option I → ZMod 2

def encode {I : Type} (i k : Option I) : ZMod 2 := if i = k then 1 else 0

theorem encode_inj {I : Type} : Function.Injective (encode (I := I)) := by
  intro i j h
  by_contra he
  simpa [encode,he] using congrFun h j

variable {R J I U V : Type} [Fintype R] [Nonempty R] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I] [Fintype U] [Fintype V] [Nonempty I] [Nonempty U] [Nonempty V]
  {q : ℝ} {P : Point} {n t : ℕ}

def Returns (I U V J : Type) [Fintype I] [DecidableEq I] [Fintype U] [Fintype V]
    [Nonempty I] [Nonempty U] [Nonempty V] [Fintype J] [DecidableEq J]
    (P : Point) (q : ℝ) (n t : ℕ) :=
  ∀ (R : Type) [Fintype R] [Nonempty R] (j : R → J),
    Available (offer I U V) P (Word (Mask I) n) j (value q t (H j))

omit [Nonempty R] in
theorem continuation (ih : Returns I U V J P q n t) (j : R → J) (e : R → Bool)
    (b : Bool) (h : Nonempty {r // e r = b}) :
    Available (offer I U V) P (Word (Mask I) n) (piece e b j)
      (value q t (posterior j e b)) := by
  have hh := ih _ (piece e b j)
  unfold posterior
  rw [H.inst (s₂ := inferInstance) (piece e b j)]
  exact hh

private theorem light (ih : Returns I U V J P q n (t+1)) (j : R → J)
    (hq : 0 < q) (hl : q ≤ 1/8)
    (f : J → I) (hf : ∀ i, portion (fun r ↦ f (j r) = i) ≤ q + q^2) :
    Available (offer I U V) P (Word (Mask I) (n+1)) j (value q t (H j)) := by
  have hs (i : I) : portion (fun r ↦ f (j r) = i) < 1/2 := by nlinarith [hf i]
  obtain ⟨m,c,hm,hc⟩ := coins (f ∘ j) hs
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let e : Rows I U V → R × Fin m → Bool := outcome f j c
  let g (s : Rows I U V) (b : Bool) := value q (t+1) (posterior (forget (Fin m) j) (e s) b)
  have hh (s : Rows I U V) :
      H j - (q * log 2 + 9 * q^2) ≤
        avg (posterior (forget (Fin m) j) (e s) ∘ e s) := by
    rcases s with ⟨i,u⟩|v
    · exact cost_forced j (fun a ↦ f a = i) (c i) (hf i) hq hl (hc i)
    · rw [H.chain,H.extra,H.const (e (.inr v)) (fun _ _ ↦ rfl)]
      have := log2pos
      linarith [avg_nonneg (surprise_nonneg (e (.inr v)) (forget (Fin m) j)),mul_pos hq this,
        sq_nonneg q]
  have hb : value q t (H j) ≤ 1 + avg (fun s ↦ avg (fun r ↦ g s (e s r))) := by
    rw [← avg_const (α := Rows I U V) (value q t (H j)),
      ← avg_const (α := Rows I U V) 1,← avg_add]
    exact avg_mono fun s ↦ light_bound hq _ (hh s)
  apply Available.thin _ (credit_nonneg _ _ _) hb
  apply Available.noise (I := Fin m)
  apply Sealed.use _ (actions f (U := U) (V := V)) encode encode_inj
  exact stage e _ Sum.isLeft (answer c) (channel f j c) (forward_info f j c)
    (reverse_info f j c (fun i ↦ fair _ _ (hs i) (hc i))) g
    (fun s b h ↦ continuation ih _ (e s) b h)

theorem returns (I U V J : Type) [Fintype I] [DecidableEq I] [Fintype U] [Fintype V]
    [Nonempty I] [Nonempty U] [Nonempty V] [Fintype J] [DecidableEq J]
    (P : Point) (he : q = 1/mass I) (hl : q ≤ 1/8) (n t : ℕ)
    (hn : log (mass J) ≤ offset q (t+n)) : Returns I U V J P q n t := by
  have hq : 0 < q := he ▸ one_div_pos.mpr (mass_pos I)
  induction n generalizing t with
  | zero =>
    intro R _ _ j
    rw [Nat.add_zero] at hn
    rw [value_zero hq ((H.upper j).trans hn)]
    exact Available.zero _ _ _ _
  | succ n ih =>
    intro R _ _ j
    have hr := ih (t+1) (by rwa [show t+1+n = t+(n+1) by omega])
    by_cases h : ∀ i, portion (fun r ↦ j r = i) ≤ q^2
    · obtain ⟨f,hf⟩ := balanced I j (sq_nonneg q) h
      rw [← he] at hf
      exact light hr j hq hl f hf
    · push Not at h
      obtain ⟨i,hi⟩ := h
      apply Available.extend
      apply Available.thin _ (credit_nonneg _ _ _) (heavy_bound j i t hq hl hi.le)
      exact Available.split (test j i) (fun b hb ↦ continuation hr j _ b hb)

end TruthMines.BMC.Corner.Sharp
