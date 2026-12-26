module

public import TruthMines.Results.SphericalPoints.Families

/-!
# Uniqueness from value and tangent
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {K : Type*} [Field K] [CharZero K]

private def equalizer (K : Type*) [Field K] : Subring (Bool → K) where
  carrier := {z | z false = z true}
  zero_mem' := rfl
  one_mem' := rfl
  add_mem' {x y} hx hy := congrArg₂ (· + ·) (show x false = x true from hx)
    (show y false = y true from hy)
  mul_mem' {x y} hx hy := congrArg₂ (· * ·) (show x false = x true from hx)
    (show y false = y true from hy)
  neg_mem' {x} hx := congrArg Neg.neg (show x false = x true from hx)

private lemma divide_eq : DividesNat (equalizer K) := by
  intro n hn a ha
  change ((n : Bool → K)*a) false = ((n : Bool → K)*a) true at ha
  simp only [Pi.mul_apply, Pi.natCast_apply] at ha
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') ha

theorem Identities.unique {s : Signature} {A : Slot → K} {F G : Slot → K[X]}
    (hf : Identities s A F) (hg : Identities s A G)
    (hx : ∀ i, eval 0 (F i) = eval 0 (G i))
    (hy : ∀ i, eval 0 (derivative (F i)) = eval 0 (derivative (G i)))
    (hne : ∃ i, eval 0 (F i) ≠ 0) : F = G := by
  let f : Bool → Slot → K[X] := fun t => cond t G F
  have h (t : Bool) : Identities s A (f t) := by cases t; exact hf; exact hg
  have hs : Spans (equalizer K) fun i t => eval 0 (f t i) := by
    intro z hz
    obtain ⟨i,hi⟩ := hne
    have hc : eval 0 (F i)^2 * z false = eval 0 (G i)^2 * z true := hz i
    rw [← hx] at hc
    exact mul_left_cancel₀ (pow_ne_zero _ hi) hc
  funext i
  ext k
  exact family (A := fun _ => A) (F := f) h divide_eq (fun j => show A j = A j from rfl)
    (fun j => hx j) (fun j => hy j) hs i k

end SphericalPoints
