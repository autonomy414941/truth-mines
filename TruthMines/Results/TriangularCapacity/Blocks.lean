module

public import TruthMines.Results.TriangularCapacity.Rates
import Mathlib.Tactic.Positivity

/-!
# Going from block rates to single-letter rates

Concatenate whole blocks and fill the remaining positions with
a fixed pair. The loss is a factor depending only on the block size.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularCapacity

variable {A X T U J : Type}

private def stretch (C : Code (A := A) (X := X) (fun _ => True) U)
    (e : T ≃ (U × A) ⊕ J) (p : Bool → X) (hp : Function.Injective p) :
    Code (A := Unit) (X := X) (fun _ => True) T where
  I := C.I
  finite := C.finite
  box i t _ := Sum.elim (fun z => C.box i z.1 z.2) (fun _ => p) (e t)
  fits _ _ _ := trivial
  sep := by
    intro i j w z h
    let bits (f : T → Unit → Bool) := fun u a => f (e.symm (.inl (u,a))) ()
    have eq (u : U) : point (C.box i u) (bits w u) = point (C.box j u) (bits z u) := by
      funext a
      simpa only [point, bits, e.apply_symm_apply, Sum.elim_inl] using
        congrFun (h (e.symm (.inl (u,a)))) ()
    obtain ⟨ij, wz⟩ := C.sep i j _ _ eq
    refine ⟨ij, ?_⟩
    funext t
    obtain ⟨v,rfl⟩ := e.symm.surjective t
    funext a
    cases v with
    | inl v => exact congrFun (congrFun wz v.1) v.2
    | inr v =>
      apply hp
      simpa only [point, e.apply_symm_apply, Sum.elim_inr] using
        congrFun (h (e.symm (.inr v))) a

theorem ungroup [Fintype A] {r : ℝ} (hd : 0 < Fintype.card A) (hr : 1 ≤ r)
    (p : Bool → X) (hp : Function.Injective p)
    (h : Rate (A := A) (X := X) (fun _ => True) (r ^ Fintype.card A)) : Full X r := by
  let d := Fintype.card A
  obtain ⟨_, c, hc, h⟩ := h
  have pos : 0 < r := zero_lt_one.trans_le hr
  refine ⟨pos.le, c / r^d, by positivity, ?_⟩
  intro T fT
  let n := Fintype.card T
  let U := Fin (n/d)
  let J := Fin (n%d)
  let e : T ≃ U × A ⊕ J := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_prod, U, J, Fintype.card_fin]
    exact (by rw [mul_comm, Nat.div_add_mod] : n = n / d * d + n % d))
  obtain ⟨C,hC⟩ := h U
  refine ⟨stretch C e p hp, le_trans ?_ hC⟩
  have le : n ≤ d + d * (n/d) := by
    have := Nat.mod_lt n hd
    have := Nat.div_add_mod n d
    unfold d at *
    omega
  have rle := pow_le_pow_right₀ hr le
  rw [pow_add, pow_mul] at rle
  calc c / r^d * r^n ≤ c / r^d * (r^d * (r^d)^(n/d)) :=
        mul_le_mul_of_nonneg_left rle (by positivity)
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), Fintype.card_fin]

end TruthMines.Results.TriangularCapacity
