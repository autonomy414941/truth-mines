module

public import TruthMines.Results.TriangularCapacity.Rates
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Lifting a code on an alphabet of layers

For each pair of labels, use a packing inside the union of those
two layers. Tiling choices can depend on the pair. Different codewords
have disjoint labels in some position, so they cannot interfere.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularCapacity

variable {A X T Y Z I : Type}

structure Layers (P : Region A X) (Y Z I : Type) where
  label : (A → X) → Z
  embed : Y → Z
  inj : Function.Injective embed
  tile : (Bool → Y) → I → Box A X
  fits : ∀ u, Function.Injective u → ∀ i w, P (point (tile u i) w)
  uses : ∀ u, Function.Injective u → ∀ i w,
    ∃ b, label (point (tile u i) w) = embed (u b)
  sep : ∀ u, Function.Injective u → ∀ i j w z,
    point (tile u i) w = point (tile u j) z → i = j ∧ w = z

variable [Fintype I] {P : Region A X}

private def Layers.code (L : Layers P Y Z I)
    [Fintype T] (C : Code (A := Unit) (X := Y) (fun _ => True) T) : Code P T where
  I := C.I × (T → I)
  finite := inferInstance
  box i t := L.tile (C.box i.1 t ()) (i.2 t)
  fits i t w := L.fits _ (symbol_injective C i.1 t) _ w
  sep := by
    rintro ⟨i,f⟩ ⟨j,g⟩ w z e
    choose b hb using fun t => L.uses _ (symbol_injective C i t) (f t) (w t)
    choose c hc using fun t => L.uses _ (symbol_injective C j t) (g t) (z t)
    have ij : i = j := by
      refine (C.sep i j (fun t _ => b t) (fun t _ => c t) ?_).1
      intro t
      funext a
      exact L.inj ((hb t).symm.trans ((congrArg L.label (e t)).trans (hc t)))
    subst j
    have same := fun t => L.sep _ (symbol_injective C i t) (f t) (g t) (w t) (z t) (e t)
    exact ⟨Prod.ext rfl (funext fun t => (same t).1), funext fun t => (same t).2⟩

theorem Layers.lift (L : Layers P Y Z I) {r : ℝ} (h : Full Y r) :
    Rate P (Fintype.card I * r) := by
  obtain ⟨nr,c,hc,h⟩ := h
  refine ⟨by positivity, c, hc, fun T _ => ?_⟩
  obtain ⟨C,hC⟩ := h T
  refine ⟨L.code C, ?_⟩
  change _ ≤ (Fintype.card (C.I × (T → I)) : ℝ)
  rw [Fintype.card_prod, Fintype.card_fun, Nat.cast_mul, Nat.cast_pow, mul_pow]
  convert mul_le_mul_of_nonneg_right hC
    (by positivity : 0 ≤ (Fintype.card I : ℝ) ^ Fintype.card T) using 1
  ring

end TruthMines.Results.TriangularCapacity
