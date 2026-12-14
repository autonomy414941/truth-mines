import TruthMines.CubicSurfaces.Generic

/-! # The coordinates and their lifts to the surface -/

open Finset Filter MvPolynomial TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {F : Form} {m K l n : ℕ} {ι : Type} {L E : Type} [Field L] [Field E]

def lift (z : Slot m → L) (c : Fin m → L) (i : Fin m) : Vec L :=
  ![z (some (i,0)),z (some (i,1)),c i,1]

def grad (F : Form) (z : Slot m → L) (c : Fin m → L) (i : Fin m) :=
  fun j => value (pderiv j F) (lift z c i)

def Batch.last (w : Batch F m K l n) (i : Fin m) := frame (w.pts i) ℚ 2

def extension (u : Ultrafilter ι) (w : ι → Batch F m K l n) (j : Fin m) : Limit u :=
  up u fun i => (w i).last j

lemma Batch.lift_eq (w : Batch F m K l n) (i : Fin m) :
    lift w.coord w.last i = frame (w.pts i) ℚ := by
  ext j
  fin_cases j
  · rfl
  · rfl
  · rfl
  · exact (frame_last _ ℚ (by exact_mod_cast (w.chart i).last)).symm

lemma map_lift (z : Slot m → L) (c : Fin m → L) (i : Fin m) (φ : L →+* E) (j : Fin 4) :
    φ (lift z c i j) = lift (φ ∘ z) (φ ∘ c) i j := by
  fin_cases j <;> simp [lift]

lemma map_form (F : Form) (x : Vec L) (φ : L →+* E) :
    φ (value F x) = value F (φ ∘ x) := by
  unfold value
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add,hp,hr]
  | mul_X p j hp => simp only [map_mul,map_X,eval_X,hp,Function.comp_apply]

lemma map_grad (F : Form) (z : Slot m → L) (c : Fin m → L) (i : Fin m) (j : Fin 4)
    (φ : L →+* E) : φ (grad F z c i j) = grad F (φ ∘ z) (φ ∘ c) i j := by
  unfold grad
  rw [map_form,show φ ∘ lift z c i = _ from funext (map_lift z c i φ)]

lemma up_lift (u : Ultrafilter ι) (w : ι → Batch F m K l n) (j : Fin m) (k : Fin 4) :
    up u (fun i => lift (w i).coord (w i).last j k) =
      lift (coordinates u w) (extension u w) j k := by
  fin_cases k
  · rfl
  · rfl
  · rfl
  · exact map_one (up u)

lemma up_form (u : Ultrafilter ι) (w : ι → Batch F m K l n) (j : Fin m) (G : Form) :
    up u (fun i => value G (lift (w i).coord (w i).last j)) =
      value G (lift (coordinates u w) (extension u w) j) := by
  unfold value
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C,eval_C,Int.coe_castRingHom]
    exact map_intCast (up u) a
  | add p r hp hr =>
    simp only [map_add,← hp,← hr]
    exact map_add (up u) _ _
  | mul_X p k hp =>
    simp only [map_mul,map_X,eval_X,← hp,← up_lift]
    exact map_mul (up u) _ _

end CubicSurfaces
