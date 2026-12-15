import TruthMines.CubicSurfaces.Data

/-! # Nonvanishing of the normalized third coordinate -/

open Finset Filter MvPolynomial TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {F : Form} {m K l n : ℕ} {ι : Type}

lemma slice_plane (F : Form) (u : Vec ℚ) (hc : u 2 = 0) (hw : u 3 = 1) :
    eval ![u 0,u 1] (slice (0 : ℚ) F) = value F u := by
  unfold value
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add,hp,hr]
  | mul_X p j hp =>
    rw [map_mul,map_mul,hp,map_mul,map_mul,map_X,eval_X]
    fin_cases j <;> simp [hc,hw]

lemma slice_nonzero (h : F.IsHomogeneous 3) {x : Point} (hx : OffLines F x)
    (hw : x 3 ≠ 0) (hc : frame x ℚ 2 = 0) : slice (0 : ℚ) F ≠ 0 := by
  let v : Vec ℚ := ![1,0,0,0]
  have hv : v ≠ 0 := fun he => one_ne_zero (show (1:ℚ) = 0 from congrFun he 0)
  intro he
  apply nonzero_line h hw hx (show v 3 = 0 from rfl) hv
  apply Polynomial.funext
  intro t
  have hw' : frame x ℚ 3 = 1 := frame_last _ _ (by exact_mod_cast hw)
  rw [line_value,← slice_plane _ _ (by simp [v,along,hc]) (by simp [v,along,hw']),
    he,map_zero,Polynomial.eval_zero]

lemma extension_ne (h : F.IsHomogeneous 3) {u : Ultrafilter ι} {w : ι → Batch F m K l n}
    (hi : AlgebraicIndependent ℚ (coordinates u w)) (j : Fin m) : extension u w j ≠ 0 := by
  intro hz
  have he : ∀ᶠ i in u, frame ((w i).pts j) ℚ 2 = 0 := Ultrafield.mk_eq_zero.mp hz
  let f (k : Fin 2) : Slot m := some (j,k)
  let P := slice (0 : ℚ) F
  have hp : aeval (coordinates u w) (rename f P) = 0 := by
    rw [eval_up,up,Ultrafield.mk_eq_zero]
    filter_upwards [he] with i hi'
    have hw := (w i).chart j
    rw [eval_rename,show (w i).coord ∘ f = proj ((w i).pts j) by
      ext k; fin_cases k <;> rfl]
    have hw' : frame ((w i).pts j) ℚ 3 = 1 := frame_last _ _ (by exact_mod_cast hw.last)
    exact (slice_plane F _ hi' hw').trans (frame_zero h ℚ hw.zero)
  obtain ⟨i,hi'⟩ := he.exists
  have hw := (w i).chart j
  apply slice_nonzero h hw.off hw.last hi'
  have hf : Function.Injective f := by intro a b e; simpa [f] using e
  apply rename_injective f hf
  rw [map_zero]
  exact algebraicIndependent_iff.mp hi _ hp

end CubicSurfaces
