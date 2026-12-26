module

public import TruthMines.Results.SphericalPoints.Lifts
public import Mathlib.Data.ZMod.Basic

/-!
# Congruent completions of primitive vectors

The second column of an oriented integral basis is defined up to
addition of a multiple of the first column. This permits matching
the whole basis modulo any prescribed period.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

lemma combine_det {R : Type*} [CommRing R] {u v : R × R} (h : det u v = 1)
    (w : R × R) : act u v (det w v, det u w) = w := by
  ext <;> simp only [act,det] <;> unfold det at h
  · linear_combination w.1 * h
  · linear_combination w.2 * h

theorem Frame.congruent (M : Frame) {v : ℤ × ℤ} {m : ℕ} (hv : IsCoprime v.1 v.2)
    (h : liftVec (ZMod m) M.u = liftVec (ZMod m) v) :
    ∃ P : Frame, P.u = v ∧ liftVec (ZMod m) M.u = liftVec (ZMod m) P.u ∧
      liftVec (ZMod m) M.v = liftVec (ZMod m) P.v := by
  obtain ⟨N,rfl⟩ := Frame.complete hv
  let a := det M.v N.v
  refine ⟨N.mul (shear a),N.apply_left,?_,?_⟩
  · rwa [Frame.mul_u, show (shear a).u = (1,0) from rfl, Frame.apply_left]
  · have he := combine_det (N.over (ZMod m)) (liftVec (ZMod m) M.v)
    rw [show det (liftVec (ZMod m) N.u) (liftVec (ZMod m) M.v) = 1 by rw [← h,M.over],
      det_cast] at he
    rw [Frame.mul_v, Frame.apply, liftVec_act, shear_v]
    exact he.symm

variable {s : Signature} {e : Equation} {f : Chart s e}

lemma Chart.congruent (f : Chart s e) {M N : Frame} {m : ℕ}
    (hu : liftVec (ZMod m) M.u = liftVec (ZMod m) N.u)
    (hv : liftVec (ZMod m) M.v = liftVec (ZMod m) N.v) (i : Slot) (j : ℕ) :
    ((f.move M).G i).coeff j ≡ ((f.move N).G i).coeff j [ZMOD (m : ℤ)] := by
  have he : ((f.move M).G i).map (Int.castRingHom (ZMod m)) =
      ((f.move N).G i).map (Int.castRingHom (ZMod m)) := by
    simp only [Chart.move, ← slice_map]
    exact congrArg₂ (slice _ _) hu hv
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  have hh := congrArg (fun p => Polynomial.coeff p j) he
  simpa only [coeff_map, Int.coe_castRingHom] using hh

end SphericalPoints
