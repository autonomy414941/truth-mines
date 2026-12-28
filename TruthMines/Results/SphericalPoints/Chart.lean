module

public import TruthMines.Results.SphericalPoints.Scalar

/-!
# Rational charts with a fixed common denominator
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {s : Signature} {e : Equation}

structure Chart (s : Signature) (e : Equation) where
  F : Slot → ℚ[X]
  eqs : Identities s (cast e.A) F
  nz : ∀ i, F i ≠ 0
  G : Slot → ℤ[X]
  model : ∀ i, (G i).map (Int.castRingHom ℚ) = C (denom s : ℚ) * F i

lemma denom_ne (s : Signature) (K : Type*) [Field K] [CharZero K] :
    (denom s : K) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos s).ne'

namespace Chart

variable (f : Chart s e)

@[ext] lemma ext {f g : Chart s e} (h : f.F = g.F) : f = g := by
  have he : f.G = g.G := by
    funext i
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [f.model, h, g.model]
  cases f; cases g; cases h; cases he; rfl

lemma ext_model {f g : Chart s e} (h : f.G = g.G) : f = g := by
  apply ext
  funext i
  apply mul_left_cancel₀ (C_ne_zero.mpr (denom_ne s ℚ))
  rw [← f.model, h, g.model]

lemma degree (i : Slot) : (f.G i).natDegree ≤ s.n i := by
  rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective,
    f.model, natDegree_C_mul (denom_ne s ℚ)]
  exact f.eqs.degree i

def move (M : Frame) : Chart s e where
  F := change s f.F (liftVec ℚ M.u) (liftVec ℚ M.v)
  eqs := f.eqs.reframe (M.over ℚ)
  nz := f.eqs.change_ne f.nz (M.over ℚ)
  G i := slice (s.n i) (f.G i) M.u M.v
  model i := slice_model (f.model i) _ _ _

@[simp] lemma move_base : f.move Frame.base = f := by
  apply ext
  simpa only [move, Frame.base, liftVec, Int.cast_one, Int.cast_zero] using f.eqs.change_base

@[simp] lemma move_mul (M N : Frame) : (f.move M).move N = f.move (M.mul N) := by
  apply ext
  simp only [move, Frame.mul, liftVec_act, change_act]

section Over

variable (K : Type*) [Field K] [CharZero K]

def over (i : Slot) : K[X] := (f.F i).map (Rat.castHom K)

lemma identities : Identities s (fun i => (e.A i : K)) (f.over K) := by
  simpa only [cast, map_intCast, over] using! f.eqs.map (Rat.castHom K)

lemma nonzero (i : Slot) : f.over K i ≠ 0 := map_ne_zero (f.nz i)

lemma over_model (i : Slot) :
    (f.G i).map (Int.castRingHom K) = C (denom s : K) * f.over K i := by
  have h := congrArg (Polynomial.map (Rat.castHom K)) (f.model i)
  rw [Polynomial.map_map, Subsingleton.elim ((Rat.castHom K).comp (Int.castRingHom ℚ))
    (Int.castRingHom K), Polynomial.map_mul, Polynomial.map_C, map_natCast] at h
  exact h

lemma over_move (M : Frame) :
    (f.move M).over K = change s (f.over K) (liftVec K M.u) (liftVec K M.v) := by
  funext i
  simp only [over, move, liftVec, change, ← slice_map, map_intCast]

lemma values (u : ℤ × ℤ) (i : Slot) :
    coords s (f.over K) (liftVec K u) i = (coords s f.F (liftVec ℚ u) i : ℚ) := by
  change _ = Rat.castHom K (hom _ _ _)
  simp only [coords, over, liftVec, ← hom_map, map_intCast]

lemma output (u : ℤ × ℤ) (i : Slot) :
    ((hom (s.n i) (f.G i) u : ℤ) : K) =
      (denom s : K) * coords s (f.over K) (liftVec K u) i := by
  change Int.castRingHom K _ = _
  rw [← hom_map, f.over_model, hom_C]
  rfl

end Over

end Chart

end SphericalPoints
