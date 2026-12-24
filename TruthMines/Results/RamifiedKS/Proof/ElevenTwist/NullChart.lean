module

public import Mathlib.Tactic.LinearCombination
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Tilt

/-!
# A normalized affine chart in the period quadric

Both twisted Gram matrices vanish on the same vectors, and the
coordinate change at the ordinary point is an honest reflection.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Tilt

variable {K : Type} [Field K] [CharZero K] {u x y : K}

def correction (u r v : K) : K := (along u*r^2 + across u*v^2)/4

def line (u x y r v : K) : Four K :=
  frame u (x*(1+correction u r v)) (y*(1-correction u r v)) r v

theorem line_signed (hu : u^2 = u+1) (x y r v : K) :
    scalar K axis4 *ᵥ place u (line u x y r v) = place u (line u x y r (-v)) := by
  rw [axis4_place hu]
  simp only [line,signed hu,correction,neg_sq]

omit [CharZero K] in
theorem old_slice (u x y r v : K) :
    line u x y r v 3 = 0 ↔ v = c u*r := ternary _ _ _ _ _

variable (hu : u^2 = u+1) (hx : (2+8*u)*x^2 = 1) (hy : (22+110*u)*y^2 = -1)
include hu hx hy

theorem is_null (r v : K) :
    pair u (line u x y r v) (line u x y r v) = 0 := by
  unfold line
  rw [gram hu]
  unfold correction
  linear_combination -(1+(along u*r^2 + across u*v^2)/4)^2 * hx -
    (1-(along u*r^2 + across u*v^2)/4)^2 * hy

theorem both_null (r v : K) :
    let z := place u (line u x y r v)
    z ⬝ᵥ scalar K eight *ᵥ z = 0 ∧ z ⬝ᵥ scalar K scaled *ᵥ z = 0 := by
  simp [place_pair hu,place_pair_scaled hu,is_null hu hx hy]

theorem normalized (r v : K) :
    pair u (line u x y r v) (frame u x (-y) 0 0) = -2 := by
  unfold line
  rw [gram hu]
  linear_combination -(1+correction u r v)*hx + (1-correction u r v)*hy

theorem identifies {r v R V k : K} (ha : along u ≠ 0) (hb : across u ≠ 0)
    (he : line u x y r v = k • line u x y R V) :
    k = 1 ∧ r = R ∧ v = V := by
  have h (z : Four K) : pair u (line u x y r v) z = k * pair u (line u x y R V) z := by
    rw [he,pair,smul_dotProduct,smul_eq_mul]; rfl
  have hs := h (frame u x (-y) 0 0)
  rw [normalized hu hx hy,normalized hu hx hy] at hs
  have hk : k = 1 := by linear_combination hs/2
  have hr := h (frame u 0 0 1 0)
  have hv := h (frame u 0 0 0 1)
  simp only [hk,line,gram hu,mul_zero,add_zero,zero_sub,neg_zero,zero_add,mul_one,one_mul] at hr hv
  exact ⟨hk,mul_left_cancel₀ ha hr,mul_left_cancel₀ hb hv⟩

end Tilt

end Bend

end

end TruthMines.ElevenTwist
