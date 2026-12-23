module

public import TruthMines.SevenMonodromy.Groups
public import TruthMines.SevenMonodromy.Motion

/-!
# The common rational isometries are transitive up to closure

We exhibit involutions over the real multiplication field preserving
the ternary form. Their rational restrictions preserve all three trace
forms at once. For every period, its orbit under these particular
matrices meets every nonempty open of the upper half-plane.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Period

section

variable {K : Type} [Field K]

def rotation (t : K) (v : Fin 3 → K) : Module.End K (Fin 3 → K) where
  toFun x := (2 * ternary t v x / ternary t v v) • v - x
  map_add' x y := by
    have he : ternary t v (x+y) = ternary t v x + ternary t v y := by
      simp [ternary]
      ring
    rw [he, mul_add, add_div, add_smul]
    abel
  map_smul' a x := by
    have he : ternary t v (a • x) = a * ternary t v x := by
      simp [ternary, smul_eq_mul]
      ring
    rw [he, mul_left_comm, mul_div_assoc, RingHom.id_apply, smul_sub, smul_smul]

theorem rotation_apply (t : K) (v x : Fin 3 → K) :
    rotation t v x = (2 * ternary t v x / ternary t v v) • v - x := rfl

theorem rotation_twice (t : K) (v x : Fin 3 → K) :
    rotation t v (rotation t v x) = x := by
  rw [rotation_apply, rotation_apply]
  by_cases h : ternary t v v = 0
  · simp [h]
  have he (a : K) : ternary t v (a • v - x) = a * ternary t v v - ternary t v x := by
    simp [ternary, smul_eq_mul]
    ring
  rw [he, div_mul_cancel₀ _ h, show 2 * ternary t v x - ternary t v x = ternary t v x by ring, sub_sub_cancel]

theorem rotation_pair (t : K) (v x y : Fin 3 → K) :
    ternary t (rotation t v x) (rotation t v y) = ternary t x y := by
  have he (a b : K) : ternary t (a • v - x) (b • v - y) =
      a*b*ternary t v v - a*ternary t v y - b*ternary t v x + ternary t x y := by
    simp [ternary, smul_eq_mul]
    ring
  rw [rotation_apply, rotation_apply, he]
  by_cases h : ternary t v v = 0
  · simp [h]
  field_simp
  ring

end

theorem place_u : place u = (α : ℂ) := by
  change place ⟨0,1⟩ = _
  simp [place_apply]

theorem rotate_overC (v x : Fin 3 → E) :
    overC (rotation u v x) = rotation (α : ℂ) (overC v) (overC x) := by
  funext i
  simp [rotation_apply, overC, smul_eq_mul, ternary, place_u, map_ofNat]

def rationalTurn (v : Fin 3 → ℚ) : RatMat :=
  LinearMap.toMatrix' (underlying (rotation u (fun i => (v i : E))))

theorem turn_apply (v : Fin 3 → ℚ) (x : Six) :
    vector (rationalTurn v *ᵥ x) = rotation u (fun i => (v i : E)) (vector x) := by
  rw [rationalTurn, LinearMap.toMatrix'_mulVec, underlying_apply]

theorem involution (v : Fin 3 → ℚ) (x : Six) :
    rationalTurn v *ᵥ rationalTurn v *ᵥ x = x := by
  apply groups.injective
  change vector _ = vector _
  rw [turn_apply, turn_apply, rotation_twice]

def SimultaneousIsometry (f : RatMat) : Prop :=
  (∀ x : Six, f *ᵥ f *ᵥ x = x) ∧
    ∀ x y : Six, pair untwisted (f *ᵥ x) (f *ᵥ y) = pair untwisted x y ∧
      pair atSeven (f *ᵥ x) (f *ᵥ y) = pair atSeven x y ∧
      pair otherSeven (f *ᵥ x) (f *ᵥ y) = pair otherSeven x y

theorem turn_isometry (v : Fin 3 → ℚ) : SimultaneousIsometry (rationalTurn v) := by
  refine ⟨involution v,fun x y => ?_⟩
  simp only [trace_untwisted, trace_first, trace_second, turn_apply, rotation_pair, and_self]

theorem coordinate_centre (v : Fin 3 → ℚ) :
    overC (fun i => (v i : E)) = toC (frame α s r (rationalCentre v)) := by
  have he : frame α s r (rationalCentre v) = fun i => (v i : ℝ) :=
    frameEquiv.apply_symm_apply _
  rw [he]
  funext i
  simp [overC, toC]

theorem centre_norm (x : Fin 3 → ℝ) :
    ternary (α : ℂ) (toC (frame α s r x)) (toC (frame α s r x)) =
      2 * ((weight : ℂ) * discriminant x) := by
  simpa only [toC, ternary, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_ofNat] using congrArg Complex.ofReal (norm_real x)

theorem rotation_transport {x : Fin 3 → ℝ} (hx : 0 < discriminant x)
    {z : ℂ} (hz : 0 < z.im) :
    (discriminant x : ℂ) •
      rotation (α : ℂ) (toC (frame α s r x)) (frame (α : ℂ) s r (nullVec z)) =
      den x z ^ 2 • frame (α : ℂ) s r (nullVec (half x z)) := by
  have hd : (discriminant x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hw : (weight : ℂ) ≠ 0 := by exact_mod_cast weight_pos.ne'
  have he (c : ℂ) : (discriminant x : ℂ) *
      (2 * ((weight : ℂ) * c) / (2 * ((weight : ℂ) * (discriminant x : ℂ)))) = c := by
    field_simp
  rw [rotation_apply, centre_norm, mixed_real, smul_sub, smul_smul, he, ← frame_real,
    ← map_smul, ← map_smul, ← map_sub, ← null_action hx hz, map_smul]

theorem turn_period {v : Fin 3 → ℚ} (h : 0 < discriminant (rationalCentre v))
    {z : ℂ} (hz : 0 < z.im) :
    (discriminant (rationalCentre v) : ℂ) • (extend (rationalTurn v) *ᵥ line z) =
      den (rationalCentre v) z ^ 2 • line (half (rationalCentre v) z) := by
  unfold line conic rationalTurn
  rw [extension_on_basis _ _ (rotate_overC _), coordinate_centre,
    ← map_smul, rotation_transport h hz, map_smul]

theorem dense_isometries {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    {G : Set ℂ} (ho : IsOpen G) (hg : w ∈ G) :
    ∃ (M : RatMat) (t c : ℂ), SimultaneousIsometry M ∧ 0 < t.im ∧ t ∈ G ∧
      c ≠ 0 ∧ extend M *ᵥ line z = c • line t := by
  obtain ⟨v,hv,hm⟩ := move_rational hz hw ho hg
  have hd : (discriminant (rationalCentre v) : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  refine ⟨rationalTurn v,_,den (rationalCentre v) z ^ 2 / (discriminant (rationalCentre v) : ℂ),
    turn_isometry v,to_upper hv hz,hm,div_ne_zero (pow_ne_zero _ (den_nonzero hv hz)) hd,?_⟩
  apply smul_right_injective _ hd
  dsimp only
  rw [turn_period hv hz, smul_smul, mul_div_cancel₀ _ hd]

end Period

end

end TruthMines.SevenMonodromy
