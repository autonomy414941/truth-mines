module

public import TruthMines.OddRamifiedKugaSatake.Action
public import TruthMines.OddRamifiedKugaSatake.Plane

/-!
# An affine chart with three independent parameters

Take the plane over an arbitrary characteristic-zero field containing
a square root of two. The algebraically closed overfield, its two coordinates,
the three coefficients of the binary quadratic and the forms are explicit.
No unramified-fibre, dimension or nonvanishing hypothesis is needed on
the generic geometric point of the plane.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

variable {B K : Type*} [Field B] [Field K] [Algebra B K]
  {s x t : K}

/-- The binary quadratic on the affine chart where the marked coordinate is one. -/
def binary (p q r t : K) := p + q * t + r * t ^ 2

theorem wedgeBase_flip (t x : K) (h : wedgeBase B t x ≠ 0) :
    wedgeBase B x t ≠ 0 := by
  intro he
  apply h
  rw [wedgeBase_apply] at he ⊢
  have h' := ExteriorAlgebra.ι_add_mul_swap (R := K)
    (KaehlerDifferential.D B K x) (KaehlerDifferential.D B K t)
  rwa [he, add_zero] at h'

theorem binary_not_exceptional [CharZero K] {p q r : K} (hr : r ≠ 0)
    (dx : wedgeBase B t x ≠ 0)
    (dp : wedgeBase B x p = 0) (dq : wedgeBase B x q = 0) (dr : wedgeBase B x r = 0) :
    1 ^ 2 - 4 * binary p q r t ≠ 0 ∧ 1 ^ 2 + 4 * binary p q r t ≠ 0 := by
  have dt := wedgeBase_flip t x dx
  have hn (c : K) (dc : wedgeBase B x c = 0) : binary p q r t ≠ c := by
    intro h
    exact hr (quad_free _ dt dr dq (by simp [dp, dc] : wedgeBase B x (p - c) = 0)
      (by unfold binary at h; linear_combination h)).1
  constructor
  · intro h
    apply hn (1 / 4) (by simp [div_eq_mul_inv, Derivation.leibniz_inv])
    linear_combination -h / 4
  · intro h
    apply hn (-1 / 4) (by simp [div_eq_mul_inv, Derivation.leibniz_inv])
    linear_combination h / 4

open KaehlerDifferential

variable [CharZero K] [IsAlgClosed K]

/-- An explicit double cover point exists over the generic horizontal
coordinate, and the action on its nonzero two-form has weight `2 - s`. -/
theorem affine_twist {p q r : B} (hr : r ≠ 0) (hs : s ^ 2 = 2)
    (ds : wedgeBase B t s = 0) (dx : wedgeBase B t x ≠ 0) :
    let k := binary (algebraMap B K p) (algebraMap B K q) (algebraMap B K r) t
    (∃ y : K, y ^ 2 = sextic 1 t k x) ∧
      ∀ y : K, y ^ 2 = sextic 1 t k x →
        sexticForm B t (x, y) ≠ 0 ∧
        toSextic s 1 t k (toOctic s 1 t k (sexticForm B t)) (x, y) =
          (2 - s) • sexticForm B t (x, y) := by
  intro k
  refine ⟨IsAlgClosed.exists_pow_nat_eq _ zero_lt_two, fun y hy => ?_⟩
  obtain ⟨hm, hp⟩ := binary_not_exceptional
    (show algebraMap B K r ≠ 0 by simpa using hr) dx
    ((wedgeBase B x).map_algebraMap p) ((wedgeBase B x).map_algebraMap q)
    ((wedgeBase B x).map_algebraMap r)
  exact composite_trace hs one_ne_zero hm hp ds (wedgeBase B t).map_one_eq_zero
    (wedgeBase_self _) (by simp [k, binary, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap]) dx hy

/-- The two projections, in opposite directions, compute a quadratic
twist over the geometric function field for every nondegenerate binary
parameter in this chart. -/
theorem geometric_twist [CharZero B] (s p q r : B) (hs : s ^ 2 = 2) (hr : r ≠ 0) :
    let f := algebraMap B (GeometricField B)
    let t := pencil B
    let x := horizontal B
    let k := binary (f p) (f q) (f r) t
    (∃ y : GeometricField B, y ^ 2 = sextic 1 t k x) ∧
      ∀ y : GeometricField B, y ^ 2 = sextic 1 t k x →
        sexticForm B t (x, y) ≠ 0 ∧
        toSextic (f s) 1 t k (toOctic (f s) 1 t k (sexticForm B t)) (x, y) =
          (2 - f s) • sexticForm B t (x, y) := by
  exact affine_twist (p := p) (q := q) hr
    (show algebraMap B (GeometricField B) s ^ 2 = 2 by rw [← map_pow, hs, map_ofNat])
    ((wedgeBase B (pencil B)).map_algebraMap s) (geometric_wedge_ne B)

end TruthMines.OddRamifiedKugaSatake
