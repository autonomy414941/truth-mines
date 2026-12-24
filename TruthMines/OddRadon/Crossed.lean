module

public import TruthMines.OddRadon.Collision

/-!
# Crossed homomorphisms with the prescribed local coboundary conditions

The meridians act by upper triangular blocks of size two. Vanishing on
each meridian in local cohomology leaves the difference of the two
invariant entries in global group cohomology.
-/

@[expose] public section

namespace TruthMines.OddRadon

noncomputable section

namespace Collision

open groupCohomology

variable {P : Type} [AddCommGroup P]

abbrev Cycle (P : Type) [AddCommGroup P] := cocycles₁ (coeff P)

def coord (f : Cycle P) (g : Loops) : P × P := f g

theorem coord_mul (f : Cycle P) (g h : Loops) :
    coord f (g*h) = (coeff P).ρ g (coord f h) + coord f g :=
  (mem_cocycles₁_iff f).1 f.property g h

theorem cycles_ext {f g : Cycle P}
    (h : ∀ x, coord f (FreeGroup.of x) = coord g (FreeGroup.of x)) : f = g := by
  apply cocycles₁_ext
  intro t
  change coord f t = coord g t
  induction t using FreeGroup.induction_on with
  | one => exact (cocycles₁_map_one f).trans (cocycles₁_map_one g).symm
  | of x => exact h x
  | inv_of x hx =>
    have hinj : Function.Injective ((coeff P).ρ (FreeGroup.of x)) := by
      intro u v he
      have hh := congrArg ((coeff P).ρ (FreeGroup.of x)⁻¹) he
      change ((coeff P).ρ (FreeGroup.of x)⁻¹ * (coeff P).ρ (FreeGroup.of x)) u =
        ((coeff P).ρ (FreeGroup.of x)⁻¹ * (coeff P).ρ (FreeGroup.of x)) v at hh
      rw [← map_mul, inv_mul_cancel, map_one] at hh
      exact hh
    apply hinj
    exact (cocycles₁_map_inv f _).trans ((congrArg Neg.neg hx).trans (cocycles₁_map_inv g _).symm)
  | mul x y hx hy => rw [coord_mul, coord_mul, hx, hy]

def upper (z : Bool) (e : P) : Cycle P :=
  ⟨fun t => (winding z t • e, 0), by
    rw [mem_cocycles₁_iff]
    intro g h
    rw [ρ_apply, winding_mul]
    change ((winding z g + winding z h) • e, (0:P)) =
      (winding z h • e + total g • (0:P) + winding z g • e, 0 + 0)
    rw [add_smul, smul_zero, add_zero, add_zero, add_comm]⟩

theorem coord_upper (z x : Bool) (e : P) :
    coord (upper z e) (FreeGroup.of x) = (if x = z then e else 0,0) := by
  change (winding z (FreeGroup.of x) • e,0) = _
  by_cases h : x = z <;> simp [h]

def boundary (u : P × P) : Cycle P :=
  ⟨d₀₁ (coeff P) u, d₀₁_apply_mem_cocycles₁ (A := coeff P) u⟩

theorem coord_boundary (u : P × P) (b : Bool) :
    coord (boundary u) (FreeGroup.of b) = (u.2,0) := by
  change (coeff P).ρ (FreeGroup.of b) u - u = _
  rw [meridian]
  change (u.1 + u.2 - u.1, u.2 - u.2) = _
  rw [sub_self, add_sub_cancel_left]

theorem boundary_criterion (f : Cycle P) :
    H1π (coeff P) f = 0 ↔ ∃ e : P, ∀ b, coord f (FreeGroup.of b) = (e,0) := by
  rw [H1π_eq_zero_iff]
  change (⇑f ∈ LinearMap.range (d₀₁ (coeff P)).hom) ↔ _
  constructor
  · rintro ⟨u,hu⟩
    have h : boundary (P := P) u = f := Subtype.ext hu
    rw [← h]
    exact ⟨(show P × P from u).2, coord_boundary u⟩
  · rintro ⟨e,h⟩
    have hh : boundary (0,e) = f := cycles_ext (fun b => (coord_boundary _ b).trans (h b).symm)
    exact ⟨(0,e), congrArg Subtype.val hh⟩

end Collision

end

end TruthMines.OddRadon
