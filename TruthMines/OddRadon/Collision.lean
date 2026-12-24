module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Parabolic group cohomology at the two colliding inverse images of a node

Both positive meridians have the same Picard–Lefschetz action. The
coefficient group may include any constant system, without choosing
a rational splitting or dividing by a multiplicity.
-/

@[expose] public section

namespace TruthMines.OddRadon

noncomputable section

namespace Collision

open groupCohomology

abbrev Loops := FreeGroup Bool

def winding (b : Bool) (g : Loops) : ℤ :=
  (FreeGroup.lift (fun x => Multiplicative.ofAdd (if x = b then (1 : ℤ) else 0)) g).toAdd

@[simp] theorem winding_one (b : Bool) : winding b 1 = 0 := by
  unfold winding
  rw [map_one]
  rfl

@[simp] theorem winding_of (x b : Bool) :
    winding b (FreeGroup.of x) = if x = b then 1 else 0 := by
  unfold winding
  rw [FreeGroup.lift_apply_of]
  rfl

@[simp] theorem winding_mul (b : Bool) (x y : Loops) :
    winding b (x*y) = winding b x + winding b y := by
  unfold winding
  rw [map_mul]
  rfl

def total (g : Loops) := winding false g + winding true g

@[simp] theorem total_of (x : Bool) : total (FreeGroup.of x) = 1 := by
  cases x <;> simp [total]

theorem total_mul (g h : Loops) : total (g*h) = total g + total h := by
  simp only [total, winding_mul]
  abel

variable (P : Type) [AddCommGroup P]

def block (m : ℤ) : Module.End ℤ (P × P) where
  toFun u := (u.1 + m • u.2, u.2)
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, smul_add]
    change (u.1 + v.1 + (m • u.2 + m • v.2),u.2+v.2) =
      (u.1 + m • u.2 + (v.1 + m • v.2), u.2+v.2)
    congr 1
    abel
  map_smul' c u := by
    change (c • u.1 + m • (c • u.2), c • u.2) = (c • (u.1 + m • u.2), c • u.2)
    rw [smul_add, smul_comm m c]

def action : Representation ℤ Loops (P × P) where
  toFun g := block P (total g)
  map_one' := by
    apply LinearMap.ext
    intro u
    change (u.1 + total 1 • u.2, u.2) = u
    simp [total]
  map_mul' g h := by
    apply LinearMap.ext
    intro u
    change (u.1 + total (g*h) • u.2, u.2) =
      (u.1 + total h • u.2 + total g • u.2, u.2)
    rw [total_mul, add_smul, add_comm (total g • u.2), add_assoc]

abbrev coeff := Rep.of (action P)

variable {P}

theorem ρ_apply (g : Loops) (u : P × P) :
    (coeff P).ρ g u = (u.1 + total g • u.2, u.2) := rfl

theorem meridian (b : Bool) (u : P × P) :
    (coeff P).ρ (FreeGroup.of b) u = (u.1 + u.2, u.2) := by
  rw [ρ_apply, total_of, one_smul]

end Collision

end

end TruthMines.OddRadon
