module

public import TruthMines.OddTrace.Product

/-!
# Equations for incidence in the tensor product

The intermediate coordinate is linear in the two abscissas with
coefficients in the constant field. Hence both incidence equations
are regular functions on the product.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open Polynomial

variable {k F L : Type*} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

def liftCoord (P : k[X]) (j l r : k) : ProductRing P j l :=
  let m := fun c : k => left P j l ⟨C (C c),0⟩
  (right P j l ⟨X,0⟩ - m (r⁻¹) * left P j l ⟨X,0⟩) * m ((r-r⁻¹)⁻¹)

def equationX (P : k[X]) (j l r : k) : ProductRing P j l :=
  let z := liftCoord P j l r
  z^2+1-left P j l ⟨X,0⟩*z

def equationY (P : k[X]) (j l r : k) : ProductRing P j l :=
  let z := liftCoord P j l r
  let m := fun c : k => left P j l ⟨C (C c),0⟩
  (m r)^3 * right P j l ⟨0,1⟩ * (z+m j) - left P j l ⟨0,1⟩ * (m r*z+m l)

variable {P : k[X]} {j l : k} {s : F} (a : Point P j s L) (b : Point P l s L)

theorem value_ground (c : k) : value a ⟨C (C c),0⟩ = algebraMap k L c :=
  (value a).commutes c

theorem pair_lift (r : k) :
    pair a b (liftCoord P j l r) = root (algebraMap k L r) a.x b.x := by
  simp only [liftCoord,map_mul,map_sub,pair_left,pair_right,value_ground,
    (values a).2.1,(values b).2.1,map_inv₀,root,div_eq_mul_inv]

theorem prime_incident (r : k) :
    equationX P j l r ∈ (prime a b).asIdeal ∧ equationY P j l r ∈ (prime a b).asIdeal ↔
      Incident (algebraMap k L r) a b := by
  change pair a b (equationX P j l r) = 0 ∧ pair a b (equationY P j l r) = 0 ↔ _
  simp only [equationX,equationY,map_sub,map_pow,map_add,map_one,map_mul,pair_left,
    pair_right,pair_lift,value_ground,(values a).2.1,(values a).2.2,(values b).2.2,
    sub_eq_zero,Incident,← IsScalarTower.algebraMap_apply]

theorem incident_of_le {a' : Point P j s L} {b' : Point P l s L} {r : k}
    (h : Incident (algebraMap k L r) a b) (hle : prime a b ≤ prime a' b') :
    Incident (algebraMap k L r) a' b' := by
  have H := (prime_incident a b r).mpr h
  exact (prime_incident a' b' r).mp ⟨hle H.1,hle H.2⟩

end Graph

end Twist

end

end TruthMines.OddTrace
