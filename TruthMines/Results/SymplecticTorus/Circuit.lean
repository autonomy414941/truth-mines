module

public import TruthMines.Results.SymplecticTorus.Fixed
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}


variable {k : G} {v : V}

lemma Scale.double (hg : A.Scale g 4) (hx : x ∈ A.normal g) :
    A.move g x = (2:ℝ) • x := by rw [move_apply,hg.minus hx]; module

lemma Scale.symmetric (hg : A.Scale g 4) (x y : V) :
    ⟪A.move g x,y⟫ = ⟪x,A.move g y⟫ := by rw [inner_move,hg.inv_eq]

lemma Adjacent.sum_norm (p : A.Adjacent g h) (q : A.Adjacent g k)
    (hx : x ∈ A.normal g) (hy : y ∈ A.normal h) (hz : z ∈ A.normal k)
    (e : x + y + z = 0) :
    2 * ⟪A.move g y + x,A.move g y + x⟫ + 2 * ⟪x,x⟫ = ⟪y,y⟫ + ⟪z,z⟫ := by
  have hd : A.move g z = -(A.move g y) - (2:ℝ) • x := by
    have h := congrArg (A.move g) e
    rw [map_add,map_add,p.src.double hx,map_zero] at h
    rw [eq_neg_of_add_eq_zero_right h]
    module
  have h := q.symm.norm hz
  simp only [hd, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_neg_left, inner_neg_right, p.symm.norm hy] at h
  rw [inner_add_left,inner_add_right,inner_add_right,p.symm.norm hy]
  linarith

/-- Three vectors on three pairwise adjacent lines summing to zero have
the same length, with each projecting to minus one half of each other. -/
lemma Adjacent.zero_sum (p : A.Adjacent g h) (q : A.Adjacent g k) (r : A.Adjacent h k)
    (hx : x ∈ A.normal g) (hy : y ∈ A.normal h) (hz : z ∈ A.normal k)
    (e : x + y + z = 0) : A.move g y = -x := by
  have a := p.sum_norm q hx hy hz e
  have b := r.sum_norm p.symm hy hz hx (by convert e using 1; abel)
  have c := q.symm.sum_norm r.symm hz hx hy (by convert e using 1; abel)
  apply eq_neg_iff_add_eq_zero.mpr
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have h₁ := real_inner_self_nonneg (x := A.move h z + y)
  have h₂ := real_inner_self_nonneg (x := A.move k x + z)
  have h₃ := real_inner_self_nonneg (x := A.move g y + x)
  linarith

variable [FiniteDimensional ℝ V]

lemma Adjacent.braid (p : A.Adjacent g h) : h*g*h⁻¹ = g*h*g⁻¹ := by
  have he := p.conjugate
  calc
    _ = g⁻¹*((g*h)*g*(g*h)⁻¹)*g := by group
    _ = _ := by rw [he,p.src.inv_eq]

lemma Adjacent.circuit (p : A.Adjacent g h) (q : A.Adjacent g k) (r : A.Adjacent h k) :
    Commute ((h*g*k)*(h*g*k)) g := by
  let a := h*g
  let b := k*h
  let c := g*k
  have h₁ : c*g*c⁻¹ = k := q.conjugate
  have h₂ : b*k*b⁻¹ = h := r.symm.conjugate
  have h₃ : a*h*a⁻¹ = g := p.symm.conjugate
  have he : (h*g*k)*(h*g*k) = a*(b*c) := by dsimp [a,b,c]; group
  rw [he]
  change a*(b*c)*g = g*(a*(b*c))
  apply mul_right_cancel (b := (a*(b*c))⁻¹)
  rw [mul_inv_cancel_right,show a*(b*c)*g*(a*(b*c))⁻¹ = a*(b*(c*g*c⁻¹)*b⁻¹)*a⁻¹ by group,
    h₁,h₂,h₃]

lemma FixedVector.circuit_sum (hv : A.FixedVector g v)
    (p : A.Adjacent g h) (q : A.Adjacent g k) (r : A.Adjacent h k) :
    A.move g (A.move k v - A.move h v) +
      A.move h (A.ρ g (A.move k v)) + (-A.move k (A.ρ g (A.move h v))) = 0 := by
  have e := congrArg (A.ρ ((h*g*k)⁻¹)) (hv.fixed _ (p.circuit q r))
  rw [rho_mul A (h*g*k),rho_inv_apply, mul_inv_rev,mul_inv_rev,
    p.src.inv_eq,p.dst.inv_eq,q.dst.inv_eq] at e
  simp only [rho_mul] at e
  simp only [move_apply, map_sub,hv.self]
  rw [e]
  abel

omit [FiniteDimensional ℝ V] in
lemma move_I (A : Action G V Λ) (g : G) (x : V) :
    A.move g (A.I x) = A.I (A.move g x) := by rw [move_apply,move_apply,map_sub,A.commI]

omit [FiniteDimensional ℝ V] in
lemma move_J (A : Action G V Λ) (g : G) (x : V) :
    A.move g (A.J x) = A.J (A.move g x) := by rw [move_apply,move_apply,map_sub,A.commJ]

/-- The fixed vector induces the same covector on any two neighbors up to
sign. First consider three mutually adjacent lines. -/
lemma FixedVector.triangle (hv : A.FixedVector g v)
    (p : A.Adjacent g h) (q : A.Adjacent g k) (r : A.Adjacent h k) :
    A.move g (A.move k v) = A.move g (A.move h v) ∨
    A.move g (A.move k v) = -A.move g (A.move h v) := by
  let X := A.move g (A.move k v - A.move h v)
  let Y := A.move h (A.ρ g (A.move k v))
  let Z := -A.move k (A.ρ g (A.move h v))
  have hx : X ∈ A.normal g := A.move_mem _ _
  have hy : Y ∈ A.normal h := A.move_mem _ _
  have hz : Z ∈ A.normal k := (A.normal k).neg_mem (A.move_mem _ _)
  have e : X + Y + Z = 0 := hv.circuit_sum p q r
  by_cases he : X = 0
  · left
    exact sub_eq_zero.mp ((map_sub (A.move g) _ _).symm.trans he)
  right
  have hy' := p.symm.zero_sum r q hy hx hz (by convert e using 1; abel)
  have hz' := q.symm.zero_sum r.symm p hz hx hy (by convert e using 1; abel)
  have ha : A.move h X + A.move k X = (1:ℝ) • X := by
    rw [hy',hz',one_smul,← neg_add,← eq_neg_iff_add_eq_zero.mpr (show X + (Y+Z) = 0 by
      rw [← add_assoc,e])]
  have hb (u : V) (hu : u ∈ A.normal g) : A.move h u + A.move k u = u := by
    have h₀ := hv.mirror.extend hx he (A.move h + A.move k)
      (fun y => by simp only [LinearMap.add_apply, move_I, map_add])
      (fun y => by simp only [LinearMap.add_apply, move_J, map_add]) (r := 1) ha hu
    rwa [LinearMap.add_apply, one_smul] at h₀
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← map_add]
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  let u := A.move g (A.move k v + A.move h v)
  have hu : u ∈ A.normal g := A.move_mem _ _
  change ⟪A.move g (A.move k v + A.move h v),u⟫ = 0
  rw [p.src.symmetric,p.src.double hu,real_inner_smul_right,inner_add_left,
    q.dst.symmetric,p.dst.symmetric,add_comm ⟪v,A.move k u⟫,← inner_add_right,hb u hu]
  have ht := (Submodule.mem_orthogonal' _ _).mp (mem_perp_iff.mpr hv.self) _ hu
  rw [ht,mul_zero]

end TruthMines.Results.SymplecticTorus.Action
