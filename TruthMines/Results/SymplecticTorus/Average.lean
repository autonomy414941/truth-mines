module

public import TruthMines.Results.SymplecticTorus.Pullback
public import TruthMines.Results.SymplecticTorus.FixedDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}


/-- A Kähler two-form on the normal wedged with a fixed covector. -/
def wedge (A : Action G V Λ) (g : G) (v : V) : Trilinear V := by
  let b (u w : V) := ⟪A.I (A.move g u), A.move g w⟫
  let t (u w z : V) := b u w * ⟪z,v⟫ + b w z * ⟪u,v⟫ + b z u * ⟪w,v⟫
  refine LinearMap.mk₂ ℝ
    (fun u w => { toFun := t u w
                  map_add' := ?_
                  map_smul' := ?_ }) ?_ ?_ ?_ ?_
  · intros
    simp only [t,b,map_add,inner_add_left,inner_add_right]
    ring
  · intros
    simp only [t,b,map_smul,real_inner_smul_left,real_inner_smul_right,smul_eq_mul,RingHom.id_apply]
    ring
  all_goals
    intros
    ext
    simp only [t,b,LinearMap.coe_mk, AddHom.coe_mk,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      smul_eq_mul]
    ring

lemma wedge_apply (A : Action G V Λ) (g : G) (v x y z : V) :
    A.wedge g v x y z =
      ⟪A.I (A.move g x),A.move g y⟫ * ⟪z,v⟫ +
      ⟪A.I (A.move g y),A.move g z⟫ * ⟪x,v⟫ +
      ⟪A.I (A.move g z),A.move g x⟫ * ⟪y,v⟫ := rfl

lemma wedge_skew (A : Action G V Λ) (g : G) (v x y z : V) :
    A.wedge g v x y z = -A.wedge g v y x z := by
  have he (u w : V) : ⟪A.I u,w⟫ = -⟪A.I w,u⟫ := by rw [i_skew,real_inner_comm u]
  rw [wedge_apply,wedge_apply,he (A.move g x) (A.move g y),
    he (A.move g y) (A.move g z),he (A.move g z) (A.move g x)]
  ring

lemma wedge_cyclic (A : Action G V Λ) (g : G) (v x y z : V) :
    A.wedge g v x y z = A.wedge g v y z x := by rw [wedge_apply,wedge_apply]; ring

variable {v : V} {m : ℝ} {k : G}

lemma weighted_pair (hg : A.Scale g 4) (hx : x ∈ A.normal g)
    (hm : ∀ u ∈ A.normal g, A.move g (A.ρ k u) = m • u) (v : V) :
    2*m*⟪A.ρ k x,v⟫ = ⟪x, A.move g (A.move (k*g*k⁻¹) v)⟫ := by
  rw [move_conjugate,hm _ (A.move_mem _ _),real_inner_smul_right,← hg.symmetric,
    hg.double hx,real_inner_smul_left,← inner_rho]
  ring

lemma wedge_value (hg : A.Scale g 4) (hx : x ∈ A.normal g)
    (hm : ∀ u ∈ A.normal g, A.move g (A.ρ k u) = m • u) (v : V) :
    A.wedge g v (A.ρ k x) (A.ρ k (A.I x)) (A.ρ k v) =
      m^2 * ⟪x,x⟫ * ⟪A.ρ k v,v⟫ -
       (⟪x,A.move g (A.ρ k v)⟫ * ⟪x,A.move g (A.move (k*g*k⁻¹) v)⟫ +
        ⟪A.I x,A.move g (A.ρ k v)⟫ * ⟪A.I x,A.move g (A.move (k*g*k⁻¹) v)⟫) / 2 := by
  rw [wedge_apply, hm _ hx, hm _ (normal_I hx), map_smul,map_smul,A.sqI,
    real_inner_smul_left,real_inner_smul_right,A.I.inner_map_map,real_inner_smul_left,
    inner_neg_left,real_inner_smul_right,i_skew,real_inner_comm (A.I x) (A.move g (A.ρ k v)),
    ← weighted_pair hg hx hm,← weighted_pair hg (normal_I hx) hm]
  ring

variable [Fintype G]

def average (A : Action G V Λ) (g : G) (v : V) : Trilinear V :=
  ∑ k : G, precompose (A.ρ k).toLinearMap (A.wedge g v)

lemma average_apply (A : Action G V Λ) (g : G) (v x y z : V) :
    A.average g v x y z = ∑ k, A.wedge g v (A.ρ k x) (A.ρ k y) (A.ρ k z) := by
  simp only [average,LinearMap.sum_apply,precompose_apply,LinearEquiv.coe_coe]

lemma average_mem (A : Action G V Λ) (g : G) (v : V) : A.average g v ∈ A.cubics := by
  refine ⟨?_,?_,?_⟩
  · intro x y z
    rw [average_apply,average_apply,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => A.wedge_skew _ _ _ _ _
  · intro x y z
    rw [average_apply,average_apply]
    exact Finset.sum_congr rfl fun _ _ => A.wedge_cyclic _ _ _ _ _
  · intro h x y z
    simp only [average_apply,← rho_mul]
    exact Equiv.sum_comp (Equiv.mulRight h)
      (fun k => A.wedge g v (A.ρ k x) (A.ρ k y) (A.ρ k z))

end TruthMines.Results.SymplecticTorus.Action
