module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Dolbeault
public import TruthMines.Core.Geometry.Hodge.HodgeCovectorWedge
public import TruthMines.HodgeChernLifting.Shuffle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Multiplication on the smooth Dolbeault groups of a compact complex torus

Use the unique constant representatives supplied by the Fourier
contraction. Their exterior product has the right circle character, so
it represents a class in the same smooth quotient. We will apply this
product entrywise with matrix contraction.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting.Torus

open TruthMines.Core.Geometry.Hodge
open TorusHodge TorusHodge.Spectral TorusHodgeRiemann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- The antiholomorphic weight, with arity simplified to k. -/
def anti (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] (k : ℕ) : Submodule ℂ (Alt k E) :=
  (K - weight k 0 • LinearMap.id).ker

theorem mem_anti {k : ℕ} (a : Alt k E) : a ∈ anti E k ↔ K a = weight k 0 • a := by
  rw [anti, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

def reindex {k l : ℕ} (h : k = l) : anti E k ≃ₗ[ℂ] anti E l := by
  subst l
  exact LinearEquiv.refl _ _

theorem anti_wedge {k l : ℕ} {a : Alt k E} {b : Alt l E}
    (ha : a ∈ anti E k) (hb : b ∈ anti E l) : wedgeCovector a b ∈ anti E (k+l) := by
  rw [mem_anti, hodgeWeight_iff_rotationCharacter]
  intro v t
  have h : weight (k+l) 0 = weight k 0 + weight l 0 := by simp [weight]; ring
  rw [h, smul_add, Complex.exp_add]
  exact wedgeCovector_rotation a b t _ _
    (fun w => (hodgeWeight_iff_rotationCharacter a 0).mp ((mem_anti a).mp ha) w t)
    (fun w => (hodgeWeight_iff_rotationCharacter b 0).mp ((mem_anti b).mp hb) w t) v

variable (L : Submodule ℤ E) [DiscreteTopology L]

/-- Actual smooth Dolbeault cohomology in bidegree (0,k). -/
abbrev H (k : ℕ) := TorusDolbeaultCohomology L 0 k

variable [FiniteDimensional ℝ E] [IsZLattice ℝ L]

/-- The inverse to forming the class of a constant pure form. -/
def invariant (k : ℕ) : H L k ≃ₗ[ℂ] anti E k :=
  (torusDolbeaultEquiv L 0 k).symm.trans ((LinearEquiv.ofEq
    (torusPureCovectors (E := E) 0 k) (anti E (0+k)) (by
      ext a
      rw [mem_torusPureCovectors_iff, mem_anti])).trans (reindex (Nat.zero_add k)))

variable {L} {k l : ℕ}

/-- The invariant covector of a Dolbeault class. -/
def rep : H L k →ₗ[ℂ] Alt k E :=
  (anti E k).subtype.comp (invariant L k).toLinearMap

theorem rep_mem (a : H L k) : rep a ∈ anti E k := (invariant L k a).property

theorem rep_injective : Function.Injective (rep (L := L) (k := k)) :=
  fun _ _ h => (invariant L k).injective (Subtype.ext h)

theorem rep_ext {a b : H L k} (h : ∀ v, rep a v = rep b v) : a = b :=
  rep_injective (ContinuousAlternatingMap.ext h)

theorem exists_class {a : Alt k E} (h : a ∈ anti E k) : ∃ z : H L k, rep z = a :=
  ⟨(invariant L k).symm ⟨a,h⟩, congrArg Subtype.val ((invariant L k).apply_symm_apply _)⟩

/-- Cup on invariant representatives, with the geometric shuffle convention. -/
def cup (a : H L k) (b : H L l) : H L (k+l) :=
  (invariant L (k+l)).symm ⟨_, anti_wedge (rep_mem a) (rep_mem b)⟩

@[simp] theorem rep_cup (a : H L k) (b : H L l) :
    rep (cup a b) = wedgeCovector (rep a) (rep b) :=
  congrArg Subtype.val ((invariant L (k+l)).apply_symm_apply
    ⟨_, anti_wedge (rep_mem a) (rep_mem b)⟩)

theorem rep_ext_one {a b : H L 1} (h : ∀ x, rep a ![x] = rep b ![x]) : a = b := by
  apply rep_ext
  intro v
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [hv, h]

theorem rep_ext_two {a b : H L 2} (h : ∀ x y, rep a ![x,y] = rep b ![x,y]) : a = b := by
  apply rep_ext
  intro v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv, h]

theorem rep_ext_four {a b : H L 4} (h : ∀ x y z w, rep a ![x,y,z,w] = rep b ![x,y,z,w]) :
    a = b := by
  apply rep_ext
  intro v
  have hv : v = ![v 0,v 1,v 2,v 3] := by funext i; fin_cases i <;> rfl
  rw [hv, h]


section Evaluation
omit [FiniteDimensional ℝ E]

section Real
omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

variable (a : Alt 1 E) (b : Alt 2 E)

/-- Regard a real one-form with complex values as a continuous linear functional. -/
def functional : E →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)).symm a

theorem functional_apply (x : E) : functional a x = a ![x] := by
  change a (fun _ => x) = _
  congr 1
  funext i
  fin_cases i
  rfl

theorem eval_one_add (x y : E) : a ![x+y] = a ![x] + a ![y] := by
  simp only [← functional_apply, map_add]

@[simp] theorem eval_one_neg (x : E) : a ![-x] = -a ![x] := by
  simp only [← functional_apply, map_neg]

@[simp] theorem eval_one_zero : a ![0] = 0 := by
  simp only [← functional_apply, map_zero]

theorem eval_two_left (x z y : E) : b ![x+z,y] = b ![x,y] + b ![z,y] := by
  change b.curryLeft (x+z) ![y] = b.curryLeft x ![y] + b.curryLeft z ![y]
  rw [map_add]
  rfl

theorem eval_two_right (x y z : E) : b ![x,y+z] = b ![x,y] + b ![x,z] :=
  eval_one_add (b.curryLeft x) y z

@[simp] theorem eval_two_neg_left (x y : E) : b ![-x,y] = -b ![x,y] := by
  change b.curryLeft (-x) ![y] = -b.curryLeft x ![y]
  rw [map_neg]
  rfl

@[simp] theorem eval_two_neg_right (x y : E) : b ![x,-y] = -b ![x,y] :=
  eval_one_neg (b.curryLeft x) y

@[simp] theorem eval_two_diag (x : E) : b ![x,x] = 0 :=
  b.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

theorem eval_two_swap (x y : E) : b ![x,y] = -b ![y,x] := by
  have h := eval_two_diag b (x+y)
  rw [eval_two_left, eval_two_right, eval_two_right, eval_two_diag,
    eval_two_diag, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

end Real

variable (a : Alt 1 E) (b : Alt 2 E)

theorem one_anti : a ∈ anti E 1 ↔ ∀ x, a ![Complex.I • x] = -Complex.I * a ![x] := by
  rw [mem_anti]
  have e (x : E) : K a ![x] = a ![Complex.I • x] := by
    rw [K_apply, Fin.sum_univ_one, Slots.J_apply]
    congr 1
    funext i
    fin_cases i
    simp
  have w : weight 1 0 = -Complex.I := by simp [weight]
  rw [w]
  constructor
  · intro h x
    rw [← e, h]
    rfl
  · intro h
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : v = ![v 0] := by funext i; fin_cases i; rfl
    rw [hv, e, h]
    rfl

theorem two_anti (hb : b ∈ anti E 2) (x y : E) :
    b ![x,Complex.I • y] = -Complex.I * b ![x,y] := by
  have e (x y : E) : b ![Complex.I • x,y] + b ![x,Complex.I • y] =
      -2*Complex.I * b ![x,y] := by
    have h := congrArg (fun a : Alt 2 E => a ![x,y]) ((mem_anti b).mp hb)
    have u : Function.update ![x,y] (0 : Fin 2) (Slots.J E (![x,y] 0)) =
        ![Complex.I • x,y] := by funext i; fin_cases i <;> simp [Slots.J_apply]
    have v : Function.update ![x,y] (1 : Fin 2) (Slots.J E (![x,y] 1)) =
        ![x,Complex.I • y] := by funext i; fin_cases i <;> simp [Slots.J_apply]
    have w : weight 2 0 = -2*Complex.I := by simp [weight]; ring
    rw [K_apply, Fin.sum_univ_two, u, v, w] at h
    exact h
  have h₁ := e (Complex.I • x) y
  have h₂ := e x (Complex.I • y)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, eval_two_neg_left] at h₁
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, eval_two_neg_right] at h₂
  have h₃ : b ![Complex.I • x,y] = b ![x,Complex.I • y] := by
    apply mul_left_cancel₀ (show (-2:ℂ)*Complex.I ≠ 0 by simp)
    rw [← h₁, ← h₂, add_comm]
  have h := e x y
  rw [h₃] at h
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [two_mul, h]
  ring

end Evaluation

end TruthMines.HodgeChernLifting.Torus
