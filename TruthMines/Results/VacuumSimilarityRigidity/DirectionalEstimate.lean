module

public import TruthMines.Results.VacuumSimilarityRigidity.Boost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Contraction with a causal derivative bound in the boosted frame -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

variable {p : M} {g : LorentzianMetric I₄ M}

/-- Sum of the three slots in which the observer is differentiated. -/
def rows {E : Type*} [AddCommGroup E] [Module ℝ E] (Q : CovariantFour E) (t : E) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ := by
  let A (x : E) := Q.toLinearMap ![x,t,t,t] 1 +
    Q.toLinearMap ![x,t,t,t] 2 + Q.toLinearMap ![x,t,t,t] 3
  let B (y : E) := Q.toLinearMap ![t,y,t,t] 0 +
    Q.toLinearMap ![t,t,y,t] 0 + Q.toLinearMap ![t,t,t,y] 0
  have he (x y : E) : A x y = B y x := by
    simp only [A,B, LinearMap.add_apply, CovariantFour.eval_slot0,
      CovariantFour.eval_slot1, CovariantFour.eval_slot2, CovariantFour.eval_slot3]
  exact {
    toFun := A
    map_add' := fun x y => LinearMap.ext fun z => by
      simp only [LinearMap.add_apply, he, map_add]
    map_smul' := fun a x => LinearMap.ext fun z => by
      simp only [RingHom.id_apply, LinearMap.smul_apply, he, map_smul] }

theorem rows_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (Q : CovariantFour E) (t x y : E) :
    rows Q t x y = Q.eval x y t t + Q.eval x t y t + Q.eval x t t y := by
  simp only [rows, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    CovariantFour.eval_slot1, CovariantFour.eval_slot2, CovariantFour.eval_slot3]

/-- The off-axis bound is a polarization in *both* entries of a dominant
bilinear form. No assumption on its trace or symmetry is needed. -/
private theorem spatial_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A : E →ₗ[ℝ] E) (z e t : E) (a h : ℝ)
    (hp : 0 ≤ S (z+e) (a • t + h • A (z+e)))
    (hq : 0 ≤ S (z+e) (a • t - h • A (z-e)))
    (hr : 0 ≤ S (z-e) (a • t - h • A (z+e)))
    (hs : 0 ≤ S (z-e) (a • t + h • A (z-e))) :
    -(a * S z t) ≤ h * S e (A e) := by
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    smul_eq_mul] at hp hq hr hs
  linarith only [hp,hq,hr,hs]

theorem direction_bound (D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _))
    (T : PseudoRiemannianMetric.TangentField I₄ M) {h c : ℝ} {v : TangentSpace I₄ p}
    (f : Boost g (T p) v) (slow : SlowVariation g D T h c v)
    (S : TangentSpace I₄ p →ₗ[ℝ] TangentSpace I₄ p →ₗ[ℝ] ℝ)
    (dom : ∀ x y, g.FutureCausalAt (T p) x → g.FutureCausalAt (T p) y → 0 ≤ S x y)
    (i : Fin 4) :
    -(c * S v (T p)) ≤ h * (BelRobinson.weight i * S (f.b i) (D T p (f.b i))) := by
  have scaled : S v (T p) = f.l * S (f.b 0) (T p) := by
    calc
      _ = S (f.l • f.b 0) (T p) := by rw [← f.parallel]
      _ = _ := by simp
  rw [scaled, ← mul_assoc]
  by_cases hi : i = 0
  · subst i
    have u := (slow (f.b 0) f.axis).2
    rw [f.time, neg_neg] at u
    have d := dom _ _ f.axis u
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at d
    simp only [BelRobinson.weight, ↓reduceIte]
    linarith only [d]
  · obtain ⟨hp,hm⟩ := f.pair hi
    have u := slow _ hp
    have w := slow _ hm
    rw [map_add, f.time, f.perp hi, add_zero, neg_neg] at u
    rw [map_sub, f.time, f.perp hi, sub_zero, neg_neg] at w
    rw [BelRobinson.weight, ite_eq_right hi, one_mul]
    exact spatial_bound S (D T p).toLinearMap (f.b 0) (f.b i) (T p) (c*f.l) h
      (dom _ _ hp u.1) (dom _ _ hp w.2) (dom _ _ hm u.2) (dom _ _ hm w.1)

/-- Simultaneous bound for the three differentiated observer slots.
The charge is measured against v, including at large relative boost. -/
theorem total_bound (D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _))
    (T : PseudoRiemannianMetric.TangentField I₄ M) {h c : ℝ} {v : TangentSpace I₄ p}
    (f : Boost g (T p) v) (slow : SlowVariation g D T h c v)
    (W : CovariantFour (TangentSpace I₄ p)) (hw : IsWeylAt g W) :
    -(12*c*belRobinson g W v (T p) (T p) (T p)) ≤
      h * ∑ i, BelRobinson.weight i *
        rows (BelRobinson.asFour g W) (T p) (f.b i) (D T p (f.b i)) := by
  let S := rows (BelRobinson.asFour g W) (T p)
  have dom (x y : TangentSpace I₄ p) (hx : g.FutureCausalAt (T p) x)
      (hy : g.FutureCausalAt (T p) y) : 0 ≤ S x y := by
    have dt := observer_future f.unit
    have pos := BelRobinson.dominant_property g dimension_four W (T p)
    simp only [S,rows_apply,BelRobinson.asFour_eval]
    exact add_nonneg (add_nonneg (pos x y _ _ hw f.unit hx hy dt dt)
      (pos x _ y _ hw f.unit hx dt hy dt)) (pos x _ _ y hw f.unit hx dt dt hy)
  have k := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => direction_bound D T f slow S dom i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at k
  refine le_trans ?_ k
  simp only [S,rows_apply,BelRobinson.asFour_eval]
  exact le_of_eq (by ring)

end TruthMines.Results.VacuumSimilarityRigidity
