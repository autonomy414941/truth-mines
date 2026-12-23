module

public import TruthMines.Core.Geometry.Hodge.CovectorWedge
public import TruthMines.Core.Geometry.Hodge.ComplexTori.HodgeWeights
import Mathlib.Tactic.Ring

/-!
# Holomorphic filtration of covectors

A k-form belongs to F^q when all its spectral components of
holomorphic degree strictly less than q vanish. We use the existing
circle action on complex-valued, real alternating covectors.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity.Forms

open TorusHodge TorusHodge.Spectral TorusHodgeRiemann

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {k l p q : ℕ}

/-- The genuine pointwise Hodge filtration. -/
def Filtered (q : ℕ) (a : Alt k E) : Prop :=
  ∀ t < q, isolateWeight K k t a = 0

namespace Filtered

theorem zero (q : ℕ) : Filtered q (0 : Alt k E) := fun _ _ => map_zero _

theorem add {a b : Alt k E} (ha : Filtered q a) (hb : Filtered q b) :
    Filtered q (a + b) := by
  intro t ht
  rw [map_add, ha t ht, hb t ht, zero_add]

theorem neg {a : Alt k E} (ha : Filtered q a) : Filtered q (-a) := by
  intro t ht
  rw [map_neg, ha t ht, neg_zero]

theorem of_eigen {a : Alt k E} {t : ℕ} (ht : t ≤ k) (h : q ≤ t)
    (ha : K a = weight k t • a) : Filtered q a := by
  intro i hi
  rw [isolateWeight_eq_of_eigen K k i t ht ha, ite_eq_right (ne_of_gt (lt_of_lt_of_le hi h))]

/-- Reduce an additive assertion on a filtered covector to the pure pieces. -/
@[elab_as_elim]
theorem induction {a : Alt k E} (ha : Filtered q a) {P : Alt k E → Prop}
    (hz : P 0) (hs : ∀ a b, P a → P b → P (a+b))
    (hp : ∀ t, q ≤ t → t ≤ k → ∀ b, K b = weight k t • b → P b) : P a := by
  rw [← (K_split a).1]
  apply Finset.sum_induction _ _ hs hz
  intro t ht
  by_cases h : q ≤ t
  · exact hp t h (Nat.le_of_lt_succ (Finset.mem_range.mp ht)) _ ((K_split a).2 t)
  · rwa [ha t (Nat.lt_of_not_ge h)]

theorem pull {a : Alt k E} (ha : Filtered q a) (f : F →L[ℝ] E)
    (hf : ∀ (c : ℂ) (v : F), f (c • v) = c • f v) :
    Filtered q (a.compContinuousLinearMap f) := by
  refine ha.induction (P := fun c => Filtered q (c.compContinuousLinearMap f)) ?_ ?_ ?_
  · exact zero _
  · intro a b ha hb
    exact ha.add hb
  · intro t ht hk b hb
    apply of_eigen hk ht
    apply (hodgeWeight_iff_rotationCharacter _ _).mpr
    intro v u
    have hv : (fun i => f (rotateSlots v u i)) = rotateSlots (fun i => f (v i)) u := by
      funext i
      exact hf _ _
    change b (fun i => f (rotateSlots v u i)) = _
    rw [hv]
    exact (hodgeWeight_iff_rotationCharacter _ _).mp hb _ _

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem wedge_smul (r s : ℂ) (a : Alt k E) (b : Alt l E) :
    wedgeCovector (r • a) (s • b) = (r * s) • wedgeCovector a b := by
  classical
  apply ContinuousAlternatingMap.ext
  intro v
  change wedgeAlt (r • a) (s • b) v = r * s * wedgeAlt a b v
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, sum_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Quotient.inductionOn u ?_
  intro σ
  simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, map_zsmul_unit,
    LinearMap.mul'_apply, Function.comp_apply]
  have ev {n : ℕ} (c : ℂ) (x : Alt n E) (w : Fin n → E) :
      (c • x).toMultilinearMap w = c * x.toMultilinearMap w := rfl
  rw [ev, ev, mul_smul_comm]
  apply congrArg (fun z : ℂ => Equiv.Perm.sign σ • z)
  ring

theorem wedge_eigen {a : Alt k E} {b : Alt l E}
    (ha : K a = weight k p • a) (hb : K b = weight l q • b) :
    K (wedgeCovector a b) = weight (k+l) (p+q) • wedgeCovector a b := by
  apply (hodgeWeight_iff_rotationCharacter _ _).mpr
  intro v t
  let f : E →L[ℝ] E := Complex.exp (t • Complex.I) • ContinuousLinearMap.id ℝ E
  have h {k p : ℕ} (c : Alt k E) (hc : K c = weight k p • c) :
      c.compContinuousLinearMap f = Complex.exp (t • weight k p) • c :=
    ContinuousAlternatingMap.ext fun w => (hodgeWeight_iff_rotationCharacter _ _).mp hc w t
  have he : weight (k+l) (p+q) = weight k p + weight l q := by
    simp only [weight, Nat.cast_add]
    ring
  change (wedgeCovector a b).compContinuousLinearMap f v = _
  rw [wedgeCovector_compContinuousLinearMap, h a ha, h b hb, wedge_smul, he, smul_add,
    Complex.exp_add]
  rfl

/-- The exterior product adds holomorphic filtration indices. -/
theorem wedge {a : Alt k E} {b : Alt l E} (ha : Filtered p a) (hb : Filtered q b) :
    Filtered (p+q) (wedgeCovector a b) := by
  refine ha.induction (P := fun c => Filtered (p+q) (wedgeCovector c b)) ?_ ?_ ?_
  · have h := wedgeCovector_add_left (0 : Alt k E) 0 b
    rw [zero_add] at h
    rw [← add_left_cancel ((add_zero _).trans h)]
    exact zero _
  · intro a c ha hc
    rw [wedgeCovector_add_left]
    exact ha.add hc
  · intro t ht hk a ha
    refine hb.induction (P := fun c => Filtered (p+q) (wedgeCovector a c)) ?_ ?_ ?_
    · have h := wedgeCovector_add_right a (0 : Alt l E) 0
      rw [zero_add] at h
      rw [← add_left_cancel ((add_zero _).trans h)]
      exact zero _
    · intro b c hb hc
      rw [wedgeCovector_add_right]
      exact hb.add hc
    · intro u hu hl b hb
      exact of_eigen (Nat.add_le_add hk hl) (Nat.add_le_add ht hu) (wedge_eigen ha hb)

end Filtered
end TruthMines.Core.Geometry.Hodge.Semiregularity.Forms
