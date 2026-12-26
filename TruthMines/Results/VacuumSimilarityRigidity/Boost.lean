module

public import TruthMines.Results.VacuumSimilarityRigidity.Statement.Region
public import TruthMines.Core.Geometry.Lorentzian.VacuumSuperenergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A signed orthonormal frame in the direction of the weight gradient -/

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

theorem dimension_four : Module.finrank ℝ V = 4 := finrank_euclideanSpace_fin

variable {g : LorentzianMetric I₄ M} {p : M}

theorem observer_future {t : TangentSpace I₄ p} (ht : g.form p t t = -1) : g.FutureCausalAt t t :=
  ⟨by linarith, by linarith⟩

/-- The time axis is adapted to v, while future orientation and the
observer energy continue to be defined by t. -/
structure Boost (g : LorentzianMetric I₄ M) (t v : TangentSpace I₄ p) where
  b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)
  l : ℝ
  pos : 0 < l
  parallel : v = l • b 0
  signed : ∀ i j, g.form p (b i) (b j) = if i = j then BelRobinson.weight i else 0
  future : g.FutureCausalAt t v
  unit : g.form p t t = -1

theorem boost_exists {t v : TangentSpace I₄ p} (ht : g.form p t t = -1)
    (hv : g.FutureCausalAt t (v - t)) : Nonempty (Boost (p := p) g t v) := by
  have h₁ := hv.1
  have h₂ := hv.2
  simp only [map_sub, sub_apply, ht, g.symmetric p v t] at h₁ h₂
  have vneg : g.form p v v < 0 := by linarith
  let l := Real.sqrt (-g.form p v v)
  have lpos : 0 < l := Real.sqrt_pos.2 (neg_pos.mpr vneg)
  have lsq : l ^ 2 = -g.form p v v := Real.sq_sqrt (neg_nonneg.mpr vneg.le)
  have norm : g.form p (l⁻¹ • v) (l⁻¹ • v) = -1 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp
    linarith
  obtain ⟨b,hb,hg⟩ := ObserverFrame.observer_basis_signed g dimension_four norm
  refine ⟨b,l,lpos,?_,hg,⟨vneg.le,by linarith⟩,ht⟩
  rw [hb,smul_inv_smul₀ lpos.ne']

namespace Boost

variable {t v : TangentSpace I₄ p} (f : Boost (p := p) g t v)

theorem time : g.form p v (f.b 0) = -f.l := by
  calc
    _ = g.form p (f.l • f.b 0) (f.b 0) := by rw [← f.parallel]
    _ = _ := by simp [f.signed, BelRobinson.weight]

theorem perp {i : Fin 4} (hi : i ≠ 0) : g.form p v (f.b i) = 0 := by
  calc
    _ = g.form p (f.l • f.b 0) (f.b i) := by rw [← f.parallel]
    _ = _ := by simp [f.signed, Ne.symm hi]

private theorem aligned {x : TangentSpace I₄ p} (hxx : g.form p x x ≤ 0) (hx : g.form p v x = -f.l) :
    g.FutureCausalAt t x := by
  refine ⟨hxx,?_⟩
  by_contra! h
  have hflip : g.FutureCausalAt t (-x) := by
    constructor
    · simpa using hxx
    · rw [map_neg]
      exact neg_nonpos.mpr h.le
  have hv := g.future_pair_nonpos (by linarith [f.unit]) f.future hflip
  rw [map_neg, hx, neg_neg] at hv
  exact f.pos.not_ge hv

theorem axis : g.FutureCausalAt t (f.b 0) := by
  apply f.aligned _ f.time
  simp [f.signed, BelRobinson.weight]

theorem pair {i : Fin 4} (hi : i ≠ 0) :
    g.FutureCausalAt t (f.b 0 + f.b i) ∧ g.FutureCausalAt t (f.b 0 - f.b i) := by
  constructor
  · apply f.aligned
    · simp [f.signed, BelRobinson.weight, hi, Ne.symm hi]
    · rw [map_add, f.time, f.perp hi, add_zero]
  · apply f.aligned
    · simp [f.signed, BelRobinson.weight, hi, Ne.symm hi]
    · rw [map_sub, f.time, f.perp hi, sub_zero]

end Boost

end TruthMines.Results.VacuumSimilarityRigidity
