module

public import TruthMines.Core.Geometry.Lorentzian.Basic
public import TruthMines.Core.Geometry.Lorentzian.TimelikeFrame
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Native causal cones of a smooth index-one metric

Time-orienting observers in the same timelike cone define the same future
causal vectors. Tensor energy and the Cauchy-curve interface use this same
sign convention: timelike vectors have negative square.
-/
@[expose] public section
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.LorentzianMetric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {x : M}
local notation "V" => TangentSpace I x

/-- The closed causal cone selected by a timelike reference vector on the same tangent fibre.
The zero vector is included. -/
def FutureCausalAt (g : LorentzianMetric I M) (t v : V) : Prop :=
  g.form x v v ≤ 0 ∧ g.form x t v ≤ 0

/-- Move a closed-cone vector into the timelike interior along its unit reference observer. -/
theorem FutureCausalAt.timelike_perturbation (g : LorentzianMetric I M) {t v : V}
    (ht : g.form x t t = -1) (hv : g.FutureCausalAt t v)
    {ε : ℝ} (hε : 0 < ε) :
    g.form x (v + ε • t) (v + ε • t) < 0 ∧
      g.FutureCausalAt t (v + ε • t) := by
  have htime : g.form x (v + ε • t) (v + ε • t) =
      g.form x v v + 2 * ε * g.form x t v - ε ^ 2 := by
    simp [ht, smul_eq_mul, g.symmetric x v t]
    ring
  have hcross := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * ε) hv.2
  have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hgood : g.form x (v + ε • t) (v + ε • t) < 0 := by rw [htime]; linarith [hv.1]
  refine ⟨hgood, hgood.le, ?_⟩
  simp [ht, smul_eq_mul]
  linarith [hv.2]

/-- Closed future causal vectors have nonpositive pairing. The spatial
positivity hypothesis is automatic for a timelike observer. -/
theorem future_pair_nonpos (g : LorentzianMetric I M) {t u v : V}
    (hspatial : ∀ y : V, g.form x t y = 0 → y ≠ 0 → 0 < g.form x y y)
    (hu : g.FutureCausalAt t u) (hv : g.FutureCausalAt t v) :
    g.form x u v ≤ 0 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases hv0 : v = 0
  · simp [hv0]
  let a := -g.form x t u
  let b := -g.form x t v
  have ha : 0 < a := neg_pos.mpr (lt_of_le_of_ne hu.2
    fun hl ↦ (not_lt_of_ge hu.1) (hspatial u hl hu0))
  have hb : 0 < b := neg_pos.mpr (lt_of_le_of_ne hv.2
    fun hl ↦ (not_lt_of_ge hv.1) (hspatial v hl hv0))
  let y := b • u - a • v
  have hy : g.form x t y = 0 := by
    simp [y, a, b, smul_eq_mul]
    ring
  have hz : 0 ≤ g.form x y y := by
    by_cases h0 : y = 0
    · simp [h0]
    · exact (hspatial y hy h0).le
  have hformula : g.form x y y =
      b ^ 2 * g.form x u u + a ^ 2 * g.form x v v - (2 * a * b) * g.form x u v := by
    simp [y, smul_eq_mul, g.symmetric x v u]
    ring
  rw [hformula] at hz
  have hleft := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hu.1
  have hright := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hv.1
  by_contra! hpos
  have hmix : 0 < (2 * a * b) * g.form x u v := mul_pos (by positivity) hpos
  linarith only [hz, hleft, hright, hmix]

variable [FiniteDimensional ℝ E]

/-- The orthogonal complement of any timelike tangent vector is positive
definite. This applies the general inertia theorem to the metric's own
codimension-one positive hyperplane. -/
theorem positive_on_orthogonal (g : LorentzianMetric I M) {u : V}
    (ut : g.form x u u < 0) (v : V) (ort : g.form x u v = 0) (nz : v ≠ 0) :
    0 < g.form x v v := by
  obtain ⟨e,unit,pos⟩ := g.index_one x
  let L : Module.Dual ℝ V := (g.form x e).toLinearMap
  have nonzero : L ≠ 0 := by
    intro eq
    have z : L e = 0 := by rw [eq]; rfl
    exact (by norm_num : (-1 : ℝ) ≠ 0) (unit.symm.trans z)
  have dim := (Module.Dual.finrank_ker_add_one_of_ne_zero nonzero).symm
  apply Inertia.positive_on_timelike_orthogonal (g.form x).toBilinForm ⟨g.symmetric x⟩
    (LinearMap.ker L).subtype dim _ ut v ort nz
  intro w hw
  exact pos w.1 w.2 (fun eq => hw (Subtype.ext eq))

/-- A nonzero future causal vector pairs strictly negatively with every
future timelike observer. -/
theorem pair_neg_of_future (g : LorentzianMetric I M) {t u v : V}
    (tt : g.form x t t < 0) (ut : g.form x u u < 0) (tu : g.form x t u < 0)
    (hv : g.FutureCausalAt t v) (nz : v ≠ 0) : g.form x u v < 0 :=
  lt_of_le_of_ne (g.future_pair_nonpos (g.positive_on_orthogonal tt) ⟨ut.le,tu.le⟩ hv)
    (fun zero => (g.positive_on_orthogonal ut v zero nz).not_ge hv.1)

/-- Different future timelike observers select exactly the same closed
tangent cone, including the zero vector. -/
theorem futureCausalAt_iff_of_observers (g : LorentzianMetric I M) {t u : V}
    (tt : g.form x t t < 0) (ut : g.form x u u < 0) (tu : g.form x t u < 0) (v : V) :
    g.FutureCausalAt t v ↔ g.FutureCausalAt u v := by
  by_cases z : v = 0
  · simp [z,FutureCausalAt]
  have other : g.form x u t < 0 := (g.symmetric x t u) ▸ tu
  exact ⟨fun h => ⟨h.1,(g.pair_neg_of_future tt ut tu h z).le⟩,
    fun h => ⟨h.1,(g.pair_neg_of_future ut tt other h z).le⟩⟩

end TruthMines.Core.Geometry.Lorentzian.LorentzianMetric
