module

public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver
import TruthMines.Core.Geometry.Lorentzian.BelRobinsonDominantAlgebra
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The full Bel–Robinson dominant property

Senovilla, *Super-energy tensors*, Theorem 4.1, specialized to the standard
Bel–Robinson tensor of a Weyl tensor on a smooth four-dimensional Lorentzian
manifold. The proof constructs the two polarized Maxwell matrices and proves
that their Kronecker product recovers the existing full tensor contraction.
-/

open scoped BigOperators Manifold ContDiff

namespace TruthMines.Core.Geometry.Lorentzian

@[expose] public section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {x : M}
local notation "V" => TangentSpace I x

namespace LorentzianMetric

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

end LorentzianMetric

end

open BelRobinsonDominantDetail

noncomputable section

section ConeGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {x : M}
local notation "V" => TangentSpace I x

omit [FiniteDimensional ℝ E] in
private theorem future_pair_nonpos (g : LorentzianMetric I M) {t u v : V}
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

omit [FiniteDimensional ℝ E] in
private theorem form_in_signed_basis (g : LorentzianMetric I M) (b : Module.Basis (Fin 4) ℝ V)
    (hdiag : ∀ i j, g.form x (b i) (b j) = if i = j then BelRobinson.weight i else 0)
    (u v : V) :
    g.form x u v = -b.repr u 0 * b.repr v 0 +
      ∑ i : Fin 3, (b.repr u i.succ) * (b.repr v i.succ) := by
  have hb (i : Fin 4) : g.form x (b i) v = BelRobinson.weight i * b.repr v i := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, hdiag, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  calc
    g.form x u v = ∑ i, b.repr u i * (BelRobinson.weight i * b.repr v i) := by
      conv_lhs => rw [← b.sum_repr u]
      simp only [map_sum, map_smul, sum_apply, smul_apply,
        smul_eq_mul, hb]
    _ = _ := by
      rw [Fin.sum_univ_succ]
      simp [BelRobinson.weight, neg_mul, mul_comm]

end ConeGeometry

section TensorGram

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V)
local notation "P" => (ι × ι)

private def oneGram (r : Module.Dual ℝ V → V) (u v : V) : Matrix P P ℝ :=
  let e := Module.finBasis ℝ V
  ∑ i, Matrix.vecMulVec (fun p ↦ skewEval b p u (e i))
    (fun p ↦ skewEval b p v (r (e.coord i)))

private def twoGram (r : Module.Dual ℝ V → V) : Matrix P P ℝ :=
  let e := Module.finBasis ℝ V
  ∑ i, ∑ j, Matrix.vecMulVec (fun p ↦ skewEval b p (e i) (e j))
    (fun p ↦ skewEval b p (r (e.coord i)) (r (e.coord j)))

private def maxwellGram (r : Module.Dual ℝ V → V) (m : ℝ) (u v : V) : Matrix P P ℝ :=
  (1 / 2 : ℝ) • (oneGram b r u v + (oneGram b r u v).transpose) -
    (m / 4) • twoGram b r

private def tensorCoords (W : CovariantFour V) (k : P × P) : ℝ :=
  W.eval (b k.1.1) (b k.1.2) (b k.2.1) (b k.2.2)

omit [FiniteDimensional ℝ V] in
private theorem eval_in_features (W : CovariantFour V)
    (hAlt : ∀ u v w z, W.eval u v w z = -W.eval v u w z)
    (hSwap : ∀ u v w z, W.eval u v w z = W.eval w z u v) (u v w z : V) :
    (∑ p : P × P, tensorCoords b W p * skewEval b p.1 u v * skewEval b p.2 w z) =
      W.eval u v w z :=
  (double_alternating_in_basis b W hAlt hSwap u v w z).symm

variable (W : CovariantFour V) (r : Module.Dual ℝ V → V)
variable (hAlt : ∀ u v w z, W.eval u v w z = -W.eval v u w z)
variable (hSwap : ∀ u v w z, W.eval u v w z = W.eval w z u v)
include hAlt hSwap


private theorem mixed_bridge (u v w z : V) :
    pairing (tensorCoords b W) (oneGram b r u v) (oneGram b r w z) =
      traceContraction r (fun i i' ↦ traceContraction r
        (fun j j' ↦ W.eval u i w j * W.eval v i' z j')) := by
  simp only [oneGram, pairing_sum_left, pairing_sum_right, pairing_rank_one,
    eval_in_features b W hAlt hSwap, traceContraction]
  rw [Finset.sum_comm]

private theorem left_trace_bridge (w z : V) :
    pairing (tensorCoords b W) (twoGram b r) (oneGram b r w z) =
      traceContraction r (fun i i' ↦ traceContraction r (fun j j' ↦ traceContraction r
        (fun k k' ↦ W.eval i j w k * W.eval i' j' z k'))) := by
  simp only [oneGram, twoGram, pairing_sum_left, pairing_sum_right, pairing_rank_one,
    eval_in_features b W hAlt hSwap, traceContraction]
  exact sum_rotate_left _

private theorem right_trace_bridge (u v : V) :
    pairing (tensorCoords b W) (oneGram b r u v) (twoGram b r) =
      traceContraction r (fun i i' ↦ traceContraction r (fun j j' ↦ traceContraction r
        (fun k k' ↦ W.eval u i j k * W.eval v i' j' k'))) := by
  simp only [oneGram, twoGram, pairing_sum_left, pairing_sum_right, pairing_rank_one,
    eval_in_features b W hAlt hSwap, traceContraction]
  exact (sum_rotate_left (fun j k i ↦ W.eval u ((Module.finBasis ℝ V) i)
    ((Module.finBasis ℝ V) j) ((Module.finBasis ℝ V) k) * W.eval v
    (r ((Module.finBasis ℝ V).coord i)) (r ((Module.finBasis ℝ V).coord j))
    (r ((Module.finBasis ℝ V).coord k)))).symm

private theorem full_trace_bridge :
    pairing (tensorCoords b W) (twoGram b r) (twoGram b r) = W.contractedSquare r := by
  simp only [twoGram, pairing_sum_left, pairing_sum_right, pairing_rank_one,
    eval_in_features b W hAlt hSwap, CovariantFour.contractedSquare, traceContraction]
  exact sum_exchange_pairs _

end TensorGram


section GramBasis

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} (b : Module.Basis ι ℝ V)
local notation "P" => (ι × ι)

private def skewLinear (p : P) (v : V) : Module.Dual ℝ V :=
  (b.coord p.1 v / 2) • b.coord p.2 - (b.coord p.2 v / 2) • b.coord p.1

omit [FiniteDimensional ℝ V] in
private theorem skewLinear_apply (p : P) (u v : V) :
    skewLinear b p u v = skewEval b p u v := by
  simp only [skewLinear, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, skewEval]
  ring

omit [FiniteDimensional ℝ V] in
private theorem neg_skewLinear_apply (p : P) (u v : V) :
    (-skewLinear b p v) u = skewEval b p u v := by
  simp only [LinearMap.neg_apply, skewLinear_apply, skewEval]
  ring

variable {κ : Type*} [Fintype κ] (e : Module.Basis κ ℝ V)
variable (r : Module.Dual ℝ V →ₗ[ℝ] V) (σ : κ → ℝ)
variable (he : ∀ i, r (e.coord i) = σ i • e i)
include he

private theorem trace_product_weighted (L R : Module.Dual ℝ V) :
    traceContraction r (fun a a' ↦ L a * R a') =
      ∑ i, σ i * (L (e i) * R (e i)) := by
  rw [TraceContraction.trace_contraction_product e r L R]
  apply Finset.sum_congr rfl fun i _ ↦ ?_
  rw [he i, map_smul, smul_eq_mul]
  ring

private theorem oneGram_weighted (u v : V) (p q : P) :
    oneGram b r u v p q =
      ∑ i, σ i * (skewEval b p u (e i) * skewEval b q v (e i)) := by
  simpa only [skewLinear_apply, traceContraction, oneGram, Matrix.sum_apply,
    Matrix.vecMulVec_apply] using
      trace_product_weighted e r σ he (skewLinear b p u) (skewLinear b q v)

private theorem twoGram_weighted (p q : P) :
    twoGram b r p q =
      ∑ j, ∑ i, σ j * (σ i * (skewEval b p (e i) (e j) * skewEval b q (e i) (e j))) := by
  have hInner (a a' : V) :
      traceContraction r (fun z z' ↦ skewEval b p a z * skewEval b q a' z') =
        ∑ j, σ j * (skewEval b p a (e j) * skewEval b q a' (e j)) := by
    simpa only [skewLinear_apply] using
      trace_product_weighted e r σ he (skewLinear b p a) (skewLinear b q a')
  have hOut (j : κ) :
      traceContraction r (fun a a' ↦ σ j * (skewEval b p a (e j) * skewEval b q a' (e j))) =
        ∑ i, σ j * (σ i * (skewEval b p (e i) (e j) * skewEval b q (e i) (e j))) := by
    calc
      _ = σ j * traceContraction r (fun a a' ↦ skewEval b p a (e j) * skewEval b q a' (e j)) := by
        simp only [traceContraction, Finset.mul_sum]
      _ = _ := by
        have h := trace_product_weighted e r σ he (-skewLinear b p (e j)) (-skewLinear b q (e j))
        rw [show traceContraction r (fun a a' ↦ skewEval b p a (e j) * skewEval b q a' (e j)) =
            ∑ i, σ i * (skewEval b p (e i) (e j) * skewEval b q (e i) (e j)) by
          simpa only [neg_skewLinear_apply] using h, Finset.mul_sum]
  calc
    _ = traceContraction r (fun a a' ↦
        traceContraction r (fun z z' ↦ skewEval b p a z * skewEval b q a' z')) := by
      simp only [twoGram, Matrix.sum_apply, Matrix.vecMulVec_apply, traceContraction]
    _ = _ := by simp only [hInner, TraceContraction.trace_contraction_sum, hOut]

private theorem oneGram_transpose_weighted (u v : V) :
    (oneGram b r u v).transpose = oneGram b r v u := by
  ext p q
  simp only [Matrix.transpose_apply, oneGram_weighted b e r σ he]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem twoGram_transpose_weighted : (twoGram b r).transpose = twoGram b r := by
  ext p q
  simp only [Matrix.transpose_apply, twoGram_weighted b e r σ he]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

end GramBasis

section TensorIdentity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {x : M}
local notation "V" => TangentSpace I x
variable {ι : Type*} [Fintype ι]

private theorem belRobinson_eq_two_kronecker (g : LorentzianMetric I M)
    (b : Module.Basis ι ℝ V) (W : CovariantFour V) (hW : IsWeylAt g W) (u v w z : V)
    (htrace : (twoGram b (g.musical x).symm).transpose = twoGram b (g.musical x).symm)
    (hpair : (oneGram b (g.musical x).symm w z).transpose = oneGram b (g.musical x).symm z w) :
    belRobinson g W u v w z =
      2 * pairing (tensorCoords b W)
        (maxwellGram b (g.musical x).symm (g.form x u v) u v)
        (maxwellGram b (g.musical x).symm (g.form x w z) w z) := by
  unfold maxwellGram
  rw [pairing_polarization (tensorCoords b W) _ _ _ _ _ _ htrace htrace, hpair]
  simp only [mixed_bridge b W _ hW.alternating_first hW.exchange_pairs,
    left_trace_bridge b W _ hW.alternating_first hW.exchange_pairs,
    right_trace_bridge b W _ hW.alternating_first hW.exchange_pairs,
    full_trace_bridge b W _ hW.alternating_first hW.exchange_pairs, belRobinson]

end TensorIdentity


section QuadraticForm

variable {P : Type*} [Fintype P]
private def gramQuad (c : P → ℝ) (A : Matrix P P ℝ) : ℝ := dotProduct c (A.mulVec c)

private theorem quad_add (c : P → ℝ) (A B : Matrix P P ℝ) :
    gramQuad c (A + B) = gramQuad c A + gramQuad c B := by
  simp only [gramQuad, Matrix.add_mulVec, dotProduct_add]

private theorem quad_sub (c : P → ℝ) (A B : Matrix P P ℝ) :
    gramQuad c (A - B) = gramQuad c A - gramQuad c B := by
  simp only [gramQuad, Matrix.sub_mulVec, dotProduct_sub]

private theorem quad_smul (c : P → ℝ) (a : ℝ) (A : Matrix P P ℝ) :
    gramQuad c (a • A) = a * gramQuad c A := by
  simp only [gramQuad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem quad_sum {κ : Type*} [Fintype κ] (c : P → ℝ) (A : κ → Matrix P P ℝ) :
    gramQuad c (∑ i, A i) = ∑ i, gramQuad c (A i) := by
  classical
  have aux (s : Finset κ) : gramQuad c (∑ i ∈ s, A i) = ∑ i ∈ s, gramQuad c (A i) := by
    induction s using Finset.induction_on with
    | empty => simp [gramQuad]
    | insert i s hi ih => simp only [Finset.sum_insert hi, quad_add, ih]
  exact aux Finset.univ

private theorem quad_transpose (c : P → ℝ) (A : Matrix P P ℝ) :
    gramQuad c A.transpose = gramQuad c A := by
  simp only [gramQuad, dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

private theorem quad_rank_one (c a b : P → ℝ) :
    gramQuad c (Matrix.vecMulVec a b) = (∑ p, c p * a p) * (∑ p, c p * b p) := by
  conv_rhs => rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  simp only [gramQuad, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

end QuadraticForm

section MaxwellQuadratic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V)
local notation "P" => (ι × ι)

private def twoForm (c : P → ℝ) (u v : V) : ℝ :=
  ∑ p, c p * skewEval b p u v

omit [FiniteDimensional ℝ V] in
private theorem twoForm_flip (c : P → ℝ) (u v : V) :
    twoForm b c u v = -twoForm b c v u := by
  rw [twoForm, twoForm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by unfold skewEval; ring

omit [FiniteDimensional ℝ V] in
private theorem twoForm_left_expand {κ : Type*} [Fintype κ] (e : Module.Basis κ ℝ V)
    (c : P → ℝ) (u v : V) :
    twoForm b c u v = ∑ j, e.repr u j * twoForm b c (e j) v := by
  let F : Module.Dual ℝ V := ∑ p, c p • (-skewLinear b p v)
  have hF (w : V) : F w = twoForm b c w v := by
    simp only [F, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      neg_skewLinear_apply, twoForm]
  simp only [← hF]
  conv_lhs => rw [← e.sum_repr u]
  simp only [map_sum, map_smul, smul_eq_mul]

variable {κ : Type*} [Fintype κ] (e : Module.Basis κ ℝ V)
variable (r : Module.Dual ℝ V →ₗ[ℝ] V) (σ : κ → ℝ)
variable (he : ∀ i, r (e.coord i) = σ i • e i)
include he

private theorem oneGram_quad_weighted (c : P → ℝ) (u v : V) :
    gramQuad c (oneGram b r u v) =
      ∑ i, σ i * (twoForm b c u (e i) * twoForm b c v (e i)) := by
  have h : oneGram b r u v =
      ∑ i, σ i • Matrix.vecMulVec (fun p ↦ skewEval b p u (e i))
        (fun p ↦ skewEval b p v (e i)) := by
    ext p q
    simp only [oneGram_weighted b e r σ he, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.vecMulVec_apply]
  rw [h]
  simp only [quad_sum, quad_smul, quad_rank_one, twoForm]

private theorem twoGram_quad_weighted (c : P → ℝ) :
    gramQuad c (twoGram b r) =
      ∑ j, ∑ i, σ j * (σ i * twoForm b c (e i) (e j) ^ 2) := by
  have h : twoGram b r =
      ∑ j, ∑ i, σ j • (σ i • Matrix.vecMulVec (fun p ↦ skewEval b p (e i) (e j))
        (fun p ↦ skewEval b p (e i) (e j))) := by
    ext p q
    simp only [twoGram_weighted b e r σ he, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.vecMulVec_apply]
  rw [h]
  simp only [quad_sum, quad_smul, quad_rank_one, twoForm, pow_two]

end MaxwellQuadratic

section ObserverMaxwell

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {x : M}
local notation "V" => TangentSpace I x
variable {ι : Type*} [Fintype ι]
local notation "P" => (ι × ι)

private theorem maxwell_unit_nonneg (g : LorentzianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (b : Module.Basis ι ℝ V)
    (c : P → ℝ) {t v : V} (ht : g.form x t t = -1) (hv : g.FutureCausalAt t v) :
    0 ≤ gramQuad c (maxwellGram b (g.musical x).symm (g.form x t v) t v) := by
  obtain ⟨e, h0, hdiag⟩ := ObserverFrame.observer_basis_signed g hdim ht
  let r := (g.musical x).symm.toLinearMap
  have hr (i : Fin 4) : r (e.coord i) = BelRobinson.weight i • e i :=
    BelRobinson.metric_raise_coord g e hdiag i
  have ha : g.form x t v = -e.repr v 0 := by
    rw [← h0, form_in_signed_basis g e hdiag]
    simp [Module.Basis.repr_self]
  have hsum : (∑ i : Fin 3, (e.repr v i.succ) ^ 2) ≤ (e.repr v 0) ^ 2 := by
    have h := hv.1
    rw [form_in_signed_basis g e hdiag] at h
    simpa only [pow_two, ← sub_eq_add_neg, neg_mul, neg_add_eq_sub] using
      (sub_nonpos.mp (show (∑ i : Fin 3, e.repr v i.succ * e.repr v i.succ) -
        e.repr v 0 * e.repr v 0 ≤ 0 by linarith))
  have hapos : 0 ≤ e.repr v 0 := by have h := hv.2; rw [ha] at h; linarith
  let F (i j : Fin 4) := twoForm b c (e i) (e j)
  have hF (i j : Fin 4) : F i j = -F j i := twoForm_flip b c (e i) (e j)
  have hlin (i : Fin 4) : twoForm b c v (e i) = ∑ j, e.repr v j * F j i :=
    twoForm_left_expand b e c v (e i)
  have hactual :
      gramQuad c (maxwellGram b r (g.form x t v) t v) = signedEnergy (fun i ↦ e.repr v i) F := by
    simp only [maxwellGram, quad_smul, quad_add, quad_sub, quad_transpose,
      oneGram_quad_weighted b e r BelRobinson.weight hr, twoGram_quad_weighted b e r BelRobinson.weight hr,
      signedEnergy, ← h0, hlin, F]
    rw [h0, ha]
    ring
  change 0 ≤ gramQuad c (maxwellGram b r (g.form x t v) t v)
  rw [hactual]
  exact signedEnergy_nonneg _ F hF hapos hsum

end ObserverMaxwell


section Linearity

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} (b : Module.Basis ι ℝ V)
local notation "P" => (ι × ι)
variable (r : Module.Dual ℝ V → V)

omit [FiniteDimensional ℝ V] in
private theorem skew_add (p : P) (u v z : V) :
    skewEval b p (u + v) z = skewEval b p u z + skewEval b p v z := by
  simp only [skewEval, map_add]
  ring

omit [FiniteDimensional ℝ V] in
private theorem skew_smul (p : P) (a : ℝ) (u v : V) :
    skewEval b p (a • u) v = a * skewEval b p u v := by
  simp only [skewEval, map_smul, smul_eq_mul]
  ring

private theorem oneGram_add_left (u v z : V) :
    oneGram b r (u + v) z = oneGram b r u z + oneGram b r v z := by
  ext p q
  simp only [oneGram, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.add_apply, skew_add,
    add_mul, Finset.sum_add_distrib]

private theorem oneGram_smul_left (a : ℝ) (u v : V) :
    oneGram b r (a • u) v = a • oneGram b r u v := by
  ext p q
  simp only [oneGram, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
    smul_eq_mul, skew_smul, Finset.mul_sum, mul_assoc]

private theorem maxwellGram_add_left (m n : ℝ) (u v z : V) :
    maxwellGram b r (m + n) (u + v) z =
      maxwellGram b r m u z + maxwellGram b r n v z := by
  ext p q
  simp only [maxwellGram, oneGram_add_left, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

private theorem maxwellGram_smul_left (a m : ℝ) (u v : V) :
    maxwellGram b r (a * m) (a • u) v = a • maxwellGram b r m u v := by
  ext p q
  simp only [maxwellGram, oneGram_smul_left, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

end Linearity

private theorem nonneg_at_zero (A B : ℝ) (h : ∀ ε : ℝ, 0 < ε → 0 ≤ A + ε * B) :
    0 ≤ A := by
  by_contra! hn
  let ε := -A / (2 * (|B| + 1))
  have hden : 0 < 2 * (|B| + 1) := by positivity
  have hε : 0 < ε := div_pos (neg_pos.mpr hn) hden
  have heq : ε * (2 * (|B| + 1)) = -A := div_mul_cancel₀ _ hden.ne'
  have hlim : ε * B ≤ ε * (|B| + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self B]) hε.le
  nlinarith only [hlim, heq, h ε hε, hn]

section Dominance

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {x : M}
local notation "V" => TangentSpace I x
variable {ι : Type*} [Fintype ι]
local notation "P" => (ι × ι)

private theorem maxwell_timelike_nonneg (g : LorentzianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (b : Module.Basis ι ℝ V)
    (c : P → ℝ) {t u v : V} (ht : g.form x t t = -1) (huu : g.form x u u < 0)
    (hu : g.FutureCausalAt t u) (hv : g.FutureCausalAt t v) :
    0 ≤ gramQuad c (maxwellGram b (g.musical x).symm (g.form x u v) u v) := by
  let a := Real.sqrt (-g.form x u u)
  have hapos : 0 < a := Real.sqrt_pos.2 (neg_pos.mpr huu)
  have ha2 : a ^ 2 = -g.form x u u := Real.sq_sqrt (neg_nonneg.mpr huu.le)
  let u₀ := a⁻¹ • u
  have hu0 : g.form x u₀ u₀ = -1 := by
    have hm : g.form x u u = -(a ^ 2) := by linarith
    calc
      g.form x u₀ u₀ = a⁻¹ * a⁻¹ * g.form x u u := by
        simp [u₀, smul_eq_mul]
        ring
      _ = -(a⁻¹ * a) ^ 2 := by rw [hm]; ring
      _ = -1 := by simp [hapos.ne']
  have huv := future_pair_nonpos g (t := t)
    (fun y ho hn ↦ ObserverFrame.positive_perpendicular g (by linarith) hn ho) hu hv
  have hv₀ : g.FutureCausalAt u₀ v := by
    refine ⟨hv.1, ?_⟩
    simpa [u₀, smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hapos.le) huv
  have hbase := maxwell_unit_nonneg g hdim b c hu0 hv₀
  have hscale : u = a • u₀ := by simp [u₀, smul_smul, hapos.ne']
  rw [hscale, map_smul, smul_apply, smul_eq_mul, maxwellGram_smul_left, quad_smul]
  exact mul_nonneg hapos.le hbase

private theorem maxwell_quad_nonneg (g : LorentzianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (b : Module.Basis ι ℝ V)
    (c : P → ℝ) {t u v : V} (ht : g.form x t t = -1)
    (hu : g.FutureCausalAt t u) (hv : g.FutureCausalAt t v) :
    0 ≤ gramQuad c (maxwellGram b (g.musical x).symm (g.form x u v) u v) := by
  refine nonneg_at_zero _
    (gramQuad c (maxwellGram b (g.musical x).symm (g.form x t v) t v)) ?_
  intro ε hε
  obtain ⟨htime, hcausal⟩ := LorentzianMetric.FutureCausalAt.timelike_perturbation g ht hu hε
  have h := maxwell_timelike_nonneg g hdim b c ht htime hcausal hv
  rw [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    maxwellGram_add_left, maxwellGram_smul_left, quad_add, quad_smul] at h
  exact h

private theorem maxwell_gram_pos (g : LorentzianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (b : Module.Basis ι ℝ V)
    (htrace : (twoGram b (g.musical x).symm).transpose = twoGram b (g.musical x).symm)
    {t u v : V} (ht : g.form x t t = -1)
    (hu : g.FutureCausalAt t u) (hv : g.FutureCausalAt t v) :
    (maxwellGram b (g.musical x).symm (g.form x u v) u v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
  · change Matrix.conjTranspose _ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [maxwellGram, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_transpose, htrace]
    rw [add_comm ((oneGram b (g.musical x).symm u v).transpose)]
  · simpa only [star_trivial, gramQuad] using maxwell_quad_nonneg g hdim b c ht hu hv

@[expose] public section

namespace BelRobinson

/-- Senovilla's full dominant property in the four-dimensional Weyl case: the four
vectors are independently allowed to be timelike, null, or zero. -/
theorem dominant_property (g : LorentzianMetric I M) (hdim : Module.finrank ℝ E = 4)
    (W : CovariantFour V) (t u v w z : V) (hW : IsWeylAt g W)
    (ht : g.form x t t = -1) (hu : g.FutureCausalAt t u) (hv : g.FutureCausalAt t v)
    (hw : g.FutureCausalAt t w) (hz : g.FutureCausalAt t z) :
    0 ≤ belRobinson g W u v w z := by
  let b := Module.finBasis ℝ V
  obtain ⟨e, _, hdiag⟩ := ObserverFrame.observer_basis_signed g hdim ht
  let r := (g.musical x).symm.toLinearMap
  have hr (i : Fin 4) : r (e.coord i) = BelRobinson.weight i • e i :=
    BelRobinson.metric_raise_coord g e hdiag i
  have htrace := twoGram_transpose_weighted b e r BelRobinson.weight hr
  have hpair := oneGram_transpose_weighted b e r BelRobinson.weight hr w z
  have h₁ := maxwell_gram_pos g hdim b htrace ht hu hv
  have h₂ := maxwell_gram_pos g hdim b htrace ht hw hz
  rw [belRobinson_eq_two_kronecker g b W hW u v w z htrace hpair]
  exact mul_nonneg (by norm_num) (pairing_pos _ h₁ h₂)

end BelRobinson

end

end Dominance

private abbrev E4 := ℝ × (Fin 3 → ℝ)

/-- In the actual smooth Minkowski metric the closed future cone has distinct null inputs. -/
example :
    ∃ g : LorentzianMetric 𝓘(ℝ, E4) E4,
      let t : E4 := (1, 0)
      let u : E4 := (1, ![1, 0, 0])
      let v : E4 := (1, ![-1, 0, 0])
      g.form 0 t t = -1 ∧ g.form 0 u u = 0 ∧ g.form 0 v v = 0 ∧
        g.FutureCausalAt (x := (0 : E4)) t u ∧ g.FutureCausalAt (x := (0 : E4)) t v ∧ u ≠ v := by
  obtain ⟨g, hg, _⟩ := MinkowskiWitness.flat_slice_pairing 3
  refine ⟨g, ?_⟩
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [hg, Fin.sum_univ_three]
  · norm_num [hg, Fin.sum_univ_three]
  · norm_num [hg, Fin.sum_univ_three]
  · norm_num [LorentzianMetric.FutureCausalAt, hg, Fin.sum_univ_three]
  · norm_num [LorentzianMetric.FutureCausalAt, hg, Fin.sum_univ_three]
  · intro h
    have h0 := congrArg (fun p : E4 ↦ p.2 0) h
    norm_num at h0

end

end TruthMines.Core.Geometry.Lorentzian
