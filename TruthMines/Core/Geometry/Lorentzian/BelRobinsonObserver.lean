module

public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonMultilinear
public import TruthMines.Core.Geometry.Lorentzian.CausalCone
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Bel–Robinson observer energy in dimension four

An observer-adapted frame is constructed from the Lorentz metric and the observer, not
assumed as additional data. The proof uses the actual inverse-metric contractions in the
definition and the dual-basis formula for the trace. The final identity is the
four-dimensional case of Senovilla's superenergy-density formula.
-/

@[expose] public section

open scoped BigOperators Manifold ContDiff

namespace TruthMines.Core.Geometry.Lorentzian

namespace ObserverFrame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable (g : LorentzianMetric I M) {x : M}
local notation "V" => TangentSpace I x

omit [FiniteDimensional ℝ E] in
private theorem observer_pos {t v : V} (ht : g.form x t t = -1) (hv : v ≠ 0) :
    0 < g.form x v v + 2 * (g.form x t v)^2 := by
  let a := g.form x t v
  let w : V := v + a • t
  have htw : g.form x t w = 0 := by
    simp [w, smul_eq_mul, ht, a]
  have hww : g.form x w w + a^2 = g.form x v v + 2 * a^2 := by
    simp [w, smul_eq_mul, g.symmetric x v t, ht, a]
    ring
  change 0 < g.form x v v + 2 * a^2
  rw [← hww]
  by_cases hw : w = 0
  · have ha : a ≠ 0 := fun h ↦ hv (by simpa [w, h] using hw)
    simpa [hw] using sq_pos_of_ne_zero ha
  · exact add_pos_of_pos_of_nonneg (positive_perpendicular g (by linarith) hw htw) (sq_nonneg a)

private def observerForm (t v w : V) : ℝ :=
  g.form x v w + 2 * (g.form x t v * g.form x t w)

@[instance_reducible] private noncomputable def observerCore {t : V} (ht : g.form x t t = -1) :
    InnerProductSpace.Core ℝ V where
  inner := observerForm g t
  conj_inner_symm v w := by simp [observerForm, g.symmetric x w v, mul_comm]
  re_inner_nonneg v := by
    change 0 ≤ observerForm g t v v
    by_cases hv : v = 0
    · simp [observerForm, hv]
    · simpa [observerForm, pow_two] using (observer_pos g ht hv).le
  add_left u v w := by
    simp [observerForm]
    ring
  smul_left u v c := by
    simp [observerForm, smul_eq_mul]
    ring
  definite v h := by
    by_contra hv
    exact (observer_pos g ht hv).ne' (by simpa [observerForm, pow_two] using h)

private theorem exists_observer_basis (hdim : Module.finrank ℝ E = 4)
    {t : V} (ht : g.form x t t = -1) :
    ∃ b : Module.Basis (Fin 4) ℝ V, b 0 = t ∧
      ∀ i j, observerForm g t (b i) (b j) = if i = j then 1 else 0 := by
  classical
  let C := observerCore g ht
  let _ : InnerProductSpace.Core ℝ V := C
  let _ : NormedAddCommGroup V := C.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  have htunit : inner ℝ t t = 1 := by
    change observerForm g t t t = 1
    norm_num [observerForm, ht]
  let s : Set (Fin 4) := {0}
  let v : Fin 4 → V := fun _ ↦ t
  have hs : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = 0 := i.property
    have hj : j.val = 0 := j.property
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    simpa [hij, v] using htunit
  let e : E ≃ₗ[ℝ] V :=
    { toFun := fun u ↦ u
      invFun := fun u ↦ u
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hd : Module.finrank ℝ V = Fintype.card (Fin 4) := by
    rw [← e.finrank_eq, Fintype.card_fin]
    exact hdim
  obtain ⟨B, hB⟩ := hs.exists_orthonormalBasis_extension_of_card_eq hd
  refine ⟨B.toBasis, hB 0 (by simp [s]), ?_⟩
  intro i j
  exact (orthonormal_iff_ite.mp B.orthonormal) i j

/-- Construct the observer-adapted frame using the positive observer inner product. -/
theorem observer_basis_signed (hdim : Module.finrank ℝ E = 4)
    {t : V} (ht : g.form x t t = -1) :
    ∃ b : Module.Basis (Fin 4) ℝ V, b 0 = t ∧
      ∀ i j, g.form x (b i) (b j) =
        if i = j then (if i = 0 then -1 else 1) else 0 := by
  classical
  obtain ⟨b, hb, hh⟩ := exists_observer_basis g hdim ht
  have htb (i : Fin 4) : g.form x t (b i) = if i = 0 then -1 else 0 := by
    have he := hh 0 i
    rw [hb] at he
    have hf : observerForm g t t (b i) = -g.form x t (b i) := by
      simp [observerForm, ht]
      ring
    rw [hf] at he
    by_cases hi : i = 0
    · simp [hi, hb, ht]
    · simpa [Ne.symm hi, hi] using he
  refine ⟨b, hb, ?_⟩
  intro i j
  by_cases hi : i = 0
  · subst i
    rw [hb]
    by_cases hj : j = 0
    · simp [hj, hb, ht]
    · simpa [hj, Ne.symm hj] using htb j
  · by_cases hj : j = 0
    · subst j
      rw [hb, g.symmetric x (b i) t]
      simpa [hi] using htb i
    · have he := hh i j
      rw [observerForm, htb, htb] at he
      simpa [hi, hj] using he

/-- A Lorentz-orthonormal tetrad may prescribe any unit observer and
one unit spacelike vector perpendicular to it. In particular the spatial
axis can be aligned with a chosen null generator without any global frame.
-/
theorem observer_basis_signed_pair (hdim : Module.finrank ℝ E = 4)
    {t u : V} (ht : g.form x t t = -1) (htu : g.form x t u = 0) (hu : g.form x u u = 1) :
    ∃ b : Module.Basis (Fin 4) ℝ V, b 0 = t ∧ b 1 = u ∧
      ∀ i j, g.form x (b i) (b j) =
        if i = j then (if i = 0 then -1 else 1) else 0 := by
  classical
  let C := observerCore g ht
  let _ : InnerProductSpace.Core ℝ V := C
  let _ : NormedAddCommGroup V := C.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  have h0 : inner ℝ t t = 1 := by
    change observerForm g t t t = 1
    norm_num [observerForm, ht]
  have h1 : inner ℝ u u = 1 := by
    change observerForm g t u u = 1
    norm_num [observerForm, hu, htu]
  have h01 : inner ℝ t u = 0 := by
    change observerForm g t t u = 0
    simp [observerForm, htu]
  have h10 : inner ℝ u t = 0 := by
    change observerForm g t u t = 0
    simp [observerForm, g.symmetric x u t, htu]
  have nt : ‖t‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at h0
    nlinarith [norm_nonneg t]
  have nu : ‖u‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg u]
  let S : Set (Fin 4) := {0,1}
  let f : Fin 4 → V := fun i => if i = 0 then t else u
  have hs : Orthonormal ℝ (S.domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    change i ∈ ({0,1} : Set (Fin 4)) at hi
    change j ∈ ({0,1} : Set (Fin 4)) at hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      norm_num [Set.domRestrict, f, h0, h1, h01, h10, nt, nu]
  let ident : E ≃ₗ[ℝ] V :=
    { toFun := fun v ↦ v
      invFun := fun v ↦ v
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hd : Module.finrank ℝ V = Fintype.card (Fin 4) := by
    rw [← ident.finrank_eq, Fintype.card_fin]
    exact hdim
  obtain ⟨B, hB⟩ := hs.exists_orthonormalBasis_extension_of_card_eq hd
  let b := B.toBasis
  have hb0 : b 0 = t := by simpa [b, f] using hB 0 (by simp [S])
  have hb1 : b 1 = u := by simpa [b, f] using hB 1 (by simp [S])
  have hh (i j : Fin 4) : observerForm g t (b i) (b j) = if i = j then 1 else 0 :=
    (orthonormal_iff_ite.mp B.orthonormal) i j
  have htb (j : Fin 4) : g.form x t (b j) = if j = 0 then -1 else 0 := by
    have e := hh 0 j
    rw [hb0] at e
    have h : observerForm g t t (b j) = -g.form x t (b j) := by
      simp [observerForm, ht]; ring
    rw [h] at e
    by_cases hj : j = 0
    · simp [hj, hb0, ht]
    · simpa [hj, Ne.symm hj] using e
  refine ⟨b, hb0, hb1, ?_⟩
  intro i j
  by_cases hi : i = 0
  · subst i; rw [hb0]
    by_cases hj : j = 0
    · simp [hj, hb0, ht]
    · simpa [hj, Ne.symm hj] using htb j
  · by_cases hj : j = 0
    · subst j; rw [hb0, g.symmetric x (b i) t]
      simpa [hi, Ne.symm hi] using htb i
    · have e := hh i j
      rw [observerForm, htb, htb] at e
      simpa [hi,hj] using e

end ObserverFrame

namespace TraceContraction

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ V] in
/-- The contraction in a basis is the trace of the induced operator on the algebraic dual. -/
private theorem basis_eq_trace (b : Module.Basis ι ℝ V) (raise : Module.Dual ℝ V →ₗ[ℝ] V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    (∑ i, B (b i) (raise (b.coord i))) =
      LinearMap.trace ℝ (Module.Dual ℝ V) (B.flip.comp raise) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ b.dualBasis]
  simp [Matrix.trace, LinearMap.toMatrix_apply, Module.Basis.coe_dualBasis]

theorem trace_contraction_in_basis (b : Module.Basis ι ℝ V)
    (raise : Module.Dual ℝ V →ₗ[ℝ] V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    traceContraction raise (fun a b ↦ B a b) = ∑ i, B (b i) (raise (b.coord i)) := by
  exact (basis_eq_trace (Module.finBasis ℝ V) raise B).trans (basis_eq_trace b raise B).symm

/-- A finite sum of integrands may be taken outside the trace contraction. -/
theorem trace_contraction_sum {ι' : Type*} [Fintype ι'] (raise : Module.Dual ℝ V → V)
    (F : ι' → V → V → ℝ) :
    traceContraction raise (fun a b ↦ ∑ i, F i a b) = ∑ i, traceContraction raise (F i) := by
  unfold traceContraction
  rw [Finset.sum_comm]

/-- Evaluate a trace of a product of linear functionals in any basis. -/
theorem trace_contraction_product (b : Module.Basis ι ℝ V) (raise : Module.Dual ℝ V →ₗ[ℝ] V)
    (L R : V →ₗ[ℝ] ℝ) :
    traceContraction raise (fun u v ↦ L u * R v) =
      ∑ i, L (b i) * R (raise (b.coord i)) := by
  simpa [LinearMap.smulRight_apply, smul_eq_mul] using
    trace_contraction_in_basis b raise (L.smulRight R)

end TraceContraction

namespace TensorEvaluation

open TraceContraction

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable (b : Module.Basis ι ℝ V) (raise : Module.Dual ℝ V →ₗ[ℝ] V) (W : CovariantFour V)

theorem slot0 (b₁ b₁' c c' d d' : V) :
    traceContraction raise (fun u v ↦ W.eval u b₁ c d * W.eval v b₁' c' d') =
      ∑ j, W.eval (b j) b₁ c d * W.eval (raise (b.coord j)) b₁' c' d' := by
  let L := W.toLinearMap ![0, b₁, c, d] 0
  let R := W.toLinearMap ![0, b₁', c', d'] 0
  simpa only [L,R,CovariantFour.eval_slot0] using trace_contraction_product b raise L R

theorem slot1 (a a' c c' d d' : V) :
    traceContraction raise (fun u v ↦ W.eval a u c d * W.eval a' v c' d') =
      ∑ j, W.eval a (b j) c d * W.eval a' (raise (b.coord j)) c' d' := by
  let L := W.toLinearMap ![a, 0, c, d] 1
  let R := W.toLinearMap ![a', 0, c', d'] 1
  simpa only [L,R,CovariantFour.eval_slot1] using trace_contraction_product b raise L R

theorem slot2 (a a' b₁ b₁' d d' : V) :
    traceContraction raise (fun u v ↦ W.eval a b₁ u d * W.eval a' b₁' v d') =
      ∑ j, W.eval a b₁ (b j) d * W.eval a' b₁' (raise (b.coord j)) d' := by
  let L := W.toLinearMap ![a, b₁, 0, d] 2
  let R := W.toLinearMap ![a', b₁', 0, d'] 2
  simpa only [L,R,CovariantFour.eval_slot2] using trace_contraction_product b raise L R

theorem slot3 (a a' b₁ b₁' c c' : V) :
    traceContraction raise (fun u v ↦ W.eval a b₁ c u * W.eval a' b₁' c' v) =
      ∑ j, W.eval a b₁ c (b j) * W.eval a' b₁' c' (raise (b.coord j)) := by
  let L := W.toLinearMap ![a, b₁, c, 0] 3
  let R := W.toLinearMap ![a', b₁', c', 0] 3
  simpa only [L,R,CovariantFour.eval_slot3] using trace_contraction_product b raise L R

theorem square_in_basis :
    W.contractedSquare raise =
      ∑ l, ∑ k, ∑ j, ∑ i,
        W.eval (b i) (b j) (b k) (b l) *
          W.eval (raise (b.coord i)) (raise (b.coord j)) (raise (b.coord k)) (raise (b.coord l)) := by
  unfold CovariantFour.contractedSquare
  simp_rw [slot3 b raise W, trace_contraction_sum, slot2 b raise W, trace_contraction_sum,
    slot1 b raise W, trace_contraction_sum, slot0 b raise W]

omit [FiniteDimensional ℝ V] in
theorem eval_smul (u v w z : V) (a b c d : ℝ) :
    W.eval (a • u) (b • v) (c • w) (d • z) = (a * b * c * d) * W.eval u v w z := by
  unfold CovariantFour.eval
  have hp : (![a • u, b • v, c • w, d • z] : Fin 4 → V) =
      fun i ↦ (![a, b, c, d] : Fin 4 → ℝ) i • (![u, v, w, z] : Fin 4 → V) i := by
    funext i
    fin_cases i <;> rfl
  rw [hp, W.map_smul_univ, Fin.prod_univ_four, smul_eq_mul]
  rfl

end TensorEvaluation

namespace BelRobinson

open ObserverFrame TensorEvaluation
open scoped BigOperators

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {x : M}
local notation "V" => TangentSpace I x
variable (g : LorentzianMetric I M) (W : CovariantFour V)

/-- The sign of an observer-frame coordinate in signature `(-,+,+,+)`. -/
def weight (i : Fin 4) : ℝ := if i = 0 then -1 else 1

private noncomputable def observerRaiseLinear (t : V) : Module.Dual ℝ V →ₗ[ℝ] V where
  toFun f := (g.toPseudoRiemannianMetric.musical x).symm f + (2 * f t) • t
  map_add' f k := by
    simp [mul_add, add_smul, add_assoc, add_comm, add_left_comm]
  map_smul' c f := by
    simp [smul_eq_mul, smul_smul, smul_add, mul_left_comm]

/-- The metric inverse raises the dual of a signed orthonormal basis vector. -/
theorem metric_raise_coord (b : Module.Basis (Fin 4) ℝ V)
    (h : ∀ i j, g.form x (b i) (b j) = if i = j then weight i else 0) (i : Fin 4) :
    (g.toPseudoRiemannianMetric.musical x).symm (b.coord i) = weight i • b i := by
  apply (g.toPseudoRiemannianMetric.musical x).injective
  rw [LinearEquiv.apply_symm_apply]
  apply b.ext
  intro j
  change b.coord i (b j) = g.form x (weight i • b i) (b j)
  by_cases hij : i = j
  · subst j
    by_cases h0 : i = 0 <;> simp [h, weight, h0]
  · simp [h, hij, smul_eq_mul, Module.Basis.coord_apply]

private theorem observer_raise_coord (b : Module.Basis (Fin 4) ℝ V) {t : V}
    (h0 : b 0 = t)
    (h : ∀ i j, g.form x (b i) (b j) = if i = j then weight i else 0) (i : Fin 4) :
    observerRaiseLinear g t (b.coord i) = b i := by
  change (g.toPseudoRiemannianMetric.musical x).symm (b.coord i) + (2 * b.coord i t) • t = b i
  rw [metric_raise_coord g b h]
  have hi : b.coord i t = if i = 0 then 1 else 0 := by
    rw [← h0]
    by_cases hi0 : i = 0
    · subst i
      simp
    · simp [Module.Basis.coord_apply, hi0]
  rw [hi]
  by_cases h0i : i = 0
  · subst i
    rw [h0, ← add_smul]
    norm_num [weight]
  · simp [h0i, weight]

end BelRobinson

namespace WeightedContraction

open TensorEvaluation TraceContraction
open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable (b : Module.Basis (Fin 4) ℝ V) (raise : Module.Dual ℝ V →ₗ[ℝ] V)
variable (W : CovariantFour V) (w : Fin 4 → ℝ)
variable (hr : ∀ i, raise (b.coord i) = w i • b i)
include hr

private theorem square_weight :
    W.contractedSquare raise =
      ∑ l, ∑ k, ∑ j, ∑ i, w i * w j * w k * w l *
        W.eval (b i) (b j) (b k) (b l) ^ 2 := by
  simp_rw [square_in_basis b raise W, hr, eval_smul W]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem mixed_weight (t : V) :
    (traceContraction raise fun i i' ↦ traceContraction raise fun j j' ↦
      W.eval t i t j * W.eval t i' t j') =
        ∑ j, ∑ i, w i * w j * W.eval t (b i) t (b j) ^ 2 := by
  simp_rw [slot3 b raise W, trace_contraction_sum, slot1 b raise W, hr]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hc := eval_smul W t (b i) t (b j) 1 (w i) 1 (w j)
  simp only [one_smul, one_mul, mul_one] at hc
  rw [hc]
  ring

private theorem tripleLeft_weight (t : V) :
    (traceContraction raise fun i i' ↦ traceContraction raise fun j j' ↦
      traceContraction raise fun k k' ↦ W.eval i j t k * W.eval i' j' t k') =
      ∑ k, ∑ j, ∑ i, w i * w j * w k * W.eval (b i) (b j) t (b k) ^ 2 := by
  simp_rw [slot3 b raise W, trace_contraction_sum, slot1 b raise W, trace_contraction_sum, slot0 b raise W,
    hr]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  have hc := eval_smul W (b i) (b j) t (b k) (w i) (w j) 1 (w k)
  simp only [one_smul, mul_one] at hc
  rw [hc]
  ring

private theorem tripleRight_weight (t : V) :
    (traceContraction raise fun i i' ↦ traceContraction raise fun j j' ↦
      traceContraction raise fun k k' ↦ W.eval t i j k * W.eval t i' j' k') =
      ∑ k, ∑ j, ∑ i, w i * w j * w k * W.eval t (b i) (b j) (b k) ^ 2 := by
  simp_rw [slot3 b raise W, trace_contraction_sum, slot2 b raise W, trace_contraction_sum, slot1 b raise W,
    hr]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  have hc := eval_smul W t (b i) (b j) (b k) 1 (w i) (w j) (w k)
  simp only [one_smul, one_mul] at hc
  rw [hc]
  ring


end WeightedContraction

namespace BelRobinson

/-- In four dimensions, the trace terms in the superenergy expression cancel the signed
weights and recover the sum of squares in the observer frame. -/
private theorem signed_expansion (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hl : ∀ i j k l, F i j k l = - F j i k l)
    (hr : ∀ i j k l, F i j k l = - F i j l k) :
    16 * (∑ j, ∑ i, weight i * weight j * F 0 i 0 j ^ 2) +
    4 * (∑ k, ∑ j, ∑ i, weight i * weight j * weight k * F i j 0 k ^ 2) +
    4 * (∑ k, ∑ j, ∑ i, weight i * weight j * weight k * F 0 i j k ^ 2) +
    (∑ l, ∑ k, ∑ j, ∑ i, weight i * weight j * weight k * weight l * F i j k l ^ 2) =
    ∑ l, ∑ k, ∑ j, ∑ i, F i j k l ^ 2 := by
  have left_zero (k l) : F 0 0 k l = 0 := by linarith [hl 0 0 k l]
  have right_zero (i j) : F i j 0 0 = 0 := by linarith [hr i j 0 0]
  have left_pow (i k l) : F i 0 k l ^ 2 = F 0 i k l ^ 2 := by rw [hl i 0 k l]; ring
  have right_pow (i j k) : F i j k 0 ^ 2 = F i j 0 k ^ 2 := by rw [hr i j k 0]; ring
  simp only [Fin.sum_univ_four]
  norm_num [weight, left_pow, right_pow, left_zero, right_zero]
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {x : M}
local notation "V" => TangentSpace I x

private lemma sum_norm_zero (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hn : (∑ l, ∑ k, ∑ j, ∑ i, F i j k l ^ 2) = 0) (i j k l : Fin 4) :
    F i j k l = 0 := by
  have h1 : (∑ k, ∑ j, ∑ i, F i j k l ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦
        Finset.sum_nonneg fun i _ ↦ sq_nonneg (F i j k l))).mp hn l (Finset.mem_univ _)
  have h2 : (∑ j, ∑ i, F i j k l ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ Finset.sum_nonneg fun j _ ↦
        Finset.sum_nonneg fun i _ ↦ sq_nonneg (F i j k l))).mp h1 k (Finset.mem_univ _)
  have h3 : (∑ i, F i j k l ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (F i j k l))).mp h2 j (Finset.mem_univ _)
  have h4 : F i j k l ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ sq_nonneg (F i j k l))).mp h3 i (Finset.mem_univ _)
  simpa [pow_two] using h4

/-- The Bel–Robinson energy of a unit timelike observer is one eighth of the observer-metric
square contraction. It is nonnegative, and it vanishes precisely for the zero Weyl tensor. -/
theorem observer_energy (g : LorentzianMetric I M) (hdim : Module.finrank ℝ E = 4)
    (W : CovariantFour V) (t : V) (hW : IsWeylAt g (x := x) W)
    (ht : g.form x t t = -1) :
    8 * belRobinson g (x := x) W t t t t = observerSquaredNorm g (x := x) W t ∧
      0 ≤ belRobinson g (x := x) W t t t t ∧
      (belRobinson g (x := x) W t t t t = 0 ↔ W = 0) := by
  classical
  obtain ⟨b, hb, hf⟩ := ObserverFrame.observer_basis_signed g hdim ht
  let F (i j k l : Fin 4) := W.eval (b i) (b j) (b k) (b l)
  have hL : ∀ i j k l, F i j k l = - F j i k l :=
    fun i j k l ↦ hW.alternating_first (b i) (b j) (b k) (b l)
  have hR : ∀ i j k l, F i j k l = - F i j l k := by
    intro i j k l
    calc
      F i j k l = F k l i j := hW.exchange_pairs _ _ _ _
      _ = - F l k i j := hL _ _ _ _
      _ = - F i j l k := congrArg Neg.neg (hW.exchange_pairs _ _ _ _)
  let A : Module.Dual ℝ V →ₗ[ℝ] V := observerRaiseLinear g t
  have hA (i : Fin 4) : A (b.coord i) = (fun _ : Fin 4 ↦ (1 : ℝ)) i • b i := by
    simpa [A] using observer_raise_coord g b hb hf i
  have hn : observerSquaredNorm g (x := x) W t = ∑ l, ∑ k, ∑ j, ∑ i, F i j k l ^ 2 := by
    change W.contractedSquare A = _
    simpa [F] using WeightedContraction.square_weight b A W (fun _ ↦ 1) hA
  let R : Module.Dual ℝ V →ₗ[ℝ] V := (g.toPseudoRiemannianMetric.musical x).symm.toLinearMap
  have hRcoord (i : Fin 4) : R (b.coord i) = weight i • b i :=
    metric_raise_coord g b hf i
  have hm := WeightedContraction.mixed_weight b R W weight hRcoord t
  have hleft := WeightedContraction.tripleLeft_weight b R W weight hRcoord t
  have hright := WeightedContraction.tripleRight_weight b R W weight hRcoord t
  have hsq := WeightedContraction.square_weight b R W weight hRcoord
  have he : 8 * belRobinson g (x := x) W t t t t = observerSquaredNorm g (x := x) W t := by
    rw [hn]

    have hcoe : (R : Module.Dual ℝ V → V) =
        ((g.toPseudoRiemannianMetric.musical x).symm : Module.Dual ℝ V → V) := rfl
    rw [hcoe] at hm hleft hright hsq
    simp only [belRobinson, ht, hm, hleft, hright, hsq]
    rw [← hb]
    convert signed_expansion F hL hR using 1
    ring
  refine ⟨he, ?_, ?_⟩
  · have hpos : (0 : ℝ) ≤ ∑ l, ∑ k, ∑ j, ∑ i, F i j k l ^ 2 :=
      Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦
        Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (F i j k l)
    rw [← hn, ← he] at hpos
    linarith
  · constructor
    · intro h0
      have hsum : (∑ l, ∑ k, ∑ j, ∑ i, F i j k l ^ 2) = 0 := by
        rw [← hn, ← he, h0, mul_zero]
      apply Module.Basis.ext_multilinear (fun _ : Fin 4 ↦ b)
      intro v
      change W (fun k ↦ b (v k)) = 0
      have hv : (![b (v 0), b (v 1), b (v 2), b (v 3)] : Fin 4 → V) =
          fun i ↦ b (v i) := by
        funext i
        fin_cases i <;> rfl
      simpa only [F, CovariantFour.eval, hv] using
        sum_norm_zero F hsum (v 0) (v 1) (v 2) (v 3)
    · intro h0
      subst W
      have hnorm0 : observerSquaredNorm g (x := x) (0 : CovariantFour V) t = 0 := by
        simp [observerSquaredNorm, CovariantFour.contractedSquare, traceContraction, CovariantFour.eval]
      linarith

end BelRobinson

namespace NontrivialWeyl

open ObserverFrame BelRobinson TraceContraction
open scoped BigOperators

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private noncomputable def monomial (a b c d : Module.Dual ℝ V) : CovariantFour V :=
  (MultilinearMap.mkPiAlgebra ℝ (Fin 4) ℝ).compLinearMap ![a, b, c, d]

private theorem eval_monomial (a b c d : Module.Dual ℝ V) (u v w z : V) :
    (monomial a b c d).eval u v w z = a u * b v * c w * d z := by
  simp [monomial, CovariantFour.eval, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_four]

private noncomputable def exteriorSquareTensor (a b : Module.Dual ℝ V) : CovariantFour V :=
  monomial a b a b - monomial a b b a - monomial b a a b + monomial b a b a

private theorem eval_sub (W U : CovariantFour V) (u v w z : V) :
    (W - U).eval u v w z = W.eval u v w z - U.eval u v w z := rfl

private theorem exterior_eval (a b : Module.Dual ℝ V) (u v w z : V) :
    (exteriorSquareTensor a b).eval u v w z =
      (a u * b v - b u * a v) * (a w * b z - b w * a z) := by
  change (exteriorSquareTensor a b) ![u, v, w, z] = _
  have hm (a b c d : Module.Dual ℝ V) :
      (monomial a b c d) ![u, v, w, z] = a u * b v * c w * d z :=
    eval_monomial a b c d u v w z
  simp only [exteriorSquareTensor, add_apply, sub_apply, hm]
  ring

variable [FiniteDimensional ℝ V]

private noncomputable def covectorPair (raise : Module.Dual ℝ V → V) (a b : Module.Dual ℝ V) : ℝ :=
  traceContraction raise fun u v ↦ a u * b v

private theorem trace_sub (raise : Module.Dual ℝ V → V) (F G : V → V → ℝ) :
    traceContraction raise (fun a b ↦ F a b - G a b) =
      traceContraction raise F - traceContraction raise G := by
  simp [traceContraction, Finset.sum_sub_distrib]

private theorem trace_exterior (raise : Module.Dual ℝ V → V) (a b : Module.Dual ℝ V) (u v : V) :
    traceContraction raise (fun i j ↦ (exteriorSquareTensor a b).eval i u j v) =
      b u * b v * covectorPair raise a a - b u * a v * covectorPair raise a b -
        a u * b v * covectorPair raise b a + a u * a v * covectorPair raise b b := by
  simp only [exterior_eval, covectorPair, traceContraction, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Algebra

section ActualFiber

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {x : M}
local notation "V" => TangentSpace I x

/-- A nonzero test tensor: the difference of two decomposable squares with a common
null covector and transverse orthonormal spacelike covectors. -/
private theorem weyl_exists (g : LorentzianMetric I M) (hdim : Module.finrank ℝ E = 4)
    (t : V) (ht : g.form x t t = -1) :
    ∃ W : CovariantFour V, IsWeylAt g (x := x) W ∧ W ≠ 0 := by
  classical
  obtain ⟨b, _, hf⟩ := observer_basis_signed g hdim ht
  let R : Module.Dual ℝ V →ₗ[ℝ] V := (g.toPseudoRiemannianMetric.musical x).symm.toLinearMap
  have hR (i : Fin 4) : R (b.coord i) = weight i • b i := metric_raise_coord g b hf i
  have pair_eval (a c : Module.Dual ℝ V) :
      covectorPair R a c = ∑ i, weight i * a (b i) * c (b i) := by
    rw [covectorPair, trace_contraction_product b R a c]
    simp_rw [hR, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let a : Module.Dual ℝ V := b.coord 0 + b.coord 1
  let p := b.coord 2
  let q := b.coord 3
  have haa : covectorPair R a a = 0 := by
    norm_num [pair_eval, a, weight, Fin.sum_univ_four, Module.Basis.coord_apply, Finsupp.single_apply]
  have hap : covectorPair R a p = 0 := by
    norm_num [pair_eval, a, p, weight, Fin.sum_univ_four, Module.Basis.coord_apply, Finsupp.single_apply]
  have hpa : covectorPair R p a = 0 := by
    norm_num [pair_eval, a, p, weight, Fin.sum_univ_four, Module.Basis.coord_apply, Finsupp.single_apply]
  have haq : covectorPair R a q = 0 := by
    norm_num [pair_eval, a, q, weight, Fin.sum_univ_four, Module.Basis.coord_apply, Finsupp.single_apply]
  have hqa : covectorPair R q a = 0 := by
    norm_num [pair_eval, a, q, weight, Fin.sum_univ_four, Module.Basis.coord_apply, Finsupp.single_apply]
  have hpp : covectorPair R p p = 1 := by
    norm_num [pair_eval, p, weight, Fin.sum_univ_four, Module.Basis.coord_apply, Finsupp.single_apply]
  have hqq : covectorPair R q q = 1 := by
    norm_num [pair_eval, q, weight, Fin.sum_univ_four, Module.Basis.coord_apply, Finsupp.single_apply]
  let W := exteriorSquareTensor a p - exteriorSquareTensor a q
  refine ⟨W, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u v w z
    simp only [W, eval_sub, exterior_eval]
    ring
  · intro u v w z
    simp only [W, eval_sub, exterior_eval]
    ring
  · intro u v w z
    simp only [W, eval_sub, exterior_eval]
    ring
  · intro u v
    change traceContraction R (fun i j ↦ W.eval i u j v) = 0
    simp [W, eval_sub, trace_sub, trace_exterior, haa, hap, hpa, haq, hqa, hpp, hqq]
  · have hvalue : W.eval (b 0) (b 2) (b 0) (b 2) = 1 := by
      norm_num [W, eval_sub, exterior_eval, a, p, q, Module.Basis.coord_apply, Finsupp.single_apply]
    intro h0
    rw [h0] at hvalue
    simp [CovariantFour.eval] at hvalue

end ActualFiber

end NontrivialWeyl

open Bundle FiberBundle
open scoped BigOperators ContDiff Manifold

namespace MinkowskiWitness

private abbrev Spacetime (n : ℕ) := ℝ × (Fin n → ℝ)

private def lorentzPair {n : ℕ} (v w : Spacetime n) : ℝ :=
  -v.1 * w.1 + ∑ i, v.2 i * w.2 i

private noncomputable def flatMetricTensor (n : ℕ) :
    Spacetime n →L[ℝ] Spacetime n →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ lorentzPair
    (fun x y z ↦ by simp [lorentzPair, add_mul, Finset.sum_add_distrib]; ring)
    (fun c x y ↦ by
      change -(c * x.1) * y.1 + ∑ i, (c * x.2 i) * y.2 i =
        c * (-x.1 * y.1 + ∑ i, x.2 i * y.2 i)
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun x y z ↦ by simp [lorentzPair, mul_add, Finset.sum_add_distrib]; ring)
    (fun c x y ↦ by
      change -x.1 * (c * y.1) + ∑ i, x.2 i * (c * y.2 i) =
        c * (-x.1 * y.1 + ∑ i, x.2 i * y.2 i)
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ ↦ by ring)).toContinuousBilinearMap

private noncomputable def metricTensorAt (n : ℕ) (x : Spacetime n) :
    TangentSpace 𝓘(ℝ, Spacetime n) x →L[ℝ] TangentSpace 𝓘(ℝ, Spacetime n) x →L[ℝ] ℝ :=
  flatMetricTensor n

private theorem metricTensorAt_eval (n : ℕ) (x : Spacetime n)
    (u v : TangentSpace 𝓘(ℝ, Spacetime n) x) :
    metricTensorAt n x u v = lorentzPair u v := rfl

private noncomputable def flatMetric (n : ℕ) :
    LorentzianMetric 𝓘(ℝ, Spacetime n) (Spacetime n) where
  form := metricTensorAt n
  smooth_form := by
    intro x
    rw [contMDiffAt_section]
    convert (contMDiffAt_const (c := flatMetricTensor n)) using 1
    funext y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp [ContinuousLinearMap.inCoordinates, hom_trivializationAt_apply, metricTensorAt]
    rfl
  symmetric := by
    intro x u v
    simp only [metricTensorAt_eval]
    simp [lorentzPair, mul_comm]
  nondegenerate := by
    intro x u v h
    have he (w : Spacetime n) : lorentzPair u w = lorentzPair v w := DFunLike.congr_fun h w
    apply Prod.ext
    · have ht := he (1, 0)
      simp [lorentzPair] at ht
      exact ht
    · funext i
      classical
      have hs := he (0, Pi.single i 1)
      simpa [lorentzPair, Pi.single_apply, mul_ite] using hs
  index_one := by
    intro x
    refine ⟨(1, 0), ?_, ?_⟩
    · change lorentzPair ((1, 0) : Spacetime n) (1, 0) = -1
      simp [lorentzPair]
    · intro v h0 hv
      change lorentzPair ((1, 0) : Spacetime n) v = 0 at h0
      have hz : v.1 = 0 := by simpa [lorentzPair] using h0
      classical
      have he : ∃ i, v.2 i ≠ 0 := by
        by_contra! hf
        exact hv (Prod.ext hz (funext hf))
      obtain ⟨i, hi⟩ := he
      change 0 < lorentzPair v v
      simp [lorentzPair, hz]
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

/-- The smooth Minkowski product metric induces the Euclidean pairing on every
constant-time slice via the actual tangent-bundle pullback. The first equality
identifies the ambient metric, not just its spatial restriction. -/
theorem flat_slice_pairing (n : ℕ) :
    ∃ g : LorentzianMetric 𝓘(ℝ, ℝ × (Fin n → ℝ)) (ℝ × (Fin n → ℝ)),
      (∀ (p : ℝ × (Fin n → ℝ)) (u v : ℝ × (Fin n → ℝ)),
        g.form p u v = -u.1 * v.1 + ∑ i, u.2 i * v.2 i) ∧
      (∀ (τ : ℝ) (x u v : Fin n → ℝ),
        g.sliceFlat 𝓘(ℝ, Fin n → ℝ) (fun y ↦ (τ, y)) x u v = ∑ i, u i * v i) := by
  refine ⟨flatMetric n, fun _ _ _ ↦ rfl, ?_⟩
  intro τ x u v
  have hf : HasFDerivAt (fun y : Fin n → ℝ ↦ (τ, y))
      (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) x := hasFDerivAt_prodMk_right τ x
  have hm : mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Spacetime n) (fun y ↦ (τ, y)) x =
      ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ) := hf.hasMFDerivAt.mfderiv
  unfold LorentzianMetric.sliceFlat
  rw [hm]
  change lorentzPair ((0, u) : Spacetime n) (0, v) = _
  simp [lorentzPair]

/-- The smooth four-dimensional Minkowski metric has a tangent fibre at the origin supporting
nonzero algebraic Weyl tensors. The test tensor is not the curvature of the flat metric. -/
example :
    ∃ W : CovariantFour (TangentSpace 𝓘(ℝ, Spacetime 3) (0 : Spacetime 3)),
      IsWeylAt (flatMetric 3) (x := (0 : Spacetime 3)) W ∧ W ≠ 0 := by
  have hdim : Module.finrank ℝ (Spacetime 3) = 4 := by
    norm_num [Spacetime, Module.finrank_prod, Module.finrank_fin_fun]
  let t : TangentSpace 𝓘(ℝ, Spacetime 3) (0 : Spacetime 3) := (1, 0)
  have ht : (flatMetric 3).form 0 t t = -1 := by
    change lorentzPair ((1, 0) : Spacetime 3) (1, 0) = -1
    simp [lorentzPair]
  exact NontrivialWeyl.weyl_exists (flatMetric 3) hdim t ht

end MinkowskiWitness

end TruthMines.Core.Geometry.Lorentzian
