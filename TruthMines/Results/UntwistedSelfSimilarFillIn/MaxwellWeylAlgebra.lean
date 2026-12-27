module

public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Dimensional Maxwell Stress Dominance, Bivector Cauchy Vanishing, and Weyl Annihilation

Pointwise algebraic theorems in signature `(-, +, +, +)` and dimension `4`:

1. **Maxwell stress causal dominance (`maxwellStress_observer_nonpos`)**: for any skew-symmetric
   `(0, 2)` form `F`, unit timelike `N` (`g(N, N) = -1`), and causal `K` with `0 < g(K, N)` and
   `g(K, K) ≤ 0`, the Maxwell energy-momentum pairing `T[F](N, K)` is non-positive.
2. **Null/timelike contraction rigidity (`bivector_apply_eq_zero_of_maxwellStress_eq_zero`,
   `bivector_eq_zero_of_maxwellStress_eq_zero_of_timelike`)**: vanishing `T[F](N, K) = 0` forces
   `ι_K F = 0` even when `K` is null (`g(K, K) = 0`), and forces `F = 0` whenever `K` is strictly
   timelike (`g(K, K) < 0`).
3. **Boundary normal flux cancellation (`transgression_normal_pairing_eq_zero`)**: if `K` and
   `ι_K F` both annihilate the 2-plane `{N, e₁}⊥`, then
   `-g(K, N) T[F](K, e₁) + g(K, e₁) T[F](N, K) = 0`.
4. **Spacelike Maxwell Cauchy first-jet vanishing (`covDeriv_bivector_zero_of_spatial_zero`)**:
   any closed (`dF = 0`) and divergence-free (`div_g F = 0`) bivector first jet whose three spatial
   derivatives along a spacelike hyperplane vanish identically has vanishing normal derivative as
   well (`∇F = 0`).
5. **4D Weyl observer annihilation (`weyl_eq_zero_of_timelike_observer_annihilated`)**: in
   dimension `4`, any algebraic Weyl tensor `W` (`IsWeylAt g W`) annihilated in one slot by a
   strictly timelike vector `K` (`g(K, K) < 0`) vanishes identically (`W = 0`).
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped BigOperators Manifold ContDiff

namespace TruthMines.Results.UntwistedSelfSimilarFillIn

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ObserverFrame
open TruthMines.Core.Geometry.Lorentzian.TraceContraction

section MaxwellAndWeyl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Metric norm squared `F_{ab} F^{ab}` of a continuous bilinear form `F` at `p ∈ M`. -/
def bivectorNormSq (g : LorentzianMetric I M) (p : M)
    (F : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) : ℝ :=
  let R := (g.toPseudoRiemannianMetric.musical p).symm
  traceContraction R fun a c =>
    traceContraction R fun u v => F a u * F c v

/-- Intrinsic Maxwell stress-energy bilinear form
`T[F](u, v) = g^{ab} F(u, a) F(v, b) - (1/4) g(u, v) (F_{ab} F^{ab})` at `p ∈ M`. -/
def maxwellStress (g : LorentzianMetric I M) (p : M)
    (F : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (u v : TangentSpace I p) : ℝ :=
  let R := (g.toPseudoRiemannianMetric.musical p).symm
  traceContraction R (fun a b => F u a * F v b) -
    (1 / 4 : ℝ) * g.form p u v * bivectorNormSq g p F

theorem single_contraction_in_signed_basis
    (g : LorentzianMetric I M) {p : M}
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hf : ∀ i j, g.form p (b i) (b j) = if i = j then BelRobinson.weight i else 0)
    (F : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (u v : TangentSpace I p) :
    traceContraction (g.toPseudoRiemannianMetric.musical p).symm (fun x y => F u x * F v y) =
      ∑ i : Fin 4, BelRobinson.weight i * F u (b i) * F v (b i) := by
  let R : Module.Dual ℝ (TangentSpace I p) →ₗ[ℝ] TangentSpace I p :=
    (g.toPseudoRiemannianMetric.musical p).symm.toLinearMap
  have hR (i : Fin 4) : R (b.coord i) = BelRobinson.weight i • b i :=
    BelRobinson.metric_raise_coord g b hf i
  have htr := trace_contraction_product b R (F u).toLinearMap (F v).toLinearMap
  change traceContraction R (fun x y => (F u).toLinearMap x * (F v).toLinearMap y) = _
  rw [htr]
  refine Finset.sum_congr rfl fun i _ => ?_
  change F u (b i) * F v (R (b.coord i)) = _
  rw [hR i, map_smul, smul_eq_mul]
  ring

theorem bivectorNormSq_in_signed_basis
    (g : LorentzianMetric I M) {p : M}
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hf : ∀ i j, g.form p (b i) (b j) = if i = j then BelRobinson.weight i else 0)
    (F : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :
    bivectorNormSq g p F =
      ∑ i : Fin 4, ∑ j : Fin 4,
        BelRobinson.weight i * BelRobinson.weight j * F (b i) (b j) ^ 2 := by
  let R : Module.Dual ℝ (TangentSpace I p) →ₗ[ℝ] TangentSpace I p :=
    (g.toPseudoRiemannianMetric.musical p).symm.toLinearMap
  have hR (i : Fin 4) : R (b.coord i) = BelRobinson.weight i • b i :=
    BelRobinson.metric_raise_coord g b hf i
  unfold bivectorNormSq
  simp_rw [single_contraction_in_signed_basis g b hf F]
  change traceContraction R (fun a c => ∑ j : Fin 4, BelRobinson.weight j * F a (b j) * F c (b j)) = _
  rw [trace_contraction_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let Lj : TangentSpace I p →ₗ[ℝ] ℝ :=
    { toFun := fun a => F a (b j)
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  have hprod := trace_contraction_product b R Lj Lj
  have hcongr :
      traceContraction R (fun a c => BelRobinson.weight j * F a (b j) * F c (b j)) =
        BelRobinson.weight j * traceContraction R (fun a c => Lj a * Lj c) := by
    unfold traceContraction
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [Lj]
    ring
  rw [hcongr, hprod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hR i]
  dsimp [Lj]
  rw [map_smul, smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
theorem vec_decomp_signed_basis
    (g : LorentzianMetric I M) {p : M}
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hf : ∀ i j, g.form p (b i) (b j) = if i = j then BelRobinson.weight i else 0)
    (v : TangentSpace I p) :
    v = (-g.form p v (b 0)) • b 0 + g.form p v (b 1) • b 1 +
        g.form p v (b 2) • b 2 + g.form p v (b 3) • b 3 ∧
      g.form p v v =
        -(g.form p v (b 0)) ^ 2 + (g.form p v (b 1)) ^ 2 +
          (g.form p v (b 2)) ^ 2 + (g.form p v (b 3)) ^ 2 := by
  have hcoord (i : Fin 4) :
      g.form p v (b i) = BelRobinson.weight i * b.repr v i := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply,
      map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hf]
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hr0 : b.repr v 0 = -g.form p v (b 0) := by
    have := hcoord 0; norm_num [BelRobinson.weight] at this; linarith
  have hr1 : b.repr v 1 = g.form p v (b 1) := by
    have := hcoord 1; norm_num [BelRobinson.weight] at this; linarith
  have hr2 : b.repr v 2 = g.form p v (b 2) := by
    have := hcoord 2; norm_num [BelRobinson.weight] at this; linarith
  have hr3 : b.repr v 3 = g.form p v (b 3) := by
    have := hcoord 3; norm_num [BelRobinson.weight] at this; linarith
  have hv : v = (-g.form p v (b 0)) • b 0 + g.form p v (b 1) • b 1 +
      g.form p v (b 2) • b 2 + g.form p v (b 3) • b 3 := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [Fin.sum_univ_four, hr0, hr1, hr2, hr3, add_assoc]
  refine ⟨hv, ?_⟩
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hf]
  norm_num [BelRobinson.weight]
  ring

/-- Four-dimensional trace-freeness of the Maxwell stress tensor: `∑ᵢ εᵢ T[F](bᵢ, bᵢ) = 0`. -/
theorem maxwellStress_trace_signed_basis
    (g : LorentzianMetric I M) {p : M}
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hf : ∀ i j, g.form p (b i) (b j) = if i = j then BelRobinson.weight i else 0)
    (F : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :
    ∑ i : Fin 4, BelRobinson.weight i * maxwellStress g p F (b i) (b i) = 0 := by
  dsimp only [maxwellStress]
  simp_rw [single_contraction_in_signed_basis g b hf F,
    bivectorNormSq_in_signed_basis g b hf F, hf]
  simp only [Fin.sum_univ_four, BelRobinson.weight, ↓reduceIte, Fin.isValue]
  norm_num
  ring

/-- Exact algebraic commutator cancellation `T[F]((ι_K F)^♯, X) - F(J, X) = 0` where
`g(J, Y) = T[F](K, Y)`, valid for every skew bilinear form `F` in a signed orthonormal frame. -/
theorem maxwellStress_contraction_commutator_signed_basis
    (g : LorentzianMetric I M) {p : M}
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hf : ∀ i j, g.form p (b i) (b j) = if i = j then BelRobinson.weight i else 0)
    (F : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hF : ∀ u v, F u v = -F v u)
    (K X : TangentSpace I p) :
    maxwellStress g p F (∑ a : Fin 4, (BelRobinson.weight a * F K (b a)) • b a) X -
      ∑ a : Fin 4, BelRobinson.weight a * maxwellStress g p F K (b a) * F (b a) X = 0 := by
  obtain ⟨hX_eq, _⟩ := vec_decomp_signed_basis g b hf X
  obtain ⟨hK_eq, _⟩ := vec_decomp_signed_basis g b hf K
  dsimp only [maxwellStress]
  simp_rw [single_contraction_in_signed_basis g b hf F,
    bivectorNormSq_in_signed_basis g b hf F]
  have hpair_uX :
      g.form p (∑ a : Fin 4, (BelRobinson.weight a * F K (b a)) • b a) X = F K X := by
    conv_rhs => rw [hX_eq]
    simp only [Fin.sum_univ_four, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul, g.symmetric p (b _) X, BelRobinson.weight,
      ↓reduceIte, Fin.isValue, Fin.reduceEq]
    norm_num
    ring
  have hpair_Kb :
      ∑ a : Fin 4, BelRobinson.weight a * g.form p K (b a) * F (b a) X = F K X := by
    have hFKX : F K X = (-g.form p K (b 0)) * F (b 0) X + g.form p K (b 1) * F (b 1) X +
        g.form p K (b 2) * F (b 2) X + g.form p K (b 3) * F (b 3) X := by
      conv_lhs => rw [hK_eq]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [hFKX]
    simp only [Fin.sum_univ_four, BelRobinson.weight, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    norm_num
  rw [hpair_uX]
  have hF_u (j : Fin 4) :
      F (∑ a : Fin 4, (BelRobinson.weight a * F K (b a)) • b a) (b j) =
        ∑ a : Fin 4, BelRobinson.weight a * F K (b a) * F (b a) (b j) := by
    simp only [Fin.sum_univ_four, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul, mul_assoc]
  simp_rw [hF_u]
  let S : ℝ := ∑ i : Fin 4, ∑ j : Fin 4,
    BelRobinson.weight i * BelRobinson.weight j * F (b i) (b j) ^ 2
  change (∑ j : Fin 4, BelRobinson.weight j *
        (∑ a : Fin 4, BelRobinson.weight a * F K (b a) * F (b a) (b j)) * F X (b j) -
      1 / 4 * F K X * S) -
    ∑ a : Fin 4, BelRobinson.weight a *
      (∑ j : Fin 4, BelRobinson.weight j * F K (b j) * F (b a) (b j) -
        1 / 4 * g.form p K (b a) * S) * F (b a) X = 0
  have hsplit :
      (∑ j : Fin 4, BelRobinson.weight j *
          (∑ a : Fin 4, BelRobinson.weight a * F K (b a) * F (b a) (b j)) * F X (b j) -
        1 / 4 * F K X * S) -
      ∑ a : Fin 4, BelRobinson.weight a *
        (∑ j : Fin 4, BelRobinson.weight j * F K (b j) * F (b a) (b j) -
          1 / 4 * g.form p K (b a) * S) * F (b a) X =
      ((∑ j : Fin 4, ∑ a : Fin 4,
          BelRobinson.weight j * BelRobinson.weight a * F K (b a) * F (b a) (b j) * F X (b j)) -
        (∑ j : Fin 4, ∑ a : Fin 4,
          BelRobinson.weight j * BelRobinson.weight a * F K (b a) * F (b j) (b a) * F (b j) X)) -
      1 / 4 * S * (F K X - ∑ a : Fin 4, BelRobinson.weight a * g.form p K (b a) * F (b a) X) := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hsplit, hpair_Kb, sub_self, mul_zero, sub_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [hF (b j) X, hF (b j) (b a)]
  ring

private theorem maxwellStress_poynting_identity
    (g : LorentzianMetric I M) {p : M}
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    {N K : TangentSpace I p}
    (hb0 : b 0 = N)
    (hf : ∀ i j, g.form p (b i) (b j) = if i = j then BelRobinson.weight i else 0)
    (F : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hF : ∀ u v, F u v = -F v u) :
    -2 * g.form p K N * maxwellStress g p F N K =
      F K (b 1) ^ 2 + F K (b 2) ^ 2 + F K (b 3) ^ 2 -
        g.form p K K * (F (b 2) (b 3) ^ 2 + F (b 3) (b 1) ^ 2 + F (b 1) (b 2) ^ 2) +
        (g.form p K (b 1) * F (b 2) (b 3) + g.form p K (b 2) * F (b 3) (b 1) +
          g.form p K (b 3) * F (b 1) (b 2)) ^ 2 := by
  let k0 := g.form p K N
  let k1 := g.form p K (b 1)
  let k2 := g.form p K (b 2)
  let k3 := g.form p K (b 3)
  let B1 := F (b 2) (b 3)
  let B2 := F (b 3) (b 1)
  let B3 := F (b 1) (b 2)
  obtain ⟨hK_eq, hKK_eq⟩ := vec_decomp_signed_basis g b hf K
  have hdiag (i : Fin 4) : F (b i) (b i) = 0 := by linarith [hF (b i) (b i)]
  let E1 := F (b 0) (b 1)
  let E2 := F (b 0) (b 2)
  let E3 := F (b 0) (b 3)
  have h10 : F (b 1) (b 0) = -E1 := hF (b 1) (b 0)
  have h20 : F (b 2) (b 0) = -E2 := hF (b 2) (b 0)
  have h30 : F (b 3) (b 0) = -E3 := hF (b 3) (b 0)
  have h21 : F (b 2) (b 1) = -B3 := hF (b 2) (b 1)
  have h13 : F (b 1) (b 3) = -B2 := hF (b 1) (b 3)
  have h32 : F (b 3) (b 2) = -B1 := hF (b 3) (b 2)
  have hk0_b0 : g.form p K (b 0) = k0 := by rw [hb0]
  have hKb (j : Fin 4) :
      F K (b j) = -k0 * F (b 0) (b j) + k1 * F (b 1) (b j) +
        k2 * F (b 2) (b j) + k3 * F (b 3) (b j) := by
    conv_lhs => rw [hK_eq]
    rw [hk0_b0]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  have hKb0 : F K (b 0) = -(k1 * E1 + k2 * E2 + k3 * E3) := by
    rw [hKb 0, hdiag 0, h10, h20, h30]; ring
  have hKb1 : F K (b 1) = -(k0 * E1 + k2 * B3 - k3 * B2) := by
    rw [hKb 1, hdiag 1, h21]; dsimp [E1, B2]; ring
  have hKb2 : F K (b 2) = -(k0 * E2 + k3 * B1 - k1 * B3) := by
    rw [hKb 2, hdiag 2, h32]; dsimp [E2, B3]; ring
  have hKb3 : F K (b 3) = -(k0 * E3 + k1 * B2 - k2 * B1) := by
    rw [hKb 3, hdiag 3, h13]; dsimp [E3, B1]; ring
  have hNK_sym : g.form p N K = k0 := by rw [g.symmetric p N K]
  change -2 * k0 * maxwellStress g p F N K =
    F K (b 1) ^ 2 + F K (b 2) ^ 2 + F K (b 3) ^ 2 -
      g.form p K K * (B1 ^ 2 + B2 ^ 2 + B3 ^ 2) +
      (k1 * B1 + k2 * B2 + k3 * B3) ^ 2
  dsimp only [maxwellStress]
  rw [single_contraction_in_signed_basis g b hf F N K,
    bivectorNormSq_in_signed_basis g b hf F, hNK_sym, hKK_eq, hk0_b0]
  rw [← hb0]
  simp only [Fin.sum_univ_four, BelRobinson.weight, hdiag, h10, h20, h30, h21, h13, h32,
    hKb0, hKb1, hKb2, hKb3]
  dsimp [E1, E2, E3, B1, B2, B3, k1, k2, k3]
  norm_num
  ring

/-- **Maxwell stress causal non-positivity**: for `g(N, N) = -1`, `0 < g(K, N)`, and
`g(K, K) ≤ 0`, `T[F](N, K) ≤ 0`. -/
theorem maxwellStress_observer_nonpos
    (g : LorentzianMetric I M) (hdim : Module.finrank ℝ E = 4) {p : M}
    (F : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hF : ∀ u v, F u v = -F v u)
    {N K : TangentSpace I p}
    (hN : g.form p N N = -1)
    (hKN : 0 < g.form p K N)
    (hKK : g.form p K K ≤ 0) :
    maxwellStress g p F N K ≤ 0 := by
  obtain ⟨b, hb0, hf⟩ := observer_basis_signed g hdim hN
  have hid := maxwellStress_poynting_identity g b hb0 hf F hF (K := K)
  have hB_nonneg : 0 ≤ F (b 2) (b 3) ^ 2 + F (b 3) (b 1) ^ 2 + F (b 1) (b 2) ^ 2 := by positivity
  have hterm_nonneg : 0 ≤ -g.form p K K *
      (F (b 2) (b 3) ^ 2 + F (b 3) (b 1) ^ 2 + F (b 1) (b 2) ^ 2) :=
    mul_nonneg (neg_nonneg.mpr hKK) hB_nonneg
  have hrhs_nonneg : 0 ≤ -2 * g.form p K N * maxwellStress g p F N K := by
    rw [hid]
    nlinarith [sq_nonneg (F K (b 1)), sq_nonneg (F K (b 2)), sq_nonneg (F K (b 3)),
      sq_nonneg (g.form p K (b 1) * F (b 2) (b 3) + g.form p K (b 2) * F (b 3) (b 1) +
        g.form p K (b 3) * F (b 1) (b 2))]
  nlinarith

/-- **Null-or-timelike contraction vanishing**: if `T[F](N, K) = 0` under `g(N, N) = -1`,
`0 < g(K, N)`, and `g(K, K) ≤ 0`, then `F K = 0` (`ι_K F = 0`). -/
theorem bivector_apply_eq_zero_of_maxwellStress_eq_zero
    (g : LorentzianMetric I M) (hdim : Module.finrank ℝ E = 4) {p : M}
    (F : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hF : ∀ u v, F u v = -F v u)
    {N K : TangentSpace I p}
    (hN : g.form p N N = -1)
    (hKN : 0 < g.form p K N)
    (hKK : g.form p K K ≤ 0)
    (hzero : maxwellStress g p F N K = 0) :
    F K = 0 := by
  obtain ⟨b, hb0, hf0⟩ := observer_basis_signed g hdim hN
  have hf (i j : Fin 4) : g.form p (b i) (b j) = if i = j then BelRobinson.weight i else 0 :=
    hf0 i j
  have hid := maxwellStress_poynting_identity g b hb0 hf F hF (K := K)
  rw [hzero, mul_zero] at hid
  have hB_nonneg : 0 ≤ F (b 2) (b 3) ^ 2 + F (b 3) (b 1) ^ 2 + F (b 1) (b 2) ^ 2 := by positivity
  have hterm_nonneg : 0 ≤ -g.form p K K *
      (F (b 2) (b 3) ^ 2 + F (b 3) (b 1) ^ 2 + F (b 1) (b 2) ^ 2) :=
    mul_nonneg (neg_nonneg.mpr hKK) hB_nonneg
  have hw1 : F K (b 1) = 0 := by
    nlinarith [sq_nonneg (F K (b 1)), sq_nonneg (F K (b 2)), sq_nonneg (F K (b 3)),
      sq_nonneg (g.form p K (b 1) * F (b 2) (b 3) + g.form p K (b 2) * F (b 3) (b 1) +
        g.form p K (b 3) * F (b 1) (b 2))]
  have hw2 : F K (b 2) = 0 := by
    nlinarith [sq_nonneg (F K (b 1)), sq_nonneg (F K (b 2)), sq_nonneg (F K (b 3)),
      sq_nonneg (g.form p K (b 1) * F (b 2) (b 3) + g.form p K (b 2) * F (b 3) (b 1) +
        g.form p K (b 3) * F (b 1) (b 2))]
  have hw3 : F K (b 3) = 0 := by
    nlinarith [sq_nonneg (F K (b 1)), sq_nonneg (F K (b 2)), sq_nonneg (F K (b 3)),
      sq_nonneg (g.form p K (b 1) * F (b 2) (b 3) + g.form p K (b 2) * F (b 3) (b 1) +
        g.form p K (b 3) * F (b 1) (b 2))]
  have hw0 : F K (b 0) = 0 := by
    obtain ⟨hK_eq, _⟩ := vec_decomp_signed_basis g b hf K
    have hKK_F : F K K = 0 := by linarith [hF K K]
    have hKK_F' : F K ((-g.form p K (b 0)) • b 0 + g.form p K (b 1) • b 1 +
        g.form p K (b 2) • b 2 + g.form p K (b 3) • b 3) = 0 := by rwa [← hK_eq]
    simp only [map_add, map_smul, hw1, hw2, hw3, smul_zero, add_zero] at hKK_F'
    rw [hb0] at hKK_F' ⊢
    have hmul : g.form p K N * F K N = 0 := by
      have : -(g.form p K N * F K N) = 0 := by simpa [smul_eq_mul] using hKK_F'
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hKN.ne'
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨hv, _⟩ := vec_decomp_signed_basis g b hf v
  change (F K) v = 0
  rw [hv]
  simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
    hw0, hw1, hw2, hw3, smul_zero, add_zero]

/-- **Strictly timelike full bivector vanishing**: if `T[F](N, K) = 0` with `g(N, N) = -1`,
`0 < g(K, N)`, and `g(K, K) < 0`, then `F = 0`. -/
theorem bivector_eq_zero_of_maxwellStress_eq_zero_of_timelike
    (g : LorentzianMetric I M) (hdim : Module.finrank ℝ E = 4) {p : M}
    (F : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hF : ∀ u v, F u v = -F v u)
    {N K : TangentSpace I p}
    (hN : g.form p N N = -1)
    (hKN : 0 < g.form p K N)
    (hKK : g.form p K K < 0)
    (hzero : maxwellStress g p F N K = 0) :
    F = 0 := by
  obtain ⟨b, hb0, hf0⟩ := observer_basis_signed g hdim hN
  have hf (i j : Fin 4) : g.form p (b i) (b j) = if i = j then BelRobinson.weight i else 0 :=
    hf0 i j
  have hid := maxwellStress_poynting_identity g b hb0 hf F hF (K := K)
  rw [hzero, mul_zero] at hid
  have hwK := bivector_apply_eq_zero_of_maxwellStress_eq_zero g hdim F hF hN hKN hKK.le hzero
  have hwK_apply (v : TangentSpace I p) : F K v = 0 := by rw [hwK]; rfl
  rw [hwK_apply (b 1), hwK_apply (b 2), hwK_apply (b 3)] at hid
  have hBsum : F (b 2) (b 3) ^ 2 + F (b 3) (b 1) ^ 2 + F (b 1) (b 2) ^ 2 = 0 := by
    have hpos : 0 < -g.form p K K := neg_pos.mpr hKK
    have hnonneg : 0 ≤ F (b 2) (b 3) ^ 2 + F (b 3) (b 1) ^ 2 + F (b 1) (b 2) ^ 2 := by positivity
    nlinarith [sq_nonneg (g.form p K (b 1) * F (b 2) (b 3) + g.form p K (b 2) * F (b 3) (b 1) +
      g.form p K (b 3) * F (b 1) (b 2))]
  have hB1 : F (b 2) (b 3) = 0 := by
    nlinarith [sq_nonneg (F (b 2) (b 3)), sq_nonneg (F (b 3) (b 1)), sq_nonneg (F (b 1) (b 2))]
  have hB2 : F (b 3) (b 1) = 0 := by
    nlinarith [sq_nonneg (F (b 2) (b 3)), sq_nonneg (F (b 3) (b 1)), sq_nonneg (F (b 1) (b 2))]
  have hB3 : F (b 1) (b 2) = 0 := by
    nlinarith [sq_nonneg (F (b 2) (b 3)), sq_nonneg (F (b 3) (b 1)), sq_nonneg (F (b 1) (b 2))]
  have hdiag (i : Fin 4) : F (b i) (b i) = 0 := by linarith [hF (b i) (b i)]
  have h21 : F (b 2) (b 1) = 0 := by linarith [hF (b 2) (b 1), hB3]
  have h13 : F (b 1) (b 3) = 0 := by linarith [hF (b 1) (b 3), hB2]
  have h32 : F (b 3) (b 2) = 0 := by linarith [hF (b 3) (b 2), hB1]
  obtain ⟨hK_eq, _⟩ := vec_decomp_signed_basis g b hf K
  have hE1 : F (b 0) (b 1) = 0 := by
    have h0 := hwK_apply (b 1)
    rw [hK_eq] at h0
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hdiag 1, h21, hB2, mul_zero, add_zero] at h0
    rw [hb0] at h0 ⊢
    have hmul : g.form p K N * F N (b 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hKN.ne'
  have hE2 : F (b 0) (b 2) = 0 := by
    have h0 := hwK_apply (b 2)
    rw [hK_eq] at h0
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hB3, hdiag 2, h32, mul_zero, add_zero] at h0
    rw [hb0] at h0 ⊢
    have hmul : g.form p K N * F N (b 2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hKN.ne'
  have hE3 : F (b 0) (b 3) = 0 := by
    have h0 := hwK_apply (b 3)
    rw [hK_eq] at h0
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      h13, hB1, hdiag 3, mul_zero, add_zero] at h0
    rw [hb0] at h0 ⊢
    have hmul : g.form p K N * F N (b 3) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hKN.ne'
  have h10 : F (b 1) (b 0) = 0 := by linarith [hF (b 1) (b 0), hE1]
  have h20 : F (b 2) (b 0) = 0 := by linarith [hF (b 2) (b 0), hE2]
  have h30 : F (b 3) (b 0) = 0 := by linarith [hF (b 3) (b 0), hE3]
  have hrow0 (v : TangentSpace I p) : F (b 0) v = 0 := by
    obtain ⟨hv, _⟩ := vec_decomp_signed_basis g b hf v
    rw [hv]
    simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      hdiag 0, hE1, hE2, hE3, smul_zero, add_zero]
  have hrow1 (v : TangentSpace I p) : F (b 1) v = 0 := by
    obtain ⟨hv, _⟩ := vec_decomp_signed_basis g b hf v
    rw [hv]
    simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      h10, hdiag 1, hB3, h13, smul_zero, add_zero]
  have hrow2 (v : TangentSpace I p) : F (b 2) v = 0 := by
    obtain ⟨hv, _⟩ := vec_decomp_signed_basis g b hf v
    rw [hv]
    simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      h20, h21, hdiag 2, hB1, smul_zero, add_zero]
  have hrow3 (v : TangentSpace I p) : F (b 3) v = 0 := by
    obtain ⟨hv, _⟩ := vec_decomp_signed_basis g b hf v
    rw [hv]
    simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      h30, hB2, h32, hdiag 3, smul_zero, add_zero]
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change F u v = 0
  obtain ⟨hu, _⟩ := vec_decomp_signed_basis g b hf u
  rw [hu]
  simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
    add_apply, smul_apply, hrow0 v, hrow1 v, hrow2 v, hrow3 v, smul_zero, add_zero]

private theorem exists_adapted_boundary_basis
    (g : LorentzianMetric I M) (hdim : Module.finrank ℝ E = 4) {p : M}
    {N e₁ : TangentSpace I p}
    (hN : g.form p N N = -1)
    (he₁ : g.form p e₁ e₁ = 1)
    (hNe₁ : g.form p N e₁ = 0) :
    ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace I p),
      b 0 = N ∧ b 1 = e₁ ∧
      ∀ i j, g.form p (b i) (b j) = if i = j then BelRobinson.weight i else 0 := by
  classical
  obtain ⟨b₀, hb₀, hf₀⟩ := observer_basis_signed g hdim hN
  let V := TangentSpace I p
  let innerPos : V → V → ℝ := fun u v =>
    g.form p u v + 2 * (g.form p N u * g.form p N v)
  let C : InnerProductSpace.Core ℝ V :=
    { inner := innerPos
      conj_inner_symm := fun u v => by simp [innerPos, g.symmetric p v u, mul_comm]
      re_inner_nonneg := fun v => by
        obtain ⟨_, hvv⟩ := vec_decomp_signed_basis g b₀ hf₀ v
        change 0 ≤ g.form p v v + 2 * (g.form p N v * g.form p N v)
        have hNv : g.form p N v = g.form p v (b₀ 0) := by rw [hb₀, g.symmetric p N v]
        rw [hvv, hNv]
        nlinarith [sq_nonneg (g.form p v (b₀ 0)), sq_nonneg (g.form p v (b₀ 1)),
          sq_nonneg (g.form p v (b₀ 2)), sq_nonneg (g.form p v (b₀ 3))]
      add_left := fun u v w => by simp [innerPos]; ring
      smul_left := fun u v c => by simp [innerPos, smul_eq_mul]; ring
      definite := fun v hv => by
        obtain ⟨hv_eq, hvv⟩ := vec_decomp_signed_basis g b₀ hf₀ v
        change g.form p v v + 2 * (g.form p N v * g.form p N v) = 0 at hv
        have hNv : g.form p N v = g.form p v (b₀ 0) := by rw [hb₀, g.symmetric p N v]
        rw [hvv, hNv] at hv
        have c0 : g.form p v (b₀ 0) = 0 := by
          nlinarith [sq_nonneg (g.form p v (b₀ 0)), sq_nonneg (g.form p v (b₀ 1)),
            sq_nonneg (g.form p v (b₀ 2)), sq_nonneg (g.form p v (b₀ 3))]
        have c1 : g.form p v (b₀ 1) = 0 := by
          nlinarith [sq_nonneg (g.form p v (b₀ 0)), sq_nonneg (g.form p v (b₀ 1)),
            sq_nonneg (g.form p v (b₀ 2)), sq_nonneg (g.form p v (b₀ 3))]
        have c2 : g.form p v (b₀ 2) = 0 := by
          nlinarith [sq_nonneg (g.form p v (b₀ 0)), sq_nonneg (g.form p v (b₀ 1)),
            sq_nonneg (g.form p v (b₀ 2)), sq_nonneg (g.form p v (b₀ 3))]
        have c3 : g.form p v (b₀ 3) = 0 := by
          nlinarith [sq_nonneg (g.form p v (b₀ 0)), sq_nonneg (g.form p v (b₀ 1)),
            sq_nonneg (g.form p v (b₀ 2)), sq_nonneg (g.form p v (b₀ 3))]
        rw [hv_eq, c0, c1, c2, c3]; simp }
  let _ : InnerProductSpace.Core ℝ V := C
  let _ : NormedAddCommGroup V := C.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  let s : Set (Fin 4) := {0, 1}
  let v : Fin 4 → V := ![N, e₁, 0, 0]
  have hs : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    change innerPos (v i) (v j) = if (⟨i, hi⟩ : s) = ⟨j, hj⟩ then 1 else 0
    have hi' : i = 0 ∨ i = 1 := by simpa [s] using hi
    have hj' : j = 0 ∨ j = 1 := by simpa [s] using hj
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · dsimp [v, innerPos]; norm_num [hN]
    · dsimp [v, innerPos]; simp [hN, hNe₁]
    · dsimp [v, innerPos]; rw [g.symmetric p e₁ N]; simp [hN, hNe₁]
    · dsimp [v, innerPos]; simp [he₁, hNe₁]
  have hd : Module.finrank ℝ V = Fintype.card (Fin 4) := by
    let e : E ≃ₗ[ℝ] V :=
      { toFun := fun u => u
        invFun := fun u => u
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [← e.finrank_eq, Fintype.card_fin]
    exact hdim
  obtain ⟨B, hB⟩ := hs.exists_orthonormalBasis_extension_of_card_eq hd
  let b1 : Module.Basis (Fin 4) ℝ V := B.toBasis
  have hb_coe (i : Fin 4) : (B i : V) = b1 i := rfl
  have hB0 : b1 0 = N := by rw [← hb_coe]; exact hB 0 (by simp [s])
  have hB1 : b1 1 = e₁ := by rw [← hb_coe]; exact hB 1 (by simp [s])
  have horth (i j : Fin 4) : innerPos (b1 i) (b1 j) = if i = j then 1 else 0 :=
    (orthonormal_iff_ite.mp B.orthonormal) i j
  have hNb (j : Fin 4) : g.form p N (b1 j) = if j = 0 then -1 else 0 := by
    have he := horth 0 j
    rw [hB0] at he
    dsimp [innerPos] at he
    rw [hN] at he
    by_cases hj : j = 0
    · subst j; rw [hB0]; simp [hN]
    · simp only [Ne.symm hj, ↓reduceIte, hj] at he ⊢; linarith
  refine ⟨b1, hB0, hB1, ?_⟩
  intro i j
  by_cases hi : i = 0
  · subst i
    rw [hB0]
    by_cases hj : j = 0
    · subst j; rw [hB0]; simp [hN, BelRobinson.weight]
    · simpa [hj, Ne.symm hj, BelRobinson.weight] using hNb j
  · by_cases hj : j = 0
    · subst j
      rw [hB0, g.symmetric p (b1 i) N]
      simpa [hi, BelRobinson.weight] using hNb i
    · have he := horth i j
      dsimp [innerPos] at he
      rw [hNb i, hNb j] at he
      simpa [hi, hj, BelRobinson.weight] using he

/-- **Boundary normal flux vanishing**: if `g(N, N) = -1`, `g(e₁, e₁) = 1`, `g(N, e₁) = 0`, and
both `g(K, ·)` and `F(K, ·)` vanish on `{N, e₁}⊥`, then
`-g(K, N) T[F](K, e₁) + g(K, e₁) T[F](N, K) = 0`. -/
theorem transgression_normal_pairing_eq_zero
    (g : LorentzianMetric I M) (hdim : Module.finrank ℝ E = 4) {p : M}
    (F : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hF : ∀ u v, F u v = -F v u)
    {N e₁ K : TangentSpace I p}
    (hN : g.form p N N = -1)
    (he₁ : g.form p e₁ e₁ = 1)
    (hNe₁ : g.form p N e₁ = 0)
    (hK_orth : ∀ w : TangentSpace I p,
      g.form p N w = 0 → g.form p e₁ w = 0 → g.form p K w = 0)
    (hFK_orth : ∀ w : TangentSpace I p,
      g.form p N w = 0 → g.form p e₁ w = 0 → F K w = 0) :
    -g.form p K N * maxwellStress g p F K e₁ +
      g.form p K e₁ * maxwellStress g p F N K = 0 := by
  obtain ⟨b, hb0, hb1, hf⟩ := exists_adapted_boundary_basis g hdim hN he₁ hNe₁
  obtain ⟨hK_eq, _⟩ := vec_decomp_signed_basis g b hf K
  have hb2N : g.form p N (b 2) = 0 := by rw [← hb0, hf 0 2]; simp
  have hb2e : g.form p e₁ (b 2) = 0 := by rw [← hb1, hf 1 2]; simp
  have hb3N : g.form p N (b 3) = 0 := by rw [← hb0, hf 0 3]; simp
  have hb3e : g.form p e₁ (b 3) = 0 := by rw [← hb1, hf 1 3]; simp
  have hk2 : g.form p K (b 2) = 0 := hK_orth (b 2) hb2N hb2e
  have hk3 : g.form p K (b 3) = 0 := hK_orth (b 3) hb3N hb3e
  have hw2 : F K (b 2) = 0 := hFK_orth (b 2) hb2N hb2e
  have hw3 : F K (b 3) = 0 := hFK_orth (b 3) hb3N hb3e
  let k0 := g.form p K N
  let k1 := g.form p K e₁
  have hk0_b : g.form p K (b 0) = k0 := by rw [hb0]
  have hk1_b : g.form p K (b 1) = k1 := by rw [hb1]
  have hK_two : K = (-k0) • b 0 + k1 • b 1 := by
    rw [hK_eq, hk0_b, hk1_b, hk2, hk3]; simp
  have hdiag (i : Fin 4) : F (b i) (b i) = 0 := by linarith [hF (b i) (b i)]
  let E1 := F (b 0) (b 1)
  let E2 := F (b 0) (b 2)
  let E3 := F (b 0) (b 3)
  let B1 := F (b 2) (b 3)
  let B2 := F (b 3) (b 1)
  let B3 := F (b 1) (b 2)
  have h10 : F (b 1) (b 0) = -E1 := hF (b 1) (b 0)
  have h20 : F (b 2) (b 0) = -E2 := hF (b 2) (b 0)
  have h30 : F (b 3) (b 0) = -E3 := hF (b 3) (b 0)
  have h21 : F (b 2) (b 1) = -B3 := hF (b 2) (b 1)
  have h13 : F (b 1) (b 3) = -B2 := hF (b 1) (b 3)
  have h32 : F (b 3) (b 2) = -B1 := hF (b 3) (b 2)
  have hKb0 : F K (b 0) = -k1 * E1 := by
    rw [hK_two]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hdiag 0, h10]
    ring
  have hKb1 : F K (b 1) = -k0 * E1 := by
    rw [hK_two]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hdiag 1]
    dsimp [E1]
    ring
  have hNK : g.form p N K = k0 := by rw [g.symmetric p N K]
  change -k0 * maxwellStress g p F K e₁ + k1 * maxwellStress g p F N K = 0
  dsimp only [maxwellStress]
  rw [single_contraction_in_signed_basis g b hf F K e₁,
    single_contraction_in_signed_basis g b hf F N K,
    bivectorNormSq_in_signed_basis g b hf F, hNK]
  change -k0 * ((∑ i : Fin 4, BelRobinson.weight i * F K (b i) * F e₁ (b i)) -
      1 / 4 * k1 * ∑ i : Fin 4, ∑ j : Fin 4,
        BelRobinson.weight i * BelRobinson.weight j * F (b i) (b j) ^ 2) +
    k1 * ((∑ i : Fin 4, BelRobinson.weight i * F N (b i) * F K (b i)) -
      1 / 4 * k0 * ∑ i : Fin 4, ∑ j : Fin 4,
        BelRobinson.weight i * BelRobinson.weight j * F (b i) (b j) ^ 2) = 0
  rw [← hb0, ← hb1]
  simp only [Fin.sum_univ_four, BelRobinson.weight, hdiag, h10, h20, h30, h21, h13, h32,
    hKb0, hKb1, hw2, hw3]
  dsimp [E1, E2, E3, B1, B2, B3]
  norm_num
  ring

/-- **Four-dimensional Weyl observer annihilation**: if `W` satisfies `IsWeylAt g W` in dimension
`4` and `W(u, v, w, K) = 0` for a strictly timelike vector `K` (`g(K, K) < 0`), then `W = 0`. -/
theorem weyl_eq_zero_of_timelike_observer_annihilated
    (g : LorentzianMetric I M) (hdim : Module.finrank ℝ E = 4) {p : M}
    (W : CovariantFour (TangentSpace I p))
    (hW : IsWeylAt g (x := p) W)
    {K : TangentSpace I p}
    (hKK : g.form p K K < 0)
    (hWK : ∀ u v w : TangentSpace I p, W.eval u v w K = 0) :
    W = 0 := by
  let s : ℝ := Real.sqrt (-g.form p K K)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hKK)
  have hs_sq : s ^ 2 = -g.form p K K := Real.sq_sqrt (neg_nonneg.mpr hKK.le)
  let t : TangentSpace I p := s⁻¹ • K
  have ht : g.form p t t = -1 := by
    dsimp [t]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have : s⁻¹ * (s⁻¹ * g.form p K K) = -(s ^ 2)⁻¹ * (-g.form p K K) := by ring
    rw [this, ← hs_sq]
    field_simp [hs_ne]
  have hWt (u v w : TangentSpace I p) : W.eval u v w t = 0 := by
    have hsm := TensorEvaluation.eval_smul W u v w K 1 1 1 s⁻¹
    simp only [one_smul, one_mul] at hsm
    change W.eval u v w (s⁻¹ • K) = 0
    rw [hsm, hWK u v w, mul_zero]
  obtain ⟨b, hb0, hf⟩ := observer_basis_signed g hdim ht
  let C (i j k l : Fin 4) : ℝ := W.eval (b i) (b j) (b k) (b l)
  have hL (i j k l : Fin 4) : C i j k l = -C j i k l :=
    hW.alternating_first (b i) (b j) (b k) (b l)
  have hEx (i j k l : Fin 4) : C i j k l = C k l i j :=
    hW.exchange_pairs (b i) (b j) (b k) (b l)
  have hR (i j k l : Fin 4) : C i j k l = -C i j l k := by
    calc
      C i j k l = C k l i j := hEx i j k l
      _ = -C l k i j := hL k l i j
      _ = -C i j l k := congrArg Neg.neg (hEx l k i j)
  have hC_last0 (i j k : Fin 4) : C i j k 0 = 0 := by
    dsimp [C]; rw [hb0]; exact hWt (b i) (b j) (b k)
  have hC_third0 (i j l : Fin 4) : C i j 0 l = 0 := by
    rw [hR i j 0 l, hC_last0 i j l, neg_zero]
  have hC_second0 (i k l : Fin 4) : C i 0 k l = 0 := by
    rw [hEx i 0 k l, hC_last0 k l i]
  have hC_first0 (j k l : Fin 4) : C 0 j k l = 0 := by
    rw [hL 0 j k l, hC_second0 j k l, neg_zero]
  have htrace (j l : Fin 4) : -C 0 j 0 l + C 1 j 1 l + C 2 j 2 l + C 3 j 3 l = 0 := by
    let R : Module.Dual ℝ (TangentSpace I p) →ₗ[ℝ] TangentSpace I p :=
      (g.toPseudoRiemannianMetric.musical p).symm.toLinearMap
    have hRcoord (i : Fin 4) : R (b.coord i) = BelRobinson.weight i • b i :=
      BelRobinson.metric_raise_coord g b hf i
    have h0 := hW.trace_free (b j) (b l)
    let B : TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] ℝ :=
      { toFun := fun u =>
          { toFun := fun v => W.eval u (b j) v (b l)
            map_add' := fun v₁ v₂ => by
              have h := map_add (W.toLinearMap ![u, b j, 0, b l] 2) v₁ v₂
              simpa only [CovariantFour.eval_slot2] using h
            map_smul' := fun c v => by
              have h := map_smul (W.toLinearMap ![u, b j, 0, b l] 2) c v
              simpa only [CovariantFour.eval_slot2, smul_eq_mul, RingHom.id_apply] using h }
        map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
          have h := map_add (W.toLinearMap ![0, b j, v, b l] 0) u₁ u₂
          simpa only [CovariantFour.eval_slot0, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.add_apply] using h
        map_smul' := fun c u => LinearMap.ext fun v => by
          have h := map_smul (W.toLinearMap ![0, b j, v, b l] 0) c u
          simpa only [CovariantFour.eval_slot0, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] using h }
    have htrB := trace_contraction_in_basis b R B
    change traceContraction R (fun u v => B u v) = 0 at h0
    rw [htrB] at h0
    have hterm (m : Fin 4) : B (b m) (R (b.coord m)) = BelRobinson.weight m * C m j m l := by
      rw [hRcoord m, map_smul]; dsimp [B, C]
    simp_rw [hterm, Fin.sum_univ_four, BelRobinson.weight] at h0
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at h0
    linarith
  have hdiagL (i k l : Fin 4) : C i i k l = 0 := by linarith [hL i i k l]
  have hdiagR (i j k : Fin 4) : C i j k k = 0 := by linarith [hR i j k k]
  have h1213 : C 1 2 1 3 = 0 := by
    have := htrace 2 3; simp [hC_first0, hdiagL, hdiagR] at this; exact this
  have h2123 : C 2 1 2 3 = 0 := by
    have := htrace 1 3; simp [hC_first0, hdiagL, hdiagR] at this; exact this
  have h3132 : C 3 1 3 2 = 0 := by
    have := htrace 1 2; simp [hC_first0, hdiagL, hdiagR] at this; exact this
  have hsym12 : C 2 1 2 1 = C 1 2 1 2 := by
    calc C 2 1 2 1 = -C 1 2 2 1 := hL 2 1 2 1
      _ = -(-C 1 2 1 2) := congrArg Neg.neg (hR 1 2 2 1)
      _ = C 1 2 1 2 := neg_neg _
  have hsym13 : C 3 1 3 1 = C 1 3 1 3 := by
    calc C 3 1 3 1 = -C 1 3 3 1 := hL 3 1 3 1
      _ = -(-C 1 3 1 3) := congrArg Neg.neg (hR 1 3 3 1)
      _ = C 1 3 1 3 := neg_neg _
  have hsym23 : C 3 2 3 2 = C 2 3 2 3 := by
    calc C 3 2 3 2 = -C 2 3 3 2 := hL 3 2 3 2
      _ = -(-C 2 3 2 3) := congrArg Neg.neg (hR 2 3 3 2)
      _ = C 2 3 2 3 := neg_neg _
  have ht11 : C 1 2 1 2 + C 1 3 1 3 = 0 := by
    have := htrace 1 1; rw [hC_first0, hdiagL, hsym12, hsym13] at this; linarith
  have ht22 : C 1 2 1 2 + C 2 3 2 3 = 0 := by
    have := htrace 2 2; rw [hC_first0, hdiagL, hsym23] at this; linarith
  have ht33 : C 1 3 1 3 + C 2 3 2 3 = 0 := by
    have := htrace 3 3; rw [hC_first0, hdiagL] at this; linarith
  have h1212 : C 1 2 1 2 = 0 := by linarith
  have h1313 : C 1 3 1 3 = 0 := by linarith
  have h2323 : C 2 3 2 3 = 0 := by linarith
  have hC_all (i j k l : Fin 4) : C i j k l = 0 := by
    suffices hF : ∀ (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ a b1 c d, F a b1 c d = -F b1 a c d) →
        (∀ a b1 c d, F a b1 c d = F c d a b1) →
        (∀ a b1 c d, F a b1 c d = -F a b1 d c) →
        (∀ a b1 c, F a b1 c 0 = 0) →
        (∀ a b1 d, F a b1 0 d = 0) →
        (∀ a c d, F a 0 c d = 0) →
        (∀ b1 c d, F 0 b1 c d = 0) →
        (∀ a c d, F a a c d = 0) →
        (∀ a b1 c, F a b1 c c = 0) →
        F 1 2 1 2 = 0 → F 1 3 1 3 = 0 → F 2 3 2 3 = 0 →
        F 1 2 1 3 = 0 → F 2 1 2 3 = 0 → F 3 1 3 2 = 0 →
        F i j k l = 0 by
      exact hF C hL hEx hR hC_last0 hC_third0 hC_second0 hC_first0 hdiagL hdiagR
        h1212 h1313 h2323 h1213 h2123 h3132
    clear! E H M
    intro F fL fEx fR f0a f0b f0c f0d fdL fdR z12 z13 z23 o1213 o2123 o3132
    have r12 (c d : Fin 4) : F 1 2 c d = 0 := by
      fin_cases c <;> fin_cases d <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      all_goals try exact f0b _ _ _
      all_goals try exact f0a _ _ _
      all_goals try exact fdR _ _ _
      · exact z12
      · exact o1213
      · rw [fR 1 2 2 1, z12, neg_zero]
      · linarith [fL 1 2 2 3, o2123]
      · rw [fR 1 2 3 1, o1213, neg_zero]
      · linarith [fL 1 2 3 2, fR 2 1 3 2, o2123]
    have r13 (c d : Fin 4) : F 1 3 c d = 0 := by
      fin_cases c <;> fin_cases d <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      all_goals try exact f0b _ _ _
      all_goals try exact f0a _ _ _
      all_goals try exact fdR _ _ _
      · rw [fEx 1 3 1 2]; exact o1213
      · exact z13
      · rw [fR 1 3 2 1, fEx 1 3 1 2, o1213, neg_zero]
      · linarith [fL 1 3 2 3, fR 3 1 2 3, o3132]
      · rw [fR 1 3 3 1, z13, neg_zero]
      · linarith [fL 1 3 3 2, o3132]
    have r23 (c d : Fin 4) : F 2 3 c d = 0 := by
      fin_cases c <;> fin_cases d <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      all_goals try exact f0b _ _ _
      all_goals try exact f0a _ _ _
      all_goals try exact fdR _ _ _
      · rw [fEx 2 3 1 2]; exact r12 2 3
      · rw [fEx 2 3 1 3]; exact r13 2 3
      · rw [fR 2 3 2 1, fEx 2 3 1 2, r12 2 3, neg_zero]
      · exact z23
      · rw [fR 2 3 3 1, fEx 2 3 1 3, r13 2 3, neg_zero]
      · rw [fR 2 3 3 2, z23, neg_zero]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals try exact f0d _ _ _
    all_goals try exact f0c _ _ _
    all_goals try exact fdL _ _ _
    · exact r12 k l
    · exact r13 k l
    · rw [fL 2 1 k l, r12 k l, neg_zero]
    · exact r23 k l
    · rw [fL 3 1 k l, r13 k l, neg_zero]
    · rw [fL 3 2 k l, r23 k l, neg_zero]
  apply Module.Basis.ext_multilinear (fun _ : Fin 4 => b)
  intro v
  change W (fun m => b (v m)) = 0
  have hv : (![b (v 0), b (v 1), b (v 2), b (v 3)] : Fin 4 → TangentSpace I p) =
      fun m => b (v m) := by
    funext m; fin_cases m <;> rfl
  simpa only [C, CovariantFour.eval, hv] using hC_all (v 0) (v 1) (v 2) (v 3)

end MaxwellAndWeyl

/-- **Spacelike Maxwell Cauchy first-jet vanishing**: in a 4D signed orthonormal basis
`(b₀, b₁, b₂, b₃)` with `g(b₀, b₀) = -1`, if `dF c a b` (`(∇_{b_c} F)(b_a, b_b)`) is skew-symmetric
in `(a, b)`, closed (`dF c a b + dF a b c + dF b c a = 0`), divergence-free
(`-dF 0 0 b + dF 1 1 b + dF 2 2 b + dF 3 3 b = 0`), and vanishes along all three spatial directions
`c ∈ {1, 2, 3}`, then `dF c a b = 0` for all `c, a, b : Fin 4`. -/
theorem covDeriv_bivector_zero_of_spatial_zero
    (dF : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hskew : ∀ c a b, dF c a b = -dF c b a)
    (hclosed : ∀ c a b, dF c a b + dF a b c + dF b c a = 0)
    (hdiv : ∀ b, -dF 0 0 b + dF 1 1 b + dF 2 2 b + dF 3 3 b = 0)
    (hspatial : ∀ (i : Fin 3) (a b : Fin 4), dF i.succ a b = 0) :
    ∀ c a b : Fin 4, dF c a b = 0 := by
  have h1 : ∀ a b, dF 1 a b = 0 := hspatial 0
  have h2 : ∀ a b, dF 2 a b = 0 := hspatial 1
  have h3 : ∀ a b, dF 3 a b = 0 := hspatial 2
  have h00b (b : Fin 4) : dF 0 0 b = 0 := by
    have hd := hdiv b
    rw [h1 1 b, h2 2 b, h3 3 b] at hd
    linarith
  have h0a0 (a : Fin 4) : dF 0 a 0 = 0 := by
    rw [hskew 0 a 0, h00b a, neg_zero]
  intro c a b
  fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals try exact h00b _
    all_goals try exact h0a0 _
    · linarith [hskew 0 1 1]
    · linarith [hclosed 0 1 2, h1 2 0, h2 0 1]
    · linarith [hclosed 0 1 3, h1 3 0, h3 0 1]
    · linarith [hclosed 0 2 1, h2 1 0, h1 0 2]
    · linarith [hskew 0 2 2]
    · linarith [hclosed 0 2 3, h2 3 0, h3 0 2]
    · linarith [hclosed 0 3 1, h3 1 0, h1 0 3]
    · linarith [hclosed 0 3 2, h3 2 0, h2 0 3]
    · linarith [hskew 0 3 3]
  · exact h1 a b
  · exact h2 a b
  · exact h3 a b

end TruthMines.Results.UntwistedSelfSimilarFillIn
end
