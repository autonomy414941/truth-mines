import TruthMines.YauMinimalHypersurfaceEigenvalue.MinimalHypersurfaceCalculus
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Self-Contained 1D Cauchy-Riemann Integration and Parametric `SurfaceIntegralFunctional` Calculus

Provides a pure-kernel (zero-`MeasureTheory`) one-dimensional dyadic midpoint Cauchy-Riemann
integral `cInt a b f` on closed intervals `[a, b]`, parametric continuity and differentiation
under the integral sign (`SurfaceIntegralFunctional.continuous_param`,
`SurfaceIntegralFunctional.hasDerivAt_param`) for arbitrary `SurfaceIntegralFunctional Sigma` on
compact spaces `Sigma`, and chain-rule helpers for `HasContPartialsOn` used to construct the
general Riemannian surface measure on `EmbeddedMinimalSphereHypersurface m`.
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-- Pointwise `Continuous` combinators avoiding Pi-algebra instance search. -/
lemma cont_const {X : Type*} [TopologicalSpace X] (c : ℝ) :
    Continuous (fun _ : X => c) := continuous_const

lemma cont_add {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => f p + g p) := hf.add hg

lemma cont_sub {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => f p - g p) := hf.sub hg

lemma cont_mul {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => f p * g p) := hf.mul hg

lemma cont_const_mul {X : Type*} [TopologicalSpace X] (c : ℝ) {f : X → ℝ}
    (hf : Continuous f) :
    Continuous (fun p => c * f p) := continuous_const.mul hf

lemma cont_sq {X : Type*} [TopologicalSpace X] {g : X → ℝ}
    (hg : Continuous g) :
    Continuous (fun p => (g p) ^ 2) := hg.pow 2

/-! ## Section 1: One-Dimensional Dyadic Midpoint Cauchy-Riemann Integral `cInt` -/

/-- Sample node `t_{N, j}(a, b) = a + ((2 j + 1) / 2^{N+1}) * (b - a)` of the `2^N`-point midpoint
rule on `[a, b]`. -/
noncomputable def dyadicMidNode (a b : ℝ) (N : ℕ) (j : Fin (2 ^ N)) : ℝ :=
  a + ((2 * (j.1 : ℝ) + 1) / ((2 : ℝ) ^ (N + 1))) * (b - a)

/-- `2^N`-point dyadic midpoint Riemann sum of `f : ℝ → ℝ` over `[a, b]`. -/
noncomputable def dyadicMidSum (a b : ℝ) (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  ((b - a) / ((2 : ℝ) ^ N)) * ∑ j : Fin (2 ^ N), f (dyadicMidNode a b N j)

/-- Sequence limit helper on `ℝ`. -/
noncomputable def seqLim (s : ℕ → ℝ) : ℝ :=
  open Classical in
  if h : ∃ L : ℝ, Filter.Tendsto s Filter.atTop (nhds L) then
    Classical.choose h
  else
    0

/-- Pure-kernel Cauchy-Riemann definite integral `∫_a^b f(t) dt` defined as the `N → ∞` limit of
dyadic midpoint Riemann sums `dyadicMidSum a b f N`. -/
noncomputable def cInt (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  seqLim (dyadicMidSum a b f)

lemma cInt_eq_of_tendsto {a b : ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hL : Filter.Tendsto (dyadicMidSum a b f) Filter.atTop (nhds L)) :
    cInt a b f = L := by
  classical
  unfold cInt seqLim
  have hex : ∃ M : ℝ, Filter.Tendsto (dyadicMidSum a b f) Filter.atTop (nhds M) := ⟨L, hL⟩
  simp [hex]
  exact tendsto_nhds_unique (Classical.choose_spec hex) hL

lemma dyadicMidNode_mem_Icc {a b : ℝ} (hab : a ≤ b) (N : ℕ) (j : Fin (2 ^ N)) :
    dyadicMidNode a b N j ∈ Set.Icc a b := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
  have hj_lt : (j.1 : ℝ) + 1 ≤ (2 : ℝ) ^ N := by
    have h1 : j.1 + 1 ≤ 2 ^ N := Nat.succ_le_of_lt j.2
    exact_mod_cast h1
  have hnum_le : 2 * (j.1 : ℝ) + 1 ≤ (2 : ℝ) ^ (N + 1) := by
    have : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by rw [pow_succ]; ring
    linarith
  have hfrac0 : 0 ≤ (2 * (j.1 : ℝ) + 1) / ((2 : ℝ) ^ (N + 1)) := by positivity
  have hfrac1 : (2 * (j.1 : ℝ) + 1) / ((2 : ℝ) ^ (N + 1)) ≤ 1 :=
    (div_le_one h2pos).mpr hnum_le
  unfold dyadicMidNode
  refine ⟨by nlinarith, ?_⟩
  have : ((2 * (j.1 : ℝ) + 1) / ((2 : ℝ) ^ (N + 1))) * (b - a) ≤ 1 * (b - a) :=
    mul_le_mul_of_nonneg_right hfrac1 (sub_nonneg.mpr hab)
  linarith

lemma dyadicMidSum_const (a b c : ℝ) (N : ℕ) :
    dyadicMidSum a b (fun _ => c) N = c * (b - a) := by
  unfold dyadicMidSum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
  field_simp [h2ne]

lemma dyadicMidSum_add (a b : ℝ) (f g : ℝ → ℝ) (N : ℕ) :
    dyadicMidSum a b (fun t => f t + g t) N = dyadicMidSum a b f N + dyadicMidSum a b g N := by
  unfold dyadicMidSum
  rw [Finset.sum_add_distrib, mul_add]

lemma dyadicMidSum_sub (a b : ℝ) (f g : ℝ → ℝ) (N : ℕ) :
    dyadicMidSum a b (fun t => f t - g t) N = dyadicMidSum a b f N - dyadicMidSum a b g N := by
  unfold dyadicMidSum
  rw [Finset.sum_sub_distrib, mul_sub]

lemma dyadicMidSum_const_mul (a b c : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    dyadicMidSum a b (fun t => c * f t) N = c * dyadicMidSum a b f N := by
  unfold dyadicMidSum
  rw [← Finset.mul_sum]; ring

lemma dyadicMidSum_shift (a b s : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    dyadicMidSum a b (fun t => f (t + s)) N = dyadicMidSum (a + s) (b + s) f N := by
  unfold dyadicMidSum dyadicMidNode
  have hdiff : (b + s) - (a + s) = b - a := by ring
  simp_rw [hdiff]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1; ring

lemma dyadicMidSum_mono {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} (N : ℕ)
    (hfg : ∀ t ∈ Set.Icc a b, f t ≤ g t) :
    dyadicMidSum a b f N ≤ dyadicMidSum a b g N := by
  unfold dyadicMidSum
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sub_nonneg.mpr hab) (by positivity))
  exact Finset.sum_le_sum (fun j _ => hfg _ (dyadicMidNode_mem_Icc hab N j))

/-- Reflection symmetry `t ↦ a + b - t` holds identically at every finite dyadic level `N`. -/
lemma dyadicMidSum_reflect (a b : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    dyadicMidSum a b (fun t => f (a + b - t)) N = dyadicMidSum a b f N := by
  unfold dyadicMidSum
  congr 1
  let rev : Fin (2 ^ N) ≃ Fin (2 ^ N) :=
    { toFun := fun j => ⟨2 ^ N - 1 - j.1, by omega⟩
      invFun := fun j => ⟨2 ^ N - 1 - j.1, by omega⟩
      left_inv := fun j => Fin.ext (by dsimp; omega)
      right_inv := fun j => Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp rev (fun j => f (dyadicMidNode a b N j))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  apply congrArg f
  unfold dyadicMidNode
  have hcast : ((2 ^ N - 1 - j.1 : ℕ) : ℝ) = ((2 : ℝ) ^ N) - 1 - (j.1 : ℝ) := by
    have h1 : j.1 ≤ 2 ^ N - 1 := by omega
    have h2 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  dsimp [rev]
  rw [hcast]
  have hpow : ((2 : ℝ) ^ (N + 1)) = 2 * (2 : ℝ) ^ N := by rw [pow_succ]; ring
  have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
  rw [hpow]
  field_simp [h2ne]; ring

/-- Midpoint halving `[a, b] = [a, (a + b) / 2] ∪ [(a + b) / 2, b]` holds identically at every
finite dyadic level `N`. -/
lemma dyadicMidSum_midpoint_split (a b : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    dyadicMidSum a b f (N + 1) =
      dyadicMidSum a ((a + b) / 2) f N + dyadicMidSum ((a + b) / 2) b f N := by
  unfold dyadicMidSum
  have hsplit_sum :
      (∑ j : Fin (2 ^ (N + 1)), f (dyadicMidNode a b (N + 1) j)) =
        (∑ j : Fin (2 ^ N), f (dyadicMidNode a ((a + b) / 2) N j)) +
        (∑ j : Fin (2 ^ N), f (dyadicMidNode ((a + b) / 2) b N j)) := by
    let e : Fin (2 ^ N) ⊕ Fin (2 ^ N) ≃ Fin (2 ^ (N + 1)) :=
      { toFun := fun s =>
          match s with
          | Sum.inl j => ⟨j.1, by
              let jv : ℕ := j.1
              have hj : jv < 2 ^ N := j.2
              have hp : 2 ^ (N + 1) = 2 ^ N * 2 := pow_succ 2 N
              omega⟩
          | Sum.inr j => ⟨2 ^ N + j.1, by
              let jv : ℕ := j.1
              have hj : jv < 2 ^ N := j.2
              have hp : 2 ^ (N + 1) = 2 ^ N * 2 := pow_succ 2 N
              omega⟩
        invFun := fun k =>
          if hk : k.1 < 2 ^ N then
            Sum.inl ⟨k.1, hk⟩
          else
            Sum.inr ⟨k.1 - 2 ^ N, by
              let kv : ℕ := k.1
              have hk2 : kv < 2 ^ (N + 1) := k.2
              have hp : 2 ^ (N + 1) = 2 ^ N * 2 := pow_succ 2 N
              omega⟩
        left_inv := by
          rintro (j | j)
          · simp [j.2]
          · have hnot : ¬ (2 ^ N + j.1 < 2 ^ N) := by omega
            simp [hnot]
        right_inv := fun k => by
          by_cases hk : k.1 < 2 ^ N
          · simp [hk]
          · simp [hk]; ext; dsimp; omega }
    rw [← Equiv.sum_comp e (fun k => f (dyadicMidNode a b (N + 1) k)), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      apply congrArg f
      dsimp [e]
      unfold dyadicMidNode
      have hpow : ((2 : ℝ) ^ (N + 1 + 1)) = 2 * (2 : ℝ) ^ (N + 1) := by rw [pow_succ]; ring
      have h2ne : ((2 : ℝ) ^ (N + 1)) ≠ 0 := by positivity
      rw [hpow]
      field_simp [h2ne]; ring
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      apply congrArg f
      dsimp [e]
      unfold dyadicMidNode
      push_cast
      have hpow1 : ((2 : ℝ) ^ (N + 1)) = 2 * (2 : ℝ) ^ N := by rw [pow_succ]; ring
      have hpow2 : ((2 : ℝ) ^ (N + 1 + 1)) = 4 * (2 : ℝ) ^ N := by
        rw [pow_succ, pow_succ]; ring
      have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
      rw [hpow2, hpow1]
      field_simp [h2ne]; ring
  rw [hsplit_sum]
  have hpow : ((2 : ℝ) ^ (N + 1)) = 2 * (2 : ℝ) ^ N := by rw [pow_succ]; ring
  have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
  rw [hpow]
  field_simp [h2ne]; ring

/-- Block-refinement comparison between `dyadicMidSum a b f (N + k)` and `dyadicMidSum a b f N`. -/
lemma dyadicMidSum_block_diff_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {ε : ℝ} (_hε : 0 ≤ ε)
    (N k : ℕ)
    (hmod : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x - y| ≤ (b - a) / ((2 : ℝ) ^ N) →
      |f x - f y| ≤ ε) :
    |dyadicMidSum a b f (N + k) - dyadicMidSum a b f N| ≤ (b - a) * ε := by
  let blk : Fin (2 ^ N) × Fin (2 ^ k) ≃ Fin (2 ^ (N + k)) :=
    { toFun := fun p =>
        ⟨p.1.1 * 2 ^ k + p.2.1, by
          have h1 : p.1.1 + 1 ≤ 2 ^ N := Nat.succ_le_of_lt p.1.2
          have h2 : p.2.1 < 2 ^ k := p.2.2
          have h3 : (p.1.1 + 1) * 2 ^ k ≤ 2 ^ N * 2 ^ k := Nat.mul_le_mul_right _ h1
          rw [pow_add]; linarith⟩
      invFun := fun m =>
        (⟨m.1 / 2 ^ k, by
          let mv : ℕ := m.1
          have hm : mv < 2 ^ (N + k) := m.2
          have hp : 2 ^ (N + k) = 2 ^ N * 2 ^ k := pow_add 2 N k
          exact Nat.div_lt_of_lt_mul (by linarith)⟩,
         ⟨m.1 % 2 ^ k, Nat.mod_lt _ (by positivity)⟩)
      left_inv := fun ⟨j, r⟩ => by
        have hpos : 0 < 2 ^ k := by positivity
        ext
        · dsimp
          rw [mul_comm j.1 (2 ^ k), Nat.mul_add_div hpos, Nat.div_eq_of_lt r.2, add_zero]
        · dsimp
          rw [mul_comm j.1 (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      right_inv := fun m => Fin.ext (by
        dsimp
        have := Nat.div_add_mod m.1 (2 ^ k)
        linarith) }
  have hfine :
      dyadicMidSum a b f (N + k) =
        ((b - a) / ((2 : ℝ) ^ (N + k))) *
          ∑ j : Fin (2 ^ N), ∑ r : Fin (2 ^ k), f (dyadicMidNode a b (N + k) (blk (j, r))) := by
    unfold dyadicMidSum
    congr 1
    rw [← Equiv.sum_comp blk (fun m => f (dyadicMidNode a b (N + k) m)), Fintype.sum_prod_type]
  have hcoarse :
      dyadicMidSum a b f N =
        ((b - a) / ((2 : ℝ) ^ (N + k))) *
          ∑ j : Fin (2 ^ N), ∑ _r : Fin (2 ^ k), f (dyadicMidNode a b N j) := by
    unfold dyadicMidSum
    have hcard : ∀ j : Fin (2 ^ N),
        (∑ _r : Fin (2 ^ k), f (dyadicMidNode a b N j)) =
          ((2 : ℝ) ^ k) * f (dyadicMidNode a b N j) := by
      intro j; simp [Finset.sum_const, nsmul_eq_mul]
    simp_rw [hcard, ← Finset.mul_sum]
    have h2N : ((2 : ℝ) ^ N) ≠ 0 := by positivity
    have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    rw [pow_add]; field_simp [h2N, h2k]
  rw [hfine, hcoarse, ← mul_sub, ← Finset.sum_sub_distrib]
  have hsub : ∀ j : Fin (2 ^ N),
      (∑ r : Fin (2 ^ k), f (dyadicMidNode a b (N + k) (blk (j, r)))) -
        (∑ _r : Fin (2 ^ k), f (dyadicMidNode a b N j)) =
      ∑ r : Fin (2 ^ k),
        (f (dyadicMidNode a b (N + k) (blk (j, r))) - f (dyadicMidNode a b N j)) :=
    fun _ => (Finset.sum_sub_distrib _ _).symm
  simp_rw [hsub]
  rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (by positivity))]
  have hsum_bound :
      |∑ j : Fin (2 ^ N), ∑ r : Fin (2 ^ k),
          (f (dyadicMidNode a b (N + k) (blk (j, r))) - f (dyadicMidNode a b N j))| ≤
        ((2 : ℝ) ^ (N + k)) * ε := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hinner :
        ∀ j : Fin (2 ^ N),
          |∑ r : Fin (2 ^ k),
              (f (dyadicMidNode a b (N + k) (blk (j, r))) - f (dyadicMidNode a b N j))| ≤
            ((2 : ℝ) ^ k) * ε := by
      intro j
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hr_le :
          ∀ r : Fin (2 ^ k),
            |f (dyadicMidNode a b (N + k) (blk (j, r))) - f (dyadicMidNode a b N j)| ≤ ε := by
        intro r
        refine hmod _ (dyadicMidNode_mem_Icc hab (N + k) (blk (j, r)))
          _ (dyadicMidNode_mem_Icc hab N j) ?_
        unfold dyadicMidNode
        dsimp [blk]
        push_cast
        have hdiff_id :
            (a + (2 * ((j.1 : ℝ) * (2 : ℝ) ^ k + (r.1 : ℝ)) + 1) /
                (2 : ℝ) ^ (N + k + 1) * (b - a)) -
              (a + (2 * (j.1 : ℝ) + 1) / (2 : ℝ) ^ (N + 1) * (b - a)) =
            (((2 * (r.1 : ℝ) + 1 - (2 : ℝ) ^ k) / (2 : ℝ) ^ (k + 1))) *
              ((b - a) / (2 : ℝ) ^ N) := by
          have h1 : (2 : ℝ) ^ (N + k + 1) = (2 : ℝ) ^ N * (2 : ℝ) ^ (k + 1) := by
            rw [pow_add, pow_add]; ring
          have h2 : (2 : ℝ) ^ (N + 1) = (2 : ℝ) ^ N * 2 := by rw [pow_succ]
          have h3 : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := by rw [pow_succ]
          have hNne : (2 : ℝ) ^ N ≠ 0 := by positivity
          have hkne : (2 : ℝ) ^ k ≠ 0 := by positivity
          rw [h1, h2, h3]; field_simp [hNne, hkne]; ring
        rw [hdiff_id, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (by positivity))]
        have hr_lt : (r.1 : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
          have : r.1 + 1 ≤ 2 ^ k := Nat.succ_le_of_lt r.2
          exact_mod_cast this
        have habs_num : |2 * (r.1 : ℝ) + 1 - (2 : ℝ) ^ k| ≤ (2 : ℝ) ^ (k + 1) := by
          have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
          rw [abs_le]; refine ⟨by linarith, by linarith⟩
        have hfrac_le' :
            |(2 * (r.1 : ℝ) + 1 - (2 : ℝ) ^ k) / (2 : ℝ) ^ (k + 1)| ≤ 1 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))]
          exact (div_le_one (by positivity)).mpr habs_num
        calc
          |(2 * (r.1 : ℝ) + 1 - (2 : ℝ) ^ k) / (2 : ℝ) ^ (k + 1)| * ((b - a) / (2 : ℝ) ^ N)
              ≤ 1 * ((b - a) / (2 : ℝ) ^ N) :=
                mul_le_mul_of_nonneg_right hfrac_le'
                  (div_nonneg (sub_nonneg.mpr hab) (by positivity))
          _ = (b - a) / (2 : ℝ) ^ N := one_mul _
      calc
        (∑ r : Fin (2 ^ k),
            |f (dyadicMidNode a b (N + k) (blk (j, r))) - f (dyadicMidNode a b N j)|)
            ≤ ∑ _r : Fin (2 ^ k), ε := Finset.sum_le_sum (fun r _ => hr_le r)
        _ = ((2 : ℝ) ^ k) * ε := by simp [Finset.sum_const, nsmul_eq_mul]
    calc
      (∑ j : Fin (2 ^ N),
          |∑ r : Fin (2 ^ k),
              (f (dyadicMidNode a b (N + k) (blk (j, r))) - f (dyadicMidNode a b N j))|)
          ≤ ∑ _j : Fin (2 ^ N), ((2 : ℝ) ^ k) * ε := Finset.sum_le_sum (fun j _ => hinner j)
      _ = ((2 : ℝ) ^ (N + k)) * ε := by
            simp [Finset.sum_const, nsmul_eq_mul, pow_add]; ring
  have h2ne : ((2 : ℝ) ^ (N + k)) ≠ 0 := by positivity
  calc
    (b - a) / (2 : ℝ) ^ (N + k) *
        |∑ j : Fin (2 ^ N), ∑ r : Fin (2 ^ k),
            (f (dyadicMidNode a b (N + k) (blk (j, r))) - f (dyadicMidNode a b N j))|
        ≤ (b - a) / (2 : ℝ) ^ (N + k) * (((2 : ℝ) ^ (N + k)) * ε) :=
          mul_le_mul_of_nonneg_left hsum_bound
            (div_nonneg (sub_nonneg.mpr hab) (by positivity))
    _ = (b - a) * ε := by field_simp [h2ne]

/-- **Convergence of Dyadic Midpoint Riemann Sums for Any Continuous Function on `[a, b]`**. -/
theorem tendsto_dyadicMidSum {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    Filter.Tendsto (dyadicMidSum a b f) Filter.atTop (nhds (cInt a b f)) := by
  have hcauchy : CauchySeq (dyadicMidSum a b f) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, fun m _ n _ => ?_⟩
      simp [dyadicMidSum, hε]
    · have hba_pos : 0 < b - a := sub_pos.mpr hlt
      have huc : UniformContinuousOn f (Set.Icc a b) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hf
      rw [Metric.uniformContinuousOn_iff] at huc
      set η : ℝ := ε / (3 * (b - a))
      have hη_pos : 0 < η := div_pos hε (by positivity)
      obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη_pos
      obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, (b - a) / ((2 : ℝ) ^ N₀) < δ := by
        obtain ⟨M, hM⟩ := exists_nat_gt ((b - a) / δ)
        refine ⟨M, ?_⟩
        have hM_lt_pow : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
        have h1 : (b - a) / δ < (2 : ℝ) ^ M := lt_trans hM hM_lt_pow
        rw [div_lt_iff₀ hδ_pos] at h1
        rw [div_lt_iff₀ (by positivity)]
        linarith
      have hmod_N0 :
          ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
            |x - y| ≤ (b - a) / ((2 : ℝ) ^ N₀) → |f x - f y| ≤ η := by
        intro x hx y hy hxy
        have hlt_d : dist x y < δ := by
          rw [Real.dist_eq]; exact lt_of_le_of_lt hxy hN₀
        exact le_of_lt (by simpa [Real.dist_eq] using hδ x hx y hy hlt_d)
      refine ⟨N₀, fun m hm n hn => ?_⟩
      rw [Real.dist_eq]
      have hm_b := dyadicMidSum_block_diff_le hab (le_of_lt hη_pos) N₀ (m - N₀) hmod_N0
      have hn_b := dyadicMidSum_block_diff_le hab (le_of_lt hη_pos) N₀ (n - N₀) hmod_N0
      rw [Nat.add_sub_of_le hm] at hm_b
      rw [Nat.add_sub_of_le hn] at hn_b
      have htri :
          |dyadicMidSum a b f m - dyadicMidSum a b f n| ≤
            |dyadicMidSum a b f m - dyadicMidSum a b f N₀| +
              |dyadicMidSum a b f n - dyadicMidSum a b f N₀| := by
        have : dyadicMidSum a b f m - dyadicMidSum a b f n =
            (dyadicMidSum a b f m - dyadicMidSum a b f N₀) -
              (dyadicMidSum a b f n - dyadicMidSum a b f N₀) := by ring
        rw [this]; exact abs_sub _ _
      have hprod : (b - a) * η = ε / 3 := by dsimp [η]; field_simp [ne_of_gt hba_pos]
      linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [cInt_eq_of_tendsto hL]

/-! ## Section 2: Algebraic, Order, Fubini, Faithfulness, and FTC Laws for `cInt` -/

lemma cInt_congr {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : ∀ t ∈ Set.Icc a b, f t = g t) :
    cInt a b f = cInt a b g := by
  have hsum : dyadicMidSum a b f = dyadicMidSum a b g := by
    funext N
    unfold dyadicMidSum
    congr 1
    exact Finset.sum_congr rfl (fun j _ => hfg _ (dyadicMidNode_mem_Icc hab N j))
  unfold cInt
  rw [hsum]

lemma cInt_const (a b c : ℝ) :
    cInt a b (fun _ => c) = c * (b - a) := by
  refine cInt_eq_of_tendsto ?_
  rw [funext (dyadicMidSum_const a b c)]
  exact tendsto_const_nhds

lemma cInt_add {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    cInt a b (fun t => f t + g t) = cInt a b f + cInt a b g := by
  refine cInt_eq_of_tendsto ?_
  rw [funext (dyadicMidSum_add a b f g)]
  exact (tendsto_dyadicMidSum hab hf).add (tendsto_dyadicMidSum hab hg)

lemma cInt_sub {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    cInt a b (fun t => f t - g t) = cInt a b f - cInt a b g := by
  refine cInt_eq_of_tendsto ?_
  rw [funext (dyadicMidSum_sub a b f g)]
  exact (tendsto_dyadicMidSum hab hf).sub (tendsto_dyadicMidSum hab hg)

lemma cInt_const_mul {a b : ℝ} (hab : a ≤ b) (c : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    cInt a b (fun t => c * f t) = c * cInt a b f := by
  refine cInt_eq_of_tendsto ?_
  rw [funext (dyadicMidSum_const_mul a b c f)]
  exact (tendsto_dyadicMidSum hab hf).const_mul c

lemma cInt_mono {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hfg : ∀ t ∈ Set.Icc a b, f t ≤ g t) :
    cInt a b f ≤ cInt a b g :=
  le_of_tendsto_of_tendsto (tendsto_dyadicMidSum hab hf) (tendsto_dyadicMidSum hab hg)
    (Filter.Eventually.of_forall (fun N => dyadicMidSum_mono hab N hfg))

lemma cInt_nonneg {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ f t) :
    0 ≤ cInt a b f := by
  have h0 : (0 : ℝ) = cInt a b (fun _ => 0) := by rw [cInt_const]; ring
  rw [h0]
  exact cInt_mono hab continuousOn_const hf hnn

lemma cInt_reflect (a b : ℝ) (f : ℝ → ℝ) :
    cInt a b (fun t => f (a + b - t)) = cInt a b f := by
  have hsum : dyadicMidSum a b (fun t => f (a + b - t)) = dyadicMidSum a b f :=
    funext (dyadicMidSum_reflect a b f)
  unfold cInt
  rw [hsum]

lemma cInt_shift (a b s : ℝ) (f : ℝ → ℝ) :
    cInt a b (fun t => f (t + s)) = cInt (a + s) (b + s) f := by
  have hsum : dyadicMidSum a b (fun t => f (t + s)) = dyadicMidSum (a + s) (b + s) f :=
    funext (dyadicMidSum_shift a b s f)
  unfold cInt
  rw [hsum]

lemma cInt_midpoint_split {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    cInt a b f = cInt a ((a + b) / 2) f + cInt ((a + b) / 2) b f := by
  have hL : Set.Icc a ((a + b) / 2) ⊆ Set.Icc a b :=
    fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hR : Set.Icc ((a + b) / 2) b ⊆ Set.Icc a b :=
    fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have ht1 := (tendsto_dyadicMidSum hab hf).comp (Filter.tendsto_add_atTop_nat 1)
  have ht2 := (tendsto_dyadicMidSum (by linarith) (hf.mono hL)).add
    (tendsto_dyadicMidSum (by linarith) (hf.mono hR))
  have heq : (dyadicMidSum a b f ∘ fun N => N + 1) =
      (fun N => dyadicMidSum a ((a + b) / 2) f N + dyadicMidSum ((a + b) / 2) b f N) :=
    funext (dyadicMidSum_midpoint_split a b f)
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Rate bound between `cInt a b f` and `dyadicMidSum a b f N` under modulus `ε` at scale `2^N`. -/
lemma abs_cInt_sub_dyadicMidSum_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ)
    (hmod : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x - y| ≤ (b - a) / ((2 : ℝ) ^ N) →
      |f x - f y| ≤ ε) :
    |cInt a b f - dyadicMidSum a b f N| ≤ (b - a) * ε := by
  have ht :
      Filter.Tendsto
        (fun k => |dyadicMidSum a b f (N + k) - dyadicMidSum a b f N|)
        Filter.atTop
        (nhds |cInt a b f - dyadicMidSum a b f N|) := by
    have hshift : Filter.Tendsto (fun k => N + k) Filter.atTop Filter.atTop := by
      simpa [add_comm] using (Filter.tendsto_add_atTop_nat N)
    exact (((tendsto_dyadicMidSum hab hf).comp hshift).sub_const _).abs
  exact le_of_tendsto ht
    (Filter.Eventually.of_forall (fun k => dyadicMidSum_block_diff_le hab hε N k hmod))

/-- **Faithfulness of `cInt`**: if `a < b`, `f` is continuous and nonnegative on `[a, b]`, and
`0 < f t₀` at some `t₀ ∈ [a, b]`, then `0 < cInt a b f`. -/
theorem cInt_pos_of_pos_at {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ f t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (hpos : 0 < f t₀) :
    0 < cInt a b f := by
  have hcont := hf t₀ ht₀
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (f t₀ / 2) (half_pos hpos)
  -- Subinterval [u, v] ⊆ [a, b] of positive length containing t₀ on which f ≥ f t₀ / 2:
  set r : ℝ := min (δ / 2) ((b - a) / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hab))
  let u : ℝ := if t₀ - r < a then a else t₀ - r
  let v : ℝ := u + r
  have huv_sub : Set.Icc u v ⊆ Set.Icc a b := by
    intro x hx
    rcases hx with ⟨hx1, hx2⟩
    dsimp [u, v] at hx1 hx2
    have hr_ba : r ≤ (b - a) / 2 := min_le_right _ _
    split_ifs at hx1 hx2 with hlt
    · exact ⟨hx1, by linarith⟩
    · exact ⟨by linarith, by linarith [ht₀.2]⟩
  have hf_ge_on_uv : ∀ x ∈ Set.Icc u v, f t₀ / 2 ≤ f x := by
    intro x hx
    have hx_ab := huv_sub hx
    rcases hx with ⟨hx1, hx2⟩
    have hdist : dist x t₀ < δ := by
      rw [Real.dist_eq]
      have hr_lt : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      dsimp [u, v] at hx1 hx2
      split_ifs at hx1 hx2 with hlt
      · rw [abs_lt]; exact ⟨by linarith [ht₀.1], by linarith [ht₀.1]⟩
      · rw [abs_lt]; exact ⟨by linarith, by linarith⟩
    have hd := hδ hx_ab hdist
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  -- Choose dyadic level N₁ with 2 * (b - a) / 2^{N₁} < r = v - u:
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, 2 * ((b - a) / ((2 : ℝ) ^ N₁)) < r := by
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * (b - a) / r)
    refine ⟨M, ?_⟩
    have hpow : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
    have h1 : 2 * (b - a) / r < (2 : ℝ) ^ M := lt_trans hM hpow
    rw [div_lt_iff₀ hr_pos] at h1
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hmul : 2 * ((b - a) / (2 : ℝ) ^ M) = (2 * (b - a)) / (2 : ℝ) ^ M := by ring
    rw [hmul, div_lt_iff₀ h2pos]
    linarith
  set Δ : ℝ := (b - a) / ((2 : ℝ) ^ N₁)
  have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr hab) (by positivity)
  -- Block index j₀ = ⌊(u - a) / Δ⌋ + 1 satisfies [a + j₀ Δ, a + (j₀ + 1) Δ] ⊆ [u, v]:
  obtain ⟨j₀, hj₀_lo, hj₀_hi⟩ :
      ∃ j₀ : Fin (2 ^ N₁), u ≤ a + (j₀.1 : ℝ) * Δ ∧ a + ((j₀.1 : ℝ) + 1) * Δ ≤ v := by
    have hu_ge : a ≤ u := (huv_sub ⟨le_rfl, by dsimp [v]; linarith⟩).1
    have hv_le : v ≤ b := (huv_sub ⟨by dsimp [v]; linarith, le_rfl⟩).2
    let k : ℕ := Nat.floor ((u - a) / Δ) + 1
    have hk_lo : u - a < (k : ℝ) * Δ := by
      dsimp [k]; push_cast
      have := Nat.lt_floor_add_one ((u - a) / Δ)
      rwa [div_lt_iff₀ hΔ_pos] at this
    have hk_hi : ((k : ℝ) + 1) * Δ ≤ v - a := by
      have hfl : (Nat.floor ((u - a) / Δ) : ℝ) ≤ (u - a) / Δ :=
        Nat.floor_le (div_nonneg (by linarith) (le_of_lt hΔ_pos))
      rw [le_div_iff₀ hΔ_pos] at hfl
      dsimp [k, v]; push_cast; linarith
    have hk_lt : k < 2 ^ N₁ := by
      have h1 : ((k : ℝ) + 1) * Δ ≤ b - a := by linarith
      have h2 : b - a = ((2 : ℝ) ^ N₁) * Δ := by dsimp [Δ]; field_simp
      rw [h2] at h1
      have h3 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ N₁ := le_of_mul_le_mul_right h1 hΔ_pos
      have h4 : k + 1 ≤ 2 ^ N₁ := by exact_mod_cast h3
      omega
    exact ⟨⟨k, hk_lt⟩, by linarith, by linarith⟩
  -- For every k : ℕ, all 2^k sub-midpoints in block j₀ lie in [u, v], giving uniform lower bound:
  have hlower_k : ∀ k : ℕ, Δ * (f t₀ / 2) ≤ dyadicMidSum a b f (N₁ + k) := by
    intro k
    let subIdx : Fin (2 ^ k) → Fin (2 ^ (N₁ + k)) := fun r =>
      ⟨j₀.1 * 2 ^ k + r.1, by
        have h1 : j₀.1 + 1 ≤ 2 ^ N₁ := Nat.succ_le_of_lt j₀.2
        have h2 : r.1 < 2 ^ k := r.2
        have h3 : (j₀.1 + 1) * 2 ^ k ≤ 2 ^ N₁ * 2 ^ k := Nat.mul_le_mul_right _ h1
        rw [pow_add]; linarith⟩
    have hinj : Function.Injective subIdx := by
      intro r₁ r₂ heq
      have hval : j₀.1 * 2 ^ k + r₁.1 = j₀.1 * 2 ^ k + r₂.1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    unfold dyadicMidSum
    have hsum_ge :
        ((2 : ℝ) ^ k) * (f t₀ / 2) ≤
          ∑ m : Fin (2 ^ (N₁ + k)), f (dyadicMidNode a b (N₁ + k) m) := by
      have hsub_le :
          (∑ r : Fin (2 ^ k), f (dyadicMidNode a b (N₁ + k) (subIdx r))) ≤
            ∑ m : Fin (2 ^ (N₁ + k)), f (dyadicMidNode a b (N₁ + k) m) := by
        rw [← Finset.sum_image (f := fun m => f (dyadicMidNode a b (N₁ + k) m))
          (s := Finset.univ) (fun r₁ _ r₂ _ h => hinj h)]
        exact Finset.sum_le_univ_sum_of_nonneg
          (fun m => hnn _ (dyadicMidNode_mem_Icc (le_of_lt hab) (N₁ + k) m))
      refine le_trans ?_ hsub_le
      have hr_ge :
          ∀ r : Fin (2 ^ k), f t₀ / 2 ≤ f (dyadicMidNode a b (N₁ + k) (subIdx r)) := by
        intro r
        refine hf_ge_on_uv _ ⟨?_, ?_⟩
        · unfold dyadicMidNode; dsimp [subIdx]; push_cast
          have h1 : a + (j₀.1 : ℝ) * Δ ≤
              a + (2 * ((j₀.1 : ℝ) * (2 : ℝ) ^ k + (r.1 : ℝ)) + 1) /
                (2 : ℝ) ^ (N₁ + k + 1) * (b - a) := by
            dsimp [Δ]
            have hp : (2 : ℝ) ^ (N₁ + k + 1) = (2 : ℝ) ^ N₁ * (2 * (2 : ℝ) ^ k) := by
              rw [pow_add, pow_succ]; ring
            have hN : (2 : ℝ) ^ N₁ ≠ 0 := by positivity
            have hk2 : (2 : ℝ) ^ k ≠ 0 := by positivity
            have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg _
            have hba0 : 0 ≤ b - a := le_of_lt (sub_pos.mpr hab)
            have hfrac :
                (j₀.1 : ℝ) / (2 : ℝ) ^ N₁ ≤
                  (2 * ((j₀.1 : ℝ) * (2 : ℝ) ^ k + (r.1 : ℝ)) + 1) / (2 : ℝ) ^ (N₁ + k + 1) := by
              rw [hp, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N₁) ]
            have := mul_le_mul_of_nonneg_right hfrac hba0
            have heqL : (j₀.1 : ℝ) * ((b - a) / (2 : ℝ) ^ N₁) =
                ((j₀.1 : ℝ) / (2 : ℝ) ^ N₁) * (b - a) := by ring
            linarith
          linarith
        · unfold dyadicMidNode; dsimp [subIdx]; push_cast
          have h1 :
              a + (2 * ((j₀.1 : ℝ) * (2 : ℝ) ^ k + (r.1 : ℝ)) + 1) /
                (2 : ℝ) ^ (N₁ + k + 1) * (b - a) ≤
              a + ((j₀.1 : ℝ) + 1) * Δ := by
            dsimp [Δ]
            have hp : (2 : ℝ) ^ (N₁ + k + 1) = (2 : ℝ) ^ N₁ * (2 * (2 : ℝ) ^ k) := by
              rw [pow_add, pow_succ]; ring
            have hr1 : (r.1 : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
              have : r.1 + 1 ≤ 2 ^ k := Nat.succ_le_of_lt r.2
              exact_mod_cast this
            have hba0 : 0 ≤ b - a := le_of_lt (sub_pos.mpr hab)
            have hfrac :
                (2 * ((j₀.1 : ℝ) * (2 : ℝ) ^ k + (r.1 : ℝ)) + 1) / (2 : ℝ) ^ (N₁ + k + 1) ≤
                  ((j₀.1 : ℝ) + 1) / (2 : ℝ) ^ N₁ := by
              rw [hp, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N₁) ]
            have := mul_le_mul_of_nonneg_right hfrac hba0
            have heqR : ((j₀.1 : ℝ) + 1) * ((b - a) / (2 : ℝ) ^ N₁) =
                (((j₀.1 : ℝ) + 1) / (2 : ℝ) ^ N₁) * (b - a) := by ring
            linarith
          linarith
      calc
        ((2 : ℝ) ^ k) * (f t₀ / 2)
            = ∑ _r : Fin (2 ^ k), (f t₀ / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r : Fin (2 ^ k), f (dyadicMidNode a b (N₁ + k) (subIdx r)) :=
              Finset.sum_le_sum (fun r _ => hr_ge r)
    have hmul := mul_le_mul_of_nonneg_left hsum_ge
      (div_nonneg (le_of_lt (sub_pos.mpr hab)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (N₁ + k)))
    have hsimp :
        ((b - a) / ((2 : ℝ) ^ (N₁ + k))) * (((2 : ℝ) ^ k) * (f t₀ / 2)) = Δ * (f t₀ / 2) := by
      dsimp [Δ]; rw [pow_add]
      have hN : (2 : ℝ) ^ N₁ ≠ 0 := by positivity
      have hk2 : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hN, hk2]
    linarith
  have hshift : Filter.Tendsto (fun k => N₁ + k) Filter.atTop Filter.atTop := by
    simpa [add_comm] using (Filter.tendsto_add_atTop_nat N₁)
  have hle : Δ * (f t₀ / 2) ≤ cInt a b f :=
    ge_of_tendsto ((tendsto_dyadicMidSum (le_of_lt hab) hf).comp hshift)
      (Filter.Eventually.of_forall hlower_k)
  exact lt_of_lt_of_le (mul_pos hΔ_pos (half_pos hpos)) hle

/-- **Fundamental Theorem of Calculus for `cInt`**:
If `a ≤ b`, `ContinuousOn f (Set.Icc a b)`, and `∀ t ∈ Set.Icc a b, HasDerivAt F (f t) t`, then
`cInt a b f = F b - F a`. -/
theorem cInt_deriv_eq_sub {a b : ℝ} (hab : a ≤ b) {F f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (f t) t) :
    cInt a b f = F b - F a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have h0 : dyadicMidSum a a f = fun _ => 0 := by
      funext N; unfold dyadicMidSum; simp
    rw [cInt_eq_of_tendsto (L := 0) (by rw [h0]; exact tendsto_const_nhds), sub_self]
  · refine cInt_eq_of_tendsto ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have huc : UniformContinuousOn f (Set.Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hf
    rw [Metric.uniformContinuousOn_iff] at huc
    set η : ℝ := ε / (2 * (b - a))
    have hη_pos : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη_pos
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, (b - a) / ((2 : ℝ) ^ N₀) < δ := by
      obtain ⟨M, hM⟩ := exists_nat_gt ((b - a) / δ)
      refine ⟨M, ?_⟩
      have hpow : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
      have h1 : (b - a) / δ < (2 : ℝ) ^ M := lt_trans hM hpow
      rw [div_lt_iff₀ hδ_pos] at h1
      rw [div_lt_iff₀ (by positivity)]
      linarith
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq]
    set Δ : ℝ := (b - a) / ((2 : ℝ) ^ N)
    have hΔ_pos : 0 < Δ := div_pos hba_pos (by positivity)
    have hΔ_lt : Δ < δ := by
      have hpow : ((2 : ℝ) ^ N₀) ≤ (2 : ℝ) ^ N := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hN
      exact lt_of_le_of_lt (div_le_div_of_nonneg_left (le_of_lt hba_pos) (by positivity) hpow) hN₀
    -- Telescoping F b - F a over the 2^N dyadic subintervals:
    have htele :
        F b - F a = ∑ j : Fin (2 ^ N), (F (a + ((j.1 : ℝ) + 1) * Δ) - F (a + (j.1 : ℝ) * Δ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => F (a + ((k : ℝ) + 1) * Δ) - F (a + (k : ℝ) * Δ))]
      have hrange :
          ∀ m : ℕ,
            (∑ k ∈ Finset.range m, (F (a + ((k : ℝ) + 1) * Δ) - F (a + (k : ℝ) * Δ))) =
              F (a + (m : ℝ) * Δ) - F a := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ, ih]; push_cast; ring
      rw [hrange (2 ^ N)]
      have h2N : ((2 ^ N : ℕ) : ℝ) * Δ = b - a := by
        dsimp [Δ]; push_cast
        have : ((2 : ℝ) ^ N) ≠ 0 := by positivity
        field_simp [this]
      rw [h2N, add_sub_cancel]
    -- Apply MVT on each subinterval [a + j Δ, a + (j + 1) Δ]:
    have hsub_err :
        ∀ j : Fin (2 ^ N),
          |(F (a + ((j.1 : ℝ) + 1) * Δ) - F (a + (j.1 : ℝ) * Δ)) -
            Δ * f (dyadicMidNode a b N j)| ≤ Δ * η := by
      intro j
      set xL : ℝ := a + (j.1 : ℝ) * Δ
      set xR : ℝ := a + ((j.1 : ℝ) + 1) * Δ
      have hxLR : xL < xR := by dsimp [xL, xR]; linarith
      have hsub_ab : Set.Icc xL xR ⊆ Set.Icc a b := by
        intro x hx
        have hj1 : (j.1 : ℝ) + 1 ≤ (2 : ℝ) ^ N := by
          have : j.1 + 1 ≤ 2 ^ N := Nat.succ_le_of_lt j.2
          exact_mod_cast this
        have hxR_le : xR ≤ b := by
          dsimp [xR, Δ]
          have h1 : ((j.1 : ℝ) + 1) * ((b - a) / (2 : ℝ) ^ N) ≤
              ((2 : ℝ) ^ N) * ((b - a) / (2 : ℝ) ^ N) :=
            mul_le_mul_of_nonneg_right hj1 (le_of_lt hΔ_pos)
          have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
          have h2 : ((2 : ℝ) ^ N) * ((b - a) / (2 : ℝ) ^ N) = b - a := by field_simp [h2ne]
          linarith
        have hxL_ge : a ≤ xL := by
          dsimp [xL]
          have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
          nlinarith [hΔ_pos]
        exact ⟨le_trans hxL_ge hx.1, le_trans hx.2 hxR_le⟩
      have hFc : ContinuousOn F (Set.Icc xL xR) :=
        fun x hx => (hF x (hsub_ab hx)).continuousAt.continuousWithinAt
      have hFd : ∀ x ∈ Set.Ioo xL xR, HasDerivAt F (f x) x :=
        fun x hx => hF x (hsub_ab ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F f hxLR hFc hFd
      have hdiff_F : F xR - F xL = Δ * f c := by
        have hlen : xR - xL = Δ := by dsimp [xL, xR]; ring
        rw [hlen] at hslope
        have := (eq_div_iff (ne_of_gt hΔ_pos)).mp hslope
        linarith
      rw [hdiff_F, ← mul_sub, abs_mul, abs_of_pos hΔ_pos]
      have hc_ab : c ∈ Set.Icc a b := hsub_ab ⟨le_of_lt hc.1, le_of_lt hc.2⟩
      have hmid_lr : dyadicMidNode a b N j ∈ Set.Icc xL xR := by
        unfold dyadicMidNode; dsimp [xL, xR, Δ]
        have hp : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by rw [pow_succ]; ring
        have h2ne : (2 : ℝ) ^ N ≠ 0 := by positivity
        have hid : a + (2 * (j.1 : ℝ) + 1) / (2 : ℝ) ^ (N + 1) * (b - a) = (xL + xR) / 2 := by
          dsimp [xL, xR, Δ]; rw [hp]; field_simp [h2ne]; ring
        rw [hid]; refine ⟨by linarith, by linarith⟩
      have hdist_lt : dist c (dyadicMidNode a b N j) < δ := by
        rw [Real.dist_eq, abs_lt]
        have hlen : xR - xL = Δ := by dsimp [xL, xR]; ring
        refine ⟨by linarith [hc.1, hmid_lr.2], by linarith [hc.2, hmid_lr.1]⟩
      have hfc := hδ c hc_ab (dyadicMidNode a b N j) (dyadicMidNode_mem_Icc hab N j) hdist_lt
      rw [Real.dist_eq] at hfc
      exact mul_le_mul_of_nonneg_left (le_of_lt hfc) (le_of_lt hΔ_pos)
    have hdiff_sum :
        dyadicMidSum a b f N - (F b - F a) =
          -(∑ j : Fin (2 ^ N),
            ((F (a + ((j.1 : ℝ) + 1) * Δ) - F (a + (j.1 : ℝ) * Δ)) -
              Δ * f (dyadicMidNode a b N j))) := by
      rw [htele]; unfold dyadicMidSum
      have hmul_in :
          ((b - a) / (2 : ℝ) ^ N) * (∑ j : Fin (2 ^ N), f (dyadicMidNode a b N j)) =
            ∑ j : Fin (2 ^ N), Δ * f (dyadicMidNode a b N j) := Finset.mul_sum _ _ _
      rw [hmul_in, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hdiff_sum, abs_neg]
    have htot :
        |∑ j : Fin (2 ^ N),
            ((F (a + ((j.1 : ℝ) + 1) * Δ) - F (a + (j.1 : ℝ) * Δ)) -
              Δ * f (dyadicMidNode a b N j))| ≤ (b - a) * η := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc
        (∑ j : Fin (2 ^ N),
            |(F (a + ((j.1 : ℝ) + 1) * Δ) - F (a + (j.1 : ℝ) * Δ)) -
              Δ * f (dyadicMidNode a b N j)|)
            ≤ ∑ _j : Fin (2 ^ N), Δ * η := Finset.sum_le_sum (fun j _ => hsub_err j)
        _ = ((2 : ℝ) ^ N) * (Δ * η) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = (b - a) * η := by
              dsimp [Δ]; have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
              field_simp [h2ne]
    have hprod : (b - a) * η = ε / 2 := by dsimp [η]; field_simp [ne_of_gt hba_pos]
    linarith


/-- **Endpoint Continuity of `cInt` on Subintervals `[a_n, b_n] ⊆ [a, b]`**:
If `a ≤ b`, `ContinuousOn f (Set.Icc a b)`, `a ≤ a_n ≤ b_n ≤ b`, `a_n → a`, and `b_n → b`, then
`cInt (a_n n) (b_n n) f → cInt a b f`. -/
theorem cInt_tendsto_subinterval {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    {an bn : ℕ → ℝ}
    (hsub : ∀ n : ℕ, a ≤ an n ∧ an n ≤ bn n ∧ bn n ≤ b)
    (ha : Filter.Tendsto an Filter.atTop (nhds a))
    (hb : Filter.Tendsto bn Filter.atTop (nhds b)) :
    Filter.Tendsto (fun n => cInt (an n) (bn n) f) Filter.atTop (nhds (cInt a b f)) := by
  -- Uniform bound `|f x| ≤ M` on compact `[a, b]`:
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine ⟨max C 0, le_max_right _ _, fun x hx => le_trans (by simpa [Real.norm_eq_abs] using hC x hx) (le_max_left _ _)⟩
  have huc : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / (2 * (M + (b - a) + 1))
  have hden_pos : 0 < M + (b - a) + 1 := by linarith [hM.1, sub_nonneg.mpr hab]
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη_pos
  set ρ : ℝ := min (δ / 3) (η / 3)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  rw [Metric.tendsto_atTop] at ha hb
  obtain ⟨Na, hNa⟩ := ha ρ hρ_pos
  obtain ⟨Nb, hNb⟩ := hb ρ hρ_pos
  refine ⟨max Na Nb, fun n hn => ?_⟩
  have han : |an n - a| < ρ := by
    simpa [Real.dist_eq] using hNa n (le_trans (le_max_left _ _) hn)
  have hbn : |bn n - b| < ρ := by
    simpa [Real.dist_eq] using hNb n (le_trans (le_max_right _ _) hn)
  obtain ⟨h1, h2, h3⟩ := hsub n
  have hsub_n : Set.Icc (an n) (bn n) ⊆ Set.Icc a b :=
    fun x hx => ⟨le_trans h1 hx.1, le_trans hx.2 h3⟩
  -- Uniform-in-N bound between `dyadicMidSum (an n) (bn n) f N` and `dyadicMidSum a b f N`:
  have hsum_diff :
      ∀ N : ℕ,
        |dyadicMidSum (an n) (bn n) f N - dyadicMidSum a b f N| ≤
          2 * ρ * M + (b - a) * η := by
    intro N
    unfold dyadicMidSum
    have hsplit :
        ((bn n - an n) / (2 : ℝ) ^ N) * (∑ j : Fin (2 ^ N), f (dyadicMidNode (an n) (bn n) N j)) -
          ((b - a) / (2 : ℝ) ^ N) * (∑ j : Fin (2 ^ N), f (dyadicMidNode a b N j)) =
        (((bn n - an n) - (b - a)) / (2 : ℝ) ^ N) *
            (∑ j : Fin (2 ^ N), f (dyadicMidNode (an n) (bn n) N j)) +
          ((b - a) / (2 : ℝ) ^ N) *
            (∑ j : Fin (2 ^ N),
              (f (dyadicMidNode (an n) (bn n) N j) - f (dyadicMidNode a b N j))) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsplit]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
      have hlen_diff : |(bn n - an n) - (b - a)| ≤ 2 * ρ := by
        have : (bn n - an n) - (b - a) = (bn n - b) - (an n - a) := by ring
        rw [this]
        exact le_trans (abs_sub _ _) (by linarith)
      have hsum_M :
          |∑ j : Fin (2 ^ N), f (dyadicMidNode (an n) (bn n) N j)| ≤ ((2 : ℝ) ^ N) * M := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc
          (∑ j : Fin (2 ^ N), |f (dyadicMidNode (an n) (bn n) N j)|)
              ≤ ∑ _j : Fin (2 ^ N), M :=
                Finset.sum_le_sum (fun j _ => hM.2 _ (hsub_n (dyadicMidNode_mem_Icc h2 N j)))
          _ = ((2 : ℝ) ^ N) * M := by simp [Finset.sum_const, nsmul_eq_mul]
      have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
      calc
        |(bn n - an n) - (b - a)| / (2 : ℝ) ^ N *
            |∑ j : Fin (2 ^ N), f (dyadicMidNode (an n) (bn n) N j)|
            ≤ (2 * ρ / (2 : ℝ) ^ N) * (((2 : ℝ) ^ N) * M) :=
              mul_le_mul (div_le_div_of_nonneg_right hlen_diff (by positivity)) hsum_M
                (abs_nonneg _) (by positivity)
        _ = 2 * ρ * M := by field_simp [h2ne]
    · rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (by positivity))]
      have hsum_η :
          |∑ j : Fin (2 ^ N),
              (f (dyadicMidNode (an n) (bn n) N j) - f (dyadicMidNode a b N j))| ≤
            ((2 : ℝ) ^ N) * η := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        have hj_le :
            ∀ j : Fin (2 ^ N),
              |f (dyadicMidNode (an n) (bn n) N j) - f (dyadicMidNode a b N j)| ≤ η := by
          intro j
          have hdist : dist (dyadicMidNode (an n) (bn n) N j) (dyadicMidNode a b N j) < δ := by
            rw [Real.dist_eq]
            unfold dyadicMidNode
            set θ : ℝ := (2 * (j.1 : ℝ) + 1) / (2 : ℝ) ^ (N + 1)
            have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
            have hθ1 : θ ≤ 1 := by
              dsimp [θ]
              rw [div_le_one (by positivity)]
              have hj1 : (j.1 : ℝ) + 1 ≤ (2 : ℝ) ^ N := by
                have : j.1 + 1 ≤ 2 ^ N := Nat.succ_le_of_lt j.2
                exact_mod_cast this
              have hp : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by rw [pow_succ]; ring
              linarith
            have hid : (an n + θ * (bn n - an n)) - (a + θ * (b - a)) =
                (1 - θ) * (an n - a) + θ * (bn n - b) := by ring
            rw [hid]
            have htri : |(1 - θ) * (an n - a) + θ * (bn n - b)| ≤
                (1 - θ) * |an n - a| + θ * |bn n - b| := by
              refine le_trans (abs_add_le _ _) ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
            have hcomb : (1 - θ) * |an n - a| + θ * |bn n - b| < ρ := by
              rcases eq_or_lt_of_le hθ0 with hθ_eq | hθ_pos
              · rw [← hθ_eq]; linarith [han]
              · have hA : (1 - θ) * |an n - a| ≤ (1 - θ) * ρ :=
                  mul_le_mul_of_nonneg_left (le_of_lt han) (by linarith)
                have hB : θ * |bn n - b| < θ * ρ :=
                  mul_lt_mul_of_pos_left hbn hθ_pos
                linarith
            have hρ_lt : ρ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
            exact lt_of_le_of_lt htri (lt_trans hcomb hρ_lt)
          have hfc := hδ _ (hsub_n (dyadicMidNode_mem_Icc h2 N j)) _ (dyadicMidNode_mem_Icc hab N j) hdist
          rw [Real.dist_eq] at hfc
          exact le_of_lt hfc
        calc
          (∑ j : Fin (2 ^ N),
              |f (dyadicMidNode (an n) (bn n) N j) - f (dyadicMidNode a b N j)|)
              ≤ ∑ _j : Fin (2 ^ N), η := Finset.sum_le_sum (fun j _ => hj_le j)
          _ = ((2 : ℝ) ^ N) * η := by simp [Finset.sum_const, nsmul_eq_mul]
      have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
      calc
        (b - a) / (2 : ℝ) ^ N *
            |∑ j : Fin (2 ^ N),
                (f (dyadicMidNode (an n) (bn n) N j) - f (dyadicMidNode a b N j))|
            ≤ ((b - a) / (2 : ℝ) ^ N) * (((2 : ℝ) ^ N) * η) :=
              mul_le_mul_of_nonneg_left hsum_η (div_nonneg (sub_nonneg.mpr hab) (by positivity))
        _ = (b - a) * η := by field_simp [h2ne]
  have hlim_le :
      |cInt (an n) (bn n) f - cInt a b f| ≤ 2 * ρ * M + (b - a) * η := by
    have ht1 := tendsto_dyadicMidSum h2 (hf.mono hsub_n)
    have ht2 := tendsto_dyadicMidSum hab hf
    exact le_of_tendsto (ht1.sub ht2).abs (Filter.Eventually.of_forall hsum_diff)
  rw [Real.dist_eq]
  have hρ_le : ρ ≤ η / 3 := min_le_right _ _
  have hbound : 2 * ρ * M + (b - a) * η < (M + (b - a) + 1) * η := by
    nlinarith [hM.1, hη_pos, hρ_le]
  have heq_η : (M + (b - a) + 1) * η = ε / 2 := by
    dsimp [η]; field_simp [ne_of_gt hden_pos]
  linarith

/-- **Fubini's Theorem for `cInt` on Compact Rectangles `[a, b] × [c, d]`**:
If `a ≤ b`, `c ≤ d`, and `F : ℝ × ℝ → ℝ` is continuous on `Set.Icc a b ×ˢ Set.Icc c d`, then
`cInt a b (fun x => cInt c d (fun y => F (x, y))) = cInt c d (fun y => cInt a b (fun x => F (x, y)))`. -/
theorem cInt_comm {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d)) :
    cInt a b (fun x => cInt c d (fun y => F (x, y))) =
      cInt c d (fun y => cInt a b (fun x => F (x, y))) := by
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d) :=
    hcomp.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  -- Continuity of the inner integrals:
  have hcont_x : ContinuousOn (fun x => cInt c d (fun y => F (x, y))) (Set.Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro x₀ hx₀ ε hε
    rcases eq_or_lt_of_le hcd with rfl | hlt_cd
    · refine ⟨1, zero_lt_one, fun x _ _ => ?_⟩
      have h0 : ∀ z : ℝ, cInt c c (fun y => F (z, y)) = 0 := by
        intro z
        have hs : dyadicMidSum c c (fun y => F (z, y)) = fun _ => 0 := by
          funext N; unfold dyadicMidSum; simp
        exact cInt_eq_of_tendsto (by rw [hs]; exact tendsto_const_nhds)
      simp [h0, hε]
    · set η : ℝ := ε / (2 * (d - c))
      have hη_pos : 0 < η := div_pos hε (by positivity [sub_pos.mpr hlt_cd])
      obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη_pos
      refine ⟨δ, hδ_pos, fun x hx hdist => ?_⟩
      rw [Real.dist_eq]
      have hfy : ∀ z ∈ Set.Icc a b, ContinuousOn (fun y => F (z, y)) (Set.Icc c d) :=
        fun z hz => hF.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨hz, hy⟩)
      rw [← cInt_sub hcd (hfy x hx) (hfy x₀ hx₀)]
      have hup : cInt c d (fun y => F (x, y) - F (x₀, y)) ≤ (d - c) * η := by
        have hc_const : (d - c) * η = cInt c d (fun _ => η) := by rw [cInt_const]; ring
        rw [hc_const]
        refine cInt_mono hcd ((hfy x hx).sub (hfy x₀ hx₀)) continuousOn_const (fun y hy => ?_)
        have hd_p : dist (x, y) (x₀, y) < δ := by simpa [Prod.dist_eq] using hdist
        have h1 := hδ (x, y) ⟨hx, hy⟩ (x₀, y) ⟨hx₀, hy⟩ hd_p
        rw [Real.dist_eq] at h1
        exact le_of_lt (lt_of_le_of_lt (le_abs_self _) h1)
      have hlo : -((d - c) * η) ≤ cInt c d (fun y => F (x, y) - F (x₀, y)) := by
        have hc_const : -((d - c) * η) = cInt c d (fun _ => -η) := by rw [cInt_const]; ring
        rw [hc_const]
        refine cInt_mono hcd continuousOn_const ((hfy x hx).sub (hfy x₀ hx₀)) (fun y hy => ?_)
        have hd_p : dist (x, y) (x₀, y) < δ := by simpa [Prod.dist_eq] using hdist
        have h1 := hδ (x, y) ⟨hx, hy⟩ (x₀, y) ⟨hx₀, hy⟩ hd_p
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).1]
      have hprod : (d - c) * η = ε / 2 := by
        dsimp [η]; field_simp [ne_of_gt (sub_pos.mpr hlt_cd)]
      rw [abs_lt]; refine ⟨by linarith, by linarith⟩
  have hcont_y : ContinuousOn (fun y => cInt a b (fun x => F (x, y))) (Set.Icc c d) := by
    rw [Metric.continuousOn_iff]
    intro y₀ hy₀ ε hε
    rcases eq_or_lt_of_le hab with rfl | hlt_ab
    · refine ⟨1, zero_lt_one, fun y _ _ => ?_⟩
      have h0 : ∀ z : ℝ, cInt a a (fun x => F (x, z)) = 0 := by
        intro z
        have hs : dyadicMidSum a a (fun x => F (x, z)) = fun _ => 0 := by
          funext N; unfold dyadicMidSum; simp
        exact cInt_eq_of_tendsto (by rw [hs]; exact tendsto_const_nhds)
      simp [h0, hε]
    · set η : ℝ := ε / (2 * (b - a))
      have hη_pos : 0 < η := div_pos hε (by positivity [sub_pos.mpr hlt_ab])
      obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη_pos
      refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
      rw [Real.dist_eq]
      have hfx : ∀ z ∈ Set.Icc c d, ContinuousOn (fun x => F (x, z)) (Set.Icc a b) :=
        fun z hz => hF.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x hx => ⟨hx, hz⟩)
      rw [← cInt_sub hab (hfx y hy) (hfx y₀ hy₀)]
      have hup : cInt a b (fun x => F (x, y) - F (x, y₀)) ≤ (b - a) * η := by
        have hc_const : (b - a) * η = cInt a b (fun _ => η) := by rw [cInt_const]; ring
        rw [hc_const]
        refine cInt_mono hab ((hfx y hy).sub (hfx y₀ hy₀)) continuousOn_const (fun x hx => ?_)
        have hd_p : dist (x, y) (x, y₀) < δ := by simpa [Prod.dist_eq] using hdist
        have h1 := hδ (x, y) ⟨hx, hy⟩ (x, y₀) ⟨hx, hy₀⟩ hd_p
        rw [Real.dist_eq] at h1
        exact le_of_lt (lt_of_le_of_lt (le_abs_self _) h1)
      have hlo : -((b - a) * η) ≤ cInt a b (fun x => F (x, y) - F (x, y₀)) := by
        have hc_const : -((b - a) * η) = cInt a b (fun _ => -η) := by rw [cInt_const]; ring
        rw [hc_const]
        refine cInt_mono hab continuousOn_const ((hfx y hy).sub (hfx y₀ hy₀)) (fun x hx => ?_)
        have hd_p : dist (x, y) (x, y₀) < δ := by simpa [Prod.dist_eq] using hdist
        have h1 := hδ (x, y) ⟨hx, hy⟩ (x, y₀) ⟨hx, hy₀⟩ hd_p
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).1]
      have hprod : (b - a) * η = ε / 2 := by
        dsimp [η]; field_simp [ne_of_gt (sub_pos.mpr hlt_ab)]
      rw [abs_lt]; refine ⟨by linarith, by linarith⟩
  -- Compare both iterated integrals against the symmetric double midpoint sum at level N:
  by_contra hne
  set gap : ℝ :=
    |cInt a b (fun x => cInt c d (fun y => F (x, y))) -
      cInt c d (fun y => cInt a b (fun x => F (x, y)))|
  have hgap_pos : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hne)
  set η : ℝ := gap / (4 * ((b - a) * (d - c) + 1))
  have hden_pos : 0 < (b - a) * (d - c) + 1 := by
    nlinarith [sub_nonneg.mpr hab, sub_nonneg.mpr hcd]
  have hη_pos : 0 < η := div_pos hgap_pos (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη_pos
  -- Choose N₀ so max(b - a, d - c) / 2^{N₀} < δ and outer Riemann sums are within gap / 4:
  have ht_xy := tendsto_dyadicMidSum hab hcont_x
  have ht_yx := tendsto_dyadicMidSum hcd hcont_y
  rw [Metric.tendsto_atTop] at ht_xy ht_yx
  obtain ⟨N₁, hN₁⟩ := ht_xy (gap / 5) (by positivity)
  obtain ⟨N₂, hN₂⟩ := ht_yx (gap / 5) (by positivity)
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℕ, (b - a + (d - c) + 1) / ((2 : ℝ) ^ N₃) < δ := by
    obtain ⟨M, hM⟩ := exists_nat_gt ((b - a + (d - c) + 1) / δ)
    refine ⟨M, ?_⟩
    have hpow : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
    have h1 : (b - a + (d - c) + 1) / δ < (2 : ℝ) ^ M := lt_trans hM hpow
    rw [div_lt_iff₀ hδ_pos] at h1
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let N : ℕ := max N₁ (max N₂ N₃)
  have hN_pow : ((2 : ℝ) ^ N₃) ≤ (2 : ℝ) ^ N := by
    have : N₃ ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
  have hΔx_lt : (b - a) / ((2 : ℝ) ^ N) < δ := by
    have h1 : (b - a) / ((2 : ℝ) ^ N) ≤ (b - a + (d - c) + 1) / ((2 : ℝ) ^ N₃) := by
      refine le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity) hN_pow) ?_
      exact div_le_div_of_nonneg_right (by linarith [sub_nonneg.mpr hcd]) (by positivity)
    exact lt_of_le_of_lt h1 hN₃
  have hΔy_lt : (d - c) / ((2 : ℝ) ^ N) < δ := by
    have h1 : (d - c) / ((2 : ℝ) ^ N) ≤ (b - a + (d - c) + 1) / ((2 : ℝ) ^ N₃) := by
      refine le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hcd) (by positivity) hN_pow) ?_
      exact div_le_div_of_nonneg_right (by linarith [sub_nonneg.mpr hab]) (by positivity)
    exact lt_of_le_of_lt h1 hN₃
  let D : ℝ :=
    ((b - a) / (2 : ℝ) ^ N) * ((d - c) / (2 : ℝ) ^ N) *
      ∑ i : Fin (2 ^ N), ∑ j : Fin (2 ^ N), F (dyadicMidNode a b N i, dyadicMidNode c d N j)
  have herr_xy :
      |dyadicMidSum a b (fun x => cInt c d (fun y => F (x, y))) N - D| ≤
        (b - a) * (d - c) * η := by
    have hD_eq :
        D = ((b - a) / (2 : ℝ) ^ N) *
          ∑ i : Fin (2 ^ N), dyadicMidSum c d (fun y => F (dyadicMidNode a b N i, y)) N := by
      dsimp [D]; unfold dyadicMidSum
      simp_rw [div_eq_mul_inv, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hD_eq]
    unfold dyadicMidSum
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (by positivity))]
    have hsum_i :
        |∑ i : Fin (2 ^ N),
            (cInt c d (fun y => F (dyadicMidNode a b N i, y)) -
              dyadicMidSum c d (fun y => F (dyadicMidNode a b N i, y)) N)| ≤
          ((2 : ℝ) ^ N) * ((d - c) * η) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hi :
          ∀ i : Fin (2 ^ N),
            |cInt c d (fun y => F (dyadicMidNode a b N i, y)) -
              dyadicMidSum c d (fun y => F (dyadicMidNode a b N i, y)) N| ≤ (d - c) * η := by
        intro i
        have hxi := dyadicMidNode_mem_Icc hab N i
        refine abs_cInt_sub_dyadicMidSum_le hcd
          (hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hxi, hy⟩))
          (le_of_lt hη_pos) N (fun y₁ hy₁ y₂ hy₂ hyy => ?_)
        have hd_p : dist (dyadicMidNode a b N i, y₁) (dyadicMidNode a b N i, y₂) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg), Real.dist_eq]
          exact lt_of_le_of_lt hyy hΔy_lt
        have h1 := hδ _ ⟨hxi, hy₁⟩ _ ⟨hxi, hy₂⟩ hd_p
        rw [Real.dist_eq] at h1
        exact le_of_lt h1
      calc
        (∑ i : Fin (2 ^ N),
            |cInt c d (fun y => F (dyadicMidNode a b N i, y)) -
              dyadicMidSum c d (fun y => F (dyadicMidNode a b N i, y)) N|)
            ≤ ∑ _i : Fin (2 ^ N), (d - c) * η := Finset.sum_le_sum (fun i _ => hi i)
        _ = ((2 : ℝ) ^ N) * ((d - c) * η) := by simp [Finset.sum_const, nsmul_eq_mul]
    have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
    calc
      (b - a) / (2 : ℝ) ^ N *
          |∑ i : Fin (2 ^ N),
              (cInt c d (fun y => F (dyadicMidNode a b N i, y)) -
                dyadicMidSum c d (fun y => F (dyadicMidNode a b N i, y)) N)|
          ≤ ((b - a) / (2 : ℝ) ^ N) * (((2 : ℝ) ^ N) * ((d - c) * η)) :=
            mul_le_mul_of_nonneg_left hsum_i (div_nonneg (sub_nonneg.mpr hab) (by positivity))
      _ = (b - a) * (d - c) * η := by field_simp [h2ne]
  have herr_yx :
      |dyadicMidSum c d (fun y => cInt a b (fun x => F (x, y))) N - D| ≤
        (b - a) * (d - c) * η := by
    have hD_eq :
        D = ((d - c) / (2 : ℝ) ^ N) *
          ∑ j : Fin (2 ^ N), dyadicMidSum a b (fun x => F (x, dyadicMidNode c d N j)) N := by
      dsimp [D]; unfold dyadicMidSum
      rw [Finset.sum_comm]
      simp_rw [div_eq_mul_inv, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
    rw [hD_eq]
    unfold dyadicMidSum
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hcd) (by positivity))]
    have hsum_j :
        |∑ j : Fin (2 ^ N),
            (cInt a b (fun x => F (x, dyadicMidNode c d N j)) -
              dyadicMidSum a b (fun x => F (x, dyadicMidNode c d N j)) N)| ≤
          ((2 : ℝ) ^ N) * ((b - a) * η) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hj :
          ∀ j : Fin (2 ^ N),
            |cInt a b (fun x => F (x, dyadicMidNode c d N j)) -
              dyadicMidSum a b (fun x => F (x, dyadicMidNode c d N j)) N| ≤ (b - a) * η := by
        intro j
        have hyj := dyadicMidNode_mem_Icc hcd N j
        refine abs_cInt_sub_dyadicMidSum_le hab
          (hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, hyj⟩))
          (le_of_lt hη_pos) N (fun x₁ hx₁ x₂ hx₂ hxx => ?_)
        have hd_p : dist (x₁, dyadicMidNode c d N j) (x₂, dyadicMidNode c d N j) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg), Real.dist_eq]
          exact lt_of_le_of_lt hxx hΔx_lt
        have h1 := hδ _ ⟨hx₁, hyj⟩ _ ⟨hx₂, hyj⟩ hd_p
        rw [Real.dist_eq] at h1
        exact le_of_lt h1
      calc
        (∑ j : Fin (2 ^ N),
            |cInt a b (fun x => F (x, dyadicMidNode c d N j)) -
              dyadicMidSum a b (fun x => F (x, dyadicMidNode c d N j)) N|)
            ≤ ∑ _j : Fin (2 ^ N), (b - a) * η := Finset.sum_le_sum (fun j _ => hj j)
        _ = ((2 : ℝ) ^ N) * ((b - a) * η) := by simp [Finset.sum_const, nsmul_eq_mul]
    have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
    calc
      (d - c) / (2 : ℝ) ^ N *
          |∑ j : Fin (2 ^ N),
              (cInt a b (fun x => F (x, dyadicMidNode c d N j)) -
                dyadicMidSum a b (fun x => F (x, dyadicMidNode c d N j)) N)|
          ≤ ((d - c) / (2 : ℝ) ^ N) * (((2 : ℝ) ^ N) * ((b - a) * η)) :=
            mul_le_mul_of_nonneg_left hsum_j (div_nonneg (sub_nonneg.mpr hcd) (by positivity))
      _ = (b - a) * (d - c) * η := by field_simp [h2ne]
  have hd1 :
      |dyadicMidSum a b (fun x => cInt c d (fun y => F (x, y))) N -
        cInt a b (fun x => cInt c d (fun y => F (x, y)))| < gap / 5 := by
    simpa [Real.dist_eq] using hN₁ N (le_max_left _ _)
  have hd2 :
      |dyadicMidSum c d (fun y => cInt a b (fun x => F (x, y))) N -
        cInt c d (fun y => cInt a b (fun x => F (x, y)))| < gap / 5 := by
    simpa [Real.dist_eq] using hN₂ N (le_trans (le_max_left _ _) (le_max_right _ _))
  have hη_bound : (b - a) * (d - c) * η < gap / 4 := by
    have : ((b - a) * (d - c) + 1) * η = gap / 4 := by
      dsimp [η]; field_simp [ne_of_gt hden_pos]
    nlinarith [hη_pos]
  have htri4 :
      gap ≤
        |dyadicMidSum a b (fun x => cInt c d (fun y => F (x, y))) N -
          cInt a b (fun x => cInt c d (fun y => F (x, y)))| +
        |dyadicMidSum a b (fun x => cInt c d (fun y => F (x, y))) N - D| +
        |dyadicMidSum c d (fun y => cInt a b (fun x => F (x, y))) N - D| +
        |dyadicMidSum c d (fun y => cInt a b (fun x => F (x, y))) N -
          cInt c d (fun y => cInt a b (fun x => F (x, y)))| := by
    set A := cInt a b (fun x => cInt c d (fun y => F (x, y)))
    set B := cInt c d (fun y => cInt a b (fun x => F (x, y)))
    set SA := dyadicMidSum a b (fun x => cInt c d (fun y => F (x, y))) N
    set SB := dyadicMidSum c d (fun y => cInt a b (fun x => F (x, y))) N
    have hid : A - B = -(SA - A) + (SA - D) - (SB - D) + (SB - B) := by ring
    dsimp [gap]
    rw [hid]
    have t1 := abs_add_le (-(SA - A) + (SA - D) - (SB - D)) (SB - B)
    have t2 := abs_sub (-(SA - A) + (SA - D)) (SB - D)
    have t3 := abs_add_le (-(SA - A)) (SA - D)
    rw [abs_neg] at t3
    linarith
  linarith

/-! ## Section 3: Parametric Continuity & Differentiation Under `SurfaceIntegralFunctional` + Chain Rules -/

/-- Tube-lemma uniform continuity slice helper on `X × Sigma` when `Sigma` is compact. -/
lemma compact_slice_uniform_nhds {X Sigma : Type*}
    [TopologicalSpace X] [TopologicalSpace Sigma] [CompactSpace Sigma]
    {F : X × Sigma → ℝ} (hF : Continuous F) (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ nhds x₀, ∀ x ∈ U, ∀ p : Sigma, |F (x, p) - F (x₀, p)| ≤ ε := by
  -- For each p : Sigma, open box U_p × V_p around (x₀, p) where |F(x, q) - F(x₀, p)| < ε / 2:
  have hbox :
      ∀ p : Sigma,
        ∃ (U : Set X) (V : Set Sigma),
          IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ p ∈ V ∧
          ∀ x ∈ U, ∀ q ∈ V, |F (x, q) - F (x₀, p)| < ε / 2 := by
    intro p
    let W : Set (X × Sigma) := {q | |F q - F (x₀, p)| < ε / 2}
    have hW_open : IsOpen W :=
      isOpen_lt (Continuous.abs (hF.sub continuous_const)) continuous_const
    have hmem : (x₀, p) ∈ W := by simp [W, half_pos hε]
    rw [isOpen_prod_iff] at hW_open
    obtain ⟨U, V, hUo, hVo, hxU, hpV, hsub⟩ := hW_open x₀ p hmem
    refine ⟨U, V, hUo, hxU, hVo, hpV, fun x hx q hq => hsub ⟨hx, hq⟩⟩
  choose U V hUo hxU hVo hpV hUV using hbox
  have hcover : (Set.univ : Set Sigma) ⊆ ⋃ p : Sigma, V p :=
    fun p _ => Set.mem_iUnion.mpr ⟨p, hpV p⟩
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover V hVo hcover
  refine ⟨⋂ p ∈ t, U p, ?_, ?_⟩
  · exact (isOpen_biInter_finset (s := t) (fun p _ => hUo p)).mem_nhds
      (Set.mem_iInter₂.mpr (fun p _ => hxU p))
  · intro x hx q
    obtain ⟨p, hpt, hqV⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ q))
    have hxUp : x ∈ U p := (Set.mem_iInter₂.mp hx) p hpt
    have h1 := hUV p x hxUp q hqV
    have h2 := hUV p x₀ (hxU p) q hqV
    have htri : |F (x, q) - F (x₀, q)| ≤ |F (x, q) - F (x₀, p)| + |F (x₀, q) - F (x₀, p)| := by
      have : F (x, q) - F (x₀, q) = (F (x, q) - F (x₀, p)) - (F (x₀, q) - F (x₀, p)) := by ring
      rw [this]; exact abs_sub _ _
    linarith

/-- **Parametric Continuity of Any `SurfaceIntegralFunctional Sigma` on Any `TopologicalSpace X`**. -/
theorem SurfaceIntegralFunctional.continuous_param {X Sigma : Type*}
    [TopologicalSpace X] [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma)
    {F : X × Sigma → ℝ} (hF : Continuous F) :
    Continuous (fun x : X =>
      I.eval (fun p : Sigma => F (x, p))
        (hF.comp (continuous_const.prodMk continuous_id))) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  set vol : ℝ := I.eval (fun _ => (1 : ℝ)) continuous_const
  have hvol_nn : 0 ≤ vol := I.nonneg_of_pointwise _ continuous_const (fun _ => zero_le_one)
  set η : ℝ := ε / (2 * (vol + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨U, hU_nhds, hU⟩ := compact_slice_uniform_nhds hF x₀ hη_pos
  filter_upwards [hU_nhds] with x hx
  rw [Real.dist_eq]
  have hcx : Continuous (fun p : Sigma => F (x, p)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hcx0 : Continuous (fun p : Sigma => F (x₀, p)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hsub_cont : Continuous (fun p : Sigma => F (x, p) - F (x₀, p)) := cont_sub hcx hcx0
  rw [← I.map_sub _ _ hcx hcx0 (hs := hsub_cont)]
  have hup :
      I.eval (fun p : Sigma => F (x, p) - F (x₀, p)) hsub_cont ≤ η * vol := by
    have h1 : η * vol = I.eval (fun _ : Sigma => η * (1 : ℝ)) (cont_const_mul η (cont_const 1)) :=
      (I.map_const_mul η (fun _ => 1) (cont_const 1) (hcf := cont_const_mul η (cont_const 1))).symm
    rw [h1]
    exact I.mono hsub_cont (cont_const_mul η (cont_const 1)) (fun p => by
      have := (abs_le.mp (hU x hx p)).2
      linarith)
  have hlo :
      -(η * vol) ≤ I.eval (fun p : Sigma => F (x, p) - F (x₀, p)) hsub_cont := by
    have h1 : -(η * vol) =
        I.eval (fun _ : Sigma => (-η) * (1 : ℝ)) (cont_const_mul (-η) (cont_const 1)) := by
      rw [I.map_const_mul (-η) (fun _ => 1) (cont_const 1)
        (hcf := cont_const_mul (-η) (cont_const 1))]; ring
    rw [h1]
    exact I.mono (cont_const_mul (-η) (cont_const 1)) hsub_cont (fun p => by
      have := (abs_le.mp (hU x hx p)).1
      linarith)
  have hbound : η * vol < ε := by
    have : (vol + 1) * η = ε / 2 := by
      dsimp [η]; field_simp [ne_of_gt (by linarith : 0 < vol + 1)]
    nlinarith [hη_pos, hvol_nn]
  rw [abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Differentiation Under Any `SurfaceIntegralFunctional Sigma` on Compact `Sigma`**. -/
theorem SurfaceIntegralFunctional.hasDerivAt_param {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma)
    {F F' : ℝ × Sigma → ℝ}
    (hF : Continuous F) (hF' : Continuous F')
    (hderiv : ∀ (t : ℝ) (p : Sigma), HasDerivAt (fun s => F (s, p)) (F' (t, p)) t)
    (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ => I.eval (fun p => F (t, p)) (hF.comp (continuous_const.prodMk continuous_id)))
      (I.eval (fun p => F' (t₀, p)) (hF'.comp (continuous_const.prodMk continuous_id)))
      t₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set vol : ℝ := I.eval (fun _ => (1 : ℝ)) continuous_const
  have hvol_nn : 0 ≤ vol := I.nonneg_of_pointwise _ continuous_const (fun _ => zero_le_one)
  set η : ℝ := ε / (2 * (vol + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨U, hU_nhds, hU⟩ := compact_slice_uniform_nhds hF' t₀ hη_pos
  rw [Metric.mem_nhds_iff] at hU_nhds
  obtain ⟨δ, hδ_pos, hball⟩ := hU_nhds
  have hnhds_ne : {h : ℝ | h ≠ 0 ∧ |h| < δ} ∈ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ := by
    rw [mem_nhdsWithin]
    refine ⟨Metric.ball 0 δ, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos, ?_⟩
    intro h ⟨hh1, hh2⟩
    exact ⟨Set.mem_compl_singleton_iff.mp hh2, by simpa [Real.dist_eq] using hh1⟩
  filter_upwards [hnhds_ne] with h ⟨hh_ne, hh_lt⟩
  rw [Real.dist_eq]
  have hct : Continuous (fun p : Sigma => F (t₀ + h, p)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hct0 : Continuous (fun p : Sigma => F (t₀, p)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hcd0 : Continuous (fun p : Sigma => F' (t₀, p)) :=
    hF'.comp (continuous_const.prodMk continuous_id)
  have hsub1 : Continuous (fun p : Sigma => F (t₀ + h, p) - F (t₀, p)) := cont_sub hct hct0
  have hmul1 : Continuous (fun p : Sigma => h⁻¹ * (F (t₀ + h, p) - F (t₀, p))) :=
    cont_const_mul h⁻¹ hsub1
  have hquot_cont :
      Continuous (fun p : Sigma => h⁻¹ * (F (t₀ + h, p) - F (t₀, p)) - F' (t₀, p)) :=
    cont_sub hmul1 hcd0
  have hlin :
      h⁻¹ • (I.eval (fun p => F (t₀ + h, p)) hct - I.eval (fun p => F (t₀, p)) hct0) -
          I.eval (fun p => F' (t₀, p)) hcd0 =
        I.eval (fun p : Sigma => h⁻¹ * (F (t₀ + h, p) - F (t₀, p)) - F' (t₀, p)) hquot_cont := by
    rw [smul_eq_mul, ← I.map_sub _ _ hct hct0 (hs := hsub1),
      ← I.map_const_mul h⁻¹ _ hsub1 (hcf := hmul1),
      ← I.map_sub _ _ hmul1 hcd0 (hs := hquot_cont)]
  rw [hlin]
  have hpt_err :
      ∀ p : Sigma, |h⁻¹ * (F (t₀ + h, p) - F (t₀, p)) - F' (t₀, p)| ≤ η := by
    intro p
    rcases lt_trichotomy h 0 with hneg | rfl | hpos
    · have hab : t₀ + h < t₀ := by linarith
      obtain ⟨c, hc, hslope⟩ :=
        exists_hasDerivAt_eq_slope (fun s => F (s, p)) (fun s => F' (s, p)) hab
          (fun s _ => (hderiv s p).continuousAt.continuousWithinAt)
          (fun s _ => hderiv s p)
      have hq : h⁻¹ * (F (t₀ + h, p) - F (t₀, p)) = F' (c, p) := by
        have hlen : t₀ - (t₀ + h) = -h := by ring
        rw [hlen] at hslope
        have : F (t₀, p) - F (t₀ + h, p) = F' (c, p) * (-h) :=
          ((eq_div_iff (neg_ne_zero.mpr hh_ne)).mp hslope).symm
        calc
          h⁻¹ * (F (t₀ + h, p) - F (t₀, p)) = h⁻¹ * (-(F' (c, p) * (-h))) := by
            congr 1; linarith
          _ = F' (c, p) := by field_simp [hh_ne]
      rw [hq]
      have hcU : c ∈ U := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        rw [abs_of_neg hneg] at hh_lt
        exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
      exact hU c hcU p
    · exact absurd rfl hh_ne
    · have hab : t₀ < t₀ + h := by linarith
      obtain ⟨c, hc, hslope⟩ :=
        exists_hasDerivAt_eq_slope (fun s => F (s, p)) (fun s => F' (s, p)) hab
          (fun s _ => (hderiv s p).continuousAt.continuousWithinAt)
          (fun s _ => hderiv s p)
      have hq : h⁻¹ * (F (t₀ + h, p) - F (t₀, p)) = F' (c, p) := by
        have hlen : (t₀ + h) - t₀ = h := by ring
        rw [hlen] at hslope
        have : F (t₀ + h, p) - F (t₀, p) = F' (c, p) * h :=
          ((eq_div_iff hh_ne).mp hslope).symm
        rw [this]; field_simp [hh_ne]
      rw [hq]
      have hcU : c ∈ U := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        rw [abs_of_pos hpos] at hh_lt
        exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
      exact hU c hcU p
  have hup :
      I.eval (fun p : Sigma => h⁻¹ * (F (t₀ + h, p) - F (t₀, p)) - F' (t₀, p)) hquot_cont ≤
        η * vol := by
    have h1 : η * vol =
        I.eval (fun _ : Sigma => η * (1 : ℝ)) (cont_const_mul η (cont_const 1)) :=
      (I.map_const_mul η (fun _ => 1) (cont_const 1) (hcf := cont_const_mul η (cont_const 1))).symm
    rw [h1]
    exact I.mono hquot_cont (cont_const_mul η (cont_const 1)) (fun p => by
      have := (abs_le.mp (hpt_err p)).2
      linarith)
  have hlo :
      -(η * vol) ≤
        I.eval (fun p : Sigma => h⁻¹ * (F (t₀ + h, p) - F (t₀, p)) - F' (t₀, p)) hquot_cont := by
    have h1 : -(η * vol) =
        I.eval (fun _ : Sigma => (-η) * (1 : ℝ)) (cont_const_mul (-η) (cont_const 1)) := by
      rw [I.map_const_mul (-η) (fun _ => 1) (cont_const 1)
        (hcf := cont_const_mul (-η) (cont_const 1))]; ring
    rw [h1]
    exact I.mono (cont_const_mul (-η) (cont_const 1)) hquot_cont (fun p => by
      have := (abs_le.mp (hpt_err p)).1
      linarith)
  have hbound : η * vol < ε := by
    have : (vol + 1) * η = ε / 2 := by
      dsimp [η]; field_simp [ne_of_gt (by linarith : 0 < vol + 1)]
    nlinarith [hη_pos, hvol_nn]
  rw [abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Affine Pullback Rule for `HasContPartialsOn`**:
Pulling back `HasContPartialsOn U F gF` along `A(z)_k = c_k + ∑ j, M_{k j} z_j` (`A(V) ⊆ U`) yields
`HasContPartialsOn V (F ∘ A) (fun z j => ∑ k, gF (A z) k * M k j)`. -/
lemma HasContPartialsOn.comp_affine {p n : ℕ}
    {V : Set (Fin p → ℝ)} {U : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF)
    (c : Fin n → ℝ) (M : Fin n → Fin p → ℝ)
    (hAV : ∀ z ∈ V, (fun k => c k + ∑ j : Fin p, M k j * z j) ∈ U) :
    HasContPartialsOn V
      (fun z => F (fun k => c k + ∑ j : Fin p, M k j * z j))
      (fun z j => ∑ k : Fin n, gF (fun r => c r + ∑ s : Fin p, M r s * z s) k * M k j) where
  grad_contOn := by
    intro j
    have hA_cont : Continuous (fun z : Fin p → ℝ => fun k : Fin n => c k + ∑ s : Fin p, M k s * z s) :=
      continuous_pi (fun k => continuous_const.add
        (continuous_finsetSum Finset.univ (fun s _ => continuous_const.mul (continuous_apply s))))
    exact continuousOn_finsetSum Finset.univ (fun k _ =>
      ((hF.grad_contOn k).comp hA_cont.continuousOn hAV).mul continuousOn_const)
  hasDerivAt_line := by
    intro z hz w
    let Az : Fin n → ℝ := fun k => c k + ∑ j : Fin p, M k j * z j
    let Mw : Fin n → ℝ := fun k => ∑ j : Fin p, M k j * w j
    have h0 := hF.hasDerivAt_line Az (hAV z hz) Mw
    have hfn :
        (fun t : ℝ => F (fun k => Az k + t * Mw k)) =
          (fun t : ℝ => F (fun k => c k + ∑ j : Fin p, M k j * (z j + t * w j))) := by
      funext t
      congr 1; funext k
      dsimp [Az, Mw]
      simp_rw [mul_add, Finset.sum_add_distrib]
      have : (∑ j : Fin p, M k j * (t * w j)) = t * (∑ j : Fin p, M k j * w j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [this]; ring
    rw [hfn] at h0
    refine h0.congr_deriv ?_
    dsimp [Az, Mw]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- **Chain Rule Along Any `C¹` Curve for `HasContPartialsOn` on an Open Set `U`**:
If `IsOpen U`, `HasContPartialsOn U F gF`, `γ t₀ ∈ U`, and `∀ k, HasDerivAt (fun t => γ t k) (γ' k) t₀`,
then `HasDerivAt (fun t => F (γ t)) (∑ k, gF (γ t₀) k * γ' k) t₀`. -/
theorem HasContPartialsOn.hasDerivAt_curve {n : ℕ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF)
    {γ : ℝ → Fin n → ℝ} {γ' : Fin n → ℝ} {t₀ : ℝ}
    (hmem : γ t₀ ∈ U)
    (hγ : ∀ k : Fin n, HasDerivAt (fun t => γ t k) (γ' k) t₀) :
    HasDerivAt (fun t => F (γ t)) (∑ k : Fin n, gF (γ t₀) k * γ' k) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU (γ t₀) hmem
  have hbox_U : ∀ z : Fin n → ℝ, (∀ k : Fin n, |z k - γ t₀ k| ≤ r / 2) → z ∈ U := by
    intro z hz
    apply hr_ball
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
    intro k
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hz k) (half_lt_self hr_pos)
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Bounds and continuity at γ t₀:
  set B : ℝ := (∑ k : Fin n, (|gF (γ t₀) k| + |γ' k| + 2)) + 1
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ k : Fin n, (|gF (γ t₀) k| + |γ' k| + 2) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  set η : ℝ := min 1 (ε / (3 * ((n : ℝ) + 1) * B))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hg_cont : ∀ k : Fin n, ∃ δg > 0, ∀ z ∈ U, dist z (γ t₀) < δg →
      |gF z k - gF (γ t₀) k| < η := by
    intro k
    have hc := hF.grad_contOn k (γ t₀) hmem
    rw [Metric.continuousWithinAt_iff] at hc
    obtain ⟨δg, hδg, h⟩ := hc η hη_pos
    exact ⟨δg, hδg, fun z hz hd => by simpa [Real.dist_eq] using h hz hd⟩
  choose δg hδg_pos hδg using hg_cont
  -- Continuity and slope convergence of each γ_k at t₀:
  have hγ_cont : ∀ k : Fin n, ∀ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      |γ (t₀ + h) k - γ t₀ k| ≤ r / 2 ∧
      (∀ j : Fin n, |γ (t₀ + h) k - γ t₀ k| < δg j) ∧
      |h⁻¹ * (γ (t₀ + h) k - γ t₀ k) - γ' k| < η := by
    intro k
    have h1 : Filter.Tendsto (fun h : ℝ => γ (t₀ + h) k) (nhds 0) (nhds (γ t₀ k)) := by
      have hc : Filter.Tendsto (fun t : ℝ => γ t k) (nhds t₀) (nhds (γ t₀ k)) :=
        (hγ k).continuousAt.tendsto
      have hadd : Filter.Tendsto (fun h : ℝ => t₀ + h) (nhds 0) (nhds t₀) := by
        simpa using (tendsto_const_nhds (x := t₀)).add (Filter.tendsto_id (x := nhds (0 : ℝ)))
      exact hc.comp hadd
    rw [Metric.tendsto_nhds] at h1
    have ev_r : ∀ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, |γ (t₀ + h) k - γ t₀ k| ≤ r / 2 := by
      filter_upwards [nhdsWithin_le_nhds (h1 (r / 2) (half_pos hr_pos))] with h hh
      rw [Real.dist_eq] at hh; exact le_of_lt hh
    have ev_dg : ∀ j : Fin n, ∀ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        |γ (t₀ + h) k - γ t₀ k| < δg j := by
      intro j
      filter_upwards [nhdsWithin_le_nhds (h1 (δg j) (hδg_pos j))] with h hh
      simpa [Real.dist_eq] using hh
    have ev_all_dg : ∀ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        ∀ j : Fin n, |γ (t₀ + h) k - γ t₀ k| < δg j :=
      Filter.eventually_all.mpr ev_dg
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp (hγ k))
    rw [Metric.tendsto_nhds] at hsl
    have ev_sl : ∀ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        |h⁻¹ * (γ (t₀ + h) k - γ t₀ k) - γ' k| < η := by
      filter_upwards [hsl η hη_pos] with h hh
      simpa [Real.dist_eq, smul_eq_mul] using hh
    filter_upwards [ev_r, ev_all_dg, ev_sl] with h a b c using ⟨a, b, c⟩
  filter_upwards [Filter.eventually_all.mpr hγ_cont] with h hh
  rw [Real.dist_eq, smul_eq_mul]
  obtain ⟨ξ, hξ_box, hξ_U, hmvt⟩ :=
    exists_coord_mvt_box hF hbox_U (y := γ (t₀ + h)) (fun k => (hh k).1)
  rw [hmvt, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm_le :
      ∀ k : Fin n,
        |h⁻¹ * (gF (ξ k) k * (γ (t₀ + h) k - γ t₀ k)) - gF (γ t₀) k * γ' k| ≤ B * η := by
    intro k
    set qk : ℝ := h⁻¹ * (γ (t₀ + h) k - γ t₀ k)
    have hrew :
        h⁻¹ * (gF (ξ k) k * (γ (t₀ + h) k - γ t₀ k)) - gF (γ t₀) k * γ' k =
          (gF (ξ k) k - gF (γ t₀) k) * qk + gF (γ t₀) k * (qk - γ' k) := by
      dsimp [qk]; ring
    rw [hrew]
    have hdist_ξ : dist (ξ k) (γ t₀) < δg k := by
      rw [dist_pi_lt_iff (hδg_pos k)]
      intro j
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hξ_box k j) ((hh j).2.1 k)
    have hg_err : |gF (ξ k) k - gF (γ t₀) k| < η := hδg k (ξ k) (hξ_U k) hdist_ξ
    have hq_err : |qk - γ' k| < η := (hh k).2.2
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have hq_abs : |qk| ≤ |γ' k| + 1 := by
      have : |qk| - |γ' k| ≤ |qk - γ' k| := abs_sub_abs_le_abs_sub qk (γ' k)
      linarith
    have htri :
        |(gF (ξ k) k - gF (γ t₀) k) * qk + gF (γ t₀) k * (qk - γ' k)| ≤
          (|qk| + |gF (γ t₀) k|) * η := by
      have h_add := abs_add_le ((gF (ξ k) k - gF (γ t₀) k) * qk) (gF (γ t₀) k * (qk - γ' k))
      rw [abs_mul (gF (ξ k) k - gF (γ t₀) k) qk, abs_mul (gF (γ t₀) k) (qk - γ' k)] at h_add
      have h1 : |gF (ξ k) k - gF (γ t₀) k| * |qk| ≤ η * |qk| :=
        mul_le_mul_of_nonneg_right (le_of_lt hg_err) (abs_nonneg _)
      have h2 : |gF (γ t₀) k| * |qk - γ' k| ≤ |gF (γ t₀) k| * η :=
        mul_le_mul_of_nonneg_left (le_of_lt hq_err) (abs_nonneg _)
      linarith
    have hB_ge : |qk| + |gF (γ t₀) k| ≤ B := by
      have hsingle :
          |gF (γ t₀) k| + |γ' k| + 2 ≤ ∑ i : Fin n, (|gF (γ t₀) i| + |γ' i| + 2) :=
        Finset.single_le_sum
          (f := fun i : Fin n => |gF (γ t₀) i| + |γ' i| + 2)
          (fun i _ => by positivity) (Finset.mem_univ k)
      dsimp [B]; linarith
    exact le_trans htri (mul_le_mul_of_nonneg_right hB_ge (le_of_lt hη_pos))
  have hsum_le :
      |∑ k : Fin n,
          (h⁻¹ * (gF (ξ k) k * (γ (t₀ + h) k - γ t₀ k)) - gF (γ t₀) k * γ' k)| ≤
        (n : ℝ) * (B * η) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      (∑ k : Fin n, |h⁻¹ * (gF (ξ k) k * (γ (t₀ + h) k - γ t₀ k)) - gF (γ t₀) k * γ' k|)
          ≤ ∑ _k : Fin n, B * η := Finset.sum_le_sum (fun k _ => hterm_le k)
      _ = (n : ℝ) * (B * η) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hη_le : η ≤ ε / (3 * ((n : ℝ) + 1) * B) := min_le_right _ _
  have hprod_lt : (n : ℝ) * (B * η) < ε := by
    have h1 : ((n : ℝ) + 1) * (B * η) ≤ ε / 3 := by
      have := mul_le_mul_of_nonneg_left hη_le
        (by positivity : 0 ≤ ((n : ℝ) + 1) * B)
      have hrhs : (((n : ℝ) + 1) * B) * (ε / (3 * ((n : ℝ) + 1) * B)) = ε / 3 := by
        have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        have hneB : B ≠ 0 := ne_of_gt hB_pos
        field_simp [hne1, hneB]
      linarith
    have h2 : (n : ℝ) * (B * η) < ((n : ℝ) + 1) * (B * η) := by
      nlinarith [mul_pos hB_pos hη_pos]
    linarith
  exact lt_of_le_of_lt hsum_le hprod_lt


/-! ## Section 4: Pointwise 1D Continuity, Derivative, and Sine Lower-Bound Helpers -/

/-- Pointwise `ContinuousOn` helpers avoiding Pi-algebra instance drift. -/
lemma contOn_pt_add {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t => f t + g t) s := hf.add hg

lemma contOn_pt_sub {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t => f t - g t) s := hf.sub hg

lemma contOn_pt_mul {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t => f t * g t) s := hf.mul hg

lemma contOn_pt_const_mul {s : Set ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f s) :
    ContinuousOn (fun t => c * f t) s := continuousOn_const.mul hf

lemma contOn_pt_pow {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f s) (n : ℕ) :
    ContinuousOn (fun t => (f t) ^ n) s := hf.pow n

/-- Pointwise `HasDerivAt` product and power helpers avoiding Pi-algebra instance drift. -/
lemma hasDerivAt_pt_mul {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u => f u * g u) (f' * g t + f t * g') t :=
  hf.mul hg

lemma hasDerivAt_pt_pow {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    ∀ n : ℕ,
      HasDerivAt (fun u => (f u) ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * (f t) ^ n * f') t
  | 0 => by simpa using hf
  | n + 1 => by
      have ih := hasDerivAt_pt_pow hf n
      have hm := hasDerivAt_pt_mul ih hf
      have hfn : (fun u => (f u) ^ (n + 1) * f u) = (fun u => (f u) ^ (n + 1 + 1)) := by
        funext u; exact (pow_succ (f u) (n + 1)).symm
      rw [hfn] at hm
      refine hm.congr_deriv ?_
      push_cast; rw [pow_succ (f t) n]; ring

/-- Lower bound `x / 2 ≤ sin x` on `[0, π / 3]` via MVT (`cos u ≥ cos (π / 3) = 1 / 2`). -/
lemma half_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 3) :
    x / 2 ≤ Real.sin x := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · let g : ℝ → ℝ := fun u => Real.sin u - u / 2
    let g' : ℝ → ℝ := fun u => Real.cos u - 1 / 2
    have hg : ∀ u ∈ Set.Icc 0 x, HasDerivAt g (g' u) u := fun u _ =>
      ((Real.hasDerivAt_sin u).sub ((hasDerivAt_id' u).div_const 2)).congr_deriv (by ring)
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope g g' hpos
        (fun u hu => (hg u hu).continuousAt.continuousWithinAt)
        (fun u hu => hg u ⟨le_of_lt hu.1, le_of_lt hu.2⟩)
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos c := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hc.1)
        (by linarith [Real.pi_pos]) (le_trans (le_of_lt hc.2) hx1)
    have hg'_nn : 0 ≤ g' c := by dsimp [g']; linarith
    rw [sub_zero] at hslope
    have hdiff : g x - g 0 = g' c * x := ((eq_div_iff (ne_of_gt hpos)).mp hslope).symm
    have hg0 : g 0 = 0 := by simp [g]
    have hgx_nn : 0 ≤ g x := by nlinarith
    dsimp [g] at hgx_nn
    linarith


end TruthMines.YauMinimalHypersurfaceEigenvalue
