import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import TruthMines.UnionClosedProtocolCeiling.CeilingConstant

/-!
# Prescribed-Mean Finite-Mixture Ceiling for Liu's Unrelaxed `C_3(P)` Protocol Criterion

Jingbo Liu (*Improving the lower bound for the union-closed sets conjecture via conditionally IID
coupling*, IEEE CISS 2024) established a one-coordinate criterion for Frankl's union-closed sets
conjecture combining protocols `Π^{(j)}` whose induced marginal-preserving laws belong to the
symmetric product convex hull `C_3(P) = cl conv {Q ⊗ Q} ∩ Couplings(P, P)`.

Upper bounds at the constant `liuCeilingConst = 0.38288525996679779...` developed in three stages:
1. **Product-relaxation and unconstrained mean-weighted ceilings**: Jiang (`arXiv:2609.08291v1`
   Proposition 4.1), Sadhu (`doi:10.5281/zenodo.22225967` Theorem 1.1), and Costa–Sadhu
   (`arXiv:2610.02295v1` Theorem 7.1) proved `liuCeilingConst` for rank-one product relaxations
   `ψ_j(x) ψ_j(y)` tested with mean-weighted right-hand side `(m(P) / m) ∫ H dP` across all laws
   `P`, while Costa–Sadhu Proposition 7.2 (`arXiv:2610.02295v1`, Section 7.2) bounded mean-constrained
   `m(P) ≥ m` product inequalities by `1 - x_c = 0.40036117239...`.
2. **Unrelaxed `C_3(P)` ceiling over all laws of mean at least `m`**: Lluis Eriksson (*The Exact
   Universal `C_3` Barrier, All-`k`-Copy Symmetric-Marginal Wall, and Non-Degeneracy Escape Phase
   Transition for Frankl's Union-Closed Sets Conjecture*, AIRR `ARR-2026-2BGYGXV08Q9WW940`, v1,
   6 Dec 2026, Section 3, Definition 3.1, Lemmas 3.2–3.3, Theorem 3.4) proved the unrelaxed
   `C_3(P)` ceiling `liuCeilingConst` (including countable mixtures of independent arities `k ≥ 2`)
   for fixed protocol mixtures tested across **all** Borel laws of mean `m(P) ≥ m`, using a first
   three-point probe `P₁(t) = m δ₁ + (1 - m)((1 - t) δ₀ + t δ_y)` of strictly larger mean
   `m + (1 - m) t y > m`.
3. **Prescribed-mean (`P.mean = m`) obstruction and mean-adaptive schedules (this module)**:
   In sequential coordinate-reveal reductions on a finite union-closed family `ℱ`, the conditional
   absence law at step `e` has known mean `μ_e = 1 - elemFreq ℱ e ≥ m` before the step's coupling
   mixture is chosen. A **mean-adaptive protocol schedule** `M(μ)` can therefore vary its arities,
   weights, and protocols with `μ = P.mean` — for instance, switching to pure two-copy independent
   sampling `w₀(μ) = 1` on every strict super-mean slice `μ > m`, which passes every strict
   super-mean probe `P₁(t)` unconditionally with factor `γ = 2 m > 1` for all `m ∈ (1/2, 1)`
   (`supermean_probe_evaded_by_adaptive_indep`), regardless of what `M(m)` chooses on the boundary
   slice `μ = m` (where, e.g., a diagonal-optimal protocol with `w₀(m) = 0` passes all two-point
   zero-diluted probes past `liuCeilingConst` up to `0.38305135...`). Likewise, protocol criteria
   restricted to exact-uniform-frequency families test only the single prescribed mean `P.mean = m`.

Because our three-point probe `threePointProbeLaw m ε = (1 - m - ε/2) δ₀ + ε δ_{1/2} + (m - ε/2) δ₁`
keeps `P.mean = m` **identically equal to `m`** for all `ε > 0` (`threePointProbeLaw_mean`), we
prove in pure-kernel Lean 4 (`liu_c_three_multi_arity_ceiling` and
`mean_adaptive_c_three_protocol_ceiling`) that for explicit **finite mixtures** combining `k`-tuple
independent union protocols (`arities : Finset ℕ`, `k ≥ 2`) with arbitrary `BernoulliProtocol`
couplings (`N : ℕ`, without requiring positive-semidefinite / conditionally-i.i.d. kernel form)
tested **solely on two-point and three-point laws of prescribed mean `P.mean = m`** over
two-component `C_3^{fin}(P)` decompositions, any valid parameter `m ∈ (0, 1)` with `γ ≥ 1` obeys
`1 - m ≤ liuCeilingConst < 38288526 / 100000000` (and strictly `1 - m < liuCeilingConst` whenever
`1 < γ`).
-/

set_option autoImplicit false

namespace TruthMines.UnionClosedProtocolCeiling

open Real Set

/-! ### Section 1: Finite probability laws, `C_3^{fin}(P)` couplings, and Bernoulli protocols -/

/-- A finitely supported probability distribution on `[0, 1]`. -/
structure FiniteProbLaw (n : ℕ) where
  w : Fin n → ℝ
  val : Fin n → ℝ
  w_nonneg : ∀ i : Fin n, 0 ≤ w i
  sum_w : ∑ i : Fin n, w i = 1
  val_mem : ∀ i : Fin n, val i ∈ Icc (0 : ℝ) 1

namespace FiniteProbLaw

/-- Expected value `m(P) = ∫ x dP(x)`. -/
def mean {n : ℕ} (P : FiniteProbLaw n) : ℝ :=
  ∑ i : Fin n, P.w i * P.val i

/-- Expected binary entropy `∫ h(x) dP(x)`. -/
noncomputable def expectedEntropy {n : ℕ} (P : FiniteProbLaw n) : ℝ :=
  ∑ i : Fin n, P.w i * binEntropy (P.val i)

/-- `k`-tuple independent union entropy `∫ h(x₁ ⋯ x_k) dP^{⊗ k}`. -/
noncomputable def indepTupleEntropy {n : ℕ} (P : FiniteProbLaw n) (k : ℕ) : ℝ :=
  ∑ v : Fin k → Fin n,
    (∏ r : Fin k, P.w (v r)) * binEntropy (∏ r : Fin k, P.val (v r))

lemma w_le_one {n : ℕ} (P : FiniteProbLaw n) (i : Fin n) : P.w i ≤ 1 := by
  rw [← P.sum_w]
  exact Finset.single_le_sum (fun j _ => P.w_nonneg j) (Finset.mem_univ i)

lemma indepTupleEntropy_two {n : ℕ} (P : FiniteProbLaw n) :
    P.indepTupleEntropy 2 =
      ∑ i : Fin n, ∑ j : Fin n, P.w i * P.w j * binEntropy (P.val i * P.val j) := by
  unfold indepTupleEntropy
  let e : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
    { toFun := fun v => (v 0, v 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun v => by
        funext r
        fin_cases r <;> rfl
      right_inv := fun p => by cases p; rfl }
  rw [Fintype.sum_equiv e _ (fun p => P.w p.1 * P.w p.2 * binEntropy (P.val p.1 * P.val p.2))]
  · rw [Fintype.sum_prod_type]
  · intro v
    simp [e, Fin.prod_univ_two]

end FiniteProbLaw

/-- A finite symmetric product mixture `ρ = ∑_{c < M} λ_c (Q_c ⊗ Q_c) ∈ C_3^{fin}(P)` having
both marginals equal to `P`. -/
structure FiniteCThreeDecomposition {n : ℕ} (P : FiniteProbLaw n) where
  numComp : ℕ
  lam : Fin numComp → ℝ
  comp : Fin numComp → Fin n → ℝ
  lam_nonneg : ∀ c : Fin numComp, 0 ≤ lam c
  sum_lam : ∑ c : Fin numComp, lam c = 1
  comp_nonneg : ∀ c : Fin numComp, ∀ i : Fin n, 0 ≤ comp c i
  sum_comp : ∀ c : Fin numComp, ∑ i : Fin n, comp c i = 1
  marginal_eq : ∀ i : Fin n, ∑ c : Fin numComp, lam c * comp c i = P.w i

namespace FiniteCThreeDecomposition

/-- Integral `∬ K(x, y) dρ(x, y)` of a bivariate kernel under `ρ ∈ C_3^{fin}(P)`. -/
def integral {n : ℕ} {P : FiniteProbLaw n} (ρ : FiniteCThreeDecomposition P)
    (K : ℝ → ℝ → ℝ) : ℝ :=
  ∑ c : Fin ρ.numComp, ρ.lam c *
    ∑ i : Fin n, ∑ j : Fin n, ρ.comp c i * ρ.comp c j * K (P.val i) (P.val j)

/-- Trivial one-component decomposition `ρ = P ⊗ P ∈ C_3^{fin}(P)`. -/
def selfProduct {n : ℕ} (P : FiniteProbLaw n) : FiniteCThreeDecomposition P where
  numComp := 1
  lam := fun _ => 1
  comp := fun _ => P.w
  lam_nonneg := fun _ => zero_le_one
  sum_lam := by simp
  comp_nonneg := fun _ => P.w_nonneg
  sum_comp := fun _ => P.sum_w
  marginal_eq := fun i => by simp

lemma mul_le_one_of_nonneg {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith

lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      rw [Finset.prod_insert ha]
      exact mul_le_one_of_nonneg (h1 a (Finset.mem_insert_self a s'))
        (Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi)))
        (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))

lemma selfProduct_integral {n : ℕ} (P : FiniteProbLaw n) (K : ℝ → ℝ → ℝ) :
    (selfProduct P).integral K =
      ∑ i : Fin n, ∑ j : Fin n, P.w i * P.w j * K (P.val i) (P.val j) := by
  unfold integral selfProduct
  rw [Fin.sum_univ_one, one_mul]

/-- Positive-correlation lemma (Liu 2024; Costa–Sadhu Lemma 2.3): every rank-one product minorant
`K(x, y) ≥ ψ(x) ψ(y)` integrates to at least `(∫ ψ dP)^2` over every `ρ ∈ C_3^{fin}(P)`. -/
lemma sq_expectation_le_integral {n : ℕ} {P : FiniteProbLaw n}
    (ρ : FiniteCThreeDecomposition P) {K : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hminor : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ψ x * ψ y ≤ K x y) :
    (∑ i : Fin n, P.w i * ψ (P.val i)) ^ 2 ≤ ρ.integral K := by
  let mComp : Fin ρ.numComp → ℝ := fun c => ∑ i : Fin n, ρ.comp c i * ψ (P.val i)
  have havg : ∑ i : Fin n, P.w i * ψ (P.val i) = ∑ c : Fin ρ.numComp, ρ.lam c * mComp c := by
    dsimp [mComp]
    simp_rw [← ρ.marginal_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have hjensen :
      (∑ c : Fin ρ.numComp, ρ.lam c * mComp c) ^ 2 ≤
        ∑ c : Fin ρ.numComp, ρ.lam c * (mComp c) ^ 2 := by
    let μ := ∑ c : Fin ρ.numComp, ρ.lam c * mComp c
    have hvar_nn : 0 ≤ ∑ c : Fin ρ.numComp, ρ.lam c * (mComp c - μ) ^ 2 :=
      Finset.sum_nonneg (fun c _ => mul_nonneg (ρ.lam_nonneg c) (sq_nonneg _))
    have hvar_eq :
        ∑ c : Fin ρ.numComp, ρ.lam c * (mComp c - μ) ^ 2 =
          (∑ c : Fin ρ.numComp, ρ.lam c * (mComp c) ^ 2) - μ ^ 2 := by
      have hexp :
          ∑ c : Fin ρ.numComp, ρ.lam c * (mComp c - μ) ^ 2 =
            (∑ c : Fin ρ.numComp, ρ.lam c * (mComp c) ^ 2) -
              2 * μ * (∑ c : Fin ρ.numComp, ρ.lam c * mComp c) +
              μ ^ 2 * (∑ c : Fin ρ.numComp, ρ.lam c) := by
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hexp, ρ.sum_lam]
      dsimp [μ]
      ring
    linarith
  have hcomp_le : ∀ c : Fin ρ.numComp,
      (mComp c) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, ρ.comp c i * ρ.comp c j * K (P.val i) (P.val j) := by
    intro c
    have hsq : (mComp c) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          ρ.comp c i * ρ.comp c j * (ψ (P.val i) * ψ (P.val j)) := by
      dsimp [mComp]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [hsq]
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    exact mul_le_mul_of_nonneg_left
      (hminor (P.val i) (P.val_mem i) (P.val j) (P.val_mem j))
      (mul_nonneg (ρ.comp_nonneg c i) (ρ.comp_nonneg c j))
  rw [havg]
  refine le_trans hjensen ?_
  unfold integral
  exact Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (hcomp_le c) (ρ.lam_nonneg c))

end FiniteCThreeDecomposition

/-- A Bernoulli coupling protocol `Π = (Π_{s, t})_{(s, t) ∈ [0, 1]^2}` in the sense of Liu
(Definition 1): for each `(s, t) ∈ [0, 1]^2`, the four joint outcome probabilities of a coupling
of `Ber(s)` and `Ber(t)` on `{0, 1}^2`. -/
structure BernoulliProtocol where
  pZeroZero : ℝ → ℝ → ℝ
  pZeroOne : ℝ → ℝ → ℝ
  pOneZero : ℝ → ℝ → ℝ
  pOneOne : ℝ → ℝ → ℝ
  nonneg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    0 ≤ pZeroZero s t ∧ 0 ≤ pZeroOne s t ∧ 0 ≤ pOneZero s t ∧ 0 ≤ pOneOne s t
  first_marginal_one : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    pOneZero s t + pOneOne s t = s
  second_marginal_one : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    pZeroOne s t + pOneOne s t = t
  total_mass : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    pZeroZero s t + pZeroOne s t + pOneZero s t + pOneOne s t = 1

namespace BernoulliProtocol

/-- Complemented union-bit entropy kernel `K_Π(x, y) = h(Π_{1-x, 1-y}(0, 0))`. -/
noncomputable def kernel (prot : BernoulliProtocol) (x y : ℝ) : ℝ :=
  binEntropy (prot.pZeroZero (1 - x) (1 - y))

lemma pZeroZero_mem_Icc (prot : BernoulliProtocol) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    prot.pZeroZero (1 - x) (1 - y) ∈ Icc (0 : ℝ) 1 := by
  have hs : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have ht : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hnn := prot.nonneg (1 - x) hs (1 - y) ht
  have htot := prot.total_mass (1 - x) hs (1 - y) ht
  exact ⟨hnn.1, by linarith⟩

lemma kernel_nonneg (prot : BernoulliProtocol) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ prot.kernel x y := by
  have hm := prot.pZeroZero_mem_Icc hx hy
  exact binEntropy_nonneg hm.1 hm.2

lemma kernel_le_log_two (prot : BernoulliProtocol) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    prot.kernel x y ≤ Real.log 2 := by
  have hm := prot.pZeroZero_mem_Icc hx hy
  exact binEntropy_le_log_two hm.1 hm.2

/-- Universal left-boundary vanishing: when `x = 0` (`s = 1`), the first Bernoulli bit is `1` a.s.,
so the union bit is `1` a.s., forcing `Π_{1, 1-y}(0, 0) = 0` and `K_Π(0, y) = 0`. -/
lemma kernel_zero_left (prot : BernoulliProtocol) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    prot.kernel 0 y = 0 := by
  have hs : (1 : ℝ) - 0 ∈ Icc (0 : ℝ) 1 := by norm_num
  have ht : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hnn := prot.nonneg (1 - 0) hs (1 - y) ht
  have hm1 := prot.first_marginal_one (1 - 0) hs (1 - y) ht
  have htot := prot.total_mass (1 - 0) hs (1 - y) ht
  have hp0 : prot.pZeroZero (1 - 0) (1 - y) = 0 := by linarith
  unfold kernel
  rw [hp0, binEntropy_zero]

/-- Universal right-boundary vanishing: `K_Π(x, 0) = 0` for all `x ∈ [0, 1]`. -/
lemma kernel_zero_right (prot : BernoulliProtocol) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    prot.kernel x 0 = 0 := by
  have hs : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have ht : (1 : ℝ) - 0 ∈ Icc (0 : ℝ) 1 := by norm_num
  have hnn := prot.nonneg (1 - x) hs (1 - 0) ht
  have hm2 := prot.second_marginal_one (1 - x) hs (1 - 0) ht
  have htot := prot.total_mass (1 - x) hs (1 - 0) ht
  have hp0 : prot.pZeroZero (1 - x) (1 - 0) = 0 := by linarith
  unfold kernel
  rw [hp0, binEntropy_zero]

/-- Universal upper-corner vanishing: `K_Π(1, 1) = h(1) = 0`. -/
lemma kernel_one_one (prot : BernoulliProtocol) :
    prot.kernel 1 1 = 0 := by
  have hs : (1 : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := by norm_num
  have hnn := prot.nonneg (1 - 1) hs (1 - 1) hs
  have hm1 := prot.first_marginal_one (1 - 1) hs (1 - 1) hs
  have hm2 := prot.second_marginal_one (1 - 1) hs (1 - 1) hs
  have htot := prot.total_mass (1 - 1) hs (1 - 1) hs
  have hp1 : prot.pZeroZero (1 - 1) (1 - 1) = 1 := by linarith
  unfold kernel
  rw [hp1, binEntropy_one]

end BernoulliProtocol

/-! ### Section 2: Three-point `{0, 1/2, 1}` and two-point `{0, x}` exact-mean-`m` adversaries -/

/-- Three-point probability law `P_ε = (1 - m - ε/2) δ_0 + ε δ_{1/2} + (m - ε/2) δ_1` of exact
mean `m`. -/
noncomputable def threePointProbeLaw (m ε : ℝ) (hε0 : 0 ≤ ε) (h1 : ε / 2 ≤ m) (h2 : ε / 2 ≤ 1 - m) :
    FiniteProbLaw 3 where
  w := ![1 - m - ε / 2, ε, m - ε / 2]
  val := ![0, 1 / 2, 1]
  w_nonneg := fun i => by
    fin_cases i <;> dsimp <;> linarith
  sum_w := by
    simp [Fin.sum_univ_three]
    ring
  val_mem := fun i => by
    fin_cases i <;> dsimp <;> constructor <;> norm_num

lemma threePointProbeLaw_mean (m ε : ℝ) (hε0 : 0 ≤ ε) (h1 : ε / 2 ≤ m) (h2 : ε / 2 ≤ 1 - m) :
    (threePointProbeLaw m ε hε0 h1 h2).mean = m := by
  simp [FiniteProbLaw.mean, threePointProbeLaw, Fin.sum_univ_three]
  ring

lemma threePointProbeLaw_expectedEntropy (m ε : ℝ)
    (hε0 : 0 ≤ ε) (h1 : ε / 2 ≤ m) (h2 : ε / 2 ≤ 1 - m) :
    (threePointProbeLaw m ε hε0 h1 h2).expectedEntropy = ε * Real.log 2 := by
  unfold FiniteProbLaw.expectedEntropy threePointProbeLaw
  rw [Fin.sum_univ_three]
  dsimp
  rw [binEntropy_zero, binEntropy_half, binEntropy_one]
  ring

/-- Explicit two-component `C_3^{fin}(P_ε)` coupling
`ρ_ε = (m - ε/2) δ_1^{⊗ 2} + (1 - m + ε/2) ((1 - θ_ε) δ_0 + θ_ε δ_{1/2})^{⊗ 2}`,
which eliminates all `O(ε)` cross-terms `(1, 1/2)` and `(1/2, 1)` for every Bernoulli protocol. -/
noncomputable def threePointAdversaryCThree (m ε : ℝ)
    (hε0 : 0 ≤ ε) (h1 : ε / 2 ≤ m) (h2 : ε / 2 ≤ 1 - m) (hm1 : m < 1) :
    FiniteCThreeDecomposition (threePointProbeLaw m ε hε0 h1 h2) where
  numComp := 2
  lam := ![m - ε / 2, 1 - m + ε / 2]
  comp := fun c =>
    if c = 0 then ![0, 0, 1]
    else ![(1 - m - ε / 2) / (1 - m + ε / 2), ε / (1 - m + ε / 2), 0]
  lam_nonneg := fun c => by
    fin_cases c <;> dsimp <;> linarith
  sum_lam := by
    rw [Fin.sum_univ_two]
    dsimp
    ring
  comp_nonneg := fun c i => by
    have hden : 0 < 1 - m + ε / 2 := by linarith
    fin_cases c <;> fin_cases i <;> dsimp
    · norm_num
    · norm_num
    · norm_num
    · exact div_nonneg (by linarith) (le_of_lt hden)
    · exact div_nonneg hε0 (le_of_lt hden)
    · norm_num
  sum_comp := fun c => by
    have hden : 1 - m + ε / 2 ≠ 0 := by linarith
    fin_cases c
    · rw [Fin.sum_univ_three]
      dsimp
      ring
    · rw [Fin.sum_univ_three]
      dsimp
      field_simp [hden]
      ring
  marginal_eq := fun i => by
    have hden : 1 - m + ε / 2 ≠ 0 := by linarith
    fin_cases i
    · rw [Fin.sum_univ_two]
      dsimp [threePointProbeLaw]
      field_simp [hden]
      ring
    · rw [Fin.sum_univ_two]
      dsimp [threePointProbeLaw]
      field_simp [hden]
      ring
    · rw [Fin.sum_univ_two]
      dsimp [threePointProbeLaw]
      ring

/-- Every Bernoulli protocol integrates to `O(ε^2)` (at most `ε^2 ln 2 / (1 - m)`) under
`threePointAdversaryCThree m ε`. -/
lemma threePointAdversaryCThree_integral_le (prot : BernoulliProtocol) (m ε : ℝ)
    (hε0 : 0 ≤ ε) (h1 : ε / 2 ≤ m) (h2 : ε / 2 ≤ 1 - m) (hm1 : m < 1) :
    (threePointAdversaryCThree m ε hε0 h1 h2 hm1).integral prot.kernel ≤
      ε ^ 2 * Real.log 2 / (1 - m) := by
  have hden_pos : 0 < 1 - m + ε / 2 := by linarith
  have hden_ne : 1 - m + ε / 2 ≠ 0 := ne_of_gt hden_pos
  have h1m_pos : 0 < 1 - m := by linarith
  have hk00 : prot.kernel 0 0 = 0 := prot.kernel_zero_left ⟨by norm_num, by norm_num⟩
  have hk0h : prot.kernel 0 (1 / 2) = 0 := prot.kernel_zero_left ⟨by norm_num, by norm_num⟩
  have hkh0 : prot.kernel (1 / 2) 0 = 0 := prot.kernel_zero_right ⟨by norm_num, by norm_num⟩
  have hk01 : prot.kernel 0 1 = 0 := prot.kernel_zero_left ⟨by norm_num, by norm_num⟩
  have hk10 : prot.kernel 1 0 = 0 := prot.kernel_zero_right ⟨by norm_num, by norm_num⟩
  have hk11 : prot.kernel 1 1 = 0 := prot.kernel_one_one
  have hkhh : prot.kernel (1 / 2) (1 / 2) ≤ Real.log 2 :=
    prot.kernel_le_log_two ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have heval :
      (threePointAdversaryCThree m ε hε0 h1 h2 hm1).integral prot.kernel =
        (ε ^ 2 / (1 - m + ε / 2)) * prot.kernel (1 / 2) (1 / 2) := by
    unfold FiniteCThreeDecomposition.integral threePointAdversaryCThree threePointProbeLaw
    rw [Fin.sum_univ_two]
    dsimp
    simp only [Fin.sum_univ_three]
    dsimp
    rw [hk00, hk0h, hkh0, hk01, hk10, hk11]
    field_simp [hden_ne]
    ring
  rw [heval]
  have hstep1 :
      (ε ^ 2 / (1 - m + ε / 2)) * prot.kernel (1 / 2) (1 / 2) ≤
        (ε ^ 2 / (1 - m + ε / 2)) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hkhh (div_nonneg (sq_nonneg ε) (le_of_lt hden_pos))
  have hstep2 :
      (ε ^ 2 / (1 - m + ε / 2)) * Real.log 2 ≤ ε ^ 2 * Real.log 2 / (1 - m) := by
    rw [mul_comm (ε ^ 2 / _) _, mul_div_assoc', mul_comm (Real.log 2) (ε ^ 2)]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (sq_nonneg ε) (le_of_lt (Real.log_pos (by norm_num))))
      h1m_pos (by linarith)
  exact le_trans hstep1 hstep2

/-- Tuple in `Fin k → Fin 3` taking value `1` (support point `1/2`) at `r₀` and `2` (support
point `1`) elsewhere. -/
private def singleHalfTuple (k : ℕ) (r₀ : Fin k) : Fin k → Fin 3 :=
  fun r => if r = r₀ then 1 else 2

private lemma singleHalfTuple_injective (k : ℕ) : Function.Injective (singleHalfTuple k) := by
  intro r₁ r₂ heq
  by_contra hne
  have hval := congrFun heq r₁
  simp [singleHalfTuple, hne] at hval

/-- Multi-arity independent union entropy upper bound on `threePointProbeLaw m ε`:
`P_ε.indepTupleEntropy k ≤ k m^(k - 1) ε ln 2 + 3^k ε^2 ln 2`. -/
lemma threePointProbeLaw_indepTupleEntropy_le {k : ℕ} (_hk : 2 ≤ k) (m ε : ℝ)
    (_hm0 : 0 < m) (hε0 : 0 ≤ ε) (h1 : ε / 2 ≤ m) (h2 : ε / 2 ≤ 1 - m) :
    (threePointProbeLaw m ε hε0 h1 h2).indepTupleEntropy k ≤
      (k : ℝ) * m ^ (k - 1) * ε * Real.log 2 + (3 : ℝ) ^ k * ε ^ 2 * Real.log 2 := by
  let P := threePointProbeLaw m ε hε0 h1 h2
  let f : (Fin k → Fin 3) → ℝ := fun v =>
    (∏ r : Fin k, P.w (v r)) * binEntropy (∏ r : Fin k, P.val (v r))
  let S₁ : Finset (Fin k → Fin 3) := Finset.univ.image (singleHalfTuple k)
  change ∑ v : Fin k → Fin 3, f v ≤ _
  rw [← Finset.sum_sdiff (Finset.subset_univ S₁)]
  have hln2_nn : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  -- Part 1: Sum over the `k` single-`1/2` tuples `S₁`.
  have hS₁ : ∑ v ∈ S₁, f v ≤ (k : ℝ) * m ^ (k - 1) * ε * Real.log 2 := by
    rw [Finset.sum_image (fun a _ b _ hab => singleHalfTuple_injective k hab)]
    have hterm : ∀ r₀ : Fin k, f (singleHalfTuple k r₀) ≤ m ^ (k - 1) * ε * Real.log 2 := by
      intro r₀
      dsimp [f]
      have hval_prod : ∏ r : Fin k, P.val (singleHalfTuple k r₀ r) = 1 / 2 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        have hhead : P.val (singleHalfTuple k r₀ r₀) = 1 / 2 := by
          simp [P, threePointProbeLaw, singleHalfTuple]
        have hrest : ∏ r ∈ Finset.univ.erase r₀, P.val (singleHalfTuple k r₀ r) = 1 := by
          refine Finset.prod_eq_one (fun r hr => ?_)
          have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
          simp [P, threePointProbeLaw, singleHalfTuple, hne]
        rw [hhead, hrest, mul_one]
      have hw_prod : ∏ r : Fin k, P.w (singleHalfTuple k r₀ r) ≤ ε * m ^ (k - 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        have hhead : P.w (singleHalfTuple k r₀ r₀) = ε := by
          simp [P, threePointProbeLaw, singleHalfTuple]
        have hrest : ∏ r ∈ Finset.univ.erase r₀, P.w (singleHalfTuple k r₀ r) =
            (m - ε / 2) ^ (k - 1) := by
          have hcongr : ∏ r ∈ Finset.univ.erase r₀, P.w (singleHalfTuple k r₀ r) =
              ∏ _r ∈ Finset.univ.erase r₀, (m - ε / 2) := by
            refine Finset.prod_congr rfl (fun r hr => ?_)
            have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
            simp [P, threePointProbeLaw, singleHalfTuple, hne]
          rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r₀),
            Finset.card_univ, Fintype.card_fin]
        rw [hhead, hrest]
        have hpow : (m - ε / 2) ^ (k - 1) ≤ m ^ (k - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith) (k - 1)
        exact mul_le_mul_of_nonneg_left hpow hε0
      rw [hval_prod, binEntropy_half]
      have hmul := mul_le_mul_of_nonneg_right hw_prod hln2_nn
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun r₀ _ => hterm r₀)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
  -- Part 2: Sum over all remaining tuples `Finset.univ \ S₁`.
  have hrem : ∑ v ∈ Finset.univ \ S₁, f v ≤ (3 : ℝ) ^ k * ε ^ 2 * Real.log 2 := by
    have hpoint : ∀ v ∈ Finset.univ \ S₁, f v ≤ ε ^ 2 * Real.log 2 := by
      intro v hv
      rw [Finset.mem_sdiff] at hv
      by_cases hzero : ∃ r : Fin k, v r = 0
      · rcases hzero with ⟨r, hr0⟩
        have hp0 : ∏ r' : Fin k, P.val (v r') = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r) (by simp [P, threePointProbeLaw, hr0])
        dsimp [f]
        rw [hp0, binEntropy_zero, mul_zero]
        positivity
      · push Not at hzero
        let ones : Finset (Fin k) := Finset.univ.filter (fun r => v r = 1)
        have h12 : ∀ r : Fin k, v r = 1 ∨ v r = 2 := by
          intro r
          have hne0 := hzero r
          match v r, hne0 with
          | ⟨0, _⟩, h => exact absurd rfl h
          | ⟨1, _⟩, _ => exact Or.inl rfl
          | ⟨2, _⟩, _ => exact Or.inr rfl
        rcases Nat.lt_trichotomy ones.card 1 with hlt1 | heq1 | hgt1
        · have hc0 : ones.card = 0 := by omega
          rw [Finset.card_eq_zero] at hc0
          have hall2 : ∀ r : Fin k, v r = 2 := by
            intro r
            rcases h12 r with h1' | h2'
            · exfalso
              have hmem : r ∈ ones := Finset.mem_filter.mpr ⟨Finset.mem_univ r, h1'⟩
              rw [hc0] at hmem
              exact Finset.notMem_empty r hmem
            · exact h2'
          have hp1 : ∏ r : Fin k, P.val (v r) = 1 :=
            Finset.prod_eq_one (fun r _ => by simp [P, threePointProbeLaw, hall2 r])
          dsimp [f]
          rw [hp1, binEntropy_one, mul_zero]
          positivity
        · exfalso
          rw [Finset.card_eq_one] at heq1
          rcases heq1 with ⟨r₀, hr₀⟩
          have hv_eq : v = singleHalfTuple k r₀ := by
            funext r
            unfold singleHalfTuple
            by_cases hrr : r = r₀
            · subst hrr
              simp only [↓reduceIte]
              have hmem : r ∈ ones := by rw [hr₀]; exact Finset.mem_singleton_self r
              exact (Finset.mem_filter.mp hmem).2
            · simp only [hrr, ↓reduceIte]
              rcases h12 r with h1' | h2'
              · have hmem : r ∈ ones := Finset.mem_filter.mpr ⟨Finset.mem_univ r, h1'⟩
                rw [hr₀, Finset.mem_singleton] at hmem
                exact absurd hmem hrr
              · exact h2'
          exact hv.2 (Finset.mem_image.mpr ⟨r₀, Finset.mem_univ r₀, hv_eq.symm⟩)
        · rw [Finset.one_lt_card] at hgt1
          rcases hgt1 with ⟨r₁, hr₁, r₂, hr₂, hne12⟩
          have hv1 : v r₁ = 1 := (Finset.mem_filter.mp hr₁).2
          have hv2 : v r₂ = 1 := (Finset.mem_filter.mp hr₂).2
          have hw_le : ∏ r : Fin k, P.w (v r) ≤ ε ^ 2 := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁)]
            have hr₂_mem : r₂ ∈ Finset.univ.erase r₁ :=
              Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ r₂⟩
            rw [← Finset.mul_prod_erase (Finset.univ.erase r₁) _ hr₂_mem]
            have hrest_le :
                ∏ r ∈ (Finset.univ.erase r₁).erase r₂, P.w (v r) ≤ 1 :=
              FiniteCThreeDecomposition.prod_le_one_of_nonneg _ _
                (fun r _ => P.w_nonneg (v r)) (fun r _ => P.w_le_one (v r))
            have hw1 : P.w (v r₁) = ε := by simp [P, threePointProbeLaw, hv1]
            have hw2 : P.w (v r₂) = ε := by simp [P, threePointProbeLaw, hv2]
            rw [hw1, hw2]
            have hmul := mul_le_mul_of_nonneg_left hrest_le hε0
            have hmul2 := mul_le_mul_of_nonneg_left hmul hε0
            linarith
          have hval_nn : 0 ≤ ∏ r : Fin k, P.val (v r) :=
            Finset.prod_nonneg (fun r _ => (P.val_mem (v r)).1)
          have hval_le1 : ∏ r : Fin k, P.val (v r) ≤ 1 :=
            FiniteCThreeDecomposition.prod_le_one_of_nonneg _ _
              (fun r _ => (P.val_mem (v r)).1) (fun r _ => (P.val_mem (v r)).2)
          have hent_le : binEntropy (∏ r : Fin k, P.val (v r)) ≤ Real.log 2 :=
            binEntropy_le_log_two hval_nn hval_le1
          have hent_nn : 0 ≤ binEntropy (∏ r : Fin k, P.val (v r)) :=
            binEntropy_nonneg hval_nn hval_le1
          dsimp [f]
          exact mul_le_mul hw_le hent_le hent_nn (sq_nonneg ε)
    have hsum := Finset.sum_le_sum hpoint
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : ((Finset.univ \ S₁).card : ℝ) ≤ (3 : ℝ) ^ k := by
      have hle : (Finset.univ \ S₁).card ≤ (Finset.univ : Finset (Fin k → Fin 3)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      have huniv : (Finset.univ : Finset (Fin k → Fin 3)).card = 3 ^ k := by
        simp [Fintype.card_pi, Fintype.card_fin]
      rw [huniv] at hle
      exact_mod_cast hle
    have hmul := mul_le_mul_of_nonneg_right hcard (mul_nonneg (sq_nonneg ε) hln2_nn)
    linarith
  linarith

/-- Two-point probability law `P_x = (1 - m / x) δ_0 + (m / x) δ_x` of exact mean `m`
(`0 < m ≤ x ≤ 1`). -/
noncomputable def twoPointExactMeanLaw (m x : ℝ)
    (hm0 : 0 < m) (hmx : m ≤ x) (hx1 : x ≤ 1) : FiniteProbLaw 2 where
  w := ![1 - m / x, m / x]
  val := ![0, x]
  w_nonneg := fun i => by
    have hx0 : 0 < x := lt_of_lt_of_le hm0 hmx
    have hdiv_le : m / x ≤ 1 := (div_le_one hx0).mpr hmx
    have hdiv_nn : 0 ≤ m / x := div_nonneg (le_of_lt hm0) (le_of_lt hx0)
    fin_cases i <;> dsimp <;> linarith
  sum_w := by
    simp [Fin.sum_univ_two]
  val_mem := fun i => by
    have hx0 : 0 < x := lt_of_lt_of_le hm0 hmx
    fin_cases i <;> dsimp
    · exact ⟨le_refl 0, zero_le_one⟩
    · exact ⟨le_of_lt hx0, hx1⟩

lemma twoPointExactMeanLaw_mean (m x : ℝ) (hm0 : 0 < m) (hmx : m ≤ x) (hx1 : x ≤ 1) :
    (twoPointExactMeanLaw m x hm0 hmx hx1).mean = m := by
  have hx_ne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hm0 hmx)
  unfold FiniteProbLaw.mean twoPointExactMeanLaw
  rw [Fin.sum_univ_two]
  dsimp
  rw [mul_zero, zero_add]
  exact div_mul_cancel₀ m hx_ne

lemma twoPointExactMeanLaw_expectedEntropy (m x : ℝ)
    (hm0 : 0 < m) (hmx : m ≤ x) (hx1 : x ≤ 1) :
    (twoPointExactMeanLaw m x hm0 hmx hx1).expectedEntropy = (m / x) * binEntropy x := by
  simp [FiniteProbLaw.expectedEntropy, twoPointExactMeanLaw, Fin.sum_univ_two]

lemma twoPointExactMeanLaw_indepTupleEntropy {k : ℕ} (_hk : 1 ≤ k) (m x : ℝ)
    (hm0 : 0 < m) (hmx : m ≤ x) (hx1 : x ≤ 1) :
    (twoPointExactMeanLaw m x hm0 hmx hx1).indepTupleEntropy k =
      (m / x) ^ k * binEntropy (x ^ k) := by
  unfold FiniteProbLaw.indepTupleEntropy
  let P := twoPointExactMeanLaw m x hm0 hmx hx1
  change ∑ v : Fin k → Fin 2,
    (∏ r : Fin k, P.w (v r)) * binEntropy (∏ r : Fin k, P.val (v r)) = _
  rw [Finset.sum_eq_single (fun _ : Fin k => (1 : Fin 2))]
  · simp [P, twoPointExactMeanLaw, div_pow]
  · intro v _ hv
    have hex0 : ∃ r : Fin k, v r = 0 := by
      by_contra hall
      push Not at hall
      apply hv
      funext r
      have hne := hall r
      match v r, hne with
      | ⟨0, _⟩, h => exact absurd rfl h
      | ⟨1, _⟩, _ => rfl
    rcases hex0 with ⟨r, hr0⟩
    have hp0 : ∏ r' : Fin k, P.val (v r') = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [P, twoPointExactMeanLaw, hr0])
    rw [hp0, binEntropy_zero, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

lemma twoPointExactMeanLaw_selfProduct_integral_le (prot : BernoulliProtocol) (m x : ℝ)
    (hm0 : 0 < m) (hmx : m ≤ x) (hx1 : x ≤ 1) :
    (FiniteCThreeDecomposition.selfProduct (twoPointExactMeanLaw m x hm0 hmx hx1)).integral
        prot.kernel ≤
      (m / x) ^ 2 * Real.log 2 := by
  rw [FiniteCThreeDecomposition.selfProduct_integral]
  let P := twoPointExactMeanLaw m x hm0 hmx hx1
  have hx0 : 0 ≤ x := le_of_lt (lt_of_lt_of_le hm0 hmx)
  have hk00 : prot.kernel 0 0 = 0 := prot.kernel_zero_left ⟨le_refl 0, zero_le_one⟩
  have hk0x : prot.kernel 0 x = 0 := prot.kernel_zero_left ⟨hx0, hx1⟩
  have hkx0 : prot.kernel x 0 = 0 := prot.kernel_zero_right ⟨hx0, hx1⟩
  have hkxx : prot.kernel x x ≤ Real.log 2 := prot.kernel_le_log_two ⟨hx0, hx1⟩ ⟨hx0, hx1⟩
  rw [Fin.sum_univ_two]
  dsimp [P, twoPointExactMeanLaw]
  simp only [Fin.sum_univ_two]
  dsimp
  rw [hk00, hk0x, hkx0]
  have hrew :
      (1 - m / x) * (1 - m / x) * 0 + (1 - m / x) * (m / x) * 0 +
          ((m / x) * (1 - m / x) * 0 + (m / x) * (m / x) * prot.kernel x x) =
        (m / x) ^ 2 * prot.kernel x x := by ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hkxx (sq_nonneg _)

/-! ### Section 3: Multi-arity slope domination and the universal `C_3^{fin}(P)` ceiling theorem -/

/-- For `0 ≤ m ≤ 2 / 3` and every arity `k ≥ 2`, `k m^(k - 1) ≤ 2 m`, with strict inequality for
all `k ≥ 3` when `0 < m < 2 / 3`. -/
lemma arity_mul_pow_le_two_mul {m : ℝ} (hm0 : 0 ≤ m) (hm_two_thirds : m ≤ 2 / 3) :
    ∀ {k : ℕ}, 2 ≤ k → (k : ℝ) * m ^ (k - 1) ≤ 2 * m := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      norm_num
  | succ j hj ih =>
      have hj_two : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
      rw [hsub, pow_succ]
      have hratio : ((j + 1 : ℕ) : ℝ) * m ≤ (j : ℝ) := by
        push_cast
        nlinarith
      have hpow_nn : 0 ≤ m ^ (j - 1) := pow_nonneg hm0 _
      calc
        ((j + 1 : ℕ) : ℝ) * (m ^ (j - 1) * m)
            = (((j + 1 : ℕ) : ℝ) * m) * m ^ (j - 1) := by ring
        _ ≤ (j : ℝ) * m ^ (j - 1) := mul_le_mul_of_nonneg_right hratio hpow_nn
        _ ≤ 2 * m := ih

/-- Pointwise multi-arity domination at any `x ∈ [m, 1)` with `x^2 ≤ 1 / 2` and `0 < m ≤ 2 / 3`:
higher-arity independent unions (`k ≥ 3`) have strictly worse boundary-to-diagonal trade-off than
`k = 2`. -/
lemma multi_arity_tradeoff_domination {m x : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hm0 : 0 < m) (hm_two_thirds : m ≤ 2 / 3)
    (hmx : m ≤ x) (hx1 : x < 1) (hxsq : x ^ 2 ≤ 1 / 2) :
    ((k : ℝ) * m ^ (k - 1)) * (Real.log 2 - binEntropy (x ^ 2)) ≤
      (2 * m) * (Real.log 2 - (m / x) ^ (k - 2) * binEntropy (x ^ k)) := by
  have hx0 : 0 < x := lt_of_lt_of_le hm0 hmx
  have hpow_le : x ^ k ≤ x ^ 2 :=
    pow_le_pow_of_le_one (le_of_lt hx0) (le_of_lt hx1) hk
  have hxk_nn : 0 ≤ x ^ k := pow_nonneg (le_of_lt hx0) k
  have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
  have hent_le : binEntropy (x ^ k) ≤ binEntropy (x ^ 2) :=
    strictMonoOn_binEntropy_half.monotoneOn
      ⟨hxk_nn, le_trans hpow_le hxsq⟩ ⟨hx2_nn, hxsq⟩ hpow_le
  have hent_nn : 0 ≤ binEntropy (x ^ k) :=
    binEntropy_nonneg hxk_nn (le_trans hpow_le (by linarith))
  have hdiv_le : (m / x) ^ (k - 2) ≤ 1 :=
    pow_le_one₀ (div_nonneg (le_of_lt hm0) (le_of_lt hx0)) ((div_le_one hx0).mpr hmx)
  have hprod_le : (m / x) ^ (k - 2) * binEntropy (x ^ k) ≤ binEntropy (x ^ 2) :=
    le_trans (mul_le_of_le_one_left hent_nn hdiv_le) hent_le
  have hgap_nn : 0 ≤ Real.log 2 - binEntropy (x ^ 2) :=
    sub_nonneg.mpr (binEntropy_le_log_two hx2_nn (by linarith))
  have hgap_le :
      Real.log 2 - binEntropy (x ^ 2) ≤
        Real.log 2 - (m / x) ^ (k - 2) * binEntropy (x ^ k) := by linarith
  have harity := arity_mul_pow_le_two_mul (le_of_lt hm0) hm_two_thirds hk
  have h2m_nn : 0 ≤ 2 * m := by positivity
  exact mul_le_mul harity hgap_le hgap_nn h2m_nn

/-- **Universal Multi-Arity and Unrelaxed `C_3^{fin}(P)` Protocol Ceiling Theorem.**

Suppose a finite convex combination of:
- `k`-tuple independent union protocols across an arbitrary finite set `arities` of integers
  `k ≥ 2` with weights `wInd k ≥ 0`, and
- arbitrary Bernoulli coupling protocols `Π j` (`j : Fin N`) with weights `wProt j ≥ 0`
  (`(∑ k ∈ arities, wInd k) + (∑ j : Fin N, wProt j) = 1`),
satisfies Liu's unrelaxed `C_3^{fin}(P)` entropy criterion with factor `γ ≥ 1` on finitely supported
probability laws `P` of **exact mean `P.mean = m`** (`0 < m < 1`) — in fact, merely on two-point and
three-point laws `n ∈ {2, 3}` of exact mean `m` and two-component `C_3^{fin}(P)` mixtures!

Then:
1. `liuCeilingMean ≤ m` (equivalently `1 - m ≤ liuCeilingConst < 38288526 / 100000000`), and
2. Whenever `1 < γ` (as in Liu's Proposition 2.2), **strictly** `liuCeilingMean < m`
   (equivalently `1 - m < liuCeilingConst < 38288526 / 100000000`). -/
theorem liu_c_three_multi_arity_ceiling
    (arities : Finset ℕ) (harities : ∀ k ∈ arities, 2 ≤ k)
    (wInd : ℕ → ℝ) (hwInd : ∀ k ∈ arities, 0 ≤ wInd k)
    (N : ℕ) (wProt : Fin N → ℝ) (hwProt : ∀ j : Fin N, 0 ≤ wProt j)
    (hsum_weights : (∑ k ∈ arities, wInd k) + (∑ j : Fin N, wProt j) = 1)
    (prot : Fin N → BernoulliProtocol)
    {m γ : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hγ1 : 1 ≤ γ)
    (hcrit : ∀ {n : ℕ} (P : FiniteProbLaw n), P.mean = m →
      ∀ (ρ : Fin N → FiniteCThreeDecomposition P),
        γ * P.expectedEntropy ≤
          (∑ k ∈ arities, wInd k * P.indepTupleEntropy k) +
            (∑ j : Fin N, wProt j * (ρ j).integral (prot j).kernel)) :
    (liuCeilingMean ≤ m ∧ 1 - m ≤ liuCeilingConst) ∧
      (1 < γ → liuCeilingMean < m ∧ 1 - m < liuCeilingConst) := by
  -- If `2 / 3 ≤ m`, then `liuCeilingMean < 2 / 3 ≤ m` holds immediately!
  by_cases hm_large : 2 / 3 ≤ m
  · have hmb := liuCeilingMean_bounds
    have hlt : liuCeilingMean < m := lt_of_lt_of_le hmb.2.1 hm_large
    unfold liuCeilingConst
    exact ⟨⟨le_of_lt hlt, by linarith⟩, fun _ => ⟨hlt, by linarith⟩⟩
  · push Not at hm_large
    have hmb := liuCeilingMean_bounds
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    -- Step 1: Probe with `threePointProbeLaw m ε` and `threePointAdversaryCThree m ε` to prove
    -- `γ ≤ ∑ k ∈ arities, wInd k * ((k : ℝ) * m ^ (k - 1))`.
    have hslope : γ ≤ ∑ k ∈ arities, wInd k * ((k : ℝ) * m ^ (k - 1)) := by
      by_contra hlt_slope
      push Not at hlt_slope
      let S_slope : ℝ := ∑ k ∈ arities, wInd k * ((k : ℝ) * m ^ (k - 1))
      have hgap_pos : 0 < γ - S_slope := sub_pos.mpr hlt_slope
      let C_quad : ℝ :=
        (∑ k ∈ arities, wInd k * (3 : ℝ) ^ k) + (∑ j : Fin N, wProt j) / (1 - m) + 1
      have hC_pos : 0 < C_quad := by
        dsimp [C_quad]
        have h1 : 0 ≤ ∑ k ∈ arities, wInd k * (3 : ℝ) ^ k :=
          Finset.sum_nonneg (fun k hk => mul_nonneg (hwInd k hk) (by positivity))
        have h2 : 0 ≤ (∑ j : Fin N, wProt j) / (1 - m) :=
          div_nonneg (Finset.sum_nonneg (fun j _ => hwProt j)) (by linarith)
        linarith
      let ε : ℝ := min (min m (1 - m)) ((γ - S_slope) / (2 * C_quad))
      have hε_pos : 0 < ε := by
        dsimp [ε]
        refine lt_min (lt_min hm0 (sub_pos.mpr hm1)) (div_pos hgap_pos (by positivity))
      have hε0 : 0 ≤ ε := le_of_lt hε_pos
      have hε_m : ε / 2 ≤ m := by
        have hle : ε ≤ m := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      have hε_1m : ε / 2 ≤ 1 - m := by
        have hle : ε ≤ 1 - m := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      let Pε := threePointProbeLaw m ε hε0 hε_m hε_1m
      let ρε : Fin N → FiniteCThreeDecomposition Pε :=
        fun _ => threePointAdversaryCThree m ε hε0 hε_m hε_1m hm1
      have hinst := hcrit Pε (threePointProbeLaw_mean m ε hε0 hε_m hε_1m) ρε
      rw [threePointProbeLaw_expectedEntropy] at hinst
      have hind_le :
          ∑ k ∈ arities, wInd k * Pε.indepTupleEntropy k ≤
            S_slope * (ε * Real.log 2) +
              (∑ k ∈ arities, wInd k * (3 : ℝ) ^ k) * (ε ^ 2 * Real.log 2) := by
        have hterm : ∀ k ∈ arities,
            wInd k * Pε.indepTupleEntropy k ≤
              wInd k * ((k : ℝ) * m ^ (k - 1)) * (ε * Real.log 2) +
                wInd k * (3 : ℝ) ^ k * (ε ^ 2 * Real.log 2) := by
          intro k hk
          have hb := threePointProbeLaw_indepTupleEntropy_le (harities k hk) m ε hm0 hε0 hε_m hε_1m
          have hm_w := mul_le_mul_of_nonneg_left hb (hwInd k hk)
          linarith
        have hsum := Finset.sum_le_sum hterm
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
        exact hsum
      have hprot_le :
          ∑ j : Fin N, wProt j * (ρε j).integral (prot j).kernel ≤
            ((∑ j : Fin N, wProt j) / (1 - m)) * (ε ^ 2 * Real.log 2) := by
        have hterm : ∀ j : Fin N,
            wProt j * (ρε j).integral (prot j).kernel ≤
              wProt j * (ε ^ 2 * Real.log 2 / (1 - m)) := by
          intro j
          exact mul_le_mul_of_nonneg_left
            (threePointAdversaryCThree_integral_le (prot j) m ε hε0 hε_m hε_1m hm1) (hwProt j)
        have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
        rw [← Finset.sum_mul] at hsum
        have hrew : (∑ j : Fin N, wProt j) * (ε ^ 2 * Real.log 2 / (1 - m)) =
            ((∑ j : Fin N, wProt j) / (1 - m)) * (ε ^ 2 * Real.log 2) := by ring
        linarith
      have hcomb :
          γ * (ε * Real.log 2) ≤
            S_slope * (ε * Real.log 2) + (C_quad - 1) * (ε ^ 2 * Real.log 2) := by
        dsimp [C_quad]
        linarith
      have hdiv : γ - S_slope ≤ C_quad * ε := by
        have hpos_f : 0 < ε * Real.log 2 := mul_pos hε_pos hln2_pos
        have hrew :
            S_slope * (ε * Real.log 2) + (C_quad - 1) * (ε ^ 2 * Real.log 2) =
              (S_slope + (C_quad - 1) * ε) * (ε * Real.log 2) := by ring
        rw [hrew] at hcomb
        have hle := le_of_mul_le_mul_right hcomb hpos_f
        linarith
      have hε_bound : ε ≤ (γ - S_slope) / (2 * C_quad) := min_le_right _ _
      have hmul_b : C_quad * ε ≤ (γ - S_slope) / 2 := by
        have h := mul_le_mul_of_nonneg_left hε_bound (le_of_lt hC_pos)
        have hne : C_quad ≠ 0 := ne_of_gt hC_pos
        have hrew : C_quad * ((γ - S_slope) / (2 * C_quad)) = (γ - S_slope) / 2 := by
          field_simp [hne]
        linarith
      linarith
    -- Step 2: Probe with `twoPointExactMeanLaw m r*` and `selfProduct` at `r* = liuCeilingRoot`!
    let r := liuCeilingRoot
    have hr_oo := liuCeilingRoot_mem_Ioo
    have hr_lo := liuCeilingRoot_spec.1
    unfold liuRootLower at hr_lo
    have hmr : m ≤ r := by dsimp [r]; linarith
    have hr1 : r ≤ 1 := le_of_lt hr_oo.2
    let Pr := twoPointExactMeanLaw m r hm0 hmr hr1
    let ρr : Fin N → FiniteCThreeDecomposition Pr :=
      fun _ => FiniteCThreeDecomposition.selfProduct Pr
    have hinst2 := hcrit Pr (twoPointExactMeanLaw_mean m r hm0 hmr hr1) ρr
    rw [twoPointExactMeanLaw_expectedEntropy] at hinst2
    have hind2 :
        ∑ k ∈ arities, wInd k * Pr.indepTupleEntropy k =
          (m / r) ^ 2 * ∑ k ∈ arities, wInd k * ((m / r) ^ (k - 2) * binEntropy (r ^ k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk2 := harities k hk
      rw [twoPointExactMeanLaw_indepTupleEntropy (by omega) m r hm0 hmr hr1]
      have hpow : (m / r) ^ k = (m / r) ^ 2 * (m / r) ^ (k - 2) := by
        rw [← pow_add, show 2 + (k - 2) = k by omega]
      rw [hpow]
      ring
    have hprot2 :
        ∑ j : Fin N, wProt j * (ρr j).integral (prot j).kernel ≤
          (m / r) ^ 2 * ((1 - ∑ k ∈ arities, wInd k) * Real.log 2) := by
      have hterm : ∀ j : Fin N,
          wProt j * (ρr j).integral (prot j).kernel ≤ wProt j * ((m / r) ^ 2 * Real.log 2) :=
        fun j => mul_le_mul_of_nonneg_left
          (twoPointExactMeanLaw_selfProduct_integral_le (prot j) m r hm0 hmr hr1) (hwProt j)
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
      rw [← Finset.sum_mul] at hsum
      have hw_eq : ∑ j : Fin N, wProt j = 1 - ∑ k ∈ arities, wInd k := by linarith
      rw [hw_eq] at hsum
      linarith
    rw [hind2] at hinst2
    have hcomb2 :
        γ * ((m / r) * binEntropy r) ≤
          (m / r) ^ 2 *
            (Real.log 2 -
              ∑ k ∈ arities, wInd k * (Real.log 2 - (m / r) ^ (k - 2) * binEntropy (r ^ k))) := by
      have hrew :
          (m / r) ^ 2 * ∑ k ∈ arities, wInd k * ((m / r) ^ (k - 2) * binEntropy (r ^ k)) +
              (m / r) ^ 2 * ((1 - ∑ k ∈ arities, wInd k) * Real.log 2) =
            (m / r) ^ 2 *
              (Real.log 2 -
                ∑ k ∈ arities, wInd k * (Real.log 2 - (m / r) ^ (k - 2) * binEntropy (r ^ k))) := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      linarith
    -- Multiply by `r^2 / m > 0` to obtain `γ * (r * binEntropy r) ≤ m * (...)`:
    have hr_pos : 0 < r := hr_oo.1
    have hscaled :
        γ * (r * binEntropy r) ≤
          m * (Real.log 2 -
            ∑ k ∈ arities, wInd k * (Real.log 2 - (m / r) ^ (k - 2) * binEntropy (r ^ k))) := by
      have hmul := mul_le_mul_of_nonneg_left hcomb2 (le_of_lt (div_pos (sq_pos_of_pos hr_pos) hm0))
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hm_ne : m ≠ 0 := ne_of_gt hm0
      have hlhs : r ^ 2 / m * (γ * (m / r * binEntropy r)) = γ * (r * binEntropy r) := by
        field_simp [hr_ne, hm_ne]
      have hrhs :
          r ^ 2 / m *
              ((m / r) ^ 2 *
                (Real.log 2 -
                  ∑ k ∈ arities, wInd k * (Real.log 2 - (m / r) ^ (k - 2) * binEntropy (r ^ k)))) =
            m *
              (Real.log 2 -
                ∑ k ∈ arities, wInd k * (Real.log 2 - (m / r) ^ (k - 2) * binEntropy (r ^ k))) := by
        field_simp [hr_ne, hm_ne]
      rw [hlhs, hrhs] at hmul
      exact hmul
    -- Step 3: Apply `multi_arity_tradeoff_domination` across all `k ∈ arities`!
    have hrsq : r ^ 2 ≤ 1 / 2 := le_of_lt liuCeilingRoot_sq_lt_half
    have hdom_sum :
        γ * (Real.log 2 - binEntropy (r ^ 2)) ≤
          2 * m *
            ∑ k ∈ arities, wInd k * (Real.log 2 - (m / r) ^ (k - 2) * binEntropy (r ^ k)) := by
      have hgap_nn : 0 ≤ Real.log 2 - binEntropy (r ^ 2) :=
        sub_nonneg.mpr (binEntropy_le_log_two (sq_nonneg r) (by linarith))
      have h1 :
          γ * (Real.log 2 - binEntropy (r ^ 2)) ≤
            (∑ k ∈ arities, wInd k * ((k : ℝ) * m ^ (k - 1))) *
              (Real.log 2 - binEntropy (r ^ 2)) :=
        mul_le_mul_of_nonneg_right hslope hgap_nn
      have h2 :
          (∑ k ∈ arities, wInd k * ((k : ℝ) * m ^ (k - 1))) *
              (Real.log 2 - binEntropy (r ^ 2)) ≤
            2 * m *
              ∑ k ∈ arities, wInd k * (Real.log 2 - (m / r) ^ (k - 2) * binEntropy (r ^ k)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hd := multi_arity_tradeoff_domination (harities k hk) hm0 (le_of_lt hm_large)
          hmr hr_oo.2 hrsq
        have hmul := mul_le_mul_of_nonneg_left hd (hwInd k hk)
        linarith
      exact le_trans h1 h2
    -- Combine `hscaled` and `hdom_sum` to conclude `γ * liuCeilingMean ≤ m`:
    have hfinal_prod : γ * liuCeilingMean * Real.log 2 ≤ m * Real.log 2 := by
      unfold liuCeilingMean ceilingProfile
      have hlog_ne : Real.log 2 ≠ 0 := ne_of_gt hln2_pos
      have hrew :
          γ * (1 / 2 + (liuCeilingRoot * binEntropy liuCeilingRoot -
              1 / 2 * binEntropy (liuCeilingRoot ^ 2)) / Real.log 2) * Real.log 2 =
            γ * (r * binEntropy r) + (γ / 2) * (Real.log 2 - binEntropy (r ^ 2)) := by
        dsimp [r]
        field_simp [hlog_ne]
        ring
      rw [hrew]
      linarith
    have hγm_le : γ * liuCeilingMean ≤ m := le_of_mul_le_mul_right hfinal_prod hln2_pos
    have hmean_pos : 0 < liuCeilingMean := lt_trans (by norm_num) hmb.1
    unfold liuCeilingConst
    refine ⟨⟨?_, ?_⟩, fun hγ_gt => ⟨?_, ?_⟩⟩
    · have h1le : 1 * liuCeilingMean ≤ γ * liuCeilingMean :=
        mul_le_mul_of_nonneg_right hγ1 (le_of_lt hmean_pos)
      linarith
    · have h1le : 1 * liuCeilingMean ≤ γ * liuCeilingMean :=
        mul_le_mul_of_nonneg_right hγ1 (le_of_lt hmean_pos)
      linarith
    · have h1lt : 1 * liuCeilingMean < γ * liuCeilingMean :=
        mul_lt_mul_of_pos_right hγ_gt hmean_pos
      linarith
    · have h1lt : 1 * liuCeilingMean < γ * liuCeilingMean :=
        mul_lt_mul_of_pos_right hγ_gt hmean_pos
      linarith

/-- **Sharp Closure of Costa–Sadhu Proposition 7.2 (`arXiv:2610.02295v1`, Section 7.2, eq. 61).**

Costa and Sadhu proved that if `w₀ ∬ H(xy) dP dP + ∑_{j=1}^N w_j (∫ ψ_j dP)^2 ≥ γ ∫ H dP` holds
for all probability laws `P` with `m(P) ≥ m` (where `γ > 1` and `H(Π^{(j)}_{1-x, 1-y}(0,0)) ≥ ψ_j(x) ψ_j(y)`),
then `1 - m < 1 - x_c = 0.40036117239...`. Combining `FiniteCThreeDecomposition.sq_expectation_le_integral`
with `liu_c_three_multi_arity_ceiling` at `arities = {2}` sharpens `0.40036117239...` immediately to
the exact optimal limit `1 - m < liuCeilingConst = 0.38288525996679779... < 38288526 / 100000000`. -/
theorem costa_sadhu_mean_constrained_product_sharp
    (wZero : ℝ) (hwZero : 0 ≤ wZero)
    (N : ℕ) (wProt : Fin N → ℝ) (hwProt : ∀ j : Fin N, 0 ≤ wProt j)
    (hsum_weights : wZero + (∑ j : Fin N, wProt j) = 1)
    (prot : Fin N → BernoulliProtocol)
    (ψ : Fin N → ℝ → ℝ)
    (hminor : ∀ j : Fin N, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ψ j x * ψ j y ≤ (prot j).kernel x y)
    {m γ : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hγ_gt : 1 < γ)
    (hprod_crit : ∀ {n : ℕ} (P : FiniteProbLaw n), m ≤ P.mean →
      γ * P.expectedEntropy ≤
        wZero * (∑ i : Fin n, ∑ i' : Fin n,
          P.w i * P.w i' * binEntropy (P.val i * P.val i')) +
        ∑ j : Fin N, wProt j * (∑ i : Fin n, P.w i * ψ j (P.val i)) ^ 2) :
    1 - m < liuCeilingConst ∧ 1 - m < (38288526 : ℝ) / 100000000 := by
  have hmain := liu_c_three_multi_arity_ceiling
    (arities := {2})
    (harities := fun k hk => by rw [Finset.mem_singleton] at hk; omega)
    (wInd := fun _ => wZero)
    (hwInd := fun _ _ => hwZero)
    (N := N) (wProt := wProt) (hwProt := hwProt)
    (hsum_weights := by simpa using hsum_weights)
    (prot := prot) (hm0 := hm0) (hm1 := hm1) (hγ1 := le_of_lt hγ_gt)
    (hcrit := fun P hmean ρ => by
      have hp := hprod_crit P (le_of_eq hmean.symm)
      simp only [Finset.sum_singleton, FiniteProbLaw.indepTupleEntropy_two]
      refine le_trans hp (add_le_add (le_refl _) ?_)
      refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (hwProt j))
      exact FiniteCThreeDecomposition.sq_expectation_le_integral (ρ j) (hminor j))
  have hlt := (hmain.2 hγ_gt).2
  exact ⟨hlt, lt_trans hlt liuCeilingConst_enclosure.2⟩

/-- **Obstruction for Mean-Adaptive Finite Protocol Schedules.**

Suppose that for a target mean `m ∈ (0, 1)`, an adaptive schedule assigns to each prescribed mean
slice `μ ∈ [m, 1)` its own finite set of independent arities `arities μ` (`k ≥ 2`), weights
`wInd μ` and `wProt μ`, `BernoulliProtocol` tuple `prot μ`, and factor `γ μ ≥ 1`, required to hold
only on finitely supported laws `P` of exact mean `P.mean = μ`. Evaluating at the boundary slice
`μ = m` rules out `1 - m > liuCeilingConst` (and `1 - m ≥ liuCeilingConst` when `1 < γ m`), even
though the schedule may use completely different weights and protocols on every strict super-mean
slice `μ > m`. -/
theorem mean_adaptive_c_three_protocol_ceiling
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (arities : ℝ → Finset ℕ) (harities : ∀ μ ∈ Ico m 1, ∀ k ∈ arities μ, 2 ≤ k)
    (wInd : ℝ → ℕ → ℝ) (hwInd : ∀ μ ∈ Ico m 1, ∀ k ∈ arities μ, 0 ≤ wInd μ k)
    (N : ℝ → ℕ) (wProt : (μ : ℝ) → Fin (N μ) → ℝ)
    (hwProt : ∀ μ ∈ Ico m 1, ∀ j : Fin (N μ), 0 ≤ wProt μ j)
    (hsum_weights : ∀ μ ∈ Ico m 1,
      (∑ k ∈ arities μ, wInd μ k) + (∑ j : Fin (N μ), wProt μ j) = 1)
    (prot : (μ : ℝ) → Fin (N μ) → BernoulliProtocol)
    (γ : ℝ → ℝ) (hγ1 : ∀ μ ∈ Ico m 1, 1 ≤ γ μ)
    (hcrit : ∀ μ ∈ Ico m 1, ∀ {n : ℕ} (P : FiniteProbLaw n), P.mean = μ →
      ∀ (ρ : Fin (N μ) → FiniteCThreeDecomposition P),
        γ μ * P.expectedEntropy ≤
          (∑ k ∈ arities μ, wInd μ k * P.indepTupleEntropy k) +
            (∑ j : Fin (N μ), wProt μ j * (ρ j).integral (prot μ j).kernel)) :
    (liuCeilingMean ≤ m ∧ 1 - m ≤ liuCeilingConst) ∧
      (1 < γ m → liuCeilingMean < m ∧ 1 - m < liuCeilingConst) := by
  have hm_mem : m ∈ Ico m 1 := ⟨le_refl m, hm1⟩
  exact liu_c_three_multi_arity_ceiling
    (arities m) (harities m hm_mem) (wInd m) (hwInd m hm_mem)
    (N m) (wProt m) (hwProt m hm_mem) (hsum_weights m hm_mem)
    (prot m) hm0 hm1 (hγ1 m hm_mem) (fun P hmean ρ => hcrit m hm_mem P hmean ρ)

/-- Strict-supermean three-point law `P₁(t) = (1 - m)(1 - t) δ₀ + (1 - m) t δ_{1/2} + m δ₁`
(Eriksson, Lemma 3.2, at `y = 1 / 2`), whose mean `m + (1 - m) t / 2` is strictly larger than `m`
for every `t ∈ (0, 1]` and `m < 1`. -/
noncomputable def supermeanThreePointLaw (m t : ℝ)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : FiniteProbLaw 3 where
  w := ![(1 - m) * (1 - t), (1 - m) * t, m]
  val := ![0, 1 / 2, 1]
  w_nonneg := fun i => by
    have h1m : 0 ≤ 1 - m := sub_nonneg.mpr hm1
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    fin_cases i <;> dsimp
    · exact mul_nonneg h1m h1t
    · exact mul_nonneg h1m ht0
    · exact hm0
  sum_w := by
    simp [Fin.sum_univ_three]
    ring
  val_mem := fun i => by
    fin_cases i <;> dsimp <;> constructor <;> norm_num

lemma supermeanThreePointLaw_mean (m t : ℝ)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (supermeanThreePointLaw m t hm0 hm1 ht0 ht1).mean = m + (1 - m) * t / 2 := by
  simp [FiniteProbLaw.mean, supermeanThreePointLaw, Fin.sum_univ_three]
  ring

/-- **Why Strict-Supermean Probes Alone Cannot Constrain Mean-Adaptive Schedules.**

For **every** `m ∈ (1 / 2, 1)` (even `1 - m` arbitrarily close to `1 / 2`) and **every** `t ∈ (0, 1]`,
`supermeanThreePointLaw m t` has mean strictly exceeding `m`, and pure two-copy independent sampling
(`w₀(μ) = 1` on `μ > m`) satisfies the one-coordinate entropy inequality on `supermeanThreePointLaw m t`
unconditionally with strict factor `γ = 2 m > 1` — completely independent of whatever protocol mixture
is chosen on the prescribed boundary slice `P.mean = m`. -/
theorem supermean_probe_evaded_by_adaptive_indep {m t : ℝ}
    (hm_half : 1 / 2 < m) (hm1 : m < 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let P := supermeanThreePointLaw m t (by linarith) (le_of_lt hm1) (le_of_lt ht0) ht1
    m < P.mean ∧ 1 < 2 * m ∧ (2 * m) * P.expectedEntropy ≤ P.indepTupleEntropy 2 := by
  intro P
  have hm0 : 0 ≤ m := by linarith
  have hmean : P.mean = m + (1 - m) * t / 2 :=
    supermeanThreePointLaw_mean m t hm0 (le_of_lt hm1) (le_of_lt ht0) ht1
  have hgt_mean : m < P.mean := by
    rw [hmean]
    have hpos : 0 < (1 - m) * t / 2 := by
      have : 0 < 1 - m := sub_pos.mpr hm1
      positivity
    linarith
  have hent : P.expectedEntropy = (1 - m) * t * Real.log 2 := by
    unfold FiniteProbLaw.expectedEntropy
    rw [Fin.sum_univ_three]
    dsimp [P, supermeanThreePointLaw]
    rw [binEntropy_zero, binEntropy_half, binEntropy_one]
    ring
  have hind : P.indepTupleEntropy 2 =
      (2 * m) * ((1 - m) * t * Real.log 2) +
        ((1 - m) * t) ^ 2 * binEntropy ((1 : ℝ) / 2 * (1 / 2)) := by
    rw [FiniteProbLaw.indepTupleEntropy_two, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    dsimp [P, supermeanThreePointLaw]
    have hz : (0 : ℝ) * 0 = 0 := by norm_num
    have h0h : (0 : ℝ) * (1 / 2) = 0 := by norm_num
    have hh0 : (1 : ℝ) / 2 * 0 = 0 := by norm_num
    have h01 : (0 : ℝ) * 1 = 0 := by norm_num
    have h10 : (1 : ℝ) * 0 = 0 := by norm_num
    have hh1 : (1 : ℝ) / 2 * 1 = 1 / 2 := by norm_num
    have h1h : (1 : ℝ) * (1 / 2) = 1 / 2 := by norm_num
    have h11 : (1 : ℝ) * 1 = 1 := by norm_num
    rw [hz, h0h, hh0, h01, h10, hh1, h1h, h11, binEntropy_zero, binEntropy_half, binEntropy_one]
    ring
  have hquad_nn : 0 ≤ ((1 - m) * t) ^ 2 * binEntropy ((1 : ℝ) / 2 * (1 / 2)) :=
    mul_nonneg (sq_nonneg _) (binEntropy_nonneg (by norm_num) (by norm_num))
  exact ⟨hgt_mean, by linarith, by rw [hent, hind]; linarith⟩

end TruthMines.UnionClosedProtocolCeiling
