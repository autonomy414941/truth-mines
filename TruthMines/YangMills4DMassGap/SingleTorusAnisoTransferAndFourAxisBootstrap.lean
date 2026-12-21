module

public import TruthMines.YangMills4DMassGap.SingleTorusElectricFluxFourierAndFourAxisBootstrap

/-!
# Spectrum-Free Anisotropic 1-Step Transfer Semigroup, Multi-Axis Pressure Monotonicity, and 4-Axis Isotropic Single-Torus Renormalization Bootstrap (`a_N(4m) ≤ 88 a_N(2m)²`)

Unconditional machine-checked completion of the finite-lattice 4-direction renormalization and
pressure-convergence bootstrap for the single-torus partition-function defect
`a_N(b; β) = log Z_N(b, 2b, 2b, 2b; β) - (1 / 2) log Z_N([2b]⁴; β)` on 4D periodic `SU(N)` Wilson
tori, proved **without** infinite-dimensional Mercer / Perron–Frobenius spectral decompositions:

1. **Abstract Factorized & Cyclic-Chain Integrals + Anisotropic 1-Step Transfer Semigroup**:
   - Constructs the exact 1-step spatial-slice transfer kernel `anisoUnitSliceKernel N s β` and
     iterated transfer semigroup `anisoIterSliceKernel N s β` on arbitrary anisotropic 3D spatial
     boxes `s : Fin 3 → ℕ` (`[∀ i, NeZero (s i)]`), proving continuity, strict positivity,
     symmetry, and semigroup composition `T^{(m₁ + m₂)} = T^{(m₁)} ⋆ T^{(m₂)}`.
   - Proves the exact cyclic trace representation
     `Z_N(m, s₁, s₂, s₃; β) = ∫ T^{(m)}_{s, β}(u₀, u₀) dμ_s(u₀)` for **every** temporal
     circumference `m ≥ 1` (even or odd), and deduces
     `Z_N(2k, s₁, s₂, s₃; β) = ∫∫ (T^{(k)}_{s, β})²` and
     `Z_N(4k, s₁, s₂, s₃; β) = ∫∫ (T^{(k)}_{s, β} ⋆ T^{(k)}_{s, β})²` for all `k ≥ 1`.
2. **All-Axis Doubling Positivity & Anisotropic Torus Pressure Monotonicity**:
   - Combines `T₄ ≤ T₂²` with full 4D `S₄` axis-permutation invariance (`partitionFunction_comp_perm`)
     to prove `0 ≤ axisDoublingDefect N L μ k β` and pressure monotonicity
     `torusPressure N (Function.update L μ (4 * k)) β ≤ torusPressure N L β` when `L μ = 2 * k`
     along **any** spacetime axis `μ ∈ Fin 4` (discharging `0 ≤ δ₁, δ₂, δ₃` in
     `singleTorusSpatialScreening_telescoping_eq` for all `b ≥ 1`, even or odd).
3. **Spectrum-Free 1-Direction Quadratic Doubling & 4-Axis Isotropic Renormalization Bootstrap**:
   - Proves the pure-algebraic inequality
     `-(1 / 2) log(1 - (1 / 2) (exp(2 x) - 1)²) ≤ (5 / 4) x²` for all `0 ≤ x ≤ 1 / 11` and combines
     it with `symmetricKernel_partitionDefect_double_quadratic_le` to prove
     `axisDoublingDefect N L μ (2 * k) β ≤ (5 / 4) * (axisDoublingDefect N L μ k β) ^ 2`.
   - Propagates across all four interchangeable spacetime directions `D₀ → D₁ → D₂ → D₃ → D₄` to
     establish unconditionally for all `N, m ≥ 1` and `β ∈ ℝ`:
     - if `singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100`, then
       `singleTorusPartitionDefect N (4 * m) β ≤ 88 * (singleTorusPartitionDefect N (2 * m) β) ^ 2`
       and `singleTorusPartitionDefect N (2 ^ n * (2 * m)) β ≤ (1 / 88) * (22 / 25) ^ (2 ^ n)` for
       all `n : ℕ`;
     - `(4m)⁴ * (torusPressure N [4m]⁴ β - torusPressure N [8m]⁴ β) ≤ 20 * (a_N(2m; β))²`,
       dyadic Cauchy convergence `≤ (64 / 3) * (a_N(2^n * 2m; β))²`, and the two-sided rectangular
       cylinder trace bound
       `-(10 / 7) a_N(2m)² ≤ 2^{-r} log Z_N(2^r * 4m, 4m, 4m, 4m; β) - (4m)⁴ p_N([2^K * 4m]⁴; β) ≤ (64 / 3) a_N(2m)²`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix

/-! ## Section 1: Abstract Factorized Product & Cyclic-Chain Integrals on `Fin m → Ω` -/

/-- Factorized integral of a coordinatewise product over `(Fin m → V, Measure.pi fun _ => ν)`. -/
theorem integral_pi_fin_prod_eq
    {V : Type*} [TopologicalSpace V] [CompactSpace V] [T2Space V] [SecondCountableTopology V]
    [MeasurableSpace V] [OpensMeasurableSpace V]
    (ν : Measure V) [IsProbabilityMeasure ν] :
    ∀ (m : ℕ) (F : Fin m → V → ℝ),
      (∀ t, Continuous (F t)) →
      (∫ v : Fin m → V, (∏ t : Fin m, F t (v t)) ∂(Measure.pi fun _ : Fin m => ν)) =
        ∏ t : Fin m, ∫ w : V, F t w ∂ν
  | 0, F, _ => by
      simp [Measure.real, measure_univ]
  | m + 1, F, hF => by
      let μ_all : Measure (Fin (m + 1) → V) := Measure.pi fun _ => ν
      let μ_tail : Measure (Fin m → V) := Measure.pi fun _ => ν
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => V) 0
      have hmp : MeasurePreserving e μ_all (ν.prod μ_tail) :=
        MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0
      rw [← hmp.symm.integral_comp' (fun v : Fin (m + 1) → V => ∏ t : Fin (m + 1), F t (v t))]
      have hpt : (fun p : V × (Fin m → V) =>
          ∏ t : Fin (m + 1), F t (e.symm p t)) =
          fun p => F 0 p.1 * (∏ j : Fin m, F j.succ (p.2 j)) := by
        funext ⟨w₀, v'⟩
        rw [Fin.prod_univ_succ]
        dsimp only [e]
        simp
      rw [hpt]
      have hprod := MeasureTheory.integral_prod_mul (μ := ν) (ν := μ_tail)
        (fun w₀ : V => F 0 w₀) (fun v' : Fin m → V => ∏ j : Fin m, F j.succ (v' j))
      change (∫ p : V × (Fin m → V),
        F 0 p.1 * (∏ j : Fin m, F j.succ (p.2 j)) ∂(ν.prod μ_tail)) = _
      rw [hprod, Fin.prod_univ_succ,
        integral_pi_fin_prod_eq ν m (fun j => F j.succ) (fun j => hF j.succ)]

/-- Iterated `n`-fold composition `kernelIterCompose μ T n R`:
`n = 0 ↦ R`, `n + 1 ↦ kernelIterCompose μ T n (kernelCompose μ R T)`. -/
noncomputable def kernelIterCompose
    {S : Type*} [MeasurableSpace S] (μ : Measure S) (T : S → S → ℝ) :
    ℕ → (S → S → ℝ) → (S → S → ℝ)
  | 0, R => R
  | n + 1, R => kernelIterCompose μ T n (kernelCompose μ R T)

/-- Cyclic-chain Fubini reduction on `(Fin (n + 1) → S, Measure.pi fun _ => μ)`:
integrating `(∏ i : Fin n, T(u_{i}, u_{i+1})) * R(u_n, u_0)` collapses `n` internal vertices into
`∫ x : S, kernelIterCompose μ T n R x x ∂μ`. -/
theorem integral_pi_fin_cyclic_chain_eq
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (T : S → S → ℝ) (hT : Continuous (Function.uncurry T)) :
    ∀ (n : ℕ) (R : S → S → ℝ), Continuous (Function.uncurry R) →
      (∫ u : Fin (n + 1) → S,
        ((∏ i : Fin n, T (u i.castSucc) (u i.succ)) * R (u (Fin.last n)) (u 0))
        ∂(Measure.pi fun _ : Fin (n + 1) => μ)) =
      ∫ x : S, kernelIterCompose μ T n R x x ∂μ
  | 0, R, _hR => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 => S) 0
      have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 => μ)
          (μ.prod (Measure.pi fun _ : Fin 0 => μ)) :=
        MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 1 => μ) 0
      rw [← hmp.symm.integral_comp'
        (fun u : Fin 1 → S => (∏ i : Fin 0, T (u i.castSucc) (u i.succ)) * R (u (Fin.last 0)) (u 0))]
      have hpt : (fun p : S × (Fin 0 → S) =>
          (∏ i : Fin 0, T (e.symm p i.castSucc) (e.symm p i.succ)) *
            R (e.symm p (Fin.last 0)) (e.symm p 0)) =
          fun p => R p.1 p.1 * (1 : ℝ) := by
        funext ⟨x₀, u'⟩
        have hl0 : (Fin.last 0 : Fin 1) = 0 := rfl
        rw [hl0]
        dsimp only [e]
        simp
      rw [hpt]
      have hprod := MeasureTheory.integral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin 0 => μ)
        (fun x₀ : S => R x₀ x₀) (fun _ : Fin 0 → S => (1 : ℝ))
      change (∫ p : S × (Fin 0 → S), R p.1 p.1 * (1 : ℝ)
        ∂(μ.prod (Measure.pi fun _ : Fin 0 => μ))) = _
      rw [hprod]
      have h1 : (∫ _ : Fin 0 → S, (1 : ℝ) ∂(Measure.pi fun _ : Fin 0 => μ)) = 1 := by
        simp [Measure.real, measure_univ]
      rw [h1, mul_one]
      rfl
  | n + 1, R, hR => by
      let P := S × (Fin (n + 1) → S)
      let μ_all : Measure (Fin (n + 2) → S) := Measure.pi fun _ => μ
      let μ_tail : Measure (Fin (n + 1) → S) := Measure.pi fun _ => μ
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => S) 0
      have hmp : MeasurePreserving e μ_all (μ.prod μ_tail) :=
        MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => μ) 0
      rw [← hmp.symm.integral_comp'
        (fun u : Fin (n + 2) → S =>
          (∏ i : Fin (n + 1), T (u i.castSucc) (u i.succ)) * R (u (Fin.last (n + 1))) (u 0))]
      have he0 : ∀ p : P, e.symm p 0 = p.1 := fun ⟨_, _⟩ => by
        dsimp only [e]; simp
      have hes : ∀ (p : P) (k : Fin (n + 1)), e.symm p k.succ = p.2 k := fun ⟨_, _⟩ k => by
        dsimp only [e]; simp
      have hpt : ∀ p : P,
          (∏ i : Fin (n + 1), T (e.symm p i.castSucc) (e.symm p i.succ)) *
            R (e.symm p (Fin.last (n + 1))) (e.symm p 0) =
          (∏ j : Fin n, T (p.2 j.castSucc) (p.2 j.succ)) *
            (R (p.2 (Fin.last n)) p.1 * T p.1 (p.2 0)) := by
        intro p
        rw [Fin.prod_univ_succ]
        have h0c : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
        have hsc : ∀ j : Fin n, j.succ.castSucc = (j.castSucc).succ := fun _ => rfl
        have hlast : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
        rw [h0c, hlast, he0 p, hes p 0, hes p (Fin.last n)]
        have hprod_eq :
            (∏ j : Fin n, T (e.symm p j.succ.castSucc) (e.symm p j.succ.succ)) =
              ∏ j : Fin n, T (p.2 j.castSucc) (p.2 j.succ) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [hsc j, hes p j.castSucc, hes p j.succ]
        rw [hprod_eq]
        ring
      have hcont_prod : Continuous (fun p : P =>
          (∏ j : Fin n, T (p.2 j.castSucc) (p.2 j.succ)) *
            (R (p.2 (Fin.last n)) p.1 * T p.1 (p.2 0))) := by
        have hc1 : Continuous (fun p : P => ∏ j : Fin n, T (p.2 j.castSucc) (p.2 j.succ)) := by
          refine continuous_finsetProd _ fun j _ => ?_
          have ha1 : Continuous (fun p : P => p.2 j.castSucc) :=
            (continuous_apply j.castSucc).comp continuous_snd
          have ha2 : Continuous (fun p : P => p.2 j.succ) :=
            (continuous_apply j.succ).comp continuous_snd
          exact (hT.comp (ha1.prodMk ha2)).congr fun _ => rfl
        have hc2 : Continuous (fun p : P => R (p.2 (Fin.last n)) p.1) := by
          have hb1 : Continuous (fun p : P => p.2 (Fin.last n)) :=
            (continuous_apply (Fin.last n)).comp continuous_snd
          exact (hR.comp (hb1.prodMk continuous_fst)).congr fun _ => rfl
        have hc3 : Continuous (fun p : P => T p.1 (p.2 0)) := by
          have hb2 : Continuous (fun p : P => p.2 0) :=
            (continuous_apply (0 : Fin (n + 1))).comp continuous_snd
          exact (hT.comp (continuous_fst.prodMk hb2)).congr fun _ => rfl
        exact hc1.mul (hc2.mul hc3)
      have hint_prod : Integrable (fun p : P =>
          (∏ j : Fin n, T (p.2 j.castSucc) (p.2 j.succ)) *
            (R (p.2 (Fin.last n)) p.1 * T p.1 (p.2 0))) (μ.prod μ_tail) :=
        hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hcongr : (∫ p : P,
          (∏ i : Fin (n + 1), T (e.symm p i.castSucc) (e.symm p i.succ)) *
            R (e.symm p (Fin.last (n + 1))) (e.symm p 0) ∂(μ.prod μ_tail)) =
          ∫ p : P,
            (∏ j : Fin n, T (p.2 j.castSucc) (p.2 j.succ)) *
              (R (p.2 (Fin.last n)) p.1 * T p.1 (p.2 0)) ∂(μ.prod μ_tail) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
      change (∫ p : P,
          (∏ i : Fin (n + 1), T (e.symm p i.castSucc) (e.symm p i.succ)) *
            R (e.symm p (Fin.last (n + 1))) (e.symm p 0) ∂(μ.prod μ_tail)) = _
      rw [hcongr, MeasureTheory.integral_prod_symm _ hint_prod]
      have hinner : ∀ u' : Fin (n + 1) → S,
          (∫ x₀ : S, (∏ j : Fin n, T (u' j.castSucc) (u' j.succ)) *
            (R (u' (Fin.last n)) x₀ * T x₀ (u' 0)) ∂μ) =
          (∏ j : Fin n, T (u' j.castSucc) (u' j.succ)) *
            kernelCompose μ R T (u' (Fin.last n)) (u' 0) :=
        fun u' => integral_const_mul _ _
      simp_rw [hinner]
      exact integral_pi_fin_cyclic_chain_eq μ T hT n (kernelCompose μ R T)
        (continuous_kernelCompose μ hR hT)

/-- Abstract two-layer cyclic Fubini reduction over `(Fin m → S) × (Fin m → V)`:
integrates out all `m` link variables `v_t : V` first into `T(x, y) := ∫ v, Φ x v y ∂μV`, and then
collapses the cyclic chain `∏ t, T(u_t, u_{t+1})` via `integral_pi_fin_cyclic_chain_eq`. -/
theorem integral_prod_pi_fin_cyclic_weight_eq
    {S V : Type*}
    [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [SecondCountableTopology V]
    [MeasurableSpace V] [OpensMeasurableSpace V]
    (μS : Measure S) [IsProbabilityMeasure μS]
    (μV : Measure V) [IsProbabilityMeasure μV]
    (m : ℕ) [NeZero m]
    (Φ : S → V → S → ℝ)
    (hΦ : Continuous (fun q : (S × S) × V => Φ q.1.1 q.2 q.1.2)) :
    let T : S → S → ℝ := fun x y => ∫ v : V, Φ x v y ∂μV
    (∫ p : (Fin m → S) × (Fin m → V),
      (∏ t : Fin m, Φ (p.1 t) (p.2 t) (p.1 (finCyclicSucc t)))
      ∂((Measure.pi fun _ : Fin m => μS).prod (Measure.pi fun _ : Fin m => μV))) =
    ∫ u₀ : S, kernelIterCompose μS T (m - 1) T u₀ u₀ ∂μS := by
  intro T
  let P := (Fin m → S) × (Fin m → V)
  let μU : Measure (Fin m → S) := Measure.pi fun _ => μS
  let μW : Measure (Fin m → V) := Measure.pi fun _ => μV
  have hcont : Continuous (fun p : P =>
      ∏ t : Fin m, Φ (p.1 t) (p.2 t) (p.1 (finCyclicSucc t))) := by
    refine continuous_finsetProd _ fun t _ => ?_
    have cu0 : Continuous (fun p : P => p.1 t) := (continuous_apply t).comp continuous_fst
    have cu1 : Continuous (fun p : P => p.1 (finCyclicSucc t)) :=
      (continuous_apply (finCyclicSucc t)).comp continuous_fst
    have cv : Continuous (fun p : P => p.2 t) := (continuous_apply t).comp continuous_snd
    exact (hΦ.comp ((cu0.prodMk cu1).prodMk cv)).congr fun _ => rfl
  have hint : Integrable (fun p : P =>
      ∏ t : Fin m, Φ (p.1 t) (p.2 t) (p.1 (finCyclicSucc t))) (μU.prod μW) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod _ hint]
  have hinner : ∀ u : Fin m → S,
      (∫ v : Fin m → V, (∏ t : Fin m, Φ (u t) (v t) (u (finCyclicSucc t))) ∂μW) =
        ∏ t : Fin m, T (u t) (u (finCyclicSucc t)) := by
    intro u
    refine integral_pi_fin_prod_eq μV m (fun t vt => Φ (u t) vt (u (finCyclicSucc t))) ?_
    intro t
    have hc_arg : Continuous (fun vt : V => ((u t, u (finCyclicSucc t)), vt)) :=
      continuous_const.prodMk continuous_id
    exact (hΦ.comp hc_arg).congr fun _ => rfl
  simp_rw [hinner]
  have hT_c : Continuous (Function.uncurry T) := by
    have hc := continuous_parametric_integral_of_continuous (μ := μV)
      (f := fun (xy : S × S) (vt : V) => Φ xy.1 vt xy.2)
      (hΦ.congr fun ⟨⟨_, _⟩, _⟩ => rfl)
      (s := (Set.univ : Set V)) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact hc.congr fun ⟨_, _⟩ => rfl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  have hprod_split : ∀ u : Fin (n + 1) → S,
      (∏ t : Fin (n + 1), T (u t) (u (finCyclicSucc t))) =
        (∏ i : Fin n, T (u i.castSucc) (u i.succ)) * T (u (Fin.last n)) (u 0) := by
    intro u
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hsucc : finCyclicSucc (i.castSucc : Fin (n + 1)) = i.succ := by
        apply Fin.ext
        dsimp only [finCyclicSucc]
        have hlt : i.val + 1 < n + 1 := Nat.succ_lt_succ i.isLt
        exact Nat.mod_eq_of_lt hlt
      rw [hsucc]
    · have hlast : finCyclicSucc (Fin.last n) = (0 : Fin (n + 1)) := by
        apply Fin.ext
        dsimp only [finCyclicSucc, Fin.last]
        exact Nat.mod_self (n + 1)
      rw [hlast]
  simp_rw [hprod_split]
  exact integral_pi_fin_cyclic_chain_eq μS T hT_c n T hT_c


/-! ## Section 2: Anisotropic 1-Step Transfer Kernel `anisoUnitSliceKernel` & Iterated Semigroup -/

/-- 4D torus side-length tuple `anisoTorusDim m s` with temporal length `m` (`μ = 0`) and arbitrary
3D spatial side lengths `s : Fin 3 → ℕ` (`μ = i.succ`). -/
def anisoTorusDim (m : ℕ) (s : Fin 3 → ℕ) : Fin 4 → ℕ :=
  Fin.cases m s

@[simp] theorem anisoTorusDim_zero (m : ℕ) (s : Fin 3 → ℕ) :
    anisoTorusDim m s 0 = m := rfl

@[simp] theorem anisoTorusDim_succ (m : ℕ) (s : Fin 3 → ℕ) (i : Fin 3) :
    anisoTorusDim m s i.succ = s i := rfl

instance instNeZeroAnisoTorusDim (m : ℕ) (s : Fin 3 → ℕ)
    [hm : NeZero m] [hs : ∀ i, NeZero (s i)] (μ : Fin 4) :
    NeZero (anisoTorusDim m s μ) :=
  Fin.cases hm hs μ

/-- Arbitrary 3D periodic spatial lattice `ℤ_{s_0} × ℤ_{s_1} × ℤ_{s_2}`. -/
abbrev AnisoSite3D (s : Fin 3 → ℕ) := ∀ i : Fin 3, ZMod (s i)

instance instCountableAnisoSite3D (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] :
    Countable (AnisoSite3D s) :=
  Finite.to_countable

/-- Unit positive shift along spatial direction `i : Fin 3` on `AnisoSite3D s`. -/
def shiftAnisoSite3D {s : Fin 3 → ℕ} (x : AnisoSite3D s) (i : Fin 3) : AnisoSite3D s :=
  Function.update x i (x i + 1)

/-- Spatial link configuration on a single 3D time slice of `AnisoSite3D s`. -/
abbrev AnisoSliceConfig (N : ℕ) (s : Fin 3 → ℕ) := (AnisoSite3D s × Fin 3) → SUN N

/-- Temporal link configuration across a single 1-step temporal slab `[t, t + 1] × AnisoSite3D s`. -/
abbrev AnisoTempConfig (N : ℕ) (s : Fin 3 → ℕ) := AnisoSite3D s → SUN N

instance instNonemptyAnisoSliceConfig (N : ℕ) (s : Fin 3 → ℕ) :
    Nonempty (AnisoSliceConfig N s) :=
  ⟨fun _ => 1⟩

instance instSecondCountableAnisoSlice (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] :
    SecondCountableTopology (AnisoSliceConfig N s) := by
  unfold AnisoSliceConfig; infer_instance

instance instOpensMeasurableAnisoSlice (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] :
    OpensMeasurableSpace (AnisoSliceConfig N s) := by
  unfold AnisoSliceConfig; infer_instance

instance instSecondCountableAnisoTemp (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] :
    SecondCountableTopology (AnisoTempConfig N s) := by
  unfold AnisoTempConfig; infer_instance

instance instOpensMeasurableAnisoTemp (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] :
    OpensMeasurableSpace (AnisoTempConfig N s) := by
  unfold AnisoTempConfig; infer_instance

noncomputable def anisoSliceHaar (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] :
    Measure (AnisoSliceConfig N s) :=
  Measure.pi fun _ => sunHaar N

instance instIsProbabilityMeasureAnisoSliceHaar (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] :
    IsProbabilityMeasure (anisoSliceHaar N s) := by
  unfold anisoSliceHaar; infer_instance

noncomputable def anisoTempHaar (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] :
    Measure (AnisoTempConfig N s) :=
  Measure.pi fun _ => sunHaar N

instance instIsProbabilityMeasureAnisoTempHaar (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] :
    IsProbabilityMeasure (anisoTempHaar N s) := by
  unfold anisoTempHaar; infer_instance

abbrev AnisoMagPlaq3D (s : Fin 3 → ℕ) :=
  AnisoSite3D s × { p : Fin 3 × Fin 3 // p.1 < p.2 }

def anisoMagPlaqHolonomy {N : ℕ} {s : Fin 3 → ℕ}
    (u : AnisoSliceConfig N s) (P : AnisoMagPlaq3D s) : SUN N :=
  u (P.1, P.2.1.1) * u (shiftAnisoSite3D P.1 P.2.1.1, P.2.1.2) *
    (u (shiftAnisoSite3D P.1 P.2.1.2, P.2.1.1))⁻¹ * (u (P.1, P.2.1.2))⁻¹

def anisoElecPlaqHolonomy {N : ℕ} {s : Fin 3 → ℕ}
    (u₀ : AnisoSliceConfig N s) (v : AnisoTempConfig N s) (u₁ : AnisoSliceConfig N s)
    (q : AnisoSite3D s × Fin 3) : SUN N :=
  v q.1 * u₁ (q.1, q.2) * (v (shiftAnisoSite3D q.1 q.2))⁻¹ * (u₀ (q.1, q.2))⁻¹

noncomputable def anisoMagneticAction {N : ℕ} {s : Fin 3 → ℕ} [∀ i, NeZero (s i)]
    (β : ℝ) (u : AnisoSliceConfig N s) : ℝ :=
  β * ∑ P : AnisoMagPlaq3D s, (1 - ((anisoMagPlaqHolonomy u P).1.trace.re) / (N : ℝ))

noncomputable def anisoElectricAction {N : ℕ} {s : Fin 3 → ℕ} [∀ i, NeZero (s i)]
    (β : ℝ) (u₀ : AnisoSliceConfig N s) (v : AnisoTempConfig N s)
    (u₁ : AnisoSliceConfig N s) : ℝ :=
  β * ∑ q : AnisoSite3D s × Fin 3,
    (1 - ((anisoElecPlaqHolonomy u₀ v u₁ q).1.trace.re) / (N : ℝ))

/-- Symmetric 1-slab Boltzmann factor across `[t, t + 1]`. -/
noncomputable def anisoSlabWeight {N : ℕ} {s : Fin 3 → ℕ} [∀ i, NeZero (s i)]
    (β : ℝ) (u₀ : AnisoSliceConfig N s) (v : AnisoTempConfig N s)
    (u₁ : AnisoSliceConfig N s) : ℝ :=
  Real.exp (-((1 / 2 : ℝ) * anisoMagneticAction β u₀ +
    anisoElectricAction β u₀ v u₁ +
    (1 / 2 : ℝ) * anisoMagneticAction β u₁))

private lemma continuous_sun_trace_re {N : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → SUN N} (hf : Continuous f) :
    Continuous (fun x => ((f x).1.trace.re)) := by
  have hsum : (fun x => ((f x).1.trace.re)) =
      fun x => ∑ i : Fin N, (((f x).1 i i).re) := by
    funext x
    change Complex.reAddGroupHom (∑ i : Fin N, (f x).1 i i) = _
    exact map_sum Complex.reAddGroupHom _ _
  rw [hsum]
  refine continuous_finsetSum _ fun i _ => ?_
  have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
    exact (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp (hentry.comp (continuous_subtype_val.comp hf))

theorem continuous_anisoMagneticAction {N : ℕ} {s : Fin 3 → ℕ} [∀ i, NeZero (s i)] (β : ℝ) :
    Continuous (anisoMagneticAction (N := N) (s := s) β) := by
  unfold anisoMagneticAction
  refine continuous_const.mul (continuous_finsetSum _ fun P _ => ?_)
  refine continuous_const.sub ((continuous_sun_trace_re ?_).div_const _)
  unfold anisoMagPlaqHolonomy
  exact (((continuous_apply (P.1, P.2.1.1)).mul
    (continuous_apply (shiftAnisoSite3D P.1 P.2.1.1, P.2.1.2))).mul
    (continuous_apply (shiftAnisoSite3D P.1 P.2.1.2, P.2.1.1)).inv).mul
    (continuous_apply (P.1, P.2.1.2)).inv

theorem continuous_anisoElectricAction {N : ℕ} {s : Fin 3 → ℕ} [∀ i, NeZero (s i)] (β : ℝ) :
    Continuous (fun p : (AnisoSliceConfig N s × AnisoSliceConfig N s) × AnisoTempConfig N s =>
      anisoElectricAction β p.1.1 p.2 p.1.2) := by
  unfold anisoElectricAction
  refine continuous_const.mul (continuous_finsetSum _ fun q _ => ?_)
  refine continuous_const.sub ((continuous_sun_trace_re ?_).div_const _)
  unfold anisoElecPlaqHolonomy
  have c1 : Continuous (fun p : (AnisoSliceConfig N s × AnisoSliceConfig N s) ×
      AnisoTempConfig N s => p.2 q.1) := (continuous_apply q.1).comp continuous_snd
  have c2 : Continuous (fun p : (AnisoSliceConfig N s × AnisoSliceConfig N s) ×
      AnisoTempConfig N s => p.1.2 (q.1, q.2)) :=
    (continuous_apply (q.1, q.2)).comp (continuous_snd.comp continuous_fst)
  have c3 : Continuous (fun p : (AnisoSliceConfig N s × AnisoSliceConfig N s) ×
      AnisoTempConfig N s => (p.2 (shiftAnisoSite3D q.1 q.2))⁻¹) :=
    ((continuous_apply (shiftAnisoSite3D q.1 q.2)).comp continuous_snd).inv
  have c4 : Continuous (fun p : (AnisoSliceConfig N s × AnisoSliceConfig N s) ×
      AnisoTempConfig N s => (p.1.1 (q.1, q.2))⁻¹) :=
    ((continuous_apply (q.1, q.2)).comp (continuous_fst.comp continuous_fst)).inv
  exact ((c1.mul c2).mul c3).mul c4

theorem continuous_anisoSlabWeight {N : ℕ} {s : Fin 3 → ℕ} [∀ i, NeZero (s i)] (β : ℝ) :
    Continuous (fun p : (AnisoSliceConfig N s × AnisoSliceConfig N s) × AnisoTempConfig N s =>
      anisoSlabWeight β p.1.1 p.2 p.1.2) := by
  unfold anisoSlabWeight
  have cm0 : Continuous (fun p : (AnisoSliceConfig N s × AnisoSliceConfig N s) ×
      AnisoTempConfig N s => (1 / 2 : ℝ) * anisoMagneticAction β p.1.1) :=
    continuous_const.mul
      ((continuous_anisoMagneticAction (N := N) (s := s) β).comp
        (continuous_fst.comp continuous_fst))
  have cm1 : Continuous (fun p : (AnisoSliceConfig N s × AnisoSliceConfig N s) ×
      AnisoTempConfig N s => (1 / 2 : ℝ) * anisoMagneticAction β p.1.2) :=
    continuous_const.mul
      ((continuous_anisoMagneticAction (N := N) (s := s) β).comp
        (continuous_snd.comp continuous_fst))
  exact Real.continuous_exp.comp (((cm0.add (continuous_anisoElectricAction β)).add cm1).neg)

/-- **1-Step Anisotropic Spatial-Slice Transfer Kernel `T_{s, β}(u₀, u₁)`**:
Symmetric positive integral kernel across a single Euclidean time step on `AnisoSite3D s`. -/
noncomputable def anisoUnitSliceKernel
    (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] (β : ℝ)
    (u₀ u₁ : AnisoSliceConfig N s) : ℝ :=
  ∫ v : AnisoTempConfig N s, anisoSlabWeight β u₀ v u₁ ∂(anisoTempHaar N s)

theorem continuous_anisoUnitSliceKernel
    (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] (β : ℝ) :
    Continuous (Function.uncurry (anisoUnitSliceKernel N s β)) := by
  have hc := continuous_parametric_integral_of_continuous (μ := anisoTempHaar N s)
    (f := fun (u : AnisoSliceConfig N s × AnisoSliceConfig N s) (v : AnisoTempConfig N s) =>
      anisoSlabWeight β u.1 v u.2)
    ((continuous_anisoSlabWeight (N := N) (s := s) β).congr fun ⟨⟨_, _⟩, _⟩ => rfl)
    (s := (Set.univ : Set (AnisoTempConfig N s))) isCompact_univ
  rw [Measure.restrict_univ] at hc
  exact hc.congr fun ⟨_, _⟩ => rfl

theorem anisoUnitSliceKernel_pos
    (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] (β : ℝ)
    (u₀ u₁ : AnisoSliceConfig N s) :
    0 < anisoUnitSliceKernel N s β u₀ u₁ := by
  let g : AnisoTempConfig N s → ℝ := fun v => anisoSlabWeight β u₀ v u₁
  have hg_c : Continuous g := by
    have hc_arg : Continuous (fun v : AnisoTempConfig N s => ((u₀, u₁), v)) :=
      continuous_const.prodMk continuous_id
    exact ((continuous_anisoSlabWeight (N := N) (s := s) β).comp hc_arg).congr fun _ => rfl
  obtain ⟨vm, _, hvm⟩ := isCompact_univ.exists_isMinOn
    (⟨fun _ => 1, Set.mem_univ _⟩ : (Set.univ : Set (AnisoTempConfig N s)).Nonempty)
    hg_c.continuousOn
  have hle : (∫ _v, g vm ∂(anisoTempHaar N s)) ≤ anisoUnitSliceKernel N s β u₀ u₁ :=
    integral_mono (integrable_const _)
      (hg_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun v => hvm (Set.mem_univ v))
  have hc : (∫ _v, g vm ∂(anisoTempHaar N s)) = g vm := by simp [Measure.real, measure_univ]
  exact lt_of_lt_of_le (Real.exp_pos _) (hc ▸ hle)

/-- Exact symmetry `T_{s, β}(u₀, u₁) = T_{s, β}(u₁, u₀)` via coordinatewise inversion `v ↦ v⁻¹`. -/
theorem anisoUnitSliceKernel_symm
    (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] (β : ℝ)
    (u₀ u₁ : AnisoSliceConfig N s) :
    anisoUnitSliceKernel N s β u₀ u₁ = anisoUnitSliceKernel N s β u₁ u₀ := by
  let invEquiv : AnisoTempConfig N s ≃ᵐ AnisoTempConfig N s :=
    MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.inv (SUN N)
  have hmp : MeasurePreserving invEquiv (anisoTempHaar N s) (anisoTempHaar N s) :=
    MeasureTheory.measurePreserving_pi
      (fun _ : AnisoSite3D s => sunHaar N) (fun _ : AnisoSite3D s => sunHaar N)
      fun _ => Measure.measurePreserving_inv (sunHaar N)
  unfold anisoUnitSliceKernel
  rw [← hmp.integral_comp' (fun v => anisoSlabWeight β u₁ v u₀)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  unfold anisoSlabWeight
  congr 1; congr 1
  have helec : anisoElectricAction β u₁ (invEquiv v) u₀ = anisoElectricAction β u₀ v u₁ := by
    unfold anisoElectricAction
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    let A : SUN N := (v q.1)⁻¹
    let B : SUN N := u₀ (q.1, q.2) * v (shiftAnisoSite3D q.1 q.2) * (u₁ (q.1, q.2))⁻¹
    have hlhs : anisoElecPlaqHolonomy u₁ (invEquiv v) u₀ q = A * B := by
      unfold anisoElecPlaqHolonomy
      have hv1 : invEquiv v q.1 = (v q.1)⁻¹ := rfl
      have hv2 : invEquiv v (shiftAnisoSite3D q.1 q.2) = (v (shiftAnisoSite3D q.1 q.2))⁻¹ := rfl
      rw [hv1, hv2]
      dsimp only [A, B]
      group
    have hrhs_inv : (anisoElecPlaqHolonomy u₀ v u₁ q)⁻¹ = B * A := by
      unfold anisoElecPlaqHolonomy
      dsimp only [A, B]
      group
    have htr_ab : (A * B).1.trace = (B * A).1.trace :=
      Matrix.trace_mul_comm A.1 B.1
    have htr_inv : ((anisoElecPlaqHolonomy u₀ v u₁ q)⁻¹).1.trace.re =
        (anisoElecPlaqHolonomy u₀ v u₁ q).1.trace.re := by
      rw [coe_inv_sun, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    rw [hlhs, htr_ab, ← hrhs_inv, htr_inv]
  rw [helec]; ring

/-- **`m`-Step Anisotropic Spatial-Slice Transfer Semigroup `T^{(m)}_{s, β}`** (`m ≥ 1`):
`T^{(m + 1)} = kernelIterCompose μ T m T`. -/
noncomputable def anisoIterSliceKernel
    (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] (β : ℝ) :
    ℕ → AnisoSliceConfig N s → AnisoSliceConfig N s → ℝ
  | 0 => anisoUnitSliceKernel N s β
  | n + 1 => kernelIterCompose (anisoSliceHaar N s) (anisoUnitSliceKernel N s β) n
      (anisoUnitSliceKernel N s β)

private lemma kernelIterCompose_step_left
    {S : Type*} [MeasurableSpace S] (μ : Measure S) (T : S → S → ℝ) :
    ∀ (n : ℕ) (R : S → S → ℝ),
      kernelIterCompose μ T (n + 1) R = kernelCompose μ (kernelIterCompose μ T n R) T
  | 0, _R => rfl
  | n + 1, R => kernelIterCompose_step_left μ T n (kernelCompose μ R T)

theorem anisoIterSliceKernel_succ
    (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] (β : ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    anisoIterSliceKernel N s β (m + 1) =
      kernelCompose (anisoSliceHaar N s)
        (anisoIterSliceKernel N s β m) (anisoUnitSliceKernel N s β) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact kernelIterCompose_step_left (anisoSliceHaar N s) (anisoUnitSliceKernel N s β) k
    (anisoUnitSliceKernel N s β)

theorem continuous_anisoIterSliceKernel
    (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] (β : ℝ) :
    ∀ m : ℕ, Continuous (Function.uncurry (anisoIterSliceKernel N s β m))
  | 0 => continuous_anisoUnitSliceKernel N s β
  | 1 => continuous_anisoUnitSliceKernel N s β
  | k + 2 => by
      rw [anisoIterSliceKernel_succ N s β (Nat.le_add_left 1 k)]
      exact continuous_kernelCompose (anisoSliceHaar N s)
        (continuous_anisoIterSliceKernel N s β (k + 1))
        (continuous_anisoUnitSliceKernel N s β)

theorem anisoIterSliceKernel_pos
    (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] (β : ℝ) :
    ∀ (m : ℕ) (u₀ u₁ : AnisoSliceConfig N s), 0 < anisoIterSliceKernel N s β m u₀ u₁
  | 0, u₀, u₁ => anisoUnitSliceKernel_pos N s β u₀ u₁
  | 1, u₀, u₁ => anisoUnitSliceKernel_pos N s β u₀ u₁
  | k + 2, u₀, u₁ => by
      rw [anisoIterSliceKernel_succ N s β (Nat.le_add_left 1 k)]
      exact kernelCompose_pos (anisoSliceHaar N s)
        (continuous_anisoIterSliceKernel N s β (k + 1))
        (continuous_anisoUnitSliceKernel N s β)
        (anisoIterSliceKernel_pos N s β (k + 1))
        (anisoUnitSliceKernel_pos N s β) u₀ u₁

/-- Exact semigroup closure `T^{(m₁ + m₂)} = T^{(m₁)} ⋆ T^{(m₂)}` for all `m₁, m₂ ≥ 1`. -/
theorem anisoIterSliceKernel_add
    (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] (β : ℝ)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (u₀ u₂ : AnisoSliceConfig N s) :
    anisoIterSliceKernel N s β (m₁ + m₂) u₀ u₂ =
      kernelCompose (anisoSliceHaar N s)
        (anisoIterSliceKernel N s β m₁) (anisoIterSliceKernel N s β m₂) u₀ u₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm₂
  clear hm₂
  induction k generalizing u₂ with
  | zero =>
      have h_one : anisoIterSliceKernel N s β (0 + 1) = anisoUnitSliceKernel N s β := rfl
      rw [h_one]
      exact congrFun (congrFun (anisoIterSliceKernel_succ N s β hm₁) u₀) u₂
  | succ k ih =>
      have h1 : m₁ + (k + 1 + 1) = (m₁ + (k + 1)) + 1 := by omega
      rw [h1, anisoIterSliceKernel_succ N s β (by omega : 1 ≤ m₁ + (k + 1)),
        anisoIterSliceKernel_succ N s β (Nat.le_add_left 1 k)]
      have hlhs : kernelCompose (anisoSliceHaar N s)
          (anisoIterSliceKernel N s β (m₁ + (k + 1))) (anisoUnitSliceKernel N s β) u₀ u₂ =
          kernelCompose (anisoSliceHaar N s)
            (kernelCompose (anisoSliceHaar N s)
              (anisoIterSliceKernel N s β m₁) (anisoIterSliceKernel N s β (k + 1)))
            (anisoUnitSliceKernel N s β) u₀ u₂ := by
        unfold kernelCompose
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        change anisoIterSliceKernel N s β (m₁ + (k + 1)) u₀ y *
          anisoUnitSliceKernel N s β y u₂ =
          kernelCompose (anisoSliceHaar N s)
            (anisoIterSliceKernel N s β m₁) (anisoIterSliceKernel N s β (k + 1)) u₀ y *
            anisoUnitSliceKernel N s β y u₂
        rw [ih y]
      rw [hlhs]
      exact kernelCompose_assoc (anisoSliceHaar N s)
        (continuous_anisoIterSliceKernel N s β m₁)
        (continuous_anisoIterSliceKernel N s β (k + 1))
        (continuous_anisoUnitSliceKernel N s β) u₀ u₂

theorem anisoIterSliceKernel_symm
    (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] (β : ℝ) :
    ∀ (m : ℕ) (u₀ u₁ : AnisoSliceConfig N s),
      anisoIterSliceKernel N s β m u₀ u₁ = anisoIterSliceKernel N s β m u₁ u₀
  | 0, u₀, u₁ => anisoUnitSliceKernel_symm N s β u₀ u₁
  | 1, u₀, u₁ => anisoUnitSliceKernel_symm N s β u₀ u₁
  | k + 2, u₀, u₁ => by
      have h1 : k + 2 = (k + 1) + 1 := rfl
      have h_one : anisoIterSliceKernel N s β 1 = anisoUnitSliceKernel N s β := rfl
      rw [h1, anisoIterSliceKernel_add N s β (Nat.le_add_left 1 k) (le_refl 1) u₀ u₁,
        kernelCompose_comm_of_symm (anisoSliceHaar N s)
          (anisoIterSliceKernel_symm N s β (k + 1))
          (by rw [h_one]; exact anisoUnitSliceKernel_symm N s β) u₀ u₁,
        ← anisoIterSliceKernel_add N s β (le_refl 1) (Nat.le_add_left 1 k) u₁ u₀,
        Nat.add_comm 1 (k + 1)]

/-- Bijection `Fin m ≃ ZMod m` (`m ≥ 1`) mapping `t ↦ (t.val : ZMod m)`. -/
def finEquivZMod (m : ℕ) [NeZero m] : Fin m ≃ ZMod m where
  toFun t := (t.val : ZMod m)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv t := Fin.ext (ZMod.val_natCast_of_lt t.isLt)
  right_inv z := ZMod.natCast_zmod_val z

theorem finEquivZMod_add_one {m : ℕ} [NeZero m] (t : Fin m) :
    finEquivZMod m t + 1 = finEquivZMod m (finCyclicSucc t) := by
  change (t.val : ZMod m) + 1 = (((t.val + 1) % m : ℕ) : ZMod m)
  by_cases h : t.val + 1 < m
  · rw [Nat.mod_eq_of_lt h, Nat.cast_add, Nat.cast_one]
  · have heq : t.val + 1 = m := by have := t.isLt; omega
    have hcast : (t.val : ZMod m) + 1 = ((t.val + 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hcast, heq, Nat.mod_self, ZMod.natCast_self, Nat.cast_zero]

/-- 4D site equivalence `Fin m × AnisoSite3D s ≃ Site4D (anisoTorusDim m s)`. -/
def anisoSiteEquiv (m : ℕ) [NeZero m] (s : Fin 3 → ℕ) :
    Fin m × AnisoSite3D s ≃ Site4D (anisoTorusDim m s) where
  toFun p := Fin.cases (finEquivZMod m p.1) p.2
  invFun X := ((finEquivZMod m).symm (X 0), fun i => X i.succ)
  left_inv p := Prod.ext ((finEquivZMod m).left_inv p.1) rfl
  right_inv X := funext fun μ => Fin.cases ((finEquivZMod m).right_inv (X 0)) (fun _ => rfl) μ

theorem anisoSiteEquiv_shiftSite_zero {m : ℕ} [NeZero m] {s : Fin 3 → ℕ}
    (t : Fin m) (x : AnisoSite3D s) :
    shiftSite (anisoSiteEquiv m s (t, x)) 0 = anisoSiteEquiv m s (finCyclicSucc t, x) := by
  funext μ
  refine Fin.cases ?_ (fun i => ?_) μ
  · unfold shiftSite
    rw [Function.update_self]
    exact finEquivZMod_add_one t
  · unfold shiftSite
    rw [Function.update_of_ne (Fin.succ_ne_zero i)]
    rfl

theorem anisoSiteEquiv_shiftSite_succ {m : ℕ} [NeZero m] {s : Fin 3 → ℕ}
    (t : Fin m) (x : AnisoSite3D s) (i : Fin 3) :
    shiftSite (anisoSiteEquiv m s (t, x)) i.succ = anisoSiteEquiv m s (t, shiftAnisoSite3D x i) := by
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · unfold shiftSite
    rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]
    rfl
  · unfold shiftSite shiftAnisoSite3D
    by_cases hij : j = i
    · subst hij
      rw [Function.update_self]
      change _ = Function.update x j (x j + 1) j
      rw [Function.update_self]
      rfl
    · have hne : j.succ ≠ i.succ := fun h => hij (Fin.succ_inj.mp h)
      rw [Function.update_of_ne hne]
      change x j = Function.update x i (x i + 1) j
      rw [Function.update_of_ne hij]

/-- 4D link equivalence decomposing `Link4D (anisoTorusDim m s)` into `m` spatial slices and `m`
temporal link layers. -/
def anisoLinkEquiv (m : ℕ) [NeZero m] (s : Fin 3 → ℕ) :
    (Fin m × (AnisoSite3D s × Fin 3)) ⊕ (Fin m × AnisoSite3D s) ≃
      Link4D (anisoTorusDim m s) where
  toFun
    | Sum.inl (t, (x, i)) => (anisoSiteEquiv m s (t, x), i.succ)
    | Sum.inr (t, x) => (anisoSiteEquiv m s (t, x), 0)
  invFun e :=
    Fin.cases
      (Sum.inr ((anisoSiteEquiv m s).symm e.1))
      (fun i => Sum.inl (((anisoSiteEquiv m s).symm e.1).1, (((anisoSiteEquiv m s).symm e.1).2, i)))
      e.2
  left_inv
    | Sum.inl (t, (x, i)) => by simp
    | Sum.inr (t, x) => by simp
  right_inv := fun ⟨X, μ⟩ => by
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp
    · simp

/-- Measure-preserving assembly equivalence
`(Fin m → AnisoSliceConfig N s) × (Fin m → AnisoTempConfig N s) ≃ᵐ GaugeConfig N (anisoTorusDim m s)`. -/
noncomputable def assembleAnisoMeasurableEquiv
    (N m : ℕ) [NeZero m] (s : Fin 3 → ℕ) :
    (Fin m → AnisoSliceConfig N s) × (Fin m → AnisoTempConfig N s) ≃ᵐ
      GaugeConfig N (anisoTorusDim m s) :=
  (((uncurryPiMeasurableEquiv (Fin m) (AnisoSite3D s × Fin 3) (SUN N)).prodCongr
      (uncurryPiMeasurableEquiv (Fin m) (AnisoSite3D s) (SUN N))).trans
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : (Fin m × (AnisoSite3D s × Fin 3)) ⊕ (Fin m × AnisoSite3D s) => SUN N)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ : Link4D (anisoTorusDim m s) => SUN N) (anisoLinkEquiv m s))

theorem measurePreserving_assembleAnisoMeasurableEquiv
    (N m : ℕ) [NeZero m] (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] :
    MeasurePreserving (assembleAnisoMeasurableEquiv N m s)
      ((Measure.pi fun _ : Fin m => anisoSliceHaar N s).prod
        (Measure.pi fun _ : Fin m => anisoTempHaar N s))
      (configHaar N (anisoTorusDim m s)) := by
  unfold assembleAnisoMeasurableEquiv anisoSliceHaar anisoTempHaar configHaar
  have h1 : MeasurePreserving
      ((uncurryPiMeasurableEquiv (Fin m) (AnisoSite3D s × Fin 3) (SUN N)).prodCongr
        (uncurryPiMeasurableEquiv (Fin m) (AnisoSite3D s) (SUN N)))
      ((Measure.pi fun _ : Fin m => Measure.pi fun _ : AnisoSite3D s × Fin 3 => sunHaar N).prod
        (Measure.pi fun _ : Fin m => Measure.pi fun _ : AnisoSite3D s => sunHaar N))
      ((Measure.pi fun _ : Fin m × (AnisoSite3D s × Fin 3) => sunHaar N).prod
        (Measure.pi fun _ : Fin m × AnisoSite3D s => sunHaar N)) :=
    (measurePreserving_uncurryPi (I := Fin m) (J := AnisoSite3D s × Fin 3) (sunHaar N)).prod
      (measurePreserving_uncurryPi (I := Fin m) (J := AnisoSite3D s) (sunHaar N))
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : (Fin m × (AnisoSite3D s × Fin 3)) ⊕ (Fin m × AnisoSite3D s) => SUN N)).symm
      ((Measure.pi fun _ : Fin m × (AnisoSite3D s × Fin 3) => sunHaar N).prod
        (Measure.pi fun _ : Fin m × AnisoSite3D s => sunHaar N))
      (Measure.pi fun _ : (Fin m × (AnisoSite3D s × Fin 3)) ⊕ (Fin m × AnisoSite3D s) =>
        sunHaar N) :=
    (MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : (Fin m × (AnisoSite3D s × Fin 3)) ⊕ (Fin m × AnisoSite3D s) => sunHaar N)).symm
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Link4D (anisoTorusDim m s) => SUN N)
        (anisoLinkEquiv m s))
      (Measure.pi fun _ : (Fin m × (AnisoSite3D s × Fin 3)) ⊕ (Fin m × AnisoSite3D s) =>
        sunHaar N)
      (Measure.pi fun _ : Link4D (anisoTorusDim m s) => sunHaar N) :=
    measurePreserving_piCongrLeft (fun _ : Link4D (anisoTorusDim m s) => sunHaar N)
      (anisoLinkEquiv m s)
  exact (h1.trans h2).trans h3

theorem assembleAniso_apply_zero
    {N m : ℕ} [NeZero m] {s : Fin 3 → ℕ}
    (u : Fin m → AnisoSliceConfig N s) (v : Fin m → AnisoTempConfig N s)
    (t : Fin m) (x : AnisoSite3D s) :
    assembleAnisoMeasurableEquiv N m s (u, v) (anisoSiteEquiv m s (t, x), 0) = v t x := by
  have heq : (anisoSiteEquiv m s (t, x), (0 : Fin 4)) = anisoLinkEquiv m s (Sum.inr (t, x)) := rfl
  rw [heq]
  let f : (Fin m × (AnisoSite3D s × Fin 3)) ⊕ (Fin m × AnisoSite3D s) → SUN N :=
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : (Fin m × (AnisoSite3D s × Fin 3)) ⊕ (Fin m × AnisoSite3D s) => SUN N)).symm
      (uncurryPiMeasurableEquiv (Fin m) (AnisoSite3D s × Fin 3) (SUN N) u,
       uncurryPiMeasurableEquiv (Fin m) (AnisoSite3D s) (SUN N) v)
  change Equiv.piCongrLeft (fun _ : Link4D (anisoTorusDim m s) => SUN N) (anisoLinkEquiv m s) f
      (anisoLinkEquiv m s (Sum.inr (t, x))) = v t x
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

theorem assembleAniso_apply_succ
    {N m : ℕ} [NeZero m] {s : Fin 3 → ℕ}
    (u : Fin m → AnisoSliceConfig N s) (v : Fin m → AnisoTempConfig N s)
    (t : Fin m) (x : AnisoSite3D s) (i : Fin 3) :
    assembleAnisoMeasurableEquiv N m s (u, v) (anisoSiteEquiv m s (t, x), i.succ) = u t (x, i) := by
  have heq : (anisoSiteEquiv m s (t, x), i.succ) = anisoLinkEquiv m s (Sum.inl (t, (x, i))) := rfl
  rw [heq]
  let f : (Fin m × (AnisoSite3D s × Fin 3)) ⊕ (Fin m × AnisoSite3D s) → SUN N :=
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : (Fin m × (AnisoSite3D s × Fin 3)) ⊕ (Fin m × AnisoSite3D s) => SUN N)).symm
      (uncurryPiMeasurableEquiv (Fin m) (AnisoSite3D s × Fin 3) (SUN N) u,
       uncurryPiMeasurableEquiv (Fin m) (AnisoSite3D s) (SUN N) v)
  change Equiv.piCongrLeft (fun _ : Link4D (anisoTorusDim m s) => SUN N) (anisoLinkEquiv m s) f
      (anisoLinkEquiv m s (Sum.inl (t, (x, i)))) = u t (x, i)
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

/-- 4D plaquette equivalence partitioning `Plaquette4D (anisoTorusDim m s)` into `m` magnetic
plaquette slices and `m` electric plaquette slabs. -/
def anisoPlaqEquiv (m : ℕ) [NeZero m] (s : Fin 3 → ℕ) :
    (Fin m × AnisoMagPlaq3D s) ⊕ (Fin m × (AnisoSite3D s × Fin 3)) ≃
      Plaquette4D (anisoTorusDim m s) where
  toFun
    | Sum.inl (t, (x, q)) =>
        ⟨(anisoSiteEquiv m s (t, x), (q.1.1.succ, q.1.2.succ)), Fin.succ_lt_succ_iff.mpr q.2⟩
    | Sum.inr (t, (x, i)) =>
        ⟨(anisoSiteEquiv m s (t, x), (0, i.succ)), Nat.zero_lt_succ i.val⟩
  invFun p :=
    let tx := (anisoSiteEquiv m s).symm p.1.1
    if hμ0 : p.1.2.1 = 0 then
      Sum.inr (tx.1, (tx.2, ⟨p.1.2.2.val - 1, by have := p.1.2.2.isLt; omega⟩))
    else
      have hμ_pos : 1 ≤ p.1.2.1.val :=
        Nat.pos_of_ne_zero fun h0 => hμ0 (Fin.ext h0)
      have hlt_val : p.1.2.1.val < p.1.2.2.val := p.2
      Sum.inl (tx.1, (tx.2,
        ⟨(⟨p.1.2.1.val - 1, by have := p.1.2.1.isLt; omega⟩,
          ⟨p.1.2.2.val - 1, by have := p.1.2.2.isLt; omega⟩),
         by change p.1.2.1.val - 1 < p.1.2.2.val - 1; omega⟩))
  left_inv
    | Sum.inl (t, (x, ⟨(i, j), hij⟩)) => by
        dsimp only
        simp only [Equiv.symm_apply_apply, Fin.succ_ne_zero, ↓reduceDIte, Fin.val_succ,
          Nat.add_sub_cancel, Fin.eta]
    | Sum.inr (t, (x, i)) => by
        dsimp only
        simp only [Equiv.symm_apply_apply, ↓reduceDIte, Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
  right_inv := fun ⟨(X, (μ, ν)), hlt⟩ => by
    apply Subtype.ext
    dsimp only
    by_cases hμ0 : μ = 0
    · subst hμ0
      simp only [↓reduceDIte]
      have hsite : anisoSiteEquiv m s ((anisoSiteEquiv m s).symm X) = X :=
        (anisoSiteEquiv m s).apply_symm_apply X
      have hν_pos : 1 ≤ ν.val := hlt
      have hν : (⟨ν.val - 1, by have := ν.isLt; omega⟩ : Fin 3).succ = ν :=
        Fin.ext (by change (ν.val - 1) + 1 = ν.val; omega)
      exact Prod.ext hsite (Prod.ext rfl hν)
    · simp only [hμ0, ↓reduceDIte]
      have hsite : anisoSiteEquiv m s ((anisoSiteEquiv m s).symm X) = X :=
        (anisoSiteEquiv m s).apply_symm_apply X
      have hμ_pos : 1 ≤ μ.val := Nat.pos_of_ne_zero fun h0 => hμ0 (Fin.ext h0)
      have hν_pos : 1 ≤ ν.val := le_trans hμ_pos (le_of_lt hlt)
      have hμ : (⟨μ.val - 1, by have := μ.isLt; omega⟩ : Fin 3).succ = μ :=
        Fin.ext (by change (μ.val - 1) + 1 = μ.val; omega)
      have hν : (⟨ν.val - 1, by have := ν.isLt; omega⟩ : Fin 3).succ = ν :=
        Fin.ext (by change (ν.val - 1) + 1 = ν.val; omega)
      exact Prod.ext hsite (Prod.ext hμ hν)

private lemma plaquetteHolonomy_assembleAniso_inl
    {N m : ℕ} [NeZero m] {s : Fin 3 → ℕ}
    (u : Fin m → AnisoSliceConfig N s) (v : Fin m → AnisoTempConfig N s)
    (t : Fin m) (P : AnisoMagPlaq3D s) :
    plaquetteHolonomy (assembleAnisoMeasurableEquiv N m s (u, v))
      (anisoPlaqEquiv m s (Sum.inl (t, P))) =
    anisoMagPlaqHolonomy (u t) P := by
  rcases P with ⟨x, ⟨⟨i, j⟩, hij⟩⟩
  have h1 := assembleAniso_apply_succ u v t x i
  have h2 := assembleAniso_apply_succ u v t (shiftAnisoSite3D x i) j
  have h3 := assembleAniso_apply_succ u v t (shiftAnisoSite3D x j) i
  have h4 := assembleAniso_apply_succ u v t x j
  have hs1 := anisoSiteEquiv_shiftSite_succ (m := m) (s := s) t x i
  have hs2 := anisoSiteEquiv_shiftSite_succ (m := m) (s := s) t x j
  change assembleAnisoMeasurableEquiv N m s (u, v) (anisoSiteEquiv m s (t, x), i.succ) *
      assembleAnisoMeasurableEquiv N m s (u, v) (shiftSite (anisoSiteEquiv m s (t, x)) i.succ, j.succ) *
      (assembleAnisoMeasurableEquiv N m s (u, v) (shiftSite (anisoSiteEquiv m s (t, x)) j.succ, i.succ))⁻¹ *
      (assembleAnisoMeasurableEquiv N m s (u, v) (anisoSiteEquiv m s (t, x), j.succ))⁻¹ =
    u t (x, i) * u t (shiftAnisoSite3D x i, j) *
      (u t (shiftAnisoSite3D x j, i))⁻¹ * (u t (x, j))⁻¹
  rw [hs1, hs2, h1, h2, h3, h4]

private lemma plaquetteHolonomy_assembleAniso_inr
    {N m : ℕ} [NeZero m] {s : Fin 3 → ℕ}
    (u : Fin m → AnisoSliceConfig N s) (v : Fin m → AnisoTempConfig N s)
    (t : Fin m) (q : AnisoSite3D s × Fin 3) :
    plaquetteHolonomy (assembleAnisoMeasurableEquiv N m s (u, v))
      (anisoPlaqEquiv m s (Sum.inr (t, q))) =
    anisoElecPlaqHolonomy (u t) (v t) (u (finCyclicSucc t)) q := by
  rcases q with ⟨x, i⟩
  have h1 := assembleAniso_apply_zero u v t x
  have h2 := assembleAniso_apply_succ u v (finCyclicSucc t) x i
  have h3 := assembleAniso_apply_zero u v t (shiftAnisoSite3D x i)
  have h4 := assembleAniso_apply_succ u v t x i
  have hs1 := anisoSiteEquiv_shiftSite_zero (m := m) (s := s) t x
  have hs2 := anisoSiteEquiv_shiftSite_succ (m := m) (s := s) t x i
  change assembleAnisoMeasurableEquiv N m s (u, v) (anisoSiteEquiv m s (t, x), 0) *
      assembleAnisoMeasurableEquiv N m s (u, v) (shiftSite (anisoSiteEquiv m s (t, x)) 0, i.succ) *
      (assembleAnisoMeasurableEquiv N m s (u, v) (shiftSite (anisoSiteEquiv m s (t, x)) i.succ, 0))⁻¹ *
      (assembleAnisoMeasurableEquiv N m s (u, v) (anisoSiteEquiv m s (t, x), i.succ))⁻¹ =
    v t x * u (finCyclicSucc t) (x, i) *
      (v t (shiftAnisoSite3D x i))⁻¹ * (u t (x, i))⁻¹
  rw [hs1, hs2, h1, h2, h3, h4]

private lemma sum_plaquette4D_aniso_eq
    (m : ℕ) [NeZero m] (s : Fin 3 → ℕ) [∀ i, NeZero (s i)]
    (β : ℝ) (f : Plaquette4D (anisoTorusDim m s) → ℝ) :
    β * (∑ p : Plaquette4D (anisoTorusDim m s), f p) =
      (∑ t : Fin m, (β * ∑ P : AnisoMagPlaq3D s, f (anisoPlaqEquiv m s (Sum.inl (t, P))))) +
        (∑ t : Fin m, (β * ∑ q : AnisoSite3D s × Fin 3, f (anisoPlaqEquiv m s (Sum.inr (t, q))))) := by
  rw [← Equiv.sum_comp (anisoPlaqEquiv m s) f, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, mul_add, Finset.mul_sum, Finset.mul_sum]

private lemma sum_slab_symmetrize_eq {m : ℕ} [NeZero m] (a b : Fin m → ℝ) :
    (∑ t : Fin m, a t) + (∑ t : Fin m, b t) =
      ∑ t : Fin m, ((1 / 2 : ℝ) * a t + b t + (1 / 2 : ℝ) * a (finCyclicSucc t)) := by
  have hcyc : (∑ t : Fin m, a (finCyclicSucc t)) = ∑ t : Fin m, a t :=
    Equiv.sum_comp (finCyclicEquiv m) a
  calc (∑ t : Fin m, a t) + (∑ t : Fin m, b t)
      = (1 / 2 : ℝ) * (∑ t : Fin m, a t) + (∑ t : Fin m, b t) +
          (1 / 2 : ℝ) * (∑ t : Fin m, a (finCyclicSucc t)) := by
        rw [hcyc]; ring
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

theorem wilsonAction_assembleAniso
    {N m : ℕ} [NeZero m] {s : Fin 3 → ℕ} [∀ i, NeZero (s i)] (β : ℝ)
    (u : Fin m → AnisoSliceConfig N s) (v : Fin m → AnisoTempConfig N s) :
    wilsonAction β (assembleAnisoMeasurableEquiv N m s (u, v)) =
      ∑ t : Fin m,
        ((1 / 2 : ℝ) * anisoMagneticAction β (u t) +
          anisoElectricAction β (u t) (v t) (u (finCyclicSucc t)) +
          (1 / 2 : ℝ) * anisoMagneticAction β (u (finCyclicSucc t))) := by
  have hsplit := sum_plaquette4D_aniso_eq m s β
    (fun p => 1 - ((plaquetteHolonomy (assembleAnisoMeasurableEquiv N m s (u, v)) p).1.trace.re) /
      (N : ℝ))
  have hmag : (∑ t : Fin m, (β * ∑ P : AnisoMagPlaq3D s,
      (1 - ((plaquetteHolonomy (assembleAnisoMeasurableEquiv N m s (u, v))
        (anisoPlaqEquiv m s (Sum.inl (t, P)))).1.trace.re) / (N : ℝ)))) =
      ∑ t : Fin m, anisoMagneticAction β (u t) :=
    Finset.sum_congr rfl fun t _ =>
      congrArg (β * ·) (Finset.sum_congr rfl fun P _ =>
        congrArg (fun M : SUN N => 1 - M.1.trace.re / (N : ℝ))
          (plaquetteHolonomy_assembleAniso_inl u v t P))
  have helec : (∑ t : Fin m, (β * ∑ q : AnisoSite3D s × Fin 3,
      (1 - ((plaquetteHolonomy (assembleAnisoMeasurableEquiv N m s (u, v))
        (anisoPlaqEquiv m s (Sum.inr (t, q)))).1.trace.re) / (N : ℝ)))) =
      ∑ t : Fin m, anisoElectricAction β (u t) (v t) (u (finCyclicSucc t)) :=
    Finset.sum_congr rfl fun t _ =>
      congrArg (β * ·) (Finset.sum_congr rfl fun q _ =>
        congrArg (fun M : SUN N => 1 - M.1.trace.re / (N : ℝ))
          (plaquetteHolonomy_assembleAniso_inr u v t q))
  exact (hsplit.trans (congrArg₂ (· + ·) hmag helec)).trans
    (sum_slab_symmetrize_eq (fun t => anisoMagneticAction β (u t))
      (fun t => anisoElectricAction β (u t) (v t) (u (finCyclicSucc t))))

theorem boltzmannWeight_assembleAniso
    {N m : ℕ} [NeZero m] {s : Fin 3 → ℕ} [∀ i, NeZero (s i)] (β : ℝ)
    (u : Fin m → AnisoSliceConfig N s) (v : Fin m → AnisoTempConfig N s) :
    boltzmannWeight β (assembleAnisoMeasurableEquiv N m s (u, v)) =
      ∏ t : Fin m, anisoSlabWeight β (u t) (v t) (u (finCyclicSucc t)) := by
  unfold boltzmannWeight anisoSlabWeight
  rw [wilsonAction_assembleAniso β u v, ← Finset.sum_neg_distrib, Real.exp_sum]

/-- **Exact Cyclic Trace Formula for Arbitrary Anisotropic 4-Tori `(m, s₁, s₂, s₃)` (`m ≥ 1`)**:
`partitionFunction N (anisoTorusDim m s) β = ∫ u₀, anisoIterSliceKernel N s β m u₀ u₀ ∂μ_s`. -/
theorem partitionFunction_aniso_eq_integral_iterSliceKernel_diag
    (N m : ℕ) [NeZero m] (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] (β : ℝ) :
    partitionFunction N (anisoTorusDim m s) β =
      ∫ u₀ : AnisoSliceConfig N s,
        anisoIterSliceKernel N s β m u₀ u₀ ∂(anisoSliceHaar N s) := by
  let μ_prod := (Measure.pi fun _ : Fin m => anisoSliceHaar N s).prod
    (Measure.pi fun _ : Fin m => anisoTempHaar N s)
  have hmp := measurePreserving_assembleAnisoMeasurableEquiv N m s
  unfold partitionFunction
  rw [← hmp.integral_comp' (boltzmannWeight β)]
  have hcongr : (∫ p : (Fin m → AnisoSliceConfig N s) × (Fin m → AnisoTempConfig N s),
      boltzmannWeight β (assembleAnisoMeasurableEquiv N m s p) ∂μ_prod) =
      ∫ p : (Fin m → AnisoSliceConfig N s) × (Fin m → AnisoTempConfig N s),
        (∏ t : Fin m, anisoSlabWeight β (p.1 t) (p.2 t) (p.1 (finCyclicSucc t))) ∂μ_prod :=
    integral_congr_ae (Filter.Eventually.of_forall fun ⟨u, v⟩ => boltzmannWeight_assembleAniso β u v)
  change (∫ p, boltzmannWeight β (assembleAnisoMeasurableEquiv N m s p) ∂μ_prod) = _
  rw [hcongr]
  have hcyc := integral_prod_pi_fin_cyclic_weight_eq
    (anisoSliceHaar N s) (anisoTempHaar N s) m (anisoSlabWeight β)
    (continuous_anisoSlabWeight (N := N) (s := s) β)
  dsimp only at hcyc
  change (∫ p, (∏ t : Fin m, anisoSlabWeight β (p.1 t) (p.2 t) (p.1 (finCyclicSucc t))) ∂μ_prod) = _
  rw [hcyc]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rfl

/-- Congruence of `partitionFunction N L β` under side-length tuple equality `L₁ = L₂`. -/
theorem anisoPartitionFunction_congr_dim (N : ℕ)
    {L₁ L₂ : Fin 4 → ℕ} [h₁ : ∀ μ, NeZero (L₁ μ)] [h₂ : ∀ μ, NeZero (L₂ μ)]
    (hL : L₁ = L₂) (β : ℝ) :
    partitionFunction N L₁ β = partitionFunction N L₂ β := by
  subst hL
  have hinst : h₁ = h₂ := Subsingleton.elim _ _
  subst hinst
  rfl

/-- Congruence of `singleTorusPartitionDefect N b β` under scale equality `b₁ = b₂`. -/
theorem singleTorusPartitionDefect_congr (N : ℕ)
    {b₁ b₂ : ℕ} [h₁ : NeZero b₁] [h₂ : NeZero b₂]
    (hb : b₁ = b₂) (β : ℝ) :
    singleTorusPartitionDefect N b₁ β = singleTorusPartitionDefect N b₂ β := by
  subst hb
  have hinst : h₁ = h₂ := Subsingleton.elim _ _
  subst hinst
  rfl

/-- **Half-Torus `L²` Representation on Arbitrary Even-Time Anisotropic 4-Tori `(2k, s₁, s₂, s₃)`**:
`partitionFunction N (anisoTorusDim (2 * k) s) β = ∫∫ (anisoIterSliceKernel N s β k u₀ u₁)² ∂μ ∂μ`. -/
theorem partitionFunction_aniso_even_eq_integral_iterSliceKernel_sq
    (N k : ℕ) [NeZero k] (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] (β : ℝ) :
    partitionFunction N (anisoTorusDim (2 * k) s) β =
      ∫ u₀ : AnisoSliceConfig N s,
        ∫ u₁ : AnisoSliceConfig N s,
          (anisoIterSliceKernel N s β k u₀ u₁) ^ 2
        ∂(anisoSliceHaar N s) ∂(anisoSliceHaar N s) := by
  have hk1 : 1 ≤ k := NeZero.pos k
  rw [partitionFunction_aniso_eq_integral_iterSliceKernel_diag N (2 * k) s β]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => ?_)
  dsimp only
  rw [Nat.two_mul k, anisoIterSliceKernel_add N s β hk1 hk1 u₀ u₀]
  unfold kernelCompose
  refine integral_congr_ae (Filter.Eventually.of_forall fun u₁ => ?_)
  dsimp only
  rw [anisoIterSliceKernel_symm N s β k u₁ u₀, sq]

/-- **Quarter-Torus `L²` Composed Representation on `(4k, s₁, s₂, s₃)`**:
`partitionFunction N (anisoTorusDim (4 * k) s) β = ∫∫ (kernelCompose μ_s T^{(k)} T^{(k)} u₀ u₂)² ∂μ ∂μ`. -/
theorem partitionFunction_aniso_four_mul_eq_integral_compose_sq
    (N k : ℕ) [NeZero k] (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] (β : ℝ) :
    partitionFunction N (anisoTorusDim (4 * k) s) β =
      ∫ u₀ : AnisoSliceConfig N s,
        ∫ u₂ : AnisoSliceConfig N s,
          (kernelCompose (anisoSliceHaar N s)
            (anisoIterSliceKernel N s β k) (anisoIterSliceKernel N s β k) u₀ u₂) ^ 2
        ∂(anisoSliceHaar N s) ∂(anisoSliceHaar N s) := by
  have hk1 : 1 ≤ k := NeZero.pos k
  have hdim : anisoTorusDim (4 * k) s = anisoTorusDim (2 * (2 * k)) s := by
    funext μ; refine Fin.cases (by dsimp; omega) (fun _ => rfl) μ
  rw [anisoPartitionFunction_congr_dim N hdim β,
    partitionFunction_aniso_even_eq_integral_iterSliceKernel_sq N (2 * k) s β]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun u₂ => ?_)
  dsimp only
  rw [Nat.two_mul k, anisoIterSliceKernel_add N s β hk1 hk1 u₀ u₂]


/-! ## Section 3: All-Axis Doubling Positivity & Anisotropic Torus Pressure Monotonicity -/

instance instNeZeroFunctionUpdate (L : Fin 4 → ℕ) [hL : ∀ ν, NeZero (L ν)]
    (μ : Fin 4) (m : ℕ) [hm : NeZero m] (ν : Fin 4) :
    NeZero (Function.update L μ m ν) := by
  by_cases h : ν = μ
  · subst h; rw [Function.update_self]; exact hm
  · rw [Function.update_of_ne h]; exact hL ν

instance instNeZeroCompPerm (L : Fin 4 → ℕ) [hL : ∀ ν, NeZero (L ν)]
    (σ : Equiv.Perm (Fin 4)) (ν : Fin 4) :
    NeZero ((L ∘ σ) ν) :=
  hL (σ ν)

private instance instNeZeroEightMul (m : ℕ) [NeZero m] : NeZero (8 * m) :=
  ⟨by have := NeZero.ne m; omega⟩

/-- 3D transverse spatial cross-section of a 4D torus `L` transverse to axis `μ : Fin 4`. -/
def anisoSliceSides (L : Fin 4 → ℕ) (μ : Fin 4) : Fin 3 → ℕ :=
  fun i => L ((Equiv.swap (0 : Fin 4) μ) i.succ)

instance instNeZeroAnisoSliceSides (L : Fin 4 → ℕ) [hL : ∀ ν, NeZero (L ν)]
    (μ : Fin 4) (i : Fin 3) :
    NeZero (anisoSliceSides L μ i) :=
  hL _

/-- Swapping axis `0` and axis `μ` identifies `Function.update L μ m` with
`anisoTorusDim m (anisoSliceSides L μ)`, with `anisoSliceSides L μ` independent of `m`. -/
theorem partitionFunction_update_eq_aniso
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (m : ℕ) [NeZero m] (β : ℝ) :
    partitionFunction N (Function.update L μ m) β =
      partitionFunction N (anisoTorusDim m (anisoSliceSides L μ)) β := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
  have hcomp : (Function.update L μ m) ∘ σ = anisoTorusDim m (anisoSliceSides L μ) := by
    funext ν
    refine Fin.cases ?_ (fun i => ?_) ν
    · change Function.update L μ m (Equiv.swap 0 μ 0) = m
      rw [Equiv.swap_apply_left, Function.update_self]
    · change Function.update L μ m (Equiv.swap 0 μ i.succ) = L (Equiv.swap 0 μ i.succ)
      have hne : Equiv.swap (0 : Fin 4) μ i.succ ≠ μ := by
        intro heq
        have h0 : Equiv.swap (0 : Fin 4) μ i.succ = Equiv.swap (0 : Fin 4) μ 0 := by
          rw [heq, Equiv.swap_apply_left]
        exact Fin.succ_ne_zero i ((Equiv.swap (0 : Fin 4) μ).injective h0)
      rw [Function.update_of_ne hne]
  rw [← partitionFunction_comp_perm N σ (Function.update L μ m) β]
  exact anisoPartitionFunction_congr_dim N hcomp β

/-- **1-Direction Doubling Defect Along Any Spacetime Axis `μ ∈ Fin 4`**:
`axisDoublingDefect N L μ k β = log Z_N(L[μ := 2k]; β) - (1 / 2) log Z_N(L[μ := 4k]; β)`. -/
noncomputable def axisDoublingDefect
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (k : ℕ) [NeZero k] (β : ℝ) : ℝ :=
  Real.log (partitionFunction N (Function.update L μ (2 * k)) β) -
    (1 / 2 : ℝ) * Real.log (partitionFunction N (Function.update L μ (4 * k)) β)

/-- **Unconditional Nonnegativity of 1-Direction Doubling Along Any Axis `μ ∈ Fin 4`**:
`0 ≤ axisDoublingDefect N L μ k β` for all `N ≥ 0`, `L`, `μ ∈ Fin 4`, `k ≥ 1`, and `β ∈ ℝ`. -/
theorem axisDoublingDefect_nonneg
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (k : ℕ) [NeZero k] (β : ℝ) :
    0 ≤ axisDoublingDefect N L μ k β := by
  let s := anisoSliceSides L μ
  unfold axisDoublingDefect
  rw [partitionFunction_update_eq_aniso N L μ (2 * k) β,
    partitionFunction_update_eq_aniso N L μ (4 * k) β,
    partitionFunction_aniso_even_eq_integral_iterSliceKernel_sq N k s β,
    partitionFunction_aniso_four_mul_eq_integral_compose_sq N k s β]
  exact symmetricKernel_partitionDefect_nonneg (anisoSliceHaar N s)
    (anisoIterSliceKernel N s β k)
    (continuous_anisoIterSliceKernel N s β k)
    (anisoIterSliceKernel_pos N s β k)
    (anisoIterSliceKernel_symm N s β k)

/-- Direct nonnegativity when `L μ = 2 * k`:
`0 ≤ log Z_N(L; β) - (1 / 2) log Z_N(Function.update L μ (4 * k); β)`. -/
theorem log_partitionFunction_sub_half_update_four_mul_nonneg
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (k : ℕ) [NeZero k] (hLμ : L μ = 2 * k) (β : ℝ) :
    0 ≤ Real.log (partitionFunction N L β) -
      (1 / 2 : ℝ) * Real.log (partitionFunction N (Function.update L μ (4 * k)) β) := by
  have hupd : Function.update L μ (2 * k) = L := by
    rw [← hLμ, Function.update_eq_self]
  have hnn := axisDoublingDefect_nonneg N L μ k β
  unfold axisDoublingDefect at hnn
  rw [anisoPartitionFunction_congr_dim N hupd β] at hnn
  exact hnn

/-- **Finite-Volume 4D Torus Pressure (Log Partition Density per Site)**:
`torusPressure N L β = log Z_N(L; β) / (∏ μ : Fin 4, (L μ : ℝ))`. -/
noncomputable def torusPressure
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  Real.log (partitionFunction N L β) / (∏ μ : Fin 4, (L μ : ℝ))

theorem torusPressure_congr_dim (N : ℕ)
    {L₁ L₂ : Fin 4 → ℕ} [∀ μ, NeZero (L₁ μ)] [∀ μ, NeZero (L₂ μ)]
    (hL : L₁ = L₂) (β : ℝ) :
    torusPressure N L₁ β = torusPressure N L₂ β := by
  unfold torusPressure
  rw [anisoPartitionFunction_congr_dim N hL β, hL]

/-- **All-Axis Torus Pressure Monotonicity Under Scale Doubling `2k → 4k`**:
Doubling any even side length `L μ = 2 * k` to `4 * k` monotonically decreases `torusPressure`. -/
theorem torusPressure_update_four_mul_le
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (k : ℕ) [NeZero k] (hLμ : L μ = 2 * k) (β : ℝ) :
    torusPressure N (Function.update L μ (4 * k)) β ≤ torusPressure N L β := by
  have hvol_pos : 0 < (∏ ν : Fin 4, (L ν : ℝ)) :=
    Finset.prod_pos fun ν _ => Nat.cast_pos.mpr (NeZero.pos (L ν))
  have hvol_upd : (∏ ν : Fin 4, (Function.update L μ (4 * k) ν : ℝ)) =
      2 * (∏ ν : Fin 4, (L ν : ℝ)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun ν => (Function.update L μ (4 * k) ν : ℝ))
        (Finset.mem_univ μ),
      ← Finset.mul_prod_erase Finset.univ (fun ν => (L ν : ℝ)) (Finset.mem_univ μ)]
    have herase : (∏ ν ∈ Finset.univ.erase μ, (Function.update L μ (4 * k) ν : ℝ)) =
        ∏ ν ∈ Finset.univ.erase μ, (L ν : ℝ) := by
      refine Finset.prod_congr rfl fun ν hν => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hν)]
    rw [Function.update_self, hLμ, herase]
    push_cast; ring
  have hdiff : torusPressure N L β - torusPressure N (Function.update L μ (4 * k)) β =
      (Real.log (partitionFunction N L β) -
        (1 / 2 : ℝ) * Real.log (partitionFunction N (Function.update L μ (4 * k)) β)) /
      (∏ ν : Fin 4, (L ν : ℝ)) := by
    unfold torusPressure
    rw [hvol_upd]
    field_simp [ne_of_gt hvol_pos]
  have hnn := div_nonneg
    (log_partitionFunction_sub_half_update_four_mul_nonneg N L μ k hLμ β)
    (le_of_lt hvol_pos)
  linarith

/-- **Unconditional Nonnegativity of Spatial-Screening Defects `δ₁, δ₂, δ₃` in
`singleTorusSpatialScreening_telescoping_eq`** for **all** `b ≥ 1` (even or odd!). -/
theorem singleTorusSpatialScreening_defects_nonneg
    (N b : ℕ) [NeZero b] (β : ℝ) :
    let S0 := vec4Dim b (2 * b) (2 * b) (2 * b)
    let S1 := vec4Dim b (4 * b) (2 * b) (2 * b)
    let S2 := vec4Dim b (4 * b) (4 * b) (2 * b)
    let S3 := vec4Dim b (4 * b) (4 * b) (4 * b)
    0 ≤ Real.log (partitionFunction N S0 β) - (1 / 2 : ℝ) * Real.log (partitionFunction N S1 β) ∧
    0 ≤ Real.log (partitionFunction N S1 β) - (1 / 2 : ℝ) * Real.log (partitionFunction N S2 β) ∧
    0 ≤ Real.log (partitionFunction N S2 β) - (1 / 2 : ℝ) * Real.log (partitionFunction N S3 β) := by
  intro S0 S1 S2 S3
  have hu1 : Function.update S0 1 (4 * b) = S1 := by funext ν; fin_cases ν <;> rfl
  have hu2 : Function.update S1 2 (4 * b) = S2 := by funext ν; fin_cases ν <;> rfl
  have hu3 : Function.update S2 3 (4 * b) = S3 := by funext ν; fin_cases ν <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · have h := log_partitionFunction_sub_half_update_four_mul_nonneg N S0 1 b rfl β
    rwa [anisoPartitionFunction_congr_dim N hu1 β] at h
  · have h := log_partitionFunction_sub_half_update_four_mul_nonneg N S1 2 b rfl β
    rwa [anisoPartitionFunction_congr_dim N hu2 β] at h
  · have h := log_partitionFunction_sub_half_update_four_mul_nonneg N S2 3 b rfl β
    rwa [anisoPartitionFunction_congr_dim N hu3 β] at h


/-! ## Section 4: Pure-Algebraic Exterior-Square Contraction `y ≤ (5 / 4) x²` & 4-Axis Isotropic Renormalization Bootstrap (`a_N(4m) ≤ 88 a_N(2m)²`) -/

/-- Pure-algebraic exponential-logarithmic inequality:
for all `0 ≤ x ≤ 1 / 11`,
`-(1 / 2) * Real.log (1 - (1 / 2) * (Real.exp (2 * x) - 1) ^ 2) ≤ (5 / 4) * x ^ 2`
(proved solely from `Real.add_one_le_exp` via 7 dyadic squarings of `exp(x / 64)`). -/
theorem neg_half_log_one_sub_half_exp_two_mul_sub_one_sq_le
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 11) :
    -(1 / 2 : ℝ) * Real.log (1 - (1 / 2 : ℝ) * (Real.exp (2 * x) - 1) ^ 2) ≤
      (5 / 4 : ℝ) * x ^ 2 := by
  have hexp_sub : Real.exp (2 * x) - 1 ≤ (221 / 100 : ℝ) * x := by
    let y₀ : ℝ := Real.exp (x / 64)
    have hy₀_pos : 0 < y₀ := Real.exp_pos _
    have hinv : (1 - x / 64) * y₀ ≤ 1 := by
      have h1 := Real.add_one_le_exp (-(x / 64))
      have hprod : Real.exp (-(x / 64)) * y₀ = 1 := by
        dsimp only [y₀]; rw [← Real.exp_add]; simp
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hy₀_pos)
      linarith
    have hc0 : y₀ ≤ 1 + (11 / 703 : ℝ) * x := by
      have hquad : 1 ≤ (1 - x / 64) * (1 + (11 / 703 : ℝ) * x) := by nlinarith
      nlinarith
    have sq_step : ∀ {u a b : ℝ}, 0 ≤ u → u ≤ 1 + a * x →
        2 * a + a ^ 2 * (1 / 11 : ℝ) ≤ b → u ^ 2 ≤ 1 + b * x := by
      intro u a b hu hua hab
      have h1 : u ^ 2 ≤ (1 + a * x) ^ 2 := by nlinarith
      have h2 : a ^ 2 * x ^ 2 ≤ a ^ 2 * (1 / 11 : ℝ) * x := by
        have hxx : x ^ 2 ≤ (1 / 11 : ℝ) * x := by nlinarith
        nlinarith [sq_nonneg a]
      nlinarith
    have hc1 : y₀ ^ 2 ≤ 1 + (314 / 10000 : ℝ) * x :=
      sq_step (le_of_lt hy₀_pos) hc0 (by norm_num)
    have hc2 : (y₀ ^ 2) ^ 2 ≤ 1 + (629 / 10000 : ℝ) * x :=
      sq_step (sq_nonneg _) hc1 (by norm_num)
    have hc3 : ((y₀ ^ 2) ^ 2) ^ 2 ≤ 1 + (1262 / 10000 : ℝ) * x :=
      sq_step (sq_nonneg _) hc2 (by norm_num)
    have hc4 : (((y₀ ^ 2) ^ 2) ^ 2) ^ 2 ≤ 1 + (2539 / 10000 : ℝ) * x :=
      sq_step (sq_nonneg _) hc3 (by norm_num)
    have hc5 : ((((y₀ ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ 1 + (5137 / 10000 : ℝ) * x :=
      sq_step (sq_nonneg _) hc4 (by norm_num)
    have hc6 : (((((y₀ ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ 1 + (10514 / 10000 : ℝ) * x :=
      sq_step (sq_nonneg _) hc5 (by norm_num)
    have hc7 : ((((((y₀ ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ 1 + (221 / 100 : ℝ) * x :=
      sq_step (sq_nonneg _) hc6 (by norm_num)
    have hexp2x_eq : Real.exp (2 * x) = ((((((y₀ ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
      have hpow128 : ((((((y₀ ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = y₀ ^ (128 : ℕ) := by ring
      rw [hpow128]
      dsimp only [y₀]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    linarith
  have hexp_sub_nn : 0 ≤ Real.exp (2 * x) - 1 := by
    have hge1 : 1 ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith)
    linarith
  have hsq_le : (1 / 2 : ℝ) * (Real.exp (2 * x) - 1) ^ 2 ≤ (48841 / 20000 : ℝ) * x ^ 2 := by
    nlinarith
  have hexp_neg_le : Real.exp (-(5 / 2 : ℝ) * x ^ 2) ≤ 1 - (605 / 247 : ℝ) * x ^ 2 := by
    have h1 := Real.add_one_le_exp ((5 / 2 : ℝ) * x ^ 2)
    have hprod : Real.exp (-(5 / 2 : ℝ) * x ^ 2) * Real.exp ((5 / 2 : ℝ) * x ^ 2) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos_e : 0 < Real.exp (-(5 / 2 : ℝ) * x ^ 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos_e)
    have hquad : 1 ≤ (1 - (605 / 247 : ℝ) * x ^ 2) * ((5 / 2 : ℝ) * x ^ 2 + 1) := by
      have hx_sq : x ^ 2 ≤ 1 / 121 := by nlinarith
      nlinarith [sq_nonneg x]
    nlinarith
  have harg_ge : Real.exp (-(5 / 2 : ℝ) * x ^ 2) ≤
      1 - (1 / 2 : ℝ) * (Real.exp (2 * x) - 1) ^ 2 := by
    nlinarith [sq_nonneg x]
  have hlog_ge : -(5 / 2 : ℝ) * x ^ 2 ≤
      Real.log (1 - (1 / 2 : ℝ) * (Real.exp (2 * x) - 1) ^ 2) := by
    have hlog := Real.log_le_log (Real.exp_pos _) harg_ge
    rwa [Real.log_exp] at hlog
  linarith

/-- **1-Direction Spectrum-Free Quadratic Scale-Doubling Contraction (`x ≤ 1 / 11 ⟹ y ≤ (5 / 4) x²`)**:
Along any spacetime axis `μ : Fin 4` of any 4D torus `L`, if `axisDoublingDefect N L μ k β ≤ 1 / 11`,
then `axisDoublingDefect N L μ (2 * k) β ≤ (5 / 4) * (axisDoublingDefect N L μ k β) ^ 2`. -/
theorem axisDoublingDefect_double_le_five_quarters_sq
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (k : ℕ) [NeZero k] (β : ℝ)
    (hx : axisDoublingDefect N L μ k β ≤ 1 / 11) :
    axisDoublingDefect N L μ (2 * k) β ≤
      (5 / 4 : ℝ) * (axisDoublingDefect N L μ k β) ^ 2 := by
  let s := anisoSliceSides L μ
  let K := anisoIterSliceKernel N s β k
  let K₂ := kernelCompose (anisoSliceHaar N s) K K
  have hlog2 : (1 / 11 : ℝ) < (1 / 2 : ℝ) * Real.log 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; simp
    have he_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt he_pos)
      linarith
    have hlog := Real.log_le_log he_pos hle2
    rw [Real.log_exp] at hlog
    linarith
  have hx_nn : 0 ≤ axisDoublingDefect N L μ k β := axisDoublingDefect_nonneg N L μ k β
  have hx_eq : axisDoublingDefect N L μ k β =
      Real.log (∫ u₀, ∫ u₁, (K u₀ u₁) ^ 2 ∂(anisoSliceHaar N s) ∂(anisoSliceHaar N s)) -
        (1 / 2 : ℝ) * Real.log (∫ u₀, ∫ u₂, (K₂ u₀ u₂) ^ 2
          ∂(anisoSliceHaar N s) ∂(anisoSliceHaar N s)) := by
    unfold axisDoublingDefect
    rw [partitionFunction_update_eq_aniso N L μ (2 * k) β,
      partitionFunction_update_eq_aniso N L μ (4 * k) β,
      partitionFunction_aniso_even_eq_integral_iterSliceKernel_sq N k s β,
      partitionFunction_aniso_four_mul_eq_integral_compose_sq N k s β]
  have hy_eq : axisDoublingDefect N L μ (2 * k) β =
      Real.log (∫ u₀, ∫ u₂, (K₂ u₀ u₂) ^ 2 ∂(anisoSliceHaar N s) ∂(anisoSliceHaar N s)) -
        (1 / 2 : ℝ) * Real.log (∫ u₀, ∫ u₄,
          (kernelCompose (anisoSliceHaar N s) K₂ K₂ u₀ u₄) ^ 2
          ∂(anisoSliceHaar N s) ∂(anisoSliceHaar N s)) := by
    unfold axisDoublingDefect
    have h4 : 2 * (2 * k) = 4 * k := by omega
    have hupd4 : Function.update L μ (2 * (2 * k)) = Function.update L μ (4 * k) := by rw [h4]
    rw [anisoPartitionFunction_congr_dim N hupd4 β,
      partitionFunction_update_eq_aniso N L μ (4 * k) β,
      partitionFunction_update_eq_aniso N L μ (4 * (2 * k)) β,
      partitionFunction_aniso_four_mul_eq_integral_compose_sq N k s β,
      partitionFunction_aniso_four_mul_eq_integral_compose_sq N (2 * k) s β]
    have hK2 : anisoIterSliceKernel N s β (2 * k) = K₂ := by
      funext u₀ u₂
      rw [Nat.two_mul k]
      exact anisoIterSliceKernel_add N s β (NeZero.pos k) (NeZero.pos k) u₀ u₂
    rw [hK2]
  have hlt : Real.log (∫ u₀, ∫ u₁, (K u₀ u₁) ^ 2 ∂(anisoSliceHaar N s) ∂(anisoSliceHaar N s)) -
      (1 / 2 : ℝ) * Real.log (∫ u₀, ∫ u₂, (K₂ u₀ u₂) ^ 2
        ∂(anisoSliceHaar N s) ∂(anisoSliceHaar N s)) < (1 / 2 : ℝ) * Real.log 2 := by
    rw [← hx_eq]; exact lt_of_le_of_lt hx hlog2
  have hquad := symmetricKernel_partitionDefect_double_quadratic_le
    (anisoSliceHaar N s) K
    (continuous_anisoIterSliceKernel N s β k)
    (anisoIterSliceKernel_pos N s β k)
    (anisoIterSliceKernel_symm N s β k) hlt
  change Real.log (∫ u₀, ∫ u₂, (K₂ u₀ u₂) ^ 2 ∂(anisoSliceHaar N s) ∂(anisoSliceHaar N s)) -
      (1 / 2 : ℝ) * Real.log (∫ u₀, ∫ u₄,
        (kernelCompose (anisoSliceHaar N s) K₂ K₂ u₀ u₄) ^ 2
        ∂(anisoSliceHaar N s) ∂(anisoSliceHaar N s)) ≤
    -(1 / 2 : ℝ) * Real.log (1 - (1 / 2 : ℝ) *
      (Real.exp (2 * (Real.log (∫ u₀, ∫ u₁, (K u₀ u₁) ^ 2
          ∂(anisoSliceHaar N s) ∂(anisoSliceHaar N s)) -
        (1 / 2 : ℝ) * Real.log (∫ u₀, ∫ u₂, (K₂ u₀ u₂) ^ 2
          ∂(anisoSliceHaar N s) ∂(anisoSliceHaar N s)))) - 1) ^ 2) at hquad
  rw [← hx_eq, ← hy_eq] at hquad
  exact le_trans hquad (neg_half_log_one_sub_half_exp_two_mul_sub_one_sq_le hx_nn hx)

/-- Cross-axis defect propagation step: if `L` has equal side lengths `L μ = L ν = 4 * m` at two
distinct axes `μ ≠ ν`, then updating `L` at `μ` to `8 * m` increases the `k = m` doubling defect
along axis `ν` by at most `u_μ + y_μ`, i.e.,
`axisDoublingDefect N (Function.update L μ (8 * m)) ν m β ≤ 2 * axisDoublingDefect N L μ m β + axisDoublingDefect N L μ (2 * m) β`. -/
theorem axisDoublingDefect_step_next_axis_le
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ρ, NeZero (L ρ)]
    (μ ν : Fin 4) (hμν : μ ≠ ν) (m : ℕ) [NeZero m]
    (hLμ : L μ = 4 * m) (hLν : L ν = 4 * m) (β : ℝ) :
    axisDoublingDefect N (Function.update L μ (8 * m)) ν m β ≤
      2 * axisDoublingDefect N L μ m β + axisDoublingDefect N L μ (2 * m) β := by
  let L' := Function.update L μ (8 * m)
  let H_μ := Function.update L μ (2 * m)
  let H'_ν := Function.update L ν (2 * m)
  let H_next := Function.update L' ν (2 * m)
  have hperm_H : partitionFunction N H'_ν β = partitionFunction N H_μ β := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap μ ν
    have hcomp : H'_ν ∘ σ = H_μ := by
      funext ρ
      by_cases hρμ : ρ = μ
      · subst hρμ
        change Function.update L ν (2 * m) (Equiv.swap ρ ν ρ) = Function.update L ρ (2 * m) ρ
        rw [Equiv.swap_apply_left, Function.update_self, Function.update_self]
      · by_cases hρν : ρ = ν
        · subst hρν
          change Function.update L ρ (2 * m) (Equiv.swap μ ρ ρ) = Function.update L μ (2 * m) ρ
          rw [Equiv.swap_apply_right, Function.update_of_ne hμν,
            Function.update_of_ne (Ne.symm hμν), hLμ, hLν]
        · change Function.update L ν (2 * m) (Equiv.swap μ ν ρ) = Function.update L μ (2 * m) ρ
          rw [Equiv.swap_apply_of_ne_of_ne hρμ hρν,
            Function.update_of_ne hρν, Function.update_of_ne hρμ]
    rw [← partitionFunction_comp_perm N σ H'_ν β]
    exact anisoPartitionFunction_congr_dim N hcomp β
  have hH_upd4 : Function.update H'_ν μ (4 * m) = H'_ν := by
    funext ρ
    by_cases h : ρ = μ
    · subst h; rw [Function.update_self]; dsimp only [H'_ν]
      rw [Function.update_of_ne hμν, hLμ]
    · rw [Function.update_of_ne h]
  have hH_upd8 : Function.update H'_ν μ (8 * m) = H_next := by
    funext ρ
    by_cases h1 : ρ = μ
    · subst h1
      rw [Function.update_self]
      dsimp only [H_next, L']
      rw [Function.update_of_ne hμν, Function.update_self]
    · rw [Function.update_of_ne h1]
      dsimp only [H_next, H'_ν, L']
      by_cases h2 : ρ = ν
      · subst h2; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1]
  have hscreen : 0 ≤ Real.log (partitionFunction N H_μ β) -
      (1 / 2 : ℝ) * Real.log (partitionFunction N H_next β) := by
    have hnn := axisDoublingDefect_nonneg N H'_ν μ (2 * m) β
    unfold axisDoublingDefect at hnn
    have h4 : 2 * (2 * m) = 4 * m := by omega
    have h8 : 4 * (2 * m) = 8 * m := by omega
    have hu4 : Function.update H'_ν μ (2 * (2 * m)) = H'_ν := by rw [h4]; exact hH_upd4
    have hu8 : Function.update H'_ν μ (4 * (2 * m)) = H_next := by rw [h8]; exact hH_upd8
    rw [anisoPartitionFunction_congr_dim N hu4 β,
      anisoPartitionFunction_congr_dim N hu8 β, hperm_H] at hnn
    exact hnn
  have hL_self : Function.update L μ (4 * m) = L := by
    rw [← hLμ, Function.update_eq_self]
  have hL'_self : Function.update L' ν (4 * m) = L' := by
    funext ρ
    by_cases h : ρ = ν
    · subst h; rw [Function.update_self]; dsimp only [L']
      rw [Function.update_of_ne (Ne.symm hμν), hLν]
    · rw [Function.update_of_ne h]
  have hu_μ : axisDoublingDefect N L μ m β =
      Real.log (partitionFunction N H_μ β) - (1 / 2 : ℝ) * Real.log (partitionFunction N L β) := by
    unfold axisDoublingDefect
    rw [anisoPartitionFunction_congr_dim N hL_self β]
  have hy_μ : axisDoublingDefect N L μ (2 * m) β =
      Real.log (partitionFunction N L β) - (1 / 2 : ℝ) * Real.log (partitionFunction N L' β) := by
    unfold axisDoublingDefect
    have h4 : 2 * (2 * m) = 4 * m := by omega
    have h8 : 4 * (2 * m) = 8 * m := by omega
    have hu4 : Function.update L μ (2 * (2 * m)) = L := by rw [h4]; exact hL_self
    have hu8 : Function.update L μ (4 * (2 * m)) = L' := by rw [h8]
    rw [anisoPartitionFunction_congr_dim N hu4 β, anisoPartitionFunction_congr_dim N hu8 β]
  have hu_next : axisDoublingDefect N L' ν m β =
      Real.log (partitionFunction N H_next β) -
        (1 / 2 : ℝ) * Real.log (partitionFunction N L' β) := by
    unfold axisDoublingDefect
    rw [anisoPartitionFunction_congr_dim N hL'_self β]
  change axisDoublingDefect N L' ν m β ≤ _
  rw [hu_next, hu_μ, hy_μ]
  linarith

private lemma axisDoublingDefect_congr_dim
    (N : ℕ) {L₁ L₂ : Fin 4 → ℕ} [∀ ν, NeZero (L₁ ν)] [∀ ν, NeZero (L₂ ν)]
    (hL : L₁ = L₂) (μ : Fin 4) {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂] (hk : k₁ = k₂) (β : ℝ) :
    axisDoublingDefect N L₁ μ k₁ β = axisDoublingDefect N L₂ μ k₂ β := by
  unfold axisDoublingDefect
  have hu2 : Function.update L₁ μ (2 * k₁) = Function.update L₂ μ (2 * k₂) := by rw [hL, hk]
  have hu4 : Function.update L₁ μ (4 * k₁) = Function.update L₂ μ (4 * k₂) := by rw [hL, hk]
  rw [anisoPartitionFunction_congr_dim N hu2 β, anisoPartitionFunction_congr_dim N hu4 β]

/-- **Joint 4-Axis Isotropic Single-Torus Renormalization Step & Pressure Contraction**:
Whenever `singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100` (`0.01`, `< a_crit = 0.01161462`),
1. `singleTorusPartitionDefect N (4 * m) β ≤ 88 * (singleTorusPartitionDefect N (2 * m) β) ^ 2`
   (strictly sharpening `90 a(b)²` in `133849Z`), and
2. `(4 * m : ℝ) ^ 4 * (torusPressure N (isoDoubleTorusDim (2 * m)) β - torusPressure N (isoDoubleTorusDim (4 * m)) β) ≤ 20 * (singleTorusPartitionDefect N (2 * m) β) ^ 2`
   (strictly sharpening `21 a(b)²` in `133849Z`), and
3. the first temporal doubling defect `y₀ = axisDoublingDefect N (isoDoubleTorusDim (2 * m)) 0 (2 * m) β`
   satisfies `y₀ ≤ (5 / 4) * (singleTorusPartitionDefect N (2 * m) β) ^ 2`. -/
theorem singleTorusPartitionDefect_four_mul_and_pressure_step_le
    (N m : ℕ) [NeZero m] (β : ℝ)
    (ha : singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100) :
    singleTorusPartitionDefect N (4 * m) β ≤
      88 * (singleTorusPartitionDefect N (2 * m) β) ^ 2 ∧
    ((4 * m : ℕ) : ℝ) ^ 4 *
      (torusPressure N (isoDoubleTorusDim (2 * m)) β -
        torusPressure N (isoDoubleTorusDim (4 * m)) β) ≤
      20 * (singleTorusPartitionDefect N (2 * m) β) ^ 2 ∧
    axisDoublingDefect N (isoDoubleTorusDim (2 * m)) 0 (2 * m) β ≤
      (5 / 4 : ℝ) * (singleTorusPartitionDefect N (2 * m) β) ^ 2 := by
  let D₀ : Fin 4 → ℕ := vec4Dim (4 * m) (4 * m) (4 * m) (4 * m)
  let D₁ : Fin 4 → ℕ := vec4Dim (8 * m) (4 * m) (4 * m) (4 * m)
  let D₂ : Fin 4 → ℕ := vec4Dim (8 * m) (8 * m) (4 * m) (4 * m)
  let D₃ : Fin 4 → ℕ := vec4Dim (8 * m) (8 * m) (8 * m) (4 * m)
  let D₄ : Fin 4 → ℕ := vec4Dim (8 * m) (8 * m) (8 * m) (8 * m)
  have hD₀_upd : Function.update D₀ 0 (8 * m) = D₁ := by funext ν; fin_cases ν <;> rfl
  have hD₁_upd : Function.update D₁ 1 (8 * m) = D₂ := by funext ν; fin_cases ν <;> rfl
  have hD₂_upd : Function.update D₂ 2 (8 * m) = D₃ := by funext ν; fin_cases ν <;> rfl
  have hD₃_upd : Function.update D₃ 3 (8 * m) = D₄ := by funext ν; fin_cases ν <;> rfl
  let u₀ := axisDoublingDefect N D₀ 0 m β
  let u₁ := axisDoublingDefect N D₁ 1 m β
  let u₂ := axisDoublingDefect N D₂ 2 m β
  let u₃ := axisDoublingDefect N D₃ 3 m β
  let y₀ := axisDoublingDefect N D₀ 0 (2 * m) β
  let y₁ := axisDoublingDefect N D₁ 1 (2 * m) β
  let y₂ := axisDoublingDefect N D₂ 2 (2 * m) β
  let y₃ := axisDoublingDefect N D₃ 3 (2 * m) β
  have hu₀_eq : u₀ = singleTorusPartitionDefect N (2 * m) β := by
    dsimp only [u₀]
    unfold axisDoublingDefect singleTorusPartitionDefect
    have h1 : Function.update D₀ 0 (2 * m) = halfTorusDim (2 * m) := by
      funext ν; fin_cases ν <;> (simp [D₀, halfTorusDim, vec4Dim]; try omega)
    have h2 : Function.update D₀ 0 (4 * m) = isoDoubleTorusDim (2 * m) := by
      funext ν; fin_cases ν <;> (simp [D₀, isoDoubleTorusDim, vec4Dim]; try omega)
    rw [anisoPartitionFunction_congr_dim N h1 β, anisoPartitionFunction_congr_dim N h2 β]
  have hy₃_eq : y₃ = singleTorusPartitionDefect N (4 * m) β := by
    dsimp only [y₃]
    unfold axisDoublingDefect singleTorusPartitionDefect
    have h1 : Function.update D₃ 3 (2 * (2 * m)) = D₃ := by
      funext ν; fin_cases ν <;> (simp [D₃, vec4Dim]; try omega)
    have hperm : partitionFunction N D₃ β = partitionFunction N (halfTorusDim (4 * m)) β := by
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
      have hcomp : D₃ ∘ σ = halfTorusDim (4 * m) := by
        funext ν; fin_cases ν <;>
          (change D₃ (Equiv.swap 0 3 _) = _; simp [D₃, halfTorusDim, vec4Dim, Equiv.swap_apply_def]; try omega)
      rw [← partitionFunction_comp_perm N σ D₃ β]
      exact anisoPartitionFunction_congr_dim N hcomp β
    have h2 : Function.update D₃ 3 (4 * (2 * m)) = isoDoubleTorusDim (4 * m) := by
      funext ν; fin_cases ν <;> (simp [D₃, isoDoubleTorusDim, vec4Dim]; try omega)
    rw [anisoPartitionFunction_congr_dim N h1 β, hperm,
      anisoPartitionFunction_congr_dim N h2 β]
  have hu₀_nn : 0 ≤ u₀ := axisDoublingDefect_nonneg N D₀ 0 m β
  have hu₁_nn : 0 ≤ u₁ := axisDoublingDefect_nonneg N D₁ 1 m β
  have hu₂_nn : 0 ≤ u₂ := axisDoublingDefect_nonneg N D₂ 2 m β
  have hu₃_nn : 0 ≤ u₃ := axisDoublingDefect_nonneg N D₃ 3 m β
  have hu₀_le : u₀ ≤ 1 / 100 := hu₀_eq ▸ ha
  have hy₀ : y₀ ≤ (5 / 4 : ℝ) * u₀ ^ 2 :=
    axisDoublingDefect_double_le_five_quarters_sq N D₀ 0 m β (by linarith)
  have hstep1 : u₁ ≤ 2 * u₀ + y₀ := by
    dsimp only [u₁, u₀, y₀]
    rw [← axisDoublingDefect_congr_dim N hD₀_upd 1 rfl β]
    exact axisDoublingDefect_step_next_axis_le N D₀ 0 1 (by decide) m rfl rfl β
  have hu₁_lin : u₁ ≤ (161 / 80 : ℝ) * u₀ := by nlinarith
  have hy₁ : y₁ ≤ (5 / 4 : ℝ) * u₁ ^ 2 :=
    axisDoublingDefect_double_le_five_quarters_sq N D₁ 1 m β (by linarith)
  have hy₁_u₀ : y₁ ≤ (25921 / 5120 : ℝ) * u₀ ^ 2 := by
    have hsq : u₁ ^ 2 ≤ ((161 / 80 : ℝ) * u₀) ^ 2 := by nlinarith
    nlinarith
  have hstep2 : u₂ ≤ 2 * u₁ + y₁ := by
    dsimp only [u₂, u₁, y₁]
    rw [← axisDoublingDefect_congr_dim N hD₁_upd 2 rfl β]
    exact axisDoublingDefect_step_next_axis_le N D₁ 1 2 (by decide) m rfl rfl β
  have hu₂_lin : u₂ ≤ (1019 / 250 : ℝ) * u₀ := by nlinarith
  have hy₂ : y₂ ≤ (5 / 4 : ℝ) * u₂ ^ 2 :=
    axisDoublingDefect_double_le_five_quarters_sq N D₂ 2 m β (by linarith)
  have hy₂_u₀ : y₂ ≤ (1038361 / 50000 : ℝ) * u₀ ^ 2 := by
    have hsq : u₂ ^ 2 ≤ ((1019 / 250 : ℝ) * u₀) ^ 2 := by nlinarith
    nlinarith
  have hstep3 : u₃ ≤ 2 * u₂ + y₂ := by
    dsimp only [u₃, u₂, y₂]
    rw [← axisDoublingDefect_congr_dim N hD₂_upd 3 rfl β]
    exact axisDoublingDefect_step_next_axis_le N D₂ 2 3 (by decide) m rfl rfl β
  have hu₃_lin : u₃ ≤ (4181 / 500 : ℝ) * u₀ := by nlinarith
  have hy₃ : y₃ ≤ (5 / 4 : ℝ) * u₃ ^ 2 :=
    axisDoublingDefect_double_le_five_quarters_sq N D₃ 3 m β (by linarith)
  have hy₃_u₀ : y₃ ≤ 88 * u₀ ^ 2 := by
    have hsq : u₃ ^ 2 ≤ ((4181 / 500 : ℝ) * u₀) ^ 2 := by nlinarith
    nlinarith
  have hD₀_iso : isoDoubleTorusDim (2 * m) = D₀ := by
    funext ν; fin_cases ν <;> (dsimp [D₀, isoDoubleTorusDim, vec4Dim]; omega)
  have hD₄_iso : isoDoubleTorusDim (4 * m) = D₄ := by
    funext ν; fin_cases ν <;> (dsimp [D₄, isoDoubleTorusDim, vec4Dim]; omega)
  have hy_def : ∀ (X Y : Fin 4 → ℕ) [∀ ν, NeZero (X ν)] [∀ ν, NeZero (Y ν)] (μ : Fin 4),
      X μ = 4 * m → Function.update X μ (8 * m) = Y →
      axisDoublingDefect N X μ (2 * m) β =
        Real.log (partitionFunction N X β) -
          (1 / 2 : ℝ) * Real.log (partitionFunction N Y β) := by
    intro X Y _ _ μ hX hXY
    unfold axisDoublingDefect
    have h4 : 2 * (2 * m) = 4 * m := by omega
    have h8 : 4 * (2 * m) = 8 * m := by omega
    have hu4 : Function.update X μ (2 * (2 * m)) = X := by
      rw [h4, ← hX, Function.update_eq_self]
    have hu8 : Function.update X μ (4 * (2 * m)) = Y := by rw [h8, hXY]
    rw [anisoPartitionFunction_congr_dim N hu4 β, anisoPartitionFunction_congr_dim N hu8 β]
  have hy₀_d : y₀ = Real.log (partitionFunction N D₀ β) -
      (1 / 2 : ℝ) * Real.log (partitionFunction N D₁ β) := hy_def D₀ D₁ 0 rfl hD₀_upd
  have hy₁_d : y₁ = Real.log (partitionFunction N D₁ β) -
      (1 / 2 : ℝ) * Real.log (partitionFunction N D₂ β) := hy_def D₁ D₂ 1 rfl hD₁_upd
  have hy₂_d : y₂ = Real.log (partitionFunction N D₂ β) -
      (1 / 2 : ℝ) * Real.log (partitionFunction N D₃ β) := hy_def D₂ D₃ 2 rfl hD₂_upd
  have hy₃_d : y₃ = Real.log (partitionFunction N D₃ β) -
      (1 / 2 : ℝ) * Real.log (partitionFunction N D₄ β) := hy_def D₃ D₄ 3 rfl hD₃_upd
  have hvol_D₀ : (∏ ν : Fin 4, (D₀ ν : ℝ)) = ((4 * m : ℕ) : ℝ) ^ 4 := by
    rw [Fin.prod_univ_four]; dsimp [D₀, vec4Dim]; ring
  have hvol_D₄ : (∏ ν : Fin 4, (D₄ ν : ℝ)) = 16 * ((4 * m : ℕ) : ℝ) ^ 4 := by
    rw [Fin.prod_univ_four]; dsimp [D₄, vec4Dim]
    have h84 : ((8 * m : ℕ) : ℝ) = 2 * ((4 * m : ℕ) : ℝ) := by push_cast; ring
    rw [h84]; ring
  have h4m_pos : 0 < ((4 * m : ℕ) : ℝ) ^ 4 :=
    pow_pos (Nat.cast_pos.mpr (by have := NeZero.pos m; omega)) 4
  have hpress_eq : ((4 * m : ℕ) : ℝ) ^ 4 *
      (torusPressure N (isoDoubleTorusDim (2 * m)) β -
        torusPressure N (isoDoubleTorusDim (4 * m)) β) =
      y₀ + (1 / 2 : ℝ) * y₁ + (1 / 4 : ℝ) * y₂ + (1 / 8 : ℝ) * y₃ := by
    rw [torusPressure_congr_dim N hD₀_iso β, torusPressure_congr_dim N hD₄_iso β]
    unfold torusPressure
    rw [hvol_D₀, hvol_D₄, hy₀_d, hy₁_d, hy₂_d, hy₃_d]
    have halg : ∀ (V A B : ℝ), V ≠ 0 → V * (A / V - B / (16 * V)) = A - (1 / 16 : ℝ) * B := by
      intro V A B hV; field_simp [hV]
    rw [halg (((4 * m : ℕ) : ℝ) ^ 4) _ _ (ne_of_gt h4m_pos)]
    ring
  have hpress_le : ((4 * m : ℕ) : ℝ) ^ 4 *
      (torusPressure N (isoDoubleTorusDim (2 * m)) β -
        torusPressure N (isoDoubleTorusDim (4 * m)) β) ≤ 20 * u₀ ^ 2 := by
    rw [hpress_eq]
    nlinarith [sq_nonneg u₀]
  have hy₀_iso : axisDoublingDefect N (isoDoubleTorusDim (2 * m)) 0 (2 * m) β = y₀ :=
    axisDoublingDefect_congr_dim N hD₀_iso 0 rfl β
  refine ⟨?_, ?_, ?_⟩
  · rwa [← hy₃_eq, ← hu₀_eq]
  · rwa [← hu₀_eq]
  · rw [hy₀_iso, ← hu₀_eq]; exact hy₀

/-- **4-Axis Quadratic Single-Torus Renormalization Step (`a_N(4m) ≤ 88 a_N(2m)²`)**. -/
theorem singleTorusPartitionDefect_four_mul_le_eightyEight_mul_sq
    (N m : ℕ) [NeZero m] (β : ℝ)
    (ha : singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100) :
    singleTorusPartitionDefect N (4 * m) β ≤
      88 * (singleTorusPartitionDefect N (2 * m) β) ^ 2 :=
  (singleTorusPartitionDefect_four_mul_and_pressure_step_le N m β ha).1

private instance instNeZeroPowTwoMul (n k : ℕ) [NeZero k] : NeZero (2 ^ n * k) :=
  ⟨Nat.mul_ne_zero (by positivity) (NeZero.ne k)⟩

/-- **Arbitrary-Depth Super-Exponential 4-Axis Isotropic Contraction Cascade**:
Whenever `singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100` (`88 * a_N(2m) ≤ 22 / 25 < 1`),
for every dyadic generation `n : ℕ`:
`88 * singleTorusPartitionDefect N (2 ^ n * (2 * m)) β ≤ (88 * singleTorusPartitionDefect N (2 * m) β) ^ (2 ^ n)`
and `singleTorusPartitionDefect N (2 ^ n * (2 * m)) β ≤ (1 / 88) * (22 / 25) ^ (2 ^ n)`. -/
theorem singleTorusPartitionDefect_pow_two_mul_even_le
    (N m : ℕ) [NeZero m] (β : ℝ)
    (ha : singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100) :
    ∀ n : ℕ,
      88 * singleTorusPartitionDefect N (2 ^ n * (2 * m)) β ≤
        (88 * singleTorusPartitionDefect N (2 * m) β) ^ (2 ^ n) ∧
      singleTorusPartitionDefect N (2 ^ n * (2 * m)) β ≤
        (1 / 88 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n) := by
  have ha_nn : 0 ≤ singleTorusPartitionDefect N (2 * m) β :=
    singleTorusPartitionDefect_even_nonneg N m β
  have h88_le : 88 * singleTorusPartitionDefect N (2 * m) β ≤ 22 / 25 := by linarith
  intro n
  induction n with
  | zero =>
      have h0 : 2 ^ 0 * (2 * m) = 2 * m := by simp
      rw [singleTorusPartitionDefect_congr N h0 β, pow_zero, pow_one, pow_one]
      exact ⟨le_refl _, by linarith⟩
  | succ n ih =>
      let mn : ℕ := 2 ^ n * m
      have h2mn : 2 ^ n * (2 * m) = 2 * mn := by dsimp [mn]; ring
      have h4mn : 2 ^ (n + 1) * (2 * m) = 4 * mn := by dsimp [mn]; ring
      have han_le : singleTorusPartitionDefect N (2 * mn) β ≤ 1 / 100 := by
        have hpow_le : (22 / 25 : ℝ) ^ (2 ^ n) ≤ 22 / 25 := by
          have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hpos
          rw [hq, pow_add, pow_one]
          have hq1 : (22 / 25 : ℝ) ^ q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        have hprev := ih.2
        rw [singleTorusPartitionDefect_congr N h2mn β] at hprev
        linarith
      have hstep := singleTorusPartitionDefect_four_mul_le_eightyEight_mul_sq N mn β han_le
      have hmul88 : 88 * singleTorusPartitionDefect N (2 ^ (n + 1) * (2 * m)) β ≤
          (88 * singleTorusPartitionDefect N (2 ^ n * (2 * m)) β) ^ 2 := by
        rw [singleTorusPartitionDefect_congr N h4mn β,
          singleTorusPartitionDefect_congr N h2mn β]
        nlinarith
      have hnn_n : 0 ≤ 88 * singleTorusPartitionDefect N (2 ^ n * (2 * m)) β := by
        rw [singleTorusPartitionDefect_congr N h2mn β]
        exact mul_nonneg (by norm_num) (singleTorusPartitionDefect_even_nonneg N mn β)
      have h1 : 88 * singleTorusPartitionDefect N (2 ^ (n + 1) * (2 * m)) β ≤
          (88 * singleTorusPartitionDefect N (2 * m) β) ^ (2 ^ (n + 1)) := by
        calc 88 * singleTorusPartitionDefect N (2 ^ (n + 1) * (2 * m)) β
            ≤ (88 * singleTorusPartitionDefect N (2 ^ n * (2 * m)) β) ^ 2 := hmul88
          _ ≤ ((88 * singleTorusPartitionDefect N (2 * m) β) ^ (2 ^ n)) ^ 2 :=
              pow_le_pow_left₀ hnn_n ih.1 2
          _ = (88 * singleTorusPartitionDefect N (2 * m) β) ^ (2 ^ (n + 1)) := by
              rw [← pow_mul, pow_succ]
      have h2 : (88 * singleTorusPartitionDefect N (2 * m) β) ^ (2 ^ (n + 1)) ≤
          (22 / 25 : ℝ) ^ (2 ^ (n + 1)) :=
        pow_le_pow_left₀ (by positivity) h88_le _
      exact ⟨h1, by linarith⟩

/-- Monotonicity of `singleTorusPartitionDefect` along the dyadic renormalization cascade:
`singleTorusPartitionDefect N (2 ^ k * (2 * m)) β ≤ singleTorusPartitionDefect N (2 * m) β`
whenever `a_N(2m; β) ≤ 1 / 100`. -/
theorem singleTorusPartitionDefect_pow_two_mul_le_self
    (N m : ℕ) [NeZero m] (β : ℝ)
    (ha : singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100) :
    ∀ k : ℕ,
      singleTorusPartitionDefect N (2 ^ k * (2 * m)) β ≤
        singleTorusPartitionDefect N (2 * m) β := by
  intro k
  have ha_nn : 0 ≤ singleTorusPartitionDefect N (2 * m) β :=
    singleTorusPartitionDefect_even_nonneg N m β
  have hcascade := (singleTorusPartitionDefect_pow_two_mul_even_le N m β ha k).1
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hpos
  have hpow_eq : (88 * singleTorusPartitionDefect N (2 * m) β) ^ (2 ^ k) =
      (88 * singleTorusPartitionDefect N (2 * m) β) ^ q *
        (88 * singleTorusPartitionDefect N (2 * m) β) := by
    rw [hq, pow_add, pow_one]
  rw [hpow_eq] at hcascade
  have hq1 : (88 * singleTorusPartitionDefect N (2 * m) β) ^ q ≤ 1 :=
    pow_le_one₀ (by positivity) (by linarith)
  have hprod : (88 * singleTorusPartitionDefect N (2 * m) β) ^ q *
      (88 * singleTorusPartitionDefect N (2 * m) β) ≤
      1 * (88 * singleTorusPartitionDefect N (2 * m) β) :=
    mul_le_mul_of_nonneg_right hq1 (by positivity)
  linarith

/-- **Multi-Step Dyadic Torus Pressure Cauchy Convergence Bound**:
Whenever `singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100`, for every base generation `n : ℕ` and
depth `K : ℕ`:
`0 ≤ torusPressure N (isoDoubleTorusDim (2 ^ n * (2 * m))) β - torusPressure N (isoDoubleTorusDim (2 ^ (n + K) * (2 * m))) β`
and
`((2 ^ n * (4 * m) : ℕ) : ℝ) ^ 4 * (torusPressure N (isoDoubleTorusDim (2 ^ n * (2 * m))) β - torusPressure N (isoDoubleTorusDim (2 ^ (n + K) * (2 * m))) β) ≤ (64 / 3) * (1 - (1 / 16) ^ K) * (singleTorusPartitionDefect N (2 ^ n * (2 * m)) β) ^ 2`. -/
theorem torusPressure_dyadic_cauchy_le
    (N m : ℕ) [NeZero m] (β : ℝ)
    (ha : singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100)
    (n : ℕ) :
    ∀ K : ℕ,
      0 ≤ torusPressure N (isoDoubleTorusDim (2 ^ n * (2 * m))) β -
          torusPressure N (isoDoubleTorusDim (2 ^ (n + K) * (2 * m))) β ∧
      ((2 ^ n * (4 * m) : ℕ) : ℝ) ^ 4 *
        (torusPressure N (isoDoubleTorusDim (2 ^ n * (2 * m))) β -
          torusPressure N (isoDoubleTorusDim (2 ^ (n + K) * (2 * m))) β) ≤
        (64 / 3 : ℝ) * (1 - (1 / 16 : ℝ) ^ K) *
          (singleTorusPartitionDefect N (2 ^ n * (2 * m)) β) ^ 2 := by
  let mn : ℕ := 2 ^ n * m
  have h2mn : 2 ^ n * (2 * m) = 2 * mn := by dsimp [mn]; ring
  have han : singleTorusPartitionDefect N (2 * mn) β ≤ 1 / 100 := by
    rw [← singleTorusPartitionDefect_congr N h2mn β]
    exact le_trans (singleTorusPartitionDefect_pow_two_mul_le_self N m β ha n) ha
  intro K
  induction K with
  | zero =>
      simp
  | succ K ih =>
      let mK : ℕ := 2 ^ K * mn
      have h_bK : 2 ^ (n + K) * (2 * m) = 2 * mK := by
        dsimp [mK, mn]; rw [pow_add]; ring
      have h_bK1 : 2 ^ (n + (K + 1)) * (2 * m) = 4 * mK := by
        dsimp [mK, mn]; rw [pow_add, pow_succ]; ring
      have haK_le_an : singleTorusPartitionDefect N (2 * mK) β ≤
          singleTorusPartitionDefect N (2 * mn) β := by
        have hrew : 2 * mK = 2 ^ K * (2 * mn) := by dsimp [mK]; ring
        rw [singleTorusPartitionDefect_congr N hrew β]
        exact singleTorusPartitionDefect_pow_two_mul_le_self N mn β han K
      have haK_le : singleTorusPartitionDefect N (2 * mK) β ≤ 1 / 100 :=
        le_trans haK_le_an han
      have hstep := (singleTorusPartitionDefect_four_mul_and_pressure_step_le N mK β haK_le).2.1
      let E₀ : Fin 4 → ℕ := vec4Dim (4 * mK) (4 * mK) (4 * mK) (4 * mK)
      let E₁ : Fin 4 → ℕ := vec4Dim (8 * mK) (4 * mK) (4 * mK) (4 * mK)
      let E₂ : Fin 4 → ℕ := vec4Dim (8 * mK) (8 * mK) (4 * mK) (4 * mK)
      let E₃ : Fin 4 → ℕ := vec4Dim (8 * mK) (8 * mK) (8 * mK) (4 * mK)
      let E₄ : Fin 4 → ℕ := vec4Dim (8 * mK) (8 * mK) (8 * mK) (8 * mK)
      have hE₀_u : Function.update E₀ 0 (4 * (2 * mK)) = E₁ := by
        funext ν; fin_cases ν <;> (simp [E₀, E₁, vec4Dim]; try omega)
      have hE₁_u : Function.update E₁ 1 (4 * (2 * mK)) = E₂ := by
        funext ν; fin_cases ν <;> (simp [E₁, E₂, vec4Dim]; try omega)
      have hE₂_u : Function.update E₂ 2 (4 * (2 * mK)) = E₃ := by
        funext ν; fin_cases ν <;> (simp [E₂, E₃, vec4Dim]; try omega)
      have hE₃_u : Function.update E₃ 3 (4 * (2 * mK)) = E₄ := by
        funext ν; fin_cases ν <;> (simp [E₃, E₄, vec4Dim]; try omega)
      have hE₀ : isoDoubleTorusDim (2 * mK) = E₀ := by
        funext ν; fin_cases ν <;> (dsimp [E₀, isoDoubleTorusDim, vec4Dim]; omega)
      have hE₄ : isoDoubleTorusDim (4 * mK) = E₄ := by
        funext ν; fin_cases ν <;> (dsimp [E₄, isoDoubleTorusDim, vec4Dim]; omega)
      have hp_nn_step : torusPressure N (isoDoubleTorusDim (4 * mK)) β ≤
          torusPressure N (isoDoubleTorusDim (2 * mK)) β := by
        have hp0 := torusPressure_update_four_mul_le N E₀ 0 (2 * mK) (by dsimp [E₀, vec4Dim]; omega) β
        have hp1 := torusPressure_update_four_mul_le N E₁ 1 (2 * mK) (by dsimp [E₁, vec4Dim]; omega) β
        have hp2 := torusPressure_update_four_mul_le N E₂ 2 (2 * mK) (by dsimp [E₂, vec4Dim]; omega) β
        have hp3 := torusPressure_update_four_mul_le N E₃ 3 (2 * mK) (by dsimp [E₃, vec4Dim]; omega) β
        rw [torusPressure_congr_dim N hE₀_u β] at hp0
        rw [torusPressure_congr_dim N hE₁_u β] at hp1
        rw [torusPressure_congr_dim N hE₂_u β] at hp2
        rw [torusPressure_congr_dim N hE₃_u β] at hp3
        rw [torusPressure_congr_dim N hE₀ β, torusPressure_congr_dim N hE₄ β]
        linarith
      have hp_K : torusPressure N (isoDoubleTorusDim (2 ^ (n + K) * (2 * m))) β =
          torusPressure N (isoDoubleTorusDim (2 * mK)) β :=
        torusPressure_congr_dim N (congrArg isoDoubleTorusDim h_bK) β
      have hp_K1 : torusPressure N (isoDoubleTorusDim (2 ^ (n + (K + 1)) * (2 * m))) β =
          torusPressure N (isoDoubleTorusDim (4 * mK)) β :=
        torusPressure_congr_dim N (congrArg isoDoubleTorusDim h_bK1) β
      have hnn_total : 0 ≤ torusPressure N (isoDoubleTorusDim (2 ^ n * (2 * m))) β -
          torusPressure N (isoDoubleTorusDim (2 ^ (n + (K + 1)) * (2 * m))) β := by
        linarith [ih.1, hp_K, hp_K1, hp_nn_step]
      have hvol_scale : ((4 * mK : ℕ) : ℝ) ^ 4 =
          (16 : ℝ) ^ K * ((2 ^ n * (4 * m) : ℕ) : ℝ) ^ 4 := by
        have hnat : ((4 * mK : ℕ) : ℝ) = (2 : ℝ) ^ K * ((2 ^ n * (4 * m) : ℕ) : ℝ) := by
          dsimp [mK, mn]; push_cast; ring
        rw [hnat, mul_pow]
        have h2_16 : ((2 : ℝ) ^ K) ^ 4 = (16 : ℝ) ^ K := by
          rw [← pow_mul, mul_comm K 4, pow_mul]; norm_num
        rw [h2_16]
      have hsq_le : (singleTorusPartitionDefect N (2 * mK) β) ^ 2 ≤
          (singleTorusPartitionDefect N (2 ^ n * (2 * m)) β) ^ 2 := by
        rw [singleTorusPartitionDefect_congr N h2mn β]
        have hnn_mK := singleTorusPartitionDefect_even_nonneg N mK β
        nlinarith
      have hscaled : ((2 ^ n * (4 * m) : ℕ) : ℝ) ^ 4 *
          (torusPressure N (isoDoubleTorusDim (2 * mK)) β -
            torusPressure N (isoDoubleTorusDim (4 * mK)) β) ≤
          20 * (1 / 16 : ℝ) ^ K * (singleTorusPartitionDefect N (2 ^ n * (2 * m)) β) ^ 2 := by
        rw [hvol_scale] at hstep
        let Δp : ℝ := ((2 ^ n * (4 * m) : ℕ) : ℝ) ^ 4 *
          (torusPressure N (isoDoubleTorusDim (2 * mK)) β -
            torusPressure N (isoDoubleTorusDim (4 * mK)) β)
        have h20 : (16 : ℝ) ^ K * Δp ≤
            20 * (singleTorusPartitionDefect N (2 ^ n * (2 * m)) β) ^ 2 := by
          dsimp only [Δp]; nlinarith
        have hinv_eq : (1 / 16 : ℝ) ^ K * (16 : ℝ) ^ K = 1 := by
          rw [← mul_pow]; norm_num
        have hmul_inv := mul_le_mul_of_nonneg_left h20 (by positivity : 0 ≤ (1 / 16 : ℝ) ^ K)
        have hlhs_simp : (1 / 16 : ℝ) ^ K * ((16 : ℝ) ^ K * Δp) = Δp := by
          rw [← mul_assoc, hinv_eq, one_mul]
        rw [hlhs_simp] at hmul_inv
        dsimp only [Δp] at hmul_inv
        linarith
      refine ⟨hnn_total, ?_⟩
      have htel : ((2 ^ n * (4 * m) : ℕ) : ℝ) ^ 4 *
          (torusPressure N (isoDoubleTorusDim (2 ^ n * (2 * m))) β -
            torusPressure N (isoDoubleTorusDim (2 ^ (n + (K + 1)) * (2 * m))) β) =
          ((2 ^ n * (4 * m) : ℕ) : ℝ) ^ 4 *
            (torusPressure N (isoDoubleTorusDim (2 ^ n * (2 * m))) β -
              torusPressure N (isoDoubleTorusDim (2 ^ (n + K) * (2 * m))) β) +
          ((2 ^ n * (4 * m) : ℕ) : ℝ) ^ 4 *
            (torusPressure N (isoDoubleTorusDim (2 * mK)) β -
              torusPressure N (isoDoubleTorusDim (4 * mK)) β) := by
        rw [hp_K, hp_K1]; ring
      have hgeom : (64 / 3 : ℝ) * (1 - (1 / 16 : ℝ) ^ K) + 20 * (1 / 16 : ℝ) ^ K =
          (64 / 3 : ℝ) * (1 - (1 / 16 : ℝ) ^ (K + 1)) := by
        rw [pow_succ]; ring
      rw [htel]
      nlinarith [ih.2, hscaled, hgeom]

/-- Elongated 4D rectangular cylinder `(2^j * 4m, 4m, 4m, 4m)` on spatial cross-section `(4m)³`. -/
abbrev rectCylinderDim (m j : ℕ) : Fin 4 → ℕ :=
  vec4Dim (2 ^ j * (4 * m)) (4 * m) (4 * m) (4 * m)

/-- **Two-Sided Elongated Rectangular Cylinder Trace Sandwich (`133849Z` Eq. `(1)`)**:
Whenever `singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100`, for every elongated temporal power
`r : ℕ` on spatial cross-section `(4m)³` and every dyadic reference volume `[2^K * (4m)]⁴`:
`-(10 / 7) * (a_N(2m; β))² ≤ (1 / 2) ^ r * log Z_N(2^r * (4m), 4m, 4m, 4m; β) - ((4m)⁴ * torusPressure N [2^K * (4m)]⁴ β) ≤ (64 / 3) * (a_N(2m; β))²`. -/
theorem rectangularCylinder_log_partitionFunction_sandwich
    (N m : ℕ) [NeZero m] (β : ℝ)
    (ha : singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100)
    (r K : ℕ) :
    (-(10 / 7 : ℝ) * (singleTorusPartitionDefect N (2 * m) β) ^ 2 ≤
      (1 / 2 : ℝ) ^ r * Real.log (partitionFunction N (rectCylinderDim m r) β) -
        ((4 * m : ℕ) : ℝ) ^ 4 *
          torusPressure N (isoDoubleTorusDim (2 ^ K * (2 * m))) β) ∧
    ((1 / 2 : ℝ) ^ r * Real.log (partitionFunction N (rectCylinderDim m r) β) -
        ((4 * m : ℕ) : ℝ) ^ 4 *
          torusPressure N (isoDoubleTorusDim (2 ^ K * (2 * m))) β ≤
      (64 / 3 : ℝ) * (singleTorusPartitionDefect N (2 * m) β) ^ 2) := by
  let a₀ := singleTorusPartitionDefect N (2 * m) β
  let rectDim := rectCylinderDim m
  let D₀ := isoDoubleTorusDim (2 * m)
  have hrect0 : rectDim 0 = D₀ := by
    funext ν; fin_cases ν <;> (dsimp [rectDim, rectCylinderDim, D₀, isoDoubleTorusDim, vec4Dim]; omega)
  have hlogD₀ : Real.log (partitionFunction N (rectDim 0) β) =
      ((4 * m : ℕ) : ℝ) ^ 4 * torusPressure N (isoDoubleTorusDim (2 * m)) β := by
    rw [anisoPartitionFunction_congr_dim N hrect0 β]
    unfold torusPressure
    have hvol : (∏ ν : Fin 4, (D₀ ν : ℝ)) = ((4 * m : ℕ) : ℝ) ^ 4 := by
      rw [Fin.prod_univ_four]; dsimp [D₀, isoDoubleTorusDim, vec4Dim]
      have h22 : ((2 * (2 * m) : ℕ) : ℝ) = ((4 * m : ℕ) : ℝ) := by push_cast; ring
      rw [h22]; ring
    have hpos : 0 < ((4 * m : ℕ) : ℝ) ^ 4 :=
      pow_pos (Nat.cast_pos.mpr (by have := NeZero.pos m; omega)) 4
    rw [hvol]
    exact (mul_div_cancel₀ _ (ne_of_gt hpos)).symm
  let y_rect : ℕ → ℝ := fun j => axisDoublingDefect N D₀ 0 (2 ^ j * (2 * m)) β
  have hy_rect_eq : ∀ j : ℕ,
      y_rect j = Real.log (partitionFunction N (rectDim j) β) -
        (1 / 2 : ℝ) * Real.log (partitionFunction N (rectDim (j + 1)) β) := by
    intro j
    dsimp only [y_rect]
    unfold axisDoublingDefect
    have hu1 : Function.update D₀ 0 (2 * (2 ^ j * (2 * m))) = rectDim j := by
      funext ν; fin_cases ν <;> (simp [D₀, rectDim, vec4Dim]; try ring)
    have hu2 : Function.update D₀ 0 (4 * (2 ^ j * (2 * m))) = rectDim (j + 1) := by
      funext ν
      fin_cases ν
      · simp [D₀, rectDim, vec4Dim]; rw [pow_succ]; ring
      · simp [D₀, rectDim, vec4Dim]; ring
      · simp [D₀, rectDim, vec4Dim]; ring
      · simp [D₀, rectDim, vec4Dim]; ring
    rw [anisoPartitionFunction_congr_dim N hu1 β, anisoPartitionFunction_congr_dim N hu2 β]
  have hy0_le : y_rect 0 ≤ (5 / 4 : ℝ) * a₀ ^ 2 := by
    have h := (singleTorusPartitionDefect_four_mul_and_pressure_step_le N m β ha).2.2
    have h0 : 2 ^ 0 * (2 * m) = 2 * m := by simp
    dsimp only [y_rect]
    rw [axisDoublingDefect_congr_dim N (rfl : D₀ = isoDoubleTorusDim (2 * m)) 0 h0 β]
    exact h
  have ha₀_nn : 0 ≤ a₀ := singleTorusPartitionDefect_even_nonneg N m β
  have hy0_nn_base : 0 ≤ y_rect 0 :=
    axisDoublingDefect_nonneg N D₀ 0 (2 ^ 0 * (2 * m)) β
  have hy_decay : ∀ j : ℕ, 0 ≤ y_rect j ∧ y_rect j ≤ (1 / 4 : ℝ) ^ j * y_rect 0 := by
    intro j
    induction j with
    | zero =>
        exact ⟨hy0_nn_base, by simp⟩
    | succ j ih =>
        have hnn : 0 ≤ y_rect (j + 1) :=
          axisDoublingDefect_nonneg N D₀ 0 (2 ^ (j + 1) * (2 * m)) β
        have hpow1 : (1 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hy0_small : y_rect 0 ≤ 5 / 40000 := by
          have hsq : a₀ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hj_le11 : y_rect j ≤ 1 / 11 := by
          have h1 : (1 / 4 : ℝ) ^ j * y_rect 0 ≤ 1 * (5 / 40000 : ℝ) :=
            mul_le_mul hpow1 hy0_small hy0_nn_base (by norm_num)
          linarith [ih.2, h1]
        have hstep : y_rect (j + 1) ≤ (5 / 4 : ℝ) * (y_rect j) ^ 2 := by
          have hrew : 2 ^ (j + 1) * (2 * m) = 2 * (2 ^ j * (2 * m)) := by
            rw [pow_succ]; ring
          dsimp only [y_rect]
          rw [axisDoublingDefect_congr_dim N (rfl : D₀ = D₀) 0 hrew β]
          exact axisDoublingDefect_double_le_five_quarters_sq N D₀ 0 (2 ^ j * (2 * m)) β hj_le11
        have hj_quarter : (5 / 4 : ℝ) * y_rect j ≤ 1 / 4 := by linarith
        have hnext : y_rect (j + 1) ≤ (1 / 4 : ℝ) ^ (j + 1) * y_rect 0 := by
          calc y_rect (j + 1) ≤ ((5 / 4 : ℝ) * y_rect j) * y_rect j := by linarith
            _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ j * y_rect 0) :=
                mul_le_mul hj_quarter ih.2 ih.1 (by norm_num)
            _ = (1 / 4 : ℝ) ^ (j + 1) * y_rect 0 := by rw [pow_succ]; ring
        exact ⟨hnn, hnext⟩
  have htel_r : ∀ j : ℕ,
      0 ≤ Real.log (partitionFunction N (rectDim 0) β) -
          (1 / 2 : ℝ) ^ j * Real.log (partitionFunction N (rectDim j) β) ∧
      Real.log (partitionFunction N (rectDim 0) β) -
          (1 / 2 : ℝ) ^ j * Real.log (partitionFunction N (rectDim j) β) ≤
        (8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ j) * y_rect 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        have hstep_eq : (1 / 2 : ℝ) ^ j * Real.log (partitionFunction N (rectDim j) β) -
            (1 / 2 : ℝ) ^ (j + 1) * Real.log (partitionFunction N (rectDim (j + 1)) β) =
            (1 / 2 : ℝ) ^ j * y_rect j := by
          rw [hy_rect_eq j, pow_succ]; ring
        have hstep_nn : 0 ≤ (1 / 2 : ℝ) ^ j * y_rect j :=
          mul_nonneg (by positivity) (hy_decay j).1
        have hstep_ub : (1 / 2 : ℝ) ^ j * y_rect j ≤ (1 / 8 : ℝ) ^ j * y_rect 0 := by
          calc (1 / 2 : ℝ) ^ j * y_rect j
              ≤ (1 / 2 : ℝ) ^ j * ((1 / 4 : ℝ) ^ j * y_rect 0) :=
                mul_le_mul_of_nonneg_left (hy_decay j).2 (by positivity)
            _ = ((1 / 2 : ℝ) ^ j * (1 / 4 : ℝ) ^ j) * y_rect 0 := by ring
            _ = (1 / 8 : ℝ) ^ j * y_rect 0 := by rw [← mul_pow]; norm_num
        have hgeom8 : (8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ j) + (1 / 8 : ℝ) ^ j =
            (8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ (j + 1)) := by
          rw [pow_succ]; ring
        refine ⟨by linarith [ih.1], ?_⟩
        nlinarith [ih.2, hstep_eq, hstep_ub, hgeom8]
  have hcauchy := torusPressure_dyadic_cauchy_le N m β ha 0 K
  have hb0 : 2 ^ 0 * (2 * m) = 2 * m := by simp
  have hbK : 2 ^ (0 + K) * (2 * m) = 2 ^ K * (2 * m) := by simp
  have hp0_eq : torusPressure N (isoDoubleTorusDim (2 ^ 0 * (2 * m))) β =
      torusPressure N (isoDoubleTorusDim (2 * m)) β :=
    torusPressure_congr_dim N (congrArg isoDoubleTorusDim hb0) β
  have hpK_eq : torusPressure N (isoDoubleTorusDim (2 ^ (0 + K) * (2 * m))) β =
      torusPressure N (isoDoubleTorusDim (2 ^ K * (2 * m))) β :=
    torusPressure_congr_dim N (congrArg isoDoubleTorusDim hbK) β
  have ha0_eq : singleTorusPartitionDefect N (2 ^ 0 * (2 * m)) β = a₀ :=
    singleTorusPartitionDefect_congr N hb0 β
  have h40_eq : ((2 ^ 0 * (4 * m) : ℕ) : ℝ) ^ 4 = ((4 * m : ℕ) : ℝ) ^ 4 := by simp
  rcases hcauchy with ⟨hc_nn, hc_ub⟩
  rw [hp0_eq, hpK_eq] at hc_nn hc_ub
  rw [ha0_eq, h40_eq] at hc_ub
  have h16_nn : 0 ≤ (1 / 16 : ℝ) ^ K := by positivity
  have h8_nn : 0 ≤ (1 / 8 : ℝ) ^ r := by positivity
  have hy0_nn : 0 ≤ y_rect 0 := (hy_decay 0).1
  have hp_diff_nn : 0 ≤ ((4 * m : ℕ) : ℝ) ^ 4 *
      (torusPressure N (isoDoubleTorusDim (2 * m)) β -
        torusPressure N (isoDoubleTorusDim (2 ^ K * (2 * m))) β) :=
    mul_nonneg (by positivity) hc_nn
  have hp_diff_ub : ((4 * m : ℕ) : ℝ) ^ 4 *
      (torusPressure N (isoDoubleTorusDim (2 * m)) β -
        torusPressure N (isoDoubleTorusDim (2 ^ K * (2 * m))) β) ≤
      (64 / 3 : ℝ) * a₀ ^ 2 := by
    have h1 : (64 / 3 : ℝ) * (1 - (1 / 16 : ℝ) ^ K) * a₀ ^ 2 ≤ (64 / 3 : ℝ) * a₀ ^ 2 := by
      nlinarith [sq_nonneg a₀]
    exact le_trans hc_ub h1
  have hr_bounds := htel_r r
  rw [hlogD₀] at hr_bounds
  have hr_ub : ((4 * m : ℕ) : ℝ) ^ 4 * torusPressure N (isoDoubleTorusDim (2 * m)) β -
      (1 / 2 : ℝ) ^ r * Real.log (partitionFunction N (rectDim r) β) ≤
      (10 / 7 : ℝ) * a₀ ^ 2 := by
    have h1 : (8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ r) * y_rect 0 ≤ (8 / 7 : ℝ) * y_rect 0 := by
      nlinarith
    linarith [hr_bounds.2, h1, hy0_le]
  refine ⟨?_, ?_⟩
  · linarith [hr_ub, hp_diff_nn]
  · linarith [hr_bounds.1, hp_diff_ub]

end TruthMines.YangMills4DMassGap
