module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BoundaryPinningAndTwoCutSwitch
public import TruthMines.Core.MeasureTheory.GaugeTheory.HolonomyBootstrapAndDeterminantFreeInterface
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.FourAxis
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Renormalized Matched-Box Block-Spin Disintegration, Cancelled-Cumulant Two-Cut Ratios, and `SwitchedCollar` Oscillation Audits

This module advances the 4D `SU(2)` Gear ③ intermediate-coupling finite-volume bridge across
`[1.04, β_*]` on two complementary fronts:

1. **Exact Non-Abelian Block-Spin Haar Disintegration & Renormalized Matched-Aspect Partition Ratios
   on Native `Lattice4DWilson` (`Section 1`)**:
   Constructs the continuous non-Abelian fiber reconstruction map
   `straightBlockFiberLift b V W := straightBlockBaseLift b (V * (straightBlockConfig b 0 W)⁻¹) * W`
   on `GaugeConfig N L × GaugeConfig N (straightBlockFineDim b L)`, proves
   `straightBlockConfig b 0 (straightBlockFiberLift b V W) = V`, and establishes by compact-group
   Haar uniqueness (`measurePreserving_straightBlockFiberLift_configHaar`) that `(V, W) ↦ Ψ_b(V, W)`
   transports `configHaar N L ⊗ configHaar N (b L)` onto `configHaar N (b L)`. Deduces the exact
   coarse integral factorization of `partitionFunction N (straightBlockFineDim b L) β` via the
   strictly positive, continuous, coarse-gauge-invariant conditional fiber partition function
   `straightBlockFiberPartition N b L β V`, gives the exact Radon–Nikodym density of the coarse
   pushforward `(wilsonMeasure N (b L) β).map (straightBlockConfig b 0)` for every `β : ℝ`
   (upgrading the `β = 0` identity of `WilsonBlockSpin.ProjectiveLaw`), and reduces fine matched-box
   log-partition ratios `2 log Z(b L₃, β) - log Z(b L₆, β)` (`b ∈ {2, 4, 5}`) directly to the
   `(3, 4³)` / `(6, 4³)` terminal gate at `β_eff` with identical cancellation of all extensive
   per-site fiber free-energy constants.

2. **First-Derivative Tilted Path Identity & Cancelled-Second-Cumulant `3, 6`-Cycle Log-Partition
   Enclosure (`Section 2`)**:
   Sharpens the whole-slice Hoeffding `(9 / 2) D²` quadratic penalty of `two-cut-tilts` §3 by
   proving both:
   - the exact first-derivative tilted path difference formula
     `2 Λ₃(1) - Λ₆(1) = ∫_0^1 (2 𝔼_{3,θ}[S₃] - 𝔼_{6,θ}[S₆]) dθ`, eliminating `(9 / 2) D²`
     completely under tilted temporal-wrap bounds; and
   - the exact cyclic covariance cancellation identity
     `2 Var(∑_{t ∈ Fin 3} Y_{3,t}) - Var(∑_{t ∈ Fin 6} Y_{6,t}) =
       6 (v₀⁽³⁾ - v₀⁽⁶⁾) + 12 (c₁⁽³⁾ - c₁⁽⁶⁾) - 12 c₂⁽⁶⁾ - 6 c₃⁽⁶⁾`,
     which cancels extensive equal-time variances and lag-1 covariances between `2 Λ₃` and `Λ₆`
     and yields an `O(|Λ_sp|)` linear-in-volume second-cumulant enclosure into the `1.004975²`
     matched-aspect terminal gate.

3. **Native 4D `SU(2)` Single-Link Action Sensitivity & `SwitchedCollar` Oscillation-Conservation
   Pinch Theorem (`Section 3`)**:
   Resolves the open near-field retention-vs-flag budget question of `switched-collar-test.md` on
   native 4D `SU(2)` `Lattice4DWilson` (`∀ μ, 2 ≤ L μ`): proves that modifying a single link `e₀`
   from `1` to `su2Rot a (2 r)` keeps every plaquette half-trace `≥ cos r` while shifting
   `wilsonAction β` by `6 β (1 - cos r)` (`12 β` at `r = π`), proves from lattice girth `|F| ≥ 4`
   and skip-persistence that `∑_A m_{A, e₀} ≥ 4 ∑_{F ∋ e₀} b_F`, and proves that any exact
   potential-switching decomposition satisfying `q < 1` in `switched-collar-test` Eq. (2) forces
   `∑_{F ∋ e₀} b_F < 1 / 4`, single-link retained oscillation `> 12 β - 1 / 4` (`> 12.23` and
   per-plaquette retained oscillation `> 2 β - 1 / 24 > 203 / 100` across `β ≥ 1.04`, more than
   `203×` above the `0.01` capped control), and hard-cutoff oscillation
   `> 6 β (1 - cos r) - 1 / 4` inside `Ω_r`.

4. **All-Cube `L ≥ 2` Saturated Stokes Quotient Budget Violation & Subexponential-Correlator
   Universal Foil No-Go (`Section 4`)**:
   Proves that for every cube side `L ≥ 2` (`d ≥ 2`), the saturated Stokes discrepancy cost
   `L² / 2` strictly exceeds the required single-shape average exterior budget
   `(L - 1) / (2 (d - 1))` (by a factor `> 3 L ≥ 12` in `d = 4` for `L ≥ 4`), and proves that any
   family of correlators obeying a power-law floor `c₀ / (s + 1)^k` (such as `4D U(1)` for
   `β ≥ 1.04`) cannot satisfy uniform `SwitchedCollar` exponential covariance decay `q < 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Set Finset Matrix
open scoped BigOperators Matrix InnerProductSpace ENNReal

/-! ## Section 1: Exact Non-Abelian Block-Spin Haar Disintegration & Renormalized Matched-Box Ratios -/

section NonAbelianBlockSpinDisintegration

private theorem straightBlockBase_injective' {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℕ) [NeZero b] : Function.Injective (straightBlockBase (L := L) b) := by
  intro x y h
  funext μ
  apply ZMod.val_injective
  have h' := congrArg (fun z : Site4D (straightBlockFineDim b L) => (z μ).val) h
  simp only [straightBlockBase_val] at h'
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne b)) h'

private theorem straightBlockBase_not_mem_interior {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℕ) [NeZero b] (x : Site4D L) (μ : Fin 4) {j : ℕ} (hj : 0 < j) (hb : j < b) :
    ¬∃ y : Site4D L, straightBlockBase b y = shiftSiteN (straightBlockBase b x) μ j := by
  rintro ⟨y, hy⟩
  have he := congrArg (fun z : Site4D (straightBlockFineDim b L) => (z μ).val) hy
  rw [straightBlockBase_val, straightBlockBase_shiftSiteN_val b x μ hb μ, ite_eq_left rfl] at he
  have hh : 0 = j := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hb] using congrArg (fun q => q % b) he
  omega

/-- Lift a coarse configuration `V : GaugeConfig N L` to the first fine link
`(straightBlockBase b x, μ)` of each aligned `b`-link coarse path, setting all interior
and non-aligned fine links to `1`. -/
noncomputable def straightBlockBaseLift {N : ℕ} {L : Fin 4 → ℕ}
    (b : ℕ) (V : GaugeConfig N L) : GaugeConfig N (straightBlockFineDim b L) :=
  fun e => by
    classical
    exact if h : ∃ x : Site4D L, straightBlockBase b x = e.1 then V (h.choose, e.2) else 1

@[simp]
theorem straightBlockBaseLift_at_base {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℕ) [NeZero b] (V : GaugeConfig N L) (x : Site4D L) (μ : Fin 4) :
    straightBlockBaseLift b V (straightBlockBase b x, μ) = V (x, μ) := by
  classical
  have hbase : ∃ y : Site4D L, straightBlockBase b y = straightBlockBase b x := ⟨x, rfl⟩
  unfold straightBlockBaseLift
  rw [dite_eq_left hbase, straightBlockBase_injective' b hbase.choose_spec]

theorem straightBlockBaseLift_of_not_base {N : ℕ} {L : Fin 4 → ℕ}
    (b : ℕ) (V : GaugeConfig N L) {e : Link4D (straightBlockFineDim b L)}
    (he : ¬∃ x : Site4D L, straightBlockBase b x = e.1) :
    straightBlockBaseLift b V e = 1 := by
  classical
  unfold straightBlockBaseLift
  exact dite_eq_right he

theorem continuous_straightBlockBaseLift {N : ℕ} {L : Fin 4 → ℕ} (b : ℕ) :
    Continuous (straightBlockBaseLift (N := N) (L := L) b) := by
  classical
  refine continuous_pi fun e => ?_
  by_cases h : ∃ x : Site4D L, straightBlockBase b x = e.1
  · have hfun : (fun V : GaugeConfig N L => straightBlockBaseLift b V e) =
        fun V => V (h.choose, e.2) := by
      funext V
      unfold straightBlockBaseLift
      exact dite_eq_left h
    rw [hfun]
    exact continuous_apply (h.choose, e.2)
  · have hfun : (fun V : GaugeConfig N L => straightBlockBaseLift b V e) = fun _ => (1 : SUN N) := by
      funext V
      exact straightBlockBaseLift_of_not_base b V h
    rw [hfun]
    exact continuous_const

/-- Left-multiplying a fine configuration `U` by `straightBlockBaseLift b V` left-multiplies its
aligned coarse holonomy `straightBlockConfig b 0 U` by `V`. -/
theorem straightBlockConfig_mul_baseLift {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (b : ℕ) [NeZero b]
    (V : GaugeConfig N L) (U : GaugeConfig N (straightBlockFineDim b L)) :
    straightBlockConfig b 0 (straightBlockBaseLift b V * U) =
      V * straightBlockConfig b 0 U := by
  funext ⟨x, μ⟩
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  let z := straightBlockBase b x
  have hleft : straightBlockBaseLift b V (z, μ) = V (x, μ) :=
    straightBlockBaseLift_at_base b V x μ
  have hrest :
      straightHolonomy (straightBlockBaseLift b V * U) μ k (shiftSite z μ) =
        straightHolonomy U μ k (shiftSite z μ) := by
    apply straightHolonomy_congr_slots
    intro j hj
    have hn := straightBlockBase_not_mem_interior b x μ (Nat.zero_lt_succ j) (hk ▸ Nat.succ_lt_succ hj)
    have hn' : ¬∃ y : Site4D L, straightBlockBase b y = shiftSiteN (shiftSite z μ) μ j := by
      simpa only [z, shiftSiteN_succ] using hn
    have hval : straightBlockBaseLift b V (shiftSiteN (shiftSite z μ) μ j, μ) = 1 :=
      straightBlockBaseLift_of_not_base b V hn'
    rw [Pi.mul_apply, hval, one_mul]
  change straightHolonomy (straightBlockBaseLift b V * U) μ b (z + 0) =
    V (x, μ) * straightHolonomy U μ b (z + 0)
  have hword (W : GaugeConfig N (straightBlockFineDim b L)) :
      straightHolonomy W μ b z = W (z, μ) * straightHolonomy W μ k (shiftSite z μ) :=
    (congrArg (fun j => straightHolonomy W μ j z) hk).trans rfl
  rw [add_zero, hword, hword, Pi.mul_apply, hleft, hrest, mul_assoc]

/-- Non-Abelian fiber reconstruction map `Ψ_b(V, W)` adjusting the first fine link of each
aligned `b`-step coarse path so that `straightBlockConfig b 0 (Ψ_b(V, W)) = V` while preserving
all non-base links of `W`. -/
noncomputable def straightBlockFiberLift {N : ℕ} {L : Fin 4 → ℕ}
    (b : ℕ) (V : GaugeConfig N L) (W : GaugeConfig N (straightBlockFineDim b L)) :
    GaugeConfig N (straightBlockFineDim b L) :=
  straightBlockBaseLift b (V * (straightBlockConfig b 0 W)⁻¹) * W

theorem continuous_straightBlockFiberLift {N : ℕ} {L : Fin 4 → ℕ} (b : ℕ) :
    Continuous (fun p : GaugeConfig N L × GaugeConfig N (straightBlockFineDim b L) =>
      straightBlockFiberLift b p.1 p.2) := by
  have hB : Continuous (fun p : GaugeConfig N L × GaugeConfig N (straightBlockFineDim b L) =>
      p.1 * (straightBlockConfig b 0 p.2)⁻¹) :=
    continuous_fst.mul ((continuous_straightBlockConfig b 0).comp continuous_snd).inv
  exact ((continuous_straightBlockBaseLift b).comp hB).mul continuous_snd

/-- `straightBlockFiberLift b V W` projects identically to `V` under `straightBlockConfig b 0`
for every fiber field `W`. -/
@[simp]
theorem straightBlockConfig_straightBlockFiberLift {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (b : ℕ) [NeZero b]
    (V : GaugeConfig N L) (W : GaugeConfig N (straightBlockFineDim b L)) :
    straightBlockConfig b 0 (straightBlockFiberLift b V W) = V := by
  unfold straightBlockFiberLift
  rw [straightBlockConfig_mul_baseLift, mul_assoc, inv_mul_cancel, mul_one]

/-- Two fine configurations that agree on all non-base links and have the same coarse straight
holonomy `straightBlockConfig b 0` are identical everywhere on `Link4D (straightBlockFineDim b L)`. -/
theorem eq_of_straightBlockConfig_eq_of_nonBase_eq {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (b : ℕ) [NeZero b]
    {U₁ U₂ : GaugeConfig N (straightBlockFineDim b L)}
    (hB : straightBlockConfig b 0 U₁ = straightBlockConfig b 0 U₂)
    (hnb : ∀ e : Link4D (straightBlockFineDim b L),
      (¬∃ x : Site4D L, straightBlockBase b x = e.1) → U₁ e = U₂ e) :
    U₁ = U₂ := by
  funext e
  by_cases hbase : ∃ x : Site4D L, straightBlockBase b x = e.1
  · rcases hbase with ⟨x, hx⟩
    rcases e with ⟨z, μ⟩
    dsimp at hx
    subst hx
    have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    have hBe := congrFun hB (x, μ)
    change straightHolonomy U₁ μ b (straightBlockBase b x + 0) =
      straightHolonomy U₂ μ b (straightBlockBase b x + 0) at hBe
    rw [add_zero] at hBe
    have hword (W : GaugeConfig N (straightBlockFineDim b L)) :
        straightHolonomy W μ b (straightBlockBase b x) =
          W (straightBlockBase b x, μ) *
            straightHolonomy W μ k (shiftSite (straightBlockBase b x) μ) :=
      (congrArg (fun j => straightHolonomy W μ j (straightBlockBase b x)) hk).trans rfl
    rw [hword U₁, hword U₂] at hBe
    have htail :
        straightHolonomy U₁ μ k (shiftSite (straightBlockBase b x) μ) =
          straightHolonomy U₂ μ k (shiftSite (straightBlockBase b x) μ) := by
      apply straightHolonomy_congr_slots
      intro j hj
      have hn := straightBlockBase_not_mem_interior b x μ (Nat.zero_lt_succ j)
        (hk ▸ Nat.succ_lt_succ hj)
      have hn' : ¬∃ y : Site4D L,
          straightBlockBase b y = shiftSiteN (shiftSite (straightBlockBase b x) μ) μ j := by
        simpa only [shiftSiteN_succ] using hn
      exact hnb _ hn'
    rw [htail] at hBe
    exact mul_right_cancel hBe
  · exact hnb e hbase

/-- Reconstructing `U` from its own coarse holonomy `straightBlockConfig b 0 U` and any `W`
agreeing with `U` on non-base links recovers `U` identically. -/
theorem straightBlockFiberLift_eq_self_of_nonBase {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (b : ℕ) [NeZero b]
    (U W : GaugeConfig N (straightBlockFineDim b L))
    (hnb : ∀ e : Link4D (straightBlockFineDim b L),
      (¬∃ x : Site4D L, straightBlockBase b x = e.1) → W e = U e) :
    straightBlockFiberLift b (straightBlockConfig b 0 U) W = U := by
  apply eq_of_straightBlockConfig_eq_of_nonBase_eq b
  · exact straightBlockConfig_straightBlockFiberLift b (straightBlockConfig b 0 U) W
  · intro e he
    unfold straightBlockFiberLift
    rw [Pi.mul_apply, straightBlockBaseLift_of_not_base b _ he, one_mul]
    exact hnb e he

private theorem measurePreserving_skew_fst
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {f : X × Y → X} (hf : Measurable f)
    (hmp : ∀ y : Y, MeasurePreserving (fun x => f (x, y)) μ μ) :
    MeasurePreserving (fun p : X × Y => (f p, p.2)) (μ.prod ν) (μ.prod ν) := by
  have hgm : Measurable (Function.uncurry fun y x => f (x, y)) := by
    change Measurable (f ∘ Prod.swap)
    exact hf.comp measurable_swap
  have hmid : MeasurePreserving (fun q : Y × X => (q.1, f (q.2, q.1))) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (g := fun y x => f (x, y)) hgm
      (Eventually.of_forall fun y => (hmp y).map_eq)
  have hcomp := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).comp
    (hmid.comp (Measure.measurePreserving_swap (μ := μ) (ν := ν)))
  simpa only [Function.comp_def, Prod.swap] using hcomp

private theorem measurePreserving_integral_comp
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  have h := integral_map hf.aemeasurable (hf.map_eq.symm ▸ hg)
  rw [hf.map_eq] at h
  exact h.symm

/-- **Exact Non-Abelian Block-Spin Haar Disintegration**:
Under independent coarse and fine Haar laws `configHaar N L ⊗ configHaar N (straightBlockFineDim b L)`,
the reconstructed fine field `straightBlockFiberLift b V W` has the exact fine Haar law
`configHaar N (straightBlockFineDim b L)`. -/
theorem measurePreserving_straightBlockFiberLift_configHaar
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (b : ℕ) [NeZero b] :
    MeasurePreserving
      (fun p : GaugeConfig N L × GaugeConfig N (straightBlockFineDim b L) =>
        straightBlockFiberLift b p.1 p.2)
      ((configHaar N L).prod (configHaar N (straightBlockFineDim b L)))
      (configHaar N (straightBlockFineDim b L)) := by
  let Ψ := fun p : GaugeConfig N L × GaugeConfig N (straightBlockFineDim b L) =>
    straightBlockFiberLift b p.1 p.2
  let μc := configHaar N L
  let μf := configHaar N (straightBlockFineDim b L)
  let P := μc.prod μf
  let Q := P.map Ψ
  have hΨ : Measurable Ψ := (continuous_straightBlockFiberLift b).measurable
  have : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply hΨ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : Measure.IsMulLeftInvariant Q := by
    constructor
    intro A
    let Abase : GaugeConfig N L := fun c => A (straightBlockBase b c.1, c.2)
    let R : GaugeConfig N (straightBlockFineDim b L) → GaugeConfig N L :=
      fun W => (straightBlockConfig b 0 W)⁻¹ * Abase⁻¹ * straightBlockConfig b 0 (A * W)
    have hR_cont : Continuous R :=
      (((continuous_straightBlockConfig b 0).inv.mul continuous_const).mul
        ((continuous_straightBlockConfig b 0).comp (continuous_const.mul continuous_id)))
    let f : GaugeConfig N L × GaugeConfig N (straightBlockFineDim b L) → GaugeConfig N L :=
      fun p => (Abase * p.1) * R p.2
    have hf_meas : Measurable f :=
      ((continuous_const.mul continuous_fst).mul (hR_cont.comp continuous_snd)).measurable
    have hskew : MeasurePreserving (fun p => (f p, p.2)) P P := by
      refine measurePreserving_skew_fst hf_meas fun W => ?_
      exact (measurePreserving_mul_right μc (R W)).comp (measurePreserving_mul_left μc Abase)
    have hprod2 : MeasurePreserving (fun p : GaugeConfig N L ×
        GaugeConfig N (straightBlockFineDim b L) => (p.1, A * p.2)) P P :=
      (MeasurePreserving.id μc).prod (measurePreserving_mul_left μf A)
    let T := (fun p : GaugeConfig N L × GaugeConfig N (straightBlockFineDim b L) =>
      (p.1, A * p.2)) ∘ (fun p => (f p, p.2))
    have hT : MeasurePreserving T P P := hprod2.comp hskew
    have hintertwine : Ψ ∘ T = (A * ·) ∘ Ψ := by
      funext ⟨V, W⟩
      dsimp [Ψ, T, f, R, straightBlockFiberLift]
      funext e
      by_cases hbase : ∃ x : Site4D L, straightBlockBase b x = e.1
      · rcases hbase with ⟨x, hx⟩
        rcases e with ⟨z, μ⟩
        dsimp at hx
        subst hx
        simp only [Pi.mul_apply, Pi.inv_apply, straightBlockBaseLift_at_base, Abase]
        group
      · simp only [Pi.mul_apply, straightBlockBaseLift_of_not_base b _ hbase, one_mul]
    rw [show Measure.map (A * ·) Q = P.map ((A * ·) ∘ Ψ) from
      Measure.map_map (measurable_const.mul measurable_id) hΨ,
      ← hintertwine, ← Measure.map_map hΨ hT.measurable, hT.map_eq]
  have hHaar (R_meas : Measure (GaugeConfig N (straightBlockFineDim b L)))
      [Measure.IsMulLeftInvariant R_meas] [IsProbabilityMeasure R_meas] :
      Measure.IsHaarMeasure R_meas :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior R_meas Set.univ isCompact_univ
      (by simp) (by simp) (by simp)
  have := hHaar Q
  have := hHaar μf
  exact ⟨hΨ, Measure.isHaarMeasure_eq_of_isProbabilityMeasure Q μf⟩

/-- Conditional block-spin fiber partition function `Z_fiber(N, b, L, β; V)` giving the unnormalized
effective coarse Boltzmann weight of `V : GaugeConfig N L` under `straightBlockConfig b 0`. -/
noncomputable def straightBlockFiberPartition (N b : ℕ) (L : Fin 4 → ℕ)
    [NeZero b] [∀ μ, NeZero (L μ)] (β : ℝ) (V : GaugeConfig N L) : ℝ :=
  ∫ W : GaugeConfig N (straightBlockFineDim b L),
    boltzmannWeight β (straightBlockFiberLift b V W)
    ∂(configHaar N (straightBlockFineDim b L))

theorem continuous_straightBlockFiberPartition (N b : ℕ) (L : Fin 4 → ℕ)
    [NeZero b] [∀ μ, NeZero (L μ)] (β : ℝ) :
    Continuous (straightBlockFiberPartition N b L β) := by
  unfold straightBlockFiberPartition
  let f : GaugeConfig N L → GaugeConfig N (straightBlockFineDim b L) → ℝ :=
    fun V W => boltzmannWeight β (straightBlockFiberLift b V W)
  have hf : Continuous (Function.uncurry f) :=
    (continuous_boltzmannWeight β).comp (continuous_straightBlockFiberLift b)
  have hset := continuous_parametric_integral_of_continuous
    (μ := configHaar N (straightBlockFineDim b L)) hf isCompact_univ
  simpa only [Measure.restrict_univ, f] using hset

theorem straightBlockFiberPartition_pos (N b : ℕ) (L : Fin 4 → ℕ)
    [NeZero b] [∀ μ, NeZero (L μ)] (β : ℝ) (V : GaugeConfig N L) :
    0 < straightBlockFiberPartition N b L β V := by
  set c : ℝ :=
    Real.exp (-(|β| * (2 * (Fintype.card (Plaquette4D (straightBlockFineDim b L)) : ℝ))))
  have hc_pos : 0 < c := Real.exp_pos _
  have hint : Integrable
      (fun W : GaugeConfig N (straightBlockFineDim b L) =>
        boltzmannWeight β (straightBlockFiberLift b V W))
      (configHaar N (straightBlockFineDim b L)) :=
    ((continuous_boltzmannWeight β).comp
      ((continuous_straightBlockFiberLift b).comp (continuous_const.prodMk continuous_id)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc_int :
      ∫ _W : GaugeConfig N (straightBlockFineDim b L), c
        ∂(configHaar N (straightBlockFineDim b L)) = c := by
    simp [Measure.real, measure_univ]
  have hle : c ≤ straightBlockFiberPartition N b L β V := by
    rw [← hc_int]
    unfold straightBlockFiberPartition
    exact integral_mono (integrable_const c) hint fun W => exp_neg_le_boltzmannWeight β _
  exact lt_of_lt_of_le hc_pos hle

/-- Lift a coarse lattice gauge transformation `g : Site4D L → SUN N` to the aligned fine lattice
by placing `g x` at base sites `straightBlockBase b x` and `1` at all other fine sites. -/
noncomputable def straightBlockGaugeLift {N : ℕ} {L : Fin 4 → ℕ}
    (b : ℕ) (g : Site4D L → SUN N) : Site4D (straightBlockFineDim b L) → SUN N :=
  fun z => by
    classical
    exact if h : ∃ x : Site4D L, straightBlockBase b x = z then g h.choose else 1

@[simp]
theorem straightBlockGaugeLift_at_base {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℕ) [NeZero b] (g : Site4D L → SUN N) (x : Site4D L) :
    straightBlockGaugeLift b g (straightBlockBase b x) = g x := by
  classical
  have hbase : ∃ y : Site4D L, straightBlockBase b y = straightBlockBase b x := ⟨x, rfl⟩
  unfold straightBlockGaugeLift
  rw [dite_eq_left hbase, straightBlockBase_injective' b hbase.choose_spec]

/-- Exact equivariance of `straightBlockFiberLift` under lifted coarse gauge transformations. -/
theorem gaugeTransform_straightBlockFiberLift {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (b : ℕ) [NeZero b]
    (g : Site4D L → SUN N) (V : GaugeConfig N L)
    (W : GaugeConfig N (straightBlockFineDim b L)) :
    gaugeTransform (straightBlockGaugeLift b g) (straightBlockFiberLift b V W) =
      straightBlockFiberLift b (gaugeTransform g V)
        (gaugeTransform (straightBlockGaugeLift b g) W) := by
  apply eq_of_straightBlockConfig_eq_of_nonBase_eq b
  · rw [straightBlockConfig_gaugeTransform, straightBlockConfig_straightBlockFiberLift,
      straightBlockConfig_straightBlockFiberLift]
    have hg_eq : (fun x => straightBlockGaugeLift b g (straightBlockBase b x + 0)) = g := by
      funext x
      rw [add_zero, straightBlockGaugeLift_at_base]
    rw [hg_eq]
  · intro e he
    simp only [gaugeTransform, straightBlockFiberLift, Pi.mul_apply,
      straightBlockBaseLift_of_not_base b _ he, one_mul]

private theorem measurePreserving_gaugeTransform_configHaar'
    {N : ℕ} {M : Fin 4 → ℕ} [∀ i, NeZero (M i)] (g : Site4D M → SUN N) :
    MeasurePreserving (gaugeTransform g) (configHaar N M) (configHaar N M) := by
  let a : GaugeConfig N M := fun e => g e.1
  let d : GaugeConfig N M := fun e => (g (shiftSite e.1 e.2))⁻¹
  have heq : gaugeTransform g = ((· * d) ∘ (a * ·)) := by
    funext U e
    rfl
  rw [heq]
  exact (measurePreserving_mul_right (configHaar N M) d).comp
    (measurePreserving_mul_left (configHaar N M) a)

/-- **Exact Coarse Gauge Invariance of the Block-Spin Effective Boltzmann Weight**:
`straightBlockFiberPartition N b L β` is invariant under every coarse `SU(N)` lattice gauge
transformation `g : Site4D L → SUN N`. -/
theorem straightBlockFiberPartition_gaugeTransform {N b : ℕ} {L : Fin 4 → ℕ}
    [NeZero b] [∀ μ, NeZero (L μ)] (β : ℝ)
    (g : Site4D L → SUN N) (V : GaugeConfig N L) :
    straightBlockFiberPartition N b L β (gaugeTransform g V) =
      straightBlockFiberPartition N b L β V := by
  let gf := straightBlockGaugeLift b g
  have hmp : MeasurePreserving (gaugeTransform gf)
      (configHaar N (straightBlockFineDim b L)) (configHaar N (straightBlockFineDim b L)) :=
    measurePreserving_gaugeTransform_configHaar' gf
  unfold straightBlockFiberPartition
  have hg_cont : Continuous (fun W : GaugeConfig N (straightBlockFineDim b L) =>
      boltzmannWeight β (straightBlockFiberLift b (gaugeTransform g V) W)) :=
    (continuous_boltzmannWeight β).comp
      ((continuous_straightBlockFiberLift b).comp (continuous_const.prodMk continuous_id))
  rw [← measurePreserving_integral_comp hmp hg_cont.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  dsimp only
  rw [← gaugeTransform_straightBlockFiberLift b g V W]
  unfold boltzmannWeight
  rw [wilsonAction_gaugeTransform]

/-- **Exact Coarse Integral Factorization of Fine-Torus Expectations & Partition Functions**:
For any integrable observable `F` on `GaugeConfig N (straightBlockFineDim b L)`, its fine Haar
integral equals the iterated coarse-then-fiber Haar integral via `straightBlockFiberLift b`. -/
theorem integral_straightBlockFineDim_eq_iterated {N b : ℕ} {L : Fin 4 → ℕ}
    [NeZero b] [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N (straightBlockFineDim b L) → ℝ}
    (hF : Continuous F) :
    (∫ U, F U ∂(configHaar N (straightBlockFineDim b L))) =
      ∫ V, (∫ W, F (straightBlockFiberLift b V W)
        ∂(configHaar N (straightBlockFineDim b L))) ∂(configHaar N L) := by
  have hmp := measurePreserving_straightBlockFiberLift_configHaar (N := N) (L := L) b
  have hcomp : Continuous
      (fun p : GaugeConfig N L × GaugeConfig N (straightBlockFineDim b L) =>
        F (straightBlockFiberLift b p.1 p.2)) :=
    hF.comp (continuous_straightBlockFiberLift b)
  have hint_prod : Integrable
      (fun p : GaugeConfig N L × GaugeConfig N (straightBlockFineDim b L) =>
        F (straightBlockFiberLift b p.1 p.2))
      ((configHaar N L).prod (configHaar N (straightBlockFineDim b L))) :=
    hcomp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← measurePreserving_integral_comp hmp hF.aestronglyMeasurable]
  exact integral_prod _ hint_prod

/-- **Exact Coarse Integral Factorization of the Fine 4D `SU(N)` Wilson Partition Function**:
`Z(N, b L, β) = ∫_{GaugeConfig N L} Z_fiber(N, b, L, β; V) dμ_Haar(V)`. -/
theorem partitionFunction_straightBlockFineDim_eq_coarse_integral
    (N b : ℕ) (L : Fin 4 → ℕ) [NeZero b] [∀ μ, NeZero (L μ)] (β : ℝ) :
    partitionFunction N (straightBlockFineDim b L) β =
      ∫ V : GaugeConfig N L, straightBlockFiberPartition N b L β V ∂(configHaar N L) :=
  integral_straightBlockFineDim_eq_iterated (continuous_boltzmannWeight β)

/-- **Exact Coarse Pushforward Expectation Formula for All `β : ℝ`** (extending `ProjectiveLaw`'s
`β = 0` identity): for every continuous coarse observable `G : GaugeConfig N L → ℝ`,
`𝔼_{wilson(b L, β)}[G ∘ straightBlockConfig b 0] =
  (∫_V G(V) Z_fiber(N, b, L, β; V) dμ_Haar(V)) / Z(N, b L, β)`. -/
theorem integral_straightBlockConfig_wilsonMeasure
    (N b : ℕ) (L : Fin 4 → ℕ) [NeZero b] [∀ μ, NeZero (L μ)] (β : ℝ)
    {G : GaugeConfig N L → ℝ} (hG : Continuous G) :
    (∫ U, G (straightBlockConfig b 0 U)
      ∂(wilsonMeasure N (straightBlockFineDim b L) β)) =
      (∫ V, G V * straightBlockFiberPartition N b L β V ∂(configHaar N L)) /
        partitionFunction N (straightBlockFineDim b L) β := by
  rw [integral_wilsonMeasure, wilsonExpectation]
  congr 1
  have hcont : Continuous (fun U : GaugeConfig N (straightBlockFineDim b L) =>
      G (straightBlockConfig b 0 U) * boltzmannWeight β U) :=
    (hG.comp (continuous_straightBlockConfig b 0)).mul (continuous_boltzmannWeight β)
  rw [integral_straightBlockFineDim_eq_iterated hcont]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  dsimp only
  have hsimp : (fun W : GaugeConfig N (straightBlockFineDim b L) =>
      G (straightBlockConfig b 0 (straightBlockFiberLift b V W)) *
        boltzmannWeight β (straightBlockFiberLift b V W)) =
      fun W => G V * boltzmannWeight β (straightBlockFiberLift b V W) := by
    funext W
    rw [straightBlockConfig_straightBlockFiberLift]
  rw [hsimp, integral_const_mul]
  rfl

/-- Renormalized coarse action excess `ΔΦ(V) = log Z_fiber(N, b, L, β; V) + S_W(β_eff, V) - c_bulk`
comparing the exact block-spin effective law at fine coupling `β` against a coarse reference
Wilson law at coupling `β_eff` up to an extensive bulk free-energy shift `c_bulk`. -/
noncomputable def renormalizedBlockSpinExcess (N b : ℕ) (L : Fin 4 → ℕ)
    [NeZero b] [∀ μ, NeZero (L μ)] (β β_eff c_bulk : ℝ) (V : GaugeConfig N L) : ℝ :=
  Real.log (straightBlockFiberPartition N b L β V) + wilsonAction β_eff V - c_bulk

/-- Exact identity relating the fine partition function `Z(N, b L, β)` to the coarse reference
partition function `Z(N, L, β_eff)` via the renormalized excess `ΔΦ`. -/
theorem partitionFunction_straightBlockFineDim_eq_renormalized_tilted
    (N b : ℕ) (L : Fin 4 → ℕ) [NeZero b] [∀ μ, NeZero (L μ)] (β β_eff c_bulk : ℝ) :
    partitionFunction N (straightBlockFineDim b L) β =
      Real.exp c_bulk * partitionFunction N L β_eff *
        ∫ V, Real.exp (renormalizedBlockSpinExcess N b L β β_eff c_bulk V)
          ∂(wilsonMeasure N L β_eff) := by
  have hZc_ne : partitionFunction N L β_eff ≠ 0 := (partitionFunction_pos N L β_eff).ne'
  rw [integral_wilsonMeasure, wilsonExpectation,
    partitionFunction_straightBlockFineDim_eq_coarse_integral]
  have hmul :
      Real.exp c_bulk * partitionFunction N L β_eff *
        ((∫ V, Real.exp (renormalizedBlockSpinExcess N b L β β_eff c_bulk V) *
          boltzmannWeight β_eff V ∂(configHaar N L)) / partitionFunction N L β_eff) =
      ∫ V, Real.exp c_bulk *
        (Real.exp (renormalizedBlockSpinExcess N b L β β_eff c_bulk V) *
          boltzmannWeight β_eff V) ∂(configHaar N L) := by
    rw [integral_const_mul]
    field_simp [hZc_ne]
  rw [hmul]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  dsimp only
  unfold renormalizedBlockSpinExcess boltzmannWeight
  have hpos := straightBlockFiberPartition_pos N b L β V
  have hexp :
      Real.exp c_bulk *
        (Real.exp (Real.log (straightBlockFiberPartition N b L β V) + wilsonAction β_eff V - c_bulk) *
          Real.exp (-wilsonAction β_eff V)) =
      Real.exp (Real.log (straightBlockFiberPartition N b L β V)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hexp, Real.exp_log hpos]

/-- **Renormalized Matched-Box Log-Partition Ratio Bridge (`s_fine = b · s_coarse`)**:
For any coarse box pair `(L₃, L₆)` satisfying the doubling volume relation `2 c₃ = c₆`
(e.g. `c_p = c_site * |Site4D L_p|` on `3 × 4³` vs `6 × 4³`) and any integer block factor `b ≥ 1`
(covering `b ∈ {2, 4, 5}` in `WilsonFourWindow.split_grids`), all extensive bulk fiber free-energy
constants cancel identically and the fine matched-aspect log ratio decomposes exactly into the
coarse reference log ratio at `β_eff` plus the `2 Λ₃ - Λ₆` renormalized cumulant difference. -/
theorem matchedBox_logRatio_renormalized_reduction
    (N b : ℕ) (L₃ L₆ : Fin 4 → ℕ)
    [NeZero b] [∀ μ, NeZero (L₃ μ)] [∀ μ, NeZero (L₆ μ)]
    (β β_eff c_site : ℝ)
    (hvol : 2 * (Fintype.card (Site4D L₃) : ℝ) = (Fintype.card (Site4D L₆) : ℝ)) :
    let c₃ := c_site * (Fintype.card (Site4D L₃) : ℝ)
    let c₆ := c_site * (Fintype.card (Site4D L₆) : ℝ)
    2 * Real.log (partitionFunction N (straightBlockFineDim b L₃) β) -
      Real.log (partitionFunction N (straightBlockFineDim b L₆) β) =
    (2 * Real.log (partitionFunction N L₃ β_eff) -
      Real.log (partitionFunction N L₆ β_eff)) +
    (2 * Real.log (∫ V, Real.exp (renormalizedBlockSpinExcess N b L₃ β β_eff c₃ V)
          ∂(wilsonMeasure N L₃ β_eff)) -
      Real.log (∫ V, Real.exp (renormalizedBlockSpinExcess N b L₆ β β_eff c₆ V)
          ∂(wilsonMeasure N L₆ β_eff))) := by
  intro c₃ c₆
  have hZ3_fine := partitionFunction_pos N (straightBlockFineDim b L₃) β
  have hZ6_fine := partitionFunction_pos N (straightBlockFineDim b L₆) β
  have hZ3_coarse := partitionFunction_pos N L₃ β_eff
  have hZ6_coarse := partitionFunction_pos N L₆ β_eff
  have hId3 := partitionFunction_straightBlockFineDim_eq_renormalized_tilted N b L₃ β β_eff c₃
  have hId6 := partitionFunction_straightBlockFineDim_eq_renormalized_tilted N b L₆ β β_eff c₆
  set I₃ : ℝ := ∫ V, Real.exp (renormalizedBlockSpinExcess N b L₃ β β_eff c₃ V)
    ∂(wilsonMeasure N L₃ β_eff)
  set I₆ : ℝ := ∫ V, Real.exp (renormalizedBlockSpinExcess N b L₆ β β_eff c₆ V)
    ∂(wilsonMeasure N L₆ β_eff)
  have hI3_pos : 0 < I₃ := by
    have hmul_pos : 0 < Real.exp c₃ * partitionFunction N L₃ β_eff :=
      mul_pos (Real.exp_pos c₃) hZ3_coarse
    nlinarith [hZ3_fine, hId3]
  have hI6_pos : 0 < I₆ := by
    have hmul_pos : 0 < Real.exp c₆ * partitionFunction N L₆ β_eff :=
      mul_pos (Real.exp_pos c₆) hZ6_coarse
    nlinarith [hZ6_fine, hId6]
  rw [hId3, hId6,
    Real.log_mul (mul_pos (Real.exp_pos c₃) hZ3_coarse).ne' hI3_pos.ne',
    Real.log_mul (Real.exp_pos c₃).ne' hZ3_coarse.ne', Real.log_exp,
    Real.log_mul (mul_pos (Real.exp_pos c₆) hZ6_coarse).ne' hI6_pos.ne',
    Real.log_mul (Real.exp_pos c₆).ne' hZ6_coarse.ne', Real.log_exp]
  have hc_cancel : 2 * c₃ - c₆ = 0 := by
    calc
      2 * c₃ - c₆
        = c_site * (2 * (Fintype.card (Site4D L₃) : ℝ)) -
            c_site * (Fintype.card (Site4D L₆) : ℝ) := by dsimp [c₃, c₆]; ring
      _ = 0 := by rw [hvol]; ring
  linarith [hc_cancel]

end NonAbelianBlockSpinDisintegration

/-! ## Section 2: First-Derivative Tilted Path Identity & Cancelled-Second-Cumulant `3, 6`-Cycle Enclosure -/

section CancelledCumulantTwoCutBridge

/-- Exact `θ`-derivative of the tilted log-partition function `Λ(θ) = log (∫ exp(θ S ω) dμ)` on
any probability space with an almost-everywhere bounded measurable observable `S`. -/
theorem hasDerivAt_tiltedLogPartition
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → ℝ} {M : ℝ}
    (hS_meas : AEStronglyMeasurable S μ)
    (hS_bound : ∀ᵐ ω ∂μ, |S ω| ≤ M)
    (θ₀ : ℝ) :
    HasDerivAt (fun θ : ℝ => Real.log (∫ ω, Real.exp (θ * S ω) ∂μ))
      ((∫ ω, S ω * Real.exp (θ₀ * S ω) ∂μ) / (∫ ω, Real.exp (θ₀ * S ω) ∂μ)) θ₀ := by
  have hM_nonneg : 0 ≤ M := by
    have hprob : μ univ ≠ 0 := by simp
    by_contra hlt
    have hlt' : M < 0 := lt_of_not_ge hlt
    have hempty : ∀ᵐ ω ∂μ, False := by
      filter_upwards [hS_bound] with ω hω
      linarith [abs_nonneg (S ω), hω, hlt']
    have hzero : μ univ = 0 := by simpa using ae_iff.mp hempty
    exact hprob hzero
  let F : ℝ → Ω → ℝ := fun θ ω => Real.exp (θ * S ω)
  let F' : ℝ → Ω → ℝ := fun θ ω => S ω * Real.exp (θ * S ω)
  let B : ℝ := M * Real.exp ((|θ₀| + 1) * M)
  have hF_meas : ∀ θ : ℝ, AEStronglyMeasurable (F θ) μ := fun θ =>
    Real.continuous_exp.comp_aestronglyMeasurable (hS_meas.const_mul θ)
  have hF_int : ∀ θ : ℝ, Integrable (F θ) μ := fun θ => by
    refine (integrable_const (Real.exp (|θ| * M))).mono' (hF_meas θ) ?_
    filter_upwards [hS_bound] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hω (abs_nonneg θ)))
  have hF'_meas : AEStronglyMeasurable (F' θ₀) μ :=
    hS_meas.mul (hF_meas θ₀)
  have hbound_ae : ∀ᵐ ω ∂μ, ∀ θ ∈ Metric.ball θ₀ 1, ‖F' θ ω‖ ≤ B := by
    filter_upwards [hS_bound] with ω hω θ hθ
    change |S ω * Real.exp (θ * S ω)| ≤ M * Real.exp ((|θ₀| + 1) * M)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hθ_abs : |θ| ≤ |θ₀| + 1 := by
      have hd : |θ - θ₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hθ
      linarith [abs_sub_abs_le_abs_sub θ θ₀, hd]
    have hexp_le : Real.exp (θ * S ω) ≤ Real.exp ((|θ₀| + 1) * M) := by
      apply Real.exp_le_exp.mpr
      calc
        θ * S ω ≤ |θ * S ω| := le_abs_self _
        _ = |θ| * |S ω| := abs_mul θ (S ω)
        _ ≤ (|θ₀| + 1) * M :=
            mul_le_mul hθ_abs hω (abs_nonneg _) (by positivity)
    exact mul_le_mul hω hexp_le (Real.exp_pos _).le hM_nonneg
  have hderiv_pt : ∀ᵐ ω ∂μ, ∀ θ ∈ Metric.ball θ₀ 1, HasDerivAt (fun t => F t ω) (F' θ ω) θ := by
    refine Eventually.of_forall fun ω θ _ => ?_
    dsimp [F, F']
    have hlin : HasDerivAt (fun t : ℝ => t * S ω) (S ω) θ := by
      simpa only [one_mul] using (hasDerivAt_id' θ).mul_const (S ω)
    have hexp := hlin.exp
    simpa only [mul_comm (Real.exp (θ * S ω)) (S ω)] using hexp
  have hint_deriv : HasDerivAt (fun θ => ∫ ω, F θ ω ∂μ) (∫ ω, F' θ₀ ω ∂μ) θ₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := F) (F' := F') (s := Metric.ball θ₀ 1) (bound := fun _ => B)
      (Metric.ball_mem_nhds θ₀ zero_lt_one)
      (Eventually.of_forall hF_meas)
      (hF_int θ₀)
      hF'_meas
      hbound_ae
      (integrable_const B)
      hderiv_pt).2
  have hZ_pos : 0 < ∫ ω, F θ₀ ω ∂μ := by
    let c : ℝ := Real.exp (-(|θ₀| * M))
    have hc_int : ∫ _ω : Ω, c ∂μ = c := by simp
    have hle : c ≤ ∫ ω, F θ₀ ω ∂μ := by
      rw [← hc_int]
      refine integral_mono_ae (integrable_const c) (hF_int θ₀) ?_
      filter_upwards [hS_bound] with ω hω
      dsimp [c, F]
      apply Real.exp_le_exp.mpr
      have habs : |θ₀ * S ω| ≤ |θ₀| * M := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hω (abs_nonneg θ₀)
      linarith [(abs_le.mp habs).1]
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  exact hint_deriv.log hZ_pos.ne'

/-- **First-Derivative Tilted `3, 6`-Cycle Log-Partition Enclosure (Zero Hoeffding `(9/2) D²` Penalty)**:
Along differentiable log-partition interpolations `Λ₃, Λ₆ : ℝ → ℝ` with `Λ₃(0) = Λ₆(0) = 0`,
`Λ₃'(θ) = 3 e₃(θ)`, and `Λ₆'(θ) = 6 e₆(θ)`, if the tilted per-slice expectations agree to within
`|e₃(θ) - e₆(θ)| ≤ ε_wrap` across `θ ∈ [0, 1]`, then `|2 Λ₃(1) - Λ₆(1)| ≤ 6 ε_wrap`, with no
volume-squared Hoeffding quadratic term. -/
theorem tilted_three_six_firstDeriv_wrap_bound
    {Λ₃ Λ₆ e₃ e₆ : ℝ → ℝ} {ε_wrap : ℝ}
    (hΛ₃_0 : Λ₃ 0 = 0) (hΛ₆_0 : Λ₆ 0 = 0)
    (he₃_cont : Continuous e₃) (he₆_cont : Continuous e₆)
    (hΛ₃_deriv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt Λ₃ (3 * e₃ θ) θ)
    (hΛ₆_deriv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt Λ₆ (6 * e₆ θ) θ)
    (hwrap : ∀ θ ∈ Icc (0 : ℝ) 1, |e₃ θ - e₆ θ| ≤ ε_wrap) :
    |2 * Λ₃ 1 - Λ₆ 1| ≤ 6 * ε_wrap := by
  let Dfn : ℝ → ℝ := fun θ => 2 * Λ₃ θ - Λ₆ θ
  let dfn : ℝ → ℝ := fun θ => 6 * (e₃ θ - e₆ θ)
  have hD_0 : Dfn 0 = 0 := by dsimp [Dfn]; linarith [hΛ₃_0, hΛ₆_0]
  have hdf_cont : Continuous dfn :=
    continuous_const.mul (he₃_cont.sub he₆_cont)
  have hD_deriv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt Dfn (dfn θ) θ := by
    intro θ hθ
    have hd := ((hΛ₃_deriv θ hθ).const_mul 2).sub (hΛ₆_deriv θ hθ)
    convert hd using 1
    dsimp [dfn]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hD_deriv
    (hdf_cont.intervalIntegrable 0 1)
  have hK_int : IntervalIntegrable (fun _ : ℝ => 6 * ε_wrap) volume 0 1 :=
    (continuous_const : Continuous fun _ : ℝ => 6 * ε_wrap).intervalIntegrable 0 1
  have hnK_int : IntervalIntegrable (fun _ : ℝ => -(6 * ε_wrap)) volume 0 1 :=
    (continuous_const : Continuous fun _ : ℝ => -(6 * ε_wrap)).intervalIntegrable 0 1
  have hupper : (∫ θ in (0 : ℝ)..1, dfn θ) ≤ ∫ _θ in (0 : ℝ)..1, (6 * ε_wrap) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hdf_cont.intervalIntegrable 0 1) hK_int fun θ hθ => ?_
    dsimp [dfn]
    linarith [(abs_le.mp (hwrap θ hθ)).2]
  have hlower : (∫ _θ in (0 : ℝ)..1, -(6 * ε_wrap)) ≤ ∫ θ in (0 : ℝ)..1, dfn θ := by
    refine intervalIntegral.integral_mono_on zero_le_one
      hnK_int (hdf_cont.intervalIntegrable 0 1) fun θ hθ => ?_
    dsimp [dfn]
    linarith [(abs_le.mp (hwrap θ hθ)).1]
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hupper hlower
  have hdiff : 2 * Λ₃ 1 - Λ₆ 1 = ∫ θ in (0 : ℝ)..1, dfn θ := by
    dsimp [Dfn] at hftc
    linarith [hftc, hD_0]
  rw [hdiff, abs_le]
  exact ⟨hlower, hupper⟩

/-- Cyclic lag distance on `Fin 6` (`0, 1, 2, 3`). -/
def cyclicLag6 (t u : Fin 6) : Fin 4 :=
  let d := (u.val + 6 - t.val) % 6
  if d = 0 then 0
  else if d = 1 ∨ d = 5 then 1
  else if d = 2 ∨ d = 4 then 2
  else 3

/-- **Exact Cyclic `3, 6`-Cycle Extensive-Variance & Lag-1 Covariance Cancellation Identity**:
For any cyclic-lag-symmetric `3 × 3` covariance matrix `C₃` (with diagonal `v₀_3` and off-diagonal
`c₁_3`) and any cyclic-lag-symmetric `6 × 6` covariance matrix `C₆` (with lag values
`v₀_6, c₁_6, c₂_6, c₃_6` at cyclic distances `0, 1, 2, 3`),
`2 ∑_{t,u ∈ Fin 3} C₃ t u - ∑_{t,u ∈ Fin 6} C₆ t u =
  6 (v₀_3 - v₀_6) + 12 (c₁_3 - c₁_6) - 12 c₂_6 - 6 c₃_6`. -/
theorem cyclic_three_six_variance_lagOne_cancellation
    (C₃ : Fin 3 → Fin 3 → ℝ) (C₆ : Fin 6 → Fin 6 → ℝ)
    (v₀_3 c₁_3 v₀_6 c₁_6 c₂_6 c₃_6 : ℝ)
    (hC₃_diag : ∀ t : Fin 3, C₃ t t = v₀_3)
    (hC₃_off : ∀ t u : Fin 3, t ≠ u → C₃ t u = c₁_3)
    (hC₆ : ∀ t u : Fin 6, C₆ t u =
      match cyclicLag6 t u with
      | 0 => v₀_6
      | 1 => c₁_6
      | 2 => c₂_6
      | 3 => c₃_6) :
    2 * (∑ t : Fin 3, ∑ u : Fin 3, C₃ t u) - (∑ t : Fin 6, ∑ u : Fin 6, C₆ t u) =
      6 * (v₀_3 - v₀_6) + 12 * (c₁_3 - c₁_6) - 12 * c₂_6 - 6 * c₃_6 := by
  have hsum3 : (∑ t : Fin 3, ∑ u : Fin 3, C₃ t u) = 3 * v₀_3 + 6 * c₁_3 := by
    simp only [Fin.sum_univ_three]
    rw [hC₃_diag 0, hC₃_diag 1, hC₃_diag 2,
      hC₃_off 0 1 (by decide), hC₃_off 0 2 (by decide),
      hC₃_off 1 0 (by decide), hC₃_off 1 2 (by decide),
      hC₃_off 2 0 (by decide), hC₃_off 2 1 (by decide)]
    ring
  have hsum6 : (∑ t : Fin 6, ∑ u : Fin 6, C₆ t u) =
      6 * v₀_6 + 12 * c₁_6 + 12 * c₂_6 + 6 * c₃_6 := by
    have hrewrite : (∑ t : Fin 6, ∑ u : Fin 6, C₆ t u) =
        ∑ t : Fin 6, ∑ u : Fin 6,
          (match cyclicLag6 t u with
          | 0 => v₀_6
          | 1 => c₁_6
          | 2 => c₂_6
          | 3 => c₃_6) := by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => hC₆ t u
    rw [hrewrite]
    simp only [Fin.sum_univ_six, cyclicLag6, Fin.isValue]
    norm_num
    ring
  rw [hsum3, hsum6]
  ring

/-- **Taylor Second-Cumulant Integral Identity (`Λ(1) - Λ(0) - Λ'(0) = ∫_0^1 (1 - θ) Λ''(θ) dθ`)**:
For any twice-differentiable cumulant curve `Λ : ℝ → ℝ` with continuous second derivative `V` on
`ℝ`, `Λ 1 - Λ 0 - Λ' 0 = ∫ θ in (0 : ℝ)..1, (1 - θ) * V θ`. -/
theorem cumulant_secondDeriv_taylor_remainder
    {Λ Λ' V : ℝ → ℝ}
    (hV_cont : Continuous V)
    (hΛ_deriv : ∀ θ : ℝ, HasDerivAt Λ (Λ' θ) θ)
    (hΛ'_deriv : ∀ θ : ℝ, HasDerivAt Λ' (V θ) θ) :
    Λ 1 - Λ 0 - Λ' 0 = ∫ θ in (0 : ℝ)..1, (1 - θ) * V θ := by
  let Φ : ℝ → ℝ := fun θ => Λ θ + (1 - θ) * Λ' θ
  have hΦ_deriv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt Φ ((1 - θ) * V θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) θ := by
      simpa using (hasDerivAt_id' θ).const_sub (1 : ℝ)
    have hprod := h1.mul (hΛ'_deriv θ)
    have hsum := (hΛ_deriv θ).add hprod
    convert hsum using 1
    ring
  have hint_cont : Continuous (fun θ : ℝ => (1 - θ) * V θ) :=
    (continuous_const.sub continuous_id).mul hV_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv
    (hint_cont.intervalIntegrable 0 1)
  dsimp [Φ] at hftc
  linarith [hftc]

/-- Exact integral `(∫_0^1 (1 - θ) dθ) = 1 / 2`. -/
private theorem integral_one_sub_unit : (∫ θ in (0 : ℝ)..1, (1 - θ)) = 1 / 2 := by
  let G : ℝ → ℝ := fun θ => θ - θ ^ 2 / 2
  have hG_deriv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt G (1 - θ) θ := by
    intro θ _
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2 / 2) θ θ := by
      convert ((hasDerivAt_pow 2 θ).div_const 2) using 1
      ring
    exact (hasDerivAt_id' θ).sub hpow
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
  rw [hftc]
  dsimp [G]
  norm_num

/-- **Cancelled-Second-Cumulant `3, 6`-Cycle Tilted Log-Partition Enclosure (`O(|Λ_sp|)` Linear-in-Volume)**:
Along twice-differentiable `3`-cycle and `6`-cycle cumulant curves `Λ₃, Λ₆` with `Λ₃(0) = Λ₆(0) = 0`,
`Λ₃'(0) = 3 m₃`, `Λ₆'(0) = 6 m₆`, and cyclic tilted second derivatives
`Λ₃''(θ) = 3 v₀_3(θ) + 6 c₁_3(θ)`,
`Λ₆''(θ) = 6 v₀_6(θ) + 12 c₁_6(θ) + 12 c₂_6(θ) + 6 c₃_6(θ)`,
uniform wrap and temporal-lag bounds `|v₀_3 - v₀_6| ≤ Δv₀`, `|c₁_3 - c₁_6| ≤ Δc₁`,
`|c₂_6| ≤ C₂`, `|c₃_6| ≤ C₃` on `θ ∈ [0, 1]` imply
`|(2 Λ₃(1) - Λ₆(1)) - 6 (m₃ - m₆)| ≤ 3 Δv₀ + 6 Δc₁ + 6 C₂ + 3 C₃`. -/
theorem tilted_three_six_cancelled_secondCumulant_bound
    {Λ₃ Λ₃' V₃ Λ₆ Λ₆' V₆ v₀_3 c₁_3 v₀_6 c₁_6 c₂_6 c₃_6 : ℝ → ℝ}
    {m₃ m₆ Δv₀ Δc₁ C₂ C₃ : ℝ}
    (hΛ₃_0 : Λ₃ 0 = 0) (hΛ₆_0 : Λ₆ 0 = 0)
    (hΛ₃'_0 : Λ₃' 0 = 3 * m₃) (hΛ₆'_0 : Λ₆' 0 = 6 * m₆)
    (hV₃_cont : Continuous V₃) (hV₆_cont : Continuous V₆)
    (hΛ₃_deriv : ∀ θ : ℝ, HasDerivAt Λ₃ (Λ₃' θ) θ)
    (hΛ₃'_deriv : ∀ θ : ℝ, HasDerivAt Λ₃' (V₃ θ) θ)
    (hΛ₆_deriv : ∀ θ : ℝ, HasDerivAt Λ₆ (Λ₆' θ) θ)
    (hΛ₆'_deriv : ∀ θ : ℝ, HasDerivAt Λ₆' (V₆ θ) θ)
    (hV₃_eq : ∀ θ ∈ Icc (0 : ℝ) 1, V₃ θ = 3 * v₀_3 θ + 6 * c₁_3 θ)
    (hV₆_eq : ∀ θ ∈ Icc (0 : ℝ) 1, V₆ θ = 6 * v₀_6 θ + 12 * c₁_6 θ + 12 * c₂_6 θ + 6 * c₃_6 θ)
    (hΔv₀ : ∀ θ ∈ Icc (0 : ℝ) 1, |v₀_3 θ - v₀_6 θ| ≤ Δv₀)
    (hΔc₁ : ∀ θ ∈ Icc (0 : ℝ) 1, |c₁_3 θ - c₁_6 θ| ≤ Δc₁)
    (hC₂ : ∀ θ ∈ Icc (0 : ℝ) 1, |c₂_6 θ| ≤ C₂)
    (hC₃ : ∀ θ ∈ Icc (0 : ℝ) 1, |c₃_6 θ| ≤ C₃) :
    |(2 * Λ₃ 1 - Λ₆ 1) - 6 * (m₃ - m₆)| ≤ 3 * Δv₀ + 6 * Δc₁ + 6 * C₂ + 3 * C₃ := by
  have ht3 := cumulant_secondDeriv_taylor_remainder hV₃_cont hΛ₃_deriv hΛ₃'_deriv
  have ht6 := cumulant_secondDeriv_taylor_remainder hV₆_cont hΛ₆_deriv hΛ₆'_deriv
  let W : ℝ → ℝ := fun θ => (1 - θ) * (2 * V₃ θ - V₆ θ)
  let B : ℝ := 6 * Δv₀ + 12 * Δc₁ + 12 * C₂ + 6 * C₃
  have hW_cont : Continuous W :=
    (continuous_const.sub continuous_id).mul ((continuous_const.mul hV₃_cont).sub hV₆_cont)
  have hdiff_int :
      (2 * Λ₃ 1 - Λ₆ 1) - 6 * (m₃ - m₆) = ∫ θ in (0 : ℝ)..1, W θ := by
    have hint3 : IntervalIntegrable (fun θ => (1 - θ) * V₃ θ) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul hV₃_cont).intervalIntegrable 0 1
    have hint6 : IntervalIntegrable (fun θ => (1 - θ) * V₆ θ) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul hV₆_cont).intervalIntegrable 0 1
    have hlin : (∫ θ in (0 : ℝ)..1, W θ) =
        2 * (∫ θ in (0 : ℝ)..1, (1 - θ) * V₃ θ) - (∫ θ in (0 : ℝ)..1, (1 - θ) * V₆ θ) := by
      have hcongr : W = fun θ => 2 * ((1 - θ) * V₃ θ) - (1 - θ) * V₆ θ := by
        funext θ; dsimp [W]; ring
      rw [hcongr, intervalIntegral.integral_sub (hint3.const_mul 2) hint6,
        intervalIntegral.integral_const_mul]
    linarith [ht3, ht6, hΛ₃_0, hΛ₆_0, hΛ₃'_0, hΛ₆'_0, hlin]
  have hB_hi : IntervalIntegrable (fun θ : ℝ => (1 - θ) * B) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hB_lo : IntervalIntegrable (fun θ : ℝ => -((1 - θ) * B)) volume 0 1 :=
    (((continuous_const.sub continuous_id).mul continuous_const).neg).intervalIntegrable 0 1
  have hpt : ∀ θ ∈ Icc (0 : ℝ) 1, |2 * V₃ θ - V₆ θ| ≤ B := by
    intro θ hθ
    rw [hV₃_eq θ hθ, hV₆_eq θ hθ]
    have halg :
        2 * (3 * v₀_3 θ + 6 * c₁_3 θ) - (6 * v₀_6 θ + 12 * c₁_6 θ + 12 * c₂_6 θ + 6 * c₃_6 θ) =
          6 * (v₀_3 θ - v₀_6 θ) + 12 * (c₁_3 θ - c₁_6 θ) - 12 * c₂_6 θ - 6 * c₃_6 θ := by ring
    rw [halg, abs_le]
    have hv := abs_le.mp (hΔv₀ θ hθ)
    have hc1 := abs_le.mp (hΔc₁ θ hθ)
    have hc2 := abs_le.mp (hC₂ θ hθ)
    have hc3 := abs_le.mp (hC₃ θ hθ)
    dsimp [B]
    exact ⟨by linarith, by linarith⟩
  have hupper : (∫ θ in (0 : ℝ)..1, W θ) ≤ ∫ θ in (0 : ℝ)..1, (1 - θ) * B := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hW_cont.intervalIntegrable 0 1) hB_hi fun θ hθ => ?_
    dsimp [W]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hpt θ hθ)).2 (by linarith [hθ.2])
  have hlower : (∫ θ in (0 : ℝ)..1, -((1 - θ) * B)) ≤ ∫ θ in (0 : ℝ)..1, W θ := by
    refine intervalIntegral.integral_mono_on zero_le_one
      hB_lo (hW_cont.intervalIntegrable 0 1) fun θ hθ => ?_
    dsimp [W]
    have h1 : -B ≤ 2 * V₃ θ - V₆ θ := (abs_le.mp (hpt θ hθ)).1
    have hmul := mul_le_mul_of_nonneg_left h1 (by linarith [hθ.2] : 0 ≤ 1 - θ)
    linarith [hmul]
  have heval_hi : (∫ θ in (0 : ℝ)..1, (1 - θ) * B) = B / 2 := by
    have hmul : (fun θ : ℝ => (1 - θ) * B) = fun θ => B * (1 - θ) := by funext θ; ring
    rw [hmul, intervalIntegral.integral_const_mul, integral_one_sub_unit]
    ring
  have heval_lo : (∫ θ in (0 : ℝ)..1, -((1 - θ) * B)) = -(B / 2) := by
    rw [intervalIntegral.integral_neg, heval_hi]
  rw [hdiff_int, abs_le]
  rw [heval_hi] at hupper
  rw [heval_lo] at hlower
  dsimp [B] at hupper hlower
  exact ⟨by linarith, by linarith⟩

/-- **End-to-End Coarse-to-Fine Renormalized Matched-Box Terminal-Gate Transfer**:
Combining `matchedBox_logRatio_renormalized_reduction` with any coarse reference bound
`2 log Z(L₃, β_eff) - log Z(L₆, β_eff) ≤ R₀` (such as `R₀ ≤ 2 w + clip` on `(3, 4³)` vs `(6, 4³)`
at `β_eff ∈ [1.04, 1.10]`) and a cancelled-cumulant tilt bound `2 Λ₃ - Λ₆ ≤ E_tilt` closes the
`WilsonFourWindow.Node` partition-ratio inequality
`2 log Z(b L₃, β) - log Z(b L₆, β) ≤ log(1.004975²) - δ` at fine scale `b`. -/
theorem renormalized_matchedBox_terminalGate_closure
    (N b : ℕ) (L₃ L₆ : Fin 4 → ℕ)
    [NeZero b] [∀ μ, NeZero (L₃ μ)] [∀ μ, NeZero (L₆ μ)]
    (β β_eff c_site R₀ E_tilt δ : ℝ)
    (hvol : 2 * (Fintype.card (Site4D L₃) : ℝ) = (Fintype.card (Site4D L₆) : ℝ))
    (hcoarse : 2 * Real.log (partitionFunction N L₃ β_eff) -
      Real.log (partitionFunction N L₆ β_eff) ≤ R₀)
    (htilt :
      let c₃ := c_site * (Fintype.card (Site4D L₃) : ℝ)
      let c₆ := c_site * (Fintype.card (Site4D L₆) : ℝ)
      2 * Real.log (∫ V, Real.exp (renormalizedBlockSpinExcess N b L₃ β β_eff c₃ V)
            ∂(wilsonMeasure N L₃ β_eff)) -
        Real.log (∫ V, Real.exp (renormalizedBlockSpinExcess N b L₆ β β_eff c₆ V)
            ∂(wilsonMeasure N L₆ β_eff)) ≤ E_tilt)
    (hbudget : R₀ + E_tilt + δ ≤ Real.log (1.004975 ^ 2)) :
    2 * Real.log (partitionFunction N (straightBlockFineDim b L₃) β) -
      Real.log (partitionFunction N (straightBlockFineDim b L₆) β) ≤
      Real.log (1.004975 ^ 2) - δ := by
  have hred := matchedBox_logRatio_renormalized_reduction N b L₃ L₆ β β_eff c_site hvol
  dsimp only at hred htilt
  linarith [hred, hcoarse, htilt, hbudget]

end CancelledCumulantTwoCutBridge

/-! ## Section 3: Native 4D `SU(2)` Single-Link Action Sensitivity & `SwitchedCollar` Oscillation Pinch -/

section SwitchedCollarOscillationPinch

@[simp]
theorem shiftSite_unshiftSite' {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) :
    shiftSite (unshiftSite x μ) μ = x := by
  funext ν
  by_cases h : ν = μ
  · subst h
    simp [shiftSite, unshiftSite]
  · simp [shiftSite, unshiftSite, h]

@[simp]
theorem unshiftSite_shiftSite' {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) :
    unshiftSite (shiftSite x μ) μ = x := by
  funext ν
  by_cases h : ν = μ
  · subst h
    simp [shiftSite, unshiftSite]
  · simp [shiftSite, unshiftSite, h]

private theorem shiftSite_ne_self_of_two_le {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4)
    (hL : 2 ≤ L μ) : shiftSite x μ ≠ x := by
  intro h
  have hc := congrFun h μ
  simp only [shiftSite, Function.update_self] at hc
  have h1 : (1 : ZMod (L μ)) = 0 := by
    have := congrArg (fun z => z - x μ) hc
    simpa using this
  have : Fact (1 < L μ) := ⟨by omega⟩
  exact one_ne_zero h1

private theorem unshiftSite_ne_self_of_two_le {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4)
    (hL : 2 ≤ L μ) : unshiftSite x μ ≠ x := by
  intro h
  have hs := congrArg (fun y => shiftSite y μ) h
  rw [shiftSite_unshiftSite'] at hs
  exact shiftSite_ne_self_of_two_le x μ hL hs.symm

/-- Trace of `su2Rot a (2 * r) ∈ SUN 2` has real part `2 cos r`. -/
theorem su2Rot_double_trace_re (a : Fin 3) (r : ℝ) :
    ((su2Rot a (2 * r)).1.trace.re) = 2 * Real.cos r := by
  have hhalf : (2 * r) / 2 = r := by ring
  rw [su2Rot_matrix_eq, hhalf]
  have hgen_tr : (su2Gen a).trace = 0 := by
    fin_cases a <;> (simp [su2Gen, quatMatrix2, Matrix.trace, Fin.sum_univ_two]; try ring)
  have hone_tr : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
    simp [Matrix.trace]
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hgen_tr, hone_tr]
  simp [-Complex.ofReal_cos]
  ring

/-- Native 4D `SU(2)` configuration setting link `e₀` to `su2Rot a (2 * r)` and all other links
to `1 : SUN 2`. -/
noncomputable def singleLinkRotConfig {L : Fin 4 → ℕ} (e₀ : Link4D L) (a : Fin 3) (r : ℝ) :
    GaugeConfig 2 L :=
  Function.update (1 : GaugeConfig 2 L) e₀ (su2Rot a (2 * r))

/-- Explicit enumeration of the `3 × 2 = 6` positively oriented plaquettes incident to a fixed
link `e₀ = (x₀, μ₀)` on any 4D torus. -/
def incidentPlaquetteOf {L : Fin 4 → ℕ} (e₀ : Link4D L)
    (q : {κ : Fin 4 // κ ≠ e₀.2} × Bool) : Plaquette4D L :=
  if hlt : e₀.2 < q.1.1 then
    ⟨(if q.2 then unshiftSite e₀.1 q.1.1 else e₀.1, e₀.2, q.1.1), hlt⟩
  else
    ⟨(if q.2 then unshiftSite e₀.1 q.1.1 else e₀.1, q.1.1, e₀.2),
      lt_of_le_of_ne (not_lt.mp hlt) q.1.2⟩

private theorem incidentPlaquetteOf_injective {L : Fin 4 → ℕ}
    (hL : ∀ μ, 2 ≤ L μ) (e₀ : Link4D L) :
    Function.Injective (incidentPlaquetteOf e₀) := by
  intro ⟨⟨κ₁, hκ₁⟩, b₁⟩ ⟨⟨κ₂, hκ₂⟩, b₂⟩ heq
  have hκ_eq : κ₁ = κ₂ := by
    unfold incidentPlaquetteOf at heq
    by_cases h1 : e₀.2 < κ₁ <;> by_cases h2 : e₀.2 < κ₂
    · simp only [dite_eq_left h1, dite_eq_left h2, Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact heq.2.2
    · simp only [dite_eq_left h1, dite_eq_right h2, Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact (hκ₁ heq.2.2).elim
    · simp only [dite_eq_right h1, dite_eq_left h2, Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact (hκ₁ heq.2.1).elim
    · simp only [dite_eq_right h1, dite_eq_right h2, Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact heq.2.1
  subst hκ_eq
  have hb_eq : b₁ = b₂ := by
    unfold incidentPlaquetteOf at heq
    by_cases h1 : e₀.2 < κ₁
    · simp only [dite_eq_left h1, Subtype.mk.injEq, Prod.mk.injEq] at heq
      cases b₁ <;> cases b₂
      · rfl
      · exfalso; exact unshiftSite_ne_self_of_two_le e₀.1 κ₁ (hL κ₁) heq.1.symm
      · exfalso; exact unshiftSite_ne_self_of_two_le e₀.1 κ₁ (hL κ₁) heq.1
      · rfl
    · simp only [dite_eq_right h1, Subtype.mk.injEq, Prod.mk.injEq] at heq
      cases b₁ <;> cases b₂
      · rfl
      · exfalso; exact unshiftSite_ne_self_of_two_le e₀.1 κ₁ (hL κ₁) heq.1.symm
      · exfalso; exact unshiftSite_ne_self_of_two_le e₀.1 κ₁ (hL κ₁) heq.1
      · rfl
  subst hb_eq
  rfl

private theorem card_incidentIdx (μ₀ : Fin 4) :
    Fintype.card ({κ : Fin 4 // κ ≠ μ₀} × Bool) = 6 := by
  fin_cases μ₀ <;> decide

private theorem plaquetteHolonomy_singleLinkRotConfig_of_mem {L : Fin 4 → ℕ}
    (hL : ∀ μ, 2 ≤ L μ) (e₀ : Link4D L) (a : Fin 3) (r : ℝ)
    (q : {κ : Fin 4 // κ ≠ e₀.2} × Bool) :
    ((plaquetteHolonomy (singleLinkRotConfig e₀ a r) (incidentPlaquetteOf e₀ q)).1.trace.re) =
      2 * Real.cos r := by
  rcases e₀ with ⟨x₀, μ₀⟩
  rcases q with ⟨⟨κ, hκ⟩, b⟩
  by_cases hlt : μ₀ < κ
  · cases b
    · have hp : incidentPlaquetteOf (x₀, μ₀) (⟨κ, hκ⟩, false) = ⟨(x₀, μ₀, κ), hlt⟩ := by
        simp [incidentPlaquetteOf, hlt]
      rw [hp]
      unfold plaquetteHolonomy singleLinkRotConfig
      dsimp only
      have he2 : (shiftSite x₀ μ₀, κ) ≠ (x₀, μ₀) := fun h => hκ (Prod.mk.inj h).2
      have he3 : (shiftSite x₀ κ, μ₀) ≠ (x₀, μ₀) :=
        fun h => shiftSite_ne_self_of_two_le x₀ κ (hL κ) (Prod.mk.inj h).1
      have he4 : (x₀, κ) ≠ (x₀, μ₀) := fun h => hκ (Prod.mk.inj h).2
      simp only [Function.update_self, Function.update_of_ne he2,
        Function.update_of_ne he3, Function.update_of_ne he4, Pi.one_apply, inv_one, mul_one]
      exact su2Rot_double_trace_re a r
    · have hp : incidentPlaquetteOf (x₀, μ₀) (⟨κ, hκ⟩, true) =
          ⟨(unshiftSite x₀ κ, μ₀, κ), hlt⟩ := by
        simp [incidentPlaquetteOf, hlt]
      rw [hp]
      unfold plaquetteHolonomy singleLinkRotConfig
      dsimp only
      have he1 : (unshiftSite x₀ κ, μ₀) ≠ (x₀, μ₀) :=
        fun h => unshiftSite_ne_self_of_two_le x₀ κ (hL κ) (Prod.mk.inj h).1
      have he2 : (shiftSite (unshiftSite x₀ κ) μ₀, κ) ≠ (x₀, μ₀) :=
        fun h => hκ (Prod.mk.inj h).2
      have he4 : (unshiftSite x₀ κ, κ) ≠ (x₀, μ₀) :=
        fun h => hκ (Prod.mk.inj h).2
      simp only [shiftSite_unshiftSite', Function.update_self,
        Function.update_of_ne he1, Function.update_of_ne he2, Function.update_of_ne he4,
        Pi.one_apply, one_mul, inv_one, mul_one, su2Rot_inv]
      have hneg : -(2 * r) = 2 * (-r) := by ring
      rw [hneg, su2Rot_double_trace_re, Real.cos_neg]
  · have hlt' : κ < μ₀ := lt_of_le_of_ne (not_lt.mp hlt) hκ
    cases b
    · have hp : incidentPlaquetteOf (x₀, μ₀) (⟨κ, hκ⟩, false) = ⟨(x₀, κ, μ₀), hlt'⟩ := by
        simp [incidentPlaquetteOf, hlt]
      rw [hp]
      unfold plaquetteHolonomy singleLinkRotConfig
      dsimp only
      have he1 : (x₀, κ) ≠ (x₀, μ₀) := fun h => hκ (Prod.mk.inj h).2
      have he2 : (shiftSite x₀ κ, μ₀) ≠ (x₀, μ₀) :=
        fun h => shiftSite_ne_self_of_two_le x₀ κ (hL κ) (Prod.mk.inj h).1
      have he3 : (shiftSite x₀ μ₀, κ) ≠ (x₀, μ₀) := fun h => hκ (Prod.mk.inj h).2
      simp only [Function.update_self, Function.update_of_ne he1,
        Function.update_of_ne he2, Function.update_of_ne he3, Pi.one_apply,
        one_mul, inv_one, su2Rot_inv]
      have hneg : -(2 * r) = 2 * (-r) := by ring
      rw [hneg, su2Rot_double_trace_re, Real.cos_neg]
    · have hp : incidentPlaquetteOf (x₀, μ₀) (⟨κ, hκ⟩, true) =
          ⟨(unshiftSite x₀ κ, κ, μ₀), hlt'⟩ := by
        simp [incidentPlaquetteOf, hlt]
      rw [hp]
      unfold plaquetteHolonomy singleLinkRotConfig
      dsimp only
      have he1 : (unshiftSite x₀ κ, κ) ≠ (x₀, μ₀) := fun h => hκ (Prod.mk.inj h).2
      have he3 : (shiftSite (unshiftSite x₀ κ) μ₀, κ) ≠ (x₀, μ₀) :=
        fun h => hκ (Prod.mk.inj h).2
      have he4 : (unshiftSite x₀ κ, μ₀) ≠ (x₀, μ₀) :=
        fun h => unshiftSite_ne_self_of_two_le x₀ κ (hL κ) (Prod.mk.inj h).1
      simp only [shiftSite_unshiftSite', Function.update_self,
        Function.update_of_ne he1, Function.update_of_ne he3, Function.update_of_ne he4,
        Pi.one_apply, one_mul, inv_one, mul_one]
      exact su2Rot_double_trace_re a r

private theorem plaquetteHolonomy_singleLinkRotConfig_of_not_mem {L : Fin 4 → ℕ}
    (e₀ : Link4D L) (a : Fin 3) (r : ℝ) (p : Plaquette4D L)
    (hp : p ∉ Finset.univ.image (incidentPlaquetteOf e₀)) :
    plaquetteHolonomy (singleLinkRotConfig e₀ a r) p = 1 := by
  rcases e₀ with ⟨x₀, μ₀⟩
  rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
  have hnot : ∀ q : {κ : Fin 4 // κ ≠ μ₀} × Bool,
      incidentPlaquetteOf (x₀, μ₀) q ≠ ⟨(x, μ, ν), hμν⟩ := by
    intro q hq
    exact hp (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩)
  have he1 : (x, μ) ≠ (x₀, μ₀) := by
    rintro h
    rcases Prod.mk.inj h with ⟨hx, hμ⟩
    subst hx; subst hμ
    exact hnot (⟨ν, ne_of_gt hμν⟩, false) (by simp [incidentPlaquetteOf, hμν])
  have he2 : (shiftSite x μ, ν) ≠ (x₀, μ₀) := by
    rintro h
    rcases Prod.mk.inj h with ⟨hx, hν⟩
    subst hν
    have hx' : x = unshiftSite x₀ μ := by
      rw [← hx, unshiftSite_shiftSite']
    subst hx'
    have hnotlt : ¬ν < μ := not_lt.mpr (le_of_lt hμν)
    exact hnot (⟨μ, ne_of_lt hμν⟩, true) (by simp [incidentPlaquetteOf, hnotlt])
  have he3 : (shiftSite x ν, μ) ≠ (x₀, μ₀) := by
    rintro h
    rcases Prod.mk.inj h with ⟨hx, hμ⟩
    subst hμ
    have hx' : x = unshiftSite x₀ ν := by
      rw [← hx, unshiftSite_shiftSite']
    subst hx'
    exact hnot (⟨ν, ne_of_gt hμν⟩, true) (by simp [incidentPlaquetteOf, hμν])
  have he4 : (x, ν) ≠ (x₀, μ₀) := by
    rintro h
    rcases Prod.mk.inj h with ⟨hx, hν⟩
    subst hx; subst hν
    have hnotlt : ¬ν < μ := not_lt.mpr (le_of_lt hμν)
    exact hnot (⟨μ, ne_of_lt hμν⟩, false) (by simp [incidentPlaquetteOf, hnotlt])
  unfold plaquetteHolonomy singleLinkRotConfig
  simp only [Function.update_of_ne he1, Function.update_of_ne he2,
    Function.update_of_ne he3, Function.update_of_ne he4]
  change (1 : SUN 2) * 1 * 1⁻¹ * 1⁻¹ = 1
  group

/-- The vacuum configuration `1 : GaugeConfig 2 L` has identically zero Wilson action. -/
theorem wilsonAction_one_su2 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) :
    wilsonAction β (1 : GaugeConfig 2 L) = 0 := by
  unfold wilsonAction
  have htr : ((1 : SUN 2).1.trace.re) = 2 := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re = 2
    simp [Matrix.trace]
  have hplaq : ∀ p : Plaquette4D L, plaquetteHolonomy (1 : GaugeConfig 2 L) p = 1 := by
    intro p
    unfold plaquetteHolonomy
    change (1 : SUN 2) * 1 * 1⁻¹ * 1⁻¹ = 1
    group
  have hsum : (∑ p : Plaquette4D L,
      (1 - ((plaquetteHolonomy (1 : GaugeConfig 2 L) p).1.trace.re) / ((2 : ℕ) : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [hplaq p, htr]
    norm_num
  rw [hsum, mul_zero]

/-- **Exact Native 4D `SU(2)` Single-Link Action & Plaquette-Cutoff Theorem**:
On any 4D periodic torus `L` with `∀ μ, 2 ≤ L μ`, setting a single link `e₀` to `su2Rot a (2 * r)`
and all other links to `1`:
1. keeps every plaquette half-trace `(1/2) Re Tr(U_p) ≥ min (cos r) 1 = cos r`, so both `1` and
   `singleLinkRotConfig e₀ a r` lie inside the hard-cutoff admissible domain
   `{U | ∀ p, cos r ≤ (1/2) Re Tr(U_p)}`; and
2. evaluates `wilsonAction β (singleLinkRotConfig e₀ a r) = 6 * β * (1 - cos r)` (in particular
   `12 * β` at the center flip `r = π`). -/
theorem wilsonAction_singleLinkRotConfig {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (e₀ : Link4D L) (a : Fin 3) (r : ℝ) :
    (∀ p : Plaquette4D L,
      Real.cos r ≤ ((plaquetteHolonomy (singleLinkRotConfig e₀ a r) p).1.trace.re) / 2) ∧
    wilsonAction β (singleLinkRotConfig e₀ a r) = 6 * β * (1 - Real.cos r) := by
  let S : Finset (Plaquette4D L) := Finset.univ.image (incidentPlaquetteOf e₀)
  have htr_one : ((1 : SUN 2).1.trace.re) = 2 := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re = 2
    simp [Matrix.trace]
  constructor
  · intro p
    by_cases hp : p ∈ S
    · rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩
      rw [plaquetteHolonomy_singleLinkRotConfig_of_mem hL e₀ a r q]
      linarith
    · rw [plaquetteHolonomy_singleLinkRotConfig_of_not_mem e₀ a r p hp, htr_one]
      linarith [Real.cos_le_one r]
  · unfold wilsonAction
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.sum_image (fun q₁ _ q₂ _ h => incidentPlaquetteOf_injective hL e₀ h)]
      have hconst :
          (∑ q : {κ : Fin 4 // κ ≠ e₀.2} × Bool,
            (1 - ((plaquetteHolonomy (singleLinkRotConfig e₀ a r)
              (incidentPlaquetteOf e₀ q)).1.trace.re) / ((2 : ℕ) : ℝ))) =
          ∑ _q : {κ : Fin 4 // κ ≠ e₀.2} × Bool, (1 - Real.cos r) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [plaquetteHolonomy_singleLinkRotConfig_of_mem hL e₀ a r q]
        ring
      rw [hconst, Finset.sum_const, Finset.card_univ, card_incidentIdx e₀.2, nsmul_eq_mul]
      push_cast
      ring
    · intro p _ hp
      rw [plaquetteHolonomy_singleLinkRotConfig_of_not_mem e₀ a r p hp, htr_one]
      norm_num

/-- **Switched-Collar Exception-Coefficient Girth Lower Bound (`∑_A m_{A, e₀} ≥ 4 ∑_{F ∋ e₀} b_F`)**:
In `switched-collar-test.md`, output links `E` are partitioned into disjoint tiles `{A_t}` (`t : τ`)
with skip-persistence `A_t ⊆ D_{A_t}` (so `F ∩ A_t ≠ ∅ → F ∩ D_{A_t} ≠ ∅`), and each switched
gauge-invariant interaction `F : ι` containing `e₀` has girth `4 ≤ |F|` and oscillation bound
`0 ≤ b F`. Then the total flag-exception charge at source link `e₀`,
`∑_t |A_t| ∑_{F : F ∩ D_{A_t} ≠ ∅ ∧ e₀ ∈ F ∪ D_{A_t}} b F`, is at least
`4 * ∑_{F : e₀ ∈ supp F} b F`. -/
theorem switchedCollar_exception_sum_ge_four_mul_linkBudget
    {E τ ι : Type*} [DecidableEq E] [Fintype τ] [Fintype ι]
    (tile : τ → Finset E) (dep : τ → Finset E)
    (supp : ι → Finset E) (b : ι → ℝ) (e₀ : E)
    (hcover : ∀ e : E, ∃ t : τ, e ∈ tile t)
    (hdisj : Pairwise fun t₁ t₂ : τ => Disjoint (tile t₁) (tile t₂))
    (hpersist : ∀ t : τ, tile t ⊆ dep t)
    (hb_nonneg : ∀ F : ι, 0 ≤ b F)
    (hgirth : ∀ F : ι, e₀ ∈ supp F → 4 ≤ (supp F).card) :
    4 * (∑ F ∈ Finset.univ.filter (fun F : ι => e₀ ∈ supp F), b F) ≤
      ∑ t : τ, ((tile t).card : ℝ) *
        (∑ F ∈ Finset.univ.filter
          (fun F : ι => (supp F ∩ dep t).Nonempty ∧ e₀ ∈ supp F ∪ dep t), b F) := by
  -- Step 1: restrict inner sum on RHS to `{F | e₀ ∈ supp F ∧ (supp F ∩ tile t).Nonempty}`
  have hsub : ∀ t : τ,
      (∑ F ∈ Finset.univ.filter (fun F : ι => e₀ ∈ supp F ∧ (supp F ∩ tile t).Nonempty), b F) ≤
        ∑ F ∈ Finset.univ.filter
          (fun F : ι => (supp F ∩ dep t).Nonempty ∧ e₀ ∈ supp F ∪ dep t), b F := by
    intro t
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun F _ _ => hb_nonneg F)
    intro F hF
    rw [Finset.mem_filter] at hF ⊢
    rcases hF.2 with ⟨he₀, ⟨x, hx⟩⟩
    rw [Finset.mem_inter] at hx
    exact ⟨Finset.mem_univ F,
      ⟨⟨x, Finset.mem_inter.mpr ⟨hx.1, hpersist t hx.2⟩⟩,
       Finset.mem_union_left _ he₀⟩⟩
  have hrhs_ge :
      (∑ t : τ, ((tile t).card : ℝ) *
        (∑ F ∈ Finset.univ.filter (fun F : ι => e₀ ∈ supp F ∧ (supp F ∩ tile t).Nonempty), b F)) ≤
      ∑ t : τ, ((tile t).card : ℝ) *
        (∑ F ∈ Finset.univ.filter
          (fun F : ι => (supp F ∩ dep t).Nonempty ∧ e₀ ∈ supp F ∪ dep t), b F) := by
    refine Finset.sum_le_sum fun t _ => ?_
    exact mul_le_mul_of_nonneg_left (hsub t) (Nat.cast_nonneg _)
  -- Step 2: swap order of summation and use disjoint cover `∑_{t : F ∩ tile t ≠ ∅} |tile t| ≥ |F| ≥ 4`
  have hswap :
      (∑ t : τ, ((tile t).card : ℝ) *
        (∑ F ∈ Finset.univ.filter (fun F : ι => e₀ ∈ supp F ∧ (supp F ∩ tile t).Nonempty), b F)) =
      ∑ F ∈ Finset.univ.filter (fun F : ι => e₀ ∈ supp F),
        b F * (∑ t ∈ Finset.univ.filter (fun t : τ => (supp F ∩ tile t).Nonempty),
          ((tile t).card : ℝ)) := by
    calc
      (∑ t : τ, ((tile t).card : ℝ) *
          (∑ F ∈ Finset.univ.filter (fun F : ι => e₀ ∈ supp F ∧ (supp F ∩ tile t).Nonempty), b F))
        = ∑ t : τ, ∑ F : ι,
            if (e₀ ∈ supp F ∧ (supp F ∩ tile t).Nonempty) then ((tile t).card : ℝ) * b F else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ F : ι, ∑ t : τ,
            if (e₀ ∈ supp F ∧ (supp F ∩ tile t).Nonempty) then ((tile t).card : ℝ) * b F else 0 :=
          Finset.sum_comm
      _ = ∑ F ∈ Finset.univ.filter (fun F : ι => e₀ ∈ supp F),
            b F * (∑ t ∈ Finset.univ.filter (fun t : τ => (supp F ∩ tile t).Nonempty),
              ((tile t).card : ℝ)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun F _ => ?_
          by_cases he₀ : e₀ ∈ supp F
          · simp only [he₀, true_and, ite_true, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun t _ => ?_
            split_ifs <;> ring
          · simp [he₀]
  rw [Finset.mul_sum]
  refine le_trans ?_ hrhs_ge
  rw [hswap]
  refine Finset.sum_le_sum fun F hF => ?_
  have he₀ : e₀ ∈ supp F := (Finset.mem_filter.mp hF).2
  have hcard_nat :
      4 ≤ ∑ t ∈ Finset.univ.filter (fun t : τ => (supp F ∩ tile t).Nonempty), (tile t).card := by
    let T_F := Finset.univ.filter (fun t : τ => (supp F ∩ tile t).Nonempty)
    have hF_sub : supp F ⊆ T_F.biUnion tile := by
      intro x hx
      rcases hcover x with ⟨t, hxt⟩
      refine Finset.mem_biUnion.mpr ⟨t, ?_, hxt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, ⟨x, Finset.mem_inter.mpr ⟨hx, hxt⟩⟩⟩
    have hbi : (T_F.biUnion tile).card = ∑ t ∈ T_F, (tile t).card :=
      Finset.card_biUnion fun t₁ _ t₂ _ hne => hdisj hne
    exact le_trans (hgirth F he₀) (hbi ▸ Finset.card_le_card hF_sub)
  have hcard_real :
      (4 : ℝ) ≤ ∑ t ∈ Finset.univ.filter (fun t : τ => (supp F ∩ tile t).Nonempty),
        ((tile t).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hmul := mul_le_mul_of_nonneg_left hcard_real (hb_nonneg F)
  linarith [hmul]

/-- **Switched-Collar Oscillation Conservation & Retention Pinch Theorem on Native 4D `SU(2)` Wilson**:
On any 4D periodic torus `L` (`∀ μ, 2 ≤ L μ`), suppose the native `SU(2)` Wilson action decomposes
on `{U | ∀ p, cos r ≤ (1/2) Re Tr(U_p)}` (`0 ≤ r ≤ π`) as `wilsonAction β U = S_ret U + ∑ F, ψ F U`
with `|ψ F U - ψ F U'| ≤ b F` (`ψ F U = ψ F U'` when `U = U'` on `supp F`) and passes
`switched-collar-test` Eq. (2) (`q < 1`) at link `e₀`. Then:
1. the total switched oscillation touching `e₀` satisfies `∑_{F ∋ e₀} b F < 1 / 4`; and
2. the retained unmasked action `S_ret` must absorb at least
   `6 * β * (1 - cos r) - 1 / 4 < S_ret(singleLinkRotConfig e₀ a r) - S_ret(1)`
   (yielding `> 12 * β - 1 / 4` on unmodified bare Wilson at `r = π`, i.e. `> 12.23` for `β ≥ 1.04`,
   and forcing per-plaquette retained oscillation `> 2 * β - 1 / 24 > 203 / 100`). -/
theorem switchedCollar_su2_retainedOscillation_lower_bound
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    {τ ι : Type*} [Fintype τ] [Fintype ι]
    (tile : τ → Finset (Link4D L)) (dep : τ → Finset (Link4D L))
    (supp : ι → Finset (Link4D L)) (b : ι → ℝ)
    (l_charge : τ → ℝ) (dist_max : τ → ℝ)
    (S_ret : GaugeConfig 2 L → ℝ) (ψ : ι → GaugeConfig 2 L → ℝ)
    (β θ q r : ℝ) (e₀ : Link4D L) (a : Fin 3)
    (hcover : ∀ e : Link4D L, ∃ t : τ, e ∈ tile t)
    (hdisj : Pairwise fun t₁ t₂ : τ => Disjoint (tile t₁) (tile t₂))
    (hpersist : ∀ t : τ, tile t ⊆ dep t)
    (hb_nonneg : ∀ F : ι, 0 ≤ b F)
    (hgirth : ∀ F : ι, e₀ ∈ supp F → 4 ≤ (supp F).card)
    (hl_nonneg : ∀ t : τ, 0 ≤ l_charge t)
    (hθ_nonneg : 0 ≤ θ)
    (hd_nonneg : ∀ t : τ, 0 ≤ dist_max t)
    (hsplit : ∀ U : GaugeConfig 2 L,
      (∀ p : Plaquette4D L, Real.cos r ≤ ((plaquetteHolonomy U p).1.trace.re) / 2) →
      wilsonAction β U = S_ret U + ∑ F : ι, ψ F U)
    (hψ_local : ∀ (F : ι) (U₁ U₂ : GaugeConfig 2 L),
      (∀ e ∈ supp F, U₁ e = U₂ e) → ψ F U₁ = ψ F U₂)
    (hψ_osc : ∀ (F : ι) (U₁ U₂ : GaugeConfig 2 L),
      (∀ p : Plaquette4D L, Real.cos r ≤ ((plaquetteHolonomy U₁ p).1.trace.re) / 2) →
      (∀ p : Plaquette4D L, Real.cos r ≤ ((plaquetteHolonomy U₂ p).1.trace.re) / 2) →
      |ψ F U₁ - ψ F U₂| ≤ b F)
    (hq_lt_one :
      (∑ t : τ,
        (l_charge t + ((tile t).card : ℝ) *
          (∑ F ∈ Finset.univ.filter
            (fun F : ι => (supp F ∩ dep t).Nonempty ∧ e₀ ∈ supp F ∪ dep t), b F)) *
        Real.exp (θ * dist_max t)) ≤ q ∧ q < 1) :
    (∑ F ∈ Finset.univ.filter (fun F : ι => e₀ ∈ supp F), b F) < 1 / 4 ∧
      6 * β * (1 - Real.cos r) - 1 / 4 <
        S_ret (singleLinkRotConfig e₀ a r) - S_ret (1 : GaugeConfig 2 L) := by
  let B₀ : ℝ := ∑ F ∈ Finset.univ.filter (fun F : ι => e₀ ∈ supp F), b F
  let m_t (t : τ) : ℝ := ((tile t).card : ℝ) *
    (∑ F ∈ Finset.univ.filter
      (fun F : ι => (supp F ∩ dep t).Nonempty ∧ e₀ ∈ supp F ∪ dep t), b F)
  have hm_nonneg : ∀ t : τ, 0 ≤ m_t t := fun t =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun F _ => hb_nonneg F)
  have h4B : 4 * B₀ ≤ ∑ t : τ, m_t t :=
    switchedCollar_exception_sum_ge_four_mul_linkBudget tile dep supp b e₀
      hcover hdisj hpersist hb_nonneg hgirth
  have hsum_le_q : (∑ t : τ, m_t t) ≤ q := by
    refine le_trans ?_ hq_lt_one.1
    refine Finset.sum_le_sum fun t _ => ?_
    have hexp : 1 ≤ Real.exp (θ * dist_max t) :=
      Real.one_le_exp (mul_nonneg hθ_nonneg (hd_nonneg t))
    have hlm : m_t t ≤ l_charge t + m_t t := by linarith [hl_nonneg t]
    calc
      m_t t = m_t t * 1 := (mul_one _).symm
      _ ≤ (l_charge t + m_t t) * Real.exp (θ * dist_max t) :=
          mul_le_mul hlm hexp zero_le_one (by linarith [hl_nonneg t, hm_nonneg t])
  have hB_lt : B₀ < 1 / 4 := by linarith [h4B, hsum_le_q, hq_lt_one.2]
  -- Evaluate Wilson action difference between `U₁ := singleLinkRotConfig e₀ a r` and `U₀ := 1`
  let U₁ := singleLinkRotConfig e₀ a r
  let U₀ : GaugeConfig 2 L := 1
  have hU₁ := wilsonAction_singleLinkRotConfig hL β e₀ a r
  have hU₀_adm : ∀ p : Plaquette4D L, Real.cos r ≤ ((plaquetteHolonomy U₀ p).1.trace.re) / 2 := by
    intro p
    have hplaq : plaquetteHolonomy U₀ p = 1 := by
      unfold plaquetteHolonomy U₀
      change (1 : SUN 2) * 1 * 1⁻¹ * 1⁻¹ = 1
      group
    have htr : ((1 : SUN 2).1.trace.re) = 2 := by
      change (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re = 2
      simp [Matrix.trace]
    rw [hplaq, htr]
    linarith [Real.cos_le_one r]
  have hsp1 := hsplit U₁ hU₁.1
  have hsp0 := hsplit U₀ hU₀_adm
  have hact_diff :
      wilsonAction β U₁ - wilsonAction β U₀ = 6 * β * (1 - Real.cos r) := by
    rw [hU₁.2, wilsonAction_one_su2]
    ring
  have hψ_diff_le : (∑ F : ι, (ψ F U₁ - ψ F U₀)) ≤ B₀ := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun F : ι => e₀ ∈ supp F))]
    · refine Finset.sum_le_sum fun F _ => ?_
      exact (le_abs_self _).trans (hψ_osc F U₁ U₀ hU₁.1 hU₀_adm)
    · intro F _ hFnot
      have he₀_not : e₀ ∉ supp F := fun h => hFnot (Finset.mem_filter.mpr ⟨Finset.mem_univ F, h⟩)
      have heq : ψ F U₁ = ψ F U₀ := by
        refine hψ_local F U₁ U₀ fun e he => ?_
        have hne : e ≠ e₀ := fun h => he₀_not (h ▸ he)
        simp [U₁, U₀, singleLinkRotConfig, Function.update_of_ne hne]
      linarith [heq]
  have hsum_sub : (∑ F : ι, ψ F U₁) - (∑ F : ι, ψ F U₀) = ∑ F : ι, (ψ F U₁ - ψ F U₀) :=
    (Finset.sum_sub_distrib _ _).symm
  exact ⟨hB_lt, by linarith [hsp1, hsp0, hact_diff, hψ_diff_le, hsum_sub, hB_lt]⟩

/-- Unmodified bare 4D `SU(2)` Wilson specialization (`r = π`) at `β ≥ 1.04`: any exact
`SwitchedCollar` split with `q < 1` leaves single-link retained oscillation `> 1223 / 100`
(`12.23`) and average single-plaquette retained oscillation `> 203 / 100` (`> 203×` the `0.01`
capped control of `switched-collar-test.md`). -/
theorem switchedCollar_bareWilson_beta104_pinch_cert {β dS_ret ω_plaq : ℝ}
    (hβ : (104 : ℝ) / 100 ≤ β)
    (hdS : 12 * β - 1 / 4 < dS_ret)
    (hplaq : dS_ret ≤ 6 * ω_plaq) :
    (1223 : ℝ) / 100 < dS_ret ∧ (203 : ℝ) / 100 < ω_plaq := by
  constructor <;> linarith

end SwitchedCollarOscillationPinch

/-! ## Section 4: All-Cube `L ≥ 2` Saturated Stokes Obstruction & Massless-Foil `SwitchedCollar` No-Go -/

section AllCubeAndMasslessFoilObstructions

/-- **All-Cube `L ≥ 2` Saturated Stokes Quotient Budget Violation (`dirichlet-cube-obstructions.md`)**:
For every cube side `L ≥ 2` in spatial/spacetime dimension `d ≥ 2`, the saturated Stokes boundary
discrepancy `(L : ℝ)² / 2` strictly exceeds the required single-shape average exterior cost budget
`(L - 1 : ℝ) / (2 * (d - 1 : ℝ))`; moreover, in `d = 4` for `L ≥ 4`, the ratio of actual Stokes
cost to allowable exterior budget exceeds `3 L ≥ 12`. -/
theorem allCube_saturated_stokes_exceeds_exteriorBudget
    {L d : ℕ} (hL : 2 ≤ L) (hd : 2 ≤ d) :
    ((L : ℝ) - 1) / (2 * ((d : ℝ) - 1)) < (L : ℝ) ^ 2 / 2 ∧
      (d = 4 → 4 ≤ L → 12 * (((L : ℝ) - 1) / (2 * ((d : ℝ) - 1))) < (L : ℝ) ^ 2 / 2) := by
  have hL_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdenom_pos : 0 < 2 * ((d : ℝ) - 1) := by linarith
  constructor
  · rw [div_lt_div_iff₀ hdenom_pos two_pos]
    nlinarith [sq_nonneg ((L : ℝ) - 2)]
  · intro hd4 hL4
    subst hd4
    have hL4_real : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
    norm_num
    nlinarith [sq_nonneg ((L : ℝ) - 4)]

/-- Elementary polynomial-vs-exponential domination `((s : ℝ) + 1)^k < k! / c^k · exp(c (s + 1))`
via the degree-`k` Taylor term `(c (s + 1))^k / k! ≤ exp(c (s + 1))`? Even simpler: by induction on `k`,
for `u ≥ 0`, `u^k ≤ k! * exp u`! -/
private theorem pow_le_factorial_mul_exp :
    ∀ (k : ℕ) {u : ℝ}, 0 ≤ u → u ^ k ≤ (Nat.factorial k : ℝ) * Real.exp u
  | 0, u, _ => by
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
      exact Real.one_le_exp (by assumption)
  | k + 1, u, hu => by
      -- Integrate `t^k ≤ k! exp t` from `0` to `u`: `u^(k+1)/(k+1) ≤ k! (exp u - 1) ≤ k! exp u`
      let f : ℝ → ℝ := fun t => (Nat.factorial (k + 1) : ℝ) * Real.exp t - t ^ (k + 1)
      have hf0 : 0 ≤ f 0 := by
        dsimp [f]
        rw [Real.exp_zero, zero_pow (Nat.succ_ne_zero k), mul_one, sub_zero]
        exact Nat.cast_nonneg _
      have hf_deriv : ∀ t ∈ uIcc (0 : ℝ) u,
          HasDerivAt f ((Nat.factorial (k + 1) : ℝ) * Real.exp t - ((k + 1 : ℕ) : ℝ) * t ^ k) t := by
        intro t _
        have h1 : HasDerivAt (fun x => (Nat.factorial (k + 1) : ℝ) * Real.exp x)
            ((Nat.factorial (k + 1) : ℝ) * Real.exp t) t :=
          (Real.hasDerivAt_exp t).const_mul _
        have h2 : HasDerivAt (fun x : ℝ => x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
          simpa using hasDerivAt_pow (k + 1) t
        exact h1.sub h2
      have hcont : Continuous
          (fun t : ℝ => (Nat.factorial (k + 1) : ℝ) * Real.exp t - ((k + 1 : ℕ) : ℝ) * t ^ k) :=
        (continuous_const.mul Real.continuous_exp).sub (continuous_const.mul (continuous_pow k))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv
        (hcont.intervalIntegrable 0 u)
      have h0_int : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 u :=
        (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)).intervalIntegrable 0 u
      have hint_nonneg :
          (∫ _t in (0 : ℝ)..u, (0 : ℝ)) ≤
            ∫ t in (0 : ℝ)..u,
              ((Nat.factorial (k + 1) : ℝ) * Real.exp t - ((k + 1 : ℕ) : ℝ) * t ^ k) := by
        refine intervalIntegral.integral_mono_on hu h0_int (hcont.intervalIntegrable 0 u)
          fun t ht => ?_
        have ih := pow_le_factorial_mul_exp k ht.1
        have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        rw [hfac]
        have hmul := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
        linarith [hmul]
      rw [intervalIntegral.integral_const, smul_zero] at hint_nonneg
      have hfu : 0 ≤ f u := by linarith [hftc, hf0, hint_nonneg]
      dsimp [f] at hfu
      linarith [hfu]

/-- **Universal Massless-Phase Foil No-Go for `SwitchedCollar` & `AdmissibleBlocks` Contraction**:
No uniform contraction factor `0 ≤ q < 1` and exponential decay rate `c > 0` with volume-free
prefactor `C_vol ≥ 0` can bound a sequence of separated cylinder covariances `Cov(s)` obeying a
power-law lower bound `c₀ / (s + 1)^k ≤ Cov(s)` (`c₀ > 0`, e.g. `k = 4` in the 4D compact `U(1)`
Coulomb phase `β ≥ 1.04`). Consequently, any gauge-group-agnostic local-oscillation argument for
`SwitchedCollar` contraction `q < 1` must fail across `[1.04, ∞)`. -/
theorem no_switchedCollar_contraction_of_powerLaw_correlator
    {Cov : ℕ → ℝ} {c₀ C_vol q c : ℝ} (k : ℕ)
    (hc₀ : 0 < c₀) (hC : 0 ≤ C_vol) (_hq₀ : 0 ≤ q) (hq₁ : q < 1) (hc : 0 < c)
    (hfloor : ∀ s : ℕ, c₀ / ((s : ℝ) + 1) ^ k ≤ Cov s) :
    ¬∀ s : ℕ, Cov s ≤ (C_vol / (1 - q)) * Real.exp (-c * (s : ℝ)) := by
  intro hdec
  let A : ℝ := C_vol / (1 - q)
  have hA_nonneg : 0 ≤ A := div_nonneg hC (sub_pos.mpr hq₁).le
  -- Use `u = (c / 2) * (s + 1) ≥ 0`: `u^(k+1)` grows faster than `exp(u)`? Wait:
  -- `(c * (s + 1))^(k + 1) ≤ (k + 1)! * exp(c * (s + 1))` gives
  -- `(s + 1)^k * exp(-c * s) = exp(c) * (s + 1)^k * exp(-c * (s + 1)) ≤ exp(c) * (k+1)! / (c^(k+1) * (s + 1))`!
  let M : ℝ := A * Real.exp c * (Nat.factorial (k + 1) : ℝ) / c ^ (k + 1)
  obtain ⟨s, hs⟩ := exists_nat_gt (M / c₀)
  have hs1_pos : 0 < (s : ℝ) + 1 := by positivity
  have hu_nonneg : 0 ≤ c * ((s : ℝ) + 1) := mul_nonneg hc.le hs1_pos.le
  have hpow := pow_le_factorial_mul_exp (k + 1) hu_nonneg
  have hlo := hfloor s
  have hhi := hdec s
  have hcomb : c₀ / ((s : ℝ) + 1) ^ k ≤ A * Real.exp (-c * (s : ℝ)) := le_trans hlo hhi
  have hmul1 := mul_le_mul_of_nonneg_right hcomb (pow_nonneg hs1_pos.le k)
  rw [div_mul_cancel₀ c₀ (pow_ne_zero k hs1_pos.ne')] at hmul1
  -- Multiply both sides by `c^(k+1) * ((s : ℝ) + 1) * Real.exp (c * (s : ℝ))`? Even simpler:
  have hexp_pos : 0 < Real.exp (c * ((s : ℝ) + 1)) := Real.exp_pos _
  have hrewrite_exp :
      Real.exp (-c * (s : ℝ)) * Real.exp (c * ((s : ℝ) + 1)) = Real.exp c := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmul2 := mul_le_mul_of_nonneg_right hmul1 hexp_pos.le
  have hrhs_eq :
      A * Real.exp (-c * (s : ℝ)) * ((s : ℝ) + 1) ^ k * Real.exp (c * ((s : ℝ) + 1)) =
        A * Real.exp c * ((s : ℝ) + 1) ^ k := by
    calc
      A * Real.exp (-c * (s : ℝ)) * ((s : ℝ) + 1) ^ k * Real.exp (c * ((s : ℝ) + 1))
        = A * ((Real.exp (-c * (s : ℝ)) * Real.exp (c * ((s : ℝ) + 1))) * ((s : ℝ) + 1) ^ k) := by
          ring
      _ = A * Real.exp c * ((s : ℝ) + 1) ^ k := by rw [hrewrite_exp]; ring
  rw [hrhs_eq] at hmul2
  -- Multiply by `c^(k+1) * (s + 1) > 0`
  have hck_pos : 0 < c ^ (k + 1) := pow_pos hc (k + 1)
  have hmul3 := mul_le_mul_of_nonneg_left hmul2 (mul_pos hck_pos hs1_pos).le
  -- LHS of hmul3 is `c^(k+1) * ((s + 1)) * (c₀ * exp(c (s + 1))) = c₀ * (c^(k+1) * (s+1) * exp(c(s+1)))`
  -- Wait: use `hpow : (c * (s + 1))^(k+1) ≤ (k+1)! * exp(c * (s + 1))` directly on `A * exp(c) * ...`!
  have hA_pow :
      A * Real.exp c * (c * ((s : ℝ) + 1)) ^ (k + 1) ≤
        A * Real.exp c * ((Nat.factorial (k + 1) : ℝ) * Real.exp (c * ((s : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left hpow (mul_nonneg hA_nonneg (Real.exp_pos c).le)
  have hpow_split :
      (c * ((s : ℝ) + 1)) ^ (k + 1) = c ^ (k + 1) * (((s : ℝ) + 1) ^ k * ((s : ℝ) + 1)) := by
    rw [mul_pow, pow_succ ((s : ℝ) + 1) k]
  -- From `hmul3`: `c^(k+1) * (s + 1) * (c₀ * exp(c(s+1))) ≤ A * exp c * (c * (s + 1))^(k+1)`
  have hlhs3 :
      c ^ (k + 1) * ((s : ℝ) + 1) * (c₀ * Real.exp (c * ((s : ℝ) + 1))) ≤
        A * Real.exp c * ((Nat.factorial (k + 1) : ℝ) * Real.exp (c * ((s : ℝ) + 1))) := by
    refine le_trans ?_ hA_pow
    have hEq :
        c ^ (k + 1) * ((s : ℝ) + 1) * (A * Real.exp c * ((s : ℝ) + 1) ^ k) =
          A * Real.exp c * (c * ((s : ℝ) + 1)) ^ (k + 1) := by
      rw [hpow_split]
      ring
    linarith [hmul3, hEq]
  -- Cancel `Real.exp (c * (s + 1)) > 0`
  have hcancel_exp :
      c ^ (k + 1) * ((s : ℝ) + 1) * c₀ ≤
        A * Real.exp c * (Nat.factorial (k + 1) : ℝ) := by
    have hrew1 :
        c ^ (k + 1) * ((s : ℝ) + 1) * (c₀ * Real.exp (c * ((s : ℝ) + 1))) =
          (c ^ (k + 1) * ((s : ℝ) + 1) * c₀) * Real.exp (c * ((s : ℝ) + 1)) := by ring
    have hrew2 :
        A * Real.exp c * ((Nat.factorial (k + 1) : ℝ) * Real.exp (c * ((s : ℝ) + 1))) =
          (A * Real.exp c * (Nat.factorial (k + 1) : ℝ)) * Real.exp (c * ((s : ℝ) + 1)) := by ring
    rw [hrew1, hrew2] at hlhs3
    exact le_of_mul_le_mul_right hlhs3 hexp_pos
  -- Compare with `s > M / c₀` where `M = A * exp c * (k+1)! / c^(k+1)`
  have hs_gt : M < c₀ * (s : ℝ) := by
    have := (div_lt_iff₀ hc₀).mp hs
    linarith
  have hM_eq : M * c ^ (k + 1) = A * Real.exp c * (Nat.factorial (k + 1) : ℝ) :=
    div_mul_cancel₀ _ hck_pos.ne'
  have hstrict :
      A * Real.exp c * (Nat.factorial (k + 1) : ℝ) < c ^ (k + 1) * ((s : ℝ) + 1) * c₀ := by
    rw [← hM_eq]
    have h1 : M < c₀ * ((s : ℝ) + 1) := by linarith [hs_gt, hc₀]
    have h2 := mul_lt_mul_of_pos_right h1 hck_pos
    linarith [h2]
  linarith [hcancel_exp, hstrict]

end AllCubeAndMasslessFoilObstructions

end TruthMines.Core.MeasureTheory.GaugeTheory
