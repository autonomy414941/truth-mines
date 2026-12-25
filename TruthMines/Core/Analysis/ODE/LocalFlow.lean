module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Tactic.NormNum

/-!
# Local parameter-dependent ODE flows on Banach spaces

Built directly on Mathlib's `IsPicardLindelof`, `ODE_solution_unique_of_mem_Ioo`, and
`dist_le_of_trajectories_ODE_of_mem`, this module establishes:

* Global uniqueness along any open interval for `C¹` nonautonomous vector fields.
* Existence, uniqueness, Gronwall continuous dependence, and the cocycle law for local
  parameter-dependent nonautonomous ODE flows `Φ(t, t₀, x, p)`.
* The autonomous specialization `Φ(t, x, p)` satisfying the local group law
  `Φ(t + s, x, p) = Φ(t, Φ(s, x, p), p)`.
-/

@[expose] public section

open Filter Set Metric
open scoped ContDiff Topology NNReal

noncomputable section

namespace TruthMines.Core.Analysis.ODE

set_option autoImplicit false

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Around any point where a `C¹` time-dependent vector field is defined on an open set,
there is a closed product box on which it is uniformly bounded and uniformly Lipschitz in space. -/
theorem exists_box_lipschitz_of_contDiffOn_one {v : ℝ × E → E} {U : Set (ℝ × E)}
    {t₀ : ℝ} {x₀ : E} (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U) (hmem : (t₀, x₀) ∈ U) :
    ∃ (ε r : ℝ) (L K : ℝ≥0), 0 < ε ∧ 0 < r ∧
      Icc (t₀ - ε) (t₀ + ε) ×ˢ closedBall x₀ r ⊆ U ∧
      (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), LipschitzOnWith K (fun x => v (t, x)) (closedBall x₀ r)) ∧
      (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ∀ x ∈ closedBall x₀ r, ‖v (t, x)‖ ≤ L) := by
  have hcont_v : ContinuousAt v (t₀, x₀) := hv.continuousOn.continuousAt (hU.mem_nhds hmem)
  have hcont_fd : ContinuousAt (fderiv ℝ v) (t₀, x₀) :=
    (hv.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hmem)
  let L0 : ℝ := ‖v (t₀, x₀)‖ + 1
  let K0 : ℝ := ‖fderiv ℝ v (t₀, x₀)‖ + 1
  have hL0 : 0 ≤ L0 := by positivity
  have hK0 : 0 ≤ K0 := by positivity
  have h1 : U ∈ 𝓝 (t₀, x₀) := hU.mem_nhds hmem
  have h2 : {q : ℝ × E | ‖v q‖ ≤ L0} ∈ 𝓝 (t₀, x₀) := by
    filter_upwards [hcont_v.norm.tendsto.eventually (ge_mem_nhds (by linarith : ‖v (t₀, x₀)‖ < L0))] with q hq
    exact hq
  have h3 : {q : ℝ × E | ‖fderiv ℝ v q‖ ≤ K0} ∈ 𝓝 (t₀, x₀) := by
    filter_upwards [hcont_fd.norm.tendsto.eventually (ge_mem_nhds (by linarith : ‖fderiv ℝ v (t₀, x₀)‖ < K0))] with q hq
    exact hq
  obtain ⟨ρ, hρpos, hρsub⟩ := Metric.mem_nhds_iff.mp (inter_mem h1 (inter_mem h2 h3))
  let ε : ℝ := ρ / 2
  have hεeq : ε = ρ / 2 := rfl
  have hεpos : 0 < ε := half_pos hρpos
  have hbox_sub : Icc (t₀ - ε) (t₀ + ε) ×ˢ closedBall x₀ ε ⊆ ball (t₀, x₀) ρ := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · change dist t t₀ < ρ
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, hεeq]
    · exact (mem_closedBall.mp hx).trans_lt (by linarith [hεeq])
  refine ⟨ε, ε, ⟨L0, hL0⟩, ⟨K0, hK0⟩, hεpos, hεpos,
    fun q hq => (hρsub (hbox_sub hq)).1, ?_, ?_⟩
  · intro t ht
    refine Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (f := fun x => v (t, x))
      (f' := fun x => (fderiv ℝ v (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) ?_ ?_ (convex_closedBall x₀ ε)
    · intro x hx
      have hq : (t, x) ∈ U := (hρsub (hbox_sub ⟨ht, hx⟩)).1
      have hfd : HasFDerivAt v (fderiv ℝ v (t, x)) (t, x) :=
        ((hv.contDiffAt (hU.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
      exact (hfd.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).hasFDerivWithinAt
    · intro x hx
      have hK : ‖fderiv ℝ v (t, x)‖ ≤ K0 := (hρsub (hbox_sub ⟨ht, hx⟩)).2.2
      change ‖(fderiv ℝ v (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖ ≤ K0
      calc
        ‖(fderiv ℝ v (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖
            ≤ ‖fderiv ℝ v (t, x)‖ * ‖ContinuousLinearMap.inr ℝ ℝ E‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ v (t, x)‖ * 1 := by
              gcongr
              exact ContinuousLinearMap.norm_inr_le_one ℝ ℝ E
        _ = ‖fderiv ℝ v (t, x)‖ := mul_one _
        _ ≤ K0 := hK
  · intro t ht x hx
    exact (hρsub (hbox_sub ⟨ht, hx⟩)).2.1

/-- Time-dependent `IsPicardLindelof` data valid uniformly for all initial times
`t₁ ∈ Icc (t₀ - ε) (t₀ + ε)` and all initial states `x ∈ closedBall x₀ r`. -/
theorem exists_isPicardLindelof_of_contDiffOn_one {v : ℝ × E → E} {U : Set (ℝ × E)}
    {t₀ : ℝ} {x₀ : E} (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U) (hmem : (t₀, x₀) ∈ U) :
    ∃ (ε : ℝ) (a r L K : ℝ≥0), 0 < ε ∧ 0 < r ∧ r < a ∧
      Icc (t₀ - ε) (t₀ + ε) ×ˢ closedBall x₀ a ⊆ U ∧
      (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), LipschitzOnWith K (fun x => v (t, x)) (closedBall x₀ a)) ∧
      (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ∀ x ∈ closedBall x₀ a, ‖v (t, x)‖ ≤ L) ∧
      (∀ t₁ : Icc (t₀ - ε) (t₀ + ε), IsPicardLindelof (fun t x => v (t, x)) t₁ x₀ a r L K) := by
  obtain ⟨ε₀, a₀, L, K, hε₀, ha₀, hsub, hlip, hnorm⟩ :=
    exists_box_lipschitz_of_contDiffOn_one hU hv hmem
  let a : ℝ≥0 := ⟨a₀, ha₀.le⟩
  let r : ℝ≥0 := a / 2
  have hrpos : 0 < r := by
    change (0 : ℝ) < a₀ / 2
    linarith
  have hrlt : r < a := by
    change a₀ / 2 < a₀
    linarith
  let ε : ℝ := min ε₀ ((a₀ / 2) / (2 * (L + 1 : ℝ)))
  have hεpos : 0 < ε := lt_min hε₀ (by positivity)
  have hIcc_sub : Icc (t₀ - ε) (t₀ + ε) ⊆ Icc (t₀ - ε₀) (t₀ + ε₀) :=
    Icc_subset_Icc (by linarith [min_le_left ε₀ ((a₀ / 2) / (2 * (L + 1 : ℝ)))])
      (by linarith [min_le_left ε₀ ((a₀ / 2) / (2 * (L + 1 : ℝ)))])
  refine ⟨ε, a, r, L, K, hεpos, hrpos, hrlt,
    fun q hq => hsub ⟨hIcc_sub hq.1, hq.2⟩,
    fun t ht => hlip t (hIcc_sub ht),
    fun t ht x hx => hnorm t (hIcc_sub ht) x hx, ?_⟩
  intro t₁
  refine ⟨fun t ht => hlip t (hIcc_sub ht), ?_, fun t ht x hx => hnorm t (hIcc_sub ht) x hx, ?_⟩
  · intro x hx
    exact (hv.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => hsub ⟨hIcc_sub ht, hx⟩))
  · have hmax : max (t₀ + ε - t₁.1) (t₁.1 - (t₀ - ε)) ≤ 2 * ε :=
      max_le (by linarith [t₁.2.1]) (by linarith [t₁.2.2])
    have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    calc
      (L : ℝ) * max (t₀ + ε - t₁.1) (t₁.1 - (t₀ - ε))
          ≤ (L : ℝ) * (2 * ε) := mul_le_mul_of_nonneg_left hmax L.2
      _ ≤ ((L : ℝ) + 1) * (2 * ε) := by nlinarith
      _ ≤ ((L : ℝ) + 1) * (2 * ((a₀ / 2) / (2 * ((L : ℝ) + 1)))) := by
            gcongr; exact min_le_right _ _
      _ = a₀ / 2 := by field_simp
      _ = (a : ℝ) - (r : ℝ) := by change a₀ / 2 = a₀ - a₀ / 2; ring

/-- Uniqueness of integral curves of a `C¹` nonautonomous vector field on an open interval. -/
theorem eqOn_of_hasDerivAt_Ioo {v : ℝ × E → E} {U : Set (ℝ × E)}
    {a b t₀ : ℝ} {f g : ℝ → E}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U)
    (ht₀ : t₀ ∈ Ioo a b)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (v (t, f t)) t ∧ (t, f t) ∈ U)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (v (t, g t)) t ∧ (t, g t) ∈ U)
    (heq : f t₀ = g t₀) :
    EqOn f g (Ioo a b) := by
  let S : Set (Ioo a b) := {t | f t.1 = g t.1}
  have hS_ne : S.Nonempty := ⟨⟨t₀, ht₀⟩, heq⟩
  have hf_cont : Continuous (fun t : Ioo a b => f t.1) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hf t.1 t.2).1.continuousAt.comp continuous_subtype_val.continuousAt
  have hg_cont : Continuous (fun t : Ioo a b => g t.1) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hg t.1 t.2).1.continuousAt.comp continuous_subtype_val.continuousAt
  have hS_closed : IsClosed S := isClosed_eq hf_cont hg_cont
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨ε, r, _, K, hε, hr, _, hlip, _⟩ :=
      exists_box_lipschitz_of_contDiffOn_one hU hv (hf t.1 t.2).2
    have hft : ∀ᶠ s : Ioo a b in 𝓝 t, f s.1 ∈ closedBall (f t.1) r :=
      hf_cont.continuousAt.preimage_mem_nhds (closedBall_mem_nhds (f t.1) hr)
    have hgt : ∀ᶠ s : Ioo a b in 𝓝 t, g s.1 ∈ closedBall (f t.1) r := by
      have h' : g t.1 = f t.1 := ht.symm
      exact hg_cont.continuousAt.preimage_mem_nhds (h' ▸ closedBall_mem_nhds (f t.1) hr)
    have htime : ∀ᶠ s : Ioo a b in 𝓝 t, s.1 ∈ Ioo (t.1 - ε) (t.1 + ε) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp (inter_mem htime (inter_mem hft hgt))
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t hδpos) ?_
    intro s hs
    let lo : ℝ := max a (t.1 - δ)
    let hi : ℝ := min b (t.1 + δ)
    have ht_lo : t.1 ∈ Ioo lo hi := ⟨max_lt t.2.1 (by linarith), lt_min t.2.2 (by linarith)⟩
    have hs_lo : s.1 ∈ Ioo lo hi := by
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hs
      exact ⟨max_lt s.2.1 (by linarith), lt_min s.2.2 (by linarith)⟩
    exact ODE_solution_unique_of_mem_Ioo
      (v := fun u x => v (u, x)) (s := fun _ => closedBall (f t.1) r) (K := K)
      (fun u hu => hlip u (Ioo_subset_Icc_self (hδ (by
        change (⟨u, lt_of_le_of_lt (le_max_left _ _) hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩ : Ioo a b) ∈ ball t δ
        rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith [lt_of_le_of_lt (le_max_right a (t.1 - δ)) hu.1],
               by linarith [lt_of_lt_of_le hu.2 (min_le_right b (t.1 + δ))]⟩)).1))
      ht_lo
      (fun u hu => ⟨(hf u ⟨lt_of_le_of_lt (le_max_left _ _) hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩).1,
        (hδ (by
          change (⟨u, lt_of_le_of_lt (le_max_left _ _) hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩ : Ioo a b) ∈ ball t δ
          rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
          exact ⟨by linarith [lt_of_le_of_lt (le_max_right a (t.1 - δ)) hu.1],
                 by linarith [lt_of_lt_of_le hu.2 (min_le_right b (t.1 + δ))]⟩)).2.1⟩)
      (fun u hu => ⟨(hg u ⟨lt_of_le_of_lt (le_max_left _ _) hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩).1,
        (hδ (by
          change (⟨u, lt_of_le_of_lt (le_max_left _ _) hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩ : Ioo a b) ∈ ball t δ
          rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
          exact ⟨by linarith [lt_of_le_of_lt (le_max_right a (t.1 - δ)) hu.1],
                 by linarith [lt_of_lt_of_le hu.2 (min_le_right b (t.1 + δ))]⟩)).2.2⟩)
      ht hs_lo
  have : PreconnectedSpace (Ioo a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hS_eq : S = Set.univ := (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left hS_ne.ne_empty
  intro t ht
  have : (⟨t, ht⟩ : Ioo a b) ∈ S := by rw [hS_eq]; trivial
  exact this

end Uniqueness

section LocalFlow

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- A parameter-dependent local flow of a nonautonomous vector field `v(t, x, p)` on an open
product neighborhood of `(t₀, t₀, x₀, p₀)`. -/
structure LocalFlow (v : ℝ × E × P → E) (U : Set (ℝ × E × P))
    (t₀ : ℝ) (x₀ : E) (p₀ : P) where
  timeRadius : ℝ
  xRadius : ℝ
  pRadius : ℝ
  timeRadius_pos : 0 < timeRadius
  xRadius_pos : 0 < xRadius
  pRadius_pos : 0 < pRadius
  /-- `flow t t₁ x p` evaluates the trajectory starting at `(t₁, x)` with parameter `p` at time `t`. -/
  flow : ℝ → ℝ → E → P → E
  mem_domain : ∀ {t t₁ : ℝ} {x : E} {p : P},
    t ∈ Ioo (t₀ - timeRadius) (t₀ + timeRadius) →
    t₁ ∈ Ioo (t₀ - timeRadius) (t₀ + timeRadius) →
    x ∈ ball x₀ xRadius → p ∈ ball p₀ pRadius →
    (t, flow t t₁ x p, p) ∈ U
  flow_init : ∀ {t₁ : ℝ} {x : E} {p : P},
    t₁ ∈ Ioo (t₀ - timeRadius) (t₀ + timeRadius) →
    x ∈ ball x₀ xRadius → p ∈ ball p₀ pRadius →
    flow t₁ t₁ x p = x
  hasDerivAt_flow : ∀ {t t₁ : ℝ} {x : E} {p : P},
    t ∈ Ioo (t₀ - timeRadius) (t₀ + timeRadius) →
    t₁ ∈ Ioo (t₀ - timeRadius) (t₀ + timeRadius) →
    x ∈ ball x₀ xRadius → p ∈ ball p₀ pRadius →
    HasDerivAt (fun s => flow s t₁ x p) (v (t, flow t t₁ x p, p)) t

omit [CompleteSpace E] [CompleteSpace P] in
/-- Uniqueness of trajectories against a `LocalFlow` for a `C¹` vector field. -/
theorem LocalFlow.eqOn_of_hasDerivAt {v : ℝ × E × P → E} {U : Set (ℝ × E × P)}
    {t₀ : ℝ} {x₀ : E} {p₀ : P} (Φ : LocalFlow v U t₀ x₀ p₀)
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U)
    {t₁ a b : ℝ} {x : E} {p : P} {γ : ℝ → E}
    (hsub : Ioo a b ⊆ Ioo (t₀ - Φ.timeRadius) (t₀ + Φ.timeRadius))
    (ht₁ : t₁ ∈ Ioo a b) (hx : x ∈ ball x₀ Φ.xRadius) (hp : p ∈ ball p₀ Φ.pRadius)
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (v (t, γ t, p)) t ∧ (t, γ t, p) ∈ U)
    (hinit : γ t₁ = x) :
    EqOn γ (fun t => Φ.flow t t₁ x p) (Ioo a b) := by
  let vp : ℝ × E → E := fun q => v (q.1, q.2, p)
  let Up : Set (ℝ × E) := {q | (q.1, q.2, p) ∈ U}
  have hUp : IsOpen Up := hU.preimage (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hvp : ContDiffOn ℝ 1 vp Up :=
    hv.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn (fun _ h => h)
  exact eqOn_of_hasDerivAt_Ioo hUp hvp ht₁ hγ
    (fun _t ht => ⟨Φ.hasDerivAt_flow (hsub ht) (hsub ht₁) hx hp,
      Φ.mem_domain (hsub ht) (hsub ht₁) hx hp⟩)
    (hinit.trans (Φ.flow_init (hsub ht₁) hx hp).symm)

omit [CompleteSpace E] [CompleteSpace P] in
/-- Cocycle (evolution) law `Φ(t₂, t₁, Φ(t₁, t₀', x, p), p) = Φ(t₂, t₀', x, p)`, assuming
the intermediate state `Φ(t₁, t₀', x, p)` remains in `ball x₀ Φ.xRadius` (`hmid`). -/
theorem LocalFlow.cocycle {v : ℝ × E × P → E} {U : Set (ℝ × E × P)}
    {t₀ : ℝ} {x₀ : E} {p₀ : P} (Φ : LocalFlow v U t₀ x₀ p₀)
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U)
    {t₀' t₁ t₂ : ℝ} {x : E} {p : P}
    (ht₀' : t₀' ∈ Ioo (t₀ - Φ.timeRadius) (t₀ + Φ.timeRadius))
    (ht₁ : t₁ ∈ Ioo (t₀ - Φ.timeRadius) (t₀ + Φ.timeRadius))
    (ht₂ : t₂ ∈ Ioo (t₀ - Φ.timeRadius) (t₀ + Φ.timeRadius))
    (hx : x ∈ ball x₀ Φ.xRadius) (hp : p ∈ ball p₀ Φ.pRadius)
    (hmid : Φ.flow t₁ t₀' x p ∈ ball x₀ Φ.xRadius) :
    Φ.flow t₂ t₁ (Φ.flow t₁ t₀' x p) p = Φ.flow t₂ t₀' x p :=
  (Φ.eqOn_of_hasDerivAt hU hv Subset.rfl ht₁ hmid hp
    (fun _t ht => ⟨Φ.hasDerivAt_flow ht ht₀' hx hp, Φ.mem_domain ht ht₀' hx hp⟩)
    rfl ht₂).symm

/-- Existence of a parameter-dependent local flow with uniform Gronwall Lipschitz dependence
in `(x, p)` and invariance of `ball x₀ Φ.xRadius` for trajectories starting in
`ball x₀ (Φ.xRadius / 2)`, built directly from Mathlib's `IsPicardLindelof` and `Gronwall`. -/
theorem exists_localFlow {v : ℝ × E × P → E} {U : Set (ℝ × E × P)}
    {t₀ : ℝ} {x₀ : E} {p₀ : P}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U) (hmem : (t₀, x₀, p₀) ∈ U) :
    ∃ (Φ : LocalFlow v U t₀ x₀ p₀) (K : ℝ≥0),
      (∀ {t t₁ : ℝ} {x₁ x₂ : E} {p₁ p₂ : P},
        t ∈ Ioo (t₀ - Φ.timeRadius) (t₀ + Φ.timeRadius) →
        t₁ ∈ Ioo (t₀ - Φ.timeRadius) (t₀ + Φ.timeRadius) →
        x₁ ∈ ball x₀ Φ.xRadius → x₂ ∈ ball x₀ Φ.xRadius →
        p₁ ∈ ball p₀ Φ.pRadius → p₂ ∈ ball p₀ Φ.pRadius →
        dist (Φ.flow t t₁ x₁ p₁) (Φ.flow t t₁ x₂ p₂) ≤
          max (dist x₁ x₂) (dist p₁ p₂) * Real.exp (K * |t - t₁|)) ∧
      (∀ {t t₁ : ℝ} {x : E} {p : P},
        t ∈ Ioo (t₀ - Φ.timeRadius) (t₀ + Φ.timeRadius) →
        t₁ ∈ Ioo (t₀ - Φ.timeRadius) (t₀ + Φ.timeRadius) →
        x ∈ ball x₀ (Φ.xRadius / 2) → p ∈ ball p₀ Φ.pRadius →
        Φ.flow t t₁ x p ∈ ball x₀ Φ.xRadius) := by
  let vAug : ℝ × (E × P) → E × P := fun q => (v (q.1, q.2.1, q.2.2), 0)
  have hvAug : ContDiffOn ℝ 1 vAug U := hv.prodMk contDiff_const.contDiffOn
  obtain ⟨ε, a, r, L, K, hεpos, hrpos, _hrlt, hsub, hlip, hnorm, hpl⟩ :=
    exists_isPicardLindelof_of_contDiffOn_one hU hvAug hmem
  let ε' : ℝ := min ε (((r : ℝ) / 2) / (2 * ((L : ℝ) + 1)))
  have hε'pos : 0 < ε' := lt_min hεpos (by positivity)
  have hIoo_sub : Ioo (t₀ - ε') (t₀ + ε') ⊆ Ioo (t₀ - ε) (t₀ + ε) :=
    Ioo_subset_Ioo (by linarith [min_le_left ε (((r : ℝ) / 2) / (2 * ((L : ℝ) + 1)))])
      (by linarith [min_le_left ε (((r : ℝ) / 2) / (2 * ((L : ℝ) + 1)))])
  have hsol : ∀ (t₁ : ℝ) (x : E) (p : P),
      ∃ α : ℝ → E × P,
        (t₁ ∈ Ioo (t₀ - ε') (t₀ + ε') → x ∈ ball x₀ r → p ∈ ball p₀ r →
          α t₁ = (x, p) ∧
          (∀ t ∈ Ioo (t₀ - ε') (t₀ + ε'),
            HasDerivAt α (vAug (t, α t)) t ∧ α t ∈ closedBall (x₀, p₀) a ∧ (α t).2 = p)) := by
    intro t₁ x p
    by_cases h : t₁ ∈ Ioo (t₀ - ε') (t₀ + ε') ∧ x ∈ ball x₀ r ∧ p ∈ ball p₀ r
    · have hxp : (x, p) ∈ closedBall (x₀, p₀) r := by
        rw [mem_closedBall, Prod.dist_eq]
        exact max_le (mem_ball.mp h.2.1).le (mem_ball.mp h.2.2).le
      have hfpl := hpl ⟨t₁, Ioo_subset_Icc_self (hIoo_sub h.1)⟩
      obtain ⟨β, hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hfpl hxp
      let α : ℝ → E × P := β.compProj
      have hα_init : α t₁ = (x, p) := by
        change β.compProj t₁ = (x, p)
        rw [ODE.FunSpace.compProj_val (t := ⟨t₁, Ioo_subset_Icc_self (hIoo_sub h.1)⟩), ← hβ, ODE.FunSpace.next_apply₀]
      have hα_mem : ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), α t ∈ closedBall (x₀, p₀) a :=
        fun _ _ => β.compProj_mem_closedBall hfpl.mul_max_le
      have hα_deriv : ∀ t ∈ Ioo (t₀ - ε') (t₀ + ε'), HasDerivAt α (vAug (t, α t)) t := by
        intro t ht
        have htc := Ioo_subset_Icc_self (hIoo_sub ht)
        have hdw : HasDerivWithinAt α (vAug (t, α t)) (Icc (t₀ - ε) (t₀ + ε)) t := by
          apply (ODE.hasDerivWithinAt_picard_Icc
            (Ioo_subset_Icc_self (hIoo_sub h.1))
            hfpl.continuousOn_uncurry
            β.continuous_compProj.continuousOn
            (fun _ ht' => β.compProj_mem_closedBall hfpl.mul_max_le)
            (x, p) htc).congr_of_mem _ htc
          intro t' ht'
          change β.compProj t' = _
          nth_rw 1 [← hβ]
          rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
        exact hdw.hasDerivAt (Icc_mem_nhds (hIoo_sub ht).1 (hIoo_sub ht).2)
      have hα_snd : ∀ t ∈ Ioo (t₀ - ε') (t₀ + ε'), (α t).2 = p := by
        intro t ht
        have hderiv_snd : ∀ u ∈ Ioo (t₀ - ε') (t₀ + ε'), HasDerivAt (fun s => (α s).2) 0 u :=
          fun u hu => (ContinuousLinearMap.snd ℝ E P).hasFDerivAt.comp_hasDerivAt u (hα_deriv u hu)
        have hconst := (convex_Ioo (t₀ - ε') (t₀ + ε')).is_const_of_fderivWithin_eq_zero
          (f := fun s => (α s).2)
          (fun u hu => (hderiv_snd u hu).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [fderivWithin_of_isOpen isOpen_Ioo hu]
            simpa using (hderiv_snd u hu).hasFDerivAt.fderiv)
          ht h.1
        rw [hconst, hα_init]
      exact ⟨α, fun _ _ _ => ⟨hα_init, fun t ht =>
        ⟨hα_deriv t ht, hα_mem t (Ioo_subset_Icc_self (hIoo_sub ht)), hα_snd t ht⟩⟩⟩
    · exact ⟨fun _ => (x₀, p₀), fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose α hα using hsol
  let Φ : LocalFlow v U t₀ x₀ p₀ :=
    { timeRadius := ε'
      xRadius := r
      pRadius := r
      timeRadius_pos := hε'pos
      xRadius_pos := hrpos
      pRadius_pos := hrpos
      flow := fun t t₁ x p => (α t₁ x p t).1
      mem_domain := fun {t t₁ x p} ht ht₁ hx hp => by
        obtain ⟨_, hprop⟩ := hα t₁ x p ht₁ hx hp
        obtain ⟨_, hmem_a, hsnd⟩ := hprop t ht
        have hmemU : (t, α t₁ x p t) ∈ U := hsub ⟨Ioo_subset_Icc_self (hIoo_sub ht), hmem_a⟩
        change (t, (α t₁ x p t).1, p) ∈ U
        have heq_t : (t, (α t₁ x p t).1, p) = (t, α t₁ x p t) := by ext <;> simp [hsnd]
        rwa [heq_t]
      flow_init := fun ht₁ hx hp => by
        obtain ⟨hinit, _⟩ := hα _ _ _ ht₁ hx hp
        simpa using congrArg Prod.fst hinit
      hasDerivAt_flow := fun {t t₁ x p} ht ht₁ hx hp => by
        obtain ⟨_, hprop⟩ := hα t₁ x p ht₁ hx hp
        obtain ⟨hd, _, hsnd⟩ := hprop t ht
        have hd1 : HasDerivAt (fun s => (α t₁ x p s).1) (vAug (t, α t₁ x p t)).1 t :=
          (ContinuousLinearMap.fst ℝ E P).hasFDerivAt.comp_hasDerivAt t hd
        change HasDerivAt (fun s => (α t₁ x p s).1) (v (t, (α t₁ x p t).1, p)) t
        have heq : (vAug (t, α t₁ x p t)).1 = v (t, (α t₁ x p t).1, p) := by
          change v (t, (α t₁ x p t).1, (α t₁ x p t).2) = v (t, (α t₁ x p t).1, p)
          rw [hsnd]
        rwa [heq] at hd1 }
  refine ⟨Φ, K, ?_, ?_⟩
  · intro t t₁ x₁ x₂ p₁ p₂ ht ht₁ hx₁ hx₂ hp₁ hp₂
    obtain ⟨hinit1, hprop1⟩ := hα t₁ x₁ p₁ ht₁ hx₁ hp₁
    obtain ⟨hinit2, hprop2⟩ := hα t₁ x₂ p₂ ht₁ hx₂ hp₂
    have hdist_aug : dist (α t₁ x₁ p₁ t) (α t₁ x₂ p₂ t) ≤
        max (dist x₁ x₂) (dist p₁ p₂) * Real.exp (K * |t - t₁|) := by
      rcases le_or_gt t₁ t with hle | hgt
      · have hIcc : Icc t₁ t ⊆ Ioo (t₀ - ε') (t₀ + ε') := fun u hu =>
          ⟨lt_of_lt_of_le ht₁.1 hu.1, lt_of_le_of_lt hu.2 ht.2⟩
        have hgr := dist_le_of_trajectories_ODE_of_mem
          (v := fun u q => vAug (u, q)) (s := fun _ => closedBall (x₀, p₀) a) (K := K)
          (δ := max (dist x₁ x₂) (dist p₁ p₂))
          (fun u hu => hlip u (Ioo_subset_Icc_self (hIoo_sub (hIcc (Ico_subset_Icc_self hu)))))
          (fun u hu => (hprop1 u (hIcc hu)).1.continuousAt.continuousWithinAt)
          (fun u hu => (hprop1 u (hIcc (Ico_subset_Icc_self hu))).1.hasDerivWithinAt)
          (fun u hu => (hprop1 u (hIcc (Ico_subset_Icc_self hu))).2.1)
          (fun u hu => (hprop2 u (hIcc hu)).1.continuousAt.continuousWithinAt)
          (fun u hu => (hprop2 u (hIcc (Ico_subset_Icc_self hu))).1.hasDerivWithinAt)
          (fun u hu => (hprop2 u (hIcc (Ico_subset_Icc_self hu))).2.1)
          (by rw [hinit1, hinit2, Prod.dist_eq])
          t ⟨hle, le_rfl⟩
        simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using hgr
      · have hneg : ∀ u ∈ Icc (-t₁) (-t), -u ∈ Ioo (t₀ - ε') (t₀ + ε') := fun u hu =>
          ⟨by linarith [ht.1, hu.2], by linarith [ht₁.2, hu.1]⟩
        have hrev1 : ∀ u ∈ Ico (-t₁) (-t),
            HasDerivWithinAt (fun s => α t₁ x₁ p₁ (-s)) (-vAug (-u, α t₁ x₁ p₁ (-u))) (Ici u) u := by
          intro u hu
          have hd := (hprop1 (-u) (hneg u (Ico_subset_Icc_self hu))).1.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_neg u)
          have hd' : HasDerivAt (fun s => α t₁ x₁ p₁ (-s)) (-vAug (-u, α t₁ x₁ p₁ (-u))) u :=
            hd.congr_deriv (by simp)
          exact hd'.hasDerivWithinAt
        have hrev2 : ∀ u ∈ Ico (-t₁) (-t),
            HasDerivWithinAt (fun s => α t₁ x₂ p₂ (-s)) (-vAug (-u, α t₁ x₂ p₂ (-u))) (Ici u) u := by
          intro u hu
          have hd := (hprop2 (-u) (hneg u (Ico_subset_Icc_self hu))).1.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_neg u)
          have hd' : HasDerivAt (fun s => α t₁ x₂ p₂ (-s)) (-vAug (-u, α t₁ x₂ p₂ (-u))) u :=
            hd.congr_deriv (by simp)
          exact hd'.hasDerivWithinAt
        have hlip_neg : ∀ u ∈ Ico (-t₁) (-t),
            LipschitzOnWith K (fun q => -vAug (-u, q)) (closedBall (x₀, p₀) a) := by
          intro u hu x hx y hy
          simpa [edist_neg_neg] using hlip (-u) (Ioo_subset_Icc_self (hIoo_sub (hneg u (Ico_subset_Icc_self hu)))) hx hy
        have hgr := dist_le_of_trajectories_ODE_of_mem
          (v := fun u q => -vAug (-u, q)) (s := fun _ => closedBall (x₀, p₀) a) (K := K)
          (δ := max (dist x₁ x₂) (dist p₁ p₂))
          hlip_neg
          (fun u hu => ((hprop1 (-u) (hneg u hu)).1.continuousAt.comp continuous_neg.continuousAt).continuousWithinAt)
          hrev1
          (fun u hu => (hprop1 (-u) (hneg u (Ico_subset_Icc_self hu))).2.1)
          (fun u hu => ((hprop2 (-u) (hneg u hu)).1.continuousAt.comp continuous_neg.continuousAt).continuousWithinAt)
          hrev2
          (fun u hu => (hprop2 (-u) (hneg u (Ico_subset_Icc_self hu))).2.1)
          (by simp [hinit1, hinit2, Prod.dist_eq])
          (-t) ⟨by linarith, le_rfl⟩
        have habs : -t - -t₁ = |t - t₁| := by rw [abs_of_neg (sub_neg.mpr hgt)]; ring
        simpa [habs] using hgr
    calc
      dist (Φ.flow t t₁ x₁ p₁) (Φ.flow t t₁ x₂ p₂)
          ≤ dist (α t₁ x₁ p₁ t) (α t₁ x₂ p₂ t) := by
            rw [Prod.dist_eq]; exact le_max_left _ _
      _ ≤ max (dist x₁ x₂) (dist p₁ p₂) * Real.exp (K * |t - t₁|) := hdist_aug
  · intro t t₁ x p ht ht₁ hx hp
    have hrpos' : (0 : ℝ) < (r : ℝ) := hrpos
    obtain ⟨hinit, hprop⟩ := hα t₁ x p ht₁
      (ball_subset_ball (by linarith : (r : ℝ) / 2 ≤ r) hx) hp
    have hseg : ∀ u ∈ uIcc t₁ t, u ∈ Ioo (t₀ - ε') (t₀ + ε') := fun u hu =>
      ⟨lt_of_lt_of_le (lt_min ht₁.1 ht.1) hu.1, lt_of_le_of_lt hu.2 (max_lt ht₁.2 ht.2)⟩
    have hmv : ‖α t₁ x p t - α t₁ x p t₁‖ ≤ (L : ℝ) * ‖t - t₁‖ :=
      (convex_uIcc t₁ t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => (hprop u (hseg u hu)).1.hasDerivWithinAt)
        (fun u hu => hnorm u (Ioo_subset_Icc_self (hIoo_sub (hseg u hu))) _ (hprop u (hseg u hu)).2.1)
        left_mem_uIcc right_mem_uIcc
    have htdist : ‖t - t₁‖ < 2 * ε' := by
      rw [Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1, ht₁.2], by linarith [ht.2, ht₁.1]⟩
    have hstep : ‖α t₁ x p t - (x, p)‖ < (r : ℝ) / 2 := by
      rw [hinit] at hmv
      have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      calc
        ‖α t₁ x p t - (x, p)‖ ≤ (L : ℝ) * ‖t - t₁‖ := hmv
        _ ≤ ((L : ℝ) + 1) * ‖t - t₁‖ := by nlinarith [norm_nonneg (t - t₁)]
        _ < ((L : ℝ) + 1) * (2 * ε') := mul_lt_mul_of_pos_left htdist hL1
        _ ≤ ((L : ℝ) + 1) * (2 * (((r : ℝ) / 2) / (2 * ((L : ℝ) + 1)))) := by
              gcongr; exact min_le_right _ _
        _ = (r : ℝ) / 2 := by field_simp
    have h1 : dist (Φ.flow t t₁ x p) x < (r : ℝ) / 2 := by
      have : dist (Φ.flow t t₁ x p) x ≤ dist (α t₁ x p t) (x, p) := by
        change dist (α t₁ x p t).1 x ≤ dist (α t₁ x p t) (x, p)
        rw [Prod.dist_eq]; exact le_max_left _ _
      exact this.trans_lt (by simpa [dist_eq_norm] using hstep)
    rw [mem_ball] at hx ⊢
    calc
      dist (Φ.flow t t₁ x p) x₀ ≤ dist (Φ.flow t t₁ x p) x + dist x x₀ := dist_triangle _ _ _
      _ < (r : ℝ) / 2 + (r : ℝ) / 2 := add_lt_add h1 hx
      _ = (r : ℝ) := by ring

/-- An autonomous parameter-dependent local flow `Φ(t, x, p)` of `V(x, p)`. -/
structure AutonomousLocalFlow (V : E × P → E) (U : Set (E × P))
    (x₀ : E) (p₀ : P) where
  timeRadius : ℝ
  xRadius : ℝ
  pRadius : ℝ
  timeRadius_pos : 0 < timeRadius
  xRadius_pos : 0 < xRadius
  pRadius_pos : 0 < pRadius
  flow : ℝ → E → P → E
  mem_domain : ∀ {t : ℝ} {x : E} {p : P},
    t ∈ Ioo (-timeRadius) timeRadius →
    x ∈ ball x₀ xRadius → p ∈ ball p₀ pRadius →
    (flow t x p, p) ∈ U
  flow_zero : ∀ {x : E} {p : P},
    x ∈ ball x₀ xRadius → p ∈ ball p₀ pRadius →
    flow 0 x p = x
  hasDerivAt_flow : ∀ {t : ℝ} {x : E} {p : P},
    t ∈ Ioo (-timeRadius) timeRadius →
    x ∈ ball x₀ xRadius → p ∈ ball p₀ pRadius →
    HasDerivAt (fun s => flow s x p) (V (flow t x p, p)) t

omit [CompleteSpace E] [CompleteSpace P] in
/-- Semigroup / local group law `Φ(t + s, x, p) = Φ(t, Φ(s, x, p), p)`, assuming
the intermediate state `Φ(s, x, p)` remains in `ball x₀ Φ.xRadius` (`hmid`). -/
theorem AutonomousLocalFlow.flow_add {V : E × P → E} {U : Set (E × P)}
    {x₀ : E} {p₀ : P} (Φ : AutonomousLocalFlow V U x₀ p₀)
    (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U)
    {t s : ℝ} {x : E} {p : P}
    (hs : s ∈ Ioo (-Φ.timeRadius) Φ.timeRadius)
    (ht : t ∈ Ioo (-Φ.timeRadius) Φ.timeRadius)
    (hts : t + s ∈ Ioo (-Φ.timeRadius) Φ.timeRadius)
    (hx : x ∈ ball x₀ Φ.xRadius) (hp : p ∈ ball p₀ Φ.pRadius)
    (hmid : Φ.flow s x p ∈ ball x₀ Φ.xRadius) :
    Φ.flow (t + s) x p = Φ.flow t (Φ.flow s x p) p := by
  let a := max (-Φ.timeRadius) (-Φ.timeRadius - s)
  let b := min Φ.timeRadius (Φ.timeRadius - s)
  have h0 : (0 : ℝ) ∈ Ioo a b :=
    ⟨max_lt (by linarith [Φ.timeRadius_pos]) (by linarith [hs.1]),
     lt_min Φ.timeRadius_pos (by linarith [hs.2])⟩
  have ht_ab : t ∈ Ioo a b :=
    ⟨max_lt ht.1 (by linarith [hts.1]), lt_min ht.2 (by linarith [hts.2])⟩
  let vp : ℝ × E → E := fun q => V (q.2, p)
  let Up : Set (ℝ × E) := {q | (q.2, p) ∈ U}
  have hUp : IsOpen Up := hU.preimage (continuous_snd.prodMk continuous_const)
  have hvp : ContDiffOn ℝ 1 vp Up :=
    hV.comp (contDiff_snd.prodMk contDiff_const).contDiffOn (fun _ h => h)
  refine eqOn_of_hasDerivAt_Ioo (f := fun r => Φ.flow (r + s) x p) (g := fun r => Φ.flow r (Φ.flow s x p) p) hUp hvp h0 ?_ ?_ (by rw [zero_add, Φ.flow_zero hmid hp]) ht_ab
  · intro u hu
    have hus : u + s ∈ Ioo (-Φ.timeRadius) Φ.timeRadius :=
      ⟨by linarith [lt_of_le_of_lt (le_max_right (-Φ.timeRadius) (-Φ.timeRadius - s)) hu.1],
       by linarith [lt_of_lt_of_le hu.2 (min_le_right Φ.timeRadius (Φ.timeRadius - s))]⟩
    have hd : HasDerivAt (fun r => Φ.flow (r + s) x p) (V (Φ.flow (u + s) x p, p)) u := by
      have h1 := (Φ.hasDerivAt_flow hus hx hp).hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).add_const s)
      exact (by simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using h1)
    exact ⟨hd, Φ.mem_domain hus hx hp⟩
  · intro u hu
    have hu' : u ∈ Ioo (-Φ.timeRadius) Φ.timeRadius :=
      ⟨lt_of_le_of_lt (le_max_left _ _) hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩
    exact ⟨Φ.hasDerivAt_flow hu' hmid hp, Φ.mem_domain hu' hmid hp⟩

/-- Existence of an autonomous parameter-dependent local flow satisfying the unconditional
semigroup/group law on an explicit open product neighborhood. -/
theorem exists_autonomousLocalFlow {V : E × P → E} {U : Set (E × P)}
    {x₀ : E} {p₀ : P}
    (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (hmem : (x₀, p₀) ∈ U) :
    ∃ Φ : AutonomousLocalFlow V U x₀ p₀,
      (∀ {t s : ℝ} {x : E} {p : P},
        t ∈ Ioo (-(Φ.timeRadius / 2)) (Φ.timeRadius / 2) →
        s ∈ Ioo (-(Φ.timeRadius / 2)) (Φ.timeRadius / 2) →
        x ∈ ball x₀ (Φ.xRadius / 2) → p ∈ ball p₀ Φ.pRadius →
        Φ.flow (t + s) x p = Φ.flow t (Φ.flow s x p) p) := by
  let v : ℝ × E × P → E := fun q => V q.2
  let U' : Set (ℝ × E × P) := Set.univ ×ˢ U
  have hU' : IsOpen U' := isOpen_univ.prod hU
  have hv : ContDiffOn ℝ 1 v U' := hV.comp contDiff_snd.contDiffOn (fun _ h => h.2)
  obtain ⟨Ψ, _, _, hstay⟩ := exists_localFlow (t₀ := (0 : ℝ)) hU' hv ⟨trivial, hmem⟩
  let Φ : AutonomousLocalFlow V U x₀ p₀ :=
    { timeRadius := Ψ.timeRadius
      xRadius := Ψ.xRadius
      pRadius := Ψ.pRadius
      timeRadius_pos := Ψ.timeRadius_pos
      xRadius_pos := Ψ.xRadius_pos
      pRadius_pos := Ψ.pRadius_pos
      flow := fun t x p => Ψ.flow t 0 x p
      mem_domain := fun ht hx hp =>
        (Ψ.mem_domain (by simpa using ht)
          (by constructor <;> linarith [Ψ.timeRadius_pos]) hx hp).2
      flow_zero := fun hx hp =>
        Ψ.flow_init (by constructor <;> linarith [Ψ.timeRadius_pos]) hx hp
      hasDerivAt_flow := fun ht hx hp =>
        Ψ.hasDerivAt_flow (by simpa using ht)
          (by constructor <;> linarith [Ψ.timeRadius_pos]) hx hp }
  refine ⟨Φ, ?_⟩
  intro t s x p ht hs hx hp
  have hs' : s ∈ Ioo (-Φ.timeRadius) Φ.timeRadius :=
    ⟨by linarith [hs.1, Φ.timeRadius_pos], by linarith [hs.2, Φ.timeRadius_pos]⟩
  have ht' : t ∈ Ioo (-Φ.timeRadius) Φ.timeRadius :=
    ⟨by linarith [ht.1, Φ.timeRadius_pos], by linarith [ht.2, Φ.timeRadius_pos]⟩
  have hts' : t + s ∈ Ioo (-Φ.timeRadius) Φ.timeRadius :=
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hx' : x ∈ ball x₀ Φ.xRadius :=
    ball_subset_ball (by linarith [Φ.xRadius_pos]) hx
  have hmid : Φ.flow s x p ∈ ball x₀ Φ.xRadius :=
    hstay (by simpa using hs') (by constructor <;> linarith [Ψ.timeRadius_pos]) hx hp
  exact Φ.flow_add hU hV hs' ht' hts' hx' hp hmid

end LocalFlow

end TruthMines.Core.Analysis.ODE
