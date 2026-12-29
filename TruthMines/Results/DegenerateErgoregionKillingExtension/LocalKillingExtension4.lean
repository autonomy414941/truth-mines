module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.KillingTensorCalculus4

/-!
# Smooth Parametric ODE Flows, Transverse Geodesic Killing Candidates, and Closed Wave–Transport System

Establishes the differential-geometric PDE and ODE reduction underlying smooth (`C^∞`, non-analytic)
local Killing continuation (Ionescu–Klainerman `Invent. Math.` 175 (2009) §2 & `J. Amer. Math. Soc.`
26 (2013) Definition 2.5 & Lemmas 2.6–2.7; Alexakis–Ionescu–Klainerman `Comm. Math. Phys.` 299 (2010) §5.1),
consumed by `LocalKillingCarleman4.lean` and `PeriodicKillingGluing4.lean`:

1. **Smooth Parametric ODE Flows (`exists_smooth_ode_flow`,
   `exists_smooth_linear_ode_fundamental_fin`)**: `C^∞` joint smoothness of autonomous and linear
   ODE flows on `Fin d → ℝ`.
2. **Transverse Geodesic Killing Candidate Construction
   (`exists_transverse_geodesic_killing_extension_candidates`)**: Integrates the Kostant Killing
   transport system along transverse geodesics from a smooth hypersurface to produce `[T, Z] = 0`
   candidate vector fields and Killing-obstruction tensors vanishing on the initial domain.
3. **Closed Wave–Transport Killing-Obstruction System (`exists_closed_wave_transport_killing_system`)**:
   Derives the closed Ricci-commuted homogeneous wave–transport differential inequalities satisfied
   by `ikWaveField4` and `ikTransField4` on 4D pure-vacuum (`Ric(g) = 0`) stationary domains.
-/

@[expose] public section

noncomputable section

open Filter Finset Function intervalIntegral Matrix Metric Set
open scoped ContDiff NNReal Topology

namespace TruthMines.DegenerateErgoregionKillingExtension

open TruthMines.Core.Geometry.Lorentzian

open KillingTransport

/-! #### Time-independence preservation, schematic smooth linear combinations `ℳ(...)`, and Lemma 2.6 -/

/-- Partial derivatives preserve `T = ∂₀`-invariance on open stationary cylinders. -/
private lemma time_indep_pderiv4
    {W : Set Vec3} (hW : IsOpen W) {φ : Vec4 → ℝ}
    (hφ_cd : ContDiffOn ℝ 1 φ (stationaryCylinder4 W))
    (hφ_time : ∀ q ∈ W, ∀ t : ℝ, φ (spacetimePoint4 t q) = φ (spacetimePoint4 0 q))
    (μ : Fin 4) :
    ∀ q ∈ W, ∀ t : ℝ, pderiv4 μ φ (spacetimePoint4 t q) = pderiv4 μ φ (spacetimePoint4 0 q) := by
  have hUW : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW
  intro q hq t
  refine pderiv4_spacetimePoint4_eq_of_time_indep hW ?_ hφ_time hq t μ
  intro q' hq'
  exact (hφ_cd.contDiffAt (hUW.mem_nhds (by simpa [stationaryCylinder4] using hq'))).differentiableAt
    one_ne_zero

/-- Covariant differentiation `covDeriv04` preserves `T = ∂₀`-invariance on stationary cylinders. -/
private lemma covDeriv04_time_indep
    {W_amb W : Set Vec3} (hW_amb : IsOpen W_amb) (hW : IsOpen W) (hW_sub : W ⊆ W_amb)
    {g : Sym2Field4} (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {k : ℕ} {V : Tensor04 k}
    (hV_cd : ∀ α : Fin k → Fin 4, ContDiffOn ℝ 1 (fun x => V x α) (stationaryCylinder4 W))
    (hV_time : ∀ α : Fin k → Fin 4, ∀ q ∈ W, ∀ t : ℝ,
      V (spacetimePoint4 t q) α = V (spacetimePoint4 0 q) α)
    (idx : Fin (k + 1) → Fin 4) :
    ∀ q ∈ W, ∀ t : ℝ,
      covDeriv04 g k V (spacetimePoint4 t q) idx =
        covDeriv04 g k V (spacetimePoint4 0 q) idx := by
  obtain ⟨_, _, hchris_time, _⟩ := stationary_metric_jets_time_indep hW_amb hg hT_kill
  intro q hq t
  have hcons : idx = Fin.cons (idx 0) (fun j : Fin k => idx j.succ) := by
    ext m; refine Fin.cases ?_ ?_ m <;> simp
  rw [hcons, covDeriv04_cons, covDeriv04_cons]
  rw [time_indep_pderiv4 hW (hV_cd _) (hV_time _) (idx 0) q hq t]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [hchris_time q (hW_sub hq) t, hV_time _ q hq t]

/-- Lie differentiation `lieDeriv04` along a `T`-invariant `C¹` vector field `X` preserves
`T = ∂₀`-invariance on stationary cylinders. -/
private lemma lieDeriv04_time_indep
    {W : Set Vec3} (hW : IsOpen W)
    {X : VecField4}
    (hX_cd : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun x => X x μ) (stationaryCylinder4 W))
    (hX_time : ∀ q ∈ W, ∀ t : ℝ, X (spacetimePoint4 t q) = X (spacetimePoint4 0 q))
    {k : ℕ} {V : Tensor04 k}
    (hV_cd : ∀ α : Fin k → Fin 4, ContDiffOn ℝ 1 (fun x => V x α) (stationaryCylinder4 W))
    (hV_time : ∀ α : Fin k → Fin 4, ∀ q ∈ W, ∀ t : ℝ,
      V (spacetimePoint4 t q) α = V (spacetimePoint4 0 q) α)
    (α : Fin k → Fin 4) :
    ∀ q ∈ W, ∀ t : ℝ,
      lieDeriv04 X k V (spacetimePoint4 t q) α =
        lieDeriv04 X k V (spacetimePoint4 0 q) α := by
  intro q hq t
  unfold lieDeriv04
  congr 1
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [congr_fun (hX_time q hq t) σ, time_indep_pderiv4 hW (hV_cd α) (hV_time α) σ q hq t]
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [time_indep_pderiv4 hW (hX_cd ρ) (fun q' hq' τ => congr_fun (hX_time q' hq' τ) ρ)
      (α j) q hq t, hV_time _ q hq t]

/-- Schematic smooth linear combination `φ ∈ ℳ(fs)` on `U ⊆ ℝ⁴` (Ionescu–Klainerman,
`J. Amer. Math. Soc.` 26 (2013), Definition 2.5, eq. `(2.7)`): `φ(x) = ∑_m c_m(x) fs_m(x)` for all
`x ∈ U` with `C^∞` coefficient functions `c_m` on `U`. -/
def IsSmoothLinCombOn (U : Set Vec4) {ι : Type*} [Fintype ι]
    (fs : ι → Vec4 → ℝ) (φ : Vec4 → ℝ) : Prop :=
  ∃ c : ι → Vec4 → ℝ,
    (∀ m : ι, ContDiffOn ℝ (⊤ : ℕ∞) (c m) U) ∧
    ∀ x ∈ U, φ x = ∑ m : ι, c m x * fs m x

private lemma IsSmoothLinCombOn.zero {U : Set Vec4} {ι : Type*} [Fintype ι]
    (fs : ι → Vec4 → ℝ) : IsSmoothLinCombOn U fs (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ => contDiffOn_const, fun _ _ => by simp⟩

private lemma IsSmoothLinCombOn.basis {U : Set Vec4} {ι : Type*} [Fintype ι]
    (fs : ι → Vec4 → ℝ) (m₀ : ι) : IsSmoothLinCombOn U fs (fs m₀) := by
  classical
  refine ⟨fun m _ => if m = m₀ then 1 else 0, fun _ => contDiffOn_const, fun x _ => ?_⟩
  simp

private lemma IsSmoothLinCombOn.congr {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ ψ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (heq : ∀ x ∈ U, ψ x = φ x) :
    IsSmoothLinCombOn U fs ψ := by
  rcases hφ with ⟨c, hc, hval⟩
  exact ⟨c, hc, fun x hx => (heq x hx).trans (hval x hx)⟩

private lemma IsSmoothLinCombOn.add {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ ψ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (hψ : IsSmoothLinCombOn U fs ψ) :
    IsSmoothLinCombOn U fs (fun x => φ x + ψ x) := by
  rcases hφ with ⟨c₁, hc₁, hv₁⟩
  rcases hψ with ⟨c₂, hc₂, hv₂⟩
  refine ⟨fun m x => c₁ m x + c₂ m x, fun m => (hc₁ m).add (hc₂ m), fun x hx => ?_⟩
  dsimp only; rw [hv₁ x hx, hv₂ x hx, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

private lemma IsSmoothLinCombOn.neg {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) :
    IsSmoothLinCombOn U fs (fun x => -φ x) := by
  rcases hφ with ⟨c, hc, hv⟩
  refine ⟨fun m x => -c m x, fun m => (hc m).neg, fun x hx => ?_⟩
  dsimp only; rw [hv x hx, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

private lemma IsSmoothLinCombOn.sub {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ ψ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (hψ : IsSmoothLinCombOn U fs ψ) :
    IsSmoothLinCombOn U fs (fun x => φ x - ψ x) := by
  simpa [sub_eq_add_neg] using hφ.add hψ.neg

private lemma IsSmoothLinCombOn.smul_smooth {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {a φ : Vec4 → ℝ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U) (hφ : IsSmoothLinCombOn U fs φ) :
    IsSmoothLinCombOn U fs (fun x => a x * φ x) := by
  rcases hφ with ⟨c, hc, hv⟩
  refine ⟨fun m x => a x * c m x, fun m => ha.mul (hc m), fun x hx => ?_⟩
  dsimp only; rw [hv x hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

private lemma IsSmoothLinCombOn.mul_smooth {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ a : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U) :
    IsSmoothLinCombOn U fs (fun x => φ x * a x) :=
  (hφ.smul_smooth ha).congr fun _ _ => mul_comm _ _

private lemma IsSmoothLinCombOn.sum {U : Set Vec4} {ι κ : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} (S : Finset κ) {Φ : κ → Vec4 → ℝ}
    (hΦ : ∀ k ∈ S, IsSmoothLinCombOn U fs (Φ k)) :
    IsSmoothLinCombOn U fs (fun x => ∑ k ∈ S, Φ k x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsSmoothLinCombOn.zero fs
  | @insert k₀ S hk₀ ih =>
    have h1 := hΦ k₀ (Finset.mem_insert_self k₀ S)
    have h2 := ih (fun k hk => hΦ k (Finset.mem_insert_of_mem hk))
    refine (h1.add h2).congr fun x _ => ?_
    rw [Finset.sum_insert hk₀]

private lemma IsSmoothLinCombOn.map_basis {U : Set Vec4} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂]
    {fs : ι₁ → Vec4 → ℝ} {gs : ι₂ → Vec4 → ℝ} {φ : Vec4 → ℝ}
    (hfg : ∀ m : ι₁, IsSmoothLinCombOn U gs (fs m))
    (hφ : IsSmoothLinCombOn U fs φ) :
    IsSmoothLinCombOn U gs φ := by
  rcases hφ with ⟨c, hc, hv⟩
  refine (IsSmoothLinCombOn.sum Finset.univ (Φ := fun m x => c m x * fs m x)
    fun m _ => (hfg m).smul_smooth (hc m)).congr fun x hx => hv x hx

/-- Differentiating `φ ∈ ℳ(fs)` puts `∂_γ φ` into `ℳ(fs, ∂fs)`. -/
private lemma IsSmoothLinCombOn.pderiv4_jet {U : Set Vec4} (hU : IsOpen U)
    {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ}
    (hfs_diff : ∀ m : ι, DifferentiableOn ℝ (fs m) U)
    {φ : Vec4 → ℝ} (hφ : IsSmoothLinCombOn U fs φ) (γ : Fin 4) :
    IsSmoothLinCombOn U
      (fun p : ι × Option (Fin 4) =>
        match p.2 with
        | none => fs p.1
        | some μ => pderiv4 μ (fs p.1))
      (pderiv4 γ φ) := by
  let gs : ι × Option (Fin 4) → Vec4 → ℝ := fun p =>
    match p.2 with
    | none => fs p.1
    | some μ => pderiv4 μ (fs p.1)
  rcases hφ with ⟨c, hc, hv⟩
  have hterm : ∀ m : ι, IsSmoothLinCombOn U gs (fun x =>
      pderiv4 γ (c m) x * fs m x + c m x * pderiv4 γ (fs m) x) := by
    intro m
    have h1 : IsSmoothLinCombOn U gs (fun x => pderiv4 γ (c m) x * fs m x) :=
      (IsSmoothLinCombOn.basis gs (m, none)).smul_smooth
        (contDiffOn_pderiv4_top γ hU (hc m))
    have h2 : IsSmoothLinCombOn U gs (fun x => c m x * pderiv4 γ (fs m) x) :=
      (IsSmoothLinCombOn.basis gs (m, some γ)).smul_smooth (hc m)
    exact h1.add h2
  refine (IsSmoothLinCombOn.sum Finset.univ (fun m _ => hterm m)).congr fun x hx => ?_
  have hev : φ =ᶠ[nhds x] (fun y => ∑ m : ι, c m y * fs m y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hv y hy
  have hc_d : ∀ m : ι, DifferentiableAt ℝ (c m) x := fun m =>
    (((hc m).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hf_d : ∀ m : ι, DifferentiableAt ℝ (fs m) x := fun m =>
    (hfs_diff m).differentiableAt (hU.mem_nhds hx)
  rw [pderiv4_eq_of_eventuallyEq hev γ,
      pderiv4_sum Finset.univ (fun m _ => (hc_d m).fun_mul (hf_d m)) γ]
  exact Finset.sum_congr rfl fun m _ => pderiv4_mul (hc_d m) (hf_d m) γ

/-- Differentiating a transport relation `L(φ) ∈ ℳ(fs)` once with `∂_γ` yields
`L(∂_γ φ) = ∂_γ(L(φ)) - ∑_ρ (∂_γ L^ρ)(∂_ρ φ) ∈ ℳ(fs, ∂fs, ∂φ)`. -/
lemma KillingTransport.dirDeriv4_pderiv4_comm_vecField
    {U : Set Vec4} (hU : IsOpen U) {L : VecField4} {φ : Vec4 → ℝ}
    (hL_cd : ∀ ρ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => L y ρ) U)
    (hφ_cd : ContDiffOn ℝ 2 φ U)
    {x : Vec4} (hx : x ∈ U) (γ : Fin 4) :
    dirDeriv4 (pderiv4 γ φ) x (L x) =
      pderiv4 γ (fun y => dirDeriv4 φ y (L y)) x -
        ∑ ρ : Fin 4, pderiv4 γ (fun y => L y ρ) x * pderiv4 ρ φ x := by
  unfold dirDeriv4
  have hL_d : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun y => L y ρ) x := fun ρ =>
    (((hL_cd ρ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hφ2 : ContDiffAt ℝ 2 φ x := hφ_cd.contDiffAt (hU.mem_nhds hx)
  have hdφ_d : ∀ ρ : Fin 4, DifferentiableAt ℝ (pderiv4 ρ φ) x := fun ρ =>
    (contDiffAt_pderiv4 ρ hφ2 (n := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [pderiv4_sum Finset.univ (fun ρ _ => (hL_d ρ).fun_mul (hdφ_d ρ)) γ]
  have hexp : (∑ ρ : Fin 4, pderiv4 γ (fun y => L y ρ * pderiv4 ρ φ y) x) =
      (∑ ρ : Fin 4, pderiv4 γ (fun y => L y ρ) x * pderiv4 ρ φ x) +
      (∑ ρ : Fin 4, L x ρ * pderiv4 ρ (pderiv4 γ φ) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_mul (hL_d ρ) (hdφ_d ρ) γ, pderiv4_comm γ ρ hφ2]
  linarith

/-- Uniform `L^∞` coefficient bound on any compact subset `K ⊆ U` for `φ ∈ IsSmoothLinCombOn U fs`:
`|φ(x)| ≤ C * ∑_m |fs_m(x)|` for all `x ∈ K`. -/
private lemma IsSmoothLinCombOn.abs_le_on_compact
    {U K : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ : Vec4 → ℝ}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hφ : IsSmoothLinCombOn U fs φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |φ x| ≤ C * ∑ m : ι, |fs m x| := by
  rcases hφ with ⟨c, hc, hv⟩
  by_cases hKne : K.Nonempty
  · let C_fn : Vec4 → ℝ := fun x => ∑ m : ι, |c m x|
    have hC_cont : ContinuousOn C_fn K :=
      continuousOn_finsetSum Finset.univ fun m _ =>
        ((hc m).continuousOn.mono hKU).abs
    obtain ⟨x_max, hx_max_K, hx_max⟩ := hK.exists_isMaxOn hKne hC_cont
    refine ⟨max 0 (C_fn x_max), le_max_left _ _, fun x hx => ?_⟩
    rw [hv x (hKU hx)]
    calc
      |∑ m : ι, c m x * fs m x|
          ≤ ∑ m : ι, |c m x * fs m x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : ι, |c m x| * |fs m x| :=
          Finset.sum_congr rfl fun m _ => abs_mul _ _
      _ ≤ ∑ m : ι, max 0 (C_fn x_max) * |fs m x| := by
          refine Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hm_le : |c m x| ≤ C_fn x :=
            Finset.single_le_sum (fun m' _ => abs_nonneg (c m' x)) (Finset.mem_univ m)
          exact le_trans (le_trans hm_le (hx_max hx)) (le_max_right _ _)
      _ = max 0 (C_fn x_max) * ∑ m : ι, |fs m x| := (Finset.mul_sum _ _ _).symm
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨0, le_rfl, fun x hx => by rw [hKne] at hx; exact False.elim hx⟩

/-- Covariant directional derivative identity for the contraction `∑_β L^β v_β` of a `C¹` vector
field `L` with a `C¹` `(0, 1)` tensor `v`. -/
lemma KillingTransport.dirDeriv4_contract_vec_tensor1
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {L : VecField4} {v : Tensor04 1}
    (hL : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => L y μ) U)
    (hv : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ 1 (fun y => v y γ) U)
    {x : Vec4} (hx : x ∈ U) :
    dirDeriv4 (fun y => ∑ β : Fin 4, L y β * v y ![β]) x (L x) =
      (∑ β : Fin 4, covDerivVec4 g L L x β * v x ![β]) +
      (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 1 v x ![μ, β]) := by
  have hU := hg.open_domain
  have hL_d : ∀ β : Fin 4, DifferentiableAt ℝ (fun y => L y β) x := fun β =>
    ((hL β).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hv_d : ∀ β : Fin 4, DifferentiableAt ℝ (fun y => v y ![β]) x := fun β =>
    ((hv ![β]).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  unfold dirDeriv4 covDerivVec4 covDerivAlongVec4
  have hd_sum : ∀ μ : Fin 4,
      pderiv4 μ (fun y => ∑ β : Fin 4, L y β * v y ![β]) x =
        ∑ β : Fin 4, (pderiv4 μ (fun y => L y β) x * v x ![β] +
          L x β * pderiv4 μ (fun y => v y ![β]) x) := by
    intro μ
    rw [pderiv4_sum Finset.univ (fun β _ => (hL_d β).fun_mul (hv_d β)) μ]
    exact Finset.sum_congr rfl fun β _ => pderiv4_mul (hL_d β) (hv_d β) μ
  have hcov : ∀ μ β : Fin 4,
      covDeriv04 g 1 v x ![μ, β] =
        pderiv4 μ (fun y => v y ![β]) x -
          ∑ τ : Fin 4, christoffel4 g x τ μ β * v x ![τ] := by
    intro μ β
    have hc : (![μ, β] : Fin 2 → Fin 4) = Fin.cons μ ![β] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_one]
    have hu : ∀ τ : Fin 4, Function.update (![β] : Fin 1 → Fin 4) 0 τ = ![τ] := by
      intro τ; ext i; fin_cases i; simp
    simp_rw [Matrix.cons_val_zero, hu]
  simp_rw [hd_sum, hcov]
  simp only [Fin.sum_univ_four]; ring

/-- Covariant directional derivative identity for the contraction `u_α(y) = ∑_β L^β(y) T_{αβ}(y)`
of a `C¹` vector field `L` with a `C¹` `(0, 2)` tensor `T`. -/
lemma KillingTransport.dirDeriv4_contract_vec_tensor2
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {L : VecField4} {T : Tensor04 2}
    (hL : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => L y μ) U)
    (hT : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ 1 (fun y => T y γ) U)
    {x : Vec4} (hx : x ∈ U) (α : Fin 4) :
    dirDeriv4 (fun y => ∑ β : Fin 4, L y β * T y ![α, β]) x (L x) -
      ∑ τ : Fin 4, (∑ μ : Fin 4, L x μ * christoffel4 g x τ μ α) *
        (∑ β : Fin 4, L x β * T x ![τ, β]) =
      (∑ β : Fin 4, covDerivVec4 g L L x β * T x ![α, β]) +
      (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 2 T x ![μ, α, β]) := by
  have hU := hg.open_domain
  have hL_d : ∀ β : Fin 4, DifferentiableAt ℝ (fun y => L y β) x := fun β =>
    ((hL β).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hT_d : ∀ p q : Fin 4, DifferentiableAt ℝ (fun y => T y ![p, q]) x := fun p q =>
    ((hT ![p, q]).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  unfold dirDeriv4 covDerivVec4 covDerivAlongVec4
  have hd_sum : ∀ μ : Fin 4,
      pderiv4 μ (fun y => ∑ β : Fin 4, L y β * T y ![α, β]) x =
        ∑ β : Fin 4, (pderiv4 μ (fun y => L y β) x * T x ![α, β] +
          L x β * pderiv4 μ (fun y => T y ![α, β]) x) := by
    intro μ
    rw [pderiv4_sum Finset.univ (fun β _ => (hL_d β).fun_mul (hT_d α β)) μ]
    exact Finset.sum_congr rfl fun β _ => pderiv4_mul (hL_d β) (hT_d α β) μ
  have hcov : ∀ μ β : Fin 4,
      covDeriv04 g 2 T x ![μ, α, β] =
        pderiv4 μ (fun y => T y ![α, β]) x -
          ∑ τ : Fin 4, (christoffel4 g x τ μ α * T x ![τ, β] +
            christoffel4 g x τ μ β * T x ![α, τ]) := by
    intro μ β
    have hc : (![μ, α, β] : Fin 3 → Fin 4) = Fin.cons μ ![α, β] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 0 τ = ![τ, β] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 1 τ = ![α, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1, ← Finset.sum_add_distrib]
  simp_rw [hd_sum, hcov]
  simp only [Fin.sum_univ_four]; ring

/-- Covariant Leibniz rule for `∂_α (∑_{μ, β} L^μ L^β S_{μβ})`. -/
lemma KillingTransport.pderiv4_double_contract_vec_tensor2
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {L : VecField4} {S : Tensor04 2}
    (hL : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => L y μ) U)
    (hS : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ 1 (fun y => S y γ) U)
    {x : Vec4} (hx : x ∈ U) (α : Fin 4) :
    pderiv4 α (fun y => ∑ μ : Fin 4, ∑ β : Fin 4, L y μ * L y β * S y ![μ, β]) x =
      ∑ μ : Fin 4, ∑ β : Fin 4,
        (covDerivVecSlot4 g L x μ α * L x β * S x ![μ, β] +
         L x μ * covDerivVecSlot4 g L x β α * S x ![μ, β] +
         L x μ * L x β * covDeriv04 g 2 S x ![α, μ, β]) := by
  have hU := hg.open_domain
  have hL_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => L y μ) x := fun μ =>
    ((hL μ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hS_d : ∀ μ β : Fin 4, DifferentiableAt ℝ (fun y => S y ![μ, β]) x := fun μ β =>
    ((hS ![μ, β]).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  rw [pderiv4_sum Finset.univ (fun μ _ => DifferentiableAt.fun_sum fun β _ =>
      ((hL_d μ).fun_mul (hL_d β)).fun_mul (hS_d μ β)) α]
  have hinner : ∀ μ : Fin 4,
      pderiv4 α (fun y => ∑ β : Fin 4, L y μ * L y β * S y ![μ, β]) x =
        ∑ β : Fin 4,
          ((pderiv4 α (fun y => L y μ) x * L x β + L x μ * pderiv4 α (fun y => L y β) x) *
              S x ![μ, β] +
           L x μ * L x β * pderiv4 α (fun y => S y ![μ, β]) x) := by
    intro μ
    rw [pderiv4_sum Finset.univ (fun β _ => ((hL_d μ).fun_mul (hL_d β)).fun_mul (hS_d μ β)) α]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [pderiv4_mul ((hL_d μ).fun_mul (hL_d β)) (hS_d μ β) α,
        pderiv4_mul (hL_d μ) (hL_d β) α]
  have hcov : ∀ μ β : Fin 4,
      covDeriv04 g 2 S x ![α, μ, β] =
        pderiv4 α (fun y => S y ![μ, β]) x -
          ∑ τ : Fin 4, (christoffel4 g x τ α μ * S x ![τ, β] +
            christoffel4 g x τ α β * S x ![μ, τ]) := by
    intro μ β
    have hc : (![α, μ, β] : Fin 3 → Fin 4) = Fin.cons α ![μ, β] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, Function.update (![μ, β] : Fin 2 → Fin 4) 0 τ = ![τ, β] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![μ, β] : Fin 2 → Fin 4) 1 τ = ![μ, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1, ← Finset.sum_add_distrib]
  simp_rw [hinner, hcov]
  unfold covDerivVecSlot4
  simp only [Fin.sum_univ_four]; ring

/-- **Ionescu–Klainerman Lemma 2.6** (`J. Amer. Math. Soc.` 26 (2013), eqs. `(2.8)`, `(2.10)`,
`(2.11)`): along the `T`-invariant transverse geodesic flowbox `W_loc`, the Jacobi extension
`Z_ext` and auxiliary skew 2-form `ω_skew` satisfy
`L^α L^β (D_α Z_ext)_β = 0`, `L^β π_{αβ} = 0`, and `L^β ω_skew_{αβ} = 0` everywhere on
`stationaryCylinder4 W_loc`. -/
private lemma ik_lemma_2_6_orthogonality
    {W_amb V_f W_neg W_loc : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hW_loc : IsOpen W_loc)
    (hV_f_sub : V_f ⊆ W_amb) (hW_loc_sub : W_loc ⊆ V_f)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg L Z_ext : VecField4} {ω_skew : Sym2Field4}
    (hZ_kill : IsKillingField4 Z_neg g (stationaryCylinder4 W_neg))
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W_loc))
    (hZ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext x μ) (stationaryCylinder4 W_loc))
    (hω_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ω_skew x α β) (stationaryCylinder4 W_loc))
    (hL_time : ∀ q ∈ W_loc, ∀ t : ℝ, L (spacetimePoint4 t q) = L (spacetimePoint4 0 q))
    (hZ_time : ∀ q ∈ W_loc, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q))
    (hω_time : ∀ q ∈ W_loc, ∀ t : ℝ, ∀ α β : Fin 4,
      ω_skew (spacetimePoint4 t q) α β = ω_skew (spacetimePoint4 0 q) α β)
    (hL_geod : ∀ x ∈ stationaryCylinder4 W_loc, covDerivVec4 g L L x = 0)
    (hZ_agree : ∀ x ∈ stationaryCylinder4 W_loc,
      f x < f (spacetimePoint4 0 q₀) → Z_ext x = Z_neg x)
    (hω_agree : ∀ x ∈ stationaryCylinder4 W_loc,
      f x < f (spacetimePoint4 0 q₀) → ∀ α β : Fin 4, ω_skew x α β = 0)
    (hZ_jacobi : ∀ x ∈ stationaryCylinder4 W_loc, ∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDeriv2Covec4 g Z_ext x α β μ =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
          L x α * L x β * riemannLow4 g x μ β α ρ * Z_ext x ρ)
    (hω_transport : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
      covDerivSym2Along4 g (L x) ω_skew x α β =
        ∑ ρ : Fin 4,
          (lieDerivMetric4 Z_ext g x α ρ * covDerivVecSlot4 g L x ρ β -
           lieDerivMetric4 Z_ext g x β ρ * covDerivVecSlot4 g L x ρ α))
    (htransport_zero : ∀ (m : ℕ) (u : Fin m → Vec4 → ℝ) (A : Vec4 → Fin m → Fin m → ℝ),
      (∀ i : Fin m, DifferentiableOn ℝ (u i) (stationaryCylinder4 W_loc)) →
      (∀ i : Fin m, ∀ q ∈ W_loc, ∀ t : ℝ,
        u i (spacetimePoint4 t q) = u i (spacetimePoint4 0 q)) →
      (∀ i j : Fin m, ContinuousOn (fun x => A x i j) (stationaryCylinder4 W_loc)) →
      (∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) → ∀ i : Fin m, u i x = 0) →
      (∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin m,
        dirDeriv4 (u i) x (L x) = ∑ j : Fin m, A x i j * u j x) →
      ∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin m, u i x = 0) :
    (∀ x ∈ stationaryCylinder4 W_loc,
      ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDerivCovec4 g Z_ext x α β = 0) ∧
    (∀ x ∈ stationaryCylinder4 W_loc, ∀ α : Fin 4,
      ∑ β : Fin 4, L x β * lieDerivMetric4 Z_ext g x α β = 0) ∧
    (∀ x ∈ stationaryCylinder4 W_loc, ∀ α : Fin 4,
      ∑ β : Fin 4, L x β * ω_skew x α β = 0) := by
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  let U_loc : Set Vec4 := stationaryCylinder4 W_loc
  have hU_loc : IsOpen U_loc := isOpen_stationaryCylinder4 hW_loc
  have hU_amb : IsOpen (stationaryCylinder4 W_amb) := isOpen_stationaryCylinder4 hW_amb
  have hU_Vf : IsOpen (stationaryCylinder4 V_f) := isOpen_stationaryCylinder4 hV_f
  have hW_loc_amb : W_loc ⊆ W_amb := hW_loc_sub.trans hV_f_sub
  have hU_sub_amb : U_loc ⊆ stationaryCylinder4 W_amb := stationaryCylinder4_mono hW_loc_amb
  have hg_loc : IsSmoothLorentzianMetric4 g U_loc :=
    ⟨hU_loc, fun μ ν => (hg.smooth μ ν).mono hU_sub_amb,
     fun x hx => hg.lorentzian x (hU_sub_amb hx)⟩
  have hdet_loc : ∀ x ∈ U_loc, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg_loc.lorentzian x hx).det_neg
  obtain ⟨hg_time, _, hchris_time, _⟩ := stationary_metric_jets_time_indep hW_amb hg hT_kill
  have hf_time : ∀ q ∈ V_f, ∀ t : ℝ, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q) :=
    fun q hq t => scalar_spacetimePoint4_eq_of_stationary hV_f (hf_cd.of_le (by simp)) hf_stat hq t
  -- Vanishing of `π = lieDerivMetric4 Z_ext g` on `{x ∈ U_loc | f x < f p₀}`
  have hπ_sub_zero : ∀ x ∈ U_loc, f x < f p₀ → ∀ α β : Fin 4,
      lieDerivMetric4 Z_ext g x α β = 0 := by
    intro x hx hfx α β
    have hq_Vf : spatialProj4 x ∈ V_f := hW_loc_sub hx
    have hf_cont_x : ContinuousAt f x :=
      hf_cd.continuousOn.continuousAt
        (hU_Vf.mem_nhds (by simpa [stationaryCylinder4] using hq_Vf))
    have hev_sub : Z_ext =ᶠ[nhds x] Z_neg := by
      filter_upwards [hU_loc.mem_nhds hx,
        hf_cont_x.preimage_mem_nhds (isOpen_Iio.mem_nhds hfx)] with z hz1 hz2
      exact hZ_agree z hz1 hz2
    have hx_Wneg : x ∈ stationaryCylinder4 W_neg := by
      have hf0_lt : f (spacetimePoint4 0 (spatialProj4 x)) < f p₀ := by
        rw [← hf_time (spatialProj4 x) hq_Vf (x 0), spacetimePoint4_eta]; exact hfx
      exact hsub_neg (spatialProj4 x) hq_Vf hf0_lt
    have hdZ : ∀ μ ρ : Fin 4,
        pderiv4 μ (fun y => Z_ext y ρ) x = pderiv4 μ (fun y => Z_neg y ρ) x :=
      fun μ ρ => pderiv4_eq_of_eventuallyEq (hev_sub.fun_comp (fun v : Vec4 => v ρ)) μ
    unfold lieDerivMetric4
    simp_rw [hZ_agree x hx hfx, hdZ]
    exact hZ_kill.killing x hx_Wneg α β
  -- `Z_cov` as a `(0, 1)` tensor, its `covDeriv04` identifications, smoothness, and `T`-invariance
  let Z_cov : Tensor04 1 := fun y idx => covectorLower4 g Z_ext y (idx 0)
  have hZ_cov_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z_cov y γ) U_loc := by
    intro γ; dsimp [Z_cov]; unfold covectorLower4
    exact ContDiffOn.sum fun μ _ => (hg_loc.smooth (γ 0) μ).mul (hZ_cd μ)
  have hZ_cov_time : ∀ γ : Fin 1 → Fin 4, ∀ q ∈ W_loc, ∀ t : ℝ,
      Z_cov (spacetimePoint4 t q) γ = Z_cov (spacetimePoint4 0 q) γ := by
    intro γ q hq t; dsimp [Z_cov]; unfold covectorLower4
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hg_time q (hW_loc_amb hq) t, congr_fun (hZ_time q hq t) μ]
  have hDZ_cd : ∀ γ : Fin 2 → Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv04 g 1 Z_cov y γ) U_loc :=
    contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc hZ_cov_cd
  have hDZ_time : ∀ γ : Fin 2 → Fin 4, ∀ q ∈ W_loc, ∀ t : ℝ,
      covDeriv04 g 1 Z_cov (spacetimePoint4 t q) γ =
        covDeriv04 g 1 Z_cov (spacetimePoint4 0 q) γ :=
    covDeriv04_time_indep hW_amb hW_loc hW_loc_amb hg hT_kill
      (fun γ => (hZ_cov_cd γ).of_le (by simp)) hZ_cov_time
  have hDZ_eq : ∀ y : Vec4, ∀ α β : Fin 4,
      covDeriv04 g 1 Z_cov y ![α, β] = covDerivCovec4 g Z_ext y α β := by
    intro y α β
    have hc : (![α, β] : Fin 2 → Fin 4) = Fin.cons α ![β] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_one]
    have hu : ∀ τ : Fin 4, Function.update (![β] : Fin 1 → Fin 4) 0 τ = ![τ] := by
      intro τ; ext i; fin_cases i; simp
    simp_rw [Matrix.cons_val_zero, hu]; rfl
  have hDDZ_eq : ∀ y : Vec4, ∀ μ α β : Fin 4,
      covDeriv04 g 2 (covDeriv04 g 1 Z_cov) y ![μ, α, β] = covDeriv2Covec4 g Z_ext y μ α β := by
    intro y μ α β
    have hc : (![μ, α, β] : Fin 3 → Fin 4) = Fin.cons μ ![α, β] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 0 τ = ![τ, β] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 1 τ = ![α, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1, hDZ_eq, ← Finset.sum_add_distrib]; rfl
  have hπ_eq_DZ : ∀ x ∈ U_loc, ∀ α β : Fin 4,
      lieDerivMetric4 Z_ext g x α β =
        covDeriv04 g 1 Z_cov x ![α, β] + covDeriv04 g 1 Z_cov x ![β, α] := by
    intro x hx α β
    rw [hDZ_eq, hDZ_eq]
    exact (covDerivCovec4_add_swap_eq_lieDerivMetric4 hg_loc
      (fun μ => (hZ_cd μ).of_le (by simp)) hx α β).symm
  -- Step 1 (`(2.11)`): `V_scal(x) = ∑_{α, β} L^α L^β (D_α Z)_β = 0` on `U_loc`
  let w_cov : Tensor04 1 := fun y idx =>
    ∑ β : Fin 4, L y β * covDeriv04 g 1 Z_cov y ![idx 0, β]
  have hw_cov_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => w_cov y γ) U_loc := by
    intro γ; dsimp [w_cov]
    exact ContDiffOn.sum fun β _ => (hL_cd β).mul (hDZ_cd ![γ 0, β])
  let V_scal : Vec4 → ℝ := fun y => ∑ α : Fin 4, L y α * w_cov y ![α]
  have hV_scal_eq : ∀ y : Vec4,
      V_scal y = ∑ α : Fin 4, ∑ β : Fin 4, L y α * L y β * covDerivCovec4 g Z_ext y α β := by
    intro y; dsimp [V_scal, w_cov]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [hDZ_eq]; ring
  have hV_scal_cd : ContDiffOn ℝ (⊤ : ℕ∞) V_scal U_loc :=
    ContDiffOn.sum fun α _ => (hL_cd α).mul (hw_cov_cd ![α])
  have hV_scal_time : ∀ q ∈ W_loc, ∀ t : ℝ,
      V_scal (spacetimePoint4 t q) = V_scal (spacetimePoint4 0 q) := by
    intro q hq t; dsimp [V_scal, w_cov]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [congr_fun (hL_time q hq t) α]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [congr_fun (hL_time q hq t) β, hDZ_time ![α, β] q hq t]
  have hV_scal_sub : ∀ x ∈ U_loc, f x < f p₀ → V_scal x = 0 := by
    intro x hx hfx
    have h2 : 2 * V_scal x =
        ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * lieDerivMetric4 Z_ext g x α β := by
      simp_rw [hπ_eq_DZ x hx, hDZ_eq]
      rw [hV_scal_eq]
      simp only [Fin.sum_univ_four]; ring
    have hsum0 : ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * lieDerivMetric4 Z_ext g x α β = 0 :=
      Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => by
        rw [hπ_sub_zero x hx hfx α β, mul_zero]
    linarith
  have hV_scal_ode : ∀ x ∈ U_loc, dirDeriv4 V_scal x (L x) = 0 := by
    intro x hx
    have h1 := dirDeriv4_contract_vec_tensor1 hg_loc
      (fun μ => (hL_cd μ).of_le (by simp))
      (fun γ => (hw_cov_cd γ).of_le (by simp)) hx
    change dirDeriv4 V_scal x (L x) = _ at h1
    rw [h1]
    have hgeod0 : ∑ β : Fin 4, covDerivVec4 g L L x β * w_cov x ![β] = 0 :=
      Finset.sum_eq_zero fun β _ => by simp [congr_fun (hL_geod x hx) β]
    rw [hgeod0, zero_add]
    have h2 : (∑ μ : Fin 4, ∑ α : Fin 4, L x μ * L x α * covDeriv04 g 1 w_cov x ![μ, α]) =
        ∑ α : Fin 4, L x α *
          ((∑ β : Fin 4, covDerivVec4 g L L x β * covDeriv04 g 1 Z_cov x ![α, β]) +
           (∑ μ : Fin 4, ∑ β : Fin 4,
              L x μ * L x β * covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![μ, α, β])) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hα := dirDeriv4_contract_vec_tensor2 hg_loc
        (fun μ => (hL_cd μ).of_le (by simp))
        (fun γ => (hDZ_cd γ).of_le (by simp)) hx α
      have hcov_w : (∑ μ : Fin 4, L x μ * covDeriv04 g 1 w_cov x ![μ, α]) =
          dirDeriv4 (fun y => ∑ β : Fin 4, L y β * covDeriv04 g 1 Z_cov y ![α, β]) x (L x) -
            ∑ τ : Fin 4, (∑ μ : Fin 4, L x μ * christoffel4 g x τ μ α) *
              (∑ β : Fin 4, L x β * covDeriv04 g 1 Z_cov x ![τ, β]) := by
        unfold dirDeriv4
        have hcw : ∀ μ : Fin 4, covDeriv04 g 1 w_cov x ![μ, α] =
            pderiv4 μ (fun y => ∑ β : Fin 4, L y β * covDeriv04 g 1 Z_cov y ![α, β]) x -
              ∑ τ : Fin 4, christoffel4 g x τ μ α *
                (∑ β : Fin 4, L x β * covDeriv04 g 1 Z_cov x ![τ, β]) := by
          intro μ
          have hc : (![μ, α] : Fin 2 → Fin 4) = Fin.cons μ ![α] := by ext i; fin_cases i <;> rfl
          rw [hc, covDeriv04_cons, Fin.sum_univ_one]
          have hu : ∀ τ : Fin 4, Function.update (![α] : Fin 1 → Fin 4) 0 τ = ![τ] := by
            intro τ; ext i; fin_cases i; simp
          simp_rw [Matrix.cons_val_zero, hu]; rfl
        simp_rw [hcw]; simp only [Fin.sum_univ_four]; ring
      have hmul : (∑ μ : Fin 4, L x μ * L x α * covDeriv04 g 1 w_cov x ![μ, α]) =
          L x α * ∑ μ : Fin 4, L x μ * covDeriv04 g 1 w_cov x ![μ, α] := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => by ring
      rw [hmul, hcov_w, hα]
    rw [h2]
    have hgeod2 : ∀ α : Fin 4,
        ∑ β : Fin 4, covDerivVec4 g L L x β * covDeriv04 g 1 Z_cov x ![α, β] = 0 :=
      fun α => Finset.sum_eq_zero fun β _ => by simp [congr_fun (hL_geod x hx) β]
    simp_rw [hgeod2, zero_add, hDDZ_eq]
    have hswap : (∑ α : Fin 4, L x α *
        ∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv2Covec4 g Z_ext x μ α β) =
        ∑ β : Fin 4, L x β *
          ∑ μ : Fin 4, ∑ α : Fin 4, L x μ * L x α * covDeriv2Covec4 g Z_ext x μ α β := by
      simp only [Fin.sum_univ_four]; ring
    rw [hswap]
    simp_rw [hZ_jacobi x hx]
    have hpull : (∑ β : Fin 4, L x β * ∑ μ : Fin 4, ∑ α : Fin 4, ∑ ρ : Fin 4,
        L x μ * L x α * riemannLow4 g x β α μ ρ * Z_ext x ρ) =
        ∑ β : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
          L x β * L x μ * L x α * riemannLow4 g x β α μ ρ * Z_ext x ρ := by
      refine Finset.sum_congr rfl fun β _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ρ _ => by ring
    rw [hpull]
    have hsw : (∑ β : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
        L x β * L x μ * L x α * riemannLow4 g x β α μ ρ * Z_ext x ρ) =
        -(∑ β : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
          L x β * L x μ * L x α * riemannLow4 g x β α μ ρ * Z_ext x ρ) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [riemannLow4_skew12 hg_loc hx β α μ ρ]; ring
    linarith
  have hV_scal_zero : ∀ x ∈ U_loc, V_scal x = 0 := by
    intro x hx
    exact htransport_zero 1 (fun _ => V_scal) (fun _ _ _ => 0)
      (fun _ => hV_scal_cd.differentiableOn (by simp))
      (fun _ => hV_scal_time)
      (fun _ _ => continuousOn_const)
      (fun y hy hfy _ => hV_scal_sub y hy hfy)
      (fun y hy _ => by simp [hV_scal_ode y hy])
      x hx 0
  have h11 : ∀ x ∈ U_loc,
      ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDerivCovec4 g Z_ext x α β = 0 := by
    intro x hx; rw [← hV_scal_eq]; exact hV_scal_zero x hx
  -- Step 2 (`(2.8)`): `v_α(x) = ∑_β L^β π_{αβ}(x) = 0` on `U_loc`
  let π_T : Tensor04 2 := fun y idx => lieDerivMetric4 Z_ext g y (idx 0) (idx 1)
  have hπ_T_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => π_T y γ) U_loc := by
    intro γ
    refine ((hDZ_cd ![γ 0, γ 1]).add (hDZ_cd ![γ 1, γ 0])).congr fun y hy => ?_
    exact hπ_eq_DZ y hy (γ 0) (γ 1)
  have hπ_T_time : ∀ γ : Fin 2 → Fin 4, ∀ q ∈ W_loc, ∀ t : ℝ,
      π_T (spacetimePoint4 t q) γ = π_T (spacetimePoint4 0 q) γ := by
    intro γ q hq t
    have hqt : spacetimePoint4 t q ∈ U_loc := by simpa [U_loc, stationaryCylinder4] using hq
    have hq0 : spacetimePoint4 0 q ∈ U_loc := by simpa [U_loc, stationaryCylinder4] using hq
    dsimp [π_T]
    rw [hπ_eq_DZ _ hqt, hπ_eq_DZ _ hq0, hDZ_time ![γ 0, γ 1] q hq t, hDZ_time ![γ 1, γ 0] q hq t]
  let v_vec : Fin 4 → Vec4 → ℝ := fun α y => ∑ β : Fin 4, L y β * π_T y ![α, β]
  have hv_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (v_vec α) U_loc := fun α =>
    ContDiffOn.sum fun β _ => (hL_cd β).mul (hπ_T_cd ![α, β])
  have hv_time : ∀ α : Fin 4, ∀ q ∈ W_loc, ∀ t : ℝ,
      v_vec α (spacetimePoint4 t q) = v_vec α (spacetimePoint4 0 q) := by
    intro α q hq t; dsimp [v_vec]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [congr_fun (hL_time q hq t) β, hπ_T_time ![α, β] q hq t]
  let A_v : Vec4 → Fin 4 → Fin 4 → ℝ := fun x α τ =>
    (∑ μ : Fin 4, L x μ * christoffel4 g x τ μ α) - covDerivVecSlot4 g L x τ α
  have hA_v_cont : ∀ α τ : Fin 4, ContinuousOn (fun x => A_v x α τ) U_loc := by
    intro α τ; dsimp [A_v]; unfold covDerivVecSlot4
    refine ContDiffOn.continuousOn (𝕜 := ℝ) (n := (⊤ : ℕ∞)) ?_
    refine (ContDiffOn.sum fun μ _ => (hL_cd μ).mul
      (contDiffOn_christoffel4 hU_loc hg_loc.smooth hdet_loc τ μ α)).sub ?_
    exact (contDiffOn_pderiv4_top α hU_loc (hL_cd τ)).add
      (ContDiffOn.sum fun σ _ =>
        (contDiffOn_christoffel4 hU_loc hg_loc.smooth hdet_loc τ α σ).mul (hL_cd σ))
  have hv_ode : ∀ x ∈ U_loc, ∀ α : Fin 4,
      dirDeriv4 (v_vec α) x (L x) = ∑ τ : Fin 4, A_v x α τ * v_vec τ x := by
    intro x hx α
    have hdir := dirDeriv4_contract_vec_tensor2 hg_loc
      (fun μ => (hL_cd μ).of_le (by simp))
      (fun γ => (hπ_T_cd γ).of_le (by simp)) hx α
    change dirDeriv4 (v_vec α) x (L x) - _ = _ at hdir
    have hgeod0 : ∑ β : Fin 4, covDerivVec4 g L L x β * π_T x ![α, β] = 0 :=
      Finset.sum_eq_zero fun β _ => by simp [congr_fun (hL_geod x hx) β]
    rw [hgeod0, zero_add] at hdir
    -- Differentiate `V_scal = 0` on `U_loc` with `∂_α`
    have hdV0 : pderiv4 α (fun y => ∑ μ : Fin 4, ∑ β : Fin 4,
        L y μ * L y β * covDeriv04 g 1 Z_cov y ![μ, β]) x = 0 := by
      have hev : (fun y => ∑ μ : Fin 4, ∑ β : Fin 4,
          L y μ * L y β * covDeriv04 g 1 Z_cov y ![μ, β]) =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [hU_loc.mem_nhds hx] with y hy
        simpa [hDZ_eq] using h11 y hy
      rw [pderiv4_eq_of_eventuallyEq hev α, pderiv4_const]
    rw [pderiv4_double_contract_vec_tensor2 hg_loc
      (fun μ => (hL_cd μ).of_le (by simp))
      (fun γ => (hDZ_cd γ).of_le (by simp)) hx α] at hdV0
    have hDα_DZ :
        (∑ μ : Fin 4, ∑ β : Fin 4,
          L x μ * L x β * covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![α, μ, β]) =
        -∑ τ : Fin 4, covDerivVecSlot4 g L x τ α * v_vec τ x := by
      dsimp [v_vec, π_T]
      simp_rw [hπ_eq_DZ x hx]
      simp only [Fin.sum_univ_four] at hdV0 ⊢
      linarith
    -- Express `covDeriv04 g 2 π_T x ![μ, α, β]` as `(D_μ D_α Z)_β + (D_μ D_β Z)_α`
    have hDπ_split : ∀ μ β : Fin 4,
        covDeriv04 g 2 π_T x ![μ, α, β] =
          covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![μ, α, β] +
          covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![μ, β, α] := by
      intro μ β
      have hc : (![μ, α, β] : Fin 3 → Fin 4) = Fin.cons μ ![α, β] := by ext i; fin_cases i <;> rfl
      have hc' : (![μ, β, α] : Fin 3 → Fin 4) = Fin.cons μ ![β, α] := by ext i; fin_cases i <;> rfl
      rw [hc, covDeriv04_cons, covDeriv04_cons, hc', covDeriv04_cons]
      have hev : (fun y => π_T y ![α, β]) =ᶠ[nhds x]
          (fun y => covDeriv04 g 1 Z_cov y ![α, β] + covDeriv04 g 1 Z_cov y ![β, α]) := by
        filter_upwards [hU_loc.mem_nhds hx] with y hy
        exact hπ_eq_DZ y hy α β
      have hd1 : DifferentiableAt ℝ (fun y => covDeriv04 g 1 Z_cov y ![α, β]) x :=
        (((hDZ_cd ![α, β]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hd2 : DifferentiableAt ℝ (fun y => covDeriv04 g 1 Z_cov y ![β, α]) x :=
        (((hDZ_cd ![β, α]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      rw [pderiv4_eq_of_eventuallyEq hev μ, pderiv4_add hd1 hd2 μ,
          Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have hu0 : ∀ (p q τ : Fin 4), Function.update (![p, q] : Fin 2 → Fin 4) 0 τ = ![τ, q] := by
        intro p q τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ (p q τ : Fin 4), Function.update (![p, q] : Fin 2 → Fin 4) 1 τ = ![p, τ] := by
        intro p q τ; ext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      simp_rw [hu0, hu1]
      dsimp [π_T]
      simp_rw [hπ_eq_DZ x hx]
      simp only [Fin.sum_univ_four]; ring
    -- Apply `covDeriv04_comm` (`k = 1`) to `(D_μ D_α Z)_β - (D_α D_μ Z)_β`
    have hcomm_Z : ∀ μ β : Fin 4,
        covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![μ, α, β] =
          covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![α, μ, β] -
            ∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ := by
      intro μ β
      have hr := covDeriv04_comm hg_loc (fun γ => (hZ_cov_cd γ).of_le (by simp)) hx μ α ![β]
      have hc1 : Fin.cons μ (Fin.cons α ![β]) = ![μ, α, β] := by ext i; fin_cases i <;> rfl
      have hc2 : Fin.cons α (Fin.cons μ ![β]) = ![α, μ, β] := by ext i; fin_cases i <;> rfl
      rw [hc1, hc2, Fin.sum_univ_one] at hr
      have hu : ∀ τ : Fin 4, Function.update (![β] : Fin 1 → Fin 4) 0 τ = ![τ] := by
        intro τ; ext i; fin_cases i; simp
      simp_rw [Matrix.cons_val_zero, hu] at hr
      have hlow : (∑ τ : Fin 4, riemann4 g x τ β μ α * Z_cov x ![τ]) =
          ∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ := by
        dsimp [Z_cov]; unfold covectorLower4 riemannLow4
        have hgs : ∀ τ ρ : Fin 4, g x τ ρ = g x ρ τ := fun τ ρ => by
          have := congr_fun (congr_fun (hg_loc.lorentzian x hx).symm ρ) τ
          simpa [Matrix.transpose_apply] using this
        simp only [Fin.sum_univ_four]
        simp_rw [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3]
        ring
      rw [hlow] at hr; linarith
    have hDπ_sum :
        (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 2 π_T x ![μ, α, β]) =
        -∑ τ : Fin 4, covDerivVecSlot4 g L x τ α * v_vec τ x := by
      simp_rw [hDπ_split, hcomm_Z, hDDZ_eq]
      have hjac := hZ_jacobi x hx α
      have hR_cancel :
          (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β *
            ((-∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ) +
              covDeriv2Covec4 g Z_ext x μ β α)) = 0 := by
        have hsplit_c :
            (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β *
              ((-∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ) +
                covDeriv2Covec4 g Z_ext x μ β α)) =
            -(∑ μ : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
                L x μ * L x β * riemannLow4 g x ρ β μ α * Z_ext x ρ) +
             (∑ μ : Fin 4, ∑ β : Fin 4,
                L x μ * L x β * covDeriv2Covec4 g Z_ext x μ β α) := by
          rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun β _ => ?_
          have hm : L x μ * L x β *
              ((-∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ) +
                covDeriv2Covec4 g Z_ext x μ β α) =
              L x μ * L x β * covDeriv2Covec4 g Z_ext x μ β α -
                (L x μ * L x β) * ∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ := by ring
          rw [hm, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun ρ _ => by ring
        rw [hsplit_c, hjac]
        have hsw_R :
            (∑ μ : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
              L x μ * L x β * riemannLow4 g x ρ β μ α * Z_ext x ρ) =
            (∑ μ : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
              L x μ * L x β * riemannLow4 g x α β μ ρ * Z_ext x ρ) := by
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun β _ =>
            Finset.sum_congr rfl fun ρ _ => ?_
          rw [← riemannLow4_pair_symm hg_loc hx ρ μ β α,
              riemannLow4_skew12 hg_loc hx α β ρ μ, riemannLow4_skew34 g x α β μ ρ]
          ring
        rw [hsw_R]; ring
      have hsplit2 :
          (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β *
            (covDeriv2Covec4 g Z_ext x α μ β -
              ∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ +
              covDeriv2Covec4 g Z_ext x μ β α)) =
          (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv2Covec4 g Z_ext x α μ β) +
          (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β *
            ((-∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ) +
              covDeriv2Covec4 g Z_ext x μ β α)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun β _ => by ring
      simp_rw [hDDZ_eq] at hDα_DZ
      rw [hsplit2, hDα_DZ, hR_cancel, add_zero]
    rw [hDπ_sum] at hdir
    dsimp [A_v, v_vec] at hdir ⊢
    simp only [Fin.sum_univ_four] at hdir ⊢
    linarith
  have hv_zero : ∀ x ∈ U_loc, ∀ α : Fin 4, v_vec α x = 0 :=
    htransport_zero 4 v_vec A_v
      (fun α => (hv_cd α).differentiableOn (by simp))
      hv_time hA_v_cont
      (fun y hy hfy α => Finset.sum_eq_zero fun β _ => by
        dsimp [π_T]; rw [hπ_sub_zero y hy hfy α β, mul_zero])
      hv_ode
  -- Step 3 (`(2.10)` second part): `w_α(x) = ∑_β L^β ω_skew_{αβ}(x) = 0` on `U_loc`
  let ω_T : Tensor04 2 := fun y idx => ω_skew y (idx 0) (idx 1)
  have hω_T_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω_T y γ) U_loc :=
    fun γ => hω_cd (γ 0) (γ 1)
  let w_vec : Fin 4 → Vec4 → ℝ := fun α y => ∑ β : Fin 4, L y β * ω_T y ![α, β]
  have hw_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (w_vec α) U_loc := fun α =>
    ContDiffOn.sum fun β _ => (hL_cd β).mul (hω_T_cd ![α, β])
  have hw_time : ∀ α : Fin 4, ∀ q ∈ W_loc, ∀ t : ℝ,
      w_vec α (spacetimePoint4 t q) = w_vec α (spacetimePoint4 0 q) := by
    intro α q hq t; dsimp [w_vec, ω_T]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [congr_fun (hL_time q hq t) β, hω_time q hq t α β]
  let A_w : Vec4 → Fin 4 → Fin 4 → ℝ := fun x α τ =>
    ∑ μ : Fin 4, L x μ * christoffel4 g x τ μ α
  have hA_w_cont : ∀ α τ : Fin 4, ContinuousOn (fun x => A_w x α τ) U_loc := by
    intro α τ; dsimp [A_w]
    exact (ContDiffOn.sum fun μ _ => (hL_cd μ).mul
      (contDiffOn_christoffel4 hU_loc hg_loc.smooth hdet_loc τ μ α)).continuousOn
  have hw_ode : ∀ x ∈ U_loc, ∀ α : Fin 4,
      dirDeriv4 (w_vec α) x (L x) = ∑ τ : Fin 4, A_w x α τ * w_vec τ x := by
    intro x hx α
    have hdir := dirDeriv4_contract_vec_tensor2 hg_loc
      (fun μ => (hL_cd μ).of_le (by simp))
      (fun γ => (hω_T_cd γ).of_le (by simp)) hx α
    change dirDeriv4 (w_vec α) x (L x) - _ = _ at hdir
    have hgeod0 : ∑ β : Fin 4, covDerivVec4 g L L x β * ω_T x ![α, β] = 0 :=
      Finset.sum_eq_zero fun β _ => by simp [congr_fun (hL_geod x hx) β]
    rw [hgeod0, zero_add] at hdir
    have hDL_ω : (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 2 ω_T x ![μ, α, β]) = 0 := by
      have hcov_ω : ∀ β : Fin 4,
          (∑ μ : Fin 4, L x μ * covDeriv04 g 2 ω_T x ![μ, α, β]) =
            covDerivSym2Along4 g (L x) ω_skew x α β := by
        intro β; unfold covDerivSym2Along4
        have hc : ∀ μ : Fin 4, covDeriv04 g 2 ω_T x ![μ, α, β] =
            pderiv4 μ (fun y => ω_skew y α β) x -
              ∑ τ : Fin 4, (christoffel4 g x τ μ α * ω_skew x τ β +
                christoffel4 g x τ μ β * ω_skew x α τ) := by
          intro μ
          have hcons : (![μ, α, β] : Fin 3 → Fin 4) = Fin.cons μ ![α, β] := by
            ext i; fin_cases i <;> rfl
          rw [hcons, covDeriv04_cons, Fin.sum_univ_two]
          have hu0 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 0 τ = ![τ, β] := by
            intro τ; ext i; fin_cases i <;> simp
          have hu1 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 1 τ = ![α, τ] := by
            intro τ; ext i; fin_cases i <;> simp
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          simp_rw [hu0, hu1, ← Finset.sum_add_distrib]; rfl
        simp_rw [hc]; simp only [Fin.sum_univ_four]; ring
      have hpull : (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 2 ω_T x ![μ, α, β]) =
          ∑ β : Fin 4, L x β * (∑ μ : Fin 4, L x μ * covDeriv04 g 2 ω_T x ![μ, α, β]) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ => by ring
      rw [hpull]
      simp_rw [hcov_ω, hω_transport x hx α]
      have hgeod_slot : ∀ ρ : Fin 4, ∑ β : Fin 4, L x β * covDerivVecSlot4 g L x ρ β = 0 := by
        intro ρ
        have hg0 := congr_fun (hL_geod x hx) ρ
        simp only [Pi.zero_apply] at hg0
        unfold covDerivVec4 covDerivAlongVec4 at hg0
        unfold covDerivVecSlot4
        rw [← hg0]; simp only [Fin.sum_univ_four]; ring
      have hπ_sym : ∀ ρ β : Fin 4,
          lieDerivMetric4 Z_ext g x β ρ = lieDerivMetric4 Z_ext g x ρ β := by
        intro ρ β; rw [hπ_eq_DZ x hx, hπ_eq_DZ x hx]; ring
      have hv_ρ : ∀ ρ : Fin 4, ∑ β : Fin 4, L x β * lieDerivMetric4 Z_ext g x ρ β = 0 :=
        fun ρ => hv_zero x hx ρ
      have hrew : (∑ β : Fin 4, L x β *
          ∑ ρ : Fin 4,
            (lieDerivMetric4 Z_ext g x α ρ * covDerivVecSlot4 g L x ρ β -
             lieDerivMetric4 Z_ext g x β ρ * covDerivVecSlot4 g L x ρ α)) =
          (∑ ρ : Fin 4, lieDerivMetric4 Z_ext g x α ρ *
            (∑ β : Fin 4, L x β * covDerivVecSlot4 g L x ρ β)) -
          (∑ ρ : Fin 4, (∑ β : Fin 4, L x β * lieDerivMetric4 Z_ext g x ρ β) *
            covDerivVecSlot4 g L x ρ α) := by
        simp only [Fin.sum_univ_four]
        simp_rw [hπ_sym 0 1, hπ_sym 0 2, hπ_sym 0 3, hπ_sym 1 2, hπ_sym 1 3, hπ_sym 2 3]
        ring
      rw [hrew]
      simp_rw [hgeod_slot, hv_ρ]; simp
    rw [hDL_ω] at hdir
    dsimp [A_w, w_vec] at hdir ⊢
    linarith
  have hw_zero : ∀ x ∈ U_loc, ∀ α : Fin 4, w_vec α x = 0 :=
    htransport_zero 4 w_vec A_w
      (fun α => (hw_cd α).differentiableOn (by simp))
      hw_time hA_w_cont
      (fun y hy hfy α => Finset.sum_eq_zero fun β _ => by
        dsimp [ω_T]; rw [hω_agree y hy hfy α β, mul_zero])
      hw_ode
  exact ⟨h11, hv_zero, hw_zero⟩

/-! #### Definitions of `π, B, Ḃ, P, W`, covariant Lie/trace identities, and Ionescu–Klainerman Lemma 2.8 -/

/-- Deformation tensor `π^{(Z)}_{αβ} = (ℒ_Z g)_{αβ}` as a `Tensor04 2`. -/
def ikPi4 (g : Sym2Field4) (Z : VecField4) : Tensor04 2 :=
  fun x idx => lieDerivMetric4 Z g x (idx 0) (idx 1)

/-- Modified deformation 2-tensor `B_{αβ} = ½ (π_{αβ} + ω_{αβ})` (Ionescu–Klainerman 2013, Def. 2.3). -/
def ikB4 (g : Sym2Field4) (Z : VecField4) (ω_skew : Sym2Field4) : Tensor04 2 :=
  fun x idx => (1 / 2 : ℝ) * (lieDerivMetric4 Z g x (idx 0) (idx 1) + ω_skew x (idx 0) (idx 1))

/-- Geodesic directional derivative `Ḃ_{αβ} = L^ρ (D_ρ B)_{αβ}` (Ionescu–Klainerman 2013, Def. 2.3). -/
def ikBdot4 (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) : Tensor04 2 :=
  fun x idx => ∑ ρ : Fin 4, L x ρ * covDeriv04 g 2 (ikB4 g Z ω_skew) x (Fin.cons ρ idx)

/-- Auxiliary 3-tensor `P_{αβμ} = (D_α π)_{βμ} - (D_β π)_{αμ} - (D_μ ω)_{αβ}`
(Ionescu–Klainerman 2013, Def. 2.3). -/
def ikP4 (g : Sym2Field4) (Z : VecField4) (ω_skew : Sym2Field4) : Tensor04 3 :=
  fun x idx =>
    covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons (idx 0) ![idx 1, idx 2]) -
    covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons (idx 1) ![idx 0, idx 2]) -
    covDeriv04 g 2 (fun y i => ω_skew y (i 0) (i 1)) x (Fin.cons (idx 2) ![idx 0, idx 1])

/-- Tensorial action `(B ⊙ R)_{αβγδ} = B_α^λ R_{λβγδ} + B_β^λ R_{αλγδ} + B_γ^λ R_{αβλδ} + B_δ^λ R_{αβγλ}`
where `B_u^λ = ∑_σ g^{σλ} B_{uσ}` (Ionescu–Klainerman 2013, §2.1). -/
def boxProdR4 (g : Sym2Field4) (B : Tensor04 2) : Tensor04 4 :=
  fun x idx =>
    ∑ σ : Fin 4, ∑ τ : Fin 4, (g x)⁻¹ σ τ *
      (B x ![idx 0, σ] * riemannLow4 g x τ (idx 1) (idx 2) (idx 3) +
       B x ![idx 1, σ] * riemannLow4 g x (idx 0) τ (idx 2) (idx 3) +
       B x ![idx 2, σ] * riemannLow4 g x (idx 0) (idx 1) τ (idx 3) +
       B x ![idx 3, σ] * riemannLow4 g x (idx 0) (idx 1) (idx 2) τ)

/-- Modified curvature Lie derivative `W = ℒ_Z R - B ⊙ R` (Ionescu–Klainerman 2013, Prop. 2.1 & Def. 2.3). -/
def ikW4 (g : Sym2Field4) (Z : VecField4) (ω_skew : Sym2Field4) : Tensor04 4 :=
  fun x idx => lieDeriv04 Z 4 (riemannTensor04 g) x idx - boxProdR4 g (ikB4 g Z ω_skew) x idx

/-- Recovery of `π` and `ω_skew` from `B = ½(π + ω_skew)` when `g` is symmetric and `ω_skew` is skew. -/
lemma KillingTransport.ikPi4_and_omega_from_ikB4
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} {ω_skew : Sym2Field4}
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β)
    {x : Vec4} (hx : x ∈ U) (α β : Fin 4) :
    lieDerivMetric4 Z g x α β = ikB4 g Z ω_skew x ![α, β] + ikB4 g Z ω_skew x ![β, α] ∧
    ω_skew x α β = ikB4 g Z ω_skew x ![α, β] - ikB4 g Z ω_skew x ![β, α] := by
  have hπ_sym : lieDerivMetric4 Z g x β α = lieDerivMetric4 Z g x α β := by
    unfold lieDerivMetric4
    have hgs : ∀ p q : Fin 4, g x p q = g x q p := fun p q => by
      have := congr_fun (congr_fun (hg.lorentzian x hx).symm q) p
      simpa [Matrix.transpose_apply] using this
    have hdg : pderiv4 0 (fun y => g y β α) x = pderiv4 0 (fun y => g y α β) x ∧
        pderiv4 1 (fun y => g y β α) x = pderiv4 1 (fun y => g y α β) x ∧
        pderiv4 2 (fun y => g y β α) x = pderiv4 2 (fun y => g y α β) x ∧
        pderiv4 3 (fun y => g y β α) x = pderiv4 3 (fun y => g y α β) x := by
      have hev : (fun y => g y β α) =ᶠ[nhds x] (fun y => g y α β) := by
        filter_upwards [hg.open_domain.mem_nhds hx] with y hy
        have := congr_fun (congr_fun (hg.lorentzian y hy).symm α) β
        simpa [Matrix.transpose_apply] using this
      exact ⟨pderiv4_eq_of_eventuallyEq hev 0, pderiv4_eq_of_eventuallyEq hev 1,
             pderiv4_eq_of_eventuallyEq hev 2, pderiv4_eq_of_eventuallyEq hev 3⟩
    simp only [Fin.sum_univ_four]
    rw [hdg.1, hdg.2.1, hdg.2.2.1, hdg.2.2.2]
    simp_rw [hgs 0, hgs 1, hgs 2, hgs 3]
    ring
  have hω := hω_skew x hx α β
  unfold ikB4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> linarith

/-- Key algebraic cancellation `Γ^{(Z)}_{αβμ} - (D_β B)_{αμ} = ½ P_{αμβ}` of Ionescu–Klainerman
(`J. Amer. Math. Soc.` 26 (2013), Lemmas 2.4 & 2.8). -/
private lemma deformConnLow4_sub_covDeriv_ikB4
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} {ω_skew : Sym2Field4}
    (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (hω : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω_skew y α β) U)
    {x : Vec4} (hx : x ∈ U) (α β μ : Fin 4) :
    deformConnLow4 g Z x α β μ - covDeriv04 g 2 (ikB4 g Z ω_skew) x ![β, α, μ] =
      (1 / 2 : ℝ) * ikP4 g Z ω_skew x ![α, μ, β] := by
  have hU := hg.open_domain
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun y => lieDerivMetric4 Z g y p q) U := by
    intro p q; unfold lieDerivMetric4
    have h1 : ∀ u v : Fin 4, ContDiffOn ℝ 1 (fun y => g y u v) U :=
      fun u v => (hg.smooth u v).of_le (by simp)
    have hdZ1 : ∀ u ρ : Fin 4, ContDiffOn ℝ 1 (pderiv4 u (fun y => Z y ρ)) U :=
      fun u ρ => (contDiffOn_pderiv4_top u hU (hZ ρ)).of_le (by simp)
    have hdg1 : ∀ u : Fin 4, ContDiffOn ℝ 1 (pderiv4 u (fun y => g y p q)) U :=
      fun u => (contDiffOn_pderiv4_top u hU (hg.smooth p q)).of_le (by simp)
    exact ((ContDiffOn.sum fun ρ _ => ((hZ ρ).of_le (by simp)).mul (hdg1 ρ)).add
      (ContDiffOn.sum fun ρ _ => (h1 ρ q).mul (hdZ1 p ρ))).add
      (ContDiffOn.sum fun ρ _ => (h1 p ρ).mul (hdZ1 q ρ))
  -- Direct symmetry of `D_u π_{p, q} = D_u π_{q, p}`
  have hDπ_sym : ∀ u p q : Fin 4,
      covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons u ![p, q]) =
        covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons u ![q, p]) := by
    intro u p q
    rw [covDeriv04_cons, covDeriv04_cons]
    have hev : (fun y => ikPi4 g Z y ![p, q]) =ᶠ[nhds x] (fun y => ikPi4 g Z y ![q, p]) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      dsimp [ikPi4]
      have h1 := covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
        (fun ν => (hZ ν).of_le (by simp)) hy p q
      have h2 := covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
        (fun ν => (hZ ν).of_le (by simp)) hy q p
      linarith
    rw [pderiv4_eq_of_eventuallyEq hev u, Fin.sum_univ_two, Fin.sum_univ_two]
    have hu0 : ∀ (r s τ : Fin 4), Function.update (![r, s] : Fin 2 → Fin 4) 0 τ = ![τ, s] := by
      intro r s τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ (r s τ : Fin 4), Function.update (![r, s] : Fin 2 → Fin 4) 1 τ = ![r, τ] := by
      intro r s τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1]
    have hpt : ∀ r s : Fin 4, ikPi4 g Z x ![r, s] = ikPi4 g Z x ![s, r] := by
      intro r s; dsimp [ikPi4]
      have h1 := covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
        (fun ν => (hZ ν).of_le (by simp)) hx r s
      have h2 := covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
        (fun ν => (hZ ν).of_le (by simp)) hx s r
      linarith
    have hs1 : ∑ τ : Fin 4, christoffel4 g x τ u p * ikPi4 g Z x ![τ, q] =
        ∑ τ : Fin 4, christoffel4 g x τ u p * ikPi4 g Z x ![q, τ] :=
      Finset.sum_congr rfl fun τ _ => by rw [hpt τ q]
    have hs2 : ∑ τ : Fin 4, christoffel4 g x τ u q * ikPi4 g Z x ![p, τ] =
        ∑ τ : Fin 4, christoffel4 g x τ u q * ikPi4 g Z x ![τ, p] :=
      Finset.sum_congr rfl fun τ _ => by rw [hpt p τ]
    linarith
  -- Linearity `covDeriv04 g 2 (ikB4 g Z ω_skew) x ![β, α, μ] = ½ (D_β π_{αμ} + D_β ω_{αμ})`
  have hDB : covDeriv04 g 2 (ikB4 g Z ω_skew) x ![β, α, μ] =
      (1 / 2 : ℝ) * (covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons β ![α, μ]) +
        covDeriv04 g 2 (fun y i => ω_skew y (i 0) (i 1)) x (Fin.cons β ![α, μ])) := by
    have hc : (![β, α, μ] : Fin 3 → Fin 4) = Fin.cons β ![α, μ] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons]
    have hd_π : DifferentiableAt ℝ (fun y => lieDerivMetric4 Z g y α μ) x :=
      ((hπ_cd α μ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have hd_ω : DifferentiableAt ℝ (fun y => ω_skew y α μ) x :=
      (((hω α μ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hd_B : pderiv4 β (fun y => ikB4 g Z ω_skew y ![α, μ]) x =
        (1 / 2 : ℝ) * (pderiv4 β (fun y => ikPi4 g Z y ![α, μ]) x +
          pderiv4 β (fun y => ω_skew y α μ) x) := by
      change pderiv4 β (fun y => (1 / 2 : ℝ) * (lieDerivMetric4 Z g y α μ + ω_skew y α μ)) x = _
      rw [pderiv4_mul (differentiableAt_const _) (hd_π.fun_add hd_ω) β,
          pderiv4_const, zero_mul, zero_add, pderiv4_add hd_π hd_ω β]
      rfl
    rw [hd_B, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    unfold ikB4 ikPi4
    simp only [Fin.sum_univ_four]; dsimp; ring
  unfold deformConnLow4 ikP4
  change (1 / 2 : ℝ) *
      (covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons α ![β, μ]) +
       covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons β ![α, μ]) -
       covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons μ ![α, β])) -
    covDeriv04 g 2 (ikB4 g Z ω_skew) x ![β, α, μ] = _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  dsimp
  rw [hDB, hDπ_sym α β μ, hDπ_sym μ α β]
  ring

/-- Covariant expression for `lieDeriv04`:
`(ℒ_Z V)_α = ∑_σ Z^σ (D_σ V)_α + ∑_j ∑_ρ (D_{α_j} Z)^ρ V_{α[j ↦ ρ]}`. -/
private lemma lieDeriv04_eq_covDeriv04
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} {k : ℕ} {V : Tensor04 k}
    {x : Vec4} (hx : x ∈ U) (α : Fin k → Fin 4) :
    lieDeriv04 Z k V x α =
      (∑ σ : Fin 4, Z x σ * covDeriv04 g k V x (Fin.cons σ α)) +
      (∑ j : Fin k, ∑ ρ : Fin 4,
        covDerivVecSlot4 g Z x ρ (α j) * V x (Function.update α j ρ)) := by
  unfold lieDeriv04 covDerivVecSlot4
  simp_rw [covDeriv04_cons]
  have hcs : ∀ ρ σ u : Fin 4, christoffel4 g x ρ u σ = christoffel4 g x ρ σ u :=
    fun ρ σ u => christoffel4_symm_on hg.open_domain
      (fun z hz => (hg.lorentzian z hz).symm) hx ρ u σ
  have hcancel :
      (∑ σ : Fin 4, Z x σ *
        ∑ j : Fin k, ∑ ρ : Fin 4, christoffel4 g x ρ σ (α j) * V x (Function.update α j ρ)) =
      (∑ j : Fin k, ∑ ρ : Fin 4,
        (∑ σ : Fin 4, christoffel4 g x ρ (α j) σ * Z x σ) * V x (Function.update α j ρ)) := by
    trans (∑ j : Fin k, ∑ σ : Fin 4, ∑ ρ : Fin 4,
      Z x σ * (christoffel4 g x ρ σ (α j) * V x (Function.update α j ρ)))
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => by rw [hcs ρ σ (α j)]; ring
  simp_rw [mul_sub, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib]
  rw [hcancel]; ring

/-- Metric compatibility `(D_u Z)^ρ = ∑_σ g^{ρσ} (D_u Z♭)_σ`. -/
private lemma covDerivVecSlot4_eq_raise_covDerivCovec4
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} (hZ : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => Z y μ) U)
    {x : Vec4} (hx : x ∈ U) (ρ u : Fin 4) :
    covDerivVecSlot4 g Z x ρ u =
      ∑ σ : Fin 4, (g x)⁻¹ ρ σ * covDerivCovec4 g Z x u σ := by
  have hU := hg.open_domain
  have hu_det : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hg_d : ∀ p q : Fin 4, DifferentiableAt ℝ (fun y => g y p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hZ_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => Z y μ) x := fun μ =>
    ((hZ μ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hcov : ∀ σ : Fin 4,
      covDerivCovec4 g Z x u σ =
        ∑ μ : Fin 4, g x σ μ * covDerivVecSlot4 g Z x μ u := by
    intro σ
    unfold covDerivCovec4 covectorLower4 covDerivVecSlot4
    rw [pderiv4_sum Finset.univ (fun μ _ => (hg_d σ μ).fun_mul (hZ_d μ)) u]
    have hexp : (∑ μ : Fin 4, pderiv4 u (fun y => g y σ μ * Z y μ) x) =
        ∑ μ : Fin 4, (pderiv4 u (fun y => g y σ μ) x * Z x μ +
          g x σ μ * pderiv4 u (fun y => Z y μ) x) :=
      Finset.sum_congr rfl fun μ _ => pderiv4_mul (hg_d σ μ) (hZ_d μ) u
    rw [hexp]
    simp_rw [pderiv4_metric_eq_christoffel_sum hg hx u σ]
    simp only [Fin.sum_univ_four]; ring
  have hinv : ∀ μ : Fin 4, (∑ σ : Fin 4, (g x)⁻¹ ρ σ * g x σ μ) = if ρ = μ then 1 else 0 := by
    intro μ
    have hm := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g x) hu_det) ρ) μ
    simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  symm
  trans (∑ μ : Fin 4, (∑ σ : Fin 4, (g x)⁻¹ ρ σ * g x σ μ) * covDerivVecSlot4 g Z x μ u)
  · trans (∑ σ : Fin 4, ∑ μ : Fin 4, (g x)⁻¹ ρ σ * (g x σ μ * covDerivVecSlot4 g Z x μ u))
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hcov σ, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => by ring
  · simp_rw [hinv]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Trace `tr_{01}(T)_α(y) = ∑_{p, q} g^{pq}(y) T_{p, q, α}(y)` on the first two slots of a
`(0, k + 2)` tensor `T`. -/
private def trace014 (g : Sym2Field4) (k : ℕ) (T : Tensor04 (k + 2)) : Tensor04 k :=
  fun y α => ∑ p : Fin 4, ∑ q : Fin 4, (g y)⁻¹ p q * T y (Fin.cons p (Fin.cons q α))

/-- Covariant differentiation commutes with `trace014` (`D_w (g^{pq} T_{p, q, α}) = g^{pq} (D_w T)_{p, q, α}`). -/
private lemma covDeriv04_trace014
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {k : ℕ} {T : Tensor04 (k + 2)}
    (hT : ∀ γ : Fin (k + 2) → Fin 4, ContDiffOn ℝ 1 (fun y => T y γ) U)
    {x : Vec4} (hx : x ∈ U) (w : Fin 4) (α : Fin k → Fin 4) :
    covDeriv04 g k (trace014 g k T) x (Fin.cons w α) =
      ∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * covDeriv04 g (k + 2) T x (Fin.cons w (Fin.cons p (Fin.cons q α))) := by
  have hU := hg.open_domain
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hg_d : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => g z p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hgi_d : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ p q) x :=
    fun p q => differentiableAt_matrix_inv_entry4 hg_d hu p q
  have hT_d : ∀ γ : Fin (k + 2) → Fin 4, DifferentiableAt ℝ (fun z => T z γ) x :=
    fun γ => ((hT γ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  rw [covDeriv04_cons]
  unfold trace014
  rw [pderiv4_sum Finset.univ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
      (hgi_d p q).fun_mul (hT_d _)) w]
  have hexp_p :
      (∑ p : Fin 4, pderiv4 w (fun y => ∑ q : Fin 4,
        (g y)⁻¹ p q * T y (Fin.cons p (Fin.cons q α))) x) =
      (∑ p : Fin 4, ∑ q : Fin 4,
        pderiv4 w (fun y => (g y)⁻¹ p q) x * T x (Fin.cons p (Fin.cons q α))) +
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * pderiv4 w (fun y => T y (Fin.cons p (Fin.cons q α))) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pderiv4_sum Finset.univ (fun q _ => (hgi_d p q).fun_mul (hT_d _)) w,
        ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => pderiv4_mul (hgi_d p q) (hT_d _) w
  rw [hexp_p]
  simp_rw [pderiv4_inv_metric_eq_christoffel_sum hg hx w]
  have hrhs_cov :
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * covDeriv04 g (k + 2) T x (Fin.cons w (Fin.cons p (Fin.cons q α)))) =
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          (pderiv4 w (fun y => T y (Fin.cons p (Fin.cons q α))) x -
            ∑ j : Fin (k + 2), ∑ τ : Fin 4,
              christoffel4 g x τ w ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
                T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j τ))) :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [covDeriv04_cons]
  rw [hrhs_cov]
  have hrhs_split : ∀ p q : Fin 4,
      (∑ j : Fin (k + 2), ∑ τ : Fin 4,
        christoffel4 g x τ w ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
          T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j τ)) =
      (∑ τ : Fin 4, christoffel4 g x τ w p * T x (Fin.cons τ (Fin.cons q α))) +
      (∑ τ : Fin 4, christoffel4 g x τ w q * T x (Fin.cons p (Fin.cons τ α))) +
      (∑ j : Fin k, ∑ τ : Fin 4,
        christoffel4 g x τ w (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j τ)))) := by
    intro p q
    rw [Fin.sum_univ_succ (n := k + 1), Fin.sum_univ_succ (n := k)]
    have hu0 : ∀ τ : Fin 4,
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) 0 τ =
          (Fin.cons τ (Fin.cons q α) : Fin (k + 2) → Fin 4) := by
      intro τ; ext r; refine Fin.cases ?_ ?_ r <;> simp
    have hu1 : ∀ τ : Fin 4,
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) (0 : Fin (k + 1)).succ τ =
          (Fin.cons p (Fin.cons τ α) : Fin (k + 2) → Fin 4) := by
      intro τ; ext r; refine Fin.cases ?_ ?_ r
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
      · intro s; refine Fin.cases ?_ ?_ s
        · simp
        · intro i
          have hne : i.succ.succ ≠ (0 : Fin (k + 1)).succ :=
            Fin.succ_inj.not.mpr (Fin.succ_ne_zero i)
          rw [Function.update_of_ne hne, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
    have hus : ∀ (j : Fin k) (τ : Fin 4),
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j.succ.succ τ =
          (Fin.cons p (Fin.cons q (Function.update α j τ)) : Fin (k + 2) → Fin 4) := by
      intro j τ; ext r; refine Fin.cases ?_ ?_ r
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
      · intro s; refine Fin.cases ?_ ?_ s
        · rw [Function.update_of_ne (Fin.succ_inj.not.mpr (Fin.succ_ne_zero j).symm),
              Fin.cons_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero]
        · intro i; by_cases hij : i = j
          · subst hij; simp
          · have hs1 : i.succ ≠ j.succ := Fin.succ_inj.not.mpr hij
            have hs2 : i.succ.succ ≠ j.succ.succ := Fin.succ_inj.not.mpr hs1
            simp [hij, hs2]
    try simp only [Fin.cons_zero, Fin.cons_succ]
    simp_rw [hu0, hu1, hus]
    ring
  have hrhs_cov2 :
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          (pderiv4 w (fun y => T y (Fin.cons p (Fin.cons q α))) x -
            ∑ j : Fin (k + 2), ∑ τ : Fin 4,
              christoffel4 g x τ w ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
                T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j τ))) =
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * pderiv4 w (fun y => T y (Fin.cons p (Fin.cons q α))) x) -
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          ((∑ τ : Fin 4, christoffel4 g x τ w p * T x (Fin.cons τ (Fin.cons q α))) +
           (∑ τ : Fin 4, christoffel4 g x τ w q * T x (Fin.cons p (Fin.cons τ α))))) -
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          (∑ j : Fin k, ∑ τ : Fin 4,
            christoffel4 g x τ w (α j) *
              T x (Fin.cons p (Fin.cons q (Function.update α j τ))))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hrhs_split p q]; ring
  rw [hrhs_cov2]
  have h1 :
      (∑ p : Fin 4, ∑ q : Fin 4,
        -(∑ τ : Fin 4, (christoffel4 g x p w τ * (g x)⁻¹ τ q +
            christoffel4 g x q w τ * (g x)⁻¹ p τ)) *
          T x (Fin.cons p (Fin.cons q α))) =
      -(∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
          ((∑ τ : Fin 4, christoffel4 g x τ w p * T x (Fin.cons τ (Fin.cons q α))) +
           (∑ τ : Fin 4, christoffel4 g x τ w q * T x (Fin.cons p (Fin.cons τ α))))) := by
    simp only [Fin.sum_univ_four]; ring
  have h2 :
      (∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ w (α j) *
        ∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
          T x (Fin.cons p (Fin.cons q (Function.update α j τ)))) =
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ w (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j τ)))) := by
    trans (∑ p : Fin 4, ∑ j : Fin k, ∑ τ : Fin 4, ∑ q : Fin 4,
      (g x)⁻¹ p q * (christoffel4 g x τ w (α j) *
        T x (Fin.cons p (Fin.cons q (Function.update α j τ)))))
    · trans (∑ j : Fin k, ∑ p : Fin 4, ∑ τ : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * (christoffel4 g x τ w (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j τ)))))
      · refine Finset.sum_congr rfl fun j _ => ?_
        trans (∑ τ : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ p q * (christoffel4 g x τ w (α j) *
            T x (Fin.cons p (Fin.cons q (Function.update α j τ)))))
        · refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
        · exact Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun p _ => ?_
      trans (∑ q : Fin 4, ∑ j : Fin k, ∑ τ : Fin 4,
        (g x)⁻¹ p q * (christoffel4 g x τ w (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j τ)))))
      · trans (∑ j : Fin k, ∑ q : Fin 4, ∑ τ : Fin 4,
          (g x)⁻¹ p q * (christoffel4 g x τ w (α j) *
            T x (Fin.cons p (Fin.cons q (Function.update α j τ)))))
        · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
        · exact Finset.sum_comm
      · exact Finset.sum_congr rfl fun q _ => by simp_rw [Finset.mul_sum]
  rw [h2]
  linarith

/-- Commutator of `lieDeriv04` with `trace014`:
`ℒ_Z (g^{pq} T_{p, q, α}) = g^{pq} (ℒ_Z T)_{p, q, α} - g^{pq} g^{ρσ} π^{(Z)}_{pσ} T_{ρ, q, α}`. -/
private lemma lieDeriv04_trace014
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} (hZ : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => Z y μ) U)
    {k : ℕ} {T : Tensor04 (k + 2)}
    (hT : ∀ γ : Fin (k + 2) → Fin 4, ContDiffOn ℝ 1 (fun y => T y γ) U)
    {x : Vec4} (hx : x ∈ U) (α : Fin k → Fin 4) :
    lieDeriv04 Z k (trace014 g k T) x α =
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * lieDeriv04 Z (k + 2) T x (Fin.cons p (Fin.cons q α))) -
      (∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (g x)⁻¹ p q * (g x)⁻¹ ρ σ * lieDerivMetric4 Z g x p σ *
          T x (Fin.cons ρ (Fin.cons q α))) := by
  rw [lieDeriv04_eq_covDeriv04 hg hx α]
  simp_rw [covDeriv04_trace014 hg hT hx _ α]
  have hlie_pq :
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * lieDeriv04 Z (k + 2) T x (Fin.cons p (Fin.cons q α))) =
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          ((∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) +
           (∑ j : Fin (k + 2), ∑ ρ : Fin 4,
             covDerivVecSlot4 g Z x ρ ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
               T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j ρ)))) :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [lieDeriv04_eq_covDeriv04 hg hx (Fin.cons p (Fin.cons q α))]
  rw [hlie_pq]
  unfold trace014
  have hexp_rhs : ∀ p q : Fin 4,
      (∑ j : Fin (k + 2), ∑ ρ : Fin 4,
        covDerivVecSlot4 g Z x ρ ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
          T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j ρ)) =
      (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ p * T x (Fin.cons ρ (Fin.cons q α))) +
      (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ q * T x (Fin.cons p (Fin.cons ρ α))) +
      (∑ j : Fin k, ∑ ρ : Fin 4,
        covDerivVecSlot4 g Z x ρ (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))) := by
    intro p q
    rw [Fin.sum_univ_succ (n := k + 1), Fin.sum_univ_succ (n := k)]
    have hu0 : ∀ ρ : Fin 4,
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) 0 ρ =
          (Fin.cons ρ (Fin.cons q α) : Fin (k + 2) → Fin 4) := by
      intro ρ; ext r; refine Fin.cases ?_ ?_ r <;> simp
    have hu1 : ∀ ρ : Fin 4,
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) (0 : Fin (k + 1)).succ ρ =
          (Fin.cons p (Fin.cons ρ α) : Fin (k + 2) → Fin 4) := by
      intro ρ; ext r; refine Fin.cases ?_ ?_ r
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
      · intro s; refine Fin.cases ?_ ?_ s
        · simp
        · intro i
          have hne : i.succ.succ ≠ (0 : Fin (k + 1)).succ :=
            Fin.succ_inj.not.mpr (Fin.succ_ne_zero i)
          rw [Function.update_of_ne hne, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
    have hus : ∀ (j : Fin k) (ρ : Fin 4),
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j.succ.succ ρ =
          (Fin.cons p (Fin.cons q (Function.update α j ρ)) : Fin (k + 2) → Fin 4) := by
      intro j ρ; ext r; refine Fin.cases ?_ ?_ r
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
      · intro s; refine Fin.cases ?_ ?_ s
        · rw [Function.update_of_ne (Fin.succ_inj.not.mpr (Fin.succ_ne_zero j).symm),
              Fin.cons_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero]
        · intro i; by_cases hij : i = j
          · subst hij; simp
          · have hs1 : i.succ ≠ j.succ := Fin.succ_inj.not.mpr hij
            have hs2 : i.succ.succ ≠ j.succ.succ := Fin.succ_inj.not.mpr hs1
            simp [hij, hs2]
    try simp only [Fin.cons_zero, Fin.cons_succ]
    simp_rw [hu0, hu1, hus]
    ring
  have hlie_pq2 :
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          ((∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) +
           (∑ j : Fin (k + 2), ∑ ρ : Fin 4,
             covDerivVecSlot4 g Z x ρ ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
               T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j ρ)))) =
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          ((∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) +
           ((∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ p * T x (Fin.cons ρ (Fin.cons q α))) +
            (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ q * T x (Fin.cons p (Fin.cons ρ α))) +
            (∑ j : Fin k, ∑ ρ : Fin 4,
              covDerivVecSlot4 g Z x ρ (α j) *
                T x (Fin.cons p (Fin.cons q (Function.update α j ρ))))))) :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [hexp_rhs p q]
  rw [hlie_pq2]
  have hZ_pull :
      (∑ σ : Fin 4, Z x σ * ∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) =
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun σ _ => by ring
  have hj_pull :
      (∑ j : Fin k, ∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ (α j) *
        ∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))) =
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ∑ j : Fin k, ∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))) := by
    trans (∑ p : Fin 4, ∑ j : Fin k, ∑ ρ : Fin 4, ∑ q : Fin 4,
      (g x)⁻¹ p q * (covDerivVecSlot4 g Z x ρ (α j) *
        T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))))
    · trans (∑ j : Fin k, ∑ p : Fin 4, ∑ ρ : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * (covDerivVecSlot4 g Z x ρ (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))))
      · refine Finset.sum_congr rfl fun j _ => ?_
        trans (∑ ρ : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ p q * (covDerivVecSlot4 g Z x ρ (α j) *
            T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))))
        · refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
        · exact Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun p _ => ?_
      trans (∑ q : Fin 4, ∑ j : Fin k, ∑ ρ : Fin 4,
        (g x)⁻¹ p q * (covDerivVecSlot4 g Z x ρ (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))))
      · trans (∑ j : Fin k, ∑ q : Fin 4, ∑ ρ : Fin 4,
          (g x)⁻¹ p q * (covDerivVecSlot4 g Z x ρ (α j) *
            T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))))
        · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
        · exact Finset.sum_comm
      · exact Finset.sum_congr rfl fun q _ => by simp_rw [Finset.mul_sum]
  have his : ∀ u v : Fin 4, (g x)⁻¹ u v = (g x)⁻¹ v u := fun u v => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) v) u
    simpa [Matrix.transpose_apply] using this
  have hπ_comb :
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ((∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ p * T x (Fin.cons ρ (Fin.cons q α))) +
         (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ q * T x (Fin.cons p (Fin.cons ρ α))))) =
      (∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (g x)⁻¹ p q * (g x)⁻¹ ρ σ * lieDerivMetric4 Z g x p σ *
          T x (Fin.cons ρ (Fin.cons q α))) := by
    simp_rw [covDerivVecSlot4_eq_raise_covDerivCovec4 hg hZ hx,
             ← covDerivCovec4_add_swap_eq_lieDerivMetric4 hg hZ hx]
    have hsw2 :
        (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
          ∑ ρ : Fin 4, (∑ σ : Fin 4, (g x)⁻¹ ρ σ * covDerivCovec4 g Z x q σ) *
            T x (Fin.cons p (Fin.cons ρ α))) =
        (∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (g x)⁻¹ p q * (g x)⁻¹ ρ σ * covDerivCovec4 g Z x σ p *
            T x (Fin.cons ρ (Fin.cons q α))) := by
      -- Rename `(p, q, ρ, σ) ↦ (ρ, σ, q, p)` using `g⁻¹` symmetry
      trans (∑ ρ : Fin 4, ∑ q : Fin 4, ∑ σ : Fin 4, ∑ p : Fin 4,
        (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
          T x (Fin.cons ρ (Fin.cons q α)))
      · refine Finset.sum_congr rfl fun ρ _ => ?_
        trans (∑ σ : Fin 4, ∑ q : Fin 4, ∑ p : Fin 4,
          (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
            T x (Fin.cons ρ (Fin.cons q α)))
        · refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
        · rw [Finset.sum_comm]
      · trans (∑ q : Fin 4, ∑ p : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
            T x (Fin.cons ρ (Fin.cons q α)))
        · trans (∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ p : Fin 4,
            (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
              T x (Fin.cons ρ (Fin.cons q α)))
          · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun q _ => ?_
            trans (∑ ρ : Fin 4, ∑ p : Fin 4, ∑ σ : Fin 4,
              (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
                T x (Fin.cons ρ (Fin.cons q α)))
            · exact Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
            · exact Finset.sum_comm
        · trans (∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
              T x (Fin.cons ρ (Fin.cons q α)))
          · exact Finset.sum_comm
          · exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by
                rw [his q p]; ring
      -- Swap the outer summation indices `q` and `p` via `Finset.sum_comm`:
    have h1 :
        (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
          ∑ ρ : Fin 4, (∑ σ : Fin 4, (g x)⁻¹ ρ σ * covDerivCovec4 g Z x p σ) *
            T x (Fin.cons ρ (Fin.cons q α))) =
        (∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (g x)⁻¹ p q * (g x)⁻¹ ρ σ * covDerivCovec4 g Z x p σ *
            T x (Fin.cons ρ (Fin.cons q α))) := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h1, hsw2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hZ_pull, hj_pull]
  have hrhs_expand :
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          ((∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) +
           ((∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ p * T x (Fin.cons ρ (Fin.cons q α))) +
            (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ q * T x (Fin.cons p (Fin.cons ρ α))) +
            (∑ j : Fin k, ∑ ρ : Fin 4,
              covDerivVecSlot4 g Z x ρ (α j) *
                T x (Fin.cons p (Fin.cons q (Function.update α j ρ))))))) =
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) +
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ((∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ p * T x (Fin.cons ρ (Fin.cons q α))) +
         (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ q * T x (Fin.cons p (Fin.cons ρ α))))) +
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ∑ j : Fin k, ∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hrhs_expand, hπ_comb]; ring

/-! #### Unified scalar jet basis `(W, ∂W, B, ∂B, Ḃ, ∂Ḃ, P, ∂P)` and Ionescu–Klainerman Lemma 2.8 -/

/-- Index type for the `256` scalar wave components `W_{abcd}`. -/
abbrev ikWaveIdx4 : Type := Fin 4 × Fin 4 × Fin 4 × Fin 4

/-- Scalar wave family `G_i(x) = W_{abcd}(x)`. -/
def ikWaveField4 (g : Sym2Field4) (Z : VecField4) (ω_skew : Sym2Field4)
    (i : ikWaveIdx4) : Vec4 → ℝ :=
  fun x => ikW4 g Z ω_skew x ![i.1, i.2.1, i.2.2.1, i.2.2.2]

/-- Index type for the `96` base transport components `(B_{ab}, Ḃ_{ab}, P_{abc})`. -/
abbrev ikBaseTransIdx4 : Type :=
  (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4)

/-- Base transport scalar family `(B, Ḃ, P)`. -/
def ikBaseTransField4 (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) :
    ikBaseTransIdx4 → Vec4 → ℝ
  | Sum.inl (a, b) => fun x => ikB4 g Z ω_skew x ![a, b]
  | Sum.inr (Sum.inl (a, b)) => fun x => ikBdot4 g L Z ω_skew x ![a, b]
  | Sum.inr (Sum.inr (a, b, c)) => fun x => ikP4 g Z ω_skew x ![a, b, c]

/-- Index type for the `480` transport components `H = (B, ∂B, Ḃ, ∂Ḃ, P, ∂P)`. -/
abbrev ikTransIdx4 : Type := ikBaseTransIdx4 × Option (Fin 4)

/-- Full transport scalar family `H_j` (`0`-jets and `1`-jets of `(B, Ḃ, P)`). -/
def ikTransField4 (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4)
    (p : ikTransIdx4) : Vec4 → ℝ :=
  match p.2 with
  | none => ikBaseTransField4 g L Z ω_skew p.1
  | some μ => pderiv4 μ (ikBaseTransField4 g L Z ω_skew p.1)

/-- Index type for the full `(G, ∂G, H)` scalar jet family on the RHS of `(2.25)`. -/
abbrev ikFullJetIdx4 : Type := (ikWaveIdx4 × Option (Fin 4)) ⊕ ikTransIdx4

/-- Unified scalar jet family `(W, ∂W, B, ∂B, Ḃ, ∂Ḃ, P, ∂P)`. -/
def ikFullJetField4 (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) :
    ikFullJetIdx4 → Vec4 → ℝ
  | Sum.inl (i, none) => ikWaveField4 g Z ω_skew i
  | Sum.inl (i, some μ) => pderiv4 μ (ikWaveField4 g Z ω_skew i)
  | Sum.inr p => ikTransField4 g L Z ω_skew p

private lemma mem_ikFullJet_W {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ikW4 g Z ω_skew x α) := by
  have hα : α = ![α 0, α 1, α 2, α 3] := by ext i; fin_cases i <;> rfl
  conv => arg 3; rw [hα]
  exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew)
    (Sum.inl ((α 0, α 1, α 2, α 3), none))

private lemma mem_ikFullJet_pderiv_W {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (μ : Fin 4) (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (pderiv4 μ (fun x => ikW4 g Z ω_skew x α)) := by
  have hα : α = ![α 0, α 1, α 2, α 3] := by ext i; fin_cases i <;> rfl
  conv => arg 3; arg 2; ext x; rw [hα]
  exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew)
    (Sum.inl ((α 0, α 1, α 2, α 3), some μ))

private lemma mem_ikFullJet_B {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ikB4 g Z ω_skew x ![a, b]) :=
  IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inl (a, b), none))

private lemma mem_ikFullJet_pderiv_B {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (μ a b : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (pderiv4 μ (fun x => ikB4 g Z ω_skew x ![a, b])) :=
  IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inl (a, b), some μ))

private lemma mem_ikFullJet_P {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (a b c : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ikP4 g Z ω_skew x ![a, b, c]) :=
  IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inr (Sum.inr (a, b, c)), none))

private lemma mem_ikFullJet_trans {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (p : ikTransIdx4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (ikTransField4 g L Z ω_skew p) :=
  IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew) (Sum.inr p)

private lemma mem_ikFullJet_Pi {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) {ω_skew : Sym2Field4}
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => lieDerivMetric4 Z g x a b) :=
  ((mem_ikFullJet_B g L Z ω_skew a b).add (mem_ikFullJet_B g L Z ω_skew b a)).congr
    fun _ hx => (ikPi4_and_omega_from_ikB4 hg hω_skew hx a b).1

private lemma mem_ikFullJet_covDeriv_B {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) (ω_skew : Sym2Field4)
    (u a b : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => covDeriv04 g 2 (ikB4 g Z ω_skew) x (Fin.cons u ![a, b])) := by
  have hdet : ∀ x ∈ U, (g x).det ≠ 0 := fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  have h1 := mem_ikFullJet_pderiv_B (U := U) g L Z ω_skew u a b
  have h2 : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ∑ τ : Fin 4,
        (christoffel4 g x τ u a * ikB4 g Z ω_skew x ![τ, b] +
         christoffel4 g x τ u b * ikB4 g Z ω_skew x ![a, τ])) :=
    IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
      ((mem_ikFullJet_B g L Z ω_skew τ b).smul_smooth
        (contDiffOn_christoffel4 hg.open_domain hg.smooth hdet τ u a)).add
      ((mem_ikFullJet_B g L Z ω_skew a τ).smul_smooth
        (contDiffOn_christoffel4 hg.open_domain hg.smooth hdet τ u b))
  refine (h1.sub h2).congr fun x _ => ?_
  rw [covDeriv04_cons, Fin.sum_univ_two]
  have hu0 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 0 τ = ![τ, b] := by
    intro τ; ext i; fin_cases i <;> simp
  have hu1 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 1 τ = ![a, τ] := by
    intro τ; ext i; fin_cases i <;> simp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [hu0, hu1, ← Finset.sum_add_distrib]

private lemma mem_ikFullJet_deformConnUp4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) {ω_skew : Sym2Field4}
    (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (hω : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω_skew y α β) U)
    (a b ρ : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => deformConnUp4 g Z x a b ρ) := by
  have hdet : ∀ x ∈ U, (g x).det ≠ 0 := fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  have hlow : ∀ μ : Fin 4, IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => deformConnLow4 g Z x a b μ) := by
    intro μ
    have hc : (![b, a, μ] : Fin 3 → Fin 4) = Fin.cons b ![a, μ] := by ext i; fin_cases i <;> rfl
    have hB : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => covDeriv04 g 2 (ikB4 g Z ω_skew) x ![b, a, μ]) := by
      rw [hc]; exact mem_ikFullJet_covDeriv_B hg L Z ω_skew b a μ
    have hP : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => (1 / 2 : ℝ) * ikP4 g Z ω_skew x ![a, μ, b]) :=
      (mem_ikFullJet_P g L Z ω_skew a μ b).smul_smooth contDiffOn_const
    refine (hB.add hP).congr fun x hx => ?_
    have hd := deformConnLow4_sub_covDeriv_ikB4 hg hZ hω hx a b μ
    linarith
  refine (IsSmoothLinCombOn.sum Finset.univ fun μ _ =>
    (hlow μ).smul_smooth
      (Coordinate.smooth_inv hg.smooth hdet ρ μ)).congr fun x _ => ?_
  rfl

private lemma mem_ikFullJet_lieDerivR {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) (ω_skew : Sym2Field4)
    (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => lieDeriv04 Z 4 (riemannTensor04 g) x α) := by
  have hdet : ∀ x ∈ U, (g x).det ≠ 0 := fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  have hR := fun a b c d => contDiffOn_riemannLow4 hg.open_domain hg.smooth hdet a b c d
  have hgi := fun σ τ => Coordinate.smooth_inv hg.smooth hdet σ τ
  have hbox : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => boxProdR4 g (ikB4 g Z ω_skew) x α) := by
    unfold boxProdR4
    refine IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
      IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
        (((((mem_ikFullJet_B g L Z ω_skew (α 0) σ).mul_smooth (hR τ (α 1) (α 2) (α 3))).add
           ((mem_ikFullJet_B g L Z ω_skew (α 1) σ).mul_smooth (hR (α 0) τ (α 2) (α 3)))).add
          ((mem_ikFullJet_B g L Z ω_skew (α 2) σ).mul_smooth (hR (α 0) (α 1) τ (α 3)))).add
         ((mem_ikFullJet_B g L Z ω_skew (α 3) σ).mul_smooth (hR (α 0) (α 1) (α 2) τ))).smul_smooth
            (hgi σ τ)
  refine ((mem_ikFullJet_W g L Z ω_skew α).add hbox).congr fun x _ => ?_
  dsimp only [ikW4]; ring

/-- Lowering identity `riemann4 g x τ a f c = ∑ s, (g x)⁻¹ τ s * riemannLow4 g x s a f c`. -/
private lemma riemann4_eq_inv_mul_riemannLow4
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {x : Vec4} (hx : x ∈ U) (τ a f c : Fin 4) :
    riemann4 g x τ a f c = ∑ s : Fin 4, (g x)⁻¹ τ s * riemannLow4 g x s a f c := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  unfold riemannLow4
  have hinv : ∀ r : Fin 4, (∑ s : Fin 4, (g x)⁻¹ τ s * g x s r) = if τ = r then 1 else 0 := by
    intro r
    have hm := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g x) hu) τ) r
    simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  symm
  trans (∑ r : Fin 4, (∑ s : Fin 4, (g x)⁻¹ τ s * g x s r) * riemann4 g x r a f c)
  · trans (∑ s : Fin 4, ∑ r : Fin 4, (g x)⁻¹ τ s * (g x s r * riemann4 g x r a f c))
    · exact Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
  · simp_rw [hinv]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Permutation covariance of `lieDeriv04`: reindexing slots by `e : Equiv.Perm (Fin k)` commutes
with `lieDeriv04`. -/
private lemma lieDeriv04_perm (Z : VecField4) {k : ℕ} (e : Equiv.Perm (Fin k))
    (T : Tensor04 k) (x : Vec4) (γ : Fin k → Fin 4) :
    lieDeriv04 Z k (fun y δ => T y (δ ∘ e)) x γ = lieDeriv04 Z k T x (γ ∘ e) := by
  unfold lieDeriv04
  congr 1
  conv_lhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hupd : (Function.update γ (e i) ρ) ∘ e = Function.update (γ ∘ e) i ρ := by
    ext m
    by_cases hm : m = i
    · subst hm; simp
    · have hne : e m ≠ e i := e.injective.ne hm
      simp [hm, hne]
  dsimp only; rw [Function.comp_apply, hupd]

/-- Leibniz rule of `lieDeriv04` on the 8-index tensor product `R ⊗ R : Tensor04 8`. -/
private lemma lieDeriv04_riemann_tensorProd {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (Z : VecField4)
    {x : Vec4} (hx : x ∈ U) (γ : Fin 8 → Fin 4) :
    lieDeriv04 Z 8
      (fun y δ =>
        riemannLow4 g y (δ 0) (δ 1) (δ 2) (δ 3) *
          riemannLow4 g y (δ 4) (δ 5) (δ 6) (δ 7)) x γ =
      lieDeriv04 Z 4 (riemannTensor04 g) x ![γ 0, γ 1, γ 2, γ 3] *
        riemannLow4 g x (γ 4) (γ 5) (γ 6) (γ 7) +
      riemannLow4 g x (γ 0) (γ 1) (γ 2) (γ 3) *
        lieDeriv04 Z 4 (riemannTensor04 g) x ![γ 4, γ 5, γ 6, γ 7] := by
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hR_d : ∀ a b c d : Fin 4, DifferentiableAt ℝ (fun y => riemannLow4 g y a b c d) x :=
    fun a b c d => (((contDiffOn_riemannLow4 hU hg.smooth hdet a b c d).contDiffAt
      (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  unfold lieDeriv04 riemannTensor04
  have hp : ∀ σ : Fin 4,
      pderiv4 σ (fun y =>
        riemannLow4 g y (γ 0) (γ 1) (γ 2) (γ 3) *
          riemannLow4 g y (γ 4) (γ 5) (γ 6) (γ 7)) x =
      pderiv4 σ (fun y => riemannLow4 g y (γ 0) (γ 1) (γ 2) (γ 3)) x *
        riemannLow4 g x (γ 4) (γ 5) (γ 6) (γ 7) +
      riemannLow4 g x (γ 0) (γ 1) (γ 2) (γ 3) *
        pderiv4 σ (fun y => riemannLow4 g y (γ 4) (γ 5) (γ 6) (γ 7)) x :=
    fun σ => pderiv4_mul (hR_d _ _ _ _) (hR_d _ _ _ _) σ
  simp_rw [hp]
  conv_lhs => arg 2; rw [Fin.sum_univ_eight]
  conv_rhs => arg 1; arg 1; arg 2; rw [Fin.sum_univ_four]
  conv_rhs => arg 2; arg 2; arg 2; rw [Fin.sum_univ_four]
  have h40 : ∀ (p q r t ρ : Fin 4), Function.update ![p, q, r, t] 0 ρ = ![ρ, q, r, t] := by
    intro p q r t ρ; ext i; fin_cases i <;> simp
  have h41 : ∀ (p q r t ρ : Fin 4), Function.update ![p, q, r, t] 1 ρ = ![p, ρ, r, t] := by
    intro p q r t ρ; ext i; fin_cases i <;> simp
  have h42 : ∀ (p q r t ρ : Fin 4), Function.update ![p, q, r, t] 2 ρ = ![p, q, ρ, t] := by
    intro p q r t ρ; ext i; fin_cases i <;> simp
  have h43 : ∀ (p q r t ρ : Fin 4), Function.update ![p, q, r, t] 3 ρ = ![p, q, r, ρ] := by
    intro p q r t ρ; ext i; fin_cases i <;> simp
  simp_rw [h40, h41, h42, h43]
  have h8 : ∀ (j i : Fin 8) (ρ : Fin 4),
      Function.update γ j ρ i = if i = j then ρ else γ i := fun j i ρ => Function.update_apply γ j ρ i
  simp_rw [h8]
  dsimp
  simp only [Fin.sum_univ_four]; ring

/-- For any permutation `e : Equiv.Perm (Fin 8)` of the 8 slots `(τ, s, f, e', a, b, c, d)`,
the Lie derivative `ℒ_Z` of `trace014 g 4 (trace014 g 6 ((R ⊗ R) ∘ e))` lies in `ℳ(fullJet)`. -/
private lemma mem_ikFullJet_lieDeriv_double_trace_perm
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    (L Z : VecField4) {ω_skew : Sym2Field4}
    (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β)
    (e : Equiv.Perm (Fin 8)) (α : Fin 4 → Fin 4) :
    let RR_e : Tensor04 8 := fun y δ =>
      riemannLow4 g y ((δ ∘ e) 0) ((δ ∘ e) 1) ((δ ∘ e) 2) ((δ ∘ e) 3) *
        riemannLow4 g y ((δ ∘ e) 4) ((δ ∘ e) 5) ((δ ∘ e) 6) ((δ ∘ e) 7)
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => lieDeriv04 Z 4 (trace014 g 4 (trace014 g 6 RR_e)) x α) := by
  intro RR_e
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hR_cd := fun a b c d => contDiffOn_riemannLow4 hU hg.smooth hdet a b c d
  have hgi_cd := fun p q => Coordinate.smooth_inv hg.smooth hdet p q
  have hZ1 : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => Z y μ) U :=
    fun μ => (hZ μ).of_le (by simp)
  have hRRe_cd : ∀ δ : Fin 8 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => RR_e y δ) U :=
    fun δ => (hR_cd _ _ _ _).mul (hR_cd _ _ _ _)
  have htr6_cd : ∀ β : Fin 6 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => trace014 g 6 RR_e y β) U :=
    fun β => ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
      (hgi_cd p q).mul (hRRe_cd _)
  have hLRRe_mem : ∀ δ : Fin 8 → Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => lieDeriv04 Z 8 RR_e x δ) := by
    intro δ
    have h1 := (mem_ikFullJet_lieDerivR hg L Z ω_skew
      ![(δ ∘ e) 0, (δ ∘ e) 1, (δ ∘ e) 2, (δ ∘ e) 3]).smul_smooth
      (hR_cd ((δ ∘ e) 4) ((δ ∘ e) 5) ((δ ∘ e) 6) ((δ ∘ e) 7))
    have h2 := (mem_ikFullJet_lieDerivR hg L Z ω_skew
      ![(δ ∘ e) 4, (δ ∘ e) 5, (δ ∘ e) 6, (δ ∘ e) 7]).smul_smooth
      (hR_cd ((δ ∘ e) 0) ((δ ∘ e) 1) ((δ ∘ e) 2) ((δ ∘ e) 3))
    refine (h1.add h2).congr fun x hx => ?_
    have hp := lieDeriv04_perm Z e
      (fun y γ => riemannLow4 g y (γ 0) (γ 1) (γ 2) (γ 3) *
        riemannLow4 g y (γ 4) (γ 5) (γ 6) (γ 7)) x δ
    change lieDeriv04 Z 8 RR_e x δ = _ at hp
    rw [hp, lieDeriv04_riemann_tensorProd hg Z hx (δ ∘ e)]; ring
  have hLtr6_mem : ∀ β : Fin 6 → Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => lieDeriv04 Z 6 (trace014 g 6 RR_e) x β) := by
    intro β
    have hA : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ p q * lieDeriv04 Z 8 RR_e x (Fin.cons p (Fin.cons q β))) :=
      IsSmoothLinCombOn.sum Finset.univ fun p _ =>
        IsSmoothLinCombOn.sum Finset.univ fun q _ =>
          (hLRRe_mem (Fin.cons p (Fin.cons q β))).smul_smooth (hgi_cd p q)
    have hB : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          ((g x)⁻¹ p q * (g x)⁻¹ ρ σ * RR_e x (Fin.cons ρ (Fin.cons q β))) *
            lieDerivMetric4 Z g x p σ) :=
      IsSmoothLinCombOn.sum Finset.univ fun p _ =>
        IsSmoothLinCombOn.sum Finset.univ fun q _ =>
          IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
            IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
              (mem_ikFullJet_Pi hg L Z hω_skew p σ).smul_smooth
                (((hgi_cd p q).mul (hgi_cd ρ σ)).mul (hRRe_cd _))
    refine (hA.sub hB).congr fun x hx => ?_
    rw [lieDeriv04_trace014 hg hZ1 (fun δ => (hRRe_cd δ).of_le (by simp)) hx β]
    congr 1
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  have hA4 : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ∑ f : Fin 4, ∑ e' : Fin 4,
        (g x)⁻¹ f e' * lieDeriv04 Z 6 (trace014 g 6 RR_e) x (Fin.cons f (Fin.cons e' α))) :=
    IsSmoothLinCombOn.sum Finset.univ fun f _ =>
      IsSmoothLinCombOn.sum Finset.univ fun e' _ =>
        (hLtr6_mem (Fin.cons f (Fin.cons e' α))).smul_smooth (hgi_cd f e')
  have hB4 : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ∑ f : Fin 4, ∑ e' : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        ((g x)⁻¹ f e' * (g x)⁻¹ ρ σ * trace014 g 6 RR_e x (Fin.cons ρ (Fin.cons e' α))) *
          lieDerivMetric4 Z g x f σ) :=
    IsSmoothLinCombOn.sum Finset.univ fun f _ =>
      IsSmoothLinCombOn.sum Finset.univ fun e' _ =>
        IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
          IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
            (mem_ikFullJet_Pi hg L Z hω_skew f σ).smul_smooth
              (((hgi_cd f e').mul (hgi_cd ρ σ)).mul (htr6_cd _))
  refine (hA4.sub hB4).congr fun x hx => ?_
  rw [lieDeriv04_trace014 hg hZ1 (fun β => (htr6_cd β).of_le (by simp)) hx α]
  congr 1
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e' _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring

private def mkPerm8 (f g : Fin 8 → Fin 8)
    (hfg : ∀ i : Fin 8, g (f i) = i) (hgf : ∀ i : Fin 8, f (g i) = i) : Equiv.Perm (Fin 8) :=
  ⟨f, g, hfg, hgf⟩

private def ikPerm8_1 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 4, 2, 6, 0, 5, 7, 3] ![4, 0, 2, 7, 1, 5, 3, 6]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
private def ikPerm8_2 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 5, 2, 6, 4, 0, 7, 3] ![5, 0, 2, 7, 4, 1, 3, 6]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
private def ikPerm8_3 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 7, 2, 6, 4, 5, 0, 3] ![6, 0, 2, 7, 4, 5, 3, 1]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
private def ikPerm8_4 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 3, 2, 6, 4, 5, 7, 0] ![7, 0, 2, 1, 4, 5, 3, 6]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
private def ikPerm8_5 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 4, 2, 7, 0, 5, 3, 6] ![4, 0, 2, 6, 1, 5, 7, 3]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
private def ikPerm8_6 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 5, 2, 7, 4, 0, 3, 6] ![5, 0, 2, 6, 4, 1, 7, 3]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
private def ikPerm8_7 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 3, 2, 7, 4, 5, 0, 6] ![6, 0, 2, 1, 4, 5, 7, 3]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
private def ikPerm8_8 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 6, 2, 7, 4, 5, 3, 0] ![7, 0, 2, 6, 4, 5, 1, 3]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)

/-- **Ionescu–Klainerman Lemma 2.8** (`J. Amer. Math. Soc.` 26 (2013), §2.1): on any pure-vacuum
open domain `U`, the scalar wave operator `waveOp4 g (fun y => ikW4 g Z ω_skew y α)` of every
component of `W = ℒ_Z R - B ⊙ R` belongs to `IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)`
(i.e. `ℳ(W, ∂W, B, ∂B, Ḃ, ∂Ḃ, P, ∂P)`). -/
lemma KillingTransport.ik_lemma_2_8_wave_W
    {g : Sym2Field4} {U : Set Vec4}
    (hg_vac : SatisfiesEinsteinVacuum4 g U)
    (L Z : VecField4) {ω_skew : Sym2Field4}
    (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (hω : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω_skew y α β) U)
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β)
    (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (waveOp4 g (fun y => ikW4 g Z ω_skew y α)) := by
  have hg := hg_vac.toIsSmoothLorentzianMetric4
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hR_cd : ∀ γ : Fin 4 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => riemannTensor04 g y γ) U :=
    fun γ => contDiffOn_riemannLow4 hU hg.smooth hdet (γ 0) (γ 1) (γ 2) (γ 3)
  have hDR_cd := contDiffOn_covDeriv04 hU hg.smooth hdet hR_cd
  have hDDR_cd := contDiffOn_covDeriv04 hU hg.smooth hdet hDR_cd
  have hgi_cd := fun p q => Coordinate.smooth_inv hg.smooth hdet p q
  have hΓ_cd := fun τ u v => contDiffOn_christoffel4 hU hg.smooth hdet τ u v
  have hZ1 : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => Z y μ) U :=
    fun μ => (hZ μ).of_le (by simp)
  have hZ2 : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun y => Z y μ) U :=
    fun μ => (hZ μ).of_le (by simp)
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 Z g y p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ ρ).mul (contDiffOn_pderiv4_top ρ hU (hg.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth ρ q).mul (contDiffOn_pderiv4_top p hU (hZ ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth p ρ).mul (contDiffOn_pderiv4_top q hU (hZ ρ)))
  have hB_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikB4 g Z ω_skew y γ) U :=
    fun γ => contDiffOn_const.mul ((hπ_cd (γ 0) (γ 1)).add (hω (γ 0) (γ 1)))
  have hP_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikP4 g Z ω_skew y γ) U := by
    intro γ; unfold ikP4
    have hDπ := contDiffOn_covDeriv04 hU hg.smooth hdet (k := 2) (fun δ => hπ_cd (δ 0) (δ 1))
    have hDω := contDiffOn_covDeriv04 hU hg.smooth hdet (k := 2) (fun δ => hω (δ 0) (δ 1))
    exact ((hDπ _).sub (hDπ _)).sub (hDω _)
  have hW_cd : ∀ γ : Fin 4 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikW4 g Z ω_skew y γ) U := by
    intro γ; unfold ikW4 boxProdR4
    have hLR : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDeriv04 Z 4 (riemannTensor04 g) y γ) U := by
      unfold lieDeriv04
      exact (ContDiffOn.sum fun σ _ => (hZ σ).mul (contDiffOn_pderiv4_top σ hU (hR_cd γ))).add
        (ContDiffOn.sum fun j _ => ContDiffOn.sum fun ρ _ =>
          (contDiffOn_pderiv4_top (γ j) hU (hZ ρ)).mul (hR_cd _))
    refine hLR.sub (ContDiffOn.sum fun σ _ => ContDiffOn.sum fun τ _ => (hgi_cd σ τ).mul ?_)
    have hRl := fun a b c d => contDiffOn_riemannLow4 hU hg.smooth hdet a b c d
    exact ((((hB_cd _).mul (hRl _ _ _ _)).add ((hB_cd _).mul (hRl _ _ _ _))).add
           ((hB_cd _).mul (hRl _ _ _ _))).add ((hB_cd _).mul (hRl _ _ _ _))
  -- Step 1: `waveOp4 g (W · α) - trace014 g 4 (D² W) · α ∈ ℳ(fullJet)`
  have hDW_mem : ∀ β : Fin 5 → Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => covDeriv04 g 4 (ikW4 g Z ω_skew) x β) := by
    intro β
    let tailβ : Fin 4 → Fin 4 := fun j => β j.succ
    have h1 := mem_ikFullJet_pderiv_W (U := U) g L Z ω_skew (β 0) tailβ
    have h2 : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ j : Fin 4, ∑ τ : Fin 4,
          christoffel4 g x τ (β 0) (tailβ j) *
            ikW4 g Z ω_skew x (Function.update tailβ j τ)) :=
      IsSmoothLinCombOn.sum Finset.univ fun j _ =>
        IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
          (mem_ikFullJet_W g L Z ω_skew (Function.update tailβ j τ)).smul_smooth
            (hΓ_cd τ (β 0) (tailβ j))
    refine (h1.sub h2).congr fun x _ => ?_
    have hc : β = Fin.cons (β 0) tailβ := by ext m; refine Fin.cases ?_ ?_ m <;> simp [tailβ]
    conv_lhs => rw [hc, covDeriv04_cons]
  have hwave_diff : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => waveOp4 g (fun y => ikW4 g Z ω_skew y α) x -
        trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (ikW4 g Z ω_skew))) x α) := by
    have hfe : ∀ f e : Fin 4, IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => (pderiv4 f (pderiv4 e (fun y => ikW4 g Z ω_skew y α)) x -
            ∑ σ : Fin 4, christoffel4 g x σ f e * pderiv4 σ (fun y => ikW4 g Z ω_skew y α) x) -
          covDeriv04 g 5 (covDeriv04 g 4 (ikW4 g Z ω_skew)) x
            (Fin.cons f (Fin.cons e α))) := by
      intro f e
      have hA : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
          (fun x => ∑ j : Fin 4, ∑ τ : Fin 4,
            (pderiv4 f (fun y => christoffel4 g y τ e (α j)) x *
              ikW4 g Z ω_skew x (Function.update α j τ) +
             christoffel4 g x τ e (α j) *
              pderiv4 f (fun y => ikW4 g Z ω_skew y (Function.update α j τ)) x)) :=
        IsSmoothLinCombOn.sum Finset.univ fun j _ =>
          IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
            ((mem_ikFullJet_W g L Z ω_skew (Function.update α j τ)).smul_smooth
              (contDiffOn_pderiv4_top f hU (hΓ_cd τ e (α j)))).add
            ((mem_ikFullJet_pderiv_W g L Z ω_skew f (Function.update α j τ)).smul_smooth
              (hΓ_cd τ e (α j)))
      have hB : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
          (fun x => ∑ σ : Fin 4, ∑ j : Fin 4, ∑ τ : Fin 4,
            (christoffel4 g x σ f e * christoffel4 g x τ σ (α j)) *
              ikW4 g Z ω_skew x (Function.update α j τ)) :=
        IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
          IsSmoothLinCombOn.sum Finset.univ fun j _ =>
            IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
              (mem_ikFullJet_W g L Z ω_skew (Function.update α j τ)).smul_smooth
                ((hΓ_cd σ f e).mul (hΓ_cd τ σ (α j)))
      have hC : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
          (fun x => ∑ j : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x τ f (α j) *
              covDeriv04 g 4 (ikW4 g Z ω_skew) x (Fin.cons e (Function.update α j τ))) :=
        IsSmoothLinCombOn.sum Finset.univ fun j _ =>
          IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
            (hDW_mem (Fin.cons e (Function.update α j τ))).smul_smooth (hΓ_cd τ f (α j))
      refine ((hA.sub hB).add hC).congr fun x hx => ?_
      rw [covDeriv04_cons, Fin.sum_univ_succ (n := 4)]
      have hu0 : ∀ σ : Fin 4,
          Function.update (Fin.cons e α : Fin 5 → Fin 4) 0 σ = (Fin.cons σ α : Fin 5 → Fin 4) := by
        intro σ; ext r; refine Fin.cases ?_ ?_ r <;> simp
      have hus : ∀ (j : Fin 4) (τ : Fin 4),
          Function.update (Fin.cons e α : Fin 5 → Fin 4) j.succ τ =
            (Fin.cons e (Function.update α j τ) : Fin 5 → Fin 4) := by
        intro j τ; ext r; refine Fin.cases ?_ ?_ r
        · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero, Fin.cons_zero]
        · intro i; by_cases hij : i = j
          · subst hij; simp
          · have hs : i.succ ≠ j.succ := Fin.succ_inj.not.mpr hij
            simp [hij, hs]
      try simp only [Fin.cons_zero, Fin.cons_succ]
      simp_rw [hu0, hus]
      have hd_DW :
          pderiv4 f (fun y => covDeriv04 g 4 (ikW4 g Z ω_skew) y (Fin.cons e α)) x =
            pderiv4 f (pderiv4 e (fun y => ikW4 g Z ω_skew y α)) x -
              ∑ j : Fin 4, ∑ τ : Fin 4,
                (pderiv4 f (fun y => christoffel4 g y τ e (α j)) x *
                  ikW4 g Z ω_skew x (Function.update α j τ) +
                 christoffel4 g x τ e (α j) *
                  pderiv4 f (fun y => ikW4 g Z ω_skew y (Function.update α j τ)) x) := by
        simp_rw [covDeriv04_cons]
        have hd1 : DifferentiableAt ℝ (pderiv4 e (fun y => ikW4 g Z ω_skew y α)) x :=
          (((contDiffOn_pderiv4_top e hU (hW_cd α)).contDiffAt
            (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        have hd_Γ : ∀ j τ : Fin 4, DifferentiableAt ℝ (fun y => christoffel4 g y τ e (α j)) x :=
          fun j τ => (((hΓ_cd τ e (α j)).contDiffAt (hU.mem_nhds hx)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hd_W' : ∀ γ : Fin 4 → Fin 4, DifferentiableAt ℝ (fun y => ikW4 g Z ω_skew y γ) x :=
          fun γ => (((hW_cd γ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
            one_ne_zero
        rw [pderiv4_sub hd1 (DifferentiableAt.fun_sum fun j _ =>
          DifferentiableAt.fun_sum fun τ _ => (hd_Γ j τ).fun_mul (hd_W' _)) f]
        congr 1
        rw [pderiv4_sum Finset.univ (fun j _ =>
          DifferentiableAt.fun_sum fun τ _ => (hd_Γ j τ).fun_mul (hd_W' _)) f]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pderiv4_sum Finset.univ (fun τ _ => (hd_Γ j τ).fun_mul (hd_W' _)) f]
        exact Finset.sum_congr rfl fun τ _ => pderiv4_mul (hd_Γ j τ) (hd_W' _) f
      rw [hd_DW]
      have hσ : ∀ σ : Fin 4,
          covDeriv04 g 4 (ikW4 g Z ω_skew) x (Fin.cons σ α) =
            pderiv4 σ (fun y => ikW4 g Z ω_skew y α) x -
              ∑ j : Fin 4, ∑ τ : Fin 4,
                christoffel4 g x τ σ (α j) * ikW4 g Z ω_skew x (Function.update α j τ) :=
        fun σ => covDeriv04_cons g 4 (ikW4 g Z ω_skew) x σ α
      simp_rw [hσ, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      ring
    refine (IsSmoothLinCombOn.sum Finset.univ fun f _ =>
      IsSmoothLinCombOn.sum Finset.univ fun e _ =>
        (hfe f e).smul_smooth (hgi_cd f e)).congr fun x _ => ?_
    unfold waveOp4 trace014
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  -- Step 2: First-order decomposition `D_e W = ℒ_Z (D_e R) + S_rem` with `S_rem ∈ ℳ(B, P)`
  let S_rem : Tensor04 5 := fun x β =>
    let e := β 0
    let γ : Fin 4 → Fin 4 := fun j => β j.succ
    ∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, (g x)⁻¹ μ ρ *
      ((1 / 2 : ℝ) * ikP4 g Z ω_skew x ![γ j, μ, e] *
          riemannTensor04 g x (Function.update γ j ρ) -
       ikB4 g Z ω_skew x ![γ j, μ] *
          covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)))
  have hDW_split : ∀ x ∈ U, ∀ β : Fin 5 → Fin 4,
      covDeriv04 g 4 (ikW4 g Z ω_skew) x β =
        lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)) x β + S_rem x β := by
    intro x hx β
    let e := β 0
    let γ : Fin 4 → Fin 4 := fun j => β j.succ
    have hβ : β = Fin.cons e γ := by ext m; refine Fin.cases ?_ ?_ m <;> simp [e, γ]
    have hLR_cd : ∀ δ : Fin 4 → Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDeriv04 Z 4 (riemannTensor04 g) y δ) U := by
      intro δ; unfold lieDeriv04
      exact (ContDiffOn.sum fun σ _ => (hZ σ).mul (contDiffOn_pderiv4_top σ hU (hR_cd δ))).add
        (ContDiffOn.sum fun j _ => ContDiffOn.sum fun ρ _ =>
          (contDiffOn_pderiv4_top (δ j) hU (hZ ρ)).mul (hR_cd _))
    have hRlow_cd := fun a b c d => contDiffOn_riemannLow4 hU hg.smooth hdet a b c d
    have hbox_cd : ∀ δ : Fin 4 → Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => boxProdR4 g (ikB4 g Z ω_skew) y δ) U := by
      intro δ; unfold boxProdR4
      refine ContDiffOn.sum fun σ _ => ContDiffOn.sum fun τ _ => (hgi_cd σ τ).mul ?_
      exact ((((hB_cd _).mul (hRlow_cd _ _ _ _)).add ((hB_cd _).mul (hRlow_cd _ _ _ _))).add
             ((hB_cd _).mul (hRlow_cd _ _ _ _))).add ((hB_cd _).mul (hRlow_cd _ _ _ _))
    have hD_sub : covDeriv04 g 4 (ikW4 g Z ω_skew) x (Fin.cons e γ) =
        covDeriv04 g 4 (lieDeriv04 Z 4 (riemannTensor04 g)) x (Fin.cons e γ) -
        covDeriv04 g 4 (boxProdR4 g (ikB4 g Z ω_skew)) x (Fin.cons e γ) := by
      rw [covDeriv04_cons, covDeriv04_cons, covDeriv04_cons]
      have hd1 : DifferentiableAt ℝ (fun y => lieDeriv04 Z 4 (riemannTensor04 g) y γ) x :=
        (((hLR_cd γ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hd2 : DifferentiableAt ℝ (fun y => boxProdR4 g (ikB4 g Z ω_skew) y γ) x :=
        (((hbox_cd γ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      unfold ikW4
      rw [pderiv4_sub hd1 hd2 e]
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    have hD_LR : covDeriv04 g 4 (lieDeriv04 Z 4 (riemannTensor04 g)) x (Fin.cons e γ) =
        lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)) x (Fin.cons e γ) +
        ∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
          (g x)⁻¹ μ ρ * deformConnLow4 g Z x (γ j) e μ *
            riemannTensor04 g x (Function.update γ j ρ) := by
      have hc := covDeriv04_lieDeriv04_comm hg hZ2 (fun δ => (hR_cd δ).of_le (by simp)) hx e γ
      have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
        have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
        simpa [Matrix.transpose_apply] using this
      have hup_sum :
          (∑ j : Fin 4, ∑ ρ : Fin 4,
            deformConnUp4 g Z x (γ j) e ρ * riemannTensor04 g x (Function.update γ j ρ)) =
          (∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
            (g x)⁻¹ μ ρ * deformConnLow4 g Z x (γ j) e μ *
              riemannTensor04 g x (Function.update γ j ρ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold deformConnUp4
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => by
          rw [his ρ μ]
      rw [hup_sum] at hc; linarith
    let T_slot : Fin 4 → Tensor04 6 := fun j z δ =>
      let γ' : Fin 4 → Fin 4 := fun i => δ i.succ.succ
      ikB4 g Z ω_skew z ![γ' j, δ 0] * riemannTensor04 g z (Function.update γ' j (δ 1))
    have hbox_eq_slots : ∀ z : Vec4, ∀ δ : Fin 4 → Fin 4,
        boxProdR4 g (ikB4 g Z ω_skew) z δ =
          ∑ j : Fin 4, trace014 g 4 (T_slot j) z δ := by
      intro z δ
      unfold boxProdR4 trace014
      conv_rhs => rw [Fin.sum_univ_four]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hfac4 : ∀ a b0 b1 b2 b3 : ℝ,
          a * b0 + a * b1 + a * b2 + a * b3 = a * (b0 + b1 + b2 + b3) := by intros; ring
      rw [hfac4]; rfl
    have hT_slot_cd : ∀ (j : Fin 4) (δ : Fin 6 → Fin 4),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T_slot j z δ) U :=
      fun j δ => (hB_cd _).mul (hR_cd _)
    have hD_Tslot : ∀ (j : Fin 4) (μ ρ : Fin 4),
        covDeriv04 g 6 (T_slot j) x (Fin.cons e (Fin.cons μ (Fin.cons ρ γ))) =
          covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
            riemannTensor04 g x (Function.update γ j ρ) +
          ikB4 g Z ω_skew x ![γ j, μ] *
            covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)) := by
      intro j μ ρ
      have hc2 : (![e, γ j, μ] : Fin 3 → Fin 4) = Fin.cons e ![γ j, μ] := by
        ext i; fin_cases i <;> rfl
      rw [covDeriv04_cons, hc2, covDeriv04_cons, covDeriv04_cons]
      have hdB : DifferentiableAt ℝ (fun y => ikB4 g Z ω_skew y ![γ j, μ]) x :=
        (((hB_cd ![γ j, μ]).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hdR : DifferentiableAt ℝ (fun y => riemannTensor04 g y (Function.update γ j ρ)) x :=
        (((hR_cd _).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hfn : (fun y => T_slot j y (Fin.cons μ (Fin.cons ρ γ))) =
          (fun y => ikB4 g Z ω_skew y ![γ j, μ] *
            riemannTensor04 g y (Function.update γ j ρ)) := by
        ext y; dsimp [T_slot]; simp only [Fin.cons_zero, Fin.cons_succ]; rfl
      rw [hfn, pderiv4_mul hdB hdR e, Fin.sum_univ_succ (n := 5), Fin.sum_univ_succ (n := 4), Fin.sum_univ_two]
      have hu0 : ∀ τ : Fin 4,
          Function.update (Fin.cons μ (Fin.cons ρ γ) : Fin 6 → Fin 4) 0 τ =
            (Fin.cons τ (Fin.cons ρ γ) : Fin 6 → Fin 4) := by
        intro τ; ext r; refine Fin.cases ?_ ?_ r <;> simp
      have hu1 : ∀ τ : Fin 4,
          Function.update (Fin.cons μ (Fin.cons ρ γ) : Fin 6 → Fin 4) (0 : Fin 5).succ τ =
            (Fin.cons μ (Fin.cons τ γ) : Fin 6 → Fin 4) := by
        intro τ; ext r; refine Fin.cases ?_ ?_ r
        · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
        · intro s; refine Fin.cases ?_ ?_ s
          · simp
          · intro i
            have hne : i.succ.succ ≠ (0 : Fin 5).succ :=
              Fin.succ_inj.not.mpr (Fin.succ_ne_zero i)
            rw [Function.update_of_ne hne, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
      have hus : ∀ (i : Fin 4) (τ : Fin 4),
          Function.update (Fin.cons μ (Fin.cons ρ γ) : Fin 6 → Fin 4) i.succ.succ τ =
            (Fin.cons μ (Fin.cons ρ (Function.update γ i τ)) : Fin 6 → Fin 4) := by
        intro i τ; ext r; refine Fin.cases ?_ ?_ r
        · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
        · intro s; refine Fin.cases ?_ ?_ s
          · rw [Function.update_of_ne (Fin.succ_inj.not.mpr (Fin.succ_ne_zero i).symm),
                Fin.cons_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero]
          · intro m; by_cases hm : m = i
            · subst hm; simp
            · have hs1 : m.succ ≠ i.succ := Fin.succ_inj.not.mpr hm
              have hs2 : m.succ.succ ≠ i.succ.succ := Fin.succ_inj.not.mpr hs1
              simp [hm, hs2]
      try simp only [Fin.cons_zero, Fin.cons_succ]
      simp_rw [hu0, hu1, hus]
      have h20 : ∀ τ : Fin 4, Function.update (![γ j, μ] : Fin 2 → Fin 4) 0 τ = ![τ, μ] := by
        intro τ; ext i; fin_cases i <;> simp
      have h21 : ∀ τ : Fin 4, Function.update (![γ j, μ] : Fin 2 → Fin 4) 1 τ = ![γ j, τ] := by
        intro τ; ext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      simp_rw [h20, h21]
      dsimp only [T_slot]
      have hc6 : ∀ (a b : Fin 4) (f : Fin 4 → Fin 4),
          (Fin.cons a (Fin.cons b f) : Fin 6 → Fin 4) 1 = b := fun _ _ _ => rfl
      have heta4 : ∀ (f : Fin 4 → Fin 4), (fun i : Fin 4 => f i) = f := fun _ => rfl
      simp only [Fin.cons_zero, Fin.cons_succ, hc6, heta4]
      have hij_split :
          (∑ i : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x τ e (γ i) *
              (ikB4 g Z ω_skew x ![Function.update γ i τ j, μ] *
               riemannTensor04 g x (Function.update (Function.update γ i τ) j ρ))) =
          (∑ τ : Fin 4, christoffel4 g x τ e (γ j) *
            (ikB4 g Z ω_skew x ![τ, μ] * riemannTensor04 g x (Function.update γ j ρ))) +
          (∑ i : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x τ e (Function.update γ j ρ i) *
              (ikB4 g Z ω_skew x ![γ j, μ] *
               riemannTensor04 g x (Function.update (Function.update γ j ρ) i τ))) -
          (∑ τ : Fin 4, christoffel4 g x τ e ρ *
            (ikB4 g Z ω_skew x ![γ j, μ] * riemannTensor04 g x (Function.update γ j τ))) := by
        have hi_term : ∀ i : Fin 4,
            (∑ τ : Fin 4,
              christoffel4 g x τ e (γ i) *
                (ikB4 g Z ω_skew x ![Function.update γ i τ j, μ] *
                 riemannTensor04 g x (Function.update (Function.update γ i τ) j ρ))) -
            (∑ τ : Fin 4,
              christoffel4 g x τ e (Function.update γ j ρ i) *
                (ikB4 g Z ω_skew x ![γ j, μ] *
                 riemannTensor04 g x (Function.update (Function.update γ j ρ) i τ))) =
            if i = j then
              (∑ τ : Fin 4, christoffel4 g x τ e (γ j) *
                (ikB4 g Z ω_skew x ![τ, μ] * riemannTensor04 g x (Function.update γ j ρ))) -
              (∑ τ : Fin 4, christoffel4 g x τ e ρ *
                (ikB4 g Z ω_skew x ![γ j, μ] * riemannTensor04 g x (Function.update γ j τ)))
            else 0 := by
          intro i
          by_cases h : i = j
          · subst h
            simp only [↓reduceIte, Function.update_self, Function.update_idem]
          · simp only [h, ↓reduceIte]
            have h1 : ∀ τ : Fin 4, Function.update γ i τ j = γ j :=
              fun τ => Function.update_of_ne (Ne.symm h) _ _
            have h2 : Function.update γ j ρ i = γ i :=
              Function.update_of_ne h _ _
            have h3 : ∀ τ : Fin 4,
                Function.update (Function.update γ i τ) j ρ =
                  Function.update (Function.update γ j ρ) i τ :=
              fun τ => Function.update_comm h _ _ _
            simp_rw [h1, h2, h3]; ring
        have hsum_diff := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hi_term i)
        rw [Finset.sum_sub_distrib] at hsum_diff
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_diff
        linarith
      rw [hij_split, sub_mul, add_mul, mul_sub]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      have hcomm :
          (∑ i : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x τ e (Function.update γ j ρ i) *
              (ikB4 g Z ω_skew x ![γ j, μ] *
               riemannTensor04 g x (Function.update (Function.update γ j ρ) i τ))) =
          (∑ i : Fin 4, ∑ τ : Fin 4,
            ikB4 g Z ω_skew x ![γ j, μ] *
              (christoffel4 g x τ e (Function.update γ j ρ i) *
               riemannTensor04 g x (Function.update (Function.update γ j ρ) i τ))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ => by ring
      have hcomm0 :
          (∑ τ : Fin 4, christoffel4 g x τ e (γ j) *
            (ikB4 g Z ω_skew x ![τ, μ] * riemannTensor04 g x (Function.update γ j ρ))) =
          (∑ τ : Fin 4, (christoffel4 g x τ e (γ j) * ikB4 g Z ω_skew x ![τ, μ]) *
            riemannTensor04 g x (Function.update γ j ρ)) :=
        Finset.sum_congr rfl fun τ _ => by ring
      have hcomm1 :
          (∑ τ : Fin 4, christoffel4 g x τ e μ *
            (ikB4 g Z ω_skew x ![γ j, τ] * riemannTensor04 g x (Function.update γ j ρ))) =
          (∑ τ : Fin 4, (christoffel4 g x τ e μ * ikB4 g Z ω_skew x ![γ j, τ]) *
            riemannTensor04 g x (Function.update γ j ρ)) :=
        Finset.sum_congr rfl fun τ _ => by ring
      rw [hcomm, hcomm0, hcomm1]
      ring
    have hD_box : covDeriv04 g 4 (boxProdR4 g (ikB4 g Z ω_skew)) x (Fin.cons e γ) =
        ∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, (g x)⁻¹ μ ρ *
          (covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
            riemannTensor04 g x (Function.update γ j ρ) +
           ikB4 g Z ω_skew x ![γ j, μ] *
            covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ))) := by
      have htr_cd : ∀ j : Fin 4, ∀ δ : Fin 4 → Fin 4,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun z => trace014 g 4 (T_slot j) z δ) U :=
        fun j δ => ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
          (hgi_cd p q).mul (hT_slot_cd j _)
      have hlin_sum :
          covDeriv04 g 4 (boxProdR4 g (ikB4 g Z ω_skew)) x (Fin.cons e γ) =
            ∑ j : Fin 4, covDeriv04 g 4 (trace014 g 4 (T_slot j)) x (Fin.cons e γ) := by
        rw [covDeriv04_cons]
        simp_rw [hbox_eq_slots, covDeriv04_cons]
        have hd_j : ∀ j : Fin 4, DifferentiableAt ℝ (fun z => trace014 g 4 (T_slot j) z γ) x :=
          fun j => (((htr_cd j γ).contDiffAt (hU.mem_nhds hx)).of_le
            (by simp)).differentiableAt one_ne_zero
        rw [pderiv4_sum Finset.univ (fun j _ => hd_j j) e]
        simp_rw [Finset.mul_sum]
        simp only [Fin.sum_univ_four]; ring
      rw [hlin_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [covDeriv04_trace014 hg (fun δ => (hT_slot_cd j δ).of_le (by simp)) hx e γ]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => by
        rw [hD_Tslot j μ ρ]
    rw [hβ, hD_sub, hD_LR, hD_box]
    dsimp only [S_rem]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hdiff_j :
        (∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
          (g x)⁻¹ μ ρ * deformConnLow4 g Z x (γ j) e μ *
            riemannTensor04 g x (Function.update γ j ρ)) -
        (∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, (g x)⁻¹ μ ρ *
          (covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
            riemannTensor04 g x (Function.update γ j ρ) +
           ikB4 g Z ω_skew x ![γ j, μ] *
            covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)))) =
        (∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, (g x)⁻¹ μ ρ *
          ((1 / 2 : ℝ) * ikP4 g Z ω_skew x ![γ j, μ, e] *
            riemannTensor04 g x (Function.update γ j ρ) -
           ikB4 g Z ω_skew x ![γ j, μ] *
            covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hd := deformConnLow4_sub_covDeriv_ikB4 hg hZ hω hx (γ j) e μ
      have hlin :
          deformConnLow4 g Z x (γ j) e μ * riemannTensor04 g x (Function.update γ j ρ) -
            (covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
              riemannTensor04 g x (Function.update γ j ρ) +
             ikB4 g Z ω_skew x ![γ j, μ] *
              covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ))) =
          (deformConnLow4 g Z x (γ j) e μ -
              covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ]) *
            riemannTensor04 g x (Function.update γ j ρ) -
          ikB4 g Z ω_skew x ![γ j, μ] *
            covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)) := by
        ring
      have hpull_g :
          (g x)⁻¹ μ ρ * deformConnLow4 g Z x (γ j) e μ *
              riemannTensor04 g x (Function.update γ j ρ) -
            (g x)⁻¹ μ ρ *
              (covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
                riemannTensor04 g x (Function.update γ j ρ) +
               ikB4 g Z ω_skew x ![γ j, μ] *
                covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ))) =
          (g x)⁻¹ μ ρ *
            (deformConnLow4 g Z x (γ j) e μ * riemannTensor04 g x (Function.update γ j ρ) -
              (covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
                riemannTensor04 g x (Function.update γ j ρ) +
               ikB4 g Z ω_skew x ![γ j, μ] *
                covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)))) := by
        ring
      rw [hpull_g, hlin, hd]
    linarith
  -- Step 3: `S_rem` lies in the `(B, P)` sub-basis, so `covDeriv04 g 5 S_rem ∈ ℳ(fullJet)`
  let bpBasis : (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4) → Vec4 → ℝ
    | Sum.inl (a, b) => fun x => ikB4 g Z ω_skew x ![a, b]
    | Sum.inr (a, b, c) => fun x => ikP4 g Z ω_skew x ![a, b, c]
  have hbp_diff : ∀ m : (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4),
      DifferentiableOn ℝ (bpBasis m) U := by
    intro m; rcases m with ⟨a, b⟩ | ⟨a, b, c⟩
    · exact (hB_cd ![a, b]).differentiableOn (by simp)
    · exact (hP_cd ![a, b, c]).differentiableOn (by simp)
  have hbp_jet_in_full :
      ∀ p : ((Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4)) × Option (Fin 4),
        IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
          (match p.2 with
           | none => bpBasis p.1
           | some μ => pderiv4 μ (bpBasis p.1)) := by
    intro p; rcases p with ⟨⟨a, b⟩ | ⟨a, b, c⟩, none | μ⟩
    · exact mem_ikFullJet_trans g L Z ω_skew (Sum.inl (a, b), none)
    · exact mem_ikFullJet_trans g L Z ω_skew (Sum.inl (a, b), some μ)
    · exact mem_ikFullJet_trans g L Z ω_skew (Sum.inr (Sum.inr (a, b, c)), none)
    · exact mem_ikFullJet_trans g L Z ω_skew (Sum.inr (Sum.inr (a, b, c)), some μ)
  have hS_rem_bp : ∀ β : Fin 5 → Fin 4,
      IsSmoothLinCombOn U bpBasis (fun x => S_rem x β) := by
    intro β
    refine (IsSmoothLinCombOn.sum Finset.univ fun j _ =>
      IsSmoothLinCombOn.sum Finset.univ fun μ _ =>
        IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
          ((((IsSmoothLinCombOn.basis bpBasis (Sum.inr (β j.succ, μ, β 0))).smul_smooth
              contDiffOn_const).mul_smooth (hR_cd (Function.update (fun i => β i.succ) j ρ))).sub
           ((IsSmoothLinCombOn.basis bpBasis (Sum.inl (β j.succ, μ))).mul_smooth
              (hDR_cd (Fin.cons (β 0) (Function.update (fun i => β i.succ) j ρ))))).smul_smooth
                (hgi_cd μ ρ)).congr fun x _ => rfl
  have hS_rem_full : ∀ β : Fin 5 → Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew) (fun x => S_rem x β) :=
    fun β => (hS_rem_bp β).map_basis fun m => hbp_jet_in_full (m, none)
  have hDS_rem_full : ∀ f e : Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => covDeriv04 g 5 S_rem x (Fin.cons f (Fin.cons e α))) := by
    intro f e
    have hp_mem : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (pderiv4 f (fun y => S_rem y (Fin.cons e α))) :=
      ((hS_rem_bp (Fin.cons e α)).pderiv4_jet hU hbp_diff f).map_basis hbp_jet_in_full
    have hc_mem : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ j : Fin 5, ∑ τ : Fin 4,
          christoffel4 g x τ f ((Fin.cons e α : Fin 5 → Fin 4) j) *
            S_rem x (Function.update (Fin.cons e α : Fin 5 → Fin 4) j τ)) :=
      IsSmoothLinCombOn.sum Finset.univ fun j _ =>
        IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
          (hS_rem_full _).smul_smooth (hΓ_cd _ _ _)
    exact (hp_mem.sub hc_mem).congr fun x _ => covDeriv04_cons g 5 S_rem x f (Fin.cons e α)
  -- Step 4: `trace014 g 4 (D (ℒ_Z (D R))) · α ∈ ℳ(fullJet)`
  have hD_LDR_mem : ∀ f e : Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g))) x
          (Fin.cons f (Fin.cons e α)) -
          lieDeriv04 Z 6 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) x
            (Fin.cons f (Fin.cons e α))) := by
    intro f e
    refine (IsSmoothLinCombOn.sum Finset.univ fun j _ =>
      IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
        (mem_ikFullJet_deformConnUp4 hg L Z hZ hω ((Fin.cons e α : Fin 5 → Fin 4) j) f ρ).mul_smooth
          (hDR_cd (Function.update (Fin.cons e α : Fin 5 → Fin 4) j ρ))).congr fun x hx => ?_
    exact covDeriv04_lieDeriv04_comm hg hZ2 (fun δ => (hDR_cd δ).of_le (by simp))
      hx f (Fin.cons e α)
  have hL_boxR_mem :
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => lieDeriv04 Z 4
          (trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)))) x α) := by
    let es : Fin 8 → Equiv.Perm (Fin 8) :=
      ![ikPerm8_1, ikPerm8_2, ikPerm8_3, ikPerm8_4, ikPerm8_5, ikPerm8_6, ikPerm8_7, ikPerm8_8]
    let Q_term : Fin 8 → Tensor04 4 := fun m =>
      trace014 g 4 (trace014 g 6 (fun z γ =>
        riemannLow4 g z ((γ ∘ es m) 0) ((γ ∘ es m) 1) ((γ ∘ es m) 2) ((γ ∘ es m) 3) *
          riemannLow4 g z ((γ ∘ es m) 4) ((γ ∘ es m) 5) ((γ ∘ es m) 6) ((γ ∘ es m) 7)))
    have hRlow_cd2 := fun a b c d => contDiffOn_riemannLow4 hU hg.smooth hdet a b c d
    have hQ_cd : ∀ (m : Fin 8) (δ : Fin 4 → Fin 4),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Q_term m z δ) U := by
      intro m δ; dsimp only [Q_term, trace014]
      exact ContDiffOn.sum fun f _ => ContDiffOn.sum fun e _ =>
        (hgi_cd f e).mul (ContDiffOn.sum fun τ _ => ContDiffOn.sum fun s _ =>
          (hgi_cd τ s).mul ((hRlow_cd2 _ _ _ _).mul (hRlow_cd2 _ _ _ _)))
    have hQ_eq : ∀ y ∈ U, ∀ δ : Fin 4 → Fin 4,
        trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) y δ =
          ∑ m : Fin 8, Q_term m y δ := by
      intro y hy δ
      have hw := vacuum_wave_riemannLow4 hg_vac hy (δ 0) (δ 1) (δ 2) (δ 3)
      have hcons6 : ∀ f e : Fin 4,
          Fin.cons f (Fin.cons e δ) = ![f, e, δ 0, δ 1, δ 2, δ 3] := by
        intro f e; ext i; fin_cases i <;> rfl
      have hlhs : trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) y δ =
          ∑ f : Fin 4, ∑ e : Fin 4,
            (g y)⁻¹ f e *
              covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) y ![f, e, δ 0, δ 1, δ 2, δ 3] :=
        Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => by
          rw [hcons6 f e]
      rw [hlhs, hw]
      dsimp only [Q_term, trace014]
      trans (∑ f : Fin 4, ∑ e : Fin 4, ∑ m : Fin 8, (g y)⁻¹ f e *
        ∑ τ : Fin 4, ∑ s : Fin 4, (g y)⁻¹ τ s *
          (let γ : Fin 8 → Fin 4 := Fin.cons τ (Fin.cons s (Fin.cons f (Fin.cons e δ)))
           riemannLow4 g y ((γ ∘ es m) 0) ((γ ∘ es m) 1) ((γ ∘ es m) 2) ((γ ∘ es m) 3) *
             riemannLow4 g y ((γ ∘ es m) 4) ((γ ∘ es m) 5) ((γ ∘ es m) 6) ((γ ∘ es m) 7)))
      · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Fin.sum_univ_eight]
        have hr4 : ∀ τ u v : Fin 4,
            riemann4 g y τ u f v = ∑ s : Fin 4, (g y)⁻¹ τ s * riemannLow4 g y s u f v :=
          fun τ u v => riemann4_eq_inv_mul_riemannLow4 hg hy τ u f v
        simp_rw [hr4]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hfac8_l : ∀ a a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : ℝ,
            a * a0 * b0 + a * a1 * b1 + a * a2 * b2 + a * a3 * b3 +
            a * a4 * b4 + a * a5 * b5 + a * a6 * b6 + a * a7 * b7 =
              a * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 +
                   a4 * b4 + a5 * b5 + a6 * b6 + a7 * b7) := by intros; ring
        have hfac8_r : ∀ a c0 c1 c2 c3 c4 c5 c6 c7 : ℝ,
            a * c0 + a * c1 + a * c2 + a * c3 + a * c4 + a * c5 + a * c6 + a * c7 =
              a * (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) := by intros; ring
        rw [hfac8_l, hfac8_r]
        exact congr_arg ((g y)⁻¹ τ s * ·) rfl
      · trans (∑ f : Fin 4, ∑ m : Fin 8, ∑ e : Fin 4, (g y)⁻¹ f e *
          ∑ τ : Fin 4, ∑ s : Fin 4, (g y)⁻¹ τ s *
            (let γ : Fin 8 → Fin 4 := Fin.cons τ (Fin.cons s (Fin.cons f (Fin.cons e δ)))
             riemannLow4 g y ((γ ∘ es m) 0) ((γ ∘ es m) 1) ((γ ∘ es m) 2) ((γ ∘ es m) 3) *
               riemannLow4 g y ((γ ∘ es m) 4) ((γ ∘ es m) 5) ((γ ∘ es m) 6) ((γ ∘ es m) 7)))
        · exact Finset.sum_congr rfl fun f _ => Finset.sum_comm
        · rw [Finset.sum_comm]
    refine (IsSmoothLinCombOn.sum Finset.univ fun m _ =>
      mem_ikFullJet_lieDeriv_double_trace_perm hg L Z hZ hω_skew (es m) α).congr fun x hx => ?_
    unfold lieDeriv04
    have hev : (fun y => trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) y α) =ᶠ[nhds x]
        (fun y => ∑ m : Fin 8, Q_term m y α) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hQ_eq y hy α
    have hd_m : ∀ m : Fin 8, DifferentiableAt ℝ (fun y => Q_term m y α) x :=
      fun m => (((hQ_cd m α).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hp_sum : ∀ σ : Fin 4,
        pderiv4 σ (fun y => trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) y α) x =
          ∑ m : Fin 8, pderiv4 σ (fun y => Q_term m y α) x := by
      intro σ
      rw [pderiv4_eq_of_eventuallyEq hev σ,
          pderiv4_sum Finset.univ (fun m _ => hd_m m) σ]
    simp_rw [hp_sum, hQ_eq x hx, Finset.mul_sum]
    dsimp only [Q_term]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
    · trans (∑ j : Fin 4, ∑ m : Fin 8, ∑ ρ : Fin 4,
        pderiv4 (α j) (fun y => Z y ρ) x * Q_term m x (Function.update α j ρ))
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · rw [Finset.sum_comm]
  have htr_LDR_mem :
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => trace014 g 4
          (covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)))) x α) := by
    have hcomm_sum : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ f : Fin 4, ∑ e : Fin 4,
          (g x)⁻¹ f e *
            (covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α)) -
             lieDeriv04 Z 6 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α)))) :=
      IsSmoothLinCombOn.sum Finset.univ fun f _ =>
        IsSmoothLinCombOn.sum Finset.univ fun e _ =>
          (hD_LDR_mem f e).smul_smooth (hgi_cd f e)
    have htr_pi : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ f : Fin 4, ∑ e : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          ((g x)⁻¹ f e * (g x)⁻¹ ρ σ *
            covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x (Fin.cons ρ (Fin.cons e α))) *
            lieDerivMetric4 Z g x f σ) :=
      IsSmoothLinCombOn.sum Finset.univ fun f _ =>
        IsSmoothLinCombOn.sum Finset.univ fun e _ =>
          IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
            IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
              (mem_ikFullJet_Pi hg L Z hω_skew f σ).smul_smooth
                (((hgi_cd f e).mul (hgi_cd ρ σ)).mul (hDDR_cd _))
    refine ((hcomm_sum.add hL_boxR_mem).add htr_pi).congr fun x hx => ?_
    have htr4 := lieDeriv04_trace014 hg hZ1 (fun δ => (hDDR_cd δ).of_le (by simp)) hx α
    dsimp only [trace014] at htr4 ⊢
    have h1 :
        (∑ f : Fin 4, ∑ e : Fin 4,
          (g x)⁻¹ f e *
            (covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α)) -
             lieDeriv04 Z 6 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α)))) =
        (∑ f : Fin 4, ∑ e : Fin 4,
          (g x)⁻¹ f e *
            covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α))) -
        (∑ f : Fin 4, ∑ e : Fin 4,
          (g x)⁻¹ f e *
            lieDeriv04 Z 6 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    have h2 :
        (∑ f : Fin 4, ∑ e : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          ((g x)⁻¹ f e * (g x)⁻¹ ρ σ *
            covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x (Fin.cons ρ (Fin.cons e α))) *
            lieDerivMetric4 Z g x f σ) =
        (∑ f : Fin 4, ∑ e : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (g x)⁻¹ f e * (g x)⁻¹ ρ σ * lieDerivMetric4 Z g x f σ *
            covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x (Fin.cons ρ (Fin.cons e α))) :=
      Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
    rw [h1, h2]; linarith
  -- Step 5: Combine `waveOp4 g (W · α) = (waveOp4 - trace014 D² W) + trace014 D(ℒ_Z D R) + trace014 D S_rem`
  have htr_Srem_mem :
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => trace014 g 4 (covDeriv04 g 5 S_rem) x α) :=
    IsSmoothLinCombOn.sum Finset.univ fun f _ =>
      IsSmoothLinCombOn.sum Finset.univ fun e _ =>
        (hDS_rem_full f e).smul_smooth (hgi_cd f e)
  refine ((hwave_diff.add htr_LDR_mem).add htr_Srem_mem).congr fun x hx => ?_
  have hLDR_cd : ∀ β : Fin 5 → Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)) y β) U := by
    intro β; unfold lieDeriv04
    exact (ContDiffOn.sum fun σ _ => (hZ σ).mul (contDiffOn_pderiv4_top σ hU (hDR_cd β))).add
      (ContDiffOn.sum fun j _ => ContDiffOn.sum fun ρ _ =>
        (contDiffOn_pderiv4_top (β j) hU (hZ ρ)).mul (hDR_cd _))
  have hS_cd : ∀ β : Fin 5 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => S_rem y β) U := by
    intro β; dsimp only [S_rem]
    exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ρ _ =>
      (hgi_cd μ ρ).mul (((contDiffOn_const.mul (hP_cd _)).mul (hR_cd _)).sub
        ((hB_cd _).mul (hDR_cd _)))
  have hD_add : ∀ f e : Fin 4,
      covDeriv04 g 5 (covDeriv04 g 4 (ikW4 g Z ω_skew)) x (Fin.cons f (Fin.cons e α)) =
        covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g))) x
          (Fin.cons f (Fin.cons e α)) +
        covDeriv04 g 5 S_rem x (Fin.cons f (Fin.cons e α)) := by
    intro f e
    rw [covDeriv04_cons, covDeriv04_cons, covDeriv04_cons]
    have hev : (fun y => covDeriv04 g 4 (ikW4 g Z ω_skew) y (Fin.cons e α)) =ᶠ[nhds x]
        (fun y => lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)) y (Fin.cons e α) +
          S_rem y (Fin.cons e α)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hDW_split y hy (Fin.cons e α)
    have hd1 : DifferentiableAt ℝ
        (fun y => lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)) y (Fin.cons e α)) x :=
      (((hLDR_cd _).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun y => S_rem y (Fin.cons e α)) x :=
      (((hS_cd _).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    rw [pderiv4_eq_of_eventuallyEq hev f, pderiv4_add hd1 hd2 f]
    simp_rw [hDW_split x hx, mul_add, Finset.sum_add_distrib]; ring
  have htr_add :
      trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (ikW4 g Z ω_skew))) x α =
        trace014 g 4 (covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)))) x α +
        trace014 g 4 (covDeriv04 g 5 S_rem) x α := by
    unfold trace014
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hD_add f e]; ring
  linarith


/-! #### Palatini curvature-deformation identity, Ionescu–Klainerman Lemma 2.7, and Proposition 2.9 / `(2.25)` -/

/-- Index type for the `352` 0-jet scalar fields `(W_{abcd}, B_{ab}, Ḃ_{ab}, P_{abc})`. -/
abbrev ikZeroJetIdx4 : Type := ikWaveIdx4 ⊕ ikBaseTransIdx4

/-- 0-jet scalar family `(W, B, Ḃ, P)` used on the RHS of the 0-order transport equations
(Ionescu–Klainerman 2013, Lemma 2.7 & Proposition 2.9). -/
def ikZeroJetField4 (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) :
    ikZeroJetIdx4 → Vec4 → ℝ
  | Sum.inl i => ikWaveField4 g Z ω_skew i
  | Sum.inr b => ikBaseTransField4 g L Z ω_skew b

private lemma mem_ikZeroJet_W {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => ikW4 g Z ω_skew x α) := by
  have hα : α = ![α 0, α 1, α 2, α 3] := by ext i; fin_cases i <;> rfl
  conv => arg 3; rw [hα]
  exact IsSmoothLinCombOn.basis (ikZeroJetField4 g L Z ω_skew)
    (Sum.inl (α 0, α 1, α 2, α 3))

private lemma mem_ikZeroJet_B {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => ikB4 g Z ω_skew x ![a, b]) :=
  IsSmoothLinCombOn.basis (ikZeroJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inl (a, b)))

private lemma mem_ikZeroJet_Bdot {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => ikBdot4 g L Z ω_skew x ![a, b]) :=
  IsSmoothLinCombOn.basis (ikZeroJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inr (Sum.inl (a, b))))

private lemma mem_ikZeroJet_P {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (a b c : Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => ikP4 g Z ω_skew x ![a, b, c]) :=
  IsSmoothLinCombOn.basis (ikZeroJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inr (Sum.inr (a, b, c))))

private lemma mem_ikZeroJet_Pi {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) {ω_skew : Sym2Field4}
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => lieDerivMetric4 Z g x a b) :=
  ((mem_ikZeroJet_B g L Z ω_skew a b).add (mem_ikZeroJet_B g L Z ω_skew b a)).congr
    fun _ hx => (ikPi4_and_omega_from_ikB4 hg hω_skew hx a b).1

private lemma mem_ikZeroJet_omega {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) {ω_skew : Sym2Field4}
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => ω_skew x a b) :=
  ((mem_ikZeroJet_B g L Z ω_skew a b).sub (mem_ikZeroJet_B g L Z ω_skew b a)).congr
    fun _ hx => (ikPi4_and_omega_from_ikB4 hg hω_skew hx a b).2

private lemma mem_ikZeroJet_lieDerivR {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) (ω_skew : Sym2Field4)
    (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => lieDeriv04 Z 4 (riemannTensor04 g) x α) := by
  have hdet : ∀ x ∈ U, (g x).det ≠ 0 := fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  have hR := fun a b c d => contDiffOn_riemannLow4 hg.open_domain hg.smooth hdet a b c d
  have hgi := fun σ τ => Coordinate.smooth_inv hg.smooth hdet σ τ
  have hbox : IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => boxProdR4 g (ikB4 g Z ω_skew) x α) := by
    unfold boxProdR4
    refine IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
      IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
        (((((mem_ikZeroJet_B g L Z ω_skew (α 0) σ).mul_smooth (hR τ (α 1) (α 2) (α 3))).add
           ((mem_ikZeroJet_B g L Z ω_skew (α 1) σ).mul_smooth (hR (α 0) τ (α 2) (α 3)))).add
          ((mem_ikZeroJet_B g L Z ω_skew (α 2) σ).mul_smooth (hR (α 0) (α 1) τ (α 3)))).add
         ((mem_ikZeroJet_B g L Z ω_skew (α 3) σ).mul_smooth (hR (α 0) (α 1) (α 2) τ))).smul_smooth
          (hgi σ τ)
  refine ((mem_ikZeroJet_W g L Z ω_skew α).add hbox).congr fun x _ => ?_
  dsimp only [ikW4]; ring

lemma KillingTransport.mem_ikFullJet_of_mem_ikZeroJet {U : Set Vec4}
    {g : Sym2Field4} {L Z : VecField4} {ω_skew : Sym2Field4} {φ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew) φ) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew) φ := by
  refine IsSmoothLinCombOn.map_basis (fun m => ?_) hφ
  cases m with
  | inl i => exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew) (Sum.inl (i, none))
  | inr b => exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew) (Sum.inr (b, none))

private lemma cons_eval1_1 (a b : Fin 4) : (![a, b] : Fin 2 → Fin 4) 1 = b := rfl
private lemma cons_eval2_1 (a b c : Fin 4) : (![a, b, c] : Fin 3 → Fin 4) 1 = b := rfl
private lemma cons_eval2_2 (a b c : Fin 4) : (![a, b, c] : Fin 3 → Fin 4) 2 = c := rfl
private lemma cons_eval3_1 (a b c d : Fin 4) : (![a, b, c, d] : Fin 4 → Fin 4) 1 = b := rfl
private lemma cons_eval3_2 (a b c d : Fin 4) : (![a, b, c, d] : Fin 4 → Fin 4) 2 = c := rfl
private lemma cons_eval3_3 (a b c d : Fin 4) : (![a, b, c, d] : Fin 4 → Fin 4) 3 = d := rfl

/-- Connection deformation 3-tensor `Γ^{(Z)}_{abc} = deformConnLow4 g Z x a b c` as a `Tensor04 3`. -/
def ikGamma4 (g : Sym2Field4) (Z : VecField4) : Tensor04 3 :=
  fun x idx => deformConnLow4 g Z x (idx 0) (idx 1) (idx 2)

/-- Lowered Palatini curvature-deformation identity on any smooth 4D Lorentzian manifold `(U, g)`:
`(D_u Γ^{(Z)})_{abc} - (D_a Γ^{(Z)})_{ubc} = (ℒ_Z R)_{uacb} - ∑_τ R^τ_{bua} π^{(Z)}_{τc}`. -/
private lemma covDeriv_ikGamma4_comm
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    {x : Vec4} (hx : x ∈ U) (u a b c : Fin 4) :
    covDeriv04 g 3 (ikGamma4 g Z) x ![u, a, b, c] -
      covDeriv04 g 3 (ikGamma4 g Z) x ![a, u, b, c] =
    lieDeriv04 Z 4 (riemannTensor04 g) x ![u, a, c, b] -
      ∑ τ : Fin 4, riemann4 g x τ b u a * lieDerivMetric4 Z g x τ c := by
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  let Z_cov : Tensor04 1 := fun y i => covectorLower4 g Z y (i 0)
  have hZ_cov_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z_cov y γ) U := by
    intro γ; dsimp [Z_cov]; unfold covectorLower4
    exact ContDiffOn.sum fun μ _ => (hg.smooth (γ 0) μ).mul (hZ μ)
  let F : Tensor04 2 := covDeriv04 g 1 Z_cov
  have hF_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => F y γ) U :=
    contDiffOn_covDeriv04 hU hg.smooth hdet hZ_cov_cd
  have hF_eq : ∀ y : Vec4, ∀ p q : Fin 4, F y ![p, q] = covDerivCovec4 g Z y p q := by
    intro y p q
    have hc : (![p, q] : Fin 2 → Fin 4) = Fin.cons p ![q] := by ext i; fin_cases i <;> rfl
    dsimp [F]; rw [hc, covDeriv04_cons, Fin.sum_univ_one]
    have hu : ∀ τ : Fin 4, Function.update (![q] : Fin 1 → Fin 4) 0 τ = ![τ] := by
      intro τ; ext i; fin_cases i; simp
    simp_rw [Matrix.cons_val_zero, hu]; rfl
  have hDF_eq : ∀ y : Vec4, ∀ p q r : Fin 4,
      covDeriv04 g 2 F y ![p, q, r] = covDeriv2Covec4 g Z y p q r := by
    intro y p q r
    have hc : (![p, q, r] : Fin 3 → Fin 4) = Fin.cons p ![q, r] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, Function.update (![q, r] : Fin 2 → Fin 4) 0 τ = ![τ, r] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![q, r] : Fin 2 → Fin 4) 1 τ = ![q, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, cons_eval1_1]
    simp_rw [hu0, hu1, hF_eq, ← Finset.sum_add_distrib]; rfl
  let RZ : Tensor04 3 := fun y idx =>
    ∑ d : Fin 4, riemannLow4 g y (idx 2) (idx 1) (idx 0) d * Z y d
  have hRlow_cd := fun p q r s => contDiffOn_riemannLow4 hU hg.smooth hdet p q r s
  have hRZ_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => RZ y γ) U :=
    fun γ => ContDiffOn.sum fun d _ => (hRlow_cd (γ 2) (γ 1) (γ 0) d).mul (hZ d)
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 Z g y p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ ρ).mul (contDiffOn_pderiv4_top ρ hU (hg.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth ρ q).mul (contDiffOn_pderiv4_top p hU (hZ ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth p ρ).mul (contDiffOn_pderiv4_top q hU (hZ ρ)))
  have hkost : ∀ y ∈ U, ∀ γ : Fin 3 → Fin 4,
      covDeriv04 g 2 F y γ = RZ y γ + ikGamma4 g Z y γ := by
    intro y hy γ
    have hγ : γ = ![γ 0, γ 1, γ 2] := by ext i; fin_cases i <;> rfl
    rw [hγ, hDF_eq]
    exact general_kostant_second_covDeriv4 hg (fun μ => (hZ μ).of_le (by simp)) hy (γ 0) (γ 1) (γ 2)
  have hΓZ_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikGamma4 g Z y γ) U :=
    fun γ => ((contDiffOn_covDeriv04 hU hg.smooth hdet hF_cd γ).sub (hRZ_cd γ)).congr
      fun y hy => by linarith [hkost y hy γ]
  have hD_kost : ∀ w v : Fin 4,
      covDeriv04 g 3 (covDeriv04 g 2 F) x ![w, v, b, c] =
        covDeriv04 g 3 RZ x ![w, v, b, c] + covDeriv04 g 3 (ikGamma4 g Z) x ![w, v, b, c] := by
    intro w v
    have hc4 : (![w, v, b, c] : Fin 4 → Fin 4) = Fin.cons w ![v, b, c] := by
      ext i; fin_cases i <;> rfl
    rw [hc4, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons]
    have hev : (fun y => covDeriv04 g 2 F y ![v, b, c]) =ᶠ[nhds x]
        (fun y => RZ y ![v, b, c] + ikGamma4 g Z y ![v, b, c]) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hkost y hy ![v, b, c]
    have hd1 : DifferentiableAt ℝ (fun y => RZ y ![v, b, c]) x :=
      (((hRZ_cd _).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun y => ikGamma4 g Z y ![v, b, c]) x :=
      (((hΓZ_cd _).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    rw [pderiv4_eq_of_eventuallyEq hev w, pderiv4_add hd1 hd2 w]
    simp_rw [hkost x hx, mul_add, Finset.sum_add_distrib]; ring
  -- Covariant Leibniz rule on `RZ y ![v, b, c] = ∑ d, riemannLow4 g y c b v d * Z y d`
  have hD_RZ : ∀ w v : Fin 4,
      covDeriv04 g 3 RZ x ![w, v, b, c] =
        ∑ d : Fin 4,
          (covDeriv04 g 4 (riemannTensor04 g) x ![w, c, b, v, d] * Z x d +
           riemannLow4 g x c b v d * covDerivVecSlot4 g Z x d w) := by
    intro w v
    have hc4 : (![w, v, b, c] : Fin 4 → Fin 4) = Fin.cons w ![v, b, c] := by
      ext i; fin_cases i <;> rfl
    rw [hc4, covDeriv04_cons, Fin.sum_univ_three]
    have hu0 : ∀ τ : Fin 4, Function.update (![v, b, c] : Fin 3 → Fin 4) 0 τ = ![τ, b, c] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![v, b, c] : Fin 3 → Fin 4) 1 τ = ![v, τ, c] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu2 : ∀ τ : Fin 4, Function.update (![v, b, c] : Fin 3 → Fin 4) 2 τ = ![v, b, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
    simp_rw [hu0, hu1, hu2]
    have hdR : ∀ d : Fin 4, DifferentiableAt ℝ (fun y => riemannLow4 g y c b v d) x := fun d =>
      (((hRlow_cd c b v d).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hdZ : ∀ d : Fin 4, DifferentiableAt ℝ (fun y => Z y d) x := fun d =>
      (((hZ d).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hp_RZ : pderiv4 w (fun y => RZ y ![v, b, c]) x =
        ∑ d : Fin 4, (pderiv4 w (fun y => riemannLow4 g y c b v d) x * Z x d +
          riemannLow4 g x c b v d * pderiv4 w (fun y => Z y d) x) := by
      dsimp only [RZ]
      simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
      rw [pderiv4_sum Finset.univ (fun d _ => (hdR d).fun_mul (hdZ d)) w]
      exact Finset.sum_congr rfl fun d _ => pderiv4_mul (hdR d) (hdZ d) w
    rw [hp_RZ]
    have hDR_exp : ∀ d : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) x ![w, c, b, v, d] =
          pderiv4 w (fun y => riemannLow4 g y c b v d) x -
            ∑ τ : Fin 4,
              (christoffel4 g x τ w c * riemannLow4 g x τ b v d +
               christoffel4 g x τ w b * riemannLow4 g x c τ v d +
               christoffel4 g x τ w v * riemannLow4 g x c b τ d +
               christoffel4 g x τ w d * riemannLow4 g x c b v τ) := by
      intro d
      have hc5 : (![w, c, b, v, d] : Fin 5 → Fin 4) = Fin.cons w ![c, b, v, d] := by
        ext i; fin_cases i <;> rfl
      rw [hc5, covDeriv04_cons, Fin.sum_univ_four]
      have h0 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, v, d] 0 τ) =
          riemannLow4 g x τ b v d := fun _ => rfl
      have h1 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, v, d] 1 τ) =
          riemannLow4 g x c τ v d := fun _ => rfl
      have h2 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, v, d] 2 τ) =
          riemannLow4 g x c b τ d := fun _ => rfl
      have h3 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, v, d] 3 τ) =
          riemannLow4 g x c b v τ := fun _ => rfl
      simp only [Matrix.cons_val_zero, cons_eval3_1, cons_eval3_2, cons_eval3_3]
      simp_rw [h0, h1, h2, h3]
      unfold riemannTensor04
      simp only [Matrix.cons_val_zero, cons_eval3_1, cons_eval3_2, cons_eval3_3]
      simp_rw [← Finset.sum_add_distrib]
    simp_rw [hDR_exp]
    unfold covDerivVecSlot4
    dsimp only [RZ]
    simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
    simp only [Fin.sum_univ_four]
    ring
  -- Commutator `(D_u D_a F)_{bc} - (D_a D_u F)_{bc}` from `covDeriv04_comm` (`k = 2`)
  have hcomm_F :
      covDeriv04 g 3 (covDeriv04 g 2 F) x ![u, a, b, c] -
        covDeriv04 g 3 (covDeriv04 g 2 F) x ![a, u, b, c] =
      -∑ τ : Fin 4, (riemann4 g x τ b u a * F x ![τ, c] + riemann4 g x τ c u a * F x ![b, τ]) := by
    have hr := covDeriv04_comm hg (fun γ => (hF_cd γ).of_le (by simp)) hx u a ![b, c]
    have hc1 : Fin.cons u (Fin.cons a ![b, c]) = ![u, a, b, c] := by ext i; fin_cases i <;> rfl
    have hc2 : Fin.cons a (Fin.cons u ![b, c]) = ![a, u, b, c] := by ext i; fin_cases i <;> rfl
    rw [hc1, hc2, Fin.sum_univ_two] at hr
    have hu0 : ∀ τ : Fin 4, Function.update (![b, c] : Fin 2 → Fin 4) 0 τ = ![τ, c] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![b, c] : Fin 2 → Fin 4) 1 τ = ![b, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, cons_eval1_1] at hr
    simp_rw [hu0, hu1, ← Finset.sum_add_distrib] at hr
    exact hr
  -- Expand `lieDeriv04 Z 4 (riemannTensor04 g) x ![u, a, c, b]` via `lieDeriv04_eq_covDeriv04`
  have hLR_exp :
      lieDeriv04 Z 4 (riemannTensor04 g) x ![u, a, c, b] =
        (∑ d : Fin 4, Z x d * covDeriv04 g 4 (riemannTensor04 g) x ![d, u, a, c, b]) +
        (∑ d : Fin 4,
          (covDerivVecSlot4 g Z x d u * riemannLow4 g x d a c b +
           covDerivVecSlot4 g Z x d a * riemannLow4 g x u d c b +
           covDerivVecSlot4 g Z x d c * riemannLow4 g x u a d b +
           covDerivVecSlot4 g Z x d b * riemannLow4 g x u a c d)) := by
    rw [lieDeriv04_eq_covDeriv04 hg hx ![u, a, c, b]]
    conv_lhs => arg 2; rw [Fin.sum_univ_four]
    have hc5 : ∀ d : Fin 4, Fin.cons d ![u, a, c, b] = ![d, u, a, c, b] := by
      intro d; ext i; fin_cases i <;> rfl
    have h0 : ∀ d : Fin 4, riemannTensor04 g x (Function.update ![u, a, c, b] 0 d) =
        riemannLow4 g x d a c b := fun _ => rfl
    have h1 : ∀ d : Fin 4, riemannTensor04 g x (Function.update ![u, a, c, b] 1 d) =
        riemannLow4 g x u d c b := fun _ => rfl
    have h2 : ∀ d : Fin 4, riemannTensor04 g x (Function.update ![u, a, c, b] 2 d) =
        riemannLow4 g x u a d b := fun _ => rfl
    have h3 : ∀ d : Fin 4, riemannTensor04 g x (Function.update ![u, a, c, b] 3 d) =
        riemannLow4 g x u a c d := fun _ => rfl
    simp only [Matrix.cons_val_zero, cons_eval3_1, cons_eval3_2, cons_eval3_3]
    simp_rw [hc5, h0, h1, h2, h3, ← Finset.sum_add_distrib]
  -- Match `DR` terms via 2nd Bianchi (`riemannLow4_bianchi2`) + pair symmetry + skew34
  have hDR_match : ∀ d : Fin 4,
      -(covDeriv04 g 4 (riemannTensor04 g) x ![u, c, b, a, d] -
        covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d]) =
      covDeriv04 g 4 (riemannTensor04 g) x ![d, u, a, c, b] := by
    intro d
    have hb2 := riemannLow4_bianchi2 hg hx u c b a d
    have hskew : covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, d, u] =
        -covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d] := by
      have hc1 : (![a, c, b, d, u] : Fin 5 → Fin 4) = Fin.cons a ![c, b, d, u] := by
        ext i; fin_cases i <;> rfl
      have hc2 : (![a, c, b, u, d] : Fin 5 → Fin 4) = Fin.cons a ![c, b, u, d] := by
        ext i; fin_cases i <;> rfl
      rw [hc1, hc2, covDeriv04_cons, covDeriv04_cons]
      conv_lhs => rw [Fin.sum_univ_four]
      conv_rhs => rw [Fin.sum_univ_four]
      have hev : (fun y => riemannTensor04 g y ![c, b, d, u]) =ᶠ[nhds x]
          (fun y => -riemannTensor04 g y ![c, b, u, d]) := by
        filter_upwards [hU.mem_nhds hx] with y _
        exact riemannLow4_skew34 g y c b u d
      rw [pderiv4_eq_of_eventuallyEq hev a, pderiv4_neg a]
      have h0 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, d, u] 0 τ) =
          -riemannTensor04 g x (Function.update ![c, b, u, d] 0 τ) :=
        fun τ => riemannLow4_skew34 g x τ b u d
      have h1 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, d, u] 1 τ) =
          -riemannTensor04 g x (Function.update ![c, b, u, d] 1 τ) :=
        fun τ => riemannLow4_skew34 g x c τ u d
      have h2 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, d, u] 2 τ) =
          -riemannTensor04 g x (Function.update ![c, b, u, d] 3 τ) :=
        fun τ => riemannLow4_skew34 g x c b u τ
      have h3 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, d, u] 3 τ) =
          -riemannTensor04 g x (Function.update ![c, b, u, d] 2 τ) :=
        fun τ => riemannLow4_skew34 g x c b τ d
      simp only [Matrix.cons_val_zero, cons_eval3_1, cons_eval3_2, cons_eval3_3]
      simp_rw [h0, h1, h2, h3, mul_neg, Finset.sum_neg_distrib]; ring
    have hps : covDeriv04 g 4 (riemannTensor04 g) x ![d, c, b, u, a] =
        covDeriv04 g 4 (riemannTensor04 g) x ![d, u, a, c, b] := by
      have hc1 : (![d, c, b, u, a] : Fin 5 → Fin 4) = Fin.cons d ![c, b, u, a] := by
        ext i; fin_cases i <;> rfl
      have hc2 : (![d, u, a, c, b] : Fin 5 → Fin 4) = Fin.cons d ![u, a, c, b] := by
        ext i; fin_cases i <;> rfl
      rw [hc1, hc2, covDeriv04_cons, covDeriv04_cons]
      conv_lhs => rw [Fin.sum_univ_four]
      conv_rhs => rw [Fin.sum_univ_four]
      have hev : (fun y => riemannTensor04 g y ![c, b, u, a]) =ᶠ[nhds x]
          (fun y => riemannTensor04 g y ![u, a, c, b]) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact riemannLow4_pair_symm hg hy u a c b
      rw [pderiv4_eq_of_eventuallyEq hev d]
      have h0 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, u, a] 0 τ) =
          riemannTensor04 g x (Function.update ![u, a, c, b] 2 τ) :=
        fun τ => riemannLow4_pair_symm hg hx u a τ b
      have h1 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, u, a] 1 τ) =
          riemannTensor04 g x (Function.update ![u, a, c, b] 3 τ) :=
        fun τ => riemannLow4_pair_symm hg hx u a c τ
      have h2 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, u, a] 2 τ) =
          riemannTensor04 g x (Function.update ![u, a, c, b] 0 τ) :=
        fun τ => riemannLow4_pair_symm hg hx τ a c b
      have h3 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, u, a] 3 τ) =
          riemannTensor04 g x (Function.update ![u, a, c, b] 1 τ) :=
        fun τ => riemannLow4_pair_symm hg hx u τ c b
      simp only [Matrix.cons_val_zero, cons_eval3_1, cons_eval3_2, cons_eval3_3]
      simp_rw [h0, h1, h2, h3]; ring
    linarith
  have hR_slot_u : ∀ d : Fin 4, -riemannLow4 g x c b a d = riemannLow4 g x d a c b := fun d => by
    rw [riemannLow4_pair_symm hg hx a d c b, riemannLow4_skew12 hg hx a d c b]
  have hR_slot_a : ∀ d : Fin 4, riemannLow4 g x c b u d = riemannLow4 g x u d c b :=
    fun d => riemannLow4_pair_symm hg hx u d c b
  have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
    simpa [Matrix.transpose_apply] using this
  have hslot_c :
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d c * riemannLow4 g x u a d b) =
        ∑ τ : Fin 4, riemann4 g x τ b u a * F x ![c, τ] := by
    have hraise := fun d => covDerivVecSlot4_eq_raise_covDerivCovec4 hg
      (fun μ => (hZ μ).of_le (by simp)) hx d c
    simp_rw [hraise, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [riemann4_eq_inv_mul_riemannLow4 hg hx τ b u a, hF_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [his d τ, riemannLow4_pair_symm hg hx u a d b]; ring
  have hslot_b :
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d b * riemannLow4 g x u a c d) =
        -∑ τ : Fin 4, riemann4 g x τ c u a * F x ![b, τ] := by
    have hraise := fun d => covDerivVecSlot4_eq_raise_covDerivCovec4 hg
      (fun μ => (hZ μ).of_le (by simp)) hx d b
    simp_rw [hraise, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [riemann4_eq_inv_mul_riemannLow4 hg hx τ c u a, hF_eq, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hR : riemannLow4 g x u a c d = -riemannLow4 g x d c u a := by
      rw [riemannLow4_skew34 g x u a d c, riemannLow4_pair_symm hg hx d c u a]
    rw [his d τ, hR]; ring
  have hπ_F : ∀ τ : Fin 4, lieDerivMetric4 Z g x τ c = F x ![τ, c] + F x ![c, τ] := fun τ => by
    rw [hF_eq, hF_eq]
    exact (covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
      (fun μ => (hZ μ).of_le (by simp)) hx τ c).symm
  have h1 := hD_kost u a
  have h2 := hD_kost a u
  rw [hD_RZ u a] at h1
  rw [hD_RZ a u] at h2
  have hdiff :
      covDeriv04 g 3 (ikGamma4 g Z) x ![u, a, b, c] -
        covDeriv04 g 3 (ikGamma4 g Z) x ![a, u, b, c] =
      (covDeriv04 g 3 (covDeriv04 g 2 F) x ![u, a, b, c] -
        covDeriv04 g 3 (covDeriv04 g 2 F) x ![a, u, b, c]) -
      (∑ d : Fin 4,
        (covDeriv04 g 4 (riemannTensor04 g) x ![u, c, b, a, d] -
          covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d]) * Z x d) -
      (∑ d : Fin 4, riemannLow4 g x c b a d * covDerivVecSlot4 g Z x d u) +
      (∑ d : Fin 4, riemannLow4 g x c b u d * covDerivVecSlot4 g Z x d a) := by
    have hcomb :
        (∑ d : Fin 4,
          (covDeriv04 g 4 (riemannTensor04 g) x ![u, c, b, a, d] * Z x d +
            riemannLow4 g x c b a d * covDerivVecSlot4 g Z x d u)) -
        (∑ d : Fin 4,
          (covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d] * Z x d +
            riemannLow4 g x c b u d * covDerivVecSlot4 g Z x d a)) =
        (∑ d : Fin 4,
          (covDeriv04 g 4 (riemannTensor04 g) x ![u, c, b, a, d] -
            covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d]) * Z x d) +
        (∑ d : Fin 4, riemannLow4 g x c b a d * covDerivVecSlot4 g Z x d u) -
        (∑ d : Fin 4, riemannLow4 g x c b u d * covDerivVecSlot4 g Z x d a) := by
      simp only [Fin.sum_univ_four]; ring
    linarith
  rw [hdiff, hcomm_F, hLR_exp]
  simp_rw [hπ_F]
  have hZ_sum :
      -(∑ d : Fin 4,
        (covDeriv04 g 4 (riemannTensor04 g) x ![u, c, b, a, d] -
          covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d]) * Z x d) =
      ∑ d : Fin 4, Z x d * covDeriv04 g 4 (riemannTensor04 g) x ![d, u, a, c, b] := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← hDR_match d]; ring
  have hu_sum :
      -(∑ d : Fin 4, riemannLow4 g x c b a d * covDerivVecSlot4 g Z x d u) =
      ∑ d : Fin 4, covDerivVecSlot4 g Z x d u * riemannLow4 g x d a c b := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← hR_slot_u d]; ring
  have ha_sum :
      (∑ d : Fin 4, riemannLow4 g x c b u d * covDerivVecSlot4 g Z x d a) =
      ∑ d : Fin 4, covDerivVecSlot4 g Z x d a * riemannLow4 g x u d c b :=
    Finset.sum_congr rfl fun d _ => by rw [hR_slot_a d]; ring
  have hsplit_rhs :
      (∑ d : Fin 4,
        (covDerivVecSlot4 g Z x d u * riemannLow4 g x d a c b +
         covDerivVecSlot4 g Z x d a * riemannLow4 g x u d c b +
         covDerivVecSlot4 g Z x d c * riemannLow4 g x u a d b +
         covDerivVecSlot4 g Z x d b * riemannLow4 g x u a c d)) =
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d u * riemannLow4 g x d a c b) +
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d a * riemannLow4 g x u d c b) +
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d c * riemannLow4 g x u a d b) +
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d b * riemannLow4 g x u a c d) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hsplit_rhs, hslot_c, hslot_b]
  have hsub_eq : ∀ A B C D : ℝ, A - B - C + D = A + (-B) + (-C) + D := by intros; ring
  rw [hsub_eq, hZ_sum, hu_sum, ha_sum]
  simp only [Fin.sum_univ_four]; ring

/-- First orthogonality identity `(2.10)` of Ionescu–Klainerman Lemma 2.6:
`∑_μ L^μ P_{αβμ} = 0` on `U` whenever `∑_μ L^μ π_{αμ} = 0` on `U` and `ω_skew` satisfies `(2.9)`. -/
private lemma ik_lemma_2_6_P_orthogonality
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {L Z : VecField4} {ω_skew : Sym2Field4}
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => L y μ) U)
    (hZ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (h28 : ∀ y ∈ U, ∀ α : Fin 4, ∑ μ : Fin 4, L y μ * lieDerivMetric4 Z g y α μ = 0)
    (hω_transport : ∀ y ∈ U, ∀ α β : Fin 4,
      covDerivSym2Along4 g (L y) ω_skew y α β =
        ∑ ρ : Fin 4,
          (lieDerivMetric4 Z g y α ρ * covDerivVecSlot4 g L y ρ β -
           lieDerivMetric4 Z g y β ρ * covDerivVecSlot4 g L y ρ α))
    {x : Vec4} (hx : x ∈ U) (α β : Fin 4) :
    ∑ μ : Fin 4, L x μ * ikP4 g Z ω_skew x ![α, β, μ] = 0 := by
  have hU := hg.open_domain
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 Z g y p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ_cd ρ).mul (contDiffOn_pderiv4_top ρ hU (hg.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth ρ q).mul (contDiffOn_pderiv4_top p hU (hZ_cd ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth p ρ).mul (contDiffOn_pderiv4_top q hU (hZ_cd ρ)))
  have hL_Dπ : ∀ u v : Fin 4,
      ∑ μ : Fin 4, L x μ * covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons u ![v, μ]) =
        -∑ μ : Fin 4, lieDerivMetric4 Z g x v μ * covDerivVecSlot4 g L x μ u := by
    intro u v
    have hd0 : pderiv4 u (fun y => ∑ μ : Fin 4, L y μ * lieDerivMetric4 Z g y v μ) x = 0 := by
      have hev : (fun y => ∑ μ : Fin 4, L y μ * lieDerivMetric4 Z g y v μ) =ᶠ[nhds x]
          fun _ => 0 := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact h28 y hy v
      rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_const]
    have hdL : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => L y μ) x := fun μ =>
      (((hL_cd μ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hdπ : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => lieDerivMetric4 Z g y v μ) x := fun μ =>
      (((hπ_cd v μ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    rw [pderiv4_sum Finset.univ (fun μ _ => (hdL μ).fun_mul (hdπ μ)) u] at hd0
    have hexp_p : (∑ μ : Fin 4, pderiv4 u (fun y => L y μ * lieDerivMetric4 Z g y v μ) x) =
        ∑ μ : Fin 4, (pderiv4 u (fun y => L y μ) x * lieDerivMetric4 Z g x v μ +
          L x μ * pderiv4 u (fun y => lieDerivMetric4 Z g y v μ) x) :=
      Finset.sum_congr rfl fun μ _ => pderiv4_mul (hdL μ) (hdπ μ) u
    rw [hexp_p] at hd0
    have hexp_Dπ : ∀ μ : Fin 4,
        covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons u ![v, μ]) =
          pderiv4 u (fun y => lieDerivMetric4 Z g y v μ) x -
            ∑ τ : Fin 4,
              (christoffel4 g x τ u v * lieDerivMetric4 Z g x τ μ +
               christoffel4 g x τ u μ * lieDerivMetric4 Z g x v τ) := by
      intro μ
      rw [covDeriv04_cons, Fin.sum_univ_two]
      have hu0 : ∀ τ : Fin 4, Function.update (![v, μ] : Fin 2 → Fin 4) 0 τ = ![τ, μ] := by
        intro τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ τ : Fin 4, Function.update (![v, μ] : Fin 2 → Fin 4) 1 τ = ![v, τ] := by
        intro τ; ext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, cons_eval1_1]
      simp_rw [hu0, hu1, ← Finset.sum_add_distrib]; rfl
    simp_rw [hexp_Dπ]
    have hcs : ∀ τ σ : Fin 4, christoffel4 g x τ u σ = christoffel4 g x τ σ u :=
      fun τ σ => christoffel4_symm_on hU (fun z hz => (hg.lorentzian z hz).symm) hx τ u σ
    have hτ_zero : ∀ τ : Fin 4, ∑ μ : Fin 4, L x μ * lieDerivMetric4 Z g x τ μ = 0 :=
      fun τ => h28 x hx τ
    have hkill_τ :
        (∑ μ : Fin 4, L x μ * ∑ τ : Fin 4, christoffel4 g x τ u v * lieDerivMetric4 Z g x τ μ) = 0 := by
      trans (∑ τ : Fin 4, christoffel4 g x τ u v *
        (∑ μ : Fin 4, L x μ * lieDerivMetric4 Z g x τ μ))
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun μ _ => by ring
      · simp_rw [hτ_zero, mul_zero, Finset.sum_const_zero]
    unfold covDerivVecSlot4
    have hsplit_lhs :
        (∑ μ : Fin 4, L x μ *
          (pderiv4 u (fun y => lieDerivMetric4 Z g y v μ) x -
            ∑ τ : Fin 4,
              (christoffel4 g x τ u v * lieDerivMetric4 Z g x τ μ +
               christoffel4 g x τ u μ * lieDerivMetric4 Z g x v τ))) =
        (∑ μ : Fin 4, L x μ * pderiv4 u (fun y => lieDerivMetric4 Z g y v μ) x) -
        (∑ μ : Fin 4, L x μ * ∑ τ : Fin 4, christoffel4 g x τ u v * lieDerivMetric4 Z g x τ μ) -
        (∑ μ : Fin 4, L x μ * ∑ τ : Fin 4, christoffel4 g x τ u μ * lieDerivMetric4 Z g x v τ) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hsplit_lhs, hkill_τ, sub_zero]
    simp only [Fin.sum_univ_four] at hd0 ⊢
    linarith
  have hL_Dω :
      (∑ μ : Fin 4, L x μ *
        covDeriv04 g 2 (fun y i => ω_skew y (i 0) (i 1)) x (Fin.cons μ ![α, β])) =
      covDerivSym2Along4 g (L x) ω_skew x α β := by
    unfold covDerivSym2Along4
    have hexp : ∀ μ : Fin 4,
        covDeriv04 g 2 (fun y i => ω_skew y (i 0) (i 1)) x (Fin.cons μ ![α, β]) =
          pderiv4 μ (fun y => ω_skew y α β) x -
            ∑ τ : Fin 4, (christoffel4 g x τ μ α * ω_skew x τ β +
              christoffel4 g x τ μ β * ω_skew x α τ) := by
      intro μ
      rw [covDeriv04_cons, Fin.sum_univ_two]
      have hu0 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 0 τ = ![τ, β] := by
        intro τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 1 τ = ![α, τ] := by
        intro τ; ext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, cons_eval1_1]
      simp_rw [hu0, hu1, ← Finset.sum_add_distrib]; rfl
    simp_rw [hexp]; simp only [Fin.sum_univ_four]; ring
  have hsplit_P :
      (∑ μ : Fin 4, L x μ * ikP4 g Z ω_skew x ![α, β, μ]) =
        (∑ μ : Fin 4, L x μ * covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons α ![β, μ])) -
        (∑ μ : Fin 4, L x μ * covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons β ![α, μ])) -
        (∑ μ : Fin 4, L x μ *
          covDeriv04 g 2 (fun y i => ω_skew y (i 0) (i 1)) x (Fin.cons μ ![α, β])) := by
    unfold ikP4
    simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
    simp only [Fin.sum_univ_four]; ring
  rw [hsplit_P, hL_Dπ α β, hL_Dπ β α, hL_Dω, hω_transport x hx α β]
  simp only [Fin.sum_univ_four]; ring

/-- The base transport system only needs the orthogonality identity along the congruence
(Ionescu–Klainerman, Lemma 2.7). Its propagation from initial data is a separate ODE step. -/
lemma KillingTransport.ik_lemma_2_7_transport_of_orthogonality
    {W_amb V_f W_loc : Set Vec3}
    (_hW_amb : IsOpen W_amb) (hW_loc : IsOpen W_loc)
    (hV_f_sub : V_f ⊆ W_amb) (hW_loc_sub : W_loc ⊆ V_f)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    {L Z_ext : VecField4} {ω_skew : Sym2Field4}
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W_loc))
    (hZ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext x μ) (stationaryCylinder4 W_loc))
    (hω_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ω_skew x α β) (stationaryCylinder4 W_loc))
    (hL_geod : ∀ x ∈ stationaryCylinder4 W_loc, covDerivVec4 g L L x = 0)
    (hω_skew : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4, ω_skew x β α = -ω_skew x α β)
    (hZ_jacobi : ∀ x ∈ stationaryCylinder4 W_loc, ∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDeriv2Covec4 g Z_ext x α β μ =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
          L x α * L x β * riemannLow4 g x μ β α ρ * Z_ext x ρ)
    (hω_transport : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
      covDerivSym2Along4 g (L x) ω_skew x α β =
        ∑ ρ : Fin 4,
          (lieDerivMetric4 Z_ext g x α ρ * covDerivVecSlot4 g L x ρ β -
           lieDerivMetric4 Z_ext g x β ρ * covDerivVecSlot4 g L x ρ α))
    (h28 : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α : Fin 4,
      ∑ β : Fin 4, L x β * lieDerivMetric4 Z_ext g x α β = 0)
    (b_idx : ikBaseTransIdx4) :
    IsSmoothLinCombOn (stationaryCylinder4 W_loc)
      (ikZeroJetField4 g L Z_ext ω_skew)
      (fun x => dirDeriv4 (ikBaseTransField4 g L Z_ext ω_skew b_idx) x (L x)) := by
  let U_loc : Set Vec4 := stationaryCylinder4 W_loc
  have hU_loc : IsOpen U_loc := isOpen_stationaryCylinder4 hW_loc
  have hW_loc_amb : W_loc ⊆ W_amb := hW_loc_sub.trans hV_f_sub
  have hU_sub_amb : U_loc ⊆ stationaryCylinder4 W_amb := stationaryCylinder4_mono hW_loc_amb
  have hg_loc : IsSmoothLorentzianMetric4 g U_loc :=
    ⟨hU_loc, fun μ ν => (hg.smooth μ ν).mono hU_sub_amb,
     fun x hx => hg.lorentzian x (hU_sub_amb hx)⟩
  have hdet_loc : ∀ x ∈ U_loc, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg_loc.lorentzian x hx).det_neg
  have hΓ_cd := fun τ u v => contDiffOn_christoffel4 hU_loc hg_loc.smooth hdet_loc τ u v
  have hgi_cd := fun p q => Coordinate.smooth_inv hg_loc.smooth hdet_loc p q
  have hRlow_cd := fun p q r s => contDiffOn_riemannLow4 hU_loc hg_loc.smooth hdet_loc p q r s
  have hR4_cd : ∀ τ p q r : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => riemann4 g x τ p q r) U_loc := by
    intro τ p q r
    refine (ContDiffOn.sum (s := Finset.univ) fun s _ =>
      (hgi_cd τ s).mul (hRlow_cd s p q r)).congr fun x hx =>
      riemann4_eq_inv_mul_riemannLow4 hg_loc hx τ p q r
  have hDL_cd : ∀ ρ u : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covDerivVecSlot4 g L x ρ u) U_loc := by
    intro ρ u; unfold covDerivVecSlot4
    exact (contDiffOn_pderiv4_top u hU_loc (hL_cd ρ)).add
      (ContDiffOn.sum fun τ _ => (hΓ_cd ρ u τ).mul (hL_cd τ))
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 Z_ext g y p q) U_loc := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ_cd ρ).mul (contDiffOn_pderiv4_top ρ hU_loc (hg_loc.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth ρ q).mul (contDiffOn_pderiv4_top p hU_loc (hZ_cd ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth p ρ).mul (contDiffOn_pderiv4_top q hU_loc (hZ_cd ρ)))
  have hB_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikB4 g Z_ext ω_skew y γ) U_loc :=
    fun γ => contDiffOn_const.mul ((hπ_cd (γ 0) (γ 1)).add (hω_cd (γ 0) (γ 1)))
  have hP_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikP4 g Z_ext ω_skew y γ) U_loc := by
    intro γ; unfold ikP4
    have hDπ := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2) (fun δ => hπ_cd (δ 0) (δ 1))
    have hDω := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2) (fun δ => hω_cd (δ 0) (δ 1))
    exact ((hDπ _).sub (hDπ _)).sub (hDω _)
  have h210_P : ∀ x ∈ U_loc, ∀ α β : Fin 4,
      ∑ μ : Fin 4, L x μ * ikP4 g Z_ext ω_skew x ![α, β, μ] = 0 :=
    fun x hx α β => ik_lemma_2_6_P_orthogonality hg_loc hL_cd hZ_cd h28 hω_transport hx α β
  -- Branch 1 helper: `dirDeriv4 (B_{ab}) (L ·) ∈ ℳ(W, B, Ḃ, P)` (needed in both B and Ḃ branches)
  have hdir_B : ∀ a b : Fin 4,
      IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => dirDeriv4 (fun y => ikB4 g Z_ext ω_skew y ![a, b]) x (L x)) := by
    intro a b
    have hchr : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => ∑ ρ : Fin 4, ∑ τ : Fin 4,
          ((L x ρ * christoffel4 g x τ ρ a) * ikB4 g Z_ext ω_skew x ![τ, b] +
           (L x ρ * christoffel4 g x τ ρ b) * ikB4 g Z_ext ω_skew x ![a, τ])) :=
      IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
        IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
          ((mem_ikZeroJet_B g L Z_ext ω_skew τ b).smul_smooth ((hL_cd ρ).mul (hΓ_cd τ ρ a))).add
          ((mem_ikZeroJet_B g L Z_ext ω_skew a τ).smul_smooth ((hL_cd ρ).mul (hΓ_cd τ ρ b)))
    refine ((mem_ikZeroJet_Bdot g L Z_ext ω_skew a b).add hchr).congr fun x _ => ?_
    unfold ikBdot4 dirDeriv4
    have hexp : ∀ ρ : Fin 4,
        covDeriv04 g 2 (ikB4 g Z_ext ω_skew) x (Fin.cons ρ ![a, b]) =
          pderiv4 ρ (fun y => ikB4 g Z_ext ω_skew y ![a, b]) x -
            ∑ τ : Fin 4, (christoffel4 g x τ ρ a * ikB4 g Z_ext ω_skew x ![τ, b] +
              christoffel4 g x τ ρ b * ikB4 g Z_ext ω_skew x ![a, τ]) := by
      intro ρ
      rw [covDeriv04_cons, Fin.sum_univ_two]
      have hu0 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 0 τ = ![τ, b] := by
        intro τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 1 τ = ![a, τ] := by
        intro τ; ext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, cons_eval1_1]
      simp_rw [hu0, hu1, ← Finset.sum_add_distrib]
    simp_rw [hexp]
    simp only [Fin.sum_univ_four]; ring
  -- Symmetry of `D_u π_{p, q} = D_u π_{q, p}` on `U_loc`
  have hDπ_sym : ∀ y ∈ U_loc, ∀ u p q : Fin 4,
      covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons u ![p, q]) =
        covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons u ![q, p]) := by
    intro y hy u p q
    rw [covDeriv04_cons, covDeriv04_cons, Fin.sum_univ_two, Fin.sum_univ_two]
    have hπ_s : ∀ z ∈ U_loc, ∀ r s : Fin 4, lieDerivMetric4 Z_ext g z r s = lieDerivMetric4 Z_ext g z s r := by
      intro z hz r s
      have hr := (ikPi4_and_omega_from_ikB4 (Z := Z_ext) hg_loc hω_skew hz r s).1
      have hs := (ikPi4_and_omega_from_ikB4 (Z := Z_ext) hg_loc hω_skew hz s r).1
      linarith
    have hev : (fun z => ikPi4 g Z_ext z ![p, q]) =ᶠ[nhds y] (fun z => ikPi4 g Z_ext z ![q, p]) := by
      filter_upwards [hU_loc.mem_nhds hy] with z hz
      exact hπ_s z hz p q
    rw [pderiv4_eq_of_eventuallyEq hev u]
    have hu0 : ∀ (r s τ : Fin 4), Function.update (![r, s] : Fin 2 → Fin 4) 0 τ = ![τ, s] := by
      intro r s τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ (r s τ : Fin 4), Function.update (![r, s] : Fin 2 → Fin 4) 1 τ = ![r, τ] := by
      intro r s τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, cons_eval1_1]
    simp_rw [hu0, hu1]
    dsimp [ikPi4]
    have hs1 : ∀ τ : Fin 4, lieDerivMetric4 Z_ext g y τ p = lieDerivMetric4 Z_ext g y p τ :=
      fun τ => hπ_s y hy τ p
    have hs2 : ∀ τ : Fin 4, lieDerivMetric4 Z_ext g y q τ = lieDerivMetric4 Z_ext g y τ q :=
      fun τ => hπ_s y hy q τ
    simp_rw [hs1, hs2]; ring
  have hΓ_expand : ∀ y ∈ U_loc, ∀ u v w : Fin 4,
      ikGamma4 g Z_ext y ![u, v, w] =
        (1 / 2 : ℝ) *
          (covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons u ![v, w]) +
           covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons v ![u, w]) -
           covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons w ![u, v])) :=
    fun _ _ _ _ _ => rfl
  have hΓZ_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikGamma4 g Z_ext y γ) U_loc := by
    intro γ
    have hDπ := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2) (V := ikPi4 g Z_ext)
      (fun δ => hπ_cd (δ 0) (δ 1))
    refine ((contDiffOn_const (c := (1 / 2 : ℝ))).mul
      (((hDπ (Fin.cons (γ 0) ![γ 1, γ 2])).add (hDπ (Fin.cons (γ 1) ![γ 0, γ 2]))).sub
        (hDπ (Fin.cons (γ 2) ![γ 0, γ 1])))).congr fun y hy => ?_
    have hγ : γ = ![γ 0, γ 1, γ 2] := by ext i; fin_cases i <;> rfl
    conv_lhs => rw [hγ]
    exact hΓ_expand y hy (γ 0) (γ 1) (γ 2)
  rcases b_idx with ⟨a, b⟩ | ⟨⟨a, b⟩ | ⟨a, b, m⟩⟩
  · -- Case 1: `B_{ab}`
    exact hdir_B a b
  · -- Case 2 (`(2.12)`): `Ḃ_{ab}`
    -- Decomposition `ikBdot4 y ![a, b] = ½ T_π(y) + ½ T_ω(y)` on `U_loc`
    let T_π : Tensor04 2 := fun y idx =>
      ∑ n : Fin 4, L y n * covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, idx 0, idx 1]
    let T_ω : Vec4 → ℝ := fun y =>
      ∑ r : Fin 4,
        (lieDerivMetric4 Z_ext g y a r * covDerivVecSlot4 g L y r b -
         lieDerivMetric4 Z_ext g y b r * covDerivVecSlot4 g L y r a)
    have hDπ_cd : ∀ γ : Fin 3 → Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv04 g 2 (ikPi4 g Z_ext) y γ) U_loc :=
      contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (fun δ => hπ_cd (δ 0) (δ 1))
    have hT_π_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => T_π y γ) U_loc :=
      fun γ => ContDiffOn.sum fun n _ => (hL_cd n).mul (hDπ_cd ![n, γ 0, γ 1])
    have hT_ω_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_ω U_loc :=
      ContDiffOn.sum fun r _ =>
        ((hπ_cd a r).mul (hDL_cd r b)).sub ((hπ_cd b r).mul (hDL_cd r a))
    have hBdot_split : ∀ y ∈ U_loc, ∀ u v : Fin 4,
        ikBdot4 g L Z_ext ω_skew y ![u, v] =
          (1 / 2 : ℝ) * T_π y ![u, v] +
          (1 / 2 : ℝ) *
            ∑ r : Fin 4,
              (lieDerivMetric4 Z_ext g y u r * covDerivVecSlot4 g L y r v -
               lieDerivMetric4 Z_ext g y v r * covDerivVecSlot4 g L y r u) := by
      intro y hy u v
      unfold ikBdot4
      have hDB : ∀ n : Fin 4,
          covDeriv04 g 2 (ikB4 g Z_ext ω_skew) y (Fin.cons n ![u, v]) =
            (1 / 2 : ℝ) * covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, u, v] +
            (1 / 2 : ℝ) *
              (pderiv4 n (fun z => ω_skew z u v) y -
                ∑ τ : Fin 4, (christoffel4 g y τ n u * ω_skew y τ v +
                  christoffel4 g y τ n v * ω_skew y u τ)) := by
        intro n
        have hc3 : (![n, u, v] : Fin 3 → Fin 4) = Fin.cons n ![u, v] := by
          ext i; fin_cases i <;> rfl
        rw [hc3, covDeriv04_cons, covDeriv04_cons, Fin.sum_univ_two, Fin.sum_univ_two]
        have hu0 : ∀ τ : Fin 4, Function.update (![u, v] : Fin 2 → Fin 4) 0 τ = ![τ, v] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu1 : ∀ τ : Fin 4, Function.update (![u, v] : Fin 2 → Fin 4) 1 τ = ![u, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval1_1]
        simp_rw [hu0, hu1]
        have hd1 : DifferentiableAt ℝ (fun z => lieDerivMetric4 Z_ext g z u v) y :=
          (((hπ_cd u v).contDiffAt (hU_loc.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
        have hd2 : DifferentiableAt ℝ (fun z => ω_skew z u v) y :=
          (((hω_cd u v).contDiffAt (hU_loc.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
        have hfnB : (fun z => ikB4 g Z_ext ω_skew z ![u, v]) =
            (fun z => (1 / 2 : ℝ) * (lieDerivMetric4 Z_ext g z u v + ω_skew z u v)) := rfl
        have hfnπ : (fun z => ikPi4 g Z_ext z ![u, v]) =
            (fun z => lieDerivMetric4 Z_ext g z u v) := rfl
        rw [hfnB, hfnπ, pderiv4_const_mul (hd1.fun_add hd2) (1 / 2 : ℝ) n, pderiv4_add hd1 hd2 n]
        unfold ikB4 ikPi4
        have huv2 : ∀ (p q : Fin 4), (![p, q] : Fin 2 → Fin 4) 0 = p ∧ (![p, q] : Fin 2 → Fin 4) 1 = q :=
          fun _ _ => ⟨rfl, rfl⟩
        simp only [Fin.sum_univ_four]
        rw [(huv2 0 v).1, (huv2 0 v).2, (huv2 1 v).1, (huv2 1 v).2,
            (huv2 2 v).1, (huv2 2 v).2, (huv2 3 v).1, (huv2 3 v).2,
            (huv2 u 0).1, (huv2 u 0).2, (huv2 u 1).1, (huv2 u 1).2,
            (huv2 u 2).1, (huv2 u 2).2, (huv2 u 3).1, (huv2 u 3).2]
        ring
      simp_rw [hDB]
      have hω_tr := hω_transport y hy u v
      unfold covDerivSym2Along4 at hω_tr
      dsimp only [T_π]
      simp only [Matrix.cons_val_zero, cons_eval1_1]
      have hcomb :
          (∑ ρ : Fin 4, L y ρ *
            ((1 / 2 : ℝ) * covDeriv04 g 2 (ikPi4 g Z_ext) y ![ρ, u, v] +
             (1 / 2 : ℝ) *
              (pderiv4 ρ (fun z => ω_skew z u v) y -
                ∑ τ : Fin 4, (christoffel4 g y τ ρ u * ω_skew y τ v +
                  christoffel4 g y τ ρ v * ω_skew y u τ)))) =
          (1 / 2 : ℝ) * (∑ ρ : Fin 4, L y ρ * covDeriv04 g 2 (ikPi4 g Z_ext) y ![ρ, u, v]) +
          (1 / 2 : ℝ) *
            ((∑ ρ : Fin 4, L y ρ * pderiv4 ρ (fun z => ω_skew z u v) y) -
             (∑ ρ : Fin 4, L y ρ *
              ∑ τ : Fin 4, (christoffel4 g y τ ρ u * ω_skew y τ v +
                christoffel4 g y τ ρ v * ω_skew y u τ))) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hcomb, hω_tr]
    -- `T_π y ![u, v] ∈ ℳ(ikZeroJetField4)` (`2 Ḃ_{uv} - T_ω_{uv}`)
    have hT_π_mem : ∀ u v : Fin 4,
        IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew) (fun x => T_π x ![u, v]) := by
      intro u v
      have h1 := (mem_ikZeroJet_Bdot (U := U_loc) g L Z_ext ω_skew u v).smul_smooth
        (contDiffOn_const (c := (2 : ℝ)))
      have h2 : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
          (fun x => ∑ r : Fin 4,
            (covDerivVecSlot4 g L x r v * lieDerivMetric4 Z_ext g x u r -
             covDerivVecSlot4 g L x r u * lieDerivMetric4 Z_ext g x v r)) :=
        IsSmoothLinCombOn.sum Finset.univ fun r _ =>
          ((mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew u r).smul_smooth (hDL_cd r v)).sub
          ((mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew v r).smul_smooth (hDL_cd r u))
      refine (h1.sub h2).congr fun x hx => ?_
      have hs := hBdot_split x hx u v
      have hmul :
          (∑ r : Fin 4,
            (lieDerivMetric4 Z_ext g x u r * covDerivVecSlot4 g L x r v -
             lieDerivMetric4 Z_ext g x v r * covDerivVecSlot4 g L x r u)) =
          (∑ r : Fin 4,
            (covDerivVecSlot4 g L x r v * lieDerivMetric4 Z_ext g x u r -
             covDerivVecSlot4 g L x r u * lieDerivMetric4 Z_ext g x v r)) :=
        Finset.sum_congr rfl fun r _ => by ring
      rw [hmul] at hs; linarith
    -- `dirDeriv4 (lieDerivMetric4 Z_ext g · u r) · (L ·) ∈ ℳ(ikZeroJetField4)`
    have hdir_π : ∀ u r : Fin 4,
        IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
          (fun x => dirDeriv4 (fun y => lieDerivMetric4 Z_ext g y u r) x (L x)) := by
      intro u r
      refine ((hdir_B u r).add (hdir_B r u)).congr fun x hx => ?_
      unfold dirDeriv4
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hev : (fun y => lieDerivMetric4 Z_ext g y u r) =ᶠ[nhds x]
          (fun y => ikB4 g Z_ext ω_skew y ![u, r] + ikB4 g Z_ext ω_skew y ![r, u]) := by
        filter_upwards [hU_loc.mem_nhds hx] with y hy
        exact (ikPi4_and_omega_from_ikB4 hg_loc hω_skew hy u r).1
      have hd1 : DifferentiableAt ℝ (fun y => ikB4 g Z_ext ω_skew y ![u, r]) x :=
        (((hB_cd ![u, r]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hd2 : DifferentiableAt ℝ (fun y => ikB4 g Z_ext ω_skew y ![r, u]) x :=
        (((hB_cd ![r, u]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      rw [pderiv4_eq_of_eventuallyEq hev ρ, pderiv4_add hd1 hd2 ρ]; ring
    -- `dirDeriv4 T_ω · (L ·) ∈ ℳ(ikZeroJetField4)`
    have hdir_Tω : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => dirDeriv4 T_ω x (L x)) := by
      have hDL_dir_cd : ∀ r u : Fin 4,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun x => dirDeriv4 (fun y => covDerivVecSlot4 g L y r u) x (L x)) U_loc :=
        fun r u => ContDiffOn.sum fun ρ _ => (hL_cd ρ).mul (contDiffOn_pderiv4_top ρ hU_loc (hDL_cd r u))
      refine (IsSmoothLinCombOn.sum Finset.univ fun r _ =>
        ((((hdir_π a r).mul_smooth (hDL_cd r b)).add
          ((mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew a r).mul_smooth (hDL_dir_cd r b))).sub
         (((hdir_π b r).mul_smooth (hDL_cd r a)).add
          ((mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew b r).mul_smooth (hDL_dir_cd r a))))).congr
        fun x hx => ?_
      unfold dirDeriv4
      have hd_π : ∀ u r : Fin 4, DifferentiableAt ℝ (fun y => lieDerivMetric4 Z_ext g y u r) x :=
        fun u r => (((hπ_cd u r).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hd_DL : ∀ r u : Fin 4, DifferentiableAt ℝ (fun y => covDerivVecSlot4 g L y r u) x :=
        fun r u => (((hDL_cd r u).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hp_Tω : ∀ ρ : Fin 4,
          pderiv4 ρ T_ω x =
            ∑ r : Fin 4,
              ((pderiv4 ρ (fun y => lieDerivMetric4 Z_ext g y a r) x * covDerivVecSlot4 g L x r b +
                lieDerivMetric4 Z_ext g x a r * pderiv4 ρ (fun y => covDerivVecSlot4 g L y r b) x) -
               (pderiv4 ρ (fun y => lieDerivMetric4 Z_ext g y b r) x * covDerivVecSlot4 g L x r a +
                lieDerivMetric4 Z_ext g x b r * pderiv4 ρ (fun y => covDerivVecSlot4 g L y r a) x)) := by
        intro ρ; dsimp [T_ω]
        rw [pderiv4_sum Finset.univ (fun r _ =>
          ((hd_π a r).fun_mul (hd_DL r b)).fun_sub ((hd_π b r).fun_mul (hd_DL r a))) ρ]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pderiv4_sub ((hd_π a r).fun_mul (hd_DL r b)) ((hd_π b r).fun_mul (hd_DL r a)) ρ,
            pderiv4_mul (hd_π a r) (hd_DL r b) ρ, pderiv4_mul (hd_π b r) (hd_DL r a) ρ]
      simp_rw [hp_Tω]
      simp only [Fin.sum_univ_four]; ring
    -- First-order decomposition `(D_n π)_{ab} = Γ_{anb} + Γ_{bna}` on `U_loc`
    have hDπ_eq_Γ : ∀ y ∈ U_loc, ∀ n u v : Fin 4,
        covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, u, v] =
          ikGamma4 g Z_ext y ![u, n, v] + ikGamma4 g Z_ext y ![v, n, u] := by
      intro y hy n u v
      have hc : (![n, u, v] : Fin 3 → Fin 4) = Fin.cons n ![u, v] := by ext i; fin_cases i <;> rfl
      rw [hc, hΓ_expand y hy u n v, hΓ_expand y hy v n u]
      have hs1 := hDπ_sym y hy n v u
      have hs2 := hDπ_sym y hy v n u
      have hs3 := hDπ_sym y hy u v n
      linarith
    -- Vanishing `∑_{m, n} L^m L^n Γ^{(Z)}_{mnc} = 0` on `U_loc` from `hZ_jacobi` + `general_kostant`
    have hLL_Γ_zero : ∀ y ∈ U_loc, ∀ c : Fin 4,
        ∑ m : Fin 4, ∑ n : Fin 4, L y m * L y n * ikGamma4 g Z_ext y ![m, n, c] = 0 := by
      intro y hy c
      have hjac := hZ_jacobi y hy c
      have hkost_mn : ∀ m n : Fin 4,
          covDeriv2Covec4 g Z_ext y m n c =
            (∑ ρ : Fin 4, riemannLow4 g y c n m ρ * Z_ext y ρ) + ikGamma4 g Z_ext y ![m, n, c] :=
        fun m n => general_kostant_second_covDeriv4 hg_loc
          (fun μ => (hZ_cd μ).of_le (by simp)) hy m n c
      simp_rw [hkost_mn] at hjac
      have hsplit :
          (∑ m : Fin 4, ∑ n : Fin 4, L y m * L y n *
            ((∑ ρ : Fin 4, riemannLow4 g y c n m ρ * Z_ext y ρ) + ikGamma4 g Z_ext y ![m, n, c])) =
          (∑ m : Fin 4, ∑ n : Fin 4, ∑ ρ : Fin 4,
            L y m * L y n * riemannLow4 g y c n m ρ * Z_ext y ρ) +
          (∑ m : Fin 4, ∑ n : Fin 4, L y m * L y n * ikGamma4 g Z_ext y ![m, n, c]) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun ρ _ => by ring
      rw [hsplit] at hjac; linarith
    -- Contraction `∑_n L^n Γ^{(Z)}_{mnc} = Ḃ_{mc}` on `U_loc` from `deformConnLow4_sub_covDeriv_ikB4` + `h210_P`
    have hL_Γ_eq_Bdot : ∀ y ∈ U_loc, ∀ m c : Fin 4,
        ∑ n : Fin 4, L y n * ikGamma4 g Z_ext y ![m, n, c] =
          ikBdot4 g L Z_ext ω_skew y ![m, c] := by
      intro y hy m c
      have hsub : ∀ n : Fin 4,
          ikGamma4 g Z_ext y ![m, n, c] =
            covDeriv04 g 2 (ikB4 g Z_ext ω_skew) y (Fin.cons n ![m, c]) +
            (1 / 2 : ℝ) * ikP4 g Z_ext ω_skew y ![m, c, n] := by
        intro n
        have hd := deformConnLow4_sub_covDeriv_ikB4 hg_loc hZ_cd hω_cd hy m n c
        have hc3 : (![n, m, c] : Fin 3 → Fin 4) = Fin.cons n ![m, c] := by ext i; fin_cases i <;> rfl
        rw [hc3] at hd
        change ikGamma4 g Z_ext y ![m, n, c] - _ = _ at hd
        linarith
      simp_rw [hsub]
      have hP0 := h210_P y hy m c
      unfold ikBdot4
      have hcomb :
          (∑ n : Fin 4, L y n *
            (covDeriv04 g 2 (ikB4 g Z_ext ω_skew) y (Fin.cons n ![m, c]) +
             (1 / 2 : ℝ) * ikP4 g Z_ext ω_skew y ![m, c, n])) =
          (∑ n : Fin 4, L y n * covDeriv04 g 2 (ikB4 g Z_ext ω_skew) y (Fin.cons n ![m, c])) +
          (1 / 2 : ℝ) * (∑ n : Fin 4, L y n * ikP4 g Z_ext ω_skew y ![m, c, n]) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hcomb, hP0]; ring
    -- Differentiating `∑_{m, n} L^m L^n Γ^{(Z)}_{mnc} = 0` in `u` gives `-2 ∑_m (D_u L)^m Ḃ_{mc}`
    have hLL_DΓ : ∀ x ∈ U_loc, ∀ u c : Fin 4,
        ∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
          covDeriv04 g 3 (ikGamma4 g Z_ext) x ![u, m, n, c] =
        -2 * ∑ m : Fin 4, covDerivVecSlot4 g L x m u * ikBdot4 g L Z_ext ω_skew x ![m, c] := by
      intro x hx u c
      let S_c : Tensor04 2 := fun y idx => ikGamma4 g Z_ext y ![idx 0, idx 1, c]
      have hSc_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ 1 (fun y => S_c y γ) U_loc :=
        fun γ => (hΓZ_cd ![γ 0, γ 1, c]).of_le (by simp)
      have hd0 : pderiv4 u (fun y => ∑ m : Fin 4, ∑ n : Fin 4, L y m * L y n * S_c y ![m, n]) x = 0 := by
        have hev : (fun y => ∑ m : Fin 4, ∑ n : Fin 4, L y m * L y n * S_c y ![m, n]) =ᶠ[nhds x]
            fun _ => 0 := by
          filter_upwards [hU_loc.mem_nhds hx] with y hy
          exact hLL_Γ_zero y hy c
        rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_const]
      rw [pderiv4_double_contract_vec_tensor2 hg_loc
        (fun μ => (hL_cd μ).of_le (by simp)) hSc_cd hx u] at hd0
      -- Relate `covDeriv04 g 2 S_c x ![u, m, n]` to `covDeriv04 g 3 (ikGamma4 ...) x ![u, m, n, c]`
      have hDSc : ∀ m n : Fin 4,
          covDeriv04 g 2 S_c x ![u, m, n] =
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![u, m, n, c] +
              ∑ τ : Fin 4, christoffel4 g x τ u c * ikGamma4 g Z_ext x ![m, n, τ] := by
        intro m n
        have hc3 : (![u, m, n] : Fin 3 → Fin 4) = Fin.cons u ![m, n] := by ext i; fin_cases i <;> rfl
        have hc4 : (![u, m, n, c] : Fin 4 → Fin 4) = Fin.cons u ![m, n, c] := by
          ext i; fin_cases i <;> rfl
        rw [hc3, hc4, covDeriv04_cons, covDeriv04_cons, Fin.sum_univ_two, Fin.sum_univ_three]
        have hu20 : ∀ τ : Fin 4, Function.update (![m, n] : Fin 2 → Fin 4) 0 τ = ![τ, n] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu21 : ∀ τ : Fin 4, Function.update (![m, n] : Fin 2 → Fin 4) 1 τ = ![m, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu30 : ∀ τ : Fin 4, Function.update (![m, n, c] : Fin 3 → Fin 4) 0 τ = ![τ, n, c] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu31 : ∀ τ : Fin 4, Function.update (![m, n, c] : Fin 3 → Fin 4) 1 τ = ![m, τ, c] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu32 : ∀ τ : Fin 4, Function.update (![m, n, c] : Fin 3 → Fin 4) 2 τ = ![m, n, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval1_1, cons_eval2_1, cons_eval2_2]
        simp_rw [hu20, hu21, hu30, hu31, hu32]
        dsimp [S_c]
        simp only [Fin.sum_univ_four]; ring
      simp_rw [hDSc] at hd0
      have hkill_c :
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            ∑ τ : Fin 4, christoffel4 g x τ u c * ikGamma4 g Z_ext x ![m, n, τ]) = 0 := by
        trans (∑ τ : Fin 4, christoffel4 g x τ u c *
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n * ikGamma4 g Z_ext x ![m, n, τ]))
        · simp only [Fin.sum_univ_four]; ring
        · simp_rw [hLL_Γ_zero x hx, mul_zero, Finset.sum_const_zero]
      have hΓ_sym12 : ∀ m n : Fin 4, S_c x ![m, n] = ikGamma4 g Z_ext x ![m, n, c] ∧
          ikGamma4 g Z_ext x ![n, m, c] = ikGamma4 g Z_ext x ![m, n, c] := by
        intro m n
        refine ⟨rfl, ?_⟩
        rw [hΓ_expand x hx n m c, hΓ_expand x hx m n c, hDπ_sym x hx c n m]; ring
      have hL_Bdot : ∀ m : Fin 4,
          (∑ n : Fin 4, L x n * S_c x ![m, n]) = ikBdot4 g L Z_ext ω_skew x ![m, c] ∧
          (∑ n : Fin 4, L x n * S_c x ![n, m]) = ikBdot4 g L Z_ext ω_skew x ![m, c] := by
        intro m
        refine ⟨hL_Γ_eq_Bdot x hx m c, ?_⟩
        rw [← hL_Γ_eq_Bdot x hx m c]
        exact Finset.sum_congr rfl fun n _ => by
          dsimp [S_c]
          rw [(hΓ_sym12 m n).2]
      have hcomb_hd0 :
          (∑ m : Fin 4, ∑ n : Fin 4,
            (covDerivVecSlot4 g L x m u * L x n * S_c x ![m, n] +
             L x m * covDerivVecSlot4 g L x n u * S_c x ![m, n] +
             L x m * L x n *
              (covDeriv04 g 3 (ikGamma4 g Z_ext) x ![u, m, n, c] +
                ∑ τ : Fin 4, christoffel4 g x τ u c * ikGamma4 g Z_ext x ![m, n, τ]))) =
          (∑ m : Fin 4, covDerivVecSlot4 g L x m u * (∑ n : Fin 4, L x n * S_c x ![m, n])) +
          (∑ n : Fin 4, covDerivVecSlot4 g L x n u * (∑ m : Fin 4, L x m * S_c x ![m, n])) +
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![u, m, n, c]) +
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            ∑ τ : Fin 4, christoffel4 g x τ u c * ikGamma4 g Z_ext x ![m, n, τ]) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hcomb_hd0, hkill_c, add_zero] at hd0
      have hs1 : (∑ m : Fin 4, covDerivVecSlot4 g L x m u * (∑ n : Fin 4, L x n * S_c x ![m, n])) =
          ∑ m : Fin 4, covDerivVecSlot4 g L x m u * ikBdot4 g L Z_ext ω_skew x ![m, c] :=
        Finset.sum_congr rfl fun m _ => by rw [(hL_Bdot m).1]
      have hs2 : (∑ n : Fin 4, covDerivVecSlot4 g L x n u * (∑ m : Fin 4, L x m * S_c x ![m, n])) =
          ∑ n : Fin 4, covDerivVecSlot4 g L x n u * ikBdot4 g L Z_ext ω_skew x ![n, c] :=
        Finset.sum_congr rfl fun n _ => by rw [(hL_Bdot n).2]
      rw [hs1, hs2] at hd0
      linarith
    -- Now assemble `dirDeriv4 (T_π · ![a, b]) · (L ·) ∈ ℳ(ikZeroJetField4)`
    have hdir_Tπ : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => dirDeriv4 (fun y => T_π y ![a, b]) x (L x)) := by
      have hchr_Tπ : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
          (fun x => ∑ m : Fin 4, ∑ τ : Fin 4,
            ((L x m * christoffel4 g x τ m a) * T_π x ![τ, b] +
             (L x m * christoffel4 g x τ m b) * T_π x ![a, τ])) :=
        IsSmoothLinCombOn.sum Finset.univ fun m _ =>
          IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
            ((hT_π_mem τ b).smul_smooth ((hL_cd m).mul (hΓ_cd τ m a))).add
            ((hT_π_mem a τ).smul_smooth ((hL_cd m).mul (hΓ_cd τ m b)))
      have hBdot_terms : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
          (fun x =>
            (-2 * ∑ m : Fin 4, covDerivVecSlot4 g L x m a * ikBdot4 g L Z_ext ω_skew x ![m, b]) +
            (-2 * ∑ m : Fin 4, covDerivVecSlot4 g L x m b * ikBdot4 g L Z_ext ω_skew x ![m, a])) :=
        ((IsSmoothLinCombOn.sum Finset.univ fun m _ =>
            (mem_ikZeroJet_Bdot g L Z_ext ω_skew m b).smul_smooth (hDL_cd m a)).smul_smooth
          contDiffOn_const).add
        ((IsSmoothLinCombOn.sum Finset.univ fun m _ =>
            (mem_ikZeroJet_Bdot g L Z_ext ω_skew m a).smul_smooth (hDL_cd m b)).smul_smooth
          contDiffOn_const)
      have hpal_terms : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
          (fun x => ∑ m : Fin 4, ∑ n : Fin 4, (L x m * L x n) *
            ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, a, b, n] +
              lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, b, a, n]) -
             (∑ τ : Fin 4, riemann4 g x τ n m a * lieDerivMetric4 Z_ext g x τ b +
              ∑ τ : Fin 4, riemann4 g x τ n m b * lieDerivMetric4 Z_ext g x τ a))) :=
        IsSmoothLinCombOn.sum Finset.univ fun m _ =>
          IsSmoothLinCombOn.sum Finset.univ fun n _ =>
            ((((mem_ikZeroJet_lieDerivR hg_loc L Z_ext ω_skew ![m, a, b, n]).add
               (mem_ikZeroJet_lieDerivR hg_loc L Z_ext ω_skew ![m, b, a, n])).sub
              ((IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
                  (mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew τ b).smul_smooth (hR4_cd τ n m a)).add
               (IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
                  (mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew τ a).smul_smooth (hR4_cd τ n m b))))).smul_smooth
              ((hL_cd m).mul (hL_cd n))
      refine ((hBdot_terms.add hpal_terms).add hchr_Tπ).congr fun x hx => ?_
      -- Step A: `dirDeriv4 T_π = ∑_{m,n} L^m L^n (D_m D_n π)_{ab} + hchr_Tπ` via `hL_geod`
      have hgeod_slot : ∀ n : Fin 4, ∑ m : Fin 4, L x m * covDerivVecSlot4 g L x n m = 0 := by
        intro n
        have hg0 := congr_fun (hL_geod x hx) n
        simp only [Pi.zero_apply] at hg0
        unfold covDerivVec4 covDerivAlongVec4 at hg0
        unfold covDerivVecSlot4
        rw [← hg0]; simp only [Fin.sum_univ_four]; ring
      have hdir_eq_DDπ :
          dirDeriv4 (fun y => T_π y ![a, b]) x (L x) =
            (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
              covDeriv04 g 3 (covDeriv04 g 2 (ikPi4 g Z_ext)) x ![m, n, a, b]) +
            (∑ m : Fin 4, ∑ τ : Fin 4,
              ((L x m * christoffel4 g x τ m a) * T_π x ![τ, b] +
               (L x m * christoffel4 g x τ m b) * T_π x ![a, τ])) := by
        unfold dirDeriv4
        have hdL : ∀ n : Fin 4, DifferentiableAt ℝ (fun y => L y n) x := fun n =>
          (((hL_cd n).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        have hdDπ : ∀ n : Fin 4, DifferentiableAt ℝ
            (fun y => covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, a, b]) x := fun n =>
          (((hDπ_cd ![n, a, b]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt
            one_ne_zero
        have hp_Tπ : ∀ m : Fin 4,
            pderiv4 m (fun y => T_π y ![a, b]) x =
              ∑ n : Fin 4,
                (pderiv4 m (fun y => L y n) x * covDeriv04 g 2 (ikPi4 g Z_ext) x ![n, a, b] +
                 L x n * pderiv4 m (fun y => covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, a, b]) x) := by
          intro m; dsimp [T_π]
          rw [pderiv4_sum Finset.univ (fun n _ => (hdL n).fun_mul (hdDπ n)) m]
          exact Finset.sum_congr rfl fun n _ => pderiv4_mul (hdL n) (hdDπ n) m
        have hexp_DDπ : ∀ m n : Fin 4,
            covDeriv04 g 3 (covDeriv04 g 2 (ikPi4 g Z_ext)) x ![m, n, a, b] =
              pderiv4 m (fun y => covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, a, b]) x -
                ∑ τ : Fin 4,
                  (christoffel4 g x τ m n * covDeriv04 g 2 (ikPi4 g Z_ext) x ![τ, a, b] +
                   christoffel4 g x τ m a * covDeriv04 g 2 (ikPi4 g Z_ext) x ![n, τ, b] +
                   christoffel4 g x τ m b * covDeriv04 g 2 (ikPi4 g Z_ext) x ![n, a, τ]) := by
          intro m n
          have hc4 : (![m, n, a, b] : Fin 4 → Fin 4) = Fin.cons m ![n, a, b] := by
            ext i; fin_cases i <;> rfl
          rw [hc4, covDeriv04_cons, Fin.sum_univ_three]
          have h0 : ∀ τ : Fin 4, Function.update (![n, a, b] : Fin 3 → Fin 4) 0 τ = ![τ, a, b] := by
            intro τ; ext i; fin_cases i <;> simp
          have h1 : ∀ τ : Fin 4, Function.update (![n, a, b] : Fin 3 → Fin 4) 1 τ = ![n, τ, b] := by
            intro τ; ext i; fin_cases i <;> simp
          have h2 : ∀ τ : Fin 4, Function.update (![n, a, b] : Fin 3 → Fin 4) 2 τ = ![n, a, τ] := by
            intro τ; ext i; fin_cases i <;> simp
          simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
          simp_rw [h0, h1, h2, ← Finset.sum_add_distrib]
        simp_rw [hp_Tπ, hexp_DDπ]
        have hg_mul : ∀ n : Fin 4,
            (∑ m : Fin 4, L x m * covDerivVecSlot4 g L x n m) *
              covDeriv04 g 2 (ikPi4 g Z_ext) x ![n, a, b] = 0 :=
          fun n => by rw [hgeod_slot n, zero_mul]
        have hm0 := hg_mul 0
        have hm1 := hg_mul 1
        have hm2 := hg_mul 2
        have hm3 := hg_mul 3
        unfold covDerivVecSlot4 at hm0 hm1 hm2 hm3
        dsimp [T_π]
        simp only [Fin.sum_univ_four] at hm0 hm1 hm2 hm3 ⊢
        linear_combination hm0 + hm1 + hm2 + hm3
      -- Step B: Expand `(D_m D_n π)_{ab}` via `hDπ_eq_Γ` + `covDeriv_ikGamma4_comm`
      have hDDπ_pal : ∀ m n : Fin 4,
          covDeriv04 g 3 (covDeriv04 g 2 (ikPi4 g Z_ext)) x ![m, n, a, b] =
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![a, m, n, b] +
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![b, m, n, a] +
            ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, a, b, n] +
              lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, b, a, n]) -
             (∑ τ : Fin 4, riemann4 g x τ n m a * lieDerivMetric4 Z_ext g x τ b +
              ∑ τ : Fin 4, riemann4 g x τ n m b * lieDerivMetric4 Z_ext g x τ a)) := by
        intro m n
        have hc4 : (![m, n, a, b] : Fin 4 → Fin 4) = Fin.cons m ![n, a, b] := by
          ext i; fin_cases i <;> rfl
        have hc_a : (![m, a, n, b] : Fin 4 → Fin 4) = Fin.cons m ![a, n, b] := by
          ext i; fin_cases i <;> rfl
        have hc_b : (![m, b, n, a] : Fin 4 → Fin 4) = Fin.cons m ![b, n, a] := by
          ext i; fin_cases i <;> rfl
        have hD_add :
            covDeriv04 g 3 (covDeriv04 g 2 (ikPi4 g Z_ext)) x ![m, n, a, b] =
              covDeriv04 g 3 (ikGamma4 g Z_ext) x ![m, a, n, b] +
              covDeriv04 g 3 (ikGamma4 g Z_ext) x ![m, b, n, a] := by
          rw [hc4, hc_a, hc_b, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons,
              Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
          have hev : (fun y => covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, a, b]) =ᶠ[nhds x]
              (fun y => ikGamma4 g Z_ext y ![a, n, b] + ikGamma4 g Z_ext y ![b, n, a]) := by
            filter_upwards [hU_loc.mem_nhds hx] with y hy
            exact hDπ_eq_Γ y hy n a b
          have hd1 : DifferentiableAt ℝ (fun y => ikGamma4 g Z_ext y ![a, n, b]) x :=
            (((hΓZ_cd _).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
          have hd2 : DifferentiableAt ℝ (fun y => ikGamma4 g Z_ext y ![b, n, a]) x :=
            (((hΓZ_cd _).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
          rw [pderiv4_eq_of_eventuallyEq hev m, pderiv4_add hd1 hd2 m]
          have hu0 : ∀ (p q r τ : Fin 4), Function.update (![p, q, r] : Fin 3 → Fin 4) 0 τ = ![τ, q, r] := by
            intro p q r τ; ext i; fin_cases i <;> simp
          have hu1 : ∀ (p q r τ : Fin 4), Function.update (![p, q, r] : Fin 3 → Fin 4) 1 τ = ![p, τ, r] := by
            intro p q r τ; ext i; fin_cases i <;> simp
          have hu2 : ∀ (p q r τ : Fin 4), Function.update (![p, q, r] : Fin 3 → Fin 4) 2 τ = ![p, q, τ] := by
            intro p q r τ; ext i; fin_cases i <;> simp
          simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
          simp_rw [hu0, hu1, hu2, hDπ_eq_Γ x hx]
          simp only [Fin.sum_univ_four]; ring
        have hp1 := covDeriv_ikGamma4_comm hg_loc hZ_cd hx m a n b
        have hp2 := covDeriv_ikGamma4_comm hg_loc hZ_cd hx m b n a
        linarith
      rw [hdir_eq_DDπ]
      simp_rw [hDDπ_pal]
      have ha_ll := hLL_DΓ x hx a b
      have hb_ll := hLL_DΓ x hx b a
      have hsplit_ll :
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            (covDeriv04 g 3 (ikGamma4 g Z_ext) x ![a, m, n, b] +
             covDeriv04 g 3 (ikGamma4 g Z_ext) x ![b, m, n, a] +
             ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, a, b, n] +
               lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, b, a, n]) -
              (∑ τ : Fin 4, riemann4 g x τ n m a * lieDerivMetric4 Z_ext g x τ b +
               ∑ τ : Fin 4, riemann4 g x τ n m b * lieDerivMetric4 Z_ext g x τ a)))) =
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![a, m, n, b]) +
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![b, m, n, a]) +
          (∑ m : Fin 4, ∑ n : Fin 4, (L x m * L x n) *
            ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, a, b, n] +
              lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, b, a, n]) -
             (∑ τ : Fin 4, riemann4 g x τ n m a * lieDerivMetric4 Z_ext g x τ b +
              ∑ τ : Fin 4, riemann4 g x τ n m b * lieDerivMetric4 Z_ext g x τ a))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [hsplit_ll, ha_ll, hb_ll]
    -- Combine `dirDeriv4 Ḃ_{ab} = ½ dirDeriv4 T_π + ½ dirDeriv4 T_ω`
    refine (((hdir_Tπ.smul_smooth (contDiffOn_const (c := (1 / 2 : ℝ)))).add
      (hdir_Tω.smul_smooth (contDiffOn_const (c := (1 / 2 : ℝ)))))).congr fun x hx => ?_
    dsimp only [ikBaseTransField4]
    unfold dirDeriv4
    have hd1 : DifferentiableAt ℝ (fun y => T_π y ![a, b]) x :=
      (((hT_π_cd ![a, b]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ T_ω x :=
      ((hT_ω_cd.contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hev : (fun y => ikBdot4 g L Z_ext ω_skew y ![a, b]) =ᶠ[nhds x]
        (fun y => (1 / 2 : ℝ) * T_π y ![a, b] + (1 / 2 : ℝ) * T_ω y) := by
      filter_upwards [hU_loc.mem_nhds hx] with y hy
      exact hBdot_split y hy a b
    have hp : ∀ ρ : Fin 4,
        pderiv4 ρ (fun y => ikBdot4 g L Z_ext ω_skew y ![a, b]) x =
          (1 / 2 : ℝ) * pderiv4 ρ (fun y => T_π y ![a, b]) x +
          (1 / 2 : ℝ) * pderiv4 ρ T_ω x := by
      intro ρ
      rw [pderiv4_eq_of_eventuallyEq hev ρ,
          pderiv4_add (hd1.const_mul (1 / 2 : ℝ)) (hd2.const_mul (1 / 2 : ℝ)) ρ,
          pderiv4_const_mul hd1 (1 / 2 : ℝ) ρ, pderiv4_const_mul hd2 (1 / 2 : ℝ) ρ]
    simp_rw [hp]; simp only [Fin.sum_univ_four]; ring
  · -- Case 3 (`(2.13)`): `P_{abm}`
    let ω_T : Tensor04 2 := fun y idx => ω_skew y (idx 0) (idx 1)
    have hω_T_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω_T y γ) U_loc :=
      fun γ => hω_cd (γ 0) (γ 1)
    have hDω_cd : ∀ γ : Fin 3 → Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv04 g 2 ω_T y γ) U_loc :=
      contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc hω_T_cd
    -- Identity `P_{uvk} = Γ^{(Z)}_{kuv} - Γ^{(Z)}_{kvu} - (D_k ω_T)_{uv}` on `U_loc`
    have hP_eq_Γ : ∀ y ∈ U_loc, ∀ u v k : Fin 4,
        ikP4 g Z_ext ω_skew y ![u, v, k] =
          ikGamma4 g Z_ext y ![k, u, v] - ikGamma4 g Z_ext y ![k, v, u] -
          covDeriv04 g 2 ω_T y ![k, u, v] := by
      intro y hy u v k
      rw [hΓ_expand y hy k u v, hΓ_expand y hy k v u]
      have hs1 := hDπ_sym y hy k v u
      have hs2 := hDπ_sym y hy u k v
      have hs3 := hDπ_sym y hy v k u
      have hc : (![k, u, v] : Fin 3 → Fin 4) = Fin.cons k ![u, v] := by ext i; fin_cases i <;> rfl
      unfold ikP4
      simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
      rw [hc]; dsimp [ω_T]; linarith
    -- Differentiating `∑_r L^r P_{abr} = 0` in `m` gives `∑_r L^r (D_m P)_{abr} = - ∑_r (D_m L)^r P_{abr}`
    have hL_DmP : ∀ x ∈ U_loc,
        ∑ r : Fin 4, L x r * covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![m, a, b, r] =
          -∑ r : Fin 4, covDerivVecSlot4 g L x r m * ikP4 g Z_ext ω_skew x ![a, b, r] := by
      intro x hx
      have hd0 : pderiv4 m (fun y => ∑ r : Fin 4, L y r * ikP4 g Z_ext ω_skew y ![a, b, r]) x = 0 := by
        have hev : (fun y => ∑ r : Fin 4, L y r * ikP4 g Z_ext ω_skew y ![a, b, r]) =ᶠ[nhds x]
            fun _ => 0 := by
          filter_upwards [hU_loc.mem_nhds hx] with y hy
          exact h210_P y hy a b
        rw [pderiv4_eq_of_eventuallyEq hev m, pderiv4_const]
      have hdL : ∀ r : Fin 4, DifferentiableAt ℝ (fun y => L y r) x := fun r =>
        (((hL_cd r).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hdP : ∀ r : Fin 4, DifferentiableAt ℝ (fun y => ikP4 g Z_ext ω_skew y ![a, b, r]) x := fun r =>
        (((hP_cd ![a, b, r]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      rw [pderiv4_sum Finset.univ (fun r _ => (hdL r).fun_mul (hdP r)) m] at hd0
      have hexp_p : (∑ r : Fin 4, pderiv4 m (fun y => L y r * ikP4 g Z_ext ω_skew y ![a, b, r]) x) =
          ∑ r : Fin 4, (pderiv4 m (fun y => L y r) x * ikP4 g Z_ext ω_skew x ![a, b, r] +
            L x r * pderiv4 m (fun y => ikP4 g Z_ext ω_skew y ![a, b, r]) x) :=
        Finset.sum_congr rfl fun r _ => pderiv4_mul (hdL r) (hdP r) m
      rw [hexp_p] at hd0
      have hexp_DP : ∀ r : Fin 4,
          covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![m, a, b, r] =
            pderiv4 m (fun y => ikP4 g Z_ext ω_skew y ![a, b, r]) x -
              ∑ τ : Fin 4,
                (christoffel4 g x τ m a * ikP4 g Z_ext ω_skew x ![τ, b, r] +
                 christoffel4 g x τ m b * ikP4 g Z_ext ω_skew x ![a, τ, r] +
                 christoffel4 g x τ m r * ikP4 g Z_ext ω_skew x ![a, b, τ]) := by
        intro r
        have hc4 : (![m, a, b, r] : Fin 4 → Fin 4) = Fin.cons m ![a, b, r] := by
          ext i; fin_cases i <;> rfl
        rw [hc4, covDeriv04_cons, Fin.sum_univ_three]
        have h0 : ∀ τ : Fin 4, Function.update (![a, b, r] : Fin 3 → Fin 4) 0 τ = ![τ, b, r] := by
          intro τ; ext i; fin_cases i <;> simp
        have h1 : ∀ τ : Fin 4, Function.update (![a, b, r] : Fin 3 → Fin 4) 1 τ = ![a, τ, r] := by
          intro τ; ext i; fin_cases i <;> simp
        have h2 : ∀ τ : Fin 4, Function.update (![a, b, r] : Fin 3 → Fin 4) 2 τ = ![a, b, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
        simp_rw [h0, h1, h2, ← Finset.sum_add_distrib]
      simp_rw [hexp_DP]
      have hkill_a :
          (∑ r : Fin 4, L x r * ∑ τ : Fin 4, christoffel4 g x τ m a * ikP4 g Z_ext ω_skew x ![τ, b, r]) = 0 := by
        trans (∑ τ : Fin 4, christoffel4 g x τ m a *
          (∑ r : Fin 4, L x r * ikP4 g Z_ext ω_skew x ![τ, b, r]))
        · simp only [Fin.sum_univ_four]; ring
        · simp_rw [h210_P x hx _ b, mul_zero, Finset.sum_const_zero]
      have hkill_b :
          (∑ r : Fin 4, L x r * ∑ τ : Fin 4, christoffel4 g x τ m b * ikP4 g Z_ext ω_skew x ![a, τ, r]) = 0 := by
        trans (∑ τ : Fin 4, christoffel4 g x τ m b *
          (∑ r : Fin 4, L x r * ikP4 g Z_ext ω_skew x ![a, τ, r]))
        · simp only [Fin.sum_univ_four]; ring
        · simp_rw [h210_P x hx a _, mul_zero, Finset.sum_const_zero]
      have hsplit_p :
          (∑ r : Fin 4, L x r *
            (pderiv4 m (fun y => ikP4 g Z_ext ω_skew y ![a, b, r]) x -
              ∑ τ : Fin 4,
                (christoffel4 g x τ m a * ikP4 g Z_ext ω_skew x ![τ, b, r] +
                 christoffel4 g x τ m b * ikP4 g Z_ext ω_skew x ![a, τ, r] +
                 christoffel4 g x τ m r * ikP4 g Z_ext ω_skew x ![a, b, τ]))) =
          (∑ r : Fin 4, L x r * pderiv4 m (fun y => ikP4 g Z_ext ω_skew y ![a, b, r]) x) -
          (∑ r : Fin 4, L x r * ∑ τ : Fin 4, christoffel4 g x τ m a * ikP4 g Z_ext ω_skew x ![τ, b, r]) -
          (∑ r : Fin 4, L x r * ∑ τ : Fin 4, christoffel4 g x τ m b * ikP4 g Z_ext ω_skew x ![a, τ, r]) -
          (∑ r : Fin 4, L x r * ∑ τ : Fin 4, christoffel4 g x τ m r * ikP4 g Z_ext ω_skew x ![a, b, τ]) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hsplit_p, hkill_a, hkill_b, sub_zero, sub_zero]
      unfold covDerivVecSlot4
      simp only [Fin.sum_univ_four] at hd0 ⊢
      linarith
    -- Assemble all terms of `dirDeriv4 (P_{abm}) · (L ·) ∈ ℳ(ikZeroJetField4)`
    have hterm_P : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => -∑ r : Fin 4, covDerivVecSlot4 g L x r m * ikP4 g Z_ext ω_skew x ![a, b, r]) :=
      (IsSmoothLinCombOn.sum Finset.univ fun r _ =>
        (mem_ikZeroJet_P g L Z_ext ω_skew a b r).smul_smooth (hDL_cd r m)).neg
    have hterm_ωcomm : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => -∑ r : Fin 4, ∑ τ : Fin 4,
          ((L x r * riemann4 g x τ a m r) * ω_skew x τ b +
           (L x r * riemann4 g x τ b m r) * ω_skew x a τ)) :=
      (IsSmoothLinCombOn.sum Finset.univ fun r _ =>
        IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
          ((mem_ikZeroJet_omega hg_loc L Z_ext hω_skew τ b).smul_smooth
            ((hL_cd r).mul (hR4_cd τ a m r))).add
          ((mem_ikZeroJet_omega hg_loc L Z_ext hω_skew a τ).smul_smooth
            ((hL_cd r).mul (hR4_cd τ b m r)))).neg
    have hterm_palP : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => ∑ r : Fin 4, L x r *
          ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, b, a] -
            lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, a, b]) -
           (∑ τ : Fin 4, riemann4 g x τ a r m * lieDerivMetric4 Z_ext g x τ b -
            ∑ τ : Fin 4, riemann4 g x τ b r m * lieDerivMetric4 Z_ext g x τ a))) :=
      IsSmoothLinCombOn.sum Finset.univ fun r _ =>
        (((mem_ikZeroJet_lieDerivR hg_loc L Z_ext ω_skew ![r, m, b, a]).sub
          (mem_ikZeroJet_lieDerivR hg_loc L Z_ext ω_skew ![r, m, a, b])).sub
         ((IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
            (mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew τ b).smul_smooth (hR4_cd τ a r m)).sub
          (IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
            (mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew τ a).smul_smooth (hR4_cd τ b r m)))).smul_smooth
          (hL_cd r)
    have hchr_P : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => ∑ r : Fin 4, ∑ τ : Fin 4,
          ((L x r * christoffel4 g x τ r a) * ikP4 g Z_ext ω_skew x ![τ, b, m] +
           (L x r * christoffel4 g x τ r b) * ikP4 g Z_ext ω_skew x ![a, τ, m] +
           (L x r * christoffel4 g x τ r m) * ikP4 g Z_ext ω_skew x ![a, b, τ])) :=
      IsSmoothLinCombOn.sum Finset.univ fun r _ =>
        IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
          (((mem_ikZeroJet_P g L Z_ext ω_skew τ b m).smul_smooth ((hL_cd r).mul (hΓ_cd τ r a))).add
           ((mem_ikZeroJet_P g L Z_ext ω_skew a τ m).smul_smooth ((hL_cd r).mul (hΓ_cd τ r b)))).add
          ((mem_ikZeroJet_P g L Z_ext ω_skew a b τ).smul_smooth ((hL_cd r).mul (hΓ_cd τ r m)))
    refine (((hterm_P.add hterm_ωcomm).add hterm_palP).add hchr_P).congr fun x hx => ?_
    dsimp only [ikBaseTransField4]
    have hdir_eq_DP :
        dirDeriv4 (fun y => ikP4 g Z_ext ω_skew y ![a, b, m]) x (L x) =
          (∑ r : Fin 4, L x r * covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![r, a, b, m]) +
          (∑ r : Fin 4, ∑ τ : Fin 4,
            ((L x r * christoffel4 g x τ r a) * ikP4 g Z_ext ω_skew x ![τ, b, m] +
             (L x r * christoffel4 g x τ r b) * ikP4 g Z_ext ω_skew x ![a, τ, m] +
             (L x r * christoffel4 g x τ r m) * ikP4 g Z_ext ω_skew x ![a, b, τ])) := by
      unfold dirDeriv4
      have hexp : ∀ r : Fin 4,
          covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![r, a, b, m] =
            pderiv4 r (fun y => ikP4 g Z_ext ω_skew y ![a, b, m]) x -
              ∑ τ : Fin 4,
                (christoffel4 g x τ r a * ikP4 g Z_ext ω_skew x ![τ, b, m] +
                 christoffel4 g x τ r b * ikP4 g Z_ext ω_skew x ![a, τ, m] +
                 christoffel4 g x τ r m * ikP4 g Z_ext ω_skew x ![a, b, τ]) := by
        intro r
        have hc4 : (![r, a, b, m] : Fin 4 → Fin 4) = Fin.cons r ![a, b, m] := by
          ext i; fin_cases i <;> rfl
        rw [hc4, covDeriv04_cons, Fin.sum_univ_three]
        have h0 : ∀ τ : Fin 4, Function.update (![a, b, m] : Fin 3 → Fin 4) 0 τ = ![τ, b, m] := by
          intro τ; ext i; fin_cases i <;> simp
        have h1 : ∀ τ : Fin 4, Function.update (![a, b, m] : Fin 3 → Fin 4) 1 τ = ![a, τ, m] := by
          intro τ; ext i; fin_cases i <;> simp
        have h2 : ∀ τ : Fin 4, Function.update (![a, b, m] : Fin 3 → Fin 4) 2 τ = ![a, b, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
        simp_rw [h0, h1, h2, ← Finset.sum_add_distrib]
      simp_rw [hexp]; simp only [Fin.sum_univ_four]; ring
    have hDP_pal : ∀ r : Fin 4,
        covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![r, a, b, m] =
          covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![m, a, b, r] -
          (∑ τ : Fin 4, (riemann4 g x τ a m r * ω_skew x τ b + riemann4 g x τ b m r * ω_skew x a τ)) +
          ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, b, a] -
            lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, a, b]) -
           (∑ τ : Fin 4, riemann4 g x τ a r m * lieDerivMetric4 Z_ext g x τ b -
            ∑ τ : Fin 4, riemann4 g x τ b r m * lieDerivMetric4 Z_ext g x τ a)) := by
      intro r
      have hD_decomp : ∀ w k : Fin 4,
          covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![w, a, b, k] =
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![w, k, a, b] -
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![w, k, b, a] -
            covDeriv04 g 3 (covDeriv04 g 2 ω_T) x ![w, k, a, b] := by
        intro w k
        have hc0 : (![w, a, b, k] : Fin 4 → Fin 4) = Fin.cons w ![a, b, k] := by
          ext i; fin_cases i <;> rfl
        have hc1 : (![w, k, a, b] : Fin 4 → Fin 4) = Fin.cons w ![k, a, b] := by
          ext i; fin_cases i <;> rfl
        have hc2 : (![w, k, b, a] : Fin 4 → Fin 4) = Fin.cons w ![k, b, a] := by
          ext i; fin_cases i <;> rfl
        rw [hc0, hc1, hc2, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons,
            Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
        have hev : (fun y => ikP4 g Z_ext ω_skew y ![a, b, k]) =ᶠ[nhds x]
            (fun y => ikGamma4 g Z_ext y ![k, a, b] - ikGamma4 g Z_ext y ![k, b, a] -
              covDeriv04 g 2 ω_T y ![k, a, b]) := by
          filter_upwards [hU_loc.mem_nhds hx] with y hy
          exact hP_eq_Γ y hy a b k
        have hd1 : DifferentiableAt ℝ (fun y => ikGamma4 g Z_ext y ![k, a, b]) x :=
          (((hΓZ_cd _).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        have hd2 : DifferentiableAt ℝ (fun y => ikGamma4 g Z_ext y ![k, b, a]) x :=
          (((hΓZ_cd _).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        have hd3 : DifferentiableAt ℝ (fun y => covDeriv04 g 2 ω_T y ![k, a, b]) x :=
          (((hDω_cd _).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        rw [pderiv4_eq_of_eventuallyEq hev w, pderiv4_sub (hd1.fun_sub hd2) hd3 w, pderiv4_sub hd1 hd2 w]
        have hu0 : ∀ (p q s τ : Fin 4), Function.update (![p, q, s] : Fin 3 → Fin 4) 0 τ = ![τ, q, s] := by
          intro p q s τ; ext i; fin_cases i <;> simp
        have hu1 : ∀ (p q s τ : Fin 4), Function.update (![p, q, s] : Fin 3 → Fin 4) 1 τ = ![p, τ, s] := by
          intro p q s τ; ext i; fin_cases i <;> simp
        have hu2 : ∀ (p q s τ : Fin 4), Function.update (![p, q, s] : Fin 3 → Fin 4) 2 τ = ![p, q, τ] := by
          intro p q s τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
        simp_rw [hu0, hu1, hu2, hP_eq_Γ x hx]
        simp only [Fin.sum_univ_four]; ring
      have hω_comm :
          covDeriv04 g 3 (covDeriv04 g 2 ω_T) x ![m, r, a, b] -
            covDeriv04 g 3 (covDeriv04 g 2 ω_T) x ![r, m, a, b] =
          -∑ τ : Fin 4, (riemann4 g x τ a m r * ω_skew x τ b + riemann4 g x τ b m r * ω_skew x a τ) := by
        have hr := covDeriv04_comm hg_loc (fun γ => (hω_T_cd γ).of_le (by simp)) hx m r ![a, b]
        have hc1 : Fin.cons m (Fin.cons r ![a, b]) = ![m, r, a, b] := by ext i; fin_cases i <;> rfl
        have hc2 : Fin.cons r (Fin.cons m ![a, b]) = ![r, m, a, b] := by ext i; fin_cases i <;> rfl
        rw [hc1, hc2, Fin.sum_univ_two] at hr
        have hu0 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 0 τ = ![τ, b] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu1 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 1 τ = ![a, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval1_1] at hr
        simp_rw [hu0, hu1, ← Finset.sum_add_distrib] at hr
        exact hr
      have hd_rm := hD_decomp r m
      have hd_mr := hD_decomp m r
      have hp1 := covDeriv_ikGamma4_comm hg_loc hZ_cd hx r m a b
      have hp2 := covDeriv_ikGamma4_comm hg_loc hZ_cd hx r m b a
      linarith
    rw [hdir_eq_DP]
    simp_rw [hDP_pal]
    have hm_sum := hL_DmP x hx
    have hsplit_r :
        (∑ r : Fin 4, L x r *
          (covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![m, a, b, r] -
           (∑ τ : Fin 4, (riemann4 g x τ a m r * ω_skew x τ b + riemann4 g x τ b m r * ω_skew x a τ)) +
           ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, b, a] -
             lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, a, b]) -
            (∑ τ : Fin 4, riemann4 g x τ a r m * lieDerivMetric4 Z_ext g x τ b -
             ∑ τ : Fin 4, riemann4 g x τ b r m * lieDerivMetric4 Z_ext g x τ a)))) =
        (∑ r : Fin 4, L x r * covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![m, a, b, r]) +
        (-∑ r : Fin 4, ∑ τ : Fin 4,
          ((L x r * riemann4 g x τ a m r) * ω_skew x τ b +
           (L x r * riemann4 g x τ b m r) * ω_skew x a τ)) +
        (∑ r : Fin 4, L x r *
          ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, b, a] -
            lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, a, b]) -
           (∑ τ : Fin 4, riemann4 g x τ a r m * lieDerivMetric4 Z_ext g x τ b -
            ∑ τ : Fin 4, riemann4 g x τ b r m * lieDerivMetric4 Z_ext g x τ a))) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Fin.sum_univ_four]; ring
    rw [hsplit_r, hm_sum]

/-- **Ionescu–Klainerman Lemma 2.7** (`J. Amer. Math. Soc.` 26 (2013), §2.1, eqs. `(2.12)`–`(2.13)`):
along the transverse geodesic flow `L`, each base transport scalar `φ ∈ (B_{ab}, Ḃ_{ab}, P_{abm})`
satisfies `dirDeriv4 φ · (L ·) ∈ ℳ(W, B, Ḃ, P)` (`0`-jet linear combinations only, with no `∂B, ∂Ḃ, ∂P, ∂W`). -/
private lemma ik_lemma_2_7_transport
    {W_amb V_f W_neg W_loc : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hW_loc : IsOpen W_loc)
    (hV_f_sub : V_f ⊆ W_amb) (hW_loc_sub : W_loc ⊆ V_f)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg L Z_ext : VecField4} {ω_skew : Sym2Field4}
    (hZ_kill : IsKillingField4 Z_neg g (stationaryCylinder4 W_neg))
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W_loc))
    (hZ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext x μ) (stationaryCylinder4 W_loc))
    (hω_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ω_skew x α β) (stationaryCylinder4 W_loc))
    (hL_time : ∀ q ∈ W_loc, ∀ t : ℝ, L (spacetimePoint4 t q) = L (spacetimePoint4 0 q))
    (hZ_time : ∀ q ∈ W_loc, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q))
    (hω_time : ∀ q ∈ W_loc, ∀ t : ℝ, ∀ α β : Fin 4,
      ω_skew (spacetimePoint4 t q) α β = ω_skew (spacetimePoint4 0 q) α β)
    (hL_geod : ∀ x ∈ stationaryCylinder4 W_loc, covDerivVec4 g L L x = 0)
    (hZ_agree : ∀ x ∈ stationaryCylinder4 W_loc,
      f x < f (spacetimePoint4 0 q₀) → Z_ext x = Z_neg x)
    (hω_agree : ∀ x ∈ stationaryCylinder4 W_loc,
      f x < f (spacetimePoint4 0 q₀) → ∀ α β : Fin 4, ω_skew x α β = 0)
    (hω_skew : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4, ω_skew x β α = -ω_skew x α β)
    (hZ_jacobi : ∀ x ∈ stationaryCylinder4 W_loc, ∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDeriv2Covec4 g Z_ext x α β μ =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
          L x α * L x β * riemannLow4 g x μ β α ρ * Z_ext x ρ)
    (hω_transport : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
      covDerivSym2Along4 g (L x) ω_skew x α β =
        ∑ ρ : Fin 4,
          (lieDerivMetric4 Z_ext g x α ρ * covDerivVecSlot4 g L x ρ β -
           lieDerivMetric4 Z_ext g x β ρ * covDerivVecSlot4 g L x ρ α))
    (htransport_zero : ∀ (m : ℕ) (u : Fin m → Vec4 → ℝ) (A : Vec4 → Fin m → Fin m → ℝ),
      (∀ i : Fin m, DifferentiableOn ℝ (u i) (stationaryCylinder4 W_loc)) →
      (∀ i : Fin m, ∀ q ∈ W_loc, ∀ t : ℝ,
        u i (spacetimePoint4 t q) = u i (spacetimePoint4 0 q)) →
      (∀ i j : Fin m, ContinuousOn (fun x => A x i j) (stationaryCylinder4 W_loc)) →
      (∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) → ∀ i : Fin m, u i x = 0) →
      (∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin m,
        dirDeriv4 (u i) x (L x) = ∑ j : Fin m, A x i j * u j x) →
      ∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin m, u i x = 0)
    (b_idx : ikBaseTransIdx4) :
    IsSmoothLinCombOn (stationaryCylinder4 W_loc)
      (ikZeroJetField4 g L Z_ext ω_skew)
      (fun x => dirDeriv4 (ikBaseTransField4 g L Z_ext ω_skew b_idx) x (L x)) := by
  obtain ⟨_, h28, _⟩ := ik_lemma_2_6_orthogonality hW_amb hV_f hW_loc hV_f_sub hW_loc_sub
    hg hT_kill hf_cd hf_stat hsub_neg hZ_kill hL_cd hZ_cd hω_cd hL_time hZ_time hω_time
    hL_geod hZ_agree hω_agree hZ_jacobi hω_transport htransport_zero
  exact ik_lemma_2_7_transport_of_orthogonality hW_amb hW_loc hV_f_sub hW_loc_sub
    hg hL_cd hZ_cd hω_cd hL_geod hω_skew hZ_jacobi hω_transport h28 b_idx

/-- **Section 2B Main Theorem (Ionescu–Klainerman 2013, Proposition 2.9 & eq. `(2.25)`,
Alexakis–Ionescu–Klainerman 2010, eq. `(5.13)`)**:
given a smooth stationary 4D Einstein-vacuum spacetime `(stationaryCylinder4 W_amb, g, T = ∂₀)`,
a `T`-invariant smooth boundary defining function `f` with `∇f(0, q₀) ≠ 0`, and a smooth
Killing vector field `Z_neg` on `stationaryCylinder4 W_neg` (`{f < f(0, q₀)} ⊆ W_neg`) commuting
with `T`, there exist an open neighborhood `W_loc ⊆ V_f` of `q₀`, a smooth `T`-invariant
transverse geodesic field `L` with `L(f)(0, q₀) > 0`, a smooth `T`-invariant candidate extension
`Z_ext` agreeing with `Z_neg` on `{f < f(0, q₀)}`, and finite smooth `T`-invariant scalar families
`G : ikWaveIdx4 → Vec4 → ℝ` (`256` components) and `H : ikTransIdx4 → Vec4 → ℝ` (`480` components)
vanishing on `{f < f(0, q₀)}` such that:
1. on every compact subset `K ⊆ stationaryCylinder4 W_loc`, `(G, H)` satisfies the closed
   wave-transport differential inequality system `(2.25)` with no derivatives of `H` on the RHS; and
2. vanishing of `H` at any point `x ∈ stationaryCylinder4 W_loc` implies `(ℒ_{Z_ext} g)(x) = 0`. -/
theorem exists_closed_wave_transport_killing_system
    {W_amb V_f W_neg : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hW_neg : IsOpen W_neg)
    (hV_f_sub : V_f ⊆ W_amb) (hW_neg_sub : W_neg ⊆ V_f)
    {g : Sym2Field4}
    (hg_vac : SatisfiesEinsteinVacuum4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} (hq₀ : q₀ ∈ V_f)
    {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hf_grad : ∃ μ : Fin 4, pderiv4 μ f (spacetimePoint4 0 q₀) ≠ 0)
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg : VecField4}
    (hZ_kill : IsKillingField4 Z_neg g (stationaryCylinder4 W_neg))
    (hZ_comm : ∀ x ∈ stationaryCylinder4 W_neg, lieBracket4 stationaryVec4 Z_neg x = 0) :
    ∃ (W_loc : Set Vec3) (L Z_ext : VecField4)
      (G : ikWaveIdx4 → Vec4 → ℝ) (H : ikTransIdx4 → Vec4 → ℝ),
      IsOpen W_loc ∧ q₀ ∈ W_loc ∧ W_loc ⊆ V_f ∧
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W_loc)) ∧
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext x μ) (stationaryCylinder4 W_loc)) ∧
      (∀ q ∈ W_loc, ∀ t : ℝ, L (spacetimePoint4 t q) = L (spacetimePoint4 0 q)) ∧
      (∀ q ∈ W_loc, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q)) ∧
      0 < dirDeriv4 f (spacetimePoint4 0 q₀) (L (spacetimePoint4 0 q₀)) ∧
      (∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) → Z_ext x = Z_neg x) ∧
      (∀ i : ikWaveIdx4, ContDiffOn ℝ (⊤ : ℕ∞) (G i) (stationaryCylinder4 W_loc)) ∧
      (∀ j : ikTransIdx4, ContDiffOn ℝ (⊤ : ℕ∞) (H j) (stationaryCylinder4 W_loc)) ∧
      (∀ i : ikWaveIdx4, ∀ q ∈ W_loc, ∀ t : ℝ,
        G i (spacetimePoint4 t q) = G i (spacetimePoint4 0 q)) ∧
      (∀ j : ikTransIdx4, ∀ q ∈ W_loc, ∀ t : ℝ,
        H j (spacetimePoint4 t q) = H j (spacetimePoint4 0 q)) ∧
      (∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) →
        (∀ i : ikWaveIdx4, G i x = 0) ∧ (∀ j : ikTransIdx4, H j x = 0)) ∧
      (∀ x ∈ stationaryCylinder4 W_loc,
        (∀ j : ikTransIdx4, H j x = 0) → ∀ a b : Fin 4, lieDerivMetric4 Z_ext g x a b = 0) ∧
      (∀ K : Set Vec4, IsCompact K → K ⊆ stationaryCylinder4 W_loc →
        ∃ M : ℝ, 0 ≤ M ∧
          (∀ x ∈ K, ∀ i : ikWaveIdx4,
            |waveOp4 g (G i) x| ≤
              M * ((∑ l : ikWaveIdx4, |G l x|) +
                   (∑ l : ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
                   (∑ m : ikTransIdx4, |H m x|))) ∧
          (∀ x ∈ K, ∀ j : ikTransIdx4,
            |dirDeriv4 (H j) x (L x)| ≤
              M * ((∑ l : ikWaveIdx4, |G l x|) +
                   (∑ l : ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
                   (∑ m : ikTransIdx4, |H m x|)))) := by
  have hg := hg_vac.toIsSmoothLorentzianMetric4
  obtain ⟨W_loc, L, Z_ext, ω_skew, hW_loc, hq₀_loc, hW_loc_sub,
      hL_cd, hZ_cd, hω_cd, hL_time, hZ_time, hω_time, hL_geod,
      hZ_agree, hω_agree, hω_skew, hZ_jacobi, hω_transport, htransport_zero, hLf_pos⟩ :=
    exists_transverse_geodesic_killing_extension_candidates hW_amb hV_f hW_neg
      hV_f_sub hW_neg_sub hg hT_kill hq₀ hf_cd hf_stat hf_grad hsub_neg hZ_kill hZ_comm
  let U_loc : Set Vec4 := stationaryCylinder4 W_loc
  have hU_loc : IsOpen U_loc := isOpen_stationaryCylinder4 hW_loc
  have hW_loc_amb : W_loc ⊆ W_amb := hW_loc_sub.trans hV_f_sub
  have hU_sub_amb : U_loc ⊆ stationaryCylinder4 W_amb := stationaryCylinder4_mono hW_loc_amb
  have hg_loc : IsSmoothLorentzianMetric4 g U_loc :=
    ⟨hU_loc, fun μ ν => (hg.smooth μ ν).mono hU_sub_amb,
     fun x hx => hg.lorentzian x (hU_sub_amb hx)⟩
  have hg_vac_loc : SatisfiesEinsteinVacuum4 g U_loc :=
    ⟨hg_loc, fun x hx => hg_vac.ricci_zero x (hU_sub_amb hx)⟩
  have hdet_loc : ∀ x ∈ U_loc, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg_loc.lorentzian x hx).det_neg
  let G : ikWaveIdx4 → Vec4 → ℝ := ikWaveField4 g Z_ext ω_skew
  let H : ikTransIdx4 → Vec4 → ℝ := ikTransField4 g L Z_ext ω_skew
  -- Smoothness of `(G, H)` and `0`-jets `(W, B, Ḃ, P)`
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 Z_ext g y p q) U_loc := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ_cd ρ).mul (contDiffOn_pderiv4_top ρ hU_loc (hg_loc.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth ρ q).mul (contDiffOn_pderiv4_top p hU_loc (hZ_cd ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth p ρ).mul (contDiffOn_pderiv4_top q hU_loc (hZ_cd ρ)))
  have hB_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikB4 g Z_ext ω_skew y γ) U_loc :=
    fun γ => contDiffOn_const.mul ((hπ_cd (γ 0) (γ 1)).add (hω_cd (γ 0) (γ 1)))
  have hBdot_cd : ∀ γ : Fin 2 → Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikBdot4 g L Z_ext ω_skew y γ) U_loc := by
    intro γ; unfold ikBdot4
    have hDB := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc hB_cd
    exact ContDiffOn.sum fun ρ _ => (hL_cd ρ).mul (hDB _)
  have hP_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikP4 g Z_ext ω_skew y γ) U_loc := by
    intro γ; unfold ikP4
    have hDπ := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2) (fun δ => hπ_cd (δ 0) (δ 1))
    have hDω := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2) (fun δ => hω_cd (δ 0) (δ 1))
    exact ((hDπ _).sub (hDπ _)).sub (hDω _)
  have hW_cd : ∀ γ : Fin 4 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikW4 g Z_ext ω_skew y γ) U_loc := by
    intro γ; unfold ikW4 boxProdR4
    have hRl := fun a b c d => contDiffOn_riemannLow4 hU_loc hg_loc.smooth hdet_loc a b c d
    have hR_cd : ∀ δ : Fin 4 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => riemannTensor04 g y δ) U_loc :=
      fun δ => hRl (δ 0) (δ 1) (δ 2) (δ 3)
    have hgi_cd := fun p q => Coordinate.smooth_inv hg_loc.smooth hdet_loc p q
    have hLR : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDeriv04 Z_ext 4 (riemannTensor04 g) y γ) U_loc := by
      unfold lieDeriv04
      exact (ContDiffOn.sum fun σ _ => (hZ_cd σ).mul (contDiffOn_pderiv4_top σ hU_loc (hR_cd γ))).add
        (ContDiffOn.sum fun j _ => ContDiffOn.sum fun ρ _ =>
          (contDiffOn_pderiv4_top (γ j) hU_loc (hZ_cd ρ)).mul (hR_cd _))
    refine hLR.sub (ContDiffOn.sum fun σ _ => ContDiffOn.sum fun τ _ => (hgi_cd σ τ).mul ?_)
    exact ((((hB_cd _).mul (hRl _ _ _ _)).add ((hB_cd _).mul (hRl _ _ _ _))).add
           ((hB_cd _).mul (hRl _ _ _ _))).add ((hB_cd _).mul (hRl _ _ _ _))
  have hG_cd : ∀ i : ikWaveIdx4, ContDiffOn ℝ (⊤ : ℕ∞) (G i) U_loc :=
    fun i => hW_cd ![i.1, i.2.1, i.2.2.1, i.2.2.2]
  have hbase_cd : ∀ b : ikBaseTransIdx4,
      ContDiffOn ℝ (⊤ : ℕ∞) (ikBaseTransField4 g L Z_ext ω_skew b) U_loc := by
    intro b; rcases b with ⟨u, v⟩ | ⟨⟨u, v⟩ | ⟨u, v, w⟩⟩
    · exact hB_cd ![u, v]
    · exact hBdot_cd ![u, v]
    · exact hP_cd ![u, v, w]
  have hH_cd : ∀ j : ikTransIdx4, ContDiffOn ℝ (⊤ : ℕ∞) (H j) U_loc := by
    intro ⟨b, o⟩; cases o with
    | none => exact hbase_cd b
    | some μ => exact contDiffOn_pderiv4_top μ hU_loc (hbase_cd b)
  have hzeroJet_diff : ∀ m : ikZeroJetIdx4,
      DifferentiableOn ℝ (ikZeroJetField4 g L Z_ext ω_skew m) U_loc := by
    intro m; cases m with
    | inl i => exact (hG_cd i).differentiableOn (by simp)
    | inr b => exact (hbase_cd b).differentiableOn (by simp)
  -- Time-independence of `(G, H)`
  obtain ⟨hg_time, hginv_time, _, hriem_time⟩ :=
    stationary_metric_jets_time_indep hW_amb hg hT_kill
  have hπ_time : ∀ p q : Fin 4, ∀ q' ∈ W_loc, ∀ t : ℝ,
      lieDerivMetric4 Z_ext g (spacetimePoint4 t q') p q =
        lieDerivMetric4 Z_ext g (spacetimePoint4 0 q') p q := by
    intro p q q' hq' t
    unfold lieDerivMetric4
    have hg_entry : ∀ u v : Fin 4, ∀ q'' ∈ W_loc, ∀ τ : ℝ,
        g (spacetimePoint4 τ q'') u v = g (spacetimePoint4 0 q'') u v :=
      fun u v q'' hq'' τ => congr_fun (congr_fun (hg_time q'' (hW_loc_amb hq'') τ) u) v
    have hdg : ∀ ρ : Fin 4,
        pderiv4 ρ (fun y => g y p q) (spacetimePoint4 t q') =
          pderiv4 ρ (fun y => g y p q) (spacetimePoint4 0 q') :=
      fun ρ => time_indep_pderiv4 hW_loc ((hg_loc.smooth p q).of_le (by simp))
        (hg_entry p q) ρ q' hq' t
    have hdZ : ∀ u ρ : Fin 4,
        pderiv4 u (fun y => Z_ext y ρ) (spacetimePoint4 t q') =
          pderiv4 u (fun y => Z_ext y ρ) (spacetimePoint4 0 q') :=
      fun u ρ => time_indep_pderiv4 hW_loc ((hZ_cd ρ).of_le (by simp))
        (fun q'' hq'' τ => congr_fun (hZ_time q'' hq'' τ) ρ) u q' hq' t
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·)
      (Finset.sum_congr rfl fun ρ _ => by rw [congr_fun (hZ_time q' hq' t) ρ, hdg ρ])
      (Finset.sum_congr rfl fun ρ _ => by rw [hg_entry ρ q q' hq' t, hdZ p ρ]))
      (Finset.sum_congr rfl fun ρ _ => by rw [hg_entry p ρ q' hq' t, hdZ q ρ])
  have hB_time : ∀ γ : Fin 2 → Fin 4, ∀ q' ∈ W_loc, ∀ t : ℝ,
      ikB4 g Z_ext ω_skew (spacetimePoint4 t q') γ =
        ikB4 g Z_ext ω_skew (spacetimePoint4 0 q') γ := by
    intro γ q' hq' t; unfold ikB4
    rw [hπ_time (γ 0) (γ 1) q' hq' t, hω_time q' hq' t (γ 0) (γ 1)]
  have hBdot_time : ∀ γ : Fin 2 → Fin 4, ∀ q' ∈ W_loc, ∀ t : ℝ,
      ikBdot4 g L Z_ext ω_skew (spacetimePoint4 t q') γ =
        ikBdot4 g L Z_ext ω_skew (spacetimePoint4 0 q') γ := by
    intro γ q' hq' t; unfold ikBdot4
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [congr_fun (hL_time q' hq' t) ρ,
        covDeriv04_time_indep hW_amb hW_loc hW_loc_amb hg hT_kill
          (fun δ => (hB_cd δ).of_le (by simp)) hB_time _ q' hq' t]
  have hP_time : ∀ γ : Fin 3 → Fin 4, ∀ q' ∈ W_loc, ∀ t : ℝ,
      ikP4 g Z_ext ω_skew (spacetimePoint4 t q') γ =
        ikP4 g Z_ext ω_skew (spacetimePoint4 0 q') γ := by
    intro γ q' hq' t; unfold ikP4
    have hDπ_t := covDeriv04_time_indep hW_amb hW_loc hW_loc_amb hg hT_kill
      (k := 2) (V := ikPi4 g Z_ext) (fun δ => (hπ_cd (δ 0) (δ 1)).of_le (by simp))
      (fun δ => hπ_time (δ 0) (δ 1))
    have hDω_t := covDeriv04_time_indep hW_amb hW_loc hW_loc_amb hg hT_kill
      (k := 2) (V := fun y i => ω_skew y (i 0) (i 1))
      (fun δ => (hω_cd (δ 0) (δ 1)).of_le (by simp))
      (fun δ q'' hq'' τ => hω_time q'' hq'' τ (δ 0) (δ 1))
    exact congr_arg₂ (· - ·) (congr_arg₂ (· - ·)
      (hDπ_t _ q' hq' t) (hDπ_t _ q' hq' t)) (hDω_t _ q' hq' t)
  have hG_time : ∀ i : ikWaveIdx4, ∀ q' ∈ W_loc, ∀ t : ℝ,
      G i (spacetimePoint4 t q') = G i (spacetimePoint4 0 q') := by
    intro i q' hq' t; dsimp [G, ikWaveField4]; unfold ikW4 boxProdR4
    have hRl := fun a b c d => contDiffOn_riemannLow4 hU_loc hg_loc.smooth hdet_loc a b c d
    have hR_t : ∀ δ : Fin 4 → Fin 4, ∀ q'' ∈ W_loc, ∀ τ : ℝ,
        riemannTensor04 g (spacetimePoint4 τ q'') δ =
          riemannTensor04 g (spacetimePoint4 0 q'') δ :=
      fun δ q'' hq'' τ => hriem_time q'' (hW_loc_amb hq'') τ (δ 0) (δ 1) (δ 2) (δ 3)
    have hLR_t := lieDeriv04_time_indep hW_loc (fun μ => (hZ_cd μ).of_le (by simp)) hZ_time
      (V := riemannTensor04 g) (fun δ => (hRl (δ 0) (δ 1) (δ 2) (δ 3)).of_le (by simp)) hR_t
      ![i.1, i.2.1, i.2.2.1, i.2.2.2] q' hq' t
    refine congr_arg₂ (· - ·) hLR_t
      (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_)
    have hgi_eq : (g (spacetimePoint4 t q'))⁻¹ σ τ = (g (spacetimePoint4 0 q'))⁻¹ σ τ :=
      congr_fun (congr_fun (hginv_time q' (hW_loc_amb hq') t) σ) τ
    refine congr_arg₂ (· * ·) hgi_eq ?_
    simp_rw [hB_time _ q' hq' t, hriem_time q' (hW_loc_amb hq') t]
  have hbase_time : ∀ b : ikBaseTransIdx4, ∀ q' ∈ W_loc, ∀ t : ℝ,
      ikBaseTransField4 g L Z_ext ω_skew b (spacetimePoint4 t q') =
        ikBaseTransField4 g L Z_ext ω_skew b (spacetimePoint4 0 q') := by
    intro b; rcases b with ⟨u, v⟩ | ⟨⟨u, v⟩ | ⟨u, v, w⟩⟩
    · exact hB_time ![u, v]
    · exact hBdot_time ![u, v]
    · exact hP_time ![u, v, w]
  have hH_time : ∀ j : ikTransIdx4, ∀ q' ∈ W_loc, ∀ t : ℝ,
      H j (spacetimePoint4 t q') = H j (spacetimePoint4 0 q') := by
    intro ⟨b, o⟩ q' hq' t; cases o with
    | none => exact hbase_time b q' hq' t
    | some μ =>
      exact time_indep_pderiv4 hW_loc ((hbase_cd b).of_le (by simp)) (hbase_time b) μ q' hq' t
  -- Vanishing of `(G, H)` on the open sublevel region `U_sub = {x ∈ U_loc | f x < f(0, q₀)}`
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  have hU_Vf : IsOpen (stationaryCylinder4 V_f) := isOpen_stationaryCylinder4 hV_f
  have hf_time : ∀ q ∈ V_f, ∀ t : ℝ, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q) :=
    fun q hq t => scalar_spacetimePoint4_eq_of_stationary hV_f (hf_cd.of_le (by simp)) hf_stat hq t
  let U_sub : Set Vec4 := {x ∈ U_loc | f x < f p₀}
  have hU_sub_open : IsOpen U_sub := by
    have hf_cont_loc : ContinuousOn f U_loc :=
      hf_cd.continuousOn.mono (stationaryCylinder4_mono hW_loc_sub)
    exact hf_cont_loc.isOpen_inter_preimage hU_loc isOpen_Iio
  have hU_sub_in_neg : U_sub ⊆ stationaryCylinder4 W_neg := by
    intro y ⟨hy_loc, hfy⟩
    let q_y : Vec3 := fun i : Fin 3 => y i.succ
    have hy_pt : spacetimePoint4 (y 0) q_y = y := by
      ext m; refine Fin.cases ?_ ?_ m <;> simp [spacetimePoint4, q_y]
    have hqy_Vf : q_y ∈ V_f := hW_loc_sub hy_loc
    have hf0 : f (spacetimePoint4 0 q_y) < f p₀ := by
      have ht := hf_time q_y hqy_Vf (y 0)
      rw [hy_pt] at ht; linarith
    exact hsub_neg q_y hqy_Vf hf0
  have hπ_zero_sub : ∀ y ∈ U_sub, ∀ a b : Fin 4, lieDerivMetric4 Z_ext g y a b = 0 := by
    intro y hy a b
    unfold lieDerivMetric4
    have hevZ : ∀ ρ : Fin 4, (fun z => Z_ext z ρ) =ᶠ[nhds y] (fun z => Z_neg z ρ) := by
      intro ρ
      filter_upwards [hU_sub_open.mem_nhds hy] with z hz
      exact congr_fun (hZ_agree z hz.1 hz.2) ρ
    have hz_eq := hZ_agree y hy.1 hy.2
    simp_rw [pderiv4_eq_of_eventuallyEq (hevZ _) _, hz_eq]
    exact hZ_kill.killing y (hU_sub_in_neg hy) a b
  have hZ_ext_kill_sub : IsKillingField4 Z_ext g U_sub :=
    ⟨fun μ => (hZ_cd μ).mono (fun _ h => h.1), hπ_zero_sub⟩
  have hg_sub : IsSmoothLorentzianMetric4 g U_sub :=
    ⟨hU_sub_open, fun μ ν => (hg_loc.smooth μ ν).mono (fun _ h => h.1),
     fun y hy => hg_loc.lorentzian y hy.1⟩
  have hB_zero_sub : ∀ y ∈ U_sub, ∀ γ : Fin 2 → Fin 4, ikB4 g Z_ext ω_skew y γ = 0 := by
    intro y hy γ; unfold ikB4
    rw [hπ_zero_sub y hy (γ 0) (γ 1), hω_agree y hy.1 hy.2 (γ 0) (γ 1)]; ring
  have hG_zero_sub : ∀ y ∈ U_sub, ∀ i : ikWaveIdx4, G i y = 0 := by
    intro y hy i; dsimp [G, ikWaveField4]; unfold ikW4 boxProdR4
    have hLR0 := lieDeriv04_riemannLow4_eq_zero_of_killing hg_sub hZ_ext_kill_sub hy
      i.1 i.2.1 i.2.2.1 i.2.2.2
    rw [hLR0]
    simp_rw [hB_zero_sub y hy, zero_mul, add_zero, mul_zero, Finset.sum_const_zero, sub_self]
  have hbase_zero_sub : ∀ y ∈ U_sub, ∀ b : ikBaseTransIdx4,
      ikBaseTransField4 g L Z_ext ω_skew b y = 0 := by
    intro y hy b
    have hDB0 : ∀ u p q : Fin 4,
        covDeriv04 g 2 (ikB4 g Z_ext ω_skew) y (Fin.cons u ![p, q]) = 0 := by
      intro u p q; rw [covDeriv04_cons]
      have hev : (fun z => ikB4 g Z_ext ω_skew z ![p, q]) =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [hU_sub_open.mem_nhds hy] with z hz
        exact hB_zero_sub z hz ![p, q]
      rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_const]
      simp_rw [hB_zero_sub y hy, mul_zero, Finset.sum_const_zero, sub_self]
    have hDπ0 : ∀ u p q : Fin 4,
        covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons u ![p, q]) = 0 := by
      intro u p q; rw [covDeriv04_cons]
      have hev : (fun z => ikPi4 g Z_ext z ![p, q]) =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [hU_sub_open.mem_nhds hy] with z hz
        exact hπ_zero_sub z hz p q
      rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_const]
      simp_rw [ikPi4, hπ_zero_sub y hy, mul_zero, Finset.sum_const_zero, sub_self]
    have hDω0 : ∀ u p q : Fin 4,
        covDeriv04 g 2 (fun z i => ω_skew z (i 0) (i 1)) y (Fin.cons u ![p, q]) = 0 := by
      intro u p q; rw [covDeriv04_cons]
      have hfn : (fun z => ω_skew z (![p, q] 0) (![p, q] 1)) = (fun z => ω_skew z p q) := rfl
      have hev : (fun z => ω_skew z p q) =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [hU_sub_open.mem_nhds hy] with z hz
        exact hω_agree z hz.1 hz.2 p q
      rw [hfn, pderiv4_eq_of_eventuallyEq hev u, pderiv4_const, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun τ _ => by
        rw [hω_agree y hy.1 hy.2, mul_zero]
    rcases b with ⟨u, v⟩ | ⟨⟨u, v⟩ | ⟨u, v, w⟩⟩
    · exact hB_zero_sub y hy ![u, v]
    · dsimp [ikBaseTransField4]; unfold ikBdot4
      simp_rw [hDB0, mul_zero, Finset.sum_const_zero]
    · dsimp [ikBaseTransField4]; unfold ikP4
      simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
      rw [hDπ0, hDπ0, hDω0]; ring
  have hH_zero_sub : ∀ y ∈ U_sub, ∀ j : ikTransIdx4, H j y = 0 := by
    intro y hy ⟨b, o⟩; cases o with
    | none => exact hbase_zero_sub y hy b
    | some μ =>
      dsimp [H, ikTransField4]
      have hev : ikBaseTransField4 g L Z_ext ω_skew b =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [hU_sub_open.mem_nhds hy] with z hz
        exact hbase_zero_sub z hz b
      rw [pderiv4_eq_of_eventuallyEq hev μ, pderiv4_const]
  -- Recovery of `ℒ_{Z_ext} g = 0` from `H = 0`
  have hkill_of_H : ∀ x ∈ U_loc, (∀ j : ikTransIdx4, H j x = 0) →
      ∀ a b : Fin 4, lieDerivMetric4 Z_ext g x a b = 0 := by
    intro x hx hH0 a b
    have h1 : ikB4 g Z_ext ω_skew x ![a, b] = 0 := hH0 (Sum.inl (a, b), none)
    have h2 : ikB4 g Z_ext ω_skew x ![b, a] = 0 := hH0 (Sum.inl (b, a), none)
    rw [(ikPi4_and_omega_from_ikB4 hg_loc hω_skew hx a b).1, h1, h2, add_zero]
  -- `IsSmoothLinCombOn U_loc (ikFullJetField4 ...)` for all `□_g (G i)` and `dirDeriv4 (H j) · (L ·)`
  have hwave_lin : ∀ i : ikWaveIdx4,
      IsSmoothLinCombOn U_loc (ikFullJetField4 g L Z_ext ω_skew)
        (fun x => waveOp4 g (G i) x) :=
    fun i => ik_lemma_2_8_wave_W hg_vac_loc L Z_ext hZ_cd hω_cd hω_skew ![i.1, i.2.1, i.2.2.1, i.2.2.2]
  have htrans0_lin : ∀ b : ikBaseTransIdx4,
      IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => dirDeriv4 (ikBaseTransField4 g L Z_ext ω_skew b) x (L x)) :=
    ik_lemma_2_7_transport hW_amb hV_f hW_loc hV_f_sub hW_loc_sub
      hg hT_kill hf_cd hf_stat hsub_neg hZ_kill hL_cd hZ_cd hω_cd hL_time hZ_time hω_time
      hL_geod hZ_agree hω_agree hω_skew hZ_jacobi hω_transport htransport_zero
  have htrans_lin : ∀ j : ikTransIdx4,
      IsSmoothLinCombOn U_loc (ikFullJetField4 g L Z_ext ω_skew)
        (fun x => dirDeriv4 (H j) x (L x)) := by
    intro ⟨b, o⟩; cases o with
    | none => exact mem_ikFullJet_of_mem_ikZeroJet (htrans0_lin b)
    | some γ =>
      dsimp only [H, ikTransField4]
      have hjet1 := IsSmoothLinCombOn.pderiv4_jet hU_loc hzeroJet_diff (htrans0_lin b) γ
      have hjet1_full : IsSmoothLinCombOn U_loc (ikFullJetField4 g L Z_ext ω_skew)
          (pderiv4 γ (fun y => dirDeriv4 (ikBaseTransField4 g L Z_ext ω_skew b) y (L y))) := by
        refine IsSmoothLinCombOn.map_basis (fun p => ?_) hjet1
        rcases p with ⟨m, om⟩
        cases m with
        | inl i =>
          cases om with
          | none => exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z_ext ω_skew) (Sum.inl (i, none))
          | some μ => exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z_ext ω_skew) (Sum.inl (i, some μ))
        | inr b' =>
          cases om with
          | none => exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z_ext ω_skew) (Sum.inr (b', none))
          | some μ => exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z_ext ω_skew) (Sum.inr (b', some μ))
      have hcomm_term : IsSmoothLinCombOn U_loc (ikFullJetField4 g L Z_ext ω_skew)
          (fun x => ∑ ρ : Fin 4,
            pderiv4 γ (fun y => L y ρ) x * pderiv4 ρ (ikBaseTransField4 g L Z_ext ω_skew b) x) :=
        IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
          (IsSmoothLinCombOn.basis (ikFullJetField4 g L Z_ext ω_skew)
            (Sum.inr (b, some ρ))).smul_smooth (contDiffOn_pderiv4_top γ hU_loc (hL_cd ρ))
      refine (hjet1_full.sub hcomm_term).congr fun x hx => ?_
      exact dirDeriv4_pderiv4_comm_vecField hU_loc hL_cd ((hbase_cd b).of_le (by simp)) hx γ
  -- Identify `∑ m : ikFullJetIdx4, |ikFullJetField4 m x|` with `∑ |G| + ∑ |∂G| + ∑ |H|`
  have hjet_norm_eq : ∀ x : Vec4,
      (∑ m : ikFullJetIdx4, |ikFullJetField4 g L Z_ext ω_skew m x|) =
        (∑ l : ikWaveIdx4, |G l x|) +
        (∑ l : ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
        (∑ m : ikTransIdx4, |H m x|) := by
    intro x
    have h1 : (∑ p : ikWaveIdx4 × Option (Fin 4),
        |ikFullJetField4 g L Z_ext ω_skew (Sum.inl p) x|) =
        (∑ l : ikWaveIdx4, |G l x|) +
        (∑ l : ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) := by
      rw [Fintype.sum_prod_type]
      have hopt : ∀ l : ikWaveIdx4,
          (∑ o : Option (Fin 4), |ikFullJetField4 g L Z_ext ω_skew (Sum.inl (l, o)) x|) =
            |G l x| + ∑ μ : Fin 4, |pderiv4 μ (G l) x| :=
        fun l => Fintype.sum_option _
      simp_rw [hopt, Finset.sum_add_distrib]
    have h2 : (∑ p : ikTransIdx4,
        |ikFullJetField4 g L Z_ext ω_skew (Sum.inr p) x|) =
        ∑ m : ikTransIdx4, |H m x| :=
      Finset.sum_congr rfl fun _ _ => rfl
    exact (Fintype.sum_sum_type _).trans (congr_arg₂ (· + ·) h1 h2)
  -- Package all assertions including the uniform compact-subset `(2.25)` differential inequality
  refine ⟨W_loc, L, Z_ext, G, H, hW_loc, hq₀_loc, hW_loc_sub,
    hL_cd, hZ_cd, hL_time, hZ_time, hLf_pos, hZ_agree,
    hG_cd, hH_cd, hG_time, hH_time,
    fun x hx hfx => ⟨hG_zero_sub x ⟨hx, hfx⟩, hH_zero_sub x ⟨hx, hfx⟩⟩,
    hkill_of_H, ?_⟩
  intro K hK hKU
  have hC_G : ∀ i : ikWaveIdx4, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, |waveOp4 g (G i) x| ≤
        C * ∑ m : ikFullJetIdx4, |ikFullJetField4 g L Z_ext ω_skew m x| :=
    fun i => (hwave_lin i).abs_le_on_compact hK hKU
  have hC_H : ∀ j : ikTransIdx4, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, |dirDeriv4 (H j) x (L x)| ≤
        C * ∑ m : ikFullJetIdx4, |ikFullJetField4 g L Z_ext ω_skew m x| :=
    fun j => (htrans_lin j).abs_le_on_compact hK hKU
  choose CG hCG_nn hCG_le using hC_G
  choose CH hCH_nn hCH_le using hC_H
  let M_G : ℝ := ∑ i : ikWaveIdx4, CG i
  let M_H : ℝ := ∑ b : ikBaseTransIdx4, ∑ o : Option (Fin 4), CH (b, o)
  have hMG_nn : 0 ≤ M_G := Finset.sum_nonneg fun i _ => hCG_nn i
  have hMH_nn : 0 ≤ M_H := Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun o _ => hCH_nn (b, o)
  have hJ_nn : ∀ x : Vec4, 0 ≤ ∑ m : ikFullJetIdx4, |ikFullJetField4 g L Z_ext ω_skew m x| :=
    fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M_G + M_H, add_nonneg hMG_nn hMH_nn, ?_, ?_⟩
  · intro x hx i
    rw [← hjet_norm_eq x]
    have h1 : CG i ≤ M_G :=
      Finset.single_le_sum (fun l _ => hCG_nn l) (Finset.mem_univ i)
    have hi_le : CG i ≤ M_G + M_H := le_add_of_le_of_nonneg h1 hMH_nn
    exact (hCG_le i x hx).trans (mul_le_mul_of_nonneg_right hi_le (hJ_nn x))
  · intro x hx j
    rw [← hjet_norm_eq x]
    have ho : CH (j.1, j.2) ≤ ∑ o : Option (Fin 4), CH (j.1, o) :=
      Finset.single_le_sum (fun o _ => hCH_nn (j.1, o)) (Finset.mem_univ j.2)
    have hb : (∑ o : Option (Fin 4), CH (j.1, o)) ≤ M_H :=
      Finset.single_le_sum
        (fun b _ => Finset.sum_nonneg fun o _ => hCH_nn (b, o))
        (Finset.mem_univ j.1)
    have hj_le : CH j ≤ M_G + M_H := le_add_of_nonneg_of_le hMG_nn (ho.trans hb)
    exact (hCH_le j x hx).trans (mul_le_mul_of_nonneg_right hj_le (hJ_nn x))

end TruthMines.DegenerateErgoregionKillingExtension
