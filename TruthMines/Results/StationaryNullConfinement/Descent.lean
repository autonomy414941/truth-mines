module

public import TruthMines.Results.StationaryNullConfinement.ReturnLimit

/-! A common short advance preserves contact with X = 0. Quantitative
growth and slope bounds are used on actual arcs only. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
namespace TruthMines.Results.StationaryNullConfinement

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ : ℝ}
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {τ : M → ℝ} {Φ : ℝ → M ≃ₜ M}
  (split : Stationary G T τ Φ)
local notation "g₀" => G.toPseudoRiemannianMetric
variable (met : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ)
  (dim : Module.finrank ℝ E = 4)
  (ein : ∀ x, ricciTensor D hs ht x = Λ • G.form x)

variable {z : TangentBundle 𝓘(ℝ,E) M} {K : Set M} {u : ℕ → TangentBundle 𝓘(ℝ,E) M}

include met ht hT hk in
theorem step_sequence {r b C t : ℝ} (h : ∀ n, Confined g₀ D hs T τ Φ K (u n))
    (tu : Tendsto u atTop (𝓝 z)) (zero : normT g₀ T z.1 = 0)
    (tr : Tendsto (fun n => logRate g₀ D T (u n)) atTop (𝓝 r))
    (bounds : ∀ᶠ n in atTop, Icc 0 b ⊆ geodesicTimeDomain D hs (u n) ∧
      Window (fun s => normT g₀ T (orbit D hs (u n) s).1)
        (fun s => logRate g₀ D T (orbit D hs (u n) s)) b C)
    (seg : t ∈ Icc 0 b) (dt : t ∈ geodesicTimeDomain D hs z) :
    let q := orbit D hs z t
    normT g₀ T q.1 = 0 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ n, Confined g₀ D hs T τ Φ K (orbit D hs (u (φ n)) t)) ∧
        (∀ n, logRate g₀ D T (orbit D hs (u (φ n)) t) - logRate g₀ D T (u (φ n)) ≤ C*t) ∧
        Tendsto (fun n => orbit D hs (u (φ n)) t) atTop (𝓝 q) := by
  let v := fun n => orbit D hs (u n) t
  have tv : Tendsto v atTop (𝓝 (orbit D hs z t)) := orbit_near tu dt
  have cx := (normT_continuous hT g₀).comp (continuous_proj E (TangentSpace I₀ : M → Type _))
  have ini : Tendsto (fun n => normT g₀ T (u n).1) atTop (𝓝 0) := by
    rw [← zero]
    exact cx.continuousAt.tendsto.comp tu
  let R := r+1
  let E₁ := Real.exp (2*(R+|C| * t)*t)
  have hi : Tendsto (fun n => E₁ * normT g₀ T (u n).1) atTop (𝓝 0) :=
    (mul_zero E₁) ▸ ini.const_mul E₁
  have lim : Tendsto (fun n => normT g₀ T (v n).1) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
    · filter_upwards [bounds] with n hn
      exact (along_leaf met ht hT hk (h n) (hn.1 seg)).positive.le
    · filter_upwards [bounds,tr.eventually_lt_const (show r < R by unfold R; linarith)] with n hn hr
      have upper : logRate g₀ D T (orbit D hs (u n) 0) ≤ R := by
        rw [orbit_zero]
        exact hr.le
      simpa only [orbit_zero] using hn.2.growth seg upper
  obtain ⟨φ,m,ok⟩ := extraction_of_frequently_atTop bounds.frequently
  refine ⟨normT_at hT tv lim,φ,m,fun n => along_leaf met ht hT hk (h _)
    ((ok n).1 seg),?_,tv.comp m.tendsto_atTop⟩
  intro n
  simpa only [orbit_zero] using (ok n).2.diff seg

include split met ht hT hk dim ein in
theorem endpoint_rate {r C t : ℝ} (tr : Tendsto (fun n => logRate g₀ D T (u n)) atTop (𝓝 r))
    (zero : normT g₀ T (orbit D hs z t).1 = 0)
    (h : ∀ n, Confined g₀ D hs T τ Φ K (orbit D hs (u n) t))
    (upper : ∀ n, logRate g₀ D T (orbit D hs (u n) t) - logRate g₀ D T (u n) ≤ C*t)
    (lim : Tendsto (fun n => orbit D hs (u n) t) atTop (𝓝 (orbit D hs z t))) :
    ∃ s : ℝ, s ≤ r + C*t ∧
      Cluster (launches g₀ D hs T τ Φ K) (fun v => normT g₀ T v.1) (drift g₀ D T τ)
        (s + 2*pivot D T τ (orbit D hs z t)) := by
  obtain ⟨s,ψ,m,ts⟩ := rate_cluster split met ht hT hk dim ein h lim zero
  have bd : s - r ≤ C*t :=
    le_of_tendsto (ts.sub (tr.comp m.tendsto_atTop)) (Eventually.of_forall fun n => upper _)
  exact ⟨s,by linarith only [bd],return_limit split met ht hT hk
    (fun n => h (ψ n)) (lim.comp m.tendsto_atTop) zero ts⟩

/-! The two Riccati slopes yield strict descent on the boundary of the
scalar image. This is incompatible with a minimum there, even for a family. -/

include split met ht hT hk dim ein in
theorem descend (hΛ : 0 < Λ) {r : ℝ}
    (h : ∀ n, Confined g₀ D hs T τ Φ K (u n))
    (tu : Tendsto u atTop (𝓝 z)) (zero : normT g₀ T z.1 = 0)
    (tr : Tendsto (fun n => logRate g₀ D T (u n)) atTop (𝓝 r)) :
    ∃ s < r + 2*pivot D T τ z, Cluster (launches g₀ D hs T τ Φ K)
      (fun v => normT g₀ T v.1) (drift g₀ D T τ) s := by
  let P := polar D hs ht T τ z
  let δ := Λ/4
  have pd : 0 < δ := by unfold δ; positivity
  let C := -(Λ - 2*(P + δ))
  have low : C < 2*P := by unfold C δ; linarith
  have ev := (tidal_limit split met ht hT hk dim ein h tu zero).2
  have line := limit_action split met ht hT hk dim ein h tu zero
  have dec := limiting_slope split met ht hT hk ev line zero low
  obtain ⟨b,hb,good⟩ := window_near split met ht hT hk dim ein K zero pd
  have op := (geodesicTimeDomain_open D hs z).mem_nhds (geodesicTimeDomain_zero D hs z)
  have mid : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < b ∧ t ∈ geodesicTimeDomain D hs z := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb),
      mem_nhdsWithin_of_mem_nhds op] with t ht hb' h
    exact ⟨ht,hb',h⟩
  obtain ⟨t,step,tp,tb,dt⟩ := (dec.and mid).exists
  have bounds := (tu.eventually good).mono fun n hn => hn (h n)
  have seg : t ∈ Icc 0 b := ⟨le_of_lt tp,le_of_lt tb⟩
  obtain ⟨atZero,φ,mono,conf,bd,lim⟩ :=
    step_sequence met ht hT hk h tu zero tr bounds seg dt
  have le := step (limit_action split met ht hT hk dim ein conf lim atZero)
  obtain ⟨s,bound,cls⟩ := endpoint_rate split met ht hT hk dim ein
    (u := u ∘ φ) (t := t) (z := z) (C := C) (tr.comp mono.tendsto_atTop)
    atZero conf bd lim
  exact ⟨_,by linarith only [le,bound],cls⟩

include split met ht hT hk dim ein in
theorem uniform_gap (hΛ : 0 < Λ) (compact : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ launches g₀ D hs T τ Φ K, ε ≤ normT g₀ T v.1 := by
  refine gap_of_descent (f := drift g₀ D T τ) (fun v hv => hv.1.positive) ?_
  intro y mem cx
  obtain ⟨z,φ,m,lim⟩ := cut_subsequence split compact (u := y)
    (fun n => launch_base (mem n)) (fun n => (mem n).2.2) (fun n => (mem n).1.unit)
  have zero : normT g₀ T z.1 = 0 := normT_at hT lim (cx.comp m.tendsto_atTop)
  obtain ⟨r,ψ,m',tr⟩ := rate_cluster split met ht hT hk dim ein
    (u := y ∘ φ) (K := K) (fun n => (mem _).1) lim zero
  have tu := lim.comp m'.tendsto_atTop
  obtain ⟨s,lt,cls⟩ := descend split met ht hT hk dim ein hΛ
    (K := K) (u := (y ∘ φ) ∘ ψ) (fun n => (mem _).1) tu zero tr
  refine ⟨_,s,lt,⟨φ ∘ ψ,m.comp m',?_⟩,cls⟩
  exact tr.add (((pivot_continuous split (hs := hs) hT).continuousAt.tendsto.comp tu).const_mul 2)

end TruthMines.Results.StationaryNullConfinement
