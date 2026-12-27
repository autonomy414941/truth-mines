module

public import TruthMines.Results.StationaryNullConfinement.Reset
public import TruthMines.Results.StationaryNullConfinement.CriticalFrame

/-! Horizontal adjustment changes the clock term by an explicit boost.
At any closure zero this error vanishes along the entire sequence. -/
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
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}

variable {G : LorentzianMetric 𝓘(ℝ,E) M} {τ : M → ℝ} {Φ : ℝ → M ≃ₜ M}
  (split : Stationary G T τ Φ)
local notation "g₀" => G.toPseudoRiemannianMetric
variable (met : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ)
  (leaf : NullLeaf G.toPseudoRiemannianMetric D hs T N S)

variable {z : TangentBundle 𝓘(ℝ,E) M} {K : Set M} {u : ℕ → TangentBundle 𝓘(ℝ,E) M}

include met hT leaf in
private theorem adjusted_drift (sc : Screen g₀ T N S z) :
    drift g₀ D T τ (horizontal N τ z) =
      logRate g₀ D T z + 2 * (pivot D T τ z -
        clock τ z * mvfderiv I₀ τ z.1 (D T z.1 (normal N τ z.1))) := by
  have inc := incident_original N sc.1
  have orth : G.form z.1 (along D T T z.1) (normal N τ z.1) = 0 := by
    unfold normal
    rw [map_smul,show G.form z.1 (along D T T z.1) (N z.1) = 0 from
      inc.derivative met hT leaf _ (inc.orth hT leaf),smul_zero]
  have keep : logRate g₀ D T (horizontal N τ z) = logRate g₀ D T z := by
    change -G.form z.1 (along D T T z.1) (z.2 - clock τ z • normal N τ z.1) /
      normT g₀ T z.1 = _
    rw [map_sub,map_smul,orth,smul_zero,sub_zero]
    rfl
  rw [drift,keep]
  change _ + 2 * mvfderiv I₀ τ z.1 (D T z.1 (z.2 - clock τ z • normal N τ z.1)) = _
  rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul]
  rfl

include split met ht hT in
private theorem return_data (h : Confined g₀ D hs T τ Φ K z) :
    ∃ k : TangentSpace I₀ z.1,
      (mvfderiv I₀ τ z.1 k = 1 ∧ G.form z.1 k k = 0 ∧ G.form z.1 (T z.1) k = 0) ∧
      ∃ v ∈ launches g₀ D hs T τ Φ K, normT g₀ T v.1 = normT g₀ T z.1 ∧
        drift g₀ D T τ v =
          logRate g₀ D T z + 2 * (pivot D T τ z - clock τ z * mvfderiv I₀ τ z.1 (D T z.1 k)) := by
  obtain ⟨N,S,l,pl,iv,sub,ps,sc⟩ := h
  obtain ⟨scr,hz⟩ := adjust split l sc
  obtain ⟨v,hv,xv,dr⟩ := cut_reset split met ht hT l iv ps pl sub scr hz
  exact ⟨normal N τ z.1,normal_spec split l sc.1,v,hv,xv,
    dr.trans (adjusted_drift met hT l sc)⟩

include split met ht hT hk in
theorem return_limit (h : ∀ n, Confined g₀ D hs T τ Φ K (u n))
    (tu : Tendsto u atTop (𝓝 z)) (zero : normT g₀ T z.1 = 0)
    {r : ℝ} (rate : Tendsto (fun i => logRate g₀ D T (u i)) atTop (𝓝 r)) :
    ∃ v : ℕ → TM, (∀ i, v i ∈ launches g₀ D hs T τ Φ K) ∧
      Tendsto (fun i => normT g₀ T (v i).1) atTop (𝓝 0) ∧
      Tendsto (fun i => drift g₀ D T τ (v i)) atTop (𝓝 (r + 2*pivot D T τ z)) := by
  choose k spec v mem len dd using fun n => return_data split met ht hT (h n)
  have base : Tendsto (fun i => (u i).1) atTop (𝓝 z.1) :=
    (continuous_proj E _).continuousAt.tendsto.comp tu
  have ck := normal_limit split hT base zero spec
  have vanish : Tendsto (fun n => mvfderiv I₀ τ (u n).1 (D T (u n).1 (k n)))
      atTop (𝓝 0) := by
    have q := ((clock_continuous split).comp
      (action_smooth (hs := hs) hT).continuous).continuousAt.tendsto.comp ck
    change Tendsto _ atTop (𝓝 (mvfderiv I₀ τ z.1 (D T z.1 (T z.1)))) at q
    rw [limit_critical split met ht hT hk h tu zero,map_zero] at q
    exact q
  have d := (pivot_continuous split (hs := hs) hT).continuousAt.tendsto.comp tu
  have a := (clock_continuous split).continuousAt.tendsto.comp tu
  refine ⟨v,mem,?_,?_⟩
  · have x := (normT_continuous hT g₀).continuousAt.tendsto.comp base
    rw [zero] at x
    exact x.congr (fun i => (len i).symm)
  · have t := rate.add ((d.sub (a.mul vanish)).const_mul 2)
    simp only [mul_zero,sub_zero] at t
    exact t.congr (fun i => (dd i).symm)

end TruthMines.Results.StationaryNullConfinement
