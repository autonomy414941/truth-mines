module

public import TruthMines.Results.StationaryNullConfinement.Family
public import TruthMines.Results.ErgoregionNullLifetime.Transport

/-! Stationarity preserves the full scalar objective, including its clock term.
There is no quotient by the Killing action. -/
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
  {T N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}

variable {G : LorentzianMetric 𝓘(ℝ,E) M} {τ : M → ℝ} {Φ : ℝ → M ≃ₜ M}
  (split : Stationary G T τ Φ)
local notation "g₀" => G.toPseudoRiemannianMetric
variable (met : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (leaf : NullLeaf G.toPseudoRiemannianMetric D hs T N S)
  (inv : ∀ r, MapsTo (Φ r) S S)
  (pos : ∀ x ∈ S, 0 < G.form x (T x) (T x))
  (planes : TangentPlanes G.toPseudoRiemannianMetric D hs N S Φ)

open MGHD
variable {z : TangentBundle 𝓘(ℝ,E) M} {K : Set M}

include split in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem shift_clock (r : ℝ) (p : M) (v : TangentSpace I₀ p) :
    mvfderiv I₀ τ (Φ r p) (mfderiv I₀ I₀ (Φ r) p v) = mvfderiv I₀ τ p v := by
  have sm : MDifferentiableAt I₀ I₀ (Φ r) p :=
    ((split.2.2.1 r).1.contMDiffAt (univ_mem (α := M))).mdifferentiableAt (by simp)
  have cc : MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (fun _ => r) p := mdifferentiableAt_const
  have a : (mfderiv I₀ 𝓘(ℝ,ℝ) (τ ∘ Φ r) p v : ℝ) =
      mvfderiv I₀ τ (Φ r p) (mfderiv I₀ I₀ (Φ r) p v) :=
    mfderiv_comp_apply _ ((split.1 _).mdifferentiableAt (by simp)) sm v
  rw [← a,show τ ∘ Φ r = τ + (fun _ => r) from funext (split.2.2.2.1 r)]
  have d := mfderiv_add ((split.1 p).mdifferentiableAt (by simp)) cc
  rw [mfderiv_const,add_zero] at d
  exact DFunLike.congr_fun d v

include split met ht hT in
omit [T2Space M] in
theorem shift_action (r : ℝ) (p : M) (v : TangentSpace I₀ p) :
    mfderiv I₀ I₀ (Φ r) p (D T p v) = D T (Φ r p) (mfderiv I₀ I₀ (Φ r) p v) := by
  let e := (Φ r).toOpenPartialHomeomorph
  have h : pushField e T = T := by
    funext q
    obtain ⟨y,rfl⟩ := (Φ r).surjective q
    change pushField e T (e y) = T (e y)
    rw [pushField_apply_source T (mem_univ _)]
    exact split.push r y
  have tr := localIsometry_preserves_connection (split.2.2.1 r) D D met ht met ht
    (mem_univ p) T ((hT p).mdifferentiableAt (by simp)) v
  change mfderiv I₀ I₀ (Φ r) p (D T p v) =
    D (pushField e T) (Φ r p) (mfderiv I₀ I₀ (Φ r) p v) at tr
  rw [h] at tr
  exact tr

include split met ht hT in
omit [T2Space M] in
private theorem shift_drift (r : ℝ) (z : TM) :
    drift g₀ D T τ (tangentMap I₀ I₀ (Φ r) z) = drift g₀ D T τ z := by
  let L := mfderiv I₀ I₀ (Φ r) z.1
  have iso (u v : TangentSpace I₀ z.1) : G.form (Φ r z.1) (L u) (L v) = G.form z.1 u v :=
    (split.2.2.1 r).2.2 _ (mem_univ _) _ _
  have term : logRate g₀ D T (tangentMap I₀ I₀ (Φ r) z) = logRate g₀ D T z := by
    change -G.form (Φ r z.1) (along D T T (Φ r z.1)) (L z.2) /
      G.form (Φ r z.1) (T (Φ r z.1)) (T (Φ r z.1)) = _
    rw [← split.push_acceleration met ht hT r z.1,split.norm r z.1,
      show G.form (Φ r z.1) _ _ = _ from iso (along D T T z.1) z.2]
    rfl
  have add : pivot D T τ (tangentMap I₀ I₀ (Φ r) z) = pivot D T τ z := by
    change mvfderiv I₀ τ (Φ r z.1) (D T (Φ r z.1) (mfderiv I₀ I₀ (Φ r) z.1 z.2)) = _
    rw [← shift_action split met ht hT,shift_clock split]
    rfl
  rw [drift,term,add,drift]

include split met ht hT leaf planes inv pos in
theorem cut_reset (sub : {p ∈ S | τ p = 0} ⊆ K) (sc : Screen g₀ T N S z)
    (hz : clock τ z = 0) :
    ∃ v ∈ launches g₀ D hs T τ Φ K,
      normT g₀ T v.1 = normT g₀ T z.1 ∧ drift g₀ D T τ v = drift g₀ D T τ z := by
  let r := -τ z.1
  let L := mfderiv I₀ I₀ (Φ r) z.1
  let v := tangentMap I₀ I₀ (Φ r) z
  have iso (a b : TangentSpace I₀ z.1) : G.form (Φ r z.1) (L a) (L b) = G.form z.1 a b :=
    (split.2.2.1 r).2.2 _ (mem_univ _) _ _
  have scr : Screen g₀ T N S v := by
    refine ⟨inv r sc.1,(planes _ sc.1 _ sc.2.1).2 r,?_,(iso z.2 z.2).trans sc.2.2.2⟩
    change G.form (Φ r z.1) (T (Φ r z.1)) (L z.2) = 0
    rw [← split.push r z.1]
    exact (iso _ _).trans sc.2.2.1
  have zero : τ (Φ r z.1) = 0 := (split.2.2.2.1 r z.1).trans (add_neg_cancel _)
  exact ⟨v,⟨⟨N,S,leaf,planes,inv,sub,pos,scr⟩,zero,(shift_clock split r _ _).trans hz⟩,
    split.norm r z.1,shift_drift split met ht hT r z⟩

/-! The smooth generator gives joint continuity of the given translations.
It suffices to confine the actual zero-time cut to a compact set. -/

open ManifoldFlow

include split hT in
private theorem shift_continuous :
    Continuous (fun p => Φ (-τ p) p) := by
  let F := fundamental_theorem_on_flows hT
  obtain ⟨st,_,_,_,init,_,sm,vel⟩ := split
  have curves (p : M) : IsMIntegralCurveOn (fun t => Φ t p) T univ := by
    intro t _
    have diff := ((sm p t).mdifferentiableAt (by simp)).hasMFDerivAt
    have d : mfderiv 𝓘(ℝ,ℝ) I₀ (fun s => Φ s p) t =
        (1 : ℝ →L[ℝ] ℝ).smulRight (T (Φ t p)) := by
      apply ContinuousLinearMap.ext
      intro (r : ℝ)
      calc
        _ = r • mfderiv 𝓘(ℝ,ℝ) I₀ (fun s => Φ s p) t (1 : ℝ) := by
          rw [← map_smul]
          simp
        _ = _ := by
          change r • curveVelocity (I := I₀) (fun s => Φ s p) t = r • T (Φ t p)
          rw [vel]
    rw [d] at diff
    exact diff.hasMFDerivWithinAt
  have all (p : M) := F.maximal isOpen_univ ordConnected_univ
    (mem_univ 0) (init p) (curves p)
  have c : Continuous (fun p => (-τ p,p)) := st.continuous.neg.prodMk continuous_id
  have f := F.smooth.continuousOn.comp_continuous c
    (fun p => (all p).1 (mem_univ (-τ p)))
  exact f.congr (fun p => (all p).2 (mem_univ _))

include split hT inv in
theorem compact_cut {K : Set M} (compact : IsCompact K)
    (sub : {p ∈ S | τ p = 0} ⊆ K) : IsCompact {p ∈ closure S | τ p = 0} := by
  have h : MapsTo (fun x => Φ (-τ x) x) S K := by
    intro x hx
    exact sub ⟨inv _ hx,(split.2.2.2.1 _ x).trans (add_neg_cancel _)⟩
  refine compact.of_isClosed_subset
    (isClosed_closure.inter (isClosed_eq split.1.continuous continuous_const)) ?_
  rintro x ⟨hx,z⟩
  have q : Φ (-τ x) x ∈ closure K := h.closure (shift_continuous split hT) hx
  rwa [compact.isClosed.closure_eq,z,neg_zero,split.2.2.2.2.1] at q

end TruthMines.Results.StationaryNullConfinement
