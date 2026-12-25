module

public import TruthMines.Core.Geometry.Lorentzian.MGHD.CausalCompactness
public import TruthMines.Core.Geometry.Lorentzian.MGHD.MaximalCommon
public import TruthMines.Core.Geometry.Lorentzian.MGHD.IsometryRigidity
public import TruthMines.Core.Geometry.Lorentzian.MGHD.CausalConvexity
public import TruthMines.Core.Geometry.Lorentzian.CauchySplitting.TimelikeField
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.CompactEndpointGraph
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.ChronologicalOpen
public import TruthMines.Core.Geometry.Lorentzian.CausalCurveParameter

/-!
# Global hyperbolicity from a compatible cover by `GHDevelopment`s

We prove:
1. Causal/chronological pushforward and pullback along orientation-preserving
   local isometries (`localIsometry_maps_futureCausal`, `pushCurvePiece`,
   `push_causal_of_source_univ`, `push_chronological_of_source_univ`,
   `pullback_causalChain`).
2. `CommonSubdev.mem_chronological_iff`: any common globally hyperbolic
   subdevelopment agrees on `I⁺(A)` and `I⁻(A)`.
3. `gh_of_cauchy_cover`: if a smooth, connected, Hausdorff, second-countable,
   time-oriented Lorentzian manifold with a marked initial slice is covered by
   open isometric time-oriented embeddings of `GHDevelopment`s whose
   chronological futures and pasts of the slice agree on overlaps, then it is
   itself a `GHDevelopment`. Reused by both `GluedManifold` and `ChainLimit`.
-/

@[expose] public section

open Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

noncomputable section
set_option autoImplicit false

universe uI uM uX uS uV

/-! ### Causal transport along open isometric embeddings -/

/-- Forward-image of a future-causal tangent vector under an orientation-preserving
local isometry. -/
theorem localIsometry_maps_futureCausal {E M N : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {H : LorentzianMetric 𝓘(ℝ, E) N}
    {T : TimeOrientation G} {S : TimeOrientation H}
    {e : OpenPartialHomeomorph M N}
    (iso : G.IsLocalIsometry H e) (ori : T.Preserves S e)
    {x : M} (hx : x ∈ e.source) {v : TangentSpace 𝓘(ℝ, E) x}
    (hv : G.FutureCausalAt (T.field x) v) :
    H.FutureCausalAt (S.field (e x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) := by
  refine ⟨(iso.2.2 x hx v v).trans_le hv.1, ?_⟩
  by_cases h0 : v = 0
  · simp [h0]
  · have hstrict : G.form x (T.field x) v < 0 := lt_of_le_of_ne hv.2 fun heq => by
      have hpos := ObserverFrame.positive_perpendicular G (T.timelike x) h0 heq
      linarith [hv.1]
    have hft : S.FutureTimelikeAt (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x (T.field x)) :=
      ⟨(iso.2.2 x hx _ _).trans_lt (T.timelike x), ori x hx⟩
    have hpair : H.form (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x (T.field x))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) < 0 := (iso.2.2 x hx _ _).trans_lt hstrict
    by_contra hnot
    push Not at hnot
    let f := S.field (e x)
    let g := H.form (e x)
    let u := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x (T.field x)
    let w := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v
    have hff : g f f < 0 := S.timelike (e x)
    let α := g f u / g f f
    let β := g f w / g f f
    have hα : 0 < α := div_pos_of_neg_of_neg hft.2 hff
    have hβ : β ≤ 0 := div_nonpos_of_nonneg_of_nonpos hnot.le hff.le
    let uPerp := u - α • f
    let wPerp := w - β • f
    have huPerp_orth : g f uPerp = 0 := by
      simp only [uPerp, map_sub, map_smul, smul_eq_mul, α]; field_simp [hff.ne]; ring
    have hwPerp_orth : g f wPerp = 0 := by
      simp only [wPerp, map_sub, map_smul, smul_eq_mul, β]; field_simp [hff.ne]; ring
    have huPerp_norm : g uPerp uPerp < α ^ 2 * (-g f f) := by
      have hexp : g uPerp uPerp = g u u - 2 * α * g f u + α ^ 2 * g f f := by
        have hsym : g u f = g f u := H.symmetric (e x) u f
        simp only [uPerp, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hsym]; ring
      have hαeq : α * g f f = g f u := div_mul_cancel₀ _ hff.ne
      linarith [hft.1, show g uPerp uPerp = g u u + α ^ 2 * (-g f f) by nlinarith]
    have hwPerp_norm : g wPerp wPerp ≤ β ^ 2 * (-g f f) := by
      have hexp : g wPerp wPerp = g w w - 2 * β * g f w + β ^ 2 * g f f := by
        have hsym : g w f = g f w := H.symmetric (e x) w f
        simp only [wPerp, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hsym]; ring
      have hβeq : β * g f f = g f w := div_mul_cancel₀ _ hff.ne
      linarith [(iso.2.2 x hx v v).trans_le hv.1, show g wPerp wPerp = g w w + β ^ 2 * (-g f f) by nlinarith]
    have hcs : (g uPerp wPerp) ^ 2 ≤ g uPerp uPerp * g wPerp wPerp := by
      by_cases hw0 : wPerp = 0
      · simp [hw0]
      · have hwpos : 0 < g wPerp wPerp := ObserverFrame.positive_perpendicular H hff hw0 hwPerp_orth
        have hdisc : ∀ t : ℝ, 0 ≤ g wPerp wPerp * t ^ 2 + (2 * g uPerp wPerp) * t + g uPerp uPerp := fun t => by
          have horth : g f (uPerp + t • wPerp) = 0 := by simp [map_add, map_smul, huPerp_orth, hwPerp_orth]
          have hnn : 0 ≤ g (uPerp + t • wPerp) (uPerp + t • wPerp) := by
            by_cases hz : uPerp + t • wPerp = 0
            · simp [hz]
            · exact (ObserverFrame.positive_perpendicular H hff hz horth).le
          have hsym : g wPerp uPerp = g uPerp wPerp := H.symmetric (e x) wPerp uPerp
          have hexp : g (uPerp + t • wPerp) (uPerp + t • wPerp) =
              g wPerp wPerp * t ^ 2 + (2 * g uPerp wPerp) * t + g uPerp uPerp := by
            simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym]; ring
          linarith
        have hval := hdisc (-(g uPerp wPerp) / g wPerp wPerp)
        have hmul := mul_nonneg (show 0 ≤ 4 * g wPerp wPerp by positivity) hval
        have heq : 4 * g wPerp wPerp * (g wPerp wPerp * (-(g uPerp wPerp) / g wPerp wPerp) ^ 2 +
            2 * g uPerp wPerp * (-(g uPerp wPerp) / g wPerp wPerp) + g uPerp uPerp) =
            4 * (g uPerp uPerp * g wPerp wPerp - (g uPerp wPerp) ^ 2) := by field_simp [hwpos.ne']; ring
        linarith
    have hu_w_eq : g u w = α * β * g f f + g uPerp wPerp := by
      have hu_eq : u = α • f + uPerp := by simp [uPerp]
      have hw_eq : w = β • f + wPerp := by simp [wPerp]
      conv_lhs => rw [hu_eq, hw_eq]
      have huPerp_f : g uPerp f = 0 := (H.symmetric (e x) uPerp f).trans huPerp_orth
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        hwPerp_orth, huPerp_f]; ring
    have hneg_ff : 0 < -g f f := by linarith
    have hprod_nonneg : 0 ≤ α * β * g f f := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hα.le hβ]
    have hw_nn : 0 ≤ g wPerp wPerp := by
      by_cases hw0 : wPerp = 0
      · simp [hw0]
      · exact (ObserverFrame.positive_perpendicular H hff hw0 hwPerp_orth).le
    have hsq_le : (g uPerp wPerp) ^ 2 ≤ (α * (-β) * (-g f f)) ^ 2 := by
      have h1 := mul_le_mul huPerp_norm.le hwPerp_norm hw_nn (by positivity)
      linarith [show (α ^ 2 * (-g f f)) * (β ^ 2 * (-g f f)) = (α * (-β) * (-g f f)) ^ 2 by ring]
    have habs_le : -g uPerp wPerp ≤ α * (-β) * (-g f f) := by
      have hnn : 0 ≤ α * (-β) * (-g f f) := mul_nonneg (mul_nonneg hα.le (by linarith)) hneg_ff.le
      nlinarith [sq_nonneg (g uPerp wPerp + α * (-β) * (-g f f))]
    linarith [hpair, hu_w_eq]

/-- Forward-image of a future-timelike tangent vector under an orientation-preserving
local isometry. -/
theorem localIsometry_maps_futureTimelike {E M N : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {H : LorentzianMetric 𝓘(ℝ, E) N}
    {T : TimeOrientation G} {S : TimeOrientation H}
    {e : OpenPartialHomeomorph M N}
    (iso : G.IsLocalIsometry H e) (ori : T.Preserves S e)
    {x : M} (hx : x ∈ e.source) {v : TangentSpace 𝓘(ℝ, E) x}
    (hv : T.FutureTimelikeAt x v) :
    S.FutureTimelikeAt (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) := by
  have hnorm : H.form (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) < 0 := (iso.2.2 x hx v v).trans_lt hv.1
  have hfc := localIsometry_maps_futureCausal iso ori hx ⟨hv.1.le, hv.2.le⟩
  refine ⟨hnorm, lt_of_le_of_ne hfc.2 fun heq => ?_⟩
  have hv_ne : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v ≠ 0 := fun hz => by simp [hz] at hnorm
  have hpos := ObserverFrame.positive_perpendicular H (S.timelike (e x)) hv_ne heq
  linarith

/-- Forward-push a smooth curve piece along a local isometry. -/
def pushCurvePiece {E M N : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {H : LorentzianMetric 𝓘(ℝ, E) N}
    {e : OpenPartialHomeomorph M N} (iso : G.IsLocalIsometry H e)
    {x y : M} (c : SmoothCurvePiece 𝓘(ℝ, E) x y)
    (hin : ∀ t ∈ Icc c.start c.finish, c.curve t ∈ e.source) :
    SmoothCurvePiece 𝓘(ℝ, E) (e x) (e y) where
  start := c.start
  finish := c.finish
  ordered := c.ordered
  curve := e ∘ c.curve
  start_eq := congrArg e c.start_eq
  finish_eq := congrArg e c.finish_eq
  smooth := fun t ht =>
    (iso.1.contMDiffAt (e.open_source.mem_nhds (hin t ht))).comp t (c.smooth t ht)

theorem pushCurvePiece_futureCausal {E M N : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {H : LorentzianMetric 𝓘(ℝ, E) N}
    {T : TimeOrientation G} {S : TimeOrientation H}
    {e : OpenPartialHomeomorph M N}
    (iso : G.IsLocalIsometry H e) (ori : T.Preserves S e)
    {x y : M} (c : SmoothCurvePiece 𝓘(ℝ, E) x y)
    (hc : c.IsFutureCausal T)
    (hin : ∀ t ∈ Icc c.start c.finish, c.curve t ∈ e.source) :
    (pushCurvePiece iso c hin).IsFutureCausal S := fun t ht => by
  have hd_e := (iso.1.contMDiffAt (e.open_source.mem_nhds (hin t ht))).mdifferentiableAt (by simp)
  have hd_c := (c.smooth t ht).mdifferentiableAt (by simp)
  have hch := mfderiv_comp_apply t hd_e hd_c ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)
  change H.FutureCausalAt _
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((e : M → N) ∘ c.curve) t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)) ∧ _
  rw [hch]
  refine ⟨localIsometry_maps_futureCausal iso ori (hin t ht) (hc t ht).1, fun hz => ?_⟩
  have hinv_eq : (e.symm : N → M) ∘ (e : M → N) =ᶠ[𝓝 (c.curve t)] _root_.id :=
    Filter.mem_of_superset (e.open_source.mem_nhds (hin t ht)) fun z hz => e.left_inv hz
  have hd_inv := (iso.2.1.contMDiffAt (e.open_target.mem_nhds (e.map_source (hin t ht)))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_apply (c.curve t) hd_inv hd_e (curveVelocity (I := 𝓘(ℝ, E)) c.curve t)
  have hmf := congrArg (fun L => L (curveVelocity (I := 𝓘(ℝ, E)) c.curve t))
    (hinv_eq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)))
  have hzero : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((e.symm : N → M) ∘ (e : M → N)) (c.curve t)
      (curveVelocity (I := 𝓘(ℝ, E)) c.curve t) = 0 :=
    hcomp.trans ((congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e (c.curve t))) (hch.symm.trans hz)).trans (map_zero _))
  rw [hzero, mfderiv_id] at hmf
  exact (hc t ht).2 (by simpa [tangentSpaceCast] using hmf.symm)

theorem push_causal_of_source_univ {E M N : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {H : LorentzianMetric 𝓘(ℝ, E) N}
    {T : TimeOrientation G} {S : TimeOrientation H}
    {e : OpenPartialHomeomorph M N}
    (iso : G.IsLocalIsometry H e) (ori : T.Preserves S e) (hsrc : e.source = univ)
    {x y : M} (h : T.Causal x y) : S.Causal (e x) (e y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨c, hc⟩ := hstep
    exact ih.tail ⟨pushCurvePiece iso c (fun _ _ => hsrc.symm ▸ mem_univ _),
      pushCurvePiece_futureCausal iso ori c hc (fun _ _ => hsrc.symm ▸ mem_univ _)⟩

theorem push_chronological_of_source_univ {E M N : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {H : LorentzianMetric 𝓘(ℝ, E) N}
    {T : TimeOrientation G} {S : TimeOrientation H}
    {e : OpenPartialHomeomorph M N}
    (iso : G.IsLocalIsometry H e) (ori : T.Preserves S e) (hsrc : e.source = univ)
    {x y : M} (h : T.Chronological x y) : S.Chronological (e x) (e y) := by
  have push_piece {u v : M} (c : SmoothCurvePiece 𝓘(ℝ, E) u v)
      (htim : ∀ t ∈ Icc c.start c.finish, T.FutureTimelikeAt (c.curve t) (curveVelocity (I := 𝓘(ℝ, E)) c.curve t)) :
      ∃ c' : SmoothCurvePiece 𝓘(ℝ, E) (e u) (e v),
        (∀ t ∈ Icc c'.start c'.finish, ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c'.curve (Icc c'.start c'.finish) t) ∧
        (∀ t ∈ Icc c'.start c'.finish, S.FutureTimelikeAt (c'.curve t) (curveVelocity (I := 𝓘(ℝ, E)) c'.curve t)) := by
    let c' := pushCurvePiece iso c (fun _ _ => hsrc.symm ▸ mem_univ _)
    refine ⟨c', fun t ht => (c'.smooth t ht).contMDiffWithinAt, fun t ht => ?_⟩
    have hd_e := (iso.1.contMDiffAt (e.open_source.mem_nhds (hsrc.symm ▸ mem_univ (c.curve t)))).mdifferentiableAt (by simp)
    have hd_c := (c.smooth t ht).mdifferentiableAt (by simp)
    have hch := mfderiv_comp_apply t hd_e hd_c ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)
    change S.FutureTimelikeAt _ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((e : M → N) ∘ c.curve) t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t))
    rw [hch]
    exact localIsometry_maps_futureTimelike iso ori (hsrc.symm ▸ mem_univ _) (htim t ht)
  induction h with
  | single hstep => obtain ⟨c, _, htim⟩ := hstep; exact Relation.TransGen.single (push_piece c htim)
  | tail _ hstep ih => obtain ⟨c, _, htim⟩ := hstep; exact ih.tail (push_piece c htim)

/-- Concatenate two causal chains in `univ`. -/
def causalChainAppend {E M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}
    {x y z : M} (P : T.CausalChainWithin univ x y) (Q : T.CausalChainWithin univ y z) :
    T.CausalChainWithin univ x z :=
  match Q with
  | .nil _ _ => P
  | .snoc prev c hc hin => .snoc (causalChainAppend P prev) c hc hin

theorem causalChain_of_causal {E M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}
    {x y : M} (h : T.Causal x y) : Nonempty (T.CausalChainWithin univ x y) := by
  induction h with
  | refl => exact ⟨.nil x (mem_univ x)⟩
  | tail _ hstep ih => obtain ⟨P⟩ := ih; obtain ⟨c, hc⟩ := hstep; exact ⟨.snoc P c hc (fun _ _ => mem_univ _)⟩

theorem causal_of_mem_causalChain_image {E M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}
    {x y z : M} (P : T.CausalChainWithin univ x y) (hz : z ∈ P.image) :
    T.Causal x z ∧ T.Causal z y := by
  induction P with
  | nil _ =>
    simp only [TimeOrientation.CausalChainWithin.image, mem_singleton_iff] at hz
    subst hz; exact ⟨.refl, .refl⟩
  | @snoc w r prev c hc _ ih =>
    have hw_r : T.Causal w r := Relation.ReflTransGen.single ⟨c, hc⟩
    simp only [TimeOrientation.CausalChainWithin.image] at hz
    rcases hz with h1 | ⟨t, ht, rfl⟩
    · obtain ⟨hxz, hzw⟩ := ih h1; exact ⟨hxz, hzw.trans hw_r⟩
    · have hx_w : T.Causal x w :=
        Relation.ReflTransGen.mono (fun _ _ ⟨c₀, hc₀, _⟩ => ⟨c₀, hc₀⟩) _ _ prev.causalWithin.2
      have hw_t : T.Causal w (c.curve t) := by
        by_cases hts : t = c.start
        · rw [hts, c.start_eq]; exact .refl
        · exact Relation.ReflTransGen.single ⟨{
            start := c.start, finish := t, ordered := lt_of_le_of_ne ht.1 (Ne.symm hts)
            curve := c.curve, start_eq := c.start_eq, finish_eq := rfl
            smooth := fun s hs => c.smooth s ⟨hs.1, hs.2.trans ht.2⟩ },
            fun s hs => hc s ⟨hs.1, hs.2.trans ht.2⟩⟩
      have ht_r : T.Causal (c.curve t) r := by
        by_cases htf : t = c.finish
        · rw [htf, c.finish_eq]; exact .refl
        · exact Relation.ReflTransGen.single ⟨{
            start := t, finish := c.finish, ordered := lt_of_le_of_ne ht.2 htf
            curve := c.curve, start_eq := rfl, finish_eq := c.finish_eq
            smooth := fun s hs => c.smooth s ⟨ht.1.trans hs.1, hs.2⟩ },
            fun s hs => hc s ⟨ht.1.trans hs.1, hs.2⟩⟩
      exact ⟨hx_w.trans hw_t, ht_r⟩

theorem pullback_causalChain {E M N : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {H : LorentzianMetric 𝓘(ℝ, E) N}
    {T : TimeOrientation G} {S : TimeOrientation H}
    {e : OpenPartialHomeomorph M N}
    (iso : G.IsLocalIsometry H e) (ori : T.Preserves S e)
    {x y : N} (P : S.CausalChainWithin univ x y) (hin : P.image ⊆ e.target) :
    ∃ Q : T.CausalChainWithin univ (e.symm x) (e.symm y), Q.image = e.symm '' P.image := by
  have iso' := iso.inverse
  have ori' := ori.inverse iso
  induction P with
  | nil _ =>
    exact ⟨.nil (e.symm x) (mem_univ _), by simp [TimeOrientation.CausalChainWithin.image]⟩
  | @snoc w r prev c hc _ ih =>
    have hc_in : ∀ t ∈ Icc c.start c.finish, c.curve t ∈ e.symm.source :=
      fun t ht => hin (by simp only [TimeOrientation.CausalChainWithin.image, mem_union]; exact Or.inr ⟨t, ht, rfl⟩)
    obtain ⟨Q, hQ⟩ := ih (fun p hp => hin (by simp only [TimeOrientation.CausalChainWithin.image, mem_union]; exact Or.inl hp))
    let c' := pushCurvePiece iso' c hc_in
    refine ⟨.snoc Q c' (pushCurvePiece_futureCausal iso' ori' c hc hc_in) (fun _ _ => mem_univ _), ?_⟩
    simp only [TimeOrientation.CausalChainWithin.image.eq_2, image_union]
    have h2 : c'.curve '' Icc c'.start c'.finish = e.symm '' (c.curve '' Icc c.start c.finish) := by
      ext p; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨c.curve t, ⟨t, ht, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
    rw [show (Q.snoc c' (pushCurvePiece_futureCausal iso' ori' c hc hc_in) (fun _ _ => mem_univ _)).image = Q.image ∪ c'.curve '' Icc c'.start c'.finish from TimeOrientation.CausalChainWithin.image.eq_2 ..]
    exact congrArg₂ (· ∪ ·) hQ h2

/-- Any common globally hyperbolic subdevelopment agrees on `I⁺(A)` and `I⁻(A)`. -/
theorem CommonSubdev.mem_chronological_iff
    {X : Type uX} {S : Type uS}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
    [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S]
    {a : VacuumInitialData X S} {V : Type uV}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {D₁ D₂ : GHDevelopment.{uM, uX, uS, uV} a V}
    (C : CommonSubdev D₁ D₂) {x : D₁.M} (hx : x ∈ C.map.source) :
    (x ∈ D₁.orient.chronologicalFuture (range D₁.marking.map) ↔
      C.map x ∈ D₂.orient.chronologicalFuture (range D₂.marking.map)) ∧
    (x ∈ D₁.orient.chronologicalPast (range D₁.marking.map) ↔
      C.map x ∈ D₂.orient.chronologicalPast (range D₂.marking.map)) := by
  let A₁ := range D₁.marking.map
  let A₂ := range D₂.marking.map
  let : LocallyCompactSpace D₁.M := ChartedSpace.locallyCompactSpace V D₁.M
  let : SigmaCompactSpace D₁.M := inferInstance
  obtain ⟨F⟩ := CauchySplitting.exists_timelike_maximal_flow (T := D₁.orient)
  let J₀ := F.orbitDomain x
  let γ (t : ℝ) : D₁.M := F.native.flow t x
  let J := connectedComponentIn (J₀ ∩ γ ⁻¹' C.map.source) 0
  have h0D : (0 : ℝ) ∈ J₀ ∩ γ ⁻¹' C.map.source :=
    ⟨F.orbitDomain_zero x, by change F.native.flow 0 x ∈ C.map.source; rwa [F.native.initial]⟩
  have htim₀ := F.orbit_timelike x
  have oJ : IsOpen J :=
    (htim₀.1.continuousOn.isOpen_inter_preimage (F.orbitDomain_open x) C.map.open_source).connectedComponentIn
  have h0J : (0 : ℝ) ∈ J := mem_connectedComponentIn h0D
  have ordJ : J.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  have hJU : MapsTo γ J C.map.source := fun _ ht => (connectedComponentIn_subset _ _ ht).2
  have hJJ₀ : J ⊆ J₀ := fun _ ht => (connectedComponentIn_subset _ _ ht).1
  have hfree : EndpointFreeOn γ J C.map.source :=
    CausalCurve.no_endpoints_component (F.orbitDomain_open x) (F.orbitDomain_ordConnected x)
      htim₀.1.continuousOn C.map.open_source (subset_univ _) (F.orbit_endpointFree D₁.stronglyCausal x) h0D
  obtain ⟨r, ⟨hrJ, hrA⟩, _⟩ := C.cauchy_source.2 J ⟨0, h0J⟩ oJ ordJ γ (htim₀.mono hJJ₀) hJU hfree
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · have hF1 : x ∈ D₁.orient.chronologicalFuture A₁ :=
      ⟨γ r, hrA, by simpa [γ, F.native.initial] using F.orbit_chronological (hJJ₀ hrJ) (F.orbitDomain_zero x) hneg⟩
    have hF2 : C.map x ∈ D₂.orient.chronologicalFuture A₂ := by
      obtain ⟨s, hs⟩ := hrA
      refine ⟨D₂.marking.map s, mem_range_self s, ?_⟩
      rw [← C.fixes_marking s, hs]
      let c : SmoothCurvePiece 𝓘(ℝ, V) (γ r) x :=
        { start := r, finish := 0, ordered := hneg, curve := γ
          start_eq := rfl, finish_eq := F.native.initial x
          smooth := fun t ht => (htim₀.mono hJJ₀).1.contMDiffAt (oJ.mem_nhds (ordJ.out hrJ h0J ht)) }
      let hc_in : ∀ t ∈ Icc c.start c.finish, c.curve t ∈ C.map.source := fun t ht => hJU (ordJ.out hrJ h0J ht)
      let c' := pushCurvePiece C.isometry c hc_in
      refine Relation.TransGen.single ⟨c', fun t ht => (c'.smooth t ht).contMDiffWithinAt, fun t ht => ?_⟩
      have hd_e := (C.isometry.1.contMDiffAt (C.map.open_source.mem_nhds (hc_in t ht))).mdifferentiableAt (by simp)
      have hd_c := (c.smooth t ht).mdifferentiableAt (by simp)
      have hch := mfderiv_comp_apply t hd_e hd_c ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)
      change D₂.orient.FutureTimelikeAt _ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ((C.map : D₁.M → D₂.M) ∘ c.curve) t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t))
      rw [hch]
      exact localIsometry_maps_futureTimelike C.isometry C.preserves_orient (hc_in t ht) ((htim₀.mono hJJ₀).2 t (ordJ.out hrJ h0J ht))
    exact ⟨⟨fun _ => hF2, fun _ => hF1⟩,
           ⟨fun h => (disjoint_left.1 (disjoint_chronologicalFuture_past D₁.achronal) hF1 h).elim,
            fun h => (disjoint_left.1 (disjoint_chronologicalFuture_past D₂.achronal) hF2 h).elim⟩⟩
  · have hA1 : x ∈ A₁ := by dsimp [γ] at hrA; rwa [F.native.initial] at hrA
    obtain ⟨s, rfl⟩ := hA1
    have hA2 : C.map (D₁.marking.map s) ∈ A₂ := by rw [C.fixes_marking s]; exact mem_range_self s
    exact ⟨⟨fun h => (disjoint_left.1 (disjoint_self_chronologicalFuture D₁.achronal) (mem_range_self s) h).elim,
            fun h => (disjoint_left.1 (disjoint_self_chronologicalFuture D₂.achronal) hA2 h).elim⟩,
           ⟨fun h => (disjoint_left.1 (disjoint_self_chronologicalPast D₁.achronal) (mem_range_self s) h).elim,
            fun h => (disjoint_left.1 (disjoint_self_chronologicalPast D₂.achronal) hA2 h).elim⟩⟩
  · have hP1 : x ∈ D₁.orient.chronologicalPast A₁ :=
      ⟨γ r, hrA, by simpa [γ, F.native.initial] using F.orbit_chronological (F.orbitDomain_zero x) (hJJ₀ hrJ) hpos⟩
    have hP2 : C.map x ∈ D₂.orient.chronologicalPast A₂ := by
      obtain ⟨s, hs⟩ := hrA
      refine ⟨D₂.marking.map s, mem_range_self s, ?_⟩
      rw [← C.fixes_marking s, hs]
      let c : SmoothCurvePiece 𝓘(ℝ, V) x (γ r) :=
        { start := 0, finish := r, ordered := hpos, curve := γ
          start_eq := F.native.initial x, finish_eq := rfl
          smooth := fun t ht => (htim₀.mono hJJ₀).1.contMDiffAt (oJ.mem_nhds (ordJ.out h0J hrJ ht)) }
      let hc_in : ∀ t ∈ Icc c.start c.finish, c.curve t ∈ C.map.source := fun t ht => hJU (ordJ.out h0J hrJ ht)
      let c' := pushCurvePiece C.isometry c hc_in
      refine Relation.TransGen.single ⟨c', fun t ht => (c'.smooth t ht).contMDiffWithinAt, fun t ht => ?_⟩
      have hd_e := (C.isometry.1.contMDiffAt (C.map.open_source.mem_nhds (hc_in t ht))).mdifferentiableAt (by simp)
      have hd_c := (c.smooth t ht).mdifferentiableAt (by simp)
      have hch := mfderiv_comp_apply t hd_e hd_c ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)
      change D₂.orient.FutureTimelikeAt _ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ((C.map : D₁.M → D₂.M) ∘ c.curve) t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t))
      rw [hch]
      exact localIsometry_maps_futureTimelike C.isometry C.preserves_orient (hc_in t ht) ((htim₀.mono hJJ₀).2 t (ordJ.out h0J hrJ ht))
    exact ⟨⟨fun h => (disjoint_left.1 (disjoint_chronologicalFuture_past D₁.achronal) h hP1).elim,
            fun h => (disjoint_left.1 (disjoint_chronologicalFuture_past D₂.achronal) h hP2).elim⟩,
           ⟨fun _ => hP2, fun _ => hP1⟩⟩

/-! ### Global hyperbolicity from a compatible cover by `GHDevelopment`s -/

theorem causal_of_mem_chronologicalFuture_cauchy {E M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G} [SigmaCompactSpace M]
    (strong : T.StronglyCausal) {A : Set M}
    (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ)
    {x y : M} (hx : x ∈ T.chronologicalFuture A) (hxy : T.Causal x y) :
    y ∈ T.chronologicalFuture A := by
  rcases mem_or_chronological_of_cauchy strong hC y with hyA | hyF | hyP
  · exact (disjoint_left.1 (disjoint_causalPast_chronologicalFuture T strong hA hC)
      ⟨y, hyA, hxy⟩ hx).elim
  · exact hyF
  · obtain ⟨a, ha, hya⟩ := hyP
    exact (disjoint_left.1 (disjoint_causalPast_chronologicalFuture T strong hA hC)
      ⟨a, ha, hxy.trans hya.causal⟩ hx).elim

theorem pullback_piece_causal {E M N : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {H : LorentzianMetric 𝓘(ℝ, E) N}
    {T : TimeOrientation G} {S : TimeOrientation H}
    {e : OpenPartialHomeomorph M N}
    (iso : G.IsLocalIsometry H e) (ori : T.Preserves S e)
    {p q : N} (c : SmoothCurvePiece 𝓘(ℝ, E) p q) (hc : c.IsFutureCausal S)
    (hin : ∀ t ∈ Icc c.start c.finish, c.curve t ∈ e.target) :
    T.Causal (e.symm p) (e.symm q) :=
  Relation.ReflTransGen.single
    ⟨pushCurvePiece iso.inverse c hin,
      pushCurvePiece_futureCausal iso.inverse (ori.inverse iso) c hc hin⟩

theorem pullback_piece_chronological {E M N : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {H : LorentzianMetric 𝓘(ℝ, E) N}
    {T : TimeOrientation G} {S : TimeOrientation H}
    {e : OpenPartialHomeomorph M N}
    (iso : G.IsLocalIsometry H e) (ori : T.Preserves S e)
    {p q : N} (c : SmoothCurvePiece 𝓘(ℝ, E) p q)
    (htim : ∀ t ∈ Icc c.start c.finish, S.FutureTimelikeAt (c.curve t) (curveVelocity (I := 𝓘(ℝ, E)) c.curve t))
    (hin : ∀ t ∈ Icc c.start c.finish, c.curve t ∈ e.target) :
    T.Chronological (e.symm p) (e.symm q) := by
  let c' := pushCurvePiece iso.inverse c hin
  refine Relation.TransGen.single ⟨c', fun t ht => (c'.smooth t ht).contMDiffWithinAt, fun t ht => ?_⟩
  have hd_e := (iso.inverse.1.contMDiffAt (e.symm.open_source.mem_nhds (hin t ht))).mdifferentiableAt (by simp)
  have hd_c := (c.smooth t ht).mdifferentiableAt (by simp)
  have hch := mfderiv_comp_apply t hd_e hd_c ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)
  change T.FutureTimelikeAt _ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((e.symm : N → M) ∘ c.curve) t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t))
  rw [hch]
  exact localIsometry_maps_futureTimelike iso.inverse (ori.inverse iso) (hin t ht) (htim t ht)

theorem exists_subpiece_in_open {E M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {p q : M} (c : SmoothCurvePiece 𝓘(ℝ, E) p q)
    {U : Set M} (oU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc c.start c.finish) (hU : c.curve t₀ ∈ U) :
    ∃ δ > 0, ∀ t ∈ Icc c.start c.finish, |t - t₀| ≤ δ → c.curve t ∈ U := by
  have hcont : ContinuousOn c.curve (Icc c.start c.finish) := fun t ht =>
    (c.smooth t ht).continuousAt.continuousWithinAt
  have hnhd : c.curve ⁻¹' U ∈ 𝓝[Icc c.start c.finish] t₀ :=
    (hcont t₀ ht₀).preimage_mem_nhdsWithin (oU.mem_nhds hU)
  obtain ⟨r, hr_pos, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hnhd
  refine ⟨r / 2, half_pos hr_pos, fun t ht hle => hsub ⟨?_, ht⟩⟩
  rw [Metric.mem_ball, Real.dist_eq]; linarith

theorem causal_piece_restrict {E M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}
    {p q : M} (c : SmoothCurvePiece 𝓘(ℝ, E) p q) (hc : c.IsFutureCausal T)
    {s₁ s₂ : ℝ} (h1 : c.start ≤ s₁) (h2 : s₂ ≤ c.finish) (hlt : s₁ < s₂) :
    ∃ c' : SmoothCurvePiece 𝓘(ℝ, E) (c.curve s₁) (c.curve s₂),
      c'.start = s₁ ∧ c'.finish = s₂ ∧ c'.curve = c.curve ∧ c'.IsFutureCausal T :=
  ⟨{ start := s₁, finish := s₂, ordered := hlt, curve := c.curve, start_eq := rfl, finish_eq := rfl
     smooth := fun t ht => c.smooth t ⟨h1.trans ht.1, ht.2.trans h2⟩ },
   rfl, rfl, rfl,
   fun t ht => hc t ⟨h1.trans ht.1, ht.2.trans h2⟩⟩

theorem reverseTime_piece_of_futureCausal {E M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}
    {p q : M} (c : SmoothCurvePiece 𝓘(ℝ, E) p q) (hc : c.IsFutureCausal T) :
    ∃ c' : SmoothCurvePiece 𝓘(ℝ, E) q p, c'.IsFutureCausal (reverseTime T) := by
  let c' : SmoothCurvePiece 𝓘(ℝ, E) q p :=
    { start := -c.finish, finish := -c.start, ordered := neg_lt_neg c.ordered
      curve := fun t => c.curve (-t)
      start_eq := by simp [c.finish_eq]
      finish_eq := by simp [c.start_eq]
      smooth := fun t ht =>
        (c.smooth (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t contDiff_neg.contMDiff.contMDiffAt }
  refine ⟨c', fun t ht => ?_⟩
  have hm : -t ∈ Icc c.start c.finish := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd_c := (c.smooth (-t) hm).mdifferentiableAt (by simp)
  have hd_n : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Neg.neg t :=
    (hasDerivAt_neg t).differentiableAt.mdifferentiableAt
  have hch := mfderiv_comp_apply t hd_c hd_n ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)
  have hdn : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Neg.neg t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t) = (-1 : ℝ) := by
    rw [mfderiv_eq_fderiv]; change fderiv ℝ Neg.neg t 1 = -1
    rw [fderiv_apply_one_eq_deriv]; simp
  have hvel : curveVelocity (I := 𝓘(ℝ, E)) c'.curve t = -curveVelocity (I := 𝓘(ℝ, E)) c.curve (-t) := by
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c.curve ∘ Neg.neg) t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t) = _
    rw [hch, hdn]
    exact (map_neg (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c.curve (-t)) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (-t)))
  rw [hvel]
  have hf := hc (-t) hm
  refine ⟨⟨by simpa only [map_neg, neg_apply, neg_neg] using hf.1.1,
    by change G.form _ (-T.field _) (-_) ≤ 0; simpa only [map_neg, neg_apply, neg_neg] using hf.1.2⟩,
    neg_ne_zero.2 hf.2⟩

theorem causalChain_finish_mem_image {E M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}
    {p q : M} (C : T.CausalChainWithin univ p q) : q ∈ C.image := by
  cases C with
  | nil _ => simp [TimeOrientation.CausalChainWithin.image]
  | snoc _ c _ _ => simp only [TimeOrientation.CausalChainWithin.image, mem_union]; exact Or.inr ⟨c.finish, ⟨c.ordered.le, le_rfl⟩, c.finish_eq⟩

theorem causalChain_hits_boundary {E M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}
    {F A P : Set M} (hF : IsOpen F) (hP : IsOpen P)
    (hcov : ∀ x : M, x ∈ F ∨ x ∈ A ∨ x ∈ P) (_hAP : Disjoint A P) (hFP : Disjoint F P)
    {p q : M} (hp : p ∈ P) (hq : q ∈ F ∪ A) (C : T.CausalChainWithin univ p q) :
    ∃ y ∈ C.image, y ∈ A := by
  induction C with
  | nil _ =>
    rcases hq with hqF | hqA
    · exact (disjoint_left.1 hFP hqF hp).elim
    · exact ⟨p, by simp [TimeOrientation.CausalChainWithin.image], hqA⟩
  | @snoc w r prev c _ _ ih =>
    rcases hcov w with hwF | hwA | hwP
    · obtain ⟨y, hy, hyA⟩ := ih (Or.inl hwF)
      exact ⟨y, by simp only [TimeOrientation.CausalChainWithin.image, mem_union]; exact Or.inl hy, hyA⟩
    · exact ⟨w, by simp only [TimeOrientation.CausalChainWithin.image, mem_union]; exact Or.inl (causalChain_finish_mem_image prev), hwA⟩
    · rcases hq with hqF | hqA
      · let B : Set ℝ := Icc c.start c.finish ∩ c.curve ⁻¹' Pᶜ
        have hB_ne : B.Nonempty := ⟨c.finish, ⟨c.ordered.le, le_rfl⟩,
          fun hrP => disjoint_left.1 hFP hqF (c.finish_eq ▸ hrP)⟩
        have hcont : ContinuousOn c.curve (Icc c.start c.finish) := fun t ht =>
          (c.smooth t ht).continuousAt.continuousWithinAt
        have hB_cl : IsClosed B := hcont.preimage_isClosed_of_isClosed isClosed_Icc hP.isClosed_compl
        let t₀ := sInf B
        have ht₀ : t₀ ∈ B := hB_cl.csInf_mem hB_ne ⟨c.start, fun _ ht => ht.1.1⟩
        have hst_lt : c.start < t₀ :=
          lt_of_le_of_ne ht₀.1.1 fun heq => ht₀.2 (by rwa [← heq, c.start_eq])
        have ht₀_A : c.curve t₀ ∈ A := by
          rcases hcov (c.curve t₀) with hF' | hA' | hP'
          · obtain ⟨δ, hδ_pos, hsub⟩ := exists_subpiece_in_open c hF ht₀.1 hF'
            let s := max c.start (t₀ - δ)
            have hs_lt : s < t₀ := max_lt hst_lt (by linarith)
            have hs_F : c.curve s ∈ F := hsub s ⟨le_max_left _ _, hs_lt.le.trans ht₀.1.2⟩
              (by rw [abs_le]; constructor <;> linarith [le_max_right c.start (t₀ - δ)])
            have hs_P : c.curve s ∈ P := by
              by_contra hn
              exact not_lt_of_ge (csInf_le ⟨c.start, fun _ ht => ht.1.1⟩
                (show s ∈ B from ⟨⟨le_max_left _ _, hs_lt.le.trans ht₀.1.2⟩, hn⟩)) hs_lt
            exact (disjoint_left.1 hFP hs_F hs_P).elim
          · exact hA'
          · exact (ht₀.2 hP').elim
        exact ⟨c.curve t₀, by simp only [TimeOrientation.CausalChainWithin.image, mem_union]; exact Or.inr ⟨t₀, ht₀.1, rfl⟩, ht₀_A⟩
      · exact ⟨r, by simp only [TimeOrientation.CausalChainWithin.image, mem_union]; exact Or.inr ⟨c.finish, ⟨c.ordered.le, le_rfl⟩, c.finish_eq⟩, hqA⟩

theorem chronological_causal {E M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G} {x y : M}
    (h : T.Chronological x y) : T.Causal x y := by
  induction h with
  | single hs =>
    obtain ⟨c, hc⟩ := hs
    exact Relation.ReflTransGen.single ⟨c, hc.isFutureCausal⟩
  | tail _ hs ih =>
    obtain ⟨c, hc⟩ := hs
    exact ih.tail ⟨c, hc.isFutureCausal⟩

/-- Assemble a `GHDevelopment` on a smooth, connected, Hausdorff,
second-countable, time-oriented Lorentzian manifold with a marked slice
whenever it is covered by open isometric time-oriented embeddings of
`GHDevelopment`s whose chronological futures and pasts of the slice agree on
overlaps. -/
def gh_of_cauchy_cover {X : Type uX} {S : Type uS}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
    [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S] [Nonempty S]
    {a : VacuumInitialData X S}
    {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [FiniteDimensional ℝ V]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (G : LorentzianMetric 𝓘(ℝ, V) M) (T : TimeOrientation G)
    (m : SpacelikeMarking G X S)
    (hfut : ∀ s : S, G.form (m.map s) (T.field (m.map s)) (m.normal s) < 0)
    (hfirst : ∀ (s : S) (u v : TangentSpace 𝓘(ℝ, X) s),
      G.sliceFlat 𝓘(ℝ, X) m.map s u v = a.metric.form s u v)
    (hsecond : m.HasSecondForm a.second)
    {ι : Type uI} (D : ι → GHDevelopment.{uM, uX, uS, uV} a V)
    (emb : ∀ i, (D i).M → M)
    (hopen : ∀ i, Topology.IsOpenEmbedding (emb i))
    (hcov : ⋃ i, range (emb i) = univ)
    (hiso : ∀ i, (D i).metric.IsLocalIsometry G (openPartialHomeomorphOfOpenEmbedding (hopen i)))
    (hori : ∀ i, (D i).orient.Preserves T (openPartialHomeomorphOfOpenEmbedding (hopen i)))
    (hmark : ∀ i s, emb i ((D i).marking.map s) = m.map s)
    (hF_compat : ∀ i j (x : (D i).M) (y : (D j).M), emb i x = emb j y →
      (x ∈ (D i).orient.chronologicalFuture (range (D i).marking.map) ↔
       y ∈ (D j).orient.chronologicalFuture (range (D j).marking.map)))
    (hP_compat : ∀ i j (x : (D i).M) (y : (D j).M), emb i x = emb j y →
      (x ∈ (D i).orient.chronologicalPast (range (D i).marking.map) ↔
       y ∈ (D j).orient.chronologicalPast (range (D j).marking.map))) :
    GHDevelopment.{uM, uX, uS, uV} a V := by
  haveI (i : ι) : Nonempty (D i).M := (D i).nonempty
  haveI (i : ι) : LocallyCompactSpace (D i).M := ChartedSpace.locallyCompactSpace V (D i).M
  haveI (i : ι) : SigmaCompactSpace (D i).M := inferInstance
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V M
  let : SigmaCompactSpace M := inferInstance
  let e (i : ι) : OpenPartialHomeomorph (D i).M M := openPartialHomeomorphOfOpenEmbedding (hopen i)
  have he_src (i : ι) : (e i).source = univ := openPartialHomeomorphOfOpenEmbedding_source (hopen i)
  have he_tgt (i : ι) : (e i).target = range (emb i) := openPartialHomeomorphOfOpenEmbedding_target (hopen i)
  have he_coe (i : ι) (x : (D i).M) : (e i) x = emb i x := openPartialHomeomorphOfOpenEmbedding_apply (hopen i) x
  have he_symm_emb (i : ι) (x : (D i).M) : (e i).symm (emb i x) = x := by
    rw [← he_coe]; exact (e i).left_inv (he_src i ▸ mem_univ x)
  have he_emb_symm (i : ι) {p : M} (hp : p ∈ range (emb i)) : emb i ((e i).symm p) = p := by
    rw [← he_coe]; exact (e i).right_inv (he_tgt i ▸ hp)
  have hcov_pt (p : M) : ∃ i, ∃ x : (D i).M, emb i x = p :=
    mem_iUnion.1 (hcov.symm ▸ mem_univ p)
  -- 1. Vacuum equation from open cover
  have hvac : G.IsVacuum := isVacuum_of_open_cover fun p => by
    obtain ⟨i, x, rfl⟩ := hcov_pt p
    exact ⟨(D i).M, (D i).top, (D i).charted, (D i).manifold, (D i).metric, (e i).symm,
      by rw [OpenPartialHomeomorph.symm_source, he_tgt]; exact mem_range_self x,
      (hiso i).inverse, (D i).vacuum⟩
  -- 2. Open partition M = F ⊔ A ⊔ P
  let A : Set M := range m.map
  let Ai (i : ι) : Set (D i).M := range (D i).marking.map
  let F : Set M := ⋃ i, emb i '' (D i).orient.chronologicalFuture (Ai i)
  let P : Set M := ⋃ i, emb i '' (D i).orient.chronologicalPast (Ai i)
  have hF_open : IsOpen F := isOpen_iUnion fun i => (hopen i).isOpenMap _ (TimeOrientation.isOpen_chronologicalFuture (D i).orient (Ai i))
  have hP_open : IsOpen P := isOpen_iUnion fun i => (hopen i).isOpenMap _ (TimeOrientation.isOpen_chronologicalPast (D i).orient (Ai i))
  have hmem_F_iff {i : ι} {x : (D i).M} :
      emb i x ∈ F ↔ x ∈ (D i).orient.chronologicalFuture (Ai i) := by
    constructor
    · intro h; obtain ⟨j, y, hy, hxy⟩ := mem_iUnion.1 h; exact (hF_compat i j x y hxy.symm).2 hy
    · intro h; exact mem_iUnion.2 ⟨i, x, h, rfl⟩
  have hmem_P_iff {i : ι} {x : (D i).M} :
      emb i x ∈ P ↔ x ∈ (D i).orient.chronologicalPast (Ai i) := by
    constructor
    · intro h; obtain ⟨j, y, hy, hxy⟩ := mem_iUnion.1 h; exact (hP_compat i j x y hxy.symm).2 hy
    · intro h; exact mem_iUnion.2 ⟨i, x, h, rfl⟩
  have hmem_A_iff {i : ι} {x : (D i).M} : emb i x ∈ A ↔ x ∈ Ai i := by
    constructor
    · rintro ⟨s, hs⟩; exact ⟨s, (hopen i).injective ((hmark i s).trans hs)⟩
    · rintro ⟨s, rfl⟩; exact ⟨s, (hmark i s).symm⟩
  have hcov_FAP (p : M) : p ∈ F ∨ p ∈ A ∨ p ∈ P := by
    obtain ⟨i, x, rfl⟩ := hcov_pt p
    rcases mem_or_chronological_of_cauchy (D i).stronglyCausal (D i).cauchy x with hxA | hxF | hxP
    · exact Or.inr (Or.inl (hmem_A_iff.2 hxA))
    · exact Or.inl (hmem_F_iff.2 hxF)
    · exact Or.inr (Or.inr (hmem_P_iff.2 hxP))
  have hdisj_AF : Disjoint A F := disjoint_left.2 fun p hpA hpF => by
    obtain ⟨i, x, rfl⟩ := hcov_pt p
    exact disjoint_left.1 (disjoint_self_chronologicalFuture (D i).achronal)
      (hmem_A_iff.1 hpA) (hmem_F_iff.1 hpF)
  have hdisj_AP : Disjoint A P := disjoint_left.2 fun p hpA hpP => by
    obtain ⟨i, x, rfl⟩ := hcov_pt p
    exact disjoint_left.1 (disjoint_self_chronologicalPast (D i).achronal)
      (hmem_A_iff.1 hpA) (hmem_P_iff.1 hpP)
  have hdisj_FP : Disjoint F P := disjoint_left.2 fun p hpF hpP => by
    obtain ⟨i, x, rfl⟩ := hcov_pt p
    exact disjoint_left.1 (disjoint_chronologicalFuture_past (D i).achronal)
      (hmem_F_iff.1 hpF) (hmem_P_iff.1 hpP)
  -- 3. Future-invariance of F and past-invariance of P
  have hF_causal {p q : M} (hp : p ∈ F) (hpq : T.Causal p q) : q ∈ F := by
    induction hpq with
    | refl => exact hp
    | tail _ hstep ih =>
      obtain ⟨c, hc⟩ := hstep
      let B : Set ℝ := Icc c.start c.finish ∩ c.curve ⁻¹' Fᶜ
      by_contra hq
      have hB_ne : B.Nonempty := ⟨c.finish, ⟨c.ordered.le, le_rfl⟩, by simpa [c.finish_eq] using hq⟩
      have hcont : ContinuousOn c.curve (Icc c.start c.finish) := fun t ht =>
        (c.smooth t ht).continuousAt.continuousWithinAt
      have hB_cl : IsClosed B := hcont.preimage_isClosed_of_isClosed isClosed_Icc hF_open.isClosed_compl
      let t₀ := sInf B
      have ht₀ : t₀ ∈ B := hB_cl.csInf_mem hB_ne ⟨c.start, fun _ ht => ht.1.1⟩
      have hst_lt : c.start < t₀ := lt_of_le_of_ne ht₀.1.1 fun heq => ht₀.2 (by rwa [← heq, c.start_eq])
      obtain ⟨i, x₀, hx₀⟩ := hcov_pt (c.curve t₀)
      obtain ⟨δ, hδ_pos, hsub⟩ := exists_subpiece_in_open c (hopen i).isOpen_range ht₀.1
        (hx₀ ▸ mem_range_self x₀)
      let s := max c.start (t₀ - δ)
      have hs_lt : s < t₀ := max_lt hst_lt (by linarith)
      have hs_mem : s ∈ Icc c.start c.finish := ⟨le_max_left _ _, hs_lt.le.trans ht₀.1.2⟩
      have hs_F : c.curve s ∈ F := by
        by_contra hn
        exact not_lt_of_ge (csInf_le ⟨c.start, fun _ ht => ht.1.1⟩ (show s ∈ B from ⟨hs_mem, hn⟩)) hs_lt
      obtain ⟨c', hc's, hc'f, hc'v, hc'c⟩ := causal_piece_restrict c hc (le_max_left _ _) ht₀.1.2 hs_lt
      have hc'_in : ∀ t ∈ Icc c'.start c'.finish, c'.curve t ∈ (e i).target := fun t ht => by
        rw [he_tgt, hc'v]
        exact hsub t ⟨(le_max_left _ _).trans (hc's ▸ ht.1), (hc'f ▸ ht.2).trans ht₀.1.2⟩
          (by rw [abs_le]; constructor <;> linarith [le_max_right c.start (t₀ - δ), hc's ▸ ht.1, hc'f ▸ ht.2])
      have hc_di : (D i).orient.Causal ((e i).symm (c.curve s)) ((e i).symm (c.curve t₀)) :=
        pullback_piece_causal (hiso i) (hori i) c' hc'c hc'_in
      have hxs_F : (e i).symm (c.curve s) ∈ (D i).orient.chronologicalFuture (Ai i) := by
        apply hmem_F_iff.1
        have hmem_s : c.curve s ∈ range (emb i) :=
          hsub s hs_mem (by rw [abs_le]; constructor <;> linarith [le_max_right c.start (t₀ - δ)])
        rw [he_emb_symm i hmem_s]
        exact hs_F
      have hx₀_F : (e i).symm (c.curve t₀) ∈ (D i).orient.chronologicalFuture (Ai i) :=
        causal_of_mem_chronologicalFuture_cauchy (D i).stronglyCausal (D i).achronal (D i).cauchy hxs_F hc_di
      have hmem_t₀ : c.curve t₀ ∈ range (emb i) := ⟨x₀, hx₀⟩
      exact ht₀.2 (by have h1 := hmem_F_iff.2 hx₀_F; rwa [he_emb_symm i hmem_t₀] at h1)
  have hP_causal {p q : M} (hq : q ∈ P) (hpq : T.Causal p q) : p ∈ P := by
    induction hpq using Relation.ReflTransGen.head_induction_on with
    | refl => exact hq
    | head hstep _ ih =>
      obtain ⟨c, hc⟩ := hstep
      obtain ⟨cr, hcr⟩ := reverseTime_piece_of_futureCausal c hc
      let B : Set ℝ := Icc cr.start cr.finish ∩ cr.curve ⁻¹' Pᶜ
      by_contra hp
      have hB_ne : B.Nonempty := ⟨cr.finish, ⟨cr.ordered.le, le_rfl⟩, by simpa [cr.finish_eq] using hp⟩
      have hcont : ContinuousOn cr.curve (Icc cr.start cr.finish) := fun t ht =>
        (cr.smooth t ht).continuousAt.continuousWithinAt
      have hB_cl : IsClosed B := hcont.preimage_isClosed_of_isClosed isClosed_Icc hP_open.isClosed_compl
      let t₀ := sInf B
      have ht₀ : t₀ ∈ B := hB_cl.csInf_mem hB_ne ⟨cr.start, fun _ ht => ht.1.1⟩
      have hst_lt : cr.start < t₀ := lt_of_le_of_ne ht₀.1.1 fun heq => ht₀.2 (by rwa [← heq, cr.start_eq])
      obtain ⟨i, x₀, hx₀⟩ := hcov_pt (cr.curve t₀)
      obtain ⟨δ, hδ_pos, hsub⟩ := exists_subpiece_in_open cr (hopen i).isOpen_range ht₀.1
        (hx₀ ▸ mem_range_self x₀)
      let s := max cr.start (t₀ - δ)
      have hs_lt : s < t₀ := max_lt hst_lt (by linarith)
      have hs_mem : s ∈ Icc cr.start cr.finish := ⟨le_max_left _ _, hs_lt.le.trans ht₀.1.2⟩
      have hs_P : cr.curve s ∈ P := by
        by_contra hn
        exact not_lt_of_ge (csInf_le ⟨cr.start, fun _ ht => ht.1.1⟩ (show s ∈ B from ⟨hs_mem, hn⟩)) hs_lt
      obtain ⟨c', hc's, hc'f, hc'v, hc'c⟩ := causal_piece_restrict cr hcr (le_max_left _ _) ht₀.1.2 hs_lt
      have hc'_in : ∀ t ∈ Icc c'.start c'.finish, c'.curve t ∈ (e i).target := fun t ht => by
        rw [he_tgt, hc'v]
        exact hsub t ⟨(le_max_left _ _).trans (hc's ▸ ht.1), (hc'f ▸ ht.2).trans ht₀.1.2⟩
          (by rw [abs_le]; constructor <;> linarith [le_max_right cr.start (t₀ - δ), hc's ▸ ht.1, hc'f ▸ ht.2])
      have hori_r : (reverseTime (D i).orient).Preserves (reverseTime T) (e i) := fun x hx => by
        change G.form _ (-T.field _) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e i) x (-((D i).orient.field x))) < 0
        simp only [map_neg, neg_apply]
        rw [neg_neg]
        exact hori i x hx
      have hc_di : (reverseTime (D i).orient).Causal ((e i).symm (cr.curve s)) ((e i).symm (cr.curve t₀)) :=
        pullback_piece_causal (hiso i) hori_r c' hc'c hc'_in
      have hxs_P : (e i).symm (cr.curve s) ∈ (reverseTime (D i).orient).chronologicalFuture (Ai i) := by
        rw [reverseTime_chronologicalFuture]
        apply hmem_P_iff.1
        have hmem_s : cr.curve s ∈ range (emb i) :=
          hsub s hs_mem (by rw [abs_le]; constructor <;> linarith [le_max_right cr.start (t₀ - δ)])
        rw [he_emb_symm i hmem_s]
        exact hs_P
      have hx₀_P : (e i).symm (cr.curve t₀) ∈ (D i).orient.chronologicalPast (Ai i) := by
        rw [← reverseTime_chronologicalFuture]
        exact causal_of_mem_chronologicalFuture_cauchy
          (reverseTime_stronglyCausal (D i).orient (D i).stronglyCausal)
          (reverseTime_achronal (D i).orient (D i).achronal)
          (reverseTime_isCauchyOn (D i).orient (D i).cauchy)
          hxs_P hc_di
      have hmem_t₀ : cr.curve t₀ ∈ range (emb i) := ⟨x₀, hx₀⟩
      exact ht₀.2 (by have h1 := hmem_P_iff.2 hx₀_P; rwa [he_emb_symm i hmem_t₀] at h1)
  -- 4. Achronality and Cauchy property of A
  have hF_of_A_chron {p q : M} (hp : p ∈ A) (hpq : T.Chronological p q) : q ∈ F := by
    have hstep_F {u v : M} (hu : u ∈ A) (c : SmoothCurvePiece 𝓘(ℝ, V) u v)
        (htim : ∀ t ∈ Icc c.start c.finish, T.FutureTimelikeAt (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t)) :
        v ∈ F := by
      obtain ⟨i, x₀, hx₀⟩ := hcov_pt u
      obtain ⟨δ, hδ_pos, hsub⟩ := exists_subpiece_in_open c (hopen i).isOpen_range ⟨le_rfl, c.ordered.le⟩
        (by rw [c.start_eq, ← hx₀]; exact mem_range_self x₀)
      let s := min c.finish (c.start + δ)
      have hlt : c.start < s := lt_min c.ordered (by linarith)
      let c' : SmoothCurvePiece 𝓘(ℝ, V) u (c.curve s) :=
        { start := c.start, finish := s, ordered := hlt, curve := c.curve
          start_eq := c.start_eq, finish_eq := rfl
          smooth := fun t ht => c.smooth t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ }
      have hc'_in : ∀ t ∈ Icc c'.start c'.finish, c'.curve t ∈ (e i).target := fun t ht => by
        rw [he_tgt]
        exact hsub t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
          (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, min_le_right c.finish (c.start + δ)])
      have hchr : (D i).orient.Chronological ((e i).symm u) ((e i).symm (c.curve s)) :=
        pullback_piece_chronological (hiso i) (hori i) c' (fun t ht => htim t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩) hc'_in
      have hu_Ai : (e i).symm u ∈ Ai i :=
        hmem_A_iff.1 (by rw [he_emb_symm i (hx₀ ▸ mem_range_self x₀)]; exact hu)
      have hs_F : c.curve s ∈ F := by
        have hmem_s : c.curve s ∈ range (emb i) := by
          rw [← he_tgt]; exact hc'_in c'.finish ⟨c'.ordered.le, le_rfl⟩
        have h1 := hmem_F_iff.2 ⟨(e i).symm u, hu_Ai, hchr⟩
        rwa [he_emb_symm i hmem_s] at h1
      by_cases hsf : s = c.finish
      · rw [← c.finish_eq, ← hsf]; exact hs_F
      · obtain ⟨cr, _, _, _, hcr⟩ := causal_piece_restrict c
          (fun t ht => ⟨⟨(htim t ht).1.le, (htim t ht).2.le⟩, fun hz => by
            have h1 := (htim t ht).1; rw [hz, map_zero] at h1; exact lt_irrefl 0 h1⟩)
          hlt.le le_rfl (lt_of_le_of_ne (min_le_left _ _) hsf)
        rw [← c.finish_eq]
        exact hF_causal hs_F (Relation.ReflTransGen.single ⟨cr, hcr⟩)
    have haux : ∀ {u v : M}, T.Chronological u v → u ∈ A → v ∈ F := by
      intro u v huv hu
      induction huv using Relation.TransGen.head_induction_on with
      | single hstep => obtain ⟨c, _, htim⟩ := hstep; exact hstep_F hu c htim
      | head hstep hrest _ => obtain ⟨c, _, htim⟩ := hstep; exact hF_causal (hstep_F hu c htim) (chronological_causal hrest)
    exact haux hpq hp
  have hA_achronal : CauchySplitting.Achronal T A := fun x hx y hy hxy =>
    disjoint_left.1 hdisj_AF hy (hF_of_A_chron hx hxy)
  have hA_cauchy : T.IsCauchyOn A univ := by
    refine ⟨subset_univ _, fun J hJ oJ ordJ γ hfutγ _ hfree => ?_⟩
    obtain ⟨r, hrJ, hrA⟩ := TimeOrientation.exists_hit_of_cauchy_cover T (fun i => range (emb i))
      (fun i => (hopen i).isOpen_range) A
      (fun i => by
        refine ⟨inter_subset_right, fun J₀ hJ₀ oJ₀ ordJ₀ γ₀ hfut₀ hmap₀ hfree₀ => ?_⟩
        let γ₁ : ℝ → (D i).M := (e i).symm ∘ γ₀
        have hγ₁_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ γ₁ J₀ :=
          (hiso i).inverse.1.comp hfut₀.1 fun t ht => by
            rw [OpenPartialHomeomorph.symm_source, he_tgt]; exact hmap₀ ht
        have hγ₁_fut : (D i).orient.IsFutureTimelikeCurveOn J₀ γ₁ := ⟨hγ₁_sm, fun t ht => by
          have hd_e := ((hiso i).inverse.1.contMDiffAt
            ((e i).symm.open_source.mem_nhds (by rw [OpenPartialHomeomorph.symm_source, he_tgt]; exact hmap₀ ht))).mdifferentiableAt (by simp)
          have hd_g := (hfut₀.1.contMDiffAt (oJ₀.mem_nhds ht)).mdifferentiableAt (by simp)
          have hch := mfderiv_comp_apply t hd_e hd_g ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)
          change (D i).orient.FutureTimelikeAt _ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ((e i).symm ∘ γ₀) t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t))
          rw [hch]
          exact localIsometry_maps_futureTimelike (hiso i).inverse ((hori i).inverse (hiso i))
            (by rw [OpenPartialHomeomorph.symm_source, he_tgt]; exact hmap₀ ht) (hfut₀.2 t ht)⟩
        have hγ₁_free : EndpointFreeOn γ₁ J₀ univ := by
          intro y _
          refine ⟨fun hlim => (hfree₀ (emb i y) (mem_range_self y)).1 ?_,
            fun hlim => (hfree₀ (emb i y) (mem_range_self y)).2 ?_⟩
          · exact ((hopen i).continuous.continuousAt.tendsto.comp hlim).congr
              (fun t => he_emb_symm i (hmap₀ t.2))
          · exact ((hopen i).continuous.continuousAt.tendsto.comp hlim).congr
              (fun t => he_emb_symm i (hmap₀ t.2))
        obtain ⟨r, ⟨hrJ, hrA⟩, huniq⟩ := (D i).cauchy.2 J₀ hJ₀ oJ₀ ordJ₀ γ₁ hγ₁_fut (fun _ _ => mem_univ _) hγ₁_free
        refine ⟨r, ⟨hrJ, by have h1 := hmem_A_iff.2 hrA; rwa [show γ₁ r = (e i).symm (γ₀ r) from rfl, he_emb_symm i (hmap₀ hrJ)] at h1, hmap₀ hrJ⟩,
          fun r' ⟨hr'J, hr'A, _⟩ => huniq r' ⟨hr'J, hmem_A_iff.1 (by change emb i ((e i).symm (γ₀ r')) ∈ A; rwa [he_emb_symm i (hmap₀ hr'J)])⟩⟩)
      hJ oJ ordJ hfutγ (fun _ _ => by rw [hcov]; exact mem_univ _) (by rwa [hcov])
    refine ⟨r, ⟨hrJ, hrA⟩, fun r' ⟨hr'J, hr'A⟩ => ?_⟩
    rcases lt_trichotomy r' r with hlt | rfl | hgt
    · let c : SmoothCurvePiece 𝓘(ℝ, V) (γ r') (γ r) :=
        { start := r', finish := r, ordered := hlt, curve := γ, start_eq := rfl, finish_eq := rfl
          smooth := fun t ht => hfutγ.1.contMDiffAt (oJ.mem_nhds (ordJ.out hr'J hrJ ht)) }
      exact (hA_achronal (γ r') hr'A (γ r) hrA (Relation.TransGen.single
        ⟨c, fun t ht => (c.smooth t ht).contMDiffWithinAt, fun t ht => hfutγ.2 t (ordJ.out hr'J hrJ ht)⟩)).elim
    · rfl
    · let c : SmoothCurvePiece 𝓘(ℝ, V) (γ r) (γ r') :=
        { start := r, finish := r', ordered := hgt, curve := γ, start_eq := rfl, finish_eq := rfl
          smooth := fun t ht => hfutγ.1.contMDiffAt (oJ.mem_nhds (ordJ.out hrJ hr'J ht)) }
      exact (hA_achronal (γ r) hrA (γ r') hr'A (Relation.TransGen.single
        ⟨c, fun t ht => (c.smooth t ht).contMDiffWithinAt, fun t ht => hfutγ.2 t (ordJ.out hrJ hr'J ht)⟩)).elim
  -- 5. Causal future/past containment in F ∪ A / P ∪ A
  have hFA_of_causal {p q : M} (hp : p ∈ F ∪ A) (hpq : T.Causal p q) : q ∈ F ∪ A := by
    rcases hcov_FAP q with hqF | hqA | hqP
    · exact Or.inl hqF
    · exact Or.inr hqA
    · have hpP := hP_causal hqP hpq
      rcases hp with hpF | hpA
      · exact (disjoint_left.1 hdisj_FP hpF hpP).elim
      · exact (disjoint_left.1 hdisj_AP hpA hpP).elim
  have hPA_of_causal {p q : M} (hq : q ∈ P ∪ A) (hpq : T.Causal p q) : p ∈ P ∪ A := by
    rcases hcov_FAP p with hpF | hpA | hpP
    · have hqF := hF_causal hpF hpq
      rcases hq with hqP | hqA
      · exact (disjoint_left.1 hdisj_FP hqF hqP).elim
      · exact (disjoint_left.1 hdisj_AF hqA hqF).elim
    · exact Or.inr hpA
    · exact Or.inl hpP
  -- 6. Localization of J⁻(emb i q) ∩ (F ∪ A) and J⁺(emb j p) ∩ (P ∪ A)
  have hloc_past (i : ι) (q : (D i).M) {y : M}
      (hyFA : y ∈ F ∪ A) (hyq : T.Causal y (emb i q)) :
      y ∈ emb i '' ((D i).orient.causalPast {q} ∩ (D i).orient.causalFuture (Ai i)) := by
    let K : Set M := emb i '' ((D i).orient.causalPast {q} ∩ (D i).orient.causalFuture (Ai i))
    have hK_cl : IsClosed K :=
      ((isCompact_causalPast_inter_cauchyFuture (D i).orient (D i).stronglyCausal (D i).compactDiamonds
        (D i).achronal (D i).cauchy q).image (hopen i).continuous).isClosed
    have hK_sub : K ⊆ range (emb i) := by rintro _ ⟨x, _, rfl⟩; exact mem_range_self x
    have hstep_back : ∀ {u v : M}, T.Causal u v → u ∈ F ∪ A → v ∈ K → u ∈ K := by
      intro u v huv huFA hvK
      induction huv with
      | refl => exact hvK
      | tail hprev hstep ih =>
        obtain ⟨c, hc⟩ := hstep
        have hwFA : _ ∈ F ∪ A := hFA_of_causal huFA hprev
        let Sgood : Set ℝ := Icc c.start c.finish ∩ c.curve ⁻¹' K
        have hS_ne : Sgood.Nonempty := ⟨c.finish, ⟨c.ordered.le, le_rfl⟩, by simpa [c.finish_eq] using hvK⟩
        have hcont : ContinuousOn c.curve (Icc c.start c.finish) := fun t ht =>
          (c.smooth t ht).continuousAt.continuousWithinAt
        have hS_cl : IsClosed Sgood := hcont.preimage_isClosed_of_isClosed isClosed_Icc hK_cl
        let t₀ := sInf Sgood
        have ht₀ : t₀ ∈ Sgood := hS_cl.csInf_mem hS_ne ⟨c.start, fun _ ht => ht.1.1⟩
        have ht₀_eq : t₀ = c.start := by
          by_contra hne
          have hst_lt : c.start < t₀ := lt_of_le_of_ne ht₀.1.1 (Ne.symm hne)
          obtain ⟨δ, hδ_pos, hsub⟩ := exists_subpiece_in_open c (hopen i).isOpen_range ht₀.1 (hK_sub ht₀.2)
          let s := max c.start (t₀ - δ)
          have hs_lt : s < t₀ := max_lt hst_lt (by linarith)
          obtain ⟨c', hc's, hc'f, hc'v, hc'c⟩ := causal_piece_restrict c hc (le_max_left _ _) ht₀.1.2 hs_lt
          have hc'_in : ∀ t ∈ Icc c'.start c'.finish, c'.curve t ∈ (e i).target := fun t ht => by
            rw [he_tgt, hc'v]
            exact hsub t ⟨(le_max_left _ _).trans (hc's ▸ ht.1), (hc'f ▸ ht.2).trans ht₀.1.2⟩
              (by rw [abs_le]; constructor <;> linarith [le_max_right c.start (t₀ - δ), hc's ▸ ht.1, hc'f ▸ ht.2])
          have hc_di : (D i).orient.Causal ((e i).symm (c.curve s)) ((e i).symm (c.curve t₀)) :=
            pullback_piece_causal (hiso i) (hori i) c' hc'c hc'_in
          obtain ⟨xt₀, ⟨⟨wq, hwq, hxt₀_q⟩, _⟩, hxt₀_eq⟩ := ht₀.2
          rw [mem_singleton_iff] at hwq; subst wq
          have hxs_q : (e i).symm (c.curve s) ∈ (D i).orient.causalPast {q} :=
            ⟨q, rfl, hc_di.trans (by rw [← hxt₀_eq, he_symm_emb]; exact hxt₀_q)⟩
          have hs_FA : c.curve s ∈ F ∪ A := by
            by_cases hsc : s = c.start
            · rwa [hsc, c.start_eq]
            · obtain ⟨c1, _, _, _, hc1⟩ := causal_piece_restrict c hc le_rfl (hs_lt.le.trans ht₀.1.2)
                (lt_of_le_of_ne (le_max_left _ _) (Ne.symm hsc))
              have hcs : T.Causal (c.curve c.start) (c.curve s) := Relation.ReflTransGen.single ⟨c1, hc1⟩
              exact hFA_of_causal hwFA (by rwa [c.start_eq] at hcs)
          have hxs_FA : (e i).symm (c.curve s) ∈ (D i).orient.causalFuture (Ai i) := by
            rcases mem_or_chronological_of_cauchy (D i).stronglyCausal (D i).cauchy ((e i).symm (c.curve s)) with hA' | hF' | hP'
            · exact (causalFuture_eq_union_chronologicalFuture (D i).stronglyCausal (D i).achronal (D i).cauchy).symm ▸ Or.inl hA'
            · exact (causalFuture_eq_union_chronologicalFuture (D i).stronglyCausal (D i).achronal (D i).cauchy).symm ▸ Or.inr hF'
            · have hsP : c.curve s ∈ P := by
                have hmem_s : c.curve s ∈ range (emb i) :=
                  hsub s ⟨le_max_left _ _, hs_lt.le.trans ht₀.1.2⟩
                    (by rw [abs_le]; constructor <;> linarith [le_max_right c.start (t₀ - δ)])
                have h1 := hmem_P_iff.2 hP'
                rwa [he_emb_symm i hmem_s] at h1
              rcases hs_FA with hsF | hsA
              · exact (disjoint_left.1 hdisj_FP hsF hsP).elim
              · exact (disjoint_left.1 hdisj_AP hsA hsP).elim
          have hs_good : s ∈ Sgood :=
            ⟨⟨le_max_left _ _, hs_lt.le.trans ht₀.1.2⟩,
              ⟨(e i).symm (c.curve s), ⟨hxs_q, hxs_FA⟩, he_emb_symm i (hsub s ⟨le_max_left _ _, hs_lt.le.trans ht₀.1.2⟩ (by rw [abs_le]; constructor <;> linarith [le_max_right c.start (t₀ - δ)]))⟩⟩
          exact not_lt_of_ge (csInf_le ⟨c.start, fun _ ht => ht.1.1⟩ hs_good) hs_lt
        exact ih (by have : c.curve t₀ ∈ K := ht₀.2; rwa [ht₀_eq, c.start_eq] at this)
    have hqFA : emb i q ∈ F ∪ A := hFA_of_causal hyFA hyq
    have hqK : emb i q ∈ K :=
      ⟨q, ⟨⟨q, rfl, .refl⟩, by
        rcases mem_or_chronological_of_cauchy (D i).stronglyCausal (D i).cauchy q with hA' | hF' | hP'
        · exact (causalFuture_eq_union_chronologicalFuture (D i).stronglyCausal (D i).achronal (D i).cauchy).symm ▸ Or.inl hA'
        · exact (causalFuture_eq_union_chronologicalFuture (D i).stronglyCausal (D i).achronal (D i).cauchy).symm ▸ Or.inr hF'
        · rcases hqFA with hqF | hqA
          · exact (disjoint_left.1 hdisj_FP hqF (hmem_P_iff.2 hP')).elim
          · exact (disjoint_left.1 hdisj_AP hqA (hmem_P_iff.2 hP')).elim⟩, rfl⟩
    exact hstep_back hyq hyFA hqK
  have hloc_future (j : ι) (p : (D j).M) {y : M}
      (hyPA : y ∈ P ∪ A) (hpy : T.Causal (emb j p) y) :
      y ∈ emb j '' ((D j).orient.causalFuture {p} ∩ (D j).orient.causalPast (Ai j)) := by
    let K : Set M := emb j '' ((D j).orient.causalFuture {p} ∩ (D j).orient.causalPast (Ai j))
    have hK_cl : IsClosed K :=
      ((isCompact_causalFuture_inter_cauchyPast (D j).orient (D j).stronglyCausal (D j).compactDiamonds
        (D j).achronal (D j).cauchy p).image (hopen j).continuous).isClosed
    have hK_sub : K ⊆ range (emb j) := by rintro _ ⟨x, _, rfl⟩; exact mem_range_self x
    have hori_r : (reverseTime (D j).orient).Preserves (reverseTime T) (e j) := fun x hx => by
      change G.form _ (-T.field _) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e j) x (-((D j).orient.field x))) < 0
      simp only [map_neg, neg_apply]
      rw [neg_neg]
      exact hori j x hx
    have hstep_fwd : ∀ {u v : M}, T.Causal u v → v ∈ P ∪ A → u ∈ K → v ∈ K := by
      intro u v huv hvPA huK
      induction huv using Relation.ReflTransGen.head_induction_on with
      | refl => exact huK
      | head hstep hrest ih =>
        obtain ⟨c, hc⟩ := hstep
        obtain ⟨cr, hcr⟩ := reverseTime_piece_of_futureCausal c hc
        have hwPA : _ ∈ P ∪ A := hPA_of_causal hvPA hrest
        let Sgood : Set ℝ := Icc cr.start cr.finish ∩ cr.curve ⁻¹' K
        have hS_ne : Sgood.Nonempty := ⟨cr.finish, ⟨cr.ordered.le, le_rfl⟩, by simpa [cr.finish_eq] using huK⟩
        have hcont : ContinuousOn cr.curve (Icc cr.start cr.finish) := fun t ht =>
          (cr.smooth t ht).continuousAt.continuousWithinAt
        have hS_cl : IsClosed Sgood := hcont.preimage_isClosed_of_isClosed isClosed_Icc hK_cl
        let t₀ := sInf Sgood
        have ht₀ : t₀ ∈ Sgood := hS_cl.csInf_mem hS_ne ⟨cr.start, fun _ ht => ht.1.1⟩
        have ht₀_eq : t₀ = cr.start := by
          by_contra hne
          have hst_lt : cr.start < t₀ := lt_of_le_of_ne ht₀.1.1 (Ne.symm hne)
          obtain ⟨δ, hδ_pos, hsub⟩ := exists_subpiece_in_open cr (hopen j).isOpen_range ht₀.1 (hK_sub ht₀.2)
          let s := max cr.start (t₀ - δ)
          have hs_lt : s < t₀ := max_lt hst_lt (by linarith)
          obtain ⟨c', hc's, hc'f, hc'v, hc'c⟩ := causal_piece_restrict cr hcr (le_max_left _ _) ht₀.1.2 hs_lt
          have hc'_in : ∀ t ∈ Icc c'.start c'.finish, c'.curve t ∈ (e j).target := fun t ht => by
            rw [he_tgt, hc'v]
            exact hsub t ⟨(le_max_left _ _).trans (hc's ▸ ht.1), (hc'f ▸ ht.2).trans ht₀.1.2⟩
              (by rw [abs_le]; constructor <;> linarith [le_max_right cr.start (t₀ - δ), hc's ▸ ht.1, hc'f ▸ ht.2])
          have hc_di : (D j).orient.Causal ((e j).symm (cr.curve t₀)) ((e j).symm (cr.curve s)) :=
            (reverseTime_causal (D j).orient).1 (pullback_piece_causal (hiso j) hori_r c' hc'c hc'_in)
          obtain ⟨xt₀, ⟨⟨wp, hwp, hxt₀_p⟩, _⟩, hxt₀_eq⟩ := ht₀.2
          rw [mem_singleton_iff] at hwp; subst wp
          have hxs_p : (e j).symm (cr.curve s) ∈ (D j).orient.causalFuture {p} :=
            ⟨p, rfl, (by rw [← hxt₀_eq, he_symm_emb]; exact hxt₀_p : (D j).orient.Causal p _).trans hc_di⟩
          have hs_PA : cr.curve s ∈ P ∪ A := by
            by_cases hsc : s = cr.start
            · rwa [hsc, cr.start_eq]
            · obtain ⟨c1, _, _, _, hc1⟩ := causal_piece_restrict cr hcr le_rfl (hs_lt.le.trans ht₀.1.2)
                (lt_of_le_of_ne (le_max_left _ _) (Ne.symm hsc))
              have hcs : (reverseTime T).Causal (cr.curve cr.start) (cr.curve s) := Relation.ReflTransGen.single ⟨c1, hc1⟩
              exact hPA_of_causal hwPA ((reverseTime_causal T).1 (by rwa [cr.start_eq] at hcs))
          have hxs_PA : (e j).symm (cr.curve s) ∈ (D j).orient.causalPast (Ai j) := by
            rcases mem_or_chronological_of_cauchy (D j).stronglyCausal (D j).cauchy ((e j).symm (cr.curve s)) with hA' | hF' | hP'
            · exact (causalPast_eq_union_chronologicalPast (D j).stronglyCausal (D j).achronal (D j).cauchy).symm ▸ Or.inl hA'
            · have hsF : cr.curve s ∈ F := by
                have hmem_s : cr.curve s ∈ range (emb j) :=
                  hsub s ⟨le_max_left _ _, hs_lt.le.trans ht₀.1.2⟩
                    (by rw [abs_le]; constructor <;> linarith [le_max_right cr.start (t₀ - δ)])
                have h1 := hmem_F_iff.2 hF'
                rwa [he_emb_symm j hmem_s] at h1
              rcases hs_PA with hsP | hsA
              · exact (disjoint_left.1 hdisj_FP hsF hsP).elim
              · exact (disjoint_left.1 hdisj_AF hsA hsF).elim
            · exact (causalPast_eq_union_chronologicalPast (D j).stronglyCausal (D j).achronal (D j).cauchy).symm ▸ Or.inr hP'
          have hs_good : s ∈ Sgood :=
            ⟨⟨le_max_left _ _, hs_lt.le.trans ht₀.1.2⟩,
              ⟨(e j).symm (cr.curve s), ⟨hxs_p, hxs_PA⟩, he_emb_symm j (hsub s ⟨le_max_left _ _, hs_lt.le.trans ht₀.1.2⟩ (by rw [abs_le]; constructor <;> linarith [le_max_right cr.start (t₀ - δ)]))⟩⟩
          exact not_lt_of_ge (csInf_le ⟨cr.start, fun _ ht => ht.1.1⟩ hs_good) hs_lt
        exact ih (by have : cr.curve t₀ ∈ K := ht₀.2; rwa [ht₀_eq, cr.start_eq] at this)
    have hpPA : emb j p ∈ P ∪ A := hPA_of_causal hyPA hpy
    have hpK : emb j p ∈ K :=
      ⟨p, ⟨⟨p, rfl, .refl⟩, by
        rcases mem_or_chronological_of_cauchy (D j).stronglyCausal (D j).cauchy p with hA' | hF' | hP'
        · exact (causalPast_eq_union_chronologicalPast (D j).stronglyCausal (D j).achronal (D j).cauchy).symm ▸ Or.inl hA'
        · rcases hpPA with hpP | hpA
          · exact (disjoint_left.1 hdisj_FP (hmem_F_iff.2 hF') hpP).elim
          · exact (disjoint_left.1 hdisj_AF hpA (hmem_F_iff.2 hF')).elim
        · exact (causalPast_eq_union_chronologicalPast (D j).stronglyCausal (D j).achronal (D j).cauchy).symm ▸ Or.inr hP'⟩, rfl⟩
    exact hstep_fwd hpy hyPA hpK
  -- 7. Strong causality
  have hstrong : T.StronglyCausal := by
    intro x W oW hxW
    obtain ⟨i, x₀, rfl⟩ := hcov_pt x
    let W₀ : Set (D i).M := emb i ⁻¹' (W ∩ range (emb i))
    have oW₀ : IsOpen W₀ := (oW.inter (hopen i).isOpen_range).preimage (hopen i).continuous
    have hx₀W : x₀ ∈ W₀ := ⟨hxW, mem_range_self x₀⟩
    rcases hcov_FAP (emb i x₀) with hxF | hxA | hxP
    · let W₁ := W₀ ∩ (D i).orient.chronologicalFuture (Ai i)
      obtain ⟨V₀, oV₀, hx₀V₀, hV₀W₁, hcap⟩ := (D i).stronglyCausal x₀ W₁
        (oW₀.inter (TimeOrientation.isOpen_chronologicalFuture (D i).orient (Ai i))) ⟨hx₀W, hmem_F_iff.1 hxF⟩
      refine ⟨emb i '' V₀, (hopen i).isOpenMap _ oV₀, ⟨x₀, hx₀V₀, rfl⟩,
        fun _ ⟨y, hy, hy_eq⟩ => hy_eq ▸ (hV₀W₁ hy).1.1, fun {u v} hu hv C => ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := hu
      obtain ⟨b₀, hb₀, rfl⟩ := hv
      have hC_in : C.image ⊆ (e i).target := fun z hz => by
        rw [he_tgt]
        obtain ⟨haz, hzb⟩ := causal_of_mem_causalChain_image C hz
        have hzF : z ∈ F := hF_causal (hmem_F_iff.2 (hV₀W₁ ha₀).2) haz
        obtain ⟨z₀, _, rfl⟩ := hloc_past i b₀ (Or.inl hzF) hzb
        exact mem_range_self z₀
      obtain ⟨Q, hQ_img⟩ := pullback_causalChain (hiso i) (hori i) C hC_in
      have hQ_sub := hcap (by rwa [he_symm_emb]) (by rwa [he_symm_emb]) Q
      intro z hz
      have hmem : (e i).symm z ∈ Q.image := hQ_img ▸ ⟨z, hz, rfl⟩
      have h1 : emb i ((e i).symm z) ∈ W ∩ range (emb i) := (hQ_sub hmem).1
      rw [he_emb_symm i (he_tgt i ▸ hC_in hz)] at h1
      exact h1.1
    · obtain ⟨V₁, oV₁, hx₀V₁, hV₁W₀, hcap⟩ := (D i).stronglyCausal x₀ W₀ oW₀ hx₀W
      have hcl_fut : x₀ ∈ closure ((D i).orient.chronologicalFuture {x₀}) := by
        have h := (TimeOrientation.self_mem_closure_chronological (D i).orient x₀).1
        have heq : {q | (D i).orient.Chronological x₀ q} = (D i).orient.chronologicalFuture {x₀} := by
          ext q; simp [TimeOrientation.chronologicalFuture]
        rwa [heq] at h
      have hcl_past : x₀ ∈ closure ((D i).orient.chronologicalPast {x₀}) := by
        have h := (TimeOrientation.self_mem_closure_chronological (reverseTime (D i).orient) x₀).1
        have heq : {q | (reverseTime (D i).orient).Chronological x₀ q} = (D i).orient.chronologicalPast {x₀} := by
          ext q; simp [reverseTime_chronological, TimeOrientation.chronologicalPast]
        rwa [heq] at h
      obtain ⟨qPos, hqPos_V, wp, hwp, hqPos_chr⟩ := mem_closure_iff.1 hcl_fut V₁ oV₁ hx₀V₁
      obtain ⟨qNeg, hqNeg_V, wn, hwn, hqNeg_chr⟩ := mem_closure_iff.1 hcl_past V₁ oV₁ hx₀V₁
      rw [mem_singleton_iff] at hwp hwn
      subst wp; subst wn
      have h1_sub : ∀ {x₁ x₂ x₃ : (D i).M} (A' : (D i).orient.CausalChainWithin univ x₁ x₂)
          (B' : (D i).orient.CausalChainWithin univ x₂ x₃), A'.image ⊆ (causalChainAppend A' B').image := by
        intro x₁ x₂ x₃ A' B'; induction B' with
        | nil _ => exact Subset.rfl
        | snoc _ _ _ _ ih =>
          intro w hw; dsimp only [causalChainAppend]; rw [TimeOrientation.CausalChainWithin.image.eq_2]; exact Or.inl (ih hw)
      let V₀ : Set (D i).M := (D i).orient.chronologicalFuture {qNeg} ∩ (D i).orient.chronologicalPast {qPos}
      have oV₀ : IsOpen V₀ := (TimeOrientation.isOpen_chronologicalFuture (D i).orient {qNeg}).inter (TimeOrientation.isOpen_chronologicalPast (D i).orient {qPos})
      have hx₀V₀ : x₀ ∈ V₀ := ⟨⟨qNeg, rfl, hqNeg_chr⟩, ⟨qPos, rfl, hqPos_chr⟩⟩
      refine ⟨emb i '' V₀, (hopen i).isOpenMap _ oV₀, ⟨x₀, hx₀V₀, rfl⟩, ?_, fun {u v} hu hv C => ?_⟩
      · rintro _ ⟨y, ⟨⟨_, rfl, h1⟩, ⟨_, rfl, h2⟩⟩, rfl⟩
        obtain ⟨Q1⟩ := causalChain_of_causal (chronological_causal h1)
        obtain ⟨Q2⟩ := causalChain_of_causal (chronological_causal h2)
        exact (hcap hqNeg_V hqPos_V (causalChainAppend Q1 Q2) (h1_sub Q1 Q2 (causalChain_finish_mem_image Q1))).1
      · obtain ⟨a₀, ⟨⟨wa1, hwa1, ha1⟩, ⟨wa2, hwa2, ha2⟩⟩, rfl⟩ := hu
        obtain ⟨b₀, ⟨⟨wb1, hwb1, hb1⟩, ⟨wb2, hwb2, hb2⟩⟩, rfl⟩ := hv
        rw [mem_singleton_iff] at hwa1 hwa2 hwb1 hwb2
        subst wa1; subst wa2; subst wb1; subst wb2
        have hC_in : C.image ⊆ (e i).target := fun z hz => by
          rw [he_tgt]
          obtain ⟨haz, hzb⟩ := causal_of_mem_causalChain_image C hz
          rcases hcov_FAP z with hzF | hzA | hzP
          · have hzq : T.Causal z (emb i qPos) :=
              hzb.trans (push_causal_of_source_univ (hiso i) (hori i) (he_src i) (chronological_causal hb2))
            obtain ⟨z₀, _, rfl⟩ := hloc_past i qPos (Or.inl hzF) (by simpa [he_coe] using hzq)
            exact mem_range_self z₀
          · have hzq : T.Causal z (emb i qPos) :=
              hzb.trans (push_causal_of_source_univ (hiso i) (hori i) (he_src i) (chronological_causal hb2))
            obtain ⟨z₀, _, rfl⟩ := hloc_past i qPos (Or.inr hzA) (by simpa [he_coe] using hzq)
            exact mem_range_self z₀
          · have hqz : T.Causal (emb i qNeg) z :=
              (push_causal_of_source_univ (hiso i) (hori i) (he_src i) (chronological_causal ha1)).trans haz
            obtain ⟨z₀, _, rfl⟩ := hloc_future i qNeg (Or.inl hzP) (by simpa [he_coe] using hqz)
            exact mem_range_self z₀
        obtain ⟨Q, hQ_img⟩ := pullback_causalChain (hiso i) (hori i) C hC_in
        have hQ_eq_cast : ∀ {a₁ b₁ a₂ b₂ : (D i).M} (ha : a₁ = a₂) (hb : b₁ = b₂)
            (R : (D i).orient.CausalChainWithin univ a₁ b₁),
            ∃ R' : (D i).orient.CausalChainWithin univ a₂ b₂, R'.image = R.image := by
          rintro _ _ _ _ rfl rfl R; exact ⟨R, rfl⟩
        obtain ⟨Q', hQ'_img⟩ := hQ_eq_cast (he_symm_emb i a₀) (he_symm_emb i b₀) Q
        obtain ⟨Q1⟩ := causalChain_of_causal (chronological_causal ha1)
        obtain ⟨Q2⟩ := causalChain_of_causal (chronological_causal hb2)
        have hQ_all : (causalChainAppend (causalChainAppend Q1 Q') Q2).image ⊆ W₀ :=
          hcap hqNeg_V hqPos_V _
        have hQ_sub_big : Q'.image ⊆ (causalChainAppend (causalChainAppend Q1 Q') Q2).image := by
          have h2 : ∀ {x₁ x₂ x₃ : (D i).M} (A' : (D i).orient.CausalChainWithin univ x₁ x₂)
              (B' : (D i).orient.CausalChainWithin univ x₂ x₃), B'.image ⊆ (causalChainAppend A' B').image := by
            intro x₁ x₂ x₃ A' B'; induction B' with
            | nil _ =>
              intro w hw
              simp only [TimeOrientation.CausalChainWithin.image, mem_singleton_iff] at hw
              subst hw; exact causalChain_finish_mem_image A'
            | snoc prev' c' _ _ ih =>
              intro w hw
              dsimp only [causalChainAppend]
              rw [TimeOrientation.CausalChainWithin.image.eq_2] at hw ⊢
              rcases hw with hw1 | hw2
              · exact Or.inl (ih hw1)
              · exact Or.inr hw2
          exact (h2 Q1 Q').trans (h1_sub _ Q2)
        intro z hz
        have hmem : (e i).symm z ∈ Q'.image := hQ'_img ▸ hQ_img ▸ ⟨z, hz, rfl⟩
        have h1 : emb i ((e i).symm z) ∈ W ∩ range (emb i) := hQ_all (hQ_sub_big hmem)
        rw [he_emb_symm i (he_tgt i ▸ hC_in hz)] at h1
        exact h1.1
    · let W₁ := W₀ ∩ (D i).orient.chronologicalPast (Ai i)
      obtain ⟨V₀, oV₀, hx₀V₀, hV₀W₁, hcap⟩ := (D i).stronglyCausal x₀ W₁
        (oW₀.inter (TimeOrientation.isOpen_chronologicalPast (D i).orient (Ai i))) ⟨hx₀W, hmem_P_iff.1 hxP⟩
      refine ⟨emb i '' V₀, (hopen i).isOpenMap _ oV₀, ⟨x₀, hx₀V₀, rfl⟩,
        fun _ ⟨y, hy, hy_eq⟩ => hy_eq ▸ (hV₀W₁ hy).1.1, fun {u v} hu hv C => ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := hu
      obtain ⟨b₀, hb₀, rfl⟩ := hv
      have hC_in : C.image ⊆ (e i).target := fun z hz => by
        rw [he_tgt]
        obtain ⟨haz, hzb⟩ := causal_of_mem_causalChain_image C hz
        have hzP : z ∈ P := hP_causal (hmem_P_iff.2 (hV₀W₁ hb₀).2) hzb
        obtain ⟨z₀, _, rfl⟩ := hloc_future i a₀ (Or.inl hzP) haz
        exact mem_range_self z₀
      obtain ⟨Q, hQ_img⟩ := pullback_causalChain (hiso i) (hori i) C hC_in
      have hQ_sub := hcap (by rwa [he_symm_emb]) (by rwa [he_symm_emb]) Q
      intro z hz
      have hmem : (e i).symm z ∈ Q.image := hQ_img ▸ ⟨z, hz, rfl⟩
      have h1 : emb i ((e i).symm z) ∈ W ∩ range (emb i) := (hQ_sub hmem).1
      rw [he_emb_symm i (he_tgt i ▸ hC_in hz)] at h1
      exact h1.1
  -- 8. Compact causal diamonds
  have hcompact : ∀ p q : M, IsCompact (T.causalDiamond p q) := by
    intro p q
    by_cases hne : (T.causalDiamond p q).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.1 hne]; exact isCompact_empty
    obtain ⟨w, hpw, hwq⟩ := hne
    have hpq : T.Causal p q := hpw.trans hwq
    have hpull_causal {i : ι} {x₀ y₀ : (D i).M} (hxy : T.Causal (emb i x₀) (emb i y₀))
        (hsub : ∀ z : M, T.Causal (emb i x₀) z → T.Causal z (emb i y₀) → z ∈ range (emb i)) :
        (D i).orient.Causal x₀ y₀ := by
      obtain ⟨C⟩ := causalChain_of_causal hxy
      have hin : C.image ⊆ (e i).target := fun z hz => by
        rw [he_tgt]; obtain ⟨h1, h2⟩ := causal_of_mem_causalChain_image C hz; exact hsub z h1 h2
      obtain ⟨Q, _⟩ := pullback_causalChain (hiso i) (hori i) C hin
      have h := Q.ambient_causal
      rwa [he_symm_emb, he_symm_emb] at h
    have hdiam_FA (hpFA : p ∈ F ∪ A) : IsCompact (T.causalDiamond p q) := by
      obtain ⟨i, q₀, rfl⟩ := hcov_pt q
      obtain ⟨p₀, _, rfl⟩ := hloc_past i q₀ hpFA hpq
      have heq : T.causalDiamond (emb i p₀) (emb i q₀) = emb i '' (D i).orient.causalDiamond p₀ q₀ := by
        ext z; constructor
        · rintro ⟨hpz, hzq⟩
          have hzFA : z ∈ F ∪ A := hFA_of_causal hpFA hpz
          obtain ⟨z₀, _, rfl⟩ := hloc_past i q₀ hzFA hzq
          refine ⟨z₀, ⟨?_, ?_⟩, rfl⟩
          · exact hpull_causal hpz fun u hpu huz => by
              obtain ⟨u₀, _, rfl⟩ := hloc_past i q₀ (hFA_of_causal hpFA hpu) (huz.trans hzq)
              exact mem_range_self u₀
          · exact hpull_causal hzq fun u hzu huq => by
              obtain ⟨u₀, _, rfl⟩ := hloc_past i q₀ (hFA_of_causal hzFA hzu) huq
              exact mem_range_self u₀
        · rintro ⟨z₀, ⟨hpz, hzq⟩, rfl⟩
          exact ⟨by simpa [he_coe] using push_causal_of_source_univ (hiso i) (hori i) (he_src i) hpz,
            by simpa [he_coe] using push_causal_of_source_univ (hiso i) (hori i) (he_src i) hzq⟩
      rw [heq]; exact ((D i).compactDiamonds p₀ q₀).image (hopen i).continuous
    have hdiam_PA (hqPA : q ∈ P ∪ A) : IsCompact (T.causalDiamond p q) := by
      obtain ⟨j, p₀, rfl⟩ := hcov_pt p
      obtain ⟨q₀, _, rfl⟩ := hloc_future j p₀ hqPA hpq
      have heq : T.causalDiamond (emb j p₀) (emb j q₀) = emb j '' (D j).orient.causalDiamond p₀ q₀ := by
        ext z; constructor
        · rintro ⟨hpz, hzq⟩
          have hzPA : z ∈ P ∪ A := hPA_of_causal hqPA hzq
          obtain ⟨z₀, _, rfl⟩ := hloc_future j p₀ hzPA hpz
          refine ⟨z₀, ⟨?_, ?_⟩, rfl⟩
          · exact hpull_causal hpz fun u hpu huz => by
              obtain ⟨u₀, _, rfl⟩ := hloc_future j p₀ (hPA_of_causal hzPA huz) hpu
              exact mem_range_self u₀
          · exact hpull_causal hzq fun u hzu huq => by
              obtain ⟨u₀, _, rfl⟩ := hloc_future j p₀ (hPA_of_causal hqPA huq) (hpz.trans hzu)
              exact mem_range_self u₀
        · rintro ⟨z₀, ⟨hpz, hzq⟩, rfl⟩
          exact ⟨by simpa [he_coe] using push_causal_of_source_univ (hiso j) (hori j) (he_src j) hpz,
            by simpa [he_coe] using push_causal_of_source_univ (hiso j) (hori j) (he_src j) hzq⟩
      rw [heq]; exact ((D j).compactDiamonds p₀ q₀).image (hopen j).continuous
    rcases hcov_FAP p with hpF | hpA | hpP
    · exact hdiam_FA (Or.inl hpF)
    · exact hdiam_FA (Or.inr hpA)
    · rcases hcov_FAP q with hqF | hqA | hqP
      · obtain ⟨i, q₀, rfl⟩ := hcov_pt q
        obtain ⟨j, p₀, rfl⟩ := hcov_pt p
        let K_A_fut : Set M := emb j '' ((D j).orient.causalFuture {p₀} ∩ Ai j)
        have hKA_fut_cl : IsClosed K_A_fut :=
          ((isCompact_causalFuture_inter_cauchy (D j).orient (D j).stronglyCausal (D j).compactDiamonds
            (D j).achronal (D j).cauchy p₀).image (hopen j).continuous).isClosed
        let K₁ : Set (D i).M := (D i).orient.causalPast {q₀} ∩ (D i).orient.causalFuture (Ai i)
        have hK₁_cpt : IsCompact K₁ :=
          isCompact_causalPast_inter_cauchyFuture (D i).orient (D i).stronglyCausal (D i).compactDiamonds
            (D i).achronal (D i).cauchy q₀
        let K₁A : Set (D i).M := ((D i).orient.causalPast {q₀} ∩ Ai i) ∩ emb i ⁻¹' K_A_fut
        have hK₁A_cpt : IsCompact K₁A :=
          (isCompact_causalPast_inter_cauchy (D i).orient (D i).stronglyCausal (D i).compactDiamonds
            (D i).achronal (D i).cauchy q₀).inter_right (hKA_fut_cl.preimage (hopen i).continuous)
        have hR₁_cl : IsClosed {z : (D i).M × (D i).M | (D i).orient.Causal z.1 z.2} :=
          GeodesicExponential.globallyHyperbolic_isClosed_causal (D i).stronglyCausal (D i).compactDiamonds
        have hup_cpt : IsCompact (emb i '' (Prod.snd '' ((K₁A ×ˢ K₁) ∩ {z | (D i).orient.Causal z.1 z.2}))) :=
          (((hK₁A_cpt.prod hK₁_cpt).inter_right hR₁_cl).image continuous_snd).image (hopen i).continuous
        have hup_eq : T.causalDiamond (emb j p₀) (emb i q₀) ∩ (F ∪ A) =
            emb i '' (Prod.snd '' ((K₁A ×ˢ K₁) ∩ {z | (D i).orient.Causal z.1 z.2})) := by
          ext x; constructor
          · rintro ⟨⟨hpx, hxq⟩, hxFA⟩
            obtain ⟨C⟩ := causalChain_of_causal hpx
            obtain ⟨y, hyC, hyA⟩ := causalChain_hits_boundary hF_open hP_open hcov_FAP hdisj_AP hdisj_FP hpP hxFA C
            obtain ⟨hpy, hyx⟩ := causal_of_mem_causalChain_image C hyC
            obtain ⟨x₀, hx₀, rfl⟩ := hloc_past i q₀ hxFA hxq
            obtain ⟨y₀, ⟨hy₀_q, _⟩, rfl⟩ := hloc_past i q₀ (Or.inr hyA) (hyx.trans hxq)
            have hy₀_KA : y₀ ∈ K₁A := ⟨⟨hy₀_q, hmem_A_iff.1 hyA⟩, by
              obtain ⟨y', hy', hy'eq⟩ := hloc_future j p₀ (Or.inr hyA) hpy
              exact ⟨y', ⟨hy'.1, hmem_A_iff.1 (hy'eq ▸ hyA)⟩, hy'eq⟩⟩
            have hyx_di : (D i).orient.Causal y₀ x₀ := hpull_causal hyx fun u hyu hux => by
              obtain ⟨u₀, _, rfl⟩ := hloc_past i q₀ (hFA_of_causal (Or.inr hyA) hyu) (hux.trans hxq)
              exact mem_range_self u₀
            exact ⟨x₀, ⟨(y₀, x₀), ⟨⟨hy₀_KA, hx₀⟩, hyx_di⟩, rfl⟩, rfl⟩
          · rintro ⟨x₀, ⟨⟨y₀, x₀'⟩, ⟨⟨⟨⟨hy₀_q, hy₀_A⟩, y', ⟨⟨wp, hwp, hpy'⟩, _⟩, hy'eq⟩, hx₀⟩, hyx⟩, hx_eq⟩, rfl⟩
            change x₀' = x₀ at hx_eq; subst x₀'
            rw [mem_singleton_iff] at hwp; subst wp
            have hyA : emb i y₀ ∈ A := hmem_A_iff.2 hy₀_A
            have hpy : T.Causal (emb j p₀) (emb i y₀) := by
              rw [← hy'eq]; simpa [he_coe] using push_causal_of_source_univ (hiso j) (hori j) (he_src j) hpy'
            have hyx' : T.Causal (emb i y₀) (emb i x₀) := by
              simpa [he_coe] using push_causal_of_source_univ (hiso i) (hori i) (he_src i) hyx
            obtain ⟨wq, hwq, hxq0⟩ := hx₀.1
            rw [mem_singleton_iff] at hwq; subst wq
            have hxq : T.Causal (emb i x₀) (emb i q₀) := by
              simpa [he_coe] using push_causal_of_source_univ (hiso i) (hori i) (he_src i) hxq0
            exact ⟨⟨hpy.trans hyx', hxq⟩, hFA_of_causal (Or.inr hyA) hyx'⟩
        let K_A_past : Set M := emb i '' ((D i).orient.causalPast {q₀} ∩ Ai i)
        have hKA_past_cl : IsClosed K_A_past :=
          ((isCompact_causalPast_inter_cauchy (D i).orient (D i).stronglyCausal (D i).compactDiamonds
            (D i).achronal (D i).cauchy q₀).image (hopen i).continuous).isClosed
        let K₂ : Set (D j).M := (D j).orient.causalFuture {p₀} ∩ (D j).orient.causalPast (Ai j)
        have hK₂_cpt : IsCompact K₂ :=
          isCompact_causalFuture_inter_cauchyPast (D j).orient (D j).stronglyCausal (D j).compactDiamonds
            (D j).achronal (D j).cauchy p₀
        let K₂A : Set (D j).M := ((D j).orient.causalFuture {p₀} ∩ Ai j) ∩ emb j ⁻¹' K_A_past
        have hK₂A_cpt : IsCompact K₂A :=
          (isCompact_causalFuture_inter_cauchy (D j).orient (D j).stronglyCausal (D j).compactDiamonds
            (D j).achronal (D j).cauchy p₀).inter_right (hKA_past_cl.preimage (hopen j).continuous)
        have hR₂_cl : IsClosed {z : (D j).M × (D j).M | (D j).orient.Causal z.1 z.2} :=
          GeodesicExponential.globallyHyperbolic_isClosed_causal (D j).stronglyCausal (D j).compactDiamonds
        have hlo_cpt : IsCompact (emb j '' (Prod.fst '' ((K₂ ×ˢ K₂A) ∩ {z | (D j).orient.Causal z.1 z.2}))) :=
          (((hK₂_cpt.prod hK₂A_cpt).inter_right hR₂_cl).image continuous_fst).image (hopen j).continuous
        have hlo_eq : T.causalDiamond (emb j p₀) (emb i q₀) ∩ (P ∪ A) =
            emb j '' (Prod.fst '' ((K₂ ×ˢ K₂A) ∩ {z | (D j).orient.Causal z.1 z.2})) := by
          ext x; constructor
          · rintro ⟨⟨hpx, hxq⟩, hxPA⟩
            obtain ⟨C⟩ := causalChain_of_causal hxq
            have hxr : ∃ y ∈ C.image, y ∈ A := by
              rcases hxPA with hxP | hxA
              · exact causalChain_hits_boundary hF_open hP_open hcov_FAP hdisj_AP hdisj_FP hxP (Or.inl hqF) C
              · have hstart : ∀ {u' v' : M} (Q : T.CausalChainWithin univ u' v'), u' ∈ Q.image := by
                  intro u' v' Q; induction Q with
                  | nil _ => simp only [TimeOrientation.CausalChainWithin.image]; exact mem_singleton _
                  | snoc _ _ _ _ ih => simp only [TimeOrientation.CausalChainWithin.image]; exact Or.inl ih
                exact ⟨x, hstart C, hxA⟩
            obtain ⟨y, hyC, hyA⟩ := hxr
            obtain ⟨hxy, hyq⟩ := causal_of_mem_causalChain_image C hyC
            obtain ⟨x₀, hx₀, rfl⟩ := hloc_future j p₀ hxPA hpx
            obtain ⟨y₀, ⟨hy₀_p, _⟩, rfl⟩ := hloc_future j p₀ (Or.inr hyA) (hpx.trans hxy)
            have hy₀_KA : y₀ ∈ K₂A := ⟨⟨hy₀_p, hmem_A_iff.1 hyA⟩, by
              obtain ⟨y', hy', hy'eq⟩ := hloc_past i q₀ (Or.inr hyA) hyq
              exact ⟨y', ⟨hy'.1, hmem_A_iff.1 (hy'eq ▸ hyA)⟩, hy'eq⟩⟩
            have hxy_di : (D j).orient.Causal x₀ y₀ := hpull_causal hxy fun u hxu huy => by
              obtain ⟨u₀, _, rfl⟩ := hloc_future j p₀ (hPA_of_causal (Or.inr hyA) huy) (hpx.trans hxu)
              exact mem_range_self u₀
            exact ⟨x₀, ⟨(x₀, y₀), ⟨⟨hx₀, hy₀_KA⟩, hxy_di⟩, rfl⟩, rfl⟩
          · rintro ⟨x₀, ⟨⟨x₀', y₀⟩, ⟨⟨hx₀, ⟨⟨hy₀_p, hy₀_A⟩, y', ⟨⟨wq, hwq, hy'q⟩, _⟩, hy'eq⟩⟩, hxy⟩, hx_eq⟩, rfl⟩
            change x₀' = x₀ at hx_eq; subst x₀'
            rw [mem_singleton_iff] at hwq; subst wq
            have hyA : emb j y₀ ∈ A := hmem_A_iff.2 hy₀_A
            have hyq : T.Causal (emb j y₀) (emb i q₀) := by
              rw [← hy'eq]; simpa [he_coe] using push_causal_of_source_univ (hiso i) (hori i) (he_src i) hy'q
            have hxy' : T.Causal (emb j x₀) (emb j y₀) := by
              simpa [he_coe] using push_causal_of_source_univ (hiso j) (hori j) (he_src j) hxy
            obtain ⟨wp, hwp, hpx0⟩ := hx₀.1
            rw [mem_singleton_iff] at hwp; subst wp
            have hpx : T.Causal (emb j p₀) (emb j x₀) := by
              simpa [he_coe] using push_causal_of_source_univ (hiso j) (hori j) (he_src j) hpx0
            exact ⟨⟨hpx, hxy'.trans hyq⟩, hPA_of_causal (Or.inr hyA) hxy'⟩
        have hsplit : T.causalDiamond (emb j p₀) (emb i q₀) =
            (T.causalDiamond (emb j p₀) (emb i q₀) ∩ (F ∪ A)) ∪
            (T.causalDiamond (emb j p₀) (emb i q₀) ∩ (P ∪ A)) := by
          ext x; constructor
          · intro hx
            rcases hcov_FAP x with hxF | hxA | hxP
            · exact Or.inl ⟨hx, Or.inl hxF⟩
            · exact Or.inl ⟨hx, Or.inr hxA⟩
            · exact Or.inr ⟨hx, Or.inl hxP⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        rw [hsplit, hup_eq, hlo_eq]; exact hup_cpt.union hlo_cpt
      · exact hdiam_PA (Or.inr hqA)
      · exact hdiam_PA (Or.inl hqP)
  exact {
    M := M
    metric := G
    vacuum := hvac
    orient := T
    marking := m
    future_normal := hfut
    first_form := hfirst
    second_form := hsecond
    achronal := hA_achronal
    cauchy := hA_cauchy
    stronglyCausal := hstrong
    compactDiamonds := hcompact
  }
