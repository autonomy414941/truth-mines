module

public import DirectSCC.Flow.Geometry

/-! # Proper times of actual maximizing geodesic segments -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open GeodesicFlow GeodesicExponential Jacobi
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

namespace Geometry
variable (g : Geometry E M) {p : M} {v w : E} {s t r : ℝ}

abbrev len (u : TM) : ℝ := speed (E := E) (g.G.form u.1) (u.2 : E)

/-- A timelike initial phase maximizing to affine time one, tested on actual chains. -/
structure Optimal (u : TM) : Prop where
  future : g.T.FutureTimelikeAt u.1 u.2
  one : 1 ∈ g.times u
  upper : ∀ P : g.T.CausalChainWithin univ u.1 (g.geo u 1), P.length ≤ g.len u

variable {ξ : TangentBundle 𝓘(ℝ,E) M}

lemma time0 (ξ : TM) : 0 ∈ g.times ξ := geodesicTimeDomain_zero g.D g.reg ξ

lemma times_between (hs : s ∈ g.times ξ) (ht : t ∈ g.times ξ) :
    Icc s t ⊆ g.times ξ := (geodesicTimeDomain_interval g.D g.reg ξ).out hs ht

lemma opt_times (h : g.Optimal ξ) : Icc (0:ℝ) 1 ⊆ g.times ξ :=
  g.times_between (g.time0 _) h.one

lemma future (h : g.T.FutureTimelikeAt ξ.1 ξ.2) (ht : t ∈ g.times ξ) :
    g.T.FutureTimelikeAt (g.geo ξ t) (g.phase t ξ).2 := by
  have ht' := (geodesic_future_timelike g.D g.reg g.T g.met ξ h).2 t ht
  rw [g.rate_eq ht] at ht'
  exact ht'

lemma energy (ht : t ∈ g.times ξ) :
    g.G.form (g.geo ξ t) (g.phase t ξ).2 (g.phase t ξ).2 = g.G.form ξ.1 ξ.2 ξ.2 := by
  have h := geodesic_energy g.D g.reg g.met ξ ht
  rw [g.rate_eq ht] at h
  exact h

def piece (hs : s ∈ g.times ξ) (ht : t ∈ g.times ξ) (hst : s < t) :
    SmoothCurvePiece I₀ (g.geo ξ s) (g.geo ξ t) :=
  ⟨s,t,hst,g.geo ξ,rfl,rfl,fun _ hr => (maximalGeodesic_spec g.D g.reg ξ).1.1.contMDiffAt
    ((geodesicTimeDomain_open g.D g.reg ξ).mem_nhds (g.times_between hs ht hr))⟩

lemma piece_causal (h : g.T.FutureTimelikeAt ξ.1 ξ.2)
    (hs : s ∈ g.times ξ) (ht : t ∈ g.times ξ) (hst : s < t) :
    (g.piece hs ht hst).IsFutureCausal g.T :=
  fun _ hr => geodesic_future_causal g.D g.reg g.T g.met ξ h.causal h.ne_zero
    (g.times_between hs ht hr)

lemma piece_length (hs : s ∈ g.times ξ) (ht : t ∈ g.times ξ) (hst : s < t) :
    (g.piece hs ht hst).properTime g.G = (t-s)*g.len ξ := by
  unfold SmoothCurvePiece.properTime
  calc
    _ = ∫ _ in s..t, g.len ξ := by
      apply intervalIntegral.integral_congr
      intro a ha
      change a ∈ uIcc s t at ha
      rw [uIcc_of_le hst.le] at ha
      exact congrArg (fun b : ℝ => Real.sqrt (-b))
        (geodesic_energy g.D g.reg g.met ξ (g.times_between hs ht ha))
    _ = _ := by simp

lemma path (h : g.T.FutureTimelikeAt ξ.1 ξ.2)
    (hs : s ∈ g.times ξ) (ht : t ∈ g.times ξ) (hst : s < t)
    {p q : M} (hp : g.geo ξ s = p) (hq : g.geo ξ t = q) :
    ∃ P : g.T.CausalChainWithin univ p q, P.length = (t-s)*g.len ξ := by
  subst p q
  refine ⟨(g.piece hs ht hst).asChain (g.piece_causal h hs ht hst),?_⟩
  rw [SmoothCurvePiece.length_asChain,g.piece_length]

lemma prefix_bound (h : g.Optimal ξ) (ht : t ∈ Ioo (0:ℝ) 1)
    (P : g.T.CausalChainWithin univ ξ.1 (g.geo ξ t)) : P.length ≤ t * g.len ξ := by
  obtain ⟨Q,hq⟩ := g.path h.future (g.opt_times h (Ioo_subset_Icc_self ht)) h.one ht.2 rfl rfl
  have ha := h.upper (P.append Q)
  rw [TimeOrientation.CausalChainWithin.length_append,hq] at ha
  linarith

lemma forward (hv : v ∈ g.domain p) (ht : g.T.FutureTimelikeAt p v) :
    ∃ P : g.T.CausalChainWithin univ p (g.exp p v),
      P.length = speed (E := E) (g.G.form p) v := by
  let x : TM := TotalSpace.mk' E p v
  obtain ⟨P,hp⟩ := g.path (ξ := x) ht (g.time0 x) (t := 1) hv zero_lt_one
    (g.base_eq x) (show g.geo x 1 = g.exp p v from rfl)
  exact ⟨P,by rw [hp,sub_zero,one_mul]⟩

lemma backward (hv : v ∈ g.domain p) (ht : g.T.FutureTimelikeAt p (-v)) :
    ∃ P : g.T.CausalChainWithin univ (g.exp p v) p,
      P.length = speed (E := E) (g.G.form p) v := by
  let x : TM := TotalSpace.mk' E p (-v)
  have he : (-1 : ℝ) • (x.2 : E) = v := by
    change (-1 : ℝ) • (-v) = v
    simp
  have hm : -1 ∈ g.times x := by
    apply (exponentialDomain_scale_iff g.D g.reg x (-1)).mp
    change (-1 : ℝ) • (x.2 : E) ∈ g.domain p
    rwa [he]
  have hl : g.geo x (-1) = g.exp p v := by
    rw [← (g.line hm).2,he]
  obtain ⟨P,hp⟩ := g.path (ξ := x) ht hm (g.time0 x) neg_one_lt_zero hl (g.base_eq x)
  refine ⟨P,?_⟩
  rw [hp,zero_sub,neg_neg,one_mul,←he,speed_scale,abs_neg,abs_one,one_mul]

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
