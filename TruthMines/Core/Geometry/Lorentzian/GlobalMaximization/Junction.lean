module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.JunctionCuts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # A global proper-time maximizer has no corner

At a junction of two actual causal pieces, take a genuine common convex
normal neighborhood. Cut small terminal and initial portions there.
A longer radial replacement would increase the total proper time; hence
local equality holds. The whole restricted path lies on a single
future radial segment, and the actual endpoint tangents are positive
multiples by the closed-interval radial rigidity theorem.
-/

@[expose] public noncomputable section
open Set
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}
variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}

namespace NormalCausalPiece
variable {x p q : M} {N : NormalChartAt G x} (P : NormalCausalPiece N T p q)

/-- Actual tangent proportionality along a single genuine radial segment,
valid at the smooth piece endpoints by one-sided uniqueness. -/
theorem actual_velocity_radial {v : E} (hv : v ∈ N.exp.source)
    (hc : G.FutureCausalAt (T.field x) v)
    (contain : P.piece.curve '' Icc P.a P.b ⊆ N.radialImage v 0 1)
    {t : ℝ} (ht : t ∈ Icc P.a P.b) :
    ∃ s : ℝ, 0 < s ∧ (curveVelocity (I := I₀) P.piece.curve t : E) =
      s • (mfderiv I₀ I₀ (N.exp : E → M) (P.position t) v : E) := by
  let L := (-G.form x (T.field x) (deriv P.position t))/(-G.form x (T.field x) v)
  have hd : 0 < L ∧ deriv P.position t = L • v :=
    P.radial_containment_derivative hv hc contain ht
  refine ⟨L,hd.1,?_⟩
  have h := (P.position_data t ht).2.2.2
  rw [hd.2,map_smul] at h
  exact h.symm

end NormalCausalPiece

/-- If the concatenation of two genuine future causal pieces is globally
proper-time maximizing, its two nonzero junction tangents are positive
multiples of one another. -/
theorem maximizing_junction_tangents
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (met : G.toPseudoRiemannianMetric.Compatible D) (tor : D.torsion = 0)
    {p r q : M} (c : SmoothCurvePiece I₀ p r) (e : SmoothCurvePiece I₀ r q)
    (hc : c.IsFutureCausal T) (he : e.IsFutureCausal T)
    (maximum : ∀ P : T.CausalChainWithin univ p q, P.length ≤ c.properTime G+e.properTime G) :
    ∃ s : ℝ, 0 < s ∧ (curveVelocity (I := I₀) e.curve e.start : E) =
      s • (curveVelocity (I := I₀) c.curve c.finish : E) := by
  obtain ⟨chart,δ,atlas,_,_,sub,_,hW,_,⟨F⟩⟩ :=
    whitehead_convex_normal_neighborhood D hreg r isOpen_univ (mem_univ r)
  let R : ConvexNormalRegion D := ⟨chart,Metric.ball (chart r) δ,atlas,Metric.isOpen_ball,sub,F⟩
  obtain ⟨t,ht,ct⟩ := c.exists_terminal_cut R.isOpen_region hW
  obtain ⟨u,hu,eu⟩ := e.exists_initial_cut R.isOpen_region hW
  let x : R.region := ⟨c.curve t,ct ⟨le_rfl,ht.2.le⟩⟩
  let z : R.region := ⟨e.curve u,eu ⟨hu.1.le,le_rfl⟩⟩
  obtain ⟨N,_,hN,_⟩ := R.normalChart_vector met tor x
  let tail := c.terminalPart ht
  let head := e.initialPart hu
  have xt : x.1 ∈ N.exp.target := hN.symm ▸ x.2
  have zt : z.1 ∈ N.exp.target := hN.symm ▸ z.2
  have tailIn : MapsTo tail.curve (Icc tail.start tail.finish) N.exp.target := hN.symm ▸ ct
  have headIn : MapsTo head.curve (Icc head.start head.finish) N.exp.target := hN.symm ▸ eu
  let P₁ : T.CausalChainWithin N.exp.target x.1 r :=
    .snoc (.nil x.1 xt) tail (c.causal_suffix hc ht) tailIn
  let P : T.CausalChainWithin N.exp.target x.1 z.1 :=
    .snoc P₁ head (e.causal_prefix he hu) headIn
  have init : G.FutureCausalAt (T.field x.1) (N.exp.symm x.1) := by
    simp [N.symm_base,LorentzianMetric.FutureCausalAt]
  have endcone := (N.chain_bound_from T P init).1
  let v := N.exp.symm z.1
  have vs := N.exp.map_target zt
  have H := N.radial_maximizer T vs endcone
  change ∃ Q : T.CausalChainWithin N.exp.target x.1 (N.exp (N.exp.symm z.1)), _ at H
  rw [N.exp.right_inv zt] at H
  obtain ⟨Q,ql,_⟩ := H
  have qr : Q.length = N.radialTime z.1 := ql
  let Qambient := Q.confine (show Q.image ⊆ univ from subset_univ _)
  let total := ((c.initialPart ht).asChain (c.causal_prefix hc ht)).append Qambient
    |>.append ((e.terminalPart hu).asChain (e.causal_suffix he hu))
  have mx := maximum total
  have totlen : total.length = (c.initialPart ht).properTime G+Q.length+(e.terminalPart hu).properTime G := by
    simp only [total,TimeOrientation.CausalChainWithin.length_append,
      SmoothCurvePiece.length_asChain,Qambient,TimeOrientation.CausalChainWithin.length_confine]
  rw [totlen,qr] at mx
  have Plen : P.length = tail.properTime G+head.properTime G := by
    simp only [P,P₁,TimeOrientation.CausalChainWithin.length,zero_add]
  have eq : P.length = N.radialTime z.1 := by
    refine le_antisymm (N.chain_bound T P) ?_
    rw [Plen]
    linarith [c.length_split (G := G) ht,e.length_split (G := G) hu]
  have img := (N.chain_equality_iff_radial_image T P).mp eq
  have s₁ : tail.curve '' Icc tail.start tail.finish ⊆ N.radialImage v 0 1 := by
    change _ ⊆ N.radialImage (N.exp.symm z.1) 0 1
    rw [←img]
    intro y hy
    simp only [P,P₁,TimeOrientation.CausalChainWithin.image]
    exact Or.inl (Or.inr hy)
  have s₂ : head.curve '' Icc head.start head.finish ⊆ N.radialImage v 0 1 := by
    change _ ⊆ N.radialImage (N.exp.symm z.1) 0 1
    rw [←img]
    intro y hy
    simp only [P,TimeOrientation.CausalChainWithin.image]
    exact Or.inr hy
  let A : NormalCausalPiece N T x.1 r :=
    ⟨tail,c.causal_suffix hc ht,tailIn,init⟩
  let B : NormalCausalPiece N T r z.1 :=
    ⟨head,e.causal_prefix he hu,headIn,(N.chain_bound_from T P₁ init).1⟩
  obtain ⟨a,ap,eq₁⟩ := A.actual_velocity_radial vs endcone s₁
    ⟨A.piece.ordered.le,le_rfl⟩
  obtain ⟨b,bp,eq₂⟩ := B.actual_velocity_radial vs endcone s₂
    ⟨le_rfl,B.piece.ordered.le⟩
  rw [A.position_finish] at eq₁
  rw [B.position_start] at eq₂
  let J : E := mfderiv I₀ I₀ (N.exp : E → M) (N.exp.symm r) v
  change (curveVelocity (I := I₀) c.curve c.finish : E) = a • J at eq₁
  change (curveVelocity (I := I₀) e.curve e.start : E) = b • J at eq₂
  refine ⟨b/a,div_pos bp ap,?_⟩
  rw [eq₂,eq₁,smul_smul,div_mul_cancel₀ _ ap.ne']

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
