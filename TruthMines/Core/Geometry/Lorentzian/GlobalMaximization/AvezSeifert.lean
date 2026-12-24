module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.GlobalMaximum
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.GeodesicGlue

/-! # Avez--Seifert maximizing geodesics in globally hyperbolic spacetimes

For the traditional strong-causality and compact-diamond hypotheses,
the compact weighted normal cover gives an attained global proper-time
maximum among all native finite piecewise smooth causal chains. Each
maximizing block is a genuine affine geodesic. Every junction has
positive tangent proportionality, so after positive affine changes of
parameter and local initial-jet uniqueness the entire maximizer is one
actual smooth affine geodesic. The zero endpoint case has maximal
proper time zero.
-/

@[expose] public noncomputable section
open Set
open scoped Topology Manifold ContDiff ENNReal
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}
variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}

/-- Every maximum attained by a piecewise affine causal chain is
attained by a single genuine affine causal geodesic, or by the trivial
path. The proof removes the actual junctions by induction. -/
theorem maximal_affine_chain_single
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (met : G.toPseudoRiemannianMetric.Compatible D) (tor : D.torsion = 0)
    {p q : M} (P : T.CausalChainWithin univ p q)
    (affine : P.IsPiecewiseAffine D)
    (maximum : ∀ Q : T.CausalChainWithin univ p q, Q.length ≤ P.length) :
    (p = q ∧ P.length = 0) ∨
      ∃ c : SmoothCurvePiece I₀ p q,
        c.IsFutureCausal T ∧ c.IsAffineGeodesic D ∧ c.properTime G = P.length := by
  induction P with
  | nil hp => exact Or.inl ⟨rfl,by simp only [TimeOrientation.CausalChainWithin.length]⟩
  | @snoc r q prev c hc hi ih =>
    simp only [TimeOrientation.CausalChainWithin.IsPiecewiseAffine] at affine
    have prefMax : ∀ Q : T.CausalChainWithin univ p r, Q.length ≤ prev.length := by
      intro Q
      have h := maximum (.snoc Q c hc hi)
      simp only [TimeOrientation.CausalChainWithin.length] at h
      exact le_of_add_le_add_right h
    rcases ih affine.1 prefMax with ⟨eq,l⟩ | ⟨f,fc,fg,fl⟩
    · subst r
      exact Or.inr ⟨c,hc,affine.2,by simp only [TimeOrientation.CausalChainWithin.length,l,zero_add]⟩
    · have max : ∀ Q : T.CausalChainWithin univ p q,
          Q.length ≤ f.properTime G+c.properTime G := by
        intro Q
        have h := maximum Q
        simp only [TimeOrientation.CausalChainWithin.length,fl] at h ⊢
        exact h
      obtain ⟨g,cg,gg,gl⟩ := glue_maximizing_pieces hreg met tor f c fc hc fg affine.2 max
      exact Or.inr ⟨g,cg,gg,by simpa only [fl,TimeOrientation.CausalChainWithin.length] using gl⟩

/-- A zero endpoint pair has no positive proper-time causal loop in a
strongly causal spacetime. The trivial path is a maximum. -/
theorem zero_endpoint_maximum (strong : T.StronglyCausal) (p : M)
    (P : T.CausalChainWithin univ p p) : P.length = 0 := by
  obtain ⟨N⟩ := exists_normalChartAt G p
  obtain ⟨V,_,hp,_,capture⟩ := strong p N.exp.target N.exp.open_target N.exp_target_mem
  let Q := P.confine (capture hp hp P)
  have b := N.chain_bound T Q
  rw [TimeOrientation.CausalChainWithin.length_confine,N.radialTime_base] at b
  exact le_antisymm b P.length_nonneg

variable [T2Space M]

/-- **Avez--Seifert (Minguzzi, Theorem 4.123), native finite piecewise
smooth convention.** In a strongly causal smooth time-oriented
Lorentzian manifold, compactness of the actual causal diamond of two
distinct causally related points gives a genuine future causal affine
geodesic realizing the global proper-time maximum. The connection is
the actual compatible torsion-free Levi-Civita connection. Every finite
native causal chain in the ambient manifold is compared. -/
theorem avez_seifert (strong : T.StronglyCausal)
    {p q : M} (causal : T.Causal p q) (neq : p ≠ q)
    (compact : IsCompact (T.causalDiamond p q)) :
    ∃ D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _),
      G.toPseudoRiemannianMetric.Compatible D ∧ D.torsion = 0 ∧
        ∃ c : SmoothCurvePiece I₀ p q,
          c.IsFutureCausal T ∧ c.IsAffineGeodesic D ∧
            ∀ P : T.CausalChainWithin univ p q, P.length ≤ c.properTime G := by
  obtain ⟨D,met,tor⟩ := AtlasConnection.existsCompatibleTorsionFree G.toPseudoRiemannianMetric
  have hreg := G.toPseudoRiemannianMetric.compatible_torsionFree_smooth D met tor
  obtain ⟨P,affine,maximum⟩ := global_chain_maximum strong hreg met tor causal compact
  rcases maximal_affine_chain_single hreg met tor P affine maximum with h | ⟨c,hc,gc,len⟩
  · exact (neq h.1).elim
  · refine ⟨D,met,tor,c,hc,gc,?_⟩
    intro Q
    simpa only [len] using maximum Q

/-- The native extended Lorentzian time separation: the supremum of
the actual nonnegative proper-time lengths of all finite causal chains.
An empty family gives zero, while unbounded proper times give infinity. -/
noncomputable def timeSeparation (T : TimeOrientation G) (p q : M) : ℝ≥0∞ :=
  sSup {l | ∃ P : T.CausalChainWithin univ p q, ENNReal.ofReal P.length = l}

omit [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Every witnessed ambient chain supplies a lower bound for the time separation. -/
theorem length_le_timeSeparation {p q : M} (P : T.CausalChainWithin univ p q) :
    ENNReal.ofReal P.length ≤ timeSeparation T p q :=
  le_sSup ⟨P,rfl⟩

omit [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Causally unrelated points have zero time separation. -/
theorem timeSeparation_of_not_causal {p q : M} (hc : ¬ T.Causal p q) :
    timeSeparation T p q = 0 := by
  have empty : {l : ℝ≥0∞ | ∃ P : T.CausalChainWithin univ p q, ENNReal.ofReal P.length = l} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro l ⟨P,_⟩
    exact hc P.ambient_causal
  simp [timeSeparation,empty]

/-- Under the Avez--Seifert hypotheses the time separation is an attained
finite maximum, equal to the exact proper time of a genuine affine
causal geodesic. -/
theorem avez_seifert_timeSeparation (strong : T.StronglyCausal)
    {p q : M} (causal : T.Causal p q) (neq : p ≠ q)
    (compact : IsCompact (T.causalDiamond p q)) :
    ∃ D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _),
      G.toPseudoRiemannianMetric.Compatible D ∧ D.torsion = 0 ∧
        ∃ c : SmoothCurvePiece I₀ p q, c.IsFutureCausal T ∧ c.IsAffineGeodesic D ∧
          timeSeparation T p q = ENNReal.ofReal (c.properTime G) := by
  obtain ⟨D,met,tor,c,hc,gc,maximum⟩ := avez_seifert strong causal neq compact
  refine ⟨D,met,tor,c,hc,gc,?_⟩
  apply le_antisymm
  · unfold timeSeparation
    apply sSup_le
    rintro l ⟨P,rfl⟩
    exact ENNReal.ofReal_le_ofReal (maximum P)
  · have h := length_le_timeSeparation (c.asChain hc)
    rwa [c.length_asChain hc] at h

omit [T2Space M] in
/-- The zero endpoint case of the extended time separation. -/
theorem timeSeparation_self (strong : T.StronglyCausal) (p : M) :
    timeSeparation T p p = 0 := by
  apply bot_unique
  unfold timeSeparation
  apply sSup_le
  rintro l ⟨P,rfl⟩
  rw [zero_endpoint_maximum strong p P,ENNReal.ofReal_zero]
  exact le_rfl

/-- The traditional globally hyperbolic condition gives finite
Lorentzian time separation for every pair of endpoints. -/
theorem globallyHyperbolic_timeSeparation_finite (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q)) (p q : M) :
    timeSeparation T p q ≠ ⊤ := by
  classical
  by_cases eq : p = q
  · subst q
    rw [timeSeparation_self strong p]
    simp
  by_cases hc : T.Causal p q
  · obtain ⟨D,met,tor,c,_,_,h⟩ := avez_seifert_timeSeparation strong hc eq (compact p q)
    rw [h]
    exact ENNReal.ofReal_ne_top
  · rw [timeSeparation_of_not_causal hc]
    simp

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
