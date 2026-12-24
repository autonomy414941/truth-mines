module

public import TruthMines.Core.Geometry.Lorentzian.NormalLength.Equality
import Mathlib.Tactic.Linarith

/-! # The local maximizing theorem in actual Lorentzian normal regions

For every finite chain of genuine smooth future causal pieces within a
normal region, the radial geodesic attains the maximum proper time.
Equality holds exactly for the radial image, including the null case
and the constant path. No ambient causal convexity is assumed.
-/

@[expose] public noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.NormalChartAt
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {p : M}
variable (N : NormalChartAt G p) (T : TimeOrientation G)

/-- Radial proper time in the logarithmic future cone. -/
def radialTime (y : M) : ℝ :=
  Real.sqrt (-G.form p (N.exp.symm y) (N.exp.symm y))

theorem radialTime_base : N.radialTime p = 0 := by
  simp [radialTime,N.symm_base]

private theorem start_future : G.FutureCausalAt (T.field p) (N.exp.symm p) := by
  simp [N.symm_base,LorentzianMetric.FutureCausalAt]

/-- Every chain starting in the closed radial future cone remains there
at its endpoint and satisfies the telescoping radial length bound. -/
theorem chain_bound_from {r q : M} (P : T.CausalChainWithin N.exp.target r q)
    (cone : G.FutureCausalAt (T.field p) (N.exp.symm r)) :
    G.FutureCausalAt (T.field p) (N.exp.symm q) ∧
      P.length ≤ N.radialTime q-N.radialTime r := by
  induction P with
  | nil hp => exact ⟨cone,by simp [TimeOrientation.CausalChainWithin.length]⟩
  | @snoc s q prev c causal inside ih =>
    let K : NormalCausalPiece N T s q := ⟨c,causal,inside,ih.1⟩
    have finish := K.closed_cone K.b ⟨K.piece.ordered.le,le_rfl⟩
    rw [K.position_finish] at finish
    refine ⟨finish,?_⟩
    have h := K.length_le
    unfold NormalCausalPiece.potential NormalCausalPiece.timeSquare at h
    rw [K.position_start,K.position_finish] at h
    change c.properTime G ≤ N.radialTime q-N.radialTime s at h
    simp only [TimeOrientation.CausalChainWithin.length]
    linarith [ih.2]

/-- All chains from the center have length at most the radial proper time. -/
theorem chain_bound {q : M} (P : T.CausalChainWithin N.exp.target p q) :
    P.length ≤ N.radialTime q := by
  simpa only [N.radialTime_base,sub_zero] using (N.chain_bound_from T P (N.start_future T)).2

private theorem radialImage_zero : N.radialImage (0:E) 0 1 = {p} := by
  ext y
  constructor
  · rintro ⟨s,_,rfl⟩
    simp [N.exp_zero]
  · intro h
    have eq : y = p := h
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [eq,N.exp_zero]⟩

private theorem radialImage_join (v : E) {α : ℝ} (ha : α ∈ Icc (0:ℝ) 1) :
    N.radialImage (α • v) 0 1 ∪ N.radialImage v α 1 = N.radialImage v 0 1 := by
  ext y
  constructor
  · rintro (⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩)
    · exact ⟨s*α,⟨mul_nonneg hs.1 ha.1,
        (mul_le_of_le_one_left ha.1 hs.2).trans ha.2⟩,by
          change N.exp ((s*α) • v) = N.exp (s • (α • v))
          rw [smul_smul]⟩
    · exact ⟨s,⟨ha.1.trans hs.1,hs.2⟩,rfl⟩
  · rintro ⟨s,hs,rfl⟩
    by_cases h : α ≤ s
    · exact Or.inr ⟨s,⟨h,hs.2⟩,rfl⟩
    have ap : 0 < α := hs.1.trans_lt (lt_of_not_ge h)
    refine Or.inl ⟨s/α,⟨div_nonneg hs.1 ap.le,(div_le_one ap).2 (le_of_not_ge h)⟩,?_⟩
    change N.exp ((s/α) • (α • v)) = N.exp (s • v)
    rw [smul_smul,div_mul_cancel₀ _ ap.ne']

/-- A chain that attains the radial proper time has exactly the full
radial image. This is proved by equality in every telescoping increment. -/
theorem chain_equality_radial_image {q : M} (P : T.CausalChainWithin N.exp.target p q)
    (eq : P.length = N.radialTime q) :
    P.image = N.radialImage (N.exp.symm q) 0 1 := by
  induction P with
  | nil hp =>
    rw [N.symm_base,N.radialImage_zero]
    simp only [TimeOrientation.CausalChainWithin.image]
  | @snoc r q prev c causal inside ih =>
    have pref := N.chain_bound_from T prev (N.start_future T)
    have pre : prev.length ≤ N.radialTime r := by
      simpa only [N.radialTime_base,sub_zero] using pref.2
    let K : NormalCausalPiece N T r q := ⟨c,causal,inside,pref.1⟩
    have last := K.length_le
    unfold NormalCausalPiece.potential NormalCausalPiece.timeSquare at last
    rw [K.position_start,K.position_finish] at last
    change c.properTime G ≤ N.radialTime q-N.radialTime r at last
    simp only [TimeOrientation.CausalChainWithin.length] at eq
    have pre_eq : prev.length = N.radialTime r := by linarith
    have last_eq : c.properTime G = N.radialTime q-N.radialTime r := by linarith
    have leq : K.piece.properTime G = K.potential K.b-K.potential K.a := by
      unfold NormalCausalPiece.potential NormalCausalPiece.timeSquare
      rw [K.position_start,K.position_finish]
      exact last_eq
    obtain ⟨α,ha,first,image⟩ := K.equality_radial_image leq
    rw [K.position_start,K.position_finish] at first
    rw [K.position_finish] at image
    simp only [TimeOrientation.CausalChainWithin.image]
    change prev.image ∪ K.piece.curve '' Icc K.a K.b = _
    rw [ih pre_eq,image,first,N.radialImage_join _ ha]

private theorem chain_equality_of_radial_containment {r q : M}
    (P : T.CausalChainWithin N.exp.target r q) {v : E}
    (hv : v ∈ N.exp.source) (hc : G.FutureCausalAt (T.field p) v)
    (cone : G.FutureCausalAt (T.field p) (N.exp.symm r))
    (contain : P.image ⊆ N.radialImage v 0 1) :
    P.length = N.radialTime q-N.radialTime r := by
  induction P with
  | nil hp => simp [TimeOrientation.CausalChainWithin.length]
  | @snoc s q prev c causal inside ih =>
    have pref := N.chain_bound_from T prev cone
    let K : NormalCausalPiece N T s q := ⟨c,causal,inside,pref.1⟩
    simp only [TimeOrientation.CausalChainWithin.image] at contain
    have h := K.length_eq_of_radial_containment hv hc (fun _ hx => contain (Or.inr hx))
    unfold NormalCausalPiece.potential NormalCausalPiece.timeSquare at h
    rw [K.position_start,K.position_finish] at h
    change c.properTime G = N.radialTime q-N.radialTime s at h
    simp only [TimeOrientation.CausalChainWithin.length]
    rw [ih (fun _ hx => contain (Or.inl hx)),h]
    ring

/-- Equality in the proper-time bound is equivalent to the chain having
the actual radial image. Only future-directed nonzero pieces are used. -/
theorem chain_equality_iff_radial_image {q : M} (P : T.CausalChainWithin N.exp.target p q) :
    P.length = N.radialTime q ↔ P.image = N.radialImage (N.exp.symm q) 0 1 := by
  refine ⟨N.chain_equality_radial_image T P,?_⟩
  intro eq
  have cone := (N.chain_bound_from T P (N.start_future T)).1
  have qt := P.image_subset P.finish_mem
  have h := N.chain_equality_of_radial_containment T P (N.exp.map_target qt) cone
    (N.start_future T) eq.le
  simpa only [N.radialTime_base,sub_zero] using h

/-- The actual affine radial curve has the exact base-norm proper time. -/
theorem radialPiece_properTime {v : E} (hv : v ∈ N.exp.source) :
    (N.radialPiece v hv).properTime G = Real.sqrt (-G.form p v v) := by
  unfold SmoothCurvePiece.properTime
  change (∫ t in (0:ℝ)..1, Real.sqrt (-G.form (N.exp (t • v))
    (curveVelocity (I := I₀) (N.radialPiece v hv).curve t)
    (curveVelocity (I := I₀) (N.radialPiece v hv).curve t))) = _
  calc
    _ = ∫ _ in (0:ℝ)..1, Real.sqrt (-G.form p v v) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      change Real.sqrt (-G.form (N.exp (t • v))
        (curveVelocity (I := I₀) (N.radialPiece v hv).curve t)
        (curveVelocity (I := I₀) (N.radialPiece v hv).curve t)) = _
      rw [N.radialPiece_velocity hv ht,N.radial_square hv ht]
    _ = _ := by simp

/-- The radial exponential curve attains the bound at every point in the
closed future cone. At the zero vector the witness is the constant chain. -/
theorem radial_maximizer {v : E} (hv : v ∈ N.exp.source) (hc : G.FutureCausalAt (T.field p) v) :
    ∃ P : T.CausalChainWithin N.exp.target p (N.exp v),
      P.length = Real.sqrt (-G.form p v v) ∧ P.image = N.radialImage v 0 1 := by
  by_cases z : v = 0
  · subst v
    rw [N.exp_zero,N.radialImage_zero]
    refine ⟨.nil p N.exp_target_mem,?_,?_⟩
    · simp [TimeOrientation.CausalChainWithin.length]
    · simp only [TimeOrientation.CausalChainWithin.image]
  let P : T.CausalChainWithin N.exp.target p (N.exp v) :=
    .snoc (.nil p N.exp_target_mem) (N.radialPiece v hv)
      (N.radialPiece_causal T hv hc z) (N.radialPiece_inside hv)
  have img : P.image = N.radialImage v 0 1 := by
    simp only [P,TimeOrientation.CausalChainWithin.image]
    change {p} ∪ N.radialImage v 0 1 = N.radialImage v 0 1
    apply union_eq_right.mpr
    intro y hy
    have eq : y = p := hy
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [eq,N.exp_zero]⟩
  refine ⟨P,?_,img⟩
  simp only [P,TimeOrientation.CausalChainWithin.length,zero_add]
  exact N.radialPiece_properTime hv

/-- **Local Lorentzian length maximization (Minguzzi, Theorem 2.9, smooth
piecewise regular case).** The radial geodesic is a maximizer from the
center to every relative causal endpoint; all causal chains are bounded
by its exact base norm, and equality characterizes its image even for
null endpoints. The zero endpoint is included. -/
theorem local_properTime_maximization {v : E} (hv : v ∈ N.exp.source)
    (hc : G.FutureCausalAt (T.field p) v) :
    (∃ P : T.CausalChainWithin N.exp.target p (N.exp v),
      P.length = Real.sqrt (-G.form p v v) ∧ P.image = N.radialImage v 0 1) ∧
    ∀ P : T.CausalChainWithin N.exp.target p (N.exp v),
      P.length ≤ Real.sqrt (-G.form p v v) ∧
      (P.length = Real.sqrt (-G.form p v v) ↔ P.image = N.radialImage v 0 1) := by
  refine ⟨N.radial_maximizer T hv hc,?_⟩
  intro P
  have b := N.chain_bound T P
  have e := N.chain_equality_iff_radial_image T P
  rw [radialTime,N.exp.left_inv hv] at b e
  exact ⟨b,e⟩

/-- The same maximizing theorem stated directly for every endpoint in
the established relative causal future, without a coordinate hypothesis
on the endpoint. -/
theorem local_properTime_of_causal_endpoint {q : M} (h : T.CausalWithin N.exp.target p q) :
    (∃ P : T.CausalChainWithin N.exp.target p q,
      P.length = N.radialTime q ∧ P.image = N.radialImage (N.exp.symm q) 0 1) ∧
    ∀ P : T.CausalChainWithin N.exp.target p q,
      P.length ≤ N.radialTime q ∧
      (P.length = N.radialTime q ↔ P.image = N.radialImage (N.exp.symm q) 0 1) := by
  obtain ⟨P⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp h
  have hv := N.exp.map_target (P.image_subset P.finish_mem)
  have hc := (N.chain_bound_from T P (N.start_future T)).1
  have H := N.local_properTime_maximization T hv hc
  rw [N.exp.right_inv (P.image_subset P.finish_mem)] at H
  exact H

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.NormalChartAt
