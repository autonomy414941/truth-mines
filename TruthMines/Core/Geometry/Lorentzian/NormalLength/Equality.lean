module

public import TruthMines.Core.Geometry.Lorentzian.NormalLength.Comparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rigidity of the local proper-time comparison

Equality forces the actual tangent to be positively proportional to the
radial tangent, even at a null point. A normalized position therefore
has zero derivative. The observer's positive time coordinate provides
the increasing radial parameter, including extension to the endpoints.
-/

@[expose] public noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {p : M}

/-- The genuine exponential image of a closed radial subsegment. -/
def NormalChartAt.radialImage (N : NormalChartAt G p) (v : E) (a b : ℝ) : Set M :=
  (fun t : ℝ => N.exp (t • v)) '' Icc a b

namespace NormalCausalPiece

variable {N : NormalChartAt (E := E) (M := M) G p} {T : TimeOrientation G} {r q : M}
variable (P : NormalCausalPiece N T r q)

/-- Equality forces the logarithmic velocity to lie on the positive ray
through the logarithmic position. -/
theorem deriv_position_proportional
    (eq : P.piece.properTime G = P.potential P.b-P.potential P.a)
    (t : ℝ) (ht : t ∈ Ioo P.a P.b) :
    ∃ c : ℝ, 0 < c ∧ deriv P.position t = c • P.position t := by
  have hi := Ioo_subset_Icc_self ht
  have un := N.derivative_ne_zero (P.position_data t hi).2.1
    (P.position_ne_zero_inside t ht)
  have H := G.reverse_schwarz_eq_iff (T.timelike _) (P.radial_future t hi)
    (P.position_causal t hi).1 un (P.position_causal t hi).2
  rw [P.radial_square t hi,neg_neg,←P.speed_actual t hi,←P.rate_actual t hi] at H
  obtain ⟨c,hc,ce⟩ := H.mp (P.rate_speed_equality eq t ht)
  refine ⟨c,hc,?_⟩
  let J := mfderiv I₀ I₀ (N.exp : E → M) (P.position t)
  have z : J (deriv P.position t - c • P.position t) = 0 := by
    rw [map_sub,map_smul,sub_eq_zero]
    exact ce
  apply sub_eq_zero.mp
  by_contra! bad
  exact (N.derivative_ne_zero (P.position_data t hi).2.1 bad) z

/-- The time coordinate associated to the actual observer at the center. -/
def timeCoordinate (t : ℝ) : ℝ := -G.form p (T.field p) (P.position t)

theorem timeCoordinate_nonneg (t : ℝ) (ht : t ∈ Icc P.a P.b) :
    0 ≤ P.timeCoordinate t := neg_nonneg.mpr (P.closed_cone t ht).2

theorem timeCoordinate_pos_inside (t : ℝ) (ht : t ∈ Ioo P.a P.b) :
    0 < P.timeCoordinate t := neg_pos.mpr (G.pair_neg_of_future
      (T.timelike p) (T.timelike p) (T.timelike p)
      (P.closed_cone t (Ioo_subset_Icc_self ht)) (P.position_ne_zero_inside t ht))

theorem timeCoordinate_continuousOn : ContinuousOn P.timeCoordinate (Icc P.a P.b) := by
  let L : E →L[ℝ] ℝ := -(G.form p (T.field p))
  change ContinuousOn (L ∘ P.position) _
  exact L.continuous.comp_continuousOn
    (fun t ht => (P.position_data t ht).1.continuousAt.continuousWithinAt)

theorem hasDerivAt_timeCoordinate (t : ℝ) (ht : t ∈ Icc P.a P.b) :
    HasDerivAt P.timeCoordinate (-G.form p (T.field p) (deriv P.position t)) t := by
  let L : E →L[ℝ] ℝ := -(G.form p (T.field p))
  exact L.hasFDerivAt.comp_hasDerivAt t
    ((P.position_data t ht).1.differentiableAt (by simp)).hasDerivAt

private theorem equality_timeCoordinate_derivative
    (eq : P.piece.properTime G = P.potential P.b-P.potential P.a)
    (t : ℝ) (ht : t ∈ Ioo P.a P.b) :
    ∃ c : ℝ, 0 < c ∧ deriv P.position t = c • P.position t ∧
      HasDerivAt P.timeCoordinate (c*P.timeCoordinate t) t := by
  obtain ⟨c,hc,h⟩ := P.deriv_position_proportional eq t ht
  refine ⟨c,hc,h,?_⟩
  have D := P.hasDerivAt_timeCoordinate t (Ioo_subset_Icc_self ht)
  rw [h,map_smul,smul_eq_mul,←mul_neg] at D
  exact D

theorem equality_timeCoordinate_strictMonoOn
    (eq : P.piece.properTime G = P.potential P.b-P.potential P.a) :
    StrictMonoOn P.timeCoordinate (Icc P.a P.b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) P.timeCoordinate_continuousOn
  intro t ht
  rw [interior_Icc] at ht
  obtain ⟨c,hc,_,D⟩ := P.equality_timeCoordinate_derivative eq t ht
  rw [D.deriv]
  exact mul_pos hc (P.timeCoordinate_pos_inside t ht)

private theorem equality_normalized_constant
    (eq : P.piece.properTime G = P.potential P.b-P.potential P.a) :
    ∃ k : E, ∀ t ∈ Icc P.a P.b, P.position t = P.timeCoordinate t • k := by
  let f : ℝ → E := fun t => (P.timeCoordinate t)⁻¹ • P.position t
  have D (t : ℝ) (ht : t ∈ Ioo P.a P.b) : HasDerivAt f 0 t := by
    obtain ⟨c,hc,dx,dL⟩ := P.equality_timeCoordinate_derivative eq t ht
    have Lne := (P.timeCoordinate_pos_inside t ht).ne'
    have X := ((P.position_data t (Ioo_subset_Icc_self ht)).1.differentiableAt
      (by simp)).hasDerivAt
    rw [dx] at X
    have h := (dL.inv Lne).smul X
    convert h using 1
    simp only [smul_smul,←add_smul]
    change 0 = ((P.timeCoordinate t)⁻¹*c+(-(c*P.timeCoordinate t))/(P.timeCoordinate t)^2) • P.position t
    have zero : (P.timeCoordinate t)⁻¹*c+(-(c*P.timeCoordinate t))/(P.timeCoordinate t)^2 = 0 := by
      field_simp
      ring
    rw [zero,zero_smul]
  let m := (P.a+P.b)/2
  have hm : m ∈ Ioo P.a P.b := by
    have ab := P.piece.ordered
    constructor <;> dsimp [m] <;> linarith
  refine ⟨f m,?_⟩
  have small (t : ℝ) (ht : t ∈ Ioo P.a P.b) :
      P.position t = P.timeCoordinate t • f m := by
    have e := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (D t ht).differentiableAt.differentiableWithinAt) (fun t ht => (D t ht).deriv) ht hm
    change (P.timeCoordinate t)⁻¹ • P.position t = f m at e
    rw [←e,smul_smul,mul_inv_cancel₀ (P.timeCoordinate_pos_inside t ht).ne',one_smul]
  have cp : ContinuousOn P.position (Icc P.a P.b) :=
    fun t ht => (P.position_data t ht).1.continuousAt.continuousWithinAt
  have cont : ContinuousOn (fun t => P.position t - P.timeCoordinate t • f m)
      (Icc P.a P.b) := cp.sub (P.timeCoordinate_continuousOn.smul continuousOn_const)
  let Z := Icc P.a P.b ∩ (fun t => P.position t-P.timeCoordinate t • f m) ⁻¹' ({0}:Set E)
  have closed : IsClosed Z := isClosed_Icc.inter_preimage_val_iff.mp
    (isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp cont))
  have hsub : Ioo P.a P.b ⊆ Z := fun t ht =>
    ⟨Ioo_subset_Icc_self ht,sub_eq_zero.mpr (small t ht)⟩
  have hcl := closure_minimal hsub closed
  rw [closure_Ioo (ne_of_lt P.piece.ordered)] at hcl
  intro t ht
  exact sub_eq_zero.mp (hcl ht).2

/-- A saturating piece admits an increasing continuous radial parameter,
with its final point nonzero. -/
theorem equality_radial_parametrization
    (eq : P.piece.properTime G = P.potential P.b-P.potential P.a) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc P.a P.b) ∧ StrictMonoOn φ (Icc P.a P.b) ∧
      MapsTo φ (Icc P.a P.b) (Icc 0 1) ∧ φ P.b = 1 ∧ P.position P.b ≠ 0 ∧
      ∀ t ∈ Icc P.a P.b, P.position t = φ t • P.position P.b := by
  obtain ⟨k,hk⟩ := P.equality_normalized_constant eq
  have hb : P.b ∈ Icc P.a P.b := ⟨P.piece.ordered.le,le_rfl⟩
  have mono := P.equality_timeCoordinate_strictMonoOn eq
  have bpos : 0 < P.timeCoordinate P.b := by
    let m := (P.a+P.b)/2
    have hm : m ∈ Ioo P.a P.b := by
      have ab := P.piece.ordered
      constructor <;> dsimp [m] <;> linarith
    exact (P.timeCoordinate_pos_inside m hm).trans
      (mono (Ioo_subset_Icc_self hm) hb hm.2)
  let φ := fun t => P.timeCoordinate t / P.timeCoordinate P.b
  refine ⟨φ,P.timeCoordinate_continuousOn.div_const _,?_,?_,div_self bpos.ne',?_,?_⟩
  · intro s hs t ht st
    exact (div_lt_div_iff_of_pos_right bpos).2 (mono hs ht st)
  · intro t ht
    exact ⟨div_nonneg (P.timeCoordinate_nonneg t ht) bpos.le,
      (div_le_one bpos).2 (mono.monotoneOn ht hb ht.2)⟩
  · intro z
    have h : P.timeCoordinate P.b = 0 := by simp [timeCoordinate,z]
    exact bpos.ne' h
  · intro t ht
    rw [hk t ht]
    conv_rhs => rw [hk P.b hb]
    rw [smul_smul]
    congr 1
    exact (div_mul_cancel₀ _ bpos.ne').symm

/-- Equality determines the full image of the original smooth piece,
not just its endpoint tangent or the value of its integral. -/
theorem equality_radial_image
    (eq : P.piece.properTime G = P.potential P.b-P.potential P.a) :
    ∃ α ∈ Icc (0:ℝ) 1, P.position P.a = α • P.position P.b ∧
      P.piece.curve '' Icc P.a P.b = N.radialImage (P.position P.b) α 1 := by
  obtain ⟨φ,cont,mono,inside,finish,_,param⟩ := P.equality_radial_parametrization eq
  have ha : P.a ∈ Icc P.a P.b := ⟨le_rfl,P.piece.ordered.le⟩
  refine ⟨φ P.a,inside ha,param P.a ha,?_⟩
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨φ t,⟨mono.monotoneOn ha ht ht.1,(inside ht).2⟩,?_⟩
    change N.exp (φ t • P.position P.b) = P.piece.curve t
    rw [←param t ht]
    exact (P.position_data t ht).2.2.1
  · rintro ⟨s,hs,rfl⟩
    have range : Icc (φ P.a) (φ P.b) ⊆ φ '' Icc P.a P.b :=
      intermediate_value_Icc P.piece.ordered.le cont
    rw [finish] at range
    obtain ⟨t,ht,te⟩ := range hs
    refine ⟨t,ht,?_⟩
    change P.piece.curve t = N.exp (s • P.position P.b)
    rw [←te,←param t ht,(P.position_data t ht).2.2.1]

/-- The normalized radial parameter is determined by the base observer
covector and the ambient path lying in the radial image. -/
private theorem radial_parameter_data {v : E} (hv : v ∈ N.exp.source)
    (hc : G.FutureCausalAt (T.field p) v)
    (contain : P.piece.curve '' Icc P.a P.b ⊆ N.radialImage v 0 1) :
    v ≠ 0 ∧ 0 < -G.form p (T.field p) v ∧
      ∀ t ∈ Icc P.a P.b,
        P.timeCoordinate t/(-G.form p (T.field p) v) ∈ Icc (0:ℝ) 1 ∧
        P.position t = (P.timeCoordinate t/(-G.form p (T.field p) v)) • v := by
  have position_ray (t : ℝ) (ht : t ∈ Icc P.a P.b) :
      ∃ s ∈ Icc (0:ℝ) 1, P.position t = s • v := by
    obtain ⟨s,hs,eq⟩ := contain ⟨t,ht,rfl⟩
    refine ⟨s,hs,?_⟩
    change N.exp (s • v) = P.piece.curve t at eq
    change N.exp.symm (P.piece.curve t) = s • v
    rw [←eq,N.exp.left_inv (N.radial_mem hv hs)]
  have vn : v ≠ 0 := by
    intro z
    let m := (P.a+P.b)/2
    have hm : m ∈ Ioo P.a P.b := by
      have ab := P.piece.ordered
      constructor <;> dsimp [m] <;> linarith
    obtain ⟨s,_,eq⟩ := position_ray m (Ioo_subset_Icc_self hm)
    exact P.position_ne_zero_inside m hm (by rw [eq,z,smul_zero])
  let C := -G.form p (T.field p) v
  have Cp : 0 < C := neg_pos.mpr (G.pair_neg_of_future
    (T.timelike p) (T.timelike p) (T.timelike p) hc vn)
  let lam := fun t => P.timeCoordinate t/C
  have data (t : ℝ) (ht : t ∈ Icc P.a P.b) :
      lam t ∈ Icc (0:ℝ) 1 ∧ P.position t = lam t • v := by
    obtain ⟨s,hs,eq⟩ := position_ray t ht
    have se : lam t = s := by
      change -G.form p (T.field p) (P.position t)/C = s
      rw [eq,map_smul,smul_eq_mul,←mul_neg]
      exact mul_div_cancel_right₀ _ Cp.ne'
    rw [se]
    exact ⟨hs,eq⟩
  exact ⟨vn,Cp,data⟩

/-- At every parameter of a genuine causal piece in a future radial
segment, including both endpoints, its actual logarithmic velocity is
positively proportional to the fixed radial vector. The endpoint
assertion follows by unique one-sided differentiation, not by an assumed
matching derivative. -/
theorem radial_containment_derivative {v : E} (hv : v ∈ N.exp.source)
    (hc : G.FutureCausalAt (T.field p) v)
    (contain : P.piece.curve '' Icc P.a P.b ⊆ N.radialImage v 0 1)
    {t : ℝ} (ht : t ∈ Icc P.a P.b) :
    let L := (-G.form p (T.field p) (deriv P.position t))/(-G.form p (T.field p) v)
    0 < L ∧ deriv P.position t = L • v := by
  obtain ⟨vn,_,data⟩ := P.radial_parameter_data hv hc contain
  let C := -G.form p (T.field p) v
  let lam := fun s => P.timeCoordinate s/C
  let L := (-G.form p (T.field p) (deriv P.position t))/C
  have dL : HasDerivAt lam L t := (P.hasDerivAt_timeCoordinate t ht).div_const C
  have dX := (dL.smul_const v).hasDerivWithinAt.congr_of_mem
    (fun s hs => (data s hs).2) ht
  have dx' : deriv P.position t = L • v := by
    have eq := dX.derivWithin (uniqueDiffOn_Icc P.piece.ordered t ht)
    rw [((P.position_data t ht).1.differentiableAt (by simp)).derivWithin
      (uniqueDiffOn_Icc P.piece.ordered t ht)] at eq
    exact eq
  let y := N.exp (P.position t)
  let J := mfderiv I₀ I₀ (N.exp : E → M) (P.position t)
  have Jx : J (deriv P.position t) = L • J v := by rw [dx',map_smul]
  have ort : G.form y (T.field y) (J v) < 0 := by
    have h := N.radial_future_pair T hv hc vn (data t ht).1
    rw [←(data t ht).2] at h
    exact h
  have future := P.position_causal t ht
  have neg := G.pair_neg_of_future (T.timelike y) (T.timelike y) (T.timelike y)
    future.1 future.2
  change G.form y (T.field y) (J (deriv P.position t)) < 0 at neg
  rw [Jx,map_smul,smul_eq_mul] at neg
  have Lpos : 0 < L := by
    by_contra! h
    exact neg.not_ge (mul_nonneg_of_nonpos_of_nonpos h ort.le)
  exact ⟨Lpos,dx'⟩

/-- A causal piece lying on one future radial segment attains the exact
potential increment. This also covers non-affine increasing parameters
and the null case. -/
theorem length_eq_of_radial_containment {v : E} (hv : v ∈ N.exp.source)
    (hc : G.FutureCausalAt (T.field p) v)
    (contain : P.piece.curve '' Icc P.a P.b ⊆ N.radialImage v 0 1) :
    P.piece.properTime G = P.potential P.b-P.potential P.a := by
  obtain ⟨_,_,data⟩ := P.radial_parameter_data hv hc contain
  let C := -G.form p (T.field p) v
  let lam := fun t => P.timeCoordinate t/C
  let A := Real.sqrt (-G.form p v v)
  have pot (t : ℝ) (ht : t ∈ Icc P.a P.b) : P.potential t = lam t*A := by
    unfold potential timeSquare
    rw [(data t ht).2]
    simp only [map_smul,smul_apply,smul_eq_mul]
    rw [show -(lam t*(lam t*G.form p v v)) = (lam t)^2*(-G.form p v v) by ring]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_nonneg (data t ht).1.1]
  have integrable : IntervalIntegrable P.speed volume P.a P.b :=
    P.speed_continuousOn.intervalIntegrable_of_Icc P.piece.ordered.le
  have rate (t : ℝ) (ht : t ∈ Ioo P.a P.b) :
      HasDerivAt (fun s => lam s*A) (P.speed t) t := by
    have hi := Ioo_subset_Icc_self ht
    let L := (-G.form p (T.field p) (deriv P.position t))/C
    have dL : HasDerivAt lam L t := (P.hasDerivAt_timeCoordinate t hi).div_const C
    obtain ⟨Lpos,dx'⟩ := P.radial_containment_derivative hv hc contain hi
    let y := N.exp (P.position t)
    let J := mfderiv I₀ I₀ (N.exp : E → M) (P.position t)
    have Jx : J (deriv P.position t) = L • J v := by rw [dx',map_smul]
    have sq : G.form y (J v) (J v) = G.form p v v := by
      have h := N.radial_square hv (data t hi).1
      rw [←(data t hi).2] at h
      exact h
    have speed : P.speed t = L*A := by
      rw [P.speed_actual t hi]
      change Real.sqrt (-G.form y (J (deriv P.position t)) (J (deriv P.position t))) = L*A
      rw [Jx]
      simp only [map_smul,smul_apply,smul_eq_mul,sq]
      rw [show -(L*(L*G.form p v v)) = L^2*(-G.form p v v) by ring]
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos Lpos]
    rw [speed]
    exact dL.mul_const A
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le P.piece.ordered.le
    ((P.timeCoordinate_continuousOn.div_const C).mul continuousOn_const) rate integrable
  change P.piece.properTime G = lam P.b*A-lam P.a*A at H
  rw [←pot P.b ⟨P.piece.ordered.le,le_rfl⟩,←pot P.a ⟨le_rfl,P.piece.ordered.le⟩] at H
  exact H

end NormalCausalPiece
end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
