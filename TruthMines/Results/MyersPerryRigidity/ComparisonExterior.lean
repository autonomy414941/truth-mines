module
public import TruthMines.Results.MyersPerryRigidity.ComparisonSign
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.Statement
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-! The time direction, the outer exclusion and passage to the Euclidean-space interfaces. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open TruthMines.Core.Geometry.Lorentzian Filter Topology Matrix
namespace Comparison

variable {g : MetricField} {U : Set E} {x X : E} {y : Vec5} {a b R ε : ℝ}

def radialNorm (m : Sym2Field5) (y : Vec5) := quadForm5 (m y) (normal m y)

/-- Exactly the initial inequalities required by ExteriorGermGoal. -/
def horizonInput (m : Sym2Field5) : Prop :=
  ∀ y, radius y = 1 → 0 < normal m y 0 ∧
    0 < ∑ i : Fin 4, y i.succ * pderiv5 i.succ (radialNorm m) y

theorem normal_eval (h : StationaryVacuum g U) (hy : coords y ∈ U) (hr : 0 < radius y)
    (X : E) :
    form (g (coords y)) (coords (normal (g ∘ coords) y)) X = Ref.n (coords y) ⬝ᵥ X := by
  have hp := Multiplier.patch h h.toIK.isOpen_domain (Subset.refl _)
  have he := Multiplier.recover hp (show y ∈ coords ⁻¹' U from hy) radius (coords.symm X)
  rw [Multiplier.evaluate] at he
  simp only [Ref.radial_D,Ref.D_r (show 0 < r (coords y) from hr)] at he
  rw [dotProduct_comm]
  exact he

theorem normal_coord (hy : 0 < radius y) :
    normal (g ∘ coords) y 0 = time (state g (coords y) 0) := by
  have hv : normal (g ∘ coords) y 0 =
      ∑ j, (g (coords y))⁻¹ 0 j * pderiv5 j radius y := rfl
  rw [hv]
  change _ = form (g (coords y))⁻¹ (e 0) (Ref.n (coords y))
  simp [form,Ref.radial_D,Ref.D_r (show 0 < r (coords y) from hy), e,Pi.single_apply]

theorem norm_coord (h : StationaryVacuum g U) (hy : coords y ∈ U) (hr : 0 < radius y) :
    radialNorm (g ∘ coords) y = F g (coords y) := by
  change form (g (coords y)) (coords (normal (g ∘ coords) y)) (coords (normal (g ∘ coords) y)) =
    form (g (coords y))⁻¹ (Ref.n (coords y)) (Ref.n (coords y))
  rw [normal_eval h hy hr]
  change (∑ i, Ref.n (coords y) i * ∑ j, (g (coords y))⁻¹ i j * pderiv5 j radius y) = _
  simp only [Ref.radial_D,Ref.D_r (show 0 < r (coords y) from hr),Finset.mul_sum,form]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem norm_radial (h : StationaryVacuum g U) (hy : radius y = 1) :
    (∑ i : Fin 4, y i.succ * pderiv5 i.succ (radialNorm (g ∘ coords)) y) =
      fderiv ℝ (F g) (coords y) (Ref.n (coords y)) := by
  have hr : r (coords y) = 1 := hy
  have hu := h.domain.mem_nhds (h.covers _ hr.ge)
  have he : radialNorm (g ∘ coords) =ᶠ[𝓝 y] F g ∘ coords := by
    filter_upwards [coords.continuous.continuousAt.eventually hu,
      (Ref.continuous_r.comp coords.continuous).continuousAt.eventually
        (Ioi_mem_nhds (show 0 < r (coords y) by rw [hr]; norm_num))] with z hz hz'
    exact norm_coord h hz hz'
  have hd (i : I) : pderiv5 i (radialNorm (g ∘ coords)) y = D i (F g) (coords y) :=
    (Coordinate.partialAlong_congr_nhds basisVec5 he i).trans (partial_coords _ _ _)
  rw [Ref.directional, Fin.sum_univ_succ (n := 4)]
  simp only [Ref.n_time,zero_mul,zero_add,hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Ref.n,ite_eq_right (Fin.succ_ne_zero i),hr,div_one]
  rfl

/-- A nonzero vector orthogonal to the time direction is spacelike
when time is timelike. Only the given spatial positivity is used. -/
theorem spacelike (h : StationaryVacuum g U) (hx : x ∈ U)
    (hg : g x 0 0 < 0) (hX : X ≠ 0) (ht : form (g x) X (e 0) = 0) :
    0 < form (g x) X X := by
  by_cases hz : X 0 = 0
  · exact h.spatial _ hx X hz hX
  have he : 0 ≤ form (g x) (X - X 0 • e 0) (X - X 0 • e 0) := by
    by_cases hv : X - X 0 • e 0 = 0
    · rw [hv]; simp [form]
    exact (h.spatial x hx _ (by simp [e]) hv).le
  rw [Ref.form_sub _ (h.symmetric _ hx),ht,show form (g x) (e 0) (e 0) = g x 0 0 by
    simp [e,form,Pi.single_apply]] at he
  linarith only [he,mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hz) hg]

theorem strict_of_timelike (h : StationaryVacuum g U) (hr : 1 ≤ radius y)
    (hg : g (coords y) 0 0 < 0) : strictLevel (g ∘ coords) y := by
  have hu := h.covers _ (show 1 ≤ r (coords y) from hr)
  have hp := zero_lt_one.trans_le hr
  constructor
  · apply spacelike h hu hg (X := coords (normal (g ∘ coords) y))
    · intro hz
      have he := normal_eval h hu hp (Ref.n (coords y))
      rw [hz,unit_n hp] at he
      simp [form] at he
    · rw [normal_eval h hu hp]; simp [e]
  intro v hv hn ht
  have he : form (g (coords y)) (coords v) (e 0) = 0 := by rw [← coords_basis]; exact ht
  have hq := spacelike h hu hg (show coords v ≠ 0 by simpa using hv) he
  exact (hq.ne' hn).elim

theorem reference_time (a b : ℝ) (x : E) :
    reference a b x 0 0 = -1 + Ref.mass a b / Ref.omega a b x := by
  simp [reference,e,Ref.mass,Ref.omega,Ref.n]

theorem tail_timelike (hc : Close g (reference a b) R ε)
    (he : ε ≤ 1/4) (hr : 2 + Ref.mass a b ≤ r x) : g x 0 0 < 0 := by
  have hμ : 0 < Ref.mass a b := by unfold Ref.mass; positivity
  have hx : 1 ≤ r x := by linarith
  have hω := Ref.omega_pos (zero_lt_one.trans_le hx) a b
  have hd : r x ^ 2 ≤ Ref.omega a b x := by unfold Ref.omega; exact
    (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hhalf : Ref.mass a b / Ref.omega a b x ≤ 1/2 := by
    apply (div_le_iff₀ hω).mpr
    nlinarith [sq_nonneg (r x-1)]
  have ht := (abs_lt.mp (hc x hx 0 0).1).2
  dsimp only at ht
  rw [reference_time] at ht
  linarith

theorem shifted_mem (hx : 1 ≤ r x) (hr : r x ≤ R) : shift (-x 0) x ∈ slice R := by
  refine ⟨show shift (-x 0) x 0 = 0 by simp [shift,e], ?_⟩
  change r (shift (-x 0) x) ∈ Icc 1 R
  rw [Ref.r_shift]
  exact ⟨hx,hr⟩

theorem H_neg_of_unit
    (hs : ∀ V : E, ‖V‖ = 1 → Ref.n x ⬝ᵥ V = 0 → form (g x) V V = 0 →
      form (g x) V (e 0) = 0 → H g x V < 0)
    (hx : X ≠ 0) (ht : Ref.n x ⬝ᵥ X = 0) (hq : form (g x) X X = 0)
    (he : form (g x) X (e 0) = 0) : H g x X < 0 := by
  let t := ‖X‖⁻¹
  have hu : ‖t • X‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by unfold t; positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  have h₁ : form (g x) (t • X) (t • X) = t^2 * form (g x) X X := by
    simp only [form,Pi.smul_apply,smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h₂ : form (g x) (t • X) (e 0) = t * form (g x) X (e 0) := by
    simp only [form,Pi.smul_apply,smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h₃ : H g x (t • X) = t^2 * H g x X := by
    simp only [H,hess,state,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,gamma,mat]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hp := hs _ hu (by rw [dotProduct_smul,ht,smul_zero]) (by rw [h₁,hq,mul_zero])
    (by rw [h₂,he,mul_zero])
  rw [h₃] at hp
  exact neg_of_mul_neg_right hp (sq_nonneg _)

theorem rotation_point (hab : 0 < a^2+b^2) (hc : Close g (reference a b) R ε)
    (he : ε ≤ (a^2+b^2)/4) :
    ∃ y : Vec5, radius y = 1 ∧ (g ∘ coords) y 0 0 > 0 := by
  have H (x : E) (hx : r x = 1) (hp : (a^2+b^2)/2 ≤ reference a b x 0 0) :
      0 < g x 0 0 := by
    have ht := (abs_lt.mp (hc x hx.ge 0 0).1).1
    dsimp only at ht
    linarith
  rcases le_total (b^2) (a^2) with h | h
  · have hx : r (e 1) = 1 := by simp [r,e,Fin.sum_univ_four]
    have hp : reference a b (e 1) 0 0 = a^2 := by
      rw [reference_time]
      simp only [Ref.mass,Ref.omega,Ref.n,hx]
      simp [e]
      field_simp
      ring
    refine ⟨coords.symm (e 1),by simpa [radius] using hx, ?_⟩
    simpa using H (e 1) hx (by linarith)
  · have hx : r (e 3) = 1 := by simp [r,e,Fin.sum_univ_four]
    have hp : reference a b (e 3) 0 0 = b^2 := by
      rw [reference_time]
      simp only [Ref.mass,Ref.omega,Ref.n,hx]
      simp [e]
      field_simp
      ring
    refine ⟨coords.symm (e 3),by simpa [radius] using hx, ?_⟩
    simpa using H (e 3) hx (by linarith)

theorem compact_strict (h : StationaryVacuum g U) (hy : 1 < radius y)
    (hp : 0 < F g (coords y)) (hs : ∀ X : E, ‖X‖ = 1 → Ref.n (coords y) ⬝ᵥ X = 0 →
      form (g (coords y)) X X = 0 → form (g (coords y)) X (e 0) = 0 → H g (coords y) X < 0) :
    strictLevel (g ∘ coords) y := by
  have hr : 0 < r (coords y) := zero_lt_one.trans hy
  constructor
  · exact lt_of_lt_of_eq hp (norm_coord h (h.covers _ hy.le) hr).symm
  intro v hv hn he ht
  have hne : coords v ≠ 0 := by simpa using hv
  have he' : form (g (coords y)) (coords v) (e 0) = 0 := by rw [← coords_basis]; exact he
  have ht' : Ref.n (coords y) ⬝ᵥ coords v = 0 := by
    rw [Multiplier.evaluate] at ht
    simp only [Ref.radial_D,Ref.D_r hr] at ht
    rw [dotProduct_comm]
    exact ht
  simp only [Ref.radial_DD,Ref.radial_D,christoffel_coords]
  exact H_neg_of_unit hs hne ht' hn he'

/-- The tolerance precedes the metric, any collar, and any Killing field.
The first two conclusions do not use total geodesy. Only the final step
requires vanishing of the tangential Hessian at the null cylinder. -/
theorem uniform_geometry (a b : ℝ) (hspin : 0 < a^2+b^2) (hab : a^2*b^2 < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/40 ∧ ∀ g U, StationaryVacuum g U →
      Close g (reference a b) (2+(1+a^2)*(1+b^2)) ε →
        horizonInput (g ∘ coords) ∧
        (∃ y : Vec5, radius y = 1 ∧ 0 < (g ∘ coords) y 0 0) ∧
        (horizonFlat g → ∀ y, 1 < radius y → strictLevel (g ∘ coords) y) := by
  let R := 2 + Ref.mass a b
  have hR : 1 ≤ R := by unfold R Ref.mass; nlinarith [sq_nonneg (a*b)]
  obtain ⟨η,hη,hN⟩ := compact_normal hab R
  obtain ⟨d,hd,c,hc,hS⟩ := compact_sign hab R
  let ε := min (min η d) (min (1/40) ((a^2+b^2)/4))
  have he : 0 < ε := by unfold ε; positivity
  have h₁ : ε ≤ 1/40 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : ε ≤ (a^2+b^2)/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,he,h₁,fun g U h hclose => ⟨?_,rotation_point hspin hclose h₂,?_⟩⟩
  · intro y hy
    have hr : r (coords y) = 1 := hy
    have hx := shifted_mem hr.ge (hr.le.trans hR)
    have hsmall := restrict (show ε ≤ η from (min_le_left _ _).trans (min_le_left _ _)) hclose
    obtain ⟨hT,hD,_⟩ := hN g U h hsmall _ hx
    rw [shift_time h (h.covers _ hr.ge)] at hT
    have hQ := hD (by rw [Ref.r_shift,hr])
    rw [shift_rate h hr.ge,shift_n] at hQ
    rw [normal_coord (zero_lt_one.trans_le hy.ge),norm_radial h hy]
    exact ⟨hT,hQ⟩
  · intro hf y hy
    have hr : 1 < r (coords y) := hy
    rcases le_total (r (coords y)) R with hu | hu
    · have hx := shifted_mem hr.le hu
      have hsmall := restrict (show ε ≤ η from (min_le_left _ _).trans (min_le_left _ _)) hclose
      have hsmall' := restrict (show ε ≤ d from (min_le_left _ _).trans (min_le_right _ _)) hclose
      have hr' : 1 < r (shift (-(coords y) 0) (coords y)) := by rwa [Ref.r_shift]
      have hp := (hN g U h hsmall _ hx).2.2 hr'
      rw [shift_F h (h.covers _ hr.le)] at hp
      refine compact_strict h hy hp (fun X hX ht hq he => ?_)
      have hs := hS g U h hsmall' hf _ hx hr' X hX
      rw [shift_n,h.stationary _ _ (h.covers _ hr.le),shift_H h hr.le,Ref.r_shift] at hs
      exact (hs ht hq he).trans (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (sub_pos.mpr hr))
    · exact strict_of_timelike h hy.le (tail_timelike hclose (by linarith) hu)

end Comparison

end TruthMines.Results.MyersPerryRigidity
