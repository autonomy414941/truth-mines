module
public import TruthMines.Results.MyersPerryRigidity.HorizonPrincipal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Supply both log-weight lower bounds from the normalized gradient on the null face. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Optics
namespace Multiplier.Horizon

variable {m : Sym2Field5} {U K : Set Vec5} {x : Vec5} {s f : Scalar}

/-- For a defining function with normalized gradient, the smooth quotient
of its squared gradient by the defining function equals two on the face. -/
theorem gravity (h : Patch m U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ s U)
    (hf : ContDiffOn ℝ ∞ f U) (he : EqOn (pair m s s) (fun z => s z*f z) U)
    (hz : s x = 0) (ht : vector m s x 0 ≠ 0)
    (hv : covDerivVec5 m (vector m s) (vector m s) x = vector m s x) :
    f x = 2 := by
  have he' : Optics.acceleration m (grad m s) x 0 = grad m s x 0 :=
    congrArg (fun v : Vec5 => v 0) hv
  rw [Optics.acceleration_grad h hx hs] at he'
  have hd : grad m (pair m s s) x 0 = f x * grad m s x 0 := by
    simp only [grad,pd_congr h.ho hx he,pd_prod (diff h hx hs) (diff h hx hf),hz,
      zero_mul,add_zero,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd] at he'
  apply mul_right_cancel₀ (show grad m s x 0 ≠ 0 from ht)
  linarith only [he']

theorem normal_direction (h : Patch m U) (hx : x ∈ U)
    (hs : ContDiffOn ℝ ∞ s U) (hz : ∀ y, radius y = 1 → s y = 0)
    (hr : radius x = 1) (Y : Vec5) :
    fderiv ℝ s x Y = Optics.radial s x * fderiv ℝ radius x Y := by
  rw [Multiplier.evaluate,Multiplier.evaluate,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [proportional hr (diff h hx hs) hz i,mul_left_comm]
  rfl

theorem tangent (h : Patch m U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ s U)
    (hz : ∀ y, radius y = 1 → s y = 0) (hr : radius x = 1)
    (ht : vector m s x 0 ≠ 0) {Y : Vec5} (hY : fderiv ℝ s x Y = 0) :
    fderiv ℝ radius x Y = 0 := by
  rw [normal_direction h hx hs hz hr] at hY
  refine (mul_eq_zero.mp hY).resolve_left fun he => ht ?_
  change grad m s x 0 = 0
  simp only [grad,proportional hr (diff h hx hs) hz,he,zero_mul,mul_zero,Finset.sum_const_zero]

variable {g : MetricField} {V : Set E}

theorem hessian_tangent (h : Patch (g ∘ coords) U) (hx : x ∈ U)
    (hr : radius x = 1) (hc : horizon ⊆ U) (hd : ContDiffOn ℝ ∞ radius U)
    (hs : ContDiffOn ℝ ∞ s U) (hz : ∀ y, radius y = 1 → s y = 0)
    (hg : Comparison.horizonFlat g) {Y : Vec5} (hy : fderiv ℝ radius x Y = 0) :
    quadForm5 (of (Hess (g ∘ coords) s x)) Y = 0 := by
  have hn : cov radius x ⬝ᵥ coords Y = 0 := by
    rw [dotProduct_comm]
    exact (Multiplier.evaluate _ _ _).symm.trans hy
  have hb := hn
  rw [cov_radius (zero_lt_one.trans_le hr.ge)] at hb
  have h₀ := hg _ _ hr hb
  rw [Comparison.hessian_coords] at h₀
  obtain ⟨w,hw⟩ := normal_remainder h hx hr hd hs hc hz
  change form (of (Hess (g ∘ coords) s x)) (coords Y) (coords Y) = 0
  rw [sub_eq_iff_eq_add.mp hw,Ref.form_add,Ref.form_add,Ref.form_pair,Ref.form_pair,
    Ref.form_scale,hn,h₀]
  ring

/-- The only geometric inputs beyond stationary vacuum and the initial
radial inequalities are a smooth defining function on a signed tube,
a smooth factorization and its unit-gravity normalization. -/
theorem face_of_normalized (h : StationaryVacuum g V) (hi : Comparison.horizonInput (g ∘ coords))
    (ho : IsOpen U) (hu : U ⊆ region V) (hc : horizon ⊆ U)
    (hs : ContDiffOn ℝ ∞ s U) (hf : ContDiffOn ℝ ∞ f U)
    (he : EqOn (pair (g ∘ coords) s s) (fun z => s z*f z) U)
    (hz : ∀ y ∈ U, s y = 0 ↔ radius y = 1)
    (hn : ∀ y ∈ horizon, let m := g ∘ coords
      vector m s y 0 ≠ 0 ∧ covDerivVec5 m (vector m s) (vector m s) y = vector m s y)
    (hx : x ∈ U) (hx' : s x = 0) : onFace (g ∘ coords) s f x := by
  have hp := patch h ho (hu.trans inter_subset_left)
  have hr := (hz x hx).mp hx'
  have hz' (y : Vec5) (hy : radius y = 1) : s y = 0 := (hz y (hc hy)).mpr hy
  have ht := (hn x hr).1
  have hd (y : Vec5) (hy : radius y = 1) : f y = 2 :=
    gravity hp (hc hy) hs hf he (hz' y hy) (hn y hy).1 (hn y hy).2
  refine ⟨hd _ hr,?_,ht,?_,?_⟩
  · have he' : fderiv ℝ s x (vector (g ∘ coords) s x) = 0 := by
      simp only [pair_vector,he hx,hx',zero_mul]
    have ht' := tangent hp hx hs hz' hr ht he'
    rw [← pair_vector]
    exact min_tangent hr (diff hp hx hf) (fun y hy => by rw [hd _ hr,hd _ hy]) _ ht'
  · intro Y hy hne
    exact h.spatial _ (hu hx).1 (coords Y) hy (by simpa using hne)
  · intro Y hy
    exact hessian_tangent hp hx hr hc ((region_radius V).mono hu) hs hz'
      (Comparison.total_geodesy h hi) (tangent hp hx hs hz' hr ht hy)

/-- One width, one constant and one threshold for both terms of the
horizon wave estimate. This is a pointwise statement for the conjugate v. -/
theorem wave_lower (h : Patch m U) (hk : IsCompact K) (hi : K ⊆ U)
    (hs : ContDiffOn ℝ ∞ s U) (hf : ContDiffOn ℝ ∞ f U)
    (he : EqOn (pair m s s) (fun z => s z * f z) U)
    (hz : ∀ x ∈ K, s x = 0 → onFace m s f x) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x ∈ K, 0 < s x → s x < δ →
      ∀ v : Scalar, (n:ℝ) * (c * ‖vector m v x‖^2) + (n:ℝ)^3/(4*s x^2) * v x^2 ≤
        principal m s (sigma s n) (mu s f n) v x +
          potential m s (sigma s n) (mu s f n) (psi m s f n) (massTerm s f n) x * v x^2 := by
  obtain ⟨c,hc,hp⟩ := compact_principal h hk hi hs hf he hz
  obtain ⟨δ,hd,n₀,hw⟩ := compact_potential h hk hi hs hf (fun _ hx => he (hi hx))
    (fun _ hx hx' => ⟨(hz _ hx hx').1,(hz _ hx hx').2.1⟩)
  refine ⟨min δ c,c,lt_min hd hc,hc,n₀,fun n hn x hx hx' hl v =>
    add_le_add (hp x hx hx' (lt_min_iff.mp hl).2 n (by positivity) v)
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  have h₀ := hw n hn x hx hx' (lt_min_iff.mp hl).1
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₀]

end Multiplier.Horizon

end TruthMines.Results.MyersPerryRigidity
