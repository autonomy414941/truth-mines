module
public import TruthMines.Results.MyersPerryRigidity.HorizonScaling
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform positivity of the rescaled horizon form by compactness. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
namespace Multiplier.Horizon

variable {m : Sym2Field5} {U K : Set Vec5} {x : Vec5} {s f : Scalar}

/-- Only data on the zero level. The fixed time coordinate selects a
complement to the null line on each tangent space. -/
def onFace (m : Sym2Field5) (s f : Scalar) (x : Vec5) : Prop :=
  f x = 2 ∧ pair m s f x = 0 ∧ vector m s x 0 ≠ 0 ∧
  (∀ Y : Vec5, Y 0 = 0 → Y ≠ 0 → 0 < quadForm5 (m x) Y) ∧
  ∀ Y : Vec5, fderiv ℝ s x Y = 0 → quadForm5 (of (Hess m s x)) Y = 0

theorem scaled_pos {u : Triple} (hx : s x = 0) (hz : onFace m s f x)
    (hc : constraint s f x u) (hu : u ≠ 0) :
    0 < scaled m s f x u := by
  have ht : fderiv ℝ s x u.1 = 0 := by rw [hc.2,hx,Real.sqrt_zero,zero_mul]
  obtain ⟨hf,hp,_,hsp,hH⟩ := hz
  simp only [scaled,hf,hp,hH _ ht,hx,Real.sqrt_zero,mul_zero,zero_mul,sub_zero]
  have ha := singular_block (2*u.2.1) u.2.2 0
  by_cases hY : u.1 = 0
  · have hn : u.2.1 ≠ 0 ∨ u.2.2 ≠ 0 := by
      by_contra! he
      exact hu (Prod.ext hY (Prod.ext he.1 he.2))
    have he : quadForm5 (m x) u.1 = 0 := by simp [hY,quadForm5,bilinForm5]
    rcases hn with h|h <;> nlinarith [sq_pos_of_ne_zero h]
  nlinarith [hsp u.1 hc.1 hY]

/-- A continuous quantity strictly positive on the product with the
unit sphere. The absolute values discard violations of the limiting
constraints. The denominator estimates the original vector directly. -/
def margin (m : Sym2Field5) (s f : Scalar) (x : Vec5) (u : Triple) :=
  max |s x| (min |vector m s x 0| (max |u.1 0|
    (max |fderiv ℝ s x u.1 - Real.sqrt (s x)*(u.2.2 - f x*u.2.1)|
      (scaled m s f x u / (1 + ‖rebuild m s x u‖^2)))))

theorem margin_pos {u : Triple} (hz : s x = 0 → onFace m s f x) (hu : u ≠ 0) :
    0 < margin m s f x u := by
  unfold margin
  by_cases hx : s x = 0
  · refine lt_max_of_lt_right (lt_min (abs_pos.mpr (hz hx).2.2.1) ?_)
    by_cases hy : u.1 0 = 0
    · apply lt_max_of_lt_right
      by_cases ht : fderiv ℝ s x u.1 = Real.sqrt (s x) * (u.2.2 - f x*u.2.1)
      · exact lt_max_of_lt_right (div_pos (scaled_pos hx (hz hx) ⟨hy,ht⟩ hu) (by positivity))
      exact lt_max_of_lt_left (abs_pos.mpr (sub_ne_zero.mpr ht))
    exact lt_max_of_lt_left (abs_pos.mpr hy)
  exact lt_max_of_lt_left (abs_pos.mpr hx)

theorem continuous_margin {P : Type*} [TopologicalSpace P]
    {a : P → Vec5} {u : P → Triple} (ha : Continuous a) (hu : Continuous u)
    (hi : ∀ p, a p ∈ U) (h : Patch m U) (hs : ContDiffOn ℝ ∞ s U)
    (hf : ContDiffOn ℝ ∞ f U) :
    Continuous (fun p => margin m s f (a p) (u p)) := by
  have co {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : Vec5 → F}
      (hv : ContDiffOn ℝ ∞ v U) : Continuous (fun p => v (a p)) :=
    hv.continuousOn.comp_continuous ha hi
  have hL : Continuous (fun p => vector m s (a p)) := by
    apply coords.symm.continuous.comp
    exact continuous_pi fun i => co (cd_grad h hs i)
  have hY := hu.fst
  have h₁ := hu.snd.fst
  have h₂ := hu.snd.snd
  have hY' (i : I) : Continuous (fun p => (u p).1 i) := (proj5CLM i).continuous.comp hY
  have hL' : Continuous (fun p => vector m s (a p) 0) := (proj5CLM 0).continuous.comp hL
  have ht := (co hs).sqrt
  have hB := (h₁.smul hL).add (ht.smul hY)
  have hd := (co (v := fderiv ℝ s) (hs.fderiv_of_isOpen h.ho (by simp))).clm_apply hY
  have hd' := (co (v := fderiv ℝ f) (hf.fderiv_of_isOpen h.ho (by simp))).clm_apply hY
  have hM : Continuous (fun p => quadForm5 (m (a p)) (u p).1) :=
    continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
      ((co (h.hg i j)).mul (hY' i)).mul (hY' j)
  have hH : Continuous (fun p => quadForm5 (of (Hess m s (a p))) (u p).1) :=
    continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
      ((co (cd_hess h hs i j)).mul (hY' i)).mul (hY' j)
  have hγ := co hf
  have hA := hγ.mul h₁
  have hQ : Continuous (fun p => scaled m s f (a p) (u p)) :=
    (((((((hA.pow 2).sub ((continuous_const.mul hA).mul h₂)).add
      (continuous_const.mul (h₂.pow 2))).sub
      ((continuous_const.mul (h₁.pow 2)).mul (co (cd_pair h hs hf)))).add (hγ.mul hM)).sub
      (((continuous_const.mul ht).mul h₁).mul hd')).sub (continuous_const.mul hH))
  exact (co hs).abs.max (hL'.abs.min ((hY' 0).abs.max
    ((hd.sub (ht.mul (h₂.sub hA))).abs.max
      (hQ.div (continuous_const.add (hB.norm.pow 2)) (fun p => by positivity)))))

theorem compact_margin (h : Patch m U) (hk : IsCompact K) (hi : K ⊆ U)
    (hs : ContDiffOn ℝ ∞ s U) (hf : ContDiffOn ℝ ∞ f U)
    (hz : ∀ x ∈ K, s x = 0 → onFace m s f x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ u : Triple, ‖u‖ = 1 → c ≤ margin m s f x u := by
  let D := K ×ˢ Metric.sphere (0 : Triple) 1
  have hc : IsCompact D := hk.prod (isCompact_sphere _ _)
  have ht : ContinuousOn (fun p : Vec5 × Triple => margin m s f p.1 p.2) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have ht' : Continuous (fun p : D => p.val) := continuous_subtype_val
    exact continuous_margin ht'.fst ht'.snd (fun p => hi p.property.1) h hs hf
  by_cases hd : D.Nonempty
  · obtain ⟨⟨x,u⟩,hx,he⟩ := hc.exists_isMinOn hd ht
    have hu : u ≠ 0 := by
      have hm : u ∈ Metric.sphere (0 : Triple) 1 := hx.2
      intro e
      simp [e] at hm
    refine ⟨_,margin_pos (hz x hx.1) hu,fun y hy v hv => ?_⟩
    exact he (show (y,v) ∈ D from ⟨hy,by simpa using hv⟩)
  exact ⟨1,zero_lt_one,fun y hy v hv => False.elim (hd ⟨(y,v),hy,by simpa using hv⟩)⟩

end Multiplier.Horizon

end TruthMines.Results.MyersPerryRigidity
