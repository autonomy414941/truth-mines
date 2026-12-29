module

public import TruthMines.Core.Analysis.VanishingOrder
public import TruthMines.Results.ErnstFiberRigidity.Level
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.ErnstFiberRigidity

/-! # From invariance of an ideal to flatness on a horizontal radial disk -/

def horizontal (g : Sym2Field4) (i : Jx) (f : Scalar) : Scalar :=
  fun p => part i f p + A g i.succ p * part 2 f p

def diskMap (Z : Height) (p : Vec4) : Plane → Vec4 := liftPt p (heightAt Z p)

abbrev SmoothGerm (f : Scalar) (p : Vec4) := ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q

structure Invariant (g : Sym2Field4) (p : Vec4) (I : Scalar → Prop) : Prop where
  smooth : ∀ f, I f → SmoothGerm f p
  zero : ∀ f, I f → f p = 0
  dx : ∀ f, I f → I (horizontal g 0 f)
  dy : ∀ f, I f → I (horizontal g 1 f)

variable {g : Sym2Field4} {U R : Set Vec4} {p : Vec4} {Z : Height}
  {I : Scalar → Prop} {f : Scalar} {n : ℕ}

lemma horizontal_smooth (h : Stationary g U) (hr : Regular g U p)
    (hf : ContDiffAt ℝ ∞ f p) (i : Jx) : ContDiffAt ℝ ∞ (horizontal g i f) p :=
  (part_smoothAt hf i).add ((h.smoothA hr i.succ).mul (part_smoothAt hf 2))

lemma disk_zero (hz : IsLift (A g 1) (A g 2) p Z) : diskMap Z p 0 = p := by
  simp only [diskMap, liftPt, heightAt, hz.initial.self_of_nhds, pt_zero]

lemma disk_smooth (hz : IsLift (A g 1) (A g 2) p Z) :
    ∀ᶠ w in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ (diskMap Z p) w :=
  (near_slice hz.smooth).mono fun _ hw => smooth_liftPt p (slice_smooth hw)

lemma disk_limit (hz : IsLift (A g 1) (A g 2) p Z) :
    Tendsto (diskMap Z p) (𝓝 (0 : Plane)) (𝓝 p) := by
  simpa only [disk_zero hz] using (disk_smooth hz).self_of_nhds.continuousAt.tendsto

lemma lift_radial (hz : IsLift (A g 1) (A g 2) p Z) (hf : SmoothGerm f p) :
    ∀ᶠ w in 𝓝 (0 : Plane),
      along w (f ∘ diskMap Z p) w =
        w.1 * horizontal g 0 f (diskMap Z p w) +
        w.2 * horizontal g 1 f (diskMap Z p w) := by
  filter_upwards [near_slice hz.smooth, near_slice hz.radial, (disk_limit hz).eventually hf]
    with w hw hr hd
  have hs : ContDiffAt ℝ ∞ (heightAt Z p) w := slice_smooth hw
  have ha : along w (heightAt Z p) w =
      w.1 * A g 1 (diskMap Z p w) + w.2 * A g 2 (diskMap Z p w) := hr
  have he := chain_lift (q := p) (hd.differentiableAt (by simp)) hs w
  unfold diskMap at *
  rw [he, ha, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [horizontal, part, pderiv4, smul_eq_mul]
  change _ = w.1 * (fderiv ℝ f _ (basisVec4 1) + A g 1 _ * fderiv ℝ f _ (basisVec4 3)) +
    w.2 * (fderiv ℝ f _ (basisVec4 2) + A g 2 _ * fderiv ℝ f _ (basisVec4 3))
  ring

lemma lift_raise (hz : IsLift (A g 1) (A g 2) p Z) (hf : SmoothGerm f p) (h0 : f p = 0)
    (hx : Order n (horizontal g 0 f ∘ diskMap Z p))
    (hy : Order n (horizontal g 1 f ∘ diskMap Z p)) :
    Order (n+1) (f ∘ diskMap Z p) := by
  apply radial_order
  · filter_upwards [disk_smooth hz, (disk_limit hz).eventually hf] with w hw hd
    exact (hd.comp w hw).differentiableAt (by simp)
  · rw [Function.comp_apply, disk_zero hz, h0]
  obtain ⟨C,hc,hs⟩ := order_bound_iff.mp hx
  obtain ⟨B,hb,ht⟩ := order_bound_iff.mp hy
  refine order_bound_iff.mpr ⟨C+B, add_nonneg hc hb, ?_⟩
  filter_upwards [hs, ht, lift_radial hz hf] with w hw hw' he
  dsimp only [Function.comp_apply] at hw hw' ⊢
  change ‖along w (f ∘ diskMap Z p) w‖ ≤ _
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, add_mul, pow_succ]
  have h1 := mul_le_mul (norm_fst_le w) hw (norm_nonneg _) (norm_nonneg _)
  have h2 := mul_le_mul (norm_snd_le w) hw' (norm_nonneg _) (norm_nonneg _)
  linarith only [h1,h2]

lemma Invariant.flat (h : Invariant g p I) (hz : IsLift (A g 1) (A g 2) p Z)
    (hf : I f) : Flat (f ∘ diskMap Z p) := by
  intro n
  induction n generalizing f with
  | zero =>
    apply order_zero
    rw [ContinuousAt, Function.comp_apply, disk_zero hz]
    exact (h.smooth f hf).self_of_nhds.continuousAt.tendsto.comp (disk_limit hz)
  | succ n ih =>
    exact lift_raise hz (h.smooth f hf) (h.zero f hf) (ih (h.dx f hf)) (ih (h.dy f hf))

lemma invariant_spatial (h : Stationary g U) (hr : ∀ q ∈ R, Regular g U q)
    (hp : p ∈ R) : Invariant g p (fun f => ∀ n, Jets R n f) := by
  have hd (i : Jx) (f : Scalar) (hf : ∀ n, Jets R n f) (n : ℕ) :
      Jets R n (horizontal g i f) := by
    have hs : Smooth R (A g i.succ) := fun q hq =>
      (h.regular_nhds (hr q hq)).mono fun _ ht => h.smoothA ht _
    exact ((hf (n+1)).lower i).add (((hf (n+1)).lower 2).mul hs)
  exact ⟨fun _ hf => (hf 0).sm p hp, fun _ hf => (hf 0).zero hp, hd 0, hd 1⟩

end TruthMines.Results.ErnstFiberRigidity
end
