module

public import TruthMines.Results.RadialProjections.Parity

/-!
# Combining radial cancellation with angular attenuation
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d n p k : ℕ} [NeZero d] {u w : Space d} {g : ℝ → ℝ} {a s t h B L : ℝ}

lemma signal_monomial (hn : n ≤ k) (c : ℝ) (u : Space d) (h t : ℝ) :
    signal 1 h k u (fun x => c * x^n) t = 0 := by
  have he := signal_power 1 h k u (monomial (Nat.lt_succ_of_le hn) 1) t
  simp only [signal,Plates.read,one_mul,zero_mul,abs_nonpos_iff,sub_eq_zero] at he
  rw [signal,Plates.read,Plates.read,integral_const_mul,integral_const_mul,he,sub_self]

lemma masked (hn : n ≤ k) (hc : Continuous g) (c : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x : ℝ, |x| ≤ a → |g x - c * x^n| ≤ B)
    (hu : ∀ b, ∀ᵐ x ∂strata d 1 h k b, |⟪x,u⟫ + t| ≤ a)
    (he : coord u = 0 ∨ ∀ z, ⟪lateral 1 z,u⟫ = h * coord u * ⟪z,w⟫) :
    |signal 1 h k u g t| ≤ 2*B * (d+2:ℝ)^k / (1+‖w‖)^k := by
  let P := fun x : ℝ => c * x^n
  let F := fun x => max (-B) (min B (g x - P x))
  have hf : Continuous F := by unfold F P; fun_prop
  have hr (b : Bool) : Plates.read (strata d 1 h k b) u F t =
      Plates.read (strata d 1 h k b) u g t - Plates.read (strata d 1 h k b) u P t := by
    have hi := band_inside d 1 h k b
    rw [Plates.read,Plates.read,Plates.read,← integral_sub (hi.int (by fun_prop)) (hi.int (by unfold P; fun_prop))]
    apply integral_congr_ae
    filter_upwards [hu b] with x hx
    have hh := abs_le.mp (hb _ hx)
    exact (congrArg (max (-B)) (min_eq_right hh.2)).trans (max_eq_right hh.1)
  have heq : signal 1 h k u F t = signal 1 h k u g t := by
    have hz : signal 1 h k u P t = 0 := signal_monomial hn c u h t
    rw [signal,hr,hr,signal]
    unfold signal at hz
    linarith
  have hF (x : ℝ) : |F x| ≤ B :=
    abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  have hzero (y : ℝ) : |signal 1 h 0 u F y| ≤ 2*B := by
    simp only [signal,Plates.read,strata,integral_dirac]
    rw [two_mul]
    exact (abs_sub ..).trans (add_le_add (hF _) (hF _))
  rw [← heq]
  simpa only [zero_add] using signal_iterate 1 h 0 k hf hzero he t

def steps (d p : ℕ) := p + (d+1)

def price (d p : ℕ) :=
  4 * (d+2:ℝ)^(steps d p) * (128 * extent (steps d p))^p

omit [NeZero d] in
lemma price_pos (d p : ℕ) : 0 < price d p := by
  unfold price
  have := extent_pos (steps d p)
  positivity

lemma projection_price (hp : 0 < p) (hs : (p:ℝ) < s) (hg : Growth g p L)
    (hh : 0 < h) (he : coord u = 0 ∨ ∀ z, ⟪lateral 1 z,u⟫ = h * coord u * ⟪z,w⟫)
    (hu : ∀ b, ∀ᵐ x ∂strata d 1 h (steps d p) b,
      |⟪x,u⟫ + t| ≤ 128 * extent (steps d p) * h * (1+‖w‖)) :
    |signal 1 h (steps d p) u (parity p (transform s g)) t| ≤
      L * price d p * h^p * decay 0 w := by
  have hc : Continuous (parity p (transform s g)) := by
    rw [parity_transform hg hp hs]
    exact hg.parity.continuous hp hs
  have hL := hg.nn
  have hE := extent_pos (steps d p)
  obtain ⟨c,hc'⟩ := hg.polynomial hp hs
    (by positivity : 0 < 128 * extent (steps d p) * h * (1+‖w‖))
  refine (masked (by unfold steps; omega) hc c (by positivity) hc' hu he).trans_eq ?_
  rw [price,decay_formula,steps,pow_add (1+‖w‖)]
  have hw : 0 < 1+‖w‖ := by positivity
  simp only [mul_pow]
  field_simp
  ring

end TruthMines.RadialProjections
