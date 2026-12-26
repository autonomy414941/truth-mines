module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseOperations
public import TruthMines.Results.SubextremalKerrHorizonGluing.ScaledInverse
public import TruthMines.Results.SubextremalKerrHorizonGluing.LinearizedRicci

/-!
# The inverse metric as a stationary germ
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


abbrev MatrixFamily := ℝ → Sym2Field4

structure Metric (κ μ : ℝ) (o : Vec4) (n : ℕ) (G : MatrixFamily)
    (g u : Sym2Field4) : Prop where
  field : ∀ i j, Pair κ μ o n (rate κ i + rate κ j) (fun x z => G x z i j)
    (fun z => g z i j) (fun z => u z i j)
  det : (g o).det ≠ 0

namespace Metric

variable {κ μ : ℝ} {o : Vec4} {n : ℕ} {G : MatrixFamily} {g u : Sym2Field4}

def response (κ μ : ℝ) (G : MatrixFamily) (z : Vec4) : Mat :=
  Matrix.of fun i j => moment κ (-(rate κ i + rate κ j)+μ)
    (fun x w => (G x w)⁻¹ i j) z

lemma nonsing (h : Metric κ μ o n G g u) :
    ∀ᶠ z in 𝓝 o, (g z).det ≠ 0 ∧ ∀ t ∈ spanT, (G 0 (boost κ t z)).det ≠ 0 ∧
      ∀ i j, (G 0 (boost κ t z))⁻¹ i j =
        Real.exp (-(rate κ i + rate κ j)*t) * (g z)⁻¹ i j := by
  have hb := eventually_all.mpr fun i => eventually_all.mpr fun j => (h.field i j).base
  have hc : ContinuousAt (fun z => (g z).det) o := by
    have h0 : (0 : ℝ) ∈ spanT := by norm_num [spanT,uIcc]
    apply (det_smooth (n := 1) ?_).continuousAt
    intro i j
    have hr := (h.field i j).reg 0 h0
    rw [boost_zero] at hr
    have hd : ContDiffAt ℝ 1 (fun z => G 0 z i j) o :=
      (hr.of_le (by simp)).comp o (contDiffAt_const.prodMk contDiffAt_id)
    exact hd.congr_of_eventuallyEq (h.field i j).base.at_zero.symm
  filter_upwards [hc.eventually_ne h.det,hb] with z hz hzb
  exact ⟨hz,fun t ht => scaled_inv hz (rate κ) t (fun i j => hzb i j t ht)⟩

lemma inverse_aux (h : Metric κ μ o n G g u) (i j : Fin 4) :
    Pair κ μ o n (-(rate κ i + rate κ j)) (fun x z => (G x z)⁻¹ i j)
      (fun z => (g z)⁻¹ i j) (fun z => response κ μ G z i j) := by
  refine ⟨fun t ht => ?_,h.nonsing.mono fun _ hz t ht => (hz.2 t ht).2 i j,.rfl⟩
  exact inv_smooth (M := fun p : ℝ × Vec4 => G p.1 p.2)
    (fun a b => (h.field a b).reg t ht)
    ((h.nonsing.self_of_nhds.2 t ht).1) i j

lemma inverse_identity (h : Metric κ μ o n G g u) (i j : Fin 4) :
    (fun z => (u z * (g z)⁻¹ + g z * response κ μ G z) i j) =ᶠ[𝓝 o] fun _ => 0 := by
  have hh := Pair.sum fun k =>
    (((h.field i k).mul (h.inverse_aux k j)).reindex
      (e := rate κ i - rate κ j) (by ring))
  have hr : ∀ᶠ z in 𝓝 o, ∀ a b, Regular κ z n (fun x w => G x w a b) :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => (h.field a b).reg.near
  have he := hh.constant_along (by
    filter_upwards [h.nonsing,hr] with z hz hreg
    intro t ht
    have hd : ContinuousAt (fun x => (G x (boost κ t z)).det) 0 := by
      apply (det_smooth (n := 1) ?_).continuousAt
      intro a b
      have hs : ContDiffAt ℝ 1 (Function.uncurry (fun x w => G x w a b)) (0,boost κ t z) :=
        ((hreg a b) t ht).of_le (by simp)
      exact hs.comp (f := fun x : ℝ => (x,boost κ t z)) (0:ℝ)
        (contDiffAt_id.prodMk contDiffAt_const)
    filter_upwards [hd.eventually_ne (hz.2 t ht).1] with x hx
    change (G x (boost κ t z) * (G x (boost κ t z))⁻¹) i j =
      (G 0 (boost κ t z) * (G 0 (boost κ t z))⁻¹) i j
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hz.2 t ht).1)])
  simpa only [Matrix.add_apply,Matrix.mul_apply,Finset.sum_add_distrib] using he

lemma inverse (h : Metric κ μ o n G g u) (i j : Fin 4) :
    Pair κ μ o n (-(rate κ i + rate κ j)) (fun x z => (G x z)⁻¹ i j)
      (fun z => (g z)⁻¹ i j) (fun z => linInv4 g u z i j) := by
  refine (h.inverse_aux i j).congr .rfl ?_
  have he := eventually_all.mpr fun a => eventually_all.mpr fun b => h.inverse_identity a b
  filter_upwards [h.nonsing,he] with z hz hze
  have hm : u z * (g z)⁻¹ + g z * response κ μ G z = 0 := by
    ext a b
    exact hze a b
  have hv := congrArg ((g z)⁻¹ * ·) hm
  rw [mul_add,← mul_assoc,← mul_assoc,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hz.1),one_mul,mul_zero] at hv
  have hh : response κ μ G z = linInv4 g u z := eq_neg_of_add_eq_zero_left
    (add_comm _ _ |>.trans hv)
  rw [hh]

end Metric


end TruthMines.SubextremalKerrHorizonGluing.Pulse
