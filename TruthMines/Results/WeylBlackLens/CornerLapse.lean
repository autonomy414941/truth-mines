module

public import TruthMines.Results.WeylBlackLens.AxisPoles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-sided period slopes and the opposite time entry at a corner
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

variable {w : Weyl} {c : Line} {e : Rods} {d : End} {i a h : ℝ}

theorem loss_out (hl : loss w c d (d.height h i) a) :
    Tendsto (fun x => (c.beside d (d.height h i)).gap w (d.height h x)/(x-i))
      (𝓝[>] i) (𝓝 a) := by
  unfold loss at hl
  simpa only [Function.comp_def,End.separation] using! hl.comp (d.to_out h i)

theorem loss_in (hl : loss w c d.other (d.height h i) a) :
    Tendsto (fun x => (c.beside d.other (d.height h i)).gap w (d.height h x)/(i-x))
      (𝓝[<] i) (𝓝 a) := by
  unfold loss at hl
  simpa only [Function.comp_def,End.sign_other,neg_mul,End.separation,neg_sub] using!
    hl.comp (d.to_in h i)

theorem scale_of_loss {S : Finset ℝ} {j : Rod} {l : Filter ℝ} {f g : ℝ → ℝ}
    (hw : w.Vacuum S) (hr : ∀ᶠ x in l, j.Regular w (f x)) (ha : a ≠ 0)
    (ht : Tendsto (fun x => j.gap w (f x)/g x) l (𝓝 a)) :
    Tendsto (fun x => g x * j.scale (f x)) l (𝓝 a⁻¹) := by
  apply (ht.inv₀ ha).congr'
  filter_upwards [hr] with x hx
  rw [Rod.scale_eq hw hx,inv_div,div_eq_mul_inv]

end

/-! ## Elementary flatness expressed through the surviving circumference -/

section

variable {w : Weyl} {c : Line} {d : End} {i r : ℝ} {e : Rods}

theorem End.orient (d : End) (h i : ℝ) :
    Tendsto (d.height h) (d.germ i) (𝓝[>] (d.height h i)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨((d.height_cont h).tendsto i).mono_left (d.germ_le _),?_⟩
  filter_upwards [d.toward i] with z hz
  change d.height h i < d.height h z
  rwa [← d.before_height h,End.height_twice,End.height_twice]

theorem Exterior.oriented_slope (H : Exterior w c e) (hi : i ∈ cuts e)
    (hc : Corner w i r) (d : End) :
    ∃ M : Mat, Tendsto (fun z => (d.sign*(z-i))⁻¹ • (w.g (0,z)-w.g (0,i)))
      (d.germ i) (𝓝 M) := by
  obtain ⟨M,hm⟩ := H.g_slope ((d.locate' e i).mpr hi) (by rw [End.height_twice]; exact hc.continuous)
  refine ⟨M,?_⟩
  simpa only [Function.comp_def,End.height_twice,End.height_change] using!
    hm.comp (d.orient e.h i)

theorem Corner.time_norm (hc : Corner w i r) (d : End) :
    Tendsto (fun z => time ⬝ᵥ w.g (0,z) *ᵥ time) (d.germ i) (𝓝 (-(r^2))) := by
  have ht := ((pair_cont time time).tendsto _).comp
    (hc.continuous.tendsto.mono_left (d.germ_le i))
  rw [hc.metric,smul_mulVec,dotProduct_smul,smul_eq_mul,dyad_pair,time_dot] at ht
  have he : time 0 = 1 := rfl
  simpa only [he,mul_one] using! ht

theorem Exterior.cross_small (H : Exterior w c e) (hi : i ∈ cuts e)
    (hc : Corner w i r) (d : End) (u : ℤ × ℤ) :
    Tendsto (fun z => (time ⬝ᵥ w.g (0,z) *ᵥ rotation u)^2 / (d.sign*(z-i)))
      (d.germ i) (𝓝 0) := by
  have hz : time ⬝ᵥ w.g (0,i) *ᵥ rotation u = 0 := by
    rw [hc.metric,smul_mulVec,dotProduct_smul,smul_eq_mul,dyad_pair,time_dot,time_dot]
    simp [rotation]
  obtain ⟨M,hm⟩ := H.oriented_slope hi hc d
  have ht := ((pair_cont time (rotation u)).tendsto _).comp
    (hc.continuous.tendsto.mono_left (d.germ_le i))
  rw [hz] at ht
  have he := ht.mul (((pair_cont time (rotation u)).tendsto _).comp hm)
  rw [zero_mul] at he
  apply he.congr
  intro z
  simp only [Function.comp_apply,smul_mulVec,dotProduct_smul,sub_mulVec,dotProduct_sub,
    hz,sub_zero,smul_eq_mul]
  ring

theorem Exterior.circle_loss {a b : ℝ} (H : Exterior w c e) (hi : i ∈ cuts e)
    (hc : Corner w i r) (hs : circle w c d i r a b) : loss w c d i (b*r/a) := by
  obtain ⟨u,hu,ht⟩ := hs
  have he := (H.cross_small hi hc d u).sub ((hc.time_norm d).mul ht)
  have hr := hc.positive
  rw [show 0 - -(r^2)*(b/(a*r)) = b*r/a by field_simp; ring] at he
  apply he.congr'
  filter_upwards [d.nearby hi,H.regular.side d _ hi] with z hz hg
  have ha := H.regular.rod z hz.1
  rw [hg] at ha
  rw [Rod.adapted_gap ha (H.regular.vac.symmetry _ le_rfl) hu,sub_div,mul_div_assoc]

end

/-! ## The inverse time limit from the stationary norm at a corner -/

namespace Exterior

variable {w : Weyl} {c : Line} {e : Rods} {d : End} {i r : ℝ}

theorem outer_scale {a b : ℝ} (h : Exterior w c e) (hi : i ∈ d.sites e)
    (hc : Corner w (d.height e.h i) r) (ha : 0 < a) (hb : 0 < b)
    (hs : circle w c d (d.height e.h i) r a b) :
    Tendsto (fun x => (x-i)*(c.beside d (d.height e.h i)).scale (d.height e.h x))
      (𝓝[>] i) (𝓝 (a/(b*r))) := by
  rw [← inv_div]
  exact scale_of_loss h.regular.vac ((h.above_cut (d := d) (Side.near hi)).mono
    fun _ hg => hg.2.1) (div_pos (mul_pos hb hc.positive) ha).ne'
      (loss_out (h.circle_loss (d.at_site hi) hc hs))

theorem inner_scale {a b : ℝ} (h : Exterior w c e) (hi : i ∈ d.sites e)
    (hc : Corner w (d.height e.h i) r) (ha : 0 < a) (hb : 0 < b)
    (hs : circle w c d.other (d.height e.h i) r a b) :
    Tendsto (fun x => (i-x)*(c.beside d.other (d.height e.h i)).scale (d.height e.h x))
      (𝓝[<] i) (𝓝 (a/(b*r))) := by
  rw [← inv_div]
  exact scale_of_loss h.regular.vac ((h.below_cut (d := d) (Side.near hi)).mono
    fun _ hg => hg.2.1) (div_pos (mul_pos hb hc.positive) ha).ne'
      (loss_in (h.circle_loss (d.at_site hi) hc hs))

theorem residue_det (h : Exterior w c e) (hi : i ∈ d.sites e)
    (hn : i ≠ 0) (hc : Corner w (d.height e.h i) r) :
    Tendsto (fun x => ((c.beside d (d.height e.h i)).value w (d.height e.h x) -
      r^2 • vecMulVec time time).det) (𝓝[>] i) (𝓝 0) := by
  have hs : i ∈ d.cuts e := Side.near hi
  obtain ⟨M,hM⟩ := h.metric_jet hs hc
  obtain ⟨_,_,hbnd⟩ := h.simple_positive hs hn
  have hb := (h.regular.junction d _ (d.at_site hi)).2.tendsto.comp
    ((d.to_out e.h i).mono_right (d.germ_le _))
  apply det_vanish (g := fun x => -w.g (0,d.height e.h x) - r^2 • vecMulVec time time)
    (a := fun x => (c.beside d (d.height e.h i)).scale (d.height e.h x))
    (b := fun x => (c.beside d (d.height e.h i)).b (d.height e.h x))
    _ hM hbnd hb
  filter_upwards with x
  exact add_sub_right_comm _ _ _

theorem time_limit (h : Exterior w c e) (hi : i ∈ d.sites e)
    (hn : i ≠ 0) (hc : Corner w (d.height e.h i) r) :
    Tendsto (fun x => r^2*spectral c e d.other (e.h-x) 0 0 - 1)
      (𝓝[>] i) (𝓝 0) := by
  have ha : i ∈ d.cuts e := Side.near hi
  apply (h.residue_det hi hn hc).congr'
  filter_upwards [h.above_value ha,h.above_cut ha] with x hx hg
  have hs := d.side_subset (cuts e) (d.height e.h i)
  rw [← h.shifted d hg.1,shift_fixed hx
    (Line.walk_det h.regular.toRaw d hs (fun he => hg.1 (hs he)))
    (h.fixed_time d ((h.axes d).bounds _ hi).1 _)]

theorem lapse (h : Exterior w c e) (hi : i ∈ (d.sites e).erase e.h) :
    Tendsto (fun x => spectral c e d.other (e.h-x) 0 0) (𝓝[≠] i)
      (𝓝 (1/(d.chain e).lapse i ^ 2)) := by
  have hl := (h.axes d).corner _ hi
  have hm := h.mero d.other (e.h-i) 0 0
  apply from_right (hm.comp_analyticAt (g := fun x => e.h-x)
    (analyticAt_const.sub analyticAt_id))
  have hit := (Finset.mem_erase.mp hi).2
  have hn := h.horizon.length.trans_lt (((h.axes d).bounds i hit).1.lt_of_ne
    (Finset.mem_erase.mp hi).1.symm)
  have ht := ((h.time_limit hit hn.ne' hl).add_const 1).div_const
    ((d.chain e).lapse i ^ 2)
  have he := hl.positive.ne'
  simpa [mul_div_cancel_left₀ _ (pow_ne_zero 2 he)] using! ht

end Exterior

end

end TruthMines.Results.WeylBlackLens
