module

public import TruthMines.Results.WeylBlackLens.AdaptedGram
public import TruthMines.Results.WeylBlackLens.Opposite
public import TruthMines.Results.WeylBlackLens.PoleOrders
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The rank drop and the strictly positive poles away from the marked endpoint
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

variable {w : Weyl} {c : Line} {e : Rods} {i : ℝ} {d : End}

theorem Exterior.axis_or_corner (h : Exterior w c e)
    (hi : i ∈ d.cuts e) (hn : i ≠ 0) :
    (i = e.h ∧ 0 < e.h) ∨ ∃ r, Corner w (d.height e.h i) r := by
  by_cases ht : i = e.h
  · exact Or.inl ⟨ht,h.horizon.length.lt_of_ne (Ne.symm (ht ▸ hn))⟩
  right
  rcases (d.mem_cuts e i).mp hi with hm|hm
  · exact ⟨_,(h.axes d).corner _ (Finset.mem_erase.mpr ⟨ht,hm⟩)⟩
  · have hh : e.h-i ≠ e.h := fun he => hn (by linarith)
    have hc := (h.axes d.other).corner _ (Finset.mem_erase.mpr ⟨hh,hm⟩)
    rw [End.height_flip] at hc
    exact ⟨_,hc⟩

theorem Exterior.metric_exists (h : Exterior w c e) (hi : i ∈ d.cuts e) :
    ∃ G, Tendsto (fun x => w.g (0,d.height e.h x)) (𝓝[>] i) (𝓝 G) := by
  have ht := d.to_out e.h i
  by_cases hn : i = 0
  · subst i
    rcases h.horizon.length.eq_or_lt with hh|hh
    · obtain ⟨G,hg⟩ := h.horizon.puncture hh.symm d
      have he : d.height e.h 0 = 0 := by cases d <;> simp [End.height,← hh]
      rw [he] at ht
      exact ⟨_,hg.comp ht⟩
    · have hc := h.horizon.ends hh d.other
      rw [← d.height_zero] at hc
      exact ⟨_,hc.tendsto.comp (ht.mono_right (d.germ_le _))⟩
  rcases h.axis_or_corner hi hn with ⟨rfl,hp⟩|⟨r,hc⟩
  · exact ⟨_,(h.horizon.ends hp d).tendsto.comp (ht.mono_right (d.germ_le _))⟩
  · exact ⟨_,hc.continuous.tendsto.comp (ht.mono_right (d.germ_le _))⟩

theorem Exterior.closed_kernel (h : Exterior w c e) (hi : i ∈ cuts e)
    (hc : ContinuousAt (fun z => w.g (0,z)) i) (d : End) :
    w.g (0,i) *ᵥ (c.beside d i).n = 0 := by
  have hu : (d.germ i).NeBot := by cases d <;> simp [End.germ] <;> infer_instance
  have ht := hc.tendsto.mono_left (d.germ_le i)
  have hd := ((continuous_id.matrix_mulVec (continuous_const (y := (c.beside d i).n))).tendsto
    (w.g (0,i))).comp ht
  apply tendsto_nhds_unique hd
  apply tendsto_const_nhds.congr'
  filter_upwards [d.nearby hi,h.regular.side d _ hi] with z hz hg
  have hr := h.regular.rod z hz.1
  rw [hg] at hr
  exact hr.ker.symm

theorem Rod.gap_horizon {j : Rod} {m : Vec} (hj : j.frame i)
    (hn : j.n 0 = 0) (hm : m 0 = 1)
    (hk : w.g (0,i) *ᵥ j.n = 0) (hl : w.g (0,i) *ᵥ m = 0) : j.gap w i = 0 := by
  rw [gap,neg_eq_zero,← exists_mulVec_eq_zero_iff]
  refine ⟨m - (m ⬝ᵥ j.c) • j.n,?_,?_⟩
  · intro he
    have hh := congrFun he 0
    simp [hm,hn] at hh
  · rw [add_mulVec,mulVec_sub,mulVec_smul,hk,hl,smul_zero,sub_zero,zero_add,
      vecMulVec_mulVec,dotProduct_comm,sub_dotProduct,smul_dotProduct,hj.1,
      smul_eq_mul,mul_one,sub_self,MulOpposite.op_zero,zero_smul]

theorem Corner.gap_zero {r : ℝ} (h : Corner w i r) (j : Rod) : j.gap w i = 0 := by
  simp [Rod.gap,h.metric,time,det_fin_three,vecMulVec_apply]
  ring

end

/-! ## Strict simple poles at the nonzero sites from causality and continuity -/

namespace Exterior

variable {w : Weyl} {c : Line} {e : Rods} {i : ℝ} {d : End}

theorem horizon_vector (h : Exterior w c e) (hp : 0 < e.h) (d : End) :
    (c.beside d.other (d.height e.h e.h)).n 0 = 1 := by
  obtain ⟨he,hn,_⟩ := h.horizon.rod hp
  cases d
  · simpa only [End.other,End.height,sub_self] using! hn
  · simpa only [End.other,End.height,← he] using! hn

theorem horizon_gap (h : Exterior w c e) (hp : 0 < e.h) (d : End) :
    (c.beside d (d.height e.h e.h)).gap w (d.height e.h e.h) = 0 := by
  have hs := d.at_site (h.axes d).endpt
  have hk := h.closed_kernel hs (h.horizon.ends hp d)
  exact Rod.gap_horizon (h.regular.junction d _ hs).1
    (by rw [(h.axes d).direction _ (h.axes d).endpt]; rfl)
    (h.horizon_vector hp d) (hk d) (hk d.other)

theorem gap_zero (h : Exterior w c e) (hi : i ∈ d.cuts e) (hn : i ≠ 0) :
    Tendsto (fun x => (c.beside d (d.height e.h i)).gap w (d.height e.h x)) (𝓝[>] i) (𝓝 0) := by
  have ha : ContinuousAt (fun z => w.g (0,z)) (d.height e.h i) ∧
      (c.beside d (d.height e.h i)).gap w (d.height e.h i) = 0 := by
    rcases h.axis_or_corner hi hn with ⟨rfl,hp⟩|⟨_,hc⟩
    · exact ⟨h.horizon.ends hp d,h.horizon_gap hp d⟩
    · exact ⟨hc.continuous,hc.gap_zero _⟩
  have ht := ha.1.tendsto.comp ((d.to_out e.h i).mono_right (d.germ_le _))
  rw [← ha.2]
  exact ((continuous_id.matrix_det.tendsto _).comp (ht.add_const _)).neg

theorem outside_axis (h : Exterior w c e) (hi : i ∈ d.cuts e)
    (hn : i ≠ 0 ∨ e.h = 0) :
    ∀ᶠ x in 𝓝[>] i, d.height e.h x < 0 ∨ e.h < d.height e.h x := by
  have split : e.h ≤ i ∨ i < 0 := by
    rcases (d.mem_cuts e i).mp hi with hi|hi
    · exact Or.inl ((h.axes d).bounds _ hi).1
    have he := ((h.axes d.other).bounds _ hi).1
    rcases hn with hn|hn
    · right; exact lt_of_le_of_ne (by linarith) hn
    · by_cases h0 : i = 0
      · left; exact hn.le.trans h0.ge
      · right; exact lt_of_le_of_ne (by linarith) h0
  rcases split with he|he
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have ht := he.trans_lt (mem_Ioi.mp hx)
    cases d
    · exact Or.inl (sub_neg.mpr ht)
    · exact Or.inr ht
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he)] with x hx
    change x < 0 at hx
    cases d
    · exact Or.inr (show e.h < e.h-x by linarith)
    · exact Or.inl hx

theorem axis_positive (h : Exterior w c e) (hi : i ∈ d.cuts e) (hn : i ≠ 0 ∨ e.h = 0) :
    ∀ᶠ x in 𝓝[>] i, 0 < (c.beside d (d.height e.h i)).scale (d.height e.h x) := by
  filter_upwards [h.above_cut hi,h.outside_axis hi hn] with x hx hz
  have hc := h.causal _ hx.1 hz
  rw [hx.2.2.1] at hc
  exact Rod.positive_scale h.regular.vac hx.2.1 hc

theorem simple_positive (h : Exterior w c e) (hi : i ∈ d.cuts e) (hn : i ≠ 0) :
    ∃ b > 0, Tendsto (fun x => (x-i)*(c.beside d (d.height e.h i)).scale (d.height e.h x))
      (𝓝[>] i) (𝓝 b) := by
  obtain ⟨f,hf,he⟩ := h.scale_clear hi
  obtain ⟨b,hb⟩ := simple_limit hf hi (.inr hn)
  have ht : Tendsto (fun x => (x-i)*(c.beside d (d.height e.h i)).scale (d.height e.h x))
      (𝓝[>] i) (𝓝 b) := hb.congr' (by filter_upwards [he] with x hx using congrArg ((x-i)*·) hx)
  refine ⟨b,?_,ht⟩
  have hp : 0 ≤ b := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,h.axis_positive hi (.inl hn)] with x hx hu
    exact (mul_pos (sub_pos.mpr (mem_Ioi.mp hx)) hu).le
  apply hp.lt_of_ne
  intro hz
  obtain ⟨v,hv⟩ := one_lower hf he (by rwa [hz])
  have hh := hv.mul (h.gap_zero hi hn)
  rw [mul_zero] at hh
  apply (zero_ne_one : (0:ℝ) ≠ 1)
  apply tendsto_nhds_unique hh
  apply tendsto_const_nhds.congr'
  filter_upwards [h.above_cut hi] with x hx using (Rod.scale_gap h.regular.vac hx.2.1).symm

end Exterior

/-! ## The first-order corner expansion of the surviving metric -/

theorem Exterior.metric_jet {w : Weyl} {c : Line} {d : End} {e : Rods} {i r : ℝ}
    (H : Exterior w c e) (hi : i ∈ d.cuts e)
    (hc : Corner w (d.height e.h i) r) :
    ∃ M : Mat, Tendsto (fun x => (x-i)⁻¹ •
      (-w.g (0,d.height e.h x) - r^2 • vecMulVec time time)) (𝓝[>] i) (𝓝 M) := by
  obtain ⟨M,hM⟩ := H.g_slope hi hc.continuous
  refine ⟨-M,hM.neg.congr fun x => ?_⟩
  rw [hc.metric]
  module

theorem Corner.metric_limit {w : Weyl} {d : End} {h i r : ℝ}
    (hc : Corner w (d.height h i) r) :
    Tendsto (fun x => -w.g (0,d.height h x)) (𝓝[>] i) (𝓝 (r^2 • vecMulVec time time)) := by
  have ht := (hc.continuous.tendsto.comp
    ((d.to_out h i).mono_right (d.germ_le _))).neg
  simpa only [hc.metric,neg_smul,neg_neg] using! ht

theorem det_first_order (D : Mat) (v : Vec) {t : ℝ} (ht : t ≠ 0) (a : ℝ) :
    (D + a • vecMulVec v v).det =
      t^3 * (t⁻¹ • D).det +
        t * (t*a) * ((t⁻¹ • D + vecMulVec v v).det - (t⁻¹ • D).det) := by
  have he : D + a • vecMulVec v v = t • (t⁻¹ • D + (a/t) • vecMulVec v v) := by
    rw [smul_add,smul_inv_smul₀ ht,smul_smul,mul_div_cancel₀ _ ht]
  rw [he,det_smul,Rod.det_update,Fintype.card_fin]
  field_simp
  ring

theorem det_vanish {f g : ℝ → Mat} {b : ℝ → Vec} {a : ℝ → ℝ} {i l : ℝ}
    {G : Mat} {v : Vec} (h : ∀ᶠ x in 𝓝[>] i, f x = g x + a x • vecMulVec (b x) (b x))
    (hg : Tendsto (fun x => (x-i)⁻¹ • g x) (𝓝[>] i) (𝓝 G))
    (ha : Tendsto (fun x => (x-i)*a x) (𝓝[>] i) (𝓝 l))
    (hb : Tendsto b (𝓝[>] i) (𝓝 v)) :
    Tendsto (fun x => (f x).det) (𝓝[>] i) (𝓝 0) := by
  have hd := (continuous_id.matrix_det.tendsto _).comp hg
  have he := (continuous_id.matrix_det.tendsto _).comp (hg.add (dyad_limit hb hb))
  have ht := (((approach_zero i).pow 3).mul hd).add (((approach_zero i).mul ha).mul (he.sub hd))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,add_zero] at ht
  apply ht.congr'
  filter_upwards [h,self_mem_nhdsWithin] with x hx hi
  rw [hx,det_first_order _ _ (sub_pos.mpr (mem_Ioi.mp hi)).ne']
  rfl

end

end TruthMines.Results.WeylBlackLens
