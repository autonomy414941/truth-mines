module

public import TruthMines.Results.OpenErnstMap.Change
public import TruthMines.Results.OpenErnstMap.Signs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.OpenErnstMap

/-! # Keeping the two signs on nearby norm levels -/

open Metric

def Radius (g : Sym2Field4) (U : Set Vec4) (ψ : Scalar) (p : Vec4) : Prop :=
  ∃ (N : ℕ) (c R : ℝ), 0 < N ∧ 0 < c ∧ 0 < R ∧
    ∀ r : ℝ, 0 < r → r < R → ∀ b a : ℝ, |b| + |a - ψ p| < c * r ^ N →
    ∃ q ∈ U, q 0 = p 0 ∧ dist q p < r ∧ X g q = b ∧ ψ q = a

def Keep (g : Sym2Field4) (U : Set Vec4) (ψ : Scalar) (p : Vec4) (L : ℝ)
    (F : Plane → ℂ) (H : Box → Vec4) (M δ : ℝ) (n : ℕ) (r b : ℝ) :=
  ∀ w ∈ ball (0:Plane) (M*r),
    Target g U ψ p L H (w,b) ∧ ‖(w,b)‖ < (M+1)*r ∧
      |ψ (H (w,b)) - ψ p - (F w).im| ≤ δ/2 * r^n

variable {g : Sym2Field4} {U : Set Vec4} {ψ : Scalar} {p : Vec4} {Z : Height}
  {n : ℕ} {L : ℝ} {F : Plane → ℂ} {H : Box → Vec4} {M δ : ℝ}

lemma small_box (hn : 0 < n) (hm : 0 < M) {r b : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hb : |b| < r^n) {w : Plane} (hw : w ∈ ball (0:Plane) (M*r)) :
    ‖(w,b)‖ < (M+1)*r := by
  rw [mem_ball,dist_zero_right] at hw
  have ht : r^n ≤ r := by
    simpa using pow_le_pow_of_le_one hr.le hr' (show 1 ≤ n from hn)
  change max ‖w‖ ‖b‖ < _
  rw [Real.norm_eq_abs,max_lt_iff]
  constructor <;> nlinarith

lemma keep_eventually (hn : 0 < n) (hm : 0 < M) (hd : 0 < δ)
    (ho : Order n F) (ht : ∀ᶠ x in 𝓝 (0:Box), Target g U ψ p L H x)
    (hc : ∀ d : ℝ, 0 < d → ∀ᶠ x in 𝓝 (0:Box), SmallChange F ψ p H d x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ b : ℝ, |b| < r^n → Keep g U ψ p L F H M δ n r b := by
  obtain ⟨C,hC,he⟩ := order_bound_iff.mp ho
  let B := 1 + C*M^n
  have hp : 0 < B := by unfold B; positivity
  let d := δ/2/B
  have hv : 0 < d := by unfold d; positivity
  have hf : ∀ᶠ x in 𝓝 (0:Box), ‖F x.1‖ ≤ C * ‖x.1‖ ^ n :=
    (continuousAt_fst.tendsto (x := (0:Box))).eventually he
  obtain ⟨R,hR,hS⟩ := Metric.mem_nhds_iff.mp (ht.and ((hc d hv).and hf))
  have hu : 0 < R / (M+1) := by positivity
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds hu).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds] with r hr h1 h2 b hb w hw
  have hr' : 0 < r := hr
  have hx := small_box hn hm hr' (le_of_lt (show r < 1 from h2)) hb hw
  have hz : (w,b) ∈ ball (0:Box) R := by
    rw [mem_ball,dist_zero_right]
    apply hx.trans
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp h1
  obtain ⟨hq,hj,hf'⟩ := hS hz
  refine ⟨hq,hx,hj.trans ?_⟩
  have hb' : |b - (F w).re| ≤ B * r^n := by
    rw [mem_ball,dist_zero_right] at hw
    have hi := (Complex.abs_re_le_norm _).trans (hf'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hw.le n) hC))
    rw [mul_pow] at hi
    unfold B
    rw [add_mul,one_mul,mul_assoc]
    exact (abs_sub _ _).trans (add_le_add hb.le hi)
  apply (mul_le_mul_of_nonneg_left hb' hv.le).trans
  rw [← mul_assoc,show d * B = δ/2 from div_mul_cancel₀ _ hp.ne']

lemma transfer (hn : 0 < n) (ho : Order n F) (hf : TwoSigns F n) (hl : 0 < L)
    (ht : ∀ᶠ x in 𝓝 (0:Box), Target g U ψ p L H x)
    (hc : ∀ d : ℝ, 0 < d → ∀ᶠ x in 𝓝 (0:Box), SmallChange F ψ p H d x) :
    Radius g U ψ p := by
  obtain ⟨M,δ,hm,hd,he⟩ := hf
  obtain ⟨R,hR,hS⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (he.and (keep_eventually hn hm hd ho ht hc))
  have hr0 : 0 < R := hR
  let A := L*(M+1)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨n,min 1 (δ/2)/A^n,R*A,hn,by positivity,by positivity,?_⟩
  intro s hs hs' b a hy
  let r := s/A
  have hr : 0 < r := div_pos hs ha
  have hw : |b| + |a - ψ p| < min 1 (δ/2) * r^n := by
    unfold r
    rw [div_pow,← mul_div_assoc, mul_comm (min _ _),mul_div_assoc,mul_comm (s^n)]
    exact hy
  rw [min_mul_of_nonneg _ _ (by positivity : 0 ≤ r^n),one_mul,lt_min_iff] at hw
  have hb : |b| < r^n := by linarith [abs_nonneg (a - ψ p)]
  have ht' : |a - ψ p| < δ/2 * r^n := by linarith [abs_nonneg b]
  obtain ⟨⟨v,hv,w,hw',h1,h2⟩,hd'⟩ := hS (show r ∈ Ioo 0 R from
    ⟨hr,(div_lt_iff₀ ha).mpr hs'⟩)
  have hp := hd' b hb
  let P := fun w => ψ (H (w,b))
  have hv' := (abs_le.mp (hp v hv).2.2).2
  have hw'' := (abs_le.mp (hp w hw').2.2).1
  have hi : a ∈ Icc (P v) (P w) := by
    unfold P
    constructor
    · linarith only [hv',h1,(abs_lt.mp ht').1]
    · linarith only [hw'',h2,(abs_lt.mp ht').2]
  have hP : ContinuousOn P (ball 0 (M*r)) := fun z hz =>
    ((hp z hz).1.continuous.comp (f := fun w => (w,b))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨z,hz,hza⟩ := (convex_ball (0:Plane) (M*r)).isPreconnected.intermediate_value
    hv hw' hP hi
  obtain ⟨hq,hz',_⟩ := hp z hz
  refine ⟨_,hq.mem,hq.time,hq.bound.trans_lt ?_,hq.value,hza⟩
  apply (mul_lt_mul_of_pos_left hz' hl).trans_le
  rw [← mul_assoc,show A*r = s from mul_div_cancel₀ _ ha.ne']

theorem Late.radius {k : ℕ} (h : Late g U ψ p Z k) (ht : Xd g 3 p ≠ 0) :
    Radius g U ψ p := by
  obtain ⟨H,hr⟩ := h.rechart ht
  obtain ⟨L,hl,hb⟩ := h.fit hr
  exact transfer (by omega) h.delayed (h.two_signs ht) hl hb (fun _ => h.change_bound hr)

end TruthMines.Results.OpenErnstMap
end
