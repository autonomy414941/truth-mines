module

public import TruthMines.Results.FiveBody.PhaseGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Isolated Triple Visits and Local Estimates

Impulse/pass geometry/control, fast/slow pass charges and visits, triple geometry, internal system, visit region/torque/closest/forces/energy/momentum.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-!
## Impulse during a passage with a monotone projection

A positive lower bound B on separation combines with the projection s to
give B² + s² ≤ 2D². An arctangent primitive controls inverse-square
impulses and inverse-fourth-power work on any subinterval of the pass.
-/

section

open Real

variable {a b B W : ℝ} {D s : ℝ → ℝ}

private lemma atan_bound {d x v : ℝ} (hB : 0 < B) (hW : 0 < W)
    (hd : B ≤ d) (hx : |x| ≤ d) (hv : W ≤ v) :
    (B*W/2) * (1/d^2) ≤ 1/(1+(x/B)^2)*(v/B) := by
  have hd0 := hB.trans_le hd
  have he : B^2 + x^2 ≤ 2*d^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at this
    linarith [pow_le_pow_left₀ hB.le hd 2]
  rw [show 1/(1+(x/B)^2)*(v/B) = B*v/(B^2+x^2) by field_simp,
    show (B*W/2)*(1/d^2) = B*W/(2*d^2) by ring]
  have := hW.trans_le hv
  gcongr

lemma impulse_integral (hab : a ≤ b) (hB : 0 < B) (hW : 0 < W)
    (hc : ContinuousOn D (Icc a b))
    (hd : ∀ t ∈ Icc a b, B ≤ D t)
    (hs : ∀ t ∈ Icc a b, |s t| ≤ D t)
    (hv : ∀ t ∈ Icc a b, ∃ d, HasDerivAt s d t ∧ W ≤ d) :
    (∫ t in a..b, 1/(D t)^2) ≤ 2*π/(B*W) := by
  have hn : ∀ t ∈ Icc a b, (D t)^2 ≠ 0 :=
    fun t ht => pow_ne_zero _ (hB.trans_le (hd t ht)).ne'
  have hu : (∫ t in a..b, B*W/2 * (1/(D t)^2)) ≤ arctan (s b/B) - arctan (s a/B) := by
    apply change_from_below (p := fun t => arctan (s t/B)) hab
      (continuousOn_const.mul (continuousOn_const.div (hc.pow 2) hn))
    intro t ht
    obtain ⟨d,hder,h⟩ := hv t ht
    exact ⟨_,(hder.div_const B).arctan,atan_bound hB hW (hd t ht) (hs t ht) h⟩
  rw [intervalIntegral.integral_const_mul] at hu
  rw [le_div_iff₀' (by positivity)]
  linarith only [hu,arctan_lt_pi_div_two (s b/B),neg_pi_div_two_lt_arctan (s a/B)]

lemma pass_work_integral (hab : a ≤ b) (hB : 0 < B) (hW : 0 < W)
    (hc : ContinuousOn D (Icc a b))
    (hd : ∀ t ∈ Icc a b, B ≤ D t)
    (hs : ∀ t ∈ Icc a b, |s t| ≤ D t)
    (hv : ∀ t ∈ Icc a b, ∃ d, HasDerivAt s d t ∧ W ≤ d) :
    (∫ t in a..b, 1/(D t)^4) ≤ 2*π/(B^3*W) := by
  have hint (k : ℕ) : IntervalIntegrable (fun t => 1/(D t)^k) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (hc.pow k) fun t ht => pow_ne_zero _ (hB.trans_le (hd t ht)).ne'
  have hu : (∫ t in a..b, 1/(D t)^4) ≤ (∫ t in a..b, (1/B^2)*(1/(D t)^2)) := by
    apply intervalIntegral.integral_mono_on hab (hint 4) ((hint 2).const_mul _)
    intro t ht
    have := hd t ht
    rw [div_mul_div_comm,one_mul]
    have := hB.trans_le this
    apply one_div_le_one_div_of_le (by positivity)
    rw [show (D t)^4 = (D t)^2 * (D t)^2 by ring]
    gcongr
  rw [intervalIntegral.integral_const_mul] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left (impulse_integral hab hB hW hc hd hs hv)
    (by positivity)).trans_eq ?_)
  field_simp

lemma pass_duration {R : ℝ} (hab : a ≤ b) (hW : 0 < W)
    (hs : ∀ t ∈ Icc a b, |s t| ≤ R)
    (hv : ∀ t ∈ Icc a b, ∃ d, HasDerivAt s d t ∧ W ≤ d) :
    b - a ≤ 2*R/W := by
  rw [le_div_iff₀ hW]
  refine (increase_le_change hab hv).trans ?_
  linarith [(abs_le.mp (hs a (left_mem_Icc.mpr hab))).1,
    (abs_le.mp (hs b (right_mem_Icc.mpr hab))).2]

end

/-!
## Geometric bootstrap for a fast pass

Fix the binary by its labels at the reference time. The margin is
nonpositive when it is a closest pair, and negative when it is the
unique closest pair. The scalar A bounds separation times the squared
norm of either internal momentum, as supplied by energy.
-/

section

open NormedSpace

def margin (m : PairMass) (x y : Space) :=
  ‖x‖ - min ‖y+m.l • x‖ ‖y+m.r • x‖

lemma strict_closest (m : PairMass) {x y : Space} (h : 2*‖x‖ < ‖y‖) :
    margin m x y < 0 := by
  have he (z : Space) (hz : ‖z‖ ≤ ‖x‖) : ‖x‖ < ‖y+z‖ := by
    have hu := norm_sub_norm_le y (y+z)
    rw [sub_add_cancel_left, norm_neg] at hu
    linarith
  exact sub_neg.mpr (lt_min (he _ (m.left_norm _)) (he _ (m.right_norm _)))

lemma fast_momentum {w : ℝ} {p₀ p : Space} (h₀ : ‖p₀‖ = w) (h : ‖p-p₀‖ ≤ w/2) :
    w/2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2*w := by
  have ht := abs_sub_le_iff.mp ((abs_norm_sub_norm_le _ _).trans h)
  constructor <;> linarith [ht.1,ht.2, norm_nonneg p₀]

lemma fast_projection {w ρ : ℝ} {p₀ p : Space} (hw : 0 < w) (hρ : 0 < ρ)
    (h₀ : ‖p₀‖ = w) (h : ‖p-p₀‖ ≤ w/2) :
    ρ*w/2 ≤ ⟪normalize p₀,ρ • p⟫ := by
  have hn := norm_pos_iff.mp (h₀.symm ▸ hw : 0 < ‖p₀‖)
  have he : ⟪normalize p₀,p₀⟫ = w := by
    rw [NormedSpace.normalize, real_inner_smul_left, real_inner_self_eq_norm_sq, h₀]
    field_simp
  have hp := (inner_bound (norm_normalize_eq_one_iff.mpr hn) _).trans h
  rw [inner_sub_right, he] at hp
  rw [real_inner_smul_right, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hp).1]) hρ.le

lemma fast_radius {w A : ℝ} {p x z : Space} (hw : 0 < w) (ha : 0 ≤ A)
    (hp : w/2 ≤ ‖p‖) (hx : ‖x‖*‖p‖^2 ≤ A) (hz : ‖x‖*‖z‖^2 ≤ A) :
    ‖x‖ ≤ 4*A/w^2 ∧ ‖spin x z‖ ≤ 2*A/w := by
  have h : ‖x‖*(w/2)^2 ≤ A := le_trans (by gcongr) hx
  have he : ‖x‖ ≤ 4*A/w^2 := by rw [le_div_iff₀ (by positivity)]; linarith
  refine ⟨he,(norm_spin_le x z).trans (le_of_sq_le_sq ?_ (by positivity))⟩
  calc
    _ = ‖x‖ * (‖x‖*‖z‖^2) := by ring
    _ ≤ 4*A/w^2 * A := by gcongr
    _ = _ := by ring

/-- Both the centrifugal lower bound and strict improvement of the
closest-pair part of the bootstrap. -/
lemma fast_gap (m : PairMass) {w A L : ℝ} {p₀ p x z y : Space} (hw : 0 < w)
    (ha : 0 ≤ A) (h₀ : ‖p₀‖ = w) (h : ‖p-p₀‖ ≤ w/2)
    (hx : ‖x‖*‖p‖^2 ≤ A) (hz : ‖x‖*‖z‖^2 ≤ A)
    (hl : L ≤ ‖spin x z + spin y p‖) (hk : 32*A < w*L) :
    L/(4*w) ≤ ‖y‖ ∧ margin m x y < 0 := by
  obtain ⟨hp,hp'⟩ := fast_momentum h₀ h
  obtain ⟨hr,hs⟩ := fast_radius hw ha hp hx hz
  have hs' : ‖spin x z‖ ≤ L/2 := hs.trans (by rw [div_le_iff₀ hw]; nlinarith)
  have hb : L/(4*w) ≤ ‖y‖ := by
    have hy := (norm_spin_le y p).trans (mul_le_mul_of_nonneg_left hp' (norm_nonneg y))
    rw [div_le_iff₀ (by positivity)]
    linarith [norm_add_le (spin x z) (spin y p)]
  refine ⟨hb, strict_closest m (lt_of_lt_of_le ?_ hb)⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr (by norm_num)) ?_
  field_simp
  linarith

end

/-!
## Momentum control on a fast segment
-/

section

open NormedSpace Real

variable {a b L w ρ F : ℝ} {p₀ : Space} {y p : ℝ → Space}

lemma along_reference (hw : 0 < w) (hρ : 0 < ρ) (h₀ : ‖p₀‖ = w)
    {t : ℝ} (hy : HasDerivAt y (ρ • p t) t) (h : ‖p t - p₀‖ ≤ w/2) :
    ∃ d, HasDerivAt (fun u => ⟪normalize p₀,y u⟫) d t ∧ ρ*w/2 ≤ d := by
  refine ⟨_,(hasDerivAt_const t (normalize p₀)).inner ℝ hy,?_⟩
  rw [inner_zero_left, add_zero]
  exact fast_projection hw hρ h₀ h

lemma projection_bound (hw : 0 < w) (h₀ : ‖p₀‖ = w) (z : Space) :
    |⟪normalize p₀,z⟫| ≤ ‖z‖ :=
  inner_bound (norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp (by rwa [h₀]))) z

lemma segment_impulse (hab : a ≤ b) (hw : 0 < w) (hρ : 0 < ρ) (hF : 0 ≤ F)
    (hL : 0 < L) (h₀ : ‖p₀‖ = w)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (ρ • p t) t)
    (hp : ∀ t ∈ Icc a b, ∃ d, HasDerivAt p d t ∧ ‖d‖ ≤ F/‖y t‖^2)
    (hg : ∀ t ∈ Icc a b, L/(4*w) ≤ ‖y t‖)
    (h : ∀ t ∈ Icc a b, ‖p t - p₀‖ ≤ w/2) :
    ‖p b - p a‖ ≤ 16*π*F/(ρ*L) := by
  have hc : ContinuousOn (fun t => ‖y t‖) (Icc a b) :=
    fun t ht => (hy t ht).continuousAt.norm.continuousWithinAt
  have hn : ∀ t ∈ Icc a b, ‖y t‖^2 ≠ 0 :=
    fun t ht => pow_ne_zero _ (lt_of_lt_of_le (by positivity) (hg t ht)).ne'
  have he : ‖p b - p a‖ ≤ ∫ t in a..b, F*(1/‖y t‖^2) := by
    refine change_le_integral hab
      (continuousOn_const.mul (continuousOn_const.div (hc.pow 2) hn)) ?_
    intro t ht
    simpa only [mul_one_div] using hp t ht
  rw [intervalIntegral.integral_const_mul] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (impulse_integral hab
    (by positivity) (show 0 < ρ*w/2 by positivity) hc hg
    (fun t _ => projection_bound hw h₀ (y t))
    (fun t ht => along_reference hw hρ h₀ (hy t ht) (h t ht))) hF).trans_eq ?_)
  field_simp
  ring

lemma segment_impulse_both (hw : 0 < w) (hρ : 0 < ρ) (hF : 0 ≤ F)
    (hL : 0 < L) (h₀ : ‖p₀‖ = w)
    (hy : ∀ t ∈ uIcc a b, HasDerivAt y (ρ • p t) t)
    (hp : ∀ t ∈ uIcc a b, ∃ d, HasDerivAt p d t ∧ ‖d‖ ≤ F/‖y t‖^2)
    (hg : ∀ t ∈ uIcc a b, L/(4*w) ≤ ‖y t‖)
    (h : ∀ t ∈ uIcc a b, ‖p t - p₀‖ ≤ w/2) :
    ‖p b - p a‖ ≤ 16*π*F/(ρ*L) := by
  rcases le_total a b with hab|hab
  · rw [uIcc_of_le hab] at hy hp hg h
    exact segment_impulse hab hw hρ hF hL h₀ hy hp hg h
  · rw [uIcc_of_ge hab] at hy hp hg h
    rw [norm_sub_rev]
    exact segment_impulse hab hw hρ hF hL h₀ hy hp hg h

lemma segment_work (hab : a ≤ b) (hw : 0 < w) (hρ : 0 < ρ)
    (hL : 0 < L) (h₀ : ‖p₀‖ = w)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (ρ • p t) t)
    (hg : ∀ t ∈ Icc a b, L/(4*w) ≤ ‖y t‖)
    (h : ∀ t ∈ Icc a b, ‖p t - p₀‖ ≤ w/2) :
    (∫ t in a..b, 1/‖y t‖^4) ≤ 256*π*w^2/(ρ*L^3) := by
  have hc : ContinuousOn (fun t => ‖y t‖) (Icc a b) :=
    fun t ht => (hy t ht).continuousAt.norm.continuousWithinAt
  refine (pass_work_integral hab (by positivity) (show 0 < ρ*w/2 by positivity) hc hg
    (fun t _ => projection_bound hw h₀ (y t))
    (fun t ht => along_reference hw hρ h₀ (hy t ht) (h t ht))).trans_eq ?_
  field_simp
  ring

end

/-!
## Continuation of a fast reference configuration through an entire visit

The energy and force estimates are required only while the original
two labels form a closest pair. There is no assumption that the pair
remains closest, or that the momentum direction persists.
-/

section

open Real

variable {m : PairMass} {s : Set ℝ} {w L A F ρ t₀ : ℝ} {x y z p : ℝ → Space}

theorem fast_pass (hs : s.OrdConnected) (h₀ : t₀ ∈ s)
    (hw : 0 < w) (hρ : 0 < ρ) (hA : 0 ≤ A) (hF : 0 ≤ F) (hL : 0 < L)
    (hK : 32*A < w*L) (hK' : 32*π*F < ρ*w*L)
    (hw₀ : ‖p t₀‖ = w) (hc₀ : margin m (x t₀) (y t₀) ≤ 0)
    (hcx : ContinuousOn x s) (hcp : ContinuousOn p s)
    (hy : ∀ t ∈ s, HasDerivAt y (ρ • p t) t)
    (hspin : ∀ t ∈ s, L ≤ ‖spin (x t) (z t) + spin (y t) (p t)‖)
    (he : ∀ t ∈ s, margin m (x t) (y t) ≤ 0 →
      ‖x t‖*‖p t‖^2 ≤ A ∧ ‖x t‖*‖z t‖^2 ≤ A)
    (hf : ∀ t ∈ s, margin m (x t) (y t) ≤ 0 →
      ∃ d, HasDerivAt p d t ∧ ‖d‖ ≤ F/‖y t‖^2) :
    ∀ t ∈ s, margin m (x t) (y t) < 0 ∧ ‖p t-p t₀‖ < w/2 ∧
      L/(4*w) ≤ ‖y t‖ ∧ ‖x t‖ ≤ 4*A/w^2 := by
  let g (t : ℝ) := max (margin m (x t) (y t)) (‖p t-p t₀‖ - w/2)
  have hcy : ContinuousOn y s := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hc : ContinuousOn g s := by
    exact (hcx.norm.sub (((hcy.add (hcx.const_smul m.l)).norm).inf
      (hcy.add (hcx.const_smul m.r)).norm)).sup
        ((hcp.sub continuousOn_const).norm.sub continuousOn_const)
  have hg₀ : g t₀ ≤ 0 := max_le hc₀ (by simp; linarith)
  have himp t (ht : t ∈ s) (hg : g t ≤ 0) : L/(4*w) ≤ ‖y t‖ ∧ margin m (x t) (y t) < 0 := by
    obtain ⟨hl,hr⟩ := max_le_iff.mp hg
    obtain ⟨h₁,h₂⟩ := he t ht hl
    exact fast_gap m hw hA hw₀ (sub_nonpos.mp hr) h₁ h₂ (hspin t ht) hK
  have hg : ∀ t ∈ s, g t < 0 := by
    apply propagate hs h₀ hc hg₀
    intro t ht hb
    have hi := hs.uIcc_subset h₀ ht
    have hm := segment_impulse_both (a := t₀) (b := t) hw hρ hF hL hw₀
      (fun r hr => hy r (hi hr))
      (fun r hr => hf r (hi hr) (max_le_iff.mp (hb r hr)).1)
      (fun r hr => (himp r (hi hr) (hb r hr)).1)
      (fun r hr => sub_nonpos.mp (max_le_iff.mp (hb r hr)).2)
    apply max_lt (himp t ht (hb _ right_mem_uIcc)).2
    exact sub_neg.mpr (hm.trans_lt (by rw [div_lt_iff₀ (by positivity)]; linarith))
  intro t ht
  obtain ⟨hl,hr⟩ := max_lt_iff.mp (hg t ht)
  obtain ⟨h₁,h₂⟩ := he t ht hl.le
  exact ⟨hl,sub_neg.mp hr,(himp t ht (hg t ht).le).1,
    (fast_radius hw hA (fast_momentum hw₀ (sub_neg.mp hr).le).1 h₁ h₂).1⟩

/-- Uniform duration and work bounds for arbitrary subintervals.
Neither endpoint needs to be the original observation time. -/
theorem fast_segment {a b Y : ℝ} (hab : a ≤ b) (hw : 0 < w)
    (hρ : 0 < ρ) (hL : 0 < L) (hw₀ : ‖p t₀‖ = w)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (ρ • p t) t)
    (hY : ∀ t ∈ Icc a b, ‖y t‖ ≤ Y)
    (hg : ∀ t ∈ Icc a b, L/(4*w) ≤ ‖y t‖)
    (hp : ∀ t ∈ Icc a b, ‖p t - p t₀‖ ≤ w/2) :
    b - a ≤ 4*Y/(ρ*w) ∧ (∫ t in a..b, 1/‖y t‖^4) ≤ 256*π*w^2/(ρ*L^3) := by
  refine ⟨?_,segment_work hab hw hρ hL hw₀ hy hg hp⟩
  refine (pass_duration hab (show 0 < ρ*w/2 by positivity)
    (fun t ht => (projection_bound hw hw₀ (y t)).trans (hY t ht))
    (fun t ht => along_reference hw hρ hw₀ (hy t ht) (hp t ht))).trans_eq ?_
  ring

end

/-!
## Charging weak work to a single incoming slab

The work density can be restricted to any subset of the visit, such
as the intersection with the terminal binary energy interval. The
right-hand side only requires payment where the size is decreasing.
-/

section

open Real

variable {a b L w ρ v C : ℝ} {y p : ℝ → Space} {p₀ : Space}

def incomingWeight (p : Space) (l : ℝ) : ℝ := 1 / (1 + (1 + ‖p‖)*l)^3

lemma fast_weight {P : Space} {l : ℝ} (hw : 1 ≤ w) (hL : 1 ≤ w*L)
    (hp : ‖P‖ ≤ 2*w) (hl : 0 ≤ l) (hu : l ≤ 3*L) :
    1/(10*w*L)^3 ≤ incomingWeight P l := by
  have hw' : 0 < w := by linarith
  have hl' : 0 ≤ L := by linarith
  apply one_div_le_one_div_of_le (by positivity)
  have he : (1 + ‖P‖)*l ≤ (3*w)*(3*L) := by gcongr; linarith
  gcongr
  linarith

lemma work_density_bound {P Y : Space} (hρ : 0 < ρ) (hv : 0 < v) (hp : ‖P‖ ≤ 2*w) :
    ‖ρ • P‖/‖Y‖^4/v^6 ≤ (2*ρ*w/v^6) * (1/‖Y‖^4) := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
  calc
    _ ≤ ρ*(2*w)/‖Y‖^4/v^6 := by gcongr
    _ = _ := by ring

lemma fast_work {f : ℝ → ENNReal} (hab : a ≤ b) (hw : 0 < w) (hρ : 0 < ρ)
    (hL : 0 < L) (hv : 0 < v) (_hC : 0 < C) (hwv : w ≤ C*v) (h₀ : ‖p₀‖ = w)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (ρ • p t) t)
    (hg : ∀ t ∈ Icc a b, L/(4*w) ≤ ‖y t‖)
    (hp : ∀ t ∈ Icc a b, ‖p t - p₀‖ ≤ w/2)
    (hf : ∀ t ∈ Icc a b, f t ≤ ENNReal.ofReal (‖ρ • p t‖/‖y t‖^4/v^6)) :
    (∫⁻ t in Icc a b, f t) ≤ ENNReal.ofReal (512000*π*C^6 * (1/(10*w*L)^3)) := by
  let G (t : ℝ) := (2*ρ*w/v^6)*(1/‖y t‖^4)
  have hc : ContinuousOn (fun t => ‖y t‖) (Icc a b) :=
    fun t ht => (hy t ht).continuousAt.norm.continuousWithinAt
  have hG : ContinuousOn G (Icc a b) := continuousOn_const.mul
    (continuousOn_const.div (hc.pow 4) (fun t ht =>
      pow_ne_zero _ (lt_of_lt_of_le (by positivity) (hg t ht)).ne'))
  refine le_trans (b := ∫⁻ t in Icc a b, ENNReal.ofReal (G t))
    (setLIntegral_mono' measurableSet_Icc (fun t ht => (hf t ht).trans (ENNReal.ofReal_le_ofReal
      (work_density_bound hρ hv (fast_momentum h₀ (hp t ht)).2)))) ?_
  rw [← ofReal_interval hab hG (fun _ _ => by unfold G; positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold G
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (segment_work hab hw hρ hL h₀ hy hg hp)
    (show 0 ≤ 2*ρ*w/v^6 by positivity)).trans ?_
  field_simp
  have h := pow_le_pow_left₀ hw.le hwv 6
  rw [mul_pow] at h
  nlinarith only [h]

theorem fast_charge {S d l : ℝ → ℝ} {f g : ℝ → ENNReal} {c : ℝ}
    (hc : c ∈ Icc a b) (hw : 1 ≤ w) (hρ : 0 < ρ) (hL : 0 < L) (hK : 1 ≤ w*L)
    (hv : 0 < v) (_hC : 0 < C) (hwv : w ≤ C*v) (h₀ : ‖p₀‖ = w)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (ρ • p t) t)
    (hg : ∀ t ∈ Icc a b, L/(4*w) ≤ ‖y t‖)
    (hp : ∀ t ∈ Icc a b, ‖p t - p₀‖ ≤ w/2)
    (hl : ∀ t ∈ Icc a b, 0 ≤ l t ∧ l t ≤ 3*L)
    (hs : ∀ t ∈ Icc a b, HasDerivAt S (d t) t)
    (hd : ContinuousOn d (Icc a b)) (ha : S a = 2) (hsc : S c ≤ 1)
    (hwork : ∀ t ∈ Icc a b, f t ≤ ENNReal.ofReal (‖ρ • p t‖/‖y t‖^4/v^6))
    (hin : ∀ t ∈ Icc a b, 1 ≤ S t → d t < 0 →
      ENNReal.ofReal (incomingWeight (p t) (l t) * (-d t)) ≤ g t) :
    (∫⁻ t in Icc a b, f t) ≤ ENNReal.ofReal (512000*π*C^6) * ∫⁻ t in Icc a b, g t := by
  have hw' : 0 < w := by linarith
  refine (fast_work (hc.1.trans hc.2) hw' hρ hL hv _hC hwv h₀ hy hg hp hwork).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_right
  apply unit_slab_cost (by positivity) g hc hs hd ha hsc
  intro t ht hs' hd'
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (fast_weight hw hK (fast_momentum h₀ (hp t ht)).2 (hl t ht).1 (hl t ht).2)
      (neg_nonneg.mpr hd'.le))).trans (hin t ht hs' hd')

end

/-!
## From a fast reference point to the charge for an entire visit

L is half the spin magnitude at the reference point. A small change
in spin suffices. The incoming condition is used only where the labeled
binary is strictly closest, with messenger speed at least half the
reference speed. The short passage excludes exterior entry.
-/

section

open Real

def tripleSpin (x z y p : Space) := spin x z + spin y p

lemma spin_control {s : Set ℝ} {a L : ℝ} {P : ℝ → Space}
    (h : ‖P a‖ = 2*L) (hd : ∀ t ∈ s, ‖P t - P a‖ ≤ L) :
    ∀ t ∈ s, L ≤ ‖P t‖ ∧ ‖P t‖ ≤ 3*L := by
  intro t ht
  have he := abs_sub_le_iff.mp ((abs_norm_sub_norm_le _ _).trans (hd t ht))
  constructor <;> linarith [he.1,he.2]

theorem fast_visit {m : PairMass} {a b c t₀ v C w F L ρ q A Y Z : ℝ}
    {x y z p : ℝ → Space} {S d Q : ℝ → ℝ} {f g : ℝ → ENNReal}
    (hc : c ∈ Icc a b) (h₀ : t₀ ∈ Icc a b)
    (hw : 1 ≤ w) (hρ : 0 < ρ) (hA : 0 ≤ A) (hF : 0 ≤ F) (hL : 0 < L)
    (hv : 0 < v) (hC : 0 < C) (hwv : w ≤ C*v)
    (hK : 32*A < w*L) (hK' : 32*π*F < ρ*w*L) (hK₁ : 1 ≤ w*L)
    (hw₀ : ‖p t₀‖ = w) (hc₀ : margin m (x t₀) (y t₀) ≤ 0)
    (hcx : ContinuousOn x (Icc a b)) (hcp : ContinuousOn p (Icc a b))
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (ρ • p t) t)
    (hY : ∀ t ∈ Icc a b, ‖y t‖ ≤ Y)
    (hspin : ‖tripleSpin (x t₀) (z t₀) (y t₀) (p t₀)‖ = 2*L)
    (htorque : ∀ t ∈ Icc a b, ‖tripleSpin (x t) (z t) (y t) (p t) -
      tripleSpin (x t₀) (z t₀) (y t₀) (p t₀)‖ ≤ L)
    (he : ∀ t ∈ Icc a b, margin m (x t) (y t) ≤ 0 →
      ‖x t‖*‖p t‖^2 ≤ A ∧ ‖x t‖*‖z t‖^2 ≤ A)
    (hf : ∀ t ∈ Icc a b, margin m (x t) (y t) ≤ 0 →
      ∃ u, HasDerivAt p u t ∧ ‖u‖ ≤ F/‖y t‖^2)
    (hs : ∀ t ∈ Icc a b, HasDerivAt S (d t) t) (hd : ContinuousOn d (Icc a b))
    (hentry : S a = 2 ∨ Q a = q) (hsc : S c ≤ 1) (hqc : 4*q < Q c)
    (hz : 0 ≤ Z) (hsep : Q c - Q a ≤ Z*(c-a)) (hshort : Z * (4*Y/(ρ*w)) ≤ 3*q)
    (hwork : ∀ t ∈ Icc a b, margin m (x t) (y t) < 0 →
      f t ≤ ENNReal.ofReal (‖ρ • p t‖/‖y t‖^4/v^6))
    (hin : ∀ t ∈ Icc a b, margin m (x t) (y t) < 0 → w/2 ≤ ‖p t‖ →
      1 ≤ S t → d t < 0 → ENNReal.ofReal
        (incomingWeight (p t) ‖tripleSpin (x t) (z t) (y t) (p t)‖ * (-d t)) ≤ g t) :
    (∫⁻ t in Icc a b, f t) ≤ ENNReal.ofReal (512000*π*C^6) * ∫⁻ t in Icc a b, g t := by
  let P (t : ℝ) := tripleSpin (x t) (z t) (y t) (p t)
  have hl := spin_control (P := P) (a := t₀) hspin htorque
  have hw' : 0 < w := by linarith
  have H := fast_pass ordConnected_Icc h₀ hw' hρ hA hF hL hK hK' hw₀ hc₀ hcx hcp hy
    (fun t ht => (hl t ht).1) he hf
  have hD t ht := (H t ht).2.2.1
  have hp t ht := (H t ht).2.1.le
  have htime := (fast_segment (hc.1.trans hc.2) hw' hρ hL hw₀ hy hY hD hp).1
  have ha : S a = 2 := hentry.resolve_right fun heq => by
    have hu := hsep.trans ((mul_le_mul_of_nonneg_left
      ((by linarith [hc.2] : c-a ≤ b-a).trans htime) hz).trans hshort)
    linarith
  exact fast_charge (l := fun t => ‖P t‖) hc hw hρ hL hK₁ hv hC hwv hw₀ hy hD hp
    (fun t ht => ⟨norm_nonneg _,(hl t ht).2⟩) hs hd ha hsc
    (fun t ht => hwork t ht (H t ht).1)
    (fun t ht => hin t ht (H t ht).1 (fast_momentum hw₀ (hp t ht)).1)

end

/-!
## Visits without a fast reference point

The momentum p uses any choice of closest pair at each time, so it
need not be continuous. The triple spin P is independent of that choice.
One visit carrying an important time then costs a fixed positive amount.
-/

section

variable {a b c U K : ℝ} {p P : ℝ → Space}

lemma slow_spin (hc : c ∈ Icc a b) (hU : 0 < U) (hK : 0 ≤ K)
    (htorque : ∀ t ∈ Icc a b, ‖P t-P c‖ ≤ K/U)
    (hsmall : 1+‖p c‖ < U → ‖P c‖ ≤ K/U)
    (hslow : ∀ t ∈ Icc a b, U ≤ 1+‖p t‖ → (1+‖p t‖)*‖P t‖ ≤ K) :
    ∀ t ∈ Icc a b, ‖P t‖ ≤ 2*K/U ∧ (1+‖p t‖)*‖P t‖ ≤ 2*K := by
  have he : ‖P c‖ ≤ K/U := by
    rcases lt_or_ge (1+‖p c‖) U with h|h
    · exact hsmall h
    · rw [le_div_iff₀' hU]
      exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (hslow c hc h)
  intro t ht
  have hl : ‖P t‖ ≤ 2*K/U := by
    have := (norm_sub_norm_le (P t) (P c)).trans (htorque t ht)
    rw [mul_div_assoc]
    linarith
  refine ⟨hl,?_⟩
  rcases le_total U (1+‖p t‖) with h|h
  · linarith [hslow t ht h]
  · exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ((le_div_iff₀' hU).mp hl)

lemma slow_visit {S Q d : ℝ → ℝ} {q : ℝ} {g : ℝ → ENNReal}
    (hc : c ∈ Icc a b) (hU : 0 < U) (hK : 0 ≤ K) (hq : 0 < q)
    (htorque : ∀ t ∈ Icc a b, ‖P t-P c‖ ≤ K/U)
    (hsmall : 1+‖p c‖ < U → ‖P c‖ ≤ K/U)
    (hslow : ∀ t ∈ Icc a b, U ≤ 1+‖p t‖ → (1+‖p t‖)*‖P t‖ ≤ K)
    (hs : ∀ t ∈ Icc a b, HasDerivAt S (d t) t) (hd : ContinuousOn d (Icc a b))
    (hentry : S a = 2 ∨ Q a = q) (hsc : S c ≤ 1) (hqc : 2*q ≤ Q c)
    (hin : ∀ t ∈ Icc a b, ‖P t‖ ≤ 2*K/U → 1 ≤ S t → d t < 0 →
      ENNReal.ofReal (incomingWeight (p t) ‖P t‖ * (-d t)) ≤ g t)
    (hout : Q a = q → ∃ R u : ℝ → ℝ, R a = Q a ∧
      (∀ t ∈ Icc a b, Q t ≤ R t) ∧ (∀ t ∈ Icc a b, HasDerivAt R (u t) t) ∧
      ContinuousOn u (Icc a b) ∧ ∀ t ∈ Icc a b, ‖P t‖ ≤ 2*K/U →
        Q t ≤ 2*q → 0 < u t → ENNReal.ofReal (u t / q) ≤ g t) :
    ENNReal.ofReal (1/(1+2*K)^3) ≤ ∫⁻ t in Icc a b, g t := by
  have h := slow_spin hc hU hK htorque hsmall hslow
  rcases hentry with ha|ha
  · apply unit_slab_cost (by positivity) g hc hs hd ha hsc
    intro t ht h₁ h₂
    have hw : 1/(1+2*K)^3 ≤ incomingWeight (p t) ‖P t‖ := by
      unfold incomingWeight
      have := (h t ht).2
      gcongr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hw (by linarith))).trans
      (hin t ht (h t ht).1 h₁ h₂)
  · obtain ⟨R,u,hr,hu,h₁,h₂,h₃⟩ := hout ha
    refine le_trans (b := 1) ?_ (exterior_slab_cost hq g hc h₁ h₂ (hr.trans ha)
      (hqc.trans (hu c hc)) (fun t ht hd' => h₃ t ht (h t ht).1 ((hu t ht).trans hd')))
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (div_le_one_of_le₀
      (one_le_pow₀ (by linarith)) (by positivity))

end

/-!
## Geometry of a triple

The internal angular momentum and squared size admit formulas with
no preferred inner pair. The Jacobi expressions below can therefore
be used in any order, including at a change of closest pair.
-/

section

lemma PairMass.shift (p : PairMass) (x y c : Space) :
    p.center (x-c) (y-c) = p.center x y - c := by
  rw [← p.center_sub,show p.center c c = c by simp [center]]

lemma PairMass.shift_norm (p : PairMass) (x y c : Space) :
    p.a*‖x-c‖^2 + p.b*‖y-c‖^2 =
      p.total*‖p.center x y-c‖^2 + p.μ*‖y-x‖^2 := by
  rw [p.jacobi_norm,p.shift,sub_sub_sub_cancel_right]

namespace Masses

variable (m : Masses)

def core (x : Config (Fin 3)) := m.pair.center (x 0) (x 1)
def barycenter (x : Config (Fin 3)) := m.triple.center (m.core x) (x 2)

lemma internal_total : ∑ i, m.internal i = m.triple.total := by
  simp [internal,Fin.sum_univ_succ,triple,PairMass.total,add_assoc]

lemma internal_moment (x : Config (Fin 3)) :
    moment m.internal x = m.triple.total • m.barycenter x := by
  rw [barycenter,m.triple.momentum]
  change _ = m.pair.total • m.pair.center (x 0) (x 1) + m.third • x 2
  rw [m.pair.momentum]
  simp [moment,internal,Fin.sum_univ_succ,add_assoc]

lemma internal_inertia (x : Config (Fin 3)) :
    inertia m.internal (fun i => x i - m.barycenter x) =
      m.pair.μ*‖x 1-x 0‖^2 + m.triple.μ*‖x 2-m.core x‖^2 := by
  let c := m.barycenter x
  have he : m.pair.total*‖m.core x-c‖^2 + m.third*‖x 2-c‖^2 =
      m.triple.μ*‖x 2-m.core x‖^2 := by
    have hh := m.triple.shift_norm (m.core x) (x 2) c
    rw [show m.triple.center (m.core x) (x 2) = c from rfl,sub_self,norm_zero,zero_pow
      (by decide : 2 ≠ 0),mul_zero,zero_add] at hh
    exact hh
  simp [inertia,internal,Fin.sum_univ_succ,← add_assoc]
  rw [m.pair.shift_norm,add_right_comm,show m.pair.center (x 0) (x 1) = m.core x from rfl,he,
    add_comm]

lemma internal_spin (x u : Config (Fin 3)) :
    clusterSpin m.internal x u (m.barycenter x) =
      tripleSpin (x 1-x 0) (m.pair.μ • (u 1-u 0))
        (x 2-m.core x) (m.triple.μ • (u 2-m.core u)) := by
  have h₁ : m.pair.total • spin (m.core x) (m.core u) + m.third • spin (x 2) (u 2) =
      m.triple.total • spin (m.barycenter x) (m.barycenter u) +
        spin (x 2-m.core x) (m.triple.μ • (u 2-m.core u)) :=
    m.triple.jacobi_spin (m.core x) (x 2) (m.core u) (u 2)
  rw [clusterSpin,m.internal_moment,spin_smul_right]
  simp [totalSpin,internal,Fin.sum_univ_succ,← add_assoc]
  rw [m.pair.jacobi_spin,add_right_comm,
    show m.pair.center (x 0) (x 1) = m.core x from rfl,
    show m.pair.center (u 0) (u 1) = m.core u from rfl,h₁,tripleSpin]
  abel

end Masses

end

/-!
## Internal variables and equations of a labeled five-body system
-/

section

def Masses.outside (m : Masses) : Fin 2 → ℝ := ![m.outer.a,m.outer.b]

lemma Masses.outside_pos (m : Masses) (i : Fin 2) : 0 < m.outside i := by
  fin_cases i
  · exact m.outer.ha
  · exact m.outer.hb

lemma Masses.outside_sum (m : Masses) : ∑ i, m.outside i = m.outer.total := by
  simp [Masses.outside,Fin.sum_univ_succ,PairMass.total]

namespace System
variable (X : System) (m : Masses)

def externalPair (t : ℝ) : Fin 2 → Space := ![X.left.q t,X.right.q t]
def internalVelocity (t : ℝ) : Fin 3 → Space := ![X.first.u t,X.second.u t,X.third.u t]
def innerMomentum (t : ℝ) := m.pair.μ • X.x.u t
def rotation (t : ℝ) :=
  tripleSpin (X.x.q t) (X.innerMomentum m t) ((X.y m).q t) (X.momentum m t)
def sizeSq (t : ℝ) := m.pair.μ*‖X.x.q t‖^2 + m.triple.μ*‖(X.y m).q t‖^2
def size (t : ℝ) := Real.sqrt (X.sizeSq m t)
def contraction (t : ℝ) :=
  ⟪X.x.q t,X.innerMomentum m t⟫ + ⟪(X.y m).q t,X.momentum m t⟫
def rate (t : ℝ) := X.contraction m t / X.size m t
def clearance₃ (t : ℝ) :=
  min ‖X.out.q t‖ (min ‖X.left.q t-(X.cluster m).q t‖ ‖X.right.q t-(X.cluster m).q t‖)

lemma size_identity (t : ℝ) : X.sizeSq m t =
    inertia m.internal (fun i => X.internal t i - (X.cluster m).q t) :=
  (m.internal_inertia (X.internal t)).symm

lemma rotation_identity (t : ℝ) : X.rotation m t =
    clusterSpin m.internal (X.internal t) (X.internalVelocity t) ((X.cluster m).q t) :=
  (m.internal_spin (X.internal t) (X.internalVelocity t)).symm

variable {X m} {t : ℝ}
namespace Newton

lemma cluster (h : X.Newton m t) : (X.cluster m).Moves t :=
  h.binary.bary m.triple h.q₃

lemma velocities (h : X.Newton m t) (i : Fin 3) :
    HasDerivAt (fun s => X.internal s i) (X.internalVelocity t i) t := by
  fin_cases i
  · exact h.q₁
  · exact h.q₂
  · exact h.q₃

lemma accelerations (h : X.Newton m t) (i : Fin 3) :
    HasDerivAt (fun s => X.internalVelocity s i)
      (force m.internal (X.internal t) i+field m.outside (X.externalPair t) (X.internal t i)) t := by
  fin_cases i
  · apply HasDerivAt.congr_deriv h.u₁
    simp [force,field,Masses.internal,internal,Masses.outside,externalPair,Masses.external,
      external,Fin.sum_univ_succ,grav_zero,add_assoc]
  · apply HasDerivAt.congr_deriv h.u₂
    simp [force,field,Masses.internal,internal,Masses.outside,externalPair,Masses.external,
      external,Fin.sum_univ_succ,grav_zero,add_assoc]
  · apply HasDerivAt.congr_deriv h.u₃
    simp [force,field,Masses.internal,internal,Masses.outside,externalPair,thirdForce,
      Fin.sum_univ_succ,grav_zero,add_assoc]

lemma cluster_accel (h : X.Newton m t) : (X.cluster m).Accel t
    (m.triple.center (m.pair.center (field m.external (X.external t) (X.first.q t))
      (field m.external (X.external t) (X.second.q t))) (X.thirdForce m t)) :=
  h.binary_accel.bary m.triple h.u₃

end Newton
end System

end

/-!
## Size and gap estimates throughout the region of a visit
-/

section

open Real

def Masses.extent (m : Masses) :=
  max (√(4/m.pair.μ)) (√(4/m.triple.μ))

lemma Masses.extent_pos (m : Masses) : 0 < m.extent :=
  lt_max_of_lt_left (Real.sqrt_pos.mpr (div_pos (by norm_num) m.pair.μ_pos))

namespace System

variable {X : System} {m : Masses} {t : ℝ}

lemma sizeSq_nonneg (X : System) (m : Masses) (t : ℝ) : 0 ≤ X.sizeSq m t :=
  add_nonneg (mul_nonneg m.pair.μ_pos.le (sq_nonneg _))
    (mul_nonneg m.triple.μ_pos.le (sq_nonneg _))

lemma square_size (X : System) (m : Masses) (t : ℝ) : (X.size m t)^2 = X.sizeSq m t :=
  Real.sq_sqrt (X.sizeSq_nonneg m t)

lemma size_pos (hx : X.x.q t ≠ 0) : 0 < X.size m t :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
    (mul_pos m.pair.μ_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)))
    (mul_nonneg m.triple.μ_pos.le (sq_nonneg _)))

lemma size_bound (hs : X.size m t ≤ 2) : X.sizeSq m t ≤ 4 := by
  rw [← square_size]
  nlinarith [show 0 ≤ X.size m t from Real.sqrt_nonneg _]

lemma extent_bound (hs : X.size m t ≤ 2) :
    ‖X.x.q t‖ ≤ m.extent ∧ ‖(X.y m).q t‖ ≤ m.extent := by
  have he := size_bound hs
  unfold sizeSq at he
  constructor
  · exact (Real.le_sqrt_of_sq_le ((le_div_iff₀' m.pair.μ_pos).mpr
      ((le_add_of_nonneg_right (mul_nonneg m.triple.μ_pos.le (sq_nonneg _))).trans he))).trans
      (le_max_left _ _)
  · exact (Real.le_sqrt_of_sq_le ((le_div_iff₀' m.triple.μ_pos).mpr
      ((le_add_of_nonneg_left (mul_nonneg m.pair.μ_pos.le (sq_nonneg _))).trans he))).trans
      (le_max_right _ _)

lemma pair_dist (p : PairMass) (x y : Space) :
    ‖x - p.center x y‖ ≤ ‖y-x‖ ∧ ‖y - p.center x y‖ ≤ ‖y-x‖ := by
  constructor
  · rw [norm_sub_rev,PairMass.center,add_sub_cancel_left]
    exact p.left_norm _
  · rw [norm_sub_rev,p.right_center,add_sub_cancel_left]
    exact p.right_norm _

lemma cluster_extent (hs : X.size m t ≤ 2) (i : Fin 3) :
    ‖X.internal t i - (X.cluster m).q t‖ ≤ 2*m.extent := by
  obtain ⟨hx,hy⟩ := extent_bound hs
  have he := pair_dist m.triple ((X.binary m).q t) (X.third.q t)
  have he' : ‖(X.binary m).q t - (X.cluster m).q t‖ ≤ m.extent := he.1.trans hy
  have hu := pair_dist m.pair (X.first.q t) (X.second.q t)
  rw [two_mul]
  fin_cases i
  · exact (norm_sub_le_norm_sub_add_norm_sub _ ((X.binary m).q t) _).trans
      (add_le_add (hu.1.trans hx) he')
  · exact (norm_sub_le_norm_sub_add_norm_sub _ ((X.binary m).q t) _).trans
      (add_le_add (hu.2.trans hx) he')
  · exact (he.2.trans hy).trans (le_add_of_nonneg_right m.extent_pos.le)

variable {q : ℝ}

structure Isolated (X : System) (m : Masses) (q t : ℝ) : Prop where
  size : X.size m t ≤ 2
  gap : q ≤ X.clearance₃ m t
  large : 4*m.extent ≤ q

namespace Isolated

lemma positive (h : X.Isolated m q t) : 0 < q := by linarith [m.extent_pos,h.large]

lemma far (h : X.Isolated m q t) (j : Fin 2) :
    q ≤ ‖X.externalPair t j-(X.cluster m).q t‖ := by
  have he := le_min_iff.mp (le_min_iff.mp h.gap).2
  fin_cases j
  · exact he.1
  · exact he.2

lemma close (h : X.Isolated m q t) (i : Fin 3) :
    ‖X.internal t i-(X.cluster m).q t‖ ≤ q/2 :=
  (cluster_extent h.size i).trans (by linarith [h.large])

lemma between (h : X.Isolated m q t) (i : Fin 3) (j : Fin 2) :
    q/2 ≤ ‖X.externalPair t j-X.internal t i‖ := by
  linarith only [h.close i,h.far j,norm_sub_le_norm_sub_add_norm_sub
    (X.externalPair t j) (X.internal t i) ((X.cluster m).q t)]

end Isolated
end System

end

/-!
## The angular change over an entire isolated visit
-/

section

namespace System

variable {X : System} {m : Masses} {t : ℝ}

variable {q a b s : ℝ}

theorem Isolated.torque (h : X.Isolated m q t) (hn : X.Newton m t) :
    ∃ r, HasDerivAt (X.rotation m) r t ∧ ‖r‖ ≤ 88*m.outer.total/q^3 := by
  obtain ⟨r,hr,hb⟩ := cluster_torque (q := X.internal) (u := X.internalVelocity)
    (Q := X.externalPair t) (b := (X.cluster m).q) (v := (X.cluster m).u t)
    m.internal_pos m.outside_pos h.positive h.far h.close hn.velocities hn.accelerations
    hn.cluster (m.internal_moment _) (m.internal_moment _) m.internal_total
  refine ⟨r,?_,hb.trans ?_⟩
  · rw [show X.rotation m = fun s =>
        clusterSpin m.internal (X.internal s) (X.internalVelocity s) ((X.cluster m).q s)
      from funext (X.rotation_identity m)]
    exact hr
  · rw [m.outside_sum,← X.size_identity]
    have hq := h.positive
    have hm := m.outer.total_pos
    exact (mul_le_mul_of_nonneg_left (size_bound h.size) (by positivity)).trans_eq (by ring)

lemma visit_torque (hn : ∀ t ∈ Icc a b, X.Newton m t)
    (hi : ∀ t ∈ Icc a b, X.Isolated m q t) (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    ‖X.rotation m t - X.rotation m s‖ ≤ (b-a)*(88*m.outer.total/q^3) := by
  have hh {r v : ℝ} (hr : r ∈ Icc a b) (hv : v ∈ Icc a b) (h : r ≤ v) :
      ‖X.rotation m v-X.rotation m r‖ ≤ (b-a)*(88*m.outer.total/q^3) := by
    have hsub : Icc r v ⊆ Icc a b := Icc_subset_Icc hr.1 hv.2
    have hq := (hi t ht).positive
    have hm := m.outer.total_pos
    exact (change_le_const h fun w hw => (hi w (hsub hw)).torque (hn w (hsub hw))).trans
      (mul_le_mul_of_nonneg_right (by linarith [hr.1,hv.2]) (by positivity))
  rcases le_total s t with h|h
  · exact hh hs ht h
  · rw [norm_sub_rev]
    exact hh ht hs h

lemma Newton.size_deriv (h : X.Newton m t) (hx : X.x.q t ≠ 0) :
    HasDerivAt (X.size m) (X.rate m t) t := by
  have he : HasDerivAt (X.sizeSq m) (2*X.contraction m t) t := by
    have hd := ((HasDerivAt.norm_sq h.inner).const_mul m.pair.μ).add
      ((HasDerivAt.norm_sq h.relative).const_mul m.triple.μ)
    convert hd using 1
    · rfl
    rw [contraction,innerMomentum,momentum,real_inner_smul_right,real_inner_smul_right]
    ring
  have hp := (size_pos (m := m) hx).ne'
  have hn : X.sizeSq m t ≠ 0 := by rw [← square_size]; exact pow_ne_zero _ hp
  convert he.sqrt hn using 1
  · rfl
  change X.contraction m t / X.size m t = 2*X.contraction m t / (2*X.size m t)
  field_simp

lemma Newton.contraction_cont (h : X.Newton m t) : ContinuousAt (X.contraction m) t :=
  (h.inner.continuous.inner (𝕜 := ℝ) (h.inner_accel.continuous.const_smul m.pair.μ)).add
    (h.relative.continuous.inner (𝕜 := ℝ)
      ((h.u₃.sub h.binary_accel).continuous.const_smul m.triple.μ))

lemma Newton.rate_cont (h : X.Newton m t) (hx : X.x.q t ≠ 0) :
    ContinuousAt (X.rate m) t :=
  h.contraction_cont.div (h.size_deriv hx).continuousAt (size_pos hx).ne'

end System

end

/-!
## Geometry in a closest-pair chart, including ties
-/

section

lemma PairMass.shorter_arm (m : PairMass) (x : Space) :
    ‖m.l • x‖ ≤ ‖x‖/2 ∨ ‖m.r • x‖ ≤ ‖x‖/2 := by
  have he : ‖m.l • x‖+‖m.r • x‖ = ‖x‖ := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,← add_mul,
      abs_of_pos (show 0 < m.l from div_pos m.hb m.total_pos),
      abs_of_neg (show m.r < 0 from neg_neg_of_pos (div_pos m.ha m.total_pos)),
      ← sub_eq_add_neg,m.diff,one_mul]
  by_cases h : ‖m.l • x‖ ≤ ‖x‖/2
  · exact Or.inl h
  · exact Or.inr (by linarith)

lemma closest_span {m : PairMass} {x y : Space} (h : margin m x y ≤ 0) : ‖x‖ ≤ 2*‖y‖ := by
  obtain ⟨hl,hr⟩ := le_min_iff.mp (sub_nonpos.mp h)
  rcases m.shorter_arm x with ha|ha
  · linarith only [ha,hl,norm_add_le y (m.l • x)]
  · linarith only [ha,hr,norm_add_le y (m.r • x)]

lemma closest_sides {m : PairMass} {x y : Space} (h : margin m x y ≤ 0) :
    ‖y‖/2 ≤ ‖y+m.l • x‖ ∧ ‖y‖/2 ≤ ‖y+m.r • x‖ := by
  have he (z : Space) (hz : ‖z‖ ≤ ‖x‖) (hu : ‖x‖ ≤ ‖y+z‖) : ‖y‖/2 ≤ ‖y+z‖ := by
    have ht := norm_sub_le (y+z) z
    rw [add_sub_cancel_right] at ht
    linarith only [hz,hu,ht]
  obtain ⟨hl,hr⟩ := le_min_iff.mp (sub_nonpos.mp h)
  exact ⟨he _ (m.left_norm _) hl,he _ (m.right_norm _) hr⟩

namespace System

variable {X : System} {m : Masses} {t : ℝ}

def Closest (X : System) (m : Masses) (t : ℝ) :=
  margin m.pair (X.x.q t) ((X.y m).q t) ≤ 0

lemma closest_iff : X.Closest m t ↔ ‖X.second.q t-X.first.q t‖ ≤ ‖X.third.q t-X.first.q t‖ ∧
    ‖X.second.q t-X.first.q t‖ ≤ ‖X.third.q t-X.second.q t‖ := by
  unfold Closest margin
  simp only [x,y,binary,Motion.bary,Motion.sub_q,PairMass.particle_one,
    PairMass.particle_two,sub_nonpos,le_min_iff]

lemma Closest.sides (h : X.Closest m t) :
    ‖(X.y m).q t‖/2 ≤ ‖X.third.q t-X.first.q t‖ ∧
    ‖(X.y m).q t‖/2 ≤ ‖X.third.q t-X.second.q t‖ := by
  have he := closest_sides h
  simp only [x,y,binary,Motion.bary,Motion.sub_q,PairMass.particle_one,
    PairMass.particle_two] at he
  exact he

lemma Closest.positive (h : X.Closest m t) (hx : X.x.q t ≠ 0) :
    0 < ‖(X.y m).q t‖ := by
  linarith only [norm_pos_iff.mpr hx,closest_span h]

lemma Closest.span (h : X.Closest m t) :
    max (max ‖X.second.q t-X.first.q t‖ ‖X.third.q t-X.first.q t‖)
      ‖X.third.q t-X.second.q t‖ ≤ 3*‖(X.y m).q t‖ := by
  have he : ‖X.second.q t-X.first.q t‖ ≤ 2*‖(X.y m).q t‖ := closest_span h
  have hb : ‖X.third.q t-X.first.q t‖ ≤ ‖(X.y m).q t‖+‖X.second.q t-X.first.q t‖ ∧
      ‖X.third.q t-X.second.q t‖ ≤ ‖(X.y m).q t‖+‖X.second.q t-X.first.q t‖ :=
    m.pair.center_dist _ _ _
  rw [max_le_iff,max_le_iff]
  exact ⟨⟨by linarith [norm_nonneg ((X.y m).q t)],by linarith [hb.1]⟩,by linarith [hb.2]⟩

end System

lemma Safe.closest_gap {ι : Type*} {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {q u : ℝ → Config ι} {t v A : ℝ} (p : Fin 5 ≃ ι) (h : Safe hm A v (q t) (u t))
    (hc : (labeled q u p).Closest (labelMasses M hm p) t) :
    2*A/v^2 ≤ 3*‖((labeled q u p).y (labelMasses M hm p)).q t‖ :=
  (h.spread (p.injective.ne (by decide : (0:Fin 5) ≠ 1))
    (p.injective.ne (by decide : (0:Fin 5) ≠ 2)) (p.injective.ne (by decide))).trans hc.span

end

/-!
## Messenger acceleration when the inner pair is closest
-/

section

namespace System

variable {X : System} {m : Masses} {t : ℝ}

variable {q : ℝ}

lemma Newton.momentum_cont (h : X.Newton m t) : ContinuousAt (X.momentum m) t :=
  (h.u₃.sub h.binary_accel).continuous.const_smul m.triple.μ

lemma Newton.messenger_deriv (h : X.Newton m t) :
    HasDerivAt (X.y m).q (m.triple.μ⁻¹ • X.momentum m t) t := by
  rw [momentum,inv_smul_smul₀ m.triple.μ_pos.ne']
  exact h.relative

namespace Isolated

lemma messenger_gap (h : X.Isolated m q t) :
    ‖(X.y m).q t‖ ≤ q/2 := by
  linarith only [(extent_bound h.size).2,h.large,m.extent_pos]

lemma binary_fields (h : X.Isolated m q t) (hc : X.Closest m t)
    (hx : X.x.q t ≠ 0) :
    ‖m.pair.center (field m.external (X.external t) (X.first.q t))
      (field m.external (X.external t) (X.second.q t))‖ ≤
      4*m.total/‖(X.y m).q t‖^2 := by
  rw [show 4*m.total/‖(X.y m).q t‖^2 = m.total/(‖(X.y m).q t‖/2)^2 by ring]
  have hd := half_pos (hc.positive hx)
  have he := (half_le_self (hc.positive hx).le).trans h.messenger_gap
  apply m.pair.center_norm <;> apply field_bound m.external_pos m.external_sum hd
  · intro i
    fin_cases i
    · exact hc.sides.1
    · exact he.trans (h.between 0 0)
    · exact he.trans (h.between 0 1)
  · intro i
    fin_cases i
    · exact hc.sides.2
    · exact he.trans (h.between 1 0)
    · exact he.trans (h.between 1 1)

lemma messenger_field (h : X.Isolated m q t) (hc : X.Closest m t) (hx : X.x.q t ≠ 0) :
    ‖X.thirdForce m t‖ ≤ 4*m.total/‖(X.y m).q t‖^2 := by
  have hd := half_pos (hc.positive hx)
  have he := (half_le_self (hc.positive hx).le).trans h.messenger_gap
  obtain ⟨hl,hr⟩ := hc.sides
  rw [norm_sub_rev] at hl hr
  have h₁ := source_bound m.pair.ha.le hd hl
  have h₂ := source_bound m.pair.hb.le hd hr
  have h₃ := source_bound m.outer.ha.le hd (he.trans (h.between 2 0))
  have h₄ := source_bound m.outer.hb.le hd (he.trans (h.between 2 1))
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le h₁ h₂) h₃) h₄).trans ?_
  rw [← add_div,← add_div,← add_div,
    show 4*m.total/‖(X.y m).q t‖^2 = m.total/(‖(X.y m).q t‖/2)^2 by ring]
  exact div_le_div_of_nonneg_right (by
    unfold Masses.total PairMass.total; linarith [m.positive]) (by positivity)

theorem momentum_deriv (h : X.Isolated m q t) (hn : X.Newton m t)
    (hc : X.Closest m t) (hx : X.x.q t ≠ 0) :
    ∃ a, HasDerivAt (X.momentum m) a t ∧
      ‖a‖ ≤ (8*m.triple.μ*m.total)/‖(X.y m).q t‖^2 := by
  refine ⟨_,(HasDerivAt.const_smul m.triple.μ (hn.u₃.sub hn.binary_accel)),?_⟩
  rw [norm_smul,Real.norm_of_nonneg m.triple.μ_pos.le]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (h.messenger_field hc hx) (h.binary_fields hc hx))) m.triple.μ_pos.le).trans_eq
      (by ring)

end Isolated
end System

end

/-!
## Kinetic estimates for an isolated triple

Ordering the particles by an arbitrary closest pair in the isolated
triple makes this a closest pair in the entire system.
-/

section

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    {r E : ℝ}

include hm in
lemma potential_separated {q : Config ι} (hs : Separated r q) (hr : 0 < r) :
    -(∑ i, M i)^2 / 2 ≤ potential M q * r := by
  rw [potential,div_mul_eq_mul_div,neg_div,← neg_le_neg_iff,neg_neg,← neg_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [sq,Finset.sum_mul,Finset.sum_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp [newton,mul_self_nonneg]
  · have hh := hs i j hij
    rw [newton,mul_neg,neg_mul,neg_neg,← mul_div_assoc,mul_one,div_mul_eq_mul_div,
      div_le_iff₀ (hr.trans_le hh)]
    exact mul_le_mul_of_nonneg_left hh (mul_pos (hm i) (hm j)).le

include hm in
lemma kinetic_separated {q u : Config ι} {Y : ℝ} (hs : Separated r q) (hr : 0 < r)
    (hy : r ≤ Y) (he : |totalEnergy M q u| ≤ E) :
    kinetic M u * r ≤ E*Y + (∑ i, M i)^2/2 := by
  have hh := mul_le_mul_of_nonneg_right (abs_le.mp he).2 hr.le
  unfold totalEnergy at hh
  linarith only [hh,potential_separated hm hs hr,
    mul_le_mul_of_nonneg_left hy ((abs_nonneg _).trans he)]

variable (p : Fin 5 ≃ ι) {q u : ℝ → Config ι} {t d : ℝ}

omit [Fintype ι] in
lemma labeled_separation
    (hi : (labeled q u p).Isolated (labelMasses M hm p) d t)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t) :
    Separated ‖(labeled q u p).x.q t‖ (q t) := by
  let X := labeled q u p
  let m := labelMasses M hm p
  let r := ‖X.x.q t‖
  have hr : r ≤ d/2 := by
    linarith only [(System.extent_bound hi.size).1,hi.large,m.extent_pos]
  have h₀₁ : r ≤ ‖q t (p 1)-q t (p 0)‖ := le_rfl
  have h₀₂ : r ≤ ‖q t (p 2)-q t (p 0)‖ := (System.closest_iff.mp hc).1
  have h₁₂ : r ≤ ‖q t (p 2)-q t (p 1)‖ := (System.closest_iff.mp hc).2
  have h₀₃ : r ≤ ‖q t (p 3)-q t (p 0)‖ := hr.trans (hi.between 0 0)
  have h₀₄ : r ≤ ‖q t (p 4)-q t (p 0)‖ := hr.trans (hi.between 0 1)
  have h₁₃ : r ≤ ‖q t (p 3)-q t (p 1)‖ := hr.trans (hi.between 1 0)
  have h₁₄ : r ≤ ‖q t (p 4)-q t (p 1)‖ := hr.trans (hi.between 1 1)
  have h₂₃ : r ≤ ‖q t (p 3)-q t (p 2)‖ := hr.trans (hi.between 2 0)
  have h₂₄ : r ≤ ‖q t (p 4)-q t (p 2)‖ := hr.trans (hi.between 2 1)
  have h₃₄ : r ≤ ‖q t (p 4)-q t (p 3)‖ :=
    (hr.trans (half_le_self hi.positive.le)).trans (le_min_iff.mp hi.gap).1
  intro i j hij
  obtain ⟨a,rfl⟩ := p.surjective i
  obtain ⟨b,rfl⟩ := p.surjective j
  have hab := mt (congrArg p) hij
  change r ≤ _
  fin_cases a <;> fin_cases b <;>
    first | exact (hab rfl).elim | assumption | rwa [norm_sub_rev (q t _)]

end

/-!
## Kinetic control of Jacobi momentum in a closest-pair chart
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) {q u : ℝ → Config ι} {t d E : ℝ}

lemma labeled_kinetic (q u : ℝ → Config ι) (t : ℝ) :
    let m := labelMasses M hm p
    let X := labeled q u p
    ‖X.innerMomentum m t‖^2 / (2*m.pair.μ) + ‖X.momentum m t‖^2 / (2*m.triple.μ)
      ≤ kinetic M (u t) := by
  let m := labelMasses M hm p
  let b := pack p (q t,u t)
  have he : fiveTerms kineticTerm m b = kinetic M (u t) := terms_eq hm p _ _
  rw [← he,inner_split (h := .triple) kinetic_split]
  refine le_add_of_nonneg_left ?_
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (half_pos (weights_pos m .triple i)).le (sq_nonneg _)

def momentumLimit (E : ℝ) :=
  let m := labelMasses M hm p
  (2*(m.pair.μ + m.triple.μ)) * (E*m.extent + (∑ i, M i)^2/2)

lemma momentumLimit_nonneg (hE : 0 ≤ E) : 0 ≤ momentumLimit hm p E := by
  let m := labelMasses M hm p
  exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg m.pair.μ_pos.le m.triple.μ_pos.le))
    (add_nonneg (mul_nonneg hE m.extent_pos.le) (div_nonneg (sq_nonneg _) (by norm_num)))

private lemma inner_products {x y z : Space} {a b k H : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hk : ‖z‖^2/(2*a)+‖y‖^2/(2*b) ≤ k) (hh : k*‖x‖ ≤ H) :
    ‖x‖*‖y‖^2 ≤ 2*(a+b)*H ∧ ‖x‖*‖z‖^2 ≤ 2*(a+b)*H := by
  have hy : 0 ≤ ‖y‖^2/(2*b) := by positivity
  have hz : 0 ≤ ‖z‖^2/(2*a) := by positivity
  have hn := (add_nonneg hz hy).trans hk
  have h₁ := (div_le_iff₀' (by positivity : 0 < 2*b)).mp
    ((le_add_of_nonneg_left hz).trans hk)
  have h₂ := (div_le_iff₀' (by positivity : 0 < 2*a)).mp
    ((le_add_of_nonneg_right hy).trans hk)
  have h₃ : ‖x‖*(2*(a+b)*k) ≤ 2*(a+b)*H := by
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(a+b) by positivity)]
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (h₁.trans (by gcongr; linarith)) (norm_nonneg _)) h₃,
    le_trans (mul_le_mul_of_nonneg_left (h₂.trans (by gcongr; linarith)) (norm_nonneg _)) h₃⟩

theorem labeled_momentum
    (hi : (labeled q u p).Isolated (labelMasses M hm p) d t)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t)
    (hx : (labeled q u p).x.q t ≠ 0) (he : |totalEnergy M (q t) (u t)| ≤ E) :
    let m := labelMasses M hm p
    let X := labeled q u p
    ‖X.x.q t‖*‖X.momentum m t‖^2 ≤ momentumLimit hm p E ∧
    ‖X.x.q t‖*‖X.innerMomentum m t‖^2 ≤ momentumLimit hm p E :=
  inner_products (labelMasses M hm p).pair.μ_pos (labelMasses M hm p).triple.μ_pos
    (labeled_kinetic hm p q u t)
    (kinetic_separated hm (labeled_separation hm p hi hc) (norm_pos_iff.mpr hx)
      (System.extent_bound hi.size).1 he)

end

end TruthMines.FiveBody
