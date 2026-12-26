module

public import TruthMines.Results.SubWeyl.Window
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Two successive one-dimensional Fourier transforms

The variable in the first integral is translated to the first embedding.
In those coordinates only the second window depends on the remaining
integration variable. This gives both the dual lattice and its covolume.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology MeasureTheory Real
open scoped FourierTransform ContDiff

def wave (t : ℝ) := Complex.exp ((↑(2*π*t) : ℂ) * Complex.I)

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]
@[simp] theorem norm_wave (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem wave_add (u v : ℝ) : wave (u+v) = wave u * wave v := by
  simp only [wave,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem transform (f : ℝ → ℂ) (t : ℝ) :
    𝓕 f t = ∫ x : ℝ, wave (-x*t) * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1
  ext1 x
  rw [smul_eq_mul,wave,show -2*π*x*t = 2*π*(-x*t) by ring]

theorem comp_div_transform (f : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    𝓕 (fun x => f (x/a)) t = (↑|a| : ℂ) * 𝓕 f (a*t) := by
  rw [transform,transform,← Complex.real_smul, ← Measure.integral_comp_div]
  congr 1
  ext1 x
  rw [show -(x/a)*(a*t) = -x*t by field_simp]

def Smooth (f : ℝ → ℂ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f

theorem Smooth.divide {f : ℝ → ℂ} (hf : Smooth f) {a : ℝ} (ha : a ≠ 0) :
    Smooth (fun x => f (x/a)) := by
  refine ⟨hf.1.comp (contDiff_id.div_const a),?_⟩
  convert hf.2.comp_smul (inv_ne_zero ha) using 1
  ext1 x
  rw [smul_eq_mul,div_eq_inv_mul]

def slice (d : ℝ) (f g : ℝ → ℂ) (b x : ℝ) := f (x+d*b) * g (x-d*b)

theorem smooth_slice {f g : ℝ → ℂ} (hf : Smooth f) (hg : Smooth g) (d b : ℝ) :
    Smooth (slice d f g b) := by
  exact ⟨(hf.1.comp (contDiff_id.add contDiff_const)).mul
    (hg.1.comp (contDiff_id.sub contDiff_const)),
    (hf.2.comp_homeomorph (Homeomorph.addRight (d*b))).mul_right⟩

theorem Smooth.range {f : ℝ → ℂ} (hf : Smooth f) :
    ∃ M : ℝ, ∀ x, f x ≠ 0 → |x| ≤ M := by
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hf.2.isCompact.isBounded
  exact ⟨M,fun x h => by
    simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hM (subset_tsupport _ h))⟩

def row (d : ℝ) (f g : ℝ → ℂ) (k b : ℝ) := 𝓕 (slice d f g b) k

theorem row_rep (d : ℝ) (f g : ℝ → ℂ) (k b : ℝ) :
    row d f g k b =
      ∫ u : ℝ, wave (-(u-d*b)*k) * (f u * g (u-2*d*b)) := by
  rw [row,transform,← integral_add_right_eq_self
    (fun u => wave (-(u-d*b)*k) * (f u * g (u-2*d*b))) (d*b)]
  congr 1
  ext1 x
  simp only [slice, add_sub_cancel_right, show x+d*b-2*d*b = x-d*b by ring]

variable {d : ℝ} {f g : ℝ → ℂ}

theorem continuous_row (hf : Smooth f) (hg : Smooth g) (d k : ℝ) :
    Continuous (row d f g k) := by
  let H := fun b u : ℝ => wave (-(u-d*b)*k) * (f u * g (u-2*d*b))
  have he : row d f g k = fun b => ∫ u in tsupport f, H b u := by
    ext1 b
    rw [row_rep, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    simp [H,image_eq_zero_of_notMem_tsupport hx]
  rw [he]
  refine continuous_parametric_integral_of_continuous ?_ hf.2.isCompact
  have := hf.1.continuous
  have := hg.1.continuous
  unfold Function.uncurry H wave
  fun_prop

theorem slice_support (hd : 0 < d) (hf : Smooth f) (hg : Smooth g) :
    ∃ r : ℝ, ∀ b : ℝ, b ∉ Set.Icc (-r) r → ∀ x, slice d f g b x = 0 := by
  obtain ⟨M,hM⟩ := hf.range
  obtain ⟨N,hN⟩ := hg.range
  refine ⟨(M+N)/(2*d),?_⟩
  intro b hb x
  by_contra hn
  have h₁ := hM _ (left_ne_zero_of_mul hn)
  have h₂ := hN _ (right_ne_zero_of_mul hn)
  change |x+d*b| ≤ M at h₁
  change |x-d*b| ≤ N at h₂
  apply hb
  rw [Set.mem_Icc,← abs_le,le_div_iff₀ (by positivity),mul_comm,← abs_of_pos
    (show 0 < 2*d by positivity),← abs_mul,show 2*d*b = x+d*b-(x-d*b) by ring]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

theorem row_compact (hd : 0 < d) (hf : Smooth f) (hg : Smooth g) (k : ℝ) :
    HasCompactSupport (row d f g k) := by
  obtain ⟨r,hr⟩ := slice_support hd hf hg
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -r) (b := r)) ?_
  intro b hb
  by_contra hn
  change row d f g k b ≠ 0 at hb
  exact hb (by simp [row,transform,hr b hn])

private theorem joint_compact (hd : 0 < d) (hf : Smooth f) (hg : Smooth g)
    (p : ℝ → ℝ → ℂ) : HasCompactSupport
      (Function.uncurry (fun b u : ℝ => p b u * (f u * g (u-2*d*b)))) := by
  obtain ⟨r,hr⟩ := slice_support hd hf hg
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -r) (b := r)).prod hf.2.isCompact) ?_
  rintro ⟨b,u⟩ h
  have hn : f u * g (u-2*d*b) ≠ 0 := right_ne_zero_of_mul h
  refine ⟨?_,subset_tsupport _ (left_ne_zero_of_mul hn)⟩
  by_contra hb
  exact hn (by simpa [slice,show u-d*b-d*b = u-2*d*b by ring] using hr b hb (u-d*b))

theorem dual_row (hd : 0 < d) (hf : Smooth f) (hg : Smooth g) (k l : ℝ) :
    𝓕 (row d f g k) l = ((2*d)⁻¹ : ℝ) *
      (𝓕 f ((l+d*k)/(2*d)) * 𝓕 g ((l-d*k)/(-2*d))) := by
  let p := (l+d*k)/(2*d)
  let q := (l-d*k)/(-2*d)
  let a := fun b u : ℝ => wave (-b*l) * wave (-(u-d*b)*k)
  have hi : Integrable (Function.uncurry (fun b u => a b u * (f u * g (u-2*d*b))))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (joint_compact hd hf hg a)
    have := hf.1.continuous
    have := hg.1.continuous
    unfold Function.uncurry a wave
    fun_prop
  have he : ∀ u, (∫ b : ℝ, a b u * (f u * g (u-2*d*b))) =
      wave (-u*p) * f u * (((2*d)⁻¹ : ℝ) * 𝓕 g q) := by
    intro u
    have H : (∫ b : ℝ, wave (-(u-2*d*b)*q) * g (u-2*d*b)) =
        ((2*d)⁻¹ : ℝ) * 𝓕 g q := by
      rw [transform, ← integral_add_left_eq_self (fun v => wave (-v*q)*g v) u]
      have hm := Measure.integral_comp_mul_left (fun v => wave (-(u+v)*q)*g (u+v)) (-(2*d))
      simpa only [abs_inv,abs_neg,abs_of_pos (show 0 < 2*d by positivity),neg_mul,
        ← sub_eq_add_neg,Complex.real_smul] using hm
    rw [← H, ← integral_const_mul]
    congr 1
    ext1 b
    have he' : -b*l + -(u-d*b)*k = -u*p + -(u-2*d*b)*q := by
      unfold p q
      field_simp
      ring
    rw [show a b u = wave (-u*p)*wave (-(u-2*d*b)*q) by
      unfold a; rw [← wave_add,he',wave_add]]
    ring
  rw [transform]
  simp only [row_rep,← integral_const_mul,← mul_assoc]
  change (∫ b : ℝ, ∫ u : ℝ, a b u * f u * g (u-2*d*b)) = _
  simp_rw [mul_assoc (a _ _)]
  rw [integral_integral_swap hi]
  simp_rw [he,integral_mul_const]
  rw [← transform]
  unfold p q
  ring

end TruthMines.Results.SubWeyl
