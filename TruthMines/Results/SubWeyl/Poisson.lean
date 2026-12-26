module

public import TruthMines.Results.SubWeyl.Slice

/-!
# Poisson summation in a frame

The hypotheses on summability of the dual series are discharged by
the local Fourier calculation and the uniform tail bound.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology MeasureTheory Finset Asymptotics
open scoped FourierTransform ContDiff

private theorem grid_sampling {f : ℝ → ℂ} (hf : Smooth f) :
    Summable fun k : ℤ => 𝓕 f k := by
  let F := hf.2.toSchwartzMap hf.1
  have ht := (𝓕 F).isBigO_cocompact_rpow (-2)
  rw [SchwartzMap.fourier_coe] at ht
  simp only [Real.norm_eq_abs] at ht
  exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
    (ht.comp_tendsto Int.tendsto_coe_cofinite)

private theorem grid_poisson {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : Summable fun k : ℤ => 𝓕 f k) : ∑' k : ℤ, f k = ∑' k : ℤ, 𝓕 f k := by
  have hb : f =O[cocompact ℝ] (fun x : ℝ => |x|^(-(2 : ℝ))) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [hc.isCompact.compl_mem_cocompact] with x hx
    rw [image_eq_zero_of_notMem_tsupport hx,norm_zero,one_mul]
    exact norm_nonneg _
  simpa [fourier_coe_apply] using Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    hf (by norm_num : (1 : ℝ) < 2) hb hs 0

theorem plane_poisson {f g : ℝ → ℂ} {d : ℝ} (hd : 0 < d) (hf : Smooth f) (hg : Smooth g)
    (hs : Summable (fun z : Points => slice d f g z.2 z.1))
    (ht : Summable (fun z : Points => 𝓕 (row d f g z.2) z.1)) :
    ∑' z : Points, slice d f g z.2 z.1 = ∑' z : Points, 𝓕 (row d f g z.2) z.1 := by
  obtain ⟨r,hr⟩ := slice_support hd hf hg
  have hz : ∀ b ∉ bins r, ∀ x, slice d f g b x = 0 := by
    intro b hb
    refine hr b fun e => hb ?_
    simpa using (bin_mem (x := (b : ℝ)) (abs_le.mpr e))
  have h₁ : ∀ b ∉ bins r, ∑' a : ℤ, slice d f g b a = 0 := by
    intro b hb
    simp [hz b hb]
  have h₂ : ∀ k : ℤ, ∑' b : ℤ, row d f g k b = ∑ b ∈ bins r, row d f g k b := by
    intro k
    apply tsum_eq_sum
    intro b hb
    simp [row,transform,hz b hb]
  have h₃ : ∀ b ∈ bins r, ∑' a : ℤ, slice d f g b a = ∑' k : ℤ, row d f g k b := by
    intro b _
    have h := smooth_slice hf hg d b
    exact grid_poisson h.1.continuous h.2 (grid_sampling h)
  have h₄ : ∀ k : ℤ, ∑' b : ℤ, row d f g k b = ∑' l : ℤ, 𝓕 (row d f g k) l := by
    intro k
    exact grid_poisson (continuous_row hf hg d k) (row_compact hd hf hg k)
      (ht.comp_injective (i := fun l : ℤ => (l,k)) (fun a b h => congrArg Prod.fst h))
  rw [hs.tsum_prod,ht.tsum_prod,← Summable.tsum_comm (f := fun a b : ℤ => slice d f g b a) hs,
    ← Summable.tsum_comm (f := fun l k : ℤ => 𝓕 (row d f g k) l) ht,tsum_eq_sum h₁,
    sum_congr rfl h₃]
  simp_rw [← h₄,h₂]
  exact (Summable.tsum_finsetSum (f := fun b k : ℤ => row d f g k b)
    (s := bins r) (fun b _ => grid_sampling (smooth_slice hf hg _ b))).symm

def dual (A : Angle) (B : Frame) (p q : ℝ) : Frame :=
  ⟨2*A.d*p/B.a, -2*A.d*q/B.b⟩

def packet (f : ℝ → ℂ) (p z : ℝ) := (↑(√|p|) : ℂ) * 𝓕 f (p*z)

def factor (A : Angle) (B : Frame) (p q : ℝ) :=
  B.vol / (2*A.d) / (√|p| * √|q|)

theorem dual_volume (A : Angle) {B : Frame} (p q : ℝ) :
    (dual A B p q).vol = (2*A.d)^2*(|p| * |q|)/B.vol := by
  have hd := A.pos
  simp only [dual,Frame.vol,abs_div,abs_mul,abs_neg,abs_of_pos hd,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [div_mul_div_comm]
  ring

theorem summable_weight (A : Angle) {B : Frame} (hb : 0 < B.vol) {f g : ℝ → ℂ}
    (hf : Smooth f) (hg : Smooth g) : Summable (weight A B f g) := by
  obtain ⟨r,hr⟩ := hf.range
  obtain ⟨s,hs⟩ := hg.range
  apply summable_of_ne_finset_zero (s := (Frame.finite A hb r s).toFinset)
  intro z hz
  by_contra hn
  have h : z ∈ B.box A r s :=
    ⟨hr _ (left_ne_zero_of_mul hn),hs _ (right_ne_zero_of_mul hn)⟩
  exact hz (by simpa using h)

private theorem dual_grid (A : Angle) {B : Frame} (hb : 0 < B.vol) {p q : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) {f g : ℝ → ℂ} (hf : Smooth f) (hg : Smooth g) (z : Points) :
    𝓕 (row A.d (fun x => f (x/B.a)) (fun x => g (x/B.b)) z.2) z.1 =
      (factor A B p q : ℂ) * weight A (dual A B p q) (packet f p) (packet g q) z := by
  have hd := A.pos
  have ha := Frame.left_ne hb
  have hb' := Frame.right_ne hb
  have hx : B.a*((z.1+A.d*z.2)/(2*A.d)) = p*(dual A B p q).x A z := by
    change _ = p*((z.1+A.d*z.2)/(2*A.d*p/B.a))
    field_simp
  have hy : B.b*((z.1-A.d*z.2)/(-2*A.d)) = q*(dual A B p q).y A z := by
    change _ = q*((z.1+ -A.d*z.2)/(-2*A.d*q/B.b))
    field_simp
    ring
  rw [dual_row hd (hf.divide ha) (hg.divide hb'),comp_div_transform f ha,comp_div_transform g hb',
    hx,hy]
  have ht : 0 < √|p| := Real.sqrt_pos.2 (abs_pos.mpr hp)
  have hu : 0 < √|q| := Real.sqrt_pos.2 (abs_pos.mpr hq)
  simp only [weight,factor,Frame.vol,packet]
  push_cast
  have htn : (↑(√|p|) : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hun : (↑(√|q|) : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  field_simp

theorem scaled_poisson (A : Angle) {B : Frame} (hb : 0 < B.vol) {p q : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) {f g : ℝ → ℂ} (hf : Smooth f) (hg : Smooth g)
    (hdual : Summable (weight A (dual A B p q) (packet f p) (packet g q))) :
    (∑' z, weight A B f g z) = (factor A B p q : ℂ) *
      ∑' z, weight A (dual A B p q) (packet f p) (packet g q) z := by
  have hu : (fun z : Points => slice A.d (fun x => f (x/B.a))
      (fun x => g (x/B.b)) z.2 z.1) = weight A B f g := by
    ext1 z
    simp [slice,weight,Frame.x,Frame.y,coord,line,sub_eq_add_neg]
  have hs := summable_weight A hb hf hg
  rw [← hu] at hs ⊢
  rw [plane_poisson A.pos (hf.divide (Frame.left_ne hb)) (hg.divide (Frame.right_ne hb)) hs]
  · simp_rw [dual_grid A hb hp hq hf hg,tsum_mul_left]
  · simp_rw [dual_grid A hb hp hq hf hg]
    exact hdual.mul_left _

end TruthMines.Results.SubWeyl
