module

public import TruthMines.Results.MahlerCount.Grid

/-!
# Coding complex ratios by signs of real linear forms
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


def mesh (K : ℕ) : Finset ℂ :=
  ((ints (4*K)) ×ˢ (ints (4*K))).image (fun c => ⟨(c.1:ℝ)/K, (c.2:ℝ)/K⟩)

theorem card_mesh (K : ℕ) : (mesh K).card ≤ (8*K+1)^2 := by
  refine card_image_le.trans ?_
  rw [card_product, card_ints]
  exact le_of_eq (by ring)

variable {K : ℕ}

private theorem mesh_close (hK : 0 < K) (z : ℂ) (h : ‖z‖ ≤ 4) :
    ∃ w ∈ mesh K, ‖z-w‖ ≤ 2/(K:ℝ) := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hm : ∀ x : ℝ, |x| ≤ 4 → toward K x ∈ ints (4*K) := by
    intro x hx
    apply mem_ints
    have hh := (toward_bounds hk x).1.trans hx
    rw [abs_div, abs_of_pos hk, div_le_iff₀ hk] at hh
    exact_mod_cast hh
  have hr := hm _ ((Complex.abs_re_le_norm z).trans h)
  have hi := hm _ ((Complex.abs_im_le_norm z).trans h)
  refine ⟨_, mem_image.mpr ⟨(toward K z.re, toward K z.im), mem_product.mpr ⟨hr, hi⟩, rfl⟩, ?_⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  exact (add_le_add (toward_bounds hk z.re).2 (toward_bounds hk z.im).2).trans (by
    ring_nf; exact le_rfl)

def component : Bool → ℂ →ₗ[ℝ] ℝ
  | false => Complex.reLm
  | true => Complex.imLm

private theorem component_le (c : Bool) (x : ℂ) : |component c x| ≤ ‖x‖ := by
  cases c
  · exact Complex.abs_re_le_norm x
  · exact Complex.abs_im_le_norm x

private theorem one_side (hK : 0 < K) {q p u v : ℂ} (hv : ‖v‖ ≤ 1) (hp : p ≠ 0)
    (L : ℂ →ₗ[ℝ] ℝ) (hL : ∀ x : ℂ, |L x| ≤ ‖x‖)
    (e : ℂ) (he : ‖e‖ = 1) (hl : L e = 1)
    (hh : ∀ w ∈ mesh K, L ((v-w)*p) < 0 → L ((u-w)*q) ≤ 0) :
    L ((u-v)*q) ≤ 5/(K:ℝ)*‖q‖ := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hk0 : 0 < (K:ℝ) := by exact_mod_cast hK
  have hp0 := norm_pos_iff.mpr hp
  let δ : ℂ := ((3/(K:ℝ)*‖p‖) • e) / p
  have hδ : ‖δ‖ = 3/(K:ℝ) := by
    dsimp only [δ]
    rw [norm_div, norm_smul, he, mul_one, Real.norm_of_nonneg
      (by positivity), mul_div_cancel_right₀ _ hp0.ne']
  have hlδ : L (δ*p) = 3/(K:ℝ)*‖p‖ := by
    dsimp only [δ]
    rw [div_mul_cancel₀ _ hp, map_smul, hl, smul_eq_mul, mul_one]
  have h4 : ‖v+δ‖ ≤ 4 := by
    have h3 : 3/(K:ℝ) ≤ 3 := (div_le_iff₀ hk0).mpr (by linarith)
    linarith [norm_add_le v δ]
  obtain ⟨w, hw, hdist⟩ := mesh_close hK _ h4
  have h5 : ‖w-v‖ ≤ 5/(K:ℝ) := by
    rw [norm_sub_rev]
    refine le_trans (norm_sub_le_norm_sub_add_norm_sub v (v+δ) w) ?_
    rw [show v-(v+δ) = -δ by ring, norm_neg, hδ]
    linarith [show (3:ℝ)/K + 2/K = 5/K by ring]
  have hneg : L ((v-w)*p) < 0 := by
    rw [show (v-w)*p = (v+δ-w)*p - δ*p by ring, map_sub, hlδ]
    apply sub_neg.mpr
    apply (le_abs_self _).trans_lt
    apply (hL _).trans_lt
    rw [norm_mul]
    exact mul_lt_mul_of_pos_right (hdist.trans_lt (by gcongr; norm_num)) hp0
  rw [show (u-v)*q = (u-w)*q + (w-v)*q by ring, map_add]
  apply le_trans (add_le_of_nonpos_left (hh w hw hneg))
  exact (le_abs_self _).trans ((hL _).trans (by rw [norm_mul]; gcongr))

theorem same_signs (hK : 0 < K) {q p u v : ℂ} (hv : ‖v‖ ≤ 1) (hq : q ≠ 0) (hp : p ≠ 0)
    (hh : ∀ w ∈ mesh K, ∀ c : Bool, 0 < component c (q*u-w*q) ↔
      0 < component c (p*v-w*p)) : ‖u-v‖ ≤ 16/(K:ℝ) := by
  have h : ∀ c : Bool, |component c ((u-v)*q)| ≤ 5/(K:ℝ)*‖q‖ := by
    intro c
    let e := if c then Complex.I else (1:ℂ)
    have he : ‖e‖ = 1 := by cases c <;> simp [e]
    have hl : component c e = 1 := by cases c <;> simp [e, component]
    have ha : ∀ w ∈ mesh K, 0 < component c ((u-w)*q) ↔ 0 < component c ((v-w)*p) := by
      intro w hw
      rw [show (u-w)*q = q*u-w*q by ring, show (v-w)*p = p*v-w*p by ring]
      exact hh w hw c
    rw [abs_le]
    constructor
    · have h' := one_side (q := q) (u := u) hK hv hp (-(component c))
        (fun x => by simpa using component_le c x) (-e) (by simpa using he)
        (by simp [hl]) (fun w hw hneg => by
          simp only [LinearMap.neg_apply, neg_lt_zero, neg_nonpos] at *
          exact ((ha w hw).mpr hneg).le)
      rw [LinearMap.neg_apply] at h'
      linarith
    · exact one_side hK hv hp (component c) (component_le c) e he hl
        (fun w hw hneg => le_of_not_gt (fun hpos => hneg.not_ge ((ha w hw).mp hpos).le))
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hq)
  rw [← norm_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add (h false) (h true)).trans ?_)
  rw [← add_mul, show (5:ℝ)/K+5/K = 10/K by ring]
  gcongr
  norm_num

end TruthMines.Results.MahlerCount
