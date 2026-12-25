module

public import TruthMines.Results.Autoconvolution.Iterate
public import TruthMines.Results.Autoconvolution.Divergence

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

open Finset (range)
open Filter

variable {u v : ℕ → ℝ → ℝ} {n : ℕ} {e : ℝ}

private lemma choose_cut (hp : 2 < p) :
    ∃ e : ℝ, 0 < e ∧ e^(p-2)*totalC p = saving p/2 := by
  have ha := saving_pos hp
  have hb := totalC_pos hp
  refine ⟨(saving p / 2 / totalC p) ^ ((p-2)⁻¹), by positivity, ?_⟩
  rw [Real.rpow_inv_rpow (by positivity) (by linarith), div_mul_cancel₀ _ hb.ne']

/-- Once the cutoff fraction is fixed the exceptional peaks cost order d M.
The sum of the gains is at least a constant times d M^(p−1). -/
private lemma squeeze (P : Profile p d M f) (F : Family f d M n u v)
    (hd₁ : d ≤ 1) (hm₁ : 1 ≤ M) (he : 0 < e) (hcut : e^(p-2)*totalC p = saving p/2) :
    saving p/512 * M^(p-2) ≤ budget p + 8*totalC p/e^2 * (base p+1) := by
  have hp := P.hp
  have hd := P.hd
  have hm := P.hM
  have hs := saving_pos hp
  have ht := totalC_pos hp
  let A := ∑ i ∈ range n, (∫ x, u i x)^2
  have small : (e*M) ^ (p-2) * (totalC p * M * A) = saving p/2 * M^(p-1) * A := by
    have hh : M^(p-2)*M = M^(p-1) := by
      rw [show p-2 = p-1-1 by ring, rp_step (by linarith) hm.le]
    rw [Real.mul_rpow he.le hm.le, ← hcut, ← hh]
    ring
  have large : 8*totalC p*d*M^3/(e*M)^2 * energy p f ≤
      d*M*(8*totalC p/e^2*(base p+1)) := by
    apply (mul_le_mul_of_nonneg_left (P.level.trans (add_le_add_right hd₁ (base p)))
      (show 0 ≤ 8*totalC p*d*M^3/(e*M)^2 by positivity)).trans_eq
    field_simp
  have q := (F.budget_le P).trans (add_le_add_right (F.fees P he) (budget p*d))
  change saving p * M^(p-1) * A ≤ budget p*d +
    ((e*M) ^ (p-2) * (totalC p * M * A) + _ ) at q
  rw [small] at q
  have hw : budget p*d ≤ d*M*budget p := by
    have hb : 0 < budget p := add_pos one_pos (rate_pos hp)
    linarith only [mul_le_mul_of_nonneg_left hm₁ (mul_pos hd hb).le]
  have low : (saving p/2 * M^(p-1))*(d/256) ≤ (saving p/2*M^(p-1))*A :=
    mul_le_mul_of_nonneg_left F.gain (by positivity)
  have heq : d*M*(saving p/512 * M^(p-2)) = (saving p/2*M^(p-1))*(d/256) := by
    rw [← rp_step (by linarith : 1 < p-1) hm.le, show p-1-1 = p-2 by ring]
    ring
  apply le_of_mul_le_mul_left _ (mul_pos hd hm)
  linarith only [heq, low, q, hw, large]

private lemma threshold (hp : 2 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {d M : ℝ} {f : ℝ → ℝ}, Profile p d M f →
      d ≤ 1 → (∀ {n : ℕ} {u v : ℕ → ℝ → ℝ}, Family f d M n u v → M ≤ K) := by
  obtain ⟨e, he, hc⟩ := choose_cut hp
  let L := (budget p + 8*totalC p/e^2 * (base p+1))/(saving p/512)
  have H := (tendsto_atTop.1 (tendsto_rpow_atTop (by linarith : 0 < p-2))) (L+1)
  obtain ⟨B,hB⟩ := eventually_atTop.1 H
  refine ⟨max 1 B, lt_of_lt_of_le one_pos (le_max_left ..), ?_⟩
  intro d' m f' P hd₁ n u' v' F
  by_contra! h
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp h
  have hh : m^(p-2) ≤ L := by
    rw [show L = _ from rfl, le_div_iff₀ (div_pos (saving_pos hp) (by norm_num)), mul_comm]
    exact squeeze P F hd₁ h₁.le he hc
  linarith only [hh, hB m h₂.le]

/-- At one common scale, every even bounded density has energy strictly
above the unrestricted infimum by at least that scale. -/
lemma separated (hp : 2 < p) :
    ∃ d : ℝ, 0 < d ∧ ∀ f : ℝ → ℝ, Prob f 1 → Function.Even f → base p + d ≤ energy p f := by
  obtain ⟨K,hK,top⟩ := threshold hp
  obtain ⟨D,hD,lo⟩ := large_L2 hp hK
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (lt_min hD zero_lt_one)
  let d : ℝ := 1/((k:ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  have hn : ((k+1:ℕ):ℝ)*d = 1 := by
    unfold d
    rw [Nat.cast_succ]
    field_simp
  refine ⟨d,hd,?_⟩
  intro a ha ea
  by_contra! h
  let f := conv a (box d)
  have hf : Prob f (1+d) := ha.convolve (box_prob hd)
  have e : energy p f ≤ base p + d := (ha.smooth (by linarith : 1 < p) (box_prob hd)).trans h.le
  let M := ∫ x, f x ^ 2
  have hm : K < M := lo hd (lt_min_iff.mp hk).1.le hf e
  have P : Profile p d M f :=
    ⟨hp, hd, hK.trans hm, hf, e, rfl, fun _ hx => central ha ea hd hx⟩
  obtain ⟨u,v,F⟩ := has_family ha ea hd hn (hK.trans hm) rfl
  exact hm.not_ge (top P (lt_min_iff.mp hk).2.le F)

end TruthMines.Results.Autoconvolution
