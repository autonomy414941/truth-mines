module

public import TruthMines.Results.DiagonalRamsey.Symmetry
public import TruthMines.Results.ThreeColorDiagonalRamsey.Statement

/-!
# Single-vertex convexity on the three-color degree simplex

When every vertex in `W ⊆ S` has maximum color degree at most `p_hi * |S|`,
all normalized color-degree triples lie in the inverted equilateral triangle
`{(d₀, d₁, d₂) : d₀ + d₁ + d₂ = 1 - 1/|S|, d_c ≤ p_hi}`.

Both `-log p` and the two-point relative entropy `charge p θ` are decreasing
and convex in `p > 0`. Consequently, for every triple `(p₀, p₁, p₂)` with
`S_min ≤ p₀ + p₁ + p₂` and `p_c ≤ p_hi`, the symmetric three-move price sum is
bounded above by its value at the single extreme vertex `(p_hi, p_hi, S_min - 2 * p_hi)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.ThreeColorDiagonalRamsey

open Finset Real
open TruthMines.Results.DiagonalRamsey
open TruthMines.Results.DiagonalRamsey.Twin

private def chargeMinorant (θ p d : ℝ) : ℝ :=
  (p + (1 - p) * θ) * (log d + 1) - p * d + (1 - p) * (1 - θ) * log (1 - θ)

private lemma chargeMinorant_le {θ p d : ℝ} (ht : 0 ≤ θ) (ht' : θ < 1)
    (hp : 0 < p) (hd : 0 < d) :
    chargeMinorant θ p d ≤ charge p θ := by
  have hb := boost_pos hp ht ht'
  have he : p * boost p θ = p + (1 - p) * θ := by unfold boost; field_simp; ring
  have hl := log_le_sub_one_of_pos (div_pos hd hb)
  rw [log_div hd.ne' hb.ne'] at hl
  have hh := mul_le_mul_of_nonneg_left hl (mul_pos hp hb).le
  rw [mul_sub, mul_sub, mul_assoc p (boost p θ) (d / _), mul_div_cancel₀ _ hb.ne'] at hh
  unfold chargeMinorant charge
  rw [← he]
  linarith only [hh]

/-- `charge p θ` is decreasing (antitone) in `p` on `(0, ∞)` for `0 ≤ θ < 1`. -/
theorem charge_anti {p q θ : ℝ} (hp : 0 < p) (hpq : p ≤ q) (ht : 0 ≤ θ) (ht' : θ < 1) :
    charge q θ ≤ charge p θ := by
  have hq : 0 < q := hp.trans_le hpq
  let d := boost q θ
  have hd : 0 < d := boost_pos hq ht ht'
  have h1 : 0 < 1 - θ := sub_pos.mpr ht'
  have he : q * d = q + (1 - q) * θ := by unfold d boost; field_simp; ring
  have hq_eq : charge q θ = chargeMinorant θ q d := by
    unfold charge chargeMinorant
    rw [he]
    ring
  refine le_trans ?_ (chargeMinorant_le ht ht' hp hd)
  rw [hq_eq]
  have hu : 0 < d / (1 - θ) := div_pos hd h1
  have hlog := log_le_sub_one_of_pos hu
  rw [log_div hd.ne' h1.ne'] at hlog
  have hmul : 0 ≤ (q - p) * (1 - θ) := mul_nonneg (sub_nonneg.mpr hpq) h1.le
  have hprod := mul_nonpos_of_nonneg_of_nonpos hmul (sub_nonpos.mpr hlog)
  have hdiff : chargeMinorant θ q d - chargeMinorant θ p d =
      (q - p) * (1 - θ) * ((log d - log (1 - θ)) - (d / (1 - θ) - 1)) := by
    unfold chargeMinorant
    field_simp [h1.ne']
    ring
  linarith only [hprod, hdiff]

/-- Cost of extending the clique in the first slot while applying partial tilt `θ`
to the other two simultaneous common-neighbourhood layers. -/
def tripleMoveTerm (u J θ x y z : ℝ) : ℝ :=
  exp (-u + full x J + partialCost y J θ + partialCost z J θ)

/-- Symmetric sum of the three clique-extension move prices across all three colors. -/
def tripleMoveSum (u J θ p₀ p₁ p₂ : ℝ) : ℝ :=
  tripleMoveTerm u J θ p₀ p₁ p₂ +
  tripleMoveTerm u J θ p₁ p₂ p₀ +
  tripleMoveTerm u J θ p₂ p₀ p₁

theorem tripleMoveTerm_anti {u J θ x₁ x₂ y₁ y₂ z₁ z₂ : ℝ}
    (hJ : 0 < J) (ht : 0 ≤ θ) (ht' : θ < 1)
    (hx : 0 < x₁) (hxle : x₁ ≤ x₂)
    (hy : 0 < y₁) (hyle : y₁ ≤ y₂)
    (hz : 0 < z₁) (hzle : z₁ ≤ z₂) :
    tripleMoveTerm u J θ x₂ y₂ z₂ ≤ tripleMoveTerm u J θ x₁ y₁ z₁ := by
  unfold tripleMoveTerm full partialCost
  rw [exp_le_exp]
  have hlx : -J * log x₂ ≤ -J * log x₁ :=
    mul_le_mul_of_nonpos_left (log_le_log hx hxle) (neg_nonpos.mpr hJ.le)
  have hcy : J * charge y₂ θ ≤ J * charge y₁ θ :=
    mul_le_mul_of_nonneg_left (charge_anti hy hyle ht ht') hJ.le
  have hcz : J * charge z₂ θ ≤ J * charge z₁ θ :=
    mul_le_mul_of_nonneg_left (charge_anti hz hzle ht ht') hJ.le
  linarith only [hlx, hcy, hcz]

private lemma convex_pos {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : 0 < u) (hv : 0 < v) : 0 < a * u + b * v := by
  rcases ha.eq_or_lt with h0 | ha'
  · have hb1 : b = 1 := by linarith
    rw [← h0, hb1]
    linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu) (mul_nonneg hb hv.le)

private theorem two_point_convex_term {u J θ a b x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hJ : 0 < J) (ht : 0 ≤ θ) (ht' : θ < 1)
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hz₁ : 0 < z₁)
    (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) (hz₂ : 0 < z₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    tripleMoveTerm u J θ (a * x₁ + b * x₂) (a * y₁ + b * y₂) (a * z₁ + b * z₂) ≤
      a * tripleMoveTerm u J θ x₁ y₁ z₁ + b * tripleMoveTerm u J θ x₂ y₂ z₂ := by
  have hx := convex_pos ha hb hab hx₁ hx₂
  have hy := convex_pos ha hb hab hy₁ hy₂
  have hz := convex_pos ha hb hab hz₁ hz₂
  have hl := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr hx₁) (Set.mem_Ioi.mpr hx₂) ha hb hab
  simp only [smul_eq_mul] at hl
  have hcy := charge_convex ht ht' hy₁ hy₂ ha hb hab rfl hy
  have hcz := charge_convex ht ht' hz₁ hz₂ ha hb hab rfl hz
  unfold tripleMoveTerm
  refine le_trans ?_ (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  rw [exp_le_exp]
  simp only [smul_eq_mul, full, partialCost]
  linarith only [mul_le_mul_of_nonneg_left hl hJ.le,
    mul_le_mul_of_nonneg_left hcy hJ.le,
    mul_le_mul_of_nonneg_left hcz hJ.le,
    congrArg (fun w ↦ w * (-u + 0.000005)) hab]

private theorem three_point_convex_term {u J θ w₀ w₁ w₂ x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hJ : 0 < J) (ht : 0 ≤ θ) (ht' : θ < 1)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 < z₀)
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hz₁ : 0 < z₁)
    (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) (hz₂ : 0 < z₂)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) :
    tripleMoveTerm u J θ
        (w₀ * x₀ + w₁ * x₁ + w₂ * x₂)
        (w₀ * y₀ + w₁ * y₁ + w₂ * y₂)
        (w₀ * z₀ + w₁ * z₁ + w₂ * z₂) ≤
      w₀ * tripleMoveTerm u J θ x₀ y₀ z₀ +
      w₁ * tripleMoveTerm u J θ x₁ y₁ z₁ +
      w₂ * tripleMoveTerm u J θ x₂ y₂ z₂ := by
  by_cases h12 : w₁ + w₂ = 0
  · have hw₁0 : w₁ = 0 := by linarith
    have hw₂0 : w₂ = 0 := by linarith
    have hw₀1 : w₀ = 1 := by linarith
    simp [hw₁0, hw₂0, hw₀1]
  have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm h12)
  let a := w₁ / (w₁ + w₂)
  let b := w₂ / (w₁ + w₂)
  have ha : 0 ≤ a := div_nonneg hw₁ h12_pos.le
  have hb : 0 ≤ b := div_nonneg hw₂ h12_pos.le
  have hab : a + b = 1 := by unfold a b; field_simp [h12]
  have hsplit (v₀ v₁ v₂ : ℝ) :
      w₀ * v₀ + w₁ * v₁ + w₂ * v₂ = w₀ * v₀ + (w₁ + w₂) * (a * v₁ + b * v₂) := by
    unfold a b; field_simp [h12]; ring
  rw [hsplit x₀ x₁ x₂, hsplit y₀ y₁ y₂, hsplit z₀ z₁ z₂]
  have hx12 : 0 < a * x₁ + b * x₂ := by
    rcases ha.eq_or_lt with h0 | ha'
    · have hb1 : b = 1 := by linarith
      rw [← h0, hb1]; simpa using hx₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx₁) (mul_nonneg hb hx₂.le)
  have hy12 : 0 < a * y₁ + b * y₂ := by
    rcases ha.eq_or_lt with h0 | ha'
    · have hb1 : b = 1 := by linarith
      rw [← h0, hb1]; simpa using hy₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hy₁) (mul_nonneg hb hy₂.le)
  have hz12 : 0 < a * z₁ + b * z₂ := by
    rcases ha.eq_or_lt with h0 | ha'
    · have hb1 : b = 1 := by linarith
      rw [← h0, hb1]; simpa using hz₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hz₁) (mul_nonneg hb hz₂.le)
  have houter := two_point_convex_term (u := u) hJ ht ht' hx₀ hy₀ hz₀ hx12 hy12 hz12
    hw₀ h12_pos.le (by linarith)
  have hinner := two_point_convex_term (u := u) hJ ht ht' hx₁ hy₁ hz₁ hx₂ hy₂ hz₂ ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hinner h12_pos.le
  have hrew : (w₁ + w₂) * (a * tripleMoveTerm u J θ x₁ y₁ z₁ + b * tripleMoveTerm u J θ x₂ y₂ z₂) =
      w₁ * tripleMoveTerm u J θ x₁ y₁ z₁ + w₂ * tripleMoveTerm u J θ x₂ y₂ z₂ := by
    unfold a b; field_simp [h12]
  linarith only [houter, hmul, hrew]

private lemma project_to_simplex {S_min p_hi p₀ p₁ p₂ : ℝ}
    (hsum : S_min ≤ p₀ + p₁ + p₂)
    (h0 : p₀ ≤ p_hi) (h1 : p₁ ≤ p_hi) (h2 : p₂ ≤ p_hi) :
    ∃ q₀ q₁ q₂ : ℝ,
      q₀ ≤ p₀ ∧ q₁ ≤ p₁ ∧ q₂ ≤ p₂ ∧
      S_min - 2 * p_hi ≤ q₀ ∧ S_min - 2 * p_hi ≤ q₁ ∧ S_min - 2 * p_hi ≤ q₂ ∧
      q₀ + q₁ + q₂ = S_min := by
  let p_lo := S_min - 2 * p_hi
  have hp0 : p_lo ≤ p₀ := by unfold p_lo; linarith
  have hp1 : p_lo ≤ p₁ := by unfold p_lo; linarith
  have hp2 : p_lo ≤ p₂ := by unfold p_lo; linarith
  let E := p₀ + p₁ + p₂ - S_min
  have hE : 0 ≤ E := by unfold E; linarith
  let d₀ := min E (p₀ - p_lo)
  let d₁ := min (E - d₀) (p₁ - p_lo)
  let d₂ := E - d₀ - d₁
  refine ⟨p₀ - d₀, p₁ - d₁, p₂ - d₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ d₀ := le_min hE (sub_nonneg.mpr hp0)
    linarith
  · have hd0 : d₀ ≤ E := min_le_left _ _
    have : 0 ≤ d₁ := le_min (sub_nonneg.mpr hd0) (sub_nonneg.mpr hp1)
    linarith
  · have hd1 : d₁ ≤ E - d₀ := min_le_left _ _
    have : 0 ≤ d₂ := by unfold d₂; linarith
    linarith
  · have : d₀ ≤ p₀ - p_lo := min_le_right _ _
    unfold p_lo at this; linarith
  · have : d₁ ≤ p₁ - p_lo := min_le_right _ _
    unfold p_lo at this; linarith
  · rcases le_total E (p₀ - p_lo) with hA | hA
    · have hd0 : d₀ = E := min_eq_left hA
      have hd1 : d₁ = 0 := by
        unfold d₁; rw [hd0, sub_self]; exact min_eq_left (sub_nonneg.mpr hp1)
      have hd2 : d₂ = 0 := by unfold d₂; rw [hd0, hd1]; ring
      rw [hd2, sub_zero]; exact hp2
    · have hd0 : d₀ = p₀ - p_lo := min_eq_right hA
      rcases le_total (E - d₀) (p₁ - p_lo) with hB | hB
      · have hd1 : d₁ = E - d₀ := min_eq_left hB
        have hd2 : d₂ = 0 := by unfold d₂; rw [hd1]; ring
        rw [hd2, sub_zero]; exact hp2
      · have hd1 : d₁ = p₁ - p_lo := min_eq_right hB
        unfold d₂
        rw [hd0, hd1]
        unfold E p_lo
        linarith
  · unfold d₂ E; ring

/-- **Single-Vertex Simplex Maximum Theorem**:
For `0 < S_min - 2 * p_hi` and `S_min ≤ 3 * p_hi`, every triple `(p₀, p₁, p₂)` satisfying
`S_min ≤ p₀ + p₁ + p₂` and `p₀, p₁, p₂ ≤ p_hi` has `tripleMoveSum u J θ p₀ p₁ p₂` bounded
above by its value at the single vertex `(p_hi, p_hi, S_min - 2 * p_hi)`. -/
theorem tripleMoveSum_le_vertex {u J θ S_min p_hi p₀ p₁ p₂ : ℝ}
    (hJ : 0 < J) (ht : 0 ≤ θ) (ht' : θ < 1)
    (hlo : 0 < S_min - 2 * p_hi) (h3 : S_min ≤ 3 * p_hi)
    (hsum : S_min ≤ p₀ + p₁ + p₂)
    (h0 : p₀ ≤ p_hi) (h1 : p₁ ≤ p_hi) (h2 : p₂ ≤ p_hi) :
    tripleMoveSum u J θ p₀ p₁ p₂ ≤
      tripleMoveSum u J θ p_hi p_hi (S_min - 2 * p_hi) := by
  let p_lo := S_min - 2 * p_hi
  have hplo_pos : 0 < p_lo := hlo
  have hphi_pos : 0 < p_hi := by
    have : p_lo ≤ p_hi := by unfold p_lo; linarith
    exact hplo_pos.trans_le this
  obtain ⟨q₀, q₁, q₂, hqp0, hqp1, hqp2, hq0_lo, hq1_lo, hq2_lo, hq_sum⟩ :=
    project_to_simplex hsum h0 h1 h2
  have hq0_pos : 0 < q₀ := hplo_pos.trans_le hq0_lo
  have hq1_pos : 0 < q₁ := hplo_pos.trans_le hq1_lo
  have hq2_pos : 0 < q₂ := hplo_pos.trans_le hq2_lo
  have hq0_hi : q₀ ≤ p_hi := hqp0.trans h0
  have hq1_hi : q₁ ≤ p_hi := hqp1.trans h1
  have hq2_hi : q₂ ≤ p_hi := hqp2.trans h2
  have hmono : tripleMoveSum u J θ p₀ p₁ p₂ ≤ tripleMoveSum u J θ q₀ q₁ q₂ := by
    unfold tripleMoveSum
    exact add_le_add
      (add_le_add
        (tripleMoveTerm_anti hJ ht ht' hq0_pos hqp0 hq1_pos hqp1 hq2_pos hqp2)
        (tripleMoveTerm_anti hJ ht ht' hq1_pos hqp1 hq2_pos hqp2 hq0_pos hqp0))
      (tripleMoveTerm_anti hJ ht ht' hq2_pos hqp2 hq0_pos hqp0 hq1_pos hqp1)
  refine hmono.trans ?_
  rcases h3.eq_or_lt with heq3 | hlt3
  · have hpl_eq : p_lo = p_hi := by unfold p_lo; linarith
    have hq0_eq : q₀ = p_hi := le_antisymm hq0_hi (by rw [← hpl_eq]; exact hq0_lo)
    have hq1_eq : q₁ = p_hi := le_antisymm hq1_hi (by rw [← hpl_eq]; exact hq1_lo)
    have hq2_eq : q₂ = p_hi := le_antisymm hq2_hi (by rw [← hpl_eq]; exact hq2_lo)
    change _ ≤ tripleMoveSum u J θ p_hi p_hi p_lo
    rw [hq0_eq, hq1_eq, hq2_eq, hpl_eq]
  · have hgap : 0 < p_hi - p_lo := by unfold p_lo; linarith
    let w₀ := (p_hi - q₀) / (p_hi - p_lo)
    let w₁ := (p_hi - q₁) / (p_hi - p_lo)
    let w₂ := (p_hi - q₂) / (p_hi - p_lo)
    have hw₀ : 0 ≤ w₀ := div_nonneg (sub_nonneg.mpr hq0_hi) hgap.le
    have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr hq1_hi) hgap.le
    have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr hq2_hi) hgap.le
    have hw_sum : w₀ + w₁ + w₂ = 1 := by
      unfold w₀ w₁ w₂ p_lo
      rw [← add_div, ← add_div, div_eq_one_iff_eq (by linarith)]
      linarith
    have hb0 : w₀ * p_lo + w₁ * p_hi + w₂ * p_hi = q₀ := by
      have : w₁ + w₂ = 1 - w₀ := by linarith
      calc w₀ * p_lo + w₁ * p_hi + w₂ * p_hi
          = p_hi - w₀ * (p_hi - p_lo) := by linarith [congrArg (· * p_hi) this]
        _ = q₀ := by unfold w₀; rw [div_mul_cancel₀ _ hgap.ne']; ring
    have hb1 : w₀ * p_hi + w₁ * p_lo + w₂ * p_hi = q₁ := by
      have : w₀ + w₂ = 1 - w₁ := by linarith
      calc w₀ * p_hi + w₁ * p_lo + w₂ * p_hi
          = p_hi - w₁ * (p_hi - p_lo) := by linarith [congrArg (· * p_hi) this]
        _ = q₁ := by unfold w₁; rw [div_mul_cancel₀ _ hgap.ne']; ring
    have hb2 : w₀ * p_hi + w₁ * p_hi + w₂ * p_lo = q₂ := by
      have : w₀ + w₁ = 1 - w₂ := by linarith
      calc w₀ * p_hi + w₁ * p_hi + w₂ * p_lo
          = p_hi - w₂ * (p_hi - p_lo) := by linarith [congrArg (· * p_hi) this]
        _ = q₂ := by unfold w₂; rw [div_mul_cancel₀ _ hgap.ne']; ring
    have hc0 := three_point_convex_term (u := u) hJ ht ht'
      hplo_pos hphi_pos hphi_pos hphi_pos hplo_pos hphi_pos hphi_pos hphi_pos hplo_pos
      hw₀ hw₁ hw₂ hw_sum
    have hc1 := three_point_convex_term (u := u) hJ ht ht'
      hphi_pos hphi_pos hplo_pos hplo_pos hphi_pos hphi_pos hphi_pos hplo_pos hphi_pos
      hw₀ hw₁ hw₂ hw_sum
    have hc2 := three_point_convex_term (u := u) hJ ht ht'
      hphi_pos hplo_pos hphi_pos hphi_pos hphi_pos hplo_pos hplo_pos hphi_pos hphi_pos
      hw₀ hw₁ hw₂ hw_sum
    rw [hb0, hb1, hb2] at hc0
    rw [hb1, hb2, hb0] at hc1
    rw [hb2, hb0, hb1] at hc2
    change _ ≤ tripleMoveSum u J θ p_hi p_hi p_lo
    unfold tripleMoveSum
    have htot :
        (w₀ * tripleMoveTerm u J θ p_lo p_hi p_hi + w₁ * tripleMoveTerm u J θ p_hi p_lo p_hi +
          w₂ * tripleMoveTerm u J θ p_hi p_hi p_lo) +
        (w₀ * tripleMoveTerm u J θ p_hi p_hi p_lo + w₁ * tripleMoveTerm u J θ p_lo p_hi p_hi +
          w₂ * tripleMoveTerm u J θ p_hi p_lo p_hi) +
        (w₀ * tripleMoveTerm u J θ p_hi p_lo p_hi + w₁ * tripleMoveTerm u J θ p_hi p_hi p_lo +
          w₂ * tripleMoveTerm u J θ p_lo p_hi p_hi) =
        (w₀ + w₁ + w₂) * (tripleMoveTerm u J θ p_hi p_hi p_lo +
          tripleMoveTerm u J θ p_hi p_lo p_hi + tripleMoveTerm u J θ p_lo p_hi p_hi) := by ring
    rw [hw_sum, one_mul] at htot
    linarith only [hc0, hc1, hc2, htot]

end TruthMines.Results.ThreeColorDiagonalRamsey
