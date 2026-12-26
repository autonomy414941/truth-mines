/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Fourier

/-!
# Annihilator of the four-dimensional lattice

Use strict inequalities on the second half of each lattice. This
avoids choosing residue coordinates and handles the boundary.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory Topology Filter

variable {b : Kˣ} {x y : V}

public lemma mem_lattice :
    x ∈ lattice b ↔ (‖x.1.1‖ ≤ ‖b.val‖ ∧ ‖x.1.2‖ ≤ ‖b.val‖) ∧
      ‖x.2.1‖ < ‖b.val‖ ∧ ‖x.2.2‖ < ‖b.val‖ := by
  simp only [lattice,Set.mem_prod,Metric.mem_closedBall,Metric.mem_ball,dist_zero_right]

private lemma bound_sub (u v : K) : ‖u - v‖ ≤ max ‖u‖ ‖v‖ := by
  rw [sub_eq_add_neg]
  simpa only [norm_neg] using IsUltrametricDist.norm_add_le_max u (-v)

public lemma lattice_sub (hx : x ∈ lattice b) (hy : y ∈ lattice b) : x - y ∈ lattice b := by
  rw [mem_lattice] at *
  exact ⟨⟨(bound_sub _ _).trans (max_le hx.1.1 hy.1.1),
    (bound_sub _ _).trans (max_le hx.1.2 hy.1.2)⟩,
    (bound_sub _ _).trans_lt (max_lt hx.2.1 hy.2.1),
    (bound_sub _ _).trans_lt (max_lt hx.2.2 hy.2.2)⟩

public lemma lattice_add (hy : y ∈ lattice b) : x + y ∈ lattice b ↔ x ∈ lattice b :=
  ⟨fun h => by simpa using lattice_sub h hy,
    fun h => by simpa using lattice_sub h (lattice_sub (zero_mem_lattice b) hy)⟩

public lemma pairing_flip (x y : V) : pairing x y = -(pairing y x) := by
  unfold pairing
  ring

public lemma pairing_add (x y z : V) : pairing (x+y) z = pairing x z + pairing y z := by
  simp only [pairing,Prod.fst_add,Prod.snd_add]
  ring

public lemma pairing_right (x y z : V) : pairing x (y+z) = pairing x y + pairing x z := by
  rw [pairing_flip,pairing_add,neg_add,pairing_flip y,pairing_flip z,neg_neg,neg_neg]

public lemma pairing_tiny (D : InducingData) (hx : x ∈ lattice b) (hy : y ∈ lattice b⁻¹) :
    D.ψ (pairing x y) = 1 := by
  rw [mem_lattice] at hx hy
  rw [Units.val_inv_eq_inv_val,norm_inv] at hy
  have h0 := norm_pos_iff.mpr b.ne_zero
  have h₁ {u v : K} (hu : ‖u‖ ≤ ‖b.val‖) (hv : ‖v‖ < ‖b.val‖⁻¹) : ‖u*v‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hv h0).trans_eq (mul_inv_cancel₀ h0.ne'))
  have h₂ {u v : K} (hu : ‖u‖ < ‖b.val‖) (hv : ‖v‖ ≤ ‖b.val‖⁻¹) : ‖u*v‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_right hu (inv_pos.mpr h0)).trans_eq (mul_inv_cancel₀ h0.ne'))
  apply D.level.1
  exact (bound_sub _ _).trans_lt (max_lt
    ((IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h₁ hx.1.1 hy.2.1) (h₁ hx.1.2 hy.2.2)))
    ((IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h₂ hx.2.1 hy.1.1) (h₂ hx.2.2 hy.1.2))))

public lemma pairing_detect (D : InducingData) (hy : y ∉ lattice b⁻¹) :
    ∃ x ∈ lattice b, D.ψ (pairing x y) ≠ 1 := by
  obtain ⟨a,ha,hψ⟩ := D.level.2
  rw [mem_lattice,Units.val_inv_eq_inv_val,norm_inv] at hy
  have hb := norm_pos_iff.mpr b.ne_zero
  have hs {t : K} (ht : ‖b.val‖⁻¹ < ‖t‖) : t ≠ 0 ∧ ‖-(a/t)‖ < ‖b.val‖ := by
    have hp := (inv_pos.mpr hb).trans ht
    rw [norm_neg,norm_div,div_lt_iff₀ hp]
    exact ⟨norm_pos_iff.mp hp,ha.trans_lt
      ((mul_inv_cancel₀ hb.ne').symm.trans_lt (mul_lt_mul_of_pos_left ht hb))⟩
  have hl {t : K} (ht : ‖b.val‖⁻¹ ≤ ‖t‖) : t ≠ 0 ∧ ‖a/t‖ ≤ ‖b.val‖ := by
    have hp := (inv_pos.mpr hb).trans_le ht
    rw [norm_div,div_le_iff₀ hp]
    exact ⟨norm_pos_iff.mp hp,ha.trans
      ((mul_inv_cancel₀ hb.ne').symm.le.trans (mul_le_mul_of_nonneg_left ht hb.le))⟩
  simp only [not_and_or,not_le,not_lt] at hy
  rcases hy with (h|h)|(h|h)
  · obtain ⟨h0,h1⟩ := hs h
    exact ⟨((0,0),(-(a/y.1.1),0)),by simpa [mem_lattice] using h1,
      by simpa [pairing,div_mul_cancel₀ _ h0] using hψ⟩
  · obtain ⟨h0,h1⟩ := hs h
    exact ⟨((0,0),(0,-(a/y.1.2))),by simpa [mem_lattice] using h1,
      by simpa [pairing,div_mul_cancel₀ _ h0] using hψ⟩
  · obtain ⟨h0,h1⟩ := hl h
    exact ⟨((a/y.2.1,0),(0,0)),by simpa [mem_lattice] using h1,
      by simpa [pairing,div_mul_cancel₀ _ h0] using hψ⟩
  · obtain ⟨h0,h1⟩ := hl h
    exact ⟨((0,a/y.2.2),(0,0)),by simpa [mem_lattice] using h1,
      by simpa [pairing,div_mul_cancel₀ _ h0] using hψ⟩

end TruthMines.Results.TripleProductFiberObstruction.Chart
