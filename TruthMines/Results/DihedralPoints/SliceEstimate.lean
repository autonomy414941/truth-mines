module

public import TruthMines.Results.DihedralPoints.PointBijection

/-!
# Uniform asymptotic on each canonical label
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana Finset Real
open scoped Classical

noncomputable section

namespace DihedralPoints

variable {k : ℕ} {B X : ℝ} {f : Form}

lemma signed_axis {α : O f} (h : Signed f k B α) (he : ¬ Regular α) : α ∈ box f f.a := by
  obtain ⟨x,y,z,hp,_,rfl⟩ := h
  have hc := hp.prim
  apply in_box
  rw [pack_norm]
  have hh : f.a * x.natAbs^2 + f.b * y.natAbs^2 = 1 := by
    rw [regular_pack] at he
    by_cases hx : 0 < x.natAbs
    · have hy : y.natAbs = 0 := by omega
      rw [hy,zero_pow (by decide),mul_zero] at hc ⊢
      simpa using hc
    · have hx' : x.natAbs = 0 := by omega
      rw [hx',zero_pow (by decide),mul_zero] at hc ⊢
      simpa using hc
  rw [hh,mul_one]

lemma axis_difference (hk : 0 < k) (hf : Reduced k f) (B : ℝ) :
    |(#(slice k B f) : ℝ) * 4 - #(signed f k B)| ≤ (2 * (f.a : ℝ)+1)^2 := by
  have he : signed f k B ⊆ (signed f k B).filter Regular ∪ box f f.a := by
    intro v hv
    by_cases hr : Regular v
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,hr⟩)
    exact mem_union_right _ (signed_axis ((mem_signed f).mp hv) hr)
  have hc := (card_le_card he).trans (card_union_le _ _)
  have hl := hc.trans (Nat.add_le_add_left (card_box ..) _)
  have hu := card_le_card (filter_subset Regular (signed f k B))
  rw [← slice_four hk hf] at hu hl
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hu)),sub_le_iff_le_add']
  exact_mod_cast hl

def coefficient (k : ℕ) (f : Form) :=
  if Reduced k f then signedMass k f / 4 else 0

def factorCost := (9 + 9 * cost) / 4

lemma factorCost_pos : 0 < factorCost := by
  have := cost_pos
  unfold factorCost
  positivity

lemma coefficient_nonneg (k : ℕ) (f : Form) : 0 ≤ coefficient k f := by
  rw [coefficient]
  split
  · exact div_nonneg (signedMass_nonneg ..) (by norm_num)
  exact le_rfl

lemma axes_bound (k : ℕ) (f : Form) (hX : 1 ≤ X) :
    (2 * (f.a : ℝ)+1)^2 ≤ 9 * (base f : ℝ)^degree k * X^(3/2 : ℝ) := by
  have h₁ : (1 : ℝ) ≤ base f := by exact_mod_cast base_pos f
  have h₂ : (f.a : ℝ) ≤ base f := by
    exact_mod_cast (Nat.le_of_dvd f.weight_pos f.weight_dvd.1).trans
      (show f.weight ≤ base f from Nat.le_mul_of_pos_left _ (by decide))
  have hd : 2 ≤ degree k := by unfold degree; omega
  have ht := Real.one_le_rpow hX (by norm_num : (0 : ℝ) ≤ 3/2)
  calc
    _ ≤ (3 * (base f : ℝ))^2 := by gcongr; linarith
    _ = 9 * (base f : ℝ)^2 * 1 := by ring
    _ ≤ _ := by gcongr

theorem slice_estimate (hk : 0 < k) (f : Form) (hX : 1 ≤ X) :
    |(#(slice k (X^(2*k)) f) : ℝ) - coefficient k f * X^2| ≤
      factorCost * (base f : ℝ)^degree k * X^(3/2 : ℝ) := by
  rw [coefficient]
  split
  next hf =>
    have hh := abs_sub_le ((#(slice k (X^(2*k)) f) : ℝ) * 4)
      (#(signed f k (X^(2*k))) : ℝ) (signedMass k f * X^2)
    have hh' := hh.trans (add_le_add
      ((axis_difference hk hf _).trans (axes_bound k f hX)) (signed_error f hk hX))
    rw [show (#(slice k (X^(2*k)) f) : ℝ) - signedMass k f / 4 * X^2 =
        ((#(slice k (X^(2*k)) f) : ℝ) * 4 - signedMass k f * X^2) / 4 by ring,
      abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    refine (div_le_div_of_nonneg_right hh' (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
    rw [factorCost]
    ring
  next hf =>
    have := factorCost_pos
    have hx := lt_of_lt_of_le zero_lt_one hX
    rw [slice_empty hf,card_empty,Nat.cast_zero,zero_mul,sub_zero,abs_zero]
    positivity

end DihedralPoints
