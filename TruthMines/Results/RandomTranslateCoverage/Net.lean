module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# A finite mesh inside the closed unit disc
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset

private noncomputable def cell (d x : ℝ) : ℕ := ⌊(x + 1) * 2 / d⌋₊

private lemma cell_bound {d x : ℝ} (hd : 0 < d) (hx : |x| ≤ 1) :
    cell d x ∈ range (⌊4 / d⌋₊ + 1) := by
  apply mem_range.mpr
  apply Nat.lt_succ_iff.mpr
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ hd.le
  linarith [(abs_le.mp hx).2]

private lemma cell_close {d x y : ℝ} (hd : 0 < d) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (he : cell d x = cell d y) : |x - y| ≤ d / 2 := by
  have hb (u : ℝ) (hu : |u| ≤ 1) :
      cell d u * d ≤ (u + 1) * 2 ∧ (u + 1) * 2 < (cell d u + 1 : ℝ) * d := by
    have hl : 0 ≤ u + 1 := by linarith [(abs_le.mp hu).1]
    exact ⟨(le_div_iff₀ hd).mp (Nat.floor_le (by positivity)),
      (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)⟩
  have h := hb x hx
  rw [he] at h
  rw [abs_le]
  constructor <;> linarith [hb y hy]

/-- Choose one point of the disc for each occupied square, so the net
itself remains inside the disc. -/
theorem disc_net {d : ℝ} (hd : 0 < d) :
    ∃ net : Finset ℂ, (net.card : ℝ) ≤ (4 / d + 1) ^ 2 ∧
      (∀ w ∈ net, ‖w‖ ≤ 1) ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ w ∈ net, ‖w‖ ≤ 1 ∧ ‖z - w‖ ≤ d := by
  classical
  let D := {z : ℂ // ‖z‖ ≤ 1}
  let _ : Nonempty D := ⟨⟨0, by simp⟩⟩
  let code (z : D) := (cell d z.val.re, cell d z.val.im)
  let get := Function.invFun code
  let S := range (⌊4 / d⌋₊ + 1)
  let net := (S ×ˢ S).image fun p => (get p).val
  have hnet (w : ℂ) (hw : w ∈ net) : ‖w‖ ≤ 1 := by
    obtain ⟨p, _, rfl⟩ := mem_image.mp hw
    exact (get p).prop
  refine ⟨net, ?_, hnet, ?_⟩
  · apply le_trans (Nat.cast_le.mpr card_image_le)
    rw [card_product, ← sq, Nat.cast_pow]
    unfold S
    rw [card_range, Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.floor_le (by positivity)) _) _
  · intro z hz
    let u : D := ⟨z, hz⟩
    let v := get (code u)
    have hre (x : D) := (Complex.abs_re_le_norm x.val).trans x.prop
    have him (x : D) := (Complex.abs_im_le_norm x.val).trans x.prop
    have he : code v = code u := Function.invFun_eq ⟨u, rfl⟩
    refine ⟨v.val, mem_image.mpr ⟨code u, mem_product.mpr ⟨cell_bound hd (hre u),
      cell_bound hd (him u)⟩, rfl⟩, v.prop, ?_⟩
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.sub_re, Complex.sub_im]
    exact (add_le_add (cell_close hd (hre u) (hre v) (congrArg Prod.fst he.symm))
      (cell_close hd (him u) (him v) (congrArg Prod.snd he.symm))).trans_eq (add_halves d)

end TruthMines.Results.RandomTranslateCoverage
