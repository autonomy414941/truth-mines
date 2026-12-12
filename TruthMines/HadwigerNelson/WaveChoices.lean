import TruthMines.HadwigerNelson.Placement
import Mathlib.Data.ZMod.Basic

/-!
# Resolving the two choices simultaneously

The left and right palettes each contain three colours. A choice is
available if the vertex lies within one unit of the corresponding column
boundary and its incident directions pass the local test. An equal-colour
unit pair would violate this test at the endpoint farther into its tile.
Consequently any available choices can be made independently.
-/

noncomputable section

open Set Real Function
open scoped Classical

namespace TruthMines.HadwigerNelson

/-- Left and right choices measure the horizontal coordinate in opposite
directions. -/
def face (b : Bool) (x : ℝ) : ℝ := if b then -x else x

def depth (w X : ℝ) (b : Bool) : ℝ :=
  if b then w - localCoord w X else localCoord w X

def level (w X Y : ℝ) (b : Bool) : ℝ := phase w X Y + if b then 1 / 4 else 0

def height (w X Y : ℝ) (b : Bool) : ℝ := localCoord (1 / 2) (level w X Y b)

/-- Adding three rows per column for the right choice compensates for
reversal of the column index. This has no effect modulo three. -/
def index (w X Y : ℝ) (b : Bool) : ℤ :=
  ⌊level w X Y b / (1 / 2)⌋ + if b then 3 * ⌊X / w⌋ else 0

def palette (w X Y : ℝ) (b : Bool) : Bool × ZMod 3 := (b, index w X Y b)

def usable (S : Finset ℝ) (w X Y θ : ℝ) (b : Bool) : Prop :=
  depth w X b ≤ 1 ∧ (w - 1 ≤ depth w X b → ∀ φ ∈ S,
    ¬ Risk w (height w X Y b) (depth w X b) (face b (cos (θ + φ))) (sin (θ + φ)))

theorem depth_nonneg {w : ℝ} (hw : 0 < w) (X : ℝ) (b : Bool) : 0 ≤ depth w X b := by
  have h := localCoord_mem hw X
  cases b
  · exact h.1
  · exact sub_nonneg.mpr h.2.le

theorem height_left (w X Y : ℝ) : height w X Y false = localHeight w X Y := by
  simp [height, level, localHeight]

theorem height_right (w X Y : ℝ) :
    height w X Y true = if 1 / 4 ≤ localHeight w X Y then
      localHeight w X Y - 1 / 4 else localHeight w X Y + 1 / 4 := by
  let t := localHeight w X Y
  have h : t ∈ Ico (0 : ℝ) (1 / 2) := localCoord_mem (by norm_num) _
  have he : height w X Y true = localCoord (1 / 2) (t + 1 / 4) := by
    have hp := (localCoord_periodic (by norm_num : (0 : ℝ) < 1 / 2)).int_mul
      ⌊phase w X Y / (1 / 2)⌋ (t + 1 / 4)
    rw [← hp, show t + 1 / 4 + ↑⌊phase w X Y / (1 / 2)⌋ * (1 / 2) =
      phase w X Y + 1 / 4 by unfold t localHeight localCoord; ring]
    rfl
  rw [he]
  change localCoord _ _ = if 1 / 4 ≤ t then t - 1 / 4 else t + 1 / 4
  unfold localCoord
  split
  next ht =>
    have hf : ⌊(t + 1 / 4) / (1 / 2)⌋ = 1 :=
      Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith [h.2])
    rw [hf]
    push_cast
    ring
  next ht =>
    have hf : ⌊(t + 1 / 4) / (1 / 2)⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr (by constructor <;> linarith [h.1])
    rw [hf]
    push_cast
    ring

theorem exists_usable {S : Finset ℝ} {w X Y θ : ℝ} (hw : w ≤ 2) (h : ¬fault S w X Y θ) :
    ∃ b, usable S w X Y θ b := by
  let x := localCoord w X
  let t := localHeight w X Y
  by_cases hx : w - 1 ≤ x
  · by_cases hx' : x ≤ 1
    · by_contra! hnone
      have ha := hnone false
      have hb := hnone true
      unfold usable at ha hb
      rw [height_left] at ha
      rw [height_right] at hb
      simp only [depth, face, Bool.false_eq_true, ite_false, ite_true] at ha hb
      have ha' : ¬ ∀ φ ∈ S, ¬Risk w t x (cos (θ + φ)) (sin (θ + φ)) :=
        fun g => ha ⟨hx', fun _ => g⟩
      have hb' : ¬ ∀ φ ∈ S, ¬Risk w (if 1 / 4 ≤ t then t - 1 / 4 else t + 1 / 4)
          (w - x) (-cos (θ + φ)) (sin (θ + φ)) :=
        fun g => hb ⟨by change w - x ≤ 1; linarith, fun _ => g⟩
      push Not at ha' hb'
      obtain ⟨φ, hφ, hA⟩ := ha'
      obtain ⟨ψ, hψ, hB⟩ := hb'
      apply h
      refine ⟨⟨hx, hx'⟩, ?_⟩
      by_cases ht : 1 / 4 ≤ t
      · rw [ite_eq_left ht] at hB ⊢
        refine ⟨⟨φ, hφ, hA⟩, ψ, hψ, ?_⟩
        rw [sub_add_eq_add_sub, cos_sub_pi, sin_sub_pi]
        change Risk w (3 / 4 - t) (w - x) _ _
        rwa [show 3 / 4 - t = 1 / 2 - (t - 1 / 4) by ring, risk_reflect]
      · rw [ite_eq_right ht] at hB ⊢
        constructor
        · refine ⟨-φ, Finset.mem_image_of_mem _ hφ, ?_⟩
          rw [← neg_add, cos_neg, sin_neg, risk_reflect]
          exact hA
        · refine ⟨-ψ, Finset.mem_image_of_mem _ hψ, ?_⟩
          rw [sub_add_eq_add_sub, cos_sub_pi, sin_sub_pi, ← neg_add, cos_neg, sin_neg, neg_neg]
          change Risk w (3 / 4 - (1 / 2 - t)) (w - x) _ _
          rwa [show 3 / 4 - (1 / 2 - t) = t + 1 / 4 by ring]
    · exact ⟨true, by
        change w - x ≤ 1 ∧ (w - 1 ≤ w - x → _)
        exact ⟨by linarith, by intro h'; linarith⟩⟩
  · exact ⟨false, by
      change x ≤ 1 ∧ (w - 1 ≤ x → _)
      exact ⟨by linarith, by intro h'; linarith⟩⟩

private theorem collision {w t t' x x' dx dy : ℝ} (k n : ℤ)
    (hw : 9 / 5 ≤ w) (hw' : w ≤ 37 / 20) (hx : x ≤ 1) (hx' : 0 ≤ x') (hxx' : x' ≤ x)
    (ht : t ∈ Ico (0 : ℝ) (1 / 2)) (ht' : t' ∈ Ico (0 : ℝ) (1 / 2))
    (hd : dx ^ 2 + dy ^ 2 = 1) (hdx : dx = k * w + x' - x)
    (hdy : dy = k * (3 / 4) + n * (3 / 2) + t' - t) :
    w - 1 ≤ x ∧ Risk w t x dx dy := by
  have hk : k = 0 ∨ k = 1 := by
    have hu : -1 ≤ dx ∧ dx ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg dy]
    have h₀ : 0 ≤ k := by
      by_contra! h
      have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [hu.1]
    have h₁ : k ≤ 1 := by
      by_contra! h
      have h' : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      nlinarith [hu.2]
    omega
  rcases hk with rfl | rfl
  · simp only [Int.cast_zero, zero_mul, zero_add] at hdx hdy
    have hn : n = 0 := by
      have hu : -1 ≤ dy ∧ dy ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg dx]
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        linarith [hu.1, ht.1, ht'.2]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        linarith [hu.2, ht.2, ht'.1]
    subst n
    simp only [Int.cast_zero, zero_mul, zero_add] at hdy
    have hd' : dx ≤ -(17 / 20) := by
      have h₁ : dy ≤ 1 / 2 := by linarith [ht'.2, ht.1]
      have h₂ : -(1 / 2) ≤ dy := by linarith [ht.2, ht'.1]
      nlinarith
    exact ⟨by linarith, Or.inl ⟨by linarith, by linarith, by linarith [ht'.1],
      by linarith [ht'.2]⟩⟩
  · simp only [Int.cast_one, one_mul] at hdx hdy
    refine ⟨by nlinarith [sq_nonneg dy], Or.inr ⟨by linarith, ?_⟩⟩
    rcases le_or_gt 0 n with h | h
    · have h' : (0 : ℝ) ≤ n := by exact_mod_cast h
      left; linarith [ht'.1]
    · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      right; linarith [ht'.2]

private theorem disallow_equal {S : Finset ℝ} {w X Y X' Y' θ φ : ℝ} {b : Bool}
    (hw : 9 / 5 ≤ w) (hw' : w ≤ 37 / 20)
    (hu : usable S w X Y θ b) (hd : depth w X' b ≤ depth w X b)
    (hφ : φ ∈ S) (hx : X' - X = cos (θ + φ)) (hy : Y' - Y = sin (θ + φ)) :
    (index w X Y b : ZMod 3) ≠ (index w X' Y' b : ZMod 3) := by
  intro he
  obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mp he
  let k := if b then ⌊X / w⌋ - ⌊X' / w⌋ else ⌊X' / w⌋ - ⌊X / w⌋
  have hdxy : face b (cos (θ + φ)) ^ 2 + sin (θ + φ) ^ 2 = 1 := by
    cases b <;> simp [face, cos_sq_add_sin_sq]
  have hdx : face b (cos (θ + φ)) = k * w + depth w X' b - depth w X b := by
    rw [← hx]
    cases b <;> simp only [k, face, depth, Bool.false_eq_true, ite_false, ite_true,
      Int.cast_sub, localCoord] <;> ring
  have hdy : sin (θ + φ) = k * (3 / 4) + n * (3 / 2) + height w X' Y' b - height w X Y b := by
    have hn' := congrArg (Int.cast (R := ℝ)) hn
    rw [← hy]
    cases b <;> simp only [k, height, index, level, phase, localCoord, Bool.false_eq_true,
      ite_false, ite_true] at hn' ⊢ <;> push_cast at hn' ⊢ <;> linarith
  obtain ⟨hh, hr⟩ := collision k n hw hw' hu.1 (depth_nonneg (by linarith) X' b) hd
    (localCoord_mem (by norm_num) _) (localCoord_mem (by norm_num) _) hdxy hdx hdy
  exact hu.2 hh φ hφ hr

/-- The palette labels of two available choices at unit distance differ. -/
theorem choices_differ {S S' : Finset ℝ} {w X Y X' Y' θ φ ψ : ℝ} {b b' : Bool}
    (hw : 9 / 5 ≤ w) (hw' : w ≤ 37 / 20)
    (hu : usable S w X Y θ b) (hu' : usable S' w X' Y' θ b')
    (hφ : φ ∈ S) (hx : X' - X = cos (θ + φ)) (hy : Y' - Y = sin (θ + φ))
    (hψ : ψ ∈ S') (hx' : X - X' = cos (θ + ψ)) (hy' : Y - Y' = sin (θ + ψ)) :
    palette w X Y b ≠ palette w X' Y' b' := by
  intro h
  have he : b = b' := congrArg Prod.fst h
  subst b'
  have he' : (index w X Y b : ZMod 3) = (index w X' Y' b : ZMod 3) := congrArg Prod.snd h
  rcases le_total (depth w X' b) (depth w X b) with hd | hd
  · exact disallow_equal hw hw' hu hd hφ hx hy he'
  · exact disallow_equal hw hw' hu' hd hψ hx' hy' he'.symm

def encode : Bool × ZMod 3 ≃ Fin 6 :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, ZMod.card])

end TruthMines.HadwigerNelson
