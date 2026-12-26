module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination

/-!
# Variation of translated sums on the integers

One step subtracts a multiple of a translate. Its effect on total mass is
exact, and its effect on variation is bounded on both sides. We keep a
one-sided input and a two-sided kernel throughout.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TruthMines.Results.KorenblumKernelInequalities


def mass {ι : Type} (u : ι → ℝ) : ℝ := ∑' j, u j

def variation {ι : Type} (u : ι → ℝ) : ℝ := ∑' j, |u j|

def mix (u : ℤ → ℝ) (x : ℕ → ℝ) (j : ℤ) : ℝ := ∑' k, x k * u (j - k)

def diff (r : ℤ) (a : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ := u j - a * u (j + r)

def spike (j : ℤ) : ℝ := if j = 0 then 1 else 0

variable {u : ℤ → ℝ} {x : ℕ → ℝ}

lemma summable_shift (hu : Summable u) (r : ℤ) : Summable (fun j => u (j + r)) :=
  (Equiv.addRight r).summable_iff.mpr hu

lemma summable_diff (hu : Summable u) (r : ℤ) (a : ℝ) : Summable (diff r a u) :=
  hu.sub ((summable_shift hu r).mul_left a)

lemma mass_diff (hu : Summable u) (r : ℤ) (a : ℝ) :
    mass (diff r a u) = (1 - a) * mass u := by
  unfold mass diff
  rw [hu.tsum_sub ((summable_shift hu r).mul_left a), tsum_mul_left,
    show ∑' j, u (j + r) = ∑' j, u j from (Equiv.addRight r).tsum_eq u]
  ring

lemma variation_diff (hu : Summable u) (r : ℤ) (a : ℝ) :
    (1 - |a|) * variation u ≤ variation (diff r a u) ∧
    variation (diff r a u) ≤ (1 + |a|) * variation u := by
  have ht := (summable_shift hu r).abs.mul_left |a|
  have he : ∑' j, |a| * |u (j + r)| = |a| * variation u := by
    rw [tsum_mul_left]
    exact congrArg (|a| * ·) ((Equiv.addRight r).tsum_eq (fun j => |u j|))
  have hd := (summable_diff hu r a).abs
  constructor
  · have h := (hu.abs.sub ht).tsum_le_tsum (fun j => by
      change |u j| - |a| * |u (j + r)| ≤ |u j - a * u (j + r)|
      rw [← abs_mul]
      exact abs_sub_abs_le_abs_sub _ _) hd
    rw [hu.abs.tsum_sub ht, he] at h
    rwa [sub_mul, one_mul]
  · have h := hd.tsum_le_tsum (fun j => by
      change |u j - a * u (j + r)| ≤ |u j| + |a| * |u (j + r)|
      rw [← abs_mul]
      exact abs_sub _ _) (hu.abs.add ht)
    rw [hu.abs.tsum_add ht, he] at h
    rwa [add_mul, one_mul]

lemma summable_grid (hu : Summable u) (hx : Summable x) :
    Summable (fun p : ℤ × ℕ => x p.2 * u (p.1 - p.2)) := by
  have hinj : Function.Injective (fun p : ℤ × ℕ => (p.2, p.1 - (p.2 : ℤ))) := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,h⟩ := h
    simp_all
  have hnx : Summable (fun i => ‖x i‖) := by simpa only [Real.norm_eq_abs] using hx.abs
  have hnu : Summable (fun i => ‖u i‖) := by simpa only [Real.norm_eq_abs] using hu.abs
  exact (hnx.mul_norm hnu).of_norm.comp_injective hinj

lemma summable_mix (hu : Summable u) (hx : Summable x) : Summable (mix u x) :=
  (summable_grid hu hx).prod

lemma mass_mix (hu : Summable u) (hx : Summable x) : mass (mix u x) = mass u * mass x := by
  unfold mass mix
  rw [← Summable.tsum_comm (f := fun (j : ℤ) (k : ℕ) => x k * u (j - k))
    (summable_grid hu hx)]
  simp_rw [tsum_mul_left, sub_eq_add_neg,
    show ∀ k : ℕ, ∑' j, u (j + -(k : ℤ)) = ∑' j, u j from
      fun k => (Equiv.addRight (-(k : ℤ))).tsum_eq u, tsum_mul_right, mul_comm]

lemma mix_diff (hu : Summable u) (hx : Summable x) (r : ℤ) (a : ℝ) :
    mix (diff r a u) x = diff r a (mix u x) := by
  funext j
  unfold mix diff
  simp_rw [show ∀ k : ℕ, j - (k : ℤ) + r = j + r - k from fun k => by omega,
    mul_sub, show ∀ k : ℕ, x k * (a * u (j + r - k)) = a * (x k * u (j + r - k))
      from fun k => by ring]
  rw [((summable_grid hu hx).prod_factor j).tsum_sub
    (((summable_grid hu hx).prod_factor (j + r)).mul_left a), tsum_mul_left]

lemma summable_spike : Summable spike :=
  summable_of_ne_finset_zero (s := {0}) (by simp [spike])

lemma mass_spike : mass spike = 1 := by
  simp [mass, spike]

lemma variation_mix_spike (hx : Summable x) : variation (mix spike x) = variation x := by
  have h (n : ℕ) : mix spike x n = x n := by
    unfold mix
    rw [tsum_eq_single n]
    · simp [spike]
    · intro k hk
      simp [spike, sub_eq_zero, Ne.symm hk]
  have hn (n : ℕ) : mix spike x (-(↑n + 1)) = 0 := by
    unfold mix
    rw [← tsum_zero (β := ℕ) (α := ℝ)]
    apply tsum_congr
    intro k
    have hh : -(↑n + 1 : ℤ) - k ≠ 0 := by omega
    simp only [spike, ite_eq_right hh, mul_zero]
  have hs := (summable_mix summable_spike hx).abs
  unfold variation
  rw [tsum_of_nat_of_neg_add_one (f := fun j => |mix spike x j|)
    (hs.comp_injective Nat.cast_injective) (by simp only [hn, abs_zero]; exact summable_zero)]
  simp only [h, hn, abs_zero, tsum_zero, add_zero]

lemma mass_scale (u : ℤ → ℝ) (a : ℝ) :
    mass (fun j => a * u j) = a * mass u := tsum_mul_left

lemma variation_mix_scale (u : ℤ → ℝ) (x : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    variation (mix (fun j => a * u j) x) = a * variation (mix u x) := by
  have he (j : ℤ) : mix (fun j => a * u j) x j = a * mix u x j := by
    unfold mix
    simp_rw [mul_left_comm (x _) a, tsum_mul_left]
  unfold variation
  simp_rw [he, abs_mul, abs_of_nonneg ha, tsum_mul_left]

lemma tendsto_variation_mix {f : ℕ → ℤ → ℝ} {g b : ℤ → ℝ} (hx : Summable x)
    (hb : Summable b) (hl : ∀ j, Tendsto (f · j) atTop (𝓝 (g j)))
    (hd : ∀ᶠ n in atTop, ∀ j, ‖f n j‖ ≤ b j) :
    Tendsto (fun n => variation (mix (f n) x)) atTop (𝓝 (variation (mix g x))) := by
  have hs := summable_grid hb hx.abs
  have bd : ∀ᶠ n in atTop, ∀ j : ℤ, ∀ k : ℕ,
      ‖x k * f n (j - k)‖ ≤ |x k| * b (j - k) := by
    filter_upwards [hd] with n h j k
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (f n _)]
    exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)
  apply tendsto_tsum_of_dominated_convergence hs.prod
  · intro j
    exact (tendsto_tsum_of_dominated_convergence (hs.prod_factor j)
      (fun k => (hl (j - k)).const_mul (x k)) (bd.mono fun _ h => h j)).abs
  · filter_upwards [bd] with n h j
    rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
    have hm := Summable.of_nonneg_of_le (fun k => norm_nonneg _) (h j) (hs.prod_factor j)
    exact (norm_tsum_le_tsum_norm hm).trans
      (hm.tsum_le_tsum (h j) (hs.prod_factor j))

end TruthMines.Results.KorenblumKernelInequalities
