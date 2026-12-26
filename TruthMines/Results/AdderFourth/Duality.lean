module

public import TruthMines.Results.AdderFourth.LogConvex
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Duality, second-derivative comparison, and imaginary-multiplier kernels

Provides the shared 1-coordinate tools for `AdderFourth`:
1. `Kernel.bounded_of_dual`: reduces `κ.Bounded a C` (`ℓᵃ → ℓ²`) to the dual
   inequality `‖Wᵀ w‖_q ≤ C ‖w‖₂` where `1 / a + 1 / q = 1`.
2. `le_of_second_deriv_le`: if `F 0 = G 0`, `F' 0 = G' 0`, and `F'' ≤ G''` on `ℝ`,
   then `F ≤ G` on `ℝ`.
3. `imagKernel`: constructs a `Kernel h (2 * s) (2 * s)` from any nonnegative
   weights `p : Fin s → ℝ` and imaginary radii `r : Fin s → ℝ`, with `refl` and
   `cross` proved uniformly for all `h` and `s`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderFourth

open Finset Function Real
open scoped Classical

open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder

namespace Kernel

variable {h m r : ℕ} (κ : Kernel h m r)

/-- Dual `ℓ² → ℓ^q` criterion for `κ.Bounded a C`, where `1 / a + 1 / q = 1`. -/
theorem bounded_of_dual {a q C : ℝ} (ha : 1 < a) (hq : 1 < q)
    (hconj : a⁻¹ + q⁻¹ = 1) (hC : 0 ≤ C)
    (hdual : ∀ w : Fin m → ℝ,
      (∑ i : Count (h + 1), |∑ c : Fin m, κ.W c i * w c| ^ q) ≤
        C ^ q * (∑ c : Fin m, w c ^ 2) ^ (q / 2)) :
    κ.Bounded a C := by
  intro v
  have ha0 : 0 < a := by linarith
  have hq0 : 0 < q := by linarith
  let w : Fin m → ℝ := fun c ↦ ∑ i : Count (h + 1), κ.W c i * v i
  have hE : (∑ c : Fin m, w c ^ 2) = ∑ i : Count (h + 1), v i * (∑ c : Fin m, κ.W c i * w c) := by
    simp_rw [sq, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ ↦ by dsimp only [w]; ring
  rcases (sum_nonneg (s := univ) (f := fun c : Fin m ↦ w c ^ 2) fun _ _ ↦ sq_nonneg _).eq_or_lt with h0 | hpos
  · change ∑ c : Fin m, w c ^ 2 ≤ C ^ 2 * lp a (fun i ↦ |v i|) ^ 2
    rw [← h0]
    positivity
  · have hhold :
        (∑ i : Count (h + 1), |v i| * |∑ c : Fin m, κ.W c i * w c|) ≤
          (∑ i : Count (h + 1), |v i| ^ a) ^ a⁻¹ *
            (∑ i : Count (h + 1), |∑ c : Fin m, κ.W c i * w c| ^ q) ^ q⁻¹ := by
      simpa only [abs_abs, one_div] using
        Real.inner_le_Lp_mul_Lq univ (fun i ↦ |v i|) (fun i ↦ |∑ c : Fin m, κ.W c i * w c|)
          (Real.holderConjugate_iff.mpr ⟨ha, hconj⟩)
    have hE_le : (∑ c : Fin m, w c ^ 2) ≤
        ∑ i : Count (h + 1), |v i| * |∑ c : Fin m, κ.W c i * w c| := by
      rw [hE]
      refine sum_le_sum fun i _ ↦ ?_
      rw [← abs_mul]
      exact le_abs_self _
    have hq_bound :
        (∑ i : Count (h + 1), |∑ c : Fin m, κ.W c i * w c| ^ q) ^ q⁻¹ ≤
          C * (∑ c : Fin m, w c ^ 2) ^ (1 / 2 : ℝ) := by
      have h1 := rpow_le_rpow
        (sum_nonneg fun i _ ↦ rpow_nonneg (abs_nonneg _) _) (hdual w) (inv_nonneg.mpr hq0.le)
      refine h1.trans_eq ?_
      rw [mul_rpow (rpow_nonneg hC _) (rpow_nonneg hpos.le _),
        rpow_rpow_inv hC hq0.ne', ← rpow_mul hpos.le]
      congr 1
      field_simp [hq0.ne']
    have hcomb : (∑ c : Fin m, w c ^ 2) ≤
        lp a (fun i ↦ |v i|) * (C * (∑ c : Fin m, w c ^ 2) ^ (1 / 2 : ℝ)) := by
      refine (hE_le.trans hhold).trans ?_
      exact mul_le_mul_of_nonneg_left hq_bound
        (rpow_nonneg (sum_nonneg fun i _ ↦ rpow_nonneg (abs_nonneg _) _) _)
    have hsqrt_pos : 0 < (∑ c : Fin m, w c ^ 2) ^ (1 / 2 : ℝ) := rpow_pos_of_pos hpos _
    have hsq : (∑ c : Fin m, w c ^ 2) ^ (1 / 2 : ℝ) * (∑ c : Fin m, w c ^ 2) ^ (1 / 2 : ℝ) =
        ∑ c : Fin m, w c ^ 2 := by
      rw [← rpow_add hpos]
      norm_num
    have hlin : (∑ c : Fin m, w c ^ 2) ^ (1 / 2 : ℝ) ≤ C * lp a (fun i ↦ |v i|) := by
      apply le_of_mul_le_mul_right _ hsqrt_pos
      rw [hsq]
      linarith only [hcomb]
    have hsq_le := mul_self_le_mul_self hsqrt_pos.le hlin
    rw [hsq] at hsq_le
    exact hsq_le.trans_eq (by ring)

end Kernel

/-- Second-derivative comparison on `ℝ`: if `F 0 = G 0`, `F' 0 = G' 0`, and
`F'' t ≤ G'' t` everywhere, then `F t ≤ G t` for all `t : ℝ`. -/
theorem le_of_second_deriv_le {F G F' G' F'' G'' : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (F' t) t) (hG : ∀ t, HasDerivAt G (G' t) t)
    (hF' : ∀ t, HasDerivAt F' (F'' t) t) (hG' : ∀ t, HasDerivAt G' (G'' t) t)
    (h0 : F 0 = G 0) (h0' : F' 0 = G' 0) (h2 : ∀ t, F'' t ≤ G'' t) :
    ∀ t, F t ≤ G t := by
  let D (t : ℝ) := G t - F t
  let D' (t : ℝ) := G' t - F' t
  let D'' (t : ℝ) := G'' t - F'' t
  have hD : ∀ t, HasDerivAt D (D' t) t := fun t ↦ (hG t).sub (hF t)
  have hD' : ∀ t, HasDerivAt D' (D'' t) t := fun t ↦ (hG' t).sub (hF' t)
  have hD'_mono : Monotone D' :=
    monotone_of_deriv_nonneg (fun t ↦ (hD' t).differentiableAt)
      (fun t ↦ by rw [(hD' t).deriv]; exact sub_nonneg.mpr (h2 t))
  have hD0 : D 0 = 0 := sub_eq_zero.mpr h0.symm
  have hD'0 : D' 0 = 0 := sub_eq_zero.mpr h0'.symm
  intro t
  rw [← sub_nonneg]
  change 0 ≤ D t
  rcases le_total 0 t with ht | ht
  · have hmono : MonotoneOn D (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x _ ↦ (hD x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hD x).hasDerivWithinAt)
        (fun x hx ↦ by
          have hx0 : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
          exact hD'0 ▸ hD'_mono hx0)
    rw [← hD0]
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  · have hanti : AntitoneOn D (Set.Iic 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
        (fun x _ ↦ (hD x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hD x).hasDerivWithinAt)
        (fun x hx ↦ by
          have hx0 : x ≤ 0 := Set.mem_Iic.mp (interior_subset hx)
          exact hD'0 ▸ hD'_mono hx0)
    rw [← hD0]
    exact hanti (Set.mem_Iic.mpr ht) (Set.mem_Iic.mpr le_rfl) ht

/-- Complex polynomial `(1 - i r)^(h + 1 - k) * (1 + i r)^k` for an imaginary multiplier `i r`. -/
def imagPhi (h : ℕ) (r : ℝ) (k : Count (h + 1)) : ℂ :=
  ((1 : ℂ) - Complex.I * (r : ℂ)) ^ (h + 1 - k.val) *
    ((1 : ℂ) + Complex.I * (r : ℂ)) ^ k.val

/-- Shifted complex factor `(1 - i r)^(h - j + x) * (1 + i r)^(j + 1 - x)` for `κ.cross`. -/
def imagPsi (h : ℕ) (r : ℝ) (j : Count h) (x : Bool) : ℂ :=
  ((1 : ℂ) - Complex.I * (r : ℂ)) ^ (h - j.val + x.toNat) *
    ((1 : ℂ) + Complex.I * (r : ℂ)) ^ (j.val + (1 - x.toNat))

private theorem conj_one_sub_I_mul (r : ℝ) :
    starRingEnd ℂ ((1 : ℂ) - Complex.I * (r : ℂ)) = (1 : ℂ) + Complex.I * (r : ℂ) := by
  simp [Complex.conj_ofReal]

private theorem conj_one_add_I_mul (r : ℝ) :
    starRingEnd ℂ ((1 : ℂ) + Complex.I * (r : ℂ)) = (1 : ℂ) - Complex.I * (r : ℂ) := by
  simp [Complex.conj_ofReal, sub_eq_add_neg]

private theorem imagPhi_rev (h : ℕ) (r : ℝ) (k : Count (h + 1)) :
    imagPhi h r k.rev = starRingEnd ℂ (imagPhi h r k) := by
  unfold imagPhi
  rw [map_mul, map_pow, map_pow, conj_one_sub_I_mul, conj_one_add_I_mul, rev_val]
  have h1 : h + 1 - (h + 1 - k.val) = k.val := by omega
  rw [h1, mul_comm]

private theorem imagPhi_step_mul_conj (h : ℕ) (r : ℝ)
    (i : Count h) (x : Bool) (j : Count h) (y : Bool) :
    imagPhi h r (step i y) * starRingEnd ℂ (imagPhi h r (step j x)) =
      imagPsi h r i x * starRingEnd ℂ (imagPsi h r j y) := by
  unfold imagPhi imagPsi step
  rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_pow,
    conj_one_sub_I_mul, conj_one_add_I_mul]
  set z : ℂ := (1 : ℂ) + Complex.I * (r : ℂ)
  set w : ℂ := (1 : ℂ) - Complex.I * (r : ℂ)
  have he1 : h + 1 - (i.val + y.toNat) + (j.val + x.toNat) =
      (h - i.val + x.toNat) + (j.val + (1 - y.toNat)) := by
    cases x <;> cases y <;> dsimp [Bool.toNat] <;> omega
  have he2 : (i.val + y.toNat) + (h + 1 - (j.val + x.toNat)) =
      (i.val + (1 - x.toNat)) + (h - j.val + y.toNat) := by
    cases x <;> cases y <;> dsimp [Bool.toNat] <;> omega
  calc w ^ (h + 1 - (i.val + y.toNat)) * z ^ (i.val + y.toNat) *
        (z ^ (h + 1 - (j.val + x.toNat)) * w ^ (j.val + x.toNat))
      = w ^ (h + 1 - (i.val + y.toNat) + (j.val + x.toNat)) *
        z ^ ((i.val + y.toNat) + (h + 1 - (j.val + x.toNat))) := by
        rw [pow_add, pow_add]; ring
    _ = w ^ ((h - i.val + x.toNat) + (j.val + (1 - y.toNat))) *
        z ^ ((i.val + (1 - x.toNat)) + (h - j.val + y.toNat)) := by
        rw [he1, he2]
    _ = w ^ (h - i.val + x.toNat) * z ^ (i.val + (1 - x.toNat)) *
        (z ^ (h - j.val + y.toNat) * w ^ (j.val + (1 - y.toNat))) := by
        rw [pow_add, pow_add]; ring

private theorem re_mul_conj (u v : ℂ) :
    (u * starRingEnd ℂ v).re = u.re * v.re + u.im * v.im := by
  simp [Complex.mul_re]

/-- Construct a factored PSD `Kernel h (2 * s) (2 * s)` from any `s`-point
imaginary-multiplier distribution with weights `p : Fin s → ℝ` (`p ≥ 0`) and
radii `r : Fin s → ℝ`. Both `refl` and `cross` hold automatically. -/
def imagKernel (h s : ℕ) (p r : Fin s → ℝ) : Kernel h (2 * s) (2 * s) where
  W c k :=
    if hc : c.val < s then
      Real.sqrt (p ⟨c.val, hc⟩) * (imagPhi h (r ⟨c.val, hc⟩) k).re
    else
      Real.sqrt (p ⟨c.val - s, by omega⟩) * (imagPhi h (r ⟨c.val - s, by omega⟩) k).im
  U t z :=
    if ht : t.val < s then
      Real.sqrt (p ⟨t.val, ht⟩) * (imagPsi h (r ⟨t.val, ht⟩) z.1 z.2).re
    else
      Real.sqrt (p ⟨t.val - s, by omega⟩) * (imagPsi h (r ⟨t.val - s, by omega⟩) z.1 z.2).im
  refl := by
    intro i j
    have hsplit (f : Fin (2 * s) → ℝ) :
        (∑ c : Fin (2 * s), f c) =
          (∑ a : Fin s, f ⟨a.val, by omega⟩) + ∑ a : Fin s, f ⟨a.val + s, by omega⟩ := by
      let e : Fin s ⊕ Fin s ≃ Fin (2 * s) :=
        { toFun := Sum.elim (fun a ↦ ⟨a.val, by omega⟩) (fun a ↦ ⟨a.val + s, by omega⟩)
          invFun := fun c ↦ if h : c.val < s then Sum.inl ⟨c.val, h⟩
            else Sum.inr ⟨c.val - s, by omega⟩
          left_inv := fun x ↦ by
            cases x with
            | inl a => simp [a.isLt]
            | inr a => simp [show ¬ a.val + s < s by omega]
          right_inv := fun c ↦ by
            by_cases h : c.val < s
            · simp [h]
            · simp [h]; apply Fin.ext; dsimp; omega }
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      simp [e]
    rw [hsplit, hsplit, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    have hlt : a.val < s := a.isLt
    have hge : ¬ a.val + s < s := by omega
    have hsub : (⟨a.val + s - s, by omega⟩ : Fin s) = a := Fin.ext (by simp)
    simp only [hlt, hge, dite_true, dite_false, hsub, Fin.eta]
    have hre :
        (imagPhi h (r a) i.rev).re * (imagPhi h (r a) j.rev).re +
          (imagPhi h (r a) i.rev).im * (imagPhi h (r a) j.rev).im =
        (imagPhi h (r a) i).re * (imagPhi h (r a) j).re +
          (imagPhi h (r a) i).im * (imagPhi h (r a) j).im := by
      rw [← re_mul_conj, ← re_mul_conj, imagPhi_rev, imagPhi_rev]
      rw [← Complex.conj_re (imagPhi h (r a) i * starRingEnd ℂ (imagPhi h (r a) j))]
      simp
    linear_combination (Real.sqrt (p a) * Real.sqrt (p a)) * hre
  cross := by
    intro i x j y
    have hsplit (f : Fin (2 * s) → ℝ) :
        (∑ c : Fin (2 * s), f c) =
          (∑ a : Fin s, f ⟨a.val, by omega⟩) + ∑ a : Fin s, f ⟨a.val + s, by omega⟩ := by
      let e : Fin s ⊕ Fin s ≃ Fin (2 * s) :=
        { toFun := Sum.elim (fun a ↦ ⟨a.val, by omega⟩) (fun a ↦ ⟨a.val + s, by omega⟩)
          invFun := fun c ↦ if h : c.val < s then Sum.inl ⟨c.val, h⟩
            else Sum.inr ⟨c.val - s, by omega⟩
          left_inv := fun x ↦ by
            cases x with
            | inl a => simp [a.isLt]
            | inr a => simp [show ¬ a.val + s < s by omega]
          right_inv := fun c ↦ by
            by_cases h : c.val < s
            · simp [h]
            · simp [h]; apply Fin.ext; dsimp; omega }
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      simp [e]
    rw [hsplit, hsplit, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    have hlt : a.val < s := a.isLt
    have hge : ¬ a.val + s < s := by omega
    have hsub : (⟨a.val + s - s, by omega⟩ : Fin s) = a := Fin.ext (by simp)
    simp only [hlt, hge, dite_true, dite_false, hsub, Fin.eta]
    have hre :
        (imagPhi h (r a) (step i y)).re * (imagPhi h (r a) (step j x)).re +
          (imagPhi h (r a) (step i y)).im * (imagPhi h (r a) (step j x)).im =
        (imagPsi h (r a) i x).re * (imagPsi h (r a) j y).re +
          (imagPsi h (r a) i x).im * (imagPsi h (r a) j y).im := by
      rw [← re_mul_conj, ← re_mul_conj, imagPhi_step_mul_conj]
    linear_combination (Real.sqrt (p a) * Real.sqrt (p a)) * hre

end TruthMines.Results.AdderFourth
