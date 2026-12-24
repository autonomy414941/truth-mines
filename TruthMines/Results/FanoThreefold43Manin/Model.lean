module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TruthMines.Results.FanoThreefold43Manin.Statement

/-!
# Injectivity of the `20`-Section Anticanonical Embedding and Integral Projective Height

Proof-side lemmas on the model defined in `Statement.lean`:
- `anticanonicalEmbedding_injective`: global injectivity of `Ψ : X(ℚ) → ℙ¹⁹(ℚ)` across both
  `X \ E_C` and the exceptional divisor `E_C`;
- `projHeight20_intCast`: evaluation of `projHeight20` on integral `20`-tuples.
-/

open Finset

@[expose] public noncomputable section

namespace TruthMines.Results.FanoThreefold43Manin

private lemma exists_unit_pair_of_cross {p q : ℚ × ℚ} (hp : p ≠ (0, 0)) (hq : q ≠ (0, 0))
    (hcross : p.1 * q.2 = p.2 * q.1) :
    ∃ l : ℚˣ, q = ((l : ℚ) * p.1, (l : ℚ) * p.2) := by
  rcases pair_ne_zero_cases hp with hp1 | hp2
  · have hq1 : q.1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hcross
      exact hq (Prod.ext h0 ((mul_eq_zero.mp hcross).resolve_left hp1))
    set lval : ℚ := q.1 / p.1
    have hl_ne : lval ≠ 0 := div_ne_zero hq1 hp1
    refine ⟨Units.mk0 lval hl_ne, Prod.ext ?_ ?_⟩
    · dsimp [lval]; exact (div_mul_cancel₀ q.1 hp1).symm
    · dsimp [lval]
      rw [div_mul_eq_mul_div, mul_comm q.1 p.2, ← hcross, mul_div_cancel_left₀ q.2 hp1]
  · have hq2 : q.2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hcross
      exact hq (Prod.ext ((mul_eq_zero.mp hcross.symm).resolve_left hp2) h0)
    set lval : ℚ := q.2 / p.2
    have hl_ne : lval ≠ 0 := div_ne_zero hq2 hp2
    refine ⟨Units.mk0 lval hl_ne, Prod.ext ?_ ?_⟩
    · dsimp [lval]
      rw [div_mul_eq_mul_div, mul_comm q.2 p.1, hcross, mul_div_cancel_left₀ q.1 hp2]
    · dsimp [lval]; exact (div_mul_cancel₀ q.2 hp2).symm

private lemma cross_of_scaled_pair {A B x1 x2 y1 y2 : ℚ} (hA : A ≠ 0) (hB : B ≠ 0)
    (e0 : B * y1 = A * x1) (e1 : B * y2 = A * x2) :
    x1 * y2 = x2 * y1 := by
  have hfac : (A * B) * (x1 * y2 - x2 * y1) = 0 := by
    linear_combination (A * x1) * e1 - (A * x2) * e0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hA hB))

/-- **Faithfulness of the `20`-Section Anticanonical Embedding**:
`Ψ : X(ℚ) ↪ ℙ¹⁹(ℚ)` is globally injective across both `X \ E_C` and the exceptional divisor `E_C`. -/
theorem anticanonicalEmbedding_injective : Function.Injective anticanonicalEmbedding := by
  intro P Q hPQ
  refine Quotient.inductionOn₂ P Q (fun a b hab => ?_) hPQ
  have hrel : P19Rel (anticanonicalCoord a) (anticanonicalCoord b) := Quotient.exact hab
  rcases hrel with ⟨c, hc⟩
  have hc_ne : (c : ℚ) ≠ 0 := Units.ne_zero c
  have hsec0 : ∀ (i j : Bool),
      (b.u.1 * (if i then b.x.2 else b.x.1) * (if j then b.y.2 else b.y.1) * b.z.1 ^ 2 =
        (c : ℚ) * (a.u.1 * (if i then a.x.2 else a.x.1) * (if j then a.y.2 else a.y.1) * a.z.1 ^ 2)) ∧
      (b.u.1 * (if i then b.x.2 else b.x.1) * (if j then b.y.2 else b.y.1) * b.z.1 * b.z.2 =
        (c : ℚ) * (a.u.1 * (if i then a.x.2 else a.x.1) * (if j then a.y.2 else a.y.1) * a.z.1 * a.z.2)) ∧
      (b.u.1 * (if i then b.x.2 else b.x.1) * (if j then b.y.2 else b.y.1) * b.z.2 ^ 2 =
        (c : ℚ) * (a.u.1 * (if i then a.x.2 else a.x.1) * (if j then a.y.2 else a.y.1) * a.z.2 ^ 2)) := by
    intro i j
    cases i <;> cases j
    · exact ⟨hc 0, hc 1, hc 2⟩
    · exact ⟨hc 3, hc 4, hc 5⟩
    · exact ⟨hc 6, hc 7, hc 8⟩
    · exact ⟨hc 9, hc 10, hc 11⟩
  have hsec1 : ∀ (i j k : Bool),
      b.u.2 * (if i then b.x.2 else b.x.1) * (if j then b.y.2 else b.y.1) * (if k then b.z.2 else b.z.1) =
        (c : ℚ) * (a.u.2 * (if i then a.x.2 else a.x.1) * (if j then a.y.2 else a.y.1) * (if k then a.z.2 else a.z.1)) := by
    intro i j k
    cases i <;> cases j <;> cases k
    · exact hc 12
    · exact hc 13
    · exact hc 14
    · exact hc 15
    · exact hc 16
    · exact hc 17
    · exact hc 18
    · exact hc 19
  apply Quotient.sound
  have hu1_iff : a.u.1 = 0 ↔ b.u.1 = 0 := by
    constructor
    · intro ha0
      by_contra hb0
      obtain ⟨i₀, hi₀⟩ : ∃ i : Bool, (if i then b.x.2 else b.x.1) ≠ 0 := by
        rcases pair_ne_zero_cases b.hx with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j : Bool, (if j then b.y.2 else b.y.1) ≠ 0 := by
        rcases pair_ne_zero_cases b.hy with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
      rcases pair_ne_zero_cases b.hz with hbz | hbz
      · have h := (hsec0 i₀ j₀).1
        rw [ha0, zero_mul, zero_mul, zero_mul, mul_zero] at h
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 hi₀) hj₀) (pow_ne_zero 2 hbz) h
      · have h := (hsec0 i₀ j₀).2.2
        rw [ha0, zero_mul, zero_mul, zero_mul, mul_zero] at h
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 hi₀) hj₀) (pow_ne_zero 2 hbz) h
    · intro hb0
      by_contra ha0
      obtain ⟨i₀, hi₀⟩ : ∃ i : Bool, (if i then a.x.2 else a.x.1) ≠ 0 := by
        rcases pair_ne_zero_cases a.hx with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j : Bool, (if j then a.y.2 else a.y.1) ≠ 0 := by
        rcases pair_ne_zero_cases a.hy with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
      rcases pair_ne_zero_cases a.hz with haz | haz
      · have h := (hsec0 i₀ j₀).1
        rw [hb0, zero_mul, zero_mul, zero_mul] at h
        exact mul_ne_zero hc_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hi₀) hj₀) (pow_ne_zero 2 haz)) h.symm
      · have h := (hsec0 i₀ j₀).2.2
        rw [hb0, zero_mul, zero_mul, zero_mul] at h
        exact mul_ne_zero hc_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hi₀) hj₀) (pow_ne_zero 2 haz)) h.symm
  by_cases hau1 : a.u.1 = 0
  · -- Case u₀ = 0: then u₁ ≠ 0 on both sides, recover x, y, z from indices 12..19
    have hbu1 : b.u.1 = 0 := hu1_iff.mp hau1
    have hau2 : a.u.2 ≠ 0 := fun h => a.hu (Prod.ext hau1 h)
    have hbu2 : b.u.2 ≠ 0 := fun h => b.hu (Prod.ext hbu1 h)
    obtain ⟨j₀, hj₀⟩ : ∃ j : Bool, (if j then a.y.2 else a.y.1) ≠ 0 := by
      rcases pair_ne_zero_cases a.hy with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
    obtain ⟨k₀, hk₀⟩ : ∃ k : Bool, (if k then a.z.2 else a.z.1) ≠ 0 := by
      rcases pair_ne_zero_cases a.hz with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i : Bool, (if i then a.x.2 else a.x.1) ≠ 0 := by
      rcases pair_ne_zero_cases a.hx with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
    have hby_ne : (if j₀ then b.y.2 else b.y.1) ≠ 0 ∧ (if k₀ then b.z.2 else b.z.1) ≠ 0 ∧
        (if i₀ then b.x.2 else b.x.1) ≠ 0 := by
      have hne_r : (c : ℚ) * (a.u.2 * (if i₀ then a.x.2 else a.x.1) *
          (if j₀ then a.y.2 else a.y.1) * (if k₀ then a.z.2 else a.z.1)) ≠ 0 :=
        mul_ne_zero hc_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero hau2 hi₀) hj₀) hk₀)
      rw [← hsec1 i₀ j₀ k₀] at hne_r
      refine ⟨fun h => hne_r (by rw [h]; ring), fun h => hne_r (by rw [h]; ring),
        fun h => hne_r (by rw [h]; ring)⟩
    have hcross_x : a.x.1 * b.x.2 = a.x.2 * b.x.1 := by
      refine cross_of_scaled_pair
        (A := (c : ℚ) * a.u.2 * (if j₀ then a.y.2 else a.y.1) * (if k₀ then a.z.2 else a.z.1))
        (B := b.u.2 * (if j₀ then b.y.2 else b.y.1) * (if k₀ then b.z.2 else b.z.1))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne hau2) hj₀) hk₀)
        (mul_ne_zero (mul_ne_zero hbu2 hby_ne.1) hby_ne.2.1) ?_ ?_
      · have h := hsec1 false j₀ k₀; dsimp at h; linear_combination h
      · have h := hsec1 true j₀ k₀; dsimp at h; linear_combination h
    have hcross_y : a.y.1 * b.y.2 = a.y.2 * b.y.1 := by
      refine cross_of_scaled_pair
        (A := (c : ℚ) * a.u.2 * (if i₀ then a.x.2 else a.x.1) * (if k₀ then a.z.2 else a.z.1))
        (B := b.u.2 * (if i₀ then b.x.2 else b.x.1) * (if k₀ then b.z.2 else b.z.1))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne hau2) hi₀) hk₀)
        (mul_ne_zero (mul_ne_zero hbu2 hby_ne.2.2) hby_ne.2.1) ?_ ?_
      · have h := hsec1 i₀ false k₀; dsimp at h; linear_combination h
      · have h := hsec1 i₀ true k₀; dsimp at h; linear_combination h
    have hcross_z : a.z.1 * b.z.2 = a.z.2 * b.z.1 := by
      refine cross_of_scaled_pair
        (A := (c : ℚ) * a.u.2 * (if i₀ then a.x.2 else a.x.1) * (if j₀ then a.y.2 else a.y.1))
        (B := b.u.2 * (if i₀ then b.x.2 else b.x.1) * (if j₀ then b.y.2 else b.y.1))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne hau2) hi₀) hj₀)
        (mul_ne_zero (mul_ne_zero hbu2 hby_ne.2.2) hby_ne.1) ?_ ?_
      · have h := hsec1 i₀ j₀ false; dsimp at h; linear_combination h
      · have h := hsec1 i₀ j₀ true; dsimp at h; linear_combination h
    obtain ⟨lx, hlx⟩ := exists_unit_pair_of_cross a.hx b.hx hcross_x
    obtain ⟨ly, hly⟩ := exists_unit_pair_of_cross a.hy b.hy hcross_y
    obtain ⟨lz, hlz⟩ := exists_unit_pair_of_cross a.hz b.hz hcross_z
    set mu : ℚˣ := c * (lx ^ 2 * ly ^ 2 * lz ^ 2)⁻¹
    refine ⟨lx, ly, lz, mu, hlx, hly, hlz, Prod.ext ?_ ?_⟩
    · simp [hau1, hbu1]
    · have e_ref := hsec1 i₀ j₀ k₀
      have hbx_eq : (if i₀ then b.x.2 else b.x.1) = (lx : ℚ) * (if i₀ then a.x.2 else a.x.1) := by
        cases i₀ <;> simp [hlx]
      have hby_eq : (if j₀ then b.y.2 else b.y.1) = (ly : ℚ) * (if j₀ then a.y.2 else a.y.1) := by
        cases j₀ <;> simp [hly]
      have hbz_eq : (if k₀ then b.z.2 else b.z.1) = (lz : ℚ) * (if k₀ then a.z.2 else a.z.1) := by
        cases k₀ <;> simp [hlz]
      rw [hbx_eq, hby_eq, hbz_eq] at e_ref
      have hprod_ne : (if i₀ then a.x.2 else a.x.1) * (if j₀ then a.y.2 else a.y.1) *
          (if k₀ then a.z.2 else a.z.1) ≠ 0 := mul_ne_zero (mul_ne_zero hi₀ hj₀) hk₀
      have hlx_ne : (lx : ℚ) ≠ 0 := Units.ne_zero lx
      have hly_ne : (ly : ℚ) ≠ 0 := Units.ne_zero ly
      have hlz_ne : (lz : ℚ) ≠ 0 := Units.ne_zero lz
      have hbu2_eq : b.u.2 * ((lx : ℚ) * (ly : ℚ) * (lz : ℚ)) = (c : ℚ) * a.u.2 := by
        apply mul_right_cancel₀ hprod_ne
        linear_combination e_ref
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hlx_ne hly_ne) hlz_ne)
      dsimp [mu]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      field_simp [hlx_ne, hly_ne, hlz_ne]
      linear_combination hbu2_eq
  · -- Case u₀ ≠ 0: recover x, y, z from indices 0..11 and u₁ from indices 12..19
    have hbu1 : b.u.1 ≠ 0 := fun h => hau1 (hu1_iff.mpr h)
    obtain ⟨i₀, hi₀⟩ : ∃ i : Bool, (if i then a.x.2 else a.x.1) ≠ 0 := by
      rcases pair_ne_zero_cases a.hx with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j : Bool, (if j then a.y.2 else a.y.1) ≠ 0 := by
      rcases pair_ne_zero_cases a.hy with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
    obtain ⟨k₀, hk₀⟩ : ∃ k : Bool, (if k then a.z.2 else a.z.1) ≠ 0 := by
      rcases pair_ne_zero_cases a.hz with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
    have hbz_sq_ne : (if k₀ then a.z.2 ^ 2 else a.z.1 ^ 2) ≠ 0 := by
      cases k₀ <;> exact pow_ne_zero 2 hk₀
    have hsec_zsq : ∀ (i j k : Bool),
        b.u.1 * (if i then b.x.2 else b.x.1) * (if j then b.y.2 else b.y.1) *
          (if k then b.z.2 ^ 2 else b.z.1 ^ 2) =
        (c : ℚ) * (a.u.1 * (if i then a.x.2 else a.x.1) * (if j then a.y.2 else a.y.1) *
          (if k then a.z.2 ^ 2 else a.z.1 ^ 2)) := by
      intro i j k
      cases k
      · exact (hsec0 i j).1
      · exact (hsec0 i j).2.2
    have hb_ne : (if i₀ then b.x.2 else b.x.1) ≠ 0 ∧ (if j₀ then b.y.2 else b.y.1) ≠ 0 ∧
        (if k₀ then b.z.2 ^ 2 else b.z.1 ^ 2) ≠ 0 := by
      have hne_r : (c : ℚ) * (a.u.1 * (if i₀ then a.x.2 else a.x.1) *
          (if j₀ then a.y.2 else a.y.1) * (if k₀ then a.z.2 ^ 2 else a.z.1 ^ 2)) ≠ 0 :=
        mul_ne_zero hc_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero hau1 hi₀) hj₀) hbz_sq_ne)
      rw [← hsec_zsq i₀ j₀ k₀] at hne_r
      refine ⟨fun h => hne_r (by rw [h]; ring), fun h => hne_r (by rw [h]; ring),
        fun h => hne_r (by rw [h]; ring)⟩
    have hcross_x : a.x.1 * b.x.2 = a.x.2 * b.x.1 := by
      refine cross_of_scaled_pair
        (A := (c : ℚ) * a.u.1 * (if j₀ then a.y.2 else a.y.1) * (if k₀ then a.z.2 ^ 2 else a.z.1 ^ 2))
        (B := b.u.1 * (if j₀ then b.y.2 else b.y.1) * (if k₀ then b.z.2 ^ 2 else b.z.1 ^ 2))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne hau1) hj₀) hbz_sq_ne)
        (mul_ne_zero (mul_ne_zero hbu1 hb_ne.2.1) hb_ne.2.2) ?_ ?_
      · have h := hsec_zsq false j₀ k₀; dsimp at h; linear_combination h
      · have h := hsec_zsq true j₀ k₀; dsimp at h; linear_combination h
    have hcross_y : a.y.1 * b.y.2 = a.y.2 * b.y.1 := by
      refine cross_of_scaled_pair
        (A := (c : ℚ) * a.u.1 * (if i₀ then a.x.2 else a.x.1) * (if k₀ then a.z.2 ^ 2 else a.z.1 ^ 2))
        (B := b.u.1 * (if i₀ then b.x.2 else b.x.1) * (if k₀ then b.z.2 ^ 2 else b.z.1 ^ 2))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne hau1) hi₀) hbz_sq_ne)
        (mul_ne_zero (mul_ne_zero hbu1 hb_ne.1) hb_ne.2.2) ?_ ?_
      · have h := hsec_zsq i₀ false k₀; dsimp at h; linear_combination h
      · have h := hsec_zsq i₀ true k₀; dsimp at h; linear_combination h
    have hcross_z : a.z.1 * b.z.2 = a.z.2 * b.z.1 := by
      cases k₀
      · have hbz1 : b.z.1 ≠ 0 := fun h => hb_ne.2.2 (by simp [h])
        refine cross_of_scaled_pair
          (A := (c : ℚ) * a.u.1 * (if i₀ then a.x.2 else a.x.1) * (if j₀ then a.y.2 else a.y.1) * a.z.1)
          (B := b.u.1 * (if i₀ then b.x.2 else b.x.1) * (if j₀ then b.y.2 else b.y.1) * b.z.1)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne hau1) hi₀) hj₀) (by simpa using hk₀))
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hbu1 hb_ne.1) hb_ne.2.1) hbz1) ?_ ?_
        · linear_combination (hsec0 i₀ j₀).1
        · linear_combination (hsec0 i₀ j₀).2.1
      · have hbz2 : b.z.2 ≠ 0 := fun h => hb_ne.2.2 (by simp [h])
        refine cross_of_scaled_pair
          (A := (c : ℚ) * a.u.1 * (if i₀ then a.x.2 else a.x.1) * (if j₀ then a.y.2 else a.y.1) * a.z.2)
          (B := b.u.1 * (if i₀ then b.x.2 else b.x.1) * (if j₀ then b.y.2 else b.y.1) * b.z.2)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne hau1) hi₀) hj₀) (by simpa using hk₀))
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hbu1 hb_ne.1) hb_ne.2.1) hbz2) ?_ ?_
        · linear_combination (hsec0 i₀ j₀).2.1
        · linear_combination (hsec0 i₀ j₀).2.2
    obtain ⟨lx, hlx⟩ := exists_unit_pair_of_cross a.hx b.hx hcross_x
    obtain ⟨ly, hly⟩ := exists_unit_pair_of_cross a.hy b.hy hcross_y
    obtain ⟨lz, hlz⟩ := exists_unit_pair_of_cross a.hz b.hz hcross_z
    set mu : ℚˣ := c * (lx ^ 2 * ly ^ 2 * lz ^ 2)⁻¹
    have hlx_ne : (lx : ℚ) ≠ 0 := Units.ne_zero lx
    have hly_ne : (ly : ℚ) ≠ 0 := Units.ne_zero ly
    have hlz_ne : (lz : ℚ) ≠ 0 := Units.ne_zero lz
    have hbx_eq : (if i₀ then b.x.2 else b.x.1) = (lx : ℚ) * (if i₀ then a.x.2 else a.x.1) := by
      cases i₀ <;> simp [hlx]
    have hby_eq : (if j₀ then b.y.2 else b.y.1) = (ly : ℚ) * (if j₀ then a.y.2 else a.y.1) := by
      cases j₀ <;> simp [hly]
    have hbz_eq : (if k₀ then b.z.2 else b.z.1) = (lz : ℚ) * (if k₀ then a.z.2 else a.z.1) := by
      cases k₀ <;> simp [hlz]
    have hbz_sq_eq : (if k₀ then b.z.2 ^ 2 else b.z.1 ^ 2) =
        (lz : ℚ) ^ 2 * (if k₀ then a.z.2 ^ 2 else a.z.1 ^ 2) := by
      cases k₀ <;> simp [hlz] <;> ring
    refine ⟨lx, ly, lz, mu, hlx, hly, hlz, Prod.ext ?_ ?_⟩
    · have e_ref := hsec_zsq i₀ j₀ k₀
      rw [hbx_eq, hby_eq, hbz_sq_eq] at e_ref
      have hprod_ne : (if i₀ then a.x.2 else a.x.1) * (if j₀ then a.y.2 else a.y.1) *
          (if k₀ then a.z.2 ^ 2 else a.z.1 ^ 2) ≠ 0 := mul_ne_zero (mul_ne_zero hi₀ hj₀) hbz_sq_ne
      have hbu1_eq : b.u.1 * ((lx : ℚ) * (ly : ℚ) * (lz : ℚ) ^ 2) = (c : ℚ) * a.u.1 := by
        apply mul_right_cancel₀ hprod_ne
        linear_combination e_ref
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hlx_ne hly_ne) (pow_ne_zero 2 hlz_ne))
      dsimp [mu]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      field_simp [hlx_ne, hly_ne, hlz_ne]
      linear_combination hbu1_eq
    · have e_ref := hsec1 i₀ j₀ k₀
      rw [hbx_eq, hby_eq, hbz_eq] at e_ref
      have hprod_ne : (if i₀ then a.x.2 else a.x.1) * (if j₀ then a.y.2 else a.y.1) *
          (if k₀ then a.z.2 else a.z.1) ≠ 0 := mul_ne_zero (mul_ne_zero hi₀ hj₀) hk₀
      have hbu2_eq : b.u.2 * ((lx : ℚ) * (ly : ℚ) * (lz : ℚ)) = (c : ℚ) * a.u.2 := by
        apply mul_right_cancel₀ hprod_ne
        linear_combination e_ref
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hlx_ne hly_ne) hlz_ne)
      dsimp [mu]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      field_simp [hlx_ne, hly_ne, hlz_ne]
      linear_combination hbu2_eq


/-- On an integral `20`-tuple `z : Fin 20 → ℤ`, `projHeight20` reduces directly to
`max_i |z_i| / gcd_i |z_i|`. -/
theorem projHeight20_intCast (z : Fin 20 → ℤ) :
    projHeight20 (fun i => (z i : ℚ)) =
      (Finset.univ.sup fun i => (z i).natAbs) / (Finset.univ.gcd fun i => (z i).natAbs) := by
  have hden : projClearDen20 (fun i => (z i : ℚ)) = 1 := by
    unfold projClearDen20
    apply Nat.eq_one_of_dvd_one
    refine Finset.lcm_dvd fun i _ => ?_
    simp
  have hcoord : projClearedCoord20 (fun i => (z i : ℚ)) = fun i => (z i).natAbs := by
    funext i
    simp [projClearedCoord20, hden]
  simp [projHeight20, hcoord]


end TruthMines.Results.FanoThreefold43Manin

end
