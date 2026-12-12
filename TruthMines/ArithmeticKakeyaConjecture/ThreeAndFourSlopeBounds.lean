import TruthMines.ArithmeticKakeyaConjecture.Defs

/-!
# Katz–Tao Three-Slope and Four-Slope Sum-Difference Bounds

Pure-kernel formalizations of the Katz–Tao (1999) finite-slope projection exponents:
- Three slopes: $\kappa(\{0, 1, 2\}) \le 11/6$, via the 6-vertex, 7-edge forcing configuration
  and a two-step Cauchy–Schwarz / three-factor Hölder fiber bound;
- Four slopes: $\kappa(\{0, 2, 3, 6\}) \le 7/4$ and $\kappa(\{0, 3, 4, 6\}) \le 7/4$, via the
  4-vertex, 4-edge forcing cycle and two Cauchy–Schwarz steps.
-/

set_option autoImplicit false

namespace TruthMines.ArithmeticKakeyaConjecture

section FiberCounting

/-- One-step Cauchy–Schwarz fiber bound: if $f : X \to Y$, then the number of fiber-colliding
pairs $(x_0, x_1) \in X^2$ with $f(x_0) = f(x_1)$ is at least $|X|^2 / |Y|$. -/
theorem card_fiber_pairs_ge {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (f : α → β) (himg : ∀ x ∈ X, f x ∈ Y) :
    X.card ^ 2 ≤ ((X ×ˢ X).filter (fun p => f p.1 = f p.2)).card * Y.card := by
  let c : β → ℕ := fun y => (X.filter (fun x => f x = y)).card
  have hsum : ∑ y ∈ Y, c y = X.card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := f) (s := X) (t := Y) himg]
  have hsq : ∑ y ∈ Y, c y ^ 2 = ((X ×ˢ X).filter (fun p => f p.1 = f p.2)).card := by
    have hsplit : ((X ×ˢ X).filter (fun p => f p.1 = f p.2)).card =
        ∑ y ∈ Y, (((X ×ˢ X).filter (fun p => f p.1 = f p.2)).filter (fun p => f p.1 = y)).card := by
      refine Finset.card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1)
        (s := (X ×ˢ X).filter (fun p => f p.1 = f p.2)) (t := Y) ?_
      intro p hp
      exact himg p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [hsplit]
    refine Finset.sum_congr rfl ?_
    intro y _
    have hset : ((X ×ˢ X).filter (fun p => f p.1 = f p.2)).filter (fun p => f p.1 = y) =
        (X.filter (fun x => f x = y)) ×ˢ (X.filter (fun x => f x = y)) := by
      ext ⟨x₁, x₂⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hx₁, hx₂⟩, heq⟩, hy⟩
        exact ⟨⟨hx₁, hy⟩, ⟨hx₂, heq.symm.trans hy⟩⟩
      · rintro ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩⟩
        exact ⟨⟨⟨hx₁, hx₂⟩, hy₁.trans hy₂.symm⟩, hy₁⟩
    rw [hset, Finset.card_product, sq]
  have hcs : (∑ y ∈ Y, (c y : ℝ)) ^ 2 ≤ (Y.card : ℝ) * ∑ y ∈ Y, (c y : ℝ) ^ 2 := by
    have hnn : 0 ≤ ∑ y ∈ Y, ∑ z ∈ Y, ((c y : ℝ) - (c z : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ y ∈ Y, ∑ z ∈ Y, ((c y : ℝ) - (c z : ℝ)) ^ 2 =
        2 * ((Y.card : ℝ) * ∑ y ∈ Y, (c y : ℝ) ^ 2 - (∑ y ∈ Y, (c y : ℝ)) ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hcsNat : (∑ y ∈ Y, c y) ^ 2 ≤ Y.card * ∑ y ∈ Y, c y ^ 2 := by
    exact_mod_cast hcs
  rw [hsum, hsq] at hcsNat
  simpa [mul_comm] using hcsNat

/-- Two-step three-factor Hölder fiber bound: if $f_A : X \to Y_A$ and $f_B : X \to Y_B$, then
the number of two-step paths $(x_0, x_1, x_2) \in X^3$ with $f_A(x_0) = f_A(x_1)$ and
$f_B(x_1) = f_B(x_2)$ is at least $|X|^3 / (|Y_A| \cdot |Y_B|)$. -/
theorem card_fiber_two_step_ge {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (X : Finset α) (YA : Finset β) (YB : Finset γ) (fA : α → β) (fB : α → γ)
    (hA : ∀ x ∈ X, fA x ∈ YA) (hB : ∀ x ∈ X, fB x ∈ YB) :
    X.card ^ 3 ≤
      ((X ×ˢ (X ×ˢ X)).filter (fun p => fA p.1 = fA p.2.1 ∧ fB p.2.1 = fB p.2.2)).card *
        YA.card * YB.card := by
  by_cases hXne : X.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hXne]
    simp
  have hYA_pos : (0 : ℝ) < (YA.card : ℝ) := by
    rcases hXne with ⟨x₀, hx₀⟩
    exact_mod_cast Finset.card_pos.mpr ⟨fA x₀, hA x₀ hx₀⟩
  have hYB_pos : (0 : ℝ) < (YB.card : ℝ) := by
    rcases hXne with ⟨x₀, hx₀⟩
    exact_mod_cast Finset.card_pos.mpr ⟨fB x₀, hB x₀ hx₀⟩
  let dA : α → ℕ := fun x => (X.filter (fun z => fA z = fA x)).card
  let dB : α → ℕ := fun x => (X.filter (fun z => fB z = fB x)).card
  have hdA_pos : ∀ x ∈ X, (0 : ℝ) < (dA x : ℝ) := fun x hx =>
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hdB_pos : ∀ x ∈ X, (0 : ℝ) < (dB x : ℝ) := fun x hx =>
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hsum_invA : ∑ x ∈ X, (1 : ℝ) / (dA x : ℝ) ≤ (YA.card : ℝ) := by
    have hfib : ∑ x ∈ X, (1 : ℝ) / (dA x : ℝ) =
        ∑ y ∈ X.image fA, ∑ x ∈ X.filter (fun z => fA z = y), (1 : ℝ) / (dA x : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := X) (t := X.image fA)
        (g := fA) (f := fun x => (1 : ℝ) / (dA x : ℝ))
        (fun x hx => Finset.mem_image_of_mem fA hx)]
    rw [hfib]
    have hterm : ∑ y ∈ X.image fA, ∑ x ∈ X.filter (fun z => fA z = y), (1 : ℝ) / (dA x : ℝ) =
        ((X.image fA).card : ℝ) := by
      have h1 : ∀ y ∈ X.image fA,
          ∑ x ∈ X.filter (fun z => fA z = y), (1 : ℝ) / (dA x : ℝ) = 1 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x₀, hx₀, rfl⟩
        have hconst : ∀ x ∈ X.filter (fun z => fA z = fA x₀),
            (1 : ℝ) / (dA x : ℝ) = 1 / ((X.filter (fun z => fA z = fA x₀)).card : ℝ) := by
          intro x hx
          have heq : fA x = fA x₀ := (Finset.mem_filter.mp hx).2
          simp [dA, heq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hne0 : ((X.filter (fun z => fA z = fA x₀)).card : ℝ) ≠ 0 := by
          have hpos : 0 < (X.filter (fun z => fA z = fA x₀)).card :=
            Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, rfl⟩⟩
          exact Nat.cast_ne_zero.mpr hpos.ne'
        field_simp [hne0]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hterm]
    exact_mod_cast Finset.card_le_card (Finset.image_subset_iff.mpr hA)
  have hsum_invB : ∑ x ∈ X, (1 : ℝ) / (dB x : ℝ) ≤ (YB.card : ℝ) := by
    have hfib : ∑ x ∈ X, (1 : ℝ) / (dB x : ℝ) =
        ∑ y ∈ X.image fB, ∑ x ∈ X.filter (fun z => fB z = y), (1 : ℝ) / (dB x : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := X) (t := X.image fB)
        (g := fB) (f := fun x => (1 : ℝ) / (dB x : ℝ))
        (fun x hx => Finset.mem_image_of_mem fB hx)]
    rw [hfib]
    have hterm : ∑ y ∈ X.image fB, ∑ x ∈ X.filter (fun z => fB z = y), (1 : ℝ) / (dB x : ℝ) =
        ((X.image fB).card : ℝ) := by
      have h1 : ∀ y ∈ X.image fB,
          ∑ x ∈ X.filter (fun z => fB z = y), (1 : ℝ) / (dB x : ℝ) = 1 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x₀, hx₀, rfl⟩
        have hconst : ∀ x ∈ X.filter (fun z => fB z = fB x₀),
            (1 : ℝ) / (dB x : ℝ) = 1 / ((X.filter (fun z => fB z = fB x₀)).card : ℝ) := by
          intro x hx
          have heq : fB x = fB x₀ := (Finset.mem_filter.mp hx).2
          simp [dB, heq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hne0 : ((X.filter (fun z => fB z = fB x₀)).card : ℝ) ≠ 0 := by
          have hpos : 0 < (X.filter (fun z => fB z = fB x₀)).card :=
            Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, rfl⟩⟩
          exact Nat.cast_ne_zero.mpr hpos.ne'
        field_simp [hne0]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hterm]
    exact_mod_cast Finset.card_le_card (Finset.image_subset_iff.mpr hB)
  have hcount : ∑ x ∈ X, dA x * dB x =
      ((X ×ˢ (X ×ˢ X)).filter (fun p => fA p.1 = fA p.2.1 ∧ fB p.2.1 = fB p.2.2)).card := by
    have hfib : ((X ×ˢ (X ×ˢ X)).filter (fun p => fA p.1 = fA p.2.1 ∧ fB p.2.1 = fB p.2.2)).card =
        ∑ x₁ ∈ X, (((X ×ˢ (X ×ˢ X)).filter
          (fun p => fA p.1 = fA p.2.1 ∧ fB p.2.1 = fB p.2.2)).filter (fun p => p.2.1 = x₁)).card := by
      refine Finset.card_eq_sum_card_fiberwise (f := fun p : α × α × α => p.2.1)
        (s := (X ×ˢ (X ×ˢ X)).filter (fun p => fA p.1 = fA p.2.1 ∧ fB p.2.1 = fB p.2.2)) (t := X) ?_
      intro p hp
      exact (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1
    rw [hfib]
    refine Finset.sum_congr rfl ?_
    intro x₁ hx₁
    have hbij : (((X ×ˢ (X ×ˢ X)).filter
        (fun p => fA p.1 = fA p.2.1 ∧ fB p.2.1 = fB p.2.2)).filter (fun p => p.2.1 = x₁)) =
        (X.filter (fun z => fA z = fA x₁)).biUnion (fun x₀ =>
          (X.filter (fun z => fB z = fB x₁)).image (fun x₂ => (x₀, x₁, x₂))) := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨ha, hb, hc⟩, hfa, hfb⟩, rfl⟩
        exact ⟨a, ⟨ha, hfa⟩, c, ⟨hc, hfb.symm⟩, rfl⟩
      · rintro ⟨x₀, ⟨hx₀, hfa⟩, x₂, ⟨hx₂, hfb⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, hbc⟩
        rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
        exact ⟨⟨⟨hx₀, hx₁, hx₂⟩, hfa, hfb.symm⟩, rfl⟩
    rw [hbij, Finset.card_biUnion]
    · have hconst : ∀ x₀ ∈ X.filter (fun z => fA z = fA x₁),
          ((X.filter (fun z => fB z = fB x₁)).image (fun x₂ => (x₀, x₁, x₂))).card = dB x₁ := by
        intro x₀ _
        refine Finset.card_image_of_injective _ ?_
        intro z₁ z₂ hz
        exact (Prod.mk.inj (Prod.mk.inj hz).2).2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    · intro x₀ _ x₀' _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨a, b, c⟩ h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨z₁, _, hz₁⟩
      rcases Finset.mem_image.mp h₂ with ⟨z₂, _, hz₂⟩
      exact hne ((Prod.mk.inj (hz₁.trans hz₂.symm)).1)
  let S : ℝ := ∑ x ∈ X, (dA x : ℝ) * (dB x : ℝ)
  have hS_pos : 0 < S := by
    rcases hXne with ⟨x₀, hx₀⟩
    have h0 : 0 < (dA x₀ : ℝ) * (dB x₀ : ℝ) := mul_pos (hdA_pos x₀ hx₀) (hdB_pos x₀ hx₀)
    have hle : (dA x₀ : ℝ) * (dB x₀ : ℝ) ≤ S :=
      Finset.single_le_sum (fun x hx => mul_nonneg (hdA_pos x hx).le (hdB_pos x hx).le) hx₀
    exact lt_of_lt_of_le h0 hle
  let M₁ : ℝ := (YA.card : ℝ)
  let M₂ : ℝ := (YB.card : ℝ)
  have hSMM_pos : 0 < S * M₁ * M₂ := mul_pos (mul_pos hS_pos hYA_pos) hYB_pos
  have hAMGM : ∀ x ∈ X,
      3 * ((S * M₁ * M₂) ^ (-(1 / 3 : ℝ))) ≤
        ((dA x : ℝ) * (dB x : ℝ)) / S + (1 / (dA x : ℝ)) / M₁ + (1 / (dB x : ℝ)) / M₂ := by
    intro x hx
    have hda := hdA_pos x hx
    have hdb := hdB_pos x hx
    let u : ℝ := (((dA x : ℝ) * (dB x : ℝ)) / S) ^ (1 / 3 : ℝ)
    let v : ℝ := ((1 / (dA x : ℝ)) / M₁) ^ (1 / 3 : ℝ)
    let w : ℝ := ((1 / (dB x : ℝ)) / M₂) ^ (1 / 3 : ℝ)
    have hu_nn : 0 ≤ u := Real.rpow_nonneg (div_nonneg (mul_nonneg hda.le hdb.le) hS_pos.le) _
    have hv_nn : 0 ≤ v := Real.rpow_nonneg (div_nonneg (div_nonneg zero_le_one hda.le) hYA_pos.le) _
    have hw_nn : 0 ≤ w := Real.rpow_nonneg (div_nonneg (div_nonneg zero_le_one hdb.le) hYB_pos.le) _
    have hpoly : 3 * (u * v * w) ≤ u ^ 3 + v ^ 3 + w ^ 3 := by
      have hdiff : 0 ≤ (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) := by
        positivity
      nlinarith
    have hu3 : u ^ 3 = ((dA x : ℝ) * (dB x : ℝ)) / S := by
      dsimp [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (mul_nonneg hda.le hdb.le) hS_pos.le)]
      norm_num
    have hv3 : v ^ 3 = (1 / (dA x : ℝ)) / M₁ := by
      dsimp [v, M₁]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (div_nonneg zero_le_one hda.le) hYA_pos.le)]
      norm_num
    have hw3 : w ^ 3 = (1 / (dB x : ℝ)) / M₂ := by
      dsimp [w, M₂]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (div_nonneg zero_le_one hdb.le) hYB_pos.le)]
      norm_num
    have huvw : u * v * w = (S * M₁ * M₂) ^ (-(1 / 3 : ℝ)) := by
      dsimp [u, v, w]
      have h1 : 0 ≤ ((dA x : ℝ) * (dB x : ℝ)) / S := div_nonneg (mul_nonneg hda.le hdb.le) hS_pos.le
      have h2 : 0 ≤ (1 / (dA x : ℝ)) / M₁ := div_nonneg (div_nonneg zero_le_one hda.le) hYA_pos.le
      have h3 : 0 ≤ (1 / (dB x : ℝ)) / M₂ := div_nonneg (div_nonneg zero_le_one hdb.le) hYB_pos.le
      rw [← Real.mul_rpow h1 h2, ← Real.mul_rpow (mul_nonneg h1 h2) h3]
      have hprod : (((dA x : ℝ) * (dB x : ℝ)) / S) * ((1 / (dA x : ℝ)) / M₁) * ((1 / (dB x : ℝ)) / M₂) =
          (S * M₁ * M₂)⁻¹ := by
        field_simp [hda.ne', hdb.ne', hS_pos.ne', hYA_pos.ne', hYB_pos.ne']
      rw [hprod, Real.inv_rpow hSMM_pos.le, ← Real.rpow_neg hSMM_pos.le]
    rw [hu3, hv3, hw3, huvw] at hpoly
    exact hpoly
  have hsum_le : 3 * (X.card : ℝ) * (S * M₁ * M₂) ^ (-(1 / 3 : ℝ)) ≤ 3 := by
    calc 3 * (X.card : ℝ) * (S * M₁ * M₂) ^ (-(1 / 3 : ℝ))
        = ∑ _x ∈ X, 3 * ((S * M₁ * M₂) ^ (-(1 / 3 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ X, (((dA x : ℝ) * (dB x : ℝ)) / S + (1 / (dA x : ℝ)) / M₁ + (1 / (dB x : ℝ)) / M₂) :=
          Finset.sum_le_sum hAMGM
      _ = (∑ x ∈ X, (dA x : ℝ) * (dB x : ℝ)) / S + (∑ x ∈ X, (1 : ℝ) / (dA x : ℝ)) / M₁ +
            (∑ x ∈ X, (1 : ℝ) / (dB x : ℝ)) / M₂ := by
          simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
      _ ≤ 1 + 1 + 1 := by
          have h1 : (∑ x ∈ X, (dA x : ℝ) * (dB x : ℝ)) / S = 1 := div_self hS_pos.ne'
          have h2 : (∑ x ∈ X, (1 : ℝ) / (dA x : ℝ)) / M₁ ≤ 1 := (div_le_one hYA_pos).mpr hsum_invA
          have h3 : (∑ x ∈ X, (1 : ℝ) / (dB x : ℝ)) / M₂ ≤ 1 := (div_le_one hYB_pos).mpr hsum_invB
          linarith
      _ = 3 := by norm_num
  have hpow : (X.card : ℝ) ≤ (S * M₁ * M₂) ^ (1 / 3 : ℝ) := by
    have h1 : (X.card : ℝ) * (S * M₁ * M₂) ^ (-(1 / 3 : ℝ)) ≤ 1 := by linarith
    have hpos : 0 < (S * M₁ * M₂) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.rpow_neg (by positivity)] at h1
    calc (X.card : ℝ) = ((X.card : ℝ) * ((S * M₁ * M₂) ^ (1 / 3 : ℝ))⁻¹) * (S * M₁ * M₂) ^ (1 / 3 : ℝ) := by
          field_simp [hpos.ne']
      _ ≤ 1 * (S * M₁ * M₂) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right h1 hpos.le
      _ = (S * M₁ * M₂) ^ (1 / 3 : ℝ) := one_mul _
  have hcube : (X.card : ℝ) ^ 3 ≤ S * M₁ * M₂ := by
    have hle := pow_le_pow_left₀ (by positivity) hpow 3
    have hrhs : ((S * M₁ * M₂) ^ (1 / 3 : ℝ)) ^ 3 = S * M₁ * M₂ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith [hle, hrhs]
  have hS_eq : S = (((X ×ˢ (X ×ˢ X)).filter (fun p => fA p.1 = fA p.2.1 ∧ fB p.2.1 = fB p.2.2)).card : ℝ) := by
    dsimp [S]
    exact_mod_cast hcount
  rw [hS_eq] at hcube
  dsimp [M₁, M₂] at hcube
  exact_mod_cast hcube

end FiberCounting

section ThreeSlopes

/-- **Katz–Tao Three-Slope Cardinality Bound**:
For every finite arithmetic Kakeya graph $G \subset \mathbb{Q}^2$ (on which $\pi_\infty$ is
injective), $|G|^6 \le |\pi_2(G)|^4 \cdot |\pi_0(G)|^4 \cdot |\pi_1(G)|^3$. -/
theorem katz_tao_three_slope_card_bound (G : Finset (ℚ × ℚ)) (hG : IsArithmeticKakeyaGraph G) :
    G.card ^ 6 ≤
      (G.image (slopeProj 2)).card ^ 4 * (G.image (slopeProj 0)).card ^ 4 *
        (G.image (slopeProj 1)).card ^ 3 := by
  let Y₂ := G.image (slopeProj 2)
  let Y₀ := G.image (slopeProj 0)
  let Y₁ := G.image (slopeProj 1)
  let H := (G ×ˢ G).filter (fun p => slopeProj 2 p.1 = slopeProj 2 p.2)
  have hH_ge : G.card ^ 2 ≤ H.card * Y₂.card :=
    card_fiber_pairs_ge G Y₂ (slopeProj 2) (fun p hp => Finset.mem_image_of_mem _ hp)
  let fA : (ℚ × ℚ) × (ℚ × ℚ) → ℚ × ℚ := fun p => (slopeProj 0 p.1, slopeProj 0 p.2)
  let fB : (ℚ × ℚ) × (ℚ × ℚ) → ℚ × ℚ := fun p => (slopeProj 1 p.1, slopeProj 0 p.2)
  let C := (H ×ˢ (H ×ˢ H)).filter (fun t => fA t.1 = fA t.2.1 ∧ fB t.2.1 = fB t.2.2)
  have hC_ge : H.card ^ 3 ≤ C.card * (Y₀ ×ˢ Y₀).card * (Y₁ ×ˢ Y₀).card := by
    refine card_fiber_two_step_ge H (Y₀ ×ˢ Y₀) (Y₁ ×ˢ Y₀) fA fB ?_ ?_
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).1
      have hp1 := (Finset.mem_product.mp hp').1
      have hp2 := (Finset.mem_product.mp hp').2
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp1, Finset.mem_image_of_mem _ hp2⟩
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).1
      have hp1 := (Finset.mem_product.mp hp').1
      have hp2 := (Finset.mem_product.mp hp').2
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp1, Finset.mem_image_of_mem _ hp2⟩
  let Rmap : ((ℚ × ℚ) × (ℚ × ℚ)) × (((ℚ × ℚ) × (ℚ × ℚ)) × ((ℚ × ℚ) × (ℚ × ℚ))) →
      ℚ × ℚ × ℚ × ℚ :=
    fun t => (slopeProj 2 t.2.1.1, slopeProj 1 t.1.2, slopeProj 1 t.1.1, slopeProj 0 t.2.2.1)
  have hR_inj : Set.InjOn Rmap (C : Set _) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    have ht₁' := Finset.mem_coe.mp ht₁
    have ht₂' := Finset.mem_coe.mp ht₂
    have h_infty_eq : ∀ u v : ℚ × ℚ, u ∈ G → v ∈ G → inftyProj u = inftyProj v → u = v :=
      fun u v hu hv heq => hG hu hv heq
    have extract_tuple : ∀ t ∈ C,
        t.1.1 ∈ G ∧ t.1.2 ∈ G ∧ t.2.1.1 ∈ G ∧ t.2.1.2 ∈ G ∧ t.2.2.1 ∈ G ∧ t.2.2.2 ∈ G ∧
        slopeProj 2 t.1.1 = slopeProj 2 t.1.2 ∧
        slopeProj 2 t.2.1.1 = slopeProj 2 t.2.1.2 ∧
        slopeProj 2 t.2.2.1 = slopeProj 2 t.2.2.2 ∧
        slopeProj 0 t.1.1 = slopeProj 0 t.2.1.1 ∧
        slopeProj 0 t.1.2 = slopeProj 0 t.2.1.2 ∧
        slopeProj 1 t.2.1.1 = slopeProj 1 t.2.2.1 ∧
        slopeProj 0 t.2.1.2 = slopeProj 0 t.2.2.2 := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htprod, hfA, hfB⟩
      rcases Finset.mem_product.mp htprod with ⟨ht1, ht23⟩
      rcases Finset.mem_product.mp ht23 with ⟨ht2, ht3⟩
      rcases Finset.mem_filter.mp ht1 with ⟨ht1p, he1⟩
      rcases Finset.mem_filter.mp ht2 with ⟨ht2p, he2⟩
      rcases Finset.mem_filter.mp ht3 with ⟨ht3p, he3⟩
      rcases Finset.mem_product.mp ht1p with ⟨hg4, hg3⟩
      rcases Finset.mem_product.mp ht2p with ⟨hg1, hg2⟩
      rcases Finset.mem_product.mp ht3p with ⟨hg6, hg5⟩
      exact ⟨hg4, hg3, hg1, hg2, hg6, hg5, he1, he2, he3,
        (Prod.mk.inj hfA).1, (Prod.mk.inj hfA).2, (Prod.mk.inj hfB).1, (Prod.mk.inj hfB).2⟩
    rcases extract_tuple t₁ ht₁' with
      ⟨g4_1, g3_1, g1_1, g2_1, g6_1, g5_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e7_1⟩
    rcases extract_tuple t₂ ht₂' with
      ⟨g4_2, g3_2, g1_2, g2_2, g6_2, g5_2, e1_2, e2_2, e3_2, e4_2, e5_2, e6_2, e7_2⟩
    have key_id : ∀ (g4 g3 g1 g2 g6 g5 : ℚ × ℚ),
        slopeProj 2 g4 = slopeProj 2 g3 →
        slopeProj 2 g1 = slopeProj 2 g2 →
        slopeProj 2 g6 = slopeProj 2 g5 →
        slopeProj 0 g4 = slopeProj 0 g1 →
        slopeProj 0 g3 = slopeProj 0 g2 →
        slopeProj 1 g1 = slopeProj 1 g6 →
        slopeProj 0 g2 = slopeProj 0 g5 →
        2 * inftyProj g5 =
          slopeProj 2 g1 - slopeProj 0 g6 + 2 * slopeProj 1 g4 - 2 * slopeProj 1 g3 := by
      intro g4 g3 g1 g2 g6 g5 h1 _ h3 h4 h5 h6 h7
      dsimp [slopeProj, inftyProj] at *
      linear_combination -h1 - h4 + h5 - 2 * h6 - h3 + h7
    have hR1 : slopeProj 2 t₁.2.1.1 = slopeProj 2 t₂.2.1.1 := (Prod.mk.inj hEq).1
    have hR2 : slopeProj 1 t₁.1.2 = slopeProj 1 t₂.1.2 := (Prod.mk.inj (Prod.mk.inj hEq).2).1
    have hR3 : slopeProj 1 t₁.1.1 = slopeProj 1 t₂.1.1 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).1
    have hR4 : slopeProj 0 t₁.2.2.1 = slopeProj 0 t₂.2.2.1 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).2
    have h5_infty : inftyProj t₁.2.2.2 = inftyProj t₂.2.2.2 := by
      have k1 := key_id t₁.1.1 t₁.1.2 t₁.2.1.1 t₁.2.1.2 t₁.2.2.1 t₁.2.2.2
        e1_1 e2_1 e3_1 e4_1 e5_1 e6_1 e7_1
      have k2 := key_id t₂.1.1 t₂.1.2 t₂.2.1.1 t₂.2.1.2 t₂.2.2.1 t₂.2.2.2
        e1_2 e2_2 e3_2 e4_2 e5_2 e6_2 e7_2
      linarith [hR1, hR2, hR3, hR4]
    have hg5 : t₁.2.2.2 = t₂.2.2.2 := h_infty_eq _ _ g5_1 g5_2 h5_infty
    have h0_2 : slopeProj 0 t₁.2.1.2 = slopeProj 0 t₂.2.1.2 := by
      rw [e7_1, e7_2, hg5]
    have h0_3 : slopeProj 0 t₁.1.2 = slopeProj 0 t₂.1.2 := by
      rw [e5_1, e5_2, h0_2]
    have hg3 : t₁.1.2 = t₂.1.2 := by
      have hinf : inftyProj t₁.1.2 = inftyProj t₂.1.2 := by
        dsimp [slopeProj, inftyProj] at *
        linarith
      exact h_infty_eq _ _ g3_1 g3_2 hinf
    have hg4 : t₁.1.1 = t₂.1.1 := by
      have h2_4 : slopeProj 2 t₁.1.1 = slopeProj 2 t₂.1.1 := by rw [e1_1, e1_2, hg3]
      have hinf : inftyProj t₁.1.1 = inftyProj t₂.1.1 := by
        dsimp [slopeProj, inftyProj] at *
        linarith
      exact h_infty_eq _ _ g4_1 g4_2 hinf
    have hg1 : t₁.2.1.1 = t₂.2.1.1 := by
      have h0_1 : slopeProj 0 t₁.2.1.1 = slopeProj 0 t₂.2.1.1 := by rw [← e4_1, ← e4_2, hg4]
      have hinf : inftyProj t₁.2.1.1 = inftyProj t₂.2.1.1 := by
        dsimp [slopeProj, inftyProj] at *
        linarith
      exact h_infty_eq _ _ g1_1 g1_2 hinf
    have hg2 : t₁.2.1.2 = t₂.2.1.2 := by
      have h2_2 : slopeProj 2 t₁.2.1.2 = slopeProj 2 t₂.2.1.2 := by rw [← e2_1, ← e2_2, hg1]
      have hinf : inftyProj t₁.2.1.2 = inftyProj t₂.2.1.2 := by
        dsimp [slopeProj, inftyProj] at *
        linarith
      exact h_infty_eq _ _ g2_1 g2_2 hinf
    have hg6 : t₁.2.2.1 = t₂.2.2.1 := by
      have h2_6 : slopeProj 2 t₁.2.2.1 = slopeProj 2 t₂.2.2.1 := by rw [e3_1, e3_2, hg5]
      have hinf : inftyProj t₁.2.2.1 = inftyProj t₂.2.2.1 := by
        dsimp [slopeProj, inftyProj] at *
        linarith
      exact h_infty_eq _ _ g6_1 g6_2 hinf
    ext <;> simp [hg4, hg3, hg1, hg2, hg6, hg5]
  have hC_le : C.card ≤ Y₂.card * Y₁.card * Y₁.card * Y₀.card := by
    have hsub : C.image Rmap ⊆ Y₂ ×ˢ (Y₁ ×ˢ (Y₁ ×ˢ Y₀)) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
      rcases Finset.mem_filter.mp ht with ⟨htprod, _, _⟩
      rcases Finset.mem_product.mp htprod with ⟨ht1, ht23⟩
      rcases Finset.mem_product.mp ht23 with ⟨ht2, ht3⟩
      have hg4 := (Finset.mem_product.mp (Finset.mem_filter.mp ht1).1).1
      have hg3 := (Finset.mem_product.mp (Finset.mem_filter.mp ht1).1).2
      have hg1 := (Finset.mem_product.mp (Finset.mem_filter.mp ht2).1).1
      have hg6 := (Finset.mem_product.mp (Finset.mem_filter.mp ht3).1).1
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hg1,
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hg3,
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hg4, Finset.mem_image_of_mem _ hg6⟩⟩⟩
    calc C.card = (C.image Rmap).card := (Finset.card_image_of_injOn hR_inj).symm
      _ ≤ (Y₂ ×ˢ (Y₁ ×ˢ (Y₁ ×ˢ Y₀))).card := Finset.card_le_card hsub
      _ = Y₂.card * Y₁.card * Y₁.card * Y₀.card := by
        simp only [Finset.card_product]; ring
  calc G.card ^ 6 = (G.card ^ 2) ^ 3 := by ring
    _ ≤ (H.card * Y₂.card) ^ 3 := Nat.pow_le_pow_left hH_ge 3
    _ = H.card ^ 3 * Y₂.card ^ 3 := by ring
    _ ≤ (C.card * (Y₀ ×ˢ Y₀).card * (Y₁ ×ˢ Y₀).card) * Y₂.card ^ 3 :=
        Nat.mul_le_mul_right _ hC_ge
    _ ≤ ((Y₂.card * Y₁.card * Y₁.card * Y₀.card) * (Y₀.card * Y₀.card) * (Y₁.card * Y₀.card)) *
          Y₂.card ^ 3 := by
        simp only [Finset.card_product]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC_le))
    _ = Y₂.card ^ 4 * Y₀.card ^ 4 * Y₁.card ^ 3 := by ring

/-- **Katz–Tao Three-Slope Exponent**: $\kappa(\{0, 1, 2\}) \le 11/6$. -/
theorem admitsSlopeExponent_three_slopes :
    AdmitsSlopeExponent {0, 1, 2} (11 / 6) := by
  refine ⟨⟨0, Finset.mem_insert_self 0 _⟩, 1, one_pos, ?_⟩
  intro G hG hGne
  let n₀ := (G.image (slopeProj 0)).card
  let n₁ := (G.image (slopeProj 1)).card
  let n₂ := (G.image (slopeProj 2)).card
  let M := max n₀ (max n₁ n₂)
  have hbd : G.card ^ 6 ≤ M ^ 11 := by
    calc G.card ^ 6 ≤ n₂ ^ 4 * n₀ ^ 4 * n₁ ^ 3 := katz_tao_three_slope_card_bound G hG
      _ ≤ M ^ 4 * M ^ 4 * M ^ 3 := by
        gcongr
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
      _ = M ^ 11 := by ring
  have hbdR : (G.card : ℝ) ^ (6 : ℝ) ≤ (M : ℝ) ^ (11 : ℝ) := by
    exact_mod_cast hbd
  have hcardR : (G.card : ℝ) ≤ (M : ℝ) ^ (11 / 6 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hbdR (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have hlhs : ((G.card : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) = (G.card : ℝ) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    have hrhs : ((M : ℝ) ^ (11 : ℝ)) ^ (1 / 6 : ℝ) = (M : ℝ) ^ (11 / 6 : ℝ) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    linarith [hpow, hlhs, hrhs]
  have hM : M = n₀ ∨ M = n₁ ∨ M = n₂ := by
    rcases le_total n₁ n₂ with h₁₂ | h₁₂
    · have hmax : max n₁ n₂ = n₂ := max_eq_right h₁₂
      rcases le_total n₀ n₂ with h₀₂ | h₀₂
      · right; right; simp [M, hmax, max_eq_right h₀₂]
      · left; simp [M, hmax, max_eq_left h₀₂]
    · have hmax : max n₁ n₂ = n₁ := max_eq_left h₁₂
      rcases le_total n₀ n₁ with h₀₁ | h₀₁
      · right; left; simp [M, hmax, max_eq_right h₀₁]
      · left; simp [M, hmax, max_eq_left h₀₁]
  rcases hM with hM | hM | hM
  · refine ⟨0, by simp, ?_⟩
    change (G.card : ℝ) ≤ 1 * (n₀ : ℝ) ^ (11 / 6 : ℝ)
    rw [← hM]; simpa [one_mul] using hcardR
  · refine ⟨1, by simp, ?_⟩
    change (G.card : ℝ) ≤ 1 * (n₁ : ℝ) ^ (11 / 6 : ℝ)
    rw [← hM]; simpa [one_mul] using hcardR
  · refine ⟨2, by simp, ?_⟩
    change (G.card : ℝ) ≤ 1 * (n₂ : ℝ) ^ (11 / 6 : ℝ)
    rw [← hM]; simpa [one_mul] using hcardR

end ThreeSlopes

section FourSlopes

/-- **Katz–Tao Four-Slope Cardinality Bound**:
For every finite arithmetic Kakeya graph $G \subset \mathbb{Q}^2$ (on which $\pi_\infty$ is
injective), $|G|^4 \le |\pi_6(G)|^2 \cdot |\pi_2(G)| \cdot |\pi_3(G)|^2 \cdot |\pi_0(G)|^2$. -/
theorem katz_tao_four_slope_card_bound (G : Finset (ℚ × ℚ)) (hG : IsArithmeticKakeyaGraph G) :
    G.card ^ 4 ≤
      (G.image (slopeProj 6)).card ^ 2 * (G.image (slopeProj 2)).card *
        (G.image (slopeProj 3)).card ^ 2 * (G.image (slopeProj 0)).card ^ 2 := by
  let Y₆ := G.image (slopeProj 6)
  let Y₂ := G.image (slopeProj 2)
  let Y₃ := G.image (slopeProj 3)
  let Y₀ := G.image (slopeProj 0)
  let H := (G ×ˢ G).filter (fun p => slopeProj 6 p.1 = slopeProj 6 p.2)
  have hH_ge : G.card ^ 2 ≤ H.card * Y₆.card :=
    card_fiber_pairs_ge G Y₆ (slopeProj 6) (fun p hp => Finset.mem_image_of_mem _ hp)
  let f : (ℚ × ℚ) × (ℚ × ℚ) → ℚ × ℚ := fun p => (slopeProj 2 p.1, slopeProj 0 p.2)
  let C := (H ×ˢ H).filter (fun t => f t.1 = f t.2)
  have hC_ge : H.card ^ 2 ≤ C.card * (Y₂ ×ˢ Y₀).card := by
    refine card_fiber_pairs_ge H (Y₂ ×ˢ Y₀) f ?_
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).1
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_product.mp hp').1,
       Finset.mem_image_of_mem _ (Finset.mem_product.mp hp').2⟩
  let Rmap : ((ℚ × ℚ) × (ℚ × ℚ)) × ((ℚ × ℚ) × (ℚ × ℚ)) → ℚ × ℚ × ℚ :=
    fun t => (slopeProj 3 t.1.1, slopeProj 3 t.1.2, slopeProj 0 t.2.1)
  have hR_inj : Set.InjOn Rmap (C : Set _) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    have ht₁' := Finset.mem_coe.mp ht₁
    have ht₂' := Finset.mem_coe.mp ht₂
    have extract_quad : ∀ t ∈ C,
        t.1.1 ∈ G ∧ t.1.2 ∈ G ∧ t.2.1 ∈ G ∧ t.2.2 ∈ G ∧
        slopeProj 6 t.1.1 = slopeProj 6 t.1.2 ∧
        slopeProj 6 t.2.1 = slopeProj 6 t.2.2 ∧
        slopeProj 2 t.1.1 = slopeProj 2 t.2.1 ∧
        slopeProj 0 t.1.2 = slopeProj 0 t.2.2 := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htp, hf⟩
      rcases Finset.mem_product.mp htp with ⟨ht1, ht2⟩
      rcases Finset.mem_filter.mp ht1 with ⟨ht1p, he1⟩
      rcases Finset.mem_filter.mp ht2 with ⟨ht2p, he2⟩
      rcases Finset.mem_product.mp ht1p with ⟨hg1, hg2⟩
      rcases Finset.mem_product.mp ht2p with ⟨hg4, hg3⟩
      exact ⟨hg1, hg2, hg4, hg3, he1, he2, (Prod.mk.inj hf).1, (Prod.mk.inj hf).2⟩
    rcases extract_quad t₁ ht₁' with ⟨g1_1, g2_1, g4_1, g3_1, e1_1, e2_1, e3_1, e4_1⟩
    rcases extract_quad t₂ ht₂' with ⟨g1_2, g2_2, g4_2, g3_2, e1_2, e2_2, e3_2, e4_2⟩
    have key_id : ∀ (g1 g2 g4 g3 : ℚ × ℚ),
        slopeProj 6 g1 = slopeProj 6 g2 →
        slopeProj 6 g4 = slopeProj 6 g3 →
        slopeProj 2 g1 = slopeProj 2 g4 →
        slopeProj 0 g2 = slopeProj 0 g3 →
        6 * inftyProj g3 =
          4 * slopeProj 3 g1 - 2 * slopeProj 3 g2 - 2 * slopeProj 0 g4 := by
      intro g1 g2 g4 g3 h1 h2 h3 h4
      dsimp [slopeProj, inftyProj] at *
      linear_combination -h2 - 3 * h3 - h1 + h4
    have hR1 : slopeProj 3 t₁.1.1 = slopeProj 3 t₂.1.1 := (Prod.mk.inj hEq).1
    have hR2 : slopeProj 3 t₁.1.2 = slopeProj 3 t₂.1.2 := (Prod.mk.inj (Prod.mk.inj hEq).2).1
    have hR3 : slopeProj 0 t₁.2.1 = slopeProj 0 t₂.2.1 := (Prod.mk.inj (Prod.mk.inj hEq).2).2
    have hg3_infty : inftyProj t₁.2.2 = inftyProj t₂.2.2 := by
      have k1 := key_id t₁.1.1 t₁.1.2 t₁.2.1 t₁.2.2 e1_1 e2_1 e3_1 e4_1
      have k2 := key_id t₂.1.1 t₂.1.2 t₂.2.1 t₂.2.2 e1_2 e2_2 e3_2 e4_2
      linarith [hR1, hR2, hR3]
    have hg3 : t₁.2.2 = t₂.2.2 := hG g3_1 g3_2 hg3_infty
    have hg4 : t₁.2.1 = t₂.2.1 := by
      have h6_4 : slopeProj 6 t₁.2.1 = slopeProj 6 t₂.2.1 := by rw [e2_1, e2_2, hg3]
      have hinf : inftyProj t₁.2.1 = inftyProj t₂.2.1 := by
        dsimp [slopeProj, inftyProj] at *
        linarith
      exact hG g4_1 g4_2 hinf
    have hg1 : t₁.1.1 = t₂.1.1 := by
      have h2_1 : slopeProj 2 t₁.1.1 = slopeProj 2 t₂.1.1 := by rw [e3_1, e3_2, hg4]
      have hinf : inftyProj t₁.1.1 = inftyProj t₂.1.1 := by
        dsimp [slopeProj, inftyProj] at *
        linarith
      exact hG g1_1 g1_2 hinf
    have hg2 : t₁.1.2 = t₂.1.2 := by
      have h6_2 : slopeProj 6 t₁.1.2 = slopeProj 6 t₂.1.2 := by rw [← e1_1, ← e1_2, hg1]
      have hinf : inftyProj t₁.1.2 = inftyProj t₂.1.2 := by
        dsimp [slopeProj, inftyProj] at *
        linarith
      exact hG g2_1 g2_2 hinf
    ext <;> simp [hg1, hg2, hg4, hg3]
  have hC_le : C.card ≤ Y₃.card * Y₃.card * Y₀.card := by
    have hsub : C.image Rmap ⊆ Y₃ ×ˢ (Y₃ ×ˢ Y₀) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
      rcases Finset.mem_filter.mp ht with ⟨htp, _⟩
      rcases Finset.mem_product.mp htp with ⟨ht1, ht2⟩
      have hg1 := (Finset.mem_product.mp (Finset.mem_filter.mp ht1).1).1
      have hg2 := (Finset.mem_product.mp (Finset.mem_filter.mp ht1).1).2
      have hg4 := (Finset.mem_product.mp (Finset.mem_filter.mp ht2).1).1
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hg1,
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hg2, Finset.mem_image_of_mem _ hg4⟩⟩
    calc C.card = (C.image Rmap).card := (Finset.card_image_of_injOn hR_inj).symm
      _ ≤ (Y₃ ×ˢ (Y₃ ×ˢ Y₀)).card := Finset.card_le_card hsub
      _ = Y₃.card * Y₃.card * Y₀.card := by simp only [Finset.card_product]; ring
  calc G.card ^ 4 = (G.card ^ 2) ^ 2 := by ring
    _ ≤ (H.card * Y₆.card) ^ 2 := Nat.pow_le_pow_left hH_ge 2
    _ = H.card ^ 2 * Y₆.card ^ 2 := by ring
    _ ≤ (C.card * (Y₂ ×ˢ Y₀).card) * Y₆.card ^ 2 := Nat.mul_le_mul_right _ hC_ge
    _ ≤ ((Y₃.card * Y₃.card * Y₀.card) * (Y₂.card * Y₀.card)) * Y₆.card ^ 2 := by
        simp only [Finset.card_product]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC_le)
    _ = Y₆.card ^ 2 * Y₂.card * Y₃.card ^ 2 * Y₀.card ^ 2 := by ring

/-- **Katz–Tao Four-Slope Exponent**: $\kappa(\{0, 2, 3, 6\}) \le 7/4$. -/
theorem admitsSlopeExponent_four_slopes_zero_two_three_six :
    AdmitsSlopeExponent {0, 2, 3, 6} (7 / 4) := by
  refine ⟨⟨0, Finset.mem_insert_self 0 _⟩, 1, one_pos, ?_⟩
  intro G hG hGne
  let n₀ := (G.image (slopeProj 0)).card
  let n₂ := (G.image (slopeProj 2)).card
  let n₃ := (G.image (slopeProj 3)).card
  let n₆ := (G.image (slopeProj 6)).card
  let M := max n₀ (max n₂ (max n₃ n₆))
  have hbd : G.card ^ 4 ≤ M ^ 7 := by
    calc G.card ^ 4 ≤ n₆ ^ 2 * n₂ * n₃ ^ 2 * n₀ ^ 2 := katz_tao_four_slope_card_bound G hG
      _ ≤ M ^ 2 * M * M ^ 2 * M ^ 2 := by
        gcongr
        · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
        · exact le_max_left _ _
      _ = M ^ 7 := by ring
  have hbdR : (G.card : ℝ) ^ (4 : ℝ) ≤ (M : ℝ) ^ (7 : ℝ) := by exact_mod_cast hbd
  have hcardR : (G.card : ℝ) ≤ (M : ℝ) ^ (7 / 4 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hbdR (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hlhs : ((G.card : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = (G.card : ℝ) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    have hrhs : ((M : ℝ) ^ (7 : ℝ)) ^ (1 / 4 : ℝ) = (M : ℝ) ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    linarith [hpow, hlhs, hrhs]
  have hM : M = n₀ ∨ M = n₂ ∨ M = n₃ ∨ M = n₆ := by
    rcases le_total n₃ n₆ with h₃₆ | h₃₆
    · have hmax₃₆ : max n₃ n₆ = n₆ := max_eq_right h₃₆
      rcases le_total n₂ n₆ with h₂₆ | h₂₆
      · have hmax₂ : max n₂ (max n₃ n₆) = n₆ := by rw [hmax₃₆, max_eq_right h₂₆]
        rcases le_total n₀ n₆ with h₀₆ | h₀₆
        · right; right; right; simp [M, hmax₂, max_eq_right h₀₆]
        · left; simp [M, hmax₂, max_eq_left h₀₆]
      · have hmax₂ : max n₂ (max n₃ n₆) = n₂ := by rw [hmax₃₆, max_eq_left h₂₆]
        rcases le_total n₀ n₂ with h₀₂ | h₀₂
        · right; left; simp [M, hmax₂, max_eq_right h₀₂]
        · left; simp [M, hmax₂, max_eq_left h₀₂]
    · have hmax₃₆ : max n₃ n₆ = n₃ := max_eq_left h₃₆
      rcases le_total n₂ n₃ with h₂₃ | h₂₃
      · have hmax₂ : max n₂ (max n₃ n₆) = n₃ := by rw [hmax₃₆, max_eq_right h₂₃]
        rcases le_total n₀ n₃ with h₀₃ | h₀₃
        · right; right; left; simp [M, hmax₂, max_eq_right h₀₃]
        · left; simp [M, hmax₂, max_eq_left h₀₃]
      · have hmax₂ : max n₂ (max n₃ n₆) = n₂ := by rw [hmax₃₆, max_eq_left h₂₃]
        rcases le_total n₀ n₂ with h₀₂ | h₀₂
        · right; left; simp [M, hmax₂, max_eq_right h₀₂]
        · left; simp [M, hmax₂, max_eq_left h₀₂]
  rcases hM with hM | hM | hM | hM
  · refine ⟨0, by simp, ?_⟩
    change (G.card : ℝ) ≤ 1 * (n₀ : ℝ) ^ (7 / 4 : ℝ)
    rw [← hM]; simpa [one_mul] using hcardR
  · refine ⟨2, by simp, ?_⟩
    change (G.card : ℝ) ≤ 1 * (n₂ : ℝ) ^ (7 / 4 : ℝ)
    rw [← hM]; simpa [one_mul] using hcardR
  · refine ⟨3, by simp, ?_⟩
    change (G.card : ℝ) ≤ 1 * (n₃ : ℝ) ^ (7 / 4 : ℝ)
    rw [← hM]; simpa [one_mul] using hcardR
  · refine ⟨6, by simp, ?_⟩
    change (G.card : ℝ) ≤ 1 * (n₆ : ℝ) ^ (7 / 4 : ℝ)
    rw [← hM]; simpa [one_mul] using hcardR

/-- **Katz–Tao Four-Slope Exponent (Canonical Form)**: $\kappa(\{0, 3, 4, 6\}) \le 7/4$,
obtained from $\{0, 2, 3, 6\}$ by the affine reflection $t \mapsto 6 - t$. -/
theorem admitsSlopeExponent_four_slopes :
    AdmitsSlopeExponent {0, 3, 4, 6} (7 / 4) := by
  have h := admitsSlopeExponent_affine (a := -1) (c := 6) (by norm_num)
    admitsSlopeExponent_four_slopes_zero_two_three_six
  have himg : ({0, 2, 3, 6} : Finset ℚ).image (fun t => (-1 : ℚ) * t + 6) = {0, 3, 4, 6} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, rfl | rfl | rfl | rfl, rfl⟩ <;> norm_num
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨6, Or.inr (Or.inr (Or.inr rfl)), by norm_num⟩
      · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩
      · exact ⟨2, Or.inr (Or.inl rfl), by norm_num⟩
      · exact ⟨0, Or.inl rfl, by norm_num⟩
  rwa [himg] at h

end FourSlopes

end TruthMines.ArithmeticKakeyaConjecture
