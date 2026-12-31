module

public import TruthMines.Results.SymplecticSpinor.Statement
import TruthMines.Results.SymplecticSpinor.SpinorMargin
import TruthMines.Results.SymmetricTensor.Sample

/-! # Effective zero exclusion against symplectic spinor parameters -/

noncomputable section

namespace TruthMines.Results.SymplecticSpinor

open Filter Topology TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk SymmetricTensor

public theorem symplecticSpinor : Claim.symplecticSpinor := by
  intro ι m L μ a s₁ s₂ z f hm hL hsys h hh hh' hz
  obtain ⟨hw, hs, hzsq, hf, hQ, hU, hW⟩ := hsys
  let u := 1 / (100000000000 * L)
  let ε := 1 / 1000000000 / ((m : ℝ) + 1)
  have hl : 0 < L := by linarith
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have huL : u * L = 1 / 100000000000 := by unfold u; field_simp
  have he : 10 * u * L < 1 / 1000000000 := by linarith
  have he' : 10 * u * (L / ((m : ℝ) + 1)) < ε := by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right he (by positivity)
  have hep : 0 ≤ ε := by unfold ε; positivity
  have size : ((m : ℝ) + 1) * ε = 1 / 1000000000 := mul_div_cancel₀ _ (by positivity)
  let w := fun j => u * μ u j
  have h1 : ∀ᶠ s in atTop, Upper14 (sample w s) m a ε :=
    simultaneous (fun i hi => sample_bound (hU i hi) (by positivity) hu hu' he')
  have h2 : ∀ᶠ s in atTop, MixedSpinor (sample w s) m a s₁ s₂ ε := by
    unfold MixedSpinor
    apply simultaneous
    intro i hi
    simpa only [zero_add, w] using sample_bound (hW i hi) (by positivity) hu hu' he'
  have h3 := sample_bound hQ hl hu hu' he
  have h4 := sample_zero hf hL hu hu' huL hh hh' hz
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := (h1.and (h2.and (h3.and h4))).exists
  exact incompatible_spinor h₁ hep size
    (sample_positive (fun j => mul_nonneg hu.le (hw u hu hu' j)) s)
    hm h₂ hs hzsq h₃ h₄

private lemma symplectic_factor_nonneg {s₁ s₂ lam : ℝ}
    (hs₁ : |s₁| ≤ 2) (hs₂ : |s₂| ≤ 2) (hlam : |lam| ≤ 1) :
    0 ≤ 3 + 2 * (lam * (s₁ + s₂)) + (1 + s₁ * s₂) := by
  obtain ⟨h1l, h1u⟩ := abs_le.mp hs₁
  obtain ⟨h2l, h2u⟩ := abs_le.mp hs₂
  obtain ⟨hll, hlu⟩ := abs_le.mp hlam
  have hp : 0 ≤ (1 + lam) * ((2 + s₁) * (2 + s₂)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have hm : 0 ≤ (1 - lam) * ((2 - s₁) * (2 - s₂)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  linarith

private lemma adjoint_quartic_nonneg (a : ℝ) :
    0 ≤ 13 + 21 * V a 2 + 9 * V a 4 := by
  have h : 13 + 21 * V a 2 + 9 * V a 4 = (3 * a ^ 2 - 1) ^ 2 := by
    simp [V]
    ring
  rw [h]
  exact sq_nonneg _

private lemma adjoint_pointwise {ι : Type} {a s₁ s₂ lam z₀ z₁ z₂ : ι → ℝ}
    (hs : ∀ j, |s₁ j| ≤ 2 ∧ |s₂ j| ≤ 2)
    (hlam : ∀ j, |lam j| ≤ 1)
    (hz : ∀ j, z₀ j = lam j * spinor s₁ s₂ j ∧
               z₁ j = lam j * U a 1 j * spinor s₁ s₂ j ∧
               z₂ j = lam j * U a 2 j * spinor s₁ s₂ j) (j : ι) :
    0 ≤ 39 * (1 : ι → ℝ) j + 63 * U a 1 j + 27 * U a 2 j +
        26 * z₀ j + 42 * z₁ j + 18 * z₂ j +
        13 * exterior s₁ s₂ j +
        21 * (exterior s₁ s₂ * U a 1) j +
        9 * (exterior s₁ s₂ * U a 2) j := by
  have hf₁ := symplectic_factor_nonneg (hs j).1 (hs j).2 (hlam j)
  have hf₂ := adjoint_quartic_nonneg (a j)
  have hprod := mul_nonneg hf₁ hf₂
  obtain ⟨hz₀, hz₁, hz₂⟩ := hz j
  simp only [Pi.one_apply, Pi.mul_apply]
  unfold U spinor exterior at *
  simp only [Nat.mul_one] at *
  rw [hz₀, hz₁, hz₂]
  linarith [show (3 + 2 * (lam j * (s₁ j + s₂ j)) + (1 + s₁ j * s₂ j)) *
      (13 + 21 * V (a j) 2 + 9 * V (a j) (2 * 2)) =
    39 * 1 + 63 * V (a j) 2 + 27 * V (a j) (2 * 2) +
    26 * (lam j * (s₁ j + s₂ j)) + 42 * (lam j * V (a j) 2 * (s₁ j + s₂ j)) +
    18 * (lam j * V (a j) (2 * 2) * (s₁ j + s₂ j)) +
    13 * (1 + s₁ j * s₂ j) + 21 * ((1 + s₁ j * s₂ j) * V (a j) 2) +
    9 * ((1 + s₁ j * s₂ j) * V (a j) (2 * 2)) by ring]

private lemma sample_zero_general {ι : Type} {μ : ℝ → ι → ℝ} {L u h : ℝ}
    {Y : ι → ℝ} {f : ℂ → ℂ} (hf : Represents L μ Y 0 f) (hL : 0 < L)
    (hu : 0 < u) (hu' : u ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ u / 1000)
    (huL : 10 * u * L ≤ 1 / 1000) (hz : f (-(h : ℂ)) = 0) :
    ∀ᶠ s in atTop, sample (fun j => u * μ u j) s Y ≤ -(997 / 1000) := by
  have hs : HasSum (fun j => (u * μ u j) * Y j)
      (u * (0 / u - (deriv f (u : ℂ) / f u).re)) :=
    ((hf.2 u hu hu').mul_left u).congr_fun (fun j => mul_assoc _ _ _)
  have ht : Tendsto (fun s => sample (fun j => u * μ u j) s Y) atTop
      (𝓝 (u * (0 / u - (deriv f (u : ℂ) / f u).re))) := hs
  have hh1 : h ≤ 1 := by linarith
  have hzero := zero_estimate hf.1 hL hu hu' hh hh1 hz
  have hd : 999 / 1000 ≤ u * (1 / (u + h)) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    linarith
  have hres : u * (0 / u - (deriv f (u : ℂ) / f u).re) < -(997 / 1000) := by
    rw [zero_div]
    linarith [mul_le_mul_of_nonneg_left hzero hu.le]
  exact (ht.eventually_lt_const hres).mono (fun _ hx => hx.le)

public theorem adjointSpinor : Claim.adjointSpinor := by
  intro ι L μ a s₁ s₂ lam z₀ z₁ z₂ f hL hsys h hh hh' hzero
  obtain ⟨hμ, hs, hlam, hz, hf, hc1, hu1, hu2, hz0, hz2, hw0, hw1, hw2⟩ := hsys
  let u := 1 / (10 ^ 7 * L)
  let ε : ℝ := 1 / 10 ^ 5
  have hl : 0 < L := by linarith
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have huL : u * L = 1 / 10 ^ 7 := by unfold u; field_simp
  have he : 10 * u * L < ε := by unfold ε; linarith
  have hsmall : h ≤ u / 1000 := by
    apply le_of_mul_le_mul_right _ hl
    rw [le_div_iff₀ (by positivity)] at hh'
    have : u / 1000 * L = u * L / 1000 := by ring
    linarith
  let w := fun j => u * μ u j
  have b1 := sample_bound hc1 hl hu hu' he
  have bu1 := sample_bound hu1 hl hu hu' he
  have bu2 := sample_bound hu2 hl hu hu' he
  have bz0 := sample_bound hz0 hl hu hu' he
  have bz2 := sample_bound hz2 hl hu hu' he
  have bw0 := sample_bound hw0 hl hu hu' he
  have bw1 := sample_bound hw1 hl hu hu' he
  have bw2 := sample_bound hw2 hl hu hu' he
  have bz1 := sample_zero_general hf hl hu hu' hh hsmall (by linarith) hzero
  obtain ⟨s, hb1, hbu1, hbu2, hbz0, hbz2, hbw0, hbw1, hbw2, hbz1⟩ :=
    (b1.and (bu1.and (bu2.and (bz0.and (bz2.and (bw0.and (bw1.and (bw2.and bz1)))))))).exists
  let E := sample w s
  have hpos : 0 ≤ E ((39 : ℝ) • (1 : ι → ℝ) + (63 : ℝ) • U a 1 + (27 : ℝ) • U a 2 +
      (26 : ℝ) • z₀ + (42 : ℝ) • z₁ + (18 : ℝ) • z₂ + (13 : ℝ) • exterior s₁ s₂ +
      (21 : ℝ) • (exterior s₁ s₂ * U a 1) + (9 : ℝ) • (exterior s₁ s₂ * U a 2)) := by
    apply sample_positive (fun j => mul_nonneg hu.le (hμ u hu hu' j)) s
    intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact adjoint_pointwise hs hlam hz j
  simp only [map_add, map_smul, smul_eq_mul] at hpos
  unfold E w at hpos
  unfold ε at *
  linarith

end TruthMines.Results.SymplecticSpinor
