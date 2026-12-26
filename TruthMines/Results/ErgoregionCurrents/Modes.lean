module

public import TruthMines.Results.ErgoregionCurrents.Tensor

/-! Stationary characteristics and transverse curvature derivatives. -/
@[expose] public noncomputable section
open Finset
namespace TruthMines.Results.ErgoregionCurrents

def symbol (ξ : Vec) (C : Four) : Five := fun a => ξ a • C

/-- The derivative with a single covector factor satisfies all differential
identities. -/
def Mode (ξ : Vec) (C : Four) : Prop := Weyl C ∧ Bianchi (symbol ξ C)

def tangentModes : Set Four :=
  {C | ∃ ξ, ξ 0 ≠ 0 ∧ ξ 4 = 0 ∧ Mode ξ C}

def transverseModes : Set Four :=
  {C | ∃ ξ, ξ 4 ≠ 0 ∧ Mode ξ C}

/-- The spatial derivative of F for such a curvature has the same
characteristic covector. -/
theorem tangent_rate {C : Four} (h : C ∈ tangentModes) (s : ℝ) :
    ∃ ξ B, Bianchi (symbol ξ C) ∧ ξ 4 = 0 ∧ skew B ∧
      ∀ a, s • C a 4 = ξ a • B := by
  rcases h with ⟨ξ,h0,h4,hc,hb⟩
  refine ⟨ξ, (s / ξ 0) • C 0 4, hb,h4, ?_, ?_⟩
  · intro i j
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (congrArg (s / ξ 0 * ·) (hc.altRight 0 4 i j)).trans (mul_neg _ _)
  intro a
  funext i j
  have eq := hb.cycle 0 a 4 i j
  simp only [symbol, Pi.smul_apply, smul_eq_mul, h4, zero_mul, add_zero] at eq
  rw [hc.alt 4 0 i j] at eq
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination s * eq

def ip (u v : Vec) : ℝ := ∑ a, sign a * u a * v a
def wedge (ξ u : Vec) : Two := fun i j => ξ i * u j - u i * ξ j

/-- Cross polarization with two orthogonal screen vectors. -/
def polarized (ξ u v : Vec) : Four := fun i j k l =>
  wedge ξ u i j * wedge ξ v k l + wedge ξ v i j * wedge ξ u k l

private theorem wedge_trace {ξ u v : Vec}
    (hξ : ip ξ ξ = 0) (hu : ip ξ u = 0) (hv : ip ξ v = 0) (huv : ip u v = 0)
    (i j : I) : ∑ a, sign a * (wedge ξ u a i * wedge ξ v j a) = 0 := by
  have h (a : I) :
      sign a * (wedge ξ u a i * wedge ξ v j a) =
        sign a * ξ a * v a * (u i * ξ j) - sign a * ξ a * ξ a * (u i * v j) -
        sign a * u a * v a * (ξ i * ξ j) + sign a * ξ a * u a * (ξ i * v j) := by
    unfold wedge
    ring
  unfold ip at hξ hu hv huv
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
    ← sum_mul, ← sum_mul, hv, hξ, hu, huv]
  ring

theorem polarized_mode {ξ u v : Vec}
    (hξ : ip ξ ξ = 0) (hu : ip ξ u = 0) (hv : ip ξ v = 0) (huv : ip u v = 0) :
    Mode ξ (polarized ξ u v) := by
  have hc : Weyl (polarized ξ u v) := by
    constructor
    · intro i j k l
      unfold polarized wedge
      ring
    · intro i j k l
      unfold polarized
      ring
    · intro i j k l
      unfold polarized wedge
      ring
    · intro i j
      have hvu : ip v u = 0 := by
        rw [← huv]
        exact sum_congr rfl (fun _ _ => by ring)
      unfold TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci polarized
      simp_rw [mul_add, sum_add_distrib]
      rw [wedge_trace hξ hu hv huv, wedge_trace hξ hv hu hvu, zero_add]
  refine ⟨hc, fun a => hc.smul (ξ a), ?_⟩
  intro a i j k l
  simp only [symbol, Pi.smul_apply, smul_eq_mul, polarized, wedge]
  ring

end TruthMines.Results.ErgoregionCurrents
