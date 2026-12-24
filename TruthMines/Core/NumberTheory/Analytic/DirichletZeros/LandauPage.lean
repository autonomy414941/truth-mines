module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.ZeroFreeRegion
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The Landau–Page common-conductor zero-free theorem

The ordinary Dirichlet L-functions, their actual zero multiplicities and native
primitive characters are used throughout. The pairwise Landau result and the
classical single-character region are both proved without an ERH dependency.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter

/-- **Landau–Page uniqueness**, uniformly over all primitive real nonprincipal
characters of conductor at most Q. In the common region there is at most one
actual real exceptional zero, with its character uniquely identified even across
different types of levels. Its simplicity is already part of
`dirichlet_classical_zero_free_region`. -/
theorem dirichlet_landau_page :
    ∃ κ : ℝ, 0 < κ ∧ ∀ Q : ℕ, 2 ≤ Q →
      ∀ {N M : ℕ} [NeZero N] [NeZero M]
        (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M),
        χ.IsPrimitive → ψ.IsPrimitive → χ ≠ 1 → ψ ≠ 1 →
        χ.IsQuadratic → ψ.IsQuadratic → N ≤ Q → M ≤ Q →
        ∀ β γ : ℝ, LFunction χ (β:ℂ) = 0 → LFunction ψ (γ:ℂ) = 0 →
          1-κ/Real.log (2*(Q:ℝ)) ≤ β → 1-κ/Real.log (2*(Q:ℝ)) ≤ γ →
          N = M ∧ HEq χ ψ ∧ β = γ := by
  obtain ⟨cp,hcp,hpair⟩ := dirichlet_landau_pair
  obtain ⟨cr,hcr,hregion⟩ := dirichlet_classical_zero_free_region
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let κ := min (cp/2) (min cr (Real.log 2/2))
  have hk : 0 < κ := by dsimp [κ]; positivity
  have hkp : κ ≤ cp/2 := min_le_left _ _
  have hkr : κ ≤ cr := (min_le_right _ _).trans (min_le_left _ _)
  have hk2 : κ ≤ Real.log 2/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ,hk,?_⟩
  intro Q hQ N M _ _ χ ψ hpχ hpψ hnχ hnψ hqχ hqψ hNQ hMQ β γ hzβ hzγ hnearβ hnearγ
  have hQr : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hNQr : (N:ℝ) ≤ Q := by exact_mod_cast hNQ
  have hMQr : (M:ℝ) ≤ Q := by exact_mod_cast hMQ
  let L := Real.log (2*(Q:ℝ))
  change 1-κ/L ≤ β at hnearβ
  change 1-κ/L ≤ γ at hnearγ
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hLp : 0 < L := hl2.trans_le hL
  have hcap : κ/L ≤ 1/2 := (div_le_iff₀ hLp).mpr (by linarith)
  have hβ0 : 0 < β := by linarith
  have hγ0 : 0 < γ := by linarith
  have hβ1 : β < 1 := by
    apply lt_of_not_ge
    intro h
    exact (LFunction_ne_zero_of_one_le_re χ (.inl hnχ) (by simpa using h)) hzβ
  have hγ1 : γ < 1 := by
    apply lt_of_not_ge
    intro h
    exact (LFunction_ne_zero_of_one_le_re ψ (.inl hnψ) (by simpa using h)) hzγ
  have hs : N = M ∧ HEq χ ψ := by
    by_contra hdist
    have hN : 1 < N := by
      have hNp := NeZero.pos N
      by_contra! h
      exact hnχ (eq_one_iff_conductor_eq_one.mpr (hpχ.trans (by omega)))
    have hM : 1 < M := by
      have hMp := NeZero.pos M
      by_contra! h
      exact hnψ (eq_one_iff_conductor_eq_one.mpr (hpψ.trans (by omega)))
    have hNr : (1:ℝ) < N := by exact_mod_cast hN
    have hMr : (1:ℝ) < M := by exact_mod_cast hM
    let D := Real.log ((N:ℝ)*(M:ℝ))
    have hDp : 0 < D := Real.log_pos (hNr.trans_le (le_mul_of_one_le_right (by positivity) hMr.le))
    have hDL : D ≤ 2*L := by
      calc D ≤ Real.log ((2*(Q:ℝ))^2) := Real.log_le_log (by positivity) (by
              calc (N:ℝ)*(M:ℝ) ≤ (Q:ℝ)*(Q:ℝ) := by gcongr
                _ ≤ _ := by nlinarith [sq_nonneg (Q:ℝ)])
        _ = 2*L := by rw [Real.log_pow]; norm_num [L]
    have hratio : κ/L ≤ cp/D := by
      apply (div_le_div_iff₀ hLp hDp).mpr
      have h1 := mul_le_mul_of_nonneg_left hDL hk.le
      have h2 := mul_le_mul_of_nonneg_right (show 2*κ ≤ cp by linarith) hLp.le
      nlinarith only [h1,h2]
    have h := hpair χ ψ hpχ hpψ hnχ hnψ hqχ hqψ hdist β γ hzβ hzγ
    change min β γ < 1-cp/D at h
    exact (not_lt_of_ge (le_min (by linarith [hnearβ,hratio]) (by linarith [hnearγ,hratio]))) h
  rcases hs with ⟨he,hhe⟩
  subst M
  have hsame : χ = ψ := eq_of_heq hhe
  subst ψ
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  let D := Real.log ((N:ℝ)*2)
  have hDp : 0 < D := Real.log_pos (by nlinarith)
  have hDL : D ≤ L := Real.log_le_log (by positivity) (by nlinarith)
  have hratio : κ/L ≤ cr/D := by
    apply (div_le_div_iff₀ hLp hDp).mpr
    have h1 := mul_le_mul_of_nonneg_left hDL hk.le
    have h2 := mul_le_mul_of_nonneg_right hkr hLp.le
    nlinarith only [h1,h2]
  have hβN : 1-cr/D ≤ β := by linarith
  have hγN : 1-cr/D ≤ γ := by linarith
  have heq := (hregion χ).2 (β:ℂ) (γ:ℂ) (by simpa using hβ0) (by simpa using hβ1) hzβ
    (by simpa using hγ0) (by simpa using hγ1) hzγ (by simpa [D] using hβN) (by simpa [D] using hγN)
  exact ⟨rfl,HEq.rfl,Complex.ofReal_injective heq⟩

-- Sanity check that the cross-type distinction used by Landau is inhabited by
-- genuine primitive quadratic characters, rather than an uninhabited hypothesis.
private theorem odd_prime_primitive_quadratic (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ χ : DirichletCharacter ℂ p, χ.IsPrimitive ∧ χ ≠ 1 ∧ χ.IsQuadratic := by
  let χ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hne : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr
    (quadraticChar_ne_one (F := ZMod p) (by simpa [ZMod.ringChar_zmod_n] using hp2))
  have hp : p.Prime := Fact.out
  have hprim : χ.IsPrimitive := by
    rcases (Nat.dvd_prime hp).mp χ.conductor_dvd_level with h | h
    · exact False.elim (hne (eq_one_iff_conductor_eq_one.mpr h))
    · exact h
  exact ⟨χ,hprim,hne,(quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)⟩

example : ∃ χ : DirichletCharacter ℂ 3, ∃ ψ : DirichletCharacter ℂ 5,
    χ.IsPrimitive ∧ ψ.IsPrimitive ∧ χ ≠ 1 ∧ ψ ≠ 1 ∧ χ.IsQuadratic ∧ ψ.IsQuadratic ∧
      ¬((3:ℕ) = 5 ∧ HEq χ ψ) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨χ,hpχ,hnχ,hqχ⟩ := odd_prime_primitive_quadratic 3 (by decide)
  obtain ⟨ψ,hpψ,hnψ,hqψ⟩ := odd_prime_primitive_quadratic 5 (by decide)
  exact ⟨χ,ψ,hpχ,hpψ,hnχ,hnψ,hqχ,hqψ,by simp⟩

end TruthMines.Core.NumberTheory.Analytic
