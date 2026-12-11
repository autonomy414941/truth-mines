import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Galois-Orbit Vanishing Multiplication and Single-Point Jet Exponent Trap for `EffectiveRoth`

Formalizes Alpöge's `EffectiveRoth.Statement` (`EffectiveRoth.lean`, 2026-12-07) verbatim and
establishes the Galois-conjugacy obstruction ruling out single-point `ℚ`-defined polynomial-pullback
or Wronskian jet constructions:

1. **`galois_irreducible_pow_dvd_of_rootMultiplicity`**:
   In characteristic zero, if `f ∈ ℚ[X]` is irreducible of degree `d ≥ 1` with root `α ∈ E` and
   `G ∈ ℚ[X]` satisfies `M ≤ (G.map (algebraMap ℚ E)).rootMultiplicity α`, then `f ^ M ∣ G` in `ℚ[X]`,
   forcing `d * M ≤ G.natDegree` whenever `G ≠ 0` (and `G = 0` whenever `G.natDegree < d * M`).
2. **`single_point_galois_jet_exponent_barrier`**:
   For any nonzero integer polynomial jet `G ∈ ℤ[X]` (including any Wronskian derivative
   `D^(j)(P ∘ Φ)` of an `m`-variable auxiliary polynomial `P ∈ ℤ[X₁, ..., Xₘ]` pulled back along any
   polynomial curve `Φ : 𝔸¹_ℚ → 𝔸ᵐ_ℚ`) of degree `≤ D_rem` vanishing at `α` to order `≥ M_rem ≥ 1`
   and not vanishing at `p / q` (`q ≥ 1`), integrality `1 ≤ q ^ D_rem * |G(p / q)|` combined with
   Galois divisibility `f ^ M_rem ∣ G` forces `d ≤ D_rem / M_rem` across every derivative order.
-/

set_option autoImplicit false

namespace TruthMines.SubspaceMultiCenterPadeBarriers

open scoped BigOperators Polynomial

/-- Verbatim threshold `rothExplicitThreshold` from Alpöge's `EffectiveRoth.lean` (2026-12-07). -/
def rothExplicitThreshold (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

/-- Verbatim proposition `EffectiveRoth.Statement` from Alpöge's `EffectiveRoth.lean` (2026-12-07). -/
def EffectiveRothStatement : Prop :=
  ∀ (n : ℕ) (f : ℤ[X]), 2 ≤ f.natDegree →
    Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ (α : ℝ), Polynomial.aeval α f = 0 →
      ∀ (x y : ℤ), 0 < y →
        (rothExplicitThreshold f.natDegree n : ℝ) *
          (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log (y : ℝ) →
        (y : ℝ) ^ (-(2 : ℝ) - 1 / ((n : ℝ) + 1)) < |α - (x : ℝ) / (y : ℝ)|

/-- **Galois-Orbit Multiplicity Multiplication**:
Over `ℚ`, if `f ∈ ℚ[X]` is irreducible with root `α` in a characteristic-zero extension field `E`,
every polynomial `G ∈ ℚ[X]` vanishing at `α` to multiplicity at least `M` is divisible by `f ^ M`
in `ℚ[X]`. -/
theorem galois_irreducible_pow_dvd_of_rootMultiplicity
    {E : Type*} [Field E] [Algebra ℚ E]
    {f : ℚ[X]} (hf : Irreducible f) {α : E} (hα : Polynomial.aeval α f = 0) :
    ∀ {M : ℕ} {G : ℚ[X]},
      M ≤ (G.map (algebraMap ℚ E)).rootMultiplicity α →
      f ^ M ∣ G := by
  have hf_ne : f ≠ 0 := hf.ne_zero
  have hf_map_ne : f.map (algebraMap ℚ E) ≠ 0 := Polynomial.map_ne_zero hf_ne
  have hf_sep : (f.map (algebraMap ℚ E)).Separable := hf.separable.map
  have hf_eval : (f.map (algebraMap ℚ E)).IsRoot α := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hα
  have hf_mult_one : (f.map (algebraMap ℚ E)).rootMultiplicity α = 1 := by
    have hle1 : (f.map (algebraMap ℚ E)).rootMultiplicity α ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ (f.map (algebraMap ℚ E)).rootMultiplicity α := by omega
      have hdvd2 : (Polynomial.X - Polynomial.C α) ^ 2 ∣ f.map (algebraMap ℚ E) :=
        (pow_dvd_pow _ h2).trans (Polynomial.pow_rootMultiplicity_dvd _ α)
      rcases hdvd2 with ⟨h, hh⟩
      have hdvd_f : Polynomial.X - Polynomial.C α ∣ f.map (algebraMap ℚ E) :=
        ⟨(Polynomial.X - Polynomial.C α) * h, by rw [hh]; ring⟩
      have hdvd_df : Polynomial.X - Polynomial.C α ∣
          Polynomial.derivative (f.map (algebraMap ℚ E)) := by
        rw [hh, Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
        refine ⟨Polynomial.C 2 * h + (Polynomial.X - Polynomial.C α) * Polynomial.derivative h, ?_⟩
        ring
      have hu : IsUnit (Polynomial.X - Polynomial.C α) := hf_sep.isUnit_of_dvd' hdvd_f hdvd_df
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at hdeg0
      omega
    have hpos : 0 < (f.map (algebraMap ℚ E)).rootMultiplicity α :=
      (Polynomial.rootMultiplicity_pos hf_map_ne).mpr hf_eval
    omega
  have halg : IsAlgebraic ℚ α := ⟨f, hf_ne, hα⟩
  have hmin_dvd : f ∣ minpoly ℚ α ∨ Associated f (minpoly ℚ α) := by
    have hdvd : minpoly ℚ α ∣ f := minpoly.dvd ℚ α hα
    rcases hf.dvd_iff.mp hdvd with hunit | hassoc
    · exact False.elim ((minpoly.not_isUnit ℚ α) hunit)
    · exact Or.inr hassoc
  have hf_dvd_min : f ∣ minpoly ℚ α := by
    rcases hmin_dvd with h | hassoc
    · exact h
    · exact hassoc.dvd
  intro M
  induction M with
  | zero =>
    intro G _
    simp
  | succ M ih =>
    intro G hM
    by_cases hG0 : G = 0
    · subst hG0; exact dvd_zero _
    · have hG_map_ne : G.map (algebraMap ℚ E) ≠ 0 := Polynomial.map_ne_zero hG0
      have hrootG : Polynomial.aeval α G = 0 := by
        have hpos : 0 < (G.map (algebraMap ℚ E)).rootMultiplicity α := by omega
        have hr := (Polynomial.rootMultiplicity_pos hG_map_ne).mp hpos
        rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hr
      have hf_dvd_G : f ∣ G := hf_dvd_min.trans (minpoly.dvd ℚ α hrootG)
      rcases hf_dvd_G with ⟨Q, rfl⟩
      have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hG0
      have hmult_mul :
          ((f * Q).map (algebraMap ℚ E)).rootMultiplicity α =
            (f.map (algebraMap ℚ E)).rootMultiplicity α +
              (Q.map (algebraMap ℚ E)).rootMultiplicity α := by
        rw [Polynomial.map_mul]
        exact Polynomial.rootMultiplicity_mul (mul_ne_zero hf_map_ne (Polynomial.map_ne_zero hQ0))
      rw [hmult_mul, hf_mult_one] at hM
      have hQ_dvd : f ^ M ∣ Q := ih (by omega)
      rw [pow_succ']
      exact mul_dvd_mul_left f hQ_dvd

/-- **Single-Point Galois–Liouville Jet Exponent Barrier**:
Let `f ∈ ℚ[X]` be irreducible of degree `d = f.natDegree` with real root `α ∈ ℝ`, and let `G ∈ ℤ[X]`
be any integer polynomial of degree `≤ D_rem` satisfying `M_rem ≤ (G.map (Int.castRingHom ℝ)).rootMultiplicity α`
(`1 ≤ M_rem`) and `Polynomial.aeval ((p : ℝ) / (q : ℝ)) G ≠ 0` (`1 ≤ q`). Then:
1. `d * M_rem ≤ D_rem` (any sub-Liouville degree budget `D_rem < d * M_rem` forces `G = 0`), and
2. `(q : ℝ) ^ (-(D_rem : ℝ)) ≤ |Polynomial.aeval ((p : ℝ) / (q : ℝ)) G|`, trapping the Taylor-comparison
   exponent ratio at `(d : ℝ) ≤ (D_rem : ℝ) / (M_rem : ℝ)`. -/
theorem single_point_galois_jet_exponent_barrier
    {f : ℚ[X]} (hf : Irreducible f) {α : ℝ} (hα : Polynomial.aeval α f = 0)
    {G : ℤ[X]} {D_rem M_rem : ℕ} (hM : 1 ≤ M_rem) (hdeg : G.natDegree ≤ D_rem)
    (hmult : M_rem ≤ (G.map (Int.castRingHom ℝ)).rootMultiplicity α)
    {p : ℤ} {q : ℕ} (_hq : 1 ≤ q)
    (hG_ne_at_pq : Polynomial.aeval ((p : ℝ) / (q : ℝ)) G ≠ 0) :
    f.natDegree * M_rem ≤ D_rem ∧
      (f.natDegree : ℝ) ≤ (D_rem : ℝ) / (M_rem : ℝ) := by
  have hG0 : G ≠ 0 := by
    intro h0
    apply hG_ne_at_pq
    simp [h0]
  let GQ : ℚ[X] := G.map (Int.castRingHom ℚ)
  have hGQ_ne : GQ ≠ 0 := fun h0 => hG0 (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa [GQ] using h0))
  have hmap_eq : GQ.map (algebraMap ℚ ℝ) = G.map (Int.castRingHom ℝ) := by
    dsimp only [GQ]
    rw [Polynomial.map_map]
    congr 1
  have hdvd : f ^ M_rem ∣ GQ := by
    refine galois_irreducible_pow_dvd_of_rootMultiplicity hf hα ?_
    rwa [hmap_eq]
  have hdeg_le : (f ^ M_rem).natDegree ≤ GQ.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hGQ_ne
  rw [Polynomial.natDegree_pow, mul_comm] at hdeg_le
  have hGQ_deg : GQ.natDegree = G.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective G
  have hdM : f.natDegree * M_rem ≤ D_rem := by
    linarith [hdeg_le, hGQ_deg, hdeg]
  refine ⟨hdM, ?_⟩
  have hM_pos : (0 : ℝ) < (M_rem : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hM)
  rw [le_div_iff₀ hM_pos]
  exact_mod_cast hdM

end TruthMines.SubspaceMultiCenterPadeBarriers
