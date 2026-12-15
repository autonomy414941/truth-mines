import TruthMines.RationalTwists.LogHeight
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.JointRadical

/-!
# Charging a single integer for the prime support of several covers

If all the raw entries are supported on M, then a single log M bounds
the joint radical, independently of repetitions in any of the entries.
-/

open Filter Polynomial Real Finset PolynomialPowerFree
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open AbcCounting NumberField TruthMines.Core.NumberTheory Arith
open Arith.Gauge hiding height
open Vojta.Unbounded.LinearForms Vojta.Geometry.ArithmeticJacobian

private lemma unit_factor (v : FinPlace ℚ) {m n : ℕ} (h : m ∣ n)
    (hu : v.abv n = 1) : v.abv m = 1 := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul,map_mul] at hu
  exact le_antisymm (nat_le v m)
    (hu.symm.le.trans (mul_le_of_le_one_right (v.abv.nonneg _) (nat_le v k)))

private lemma unit_int (v : FinPlace ℚ) {a : ℤ} {n : ℕ} (h : a.natAbs ∣ n)
    (hu : v.abv n = 1) : v.abv a = 1 := by
  have hh := unit_factor v h hu
  rcases le_total 0 a with ha | ha
  · rw [Nat.cast_natAbs,abs_of_nonneg ha] at hh
    exact hh
  · rw [Nat.cast_natAbs,abs_of_nonpos ha,Int.cast_neg,map_neg_eq_map] at hh
    exact hh

variable {F : ℤ[X]} (f : Pullback F) {p : Point} {M : ℕ}

private lemma unit_cover (v : FinPlace ℚ) (hp : regular f p)
    (h : Supports (raw f p) M) (hu : v.abv M = 1) :
    v.abv (coverValue f p) = 1 ∧ v.abv (1 - coverValue f p) = 1 := by
  obtain ⟨_,m,hm⟩ := h
  have hh : v.abv (entries (raw f p)) = 1 := unit_factor v hm (by rw [Nat.cast_pow,map_pow,hu,one_pow])
  simp only [entries,raw,Int.natAbs_neg] at hh
  have ha := unit_int v (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hh
  have hb := unit_int v (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hh
  have hc := unit_int v (dvd_mul_left _ _) hh
  have hn : (last f p : ℚ) ≠ 0 := by exact_mod_cast last_ne f hp.1
  rw [coverValue_eq f hp,← div_self hn,← sub_div,← Int.cast_sub,map_div₀,map_div₀,
    ha,hb,hc,div_one]
  exact ⟨rfl,rfl⟩

private def charge (M : ℕ) (v : Place ℚ) := arch v (log M) - log (v.abv (M : ℚ))

private lemma charge_mean (M : ℕ) : HasMean (charge M) (log M) := by
  unfold charge
  simpa only [abv_place,sub_zero] using
    (hasMean_arch (P := Place ℚ) (log M)).sub (hasMean_log (M : ℚ))

lemma joint_cost {ι : Type} [Finite ι] (u : ι → Point) (hM : 0 < M)
    (h : ∀ i, regular f (u i) ∧ Supports (raw f (u i)) M) :
    mean (jointRad (coverValue f ∘ u)) ≤ log M := by
  have hg (i : ι) := coverValue_good f (h i).1
  apply (light_jointRad (z := coverValue f ∘ u) (fun i => (hg i).1)
    (fun i => (hg i).2)).hasMean.le (charge_mean M)
  intro v
  cases v with
  | inf w =>
    rw [charge,arch_eq (by simp [Place.IsInf]),at_infinity,Rat.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg _),sub_self]
    rw [jointRad]
    split <;> exact le_rfl
  | fin w =>
    rw [charge,arch_eq_zero (by simp [Place.IsInf]),zero_sub,jointRad]
    change _ ≤ -log (w.abv (M : ℚ))
    split
    · exact neg_nonneg.mpr (log_nonpos (w.abv.nonneg _) (nat_le w _))
    next he =>
      have hn : w.abv (M : ℚ) ≠ 1 :=
        fun e => he (fun i => unit_cover f w (h i).1 (h i).2 e)
      exact (step_eq_log w).le.trans
        (log_step_le w (by positivity) ((nat_le w M).lt_of_ne hn))

end RationalTwists
