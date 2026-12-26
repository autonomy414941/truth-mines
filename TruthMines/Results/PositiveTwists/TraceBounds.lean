module

public import TruthMines.Results.PositiveTwists.Moments
public import TruthMines.Results.PositiveTwists.Variation

/-! # Uniform bounds and Lipschitz constants for all powers of the finite parameters -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

theorem unit_pow {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (k : ℕ) :
    ‖z^k - w^k‖ ≤ k * ‖z-w‖ := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [show z^(n+1) - w^(n+1) = (z^n - w^n) * z + w^n * (z-w) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, hz, norm_pow, hw, one_pow, one_mul, mul_one, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih le_rfl

theorem power_sum (hb : 7 ≤ b) (c : Box b) (k : ℕ) :
    powerTrace (spectrum hb c) k = ∑ j, entry hb c j ^ k := by
  rw [powerTrace, spectrum, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

theorem power_size (hb : 7 ≤ b) (c : Box b) (k : ℕ) :
    ‖powerTrace (spectrum hb c) k‖ ≤ 2 * (b:ℝ) := by
  rw [power_sum]
  apply (norm_sum_le _ _).trans
  simp [norm_pow, entry_unit]

theorem power_lip (hb : 7 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c d : Box b) (k : ℕ),
      ‖powerTrace (spectrum hb c) k - powerTrace (spectrum hb d) k‖ ≤
        K * k * dist c d := by
  obtain ⟨K,hK,he⟩ := entry_lip hb
  have hb' : 0 < b := by omega
  refine ⟨2*b*K, by positivity, ?_⟩
  intro c d k
  rw [power_sum, power_sum, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine le_trans (Finset.sum_le_sum (g := fun _ => (k:ℝ) * (K * dist c d))
    (fun i _ => (unit_pow (entry_unit hb c i) (entry_unit hb d i) k).trans
      (mul_le_mul_of_nonneg_left (he c d i) (by positivity)))) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

def scaled (a : ℂ) (V : Multiset ℂ) := V.map (fun z => a*z)

theorem power_scaled (V : Multiset ℂ) (a : ℂ) (k : ℕ) :
    powerTrace (scaled a V) k = a^k * powerTrace V k := by
  simp only [powerTrace, scaled, Multiset.map_map, Function.comp_def, mul_pow,
    Multiset.sum_map_mul_left]

theorem trace_scaled (V : Multiset ℂ) (a : ℂ) (ha : a^2 = 1) (t : Test) (k : ℕ) :
    t.trace (scaled a V) k = (if t = .std then a^k else 1) * t.trace V k := by
  have he : (a^k)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, ha, one_pow]
  cases t <;> simp [Test.trace, power_scaled, mul_pow, he, pow_mul a 2, ha]

theorem power_real (V : Multiset ℂ) (hv : V.map conj = V) (k : ℕ) :
    conj (powerTrace V k) = powerTrace V k := by
  have he := congrArg (fun W => powerTrace W k) hv
  simp only [powerTrace, Multiset.map_map, Function.comp_def] at he
  simpa only [powerTrace, map_multiset_sum, Multiset.map_map, Function.comp_def, map_pow] using he

theorem power_positive (V : Multiset ℂ) (hv : V.map conj = V) (k : ℕ) :
    Test.sym.trace V k + Test.alt.trace V k = ((‖powerTrace V k‖^2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, power_real _ hv, Test.trace, Test.trace]
  ring

end Local

end TruthMines.Results.PositiveTwists
