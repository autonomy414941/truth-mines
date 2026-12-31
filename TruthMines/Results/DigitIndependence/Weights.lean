module

public import TruthMines.Results.DigitIndependence.Marks
public import TruthMines.Results.IndependentBases.Periods

/-!
# Positive powers as coefficients of integer prefixes
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

open Core.Combinatorics.Words TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion

variable [Sampling] {a p M : ℕ} [Fact p.Prime] {i j : ℕ → ℕ}

theorem steps_mem (ha : 1 < a) (hj : ∀ᶠ n in along, j n ≤ M*n) :
    steps a j ∈ alongLine (primePlace p) (direction p a) := by
  have h : steps a j ∈ powers (a:ℚ) := mem_powers (by positivity) hj
  exact ⟨h.1,steps_rate ha h⟩

theorem steps_mono (ha : 1 < a) (hj : ∀ᶠ n in along, j n ≤ M*n)
    (hi : ∀ᶠ n in along, i n ≤ j n) : rate realPlace (steps a i) ≤ rate realPlace (steps a j) := by
  have hv := mem_powers (α := (a:ℚ)) (by positivity) hj
  have hu := mem_powers (α := (a:ℚ)) (by positivity)
    ((hi.and hj).mono fun _ h => h.1.trans h.2)
  apply le_of_tendsto_of_tendsto (rate_limit realPlace hu.1.1) (rate_limit realPlace hv.1.1)
  filter_upwards [hi] with n hn
  rw [map_pow,map_pow,real_nat,log_pow,log_pow]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (log_base ha).le) (Nat.cast_nonneg _)

theorem steps_nonneg (ha : 1 < a) (hj : ∀ᶠ n in along, j n ≤ M*n) :
    0 ≤ rate realPlace (steps a j) := by
  have h := steps_mono (i := fun _ => 0) ha hj (.of_forall fun _ => Nat.zero_le _)
  rw [show steps a (fun _ => 0) = (fun _ => 1) from funext fun _ => pow_zero _, rate_const] at h
  exact h

theorem weight (ha : 1 < a) (hj : ∀ᶠ n in along, j n ≤ M*n) :
    InBand (primePlace p) (above (direction p a) 0) (value (steps a j)) := by
  have ht := steps_mem (p := p) ha hj
  exact ⟨_,Submodule.subset_span ⟨ht.1,ht.2,neg_nonpos.mpr (steps_nonneg ha hj)⟩,rfl⟩

theorem steps_ne (ha : 1 < a) (hj : ∀ᶠ n in along, j n ≤ M*n)
    (hi : ∀ᶠ n in along, i n < j n) : value (steps a j) ≠ value (steps a i) := by
  have hv := mem_powers (α := (a:ℚ)) (by positivity) hj
  have hu := mem_powers (α := (a:ℚ)) (by positivity)
    ((hi.and hj).mono fun _ h => h.1.le.trans h.2)
  intro h
  obtain ⟨n,hn,he⟩ := (hi.and (atScale_eq.mp ((value_eq hv.1.1 hu.1.1).mp h))).exists
  exact (pow_lt_pow_right₀ (by exact_mod_cast ha : (1:ℚ) < a) hn).ne he.symm

def entries {T : Type} (z : T → ℕ → ℚ) (a : Option T) : Limit :=
  value (a.elim 1 z)

variable {T : Type} [Fintype T] {z : T → ℕ → ℚ} {w : Place ℚ} {c : ℝ} {u v : ℕ → ℚ}

/-- The rational sequence has moderate height and is obtained from
the table by finite sums supported on the nonnegative ray. -/
def Read (w : Place ℚ) (c : ℝ) (z : T → ℕ → ℚ) (u : ℕ → ℚ) :=
  Moderate u ∧ Written w (above c 0) (entries z) (value u)

namespace Read

theorem congr (hu : Read w c z u) (he : u =ᶠ[along] v) : Read w c z v := by
  have hv : Moderate v := by
    obtain ⟨B,hB,h⟩ := moderate_iff.mp hu.1
    exact moderate_iff.mpr ⟨B,hB,(he.and h).mono fun _ h => h.1 ▸ h.2⟩
  exact ⟨hv,by rw [← (value_eq hu.1 hv).mpr (atScale_eq.mpr he)]; exact hu.2⟩

theorem add (hu : Read w c z u) (hv : Read w c z v) : Read w c z (u+v) :=
  ⟨hu.1.add hv.1,by rw [value_add hu.1 hv.1]; exact hu.2.add hv.2⟩

theorem sub (hu : Read w c z u) (hv : Read w c z v) : Read w c z (u-v) :=
  ⟨Moderate.sub hu.1 hv.1,by rw [value_sub hu.1 hv.1]; exact hu.2.sub hv.2⟩

theorem shifted (ha : 1 < a) (hz : ∀ k, Moderate (z k)) (k : T)
    (hj : ∀ᶠ n in along, j n ≤ M*n) :
    Read (primePlace p) (direction p a) z (z k * steps a j) := by
  have hm := (steps_mem (p := p) ha hj).1.1
  refine ⟨(hz k).mul hm,?_⟩
  rw [value_mul (hz k) hm]
  exact Written.entry (entries z) (some k) (weight ha hj)

theorem constant (ha : 1 < a) (q : ℚ) (hj : ∀ᶠ n in along, j n ≤ M*n) :
    Read (primePlace p) (direction p a) z ((fun _ => q) * steps a j) := by
  have hm := (steps_mem (p := p) ha hj).1.1
  refine ⟨(Moderate.const q).mul hm,?_⟩
  rw [value_mul (Moderate.const q) hm,value_const]
  have hq : InBand (primePlace p) (above (direction p a) 0) (q:Limit) :=
    InBand.rat (by simp [above,line]) _
  have h := Written.entry (entries z) none (hq.mul (weight ha hj) (above_add _ _))
  rwa [show entries z none = 1 from value_one,one_mul] at h

end Read

end TruthMines.DigitIndependence
