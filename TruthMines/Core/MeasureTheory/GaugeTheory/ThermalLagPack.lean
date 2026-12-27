module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalLagSplit
public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalLagPower

/-!
# A finite set of excited-state probes at positive time separation

The denominator can use the observed periodic covariance at the early
delay. The packing condition rules out counting an eigenmode several
times, even in a degenerate eigenspace.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H) {p n i j t d : ℕ}

variable {o : T.Index} {x ρ : ℝ}

theorem lag_gap (ho : 0 < T.value o) (ht : 0 < t) (hρ : 0 ≤ ρ)
    (he : T.excitation o t ≤ ρ^t) (k : T.Index) (hk : k ≠ o) :
    T.value k ≤ ρ * T.value o := by
  apply (div_le_iff₀ ho).mp
  exact (pow_le_pow_iff_left₀ (div_nonneg (T.nonneg k) ho.le) hρ ht.ne').mp
    ((T.excitation_mode ho ht hk).trans he)

theorem lag_tail (ho : 0 < T.value o) (ht : 0 < t) (hp : t ≤ p) (hρ : 0 ≤ ρ)
    (he : T.excitation o t ≤ ρ^t) : 1 - T.mass p o ≤ ρ^p := by
  have ha := ht.trans_le hp
  have hu : T.excitation o p ≤ ρ^p := by
    apply (pow_le_pow_iff_left₀ (T.excitation_nonneg ho ha) (pow_nonneg hρ p) ht.ne').mp
    have he' := T.moment_excitation ho ht ha ht hp (Nat.mul_comm _ _)
    refine he'.trans ((pow_le_pow_left₀ (T.excitation_nonneg ho ht) he p).trans_eq ?_)
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  have hx : T.mass p o * T.excitation o p = 1 - T.mass p o := by
    unfold mass excitation
    have hz := T.pos p ha
    have hv := pow_pos ho p
    field_simp
  rw [← hx]
  exact (mul_le_of_le_one_left (T.excitation_nonneg ho ha) (T.mass_le_one ha o)).trans hu

variable {K : Type*} [Fintype K]

def Packed (p i : ℕ) (o : T.Index) (A : K → H →L[ℂ] H) (B : K → ℝ) : Prop :=
  (∀ a, ⟪T.basis o,A a (T.basis o)⟫_ℂ = 0) ∧
    ∀ k, ∑ a, T.weight p 0 i (A a) (o,k) / B a ≤ 1

theorem packed_legs {A : K → H →L[ℂ] H} {B : K → ℝ} (hs : T.Packed p i o A B)
    (ho : 0 < T.value o) (ht : 0 < t) (hp : i+t < p) :
    ∑ a, T.leg p (i+t) (A a) o / B a ≤ T.excitation o t := by
  classical
  refine hasSum_le (fun k => ?_) (hasSum_sum (s := Finset.univ)
    (fun a _ => (T.leg_sum hp (A a) o).div_const (B a))) (T.hasSum_excitation ho ht)
  by_cases hk : k = o
  · subst k
    simp [weight,hs.1]
  simp only [ite_eq_right hk]
  simp_rw [T.skip _ ho hp.le, mul_div_assoc]
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (pow_nonneg (div_nonneg (T.nonneg _) ho.le) _) (hs.2 k)

theorem lag_test {A : K → H →L[ℂ] H} {B r : K → ℝ} (hs : T.Packed p i o A B)
    (ho : 0 < T.value o) (hd : 0 < d) (ht : d ≤ t) (hp : i+t < p) (hj : 2*(i+d) ≤ p)
    (hρ : 0 ≤ ρ) (he : T.excitation o t ≤ ρ^t)
    (hA : ∀ a, T.ReversibleEntries (A a))
    (hB : ∀ a, 0 < B a) (hr : ∀ a, 0 ≤ r a)
    (h₁ : ∀ a, T.lag p i (A a) ≤ B a)
    (h₂ : ∀ a, r a^d * B a * (1 + ρ^(p-2*(i+d))) + ρ^p*‖A a‖^2 ≤ T.lag p (i+d) (A a)) :
    ∑ a, r a^t ≤ T.excitation o t := by
  have ht' := hd.trans_le ht
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) (T.packed_legs hs ho ht' hp)
  apply (le_div_iff₀ (hB a)).mpr
  apply T.leg_extrapolate (A a) ho hd ht hp (hr a)
    ((T.leg_le (by omega : i < p) _ _).trans (h₁ a))
  have hu := T.lag_upper (hA a) ho hj (by omega) hρ (T.lag_gap ho ht' hρ he)
  have hz := T.lag_tail ho ht' (by omega : t ≤ p) hρ he
  have hm := mul_le_mul_of_nonneg_right hz (sq_nonneg ‖A a‖)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1 + ρ^(p-2*(i+d)))
  linarith only [h₂ a,hu,hm]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
