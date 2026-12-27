module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalLagPack

/-!
# No double counting from an observable Gram bound

A finite-temperature inequality on linear combinations suffices for
the row packing estimate. No simultaneous eigenbasis for the spatial
symmetries and the transfer has to be chosen.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H) {p n i j t d : ℕ}

open scoped ComplexConjugate

variable {K : Type*} [Fintype K] {A : K → H →L[ℂ] H} {B : K → ℝ}

private theorem gram_scalar (z : K → ℂ) (hB : ∀ a, 0 < B a) {w : ℝ}
    (h : ∀ c : K → ℂ, w * ‖∑ a, c a * z a‖^2 ≤ ∑ a, ‖c a‖^2 * B a) :
    ∑ a, w * ‖z a‖^2 / B a ≤ 1 := by
  let c (a : K) := conj (z a) / (B a : ℂ)
  let q := ∑ a, ‖z a‖^2 / B a
  have hq : 0 ≤ q := Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hB a).le
  have he : ∑ a, c a * z a = (q : ℂ) := by
    simp only [q,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro a _
    unfold c
    rw [div_mul_eq_mul_div,Complex.ofReal_div,Complex.ofReal_pow,Complex.conj_mul']
  have hf : ∑ a, ‖c a‖^2 * B a = q := by
    apply Finset.sum_congr rfl
    intro a _
    have hb := hB a
    simp only [c,norm_div,Complex.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg hb.le]
    field_simp
  have hm := h c
  rw [he,hf,Complex.norm_real,Real.norm_of_nonneg hq] at hm
  simp_rw [mul_div_assoc]
  rw [← Finset.mul_sum]
  change w * q ≤ 1
  rcases hq.eq_or_lt with h0 | h0
  · rw [← h0,mul_zero]
    exact zero_le_one
  apply le_of_mul_le_mul_right _ h0
  linarith only [hm]

def GramBound (p i : ℕ) (A : K → H →L[ℂ] H) (B : K → ℝ) : Prop :=
  ∀ c : K → ℂ, T.lag p i (∑ a, c a • A a) ≤ ∑ a, ‖c a‖^2 * B a

theorem packed_gram (h : i < p) (o : T.Index) (hB : ∀ a, 0 < B a)
    (hv : ∀ a, ⟪T.basis o,A a (T.basis o)⟫_ℂ = 0)
    (hg : T.GramBound p i A B) : T.Packed p i o A B := by
  refine ⟨hv,fun k => ?_⟩
  apply gram_scalar (fun a => ⟪T.basis k,A a (T.basis o)⟫_ℂ) hB
    (w := T.value o^(p-(2*0+i)) / T.Z p * T.value k^i)
  intro c
  have hu := (le_hasSum (T.lag_sum h (∑ a, c a • A a)) (o,k) (fun _ _ =>
    T.weight_nonneg (by omega) _ _ _ _)).trans (hg c)
  simp only [weight,sum_apply,smul_apply,
    inner_sum,inner_smul_right] at hu
  exact hu

theorem gram_diagonal (hg : T.GramBound p i A B) (a : K) : T.lag p i (A a) ≤ B a := by
  classical
  have h := hg (Pi.single a 1)
  conv_rhs at h =>
    rw [Finset.sum_eq_single a (by intro j _ hn; simp [hn]) (by simp)]
  simpa [Pi.single_apply] using h

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
