module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Connected
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Lehmann

/-! # The static Rényi covariance inequality for positive thermal transfers

The insertion is a genuine bounded operator on the Hilbert space of the
existing thermal transfer. Zero eigenvalues are harmless at the stated
periods. This does not assume a simple spectrum or differentiate eigenvectors.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.RenyiAngle

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

/-- Purity on the same spatial volume and with the time period doubled. -/
def purity (p : ℕ) : ℝ := T.Z (2*p) / (T.Z p)^2

theorem purity_pos {p : ℕ} (hp : 0<p) : 0<purity T p :=
  div_pos (T.pos _ (by omega)) (sq_pos_of_pos (T.pos _ hp))

private theorem hasSum_mass_sq {p : ℕ} (hp : 0<p) :
    HasSum (fun i => (T.mass p i)^2) (purity T p) := by
  unfold purity
  refine ((T.powers (2*p) (by omega)).div_const ((T.Z p)^2)).congr_fun fun i => ?_
  rw [ThermalTransfer.mass, div_pow, ← pow_mul, Nat.mul_comm]

private theorem escort_eq {p : ℕ} (hp : 0<p) (i : T.Index) :
    T.mass (2*p) i = (T.mass p i)^2 / purity T p := by
  unfold purity ThermalTransfer.mass
  rw [div_pow, ← pow_mul, Nat.mul_comm p 2]
  field_simp [(T.pos p hp).ne', (T.pos (2*p) (by omega)).ne']

theorem purity_le_one {p : ℕ} (hp : 0<p) : purity T p ≤ 1 := by
  refine hasSum_le (fun i => ?_) (hasSum_mass_sq T hp) (T.hasSum_mass hp)
  simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left (T.mass_le_one hp i) (T.mass_nonneg hp i)

/-- Chi-square of the escort density, in a form valid also at zero mass. -/
def escortChi (p : ℕ) : ℝ :=
  ∑' i, T.mass p i * (1 - T.mass p i / purity T p)^2

private theorem escortChi_summable {p : ℕ} (hp : 0<p) :
    Summable (fun i => T.mass p i * (1-T.mass p i/purity T p)^2) := by
  have hs := purity_pos T hp
  have hm : ∀ i, T.mass p i ≤ Real.sqrt (purity T p) := by
    intro i
    apply Real.le_sqrt_of_sq_le
    exact le_hasSum (hasSum_mass_sq T hp) i (fun j _ => sq_nonneg _)
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (T.mass_nonneg hp i) (sq_nonneg _))
    (fun i => ?_) ((T.hasSum_mass hp).summable.mul_right
      ((1+Real.sqrt (purity T p)/purity T p)^2))
  apply mul_le_mul_of_nonneg_left _ (T.mass_nonneg hp i)
  have hn : 0 ≤ T.mass p i / purity T p := div_nonneg (T.mass_nonneg hp i) hs.le
  have hh := div_le_div_of_nonneg_right (hm i) hs.le
  have h : |1-T.mass p i/purity T p| ≤ 1+Real.sqrt (purity T p)/purity T p :=
    abs_le.mpr ⟨by linarith, by linarith [div_nonneg (Real.sqrt_nonneg (purity T p)) hs.le]⟩
  nlinarith [sq_abs (1-T.mass p i/purity T p),
    mul_nonneg (sub_nonneg.mpr h) (show 0≤1+Real.sqrt (purity T p)/purity T p+
      |1-T.mass p i/purity T p| by positivity)]

theorem escortChi_bound {p : ℕ} (hp : 0<p) :
    escortChi T p ≤ (Real.sqrt (purity T p))⁻¹ - 1 := by
  let s := purity T p
  have hs : 0 < s := purity_pos T hp
  have hsq := Real.sq_sqrt hs.le
  have hroot : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hm (i : T.Index) : T.mass p i ≤ Real.sqrt s :=
    Real.le_sqrt_of_sq_le (le_hasSum (hasSum_mass_sq T hp) i (fun j _ => sq_nonneg _))
  have hterm (i : T.Index) :
      T.mass p i * (1-T.mass p i/s)^2 ≤
        T.mass p i - 2*T.mass (2*p) i + (T.mass p i)^2 * (Real.sqrt s / s^2) := by
    rw [escort_eq T hp]
    change _ ≤ T.mass p i - 2*((T.mass p i)^2/s) +
      (T.mass p i)^2*(Real.sqrt s/s^2)
    calc
      _ = T.mass p i - 2*((T.mass p i)^2/s) + (T.mass p i)^2 * (T.mass p i / s^2) := by
        field_simp [hs.ne']
        ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hm i) (sq_nonneg s)) (sq_nonneg _)) _
  have hright := ((T.hasSum_mass hp).sub ((T.hasSum_mass (p:=2*p) (by omega)).mul_left 2)).add
    ((hasSum_mass_sq T hp).mul_right (Real.sqrt s/s^2))
  have hh := hasSum_le hterm (escortChi_summable T hp).hasSum hright
  change escortChi T p ≤ 1 - 2 * 1 + s * (Real.sqrt s / s^2) at hh
  have he : s * (Real.sqrt s/s^2) = (Real.sqrt s)⁻¹ := by
    field_simp [hs.ne', hroot.ne']
    nlinarith
  rw [he] at hh
  linarith

/-- Actual energy score of a width-one insertion. Its value at a null
eigenvector is immaterial; the division convention gives zero. -/
def energyScore (p : ℕ) (A : H →L[ℂ] H) (i : T.Index) : ℝ :=
  (p : ℝ) * (⟪T.basis i,A (T.basis i)⟫_ℂ).re / T.value i

private theorem energyScore_hasSum (p : ℕ) {k : ℕ} (hk : 1<k) (A : H →L[ℂ] H) :
    HasSum (fun i => T.mass k i * energyScore T p A i) ((p : ℝ)*(T.mean k 1 A).re) := by
  have hm := Complex.reCLM.hasSum (T.hasSum_mean hk A)
  refine (hm.mul_left (p : ℝ)).congr_fun fun i => ?_
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  unfold ThermalTransfer.mass energyScore
  have he : T.value i ^ k = T.value i ^ (k-1) * T.value i := by
    rw [← pow_succ, show k-1+1=k by omega]
  by_cases h0 : T.value i = 0
  · simp [h0,zero_pow (by omega : k ≠ 0),zero_pow (by omega : k-1 ≠ 0)]
  · rw [he]
    field_simp

/-- Actual variance of the energy score in the spectral thermal probability. -/
def scoreVariance (p : ℕ) (A : H →L[ℂ] H) : ℝ :=
  ∑' i, T.mass p i * (energyScore T p A i - (p:ℝ)*(T.mean p 1 A).re)^2

private theorem variance_term_le {p n : ℕ} (hp : 2+n<p) (A : H →L[ℂ] H) (i : T.Index) :
    T.mass p i * (energyScore T p A i - (p:ℝ)*(T.mean p 1 A).re)^2 ≤
      (p:ℝ)^2 * T.weight p 1 n (T.center p 1 A) (i,i) := by
  let B := T.center p 1 A
  let ell := T.value i
  have hinner : (⟪T.basis i,B (T.basis i)⟫_ℂ).re =
      (⟪T.basis i,A (T.basis i)⟫_ℂ).re - (T.mean p 1 A).re*ell := by
    simp only [B,ThermalTransfer.center,sub_apply,smul_apply, pow_one, T.eigen,
      inner_sub_right,inner_smul_right, inner_self_eq_norm_sq_to_K,
      T.basis.orthonormal.1 i, RCLike.ofReal_one, one_pow, mul_one,
      Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,ell]
  have hpow : ell^p = ell^(p-2)*ell^2 := by rw [← pow_add,show p-2+2=p by omega]
  have hw : T.weight p 1 n B (i,i) =
      ell^(p-2)/T.Z p * ‖⟪T.basis i,B (T.basis i)⟫_ℂ‖^2 := by
    unfold ThermalTransfer.weight
    change ell^(p-(2*1+n))/T.Z p * ell^n * _ = _
    rw [div_mul_eq_mul_div,← pow_add,show p-(2*1+n)+n=p-2 by omega]
  change _ ≤ (p:ℝ)^2 * T.weight p 1 n B (i,i)
  rw [hw]
  by_cases hz : ell=0
  · have hh : T.mass p i=0 := by simp [ThermalTransfer.mass,← show ell=T.value i from rfl,hz,
        zero_pow (by omega : p≠0)]
    rw [hh,zero_mul]
    have hell : 0≤ell := T.nonneg i
    have hZ := (T.pos p (by omega)).le
    positivity
  · have hscore : energyScore T p A i - (p:ℝ)*(T.mean p 1 A).re =
        (p:ℝ)*(⟪T.basis i,B (T.basis i)⟫_ℂ).re/ell := by
      rw [hinner,energyScore,← show ell=T.value i from rfl]
      field_simp
    rw [hscore,ThermalTransfer.mass,← show ell=T.value i from rfl,hpow]
    have hnorm := Complex.abs_re_le_norm ⟪T.basis i,B (T.basis i)⟫_ℂ
    have hh : (⟪T.basis i,B (T.basis i)⟫_ℂ).re^2 ≤ ‖⟪T.basis i,B (T.basis i)⟫_ℂ‖^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hnorm _
    have hEq : ell^(p-2)*ell^2/T.Z p*((p:ℝ)*(⟪T.basis i,B (T.basis i)⟫_ℂ).re/ell)^2 =
        (p:ℝ)^2*(ell^(p-2)/T.Z p)*(⟪T.basis i,B (T.basis i)⟫_ℂ).re^2 := by
      field_simp
    rw [hEq,← mul_assoc ((p:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left hh (by positivity [T.nonneg i, (T.pos p (by omega)).le])

private theorem scoreVariance_summable {p n : ℕ} (hp : 2+n<p) (A : H →L[ℂ] H) :
    Summable (fun i => T.mass p i * (energyScore T p A i-(p:ℝ)*(T.mean p 1 A).re)^2) := by
  have hs := (T.lehmann (w:=1) (n:=n) (p:=p) (by omega) (T.center p 1 A)).1.summable
  let d : T.Index → T.Index × T.Index := fun i => (i,i)
  have hinj : Function.Injective d := fun i j h => congrArg Prod.fst h
  have hd := hs.comp_injective hinj
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (T.mass_nonneg (by omega) i) (sq_nonneg _))
    (variance_term_le T hp A) (hd.mul_left ((p:ℝ)^2))

theorem scoreVariance_bound {p n : ℕ} (hp : 2+n<p) (A : H →L[ℂ] H) :
    scoreVariance T p A ≤ (p:ℝ)^2 * (T.covariance p 1 n A).re := by
  have hs := (T.lehmann (w:=1) (n:=n) (p:=p) (by omega) (T.center p 1 A)).1
  let d : T.Index → T.Index × T.Index := fun i => (i,i)
  have hd : Function.Injective d := fun i j h => (Prod.mk.inj h).1
  have ht := ((hs.summable.comp_injective hd).mul_left ((p:ℝ)^2))
  have h1 := (scoreVariance_summable T hp A).tsum_le_tsum (variance_term_le T hp A) ht
  rw [tsum_mul_left] at h1
  have h2 := (hs.summable.comp_injective hd).tsum_le_tsum_of_inj d hd
    (fun ij _ => T.weight_nonneg (by omega) 1 n (T.center p 1 A) ij) (fun _ => le_rfl) hs.summable
  rw [hs.tsum_eq] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))

/-- The exact two-period insertion contrast. -/
def insertionContrast (p : ℕ) (A : H →L[ℂ] H) : ℝ :=
  2*(p:ℝ)*((T.mean p 1 A).re-(T.mean (2*p) 1 A).re)

private theorem contrast_hasSum {p : ℕ} (hp : 1<p) (A : H →L[ℂ] H) :
    HasSum (fun i => (T.mass p i-T.mass (2*p) i) *
      (energyScore T p A i-(p:ℝ)*(T.mean p 1 A).re)) (insertionContrast T p A/2) := by
  let m := (p:ℝ)*(T.mean p 1 A).re
  have hP := (energyScore_hasSum T p hp A).sub ((T.hasSum_mass (by omega : 0<p)).mul_right m)
  have hQ := (energyScore_hasSum T p (k:=2*p) (by omega) A).sub
    ((T.hasSum_mass (by omega : 0<2*p)).mul_right m)
  have hh : HasSum (fun i => (T.mass p i-T.mass (2*p) i) *
      (energyScore T p A i-(p:ℝ)*(T.mean p 1 A).re))
      (((p:ℝ)*(T.mean p 1 A).re-1*m)-((p:ℝ)*(T.mean (2*p) 1 A).re-1*m)) := by
    refine (hP.sub hQ).congr_fun fun i => ?_
    dsimp [m]; ring
  convert hh using 1
  unfold insertionContrast
  ring

/-- Rényi-angle covariance bound, with the intermediate actual variance.
The logarithmic purity derivative is obtained from this contrast when
the width-one insertion is the derivative of the genuine transfer. -/
theorem insertionContrast_bounds {p n : ℕ} (hp : 2+n<p) (A : H →L[ℂ] H) :
    |insertionContrast T p A| ≤
      2*Real.sqrt ((Real.sqrt (purity T p))⁻¹-1)*Real.sqrt (scoreVariance T p A) ∧
    2*Real.sqrt ((Real.sqrt (purity T p))⁻¹-1)*Real.sqrt (scoreVariance T p A) ≤
      2*Real.sqrt ((Real.sqrt (purity T p))⁻¹-1)*(p:ℝ)*
        Real.sqrt (T.covariance p 1 n A).re := by
  have hs := purity_pos T (by omega : 0<p)
  have hχ : 0≤escortChi T p := tsum_nonneg fun i =>
    mul_nonneg (T.mass_nonneg (by omega) i) (sq_nonneg _)
  have hv : 0≤scoreVariance T p A := tsum_nonneg fun i =>
    mul_nonneg (T.mass_nonneg (by omega) i) (sq_nonneg _)
  have hχ' := escortChi_bound T (by omega : 0<p)
  have hv' := scoreVariance_bound T hp A
  have hcs := ThermalTransfer.squared_trace_le (contrast_hasSum T (p:=p) (by omega) A)
    (escortChi_summable T (by omega : 0<p)).hasSum (scoreVariance_summable T hp A).hasSum
    (fun i => mul_nonneg (T.mass_nonneg (by omega) i) (sq_nonneg _))
    (fun i => mul_nonneg (T.mass_nonneg (by omega) i) (sq_nonneg _))
    (fun i => by
      rw [Real.norm_eq_abs,sq_abs,escort_eq T (p:=p) (by omega)]
      field_simp [hs.ne']
      ring_nf
      exact le_rfl)
  rw [Real.norm_eq_abs] at hcs
  change |insertionContrast T p A/2|^2 ≤ escortChi T p * scoreVariance T p A at hcs
  constructor
  · have h1 := Real.le_sqrt_of_sq_le hcs
    rw [Real.sqrt_mul hχ,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h1
    have h2 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hχ') (Real.sqrt_nonneg (scoreVariance T p A))
    linarith [h1.trans h2]
  · have hc : 0≤(T.covariance p 1 n A).re := by
      have h := (T.lehmann (w:=1) (n:=n) (p:=p) (by omega) (T.center p 1 A)).1
      exact h.nonneg (T.weight_nonneg (by omega) 1 n (T.center p 1 A))
    have h := Real.sqrt_le_sqrt hv'
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤(p:ℝ))] at h
    rw [mul_assoc (2*Real.sqrt _)]
    exact mul_le_mul_of_nonneg_left h (by positivity)

end

end TruthMines.Results.YangMills4DMassGap.RenyiAngle
