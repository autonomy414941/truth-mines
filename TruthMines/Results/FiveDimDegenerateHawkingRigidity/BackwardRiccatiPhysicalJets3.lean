/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiGrowth3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace BackwardRiccati

/-- Inverse symbol on any positive radial region on which its reciprocal
has at most exponential growth in the mode index. -/
theorem inv_symbol {U : ℕ→Set ℝ} {B P : ℝ} (hB : 1≤B) (hP : 1≤P)
    (hpos : ∀ n x, x∈U n → 0<x)
    (hb : ∀ n x, x∈U n → x⁻¹≤B*P^n) :
    SmoothSymbol U (fun _ x => x⁻¹) := by
  refine ⟨fun n => (contDiffOn_id.inv fun x hx => (hpos n x hx).ne'),?_⟩
  intro k
  refine ⟨(k.factorial:ℝ)*B^(k+1),P^(k+1),
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k) (one_le_pow₀ hB),
    one_le_pow₀ hP,?_⟩
  intro n x hx j hj
  have hxpos := hpos n x hx
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_eq_iterate,iter_deriv_inv,
    show (-1-(j:ℤ))= -((j+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,← inv_pow]
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    Nat.abs_cast,abs_of_pos (inv_pos.mpr hxpos),mul_one]
  have hbase : 1≤B*P^n := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hP)
  have hfac : (j.factorial:ℝ)≤(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_le hj
  have hpow : x⁻¹^(j+1)≤(B*P^n)^(k+1) :=
    (pow_le_pow_left₀ (inv_nonneg.mpr hxpos.le) (hb n x hx) _).trans
      (pow_le_pow_right₀ hbase (by omega))
  calc
    _ ≤ (k.factorial:ℝ)*(B*P^n)^(k+1) := mul_le_mul hfac hpow (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n]
      ring

namespace SmoothSymbol
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : ℕ→Set E} {f : ℕ→E→ℝ}

theorem inv (hU : ∀ n, IsOpen (U n)) (hf : SmoothSymbol U f)
    (hpos : ∀ n z, z∈U n → 0<f n z)
    {B P : ℝ} (hB : 1≤B) (hP : 1≤P) (hb : ∀ n z, z∈U n → (f n z)⁻¹≤B*P^n) :
    SmoothSymbol U (fun n z => (f n z)⁻¹) := by
  let V := fun n => Ioi ((2*B*P^n)⁻¹)
  have hV : ∀ n, IsOpen (V n) := fun _ => isOpen_Ioi
  have hB0 (n : ℕ) : 0<2*B*P^n := by positivity
  have hInv := inv_symbol (U := V) (B := 2*B) (P := P) (by linarith) hP
    (fun n x hx => (inv_pos.mpr (hB0 n)).trans hx)
    (fun n x hx => (inv_lt_of_inv_lt₀ (by positivity : 0<2*B*P^n) hx).le)
  have hm : ∀ n, MapsTo (f n) (U n) (V n) := by
    intro n z hz
    have h := hb n z hz
    have h' : (f n z)⁻¹<2*B*P^n := by nlinarith [show 0<B*P^n by positivity]
    exact inv_lt_of_inv_lt₀ (hpos n z hz) h'
  exact SmoothSymbol.comp hU hV hInv hf hm

end SmoothSymbol

/-- Exact unit-circle phase has derivative norm one at every order
before composition with its linear angular form. -/
def expI (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)

theorem expI_deriv (x : ℝ) : HasDerivAt expI (Complex.I*expI x) x := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
  have h' := (h.mul_const Complex.I).cexp
  convert h' using 1
  · funext y
    rfl
  · simp [expI,Function.comp_apply,mul_comm]

theorem expI_norm (x : ℝ) : ‖expI x‖=1 := by simp [expI,Complex.norm_exp,Complex.mul_re]

theorem expI_iterated (j : ℕ) : iteratedDeriv j expI=fun x => Complex.I^j*expI x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    rw [((expI_deriv x).const_mul (Complex.I^j)).deriv,pow_succ,mul_assoc]

theorem expI_smooth : ContDiff ℝ (⊤ : ℕ∞) expI := by
  unfold expI
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

theorem expI_jet_norm (j : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ j expI x‖=1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,expI_iterated]
  simp [norm_pow,expI_norm]

theorem proj3_norm_le (i : Fin 3) :
    ‖EuclideanSpace.proj (𝕜 := ℝ) i‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  change |z.ofLp i| ≤ 1 * ‖z‖
  simpa only [one_mul,Real.norm_eq_abs] using PiLp.norm_apply_le z i

theorem phaseAngle_norm_le (m : Fin 2→ℤ) :
    ‖phaseAngle m‖≤|(m 0:ℝ)|+|(m 1:ℝ)| := by
  unfold phaseAngle
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (by simpa using mul_le_mul_of_nonneg_left (proj3_norm_le 1) (abs_nonneg (m 0:ℝ)))
    (by simpa using mul_le_mul_of_nonneg_left (proj3_norm_le 2) (abs_nonneg (m 1:ℝ)))

theorem phaseFactor_symbol {U : ℕ→Set Vec3} (m : ℕ→Fin 2→ℤ) {B P : ℝ}
    (hB : 1≤B) (hP : 1≤P) (hm : ∀ n i, |(m n i:ℝ)|≤B*P^n) :
    SmoothSymbol U (fun n => phaseFactor (m n)) := by
  have hs (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (phaseFactor (m n)) :=
    expI_smooth.comp (phaseAngle (m n)).contDiff
  refine ⟨fun n => (hs n).contDiffOn,?_⟩
  intro k
  refine ⟨(2*B)^k,P^k,one_le_pow₀ (by linarith),one_le_pow₀ hP,?_⟩
  intro n z hz j hj
  change ‖iteratedFDeriv ℝ j (expI ∘ phaseAngle (m n)) z‖≤_
  rw [(phaseAngle (m n)).iteratedFDeriv_comp_right expI_smooth z (i := j) (by simp)]
  have hb : ‖phaseAngle (m n)‖≤2*B*P^n :=
    (phaseAngle_norm_le (m n)).trans (by linarith [hm n 0,hm n 1])
  calc
    _ ≤ ‖iteratedFDeriv ℝ j expI (phaseAngle (m n) z)‖*
      ∏ _ : Fin j, ‖phaseAngle (m n)‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖phaseAngle (m n)‖^j := by rw [expI_jet_norm,Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul]
    _ ≤ (2*B*P^n)^k := (pow_le_pow_left₀ (norm_nonneg _) hb j).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hP)) hj)
    _ = _ := by
      have hpow : (P^n)^k=(P^k)^n := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      rw [mul_pow,hpow,mul_one]

namespace NativeModeChain
variable {M : DegenerateHorizonModelOpData}

def radialBand (C : NativeModeChain M) (n : ℕ) : Set ℝ :=
  Ioo (Real.exp (-(C.t n+C.h))) (Real.exp (-(C.t n-C.L-C.h)))

theorem radialBand_pos (C : NativeModeChain M) (n : ℕ) {r : ℝ} (hr : r∈C.radialBand n) : 0<r :=
  (Real.exp_pos _).trans hr.1

theorem radialBand_time (C : NativeModeChain M) (n : ℕ) {r : ℝ} (hr : r∈C.radialBand n) :
    -Real.log r∈C.timeBand n := by
  have h1 := Real.log_lt_log (Real.exp_pos _) hr.1
  have h2 := Real.log_lt_log (C.radialBand_pos n hr) hr.2
  rw [Real.log_exp] at h1 h2
  exact ⟨by linarith,by linarith⟩

theorem time_radialBand (C : NativeModeChain M) (n : ℕ) {t : ℝ} (ht : t∈C.timeBand n) :
    Real.exp (-t)∈C.radialBand n := ⟨Real.exp_lt_exp.mpr (by linarith [ht.2]),
    Real.exp_lt_exp.mpr (by linarith [ht.1])⟩

theorem radial_inv_symbol (C : NativeModeChain M) :
    SmoothSymbol C.radialBand (fun _ r => r⁻¹) := by
  apply inv_symbol (B := 1+Real.exp (C.t 0+C.h)) (P := Real.exp C.L)
    (by linarith [Real.exp_pos (C.t 0+C.h)]) (Real.one_le_exp_iff.mpr C.L_pos.le)
    (fun n r hr => C.radialBand_pos n hr)
  intro n r hr
  have h1 := inv_le_inv₀ (C.radialBand_pos n hr) (Real.exp_pos (-(C.t n+C.h)))
  calc
    _ ≤ (Real.exp (-(C.t n+C.h)))⁻¹ := h1.mpr hr.1.le
    _ = Real.exp (C.t 0+C.h)*(Real.exp C.L)^n := by
      rw [Real.exp_neg,inv_inv,C.time_eq n,show C.t 0+(n:ℝ)*C.L+C.h=C.t 0+C.h+(n:ℝ)*C.L by ring,
        Real.exp_add,Real.exp_nat_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem logarithm_symbol (C : NativeModeChain M) :
    SmoothSymbol C.radialBand (fun _ r => -Real.log r) := by
  let U := C.radialBand
  have hU : ∀ n, IsOpen (U n) := fun _ => isOpen_Ioo
  let f := fun (_ : ℕ) r => -Real.log r
  have hs : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n) := by
    intro n r hr
    exact ((Real.contDiffAt_log.mpr (C.radialBand_pos n hr).ne').neg).contDiffWithinAt
  let B := 1+|C.t 0|+2*C.L+C.h
  have hB : 1≤B := by dsimp [B]; linarith [abs_nonneg (C.t 0),C.L_pos,C.h_pos]
  have hbase : JetBoundUpTo U f (fun _ => 1) 0 := by
    refine ⟨B,2,hB,by norm_num,?_⟩
    intro n r hr j hj
    have hi : j=0 := by omega
    subst j
    simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,mul_one]
    let t := -Real.log r
    have ht := C.radialBand_time n hr
    have hb : |t|≤|C.t 0|+(n:ℝ)*C.L+C.L+C.h := by
      rw [abs_le]
      have h0 := C.time_eq n
      change C.t n-C.L-C.h < t ∧ t<C.t n+C.h at ht
      have hnon : 0≤(n:ℝ)*C.L := mul_nonneg (Nat.cast_nonneg _) C.L_pos.le
      exact ⟨by linarith [ht.1,neg_abs_le (C.t 0),hnon],by linarith [ht.2,le_abs_self (C.t 0),C.L_pos]⟩
    have hnp : (n:ℝ)≤2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hP : 1≤(2:ℝ)^n := one_le_pow₀ (by norm_num)
    calc
      _ ≤ _ := hb
      _ ≤ |C.t 0| * 2^n+2^n*C.L+C.L*2^n+C.h*2^n := by
        exact add_le_add (add_le_add (add_le_add (le_mul_of_one_le_right (abs_nonneg _) hP)
          (mul_le_mul_of_nonneg_right hnp C.L_pos.le))
          (le_mul_of_one_le_right C.L_pos.le hP)) (le_mul_of_one_le_right C.h_pos.le hP)
      _ ≤ B*2^n := by dsimp [B]; nlinarith [show 0≤(2:ℝ)^n by positivity]
  have invJ := (C.radial_inv_symbol.2).neg
  have hD : ∀ n r, r∈U n → deriv (f n) r= -r⁻¹ := by
    intro n r hr
    exact (Real.hasDerivAt_log (C.radialBand_pos n hr).ne').neg.deriv
  refine ⟨hs,?_⟩
  intro k
  induction k with
  | zero => exact hbase
  | succ k ih => exact JetBound.extend_order hU hD ih (invJ k) (fun _ => zero_le_one)

end NativeModeChain

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
