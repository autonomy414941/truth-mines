/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ContinuumBarePartitions
public import TruthMines.Results.YangMills4DMassGap.ContinuumNoncollapse

/-! # A conditional finite upper energy bound

The upper bound is distinct from the uniform lower gap given by
the contraction. The actual UV logarithmic purity bound controls
the trace relative to the top mode. If an actual twist is realized
by a sign sector and its ratio is uniformly bounded *away from
one*, the sector must contain a bounded-energy mode. This is
conditional on that extra sign-sector identification and bound.
It does not apply to a centerless group merely from UVS, nor does
it imply positive weight for a specified local observable. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge
section Transfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (T : ThermalTransfer H)
attribute [local instance] Classical.propDecidable

/-- Sum over a specified sign sector of the genuine positive
transfer eigenbasis. -/
def signSectorTrace (odd : T.Index→Prop) (p : ℕ) : ℝ :=
  ∑' j,if odd j then T.value j^p else 0

theorem signSectorTrace_summable (odd : T.Index→Prop) (p : ℕ) (hp : 0<p) :
    Summable (fun j=>if odd j then T.value j^p else 0) := by
  apply Summable.of_nonneg_of_le _ _ (T.powers p hp).summable
  · intro j;split
    · exact pow_nonneg (T.nonneg _) _
    · exact le_rfl
  · intro j;split <;> simp [pow_nonneg (T.nonneg j)]

/-- A bound on the ultraviolet log purity controls the true
half-period trace normalized by its largest eigenvalue. -/
theorem normalizedTrace_le_of_logPurity (i : T.Index) (hi : 0<T.value i)
    (htop : ∀ j,T.value j≤T.value i) (p : ℕ) (hp : 0<p) {M : ℝ}
    (hM : Real.log (1+T.defect p)≤M) :
    T.Z p≤Real.exp M*T.value i^p := by
  have he := Real.exp_le_exp.mpr hM
  rw [Real.exp_log (by have := T.defect_nonneg hp;positivity : 0<1+T.defect p)] at he
  have H := T.excess_le_defect hi htop hp
  unfold ThermalTransfer.excess at H
  exact (div_le_iff₀ (pow_pos hi p)).mp (by linarith)

/-- Actual sign-sector weight under a sign-trace identity. The
twist mass must be that of the same spatial box, not of an
unrelated transfer. -/
theorem signSectorTrace_ge_of_twistRatio (odd : T.Index→Prop)
    {p : ℕ} (hp : 0<p) (Ztwist : ℝ) {r : ℝ}
    (hidentity : Ztwist=T.Z p-2*signSectorTrace T odd p)
    (hr : Ztwist/T.Z p≤r) :
    ((1-r)/2)*T.Z p≤signSectorTrace T odd p := by
  have hr' := (div_le_iff₀ (T.pos p hp)).mp hr
  rw [hidentity] at hr'
  nlinarith

/-- Positive normalized sign weight and the half-period trace
bound force a finite-energy excited mode. All inputs quantify
over the actual transfer spectrum. -/
theorem exists_mode_of_signSectorTrace (i : T.Index) (hi : 0<T.value i)
    (odd : T.Index→Prop) (hiEven : ¬odd i) {p : ℕ} (hp : 0<p)
    {B c : ℝ} (hB : 0<B) (hc : 0<c)
    (hZ : T.Z p≤B*T.value i^p)
    (hodd : c*T.Z (2*p)≤signSectorTrace T odd (2*p)) :
    ∃ j:T.Index,j≠i ∧ (c/(2*B))*T.value i^p≤T.value j^p := by
  classical
  by_contra H
  have hlt (j:T.Index) (hj:odd j) : T.value j^p<(c/(2*B))*T.value i^p := by
    apply lt_of_not_ge
    intro hj'
    exact H ⟨j,fun e=>hiEven (e ▸ hj),hj'⟩
  have hupper : signSectorTrace T odd (2*p)≤((c/(2*B))*T.value i^p)*T.Z p := by
    refine hasSum_le (fun j=>?_) (signSectorTrace_summable T odd (2*p) (by omega)).hasSum
      ((T.powers p hp).mul_left _)
    by_cases hj:odd j
    · rw [ite_eq_left hj,two_mul,pow_add]
      exact mul_le_mul_of_nonneg_right (hlt j hj).le (pow_nonneg (T.nonneg j) _)
    · rw [ite_eq_right hj]
      exact mul_nonneg (mul_nonneg (div_nonneg hc.le (by positivity)) (pow_nonneg hi.le _))
        (pow_nonneg (T.nonneg _) _)
  have htop : T.value i^(2*p)≤T.Z (2*p) :=
    le_hasSum (T.powers (2*p) (by omega)) i (fun j _=>pow_nonneg (T.nonneg j) _)
  have hlow := (mul_le_mul_of_nonneg_left htop hc.le).trans hodd
  have hupper' := hupper.trans (mul_le_mul_of_nonneg_left hZ (by positivity :
    0≤(c/(2*B))*T.value i^p))
  have hh : c*T.value i^(2*p)≤(c/2)*T.value i^(2*p) := by
    calc
      _ ≤ _ := hlow.trans hupper'
      _ = _ := by rw [show 2*p=p+p by omega,pow_add];field_simp
  have := (le_of_mul_le_mul_right hh (pow_pos hi (2*p)))
  linarith

/-- The physical energy of a finite excited mode lies below the
cutoff if its eigenvalue power ratio has a positive lower bound.
Only positive modes are used in the logarithm. -/
theorem transferEnergy_le_of_power_ratio (i j : T.Index) (hi : 0<T.value i)
    {a c : ℝ} (ha : 0<a) (hc : 0<c) {p : ℕ} (hp : 0<p)
    (h : c*T.value i^p≤T.value j^p) :
    0<T.value j ∧ -Real.log (T.value j/T.value i)/a≤-Real.log c/(a*p) := by
  have hj : 0<T.value j := by
    by_contra hn
    have he : T.value j=0 := le_antisymm (le_of_not_gt hn) (T.nonneg j)
    rw [he,zero_pow hp.ne'] at h
    exact (not_le_of_gt (mul_pos hc (pow_pos hi p))) h
  have hratio : c≤(T.value j/T.value i)^p := by
    rw [div_pow]
    exact (le_div_iff₀ (pow_pos hi p)).mpr h
  have hlog := Real.strictMonoOn_log.monotoneOn (show c∈Set.Ioi 0 from hc)
    (show (T.value j/T.value i)^p∈Set.Ioi 0 from pow_pos (div_pos hj hi) _)
    hratio
  rw [Real.log_pow] at hlog
  refine ⟨hj,?_⟩
  rw [div_le_div_iff₀ ha (mul_pos ha (by exact_mod_cast hp))]
  nlinarith

/-- A positive local weight also supplies an actual finite excited
energy mode, without a center sector or a twisted partition. -/
theorem exists_excited_energy_of_weight (i : T.Index) (hi : 0<T.value i)
    {a E : ℝ} (ha : 0<a) (x : H)
    (h : 0<excitedWeight T i (Real.exp (-a*E)) x) :
    ∃ j:T.Index,j≠i ∧ 0<T.value j ∧ -Real.log (T.value j/T.value i)/a≤E := by
  obtain ⟨j,hj,hj'⟩ := exists_excited_of_weight T i _ x h
  have H := transferEnergy_le_of_power_ratio T i j hi ha (Real.exp_pos (-a*E)) (p:=1) (by decide)
    (by simpa using hj')
  rw [Real.log_exp,Nat.cast_one,mul_one] at H
  refine ⟨j,hj,H.1,H.2.trans_eq ?_⟩
  field_simp

/-- UVS's untwisted upper log bound, together with a genuine
sign-sector twist strictly below one, gives an upper energy
bound without resolving any local-overlap problem. The sign
sector excludes the actual vacuum mode. -/
theorem exists_excited_energy_of_uv_and_twist (i : T.Index) (hi : 0<T.value i)
    (htop : ∀ j,T.value j≤T.value i)
    (odd : T.Index→Prop) (hiEven : ¬odd i) {p : ℕ} (hp : 0<p)
    {a M r : ℝ} (ha : 0<a) (hr : r<1) (Ztwist : ℝ)
    (hUV : Real.log (1+T.defect p)≤M)
    (hIdentity : Ztwist=T.Z (2*p)-2*signSectorTrace T odd (2*p))
    (hRatio : Ztwist/T.Z (2*p)≤r) :
    ∃ j:T.Index,j≠i ∧ 0<T.value j ∧
      -Real.log (T.value j/T.value i)/a≤-Real.log (((1-r)/2)/(2*Real.exp M))/(a*p) := by
  have hc : 0<(1-r)/2 := by linarith
  have hZ := normalizedTrace_le_of_logPurity T i hi htop p hp hUV
  have hOdd := signSectorTrace_ge_of_twistRatio T odd (p:=2*p) (by omega) Ztwist hIdentity hRatio
  obtain ⟨j,hj,hpower⟩ := exists_mode_of_signSectorTrace T i hi odd hiEven hp (Real.exp_pos M) hc hZ hOdd
  exact ⟨j,hj,transferEnergy_le_of_power_ratio T i j hi ha (by positivity) hp hpower⟩

end Transfer
end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
