/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SubboxThreshold.Correction
public import Mathlib.Data.PNat.Basic

/-! # Sound subbox update rules on actual four-dimensional Wilson tori

Time and spatial labels refer to integer multiples of a fixed positive
base period. Equality of axis permutations is an actual finite-index
witness, checked on each update; no unrelated transfer is identified.
Ratios rather than logarithms are used in the arithmetic certificates.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set
open scoped BigOperators TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory WilsonThermal WilsonTransfer
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
open TruthMines.Results.YangMills4DMassGap.GrowingCube

namespace TruthMines.Results.YangMills4DMassGap.SubboxThreshold

abbrev SectionSizes:=Fin 3→ℕ+

def scaledSpatial (d:ℕ) (c:SectionSizes) : Fin 3→ℕ:=fun j=>d*(c j:ℕ)

instance scaledSpatial_neZero (d:ℕ)[NeZero d](c:SectionSizes)(j:Fin 3):
    NeZero (scaledSpatial d c j):=⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos d) (c j).pos)⟩

instance scaledBox_neZero (d t:ℕ)[NeZero d][NeZero t](c:SectionSizes):
    ∀j,NeZero ((Fin.cons (d*t) (scaledSpatial d c):Fin 4→ℕ) j):=by
  intro j
  refine Fin.cases ?_ (fun k=>?_) j
  · change NeZero (d*t)
    infer_instance
  · change NeZero (scaledSpatial d c k)
    infer_instance

/-- Literal trace on the true physical box, in its canonical time direction. -/
def subboxZ (N d:ℕ)[NeZero d] {β:ℝ}(hb:0≤β) (t:ℕ)[NeZero t](c:SectionSizes):ℝ:=
  (transfer N (scaledSpatial d c) hb).Z (d*t)

/-- Literal top-normalized excited trace on the true physical box. -/
def subboxTail (N d:ℕ)[NeZero d] {β:ℝ}(hb:0≤β) (t:ℕ)[NeZero t](c:SectionSizes):ℝ:=
  wilsonExcitedTail N (scaledSpatial d c) hb (d*t)

/-- Exponential of the actual two-period log purity. -/
def subboxRatio (N d:ℕ)[NeZero d] {β:ℝ}(hb:0≤β) (t:ℕ)[NeZero t](c:SectionSizes):ℝ:=
  subboxZ N d hb t c ^ 2 / subboxZ N d hb (2*t) c

/-- Explicit finite-axis permutation witness for two unscaled boxes. -/
def SameBox (t:ℕ) (c:SectionSizes) (t':ℕ) (c':SectionSizes):Prop:=
  ∃σ:Equiv.Perm (Fin 4), (Fin.cons t (fun j=>(c j:ℕ)):Fin 4→ℕ)=
      (Fin.cons t' (fun j=>(c' j:ℕ)):Fin 4→ℕ)∘σ

variable (N d:ℕ)[NeZero d] {β:ℝ}(hb:0≤β)

theorem subboxZ_pos (t:ℕ)[NeZero t](c:SectionSizes):0<subboxZ N d hb t c:=
  (transfer N (scaledSpatial d c) hb).pos _ (NeZero.pos (d*t))

theorem subboxTail_nonneg (t:ℕ)[NeZero t](c:SectionSizes):0≤subboxTail N d hb t c:=
  wilsonExcitedTail_nonneg N _ hb (NeZero.pos (d*t))

theorem subboxRatio_pos (t:ℕ)[NeZero t](c:SectionSizes):0<subboxRatio N d hb t c:=
  div_pos (pow_pos (subboxZ_pos N d hb t c) _) (subboxZ_pos N d hb (2*t) c)

theorem subboxZ_perm {t t':ℕ}[NeZero t][NeZero t']{c c':SectionSizes}
    (h:SameBox t c t' c') :subboxZ N d hb t c=subboxZ N d hb t' c':=by
  obtain ⟨σ,hσ⟩:=h
  have hs (a:ℕ)(s:SectionSizes):
      (Fin.cons (d*a) (scaledSpatial d s):Fin 4→ℕ)=
      fun j=>d*(Fin.cons a (fun k=>(s k:ℕ)):Fin 4→ℕ) j:=by
    funext j
    refine Fin.cases rfl (fun k=>rfl) j
  have hdim:(Fin.cons (d*t) (scaledSpatial d c):Fin 4→ℕ)=
      (Fin.cons (d*t') (scaledSpatial d c'):Fin 4→ℕ)∘σ:=by
    rw [hs t c,hs t' c',hσ]
    rfl
  let : ∀j:Fin 4,NeZero (((Fin.cons (d*t') (scaledSpatial d c'):Fin 4→ℕ)∘σ) j):=
    fun j=>scaledBox_neZero d t' c' (σ j)
  unfold subboxZ
  rw [Z_eq,Z_eq,partitionFunction_congr hdim β,partitionFunction_comp_perm]

/-- Integer-power certificate version of R1. -/
theorem tail_R1 {s t:ℕ}[NeZero s][NeZero t](c:SectionSizes)
    (hst:s≤t){Y B:ℝ}(_hY:0≤Y)(hB:0≤B)
    (h:subboxTail N d hb s c≤Y)(hcert:Y^t≤B^s):
    subboxTail N d hb t c≤B:=by
  apply (pow_le_pow_iff_left₀ (subboxTail_nonneg N d hb t c) hB (NeZero.ne s)).mp
  refine (scaled_tail_power_comparison (transfer N (scaledSpatial d c) hb)
    (wilsonTop_pos N (scaledSpatial d c) hb) (NeZero.pos d) (NeZero.pos s) hst).trans ?_
  exact (pow_le_pow_left₀ (subboxTail_nonneg N d hb s c) h _).trans hcert

theorem ratio_from_tail {t:ℕ}[NeZero t](c:SectionSizes)
    {Y P:ℝ}(h:subboxTail N d hb t c≤Y)(hcert:(1+Y)^2≤P):
    subboxRatio N d hb t c≤P:=by
  let T:=transfer N (scaledSpatial d c) hb
  have h0:=thermal_ratio_le_square T (wilsonTop_pos N (scaledSpatial d c) hb) (NeZero.pos (d*t))
  change 1+T.defect (d*t)≤(1+subboxTail N d hb t c)^2 at h0
  have he:subboxRatio N d hb t c=1+T.defect (d*t):=by
    unfold subboxRatio subboxZ ThermalTransfer.defect
    rw [show d*(2*t)=2*(d*t) by ring]
    ring
  rw [he]
  exact h0.trans ((pow_le_pow_left₀ (by linarith [subboxTail_nonneg N d hb t c])
    (add_le_add_right h 1) 2).trans hcert)

private theorem ratio_eq_defect (t:ℕ)[NeZero t](c:SectionSizes):
    subboxRatio N d hb t c=1+(transfer N (scaledSpatial d c) hb).defect (d*t):=by
  unfold subboxRatio subboxZ ThermalTransfer.defect
  rw [show d*(2*t)=2*(d*t) by ring]
  ring

private theorem ratio_tail_identity (t:ℕ)[NeZero t](c:SectionSizes):
    subboxRatio N d hb t c=(1+subboxTail N d hb t c)^2/(1+subboxTail N d hb (2*t) c):=by
  let T:=transfer N (scaledSpatial d c) hb
  let i:=wilsonTop N (scaledSpatial d c) hb
  have hi:=wilsonTop_pos N (scaledSpatial d c) hb
  change T.Z (d*t)^2/T.Z (d*(2*t))=(1+T.excess (d*t) i)^2/(1+T.excess (d*(2*t)) i)
  simp only [ThermalTransfer.excess]
  rw [show d*(2*t)=2*(d*t) by ring]
  rw [show 1+(T.Z (d*t)/T.value i^(d*t)-1)=T.Z (d*t)/T.value i^(d*t) by ring,
    show 1+(T.Z (2*(d*t))/T.value i^(2*(d*t))-1)=T.Z (2*(d*t))/T.value i^(2*(d*t)) by ring,
    show T.value i^(2*(d*t))=(T.value i^(d*t))^2 by rw [Nat.mul_comm,pow_mul]]
  have hT:0<T.value i:=hi
  field_simp [hT.ne']

/-- Integer-power version of R3, using the relative-trace square bound
and the native increasing rational function on [0,1]. -/
theorem tail_R3_phi {t:ℕ}[NeZero t](c:SectionSizes)
    {P E:ℝ}(hP:P<2)(hE:0≤E)(hE1:E≤1)
    (h:subboxRatio N d hb t c≤P)
    (hcert:P≤twoBoxPhi E):subboxTail N d hb t c≤E:=by
  let T:=transfer N (scaledSpatial d c) hb
  let i:=wilsonTop N (scaledSpatial d c) hb
  have hp:=NeZero.pos (d*t)
  have hi:=wilsonTop_pos N (scaledSpatial d c) hb
  have hn:=subboxTail_nonneg N d hb t c
  have hx:=T.excess_le_defect hi (wilsonTop_max N (scaledSpatial d c) hb) hp
  change subboxTail N d hb t c≤T.defect (d*t) at hx
  rw [ratio_eq_defect] at h
  have h1:subboxTail N d hb t c<1:=by linarith
  have hφ:=thermal_phi_le_ratio T hi hp
  change twoBoxPhi (subboxTail N d hb t c)≤1+T.defect (d*t) at hφ
  by_contra! H
  exact (not_lt_of_ge ((hφ.trans h).trans hcert))
    (twoBoxPhi_strictMono ⟨hE,hE1⟩ ⟨hn,h1.le⟩ H)

/-- Integer-power version of R3, using the supplied doubled-period cap. -/
theorem tail_R3_cap {t:ℕ}[NeZero t](c:SectionSizes)
    {P E C:ℝ}(hP:0≤P)(hE:0≤E)
    (h:subboxRatio N d hb t c≤P)
    (hC:subboxTail N d hb (2*t) c≤C)
    (hcert:P*(1+C)≤(1+E)^2):
    subboxTail N d hb t c≤E:=by
  rw [ratio_tail_identity] at h
  have hn:=subboxTail_nonneg N d hb t c
  have hp:=subboxTail_nonneg N d hb (2*t) c
  have H: (1+subboxTail N d hb t c)^2≤(1+E)^2:=
    (((div_le_iff₀ (by linarith : 0<1+subboxTail N d hb (2*t) c)).mp h).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hC 1) hP)).trans hcert
  have :=(pow_le_pow_iff_left₀ (by linarith : 0≤1+subboxTail N d hb t c)
    (by linarith : 0≤1+E) (by decide : (2:ℕ)≠0)).mp H
  linarith

/-- The actual top-eigenvalue factor cancels in the trace cross-ratio
when two time extents have the same spatial cross-section. -/
private theorem spectral_correction_identity {n v:ℕ}[NeZero n][NeZero v](c:SectionSizes):
    subboxZ N d hb n c^v/subboxZ N d hb v c^n=
      (1+subboxTail N d hb n c)^v/(1+subboxTail N d hb v c)^n:=by
  let T:=transfer N (scaledSpatial d c) hb
  let i:=wilsonTop N (scaledSpatial d c) hb
  have hi:=wilsonTop_pos N (scaledSpatial d c) hb
  change T.Z (d*n)^v/T.Z (d*v)^n=(1+T.excess (d*n) i)^v/(1+T.excess (d*v) i)^n
  simp only [ThermalTransfer.excess]
  rw [show 1+(T.Z (d*n)/T.value i^(d*n)-1)=T.Z (d*n)/T.value i^(d*n) by ring,
    show 1+(T.Z (d*v)/T.value i^(d*v)-1)=T.Z (d*v)/T.value i^(d*v) by ring,
    div_pow,div_pow,←pow_mul,←pow_mul,show d*n*v=d*v*n by ring]
  have hT:0<T.value i:=hi
  field_simp [hT.ne']

/-- The actual sharper R2' correction using the proved Hölder inequality. -/
private theorem subbox_correction_le {m n v:ℕ}[NeZero m][NeZero n][NeZero v](c:SectionSizes)
    (hmn:m<n)(hnv:n<v)
    {Y E C L:ℝ}(hY:0<Y)(hE:0<E)(hC:0≤C)(hL:0≤L)
    (hym:subboxTail N d hb n c≤Y)(hem:subboxTail N d hb m c≤E)
    (hCpow:Y^(v-n)≤C^(n-m)*E^(v-n))
    (hLpow:L^(n-m)*E^(v-n)≤Y^(v-m))
    (hcond:((v-m:ℕ):ℝ)/((n-m:ℕ):ℝ)*C<((v:ℝ)/(n:ℝ))/(1+Y)):
    subboxZ N d hb n c^v/subboxZ N d hb v c^n≤(1+Y)^v/(1+L)^n:=by
  rw [spectral_correction_identity]
  apply correction_power_le hmn hnv
    (subboxTail_nonneg N d hb m c) (subboxTail_nonneg N d hb n c)
    (subboxTail_nonneg N d hb v c) hY hE hC hL hem hym
  · exact scaled_tail_holder (transfer N (scaledSpatial d c) hb)
      (wilsonTop_pos N (scaledSpatial d c) hb) (NeZero.pos d) (NeZero.pos m) hmn hnv
  · exact hCpow
  · exact hLpow
  · exact hcond

/-- Sound actual spatial update R2+R2'. The four permutation witnesses
are checked on the full original time/space extents, not assumed
equalities of unrelated spectral data. -/
theorem ratio_R2_sharp {t m n v:ℕ}[NeZero t][NeZero m][NeZero n][NeZero v]
    {a b c₁ c₂:SectionSizes}
    (hmn:m<n)(hnv:n<v)
    (h₁:SameBox t a n c₁)(h₂:SameBox t b v c₁)
    (h₃:SameBox (2*t) a n c₂)(h₄:SameBox (2*t) b v c₂)
    {A P Y E C L:ℝ}(hA:0≤A)(hP:0≤P)
    (hY:0<Y)(hE:0<E)(hC:0≤C)(hL:0≤L)
    (h:subboxRatio N d hb t a≤A)
    (hy:subboxTail N d hb n c₂≤Y)(he:subboxTail N d hb m c₂≤E)
    (hCpow:Y^(v-n)≤C^(n-m)*E^(v-n))
    (hLpow:L^(n-m)*E^(v-n)≤Y^(v-m))
    (hcond:((v-m:ℕ):ℝ)/((n-m:ℕ):ℝ)*C<((v:ℝ)/(n:ℝ))/(1+Y))
    (hcert:A^v*(1+Y)^v≤P^n*(1+L)^n):
    subboxRatio N d hb t b≤P:=by
  have hz₁:=subboxZ_pos N d hb n c₁
  have hz₂:=subboxZ_pos N d hb v c₂
  have hz₃:=subboxZ_pos N d hb n c₂
  have hZ:subboxZ N d hb v c₁^n≤subboxZ N d hb n c₁^v:=
    scaled_trace_power_comparison (transfer N (scaledSpatial d c₁) hb) (NeZero.pos d)
      (NeZero.pos n) hnv.le
  have hcorr:=subbox_correction_le N d hb c₂ hmn hnv hY hE hC hL hy he hCpow hLpow hcond
  have H:subboxRatio N d hb t b^n≤subboxRatio N d hb t a^v*
      (subboxZ N d hb n c₂^v/subboxZ N d hb v c₂^n):=by
    unfold subboxRatio
    rw [subboxZ_perm N d hb h₁,subboxZ_perm N d hb h₂,subboxZ_perm N d hb h₃,subboxZ_perm N d hb h₄,div_pow,div_pow]
    have hZ2:=pow_le_pow_left₀ (pow_nonneg (subboxZ_pos N d hb v c₁).le n) hZ 2
    have hZ2':(subboxZ N d hb v c₁^2)^n≤(subboxZ N d hb n c₁^2)^v:=by
      simpa only [←pow_mul,Nat.mul_comm n 2,Nat.mul_comm v 2] using hZ2
    calc
      _≤(subboxZ N d hb n c₁^2)^v/subboxZ N d hb v c₂^n:=
        div_le_div_of_nonneg_right hZ2' (pow_nonneg hz₂.le _)
      _=_:=by field_simp [pow_ne_zero _ hz₂.ne',pow_ne_zero _ hz₃.ne']
  apply (pow_le_pow_iff_left₀ (subboxRatio_pos N d hb t b).le hP (NeZero.ne n)).mp
  refine H.trans (?_:subboxRatio N d hb t a^v*(subboxZ N d hb n c₂^v/subboxZ N d hb v c₂^n)≤P^n)
  calc
    _≤A^v*((1+Y)^v/(1+L)^n):=
      mul_le_mul (pow_le_pow_left₀ (subboxRatio_pos N d hb t a).le h _) hcorr
        (by positivity) (pow_nonneg hA _)
    _≤_:=by
      rw [←mul_div_assoc]
      exact (div_le_iff₀ (by positivity)).mpr hcert

/-- The final time-direction doubling of the actual large cross-section. -/
theorem ratio_final_sharp {m n:ℕ}[NeZero m][NeZero n](c:SectionSizes)
    (hmn:m<n)
    {P Y E C L:ℝ}(hP:0≤P)(hY:0<Y)(hE:0<E)(hC:0≤C)(hL:0≤L)
    (hy:subboxTail N d hb n c≤Y)(he:subboxTail N d hb m c≤E)
    (hCpow:Y^(2*n-n)≤C^(n-m)*E^(2*n-n))
    (hLpow:L^(n-m)*E^(2*n-n)≤Y^(2*n-m))
    (hcond:((2*n-m:ℕ):ℝ)/((n-m:ℕ):ℝ)*C<((2*n:ℕ):ℝ)/(n:ℝ)/(1+Y))
    (hcert:(1+Y)^(2*n)≤P^n*(1+L)^n):
    subboxRatio N d hb n c≤P:=by
  have h:=subbox_correction_le N d hb c hmn (by have:=NeZero.pos n;omega : n<2*n)
    hY hE hC hL hy he hCpow hLpow hcond
  have hZ:subboxZ N d hb n c^(2*n)/(subboxZ N d hb (2*n) c)^n=
      (subboxRatio N d hb n c)^n:=by
    unfold subboxRatio
    rw [div_pow,pow_mul]
  rw [hZ] at h
  exact (pow_le_pow_iff_left₀ (subboxRatio_pos N d hb n c).le hP (NeZero.ne n)).mp
    (h.trans ((div_le_iff₀ (by positivity)).mpr hcert))

end TruthMines.Results.YangMills4DMassGap.SubboxThreshold
