/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.RenyiAngleTraceRates
import all TruthMines.Results.YangMills4DMassGap.RenyiAngleSpectral
import all TruthMines.Results.YangMills4DMassGap.RenyiAngleWindows
import Mathlib.Tactic

/-! # Neutral-sector variance and purity-angle derivative

The neutral restriction is represented by an actual positive thermal
transfer on the sector Hilbert space. Its eigenmode inclusion and
diagonal insertion identity are explicit. The actual ambient
Lehmann covariance bounds the weighted neutral variance, not the
neutral population alone. The trace differentiation hypotheses
at both periods are kept.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Results.YangMills4DMassGap.RenyiAngle
namespace TruthMines.Results.YangMills4DMassGap.NeutralAngle

variable {H H₀:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
  [NormedAddCommGroup H₀][InnerProductSpace ℂ H₀][CompleteSpace H₀]

structure SectorRealization (T:ThermalTransfer H)(T₀:ThermalTransfer H₀)
    (A:H→L[ℂ]H)(A₀:H₀→L[ℂ]H₀) where
  index : T₀.Index ↪ T.Index
  value_eq : ∀i,T₀.value i=T.value (index i)
  diagonal_eq : ∀i,(⟪T₀.basis i,A₀ (T₀.basis i)⟫_ℂ).re=
    (⟪T.basis (index i),A (T.basis (index i))⟫_ℂ).re

variable {T:ThermalTransfer H}{T₀:ThermalTransfer H₀}{A:H→L[ℂ]H}{A₀:H₀→L[ℂ]H₀}

def sectorWeight (T:ThermalTransfer H)(T₀:ThermalTransfer H₀)(p:ℕ):ℝ:=T₀.Z p/T.Z p

theorem sectorWeight_pos {p:ℕ}(hp:0<p):0<sectorWeight T T₀ p:=
  div_pos (T₀.pos p hp) (T.pos p hp)

theorem SectorRealization.mass_eq (S:SectorRealization T T₀ A A₀){p:ℕ}(hp:0<p)(i:T₀.Index):
    T.mass p (S.index i)=sectorWeight T T₀ p*T₀.mass p i:=by
  unfold sectorWeight ThermalTransfer.mass
  rw [S.value_eq i]
  field_simp [(T.pos _ hp).ne',(T₀.pos _ hp).ne']

theorem SectorRealization.score_eq (S:SectorRealization T T₀ A A₀)(p:ℕ)(i:T₀.Index):
    energyScore T₀ p A₀ i=energyScore T p A (S.index i):=by
  unfold energyScore
  rw [S.value_eq i,S.diagonal_eq i]

theorem SectorRealization.weight_le_one (S:SectorRealization T T₀ A A₀){p:ℕ}(hp:0<p):
    sectorWeight T T₀ p≤1:=by
  have hs:=((T.hasSum_mass hp).summable.comp_injective S.index.injective).tsum_le_tsum_of_inj
      S.index S.index.injective (fun i _=>T.mass_nonneg hp i) (fun _=>le_rfl) (T.hasSum_mass hp).summable
  have he:∑'i:T₀.Index,T.mass p (S.index i)=sectorWeight T T₀ p:=by
    simp_rw [S.mass_eq hp,tsum_mul_left,(T₀.hasSum_mass hp).tsum_eq,mul_one]
  rwa [he,(T.hasSum_mass hp).tsum_eq] at hs

/-- Shifting a centered variance adds the square of the shift.
The first-moment zero identity is from the native actual trace. -/
theorem scoreVariance_shift_hasSum (T:ThermalTransfer H){p n:ℕ}(hp:2+n<p)
    (A:H→L[ℂ]H)(v:ℝ):
    HasSum (fun i=>T.mass p i*(energyScore T p A i-v)^2)
      (scoreVariance T p A+((p:ℝ)*(T.mean p 1 A).re-v)^2):=by
  let m:ℝ:=(p:ℝ)*(T.mean p 1 A).re
  have hcenter:HasSum (fun i=>T.mass p i*(energyScore T p A i-m)) 0:=by
    have H:HasSum (fun i=>T.mass p i*energyScore T p A i-T.mass p i*m) (m-1*m):=
      (energyScore_hasSum T p (k:=p) (by omega) A).sub ((T.hasSum_mass (by omega)).mul_right m)
    rw [one_mul,sub_self] at H
    exact H.congr_fun (fun i=>by ring)
  have hvar:HasSum (fun i=>T.mass p i*(energyScore T p A i-m)^2) (scoreVariance T p A):=
    (scoreVariance_summable T hp A).hasSum
  have H:HasSum (fun i=>
      T.mass p i*(energyScore T p A i-m)^2+
      (T.mass p i*(energyScore T p A i-m))*(2*(m-v))+
      T.mass p i*(m-v)^2) (scoreVariance T p A+0*(2*(m-v))+1*(m-v)^2):=
    (hvar.add (hcenter.mul_right _)).add ((T.hasSum_mass (by omega)).mul_right _)
  simpa only [zero_mul,add_zero,one_mul] using H.congr_fun (fun i=>by ring)

private theorem SectorRealization.shifted_sum (S:SectorRealization T T₀ A A₀){p n:ℕ}
    (hp:2+n<p)(v:ℝ):
    (∑'i:T₀.Index,T.mass p (S.index i)*(energyScore T p A (S.index i)-v)^2)=
      sectorWeight T T₀ p*(scoreVariance T₀ p A₀+((p:ℝ)*(T₀.mean p 1 A₀).re-v)^2):=by
  have he:∀i:T₀.Index,T.mass p (S.index i)*(energyScore T p A (S.index i)-v)^2=
      sectorWeight T T₀ p*(T₀.mass p i*(energyScore T₀ p A₀ i-v)^2):=by
    intro i
    rw [S.mass_eq (p:=p) (by omega) i,←S.score_eq p i,mul_assoc]
  simp_rw [he]
  rw [tsum_mul_left,(scoreVariance_shift_hasSum T₀ hp A₀ v).tsum_eq]

/-- Actual normalized sector mass and actual ambient diagonal scores.
The centering discrepancy is nonnegative and can be discarded. -/
theorem SectorRealization.weighted_variance_le (S:SectorRealization T T₀ A A₀){p n:ℕ}
    (hp:2+n<p):
    sectorWeight T T₀ p*scoreVariance T₀ p A₀≤scoreVariance T p A:=by
  let v:ℝ:=(p:ℝ)*(T.mean p 1 A).re
  let f:T.Index→ℝ:=fun i=>T.mass p i*(energyScore T p A i-v)^2
  have hf:Summable f:=scoreVariance_summable T hp A
  have hs:Summable (fun i:T₀.Index=>f (S.index i)):=hf.comp_injective S.index.injective
  have hle:(∑'i:T₀.Index,f (S.index i))≤∑'i:T.Index,f i:=
    hs.tsum_le_tsum_of_inj S.index S.index.injective
      (fun i _=>mul_nonneg (T.mass_nonneg (by omega) i) (sq_nonneg _)) (fun _=>le_rfl) hf
  change (∑'i:T₀.Index,T.mass p (S.index i)*(energyScore T p A (S.index i)-v)^2)≤scoreVariance T p A at hle
  rw [S.shifted_sum hp v] at hle
  have hw:0≤sectorWeight T T₀ p:=(sectorWeight_pos (by omega : 0<p)).le
  have H:scoreVariance T₀ p A₀≤scoreVariance T₀ p A₀+((p:ℝ)*(T₀.mean p 1 A₀).re-v)^2:=
    le_add_of_nonneg_right (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left H hw).trans hle

theorem SectorRealization.neutralAngle_bound (S:SectorRealization T T₀ A A₀)
    {p n:ℕ}(hp:2+n<p)(P Q:ℝ→ℝ)(b:ℝ)
    (hP:P b=T₀.Z p)(hQ:Q b=T₀.Z (2*p))
    (dP:HasDerivAt P ((p:ℝ)*(T₀.mean p 1 A₀).re*T₀.Z p) b)
    (dQ:HasDerivAt Q (2*(p:ℝ)*(T₀.mean (2*p) 1 A₀).re*T₀.Z (2*p)) b)
    (hpos:0<logPurity T₀ p):
    let d:=insertionContrast T₀ p A₀/(2*Real.sqrt (Real.exp (logPurity T₀ p/2)-1))
    HasDerivAt (fun x=>angle (2*Real.log (P x)-Real.log (Q x))) d b ∧
    Real.sqrt (sectorWeight T T₀ p)*|d|≤(p:ℝ)*Real.sqrt (T.covariance p 1 n A).re:=by
  let d:=insertionContrast T₀ p A₀/(2*Real.sqrt (Real.exp (logPurity T₀ p/2)-1))
  have hα: (fun x=>2*Real.log (P x)-Real.log (Q x)) b=logPurity T₀ p:=by simp [hP,hQ,logPurity]
  have hder:=logPartition_derivative_of_trace_rates T₀ (by omega) A₀ P Q b hP hQ dP dQ
  have H:= (logPurity_insertionContrast_bounds T₀ hp A₀).1
  change 2*Real.log (P b)-Real.log (Q b)=logPurity T₀ p at hα
  have hθ:=angle_rate_bound hder (by rw [hα];exact hpos) (by rw [hα];exact H)
  rw [hα] at hθ
  change HasDerivAt _ d b ∧ |d|≤Real.sqrt (scoreVariance T₀ p A₀) at hθ
  refine ⟨hθ.1,?_⟩
  have hW:0≤sectorWeight T T₀ p:=(sectorWeight_pos (by omega)).le
  have hs:=Real.sqrt_le_sqrt (S.weighted_variance_le hp)
  rw [Real.sqrt_mul hW] at hs
  have hV:=Real.sqrt_le_sqrt (scoreVariance_bound T hp A)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity:(0:ℝ)≤p)] at hV
  exact ((mul_le_mul_of_nonneg_left hθ.2 (Real.sqrt_nonneg _)).trans hs).trans hV

/-- The actual derivative in Section 2.1 concerns the neutral
restricted trace, and the ambient variance only bounds it after
multiplying by the square root of the neutral population. -/
theorem SectorRealization.neutralAngle_deriv (S:SectorRealization T T₀ A A₀)
    {p n:ℕ}(hp:2+n<p)(P Q:ℝ→ℝ)(b:ℝ)
    (hP:P b=T₀.Z p)(hQ:Q b=T₀.Z (2*p))
    (dP:HasDerivAt P ((p:ℝ)*(T₀.mean p 1 A₀).re*T₀.Z p) b)
    (dQ:HasDerivAt Q (2*(p:ℝ)*(T₀.mean (2*p) 1 A₀).re*T₀.Z (2*p)) b)
    (hpos:0<logPurity T₀ p):
    Real.sqrt (sectorWeight T T₀ p)*
      |deriv (fun x=>angle (2*Real.log (P x)-Real.log (Q x))) b|≤
        (p:ℝ)*Real.sqrt (T.covariance p 1 n A).re:=by
  have H:=S.neutralAngle_bound hp P Q b hP hQ dP dQ hpos
  dsimp only at H
  rw [H.1.deriv]
  exact H.2

end TruthMines.Results.YangMills4DMassGap.NeutralAngle
end
