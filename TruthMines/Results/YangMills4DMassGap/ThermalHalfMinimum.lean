/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ThermalFourierChord
import all TruthMines.Results.YangMills4DMassGap.ThermalFourierChord
import Mathlib.Tactic

/-! # The actual noncontact transfer covariance is minimal at half period -/

@[expose] public noncomputable section
set_option autoImplicit false
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace
namespace TruthMines.Results.YangMills4DMassGap.LogFrequency

private theorem paired_power_minimum (a b:ℝ)(ha:0≤a)(hb:0≤b){k n:ℕ}(hn:n≤2*k):
    2*a^k*b^k≤a^(2*k-n)*b^n+b^(2*k-n)*a^n:=by
  let X:=a^(2*k-n)*b^n
  let Y:=b^(2*k-n)*a^n
  let Z:=a^k*b^k
  have hX:0≤X:=by dsimp [X];positivity
  have hY:0≤Y:=by dsimp [Y];positivity
  have hZ:0≤Z:=by dsimp [Z];positivity
  have hXY:X*Y=Z^2:=by
    dsimp [X,Y,Z]
    rw [show a^(2*k-n)*b^n*(b^(2*k-n)*a^n)=
      (a^(2*k-n)*a^n)*(b^(2*k-n)*b^n) by ring,←pow_add,←pow_add,show 2*k-n+n=2*k by omega,
      mul_pow,←pow_mul,Nat.mul_comm k 2,←pow_mul,Nat.mul_comm k 2]
  have H:(2*Z)^2≤(X+Y)^2:=by nlinarith [sq_nonneg (X-Y)]
  have H':2*Z≤X+Y:=(sq_le_sq₀ (by positivity) (by positivity)).mp H
  exact (show 2*a^k*b^k≤X+Y by dsimp [Z] at H';nlinarith).trans_eq rfl

variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

theorem thermal_half_pair_minimum (T:ThermalTransfer H){k n:ℕ}(hk:0<k)(hn:n<2*k)
    (J:H→L[ℂ]H)(hJ:IsSelfAdjoint J):
    (T.pair (2*k+2) 1 k J).re≤(T.pair (2*k+2) 1 n J).re:=by
  let p:=2*k+2
  have hp:0<p:=by omega
  have hmid:2*1+k<p:=by omega
  have hnn:2*1+n<p:=by omega
  have hterm(ij:T.Index×T.Index):2*T.weight p 1 k J ij≤
      T.weight p 1 n J ij+T.weight p 1 n J (ij.2,ij.1):=by
    let a:=T.value ij.1
    let b:=T.value ij.2
    let d:=‖⟪T.basis ij.2,J (T.basis ij.1)⟫_ℂ‖^2
    have hZ:0<T.Z p:=T.pos p hp
    have hNorm:‖⟪T.basis ij.1,J (T.basis ij.2)⟫_ℂ‖=‖⟪T.basis ij.2,J (T.basis ij.1)⟫_ℂ‖:=by
      rw [←J.adjoint_inner_left,hJ.adjoint_eq,norm_inner_symm]
    unfold ThermalTransfer.weight
    rw [hNorm,show p-(2*1+k)=k by dsimp [p];omega,show p-(2*1+n)=2*k-n by dsimp [p];omega]
    change 2*(a^k/T.Z p*b^k*d)≤a^(2*k-n)/T.Z p*b^n*d+b^(2*k-n)/T.Z p*a^n*d
    have H:=paired_power_minimum a b (T.nonneg _) (T.nonneg _) hn.le
    calc
      _=d/T.Z p*(2*a^k*b^k):=by ring
      _≤d/T.Z p*(a^(2*k-n)*b^n+b^(2*k-n)*a^n):=mul_le_mul_of_nonneg_left H (by positivity)
      _=_:=by ring
  have hmidSum:HasSum (T.weight p 1 k J) (T.pair p 1 k J).re:=(T.lehmann hmid J).1
  have hnSum:HasSum (T.weight p 1 n J) (T.pair p 1 n J).re:=(T.lehmann hnn J).1
  have hs:HasSum (fun ij:T.Index×T.Index=>T.weight p 1 n J (ij.2,ij.1)) (T.pair p 1 n J).re:=
    (Equiv.prodComm T.Index T.Index).hasSum_iff.mpr hnSum
  have HH:=hasSum_le hterm (hmidSum.mul_left (2:ℝ)) (hnSum.add hs)
  linarith

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer WilsonThermal
open TruthMines.Results.YangMills4DMassGap.RenyiAngle
open MeasureTheory
variable {S:Fin 3→ℕ}[∀i,NeZero (S i)] {N p:ℕ}[NeZero p]
local notation "Box"=> (Fin.cons p S:Fin 4→ℕ)
variable [∀i:Fin 4,NeZero ((Fin.cons p S:Fin 4→ℕ) i)]

/-- The actual original Wilson slab-score covariance, with the
physical time period even and the comparison restricted to the
noncontact separations. -/
theorem originalScoreCovariance_half_minimum {b:ℝ}(hb:0<b){k t:ℕ}(hp:p=2*k+2)
    (hk:0<k)(ht:1≤t)(ht':t≤p-2):
    originalScoreCovariance (N:=N) (S:=S) b ((k+1:ℕ):ZMod p)≤
      originalScoreCovariance (N:=N) (S:=S) b (t:ZMod p):=by
  let T:=transfer N S hb.le
  let A:=insertedWilsonSlabTransfer (S:=S) (N:=N) b slabScore
  have hA:IsSelfAdjoint A:=inserted_slabScore_selfAdjoint hb
  let m:=∫U,originalSlabScore 0 U ∂wilsonMeasure N Box b
  have hm:T.mean p 1 A=(m:ℂ):=originalSlabScore_mean_eq (p:=p) (N:=N) (S:=S) hb (by omega)
  have hJ:IsSelfAdjoint (T.center p 1 A):=
    TruthMines.Results.YangMills4DMassGap.real_mean_center_selfAdjoint T p A hA m hm
  have hr(u:ℕ)(hu:1≤u)(hu':u≤p-2):
      originalScoreCovariance (N:=N) (S:=S) b (u:ZMod p)=(T.pair p 1 (u-1) (T.center p 1 A)).re:=by
    let jf:Fin p:=⟨u,by omega⟩
    have hj:ZMod.finEquiv p jf=(u:ZMod p):=by
      apply ZMod.val_injective p
      have H:(ZMod.finEquiv p jf).val=jf.val:=by cases p with | zero=>exact Fin.elim0 jf | succ n=>rfl
      rw [H,ZMod.val_natCast_of_lt (by omega)]
    rw [←hj]
    have H:=originalScoreCovariance_eq_thermal (N:=N) (S:=S) hb jf
      (by dsimp [jf]; omega) (by dsimp [jf]; omega)
    have Hre:=congrArg Complex.re H
    exact (show (T.pair p 1 (u-1) (T.center p 1 A)).re =
        originalScoreCovariance (N:=N) (S:=S) b (ZMod.finEquiv p jf) by
      simpa [ThermalTransfer.covariance, jf, T, A] using Hre).symm
  rw [hr (k+1) (by omega) (by omega),hr t ht ht',show k+1-1=k by omega]
  -- Rewrite only the period of the fixed transfer, not its operator.
  have HH:=thermal_half_pair_minimum T hk (show t-1<2*k by omega) _ hJ
  rwa [←hp] at HH

end TruthMines.Results.YangMills4DMassGap.LogFrequency
end
