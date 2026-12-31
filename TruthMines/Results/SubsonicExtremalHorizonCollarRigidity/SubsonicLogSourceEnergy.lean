/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualLogSystem
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicAngularEnergyComparison

/-!
# Genuine squared source energy of the coupled log system

The componentwise actual differentiated wave and transport
estimates control all components by the same finite variation
sum. Finite Cauchy-Schwarz gives the required squared energy
bound, with the cardinalities of the actual tensor and
transported component types. No component is omitted.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)

def logFieldEnergy (Γ:E4→ℝ) (sgn:ℝ) (z:E):ℝ :=
  ∑ s:SubsonicVariationIndex,(P.logVariation Γ sgn s z)^2

def logWaveSourceEnergy (Γ:E4→ℝ) (sgn:ℝ) (z:E):ℝ :=
  ∑ i:I,∑ j:Fin 3→I,
    (coordinateScalarWave (c.chartLogMetric g Γ sgn) (P.logVariation Γ sgn (.curv i j)) z)^2

def logTransportSourceEnergy (Γ:E4→ℝ) (sgn:ℝ) (z:E):ℝ :=
  ∑ q:TransportedIndex,(D 1 (P.logVariation Γ sgn q.toVariation) z)^2

lemma logFieldEnergy_nonneg (Γ:E4→ℝ) (sgn:ℝ) (z:E):0≤P.logFieldEnergy Γ sgn z :=
  Finset.sum_nonneg fun _ _=>sq_nonneg _

theorem logSourceEnergy_bound {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (hP:P.Periodic Ω)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆P.W):
    ∃ C≥1,∀ sgn:ℝ,sgn=1∨sgn= -1→∀ z∈P.logDomain Γ,
      c.chartAffineFromLog Γ sgn z∈K→
      P.logWaveSourceEnergy Γ sgn z+P.logTransportSourceEnergy Γ sgn z≤
        C*P.logFieldEnergy Γ sgn z :=by
  obtain ⟨A,hA,h⟩:=P.logSystem_pointwise_bounds hg hΩ hP hK hKW
  let n:ℝ:=Fintype.card SubsonicVariationIndex
  let m:ℝ:=(Fintype.card I:ℝ)*(Fintype.card (Fin 3→I):ℝ)
  let k':ℝ:=Fintype.card TransportedIndex
  let C:=1+(m+k')*(A^2*n)
  have hn:0≤n:=Nat.cast_nonneg _
  have hm:0≤m:=by unfold m;positivity
  have hk':0≤k':=Nat.cast_nonneg _
  have hC:1≤C:=by
    unfold C
    exact le_add_of_nonneg_right (mul_nonneg (add_nonneg hm hk') (mul_nonneg (sq_nonneg A) hn))
  refine ⟨C,hC,?_⟩
  intro sgn hs z hz hk
  let f:=fun s=>P.logVariation Γ sgn s z
  let Q:=P.logFieldEnergy Γ sgn z
  have hQ:0≤Q:=P.logFieldEnergy_nonneg Γ sgn z
  have hcs:(∑ s:SubsonicVariationIndex,|f s|)^2≤n*Q:=finite_abs_sum_sq_bound f
  have hbound{x:ℝ}(hx:|x|≤A*(∑ s:SubsonicVariationIndex,|f s|)):
      x^2≤A^2*n*Q:=by
    have h2:=pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs,mul_pow] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_left hcs (sq_nonneg A)).trans_eq (by ring))
  obtain ⟨hW,hT⟩:=h sgn hs z hz hk
  have hWave:P.logWaveSourceEnergy Γ sgn z≤m*(A^2*n*Q):=by
    unfold logWaveSourceEnergy
    calc
      _≤∑ i:I,∑ j:Fin 3→I,A^2*n*Q:=Finset.sum_le_sum fun i _=>
        Finset.sum_le_sum fun j _=>hbound (hW i j)
      _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];unfold m;ring
  have hTrans:P.logTransportSourceEnergy Γ sgn z≤k'*(A^2*n*Q):=by
    unfold logTransportSourceEnergy
    calc
      _≤∑ q:TransportedIndex,A^2*n*Q:=Finset.sum_le_sum fun q _=>hbound (hT q)
      _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];rfl
  exact (add_le_add hWave hTrans).trans (by
    change _≤C*Q
    unfold C
    nlinarith only [hQ])

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
