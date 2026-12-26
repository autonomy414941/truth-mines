/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.UnitPatch
public import TruthMines.Results.TripleProductFiberObstruction.ConstantWave
public import TruthMines.Results.TripleProductFiberObstruction.VectorIntertwining

/-!
# The one-channel lift through the vector operation and delivery

For any bounded map on the scalar multiplicities, realize its action
on the Chart.origin channel by a compact geometric packet. For a continuous
representative, realize the resulting table by a compact lift.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open Matrix MeasureTheory Filter Topology
open scoped Classical

variable {D : InducingData} (P : UnitPatch D)
  {U : Type} [MeasurableSpace U] {ν : Measure U}

private def UnitPatch.packetTest (a : Multiplicity ν) : Lifted D ν Chart.origin.L where
  A := P.A
  B := P.B
  V := P.V
  compact := P.compact
  degree := P.degree
  test := ⟨fun _ => (Measure.haar.real P.V)⁻¹ • a,continuous_const⟩

private lemma UnitPatch.packet_eq (a : Multiplicity ν) (p : Label) :
    packet Chart.origin (P.packetTest a) p (P.packetTest a).test = a := by
  let μ := (Measure.haar : Measure Lift).prod unitMass
  have hv : μ.real (P.V ×ˢ Set.univ) = Measure.haar.real P.V := by
    rw [Measure.real,Measure.prod_prod,measure_univ,mul_one]
    rfl
  trans ∫ _ in P.V ×ˢ Set.univ, (Measure.haar.real P.V)⁻¹ • a ∂μ
  · apply setIntegral_congr_fun (P.openSet.measurableSet.prod MeasurableSet.univ)
    rintro ⟨z,x⟩ ⟨hz,_⟩
    have hn : ‖(point 0 x : K)‖ = 1 := (point_norm _ x).mpr rfl
    have he : density Chart.origin (P.packetTest a) p z x = 1 := by
      change (1 : ℂ) * P.A.val (p,argument z.2 (point 0 x) * z.1) * P.B.val (p,z.2) /
        ((‖(point 0 x : K)‖ * Real.sqrt ‖(GeneralLinearGroup.det z.2 : K)‖ : ℝ) : ℂ) = 1
      rw [P.main _ hz,P.aux _ hz,P.det _ hz,hn]
      simp
    dsimp only
    rw [he,one_smul]
    rfl
  · rw [setIntegral_const,hv,smul_inv_smul₀ P.vol]

include P in
public lemma UnitPatch.vector (a : Multiplicity ν) (b : BundleMap ν) :
    VectorStepBy D b (single a) (single (baseOp b a)) := by
  intro c
  by_cases hc : c = Chart.origin
  · subst c
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨P.packetTest a,?_⟩
    filter_upwards [single_ae a Chart.origin,single_ae (baseOp b a) Chart.origin] with p h₁ h₂
    simp only [transform_packet,P.packet_eq,↓reduceIte] at h₁ h₂ ⊢
    exact ⟨h₁,h₂⟩
  · rw [single_other _ hc,single_other _ hc]
    exact Submodule.zero_mem _

variable [TopologicalSpace U]

omit [MeasurableSpace U] in
private lemma UnitPatch.output_eq (a : C(U, ℂ)) (p : Label) (c : Channel) (u : U) :
    output D P.A P.B (P.lift a) p c u = if c = Chart.origin then a u else 0 := by
  rcases c with ⟨L,m,χ⟩
  unfold output angularIntegral
  simp only [P.shell,point_norm,integral_mul_const,angular_constant,Chart.origin,Channel.mk.injEq]
  split_ifs <;> simp_all

public lemma UnitPatch.delivered {a : Multiplicity ν} {g : C(U, ℂ)}
    (ha : ∀ᵐ u ∂ν, a u = g u) :
    Delivered ⟨P.A,P.B,P.lift g⟩ (single a) := by
  refine ⟨fun _ => P.lift g,fun _ => single a,?_,?_⟩
  · exact ⟨fun _ _ => Or.inr rfl,fun _ _ => .of_forall fun _ _ _ => rfl⟩
  intro c
  refine ⟨tendsto_const_nhds,fun _ => ?_⟩
  filter_upwards [single_ae a c] with p hp
  filter_upwards [ha,Lp.coeFn_zero ℂ 2 ν] with u hu h₀
  change single a c p u = output D P.A P.B (P.lift g) p c u
  rw [P.output_eq,hp]
  split <;> assumption

end TruthMines.Results.TripleProductFiberObstruction.Chart
