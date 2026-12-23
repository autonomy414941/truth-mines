module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveCauchy
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveDataJet
/-! # Smooth well-posedness of the quasilinear wave Cauchy problem -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Function Set Filter Finset
open scoped Matrix Matrix.Norms.Operator ContDiff Topology
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
namespace WaveEvolution
namespace CauchyConstruction
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "ST" => EuclideanSpace ℝ (Fin 4)
local notation "V" => EuclideanSpace ℝ
variable {m:ℕ} {A:Principal m} {F:Source m} {Ω:Set X} {W:Set (ST × V (Fin m))} {p:X} {u₀ u₁:X→V (Fin m)}
variable (c:CauchyConstruction A F Ω W p u₀ u₁)

private theorem pullback_converges {α:Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {β:Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] (L:α→L[ℝ] β)
    {N:Set (ℝ×X)} (oN:IsOpen N) {O:Set ST} (sub:MapsTo splitChart O N)
    {f:ℕ→(ℝ×X)→α} {u:(ℝ×X)→α} (sf:∀n,ContDiffOn ℝ ∞ (f n) N) (su:ContDiffOn ℝ ∞ u N)
    (con:ConvergesSmoothlyOn N f u) :
    ConvergesSmoothlyOn O (fun n=>L ∘ f n ∘ splitChart) (L ∘ u ∘ splitChart) := by
  intro j
  let T : ((ℝ×X) [×j]→L[ℝ] α)→L[ℝ] (ST [×j]→L[ℝ] β) :=
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _:Fin j=>ST) α β) L).comp
      (ContinuousMultilinearMap.compContinuousLinearMapL fun _:Fin j=>splitChart.toContinuousLinearMap)
  have tensor (v:(ℝ×X)→α) (sv:ContDiffOn ℝ ∞ v N) {x:ST} (hx:x∈O) :
      iteratedFDeriv ℝ j (L ∘ v ∘ splitChart) x = T (iteratedFDeriv ℝ j v (splitChart x)) := by
    have ds:ContDiffAt ℝ ∞ (v ∘ splitChart) x := (sv.contDiffAt (oN.mem_nhds (sub hx))).comp x splitChart.contDiff.contDiffAt
    have right := splitChart.iteratedFDerivWithin_comp_right v (s:=univ) uniqueDiffOn_univ
      (x:=x) (mem_univ _) j
    simp only [preimage_univ,iteratedFDerivWithin_univ] at right
    rw [L.iteratedFDeriv_comp_left ds (by simp),right];rfl
  have ht:=T.uniformContinuous.comp_tendstoLocallyUniformlyOn ((con j).comp splitChart sub splitChart.continuous.continuousOn)
  exact (ht.congr (fun n x hx=>(tensor (f n) (sf n) hx).symm)).congr_right (fun x hx=>(tensor u su hx).symm)

/-- All nearby raw displacements and velocities use the *same* open spacetime
cylinder and the same physical wave solution map. The neighborhood does not
depend on the data sequence, and convergence controls every mixed derivative. -/
theorem dependence (sym:∀z∈W,(A z).IsSymm) (oΩ:IsOpen Ω)
    (s₀:ContDiffOn ℝ ∞ u₀ Ω) (s₁:ContDiffOn ℝ ∞ u₁ Ω) :
    DataDependence A F Ω W p u₀ u₁ c.domain (c.field u₀ u₁) := by
  let K:=c.chart.coframe
  obtain ⟨δ,hδ,admit⟩:=WaveDataJet.datum_neighborhood K c.chart.smooth_coframe oΩ c.raw.compact
    c.raw.subset_domain 5 c.raw.positive s₀ s₁
  have od:IsOpen c.domain := (isOpen_Ioo.prod Metric.isOpen_ball).preimage splitChart.continuous
  refine ⟨c.raw.K,6,δ,c.domain,c.field,c.raw.compact,c.raw.subset_domain,c.raw.center,hδ,od,c.mem_domain,
    Subset.rfl,fun _ _=>rfl,fun b₀ b₁ sb₀ sb₁ h₀ h₁=>?_⟩
  have near:=admit b₀ b₁ sb₀ sb₁ h₀ h₁
  refine ⟨c.solution sym oΩ sb₀ sb₁ near,fun d₀ d₁ ds cf cg=>?_⟩
  have db (a b:X→V (Fin m)) (sa:ContDiffOn ℝ ∞ a Ω) (sb:ContDiffOn ℝ ∞ b Ω):
      ContDiffOn ℝ ∞ (datum K a b) Ω :=
    datum_smooth K a b oΩ sa sb (U:=univ) c.chart.smooth_coframe.contDiffOn (fun _ _=>mem_univ _)
  have pt := (c.raw.solve (datum K b₀ b₁) (db b₀ b₁ sb₀ sb₁) near).2.2.2
    (fun n=>datum K (d₀ n) (d₁ n)) (fun n=>db _ _ (ds n).1 (ds n).2)
    (WaveDataJet.datum_convergence K c.chart.smooth_coframe oΩ (fun n=>(ds n).1) (fun n=>(ds n).2) sb₀ sb₁ cf cg)
  have sub : MapsTo splitChart c.domain c.raw.N :=
    fun x hx=>c.tube _ ⟨hx.1.1.le,hx.1.2.le⟩ _ hx.2
  exact pullback_converges (readSlot none) c.raw.open_domain sub (fun _=>c.raw.regular _) (c.raw.regular _) pt

end CauchyConstruction

/-- Local smooth well-posedness of the original nonlinear second-order wave
equation, with genuine mixed-coefficient principal part and first-jet source.
Existence, comparison against every smooth competing germ, and continuity of
one fixed common-neighborhood solution operator are all conclusions. -/
theorem smooth_quasilinear_wave_local_cauchy : smoothQuasilinearWaveLocalCauchy := by
  intro m _ A F Ω W p u₀ u₁ oΩ hp oW hW s₀ s₁ sA sF sym time space
  obtain ⟨c⟩:=construction_exists A F Ω W p u₀ u₁ oΩ hp oW hW s₀ s₁ sA sF sym time space
  refine ⟨c.domain,c.field u₀ u₁,c.mem_domain,c.solution sym oΩ s₀ s₁
    (fun _ _ _ _=>by simpa only [dist_self] using c.raw.positive),?_,c.dependence sym oΩ s₀ s₁⟩
  exact fun _ _ hn sol=>c.unique_germ sym oΩ hp s₀ s₁ hn sol

end WaveEvolution
end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
