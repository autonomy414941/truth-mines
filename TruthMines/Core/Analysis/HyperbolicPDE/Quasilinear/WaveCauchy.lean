module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.LocalTransportData
/-!
# Local Cauchy construction for the nonlinear wave system

The positive coframe reduction and the nonlinear symmetric Cauchy theorem
produce an actual jointly smooth solution of the unreduced second-order PDE on
a single two-sided spacetime cylinder. No linear or nonlinear existence theorem
is passed to the construction as an assumption. Compare Hughes–Kato–Marsden,
*Quasi-linear second-order hyperbolic systems with applications to nonlinear
elastodynamics and general relativity*, Arch. Rational Mech. Anal. 63 (1977).
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Function Set Filter Finset
open scoped Matrix Matrix.Norms.Operator ContDiff Topology
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
namespace WaveEvolution
local notation "ST" => EuclideanSpace ℝ (Fin 4)
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "V" => EuclideanSpace ℝ

/-- The actual symmetric Cauchy family and one fixed cylinder for the original
second-order problem. This object is constructed from the original principal
and local Cauchy data, without any existence, uniqueness or energy oracle. -/
structure CauchyConstruction {m:ℕ} (A:Principal m) (F:Source m) (Ω:Set X)
    (W:Set (ST × V (Fin m))) (p:X) (u₀ u₁:X→V (Fin m)) where
  chart : WaveChart A W
  center : (initialSlice p,u₀ p) ∈ chart.region
  raw : LocalCone.SymmetricCauchyFamily (EuclideanSpace.basisFun (Fin 3) ℝ)
    (flux A chart.coframe) (forcing A F chart.coframe chart.inverse) (chartPhase ⁻¹' chart.region)
    Ω p (datum chart.coframe u₀ u₁)
  τ : ℝ
  positive : 0<τ
  tube : ∀t∈Icc (-τ) τ,∀y∈Metric.ball p τ,(t,y)∈raw.N

theorem construction_exists {m:ℕ} (A:Principal m) (F:Source m) (Ω:Set X)
    (W:Set (ST × V (Fin m))) (p:X) (u₀ u₁:X→V (Fin m)) (oΩ:IsOpen Ω) (hp:p∈Ω)
    (oW:IsOpen W) (hW:(initialSlice p,u₀ p)∈W) (s₀:ContDiffOn ℝ ∞ u₀ Ω) (s₁:ContDiffOn ℝ ∞ u₁ Ω)
    (sA:∀i j,ContDiffOn ℝ ∞ (fun q=>A q i j) W) (sF:ContDiffOn ℝ ∞ F {q|(q.1,q.2.1)∈W})
    (sym:∀z∈W,(A z).IsSymm) (time:A (initialSlice p,u₀ p) 0 0<0)
    (space:∀ v:Fin 3→ℝ,v≠0 → 0<∑i,∑j,A (initialSlice p,u₀ p) i.succ j.succ*v i*v j) :
    Nonempty (CauchyConstruction A F Ω W p u₀ u₁) := by
  obtain ⟨c,center⟩:=waveChart_exists A oW hW sA sym time space
  obtain ⟨reg,src⟩:=c.regularity F sA sF
  let d:=datum c.coframe u₀ u₁
  have sd:ContDiffOn ℝ ∞ d Ω:=datum_smooth c.coframe u₀ u₁ oΩ s₀ s₁
    (U:=univ) c.smooth_coframe.contDiffOn (fun _ _=>mem_univ _)
  have equal:chartPhase (((0:ℝ),p),d p)=(initialSlice p,u₀ p):=
    Prod.ext (splitChart.injective ((splitChart.apply_symm_apply ((0:ℝ),p)).trans (split_initial p).symm)) (datum_value _ _ _ _)
  obtain ⟨raw⟩:=LocalCone.smooth_local_symmetric_wellposed (EuclideanSpace.basisFun (Fin 3) ℝ)
    (flux A c.coframe) (forcing A F c.coframe c.inverse) (chartPhase ⁻¹' c.region)
    (c.open_region.preimage chartPhase_smooth.continuous) reg src (fun q _ i=>flux_isSymmetric _ _ i q)
    Ω oΩ p hp d sd (by change chartPhase (((0:ℝ),p),d p)∈c.region; rwa [equal])
  obtain ⟨τ,tp,tube⟩:=inner_tube raw.open_domain raw.origin
  exact ⟨⟨c,center,raw,τ,tp,tube⟩⟩

namespace CauchyConstruction
variable {m:ℕ} {A:Principal m} {F:Source m} {Ω:Set X} {W:Set (ST × V (Fin m))} {p:X} {u₀ u₁:X→V (Fin m)}
variable (c:CauchyConstruction A F Ω W p u₀ u₁)

def domain : Set ST := cylinder c.τ (Metric.ball p c.τ)
def field (v₀ v₁:X→V (Fin m)) (x:ST) : V (Fin m) :=
  readSlot none (c.raw.S (datum c.chart.coframe v₀ v₁) (splitChart x))

theorem mem_domain : initialSlice p∈c.domain := by
  change splitChart (initialSlice p) ∈ Ioo (-c.τ) c.τ ×ˢ Metric.ball p c.τ
  rw [split_initial]
  exact ⟨⟨neg_lt_zero.mpr c.positive,c.positive⟩,Metric.mem_ball_self c.positive⟩

theorem solution (sym:∀z∈W,(A z).IsSymm) (oΩ:IsOpen Ω) {v₀ v₁:X→V (Fin m)}
    (s₀:ContDiffOn ℝ ∞ v₀ Ω) (s₁:ContDiffOn ℝ ∞ v₁ Ω)
    (near:JetClose c.raw.K 5 c.raw.ε (datum c.chart.coframe u₀ u₁) (datum c.chart.coframe v₀ v₁)) :
    IsSolution A F Ω W v₀ v₁ c.domain (c.field v₀ v₁) := by
  let d:=datum c.chart.coframe v₀ v₁
  have sd:ContDiffOn ℝ ∞ d Ω:=datum_smooth _ _ _ oΩ s₀ s₁ (U:=univ) c.chart.smooth_coframe.contDiffOn
    (fun _ _=>mem_univ _)
  have q:=c.raw.solve d sd near
  exact solution_of_evolution A F c.chart sym Ω v₀ v₁ c.raw.open_domain (c.raw.S d) (c.raw.regular d)
    q.1 (fun x h=>(q.2.1 x h).2) c.positive Metric.isOpen_ball c.tube

end CauchyConstruction

/-- Smooth local existence for common-principal quasilinear wave systems,
including arbitrary mixed time-space entries and smooth first-jet forcing, for
arbitrary smooth local initial data. This theorem does not stop at the first-order
reduction, nor does it assume that the reduction is solvable. -/
theorem smooth_wave_exists {m:ℕ} (A:Principal m) (F:Source m) (Ω:Set X)
    (W:Set (ST × V (Fin m))) (p:X) (u₀ u₁:X→V (Fin m)) (oΩ:IsOpen Ω) (hp:p∈Ω)
    (oW:IsOpen W) (hW:(initialSlice p,u₀ p)∈W) (s₀:ContDiffOn ℝ ∞ u₀ Ω) (s₁:ContDiffOn ℝ ∞ u₁ Ω)
    (sA:∀i j,ContDiffOn ℝ ∞ (fun q=>A q i j) W) (sF:ContDiffOn ℝ ∞ F {q|(q.1,q.2.1)∈W})
    (sym:∀z∈W,(A z).IsSymm) (time:A (initialSlice p,u₀ p) 0 0<0)
    (space:∀ v:Fin 3→ℝ,v≠0 → 0<∑i,∑j,A (initialSlice p,u₀ p) i.succ j.succ*v i*v j) :
    ∃N:Set ST,∃u:ST→V (Fin m),initialSlice p∈N ∧ IsSolution A F Ω W u₀ u₁ N u := by
  obtain ⟨c⟩:=construction_exists A F Ω W p u₀ u₁ oΩ hp oW hW s₀ s₁ sA sF sym time space
  exact ⟨c.domain,c.field u₀ u₁,c.mem_domain,c.solution sym oΩ s₀ s₁ (fun _ _ _ _=>by simpa only [dist_self] using c.raw.positive)⟩

/-- The compatible packed first-order state of an arbitrary smooth wave field.
This is used for comparison; a competitor is never required to be constructed
by the symmetric evolution solver. -/
def frameLift {m:ℕ} (K:ST × V (Fin m)→SpatialFrame.Mat 3) (u:ST→V (Fin m))
    (x:ST) : EuclideanSpace ℝ (StateIndex m) :=
  WithLp.toLp 2 fun i=>match i.1 with
    | none => u x i.2
    | some a => waveFrame K u a x i.2

@[simp] theorem read_frameLift {m:ℕ} (K:ST × V (Fin m)→SpatialFrame.Mat 3)
    (u:ST→V (Fin m)) (x:ST) : readSlot none (frameLift K u x)=u x := rfl

@[simp] theorem read_frameLift_framed {m:ℕ} (K:ST × V (Fin m)→SpatialFrame.Mat 3)
    (u:ST→V (Fin m)) (x:ST) (a:Option (Fin 3)) :
    readSlot (some a) (frameLift K u x)=waveFrame K u a x := rfl

theorem frameLift_smooth {m:ℕ} (K:ST × V (Fin m)→SpatialFrame.Mat 3) (u:ST→V (Fin m))
    {N:Set ST} (oN:IsOpen N) (su:ContDiffOn ℝ ∞ u N) (sK:ContDiff ℝ ∞ K) :
    ContDiffOn ℝ ∞ (frameLift K u) N := by
  have frame := sK.comp_contDiffOn (contDiffOn_id.prodMk su)
  apply (contDiffOn_piLp 2).2
  rintro ⟨a,c⟩
  have co := (EuclideanSpace.proj c : V (Fin m)→L[ℝ]ℝ).contDiff.comp_contDiffOn su
  have grad : ContDiffOn ℝ ∞ (fderiv ℝ (fun y=>u y c)) N := fun x h=>
    ((co.contDiffAt (oN.mem_nhds h)).fderiv_right (by simp)).contDiffWithinAt
  have jet (j:Fin 4) : ContDiffOn ℝ ∞ (fun x=>chartJet (fun y=>u y c) x j) N :=
    grad.clm_apply contDiffOn_const
  cases a with
  | none => exact co
  | some a =>
    cases a with
    | none => exact jet 0
    | some i =>
      change ContDiffOn ℝ ∞ (fun x=>∑ k:Fin 3,K (x,u x) i k * chartJet (fun y=>u y c) x k.succ) N
      apply ContDiffOn.sum
      intro k _
      let l:= (Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap
      exact (l.contDiff.comp_contDiffOn frame).mul (jet k.succ)

theorem frameLift_packedAt {m:ℕ} (A:Principal m) (F:Source m) {W:Set (ST × V (Fin m))}
    (c:WaveChart A W) (sym:∀z∈W,(A z).IsSymm) {u:ST→V (Fin m)} {N:Set ST}
    (oN:IsOpen N) (su:ContDiffOn ℝ ∞ u N) {x:ST} (hx:x∈N) (phase:(x,u x)∈c.region)
    (eq:WaveEquation A F u x) : packedAt A F c.coframe c.inverse (frameLift c.coframe u) x := by
  have du := (frameLift_smooth _ _ oN su c.smooth_coframe).contDiffAt (oN.mem_nhds hx)
  apply (packedAt_iff_firstOrder A F _ _ _ _ (du.differentiableAt (by simp))).2
  change FirstOrderWaveAt A F c.coframe c.inverse u (waveFrame c.coframe u) x
  have h := c.factors _ phase
  apply (waveEquation_iff_firstOrder A F _ _ u x ((su.contDiffAt (oN.mem_nhds hx)).of_le (by simp))
    _ h.1.ne (sym _ (c.subset_domain phase)) h.2.2 h.2.1).1 eq
  intro i k
  let l:SpatialFrame.Mat 3→L[ℝ]ℝ := (Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap
  exact (l.contDiff.comp c.smooth_coframe).differentiable (by simp) _

theorem frameLift_initial {m:ℕ} (K:ST × V (Fin m)→SpatialFrame.Mat 3)
    (u:ST→V (Fin m)) (v₀ v₁:X→V (Fin m)) (y:X)
    (du:DifferentiableAt ℝ u (initialSlice y))
    (trace:(u ∘ initialSlice)=ᶠ[𝓝 y] v₀) (vel:chartJet u (initialSlice y) 0=v₁ y) :
    frameLift K u (initialSlice y)=datum K v₀ v₁ y := by
  ext ⟨a,c⟩
  have pos:u (initialSlice y)=v₀ y := trace.eq_of_nhds
  cases a with
  | none => exact congrArg (fun v:V (Fin m)=>v c) pos
  | some a =>
    cases a with
    | none => exact (coordinate_jet u du 0 c).trans (congrArg (fun v:V (Fin m)=>v c) vel)
    | some i =>
      have sc:(fun z:X=>u (initialSlice z) c)=ᶠ[𝓝 y](fun z=>v₀ z c) :=
        trace.mono fun _ e=>congrArg (fun v:V (Fin m)=>v c) e
      have dc := (EuclideanSpace.proj c:V (Fin m)→L[ℝ]ℝ).differentiableAt.comp _ du
      change (∑k:Fin 3,K (initialSlice y,u (initialSlice y)) i k * chartJet (fun z=>u z c) (initialSlice y) k.succ)=_
      simp only [pos,datum,PiLp.toLp_apply]
      apply sum_congr rfl
      intro k _
      exact congrArg (_ * ·) ((initial_spatial_jet (fun z=>u z c) y dc k).trans
        (congrArg (fun L:X→L[ℝ]ℝ=>L (EuclideanSpace.single k 1)) sc.fderiv_eq))

namespace CauchyConstruction
variable {m:ℕ} {A:Principal m} {F:Source m} {Ω:Set X} {W:Set (ST × V (Fin m))} {p:X} {u₀ u₁:X→V (Fin m)}
variable (c:CauchyConstruction A F Ω W p u₀ u₁)

/-- Every smooth local wave competitor agrees with the constructed wave near
the initial point. No integrability or energy condition is imposed on it. -/
theorem unique_germ (sym:∀z∈W,(A z).IsSymm) (oΩ:IsOpen Ω) (hp:p∈Ω)
    (s₀:ContDiffOn ℝ ∞ u₀ Ω) (s₁:ContDiffOn ℝ ∞ u₁ Ω)
    {N':Set ST} {v:ST→V (Fin m)} (hn:initialSlice p∈N') (sol:IsSolution A F Ω W u₀ u₁ N' v) :
    ∃ O:Set ST,IsOpen O ∧ initialSlice p∈O ∧ O⊆c.domain∩N' ∧ EqOn (c.field u₀ u₁) v O := by
  let K:=c.chart.coframe
  let D:=c.chart.inverse
  let d:=datum K u₀ u₁
  let L:=frameLift K v
  let H:=L ∘ splitChart.symm
  let G:=fun x:ST=>(x,v x)
  let P:=N'∩interior (G ⁻¹' c.chart.region)
  let U:=splitChart.symm ⁻¹' P
  have oP:IsOpen P:=sol.1.inter isOpen_interior
  have oU:IsOpen U:=oP.preimage splitChart.symm.continuous
  have heq:= (sol.2.2.2 p hp hn).1
  have graph:ContinuousAt G (initialSlice p) :=
    continuousAt_id.prodMk ((sol.2.1.contDiffAt (sol.1.mem_nhds hn)).continuousAt)
  have ph:G (initialSlice p) ∈ c.chart.region := by simpa [G,heq] using c.center
  have init:initialSlice p∈P := ⟨hn,mem_interior_iff_mem_nhds.mpr (graph (c.chart.open_region.mem_nhds ph))⟩
  have coord0 (y:X) : splitChart.symm ((0:ℝ),y)=initialSlice y :=
    splitChart.injective ((splitChart.apply_symm_apply ((0:ℝ),y)).trans (split_initial y).symm)
  have initU : ((0:ℝ),p)∈U := by change splitChart.symm ((0:ℝ),p)∈P; rwa [coord0]
  have sL:ContDiffOn ℝ ∞ L N' :=frameLift_smooth _ _ sol.1 sol.2.1 c.chart.smooth_coframe
  have sH:ContDiffOn ℝ ∞ H U := sL.comp splitChart.symm.contDiff.contDiffOn (fun q h=>h.1)
  let B := Ω∩initialSlice ⁻¹' N'
  have oB:IsOpen B:=oΩ.inter (sol.1.preimage initialSlice_smooth.continuous)
  have bp:p∈B:=⟨hp,hn⟩
  have trace : ∀ᶠ y in 𝓝 p,H (0,y)=d y := by
    filter_upwards [oB.mem_nhds bp] with y hy
    change frameLift K v (splitChart.symm (0,y))=_
    rw [coord0]
    refine frameLift_initial _ _ _ _ y ((sol.2.1.contDiffAt (sol.1.mem_nhds hy.2)).differentiableAt (by simp)) ?_
      (sol.2.2.2 y hy.1 hy.2).2
    filter_upwards [oB.mem_nhds hy] with z hz using (sol.2.2.2 z hz.1 hz.2).1
  have evol (q:ℝ×X) (hq:q∈U) : HasDerivAt (fun t=>H (t,q.2))
      (physicalTransport (EuclideanSpace.basisFun (Fin 3) ℝ) (flux A K) (forcing A F K D) q.1
        (fun y=>H (q.1,y)) q.2) q.1 := by
    let x:=splitChart.symm q
    have xs:splitChart x=q:=splitChart.apply_symm_apply _
    have xu:x∈P := hq
    have packed := frameLift_packedAt A F c.chart sym sol.1 sol.2.1 xu.1
      (show x∈G ⁻¹' c.chart.region from interior_subset xu.2) (sol.2.2.1 x xu.1).2
    have dH:DifferentiableAt ℝ H (splitChart x) := xs ▸ (sH.contDiffAt (oU.mem_nhds hq)).differentiableAt (by simp)
    have same:H ∘ splitChart=L := funext fun z=>congrArg L (splitChart.symm_apply_apply z)
    have claim := (packedAt_iff_evolution A F K D H x dH).1 (by rw [same]; exact packed)
    simpa only [xs] using claim
  have sd:ContDiffOn ℝ ∞ d Ω:=datum_smooth _ _ _ oΩ s₀ s₁ (U:=univ) c.chart.smooth_coframe.contDiffOn
    (fun _ _=>mem_univ _)
  have near:JetClose c.raw.K 5 c.raw.ε d d := fun _ _ _ _=>by simpa only [dist_self] using c.raw.positive
  have agree: c.raw.S d =ᶠ[𝓝 ((0:ℝ),p)] H := (c.raw.solve d sd near).2.2.1 p c.raw.origin U H oU initU sH trace evol
  have chart_t : Tendsto splitChart (𝓝 (initialSlice p)) (𝓝 ((0:ℝ),p)) := by
    rw [←split_initial p]
    exact splitChart.continuous.continuousAt
  have wave_agree : c.field u₀ u₁ =ᶠ[𝓝 (initialSlice p)] v := by
    filter_upwards [chart_t.eventually agree] with x hx
    change readSlot none (c.raw.S d (splitChart x))=v x
    rw [hx]
    change readSlot none (frameLift K v (splitChart.symm (splitChart x)))=v x
    rw [splitChart.symm_apply_apply,read_frameLift]
  have od:IsOpen c.domain := (isOpen_Ioo.prod Metric.isOpen_ball).preimage splitChart.continuous
  have both : (c.domain ∩ N')∩{x|c.field u₀ u₁ x=v x} ∈ 𝓝 (initialSlice p) :=
    inter_mem ((od.inter sol.1).mem_nhds ⟨c.mem_domain,hn⟩) wave_agree
  obtain ⟨O,sub,openO,inO⟩ := mem_nhds_iff.mp both
  exact ⟨O,openO,inO,fun _ hx=>(sub hx).1,fun x hx=>(sub hx).2⟩

end CauchyConstruction

end WaveEvolution
end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
