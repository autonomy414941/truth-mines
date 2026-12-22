module

public import Mathlib.MeasureTheory.Function.Holder

public import TruthMines.Core.Analysis.HyperbolicPDE.EuclideanSobolevGraph
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyClosedGraph
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.Fourier.FourierTransform

/-!
# Native spatial Sobolev products and continuous coefficient representatives for the Cauchy problem
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory TemperedDistribution FourierTransform Set LineDeriv
open scoped LineDeriv SchwartzMap BesselPotentialSpace BoundedContinuousFunction ENNReal Topology
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A bounded continuous physical coefficient on the full Euclidean slice,
as an actual Lebesgue essential-supremum class. No finite measure assumption. -/
def boundedToEssSup : (E →ᵇ ℂ) →L[ℂ] Lp ℂ ⊤ (volume : Measure E) := by
  let v := fun u : E →ᵇ ℂ => (u.memLp_top (μ:=volume)).toLp (u:E→ℂ)
  have val (u : E →ᵇ ℂ) : ⇑(v u)=ᵐ[volume] u := (u.memLp_top (μ:=volume)).coeFn_toLp
  let L : (E →ᵇ ℂ)→ₗ[ℂ] Lp ℂ ⊤ (volume:Measure E) := {
    toFun := v
    map_add' := fun u w => by
      apply Lp.ext
      filter_upwards [val (u+w),val u,val w,Lp.coeFn_add (v u) (v w)] with x a b c d
      rw [a,d]; change u x+w x=(v u) x+(v w) x; rw [b,c]
    map_smul' := fun c u => by
      apply Lp.ext
      filter_upwards [val (c • u),val u,Lp.coeFn_smul c (v u)] with x a b d
      change (v (c • u)) x=(c • v u) x
      rw [a,d]; change c • u x=c • (v u) x; rw [b] }
  refine L.mkContinuous 1 fun u => ?_
  change ‖(u.memLp_top (μ:=volume)).toLp (u:E→ℂ)‖ ≤ 1*‖u‖
  rw [one_mul,Lp.norm_toLp,eLpNorm_exponent_top u.continuous.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound (ae_of_all _ (fun x => u.norm_coe_le_norm x)))).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg u))

private theorem boundedToEssSup_ae (g : E→ᵇℂ) : ⇑(boundedToEssSup g)=ᵐ[volume] g :=
  (g.memLp_top (μ:=volume)).coeFn_toLp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 450000 in
private theorem invFourier_distribution (g : Lp ℂ 1 (volume:Measure E)) :
    (boundedToEssSup (Real.Lp.fourierTransformInvCLM E ℂ g) : 𝓢'(E,ℂ)) = 𝓕⁻ (g : 𝓢'(E,ℂ)) := by
  let A := (Lp.toTemperedDistributionCLM ℂ (volume:Measure E) ⊤).comp
    (boundedToEssSup.comp (Real.Lp.fourierTransformInvCLM E ℂ))
  let B := (fourierInvCLM ℂ 𝓢'(E,ℂ)).comp (Lp.toTemperedDistributionCLM ℂ volume 1)
  change A g=B g
  apply DenseRange.induction_on (p:=fun g => A g=B g)
    (SchwartzMap.denseRange_toLpCLM (E:=E) (F:=ℂ) (p:=1) (by norm_num)) g
  · exact isClosed_eq A.continuous B.continuous
  intro (φ : 𝓢(E,ℂ))
  have agree : boundedToEssSup (Real.Lp.fourierTransformInvCLM E ℂ (φ.toLp 1))=(𝓕⁻ φ).toLp ⊤ := by
    apply Lp.ext
    filter_upwards [boundedToEssSup_ae (Real.Lp.fourierTransformInvCLM E ℂ (φ.toLp 1)),
      (𝓕⁻ φ).coeFn_toLp ⊤ volume] with x a b
    rw [a,b,Real.Lp.fourierTransformInvCLM_apply,Real.Lp.fourierTransformInv_apply]
    exact ((Real.fourierInv_congr_ae (φ.coeFn_toLp 1 volume)) x).trans (congrFun (SchwartzMap.fourierInv_coe φ) x).symm
  rw [SchwartzMap.toLpCLM_apply]
  let S := Lp.toTemperedDistributionCLM ℂ (volume:Measure E) ⊤
  have h₁ : (((𝓕⁻ φ).toLp ⊤) : 𝓢'(E,ℂ))= (𝓕⁻ φ : 𝓢(E,ℂ)) := Lp.toTemperedDistribution_toLp_eq _
  have h₂ : ((φ.toLp 1) : 𝓢'(E,ℂ))=φ := Lp.toTemperedDistribution_toLp_eq _
  exact (congrArg S agree).trans (h₁.trans ((TemperedDistribution.fourierInv_toTemperedDistributionCLM_eq φ).symm.trans
    (congrArg (fun v : 𝓢'(E,ℂ) => 𝓕⁻ v) h₂.symm)))

/-- The native Bessel distribution, continuous under the native Bessel norm. -/
private def physicalDist (s : ℝ) : BesselPotentialSpace E ℂ s 2 →L[ℂ] 𝓢'(E,ℂ) :=
  (besselPotential E ℂ (-s)).comp ((Lp.toTemperedDistributionCLM ℂ (volume:Measure E) 2).comp
    (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem physicalDist_apply (s : ℝ) (u : BesselPotentialSpace E ℂ s 2) :
    physicalDist s u=u.toDistr := by
  simp [physicalDist,BesselPotentialSpace.besselPotential_neg_toLp_eq]

/-- Native supercritical Bessel data have a bounded linear continuous physical
representative.  It represents *the original distribution*, not its Bessel transform. -/
theorem supercritical_continuous_physical {s : ℝ} (hs : Module.finrank ℝ E < 2*s) :
    ∃ U : BesselPotentialSpace E ℂ s 2 →L[ℂ] (E→ᵇℂ),
      ∀ u, (boundedToEssSup (U u) : 𝓢'(E,ℂ))=u.toDistr := by
  let base := physicalDist (E:=E) s
  have be (u : BesselPotentialSpace E ℂ s 2) : base u=u.toDistr := physicalDist_apply _ _
  let A := (fourierCLM ℂ 𝓢'(E,ℂ)).comp base
  let B := Lp.toTemperedDistributionCLM ℂ (volume:Measure E) 1
  have iB : Function.Injective B := LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  have ex (u : BesselPotentialSpace E ℂ s 2) : ∃ g, B g=A u := by
    obtain ⟨g,e⟩ := u.memSobolev_toDistr.fourier_memL1 hs
    exact ⟨g,e.symm.trans (congrArg (fun d : 𝓢'(E,ℂ) => 𝓕 d) (be u).symm)⟩
  obtain ⟨L,hL⟩ := boundedLift A B iB ex
  refine ⟨(Real.Lp.fourierTransformInvCLM E ℂ).comp L,fun u => ?_⟩
  have eq : (L u : 𝓢'(E,ℂ))=𝓕 u.toDistr :=
    (hL u).trans (congrArg (fun d : 𝓢'(E,ℂ) => 𝓕 d) (be u))
  change (boundedToEssSup (Real.Lp.fourierTransformInvCLM E ℂ (L u)) : 𝓢'(E,ℂ))=u.toDistr
  rw [invFourier_distribution,eq,fourierInv_fourier_eq]

private theorem memJet {n : ℕ} {s : ℝ} {u : 𝓢'(E,ℂ)} (hu : u.MemSobolev s 2) (v : Fin n→E) :
    (∂^{v} u).MemSobolev (s-(n:ℝ)) 2 := by
  induction n with
  | zero => simpa only [LineDeriv.iteratedLineDerivOp_fin_zero,Nat.cast_zero,sub_zero] using hu
  | succ n ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    simpa only [Nat.cast_succ,sub_add_eq_sub_sub] using (ih (Fin.tail v)).lineDerivOp (m:=v 0)

/-- All ordinary ordered weak spatial jets are bounded on the true Bessel scale. -/
theorem bounded_native_jet {n : ℕ} (s : ℝ) (v : Fin n→E) :
    ∃ D : H^{s}(E) →L[ℂ] H^{s-(n:ℝ)}(E), ∀ u, (D u).toDistr=∂^{v} u.toDistr := by
  let A := (LineDeriv.iteratedLineDerivOpCLM ℂ 𝓢'(E,ℂ) v).comp (physicalDist s)
  let B := physicalDist (E:=E) (s-(n:ℝ))
  have iB : Function.Injective B := fun x y h => BesselPotentialSpace.ext
    ((physicalDist_apply _ x).symm.trans (h.trans (physicalDist_apply _ y)))
  have ev (u : H^{s}(E)) : A u=∂^{v} u.toDistr :=
    congrArg (LineDeriv.iteratedLineDerivOpCLM ℂ 𝓢'(E,ℂ) v) (physicalDist_apply _ u)
  have ex (u : H^{s}(E)) : ∃ g, B g=A u := by
    let h := memJet u.memSobolev_toDistr v
    exact ⟨h.toBesselPotentialSpace,(physicalDist_apply _ _).trans ((h.toBesselPotentialSpace_toDistr).trans (ev u).symm)⟩
  obtain ⟨D,d⟩ := boundedLift A B iB ex
  exact ⟨D,fun u => (physicalDist_apply _ _).symm.trans ((d u).trans (ev u))⟩

/-- Physical, bounded continuous representatives of every supercritical derivative. -/
theorem continuous_coefficient_jet {n : ℕ} {s : ℝ}
    (hs : Module.finrank ℝ E < 2*(s-(n:ℝ))) (v : Fin n→E) :
    ∃ J : H^{s}(E) →L[ℂ] (E→ᵇℂ), ∀ u, (boundedToEssSup (J u) : 𝓢'(E,ℂ))=∂^{v} u.toDistr := by
  obtain ⟨D,d⟩ := bounded_native_jet s v
  obtain ⟨U,hU⟩ := supercritical_continuous_physical hs
  exact ⟨U.comp D,fun u => (hU (D u)).trans (d u)⟩


open TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave
attribute [local instance] EuclideanWave.realBessel EuclideanWave.realBesselTower

private theorem bessel_comm_partial (s : ℝ) (e : E) (f : 𝓢'(E,ℂ)) :
    ∂_{e} (besselPotential E ℂ s f)=besselPotential E ℂ s (∂_{e} f) := by
  rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
    TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,besselPotential,
    ContinuousLinearMap.map_smul_of_tower,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop),
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
  simp only [mul_comm]

/-- Raise the *actual* H¹ graph to any Bessel order without introducing a
second jet graph. Its two frame constants work simultaneously for every order. -/
theorem scale_graph_comparison {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧
    ∀ (s : ℝ) (f : H^{s+1}(E)) (u : H^{s}(E)) (d : Fin n→H^{s}(E)),
      u.toDistr=f.toDistr → (∀ i, (d i).toDistr=∂_{b i} f.toDistr) →
      (‖u‖^2+∑ i, ‖d i‖^2 ≤ A*‖f‖^2) ∧ (‖f‖^2 ≤ B*(‖u‖^2+∑ i, ‖d i‖^2)) := by
  let L := besselEnergyGraph b
  refine ⟨‖L.toContinuousLinearMap‖^2,‖L.symm.toContinuousLinearMap‖^2,sq_nonneg _,sq_nonneg _,?_⟩
  intro s f u d val der
  let w : H^{1}(E) := BesselPotentialSpace.ofLp (s:=1) f.toLp
  have wn : ‖w‖=‖f‖ := by
    rw [←BesselPotentialSpace.norm_toLp_eq w,←BesselPotentialSpace.norm_toLp_eq f]
    simp only [w,BesselPotentialSpace.toLp_ofLp]
  have wd : w.toDistr=besselPotential E ℂ s f.toDistr := by
    rw [show w.toDistr=besselPotential E ℂ (-1) f.toLp from BesselPotentialSpace.toDistr_ofLp _]
    rw [←f.bessel_toDistr_eq_toLp,besselPotential_besselPotential_apply]
    congr 2
    ring
  let z := L w
  let e := fun i : Fin n => b i
  have ev : ((value e z) : 𝓢'(E,ℂ))=w.toDistr := besselEnergyGraph_value b w
  have inj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume:Measure E) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  have zv : value e z=u.toLp := inj (ev.trans (wd.trans (val ▸ u.bessel_toDistr_eq_toLp)))
  have zd (i : Fin n) : (gradient e z) i=(d i).toLp := by
    apply inj
    change (((gradient e z) i : Pivot E) : 𝓢'(E,ℂ))=((d i).toLp : 𝓢'(E,ℂ))
    rw [gradient_distribution,ev,wd,bessel_comm_partial,←der i]
    exact (d i).bessel_toDistr_eq_toLp
  have zp : ‖z‖^2=‖u‖^2+∑ i, ‖d i‖^2 := by
    rw [energyDomain_norm,zv,PiLp.norm_sq_eq_of_L2]
    rw [BesselPotentialSpace.norm_toLp_eq]
    apply congrArg (‖u‖^2+·)
    apply Finset.sum_congr rfl
    intro i _
    simpa only [BesselPotentialSpace.norm_toLp_eq] using congrArg (fun h : Pivot E => ‖h‖^2) (zd i)
  have upper : ‖z‖ ≤ ‖L.toContinuousLinearMap‖*‖w‖ := L.toContinuousLinearMap.le_opNorm w
  have lower : ‖w‖ ≤ ‖L.symm.toContinuousLinearMap‖*‖z‖ := by
    simpa only [z,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using L.symm.toContinuousLinearMap.le_opNorm z
  have up := (sq_le_sq₀ (norm_nonneg z) (mul_nonneg (norm_nonneg L.toContinuousLinearMap) (norm_nonneg w))).mpr upper
  have lo := (sq_le_sq₀ (norm_nonneg w) (mul_nonneg (norm_nonneg L.symm.toContinuousLinearMap) (norm_nonneg z))).mpr lower
  rw [zp,mul_pow,wn] at up
  rw [mul_pow,zp,wn] at lo
  exact ⟨up,lo⟩


/-- Smooth rapidly decaying data are genuinely dense in the native energy
space, not only in the physical L² pivot. The proof conjugates the dense L²
Schwartz map by Mathlib's Bessel isometry. -/
private theorem schwartz_dense_native (s : ℝ) :
    ∃ J : 𝓢(E,ℂ) →L[ℂ] H^{s}(E), DenseRange J ∧ ∀ φ, (J φ).toDistr=(φ : 𝓢'(E,ℂ)) := by
  let w := fun (r : ℝ) (x : E) => Complex.ofReal ((1+‖x‖^2)^(r/2))
  let B := fun (r:ℝ) => SchwartzMap.fourierMultiplierCLM ℂ (w r)
  have weight (r:ℝ) (φ : 𝓢(E,ℂ)) :
      besselPotential E ℂ r (φ:𝓢'(E,ℂ))=((B r φ : 𝓢(E,ℂ)) : 𝓢'(E,ℂ)) := by
    apply TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
    fun_prop
  let I := (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).symm
  let Q := SchwartzMap.toLpCLM ℂ ℂ 2 (volume:Measure E)
  let J := I.toContinuousLinearEquiv.toContinuousLinearMap.comp (Q.comp (B s))
  have val (φ : 𝓢(E,ℂ)) : (J φ).toDistr=φ := by
    rw [show (J φ).toDistr=((BesselPotentialSpace.toLpₗᵢ E ℂ s 2).symm (Q (B s φ))).toDistr from rfl,
      BesselPotentialSpace.toLpₗᵢ_symm_apply, SchwartzMap.toLpCLM_apply]
    rw [Lp.toTemperedDistribution_toLp_eq,←weight,besselPotential_besselPotential_apply]
    simp
  refine ⟨J,?_,val⟩
  have hQ : DenseRange Q := SchwartzMap.denseRange_toLpCLM (p:=2) (by norm_num)
  have den := I.surjective.denseRange.comp hQ I.continuous
  apply den.mono
  rintro _ ⟨φ,rfl⟩
  refine ⟨B (-s) φ,BesselPotentialSpace.ext ?_⟩
  rw [val]
  rw [show ((I ∘ Q) φ).toDistr=((BesselPotentialSpace.toLpₗᵢ E ℂ s 2).symm (Q φ)).toDistr from rfl,
    BesselPotentialSpace.toLpₗᵢ_symm_apply,SchwartzMap.toLpCLM_apply]
  rw [Lp.toTemperedDistribution_toLp_eq,weight]

private def schH (s : ℝ) : 𝓢(E,ℂ) →L[ℂ] H^{s}(E) := (schwartz_dense_native (E:=E) s).choose
private theorem schH_spec (s : ℝ) (φ : 𝓢(E,ℂ)) : (schH s φ).toDistr = φ :=
  (schwartz_dense_native s).choose_spec.2 φ
private def schNorm (s : ℝ) (φ : 𝓢(E,ℂ)) := ‖schH s φ‖
private def SN (k : ℕ) (φ : 𝓢(E,ℂ)) := schNorm (k:ℝ) φ


private theorem lower_native {s t : ℝ} (ts:t≤s) :
    ∃ I:H^{s}(E)→L[ℂ]H^{t}(E), ∀u,(I u).toDistr=u.toDistr := by
  let P:=physicalDist (E:=E) s
  let Q:=physicalDist (E:=E) t
  have iq : Function.Injective Q := fun x y h=>BesselPotentialSpace.ext
    ((physicalDist_apply _ x).symm.trans (h.trans (physicalDist_apply _ y)))
  have ex (u:H^{s}(E)) : ∃ v,Q v=P u := by
    have h := u.memSobolev_toDistr.mono ts
    exact ⟨h.toBesselPotentialSpace,(physicalDist_apply _ _).trans
      (h.toBesselPotentialSpace_toDistr.trans (physicalDist_apply _ _).symm)⟩
  obtain ⟨I,hI⟩ := boundedLift P Q iq ex
  exact ⟨I,fun u=>(physicalDist_apply _ _).symm.trans ((hI u).trans (physicalDist_apply _ _))⟩

private theorem physicalL2 {s:ℝ} (s0:0≤s) :
    ∃ R:H^{s}(E)→L[ℂ]Lp ℂ 2 (volume:Measure E), ∀u,(R u:𝓢'(E,ℂ))=u.toDistr := by
  obtain ⟨I,e⟩ := lower_native (E:=E) s0
  let A:=BesselPotentialSpace.toLpₗᵢ E ℂ 0 2
  refine ⟨A.toContinuousLinearEquiv.toContinuousLinearMap.comp I, fun u=>?_⟩
  change ((A (I u):Lp ℂ 2 (volume:Measure E)):𝓢'(E,ℂ))=_
  rw [show A (I u)=(I u).toLp from BesselPotentialSpace.toLpₗᵢ_apply _,
    ←(I u).bessel_toDistr_eq_toLp,besselPotential_zero]
  exact e u

private theorem order_bound {b a : ℕ} (ba : b≤a) :
    ∃ C : ℝ, 0≤C ∧ ∀ φ : 𝓢(E,ℂ), SN b φ≤C*SN a φ := by
  obtain ⟨L,eq⟩ := lower_native (E:=E) (show (b:ℝ)≤(a:ℝ) by exact_mod_cast ba)
  refine ⟨‖L‖,norm_nonneg _,fun φ => ?_⟩
  have g : L (schH (a:ℝ) φ)=schH (b:ℝ) φ := by
    apply BesselPotentialSpace.ext
    rw [eq,schH_spec,schH_spec]
  unfold SN schNorm
  rw [←g]
  exact L.le_opNorm _


private theorem zero_norm (φ : 𝓢(E,ℂ)) : SN 0 φ = ‖φ.toLp 2 (volume:Measure E)‖ := by
  have eq : (schH 0 φ).toLp=φ.toLp 2 volume := by
    apply (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot :
      Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume:Measure E) 2))
    change ((schH 0 φ).toLp : 𝓢'(E,ℂ))=((φ.toLp 2 volume) : 𝓢'(E,ℂ))
    rw [←(schH 0 φ).bessel_toDistr_eq_toLp,schH_spec,besselPotential_zero,Lp.toTemperedDistribution_toLp_eq]
    rfl
  unfold SN
  rw [Nat.cast_zero]
  exact (BesselPotentialSpace.norm_toLp_eq (schH 0 φ)).symm.trans (congrArg norm eq)

private def testProd (φ ψ : 𝓢(E,ℂ)) : 𝓢(E,ℂ) := SchwartzMap.smulLeftCLM ℂ (φ:E→ℂ) ψ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem testProd_val (φ ψ : 𝓢(E,ℂ)) (x:E) : testProd φ ψ x=φ x*ψ x :=
  SchwartzMap.smulLeftCLM_apply_apply (by fun_prop) ψ x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem testProd_swap (φ ψ : 𝓢(E,ℂ)) : testProd φ ψ=testProd ψ φ :=
  DFunLike.ext _ _ (fun x => by rw [testProd_val,testProd_val,mul_comm])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem testProd_der (φ ψ : 𝓢(E,ℂ)) (e:E) :
    ∂_{e} (testProd φ ψ)=testProd (∂_{e} φ) ψ+testProd φ (∂_{e} ψ) := by
  ext x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv,add_apply,testProd_val]
  have h : ⇑(testProd φ ψ)=(fun y => φ y * ψ y) := funext (testProd_val φ ψ)
  rw [h]
  change (fderiv ℝ (⇑φ * ⇑ψ) x) e=_
  rw [fderiv_mul φ.differentiableAt ψ.differentiableAt]
  simp [mul_comm,add_comm]

private theorem schH_repr (a : ℕ) (U : H^{(a:ℝ)}(E)→L[ℂ] (E→ᵇℂ))
    (hU : ∀u, (boundedToEssSup (U u) : 𝓢'(E,ℂ))=u.toDistr) (φ:𝓢(E,ℂ)) :
    (fun x => U (schH (a:ℝ) φ) x)=(φ:E→ℂ) := by
  have eq : boundedToEssSup (U (schH (a:ℝ) φ))=φ.toLp ⊤ volume := by
    apply (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot :
      Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume:Measure E) ⊤))
    exact (hU _).trans ((schH_spec _ _).trans (Lp.toTemperedDistribution_toLp_eq φ).symm)
  have ae : (fun x => U (schH (a:ℝ) φ) x)=ᵐ[volume] φ := by
    calc
      (fun x => U (schH (a:ℝ) φ) x) =ᵐ[volume] ⇑(boundedToEssSup (U (schH (a:ℝ) φ))) := (boundedToEssSup_ae _).symm
      _ =ᵐ[volume] φ := by rw [eq]; exact φ.coeFn_toLp ⊤ volume
  exact Measure.eq_of_ae_eq ae (U _).continuous φ.continuous

private theorem schH_sup {a : ℕ} (ha : (Module.finrank ℝ E : ℝ)<2*(a:ℝ)) :
    ∃ C : ℝ,0≤C ∧ ∀ (φ : 𝓢(E,ℂ)) (x:E), ‖φ x‖≤C*SN a φ := by
  obtain ⟨U,hU⟩ := supercritical_continuous_physical ha
  refine ⟨‖U‖,norm_nonneg _,fun φ x => ?_⟩
  have everywhere := schH_repr a U hU φ
  change ‖φ x‖≤‖U‖*‖schH _ φ‖
  rw [←congrFun everywhere x]
  exact ((U _).norm_coe_le_norm x).trans (U.le_opNorm _)

private theorem test_frame {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ ∀ (k:ℕ) (φ:𝓢(E,ℂ)),
      (∀ i, SN k (∂_{b i} φ)≤A*SN (k+1) φ) ∧
      SN (k+1) φ ≤ B*(SN k φ+∑ i, SN k (∂_{b i} φ)) := by
  obtain ⟨A,B,a0,b0,frame⟩ := scale_graph_comparison b
  refine ⟨Real.sqrt A,Real.sqrt B,Real.sqrt_nonneg _,Real.sqrt_nonneg _,fun k φ => ?_⟩
  have h := frame (k:ℝ) (schH ((k:ℝ)+1) φ) (schH (k:ℝ) φ)
    (fun i => schH (k:ℝ) (∂_{b i} φ)) ((schH_spec _ _).trans (schH_spec _ _).symm)
    (fun i => by rw [schH_spec,schH_spec]; exact (TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq φ (b i)).symm)
  have h' : (SN k φ)^2 + ∑ i, (SN k (∂_{b i} φ))^2 ≤ A*(SN (k+1) φ)^2 :=
    by unfold SN; rw [Nat.cast_add,Nat.cast_one]; exact h.1
  have H : (SN (k+1) φ)^2 ≤ B*((SN k φ)^2+∑ i,(SN k (∂_{b i} φ))^2) :=
    by unfold SN; rw [Nat.cast_add,Nat.cast_one]; exact h.2
  constructor
  · intro i
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt a0]
    exact ((Finset.single_le_sum (fun j _ => sq_nonneg (SN k (∂_{b j} φ))) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (sq_nonneg (SN k φ)))).trans h'
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))))).mp
    rw [mul_pow,Real.sq_sqrt b0]
    apply H.trans
    apply mul_le_mul_of_nonneg_left _ b0
    have Hs := Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (f:=fun i => SN k (∂_{b i} φ)) (fun _ _ => norm_nonneg _)
    have cross := mul_nonneg (show 0≤SN k φ from norm_nonneg _) (Finset.sum_nonneg (s:=Finset.univ) (f:=fun i => SN k (∂_{b i} φ)) (fun _ _ => norm_nonneg _))
    simp only [SN,schNorm] at Hs cross ⊢
    nlinarith only [Hs,cross]

private theorem mul_base_left {a b : ℕ} (ha : (Module.finrank ℝ E:ℝ) < 2*(a:ℝ)) :
    ∃ C : ℝ, 0≤C ∧ ∀ (φ ψ : 𝓢(E,ℂ)), SN 0 (testProd φ ψ)≤C*SN a φ*SN b ψ := by
  obtain ⟨A,a0,point⟩ := schH_sup ha
  obtain ⟨B,b0,down⟩ := order_bound (E:=E) (Nat.zero_le b)
  refine ⟨A*B,mul_nonneg a0 b0,fun φ ψ => ?_⟩
  have e : SN 0 (testProd φ ψ)≤(A*SN a φ)*SN 0 ψ := by
    rw [zero_norm,zero_norm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(testProd φ ψ).coeFn_toLp 2 volume,ψ.coeFn_toLp 2 volume] with x hx hy
    rw [hx,hy,testProd_val,norm_mul]
    exact mul_le_mul_of_nonneg_right (point φ x) (norm_nonneg _)
  exact e.trans ((mul_le_mul_of_nonneg_left (down ψ) (mul_nonneg a0 (norm_nonneg _))).trans_eq (by dsimp only [SN,schNorm]; ring))

local notation "Space3" => EuclideanSpace ℝ (Fin 3)

/-- The Leibniz energy estimate on the native Bessel norm. The three units
of combined spare integer regularity in three dimensions guarantee that at
every leaf of Leibniz' rule one factor is in physical L-infinity. -/
private theorem schwartz_product_bound (k a b : ℕ) (ka : k≤a) (kb : k≤b) (ab : k+3≤a+b) :
    ∃ C : ℝ, 0≤C ∧ ∀ (φ ψ : 𝓢(Space3,ℂ)), SN k (testProd φ ψ)≤C*SN a φ*SN b ψ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  obtain ⟨L,G,l0,g0,frame⟩ := test_frame e
  induction k generalizing a b with
  | zero =>
    have dim3 : Module.finrank ℝ Space3=3 := by simp []
    have hi : 2≤a ∨ 2≤b := by omega
    rcases hi with ha|hb
    · apply mul_base_left
      rw [dim3]
      exact_mod_cast (show 3<2*a by omega)
    · obtain ⟨C,hC,shared⟩ := mul_base_left (E:=Space3) (a:=b) (b:=a) (by rw [dim3]; exact_mod_cast (show 3<2*b by omega))
      refine ⟨C,hC,fun φ ψ => ?_⟩
      rw [testProd_swap]
      exact (shared ψ φ).trans_eq (by dsimp only [SN,schNorm]; ring)
  | succ k ih =>
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        obtain ⟨C,c0,t0⟩ := ih (a+1) (b+1) (by omega) (by omega) (by omega)
        obtain ⟨D,d0,t1⟩ := ih a (b+1) (by omega) (by omega) (by omega)
        obtain ⟨F,f0,t2⟩ := ih (a+1) b (by omega) (by omega) (by omega)
        refine ⟨G*(C+3*(D*L+F*L)),by positivity,fun φ ψ => ?_⟩
        let X := SN (a+1) φ
        let Y := SN (b+1) ψ
        have x0 : 0≤X := norm_nonneg _
        have y0 : 0≤Y := norm_nonneg _
        have deriv (i:Fin 3) :
            SN k (∂_{e i} (testProd φ ψ)) ≤ (D*L+F*L)*X*Y := by
          have d1 := (frame a φ).1 i
          have d2 := (frame b ψ).1 i
          have a1 := (t1 (∂_{e i} φ) ψ).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d1 d0) y0)
          have a2 := (t2 φ (∂_{e i} ψ)).trans
            (mul_le_mul_of_nonneg_left d2 (mul_nonneg f0 x0))
          rw [testProd_der]
          calc
            _ ≤ SN k (testProd (∂_{e i} φ) ψ)+SN k (testProd φ (∂_{e i} ψ)) := by
              unfold SN schNorm; rw [map_add]; exact norm_add_le _ _
            _ ≤ _ := (add_le_add a1 a2).trans_eq (by dsimp only [X,Y,SN,schNorm]; ring)
        have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => deriv i)
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at sum
        exact ((frame k (testProd φ ψ)).2.trans
          (mul_le_mul_of_nonneg_left (add_le_add (t0 φ ψ) sum) g0)).trans_eq (by dsimp only [X,Y,SN,schNorm];ring)

/-- Bounded multiplication on physical native data. The dense-class identity
specifies the extension uniquely, including nonsymmetric input Sobolev orders. -/
private theorem native_product (k a b : ℕ) (ka : k≤a) (kb : k≤b) (ab : k+3≤a+b) :
    ∃ L : H^{(a:ℝ)}(Space3) →L[ℂ] H^{(b:ℝ)}(Space3) →L[ℂ] H^{(k:ℝ)}(Space3),
      ∀ (φ ψ : 𝓢(Space3,ℂ)), L (schH (a:ℝ) φ) (schH (b:ℝ) ψ) = schH (k:ℝ) (testProd φ ψ) := by
  obtain ⟨C,c0,hC⟩ := schwartz_product_bound k a b ka kb ab
  let ea := (schH (E:=Space3) (a:ℝ)).toLinearMap
  let eb := (schH (E:=Space3) (b:ℝ)).toLinearMap
  have da : DenseRange ea := (schwartz_dense_native (E:=Space3) (a:ℝ)).choose_spec.1
  have db : DenseRange eb := (schwartz_dense_native (E:=Space3) (b:ℝ)).choose_spec.1
  let P := fun (φ:𝓢(Space3,ℂ)) => (schH (k:ℝ)).toLinearMap.comp
    (SchwartzMap.smulLeftCLM ℂ (φ:Space3→ℂ)).toLinearMap
  have bound (φ ψ : 𝓢(Space3,ℂ)) : ‖P φ ψ‖≤(C*‖ea φ‖)*‖eb ψ‖ := hC φ ψ
  let L := fun (φ:𝓢(Space3,ℂ)) => (P φ).extendOfNorm eb
  have eL (φ ψ : 𝓢(Space3,ℂ)) : L φ (eb ψ)=schH (k:ℝ) (testProd φ ψ) :=
    LinearMap.extendOfNorm_eq db ⟨_,bound φ⟩ ψ
  have lbound (φ:𝓢(Space3,ℂ)) : ‖L φ‖≤C*‖ea φ‖ :=
    LinearMap.opNorm_extendOfNorm_le db (mul_nonneg c0 (norm_nonneg _)) (bound φ)
  have extD (K L' : H^{(b:ℝ)}(Space3)→L[ℂ]H^{(k:ℝ)}(Space3))
      (h:∀φ,K (eb φ)=L' (eb φ)) : K=L' := by
    ext1 y
    exact db.induction_on y (isClosed_eq K.continuous L'.continuous) h
  let R : 𝓢(Space3,ℂ) →ₗ[ℂ] H^{(b:ℝ)}(Space3)→L[ℂ]H^{(k:ℝ)}(Space3) := {
    toFun := L
    map_add' := fun φ ψ => extD _ _ (fun χ => by
      rw [add_apply,eL,eL,eL,←map_add]
      apply congrArg (schH (k:ℝ))
      ext1 x
      simp [testProd_val,add_mul])
    map_smul' := fun c φ => extD _ _ (fun χ => by
      change L (c • φ) (eb χ)=c • L φ (eb χ)
      rw [eL,eL,←map_smul]
      apply congrArg (schH (k:ℝ))
      ext1 x
      simp [testProd_val,mul_assoc]) }
  refine ⟨R.extendOfNorm ea,fun φ ψ => ?_⟩
  have e : R.extendOfNorm ea (ea φ) = R φ := LinearMap.extendOfNorm_eq da ⟨C,lbound⟩ φ
  exact (congrArg (fun z : H^{(b:ℝ)}(Space3)→L[ℂ]H^{(k:ℝ)}(Space3) => z (eb ψ)) e).trans (eL φ ψ)


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- Mixed-order physical multiplication in dimension three. The actual distribution of
the product is the L¹ product of the two physical L² representatives, even when one
factor has no continuous representative. No dense test map occurs in the statement. -/
theorem mixed_native_physical_product (k a b:ℕ) (ka:k≤a) (kb:k≤b) (ab:k+3≤a+b) :
    ∃ (Ra:H^{(a:ℝ)}(Space3)→L[ℂ]Lp ℂ 2 (volume:Measure Space3))
      (Rb:H^{(b:ℝ)}(Space3)→L[ℂ]Lp ℂ 2 (volume:Measure Space3))
      (L:H^{(a:ℝ)}(Space3)→L[ℂ]H^{(b:ℝ)}(Space3)→L[ℂ]H^{(k:ℝ)}(Space3)),
      (∀u,(Ra u:𝓢'(Space3,ℂ))=u.toDistr) ∧ (∀v,(Rb v:𝓢'(Space3,ℂ))=v.toDistr) ∧
      ∀u v,(L u v).toDistr=
        (((ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 2 1 (Ra u) (Rb v):
          Lp ℂ 1 (volume:Measure Space3)):𝓢'(Space3,ℂ)) := by
  obtain ⟨Ra,ha⟩:=physicalL2 (E:=Space3) (show (0:ℝ)≤a by positivity)
  obtain ⟨Rb,hb⟩:=physicalL2 (E:=Space3) (show (0:ℝ)≤b by positivity)
  obtain ⟨L,hl⟩:=native_product k a b ka kb ab
  let A:=physicalDist (E:=Space3) (k:ℝ)
  let T:=Lp.toTemperedDistributionCLM ℂ (volume:Measure Space3) 1
  let B:=(ContinuousLinearMap.mul ℂ ℂ).holderL (volume:Measure Space3) 2 2 1
  have ti : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume:Measure Space3) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  have repr {r:ℝ} (R:H^{r}(Space3)→L[ℂ]Lp ℂ 2 (volume:Measure Space3))
      (h:∀u,(R u:𝓢'(Space3,ℂ))=u.toDistr) (φ:𝓢(Space3,ℂ)) :
      R (schH r φ)=φ.toLp 2 volume := by
    apply ti
    exact (h _).trans ((schH_spec _ _).trans (Lp.toTemperedDistribution_toLp_eq _).symm)
  have action (φ ψ:𝓢(Space3,ℂ)) : B (φ.toLp 2 volume) (ψ.toLp 2 volume)=(testProd φ ψ).toLp 1 volume := by
    apply Lp.ext
    filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r:=1) (φ.toLp 2 volume) (ψ.toLp 2 volume),
      φ.coeFn_toLp 2 volume,ψ.coeFn_toLp 2 volume,(testProd φ ψ).coeFn_toLp 1 volume] with x h hx hy hz
    change (B (φ.toLp 2 volume) (ψ.toLp 2 volume)) x=(φ.toLp 2 volume) x*(ψ.toLp 2 volume) x at h
    rw [h,hx,hy,hz,testProd_val]
  have test (φ ψ:𝓢(Space3,ℂ)) :
      A (L (schH _ φ) (schH _ ψ))=T (B (Ra (schH _ φ)) (Rb (schH _ ψ))) := by
    have q : B (Ra (schH _ φ)) (Rb (schH _ ψ))=B (φ.toLp 2 volume) (ψ.toLp 2 volume) :=
      congrArg₂ (fun x y=>B x y) (repr Ra ha φ) (repr Rb hb ψ)
    have val : (testProd φ ψ:𝓢'(Space3,ℂ))=T ((testProd φ ψ).toLp 1 volume) :=
      (Lp.toTemperedDistribution_toLp_eq _).symm
    exact (congrArg A (hl φ ψ)).trans ((physicalDist_apply _ _).trans ((schH_spec _ _).trans
      (val.trans (congrArg T ((action φ ψ).symm.trans q.symm)))))
  have da := (schwartz_dense_native (E:=Space3) (a:ℝ)).choose_spec.1
  have db := (schwartz_dense_native (E:=Space3) (b:ℝ)).choose_spec.1
  have one (φ:𝓢(Space3,ℂ)) (v:H^{(b:ℝ)}(Space3)) :
      A (L (schH _ φ) v)=T (B (Ra (schH _ φ)) (Rb v)) :=
    db.induction_on v (isClosed_eq (A.continuous.comp (L _).continuous)
      (T.continuous.comp ((B _).continuous.comp Rb.continuous))) (test φ)
  refine ⟨Ra,Rb,L,ha,hb,fun u v=>?_⟩
  rw [←physicalDist_apply _ (L u v)]
  exact da.induction_on u (isClosed_eq (A.continuous.comp (L.continuous.clm_apply continuous_const))
    (T.continuous.comp ((B.continuous.comp Ra.continuous).clm_apply continuous_const))) (fun φ=>one φ v)

/-- Pointwise Hᵏ multiplication and a faithful bounded continuous physical
representative on ℝ³. In particular the product is not a product of abstractly
chosen Bessel transforms. -/
theorem supercritical_native_algebra (k:ℕ) (hk:3≤k) :
    ∃ (U : H^{(k:ℝ)}(Space3)→L[ℂ](Space3→ᵇℂ))
      (L : H^{(k:ℝ)}(Space3)→L[ℂ]H^{(k:ℝ)}(Space3)→L[ℂ]H^{(k:ℝ)}(Space3)),
      (∀u, (boundedToEssSup (U u) : 𝓢'(Space3,ℂ))=u.toDistr) ∧ ∀u v,U (L u v)=U u*U v := by
  have d : (Module.finrank ℝ Space3:ℝ)<2*(k:ℝ) := by
    rw [show Module.finrank ℝ Space3=3 by simp []]
    exact_mod_cast (show 3<2*k by omega)
  obtain ⟨U,hU⟩ := supercritical_continuous_physical d
  obtain ⟨L,hL⟩ := native_product k k k le_rfl le_rfl (by omega)
  refine ⟨U,L,hU,?_⟩
  let J := schH (E:=Space3) (k:ℝ)
  have dense : DenseRange J := (schwartz_dense_native (E:=Space3) (k:ℝ)).choose_spec.1
  have test (φ ψ : 𝓢(Space3,ℂ)) : U (L (J φ) (J ψ))=U (J φ)*U (J ψ) := by
    rw [show L (J φ) (J ψ)=J (testProd φ ψ) from hL φ ψ]
    ext1 x
    change U (J (testProd φ ψ)) x=U (J φ) x*U (J ψ) x
    rw [congrFun (schH_repr k U hU (testProd φ ψ)) x,congrFun (schH_repr k U hU φ) x,
      congrFun (schH_repr k U hU ψ) x,testProd_val]
  have one (φ : 𝓢(Space3,ℂ)) (v : H^{(k:ℝ)}(Space3)) : U (L (J φ) v)=U (J φ)*U v :=
    dense.induction_on v (isClosed_eq (U.continuous.comp (L _).continuous)
      (continuous_const.mul U.continuous)) (test φ)
  intro u v
  exact dense.induction_on u (isClosed_eq (U.continuous.comp (L.continuous.clm_apply continuous_const))
    (U.continuous.mul continuous_const)) (fun φ => one φ v)

private theorem realPost_sch_der (T:ℂ→L[ℝ]ℂ) (φ:𝓢(Space3,ℂ)) (e:Space3) :
    ∂_{e} (SchwartzMap.postcompCLM T φ)=SchwartzMap.postcompCLM T (∂_{e} φ) := by
  ext1 x
  change fderiv ℝ (T ∘ (φ:Space3→ℂ)) x e=T (fderiv ℝ (φ:Space3→ℂ) x e)
  rw [(T.hasFDerivAt.comp x φ.differentiableAt.hasFDerivAt).fderiv]
  rfl

private theorem realPost_sch_L2 (T:ℂ→L[ℝ]ℂ) (φ:𝓢(Space3,ℂ)) :
    (SchwartzMap.postcompCLM T φ).toLp 2 volume=T.compLpL 2 volume (φ.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(SchwartzMap.postcompCLM T φ).coeFn_toLp 2 volume,
    T.coeFn_compLpL (φ.toLp 2 volume),φ.coeFn_toLp 2 volume] with x h1 h2 h3
  rw [h1,h2,h3]
  rfl

private theorem sch_realPost_bound (T:ℂ→L[ℝ]ℂ) (k:ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀φ:𝓢(Space3,ℂ),SN k (SchwartzMap.postcompCLM T φ)≤C*SN k φ := by
  let basis:=EuclideanSpace.basisFun (Fin 3) ℝ
  obtain ⟨A,B,a0,b0,frame⟩:=test_frame basis
  induction k with
  | zero =>
    let S:=T.compLpL 2 (volume:Measure Space3)
    refine ⟨‖S‖,norm_nonneg _,fun φ=>?_⟩
    rw [zero_norm,zero_norm,realPost_sch_L2]
    exact S.le_opNorm _
  | succ k ih =>
    obtain ⟨C,c0,prev⟩:=ih
    obtain ⟨D,d0,lower⟩:=order_bound (E:=Space3) (Nat.le_succ k)
    refine ⟨B*(C*D+3*(C*A)),by positivity,fun φ=>?_⟩
    have lo := (prev φ).trans (mul_le_mul_of_nonneg_left (lower φ) c0)
    have s (i:Fin 3) : SN k (∂_{basis i} (SchwartzMap.postcompCLM T φ))≤(C*A)*SN (k+1) φ := by
      rw [realPost_sch_der,mul_assoc]
      exact (prev _).trans (mul_le_mul_of_nonneg_left ((frame k φ).1 i) c0)
    have su:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>s i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at su
    exact ((frame k _).2.trans (mul_le_mul_of_nonneg_left (add_le_add lo su) b0)).trans_eq (by ring)

set_option backward.isDefEq.respectTransparency false in
/-- A real-linear operation on the real and imaginary components induces a bounded
real-linear map on every native nonnegative integer Sobolev space. The output is specified
by its action on the genuine spatial L² function. In particular one may project onto
real data without presuming that arbitrary complex-linear Fourier operators preserve them. -/
theorem integer_real_linear_action (k:ℕ) (T:ℂ→L[ℝ]ℂ) :
    ∃ (R:H^{(k:ℝ)}(Space3)→L[ℂ]Lp ℂ 2 (volume:Measure Space3))
      (S:H^{(k:ℝ)}(Space3)→L[ℝ]H^{(k:ℝ)}(Space3)),
      (∀u,(R u:𝓢'(Space3,ℂ))=u.toDistr) ∧
      ∀u,R (S u)=T.compLpL 2 volume (R u) := by
  obtain ⟨R,hr⟩:=physicalL2 (E:=Space3) (show (0:ℝ)≤k by positivity)
  obtain ⟨C,_,bd⟩:=sch_realPost_bound T k
  let e:𝓢(Space3,ℂ)→L[ℝ]H^{(k:ℝ)}(Space3) := (schH (k:ℝ)).restrictScalars ℝ
  let l := e.toLinearMap.comp (SchwartzMap.postcompCLM (E:=Space3) T).toLinearMap
  have de : DenseRange e.toLinearMap := (schwartz_dense_native (E:=Space3) (k:ℝ)).choose_spec.1
  let S:=l.extendOfNorm e.toLinearMap
  have eq (φ:𝓢(Space3,ℂ)) : S (e φ)=e (SchwartzMap.postcompCLM T φ) :=
    LinearMap.extendOfNorm_eq de ⟨C,bd⟩ φ
  have ti : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume:Measure Space3) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  have rv (φ:𝓢(Space3,ℂ)) : R (e φ)=φ.toLp 2 volume := by
    apply ti
    exact (hr _).trans ((schH_spec _ _).trans (Lp.toTemperedDistribution_toLp_eq _).symm)
  refine ⟨R,S,hr,fun u=>?_⟩
  refine de.induction_on (p:=fun v=>R (S v)=T.compLpL 2 volume (R v)) u ?_ ?_
  · exact isClosed_eq (R.continuous.comp S.continuous)
      ((T.compLpL 2 (volume:Measure Space3)).continuous.comp R.continuous)
  intro φ
  change R (S (e φ))=T.compLpL 2 volume (R (e φ))
  rw [eq,rv,rv,realPost_sch_L2]

/-- The chosen pair records the genuine physical L² injection and the value operation
on one native Sobolev level, as furnished by the proved existence theorem above. -/
def integerAction (k:ℕ) (T:ℂ→L[ℝ]ℂ) :
    (H^{(k:ℝ)}(Space3)→L[ℂ]Lp ℂ 2 (volume:Measure Space3)) ×
      (H^{(k:ℝ)}(Space3)→L[ℝ]H^{(k:ℝ)}(Space3)) :=
  ⟨(integer_real_linear_action k T).choose,(integer_real_linear_action k T).choose_spec.choose⟩

theorem integerAction_spec (k:ℕ) (T:ℂ→L[ℝ]ℂ) :
    (∀u,((integerAction k T).1 u : 𝓢'(Space3,ℂ))=u.toDistr) ∧
      ∀u,(integerAction k T).1 ((integerAction k T).2 u)=T.compLpL 2 volume ((integerAction k T).1 u) :=
  (integer_real_linear_action k T).choose_spec.choose_spec

private theorem integerAction_test (k:ℕ) (T:ℂ→L[ℝ]ℂ) (φ:𝓢(Space3,ℂ)) :
    (integerAction k T).2 (schH (k:ℝ) φ)=schH (k:ℝ) (SchwartzMap.postcompCLM T φ) := by
  let R:=(integerAction k T).1
  have ti : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume:Measure Space3) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  have pj (w:𝓢(Space3,ℂ)) : R (schH (k:ℝ) w)=w.toLp 2 volume := by
    apply ti
    exact ((integerAction_spec k T).1 _).trans ((schH_spec _ _).trans (Lp.toTemperedDistribution_toLp_eq _).symm)
  apply BesselPotentialSpace.ext
  rw [←(integerAction_spec k T).1 _,←(integerAction_spec k T).1 _,(integerAction_spec k T).2]
  change ((T.compLpL 2 volume (R (schH (k:ℝ) φ))):𝓢'(Space3,ℂ))=
    (R (schH (k:ℝ) (SchwartzMap.postcompCLM T φ)):𝓢'(Space3,ℂ))
  rw [pj,pj,realPost_sch_L2]

/-- Real-linear physical value operations commute with each genuine weak spatial
derivative between consecutive integer-order Sobolev spaces. -/
theorem integerAction_first_derivative (k:ℕ) (v:Space3) :
    ∃ D:H^{((k+1:ℕ):ℝ)}(Space3)→L[ℂ]H^{(k:ℝ)}(Space3),
      (∀u,(D u).toDistr=∂_{v} u.toDistr) ∧
      ∀ (T:ℂ→L[ℝ]ℂ) u, D ((integerAction (k+1) T).2 u)=(integerAction k T).2 (D u) := by
  let Pred:=fun s:ℝ=>∃D:H^{((k+1:ℕ):ℝ)}(Space3)→L[ℂ]H^{s}(Space3),∀u,(D u).toDistr=∂_{v} u.toDistr
  obtain ⟨D',d'⟩:=bounded_native_jet ((k+1:ℕ):ℝ) (fun _:Fin 1=>v)
  have stage : Pred (((k+1:ℕ):ℝ)-(1:ℕ)):=⟨D',fun u=>by
    rw [d',LineDeriv.iteratedLineDerivOp_succ_left,LineDeriv.iteratedLineDerivOp_fin_zero]⟩
  obtain ⟨D,d⟩:=(congrArg Pred (show ((k+1:ℕ):ℝ)-(1:ℕ)=(k:ℝ) by push_cast; ring)).mp stage
  have test (φ:𝓢(Space3,ℂ)) : D (schH ((k+1:ℕ):ℝ) φ)=schH (k:ℝ) (∂_{v} φ) := by
    apply BesselPotentialSpace.ext
    rw [d,schH_spec,schH_spec]
    exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq _ _
  refine ⟨D,d,fun T u=>?_⟩
  have dens := (schwartz_dense_native (E:=Space3) ((k+1:ℕ):ℝ)).choose_spec.1
  refine dens.induction_on (p:=fun w=>D ((integerAction (k+1) T).2 w)=(integerAction k T).2 (D w)) u ?_ ?_
  · exact isClosed_eq (D.continuous.comp (integerAction (k+1) T).2.continuous)
      ((integerAction k T).2.continuous.comp D.continuous)
  intro φ
  change D ((integerAction (k+1) T).2 (schH _ φ))=(integerAction k T).2 (D (schH _ φ))
  rw [integerAction_test,test,test,integerAction_test,realPost_sch_der]


/-- The ordinary ordered spatial derivative of a Schwartz representative in a specified
orthonormal frame. Its values are the corresponding Fréchet differential evaluations. -/
def frameTestDerivative {j:ℕ} (b:OrthonormalBasis (Fin 3) ℝ Space3)
    (a:Fin j→Fin 3) (φ:𝓢(Space3,ℂ)) : 𝓢(Space3,ℂ) := ∂^{fun i=>b (a i)} φ

theorem frameTestDerivative_apply {j:ℕ} (b:OrthonormalBasis (Fin 3) ℝ Space3)
    (a:Fin j→Fin 3) (φ:𝓢(Space3,ℂ)) (x:Space3) :
    frameTestDerivative b a φ x=iteratedFDeriv ℝ j (φ:Space3→ℂ) x (fun i=>b (a i)) :=
  SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv

private theorem orderedGraph_up (b:OrthonormalBasis (Fin 3) ℝ Space3) :
    ∃A:ℝ,0≤A ∧ ∀ j l:ℕ,∀ (a:Fin j→Fin 3) (φ:𝓢(Space3,ℂ)),
        SN l (frameTestDerivative b a φ)≤A^j*SN (l+j) φ := by
  obtain ⟨A,_,a0,_,fr⟩:=test_frame b
  refine ⟨A,a0,?_⟩
  intro j
  induction j with
  | zero => intro l a φ; simp [frameTestDerivative]
  | succ j ih =>
    intro l a φ
    have h:frameTestDerivative b a φ=∂_{b (a 0)} (frameTestDerivative b (Fin.tail a) φ):=rfl
    rw [h]
    have v:=(fr l (frameTestDerivative b (Fin.tail a) φ)).1 (a 0)
    have w:=ih (l+1) (Fin.tail a) φ
    calc
      _ ≤ A*SN (l+1) (frameTestDerivative b (Fin.tail a) φ) := v
      _ ≤ A*(A^j*SN ((l+1)+j) φ) := mul_le_mul_of_nonneg_left w a0
      _ = A^(j+1)*SN (l+(j+1)) φ := by rw [show l+1+j=l+(j+1) by omega,pow_succ];ring

private theorem orderedGraph_down (b:OrthonormalBasis (Fin 3) ℝ Space3) (k:ℕ) :
    ∃A:ℝ,0≤A ∧ ∀ (φ:𝓢(Space3,ℂ)) (M:ℝ),0≤M→
      (∀j≤k,∀a:Fin j→Fin 3,‖(frameTestDerivative b a φ).toLp 2 volume‖≤M)→SN k φ≤A*M := by
  obtain ⟨_,B,_,b0,fr⟩:=test_frame b
  induction k with
  | zero =>
    refine ⟨1,by norm_num,fun φ M _ bound=>?_⟩
    rw [one_mul,zero_norm]
    exact bound 0 le_rfl Fin.elim0
  | succ k ih =>
    obtain ⟨C,c0,lo⟩:=ih
    refine ⟨B*(C+3*C),by positivity,fun φ M m0 bound=>?_⟩
    have first:=lo φ M m0 (fun j hj=>bound j (hj.trans (Nat.le_succ _)))
    have one (i:Fin 3) : SN k (∂_{b i} φ)≤C*M := by
      apply lo _ _ m0
      intro j hj a
      have q:=bound (j+1) (Nat.succ_le_succ hj) (Fin.snoc a i)
      have e : frameTestDerivative b (Fin.snoc a i) φ=frameTestDerivative b a (∂_{b i} φ) := by
        unfold frameTestDerivative
        rw [LineDeriv.iteratedLineDerivOp_succ_right]
        have ini : Fin.init (fun t:Fin (j+1)=>b ((Fin.snoc a i : Fin (j+1)→Fin 3) t))=fun t=>b (a t) := by funext t; simp [Fin.init]
        rw [ini,Fin.snoc_last]
      rwa [e] at q
    have su:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>one i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at su
    exact ((fr k φ).2.trans (mul_le_mul_of_nonneg_left (add_le_add first su) b0)).trans_eq (by ring)

/-- The native Sobolev norm of a physical Schwartz function is controlled by its
finitely many ordinary L² jets. Conversely each such jet is bounded by that native
norm, and jets at least two orders lower are pointwise bounded on the whole slice.
The constants are independent of the Schwartz representative and its support. -/
theorem native_schwartz_frame_estimates (b:OrthonormalBasis (Fin 3) ℝ Space3) (k:ℕ) :
    ∃J:𝓢(Space3,ℂ)→L[ℂ]H^{(k:ℝ)}(Space3), DenseRange J ∧ (∀φ,(J φ).toDistr=φ) ∧
      (∃C:ℝ,0≤C ∧ ∀ (φ:𝓢(Space3,ℂ)) (M:ℝ),0≤M→
        (∀j≤k,∀a:Fin j→Fin 3,‖(frameTestDerivative b a φ).toLp 2 volume‖≤M)→‖J φ‖≤C*M) ∧
      (∀j≤k,∃C:ℝ,0≤C ∧ ∀ (a:Fin j→Fin 3) (φ:𝓢(Space3,ℂ)),
        ‖(frameTestDerivative b a φ).toLp 2 volume‖≤C*‖J φ‖) ∧
      ∀j,j+2≤k→∃C:ℝ,0≤C ∧ ∀ (a:Fin j→Fin 3) (φ:𝓢(Space3,ℂ)) (x:Space3),
        ‖frameTestDerivative b a φ x‖≤C*‖J φ‖ := by
  obtain ⟨A,a0,upper⟩:=orderedGraph_up b
  refine ⟨schH k,(schwartz_dense_native (E:=Space3) _).choose_spec.1,schH_spec _,
    orderedGraph_down b k,?_,?_⟩
  · intro j hj
    obtain ⟨C,c0,bc⟩:=order_bound (E:=Space3) hj
    refine ⟨A^j*C,by positivity,fun α φ=>?_⟩
    rw [←zero_norm]
    have h:=upper j 0 α φ
    rw [zero_add] at h
    exact (h.trans (mul_le_mul_of_nonneg_left (bc _) (pow_nonneg a0 _))).trans_eq (by unfold SN schNorm;ring)
  · intro j hj
    obtain ⟨C,c0,bc⟩:=order_bound (E:=Space3) (show 2+j≤k by omega)
    obtain ⟨D,d0,bd⟩:=schH_sup (E:=Space3) (a:=2) (by norm_num [])
    refine ⟨D*(A^j*C),by positivity,fun α φ x=>?_⟩
    have z:=(upper j 2 α φ).trans (mul_le_mul_of_nonneg_left (bc _) (pow_nonneg a0 _))
    exact ((bd _ x).trans (mul_le_mul_of_nonneg_left z d0)).trans_eq (by unfold SN schNorm;ring)


end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.Sobolev
