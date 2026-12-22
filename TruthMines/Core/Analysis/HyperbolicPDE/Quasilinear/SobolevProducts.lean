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

/-- Realize a bounded continuous coefficient in L∞, without assuming finite measure. -/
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

/-- Bounded continuous realization of the original supercritical Bessel distribution, not its
Bessel transform. -/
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

/-- The two constants of the physical H¹ graph estimate work at every Bessel order. -/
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

/-- The Bessel isometry transfers Schwartz density from L² to the native Sobolev space. -/
theorem schwartz_dense_native (s : ℝ) :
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

/-- Lowering the native Sobolev order preserves the underlying distribution. -/
theorem lower_native {s t : ℝ} (ts:t≤s) :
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

local notation "Space3" => EuclideanSpace ℝ (Fin 3)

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
/-- A real-linear operation on the complex values acts boundedly on every nonnegative integer
Sobolev space and agrees with its physical L² action. -/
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

/-- The native physical realization paired with the chosen bounded value operation. -/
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

/-- Real-linear pointwise operations commute with the weak derivative between adjacent native
orders. -/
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

/-- Ordered spatial derivative of a Schwartz test in the prescribed orthonormal frame. -/
def frameTestDerivative {j:ℕ} (b:OrthonormalBasis (Fin 3) ℝ Space3)
    (a:Fin j→Fin 3) (φ:𝓢(Space3,ℂ)) : 𝓢(Space3,ℂ) := ∂^{fun i=>b (a i)} φ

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

/-- The L² frame jets control the native norm of the dense Schwartz representative. -/
theorem native_schwartz_frame_control (b:OrthonormalBasis (Fin 3) ℝ Space3) (k:ℕ) :
    ∃J:𝓢(Space3,ℂ)→L[ℂ]H^{(k:ℝ)}(Space3), DenseRange J ∧ (∀φ,(J φ).toDistr=φ) ∧
      ∃C:ℝ,0≤C ∧ ∀ (φ:𝓢(Space3,ℂ)) (M:ℝ),0≤M→
          (∀j≤k,∀a:Fin j→Fin 3,‖(frameTestDerivative b a φ).toLp 2 volume‖≤M)→‖J φ‖≤C*M :=
  ⟨schH k,(schwartz_dense_native (E:=Space3) _).choose_spec.1,schH_spec _,orderedGraph_down b k⟩

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.Sobolev
