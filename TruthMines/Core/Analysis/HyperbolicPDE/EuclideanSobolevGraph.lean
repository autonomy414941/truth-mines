module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyEuclidean
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The native Euclidean Bessel space as the physical weak-gradient graph
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory TemperedDistribution FourierTransform
open scoped SchwartzMap BesselPotentialSpace LineDeriv Laplacian Real
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private theorem symbolAdd {g h:E→ℂ} (hg:g.HasTemperateGrowth) (hh:h.HasTemperateGrowth)
    (f:𝓢'(E,ℂ)) :
    fourierMultiplierCLM ℂ (g+h) f = fourierMultiplierCLM ℂ g f + fourierMultiplierCLM ℂ h f := by
  simp [fourierMultiplierCLM_apply,smulLeftCLM_add hg hh,FourierTransform.fourierInv_add]

private theorem besselTwoLaplacian (f:𝓢'(E,ℂ)) :
    besselPotential E ℂ 2 f = f - ((2*(Real.pi:ℂ))^2)⁻¹ • (Δ f) := by
  let g := fun x:E=>((‖x‖^2:ℝ):ℂ)
  have e : (fun x:E=>(((1+‖x‖^2) ^ ((2:ℝ)/2):ℝ):ℂ)) = (fun _:E=>(1:ℂ))+g := by
    ext x; simp [g]
  rw [besselPotential,e,symbolAdd (by fun_prop) (by dsimp [g]; fun_prop),
    fourierMultiplierCLM_const,smul_apply,one_smul,ContinuousLinearMap.id_apply,
    TemperedDistribution.laplacian_eq_fourierMultiplierCLM,← Complex.coe_smul (-(2*Real.pi)^2),
    smul_smul]
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have c : ((2*(Real.pi:ℂ))^2)⁻¹ * ((-(2*Real.pi)^2:ℝ):ℂ) = -1 := by
    push_cast; field_simp
  rw [c,neg_one_smul,sub_neg_eq_add]

/-- The exact distributional graph domain of one Sobolev step. No regularity approximation
or independent estimate for a candidate higher derivative is part of the assumptions. -/
theorem memSobolev_gradient_iff {n:ℕ} (b:OrthonormalBasis (Fin n) ℝ E) (s:ℝ)
    (f:𝓢'(E,ℂ)) :
    f.MemSobolev (s+1) 2 ↔ f.MemSobolev s 2 ∧ ∀ i, (∂_{b i} f).MemSobolev s 2 := by
  constructor
  · intro hf
    exact ⟨hf.mono (by linarith), fun i => by
      simpa using (hf.lineDerivOp (m:=b i))⟩
  · rintro ⟨hf,hd⟩
    have hcomp : ∀ i:Fin n, (∂_{b i} (∂_{b i} f)).MemSobolev (s-1) 2 :=
      fun i=>(hd i).lineDerivOp
    have hsum (I:Finset (Fin n)) :
        (∑ i∈I, ∂_{b i} (∂_{b i} f)).MemSobolev (s-1) 2 := by
      induction I using Finset.induction_on with
      | empty => simp
      | insert i I hi ih => rw [Finset.sum_insert hi]; exact (hcomp i).add ih
    have hlap : (Δ f).MemSobolev (s-1) 2 := by
      rw [TemperedDistribution.laplacian_eq_sum b]; exact hsum Finset.univ
    have hb : (besselPotential E ℂ 2 f).MemSobolev (s-1) 2 := by
      rw [besselTwoLaplacian]
      exact (hf.mono (by linarith)).sub (hlap.smul _)
    have hab : (2:ℝ)+(s-1)=s+1 := by ring
    simpa only [hab] using memSobolev_besselPotential_iff.mp hb

open TruthMines.Core.Analysis.HyperbolicPDE.Variational
open TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave

local instance realBessel (s:ℝ) : NormedSpace ℝ (BesselPotentialSpace E ℂ s 2) :=
  NormedSpace.restrictScalars ℝ ℂ _
local instance realBesselTower (s:ℝ) : IsScalarTower ℝ ℂ (BesselPotentialSpace E ℂ s 2) :=
  IsScalarTower.restrictScalars ℝ ℂ _

private theorem energyGraphValue {n:ℕ} (b:OrthonormalBasis (Fin n) ℝ E)
    (z:energyDomain fun i=>b i) :
    ∃ u:BesselPotentialSpace E ℂ 1 2, u.toDistr=((value (fun i=>b i) z):𝓢'(E,ℂ)) := by
  let e := fun i:Fin n=>b i
  let F := value e z
  have hf : (F:𝓢'(E,ℂ)).MemSobolev 0 2 := memSobolev_zero_iff.mpr ⟨F,rfl⟩
  have hD : ∀ i, (∂_{b i} (F:𝓢'(E,ℂ))).MemSobolev 0 2 := fun i =>
    memSobolev_zero_iff.mpr ⟨(gradient e z) i,(gradient_distribution e z i).symm⟩
  have h : (F:𝓢'(E,ℂ)).MemSobolev 1 2 := by
    simpa only [zero_add] using (memSobolev_gradient_iff b 0 (F:𝓢'(E,ℂ))).2 ⟨hf,hD⟩
  exact ⟨h.toBesselPotentialSpace,h.toBesselPotentialSpace_toDistr⟩


/-- The native Bessel H¹ space identifies continuously and linearly, in both directions,
with the actual spatial L² weak-derivative graph of a full Euclidean frame. -/
theorem energyGraphBesselEquiv {n:ℕ} (b:OrthonormalBasis (Fin n) ℝ E) :
    ∃ L:BesselPotentialSpace E ℂ 1 2 ≃L[ℝ] energyDomain (fun i=>b i),
       ∀ u, (value (fun i=>b i) (L u):𝓢'(E,ℂ)) = u.toDistr := by
  let e := fun i:Fin n=>b i
  obtain ⟨J,D,inj,_,j,d⟩ := besselH1_bounded_physical_jet (E:=E) (F:=ℂ)
  let grad0 : BesselPotentialSpace E ℂ 1 2 →L[ℝ] (Fin n→Pivot E) :=
    ContinuousLinearMap.pi fun i=>(D (e i)).restrictScalars ℝ
  let G : BesselPotentialSpace E ℂ 1 2 →L[ℝ] Derivatives E n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin n=>Pivot E)).symm.toContinuousLinearMap.comp grad0
  let jet : BesselPotentialSpace E ℂ 1 2 →L[ℝ] Phase E n :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Pivot E) (Derivatives E n)).symm.toContinuousLinearMap.comp
      ((J.restrictScalars ℝ).prod G)
  have mem (u) : jet u ∈ energyDomain e := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    change ((D (e i) u:Pivot E):𝓢'(E,ℂ)) - ∂_{e i} ((J u:Pivot E):𝓢'(E,ℂ))=0
    rw [j,d,sub_self]
  let S := jet.codRestrict (energyDomain e) mem
  have val (u) : value e (S u) = J u := rfl
  have ders (i) (u) : (gradient e (S u)) i = D (e i) u := rfl
  have sur : Function.Surjective S := by
    intro z
    obtain ⟨u,hu⟩ := energyGraphValue b z
    refine ⟨u,value_injective e ?_⟩
    rw [val]
    have ip : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume:Measure E) 2) :=
      LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
    exact ip ((j u).trans hu)
  have hinj : Function.Injective S := fun u v h=> inj ((val u).symm.trans
    ((congrArg (value e) h).trans (val v)))
  let L := ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr sur)
  exact ⟨L,j⟩

/-- The spatial coordinate map for native H¹. It depends only on the orthonormal
basis, so all media and all time slabs in that basis use identical physical coordinates. -/
def besselEnergyGraph {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) :
    BesselPotentialSpace E ℂ 1 2 ≃L[ℝ] energyDomain (fun i => b i) :=
  Classical.choose (energyGraphBesselEquiv b)

/-- The value in these fixed coordinates is the original tempered distribution. -/
theorem besselEnergyGraph_value {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (u : BesselPotentialSpace E ℂ 1 2) :
    (value (fun i => b i) (besselEnergyGraph b u) : 𝓢'(E, ℂ)) = u.toDistr :=
  Classical.choose_spec (energyGraphBesselEquiv b) u

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave
