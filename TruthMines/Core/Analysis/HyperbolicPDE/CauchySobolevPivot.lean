module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Physical pivot and weak derivative operators of Mathlib’s order-one Sobolev space -/

@[expose] public section
open MeasureTheory TemperedDistribution Set LineDeriv
open scoped SchwartzMap LineDeriv ENNReal
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

/-- A distribution-valued bounded map taking values in an injectively embedded Banach
space has a bounded lift, without assuming that the distributional embedding is closed. -/
private theorem boundedLift {X Y T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [AddCommGroup T] [Module ℂ T] [TopologicalSpace T] [T2Space T]
    (A : X →L[ℂ] T) (B : Y →L[ℂ] T) (iB : Function.Injective B)
    (ex : ∀ x, ∃ y, B y = A x) :
    ∃ L : X →L[ℂ] Y, ∀ x, B (L x) = A x := by
  classical
  choose g hg using ex
  let l : X →ₗ[ℂ] Y := {
    toFun := g
    map_add' := fun x y => iB (by rw [hg,map_add,map_add,hg x,hg y])
    map_smul' := fun c x => iB (by rw [hg,map_smul,map_smul,hg x]; rfl) }
  have hl (x : X) : B (l x) = A x := hg x
  have eq : (l.graph : Set (X × Y)) = {z | B z.2 = A z.1} := by
    ext z
    change z.2 = l z.1 ↔ B z.2 = A z.1
    constructor
    · intro h; rw [h,hl]
    · intro h; exact iB (h.trans (hl z.1).symm)
  have hc : IsClosed (l.graph : Set (X × Y)) := by
    rw [eq]; exact isClosed_eq (B.continuous.comp continuous_snd) (A.continuous.comp continuous_fst)
  exact ⟨ContinuousLinearMap.ofIsClosedGraph hc,hl⟩

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The true order-zero value and every physical first directional derivative are
bounded operators of the NATIVE order-one Bessel norm. The value map is injective
and its range is dense, by Schwartz tests, not by identifying it with the order-one
Bessel multiplier stored in `u.toLp`. -/
theorem besselH1_bounded_physical_jet :
    ∃ J : BesselPotentialSpace E F 1 2 →L[ℂ] Lp F 2 (volume : Measure E),
    ∃ D : E → BesselPotentialSpace E F 1 2 →L[ℂ] Lp F 2 (volume : Measure E),
      Function.Injective J ∧ DenseRange J ∧
      (∀ u, (J u : 𝓢'(E,F)) = u.toDistr) ∧
      ∀ e u, (D e u : 𝓢'(E,F)) = ∂_{e} u.toDistr := by
  let B := Lp.toTemperedDistributionCLM F (volume : Measure E) 2
  let A : BesselPotentialSpace E F 1 2 →L[ℂ] 𝓢'(E,F) := (besselPotential E F (-1)).comp
    (B.comp (BesselPotentialSpace.toLpₗᵢ E F 1 2).toContinuousLinearEquiv.toContinuousLinearMap)
  have hA (u : BesselPotentialSpace E F 1 2) : A u = u.toDistr := by
    simp [A,B,BesselPotentialSpace.besselPotential_neg_toLp_eq]
  have iB : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    exact Lp.ker_toTemperedDistributionCLM_eq_bot
  have lift₀ (u : BesselPotentialSpace E F 1 2) : ∃ y, B y = A u := by
    have hu : u.toDistr.MemSobolev 0 2 :=
      MemSobolev.mono (s := (1:ℝ)) (s' := 0) (by norm_num) u.memSobolev_toDistr
    obtain ⟨v,hv⟩ := memSobolev_zero_iff.mp hu
    exact ⟨v,hv.symm.trans (hA u).symm⟩
  obtain ⟨J,hj⟩ := boundedLift A B iB lift₀
  have j (u : BesselPotentialSpace E F 1 2) : (J u : 𝓢'(E,F)) = u.toDistr :=
    (hj u).trans (hA u)
  have der (e : E) : ∃ L : BesselPotentialSpace E F 1 2 →L[ℂ] Lp F 2 (volume : Measure E),
      ∀ u, (L u : 𝓢'(E,F)) = ∂_{e} u.toDistr := by
    let A' := (lineDerivOpCLM ℂ 𝓢'(E,F) e).comp A
    have hA' (u : BesselPotentialSpace E F 1 2) : A' u = ∂_{e} u.toDistr :=
      congrArg (fun d : 𝓢'(E,F) => ∂_{e} d) (hA u)
    have h' (u : BesselPotentialSpace E F 1 2) : ∃ y, B y = A' u := by
      have hd : (∂_{e} u.toDistr).MemSobolev 0 2 := by
        simpa using u.memSobolev_toDistr.lineDerivOp (m := e)
      obtain ⟨v,hv⟩ := memSobolev_zero_iff.mp hd
      exact ⟨v,hv.symm.trans (hA' u).symm⟩
    obtain ⟨L,hL⟩ := boundedLift A' B iB h'
    exact ⟨L,fun u => (hL u).trans (hA' u)⟩
  choose D hD using der
  refine ⟨J,D,?_,?_,j,hD⟩
  · intro u v h
    exact BesselPotentialSpace.ext ((j u).symm.trans ((congrArg B h).trans (j v)))
  · have den : DenseRange (SchwartzMap.toLpCLM ℝ F 2 (volume : Measure E)) :=
      SchwartzMap.denseRange_toLpCLM (by norm_num)
    apply den.mono
    rintro y ⟨φ,rfl⟩
    let u : BesselPotentialSpace E F 1 2 :=
      (SchwartzMap.memSobolev (s := 1) (p := 2) φ).toBesselPotentialSpace
    refine ⟨u,iB ?_⟩
    calc
      B (J u) = (φ : 𝓢'(E,F)) := by simpa only [B,Lp.toTemperedDistributionCLM_apply,u,MemSobolev.toBesselPotentialSpace_toDistr] using j u
      _ = B (SchwartzMap.toLpCLM ℝ F 2 (volume : Measure E) φ) :=
        (Lp.toTemperedDistribution_toLp_eq φ).symm

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
