module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongClosedSlab
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongTraces
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import TruthMines.Core.Analysis.HyperbolicPDE.CauchyClosedGraph

/-!
# Strong variational wave well-posedness in the uniform energy norm

The map sending a continuous closed-slab trajectory to its Bochner L² class
is bounded and injective. Strong representatives of every weak solution
therefore lift the bounded weak data-to-solution operator by the closed graph
theorem. The resulting operator satisfies the original full specification,
including the actual initial data and the oriented energy balance for all
pairs of times.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Function Metric
open scoped Topology NNReal
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

section
set_option backward.isDefEq.respectTransparency false
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A closed-interval continuous trajectory embeds continuously into exactly
the Bochner slab space used by the original variational solution operator. -/
def continuousSlabToLp {s t : ℝ} (le : s≤t) :
    C(Icc s t,E) →L[ℝ] TimeL2 E s t :=
  (BoundedContinuousFunction.toLp 2 (slab s t) ℝ).comp
    ((BoundedContinuousFunction.compContinuousCLM E ℝ
      (⟨projIcc s t le,continuous_projIcc⟩ : C(ℝ,Icc s t))).comp
        (ContinuousMap.linearIsometryBoundedOfCompact (Icc s t) E ℝ).toContinuousLinearEquiv.toContinuousLinearMap)

theorem continuousSlabToLp_ae {s t : ℝ} (le : s≤t) (f : C(Icc s t,E)) :
    (continuousSlabToLp le f : ℝ→E) =ᵐ[slab s t] IccExtend le f := by
  exact BoundedContinuousFunction.coeFn_toLp 2 (slab s t) ℝ
    ((ContinuousMap.linearIsometryBoundedOfCompact (Icc s t) E ℝ f).compContinuous
      (⟨projIcc s t le,continuous_projIcc⟩ : C(ℝ,Icc s t)))

theorem continuousSlabToLp_injective {s t : ℝ} (st : s<t) :
    Function.Injective (continuousSlabToLp (E:=E) st.le) := by
  intro f g eq
  have hf := continuousSlabToLp_ae st.le f
  have hg := continuousSlabToLp_ae st.le g
  rw [eq] at hf
  let S := {r : Icc s t | f r=g r}
  have hd : Dense S := dense_of_slab_full st S (hf.symm.trans hg)
  have hc : IsClosed S := isClosed_eq f.continuous g.continuous
  have hu : S=univ := hc.closure_eq.symm.trans hd.closure_eq
  ext r
  exact eq_univ_iff_forall.mp hu r

theorem eq_slabToLp_iff {s t : ℝ} (st : s≤t) (u : TimeL2 E s t) (g : C(Icc s t,E)) :
    u = continuousSlabToLp st g ↔ (u : ℝ→E) =ᵐ[slab s t] IccExtend st g := by
  constructor
  · rintro rfl
    exact continuousSlabToLp_ae st g
  · intro h
    exact Lp.ext (h.trans (continuousSlabToLp_ae st g).symm)

end

section
set_option backward.isDefEq.respectTransparency false
/-- Strong energy well-posedness and exact energy balance for the
nonautonomous variational wave equation with varying inertia, for arbitrary
finite-energy data and forcing, in the original closed-slab uniform norms. -/
theorem variationalWaveStrongEnergy_holds (V H : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    variationalWaveStrongEnergy V H := by
  intro J inj dense s t st G
  obtain ⟨T,hT⟩ := (variationalWaveCauchyWellPosed_holds (V:=V) (H:=H)) J inj dense s t st G
  let X := V × H × TimeL2 H s t
  let jV := continuousSlabToLp (E:=V) st.le
  let jH := continuousSlabToLp (E:=H) st.le
  let j := jV.prodMap jH
  have ji : Function.Injective j := by
    intro y z yz
    exact Prod.ext (continuousSlabToLp_injective st (congrArg Prod.fst yz))
      (continuousSlabToLp_injective st (congrArg Prod.snd yz))
  have sol (d : X) : IsEnergySolution G d.1 d.2.1 d.2.2 (T d).1 (T d).2 :=
    (hT d.1 d.2.1 d.2.2 (T d).1 (T d).2).2 rfl
  let ph (d : X) : WeakWavePhase st G d.1 d.2.1 d.2.2 (T d).1 (T d).2 :=
    Classical.choice (weakWavePhase_of_energySolution inj dense st (sol d))
  let cu (d : X) : C(Icc s t,V) := ⟨(ph d).U,(ph d).strong.1⟩
  let cw (d : X) : C(Icc s t,H) := ⟨(ph d).W,(ph d).strong.2⟩
  have realize (d : X) : j (cu d,cw d)=T d := by
    exact Prod.ext ((eq_slabToLp_iff st.le (T d).1 (cu d)).2 (ph d).aeU).symm
      ((eq_slabToLp_iff st.le (T d).2 (cw d)).2 (ph d).aeW).symm
  obtain ⟨S,hS⟩ := boundedLift T j ji (fun d => ⟨(cu d,cw d),realize d⟩)
  have S_value (d : X) : S d=(cu d,cw d) := ji ((hS d).trans (realize d).symm)
  refine ⟨S,?_⟩
  intro u₀ w₀ f
  let d : X := (u₀,w₀,f)
  change (let pair := S d; let U : ℝ→V := IccExtend st.le (fun a => pair.1 a);
    let W : ℝ→H := IccExtend st.le (fun a => pair.2 a);
    let E : ℝ→ℝ := fun r => (G.mass r (W r) (W r)+G.stiffness r (U r) (U r))/2;
    U s=u₀ ∧ W s=w₀ ∧
      (∀ (u : TimeL2 V s t) (w : TimeL2 H s t), IsEnergySolution G u₀ w₀ f u w ↔
        ((u : ℝ→V) =ᵐ[slab s t] U ∧ (w : ℝ→H) =ᵐ[slab s t] W)) ∧
      ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, E b-E a=∫ r in a..b, inner ℝ (f r) (W r)+
        ((deriv G.stiffness r) (U r) (U r)-(deriv G.mass r) (W r) (W r))/2)
  rw [S_value d]
  refine ⟨?_,?_,?_,(ph d).exact_balance⟩
  · exact (Set.IccExtend_of_mem st.le (cu d) ⟨le_rfl,st.le⟩).trans (ph d).initialU
  · exact (Set.IccExtend_of_mem st.le (cw d) ⟨le_rfl,st.le⟩).trans (ph d).initialW
  · intro u w
    rw [hT u₀ w₀ f u w]
    constructor
    · intro e
      have Ueq : u=(T d).1 := congrArg Prod.fst e
      have Weq : w=(T d).2 := congrArg Prod.snd e
      rw [Ueq,Weq]
      exact ⟨(ph d).aeU,(ph d).aeW⟩
    · rintro ⟨eu,ew⟩
      exact Prod.ext (Lp.ext (eu.trans (ph d).aeU.symm)) (Lp.ext (ew.trans (ph d).aeW.symm))
end

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
