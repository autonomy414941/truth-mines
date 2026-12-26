/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.SmoothInduction
public import TruthMines.Results.TripleProductFiberObstruction.CompactPatch
public import TruthMines.Results.TripleProductFiberObstruction.Statement.Assembly

/-!
# A compact geometric lift with exactly one valuation shell

The last diagonal can be made unrestricted in the unit group by our
choice of level. It cannot have any other norm on the induced support.
Use this to calculate the untruncated integral with a scalar of our choice.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open Matrix MeasureTheory Topology Filter
open TruthMines.Results.SelfDualConverseSharpness

public structure UnitPatch (D : InducingData) where
  A : Whittaker D 1 4
  B : Whittaker D (-1) 2
  V : Set Lift
  compact : IsCompact V
  openSet : IsOpen V
  origin : 1 ∈ V
  det : ∀ z ∈ V, ‖(GeneralLinearGroup.det z.2 : K)‖ = 1
  main : ∀ z ∈ V, ∀ p t, A.val (p,argument z.2 t * z.1) = if ‖t.val‖ = 1 then 1 else 0
  aux : ∀ z ∈ V, ∀ p, B.val (p,z.2) = 1

public lemma patch_exists (D : InducingData) : Nonempty (UnitPatch D) := by
  obtain ⟨A,_,hs,hj⟩ := induced D 4 (ε := 1) norm_one
  obtain ⟨B,hb,_⟩ := induced D 2 (ε := -1) (by simp)
  have h₁ : ∀ᶠ z : Lift in 𝓝 1, ‖(GeneralLinearGroup.det z.2 : K)‖ = 1 := by
    have hd : Continuous (fun z : Lift => (GeneralLinearGroup.det z.2 : K)) :=
      (Units.continuous_val.comp continuous_snd).matrix_det
    have ht := (hd.sub (continuous_const (y := (1 : K)))).norm.tendsto (1 : Lift)
    simp only [Pi.sub_apply,Prod.snd_one,map_one,Units.val_one,sub_self,norm_zero] at ht
    exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hz =>
      norm_one_of_norm_sub_one_lt hz
  have h₂ : Tendsto (fun z : Lift => block z.2 1 * z.1) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun z : Lift => block z.2 1 * z.1) :=
      (block_continuous.comp (continuous_snd.prodMk continuous_const)).mul continuous_fst
    simpa [block_one] using hc.tendsto (1 : Lift)
  have h₃ : Tendsto (fun z : Lift => z.2) (𝓝 1) (𝓝 1) := continuous_snd.tendsto _
  obtain ⟨V,hc,ho,h1,hV⟩ := compact_open_inside
    (h₁.and ((h₂.eventually A.smooth).and (h₃.eventually B.smooth)))
  refine ⟨⟨A,B,V,hc,ho,h1,fun _ hz => (hV hz).1,?_,?_⟩⟩
  · intro z hz p t
    have he : argument z.2 t = argument 1 t * block z.2 1 := by
      rw [argument,argument,block_mul,one_mul,mul_one]
    rw [he,mul_assoc,(hV hz).2.1 p]
    split
    · exact hj _ _ (level_arg ‹_›)
    · by_contra ha
      obtain ⟨u,hu⟩ := hs _ _ ha
      exact absurd (unit_of_arg hu) (by assumption)
  · intro z hz p
    simpa only [one_mul,hb] using (hV hz).2.2 p 1

variable {D : InducingData} (P : UnitPatch D)

public lemma UnitPatch.vol : Measure.haar.real P.V ≠ 0 :=
  volume_ne_zero P.openSet P.compact ⟨_,P.origin⟩

public lemma UnitPatch.degree (z : Lift) (hz : z ∈ P.V) :
    ordInt ground (GeneralLinearGroup.det z.2) = 0 :=
  (ordInt_eq_zero_iff _ _).mpr (P.det z hz)

variable {U : Type} [TopologicalSpace U]

@[expose] public def UnitPatch.lift (a : C(U, ℂ)) : SectionLift U where
  val := ⟨fun x => P.V.indicator (fun _ => a x.2 / Measure.haar.real P.V) x.1,by
    let s : Set (Lift × U) := Prod.fst ⁻¹' P.V
    have hs : IsClopen s :=
      (show IsClopen P.V from ⟨P.compact.isClosed,P.openSet⟩).preimage continuous_fst
    have he : (fun x : Lift × U =>
        P.V.indicator (fun _ => a x.2 / Measure.haar.real P.V) x.1) =
        s.indicator (fun x => a x.2 / Measure.haar.real P.V) := by
      funext x
      by_cases hx : x.1 ∈ P.V <;> simp [s,hx]
    rw [he]
    exact hs.continuous_indicator ((a.continuous.comp continuous_snd).div_const _)⟩
  support _ _ _ _ _ := ⟨P.V,P.compact,fun _ _ u _ _ h _ _ =>
    Classical.byContradiction fun hn =>
      h (Set.indicator_of_notMem hn (fun _ => a u / (Measure.haar.real P.V : ℂ)))⟩

public lemma UnitPatch.shell (a : C(U, ℂ)) (p : Label) (L : ℤ) (t : Kˣ) (u : U) :
    Chart.shell D P.A P.B (P.lift a) p L t u = if L = 0 ∧ ‖t.val‖ = 1 then a u else 0 := by
  let r := if L = 0 ∧ ‖t.val‖ = 1 then a u else 0
  trans ∫ z, P.V.indicator (fun _ => r / (Measure.haar.real P.V : ℂ)) z ∂Measure.haar
  · apply integral_congr_ae
    filter_upwards with z
    rw [show (P.lift a).val (z,u) = P.V.indicator (fun _ => a u / (Measure.haar.real P.V : ℂ)) z
      from rfl]
    by_cases hz : z ∈ P.V
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,P.degree _ hz,P.aux _ hz,
        P.main _ hz,P.det _ hz]
      by_cases hL : L = 0
      · by_cases ht : ‖t.val‖ = 1
        · simp only [r,hL,ht,Real.sqrt_one,Complex.ofReal_one,mul_one,div_one,
            and_self,↓reduceIte]
        · simp only [r,hL,ht,and_false,↓reduceIte,mul_zero,zero_mul,zero_div]
      · simp only [r,hL,Ne.symm hL,false_and,↓reduceIte,zero_div]
    · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hz,zero_mul,zero_mul,zero_div,
        ite_self]
  · rw [integral_indicator P.openSet.measurableSet,setIntegral_const,Complex.real_smul]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr P.vol)

end TruthMines.Results.TripleProductFiberObstruction.Chart
