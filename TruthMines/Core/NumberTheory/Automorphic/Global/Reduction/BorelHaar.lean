/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.BorelCoordinates
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.CoordinateScale
public import TruthMines.Core.MeasureTheory.FactorizationHaar

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField Topology
open scoped Classical BigOperators ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "B" => normOneBorel n K
local notation "D" => normOneTorus n K
local notation "N" => Pattern.grp (Pattern.full n) (Adele K)
local notation "I" => Index (Pattern.full n)
local notation "μN" => adelicHaar (Pattern.full n) K

def torusRootScale (t : Fin n→Idele K) : I→Idele K :=
  fun α=>t α.val.1/t α.val.2

def borelWeight (t : Fin n→Idele K) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ α : I,Idele.moduleCharacter (torusRootScale t α))⁻¹)

theorem borelWeight_ne_zero (t : Fin n→Idele K) : borelWeight t≠0 :=
  (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Finset.prod_pos fun _ _=>Idele.moduleCharacter_pos _))).ne'

theorem borelWeight_mul (t v : Fin n→Idele K) : borelWeight (t*v)=borelWeight t*borelWeight v := by
  have he (α : I) : torusRootScale (t*v) α=torusRootScale t α*torusRootScale v α := by
    simp [torusRootScale,Pi.mul_apply,mul_div_mul_comm]
  simp only [borelWeight,he,map_mul,Finset.prod_mul_distrib,mul_inv,ENNReal.ofReal_mul
    (inv_nonneg.mpr (Finset.prod_nonneg fun _ _=>(Idele.moduleCharacter_pos _).le))]

theorem continuous_borelWeight : Continuous (borelWeight (n:=n) (K:=K)) := by
  change Continuous (fun t : Fin n→Idele K=>ENNReal.ofReal ((∏ α : I,Idele.moduleCharacter (torusRootScale t α))⁻¹))
  apply ENNReal.continuous_ofReal.comp
  apply Continuous.inv₀ (continuous_finsetProd _ (fun α _=>Idele.continuous_moduleCharacter.comp
    ((continuous_apply α.val.1).div' (continuous_apply α.val.2))))
  intro t
  exact (Finset.prod_pos fun α _=>Idele.moduleCharacter_pos (torusRootScale t α)).ne'

def torusConjugation (t : Fin n→Idele K) (u : N) : N :=
  grpOfCoords (Pattern.full n) (coordinateScale (torusRootScale t) (homeomorphCoords (Pattern.full n) K u))

theorem continuous_torusConjugation (t : Fin n→Idele K) : Continuous (torusConjugation t) :=
  (homeomorphCoords (Pattern.full n) K).symm.continuous.comp
    ((continuous_coordinateScale _).comp (homeomorphCoords (Pattern.full n) K).continuous)

theorem torusConjugation_val (t : Fin n→Idele K) (u : N) :
    (torusConjugation t u).val=ideleDiag t*u.val*(ideleDiag t)⁻¹ := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [ideleDiag,Gn.diag_conj]
  by_cases hij : i<j
  · rw [torusConjugation,grpOfCoords_apply_of_lt (Pattern.full n) _ hij]
    change Idele.toAdele (t i/t j)*u.val i j=_
    congr 1
  · rw [(torusConjugation t u).property hij,u.property hij]
    by_cases h : i=j
    · subst j
      simp
    · rw [Matrix.one_apply_ne h,mul_zero]

theorem map_torusConjugation (t : Fin n→Idele K) :
    Measure.map (torusConjugation t) μN=borelWeight t • μN := by
  let e := homeomorphCoords (Pattern.full n) K
  have he : MeasurePreserving e.symm (dxVec I K) μN := measurePreserving_homeomorphCoords_symm _ _
  have hcomp : (torusConjugation t) ∘ e.symm=e.symm ∘ coordinateScale (torusRootScale t) := by
    funext x
    change e.symm (coordinateScale _ (e (e.symm x)))=_
    rw [e.apply_symm_apply]
    rfl
  rw [←he.map_eq,Measure.map_map (continuous_torusConjugation t).measurable e.symm.continuous.measurable,
    hcomp,←Measure.map_map e.symm.continuous.measurable (continuous_coordinateScale _).measurable,
    map_coordinateScale,Measure.map_smul,he.map_eq]
  · rfl
  · exact e.symm.continuous.measurable.aemeasurable

theorem borelElement_mul (t v : D) (u w : N) :
    borelElement t u*borelElement v w=borelElement (t*v) (u*torusConjugation t.val w) := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [Subgroup.coe_mul,borelElement_val,torusConjugation_val,ideleDiag_mul]
  group

local instance : SecondCountableTopology N := (homeomorphCoords (Pattern.full n) K).secondCountableTopology

def borelCoordinateMeasure (μD : Measure D) : Measure (D×N) :=
  Measure.withDensity (Measure.prod μD (adelicHaar (Pattern.full n) K))
    (fun z : D×N=>borelWeight (n:=n) (K:=K) z.1.val)

def normOneBorelHaar (μD : Measure D) : Measure B :=
  Measure.map (normOneBorelHomeomorph (n:=n) (K:=K)) (borelCoordinateMeasure (n:=n) (K:=K) μD)

theorem borelWeight_ne_top (t : Fin n→Idele K) : borelWeight t≠⊤ := ENNReal.ofReal_ne_top

def borelCoordinateLeft (t : D) (u : N) (z : D×N) : D×N :=
  (t*z.1,u*torusConjugation t.val z.2)

theorem continuous_borelCoordinateLeft (t : D) (u : N) : Continuous (borelCoordinateLeft t u) :=
  (continuous_const.mul continuous_fst).prodMk
    (continuous_const.mul ((continuous_torusConjugation t.val).comp continuous_snd))

private theorem map_borelBase_left (μD : Measure D) [μD.IsHaarMeasure] (t : D) (u : N) :
    Measure.map (borelCoordinateLeft t u) (μD.prod μN)=borelWeight t.val • (μD.prod μN) := by
  let S : N→N := fun v=>u*torusConjugation t.val v
  have hS : Continuous S := continuous_const.mul (continuous_torusConjugation t.val)
  have hmapN : Measure.map S μN=borelWeight t.val • μN := by
    have he : S=(u*·) ∘ torusConjugation t.val := rfl
    rw [he,←Measure.map_map (measurable_const_mul u) (continuous_torusConjugation t.val).measurable,
      map_torusConjugation,Measure.map_smul,map_mul_left_eq_self]
    exact (measurable_const_mul u).aemeasurable
  have hmap := Measure.map_prod_map (f:=fun v : D=>t*v) (g:=S) μD μN (measurable_const_mul t) hS.measurable
  have he : borelCoordinateLeft t u=Prod.map (t*·) S := rfl
  rw [he,←hmap,map_mul_left_eq_self,hmapN,Measure.prod_smul_right]

set_option maxHeartbeats 800000 in
theorem map_borelCoordinateMeasure_left (μD : Measure D) [μD.IsHaarMeasure] (t : D) (u : N) :
    Measure.map (borelCoordinateLeft t u) (borelCoordinateMeasure μD)=borelCoordinateMeasure μD := by
  let S := borelCoordinateLeft t u
  let base : Measure (D×N) := μD.prod μN
  let w : D×N→ℝ≥0∞ := fun z=>borelWeight z.1.val
  let a := borelWeight t.val
  have hw : Measurable w := continuous_borelWeight.measurable.comp (measurable_subtype_coe.comp measurable_fst)
  have hS : Measurable S := (continuous_borelCoordinateLeft t u).measurable
  have ha : a≠0 := borelWeight_ne_zero _
  have hat : a≠⊤ := borelWeight_ne_top _
  have hweight (z : D×N) : w (S z)=a*w z := by
    change borelWeight (t*z.1).val=a*w z
    exact borelWeight_mul _ _
  have hweight' (z : D×N) : w z=a⁻¹*w (S z) := by
    rw [hweight,←mul_assoc,ENNReal.inv_mul_cancel ha hat,one_mul]
  change Measure.map S (base.withDensity w)=base.withDensity w
  apply Measure.ext_of_lintegral
  intro f hf
  let H : D×N→ℝ≥0∞ := fun z=>w z*f z
  have hH : Measurable H := hw.mul hf
  have hF : Measurable (fun z=>f (S z)) := hf.comp hS
  calc
    _ = ∫⁻ z,w z*f (S z) ∂base := by
      rw [lintegral_map hf hS]
      exact lintegral_withDensity_eq_lintegral_mul _ hw hF
    _ = a⁻¹*∫⁻ z,H (S z) ∂base := by
      calc
        _ = ∫⁻ z,a⁻¹*H (S z) ∂base := by
          apply lintegral_congr
          intro z
          rw [hweight' z,mul_assoc]
        _ = _ := lintegral_const_mul _ (hH.comp hS)
    _ = a⁻¹*∫⁻ z,H z ∂Measure.map S base := by rw [lintegral_map hH hS]
    _ = a⁻¹*(a*∫⁻ z,H z ∂base) := by rw [map_borelBase_left,lintegral_smul_measure];rfl
    _ = ∫⁻ z,H z ∂base := by rw [←mul_assoc,ENNReal.inv_mul_cancel ha hat,one_mul]
    _ = _ := (lintegral_withDensity_eq_lintegral_mul _ hw hf).symm

theorem map_normOneBorelHaar_left (μD : Measure D) [μD.IsHaarMeasure] (b : B) :
    Measure.map (b*·) (normOneBorelHaar μD)=normOneBorelHaar μD := by
  obtain ⟨⟨t,u⟩,rfl⟩ := (normOneBorelHomeomorph (K:=K) (n:=n)).surjective b
  let e := normOneBorelHomeomorph (K:=K) (n:=n)
  have he := e.continuous.measurable
  have hcomp : (fun b : B=>e (t,u)*b) ∘ e = e ∘ borelCoordinateLeft t u := by
    funext z
    exact borelElement_mul t z.1 u z.2
  change Measure.map (e (t,u)*·) (Measure.map e (borelCoordinateMeasure μD))=_
  rw [Measure.map_map (measurable_const_mul _) he,hcomp,
    ←Measure.map_map he (continuous_borelCoordinateLeft t u).measurable,
    map_borelCoordinateMeasure_left]
  rfl

set_option maxHeartbeats 800000 in
theorem normOneBorelHaar_isHaar (μD : Measure D) [μD.IsHaarMeasure] : (normOneBorelHaar (n:=n) (K:=K) μD).IsHaarMeasure := by
  let : SigmaFinite μD := IsHaarMeasure.sigmaFinite μD
  let e := normOneBorelHomeomorph (n:=n) (K:=K)
  let base := μD.prod μN
  let : base.IsOpenPosMeasure := by unfold base;infer_instance
  let w : D×N→ℝ≥0∞ := fun z=>borelWeight z.1.val
  have hw : Measurable w := continuous_borelWeight.measurable.comp (measurable_subtype_coe.comp measurable_fst)
  have he (S : Set B) (hS : MeasurableSet S) :
      normOneBorelHaar (n:=n) (K:=K) μD S=(base.withDensity w) (e ⁻¹' S) :=
    Measure.map_apply e.continuous.measurable hS
  refine { toIsMulLeftInvariant := ?_, lt_top_of_isCompact := ?_, toIsOpenPosMeasure := ?_ }
  · intro C hC
    have hC' : IsCompact (e ⁻¹' C) := e.isCompact_preimage.mpr hC
    let V (z : D×N) : ℝ := (∏ α : I,Idele.moduleCharacter (torusRootScale z.1.val α))⁻¹
    have hV : Continuous V := by
      apply Continuous.inv₀
      · exact continuous_finsetProd _ (fun α _=>Idele.continuous_moduleCharacter.comp
          (((continuous_apply α.val.1).comp (continuous_subtype_val.comp continuous_fst)).div'
            ((continuous_apply α.val.2).comp (continuous_subtype_val.comp continuous_fst))))
      · intro z
        exact (Finset.prod_pos fun α _=>Idele.moduleCharacter_pos (torusRootScale z.1.val α)).ne'
    obtain ⟨C₀,hC₀⟩ := (hC'.image hV).bddAbove
    rw [he C hC.measurableSet,withDensity_apply _ hC'.measurableSet]
    have hle (z : D×N) (hz : z∈e ⁻¹' C) : w z≤ENNReal.ofReal C₀ :=
      ENNReal.ofReal_le_ofReal (hC₀ ⟨z,hz,rfl⟩)
    calc
      _ ≤ ∫⁻ z in e ⁻¹' C,ENNReal.ofReal C₀ ∂base := setLIntegral_mono' hC'.measurableSet hle
      _ = ENNReal.ofReal C₀*base (e ⁻¹' C) := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC'.measure_lt_top
  · constructor
    intro b
    exact map_normOneBorelHaar_left μD b
  · constructor
    intro S hS hne
    by_contra hnz
    have hpre : (e ⁻¹' S).Nonempty := hne.preimage e.surjective
    have ho : IsOpen (e ⁻¹' S) := hS.preimage e.continuous
    have hac : base ≪ base.withDensity w :=
      withDensity_absolutelyContinuous' hw.aemeasurable (ae_of_all _ (fun z=>borelWeight_ne_zero z.1.val))
    have hzero : (base.withDensity w) (e ⁻¹' S)=0 := by
      rw [←he S hS.measurableSet]
      exact hnz
    exact ho.measure_ne_zero base hpre (hac hzero)

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

end
end
