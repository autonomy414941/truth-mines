module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTools
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawTypes
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCentralRawForms
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawHomRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceHomFamilyClosed
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceHomFamilies
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVMiddleCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVRawCoordinates
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormArrays

/-!
# Finite-dimensionality of the two actual middle-column Hom groups

The twelve positive-incidence coefficients span the native degree-two
positive Hom cohomology. The two normalized moments at each incidence
give a twenty-four-dimensional spanning family for the native
negative Hom cohomology. These are the actual cohomology quotients of
the native Dolbeault section complexes, not formal surrogate spaces.
-/
namespace TruthMines.Results.WeakSemiregularityObstruction
open Bundle Set Filter Complex TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge
open scoped BigOperators ContDiff Manifold Matrix Topology
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local notation "A" => ppavCocycle10 (g:=3) le_rfl
local notation "B" => ppavCocycle6 (g:=3) le_rfl
local notation "Δ" => (-4*Complex.I:ℂ)

variable {m n:ℕ}
local instance ppavHSectionAdd (C:HolomorphicCocycle L₀ (Fin m))
    (E:HolomorphicCocycle L₀ (Fin n)) (k:ℕ):AddCommGroup ↥(ttSections C E k):=(ttSections C E k).addCommGroup
local instance ppavHSectionModule (C:HolomorphicCocycle L₀ (Fin m))
    (E:HolomorphicCocycle L₀ (Fin n)) (k:ℕ):Module ℂ ↥(ttSections C E k):=(ttSections C E k).module
local instance ppavHCycleAdd (C:HolomorphicCocycle L₀ (Fin m))
    (E:HolomorphicCocycle L₀ (Fin n)) (k:ℕ):AddCommGroup ↥(ttHomClosed C E k):=(ttHomClosed C E k).addCommGroup
local instance ppavHCycleModule (C:HolomorphicCocycle L₀ (Fin m))
    (E:HolomorphicCocycle L₀ (Fin n)) (k:ℕ):Module ℂ ↥(ttHomClosed C E k):=(ttHomClosed C E k).module

private def ttRawOf2LM (m n:ℕ):(Fin 3→Fin 3→PV→MidMat m n)→ₗ[ℂ]ttRaw m n 2 where
  toFun:=ttRawOf2
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

private def ppavRaw2LinearCycle {V:Type} [AddCommGroup V] [Module ℂ V]
    (C:HolomorphicCocycle L₀ (Fin m)) (E:HolomorphicCocycle L₀ (Fin n))
    (f:V→ₗ[ℂ](Fin 3→Fin 3→PV→MidMat m n))
    (hs:∀ c a b,ppavMidSmooth (f c a b)) (ha:∀ c,ppavRawAlt2 (f c))
    (hd:∀ c,ttRawDeck C E (ttRawOf2 (f c))) (hc:∀ c,ppavRawClosed2 (f c)):
    V→ₗ[ℂ]ttHomClosed C E 1:=by
  let l:V→ₗ[ℂ]ttForm 3 m n 2:=(ttRawRealizeLM m n 2).comp ((ttRawOf2LM m n).comp f)
  let s:V→ₗ[ℂ]ttSections C E 2:=l.codRestrict _ (fun c=>(ttRawSection2 C E (f c) (hs c) (ha c) (hd c)).property)
  exact s.codRestrict _ (fun c=>ttRawSection2_closed C E (f c) (hs c) (ha c) (hd c) (hc c))

private theorem ppavRaw2LinearCycle_extract {V:Type} [AddCommGroup V] [Module ℂ V]
    (C:HolomorphicCocycle L₀ (Fin m)) (E:HolomorphicCocycle L₀ (Fin n))
    (f:V→ₗ[ℂ](Fin 3→Fin 3→PV→MidMat m n))
    (hs:∀ c a b,ppavMidSmooth (f c a b)) (ha:∀ c,ppavRawAlt2 (f c))
    (hd:∀ c,ttRawDeck C E (ttRawOf2 (f c))) (hc:∀ c,ppavRawClosed2 (f c)) (x:V):
    ttRawExtract (ppavRaw2LinearCycle C E f hs ha hd hc x).val.val=ttRawOf2 (f x):=
  ttRawSection2_extract C E (f x) (hs x) (ha x) (hd x)

private theorem ppavRaw2_same_class (C:HolomorphicCocycle L₀ (Fin m)) (E:HolomorphicCocycle L₀ (Fin n))
    (F H:ttHomClosed C E 1) (W:Fin 3→PV→MidMat m n)
    (hS:∀ a,ppavMidSmooth (W a)) (hE:ttRawDeck C E (ttRawOf1 W))
    (he:∀ a b v,ttRawTo2 (ttRawExtract F.val.val) a b v-
      (ppavRectMatrixD a (W b) v-ppavRectMatrixD b (W a) v)=ttRawTo2 (ttRawExtract H.val.val) a b v):
    ttHomClass C E 1 F=ttHomClass C E 1 H:=by
  let w:=ttRawSection1 C E W hS hE
  have hw:ttDifferential C E 1 (Δ • w)=(F-H).val:=by
    apply Subtype.ext
    rw [ttSec_map_smul]
    change Δ • (ttD w.val)=(F-H).val.val
    apply ttRawExtract_injective
    · exact ((Δ • ttDifferential C E 1 w).property.2.1)
    · exact (F-H).val.property.2.1
    rw [ttRawExtract_D_eq w.val w.property.1,show ttRawExtract w.val=ttRawOf1 W from
      ttRawSection1_extract C E W hS hE]
    change ttRawD (ttRawOf1 W)=ttRawExtract (F.val.val-H.val.val)
    have hsub:(ttRawExtractLM m n 2) (F.val.val-H.val.val)=
      (ttRawExtractLM m n 2) F.val.val-(ttRawExtractLM m n 2) H.val.val:=map_sub _ _ _
    change ttRawExtract (F.val.val-H.val.val)=ttRawExtract F.val.val-ttRawExtract H.val.val at hsub
    rw [hsub]
    funext j v
    rw [ttRawD_of1]
    have hh:=he (j 0) (j 1) v
    have hj:(![j 0,j 1]:Fin 2→Fin 3)=j:=by funext k;fin_cases k <;> rfl
    simp only [ttRawTo2,hj] at hh
    change _=ttRawExtract F.val.val j v-ttRawExtract H.val.val j v
    apply eq_sub_iff_add_eq.mpr
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp hh).symm
  have h0:ttHomClass C E 1 (F-H)=0:=(ttHomClass_exact C E 1 _).mpr ⟨Δ • w,hw⟩
  rw [map_sub,sub_eq_zero] at h0
  exact h0

private def ppavPositiveCycle:IncCoord→ₗ[ℂ]ttHomClosed B A 1:=
  ppavRaw2LinearCycle B A ppavPosClass2_linear ppavPosClass2_smooth ppavPosClass2_alt
    (fun c=>(ttRawDeck_BA _).mpr (fun j=>ppavPosClass2_deck c (j 0) (j 1))) ppavPosClass2_closed

private def ppavNegativeCycle:IncCoord×IncCoord→ₗ[ℂ]ttHomClosed A B 1:=
  ppavRaw2LinearCycle A B ppavNegClass2_linear (fun c=>ppavNegClass2_smooth c.1 c.2)
    (fun c=>ppavNegClass2_alt c.1 c.2)
    (fun c=>(ttRawDeck_AB _).mpr (fun j=>ppavNegClass2_deck c.1 c.2 (j 0) (j 1)))
    (fun c=>ppavNegClass2_closed c.1 c.2)

private theorem ppavPositiveCycle_extract (c:IncCoord):
    ttRawExtract (ppavPositiveCycle c).val.val=ttRawOf2 (ppavPosClass2 c):=
  ppavRaw2LinearCycle_extract _ _ _ _ _ _ _ c

private theorem ppavNegativeCycle_extract (c d:IncCoord):
    ttRawExtract (ppavNegativeCycle (c,d)).val.val=ttRawOf2 (ppavNegClass2 c d):=
  ppavRaw2LinearCycle_extract _ _ _ _ _ _ _ (c,d)

private def ppavPositiveClassMap:IncCoord→ₗ[ℂ]ttHomCohom B A 1:=
  (ttHomClass B A 1).comp ppavPositiveCycle

private def ppavNegativeClassMap:IncCoord×IncCoord→ₗ[ℂ]ttHomCohom A B 1:=
  (ttHomClass A B 1).comp ppavNegativeCycle

private theorem ppavPositiveClassMap_surj:Function.Surjective ppavPositiveClassMap:=by
  intro x
  obtain ⟨F,rfl⟩:=ttHomClass_surj B A 1 x
  let f:=ttRawTo2 (ttRawExtract F.val.val)
  have hs(a b:Fin 3):ppavMidSmooth (f a b):=ttRawExtract_smooth F.val.val F.val.property.1 ![a,b]
  have hd(a b:Fin 3):ppavPosDeck (f a b):=
    (ttRawDeck_BA _).mp (ttRawExtract_deck B A F.val.val F.val.property.2.2) ![a,b]
  have hc:ppavRawClosed2 f:=ttRawTo2_closed B A F
  have ha:ppavRawAlt2 f:=ttRawTo2_alt _ (ttRawExtract_alternating F.val.val)
  obtain ⟨W,hWs,hWd,c,he⟩:=ppavPosRaw2_representatives f hs hd hc ha
  refine ⟨c,?_⟩
  change ttHomClass B A 1 (ppavPositiveCycle c)=ttHomClass B A 1 F
  symm
  apply ppavRaw2_same_class B A F (ppavPositiveCycle c) W hWs
    ((ttRawDeck_BA _).mpr (fun j=>hWd (j 0)))
  intro a b v
  rw [ppavPositiveCycle_extract]
  exact he a b v

private theorem ppavNegativeClassMap_surj:Function.Surjective ppavNegativeClassMap:=by
  intro x
  obtain ⟨F,rfl⟩:=ttHomClass_surj A B 1 x
  let f:=ttRawTo2 (ttRawExtract F.val.val)
  have hs(a b:Fin 3):ppavMidSmooth (f a b):=ttRawExtract_smooth F.val.val F.val.property.1 ![a,b]
  have hd(a b:Fin 3):ppavNegDeck (f a b):=
    (ttRawDeck_AB _).mp (ttRawExtract_deck A B F.val.val F.val.property.2.2) ![a,b]
  have hc:ppavRawClosed2 f:=ttRawTo2_closed A B F
  have ha:ppavRawAlt2 f:=ttRawTo2_alt _ (ttRawExtract_alternating F.val.val)
  obtain ⟨W,hWs,hWd,c,d,he⟩:=ppavNegRaw2_representatives f hs hd hc ha
  refine ⟨(c,d),?_⟩
  change ttHomClass A B 1 (ppavNegativeCycle (c,d))=ttHomClass A B 1 F
  symm
  apply ppavRaw2_same_class A B F (ppavNegativeCycle (c,d)) W hWs
    ((ttRawDeck_AB _).mpr (fun j=>hWd (j 0)))
  intro a b v
  rw [ppavNegativeCycle_extract]
  exact he a b v

private theorem ppavPositiveHom2_finite:
    Module.Finite ℂ (ttHomCohom B A 1) ∧ Module.finrank ℂ (ttHomCohom B A 1)≤12 :=by
  letI h:=Module.Finite.of_surjective ppavPositiveClassMap ppavPositiveClassMap_surj
  refine ⟨h,?_⟩
  have hle:=LinearMap.finrank_le_finrank_of_surjective ppavPositiveClassMap ppavPositiveClassMap_surj
  simpa [IncCoord,Module.finrank_pi_fintype] using hle

private theorem ppavNegativeHom2_finite:
    Module.Finite ℂ (ttHomCohom A B 1) ∧ Module.finrank ℂ (ttHomCohom A B 1)≤24 :=by
  letI h:=Module.Finite.of_surjective ppavNegativeClassMap ppavNegativeClassMap_surj
  refine ⟨h,?_⟩
  have hle:=LinearMap.finrank_le_finrank_of_surjective ppavNegativeClassMap ppavNegativeClassMap_surj
  simpa [IncCoord,Module.finrank_prod,Module.finrank_pi_fintype] using hle

end
end TruthMines.Results.WeakSemiregularityObstruction
