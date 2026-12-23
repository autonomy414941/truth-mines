import CasselsCyclicLocalCommonStageScratch
import CasselsAuxiliaryUnramifiedCharacterScratch

set_option autoImplicit false
noncomputable section

namespace CasselsCyclicBrauerMixedNormKernelsScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Transcendence
open CasselsCyclicLocalCommonStageScratch CasselsCyclicLocalScalarHomScratch
open CasselsDirectPadicBrauerLocalizationScratch CasselsPadicRelativeModelInvariantScratch
open CasselsPointedFiniteBrauerInvariantScratch CasselsScalarBocksteinBilinearityScratch
open CasselsCanonicalBrauerKernelScratch CasselsRationalCircleTorsionScratch
open CasselsPointedUnramifiedCyclicValueScratch CasselsRationalRootNormalizationScratch
open CasselsRationalHeckeReciprocityScratch CasselsAuxiliaryUnramifiedCharacterScratch

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

local notation "v" => finPlace K ι
local notation "B" => Place.Completion (Place.fin v)
local notation "F" => localField K ι

private theorem mixedCutout_le (χ η : GalChar K) (k : ℤ) :
    (χ / η^k).H ≤ χ.H ⊔ η.H := by
  apply (Char.H_le_iff _ (χ.le_H.trans le_sup_left)).2
  intro g hg
  rw [GKrel_sup] at hg
  have h1 : χ g = 1 := (Char.mem_ker χ).mp (χ.GKrel_H ▸ hg.1)
  have h2 : η g = 1 := (Char.mem_ker η).mp (η.GKrel_H ▸ hg.2)
  rw [Char.mem_ker,Char.div_apply,Char.zpow_apply,h1,h2,one_zpow,div_one]

section AnyStage

variable {W : IntermediateField ℚ ℂ} [NumberField W] [(GKrel K W).Normal]
variable (hKW : K ≤ W) (χ η : GalChar K) (k : ℤ)
variable (hχ : χ.H ≤ W) (hη : η.H ≤ W) (hmix : (χ/η^k).H ≤ W)
local notation "T" => localField W ι

private theorem cutoutOnModelStage_mix :
    letI := iAlg ι hKW
    cutoutOnModelStage hKW ι (χ/η^k) hmix =
      cutoutOnModelStage hKW ι χ hχ / cutoutOnModelStage hKW ι η hη ^ k := by
  let aKW := incAlg hKW
  let aFT := iAlg ι hKW
  apply MonoidHom.ext
  intro g
  let s := modelDecomposition ι hKW g
  obtain ⟨t,ht⟩ := restrictRel_surjective hKW s
  have hEval (ψ : GalChar K) (hψ : ψ.H ≤ W) : cutoutOnModelStage hKW ι ψ hψ g = ψ.toUnits t := by
    apply Units.ext
    change ψ.onRel hKW hψ s = ψ t
    rw [← ht,Char.onRel_restrictRel]
  change cutoutOnModelStage hKW ι (χ/η^k) hmix g =
    cutoutOnModelStage hKW ι χ hχ g / cutoutOnModelStage hKW ι η hη g ^ k
  rw [hEval (χ/η^k) hmix,hEval χ hχ,hEval η hη]
  apply Units.ext
  rw [Units.val_div_eq_div_val,Units.val_zpow_eq_zpow_val]
  exact Char.div_apply χ (η^k) t |>.trans (congrArg (fun b => χ t / b) (Char.zpow_apply η k t))

set_option maxHeartbeats 115000 in
include hKW hχ hη hmix in
private theorem brauerScalarHom_mix_on_stage (a : Bˣ) :
    brauerScalarHom (χ/η^k) ι a =
      brauerScalarHom χ ι a / brauerScalarHom η ι a ^ k := by
  let aFT := iAlg ι hKW
  let cF : CharZero F := Local.charZero p F
  let fp : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)
  let fF : Finite (res F) := Module.finite_of_finite (res ℚ_[p])
  let tFT : IsScalarTower ℚ_[p] F T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let fFT := FiniteDimensional.right ℚ_[p] F T
  let gFT := pointed_isGalois ι hKW
  let I := finiteModelInvariant p F T (localField_monotone ι hKW) gFT
  let u : Fˣ := Units.map (completionEquiv K ι).toRingEquiv.toRingHom.toMonoidHom a
  let e := rootMul.comp (I.toMultiplicative.comp (scalarCyclicCharacterHom F T u))
  have he (ψ : GalChar K) (hψ : ψ.H ≤ W) :
      brauerScalarHom ψ ι a = e (cutoutOnModelStage hKW ι ψ hψ) :=
    (brauerScalarHom_apply ψ ι a).trans
      (congrArg (fun z => (rationalRoot z).toMul) (scalarValue_common_stage hKW ι ψ hψ a))
  rw [he (χ/η^k) hmix,he χ hχ,he η hη,cutoutOnModelStage_mix ι hKW χ η k hχ hη hmix]
  let c := cutoutOnModelStage hKW ι χ hχ
  let d := cutoutOnModelStage hKW ι η hη
  exact (map_div e c (d^k)).trans (congrArg (fun z => e c / z) (map_zpow e d k))

end AnyStage

theorem brauerScalarHom_mix (χ η : GalChar K) (k : ℤ) (a : Bˣ) :
    brauerScalarHom (χ/η^k) ι a =
      brauerScalarHom χ ι a / brauerScalarHom η ι a ^ k := by
  let W := χ.H ⊔ η.H
  let h : K ≤ W := χ.le_H.trans le_sup_left
  let nW : (GKrel K W).Normal := by
    change (GKrel K (χ.H ⊔ η.H)).Normal
    rw [GKrel_sup]
    infer_instance
  exact brauerScalarHom_mix_on_stage ι h χ η k le_sup_left le_sup_right (mixedCutout_le χ η k) a

private theorem match_zpow {χ : GalChar K} {ψ : Hecke K} (h : Match χ ψ) (k : ℤ) :
    Match (χ ^ k) (ψ ^ k) := by
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using h.pow n
  | negSucc n => simpa only [zpow_negSucc] using (h.pow (n+1)).inv

theorem heckeScalarHom_mix (χ η : GalChar K) (k : ℤ) (a : Bˣ) :
    heckeScalarHom (χ/η^k) ι a =
      heckeScalarHom χ ι a / heckeScalarHom η ι a ^ k := by
  let full : Full := TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  have h : (χ/η^k).hecke = χ.hecke / η.hecke ^ k :=
    (χ/η^k).match_hecke.eq_right (χ.match_hecke.div (match_zpow η.match_hecke k))
  apply Units.ext
  rw [Units.val_div_eq_div_val,Units.val_zpow_eq_zpow_val,heckeScalarHom_val,heckeScalarHom_val,
    heckeScalarHom_val,h,Hecke.component_div,Hecke.component_zpow]
  simp only [Char.div_apply,Char.zpow_apply]

/-- All mixed norm kernels on the genuine finite local field,
not merely the kernels of two individual characters. -/
theorem brauer_hecke_mixed_kernels (χ η : GalChar K) (k : ℤ) (a : Bˣ) :
    brauerScalarHom χ ι a / brauerScalarHom η ι a ^ k = 1 ↔
      heckeScalarHom χ ι a / heckeScalarHom η ι a ^ k = 1 := by
  rw [← brauerScalarHom_mix,← heckeScalarHom_mix]
  exact brauerScalarHom_eq_one_iff _ ι a

#print axioms brauer_hecke_mixed_kernels

end CasselsCyclicBrauerMixedNormKernelsScratch
