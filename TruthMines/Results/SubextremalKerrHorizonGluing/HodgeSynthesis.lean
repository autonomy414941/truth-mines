module

public import TruthMines.Results.SubextremalKerrHorizonGluing.HodgePotential

/-!
# Round tensor reconstruction from smooth Hodge measurements
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


structure Spin (T : Sym2KillingL) : Prop where
  symm : ∀ a d : Fin 3, T a d = T d a
  tan : ∀ a : Fin 3, ∑ d : Fin 3, SmoothSphereFn.sphereOmega d * T a d = 0
  tr : ∑ a : Fin 3, T a a = 0
  turn : ∀ a d : Fin 3, SmoothSphereFn.halfTurnLinear (T a d) =
    (killHalfTurnSign a * killHalfTurnSign d) • T a d

lemma Spin.sub {T U : Sym2KillingL} (hT : Spin T) (hU : Spin U) : Spin (T - U) where
  symm a d := congrArg₂ (· - ·) (hT.symm a d) (hU.symm a d)
  tan a := by simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,hT.tan,hU.tan,sub_zero]
  tr := by simp only [Pi.sub_apply,Finset.sum_sub_distrib,hT.tr,hU.tr,sub_zero]
  turn a d := by simp only [Pi.sub_apply,map_sub,hT.turn,hU.turn,smul_sub]

def back (s : ℕ) : SphereEvenL2H s →L[ℝ] SphereH (s+4) :=
  (toScalar (s+4)).comp (biharmonicSpin2L2Equiv s).symm.toContinuousLinearMap

def recover (s : ℕ) : Potentials s →L[ℝ] Sym2KillingH (s+2) :=
  (roundSpin2SynthH (s+2)).comp (((back s).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((back s).comp (ContinuousLinearMap.snd ℝ _ _)))

lemma back_compress (s : ℕ) (u : SphereH s) :
    back s (compress s u) = (potential s u).1.1 := rfl

lemma recover_apply (s : ℕ) (y : Potentials s) :
    recover s y = roundSpin2SynthH (s+2) (back s y.1,back s y.2) := by
  simp only [recover,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']

lemma hodge_apply (s : ℕ) (T : Sym2KillingH (s+2)) :
    hodge s T = (compress s (divDivKillingH s T),compress s (curlDivKillingH s T)) := by
  simp only [hodge,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply]

lemma compress_back (s : ℕ) (v : SphereEvenL2H s) :
    compress s (biharmonicSpin2H s (back s v)) = v := by
  have he : biharmonicSpin2H s (back s v) = v.1.1 :=
    congrArg (fun z => z.1.1) ((biharmonicSpin2L2Equiv s).apply_symm_apply v)
  simp [he,compress]

lemma hodge_recover (s : ℕ) (y : Potentials s) : hodge s (recover s y) = y := by
  rw [hodge_apply,recover_apply,divDivKillingH_roundSpin2SynthH,curlDivKillingH_roundSpin2SynthH,
    compress_back,compress_back]

lemma recover_smooth (T : Sym2KillingL) :
    ∃ U : Sym2KillingL, Spin U ∧
      recover 0 (hodge 0 (smoothToSym2KillingH 2 T)) = smoothToSym2KillingH 2 U := by
  obtain ⟨f,hf,h₁⟩ := potential_smooth (divDivKillingL T)
  obtain ⟨g,hg,h₂⟩ := potential_smooth (curlDivKillingL T)
  obtain ⟨a,b,c,d,_⟩ := roundSpin2SynthSmooth_props f g hf hg
  refine ⟨roundSpin2SynthSmooth f g,⟨a,b,c,d⟩,?_⟩
  rw [recover_apply,hodge_apply]
  dsimp only
  have hd : divDivKillingH 0 (smoothToSym2KillingH 2 T) =
      smoothToSphereH 0 (divDivKillingL T) := divDivKillingH_smooth 0 T
  have hc : curlDivKillingH 0 (smoothToSym2KillingH 2 T) =
      smoothToSphereH 0 (curlDivKillingL T) := curlDivKillingH_smooth 0 T
  rw [back_compress,back_compress,hd,hc,h₁,h₂]
  exact roundSpin2SynthH_smooth 2 f g

lemma Spin.reconstruct {T : Sym2KillingL} (h : Spin T) :
    recover 0 (hodge 0 (smoothToSym2KillingH 2 T)) = smoothToSym2KillingH 2 T := by
  obtain ⟨U,hu,he⟩ := recover_smooth T
  have hm : hodge 0 (smoothToSym2KillingH 2 (U-T)) = 0 := by
    have hd : smoothToSym2KillingH 2 (U-T) = smoothToSym2KillingH 2 U - smoothToSym2KillingH 2 T :=
      funext fun a => funext fun d => smoothToSphereH_sub _ _ _
    rw [hd,← he,map_sub,hodge_recover,sub_self]
  have hs := hu.sub h
  have hz := eq_zero_of_retractEvenL2_divDiv_curlDiv_eq_zero _ hs.symm hs.tan hs.tr hs.turn
    (congrArg Prod.fst hm) (congrArg Prod.snd hm)
  rw [he, show U = T from funext fun a => funext fun d => sub_eq_zero.mp (hz a d)]

end TruthMines.SubextremalKerrHorizonGluing.Correction
