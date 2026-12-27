module

public import TruthMines.Results.SubextremalKerrHorizonGluing.MomentMaps

/-!
# Pointwise calculus for the round spin-two projection
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


abbrev Mat := Fin 3 → Fin 3 → ℝ

def form (c : Bool) (p : Pt2) (x y : ℝ) : Mat :=
  fun a d => killingChartOfPlanar c (fun _ => x) (fun _ => y) (fun _ => -x) a d p

def Pure (c : Bool) (p : Pt2) (V : Mat) : Prop := ∃ x y, V = form c p x y

def spinPart (c : Bool) (p : Pt2) (V : Mat) : Mat :=
  fun a d => ∑ j : Fin 3, ∑ k : Fin 3, (roundTanTracefreeWeight a d j k).chart c p * V j k

variable {c : Bool} {p : Pt2} {V : Mat}

lemma spinPart_eq (c : Bool) (p : Pt2) (V : Mat) :
    spinPart c p V = form c p
      ((1/2 : ℝ) * (planar22OfKilling c (fun a d _ => V a d) p -
        planar33OfKilling c (fun a d _ => V a d) p))
      (planar23OfKilling c (fun a d _ => V a d) p) := by
  funext a d
  simp only [spinPart,roundTanTracefreeWeight_chart_eq,form,killingChartOfPlanar,
    slotTf22,slotTf23,slotPlanar22,slotPlanar23,slotPlanar33,
    planar22OfKilling,planar33OfKilling,planar23OfKilling,
    ← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma Pure.fixed (h : Pure c p V) : spinPart c p V = V := by
  rcases h with ⟨x,y,rfl⟩
  rw [spinPart_eq]
  have he := planarOfKilling_killingChartOfPlanar c (fun _ => x) (fun _ => y) (fun _ => -x) p
  unfold planar22OfKilling planar33OfKilling planar23OfKilling at he ⊢
  unfold form
  rw [he.1,he.2.1,he.2.2,show (1/2:ℝ)*(x - -x) = x by ring]

lemma Pure.symm (h : Pure c p V) (a d : Fin 3) : V a d = V d a := by
  rcases h with ⟨x,y,rfl⟩
  unfold form killingChartOfPlanar
  ring

lemma Pure.tr (h : Pure c p V) : ∑ a : Fin 3, V a a = 0 := by
  rcases h with ⟨x,y,rfl⟩
  obtain ⟨hx,hxy,hy⟩ := sum_killVec_orthog c p
  simp only [Fin.sum_univ_three,form,killingChartOfPlanar] at hx hxy hy ⊢
  linear_combination x * (hx.trans hy.symm) + (2*y)*hxy

lemma Pure.tan (h : Pure c p V) (a : Fin 3) :
    ∑ d : Fin 3, (SmoothSphereFn.sphereOmega d).chart c p * V a d = 0 := by
  rcases h with ⟨x,y,rfl⟩
  have h1 := one_add_normSq2_ne_zero p
  cases c <;>
    (simp only [Fin.sum_univ_three, SmoothSphereFn.sphereOmega, poleSign,
      form,killingChartOfPlanar,killVecX,killVecY]
     field_simp [h1]; unfold normSq2; ring)

def parity (a d : Fin 3) := killHalfTurnSign a * killHalfTurnSign d

lemma parity_sq (a d : Fin 3) : parity a d ^ 2 = 1 := by
  simp [parity,mul_pow,killHalfTurnSign_sq]

lemma Pure.average {W : Mat} (h : Pure c p V) (hw : Pure c (halfTurn2 p) W) :
    Pure c p (fun a d => (1/2:ℝ)*(V a d + parity a d * W a d)) := by
  rcases h with ⟨x,y,rfl⟩
  rcases hw with ⟨z,t,rfl⟩
  refine ⟨(x+z)/2,(y+t)/2,?_⟩
  funext a d
  have ha : parity a d * form c (halfTurn2 p) z t a d = form c p z t a d := by
    unfold form
    rw [killingChartOfPlanar_halfTurn2 _ _ _ _ _ _ _ rfl rfl rfl]
    change parity a d * (parity a d * _) = _
    rw [← mul_assoc,← sq,parity_sq,one_mul]
  rw [ha]
  unfold form killingChartOfPlanar
  ring

end TruthMines.SubextremalKerrHorizonGluing.Correction
