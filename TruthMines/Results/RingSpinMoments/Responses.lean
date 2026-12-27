module

public import TruthMines.Results.RingSpinMoments.RadialChange
import Mathlib.Tactic.LinearCombination

/-! Rationality is measured in the original common ring coordinate, even after pulling back to a parameter. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


variable {S : Type*} [CommRing S] [IsDomain S] [Algebra ℂ S] {u f g : S}

/-- A quotient of two polynomials, with nonzero denominator on the arc. -/
def Ratio (u f : S) : Prop :=
  ∃ p q : ℂ[X], aeval u q ≠ 0 ∧ aeval u p = f * aeval u q

namespace Ratio

lemma polynomial (u : S) (p : ℂ[X]) : Ratio u (aeval u p) :=
  ⟨p,1,by simp,by simp⟩

lemma scalar (u : S) (c : ℂ) : Ratio u (algebraMap ℂ S c) := by
  simpa using polynomial u (C c)

lemma add (hf : Ratio u f) (hg : Ratio u g) : Ratio u (f+g) := by
  obtain ⟨p,q,hq,hp⟩ := hf
  obtain ⟨r,s,hs,hr⟩ := hg
  refine ⟨p*s+r*q,q*s,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero hq hs
  · rw [map_add,map_mul,map_mul,map_mul,hp,hr]; ring

omit [IsDomain S] in
lemma neg (hf : Ratio u f) : Ratio u (-f) := by
  obtain ⟨p,q,hq,hp⟩ := hf
  exact ⟨-p,q,hq,by rw [map_neg,hp,neg_mul]⟩

lemma sub (hf : Ratio u f) (hg : Ratio u g) : Ratio u (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma mul (hf : Ratio u f) (hg : Ratio u g) : Ratio u (f*g) := by
  obtain ⟨p,q,hq,hp⟩ := hf
  obtain ⟨r,s,hs,hr⟩ := hg
  refine ⟨p*r,q*s,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero hq hs
  · rw [map_mul,map_mul,hp,hr]; ring

lemma remove (hg : Ratio u g) (hf : Ratio u f) (hn : f ≠ 0)
    {c : S} (h : g = c*f) : Ratio u c := by
  obtain ⟨p,q,hq,hp⟩ := hf
  obtain ⟨r,s,hs,hr⟩ := hg
  refine ⟨r*q,p*s,?_,?_⟩
  · rw [map_mul,hp]; exact mul_ne_zero (mul_ne_zero hn hq) hs
  · rw [map_mul,map_mul,hp,hr,h]; ring

end Ratio

lemma RingData.not_ratio (r : RingData) (δ : Derivation ℂ S S) {w d : S} {c : ℂ}
    (hw : w ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hw' : δ w ≠ 0)
    (h₁ : w*d^2 = algebraMap ℂ S c * aeval u r.G)
    (h₂ : 4*w*aeval u r.P * δ u = d*aeval u r.G * δ w) : ¬Ratio u d := by
  rintro ⟨p,q,hq,hp⟩
  exact r.no_rational_parameterization δ hw hc hd hw' h₁ h₂
    (fun e => hq (by rw [e,map_zero])) hp

end TruthMines.Results.RingSpinMoments
