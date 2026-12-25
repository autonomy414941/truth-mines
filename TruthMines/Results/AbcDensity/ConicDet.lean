module

public import TruthMines.Results.AbcDensity.Axis

/-!
# Determinant divisibility in one residue class
-/

@[expose] public section

open Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory.ABC.Effective

namespace TruthMines.Results.AbcDensity

variable {i j k t p d : RawTriple} {s : ℤ}

def minor (i j : RawTriple) :=
  cross (root i.2.1) (root i.2.2) (root j.2.1) (root j.2.2)

def determinant (i j k : RawTriple) : ℤ :=
  (root i.1:ℤ)*minor j k + (root j.1:ℤ)*minor k i + (root k.1:ℤ)*minor i j

def record (t p i : RawTriple) : RawTriple :=
  (label t i p, label (turn t) (turn i) (turn p),
    label (turn (turn t)) (turn (turn i)) (turn (turn p)))

def classes (t : RawTriple) : Finset RawTriple :=
  t.1.divisors ×ˢ t.2.1.divisors ×ˢ t.2.2.divisors

lemma record_mem (hp : 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2) (p i : RawTriple) :
    record t p i ∈ classes t := by
  simp only [record,label,classes,turn,mem_product,Nat.mem_divisors]
  exact ⟨⟨mark_dvd ..,hp.1.ne'⟩,⟨mark_dvd ..,hp.2.1.ne'⟩,⟨mark_dvd ..,hp.2.2.ne'⟩⟩

lemma determinant_turn (i j k : RawTriple) :
    determinant (turn i) (turn j) (turn k) = determinant i j k := by
  simp only [determinant,turn,minor,cross]
  ring

lemma axis_dvd (hp : Axis s p) (hi : Axis s i) (hj : Axis s j) (hk : Axis s k)
    (hp' : coeffs p = t) (hi' : coeffs i = t) (hj' : coeffs j = t) (hk' : coeffs k = t)
    {e : ℕ} (h₁ : label t i p = e) (h₂ : label t j p = e) (h₃ : label t k p = e) :
    (t.1:ℤ) ∣ determinant i j k :=
  dvd_add (dvd_add (dvd_mul_of_dvd_right
      (hj.compatible hk hp hj' hk' hp' (h₂.trans h₃.symm)) _)
    (dvd_mul_of_dvd_right (hk.compatible hi hp hk' hi' hp' (h₃.trans h₁.symm)) _))
    (dvd_mul_of_dvd_right (hi.compatible hj hp hi' hj' hp' (h₁.trans h₂.symm)) _)

lemma determinant_dvd (hp : Admissible p) (hi : Admissible i) (hj : Admissible j)
    (hk : Admissible k) (hp' : coeffs p = t) (hi' : coeffs i = t)
    (hj' : coeffs j = t) (hk' : coeffs k = t)
    (h₁ : record t p i = d) (h₂ : record t p j = d) (h₃ : record t p k = d) :
    volume t ∣ (determinant i j k).natAbs := by
  obtain ⟨hp₁,hp₂,hp₃⟩ := axes hp
  obtain ⟨hi₁,hi₂,hi₃⟩ := axes hi
  obtain ⟨hj₁,hj₂,hj₃⟩ := axes hj
  obtain ⟨hk₁,hk₂,hk₃⟩ := axes hk
  have ha := axis_dvd hp₁ hi₁ hj₁ hk₁ hp' hi' hj' hk' (congrArg Prod.fst h₁)
    (congrArg Prod.fst h₂) (congrArg Prod.fst h₃)
  have hb := axis_dvd hp₂ hi₂ hj₂ hk₂ (coeffs_turn hp') (coeffs_turn hi')
    (coeffs_turn hj') (coeffs_turn hk') (congrArg (fun u => u.2.1) h₁)
    (congrArg (fun u => u.2.1) h₂) (congrArg (fun u => u.2.1) h₃)
  have hc := axis_dvd hp₃ hi₃ hj₃ hk₃ (coeffs_turn (coeffs_turn hp'))
    (coeffs_turn (coeffs_turn hi')) (coeffs_turn (coeffs_turn hj')) (coeffs_turn (coeffs_turn hk'))
    (congrArg (fun u => u.2.2) h₁) (congrArg (fun u => u.2.2) h₂) (congrArg (fun u => u.2.2) h₃)
  rw [determinant_turn] at hb
  rw [determinant_turn,determinant_turn] at hc
  have hbc : t.2.1.Coprime t.2.2 := by
    rw [← hp']
    exact Nat.Coprime.of_dvd (coeff_dvd hp₂.ha) (coeff_dvd hp₂.hb) hp₂.ab
  rw [volume,mul_assoc]
  exact (hp₁.coprime hp').mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp ha)
    (hbc.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hb) (Int.natCast_dvd.mp hc))

end TruthMines.Results.AbcDensity
