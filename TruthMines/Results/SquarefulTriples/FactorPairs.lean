module

public import TruthMines.Results.SquarefulTriples.FactorSquareful

/-!
# A symmetric region for factoring a difference of two squares

Write u = z-y and v = z+y. The diagonal is included for now.
Exactly one of the half-factors is even when both factors are even.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

def Factors (t : ℝ) (u v : ℕ) :=
  0 < u ∧ 0 < v ∧ Squareful (u*v) ∧ ∃ z : ℕ, u+v = 2*z ∧ (z:ℝ) ≤ t ∧ u.Coprime z

def twice (p : ℕ × ℕ) := (2*p.1,2*p.2)

def doubles (t : ℝ) := (primitivePairs true t).image twice

def factorPairs (t : ℝ) :=
  primitivePairs false (2*t) ∪ doubles t ∪ (doubles t).image Prod.swap

variable {u v m n : ℕ} {t : ℝ}

lemma flip_factors : Factors t u v ↔ Factors t v u := by
  constructor
  · rintro ⟨hu,hv,hs,z,he,ht,hc⟩
    exact ⟨hv,hu,mul_comm u v ▸ hs,z,(add_comm _ _).trans he,ht,(flip_coprime he).mp hc⟩
  · rintro ⟨hv,hu,hs,z,he,ht,hc⟩
    exact ⟨hu,hv,mul_comm v u ▸ hs,z,(add_comm _ _).trans he,ht,(flip_coprime he).mp hc⟩

lemma odd_factors : (u,v) ∈ primitivePairs false (2*t) ↔ Factors t u v ∧ ¬2 ∣ u := by
  rw [mem_primitivePairs]
  simp only [odd_iff,one_dvd,true_and]
  constructor
  · rintro ⟨⟨hu,hv,⟨hs,ho⟩,⟨hs',ho'⟩,ht⟩,hc⟩
    have he : u+v = 2*((u+v)/2) := by omega
    refine ⟨⟨hu,hv,(split_squareful hc).mpr ⟨hs,hs'⟩,(u+v)/2,he,?_,(odd_coprime he ho).mpr hc⟩,ho⟩
    have hr : (u:ℝ)+v = 2*↑((u+v)/2) := by exact_mod_cast he
    linarith
  · rintro ⟨⟨hu,hv,hs,z,he,ht,hc⟩,ho⟩
    have hd := (odd_coprime he ho).mp hc
    obtain ⟨hm,hn⟩ := (split_squareful hd).mp hs
    have hr : (u:ℝ)+v = 2*z := by exact_mod_cast he
    exact ⟨⟨hu,hv,⟨hm,ho⟩,⟨hn,by omega⟩,by linarith⟩,hd⟩

lemma half_factors : (m,n) ∈ primitivePairs true t ↔ Factors t (2*m) (2*n) ∧ 2 ∣ m := by
  rw [mem_primitivePairs]
  constructor
  · rintro ⟨⟨hm,hn,hs,hs',ht⟩,hc⟩
    have hd := side_even hs
    obtain ⟨⟨_,hk⟩,ho⟩ := odd_iff.mp hs'
    have h := (both_even_squareful hd ho hc).mpr ⟨(even_iff.mp hs).2,hk⟩
    change 0 < m at hm
    change 0 < n at hn
    change ¬2 ∣ n at ho
    change 2 ∣ m at hd
    exact ⟨⟨by omega,by omega,h,m+n,by omega,by simpa using ht,
      (even_coprime rfl).mpr ⟨by omega,hc⟩⟩,hd⟩
  · rintro ⟨⟨hm,hn,hs,z,he,ht,hc⟩,hd⟩
    obtain ⟨ha,hb⟩ := (even_coprime (show m+n = z by omega)).mp hc
    have ho : ¬2 ∣ n := by omega
    obtain ⟨hp,hq⟩ := (both_even_squareful hd ho hb).mp hs
    simp only [even_iff,odd_iff,one_dvd,true_and]
    have hr : (m:ℝ)+n = z := by exact_mod_cast (show m+n = z by omega)
    exact ⟨⟨by omega,by omega,hp,⟨hq,ho⟩,hr.trans_le ht⟩,hb⟩

end SquarefulTriples.Hyperbola
