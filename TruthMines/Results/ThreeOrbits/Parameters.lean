module

public import TruthMines.Results.ThreeOrbits.Conic
public import TruthMines.Results.ThreeOrbits.Fibre
public import TruthMines.Results.ThreeOrbits.Curve

/-!
# Discarding finitely many parameters

A fixed first coordinate fixes the common cubic value. This removes
only finitely many parameters, since the common value is nonconstant.
Away from the resulting set all the second coordinates are nonzero and
no two first coordinates can be related by a projective symmetry.
-/

@[expose] public section

open Polynomial Finset
open scoped Classical

noncomputable section

namespace ThreeOrbits

def excluded (F : ℤ[X]) : Set ℚ := bad F ∪ {2,-2}

def exceptional (g : ℕ) : Set ℚ :=
  {t | ∃ i : Fin 3, coord t i ∈ excluded (curve g)}

private lemma finite_level (q : ℚ) : {t : ℚ | s t / (b t)^3 = q}.Finite := by
  let P := overQ S - C q * (overQ B)^3
  have hp (t : ℚ) : P.eval t = s t - q*(b t)^3 := by
    norm_num [P,S,B,overQ,s,b]
  have hn : P ≠ 0 := by
    intro hz
    have h₀ := hp 0
    have h₁ := hp 1
    norm_num [hz,s,b] at h₀ h₁
    subst q
    norm_num at h₁
  apply (finite_setOfPred_isRoot hn).subset
  intro t ht
  change s t / (b t)^3 = q at ht
  rw [Set.mem_ofPred,IsRoot.def,hp,sub_eq_zero,(div_eq_iff (pow_ne_zero _ (b_ne t))).mp ht]

lemma exceptional_finite {g : ℕ} (hg : 2 ≤ g) : (exceptional g).Finite := by
  have hd := curve_degree hg
  have hb : (excluded (curve g)).Finite :=
    (bad_finite (curve_simple hg) (by split_ifs at hd <;> omega)).union (by simp)
  apply (hb.biUnion (fun x _ => finite_level (x^3 - 3*x + 2))).subset
  rintro t ⟨i,hi⟩
  exact Set.mem_iUnion₂.mpr ⟨_,hi,(common t i).symm⟩

lemma related_refl (F : ℤ[X]) (x : ℚ) : related F x x := by
  refine ⟨⟨1,0,0,1,by norm_num⟩,?_,by simp [Mobius.sends]⟩
  exact fun z hz => Or.inr ⟨z,hz,by simp [Mobius.sends]⟩

lemma separated {g : ℕ} {t : ℚ} (ht : t ∉ exceptional g)
    {i j : Fin 3} (h : i ≠ j) :
    coord t i ≠ coord t j ∧ ¬related (curve g) (coord t i) (coord t j) := by
  have hn : ¬related (curve g) (coord t i) (coord t j) :=
    fun hr => ht ⟨i,Or.inl ⟨_,hr,on_conic t h⟩⟩
  exact ⟨fun he => hn (he ▸ related_refl _ _),hn⟩

lemma multiplier_ne {g : ℕ} {t : ℚ} (ht : t ∉ exceptional g) (i : Fin 3) :
    multiplier g t i ≠ 0 := by
  refine div_ne_zero (fun hz => ?_) (pow_ne_zero _ (b_ne t))
  have h := edge_eval g t i
  rw [hz] at h
  have h' : (coord t i-2)*(coord t i+2) = 0 := by
    unfold ends at h
    split at h
    · norm_num [overQ] at h
      linear_combination -(coord t i+2)*h
    norm_num [overQ] at h
    linear_combination -h
  apply ht
  refine ⟨i,Or.inr ?_⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rcases mul_eq_zero.mp h' with hu|hu
  · left; linear_combination hu
  right; linear_combination hu

end ThreeOrbits
