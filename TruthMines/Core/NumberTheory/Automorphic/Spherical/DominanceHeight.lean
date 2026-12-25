/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.LocalModel

/-!
# A well-founded measure for the ordered Cartan dominance relation
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

def weightDegree (ell : AscendingWeight n) : ℤ := ∑ i, ell.val i

def cartanPrefix (ell : AscendingWeight n) (k : Fin (n+1)) : ℤ :=
  prefixSum ell.val (Nat.le_of_lt_succ k.isLt)

def dominanceDeficit (ell : AscendingWeight n) (k : Fin (n+1)) : ℤ :=
  (k.val : ℤ) * weightDegree ell - (n : ℤ) * cartanPrefix ell k

def dominanceHeight (ell : AscendingWeight n) : ℕ :=
  (∑ k, dominanceDeficit ell k).toNat

private theorem cutoff_finset_eq {k : ℕ} (hk : k ≤ n) :
    Finset.univ.filter (fun (i : Fin n) => i.val < k) =
      (Finset.univ : Finset (Fin k)).map (Fin.castLEOrderEmb hk).toEmbedding := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
  constructor
  · intro hi
    exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  · rintro ⟨j,rfl⟩
    exact j.isLt

theorem dominanceDeficit_nonneg (ell : AscendingWeight n) (k : Fin (n+1)) :
    0 ≤ dominanceDeficit ell k := by
  let I := Finset.univ.filter (fun (i : Fin n) => i.val < k.val)
  let J := Iᶜ
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hI : I = (Finset.univ : Finset (Fin k.val)).map (Fin.castLEOrderEmb hk).toEmbedding :=
    cutoff_finset_eq hk
  have hcard : I.card = k.val := by rw [hI]; simp
  have hIpre : (∑ i ∈ I, ell.val i) = cartanPrefix ell k := by
    rw [hI,Finset.sum_map]
    rfl
  have hs : (∑ i ∈ I, ell.val i) + (∑ j ∈ J, ell.val j) = weightDegree ell :=
    Finset.sum_add_sum_compl I ell.val
  have hc : I.card + J.card = n := by
    simpa only [J,Fintype.card_fin] using Finset.card_add_card_compl I
  have hle : (J.card : ℤ) * (∑ i ∈ I, ell.val i) ≤
      (I.card : ℤ) * (∑ j ∈ J, ell.val j) := by
    calc
      _ = ∑ j ∈ J, ∑ i ∈ I, ell.val i := by simp [Finset.sum_const]
      _ ≤ ∑ j ∈ J, ∑ i ∈ I, ell.val j := by
        refine Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun i hi => ?_))
        have hi' : i.val < k.val := (Finset.mem_filter.mp hi).2
        have hj' : k.val ≤ j.val := Nat.le_of_not_gt (fun e =>
          (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
        exact ell.property (hi'.le.trans hj')
      _ = _ := by simp [Finset.sum_const,Finset.mul_sum]
  unfold dominanceDeficit
  have hcZ : (n : ℤ) = (I.card : ℤ) + (J.card : ℤ) := by exact_mod_cast hc.symm
  rw [← hcard,← hs,← hIpre,hcZ]
  have he : (I.card : ℤ) * ((∑ i ∈ I, ell.val i) + (∑ j ∈ J, ell.val j)) -
       ((I.card : ℤ)+(J.card : ℤ))*(∑ i ∈ I, ell.val i) =
       (I.card : ℤ)*(∑ j ∈ J, ell.val j) - (J.card : ℤ)*(∑ i ∈ I, ell.val i) := by ring
  rw [he]
  exact sub_nonneg.mpr hle

/-- Larger ascending prefixes at the same total degree make a distinct label
strictly smaller for the (nonnegative) induction height. -/
theorem dominanceHeight_lt (ell nu : AscendingWeight n)
    (hD : weightDegree nu = weightDegree ell)
    (hP : ∀ k, cartanPrefix ell k ≤ cartanPrefix nu k) (hne : nu ≠ ell) :
    dominanceHeight nu < dominanceHeight ell := by
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    subst n
    exact hne (Subtype.ext (funext fun i => Fin.elim0 i))
  have hPair : ∃ k, cartanPrefix ell k < cartanPrefix nu k := by
    by_contra hall
    push Not at hall
    apply hne
    apply Subtype.ext
    apply eq_of_all_prefixSums_eq
    intro k hk
    let i : Fin (n+1) := ⟨k,Nat.lt_succ_of_le hk⟩
    exact le_antisymm (hall i) (hP i)
  obtain ⟨k,hk⟩ := hPair
  have hcast : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hle (l : Fin (n+1)) : dominanceDeficit nu l ≤ dominanceDeficit ell l := by
    unfold dominanceDeficit
    rw [hD]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hP l) hcast.le) _
  have hlt : dominanceDeficit nu k < dominanceDeficit ell k := by
    unfold dominanceDeficit
    rw [hD]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left hk hcast) _
  have hsum : (∑ l, dominanceDeficit nu l) < ∑ l, dominanceDeficit ell l :=
    Finset.sum_lt_sum (fun l _ => hle l) ⟨k,Finset.mem_univ k,hlt⟩
  have hnu : (0:ℤ) ≤ ∑ l, dominanceDeficit nu l :=
    Finset.sum_nonneg (fun l _ => dominanceDeficit_nonneg nu l)
  have hell : (0:ℤ) ≤ ∑ l, dominanceDeficit ell l := hnu.trans hsum.le
  unfold dominanceHeight
  omega

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
