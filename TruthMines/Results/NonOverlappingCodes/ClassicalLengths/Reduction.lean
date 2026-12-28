/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Average

/-!
# Reduction to an early departure

Use symmetry to put the second level on the left. A strict improvement
must depart by level k, and hence has a first index in [3,k] whose
single item goes on the right.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}

private lemma first_change (l : Length k n) (F : FeasibleProfile 2 n)
    (h2 : F.l 2 = 1) (hx : ¬ ∀ i, 1 ≤ i → i ≤ k → F.l i = 1) :
    ∃ r, 3 ≤ r ∧ r ≤ k ∧ (∀ i, 1 ≤ i → i < r → F.l i = 1) ∧
      (∀ i, 2 ≤ i → i < r → F.r i = 0) ∧ F.l r = 0 ∧ F.r r = 1 := by
  push Not at hx
  obtain ⟨hl,hr⟩ := binary_first F
  let r := Nat.find hx
  obtain ⟨h1,hk,hn⟩ : 1 ≤ r ∧ r ≤ k ∧ F.l r ≠ 1 := Nat.find_spec hx
  have h3 : 3 ≤ r := by
    have : r ≠ 1 := fun e => hn (e.symm ▸ hl)
    have : r ≠ 2 := fun e => hn (e.symm ▸ h2)
    omega
  have ha (i : ℕ) (hi : 1 ≤ i) (hir : i < r) : F.l i = 1 := by
    by_contra ht
    exact Nat.find_min hx hir ⟨hi,by omega,ht⟩
  have hs (i : ℕ) (hi : 2 ≤ i) (hir : i ≤ r) : F.l i + F.r i = 1 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rw [F.level_step i hi (by have := l.room; omega),sum_eq_single (i-1)]
      · rw [ha (i-1) (by omega) (by omega), show i-(i-1)=1 by omega,hr,mul_one]
      · intro j hj hne
        have := mem_Icc.mp hj
        have hu := ih (i-j) (by omega) (by omega) (by omega)
        rw [ha (i-j) (by omega) (by omega)] at hu
        rw [show F.r (i-j) = 0 by omega,mul_zero]
      · simp; omega
  have := hs r (by omega) le_rfl
  refine ⟨r,h3,hk,ha,?_,by omega,by omega⟩
  intro i hi hir
  have := hs i hi hir.le
  rw [ha i (by omega) hir] at this
  omega

private lemma improve (p : Root k n d t) (F : FeasibleProfile 2 n)
    (h2 : F.l 2 = 1) (hx : comp k (n-k-1) < F.size) :
    ∃ r A B W e u, Departure k n r A B W e u ∧ e*goal k e < total n A B W := by
  have hn := p.length.room
  obtain ⟨r,hr,hk,ha,hb,hxA,hxB⟩ :=
    first_change p.length F h2 (fun h => hx.not_ge (p.extension F h))
  obtain ⟨u,hu,f,he⟩ := scale_at_cut F (by decide) (h := n/2) (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at f
  have w := scaled_weights F.l F.r hu (n/2)
  have hc := p.length.coarse f he w
  have hf : (F.size:ℝ)*u^n ≤ total n (scaled F.l u) (scaled F.r u)
      (scaled (halfHorizonWeight F.l F.r) u) := by
    rw [total, ← dp_identity]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le (α := ℝ)).mpr (profile_size_le_halfHorizonDP (by omega) F)) (pow_nonneg hu _)
  obtain ⟨s,hlo,hhi,hg⟩ := p.localize (by ring) f.positive hx (hf.trans hc)
  refine ⟨r,_,_,_,_,_,⟨s,p.length,hlo,hhi,f,he,w,hr,hk,?_,?_,?_,?_,?_⟩,hg.trans_le hf⟩
  · intro i hi hri; simp [scaled,ha i hi hri]
  · simp [scaled,(binary_first F).2]
  · intro i hi hri; simp [scaled,hb i hi hri]
  · simp [scaled,hxA]
  · simp [scaled,hxB]

theorem Length.reduce (l : Length k n)
    (h : ∀ {r A B W d t}, Departure k n r A B W d t → total n A B W ≤ d*goal k d) :
    maxNonOverlappingCard 2 n ≤ comp k (n-k-1) := by
  have := l.room
  obtain ⟨d,t,p⟩ := l.get_root
  have aux (F : FeasibleProfile 2 n) (h2 : F.l 2 = 1) : F.size ≤ comp k (n-k-1) := by
    by_contra! hbetter
    obtain ⟨r,A,B,W,e,u,g,ht⟩ := improve p F h2 hbetter
    exact ht.not_ge (h g)
  apply maxNonOverlappingCard_le_of_profile_bound (by decide) (by omega)
  intro F _
  have hs := F.level_step 2 le_rfl (by omega)
  simp [(binary_first F).1,(binary_first F).2] at hs
  by_cases h2 : F.l 2 = 1
  · exact aux F h2
  rw [← F.size_symm]
  exact aux F.symm (show F.r 2 = 1 by omega)

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
