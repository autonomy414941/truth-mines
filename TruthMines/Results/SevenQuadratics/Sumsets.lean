module

public import TruthMines.Results.SevenQuadratics.TripleLower

/-!
# Sumset estimates for the projected data

All losses here are powers of the size and doubling parameters.
-/

@[expose] public section

open Finset
open scoped Classical Pointwise NNRat
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {q K : ℕ}

section

variable {G : Type} [AddCommGroup G] [DecidableEq G] {A B : Finset G}

lemma pluennecke_add (ha : A.Nonempty) (h : #(A+B) ≤ K * #A) (m n : ℕ) :
    #(m • B - n • B) ≤ K ^ (m+n) * #A := by
  apply (Nat.cast_le (α := ℚ≥0)).mp
  rw [Nat.cast_mul, Nat.cast_pow]
  refine (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add ha B m n).trans ?_
  have hpos : (0 : ℚ≥0) < #A := by exact_mod_cast card_pos.mpr ha
  have hh : (#(A+B) : ℚ≥0) / #A ≤ K := (div_le_iff₀ hpos).mpr (by exact_mod_cast h)
  gcongr

lemma pluennecke_sub (ha : A.Nonempty) (h : #(A-B) ≤ K * #A) (m n : ℕ) :
    #(m • B - n • B) ≤ K ^ (m+n) * #A := by
  apply (Nat.cast_le (α := ℚ≥0)).mp
  rw [Nat.cast_mul, Nat.cast_pow]
  refine (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub ha B m n).trans ?_
  have hpos : (0 : ℚ≥0) < #A := by exact_mod_cast card_pos.mpr ha
  have hh : (#(A-B) : ℚ≥0) / #A ≤ K := (div_le_iff₀ hpos).mpr (by exact_mod_cast h)
  gcongr

lemma zsmul_mem_diff {a : G} (ha : a ∈ A) (hz : 0 ∈ A) {m : ℤ} {n : ℕ}
    (hm : m.natAbs ≤ n) : m • a ∈ n • A - n • A := by
  have hv : m.natAbs • a ∈ n • A :=
    nsmul_subset_nsmul_right hz hm (nsmul_mem_nsmul ha)
  have he : (m.natAbs : ℤ) • a ∈ n • A := by rw [natCast_zsmul]; exact hv
  rcases le_total 0 m with hp|hp
  · rw [Int.natAbs_of_nonneg hp] at he
    simpa using sub_mem_sub he (zero_mem_nsmul (n := n) hz)
  · rw [Int.ofNat_natAbs_of_nonpos hp] at he
    simpa using sub_mem_sub (zero_mem_nsmul (n := n) hz) he

lemma add_diffs {x y : G} {m n : ℕ} (hx : x ∈ m • A - m • A)
    (hy : y ∈ n • A - n • A) : x + y ∈ (m+n) • A - (m+n) • A := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_sub.mp hy
  rw [sub_add_sub_comm, add_nsmul]
  exact sub_mem_sub (add_mem_add ha hc) (add_mem_add hb hd)

lemma three_sum (A : Finset G) : (3:ℕ) • A = A + A + A := by
  rw [show (3:ℕ) = 2+1 by decide,add_smul, one_smul,two_smul]

end

section

variable [NeZero q] {S : Finset (Plane (ZMod q))}

structure SparseGraph (q K : ℕ) (S : Finset (Plane (ZMod q))) : Prop where
  thin : Thin S K
  large : q ≤ K * #S
  diff : #(S-S) ≤ K * q

lemma SparseGraph.nonempty (hs : SparseGraph q K S) : S.Nonempty := by
  have := hs.large
  have hq := NeZero.pos q
  exact card_pos.mp (Nat.pos_of_mul_pos_left (hq.trans_le this))

lemma SparseGraph.sumset (hs : SparseGraph q K S) (m n : ℕ) :
    #(m • S - n • S) ≤ K ^ (2*(m+n)+1) * q := by
  have hb : #(S - S) ≤ K ^ 2 * #S := hs.diff.trans <| by
    rw [sq, mul_assoc]
    exact Nat.mul_le_mul_left _ hs.large
  calc
    _ ≤ (K ^ 2) ^ (m+n) * #S := pluennecke_sub hs.nonempty hb m n
    _ ≤ (K ^ 2) ^ (m+n) * (K * q) := Nat.mul_le_mul_left _ hs.thin.card_le
    _ = _ := by rw [← pow_mul, pow_succ, mul_assoc]

lemma SparseGraph.three (hs : SparseGraph q K S) :
    #(S+S+S) ≤ K ^ 7 * q := by
  simpa only [three_sum, zero_smul, sub_zero] using hs.sumset 3 0

lemma SparseGraph.bridge (hs : SparseGraph q K S) :
    #(S+S+S-S) ≤ K ^ 9 * q := by
  simpa only [three_sum, one_smul] using hs.sumset 3 1

/-- Translate a difference fiber by a whole copy of the original set.
Each output has at most `K` representations, by thinness at the forced shift. -/
lemma SparseGraph.thin_diff (hs : SparseGraph q K S) : Thin (S-S) (K ^ 9) := by
  intro u
  let F := (S-S).filter fun z ↦ z.1 = u
  have hc : #(F ×ˢ S) ≤ K * #(S+S-S) := by
    apply count (s := F ×ˢ S) (fun p ↦ p.1 + p.2)
    · intro p hp
      obtain ⟨hf,hs'⟩ := mem_product.mp hp
      obtain ⟨a,ha,b,hb,hab⟩ := mem_sub.mp (mem_filter.mp hf).1
      rw [← hab, sub_add_eq_add_sub]
      exact sub_mem_sub (add_mem_add ha hs') hb
    intro w _ t ht he
    refine le_trans ?_ (hs.thin (w.1 - u))
    apply count_inj Prod.snd
    · intro p hp
      obtain ⟨hf,hs'⟩ := mem_product.mp (ht hp)
      refine mem_filter.mpr ⟨hs', ?_⟩
      rw [← he p hp, Prod.fst_add, (mem_filter.mp hf).2, add_sub_cancel_left]
    intro p hp z hz hh
    have h := (he p hp).trans (he z hz).symm
    rw [hh] at h
    exact Prod.ext (add_right_cancel h) hh
  have htt : #(S+S-S) ≤ K ^ 7 * q := by
    simpa only [two_smul, one_smul] using hs.sumset 2 1
  apply Nat.le_of_mul_le_mul_right _ (NeZero.pos q)
  rw [card_product] at hc
  change #F * q ≤ _
  calc
    _ ≤ #F * (K * #S) := Nat.mul_le_mul_left _ hs.large
    _ = K * (#F * #S) := by ring
    _ ≤ K * (K * (K ^ 7 * q)) :=
      Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_left _ htt))
    _ = _ := by ring

end

end TruthMines.Results.SevenQuadratics
