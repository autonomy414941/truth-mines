module

public import TruthMines.Results.SparseFractions.Grid
public import TruthMines.Results.ContinuedFractions.LowComplexity

/-!
# Counting factors of sparse continued fractions

After an initial segment of length linear in the desired word length,
every word is specified by one location and one digit.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.ContinuedFractions
open Filter Finset
open scoped Classical Topology

open TruthMines.Core.Combinatorics.Words

variable {u : ℕ → ℕ} {a : ℤ} {d : ℕ → ℤ}

private theorem isolated (hu : StrictMono u) {C : ℕ}
    (hg : ∀ᶠ n in atTop, u n + 1 ≤ C * (u (n+1) - u n)) (hd : Sparse u a d) :
    ∃ B, ∀ n i : ℕ, B*n ≤ i → ∀ r s : Fin n,
      d (i+r) ≠ a → d (i+s) ≠ a → r = s := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hg
  refine ⟨u N + C, fun n i hi r s hr hs => ?_⟩
  have hn := r.isLt
  have hx := s.isLt
  rw [add_mul] at hi
  have hv := Nat.le_mul_of_pos_right (u N) (show 0 < n by omega)
  obtain ⟨k,hk⟩ : i + r.val ∈ Set.range u := Classical.byContradiction fun h => hr (hd.outside _ h)
  obtain ⟨l,hl⟩ : i + s.val ∈ Set.range u := Classical.byContradiction fun h => hs (hd.outside _ h)
  have he (m t : ℕ) (hm : i ≤ u m) (ht : u t < i+n) : t ≤ m := by
    by_contra! h
    have hg := hu.monotone (show m+1 ≤ t from h)
    have h₀ := hN m (hu.le_iff_le.mp (by omega))
    have hlt : u (m+1) - u m ≤ n := by omega
    have := Nat.mul_le_mul_left C hlt
    omega
  have hkl := le_antisymm (he l k (by omega) (by omega)) (he k l (by omega) (by omega))
  subst l
  exact Fin.ext (by omega)

theorem complexity_of_spacing (hu : StrictMono u) {C : ℕ}
    (hg : ∀ᶠ n in atTop, u n + 1 ≤ C * (u (n+1) - u n)) (hd : Sparse u a d) : LinearComplexity d := by
  obtain ⟨_,hb⟩ := hd.bounded
  obtain ⟨B,hB⟩ := isolated hu hg hd
  refine ⟨hb.finite,B+(Set.range d).ncard,?_⟩
  intro n hn
  let f (z : Fin n × ℤ) (s : Fin n) := if s = z.1 then z.2 else a
  let S := (Set.univ : Set (Fin n)) ×ˢ Set.range d
  have hf : S.Finite := Set.finite_univ.prod hb.finite
  have hs : Set.range (block d n) ⊆
      block d n '' Set.Iio (B*n) ∪ f '' S := by
    rintro _ ⟨i,rfl⟩
    by_cases h : i < B*n
    · exact Or.inl ⟨i,h,rfl⟩
    right
    obtain ⟨r,hr⟩ : ∃ r : Fin n, ∀ s : Fin n, d (i+s) ≠ a → s = r := by
      by_cases hw : ∃ r : Fin n, d (i+r) ≠ a
      · obtain ⟨r,hr⟩ := hw
        exact ⟨r,fun s hs => hB n i (le_of_not_gt h) s r hs hr⟩
      · exact ⟨⟨0,hn⟩,fun s hs => (hw ⟨s,hs⟩).elim⟩
    refine ⟨(r,d (i+r)),⟨Set.mem_univ _,Set.mem_range_self _⟩,?_⟩
    funext s
    simp only [f,block]
    split
    · subst s; rfl
    · rename_i hne
      symm
      by_contra h
      exact hne (hr s h)
  have hI := Set.finite_Iio (B*n)
  refine (Set.ncard_le_ncard hs ((hI.image _).union (hf.image _))).trans
    ((Set.ncard_union_le _ _).trans ((Nat.add_le_add (Set.ncard_image_le hI)
      (Set.ncard_image_le hf)).trans ?_))
  simp [S, Set.ncard_prod, add_mul, mul_comm n]
  rw [← Finset.coe_range,Set.ncard_coe_finset,card_range]

theorem sparse_complexity (hu : Grid u) (hd : Sparse u a d) : LinearComplexity d := by
  apply complexity_of_spacing hu.strict (C := 1) _ hd
  filter_upwards [hu.grows 2] with n hn
  omega

end TruthMines.SparseFractions
