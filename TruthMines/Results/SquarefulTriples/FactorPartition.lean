module

public import TruthMines.Results.SquarefulTriples.FactorPairs

/-!
# Partition into odd and two even regions
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {u v : ℕ} {t : ℝ} {a : ℕ × ℕ}

lemma mem_doubles : a ∈ doubles t ↔ Factors t a.1 a.2 ∧ 4 ∣ a.1 := by
  rcases a with ⟨u,v⟩
  rw [doubles,mem_image]
  constructor
  · rintro ⟨⟨m,n⟩,hp,he⟩
    rw [← he]
    obtain ⟨hf,hd⟩ := half_factors.mp hp
    exact ⟨hf,show 4 ∣ 2*m by omega⟩
  · rintro ⟨hf,hd⟩
    change Factors t u v at hf
    change 4 ∣ u at hd
    have hf' := hf
    obtain ⟨_,_,_,z,he,_⟩ := hf
    obtain ⟨m,rfl⟩ : 2 ∣ u := by omega
    obtain ⟨n,rfl⟩ : 2 ∣ v := by omega
    refine ⟨(m,n),half_factors.mpr ⟨?_,by omega⟩,rfl⟩
    assumption

lemma mem_double_swap : a ∈ (doubles t).image Prod.swap ↔ Factors t a.1 a.2 ∧ 4 ∣ a.2 := by
  rw [mem_image]
  constructor
  · rintro ⟨⟨m,n⟩,hp,rfl⟩
    exact ⟨flip_factors.mp (mem_doubles.mp hp).1,(mem_doubles.mp hp).2⟩
  · rintro ⟨hf,hd⟩
    exact ⟨a.swap,mem_doubles.mpr ⟨flip_factors.mp hf,hd⟩,Prod.swap_swap _⟩

lemma even_restriction (h : Factors t u v) (hd : 2 ∣ u) : (4 ∣ u ↔ ¬4 ∣ v) := by
  obtain ⟨_,_,_,z,he,_,hc⟩ := h
  have hn := Nat.prime_two.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd hc)
  omega

lemma mem_factorPairs : a ∈ factorPairs t ↔ Factors t a.1 a.2 := by
  rcases a with ⟨u,v⟩
  rw [factorPairs,mem_union,mem_union,odd_factors,mem_doubles,mem_double_swap]
  simp only
  constructor
  · tauto
  intro h
  by_cases hd : 2 ∣ u
  · have := even_restriction h hd
    tauto
  exact .inl (.inl ⟨h,hd⟩)

lemma twice_injective : Function.Injective twice := by
  rintro ⟨m,n⟩ ⟨x,y⟩ h
  simp only [twice,Prod.mk.injEq] at h
  exact Prod.ext (show m = x by omega) (show n = y by omega)

lemma factorPartition (t : ℝ) :
    #(factorPairs t) = #(primitivePairs false (2*t)) + 2 * #(primitivePairs true t) := by
  have ha : Disjoint (primitivePairs false (2*t)) (doubles t) := by
    refine disjoint_left.mpr ?_
    rintro ⟨m,n⟩ h k
    exact (odd_factors.mp h).2 ((show 2 ∣ 4 by decide).trans (mem_doubles.mp k).2)
  have hb : Disjoint (primitivePairs false (2*t) ∪ doubles t) ((doubles t).image Prod.swap) := by
    refine disjoint_left.mpr ?_
    rintro ⟨m,n⟩ h k
    obtain ⟨hf,hd⟩ := mem_double_swap.mp k
    change 4 ∣ n at hd
    rcases mem_union.mp h with h | h
    · have h' := (odd_factors.mp h).2
      obtain ⟨_,_,_,z,he,_⟩ := hf
      change m+n = 2*z at he
      omega
    · have h' : 4 ∣ m := (mem_doubles.mp h).2
      exact (even_restriction hf ((show 2 ∣ 4 by decide).trans h')).mp h' hd
  rw [factorPairs,card_union_of_disjoint hb,card_union_of_disjoint ha,
    card_image_of_injective _ Prod.swap_injective,doubles,card_image_of_injective _ twice_injective]
  omega

end SquarefulTriples.Hyperbola
