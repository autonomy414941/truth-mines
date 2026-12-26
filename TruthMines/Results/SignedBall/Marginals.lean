module

public import TruthMines.Results.SignedBall.Slices
import Mathlib.Tactic.Linarith

/-!
# Support and marginal equations of a fractional table

Every positive column has a missing bottom trace and its top row lies
in a full cube in the bottom directions. At adjacent masks in the gap,
the two distributions of the changed bit are complementary.
-/

@[expose] public section

namespace TruthMines.Results.SignedBall

open Finset AmpleObstruction

variable {X : Type} [DecidableEq X] [Fintype X] {A D : Family X}
  {c : Pair X → ℝ} {s t : Row X}

noncomputable def bit (c : Pair X → ℝ) (s : Row X) (i : X) (b : Bool) : ℝ :=
  ∑ p with p.1 = supp s, if mask p.2 i = b then c p else 0

theorem Cover.missing (h : Cover (family A) (family D) c)
    {p : Pair X} (hp : 0 < c p) (he : p.1 = supp s) : Miss D s (mask p.2) := by
  intro y hy hd
  have hm : p.1 ∩ p.2 ∈ traces (family D) p.1 := by
    refine mem_image.mpr ⟨supp y, mem_family.mpr (by simpa using hd), ?_⟩
    refine inter_iff.mpr fun i hi => ?_
    have e := hy i ((mem_supp s i).mp (he ▸ hi))
    simpa using (Bool.eq_iff_iff.mp e.symm)
  have heq := h.exact_mass p.1 (p.1 ∩ p.2)
  have hl := hp.trans_le (single_le_sum (f := c) (fun k _ => h.nonneg k)
    (show p ∈ univ.filter (fun q : Pair X => q.1 ⊆ p.1 ∧ p.1 ∩ q.2 = p.1 ∩ p.2) from
      mem_filter.mpr ⟨mem_univ _, Subset.rfl, rfl⟩))
  rw [heq] at hl
  simp only [hit, hm, ↓reduceIte] at hl
  split at hl <;> linarith

theorem Cover.cube (h : Cover (family A) (family D) c) (ha : Ample A) (hd : Ample D)
    {p : Pair X} (hp : 0 < c p) (he : p.1 = supp s) : Cube A s (mask p.2) := by
  let u := p.1
  have hl := hp.trans_le (single_le_sum (f := c) (fun k _ => h.nonneg k)
    (show p ∈ univ.filter (fun q : Pair X => uᶜ ∩ q.2 = uᶜ ∩ p.2 ∧ u ∩ q.1 = u) from
      mem_filter.mpr ⟨mem_univ _, rfl, inter_self _⟩))
  rw [h.slice (ha.card A) (hd.card D)] at hl
  have hs : (face (family A) u p.2).Shatters u := by
    by_contra hn
    simp only [count, mem_shatterer, hn, ↓reduceIte] at hl
    split at hl <;> linarith
  intro y hy
  obtain ⟨z, hz, hez⟩ := hs (show u ∩ supp y ⊆ u from inter_subset_left)
  obtain ⟨hza, hzx⟩ := mem_face.mp hz
  have eq : mask z = y := by
    funext i
    by_cases hi : i ∈ u
    · exact Bool.eq_iff_iff.mpr (by simpa using inter_iff.mp hez i hi)
    · rw [← hy i (by simpa [u, he] using hi)]
      exact Bool.eq_iff_iff.mpr (by simpa using hzx i hi)
  rw [← eq]
  exact mem_family.mp hza

theorem Cover.one (h : Cover (family A) (family D) c) (ha : Ample A) (hd : Ample D)
    (hs : Gap A D s) : (∑ p with p.1 = supp s, c p) = 1 := by
  rw [h.total (ha.card A) (hd.card D)]
  simp only [count, sh_supp, hs.1, hs.2, ↓reduceIte, sub_zero]

theorem Cover.bits (h : Cover (family A) (family D) c) (ha : Ample A) (hd : Ample D)
    (hs : Gap A D s) (i : X) (b : Bool) :
    bit c s i b + bit c s i (!b) = 1 := by
  unfold bit
  rw [← sum_add_distrib, ← h.one ha hd hs]
  apply sum_congr rfl
  intro p _
  cases b <;> cases mask p.2 i <;> simp

private theorem fixed_bit {s : Finset X} {i : X} (hi : i ∉ s) (z : Finset X)
    {C : Finset (Finset X)} (hc : C.Shatters (insert i s)) :
    (face C {i}ᶜ z).Shatters s := by
  intro v hv
  obtain ⟨x, hx, he⟩ := hc (show v ∪ ({i} ∩ z) ⊆ insert i s from
    union_subset (hv.trans (subset_insert ..)) (inter_subset_left.trans
      (singleton_subset_iff.mpr (mem_insert_self ..))))
  have hn : i ∉ v := fun h => hi (hv h)
  refine ⟨x, mem_face.mpr ⟨hx, ?_⟩, ?_⟩
  · intro j hj
    have hj' : j = i := by simpa using hj
    subst j
    simpa [hn] using Finset.ext_iff.mp he i
  ext j
  have h := Finset.ext_iff.mp he j
  by_cases hj : j = i
  · simp [hj, hi, hn]
  simpa [hj] using h

private theorem edge_sum (h : Cover (family A) (family D) c) (ha : Ample A) (hd : Ample D)
    (hs : Gap A D s) (ht : Gap A D t) {i : X} (hi : i ∉ supp s)
    (he : supp t = insert i (supp s)) (b : Bool) :
    bit c s i b + bit c t i b = 1 := by
  let z : Finset X := if b then {i} else ∅
  have ha' : supp s ∈ (face (family A) {i}ᶜ z).shatterer := by
    apply mem_shatterer.mpr
    apply fixed_bit hi
    rw [← he]
    exact mem_shatterer.mp (sh_supp.mpr ht.1)
  have hd' : supp s ∉ (face (family D) {i}ᶜ z).shatterer :=
    fun hu => hs.2 (sh_supp.mp (shatterer_mono (filter_subset _ _) hu))
  have mass := h.slice (ha.card A) (hd.card D) {i}ᶜ z (supp s)
  simp only [count, ha', hd', ↓reduceIte, sub_zero, compl_compl] at mass
  have test (u : Finset X) : {i} ∩ u = {i} ∩ z ↔ mask u i = b := by
    cases b <;> by_cases hu : i ∈ u <;>
      simp [hu, mask, z, singleton_inter_of_mem, singleton_inter_of_notMem]
  have proj (v : Finset X) : {i}ᶜ ∩ v = supp s ↔ v = supp s ∨ v = supp t := by
    have eq : {i}ᶜ ∩ v = v.erase i := by ext j; simp
    rw [eq, he]
    constructor
    · intro hv
      by_cases hm : i ∈ v
      · exact .inr (by rw [← hv, insert_erase hm])
      exact .inl (by rwa [erase_eq_of_notMem hm] at hv)
    rintro (rfl | rfl)
    · exact erase_eq_of_notMem hi
    exact erase_insert hi
  have ne : supp s ≠ supp t := fun e => hi (e.symm ▸ (he.symm ▸ mem_insert_self ..))
  unfold bit
  rw [← mass, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [test, proj]
  by_cases h₁ : p.1 = supp s
  · simp [h₁, ne]
  by_cases h₂ : p.1 = supp t
  · simp [h₂, ne.symm]
  simp [h₁, h₂]

theorem Cover.cross (h : Cover (family A) (family D) c) (ha : Ample A) (hd : Ample D)
    (hs : Gap A D s) (ht : Gap A D t) {i : X} (hi : s i ≠ t i)
    (he : ∀ j, j ≠ i → s j = t j) (b : Bool) :
    bit c s i b = bit c t i (!b) := by
  have same (j) (hj : j ≠ i) : j ∈ supp s ↔ j ∈ supp t := by simp [he j hj]
  have sum : bit c s i b + bit c t i b = 1 := by
    cases hsi : s i <;> cases hti : t i
    · exact (hi (hsi.trans hti.symm)).elim
    · apply edge_sum h ha hd hs ht (by simp [hsi])
      ext j
      by_cases hj : j = i
      · simp [hj, hti]
      simp [hj, same j hj]
    · rw [add_comm]
      apply edge_sum h ha hd ht hs (by simp [hti])
      ext j
      by_cases hj : j = i
      · simp [hj, hsi]
      simp [hj, same j hj]
    · exact (hi (hsi.trans hti.symm)).elim
  exact add_right_cancel (sum.trans (by rw [add_comm, h.bits ha hd ht]))


theorem Cover.implies (h : Cover (family A) (family D) c) (ha : Ample A) (hd : Ample D)
    {i j : X} {b d : Bool}
    (imp : ∀ x, Cube A s x → Miss D s x → x i = b → x j = d) :
    bit c s i b ≤ bit c s j d := by
  unfold bit
  apply sum_le_sum
  intro p hp
  have hn := h.nonneg p
  by_cases hz : c p = 0
  · simp [hz]
  have pos := hn.lt_of_ne (Ne.symm hz)
  have he := (mem_filter.mp hp).2
  have hi := imp _ (h.cube ha hd pos he) (h.missing pos he)
  split_ifs <;> first | exact le_rfl | exact hn | exact absurd (hi ‹_›) ‹_›

theorem Cover.capacity (h : Cover (family A) (family D) c) (ha : Ample A) (hd : Ample D)
    (hs : Gap A D s) (k : Fin 3 → X)
    (unique : ∀ x, Cube A s x → ∀ i j, x (k i) = false → x (k j) = false → i = j) :
    bit c s (k 0) false + bit c s (k 1) false + bit c s (k 2) false ≤ 1 := by
  unfold bit
  rw [← sum_add_distrib, ← sum_add_distrib, ← h.one ha hd hs]
  apply sum_le_sum
  intro p hp
  have hn := h.nonneg p
  by_cases hz : c p = 0
  · simp [hz]
  have uniq := unique _ (h.cube ha hd (hn.lt_of_ne (Ne.symm hz)) (mem_filter.mp hp).2)
  by_cases h₀ : mask p.2 (k 0) = false
  · have h₁ := mt (uniq 0 1 h₀) (by decide)
    have h₂ := mt (uniq 0 2 h₀) (by decide)
    simp only [ite_eq_left h₀, ite_eq_right h₁, ite_eq_right h₂, add_zero, le_refl]
  by_cases h₁ : mask p.2 (k 1) = false
  · have h₂ := mt (uniq 1 2 h₁) (by decide)
    simp only [ite_eq_right h₀, ite_eq_left h₁, ite_eq_right h₂, zero_add, add_zero, le_refl]
  simp only [ite_eq_right h₀, ite_eq_right h₁, zero_add]
  split <;> [exact le_rfl; exact hn]

end TruthMines.Results.SignedBall
