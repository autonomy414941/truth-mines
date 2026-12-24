module

public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Data.Int.Interval
public import TruthMines.Core.Probability.StatMech.TriangularLattice.Strands

/-!
# Crossings of parallelograms in the triangular lattice

A set `ω` of sites is a configuration of site percolation: the sites in `ω` are open and the other
ones are closed.

* `crossingH_or_crossingV_compl`: a parallelogram has an open crossing from left to right or a
  closed crossing from the bottom to the top;
* `not_crossingV_compl`: it does not have both;
* `exists_mem_of_crossings`: hence two paths which cross a parallelogram in the two directions have
  a common site.

Both statements follow the strand of the interface which starts between the left side and the
bottom.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open Face

theorem mem_box {a₀ b₀ a₁ b₁ : ℤ} {x : ℤ × ℤ} : x ∈ Set.Icc (a₀, b₀) (a₁, b₁) ↔
    (a₀ ≤ x.1 ∧ b₀ ≤ x.2) ∧ x.1 ≤ a₁ ∧ x.2 ≤ b₁ := by
  simp [Prod.le_def]

/-! ## Parallelograms are discs -/

/-- The faces of the parallelogram `[a₀, a₁] × [b₀, b₁]`. -/
def boxFaces (a₀ b₀ a₁ b₁ : ℤ) : Finset Face :=
  (Finset.Ico a₀ a₁ ×ˢ Finset.Ico b₀ b₁ ×ˢ (Finset.univ : Finset Bool)).image
    fun p ↦ ⟨p.1, p.2.1, p.2.2⟩

theorem mem_boxFaces {a₀ b₀ a₁ b₁ : ℤ} {f : Face} : f ∈ boxFaces a₀ b₀ a₁ b₁ ↔
    (a₀ ≤ f.a ∧ f.a < a₁) ∧ b₀ ≤ f.b ∧ f.b < b₁ := by
  simp only [boxFaces, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ,
    and_true]
  exact ⟨by rintro ⟨p, h, rfl⟩; exact h, fun h ↦ ⟨(f.a, f.b, f.up), h, rfl⟩⟩

theorem isDisc_box {a₀ b₀ a₁ b₁ : ℤ} (ha : a₀ < a₁) (hb : b₀ < b₁) :
    IsDisc (boxFaces a₀ b₀ a₁ b₁) (Set.Icc (a₀, b₀) (a₁, b₁)) where
  vert_mem := by
    rintro ⟨a, b, _ | _⟩ hf k <;> rw [mem_boxFaces] at hf <;>
      obtain rfl | rfl | rfl := zmod_three_eq k <;> rw [mem_box] <;> simp at hf ⊢ <;> omega
  outer := by
    rintro ⟨a, b, _ | _⟩ hf k l hk hl <;> rw [mem_boxFaces] at hf hk hl <;>
      obtain rfl | rfl | rfl := zmod_three_eq k <;> obtain rfl | rfl | rfl := zmod_three_eq l <;>
      simp at hf hk hl ⊢ <;> omega
  side := by
    have h₁ : (1 + 1 : ZMod 3) = 2 := rfl
    have h₂ : (2 + 1 : ZMod 3) = 0 := rfl
    have key {x x' y y' : ℤ} (hx : (x, x') ∈ Set.Icc (a₀, b₀) (a₁, b₁))
        (hy : (y, y') ∈ Set.Icc (a₀, b₀) (a₁, b₁))
        (h : (y = x + 1 ∧ y' = x') ∨ (y = x ∧ y' = x' + 1) ∨ (y = x + 1 ∧ y' = x' + 1)) :
        ∃ f ∈ boxFaces a₀ b₀ a₁ b₁, ∃ k, f.vert k = (x, x') ∧ f.vert (k + 1) = (y, y') ∨
          f.vert k = (y, y') ∧ f.vert (k + 1) = (x, x') := by
      simp only [mem_box] at hx hy
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases h : y' < b₁
        · exact ⟨⟨x, y', true⟩, mem_boxFaces.2 (by simp only; omega), 0, by simp⟩
        · exact ⟨⟨x, y' - 1, false⟩, mem_boxFaces.2 (by simp only; omega), 0, by simp⟩
      · by_cases h : y < a₁
        · exact ⟨⟨y, x', false⟩, mem_boxFaces.2 (by simp only; omega), 1, by simp [h₁]⟩
        · exact ⟨⟨y - 1, x', true⟩, mem_boxFaces.2 (by simp only; omega), 1, by simp [h₁]⟩
      · exact ⟨⟨x, x', true⟩, mem_boxFaces.2 (by simp only; omega), 2, by simp [h₂]⟩
    rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy h
    rw [triangular_adj] at h
    simp only at h
    rcases h with h | h | h | h | h | h
    · exact key hx hy (.inl h)
    · exact key hx hy (.inr (.inl h))
    · exact key hx hy (.inr (.inr h))
    · obtain ⟨f, hf, k, h⟩ := key hy hx (.inl h)
      exact ⟨f, hf, k, h.symm⟩
    · obtain ⟨f, hf, k, h⟩ := key hy hx (.inr (.inl h))
      exact ⟨f, hf, k, h.symm⟩
    · obtain ⟨f, hf, k, h⟩ := key hy hx (.inr (.inr h))
      exact ⟨f, hf, k, h.symm⟩
  exact η hη h := by
    refine exists_disagree_of_columns (D := (boxFaces a₀ b₀ a₁ b₁ : Set Face)) (a₀ := a₀)
      (b₀ := b₀) ?_ ?_ ?_ ?_ hη h <;> simp only [Finset.mem_coe, mem_boxFaces]
    · exact fun f h ↦ h.1.1
    · exact fun f h ↦ h.2.1
    · exact fun _ _ h ↦ h
    · intro a b h h'
      omega

/-! ## Crossings -/

/-- A path along which `φ` increases by at most `1` at each step contains a path between two
levels which stays between them. -/
theorem Joined.exists_slab {S : Set (ℤ × ℤ)} {x y : ℤ × ℤ} (h : Joined S x y) {φ : ℤ × ℤ → ℤ}
    (hφ : ∀ a b, triangular.Adj a b → φ b ≤ φ a + 1) {p q : ℤ} (hx : φ x ≤ p) (hpq : p ≤ q)
    (hy : q ≤ φ y) :
    ∃ z z', φ z = p ∧ φ z' = q ∧ Joined (S ∩ {v | p ≤ φ v ∧ φ v ≤ q}) z z' := by
  obtain ⟨z, hz, -, hzy⟩ := ConnectedIn.exists_level hφ h hx (hpq.trans hy)
  obtain ⟨z', hz', -, h'⟩ := ConnectedIn.exists_level (φ := fun v ↦ -φ v) (c := -q)
    (fun a b hab ↦ by have := hφ b a hab.symm; omega) hzy.symm (by omega) (by omega)
  refine ⟨z, z', hz, by omega, h'.symm.mono subset_rfl fun v hv ↦ ⟨hv.1.1, hv.1.2, ?_⟩⟩
  have : -q ≤ -φ v := hv.2
  omega

theorem fst_le_of_adj {x y : ℤ × ℤ} (h : triangular.Adj x y) : y.1 ≤ x.1 + 1 := by
  rw [triangular_adj] at h; omega

theorem snd_le_of_adj {x y : ℤ × ℤ} (h : triangular.Adj x y) : y.2 ≤ x.2 + 1 := by
  rw [triangular_adj] at h; omega

/-- There is an open path from the left side to the right side of the parallelogram `[u, v]`. -/
def crossingH (u v : ℤ × ℤ) : Set (Set (ℤ × ℤ)) :=
  {ω | ∃ x y, x.1 = u.1 ∧ y.1 = v.1 ∧ Joined (Set.Icc u v ∩ ω) x y}

/-- There is an open path from the bottom to the top of the parallelogram `[u, v]`. -/
def crossingV (u v : ℤ × ℤ) : Set (Set (ℤ × ℤ)) :=
  {ω | ∃ x y, x.2 = u.2 ∧ y.2 = v.2 ∧ Joined (Set.Icc u v ∩ ω) x y}

section

variable {a₀ b₀ a₁ b₁ : ℤ} {ω : Set (ℤ × ℤ)}

open Classical in
/-- The open sites of a parallelogram have the colour `1`. Outside, the colour is `1` to the left
and to the right and `0` below and above. -/
private noncomputable def frame (a₀ b₀ a₁ b₁ : ℤ) (ω : Set (ℤ × ℤ)) (x : ℤ × ℤ) : ZMod 2 :=
  if x.2 < b₀ ∨ b₁ < x.2 then 0 else if x.1 < a₀ ∨ a₁ < x.1 ∨ x ∈ ω then 1 else 0

private theorem frame_eq_zero {x : ℤ × ℤ} (h : x.2 < b₀ ∨ b₁ < x.2) :
    frame a₀ b₀ a₁ b₁ ω x = 0 := by simp [frame, h]

private theorem frame_eq_one {x : ℤ × ℤ} (h : b₀ ≤ x.2 ∧ x.2 ≤ b₁)
    (h' : x.1 < a₀ ∨ a₁ < x.1 ∨ x ∈ ω) : frame a₀ b₀ a₁ b₁ ω x = 1 := by
  simp only [frame]
  rw [ite_eq_right (by omega), ite_eq_left h']

private theorem frame_aux {x y : ℤ × ℤ} (hx : (x.2 < b₀ ∨ b₁ < x.2) ∨
      (b₀ ≤ x.2 ∧ x.2 ≤ b₁) ∧ (x.1 < a₀ ∨ a₁ < x.1))
    (hy : (y.2 < b₀ ∨ b₁ < y.2) ∨ (b₀ ≤ y.2 ∧ y.2 ≤ b₁) ∧ (y.1 < a₀ ∨ a₁ < y.1))
    (h : frame a₀ b₀ a₁ b₁ ω x + frame a₀ b₀ a₁ b₁ ω y = 1) :
    (x.2 < b₀ ∨ b₁ < x.2) ∧ (b₀ ≤ y.2 ∧ y.2 ≤ b₁) ∨
      (y.2 < b₀ ∨ b₁ < y.2) ∧ (b₀ ≤ x.2 ∧ x.2 ≤ b₁) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [frame_eq_zero hx, frame_eq_zero hy] at h
    exact absurd h (by decide)
  · exact .inl ⟨hx, hy.1⟩
  · exact .inr ⟨hy, hx.1⟩
  · rw [frame_eq_one hx.1 (hx.2.imp_right .inl), frame_eq_one hy.1 (hy.2.imp_right .inl)] at h
    exact absurd h (by decide)

/-- The ends of the strands lie at the four corners. -/
private theorem ends_frame (hb : b₀ ≤ b₁) {f : Face}
    (hf : f ∉ boxFaces (a₀ - 1) (b₀ - 1) (a₁ + 1) (b₁ + 1))
    (h : source (interface (boxFaces (a₀ - 1) (b₀ - 1) (a₁ + 1) (b₁ + 1))
      (frame a₀ b₀ a₁ b₁ ω)) f ≠ 0) :
    f = ⟨a₀ - 2, b₀ - 1, true⟩ ∨ f = ⟨a₀ - 2, b₁, true⟩ ∨ f = ⟨a₁ + 1, b₀ - 1, false⟩ ∨
      f = ⟨a₁ + 1, b₁, false⟩ := by
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁, h₂⟩ := interface_eq_one (zmod_two_ne_zero.1 hk)
  have h₁ := h₁.resolve_left hf
  have h₃ : (1 + 1 : ZMod 3) = 2 := rfl
  have h₄ : (2 + 1 : ZMod 3) = 0 := rfl
  obtain ⟨a, b, _ | _⟩ := f <;> obtain rfl | rfl | rfl := zmod_three_eq k <;>
    rw [mem_boxFaces] at hf h₁ <;> simp only [disagree, h₃, h₄, zero_add, Face.nbr_up_zero,
      Face.nbr_up_one, Face.nbr_up_two, Face.nbr_down_zero, Face.nbr_down_one, Face.nbr_down_two,
      Face.vert_up_zero, Face.vert_up_one, Face.vert_up_two, Face.vert_down_zero,
      Face.vert_down_one, Face.vert_down_two] at hf h₁ h₂ <;>
    have h₅ := frame_aux (by simp only; omega) (by simp only; omega) h₂ <;>
    simp only [Face.mk.injEq, reduceCtorEq, and_false, and_true, or_false, false_or] at h₅ ⊢ <;>
    omega

/-- A parallelogram has an open crossing from left to right or a closed crossing from the bottom to
the top. -/
theorem crossingH_or_crossingV_compl (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) (ω : Set (ℤ × ℤ)) :
    ω ∈ crossingH (a₀, b₀) (a₁, b₁) ∨ ωᶜ ∈ crossingV (a₀, b₀) (a₁, b₁) := by
  set D := boxFaces (a₀ - 1) (b₀ - 1) (a₁ + 1) (b₁ + 1) with hDdef
  set c := frame a₀ b₀ a₁ b₁ ω with hc
  have hD : IsDisc D _ := isDisc_box (by omega) (by omega)
  have hH {x y : ℤ × ℤ} (hx : x.1 = a₀ - 1) (hy : y.1 = a₁ + 1) (h : Joined {z ∈
      Set.Icc (a₀ - 1, b₀ - 1) (a₁ + 1, b₁ + 1) | c z = 1} x y) :
      ω ∈ crossingH (a₀, b₀) (a₁, b₁) := by
    obtain ⟨z, z', hz, hz', h'⟩ := Joined.exists_slab h (φ := Prod.fst) (fun _ _ ↦ fst_le_of_adj)
      (p := a₀) (q := a₁) (by omega) ha (by omega)
    refine ⟨z, z', hz, hz', h'.mono subset_rfl fun v ⟨⟨hv, hv'⟩, hv₁⟩ ↦ ?_⟩
    simp only [Set.mem_ofPred_eq] at hv₁
    have h₁ : ¬ (v.2 < b₀ ∨ b₁ < v.2) := fun h ↦ by
      rw [hc, frame_eq_zero h] at hv'
      exact absurd hv' (by decide)
    refine ⟨mem_box.2 (by omega), ?_⟩
    by_contra hvω
    rw [hc, frame, ite_eq_right h₁, ite_eq_right (by simp only [hvω, or_false]; omega)] at hv'
    exact absurd hv' (by decide)
  have hV {x y : ℤ × ℤ} (hx : x.2 = b₀ - 1) (hy : y.2 = b₁ + 1) (h : Joined {z ∈
      Set.Icc (a₀ - 1, b₀ - 1) (a₁ + 1, b₁ + 1) | c z = 0} x y) :
      ωᶜ ∈ crossingV (a₀, b₀) (a₁, b₁) := by
    obtain ⟨z, z', hz, hz', h'⟩ := Joined.exists_slab h (φ := Prod.snd) (fun _ _ ↦ snd_le_of_adj)
      (p := b₀) (q := b₁) (by omega) hb (by omega)
    refine ⟨z, z', hz, hz', h'.mono subset_rfl fun v ⟨⟨hv, hv'⟩, hv₁⟩ ↦ ?_⟩
    simp only [Set.mem_ofPred_eq] at hv₁
    have h₁ : ¬ (v.1 < a₀ ∨ a₁ < v.1 ∨ v ∈ ω) := fun h ↦ by
      rw [hc, frame_eq_one hv₁ h] at hv'
      exact absurd hv' (by decide)
    simp only [not_or] at h₁
    exact ⟨mem_box.2 (by omega), h₁.2.2⟩
  -- Follow the strand which starts between the left side and the bottom.
  have h₂ : (1 + 1 : ZMod 3) = 2 := rfl
  let o : Face := ⟨a₀ - 2, b₀ - 1, true⟩
  have hoD : o ∉ D := fun h ↦ by have := mem_boxFaces.1 h; simp only [o] at this; omega
  have hoD' : o.nbr 1 ∈ D := mem_boxFaces.2 (by simp [o]; omega)
  have ho : disagree c 1 o = 1 := by
    rw [disagree, h₂, hc, frame_eq_zero (by simp [o]), frame_eq_one (by simp [o]; omega)
      (.inl (by simp [o]; omega))]
    decide
  obtain ⟨y, hyo, hoy, hy⟩ := (isContour_interface D c).exists_source_ne (finite_interface D c)
    (x := o) (by rw [hD.source_outer hoD hoD', ho]; decide)
  have hyD : y ∉ D := fun h ↦ hy (source_interface h)
  have hy₁ : y.nbr 1 ∈ D := by
    rcases ends_frame hb hyD hy with rfl | rfl | rfl | rfl <;>
      exact mem_boxFaces.2 (by simp; omega)
  have hy₂ : interface D c 1 y = 1 := by
    rw [hD.source_outer hyD hy₁, zmod_two_ne_zero] at hy
    rw [interface_of_nbr_mem hy₁, hy]
  have key {ε : ZMod 2} {x z : ℤ × ℤ} := hD.joined_side (ε := ε) (x := x) (y := z) hoy
    ((interface_of_nbr_mem hoD').trans ho) hy₂
  rcases ends_frame hb hyD hy with rfl | rfl | rfl | rfl
  · exact absurd rfl hyo
  · refine .inr (hV ?_ ?_ (key (.inl rfl) (.inr rfl) (frame_eq_zero ?_) (frame_eq_zero ?_))) <;>
      simp [o, h₂]
  · refine .inl (hH ?_ ?_ (key (.inr rfl) (.inl rfl) (frame_eq_one ?_ ?_) (frame_eq_one ?_ ?_))) <;>
      simp [o, h₂, hb] <;> omega
  · refine .inl (hH ?_ ?_ (key (.inr rfl) (.inr rfl) (frame_eq_one ?_ ?_) (frame_eq_one ?_ ?_))) <;>
      simp [o, h₂, hb] <;> omega

/-- A parallelogram does not have an open crossing from left to right and a closed crossing from the
bottom to the top. -/
theorem not_crossingV_compl {ω : Set (ℤ × ℤ)} (h : ω ∈ crossingH (a₀, b₀) (a₁, b₁)) :
    ωᶜ ∉ crossingV (a₀, b₀) (a₁, b₁) := by
  rintro ⟨x', y', hx', hy', hv⟩
  obtain ⟨x, y, hx, hy, hh⟩ := h
  have hxm := mem_box.1 hh.left_mem.1
  have hym := mem_box.1 hh.right_mem.1
  have hxm' := mem_box.1 hv.left_mem.1
  have hym' := mem_box.1 hv.right_mem.1
  simp only at hx hy hx' hy' hxm hym hxm' hym'
  set D := boxFaces (a₀ - 1) (b₀ - 1) (a₁ + 1) (b₁ + 1) with hDdef
  set c := frame a₀ b₀ a₁ b₁ ω with hc
  set S := Set.Icc (a₀ - 1, b₀ - 1) (a₁ + 1, b₁ + 1) with hS
  have hD : IsDisc D S := isDisc_box (by omega) (by omega)
  have h₂ : (1 + 1 : ZMod 3) = 2 := rfl
  let o : Face := ⟨a₀ - 2, b₀ - 1, true⟩
  have hoD : o ∉ D := fun h ↦ by have := mem_boxFaces.1 h; simp only [o] at this; omega
  obtain ⟨c', hc', hconst⟩ := hD.exists_colouring c o
  -- The colouring `c'` of the strand is constant on the crossings and on the sides.
  have hcol {a b : ℤ} (ha : a = a₀ - 1 ∨ a = a₁ + 1) (hb : b₀ ≤ b ∧ b ≤ b₁) :
      c' (a, b₀) = c' (a, b) :=
    hconst 1 _ _ (Joined.column (fun t h h' ↦ ⟨mem_box.2 (by simp only; omega),
      frame_eq_one (by simp only; omega) (by simp only; omega)⟩) hb.1)
  have hrow {a b : ℤ} (hb : b = b₀ - 1 ∨ b = b₁ + 1) (ha : a₀ - 1 ≤ a ∧ a ≤ a₁ + 1) :
      c' (a₀ - 1, b) = c' (a, b) :=
    hconst 0 _ _ (Joined.row (fun t h h' ↦ ⟨mem_box.2 (by simp only; omega),
      frame_eq_zero (by simp only; omega)⟩) ha.1)
  have hH : c' (a₀ - 1, b₀) = c' (a₁ + 1, b₀) := by
    have h₁ : Joined {z ∈ S | c z = 1} (a₀ - 1, x.2) (a₁ + 1, y.2) := by
      have h : Joined {z ∈ S | c z = 1} x y := hh.mono subset_rfl fun v ⟨hv, hv'⟩ ↦ by
        have := mem_box.1 hv
        exact ⟨mem_box.2 (by omega), frame_eq_one ⟨this.1.2, this.2.2⟩ (.inr (.inr hv'))⟩
      have hx₁ : c (a₀ - 1, x.2) = 1 := frame_eq_one (by simp only; omega) (by simp only; omega)
      have hy₁ : c (a₁ + 1, y.2) = 1 := frame_eq_one (by simp only; omega) (by simp only; omega)
      have hx₂ : triangular.Adj (a₀ - 1, x.2) x := triangular_adj.2 (by simp; omega)
      have hy₂ : triangular.Adj y (a₁ + 1, y.2) := triangular_adj.2 (by simp; omega)
      exact ((Joined.of_adj hx₂ (And.intro (mem_box.2 (by simp only; omega)) hx₁)
        h.left_mem).trans h).trans (Joined.of_adj hy₂ h.right_mem
          (And.intro (mem_box.2 (by simp only; omega)) hy₁))
    rw [hcol (.inl rfl) ⟨hxm.1.2, hxm.2.2⟩, hcol (.inr rfl) ⟨hym.1.2, hym.2.2⟩, hconst 1 _ _ h₁]
  have hV : c' (a₀ - 1, b₀ - 1) = c' (a₀ - 1, b₁ + 1) := by
    have h₁ : Joined {z ∈ S | c z = 0} (x'.1, b₀ - 1) (y'.1, b₁ + 1) := by
      have h : Joined {z ∈ S | c z = 0} x' y' := hv.mono subset_rfl fun v ⟨hv, hv'⟩ ↦ by
        have := mem_box.1 hv
        refine ⟨mem_box.2 (by omega), ?_⟩
        rw [hc, frame, ite_eq_right (by omega), ite_eq_right]
        rintro (h | h | h)
        exacts [by omega, by omega, hv' h]
      have hx₁ : c (x'.1, b₀ - 1) = 0 := frame_eq_zero (by simp only; omega)
      have hy₁ : c (y'.1, b₁ + 1) = 0 := frame_eq_zero (by simp only; omega)
      have hx₂ : triangular.Adj (x'.1, b₀ - 1) x' := triangular_adj.2 (by simp; omega)
      have hy₂ : triangular.Adj y' (y'.1, b₁ + 1) := triangular_adj.2 (by simp; omega)
      exact ((Joined.of_adj hx₂ (And.intro (mem_box.2 (by simp only; omega)) hx₁)
        h.left_mem).trans h).trans (Joined.of_adj hy₂ h.right_mem
          (And.intro (mem_box.2 (by simp only; omega)) hy₁))
    rw [hrow (.inl rfl) (a := x'.1) (by omega), hrow (.inr rfl) (a := y'.1) (by omega),
      hconst 0 _ _ h₁]
  -- So the strand ends at three corners.
  have hreach {f : Face} (hf : f ∉ D) (hf' : f.nbr 1 ∈ D) (h : disagree c' 1 f = 1) :
      (strandGraph (interface D c)).Reachable o f := by
    rw [← disagree_nbr, ← hc' _ hf', strandContour] at h
    split_ifs at h with h'
    · exact nbr_nbr f 1 ▸ (isContour_interface D c).reachable_nbr h' (by rw [h]; decide)
    · exact absurd h (by decide)
  have hoD' : o.nbr 1 ∈ D := mem_boxFaces.2 (by simp [o]; omega)
  have ho : disagree c 1 o = 1 := by
    rw [disagree, h₂, hc, frame_eq_zero (by simp [o]), frame_eq_one (by simp [o]; omega)
      (.inl (by simp [o]; omega))]
    decide
  have ho' : disagree c' 1 o = 1 := by
    have h := (isContour_interface D c).strandContour o 1 o
    rw [hc' _ hoD', disagree_nbr] at h
    rw [h, strandContour, ite_eq_left (.refl _), interface_of_nbr_mem hoD', ho]
  have h₃ : a₀ - 2 + 1 = a₀ - 1 := by ring
  have h₄ : b₀ - 1 + 1 = b₀ := by ring
  simp only [disagree, h₂, o, vert_up_one, vert_up_two, h₃, h₄] at ho'
  have hb : b₀ ≤ b₁ := hxm.1.2.trans hxm.2.2
  have hTL := hreach (f := ⟨a₀ - 2, b₁, true⟩)
    (fun h ↦ by have := mem_boxFaces.1 h; simp only at this; omega)
    (mem_boxFaces.2 (by simp; omega)) (by
      simp only [disagree, h₂, vert_up_one, vert_up_two, h₃]
      rw [← hV, ← hcol (.inl rfl) ⟨hb, le_rfl⟩, ← ho', add_comm])
  have hTR := hreach (f := ⟨a₁ + 1, b₁, false⟩)
    (fun h ↦ by have := mem_boxFaces.1 h; simp only at this; omega)
    (mem_boxFaces.2 (by simp; omega)) (by
      have h₅ : c' (a₁ + 1, b₁ + 1) = c' (a₀ - 1, b₀ - 1) := by
        rw [hV, hrow (.inr rfl) (a := a₁ + 1) (by omega)]
      simp only [disagree, h₂, vert_down_one, vert_down_two]
      rw [h₅, ← hcol (.inr rfl) ⟨hb, le_rfl⟩, ← hH, ← ho', add_comm])
  have := hD.eq_of_ends hoD (fun h ↦ by have := mem_boxFaces.1 h; simp only at this; omega)
    (fun h ↦ by have := mem_boxFaces.1 h; simp only at this; omega) hTL hTR
    (by simp only [o, ne_eq, Face.mk.injEq]; omega) (by simp [o])
  simp at this

/-- Two sets of sites which contain crossings of a parallelogram in the two directions have a common
point. -/
theorem exists_mem_of_crossings {P Q : Set (ℤ × ℤ)} (hP : P ∈ crossingH (a₀, b₀) (a₁, b₁))
    (hQ : Q ∈ crossingV (a₀, b₀) (a₁, b₁)) : ∃ x, x ∈ P ∧ x ∈ Q := by
  by_contra! h
  obtain ⟨x, y, hx, hy, h'⟩ := hQ
  exact not_crossingV_compl hP ⟨x, y, hx, hy, h'.mono subset_rfl fun v hv ↦
    ⟨hv.1, fun hvP ↦ h v hvP hv.2⟩⟩

end

end TruthMines.Core.Probability.StatMech.TriangularLattice
