module

public import TruthMines.Core.Probability.StatMech.TriangularLattice.Switching
public import TruthMines.Core.Probability.StatMech.TriangularLattice.Symmetry

/-!
# Site percolation in a triangle

Let `T` be the triangle `0 ≤ b ≤ a ≤ N` in the triangular lattice. The sites on its boundary have
prescribed colours, given by a function `β`, and the interior sites have the colour `1` if they are
open and `0` otherwise.

* `isDisc_triangle`: the triangle is a triangulated disc;
* `measureReal_interface`: at `p = 1 / 2` the interface between the two colours is uniformly
  distributed on the set of the contours in the triangle with the sources that `β` prescribes.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open MeasureTheory ProbabilityTheory unitInterval Face

variable {N : ℤ} {f : Face} {k : ZMod 3} {x y : ℤ × ℤ} {β c : ℤ × ℤ → ZMod 2} {p : I}
  {η : ZMod 3 → Face → ZMod 2} {ω : Set (ℤ × ℤ)}

/-! ## The domain -/

/-- The sites of the triangle `0 ≤ b ≤ a ≤ N`. -/
def triangleSites (N : ℤ) : Set (ℤ × ℤ) := {x | 0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ N}

/-- The interior sites of the triangle. -/
def innerSites (N : ℤ) : Set (ℤ × ℤ) := {x | 0 < x.2 ∧ x.2 < x.1 ∧ x.1 < N}

/-- The faces of the triangle. -/
def triangleFaces (N : ℤ) : Finset Face :=
  (boxFaces 0 0 N N).filter fun f ↦ f.b ≤ f.a ∧ (f.up = false → f.b < f.a)

theorem mem_triangleSites : x ∈ triangleSites N ↔ 0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ N := .rfl

theorem mem_innerSites : x ∈ innerSites N ↔ 0 < x.2 ∧ x.2 < x.1 ∧ x.1 < N := .rfl

theorem mem_up {a b : ℤ} : ⟨a, b, true⟩ ∈ triangleFaces N ↔ 0 ≤ b ∧ b ≤ a ∧ a < N := by
  simp only [triangleFaces, Finset.mem_filter, mem_boxFaces, Bool.true_eq_false, false_imp_iff,
    and_true]
  omega

theorem mem_down {a b : ℤ} : ⟨a, b, false⟩ ∈ triangleFaces N ↔ 0 ≤ b ∧ b < a ∧ a < N := by
  simp only [triangleFaces, Finset.mem_filter, mem_boxFaces, true_imp_iff]
  omega

theorem finite_innerSites (N : ℤ) : (innerSites N).Finite :=
  (finite_box (0, 0) (N, N)).subset fun x hx ↦ mem_box.2 (by
    have := mem_innerSites.1 hx
    omega)

/-- The neighbours of a downward face of the triangle belong to the triangle. -/
theorem nbr_mem_of_down {a b : ℤ} (h : ⟨a, b, false⟩ ∈ triangleFaces N) (k : ZMod 3) :
    Face.nbr ⟨a, b, false⟩ k ∈ triangleFaces N := by
  rw [mem_down] at h
  obtain rfl | rfl | rfl := zmod_three_eq k <;> simp only [nbr_down_zero, nbr_down_one,
    nbr_down_two, mem_up] <;> omega

theorem isDisc_triangle (N : ℤ) : IsDisc (triangleFaces N) (triangleSites N) where
  vert_mem := by
    rintro ⟨a, b, _ | _⟩ hf k <;> simp only [mem_up, mem_down] at hf <;>
      obtain rfl | rfl | rfl := zmod_three_eq k <;> simp [mem_triangleSites] <;> omega
  outer := by
    rintro ⟨a, b, _ | _⟩ hf k l hk hl <;> simp only [mem_up, mem_down] at hf <;>
      obtain rfl | rfl | rfl := zmod_three_eq k <;> obtain rfl | rfl | rfl := zmod_three_eq l <;>
      simp [mem_up, mem_down] at hk hl ⊢ <;> omega
  side := by
    have h₁ : (1 + 1 : ZMod 3) = 2 := rfl
    have h₂ : (2 + 1 : ZMod 3) = 0 := rfl
    have key {x x' y y' : ℤ} (hx : (x, x') ∈ triangleSites N) (hy : (y, y') ∈ triangleSites N)
        (h : (y = x + 1 ∧ y' = x') ∨ (y = x ∧ y' = x' + 1) ∨ (y = x + 1 ∧ y' = x' + 1)) :
        ∃ f ∈ triangleFaces N, ∃ k, f.vert k = (x, x') ∧ f.vert (k + 1) = (y, y') ∨
          f.vert k = (y, y') ∧ f.vert (k + 1) = (x, x') := by
      simp only [mem_triangleSites] at hx hy
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨x, y', true⟩, mem_up.2 (by omega), 0, by simp⟩
      · exact ⟨⟨y - 1, x', true⟩, mem_up.2 (by omega), 1, by simp [h₁]⟩
      · exact ⟨⟨x, x', true⟩, mem_up.2 (by omega), 2, by simp [h₂]⟩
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
    refine exists_disagree_of_columns (D := (triangleFaces N : Set Face)) (a₀ := 0)
      (b₀ := 0) ?_ ?_ ?_ ?_ hη h <;> simp only [Finset.mem_coe, mem_up, mem_down]
    · rintro ⟨a, b, _ | _⟩ h <;> simp only [mem_up, mem_down] at h ⊢ <;> omega
    · rintro ⟨a, b, _ | _⟩ h <;> simp only [mem_up, mem_down] at h ⊢ <;> omega
    · intro a b h
      omega
    · intro a b h h'
      omega

/-! ## Boundary colours -/

/-- A function on the sites which has the same value at the two ends of every boundary edge of the
triangle is constant on the boundary. -/
theorem eq_of_boundary {g : ℤ × ℤ → ZMod 2} (h : ∀ f ∈ triangleFaces N, ∀ k,
    f.nbr k ∉ triangleFaces N → g (f.vert k) = g (f.vert (k + 1))) (hx : x ∈ triangleSites N)
    (hx' : x ∉ innerSites N) : g x = g (0, 0) := by
  have h₁ : (1 + 1 : ZMod 3) = 2 := rfl
  have h₂ : (2 + 1 : ZMod 3) = 0 := rfl
  have hbot (n : ℕ) (hn : n ≤ N) : g (n, 0) = g (0, 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have := h ⟨n, 0, true⟩ (mem_up.2 (by omega)) 0 (by simp [mem_down])
      simp only [vert_up_zero, zero_add, vert_up_one] at this
      push_cast at hn ⊢
      rw [← this, ih (by omega)]
  have hdiag (n : ℕ) (hn : n ≤ N) : g (n, n) = g (0, 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have := h ⟨n, n, true⟩ (mem_up.2 (by omega)) 2 (by simp [mem_down])
      simp only [vert_up_two, h₂, vert_up_zero] at this
      push_cast at hn ⊢
      rw [this, ih (by omega)]
  have hright (n : ℕ) (hn : n ≤ N) : g (N, n) = g (N, 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have := h ⟨N - 1, n, true⟩ (mem_up.2 (by omega)) 1 (by simp [mem_down])
      simp only [vert_up_one, h₁, vert_up_two, sub_add_cancel] at this
      push_cast at hn ⊢
      rw [← this, ih (by omega)]
  obtain ⟨a, b⟩ := x
  rw [mem_triangleSites] at hx
  rw [mem_innerSites] at hx'
  simp only at hx hx'
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hx.1
  rcases (show (m : ℤ) = 0 ∨ (m : ℤ) = a ∨ a = N by omega) with h | rfl | rfl
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (hx.1.trans hx.2.1)
    rw [h]
    exact hbot n hx.2.2
  · exact hdiag m hx.2.2
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (hx.1.trans hx.2.1)
    rw [hright m hx.2.1, hbot n le_rfl]

open Classical in
/-- The colouring of the triangle with the boundary colours `β` in which an interior site has the
colour `1` if it belongs to `ω`. -/
noncomputable def colouring (N : ℤ) (β : ℤ × ℤ → ZMod 2) (ω : Set (ℤ × ℤ)) (x : ℤ × ℤ) : ZMod 2 :=
  if x ∈ innerSites N then if x ∈ ω then 1 else 0 else β x

theorem colouring_of_notMem (h : x ∉ innerSites N) : colouring N β ω x = β x := by
  simp [colouring, h]

theorem colouring_eq_one (h : x ∈ innerSites N) : colouring N β ω x = 1 ↔ x ∈ ω := by
  by_cases h' : x ∈ ω <;> simp [colouring, h, h']

theorem colouring_eq_zero (h : x ∈ innerSites N) : colouring N β ω x = 0 ↔ x ∉ ω := by
  by_cases h' : x ∈ ω <;> simp [colouring, h, h']

/-- The end points of a boundary edge are not interior sites. -/
theorem vert_notMem_innerSites (hf : f ∈ triangleFaces N) (hk : f.nbr k ∉ triangleFaces N)
    {x : ℤ × ℤ} (hx : IsEnd f k x) : x ∉ innerSites N := by
  have h₁ : (1 + 1 : ZMod 3) = 2 := rfl
  have h₂ : (2 + 1 : ZMod 3) = 0 := rfl
  obtain ⟨a, b, _ | _⟩ := f
  · exact absurd (nbr_mem_of_down hf k) hk
  · rw [mem_up] at hf
    rw [mem_innerSites]
    obtain rfl | rfl | rfl := zmod_three_eq k <;> simp [mem_down] at hk <;>
      rcases hx with rfl | rfl <;> simp [h₁, h₂] <;> omega

theorem disagree_colouring (hf : f ∉ triangleFaces N) (hk : f.nbr k ∈ triangleFaces N) :
    disagree (colouring N β ω) k f = disagree β k f := by
  have h {x : ℤ × ℤ} (hx : IsEnd f k x) : x ∉ innerSites N :=
    vert_notMem_innerSites hk (by simpa using hf) (isEnd_nbr.2 hx)
  rw [disagree, disagree, colouring_of_notMem (h (.inl rfl)), colouring_of_notMem (h (.inr rfl))]

theorem source_interface_colouring :
    source (interface (triangleFaces N) (colouring N β ω)) =
      source (interface (triangleFaces N) β) := by
  funext f
  by_cases hf : f ∈ triangleFaces N
  · rw [source_interface hf, source_interface hf]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold interface
    split_ifs with h
    · exact disagree_colouring hf (h.resolve_left hf)
    · rfl

theorem interface_mem_contours {D : Finset Face} (c : ℤ × ℤ → ZMod 2) :
    interface D c ∈ contours D (source (interface D c)) :=
  ⟨isContour_interface D c, fun _ _ h ↦ (interface_eq_one (zmod_two_ne_zero.1 h)).1, rfl⟩

theorem interface_eq_of_contour {D : Finset Face} {s : Face → ZMod 2} (hη : η ∈ contours D s)
    (h : ∀ f ∈ D, ∀ k, η k f = disagree c k f) : interface D c = η := by
  funext k f
  by_cases hf : f ∈ D
  · rw [interface_of_mem hf, h f hf]
  · by_cases hk : f.nbr k ∈ D
    · rw [interface_of_nbr_mem hk, ← disagree_nbr, ← h _ hk, hη.1]
    · by_contra hne
      have h₁ : η k f = 0 := by
        by_contra h₁
        exact (hη.2.1 k f h₁).elim hf hk
      rw [h₁] at hne
      exact (interface_eq_one (zmod_two_ne_zero.1 hne)).1.elim hf hk

/-- A contour with the sources that the boundary colours prescribe is the interface of a colouring
with these boundary colours. -/
theorem exists_colouring_of_contour
    (hη : η ∈ contours (triangleFaces N) (source (interface (triangleFaces N) β))) :
    ∃ c : ℤ × ℤ → ZMod 2, (∀ f ∈ triangleFaces N, ∀ k, η k f = disagree c k f) ∧
      ∀ x ∈ triangleSites N, x ∉ innerSites N → c x = β x := by
  obtain ⟨c, hc⟩ := (isDisc_triangle N).exact η hη.1 fun f hf ↦ by
    rw [hη.2.2, source_interface hf]
  -- On the boundary edges the contour is given by the sources.
  have hb : ∀ f ∈ triangleFaces N, ∀ k, f.nbr k ∉ triangleFaces N →
      disagree c k f = disagree β k f := fun f hf k hk ↦ by
    have hf' : (f.nbr k).nbr k ∈ triangleFaces N := by rwa [nbr_nbr]
    have h₁ : source η (f.nbr k) = η k (f.nbr k) := by
      refine Finset.sum_eq_single k (fun l _ hl ↦ ?_) (by simp)
      by_contra h
      exact hl ((isDisc_triangle N).outer _ hk l k ((hη.2.1 l _ h).resolve_left hk) hf')
    rw [hη.2.2, (isDisc_triangle N).source_outer hk hf', disagree_nbr, hη.1, hc f hf] at h₁
    exact h₁.symm
  have h₁ {x : ℤ × ℤ} (hx : x ∈ triangleSites N) (hx' : x ∉ innerSites N) :
      c x + β x = c (0, 0) + β (0, 0) :=
    eq_of_boundary (g := fun x ↦ c x + β x) (fun f hf k hk ↦ by
      have := hb f hf k hk
      simp only [disagree] at this ⊢
      grind) hx hx'
  refine ⟨fun x ↦ c x + (c (0, 0) + β (0, 0)), fun f hf k ↦ ?_, fun x hx hx' ↦ ?_⟩
  · rw [hc f hf]
    simp only [disagree]
    grind
  · have := h₁ hx hx'
    simp only
    grind

/-- A colouring whose colours do not change along the edges of the triangle is constant. -/
theorem eq_of_disagree_eq_zero {g : ℤ × ℤ → ZMod 2}
    (h : ∀ f ∈ triangleFaces N, ∀ k, disagree g k f = 0) (hx : x ∈ triangleSites N) :
    g x = g (x.1, 0) := by
  rw [mem_triangleSites] at hx
  refine ((isDisc_triangle N).eq_of_joined (c := fun _ ↦ 0) (ε := 0) (x := (x.1, 0))
    (y := (x.1, x.2)) (fun f hf k _ ↦ h f hf k)
    (Joined.column (fun t ht ht' ↦ ⟨?_, rfl⟩) hx.1)).symm
  exact mem_triangleSites.2 (by simp only; omega)

/-! ## The law of the interface -/

theorem dependsOn_colouring (Q : (ZMod 3 → Face → ZMod 2) → Prop) :
    DependsOn (coordEvent {ω | Q (interface (triangleFaces N) (colouring N β ω))})
      (innerSites N) := by
  refine dependsOn_of_inter fun ω ↦ ?_
  have : colouring N β (innerSites N ∩ ω) = colouring N β ω := funext fun x ↦ by
    by_cases h : x ∈ innerSites N <;> by_cases h' : x ∈ ω <;> simp [colouring, h, h']
  simp only [Set.mem_ofPred_eq, this]

/-- **The law of the interface.** At `p = 1 / 2` the interface of the random colouring of the
triangle with the boundary colours `β` is uniformly distributed on the set of the contours with the
sources that `β` prescribes. -/
theorem measureReal_interface (hp : (p : ℝ) = 1 / 2) (β : ℤ × ℤ → ZMod 2)
    (Q : (ZMod 3 → Face → ZMod 2) → Prop) :
    setBer(Set.univ, p).real {ω | Q (interface (triangleFaces N) (colouring N β ω))} =
      Nat.card {η // η ∈ contours (triangleFaces N) (source (interface (triangleFaces N) β)) ∧
        Q η} / 2 ^ (finite_innerSites N).toFinset.card := by
  classical
  set F := (finite_innerSites N).toFinset with hF
  have hFm {x : ℤ × ℤ} : x ∈ F ↔ x ∈ innerSites N := by simp [F]
  set A : Set (Set (ℤ × ℤ)) := {ω | Q (interface (triangleFaces N) (colouring N β ω))} with hA
  rw [measureReal_eq_localPoly (F := F) (by simpa [F] using dependsOn_colouring Q) (by simp),
    localPoly, Finset.sum_congr rfl fun s _ ↦ show traceWeight F s p = (1 / 2) ^ F.card by
      exact Finset.prod_eq_pow_card fun i _ ↦ by rw [hp]; split_ifs <;> norm_num,
    Finset.sum_const, nsmul_eq_mul, one_div, inv_pow, ← div_eq_mul_inv]
  congr 2
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective (fun s ↦
    ⟨interface (triangleFaces N) (colouring N β s.1), ?_, (Finset.mem_filter.1 s.2).2⟩) ⟨?_, ?_⟩)
  · rw [← source_interface_colouring (ω := s.1)]
    exact interface_mem_contours _
  · -- The interface determines the colours.
    rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    have h := congrArg Subtype.val h
    simp only at h
    rw [Finset.mem_filter, Finset.mem_powerset] at hs ht
    refine Subtype.ext (Finset.ext fun x ↦ ?_)
    by_cases hx : x ∈ F
    · have hxN := hFm.1 hx
      have hxT : x ∈ triangleSites N := by
        rw [mem_innerSites] at hxN
        rw [mem_triangleSites]; omega
      have h₁ := eq_of_disagree_eq_zero (g := fun x ↦ colouring N β s x + colouring N β t x)
        (fun f hf k ↦ by
          have := congrFun (congrFun h k) f
          rw [interface_of_mem hf, interface_of_mem hf] at this
          simp only [disagree] at this ⊢
          grind) hxT
      have h₂ : (x.1, (0 : ℤ)) ∉ innerSites N := by simp [mem_innerSites]
      rw [colouring_of_notMem h₂, colouring_of_notMem h₂, CharTwo.add_self_eq_zero,
        CharTwo.add_eq_zero] at h₁
      rw [← Finset.mem_coe, ← Finset.mem_coe, ← colouring_eq_one hxN (β := β), h₁,
        colouring_eq_one hxN]
    · exact iff_of_false (fun h ↦ hx (hs.1 h)) fun h ↦ hx (ht.1 h)
  · rintro ⟨η, hη, hQ⟩
    obtain ⟨c, hc, hb⟩ := exists_colouring_of_contour hη
    let s : Finset (ℤ × ℤ) := F.filter fun x ↦ c x = 1
    have h₁ : ∀ x ∈ triangleSites N, colouring N β s x = c x := fun x hx ↦ by
      by_cases hxN : x ∈ innerSites N
      · by_cases hcx : c x = 1
        · rw [hcx, colouring_eq_one hxN]
          simp [s, hFm, hxN, hcx]
        · rw [show c x = 0 by by_contra h; exact hcx (zmod_two_ne_zero.1 h), colouring_eq_zero hxN]
          simp [s, hcx]
      · rw [colouring_of_notMem hxN, hb x hx hxN]
    have h₂ : interface (triangleFaces N) (colouring N β s) = η :=
      interface_eq_of_contour hη fun f hf k ↦ by
        rw [hc f hf, disagree, disagree, h₁ _ ((isDisc_triangle N).vert_mem f hf _),
          h₁ _ ((isDisc_triangle N).vert_mem f hf _)]
    refine ⟨⟨s, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩⟩,
      Subtype.ext h₂⟩
    simpa only [hA, Set.mem_ofPred_eq, h₂] using hQ

end TruthMines.Core.Probability.StatMech.TriangularLattice
