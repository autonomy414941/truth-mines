module

public import TruthMines.Core.Probability.StatMech.CorrelationInequalities
public import TruthMines.Core.Probability.StatMech.Percolation.PlanarDuality

/-!
# Combination of rectangle crossings in `ℤ²`

* `connectedIn_of_crossings`: an open path from the left side to the right side of a rectangle and
  an open path from its bottom to its top are joined to each other;
* `measureReal_crossing_mul_le`: hence, by the Harris–FKG inequality, crossings of two overlapping
  rectangles of the same height give a crossing of their union.

The first statement is deduced from planar duality. If the two paths were not joined, then a
translate of the second one by `(1/2, 1/2)` would be a dual crossing for the cluster of the first.

Reference: G. Grimmett, *Percolation*, 2nd ed., Section 11.7.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval

/-! ## Crossings in the two directions meet -/

/-- An open path from the left side to the right side of a rectangle and an open path from its
bottom to its top belong to the same cluster in the rectangle. -/
theorem connectedIn_of_crossings {m n : ℕ} {ω : Set (Sym2 (Fin 2 → ℤ))} {i j s t : ℤ}
    (h : ConnectedIn (integerLattice (Fin 2)) ω (rectangle m n) ![0, i] ![(m : ℤ), j])
    (v : ConnectedIn (integerLattice (Fin 2)) ω (rectangle m n) ![s, 0] ![t, (n : ℤ)]) :
    ConnectedIn (integerLattice (Fin 2)) ω (rectangle m n) ![0, i] ![s, 0] := by
  by_contra hne
  set G := integerLattice (Fin 2)
  let A : Set (Fin 2 → ℤ) := {x | ConnectedIn G ω (rectangle m n) ![0, i] x}
  let B : Set (Fin 2 → ℤ) := {x | ConnectedIn G ω (rectangle m n) ![s, 0] x}
  have hAB {x : Fin 2 → ℤ} (hx : x ∈ B) : x ∉ A := fun hx' ↦
    hne (ConnectedIn.trans hx' (ConnectedIn.symm hx))
  -- The first cluster, extended by one step to the right.
  let η : Set (Sym2 (Fin 2 → ℤ)) := {e | ∀ x ∈ e, x ∈ A ∨ x 0 = m + 1}
  have hη : η ∈ crossing (m + 1) n := by
    refine ⟨i, j, ?_⟩
    have h₁ : ConnectedIn G η (rectangle (m + 1) n) ![0, i] ![(m : ℤ), j] := by
      have h₀ : ConnectedIn G η (rectangle m n) ![0, i] ![(m : ℤ), j] := by
        refine h.transfer fun a b ha hb _ _ ↦ ?_
        intro x hx
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact .inl ha
        · exact .inl hb
      refine h₀.mono subset_rfl fun x hx ↦ ?_
      have hx' : x = ![x 0, x 1] := by ext l; fin_cases l <;> rfl
      rw [hx', SetLike.mem_coe, mem_rectangle] at hx ⊢
      omega
    refine h₁.trans (.of_adj (openGraph_adj.2 ⟨?_, fun x hx ↦ ?_⟩) h₁.right_mem ?_)
    · simp [G, integerLattice_adj, Fin.sum_univ_two]
    · rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact .inl h
      · exact .inr (by simp)
    · have := mem_rectangle.1 h.right_mem
      rw [SetLike.mem_coe, mem_rectangle]
      omega
  -- The translate of the second path.
  refine dualConfig_notMem_crossing hη ⟨s, t, ?_⟩
  have hclosed {k : Bool × ℤ × ℤ} {x : Fin 2 → ℤ} (hx : x ∈ B) (hk : x ∈ planarEdge (dualIndex k)) :
      planarEdge k ∈ dualConfig η := by
    refine planarEdge_mem_dualConfig.2 fun h ↦ (h x hk).elim (hAB hx) fun h' ↦ ?_
    have hx' : x = ![x 0, x 1] := by ext l; fin_cases l <;> rfl
    have hx := ConnectedIn.right_mem hx
    rw [hx', SetLike.mem_coe, mem_rectangle] at hx
    omega
  have hmem {a b : ℤ} (hx : ![a, b] ∈ B) : ![b + 1, a] ∈ rectangle (n + 1) m := by
    have := mem_rectangle.1 (ConnectedIn.right_mem hx)
    rw [mem_rectangle]
    omega
  have hs : ![s, 0] ∈ B := ConnectedIn.refl v.left_mem
  have hadj (k : Bool × ℤ × ℤ) {x y : Fin 2 → ℤ} (hk : planarEdge k = s(x, y))
      (h : planarEdge k ∈ dualConfig η) : (openGraph G (dualConfig η)).Adj x y :=
    openGraph_adj.2 ⟨by have := planarEdge_mem k; rwa [hk] at this, hk ▸ h⟩
  have hstart : ConnectedIn G (dualConfig η) (rectangle (n + 1) m) ![0, s] ![0 + 1, s] := by
    refine .of_adj (hadj (false, 0, s) rfl (hclosed hs ?_)) ?_ (hmem hs)
    · simp [dualIndex, planarEdge]
    · have := mem_rectangle.1 v.left_mem
      rw [SetLike.mem_coe, mem_rectangle]
      omega
  have key : ∀ x ∈ B,
      ConnectedIn G (dualConfig η) (rectangle (n + 1) m) ![0, s] ![x 1 + 1, x 0] := by
    intro x hx
    obtain ⟨hs', hx'⟩ := connectedIn_iff.1 hx
    clear hx
    induction hx' with
    | refl => simpa using hstart
    | @tail y z hy hyz ih =>
      have hy : y ∈ B := connectedIn_iff.2 ⟨hs', hy⟩
      have hz : z ∈ B := ConnectedIn.trans hy (.of_adj hyz.1 (ConnectedIn.right_mem hy) hyz.2)
      refine ih.trans ?_
      obtain ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
        integerLattice_adj_cases (openGraph_adj.1 hyz.1).1 <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact .of_adj (hadj (true, b + 1, a) rfl (hclosed hz (by simp [dualIndex, planarEdge])))
          (hmem hy) (hmem hz)
      · exact .symm (.of_adj (hadj (true, b + 1, a) rfl
          (hclosed hy (by simp [dualIndex, planarEdge]))) (hmem hz) (hmem hy))
      · exact .of_adj (hadj (false, b + 1, a) rfl (hclosed hz (by simp [dualIndex, planarEdge])))
          (hmem hy) (hmem hz)
      · exact .symm (.of_adj (hadj (false, b + 1, a) rfl
          (hclosed hy (by simp [dualIndex, planarEdge]))) (hmem hz) (hmem hy))
  simpa using key _ v

/-! ## Crossings of general rectangles -/

theorem mem_Icc_two {u v x : Fin 2 → ℤ} :
    x ∈ Finset.Icc u v ↔ (u 0 ≤ x 0 ∧ u 1 ≤ x 1) ∧ x 0 ≤ v 0 ∧ x 1 ≤ v 1 := by
  simp only [Finset.mem_Icc, Pi.le_def, Fin.forall_fin_two]

/-- The event that the rectangle `[u, v]` of `ℤ²` is crossed in the direction `l`. -/
def boxCrossing (l : Fin 2) (u v : Fin 2 → ℤ) : Set (Set (Sym2 (Fin 2 → ℤ))) :=
  {ω | ∃ x y, x l = u l ∧ y l = v l ∧ ConnectedIn (integerLattice (Fin 2)) ω (Finset.Icc u v) x y}

theorem isUpperSet_boxCrossing (l : Fin 2) (u v : Fin 2 → ℤ) : IsUpperSet (boxCrossing l u v) :=
  fun _ _ h ⟨x, y, hx, hy, hxy⟩ ↦ ⟨x, y, hx, hy, hxy.mono h subset_rfl⟩

theorem dependsOn_boxCrossing (l : Fin 2) (u v : Fin 2 → ℤ) :
    DependsOn (coordEvent (boxCrossing l u v))
      {e ∈ edgesMeeting (integerLattice (Fin 2)) (Finset.Icc u v) | ∀ z ∈ e, z ∈ Finset.Icc u v} :=
  dependsOn_coordEvent_iff.2 fun _ _ H ↦ exists₂_congr fun x y ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ dependsOn_coordEvent_iff.1 (dependsOn_connectedIn _ x y) H

theorem measurableSet_boxCrossing (l : Fin 2) (u v : Fin 2 → ℤ) :
    MeasurableSet (boxCrossing l u v) :=
  measurableSet_of_dependsOn (F := edgesMeeting _ (Finset.Icc u v))
    ((dependsOn_boxCrossing l u v).mono fun _ h ↦ h.1)

theorem crossing_eq_boxCrossing (m n : ℕ) : crossing m n = boxCrossing 0 ![0, 0] ![(m : ℤ), n] := by
  ext ω
  refine ⟨fun ⟨i, j, h⟩ ↦ ⟨![0, i], ![(m : ℤ), j], rfl, rfl, h⟩,
    fun ⟨x, y, hx, hy, h⟩ ↦ ⟨x 1, y 1, ?_⟩⟩
  have hx' : x = ![0, x 1] := by ext l; fin_cases l <;> simp [hx]
  have hy' : y = ![(m : ℤ), y 1] := by ext l; fin_cases l <;> simp [hy]
  rwa [← hx', ← hy']

/-- A symmetry of the lattice maps crossings to crossings. -/
private theorem measureReal_boxCrossing_le (φ : integerLattice (Fin 2) ≃g integerLattice (Fin 2))
    {l l' : Fin 2} {u v u' v' : Fin 2 → ℤ}
    (hφ : ∀ x ∈ Finset.Icc u v, φ x ∈ Finset.Icc u' v')
    (hu : ∀ x, x l = u l → φ x l' = u' l') (hv : ∀ x, x l = v l → φ x l' = v' l') (p : I) :
    setBer((integerLattice (Fin 2)).edgeSet, p).real (boxCrossing l u v) ≤
      setBer((integerLattice (Fin 2)).edgeSet, p).real (boxCrossing l' u' v') :=
  measureReal_le_of_automorphism φ (B := boxCrossing l' u' v') (measurableSet_boxCrossing l u v)
    (fun _ ⟨x, y, hx, hy, h⟩ ↦ ⟨φ x, φ y, hu x hx, hv y hy, h.map φ hφ⟩) p

/-- The probability of a horizontal crossing depends only on the size of the rectangle. -/
theorem measureReal_boxCrossing_zero {u v : Fin 2 → ℤ} {m n : ℕ} (h₀ : v 0 = u 0 + m)
    (h₁ : v 1 = u 1 + n) (p : I) :
    setBer((integerLattice (Fin 2)).edgeSet, p).real (boxCrossing 0 u v) =
      setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing m n) := by
  rw [crossing_eq_boxCrossing]
  refine le_antisymm (measureReal_boxCrossing_le (latticeShift (-u)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) p) (measureReal_boxCrossing_le (latticeShift u) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) p) <;>
  simp only [mem_Icc_two, latticeShift_apply, Pi.add_apply, Pi.neg_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hx ⊢ <;> omega

/-- The probability of a vertical crossing. -/
theorem measureReal_boxCrossing_one {u v : Fin 2 → ℤ} {m n : ℕ} (h₀ : v 0 = u 0 + m)
    (h₁ : v 1 = u 1 + n) (p : I) :
    setBer((integerLattice (Fin 2)).edgeSet, p).real (boxCrossing 1 u v) =
      setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing n m) := by
  rw [← measureReal_boxCrossing_zero (u := ![u 1, u 0]) (v := ![v 1, v 0]) (by simpa using h₁)
    (by simpa using h₀)]
  let φ := latticeSignedPerm (1 : Fin 2 → ℤˣ) (Equiv.swap 0 1)
  have hφ (x : Fin 2 → ℤ) : φ x 0 = x 1 ∧ φ x 1 = x 0 := by simp [φ]
  refine le_antisymm (measureReal_boxCrossing_le φ (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) p) (measureReal_boxCrossing_le φ (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) p) <;>
  simp only [mem_Icc_two, (hφ x).1, (hφ x).2, Matrix.cons_val_zero, Matrix.cons_val_one] at hx ⊢ <;>
  omega

/-- An open path from left to right and an open path from the bottom to the top of the rectangle
`[u, v]` belong to the same cluster in the rectangle. -/
theorem connectedIn_of_boxCrossings {u v x y z w : Fin 2 → ℤ} {ω : Set (Sym2 (Fin 2 → ℤ))}
    (h : ConnectedIn (integerLattice (Fin 2)) ω (Finset.Icc u v) x y) (hx : x 0 = u 0)
    (hy : y 0 = v 0) (h' : ConnectedIn (integerLattice (Fin 2)) ω (Finset.Icc u v) z w)
    (hz : z 1 = u 1) (hw : w 1 = v 1) :
    ConnectedIn (integerLattice (Fin 2)) ω (Finset.Icc u v) x z := by
  have hxv := mem_Icc_two.1 (Finset.mem_coe.1 h.left_mem)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v 0 - u 0 by omega)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v 1 - u 1 by omega)
  let φ := latticeShift u
  have hφ (a : Fin 2 → ℤ) : φ (a - u) = a := by simp [φ]
  have hR (a : Fin 2 → ℤ) : φ a ∈ (Finset.Icc u v : Set (Fin 2 → ℤ)) ↔
      a ∈ (rectangle m n : Set (Fin 2 → ℤ)) := by
    simp only [φ, rectangle, SetLike.mem_coe, mem_Icc_two, latticeShift_apply, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have key := connectedIn_of_crossings (m := m) (n := n) (ω := Sym2.map φ ⁻¹' ω)
    (i := x 1 - u 1) (j := y 1 - u 1) (s := z 0 - u 0) (t := w 0 - u 0)
  have e₁ : ![0, x 1 - u 1] = x - u := by ext l; fin_cases l <;> simp [hx]
  have e₂ : ![(m : ℤ), y 1 - u 1] = y - u := by ext l; fin_cases l <;> simp [hy, ← hm]
  have e₃ : ![z 0 - u 0, 0] = z - u := by ext l; fin_cases l <;> simp [hz]
  have e₄ : ![w 0 - u 0, (n : ℤ)] = w - u := by ext l; fin_cases l <;> simp [hw, ← hn]
  rw [e₁, e₂, e₃, e₄] at key
  have := (key (.comap φ (by rwa [hφ, hφ]) fun a ↦ (hR a).1)
    (.comap φ (by rwa [hφ, hφ]) fun a ↦ (hR a).1)).map φ fun a ↦ (hR a).2
  rwa [hφ, hφ] at this

/-- A path from the half-plane `x l ≤ c` to the half-plane `c ≤ x l` ends with a path from the line
`x l = c` in the second half-plane. -/
theorem ConnectedIn.exists_ge {x y : Fin 2 → ℤ} {ω : Set (Sym2 (Fin 2 → ℤ))} (l : Fin 2) {c : ℤ}
    {S : Set (Fin 2 → ℤ)} (h : ConnectedIn (integerLattice (Fin 2)) ω S x y)
    (hx : x l ≤ c) (hy : c ≤ y l) :
    ∃ z, z l = c ∧ ConnectedIn (integerLattice (Fin 2)) ω S x z ∧
      ConnectedIn (integerLattice (Fin 2)) ω (S ∩ {v | c ≤ v l}) z y :=
  h.exists_level (φ := fun x ↦ x l) (fun a b hab ↦ by
    have := abs_le.1 (abs_sub_le_one_of_adj hab l)
    omega) hx hy

/-- The same for paths in the other direction. -/
theorem ConnectedIn.exists_le {x y : Fin 2 → ℤ} {ω : Set (Sym2 (Fin 2 → ℤ))} (l : Fin 2) {c : ℤ}
    {S : Set (Fin 2 → ℤ)} (h : ConnectedIn (integerLattice (Fin 2)) ω S x y)
    (hx : c ≤ x l) (hy : y l ≤ c) :
    ∃ z, z l = c ∧ ConnectedIn (integerLattice (Fin 2)) ω S x z ∧
      ConnectedIn (integerLattice (Fin 2)) ω (S ∩ {v | v l ≤ c}) z y := by
  obtain ⟨z, hz, h₁, h₂⟩ := h.exists_level (φ := fun x ↦ -x l) (c := -c) (fun a b hab ↦ by
    have := abs_le.1 (abs_sub_le_one_of_adj hab l)
    omega) (neg_le_neg hx) (neg_le_neg hy)
  exact ⟨z, neg_injective hz, h₁, h₂.mono subset_rfl fun a ha ↦
    ⟨ha.1, show a l ≤ c from neg_le_neg_iff.1 ha.2⟩⟩

/-! ## Crossings of overlapping rectangles -/

/-- Longer rectangles are harder to cross. -/
theorem crossing_antitone_left {m m' : ℕ} (h : m ≤ m') (n : ℕ) : crossing m' n ⊆ crossing m n := by
  rintro ω ⟨i, j, hij⟩
  obtain ⟨z, hz, h₁, h₂⟩ := hij.symm.exists_le 0 (c := m) (by simpa using h) (by simp)
  have hz' : z = ![(m : ℤ), z 1] := by ext l; fin_cases l <;> simp [hz]
  refine ⟨i, z 1, hz' ▸ h₂.symm.mono subset_rfl fun a ha ↦ ?_⟩
  have h₁ := ha.1
  have h₂ : a 0 ≤ m := ha.2
  simp only [rectangle, SetLike.mem_coe, mem_Icc_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h₁ ⊢
  omega

/-- Higher rectangles are easier to cross. -/
theorem crossing_mono_right (m : ℕ) {n n' : ℕ} (h : n ≤ n') : crossing m n ⊆ crossing m n' := by
  rintro ω ⟨i, j, hij⟩
  refine ⟨i, j, hij.mono subset_rfl fun a ha ↦ ?_⟩
  simp only [rectangle, SetLike.mem_coe, mem_Icc_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at ha ⊢
  omega

/-- Two rectangles `[0, d + k] × [0, n]` and `[d, d + k + e] × [0, n]` are crossed from left to
right and their intersection is crossed from its bottom to its top. Then their union is crossed from
left to right. By the Harris–FKG inequality, this gives a bound for the crossing probabilities. -/
theorem measureReal_crossing_mul_le (d k e n : ℕ) (p : I) :
    setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing (d + k) n) *
        setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing (k + e) n) *
        setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing n k) ≤
      setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing (d + k + e) n) := by
  set P := setBer((integerLattice (Fin 2)).edgeSet, p)
  let A := boxCrossing 0 ![0, 0] ![(d + k : ℤ), n]
  let B := boxCrossing 0 ![(d : ℤ), 0] ![(d + k + e : ℤ), n]
  let C := boxCrossing 1 ![(d : ℤ), 0] ![(d + k : ℤ), n]
  have hA : P.real A = P.real (crossing (d + k) n) :=
    measureReal_boxCrossing_zero (by simp) (by simp) p
  have hB : P.real B = P.real (crossing (k + e) n) :=
    measureReal_boxCrossing_zero (by simp [add_assoc]) (by simp) p
  have hC : P.real C = P.real (crossing n k) :=
    measureReal_boxCrossing_one (by simp) (by simp) p
  rw [← hA, ← hB, ← hC]
  have hAB := harris_fkg (measurableSet_boxCrossing 0 ![0, 0] ![(d + k : ℤ), n])
    (measurableSet_boxCrossing 0 ![(d : ℤ), 0] ![(d + k + e : ℤ), n])
    (isUpperSet_boxCrossing _ _ _) (isUpperSet_boxCrossing _ _ _)
    (u := (integerLattice (Fin 2)).edgeSet) p
  have hABC := harris_fkg ((measurableSet_boxCrossing 0 ![0, 0] ![(d + k : ℤ), n]).inter
    (measurableSet_boxCrossing 0 ![(d : ℤ), 0] ![(d + k + e : ℤ), n]))
    (measurableSet_boxCrossing 1 ![(d : ℤ), 0] ![(d + k : ℤ), n])
    ((isUpperSet_boxCrossing _ _ _).inter (isUpperSet_boxCrossing _ _ _))
    (isUpperSet_boxCrossing _ _ _) (u := (integerLattice (Fin 2)).edgeSet) p
  refine (mul_le_mul_of_nonneg_right hAB measureReal_nonneg).trans (hABC.trans
    (measureReal_mono ?_))
  rintro ω ⟨⟨⟨x₁, y₁, hx₁, hy₁, h₁⟩, ⟨x₂, y₂, hx₂, hy₂, h₂⟩⟩, ⟨z, w, hz, hw, h₃⟩⟩
  rw [crossing_eq_boxCrossing]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx₁ hy₁ hx₂ hy₂ hz hw
  obtain ⟨a, ha, h₁a, ha₁⟩ := h₁.exists_ge 0 (c := d) (by omega) (by omega)
  obtain ⟨b, hb, h₂b, hb₂⟩ := h₂.symm.exists_le 0 (c := d + k) (by omega) (by omega)
  have haz := connectedIn_of_boxCrossings (u := ![(d : ℤ), 0]) (v := ![(d + k : ℤ), n])
    (ha₁.mono subset_rfl fun a ha ↦ ?_) (by simpa using ha) (by simpa using hy₁) h₃
    (by simpa using hz) (by simpa using hw)
  have hbz := connectedIn_of_boxCrossings (u := ![(d : ℤ), 0]) (v := ![(d + k : ℤ), n])
    (hb₂.symm.mono subset_rfl fun a ha ↦ ?_) (by simpa using hx₂) (by simpa using hb) h₃
    (by simpa using hz) (by simpa using hw)
  · refine ⟨x₁, y₂, by simpa using hx₁, by simpa using hy₂,
      (h₁a.mono subset_rfl fun a ha ↦ ?_).trans
        (((haz.trans hbz.symm).mono subset_rfl fun a ha ↦ ?_).trans
          (h₂.mono subset_rfl fun a ha ↦ ?_))⟩ <;>
    simp only [SetLike.mem_coe, mem_Icc_two, Matrix.cons_val_zero, Matrix.cons_val_one] at ha ⊢ <;>
    push_cast <;> omega
  all_goals
    have ha' := ha.1
    have ha'' := ha.2
    simp only [SetLike.mem_coe, mem_Icc_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_ofPred_eq] at ha' ha'' ⊢
    omega

end TruthMines.Core.Probability.StatMech
