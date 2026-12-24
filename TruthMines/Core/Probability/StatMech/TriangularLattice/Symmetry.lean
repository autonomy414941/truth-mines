module

public import TruthMines.Core.Probability.StatMech.CorrelationInequalities
public import TruthMines.Core.Probability.StatMech.TriangularLattice.Crossings

/-!
# Site percolation on the triangular lattice: symmetries and self-duality

Site percolation with parameter `p` on the triangular lattice is the random set `setBer(univ, p)` of
open sites. The file collects the lattice symmetries which are used below, their action on open
paths, and the self-duality at `p = 1 / 2`: a rhombus is crossed with probability `1 / 2`
(`measureReal_crossingH_rhombus`).

Reference: H. Kesten, *Percolation theory for mathematicians*, Birkhäuser, 1982, Section 3.4.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open MeasureTheory ProbabilityTheory unitInterval

/-! ## Automorphisms -/

/-- The translation of the lattice by `u`. -/
def translation (u : ℤ × ℤ) : triangular ≃g triangular where
  toFun x := (x.1 + u.1, x.2 + u.2)
  invFun x := (x.1 - u.1, x.2 - u.2)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, triangular_adj]
    constructor <;> rintro (h | h | h | h | h | h) <;> omega

/-- The point reflection `x ↦ u - x`. -/
def pointReflection (u : ℤ × ℤ) : triangular ≃g triangular where
  toFun x := (u.1 - x.1, u.2 - x.2)
  invFun x := (u.1 - x.1, u.2 - x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, triangular_adj]
    constructor <;> rintro (h | h | h | h | h | h) <;> omega

/-- The reflection which exchanges the coordinates. -/
def diagonalReflection : triangular ≃g triangular where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, triangular_adj]
    constructor <;> rintro (h | h | h | h | h | h) <;> omega

/-- The reflection in the line `a = n`. -/
def columnReflection (n : ℤ) : triangular ≃g triangular where
  toFun x := (2 * n - x.1, x.2 - x.1 + n)
  invFun x := (2 * n - x.1, x.2 - x.1 + n)
  left_inv x := by ext <;> simp only <;> ring
  right_inv x := by ext <;> simp only <;> ring
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, triangular_adj]
    constructor <;> rintro (h | h | h | h | h | h) <;> omega

/-- The reflection `(a, b) ↦ (a, a - b + m)`, which preserves the lines `a = const`. -/
def verticalReflection (m : ℤ) : triangular ≃g triangular where
  toFun x := (x.1, x.1 - x.2 + m)
  invFun x := (x.1, x.1 - x.2 + m)
  left_inv x := Prod.ext rfl (by simp only; ring)
  right_inv x := Prod.ext rfl (by simp only; ring)
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, triangular_adj]
    constructor <;> rintro (h | h | h | h | h | h) <;> omega

section

variable (u x : ℤ × ℤ) (n : ℤ)

@[simp] theorem translation_apply : translation u x = (x.1 + u.1, x.2 + u.2) := rfl
@[simp] theorem pointReflection_apply : pointReflection u x = (u.1 - x.1, u.2 - x.2) := rfl
@[simp] theorem diagonalReflection_apply : diagonalReflection x = (x.2, x.1) := rfl
@[simp] theorem columnReflection_apply :
    columnReflection n x = (2 * n - x.1, x.2 - x.1 + n) := rfl
@[simp] theorem verticalReflection_apply : verticalReflection n x = (x.1, x.1 - x.2 + n) := rfl

end

/-- An automorphism maps paths to paths. -/
theorem Joined.map {S T : Set (ℤ × ℤ)} {x y : ℤ × ℤ} (φ : triangular ≃g triangular)
    (h : Joined S x y) (hS : ∀ z ∈ S, φ z ∈ T) : Joined T (φ x) (φ y) := by
  obtain ⟨hx, h⟩ := connectedIn_iff.1 h
  exact connectedIn_iff.2 ⟨hS x hx, h.lift φ fun a b hab ↦ ⟨openGraph_adj.2
    ⟨φ.map_adj_iff.2 (openGraph_adj.1 hab.1).1, trivial⟩, hS b hab.2⟩⟩

/-! ## Local events -/

section

variable {A B : Set (Set (ℤ × ℤ))} {S T : Set (ℤ × ℤ)} {p : I}

theorem dependsOn_of_inter (h : ∀ ω, ω ∈ A ↔ S ∩ ω ∈ A) : DependsOn (coordEvent A) S :=
  dependsOn_coordEvent_iff.2 fun ω ω' H ↦ by
    rw [h ω, h ω', show S ∩ ω = S ∩ ω' from Set.ext fun i ↦ and_congr_right (H i)]

theorem measurableSet_of_finite (hS : S.Finite) (h : DependsOn (coordEvent A) S) :
    MeasurableSet A :=
  measurableSet_of_dependsOn (F := hS.toFinset) (by simpa using h)

theorem measureReal_inter_of_disjoint (hS : S.Finite) (hT : T.Finite)
    (hA : DependsOn (coordEvent A) S) (hB : DependsOn (coordEvent B) T) (h : Disjoint S T) :
    setBer(Set.univ, p).real (A ∩ B) =
      setBer(Set.univ, p).real A * setBer(Set.univ, p).real B :=
  measureReal_inter_of_dependsOn (E := hS.toFinset) (F := hT.toFinset) (by simpa using hA)
    (by simpa using hB) (by simpa using h) p

theorem finite_box (u v : ℤ × ℤ) : (Set.Icc u v).Finite := Set.finite_Icc u v

/-- The law of site percolation is invariant under automorphisms. -/
theorem measureReal_preimage (φ : triangular ≃g triangular) (hA : MeasurableSet A) :
    setBer(Set.univ, p).real {ω | φ ⁻¹' ω ∈ A} = setBer(Set.univ, p).real A := by
  rw [measureReal_def, setBernoulli_preimage_of_injective φ.injective (v := Set.univ) (by simp) hA,
    measureReal_def]

theorem measurableSet_preimage (φ : triangular ≃g triangular) (hA : MeasurableSet A) :
    MeasurableSet {ω | φ ⁻¹' ω ∈ A} := by
  have h : Measurable fun ω : Set (ℤ × ℤ) ↦ φ ⁻¹' ω :=
    measurable_set_iff.2 fun x ↦ measurable_set_mem (φ x)
  exact h hA

/-- At `p = 1 / 2` the open and the closed sites have the same law. -/
theorem measureReal_compl_mem (hp : (p : ℝ) = 1 / 2) (hA : MeasurableSet A) :
    setBer(Set.univ, p).real {ω | ωᶜ ∈ A} = setBer(Set.univ, p).real A := by
  rw [measureReal_def, setBernoulli_univ_compl hA, measureReal_def,
    show σ p = p from Subtype.ext (by rw [coe_symm_eq, hp]; norm_num)]

end

/-! ## Crossing events -/

section

variable {u v : ℤ × ℤ} {p : I}

theorem dependsOn_crossingH (u v : ℤ × ℤ) :
    DependsOn (coordEvent (crossingH u v)) (Set.Icc u v) :=
  dependsOn_of_inter fun ω ↦ by simp only [crossingH, Set.mem_ofPred_eq, ← Set.inter_assoc,
    Set.inter_self]

theorem dependsOn_crossingV (u v : ℤ × ℤ) :
    DependsOn (coordEvent (crossingV u v)) (Set.Icc u v) :=
  dependsOn_of_inter fun ω ↦ by simp only [crossingV, Set.mem_ofPred_eq, ← Set.inter_assoc,
    Set.inter_self]

theorem measurableSet_crossingH (u v : ℤ × ℤ) : MeasurableSet (crossingH u v) :=
  measurableSet_of_finite (finite_box u v) (dependsOn_crossingH u v)

theorem measurableSet_crossingV (u v : ℤ × ℤ) : MeasurableSet (crossingV u v) :=
  measurableSet_of_finite (finite_box u v) (dependsOn_crossingV u v)

theorem isUpperSet_crossingH (u v : ℤ × ℤ) : IsUpperSet (crossingH u v) :=
  fun _ _ h ⟨x, y, hx, hy, h'⟩ ↦
    ⟨x, y, hx, hy, h'.mono subset_rfl (Set.inter_subset_inter_right _ h)⟩

/-- Exchanging the coordinates turns horizontal crossings into vertical ones. -/
theorem mem_crossingV_swap {ω : Set (ℤ × ℤ)} :
    diagonalReflection ⁻¹' ω ∈ crossingH (u.2, u.1) (v.2, v.1) ↔ ω ∈ crossingV u v := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    exact ⟨_, _, hx, hy, h.map diagonalReflection fun z ⟨hz, hz'⟩ ↦
      ⟨mem_box.2 (by have := mem_box.1 hz; simp only [diagonalReflection_apply]; omega), hz'⟩⟩
  · rintro ⟨x, y, hx, hy, h⟩
    exact ⟨_, _, hx, hy, h.map diagonalReflection fun z ⟨hz, hz'⟩ ↦
      ⟨mem_box.2 (by have := mem_box.1 hz; simp only [diagonalReflection_apply]; omega), hz'⟩⟩

theorem measureReal_crossingV (u v : ℤ × ℤ) : setBer(Set.univ, p).real (crossingV u v) =
    setBer(Set.univ, p).real (crossingH (u.2, u.1) (v.2, v.1)) := by
  rw [← measureReal_preimage diagonalReflection (measurableSet_crossingH _ _)]
  exact congrArg _ (Set.ext fun ω ↦ mem_crossingV_swap.symm)

theorem measureReal_crossingV_translation (u v w : ℤ × ℤ) :
    setBer(Set.univ, p).real (crossingV (translation w u) (translation w v)) =
      setBer(Set.univ, p).real (crossingV u v) := by
  rw [← measureReal_preimage (translation w) (measurableSet_crossingV u v)]
  refine congrArg _ (Set.ext fun ω ↦ ⟨?_, ?_⟩)
  · rintro ⟨x, y, hx, hy, h⟩
    refine ⟨translation (-w.1, -w.2) x, translation (-w.1, -w.2) y, ?_, ?_,
      h.map (translation (-w.1, -w.2)) fun z ⟨hz, hz'⟩ ↦ ⟨mem_box.2 ?_, ?_⟩⟩
    · simp [hx]
    · simp [hy]
    · have := mem_box.1 hz
      simp only [translation_apply] at this ⊢
      omega
    · simpa using hz'
  · rintro ⟨x, y, hx, hy, h⟩
    refine ⟨translation w x, translation w y, ?_, ?_, h.map _ fun z ⟨hz, hz'⟩ ↦
      ⟨mem_box.2 ?_, hz'⟩⟩
    · simp [hx]
    · simp [hy]
    · have := mem_box.1 hz
      simp only [translation_apply] at this ⊢
      omega

/-- **Self-duality.** The crossing probabilities of a parallelogram in the two directions add up to
one at `p = 1 / 2`. -/
theorem measureReal_crossingH_add_crossingV (hp : (p : ℝ) = 1 / 2) (hu : u ≤ v) :
    setBer(Set.univ, p).real (crossingH u v) + setBer(Set.univ, p).real (crossingV u v) = 1 := by
  rw [← measureReal_compl_mem hp (measurableSet_crossingV u v)]
  have h : {ω : Set (ℤ × ℤ) | ωᶜ ∈ crossingV u v} = (crossingH u v)ᶜ := Set.ext fun ω ↦
    ⟨fun h h' ↦ not_crossingV_compl (a₀ := u.1) (b₀ := u.2) (a₁ := v.1) (b₁ := v.2) h' h,
      fun h ↦ (crossingH_or_crossingV_compl hu.1 hu.2 ω).resolve_left h⟩
  rw [h, probReal_compl_eq_one_sub (measurableSet_crossingH u v)]
  ring

/-- At `p = 1 / 2` a rhombus is crossed with probability `1 / 2`. -/
theorem measureReal_crossingH_rhombus (hp : (p : ℝ) = 1 / 2) {n : ℤ} (hn : 0 ≤ n) :
    setBer(Set.univ, p).real (crossingH (0, 0) (n, n)) = 1 / 2 := by
  have h := measureReal_crossingH_add_crossingV (u := (0, 0)) (v := (n, n)) hp ⟨hn, hn⟩
  rw [measureReal_crossingV] at h
  linarith

end

end TruthMines.Core.Probability.StatMech.TriangularLattice
