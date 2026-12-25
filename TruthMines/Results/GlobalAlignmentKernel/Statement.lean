module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Statements for Global Alignment Kernel PSD Characterization and Gaussian Counterexample

Core definitions of nonempty words, grid alignment paths, the true path-sum global alignment
kernel `globalAlignmentKernel`, geometric divisibility `geomTransform`, finite Gram-matrix PSD
`IsKernelPSD`, and the all-bandwidth four-word Gaussian witness, together with the headline claims.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Results.GlobalAlignmentKernel

/-- A nonempty word over an alphabet `α`, having positive length `predLen + 1`. -/
structure NonemptyWord (α : Type*) where
  predLen : ℕ
  letter : Fin (predLen + 1) → α

/-- The positive length of a nonempty word. -/
def NonemptyWord.len {α : Type*} (w : NonemptyWord α) : ℕ :=
  w.predLen + 1

/-- Constant word `x^{m+1}` of length `m + 1 ≥ 1`. -/
def constWord {α : Type*} (x : α) (m : ℕ) : NonemptyWord α :=
  ⟨m, fun _ ↦ x⟩

/-- Length-2 word `(a, b)`. -/
def pairWord {α : Type*} (a b : α) : NonemptyWord α :=
  ⟨1, fun i ↦ if i.val = 0 then a else b⟩

/-- A local kernel on `α` is a symmetric nonnegative real-valued function. -/
def IsLocalKernel {α : Type*} (k : α → α → ℝ) : Prop :=
  (∀ x y : α, k x y = k y x) ∧ (∀ x y : α, 0 ≤ k x y)

/-- Geometric-divisibility transform `h(x, y) = k(x, y) / (1 + k(x, y))`. -/
noncomputable def geomTransform {α : Type*} (k : α → α → ℝ) (x y : α) : ℝ :=
  k x y / (1 + k x y)

/-- A real symmetric kernel `K : β → β → ℝ` is positive semidefinite (PSD) if every finite Gram
matrix is positive semidefinite. -/
def IsKernelPSD {β : Type*} (K : β → β → ℝ) : Prop :=
  (∀ x y : β, K x y = K y x) ∧
  ∀ (N : ℕ) (x : Fin N → β) (c : Fin N → ℝ),
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * c j * K (x i) (x j)

/-! ### Alignment paths in the grid `Fin (m + 1) × Fin (n + 1)` -/

/-- Valid single alignment step: `(1, 0)`, `(0, 1)`, or `(1, 1)`. -/
def IsValidStep {m n : ℕ} (p q : Fin (m + 1) × Fin (n + 1)) : Prop :=
  (q.1.val = p.1.val + 1 ∧ q.2.val = p.2.val) ∨
  (q.1.val = p.1.val ∧ q.2.val = p.2.val + 1) ∨
  (q.1.val = p.1.val + 1 ∧ q.2.val = p.2.val + 1)

instance {m n : ℕ} (p q : Fin (m + 1) × Fin (n + 1)) : Decidable (IsValidStep p q) := by
  unfold IsValidStep
  infer_instance

/-- An explicit alignment path from `(0, 0)` to `(Fin.last m, Fin.last n)` using steps
`(1, 0)`, `(0, 1)`, `(1, 1)`. -/
@[ext]
structure AlignmentPath (m n : ℕ) where
  cells : List (Fin (m + 1) × Fin (n + 1))
  nonempty : cells ≠ []
  head_eq : cells.head nonempty = (0, 0)
  last_eq : cells.getLast nonempty = (Fin.last m, Fin.last n)
  chain_step : cells.IsChain IsValidStep

/-- Every alignment path visits each cell at most once (strictly increasing coordinate sum). -/
lemma AlignmentPath.cells_nodup {m n : ℕ} (π : AlignmentPath m n) : π.cells.Nodup := by
  have hrel : π.cells.Pairwise (fun p q ↦ p.1.val + p.2.val < q.1.val + q.2.val) := by
    have hlt : π.cells.IsChain (fun p q ↦ p.1.val + p.2.val < q.1.val + q.2.val) :=
      π.chain_step.imp fun _ _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    exact hlt.pairwise
  exact hrel.imp fun h heq ↦ by rw [heq] at h; omega

/-! ### Grid lifting and shrinking helpers for alignment paths -/

lemma list_map_attach_val {α : Type*} (l : List α) :
    l.attach.map Subtype.val = l := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp

/-- Lift a cell list into a grid with one extra row via `Fin.castSucc`. -/
def liftCellsLeft {m n : ℕ} (cs : List (Fin (m + 1) × Fin (n + 1))) :
    List (Fin (m + 2) × Fin (n + 1)) :=
  cs.map fun p ↦ (p.1.castSucc, p.2)

/-- Lift a cell list into a grid with one extra column via `Fin.castSucc`. -/
def liftCellsRight {m n : ℕ} (cs : List (Fin (m + 1) × Fin (n + 1))) :
    List (Fin (m + 1) × Fin (n + 2)) :=
  cs.map fun p ↦ (p.1, p.2.castSucc)

/-- Lift a cell list into a grid with one extra row and column via `Fin.castSucc`. -/
def liftCellsDiag {m n : ℕ} (cs : List (Fin (m + 1) × Fin (n + 1))) :
    List (Fin (m + 2) × Fin (n + 2)) :=
  cs.map fun p ↦ (p.1.castSucc, p.2.castSucc)

def shrinkLeft {m n : ℕ} (l : List (Fin (m + 2) × Fin (n + 1)))
    (hb : ∀ p ∈ l, p.1.val < m + 1) : List (Fin (m + 1) × Fin (n + 1)) :=
  l.attach.map fun ⟨p, hp⟩ ↦ (⟨p.1.val, hb p hp⟩, p.2)

def shrinkRight {m n : ℕ} (l : List (Fin (m + 1) × Fin (n + 2)))
    (hb : ∀ p ∈ l, p.2.val < n + 1) : List (Fin (m + 1) × Fin (n + 1)) :=
  l.attach.map fun ⟨p, hp⟩ ↦ (p.1, ⟨p.2.val, hb p hp⟩)

def shrinkDiag {m n : ℕ} (l : List (Fin (m + 2) × Fin (n + 2)))
    (hb1 : ∀ p ∈ l, p.1.val < m + 1) (hb2 : ∀ p ∈ l, p.2.val < n + 1) :
    List (Fin (m + 1) × Fin (n + 1)) :=
  l.attach.map fun ⟨p, hp⟩ ↦ (⟨p.1.val, hb1 p hp⟩, ⟨p.2.val, hb2 p hp⟩)

lemma shrinkLeft_ne_nil {m n : ℕ} {l : List (Fin (m + 2) × Fin (n + 1))}
    (hl : l ≠ []) (hb : ∀ p ∈ l, p.1.val < m + 1) : shrinkLeft l hb ≠ [] := by
  unfold shrinkLeft; simp [hl]

lemma shrinkRight_ne_nil {m n : ℕ} {l : List (Fin (m + 1) × Fin (n + 2))}
    (hl : l ≠ []) (hb : ∀ p ∈ l, p.2.val < n + 1) : shrinkRight l hb ≠ [] := by
  unfold shrinkRight; simp [hl]

lemma shrinkDiag_ne_nil {m n : ℕ} {l : List (Fin (m + 2) × Fin (n + 2))}
    (hl : l ≠ []) (hb1 : ∀ p ∈ l, p.1.val < m + 1) (hb2 : ∀ p ∈ l, p.2.val < n + 1) :
    shrinkDiag l hb1 hb2 ≠ [] := by
  unfold shrinkDiag; simp [hl]

lemma shrinkLeft_head {m n : ℕ} {l : List (Fin (m + 2) × Fin (n + 1))}
    (hl : l ≠ []) (hb : ∀ p ∈ l, p.1.val < m + 1) (h0 : l.head hl = (0, 0)) :
    (shrinkLeft l hb).head (shrinkLeft_ne_nil hl hb) = (0, 0) := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp only [List.head_cons] at h0
  subst h0
  rfl

lemma shrinkRight_head {m n : ℕ} {l : List (Fin (m + 1) × Fin (n + 2))}
    (hl : l ≠ []) (hb : ∀ p ∈ l, p.2.val < n + 1) (h0 : l.head hl = (0, 0)) :
    (shrinkRight l hb).head (shrinkRight_ne_nil hl hb) = (0, 0) := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp only [List.head_cons] at h0
  subst h0
  rfl

lemma shrinkDiag_head {m n : ℕ} {l : List (Fin (m + 2) × Fin (n + 2))}
    (hl : l ≠ []) (hb1 : ∀ p ∈ l, p.1.val < m + 1) (hb2 : ∀ p ∈ l, p.2.val < n + 1)
    (h0 : l.head hl = (0, 0)) :
    (shrinkDiag l hb1 hb2).head (shrinkDiag_ne_nil hl hb1 hb2) = (0, 0) := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp only [List.head_cons] at h0
  subst h0
  rfl

lemma shrinkLeft_getLast {m n : ℕ} {l : List (Fin (m + 2) × Fin (n + 1))}
    (hl : l ≠ []) (hb : ∀ p ∈ l, p.1.val < m + 1) :
    (shrinkLeft l hb).getLast (shrinkLeft_ne_nil hl hb) =
      (⟨(l.getLast hl).1.val, hb _ (List.getLast_mem hl)⟩, (l.getLast hl).2) := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · dsimp only
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [shrinkLeft, List.length_map, List.length_attach, List.getElem_map,
      List.getElem_attach]
  · dsimp only
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [shrinkLeft, List.length_map, List.length_attach, List.getElem_map,
      List.getElem_attach]

lemma shrinkRight_getLast {m n : ℕ} {l : List (Fin (m + 1) × Fin (n + 2))}
    (hl : l ≠ []) (hb : ∀ p ∈ l, p.2.val < n + 1) :
    (shrinkRight l hb).getLast (shrinkRight_ne_nil hl hb) =
      ((l.getLast hl).1, ⟨(l.getLast hl).2.val, hb _ (List.getLast_mem hl)⟩) := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · dsimp only
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [shrinkRight, List.length_map, List.length_attach, List.getElem_map,
      List.getElem_attach]
  · dsimp only
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [shrinkRight, List.length_map, List.length_attach, List.getElem_map,
      List.getElem_attach]

lemma shrinkDiag_getLast {m n : ℕ} {l : List (Fin (m + 2) × Fin (n + 2))}
    (hl : l ≠ []) (hb1 : ∀ p ∈ l, p.1.val < m + 1) (hb2 : ∀ p ∈ l, p.2.val < n + 1) :
    (shrinkDiag l hb1 hb2).getLast (shrinkDiag_ne_nil hl hb1 hb2) =
      (⟨(l.getLast hl).1.val, hb1 _ (List.getLast_mem hl)⟩,
       ⟨(l.getLast hl).2.val, hb2 _ (List.getLast_mem hl)⟩) := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · dsimp only
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [shrinkDiag, List.length_map, List.length_attach, List.getElem_map,
      List.getElem_attach]
  · dsimp only
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [shrinkDiag, List.length_map, List.length_attach, List.getElem_map,
      List.getElem_attach]

lemma shrinkLeft_isChain {m n : ℕ} {l : List (Fin (m + 2) × Fin (n + 1))}
    (hc : l.IsChain IsValidStep) (hb : ∀ p ∈ l, p.1.val < m + 1) :
    (shrinkLeft l hb).IsChain IsValidStep := by
  unfold shrinkLeft
  rw [List.isChain_map]
  have hch : l.attach.IsChain (fun p q ↦ IsValidStep p.1 q.1) := by
    rw [← List.isChain_map (f := Subtype.val), list_map_attach_val]
    exact hc
  exact hch.imp fun _ _ h ↦ h

lemma shrinkRight_isChain {m n : ℕ} {l : List (Fin (m + 1) × Fin (n + 2))}
    (hc : l.IsChain IsValidStep) (hb : ∀ p ∈ l, p.2.val < n + 1) :
    (shrinkRight l hb).IsChain IsValidStep := by
  unfold shrinkRight
  rw [List.isChain_map]
  have hch : l.attach.IsChain (fun p q ↦ IsValidStep p.1 q.1) := by
    rw [← List.isChain_map (f := Subtype.val), list_map_attach_val]
    exact hc
  exact hch.imp fun _ _ h ↦ h

lemma shrinkDiag_isChain {m n : ℕ} {l : List (Fin (m + 2) × Fin (n + 2))}
    (hc : l.IsChain IsValidStep)
    (hb1 : ∀ p ∈ l, p.1.val < m + 1) (hb2 : ∀ p ∈ l, p.2.val < n + 1) :
    (shrinkDiag l hb1 hb2).IsChain IsValidStep := by
  unfold shrinkDiag
  rw [List.isChain_map]
  have hch : l.attach.IsChain (fun p q ↦ IsValidStep p.1 q.1) := by
    rw [← List.isChain_map (f := Subtype.val), list_map_attach_val]
    exact hc
  exact hch.imp fun _ _ h ↦ h

lemma liftCellsLeft_shrinkLeft {m n : ℕ} {l : List (Fin (m + 2) × Fin (n + 1))}
    (hb : ∀ p ∈ l, p.1.val < m + 1) :
    liftCellsLeft (shrinkLeft l hb) = l := by
  refine List.ext_getElem (by simp [liftCellsLeft, shrinkLeft]) fun i hi1 hi2 ↦ ?_
  simp only [liftCellsLeft, shrinkLeft, List.getElem_map, List.getElem_attach]
  ext <;> rfl

lemma liftCellsRight_shrinkRight {m n : ℕ} {l : List (Fin (m + 1) × Fin (n + 2))}
    (hb : ∀ p ∈ l, p.2.val < n + 1) :
    liftCellsRight (shrinkRight l hb) = l := by
  refine List.ext_getElem (by simp [liftCellsRight, shrinkRight]) fun i hi1 hi2 ↦ ?_
  simp only [liftCellsRight, shrinkRight, List.getElem_map, List.getElem_attach]
  ext <;> rfl

lemma liftCellsDiag_shrinkDiag {m n : ℕ} {l : List (Fin (m + 2) × Fin (n + 2))}
    (hb1 : ∀ p ∈ l, p.1.val < m + 1) (hb2 : ∀ p ∈ l, p.2.val < n + 1) :
    liftCellsDiag (shrinkDiag l hb1 hb2) = l := by
  refine List.ext_getElem (by simp [liftCellsDiag, shrinkDiag]) fun i hi1 hi2 ↦ ?_
  simp only [liftCellsDiag, shrinkDiag, List.getElem_map, List.getElem_attach]
  ext <;> rfl

lemma shrinkLeft_eq_of_eq_lift {m n : ℕ} {l : List (Fin (m + 2) × Fin (n + 1))}
    {l' : List (Fin (m + 1) × Fin (n + 1))} (heq : l = liftCellsLeft l')
    (hb : ∀ p ∈ l, p.1.val < m + 1) :
    shrinkLeft l hb = l' := by
  subst heq
  refine List.ext_getElem (by simp [liftCellsLeft, shrinkLeft]) fun i hi1 hi2 ↦ ?_
  simp only [liftCellsLeft, shrinkLeft, List.getElem_map, List.getElem_attach]
  ext <;> rfl

lemma shrinkRight_eq_of_eq_lift {m n : ℕ} {l : List (Fin (m + 1) × Fin (n + 2))}
    {l' : List (Fin (m + 1) × Fin (n + 1))} (heq : l = liftCellsRight l')
    (hb : ∀ p ∈ l, p.2.val < n + 1) :
    shrinkRight l hb = l' := by
  subst heq
  refine List.ext_getElem (by simp [liftCellsRight, shrinkRight]) fun i hi1 hi2 ↦ ?_
  simp only [liftCellsRight, shrinkRight, List.getElem_map, List.getElem_attach]
  ext <;> rfl

lemma shrinkDiag_eq_of_eq_lift {m n : ℕ} {l : List (Fin (m + 2) × Fin (n + 2))}
    {l' : List (Fin (m + 1) × Fin (n + 1))} (heq : l = liftCellsDiag l')
    (hb1 : ∀ p ∈ l, p.1.val < m + 1) (hb2 : ∀ p ∈ l, p.2.val < n + 1) :
    shrinkDiag l hb1 hb2 = l' := by
  subst heq
  refine List.ext_getElem (by simp [liftCellsDiag, shrinkDiag]) fun i hi1 hi2 ↦ ?_
  simp only [liftCellsDiag, shrinkDiag, List.getElem_map, List.getElem_attach]
  ext <;> rfl

/-- Extend a path from `(0, 0)` to `(m, n)` by a step `(1, 0)` to `(m + 1, n)`. -/
def extendLeft {m n : ℕ} (π : AlignmentPath m n) : AlignmentPath (m + 1) n where
  cells := liftCellsLeft π.cells ++ [(Fin.last (m + 1), Fin.last n)]
  nonempty := by simp
  head_eq := by
    obtain ⟨a, t, h⟩ := List.exists_cons_of_ne_nil π.nonempty
    have ha : a = (0, 0) := by
      have := π.head_eq; simp [h] at this; exact this
    simp [liftCellsLeft, h, ha]
  last_eq := by simp
  chain_step := by
    have hmap : (liftCellsLeft π.cells).IsChain IsValidStep := by
      unfold liftCellsLeft
      rw [List.isChain_map]
      exact π.chain_step.imp fun _ _ h ↦ h
    refine List.IsChain.append hmap (List.isChain_singleton _) ?_
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have hne : liftCellsLeft π.cells ≠ [] := by simp [liftCellsLeft, π.nonempty]
    have hx_last : x = (liftCellsLeft π.cells).getLast hne := by
      rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hx
      exact hx.symm
    subst hx_last
    have hlast : (liftCellsLeft π.cells).getLast hne = ((Fin.last m).castSucc, Fin.last n) := by
      simp [liftCellsLeft, List.getLast_map, π.last_eq]
    rw [hlast]
    left
    simp

/-- Extend a path from `(0, 0)` to `(m, n)` by a step `(0, 1)` to `(m, n + 1)`. -/
def extendRight {m n : ℕ} (π : AlignmentPath m n) : AlignmentPath m (n + 1) where
  cells := liftCellsRight π.cells ++ [(Fin.last m, Fin.last (n + 1))]
  nonempty := by simp
  head_eq := by
    obtain ⟨a, t, h⟩ := List.exists_cons_of_ne_nil π.nonempty
    have ha : a = (0, 0) := by
      have := π.head_eq; simp [h] at this; exact this
    simp [liftCellsRight, h, ha]
  last_eq := by simp
  chain_step := by
    have hmap : (liftCellsRight π.cells).IsChain IsValidStep := by
      unfold liftCellsRight
      rw [List.isChain_map]
      exact π.chain_step.imp fun _ _ h ↦ h
    refine List.IsChain.append hmap (List.isChain_singleton _) ?_
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have hne : liftCellsRight π.cells ≠ [] := by simp [liftCellsRight, π.nonempty]
    have hx_last : x = (liftCellsRight π.cells).getLast hne := by
      rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hx
      exact hx.symm
    subst hx_last
    have hlast : (liftCellsRight π.cells).getLast hne = (Fin.last m, (Fin.last n).castSucc) := by
      simp [liftCellsRight, List.getLast_map, π.last_eq]
    rw [hlast]
    right; left
    simp

/-- Extend a path from `(0, 0)` to `(m, n)` by a step `(1, 1)` to `(m + 1, n + 1)`. -/
def extendDiag {m n : ℕ} (π : AlignmentPath m n) : AlignmentPath (m + 1) (n + 1) where
  cells := liftCellsDiag π.cells ++ [(Fin.last (m + 1), Fin.last (n + 1))]
  nonempty := by simp
  head_eq := by
    obtain ⟨a, t, h⟩ := List.exists_cons_of_ne_nil π.nonempty
    have ha : a = (0, 0) := by
      have := π.head_eq; simp [h] at this; exact this
    simp [liftCellsDiag, h, ha]
  last_eq := by simp
  chain_step := by
    have hmap : (liftCellsDiag π.cells).IsChain IsValidStep := by
      unfold liftCellsDiag
      rw [List.isChain_map]
      exact π.chain_step.imp fun _ _ h ↦ h
    refine List.IsChain.append hmap (List.isChain_singleton _) ?_
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have hne : liftCellsDiag π.cells ≠ [] := by simp [liftCellsDiag, π.nonempty]
    have hx_last : x = (liftCellsDiag π.cells).getLast hne := by
      rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hx
      exact hx.symm
    subst hx_last
    have hlast : (liftCellsDiag π.cells).getLast hne =
        ((Fin.last m).castSucc, (Fin.last n).castSucc) := by
      simp [liftCellsDiag, List.getLast_map, π.last_eq]
    rw [hlast]
    right; right
    simp

/-- Helper: every element of a valid chain ending at `z` has coordinates `≤ z`. -/
lemma chain_coord_le {m n : ℕ} :
    ∀ {l : List (Fin (m + 1) × Fin (n + 1))} (hl : l ≠ []), l.IsChain IsValidStep →
      ∀ {p : Fin (m + 1) × Fin (n + 1)}, p ∈ l →
      p.1.val ≤ (l.getLast hl).1.val ∧ p.2.val ≤ (l.getLast hl).2.val
  | [], hl, _, _, _ => (hl rfl).elim
  | [a], _, _, p, hp => by
    simp only [List.mem_singleton] at hp
    subst hp
    simp
  | a :: b :: t, _, hc, p, hp => by
    have hstep : IsValidStep a b := by
      rw [List.isChain_cons_cons] at hc
      exact hc.1
    have htail : (b :: t).IsChain IsValidStep := by
      rw [List.isChain_cons_cons] at hc
      exact hc.2
    have hlast_eq : (a :: b :: t).getLast (by simp) = (b :: t).getLast (by simp) := rfl
    rw [hlast_eq]
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hb := chain_coord_le (by simp) htail (List.mem_cons_self ..)
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · exact chain_coord_le (by simp) htail hp'

/-- Helper: decompose a non-singleton list as `init ++ [last]` and recover the final step. -/
lemma chain_dropLast_step {α : Type*} {R : α → α → Prop}
    {l : List α} (hlen : 2 ≤ l.length) (hc : l.IsChain R) :
    l.dropLast ≠ [] ∧ l.dropLast.IsChain R ∧
    R (l.dropLast.getLast (by
        intro h; have := congrArg List.length h; simp at this; omega))
      (l.getLast (by intro h; subst h; simp at hlen)) := by
  have hne : l ≠ [] := by intro h; subst h; simp at hlen
  have hdrop_ne : l.dropLast ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have heq : l = l.dropLast ++ [l.getLast hne] := (List.dropLast_append_getLast hne).symm
  rw [heq, List.isChain_append] at hc
  refine ⟨hdrop_ne, hc.1, ?_⟩
  have hmem1 : l.dropLast.getLast hdrop_ne ∈ l.dropLast.getLast? := by
    rw [List.getLast?_eq_some_getLast hdrop_ne]
    rfl
  exact hc.2.2 _ hmem1 _ rfl

/-- Helper: the head of `l.dropLast` agrees with the head of `l` when `l.dropLast ≠ []`. -/
lemma dropLast_head_eq {α : Type*} {l : List α} (hl : l ≠ []) (hdl : l.dropLast ≠ []) :
    l.dropLast.head hdl = l.head hl := by
  rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_dropLast]

/-- The unique alignment path on a `1 × 1` grid. -/
def AlignmentPath.singletonZero : AlignmentPath 0 0 where
  cells := [(0, 0)]
  nonempty := by simp
  head_eq := rfl
  last_eq := rfl
  chain_step := List.isChain_singleton _

/-- Equivalence `AlignmentPath 0 0 ≃ Unit`. -/
def alignmentPathZeroZeroEquiv : AlignmentPath 0 0 ≃ Unit where
  toFun _ := ()
  invFun _ := AlignmentPath.singletonZero
  left_inv π := by
    ext1
    have hnodup := π.cells_nodup
    have hlen : π.cells.length ≤ 1 := by
      have hsub : π.cells.toFinset ⊆ Finset.univ := Finset.subset_univ _
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnodup] at hcard
      simpa using hcard
    cases h : π.cells with
    | nil => exact (π.nonempty h).elim
    | cons a l =>
      cases l with
      | nil =>
        have ha : a = (0, 0) := by
          have := π.head_eq; simp [h] at this; exact this
        simp [AlignmentPath.singletonZero, ha]
      | cons b t =>
        simp [h] at hlen
  right_inv _ := rfl

/-- Equivalence `AlignmentPath (m + 1) 0 ≃ AlignmentPath m 0`. -/
def alignmentPathSuccZeroEquiv (m : ℕ) : AlignmentPath (m + 1) 0 ≃ AlignmentPath m 0 where
  toFun π :=
    have hlen2 : 2 ≤ π.cells.length := by
      cases h : π.cells with
      | nil => exact (π.nonempty h).elim
      | cons a l =>
        cases l with
        | nil =>
          have h1 := π.head_eq; have h2 := π.last_eq
          simp [h] at h1 h2
          have := congrArg (fun p : Fin (m + 2) × Fin 1 ↦ p.1.val) (h1.symm.trans h2)
          simp at this
        | cons _ _ => simp
    let hd := chain_dropLast_step hlen2 π.chain_step
    have hlast_drop : (π.cells.dropLast.getLast hd.1) = ((Fin.last m).castSucc, 0) := by
      have hstep := hd.2.2
      rw [π.last_eq] at hstep
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · ext
        · simp at h1 ⊢; omega
        · simp
      · simp at h2
      · simp at h2
    have hbound : ∀ p ∈ π.cells.dropLast, p.1.val < m + 1 := by
      intro p hp
      have hle := chain_coord_le hd.1 hd.2.1 hp
      rw [hlast_drop] at hle
      simp at hle
      omega
    { cells := shrinkLeft π.cells.dropLast hbound
      nonempty := shrinkLeft_ne_nil hd.1 hbound
      head_eq := shrinkLeft_head hd.1 hbound ((dropLast_head_eq π.nonempty hd.1).trans π.head_eq)
      last_eq := by
        rw [shrinkLeft_getLast hd.1 hbound]
        ext <;> simp [hlast_drop]
      chain_step := shrinkLeft_isChain hd.2.1 hbound }
  invFun := extendLeft
  left_inv π := by
    ext1
    dsimp only [extendLeft]
    rw [liftCellsLeft_shrinkLeft, ← π.last_eq]
    exact List.dropLast_append_getLast π.nonempty
  right_inv π := by
    ext1
    have hdrop : (extendLeft π).cells.dropLast = liftCellsLeft π.cells := by simp [extendLeft]
    dsimp only
    exact shrinkLeft_eq_of_eq_lift hdrop _

/-- Equivalence `AlignmentPath 0 (n + 1) ≃ AlignmentPath 0 n`. -/
def alignmentPathZeroSuccEquiv (n : ℕ) : AlignmentPath 0 (n + 1) ≃ AlignmentPath 0 n where
  toFun π :=
    have hlen2 : 2 ≤ π.cells.length := by
      cases h : π.cells with
      | nil => exact (π.nonempty h).elim
      | cons a l =>
        cases l with
        | nil =>
          have h1 := π.head_eq; have h2 := π.last_eq
          simp [h] at h1 h2
          have := congrArg (fun p : Fin 1 × Fin (n + 2) ↦ p.2.val) (h1.symm.trans h2)
          simp at this
        | cons _ _ => simp
    let hd := chain_dropLast_step hlen2 π.chain_step
    have hlast_drop : (π.cells.dropLast.getLast hd.1) = (0, (Fin.last n).castSucc) := by
      have hstep := hd.2.2
      rw [π.last_eq] at hstep
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp at h1
      · ext
        · simp
        · simp at h2 ⊢; omega
      · simp at h1
    have hbound : ∀ p ∈ π.cells.dropLast, p.2.val < n + 1 := by
      intro p hp
      have hle := chain_coord_le hd.1 hd.2.1 hp
      rw [hlast_drop] at hle
      simp at hle
      omega
    { cells := shrinkRight π.cells.dropLast hbound
      nonempty := shrinkRight_ne_nil hd.1 hbound
      head_eq := shrinkRight_head hd.1 hbound ((dropLast_head_eq π.nonempty hd.1).trans π.head_eq)
      last_eq := by
        rw [shrinkRight_getLast hd.1 hbound]
        ext <;> simp [hlast_drop]
      chain_step := shrinkRight_isChain hd.2.1 hbound }
  invFun := extendRight
  left_inv π := by
    ext1
    dsimp only [extendRight]
    rw [liftCellsRight_shrinkRight, ← π.last_eq]
    exact List.dropLast_append_getLast π.nonempty
  right_inv π := by
    ext1
    have hdrop : (extendRight π).cells.dropLast = liftCellsRight π.cells := by simp [extendRight]
    dsimp only
    exact shrinkRight_eq_of_eq_lift hdrop _

/-- Three-way partition of `AlignmentPath (m + 1) (n + 1)` by its final step `(1,0), (0,1), (1,1)`. -/
def alignmentPathSuccSuccEquiv (m n : ℕ) :
    AlignmentPath (m + 1) (n + 1) ≃
      AlignmentPath m (n + 1) ⊕ AlignmentPath (m + 1) n ⊕ AlignmentPath m n where
  toFun π :=
    have hlen2 : 2 ≤ π.cells.length := by
      cases h : π.cells with
      | nil => exact (π.nonempty h).elim
      | cons a l =>
        cases l with
        | nil =>
          have h1 := π.head_eq; have h2 := π.last_eq
          simp [h] at h1 h2
          have := congrArg (fun p : Fin (m + 2) × Fin (n + 2) ↦ p.1.val) (h1.symm.trans h2)
          simp at this
        | cons _ _ => simp
    let hd := chain_dropLast_step hlen2 π.chain_step
    if h1 : (π.cells.dropLast.getLast hd.1).1.val = m ∧
            (π.cells.dropLast.getLast hd.1).2.val = n + 1 then
      have hbound : ∀ p ∈ π.cells.dropLast, p.1.val < m + 1 := by
        intro p hp
        have hle := (chain_coord_le hd.1 hd.2.1 hp).1
        omega
      Sum.inl
        { cells := shrinkLeft π.cells.dropLast hbound
          nonempty := shrinkLeft_ne_nil hd.1 hbound
          head_eq := shrinkLeft_head hd.1 hbound ((dropLast_head_eq π.nonempty hd.1).trans π.head_eq)
          last_eq := by
            rw [shrinkLeft_getLast hd.1 hbound]
            ext <;> simp [h1.1, h1.2]
          chain_step := shrinkLeft_isChain hd.2.1 hbound }
    else if h2 : (π.cells.dropLast.getLast hd.1).1.val = m + 1 ∧
                 (π.cells.dropLast.getLast hd.1).2.val = n then
      have hbound : ∀ p ∈ π.cells.dropLast, p.2.val < n + 1 := by
        intro p hp
        have hle := (chain_coord_le hd.1 hd.2.1 hp).2
        omega
      Sum.inr (Sum.inl
        { cells := shrinkRight π.cells.dropLast hbound
          nonempty := shrinkRight_ne_nil hd.1 hbound
          head_eq := shrinkRight_head hd.1 hbound ((dropLast_head_eq π.nonempty hd.1).trans π.head_eq)
          last_eq := by
            rw [shrinkRight_getLast hd.1 hbound]
            ext <;> simp [h2.1, h2.2]
          chain_step := shrinkRight_isChain hd.2.1 hbound })
    else
      have h3 : (π.cells.dropLast.getLast hd.1).1.val = m ∧
                (π.cells.dropLast.getLast hd.1).2.val = n := by
        have hstep := hd.2.2
        rw [π.last_eq] at hstep
        unfold IsValidStep at hstep
        simp only [Fin.val_last] at hstep
        rcases hstep with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact (h1 ⟨by omega, by omega⟩).elim
        · exact (h2 ⟨by omega, by omega⟩).elim
        · exact ⟨by omega, by omega⟩
      have hbound1 : ∀ p ∈ π.cells.dropLast, p.1.val < m + 1 := by
        intro p hp
        have hle := (chain_coord_le hd.1 hd.2.1 hp).1
        omega
      have hbound2 : ∀ p ∈ π.cells.dropLast, p.2.val < n + 1 := by
        intro p hp
        have hle := (chain_coord_le hd.1 hd.2.1 hp).2
        omega
      Sum.inr (Sum.inr
        { cells := shrinkDiag π.cells.dropLast hbound1 hbound2
          nonempty := shrinkDiag_ne_nil hd.1 hbound1 hbound2
          head_eq := shrinkDiag_head hd.1 hbound1 hbound2
            ((dropLast_head_eq π.nonempty hd.1).trans π.head_eq)
          last_eq := by
            rw [shrinkDiag_getLast hd.1 hbound1 hbound2]
            ext <;> simp [h3.1, h3.2]
          chain_step := shrinkDiag_isChain hd.2.1 hbound1 hbound2 })
  invFun s :=
    match s with
    | Sum.inl π => extendLeft π
    | Sum.inr (Sum.inl π) => extendRight π
    | Sum.inr (Sum.inr π) => extendDiag π
  left_inv π := by
    dsimp only
    split_ifs with h1 h2
    · ext1
      dsimp only [extendLeft]
      rw [liftCellsLeft_shrinkLeft, ← π.last_eq]
      exact List.dropLast_append_getLast π.nonempty
    · ext1
      dsimp only [extendRight]
      rw [liftCellsRight_shrinkRight, ← π.last_eq]
      exact List.dropLast_append_getLast π.nonempty
    · ext1
      dsimp only [extendDiag]
      rw [liftCellsDiag_shrinkDiag, ← π.last_eq]
      exact List.dropLast_append_getLast π.nonempty
  right_inv s := by
    rcases s with π | (π | π)
    · have hdrop : (extendLeft π).cells.dropLast = liftCellsLeft π.cells := by simp [extendLeft]
      have hne : (extendLeft π).cells.dropLast ≠ [] := by simp [hdrop, liftCellsLeft, π.nonempty]
      have hprev : (extendLeft π).cells.dropLast.getLast hne =
          ((Fin.last m).castSucc, Fin.last (n + 1)) := by
        simp [hdrop, liftCellsLeft, List.getLast_map, π.last_eq]
      have hcond1 : ((extendLeft π).cells.dropLast.getLast hne).1.val = m ∧
          ((extendLeft π).cells.dropLast.getLast hne).2.val = n + 1 := by
        rw [hprev]; simp
      dsimp only
      rw [dite_eq_left hcond1]
      congr 1; ext1
      dsimp only
      exact shrinkLeft_eq_of_eq_lift hdrop _
    · have hdrop : (extendRight π).cells.dropLast = liftCellsRight π.cells := by simp [extendRight]
      have hne : (extendRight π).cells.dropLast ≠ [] := by simp [hdrop, liftCellsRight, π.nonempty]
      have hprev : (extendRight π).cells.dropLast.getLast hne =
          (Fin.last (m + 1), (Fin.last n).castSucc) := by
        simp [hdrop, liftCellsRight, List.getLast_map, π.last_eq]
      have hcond1 : ¬ (((extendRight π).cells.dropLast.getLast hne).1.val = m ∧
          ((extendRight π).cells.dropLast.getLast hne).2.val = n + 1) := by
        rw [hprev]; simp
      have hcond2 : ((extendRight π).cells.dropLast.getLast hne).1.val = m + 1 ∧
          ((extendRight π).cells.dropLast.getLast hne).2.val = n := by
        rw [hprev]; simp
      dsimp only
      rw [dite_eq_right hcond1, dite_eq_left hcond2]
      congr 2; ext1
      dsimp only
      exact shrinkRight_eq_of_eq_lift hdrop _
    · have hdrop : (extendDiag π).cells.dropLast = liftCellsDiag π.cells := by simp [extendDiag]
      have hne : (extendDiag π).cells.dropLast ≠ [] := by simp [hdrop, liftCellsDiag, π.nonempty]
      have hprev : (extendDiag π).cells.dropLast.getLast hne =
          ((Fin.last m).castSucc, (Fin.last n).castSucc) := by
        simp [hdrop, liftCellsDiag, List.getLast_map, π.last_eq]
      have hcond1 : ¬ (((extendDiag π).cells.dropLast.getLast hne).1.val = m ∧
          ((extendDiag π).cells.dropLast.getLast hne).2.val = n + 1) := by
        rw [hprev]; simp
      have hcond2 : ¬ (((extendDiag π).cells.dropLast.getLast hne).1.val = m + 1 ∧
          ((extendDiag π).cells.dropLast.getLast hne).2.val = n) := by
        rw [hprev]; simp
      dsimp only
      rw [dite_eq_right hcond1, dite_eq_right hcond2]
      congr 2; ext1
      dsimp only
      exact shrinkDiag_eq_of_eq_lift hdrop _ _

/-- `AlignmentPath m n` is canonically finite, constructed inductively from the 3-way partition. -/
def mkFintypeAlignmentPath : ∀ m n : ℕ, Fintype (AlignmentPath m n)
  | 0, 0 => Fintype.ofEquiv Unit alignmentPathZeroZeroEquiv.symm
  | m + 1, 0 =>
    letI := mkFintypeAlignmentPath m 0
    Fintype.ofEquiv (AlignmentPath m 0) (alignmentPathSuccZeroEquiv m).symm
  | 0, n + 1 =>
    letI := mkFintypeAlignmentPath 0 n
    Fintype.ofEquiv (AlignmentPath 0 n) (alignmentPathZeroSuccEquiv n).symm
  | m + 1, n + 1 =>
    letI := mkFintypeAlignmentPath m (n + 1)
    letI := mkFintypeAlignmentPath (m + 1) n
    letI := mkFintypeAlignmentPath m n
    Fintype.ofEquiv (AlignmentPath m (n + 1) ⊕ AlignmentPath (m + 1) n ⊕ AlignmentPath m n)
      (alignmentPathSuccSuccEquiv m n).symm

instance (m n : ℕ) : Fintype (AlignmentPath m n) := mkFintypeAlignmentPath m n

/-! ### Path weight, true global alignment kernel, symmetry, and DP recurrence -/

/-- Product of `k(u_i, v_j)` over all cells `(i, j)` visited by `π`, each cell counted once. -/
def pathWeight {α : Type*} (k : α → α → ℝ) {m n : ℕ}
    (u : Fin (m + 1) → α) (v : Fin (n + 1) → α) (π : AlignmentPath m n) : ℝ :=
  (π.cells.map (fun cell ↦ k (u cell.1) (v cell.2))).prod

/-- True global alignment kernel `K(u, v) = ∑_π ∏_{(i,j) ∈ π} k(u_i, v_j)` on nonempty words. -/
noncomputable def globalAlignmentKernel {α : Type*} (k : α → α → ℝ)
    (u v : NonemptyWord α) : ℝ :=
  ∑ π : AlignmentPath u.predLen v.predLen, pathWeight k u.letter v.letter π

/-- Squared-Euclidean Gaussian local kernel `k_γ(x, y) = exp(-(x - y)^2 / (2 * γ))`. -/
noncomputable def gaussianKernel (γ : ℝ) (x y : ℝ) : ℝ :=
  Real.exp (-((x - y) ^ 2) / (2 * γ))

/-- Exact bandwidth scaling factor `s(γ) = sqrt(2 * γ * log(16 / 15))` that maps `k_γ` on scaled
integer coordinates to `(15 / 16)^((a - b)^2)`. -/
noncomputable def witnessScale (γ : ℝ) : ℝ :=
  Real.sqrt (2 * γ * Real.log (16 / 15))

/-- The four length-2 witness words `w_i = (s(γ) * i, s(γ) * (i + 5))` for `i = 0, 1, 2, 3`. -/
noncomputable def gaussianWitnessWord (γ : ℝ) (i : Fin 4) : NonemptyWord ℝ :=
  pairWord (witnessScale γ * (i.val : ℝ)) (witnessScale γ * ((i.val : ℝ) + 5))

/-- Third-difference weight vector `v = (1, -3, 3, -1)`. -/
def gaussianWitnessWeight : Fin 4 → ℝ
  | 0 => 1
  | 1 => -3
  | 2 => 3
  | 3 => -1

/-- Bundled PSD characterization of the Global Alignment Kernel and all-positive-bandwidth
four-word Gaussian counterexample. -/
def Claim.globalAlignmentKernelPSDCharacterization_proved : Prop :=
  (∀ (α : Type) (k : α → α → ℝ), IsLocalKernel k →
    (IsKernelPSD (globalAlignmentKernel k) ↔
      IsKernelPSD (fun p q : α × ℕ ↦
        globalAlignmentKernel k (constWord p.1 p.2) (constWord q.1 q.2))) ∧
    (IsKernelPSD (fun p q : α × ℕ ↦
        globalAlignmentKernel k (constWord p.1 p.2) (constWord q.1 q.2)) ↔
      IsKernelPSD (geomTransform k))) ∧
  (∀ γ : ℝ, 0 < γ →
    (-21 / 1000 : ℝ) <
      (∑ i : Fin 4, ∑ j : Fin 4,
        gaussianWitnessWeight i * gaussianWitnessWeight j *
          globalAlignmentKernel (gaussianKernel γ)
            (gaussianWitnessWord γ i) (gaussianWitnessWord γ j)) ∧
    (∑ i : Fin 4, ∑ j : Fin 4,
      gaussianWitnessWeight i * gaussianWitnessWeight j *
        globalAlignmentKernel (gaussianKernel γ)
          (gaussianWitnessWord γ i) (gaussianWitnessWord γ j)) < (-1 / 50 : ℝ) ∧
    ¬ IsKernelPSD (globalAlignmentKernel (gaussianKernel γ)) ∧
    (∀ i j : Fin 4, i ≠ j →
      (globalAlignmentKernel (gaussianKernel γ)
          (gaussianWitnessWord γ i) (gaussianWitnessWord γ j)) ^ 2 <
        globalAlignmentKernel (gaussianKernel γ)
          (gaussianWitnessWord γ i) (gaussianWitnessWord γ i) *
        globalAlignmentKernel (gaussianKernel γ)
          (gaussianWitnessWord γ j) (gaussianWitnessWord γ j)))

universe u

/-- Complete three-way PSD equivalence for the global alignment kernel on arbitrary alphabets
`α : Type u` and symmetric nonnegative local kernels `k`. -/
def Claim.globalAlignmentKernel_psd_equiv : Prop :=
  ∀ {α : Type u} {k : α → α → ℝ}, IsLocalKernel k →
    (IsKernelPSD (globalAlignmentKernel k) ↔
      IsKernelPSD (fun p q : α × ℕ ↦
        globalAlignmentKernel k (constWord p.1 p.2) (constWord q.1 q.2))) ∧
    (IsKernelPSD (fun p q : α × ℕ ↦
        globalAlignmentKernel k (constWord p.1 p.2) (constWord q.1 q.2)) ↔
      IsKernelPSD (geomTransform k))

/-- Direct equivalence between PSD of the global alignment kernel on all nonempty words and
geometric divisibility (`IsKernelPSD (geomTransform k)`). -/
def Claim.isKernelPSD_globalAlignmentKernel_iff_geomTransform : Prop :=
  ∀ {α : Type u} {k : α → α → ℝ}, IsLocalKernel k →
    (IsKernelPSD (globalAlignmentKernel k) ↔ IsKernelPSD (geomTransform k))

end TruthMines.Results.GlobalAlignmentKernel
