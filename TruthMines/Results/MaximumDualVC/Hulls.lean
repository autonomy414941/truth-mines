module

public import TruthMines.Results.MaximumDualVC.Cubes
public import TruthMines.Results.MaximumDualVC.Maximum
public import TruthMines.Results.SharpDualVC.Parameters

/-!
# Cubes respecting a coordinate hull

After undoing the bit reversals, a hull is the interval of rows between
an intersection and a union. Its bottom vertex is present because forcing
is monotone. Each cube used below is allowed to vary only selected columns
that lie outside the intersection.
-/

@[expose] public section

namespace TruthMines.Results.MaximumDualVC.Cubical

open Finset Parity SharpDualVC

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
variable (v : Fin n → V) (d : ℕ) (O : Row n) (P : Finset (Row n))

/-- The positive columns forced by the rows of $P$, after undoing the orientation. -/
def lower : Row n := univ.filter fun i => ∀ r ∈ P, i ∈ orient O r

/-- All columns that are positive somewhere in $P$ after undoing the orientation. -/
def upper : Row n := univ.filter fun i => ∃ r ∈ P, i ∈ orient O r

@[simp] theorem mem_lower {i : Fin n} :
    i ∈ lower O P ↔ ∀ r ∈ P, i ∈ orient O r := by simp [lower]

@[simp] theorem mem_upper {i : Fin n} :
    i ∈ upper O P ↔ ∃ r ∈ P, i ∈ orient O r := by simp [upper]

/-- Every vertex belongs to the hull, with free directions drawn from the
selected columns of the top vertex. -/
structure Fits (R D : Row n) : Prop where
  inhabited : P.Nonempty
  row : R ∈ rows v d
  free : D ⊆ select v d R
  lo : lower O P ⊆ R
  hi : R ⊆ upper O P
  fixed : Disjoint D (lower O P)

def inside : Cell n → Prop
  | none => True
  | some (R, D) => Fits v d O P R D

variable {v d O P} {R D : Row n} {Q : Finset (Row n)}

private theorem unorient {r : Row n} (hr : r ∈ vectorClass v d O) :
    orient O r ∈ rows v d := by
  obtain ⟨R, hR, rfl⟩ := mem_image.mp hr
  have he : orient O (orient O R) = R := by
    ext i
    by_cases h : i ∈ O <;> simp [h]
  rwa [he]

theorem lower_fits (hp : P ⊆ vectorClass v d O) (hne : P.Nonempty) :
    Fits v d O P (lower O P) ∅ := by
  obtain ⟨r, hr⟩ := hne
  have hsub {r : Row n} (hr : r ∈ P) : lower O P ⊆ orient O r :=
    fun _ hi => (mem_lower ..).mp hi r hr
  have hrow (r : Row n) (hr : r ∈ P) : orient O r ∈ rows v d := unorient (hp hr)
  have hc : close v d (lower O P) = lower O P := by
    refine Subset.antisymm ?_ (subset_close ..)
    intro i hi
    apply (mem_lower ..).mpr
    intro t ht
    have h := close_mono v d (hsub ht) hi
    rwa [((mem_rows ..).mp (hrow t ht)).1] at h
  exact ⟨⟨r, hr⟩, row_of_closed_subset v d _ (hrow r hr) (hsub hr) hc,
    empty_subset _, Subset.rfl, fun _ hi => (mem_upper ..).mpr ⟨r, hr, hsub hr hi⟩,
    disjoint_empty_left _⟩

theorem Fits.directions (h : Fits v d O P R D) : D ⊆ R := h.free.trans (select_subset ..)

theorem Fits.card_le (h : Fits v d O P R D) : D.card ≤ d :=
  (card_le_card h.free).trans ((mem_rows ..).mp h.row).2

theorem Fits.mono (h : Fits v d O P R D) (hs : P ⊆ Q) : Fits v d O Q R D := by
  have hlo : lower O Q ⊆ lower O P := fun _ hi =>
    (mem_lower ..).mpr fun r hr => (mem_lower ..).mp hi r (hs hr)
  have hhi : upper O P ⊆ upper O Q := by
    intro i hi
    obtain ⟨r, hr, hr'⟩ := (mem_upper ..).mp hi
    exact (mem_upper ..).mpr ⟨r, hs hr, hr'⟩
  exact ⟨h.inhabited.mono hs, h.row, h.free, hlo.trans h.lo, h.hi.trans hhi,
    Disjoint.mono_right hlo h.fixed⟩

theorem Fits.top_inHull (h : Fits v d O P R D) :
    InHull (vectorClass v d O) P (orient O R) := by
  refine ⟨mem_image.mpr ⟨_, h.row, rfl⟩, h.inhabited, fun i => ?_⟩
  have hyes (hy : ∀ r ∈ P, i ∈ orient O r) : i ∈ R := h.lo ((mem_lower ..).mpr hy)
  have hno (hn : ∀ r ∈ P, i ∉ orient O r) : i ∉ R := by
    intro hi
    obtain ⟨r, hr, hr'⟩ := (mem_upper ..).mp (h.hi hi)
    exact hn r hr hr'
  by_cases ho : i ∈ O
  · simpa [ho] using And.intro hyes hno
  · simpa [ho] using And.intro hno hyes

theorem Fits.add_direction (h : Fits v d O P R D) {i : Fin n}
    (hi : i ∈ select v d R) (hn : i ∉ lower O P) : Fits v d O P R (insert i D) :=
  { h with
    free := insert_subset hi h.free
    fixed := disjoint_insert_left.mpr ⟨hn, h.fixed⟩ }

theorem Fits.top_face (h : Fits v d O P R D) (i : Fin n) : Fits v d O P R (D.erase i) :=
  { h with
    free := (erase_subset ..).trans h.free
    fixed := Disjoint.mono_left (erase_subset ..) h.fixed }

theorem Fits.bottom_face (h : Fits v d O P R D) {i : Fin n} (hi : i ∈ D) :
    Fits v d O P (R.erase i) (D.erase i) := by
  have he := erase_subset i R
  refine ⟨h.inhabited, erase_mem_rows v d R h.row (h.free hi), ?_, ?_, he.trans h.hi,
    Disjoint.mono_left (erase_subset ..) h.fixed⟩
  · intro j hj
    exact select_hereditary v d he (erase_subset_erase i h.directions hj)
      (h.free (mem_of_mem_erase hj))
  · intro j hj
    exact mem_erase.mpr ⟨fun hji => disjoint_left.mp h.fixed hi (hji ▸ hj), h.lo hj⟩

theorem inside_mono (hs : P ⊆ Q) (c : Cell n) : inside v d O P c → inside v d O Q c := by
  rcases c with _ | ⟨R, D⟩
  · exact id
  · exact fun h => Fits.mono h hs

theorem inside_stable (v : Fin n → V) (d : ℕ) (O : Row n) (P : Finset (Row n)) :
    Stable boundary (inside v d O P) := by
  rintro (_ | ⟨R, D⟩) h
  · rw [boundary_empty]
    exact On.zero _
  · change Fits v d O P R D at h
    change On _ (boundary (cube R D))
    rw [boundary_cube]
    apply On.add
    · split
      · exact On.cell trivial
      · exact On.zero _
    · exact On.sum fun i hi => On.add (On.cell (h.top_face i)) (On.cell (h.bottom_face hi))

end TruthMines.Results.MaximumDualVC.Cubical
