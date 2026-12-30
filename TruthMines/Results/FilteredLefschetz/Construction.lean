module

public import TruthMines.Results.FilteredLefschetz.Statement
import TruthMines.Results.FilteredLefschetz.Powers

/-! Constructing a homology page and recognizing square-zero. -/

@[expose] public section

namespace TruthMines.Results.FilteredLefschetz

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]


namespace Page

variable (P : Page A) (r : ℕ) (d : A →+ A)

/-- Subgroup of representatives closed under the induced differential. -/
def kerRep (j : ℤ) : AddSubgroup A where
  carrier := {x | x ∈ P.row j ∧ d x ∈ P.bd (j - r)}
  zero_mem' := ⟨(P.row _).zero_mem, by rw [map_zero]; exact (P.bd _).zero_mem⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨(P.row _).add_mem hx.1 hy.1, by rw [map_add]; exact (P.bd _).add_mem hx.2 hy.2⟩
  neg_mem' := by
    intro x hx
    exact ⟨(P.row _).neg_mem hx.1, by rw [map_neg]; exact (P.bd _).neg_mem hx.2⟩

/-- Saturate the new images by the old boundaries. -/
def imRep (j : ℤ) : AddSubgroup A where
  carrier := {x | ∃ y ∈ P.row (j + r), x - d y ∈ P.bd j}
  zero_mem' := by
    refine ⟨0, (P.row _).zero_mem, ?_⟩
    rw [map_zero, sub_zero]
    exact (P.bd _).zero_mem
  add_mem' := by
    rintro x x' ⟨y, hy, he⟩ ⟨z, hz, hf⟩
    refine ⟨y+z, (P.row _).add_mem hy hz, ?_⟩
    rw [map_add, show x + x' - (d y + d z) = x - d y + (x' - d z) by abel]
    exact (P.bd _).add_mem he hf
  neg_mem' := by
    rintro x ⟨y, hy, he⟩
    refine ⟨-y, (P.row _).neg_mem hy, ?_⟩
    rw [map_neg, show -x - -d y = -(x - d y) by abel]
    exact (P.bd _).neg_mem he

variable {P r d}

/-- The explicit subquotient for the homology of a compatible differential. -/
def homologyPage (h : Compatible P P r d) (hs : Square P r d) : Page A where
  row := P.kerRep r d
  bd := P.imRep r d
  L := P.L
  incl := by
    rintro j x ⟨y, hy, he⟩
    constructor
    · have hz : d y ∈ P.row j := P.rowAt (h.rows hy) (by omega)
      simpa only [sub_add_cancel] using (P.row j).add_mem (P.incl j he) hz
    · have hz := h.bounds he
      rw [map_sub] at hz
      exact P.addBack hz (P.bdAt (hs _ y hy) (by omega))
  raiseRow := by
    rintro j x ⟨hx, he⟩
    exact ⟨P.raiseRow hx, P.addBack (h.commute hx) (P.bdAt (P.raiseBd he) (by omega))⟩
  raiseBd := by
    rintro j x ⟨y, hy, he⟩
    refine ⟨P.L y, P.rowAt (P.raiseRow hy) (by omega), ?_⟩
    have hb := P.raiseBd he
    rw [map_sub] at hb
    have hc : d (P.L y) - P.L (d y) ∈ P.bd (j + 2) :=
      P.bdAt (h.commute hy) (by omega)
    rw [show P.L x - d (P.L y) = (P.L x - P.L (d y)) - (d (P.L y) - P.L (d y)) by abel]
    exact (P.bd _).sub_mem hb hc

end Page

namespace Next

variable {P Q R : Page A} {r : ℕ} {d : A →+ A}

theorem unique (h : Next P Q r d) (h' : Next P R r d) : Q = R := by
  have h₁ : Q.row = R.row := by
    funext j
    apply SetLike.ext
    intro x
    rw [h.cycles, h'.cycles]
  have h₂ : Q.bd = R.bd := by
    funext j
    apply SetLike.ext
    intro x
    rw [h.boundaries, h'.boundaries]
  have h₃ := h.op.trans h'.op.symm
  cases Q
  cases R
  dsimp only at h₁ h₂ h₃
  subst_vars
  rfl

theorem square (h : Next P Q r d) : Square P r d := by
  intro j x hx
  have he : d x ∈ Q.bd (j - r) := by
    apply (h.boundaries _ _).mpr
    refine ⟨x, P.rowAt hx (by omega), ?_⟩
    rw [sub_self]
    exact (P.bd _).zero_mem
  exact ((h.cycles _ _).mp (Q.incl _ he)).2

theorem construction (h : Compatible P P r d) :
    Square P r d ↔ ∃! Q, Next P Q r d := by
  constructor
  · intro hs
    have hn : Next P (Page.homologyPage h hs) r d :=
      ⟨rfl, h, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    exact ⟨_, hn, fun _ h' => h'.unique hn⟩
  · rintro ⟨Q, hq, _⟩
    exact hq.square

end Next

end TruthMines.Results.FilteredLefschetz
