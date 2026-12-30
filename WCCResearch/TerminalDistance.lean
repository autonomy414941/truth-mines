module
public import WCCResearch.TraceBudget

/-!
# Proper-time gaps between terminal regions

The space of events has a bounded nonnegative time separation. Only
the reverse triangle inequality in strict chronological order is used.
The compactness of the terminal families is a separate input.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Flow

/-- Time separation on a bounded-height part of the future development. -/
structure TimeBound (X : Type*) where
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  upper : ∃ H : ℝ, ∀ x y, d x y ≤ H
  concat : ∀ x y z, 0 < d x y → 0 < d y z → d x y + d y z ≤ d x z

namespace TimeBound

variable {X : Type*} (T : TimeBound X) {P Q R : Set X}

def remaining (P : Set X) (x : X) : ℝ := sSup (T.d x '' P)

def gap (P Q : Set X) : ℝ := sInf (T.remaining Q '' P)

theorem dist_bdd (P : Set X) (x : X) : BddAbove (T.d x '' P) := by
  obtain ⟨H, hH⟩ := T.upper
  exact ⟨H, by rintro _ ⟨y,_,rfl⟩; exact hH _ _⟩

theorem le_remaining {y : X} (hy : y ∈ P) (x : X) :
    T.d x y ≤ T.remaining P x :=
  le_csSup (T.dist_bdd _ _) ⟨y,hy,rfl⟩

theorem remaining_nonneg (hp : P.Nonempty) (x : X) :
    0 ≤ T.remaining P x := by
  obtain ⟨p,hp⟩ := hp
  exact (T.nonneg x p).trans (T.le_remaining hp x)

theorem remaining_bdd (P : Set X) (hq : Q.Nonempty) :
    BddBelow (T.remaining Q '' P) := by
  exact ⟨0, by rintro _ ⟨p,_,rfl⟩; exact T.remaining_nonneg hq _⟩

theorem gap_le (hq : Q.Nonempty) {x : X} (hx : x ∈ P) :
    T.gap P Q ≤ T.remaining Q x :=
  csInf_le (T.remaining_bdd _ hq) ⟨x,hx,rfl⟩

theorem gap_nonneg (hp : P.Nonempty) (hq : Q.Nonempty) :
    0 ≤ T.gap P Q := by
  apply le_csInf (hp.image _)
  rintro _ ⟨x,_,rfl⟩
  exact T.remaining_nonneg hq _

theorem concat_remaining {x y : X}
    (hy : y ∈ Q) (hd : 0 < T.d x y) :
    T.d x y + T.remaining Q y ≤ T.remaining Q x := by
  rw [add_comm, ← le_sub_iff_add_le]
  apply csSup_le ((show Q.Nonempty from ⟨y,hy⟩).image _)
  rintro _ ⟨z,hz,rfl⟩
  by_cases hpos : 0 < T.d y z
  · linarith [T.concat x y z hd hpos, T.le_remaining hz x]
  · linarith [T.le_remaining hy x]

theorem remaining_gap (hpq : P ⊆ Q) {x : X} (hx : x ∈ P) :
    T.remaining P x + T.gap P Q ≤ T.remaining Q x := by
  have hp : P.Nonempty := ⟨x,hx⟩
  have hq : Q.Nonempty := hp.mono hpq
  rw [← le_sub_iff_add_le]
  apply csSup_le (hp.image _)
  rintro _ ⟨y,hy,rfl⟩
  by_cases hpos : 0 < T.d x y
  · linarith [T.concat_remaining (hpq hy) hpos, T.gap_le hq hy]
  · linarith [T.gap_le hq hx]

theorem gap_self (hp : P.Nonempty) : T.gap P P = 0 := by
  have h := T.gap_nonneg hp hp
  obtain ⟨p,hp⟩ := hp
  linarith [T.remaining_gap Subset.rfl hp]

theorem gap_eq_inf_diff (hp : P.Nonempty) (hpq : P ⊆ Q) :
    T.gap P Q = sInf ((fun x => T.remaining Q x - T.remaining P x) '' P) := by
  have h : ∀ x ∈ P, T.gap P Q ≤ T.remaining Q x - T.remaining P x := by
    intro x hx
    linarith [T.remaining_gap hpq hx]
  have hb : BddBelow ((fun x => T.remaining Q x - T.remaining P x) '' P) := by
    refine ⟨T.gap P Q,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  apply le_antisymm
  · apply le_csInf (hp.image _)
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  · apply le_csInf (hp.image _)
    rintro _ ⟨x,hx,rfl⟩
    exact (csInf_le hb ⟨x,hx,rfl⟩).trans (sub_le_self _ (T.remaining_nonneg hp _))

theorem gap_reverse (hp : P.Nonempty)
    (hpq : P ⊆ Q) (hqr : Q ⊆ R) :
    T.gap P Q + T.gap Q R ≤ T.gap P R := by
  apply le_csInf (hp.image _)
  rintro _ ⟨x,hx,rfl⟩
  exact (add_le_add (T.gap_le (hp.mono hpq) hx) le_rfl).trans (T.remaining_gap hqr (hpq hx))

theorem gap_inclusions {A B : Set X} (ha : A.Nonempty) (hq : Q.Nonempty)
    (hap : A ⊆ P) (hqb : Q ⊆ B) : T.gap P Q ≤ T.gap A B := by
  apply le_csInf (ha.image _)
  rintro _ ⟨x,hx,rfl⟩
  apply (T.gap_le hq (hap hx)).trans
  apply csSup_le (hq.image _)
  rintro _ ⟨y,hy,rfl⟩
  exact T.le_remaining (hqb hy) _

/-- Every ordered pair of an extremizing chain saturates its lower bound. -/
theorem gap_saturation {A B : Set X} {s t L : ℝ}
    (hp : P.Nonempty)
    (hpa : P ⊆ A) (hab : A ⊆ B) (hbq : B ⊆ Q)
    (hL : T.gap P Q ≤ L)
    (h1 : s ≤ T.gap P A) (h2 : t-s ≤ T.gap A B) (h3 : L-t ≤ T.gap B Q) :
    T.gap P A = s ∧ T.gap A B = t-s ∧ T.gap B Q = L-t := by
  have h4 := T.gap_reverse hp hpa hab
  have h5 := T.gap_reverse hp (hpa.trans hab) hbq
  constructor
  · linarith
  constructor <;> linarith

end TimeBound

end TruthMines.Results.WeakCosmicCensorship.Weighted.Flow
