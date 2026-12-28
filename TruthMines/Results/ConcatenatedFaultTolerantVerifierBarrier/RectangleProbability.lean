module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.DeformedKernelAndEnergy

/-! # Uniform finite-depth rectangle bounds in the native Bell product law

Only the local rectangles have bounded cardinality. The whole descendant
region may be exponential in the concatenation depth. The disjointness
conditions below are needed for the actual circuit's time-resolved geometry.
-/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-- Probability in the actual normalized Bell-family distribution. -/
def bellEventWeight {n D : ℕ} (δ : ℝ)
    (E : (Fin D × Fin n → ABNBellLabel) → Prop) : ℝ := by
  classical
  exact ∑ P, if E P then (blockBellWeight δ P)^2 else 0

theorem bellEventWeight_eq_sum {n D : ℕ} (δ : ℝ)
    (E : (Fin D × Fin n → ABNBellLabel) → Prop) [DecidablePred E] :
    bellEventWeight δ E = ∑ P, if E P then (blockBellWeight δ P)^2 else 0 := by
  unfold bellEventWeight
  apply Finset.sum_congr rfl
  intro P _
  by_cases h : E P <;> simp [h]

theorem bellEventWeight_mono {n D : ℕ} (δ : ℝ)
    (E F : (Fin D × Fin n → ABNBellLabel) → Prop)
    (h : ∀ P, E P → F P) :
    bellEventWeight δ E ≤ bellEventWeight δ F := by
  classical
  unfold bellEventWeight
  apply Finset.sum_le_sum
  intro P _
  split_ifs with he hf hf
  · exact le_rfl
  · exact absurd (h P he) hf
  · exact sq_nonneg _
  · exact le_rfl

theorem bellEventWeight_union_le {n D : ℕ} (δ : ℝ)
    (E F : (Fin D × Fin n → ABNBellLabel) → Prop) :
    bellEventWeight δ (fun P => E P ∨ F P) ≤ bellEventWeight δ E + bellEventWeight δ F := by
  classical
  unfold bellEventWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro P _
  have hw : 0 ≤ (blockBellWeight δ P)^2 := sq_nonneg _
  by_cases hE : E P <;> by_cases hF : F P <;> simp [hE,hF,hw]

universe u

/-- A full finite k-ary tree with a local spacetime region at each vertex.
A child's region is not assumed to omit a physical wire used by its parent;
disjointness is a condition on spacetime locations. -/

inductive FaultRectangle (Ω : Type u) (k : ℕ) : ℕ → Type u
  | leaf (locs : Finset Ω) : FaultRectangle Ω k 0
  | node {r : ℕ} (locs : Finset Ω) (children : Fin k → FaultRectangle Ω k r) :
      FaultRectangle Ω k (r+1)

def FaultRectangle.locations {Ω : Type*} [DecidableEq Ω] {k : ℕ} :
    {r : ℕ} → FaultRectangle Ω k r → Finset Ω
  | _, .leaf S => S
  | _, .node S C => S ∪ Finset.univ.biUnion fun i => (C i).locations

def FaultRectangle.separated {Ω : Type*} [DecidableEq Ω] {k : ℕ}
    (B : ℕ) : {r : ℕ} → FaultRectangle Ω k r → Prop
  | _, .leaf S => S.card ≤ B
  | _, .node S C =>
    S.card ≤ B ∧ (∀ i, Disjoint S (C i).locations) ∧
      (∀ i j, i ≠ j → Disjoint (C i).locations (C j).locations) ∧
      ∀ i, (C i).separated B

/-- A rectangle is bad if it contains a local fault or two distinct
bad children. This is the one-child-error-correcting recursion. -/
def FaultRectangle.bad {Ω : Type*} {k : ℕ} :
    {r : ℕ} → FaultRectangle Ω k r → (Ω → Prop) → Prop
  | _, .leaf S, F => ∃ a ∈ S, F a
  | _, .node S C, F =>
    (∃ a ∈ S, F a) ∨ ∃ i j : Fin k, i ≠ j ∧ (C i).bad F ∧ (C j).bad F

theorem FaultRectangle.bad_congr {Ω : Type*} [DecidableEq Ω] {k r : ℕ}
    (T : FaultRectangle Ω k r) (F G : Ω → Prop)
    (h : ∀ a ∈ T.locations, F a ↔ G a) : T.bad F ↔ T.bad G := by
  induction T with
  | leaf S => exact exists_congr (fun a => and_congr_right fun ha => h a ha)
  | @node r S C ih =>
    have hS : ∀ a ∈ S, F a ↔ G a := fun a ha =>
      h a (Finset.mem_union_left _ ha)
    have hC : ∀ i : Fin k, (C i).bad F ↔ (C i).bad G := by
      intro i
      apply ih i
      intro a ha
      exact h a (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, ha⟩))
    have hl : (∃ a ∈ S, F a) ↔ (∃ a ∈ S, G a) :=
      exists_congr (fun a => and_congr_right fun ha => hS a ha)
    simp only [FaultRectangle.bad, hl, hC]

private theorem two_bad_iff_card {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    (∃ i j : Fin k, i ≠ j ∧ P i ∧ P j) ↔ 2 ≤ (Finset.univ.filter P).card := by
  constructor
  · rintro ⟨i,j,hij,hi,hj⟩
    have hi' : i ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
    have hj' : j ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩
    have hh := Finset.one_lt_card.mpr ⟨i,hi',j,hj',hij⟩
    omega
  · intro h
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter P).card)
    exact ⟨i,j,hij,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩

/-- Uniform upper bound for a one-child-correcting tree, in the actual
Bell law. The local region cardinality (not total subtree size) controls
the bound. Valid for k=9 Shor and k=3 majority rectangles. -/
theorem FaultRectangle.bad_bellWeight_le {n D k r B : ℕ}
    (T : FaultRectangle (Fin D × Fin n) k r) (hT : T.separated B) (δ : ℝ)
    (hk : (Finset.univ.filter (fun ij : Fin k × Fin k => ij.1 < ij.2)).card ≤ 36)
    (hp : 3*(B:ℝ)*δ^2 ≤ 1/144) :
    bellEventWeight δ (fun P => T.bad (fun a => P a ≠ .bI)) ≤ 2*(3*(B:ℝ)*δ^2) := by
  classical
  let p : ℝ := 3*(B:ℝ)*δ^2
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hsmall : p + 36*(2*p)^2 ≤ 2*p := by
    have hh : 144*p ≤ 1 := by dsimp [p]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hh hp0]
  have hLocal (S : Finset (Fin D × Fin n)) (hS : S.card ≤ B) :
      bellEventWeight δ (fun P => ∃ a ∈ S, P a ≠ .bI) ≤ p := by
    rw [bellEventWeight_eq_sum]
    refine (prob_exists_nonBI_le δ S).trans ?_
    dsimp [p]
    gcongr
  induction T with
  | leaf S =>
    change bellEventWeight δ (fun P => ∃ a ∈ S, P a ≠ .bI) ≤ 2*p
    exact (hLocal S hT).trans (by linarith)
  | @node r S C ih =>
    rcases hT with ⟨hS,hSdisj,hdisj,hC⟩
    let E := fun (i : Fin k) (P : Fin D × Fin n → ABNBellLabel) =>
      (C i).bad (fun a => P a ≠ .bI)
    have hChild : ∀ i, bellEventWeight δ (E i) ≤ 2*p := fun i => ih i (hC i)
    have hMany : bellEventWeight δ (fun P => ∃ i j : Fin k, i ≠ j ∧ E i P ∧ E j P) ≤
        36*(2*p)^2 := by
      calc
        _ ≤ bellEventWeight δ (fun P => 2 ≤ (Finset.univ.filter fun i : Fin k => E i P).card) :=
          bellEventWeight_mono δ _ _ (fun P h => (two_bad_iff_card (fun i => E i P)).1 h)
        _ ≤ ((Finset.univ.filter (fun ij : Fin k × Fin k => ij.1 < ij.2)).card : ℝ) * (2*p)^2 := by
          rw [bellEventWeight_eq_sum]
          apply prob_atLeastTwo_of_disjoint_le δ (fun i => (C i).locations) E (by positivity)
            hdisj
          · intro i P Q h
            exact (C i).bad_congr _ _ (fun a ha => by rw [h a ha])
          · intro i
            simpa only [bellEventWeight_eq_sum] using hChild i
        _ ≤ _ := by
          gcongr
          exact_mod_cast hk
    change bellEventWeight δ (fun P => (∃ a ∈ S, P a ≠ .bI) ∨
      ∃ i j : Fin k, i ≠ j ∧ E i P ∧ E j P) ≤ 2*p
    exact (bellEventWeight_union_le δ _ _).trans
      ((add_le_add (hLocal S hS) hMany).trans hsmall)

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
