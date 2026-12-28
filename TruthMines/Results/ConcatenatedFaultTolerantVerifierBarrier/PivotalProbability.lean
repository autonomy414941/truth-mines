module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.RectangleProbability
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.CutPivotalPath

/-! The probability of a pivotal path is the product of its local
ancestor-bad/sibling-bad probabilities. The off-path footprints are proven
disjoint, even when the whole branch has exponentially many locations. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def pathChild (a b : Fin 3) : Fin 9 := finProdFinEquiv (a,b)
def pathSibling₁ (a b : Fin 3) : Fin 9 := pathChild a (b+1)
def pathSibling₂ (a b : Fin 3) : Fin 9 := pathChild a (b+2)

theorem pathSibling₁_ne (a b : Fin 3) : pathSibling₁ a b ≠ pathChild a b := by
  intro h
  have hh := (Prod.mk.inj (finProdFinEquiv.injective h)).2
  fin_cases b <;> simp at hh

theorem pathSibling₂_ne (a b : Fin 3) : pathSibling₂ a b ≠ pathChild a b := by
  intro h
  have hh := (Prod.mk.inj (finProdFinEquiv.injective h)).2
  fin_cases b <;> simp at hh

/-- Spatial-time footprint of the pivotal event at one path ancestor. -/
def FaultRectangle.pivotRegion {Ω : Type*} [DecidableEq Ω] :
    {r : ℕ} → FaultRectangle Ω 9 r → ShorLeaf r → Fin r → Finset Ω
  | 0, .leaf _, .zero => Fin.elim0
  | _, .node S C, .succ a b t => Fin.cases
      (S ∪ (C (pathSibling₁ a b)).locations ∪ (C (pathSibling₂ a b)).locations)
      (fun i => (C (pathChild a b)).pivotRegion t i)

/-- Bad local event or a corrupted off-path repetition sibling. -/
def FaultRectangle.pivotEvent {Ω : Type*} :
    {r : ℕ} → FaultRectangle Ω 9 r → ShorLeaf r → (Ω → Prop) → Fin r → Prop
  | 0, .leaf _, .zero, _ => Fin.elim0
  | _, .node S C, .succ a b t, F => Fin.cases
      ((∃ x ∈ S, F x) ∨ (C (pathSibling₁ a b)).bad F ∨ (C (pathSibling₂ a b)).bad F)
      (fun i => (C (pathChild a b)).pivotEvent t F i)

private theorem child_locations_subset {Ω : Type*} [DecidableEq Ω] {k r : ℕ}
    (S : Finset Ω) (C : Fin k → FaultRectangle Ω k r) (i : Fin k) :
    (C i).locations ⊆ (FaultRectangle.node S C).locations := by
  intro x hx
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)

theorem FaultRectangle.pivotRegion_subset {Ω : Type*} [DecidableEq Ω] {r : ℕ}
    (T : FaultRectangle Ω 9 r) (t : ShorLeaf r) (i : Fin r) :
    T.pivotRegion t i ⊆ T.locations := by
  induction T with
  | leaf S => exact Fin.elim0 i
  | @node r S C ih =>
    cases t with
    | succ a b t =>
      refine Fin.cases ?_ (fun j => ?_) i
      · intro x hx
        change x ∈ S ∪ (C (pathSibling₁ a b)).locations ∪ (C (pathSibling₂ a b)).locations at hx
        rcases Finset.mem_union.mp hx with h|h
        · rcases Finset.mem_union.mp h with h|h
          · exact Finset.mem_union_left _ h
          · exact child_locations_subset S C _ h
        · exact child_locations_subset S C _ h
      · exact (ih (pathChild a b) t j).trans (child_locations_subset S C _)

theorem FaultRectangle.pivotRegion_disjoint {Ω : Type*} [DecidableEq Ω] {r B : ℕ}
    (T : FaultRectangle Ω 9 r) (hT : T.separated B) (t : ShorLeaf r)
    (i j : Fin r) (hij : i ≠ j) :
    Disjoint (T.pivotRegion t i) (T.pivotRegion t j) := by
  induction T with
  | leaf S => exact Fin.elim0 i
  | @node r S C ih =>
    cases t with
    | succ a b t =>
      rcases hT with ⟨_,hS,hC,hsep⟩
      have hhead : Disjoint
          (S ∪ (C (pathSibling₁ a b)).locations ∪ (C (pathSibling₂ a b)).locations)
          (C (pathChild a b)).locations := by
        apply Finset.disjoint_union_left.mpr
        refine ⟨Finset.disjoint_union_left.mpr ⟨hS _, hC _ _ (pathSibling₁_ne a b)⟩,
          hC _ _ (pathSibling₂_ne a b)⟩
      have hm (v : Fin r) : Disjoint
          (S ∪ (C (pathSibling₁ a b)).locations ∪ (C (pathSibling₂ a b)).locations)
          ((C (pathChild a b)).pivotRegion t v) :=
        hhead.mono_right ((C (pathChild a b)).pivotRegion_subset t v)
      revert hij
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hn; exact absurd rfl hn
        · intro _; exact hm j'
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _; exact (hm i').symm
        · intro hn
          exact ih (pathChild a b) (hsep _) t i' j' (fun h => hn (congrArg Fin.succ h))

theorem FaultRectangle.pivotEvent_congr {Ω : Type*} [DecidableEq Ω] {r : ℕ}
    (T : FaultRectangle Ω 9 r) (t : ShorLeaf r) (i : Fin r) (F G : Ω → Prop)
    (h : ∀ a ∈ T.pivotRegion t i, F a ↔ G a) :
    T.pivotEvent t F i ↔ T.pivotEvent t G i := by
  induction T with
  | leaf S => exact Fin.elim0 i
  | @node r S C ih =>
    cases t with
    | succ a b t =>
      revert h
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro hh
        have hs : (∃ x ∈ S, F x) ↔ (∃ x ∈ S, G x) := by
          apply exists_congr
          intro x
          exact and_congr_right fun hx => hh x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
        have h₁ : (C (pathSibling₁ a b)).bad F ↔ (C (pathSibling₁ a b)).bad G :=
          (C (pathSibling₁ a b)).bad_congr _ _
            (fun x hx => hh x (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
        have h₂ : (C (pathSibling₂ a b)).bad F ↔ (C (pathSibling₂ a b)).bad G :=
          (C (pathSibling₂ a b)).bad_congr _ _ (fun x hx => hh x (Finset.mem_union_right _ hx))
        exact or_congr hs (or_congr h₁ h₂)
      · exact ih (pathChild a b) t i'

theorem FaultRectangle.pivotEvent_bellWeight_le {n D r B : ℕ}
    (T : FaultRectangle (Fin D × Fin n) 9 r) (hT : T.separated B) (t : ShorLeaf r)
    (δ : ℝ) (hp : 3*(B:ℝ)*δ^2 ≤ 1/144) (i : Fin r) :
    bellEventWeight δ (fun P => T.pivotEvent t (fun x => P x ≠ .bI) i) ≤
      5*(3*(B:ℝ)*δ^2) := by
  classical
  induction T with
  | leaf S => exact Fin.elim0 i
  | @node r S C ih =>
    cases t with
    | succ a b t =>
      rcases hT with ⟨hS,_,_,hC⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · let E : (Fin D × Fin n → ABNBellLabel) → Prop := fun P => ∃ x∈S, P x ≠ .bI
        let F : (Fin D × Fin n → ABNBellLabel) → Prop := fun P =>
          (C (pathSibling₁ a b)).bad (fun x => P x ≠ .bI)
        let G : (Fin D × Fin n → ABNBellLabel) → Prop := fun P =>
          (C (pathSibling₂ a b)).bad (fun x => P x ≠ .bI)
        let p : ℝ := 3*(B:ℝ)*δ^2
        have hE : bellEventWeight δ E ≤ p := by
          rw [bellEventWeight_eq_sum]
          exact (prob_exists_nonBI_le δ S).trans (by dsimp [p]; gcongr)
        have hk : (Finset.univ.filter (fun ij : Fin 9 × Fin 9 => ij.1 < ij.2)).card ≤ 36 := by decide
        have hF : bellEventWeight δ F ≤ 2*p :=
          FaultRectangle.bad_bellWeight_le _ (hC _) δ hk hp
        have hG : bellEventWeight δ G ≤ 2*p :=
          FaultRectangle.bad_bellWeight_le _ (hC _) δ hk hp
        change bellEventWeight δ (fun P => E P ∨ F P ∨ G P) ≤ 5*p
        exact (bellEventWeight_union_le δ E (fun P => F P ∨ G P)).trans
          ((add_le_add hE ((bellEventWeight_union_le δ F G).trans (add_le_add hF hG))).trans
            (by linarith))
      · exact ih (pathChild a b) (hC _) t j

/-- The exact all-ancestor event has a product bound with exponent the
concatenation level, without any bound on total branch spacetime volume. -/
theorem FaultRectangle.pivotPath_bellWeight_le {n D r B : ℕ}
    (T : FaultRectangle (Fin D × Fin n) 9 r) (hT : T.separated B) (t : ShorLeaf r)
    (δ : ℝ) (hp : 3*(B:ℝ)*δ^2 ≤ 1/144) :
    bellEventWeight δ (fun P => ∀ i : Fin r, T.pivotEvent t (fun x => P x ≠ .bI) i) ≤
      (5*(3*(B:ℝ)*δ^2))^r := by
  classical
  let E := fun (i : Fin r) (P : Fin D × Fin n → ABNBellLabel) =>
    T.pivotEvent t (fun x => P x ≠ .bI) i
  let p := 5*(3*(B:ℝ)*δ^2)
  have hb :
      (∑ P : Fin D × Fin n → ABNBellLabel, if ∀ i ∈ (Finset.univ : Finset (Fin r)), E i P
        then (blockBellWeight δ P)^2 else 0) ≤ ∏ _ ∈ (Finset.univ : Finset (Fin r)), p := by
    have hB (i : Fin r) (_ : i ∈ (Finset.univ : Finset (Fin r))) :
        (∑ P : Fin D × Fin n → ABNBellLabel, if E i P then (blockBellWeight δ P)^2 else 0) ≤ p := by
      simpa only [bellEventWeight_eq_sum] using T.pivotEvent_bellWeight_le hT t δ hp i
    have hproof := prob_all_disjoint_finset_le δ Finset.univ (T.pivotRegion t) E (fun _ => p)
      (fun i _ j _ h => T.pivotRegion_disjoint hT t i j h)
      (fun i _ P Q h => T.pivotEvent_congr t i _ _ (fun x hx => by rw [h x hx])) hB
    convert hproof using 1
    apply Finset.sum_congr rfl
    intro P _
    split_ifs <;> rfl
  have he : bellEventWeight δ (fun P => ∀ i : Fin r, E i P) =
      (∑ P : Fin D × Fin n → ABNBellLabel,
        if ∀ i ∈ (Finset.univ : Finset (Fin r)), E i P then (blockBellWeight δ P)^2 else 0) := by
    rw [bellEventWeight_eq_sum]
    apply Finset.sum_congr rfl
    intro P _
    by_cases h : ∀ i : Fin r, E i P
    · simp [h]
    · simp [h]
  rw [he]
  simpa [p] using hb

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
