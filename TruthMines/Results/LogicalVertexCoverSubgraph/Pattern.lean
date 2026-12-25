module

public import TruthMines.Results.LogicalVertexCoverSubgraph.Statement
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Ring

/-!
# Isolate-Free One-Sided-Twin Pattern Family, `lvc` Lower Bound, and `subPoly` Closed Form

Constructs the spanning `(n, m)`-vertex simple bipartite pattern family `counterexamplePattern n m`
and proves:
1. Both `counterexamplePattern n m` and its bipartite complement have no isolated vertices for
   all `n ≥ 4`, `m ≥ 3`;
2. `n / 2 + 1 ≤ (counterexamplePattern n m).logicalVertexCoverNum n m` whenever `n ≥ 4` and
   `n / 2 + 1 ≤ m`; and
3. Exact closed-form formulas for `(counterexamplePattern n m).subPoly n m` in both the base
   regime (`subPoly = 1`) and the active regime (`subPoly = targetSubPoly n m`).
-/

@[expose] public section

namespace TruthMines.Results.LogicalVertexCoverSubgraph

/-- Active spanning `(n, m)`-vertex simple bipartite graph (`n ≥ 4`, `m ≥ 3`):
for `r = n / 2`, left vertices `< r` connect to all right vertices `≥ 1`, while left vertices
`≥ r` connect solely to right vertex `0`. -/
def activePattern (n m : ℕ) : SimpleBipartiteGraph where
  left := n
  right := m
  adj i j := decide ((i.1 < n / 2 ∧ 1 ≤ j.1) ∨ (n / 2 ≤ i.1 ∧ j.1 = 0))

/-- Empty `(n, m)`-vertex simple bipartite graph used for small indices `n < 4 ∨ m < 3`. -/
def emptyPattern (n m : ℕ) : SimpleBipartiteGraph where
  left := n
  right := m
  adj _ _ := false

/-- Full spanning `(n, m)`-vertex simple bipartite graph family refuting Conjecture 11 / 7.7. -/
def counterexamplePattern (n m : ℕ) : SimpleBipartiteGraph :=
  if 4 ≤ n ∧ 3 ≤ m then activePattern n m else emptyPattern n m

/-- Target closed-form polynomial for `(activePattern n m).subPoly n m` when `4 ≤ n` and `3 ≤ m`. -/
noncomputable def targetSubPoly (n m : ℕ) : MvPolynomial (Fin n × Fin m) ℚ :=
  ∑ jStar : Fin m,
    ∑ S ∈ Finset.powersetCard (n / 2) (Finset.univ : Finset (Fin n)),
      (∏ i ∈ S, ∏ j ∈ Finset.univ.erase jStar, MvPolynomial.X (i, j)) *
      (∏ i ∈ Finset.univ \ S, MvPolynomial.X (i, jStar))

lemma counterexamplePattern_dims (n m : ℕ) :
    (counterexamplePattern n m).left = n ∧ (counterexamplePattern n m).right = m := by
  unfold counterexamplePattern
  split_ifs <;> simp [activePattern, emptyPattern]

@[simp] lemma activePattern_left (n m : ℕ) : (activePattern n m).left = n := rfl
@[simp] lemma activePattern_right (n m : ℕ) : (activePattern n m).right = m := rfl

lemma activePattern_noIsolated {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m) :
    (activePattern n m).HasNoIsolatedVertices ∧
    (activePattern n m).bipComplement.HasNoIsolatedVertices := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro (u : Fin n)
    by_cases hu : u.1 < n / 2
    · refine ⟨(⟨1, by omega⟩ : Fin m), ?_⟩
      simp [activePattern, hu]
    · refine ⟨(⟨0, by omega⟩ : Fin m), ?_⟩
      have hu' : n / 2 ≤ u.1 := Nat.le_of_not_lt hu
      simp [activePattern, hu']
  · intro (v : Fin m)
    by_cases hv : v.1 = 0
    · refine ⟨(⟨n / 2, by omega⟩ : Fin n), ?_⟩
      simp [activePattern, hv]
    · refine ⟨(⟨0, by omega⟩ : Fin n), ?_⟩
      have hv' : 1 ≤ v.1 := Nat.pos_of_ne_zero hv
      have hr : 0 < n / 2 := by omega
      simp [activePattern, hv', hr]
  · intro (u : Fin n)
    by_cases hu : u.1 < n / 2
    · refine ⟨(⟨0, by omega⟩ : Fin m), ?_⟩
      have hnot : ¬ n / 2 ≤ u.1 := Nat.not_le.mpr hu
      simp [SimpleBipartiteGraph.bipComplement, activePattern, hu, hnot]
    · refine ⟨(⟨1, by omega⟩ : Fin m), ?_⟩
      simp [SimpleBipartiteGraph.bipComplement, activePattern, hu]
  · intro (v : Fin m)
    by_cases hv : v.1 = 0
    · refine ⟨(⟨0, by omega⟩ : Fin n), ?_⟩
      have hr : 0 < n / 2 := by omega
      have hnot : ¬ n / 2 ≤ 0 := by omega
      simp [SimpleBipartiteGraph.bipComplement, activePattern, hv, hr, hnot]
    · refine ⟨(⟨n / 2, by omega⟩ : Fin n), ?_⟩
      simp [SimpleBipartiteGraph.bipComplement, activePattern, hv]

lemma counterexamplePattern_noIsolated {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m) :
    (counterexamplePattern n m).HasNoIsolatedVertices ∧
    (counterexamplePattern n m).bipComplement.HasNoIsolatedVertices := by
  simp only [counterexamplePattern, hn, hm, and_self, ↓reduceIte]
  exact activePattern_noIsolated hn hm

/-! ## Matching lower bound on `vertexCoverNum` and `logicalVertexCoverNum` -/

private lemma card_le_of_vertexCover_matching (G : SimpleBipartiteGraph) (k : ℕ)
    (fL : Fin k → Fin G.left) (fR : Fin k → Fin G.right)
    (hL : Function.Injective fL) (hR : Function.Injective fR)
    (hadj : ∀ t : Fin k, G.adj (fL t) (fR t) = true)
    (CA : Finset (Fin G.left)) (CB : Finset (Fin G.right))
    (hcov : G.IsVertexCover CA CB) :
    k ≤ CA.card + CB.card := by
  classical
  let φ : Fin k → Fin G.left ⊕ Fin G.right :=
    fun t => if fL t ∈ CA then Sum.inl (fL t) else Sum.inr (fR t)
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ hEq
    by_cases h₁ : fL t₁ ∈ CA <;> by_cases h₂ : fL t₂ ∈ CA <;>
      simp [φ, h₁, h₂] at hEq
    · exact hL hEq
    · exact hR hEq
  have hsub : (Finset.univ.image φ) ⊆
      CA.image Sum.inl ∪ CB.image Sum.inr := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, -, rfl⟩
    dsimp [φ]
    split_ifs with h₁
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h₁)
    · have h₂ : fR t ∈ CB := by
        rcases hcov (fL t) (fR t) (hadj t) with hA | hB
        · exact absurd hA h₁
        · exact hB
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h₂)
  calc
    k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = (Finset.univ.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
    _ ≤ (CA.image Sum.inl ∪ CB.image Sum.inr).card := Finset.card_le_card hsub
    _ ≤ (CA.image Sum.inl).card + (CB.image Sum.inr).card := Finset.card_union_le _ _
    _ = CA.card + CB.card := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]

lemma vertexCoverNum_ge_of_matching (G : SimpleBipartiteGraph) (k : ℕ)
    (fL : Fin k → Fin G.left) (fR : Fin k → Fin G.right)
    (hL : Function.Injective fL) (hR : Function.Injective fR)
    (hadj : ∀ t : Fin k, G.adj (fL t) (fR t) = true) :
    k ≤ G.vertexCoverNum := by
  classical
  unfold SimpleBipartiteGraph.vertexCoverNum
  rcases Nat.find_spec G.exists_vertexCover with ⟨CA, CB, hcov, hcard⟩
  rw [← hcard]
  exact card_le_of_vertexCover_matching G k fL fR hL hR hadj CA CB hcov

private lemma padTo_self (G : SimpleBipartiteGraph) :
    G.padTo G.left G.right = G := by
  cases G with
  | mk l r adj =>
    simp only [SimpleBipartiteGraph.padTo]
    congr
    funext i j
    have hi : i.1 < l ∧ j.1 < r := ⟨i.2, j.2⟩
    simp [hi]

lemma counterexamplePattern_lvc_ge {n m : ℕ} (hn : 4 ≤ n) (hm : n / 2 + 1 ≤ m) :
    n / 2 + 1 ≤ (counterexamplePattern n m).logicalVertexCoverNum n m := by
  have hm3 : 3 ≤ m := by omega
  simp only [counterexamplePattern, hn, hm3, and_self, ↓reduceIte,
    SimpleBipartiteGraph.logicalVertexCoverNum, activePattern_left, activePattern_right, le_refl]
  have hpad : (activePattern n m).padTo n m = activePattern n m := padTo_self (activePattern n m)
  rw [hpad, le_min_iff]
  constructor
  · -- Matching of size `n / 2 + 1` in `activePattern n m`
    let fL : Fin (n / 2 + 1) → Fin n := fun t => ⟨t.1, by omega⟩
    let fR : Fin (n / 2 + 1) → Fin m := fun t =>
      if ht : t.1 < n / 2 then ⟨t.1 + 1, by omega⟩ else ⟨0, by omega⟩
    apply vertexCoverNum_ge_of_matching (activePattern n m) (n / 2 + 1) fL fR
    · intro a b hab
      ext
      exact Fin.mk.inj hab
    · intro a b hab
      dsimp [fR] at hab
      split_ifs at hab with ha hb hb
      · have hval := Fin.mk.inj hab
        ext; omega
      · exfalso; have hval := Fin.mk.inj hab; omega
      · exfalso; have hval := Fin.mk.inj hab; omega
      · ext; omega
    · intro t
      dsimp [fL, fR, activePattern]
      split_ifs with ht
      · simp [ht]
      · have ht' : n / 2 ≤ t.1 := Nat.le_of_not_lt ht
        simp [ht']
  · -- Matching of size `n / 2 + 1` in `(activePattern n m).bipComplement`
    let gL : Fin (n / 2 + 1) → Fin n := fun t =>
      if ht : t.1 < n / 2 then ⟨n / 2 + t.1, by omega⟩ else ⟨0, by omega⟩
    let gR : Fin (n / 2 + 1) → Fin m := fun t =>
      if ht : t.1 < n / 2 then ⟨t.1 + 1, by omega⟩ else ⟨0, by omega⟩
    apply vertexCoverNum_ge_of_matching (activePattern n m).bipComplement (n / 2 + 1) gL gR
    · intro a b hab
      dsimp [gL] at hab
      split_ifs at hab with ha hb hb
      · have hval := Fin.mk.inj hab
        ext; omega
      · exfalso; have hval := Fin.mk.inj hab; omega
      · exfalso; have hval := Fin.mk.inj hab; omega
      · ext; omega
    · intro a b hab
      dsimp [gR] at hab
      split_ifs at hab with ha hb hb
      · have hval := Fin.mk.inj hab
        ext; omega
      · exfalso; have hval := Fin.mk.inj hab; omega
      · exfalso; have hval := Fin.mk.inj hab; omega
      · ext; omega
    · intro t
      dsimp [gL, gR, SimpleBipartiteGraph.bipComplement, activePattern]
      split_ifs with ht
      · have h1 : ¬ (n / 2 + t.1 < n / 2) := by omega
        simp [h1]
      · have h1 : 0 < n / 2 := by omega
        have h2 : ¬ (n / 2 ≤ 0) := by omega
        simp [h1, h2]

/-! ## Exact closed forms for `subPoly` -/

private lemma sum_injective_eq_sum_perm {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (g : (α → α) → M) :
    (∑ f : α → α, if Function.Injective f then g f else 0) =
      ∑ p : Equiv.Perm α, g p := by
  classical
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun (p : Equiv.Perm α) _ => (p : α → α)) ?_ ?_ ?_ ?_).symm
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.injective⟩
  · intro p₁ _ p₂ _ hEq
    exact DFunLike.coe_injective hEq
  · intro f hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    refine ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj),
      Finset.mem_univ _, ?_⟩
    ext x
    rfl
  · intro p _
    rfl

lemma emptyPattern_subPoly (n m : ℕ) :
    (emptyPattern n m).subPoly n m = 1 := by
  classical
  unfold SimpleBipartiteGraph.subPoly SimpleBipartiteGraph.autCard emptyPattern
  have haut :
      (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) =>
        SimpleBipartiteGraph.IsBipAut ⟨n, m, fun _ _ => false⟩ p) = Finset.univ := by
    ext p
    simp [SimpleBipartiteGraph.IsBipAut]
  rw [haut]
  have hedge :
      (Finset.univ.filter fun uv : Fin n × Fin m => false = true) = ∅ := by
    ext uv; simp
  simp only [hedge, Finset.prod_empty]
  have hinner : ∀ hL : Fin n → Fin n,
      (∑ hR : Fin m → Fin m,
        if Function.Injective hL ∧ Function.Injective hR then
          (1 : MvPolynomial (Fin n × Fin m) ℚ) else 0) =
      if Function.Injective hL then
        (Fintype.card (Equiv.Perm (Fin m)) : MvPolynomial (Fin n × Fin m) ℚ) else 0 := by
    intro hL
    by_cases hLi : Function.Injective hL
    · simp only [hLi, true_and]
      rw [sum_injective_eq_sum_perm (fun _ => (1 : MvPolynomial (Fin n × Fin m) ℚ))]
      simp
    · simp [hLi]
  simp_rw [hinner]
  rw [sum_injective_eq_sum_perm
    (fun _ => (Fintype.card (Equiv.Perm (Fin m)) : MvPolynomial (Fin n × Fin m) ℚ))]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hposL : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos_iff.mpr ⟨1⟩
  have hposR : 0 < Fintype.card (Equiv.Perm (Fin m)) := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard :
      Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) =
        Fintype.card (Equiv.Perm (Fin n)) * Fintype.card (Equiv.Perm (Fin m)) :=
    Fintype.card_prod _ _
  rw [hcard]
  have hne : ((Fintype.card (Equiv.Perm (Fin n)) * Fintype.card (Equiv.Perm (Fin m)) : ℕ) : ℚ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt hposL) (Nat.ne_of_gt hposR))
  have hcast :
      (Fintype.card (Equiv.Perm (Fin n)) : MvPolynomial (Fin n × Fin m) ℚ) *
        (Fintype.card (Equiv.Perm (Fin m)) : MvPolynomial (Fin n × Fin m) ℚ) =
      MvPolynomial.C
        (((Fintype.card (Equiv.Perm (Fin n)) * Fintype.card (Equiv.Perm (Fin m)) : ℕ) : ℚ)) := by
    simp
  rw [hcast, ← map_mul, inv_mul_cancel₀ hne, map_one]

private lemma activePattern_isBipAut_iff {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) :
    (activePattern n m).IsBipAut p ↔
      (∀ u : Fin n, (p.1 u).1 < n / 2 ↔ u.1 < n / 2) ∧ p.2 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  change (∀ u : Fin n, ∀ v : Fin m, (activePattern n m).adj (p.1 u) (p.2 v) = (activePattern n m).adj u v) ↔ _
  let b0 : Fin m := ⟨0, by omega⟩
  constructor
  · intro hAut
    have hb0 : p.2 b0 = b0 := by
      by_contra hne
      have hb0_pos : 1 ≤ (p.2 b0).1 := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
      let v1 : Fin m := ⟨1, by omega⟩
      let v2 : Fin m := ⟨2, by omega⟩
      have hv_choice : 1 ≤ (p.2 v1).1 ∨ 1 ≤ (p.2 v2).1 := by
        by_cases h1 : (p.2 v1).1 = 0
        · right
          have h2ne : (p.2 v2).1 ≠ 0 := by
            intro h2
            have heq : p.2 v1 = p.2 v2 := Fin.ext (h1.trans h2.symm)
            have hv12 : v1 = v2 := p.2.injective heq
            exact absurd (Fin.mk.inj hv12) (by decide)
          exact Nat.pos_of_ne_zero h2ne
        · left
          exact Nat.pos_of_ne_zero h1
      let u0 : Fin n := ⟨0, by omega⟩
      have hu0_lt : u0.1 < n / 2 := by dsimp [u0]; omega
      have hadj0 : (activePattern n m).adj u0 b0 = false := by
        have hnot : ¬ n / 2 ≤ u0.1 := Nat.not_le.mpr hu0_lt
        simp [activePattern, u0, b0]
        omega
      have hadj0' : (activePattern n m).adj (p.1 u0) (p.2 b0) = false :=
        (hAut u0 b0).trans hadj0
      have hge : n / 2 ≤ (p.1 u0).1 := by
        by_contra hlt
        have hlt' : (p.1 u0).1 < n / 2 := Nat.lt_of_not_le hlt
        have htrue : (activePattern n m).adj (p.1 u0) (p.2 b0) = true := by
          simp [activePattern, hlt', hb0_pos]
        exact Bool.false_ne_true (hadj0'.symm.trans htrue)
      rcases hv_choice with hv1 | hv2
      · have hadj1 : (activePattern n m).adj u0 v1 = true := by
          simp [activePattern, u0, v1]; omega
        have hadj1' : (activePattern n m).adj (p.1 u0) (p.2 v1) = true :=
          (hAut u0 v1).trans hadj1
        have hlt' : (p.1 u0).1 < n / 2 := by
          simp only [activePattern, decide_eq_true_eq] at hadj1'
          omega
        omega
      · have hadj2 : (activePattern n m).adj u0 v2 = true := by
          simp [activePattern, u0, v2]; omega
        have hadj2' : (activePattern n m).adj (p.1 u0) (p.2 v2) = true :=
          (hAut u0 v2).trans hadj2
        have hlt' : (p.1 u0).1 < n / 2 := by
          simp only [activePattern, decide_eq_true_eq] at hadj2'
          omega
        omega
    refine ⟨?_, hb0⟩
    intro u
    let v1 : Fin m := ⟨1, by omega⟩
    have hv1_ne : p.2 v1 ≠ b0 := by
      intro heq
      have : v1 = b0 := p.2.injective (heq.trans hb0.symm)
      exact absurd (Fin.mk.inj this) (by decide)
    have hv1_pos : 1 ≤ (p.2 v1).1 := Nat.pos_of_ne_zero fun h => hv1_ne (Fin.ext h)
    have hne0 : (p.2 v1).1 ≠ 0 := Nat.ne_of_gt hv1_pos
    have hEq := hAut u v1
    simp only [activePattern, decide_eq_decide] at hEq
    have hv1_ge1 : 1 ≤ v1.1 := le_rfl
    have hv1_ne0 : v1.1 ≠ 0 := one_ne_zero
    simp only [hv1_pos, hne0, hv1_ge1, hv1_ne0, and_true, and_false, or_false] at hEq
    exact hEq
  · rintro ⟨hL, hb0⟩ u v
    have hv0_iff : (p.2 v).1 = 0 ↔ v.1 = 0 := by
      constructor
      · intro h
        have : p.2 v = b0 := Fin.ext h
        have : v = b0 := p.2.injective (this.trans hb0.symm)
        exact congrArg Fin.val this
      · intro h
        have : v = b0 := Fin.ext h
        rw [this, hb0]
    have hv1_iff : 1 ≤ (p.2 v).1 ↔ 1 ≤ v.1 := by
      omega
    have hge_iff : n / 2 ≤ (p.1 u).1 ↔ n / 2 ≤ u.1 := by
      have := hL u
      omega
    simp only [activePattern, decide_eq_decide]
    rw [hL u, hv1_iff, hge_iff, hv0_iff]

private lemma card_leftBlock (n : ℕ) :
    (Finset.univ.filter fun u : Fin n => u.1 < n / 2).card = n / 2 := by
  have hr : n / 2 ≤ n := Nat.div_le_self n 2
  have hbij :
      (Finset.univ.filter fun u : Fin n => u.1 < n / 2).card =
        (Finset.univ : Finset (Fin (n / 2))).card := by
    refine (Finset.card_bij
      (s := (Finset.univ : Finset (Fin (n / 2))))
      (t := Finset.univ.filter fun u : Fin n => u.1 < n / 2)
      (fun (a : Fin (n / 2)) _ => (⟨a.1, Nat.lt_of_lt_of_le a.2 hr⟩ : Fin n))
      ?_ ?_ ?_).symm
    · intro a _
      simp [a.2]
    · intro a₁ _ a₂ _ h
      ext
      exact Fin.mk.inj h
    · intro u hu
      have hlt : u.1 < n / 2 := (Finset.mem_filter.mp hu).2
      exact ⟨⟨u.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma exists_perm_mapping_finset {n : ℕ} (A S : Finset (Fin n))
    (hcard : A.card = S.card) :
    ∃ p : Equiv.Perm (Fin n), A.map p.toEmbedding = S := by
  classical
  have hcompl_card : (Aᶜ : Finset (Fin n)).card = (Sᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  let e1 : { x : Fin n // x ∈ A } ≃ { x : Fin n // x ∈ S } :=
    Finset.equivOfCardEq hcard
  let e2 : { x : Fin n // x ∈ Aᶜ } ≃ { x : Fin n // x ∈ Sᶜ } :=
    Finset.equivOfCardEq hcompl_card
  let e1' : { x : Fin n // x ∈ (↑A : Set (Fin n)) } ≃ { x : Fin n // x ∈ (↑S : Set (Fin n)) } :=
    e1
  let e2' : { x : Fin n // x ∉ (↑A : Set (Fin n)) } ≃ { x : Fin n // x ∉ (↑S : Set (Fin n)) } :=
    (Equiv.subtypeEquivRight (by intro x; simp)).trans
      (e2.trans (Equiv.subtypeEquivRight (by intro x; simp)))
  let p : Equiv.Perm (Fin n) :=
    (Equiv.Set.sumCompl (↑A : Set (Fin n))).symm.trans
      ((Equiv.sumCongr e1' e2').trans (Equiv.Set.sumCompl (↑S : Set (Fin n))))
  refine ⟨p, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hsum : (Equiv.Set.sumCompl (↑A : Set (Fin n))).symm x = Sum.inl ⟨x, hx⟩ := by
      apply (Equiv.Set.sumCompl (↑A : Set (Fin n))).injective
      rw [Equiv.apply_symm_apply]
      rfl
    dsimp [p]
    rw [hsum]
    exact (e1' ⟨x, hx⟩).2
  · intro hy
    let xsub : { x : Fin n // x ∈ (↑A : Set (Fin n)) } := e1'.symm ⟨y, hy⟩
    refine ⟨xsub.1, xsub.2, ?_⟩
    have hsum : (Equiv.Set.sumCompl (↑A : Set (Fin n))).symm xsub.1 = Sum.inl xsub := by
      apply (Equiv.Set.sumCompl (↑A : Set (Fin n))).injective
      rw [Equiv.apply_symm_apply]
      rfl
    dsimp [p]
    rw [hsum]
    change (Equiv.Set.sumCompl (↑S : Set (Fin n))) (Sum.inl (e1' xsub)) = y
    have he1 : e1' xsub = ⟨y, hy⟩ := e1'.apply_symm_apply ⟨y, hy⟩
    rw [he1]
    rfl

private lemma activePattern_edgeProd {n m : ℕ} (_hn : 4 ≤ n) (hm : 3 ≤ m)
    (pL : Equiv.Perm (Fin n)) (pR : Equiv.Perm (Fin m)) :
    (∏ uv ∈ Finset.univ.filter
        (fun uv : Fin n × Fin m => (activePattern n m).adj uv.1 uv.2 = true),
        (MvPolynomial.X (pL uv.1, pR uv.2) : MvPolynomial (Fin n × Fin m) ℚ)) =
      (∏ i ∈ (Finset.univ.filter fun u : Fin n => u.1 < n / 2).map pL.toEmbedding,
        ∏ j ∈ Finset.univ.erase (pR ⟨0, by omega⟩),
          (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin m) ℚ)) *
      (∏ i ∈ Finset.univ \ ((Finset.univ.filter fun u : Fin n => u.1 < n / 2).map pL.toEmbedding),
        (MvPolynomial.X (i, pR ⟨0, by omega⟩) : MvPolynomial (Fin n × Fin m) ℚ)) := by
  classical
  let A1 : Finset (Fin n) := Finset.univ.filter fun u : Fin n => u.1 < n / 2
  let A0 : Finset (Fin n) := Finset.univ.filter fun u : Fin n => n / 2 ≤ u.1
  let b0 : Fin m := ⟨0, by omega⟩
  let B1 : Finset (Fin m) := Finset.univ.filter fun v : Fin m => 1 ≤ v.1
  have hE :
      (Finset.univ.filter fun uv : Fin n × Fin m => (activePattern n m).adj uv.1 uv.2 = true) =
        (A1 ×ˢ B1) ∪ (A0 ×ˢ ({b0} : Finset (Fin m))) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton, A1, A0, B1, b0, activePattern,
      decide_eq_true_eq]
    have hv0 : v.1 = 0 ↔ v = ⟨0, by omega⟩ := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    rw [hv0]
  have hdisj : Disjoint (A1 ×ˢ B1) (A0 ×ˢ ({b0} : Finset (Fin m))) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    have hu1 : u.1 < n / 2 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
    have hu2 : n / 2 ≤ u.1 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
    omega
  rw [hE, Finset.prod_union hdisj, Finset.prod_product, Finset.prod_product]
  simp only [Finset.prod_singleton]
  have hB1 : B1.map pR.toEmbedding = Finset.univ.erase (pR b0) := by
    ext j
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, true_and, and_true, B1, b0]
    constructor
    · rintro ⟨v, hv, rfl⟩
      intro heq
      have hv0 : v = ⟨0, by omega⟩ := pR.injective heq
      simp [hv0] at hv
    · intro hne
      refine ⟨pR.symm j, ?_, pR.apply_symm_apply j⟩
      by_contra hlt
      have h0 : (pR.symm j).1 = 0 := by omega
      have hEq : pR.symm j = ⟨0, by omega⟩ := Fin.ext h0
      have : j = pR ⟨0, by omega⟩ := by rw [← hEq, pR.apply_symm_apply]
      exact hne this
  have hA0 : A0.map pL.toEmbedding = Finset.univ \ (A1.map pL.toEmbedding) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
      true_and, A0, A1]
    constructor
    · rintro ⟨u, hu, rfl⟩ ⟨u', hu', hEq⟩
      have : u' = u := pL.injective hEq
      subst this
      omega
    · intro hnot
      refine ⟨pL.symm i, ?_, pL.apply_symm_apply i⟩
      by_contra hlt
      have hlt' : (pL.symm i).1 < n / 2 := Nat.lt_of_not_le hlt
      exact hnot ⟨pL.symm i, hlt', pL.apply_symm_apply i⟩
  congr 1
  · rw [← hB1, Finset.prod_map]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Finset.prod_map]
    rfl
  · rw [← hA0, Finset.prod_map]
    rfl

lemma activePattern_subPoly {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m) :
    (activePattern n m).subPoly n m = targetSubPoly n m := by
  classical
  unfold SimpleBipartiteGraph.subPoly
  change MvPolynomial.C (((activePattern n m).autCard : ℚ)⁻¹) *
    (∑ hL : Fin n → Fin n,
      ∑ hR : Fin m → Fin m,
        if Function.Injective hL ∧ Function.Injective hR then
          ∏ uv ∈ Finset.univ.filter
            (fun uv : Fin n × Fin m => (activePattern n m).adj uv.1 uv.2 = true),
            MvPolynomial.X (hL uv.1, hR uv.2)
        else 0) = targetSubPoly n m
  let A1 : Finset (Fin n) := Finset.univ.filter fun u : Fin n => u.1 < n / 2
  let b0 : Fin m := ⟨0, by omega⟩
  let term : Fin m × Finset (Fin n) → MvPolynomial (Fin n × Fin m) ℚ :=
    fun js =>
      (∏ i ∈ js.2, ∏ j ∈ Finset.univ.erase js.1, MvPolynomial.X (i, j)) *
      (∏ i ∈ Finset.univ \ js.2, MvPolynomial.X (i, js.1))
  have hinner : ∀ hL : Fin n → Fin n,
      (∑ hR : Fin m → Fin m,
        if Function.Injective hL ∧ Function.Injective hR then
          ∏ uv ∈ Finset.univ.filter
            (fun uv : Fin n × Fin m => (activePattern n m).adj uv.1 uv.2 = true),
            (MvPolynomial.X (hL uv.1, hR uv.2) : MvPolynomial (Fin n × Fin m) ℚ)
        else 0) =
      if Function.Injective hL then
        ∑ pR : Equiv.Perm (Fin m),
          ∏ uv ∈ Finset.univ.filter
            (fun uv : Fin n × Fin m => (activePattern n m).adj uv.1 uv.2 = true),
            (MvPolynomial.X (hL uv.1, pR uv.2) : MvPolynomial (Fin n × Fin m) ℚ)
      else 0 := by
    intro hL
    by_cases hLi : Function.Injective hL
    · simp only [hLi, true_and]
      exact sum_injective_eq_sum_perm _
    · simp [hLi]
  simp_rw [hinner]
  rw [sum_injective_eq_sum_perm]
  rw [← Finset.sum_product']
  have hrew :
      (∑ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))) ×ˢ
          (Finset.univ : Finset (Equiv.Perm (Fin m))),
        ∏ uv ∈ Finset.univ.filter
          (fun uv : Fin n × Fin m => (activePattern n m).adj uv.1 uv.2 = true),
          (MvPolynomial.X (p.1 uv.1, p.2 uv.2) : MvPolynomial (Fin n × Fin m) ℚ)) =
      ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin m),
        term (p.2 b0, A1.map p.1.toEmbedding) := by
    have huniv :
        (Finset.univ : Finset (Equiv.Perm (Fin n))) ×ˢ
          (Finset.univ : Finset (Equiv.Perm (Fin m))) = Finset.univ := by
      ext p; simp
    rw [huniv]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact activePattern_edgeProd hn hm p.1 p.2
  rw [hrew]
  let Target : Finset (Fin m × Finset (Fin n)) :=
    Finset.univ ×ˢ Finset.powersetCard (n / 2) Finset.univ
  let Φ : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) → Fin m × Finset (Fin n) :=
    fun p => (p.2 b0, A1.map p.1.toEmbedding)
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin m))),
      Φ p ∈ Target := by
    intro p _
    simp only [Target, Φ, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_map, card_leftBlock]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber_card : ∀ js ∈ Target,
      (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) => Φ p = js).card =
        (activePattern n m).autCard := by
    intro ⟨jStar, S⟩ hjs
    have hScard : S.card = n / 2 :=
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp hjs).2).2
    have hA1S : A1.card = S.card := (card_leftBlock n).trans hScard.symm
    obtain ⟨pL0, hpL0⟩ := exists_perm_mapping_finset A1 S hA1S
    let pR0 : Equiv.Perm (Fin m) := Equiv.swap b0 jStar
    have hpR0 : pR0 b0 = jStar := Equiv.swap_apply_left b0 jStar
    have haut_eq :
        (activePattern n m).autCard =
          (Finset.univ.filter fun q : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) =>
            (activePattern n m).IsBipAut q).card := by
      unfold SimpleBipartiteGraph.autCard
      rfl
    rw [haut_eq]
    refine (Finset.card_bij
      (s := Finset.univ.filter fun q : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) =>
        (activePattern n m).IsBipAut q)
      (t := Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) =>
        Φ p = (jStar, S))
      (fun (q : Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) _ => (pL0 * q.1, pR0 * q.2))
      ?_ ?_ ?_).symm
    · intro q hq
      have hAut : (activePattern n m).IsBipAut q := (Finset.mem_filter.mp hq).2
      rcases (activePattern_isBipAut_iff hn hm q).mp hAut with ⟨hqL, hqR⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Φ, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · change pR0 (q.2 b0) = jStar
        rw [hqR, hpR0]
      · have hqA1 : A1.map q.1.toEmbedding = A1 := by
          ext u
          simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter,
            Finset.mem_univ, true_and, A1]
          constructor
          · rintro ⟨w, hw, rfl⟩
            exact (hqL w).mpr hw
          · intro hu
            refine ⟨q.1.symm u, ?_, q.1.apply_symm_apply u⟩
            have := hqL (q.1.symm u)
            rw [q.1.apply_symm_apply] at this
            exact this.mp hu
        rw [← hpL0]
        ext i
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul,
          Function.comp_apply]
        constructor
        · rintro ⟨u, hu, rfl⟩
          refine ⟨q.1 u, ?_, rfl⟩
          rw [← hqA1]
          exact Finset.mem_map.mpr ⟨u, hu, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          rw [← hqA1] at hw
          rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩
          exact ⟨u, hu, rfl⟩
    · intro q₁ _ q₂ _ hEq
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      exact Prod.ext (mul_left_cancel h1) (mul_left_cancel h2)
    · intro p hp
      have hΦ : Φ p = (jStar, S) := (Finset.mem_filter.mp hp).2
      rcases Prod.mk.inj hΦ with ⟨hpR, hpL⟩
      let q : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) := (pL0⁻¹ * p.1, pR0⁻¹ * p.2)
      refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [activePattern_isBipAut_iff hn hm]
        refine ⟨?_, ?_⟩
        · intro u
          have hmem : pL0 ((pL0⁻¹ * p.1) u) ∈ S ↔ u.1 < n / 2 := by
            have hmul : pL0 ((pL0⁻¹ * p.1) u) = p.1 u := by simp
            rw [hmul, ← hpL]
            simp [A1]
          rw [← hpL0] at hmem
          simp only [Finset.mem_map, Equiv.coe_toEmbedding, A1, Finset.mem_filter,
            Finset.mem_univ, true_and] at hmem
          constructor
          · intro hlt
            exact hmem.mp ⟨(pL0⁻¹ * p.1) u, hlt, rfl⟩
          · intro hu
            rcases hmem.mpr hu with ⟨w, hw, hwEq⟩
            have : w = (pL0⁻¹ * p.1) u := pL0.injective hwEq
            rwa [← this]
        · change (pR0⁻¹ * p.2) b0 = b0
          apply pR0.injective
          simp [hpR, hpR0]
      · dsimp [q]
        ext <;> simp
  have hsum_target :
      (∑ js ∈ Target,
        ∑ p ∈ Finset.univ.filter (fun p => Φ p = js), term (Φ p)) =
      ∑ js ∈ Target, ((activePattern n m).autCard : MvPolynomial (Fin n × Fin m) ℚ) * term js := by
    refine Finset.sum_congr rfl fun js hjs => ?_
    have hconst :
        (∑ p ∈ Finset.univ.filter (fun p => Φ p = js), term (Φ p)) =
        ∑ _p ∈ Finset.univ.filter (fun p => Φ p = js), term js := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hconst, Finset.sum_const, hfiber_card js hjs, nsmul_eq_mul]
  rw [hsum_target, ← Finset.mul_sum]
  have haut_pos : 0 < (activePattern n m).autCard := by
    have haut_eq :
        (activePattern n m).autCard =
          (Finset.univ.filter fun q : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) =>
            (activePattern n m).IsBipAut q).card := by
      unfold SimpleBipartiteGraph.autCard
      rfl
    rw [haut_eq]
    exact Finset.card_pos.mpr ⟨(1, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
  have haut_ne : ((activePattern n m).autCard : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt haut_pos)
  have hcast_aut :
      ((activePattern n m).autCard : MvPolynomial (Fin n × Fin m) ℚ) =
        MvPolynomial.C ((activePattern n m).autCard : ℚ) := by
    simp
  rw [hcast_aut, ← mul_assoc, ← map_mul, inv_mul_cancel₀ haut_ne, map_one, one_mul]
  dsimp [Target, targetSubPoly, term]
  rw [Finset.sum_product]

end TruthMines.Results.LogicalVertexCoverSubgraph
