/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.HamiltonianDilutionImpossibility.GraphBlock

/-!
# Disjoint Multi-Block Tensor Products and Super-Exponential Ground-State Packing

This module combines `GraphBlock` instances across pairwise-disjoint qubit blocks covering `Fin n`
and constructs, for each `n`, a finite non-empty code `CodeIdx n` of `2`-local `n`-qubit
Hamiltonians `codeHam n c` with uniform term count `M0 n` (`M0 n / n → +∞`, `M0 n ≤ n ^ 2`),
uniform spectral gap `≥ γBlock = 1 / 5`, unique pure ground state `codeGroundVec n c`, super-
exponential cardinality `2 ^ ((M0 n * Nat.log 2 n) / 2048) ≤ Fintype.card (CodeIdx n)` (for
`n ≥ N_pack`), and pairwise ground-state overlap `≤ (1 - cOverlap) ^ (Nat.log 2 n / 2)`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator Topology ComplexOrder

namespace TruthMines.Results.HamiltonianDilutionImpossibility

open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

noncomputable section

/-! ## Section 1: Star edge set for remainder blocks (`K ≥ 2`) -/

/-- Star graph edge set `{{0, j} | j ≠ 0}` on `Fin K` (`K ≥ 2`), with `K - 1` edges and no
isolated vertices. -/
def starEdgeSet (K : ℕ) (hK : 2 ≤ K) : Finset (Finset (Fin K)) :=
  let v₀ : Fin K := ⟨0, by omega⟩
  ((Finset.univ : Finset (Fin K)).erase v₀).image fun j => ({v₀, j} : Finset (Fin K))

lemma starEdgeSet_valid_and_card (K : ℕ) (hK : 2 ≤ K) :
    IsValidEdgeSet K (starEdgeSet K hK) ∧ (starEdgeSet K hK).card = K - 1 := by
  let v₀ : Fin K := ⟨0, by omega⟩
  let v₁ : Fin K := ⟨1, by omega⟩
  have hv₁_ne : v₁ ≠ v₀ := by intro h; have := congrArg Fin.val h; dsimp [v₀, v₁] at this; omega
  have hv₁_mem : v₁ ∈ (Finset.univ : Finset (Fin K)).erase v₀ :=
    Finset.mem_erase.mpr ⟨hv₁_ne, Finset.mem_univ v₁⟩
  have hinj : Set.InjOn (fun j : Fin K => ({v₀, j} : Finset (Fin K)))
      (((Finset.univ : Finset (Fin K)).erase v₀) : Set (Fin K)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    change ({v₀, j₁} : Finset (Fin K)) = {v₀, j₂} at heq
    have hj₁_ne : j₁ ≠ v₀ := (Finset.mem_erase.mp hj₁).1
    have hmem : j₁ ∈ ({v₀, j₂} : Finset (Fin K)) := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
    rcases Finset.mem_insert.mp hmem with rfl | hsingle
    · exact (hj₁_ne rfl).elim
    · exact Finset.mem_singleton.mp hsingle
  have hcard : (starEdgeSet K hK).card = K - 1 := by
    unfold starEdgeSet
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨?_, ?_, ?_⟩, hcard⟩
  · exact ⟨{v₀, v₁}, Finset.mem_image.mpr ⟨v₁, hv₁_mem, rfl⟩⟩
  · intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    have hj_ne : v₀ ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    exact Finset.card_pair hj_ne
  · intro v
    by_cases hv : v = v₀
    · subst hv
      exact ⟨{v₀, v₁}, Finset.mem_image.mpr ⟨v₁, hv₁_mem, rfl⟩, Finset.mem_insert_self _ _⟩
    · exact ⟨{v₀, v}, Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩, rfl⟩,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩

/-! ## Section 2: Partitioning `Fin n` into `B` disjoint `GraphBlock`s -/

/-- Partition of `Fin n` into `B` pairwise-disjoint blocks of sizes `blockLen b ≥ 2`. -/
structure BlockPartition (n B : ℕ) where
  blockLen : Fin B → ℕ
  len_ge_two : ∀ b : Fin B, 2 ≤ blockLen b
  siteEquiv : (Σ b : Fin B, Fin (blockLen b)) ≃ Fin n

/-- Embedding of block `b` sites into `Fin n`. -/
def BlockPartition.emb {n B : ℕ} (P : BlockPartition n B) (b : Fin B) :
    Fin (P.blockLen b) ↪ Fin n where
  toFun i := P.siteEquiv ⟨b, i⟩
  inj' i₁ i₂ h := by
    have h1 := P.siteEquiv.injective h
    exact eq_of_heq (Sigma.mk.inj h1).2

/-- Support `S_b ⊆ Fin n` of block `b`. -/
def BlockPartition.support {n B : ℕ} (P : BlockPartition n B) (b : Fin B) : Finset (Fin n) :=
  Finset.univ.map (P.emb b)

lemma BlockPartition.pairwise_disjoint {n B : ℕ} (P : BlockPartition n B) :
    Pairwise (fun b₁ b₂ : Fin B => Disjoint (P.support b₁) (P.support b₂)) := by
  intro b₁ b₂ hne
  refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => ?_
  obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp hj₁
  obtain ⟨i₂, _, heq⟩ := Finset.mem_map.mp hj₂
  have hs : (⟨b₂, i₂⟩ : Σ b : Fin B, Fin (P.blockLen b)) = ⟨b₁, i₁⟩ :=
    P.siteEquiv.injective heq
  exact hne (Sigma.mk.inj hs).1.symm

/-- Restricting a global word `x : UniformWord 2 n` to block `b`. -/
def BlockPartition.pullWord {n B : ℕ} (P : BlockPartition n B) (b : Fin B)
    (x : UniformWord 2 n) : UniformWord 2 (P.blockLen b) :=
  fun i => x (P.emb b i)

/-- Equivalence between global `n`-qubit words and tuples of per-block words. -/
def BlockPartition.wordPiEquiv {n B : ℕ} (P : BlockPartition n B) :
    UniformWord 2 n ≃ ((b : Fin B) → UniformWord 2 (P.blockLen b)) where
  toFun x b := P.pullWord b x
  invFun w j := w (P.siteEquiv.symm j).1 (P.siteEquiv.symm j).2
  left_inv x := by
    funext j
    change x (P.siteEquiv ⟨(P.siteEquiv.symm j).1, (P.siteEquiv.symm j).2⟩) = x j
    rw [Sigma.eta, P.siteEquiv.apply_symm_apply]
  right_inv w := by
    funext b i
    change w (P.siteEquiv.symm (P.siteEquiv ⟨b, i⟩)).1
      (P.siteEquiv.symm (P.siteEquiv ⟨b, i⟩)).2 = w b i
    rw [P.siteEquiv.symm_apply_apply]

/-- Equivalence between `UniformWordOn 2 n (P.support b)` and `UniformWord 2 (P.blockLen b)`. -/
def BlockPartition.wordOnSupportEquiv {n B : ℕ} (P : BlockPartition n B) (b : Fin B) :
    UniformWordOn 2 n (P.support b) ≃ UniformWord 2 (P.blockLen b) where
  toFun u i := u ⟨P.emb b i, Finset.mem_map_of_mem (P.emb b) (Finset.mem_univ i)⟩
  invFun w j :=
    w (Classical.choose (Finset.mem_map.mp j.2))
  left_inv u := by
    funext ⟨j, hj⟩
    exact congrArg u (Subtype.ext (Classical.choose_spec (Finset.mem_map.mp hj)).2)
  right_inv w := by
    funext i
    have hj : P.emb b i ∈ P.support b := Finset.mem_map_of_mem (P.emb b) (Finset.mem_univ i)
    exact congrArg w ((P.emb b).injective (Classical.choose_spec (Finset.mem_map.mp hj)).2)

/-- Equivalence between `UniformWordOn 2 n (e.map (P.emb b))` and
`UniformWordOn 2 (P.blockLen b) e` for any local subset `e ⊆ Fin (P.blockLen b)`. -/
def embWordOnEquiv {K n : ℕ} (emb : Fin K ↪ Fin n) (e : Finset (Fin K)) :
    UniformWordOn 2 n (e.map emb) ≃ UniformWordOn 2 K e where
  toFun u i := u ⟨emb i.1, Finset.mem_map_of_mem emb i.2⟩
  invFun w j :=
    w ⟨Classical.choose (Finset.mem_map.mp j.2),
        (Classical.choose_spec (Finset.mem_map.mp j.2)).1⟩
  left_inv u := by
    funext ⟨j, hj⟩
    exact congrArg u (Subtype.ext (Classical.choose_spec (Finset.mem_map.mp hj)).2)
  right_inv w := by
    funext ⟨i, hi⟩
    have hj : emb i ∈ e.map emb := Finset.mem_map_of_mem emb hi
    exact congrArg w (Subtype.ext (emb.injective (Classical.choose_spec (Finset.mem_map.mp hj)).2))

/-- Restriction of a local configuration on `X = e.map (P.emb b)` back to `e`. -/
def BlockPartition.restrictToEdge {n B : ℕ} (P : BlockPartition n B) (b : Fin B)
    (X : Finset (Fin n)) (e : Finset (Fin (P.blockLen b)))
    (hmap : e.map (P.emb b) = X) (u : UniformWordOn 2 n X) :
    UniformWordOn 2 (P.blockLen b) e :=
  fun i => u ⟨P.emb b i.1, hmap ▸ Finset.mem_map_of_mem (P.emb b) i.2⟩

/-- Reindexing a square matrix along an equivalence preserves its `L²` operator norm. -/
lemma l2_opNorm_reindex_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℂ) :
    ‖Matrix.reindex e e A‖ ≤ ‖A‖ := by
  refine l2_opNorm_le_of_mulVec_sq (Matrix.reindex e e A) (norm_nonneg A) fun v => ?_
  have hmul : ∀ b : β, ((Matrix.reindex e e A) *ᵥ v) b = (A *ᵥ (fun a => v (e a))) (e.symm b) := by
    intro b
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e]
    simp
  calc (∑ b : β, ‖((Matrix.reindex e e A) *ᵥ v) b‖ ^ 2)
      = ∑ b : β, ‖(A *ᵥ (fun a => v (e a))) (e.symm b)‖ ^ 2 :=
        Finset.sum_congr rfl fun b _ => by rw [hmul b]
    _ = ∑ a : α, ‖(A *ᵥ (fun a' => v (e a'))) a‖ ^ 2 :=
        Equiv.sum_comp e.symm (fun a => ‖(A *ᵥ (fun a' => v (e a'))) a‖ ^ 2)
    _ ≤ ‖A‖ ^ 2 * ∑ a : α, ‖v (e a)‖ ^ 2 := l2_opNorm_mulVec_sq_le A _
    _ = ‖A‖ ^ 2 * ∑ b : β, ‖v b‖ ^ 2 := by
        rw [Equiv.sum_comp e (fun b => ‖v b‖ ^ 2)]

/-- Reindexing a positive-semidefinite matrix along an equivalence preserves `PosSemidef`. -/
lemma posSemidef_reindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    (Matrix.reindex e e A).PosSemidef :=
  hA.submatrix e.symm

/-- Lifting block `b`'s full operator `M : UniformOp 2 (P.blockLen b)` to `UniformOp 2 n`. -/
def BlockPartition.liftBlockOp {n B : ℕ} (P : BlockPartition n B) (b : Fin B)
    (M : UniformOp 2 (P.blockLen b)) : UniformOp 2 n :=
  spinLift (d := fun _ : Fin n => 2) (P.support b)
    (Matrix.reindex (P.wordOnSupportEquiv b).symm (P.wordOnSupportEquiv b).symm M)

lemma BlockPartition.liftBlockOp_entry_of_eqOutside {n B : ℕ} (P : BlockPartition n B) {b : Fin B}
    (M : UniformOp 2 (P.blockLen b)) {x y : UniformWord 2 n}
    (hEq : EqOutside (d := fun _ : Fin n => 2) (P.support b) x y) :
    P.liftBlockOp b M x y = M (P.pullWord b x) (P.pullWord b y) := by
  unfold BlockPartition.liftBlockOp
  rw [spinLift_entry_of_eqOutside _ hEq]
  rfl

lemma BlockPartition.liftBlockOp_entry_of_not_eqOutside {n B : ℕ} (P : BlockPartition n B)
    {b : Fin B} (M : UniformOp 2 (P.blockLen b)) {x y : UniformWord 2 n}
    (hEq : ¬ EqOutside (d := fun _ : Fin n => 2) (P.support b) x y) :
    P.liftBlockOp b M x y = 0 := by
  unfold BlockPartition.liftBlockOp
  exact spinLift_entry_of_not_eqOutside _ hEq

open Classical in
/-- Assembled `2`-local `n`-qubit Hamiltonian across `B` disjoint blocks carrying edge sets `E b`. -/
def disjointBlocksHam {n B : ℕ} (P : BlockPartition n B)
    (E : (b : Fin B) → Finset (Finset (Fin (P.blockLen b))))
    (hE : ∀ b : Fin B, IsValidEdgeSet (P.blockLen b) (E b)) :
    LocalHamiltonian 2 n 2 :=
  let suppOf : Fin B → Finset (Finset (Fin n)) := fun b =>
    (E b).image (fun e => e.map (P.emb b))
  { supports := Finset.univ.biUnion suppOf
    card_support_le := by
      intro X hX
      obtain ⟨b, _, hbX⟩ := Finset.mem_biUnion.mp hX
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hbX
      rw [Finset.card_map, (hE b).2.1 e he]
    term := fun X =>
      if h : ∃ p : Σ b : Fin B, Finset (Fin (P.blockLen b)),
          p.2 ∈ E p.1 ∧ p.2.map (P.emb p.1) = X then
        let p := Classical.choose h
        let hp := Classical.choose_spec h
        Matrix.of fun u₁ u₂ =>
          graphEdgeTerm (E p.1) (hE p.1) p.2
            (P.restrictToEdge p.1 X p.2 hp.2 u₁)
            (P.restrictToEdge p.1 X p.2 hp.2 u₂)
      else 0
    hermitian_term := by
      intro X _
      dsimp only
      by_cases h : ∃ p : Σ b : Fin B, Finset (Fin (P.blockLen b)),
          p.2 ∈ E p.1 ∧ p.2.map (P.emb p.1) = X
      · simp only [h, ↓reduceDIte]
        let p := Classical.choose h
        let hp := Classical.choose_spec h
        ext u₁ u₂
        have hH := graphEdgeTerm_isHermitian (E p.1) (hE p.1) p.2
        simpa [Matrix.conjTranspose_apply, Matrix.of_apply] using
          congrFun (congrFun hH.eq (P.restrictToEdge p.1 X p.2 hp.2 u₁))
            (P.restrictToEdge p.1 X p.2 hp.2 u₂)
      · simp only [h, ↓reduceDIte]
        exact Matrix.isHermitian_zero }

/-- Product ground-state vector `g_tot(x) = ∏_{b : Fin B} g_b(x|_{S_b})` on `n` qubits. -/
def multiBlockGroundVec {n B : ℕ} (P : BlockPartition n B)
    (E : (b : Fin B) → Finset (Finset (Fin (P.blockLen b))))
    (hE : ∀ b : Fin B, IsValidEdgeSet (P.blockLen b) (E b)) :
    UniformWord 2 n → ℂ :=
  fun x => ∏ b : Fin B, graphBlockGroundVec (E b) (hE b) (P.pullWord b x)

/-- Inner product of two multi-block product states factors across blocks. -/
lemma multiBlockGroundVec_dotProduct {n B : ℕ} (P : BlockPartition n B)
    (E₁ E₂ : (b : Fin B) → Finset (Finset (Fin (P.blockLen b))))
    (hE₁ : ∀ b : Fin B, IsValidEdgeSet (P.blockLen b) (E₁ b))
    (hE₂ : ∀ b : Fin B, IsValidEdgeSet (P.blockLen b) (E₂ b)) :
    star (multiBlockGroundVec P E₁ hE₁) ⬝ᵥ (multiBlockGroundVec P E₂ hE₂) =
      ∏ b : Fin B,
        (star (graphBlockGroundVec (E₁ b) (hE₁ b)) ⬝ᵥ (graphBlockGroundVec (E₂ b) (hE₂ b))) := by
  simp only [dotProduct, multiBlockGroundVec, Pi.star_apply, ← Equiv.sum_comp P.wordPiEquiv.symm]
  have hpull : ∀ (w : (b : Fin B) → UniformWord 2 (P.blockLen b)) (b : Fin B),
      P.pullWord b (P.wordPiEquiv.symm w) = w b :=
    fun w b => congrFun (P.wordPiEquiv.right_inv w) b
  simp_rw [hpull]
  have hprod_mul : ∀ w : (b : Fin B) → UniformWord 2 (P.blockLen b),
      star (∏ b : Fin B, graphBlockGroundVec (E₁ b) (hE₁ b) (w b)) *
        (∏ b : Fin B, graphBlockGroundVec (E₂ b) (hE₂ b) (w b)) =
        ∏ b : Fin B,
          (star (graphBlockGroundVec (E₁ b) (hE₁ b) (w b)) *
            graphBlockGroundVec (E₂ b) (hE₂ b) (w b)) := by
    intro w
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hprod_mul]
  exact (Fintype.prod_sum fun b wb =>
    star (graphBlockGroundVec (E₁ b) (hE₁ b) wb) * graphBlockGroundVec (E₂ b) (hE₂ b) wb).symm

/-- Finite sums of positive-semidefinite matrices are positive-semidefinite. -/
lemma posSemidef_sum {α B : Type*} [Fintype B] [DecidableEq B]
    (s : Finset α) (f : α → Matrix B B ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix B B ℂ).PosSemidef)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun a' ha' => hf a' (Finset.mem_insert_of_mem ha'))

lemma BlockPartition.eqOutside_support_iff {n B : ℕ} (P : BlockPartition n B) (b : Fin B)
    (x y : UniformWord 2 n) :
    EqOutside (d := fun _ : Fin n => 2) (P.support b) x y ↔
      ∀ b' : Fin B, b' ≠ b → P.pullWord b' x = P.pullWord b' y := by
  constructor
  · intro h b' hb'
    funext i
    apply h (P.emb b' i)
    intro hmem
    exact Finset.disjoint_left.mp (P.pairwise_disjoint hb')
      (Finset.mem_map_of_mem (P.emb b') (Finset.mem_univ i)) hmem
  · intro h j hj
    let p := P.siteEquiv.symm j
    have hp : P.siteEquiv p = j := P.siteEquiv.apply_symm_apply j
    have hne : p.1 ≠ b := by
      intro heq
      apply hj
      rw [← hp]
      rcases p with ⟨b', i'⟩
      dsimp at heq
      subst heq
      exact Finset.mem_map_of_mem (P.emb b') (Finset.mem_univ i')
    have hpull := congrFun (h p.1 hne) p.2
    have hemb : P.emb p.1 p.2 = j := by
      change P.siteEquiv ⟨p.1, p.2⟩ = j
      rw [Sigma.eta, hp]
    change x (P.emb p.1 p.2) = y (P.emb p.1 p.2) at hpull
    rwa [hemb] at hpull

lemma BlockPartition.liftBlockOp_supportedOn {n B : ℕ} (P : BlockPartition n B) (b : Fin B)
    (M : UniformOp 2 (P.blockLen b)) :
    SupportedOn (P.support b) (P.liftBlockOp b M) :=
  ⟨_, rfl⟩

lemma BlockPartition.liftBlockOp_one {n B : ℕ} (P : BlockPartition n B) (b : Fin B) :
    P.liftBlockOp b 1 = 1 := by
  unfold BlockPartition.liftBlockOp
  have h1 : Matrix.reindex (P.wordOnSupportEquiv b).symm (P.wordOnSupportEquiv b).symm
      (1 : UniformOp 2 (P.blockLen b)) = 1 := by
    ext u v
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [h1, spinLift_one]

lemma BlockPartition.liftBlockOp_add {n B : ℕ} (P : BlockPartition n B) (b : Fin B)
    (M₁ M₂ : UniformOp 2 (P.blockLen b)) :
    P.liftBlockOp b (M₁ + M₂) = P.liftBlockOp b M₁ + P.liftBlockOp b M₂ := by
  ext x y
  by_cases h : EqOutside (d := fun _ : Fin n => 2) (P.support b) x y
  · simp [P.liftBlockOp_entry_of_eqOutside _ h]
  · simp [P.liftBlockOp_entry_of_not_eqOutside _ h]

lemma BlockPartition.liftBlockOp_sub {n B : ℕ} (P : BlockPartition n B) (b : Fin B)
    (M₁ M₂ : UniformOp 2 (P.blockLen b)) :
    P.liftBlockOp b (M₁ - M₂) = P.liftBlockOp b M₁ - P.liftBlockOp b M₂ := by
  ext x y
  by_cases h : EqOutside (d := fun _ : Fin n => 2) (P.support b) x y
  · simp [P.liftBlockOp_entry_of_eqOutside _ h]
  · simp [P.liftBlockOp_entry_of_not_eqOutside _ h]

lemma BlockPartition.liftBlockOp_smul {n B : ℕ} (P : BlockPartition n B) (b : Fin B)
    (c : ℂ) (M : UniformOp 2 (P.blockLen b)) :
    P.liftBlockOp b (c • M) = c • P.liftBlockOp b M := by
  ext x y
  by_cases h : EqOutside (d := fun _ : Fin n => 2) (P.support b) x y
  · simp [P.liftBlockOp_entry_of_eqOutside _ h]
  · simp [P.liftBlockOp_entry_of_not_eqOutside _ h]

lemma BlockPartition.liftBlockOp_mul {n B : ℕ} (P : BlockPartition n B) (b : Fin B)
    (M₁ M₂ : UniformOp 2 (P.blockLen b)) :
    P.liftBlockOp b (M₁ * M₂) = P.liftBlockOp b M₁ * P.liftBlockOp b M₂ := by
  unfold BlockPartition.liftBlockOp
  rw [← spinLift_mul]
  congr 1
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.mul_apply]
  exact (Equiv.sum_comp (P.wordOnSupportEquiv b) fun w =>
    M₁ (P.wordOnSupportEquiv b u) w * M₂ w (P.wordOnSupportEquiv b v)).symm

lemma BlockPartition.liftBlockOp_conjTranspose {n B : ℕ} (P : BlockPartition n B) (b : Fin B)
    (M : UniformOp 2 (P.blockLen b)) :
    (P.liftBlockOp b M)ᴴ = P.liftBlockOp b Mᴴ := by
  unfold BlockPartition.liftBlockOp
  rw [spinLift_adjoint]
  rfl

lemma BlockPartition.liftBlockOp_posSemidef {n B : ℕ} (P : BlockPartition n B) (b : Fin B)
    {M : UniformOp 2 (P.blockLen b)} (hM : M.PosSemidef) :
    (P.liftBlockOp b M).PosSemidef :=
  spinLift_posSemidef (P.support b) (posSemidef_reindex _ hM)

/-- Union of block supports across indices `< r`. -/
def BlockPartition.prefSupp {n B : ℕ} (P : BlockPartition n B) (r : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun b : Fin B => b.val < r).biUnion P.support

/-- Prefix operator product `∏_{b < r} liftBlockOp b (M b)`. -/
def BlockPartition.prefProd {n B : ℕ} (P : BlockPartition n B)
    (M : (b : Fin B) → UniformOp 2 (P.blockLen b)) :
    (r : ℕ) → r ≤ B → UniformOp 2 n
  | 0, _ => 1
  | r + 1, hr =>
      P.prefProd M r (Nat.le_of_succ_le hr) * P.liftBlockOp ⟨r, hr⟩ (M ⟨r, hr⟩)

lemma BlockPartition.prefProd_supportedOn {n B : ℕ} (P : BlockPartition n B)
    (M : (b : Fin B) → UniformOp 2 (P.blockLen b)) (r : ℕ) (hr : r ≤ B) :
    SupportedOn (P.prefSupp r) (P.prefProd M r hr) := by
  induction r with
  | zero =>
    exact ⟨1, (spinLift_one _).symm⟩
  | succ r ih =>
    have hr' : r ≤ B := Nat.le_of_succ_le hr
    have hsub₁ : P.prefSupp r ⊆ P.prefSupp (r + 1) := by
      intro j hj
      obtain ⟨b, hb, hjb⟩ := Finset.mem_biUnion.mp hj
      have hlt : b.val < r := (Finset.mem_filter.mp hb).2
      exact Finset.mem_biUnion.mpr ⟨b,
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, Nat.lt_succ_of_lt hlt⟩, hjb⟩
    have hsub₂ : P.support ⟨r, hr⟩ ⊆ P.prefSupp (r + 1) := by
      intro j hj
      exact Finset.mem_biUnion.mpr ⟨⟨r, hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self r⟩, hj⟩
    exact supportedOn_mul
      ((ih hr').mono hsub₁)
      ((P.liftBlockOp_supportedOn ⟨r, hr⟩ (M ⟨r, hr⟩)).mono hsub₂)

lemma BlockPartition.prefProd_commute_step {n B : ℕ} (P : BlockPartition n B)
    (M : (b : Fin B) → UniformOp 2 (P.blockLen b)) (r : ℕ) (hr : r + 1 ≤ B) :
    P.prefProd M r (Nat.le_of_succ_le hr) * P.liftBlockOp ⟨r, hr⟩ (M ⟨r, hr⟩) =
      P.liftBlockOp ⟨r, hr⟩ (M ⟨r, hr⟩) * P.prefProd M r (Nat.le_of_succ_le hr) := by
  have hdisj : Disjoint (P.prefSupp r) (P.support ⟨r, hr⟩) := by
    refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => ?_
    obtain ⟨b, hb, hjb⟩ := Finset.mem_biUnion.mp hj₁
    have hlt : b.val < r := (Finset.mem_filter.mp hb).2
    have hne : b ≠ ⟨r, hr⟩ := fun heq => by
      have := congrArg Fin.val heq; dsimp at this; omega
    exact Finset.disjoint_left.mp (P.pairwise_disjoint hne) hjb hj₂
  exact (P.prefProd_supportedOn M r (Nat.le_of_succ_le hr)).commute
    (P.liftBlockOp_supportedOn ⟨r, hr⟩ (M ⟨r, hr⟩)) hdisj

lemma BlockPartition.prefProd_isHermitianProjector {n B : ℕ} (P : BlockPartition n B)
    (M : (b : Fin B) → UniformOp 2 (P.blockLen b))
    (hM : ∀ b : Fin B, IsHermitianProjector (M b)) (r : ℕ) (hr : r ≤ B) :
    IsHermitianProjector (P.prefProd M r hr) := by
  induction r with
  | zero =>
    exact ⟨Matrix.isHermitian_one, mul_one 1⟩
  | succ r ih =>
    have hr' : r ≤ B := Nat.le_of_succ_le hr
    let b_r : Fin B := ⟨r, hr⟩
    let Pi_r := P.prefProd M r hr'
    let Q_r := P.liftBlockOp b_r (M b_r)
    obtain ⟨hPi_H, hPi_idem⟩ := ih hr'
    have hQ_H : Q_r.IsHermitian := by
      change Q_rᴴ = Q_r
      rw [P.liftBlockOp_conjTranspose, (hM b_r).1.eq]
    have hQ_idem : Q_r * Q_r = Q_r := by
      dsimp [Q_r]; rw [← P.liftBlockOp_mul, (hM b_r).2]
    have hcomm : Pi_r * Q_r = Q_r * Pi_r := P.prefProd_commute_step M r hr
    refine ⟨?_, ?_⟩
    · change (Pi_r * Q_r)ᴴ = Pi_r * Q_r
      rw [Matrix.conjTranspose_mul, hQ_H.eq, hPi_H.eq, hcomm]
    · change (Pi_r * Q_r) * (Pi_r * Q_r) = Pi_r * Q_r
      calc (Pi_r * Q_r) * (Pi_r * Q_r)
          = Pi_r * (Q_r * Pi_r) * Q_r := by simp only [Matrix.mul_assoc]
        _ = Pi_r * (Pi_r * Q_r) * Q_r := by rw [← hcomm]
        _ = (Pi_r * Pi_r) * (Q_r * Q_r) := by simp only [Matrix.mul_assoc]
        _ = Pi_r * Q_r := by rw [hPi_idem, hQ_idem]

lemma BlockPartition.prefProd_entry {n B : ℕ} (P : BlockPartition n B)
    (M : (b : Fin B) → UniformOp 2 (P.blockLen b))
    (r : ℕ) (hr : r ≤ B) (x y : UniformWord 2 n) :
    P.prefProd M r hr x y =
      if ∀ (b : Fin B), r ≤ b.val → ∀ i : Fin (P.blockLen b),
          P.pullWord b x i = P.pullWord b y i then
        ∏ b ∈ Finset.univ.filter (fun b : Fin B => b.val < r),
          M b (P.pullWord b x) (P.pullWord b y)
      else 0 := by
  induction r generalizing x y with
  | zero =>
    have hiff : (∀ (b : Fin B), 0 ≤ b.val → ∀ i : Fin (P.blockLen b),
        P.pullWord b x i = P.pullWord b y i) ↔ x = y := by
      constructor
      · intro h
        exact P.wordPiEquiv.injective (funext fun b => funext fun i => h b (Nat.zero_le _) i)
      · rintro rfl _ _ _; rfl
    have hempty : (Finset.univ.filter fun b : Fin B => b.val < 0) = ∅ := by
      ext b; simp
    change (1 : UniformOp 2 n) x y = _
    by_cases hxy : x = y
    · have hcond : ∀ (b : Fin B), 0 ≤ b.val → ∀ i : Fin (P.blockLen b),
          P.pullWord b x i = P.pullWord b y i := hiff.mpr hxy
      rw [ite_eq_left hcond, hempty, Finset.prod_empty, hxy, Matrix.one_apply_eq]
    · have hcond : ¬ ∀ (b : Fin B), 0 ≤ b.val → ∀ i : Fin (P.blockLen b),
          P.pullWord b x i = P.pullWord b y i := fun h => hxy (hiff.mp h)
      rw [ite_eq_right hcond, Matrix.one_apply_ne hxy]
  | succ r ih =>
    have hr' : r ≤ B := Nat.le_of_succ_le hr
    let b_r : Fin B := ⟨r, hr⟩
    let z₀ : UniformWord 2 n :=
      P.wordPiEquiv.symm (fun b => if b.val < r then P.pullWord b y else P.pullWord b x)
    have hz₀_pull : ∀ b : Fin B,
        P.pullWord b z₀ = if b.val < r then P.pullWord b y else P.pullWord b x :=
      fun b => congrFun (P.wordPiEquiv.right_inv _) b
    change (P.prefProd M r hr' * P.liftBlockOp b_r (M b_r)) x y = _
    rw [Matrix.mul_apply, Finset.sum_eq_single z₀]
    · rw [ih hr' x z₀]
      have hleft : ∀ (b : Fin B), r ≤ b.val → ∀ i : Fin (P.blockLen b),
          P.pullWord b x i = P.pullWord b z₀ i := by
        intro b hb i
        rw [hz₀_pull b, ite_eq_right (Nat.not_lt.mpr hb)]
      rw [ite_eq_left hleft]
      have hEqOut_iff :
          EqOutside (d := fun _ : Fin n => 2) (P.support b_r) z₀ y ↔
            ∀ (b : Fin B), r + 1 ≤ b.val → ∀ i : Fin (P.blockLen b),
              P.pullWord b x i = P.pullWord b y i := by
        rw [P.eqOutside_support_iff]
        constructor
        · intro h b hb i
          have hne : b ≠ b_r := fun heq => by
            have := congrArg Fin.val heq; dsimp [b_r] at this; omega
          have hnotlt : ¬ b.val < r := by omega
          have h1 := h b hne
          rw [hz₀_pull b, ite_eq_right hnotlt] at h1
          exact congrFun h1 i
        · intro h b hne
          rw [hz₀_pull b]
          by_cases hlt : b.val < r
          · exact ite_eq_left hlt
          · rw [ite_eq_right hlt]
            have hne_val : b.val ≠ r := fun heq => hne (Fin.ext heq)
            exact funext (h b (by omega))
      by_cases hcond : ∀ (b : Fin B), r + 1 ≤ b.val → ∀ i : Fin (P.blockLen b),
          P.pullWord b x i = P.pullWord b y i
      · rw [P.liftBlockOp_entry_of_eqOutside _ (hEqOut_iff.mpr hcond), ite_eq_left hcond]
        have hprod_eq :
            (∏ b ∈ Finset.univ.filter (fun b : Fin B => b.val < r),
              M b (P.pullWord b x) (P.pullWord b z₀)) =
            (∏ b ∈ Finset.univ.filter (fun b : Fin B => b.val < r),
              M b (P.pullWord b x) (P.pullWord b y)) := by
          refine Finset.prod_congr rfl fun b hb => ?_
          have hlt : b.val < r := (Finset.mem_filter.mp hb).2
          rw [hz₀_pull b, ite_eq_left hlt]
        have hb_r_pull : P.pullWord b_r z₀ = P.pullWord b_r x := by
          rw [hz₀_pull b_r, ite_eq_right (Nat.lt_irrefl r)]
        rw [hprod_eq, hb_r_pull]
        have hfilt : (Finset.univ.filter fun b : Fin B => b.val < r + 1) =
            insert b_r (Finset.univ.filter fun b : Fin B => b.val < r) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hlt
            by_cases heq : b.val = r
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr (by omega)
          · rintro (rfl | hlt)
            · exact Nat.lt_succ_self r
            · exact Nat.lt_succ_of_lt hlt
        have hnotmem : b_r ∉ Finset.univ.filter (fun b : Fin B => b.val < r) := by
          simp [b_r]
        rw [hfilt, Finset.prod_insert hnotmem, mul_comm]
      · have hnotOut : ¬ EqOutside (d := fun _ : Fin n => 2) (P.support b_r) z₀ y :=
          fun h => hcond (hEqOut_iff.mp h)
        rw [P.liftBlockOp_entry_of_not_eqOutside _ hnotOut, ite_eq_right hcond, mul_zero]
    · intro z _ hzne
      rw [ih hr' x z]
      by_cases h1 : ∀ (b : Fin B), r ≤ b.val → ∀ i : Fin (P.blockLen b),
          P.pullWord b x i = P.pullWord b z i
      · by_cases h2 : EqOutside (d := fun _ : Fin n => 2) (P.support b_r) z y
        · exfalso
          apply hzne
          apply P.wordPiEquiv.injective
          funext b
          change P.pullWord b z = P.pullWord b z₀
          rw [hz₀_pull b]
          by_cases hlt : b.val < r
          · rw [ite_eq_left hlt]
            have hne : b ≠ b_r := fun heq => by
              have := congrArg Fin.val heq; dsimp [b_r] at this; omega
            exact (P.eqOutside_support_iff b_r z y).mp h2 b hne
          · rw [ite_eq_right hlt]
            exact funext fun i => (h1 b (Nat.not_lt.mp hlt) i).symm
        · rw [P.liftBlockOp_entry_of_not_eqOutside _ h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · simp

/-- Key structural theorem for `disjointBlocksHam`: exact term count `∑ b, (E b).card`, genuine
`2`-site couplings, `HasStrengthBound 1`, matrix decomposition into `∑ b, liftBlockOp b H_b`,
unique ground-state projector, spectral gap `≥ γBlock = 1 / 5`, `IsQuasiGroundspace`, and
self-simulation. -/
theorem disjointBlocksHam_spec {n B : ℕ} (hn4 : 4 ≤ n) (P : BlockPartition n B)
    (E : (b : Fin B) → Finset (Finset (Fin (P.blockLen b))))
    (hE : ∀ b : Fin B, IsValidEdgeSet (P.blockLen b) (E b)) :
    let H := disjointBlocksHam P E hE
    let g := multiBlockGroundVec P E hE
    let Proj := Matrix.vecMulVec g (star g)
    H.numTerms = (∑ b : Fin B, (E b).card) ∧
    (∀ X ∈ H.supports, X.card = 2 ∧ HasSimultaneousSiteFlip (H.term X)) ∧
    H.HasStrengthBound 1 ∧
    (star g ⬝ᵥ g).re = 1 ∧
    IsRankOneProjector Proj ∧
    γBlock ≤ spectralGap H.matrix ∧
    IsQuasiGroundspace H.matrix Proj (spectralGap H.matrix) 0 ∧
    (∃ V_self : Matrix (UniformWord 2 n) (UniformWord 2 n × Fin 1) ℂ,
      IsEtaLocalizedEncoding 1 0 1 0 V_self ∧
      IncoherentGapSimulates H.matrix Proj (spectralGap H.matrix) H.matrix V_self 0 0 ∧
      CoherentGapSimulates H.matrix Proj (spectralGap H.matrix) H.matrix V_self 0 0) := by
  intro H g Proj
  let suppOf : Fin B → Finset (Finset (Fin n)) := fun b =>
    (E b).image (fun e => e.map (P.emb b))
  have hUniquePair : ∀ {b₁ b₂ : Fin B} {e₁ : Finset (Fin (P.blockLen b₁))}
      {e₂ : Finset (Fin (P.blockLen b₂))},
      e₁ ∈ E b₁ → e₂ ∈ E b₂ → e₁.map (P.emb b₁) = e₂.map (P.emb b₂) →
      (⟨b₁, e₁⟩ : Σ b : Fin B, Finset (Fin (P.blockLen b))) = ⟨b₂, e₂⟩ := by
    intro b₁ b₂ e₁ e₂ he₁ he₂ hmap
    obtain ⟨i₁, hi₁⟩ : e₁.Nonempty :=
      Finset.card_pos.mp (by rw [(hE b₁).2.1 e₁ he₁]; norm_num)
    have hj : P.emb b₁ i₁ ∈ e₂.map (P.emb b₂) := by
      rw [← hmap]; exact Finset.mem_map_of_mem (P.emb b₁) hi₁
    have hb_eq : b₁ = b₂ := by
      by_contra hne
      have hdisj := P.pairwise_disjoint hne
      have hm1 : P.emb b₁ i₁ ∈ P.support b₁ :=
        Finset.mem_map_of_mem (P.emb b₁) (Finset.mem_univ i₁)
      obtain ⟨i₂, _, heq⟩ := Finset.mem_map.mp hj
      have hm2 : P.emb b₁ i₁ ∈ P.support b₂ := by
        rw [← heq]; exact Finset.mem_map_of_mem (P.emb b₂) (Finset.mem_univ i₂)
      exact Finset.disjoint_left.mp hdisj hm1 hm2
    subst hb_eq
    have he_eq : e₁ = e₂ := Finset.map_injective (P.emb b₁) hmap
    subst he_eq; rfl
  have hPairDisj : Pairwise (fun b₁ b₂ : Fin B => Disjoint (suppOf b₁) (suppOf b₂)) := by
    intro b₁ b₂ hne
    refine Finset.disjoint_left.mpr fun X hX₁ hX₂ => ?_
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hX₁
    obtain ⟨e₂, he₂, hmap⟩ := Finset.mem_image.mp hX₂
    have hsig := hUniquePair he₁ he₂ hmap.symm
    exact hne (Sigma.mk.inj hsig).1
  have hNumTerms : H.numTerms = ∑ b : Fin B, (E b).card := by
    change (Finset.univ.biUnion suppOf).card = _
    rw [Finset.card_biUnion (fun b₁ _ b₂ _ hne => hPairDisj hne)]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp [suppOf]
    exact Finset.card_image_of_injective _ (Finset.map_injective (P.emb b))
  have hTermAt : ∀ (b : Fin B) (e : Finset (Fin (P.blockLen b))), e ∈ E b →
      H.term (e.map (P.emb b)) =
        Matrix.reindex (embWordOnEquiv (P.emb b) e).symm (embWordOnEquiv (P.emb b) e).symm
          (graphEdgeTerm (E b) (hE b) e) := by
    intro b e he
    have hex : ∃ p : Σ b' : Fin B, Finset (Fin (P.blockLen b')),
        p.2 ∈ E p.1 ∧ p.2.map (P.emb p.1) = e.map (P.emb b) := ⟨⟨b, e⟩, he, rfl⟩
    have hgen : ∀ (p' : Σ b' : Fin B, Finset (Fin (P.blockLen b')))
        (hp' : p'.2 ∈ E p'.1 ∧ p'.2.map (P.emb p'.1) = e.map (P.emb b)),
        p' = ⟨b, e⟩ →
        (Matrix.of fun (u₁ u₂ : UniformWordOn 2 n (e.map (P.emb b))) =>
          graphEdgeTerm (E p'.1) (hE p'.1) p'.2
            (P.restrictToEdge p'.1 (e.map (P.emb b)) p'.2 hp'.2 u₁)
            (P.restrictToEdge p'.1 (e.map (P.emb b)) p'.2 hp'.2 u₂)) =
        Matrix.reindex (embWordOnEquiv (P.emb b) e).symm (embWordOnEquiv (P.emb b) e).symm
          (graphEdgeTerm (E b) (hE b) e) := by
      rintro ⟨b', e'⟩ hp' hpeq
      cases hpeq
      ext u₁ u₂
      rfl
    dsimp [H, disjointBlocksHam]
    simp only [hex, ↓reduceDIte]
    exact hgen (Classical.choose hex) (Classical.choose_spec hex)
      (hUniquePair (Classical.choose_spec hex).1 he (Classical.choose_spec hex).2)
  have hSupportsFlip : ∀ X ∈ H.supports, X.card = 2 ∧ HasSimultaneousSiteFlip (H.term X) := by
    intro X hX
    obtain ⟨b, _, hbX⟩ := Finset.mem_biUnion.mp hX
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hbX
    obtain ⟨hcard_e, ⟨u, v, huv_diff, huv_nz⟩⟩ := graphBlockHam_supports_flip (E b) (hE b) e he
    change graphEdgeTerm (E b) (hE b) e u v ≠ 0 at huv_nz
    refine ⟨by rw [Finset.card_map, hcard_e], ?_⟩
    rw [hTermAt b e he]
    let eqv := embWordOnEquiv (P.emb b) e
    refine ⟨eqv.symm u, eqv.symm v, ?_, ?_⟩
    · intro j
      exact huv_diff ⟨Classical.choose (Finset.mem_map.mp j.2),
        (Classical.choose_spec (Finset.mem_map.mp j.2)).1⟩
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      change graphEdgeTerm (E b) (hE b) e (eqv (eqv.symm u)) (eqv (eqv.symm v)) ≠ 0
      rw [eqv.apply_symm_apply u, eqv.apply_symm_apply v]
      exact huv_nz
  have hStrength : H.HasStrengthBound 1 := by
    intro X hX
    obtain ⟨b, _, hbX⟩ := Finset.mem_biUnion.mp hX
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hbX
    rw [hTermAt b e he]
    exact le_trans (l2_opNorm_reindex_le _ _)
      (graphBlockHam_strengthBound (E b) (hE b) e he)
  have hMat : H.matrix =
      ∑ b : Fin B, P.liftBlockOp b (graphBlockHam (E b) (hE b)).matrix := by
    change (∑ X ∈ Finset.univ.biUnion suppOf,
        spinLift (d := fun _ : Fin n => 2) X (H.term X)) = _
    rw [Finset.sum_biUnion (fun b₁ _ b₂ _ hne => hPairDisj hne)]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp [suppOf]
    rw [Finset.sum_image (fun e₁ _ e₂ _ h => Finset.map_injective (P.emb b) h)]
    ext x y
    rw [Matrix.sum_apply]
    have hRHS : (graphBlockHam (E b) (hE b)).matrix (P.pullWord b x) (P.pullWord b y) =
        ∑ e ∈ E b,
          spinLift (d := fun _ : Fin (P.blockLen b) => 2) e (graphEdgeTerm (E b) (hE b) e)
            (P.pullWord b x) (P.pullWord b y) := by
      change (∑ e ∈ E b,
        spinLift (d := fun _ : Fin (P.blockLen b) => 2) e (graphEdgeTerm (E b) (hE b) e))
        (P.pullWord b x) (P.pullWord b y) = _
      exact Matrix.sum_apply _ _ _ _
    by_cases hOutB : EqOutside (d := fun _ : Fin n => 2) (P.support b) x y
    · rw [P.liftBlockOp_entry_of_eqOutside _ hOutB, hRHS]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [hTermAt b e he]
      have hEqEdge :
          EqOutside (d := fun _ : Fin n => 2) (e.map (P.emb b)) x y ↔
            EqOutside (d := fun _ : Fin (P.blockLen b) => 2) e
              (P.pullWord b x) (P.pullWord b y) := by
        constructor
        · intro h i hi
          apply h (P.emb b i)
          intro hmem
          obtain ⟨i', hi', heq⟩ := Finset.mem_map.mp hmem
          exact hi (((P.emb b).injective heq) ▸ hi')
        · intro h j hj
          by_cases hjb : j ∈ P.support b
          · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hjb
            have hi : i ∉ e := fun hie => hj (Finset.mem_map_of_mem (P.emb b) hie)
            exact h i hi
          · exact hOutB j hjb
      by_cases hEdge : EqOutside (d := fun _ : Fin (P.blockLen b) => 2) e
          (P.pullWord b x) (P.pullWord b y)
      · rw [spinLift_entry_of_eqOutside _ (hEqEdge.mpr hEdge),
          spinLift_entry_of_eqOutside _ hEdge]
        rfl
      · have hnot : ¬ EqOutside (d := fun _ : Fin n => 2) (e.map (P.emb b)) x y :=
          fun h => hEdge (hEqEdge.mp h)
        rw [spinLift_entry_of_not_eqOutside _ hnot, spinLift_entry_of_not_eqOutside _ hEdge]
    · rw [P.liftBlockOp_entry_of_not_eqOutside _ hOutB]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hnot : ¬ EqOutside (d := fun _ : Fin n => 2) (e.map (P.emb b)) x y := by
        intro h
        apply hOutB
        intro j hj
        apply h j
        intro hmem
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hmem
        exact hj (Finset.mem_map_of_mem (P.emb b) (Finset.mem_univ i))
      exact spinLift_entry_of_not_eqOutside _ hnot
  have hg_unit : (star g ⬝ᵥ g).re = 1 := by
    have hdot : star g ⬝ᵥ g = 1 := by
      rw [multiBlockGroundVec_dotProduct P E E hE hE]
      refine Finset.prod_eq_one fun b _ => ?_
      obtain ⟨_, hnorm_b, _, _, _⟩ := graphBlockGroundVec_spec (E b) (hE b)
      simpa only [Kitaev.overlap, hnorm_b, Complex.ofReal_one] using
        Kitaev.overlap_self (graphBlockGroundVec (E b) (hE b))
    rw [hdot, Complex.one_re]
  have hH_herm : H.matrix.IsHermitian := by
    rw [hMat]
    change (∑ b : Fin B, P.liftBlockOp b (graphBlockHam (E b) (hE b)).matrix)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [P.liftBlockOp_conjTranspose, (graphBlockHam_matrix_isHermitian (E b) (hE b)).eq]
  let H_b : (b : Fin B) → UniformOp 2 (P.blockLen b) :=
    fun b => (graphBlockHam (E b) (hE b)).matrix
  let g_b : (b : Fin B) → UniformWord 2 (P.blockLen b) → ℂ :=
    fun b => graphBlockGroundVec (E b) (hE b)
  let Λ_b : Fin B → ℝ := fun b => groundEnergy (H_b b)
  let Λ_tot : ℝ := ∑ b : Fin B, Λ_b b
  have hBlockEig : ∀ b : Fin B, P.liftBlockOp b (H_b b) *ᵥ g = (Λ_b b : ℂ) • g := by
    intro b
    funext x
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    let upd : UniformWord 2 (P.blockLen b) → UniformWord 2 n := fun u =>
      P.wordPiEquiv.symm (Function.update (P.wordPiEquiv x) b u)
    have hupd_self : ∀ u : UniformWord 2 (P.blockLen b), P.pullWord b (upd u) = u := by
      intro u
      change (P.wordPiEquiv (P.wordPiEquiv.symm (Function.update (P.wordPiEquiv x) b u))) b = u
      rw [P.wordPiEquiv.apply_symm_apply, Function.update_self]
    have hupd_ne : ∀ (u : UniformWord 2 (P.blockLen b)) {b' : Fin B}, b' ≠ b →
        P.pullWord b' (upd u) = P.pullWord b' x := by
      intro u b' hb'
      change (P.wordPiEquiv (P.wordPiEquiv.symm (Function.update (P.wordPiEquiv x) b u))) b' =
        P.pullWord b' x
      rw [P.wordPiEquiv.apply_symm_apply, Function.update_of_ne hb']
      rfl
    have hupd_inj : Function.Injective upd := by
      intro u₁ u₂ heq
      have h1 := hupd_self u₁
      have h2 := hupd_self u₂
      rw [heq] at h1
      exact h1.symm.trans h2
    have hupd_out : ∀ u : UniformWord 2 (P.blockLen b),
        EqOutside (d := fun _ : Fin n => 2) (P.support b) x (upd u) := by
      intro u
      rw [P.eqOutside_support_iff]
      intro b' hb'
      exact (hupd_ne u hb').symm
    have hsum_sub :
        (∑ y : UniformWord 2 n, P.liftBlockOp b (H_b b) x y * g y) =
        ∑ y ∈ Finset.univ.image upd, P.liftBlockOp b (H_b b) x y * g y := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro y _ hy_not
      by_cases hOut : EqOutside (d := fun _ : Fin n => 2) (P.support b) x y
      · exfalso
        apply hy_not
        refine Finset.mem_image.mpr ⟨P.pullWord b y, Finset.mem_univ _, ?_⟩
        apply P.wordPiEquiv.injective
        funext b'
        change P.pullWord b' (upd (P.pullWord b y)) = P.pullWord b' y
        by_cases hb' : b' = b
        · subst hb'; exact hupd_self _
        · rw [hupd_ne _ hb']
          exact (P.eqOutside_support_iff b x y).mp hOut b' hb'
      · rw [P.liftBlockOp_entry_of_not_eqOutside _ hOut, zero_mul]
    rw [hsum_sub, Finset.sum_image (fun u₁ _ u₂ _ h => hupd_inj h)]
    have hterm : ∀ u : UniformWord 2 (P.blockLen b),
        P.liftBlockOp b (H_b b) x (upd u) * g (upd u) =
        (H_b b (P.pullWord b x) u * g_b b u) *
          ∏ b' ∈ Finset.univ.erase b, g_b b' (P.pullWord b' x) := by
      intro u
      rw [P.liftBlockOp_entry_of_eqOutside _ (hupd_out u), hupd_self u]
      have hg_upd : g (upd u) =
          g_b b u * ∏ b' ∈ Finset.univ.erase b, g_b b' (P.pullWord b' x) := by
        change (∏ b' : Fin B, g_b b' (P.pullWord b' (upd u))) = _
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), hupd_self u]
        congr 1
        refine Finset.prod_congr rfl fun b' hb' => ?_
        have hne : b' ≠ b := (Finset.mem_erase.mp hb').1
        rw [hupd_ne u hne]
      rw [hg_upd, mul_assoc]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    have heig_b : (∑ u : UniformWord 2 (P.blockLen b), H_b b (P.pullWord b x) u * g_b b u) =
        (Λ_b b : ℂ) * g_b b (P.pullWord b x) := by
      have hspec := (graphBlockGroundVec_spec (E b) (hE b)).2.2.2.1
      exact congrFun hspec (P.pullWord b x)
    rw [heig_b, mul_assoc]
    congr 1
    change g_b b (P.pullWord b x) *
        (∏ b' ∈ Finset.univ.erase b, g_b b' (P.pullWord b' x)) =
      ∏ b' : Fin B, g_b b' (P.pullWord b' x)
    exact Finset.mul_prod_erase Finset.univ (fun b' => g_b b' (P.pullWord b' x))
      (Finset.mem_univ b)
  have hEig : H.matrix *ᵥ g = (Λ_tot : ℂ) • g := by
    funext x
    rw [hMat]
    have hmv : ((∑ b : Fin B, P.liftBlockOp b (H_b b)) *ᵥ g) x =
        ∑ b : Fin B, (P.liftBlockOp b (H_b b) *ᵥ g) x := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hmv]
    simp_rw [hBlockEig, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul]
    dsimp [Λ_tot]
    push_cast
    rfl
  let M_proj : (b : Fin B) → UniformOp 2 (P.blockLen b) :=
    fun b => Matrix.vecMulVec (g_b b) (star (g_b b))
  have hM_proj : ∀ b : Fin B, IsHermitianProjector (M_proj b) := fun b =>
    isHermitianProjector_vecMulVec (graphBlockGroundVec_spec (E b) (hE b)).1
  let Pi_tot : ℕ → UniformOp 2 n := fun r =>
    if hr : r ≤ B then P.prefProd M_proj r hr else 0
  have hPi_zero : Pi_tot 0 = 1 := by
    have h0 : 0 ≤ B := Nat.zero_le B
    simp only [Pi_tot, h0, ↓reduceDIte]
    rfl
  have hPi_B : Pi_tot B = Proj := by
    have hB : B ≤ B := le_rfl
    simp only [Pi_tot, hB, ↓reduceDIte]
    ext x y
    rw [P.prefProd_entry]
    have hvac : ∀ (b : Fin B), B ≤ b.val → ∀ i : Fin (P.blockLen b),
        P.pullWord b x i = P.pullWord b y i :=
      fun b hb _ => absurd b.isLt (Nat.not_lt.mpr hb)
    rw [ite_eq_left hvac]
    have hfilt : (Finset.univ.filter fun b : Fin B => b.val < B) = Finset.univ := by
      ext b; simp
    rw [hfilt]
    dsimp [M_proj, Proj, g, multiBlockGroundVec]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Finset.prod_mul_distrib]
    rw [← star_prod]
    rfl
  have htele : (∑ b : Fin B, (Pi_tot b.val - Pi_tot (b.val + 1))) = 1 - Proj := by
    rw [Fin.sum_univ_eq_sum_range (fun r => Pi_tot r - Pi_tot (r + 1)) B]
    have hrange : ∀ k : ℕ, (∑ r ∈ Finset.range k, (Pi_tot r - Pi_tot (r + 1))) =
        Pi_tot 0 - Pi_tot k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        abel
    rw [hrange B, hPi_zero, hPi_B]
  have hGapOp : ((H.matrix - (Λ_tot : ℂ) • (1 : UniformOp 2 n)) -
      (γBlock : ℂ) • ((1 : UniformOp 2 n) - Proj)).PosSemidef := by
    have hRewrite : ((H.matrix - (Λ_tot : ℂ) • (1 : UniformOp 2 n)) -
        (γBlock : ℂ) • ((1 : UniformOp 2 n) - Proj)) =
        ∑ b : Fin B,
          ((P.liftBlockOp b (H_b b) - (Λ_b b : ℂ) • (1 : UniformOp 2 n)) -
            (γBlock : ℂ) • (Pi_tot b.val - Pi_tot (b.val + 1))) := by
      rw [hMat, ← htele]
      have hΛ_sum : (Λ_tot : ℂ) • (1 : UniformOp 2 n) =
          ∑ b : Fin B, (Λ_b b : ℂ) • (1 : UniformOp 2 n) := by
        ext x y
        simp [Λ_tot, Matrix.sum_apply, Finset.sum_mul]
      rw [hΛ_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    rw [hRewrite]
    refine posSemidef_sum Finset.univ _ fun b _ => ?_
    let Q_b := P.liftBlockOp b (M_proj b)
    have hD_b : ((P.liftBlockOp b (H_b b) - (Λ_b b : ℂ) • (1 : UniformOp 2 n)) -
        (γBlock : ℂ) • ((1 : UniformOp 2 n) - Q_b)).PosSemidef := by
      have hspec := (graphBlockGroundVec_spec (E b) (hE b)).2.2.2.2
      have hlift := P.liftBlockOp_posSemidef b hspec
      simpa only [P.liftBlockOp_sub, P.liftBlockOp_smul, P.liftBlockOp_one, Q_b, H_b, Λ_b,
        M_proj] using hlift
    have hb_le : b.val ≤ B := le_of_lt b.isLt
    have hb_succ : b.val + 1 ≤ B := b.isLt
    let Pi_r := P.prefProd M_proj b.val hb_le
    have hPi_eq1 : Pi_tot b.val = Pi_r := by simp [Pi_tot, hb_le, Pi_r]
    have hPi_eq2 : Pi_tot (b.val + 1) = Pi_r * Q_b := by
      simp only [Pi_tot, hb_succ, ↓reduceDIte]
      have hfin : (⟨b.val, hb_succ⟩ : Fin B) = b := Fin.ext rfl
      change P.prefProd M_proj b.val hb_le *
          P.liftBlockOp ⟨b.val, hb_succ⟩ (M_proj ⟨b.val, hb_succ⟩) = Pi_r * Q_b
      rw [hfin]
    obtain ⟨hPi_H, hPi_idem⟩ := P.prefProd_isHermitianProjector M_proj hM_proj b.val hb_le
    change Pi_r.IsHermitian at hPi_H
    change Pi_r * Pi_r = Pi_r at hPi_idem
    have hQ_H : Q_b.IsHermitian := by
      change Q_bᴴ = Q_b
      rw [P.liftBlockOp_conjTranspose, (hM_proj b).1.eq]
    have hQ_idem : Q_b * Q_b = Q_b := by
      dsimp [Q_b]; rw [← P.liftBlockOp_mul, (hM_proj b).2]
    have hcomm : Pi_r * Q_b = Q_b * Pi_r := by
      have hc := P.prefProd_commute_step M_proj b.val hb_succ
      have hfin : (⟨b.val, hb_succ⟩ : Fin B) = b := Fin.ext rfl
      simpa only [hfin] using hc
    have hStepPSD : (((1 : UniformOp 2 n) - Q_b) - (Pi_tot b.val - Pi_tot (b.val + 1))).PosSemidef := by
      rw [hPi_eq1, hPi_eq2]
      let W := ((1 : UniformOp 2 n) - Pi_r) * ((1 : UniformOp 2 n) - Q_b)
      have hW_eq : Wᴴ * W = ((1 : UniformOp 2 n) - Q_b) - (Pi_r - Pi_r * Q_b) := by
        have hA_H : ((1 : UniformOp 2 n) - Pi_r)ᴴ = (1 : UniformOp 2 n) - Pi_r := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPi_H.eq]
        have hC_H : ((1 : UniformOp 2 n) - Q_b)ᴴ = (1 : UniformOp 2 n) - Q_b := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ_H.eq]
        have hA_idem : ((1 : UniformOp 2 n) - Pi_r) * ((1 : UniformOp 2 n) - Pi_r) =
            (1 : UniformOp 2 n) - Pi_r := by
          rw [mul_sub, mul_one, sub_mul, one_mul, hPi_idem, sub_self, sub_zero]
        have hC_idem : ((1 : UniformOp 2 n) - Q_b) * ((1 : UniformOp 2 n) - Q_b) =
            (1 : UniformOp 2 n) - Q_b := by
          rw [mul_sub, mul_one, sub_mul, one_mul, hQ_idem, sub_self, sub_zero]
        have hAC_comm : ((1 : UniformOp 2 n) - Pi_r) * ((1 : UniformOp 2 n) - Q_b) =
            ((1 : UniformOp 2 n) - Q_b) * ((1 : UniformOp 2 n) - Pi_r) := by
          rw [sub_mul, one_mul, mul_sub, mul_one, sub_mul, one_mul, mul_sub, mul_one, ← hcomm]
          ext x y; simp only [Matrix.sub_apply]; ring
        dsimp [W]
        rw [Matrix.conjTranspose_mul, hC_H, hA_H]
        calc ((1 : UniformOp 2 n) - Q_b) * ((1 : UniformOp 2 n) - Pi_r) *
              (((1 : UniformOp 2 n) - Pi_r) * ((1 : UniformOp 2 n) - Q_b))
            = ((1 : UniformOp 2 n) - Q_b) *
                (((1 : UniformOp 2 n) - Pi_r) * ((1 : UniformOp 2 n) - Pi_r)) *
                ((1 : UniformOp 2 n) - Q_b) := by simp only [Matrix.mul_assoc]
          _ = (((1 : UniformOp 2 n) - Q_b) * ((1 : UniformOp 2 n) - Pi_r)) *
                ((1 : UniformOp 2 n) - Q_b) := by rw [hA_idem]
          _ = ((1 : UniformOp 2 n) - Pi_r) *
                (((1 : UniformOp 2 n) - Q_b) * ((1 : UniformOp 2 n) - Q_b)) := by
                rw [← hAC_comm, Matrix.mul_assoc]
          _ = ((1 : UniformOp 2 n) - Pi_r) * ((1 : UniformOp 2 n) - Q_b) := by rw [hC_idem]
          _ = ((1 : UniformOp 2 n) - Q_b) - (Pi_r - Pi_r * Q_b) := by
                rw [sub_mul, one_mul, mul_sub, mul_one]
      rw [← hW_eq]
      exact Matrix.posSemidef_conjTranspose_mul_self W
    have hγ_nonneg_C : (0 : ℂ) ≤ (γBlock : ℂ) := by
      rw [Complex.nonneg_iff]
      exact ⟨le_of_lt γBlock_pos, rfl⟩
    have hγ_StepPSD :
        ((γBlock : ℂ) • (((1 : UniformOp 2 n) - Q_b) -
          (Pi_tot b.val - Pi_tot (b.val + 1)))).PosSemidef :=
      hStepPSD.smul hγ_nonneg_C
    have hSumEq :
        ((P.liftBlockOp b (H_b b) - (Λ_b b : ℂ) • (1 : UniformOp 2 n)) -
          (γBlock : ℂ) • ((1 : UniformOp 2 n) - Q_b)) +
        (γBlock : ℂ) • (((1 : UniformOp 2 n) - Q_b) - (Pi_tot b.val - Pi_tot (b.val + 1))) =
        ((P.liftBlockOp b (H_b b) - (Λ_b b : ℂ) • (1 : UniformOp 2 n)) -
          (γBlock : ℂ) • (Pi_tot b.val - Pi_tot (b.val + 1))) := by
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [← hSumEq]
    exact hD_b.add hγ_StepPSD
  have hcard_basis : 2 ≤ Fintype.card (UniformWord 2 n) := by
    have h1 : Fintype.card (UniformWord 2 n) = 2 ^ n := by
      simp [UniformWord, SpinWord]
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨_, hRankOne, hGapGe, hQuasi⟩ :=
    gap_and_quasiGroundspace_of_operator_lower_bound hcard_basis hH_herm hg_unit
      γBlock_pos hEig hGapOp
  exact ⟨hNumTerms, hSupportsFlip, hStrength, hg_unit, hRankOne, hGapGe, hQuasi,
    self_simulation_of_quasiGroundspace hQuasi⟩


/-! ## Section 3: Hamming Sphere-Packing and Super-Exponential Ground-State Code -/

/-- Canonical equivalence `(Σ b : Fin B, Fin (len b)) ≃ Fin (∑ b : Fin B, len b)`. -/
def sigmaFinSumEquiv : (B : ℕ) → (len : Fin B → ℕ) →
    (Σ b : Fin B, Fin (len b)) ≃ Fin (∑ b : Fin B, len b)
  | 0, _ =>
    { toFun := fun ⟨b, _⟩ => Fin.elim0 b
      invFun := fun i => Fin.elim0 i
      left_inv := fun ⟨b, _⟩ => Fin.elim0 b
      right_inv := fun i => Fin.elim0 i }
  | B + 1, len =>
    let eSplit : (Σ b : Fin (B + 1), Fin (len b)) ≃
        (Σ b : Fin B, Fin (len b.castSucc)) ⊕ Fin (len (Fin.last B)) :=
      { toFun := fun ⟨b, i⟩ =>
          if h : b.val < B then
            have hb : b = (⟨b.val, h⟩ : Fin B).castSucc := Fin.ext rfl
            Sum.inl ⟨⟨b.val, h⟩, hb ▸ i⟩
          else
            have hb : b = Fin.last B := Fin.ext (by
              have hlt := b.isLt
              rw [Fin.val_last]
              omega)
            Sum.inr (hb ▸ i)
        invFun := fun s => match s with
          | Sum.inl ⟨b, i⟩ => ⟨b.castSucc, i⟩
          | Sum.inr i => ⟨Fin.last B, i⟩
        left_inv := by
          rintro ⟨b, i⟩
          by_cases h : b.val < B
          · simp only [h, ↓reduceDIte]
            have hgen : ∀ (b₀ : Fin B) (hb : b = b₀.castSucc),
                (⟨b₀.castSucc, hb ▸ i⟩ : Σ b' : Fin (B + 1), Fin (len b')) = ⟨b, i⟩ := by
              rintro b₀ rfl; rfl
            exact hgen ⟨b.val, h⟩ (Fin.ext rfl)
          · simp only [h, ↓reduceDIte]
            have hgen : ∀ (hb : b = Fin.last B),
                (⟨Fin.last B, hb ▸ i⟩ : Σ b' : Fin (B + 1), Fin (len b')) = ⟨b, i⟩ := by
              rintro rfl; rfl
            exact hgen (Fin.ext (by have := b.isLt; rw [Fin.val_last]; omega))
        right_inv := by
          rintro (⟨b, i⟩ | i)
          · have h : b.castSucc.val < B := by rw [Fin.val_castSucc]; exact b.isLt
            simp only [h, ↓reduceDIte]
            rfl
          · have h : ¬ (Fin.last B).val < B := by rw [Fin.val_last]; exact Nat.lt_irrefl B
            simp only [h, ↓reduceDIte] }
    (eSplit.trans
      (Equiv.sumCongr (sigmaFinSumEquiv B (fun b => len b.castSucc)) (Equiv.refl _))).trans
      (finSumFinEquiv.trans (finCongr (Fin.sum_univ_castSucc len).symm))

/-- Generic greedy sphere-packing code existence on a finite ambient `Finset U`. -/
lemma exists_greedy_code {α : Type*} [DecidableEq α]
    (U : Finset α) (bad : α → Finset α) (B_ball : ℕ)
    (hrefl : ∀ x ∈ U, x ∈ bad x)
    (hsym : ∀ x ∈ U, ∀ y ∈ U, y ∈ bad x → x ∈ bad y)
    (hcard : ∀ x ∈ U, (bad x).card ≤ B_ball) :
    ∀ q : ℕ, (∀ r < q, r * B_ball < U.card) →
      ∃ C : Finset α, C.card = q ∧ C ⊆ U ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → y ∉ bad x := by
  intro q
  induction q with
  | zero =>
    intro _
    exact ⟨∅, Finset.card_empty, Finset.empty_subset U, fun _ h => by simp at h⟩
  | succ q ih =>
    intro hlt
    obtain ⟨C, hC_card, hC_sub, hC_pair⟩ := ih (fun r hr => hlt r (Nat.lt_succ_of_lt hr))
    let forb := C.biUnion bad
    have hforb_le : forb.card ≤ q * B_ball := by
      calc forb.card
          ≤ ∑ x ∈ C, (bad x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ C, B_ball := Finset.sum_le_sum fun x hx => hcard x (hC_sub hx)
        _ = C.card * B_ball := by simp
        _ = q * B_ball := by rw [hC_card]
    have hq_lt : q * B_ball < U.card := hlt q (Nat.lt_succ_self q)
    have hne : (U \ forb).Nonempty := by
      by_contra hnot
      have hsub : U ⊆ forb := by
        intro u hu
        by_contra huf
        exact hnot ⟨u, Finset.mem_sdiff.mpr ⟨hu, huf⟩⟩
      have hle : U.card ≤ forb.card := Finset.card_le_card hsub
      omega
    obtain ⟨z, hz⟩ := hne
    have hzU : z ∈ U := (Finset.mem_sdiff.mp hz).1
    have hzNot : z ∉ forb := (Finset.mem_sdiff.mp hz).2
    have hz_not_C : z ∉ C := by
      intro hzC
      exact hzNot (Finset.mem_biUnion.mpr ⟨z, hzC, hrefl z hzU⟩)
    refine ⟨insert z C, by simp [hz_not_C, hC_card],
      Finset.insert_subset_iff.mpr ⟨hzU, hC_sub⟩, ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxC <;>
      rcases Finset.mem_insert.mp hy with rfl | hyC
    · exact (hxy rfl).elim
    · intro hy_bad
      exact hzNot (Finset.mem_biUnion.mpr ⟨y, hyC, hsym x hzU y (hC_sub hyC) hy_bad⟩)
    · intro hz_bad
      exact hzNot (Finset.mem_biUnion.mpr ⟨x, hxC, hz_bad⟩)
    · exact hC_pair x hxC y hyC hxy

/-- Hamming sphere-packing lemma on `(Fin L → Fin R)`: if `q * (2 ^ L * R ^ (L - t)) ≤ R ^ L`
(`1 ≤ L`, `1 ≤ R`, `1 ≤ t ≤ L`), there exist `q` distinct words with pairwise Hamming agreement
strictly less than `t`. -/
lemma hamming_code_exists (L R t q : ℕ) (_hL : 1 ≤ L) (hR : 1 ≤ R)
    (_ht1 : 1 ≤ t) (htL : t ≤ L)
    (hvol : q * (2 ^ L * R ^ (L - t)) ≤ R ^ L) :
    ∃ f : Fin q ↪ (Fin L → Fin R),
      ∀ c₁ c₂ : Fin q, c₁ ≠ c₂ →
        ((Finset.univ : Finset (Fin L)).filter fun i => f c₁ i = f c₂ i).card < t := by
  let U : Finset (Fin L → Fin R) := Finset.univ
  have hU_card : U.card = R ^ L := by
    simp [U]
  let agreeSet : (Fin L → Fin R) → (Fin L → Fin R) → Finset (Fin L) :=
    fun w₁ w₂ => (Finset.univ : Finset (Fin L)).filter fun i => w₁ i = w₂ i
  let bad : (Fin L → Fin R) → Finset (Fin L → Fin R) :=
    fun w => U.filter fun w' => t ≤ (agreeSet w w').card
  let B_ball : ℕ := 2 ^ L * R ^ (L - t)
  have hrefl : ∀ w ∈ U, w ∈ bad w := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨hw, ?_⟩
    have h1 : agreeSet w w = Finset.univ := by ext i; simp [agreeSet]
    rw [h1, Finset.card_univ, Fintype.card_fin]
    exact htL
  have hsym : ∀ w₁ ∈ U, ∀ w₂ ∈ U, w₂ ∈ bad w₁ → w₁ ∈ bad w₂ := by
    intro w₁ hw₁ w₂ _ hw₂
    refine Finset.mem_filter.mpr ⟨hw₁, ?_⟩
    have h1 : agreeSet w₂ w₁ = agreeSet w₁ w₂ := by ext i; simp [agreeSet, eq_comm]
    rw [h1]
    exact (Finset.mem_filter.mp hw₂).2
  have hcard : ∀ w ∈ U, (bad w).card ≤ B_ball := by
    intro w _
    let Ts := (Finset.univ : Finset (Fin L)).powersetCard t
    let slice : Finset (Fin L) → Finset (Fin L → Fin R) :=
      fun T => Finset.univ.filter fun w' : Fin L → Fin R => ∀ i ∈ T, w' i = w i
    have hsub : bad w ⊆ Ts.biUnion slice := by
      intro w' hw'
      have ht_le : t ≤ (agreeSet w w').card := (Finset.mem_filter.mp hw').2
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq ht_le
      refine Finset.mem_biUnion.mpr ⟨T, ?_, ?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT_card⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ w', fun i hiT => ?_⟩
        exact ((Finset.mem_filter.mp (hT_sub hiT)).2).symm
    have hslice_card : ∀ T ∈ Ts, (slice T).card = R ^ (L - t) := by
      intro T hT
      have hT_card : T.card = t := (Finset.mem_powersetCard.mp hT).2
      let extW : ({i : Fin L // i ∉ T} → Fin R) → (Fin L → Fin R) :=
        fun z i => if hi : i ∈ T then w i else z ⟨i, hi⟩
      have hext_inj : Function.Injective extW := by
        intro z₁ z₂ heq
        funext ⟨i, hi⟩
        have h := congrFun heq i
        simpa [extW, hi] using h
      have himg : Finset.univ.image extW = slice T := by
        ext w'
        simp only [Finset.mem_image, Finset.mem_univ, true_and, slice, Finset.mem_filter]
        constructor
        · rintro ⟨z, rfl⟩ i hi
          simp [extW, hi]
        · intro hw'
          refine ⟨fun j => w' j.1, ?_⟩
          funext i
          by_cases hi : i ∈ T
          · simp [extW, hi, hw' i hi]
          · simp [extW, hi]
      rw [← himg, Finset.card_image_of_injective _ hext_inj, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin]
      congr 1
      have hcard_compl : Fintype.card {i : Fin L // i ∉ T} =
          ((Finset.univ : Finset (Fin L)) \ T).card := by
        have hfilt : ((Finset.univ : Finset (Fin L)).filter (· ∉ T)) =
            (Finset.univ : Finset (Fin L)) \ T := by
          ext i; simp
        rw [Fintype.card_subtype, hfilt]
      rw [hcard_compl]
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
      rw [hT_card, Finset.card_univ, Fintype.card_fin] at hadd
      omega
    have hTs_le : Ts.card ≤ 2 ^ L := by
      have hsub_pow : Ts ⊆ (Finset.univ : Finset (Fin L)).powerset := fun T hT =>
        Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
      calc Ts.card
          ≤ ((Finset.univ : Finset (Fin L)).powerset).card := Finset.card_le_card hsub_pow
        _ = 2 ^ L := by simp
    calc (bad w).card
        ≤ (Ts.biUnion slice).card := Finset.card_le_card hsub
      _ ≤ ∑ T ∈ Ts, (slice T).card := Finset.card_biUnion_le
      _ = ∑ _T ∈ Ts, R ^ (L - t) := Finset.sum_congr rfl hslice_card
      _ = Ts.card * R ^ (L - t) := by simp
      _ ≤ 2 ^ L * R ^ (L - t) := Nat.mul_le_mul_right _ hTs_le
  have hB_pos : 0 < B_ball := by
    dsimp [B_ball]
    have h1 : 0 < 2 ^ L := Nat.pos_of_ne_zero (by positivity)
    have h2 : 0 < R ^ (L - t) := Nat.pow_pos (by omega)
    exact Nat.mul_pos h1 h2
  obtain ⟨C, hC_card, _, hC_pair⟩ := exists_greedy_code U bad B_ball hrefl hsym hcard q (by
    intro r hr
    rw [hU_card]
    have hr1 : r + 1 ≤ q := hr
    calc r * B_ball
        < (r + 1) * B_ball := by
          rw [Nat.add_mul, one_mul]
          omega
      _ ≤ q * B_ball := Nat.mul_le_mul_right B_ball hr1
      _ ≤ R ^ L := hvol)
  let eC : Fin q ≃ {w // w ∈ C} := (finCongr hC_card.symm).trans C.equivFin.symm
  refine ⟨⟨fun c => (eC c).1, fun c₁ c₂ h => eC.injective (Subtype.ext h)⟩, ?_⟩
  intro c₁ c₂ hne
  have h1_mem : (eC c₁).1 ∈ C := (eC c₁).2
  have h2_mem : (eC c₂).1 ∈ C := (eC c₂).2
  have h12_ne : (eC c₁).1 ≠ (eC c₂).1 := fun h => hne (eC.injective (Subtype.ext h))
  have hnot_bad := hC_pair (eC c₁).1 h1_mem (eC c₂).1 h2_mem h12_ne
  have hnot_le : ¬ t ≤ (agreeSet (eC c₁).1 (eC c₂).1).card := by
    intro hle
    exact hnot_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  exact Nat.lt_of_not_le hnot_le

/-! ### Base matching and bipartite slot edges on `Fin (2 * s)` -/

/-- Base perfect-matching edge `{j, s + j}` on `Fin (2 * s)`. -/
def baseMatchEdge (s : ℕ) (j : Fin s) : Finset (Fin (2 * s)) :=
  {⟨j.val, by omega⟩, ⟨s + j.val, by omega⟩}

/-- Fixed base matching `{{j, s + j} | j : Fin s}` of size `s` covering all `2 * s` vertices. -/
def baseMatching (s : ℕ) : Finset (Finset (Fin (2 * s))) :=
  Finset.univ.image (baseMatchEdge s)

/-- Off-diagonal bipartite edge `{j, s + ((j + 1 + b * R + r) % s)}` on `Fin (2 * s)`. -/
def slotEdge (s R : ℕ) (hs : 2 ≤ s) (p : Fin s × Fin R) (r : Fin R) : Finset (Fin (2 * s)) :=
  let w_idx := (p.1.val + (1 + p.2.val * R + r.val)) % s
  have hw : w_idx < s := Nat.mod_lt _ (by omega)
  {⟨p.1.val, by omega⟩, ⟨s + w_idx, by omega⟩}

/-- Edge set `M_base(s) ∪ {slotEdge p (w p) | p : Fin s × Fin R}` of size `s + s * R`. -/
def edgeSetOfWord (s R : ℕ) (hs : 2 ≤ s) (w : Fin (s * R) → Fin R) :
    Finset (Finset (Fin (2 * s))) :=
  baseMatching s ∪
    Finset.univ.image (fun p : Fin s × Fin R => slotEdge s R hs p (w (finProdFinEquiv p)))

lemma edgeSetOfWord_spec (s R : ℕ) (hs : 2 ≤ s) (hR1 : 1 ≤ R) (hR_sq : R * R ≤ s - 1) :
    (∀ w : Fin (s * R) → Fin R,
      IsValidEdgeSet (2 * s) (edgeSetOfWord s R hs w) ∧
      (edgeSetOfWord s R hs w).card = s + s * R) ∧
    (∀ w₁ w₂ : Fin (s * R) → Fin R,
      (edgeSetOfWord s R hs w₁ ∩ edgeSetOfWord s R hs w₂).card =
        s + ((Finset.univ : Finset (Fin (s * R))).filter fun idx => w₁ idx = w₂ idx).card) := by
  have hbase_inj : Function.Injective (baseMatchEdge s) := by
    intro j₁ j₂ heq
    have hmem : (⟨j₁.val, by omega⟩ : Fin (2 * s)) ∈ baseMatchEdge s j₂ := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact Fin.ext (Fin.mk.inj h1)
    · have hval := Fin.mk.inj (Finset.mem_singleton.mp h2)
      omega
  have hbase_card : (baseMatching s).card = s := by
    unfold baseMatching
    rw [Finset.card_image_of_injective _ hbase_inj, Finset.card_univ, Fintype.card_fin]
  have hΔ_bounds : ∀ (b r : Fin R),
      1 ≤ 1 + b.val * R + r.val ∧ 1 + b.val * R + r.val ≤ s - 1 := by
    intro b r
    have h1 : b.val * R ≤ (R - 1) * R := Nat.mul_le_mul_right R (by omega)
    have h2 : (R - 1) * R + (R - 1) = R * R - 1 := by
      cases R with
      | zero => omega
      | succ R' => simp [Nat.succ_mul]
    omega
  have hmod_ne : ∀ (a Δ : ℕ), a < s → 1 ≤ Δ → Δ ≤ s - 1 → (a + Δ) % s ≠ a := by
    intro a Δ ha hΔ1 hΔ2
    by_cases hlt : a + Δ < s
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have hsub : (a + Δ) % s = a + Δ - s := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub]; omega
  have hmod_inj : ∀ (a Δ₁ Δ₂ : ℕ), a < s → 1 ≤ Δ₁ → Δ₁ ≤ s - 1 →
      1 ≤ Δ₂ → Δ₂ ≤ s - 1 → (a + Δ₁) % s = (a + Δ₂) % s → Δ₁ = Δ₂ := by
    intro a Δ₁ Δ₂ ha h11 h12 h21 h22 heq
    by_cases hlt₁ : a + Δ₁ < s <;> by_cases hlt₂ : a + Δ₂ < s
    · rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at heq; omega
    · rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at heq
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hlt₂] at heq
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq
      omega
  have hslot_ne_base : ∀ (p : Fin s × Fin R) (r : Fin R) (j : Fin s),
      slotEdge s R hs p r ≠ baseMatchEdge s j := by
    intro p r j heq
    have hmem₁ : (⟨p.1.val, by omega⟩ : Fin (2 * s)) ∈ baseMatchEdge s j := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    have hpj : p.1.val = j.val := by
      rcases Finset.mem_insert.mp hmem₁ with h1 | h2
      · exact Fin.mk.inj h1
      · have hval := Fin.mk.inj (Finset.mem_singleton.mp h2); omega
    let Δ := 1 + p.2.val * R + r.val
    have hw : (p.1.val + Δ) % s < s := Nat.mod_lt _ (by omega)
    have hmem₂ : (⟨s + (p.1.val + Δ) % s, by omega⟩ : Fin (2 * s)) ∈ baseMatchEdge s j := by
      rw [← heq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hmod_eq : (p.1.val + Δ) % s = p.1.val := by
      rcases Finset.mem_insert.mp hmem₂ with h1 | h2
      · have hval := Fin.mk.inj h1; omega
      · have hval := Fin.mk.inj (Finset.mem_singleton.mp h2); omega
    exact hmod_ne p.1.val Δ p.1.isLt (hΔ_bounds p.2 r).1 (hΔ_bounds p.2 r).2 hmod_eq
  have hslot_inj : ∀ (p₁ p₂ : Fin s × Fin R) (r₁ r₂ : Fin R),
      slotEdge s R hs p₁ r₁ = slotEdge s R hs p₂ r₂ → p₁ = p₂ ∧ r₁ = r₂ := by
    intro p₁ p₂ r₁ r₂ heq
    have hmem₁ : (⟨p₁.1.val, by omega⟩ : Fin (2 * s)) ∈ slotEdge s R hs p₂ r₂ := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    have hp_fst : p₁.1 = p₂.1 := by
      rcases Finset.mem_insert.mp hmem₁ with h1 | h2
      · exact Fin.ext (Fin.mk.inj h1)
      · have hval := Fin.mk.inj (Finset.mem_singleton.mp h2); omega
    have hw₁ : (p₁.1.val + (1 + p₁.2.val * R + r₁.val)) % s < s := Nat.mod_lt _ (by omega)
    have hmem₂ :
        (⟨s + (p₁.1.val + (1 + p₁.2.val * R + r₁.val)) % s, by omega⟩ : Fin (2 * s)) ∈
        slotEdge s R hs p₂ r₂ := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hmod_eq :
        (p₁.1.val + (1 + p₁.2.val * R + r₁.val)) % s =
          (p₁.1.val + (1 + p₂.2.val * R + r₂.val)) % s := by
      rcases Finset.mem_insert.mp hmem₂ with h1 | h2
      · have hval := Fin.mk.inj h1; omega
      · have hval := Fin.mk.inj (Finset.mem_singleton.mp h2)
        rw [← hp_fst] at hval
        omega
    have hΔ_eq : 1 + p₁.2.val * R + r₁.val = 1 + p₂.2.val * R + r₂.val :=
      hmod_inj p₁.1.val _ _ p₁.1.isLt
        (hΔ_bounds p₁.2 r₁).1 (hΔ_bounds p₁.2 r₁).2
        (hΔ_bounds p₂.2 r₂).1 (hΔ_bounds p₂.2 r₂).2 hmod_eq
    have hb_eq : p₁.2.val = p₂.2.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm : (p₁.2.val + 1) * R ≤ p₂.2.val * R := Nat.mul_le_mul_right R hlt
        rw [Nat.add_mul, one_mul] at hm
        have hr_lt : r₁.val < R := r₁.isLt
        omega
      · have hm : (p₂.2.val + 1) * R ≤ p₁.2.val * R := Nat.mul_le_mul_right R hgt
        rw [Nat.add_mul, one_mul] at hm
        have hr_lt : r₂.val < R := r₂.isLt
        omega
    have hr_eq : r₁.val = r₂.val := by
      rw [hb_eq] at hΔ_eq
      omega
    exact ⟨Prod.ext hp_fst (Fin.ext hb_eq), Fin.ext hr_eq⟩
  let slotImg : (Fin (s * R) → Fin R) → Finset (Finset (Fin (2 * s))) :=
    fun w => Finset.univ.image (fun p : Fin s × Fin R => slotEdge s R hs p (w (finProdFinEquiv p)))
  have hdisj_base : ∀ w : Fin (s * R) → Fin R, Disjoint (baseMatching s) (slotImg w) := by
    intro w
    refine Finset.disjoint_left.mpr fun e he₁ he₂ => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨p, _, heq⟩ := Finset.mem_image.mp he₂
    exact hslot_ne_base p (w (finProdFinEquiv p)) j heq
  refine ⟨?_, ?_⟩
  · intro w
    have hinj_w : Function.Injective
        (fun p : Fin s × Fin R => slotEdge s R hs p (w (finProdFinEquiv p))) :=
      fun p₁ p₂ h => (hslot_inj p₁ p₂ _ _ h).1
    have hcard_w : (edgeSetOfWord s R hs w).card = s + s * R := by
      change (baseMatching s ∪ slotImg w).card = s + s * R
      rw [Finset.card_union_of_disjoint (hdisj_base w), hbase_card]
      dsimp [slotImg]
      rw [Finset.card_image_of_injective _ hinj_w, Finset.card_univ]
      simp
    refine ⟨⟨?_, ?_, ?_⟩, hcard_w⟩
    · exact ⟨baseMatchEdge s ⟨0, by omega⟩, Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    · intro e he
      rcases Finset.mem_union.mp he with hb | hs_img
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        refine Finset.card_pair ?_
        intro h; have hv := Fin.mk.inj h; omega
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs_img
        refine Finset.card_pair ?_
        intro h; have hv := Fin.mk.inj h; omega
    · intro v
      by_cases hv : v.val < s
      · refine ⟨baseMatchEdge s ⟨v.val, hv⟩,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
        have hveq : (⟨v.val, by omega⟩ : Fin (2 * s)) = v := Fin.ext rfl
        simp [baseMatchEdge, hveq]
      · have hvs : v.val - s < s := by omega
        refine ⟨baseMatchEdge s ⟨v.val - s, hvs⟩,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
        have hveq : (⟨s + (v.val - s), by omega⟩ : Fin (2 * s)) = v :=
          Fin.ext (by dsimp; omega)
        simp [baseMatchEdge, hveq]
  · intro w₁ w₂
    have hinter_eq : edgeSetOfWord s R hs w₁ ∩ edgeSetOfWord s R hs w₂ =
        baseMatching s ∪ (slotImg w₁ ∩ slotImg w₂) := by
      change (baseMatching s ∪ slotImg w₁) ∩ (baseMatching s ∪ slotImg w₂) = _
      ext e
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨(hb | h1), (hb2 | h2)⟩
        · exact Or.inl hb
        · exact Or.inl hb
        · exact Or.inl hb2
        · exact Or.inr ⟨h1, h2⟩
      · rintro (hb | ⟨h1, h2⟩)
        · exact ⟨Or.inl hb, Or.inl hb⟩
        · exact ⟨Or.inr h1, Or.inr h2⟩
    have hdisj_inter : Disjoint (baseMatching s) (slotImg w₁ ∩ slotImg w₂) :=
      (hdisj_base w₁).mono_right Finset.inter_subset_left
    have hslot_inter : slotImg w₁ ∩ slotImg w₂ =
        ((Finset.univ : Finset (Fin s × Fin R)).filter
          fun p => w₁ (finProdFinEquiv p) = w₂ (finProdFinEquiv p)).image
          (fun p => slotEdge s R hs p (w₁ (finProdFinEquiv p))) := by
      ext e
      simp only [slotImg, Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨p₁, rfl⟩, ⟨p₂, heq⟩⟩
        obtain ⟨hp, hr⟩ := hslot_inj p₂ p₁ _ _ heq
        subst hp
        exact ⟨p₂, hr.symm, rfl⟩
      · rintro ⟨p, hw_eq, rfl⟩
        exact ⟨⟨p, rfl⟩, ⟨p, by rw [hw_eq]⟩⟩
    have hinj_w₁ : Function.Injective
        (fun p : Fin s × Fin R => slotEdge s R hs p (w₁ (finProdFinEquiv p))) :=
      fun p₁ p₂ h => (hslot_inj p₁ p₂ _ _ h).1
    rw [hinter_eq, Finset.card_union_of_disjoint hdisj_inter, hbase_card, hslot_inter,
      Finset.card_image_of_injective _ hinj_w₁]
    congr 1
    have hbij : ((Finset.univ : Finset (Fin s × Fin R)).filter
          fun p => w₁ (finProdFinEquiv p) = w₂ (finProdFinEquiv p)).map
          finProdFinEquiv.toEmbedding =
        ((Finset.univ : Finset (Fin (s * R))).filter fun idx => w₁ idx = w₂ idx) := by
      ext idx
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact hp
      · intro hidx
        refine ⟨finProdFinEquiv.symm idx, ?_, finProdFinEquiv.apply_symm_apply idx⟩
        rwa [finProdFinEquiv.apply_symm_apply]
    rw [← hbij, Finset.card_map]

/-! ### Packing parameters and global code `CodeIdx n` -/

/-- Packing threshold `N_pack = 2 ^ 64` above which the multi-block super-exponential packing
regime activates (`Nat.log 2 n ≥ 64`). -/
def N_pack : ℕ := 2 ^ 64

/-- Number of main packing blocks `k = Nat.log 2 n`. -/
abbrev packK (n : ℕ) : ℕ := Nat.log 2 n

/-- Half-length `s = (n - 2) / (2 * k)` of each main packing block (`blockLen = 2 * s`). -/
abbrev packS (n : ℕ) : ℕ := (n - 2) / (2 * packK n)

/-- Length `r_rem = n - 2 * s * k` of the remainder block. -/
abbrev packRem (n : ℕ) : ℕ := n - 2 * packS n * packK n

/-- Bipartite bucket size `R_s = Nat.sqrt (s - 1)`. -/
abbrev packR (n : ℕ) : ℕ := Nat.sqrt (packS n - 1)

/-- Number of variable edges `m₁ = s * R_s` per main packing block. -/
abbrev packM1 (n : ℕ) : ℕ := packS n * packR n

/-- Target number of `2`-local interaction terms `M₀(n)` of every Hamiltonian in `CodeIdx n`. -/
def M0 (n : ℕ) : ℕ :=
  if n < 4 then 0
  else if n < N_pack then n - 1
  else packK n * (packS n + packM1 n) + (packRem n - 1)

/-- Cardinality of the ground-state packing code `CodeIdx n`. -/
def codeSize (n : ℕ) : ℕ :=
  if n < N_pack then 1
  else 2 ^ ((M0 n * Nat.log 2 n) / 2048)

lemma codeSize_pos (n : ℕ) : 0 < codeSize n := by
  unfold codeSize
  split_ifs
  · norm_num
  · exact Nat.pos_of_ne_zero (by positivity)

/-- Index type of the `n`-qubit `2`-local Hamiltonian packing code at size `n`. -/
abbrev CodeIdx (n : ℕ) : Type := Fin (codeSize n)

instance codeIdx_nonempty (n : ℕ) : Nonempty (CodeIdx n) :=
  ⟨⟨0, codeSize_pos n⟩⟩

private lemma eight_mul_le_two_pow (m : ℕ) (hm : 16 ≤ m) : 8 * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h16 : 16 ≤ m
    · have h1 := ih h16
      rw [Nat.pow_succ]
      omega
    · have hm15 : m = 15 := by omega
      subst hm15
      norm_num

/-- Arithmetic parameter bounds in the packing regime `N_pack ≤ n`. -/
lemma packing_params_bounds {n : ℕ} (hn : N_pack ≤ n) :
    64 ≤ packK n ∧
    2 ≤ packS n ∧
    2 ^ (packK n / 2) + 1 ≤ packS n ∧
    2 * packS n * packK n ≤ n ∧
    2 ≤ packRem n ∧ packRem n ≤ 2 * packK n + 1 ∧
    2 ^ (packK n / 4) ≤ packR n ∧
    65536 ≤ packR n ∧
    65536 ≤ packM1 n ∧
    packR n * packR n ≤ packS n - 1 ∧
    n * 2 ^ (packK n / 4) ≤ 8 * M0 n ∧
    M0 n ≤ 3 * (packK n * packM1 n) ∧
    M0 n ≤ n ^ 2 ∧
    (2 ^ ((packK n / 8) * (packM1 n / 4))) *
      (2 ^ packM1 n * (packR n) ^ (packM1 n - (packM1 n / 4 + 1))) ≤
      (packR n) ^ (packM1 n) ∧
    (2 ^ ((M0 n * packK n) / 2048)) *
      (2 ^ packK n * (2 ^ ((packK n / 8) * (packM1 n / 4))) ^ (packK n - (packK n - packK n / 2))) ≤
      (2 ^ ((packK n / 8) * (packM1 n / 4))) ^ (packK n) := by
  have hn_ge4 : 4 ≤ n := by unfold N_pack at hn; omega
  have hk64 : 64 ≤ packK n := Nat.le_log_of_pow_le (by norm_num) hn
  have hpow_le : 2 ^ packK n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2k_le : 2 * packK n ≤ 2 ^ (packK n / 2 - 1) := by
    have hm16 : 16 ≤ packK n / 2 - 1 := by omega
    have h1 := eight_mul_le_two_pow (packK n / 2 - 1) hm16
    omega
  have hs_lower : 2 ^ (packK n / 2) + 1 ≤ packS n := by
    unfold packS
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hmul1 : (2 ^ (packK n / 2) + 1) * (2 * packK n) ≤
        (2 ^ (packK n / 2) + 1) * 2 ^ (packK n / 2 - 1) :=
      Nat.mul_le_mul_left _ h2k_le
    have hpow_prod : 2 ^ (packK n / 2) * 2 ^ (packK n / 2 - 1) ≤ 2 ^ (packK n - 1) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow_half : 2 ^ (packK n / 2 - 1) + 2 ≤ 2 ^ (packK n - 1) := by
      have hle : 2 ^ (packK n / 2 - 1) * 2 ^ 1 ≤ 2 ^ (packK n - 1) := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos : 2 ≤ 2 ^ (packK n / 2 - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (packK n / 2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hkm1_ge2 : 2 ≤ 2 ^ (packK n - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (packK n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2k_split : 2 ^ (packK n - 1) + 2 ^ (packK n - 1) = 2 ^ packK n := by
      have hk1 : packK n = (packK n - 1) + 1 := by omega
      conv_rhs => rw [hk1, Nat.pow_succ]
      omega
    have hadd_dist : (2 ^ (packK n / 2) + 1) * 2 ^ (packK n / 2 - 1) =
        2 ^ (packK n / 2) * 2 ^ (packK n / 2 - 1) + 2 ^ (packK n / 2 - 1) := by ring
    omega
  have hs2 : 2 ≤ packS n := by
    have h1 : 1 ≤ 2 ^ (packK n / 2) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hdiv_mod := Nat.div_add_mod (n - 2) (2 * packK n)
  have hmod_lt : (n - 2) % (2 * packK n) < 2 * packK n :=
    Nat.mod_lt (n - 2) (by omega)
  have h2sk_eq : 2 * packS n * packK n + (n - 2) % (2 * packK n) = n - 2 := by
    have hcomm : (2 * packK n) * packS n = 2 * packS n * packK n := by ring
    unfold packS at hcomm ⊢
    omega
  have h2sk_le_n : 2 * packS n * packK n ≤ n := by omega
  have hr_ge : 2 ≤ packRem n := by unfold packRem; omega
  have hr_le : packRem n ≤ 2 * packK n + 1 := by unfold packRem; omega
  have hR_lower : 2 ^ (packK n / 4) ≤ packR n := by
    unfold packR
    refine Nat.le_sqrt.mpr ?_
    rw [← Nat.pow_add]
    calc 2 ^ (packK n / 4 + packK n / 4)
        ≤ 2 ^ (packK n / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ packS n - 1 := by omega
  have hR_65536 : 65536 ≤ packR n := by
    have h16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
    rw [h16]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hR_lower
  have hm1_ge : 65536 ≤ packM1 n := by
    calc 65536 = 1 * 65536 := by norm_num
      _ ≤ packS n * packR n := Nat.mul_le_mul (by omega) hR_65536
  have hR_sq : packR n * packR n ≤ packS n - 1 := Nat.sqrt_le (packS n - 1)
  have hM0_eq : M0 n = packK n * (packS n + packM1 n) + (packRem n - 1) := by
    have h1 : ¬ n < 4 := by omega
    have h2 : ¬ n < N_pack := Nat.not_lt.mpr hn
    simp [M0, h1, h2]
  have hM0_lower : n * 2 ^ (packK n / 4) ≤ 8 * M0 n := by
    have hn_le_8ks : n ≤ 8 * (packK n * packS n) := by
      have hks : packK n * 2 ≤ packK n * packS n := Nat.mul_le_mul_left (packK n) hs2
      have h1 : 2 * packK n + 2 ≤ 4 * (packK n * packS n) := by omega
      have h2 : 2 * packS n * packK n = 2 * (packK n * packS n) := by ring
      omega
    have hkm1_le : packK n * packM1 n ≤ M0 n := by
      rw [hM0_eq, Nat.mul_add]
      omega
    calc n * 2 ^ (packK n / 4)
        ≤ (8 * (packK n * packS n)) * packR n := Nat.mul_le_mul hn_le_8ks hR_lower
      _ = 8 * (packK n * packM1 n) := by unfold packM1; ring
      _ ≤ 8 * M0 n := Nat.mul_le_mul_left 8 hkm1_le
  have hM0_3km : M0 n ≤ 3 * (packK n * packM1 n) := by
    have hs_le_m1 : packS n ≤ packM1 n :=
      Nat.le_mul_of_pos_right (packS n) (by omega)
    have hr_le_km1 : packRem n - 1 ≤ packK n * packM1 n := by
      have h2k_le_s : 2 * packK n ≤ packS n := by
        calc 2 * packK n ≤ 2 ^ (packK n / 2 - 1) := h2k_le
          _ ≤ 2 ^ (packK n / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ packS n := by omega
      have hs_le_km1 : packS n ≤ packK n * packM1 n := by
        calc packS n ≤ packM1 n := hs_le_m1
          _ ≤ packK n * packM1 n := Nat.le_mul_of_pos_left (packM1 n) (by omega)
      omega
    rw [hM0_eq, Nat.mul_add]
    have hks_le : packK n * packS n ≤ packK n * packM1 n :=
      Nat.mul_le_mul_left (packK n) hs_le_m1
    omega
  have hM0_n2 : M0 n ≤ n ^ 2 := by
    have h2ks_le : 2 * (packK n * packS n) ≤ n - 2 := by
      have h2 : 2 * (packK n * packS n) = 2 * packS n * packK n := by ring
      omega
    have hR_le_s : packR n ≤ packS n := by
      have h1 : packR n ≤ packR n * packR n := Nat.le_mul_self (packR n)
      omega
    have hR_le_ks : packR n ≤ packK n * packS n :=
      le_trans hR_le_s (Nat.le_mul_of_pos_left (packS n) (by omega))
    have h4M0 : 4 * M0 n ≤ 4 * (n * n) := by
      have hprod : (2 * (packK n * packS n)) * (2 * packR n) ≤ n * n :=
        Nat.mul_le_mul (by omega) (by omega)
      have hring : (2 * (packK n * packS n)) * (2 * packR n) = 4 * (packK n * packM1 n) := by
        unfold packM1; ring
      rw [hring] at hprod
      have h2k_n : 2 * packK n ≤ n := by
        have := Nat.mul_le_mul_left (2 * packK n) hs2
        have h3 : (2 * packK n) * 2 = 4 * packK n := by ring
        have h4 : (2 * packK n) * packS n = 2 * (packK n * packS n) := by ring
        omega
      have hks_le : packK n * packS n ≤ n := by omega
      rw [hM0_eq, Nat.mul_add]
      omega
    rw [sq n]
    omega
  let t₁ := packM1 n / 4 + 1
  have hvol1 : (2 ^ ((packK n / 8) * (packM1 n / 4))) *
      (2 ^ packM1 n * (packR n) ^ (packM1 n - t₁)) ≤ (packR n) ^ (packM1 n) := by
    have ht₁_le : t₁ ≤ packM1 n := by dsimp [t₁]; omega
    have hsplit_R : (packR n) ^ (packM1 n) = (packR n) ^ t₁ * (packR n) ^ (packM1 n - t₁) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le ht₁_le]
    rw [hsplit_R, ← Nat.mul_assoc, ← Nat.pow_add]
    refine Nat.mul_le_mul_right _ ?_
    have hexp : (packK n / 8) * (packM1 n / 4) + packM1 n ≤ (packK n / 4) * t₁ := by
      have hk_div : packK n / 8 + 8 ≤ packK n / 4 := by omega
      have hm_mul : (packK n / 8 + 8) * t₁ ≤ (packK n / 4) * t₁ :=
        Nat.mul_le_mul_right t₁ hk_div
      rw [Nat.add_mul] at hm_mul
      have h1 : (packK n / 8) * (packM1 n / 4) ≤ (packK n / 8) * t₁ :=
        Nat.mul_le_mul_left (packK n / 8) (by dsimp [t₁]; omega)
      have h2 : packM1 n ≤ 8 * t₁ := by dsimp [t₁]; omega
      omega
    calc 2 ^ ((packK n / 8) * (packM1 n / 4) + packM1 n)
        ≤ 2 ^ ((packK n / 4) * t₁) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = (2 ^ (packK n / 4)) ^ t₁ := Nat.pow_mul 2 (packK n / 4) t₁
      _ ≤ (packR n) ^ t₁ := Nat.pow_le_pow_left hR_lower t₁
  let q₁ := 2 ^ ((packK n / 8) * (packM1 n / 4))
  let t₂ := packK n - packK n / 2
  have hvol2 : (2 ^ ((M0 n * packK n) / 2048)) * (2 ^ packK n * q₁ ^ (packK n - t₂)) ≤
      q₁ ^ (packK n) := by
    have ht₂_le : t₂ ≤ packK n := by dsimp [t₂]; omega
    have hsplit_q : q₁ ^ (packK n) = q₁ ^ t₂ * q₁ ^ (packK n - t₂) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le ht₂_le]
    rw [hsplit_q, ← Nat.mul_assoc, ← Nat.pow_add]
    refine Nat.mul_le_mul_right _ ?_
    have hq₁_pow : q₁ ^ t₂ = 2 ^ (((packK n / 8) * (packM1 n / 4)) * t₂) :=
      (Nat.pow_mul 2 ((packK n / 8) * (packM1 n / 4)) t₂).symm
    rw [hq₁_pow]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hk_le16 : packK n ≤ 16 * (packK n / 8) := by omega
    have hm_le8 : packM1 n ≤ 8 * (packM1 n / 4) := by omega
    have hk_le2t : packK n ≤ 2 * t₂ := by dsimp [t₂]; omega
    have hprod3 : packK n * packM1 n * packK n ≤
        256 * (((packK n / 8) * (packM1 n / 4)) * t₂) := by
      calc packK n * packM1 n * packK n
          ≤ (16 * (packK n / 8)) * (8 * (packM1 n / 4)) * (2 * t₂) :=
            Nat.mul_le_mul (Nat.mul_le_mul hk_le16 hm_le8) hk_le2t
        _ = 256 * (((packK n / 8) * (packM1 n / 4)) * t₂) := by ring
    have h2048k : 2048 * packK n ≤ packK n * packM1 n * packK n := by
      calc 2048 * packK n
          ≤ packM1 n * packK n := Nat.mul_le_mul_right (packK n) (by omega)
        _ = 1 * (packM1 n * packK n) := (one_mul _).symm
        _ ≤ packK n * (packM1 n * packK n) :=
            Nat.mul_le_mul_right (packM1 n * packK n) (by omega)
        _ = packK n * packM1 n * packK n := (Nat.mul_assoc _ _ _).symm
    have hM0k : M0 n * packK n ≤ 3 * (packK n * packM1 n * packK n) := by
      calc M0 n * packK n
          ≤ (3 * (packK n * packM1 n)) * packK n :=
            Nat.mul_le_mul_right (packK n) hM0_3km
        _ = 3 * (packK n * packM1 n * packK n) := by ring
    have hdiv2048 : 2048 * ((M0 n * packK n) / 2048) ≤ M0 n * packK n :=
      Nat.mul_div_le (M0 n * packK n) 2048
    have hmul2048 :
        2048 * ((M0 n * packK n) / 2048 + packK n) ≤
          2048 * (((packK n / 8) * (packM1 n / 4)) * t₂) := by
      rw [Nat.mul_add]
      omega
    exact Nat.le_of_mul_le_mul_left hmul2048 (by norm_num)
  exact ⟨hk64, hs2, hs_lower, h2sk_le_n, hr_ge, hr_le, hR_lower, hR_65536, hm1_ge, hR_sq,
    hM0_lower, hM0_3km, hM0_n2, hvol1, hvol2⟩

/-! ### Assembling the packed code `(codeHam n c, codeGroundVec n c)` -/

/-- Block partition for `4 ≤ n < N_pack`: a single block of size `n`. -/
abbrev singleBlockPartition (n : ℕ) (hn4 : 4 ≤ n) : BlockPartition n 1 where
  blockLen := fun _ => n
  len_ge_two := fun _ => by omega
  siteEquiv :=
    (sigmaFinSumEquiv 1 (fun _ => n)).trans (finCongr (by simp))

/-- Block partition for `N_pack ≤ n`: `k = Nat.log 2 n` blocks of size `2 * s` plus `1` remainder
block of size `r_rem = n - 2 * s * k`. -/
def multiBlockPartition (n : ℕ) (hn : N_pack ≤ n) : BlockPartition n (packK n + 1) :=
  let len : Fin (packK n + 1) → ℕ := fun b => if b.val < packK n then 2 * packS n else packRem n
  have hbounds := packing_params_bounds hn
  have hs2 : 2 ≤ packS n := hbounds.2.1
  have h2sk_le_n : 2 * packS n * packK n ≤ n := hbounds.2.2.2.1
  have hr_ge : 2 ≤ packRem n := hbounds.2.2.2.2.1
  have hsum : (∑ b : Fin (packK n + 1), len b) = n := by
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ ℓ : Fin (packK n), len ℓ.castSucc = 2 * packS n := fun ℓ => by
      dsimp [len]; exact ite_eq_left ℓ.isLt
    have hlast : len (Fin.last (packK n)) = packRem n := by
      dsimp [len]; exact ite_eq_right (Nat.lt_irrefl _)
    simp_rw [hcast, hlast]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcomm : packK n * (2 * packS n) = 2 * packS n * packK n := by ring
    unfold packRem
    omega
  { blockLen := len
    len_ge_two := by
      intro b
      dsimp [len]
      split_ifs <;> omega
    siteEquiv := (sigmaFinSumEquiv (packK n + 1) len).trans (finCongr hsum) }

/-- Selected 1-block and `k`-block code tuple for `N_pack ≤ n`: edge sets `E c b` on each block of
`multiBlockPartition n hn`. -/
def packedBlockEdges (n : ℕ) (hn : N_pack ≤ n) :
    {E : CodeIdx n → (b : Fin (packK n + 1)) →
        Finset (Finset (Fin ((multiBlockPartition n hn).blockLen b))) //
      (∀ (c : CodeIdx n) (b : Fin (packK n + 1)),
        IsValidEdgeSet ((multiBlockPartition n hn).blockLen b) (E c b)) ∧
      (∀ c : CodeIdx n, (∑ b : Fin (packK n + 1), (E c b).card) = M0 n) ∧
      (∀ c₁ c₂ : CodeIdx n, c₁ ≠ c₂ →
        packK n / 2 ≤
          ((Finset.univ : Finset (Fin (packK n))).filter fun ℓ =>
            (E c₁ ℓ.castSucc).card = (E c₂ ℓ.castSucc).card ∧
            2 * (E c₁ ℓ.castSucc ∩ E c₂ ℓ.castSucc).card ≤ (E c₁ ℓ.castSucc).card).card)} := by
  obtain ⟨hk64, hs2, _, _, hr_ge, _, _, hR_65536, hm1_ge, hR_sq, _, _, _, hvol1, hvol2⟩ :=
    packing_params_bounds hn
  let q₁ := 2 ^ ((packK n / 8) * (packM1 n / 4))
  have h1 := hamming_code_exists (packM1 n) (packR n) (packM1 n / 4 + 1) q₁
    (by omega) (by omega) (by omega) (by omega) hvol1
  let f₁ : Fin q₁ ↪ (Fin (packM1 n) → Fin (packR n)) := Classical.choose h1
  have hf₁_spec := Classical.choose_spec h1
  have hq₂_eq : codeSize n = 2 ^ ((M0 n * packK n) / 2048) := by
    have hnot : ¬ n < N_pack := Nat.not_lt.mpr hn
    simp [codeSize, hnot, packK]
  have hvol2' : codeSize n * (2 ^ packK n * q₁ ^ (packK n - (packK n - packK n / 2))) ≤
      q₁ ^ (packK n) := by
    simpa only [hq₂_eq] using hvol2
  have hq₁_pos : 1 ≤ q₁ := Nat.one_le_pow _ _ (by norm_num)
  have h2 := hamming_code_exists (packK n) q₁ (packK n - packK n / 2) (codeSize n)
    (by omega) hq₁_pos (by omega) (by omega) hvol2'
  let f₂ : CodeIdx n ↪ (Fin (packK n) → Fin q₁) := Classical.choose h2
  have hf₂_spec := Classical.choose_spec h2
  obtain ⟨hedges_valid_card, hedges_inter⟩ :=
    edgeSetOfWord_spec (packS n) (packR n) hs2 (by omega) hR_sq
  let P := multiBlockPartition n hn
  let E_clean : CodeIdx n → (b : Fin (packK n + 1)) → Finset (Finset (Fin (P.blockLen b))) :=
    fun c b =>
      if hlt : b.val < packK n then
        have hlen : 2 * packS n = P.blockLen b := by
          dsimp [P, multiBlockPartition]
          exact (ite_eq_left hlt).symm
        hlen ▸ edgeSetOfWord (packS n) (packR n) hs2 (f₁ (f₂ c ⟨b.val, hlt⟩))
      else
        have hlen : packRem n = P.blockLen b := by
          dsimp [P, multiBlockPartition]
          exact (ite_eq_right hlt).symm
        hlen ▸ starEdgeSet (packRem n) hr_ge
  have hcast_valid : ∀ {K₁ K₂ : ℕ} (h : K₁ = K₂) (S : Finset (Finset (Fin K₁))),
      IsValidEdgeSet K₁ S → IsValidEdgeSet K₂ (h ▸ S) := by
    rintro K₁ K₂ rfl S hS; exact hS
  have hcast_card : ∀ {K₁ K₂ : ℕ} (h : K₁ = K₂) (S : Finset (Finset (Fin K₁))),
      (h ▸ S).card = S.card := by
    rintro K₁ K₂ rfl S; rfl
  have hcast_inter : ∀ {K₁ K₂ : ℕ} (h : K₁ = K₂) (S₁ S₂ : Finset (Finset (Fin K₁))),
      ((h ▸ S₁) ∩ (h ▸ S₂)).card = (S₁ ∩ S₂).card := by
    rintro K₁ K₂ rfl S₁ S₂; rfl
  refine ⟨E_clean, ?_, ?_, ?_⟩
  · intro c b
    dsimp [E_clean]
    by_cases hlt : b.val < packK n
    · simp only [hlt, ↓reduceDIte]
      exact hcast_valid _ _ (hedges_valid_card _).1
    · simp only [hlt, ↓reduceDIte]
      exact hcast_valid _ _ (starEdgeSet_valid_and_card (packRem n) hr_ge).1
  · intro c
    rw [Fin.sum_univ_castSucc]
    have h1_sum : ∀ ℓ : Fin (packK n), (E_clean c ℓ.castSucc).card = packS n + packM1 n := by
      intro ℓ
      have hlt : ℓ.val < packK n := ℓ.isLt
      dsimp [E_clean]
      simp only [hlt, ↓reduceDIte]
      rw [hcast_card]
      exact (hedges_valid_card _).2
    have hlast_card : (E_clean c (Fin.last (packK n))).card = packRem n - 1 := by
      have hnot : ¬ packK n < packK n := Nat.lt_irrefl _
      dsimp [E_clean]
      simp only [hnot, ↓reduceDIte]
      rw [hcast_card]
      exact (starEdgeSet_valid_and_card (packRem n) hr_ge).2
    rw [hlast_card]
    simp_rw [h1_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hn4 : ¬ n < 4 := by unfold N_pack at hn; omega
    have hnN : ¬ n < N_pack := Nat.not_lt.mpr hn
    simp [M0, hn4, hnN]
  · intro c₁ c₂ hne
    let diffSet := (Finset.univ : Finset (Fin (packK n))).filter fun ℓ => f₂ c₁ ℓ ≠ f₂ c₂ ℓ
    have hdiff_card : packK n / 2 ≤ diffSet.card := by
      let eqSet := (Finset.univ : Finset (Fin (packK n))).filter fun ℓ => f₂ c₁ ℓ = f₂ c₂ ℓ
      have hdisj_eq : Disjoint eqSet diffSet :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion_eq : eqSet ∪ diffSet = Finset.univ := by
        ext ℓ
        by_cases h : f₂ c₁ ℓ = f₂ c₂ ℓ <;> simp [eqSet, diffSet, h]
      have hpart : eqSet.card + diffSet.card = packK n := by
        rw [← Finset.card_union_of_disjoint hdisj_eq, hunion_eq, Finset.card_univ, Fintype.card_fin]
      have hag_lt : eqSet.card < packK n - packK n / 2 := hf₂_spec c₁ c₂ hne
      omega
    have hsub : diffSet ⊆ (Finset.univ : Finset (Fin (packK n))).filter fun ℓ =>
        (E_clean c₁ ℓ.castSucc).card = (E_clean c₂ ℓ.castSucc).card ∧
        2 * (E_clean c₁ ℓ.castSucc ∩ E_clean c₂ ℓ.castSucc).card ≤
          (E_clean c₁ ℓ.castSucc).card := by
      intro ℓ hℓ
      have hne_ℓ : f₂ c₁ ℓ ≠ f₂ c₂ ℓ := (Finset.mem_filter.mp hℓ).2
      have hlt : ℓ.val < packK n := ℓ.isLt
      have hcard₁ : (E_clean c₁ ℓ.castSucc).card = packS n + packM1 n := by
        dsimp [E_clean]; simp only [hlt, ↓reduceDIte]; rw [hcast_card]; exact (hedges_valid_card _).2
      have hcard₂ : (E_clean c₂ ℓ.castSucc).card = packS n + packM1 n := by
        dsimp [E_clean]; simp only [hlt, ↓reduceDIte]; rw [hcast_card]; exact (hedges_valid_card _).2
      have hinter₁₂ : (E_clean c₁ ℓ.castSucc ∩ E_clean c₂ ℓ.castSucc).card =
          packS n + ((Finset.univ : Finset (Fin (packM1 n))).filter
            fun idx => f₁ (f₂ c₁ ℓ) idx = f₁ (f₂ c₂ ℓ) idx).card := by
        dsimp [E_clean]; simp only [hlt, ↓reduceDIte]
        rw [hcast_inter]
        exact hedges_inter _ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, ?_, ?_⟩
      · rw [hcard₁, hcard₂]
      · rw [hcard₁, hinter₁₂]
        have hlt_ag : ((Finset.univ : Finset (Fin (packM1 n))).filter
            fun idx => f₁ (f₂ c₁ ℓ) idx = f₁ (f₂ c₂ ℓ) idx).card < packM1 n / 4 + 1 :=
          hf₁_spec (f₂ c₁ ℓ) (f₂ c₂ ℓ) hne_ℓ
        have hs_le_half : packS n * 2 ≤ packM1 n :=
          Nat.mul_le_mul_left (packS n) (by omega)
        omega
    exact le_trans hdiff_card (Finset.card_le_card hsub)

/-- `2`-local `n`-qubit Hamiltonian associated with codeword `c : CodeIdx n`. -/
def codeHam (n : ℕ) (c : CodeIdx n) : LocalHamiltonian 2 n 2 :=
  if hn4 : n < 4 then
    { supports := ∅
      card_support_le := by simp
      term := fun _ => 0
      hermitian_term := by simp }
  else if hnN : n < N_pack then
    have h4 : 4 ≤ n := Nat.not_lt.mp hn4
    disjointBlocksHam (singleBlockPartition n h4)
      (fun _ => starEdgeSet n (by omega))
      (fun _ => (starEdgeSet_valid_and_card n (by omega)).1)
  else
    have hN : N_pack ≤ n := Nat.not_lt.mp hnN
    disjointBlocksHam (multiBlockPartition n hN)
      (fun b => (packedBlockEdges n hN).1 c b)
      (fun b => (packedBlockEdges n hN).2.1 c b)

/-- Pure ground-state unit vector `g_{n, c}` of `codeHam n c`. -/
def codeGroundVec (n : ℕ) (c : CodeIdx n) : UniformWord 2 n → ℂ :=
  if hn4 : n < 4 then
    fun x => if x = (fun _ => 0) then 1 else 0
  else if hnN : n < N_pack then
    have h4 : 4 ≤ n := Nat.not_lt.mp hn4
    multiBlockGroundVec (singleBlockPartition n h4)
      (fun _ => starEdgeSet n (by omega))
      (fun _ => (starEdgeSet_valid_and_card n (by omega)).1)
  else
    have hN : N_pack ≤ n := Nat.not_lt.mp hnN
    multiBlockGroundVec (multiBlockPartition n hN)
      (fun b => (packedBlockEdges n hN).1 c b)
      (fun b => (packedBlockEdges n hN).2.1 c b)

/-- Rank-one ground-state projector `|g_{n, c}⟩⟨g_{n, c}|` of `codeHam n c`. -/
def codeGroundProj (n : ℕ) (c : CodeIdx n) : UniformOp 2 n :=
  Matrix.vecMulVec (codeGroundVec n c) (star (codeGroundVec n c))

/-- Structural specification of `(codeHam n c, codeGroundVec n c, codeGroundProj n c)` for all
`4 ≤ n` and `c : CodeIdx n`. -/
theorem codeHam_spec {n : ℕ} (hn4 : 4 ≤ n) (c : CodeIdx n) :
    (codeHam n c).numTerms = M0 n ∧
    (∀ X ∈ (codeHam n c).supports, X.card = 2 ∧ HasSimultaneousSiteFlip ((codeHam n c).term X)) ∧
    (codeHam n c).HasStrengthBound 1 ∧
    (star (codeGroundVec n c) ⬝ᵥ (codeGroundVec n c)).re = 1 ∧
    IsRankOneProjector (codeGroundProj n c) ∧
    γBlock ≤ spectralGap (codeHam n c).matrix ∧
    IsQuasiGroundspace (codeHam n c).matrix (codeGroundProj n c)
      (spectralGap (codeHam n c).matrix) 0 ∧
    (∃ V_self : Matrix (UniformWord 2 n) (UniformWord 2 n × Fin 1) ℂ,
      IsEtaLocalizedEncoding 1 0 1 0 V_self ∧
      IncoherentGapSimulates (codeHam n c).matrix (codeGroundProj n c)
        (spectralGap (codeHam n c).matrix) (codeHam n c).matrix V_self 0 0 ∧
      CoherentGapSimulates (codeHam n c).matrix (codeGroundProj n c)
        (spectralGap (codeHam n c).matrix) (codeHam n c).matrix V_self 0 0) := by
  have hnot4 : ¬ n < 4 := Nat.not_lt.mpr hn4
  by_cases hnN : n < N_pack
  · have hspec := disjointBlocksHam_spec hn4 (singleBlockPartition n hn4)
      (fun _ => starEdgeSet n (by omega))
      (fun _ => (starEdgeSet_valid_and_card n (by omega)).1)
    dsimp only at hspec
    have hH : codeHam n c = disjointBlocksHam (singleBlockPartition n hn4)
        (fun _ => starEdgeSet n (by omega))
        (fun _ => (starEdgeSet_valid_and_card n (by omega)).1) := by
      simp [codeHam, hnot4, hnN]
    have hg : codeGroundVec n c = multiBlockGroundVec (singleBlockPartition n hn4)
        (fun _ => starEdgeSet n (by omega))
        (fun _ => (starEdgeSet_valid_and_card n (by omega)).1) := by
      simp [codeGroundVec, hnot4, hnN]
    have hP : codeGroundProj n c =
        Matrix.vecMulVec (codeGroundVec n c) (star (codeGroundVec n c)) := rfl
    have hM0 : (∑ _b : Fin 1, (starEdgeSet n (by omega)).card) = M0 n := by
      simp [M0, hnot4, hnN, (starEdgeSet_valid_and_card n (by omega)).2]
    refine ⟨by rw [hH, hspec.1, hM0], ?_⟩
    rw [hP, hH, hg]
    exact hspec.2
  · have hN : N_pack ≤ n := Nat.not_lt.mp hnN
    have hspec := disjointBlocksHam_spec hn4 (multiBlockPartition n hN)
      (fun b => (packedBlockEdges n hN).1 c b)
      (fun b => (packedBlockEdges n hN).2.1 c b)
    dsimp only at hspec
    have hH : codeHam n c = disjointBlocksHam (multiBlockPartition n hN)
        (fun b => (packedBlockEdges n hN).1 c b)
        (fun b => (packedBlockEdges n hN).2.1 c b) := by
      simp [codeHam, hnot4, hnN]
    have hg : codeGroundVec n c = multiBlockGroundVec (multiBlockPartition n hN)
        (fun b => (packedBlockEdges n hN).1 c b)
        (fun b => (packedBlockEdges n hN).2.1 c b) := by
      simp [codeGroundVec, hnot4, hnN]
    have hP : codeGroundProj n c =
        Matrix.vecMulVec (codeGroundVec n c) (star (codeGroundVec n c)) := rfl
    have hM0 : (∑ b : Fin (packK n + 1), ((packedBlockEdges n hN).1 c b).card) = M0 n :=
      (packedBlockEdges n hN).2.2.1 c
    refine ⟨by rw [hH, hspec.1, hM0], ?_⟩
    rw [hP, hH, hg]
    exact hspec.2

private lemma eight_mul_le_two_pow_add_four : ∀ m : ℕ, 8 * m ≤ 2 ^ (m + 4)
  | 0 => by norm_num
  | m + 1 => by
    have ih := eight_mul_le_two_pow_add_four m
    have hpos : 8 ≤ 2 ^ (m + 4) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (m + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsucc : 2 ^ (m + 1 + 4) = 2 * 2 ^ (m + 4) := by
      have he : m + 1 + 4 = (m + 4) + 1 := by omega
      rw [he, Nat.pow_succ]
      ring
    omega

private lemma real_prod_le_prod {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    (∏ a ∈ s, f a) ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ b ∈ s, f b :=
      Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
          (fun b hb => hfg b (Finset.mem_insert_of_mem hb)))
      hfs hga

/-- Superlinear term growth `M0 n / n → +∞` as `n → ∞`. -/
theorem tendsto_M0_div_n_atTop :
    Tendsto (fun n : ℕ => (M0 n : ℝ) / (n : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B_real
  obtain ⟨K_nat, hK_nat⟩ := exists_nat_ge (max B_real 1)
  have hB_le : B_real ≤ (K_nat : ℝ) := le_trans (le_max_left _ _) hK_nat
  let N₀ := max N_pack (2 ^ (4 * (K_nat + 4)))
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_pack : N_pack ≤ n := le_trans (le_max_left _ _) hn
  have hn_pow : 2 ^ (4 * (K_nat + 4)) ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by unfold N_pack at hn_pack; omega
    exact_mod_cast this
  have hlog : 4 * (K_nat + 4) ≤ packK n :=
    Nat.le_log_of_pow_le (by norm_num) hn_pow
  have hdiv4 : K_nat + 4 ≤ packK n / 4 := by omega
  have h8K : 8 * K_nat ≤ 2 ^ (packK n / 4) :=
    le_trans (eight_mul_le_two_pow_add_four K_nat)
      (Nat.pow_le_pow_right (by norm_num) hdiv4)
  have hM0_low : n * 2 ^ (packK n / 4) ≤ 8 * M0 n :=
    (packing_params_bounds hn_pack).2.2.2.2.2.2.2.2.2.2.1
  have hKn_le : K_nat * n ≤ M0 n := by
    have h8 : 8 * (K_nat * n) ≤ 8 * M0 n := by
      calc 8 * (K_nat * n)
          = n * (8 * K_nat) := by ring
        _ ≤ n * 2 ^ (packK n / 4) := Nat.mul_le_mul_left n h8K
        _ ≤ 8 * M0 n := hM0_low
    omega
  calc B_real
      ≤ (K_nat : ℝ) := hB_le
    _ = ((K_nat * n : ℕ) : ℝ) / (n : ℝ) := by
        push_cast
        rw [mul_div_cancel_right₀ _ (ne_of_gt hn_pos)]
    _ ≤ (M0 n : ℝ) / (n : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
        exact_mod_cast hKn_le

/-- Pairwise ground-state overlap decay `≤ (1 - cOverlap) ^ (Nat.log 2 n / 2)` and super-
exponential cardinality `2 ^ ((M0 n * Nat.log 2 n) / 2048) ≤ Fintype.card (CodeIdx n)` in the
packing regime `N_pack ≤ n`. -/
theorem codeGroundVec_packing_and_overlap {n : ℕ} (hn : N_pack ≤ n) :
    n ≤ M0 n ∧
    M0 n ≤ n ^ 2 ∧
    2 ^ ((M0 n * Nat.log 2 n) / 2048) ≤ Fintype.card (CodeIdx n) ∧
    ∀ c₁ c₂ : CodeIdx n, c₁ ≠ c₂ →
      ‖star (codeGroundVec n c₁) ⬝ᵥ (codeGroundVec n c₂)‖ ≤
        (1 - cOverlap) ^ (Nat.log 2 n / 2) := by
  have hbounds := packing_params_bounds hn
  have hk64 : 64 ≤ packK n := hbounds.1
  have hM0_low : n * 2 ^ (packK n / 4) ≤ 8 * M0 n :=
    hbounds.2.2.2.2.2.2.2.2.2.2.1
  have hn_le_M0 : n ≤ M0 n := by
    have h8 : 8 ≤ 2 ^ (packK n / 4) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (packK n / 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h8n : n * 8 ≤ 8 * M0 n := le_trans (Nat.mul_le_mul_left n h8) hM0_low
    omega
  have hM0_n2 : M0 n ≤ n ^ 2 := hbounds.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnot4 : ¬ n < 4 := by unfold N_pack at hn; omega
  have hnotN : ¬ n < N_pack := Nat.not_lt.mpr hn
  have hcard_code : 2 ^ ((M0 n * Nat.log 2 n) / 2048) ≤ Fintype.card (CodeIdx n) := by
    rw [Fintype.card_fin]
    simp [codeSize, hnotN]
  refine ⟨hn_le_M0, hM0_n2, hcard_code, ?_⟩
  intro c₁ c₂ hne
  have hg₁ : codeGroundVec n c₁ = multiBlockGroundVec (multiBlockPartition n hn)
      (fun b => (packedBlockEdges n hn).1 c₁ b)
      (fun b => (packedBlockEdges n hn).2.1 c₁ b) := by
    simp [codeGroundVec, hnot4, hnotN]
  have hg₂ : codeGroundVec n c₂ = multiBlockGroundVec (multiBlockPartition n hn)
      (fun b => (packedBlockEdges n hn).1 c₂ b)
      (fun b => (packedBlockEdges n hn).2.1 c₂ b) := by
    simp [codeGroundVec, hnot4, hnotN]
  rw [hg₁, hg₂, multiBlockGroundVec_dotProduct, norm_prod]
  let P := multiBlockPartition n hn
  let E₁ := (packedBlockEdges n hn).1 c₁
  let E₂ := (packedBlockEdges n hn).1 c₂
  let hE₁ := (packedBlockEdges n hn).2.1 c₁
  let hE₂ := (packedBlockEdges n hn).2.1 c₂
  let u : Fin (packK n + 1) → ℝ := fun b =>
    ‖star (graphBlockGroundVec (E₁ b) (hE₁ b)) ⬝ᵥ (graphBlockGroundVec (E₂ b) (hE₂ b))‖
  have hu_le_one : ∀ b : Fin (packK n + 1), 0 ≤ u b ∧ u b ≤ 1 := by
    intro b
    refine ⟨norm_nonneg _, ?_⟩
    have hcs := norm_dotProduct_le
      (graphBlockGroundVec (E₁ b) (hE₁ b)) (graphBlockGroundVec (E₂ b) (hE₂ b))
    have hn1 : (∑ a : UniformWord 2 (P.blockLen b),
        ‖graphBlockGroundVec (E₁ b) (hE₁ b) a‖ ^ 2) = 1 :=
      (graphBlockGroundVec_spec (E₁ b) (hE₁ b)).2.1
    have hn2 : (∑ a : UniformWord 2 (P.blockLen b),
        ‖graphBlockGroundVec (E₂ b) (hE₂ b) a‖ ^ 2) = 1 :=
      (graphBlockGroundVec_spec (E₂ b) (hE₂ b)).2.1
    rw [hn1, hn2, Real.sqrt_one, mul_one] at hcs
    exact hcs
  let goodK := (Finset.univ : Finset (Fin (packK n))).filter fun ℓ =>
    (E₁ ℓ.castSucc).card = (E₂ ℓ.castSucc).card ∧
    2 * (E₁ ℓ.castSucc ∩ E₂ ℓ.castSucc).card ≤ (E₁ ℓ.castSucc).card
  have hgoodK_card : packK n / 2 ≤ goodK.card := (packedBlockEdges n hn).2.2.2 c₁ c₂ hne
  let S : Finset (Fin (packK n + 1)) := goodK.map Fin.castSuccEmb
  have hS_card : S.card = goodK.card := Finset.card_map _
  have hu_S : ∀ b ∈ S, u b ≤ 1 - cOverlap := by
    intro b hb
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨hcard_eq, hinter_le⟩ := (Finset.mem_filter.mp hℓ).2
    exact graphBlockGroundVec_overlap_le (E₁ ℓ.castSucc) (E₂ ℓ.castSucc)
      (hE₁ ℓ.castSucc) (hE₂ ℓ.castSucc) hcard_eq hinter_le
  have hα_pos : 0 < 1 - cOverlap := by unfold cOverlap; norm_num
  have hα_le : 1 - cOverlap ≤ 1 := by unfold cOverlap; norm_num
  have hprod_split : (∏ b : Fin (packK n + 1), u b) =
      (∏ b ∈ S, u b) * (∏ b ∈ (Finset.univ : Finset (Fin (packK n + 1))) \ S, u b) := by
    rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ S)]
  change (∏ b : Fin (packK n + 1), u b) ≤ (1 - cOverlap) ^ (packK n / 2)
  rw [hprod_split]
  have hp1 : (∏ b ∈ S, u b) ≤ (1 - cOverlap) ^ S.card := by
    calc (∏ b ∈ S, u b)
        ≤ ∏ _b ∈ S, (1 - cOverlap) :=
          real_prod_le_prod S u (fun _ => 1 - cOverlap) (fun b _ => (hu_le_one b).1) hu_S
      _ = (1 - cOverlap) ^ S.card := by simp
  have hp2 : (∏ b ∈ (Finset.univ : Finset (Fin (packK n + 1))) \ S, u b) ≤ 1 := by
    calc (∏ b ∈ (Finset.univ : Finset (Fin (packK n + 1))) \ S, u b)
        ≤ ∏ _b ∈ (Finset.univ : Finset (Fin (packK n + 1))) \ S, (1 : ℝ) :=
          real_prod_le_prod _ u (fun _ => 1)
            (fun b _ => (hu_le_one b).1) (fun b _ => (hu_le_one b).2)
      _ = 1 := by simp
  have hp2_nn : 0 ≤ ∏ b ∈ (Finset.univ : Finset (Fin (packK n + 1))) \ S, u b :=
    Finset.prod_nonneg fun b _ => (hu_le_one b).1
  calc (∏ b ∈ S, u b) * (∏ b ∈ (Finset.univ : Finset (Fin (packK n + 1))) \ S, u b)
      ≤ ((1 - cOverlap) ^ S.card) * 1 :=
        mul_le_mul hp1 hp2 hp2_nn (pow_nonneg (le_of_lt hα_pos) _)
    _ = (1 - cOverlap) ^ goodK.card := by rw [mul_one, hS_card]
    _ ≤ (1 - cOverlap) ^ (packK n / 2) :=
        pow_le_pow_of_le_one (le_of_lt hα_pos) hα_le hgoodK_card

end
end TruthMines.Results.HamiltonianDilutionImpossibility
