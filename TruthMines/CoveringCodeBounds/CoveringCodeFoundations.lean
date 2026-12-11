import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic

/-!
# Foundations, Direct-Sum Propagation, and Primary-Projection Obstructions for `q`-ary Covering Codes

Establishes the covering-code predicates `HasCoveringBound q n R M` and `HasExactCoveringCode q n R M`
for $K_q(n, R) \le M$, exact direct-sum and radius-length propagation theorems, the right-invertible
additive homomorphism fiber-cardinality theorem, the general primary-component projection bound
`primaryProjection_card_le_of_jointCover` (`|Q_L| ≤ |S| · |B_L|`), and its surjective
center-annihilating corollary `primaryProjection_card_le_of_surjective_centerZero` (`|Q_L| ≤ |B_L|`).
-/

set_option autoImplicit false

namespace TruthMines.CoveringCodeBounds

/-- Words of length `n` over an alphabet of size `q`. -/
abbrev Word (q n : ℕ) : Type := Fin n → Fin q

/-- Hamming distance between two `q`-ary words of length `n`. -/
def hammingDist {q n : ℕ} (x y : Word q n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

theorem hammingDist_self {q n : ℕ} (x : Word q n) : hammingDist x x = 0 := by
  simp [hammingDist]

theorem hammingDist_comm {q n : ℕ} (x y : Word q n) :
    hammingDist x y = hammingDist y x := by
  unfold hammingDist
  congr 1
  ext i
  simp [ne_comm]

theorem hammingDist_triangle {q n : ℕ} (x y z : Word q n) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  unfold hammingDist
  calc
    (Finset.univ.filter fun i : Fin n => x i ≠ z i).card
        ≤ ((Finset.univ.filter fun i : Fin n => x i ≠ y i) ∪
            (Finset.univ.filter fun i : Fin n => y i ≠ z i)).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
          by_cases hxy : x i = y i
          · right
            intro hyz
            exact hi (hxy.trans hyz)
          · exact Or.inl hxy
    _ ≤ (Finset.univ.filter fun i : Fin n => x i ≠ y i).card +
          (Finset.univ.filter fun i : Fin n => y i ≠ z i).card :=
          Finset.card_union_le _ _

/-- A finite code `C ⊆ [q]^n` covers `[q]^n` within Hamming radius `R`. -/
def IsCoveringCode {q n : ℕ} (R : ℕ) (C : Finset (Word q n)) : Prop :=
  ∀ x : Word q n, ∃ c ∈ C, hammingDist x c ≤ R

/-- Constructive upper-bound proposition `K_q(n, R) ≤ M`. -/
def HasCoveringBound (q n R M : ℕ) : Prop :=
  ∃ C : Finset (Word q n), C.card ≤ M ∧ IsCoveringCode R C

/-- Exact-size constructive covering code proposition (`|C| = M` and covering radius `≤ R`). -/
def HasExactCoveringCode (q n R M : ℕ) : Prop :=
  ∃ C : Finset (Word q n), C.card = M ∧ IsCoveringCode R C

theorem HasExactCoveringCode.hasCoveringBound {q n R M : ℕ}
    (h : HasExactCoveringCode q n R M) : HasCoveringBound q n R M := by
  rcases h with ⟨C, hcard, hcov⟩
  exact ⟨C, le_of_eq hcard, hcov⟩

theorem hasCoveringBound_mono {q n R M_lo M_hi : ℕ}
    (h : HasCoveringBound q n R M_lo) (hle : M_lo ≤ M_hi) :
    HasCoveringBound q n R M_hi := by
  rcases h with ⟨C, hcard, hcov⟩
  exact ⟨C, hcard.trans hle, hcov⟩

/-- Concatenation equivalence `(Word q m × Word q n) ≃ Word q (m + n)` via `Fin.addCases`. -/
def concatWordEquiv (q m n : ℕ) : Word q m × Word q n ≃ Word q (m + n) where
  toFun p := Fin.addCases p.1 p.2
  invFun w := (fun i => w (Fin.castAdd n i), fun j => w (Fin.natAdd m j))
  left_inv := by
    rintro ⟨u, v⟩
    ext i
    · simp
    · simp
  right_inv := by
    intro w
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp
    · simp

theorem hammingDist_addCases {q m n : ℕ}
    (uA uB : Word q m) (vA vB : Word q n) :
    hammingDist (Fin.addCases uA vA) (Fin.addCases uB vB) =
      hammingDist uA uB + hammingDist vA vB := by
  unfold hammingDist
  let embL : Fin m ↪ Fin (m + n) := ⟨Fin.castAdd n, Fin.castAdd_injective m n⟩
  let embR : Fin n ↪ Fin (m + n) := ⟨Fin.natAdd m, Fin.natAdd_injective n m⟩
  let sL : Finset (Fin (m + n)) :=
    (Finset.univ.filter fun i : Fin m => uA i ≠ uB i).map embL
  let sR : Finset (Fin (m + n)) :=
    (Finset.univ.filter fun j : Fin n => vA j ≠ vB j).map embR
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]
    intro k hkL hkR
    simp only [sL, sR, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hkL hkR
    rcases hkL with ⟨i, _, rfl⟩
    rcases hkR with ⟨j, _, hEq⟩
    have hval : (Fin.natAdd m j : Fin (m + n)).val = (Fin.castAdd n i : Fin (m + n)).val :=
      congrArg Fin.val hEq
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
    omega
  have heq :
      (Finset.univ.filter fun k : Fin (m + n) =>
        (Fin.addCases uA vA : Word q (m + n)) k ≠ (Fin.addCases uB vB : Word q (m + n)) k) =
        sL ∪ sR := by
    ext k
    simp only [sL, sR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_map]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · constructor
      · intro hne
        left
        refine ⟨i, ?_, rfl⟩
        simpa using hne
      · rintro (⟨i', hi', hEq⟩ | ⟨j', _, hEq⟩)
        · have hiEq : i' = i := embL.injective hEq
          subst hiEq
          simpa using hi'
        · have hval := congrArg Fin.val hEq
          simp only [embR, Function.Embedding.coeFn_mk, Fin.val_natAdd,
            Fin.val_castAdd] at hval
          omega
    · constructor
      · intro hne
        right
        refine ⟨j, ?_, rfl⟩
        simpa using hne
      · rintro (⟨i', _, hEq⟩ | ⟨j', hj', hEq⟩)
        · have hval := congrArg Fin.val hEq
          simp only [embL, Function.Embedding.coeFn_mk, Fin.val_natAdd,
            Fin.val_castAdd] at hval
          omega
        · have hjEq : j' = j := embR.injective hEq
          subst hjEq
          simpa using hj'
  rw [heq, Finset.card_union_of_disjoint hdisj]
  simp [sL, sR]

/-- Exact Direct-Sum Theorem: `K_q(m + n, R_left + R_right) ≤ K_q(m, R_left) * K_q(n, R_right)`
with exact code cardinality `M_left * M_right`. -/
theorem hasExactCoveringCode_directSum {q m n rLeft rRight mLeft mRight : ℕ}
    (hL : HasExactCoveringCode q m rLeft mLeft)
    (hR : HasExactCoveringCode q n rRight mRight) :
    HasExactCoveringCode q (m + n) (rLeft + rRight) (mLeft * mRight) := by
  rcases hL with ⟨CL, hcardL, hcovL⟩
  rcases hR with ⟨CR, hcardR, hcovR⟩
  let eqv := concatWordEquiv q m n
  let C : Finset (Word q (m + n)) := (CL ×ˢ CR).map eqv.toEmbedding
  refine ⟨C, ?_, ?_⟩
  · simp [C, hcardL, hcardR]
  · intro w
    let u : Word q m := (eqv.symm w).1
    let v : Word q n := (eqv.symm w).2
    rcases hcovL u with ⟨cL, hcL, hdL⟩
    rcases hcovR v with ⟨cR, hcR, hdR⟩
    refine ⟨eqv (cL, cR), ?_, ?_⟩
    · simp only [C, Finset.mem_map, Finset.mem_product]
      exact ⟨(cL, cR), ⟨hcL, hcR⟩, rfl⟩
    · have hw : w = eqv (u, v) := by
        simp [u, v]
      rw [hw]
      change hammingDist (Fin.addCases u v) (Fin.addCases cL cR) ≤ rLeft + rRight
      rw [hammingDist_addCases]
      exact Nat.add_le_add hdL hdR

/-- Upper-bound Direct-Sum Theorem: `K_q(m + n, R_left + R_right) ≤ M_left * M_right`. -/
theorem hasCoveringBound_directSum {q m n rLeft rRight mLeft mRight : ℕ}
    (hL : HasCoveringBound q m rLeft mLeft)
    (hR : HasCoveringBound q n rRight mRight) :
    HasCoveringBound q (m + n) (rLeft + rRight) (mLeft * mRight) := by
  rcases hL with ⟨CL, hcardL, hcovL⟩
  rcases hR with ⟨CR, hcardR, hcovR⟩
  have hex : HasExactCoveringCode q (m + n) (rLeft + rRight) (CL.card * CR.card) :=
    hasExactCoveringCode_directSum ⟨CL, rfl, hcovL⟩ ⟨CR, rfl, hcovR⟩
  exact hasCoveringBound_mono hex.hasCoveringBound (Nat.mul_le_mul hcardL hcardR)

/-- Radius-length extension `K_q(n + 1, R + 1) ≤ K_q(n, R)` for positive alphabet size `q`. -/
theorem hasCoveringBound_succLengthRadius {q n R M : ℕ} (hq : 0 < q)
    (h : HasCoveringBound q n R M) :
    HasCoveringBound q (n + 1) (R + 1) M := by
  rcases h with ⟨C, hcard, hcov⟩
  let zZero : Fin q := ⟨0, hq⟩
  let liftWord : Word q n → Word q (n + 1) := fun c => Fin.snoc c zZero
  have hInj : Function.Injective liftWord := by
    intro a b hab
    funext i
    have hi := congrFun hab (Fin.castSucc i)
    simpa [liftWord, Fin.snoc_castSucc] using hi
  refine ⟨C.image liftWord, ?_, ?_⟩
  · simpa [Finset.card_image_of_injective _ hInj] using hcard
  · intro x
    rcases hcov (fun i => x (Fin.castSucc i)) with ⟨c, hc, hdist⟩
    refine ⟨liftWord c, Finset.mem_image_of_mem _ hc, ?_⟩
    unfold hammingDist at hdist ⊢
    let S : Finset (Fin (n + 1)) :=
      (Finset.univ.filter fun i : Fin n => x (Fin.castSucc i) ≠ c i).map
        ⟨Fin.castSucc, Fin.castSucc_injective n⟩
    have hsub :
        (Finset.univ.filter fun j : Fin (n + 1) => x j ≠ liftWord c j) ⊆
          insert (Fin.last n) S := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      revert hj
      refine Fin.lastCases ?_ ?_ j
      · intro _
        exact Finset.mem_insert_self _ _
      · intro i hj
        apply Finset.mem_insert_of_mem
        simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        refine ⟨i, ?_, rfl⟩
        intro heq
        apply hj
        simpa [liftWord, Fin.snoc_castSucc] using heq
    calc
      (Finset.univ.filter fun j : Fin (n + 1) => x j ≠ liftWord c j).card
          ≤ (insert (Fin.last n) S).card := Finset.card_le_card hsub
      _ ≤ S.card + 1 := Finset.card_insert_le _ _
      _ = (Finset.univ.filter fun i : Fin n => x (Fin.castSucc i) ≠ c i).card + 1 := by
            simp [S]
      _ ≤ R + 1 := Nat.add_le_add_right hdist 1

/-- Right-invertible additive homomorphism fiber equivalence `(ker π) × Q ≃ G`, giving exact
uniform fiber cardinality `|G| / |Q|` without quotient-group overhead. -/
def kerProdEquivOfRightInverse {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    (π : G →+ Q) (σ : Q → G) (hσ : ∀ y : Q, π (σ y) = y) :
    {k : G // π k = 0} × Q ≃ G where
  toFun p := p.1.1 + σ p.2
  invFun x := (⟨x - σ (π x), by simp [map_sub, hσ]⟩, π x)
  left_inv := by
    rintro ⟨⟨k, hk⟩, y⟩
    have hπ : π (k + σ y) = y := by simp [map_add, hk, hσ]
    ext
    · simp [hπ]
    · exact hπ
  right_inv := by
    intro x
    simp [sub_add_cancel]

/-- Exact cardinality factorization `|ker π| * |Q| = |G|` for any right-invertible additive
homomorphism `π : G →+ Q`. -/
theorem card_ker_mul_card_eq {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    [Fintype G] [Fintype Q] [DecidableEq Q]
    (π : G →+ Q) (σ : Q → G) (hσ : ∀ y : Q, π (σ y) = y) :
    Fintype.card {k : G // π k = 0} * Fintype.card Q = Fintype.card G := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (kerProdEquivOfRightInverse π σ hσ)

/-- Primary-Component Projection Obstruction: if `S ⊆ Q_left × Q_right` covers `Q_left × Q_right`
by product perturbations from `B_left × B_right`, then `|Q_left| ≤ |S| * |B_left|`. Consequently,
for any composite-alphabet split-radix quotient covering code, each prime-power factor quotient
must independently satisfy the primary Hamming sphere-covering bound, even when the full `q`-ary
sphere-covering inequality has large positive slack. -/
theorem primaryProjection_card_le_of_jointCover
    {QL QR : Type*} [Fintype QL] [DecidableEq QL] [DecidableEq QR]
    (S : Finset (QL × QR)) (BL : Finset QL) (_BR : Finset QR)
    [Add QL] [Add QR]
    (hcov : ∀ y : QL × QR, ∃ s ∈ S, ∃ bL ∈ BL, ∃ bR ∈ _BR,
      (s.1 + bL, s.2 + bR) = y)
    (hQR : Nonempty QR) :
    Fintype.card QL ≤ S.card * BL.card := by
  classical
  obtain ⟨yR⟩ := hQR
  let coverL : Finset QL :=
    (S.image Prod.fst).biUnion fun sL => BL.image fun bL => sL + bL
  have huniv : (Finset.univ : Finset QL) ⊆ coverL := by
    intro yL _
    rcases hcov (yL, yR) with ⟨s, hs, bL, hbL, _bR, _, hpair⟩
    have hyL : s.1 + bL = yL := congrArg Prod.fst hpair
    simp only [coverL, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨s.1, ⟨s, hs, rfl⟩, bL, hbL, hyL⟩
  calc
    Fintype.card QL = (Finset.univ : Finset QL).card := (Finset.card_univ).symm
    _ ≤ coverL.card := Finset.card_le_card huniv
    _ ≤ ∑ sL ∈ S.image Prod.fst, (BL.image fun bL => sL + bL).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _sL ∈ S.image Prod.fst, BL.card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = (S.image Prod.fst).card * BL.card := by simp
    _ ≤ S.card * BL.card := Nat.mul_le_mul_right _ Finset.card_image_le

/-- Surjective Center-Annihilating Primary-Component Projection Corollary:
if `C ⊆ GL × GR` covers `GL × GR` (`Nonempty GR`) by product perturbations from `BL × BR` and a
surjective additive homomorphism `πL : GL →+ QL` annihilates the left coordinates of `C`
(`∀ c ∈ C, πL c.1 = 0`), then `|QL| ≤ |BL|`. -/
theorem primaryProjection_card_le_of_surjective_centerZero
    {GL GR QL : Type*} [AddCommMonoid GL] [Add GR] [AddCommMonoid QL]
    [Fintype QL] [DecidableEq QL]
    (πL : GL →+ QL) (hSurj : Function.Surjective πL)
    (C : Finset (GL × GR)) (BL : Finset GL) (_BR : Finset GR)
    (hZeroL : ∀ c ∈ C, πL c.1 = 0)
    (hCov : ∀ x : GL × GR, ∃ c ∈ C, ∃ bL ∈ BL, ∃ bR ∈ _BR,
      (c.1 + bL, c.2 + bR) = x)
    (hGR : Nonempty GR) :
    Fintype.card QL ≤ BL.card := by
  obtain ⟨xR⟩ := hGR
  have huniv : (Finset.univ : Finset QL) ⊆ BL.image πL := by
    intro qL _
    rcases hSurj qL with ⟨xL, rfl⟩
    rcases hCov (xL, xR) with ⟨c, hc, bL, hbL, _bR, _, hpair⟩
    have hxL : c.1 + bL = xL := congrArg Prod.fst hpair
    refine Finset.mem_image.2 ⟨bL, hbL, ?_⟩
    rw [← hxL, map_add, hZeroL c hc, zero_add]
  calc
    Fintype.card QL = (Finset.univ : Finset QL).card := (Finset.card_univ).symm
    _ ≤ (BL.image πL).card := Finset.card_le_card huniv
    _ ≤ BL.card := Finset.card_image_le

end TruthMines.CoveringCodeBounds
