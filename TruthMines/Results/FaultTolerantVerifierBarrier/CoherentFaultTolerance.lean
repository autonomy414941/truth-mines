module

public import TruthMines.Results.FaultTolerantVerifierBarrier.FaultTolerantBlockCircuit

/-!
# Coherent Per-Block Space-Time Fault Tolerance and Global Noisy Rejection

Proves:
1. Single-wire computational-basis support invariance (`BitAtWire`) under `pauliStringOp`,
   `bellPauliStringOp`, and non-incident or identity `2`-qubit gates, together with linear support
   subspaces (`supportSubmodule`) and diagonal observable expectation bounds on both pure states
   and Definition 4.2 noisy mixed states;
2. Pairwise disjointness of the `3^s` intra-block row-archive lightcones `rowConeSet s k a` and
   invariance of `localRepWire s k a` outside Stage 4 (`t = 2 * k + 3`);
3. Exact coherent fault tolerance against up to `(3^s - 1) / 2` space-time Pauli faults per block
   across all `D + 1` timesteps (`ABN24PerBlockAdvSubspace`, `expVal = 1` on
   `abnOutBlockMajReject`), and against up to `2^s - 1` preparation-and-memory Pauli faults per
   block (`ABN24MemoryPerBlockAdvSubspace`, `expVal = 1` on `abnOutSingleBitReject`); and
4. Strict `> 9 / 10` rejection on both `abnOutSingleBitReject` and `abnOutBlockMajReject` (plus
   vanishing overlap with the Holevo–Helstrom accept projector `ftAcceptEffect`) for every
   Definition 4.2 `ε`-noisy mixed state `ρ` whenever `ε * 2^(ftBlockExp s k) ≤ 1 / 40`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.FaultTolerantVerifierBarrier

noncomputable section

open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

private theorem ite_true_of {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  cases ‹Decidable P› with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem ite_false_of {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  cases ‹Decidable P› with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

/-! ## 1. Support Subspaces, `BitAtWire` Invariance, and Diagonal Expectation Bounds -/

/-- `ℂ`-linear subspace of vectors `v : ι → ℂ` supported within `{y : ι | P y}`. -/
def supportSubmodule {ι : Type*} (P : ι → Prop) : Submodule ℂ (ι → ℂ) where
  carrier := {v | ∀ y : ι, ¬ P y → v y = 0}
  add_mem' ha hb y hy := by simp [ha y hy, hb y hy]
  zero_mem' _ _ := rfl
  smul_mem' c _ hv y hy := by simp [hv y hy]

theorem expVal_diagonal_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (v : ι → ℂ) :
    expVal (Matrix.diagonal fun y => ((d y : ℝ) : ℂ)) v =
      ∑ y : ι, d y * ‖v y‖ ^ 2 := by
  unfold expVal
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hmul : star (v y) * (((d y : ℝ) : ℂ) * v y) =
      ((d y : ℝ) : ℂ) * (star (v y) * v y) := by ring
  rw [hmul, complex_star_mul_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem expVal_diagonal_ge_of_support {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : ι → Prop} {d : ι → ℝ} {c : ℝ}
    (hd : ∀ y : ι, P y → c ≤ d y)
    {v : ι → ℂ} (hv_unit : IsUnitVec v) (hv_supp : v ∈ supportSubmodule P) :
    c ≤ expVal (Matrix.diagonal fun y => ((d y : ℝ) : ℂ)) v := by
  rw [expVal_diagonal_eq]
  have hpt : ∀ y : ι, c * ‖v y‖ ^ 2 ≤ d y * ‖v y‖ ^ 2 := by
    intro y
    by_cases hy : P y
    · exact mul_le_mul_of_nonneg_right (hd y hy) (sq_nonneg _)
    · have hv0 : v y = 0 := hv_supp y hy
      simp [hv0]
  calc
    c = c * 1 := (mul_one c).symm
    _ = c * ∑ y : ι, ‖v y‖ ^ 2 := by rw [hv_unit]
    _ = ∑ y : ι, c * ‖v y‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ y : ι, d y * ‖v y‖ ^ 2 := Finset.sum_le_sum fun y _ => hpt y

theorem expVal_diagonal_eq_of_support_const {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : ι → Prop} {d : ι → ℝ} {c : ℝ}
    (hd : ∀ y : ι, P y → d y = c)
    {v : ι → ℂ} (hv_unit : IsUnitVec v) (hv_supp : v ∈ supportSubmodule P) :
    expVal (Matrix.diagonal fun y => ((d y : ℝ) : ℂ)) v = c := by
  rw [expVal_diagonal_eq]
  have hpt : ∀ y : ι, d y * ‖v y‖ ^ 2 = c * ‖v y‖ ^ 2 := by
    intro y
    by_cases hy : P y
    · rw [hd y hy]
    · have hv0 : v y = 0 := hv_supp y hy
      simp [hv0]
  simp_rw [hpt, ← Finset.mul_sum]
  rw [hv_unit, mul_one]

theorem matExpVal_pureVec_eq_expVal {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : Hᴴ = H) {ψ : ι → ℂ} (hψ : IsUnitVec ψ) :
    matExpVal H (DensityMatrix.pureVec hψ) = expVal H ψ := by
  unfold matExpVal expVal
  have hhs : Matrix.trace (H * (DensityMatrix.pureVec hψ).mat) =
      hsInner H (DensityMatrix.pureVec hψ).mat := by
    unfold hsInner
    rw [hH]
  rw [hhs, hsInner_pureVec_of_conjTranspose_eq hH hψ]

/-- Finite computational-basis expansion `v = ∑ x, v x • abnBasisKet x`. -/
theorem vec_eq_sum_abnBasisKet {m : ℕ} (v : ABNOut m → ℂ) :
    v = ∑ x : ABNOut m, v x • abnBasisKet x := by
  funext y
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, abnBasisKet, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ hxy; exact ite_false_of (Ne.symm hxy) _ _
  · intro h; exact absurd (Finset.mem_univ y) h

theorem abnCircuitRangeApply_smul {m D : ℕ}
    (layers : Fin D → List (ABNTwoQubitGate m)) (t₀ : ℕ) :
    ∀ (len : ℕ) (c : ℂ) (ξ : ABNOut m → ℂ),
      abnCircuitRangeApply layers t₀ len (c • ξ) =
        c • abnCircuitRangeApply layers t₀ len ξ
  | 0, _, _ => rfl
  | len + 1, c, ξ => by
      rw [abnCircuitRangeApply.eq_2, abnCircuitRangeApply.eq_2,
        abnCircuitRangeApply_smul layers t₀ len c ξ]
      by_cases hlt : t₀ + len < D
      · simp [hlt, Matrix.mulVec_smul]
      · simp [hlt]

theorem abnCircuitRangeApply_add_vec {m D : ℕ}
    (layers : Fin D → List (ABNTwoQubitGate m)) (t₀ : ℕ) :
    ∀ (len : ℕ) (ξ₁ ξ₂ : ABNOut m → ℂ),
      abnCircuitRangeApply layers t₀ len (ξ₁ + ξ₂) =
        abnCircuitRangeApply layers t₀ len ξ₁ +
          abnCircuitRangeApply layers t₀ len ξ₂
  | 0, _, _ => rfl
  | len + 1, ξ₁, ξ₂ => by
      rw [abnCircuitRangeApply.eq_2, abnCircuitRangeApply.eq_2,
        abnCircuitRangeApply.eq_2,
        abnCircuitRangeApply_add_vec layers t₀ len ξ₁ ξ₂]
      by_cases hlt : t₀ + len < D
      · simp [hlt, Matrix.mulVec_add]
      · simp [hlt]

theorem abnCircuitRangeApply_sum {m D : ℕ} {α : Type*}
    (layers : Fin D → List (ABNTwoQubitGate m)) (t₀ len : ℕ)
    (S : Finset α) (f : α → (ABNOut m → ℂ)) :
    abnCircuitRangeApply layers t₀ len (∑ a ∈ S, f a) =
      ∑ a ∈ S, abnCircuitRangeApply layers t₀ len (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have h0 : ∀ L : ℕ, abnCircuitRangeApply layers t₀ L 0 = 0 := by
        intro L
        simpa using abnCircuitRangeApply_smul layers t₀ L 0 (0 : ABNOut m → ℂ)
      simpa using h0 len
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, abnCircuitRangeApply_add_vec, ih, Finset.sum_insert ha]

/-- Single-wire computational-basis support predicate: `v` vanishes wherever wire `w₀` ≠ `val`. -/
def BitAtWire {m : ℕ} (w₀ : Fin m) (val : Fin 2) (v : ABNOut m → ℂ) : Prop :=
  ∀ y : ABNOut m, y w₀ ≠ val → v y = 0

theorem bitAtWire_outKet {m : ℕ} {w₀ : Fin m} {val : Fin 2} {x : ABNOut m}
    (hx : x w₀ = val) :
    BitAtWire w₀ val (outKet x) := by
  intro y hy
  unfold outKet
  have hne : y ≠ x := fun h => hy (h ▸ hx)
  exact ite_false_of hne 1 0

theorem bitAtWire_pauliStringOp {m : ℕ} {w₀ : Fin m} {val : Fin 2}
    {P : Fin m → SinglePauli} (hI : P w₀ = SinglePauli.I)
    {v : ABNOut m → ℂ} (hv : BitAtWire w₀ val v) :
    BitAtWire w₀ val (pauliStringOp P *ᵥ v) := by
  intro y hy
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x w₀ = val
  · have hne : y w₀ ≠ x w₀ := by rw [hx]; exact hy
    have h0 : pauliStringOp P y x = 0 := by
      unfold pauliStringOp
      rw [Matrix.of_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ w₀) ?_
      rw [hI]
      rcases fin2_eq_zero_or_one (y w₀) with hy0 | hy1 <;>
        rcases fin2_eq_zero_or_one (x w₀) with hx0 | hx1
      · exact absurd (hy0.trans hx0.symm) hne
      · rw [hy0, hx1]; rfl
      · rw [hy1, hx0]; rfl
      · exact absurd (hy1.trans hx1.symm) hne
    rw [h0, zero_mul]
  · rw [hv x hx, mul_zero]

theorem bitAtWire_bellPauliStringOp {m : ℕ} {w₀ : Fin m} {val : Fin 2}
    {P : Fin m → ABNBellLabel} (hI : P w₀ = ABNBellLabel.bI)
    {v : ABNOut m → ℂ} (hv : BitAtWire w₀ val v) :
    BitAtWire w₀ val (bellPauliStringOp P *ᵥ v) := by
  intro y hy
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x w₀ = val
  · have hne : y w₀ ≠ x w₀ := by rw [hx]; exact hy
    have h0 : bellPauliStringOp P y x = 0 := by
      unfold bellPauliStringOp
      rw [Matrix.of_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ w₀) ?_
      rw [hI, ABNBellLabel.pauliMat_apply_eq]
      have hne' : y w₀ ≠ x w₀ + ABNBellLabel.bI.xBit := by simpa [ABNBellLabel.xBit] using hne
      exact ite_false_of hne' _ _
    rw [h0, zero_mul]
  · rw [hv x hx, mul_zero]

theorem bitAtWire_abnGateUnitary {m : ℕ} {w₀ : Fin m} {val : Fin 2}
    {g : ABNTwoQubitGate m} (hg : (w₀ ≠ g.j₁ ∧ w₀ ≠ g.j₂) ∨ g.U = 1)
    {v : ABNOut m → ℂ} (hv : BitAtWire w₀ val v) :
    BitAtWire w₀ val (abnGateUnitary g *ᵥ v) := by
  rcases hg with ⟨h1, h2⟩ | hU1
  · intro y hy
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x w₀ = val
    · have hne : y w₀ ≠ x w₀ := by rw [hx]; exact hy
      have hnot : ¬ (∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → y w = x w) :=
        fun hall => hne (hall w₀ h1 h2)
      unfold abnGateUnitary
      rw [Matrix.of_apply, ite_false_of hnot, zero_mul]
    · rw [hv x hx, mul_zero]
  · rw [abnGateUnitary_eq_one_of_U_eq_one hU1, Matrix.one_mulVec]
    exact hv

theorem bitAtWire_abnLayerUnitary {m : ℕ} {w₀ : Fin m} {val : Fin 2} :
    ∀ {L : List (ABNTwoQubitGate m)},
      (∀ g ∈ L, (w₀ ≠ g.j₁ ∧ w₀ ≠ g.j₂) ∨ g.U = 1) →
      ∀ {v : ABNOut m → ℂ}, BitAtWire w₀ val v →
        BitAtWire w₀ val (abnLayerUnitary L *ᵥ v)
  | [], _, _, hv => by
      unfold abnLayerUnitary
      simpa using hv
  | g :: gs, hL, v, hv => by
      unfold abnLayerUnitary
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      exact bitAtWire_abnGateUnitary (hL g List.mem_cons_self)
        (bitAtWire_abnLayerUnitary (fun h hh => hL h (List.mem_cons_of_mem g hh)) hv)

/-! ## 2. Disjoint Row-Archive Lightcones `rowConeSet` and Non-Copy `localRepWire` Invariance -/

/-- The `2^k + 1` intra-block wires forming the backward lightcone of `localRepWire s k a`:
all `2^k` columns of `activeSubRow s k a` together with `localRepWire s k a`. -/
def rowConeSet (s k : ℕ) (a : Fin (3 ^ s)) : Finset (Fin (2 ^ ftBlockExp s k)) :=
  insert (localRepWire s k a)
    (Finset.univ.image fun c : Fin (2 ^ k) =>
      mkWire (hk_le_ftBlockExp s k) (activeSubRow s k a) c)

theorem mem_rowConeSet_active (s k : ℕ) (a : Fin (3 ^ s)) (c : Fin (2 ^ k)) :
    mkWire (hk_le_ftBlockExp s k) (activeSubRow s k a) c ∈ rowConeSet s k a := by
  unfold rowConeSet
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨c, Finset.mem_univ c, rfl⟩)

theorem mem_rowConeSet_rep (s k : ℕ) (a : Fin (3 ^ s)) :
    localRepWire s k a ∈ rowConeSet s k a := by
  unfold rowConeSet
  exact Finset.mem_insert_self _ _

theorem wireBlock_of_mem_rowConeSet {s k : ℕ} {a : Fin (3 ^ s)}
    {w : Fin (2 ^ ftBlockExp s k)} (hw : w ∈ rowConeSet s k a) :
    wireBlock (hk_le_ftBlockExp s k) w = activeSubRow s k a ∨
      wireBlock (hk_le_ftBlockExp s k) w = repSubRow s k a := by
  unfold rowConeSet at hw
  rcases Finset.mem_insert.1 hw with rfl | hact
  · right
    unfold localRepWire
    exact wireBlock_mkWire _ _ _
  · left
    rcases Finset.mem_image.1 hact with ⟨c, _, rfl⟩
    exact wireBlock_mkWire _ _ _

theorem disjoint_rowConeSet (s k : ℕ) {a₁ a₂ : Fin (3 ^ s)} (hne : a₁ ≠ a₂) :
    Disjoint (rowConeSet s k a₁) (rowConeSet s k a₂) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  rcases wireBlock_of_mem_rowConeSet hw1 with h1 | h1 <;>
    rcases wireBlock_of_mem_rowConeSet hw2 with h2 | h2
  · exact hne (injective_activeSubRow s k (h1.symm.trans h2))
  · exact activeSubRow_ne_repSubRow s k a₁ a₂ (h1.symm.trans h2)
  · exact activeSubRow_ne_repSubRow s k a₂ a₁ (h2.symm.trans h1)
  · exact hne (injective_repSubRow s k (h1.symm.trans h2))

theorem card_rowConeSet_le (s k : ℕ) (a : Fin (3 ^ s)) :
    (rowConeSet s k a).card ≤ 2 ^ k + 1 := by
  unfold rowConeSet
  calc
    (insert (localRepWire s k a)
        (Finset.univ.image fun c : Fin (2 ^ k) =>
          mkWire (hk_le_ftBlockExp s k) (activeSubRow s k a) c)).card
      ≤ (Finset.univ.image fun c : Fin (2 ^ k) =>
          mkWire (hk_le_ftBlockExp s k) (activeSubRow s k a) c).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ (Finset.univ : Finset (Fin (2 ^ k))).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ = 2 ^ k + 1 := by simp

/-- Counting lemma for pairwise-disjoint wire sets across space-time timesteps:
at most `∑ ℓ, (F ℓ).card` indices `a : α` have a wire of `S a` hit at some timestep `ℓ`. -/
theorem card_hit_disjoint_sets_le {α ι β : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (S : α → Finset β) (hdisj : ∀ a₁ a₂ : α, a₁ ≠ a₂ → Disjoint (S a₁) (S a₂))
    (F : ι → Finset β)
    [DecidablePred fun a : α => ∃ ℓ : ι, ∃ w ∈ S a, w ∈ F ℓ] :
    (Finset.univ.filter fun a : α => ∃ ℓ : ι, ∃ w ∈ S a, w ∈ F ℓ).card ≤
      ∑ ℓ : ι, (F ℓ).card := by
  let Bad := Finset.univ.filter fun a : α => ∃ ℓ : ι, ∃ w ∈ S a, w ∈ F ℓ
  have h1 : Bad.card ≤ ∑ a ∈ Bad, ∑ ℓ : ι, (S a ∩ F ℓ).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun a ha => ?_
    have hex : ∃ ℓ : ι, ∃ w ∈ S a, w ∈ F ℓ := (Finset.mem_filter.1 ha).2
    rcases hex with ⟨ℓ₀, w₀, hwS, hwF⟩
    have hpos : 1 ≤ (S a ∩ F ℓ₀).card :=
      Finset.card_pos.2 ⟨w₀, Finset.mem_inter.2 ⟨hwS, hwF⟩⟩
    exact le_trans hpos
      (Finset.single_le_sum (f := fun ℓ => (S a ∩ F ℓ).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ℓ₀))
  rw [Finset.sum_comm] at h1
  refine le_trans h1 (Finset.sum_le_sum fun ℓ _ => ?_)
  have hbi : (∑ a ∈ Bad, (S a ∩ F ℓ).card) = (Bad.biUnion fun a => S a ∩ F ℓ).card := by
    symm
    refine Finset.card_biUnion fun a₁ _ a₂ _ hne => ?_
    exact Disjoint.mono inf_le_left inf_le_left (hdisj a₁ a₂ hne)
  rw [hbi]
  refine Finset.card_le_card fun w hw => ?_
  rcases Finset.mem_biUnion.1 hw with ⟨a, _, hwa⟩
  exact (Finset.mem_inter.1 hwa).2

/-- Outside Stage 4 (`t ≠ 2 * k + 3`), every gate `g ∈ ftBlockLayerNat s k hk t` either does not
touch `localRepWire s k a` or is an identity gate `g.U = 1`. -/
theorem repWire_idle_or_disjoint_of_ne_copy (s k : ℕ) (hk : 1 ≤ k) (a : Fin (3 ^ s))
    {t : ℕ} (ht : t ≠ 2 * k + 3) :
    ∀ g ∈ ftBlockLayerNat s k hk t,
      (localRepWire s k a ≠ g.j₁ ∧ localRepWire s k a ≠ g.j₂) ∨ g.U = 1 := by
  intro g hg
  let hkq := hk_le_ftBlockExp s k
  have hnot_act : ¬ ((repSubRow s k a).1 < 3 ^ s) := by
    dsimp [repSubRow]
    have hle := three_pow_le_four_pow s
    omega
  unfold ftBlockLayerNat at hg
  by_cases h1 : t ≤ k
  · simp only [h1, ↓reduceIte] at hg
    rcases (mem_tileBlocks_iff hkq).1 hg with ⟨sr, g₀, hg₀, rfl⟩
    by_cases hsr : sr = repSubRow s k a
    · subst hsr
      simp only [hnot_act, ↓reduceIte] at hg₀
      right
      unfold topStrideGates at hg₀
      rw [List.mem_map] at hg₀
      rcases hg₀ with ⟨j, _, rfl⟩
      dsimp only
      split_ifs <;> rfl
    · left
      refine ⟨?_, ?_⟩ <;>
        · intro heq
          have hb := congrArg (wireBlock hkq) heq
          simp only [localRepWire, liftBlockGate, wireBlock_mkWire] at hb
          exact hsr hb.symm
  · simp only [h1, ↓reduceIte] at hg
    by_cases h2 : t = k + 1
    · subst h2
      right
      exact ftBlockLayerNat_mem_slice_U_eq_one s k hk g (by
        have hn : ¬ (k + 1 ≤ k) := by omega
        unfold ftBlockLayerNat
        simpa [hn] using hg)
    · simp only [h2, ↓reduceIte] at hg
      by_cases h3 : t ≤ 2 * k + 2
      · simp only [h3, ↓reduceIte] at hg
        rcases (mem_tileBlocks_iff hkq).1 hg with ⟨sr, g₀, hg₀, rfl⟩
        by_cases hsr : sr = repSubRow s k a
        · subst hsr
          simp only [hnot_act, ↓reduceIte] at hg₀
          right
          unfold topStrideGates at hg₀
          rw [List.mem_map] at hg₀
          rcases hg₀ with ⟨j, _, rfl⟩
          dsimp only
          split_ifs <;> rfl
        · left
          refine ⟨?_, ?_⟩ <;>
            · intro heq
              have hb := congrArg (wireBlock hkq) heq
              simp only [localRepWire, liftBlockGate, wireBlock_mkWire] at hb
              exact hsr hb.symm
      · simp only [h3, ht, ↓reduceIte] at hg
        by_cases h5 : t < 2 * k + 4 + 7 * s
        · simp only [h5, ↓reduceIte] at hg
          unfold maj3TreeLayer maj3StepLayer padDisjointGates at hg
          rw [List.mem_append] at hg
          rcases hg with hact | hidle
          · left
            have hcov : g.j₁ ∈ coveredWires _ ∧ g.j₂ ∈ coveredWires _ :=
              ⟨(mem_coveredWires_iff _ g.j₁).2 ⟨g, hact, Or.inl rfl⟩,
               (mem_coveredWires_iff _ g.j₂).2 ⟨g, hact, Or.inr rfl⟩⟩
            rw [coveredWires_mkCtrlGateList] at hcov
            have hnot_leader : ∀ w ∈ (maj3StepPairs ⟨(t - (2 * k + 4)) % 7,
                Nat.mod_lt _ (by decide)⟩
                (maj3TreeLevelTriples s (localLeaderWire s k)
                  ((t - (2 * k + 4)) / 7))).flatMap (fun p => [p.1, p.2]),
                localRepWire s k a ≠ w := by
              intro w hw
              rw [List.mem_flatMap] at hw
              rcases hw with ⟨p, hp, hpw⟩
              have hstep_mem : ∃ tr ∈ maj3TreeLevelTriples s (localLeaderWire s k)
                  ((t - (2 * k + 4)) / 7),
                  w = tr.1 ∨ w = tr.2.1 ∨ w = tr.2.2 := by
                generalize (⟨(t - (2 * k + 4)) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = st at hp
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hpw
                fin_cases st <;>
                  (simp only [maj3StepPairs, List.mem_map] at hp;
                   rcases hp with ⟨tr, htr, rfl⟩;
                   rcases hpw with rfl | rfl <;> exact ⟨tr, htr, by simp⟩)
              rcases hstep_mem with ⟨tr, htr, htr_w⟩
              unfold maj3TreeLevelTriples at htr
              split_ifs at htr with hlv
              · simp only [List.mem_map, List.mem_finRange, true_and] at htr
                rcases htr with ⟨q, rfl⟩
                rcases htr_w with rfl | rfl | rfl <;>
                  exact (localLeaderWire_ne_localRepWire s k _ a).symm
              · simp at htr
            exact ⟨hnot_leader g.j₁ hcov.1, hnot_leader g.j₂ hcov.2⟩
          · right
            exact pairIdleGates_U_eq_one _ _ g hidle
        · simp only [h5, ↓reduceIte] at hg
          right
          exact padDisjointGates_nil_U_eq_one _ g hg

/-! ## 3. `ℕ`-Indexed Noisy Prefix Evolution and Single-Block Lightcone Bounds -/

/-- `ℕ`-indexed sequential noisy circuit evolution `E_t W_{t-1} ... E_1 W_0 E_0 |ξ⟩`, eliminating
`Fin.castSucc` / `Fin.last` reindexing in multi-stage inductions. -/
def noisyPrefixApply {m : ℕ} (layersNat : ℕ → List (ABNTwoQubitGate m))
    (ENat : ℕ → (Fin m → SinglePauli)) (ξ : ABNOut m → ℂ) : ℕ → (ABNOut m → ℂ)
  | 0 => pauliStringOp (ENat 0) *ᵥ ξ
  | t + 1 =>
      pauliStringOp (ENat (t + 1)) *ᵥ
        (abnLayerUnitary (layersNat t) *ᵥ noisyPrefixApply layersNat ENat ξ t)

theorem abnNoisyCircuitApply_eq_noisyPrefixApply {m D : ℕ}
    (layers : Fin D → List (ABNTwoQubitGate m))
    (E : Fin (D + 1) → (Fin m → SinglePauli))
    (layersNat : ℕ → List (ABNTwoQubitGate m))
    (ENat : ℕ → (Fin m → SinglePauli))
    (hL : ∀ ℓ : Fin D, layersNat ℓ.1 = layers ℓ)
    (hE : ∀ ℓ : Fin (D + 1), ENat ℓ.1 = E ℓ)
    (ξ : ABNOut m → ℂ) :
    abnNoisyCircuitApply D layers E ξ = noisyPrefixApply layersNat ENat ξ D := by
  have hgen : ∀ (d : ℕ) (hd : d ≤ D),
      abnNoisyCircuitApply d
          (fun i : Fin d => layers ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩)
          (fun i : Fin (d + 1) => E ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hd)⟩)
          ξ =
        noisyPrefixApply layersNat ENat ξ d := by
    intro d
    induction d with
    | zero =>
        intro hd
        unfold abnNoisyCircuitApply noisyPrefixApply
        dsimp only
        have he0 : E ⟨(0 : Fin 1).1, Nat.lt_of_lt_of_le (0 : Fin 1).2 (Nat.succ_le_succ hd)⟩ =
            ENat 0 := (hE ⟨0, Nat.zero_lt_succ D⟩).symm
        rw [he0]
    | succ d ih =>
        intro hd
        unfold abnNoisyCircuitApply noisyPrefixApply
        dsimp only
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hd)]
        have hl : layers ⟨d, Nat.lt_of_succ_le hd⟩ = layersNat d :=
          (hL ⟨d, Nat.lt_of_succ_le hd⟩).symm
        have he : E ⟨d + 1, Nat.succ_lt_succ (Nat.lt_of_succ_le hd)⟩ = ENat (d + 1) :=
          (hE ⟨d + 1, Nat.succ_lt_succ (Nat.lt_of_succ_le hd)⟩).symm
        rw [hl, he, abnLayerUnitary]
  simpa using hgen D (le_refl D)

theorem noisyPrefixApply_smul {m : ℕ} (layersNat : ℕ → List (ABNTwoQubitGate m))
    (ENat : ℕ → (Fin m → SinglePauli)) (c : ℂ) (ξ : ABNOut m → ℂ) :
    ∀ t : ℕ, noisyPrefixApply layersNat ENat (c • ξ) t =
      c • noisyPrefixApply layersNat ENat ξ t
  | 0 => by unfold noisyPrefixApply; rw [Matrix.mulVec_smul]
  | t + 1 => by
      unfold noisyPrefixApply
      rw [noisyPrefixApply_smul layersNat ENat c ξ t, Matrix.mulVec_smul, Matrix.mulVec_smul]

theorem noisyPrefixApply_tileBlocks_outKet_zero {p q : ℕ} (hpq : p ≤ q)
    (F : ℕ → Fin (2 ^ (q - p)) → List (ABNTwoQubitGate (2 ^ p)))
    (ENat : ℕ → (Fin (2 ^ q) → SinglePauli)) :
    ∀ t : ℕ,
      noisyPrefixApply (fun n => tileBlocks hpq (F n)) ENat (outKet 0) t =
        fun x => ∏ r : Fin (2 ^ (q - p)),
          noisyPrefixApply (fun n => F n r) (fun n u => ENat n (mkWire hpq r u))
            (outKet 0) t (blockSlice hpq x r)
  | 0 => by
      unfold noisyPrefixApply
      rw [outKet_zero_eq_prod_blockSlice hpq, pauliStringOp_mulVec_prod_blockSlice hpq]
  | t + 1 => by
      unfold noisyPrefixApply
      rw [noisyPrefixApply_tileBlocks_outKet_zero hpq F ENat t,
        abnLayerUnitary_tileBlocks_mulVec_prod hpq (F t),
        pauliStringOp_mulVec_prod_blockSlice hpq (ENat (t + 1))]

theorem noisyPrefixApply_faultFree_range {m D : ℕ}
    (layers : Fin D → List (ABNTwoQubitGate m))
    (ENat : ℕ → (Fin m → SinglePauli))
    (ξ : ABNOut m → ℂ) (t₀ : ℕ) :
    ∀ (len : ℕ), t₀ + len ≤ D →
      (∀ t : ℕ, t₀ < t → t ≤ t₀ + len → ENat t = fun _ => SinglePauli.I) →
      noisyPrefixApply (fun t => if h : t < D then layers ⟨t, h⟩ else []) ENat ξ (t₀ + len) =
        abnCircuitRangeApply layers t₀ len
          (noisyPrefixApply (fun t => if h : t < D then layers ⟨t, h⟩ else []) ENat ξ t₀)
  | 0, _, _ => by simp [abnCircuitRangeApply]
  | len + 1, hle, hI => by
      have hlt : t₀ + len < D := by omega
      rw [← Nat.add_assoc, noisyPrefixApply, abnCircuitRangeApply.eq_2]
      simp only [hlt, ↓reduceDIte]
      rw [noisyPrefixApply_faultFree_range layers ENat ξ t₀ len (by omega)
        (fun t ht1 ht2 => hI t ht1 (by omega))]
      have hE : ENat (t₀ + len + 1) = fun _ => SinglePauli.I :=
        hI (t₀ + len + 1) (by omega) (by omega)
      rw [hE, pauliStringOp_I, Matrix.one_mulVec]

/-- Active sub-row gate schedule across Stages 1–3 (`0 ≤ t ≤ 2 * k + 2`). -/
def activeSubRowSchedule (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    List (ABNTwoQubitGate (2 ^ k)) :=
  if t ≤ k then blockLayerGates k hk t
  else if t = k + 1 then topStrideGates k hk gateId2
  else (blockLayerGates k hk (2 * k + 2 - t)).reverse

theorem noisyPrefixApply_activeSubRow_faultFree {k : ℕ} (hk : 1 ≤ k)
    (Er : ℕ → (Fin (2 ^ k) → SinglePauli))
    (hI : ∀ t ≤ 2 * k + 3, Er t = fun _ => SinglePauli.I) :
    noisyPrefixApply (activeSubRowSchedule k hk) Er (outKet 0) (2 * k + 3) =
      outKet 0 := by
  have hprep : ∀ m ≤ k + 1,
      noisyPrefixApply (activeSubRowSchedule k hk) Er (outKet 0) m =
        rowPrepMat k hk m *ᵥ outKet 0 := by
    intro m
    induction m with
    | zero =>
        intro _
        simp [noisyPrefixApply, rowPrepMat, hI 0 (by omega), pauliStringOp_I]
    | succ m ih =>
        intro hmk
        unfold noisyPrefixApply
        rw [hI (m + 1) (by omega), pauliStringOp_I, Matrix.one_mulVec,
          ih (Nat.le_of_succ_le hmk)]
        have hle_k : m ≤ k := by omega
        have hsched : activeSubRowSchedule k hk m = blockLayerGates k hk m := by
          unfold activeSubRowSchedule; simp [hle_k]
        rw [hsched, rowPrepMat.eq_2, Matrix.mulVec_mulVec]
  have hmem :
      noisyPrefixApply (activeSubRowSchedule k hk) Er (outKet 0) (k + 2) =
        rowPrepMat k hk (k + 1) *ᵥ outKet 0 := by
    have hstep : k + 2 = (k + 1) + 1 := by omega
    rw [hstep, noisyPrefixApply, hI (k + 1 + 1) (by omega), pauliStringOp_I, Matrix.one_mulVec,
      hprep (k + 1) (le_refl _)]
    have hn1 : ¬ (k + 1 ≤ k) := by omega
    have hsched : activeSubRowSchedule k hk (k + 1) = topStrideGates k hk gateId2 := by
      unfold activeSubRowSchedule; simp [hn1]
    have hid : abnLayerUnitary (topStrideGates k hk gateId2) = 1 := by
      unfold abnLayerUnitary
      rw [prod_map_abnGateUnitary_topStrideGates, abnGateUnitary_topRootGate_gateId2]
    rw [hsched, hid, Matrix.one_mulVec]
  have huncomp : ∀ m ≤ k + 1,
      noisyPrefixApply (activeSubRowSchedule k hk) Er (outKet 0) ((k + 2) + m) =
        rowPrepMat k hk (k + 1 - m) *ᵥ outKet 0 := by
    intro m
    induction m with
    | zero =>
        intro _
        simpa using hmem
    | succ m ih =>
        intro hmk
        have hadd : (k + 2) + (m + 1) = ((k + 2) + m) + 1 := by omega
        rw [hadd, noisyPrefixApply, hI (((k + 2) + m) + 1) (by omega),
          pauliStringOp_I, Matrix.one_mulVec, ih (Nat.le_of_succ_le hmk)]
        have hn1 : ¬ ((k + 2) + m ≤ k) := by omega
        have hn2 : ¬ ((k + 2) + m = k + 1) := by omega
        have hsub : 2 * k + 2 - ((k + 2) + m) = k - m := by omega
        have hsched : activeSubRowSchedule k hk ((k + 2) + m) =
            (blockLayerGates k hk (k - m)).reverse := by
          unfold activeSubRowSchedule; simp [hn1, hn2, hsub]
        have hm1 : k + 1 - m = (k - m) + 1 := by omega
        have hm2 : k + 1 - (m + 1) = k - m := by omega
        rw [hsched, hm1, hm2, rowPrepMat.eq_2, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          abnLayerUnitary_reverse_mul_self _
            (isHermitianUnitaryGate_blockLayerGates k hk (k - m)),
          one_mul]
  have htot : 2 * k + 3 = (k + 2) + (k + 1) := by omega
  rw [htot, huncomp (k + 1) (le_refl _)]
  simp [rowPrepMat]

/-- Sub-row family for Stages 1–3 (`0 ≤ t ≤ 2 * k + 2`) matching `ftBlockLayerNat s k hk t`. -/
def stage1to3SubRowFamily (s k : ℕ) (hk : 1 ≤ k) (t : ℕ)
    (sr : Fin (2 ^ (ftBlockExp s k - k))) : List (ABNTwoQubitGate (2 ^ k)) :=
  if sr.1 < 3 ^ s then activeSubRowSchedule k hk t else topStrideGates k hk gateId2

theorem ftBlockLayerNat_eq_stage1to3 (s k : ℕ) (hk : 1 ≤ k) {t : ℕ} (ht : t ≤ 2 * k + 2) :
    ftBlockLayerNat s k hk t =
      tileBlocks (hk_le_ftBlockExp s k) (stage1to3SubRowFamily s k hk t) := by
  unfold ftBlockLayerNat stage1to3SubRowFamily activeSubRowSchedule
  by_cases h1 : t ≤ k
  · simp [h1]
  · by_cases h2 : t = k + 1
    · subst h2
      simp only [h1, ↓reduceIte]
      congr 1; funext sr; split_ifs <;> rfl
    · simp [h1, h2, ht]

/-- At timestep `2 * k + 3` (right before Stage 4 `repCopyLayer`), every active sub-row `a` with no
faults across `0 ≤ t ≤ 2 * k + 3` has `BitAtWire (localLeaderWire s k a) 0`. -/
theorem bitAtWire_localLeaderWire_at_copy {s k : ℕ} (hk : 1 ≤ k)
    (ENat : ℕ → (Fin (2 ^ ftBlockExp s k) → SinglePauli)) (a : Fin (3 ^ s))
    (hI_row : ∀ t ≤ 2 * k + 3, ∀ c : Fin (2 ^ k),
      ENat t (mkWire (hk_le_ftBlockExp s k) (activeSubRow s k a) c) = SinglePauli.I) :
    BitAtWire (localLeaderWire s k a) 0
      (noisyPrefixApply (ftBlockLayerNat s k hk) ENat (outKet 0) (2 * k + 3)) := by
  let hkq := hk_le_ftBlockExp s k
  have hprefix_eq : ∀ t ≤ 2 * k + 3,
      noisyPrefixApply (ftBlockLayerNat s k hk) ENat (outKet 0) t =
        noisyPrefixApply (fun n => tileBlocks hkq (stage1to3SubRowFamily s k hk n))
          ENat (outKet 0) t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro ht
        unfold noisyPrefixApply
        rw [ih (Nat.le_of_succ_le ht), ftBlockLayerNat_eq_stage1to3 s k hk (by omega)]
  rw [hprefix_eq (2 * k + 3) (le_refl _),
    noisyPrefixApply_tileBlocks_outKet_zero hkq (stage1to3SubRowFamily s k hk) ENat (2 * k + 3)]
  have hact_sched : ∀ n, stage1to3SubRowFamily s k hk n (activeSubRow s k a) =
      activeSubRowSchedule k hk n := by
    intro n
    unfold stage1to3SubRowFamily
    have hlt : (activeSubRow s k a).1 < 3 ^ s := a.2
    simp [hlt]
  have hrow_vec :
      noisyPrefixApply (fun n => stage1to3SubRowFamily s k hk n (activeSubRow s k a))
        (fun n c => ENat n (mkWire hkq (activeSubRow s k a) c)) (outKet 0) (2 * k + 3) =
      outKet 0 := by
    have hfn : (fun n => stage1to3SubRowFamily s k hk n (activeSubRow s k a)) =
        activeSubRowSchedule k hk := funext hact_sched
    rw [hfn]
    exact noisyPrefixApply_activeSubRow_faultFree hk _
      (fun t ht => funext (hI_row t ht))
  intro y hy
  refine Finset.prod_eq_zero (Finset.mem_univ (activeSubRow s k a)) ?_
  rw [hrow_vec]
  unfold outKet
  have hne : ABN24SuperpolynomialBarrier.blockSlice hkq y (activeSubRow s k a) ≠ 0 := by
    intro h0
    apply hy
    have hc := congrFun h0 (shorColZero k)
    dsimp [ABN24SuperpolynomialBarrier.blockSlice, localLeaderWire] at hc ⊢
    exact hc
  exact ite_false_of hne 1 0

/-- Full single-block space-time lightcone theorem: if `rowConeSet s k a` experiences zero Pauli
faults across `0 ≤ t ≤ D`, then at output time `D` (`2 * k + 4 + 7 * s ≤ D`), wire
`localRepWire s k a` is deterministically `0` on the support of the block output state. -/
theorem bitAtWire_localRepWire_of_faultFree_cone {D s k : ℕ} (hk : 1 ≤ k)
    (hDepth : 2 * k + 4 + 7 * s ≤ D)
    (ENat : ℕ → (Fin (2 ^ ftBlockExp s k) → SinglePauli)) (a : Fin (3 ^ s))
    (hCone : ∀ t ≤ D, ∀ w ∈ rowConeSet s k a, ENat t w = SinglePauli.I) :
    BitAtWire (localRepWire s k a) 0
      (noisyPrefixApply (ftBlockLayerNat s k hk) ENat (outKet 0) D) := by
  have hrep_pre : ∀ t ≤ 2 * k + 3,
      BitAtWire (localRepWire s k a) 0
        (noisyPrefixApply (ftBlockLayerNat s k hk) ENat (outKet 0) t) := by
    intro t
    induction t with
    | zero =>
        intro _
        unfold noisyPrefixApply
        exact bitAtWire_pauliStringOp (hCone 0 (by omega) _ (mem_rowConeSet_rep s k a))
          (bitAtWire_outKet rfl)
    | succ t ih =>
        intro ht
        unfold noisyPrefixApply
        refine bitAtWire_pauliStringOp (hCone (t + 1) (by omega) _ (mem_rowConeSet_rep s k a)) ?_
        exact bitAtWire_abnLayerUnitary
          (repWire_idle_or_disjoint_of_ne_copy s k hk a (by omega))
          (ih (Nat.le_of_succ_le ht))
  have hlead_pre : BitAtWire (localLeaderWire s k a) 0
      (noisyPrefixApply (ftBlockLayerNat s k hk) ENat (outKet 0) (2 * k + 3)) :=
    bitAtWire_localLeaderWire_at_copy hk ENat a
      (fun t ht c => hCone t (by omega) _ (mem_rowConeSet_active s k a c))
  have hafter_copy :
      BitAtWire (localRepWire s k a) 0
        (noisyPrefixApply (ftBlockLayerNat s k hk) ENat (outKet 0) (2 * k + 4)) := by
    have hstep : 2 * k + 4 = (2 * k + 3) + 1 := by omega
    rw [hstep, noisyPrefixApply]
    refine bitAtWire_pauliStringOp
      (hCone (2 * k + 3 + 1) (by omega) _ (mem_rowConeSet_rep s k a)) ?_
    have hlay : ftBlockLayerNat s k hk (2 * k + 3) = repCopyLayer s k := by
      unfold ftBlockLayerNat
      have h1 : ¬ (2 * k + 3 ≤ k) := by omega
      have h2 : ¬ (2 * k + 3 = k + 1) := by omega
      have h3 : ¬ (2 * k + 3 ≤ 2 * k + 2) := by omega
      simp [h1, h2, h3]
    rw [hlay]
    set v_pre := noisyPrefixApply (ftBlockLayerNat s k hk) ENat (outKet 0) (2 * k + 3)
    have hrep0 := hrep_pre (2 * k + 3) (le_refl _)
    rw [vec_eq_sum_abnBasisKet v_pre]
    have hsum_mv :
        abnLayerUnitary (repCopyLayer s k) *ᵥ (∑ x, v_pre x • abnBasisKet x) =
          ∑ x, v_pre x • (abnLayerUnitary (repCopyLayer s k) *ᵥ abnBasisKet x) := by
      classical
      have hrec : ∀ S : Finset (ABNOut (2 ^ ftBlockExp s k)),
          abnLayerUnitary (repCopyLayer s k) *ᵥ (∑ x ∈ S, v_pre x • abnBasisKet x) =
            ∑ x ∈ S, v_pre x • (abnLayerUnitary (repCopyLayer s k) *ᵥ abnBasisKet x) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
            rw [Finset.sum_insert hx, Matrix.mulVec_add, Matrix.mulVec_smul, ih,
              Finset.sum_insert hx]
      exact hrec Finset.univ
    rw [hsum_mv]
    simp_rw [abnLayerUnitary_repCopyLayer_mulVec_abnBasisKet]
    intro y hy
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hxl : x (localLeaderWire s k a) = 0
    · by_cases hxr : x (localRepWire s k a) = 0
      · have hzero : applyRepCopyBits s k x (localRepWire s k a) = 0 := by
          rw [applyRepCopyBits_localRepWire, hxl, hxr, add_zero]
        have hket0 : abnBasisKet (applyRepCopyBits s k x) y = 0 :=
          bitAtWire_outKet hzero y hy
        rw [hket0, mul_zero]
      · have hv0 : v_pre x = 0 := hrep0 x hxr
        rw [hv0, zero_mul]
    · have hv0 : v_pre x = 0 := hlead_pre x hxl
      rw [hv0, zero_mul]
  have hpost : ∀ r ≤ D - (2 * k + 4),
      BitAtWire (localRepWire s k a) 0
        (noisyPrefixApply (ftBlockLayerNat s k hk) ENat (outKet 0) ((2 * k + 4) + r)) := by
    intro r
    induction r with
    | zero =>
        intro _
        simpa using hafter_copy
    | succ r ih =>
        intro hr
        have hadd : (2 * k + 4) + (r + 1) = ((2 * k + 4) + r) + 1 := by omega
        rw [hadd, noisyPrefixApply]
        refine bitAtWire_pauliStringOp
          (hCone (((2 * k + 4) + r) + 1) (by omega) _ (mem_rowConeSet_rep s k a)) ?_
        exact bitAtWire_abnLayerUnitary
          (repWire_idle_or_disjoint_of_ne_copy s k hk a (by omega))
          (ih (Nat.le_of_succ_le hr))
  have htot : D = (2 * k + 4) + (D - (2 * k + 4)) := by omega
  have hres := hpost (D - (2 * k + 4)) (le_refl _)
  rwa [← htot] at hres

/-- Single-block space-time fault-tolerance corollary: `≤ (3^s - 1) / 2` Pauli faults across
`0 ≤ ℓ ≤ D` guarantee `2 * hammingWeight (fun a => y (localRepWire s k a)) < 3^s` on the entire
support of the block output vector. -/
theorem singleBlock_perBlockAdv_support {D s k : ℕ} (hk : 1 ≤ k)
    (hDepth : 2 * k + 4 + 7 * s ≤ D)
    (Eb : Fin (D + 1) → (Fin (2 ^ ftBlockExp s k) → SinglePauli))
    (hbudget :
      (∑ ℓ : Fin (D + 1),
        (Finset.univ.filter fun w : Fin (2 ^ ftBlockExp s k) => Eb ℓ w ≠ SinglePauli.I).card) ≤
      (3 ^ s - 1) / 2)
    (y : ABNOut (2 ^ ftBlockExp s k))
    (hy : abnNoisyCircuitApply D (fun ℓ => ftBlockLayerNat s k hk ℓ.1) Eb (outKet 0) y ≠ 0) :
    2 * hammingWeight (fun a : Fin (3 ^ s) => y (localRepWire s k a)) < 3 ^ s := by
  classical
  let ENat : ℕ → (Fin (2 ^ ftBlockExp s k) → SinglePauli) := fun t =>
    if h : t < D + 1 then Eb ⟨t, h⟩ else fun _ => SinglePauli.I
  have heq : abnNoisyCircuitApply D (fun ℓ => ftBlockLayerNat s k hk ℓ.1) Eb (outKet 0) =
      noisyPrefixApply (ftBlockLayerNat s k hk) ENat (outKet 0) D :=
    abnNoisyCircuitApply_eq_noisyPrefixApply _ Eb _ ENat (fun _ => rfl)
      (fun ℓ => by dsimp [ENat]; simp [ℓ.2]) (outKet 0)
  rw [heq] at hy
  let F : Fin (D + 1) → Finset (Fin (2 ^ ftBlockExp s k)) := fun ℓ =>
    Finset.univ.filter fun w => Eb ℓ w ≠ SinglePauli.I
  have hsub :
      (Finset.univ.filter fun a : Fin (3 ^ s) => y (localRepWire s k a) ≠ 0) ⊆
      (Finset.univ.filter fun a : Fin (3 ^ s) =>
        ∃ ℓ : Fin (D + 1), ∃ w ∈ rowConeSet s k a, w ∈ F ℓ) := by
    intro a ha
    have hya : y (localRepWire s k a) ≠ 0 := (Finset.mem_filter.1 ha).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hno
    push Not at hno
    have hCone : ∀ t ≤ D, ∀ w ∈ rowConeSet s k a, ENat t w = SinglePauli.I := by
      intro t ht w hw
      have hlt : t < D + 1 := by omega
      dsimp [ENat]
      split_ifs
      by_contra hneI
      exact hno ⟨t, hlt⟩ w hw (Finset.mem_filter.2 ⟨Finset.mem_univ w, hneI⟩)
    exact hy (bitAtWire_localRepWire_of_faultFree_cone hk hDepth ENat a hCone y hya)
  have hwt_le :
      hammingWeight (fun a : Fin (3 ^ s) => y (localRepWire s k a)) ≤ (3 ^ s - 1) / 2 := by
    calc
      hammingWeight (fun a : Fin (3 ^ s) => y (localRepWire s k a))
        ≤ (Finset.univ.filter fun a : Fin (3 ^ s) =>
            ∃ ℓ : Fin (D + 1), ∃ w ∈ rowConeSet s k a, w ∈ F ℓ).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ ℓ : Fin (D + 1), (F ℓ).card :=
          card_hit_disjoint_sets_le (rowConeSet s k) (fun _ _ h => disjoint_rowConeSet s k h) F
      _ ≤ (3 ^ s - 1) / 2 := hbudget
  have hpos : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by decide)
  omega

/-- Single-block preparation-and-memory fault-tolerance corollary: `≤ 2^s - 1` Pauli faults in
`0 ≤ ℓ ≤ k + 2` (and `I` for `ℓ > k + 2`) guarantee `y (localAccWire s k) = 0` on the entire
support of the block output vector. -/
theorem singleBlock_memoryAdv_support {D s k : ℕ} (hk : 1 ≤ k)
    (hDepth : 2 * k + 4 + 7 * s ≤ D)
    (Eb : Fin (D + 1) → (Fin (2 ^ ftBlockExp s k) → SinglePauli))
    (hafter : ∀ (ℓ : Fin (D + 1)) (w : Fin (2 ^ ftBlockExp s k)),
      (k + 1) + 1 < ℓ.1 → Eb ℓ w = SinglePauli.I)
    (hbudget :
      (∑ ℓ : Fin (D + 1),
        (Finset.univ.filter fun w : Fin (2 ^ ftBlockExp s k) => Eb ℓ w ≠ SinglePauli.I).card) ≤
      2 ^ s - 1)
    (y : ABNOut (2 ^ ftBlockExp s k))
    (hy : abnNoisyCircuitApply D (fun ℓ => ftBlockLayerNat s k hk ℓ.1) Eb (outKet 0) y ≠ 0) :
    y (localAccWire s k) = 0 := by
  classical
  let blockLayers : Fin D → List (ABNTwoQubitGate (2 ^ ftBlockExp s k)) :=
    fun ℓ => ftBlockLayerNat s k hk ℓ.1
  let layersNat : ℕ → List (ABNTwoQubitGate (2 ^ ftBlockExp s k)) :=
    fun t => if h : t < D then blockLayers ⟨t, h⟩ else []
  let ENat : ℕ → (Fin (2 ^ ftBlockExp s k) → SinglePauli) :=
    fun t => if h : t < D + 1 then Eb ⟨t, h⟩ else fun _ => SinglePauli.I
  have heq1 : abnNoisyCircuitApply D blockLayers Eb (outKet 0) =
      noisyPrefixApply layersNat ENat (outKet 0) D :=
    abnNoisyCircuitApply_eq_noisyPrefixApply blockLayers Eb layersNat ENat
      (fun ℓ => by dsimp [layersNat]; simp [ℓ.2])
      (fun ℓ => by dsimp [ENat]; simp [ℓ.2]) (outKet 0)
  have hsplitD : D = (2 * k + 3) + (D - (2 * k + 3)) := by omega
  have hrange :
      noisyPrefixApply layersNat ENat (outKet 0) D =
        abnCircuitRangeApply blockLayers (2 * k + 3) (D - (2 * k + 3))
          (noisyPrefixApply layersNat ENat (outKet 0) (2 * k + 3)) := by
    conv_lhs => rw [hsplitD]
    refine noisyPrefixApply_faultFree_range blockLayers ENat (outKet 0) (2 * k + 3)
      (D - (2 * k + 3)) (by omega) ?_
    intro t ht1 _
    funext w
    dsimp [ENat]
    split_ifs with hlt
    · exact hafter ⟨t, hlt⟩ w (by dsimp; omega)
    · rfl
  have hpre_eq : ∀ t ≤ 2 * k + 3,
      noisyPrefixApply layersNat ENat (outKet 0) t =
        noisyPrefixApply (ftBlockLayerNat s k hk) ENat (outKet 0) t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro ht
        unfold noisyPrefixApply
        rw [ih (Nat.le_of_succ_le ht)]
        have hlt : t < D := by omega
        have hl : layersNat t = ftBlockLayerNat s k hk t := by
          dsimp [layersNat, blockLayers]; simp [hlt]
        rw [hl]
  rw [heq1, hrange, hpre_eq (2 * k + 3) (le_refl _)] at hy
  set v_pre := noisyPrefixApply (ftBlockLayerNat s k hk) ENat (outKet 0) (2 * k + 3)
  let F : Fin (D + 1) → Finset (Fin (2 ^ ftBlockExp s k)) := fun ℓ =>
    Finset.univ.filter fun w => Eb ℓ w ≠ SinglePauli.I
  have hx_wt : ∀ x : ABNOut (2 ^ ftBlockExp s k), v_pre x ≠ 0 →
      hammingWeight (fun a : Fin (3 ^ s) => x (localLeaderWire s k a)) < 2 ^ s := by
    intro x hx
    have hsub :
        (Finset.univ.filter fun a : Fin (3 ^ s) => x (localLeaderWire s k a) ≠ 0) ⊆
        (Finset.univ.filter fun a : Fin (3 ^ s) =>
          ∃ ℓ : Fin (D + 1), ∃ w ∈ rowConeSet s k a, w ∈ F ℓ) := by
      intro a ha
      have hxa : x (localLeaderWire s k a) ≠ 0 := (Finset.mem_filter.1 ha).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hno
      push Not at hno
      have hI_row : ∀ t ≤ 2 * k + 3, ∀ c : Fin (2 ^ k),
          ENat t (mkWire (hk_le_ftBlockExp s k) (activeSubRow s k a) c) = SinglePauli.I := by
        intro t ht c
        have hlt : t < D + 1 := by omega
        dsimp [ENat]
        split_ifs
        by_contra hneI
        exact hno ⟨t, hlt⟩ _ (mem_rowConeSet_active s k a c)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hneI⟩)
      exact hx (bitAtWire_localLeaderWire_at_copy hk ENat a hI_row x hxa)
    have hle :
        hammingWeight (fun a : Fin (3 ^ s) => x (localLeaderWire s k a)) ≤ 2 ^ s - 1 := by
      calc
        hammingWeight (fun a : Fin (3 ^ s) => x (localLeaderWire s k a))
          ≤ (Finset.univ.filter fun a : Fin (3 ^ s) =>
              ∃ ℓ : Fin (D + 1), ∃ w ∈ rowConeSet s k a, w ∈ F ℓ).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ ℓ : Fin (D + 1), (F ℓ).card :=
            card_hit_disjoint_sets_le (rowConeSet s k) (fun _ _ h => disjoint_rowConeSet s k h) F
        _ ≤ 2 ^ s - 1 := hbudget
    have hpos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    omega
  rw [vec_eq_sum_abnBasisKet v_pre, abnCircuitRangeApply_sum] at hy
  by_contra hy_ne
  apply hy
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [abnCircuitRangeApply_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hvx : v_pre x = 0
  · rw [hvx, zero_mul]
  · rcases ftBlock_copy_and_maj3_apply (D := D) hk hDepth x with ⟨y_x, hyx_eq, hyx_acc, _⟩
    have hacc0 : y_x (localAccWire s k) = 0 := by
      rw [hyx_acc]
      exact maj3Tree_eq_zero_of_lt_two_pow (hx_wt x hvx)
    have hket0 : abnCircuitRangeApply blockLayers (2 * k + 3) (D - (2 * k + 3))
        (abnBasisKet x) y = 0 := by
      change abnCircuitRangeApply (fun ℓ : Fin D => ftBlockLayerNat s k hk ℓ.1) _ _ _ y = 0
      rw [hyx_eq, abnBasisKet_eq_outKet]
      exact bitAtWire_outKet hacc0 y hy_ne
    rw [hket0, mul_zero]

/-- Noiseless single-block output (`Eb ≡ I`) outputs `0` on both `localAccWire` and all
`localRepWire` wires. -/
theorem singleBlock_noiseless_support {D s k : ℕ} (hk : 1 ≤ k)
    (hDepth : 2 * k + 4 + 7 * s ≤ D)
    (Eb : Fin (D + 1) → (Fin (2 ^ ftBlockExp s k) → SinglePauli))
    (hI : ∀ (ℓ : Fin (D + 1)) (w : Fin (2 ^ ftBlockExp s k)), Eb ℓ w = SinglePauli.I)
    (y : ABNOut (2 ^ ftBlockExp s k))
    (hy : abnNoisyCircuitApply D (fun ℓ => ftBlockLayerNat s k hk ℓ.1) Eb (outKet 0) y ≠ 0) :
    y (localAccWire s k) = 0 ∧
      2 * hammingWeight (fun a : Fin (3 ^ s) => y (localRepWire s k a)) < 3 ^ s := by
  have hzero : (∑ ℓ : Fin (D + 1),
      (Finset.univ.filter fun w : Fin (2 ^ ftBlockExp s k) => Eb ℓ w ≠ SinglePauli.I).card) = 0 := by
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _
    push Not
    exact hI ℓ w
  exact ⟨singleBlock_memoryAdv_support hk hDepth Eb (fun ℓ w _ => hI ℓ w) (by omega) y hy,
         singleBlock_perBlockAdv_support hk hDepth Eb (by omega) y hy⟩

/-! ## 4. Global `R`-Block Coherent Subspace Rejection and Noisy Mixed-State Separation -/

theorem abnNoisyCircuitApply_ftVerifierLayers_initValid {D s k : ℕ} (hk : 1 ≤ k)
    (hqD : ftBlockExp s k ≤ D)
    (E : Fin (D + 1) → (Fin (2 ^ D) → SinglePauli))
    {ξ : ABNOut (2 ^ D) → ℂ} (hinit : ABNInitValid (2 ^ D) ξ) :
    abnNoisyCircuitApply D (ftVerifierLayers D s k hk hqD) E ξ =
      (ξ 0) • fun y : ABNOut (2 ^ D) =>
        ∏ b : Fin (2 ^ (D - ftBlockExp s k)),
          abnNoisyCircuitApply D (fun ℓ => ftBlockLayerNat s k hk ℓ.1)
            (fun ℓ w => E ℓ (mkWire hqD b w)) (outKet 0)
            (ABN24SuperpolynomialBarrier.blockSlice hqD y b) := by
  let ENat : ℕ → (Fin (2 ^ D) → SinglePauli) := fun t =>
    if h : t < D + 1 then E ⟨t, h⟩ else fun _ => SinglePauli.I
  have h1 := abnNoisyCircuitApply_eq_noisyPrefixApply
    (ftVerifierLayers D s k hk hqD) E
    (fun t => tileBlocks hqD fun _ => ftBlockLayerNat s k hk t) ENat
    (fun _ => rfl) (fun ℓ => by dsimp [ENat]; simp [ℓ.2]) ξ
  conv_lhs => rw [h1, abnInitValid_eq_smul_outKet_zero hinit]
  rw [noisyPrefixApply_smul,
    noisyPrefixApply_tileBlocks_outKet_zero hqD
      (fun t _ => ftBlockLayerNat s k hk t) ENat D]
  congr 1
  funext y
  refine Finset.prod_congr rfl fun b _ => ?_
  have hb := abnNoisyCircuitApply_eq_noisyPrefixApply
    (fun ℓ : Fin D => ftBlockLayerNat s k hk ℓ.1)
    (fun ℓ w => E ℓ (mkWire hqD b w))
    (ftBlockLayerNat s k hk)
    (fun t w => ENat t (mkWire hqD b w))
    (fun _ => rfl)
    (fun ℓ => by funext w; dsimp [ENat]; simp [ℓ.2])
    (outKet 0)
  rw [hb]

/-- Exact expectation `1` on `abnOutBlockMajReject` for every unit vector in the coherent per-block
`≤ (3^s - 1) / 2` space-time Pauli fault subspace across all `D + 1` timesteps. -/
theorem expVal_abnOutBlockMajReject_perBlockAdv {D s k : ℕ} (hk : 1 ≤ k)
    (hqD : ftBlockExp s k ≤ D) (hDepth : 2 * k + 4 + 7 * s ≤ D)
    {v : ABNOut (2 ^ D) → ℂ} (hv_unit : IsUnitVec v)
    (hv_mem : v ∈ ABN24PerBlockAdvSubspace (ftVerifierLayers D s k hk hqD)
      (ftBlockWire hqD) ((3 ^ s - 1) / 2)) :
    expVal (abnOutBlockMajReject (ftRepWire hqD)) v = 1 := by
  let P : ABNOut (2 ^ D) → Prop := fun y =>
    ∀ b : Fin (2 ^ (D - ftBlockExp s k)),
      2 * hammingWeight (fun a : Fin (3 ^ s) => y (ftRepWire hqD b a)) < 3 ^ s
  have hspan : ABN24PerBlockAdvSubspace (ftVerifierLayers D s k hk hqD)
      (ftBlockWire hqD) ((3 ^ s - 1) / 2) ≤ supportSubmodule P := by
    unfold ABN24PerBlockAdvSubspace
    refine Submodule.span_le.mpr ?_
    rintro w ⟨E, ξ, hbudget, hinit, rfl⟩
    intro y hnotP
    dsimp only [P] at hnotP
    push Not at hnotP
    rcases hnotP with ⟨b₀, hb₀⟩
    rw [abnNoisyCircuitApply_ftVerifierLayers_initValid hk hqD E hinit]
    simp only [Pi.smul_apply, smul_eq_mul]
    suffices h0 : abnNoisyCircuitApply D (fun ℓ => ftBlockLayerNat s k hk ℓ.1)
        (fun ℓ u => E ℓ (mkWire hqD b₀ u)) (outKet 0)
        (ABN24SuperpolynomialBarrier.blockSlice hqD y b₀) = 0 by
      rw [Finset.prod_eq_zero (Finset.mem_univ b₀) h0, mul_zero]
    by_contra hnz
    have hlt := singleBlock_perBlockAdv_support hk hDepth
      (fun ℓ u => E ℓ (mkWire hqD b₀ u)) (hbudget b₀)
      (ABN24SuperpolynomialBarrier.blockSlice hqD y b₀) hnz
    have hslice_eq : (fun a : Fin (3 ^ s) =>
        ABN24SuperpolynomialBarrier.blockSlice hqD y b₀ (localRepWire s k a)) =
        (fun a : Fin (3 ^ s) => y (ftRepWire hqD b₀ a)) := rfl
    rw [hslice_eq] at hlt
    omega
  let d : ABNOut (2 ^ D) → ℝ := fun y =>
    (1 / ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ)) *
      ∑ b : Fin (2 ^ (D - ftBlockExp s k)),
        if 2 * hammingWeight (fun a : Fin (3 ^ s) => y (ftRepWire hqD b a)) < 3 ^ s
        then (1 : ℝ) else 0
  have hmat : abnOutBlockMajReject (ftRepWire hqD) =
      Matrix.diagonal (fun y => ((d y : ℝ) : ℂ)) := by
    unfold abnOutBlockMajReject
    congr 1
    funext y
    dsimp [d]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  rw [hmat]
  refine expVal_diagonal_eq_of_support_const (P := P) (d := d) (c := 1) ?_ hv_unit (hspan hv_mem)
  intro y hy
  dsimp [d]
  have hsum : (∑ b : Fin (2 ^ (D - ftBlockExp s k)),
      if 2 * hammingWeight (fun a : Fin (3 ^ s) => y (ftRepWire hqD b a)) < 3 ^ s
      then (1 : ℝ) else 0) = ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ) := by
    have h1 : ∀ b : Fin (2 ^ (D - ftBlockExp s k)),
        (if 2 * hammingWeight (fun a : Fin (3 ^ s) => y (ftRepWire hqD b a)) < 3 ^ s
         then (1 : ℝ) else 0) = 1 := fun b => ite_true_of (hy b) 1 0
    simp_rw [h1]
    simp
  rw [hsum]
  have hR_pos : (0 : ℝ) < ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ) := by positivity
  exact one_div_mul_cancel hR_pos.ne'

/-- Exact expectation `1` on `abnOutSingleBitReject` for every unit vector in the coherent
per-block `≤ 2^s - 1` preparation-and-memory Pauli fault subspace. -/
theorem expVal_abnOutSingleBitReject_memoryPerBlockAdv {D s k : ℕ} (hk : 1 ≤ k)
    (hqD : ftBlockExp s k ≤ D) (hDepth : 2 * k + 4 + 7 * s ≤ D)
    {v : ABNOut (2 ^ D) → ℂ} (hv_unit : IsUnitVec v)
    (hv_mem : v ∈ ABN24MemoryPerBlockAdvSubspace (ftVerifierLayers D s k hk hqD)
      (ftBlockWire hqD) (k + 1) (2 ^ s - 1)) :
    expVal (abnOutSingleBitReject (ftAccWire hqD)) v = 1 := by
  let P : ABNOut (2 ^ D) → Prop := fun y =>
    ∀ b : Fin (2 ^ (D - ftBlockExp s k)), y (ftAccWire hqD b) = 0
  have hspan : ABN24MemoryPerBlockAdvSubspace (ftVerifierLayers D s k hk hqD)
      (ftBlockWire hqD) (k + 1) (2 ^ s - 1) ≤ supportSubmodule P := by
    unfold ABN24MemoryPerBlockAdvSubspace
    refine Submodule.span_le.mpr ?_
    rintro w ⟨E, ξ, hafter, hbudget, hinit, rfl⟩
    intro y hnotP
    dsimp only [P] at hnotP
    push Not at hnotP
    rcases hnotP with ⟨b₀, hb₀⟩
    rw [abnNoisyCircuitApply_ftVerifierLayers_initValid hk hqD E hinit]
    simp only [Pi.smul_apply, smul_eq_mul]
    suffices h0 : abnNoisyCircuitApply D (fun ℓ => ftBlockLayerNat s k hk ℓ.1)
        (fun ℓ u => E ℓ (mkWire hqD b₀ u)) (outKet 0)
        (ABN24SuperpolynomialBarrier.blockSlice hqD y b₀) = 0 by
      rw [Finset.prod_eq_zero (Finset.mem_univ b₀) h0, mul_zero]
    by_contra hnz
    have hacc0 := singleBlock_memoryAdv_support hk hDepth
      (fun ℓ u => E ℓ (mkWire hqD b₀ u))
      (fun ℓ u hlt => hafter ℓ (mkWire hqD b₀ u) hlt)
      (hbudget b₀) (ABN24SuperpolynomialBarrier.blockSlice hqD y b₀) hnz
    exact hb₀ hacc0
  let d : ABNOut (2 ^ D) → ℝ := fun y =>
    (1 / ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ)) *
      ∑ b : Fin (2 ^ (D - ftBlockExp s k)),
        if y (ftAccWire hqD b) = 0 then (1 : ℝ) else 0
  have hmat : abnOutSingleBitReject (ftAccWire hqD) =
      Matrix.diagonal (fun y => ((d y : ℝ) : ℂ)) := by
    unfold abnOutSingleBitReject
    congr 1
    funext y
    dsimp [d]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  rw [hmat]
  refine expVal_diagonal_eq_of_support_const (P := P) (d := d) (c := 1) ?_ hv_unit (hspan hv_mem)
  intro y hy
  dsimp [d]
  have hsum : (∑ b : Fin (2 ^ (D - ftBlockExp s k)),
      if y (ftAccWire hqD b) = 0 then (1 : ℝ) else 0) =
      ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ) := by
    have h1 : ∀ b : Fin (2 ^ (D - ftBlockExp s k)),
        (if y (ftAccWire hqD b) = 0 then (1 : ℝ) else 0) = 1 :=
      fun b => ite_true_of (hy b) 1 0
    simp_rw [h1]
    simp
  rw [hsum]
  have hR_pos : (0 : ℝ) < ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ) := by positivity
  exact one_div_mul_cancel hR_pos.ne'

/-- Diagonal Holevo–Helstrom accept projector (`1` iff strictly fewer than `(39 / 40) R` blocks
output `0` on `ftAccWire`). -/
def ftAcceptEffect {D s k : ℕ} (hqD : ftBlockExp s k ≤ D) :
    Matrix (ABNOut (2 ^ D)) (ABNOut (2 ^ D)) ℂ :=
  Matrix.diagonal fun y =>
    if 40 * (Finset.univ.filter fun b : Fin (2 ^ (D - ftBlockExp s k)) =>
        y (ftAccWire hqD b) = 0).card <
       39 * 2 ^ (D - ftBlockExp s k)
    then 1 else 0

theorem conjTranspose_ftAcceptEffect {D s k : ℕ} (hqD : ftBlockExp s k ≤ D) :
    (ftAcceptEffect hqD)ᴴ = ftAcceptEffect hqD := by
  unfold ftAcceptEffect
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext y
  dsimp only [Pi.star_apply]
  split_ifs <;> simp

theorem ftAcceptEffect_mul_self {D s k : ℕ} (hqD : ftBlockExp s k ≤ D) :
    ftAcceptEffect hqD * ftAcceptEffect hqD = ftAcceptEffect hqD := by
  unfold ftAcceptEffect
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext y
  split_ifs <;> simp

theorem isQuantumEffect_ftAcceptEffect {D s k : ℕ} (hqD : ftBlockExp s k ≤ D) :
    IsQuantumEffect (ftAcceptEffect hqD) :=
  isQuantumEffect_of_proj (conjTranspose_ftAcceptEffect hqD) (ftAcceptEffect_mul_self hqD)

/-- Good computational-basis output predicate under `ε`-bounded global adversarial faults:
at least `(39 / 40) R` blocks reject on **both** `ftAccWire` and `ftRepWire`. -/
def IsGoodNoisyOutString {D s k : ℕ} (hqD : ftBlockExp s k ≤ D)
    (y : ABNOut (2 ^ D)) : Prop :=
  39 * 2 ^ (D - ftBlockExp s k) ≤
    40 * (Finset.univ.filter fun b : Fin (2 ^ (D - ftBlockExp s k)) =>
      y (ftAccWire hqD b) = 0).card ∧
  39 * 2 ^ (D - ftBlockExp s k) ≤
    40 * (Finset.univ.filter fun b : Fin (2 ^ (D - ftBlockExp s k)) =>
      2 * hammingWeight (fun a : Fin (3 ^ s) => y (ftRepWire hqD b a)) < 3 ^ s).card

theorem advSubspace_le_goodNoisySupport {D s k : ℕ} (hk : 1 ≤ k)
    (hqD : ftBlockExp s k ≤ D) (hDepth : 2 * k + 4 + 7 * s ≤ D)
    {ε : ℝ} (hε : ε * ((2 ^ ftBlockExp s k : ℕ) : ℝ) ≤ 1 / 40) :
    ABN24AdvSubspace (ftVerifierLayers D s k hk hqD) (2 ^ D) ε ≤
      supportSubmodule (IsGoodNoisyOutString hqD) := by
  unfold ABN24AdvSubspace
  refine Submodule.span_le.mpr ?_
  rintro w ⟨S, E, ξ, hbudget, hsupp, hinit, rfl⟩
  intro y hnotGood
  rw [abnNoisyCircuitApply_ftVerifierLayers_initValid hk hqD E hinit]
  simp only [Pi.smul_apply, smul_eq_mul]
  let Touched : Finset (Fin (2 ^ (D - ftBlockExp s k))) :=
    Finset.univ.biUnion fun ℓ : Fin (D + 1) => (S ℓ).image (wireBlock hqD)
  have hcard_touched : 40 * Touched.card ≤ 2 ^ (D - ftBlockExp s k) := by
    have hnat_le : Touched.card ≤ ∑ ℓ : Fin (D + 1), (S ℓ).card := by
      calc
        Touched.card
          ≤ ∑ ℓ : Fin (D + 1), ((S ℓ).image (wireBlock hqD)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ ℓ : Fin (D + 1), (S ℓ).card :=
            Finset.sum_le_sum fun ℓ _ => Finset.card_image_le
    have hreal_le : (Touched.card : ℝ) ≤ ∑ ℓ : Fin (D + 1), ((S ℓ).card : ℝ) := by
      exact_mod_cast hnat_le
    have hR_pos : (0 : ℝ) ≤ ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ) := by positivity
    have hpow_split :
        ((2 ^ D : ℕ) : ℝ) =
          ((2 ^ ftBlockExp s k : ℕ) : ℝ) * ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ) := by
      norm_cast
      rw [← Nat.pow_add, Nat.add_sub_of_le hqD]
    have hle_real :
        (Touched.card : ℝ) ≤ (1 / 40 : ℝ) * ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ) := by
      calc
        (Touched.card : ℝ)
          ≤ ∑ ℓ : Fin (D + 1), ((S ℓ).card : ℝ) := hreal_le
        _ ≤ ε * ((2 ^ D : ℕ) : ℝ) := hbudget
        _ = (ε * ((2 ^ ftBlockExp s k : ℕ) : ℝ)) *
              ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ) := by rw [hpow_split]; ring
        _ ≤ (1 / 40 : ℝ) * ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hε hR_pos
    have hle40 : (40 * (Touched.card : ℝ)) ≤ ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ) := by linarith
    exact_mod_cast hle40
  by_cases hunt_nz : ∀ b ∉ Touched,
      abnNoisyCircuitApply D (fun ℓ => ftBlockLayerNat s k hk ℓ.1)
        (fun ℓ u => E ℓ (mkWire hqD b u)) (outKet 0)
        (ABN24SuperpolynomialBarrier.blockSlice hqD y b) ≠ 0
  · exfalso
    apply hnotGood
    let Untouched := (Finset.univ : Finset (Fin (2 ^ (D - ftBlockExp s k)))) \ Touched
    have hunt_card : 2 ^ (D - ftBlockExp s k) - Touched.card ≤ Untouched.card := by
      have h1 := Finset.le_card_sdiff Touched
        (Finset.univ : Finset (Fin (2 ^ (D - ftBlockExp s k))))
      simpa [Untouched] using h1
    have hunt_props : ∀ b ∈ Untouched,
        y (ftAccWire hqD b) = 0 ∧
        2 * hammingWeight (fun a : Fin (3 ^ s) => y (ftRepWire hqD b a)) < 3 ^ s := by
      intro b hb
      have hb_not : b ∉ Touched := (Finset.mem_sdiff.1 hb).2
      have hall_I : ∀ (ℓ : Fin (D + 1)) (u : Fin (2 ^ ftBlockExp s k)),
          E ℓ (mkWire hqD b u) = SinglePauli.I := by
        intro ℓ u
        by_contra hneI
        have hmem_supp : mkWire hqD b u ∈ pauliSupport (E ℓ) := by
          simp [pauliSupport, hneI]
        have hmem_S : mkWire hqD b u ∈ S ℓ := hsupp ℓ hmem_supp
        apply hb_not
        simp only [Touched, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨ℓ, mkWire hqD b u, hmem_S, wireBlock_mkWire hqD b u⟩
      exact singleBlock_noiseless_support hk hDepth _ hall_I
        (ABN24SuperpolynomialBarrier.blockSlice hqD y b)
        (hunt_nz b hb_not)
    have hsub1 : Untouched ⊆
        Finset.univ.filter (fun b => y (ftAccWire hqD b) = 0) := by
      intro b hb
      exact Finset.mem_filter.2 ⟨Finset.mem_univ b, (hunt_props b hb).1⟩
    have hsub2 : Untouched ⊆
        Finset.univ.filter (fun b =>
          2 * hammingWeight (fun a : Fin (3 ^ s) => y (ftRepWire hqD b a)) < 3 ^ s) := by
      intro b hb
      exact Finset.mem_filter.2 ⟨Finset.mem_univ b, (hunt_props b hb).2⟩
    have hc1 := Finset.card_le_card hsub1
    have hc2 := Finset.card_le_card hsub2
    exact ⟨by omega, by omega⟩
  · push Not at hunt_nz
    rcases hunt_nz with ⟨b₀, _, hb₀_zero⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ b₀) hb₀_zero, mul_zero]

/-- Global Definition 4.2 noisy mixed-state rejection and Holevo–Helstrom effect annihilation:
whenever `ε * 2^(ftBlockExp s k) ≤ 1 / 40`, every `ρ` in `IsABN24NoisyMixed` has
`matExpVal abnOutSingleBitReject ρ > 9 / 10`, `matExpVal abnOutBlockMajReject ρ > 9 / 10`, and
`hsInner ftAcceptEffect ρ.mat = 0`. -/
theorem noisyMixed_reject_and_acceptEffect_zero {D s k : ℕ} (hk : 1 ≤ k)
    (hqD : ftBlockExp s k ≤ D) (hDepth : 2 * k + 4 + 7 * s ≤ D)
    {ε : ℝ} (hε : ε * ((2 ^ ftBlockExp s k : ℕ) : ℝ) ≤ 1 / 40)
    (ρ : DensityMatrix (ABNOut (2 ^ D)))
    (hρ : IsABN24NoisyMixed (ftVerifierLayers D s k hk hqD) (2 ^ D) ε ρ) :
    (9 / 10 : ℝ) < matExpVal (abnOutSingleBitReject (ftAccWire hqD)) ρ ∧
    (9 / 10 : ℝ) < matExpVal (abnOutBlockMajReject (ftRepWire hqD)) ρ ∧
    hsInner (ftAcceptEffect hqD) ρ.mat = 0 := by
  have hspan := advSubspace_le_goodNoisySupport hk hqD hDepth hε
  rcases hρ with ⟨m, w, ψ, hψ, hw_nn, hw_sum, hmem, hmat⟩
  have hmatExp_sum : ∀ (H : Matrix (ABNOut (2 ^ D)) (ABNOut (2 ^ D)) ℂ),
      Hᴴ = H →
      matExpVal H ρ = ∑ r : Fin m, w r * expVal H (ψ r) := by
    intro H hHH
    unfold matExpVal
    rw [hmat, Matrix.mul_sum]
    have htr : ∀ F : Finset (Fin m),
        Matrix.trace (∑ r ∈ F, H * ((w r : ℂ) • (DensityMatrix.pureVec (hψ r)).mat)) =
          ∑ r ∈ F, (w r : ℂ) * Matrix.trace (H * (DensityMatrix.pureVec (hψ r)).mat) := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | @insert r fs hr ih =>
          rw [Finset.sum_insert hr, Matrix.trace_add, ih, Matrix.mul_smul,
            Matrix.trace_smul, smul_eq_mul, Finset.sum_insert hr]
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hre_mul : ((w r : ℂ) * Matrix.trace (H * (DensityMatrix.pureVec (hψ r)).mat)).re =
        w r * (Matrix.trace (H * (DensityMatrix.pureVec (hψ r)).mat)).re := by
      simp [Complex.mul_re]
    rw [hre_mul]
    congr 1
    exact matExpVal_pureVec_eq_expVal hHH (hψ r)
  have hR_pos : (0 : ℝ) < ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ) := by positivity
  let d1 : ABNOut (2 ^ D) → ℝ := fun y =>
    (1 / ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ)) *
      ∑ b : Fin (2 ^ (D - ftBlockExp s k)),
        if y (ftAccWire hqD b) = 0 then (1 : ℝ) else 0
  let dm : ABNOut (2 ^ D) → ℝ := fun y =>
    (1 / ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ)) *
      ∑ b : Fin (2 ^ (D - ftBlockExp s k)),
        if 2 * hammingWeight (fun a : Fin (3 ^ s) => y (ftRepWire hqD b a)) < 3 ^ s
        then (1 : ℝ) else 0
  have hH1_eq : abnOutSingleBitReject (ftAccWire hqD) =
      Matrix.diagonal (fun y => ((d1 y : ℝ) : ℂ)) := by
    unfold abnOutSingleBitReject; congr 1; funext y; dsimp [d1]; push_cast
    congr 1; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  have hHm_eq : abnOutBlockMajReject (ftRepWire hqD) =
      Matrix.diagonal (fun y => ((dm y : ℝ) : ℂ)) := by
    unfold abnOutBlockMajReject; congr 1; funext y; dsimp [dm]; push_cast
    congr 1; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  have hH1_H : (abnOutSingleBitReject (ftAccWire hqD))ᴴ =
      abnOutSingleBitReject (ftAccWire hqD) := by
    rw [hH1_eq, Matrix.diagonal_conjTranspose]; congr 1; funext y; simp
  have hHm_H : (abnOutBlockMajReject (ftRepWire hqD))ᴴ =
      abnOutBlockMajReject (ftRepWire hqD) := by
    rw [hHm_eq, Matrix.diagonal_conjTranspose]; congr 1; funext y; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hmatExp_sum _ hH1_H]
    have hpure : ∀ r : Fin m, (39 / 40 : ℝ) ≤ expVal (abnOutSingleBitReject (ftAccWire hqD)) (ψ r) := by
      intro r
      rw [hH1_eq]
      refine expVal_diagonal_ge_of_support (P := IsGoodNoisyOutString hqD) ?_ (hψ r) (hspan (hmem r))
      intro y hy
      dsimp [d1]
      have hcard_eq : (∑ b : Fin (2 ^ (D - ftBlockExp s k)),
          if y (ftAccWire hqD b) = 0 then (1 : ℝ) else 0) =
          (((Finset.univ.filter fun b => y (ftAccWire hqD b) = 0).card : ℕ) : ℝ) := by
        rw [← Finset.sum_filter]; simp
      rw [hcard_eq]
      have h39 : (39 : ℝ) * ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ) ≤
          40 * (((Finset.univ.filter fun b => y (ftAccWire hqD b) = 0).card : ℕ) : ℝ) := by
        exact_mod_cast hy.1
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 40) hR_pos]
      linarith
    have hge : (39 / 40 : ℝ) ≤ ∑ r : Fin m, w r * expVal (abnOutSingleBitReject (ftAccWire hqD)) (ψ r) := by
      calc
        (39 / 40 : ℝ) = (∑ r : Fin m, w r) * (39 / 40 : ℝ) := by rw [hw_sum, one_mul]
        _ = ∑ r : Fin m, w r * (39 / 40 : ℝ) := Finset.sum_mul _ _ _
        _ ≤ ∑ r : Fin m, w r * expVal (abnOutSingleBitReject (ftAccWire hqD)) (ψ r) :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hpure r) (hw_nn r)
    linarith
  · rw [hmatExp_sum _ hHm_H]
    have hpure : ∀ r : Fin m, (39 / 40 : ℝ) ≤ expVal (abnOutBlockMajReject (ftRepWire hqD)) (ψ r) := by
      intro r
      rw [hHm_eq]
      refine expVal_diagonal_ge_of_support (P := IsGoodNoisyOutString hqD) ?_ (hψ r) (hspan (hmem r))
      intro y hy
      dsimp [dm]
      have hcard_eq : (∑ b : Fin (2 ^ (D - ftBlockExp s k)),
          if 2 * hammingWeight (fun a : Fin (3 ^ s) => y (ftRepWire hqD b a)) < 3 ^ s
          then (1 : ℝ) else 0) =
          (((Finset.univ.filter fun b =>
            2 * hammingWeight (fun a : Fin (3 ^ s) => y (ftRepWire hqD b a)) < 3 ^ s).card : ℕ) : ℝ) := by
        rw [← Finset.sum_filter]; simp
      rw [hcard_eq]
      have h39 : (39 : ℝ) * ((2 ^ (D - ftBlockExp s k) : ℕ) : ℝ) ≤
          40 * (((Finset.univ.filter fun b =>
            2 * hammingWeight (fun a : Fin (3 ^ s) => y (ftRepWire hqD b a)) < 3 ^ s).card : ℕ) : ℝ) := by
        exact_mod_cast hy.2
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 40) hR_pos]
      linarith
    have hge : (39 / 40 : ℝ) ≤ ∑ r : Fin m, w r * expVal (abnOutBlockMajReject (ftRepWire hqD)) (ψ r) := by
      calc
        (39 / 40 : ℝ) = (∑ r : Fin m, w r) * (39 / 40 : ℝ) := by rw [hw_sum, one_mul]
        _ = ∑ r : Fin m, w r * (39 / 40 : ℝ) := Finset.sum_mul _ _ _
        _ ≤ ∑ r : Fin m, w r * expVal (abnOutBlockMajReject (ftRepWire hqD)) (ψ r) :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hpure r) (hw_nn r)
    linarith
  · rw [hmat]
    have hlin : ∀ F : Finset (Fin m),
        hsInner (ftAcceptEffect hqD)
          (∑ r ∈ F, (w r : ℂ) • (DensityMatrix.pureVec (hψ r)).mat) =
        ∑ r ∈ F, (w r : ℂ) *
          hsInner (ftAcceptEffect hqD) (DensityMatrix.pureVec (hψ r)).mat := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp [hsInner]
      | @insert r fs hr ih =>
          rw [Finset.sum_insert hr, Finset.sum_insert hr, ← ih]
          unfold hsInner
          rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [hlin]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hsInner_pureVec_of_conjTranspose_eq (conjTranspose_ftAcceptEffect hqD) (hψ r)]
    have hmv0 : ftAcceptEffect hqD *ᵥ ψ r = 0 := by
      funext y
      unfold ftAcceptEffect
      rw [Matrix.mulVec_diagonal]
      by_cases hy : IsGoodNoisyOutString hqD y
      · have hnlt : ¬ (40 * (Finset.univ.filter fun b => y (ftAccWire hqD b) = 0).card <
            39 * 2 ^ (D - ftBlockExp s k)) := Nat.not_lt.2 hy.1
        simp [hnlt]
      · have h0 : ψ r y = 0 := hspan (hmem r) y hy
        simp [h0]
    rw [hmv0, dotProduct_zero, mul_zero]

end

end TruthMines.Results.FaultTolerantVerifierBarrier
