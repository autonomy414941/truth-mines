module

public import TruthMines.Results.FaultTolerantVerifierBarrier.UnitaryMajorityDecoder

/-!
# Pure `2`-Qubit Unitary CSS Fault-Tolerant Block Verifier Circuit

Constructs the `2`-sector intra-block wire geometry on `M = 2 ^ (2 * s + k + 1)` wires (`R`
parallel blocks tiling `n = 2 ^ D` wires), involutory gate-list reversal for coherent `2^k`-wire
GHZ uncomputation, and the `6`-stage depth-`D` pure `2`-qubit unitary CSS fault-tolerantly
compiled verifier circuit `ftVerifierLayers`:
1. Layers `0 ≤ t ≤ k`: parallel `2^k`-wire GHZ preparation across the `3^s` active Shor rows of
   each block, preparing `|+_L⟩^{⊗ R} ⊗ |0⟩_{anc}` at intermediate memory slice `ℓMem = k + 1`;
2. Layer `t = k + 1` (`ℓMem`): idle memory slice consisting strictly of identity gates (`g.U = 1`);
3. Layers `k + 2 ≤ t ≤ 2 * k + 2`: exact `2`-qubit unitary GHZ uncomputation mapping each active
   Shor row's `|GHZ_±(z)⟩` coherently to `|z, 0, ..., 0⟩` onto `localLeaderWire`;
4. Layer `t = 2 * k + 3`: parallel `CNOT` archive copy `localLeaderWire a → localRepWire a` across
   all `r = 3^s` odd-width repetition archive wires;
5. Layers `2 * k + 4 ≤ t < 2 * k + 4 + 7 * s`: zero-ancilla `7s`-layer `MAJ_3^{⊗ s}` tree
   decoding `localLeaderWire` in place onto `localAccWire = localLeaderWire 0` without touching
   `localRepWire`; and
6. Layers `2 * k + 4 + 7 * s ≤ t < D`: trailing identity padding (`g.U = 1`, including `D - 1`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.FaultTolerantVerifierBarrier

noncomputable section

open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-! ## 1. Two-Sector Intra-Block and Global Wire Geometry -/

/-- Intra-block exponent `q(s, k) = 2 * s + k + 1` (`M = 2 ^ q = (2 * 4^s) * 2^k` wires). -/
def ftBlockExp (s k : ℕ) : ℕ :=
  2 * s + k + 1

theorem hk_le_ftBlockExp (s k : ℕ) : k ≤ ftBlockExp s k := by
  unfold ftBlockExp; omega

theorem ftBlockExp_sub_k (s k : ℕ) : ftBlockExp s k - k = 2 * s + 1 := by
  unfold ftBlockExp; omega

theorem two_pow_two_mul_add_one (s : ℕ) : 2 ^ (2 * s + 1) = 2 * 4 ^ s := by
  induction s with
  | zero => decide
  | succ s ih =>
      have h1 : 2 * (s + 1) + 1 = (2 * s + 1) + 2 := by omega
      rw [h1, Nat.pow_add, ih, Nat.pow_succ]
      ring

theorem three_pow_le_four_pow (s : ℕ) : 3 ^ s ≤ 4 ^ s :=
  Nat.pow_le_pow_left (by decide) s

theorem subRow_bound_active (s k : ℕ) (a : Fin (3 ^ s)) :
    a.1 < 2 ^ (ftBlockExp s k - k) := by
  rw [ftBlockExp_sub_k, two_pow_two_mul_add_one]
  have hle := three_pow_le_four_pow s
  have ha := a.2
  omega

theorem subRow_bound_rep (s k : ℕ) (a : Fin (3 ^ s)) :
    4 ^ s + a.1 < 2 ^ (ftBlockExp s k - k) := by
  rw [ftBlockExp_sub_k, two_pow_two_mul_add_one]
  have hle := three_pow_le_four_pow s
  have ha := a.2
  omega

/-- Sub-row index `0 ≤ a < 3^s` in sector `0` of a single `2^(ftBlockExp s k)`-wire block. -/
def activeSubRow (s k : ℕ) (a : Fin (3 ^ s)) : Fin (2 ^ (ftBlockExp s k - k)) :=
  ⟨a.1, subRow_bound_active s k a⟩

/-- Sub-row index `4^s + a` (`0 ≤ a < 3^s`) in sector `1` for the `r = 3^s` repetition archive. -/
def repSubRow (s k : ℕ) (a : Fin (3 ^ s)) : Fin (2 ^ (ftBlockExp s k - k)) :=
  ⟨4 ^ s + a.1, subRow_bound_rep s k a⟩

theorem injective_activeSubRow (s k : ℕ) : Function.Injective (activeSubRow s k) := by
  intro a₁ a₂ h
  have hv : (activeSubRow s k a₁).1 = (activeSubRow s k a₂).1 := congrArg Fin.val h
  exact Fin.ext hv

theorem injective_repSubRow (s k : ℕ) : Function.Injective (repSubRow s k) := by
  intro a₁ a₂ h
  have hv : 4 ^ s + a₁.1 = 4 ^ s + a₂.1 := congrArg Fin.val h
  exact Fin.ext (by omega)

theorem activeSubRow_ne_repSubRow (s k : ℕ) (a₁ a₂ : Fin (3 ^ s)) :
    activeSubRow s k a₁ ≠ repSubRow s k a₂ := by
  intro h
  have hv : a₁.1 = 4 ^ s + a₂.1 := congrArg Fin.val h
  have hle := three_pow_le_four_pow s
  have ha1 := a₁.2
  omega

/-- Intra-block wire embedding of the `m = 3^s * 2^k` Shor CSS code qubits into sector `0`. -/
def localDataWire (s k : ℕ) (i : Fin (3 ^ s * 2 ^ k)) : Fin (2 ^ ftBlockExp s k) :=
  mkWire (hk_le_ftBlockExp s k)
    (activeSubRow s k (finProdFinEquiv.symm i).1)
    (finProdFinEquiv.symm i).2

/-- Intra-block row-leader wire `(activeSubRow a, col 0)` for Shor row `a : Fin (3^s)`. -/
def localLeaderWire (s k : ℕ) (a : Fin (3 ^ s)) : Fin (2 ^ ftBlockExp s k) :=
  mkWire (hk_le_ftBlockExp s k) (activeSubRow s k a) (shorColZero k)

/-- Intra-block repetition archive wire `(repSubRow a, col 0)` (`a : Fin (3^s)`). -/
def localRepWire (s k : ℕ) (a : Fin (3 ^ s)) : Fin (2 ^ ftBlockExp s k) :=
  mkWire (hk_le_ftBlockExp s k) (repSubRow s k a) (shorColZero k)

/-- Intra-block `1`-local classical decision wire `localLeaderWire (shorRowZero s)`. -/
def localAccWire (s k : ℕ) : Fin (2 ^ ftBlockExp s k) :=
  localLeaderWire s k (shorRowZero s)

theorem localLeaderWire_eq_localDataWire (s k : ℕ) (a : Fin (3 ^ s)) :
    localLeaderWire s k a = localDataWire s k (finProdFinEquiv (a, shorColZero k)) := by
  unfold localLeaderWire localDataWire
  rw [Equiv.symm_apply_apply]

theorem injective_localDataWire (s k : ℕ) : Function.Injective (localDataWire s k) := by
  intro i₁ i₂ h
  unfold localDataWire at h
  have hsr := injective_activeSubRow s k (by
    have := congrArg (wireBlock (hk_le_ftBlockExp s k)) h
    simpa using this)
  have hcol : (finProdFinEquiv.symm i₁).2 = (finProdFinEquiv.symm i₂).2 := by
    have := congrArg (wireLocal k) h
    simpa using this
  exact finProdFinEquiv.symm.injective (Prod.ext hsr hcol)

theorem injective_localLeaderWire (s k : ℕ) : Function.Injective (localLeaderWire s k) := by
  intro a₁ a₂ h
  unfold localLeaderWire at h
  exact injective_activeSubRow s k (by
    have := congrArg (wireBlock (hk_le_ftBlockExp s k)) h
    simpa using this)

theorem injective_localRepWire (s k : ℕ) : Function.Injective (localRepWire s k) := by
  intro a₁ a₂ h
  unfold localRepWire at h
  exact injective_repSubRow s k (by
    have := congrArg (wireBlock (hk_le_ftBlockExp s k)) h
    simpa using this)

theorem localLeaderWire_ne_localRepWire (s k : ℕ) (a₁ a₂ : Fin (3 ^ s)) :
    localLeaderWire s k a₁ ≠ localRepWire s k a₂ := by
  intro h
  have hsr : activeSubRow s k a₁ = repSubRow s k a₂ := by
    have := congrArg (wireBlock (hk_le_ftBlockExp s k)) h
    simpa [localLeaderWire, localRepWire] using this
  exact activeSubRow_ne_repSubRow s k a₁ a₂ hsr

theorem localDataWire_ne_localRepWire (s k : ℕ) (i : Fin (3 ^ s * 2 ^ k)) (a : Fin (3 ^ s)) :
    localDataWire s k i ≠ localRepWire s k a := by
  intro h
  have hsr : activeSubRow s k (finProdFinEquiv.symm i).1 = repSubRow s k a := by
    have := congrArg (wireBlock (hk_le_ftBlockExp s k)) h
    simpa [localDataWire, localRepWire] using this
  exact activeSubRow_ne_repSubRow s k _ a hsr

/-- Global block wire partition `Fin R → Fin M → Fin (2^D)` (`R = 2^(D - q)`, `M = 2^q`). -/
def ftBlockWire {D s k : ℕ} (hqD : ftBlockExp s k ≤ D) :
    Fin (2 ^ (D - ftBlockExp s k)) → Fin (2 ^ ftBlockExp s k) → Fin (2 ^ D) :=
  mkWire hqD

/-- Global Shor CSS data wire embedding `Fin R → Fin (3^s * 2^k) → Fin (2^D)`. -/
def ftDataWire {D s k : ℕ} (hqD : ftBlockExp s k ≤ D)
    (b : Fin (2 ^ (D - ftBlockExp s k))) (i : Fin (3 ^ s * 2 ^ k)) : Fin (2 ^ D) :=
  mkWire hqD b (localDataWire s k i)

/-- Global odd-length repetition archive wire embedding `Fin R → Fin (3^s) → Fin (2^D)`. -/
def ftRepWire {D s k : ℕ} (hqD : ftBlockExp s k ≤ D)
    (b : Fin (2 ^ (D - ftBlockExp s k))) (a : Fin (3 ^ s)) : Fin (2 ^ D) :=
  mkWire hqD b (localRepWire s k a)

/-- Global `1`-local decision wire embedding `Fin R → Fin (2^D)`. -/
def ftAccWire {D s k : ℕ} (hqD : ftBlockExp s k ≤ D)
    (b : Fin (2 ^ (D - ftBlockExp s k))) : Fin (2 ^ D) :=
  mkWire hqD b (localAccWire s k)

theorem bijective_uncurry_ftBlockWire {D s k : ℕ} (hqD : ftBlockExp s k ≤ D) :
    Function.Bijective (Function.uncurry (ftBlockWire hqD)) :=
  (wireBlockEquiv hqD).bijective

theorem injective_uncurry_ftDataWire {D s k : ℕ} (hqD : ftBlockExp s k ≤ D) :
    Function.Injective (Function.uncurry (ftDataWire hqD)) := by
  rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
  dsimp [Function.uncurry, ftDataWire] at h
  have hb : b₁ = b₂ := by
    have := congrArg (wireBlock hqD) h; simpa using this
  have hi : i₁ = i₂ := injective_localDataWire s k (by
    have := congrArg (wireLocal (ftBlockExp s k)) h; simpa using this)
  exact Prod.ext hb hi

theorem injective_uncurry_ftRepWire {D s k : ℕ} (hqD : ftBlockExp s k ≤ D) :
    Function.Injective (Function.uncurry (ftRepWire hqD)) := by
  rintro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ h
  dsimp [Function.uncurry, ftRepWire] at h
  have hb : b₁ = b₂ := by
    have := congrArg (wireBlock hqD) h; simpa using this
  have ha : a₁ = a₂ := injective_localRepWire s k (by
    have := congrArg (wireLocal (ftBlockExp s k)) h; simpa using this)
  exact Prod.ext hb ha

theorem injective_ftAccWire {D s k : ℕ} (hqD : ftBlockExp s k ≤ D) :
    Function.Injective (ftAccWire hqD) := by
  intro b₁ b₂ h
  unfold ftAccWire at h
  have := congrArg (wireBlock hqD) h
  simpa using this

theorem odd_three_pow (s : ℕ) : Odd (3 ^ s) := by
  rw [Nat.odd_iff]
  exact three_pow_mod_two s

/-! ## 2. Involutory Gate-List Reversal and Coherent `2^k`-Wire GHZ Preparation / Uncomputation -/

/-- A `2`-qubit gate is Hermitian-unitary if `g.U ∈ unitaryGroup` and `star g.U = g.U`. -/
def IsHermitianUnitaryGate {m : ℕ} (g : ABNTwoQubitGate m) : Prop :=
  g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧ star g.U = g.U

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

theorem star_abnGateUnitary_of_star_U {m : ℕ} {g : ABNTwoQubitGate m}
    (hstar : star g.U = g.U) :
    star (abnGateUnitary g) = abnGateUnitary g := by
  rw [← Matrix.ext_iff]
  intro x y
  change star (abnGateUnitary g y x) = abnGateUnitary g x y
  unfold abnGateUnitary
  rw [Matrix.of_apply, Matrix.of_apply]
  by_cases hc : ∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → x w = y w
  · have hc' : ∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → y w = x w :=
      fun w h1 h2 => (hc w h1 h2).symm
    rw [ite_true_of hc', ite_true_of hc]
    exact congrFun (congrFun hstar (x g.j₁, x g.j₂)) (y g.j₁, y g.j₂)
  · have hc' : ¬ (∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → y w = x w) :=
      fun h => hc (fun w h1 h2 => (h w h1 h2).symm)
    rw [ite_false_of hc', ite_false_of hc, star_zero]

theorem abnGateUnitary_mul_self {m : ℕ} {g : ABNTwoQubitGate m}
    (hg : IsHermitianUnitaryGate g) :
    abnGateUnitary g * abnGateUnitary g = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (abnGateUnitary_mem_unitaryGroup g hg.1)
  rwa [star_abnGateUnitary_of_star_U hg.2] at hu

theorem abnLayerUnitary_reverse_mul_self {m : ℕ} :
    ∀ (L : List (ABNTwoQubitGate m)),
      (∀ g ∈ L, IsHermitianUnitaryGate g) →
      abnLayerUnitary L.reverse * abnLayerUnitary L = 1
  | [], _ => by simp [abnLayerUnitary]
  | g :: rest, hL => by
      unfold abnLayerUnitary at *
      rw [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.prod_cons]
      have hg := abnGateUnitary_mul_self (hL g List.mem_cons_self)
      have ih := abnLayerUnitary_reverse_mul_self rest
        (fun h hh => hL h (List.mem_cons_of_mem g hh))
      unfold abnLayerUnitary at ih
      calc
        ((rest.reverse.map abnGateUnitary).prod * abnGateUnitary g) *
            (abnGateUnitary g * (rest.map abnGateUnitary).prod)
          = (rest.reverse.map abnGateUnitary).prod *
              (abnGateUnitary g * abnGateUnitary g) *
              (rest.map abnGateUnitary).prod := by
              simp only [Matrix.mul_assoc]
        _ = (rest.reverse.map abnGateUnitary).prod * (rest.map abnGateUnitary).prod := by
              rw [hg, mul_one]
        _ = 1 := ih

theorem isWirePartitionLayer_reverse {m : ℕ} {L : List (ABNTwoQubitGate m)}
    (hL : IsWirePartitionLayer L) :
    IsWirePartitionLayer L.reverse := by
  refine ⟨fun g hg => hL.1 g (List.mem_reverse.1 hg), fun w => ?_⟩
  rw [List.filter_reverse, List.length_reverse]
  exact hL.2 w

theorem isHermitianUnitaryGate_topStrideGates (k : ℕ) (hk : 1 ≤ k)
    {U0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U0 ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hS : star U0 = U0) :
    ∀ g ∈ topStrideGates k hk U0, IsHermitianUnitaryGate g := by
  intro g hg
  unfold topStrideGates at hg
  rw [List.mem_map] at hg
  rcases hg with ⟨j, _, rfl⟩
  dsimp only
  split_ifs
  · exact ⟨hU, hS⟩
  · exact ⟨gateId2_mem_unitaryGroup, star_one _⟩

theorem isHermitianUnitaryGate_blockCnotLevelGates :
    ∀ (k : ℕ) (hk : 1 ≤ k) (s : ℕ) (g : ABNTwoQubitGate (2 ^ k)),
      g ∈ blockCnotLevelGates k hk s → IsHermitianUnitaryGate g
  | k, hk, 0, g, hg =>
      isHermitianUnitaryGate_topStrideGates k hk gateCNOT_mem_unitaryGroup star_gateCNOT g hg
  | 1, hk, _ + 1, g, hg =>
      isHermitianUnitaryGate_topStrideGates 1 hk gateId2_mem_unitaryGroup (star_one _) g hg
  | k' + 2, _, s + 1, g, hg => by
      unfold blockCnotLevelGates at hg
      rw [List.mem_append, List.mem_map, List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩ | ⟨g₀, hg₀, rfl⟩
      · exact isHermitianUnitaryGate_blockCnotLevelGates (k' + 1) (Nat.succ_pos k') s g₀ hg₀
      · exact isHermitianUnitaryGate_blockCnotLevelGates (k' + 1) (Nat.succ_pos k') s g₀ hg₀

theorem isHermitianUnitaryGate_blockLayerGates (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    ∀ g ∈ blockLayerGates k hk t, IsHermitianUnitaryGate g := by
  cases t with
  | zero =>
      exact isHermitianUnitaryGate_topStrideGates k hk
        gateHadLeft_mem_unitaryGroup star_gateHadLeft
  | succ s =>
      dsimp only [blockLayerGates]
      split_ifs
      · exact isHermitianUnitaryGate_blockCnotLevelGates k hk s
      · exact isHermitianUnitaryGate_topStrideGates k hk gateId2_mem_unitaryGroup (star_one _)

/-- Single-row computational basis input `|z, 0, ..., 0⟩` on `2^k` wires (`z : Fin 2`). -/
def rowRootBits (k : ℕ) (z : Fin 2) : TreeBits k :=
  if z = 1 then singleBit k (shorColZero k) else 0

/-- Forward `t`-step single-row GHZ preparation unitary `U_{t-1} * ... * U_0` on `2^k` wires. -/
def rowPrepMat (k : ℕ) (hk : 1 ≤ k) : ℕ → Matrix (ABNOut (2 ^ k)) (ABNOut (2 ^ k)) ℂ
  | 0 => 1
  | t + 1 => abnLayerUnitary (blockLayerGates k hk t) * rowPrepMat k hk t

/-- Reverse `t`-step single-row GHZ uncomputation unitary `U_0^rev * ... * U_{t-1}^rev`. -/
def rowUncompMat (k : ℕ) (hk : 1 ≤ k) : ℕ → Matrix (ABNOut (2 ^ k)) (ABNOut (2 ^ k)) ℂ
  | 0 => 1
  | t + 1 => rowUncompMat k hk t * abnLayerUnitary (blockLayerGates k hk t).reverse

theorem rowUncompMat_mul_rowPrepMat (k : ℕ) (hk : 1 ≤ k) :
    ∀ t : ℕ, rowUncompMat k hk t * rowPrepMat k hk t = 1
  | 0 => by simp [rowUncompMat, rowPrepMat]
  | t + 1 => by
      unfold rowUncompMat rowPrepMat
      have hrev := abnLayerUnitary_reverse_mul_self (blockLayerGates k hk t)
        (isHermitianUnitaryGate_blockLayerGates k hk t)
      calc
        (rowUncompMat k hk t * abnLayerUnitary (blockLayerGates k hk t).reverse) *
            (abnLayerUnitary (blockLayerGates k hk t) * rowPrepMat k hk t)
          = rowUncompMat k hk t *
              (abnLayerUnitary (blockLayerGates k hk t).reverse *
                abnLayerUnitary (blockLayerGates k hk t)) *
              rowPrepMat k hk t := by
              simp only [Matrix.mul_assoc]
        _ = rowUncompMat k hk t * rowPrepMat k hk t := by
              rw [hrev, mul_one]
        _ = 1 := rowUncompMat_mul_rowPrepMat k hk t

theorem rowPrepMat_mulVec_rowRootBits (k : ℕ) (hk : 1 ≤ k) (z : Fin 2) :
    rowPrepMat k hk (k + 1) *ᵥ outKet (rowRootBits k z) = ghzPhaseVec k z := by
  have hfanout : ∀ (m : ℕ), m ≤ k →
      ∃ v : TreeBits k,
        (∀ r : ℕ, r < m → True) ∧
        rowPrepMat k hk (m + 1) *ᵥ outKet (rowRootBits k z) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (outKet 0 + (if z = 1 then (-1 : ℂ) else 1) • outKet v) ∧
        cnotTreeSuffixX k m v = onesBits k := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨singleBit k ⟨0, by positivity⟩, fun _ _ => trivial, ?_, cnotTreeSuffixX_root k⟩
        change (abnLayerUnitary (blockLayerGates k hk 0) * 1) *ᵥ outKet (rowRootBits k z) = _
        rw [mul_one]
        change blockLayerUnitary k hk 0 *ᵥ outKet (rowRootBits k z) = _
        unfold blockLayerUnitary blockLayerGates
        rw [prod_map_abnGateUnitary_topStrideGates,
          abnGateUnitary_topRootGate_gateHadLeft_mulVec_outKet]
        rcases fin2_eq_zero_or_one z with rfl | rfl
        · have hz0 : rowRootBits k 0 = 0 := rfl
          rw [hz0]
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          simp [h01, smul_add]
        · have hz1 : rowRootBits k 1 = singleBit k ⟨0, by positivity⟩ := rfl
          rw [hz1]
          have h1 : singleBit k ⟨0, by positivity⟩ ⟨0, by positivity⟩ = 1 := by
            simp [singleBit]
          have hadd : singleBit k ⟨0, by positivity⟩ + singleBit k ⟨0, by positivity⟩ = 0 := by
            funext u
            change singleBit k _ u + singleBit k _ u = 0
            rcases fin2_eq_zero_or_one (singleBit k ⟨0, by positivity⟩ u) with hb | hb <;>
              rw [hb] <;> decide
          rw [h1, hadd]
          simp only [↓reduceIte, mul_neg, mul_one]
          funext y
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
    | succ m ih =>
        intro hmk
        obtain ⟨v_prev, _, hv_eq, hv_suf⟩ := ih (Nat.le_of_succ_le hmk)
        obtain ⟨u_next, hu_ket, _⟩ := blockLayerUnitary_succ_mulVec_outKet k hk m 0
        obtain ⟨v_next, hv_ket, hv_suf'⟩ := blockLayerUnitary_succ_mulVec_outKet k hk m v_prev
        have hu_zero : u_next = 0 := by
          unfold blockLayerUnitary blockLayerGates at hu_ket
          dsimp only at hu_ket
          have hlt : m < k := Nat.lt_of_succ_le hmk
          simp only [hlt, ↓reduceIte] at hu_ket
          rw [prod_blockCnotLevelGates_mulVec_outKet, cnotTreeLayerX_zero] at hu_ket
          have hval := congrFun hu_ket 0
          unfold outKet at hval
          by_contra hne
          simp [Ne.symm hne] at hval
        refine ⟨v_next, fun _ _ => trivial, ?_, hv_suf'.trans hv_suf⟩
        rw [rowPrepMat.eq_2, ← Matrix.mulVec_mulVec]
        have hlu : abnLayerUnitary (blockLayerGates k hk (m + 1)) =
            blockLayerUnitary k hk (m + 1) := rfl
        rw [hlu, hv_eq, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
          hu_ket, hv_ket, hu_zero]
  obtain ⟨v, _, hv_eq, hv_suf⟩ := hfanout k (le_refl k)
  rw [cnotTreeSuffixX_of_not_lt (by omega)] at hv_suf
  rw [hv_suf] at hv_eq
  rw [hv_eq]
  rcases fin2_eq_zero_or_one z with rfl | rfl
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [ghzPhaseVec, ghzPlusVec, h01]
  · unfold ghzPhaseVec ghzMinusVec
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    funext y
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring

theorem rowUncompMat_mulVec_ghzPhaseVec (k : ℕ) (hk : 1 ≤ k) (z : Fin 2) :
    rowUncompMat k hk (k + 1) *ᵥ ghzPhaseVec k z = outKet (rowRootBits k z) := by
  rw [← rowPrepMat_mulVec_rowRootBits k hk z, Matrix.mulVec_mulVec,
    rowUncompMat_mul_rowPrepMat k hk (k + 1), Matrix.one_mulVec]

/-! ## 3. General Sub-Block Tiling Combinator and `6`-Stage Verifier Schedule -/

/-- Tile an arbitrary family `F : Fin (2^(q - p)) → List (ABNTwoQubitGate (2^p))` across sub-blocks
of `Fin (2^q)` (`p ≤ q`). -/
def tileBlocks {p q : ℕ} (hpq : p ≤ q)
    (F : Fin (2 ^ (q - p)) → List (ABNTwoQubitGate (2 ^ p))) :
    List (ABNTwoQubitGate (2 ^ q)) :=
  (List.finRange (2 ^ (q - p))).flatMap fun r =>
    (F r).map (liftBlockGate hpq r)

theorem mem_tileBlocks_iff {p q : ℕ} (hpq : p ≤ q)
    {F : Fin (2 ^ (q - p)) → List (ABNTwoQubitGate (2 ^ p))}
    {g : ABNTwoQubitGate (2 ^ q)} :
    g ∈ tileBlocks hpq F ↔
      ∃ (r : Fin (2 ^ (q - p))) (g₀ : ABNTwoQubitGate (2 ^ p)),
        g₀ ∈ F r ∧ g = liftBlockGate hpq r g₀ := by
  unfold tileBlocks
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨r, g₀, hg₀, rfl⟩; exact ⟨r, g₀, hg₀, rfl⟩
  · rintro ⟨r, g₀, hg₀, rfl⟩; exact ⟨r, g₀, hg₀, rfl⟩

theorem tileBlocks_U_eq_one {p q : ℕ} (hpq : p ≤ q)
    {F : Fin (2 ^ (q - p)) → List (ABNTwoQubitGate (2 ^ p))}
    (h1 : ∀ (r : Fin (2 ^ (q - p))) (g₀ : ABNTwoQubitGate (2 ^ p)), g₀ ∈ F r → g₀.U = 1) :
    ∀ g ∈ tileBlocks hpq F, g.U = 1 := by
  intro g hg
  rcases (mem_tileBlocks_iff hpq).1 hg with ⟨r, g₀, hg₀, rfl⟩
  exact h1 r g₀ hg₀

theorem isWirePartitionLayer_tileBlocks {p q : ℕ} (hpq : p ≤ q)
    {F : Fin (2 ^ (q - p)) → List (ABNTwoQubitGate (2 ^ p))}
    (hF : ∀ r : Fin (2 ^ (q - p)), IsWirePartitionLayer (F r)) :
    IsWirePartitionLayer (tileBlocks hpq F) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases (mem_tileBlocks_iff hpq).1 hg with ⟨r, g₀, hg₀, rfl⟩
    exact (hF r).1 g₀ hg₀
  · intro w
    unfold tileBlocks
    rw [List.filter_flatMap, List.length_flatMap]
    let r₀ := wireBlock hpq w
    let u₀ := wireLocal p w
    have hsum_eq : ∀ L : List (Fin (2 ^ (q - p))),
        (L.map fun r =>
          (((F r).map (liftBlockGate hpq r)).filter fun g =>
            decide (w = g.j₁ ∨ w = g.j₂)).length).sum =
        (L.filter fun r => decide (r = r₀)).length := by
      intro L
      induction L with
      | nil => rfl
      | cons r rs ih =>
          rw [List.map_cons, List.sum_cons]
          by_cases hr : r = r₀
          · subst hr
            have hhead : (((F r₀).map (liftBlockGate hpq r₀)).filter
                fun g => decide (w = g.j₁ ∨ w = g.j₂)).length = 1 := by
              rw [List.filter_map, List.length_map]
              have hcongr : List.filter
                  ((fun g : ABNTwoQubitGate (2 ^ q) => decide (w = g.j₁ ∨ w = g.j₂)) ∘
                    liftBlockGate hpq r₀)
                  (F r₀) =
                  List.filter (fun g₀ : ABNTwoQubitGate (2 ^ p) =>
                    decide (u₀ = g₀.j₁ ∨ u₀ = g₀.j₂)) (F r₀) := by
                refine List.filter_congr fun g₀ _ => ?_
                change decide (w = (liftBlockGate hpq r₀ g₀).j₁ ∨
                    w = (liftBlockGate hpq r₀ g₀).j₂) =
                  decide (u₀ = g₀.j₁ ∨ u₀ = g₀.j₂)
                rw [decide_eq_decide]
                dsimp [liftBlockGate]
                constructor
                · rintro (h1 | h2)
                  · left; have := congrArg (wireLocal p) h1; simpa [u₀] using this
                  · right; have := congrArg (wireLocal p) h2; simpa [u₀] using this
                · rintro (h1 | h2)
                  · left; rw [← mkWire_block_local hpq w, ← h1]
                  · right; rw [← mkWire_block_local hpq w, ← h2]
              rw [hcongr]
              exact (hF r₀).2 u₀
            rw [hhead, ih, List.filter_cons_of_pos (by simp), List.length_cons]
            omega
          · have hhead : (((F r).map (liftBlockGate hpq r)).filter
                fun g => decide (w = g.j₁ ∨ w = g.j₂)).length = 0 := by
              rw [List.filter_map, List.length_map]
              have hempty : ((F r).filter
                  ((fun g : ABNTwoQubitGate (2 ^ q) => decide (w = g.j₁ ∨ w = g.j₂)) ∘
                    liftBlockGate hpq r)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro g₀ _ hg₀
                change decide (w = (liftBlockGate hpq r g₀).j₁ ∨
                    w = (liftBlockGate hpq r g₀).j₂) = true at hg₀
                rw [decide_eq_true_eq] at hg₀
                dsimp [liftBlockGate] at hg₀
                rcases hg₀ with h1 | h2
                · have := congrArg (wireBlock hpq) h1; simp at this; exact hr this.symm
                · have := congrArg (wireBlock hpq) h2; simp at this; exact hr this.symm
              rw [hempty]; rfl
            rw [hhead, zero_add, ih, List.filter_cons_of_neg (by simp [hr])]
    rw [hsum_eq]
    exact length_filter_finRange_eq r₀

theorem length_of_isWirePartitionLayer {m : ℕ} {L : List (ABNTwoQubitGate m)}
    (hL : IsWirePartitionLayer L) :
    2 * L.length = m := by
  have hsum : (∑ w : Fin m, (L.filter fun g => w = g.j₁ ∨ w = g.j₂).length) = m := by
    simp_rw [hL.2]
    simp
  have hdouble : ∀ G : List (ABNTwoQubitGate m),
      (∑ w : Fin m, (G.filter fun g => w = g.j₁ ∨ w = g.j₂).length) = 2 * G.length := by
    intro G
    induction G with
    | nil => simp
    | cons g gs ih =>
        have hpt : ∀ w : Fin m,
            ((g :: gs).filter fun h => w = h.j₁ ∨ w = h.j₂).length =
              (if w = g.j₁ ∨ w = g.j₂ then 1 else 0) +
                (gs.filter fun h => w = h.j₁ ∨ w = h.j₂).length := by
          intro w
          rw [List.filter_cons]
          by_cases hw : w = g.j₁ ∨ w = g.j₂
          · rw [decide_eq_true hw]
            simp only [↓reduceIte, List.length_cons, hw]
            omega
          · rw [decide_eq_false hw]
            simp [hw]
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, ih]
        have hpair : (∑ w : Fin m, if w = g.j₁ ∨ w = g.j₂ then 1 else 0) = 2 := by
          rw [← Finset.sum_filter]
          have hf : (Finset.univ.filter fun w : Fin m => w = g.j₁ ∨ w = g.j₂) =
              {g.j₁, g.j₂} := by
            ext w; simp
          rw [hf, Finset.sum_pair g.hne]
        rw [hpair, List.length_cons]
        omega
  exact (hdouble L).symm.trans hsum

theorem abnLayerUnitary_tileBlocks_mulVec_prod {p q : ℕ} (hpq : p ≤ q)
    (F : Fin (2 ^ (q - p)) → List (ABNTwoQubitGate (2 ^ p)))
    (φ : Fin (2 ^ (q - p)) → (TreeBits p → ℂ)) :
    abnLayerUnitary (tileBlocks hpq F) *ᵥ (fun y => ∏ r, φ r (blockSlice hpq y r)) =
      fun x => ∏ r : Fin (2 ^ (q - p)),
        (abnLayerUnitary (F r) *ᵥ φ r) (blockSlice hpq x r) := by
  unfold tileBlocks abnLayerUnitary
  have hrec : ∀ (R_list : List (Fin (2 ^ (q - p)))), R_list.Nodup →
      (((R_list.flatMap fun r => (F r).map (liftBlockGate hpq r)).map
          abnGateUnitary).prod) *ᵥ (fun y => ∏ r, φ r (blockSlice hpq y r)) =
        fun x => ∏ r : Fin (2 ^ (q - p)),
          (if r ∈ R_list then ((F r).map abnGateUnitary).prod *ᵥ φ r else φ r)
            (blockSlice hpq x r) := by
    intro R_list
    induction R_list with
    | nil =>
        intro _
        simp only [List.flatMap_nil, List.map_nil, List.prod_nil, Matrix.one_mulVec,
          List.not_mem_nil, ↓reduceIte]
    | cons r₀ rs ih =>
        intro hnd
        obtain ⟨hnot_mem, hnd_rs⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.map_append, List.prod_append, ← Matrix.mulVec_mulVec,
          ih hnd_rs, prod_liftBlockGate_mulVec_prod]
        funext x
        refine Finset.prod_congr rfl fun r _ => ?_
        by_cases hr : r = r₀
        · subst hr
          simp [Function.update_self, hnot_mem]
        · rw [Function.update_of_ne hr]
          by_cases hm : r ∈ rs
          · have hm' : r ∈ r₀ :: rs := List.mem_cons_of_mem r₀ hm
            simp [hm, hm']
          · have hnm : r ∉ r₀ :: rs := by simp [hr, hm]
            simp [hm, hnm]
  rw [hrec (List.finRange (2 ^ (q - p))) (List.nodup_finRange _)]
  funext x
  refine Finset.prod_congr rfl fun r _ => ?_
  have hm : r ∈ List.finRange (2 ^ (q - p)) := List.mem_finRange r
  simp [hm]

/-- Parallel `CNOT` archive copy pairs `(localLeaderWire a, localRepWire a)` (`a : Fin (3^s)`). -/
def repCopyPairs (s k : ℕ) :
    List (Fin (2 ^ ftBlockExp s k) × Fin (2 ^ ftBlockExp s k)) :=
  (List.finRange (3 ^ s)).map fun a => (localLeaderWire s k a, localRepWire s k a)

theorem repCopyPairs_ne (s k : ℕ) :
    ∀ p ∈ repCopyPairs s k, p.1 ≠ p.2 := by
  intro p hp
  unfold repCopyPairs at hp
  rw [List.mem_map] at hp
  rcases hp with ⟨a, _, rfl⟩
  exact localLeaderWire_ne_localRepWire s k a a

theorem repCopyPairs_nodup_flat (s k : ℕ) :
    ((repCopyPairs s k).flatMap fun p => [p.1, p.2]).Nodup := by
  unfold repCopyPairs
  rw [List.flatMap_map, List.nodup_flatMap]
  constructor
  · intro a _
    simp [localLeaderWire_ne_localRepWire s k a a]
  · refine (List.nodup_finRange (3 ^ s)).imp fun {a₁ a₂} hne => ?_
    intro w hw1 hw2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
    · exact hne (injective_localLeaderWire s k h)
    · exact localLeaderWire_ne_localRepWire s k a₁ a₂ h
    · exact localLeaderWire_ne_localRepWire s k a₂ a₁ h.symm
    · exact hne (injective_localRepWire s k h)

theorem repCopyPairs_nodup_snd (s k : ℕ) :
    ((repCopyPairs s k).map Prod.snd).Nodup := by
  unfold repCopyPairs
  rw [List.map_map]
  change ((List.finRange (3 ^ s)).map (localRepWire s k)).Nodup
  exact (List.nodup_finRange (3 ^ s)).map (injective_localRepWire s k)

/-- Single-block Stage-4 `CNOT` archive copy layer on `2^(ftBlockExp s k)` wires. -/
def repCopyLayer (s k : ℕ) : List (ABNTwoQubitGate (2 ^ ftBlockExp s k)) :=
  padDisjointGates (2 ^ ftBlockExp s k)
    (mkCtrlGateList pauliXMat (repCopyPairs s k) (repCopyPairs_ne s k))

theorem even_two_pow_ftBlockExp (s k : ℕ) : Even (2 ^ ftBlockExp s k) := by
  have hpos : 1 ≤ ftBlockExp s k := by unfold ftBlockExp; omega
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : ftBlockExp s k ≠ 0) with ⟨q', hq'⟩
  rw [hq', Nat.pow_succ]
  exact ⟨2 ^ q', by ring⟩

theorem isWirePartitionLayer_repCopyLayer (s k : ℕ) :
    IsWirePartitionLayer (repCopyLayer s k) := by
  unfold repCopyLayer
  apply isWirePartitionLayer_padDisjointGates (even_two_pow_ftBlockExp s k)
  · exact mkCtrlGateList_unitary pauliXMat_mem_unitaryGroup _ _
  · rw [coveredWires_mkCtrlGateList]
    exact repCopyPairs_nodup_flat s k

/-- Single-block `6`-stage gate schedule `ftBlockLayerNat s k hk t` on `M = 2^(2s + k + 1)` wires:
- `0 ≤ t ≤ k`: GHZ row preparation (`blockLayerGates k hk t` on `sr < 3^s`, `I` on `sr ≥ 3^s`);
- `t = k + 1`: idle memory slice (`g.U = 1`);
- `k + 2 ≤ t ≤ 2 * k + 2`: GHZ row uncomputation (`(blockLayerGates k hk (2k + 2 - t)).reverse`);
- `t = 2 * k + 3`: `CNOT` archive copy `localLeaderWire a → localRepWire a` (`repCopyLayer s k`);
- `2 * k + 4 ≤ t < 2 * k + 4 + 7 * s`: zero-ancilla `MAJ_3^{⊗ s}` tree on `localLeaderWire`;
- `t ≥ 2 * k + 4 + 7 * s`: trailing identity padding (`padDisjointGates M []`). -/
def ftBlockLayerNat (s k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    List (ABNTwoQubitGate (2 ^ ftBlockExp s k)) :=
  if t ≤ k then
    tileBlocks (hk_le_ftBlockExp s k) fun sr =>
      if sr.1 < 3 ^ s then blockLayerGates k hk t else topStrideGates k hk gateId2
  else if t = k + 1 then
    tileBlocks (hk_le_ftBlockExp s k) fun _ => topStrideGates k hk gateId2
  else if t ≤ 2 * k + 2 then
    tileBlocks (hk_le_ftBlockExp s k) fun sr =>
      if sr.1 < 3 ^ s then (blockLayerGates k hk (2 * k + 2 - t)).reverse
      else topStrideGates k hk gateId2
  else if t = 2 * k + 3 then
    repCopyLayer s k
  else if t < 2 * k + 4 + 7 * s then
    maj3TreeLayer (2 ^ ftBlockExp s k) s (localLeaderWire s k)
      (injective_localLeaderWire s k) (t - (2 * k + 4))
  else
    padDisjointGates (2 ^ ftBlockExp s k) []

theorem isWirePartitionLayer_ftBlockLayerNat (s k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    IsWirePartitionLayer (ftBlockLayerNat s k hk t) := by
  unfold ftBlockLayerNat
  split_ifs
  · refine isWirePartitionLayer_tileBlocks _ fun sr => ?_
    split_ifs
    · exact isWirePartitionLayer_blockLayerGates k hk t
    · exact isWirePartitionLayer_topStrideGates k hk gateId2_mem_unitaryGroup
  · exact isWirePartitionLayer_tileBlocks _ fun _ =>
      isWirePartitionLayer_topStrideGates k hk gateId2_mem_unitaryGroup
  · refine isWirePartitionLayer_tileBlocks _ fun sr => ?_
    split_ifs
    · exact isWirePartitionLayer_reverse
        (isWirePartitionLayer_blockLayerGates k hk (2 * k + 2 - t))
    · exact isWirePartitionLayer_topStrideGates k hk gateId2_mem_unitaryGroup
  · exact isWirePartitionLayer_repCopyLayer s k
  · exact isWirePartitionLayer_maj3TreeLayer (even_two_pow_ftBlockExp s k) s
      (injective_localLeaderWire s k) _
  · refine isWirePartitionLayer_padDisjointGates (even_two_pow_ftBlockExp s k) ?_ ?_
    · intro g hg; simp at hg
    · simp [coveredWires]

theorem ftBlockLayerNat_mem_slice_U_eq_one (s k : ℕ) (hk : 1 ≤ k) :
    ∀ g ∈ ftBlockLayerNat s k hk (k + 1), g.U = 1 := by
  have hnot1 : ¬ (k + 1 ≤ k) := by omega
  unfold ftBlockLayerNat
  simp only [hnot1, ↓reduceIte]
  refine tileBlocks_U_eq_one _ fun _ g₀ hg₀ => ?_
  unfold topStrideGates at hg₀
  rw [List.mem_map] at hg₀
  rcases hg₀ with ⟨j, _, rfl⟩
  dsimp only
  split_ifs <;> rfl

theorem ftBlockLayerNat_tail_U_eq_one (s k : ℕ) (hk : 1 ≤ k) {t : ℕ}
    (ht : 2 * k + 4 + 7 * s ≤ t) :
    ∀ g ∈ ftBlockLayerNat s k hk t, g.U = 1 := by
  have h1 : ¬ (t ≤ k) := by omega
  have h2 : ¬ (t = k + 1) := by omega
  have h3 : ¬ (t ≤ 2 * k + 2) := by omega
  have h4 : ¬ (t = 2 * k + 3) := by omega
  have h5 : ¬ (t < 2 * k + 4 + 7 * s) := by omega
  unfold ftBlockLayerNat
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]
  exact padDisjointGates_nil_U_eq_one _

/-- Global `n = 2^D`-wire `R`-block tiled CSS fault-tolerant verifier circuit `ftVerifierLayers`. -/
def ftVerifierLayers (D s k : ℕ) (hk : 1 ≤ k) (hqD : ftBlockExp s k ≤ D) (ℓ : Fin D) :
    List (ABNTwoQubitGate (2 ^ D)) :=
  tileBlocks hqD fun _ => ftBlockLayerNat s k hk ℓ.1

theorem isWirePartitionLayer_ftVerifierLayers (D s k : ℕ) (hk : 1 ≤ k)
    (hqD : ftBlockExp s k ≤ D) (ℓ : Fin D) :
    IsWirePartitionLayer (ftVerifierLayers D s k hk hqD ℓ) :=
  isWirePartitionLayer_tileBlocks hqD fun _ => isWirePartitionLayer_ftBlockLayerNat s k hk ℓ.1

theorem ftVerifierLayers_mem_slice_U_eq_one {D s k : ℕ} (hk : 1 ≤ k)
    (hqD : ftBlockExp s k ≤ D) (hMem : k + 1 < D) :
    ∀ g ∈ ftVerifierLayers D s k hk hqD ⟨k + 1, hMem⟩, g.U = 1 :=
  tileBlocks_U_eq_one hqD fun _ => ftBlockLayerNat_mem_slice_U_eq_one s k hk

theorem ftVerifierLayers_final_U_eq_one {D s k : ℕ} (hk : 1 ≤ k)
    (hqD : ftBlockExp s k ≤ D) (hD_depth : 2 * k + 5 + 7 * s ≤ D) :
    ∀ g ∈ ftVerifierLayers D s k hk hqD ⟨D - 1, by omega⟩, g.U = 1 :=
  tileBlocks_U_eq_one hqD fun _ => ftBlockLayerNat_tail_U_eq_one s k hk (by dsimp; omega)

theorem abnTermCount_ftVerifierLayers (D s k : ℕ) (hk : 1 ≤ k) (hD : 0 < D)
    (hqD : ftBlockExp s k ≤ D) :
    abnTermCount (2 ^ D) (ftVerifierLayers D s k hk hqD) = 2 ^ D + D * 2 ^ (D - 1) := by
  unfold abnTermCount
  have hlen : ∀ ℓ : Fin D, (ftVerifierLayers D s k hk hqD ℓ).length = 2 ^ (D - 1) := by
    intro ℓ
    have h2 := length_of_isWirePartitionLayer
      (isWirePartitionLayer_ftVerifierLayers D s k hk hqD ℓ)
    have hpow : 2 ^ D = 2 * 2 ^ (D - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hD, Nat.pow_succ, Nat.mul_comm]
    omega
  simp [hlen]

/-! ## 4. Exact Prefix CSS Preparation and Coherent Suffix Decoding -/

theorem abnBasisKet_eq_outKet {m : ℕ} (y : ABNOut m) :
    abnBasisKet y = outKet y := rfl

theorem outKet_eq_prod_blockSlice {p q : ℕ} (hpq : p ≤ q) (y : ABNOut (2 ^ q)) :
    outKet y = fun x => ∏ r : Fin (2 ^ (q - p)),
      outKet (blockSlice hpq y r) (blockSlice hpq x r) := by
  funext x
  unfold outKet
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ r₀ : Fin (2 ^ (q - p)), blockSlice hpq x r₀ ≠ blockSlice hpq y r₀ := by
      by_contra hall
      push Not at hall
      apply hxy
      exact (outBlockEquiv hpq).injective (funext hall)
    rcases hex with ⟨r₀, hr₀⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])

theorem abnCircuitRangeApply_add {n D : ℕ}
    (layers : Fin D → List (ABNTwoQubitGate n)) (s len₁ len₂ : ℕ) (ξ : ABNOut n → ℂ) :
    abnCircuitRangeApply layers s (len₁ + len₂) ξ =
      abnCircuitRangeApply layers (s + len₁) len₂
        (abnCircuitRangeApply layers s len₁ ξ) := by
  induction len₂ with
  | zero => simp [abnCircuitRangeApply]
  | succ len₂ ih =>
      rw [← Nat.add_assoc, abnCircuitRangeApply.eq_2, abnCircuitRangeApply.eq_2, ih]
      have hadd : s + (len₁ + len₂) = (s + len₁) + len₂ := by omega
      by_cases hlt : s + (len₁ + len₂) < D
      · have hlt' : (s + len₁) + len₂ < D := hadd ▸ hlt
        simp only [hlt, hlt', ↓reduceDIte]
        have hfin : (⟨s + (len₁ + len₂), hlt⟩ : Fin D) = ⟨(s + len₁) + len₂, hlt'⟩ :=
          Fin.ext hadd
        rw [hfin]
      · have hlt' : ¬ ((s + len₁) + len₂ < D) := hadd ▸ hlt
        simp only [hlt, hlt', ↓reduceDIte]

theorem abnCircuitRangeApply_tileBlocks_prod {p q D : ℕ} (hpq : p ≤ q)
    (F : Fin D → Fin (2 ^ (q - p)) → List (ABNTwoQubitGate (2 ^ p))) :
    ∀ (t₀ len : ℕ) (φ : Fin (2 ^ (q - p)) → (TreeBits p → ℂ)),
      abnCircuitRangeApply (fun ℓ => tileBlocks hpq (F ℓ)) t₀ len
          (fun y => ∏ r, φ r (blockSlice hpq y r)) =
        fun x => ∏ r : Fin (2 ^ (q - p)),
          abnCircuitRangeApply (fun ℓ => F ℓ r) t₀ len (φ r) (blockSlice hpq x r)
  | _, 0, _ => rfl
  | t₀, len + 1, φ => by
      rw [abnCircuitRangeApply.eq_2, abnCircuitRangeApply_tileBlocks_prod hpq F t₀ len φ]
      by_cases hlt : t₀ + len < D
      · simp only [hlt, ↓reduceDIte, abnLayerUnitary_tileBlocks_mulVec_prod]
        funext x
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [abnCircuitRangeApply.eq_2]
        simp [hlt]
      · simp only [hlt, ↓reduceDIte]
        funext x
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [abnCircuitRangeApply.eq_2]
        simp [hlt]

theorem abnLayerUnitary_eq_one_of_all_U_eq_one {m : ℕ} :
    ∀ (L : List (ABNTwoQubitGate m)), (∀ g ∈ L, g.U = 1) → abnLayerUnitary L = 1
  | [], _ => rfl
  | g :: gs, hL => by
      unfold abnLayerUnitary
      rw [List.map_cons, List.prod_cons,
        abnGateUnitary_eq_one_of_U_eq_one (hL g List.mem_cons_self), one_mul]
      exact abnLayerUnitary_eq_one_of_all_U_eq_one gs
        (fun h hh => hL h (List.mem_cons_of_mem g hh))

theorem abnCircuitRangeApply_eq_self_of_all_U_eq_one {m D : ℕ}
    (layers : Fin D → List (ABNTwoQubitGate m)) (t₀ : ℕ) :
    ∀ (len : ℕ),
      (∀ (r : ℕ) (hr : t₀ + r < D), ∀ g ∈ layers ⟨t₀ + r, hr⟩, g.U = 1) →
      ∀ ξ : ABNOut m → ℂ, abnCircuitRangeApply layers t₀ len ξ = ξ
  | 0, _, _ => rfl
  | len + 1, h1, ξ => by
      rw [abnCircuitRangeApply.eq_2,
        abnCircuitRangeApply_eq_self_of_all_U_eq_one layers t₀ len (fun r hr => h1 r hr) ξ]
      by_cases hlt : t₀ + len < D
      · simp only [hlt, ↓reduceDIte]
        rw [abnLayerUnitary_eq_one_of_all_U_eq_one _ (h1 len hlt), Matrix.one_mulVec]
      · simp [hlt]

/-- Single-block encoded Shor CSS state `|±_L(z)⟩_{localDataWire} ⊗ |0⟩_{anc}` written as a
product across the `2^(2s + 1)` sub-rows of width `2^k`. -/
def localShorEncodedVec (s k : ℕ) (z : Fin 2) : ABNOut (2 ^ ftBlockExp s k) → ℂ :=
  fun x =>
    ∏ sr : Fin (2 ^ (ftBlockExp s k - k)),
      (if sr.1 < 3 ^ s then ghzPhaseVec k z else outKet 0)
        (blockSlice (hk_le_ftBlockExp s k) x sr)

theorem embedBlockProductState_shorCSSCode_eq_prod {D s k : ℕ}
    (hqD : ftBlockExp s k ≤ D) (z : Fin (2 ^ (D - ftBlockExp s k)) → Fin 2) :
    embedBlockProductState (ftDataWire hqD)
        (fun b => cssLogicalPhase (shorCSSCode s k) (z b)) =
      fun x => ∏ b : Fin (2 ^ (D - ftBlockExp s k)),
        localShorEncodedVec s k (z b) (blockSlice hqD x b) := by
  funext x
  unfold embedBlockProductState localShorEncodedVec
  let hkq := hk_le_ftBlockExp s k
  have hanc_iff :
      (∀ w : Fin (2 ^ D),
        (∀ (b : Fin (2 ^ (D - ftBlockExp s k))) (i : Fin (3 ^ s * 2 ^ k)),
          w ≠ ftDataWire hqD b i) → x w = 0) ↔
      (∀ (b : Fin (2 ^ (D - ftBlockExp s k)))
         (sr : Fin (2 ^ (ftBlockExp s k - k))),
        ¬ (sr.1 < 3 ^ s) → blockSlice hkq (blockSlice hqD x b) sr = 0) := by
    constructor
    · intro hanc b sr hsr
      funext col
      dsimp [blockSlice]
      apply hanc (mkWire hqD b (mkWire hkq sr col))
      intro b' i heq
      unfold ftDataWire localDataWire at heq
      have hb : b = b' := by
        have := congrArg (wireBlock hqD) heq; simpa using this
      subst hb
      have hloc : mkWire hkq sr col =
          mkWire hkq (activeSubRow s k (finProdFinEquiv.symm i).1)
            (finProdFinEquiv.symm i).2 := by
        have := congrArg (wireLocal (ftBlockExp s k)) heq; simpa using this
      have hsr_eq : sr = activeSubRow s k (finProdFinEquiv.symm i).1 := by
        have := congrArg (wireBlock hkq) hloc; simpa using this
      have hv : sr.1 = (finProdFinEquiv.symm i).1.1 := congrArg Fin.val hsr_eq
      exact hsr (hv ▸ (finProdFinEquiv.symm i).1.2)
    · intro hsr_zero w hnot_data
      let b := wireBlock hqD w
      let u := wireLocal (ftBlockExp s k) w
      let sr := wireBlock hkq u
      let col := wireLocal k u
      have hw_eq : w = mkWire hqD b (mkWire hkq sr col) := by
        dsimp [b, u, sr, col]
        rw [mkWire_block_local hkq, mkWire_block_local hqD]
      by_cases hlt : sr.1 < 3 ^ s
      · exfalso
        let a : Fin (3 ^ s) := ⟨sr.1, hlt⟩
        let i : Fin (3 ^ s * 2 ^ k) := finProdFinEquiv (a, col)
        apply hnot_data b i
        rw [hw_eq]
        unfold ftDataWire localDataWire
        rw [Equiv.symm_apply_apply]
        rfl
      · have hz := congrFun (hsr_zero b sr hlt) col
        simpa [blockSlice, hw_eq] using hz
  split_ifs with hanc
  · have hsr0 := hanc_iff.1 hanc
    refine Finset.prod_congr rfl fun b _ => ?_
    dsimp only
    rw [cssLogicalPhase_shorCSSCode]
    let actSet : Finset (Fin (2 ^ (ftBlockExp s k - k))) :=
      Finset.univ.filter fun sr => sr.1 < 3 ^ s
    let fTerm : Fin (2 ^ (ftBlockExp s k - k)) → ℂ := fun sr =>
      (if sr.1 < 3 ^ s then ghzPhaseVec k (z b) else outKet 0)
        (blockSlice hkq (blockSlice hqD x b) sr)
    have hprod_sub :
        (∏ sr : Fin (2 ^ (ftBlockExp s k - k)), fTerm sr) =
        ∏ sr ∈ actSet, fTerm sr := by
      symm
      refine Finset.prod_subset (f := fTerm) (Finset.subset_univ actSet) fun sr _ hsr => ?_
      have hnlt : ¬ (sr.1 < 3 ^ s) := by simpa [actSet] using hsr
      dsimp [fTerm]
      simp [hnlt, hsr0 b sr hnlt, outKet]
    change _ = ∏ sr : Fin (2 ^ (ftBlockExp s k - k)), fTerm sr
    rw [hprod_sub]
    refine Finset.prod_bij (fun (a : Fin (3 ^ s)) _ => activeSubRow s k a) ?_ ?_ ?_ ?_
    · intro a _; simp [actSet, activeSubRow, a.2]
    · intro a₁ _ a₂ _ h; exact injective_activeSubRow s k h
    · intro sr hsr
      have hlt : sr.1 < 3 ^ s := (Finset.mem_filter.1 hsr).2
      exact ⟨⟨sr.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro a _
      dsimp [fTerm]
      have hlt : (activeSubRow s k a).1 < 3 ^ s := a.2
      simp only [hlt, ↓reduceIte]
      congr 1
      funext col
      unfold shorRowSlice ftDataWire localDataWire blockSlice
      dsimp only
      rw [Equiv.symm_apply_apply]
  · have hnot := mt hanc_iff.2 hanc
    push Not at hnot
    rcases hnot with ⟨b₀, sr₀, hnlt, hne0⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ b₀) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ sr₀) ?_
    rw [ite_false_of (Nat.not_lt.2 hnlt)]
    unfold outKet
    exact ite_false_of hne0 1 0

theorem ftBlock_prefix_prep {D s k : ℕ} (hk : 1 ≤ k) (hMem : k + 1 ≤ D) :
    abnCircuitRangeApply (fun ℓ : Fin D => ftBlockLayerNat s k hk ℓ.1) 0 (k + 1) (outKet 0) =
      localShorEncodedVec s k 0 := by
  let hkq := hk_le_ftBlockExp s k
  have hstep : ∀ (m : ℕ), m ≤ k + 1 →
      abnCircuitRangeApply (fun ℓ : Fin D => ftBlockLayerNat s k hk ℓ.1) 0 m (outKet 0) =
        fun x => ∏ sr : Fin (2 ^ (ftBlockExp s k - k)),
          (if sr.1 < 3 ^ s then rowPrepMat k hk m *ᵥ outKet 0 else outKet 0)
            (blockSlice hkq x sr) := by
    intro m
    induction m with
    | zero =>
        intro _
        unfold abnCircuitRangeApply rowPrepMat
        rw [Matrix.one_mulVec]
        funext x
        rw [outKet_eq_prod_blockSlice hkq (0 : ABNOut (2 ^ ftBlockExp s k))]
        refine Finset.prod_congr rfl fun sr _ => ?_
        have h0 : blockSlice hkq (0 : ABNOut (2 ^ ftBlockExp s k)) sr = 0 := rfl
        rw [h0]
        split_ifs <;> rfl
    | succ m ih =>
        intro hmk
        have hltD : 0 + m < D := by omega
        have hmk_le : m ≤ k := by omega
        rw [abnCircuitRangeApply.eq_2]
        simp only [hltD, ↓reduceDIte]
        rw [ih (Nat.le_of_succ_le hmk)]
        have hlay : ftBlockLayerNat s k hk (0 + m) =
            tileBlocks hkq (fun sr =>
              if sr.1 < 3 ^ s then blockLayerGates k hk m else topStrideGates k hk gateId2) := by
          unfold ftBlockLayerNat
          simp [hmk_le]
        rw [hlay, abnLayerUnitary_tileBlocks_mulVec_prod]
        funext x
        refine Finset.prod_congr rfl fun sr _ => ?_
        by_cases hsr : sr.1 < 3 ^ s
        · simp only [hsr, ↓reduceIte, rowPrepMat, ← Matrix.mulVec_mulVec]
        · simp only [hsr, ↓reduceIte]
          have hid : abnLayerUnitary (topStrideGates k hk gateId2) = 1 := by
            unfold abnLayerUnitary
            rw [prod_map_abnGateUnitary_topStrideGates, abnGateUnitary_topRootGate_gateId2]
          rw [hid, Matrix.one_mulVec]
  rw [hstep (k + 1) (le_refl _)]
  funext x
  unfold localShorEncodedVec
  refine Finset.prod_congr rfl fun sr _ => ?_
  by_cases hsr : sr.1 < 3 ^ s
  · have hr0 : (0 : TreeBits k) = rowRootBits k 0 := rfl
    simp only [hsr, ↓reduceIte]
    rw [hr0, rowPrepMat_mulVec_rowRootBits k hk 0]
  · simp [hsr]

/-- Exact prefix CSS preparation theorem: layers `0 .. k` prepare `|+_L⟩^{⊗ R} ⊗ |0⟩_{anc}` at
slice `ℓMem = k + 1`. -/
theorem abnCircuitRangeApply_ftVerifierLayers_prefix {D s k : ℕ} (hk : 1 ≤ k)
    (hqD : ftBlockExp s k ≤ D) (hMem : k + 1 ≤ D) :
    abnCircuitRangeApply (ftVerifierLayers D s k hk hqD) 0 (k + 1) (abnBasisKet 0) =
      embedBlockProductState (ftDataWire hqD)
        (fun _ => cssLogicalPhase (shorCSSCode s k) 0) := by
  rw [abnBasisKet_eq_outKet, outKet_eq_prod_blockSlice hqD (0 : ABNOut (2 ^ D))]
  unfold ftVerifierLayers
  rw [abnCircuitRangeApply_tileBlocks_prod hqD]
  rw [embedBlockProductState_shorCSSCode_eq_prod hqD (fun _ => 0)]
  funext x
  refine Finset.prod_congr rfl fun b _ => ?_
  have hb0 : blockSlice hqD (0 : ABNOut (2 ^ D)) b = 0 := rfl
  rw [hb0, ftBlock_prefix_prep hk hMem]

/-- Intra-block `M`-bit string placing `z_row a` on `localLeaderWire s k a` and `0` elsewhere. -/
def leaderRowBits (s k : ℕ) (z_row : Fin (3 ^ s) → Fin 2) : ABNOut (2 ^ ftBlockExp s k) :=
  (outBlockEquiv (hk_le_ftBlockExp s k)).symm fun sr =>
    if h : sr.1 < 3 ^ s then rowRootBits k (z_row ⟨sr.1, h⟩) else 0

@[simp] theorem leaderRowBits_localLeaderWire (s k : ℕ) (z_row : Fin (3 ^ s) → Fin 2)
    (a : Fin (3 ^ s)) :
    leaderRowBits s k z_row (localLeaderWire s k a) = z_row a := by
  have hsymm : ∀ (f : Fin (2 ^ (ftBlockExp s k - k)) → TreeBits k) u,
      (outBlockEquiv (hk_le_ftBlockExp s k)).symm f u =
        f (wireBlock (hk_le_ftBlockExp s k) u) (wireLocal k u) := fun _ _ => rfl
  unfold leaderRowBits localLeaderWire
  rw [hsymm, wireBlock_mkWire, wireLocal_mkWire]
  have hlt : (activeSubRow s k a).1 < 3 ^ s := a.2
  simp only [hlt, ↓reduceDIte]
  have ha_eq : (⟨(activeSubRow s k a).1, hlt⟩ : Fin (3 ^ s)) = a := Fin.ext rfl
  rw [ha_eq]
  unfold rowRootBits
  rcases fin2_eq_zero_or_one (z_row a) with h0 | h1
  · rw [h0]; simp
  · rw [h1]; simp [singleBit]

@[simp] theorem leaderRowBits_localRepWire (s k : ℕ) (z_row : Fin (3 ^ s) → Fin 2)
    (a : Fin (3 ^ s)) :
    leaderRowBits s k z_row (localRepWire s k a) = 0 := by
  have hsymm : ∀ (f : Fin (2 ^ (ftBlockExp s k - k)) → TreeBits k) u,
      (outBlockEquiv (hk_le_ftBlockExp s k)).symm f u =
        f (wireBlock (hk_le_ftBlockExp s k) u) (wireLocal k u) := fun _ _ => rfl
  unfold leaderRowBits localRepWire
  rw [hsymm, wireBlock_mkWire, wireLocal_mkWire]
  have hnlt : ¬ ((repSubRow s k a).1 < 3 ^ s) := by
    dsimp [repSubRow]
    have hle := three_pow_le_four_pow s
    omega
  simp [hnlt]

theorem ftBlock_uncomp_stage {D s k : ℕ} (hk : 1 ≤ k) (hU : 2 * k + 3 ≤ D)
    (z_row : Fin (3 ^ s) → Fin 2) :
    abnCircuitRangeApply (fun ℓ : Fin D => ftBlockLayerNat s k hk ℓ.1) (k + 2) (k + 1)
        (fun x => ∏ sr : Fin (2 ^ (ftBlockExp s k - k)),
          (if h : sr.1 < 3 ^ s then ghzPhaseVec k (z_row ⟨sr.1, h⟩) else outKet 0)
            (blockSlice (hk_le_ftBlockExp s k) x sr)) =
      outKet (leaderRowBits s k z_row) := by
  let hkq := hk_le_ftBlockExp s k
  have hstep : ∀ (m : ℕ), m ≤ k + 1 →
      abnCircuitRangeApply (fun ℓ : Fin D => ftBlockLayerNat s k hk ℓ.1) (k + 2) m
          (fun x => ∏ sr : Fin (2 ^ (ftBlockExp s k - k)),
            (if h : sr.1 < 3 ^ s then ghzPhaseVec k (z_row ⟨sr.1, h⟩) else outKet 0)
              (blockSlice hkq x sr)) =
        fun x => ∏ sr : Fin (2 ^ (ftBlockExp s k - k)),
          (if h : sr.1 < 3 ^ s then
            rowPrepMat k hk (k + 1 - m) *ᵥ outKet (rowRootBits k (z_row ⟨sr.1, h⟩))
          else outKet 0) (blockSlice hkq x sr) := by
    intro m
    induction m with
    | zero =>
        intro _
        unfold abnCircuitRangeApply
        simp only [Nat.sub_zero]
        funext x
        refine Finset.prod_congr rfl fun sr _ => ?_
        by_cases h : sr.1 < 3 ^ s
        · simp only [h, ↓reduceDIte, rowPrepMat_mulVec_rowRootBits]
        · simp [h]
    | succ m ih =>
        intro hmk
        have hltD : (k + 2) + m < D := by omega
        rw [abnCircuitRangeApply.eq_2]
        simp only [hltD, ↓reduceDIte]
        rw [ih (Nat.le_of_succ_le hmk)]
        have h1 : ¬ ((k + 2) + m ≤ k) := by omega
        have h2 : ¬ ((k + 2) + m = k + 1) := by omega
        have h3 : (k + 2) + m ≤ 2 * k + 2 := by omega
        have hsub_t : 2 * k + 2 - ((k + 2) + m) = k - m := by omega
        have hlay : ftBlockLayerNat s k hk ((k + 2) + m) =
            tileBlocks hkq (fun sr =>
              if sr.1 < 3 ^ s then (blockLayerGates k hk (k - m)).reverse
              else topStrideGates k hk gateId2) := by
          unfold ftBlockLayerNat
          simp [h1, h2, h3, hsub_t]
        rw [hlay, abnLayerUnitary_tileBlocks_mulVec_prod]
        funext x
        refine Finset.prod_congr rfl fun sr _ => ?_
        by_cases hsr : sr.1 < 3 ^ s
        · simp only [hsr, ↓reduceIte, ↓reduceDIte]
          have hsub_m : k + 1 - m = (k - m) + 1 := by omega
          have hsub_m1 : k + 1 - (m + 1) = k - m := by omega
          rw [hsub_m, hsub_m1, rowPrepMat.eq_2, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
            abnLayerUnitary_reverse_mul_self _
              (isHermitianUnitaryGate_blockLayerGates k hk (k - m)),
            one_mul]
        · simp only [hsr, ↓reduceIte, ↓reduceDIte]
          have hid : abnLayerUnitary (topStrideGates k hk gateId2) = 1 := by
            unfold abnLayerUnitary
            rw [prod_map_abnGateUnitary_topStrideGates, abnGateUnitary_topRootGate_gateId2]
          rw [hid, Matrix.one_mulVec]
  rw [hstep (k + 1) (le_refl _)]
  simp only [Nat.sub_self, rowPrepMat, Matrix.one_mulVec]
  rw [outKet_eq_prod_blockSlice hkq (leaderRowBits s k z_row)]
  funext x
  refine Finset.prod_congr rfl fun sr _ => ?_
  have hslice : blockSlice hkq (leaderRowBits s k z_row) sr =
      if h : sr.1 < 3 ^ s then rowRootBits k (z_row ⟨sr.1, h⟩) else 0 := by
    have hsymm : ∀ (f : Fin (2 ^ (ftBlockExp s k - k)) → TreeBits k) u,
        (outBlockEquiv hkq).symm f u = f (wireBlock hkq u) (wireLocal k u) := fun _ _ => rfl
    funext col
    unfold blockSlice leaderRowBits
    rw [hsymm, wireBlock_mkWire, wireLocal_mkWire]
  rw [hslice]
  by_cases h : sr.1 < 3 ^ s <;> simp [h]

/-- Bitwise action of `repCopyLayer s k` (`CNOT` from `localLeaderWire a` to `localRepWire a`). -/
def applyRepCopyBits (s k : ℕ) (x : ABNOut (2 ^ ftBlockExp s k)) :
    ABNOut (2 ^ ftBlockExp s k) :=
  fun w =>
    if h : ∃ a : Fin (3 ^ s), w = localRepWire s k a then
      x (localLeaderWire s k (Classical.choose h)) + x w
    else x w

theorem applyRepCopyBits_localRepWire (s k : ℕ) (x : ABNOut (2 ^ ftBlockExp s k))
    (a : Fin (3 ^ s)) :
    applyRepCopyBits s k x (localRepWire s k a) =
      x (localLeaderWire s k a) + x (localRepWire s k a) := by
  unfold applyRepCopyBits
  have hex : ∃ a' : Fin (3 ^ s), localRepWire s k a = localRepWire s k a' := ⟨a, rfl⟩
  simp only [hex, ↓reduceDIte]
  have ha : Classical.choose hex = a :=
    (injective_localRepWire s k (Classical.choose_spec hex)).symm
  rw [ha]

theorem applyRepCopyBits_of_ne_repWire (s k : ℕ) (x : ABNOut (2 ^ ftBlockExp s k))
    {w : Fin (2 ^ ftBlockExp s k)} (hw : ∀ a : Fin (3 ^ s), w ≠ localRepWire s k a) :
    applyRepCopyBits s k x w = x w := by
  unfold applyRepCopyBits
  have hnot : ¬ ∃ a : Fin (3 ^ s), w = localRepWire s k a := by
    rintro ⟨a, ha⟩; exact hw a ha
  simp [hnot]

@[simp] theorem applyRepCopyBits_zero (s k : ℕ) :
    applyRepCopyBits s k 0 = 0 := by
  funext w
  unfold applyRepCopyBits
  split_ifs <;> rfl

theorem abnLayerUnitary_repCopyLayer_mulVec_abnBasisKet (s k : ℕ)
    (x : ABNOut (2 ^ ftBlockExp s k)) :
    abnLayerUnitary (repCopyLayer s k) *ᵥ abnBasisKet x =
      abnBasisKet (applyRepCopyBits s k x) := by
  unfold repCopyLayer
  rw [abnLayerUnitary_padDisjointGates, ← prodQubitVec_qubitKet x,
    abnLayerUnitary_mkCtrlGateList_mulVec_prodQubitVec pauliXMat x
      (repCopyPairs s k) (repCopyPairs_ne s k) (repCopyPairs_nodup_flat s k)
      (fun w => qubitKet (x w)) (fun _ _ => rfl),
    ← prodQubitVec_qubitKet (applyRepCopyBits s k x)]
  congr 1
  funext w
  by_cases hrep : ∃ a : Fin (3 ^ s), w = localRepWire s k a
  · rcases hrep with ⟨a, rfl⟩
    have hm : (localLeaderWire s k a, localRepWire s k a) ∈ repCopyPairs s k := by
      unfold repCopyPairs
      exact List.mem_map.2 ⟨a, List.mem_finRange a, rfl⟩
    have hup := applyCtrlUpdates_targ_of_nodup pauliXMat x (repCopyPairs s k)
      (fun u => qubitKet (x u)) (repCopyPairs_nodup_snd s k)
      (localLeaderWire s k a, localRepWire s k a) hm
    dsimp only at hup
    rw [hup, condMat_pauliXMat_mulVec_qubitKet, applyRepCopyBits_localRepWire]
  · have hnot_rep : ∀ a : Fin (3 ^ s), w ≠ localRepWire s k a :=
      fun a ha => hrep ⟨a, ha⟩
    rw [applyRepCopyBits_of_ne_repWire s k x hnot_rep,
      applyCtrlUpdates_of_not_targ pauliXMat x (repCopyPairs s k)]
    intro p hp
    unfold repCopyPairs at hp
    rw [List.mem_map] at hp
    rcases hp with ⟨a, _, rfl⟩
    exact hnot_rep a

/-- Exact single-block suffix decoding from `2 * k + 3` (`Stage 4 + Stage 5 + Stage 6`) on ANY
computational basis ket `abnBasisKet x`: copies `localLeaderWire → localRepWire` via XOR and runs
`MAJ_3^{⊗ s}` on `localLeaderWire` onto `localAccWire`. -/
theorem ftBlock_copy_and_maj3_apply {D s k : ℕ} (hk : 1 ≤ k)
    (hDepth : 2 * k + 4 + 7 * s ≤ D) (x : ABNOut (2 ^ ftBlockExp s k)) :
    ∃ y : ABNOut (2 ^ ftBlockExp s k),
      abnCircuitRangeApply (fun ℓ : Fin D => ftBlockLayerNat s k hk ℓ.1)
          (2 * k + 3) (D - (2 * k + 3)) (abnBasisKet x) =
        abnBasisKet y ∧
      y (localAccWire s k) = maj3Tree s (fun a => x (localLeaderWire s k a)) ∧
      (∀ a : Fin (3 ^ s),
        y (localRepWire s k a) = x (localLeaderWire s k a) + x (localRepWire s k a)) := by
  have hsplit1 : D - (2 * k + 3) = 1 + (7 * s + (D - (2 * k + 4 + 7 * s))) := by omega
  rw [hsplit1, abnCircuitRangeApply_add, abnCircuitRangeApply_add]
  have hlt_copy : 2 * k + 3 + 0 < D := by omega
  have hcopy_step :
      abnCircuitRangeApply (fun ℓ : Fin D => ftBlockLayerNat s k hk ℓ.1)
        (2 * k + 3) 1 (abnBasisKet x) =
      abnBasisKet (applyRepCopyBits s k x) := by
    rw [abnCircuitRangeApply.eq_2]
    dsimp only [abnCircuitRangeApply]
    simp only [hlt_copy, ↓reduceDIte]
    have hlay : ftBlockLayerNat s k hk (2 * k + 3 + 0) = repCopyLayer s k := by
      unfold ftBlockLayerNat
      have h1 : ¬ (2 * k + 3 + 0 ≤ k) := by omega
      have h2 : ¬ (2 * k + 3 + 0 = k + 1) := by omega
      have h3 : ¬ (2 * k + 3 + 0 ≤ 2 * k + 2) := by omega
      simp [h1, h2, h3]
    rw [hlay, abnLayerUnitary_repCopyLayer_mulVec_abnBasisKet]
  rw [hcopy_step]
  have hadd1 : 2 * k + 3 + 1 = 2 * k + 4 := by omega
  rw [hadd1]
  let blockLayers : Fin D → List (ABNTwoQubitGate (2 ^ ftBlockExp s k)) :=
    fun ℓ => ftBlockLayerNat s k hk ℓ.1
  have hmaj_sched : ∀ r : ℕ, r < 7 * s →
      ∃ hr : (2 * k + 4) + r < D,
        blockLayers ⟨(2 * k + 4) + r, hr⟩ =
          maj3TreeLayer (2 ^ ftBlockExp s k) s (localLeaderWire s k)
            (injective_localLeaderWire s k) r := by
    intro r hr
    refine ⟨by omega, ?_⟩
    dsimp only [blockLayers]
    unfold ftBlockLayerNat
    have h1 : ¬ ((2 * k + 4) + r ≤ k) := by omega
    have h2 : ¬ ((2 * k + 4) + r = k + 1) := by omega
    have h3 : ¬ ((2 * k + 4) + r ≤ 2 * k + 2) := by omega
    have h4 : ¬ ((2 * k + 4) + r = 2 * k + 3) := by omega
    have h5 : (2 * k + 4) + r < 2 * k + 4 + 7 * s := by omega
    have hsub : (2 * k + 4) + r - (2 * k + 4) = r := by omega
    simp [h1, h2, h3, h4, h5, hsub]
  rcases abnCircuitRangeApply_maj3Tree (layers := blockLayers) (t₀ := 2 * k + 4)
    (injective_localLeaderWire s k) hmaj_sched (applyRepCopyBits s k x) with
    ⟨y, hy_eq, hy_out, hy_root⟩
  rw [show abnCircuitRangeApply (fun ℓ : Fin D => ftBlockLayerNat s k hk ℓ.1)
      (2 * k + 4) (7 * s) (abnBasisKet (applyRepCopyBits s k x)) = abnBasisKet y from hy_eq]
  have hadd2 : (2 * k + 4) + 7 * s = 2 * k + 4 + 7 * s := by omega
  rw [hadd2, abnCircuitRangeApply_eq_self_of_all_U_eq_one _ (2 * k + 4 + 7 * s)
    (D - (2 * k + 4 + 7 * s))
    (fun r hr => ftBlockLayerNat_tail_U_eq_one s k hk (by dsimp; omega))]
  refine ⟨y, rfl, ?_, ?_⟩
  · unfold localAccWire
    rw [hy_root]
    congr 1
    funext a
    exact applyRepCopyBits_of_ne_repWire s k x (localLeaderWire_ne_localRepWire s k a)
  · intro a
    rw [hy_out (localRepWire s k a)
      (fun a' => (localLeaderWire_ne_localRepWire s k a' a).symm),
      applyRepCopyBits_localRepWire]

/-- Single-block coherent decoding of `localShorEncodedVec s k z` (`|±_L(z)⟩ ⊗ |0⟩_{anc}`). -/
theorem ftBlock_suffix_decode {D s k : ℕ} (hk : 1 ≤ k)
    (hDepth : 2 * k + 4 + 7 * s ≤ D) (z : Fin 2) :
    ∃ y : ABNOut (2 ^ ftBlockExp s k),
      abnCircuitRangeApply (fun ℓ : Fin D => ftBlockLayerNat s k hk ℓ.1)
          (k + 2) (D - (k + 2)) (localShorEncodedVec s k z) =
        abnBasisKet y ∧
      y (localAccWire s k) = z ∧
      (∀ a : Fin (3 ^ s), y (localRepWire s k a) = z) := by
  have hsplit : D - (k + 2) = (k + 1) + (D - (2 * k + 3)) := by omega
  rw [hsplit, abnCircuitRangeApply_add]
  have hshor : localShorEncodedVec s k z =
      (fun x => ∏ sr : Fin (2 ^ (ftBlockExp s k - k)),
        (if h : sr.1 < 3 ^ s then
          ghzPhaseVec k ((fun _ : Fin (3 ^ s) => z) ⟨sr.1, h⟩)
        else outKet 0) (blockSlice (hk_le_ftBlockExp s k) x sr)) := by
    funext x
    unfold localShorEncodedVec
    refine Finset.prod_congr rfl fun sr _ => ?_
    by_cases h : sr.1 < 3 ^ s <;> simp [h]
  rw [hshor, ftBlock_uncomp_stage hk (by omega) (fun _ : Fin (3 ^ s) => z)]
  have hadd : (k + 2) + (k + 1) = 2 * k + 3 := by omega
  rw [hadd, ← abnBasisKet_eq_outKet]
  rcases ftBlock_copy_and_maj3_apply hk hDepth (leaderRowBits s k (fun _ => z)) with
    ⟨y, hy_eq, hy_acc, hy_rep⟩
  refine ⟨y, hy_eq, ?_, ?_⟩
  · rw [hy_acc]
    simp only [leaderRowBits_localLeaderWire, maj3Tree_const]
  · intro a
    rw [hy_rep a, leaderRowBits_localLeaderWire, leaderRowBits_localRepWire, add_zero]

/-- Full `R`-block coherent suffix decoding theorem: layers `(k + 2) .. D - 1` coherently decode
`⨂_{b : Fin R} |±_L(z_b)⟩_{ftDataWire b} ⊗ |0⟩_{anc}` to a pure computational basis state `|y⟩`
whose `ftAccWire b` and all `r = 3^s` `ftRepWire b a` equal `z b`. -/
theorem abnCircuitRangeApply_ftVerifierLayers_suffix {D s k : ℕ} (hk : 1 ≤ k)
    (hqD : ftBlockExp s k ≤ D) (hDepth : 2 * k + 4 + 7 * s ≤ D)
    (z : Fin (2 ^ (D - ftBlockExp s k)) → Fin 2) :
    ∃ y : ABNOut (2 ^ D),
      abnCircuitRangeApply (ftVerifierLayers D s k hk hqD)
          (k + 2) (D - (k + 2))
          (embedBlockProductState (ftDataWire hqD)
            (fun b => cssLogicalPhase (shorCSSCode s k) (z b))) =
        abnBasisKet y ∧
      (∀ b : Fin (2 ^ (D - ftBlockExp s k)), y (ftAccWire hqD b) = z b) ∧
      (∀ (b : Fin (2 ^ (D - ftBlockExp s k))) (a : Fin (3 ^ s)),
        y (ftRepWire hqD b a) = z b) := by
  rw [embedBlockProductState_shorCSSCode_eq_prod hqD z]
  unfold ftVerifierLayers
  rw [abnCircuitRangeApply_tileBlocks_prod hqD]
  choose y_blk hy_eq hy_acc hy_rep using
    fun b : Fin (2 ^ (D - ftBlockExp s k)) => ftBlock_suffix_decode (D := D) (s := s) hk hDepth (z b)
  let y : ABNOut (2 ^ D) := (outBlockEquiv hqD).symm y_blk
  have hy_slice : ∀ b : Fin (2 ^ (D - ftBlockExp s k)), blockSlice hqD y b = y_blk b :=
    fun b => congrFun ((outBlockEquiv hqD).apply_symm_apply y_blk) b
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [abnBasisKet_eq_outKet, outKet_eq_prod_blockSlice hqD y]
    funext x
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [hy_eq b, hy_slice b, abnBasisKet_eq_outKet]
  · intro b
    have hs := congrFun (hy_slice b) (localAccWire s k)
    dsimp [blockSlice, ftAccWire] at hs ⊢
    exact hs.trans (hy_acc b)
  · intro b a
    have hs := congrFun (hy_slice b) (localRepWire s k a)
    dsimp [blockSlice, ftRepWire] at hs ⊢
    exact hs.trans (hy_rep b a)

end

end TruthMines.Results.FaultTolerantVerifierBarrier
