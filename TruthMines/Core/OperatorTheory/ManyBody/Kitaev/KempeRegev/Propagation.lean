/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.Verifier

/-!
# Unguarded three-local verifier propagation

The Kempe–Regev propagation from a single physical clock bit and the
existing supported gate agrees with guarded propagation between legal
words. Its full-register hopping is a partial isometry before adding
the adjoint, giving the computable form bound used in soundness.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Matrix Kronecker BigOperators ComplexOrder

namespace TruthMines.Core.OperatorTheory.ManyBody.Kitaev.KempeRegev

noncomputable section

variable {T : ℕ}

-- If a loose gate actually connects two legal words, its input was guarded.
private theorem unguarded_raise_legal (k : Fin T) (t : Fin (T + 1))
    (hlo : unary t k = 0) (hleg : IsLegal (raise k (unary t))) :
    t = k.castSucc ∧ raise k (unary t) = unary k.succ := by
  obtain ⟨u, hu⟩ := hleg
  have htk : t.val ≤ k.val := by
    by_contra h
    have ht : k.val < t.val := Nat.lt_of_not_ge h
    simp [unary, ht] at hlo
  have hku : k.val < u.val := by
    have hh := congrFun hu k
    rw [raise, Function.update_self] at hh
    by_contra h
    simp [unary, h] at hh
  have no_other (j : Fin T) (hj : t.val ≤ j.val) (hju : j.val < u.val) :
      j = k := by
    by_contra hn
    have he := congrFun hu j
    rw [raise, Function.update_of_ne hn] at he
    have hno : ¬ j.val < t.val := Nat.not_lt.mpr hj
    simp [unary, hno, hju] at he
  let j : Fin T := ⟨t.val, htk.trans_lt k.isLt⟩
  have hj : j = k := no_other j (by exact le_rfl) (by dsimp [j]; omega)
  have hk : j.val = k.val := congrArg (fun i : Fin T => i.val) hj
  have ht : t = k.castSucc := Fin.ext hk
  exact ⟨ht, by rw [ht, raise_unary]⟩

-- The finite two-bit selectors in the original three-local construction.
/-- Lower endpoint: a zero at the updated bit, preceded by a one when that site exists. -/
def lowerClockPair (k : Fin T) (x : Clock T) : Prop :=
  x k = 0 ∧ ∀ hk : 0 < k.val, x ⟨k.val - 1, by omega⟩ = 1

/-- Upper endpoint: a one at the updated bit, followed by a zero when that site exists. -/
def upperClockPair (k : Fin T) (x : Clock T) : Prop :=
  x k = 1 ∧ ∀ hk : k.val + 1 < T, x ⟨k.val + 1, hk⟩ = 0

/-- A physical site is zero precisely at or beyond the unary prefix length. -/
theorem unary_bit_zero (t : Fin (T + 1)) (j : Fin T) :
    unary t j = 0 ↔ t.val ≤ j.val := by
  by_cases h : j.val < t.val
  · simp [unary, h, Nat.not_le.mpr h]
  · simp [unary, h, Nat.le_of_not_gt h]

/-- A physical site is one precisely inside the unary prefix. -/
theorem unary_bit_one (t : Fin (T + 1)) (j : Fin T) :
    unary t j = 1 ↔ j.val < t.val := by
  by_cases h : j.val < t.val <;> simp [unary, h]

private theorem lowerClockPair_unary (k : Fin T) (t : Fin (T + 1)) :
    lowerClockPair k (unary t) ↔ t = k.castSucc := by
  constructor
  · rintro ⟨h0, hprev⟩
    have ht := (unary_bit_zero t k).1 h0
    apply Fin.ext
    change t.val = k.val
    by_cases hk : 0 < k.val
    · have hp := (unary_bit_one t _).1 (hprev hk)
      change k.val - 1 < t.val at hp
      omega
    · omega
  · rintro rfl
    refine ⟨(unary_bit_zero _ _).2 le_rfl, ?_⟩
    intro hk
    apply (unary_bit_one _ _).2
    change k.val - 1 < k.val
    omega

private theorem upperClockPair_unary (k : Fin T) (t : Fin (T + 1)) :
    upperClockPair k (unary t) ↔ t = k.succ := by
  constructor
  · rintro ⟨h1, hnext⟩
    have ht := (unary_bit_one t k).1 h1
    apply Fin.ext
    change t.val = k.val + 1
    by_cases hk : k.val + 1 < T
    · have hp := (unary_bit_zero t _).1 (hnext hk)
      change t.val ≤ k.val + 1 at hp
      omega
    · have hh := t.isLt
      omega
  · rintro rfl
    refine ⟨(unary_bit_one _ _).2 (Nat.lt_succ_self _), ?_⟩
    intro hk
    exact (unary_bit_zero _ _).2 le_rfl

-- Implement the unguarded clock ladder through the actual one-site lift.
/-- The one-bit raising matrix on the actual singleton clock subsystem. -/
def localLadder (k : Fin T) : Op (On ({k} : Finset (Fin T))) :=
  fun x y => if x ⟨k, mem_singleton_self k⟩ = 1 ∧ y ⟨k, mem_singleton_self k⟩ = 0
    then 1 else 0

private def clockLadder (k : Fin T) : Op (Clock T) := lift {k} (localLadder k)

private theorem clockLadder_apply (k : Fin T) (x y : Clock T) :
    clockLadder k x y = if y k = 0 ∧ x = raise k y then 1 else 0 := by
  classical
  rw [clockLadder, lift, inflate_apply]
  let S : Finset (Fin T) := {k}
  change (if (splitSites S x).2 = (splitSites S y).2 then
    if x k = 1 ∧ y k = 0 then 1 else 0 else 0) = _
  have hne (j : {j // j ∉ S}) : j.val ≠ k :=
    fun he => j.property (mem_singleton.mpr he)
  have hxy_iff : x = raise k y ↔ (splitSites S x).2 = (splitSites S y).2 ∧ x k = 1 := by
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · funext j
        change x j.val = y j.val
        rw [hx, raise, Function.update_of_ne (hne j)]
      · rw [hx, raise, Function.update_self]
    · rintro ⟨ho, hbit⟩
      funext j
      by_cases hj : j = k
      · subst j
        rw [raise, Function.update_self, hbit]
      · rw [raise, Function.update_of_ne hj]
        have hn : j ∉ S := fun h => hj (mem_singleton.mp h)
        exact congrFun ho ⟨j, hn⟩
  by_cases hc : (splitSites S x).2 = (splitSites S y).2
  · simp [hxy_iff, hc, and_comm]
  · simp [hxy_iff, hc]

/-- The Hermitian two-way hopping term on one clock bit and the gate's data support. -/
def unguardedHop {n : ℕ} (k : Fin T) (g : Gate n) : Op (Basis T n) :=
  let A := localLadder k ⊗ₖ g.matrix.val
  liftPair {k} g.sites ((-(1 / 2) : ℂ) • (A + Aᴴ))

theorem unguardedHop_local {n : ℕ} (k : Fin T) (g : Gate n) : IsLocal 3 (unguardedHop k g) := by
  refine ⟨{k}, g.sites, _, ?_, rfl⟩
  have hg := g.card_le
  simp only [card_singleton]
  omega

theorem unguardedHop_hermitian {n : ℕ} (k : Fin T) (g : Gate n) :
    (unguardedHop k g).IsHermitian := by
  let A := localLadder k ⊗ₖ g.matrix.val
  let c : ℂ := -(1 / 2)
  let B := c • (A + Aᴴ)
  have hc : star c = c := by
    have hz : c = ((-(1 / 2) : ℝ) : ℂ) := by
      dsimp [c]
      norm_num
    rw [hz, Complex.star_def, Complex.conj_ofReal]
  have hB : Bᴴ = B := by
    change (c • (A + Aᴴ))ᴴ = c • (A + Aᴴ)
    rw [Matrix.conjTranspose_smul, hc, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm Aᴴ A]
  change (inflate (splitPair {k} g.sites) B)ᴴ = inflate (splitPair {k} g.sites) B
  rw [inflate_adjoint, hB]

private theorem physical_ladder_legal_entry (k : Fin T) (t s : Fin (T + 1)) :
    clockLadder k (unary t) (unary s) =
      if t = k.succ ∧ s = k.castSucc then 1 else 0 := by
  rw [clockLadder_apply]
  have h : unary s k = 0 ∧ unary t = raise k (unary s) ↔ t = k.succ ∧ s = k.castSucc := by
    constructor
    · rintro ⟨h0, ht⟩
      have hs := unguarded_raise_legal k s h0 ⟨t, ht.symm⟩
      exact ⟨unary_injective T (ht.trans hs.2), hs.1⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨(unary_bit_zero _ _).2 le_rfl, (raise_unary k).symm⟩
  simp only [h]

private theorem lift_inflate_add {α β γ : Type*} [DecidableEq γ]
    (e : α ≃ β × γ) (A B : Op β) : inflate e (A + B) = inflate e A + inflate e B := by
  ext x y
  simp only [inflate_apply, Matrix.add_apply]
  split <;> simp_all

private theorem unguardedHop_eq {n : ℕ} (k : Fin T) (g : Gate n) :
    unguardedHop k g = (-(1 / 2) : ℂ) •
      (clockLadder k ⊗ₖ g.onRegister + (clockLadder k ⊗ₖ g.onRegister)ᴴ) := by
  let A := localLadder k ⊗ₖ g.matrix.val
  change inflate (splitPair {k} g.sites) ((-(1 / 2) : ℂ) • (A + Aᴴ)) = _
  rw [inflate_smul, lift_inflate_add, ← inflate_adjoint]
  have hl : inflate (splitPair {k} g.sites) A = clockLadder k ⊗ₖ g.onRegister :=
    liftPair_kronecker {k} g.sites (localLadder k) g.matrix.val
  rw [hl]

private theorem unguardedHop_legal_entry {n : ℕ} (g : Gate n) (k : Fin T)
    (t s : Fin (T + 1)) (x y : Data n) :
    unguardedHop k g (unary t, x) (unary s, y) =
      (-(1 / 2) : ℂ) * ((if t = k.succ ∧ s = k.castSucc then g.onRegister x y else 0) +
        (if s = k.succ ∧ t = k.castSucc then (g.onRegister)ᴴ x y else 0)) := by
  rw [unguardedHop_eq, TruthMines.Core.LinearAlgebra.kronecker_conjTranspose]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.kronecker_apply,
    Matrix.conjTranspose_apply, physical_ladder_legal_entry, ite_mul, one_mul, zero_mul]
  by_cases h : s = k.succ ∧ t = k.castSucc <;> simp [h]

-- The five-local Gram matrix may be compressed by compressing its genuine
-- columns first; no legal-to-illegal assumption about the 3-local matrix is used.
private def legalColumn {n : ℕ} (G : Circuit T n) (k : Fin T) (t : Fin (T + 1)) :
    Op (Data n) :=
  (if t = k.castSucc then 1 else 0) - (if t = k.succ then (G k).onRegisterᴴ else 0)

private theorem guarded_difference_legal_column {n : ℕ} (G : Circuit T n) (k : Fin T)
    (t : Fin (T + 1)) (c : Clock T) (x y : Data n) :
    propagationDifference G k (c, x) (unary t, y) =
      if c = unary k.castSucc then legalColumn G k t x y else 0 := by
  classical
  by_cases hc : c = unary k.castSucc
  · subst c
    have hg : LowerGuard k (unary k.castSucc) := (lowerGuard_unary k _).2 rfl
    have hl : unary k.castSucc = unary t ↔ t = k.castSucc :=
      ⟨fun h => (unary_injective T h).symm, fun h => by rw [h]⟩
    have hu : unary t = unary k.succ ↔ t = k.succ := (unary_injective T).eq_iff
    have hn : k.castSucc ≠ k.succ := by
      intro he
      have hv := congrArg Fin.val he
      change k.val = k.val + 1 at hv
      omega
    have hh : unary k.castSucc ≠ unary k.succ := fun e => hn (unary_injective T e)
    by_cases h₁ : t = k.castSucc <;> by_cases h₂ : t = k.succ <;>
      simp [propagationDifference, lowerProjector, pullTransition,
        hg, h₁, h₂, hl, hu, raise_unary, legalColumn, hn, Ne.symm hn, hh]
  · by_cases hg : LowerGuard k c
    · have hl : c ≠ unary t := fun h => hc (by
        have hh : LowerGuard k (unary t) := h ▸ hg
        rw [h, (lowerGuard_unary k t).1 hh])
      have hu : unary t ≠ raise k c := fun h => hc (guarded_raise_unary k c hg t h.symm).2
      simp [propagationDifference, lowerProjector, pullTransition, hl, hu, hc]
    · simp [propagationDifference, lowerProjector, pullTransition, Matrix.diagonal_apply, hg, hc]

private theorem guarded_propagation_legal_entry {n : ℕ} (G : Circuit T n) (k : Fin T)
    (t s : Fin (T + 1)) (x y : Data n) :
    propagationTerm G k (unary t, x) (unary s, y) =
      (1 / 2 : ℂ) * ((legalColumn G k t)ᴴ * legalColumn G k s) x y := by
  classical
  simp only [propagationTerm, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, guarded_difference_legal_column]
  congr 1
  rw [sum_eq_single (unary k.castSucc)]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- The sum of the two diagonal endpoint selectors at a gate. -/
def propagationDiagonal (n : ℕ) (k : Fin T) : Op (Basis T n) := by
  classical
  exact Matrix.diagonal fun x =>
    (if lowerClockPair k x.1 then 1 else 0) + (if upperClockPair k x.1 then 1 else 0)

/-- The physical Kempe–Regev propagation term, before grouping its local summands. -/
def unguardedPropagation {n : ℕ} (G : Circuit T n) (k : Fin T) : Op (Basis T n) :=
  (1 / 2 : ℂ) • propagationDiagonal n k + unguardedHop k (G k)

/-- The guarded and unguarded propagation matrices agree on every pair of legal clock words. -/
theorem exact_legal_propagation_compression {n : ℕ} (G : Circuit T n) (k : Fin T)
    (t s : Fin (T + 1)) (x y : Data n) :
    unguardedPropagation G k (unary t, x) (unary s, y) = propagationTerm G k (unary t, x) (unary s, y) := by
  classical
  rw [guarded_propagation_legal_entry]
  simp only [unguardedPropagation, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, unguardedHop_legal_entry,
    propagationDiagonal, Matrix.diagonal_apply, Prod.mk.injEq, (unary_injective T).eq_iff,
    lowerClockPair_unary, upperClockPair_unary]
  have hne : k.castSucc ≠ k.succ := by
    intro he
    have hv := congrArg Fin.val he
    change k.val = k.val + 1 at hv
    omega
  have hu : (G k).onRegister * (G k).onRegisterᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Gate.onRegister_unitary (G k))
  by_cases ht₀ : t = k.castSucc <;> by_cases ht₁ : t = k.succ <;>
    by_cases hs₀ : s = k.castSucc <;> by_cases hs₁ : s = k.succ <;>
    simp [legalColumn, ht₀, ht₁, hs₀, hs₁, hne, Ne.symm hne, hu, Matrix.one_apply]
  all_goals by_cases hxy : x = y <;> simp [hxy]
  all_goals first | exact Ne.symm hs₀ | exact Ne.symm hs₁


/-- The computational-basis projection onto the coordinates satisfying a predicate. -/
def coordinateMask {ι : Type*} [DecidableEq ι] (P : ι → Prop) [DecidablePred P] : Op ι :=
  Matrix.diagonal fun i => if P i then 1 else 0

theorem coordinateMask_congr {ι : Type*} [DecidableEq ι]
    (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x ↔ Q x) :
    coordinateMask P = coordinateMask Q := by
  unfold coordinateMask
  apply congrArg Matrix.diagonal
  funext x
  by_cases hx : P x
  · simp [hx, (h x).1 hx]
  · have hy : ¬ Q x := fun hy => hx ((h x).2 hy)
    simp [hx, hy]

/-- The energy of a coordinate projector is the mass retained by it. -/
theorem energy_coordinateMask {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] (v : ι → ℂ) :
    energy (coordinateMask P) v = ∑ i, if P i then ‖v i‖ ^ 2 else 0 := by
  let d (i : ι) : ℝ := if P i then 1 else 0
  have hd : coordinateMask P = Matrix.diagonal fun i => (d i : ℂ) := by
    unfold coordinateMask
    congr 1
    funext i
    by_cases h : P i <;> simp [d, h]
  rw [hd, energy_real_diagonal]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : P i <;> simp [d, h]

private theorem coordinateMask_contract {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] (v : ι → ℂ) :
    vectorNormSq (coordinateMask P *ᵥ v) ≤ vectorNormSq v := by
  simp only [coordinateMask, vectorNormSq, Matrix.mulVec_diagonal]
  refine sum_le_sum fun i _ => ?_
  by_cases h : P i <;> simp [h]

private theorem localLadder_gram (k : Fin T) :
    (localLadder k)ᴴ * localLadder k =
      coordinateMask (fun x : On ({k} : Finset (Fin T)) => x ⟨k, mem_singleton_self k⟩ = 0) := by
  classical
  let i : {j // j ∈ ({k} : Finset (Fin T))} := ⟨k, mem_singleton_self k⟩
  have eqWord (x y : On ({k} : Finset (Fin T))) : x = y ↔ x i = y i := by
    refine ⟨fun h => congrFun h i, fun h => ?_⟩
    funext j
    have hj : j = i := Subtype.ext (mem_singleton.mp j.property)
    simpa only [hj] using h
  ext x y
  rw [Matrix.mul_apply, sum_eq_single (fun _ => (1 : Fin 2))]
  · by_cases hx : x i = 0 <;> by_cases hy : y i = 0 <;>
      simp [localLadder, Matrix.conjTranspose_apply, coordinateMask, Matrix.diagonal_apply,
        eqWord, hx, hy, i]
    exact Ne.symm hy
  · intro j _ hj
    have hj' : j i ≠ 1 := fun h => hj ((eqWord j (fun _ => 1)).2 h)
    simp [localLadder, Matrix.conjTranspose_apply, show j ⟨k, mem_singleton_self k⟩ ≠ 1 from hj']
  · simp

private theorem clockLadder_gram (k : Fin T) :
    (clockLadder k)ᴴ * clockLadder k = coordinateMask (fun x : Clock T => x k = 0) := by
  rw [clockLadder, lift, inflate_adjoint, ← inflate_mul, localLadder_gram]
  change inflate (splitSites {k}) (Matrix.diagonal _) = Matrix.diagonal _
  rw [inflate_diagonal]
  rfl

private theorem clockMask_tensor_identity (k : Fin T) (n : ℕ) :
    coordinateMask (fun x : Clock T => x k = 0) ⊗ₖ (1 : Op (Data n)) =
      coordinateMask (fun p : Basis T n => p.1 k = 0) := by
  ext ⟨x,u⟩ ⟨y,v⟩
  simp only [coordinateMask, Matrix.kronecker_apply, Matrix.diagonal_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hxy : x = y <;> by_cases huv : u = v <;> simp [hxy, huv]

private theorem unguardedTensor_contract {n : ℕ} (k : Fin T) (g : Gate n) (v : Basis T n → ℂ) :
    vectorNormSq ((clockLadder k ⊗ₖ g.onRegister) *ᵥ v) ≤ vectorNormSq v := by
  have hu : g.onRegisterᴴ * g.onRegister = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Gate.onRegister_unitary g)
  rw [← energy_gram, TruthMines.Core.LinearAlgebra.kronecker_conjTranspose,
    TruthMines.Core.LinearAlgebra.kronecker_mul_kronecker, clockLadder_gram, hu, clockMask_tensor_identity,
    energy_coordinateMask]
  exact sum_le_sum fun i _ => by split <;> simp

/-- The Euclidean norm of a finite complex amplitude vector. -/
def amplitude {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  Real.sqrt (vectorNormSq v)

theorem amplitude_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    amplitude v ^ 2 = vectorNormSq v :=
  Real.sq_sqrt (vectorNormSq_nonneg v)

private theorem overlap_bound {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    ‖overlap v w‖ ≤ amplitude v * amplitude w := by
  simp only [amplitude, overlap_eq_inner, vectorNormSq_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm _ _

private theorem norm_overlap_comm {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    ‖overlap v w‖ = ‖overlap w v‖ := by
  have h : star (overlap v w) = overlap w v := by
    simp only [overlap, dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
  rw [← h, norm_star]

/-- A coefficient bounding every matrix element between two amplitude vectors in Euclidean norms. -/
def FormBound {ι : Type*} [Fintype ι] (A : Op ι) (r : ℝ) : Prop :=
  ∀ v w : ι → ℂ, ‖overlap v (A *ᵥ w)‖ ≤ r * (amplitude v * amplitude w)

private theorem contract_formBound {ι : Type*} [Fintype ι] (A : Op ι)
    (h : ∀ v, vectorNormSq (A *ᵥ v) ≤ vectorNormSq v) : FormBound A 1 := by
  intro v w
  rw [one_mul]
  exact (overlap_bound v _).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h w)) (Real.sqrt_nonneg _))

private theorem formBound_adjoint {ι : Type*} [Fintype ι] {A : Op ι} {r : ℝ}
    (h : FormBound A r) : FormBound Aᴴ r := by
  intro v w
  rw [← overlap_mulVec_left, norm_overlap_comm, mul_comm (amplitude v)]
  exact h w v

private theorem formBound_add {ι : Type*} [Fintype ι] {A B : Op ι} {r s : ℝ}
    (ha : FormBound A r) (hb : FormBound B s) : FormBound (A + B) (r + s) := by
  intro v w
  rw [Matrix.add_mulVec]
  have hsum : overlap v (A *ᵥ w + B *ᵥ w) = overlap v (A *ᵥ w) + overlap v (B *ᵥ w) := by
    simp [overlap, dotProduct, mul_add, sum_add_distrib]
  rw [hsum, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha v w) (hb v w))

private theorem formBound_scale {ι : Type*} [Fintype ι] {A : Op ι} {r : ℝ}
    (ha : FormBound A r) (z : ℂ) : FormBound (z • A) (‖z‖ * r) := by
  intro v w
  rw [Matrix.smul_mulVec, overlap_smul_right, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha v w) (norm_nonneg z)

private theorem formBound_coordinateMask {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] : FormBound (coordinateMask P) 1 :=
  contract_formBound _ (coordinateMask_contract P)

private theorem unguardedHop_formBound {n : ℕ} (k : Fin T) (g : Gate n) :
    FormBound (unguardedHop k g) 1 := by
  let A := clockLadder k ⊗ₖ g.onRegister
  have hA : FormBound A 1 := contract_formBound _ (unguardedTensor_contract k g)
  have h := formBound_scale (formBound_add hA (formBound_adjoint hA)) (-(1 / 2) : ℂ)
  rw [show ‖(-(1 / 2) : ℂ)‖ * (1 + 1) = 1 by simp; norm_num] at h
  simpa only [unguardedHop_eq] using h


private theorem formBound_sum {ι σ : Type*} [Fintype ι] (S : Finset σ)
    (A : σ → Op ι) (r : σ → ℝ) (h : ∀ j ∈ S, FormBound (A j) (r j)) :
    FormBound (∑ j ∈ S, A j) (∑ j ∈ S, r j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro v w
    simp [overlap]
  | @insert j S hnot ih =>
    simp only [sum_insert hnot]
    exact formBound_add (h j (mem_insert_self _ _)) (ih fun k hk => h k (mem_insert_of_mem hk))

private theorem propagationDiagonal_formBound {n : ℕ} (k : Fin T) : FormBound (propagationDiagonal n k) 2 := by
  classical
  let L (x : Basis T n) : Prop := lowerClockPair k x.1
  let R (x : Basis T n) : Prop := upperClockPair k x.1
  have hd : propagationDiagonal n k = coordinateMask L + coordinateMask R := by
    ext x y
    by_cases h : x = y <;> simp [propagationDiagonal, coordinateMask, L, R, h]
  rw [hd, show (2 : ℝ) = 1 + 1 by norm_num]
  exact formBound_add (formBound_coordinateMask L) (formBound_coordinateMask R)

private theorem unguardedPropagation_formBound {n : ℕ} (G : Circuit T n) (k : Fin T) :
    FormBound (unguardedPropagation G k) 2 := by
  have h := formBound_add (formBound_scale (propagationDiagonal_formBound (n := n) k) (1 / 2 : ℂ))
    (unguardedHop_formBound k (G k))
  rw [show ‖(1 / 2 : ℂ)‖ * 2 + 1 = 2 by simp; norm_num] at h
  exact h

/-- The input, unguarded propagation, and output parts, without the clock penalty. -/
def computationalThree {n : ℕ} (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) : Op (Basis T n) :=
  (∑ j : {j // j ∈ ancilla}, inputPenalty hT j.val) +
    ((∑ k : Fin T, unguardedPropagation G k) + readoutPenalty hT out)

/-- A gate-count and ancilla-count bound on the computational part's bilinear form norm. -/
def computationalBudget {n : ℕ} (T : ℕ) (ancilla : Finset (Fin n)) : ℝ :=
  (ancilla.card : ℝ) + 2 * (T : ℝ) + 1

/-- The physical computational part satisfies its size-dependent bilinear bound. -/
theorem computationalThree_formBound {n : ℕ} (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) :
    FormBound (computationalThree hT G ancilla out) (computationalBudget T ancilla) := by
  classical
  have hi := formBound_sum (univ : Finset {j // j ∈ ancilla})
    (fun j => inputPenalty hT j.val) (fun _ => (1 : ℝ))
    (fun j _ => formBound_coordinateMask (fun p : Basis T n => p.1 ⟨0, hT⟩ = 0 ∧ p.2 j.val = 1))
  have hp := formBound_sum (univ : Finset (Fin T)) (unguardedPropagation G) (fun _ => (2 : ℝ))
    (fun k _ => unguardedPropagation_formBound G k)
  have ho : FormBound (readoutPenalty hT out) 1 :=
    formBound_coordinateMask (fun p : Basis T n => p.1 (lastClockBit hT) = 1 ∧ p.2 out = 0)
  simpa [computationalThree, computationalBudget, nsmul_eq_mul, add_assoc, mul_comm] using
    formBound_add hi (formBound_add hp ho)

end

end TruthMines.Core.OperatorTheory.ManyBody.Kitaev.KempeRegev
