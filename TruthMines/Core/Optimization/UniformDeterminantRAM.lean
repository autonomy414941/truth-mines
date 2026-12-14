-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
-- lean/OAI/Optimization/LinearProgramming/{RAM/UniformFootprint,Compression/UniformIndex,
-- Compression/ProjectionCramer,Compression/RationalMinorSize,Compression/Elimination,
-- Compression/DetCircuit,Compression/DetRamBits,Compression/UniformBirdStage,
-- Compression/UniformBirdIterations,Compression/UniformDet,Compression/UniformBirdCellData,
-- Compression/UniformBirdFinish,Compression/UniformBirdTerm,Compression/UniformBirdScan,
-- Compression/UniformBirdCell,Compression/UniformDetFrame,Compression/UniformBirdInput}.lean)
-- under the Apache License 2.0 (see TruthMines/Core/LICENSE-APACHE and TruthMines/Core/NOTICE).

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs
public import TruthMines.Core.Optimization.StructuredRAMCompiler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Ordered-Field Division-Free Bird Determinant RAM Engine and Rational Minor Bit Bounds

Provides the dimension-independent `OrderedFieldRAM` bytecode engine for division-free determinant
evaluation via Bird's recurrence together with Leibniz/Cramer integer height bounds, rational minor
bit-length bounds, and end-to-end polynomial-step / polynomial-bit-size trace guarantees:

1. **Static Address-Register Write Footprints (`AddressWrites`, `Block.Eval.address_frame`,
   `Block.Eval.address_frame_of_list`)**: syntactic address-register frame verification for
   structured `Block` programs.
2. **Row-Major Uniform Matrix Addressing (`uniformMatrix`, `cellAddress`, `cellAddress_spec`)**:
   multiplication-free address computation `base + i * n + j` on the scalar/address RAM.
3. **Leibniz/Cramer Integer & Rational Minor Bit Bounds (`det_natAbs_le_factorial_mul_pow`,
   `cramer_reduced_height`, `exists_small_rat_of_tight_system`, `rational_det_bits`,
   `rational_minor_bits`, `abs_logb_rat_le_bits`, `birdRegister_bits`, `detRegisterBits`)**:
   bounds reduced rational numerators and denominators across every partial sum and stage of Bird's
   division-free determinant recurrence.
4. **Dimension-Independent Bird Determinant `Block` and Standalone `OrderedFieldRAM.Program`
   (`uniformBirdCell`, `uniformDetBlock`, `uniformDet_address_frame`, `birdInputBlock`,
   `uniformDetProgram`, `uniformDetProgram_orderedField`, `uniformDetProgram_rational`)**:
   one fixed finite `Program` computing `A.det` for every `n × n` matrix over every ordered field
   `K : Type` in `≤ polyBound 2050 7 n` steps while keeping every intermediate rational register
   within `polyBound 11 4 (totalBits (matrixEntries A))` bits.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Optimization

open scoped BigOperators Matrix
open OrderedFieldRAM StructuredRAM

namespace StructuredRAM

/-- Exact-cost counted loop invariant rule without preselected boundary states. -/
theorem Block.Eval.loop_invariant_exact {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {safe : Memory K → Prop} {c : Cond} {body : Block}
    (I : Nat → Memory K → Prop) (m : Memory K) (n cost : Nat)
    (hstart : I 0 m)
    (hbody : ∀ j < n, ∀ s, I j s → c.test s = true ∧
      ∃ t, Block.Eval safe body s cost t ∧ I (j + 1) t)
    (hstop : ∀ t, I n t → c.test t = false ∧ safe t) :
    ∃ t, Block.Eval safe (.loop c body) m (n * (cost + 2) + 1) t ∧ I n t := by
  induction n generalizing I m with
  | zero =>
    obtain ⟨test, hs⟩ := hstop m hstart
    exact ⟨m, by simpa using Block.Eval.loopFalse test hs, hstart⟩
  | succ n ih =>
    obtain ⟨test, t, first, ht⟩ := hbody 0 (Nat.zero_lt_succ _) m hstart
    obtain ⟨z, rest, hz⟩ := ih (fun j => I (j + 1)) t ht
      (fun j hj => hbody (j + 1) (Nat.succ_lt_succ hj)) hstop
    refine ⟨z, ?_, hz⟩
    rw [Nat.succ_mul]
    convert Block.Eval.loopTrue test first rest using 1
    omega

/-! The statically visible address-register writes of a structured RAM block. An indirect
address-bank store conservatively allows arbitrary register changes. -/


structure AddressWrites where
  indirect : Bool
  direct : Finset ℕ
  deriving DecidableEq

def AddressWrites.join (a b : AddressWrites) : AddressWrites :=
  ⟨a.indirect || b.indirect, a.direct ∪ b.direct⟩

def AddressWrites.Avoids (w : AddressWrites) (p : ℕ) : Prop := w.indirect = false ∧ p ∉ w.direct

private theorem avoids_join (a b : AddressWrites) (p : ℕ) :
    (a.join b).Avoids p ↔ a.Avoids p ∧ b.Avoids p := by
  simp [AddressWrites.join, AddressWrites.Avoids, and_assoc, and_left_comm]

def _root_.TruthMines.Core.Optimization.OrderedFieldRAM.Instr.addressWrites : Instr → AddressWrites
  | .addrConst d _ | .addrCopy d _ | .incr d _ | .decr d _ | .addrLoad d _ => ⟨false,{d}⟩
  | .addrStore _ _ => ⟨true,∅⟩
  | _ => ⟨false,∅⟩

def Block.addressWrites : Block → AddressWrites
  | .skip => ⟨false,∅⟩
  | .op i => i.addressWrites
  | .seq a b | .branch _ a b => a.addressWrites.join b.addressWrites
  | .loop _ a => a.addressWrites

private theorem instruction_address_frame {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (i : Instr) (s t : State K) (p : ℕ) (hi : i.addressWrites.Avoids p)
    (hr : execInstr i s = some t) : t.index p = s.index p := by
  cases i <;> simp [Instr.addressWrites, AddressWrites.Avoids] at hi
  all_goals simp only [execInstr] at hr
  all_goals try split at hr
  all_goals cases hr
  all_goals simp_all [State.putData, State.putIndex]

/-- An address outside the block's write footprint survives every terminating execution. -/
theorem Block.Eval.address_frame {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {safe : Memory K → Prop} {b : Block} {m t : Memory K} {k : ℕ}
    (run : Block.Eval safe b m k t) (p : ℕ) (h : b.addressWrites.Avoids p) : t.index p = m.index p := by
  induction run with
  | skip => rfl
  | op _ _ op => exact instruction_address_frame _ _ _ p h (op 0)
  | seq _ _ ia ib =>
    rcases (avoids_join _ _ _).mp h with ⟨ha,hb⟩
    exact (ib hb).trans (ia ha)
  | branchTrue _ _ ih => exact ih ((avoids_join _ _ _).mp h).1
  | branchFalse _ _ ih => exact ih ((avoids_join _ _ _).mp h).2
  | loopFalse => rfl
  | loopTrue _ _ _ ib il => exact (il h).trans (ib h)

/-- Keep the ordered list as well, so that a closed block's footprint can be checked by
kernel evaluation without deciding equality between quotient multisets. -/
def _root_.TruthMines.Core.Optimization.OrderedFieldRAM.Instr.directAddressList : Instr → List ℕ
  | .addrConst d _ | .addrCopy d _ | .incr d _ | .decr d _ | .addrLoad d _ => [d]
  | _ => []

def Block.directAddressList : Block → List ℕ
  | .skip => []
  | .op i => i.directAddressList
  | .seq a b | .branch _ a b => a.directAddressList ++ b.directAddressList
  | .loop _ a => a.directAddressList

theorem Block.directAddressList_toFinset (b : Block) : b.directAddressList.toFinset = b.addressWrites.direct := by
  induction b with
  | skip => rfl
  | op i => cases i <;> simp [directAddressList, Instr.directAddressList, addressWrites, Instr.addressWrites]
  | seq _ _ ha hb | branch _ _ _ ha hb => simp [directAddressList, addressWrites, AddressWrites.join, ha, hb]
  | loop _ _ h => exact h

/-- Check the finite write set with a boolean predicate chosen by the caller. -/
theorem Block.Eval.address_frame_of_list {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {safe : Memory K → Prop} {b : Block} {m t : Memory K} {k : ℕ}
    (run : Block.Eval safe b m k t) (f : ℕ → Bool) (hind : b.addressWrites.indirect = false)
    (hcheck : b.directAddressList.all f = true) (p : ℕ) (hp : f p = false) : t.index p = m.index p := by
  apply run.address_frame
  refine ⟨hind, ?_⟩
  intro hmem
  rw [← b.directAddressList_toFinset, List.mem_toFinset] at hmem
  have htrue := List.all_eq_true.mp hcheck p hmem
  simp_all

end StructuredRAM

namespace UniformDeterminant

/-- Public tape encoding of an `m × d` matrix `A` followed by an `m`-vector `b`. -/
def affineInput {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) : List K :=
  matrixEntries A ++ List.ofFn b

/-! Uniform row-major address arithmetic on the scalar/address RAM. Copies of an address
cost one instruction independent of its value. The loops count rows, columns and stride. -/



/-- Decode the scalar cells of a row-major square matrix. -/
def uniformMatrix {K : Type} (n base : ℕ) (m : Memory K) : Matrix (Fin n) (Fin n) K :=
  fun i j => m.data (base + i.val * n + j.val)

def bumpBy (dst ctr bound : ℕ) : Block :=
  .seq (.op (.addrConst ctr 0)) (.loop (.addrLT ctr bound)
    (.seq (.op (.incr dst dst)) (.op (.incr ctr ctr))))

private theorem bumpBy_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : (ℕ → K) → Prop) (m : Memory K) (hm : P m.data) (dst ctr bound : ℕ)
    (hdc : dst ≠ ctr) (hbd : bound ≠ dst) (hbc : bound ≠ ctr) :
    ∃ t, Block.Eval (fun s => P s.data) (bumpBy dst ctr bound) m (4*m.index bound+2) t ∧
      t.data = m.data ∧ (∀ p, p ≠ dst → p ≠ ctr → t.index p = m.index p) ∧
      t.index dst = m.index dst + m.index bound := by
  let I := fun k (s : Memory K) => s.data = m.data ∧ s.index ctr = k ∧
    s.index dst = m.index dst+k ∧ ∀ p, p ≠ dst → p ≠ ctr → s.index p = m.index p
  let start := m.putIndex ctr 0
  have hi : I 0 start := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp [start]
    · simp [start, hdc]
    · intro p _ hp
      simp [start, hp]
  have hb (k : ℕ) (hk : k < m.index bound) (s : Memory K) (ih : I k s) :
      (Cond.addrLT ctr bound).test s = true ∧
      ∃ t, Block.Eval (fun u => P u.data) (.seq (.op (.incr dst dst)) (.op (.incr ctr ctr)))
        s 2 t ∧ I (k+1) t := by
    obtain ⟨hsdata, hctr, hdst, hkeep⟩ := ih
    refine ⟨by simpa [Cond.test, hctr, hkeep bound hbd hbc], ?_⟩
    let u := s.putIndex dst (s.index dst+1)
    let t := u.putIndex ctr (u.index ctr+1)
    have hp : P s.data := hsdata ▸ hm
    refine ⟨t, .seq (Block.Eval.op_incr _ _ _ hp hp) (Block.Eval.op_incr _ _ _ hp hp), ?_⟩
    refine ⟨hsdata, ?_, ?_, ?_⟩
    · simp [t, u, Memory.putIndex, hdc.symm, hctr]
    · simp [t, u, Memory.putIndex, hdc, hdst, Nat.add_assoc]
    · intro p hp₁ hp₂
      simp [t, u, Memory.putIndex, hp₁, hp₂, hkeep p hp₁ hp₂]
  have halt (t : Memory K) (ht : I (m.index bound) t) :
      (Cond.addrLT ctr bound).test t = false ∧ P t.data := by
    exact ⟨by simp [Cond.test, ht.2.1, ht.2.2.2 bound hbd hbc], ht.1 ▸ hm⟩
  obtain ⟨t, hloop, ht⟩ := Block.Eval.loop_invariant_exact I start (m.index bound) 2 hi hb halt
  have hstart : Block.Eval (fun u => P u.data) (.op (.addrConst ctr 0)) m 1 start :=
    Block.Eval.op_addrConst m ctr 0 hm hm
  refine ⟨t, ?_, ht.1, ht.2.2.2, ht.2.2.1⟩
  simpa only [bumpBy, show 1+(m.index bound*(2+2)+1) = 4*m.index bound+2 by omega] using hstart.seq hloop

/-- The stride, row and column registers can coincide, but each survives both counters
and the destination register. The base is only read at initialization. -/
def CellScratchOK (dst outer inner n i j : ℕ) : Prop :=
  dst ≠ outer ∧ dst ≠ inner ∧ outer ≠ inner ∧
  ∀ p ∈ [n,i,j], p ≠ dst ∧ p ≠ outer ∧ p ≠ inner

/-- A fixed block for `base + i*n + j`. No multiplication instruction on addresses is needed. -/
def cellAddress (dst outer inner base n i j : ℕ) : Block :=
  .seq (.op (.addrCopy dst base)) (.seq (.op (.addrConst outer 0))
    (.seq (.loop (.addrLT outer i) (.seq (bumpBy dst inner n) (.op (.incr outer outer))))
      (bumpBy dst inner j)))

/-- Precise runtime and frame of row-major address computation. -/
theorem cellAddress_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : (ℕ → K) → Prop) (m : Memory K) (hm : P m.data) (dst outer inner base n i j : ℕ)
    (hs : CellScratchOK dst outer inner n i j) :
    ∃ t, Block.Eval (fun z => P z.data) (cellAddress dst outer inner base n i j)
      m (m.index i * (4*m.index n + 5) + 4*m.index j + 5) t ∧ t.data = m.data ∧
      (∀ p, p ≠ dst → p ≠ outer → p ≠ inner → t.index p = m.index p) ∧
      t.index dst = m.index base + m.index i*m.index n + m.index j := by
  obtain ⟨hdo,hdi,hoi,hregs⟩ := hs
  obtain ⟨hnd,hno,hni⟩ := hregs n (by simp)
  obtain ⟨hid,hio,hii⟩ := hregs i (by simp)
  obtain ⟨hjd,hjo,hji⟩ := hregs j (by simp)
  let u := m.putIndex dst (m.index base)
  let start := u.putIndex outer 0
  let I := fun k (s : Memory K) => s.data = m.data ∧ s.index outer = k ∧
    s.index dst = m.index base + k*m.index n ∧
    ∀ p, p ≠ dst → p ≠ outer → p ≠ inner → s.index p = m.index p
  have hi : I 0 start := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp [start]
    · simp [start, u, hdo]
    · intro p hd ho _
      simp [start, u, hd, ho]
  have hb (k : ℕ) (hk : k < m.index i) (s : Memory K) (ih : I k s) :
      (Cond.addrLT outer i).test s = true ∧ ∃ t,
        Block.Eval (fun z => P z.data) (.seq (bumpBy dst inner n) (.op (.incr outer outer)))
          s (4*m.index n+3) t ∧ I (k+1) t := by
    obtain ⟨hsdata, ho, hd, hkeep⟩ := ih
    refine ⟨by simpa [Cond.test, ho, hkeep i hid hio hii], ?_⟩
    obtain ⟨v, hv, hvdata, hvkeep, hvdst⟩ :=
      bumpBy_spec P s (hsdata ▸ hm) dst inner n hdi hnd hni
    let t := v.putIndex outer (v.index outer + 1)
    have he : Block.Eval (fun z => P z.data) (.op (.incr outer outer)) v 1 t :=
      Block.Eval.op_incr _ _ _ (hvdata ▸ hsdata ▸ hm) (hvdata ▸ hsdata ▸ hm)
    have hn := hkeep n hnd hno hni
    refine ⟨t, ?_, hvdata.trans hsdata, ?_, ?_, ?_⟩
    · simpa [hn, Nat.add_assoc] using hv.seq he
    · simp [t, Memory.putIndex, hvkeep outer hdo.symm hoi, ho]
    · simp [t, Memory.putIndex, hdo, hvdst, hd, hn, Nat.succ_mul, Nat.add_assoc]
    · intro p hp₁ hp₂ hp₃
      simp [t, Memory.putIndex, hp₂, hvkeep p hp₁ hp₃, hkeep p hp₁ hp₂ hp₃]
  have halt (t : Memory K) (ht : I (m.index i) t) :
      (Cond.addrLT outer i).test t = false ∧ P t.data := by
    exact ⟨by simp [Cond.test, ht.2.1, ht.2.2.2 i hid hio hii], ht.1 ▸ hm⟩
  obtain ⟨v, hver, hv⟩ := Block.Eval.loop_invariant_exact I start (m.index i) (4*m.index n+3) hi hb halt
  obtain ⟨w, hw, hwdata, hwkeep, hwdst⟩ := bumpBy_spec P v (hv.1 ▸ hm) dst inner j hdi hjd hji
  have he : Block.Eval (fun z => P z.data) (.op (.addrCopy dst base)) m 1 u :=
    Block.Eval.op_addrCopy _ _ _ hm hm
  have ho : Block.Eval (fun z => P z.data) (.op (.addrConst outer 0)) u 1 start :=
    Block.Eval.op_addrConst _ _ _ hm hm
  refine ⟨w, ?_, hwdata.trans hv.1, ?_, ?_⟩
  · have h := he.seq (ho.seq (hver.seq hw))
    rw [hv.2.2.2 j hjd hjo hji] at h
    unfold cellAddress
    convert h using 1
    ring
  · intro p h₁ h₂ h₃
    exact (hwkeep p h₁ h₃).trans (hv.2.2.2 p h₁ h₂ h₃)
  · rw [hwdst, hv.2.2.1, hv.2.2.2 j hjd hjo hji]

/-! Determinant and coordinate height bounds for an integral tight subsystem. -/



variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Leibniz expansion separates the dependence on dimension and entry height. -/
theorem det_natAbs_le_factorial_mul_pow (A : Matrix ι ι ℤ) {B : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ B) :
    A.det.natAbs ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  have term (σ : Equiv.Perm ι) :
      |Equiv.Perm.sign σ • ∏ i, A (σ i) i| ≤ (B : ℤ) ^ Fintype.card ι := by
    have hprod : |∏ i, A (σ i) i| ≤ (B : ℤ) ^ Fintype.card ι := by
      rw [Finset.abs_prod]
      calc
        ∏ i, |A (σ i) i| ≤ ∏ _i : ι, (B : ℤ) := by
          apply Finset.prod_le_prod₀
          · intro i _; exact abs_nonneg _
          · intro i _; simpa only [← Int.natCast_natAbs] using (Int.ofNat_le.mpr (hA (σ i) i))
        _ = _ := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simpa [h] using hprod
  have hdet : |A.det| ≤ ((Fintype.card ι).factorial : ℤ) * (B : ℤ) ^ Fintype.card ι := by
    rw [Matrix.det_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun σ _ => term σ).trans_eq
      (by simp [Fintype.card_perm])
  exact_mod_cast (show (A.det.natAbs : ℤ) ≤ _ from (Int.natCast_natAbs _).symm ▸ hdet)

/-- Cramer's rule gives quotients of integer determinants in every characteristic-zero field. -/
theorem cramer_coordinate {K : Type*} [Field K] [CharZero K] (A : Matrix ι ι ℤ)
    (b : ι → ℤ) (x : ι → K) (hdet : A.det ≠ 0)
    (hx : (A.map (fun z : ℤ => (z : K))) *ᵥ x = fun i => (b i : K)) (i : ι) :
    x i = (((A.updateCol i b).det : ℤ) : K) / (A.det : K) := by
  let M := A.map (fun z : ℤ => (z : K))
  have h : M.cramer (fun i => (b i : K)) = M.det • x := by
    rw [← hx, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hi := congrFun h i
  rw [Matrix.cramer_apply] at hi
  change (M.updateCol i (fun j => (b j : K))).det = M.det * x i at hi
  have hn : ((A.updateCol i b).det : K) = (M.updateCol i (fun j => (b j : K))).det := by
    rw [Int.cast_det, Matrix.map_updateCol]; rfl
  apply (eq_div_iff (Int.cast_ne_zero.mpr hdet)).2
  rw [hn, hi, Int.cast_det, mul_comm]

/-- Reducing an integer fraction weakly decreases the two magnitudes. -/
theorem reduced_fraction_height (n d : ℤ) (hd : d ≠ 0) :
    let q : ℚ := (n : ℚ) / (d : ℚ)
    q.num.natAbs ≤ n.natAbs ∧ q.den ≤ d.natAbs := by
  rw [← Rat.divInt_eq_div]
  constructor
  · obtain rfl | hn := eq_or_ne n 0
    · simp
    · exact Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd n hd))
  · apply Nat.le_of_dvd (Int.natAbs_pos.mpr hd)
    simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd n d))

/-- Each reduced coordinate of a nonsingular integral system has height at most
the factorial of the dimension times the entry bound to that dimension. -/
theorem cramer_reduced_height (A : Matrix ι ι ℤ) (b : ι → ℤ) {B : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ B) (hb : ∀ i, (b i).natAbs ≤ B)
    (hdet : A.det ≠ 0) (x : ι → ℚ)
    (hx : (A.map (fun z : ℤ => (z : ℚ))) *ᵥ x = fun i => (b i : ℚ)) (i : ι) :
    (x i).num.natAbs ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι ∧
    (x i).den ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [cramer_coordinate A b x hdet hx i]
  have hu : ∀ j k, ((A.updateCol i b) j k).natAbs ≤ B := by
    intro j k
    by_cases hk : k = i
    · subst k; simpa using hb j
    · simpa [Matrix.updateCol_ne hk] using hA j k
  exact ⟨(reduced_fraction_height _ _ hdet).1.trans (det_natAbs_le_factorial_mul_pow _ hu),
    (reduced_fraction_height _ _ hdet).2.trans (det_natAbs_le_factorial_mul_pow _ hA)⟩

/-- A whole rational row (including its constant coordinate) can be cleared at
once. Neither bound depends on how many other rows the system has. -/
theorem clear_bounded_row (v : ι → ℚ) {B : ℕ}
    (hn : ∀ i, (v i).num.natAbs ≤ B) (hd : ∀ i, (v i).den ≤ B) :
    ∃ (D : ℕ) (a : ι → ℤ), 0 < D ∧ D ≤ B ^ Fintype.card ι ∧
      ∀ i, (a i : ℚ) = (D : ℚ) * v i ∧ (a i).natAbs ≤ B ^ (Fintype.card ι + 1) := by
  let den := fun i => (v i).den
  let D := ∏ i, den i
  let e := fun i : ι => ∏ j ∈ Finset.univ.erase i, den j
  have he (i : ι) : e i * den i = D := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hD : D ≤ B ^ Fintype.card ι := by
    calc
      D ≤ ∏ _i : ι, B := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => hd i)
      _ = _ := by simp
  refine ⟨D, fun i => (e i : ℤ) * (v i).num,
    Finset.prod_pos (fun i _ => Rat.den_pos (v i)), hD, ?_⟩
  intro i
  constructor
  · rw [← he i, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    simp only [den, mul_assoc, Rat.den_mul_eq_num]
  · have hei : e i ≤ D := he i ▸ Nat.le_mul_of_pos_right (e i) (Rat.den_pos (v i))
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, pow_succ] using
      Nat.mul_le_mul (hei.trans hD) (hn i)

/-- A point over a characteristic-zero field cut out by a nonsingular bounded
integer subsystem is the image of a small rational point. -/
theorem exists_rat_of_tight_integer_system {K : Type*} [Field K] [CharZero K]
    (A : Matrix ι ι ℤ) (b : ι → ℤ) {B : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ B) (hb : ∀ i, (b i).natAbs ≤ B)
    (hdet : A.det ≠ 0) (x : ι → K)
    (hx : (A.map (fun z : ℤ => (z : K))) *ᵥ x = fun i => (b i : K)) :
    ∃ q : ι → ℚ, ∀ i, (q i : K) = x i ∧
      (q i).num.natAbs ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι ∧
      (q i).den ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  refine ⟨fun i => ((A.updateCol i b).det : ℚ) / (A.det : ℚ), ?_⟩
  intro i
  refine ⟨?_, ?_, ?_⟩
  · rw [cramer_coordinate A b x hdet hx i]; simp only [Rat.cast_div, Rat.cast_intCast]
  · apply (reduced_fraction_height _ _ hdet).1.trans
    apply det_natAbs_le_factorial_mul_pow
    intro j k
    by_cases hk : k = i
    · subst k; simpa using hb j
    · simpa [Matrix.updateCol_ne hk] using hA j k
  · exact (reduced_fraction_height _ _ hdet).2.trans (det_natAbs_le_factorial_mul_pow _ hA)

/-- For a square rational tight subsystem, rowwise clearing increases the integer
entry bound by a power depending only on the dimension. Every solution over a
characteristic-zero field is thus rational and has the stated reduced height. -/
theorem exists_small_rat_of_tight_system {K : Type*} [Field K] [CharZero K]
    (A : Matrix ι ι ℚ) (b : ι → ℚ) {B : ℕ}
    (hA : ∀ i j, (A i j).num.natAbs ≤ B ∧ (A i j).den ≤ B)
    (hb : ∀ i, (b i).num.natAbs ≤ B ∧ (b i).den ≤ B)
    (hdet : A.det ≠ 0) (x : ι → K)
    (hx : (A.map (fun z : ℚ => (z : K))) *ᵥ x = fun i => (b i : K)) :
    ∃ q : ι → ℚ, ∀ i, (q i : K) = x i ∧
      (q i).num.natAbs ≤ (Fintype.card ι).factorial *
        (B ^ (Fintype.card ι + 2)) ^ Fintype.card ι ∧
      (q i).den ≤ (Fintype.card ι).factorial *
        (B ^ (Fintype.card ι + 2)) ^ Fintype.card ι := by
  classical
  let row (i : ι) : Option ι → ℚ := fun j => j.elim (b i) (A i)
  have hrow (i : ι) (j : Option ι) :
      (row i j).num.natAbs ≤ B ∧ (row i j).den ≤ B := by
    cases j with
    | none => exact hb i
    | some k => exact hA i k
  choose D a hD _ hclear using fun i =>
    clear_bounded_row (row i) (fun j => (hrow i j).1) (fun j => (hrow i j).2)
  let C : Matrix ι ι ℤ := fun i j => a i (some j)
  let d : ι → ℤ := fun i => a i none
  have hcq (i j : ι) : (C i j : ℚ) = (D i : ℚ) * A i j := (hclear i (some j)).1
  have hdq (i : ι) : (d i : ℚ) = (D i : ℚ) * b i := (hclear i none).1
  have hcast : C.map (fun z : ℤ => (z : ℚ)) = Matrix.diagonal (fun i => (D i : ℚ)) * A := by
    ext i j; rw [Matrix.diagonal_mul]; exact hcq i j
  have hCdet : C.det ≠ 0 := by
    intro hz
    have hzq : (C.det : ℚ) = 0 := by exact_mod_cast hz
    rw [Int.cast_det, hcast, Matrix.det_mul, Matrix.det_diagonal] at hzq
    exact (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (hD i).ne')) hdet) hzq
  have hcK (i j : ι) : (C i j : K) = (D i : K) * (A i j : K) := by
    simpa only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] using congrArg (fun r : ℚ => (r : K)) (hcq i j)
  have hdK (i : ι) : (d i : K) = (D i : K) * (b i : K) := by
    simpa only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] using congrArg (fun r : ℚ => (r : K)) (hdq i)
  have hxC : (C.map (fun z : ℤ => (z : K))) *ᵥ x = (fun i => (d i : K)) := by
    ext i
    have hxi := congrFun hx i
    change (∑ j, (A i j : K) * x j) = (b i : K) at hxi
    change (∑ j, (C i j : K) * x j) = (d i : K)
    simp_rw [hcK, mul_assoc]
    rw [← Finset.mul_sum, hxi, hdK]
  apply exists_rat_of_tight_integer_system C d _ _ hCdet x hxC
  · intro i j
    simpa only [Fintype.card_option, Nat.add_assoc] using (hclear i (some j)).2
  · intro i
    simpa only [Fintype.card_option, Nat.add_assoc] using (hclear i none).2

/-- Clearing the multipliers and all rows on their support simultaneously produces
a bounded integer representative of the weighted row. The support type `κ` can
be much smaller than the family of constraints from which the rows were selected. -/
theorem clear_weighted_rows {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : κ → ℚ) (V : κ → ι → ℚ) {B : ℕ}
    (hw : ∀ k, (w k).num.natAbs ≤ B ∧ (w k).den ≤ B)
    (hV : ∀ k i, (V k i).num.natAbs ≤ B ∧ (V k i).den ≤ B) :
    ∃ (D : ℕ) (a : ι → ℤ), 0 < D ∧
      D ≤ (B ^ (Fintype.card κ * (Fintype.card ι + 1))) ^ 2 ∧
      ∀ i, (a i : ℚ) = (D : ℚ) * (∑ k, w k * V k i) ∧
        (a i).natAbs ≤ Fintype.card κ *
          (B ^ (Fintype.card κ * (Fintype.card ι + 1) + 1)) ^ 2 := by
  classical
  let v : κ × Option ι → ℚ := fun p => p.2.elim (w p.1) (V p.1)
  have h (p : κ × Option ι) : (v p).num.natAbs ≤ B ∧ (v p).den ≤ B := by
    obtain ⟨k, _ | i⟩ := p
    · exact hw k
    · exact hV k i
  obtain ⟨D, c, hD, hDB, hc⟩ := clear_bounded_row v (fun p => (h p).1) (fun p => (h p).2)
  simp only [Fintype.card_prod, Fintype.card_option] at hDB hc
  refine ⟨D ^ 2, fun i => ∑ k, c (k, none) * c (k, some i), pow_pos hD _,
    Nat.pow_le_pow_left hDB _, ?_⟩
  intro i
  constructor
  · push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [(hc (k, none)).1, (hc (k, some i)).1]
    change (D : ℚ) * w k * ((D : ℚ) * V k i) = (D : ℚ) ^ 2 * (w k * V k i)
    ring
  · apply (Int.natAbs_sum_le _ _).trans
    calc
      ∑ k, (c (k, none) * c (k, some i)).natAbs ≤
          ∑ _k : κ, (B ^ (Fintype.card κ * (Fintype.card ι + 1) + 1)) ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [Int.natAbs_mul, pow_two]
        exact Nat.mul_le_mul (hc (k, none)).2 (hc (k, some i)).2
      _ = _ := by simp

/-- The binary logarithm of the Cramer height for cleared rational rows is bounded
by a polynomial in the dimension and in the binary length of the coefficient bound. -/
theorem log2_le_of_cramer_height {h n B : ℕ}
    (hh : h ≤ n.factorial * (B ^ (n + 2)) ^ n) :
    h.log2 ≤ n * n + (B.log2 + 1) * (n + 2) * n := by
  have hf : n.factorial ≤ 2 ^ (n * n) := by
    rw [pow_mul]
    exact n.factorial_le_pow.trans (Nat.pow_le_pow_left n.lt_two_pow_self.le n)
  have hp : h ≤ 2 ^ (n * n + (B.log2 + 1) * (n + 2) * n) := by
    calc
      h ≤ n.factorial * (B ^ (n + 2)) ^ n := hh
      _ ≤ 2 ^ (n * n) * ((2 ^ (B.log2 + 1)) ^ (n + 2)) ^ n :=
        Nat.mul_le_mul hf (Nat.pow_le_pow_left (Nat.pow_le_pow_left B.lt_log2_self.le _) _)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, Nat.mul_assoc]
  obtain rfl | hz := eq_or_ne h 0
  · simp
  · exact Nat.le_of_lt_succ ((Nat.log2_lt hz).mpr (hp.trans_lt
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

/-- A common denominator makes all entries integral simultaneously. The bounds include
matrix sizes zero and one. -/
theorem exists_scaled_integer_matrix {n H : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hnum : ∀ i j, (A i j).num.natAbs ≤ H) (hden : ∀ i j, (A i j).den ≤ H) :
    ∃ (D : ℕ) (C : Matrix (Fin n) (Fin n) ℤ), 0 < D ∧ D ≤ H ^ (n ^ 2) ∧
      (∀ i j, (C i j : ℚ) = (D : ℚ) * A i j) ∧ ∀ i j, (C i j).natAbs ≤ H * D := by
  classical
  let D := ∏ i, ∏ j, (A i j).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (A i j).pos
  have hdvd (i j) : (A i j).den ∣ D :=
    (Finset.dvd_prod_of_mem (fun j => (A i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (A i j).den) (Finset.mem_univ i))
  have hD : D ≤ H ^ (n ^ 2) := calc
    D ≤ ∏ _i : Fin n, ∏ _j : Fin n, H :=
      Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun j _ => hden i j
    _ = _ := by simp [pow_two, pow_mul]
  let C : Matrix (Fin n) (Fin n) ℤ := fun i j => (A i j).num * (D / (A i j).den : ℕ)
  have hC : ∀ i j, (C i j).natAbs ≤ H * D := by
    intro i j
    simp only [C, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (hnum i j) (Nat.div_le_self _ _)
  have heq : C.map (fun z : ℤ => (z : ℚ)) = (D : ℚ) • A := by
    ext i j
    change (↑((A i j).num * ((D / (A i j).den : ℕ) : ℤ)) : ℚ) = (D : ℚ) * A i j
    push_cast
    change ((A i j).num : ℚ) * (↑(D / (A i j).den) : ℚ) = D * A i j
    have hprod : (↑(D / (A i j).den) : ℚ) * ((A i j).den : ℚ) = D := by
      exact_mod_cast Nat.div_mul_cancel (hdvd i j)
    calc
      _ = ((A i j).num / ((A i j).den : ℚ)) * (↑(D / (A i j).den) * (A i j).den) := by
        field_simp [Rat.den_nz]
      _ = _ := by rw [Rat.num_div_den, hprod, mul_comm]
  exact ⟨D, C, hDpos, hD, (fun i j => congrFun (congrFun heq i) j), hC⟩

/-- Clearing all input denominators bounds the reduced determinant, including singular matrices. -/
theorem rational_det_height {n H : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hnum : ∀ i j, (A i j).num.natAbs ≤ H) (hden : ∀ i j, (A i j).den ≤ H) :
    A.det.num.natAbs ≤ n.factorial * (H * H ^ (n ^ 2)) ^ n ∧
    A.det.den ≤ (H ^ (n ^ 2)) ^ n := by
  obtain ⟨D, C, hDpos, hD, hcast, hC⟩ := exists_scaled_integer_matrix A hnum hden
  have heq : C.map (fun z : ℤ => (z : ℚ)) = (D : ℚ) • A := Matrix.ext hcast
  have hq : A.det = ((C.det : ℤ) : ℚ) / ((D ^ n : ℕ) : ℤ) := by
    apply (eq_div_iff (by positivity)).2
    rw [Int.cast_det, heq, Matrix.det_smul, Fintype.card_fin, mul_comm]
    norm_cast
  have hred := reduced_fraction_height C.det (((D ^ n : ℕ) : ℤ)) (by positivity)
  have hred' : A.det.num.natAbs ≤ C.det.natAbs ∧ A.det.den ≤ D^n := by
    simpa only [← hq, Int.natAbs_natCast] using hred
  have hCdet := det_natAbs_le_factorial_mul_pow C hC
  rw [Fintype.card_fin] at hCdet
  exact ⟨hred'.1.trans (hCdet.trans (by gcongr)), hred'.2.trans (by gcongr)⟩

/-- A dyadic upper bound controls the integer binary logarithm, including zero. -/
theorem log2_le_of_le_two_pow {x k : ℕ} (h : x ≤ 2 ^ k) : x.log2 ≤ k := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  apply Nat.le_of_lt_succ ((Nat.log2_lt hx).2 ?_)
  rw [pow_succ]; have hp := Nat.two_pow_pos k; omega

/-- A dimension/entry-bit bound on a rational minor in the machine's actual encoding. -/
theorem rational_det_bits {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hbit : ∀ i j, ratBits (A i j) ≤ B) :
    ratBits A.det ≤ 3 + n^2 + B*n + 2*B*n^3 := by
  have height (i j : Fin n) : (A i j).num.natAbs ≤ 2 ^ B ∧ (A i j).den ≤ 2 ^ B := by
    have hb := hbit i j
    unfold ratBits at hb
    constructor
    · exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hnum, hden⟩ := rational_det_height A (fun i j => (height i j).1) (fun i j => (height i j).2)
  have hfac : n.factorial ≤ 2 ^ (n ^ 2) := calc
    n.factorial ≤ n ^ n := n.factorial_le_pow
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left n.lt_two_pow_self.le _
    _ = 2 ^ (n ^ 2) := by rw [← pow_mul, pow_two]
  have hn : A.det.num.natAbs ≤ 2 ^ (n^2 + (B+B*n^2)*n) := calc
    _ ≤ n.factorial * (2^B * (2^B)^(n^2))^n := hnum
    _ ≤ 2^(n^2) * (2^B * (2^B)^(n^2))^n := Nat.mul_le_mul_right _ hfac
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
  have hd : A.det.den ≤ 2 ^ (B*n^2*n) := by simpa only [← pow_mul] using hden
  unfold ratBits
  calc
    _ ≤ 3 + (n^2 + (B+B*n^2)*n) + B*n^2*n := by
      exact Nat.add_le_add (Nat.add_le_add_left (log2_le_of_le_two_pow hn) 3)
        (log2_le_of_le_two_pow hd)
    _ = _ := by ring

/-- The sum of binary lengths of the rational entries of an input matrix. -/
def matrixEncodingLength {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) : ℕ :=
  ∑ i, ∑ j, ratBits (A i j)

theorem matrix_entry_bits_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (i : Fin m) (j : Fin d) :
    ratBits (A i j) ≤ matrixEncodingLength A :=
  (Finset.single_le_sum (f := fun j => ratBits (A i j)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans
  (Finset.single_le_sum (f := fun i => ∑ j, ratBits (A i j)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i))

/-- The matrix bit count is precisely the contribution of the scalar matrix tape to the
public LP input layout. -/
theorem totalBits_affineInput {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    totalBits (affineInput A b) = matrixEncodingLength A + ∑ i, ratBits (b i) := by
  simp [totalBits, affineInput, matrixEntries, matrixEncodingLength, List.map_flatten,
    List.map_ofFn, List.sum_flatten, List.sum_ofFn, Function.comp_def]

/-- For every square minor, a fixed quartic in the length of the original matrix suffices. -/
theorem rational_minor_bits {m d k : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin d) :
    let L := matrixEncodingLength A
    ratBits (A.submatrix rows cols).det ≤ 3 + 2*L^2 + 2*L^4 := by
  classical
  let L := matrixEncodingLength A
  have hk : k ≤ L := by
    obtain rfl | hk := eq_or_ne k 0
    · exact Nat.zero_le _
    let c := cols ⟨0, Nat.pos_of_ne_zero hk⟩
    have hrow (i : Fin m) : 1 ≤ ∑ j, ratBits (A i j) :=
      (show 1 ≤ ratBits (A i c) by unfold ratBits; omega).trans
        (Finset.single_le_sum (f := fun j => ratBits (A i j)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ c))
    calc
      k ≤ m := by simpa using Fintype.card_le_of_injective rows rows.injective
      _ = ∑ _ : Fin m, 1 := by simp
      _ ≤ L := Finset.sum_le_sum fun i _ => hrow i
  calc
    _ ≤ 3 + k^2 + L*k + 2*L*k^3 := rational_det_bits _ (fun i j => matrix_entry_bits_le A (rows i) (cols j))
    _ ≤ 3 + L^2 + L*L + 2*L*L^3 := by gcongr
    _ = 3 + 2*L^2 + 2*L^4 := by ring

/-- The public RAM input and its polynomial convention bound any signed minor. -/
theorem rational_minor_bits_affineInput {m d k : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin d) :
    ratBits (A.submatrix rows cols).det ≤ polyBound 7 4 (totalBits (affineInput A b)) := by
  let L := totalBits (affineInput A b)
  have hL : matrixEncodingLength A ≤ L := by
    change _ ≤ totalBits (affineInput A b)
    rw [totalBits_affineInput]; exact Nat.le_add_right ..
  calc
    _ ≤ 3 + 2 * (matrixEncodingLength A)^2 + 2 * (matrixEncodingLength A)^4 :=
      rational_minor_bits A rows cols
    _ ≤ 3 + 2 * L^2 + 2 * L^4 := by gcongr
    _ ≤ 7 * (L + 1)^4 := by ring_nf; omega

/-- The absolute logarithm of a nonzero scalar is bounded by its own binary length. -/
theorem abs_logb_rat_le_bits {q : ℚ} (hq : q ≠ 0) :
    abs (Real.logb 2 (abs (q : ℝ))) ≤ (ratBits q : ℝ) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hnum : 0 < q.num.natAbs := Int.natAbs_pos.mpr (by simpa using hq)
  have hden := q.pos
  have log_bounds (z : ℕ) (hz : 0 < z) :
      0 ≤ Real.logb 2 (z : ℝ) ∧ Real.logb 2 (z : ℝ) ≤ (z.log2 : ℝ) + 1 := by
    refine ⟨Real.logb_nonneg hb (by exact_mod_cast hz), ?_⟩
    have h : (z : ℝ) ≤ (2 : ℝ) ^ (z.log2 + 1) := by exact_mod_cast Nat.lt_log2_self.le
    have hh := Real.logb_le_logb_of_le hb (by exact_mod_cast hz) h
    simpa [Real.logb_pow, Real.logb_self_eq_one hb] using hh
  have hn := log_bounds _ hnum
  have hd := log_bounds _ hden
  have habs : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    have hdabs : |(q.den : ℝ)| = (q.den : ℝ) := abs_of_nonneg (by positivity)
    rw [Rat.cast_def, abs_div, hdabs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [habs, Real.logb_div (by positivity) (by positivity), abs_le]
  unfold ratBits
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) q.num.natAbs.log2,
    Nat.cast_nonneg (α := ℝ) q.den.log2]

/-- The mixed symbolic branch can charge its threshold to the original input length. -/
theorem rational_minor_abs_log {m d k : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin d) (hz : (A.submatrix rows cols).det ≠ 0) :
    let L := matrixEncodingLength A
    abs (Real.logb 2 (abs ((A.submatrix rows cols).det : ℝ))) ≤ ((3 + 2*L^2 + 2*L^4 : ℕ) : ℝ) :=
  (abs_logb_rat_le_bits hz).trans (Nat.cast_le.mpr (rational_minor_bits A rows cols))

/-! Bounds on the data stored while tabulating Bird's division-free determinant recurrence.
A partial sum may use any subset of terms, so the bounds also apply before a sum is finished. -/



/-- The matrices written after each pass through Bird's recurrence, with pass zero the input. -/
def birdLayer {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    ℕ → Matrix (Fin n) (Fin n) R
  | 0 => A
  | t + 1 => BirdDet.Spec.stepEntry A (birdLayer A t)

theorem birdLayer_eq_iterate {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (t : ℕ) :
    birdLayer A t = (BirdDet.Spec.stepEntry A)^[t] A := by
  induction t with
  | zero => rfl
  | succ t ih => rw [birdLayer, ih, Function.iterate_succ_apply']

/-- A scalar register of an entry computation, including both partially accumulated sums. -/
inductive BirdRegister (n : ℕ) where
  | input (i j : Fin n)
  | previous (i j : Fin n)
  | diagonal (s : Finset (Fin n))
  | negDiagonal (s : Finset (Fin n))
  | diagonalProduct (s : Finset (Fin n)) (i j : Fin n)
  | product (i k j : Fin n)
  | dotPartial (s : Finset (Fin n)) (i j : Fin n)
  | output (s u : Finset (Fin n)) (i j : Fin n)

/-- A symbolic register is read from the input and the preceding materialized layer. -/
def BirdRegister.read {R : Type*} [CommRing R] {n : ℕ}
    (A F : Matrix (Fin n) (Fin n) R) : BirdRegister n → R
  | .input i j => A i j
  | .previous i j => F i j
  | .diagonal s => ∑ k ∈ s, F k k
  | .negDiagonal s => -(∑ k ∈ s, F k k)
  | .diagonalProduct s i j => -(∑ k ∈ s, F k k) * A i j
  | .product i k j => F i k * A k j
  | .dotPartial s i j => ∑ k ∈ s, F i k * A k j
  | .output s u i j => -(∑ k ∈ s, F k k) * A i j + ∑ k ∈ u, F i k * A k j

/-- If all input entries have a common denominator `D`, this is the power of `D`
that clears the register during the pass from layer `t` to layer `t+1`. -/
def BirdRegister.denPower {n : ℕ} (t : ℕ) : BirdRegister n → ℕ
  | .input .. => 1
  | .previous .. | .diagonal .. | .negDiagonal .. => t + 1
  | .diagonalProduct .. | .product .. | .dotPartial .. | .output .. => t + 2

theorem birdLayer_succ_entry {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (t : ℕ) (i j : Fin n) :
    birdLayer A (t + 1) i j = BirdRegister.read A (birdLayer A t)
      (.output (Finset.Ioi i) (Finset.Ioi i) i j) := by
  simp [birdLayer, BirdDet.Spec.stepEntry_eq, BirdRegister.read]

private theorem sum_natAbs_le_card_mul {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℤ)
    {B : ℕ} (h : ∀ i, (f i).natAbs ≤ B) : (∑ i ∈ s, f i).natAbs ≤ n * B := by
  calc
    _ ≤ ∑ i ∈ s, (f i).natAbs := Int.natAbs_sum_le s f
    _ ≤ ∑ _i ∈ s, B := Finset.sum_le_sum (fun i _ => h i)
    _ ≤ n * B := by simpa using Nat.mul_le_mul_right B (Finset.card_le_univ s)

/-- One pass on integer matrices increases the absolute-entry bound by a fixed factor.
The factor applies to registers of partial sums even if they later cancel in the output. -/
theorem birdRegister_natAbs_le {n H B : ℕ} (A F : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ H) (hF : ∀ i j, (F i j).natAbs ≤ B)
    (hB : 1 ≤ B) (r : BirdRegister n) :
    (r.read A F).natAbs ≤ B * (2 * (n + 1) * (H + 1)) := by
  have hd (s) := sum_natAbs_le_card_mul s (fun k => F k k) (fun k => hF k k)
  have hp (i k j) : (F i k * A k j).natAbs ≤ B * H := by
    simpa only [Int.natAbs_mul] using Nat.mul_le_mul (hF i k) (hA k j)
  have ht (s i j) := sum_natAbs_le_card_mul s (fun k => F i k * A k j) (fun k => hp i k j)
  have hw (s i j) : (-(∑ k ∈ s, F k k) * A i j).natAbs ≤ n * B * H := by
    simpa only [Int.natAbs_mul, Int.natAbs_neg] using Nat.mul_le_mul (hd s) (hA i j)
  have hHa : H ≤ B * H := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right H hB
  cases r with
  | input i j => exact (hA i j).trans (by nlinarith only [hHa])
  | previous i j => exact (hF i j).trans (by nlinarith)
  | diagonal s => exact (hd s).trans (by nlinarith)
  | negDiagonal s => simpa only [BirdRegister.read, Int.natAbs_neg] using (hd s).trans (by nlinarith : n * B ≤ _)
  | diagonalProduct s i j => exact (hw s i j).trans (by nlinarith)
  | product i k j => exact (hp i k j).trans (by nlinarith)
  | dotPartial s i j => exact (ht s i j).trans (by nlinarith)
  | output s u i j =>
    exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add (hw s i j) (ht u i j)).trans (by nlinarith))

theorem birdLayer_natAbs_le {n H : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ H) (t : ℕ) (i j : Fin n) :
    (birdLayer A t i j).natAbs ≤ (2 * (n + 1) * (H + 1)) ^ (t + 1) := by
  induction t generalizing i j with
  | zero => simpa [birdLayer] using (hA i j).trans (by nlinarith : H ≤ 2 * (n+1) * (H+1))
  | succ t ih =>
    rw [birdLayer_succ_entry, pow_succ]
    exact birdRegister_natAbs_le _ _ hA ih (Nat.succ_le_of_lt (pow_pos (by positivity) _)) _

theorem birdRegister_natAbs_le_pow {n H : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ H) (t : ℕ) (r : BirdRegister n) :
    (r.read A (birdLayer A t)).natAbs ≤ (2 * (n + 1) * (H + 1)) ^ (t + 2) := by
  rw [pow_succ]
  exact birdRegister_natAbs_le _ _ hA (birdLayer_natAbs_le A hA t) (Nat.succ_le_of_lt (pow_pos (by positivity) _)) r

private theorem birdRegister_scale {n : ℕ} (D : ℚ) (t : ℕ)
    (C G : Matrix (Fin n) (Fin n) ℤ) (A F : Matrix (Fin n) (Fin n) ℚ)
    (hc : ∀ i j, (C i j : ℚ) = D * A i j)
    (hg : ∀ i j, (G i j : ℚ) = D ^ (t + 1) * F i j) (r : BirdRegister n) :
    ((r.read C G : ℤ) : ℚ) = D ^ (r.denPower t) * r.read A F := by
  have hdiag (s : Finset (Fin n)) : ((∑ k ∈ s, G k k : ℤ) : ℚ) =
      D ^ (t+1) * ∑ k ∈ s, F k k := by simp only [Int.cast_sum, Finset.mul_sum, hg]
  have hprod (i k j : Fin n) : ((G i k * C k j : ℤ) : ℚ) = D^(t+2) * (F i k * A k j) := by
    rw [Int.cast_mul, hg, hc, pow_succ D (t+1)]; ring
  have hdot (s : Finset (Fin n)) (i j : Fin n) : ((∑ k ∈ s, G i k * C k j : ℤ) : ℚ) =
      D^(t+2) * ∑ k ∈ s, F i k * A k j := by simp only [Int.cast_sum, Finset.mul_sum, hprod]
  have hmul (s : Finset (Fin n)) (i j : Fin n) :
      ((-(∑ k ∈ s, G k k) * C i j : ℤ) : ℚ) = D^(t+2) * (-(∑ k ∈ s, F k k) * A i j) := by
    rw [Int.cast_mul, Int.cast_neg, hdiag, hc, pow_succ D (t+1)]; ring
  cases r with
  | input i j => simpa [BirdRegister.denPower, BirdRegister.read] using hc i j
  | previous i j => exact hg i j
  | diagonal s => exact hdiag s
  | negDiagonal s => simp [BirdRegister.read, BirdRegister.denPower, Int.cast_neg, hdiag]
  | diagonalProduct s i j => exact hmul s i j
  | product i k j => exact hprod i k j
  | dotPartial s i j => exact hdot s i j
  | output s u i j => simp only [BirdRegister.read, BirdRegister.denPower, Int.cast_add, hmul, hdot, mul_add]

theorem birdLayer_scale {n : ℕ} (D : ℚ) (C : Matrix (Fin n) (Fin n) ℤ)
    (A : Matrix (Fin n) (Fin n) ℚ) (hc : ∀ i j, (C i j : ℚ) = D * A i j)
    (t : ℕ) (i j : Fin n) :
    ((birdLayer C t i j : ℤ) : ℚ) = D ^ (t + 1) * birdLayer A t i j := by
  induction t generalizing i j with
  | zero => simpa [birdLayer] using hc i j
  | succ t ih =>
    rw [birdLayer_succ_entry, birdLayer_succ_entry]
    exact birdRegister_scale D t C _ A _ hc ih _

/-- A single numerator of controlled size represents each rational intermediate over a shared
power of the input denominator, irrespective of cancellation and reduction to lowest terms. -/
theorem birdRegister_height_of_scale {n H D : ℕ} (hD : 0 < D)
    (C : Matrix (Fin n) (Fin n) ℤ) (A : Matrix (Fin n) (Fin n) ℚ)
    (hc : ∀ i j, (C i j : ℚ) = (D : ℚ) * A i j) (hC : ∀ i j, (C i j).natAbs ≤ H)
    (t : ℕ) (r : BirdRegister n) :
    let x := r.read A (birdLayer A t)
    x.num.natAbs ≤ (2 * (n+1) * (H+1)) ^ (t+2) ∧ x.den ≤ D ^ (t+2) := by
  let z := r.read C (birdLayer C t)
  have he := birdRegister_scale (D : ℚ) t C _ A _ hc (birdLayer_scale D C A hc t) r
  have hd : 0 < D ^ (r.denPower t) := pow_pos hD _
  have hx : r.read A (birdLayer A t) = (z : ℚ) / ((D ^ r.denPower t : ℕ) : ℤ) := by
    apply (eq_div_iff (by positivity)).2
    have hpow : (((D ^ r.denPower t : ℕ) : ℤ) : ℚ) = (D : ℚ) ^ r.denPower t := by norm_cast
    rw [hpow, mul_comm]; exact he.symm
  have h := reduced_fraction_height z ((D ^ r.denPower t : ℕ) : ℤ) (by positivity)
  rw [← hx, Int.natAbs_natCast] at h
  exact ⟨h.1.trans (birdRegister_natAbs_le_pow C hC t r),
    h.2.trans (Nat.pow_le_pow_right hD (by cases r <;> simp [BirdRegister.denPower]))⟩

/-- A fixed polynomial in dimension and input-bit bound controls intermediate *reduced*
rational encoding lengths. The pass counter can be bounded by `n` in the determinant algorithm. -/
theorem birdRegister_bits {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hbit : ∀ i j, ratBits (A i j) ≤ B) (t : ℕ) (r : BirdRegister n) :
    ratBits (r.read A (birdLayer A t)) ≤ 3 + (n + B + 2*B*n^2 + 3) * (t+2) := by
  have heights (i j : Fin n) : (A i j).num.natAbs ≤ 2^B ∧ (A i j).den ≤ 2^B := by
    have h := hbit i j
    unfold ratBits at h
    constructor <;> exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨D, C, hD, hd, hc, hm⟩ := exists_scaled_integer_matrix A
    (fun i j => (heights i j).1) (fun i j => (heights i j).2)
  obtain ⟨hnum, hden⟩ := birdRegister_height_of_scale hD C A hc hm t r
  rw [← pow_mul] at hd
  have hw : 2 ^ B * D ≤ 2 ^ (B + B*n^2) := by
    rw [pow_add]; exact Nat.mul_le_mul_left _ hd
  have hs : 2 ^ B * D + 1 ≤ 2 ^ (B + B*n^2 + 1) := by
    rw [pow_succ]; have := Nat.two_pow_pos (B+B*n^2); omega
  have hr : 2 * (n + 1) * (2 ^ B * D + 1) ≤ 2 ^ (n + B + B*n^2 + 3) := calc
    _ ≤ 2 * (2 ^ (n+1)) * 2 ^ (B+B*n^2+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (n+1).lt_two_pow_self.le) hs
    _ = _ := by rw [Nat.mul_comm 2 (2 ^ (n+1)), ← pow_succ, ← pow_add]; congr 1; omega
  have hn := hnum.trans (Nat.pow_le_pow_left hr (t+2))
  have hz := hden.trans (Nat.pow_le_pow_left hd (t+2))
  rw [← pow_mul] at hn hz
  unfold ratBits
  calc
    _ ≤ 3 + (n+B+B*n^2+3)*(t+2) + (B*n^2)*(t+2) :=
      Nat.add_le_add (Nat.add_le_add_left (log2_le_of_le_two_pow hn) _) (log2_le_of_le_two_pow hz)
    _ = _ := by ring

/-- Intermediate bit-size envelope across up to `n` stages of Bird's recurrence on `n × n`
rational matrices with entry bit bound `B`. -/
def detRegisterBits (n B : ℕ) : ℕ := 3 + (n + B + 2 * B * n ^ 2 + 3) * (n + 2)

private theorem sumFrom_fin_bird {K : Type*} [CommRing K] {n : ℕ} (i : Fin n) (f : ℕ → K) :
    BirdDet.sumFrom n (i.val + 1) f = ∑ k ∈ Finset.Ioi i, f k.val := by
  have hsum (lo : ℕ) : BirdDet.sumFrom n lo f = ∑ k ∈ Finset.Ico lo n, f k := by
    induction lo using BirdDet.sumFrom_induct n with
    | step lo hlo ih =>
      rw [BirdDet.sumFrom_step _ _ _ hlo, ih, Finset.sum_eq_sum_Ico_succ_bot hlo f]
    | stop lo hlo =>
      rw [BirdDet.sumFrom_stop _ _ _ hlo, Finset.Ico_eq_empty hlo, Finset.sum_empty]
  rw [hsum]
  calc
    _ = ∑ k ∈ (Finset.range n).filter (i.val < ·), f k := by
      congr
      ext k
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      omega
    _ = ∑ k ∈ Finset.range n, if i.val < k then f k else 0 := by rw [Finset.sum_filter]
    _ = ∑ k : Fin n, if i.val < k.val then f k.val else 0 := by rw [← Fin.sum_univ_eq_sum_range]
    _ = _ := by simp [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]

private theorem arrayIter_eq_bird {K : Type*} [CommRing K] {n : ℕ} (A : Array K) (hA : A.size = n * n)
    (t : ℕ) (i j : Fin n) :
    ((BirdDet.stepEntry n A)^[t] (BirdDet.get n A)) i.val j.val =
      (BirdDet.Spec.stepEntry (Matrix.ofArray A hA))^[t] (Matrix.ofArray A hA) i j := by
  rw [Matrix.ofArray_eq_of_getD]
  induction t generalizing i j with
  | zero => simp [BirdDet.get_eq]
  | succ t ih =>
    simp_rw [Function.iterate_succ_apply', BirdDet.stepEntry_eq, BirdDet.Spec.stepEntry_eq,
      sumFrom_fin_bird, ih, Matrix.of_apply, BirdDet.get_eq]

/-- `k` stages of Bird's recurrence compute the determinant of a `(k + 1) × (k + 1)` matrix over
every commutative ring `K`. -/
theorem det_from_birdStages {K : Type*} [CommRing K] {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) K) :
    A.det = (-1 : K) ^ k * ((BirdDet.Spec.stepEntry A)^[k] A) 0 0 := by
  let a : Array K := Array.ofFn fun i : Fin ((k + 1) * (k + 1)) => A i.divNat i.modNat
  have ha : a.size = (k + 1) * (k + 1) := by simp [a]
  have hm : Matrix.ofArray a ha = A := Matrix.ofArray_ofFn A
  have h := BirdDet.det_eq_birdDet a ha
  rw [hm, BirdDet.birdDet_succ] at h
  have he := arrayIter_eq_bird a ha k (0 : Fin (k + 1)) (0 : Fin (k + 1))
  rw [hm] at he
  simpa only [Fin.val_zero] using h.trans (congrArg ((-1 : K) ^ k * ·) he)

/-! Hoare proof for the two row-major loops of one uniform Bird determinant stage. -/



/-- The half-open regions used by the two row-major tables are disjoint. -/
def disjointTables (n left right : ℕ) : Prop := left + n*n ≤ right ∨ right + n*n ≤ left

/-- Semantics of the fixed cell block, including its precise write footprint. -/
def BirdCellSpec (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (cell : Block) : Prop :=
  ∀ (P : K → Prop) (m : Memory K) (n : ℕ) (i j : Fin n),
    m.index 0 = n → m.index 4 = i.val → m.index 5 = j.val →
    7 ≤ m.index 1 → 7 ≤ m.index 2 → 7 ≤ m.index 3 → (∀ p, P (m.data p)) →
    (∀ r : BirdRegister n, P (r.read (uniformMatrix n (m.index 1) m) (uniformMatrix n (m.index 2) m))) →
    ∃ cost t, cost ≤ 1000*(n+1)^4 ∧ Block.Eval (fun s => ∀ p, P (s.data p)) cell m cost t ∧
      t.data (m.index 3 + i.val*n + j.val) =
        BirdDet.Spec.stepEntry (uniformMatrix n (m.index 1) m) (uniformMatrix n (m.index 2) m) i j ∧
      (∀ p, 7 ≤ p → p ≠ m.index 3 + i.val*n + j.val → t.data p = m.data p) ∧
      (∀ p, p ≠ 6 → p ≠ 8 → p ≠ 9 → p ≠ 10 → t.index p = m.index p)

/-- Writing a stage may change the row, column and arithmetic address scratch. -/
def StageScratch (p : ℕ) : Prop := p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10

instance (p : ℕ) : Decidable (StageScratch p) := by unfold StageScratch; infer_instance

private structure StageFrame {K : Type} (P : K → Prop) {n : ℕ} (out filled : ℕ)
    (M : Matrix (Fin n) (Fin n) K) (start now : Memory K) : Prop where
  safe : ∀ a, P (now.data a)
  index : ∀ a, ¬ StageScratch a → now.index a = start.index a
  done : ∀ i j, i.val*n + j.val < filled → now.data (out + i.val*n + j.val) = M i j
  other : ∀ a, 7 ≤ a → (a < out ∨ out+filled ≤ a) → now.data a = start.data a

private theorem StageFrame.putScratch {K : Type} {P : K → Prop} {n out filled : ℕ}
    {M : Matrix (Fin n) (Fin n) K} {start now : Memory K}
    (h : StageFrame P out filled M start now) {a : ℕ} (ha : StageScratch a) (value : ℕ) :
    StageFrame P out filled M start (now.putIndex a value) := by
  refine ⟨h.safe, ?_, h.done, h.other⟩
  intro b hb
  have hba : b ≠ a := by rintro rfl; exact hb ha
  simpa [hba] using h.index b hb

private theorem offset_lt {n : ℕ} (i j : Fin n) : i.val*n+j.val < n*n := by
  simpa [finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using (finProdFinEquiv (i,j)).isLt

private theorem offset_inj {n : ℕ} {i j p q : Fin n} (h : i.val*n+j.val = p.val*n+q.val) :
    i = p ∧ j = q := by
  have he : finProdFinEquiv (i,j) = finProdFinEquiv (p,q) := by
    apply Fin.ext
    simpa [finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using h
  exact Prod.mk.inj (finProdFinEquiv.injective he)

private theorem StageFrame.readTable {K : Type} {P : K → Prop} {n out filled : ℕ}
    {M : Matrix (Fin n) (Fin n) K} {start now : Memory K} (h : StageFrame P out filled M start now)
    {base : ℕ} (hb : 7 ≤ base) (hd : disjointTables n base out) (hk : filled ≤ n*n) :
    uniformMatrix n base now = uniformMatrix n base start := by
  ext i j
  exact h.other _ (by omega) (by rcases hd with h | h <;> have := offset_lt i j <;> omega)

/-- The same two bounded loops are used for every matrix dimension. -/
def birdStageBlock (cell : Block) : Block := Block.forRowsCols 4 0 5 0 cell

def birdStageCost (n : ℕ) : ℕ := n*(n*(1000*(n+1)^4+3)+5)+2

/-- Starting from disjoint input/output regions, consecutive row/column writes materialize
exactly one Bird iteration and preserve both input matrices. -/
theorem birdStageBlock_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cell : Block) (hcell : BirdCellSpec K cell) (P : K → Prop) (m : Memory K) (n : ℕ)
    (hN : m.index 0 = n) (hbA : 7 ≤ m.index 1) (hbF : 7 ≤ m.index 2) (hbW : 7 ≤ m.index 3)
    (hAW : disjointTables n (m.index 1) (m.index 3))
    (hFW : disjointTables n (m.index 2) (m.index 3)) (hm : ∀ p, P (m.data p))
    (hreg : ∀ r : BirdRegister n, P (r.read (uniformMatrix n (m.index 1) m) (uniformMatrix n (m.index 2) m))) :
    ∃ t cost, cost ≤ birdStageCost n ∧ Block.Eval (fun s => ∀ p, P (s.data p)) (birdStageBlock cell) m cost t ∧
      uniformMatrix n (m.index 3) t =
        BirdDet.Spec.stepEntry (uniformMatrix n (m.index 1) m) (uniformMatrix n (m.index 2) m) ∧
      (∀ a, 7 ≤ a → (a < m.index 3 ∨ m.index 3 + n*n ≤ a) → t.data a = m.data a) ∧
      (∀ a, ¬ StageScratch a → t.index a = m.index a) := by
  let W := BirdDet.Spec.stepEntry (uniformMatrix n (m.index 1) m) (uniformMatrix n (m.index 2) m)
  let frame (filled : ℕ) := StageFrame P (m.index 3) filled W m
  let R (r : ℕ) (s : Memory K) := frame (r*n) s ∧ s.index 4 = r
  let C (r j : ℕ) (s : Memory K) := frame (r*n+j) s ∧ s.index 4 = r ∧ s.index 5 = j
  have initial : R 0 (m.putIndex 4 0) := by
    have h : frame 0 m := ⟨hm, fun _ _ => rfl, by simp, fun _ _ _ => rfl⟩
    exact ⟨by simpa using h.putScratch (a := 4) (by decide) 0, by simp⟩
  have beginRow (r : ℕ) (_ : r < n) (s : Memory K) (h : R r s) : C r 0 (s.putIndex 5 0) :=
    ⟨by simpa using h.1.putScratch (a := 5) (by decide) 0, by simpa using h.2, by simp⟩
  have endRow (r : ℕ) (_ : r < n) (s : Memory K) (h : C r n s) :
      R (r+1) (s.putIndex 4 (s.index 4+1)) :=
    ⟨by simpa [Nat.succ_mul] using h.1.putScratch (a := 4) (by decide) (s.index 4+1), by simp [h.2.1]⟩
  have advance (r : ℕ) (hr : r < n) (j : ℕ) (hj : j < n) (s : Memory K) (h : C r j s) :
      ∃ t cost, cost ≤ 1000*(n+1)^4 ∧ Block.Eval (fun z => ∀ p, P (z.data p)) cell s cost t ∧
        C r (j+1) (t.putIndex 5 (t.index 5+1)) := by
    let ri : Fin n := ⟨r,hr⟩
    let cj : Fin n := ⟨j,hj⟩
    have hz := h.1.index 0 (by decide)
    have ha := h.1.index 1 (by decide)
    have hf := h.1.index 2 (by decide)
    have hw := h.1.index 3 (by decide)
    have hk : r*n+j < n*n := offset_lt ri cj
    have ha' := h.1.readTable hbA hAW hk.le
    have hf' := h.1.readTable hbF hFW hk.le
    obtain ⟨cost,t,hcost,he,write,unchanged,hidx⟩ := hcell P s n ri cj (hz.trans hN) h.2.1 h.2.2
      (ha ▸ hbA) (hf ▸ hbF) (hw ▸ hbW) h.1.safe (by simpa [ha,hf,ha',hf'] using hreg)
    rw [hw, ha, hf, ha', hf'] at write
    rw [hw] at unchanged
    have hnew : frame (r*n+(j+1)) t := by
      refine ⟨he.safe_end, ?_, ?_, ?_⟩
      · intro a hs
        exact (hidx a (by simp_all [StageScratch]) (by simp_all [StageScratch])
          (by simp_all [StageScratch]) (by simp_all [StageScratch])).trans (h.1.index a hs)
      · intro i' j' hlt
        by_cases earlier : i'.val*n+j'.val < r*n+j
        · have hne : m.index 3+i'.val*n+j'.val ≠ m.index 3+ri.val*n+cj.val := by
            dsimp [ri,cj]; omega
          exact (unchanged _ (by omega) hne).trans (h.1.done i' j' earlier)
        · have heq : i'.val*n+j'.val = ri.val*n+cj.val := by dsimp [ri,cj]; omega
          obtain ⟨rfl,rfl⟩ := offset_inj heq
          exact write
      · intro a ha hout
        have hn : a ≠ m.index 3+ri.val*n+cj.val := by dsimp [ri,cj]; omega
        exact (unchanged a ha hn).trans (h.1.other a ha (by omega))
    have hr' := hidx 4 (by decide) (by decide) (by decide) (by decide)
    have hj' := hidx 5 (by decide) (by decide) (by decide) (by decide)
    exact ⟨t,cost,hcost,he,hnew.putScratch (a := 5) (by decide) _,
      by simpa using hr'.trans h.2.1, by simp [hj',h.2.2]⟩
  obtain ⟨t,cost,hcost,he,h⟩ := Block.Eval.forRowsCols_invariant (body := cell)
    4 0 5 0 n n (1000*(n+1)^4) R C m hm initial
    (fun _ _ h => ⟨h.1.safe,h.2,(h.1.index 0 (by decide)).trans hN⟩) beginRow
    (fun _ _ _ h => ⟨h.1.safe,h.2.2,(h.1.index 0 (by decide)).trans hN⟩) advance endRow
  refine ⟨t,cost,hcost,he,?_,h.1.other,h.1.index⟩
  ext i j
  exact h.1.done i j (offset_lt i j)

/-! Alternate two disjoint working matrices while keeping the original operand accessible. -/



@[simp] theorem uniformMatrix_putIndex {K : Type} (m : Memory K) (n base a v : ℕ) :
    uniformMatrix n base (m.putIndex a v) = uniformMatrix n base m := rfl

def nextTable (workA workB r : ℕ) := if Even r then workA else workB

def previousTable (input workA workB : ℕ) : ℕ → ℕ
  | 0 => input
  | k+1 => nextTable workA workB k

private theorem nextTable_succ {a b : ℕ} (hab : a < b) (r : ℕ) :
    (if nextTable a b r < b then b else a) = nextTable a b (r+1) := by
  by_cases h : Even r <;> simp [nextTable, Nat.even_add_one, h, hab]

private theorem nextTable_bounds {a b n : ℕ} (ha : 7 ≤ a) (hab : a + n*n ≤ b) (r : ℕ) :
    7 ≤ nextTable a b r := by unfold nextTable; split <;> omega

private theorem previousTable_bounds {input a b n : ℕ} (hi : 7 ≤ input) (hia : input+n*n ≤ a)
    (hab : a+n*n ≤ b) (r : ℕ) : 7 ≤ previousTable input a b r := by
  cases r with
  | zero => exact hi
  | succ r => exact nextTable_bounds (by omega) hab r

private theorem readWrite_disjoint {input a b n : ℕ} (hia : input+n*n ≤ a) (hab : a+n*n ≤ b)
    (r : ℕ) : disjointTables n input (nextTable a b r) ∧
      disjointTables n (previousTable input a b r) (nextTable a b r) := by
  constructor
  · left; unfold nextTable; split <;> omega
  · cases r with
    | zero => exact Or.inl (by simpa [nextTable, previousTable] using hia)
    | succ r =>
      by_cases hv : Even r
      · exact Or.inl (by simpa [nextTable, previousTable, Nat.even_add_one, hv] using hab)
      · exact Or.inr (by simpa [nextTable, previousTable, Nat.even_add_one, hv] using hab)

/-- Register 2 names the completed stage and register 3 names the other output buffer. -/
def rotateTables : Block := .seq (.op (.addrCopy 2 3))
  (.branch (.addrLT 3 12) (.op (.addrCopy 3 12)) (.op (.addrCopy 3 11)))

private theorem rotateTables_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (s : Memory K) (hs : ∀ p, P (s.data p)) :
    ∃ t k, k ≤ 4 ∧ Block.Eval (fun z => ∀ p, P (z.data p)) rotateTables s k t ∧
      t.data = s.data ∧ t.index 2 = s.index 3 ∧
      t.index 3 = (if s.index 3 < s.index 12 then s.index 12 else s.index 11) ∧
      ∀ p, p ≠ 2 → p ≠ 3 → t.index p = s.index p := by
  let u := s.putIndex 2 (s.index 3)
  have he : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.addrCopy 2 3)) s 1 u :=
    Block.Eval.op_addrCopy _ _ _ hs hs
  by_cases h : s.index 3 < s.index 12
  · let t := u.putIndex 3 (u.index 12)
    have hw : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.addrCopy 3 12)) u 1 t :=
      Block.Eval.op_addrCopy _ _ _ hs hs
    refine ⟨t,4,by decide,he.seq (.branchTrue (by simp [Cond.test,u,h]) hw),rfl,?_,?_,?_⟩
    · simp [u,t]
    · simp [u,t,h]
    · intro p h₂ h₃; simp [u,t,h₂,h₃]
  · let t := u.putIndex 3 (u.index 11)
    have hw : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.addrCopy 3 11)) u 1 t :=
      Block.Eval.op_addrCopy _ _ _ hs hs
    refine ⟨t,3,by decide,he.seq (.branchFalse (by simp [Cond.test,u,h]) hw),rfl,?_,?_,?_⟩
    · simp [u,t]
    · simp [u,t,h]
    · intro p h₂ h₃; simp [u,t,h₂,h₃]

def loopScratch (p : ℕ) : Prop := p = 2 ∨ p = 3 ∨ p = 7 ∨ StageScratch p

instance (p : ℕ) : Decidable (loopScratch p) := by unfold loopScratch; infer_instance

private structure BirdLoopFrame {K : Type} [CommRing K] (P : K → Prop) (n rounds : ℕ)
    (start now : Memory K) : Prop where
  safe : ∀ a, P (now.data a)
  counter : now.index 7 = rounds
  index : ∀ a, ¬ loopScratch a → now.index a = start.index a
  prev : now.index 2 = previousTable (start.index 1) (start.index 11) (start.index 12) rounds
  next : now.index 3 = nextTable (start.index 11) (start.index 12) rounds
  state : uniformMatrix n (now.index 2) now = birdLayer (uniformMatrix n (start.index 1) start) rounds
  other : ∀ a, 7 ≤ a → (a < start.index 11 ∨ start.index 11+n*n ≤ a) →
    (a < start.index 12 ∨ start.index 12+n*n ≤ a) → now.data a = start.data a

private theorem BirdLoopFrame.source {K : Type} [CommRing K] {P : K → Prop} {n r : ℕ}
    {m s : Memory K} (h : BirdLoopFrame P n r m s) (hI : 7 ≤ m.index 1)
    (hIA : m.index 1+n*n ≤ m.index 11) (hAB : m.index 11+n*n ≤ m.index 12) :
    uniformMatrix n (s.index 1) s = uniformMatrix n (m.index 1) m := by
  rw [h.index 1 (by decide)]
  ext i j
  have hoff := (finProdFinEquiv (i,j)).isLt
  have hbound : i.val*n+j.val < n*n := by
    simpa [finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using hoff
  exact h.other _ (by omega) (by omega) (by omega)

/-- The time loop calls the fixed row/column loops `n-1` times. -/
def birdIterations (cell : Block) : Block := .forRange 7 13 (.seq (birdStageBlock cell) rotateTables)

def birdIterationsCost (n : ℕ) := (n-1)*(birdStageCost n+4+3)+2

theorem birdIterations_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cell : Block) (hcell : BirdCellSpec K cell) (P : K → Prop) (m : Memory K) (n : ℕ) (hn : 0<n)
    (hN : m.index 0=n) (hI : 7 ≤ m.index 1) (hIA : m.index 1+n*n ≤ m.index 11)
    (hAB : m.index 11+n*n ≤ m.index 12) (hprev : m.index 2=m.index 1) (hnext : m.index 3=m.index 11)
    (hstop : m.index 13=n-1) (hm : ∀ p, P (m.data p))
    (hreg : ∀ k<n, ∀ r : BirdRegister n, P (r.read (uniformMatrix n (m.index 1) m)
      (birdLayer (uniformMatrix n (m.index 1) m) k))) :
    ∃ t k, k ≤ birdIterationsCost n ∧ Block.Eval (fun z => ∀ p, P (z.data p)) (birdIterations cell) m k t ∧
      uniformMatrix n (t.index 2) t = birdLayer (uniformMatrix n (m.index 1) m) (n-1) ∧
      t.index 3 = nextTable (m.index 11) (m.index 12) (n-1) ∧ t.index 11=m.index 11 ∧
      (∀ a, 7 ≤ a → (a<m.index 11 ∨ m.index 11+n*n≤a) → (a<m.index 12 ∨ m.index 12+n*n≤a) →
        t.data a = m.data a) := by
  let I := fun r s => BirdLoopFrame P n r m s
  have initial : I 0 (m.putIndex 7 0) := by
    refine ⟨hm, by simp, ?_, by simp [previousTable,hprev], by simp [nextTable,hnext], ?_, fun _ _ _ _ => rfl⟩
    · intro a ha
      have hne : a ≠ 7 := by simp_all [loopScratch]
      simp [hne]
    · simp [birdLayer,hprev]
  have next (r : ℕ) (hr : r<n-1) (s : Memory K) (h : I r s) :
      ∃ t k, k ≤ birdStageCost n+4 ∧
        Block.Eval (fun z => ∀ p, P (z.data p)) (.seq (birdStageBlock cell) rotateTables) s k t ∧
        I (r+1) (t.putIndex 7 (t.index 7+1)) := by
    have h0 := h.index 0 (by decide)
    have h1 := h.index 1 (by decide)
    have h11 := h.index 11 (by decide)
    have h12 := h.index 12 (by decide)
    have hA := h.source hI hIA hAB
    obtain ⟨dI,dF⟩ := readWrite_disjoint hIA hAB r
    obtain ⟨v,k,hk,he,hw,ho,hi⟩ := birdStageBlock_spec cell hcell P s n (h0.trans hN)
      (h1 ▸ hI) (h.prev ▸ previousTable_bounds hI hIA hAB r) (h.next ▸ nextTable_bounds (by omega) hAB r)
      (by simpa only [h1,h.next] using dI) (by simpa only [h.prev,h.next] using dF) h.safe
      (by simpa only [hA,h.state] using hreg r (by omega))
    obtain ⟨t,l,hl,er,ed,ep,en,ei⟩ := rotateTables_spec P v he.safe_end
    have h3' := hi 3 (by decide)
    have h11' := hi 11 (by decide)
    have h12' := hi 12 (by decide)
    have hprev' : t.index 2 = nextTable (m.index 11) (m.index 12) r := ep.trans (h3'.trans h.next)
    have hab' : m.index 11 < m.index 12 := by have := Nat.mul_pos hn hn; omega
    have hnext' : t.index 3 = nextTable (m.index 11) (m.index 12) (r+1) := by
      rw [en,h3',h11',h12',h11,h12,h.next,nextTable_succ hab']
    have hend : t.index 7 = r := (ei _ (by decide) (by decide)).trans ((hi _ (by decide)).trans h.counter)
    refine ⟨t,k+l,Nat.add_le_add hk hl,he.seq er,er.safe_end,by simp [hend],?_,?_,?_,?_,?_⟩
    · intro a ha
      have h2 : a ≠ 2 := by simp_all [loopScratch]
      have h3 : a ≠ 3 := by simp_all [loopScratch]
      have h7 : a ≠ 7 := by simp_all [loopScratch]
      have hS : ¬ StageScratch a := by simp_all [loopScratch]
      simpa [h7] using (ei a h2 h3).trans ((hi a hS).trans (h.index a ha))
    · simpa [previousTable] using hprev'
    · simpa using hnext'
    · rw [hA,h.state] at hw
      have hsame : uniformMatrix n (t.index 2) t = uniformMatrix n (s.index 3) v := by
        rw [ep,h3']
        ext i j
        exact congrFun ed _
      simpa [birdLayer] using hsame.trans hw
    · intro a ha ha' hb'
      have hside : a<s.index 3 ∨ s.index 3+n*n≤a := by
        rw [h.next]; unfold nextTable; split <;> assumption
      exact (congrFun ed a).trans ((ho a ha hside).trans (h.other a ha ha' hb'))
  obtain ⟨t,k,hk,he,ht⟩ := Block.Eval.forRange_invariant 7 13 (n-1) (birdStageCost n+4) I m hm initial
    (fun _ _ h => ⟨h.safe,h.counter,(h.index 13 (by decide)).trans hstop⟩) next
  exact ⟨t,k,hk,he,ht.state,ht.next,ht.index 11 (by decide),ht.other⟩

/-! Join the dimension-independent stage loops and final sign correction. -/



def initializeBird : Block := .seq (.op (.addrCopy 2 1))
  (.seq (.op (.addrCopy 3 11)) (.op (.decr 13 0)))

def finishBird : Block := .seq (.op (.load 6 2))
  (.branch (.addrLT 11 3) (.seq (.op (.const 0 0)) (.op (.sub 6 0 6))) .skip)

private theorem safe_write {K : Type} (P : K → Prop) {m : Memory K} (hm : ∀ a, P (m.data a))
    (dst : ℕ) {x : K} (hx : P x) : ∀ a, P ((m.putData dst x).data a) := by
  intro a
  by_cases ha : a = dst
  · simpa [ha] using hx
  · simpa [ha] using hm a

private theorem finishBird_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (s : Memory K) (r a b : ℕ) (hab : a<b) (h11 : s.index 11=a)
    (h3 : s.index 3=nextTable a b r) (hs : ∀ p, P (s.data p)) (hp0 : P 0)
    (hpneg : ∀ x, P x → P (-x)) :
    ∃ t k, k ≤ 5 ∧ Block.Eval (fun w => ∀ p, P (w.data p)) finishBird s k t ∧
      t.data 6=(-1 : K)^r*s.data (s.index 2) ∧ ∀ p, 7 ≤ p → t.data p = s.data p := by
  let u := s.putData 6 (s.data (s.index 2))
  have hu : ∀ p, P (u.data p) := safe_write P hs _ (hs _)
  have load : Block.Eval (fun w => ∀ p, P (w.data p)) (.op (.load 6 2)) s 1 u :=
    Block.Eval.op_load _ _ _ hs hu
  by_cases h : Even r
  · refine ⟨u,2,by decide,load.seq (.branchFalse (by simp [Cond.test,u,h3,h11,nextTable,h]) (.skip hu)), ?_, ?_⟩
    · simp [u, h]
    · intro p hp; simp [u, show p ≠ 6 by omega]
  · let v := u.putData 0 0
    let t := v.putData 6 (v.data 0-v.data 6)
    have hv : ∀ p, P (v.data p) := safe_write P hu _ hp0
    have hval : v.data 0-v.data 6 = -s.data (s.index 2) := by simp [v,u]
    have ht : ∀ p, P (t.data p) := safe_write P hv _ (hval ▸ hpneg _ (hs _))
    have z : Block.Eval (fun w => ∀ p, P (w.data p)) (.op (.const 0 0)) u 1 v := by
      simpa [v] using Block.Eval.op_const (safe := fun w : Memory K => ∀ p, P (w.data p)) u 0 0 hu (by simpa using hv)
    have sub : Block.Eval (fun w => ∀ p, P (w.data p)) (.op (.sub 6 0 6)) v 1 t :=
      Block.Eval.op_sub _ _ _ _ hv ht
    refine ⟨t,5,by decide,load.seq (.branchTrue (by simp [Cond.test,u,h3,h11,nextTable,h,hab]) (z.seq sub)),?_,?_⟩
    · simp [t,hval,neg_one_pow_eq_ite,h]
    · intro p hp; simp [t,v,u,show p ≠ 0 by omega, show p ≠ 6 by omega]

/-- Register 14 holds zero. The initial header holds the dimension, input base, and the
bases of two nonoverlapping working arrays at 0, 1, 11, 12 respectively. -/
def uniformDetBlock (cell : Block) : Block :=
  .branch (.addrLT 14 0) (.seq initializeBird (.seq (birdIterations cell) finishBird)) (.op (.const 6 1))

private theorem uniform_time_bound (n : ℕ) : birdIterationsCost n+10 ≤ 2000*(n+1)^7 := by
  unfold birdIterationsCost birdStageCost
  have h := Nat.mul_le_mul_right (n*(n*(1000*(n+1)^4+3)+5)+2+4+3) (Nat.sub_le n 1)
  calc
    _ ≤ n*(n*(n*(1000*(n+1)^4+3)+5)+2+4+3)+2+10 := by omega
    _ ≤ _ := by nlinarith [Nat.zero_le (n^6), Nat.zero_le (n^5), Nat.zero_le (n^4),
                              Nat.zero_le (n^3), Nat.zero_le (n^2)]

/-- One fixed structured block computes a determinant in dimension-polynomial steps. Its
safety premise concerns only the actual Bird register values for the supplied matrix. -/
theorem uniformDetBlock_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cell : Block) (hcell : BirdCellSpec K cell) (P : K → Prop) (m : Memory K) (n : ℕ)
    (hN : m.index 0=n) (hI : 7 ≤ m.index 1) (hIA : m.index 1+n*n ≤ m.index 11)
    (hAB : m.index 11+n*n ≤ m.index 12) (hZ : m.index 14=0) (hm : ∀ p, P (m.data p))
    (hp0 : P 0) (hp1 : P 1) (hpneg : ∀ x, P x → P (-x))
    (hreg : ∀ k<n, ∀ r : BirdRegister n, P (r.read (uniformMatrix n (m.index 1) m)
      (birdLayer (uniformMatrix n (m.index 1) m) k))) :
    ∃ t k, k ≤ 2000*(n+1)^7 ∧ Block.Eval (fun z => ∀ p, P (z.data p)) (uniformDetBlock cell) m k t ∧
      t.data 6=(uniformMatrix n (m.index 1) m).det ∧
      (∀ p, 7 ≤ p → (p<m.index 11 ∨ m.index 11+n*n≤p) → (p<m.index 12 ∨ m.index 12+n*n≤p) →
        t.data p=m.data p) := by
  cases n with
  | zero =>
    let t := m.putData 6 1
    have ht : ∀p, P (t.data p) := safe_write P hm _ hp1
    have hw : Block.Eval (fun w => ∀ p, P (w.data p)) (.op (.const 6 1)) m 1 t := by
      simpa [t] using Block.Eval.op_const (safe := fun w : Memory K => ∀ p, P (w.data p)) m 6 1 hm (by simpa using ht)
    refine ⟨t,2,by decide,.branchFalse (by simp [Cond.test,hZ,hN]) hw, ?_,?_⟩
    · simp [t]
    · intro p hp _ _; simp [t,show p ≠ 6 by omega]
  | succ r =>
    let n := r+1
    let m₁ := m.putIndex 2 (m.index 1)
    let m₂ := m₁.putIndex 3 (m₁.index 11)
    let m₃ := m₂.putIndex 13 (m₂.index 0-1)
    have setup : Block.Eval (fun w => ∀ p, P (w.data p)) initializeBird m 3 m₃ :=
      (Block.Eval.op_addrCopy _ _ _ hm hm).seq ((Block.Eval.op_addrCopy _ _ _ hm hm).seq
        (Block.Eval.op_decr _ _ _ hm hm))
    have hstart : uniformMatrix n (m₃.index 1) m₃ = uniformMatrix n (m.index 1) m := by
      simp [m₃,m₂,m₁]
    obtain ⟨u,k,hk,run,hu,hnext,hfixed,huother⟩ := birdIterations_spec cell hcell P m₃ n (Nat.zero_lt_succ r)
      (by simpa [m₃,m₂,m₁] using hN) (by simpa [m₃,m₂,m₁] using hI)
      (by simpa [m₃,m₂,m₁] using hIA) (by simpa [m₃,m₂,m₁] using hAB)
      (by simp [m₃,m₂,m₁]) (by simp [m₃,m₂,m₁]) (by simp [m₃,m₂,m₁,hN,n]) hm
      (by simpa only [hstart] using hreg)
    have h3_11 : m₃.index 11=m.index 11 := by simp [m₃,m₂,m₁]
    have h3_12 : m₃.index 12=m.index 12 := by simp [m₃,m₂,m₁]
    rw [h3_11,h3_12,show n-1 = r by simp [n]] at hnext
    have hab : m.index 11 < m.index 12 := (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.zero_lt_succ r) (Nat.zero_lt_succ r))).trans_le hAB
    obtain ⟨t,l,hl,finish,hanswer,htother⟩ := finishBird_spec P u r _ _ hab (hfixed.trans h3_11)
      hnext run.safe_end hp0 hpneg
    have v0 := congrFun (congrFun hu (0 : Fin n)) (0 : Fin n)
    rw [hstart, show n-1 = r by simp [n]] at v0
    have hv : u.data (u.index 2) = birdLayer (uniformMatrix n (m.index 1) m) r 0 0 := by
      simpa [uniformMatrix] using v0
    have det := det_from_birdStages (uniformMatrix n (m.index 1) m)
    rw [← birdLayer_eq_iterate] at det
    refine ⟨t,1+(3+(k+l))+1,?_,.branchTrue (by simp [Cond.test,hZ,hN]) (setup.seq (run.seq finish)),?_,?_⟩
    · exact (show 1+(3+(k+l))+1 ≤ birdIterationsCost n+10 by omega).trans (uniform_time_bound n)
    · rw [hanswer,hv,← det]
    · intro p hp hwa hwb
      exact (htother p hp).trans (huother p hp (h3_11 ▸ hwa) (h3_12 ▸ hwb))

/-! The data and frame invariants for a dimension-independent Bird entry loop. -/



/-- The indices strictly above the row and strictly before the loop counter. -/
def birdCut {n : ℕ} (i : Fin n) (c : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun k => i < k ∧ k.val < c

@[simp] theorem birdCut_zero {n : ℕ} (i : Fin n) : birdCut i 0 = ∅ := by
  ext k; simp [birdCut]

@[simp] theorem birdCut_end {n : ℕ} (i : Fin n) : birdCut i n = Finset.Ioi i := by
  ext k; simp [birdCut]

theorem birdCut_succ_yes {n c : ℕ} (i : Fin n) (hc : c < n) (h : i.val < c) :
    birdCut i (c+1) = insert ⟨c,hc⟩ (birdCut i c) := by
  ext k
  have := k.isLt
  simp only [birdCut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff, Fin.lt_def]
  omega

theorem birdCut_succ_no {n c : ℕ} (i : Fin n) (h : ¬i.val < c) :
    birdCut i (c+1) = birdCut i c := by
  ext k
  simp only [birdCut, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  omega

@[simp] theorem notMem_birdCut {n c : ℕ} (i : Fin n) (hc : c < n) :
    (⟨c,hc⟩ : Fin n) ∉ birdCut i c := by simp [birdCut]

/-- Address bank untouched by the inner traversal or its address calculations. -/
def birdCellIndexFrame {K : Type*} (s m : Memory K) : Prop :=
  ∀ p, p ≠ 6 → p ≠ 8 → p ≠ 9 → p ≠ 10 → s.index p = m.index p

theorem birdScalarPut {K : Type*} {P : K → Prop} {m : Memory K} (hm : ∀ p, P (m.data p))
    (dst : ℕ) (v : K) (hv : P v) : ∀ p, P ((m.putData dst v).data p) := by
  intro p
  by_cases heq : p = dst
  · subst p; simpa [Memory.putData] using hv
  · simpa [Memory.putData, Function.update_of_ne heq] using hm p

/-- Scalar code after the input-entry address has been computed. -/
def birdFinishArithmetic : Block :=
  .seq (.op (.load 4 8)) (.seq (.op (.const 6 0)) (.seq (.op (.sub 6 6 1))
    (.seq (.op (.mul 6 6 4)) (.op (.add 6 6 2)))))

theorem birdFinishArithmetic_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (hm : ∀ p, P (m.data p))
    (hzero : P 0) (hneg : P (-m.data 1)) (hprod : P (-m.data 1 * m.data (m.index 8)))
    (hout : P (-m.data 1 * m.data (m.index 8) + m.data 2)) :
    ∃ t, Block.Eval (fun s => ∀ p, P (s.data p)) birdFinishArithmetic m 5 t ∧
      t.data 6 = -m.data 1 * m.data (m.index 8) + m.data 2 ∧
      (∀ p, p ≠ 4 → p ≠ 6 → t.data p = m.data p) ∧ t.index = m.index := by
  let a := m.putData 4 (m.data (m.index 8))
  let b := a.putData 6 (0 : K)
  let c := b.putData 6 (b.data 6 - b.data 1)
  let d := c.putData 6 (c.data 6 * c.data 4)
  let t := d.putData 6 (d.data 6 + d.data 2)
  have ha : ∀ p, P (a.data p) := birdScalarPut hm _ _ (hm _)
  have hb : ∀ p, P (b.data p) := birdScalarPut ha _ _ hzero
  have hc : ∀ p, P (c.data p) := birdScalarPut hb _ _ (by simpa [b,a,Memory.putData] using hneg)
  have hd : ∀ p, P (d.data p) := birdScalarPut hc _ _ (by simpa [c,b,a,Memory.putData] using hprod)
  have ht : ∀ p, P (t.data p) := birdScalarPut hd _ _ (by simpa [d,c,b,a,Memory.putData] using hout)
  have eb : Block.Eval (fun s => ∀ p, P (s.data p)) (.op (.const 6 0)) a 1 b := by
    simpa [b] using Block.Eval.op_const a 6 0 ha (show ∀ p, P ((a.putData 6 ((0:ℚ):K)).data p) by simpa using hb)
  refine ⟨t, .seq (Block.Eval.op_load _ _ _ hm ha) (.seq eb (.seq (Block.Eval.op_sub _ _ _ _ hb hc)
    (.seq (Block.Eval.op_mul _ _ _ _ hc hd) (Block.Eval.op_add _ _ _ _ hd ht)))), ?_, ?_, rfl⟩
  · simp [t,d,c,b,a,Memory.putData]
  · intro p h4 h6; simp [t,d,c,b,a,Memory.putData,Function.update_of_ne h4,Function.update_of_ne h6]

/-- Complete a cell from the two accumulated sums and write it in row-major order. -/
def uniformBirdFinish : Block :=
  .seq (cellAddress 8 9 10 1 0 4 5) (.seq birdFinishArithmetic (.seq
    (cellAddress 8 9 10 3 0 4 5) (.op (.store 8 6))))

theorem uniformBirdFinish_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (n : ℕ) (i j : Fin n)
    (hn : m.index 0 = n) (hi : m.index 4 = i.val) (hj : m.index 5 = j.val)
    (hm : ∀ p, P (m.data p)) (hzero : P 0) (hneg : P (-m.data 1))
    (hprod : P (-m.data 1 * m.data (m.index 1 + i.val*n + j.val)))
    (hout : P (-m.data 1 * m.data (m.index 1 + i.val*n + j.val) + m.data 2)) :
    ∃ k t, k ≤ 100*(n+1)^2 ∧ Block.Eval (fun s => ∀ p, P (s.data p)) uniformBirdFinish m k t ∧
      t.data (m.index 3 + i.val*n + j.val) = -m.data 1 * m.data (m.index 1 + i.val*n + j.val) + m.data 2 ∧
      (∀ p, 7 ≤ p → p ≠ m.index 3+i.val*n+j.val → t.data p = m.data p) ∧
      birdCellIndexFrame t m := by
  let PP := fun f : ℕ → K => ∀ p, P (f p)
  have hs : CellScratchOK 8 9 10 0 4 5 := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  let cost := i.val * (4*n+5) + 4*j.val + 5
  obtain ⟨a, ha, had, haf, haddr⟩ := cellAddress_spec PP m hm 8 9 10 1 0 4 5 hs
  rw [hi, hj, hn] at ha haddr
  have hav : a.data (a.index 8) = m.data (m.index 1 + i.val*n + j.val) := by rw [had, haddr]
  obtain ⟨b, hb, hb6, hbf, hbi⟩ := birdFinishArithmetic_spec P a (had ▸ hm) hzero
    (by rw [had]; exact hneg) (by rw [hav, had]; exact hprod) (by rw [hav, had]; exact hout)
  rw [hav, had] at hb6
  have fb (p : ℕ) (h8 : p ≠ 8) (h9 : p ≠ 9) (h10 : p ≠ 10) : b.index p = m.index p := by
    rw [hbi]; exact haf p h8 h9 h10
  obtain ⟨c, hc, hcd, hcf, hc8⟩ := cellAddress_spec PP b hb.safe_end 8 9 10 3 0 4 5 hs
  have hn' : b.index 0 = n := (fb 0 (by decide) (by decide) (by decide)).trans hn
  have hi' : b.index 4 = i.val := (fb 4 (by decide) (by decide) (by decide)).trans hi
  have hj' : b.index 5 = j.val := (fb 5 (by decide) (by decide) (by decide)).trans hj
  rw [hn', hi', hj'] at hc hc8
  rw [fb 3 (by decide) (by decide) (by decide)] at hc8
  let t := c.putData (c.index 8) (c.data 6)
  have ht : ∀ p, P (t.data p) := birdScalarPut hc.safe_end _ _ (hc.safe_end 6)
  have hstore : Block.Eval (fun s => ∀ p, P (s.data p)) (.op (.store 8 6)) c 1 t :=
    Block.Eval.op_store c 8 6 hc.safe_end ht
  refine ⟨cost+(5+(cost+1)), t, ?_, ha.seq (hb.seq (hc.seq hstore)), ?_, ?_, ?_⟩
  · have hrow := Nat.mul_le_mul_right (4*n+5) i.isLt.le
    have hcol := j.isLt.le
    dsimp [cost]; nlinarith
  · simp [t, Memory.putData, hc8, hcd, hb6]
  · intro p hp hdest
    simp only [t, Memory.putData, hc8, Function.update_of_ne hdest, hcd]
    rw [hbf p (by omega) (by omega), had]
  · intro p _ h8 h9 h10
    exact (hcf p h8 h9 h10).trans (fb p h8 h9 h10)

/-! A single eligible summation index in Bird's division-free determinant recurrence. -/


def readBirdCell (dst base row col : ℕ) : Block :=
  .seq (cellAddress 8 9 10 base 0 row col) (.op (.load dst 8))

def keepsBirdIndex {K : Type} (m t : Memory K) : Prop :=
  ∀ p, p ≠ 8 → p ≠ 9 → p ≠ 10 → t.index p = m.index p

private theorem keepsBirdIndex.trans {K : Type} {m s t : Memory K}
    (h : keepsBirdIndex m s) (g : keepsBirdIndex s t) : keepsBirdIndex m t :=
  fun p h8 h9 h10 => (g p h8 h9 h10).trans (h p h8 h9 h10)

private theorem keepsBirdIndex.small {K : Type} {m s : Memory K} (h : keepsBirdIndex m s)
    (p : ℕ) (hp : p < 8) : s.index p = m.index p := h p (by omega) (by omega) (by omega)

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem birdSafeWrite {P : K → Prop} {m : Memory K}
    (hm : ∀ p, P (m.data p)) (d : ℕ) {v : K} (hv : P v) : ∀ p, P ((m.putData d v).data p) := by
  intro p; by_cases h : p = d <;> simp [Memory.putData, h, hm, hv]

private theorem readBirdCell_spec (P : K → Prop) (m : Memory K) (hm : ∀ p, P (m.data p))
    (dst base row col : ℕ) (hrow : row < 8) (hcol : col < 8)
    (hr : m.index row < m.index 0) (hc : m.index col < m.index 0) :
    ∃ cost t, cost ≤ 20*(m.index 0+1)^2 ∧
      Block.Eval (fun z => ∀ p, P (z.data p)) (readBirdCell dst base row col) m cost t ∧
      t.data = Function.update m.data dst (m.data (m.index base + m.index row*m.index 0 + m.index col)) ∧
      keepsBirdIndex m t := by
  have hs : CellScratchOK 8 9 10 0 row col := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> omega
  obtain ⟨v, ev, hd, indices, ha⟩ :=
    cellAddress_spec (fun f => ∀ p, P (f p)) m hm 8 9 10 base 0 row col hs
  let t := v.putData dst (v.data (v.index 8))
  have hv : ∀ p, P (v.data p) := ev.safe_end
  have e : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.load dst 8)) v 1 t :=
    Block.Eval.op_load _ _ _ hv (birdSafeWrite hv _ (hv _))
  refine ⟨_, t, ?_, ev.seq e, ?_, indices⟩
  · calc
      _ ≤ m.index 0*(4*m.index 0+5) + 4*m.index 0 + 5 + 1 := by gcongr
      _ ≤ _ := by nlinarith
  · simp [t, Memory.putData, hd, ha]

/-- Adds the diagonal and dot-product contributions at an eligible `k`. Matrix
cells and the loop indices survive the three row-major lookups. -/
def uniformBirdTerm : Block :=
  .seq (readBirdCell 5 2 6 6) (.seq (readBirdCell 3 2 4 6) (.seq (readBirdCell 4 1 6 5)
    (.seq (.op (.add 1 1 5)) (.seq (.op (.mul 5 3 4)) (.op (.add 2 2 5))))))

theorem uniformBirdTerm_spec (m : Memory K) (P : K → Prop) (hm : ∀ p, P (m.data p))
    (hi : m.index 4 < m.index 0) (hj : m.index 5 < m.index 0) (hk : m.index 6 < m.index 0)
    (hinput : 7 ≤ m.index 1) (hprevious : 7 ≤ m.index 2)
    (hdiag : P (m.data 1 + m.data (m.index 2 + m.index 6*m.index 0 + m.index 6)))
    (hprod : P (m.data (m.index 2 + m.index 4*m.index 0 + m.index 6) *
                m.data (m.index 1 + m.index 6*m.index 0 + m.index 5)))
    (hdot : P (m.data 2 + m.data (m.index 2 + m.index 4*m.index 0 + m.index 6) *
                m.data (m.index 1 + m.index 6*m.index 0 + m.index 5))) :
    ∃ cost t, cost ≤ 100*(m.index 0+1)^2 ∧
      Block.Eval (fun s => ∀ p, P (s.data p)) uniformBirdTerm m cost t ∧
      t.data 1 = m.data 1 + m.data (m.index 2 + m.index 6*m.index 0 + m.index 6) ∧
      t.data 2 = m.data 2 + m.data (m.index 2 + m.index 4*m.index 0 + m.index 6) *
                       m.data (m.index 1 + m.index 6*m.index 0 + m.index 5) ∧
      (∀ p, 7 ≤ p → t.data p = m.data p) ∧
      (∀ p, p ≠ 8 → p ≠ 9 → p ≠ 10 → t.index p = m.index p) := by
  let fkk := m.data (m.index 2 + m.index 6*m.index 0 + m.index 6)
  let fik := m.data (m.index 2 + m.index 4*m.index 0 + m.index 6)
  let akj := m.data (m.index 1 + m.index 6*m.index 0 + m.index 5)
  obtain ⟨c1,v1,hc1,e1,d1,i1⟩ := readBirdCell_spec P m hm 5 2 6 6 (by decide) (by decide) hk hk
  change v1.data = Function.update m.data 5 fkk at d1
  obtain ⟨c2,v2,hc2,e2,d2,i2⟩ := readBirdCell_spec P v1 e1.safe_end 3 2 4 6
    (by decide) (by decide)
    (by simpa only [i1.small 4 (by decide), i1.small 0 (by decide)] using hi)
    (by simpa only [i1.small 6 (by decide), i1.small 0 (by decide)] using hk)
  have i02 := i1.trans i2
  have large1 (p : ℕ) (hp : 7 ≤ p) : v1.data p = m.data p := by
    rw [d1, Function.update_of_ne (by omega : p ≠ 5)]
  rw [i1.small 2 (by decide), i1.small 4 (by decide), i1.small 0 (by decide),
    i1.small 6 (by decide), large1 _ (by omega)] at d2
  change v2.data = Function.update v1.data 3 fik at d2
  have large2 (p : ℕ) (hp : 7 ≤ p) : v2.data p = m.data p := by
    rw [d2, Function.update_of_ne (by omega : p ≠ 3), large1 p hp]
  obtain ⟨c3,v3,hc3,e3,d3,i3⟩ := readBirdCell_spec P v2 e2.safe_end 4 1 6 5
    (by decide) (by decide)
    (by simpa only [i02.small 6 (by decide), i02.small 0 (by decide)] using hk)
    (by simpa only [i02.small 5 (by decide), i02.small 0 (by decide)] using hj)
  rw [i02.small 1 (by decide), i02.small 6 (by decide), i02.small 0 (by decide),
    i02.small 5 (by decide), large2 _ (by omega)] at d3
  change v3.data = Function.update v2.data 4 akj at d3
  let t4 := v3.putData 1 (v3.data 1 + v3.data 5)
  let t5 := t4.putData 5 (t4.data 3 * t4.data 4)
  let t6 := t5.putData 2 (t5.data 2 + t5.data 5)
  have diag : v3.data 1 + v3.data 5 = m.data 1 + fkk := by simp [d3,d2,d1]
  have mult : t4.data 3 * t4.data 4 = fik*akj := by simp [t4,Memory.putData,d3,d2,d1]
  have dot : t5.data 2 + t5.data 5 = m.data 2 + fik*akj := by
    simp [t5,t4,Memory.putData,d3,d2,d1]
  have e4 : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.add 1 1 5)) v3 1 t4 :=
    Block.Eval.op_add _ _ _ _ e3.safe_end (birdSafeWrite e3.safe_end _ (diag ▸ hdiag))
  have e5 : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.mul 5 3 4)) t4 1 t5 :=
    Block.Eval.op_mul _ _ _ _ e4.safe_end (birdSafeWrite e4.safe_end _ (mult ▸ hprod))
  have e6 : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.add 2 2 5)) t5 1 t6 :=
    Block.Eval.op_add _ _ _ _ e5.safe_end (birdSafeWrite e5.safe_end _ (dot ▸ hdot))
  refine ⟨_,t6, ?_, e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6)))), ?_, ?_, ?_, i02.trans i3⟩
  · rw [i1.small 0 (by decide)] at hc2
    rw [i02.small 0 (by decide)] at hc3
    nlinarith
  · simpa [t6,t5,t4,Memory.putData,Function.update_apply] using diag
  · simpa [t6,Memory.putData,Function.update_apply] using dot
  · intro p hp
    have h1 : p ≠ 1 := by omega
    have h2 : p ≠ 2 := by omega
    have h3 : p ≠ 3 := by omega
    have h4 : p ≠ 4 := by omega
    have h5 : p ≠ 5 := by omega
    simp [t6,t5,t4,Memory.putData,h1,h2,h3,h4,h5,d3,d2,d1]

/-! A dimension-independent RAM program for one cell of the Bird determinant iteration. -/



structure BirdScanInv {K : Type} [CommRing K] (P : K → Prop)
    (m : Memory K) (n : ℕ) (i j : Fin n) (c : ℕ) (s : Memory K) : Prop where
  valid : ∀ a, P (s.data a)
  counter : s.index 6 = c
  memory : ∀ a, 7 ≤ a → s.data a = m.data a
  frame : birdCellIndexFrame s m
  diag : s.data 1 = ∑ k ∈ birdCut i c, uniformMatrix n (m.index 2) m k k
  dot : s.data 2 = ∑ k ∈ birdCut i c,
    uniformMatrix n (m.index 2) m i k * uniformMatrix n (m.index 1) m k j

theorem birdCell_frame_small {K : Type*} {s m : Memory K} (h : birdCellIndexFrame s m)
    (p : ℕ) (hp : p < 6) : s.index p = m.index p := h p (by omega) (by omega) (by omega) (by omega)

private theorem scanAdvance {K : Type} [CommRing K] {P : K → Prop}
    {m : Memory K} {n : ℕ} {i j : Fin n} {c : ℕ} (s : Memory K)
    (hgood : ∀ a, P (s.data a)) (hcounter : s.index 6 = c)
    (hmem : ∀ a, 7 ≤ a → s.data a = m.data a) (hframe : birdCellIndexFrame s m)
    (hd : s.data 1 = ∑ k ∈ birdCut i (c+1), uniformMatrix n (m.index 2) m k k)
    (hp : s.data 2 = ∑ k ∈ birdCut i (c+1),
      uniformMatrix n (m.index 2) m i k * uniformMatrix n (m.index 1) m k j) :
    BirdScanInv P m n i j (c+1) (s.putIndex 6 (s.index 6+1)) := by
  refine ⟨hgood, by simp [Memory.putIndex, hcounter], hmem, ?_, hd, hp⟩
  intro p h6 h8 h9 h10
  simp only [Memory.putIndex, Function.update_of_ne h6]
  exact hframe p h6 h8 h9 h10

def birdScanBranch : Block := .branch (.addrLT 4 6) uniformBirdTerm .skip

theorem birdScanCallback {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (n : ℕ) (i j : Fin n) (hn : m.index 0 = n)
    (hi : m.index 4 = i.val) (hj : m.index 5 = j.val)
    (hA : 7 ≤ m.index 1) (hF : 7 ≤ m.index 2)
    (hreg : ∀ r : BirdRegister n, P (r.read (uniformMatrix n (m.index 1) m) (uniformMatrix n (m.index 2) m)))
    (c : ℕ) (hc : c < n) (s : Memory K) (ih : BirdScanInv P m n i j c s) :
    ∃ t cost, cost ≤ 100*(n+1)^2 + 2 ∧
      Block.Eval (fun z => ∀ a, P (z.data a)) birdScanBranch s cost t ∧
      BirdScanInv P m n i j (c+1) (t.putIndex 6 (t.index 6+1)) := by
  let A := uniformMatrix n (m.index 1) m
  let F := uniformMatrix n (m.index 2) m
  let k : Fin n := ⟨c,hc⟩
  have sn := (birdCell_frame_small ih.frame 0 (by decide)).trans hn
  have si := (birdCell_frame_small ih.frame 4 (by decide)).trans hi
  have sj := (birdCell_frame_small ih.frame 5 (by decide)).trans hj
  have sa := birdCell_frame_small ih.frame 1 (by decide)
  have sf := birdCell_frame_small ih.frame 2 (by decide)
  by_cases he : i.val < c
  · have fkk : s.data (s.index 2+s.index 6*s.index 0+s.index 6) = F k k := by
      rw [sf, ih.counter, sn]; exact ih.memory _ (by omega)
    have fik : s.data (s.index 2+s.index 4*s.index 0+s.index 6) = F i k := by
      rw [sf, si, sn, ih.counter]; exact ih.memory _ (by omega)
    have akj : s.data (s.index 1+s.index 6*s.index 0+s.index 5) = A k j := by
      rw [sa, ih.counter, sn, sj]; exact ih.memory _ (by omega)
    have hd : s.data 1 + F k k = ∑ a ∈ birdCut i (c+1), F a a := by
      rw [ih.diag, birdCut_succ_yes i hc he, Finset.sum_insert (notMem_birdCut i hc), add_comm]
    have hp : s.data 2 + F i k * A k j = ∑ a ∈ birdCut i (c+1), F i a * A a j := by
      rw [ih.dot, birdCut_succ_yes i hc he, Finset.sum_insert (notMem_birdCut i hc), add_comm]
    obtain ⟨cost, t, hcost, hrun, hd', hp', hdata, hidx⟩ := uniformBirdTerm_spec s P ih.valid
      (si ▸ sn ▸ i.isLt) (sj ▸ sn ▸ j.isLt) (ih.counter ▸ sn ▸ hc) (sa ▸ hA) (sf ▸ hF)
      (by rw [fkk, hd]; exact hreg (.diagonal _)) (by rw [fik, akj]; exact hreg (.product i k j))
      (by rw [fik, akj, hp]; exact hreg (.dotPartial _ i j))
    rw [sn] at hcost
    refine ⟨t, 1+cost+1, by omega, .branchTrue (by simpa [Cond.test, si, ih.counter]) hrun, ?_⟩
    apply scanAdvance t hrun.safe_end
    · exact (hidx 6 (by decide) (by decide) (by decide)).trans ih.counter
    · intro a ha; exact (hdata a ha).trans (ih.memory a ha)
    · intro p h6 h8 h9 h10; exact (hidx p h8 h9 h10).trans (ih.frame p h6 h8 h9 h10)
    · simpa only [hd', fkk] using hd
    · simpa only [hp', fik, akj] using hp
  · refine ⟨s, 1, by omega, .branchFalse (by simp [Cond.test, si, ih.counter, he]) (.skip ih.valid), ?_⟩
    exact scanAdvance s ih.valid ih.counter ih.memory ih.frame
      (by rw [birdCut_succ_no i he]; exact ih.diag) (by rw [birdCut_succ_no i he]; exact ih.dot)

/-! A dimension-independent RAM program for one cell of the Bird determinant iteration. -/



/-- A complete cell program. Its constants and instructions do not depend on `n`. -/
def uniformBirdCell : Block :=
  .seq (.op (.const 1 0)) (.seq (.op (.const 2 0)) (.seq (.forRange 6 0 birdScanBranch) uniformBirdFinish))

theorem uniformBirdCell_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (n : ℕ) (i j : Fin n) (hn : m.index 0 = n)
    (hi : m.index 4 = i.val) (hj : m.index 5 = j.val)
    (hA : 7 ≤ m.index 1) (hF : 7 ≤ m.index 2) (_hW : 7 ≤ m.index 3)
    (hm : ∀ p, P (m.data p))
    (hreg : ∀ r : BirdRegister n, P (r.read (uniformMatrix n (m.index 1) m) (uniformMatrix n (m.index 2) m))) :
    ∃ cost t, cost ≤ 1000*(n+1)^4 ∧ Block.Eval (fun z => ∀ a, P (z.data a)) uniformBirdCell m cost t ∧
      t.data (m.index 3+i.val*n+j.val) = BirdDet.Spec.stepEntry
        (uniformMatrix n (m.index 1) m) (uniformMatrix n (m.index 2) m) i j ∧
      (∀ p, 7 ≤ p → p ≠ m.index 3+i.val*n+j.val → t.data p = m.data p) ∧
      birdCellIndexFrame t m := by
  let A := uniformMatrix n (m.index 1) m
  let F := uniformMatrix n (m.index 2) m
  have hz : P (0:K) := by simpa [BirdRegister.read] using hreg (.diagonal ∅)
  let a := m.putData 1 (0:K)
  let b := a.putData 2 (0:K)
  have ha : ∀ p, P (a.data p) := birdScalarPut hm _ _ hz
  have hb : ∀ p, P (b.data p) := birdScalarPut ha _ _ hz
  have h1 : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.const 1 0)) m 1 a := by
    simpa [a] using Block.Eval.op_const m 1 0 hm (show ∀p, P ((m.putData 1 ((0:ℚ):K)).data p) by simpa using ha)
  have h2 : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.const 2 0)) a 1 b := by
    simpa [b] using Block.Eval.op_const a 2 0 ha (show ∀p, P ((a.putData 2 ((0:ℚ):K)).data p) by simpa using hb)
  have hinit : BirdScanInv P m n i j 0 (b.putIndex 6 0) := by
    refine ⟨hb, by simp [Memory.putIndex], ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp [b,a,Memory.putData,Memory.putIndex,Function.update_of_ne (by omega : p ≠ 2),
        Function.update_of_ne (by omega : p ≠ 1)]
    · intro p hp _ _ _; simp [b,a,Memory.putData,Memory.putIndex,Function.update_of_ne hp]
    · simp [b,a,Memory.putData,Memory.putIndex]
    · simp [b,a,Memory.putData,Memory.putIndex]
  obtain ⟨s, ks, hks, hs, hstate⟩ := Block.Eval.forRange_invariant (body := birdScanBranch)
    6 0 n (100*(n+1)^2+2) (BirdScanInv P m n i j) b hb hinit
    (fun _ s h => ⟨h.valid, h.counter, (birdCell_frame_small h.frame 0 (by decide)).trans hn⟩)
    (birdScanCallback P m n i j hn hi hj hA hF hreg)
  have dsum : s.data 1 = ∑ k ∈ Finset.Ioi i, F k k := by simpa [F] using hstate.diag
  have psum : s.data 2 = ∑ k ∈ Finset.Ioi i, F i k * A k j := by simpa [F,A] using hstate.dot
  have sb := birdCell_frame_small hstate.frame 1 (by decide)
  have sw := birdCell_frame_small hstate.frame 3 (by decide)
  have sij : s.data (s.index 1+i.val*n+j.val) = A i j := by
    rw [sb]; exact hstate.memory _ (by omega)
  obtain ⟨kf,t,hkf,hf,hres,hmf,hif⟩ := uniformBirdFinish_spec P s n i j
    ((birdCell_frame_small hstate.frame 0 (by decide)).trans hn)
    ((birdCell_frame_small hstate.frame 4 (by decide)).trans hi)
    ((birdCell_frame_small hstate.frame 5 (by decide)).trans hj) hstate.valid hz
    (by rw [dsum]; exact hreg (.negDiagonal (Finset.Ioi i)))
    (by rw [dsum,sij]; exact hreg (.diagonalProduct (Finset.Ioi i) i j))
    (by rw [dsum,sij,psum]; exact hreg (.output (Finset.Ioi i) (Finset.Ioi i) i j))
  refine ⟨1+(1+(ks+kf)), t, ?_, h1.seq (h2.seq (hs.seq hf)), ?_, ?_, ?_⟩
  · nlinarith [Nat.zero_le (n^4), Nat.zero_le (n^3), Nat.zero_le (n^2)]
  · rw [← sw]; exact hres.trans (by rw [dsum,sij,psum, BirdDet.Spec.stepEntry_eq]; rfl)
  · intro p hp hend
    exact (hmf p hp (sw ▸ hend)).trans (hstate.memory p hp)
  · intro p h6 h8 h9 h10; exact (hif p h6 h8 h9 h10).trans (hstate.frame p h6 h8 h9 h10)

def determinantScratch (p : ℕ) := [2,3,4,5,6,7,8,9,10,13].contains p

/-- The address-bank frame applies to the original safe run itself. -/
theorem uniformDet_address_frame {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P : Memory K → Prop} {m t : Memory K} {k : ℕ}
    (run : Block.Eval P (uniformDetBlock uniformBirdCell) m k t) (p : ℕ)
    (hp : p ∉ ({2,3,4,5,6,7,8,9,10,13} : Finset ℕ)) : t.index p = m.index p := by
  apply run.address_frame_of_list determinantScratch (by rfl) (by rfl)
  simpa [determinantScratch] using hp

/-! Fixed RAM initialization from the ordinary row-major determinant input. -/


/-- Reserve three consecutive, disjoint `n × n` tables above the input and scratch region. -/
def birdReserveBases : Block :=
  .seq (.op (.addrConst 14 0)) (.seq (.op (.addrConst 15 7))
    (.seq (cellAddress 1 8 9 15 0 0 14)
      (.seq (cellAddress 11 8 9 1 0 0 14) (cellAddress 12 8 9 11 0 0 14))))

def reserveCost (n : ℕ) := n*(4*n+5)+5

theorem reserve_one {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (n d b : ℕ) (hN : m.index 0=n) (hzero : m.index 14=0)
    (hs : ∀ p, P (m.data p)) (hd : CellScratchOK d 8 9 0 0 14) :
    ∃ t, Block.Eval (fun z => ∀ p, P (z.data p)) (cellAddress d 8 9 b 0 0 14) m (reserveCost n) t ∧
      t.data = m.data ∧ (∀ p, p ≠ d → p ≠ 8 → p ≠ 9 → t.index p=m.index p) ∧
      t.index d = m.index b + n*n := by
  obtain ⟨t, he, hdata, hi, hd⟩ := cellAddress_spec (fun f => ∀ p, P (f p)) m hs d 8 9 b 0 0 14 hd
  exact ⟨t, by simpa [reserveCost,hN,hzero] using he, hdata, hi, by simpa [hN,hzero] using hd⟩

theorem birdReserveBases_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (n : ℕ) (hN : m.index 0=n) (hs : ∀ p, P (m.data p)) :
    ∃ t, Block.Eval (fun z => ∀ p, P (z.data p)) birdReserveBases m (2+3*(n*(4*n+5)+5)) t ∧
      t.data = m.data ∧ t.index 0=n ∧ t.index 1=n*n+7 ∧ t.index 11=2*(n*n)+7 ∧
      t.index 12=3*(n*n)+7 ∧ t.index 14=0 := by
  let a := m.putIndex 14 0
  let b := a.putIndex 15 7
  have ea : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.addrConst 14 0)) m 1 a :=
    Block.Eval.op_addrConst _ _ _ hs hs
  have eb : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.addrConst 15 7)) a 1 b :=
    Block.Eval.op_addrConst _ _ _ hs hs
  have b0 : b.index 0 = n := by simp [b,a,hN]
  have b14 : b.index 14 = 0 := by simp [b,a]
  have b15 : b.index 15 = 7 := by simp [b]
  obtain ⟨u, eu, du, fu, u1⟩ := reserve_one P b n 1 15 b0 b14 hs (by simp [CellScratchOK])
  have u0 := (fu 0 (by decide) (by decide) (by decide)).trans b0
  have u14 := (fu 14 (by decide) (by decide) (by decide)).trans b14
  obtain ⟨v, ev, dv, fv, v11⟩ := reserve_one P u n 11 1 u0 u14 eu.safe_end (by simp [CellScratchOK])
  have v0 := (fv 0 (by decide) (by decide) (by decide)).trans u0
  have v14 := (fv 14 (by decide) (by decide) (by decide)).trans u14
  obtain ⟨t, et, dt, ft, t12⟩ := reserve_one P v n 12 11 v0 v14 ev.safe_end (by simp [CellScratchOK])
  rw [b15] at u1
  rw [u1] at v11
  rw [v11] at t12
  refine ⟨t, ?_, dt.trans (dv.trans du), (ft 0 (by decide) (by decide) (by decide)).trans v0, ?_, ?_, ?_,
    (ft 14 (by decide) (by decide) (by decide)).trans v14⟩
  · have h := ea.seq (eb.seq (eu.seq (ev.seq et)))
    unfold birdReserveBases
    convert h using 1
    unfold reserveCost; omega
  · rw [ft 1 (by decide) (by decide) (by decide), fv 1 (by decide) (by decide) (by decide), u1]; omega
  · rw [ft 11 (by decide) (by decide) (by decide),v11]; omega
  · omega

/-- Copy scalar address 8 to scalar address 9 and advance both address registers. -/
def copyEntry : Block :=
  .seq (.op (.load 0 8)) (.seq (.op (.store 9 0)) (.seq (.op (.incr 8 8)) (.op (.incr 9 9))))

/-- The source begins at zero and the destination cursor begins at the reserved input base. -/
def birdCopyInput : Block :=
  .seq (.op (.addrConst 8 0)) (.seq (.op (.addrCopy 9 1)) (.loop (.addrLT 9 11) copyEntry))

private structure CopyFrame {K : Type} (P : K → Prop) (base count k : ℕ) (start s : Memory K) : Prop where
  safe : ∀ p, P (s.data p)
  src : s.index 8 = k
  dst : s.index 9 = base+k
  keep : ∀ p, p ≠ 8 → p ≠ 9 → s.index p = start.index p
  copied : ∀ j < k, s.data (base+j) = start.data j
  pending : ∀ j, k ≤ j → j < count → s.data j = start.data j

private theorem copy_put_safe {K : Type} {P : K → Prop} (m : Memory K) (d : ℕ) (x : K)
    (hm : ∀ j, P (m.data j)) (hx : P x) : ∀ j, P ((m.putData d x).data j) := by
  intro j
  by_cases h : j = d
  · subst j; simpa using hx
  · simpa [h] using hm j

theorem birdCopyInput_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (base count : ℕ)
    (hb : m.index 1=base) (he : m.index 11=base+count) (hlo : count+1 ≤ base)
    (hs : ∀ j, P (m.data j)) :
    ∃ t, Block.Eval (fun z => ∀ p, P (z.data p)) birdCopyInput m (6*count+3) t ∧
      (∀ j < count, t.data (base+j) = m.data j) ∧ (∀ p, p≠8 → p≠9 → t.index p=m.index p) := by
  let a := m.putIndex 8 0
  let b := a.putIndex 9 (a.index 1)
  let I := fun k s => CopyFrame P base count k m s
  have ia : I 0 b := by
    refine ⟨hs, by simp [b,a], by simp [b,a,hb], ?_, by simp, fun _ _ _ => rfl⟩
    intro p h8 h9; simp [b,a,h8,h9]
  have step (k : ℕ) (hk : k < count) (s : Memory K) (h : I k s) :
      (Cond.addrLT 9 11).test s = true ∧
        ∃ t, Block.Eval (fun z => ∀ p, P (z.data p)) copyEntry s 4 t ∧ I (k+1) t := by
    refine ⟨?_, ?_⟩
    · have h11 := (h.keep 11 (by decide) (by decide)).trans he
      simp [Cond.test,h.dst,h11,hk]
    · let u := s.putData 0 (s.data (s.index 8))
      let v := u.putData (u.index 9) (u.data 0)
      let w := v.putIndex 8 (v.index 8+1)
      let t := w.putIndex 9 (w.index 9+1)
      have us : ∀ p, P (u.data p) := copy_put_safe s _ _ h.safe (h.safe _)
      have vs : ∀ p, P (v.data p) := copy_put_safe u _ _ us (us _)
      have e₁ : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.load 0 8)) s 1 u :=
        Block.Eval.op_load _ _ _ h.safe us
      have e₂ : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.store 9 0)) u 1 v :=
        Block.Eval.op_store _ _ _ us vs
      have e₃ : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.incr 8 8)) v 1 w :=
        Block.Eval.op_incr _ _ _ vs vs
      have e₄ : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.incr 9 9)) w 1 t :=
        Block.Eval.op_incr _ _ _ vs vs
      have write : t.data (base+k) = m.data k := by
        simp [t,w,v,u,h.dst,h.src,h.pending k (by omega) hk]
      have keep (j : ℕ) (h0 : j≠0) (hd : j≠base+k) : t.data j=s.data j := by
        simp [t,w,v,u,h.dst,hd,h0]
      refine ⟨t, e₁.seq (e₂.seq (e₃.seq e₄)), vs, by simp [t,w,v,u,h.src],
        by simp [t,w,v,u,h.dst,Nat.add_assoc], ?_, ?_, ?_⟩
      · intro p h8 h9; simp [t,w,v,u,h8,h9,h.keep p h8 h9]
      · intro j hj
        by_cases eq : j=k
        · simpa [eq] using write
        · exact (keep _ (by omega) (by omega)).trans (h.copied j (by omega))
      · intro j hlow hj
        exact (keep _ (by omega) (by omega)).trans (h.pending j (by omega) hj)
  have stop (t : Memory K) (ht : I count t) :
      (Cond.addrLT 9 11).test t = false ∧ ∀ p, P (t.data p) := by
    have h11 := (ht.keep 11 (by decide) (by decide)).trans he
    exact ⟨by simp [Cond.test,ht.dst,h11], ht.safe⟩
  obtain ⟨t, et, ht⟩ := Block.Eval.loop_invariant_exact I b count 4 ia step stop
  have ea : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.addrConst 8 0)) m 1 a :=
    Block.Eval.op_addrConst _ _ _ hs hs
  have eb : Block.Eval (fun z => ∀ p, P (z.data p)) (.op (.addrCopy 9 1)) a 1 b :=
    Block.Eval.op_addrCopy _ _ _ hs hs
  refine ⟨t, ?_, ht.copied, ht.keep⟩
  unfold birdCopyInput
  convert ea.seq (eb.seq et) using 1
  omega

/-- A dimension-independent block packing the unmodified input matrix into the
read-only table consumed by the uniform Bird determinant loops. -/
def birdInputBlock : Block := .seq birdReserveBases birdCopyInput

/-- Exact operation count (including all control steps and address arithmetic). -/
def birdInputCost (n : ℕ) : ℕ := 18*n^2 + 15*n + 20

theorem birdInputBlock_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (n : ℕ) (flat : List K) (hs : ∀ p : ℕ, P (flat[p]?.getD 0)) :
    let m := (start [n] flat).memory
    ∃ t, Block.Eval (fun z => ∀ p, P (z.data p)) birdInputBlock m (birdInputCost n) t ∧
      t.index 0=n ∧ t.index 1=n*n+7 ∧ t.index 11=2*(n*n)+7 ∧
      t.index 12=3*(n*n)+7 ∧ t.index 14=0 ∧
      (∀ k < n*n, t.data (t.index 1+k) = flat[k]?.getD 0) ∧
      uniformMatrix n (t.index 1) t = (fun i j => flat[i.val*n+j.val]?.getD 0) := by
  let m := (start [n] flat).memory
  obtain ⟨u, eu, udata, u0, u1, u11, u12, u14⟩ := birdReserveBases_spec P m n rfl hs
  have e11 : u.index 11 = (n*n+7)+n*n := by omega
  obtain ⟨t,et,hcopy,keep⟩ := birdCopyInput_spec P u (n*n+7) (n*n) u1 e11 (by omega) eu.safe_end
  have t1 := (keep 1 (by decide) (by decide)).trans u1
  have copied (k : ℕ) (hk : k<n*n) : t.data (t.index 1+k) = flat[k]?.getD 0 := by
    rw [t1,hcopy k hk,udata]
    rfl
  refine ⟨t, ?_, (keep 0 (by decide) (by decide)).trans u0, t1,
    (keep 11 (by decide) (by decide)).trans u11, (keep 12 (by decide) (by decide)).trans u12,
    (keep 14 (by decide) (by decide)).trans u14, copied, ?_⟩
  · unfold birdInputBlock birdInputCost
    convert eu.seq et using 1
    ring
  · ext i j
    have h : i.val*n+j.val<n*n := calc
      _ < i.val*n+n := Nat.add_lt_add_left j.isLt _
      _ = (i.val+1)*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right _ i.isLt
    simpa [uniformMatrix,Nat.add_assoc] using copied _ h

/-! ## Standalone Uniform `OrderedFieldRAM.Program` for Determinant Evaluation -/

private theorem list_flatten_getElem?_eq_det {α : Type*} {m d : Nat}
    (rows : Fin m → List α) (hlen : ∀ i : Fin m, (rows i).length = d)
    {r c : Nat} (hr : r < m) (hc : c < d) :
    (List.ofFn rows).flatten[r * d + c]? = (rows ⟨r, hr⟩)[c]? := by
  induction m generalizing r with
  | zero => exact (Nat.not_lt_zero _ hr).elim
  | succ m ih =>
    simp only [List.ofFn_succ, List.flatten_cons]
    cases r with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [List.getElem?_append_left (by rw [hlen 0]; exact hc)]
      rfl
    | succ r =>
      have hr' : r < m := Nat.lt_of_succ_lt_succ hr
      have hge : (rows 0).length ≤ (r + 1) * d + c := by
        rw [hlen 0]; rw [Nat.succ_mul]; omega
      rw [List.getElem?_append_right hge]
      have hsub : (r + 1) * d + c - (rows 0).length = r * d + c := by
        rw [hlen 0, Nat.succ_mul]; omega
      rw [hsub]
      exact ih (fun i => rows i.succ) (fun i => hlen i.succ) hr'

theorem matrixEntries_getElem?_row_col {K : Type*} {n : Nat}
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (matrixEntries A)[i.val * n + j.val]? = some (A i j) := by
  unfold matrixEntries
  rw [list_flatten_getElem?_eq_det (fun r : Fin n => List.ofFn (A r))
    (fun r => List.length_ofFn) i.isLt j.isLt]
  simp [j.isLt]

/-- Main structured block packing `matrixEntries A`, running `uniformDetBlock uniformBirdCell`, and
copying `A.det` from scalar register `6` to output register `0`. -/
def uniformDetMainBlock : Block :=
  .seq birdInputBlock (.seq (uniformDetBlock uniformBirdCell) (.op (.copy 0 6)))

/-- Standalone dimension-independent `OrderedFieldRAM.Program` computing `A.det` in `data[0]` and
halting with `tag = 0`. -/
def uniformDetProgram : Program :=
  uniformDetMainBlock.compile 0 ++ [.halt 0]

private theorem uniformDet_total_steps_le (n : Nat) :
    birdInputCost n + 2000 * (n + 1) ^ 7 + 2 ≤ polyBound 2050 7 n := by
  unfold birdInputCost polyBound
  have h1 : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow 5 (n + 1) (by omega)
  have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ 7 := by
    calc
      (n + 1) ^ 2 = (n + 1) ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 1) ^ 2 * (n + 1) ^ 5 := Nat.mul_le_mul_left _ h1
      _ = (n + 1) ^ 7 := by ring
  have hquad : 18 * n ^ 2 + 15 * n + 22 ≤ 40 * (n + 1) ^ 2 := by nlinarith
  nlinarith

/-- General scalar-predicate-preserving trace theorem for `uniformDetProgram`. -/
theorem uniformDetProgram_safe {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) {n : Nat} (A : Matrix (Fin n) (Fin n) K)
    (hP0 : P 0) (hP1 : P 1) (hPneg : ∀ x, P x → P (-x))
    (hinput : ∀ p : Nat, P ((matrixEntries A)[p]?.getD 0))
    (hreg : ∀ k < n, ∀ r : BirdRegister n, P (r.read A (birdLayer A k))) :
    ∃ (k : Nat) (tr : Fin (k + 1) → State K),
      Trace uniformDetProgram (start [n] (matrixEntries A)) k tr ∧
      k ≤ polyBound 2050 7 n ∧
      (∀ idx, (tr idx).memory.AllData P) ∧
      (tr (Fin.last k)).output = some 0 ∧
      (tr (Fin.last k)).data 0 = A.det := by
  obtain ⟨t₁, e₁, hi0, hi1, hi11, hi12, hi14, _, hmat⟩ :=
    birdInputBlock_spec P n (matrixEntries A) hinput
  have hmat_eq : uniformMatrix n (t₁.index 1) t₁ = A := by
    rw [hmat]
    ext i j
    rw [matrixEntries_getElem?_row_col A i j]
    rfl
  obtain ⟨t₂, k₂, hk₂, e₂, hdet₂, _⟩ :=
    uniformDetBlock_spec uniformBirdCell uniformBirdCell_spec P t₁ n
      hi0 (by omega) (by omega) (by omega) hi14 e₁.safe_end hP0 hP1 hPneg
      (by rw [hmat_eq]; exact hreg)
  rw [hmat_eq] at hdet₂
  let t₃ := t₂.putData 0 (t₂.data 6)
  have ht₃_safe : t₃.AllData P := Memory.AllData.putData e₂.safe_end 0 (e₂.safe_end 6)
  have e₃ : Block.Eval (Memory.AllData P) (.op (.copy 0 6)) t₂ 1 t₃ :=
    Block.Eval.op_copy t₂ 0 6 e₂.safe_end ht₃_safe
  have emain : Block.Eval (Memory.AllData P) uniformDetMainBlock
      (start [n] (matrixEntries A)).memory (birdInputCost n + (k₂ + 1)) t₃ :=
    e₁.seq (e₂.seq e₃)
  have hcode_all := CodeAt.whole uniformDetProgram
  have hcode_main : CodeAt uniformDetProgram 0 (uniformDetMainBlock.compile 0) := hcode_all.left
  have hhalt_at : uniformDetProgram[uniformDetMainBlock.size]? = some (.halt 0) := by
    have w1 := hcode_all.right
    rw [Nat.zero_add, Block.length_compile] at w1
    exact w1.head
  have hexec_main : Execution uniformDetProgram (fun st => st.memory.AllData P)
      (start [n] (matrixEntries A)) (birdInputCost n + (k₂ + 1))
      (t₃.atPC uniformDetMainBlock.size) := by
    have h0 : (start [n] (matrixEntries A)).memory.atPC 0 = start [n] (matrixEntries A) := rfl
    have hc := emain.compile_correct hcode_main
    rwa [h0, Nat.zero_add] at hc
  let st_final : State K := ⟨uniformDetMainBlock.size, t₃.data, t₃.index, some 0⟩
  have hexec_halt : Execution uniformDetProgram (fun st => st.memory.AllData P)
      (t₃.atPC uniformDetMainBlock.size) 1 st_final :=
    Execution.halt_at hhalt_at ht₃_safe ht₃_safe
  obtain ⟨tr, htr, hend, hsafe⟩ := (hexec_main.append hexec_halt).to_trace
  refine ⟨_, tr, htr, ?_, hsafe, ?_, ?_⟩
  · have hbound := uniformDet_total_steps_le n
    omega
  · rw [hend]
  · rw [hend]
    change (t₂.putData 0 (t₂.data 6)).data 0 = A.det
    rw [Memory.putData_same, hdet₂]

/-- **Uniform Ordered-Field Determinant Theorem**:
One fixed `OrderedFieldRAM.Program` (`uniformDetProgram`) computes `A.det` in `data[0]` in at most
`polyBound 2050 7 n` steps for every `n × n` matrix over every ordered field `K : Type`. -/
theorem uniformDetProgram_orderedField {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : Nat} (A : Matrix (Fin n) (Fin n) K) :
    ∃ (k : Nat) (tr : Fin (k + 1) → State K),
      Trace uniformDetProgram (start [n] (matrixEntries A)) k tr ∧
      k ≤ polyBound 2050 7 n ∧
      (tr (Fin.last k)).output = some 0 ∧
      (tr (Fin.last k)).data 0 = A.det := by
  obtain ⟨k, tr, htr, hk, _, hout, hdet⟩ :=
    uniformDetProgram_safe (fun _ => True) A trivial trivial (fun _ _ => trivial)
      (fun _ => trivial) (fun _ _ _ => trivial)
  exact ⟨k, tr, htr, hk, hout, hdet⟩

/-- **Uniform Rational Determinant Theorem with Polynomial Intermediate Bit-Size Bounds**:
`uniformDetProgram` computes `A.det` in `≤ polyBound 2050 7 n` steps while keeping every scalar
register across the entire execution bounded by `polyBound 11 4 (totalBits (matrixEntries A))`
bits. -/
theorem uniformDetProgram_rational {n : Nat} (A : Matrix (Fin n) (Fin n) ℚ) :
    ∃ (k : Nat) (tr : Fin (k + 1) → State ℚ),
      Trace uniformDetProgram (start [n] (matrixEntries A)) k tr ∧
      k ≤ polyBound 2050 7 n ∧
      (∀ idx, scalarBound (polyBound 11 4 (totalBits (matrixEntries A))) (tr idx)) ∧
      (tr (Fin.last k)).output = some 0 ∧
      (tr (Fin.last k)).data 0 = A.det := by
  let T := totalBits (matrixEntries A)
  let M := polyBound 11 4 T
  have hpow1 : 1 ≤ (T + 1) ^ 4 := Nat.one_le_pow 4 (T + 1) (by omega)
  have hpow1_4 : (T + 1) ^ 1 ≤ (T + 1) ^ 4 :=
    Nat.pow_le_pow_right (by omega : 1 ≤ T + 1) (by decide : 1 ≤ 4)
  have hT3_le_M : T + 3 ≤ M := by
    have h1 : T + 3 ≤ 3 * (T + 1) ^ 1 := by rw [pow_one]; omega
    have h2 : 3 * (T + 1) ^ 1 ≤ 11 * (T + 1) ^ 4 :=
      (Nat.mul_le_mul_left 3 hpow1_4).trans (Nat.mul_le_mul_right _ (by decide))
    exact h1.trans h2
  have h3_le_M : 3 ≤ M := le_trans (by omega : 3 ≤ T + 3) hT3_le_M
  have hinput (p : Nat) : ratBits ((matrixEntries A)[p]?.getD 0) ≤ M := by
    cases hp : (matrixEntries A)[p]? with
    | none => simpa [ratBits_zero] using h3_le_M
    | some q =>
      exact (member_bits_le_totalBits (List.mem_of_getElem? hp)).trans
        ((Nat.le_add_right T 3).trans hT3_le_M)
  have hA_bits (i j : Fin n) : ratBits (A i j) ≤ T + 3 :=
    (member_bits_le_totalBits
      (List.mem_of_getElem? (matrixEntries_getElem?_row_col A i j))).trans
      (Nat.le_add_right T 3)
  have hreg (k : Nat) (hk : k < n) (r : BirdRegister n) :
      ratBits (r.read A (birdLayer A k)) ≤ M := by
    have hn_pos : 1 ≤ n := by omega
    have hlen_mat : (matrixEntries A).length = n * n := by
      unfold matrixEntries
      rw [List.length_flatten, List.map_ofFn]
      simp [List.sum_ofFn]
    have hn_le_T : n ≤ T := by
      have hnn : n ≤ n * n := Nat.le_mul_of_pos_right n hn_pos
      rw [← hlen_mat] at hnn
      exact hnn.trans (entry_count_le_totalBits (matrixEntries A))
    have hb := birdRegister_bits A hA_bits k r
    have hfactor1 : n + (T + 3) + 2 * (T + 3) * n ^ 2 + 3 ≤ 8 * (T + 1) ^ 3 := by
      have hT3 : T + 3 ≤ 3 * (T + 1) := by omega
      have hn2 : n ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hn_le_T 2
      have hprod : 2 * (T + 3) * n ^ 2 ≤ 6 * (T + 1) * T ^ 2 := by
        calc
          2 * (T + 3) * n ^ 2 ≤ 2 * (3 * (T + 1)) * T ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hT3) hn2
          _ = 6 * (T + 1) * T ^ 2 := by ring
      nlinarith
    have hfactor2 : k + 2 ≤ T + 1 := by omega
    calc
      ratBits (r.read A (birdLayer A k))
        ≤ 3 + (n + (T + 3) + 2 * (T + 3) * n ^ 2 + 3) * (k + 2) := hb
      _ ≤ 3 + (8 * (T + 1) ^ 3) * (T + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul hfactor1 hfactor2) 3
      _ = 3 + 8 * (T + 1) ^ 4 := by ring
      _ ≤ 11 * (T + 1) ^ 4 := by omega
  exact uniformDetProgram_safe (fun q => ratBits q ≤ M) A
    (by simpa [ratBits_zero] using h3_le_M)
    (by change ratBits (1 : ℚ) ≤ M; exact h3_le_M)
    (fun x hx => by simpa [ratBits_neg] using hx)
    hinput hreg

end UniformDeterminant

end TruthMines.Core.Optimization
