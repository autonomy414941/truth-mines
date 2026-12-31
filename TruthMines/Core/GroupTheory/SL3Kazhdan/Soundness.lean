/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Nat.Bitwise
public import TruthMines.Core.Verification.PureKernelStreamSoundness
public import TruthMines.Core.GroupTheory.SL3Kazhdan.CertData
public import TruthMines.Core.GroupTheory.SL3Kazhdan.Transvections

/-!
# Mathematical Soundness of the `SL₃(ℤ)` Automorphism-Compressed Kazhdan SOS Certificate

Bridges the pure-kernel `decide +kernel` certificates in `CertData` to `Matrix.SpecialLinearGroup (Fin 3) ℤ` and real quadratic forms:
* `b1Gen : Fin 13 → SL₃(ℤ)` (`b1Gen 0 = 1` and `b1Gen (j + 1) = transvectionSL3 ℤ …`) and
  `b2SL3 : Fin 121 → SL₃(ℤ)` (`Function.Injective b2SL3`);
* `gMatZ : Fin 121 → Fin 121 → ℤ`, proving via the non-negative off-diagonal graph-Laplacian
  decomposition `W = 121 · 2048² G_ℤ - 121 R_ℤᵀ R_ℤ` that
  `0 ≤ ∑ u : Fin 121, ∑ v : Fin 121, (gMatZ u v : ℝ) * x u * x v` for all `x : Fin 121 → ℝ`;
* `kazhdan_groupRing_eval_eq`: for every function `F : SL₃(ℤ) → ℝ`,
  `∑ u : Fin 121, ∑ v : Fin 121, (gMatZ u v : ℝ) * F ((b2SL3 u)⁻¹ * b2SL3 v) =
   8192 * ∑ i : Fin 13, ∑ j : Fin 13, lapCoeff i * lapCoeff j * F (b1Gen i * b1Gen j) -
   1024 * ∑ i : Fin 13, lapCoeff i * F (b1Gen i)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.GroupTheory.SL3Kazhdan

open Matrix
open scoped BigOperators
open TruthMines.Core.Verification.PureKernelStream

/-! ## 1. Bitwise `45`-Bit `3 × 3` Integer Matrix Encoding Soundness -/

private theorem nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
private theorem nat_lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
private theorem nat_shiftLeft_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
private theorem nat_shiftRight_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
private theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq' (a b : ℕ) : Nat.div a b = a / b := rfl

/-- Unpacks the `k`-th 5-bit slot (`k < 9`) of `p` as a signed integer in `[-10, 21]`. -/
def decodeSlot (p k : ℕ) : ℤ :=
  (((p >>> (5 * k)) &&& 31 : ℕ) : ℤ) - 10

/-- Decodes a 45-bit packed `Nat` into a `3 × 3` integer matrix. -/
def decodeMat (p : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c => decodeSlot p (3 * r.val + c.val)

/-- Decodes an unpacked `Cert.Mat9` record into a `3 × 3` integer matrix. -/
def decodeMat9 (m : Cert.Mat9) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![(m.e00 : ℤ) - 10, (m.e01 : ℤ) - 10, (m.e02 : ℤ) - 10;
     (m.e10 : ℤ) - 10, (m.e11 : ℤ) - 10, (m.e12 : ℤ) - 10;
     (m.e20 : ℤ) - 10, (m.e21 : ℤ) - 10, (m.e22 : ℤ) - 10]

/-- Predicate asserting that all bits of `p` at positions `≥ 45` vanish. -/
def WellFormedCode (p : ℕ) : Prop :=
  ∀ i : ℕ, 45 ≤ i → p.testBit i = false

theorem wellFormedCode_of_lt {p : ℕ} (hp : p < 2 ^ 45) : WellFormedCode p := by
  intro i hi
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) hi))

private theorem testBit_31 (j : ℕ) : (31 : ℕ).testBit j = decide (j < 5) := by
  by_cases hj : j < 5
  · interval_cases j <;> decide
  · have hge : 5 ≤ j := by omega
    rw [decide_eq_false hj]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
      (Nat.pow_le_pow_right (by decide) hge))

private theorem testBit_lt_32 {c j : ℕ} (hc : c < 32) (hj : 5 ≤ j) :
    c.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (show c < 2 ^ 5 by omega)
    (Nat.pow_le_pow_right (by decide) hj))

theorem decodeMat_inj {a b : ℕ} (ha : WellFormedCode a) (hb : WellFormedCode b)
    (h : decodeMat a = decodeMat b) : a = b := by
  have hslot : ∀ k < 9, (a >>> (5 * k)) &&& 31 = (b >>> (5 * k)) &&& 31 := by
    intro k hk
    let r : Fin 3 := ⟨k / 3, by omega⟩
    let c : Fin 3 := ⟨k % 3, by omega⟩
    have hrc : 3 * r.val + c.val = k := by dsimp [r, c]; omega
    have hent := congrFun (congrFun h r) c
    simp only [decodeMat, Matrix.of_apply, hrc, decodeSlot] at hent
    omega
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 45
  · have hk : i / 5 < 9 := by omega
    have hr : i % 5 < 5 := by omega
    have heq := congrArg (fun x => x.testBit (i % 5)) (hslot (i / 5) hk)
    simp only [Nat.testBit_land, Nat.testBit_shiftRight, testBit_31, decide_eq_true hr,
      Bool.and_true] at heq
    have hsplit : 5 * (i / 5) + i % 5 = i := by omega
    simpa only [hsplit] using heq
  · rw [ha i (by omega), hb i (by omega)]

theorem unpackMat9Opt_sound (p : ℕ) :
    ∃ m : Cert.Mat9, Cert.unpackMat9Opt p = some m ∧ decodeMat9 m = decodeMat p := by
  refine ⟨Cert.Mat9.mk (p &&& 31) ((p >>> 5) &&& 31) ((p >>> 10) &&& 31)
    ((p >>> 15) &&& 31) ((p >>> 20) &&& 31) ((p >>> 25) &&& 31)
    ((p >>> 30) &&& 31) ((p >>> 35) &&& 31) ((p >>> 40) &&& 31), rfl, ?_⟩
  ext r c
  fin_cases r <;> fin_cases c <;> rfl

theorem dot3Shifted_sound {a0 a1 a2 b0 b1 b2 e : ℕ}
    (h : Cert.dot3Shifted a0 a1 a2 b0 b1 b2 = some e) :
    e < 32 ∧
      ((e : ℤ) - 10) =
        ((a0 : ℤ) - 10) * ((b0 : ℤ) - 10) +
        ((a1 : ℤ) - 10) * ((b1 : ℤ) - 10) +
        ((a2 : ℤ) - 10) * ((b2 : ℤ) - 10) := by
  simp only [Cert.dot3Shifted, forceNatK_eq, nat_add_eq, nat_mul_eq, nat_sub_eq] at h
  set pos := a0 * b0 + a1 * b1 + a2 * b2 + 310
  set neg := 10 * (a0 + a1 + a2 + (b0 + b1 + b2))
  cases h1 : Nat.ble neg pos
  · rw [h1] at h; simp at h
  · rw [h1] at h
    cases h2 : Nat.ble pos (neg + 31)
    · rw [h2] at h; simp at h
    · rw [h2] at h
      simp only [Option.some.injEq] at h
      have hle1 : neg ≤ pos := Nat.ble_eq.mp h1
      have hle2 : pos ≤ neg + 31 := Nat.ble_eq.mp h2
      refine ⟨by omega, ?_⟩
      have hsub : ((pos - neg : ℕ) : ℤ) = (pos : ℤ) - (neg : ℤ) := Int.ofNat_sub hle1
      rw [← h, hsub]
      dsimp [pos, neg]
      ring

private def pack9 (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) : ℕ :=
  c00 ||| ((c01 <<< 5) ||| ((c02 <<< 10) ||| ((c10 <<< 15) ||| ((c11 <<< 20) |||
    ((c12 <<< 25) ||| ((c20 <<< 30) ||| ((c21 <<< 35) ||| (c22 <<< 40))))))))

private theorem pack9_wellFormed {c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ}
    (h00 : c00 < 32) (h01 : c01 < 32) (h02 : c02 < 32)
    (h10 : c10 < 32) (h11 : c11 < 32) (h12 : c12 < 32)
    (h20 : c20 < 32) (h21 : c21 < 32) (h22 : c22 < 32) :
    WellFormedCode (pack9 c00 c01 c02 c10 c11 c12 c20 c21 c22) ∧
      pack9 c00 c01 c02 c10 c11 c12 c20 c21 c22 &&& 31 = c00 ∧
      (pack9 c00 c01 c02 c10 c11 c12 c20 c21 c22 >>> 5) &&& 31 = c01 ∧
      (pack9 c00 c01 c02 c10 c11 c12 c20 c21 c22 >>> 10) &&& 31 = c02 ∧
      (pack9 c00 c01 c02 c10 c11 c12 c20 c21 c22 >>> 15) &&& 31 = c10 ∧
      (pack9 c00 c01 c02 c10 c11 c12 c20 c21 c22 >>> 20) &&& 31 = c11 ∧
      (pack9 c00 c01 c02 c10 c11 c12 c20 c21 c22 >>> 25) &&& 31 = c12 ∧
      (pack9 c00 c01 c02 c10 c11 c12 c20 c21 c22 >>> 30) &&& 31 = c20 ∧
      (pack9 c00 c01 c02 c10 c11 c12 c20 c21 c22 >>> 35) &&& 31 = c21 ∧
      (pack9 c00 c01 c02 c10 c11 c12 c20 c21 c22 >>> 40) &&& 31 = c22 := by
  have htb32 : ∀ {c j : ℕ}, c < 32 → 5 ≤ j → c.testBit j = false :=
    fun hc hj => testBit_lt_32 hc hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [pack9, Nat.testBit_lor, Nat.testBit_shiftLeft]
    rw [testBit_lt_32 h00 (by omega), testBit_lt_32 h01 (by omega),
      testBit_lt_32 h02 (by omega), testBit_lt_32 h10 (by omega),
      testBit_lt_32 h11 (by omega), testBit_lt_32 h12 (by omega),
      testBit_lt_32 h20 (by omega), testBit_lt_32 h21 (by omega),
      testBit_lt_32 h22 (by omega)]
    simp
  all_goals
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 5
    · simp only [pack9, Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_lor,
        Nat.testBit_shiftLeft, testBit_31, decide_eq_true hj, Bool.and_true]
      interval_cases j <;>
        simp [htb32, h00, h01, h02, h10, h11, h12, h20, h21]
    · have hge : 5 ≤ j := by omega
      rw [Nat.testBit_land, testBit_31, decide_eq_false hj, Bool.and_false]
      symm
      first
      | exact testBit_lt_32 h00 hge
      | exact testBit_lt_32 h01 hge
      | exact testBit_lt_32 h02 hge
      | exact testBit_lt_32 h10 hge
      | exact testBit_lt_32 h11 hge
      | exact testBit_lt_32 h12 hge
      | exact testBit_lt_32 h20 hge
      | exact testBit_lt_32 h21 hge
      | exact testBit_lt_32 h22 hge

theorem mulMat9ToCode_sound {a b : Cert.Mat9} {res : ℕ}
    (h : Cert.mulMat9ToCode a b = some res) :
    WellFormedCode res ∧ decodeMat res = decodeMat9 a * decodeMat9 b := by
  unfold Cert.mulMat9ToCode at h
  cases h00 : Cert.dot3Shifted a.e00 a.e01 a.e02 b.e00 b.e10 b.e20 <;> rw [h00] at h <;> try simp at h
  cases h01 : Cert.dot3Shifted a.e00 a.e01 a.e02 b.e01 b.e11 b.e21 <;> rw [h01] at h <;> try simp at h
  cases h02 : Cert.dot3Shifted a.e00 a.e01 a.e02 b.e02 b.e12 b.e22 <;> rw [h02] at h <;> try simp at h
  cases h10 : Cert.dot3Shifted a.e10 a.e11 a.e12 b.e00 b.e10 b.e20 <;> rw [h10] at h <;> try simp at h
  cases h11 : Cert.dot3Shifted a.e10 a.e11 a.e12 b.e01 b.e11 b.e21 <;> rw [h11] at h <;> try simp at h
  cases h12 : Cert.dot3Shifted a.e10 a.e11 a.e12 b.e02 b.e12 b.e22 <;> rw [h12] at h <;> try simp at h
  cases h20 : Cert.dot3Shifted a.e20 a.e21 a.e22 b.e00 b.e10 b.e20 <;> rw [h20] at h <;> try simp at h
  cases h21 : Cert.dot3Shifted a.e20 a.e21 a.e22 b.e01 b.e11 b.e21 <;> rw [h21] at h <;> try simp at h
  cases h22 : Cert.dot3Shifted a.e20 a.e21 a.e22 b.e02 b.e12 b.e22 <;> rw [h22] at h <;> try simp at h
  rename_i c00 c01 c02 c10 c11 c12 c20 c21 c22
  simp only [forceNatK_eq, Option.some.injEq] at h
  have s00 := dot3Shifted_sound h00
  have s01 := dot3Shifted_sound h01
  have s02 := dot3Shifted_sound h02
  have s10 := dot3Shifted_sound h10
  have s11 := dot3Shifted_sound h11
  have s12 := dot3Shifted_sound h12
  have s20 := dot3Shifted_sound h20
  have s21 := dot3Shifted_sound h21
  have s22 := dot3Shifted_sound h22
  have hp := pack9_wellFormed s00.1 s01.1 s02.1 s10.1 s11.1 s12.1 s20.1 s21.1 s22.1
  change pack9 c00 c01 c02 c10 c11 c12 c20 c21 c22 = res at h
  rw [← h]
  refine ⟨hp.1, ?_⟩
  rcases hp with ⟨_, e00, e01, e02, e10, e11, e12, e20, e21, e22⟩
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases r <;> fin_cases c
  · simp [decodeMat, decodeSlot, decodeMat9, e00, s00.2]
  · simp [decodeMat, decodeSlot, decodeMat9, e01, s01.2]
  · simp [decodeMat, decodeSlot, decodeMat9, e02, s02.2]
  · simp [decodeMat, decodeSlot, decodeMat9, e10, s10.2]
  · simp [decodeMat, decodeSlot, decodeMat9, e11, s11.2]
  · simp [decodeMat, decodeSlot, decodeMat9, e12, s12.2]
  · simp [decodeMat, decodeSlot, decodeMat9, e20, s20.2]
  · simp [decodeMat, decodeSlot, decodeMat9, e21, s21.2]
  · simp [decodeMat, decodeSlot, decodeMat9, e22, s22.2]

theorem mulPackedMat9_sound {a b res : ℕ} (h : Cert.mulPackedMat9 a b = some res) :
    WellFormedCode res ∧ decodeMat res = decodeMat a * decodeMat b := by
  rcases unpackMat9Opt_sound a with ⟨ma, hma, hda⟩
  rcases unpackMat9Opt_sound b with ⟨mb, hmb, hdb⟩
  simp only [Cert.mulPackedMat9, hma, hmb] at h
  rcases mulMat9ToCode_sound h with ⟨hwf, hmul⟩
  exact ⟨hwf, by rw [hmul, hda, hdb]⟩

/-! ## 2. Pure-Kernel List, Byte-Unpacking, `PTree`, and `KVTree` Soundness Helpers -/

def unpackRow (k p : ℕ) : List ℕ :=
  (List.range k).map fun j => (p >>> (8 * j)) &&& 255

theorem unpackRow_length (k p : ℕ) : (unpackRow k p).length = k := by
  simp [unpackRow]

theorem unpackRow_getElem? (k p j : ℕ) (hj : j < k) :
    (unpackRow k p)[j]? = some ((p >>> (8 * j)) &&& 255) := by
  simp [unpackRow, hj]

theorem unpackBytes_eq : ∀ (k p : ℕ),
    Cert.unpackBytes k p = some (unpackRow k p)
  | 0, _ => rfl
  | k + 1, p => by
    simp only [Cert.unpackBytes, forceNatK_eq, nat_land_eq, nat_shiftRight_eq,
      unpackBytes_eq k (p >>> 8), Option.some.injEq, unpackRow, List.range_succ_eq_map,
      List.map_cons, List.map_map, List.cons.injEq]
    refine ⟨by simp, List.map_congr_left fun j _ => ?_⟩
    dsimp only [Function.comp_apply]
    rw [← Nat.shiftRight_add]
    have hmul : 8 + 8 * j = 8 * (j + 1) := by omega
    rw [hmul]

attribute [irreducible] unpackRow

set_option maxRecDepth 4096 in
theorem unpackAllRows121_eq (ps : List ℕ) :
    Cert.unpackAllRows121 ps = some (ps.map (unpackRow (nat_lit 121))) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hb : Cert.unpackBytes (nat_lit 121) p = some (unpackRow (nat_lit 121) p) :=
      unpackBytes_eq (nat_lit 121) p
    dsimp only [Cert.unpackAllRows121]
    rw [hb, ih]
    rfl

theorem expandStrictOrbitRows_eq : ∀ (rows : List (List ℕ)),
    Cert.expandStrictOrbitRows rows = some rows
  | [] => rfl
  | r :: rs => by
    simp only [Cert.expandStrictOrbitRows, strictListNat_eq r, expandStrictOrbitRows_eq rs]

theorem buildRowPTrees_eq : ∀ (rows : List (List ℕ)),
    Cert.buildRowPTrees rows = some (rows.map (PTree.ofList 8))
  | [] => rfl
  | r :: rs => by
    simp only [Cert.buildRowPTrees, strictPTreeNat_eq, buildRowPTrees_eq rs, List.map_cons]

theorem strictPTree2_eq : ∀ (t : PTree (PTree ℕ)),
    Cert.strictPTree2 t = some t
  | .empty => rfl
  | .leaf tr => by simp only [Cert.strictPTree2, strictPTreeNat_eq tr]
  | .node l r => by simp only [Cert.strictPTree2, strictPTree2_eq l, strictPTree2_eq r]

theorem strictPTreeMat9_eq : ∀ (t : PTree Cert.Mat9),
    Cert.strictPTreeMat9 t = some t
  | .empty => rfl
  | .leaf _ => rfl
  | .node l r => by simp only [Cert.strictPTreeMat9, strictPTreeMat9_eq l, strictPTreeMat9_eq r]

theorem ptreeLookupFast_ofList {α : Type} (fuel : ℕ) (xs : List α) (i : ℕ)
    (hlen : xs.length ≤ 2 ^ fuel) (hi : i < xs.length) :
    ptreeLookupFast (PTree.ofList fuel xs) i = xs[i]? := by
  rw [ptreeLookupFast_eq, PTree.lookup_ofList fuel xs i hlen hi]

/-- In-order flattening of `Cert.KVTree`. -/
def KVTree.toList : Cert.KVTree → List (ℕ × ℕ)
  | .empty => []
  | .node k v l r => KVTree.toList l ++ (k, v) :: KVTree.toList r

private theorem dropPairs_eq : ∀ (n : ℕ) (xs : List (ℕ × ℕ)),
    Cert.dropPairs n xs = xs.drop n
  | 0, xs => by simp [Cert.dropPairs]
  | _ + 1, [] => by simp [Cert.dropPairs]
  | n + 1, _ :: xs => by simp [Cert.dropPairs, dropPairs_eq n xs]

private theorem takePairs_eq : ∀ (n : ℕ) (xs : List (ℕ × ℕ)),
    Cert.takePairs n xs = xs.take n
  | 0, xs => by simp [Cert.takePairs]
  | _ + 1, [] => by simp [Cert.takePairs]
  | n + 1, x :: xs => by simp [Cert.takePairs, takePairs_eq n xs]

theorem buildKVTree_toList : ∀ (fuel : ℕ) (xs : List (ℕ × ℕ)),
    xs.length < 2 ^ fuel →
    ∃ t : Cert.KVTree, Cert.buildKVTree fuel xs = some t ∧ KVTree.toList t = xs
  | 0, xs, hlen => by
    have hpow0 : 2 ^ 0 = 1 := rfl
    rw [hpow0] at hlen
    have h0 : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    exact ⟨.empty, rfl, rfl⟩
  | fuel + 1, [], _ => ⟨.empty, rfl, rfl⟩
  | fuel + 1, x :: xs, hlen => by
    simp only [Cert.buildKVTree, listLen_eq, forceNatK_eq, nat_div_eq',
      dropPairs_eq, takePairs_eq, List.length_cons] at hlen ⊢
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
    have hlen' : xs.length + 1 < 2 * 2 ^ fuel := by simpa [hpow] using hlen
    cases hdrop : (x :: xs).drop ((xs.length + 1) / 2) with
    | nil =>
      have := List.length_drop (i := (xs.length + 1) / 2) (l := x :: xs)
      rw [hdrop] at this; simp at this; omega
    | cons kv rightRest =>
      rcases kv with ⟨k, v⟩
      dsimp only
      have hlen_l : ((x :: xs).take ((xs.length + 1) / 2)).length < 2 ^ fuel := by
        rw [List.length_take, List.length_cons]
        omega
      have hlen_r : rightRest.length < 2 ^ fuel := by
        have hd := congrArg List.length hdrop
        rw [List.length_drop, List.length_cons, List.length_cons] at hd
        omega
      rcases buildKVTree_toList fuel ((x :: xs).take ((xs.length + 1) / 2)) hlen_l with
        ⟨tl, htl, hll⟩
      rcases buildKVTree_toList fuel rightRest hlen_r with ⟨tr, htr, hlr⟩
      rw [htl, htr]
      refine ⟨.node k v tl tr, rfl, ?_⟩
      simp only [KVTree.toList, hll, hlr, ← hdrop, List.take_append_drop]

theorem kvLookup_iff_mem : ∀ (t : Cert.KVTree),
    List.Pairwise (fun a b : ℕ × ℕ => a.1 < b.1) (KVTree.toList t) →
    ∀ (q v : ℕ), Cert.kvLookup t q = some v ↔ (q, v) ∈ KVTree.toList t
  | .empty, _, q, v => by simp [Cert.kvLookup, KVTree.toList]
  | .node k val l r, hpw, q, v => by
    simp only [KVTree.toList] at hpw ⊢
    rw [List.pairwise_append] at hpw
    rcases hpw with ⟨hpwL, hpwKR, hrelLR⟩
    rw [List.pairwise_cons] at hpwKR
    rcases hpwKR with ⟨hrelKR, hpwR⟩
    have hL_lt : ∀ p ∈ KVTree.toList l, p.1 < k := fun p hp =>
      hrelLR p hp (k, val) List.mem_cons_self
    have hR_gt : ∀ p ∈ KVTree.toList r, k < p.1 := fun p hp => hrelKR p hp
    simp only [Cert.kvLookup]
    by_cases hqk : q = k
    · subst hqk
      simp only [Nat.beq_refl, Option.some.injEq, List.mem_append, List.mem_cons, Prod.mk.injEq,
        true_and]
      constructor
      · intro hval; exact Or.inr (Or.inl hval.symm)
      · rintro (hmemL | hval | hmemR)
        · exact absurd (hL_lt (q, v) hmemL) (lt_irrefl q)
        · exact hval.symm
        · exact absurd (hR_gt (q, v) hmemR) (lt_irrefl q)
    · have hbeq : Nat.beq q k = false := Bool.eq_false_iff.mpr fun hh => hqk (Nat.beq_eq.mp hh)
      rw [hbeq]; dsimp only
      by_cases hlt : q < k
      · rw [natLt_eq_true.mpr hlt]; dsimp only
        rw [kvLookup_iff_mem l hpwL q v]
        simp only [List.mem_append, List.mem_cons]
        constructor
        · exact Or.inl
        · rintro (hmemL | heq | hmemR)
          · exact hmemL
          · exact absurd (congrArg Prod.fst heq) hqk
          · exact absurd (lt_trans hlt (hR_gt (q, v) hmemR)) (lt_irrefl q)
      · have hklt : k < q := by omega
        have hnl : natLt q k = false := Bool.eq_false_iff.mpr fun hh => hlt (natLt_eq_true.mp hh)
        rw [hnl]; dsimp only
        rw [kvLookup_iff_mem r hpwR q v]
        simp only [List.mem_append, List.mem_cons]
        constructor
        · intro hmemR; exact Or.inr (Or.inr hmemR)
        · rintro (hmemL | heq | hmemR)
          · exact absurd (lt_trans (hL_lt (q, v) hmemL) hklt) (lt_irrefl q)
          · exact absurd (congrArg Prod.fst heq) hqk
          · exact hmemR

theorem zipLists_eq_zip : ∀ (xs ys : List ℕ),
    Cert.zipLists xs ys = List.zip xs ys
  | [], _ => by simp [Cert.zipLists]
  | _ :: _, [] => by simp [Cert.zipLists]
  | x :: xs, y :: ys => by simp [Cert.zipLists, zipLists_eq_zip xs ys]

/-! ## 3. `B₁`, `B₂ ⊂ SL₃(ℤ)`, and the Four Group Automorphisms `autSL3` -/

/-- Enumeration of the 12 signed unit transvections matching `Cert.b1Packed[1..12]`. -/
def transvectionList : Fin 12 → TransvectionIdx
  | ⟨0, _⟩ => (⟨(0, 1), by decide⟩, true)
  | ⟨1, _⟩ => (⟨(0, 1), by decide⟩, false)
  | ⟨2, _⟩ => (⟨(0, 2), by decide⟩, true)
  | ⟨3, _⟩ => (⟨(0, 2), by decide⟩, false)
  | ⟨4, _⟩ => (⟨(1, 0), by decide⟩, true)
  | ⟨5, _⟩ => (⟨(1, 0), by decide⟩, false)
  | ⟨6, _⟩ => (⟨(1, 2), by decide⟩, true)
  | ⟨7, _⟩ => (⟨(1, 2), by decide⟩, false)
  | ⟨8, _⟩ => (⟨(2, 0), by decide⟩, true)
  | ⟨9, _⟩ => (⟨(2, 0), by decide⟩, false)
  | ⟨10, _⟩ => (⟨(2, 1), by decide⟩, true)
  | ⟨11, _⟩ => (⟨(2, 1), by decide⟩, false)

theorem transvectionList_injective : Function.Injective transvectionList := by
  decide

theorem transvectionList_bijective : Function.Bijective transvectionList := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨transvectionList_injective, by decide⟩

/-- The 13-element radius-1 ball `B₁ = {I} ∪ S` in `SL₃(ℤ)`. -/
def b1Gen (i : Fin 13) : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  if h : i.val = 0 then 1
  else transvectionSL3 ℤ (transvectionList ⟨i.val - 1, by omega⟩)

@[simp]
theorem b1Gen_zero : b1Gen 0 = 1 := rfl

theorem b1Gen_succ (j : Fin 12) :
    b1Gen ⟨j.val + 1, by omega⟩ = transvectionSL3 ℤ (transvectionList j) := by
  simp [b1Gen]

/-- Integer Laplacian weight `c_0 = 12`, `c_{1..12} = -1` so `Δ = ∑_{i < 13} c_i · b1Gen(i)`. -/
def lapCoeffZ (i : Fin 13) : ℤ :=
  if i.val = 0 then 12 else -1

/-- Real Laplacian weight `c_0 = 12`, `c_{1..12} = -1`. -/
def lapCoeff (i : Fin 13) : ℝ :=
  if i.val = 0 then 12 else -1

theorem cast_lapCoeffZ (i : Fin 13) : (lapCoeffZ i : ℝ) = lapCoeff i := by
  unfold lapCoeffZ lapCoeff
  split_ifs <;> norm_num

theorem b1Packed_length : Cert.b1Packed.length = 13 := rfl
theorem b1InvIdx_length : Cert.b1InvIdx.length = 13 := rfl

def b1Mat (i : Fin 13) : Matrix (Fin 3) (Fin 3) ℤ :=
  if h : i.val = 0 then 1
  else
    let s := transvectionList ⟨i.val - 1, by omega⟩
    Matrix.transvection s.1.1.1 s.1.1.2 (if s.2 then 1 else -1)

theorem coe_b1Gen (i : Fin 13) :
    (b1Gen i : Matrix (Fin 3) (Fin 3) ℤ) = b1Mat i := by
  unfold b1Gen b1Mat
  split_ifs <;> rfl

theorem decodeMat_b1Packed (i : Fin 13) :
    decodeMat (Cert.b1Packed[i.val]'(by rw [b1Packed_length]; exact i.isLt)) =
      (b1Gen i : Matrix (Fin 3) (Fin 3) ℤ) := by
  rw [coe_b1Gen]
  ext r c
  fin_cases r <;> fin_cases c <;> (revert i; decide +kernel)

theorem wellFormed_b1Packed (i : Fin 13) :
    WellFormedCode (Cert.b1Packed[i.val]'(by rw [b1Packed_length]; exact i.isLt)) := by
  apply wellFormedCode_of_lt
  revert i; decide +kernel

theorem b1InvIdx_lt (i : Fin 13) :
    Cert.b1InvIdx[i.val]'(by rw [b1InvIdx_length]; exact i.isLt) < 13 := by
  revert i; decide +kernel

def b1InvFin (i : Fin 13) : Fin 13 :=
  ⟨Cert.b1InvIdx[i.val]'(by rw [b1InvIdx_length]; exact i.isLt), b1InvIdx_lt i⟩

theorem b1InvFin_invol (i : Fin 13) : b1InvFin (b1InvFin i) = i := by
  revert i; decide +kernel

theorem b1InvFin_bijective : Function.Bijective b1InvFin :=
  Function.Involutive.bijective b1InvFin_invol

theorem b1InvFin_zero_iff (i : Fin 13) : (b1InvFin i).val = 0 ↔ i.val = 0 := by
  revert i; decide +kernel

theorem b1Gen_mul_inv (i : Fin 13) : b1Gen i * b1Gen (b1InvFin i) = 1 := by
  ext r c
  change ((b1Gen i : Matrix (Fin 3) (Fin 3) ℤ) *
    (b1Gen (b1InvFin i) : Matrix (Fin 3) (Fin 3) ℤ)) r c =
    (1 : Matrix (Fin 3) (Fin 3) ℤ) r c
  rw [coe_b1Gen, coe_b1Gen]
  fin_cases r <;> fin_cases c <;> (revert i; decide +kernel)

theorem b1Gen_inv (i : Fin 13) : (b1Gen i)⁻¹ = b1Gen (b1InvFin i) := by
  apply mul_left_cancel (a := b1Gen i)
  rw [mul_inv_cancel, b1Gen_mul_inv]

theorem b1Packed_eq_head_iff (i : Fin 13) :
    Cert.b1Packed[i.val]'(by rw [b1Packed_length]; exact i.isLt) =
      Cert.headNat Cert.b1Packed ↔ i.val = 0 := by
  revert i; decide +kernel

/-! ### Extraction of `Cert.verifyB2Structure_true` -/

private theorem checkPrefixEq_sound : ∀ (xs ys : List ℕ),
    Cert.checkPrefixEq xs ys = true →
    ∀ i < xs.length, ys[i]? = xs[i]?
  | [], _, _, i, hi => by simp at hi
  | _ :: _, [], h, _, _ => by simp [Cert.checkPrefixEq] at h
  | x :: xs, y :: ys, h, i, hi => by
    simp only [Cert.checkPrefixEq] at h
    cases hxy : Nat.beq x y
    · rw [hxy] at h; simp at h
    · rw [hxy] at h; dsimp only at h
      have heq : x = y := Nat.beq_eq.mp hxy
      cases i with
      | zero => simp [heq]
      | succ j =>
        simp only [List.length_cons] at hi
        exact checkPrefixEq_sound xs ys h j (by omega)

private theorem checkB2Factors_sound (tB1 tInv : PTree ℕ) :
    ∀ (bs bis fcs : List ℕ),
      Cert.checkB2Factors tB1 tInv bs bis fcs = true →
      bs.length = bis.length ∧ bs.length = fcs.length ∧
        ∀ u < bs.length,
          ∃ (b bi fc m1 m2 inv1 inv2 mi1 mi2 : ℕ),
            bs[u]? = some b ∧ bis[u]? = some bi ∧ fcs[u]? = some fc ∧
            fc &&& 15 < 13 ∧ fc >>> 4 < 13 ∧
            ptreeLookupFast tB1 (fc &&& 15) = some m1 ∧
            ptreeLookupFast tB1 (fc >>> 4) = some m2 ∧
            ptreeLookupFast tInv (fc &&& 15) = some inv1 ∧
            ptreeLookupFast tInv (fc >>> 4) = some inv2 ∧
            ptreeLookupFast tB1 inv1 = some mi1 ∧
            ptreeLookupFast tB1 inv2 = some mi2 ∧
            Cert.mulPackedMat9 m1 m2 = some b ∧
            Cert.mulPackedMat9 mi2 mi1 = some bi
  | [], [], [], _ => ⟨rfl, rfl, fun _ hu => by simp at hu⟩
  | [], _ :: _, _, h => by simp [Cert.checkB2Factors] at h
  | [], [], _ :: _, h => by simp [Cert.checkB2Factors] at h
  | _ :: _, [], _, h => by simp [Cert.checkB2Factors] at h
  | _ :: _, _ :: _, [], h => by simp [Cert.checkB2Factors] at h
  | b :: bs, bi :: bis, fc :: fcs, h => by
    unfold Cert.checkB2Factors at h
    dsimp only [nat_land_eq, nat_shiftRight_eq] at h
    cases hi1 : natLt (fc &&& 15) 13 <;> rw [hi1] at h <;> try simp at h
    cases hi2 : natLt (fc >>> 4) 13 <;> rw [hi2] at h <;> try simp at h
    cases hm1 : ptreeLookupFast tB1 (fc &&& 15) <;> rw [hm1] at h <;> try simp at h
    cases hm2 : ptreeLookupFast tB1 (fc >>> 4) <;> rw [hm2] at h <;> try simp at h
    cases hinv1 : ptreeLookupFast tInv (fc &&& 15) <;> rw [hinv1] at h <;> try simp at h
    cases hinv2 : ptreeLookupFast tInv (fc >>> 4) <;> rw [hinv2] at h <;> try simp at h
    rename_i m1 m2 inv1 inv2
    cases hmi1 : ptreeLookupFast tB1 inv1 <;> rw [hmi1] at h <;> try simp at h
    cases hmi2 : ptreeLookupFast tB1 inv2 <;> rw [hmi2] at h <;> try simp at h
    rename_i mi1 mi2
    cases hpF : Cert.mulPackedMat9 m1 m2 <;> rw [hpF] at h <;> try simp at h
    cases hpI : Cert.mulPackedMat9 mi2 mi1 <;> rw [hpI] at h <;> try simp at h
    rename_i prodF prodI
    cases hbF : Nat.beq prodF b <;> rw [hbF] at h <;> try simp at h
    cases hbI : Nat.beq prodI bi <;> rw [hbI] at h <;> try simp at h
    rcases checkB2Factors_sound tB1 tInv bs bis fcs h with ⟨hl1, hl2, hrest⟩
    refine ⟨by simp [hl1], by simp [hl2], fun u hu => ?_⟩
    cases u with
    | zero =>
      refine ⟨b, bi, fc, m1, m2, inv1, inv2, mi1, mi2, rfl, rfl, rfl,
        natLt_eq_true.mp hi1, natLt_eq_true.mp hi2, hm1, hm2, hinv1, hinv2, hmi1, hmi2,
        ?_, ?_⟩
      · simpa [Nat.beq_eq.mp hbF] using hpF
      · simpa [Nat.beq_eq.mp hbI] using hpI
    | succ u' =>
      simp only [List.length_cons] at hu
      exact hrest u' (by omega)

private theorem checkSortedBij_sound (tB2 : PTree ℕ) :
    ∀ (prev : ℕ) (ks idxs : List ℕ),
      Cert.checkSortedBij tB2 prev ks idxs = true →
      ks.length = idxs.length ∧
        (∀ k ∈ ks, prev < k) ∧
        List.Pairwise (· < ·) ks ∧
        ∀ m < ks.length,
          ∃ idx < 121, idxs[m]? = some idx ∧ ptreeLookupFast tB2 idx = ks[m]?
  | _, [], [], _ => ⟨rfl, fun _ h => by simp at h, List.Pairwise.nil, fun _ h => by simp at h⟩
  | _, [], _ :: _, h => by simp [Cert.checkSortedBij] at h
  | _, _ :: _, [], h => by simp [Cert.checkSortedBij] at h
  | prev, k :: ks, idx :: idxs, h => by
    unfold Cert.checkSortedBij at h
    cases hpk : natLt prev k <;> rw [hpk] at h <;> try simp at h
    cases hidx : natLt idx 121 <;> rw [hidx] at h <;> try simp at h
    cases hlk : ptreeLookupFast tB2 idx <;> rw [hlk] at h <;> try simp at h
    rename_i b
    cases hbk : Nat.beq b k <;> rw [hbk] at h <;> try simp at h
    rcases checkSortedBij_sound tB2 k ks idxs h with ⟨hlen, hgt, hpw, hmem⟩
    have hprev_lt : prev < k := natLt_eq_true.mp hpk
    refine ⟨by simp [hlen], ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hprev_lt
      · exact lt_trans hprev_lt (hgt x hx')
    · exact List.pairwise_cons.mpr ⟨hgt, hpw⟩
    · intro m hm
      cases m with
      | zero =>
        exact ⟨idx, natLt_eq_true.mp hidx, rfl, by simpa [Nat.beq_eq.mp hbk] using hlk⟩
      | succ m' =>
        simp only [List.length_cons] at hm
        exact hmem m' (by omega)

private theorem markPermAll_sound :
    ∀ (perm : List ℕ) (t tSeen : PTree Bool),
      Cert.markPermAll perm t = some tSeen →
      ∀ k : ℕ, tSeen.lookup k = some true → t.lookup k = some true ∨ k ∈ perm
  | [], t, tSeen, h, k, hk => by
    simp only [Cert.markPermAll, Option.some.injEq] at h
    subst h
    exact Or.inl hk
  | x :: xs, t, tSeen, h, k, hk => by
    unfold Cert.markPermAll at h
    cases hlt : natLt x 121 <;> rw [hlt] at h <;> try simp at h
    cases hm : t.markTrue x <;> rw [hm] at h <;> try simp at h
    rename_i t1
    rcases lookup_markTrue hm with ⟨_, hupd⟩
    rcases markPermAll_sound xs t1 tSeen h k hk with ht1 | hmem
    · rw [hupd k] at ht1
      by_cases hkx : k = x
      · exact Or.inr (List.mem_cons.mpr (Or.inl hkx))
      · simp only [hkx, ↓reduceIte] at ht1
        exact Or.inl ht1
    · exact Or.inr (List.mem_cons_of_mem x hmem)

private theorem checkRangeInPerm_sound (tSeen : PTree Bool) :
    ∀ n : ℕ, Cert.checkRangeInPerm tSeen n = true →
      ∀ k < n, tSeen.lookup k = some true
  | 0, _, _, hk => by omega
  | n + 1, h, k, hk => by
    unfold Cert.checkRangeInPerm at h
    cases hlk : ptreeLookupFast tSeen n <;> rw [hlk] at h <;> try simp at h
    rename_i b
    cases b <;> dsimp only at h <;> try simp at h
    rw [ptreeLookupFast_eq] at hlk
    by_cases hkn : k = n
    · subst hkn; exact hlk
    · exact checkRangeInPerm_sound tSeen n h k (by omega)

private theorem checkPermOnFactors_sound (tB1 tB2 tPerm : PTree ℕ) :
    ∀ (u0 : ℕ) (fcs : List ℕ),
      Cert.checkPermOnFactors tB1 tB2 tPerm u0 fcs = true →
      ∀ d < fcs.length,
        ∃ (fc pu pi1 pi2 b_pu m1 m2 : ℕ),
          fcs[d]? = some fc ∧
          ptreeLookupFast tPerm (u0 + d) = some pu ∧
          ptreeLookupFast tPerm (fc &&& 15) = some pi1 ∧
          ptreeLookupFast tPerm (fc >>> 4) = some pi2 ∧
          pu < 121 ∧
          (u0 + d = 0 → pu = 0) ∧
          (u0 + d < 13 → pu < 13) ∧
          ptreeLookupFast tB2 pu = some b_pu ∧
          ptreeLookupFast tB1 pi1 = some m1 ∧
          ptreeLookupFast tB1 pi2 = some m2 ∧
          Cert.mulPackedMat9 m1 m2 = some b_pu
  | _, [], _, _, hd => by simp at hd
  | u0, fc :: fcs, h, d, hd => by
    unfold Cert.checkPermOnFactors at h
    dsimp only [nat_land_eq, nat_shiftRight_eq] at h
    cases hpu : ptreeLookupFast tPerm u0 <;> rw [hpu] at h <;> try simp at h
    cases hpi1 : ptreeLookupFast tPerm (fc &&& 15) <;> rw [hpi1] at h <;> try simp at h
    cases hpi2 : ptreeLookupFast tPerm (fc >>> 4) <;> rw [hpi2] at h <;> try simp at h
    rename_i pu pi1 pi2
    cases hlt : natLt pu 121 <;> rw [hlt] at h <;> try simp at h
    set c0 : Bool := Bool.rec true (Nat.beq pu 0) (Nat.beq u0 0)
    cases hc0 : c0 <;> rw [hc0] at h <;> try simp at h
    set c13 : Bool := Bool.rec true (natLt pu 13) (natLt u0 13)
    cases hc13 : c13 <;> rw [hc13] at h <;> try simp at h
    cases hbpu : ptreeLookupFast tB2 pu <;> rw [hbpu] at h <;> try simp at h
    cases hm1 : ptreeLookupFast tB1 pi1 <;> rw [hm1] at h <;> try simp at h
    cases hm2 : ptreeLookupFast tB1 pi2 <;> rw [hm2] at h <;> try simp at h
    rename_i b_pu m1 m2
    cases hmul : Cert.mulPackedMat9 m1 m2 <;> rw [hmul] at h <;> try simp at h
    rename_i prodP
    cases hbeq : Nat.beq prodP b_pu <;> rw [hbeq] at h <;> try simp at h
    simp only [forceNatK_eq] at h
    cases d with
    | zero =>
      simp only [Nat.add_zero]
      refine ⟨fc, pu, pi1, pi2, b_pu, m1, m2, rfl, hpu, hpi1, hpi2,
        natLt_eq_true.mp hlt, ?_, ?_, hbpu, hm1, hm2, by simpa [Nat.beq_eq.mp hbeq] using hmul⟩
      · intro hu0
        have hb0 : Nat.beq u0 0 = true := Nat.beq_eq.mpr hu0
        dsimp [c0] at hc0; rw [hb0] at hc0; exact Nat.beq_eq.mp hc0
      · intro hu13
        have hb13 : natLt u0 13 = true := natLt_eq_true.mpr hu13
        dsimp [c13] at hc13; rw [hb13] at hc13; exact natLt_eq_true.mp hc13
    | succ d' =>
      simp only [List.length_cons] at hd
      have ih := checkPermOnFactors_sound tB1 tB2 tPerm (u0 + 1) fcs h d' (by omega)
      have hadd : u0 + 1 + d' = u0 + (d' + 1) := by omega
      rw [hadd] at ih
      exact ih

private theorem checkAllAutPerms_sound (tB1 tB2 : PTree ℕ) (b2S fcS : List ℕ) :
    ∀ (perms : List (List ℕ)),
      Cert.checkAllAutPerms tB1 tB2 b2S fcS perms = true →
      ∀ a < perms.length,
        ∃ perm : List ℕ,
          perms[a]? = some perm ∧
          perm.length = 121 ∧
          (∀ k < 121, k ∈ perm) ∧
          Cert.checkPermOnFactors tB1 tB2 (PTree.ofList 8 perm) 0 fcS = true
  | [], _, _, ha => by simp at ha
  | perm :: perms, h, a, ha => by
    unfold Cert.checkAllAutPerms at h
    rw [listLen_eq] at h
    cases hlen : Nat.beq perm.length 121 <;> rw [hlen] at h <;> try simp at h
    rw [strictPTreeNat_eq] at h
    cases hm : Cert.markPermAll perm (PTree.mapFalse (PTree.ofList 8 b2S)) <;>
      rw [hm] at h <;> try simp at h
    rename_i tSeen
    cases hrng : Cert.checkRangeInPerm tSeen 121 <;> rw [hrng] at h <;> try simp at h
    cases hcpf : Cert.checkPermOnFactors tB1 tB2 (PTree.ofList 8 perm) 0 fcS <;>
      rw [hcpf] at h <;> try simp at h
    cases a with
    | zero =>
      refine ⟨perm, rfl, Nat.beq_eq.mp hlen, fun k hk => ?_, hcpf⟩
      have htrue := checkRangeInPerm_sound tSeen 121 hrng k hk
      rcases markPermAll_sound perm _ tSeen hm k htrue with hinit | hmem
      · rw [lookup_mapFalse] at hinit
        cases (PTree.ofList 8 b2S).lookup k <;> simp at hinit
      · exact hmem
    | succ a' =>
      simp only [List.length_cons] at ha
      exact checkAllAutPerms_sound tB1 tB2 b2S fcS perms h a' (by omega)

private theorem verifyB2StructureOn_sound
    (b1L invL b2L b2InvL fcL skL siL apL : List ℕ)
    (h : Cert.verifyB2StructureOn b1L invL b2L b2InvL fcL skL siL apL = true) :
    b2L.length = 121 ∧
    b2InvL.length = 121 ∧
    fcL.length = 121 ∧
    skL.length = 121 ∧
    siL.length = 121 ∧
    apL.length = 4 ∧
    (∀ i < 13, b2L[i]? = b1L[i]?) ∧
    Cert.checkB2Factors (PTree.ofList 5 b1L) (PTree.ofList 5 invL)
      b2L b2InvL fcL = true ∧
    Cert.checkSortedBij (PTree.ofList 8 b2L) 0
      skL siL = true ∧
    Cert.checkAllAutPerms (PTree.ofList 5 b1L) (PTree.ofList 8 b2L)
      b2L fcL (apL.map (unpackRow 121)) = true := by
  delta Cert.verifyB2StructureOn at h
  rw [strictListNat_eq, strictListNat_eq, strictListNat_eq, strictListNat_eq,
      strictListNat_eq, strictListNat_eq, strictListNat_eq, strictListNat_eq] at h
  dsimp only at h
  repeat rw [listLen_eq] at h
  cases h1 : Nat.beq b1L.length 13 <;> rw [h1] at h <;> dsimp only at h <;> (try contradiction)
  cases h2 : Nat.beq b2L.length 121 <;> rw [h2] at h <;> dsimp only at h <;> (try contradiction)
  cases h3 : Nat.beq skL.length 121 <;> rw [h3] at h <;> dsimp only at h <;> (try contradiction)
  cases h4 : Nat.beq apL.length 4 <;> rw [h4] at h <;> dsimp only at h <;> (try contradiction)
  cases h5 : Cert.checkPrefixEq b1L b2L <;> rw [h5] at h <;> dsimp only at h <;> (try contradiction)
  rw [strictPTreeNat_eq, strictPTreeNat_eq, strictPTreeNat_eq, unpackAllRows121_eq] at h
  dsimp only at h
  cases h6 : Cert.checkB2Factors (PTree.ofList 5 b1L) (PTree.ofList 5 invL)
    b2L b2InvL fcL <;> rw [h6] at h <;> dsimp only at h <;> (try contradiction)
  cases h7 : Cert.checkSortedBij (PTree.ofList 8 b2L) 0
    skL siL <;> rw [h7] at h <;> dsimp only at h <;> (try contradiction)
  have hb1len : b1L.length = 13 := Nat.beq_eq.mp h1
  have hb2len : b2L.length = 121 := Nat.beq_eq.mp h2
  have hsklen : skL.length = 121 := Nat.beq_eq.mp h3
  rcases checkB2Factors_sound _ _ _ _ _ h6 with ⟨hinvlen, hfclen, _⟩
  rcases checkSortedBij_sound _ _ _ _ h7 with ⟨hsilen, _, _, _⟩
  refine ⟨hb2len, by omega, by omega, hsklen, by omega, Nat.beq_eq.mp h4, ?_, rfl, rfl, h⟩
  intro i hi
  exact checkPrefixEq_sound b1L b2L h5 i (by rw [hb1len]; exact hi)

theorem b2Structure_unpacked :
    Cert.b2Packed.length = 121 ∧
    Cert.b2InvPacked.length = 121 ∧
    Cert.b2FactorCode.length = 121 ∧
    Cert.b2SortedKeys.length = 121 ∧
    Cert.b2SortedIdx.length = 121 ∧
    Cert.autPermsPacked.length = 4 ∧
    (∀ i < 13, Cert.b2Packed[i]? = Cert.b1Packed[i]?) ∧
    Cert.checkB2Factors (PTree.ofList 5 Cert.b1Packed) (PTree.ofList 5 Cert.b1InvIdx)
      Cert.b2Packed Cert.b2InvPacked Cert.b2FactorCode = true ∧
    Cert.checkSortedBij (PTree.ofList 8 Cert.b2Packed) 0
      Cert.b2SortedKeys Cert.b2SortedIdx = true ∧
    Cert.checkAllAutPerms (PTree.ofList 5 Cert.b1Packed) (PTree.ofList 8 Cert.b2Packed)
      Cert.b2Packed Cert.b2FactorCode (Cert.autPermsPacked.map (unpackRow 121)) = true :=
  verifyB2StructureOn_sound _ _ _ _ _ _ _ _ Cert.verifyB2Structure_true

/-- First factor index `i₁(u) ∈ Fin 13` in `b2SL3 u = b1Gen (b2Factor1 u) * b1Gen (b2Factor2 u)`. -/
def b2Factor1 (u : Fin 121) : Fin 13 :=
  let fc := Cert.b2FactorCode[u.val]'(by rw [b2Structure_unpacked.2.2.1]; exact u.isLt)
  ⟨(fc &&& 15) % 13, Nat.mod_lt _ (by decide)⟩

/-- Second factor index `i₂(u) ∈ Fin 13` in `b2SL3 u = b1Gen (b2Factor1 u) * b1Gen (b2Factor2 u)`. -/
def b2Factor2 (u : Fin 121) : Fin 13 :=
  let fc := Cert.b2FactorCode[u.val]'(by rw [b2Structure_unpacked.2.2.1]; exact u.isLt)
  ⟨(fc >>> 4) % 13, Nat.mod_lt _ (by decide)⟩

/-- The 121-element radius-2 ball `B₂ ⊂ SL₃(ℤ)` constructed directly in `SL₃(ℤ)`. -/
def b2SL3 (u : Fin 121) : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  b1Gen (b2Factor1 u) * b1Gen (b2Factor2 u)

theorem b2Factor_spec (u : Fin 121) :
    let fc := Cert.b2FactorCode[u.val]'(by rw [b2Structure_unpacked.2.2.1]; exact u.isLt)
    let b := Cert.b2Packed[u.val]'(by rw [b2Structure_unpacked.1]; exact u.isLt)
    let bi := Cert.b2InvPacked[u.val]'(by rw [b2Structure_unpacked.2.1]; exact u.isLt)
    fc &&& 15 < 13 ∧ fc >>> 4 < 13 ∧
    (b2Factor1 u).val = fc &&& 15 ∧
    (b2Factor2 u).val = fc >>> 4 ∧
    WellFormedCode b ∧
    WellFormedCode bi ∧
    decodeMat b = (b2SL3 u : Matrix (Fin 3) (Fin 3) ℤ) ∧
    decodeMat bi = (((b2SL3 u)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
      Matrix (Fin 3) (Fin 3) ℤ) := by
  have hlenB2 := b2Structure_unpacked.1
  have hlenInv := b2Structure_unpacked.2.1
  have hlenFC := b2Structure_unpacked.2.2.1
  rcases (checkB2Factors_sound _ _ _ _ _ b2Structure_unpacked.2.2.2.2.2.2.2.1).2.2
      u.val (by rw [hlenB2]; exact u.isLt) with
    ⟨b, bi, fc, m1, m2, inv1, inv2, mi1, mi2, hb, hbi, hfc, hi1, hi2,
      hm1, hm2, hinv1, hinv2, hmi1, hmi2, hpF, hpI⟩
  have hb_eq : Cert.b2Packed[u.val]'(by rw [hlenB2]; exact u.isLt) = b := by
    rw [List.getElem?_eq_getElem (by rw [hlenB2]; exact u.isLt)] at hb
    exact Option.some.inj hb
  have hbi_eq : Cert.b2InvPacked[u.val]'(by rw [hlenInv]; exact u.isLt) = bi := by
    rw [List.getElem?_eq_getElem (by rw [hlenInv]; exact u.isLt)] at hbi
    exact Option.some.inj hbi
  have hfc_eq : Cert.b2FactorCode[u.val]'(by rw [hlenFC]; exact u.isLt) = fc := by
    rw [List.getElem?_eq_getElem (by rw [hlenFC]; exact u.isLt)] at hfc
    exact Option.some.inj hfc
  dsimp only
  rw [hb_eq, hbi_eq, hfc_eq]
  have hf1 : (b2Factor1 u).val = fc &&& 15 := by
    dsimp [b2Factor1]; rw [hfc_eq, Nat.mod_eq_of_lt hi1]
  have hf2 : (b2Factor2 u).val = fc >>> 4 := by
    dsimp [b2Factor2]; rw [hfc_eq, Nat.mod_eq_of_lt hi2]
  rw [ptreeLookupFast_ofList 5 Cert.b1Packed (fc &&& 15) (by rw [b1Packed_length]; decide)
    (by rw [b1Packed_length]; exact hi1)] at hm1
  rw [ptreeLookupFast_ofList 5 Cert.b1Packed (fc >>> 4) (by rw [b1Packed_length]; decide)
    (by rw [b1Packed_length]; exact hi2)] at hm2
  rw [ptreeLookupFast_ofList 5 Cert.b1InvIdx (fc &&& 15) (by rw [b1InvIdx_length]; decide)
    (by rw [b1InvIdx_length]; exact hi1)] at hinv1
  rw [ptreeLookupFast_ofList 5 Cert.b1InvIdx (fc >>> 4) (by rw [b1InvIdx_length]; decide)
    (by rw [b1InvIdx_length]; exact hi2)] at hinv2
  have hm1_eq : m1 = Cert.b1Packed[(b2Factor1 u).val]'(by rw [b1Packed_length]; exact (b2Factor1 u).isLt) := by
    rw [List.getElem?_eq_getElem (by rw [b1Packed_length]; exact hi1)] at hm1
    simpa [hf1] using (Option.some.inj hm1).symm
  have hm2_eq : m2 = Cert.b1Packed[(b2Factor2 u).val]'(by rw [b1Packed_length]; exact (b2Factor2 u).isLt) := by
    rw [List.getElem?_eq_getElem (by rw [b1Packed_length]; exact hi2)] at hm2
    simpa [hf2] using (Option.some.inj hm2).symm
  have hinv1_eq : inv1 = (b1InvFin (b2Factor1 u)).val := by
    dsimp [b1InvFin]
    rw [List.getElem?_eq_getElem (by rw [b1InvIdx_length]; exact hi1)] at hinv1
    simpa [hf1] using (Option.some.inj hinv1).symm
  have hinv2_eq : inv2 = (b1InvFin (b2Factor2 u)).val := by
    dsimp [b1InvFin]
    rw [List.getElem?_eq_getElem (by rw [b1InvIdx_length]; exact hi2)] at hinv2
    simpa [hf2] using (Option.some.inj hinv2).symm
  subst hinv1_eq; subst hinv2_eq
  rw [ptreeLookupFast_ofList 5 Cert.b1Packed (b1InvFin (b2Factor1 u)).val
    (by rw [b1Packed_length]; decide) (by rw [b1Packed_length]; exact (b1InvFin _).isLt)] at hmi1
  rw [ptreeLookupFast_ofList 5 Cert.b1Packed (b1InvFin (b2Factor2 u)).val
    (by rw [b1Packed_length]; decide) (by rw [b1Packed_length]; exact (b1InvFin _).isLt)] at hmi2
  have hmi1_eq : mi1 = Cert.b1Packed[(b1InvFin (b2Factor1 u)).val]'(by rw [b1Packed_length]; exact (b1InvFin _).isLt) := by
    rw [List.getElem?_eq_getElem (by rw [b1Packed_length]; exact (b1InvFin _).isLt)] at hmi1
    exact (Option.some.inj hmi1).symm
  have hmi2_eq : mi2 = Cert.b1Packed[(b1InvFin (b2Factor2 u)).val]'(by rw [b1Packed_length]; exact (b1InvFin _).isLt) := by
    rw [List.getElem?_eq_getElem (by rw [b1Packed_length]; exact (b1InvFin _).isLt)] at hmi2
    exact (Option.some.inj hmi2).symm
  rcases mulPackedMat9_sound hpF with ⟨hwfB, hdecB⟩
  rcases mulPackedMat9_sound hpI with ⟨hwfBi, hdecBi⟩
  refine ⟨hi1, hi2, hf1, hf2, hwfB, hwfBi, ?_, ?_⟩
  · rw [hdecB, hm1_eq, hm2_eq, decodeMat_b1Packed, decodeMat_b1Packed]
    rfl
  · rw [hdecBi, hmi2_eq, hmi1_eq, decodeMat_b1Packed, decodeMat_b1Packed]
    have hinv_sl3 : (b2SL3 u)⁻¹ = b1Gen (b1InvFin (b2Factor2 u)) * b1Gen (b1InvFin (b2Factor1 u)) := by
      rw [b2SL3, mul_inv_rev, b1Gen_inv, b1Gen_inv]
    rw [hinv_sl3]
    rfl

theorem b2SL3_prefix_b1Gen (i : Fin 13) :
    b2SL3 ⟨i.val, by omega⟩ = b1Gen i := by
  have hpref := b2Structure_unpacked.2.2.2.2.2.2.1 i.val i.isLt
  rw [List.getElem?_eq_getElem (by rw [b2Structure_unpacked.1]; omega),
      List.getElem?_eq_getElem (by rw [b1Packed_length]; exact i.isLt)] at hpref
  have hcode := Option.some.inj hpref
  have hdec := (b2Factor_spec ⟨i.val, by omega⟩).2.2.2.2.2.2.1
  dsimp only at hdec
  rw [hcode, decodeMat_b1Packed i] at hdec
  exact Subtype.ext hdec.symm

@[simp]
theorem b2SL3_zero : b2SL3 0 = 1 :=
  b2SL3_prefix_b1Gen 0

theorem b2SortedKeys_pairwise :
    List.Pairwise (· < ·) Cert.b2SortedKeys ∧
    ∀ m : Fin 121,
      ∃ u : Fin 121,
        Cert.b2SortedIdx[m.val]'(by rw [b2Structure_unpacked.2.2.2.2.1]; exact m.isLt) = u.val ∧
        Cert.b2Packed[u.val]'(by rw [b2Structure_unpacked.1]; exact u.isLt) =
          Cert.b2SortedKeys[m.val]'(by rw [b2Structure_unpacked.2.2.2.1]; exact m.isLt) := by
  have hlenB2 := b2Structure_unpacked.1
  have hlenSK := b2Structure_unpacked.2.2.2.1
  have hlenSI := b2Structure_unpacked.2.2.2.2.1
  rcases checkSortedBij_sound _ _ _ _ b2Structure_unpacked.2.2.2.2.2.2.2.2.1 with
    ⟨_, _, hpw, hmem⟩
  refine ⟨hpw, fun m => ?_⟩
  rcases hmem m.val (by rw [hlenSK]; exact m.isLt) with ⟨idx, hidx_lt, hsi, hlk⟩
  rw [ptreeLookupFast_ofList 8 Cert.b2Packed idx (by rw [hlenB2]; decide)
    (by rw [hlenB2]; exact hidx_lt)] at hlk
  rw [List.getElem?_eq_getElem (by rw [hlenSI]; exact m.isLt)] at hsi
  rw [List.getElem?_eq_getElem (by rw [hlenB2]; exact hidx_lt),
      List.getElem?_eq_getElem (by rw [hlenSK]; exact m.isLt)] at hlk
  exact ⟨⟨idx, hidx_lt⟩, Option.some.inj hsi, Option.some.inj hlk⟩

theorem b2SortedIdx_bijective :
    Function.Bijective (fun m : Fin 121 =>
      (⟨(Cert.b2SortedIdx[m.val]'(by rw [b2Structure_unpacked.2.2.2.2.1]; exact m.isLt)) % 121,
        Nat.mod_lt _ (by decide)⟩ : Fin 121)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun m₁ m₂ heq => ?_, rfl⟩
  rcases b2SortedKeys_pairwise with ⟨hpw, hspec⟩
  rcases hspec m₁ with ⟨u₁, hu₁, hk₁⟩
  rcases hspec m₂ with ⟨u₂, hu₂, hk₂⟩
  have hu_eq : u₁ = u₂ := by
    have hv := congrArg Fin.val heq
    dsimp only at hv
    rw [hu₁, hu₂, Nat.mod_eq_of_lt u₁.isLt, Nat.mod_eq_of_lt u₂.isLt] at hv
    exact Fin.ext hv
  subst hu_eq
  have hk_eq : Cert.b2SortedKeys[m₁.val]'(by rw [b2Structure_unpacked.2.2.2.1]; exact m₁.isLt) =
      Cert.b2SortedKeys[m₂.val]'(by rw [b2Structure_unpacked.2.2.2.1]; exact m₂.isLt) := by
    rw [← hk₁, ← hk₂]
  by_contra hne
  have hval_ne : m₁.val ≠ m₂.val := fun hh => hne (Fin.ext hh)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have := List.pairwise_iff_getElem.mp hpw m₁.val m₂.val
      (by rw [b2Structure_unpacked.2.2.2.1]; exact m₁.isLt)
      (by rw [b2Structure_unpacked.2.2.2.1]; exact m₂.isLt) hlt
    omega
  · have := List.pairwise_iff_getElem.mp hpw m₂.val m₁.val
      (by rw [b2Structure_unpacked.2.2.2.1]; exact m₂.isLt)
      (by rw [b2Structure_unpacked.2.2.2.1]; exact m₁.isLt) hgt
    omega

theorem b2Packed_injective :
    Function.Injective (fun u : Fin 121 =>
      Cert.b2Packed[u.val]'(by rw [b2Structure_unpacked.1]; exact u.isLt)) := by
  intro u₁ u₂ heq
  rcases b2SortedIdx_bijective.2 u₁ with ⟨m₁, hm₁⟩
  rcases b2SortedIdx_bijective.2 u₂ with ⟨m₂, hm₂⟩
  rcases b2SortedKeys_pairwise with ⟨hpw, hspec⟩
  rcases hspec m₁ with ⟨u₁', hu₁', hk₁⟩
  rcases hspec m₂ with ⟨u₂', hu₂', hk₂⟩
  have he1 : u₁' = u₁ := by
    have hv := congrArg Fin.val hm₁; dsimp only at hv
    rw [hu₁', Nat.mod_eq_of_lt u₁'.isLt] at hv; exact Fin.ext hv
  have he2 : u₂' = u₂ := by
    have hv := congrArg Fin.val hm₂; dsimp only at hv
    rw [hu₂', Nat.mod_eq_of_lt u₂'.isLt] at hv; exact Fin.ext hv
  subst he1; subst he2
  have hk_eq : Cert.b2SortedKeys[m₁.val]'(by rw [b2Structure_unpacked.2.2.2.1]; exact m₁.isLt) =
      Cert.b2SortedKeys[m₂.val]'(by rw [b2Structure_unpacked.2.2.2.1]; exact m₂.isLt) := by
    rw [← hk₁, ← hk₂]
    exact heq
  by_cases hm_eq : m₁ = m₂
  · subst hm_eq; rw [← hm₁, ← hm₂]
  · have hval_ne : m₁.val ≠ m₂.val := fun hh => hm_eq (Fin.ext hh)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have := List.pairwise_iff_getElem.mp hpw m₁.val m₂.val
        (by rw [b2Structure_unpacked.2.2.2.1]; exact m₁.isLt)
        (by rw [b2Structure_unpacked.2.2.2.1]; exact m₂.isLt) hlt
      omega
    · have := List.pairwise_iff_getElem.mp hpw m₂.val m₁.val
        (by rw [b2Structure_unpacked.2.2.2.1]; exact m₂.isLt)
        (by rw [b2Structure_unpacked.2.2.2.1]; exact m₁.isLt) hgt
      omega

theorem b2SL3_injective : Function.Injective b2SL3 := by
  intro u₁ u₂ heq
  have hwf₁ := (b2Factor_spec u₁).2.2.2.2.1
  have hwf₂ := (b2Factor_spec u₂).2.2.2.2.1
  have hd₁ := (b2Factor_spec u₁).2.2.2.2.2.2.1
  have hd₂ := (b2Factor_spec u₂).2.2.2.2.2.2.1
  have hcode : Cert.b2Packed[u₁.val]'(by rw [b2Structure_unpacked.1]; exact u₁.isLt) =
      Cert.b2Packed[u₂.val]'(by rw [b2Structure_unpacked.1]; exact u₂.isLt) := by
    apply decodeMat_inj hwf₁ hwf₂
    rw [hd₁, hd₂, heq]
  exact b2Packed_injective hcode

/-! ### Four Group Automorphisms `autSL3` of `SL₃(ℤ)` Permuting `B₁` and `B₂` -/

def permMat01 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
def permMat012 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
def diagSign0 : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 0, 0; 0, 1, 0; 0, 0, 1]

private theorem permMat01_mul_self : permMat01 * permMat01 = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

private theorem permMat012_mul_transpose : permMat012 * permMat012ᵀ = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

private theorem transpose_mul_permMat012 : permMat012ᵀ * permMat012 = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

private theorem diagSign0_mul_self : diagSign0 * diagSign0 = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

def autSL3_0 : Matrix.SpecialLinearGroup (Fin 3) ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℤ where
  toFun g := ⟨permMat01 * (g : Matrix (Fin 3) (Fin 3) ℤ) * permMat01, by
    rw [Matrix.det_mul, Matrix.det_mul, g.2]; decide⟩
  map_one' := Subtype.ext (by change permMat01 * 1 * permMat01 = 1; simp [permMat01_mul_self])
  map_mul' g h := Subtype.ext (by
    change permMat01 * ((g : Matrix (Fin 3) (Fin 3) ℤ) * (h : Matrix (Fin 3) (Fin 3) ℤ)) * permMat01 =
      (permMat01 * (g : Matrix (Fin 3) (Fin 3) ℤ) * permMat01) *
        (permMat01 * (h : Matrix (Fin 3) (Fin 3) ℤ) * permMat01)
    calc permMat01 * ((g : Matrix (Fin 3) (Fin 3) ℤ) * (h : Matrix (Fin 3) (Fin 3) ℤ)) * permMat01
        = permMat01 * (g : Matrix (Fin 3) (Fin 3) ℤ) * (permMat01 * permMat01) *
            (h : Matrix (Fin 3) (Fin 3) ℤ) * permMat01 := by
          rw [permMat01_mul_self]; simp [Matrix.mul_assoc]
      _ = (permMat01 * (g : Matrix (Fin 3) (Fin 3) ℤ) * permMat01) *
            (permMat01 * (h : Matrix (Fin 3) (Fin 3) ℤ) * permMat01) := by
          simp [Matrix.mul_assoc])

def autSL3_1 : Matrix.SpecialLinearGroup (Fin 3) ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℤ where
  toFun g := ⟨permMat012 * (g : Matrix (Fin 3) (Fin 3) ℤ) * permMat012ᵀ, by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, g.2]; decide⟩
  map_one' := Subtype.ext (by change permMat012 * 1 * permMat012ᵀ = 1; simp [permMat012_mul_transpose])
  map_mul' g h := Subtype.ext (by
    change permMat012 * ((g : Matrix (Fin 3) (Fin 3) ℤ) * (h : Matrix (Fin 3) (Fin 3) ℤ)) * permMat012ᵀ =
      (permMat012 * (g : Matrix (Fin 3) (Fin 3) ℤ) * permMat012ᵀ) *
        (permMat012 * (h : Matrix (Fin 3) (Fin 3) ℤ) * permMat012ᵀ)
    calc permMat012 * ((g : Matrix (Fin 3) (Fin 3) ℤ) * (h : Matrix (Fin 3) (Fin 3) ℤ)) * permMat012ᵀ
        = permMat012 * (g : Matrix (Fin 3) (Fin 3) ℤ) * (permMat012ᵀ * permMat012) *
            (h : Matrix (Fin 3) (Fin 3) ℤ) * permMat012ᵀ := by
          rw [transpose_mul_permMat012]; simp [Matrix.mul_assoc]
      _ = (permMat012 * (g : Matrix (Fin 3) (Fin 3) ℤ) * permMat012ᵀ) *
            (permMat012 * (h : Matrix (Fin 3) (Fin 3) ℤ) * permMat012ᵀ) := by
          simp [Matrix.mul_assoc])

def autSL3_2 : Matrix.SpecialLinearGroup (Fin 3) ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℤ where
  toFun g := ⟨diagSign0 * (g : Matrix (Fin 3) (Fin 3) ℤ) * diagSign0, by
    rw [Matrix.det_mul, Matrix.det_mul, g.2]; decide⟩
  map_one' := Subtype.ext (by change diagSign0 * 1 * diagSign0 = 1; simp [diagSign0_mul_self])
  map_mul' g h := Subtype.ext (by
    change diagSign0 * ((g : Matrix (Fin 3) (Fin 3) ℤ) * (h : Matrix (Fin 3) (Fin 3) ℤ)) * diagSign0 =
      (diagSign0 * (g : Matrix (Fin 3) (Fin 3) ℤ) * diagSign0) *
        (diagSign0 * (h : Matrix (Fin 3) (Fin 3) ℤ) * diagSign0)
    calc diagSign0 * ((g : Matrix (Fin 3) (Fin 3) ℤ) * (h : Matrix (Fin 3) (Fin 3) ℤ)) * diagSign0
        = diagSign0 * (g : Matrix (Fin 3) (Fin 3) ℤ) * (diagSign0 * diagSign0) *
            (h : Matrix (Fin 3) (Fin 3) ℤ) * diagSign0 := by
          rw [diagSign0_mul_self]; simp [Matrix.mul_assoc]
      _ = (diagSign0 * (g : Matrix (Fin 3) (Fin 3) ℤ) * diagSign0) *
            (diagSign0 * (h : Matrix (Fin 3) (Fin 3) ℤ) * diagSign0) := by
          simp [Matrix.mul_assoc])

noncomputable def autSL3_3 :
    Matrix.SpecialLinearGroup (Fin 3) ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℤ where
  toFun g := ⟨(((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ))ᵀ, by
    rw [Matrix.det_transpose, (g⁻¹).2]⟩
  map_one' := by
    have h1 : (((1⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ))ᵀ = 1 := by
      rw [inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one]
    ext i j
    exact congrFun (congrFun h1 i) j
  map_mul' g h := by
    have hmul : (((g * h)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)ᵀ =
        (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ))ᵀ *
        (((h⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ))ᵀ := by
      rw [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
    ext i j
    exact congrFun (congrFun hmul i) j

/-- The four group-automorphism generators `α₀, α₁, α₂, α₃` of `Aut(SL₃(ℤ), S)`. -/
noncomputable def autSL3 :
    Fin 4 → (Matrix.SpecialLinearGroup (Fin 3) ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℤ)
  | ⟨0, _⟩ => autSL3_0
  | ⟨1, _⟩ => autSL3_1
  | ⟨2, _⟩ => autSL3_2
  | ⟨3, _⟩ => autSL3_3

theorem autSL3_bijective (a : Fin 4) : Function.Bijective (autSL3 a) := by
  fin_cases a
  · exact Function.Involutive.bijective fun g => Subtype.ext (by
      change permMat01 * (permMat01 * (g : Matrix (Fin 3) (Fin 3) ℤ) * permMat01) * permMat01 =
        (g : Matrix (Fin 3) (Fin 3) ℤ)
      calc permMat01 * (permMat01 * (g : Matrix (Fin 3) (Fin 3) ℤ) * permMat01) * permMat01
          = (permMat01 * permMat01) * (g : Matrix (Fin 3) (Fin 3) ℤ) * (permMat01 * permMat01) := by
            simp [Matrix.mul_assoc]
        _ = (g : Matrix (Fin 3) (Fin 3) ℤ) := by
            rw [permMat01_mul_self]; simp)
  · refine Function.bijective_iff_has_inverse.mpr
      ⟨fun g => ⟨permMat012ᵀ * (g : Matrix (Fin 3) (Fin 3) ℤ) * permMat012, by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, g.2]; decide⟩,
       fun g => Subtype.ext (by
        change permMat012ᵀ * (permMat012 * (g : Matrix (Fin 3) (Fin 3) ℤ) * permMat012ᵀ) * permMat012 =
          (g : Matrix (Fin 3) (Fin 3) ℤ)
        calc permMat012ᵀ * (permMat012 * (g : Matrix (Fin 3) (Fin 3) ℤ) * permMat012ᵀ) * permMat012
            = (permMat012ᵀ * permMat012) * (g : Matrix (Fin 3) (Fin 3) ℤ) *
                (permMat012ᵀ * permMat012) := by simp [Matrix.mul_assoc]
          _ = (g : Matrix (Fin 3) (Fin 3) ℤ) := by rw [transpose_mul_permMat012]; simp),
       fun g => Subtype.ext (by
        change permMat012 * (permMat012ᵀ * (g : Matrix (Fin 3) (Fin 3) ℤ) * permMat012) * permMat012ᵀ =
          (g : Matrix (Fin 3) (Fin 3) ℤ)
        calc permMat012 * (permMat012ᵀ * (g : Matrix (Fin 3) (Fin 3) ℤ) * permMat012) * permMat012ᵀ
            = (permMat012 * permMat012ᵀ) * (g : Matrix (Fin 3) (Fin 3) ℤ) *
                (permMat012 * permMat012ᵀ) := by simp [Matrix.mul_assoc]
          _ = (g : Matrix (Fin 3) (Fin 3) ℤ) := by rw [permMat012_mul_transpose]; simp)⟩
  · exact Function.Involutive.bijective fun g => Subtype.ext (by
      change diagSign0 * (diagSign0 * (g : Matrix (Fin 3) (Fin 3) ℤ) * diagSign0) * diagSign0 =
        (g : Matrix (Fin 3) (Fin 3) ℤ)
      calc diagSign0 * (diagSign0 * (g : Matrix (Fin 3) (Fin 3) ℤ) * diagSign0) * diagSign0
          = (diagSign0 * diagSign0) * (g : Matrix (Fin 3) (Fin 3) ℤ) * (diagSign0 * diagSign0) := by
            simp [Matrix.mul_assoc]
        _ = (g : Matrix (Fin 3) (Fin 3) ℤ) := by
            rw [diagSign0_mul_self]; simp)
  · exact Function.Involutive.bijective fun g => by
      let gT : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
        ⟨((g : Matrix (Fin 3) (Fin 3) ℤ))ᵀ, by rw [Matrix.det_transpose, g.2]⟩
      have hmat : ((g : Matrix (Fin 3) (Fin 3) ℤ))ᵀ *
          (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ))ᵀ = 1 := by
        rw [← Matrix.transpose_mul, ← Matrix.SpecialLinearGroup.coe_mul,
            inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one]
      have hmul : gT * autSL3_3 g = 1 := by
        ext i j
        exact congrFun (congrFun hmat i) j
      have hinv_eq : (autSL3_3 g)⁻¹ = gT := by
        calc (autSL3_3 g)⁻¹ = (gT * autSL3_3 g) * (autSL3_3 g)⁻¹ := by rw [hmul, one_mul]
          _ = gT := by rw [mul_assoc, mul_inv_cancel, mul_one]
      have hmat2 : ((((autSL3_3 g)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ))ᵀ = (g : Matrix (Fin 3) (Fin 3) ℤ) := by
        rw [hinv_eq]
        exact Matrix.transpose_transpose _
      ext i j
      exact congrFun (congrFun hmat2 i) j

theorem autPermsPacked_length : Cert.autPermsPacked.length = 4 :=
  Cert.autPermsPacked_length

theorem autPerm13Low_length : Cert.autPerm13Low.length = 4 := rfl

def autPermRaw (a : Fin 4) (u : ℕ) : ℕ :=
  ((Cert.autPermsPacked[a.val]'(by rw [autPermsPacked_length]; exact a.isLt)) >>> (8 * u)) &&& 255

def autPerm13LowFin (a : Fin 4) (i : Fin 13) : Fin 13 :=
  ⟨(((Cert.autPerm13Low[a.val]'(by rw [autPerm13Low_length]; exact a.isLt)) >>> (8 * i.val)) &&& 255) % 13,
    Nat.mod_lt _ (by decide)⟩

def autPerm (a : Fin 4) (u : Fin 121) : Fin 121 :=
  ⟨autPermRaw a u.val % 121, Nat.mod_lt _ (by decide)⟩

def autPerm13 (a : Fin 4) (i : Fin 13) : Fin 13 :=
  ⟨autPermRaw a i.val % 13, Nat.mod_lt _ (by decide)⟩

private theorem bool_casesOn_false_eq_true {b t : Bool}
    (h : Bool.casesOn b false t = true) : b = true ∧ t = true := by
  cases b <;> cases t <;> simp_all

set_option maxRecDepth 4096 in
private theorem checkAutPerm13Rows_step (low row : ℕ) (lows rows : List ℕ) :
    Cert.checkAutPerm13Rows (low :: lows) (row :: rows) =
      Bool.casesOn (Cert.checkPrefixEq (unpackRow (nat_lit 13) low) (unpackRow (nat_lit 121) row))
        false (Cert.checkAutPerm13Rows lows rows) := by
  have hb1 : Cert.unpackBytes (nat_lit 13) low = some (unpackRow (nat_lit 13) low) :=
    unpackBytes_eq (nat_lit 13) low
  have hb2 : Cert.unpackBytes (nat_lit 121) row = some (unpackRow (nat_lit 121) row) :=
    unpackBytes_eq (nat_lit 121) row
  dsimp only [Cert.checkAutPerm13Rows]
  rw [hb1, hb2]

private theorem checkAutPerm13Rows_sound : ∀ (lows rows : List ℕ),
    Cert.checkAutPerm13Rows lows rows = true →
    ∀ a < lows.length,
      ∃ low row : ℕ,
        lows[a]? = some low ∧
        rows[a]? = some row ∧
        Cert.checkPrefixEq (unpackRow 13 low) (unpackRow 121 row) = true
  | [], _, _, _, ha => by simp at ha
  | _ :: _, [], h, _, _ => absurd h Bool.false_ne_true
  | low :: lows, row :: rows, h, a, ha => by
    rw [checkAutPerm13Rows_step] at h
    rcases bool_casesOn_false_eq_true h with ⟨hp, hrest⟩
    cases a with
    | zero => exact ⟨low, row, rfl, rfl, hp⟩
    | succ a' =>
      simp only [List.length_cons] at ha
      exact checkAutPerm13Rows_sound lows rows hrest a' (by omega)

theorem autPerm13_eq_low (a : Fin 4) (i : Fin 13) :
    autPerm13 a i = autPerm13LowFin a i := by
  rcases checkAutPerm13Rows_sound _ _ Cert.checkAutPerm13Rows_true a.val
      (by rw [autPerm13Low_length]; exact a.isLt) with ⟨low, row, hlow, hrow, hpref⟩
  rw [List.getElem?_eq_getElem (by rw [autPerm13Low_length]; exact a.isLt)] at hlow
  rw [List.getElem?_eq_getElem (by rw [autPermsPacked_length]; exact a.isLt)] at hrow
  have hl_eq := (Option.some.inj hlow).symm; subst hl_eq
  have hr_eq := (Option.some.inj hrow).symm; subst hr_eq
  have hbyte := checkPrefixEq_sound _ _ hpref i.val (by rw [unpackRow_length]; exact i.isLt)
  rw [unpackRow_getElem? 121 _ i.val (by omega),
      unpackRow_getElem? 13 _ i.val i.isLt] at hbyte
  apply Fin.ext
  dsimp [autPerm13, autPerm13LowFin, autPermRaw]
  rw [Option.some.inj hbyte]

theorem autPerm_raw_spec (a : Fin 4) (u : Fin 121) :
    autPermRaw a u.val < 121 ∧
    (autPerm a u).val = autPermRaw a u.val ∧
    (u.val = 0 → (autPerm a u).val = 0) ∧
    (u.val < 13 → autPermRaw a u.val < 13) ∧
    b2SL3 (autPerm a u) =
      b1Gen (autPerm13 a (b2Factor1 u)) * b1Gen (autPerm13 a (b2Factor2 u)) := by
  have hall := b2Structure_unpacked.2.2.2.2.2.2.2.2.2
  have hlenA : (Cert.autPermsPacked.map (unpackRow 121)).length = 4 := by
    simp [autPermsPacked_length]
  rcases checkAllAutPerms_sound _ _ _ _ _ hall a.val (by rw [hlenA]; exact a.isLt) with
    ⟨perm, hperm, _, _, hcpf⟩
  rw [List.getElem?_eq_getElem (by rw [hlenA]; exact a.isLt), List.getElem_map] at hperm
  have hperm_eq : perm = unpackRow 121
      (Cert.autPermsPacked[a.val]'(by rw [autPermsPacked_length]; exact a.isLt)) :=
    (Option.some.inj hperm).symm
  subst hperm_eq
  have hlenFC := b2Structure_unpacked.2.2.1
  have hlenB2 := b2Structure_unpacked.1
  have hlookup_perm : ∀ k < 121,
      ptreeLookupFast (PTree.ofList 8 (unpackRow 121
        (Cert.autPermsPacked[a.val]'(by rw [autPermsPacked_length]; exact a.isLt)))) k =
        some (autPermRaw a k) := by
    intro k hk
    rw [ptreeLookupFast_ofList 8 _ k (by rw [unpackRow_length]; decide)
      (by rw [unpackRow_length]; exact hk)]
    exact unpackRow_getElem? 121 _ k hk
  rcases checkPermOnFactors_sound _ _ _ 0 Cert.b2FactorCode hcpf u.val (by rw [hlenFC]; exact u.isLt) with
    ⟨fc, pu, pi1, pi2, b_pu, m1, m2, hfc, hpu, hpi1, hpi2, hpu_lt, h0, h13, hbpu, hm1, hm2, hmul⟩
  simp only [Nat.zero_add] at hpu h0 h13
  rw [hlookup_perm u.val u.isLt] at hpu
  have hpu_eq : pu = autPermRaw a u.val := (Option.some.inj hpu).symm
  subst hpu_eq
  have hau_val : (autPerm a u).val = autPermRaw a u.val :=
    Nat.mod_eq_of_lt hpu_lt
  have hspec := b2Factor_spec u
  have hfc_eq : Cert.b2FactorCode[u.val]'(by rw [hlenFC]; exact u.isLt) = fc := by
    rw [List.getElem?_eq_getElem (by rw [hlenFC]; exact u.isLt)] at hfc
    exact Option.some.inj hfc
  have hf1 : (b2Factor1 u).val = fc &&& 15 := by simpa [hfc_eq] using hspec.2.2.1
  have hf2 : (b2Factor2 u).val = fc >>> 4 := by simpa [hfc_eq] using hspec.2.2.2.1
  have hi1_lt : fc &&& 15 < 13 := by omega
  have hi2_lt : fc >>> 4 < 13 := by omega
  rw [hlookup_perm (fc &&& 15) (by omega)] at hpi1
  rw [hlookup_perm (fc >>> 4) (by omega)] at hpi2
  have hpi1_eq : pi1 = autPermRaw a (b2Factor1 u).val := by
    rw [hf1]; exact (Option.some.inj hpi1).symm
  have hpi2_eq : pi2 = autPermRaw a (b2Factor2 u).val := by
    rw [hf2]; exact (Option.some.inj hpi2).symm
  subst hpi1_eq; subst hpi2_eq
  -- Also extract `< 13` for `autPermRaw a (b2Factor1 u).val` and `autPermRaw a (b2Factor2 u).val`
  have hpi1_lt : autPermRaw a (b2Factor1 u).val < 13 := by
    rcases checkPermOnFactors_sound _ _ _ 0 Cert.b2FactorCode hcpf (b2Factor1 u).val
      (by rw [hlenFC]; omega) with
      ⟨_, pu1, _, _, _, _, _, _, hpu1, _, _, _, _, h13_1, _, _, _, _⟩
    simp only [Nat.zero_add] at hpu1 h13_1
    rw [hlookup_perm _ (by omega)] at hpu1
    have := (Option.some.inj hpu1).symm; subst this
    exact h13_1 (b2Factor1 u).isLt
  have hpi2_lt : autPermRaw a (b2Factor2 u).val < 13 := by
    rcases checkPermOnFactors_sound _ _ _ 0 Cert.b2FactorCode hcpf (b2Factor2 u).val
      (by rw [hlenFC]; omega) with
      ⟨_, pu2, _, _, _, _, _, _, hpu2, _, _, _, _, h13_2, _, _, _, _⟩
    simp only [Nat.zero_add] at hpu2 h13_2
    rw [hlookup_perm _ (by omega)] at hpu2
    have := (Option.some.inj hpu2).symm; subst this
    exact h13_2 (b2Factor2 u).isLt
  refine ⟨hpu_lt, hau_val, fun hu0 => by rw [hau_val]; exact h0 hu0, h13, ?_⟩
  rw [ptreeLookupFast_ofList 8 Cert.b2Packed _ (by rw [hlenB2]; decide)
    (by rw [hlenB2]; exact hpu_lt)] at hbpu
  rw [ptreeLookupFast_ofList 5 Cert.b1Packed _ (by rw [b1Packed_length]; decide)
    (by rw [b1Packed_length]; exact hpi1_lt)] at hm1
  rw [ptreeLookupFast_ofList 5 Cert.b1Packed _ (by rw [b1Packed_length]; decide)
    (by rw [b1Packed_length]; exact hpi2_lt)] at hm2
  have hbpu_eq : b_pu = Cert.b2Packed[(autPerm a u).val]'(by rw [hlenB2]; exact (autPerm a u).isLt) := by
    rw [List.getElem?_eq_getElem (by rw [hlenB2]; exact hpu_lt)] at hbpu
    simpa [hau_val] using (Option.some.inj hbpu).symm
  have ha13_1 : (autPerm13 a (b2Factor1 u)).val = autPermRaw a (b2Factor1 u).val :=
    Nat.mod_eq_of_lt hpi1_lt
  have ha13_2 : (autPerm13 a (b2Factor2 u)).val = autPermRaw a (b2Factor2 u).val :=
    Nat.mod_eq_of_lt hpi2_lt
  have hm1_eq : m1 = Cert.b1Packed[(autPerm13 a (b2Factor1 u)).val]'(by
      rw [b1Packed_length]; exact (autPerm13 a _).isLt) := by
    rw [List.getElem?_eq_getElem (by rw [b1Packed_length]; exact hpi1_lt)] at hm1
    simpa [ha13_1] using (Option.some.inj hm1).symm
  have hm2_eq : m2 = Cert.b1Packed[(autPerm13 a (b2Factor2 u)).val]'(by
      rw [b1Packed_length]; exact (autPerm13 a _).isLt) := by
    rw [List.getElem?_eq_getElem (by rw [b1Packed_length]; exact hpi2_lt)] at hm2
    simpa [ha13_2] using (Option.some.inj hm2).symm
  rcases mulPackedMat9_sound hmul with ⟨_, hdec⟩
  rw [hbpu_eq, hm1_eq, hm2_eq, decodeMat_b1Packed, decodeMat_b1Packed,
      (b2Factor_spec (autPerm a u)).2.2.2.2.2.2.1] at hdec
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact hdec

theorem autSL3_b1Gen (a : Fin 4) (i : Fin 13) :
    autSL3 a (b1Gen i) = b1Gen (autPerm13 a i) := by
  rw [autPerm13_eq_low a i]
  fin_cases a
  · ext r c
    change (permMat01 * (b1Gen i : Matrix (Fin 3) (Fin 3) ℤ) * permMat01) r c =
      (b1Gen (autPerm13LowFin 0 i) : Matrix (Fin 3) (Fin 3) ℤ) r c
    rw [coe_b1Gen, coe_b1Gen]
    fin_cases r <;> fin_cases c <;> (revert i; decide +kernel)
  · ext r c
    change (permMat012 * (b1Gen i : Matrix (Fin 3) (Fin 3) ℤ) * permMat012ᵀ) r c =
      (b1Gen (autPerm13LowFin 1 i) : Matrix (Fin 3) (Fin 3) ℤ) r c
    rw [coe_b1Gen, coe_b1Gen]
    fin_cases r <;> fin_cases c <;> (revert i; decide +kernel)
  · ext r c
    change (diagSign0 * (b1Gen i : Matrix (Fin 3) (Fin 3) ℤ) * diagSign0) r c =
      (b1Gen (autPerm13LowFin 2 i) : Matrix (Fin 3) (Fin 3) ℤ) r c
    rw [coe_b1Gen, coe_b1Gen]
    fin_cases r <;> fin_cases c <;> (revert i; decide +kernel)
  · ext r c
    change (((b1Gen i)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
      Matrix (Fin 3) (Fin 3) ℤ)ᵀ r c =
      (b1Gen (autPerm13LowFin 3 i) : Matrix (Fin 3) (Fin 3) ℤ) r c
    rw [b1Gen_inv i, coe_b1Gen, coe_b1Gen]
    fin_cases r <;> fin_cases c <;> (revert i; decide +kernel)

theorem autSL3_b2SL3 (a : Fin 4) (u : Fin 121) :
    autSL3 a (b2SL3 u) = b2SL3 (autPerm a u) := by
  rw [b2SL3, map_mul, autSL3_b1Gen, autSL3_b1Gen, (autPerm_raw_spec a u).2.2.2.2]

theorem autPerm_injective (a : Fin 4) : Function.Injective (autPerm a) := by
  intro u v huv
  have h1 : autSL3 a (b2SL3 u) = autSL3 a (b2SL3 v) := by
    rw [autSL3_b2SL3, autSL3_b2SL3, huv]
  exact b2SL3_injective ((autSL3_bijective a).1 h1)

theorem autPerm_bijective (a : Fin 4) : Function.Bijective (autPerm a) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨autPerm_injective a, rfl⟩

noncomputable def autPermEquiv (a : Fin 4) : Fin 121 ≃ Fin 121 :=
  Equiv.ofBijective (autPerm a) (autPerm_bijective a)

theorem autPerm13_injective (a : Fin 4) : Function.Injective (autPerm13 a) := by
  intro i j hij
  have hb1 : b1Gen (autPerm13 a i) = b1Gen (autPerm13 a j) := by rw [hij]
  rw [← autSL3_b1Gen, ← autSL3_b1Gen] at hb1
  have hgen := (autSL3_bijective a).1 hb1
  rw [← b2SL3_prefix_b1Gen i, ← b2SL3_prefix_b1Gen j] at hgen
  have hfin := b2SL3_injective hgen
  exact Fin.ext (by simpa using congrArg Fin.val hfin)

theorem autPerm13_bijective (a : Fin 4) : Function.Bijective (autPerm13 a) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨autPerm13_injective a, rfl⟩

noncomputable def autPerm13Equiv (a : Fin 4) : Fin 13 ≃ Fin 13 :=
  Equiv.ofBijective (autPerm13 a) (autPerm13_bijective a)

theorem lapCoeffZ_autPerm13 (a : Fin 4) (i : Fin 13) :
    lapCoeffZ (autPerm13 a i) = lapCoeffZ i := by
  rw [autPerm13_eq_low a i]
  revert a i; decide +kernel

/-! ## 4. Orbit Table, `≤ 6`-Step Schreier Witness Induction, and Graph-Laplacian PSD of `gMatZ` -/

theorem orbitRowsPacked_length : Cert.orbitRowsPacked.length = 121 :=
  Cert.orbitRowsPacked_length
theorem stepDistRowsPacked_length : Cert.stepDistRowsPacked.length = 121 :=
  Cert.stepDistRowsPacked_length
theorem orbitRepsPacked_length : Cert.orbitRepsPacked.length = 209 :=
  Cert.orbitRepsPacked_length
theorem gOrbitNat_length : Cert.gOrbitNat.length = 209 :=
  Cert.gOrbitNat_length
theorem rOrbitNat_length : Cert.rOrbitNat.length = 209 :=
  Cert.rOrbitNat_length

def orbRowCode (u : Fin 121) : ℕ :=
  Cert.orbitRowsPacked[u.val]'(by rw [orbitRowsPacked_length]; exact u.isLt)

def sdRowCode (u : Fin 121) : ℕ :=
  Cert.stepDistRowsPacked[u.val]'(by rw [stepDistRowsPacked_length]; exact u.isLt)

def repCodeAt (k : Fin 209) : ℕ :=
  Cert.orbitRepsPacked[k.val]'(by rw [orbitRepsPacked_length]; exact k.isLt)

def gNatAt (k : Fin 209) : ℕ :=
  Cert.gOrbitNat[k.val]'(by rw [gOrbitNat_length]; exact k.isLt)

def rNatAt (k : Fin 209) : ℕ :=
  Cert.rOrbitNat[k.val]'(by rw [rOrbitNat_length]; exact k.isLt)

theorem orbitRowsPacked_getElem? (u : Fin 121) :
    Cert.orbitRowsPacked[u.val]? = some (orbRowCode u) :=
  List.getElem?_eq_getElem (by rw [orbitRowsPacked_length]; exact u.isLt)

theorem stepDistRowsPacked_getElem? (u : Fin 121) :
    Cert.stepDistRowsPacked[u.val]? = some (sdRowCode u) :=
  List.getElem?_eq_getElem (by rw [stepDistRowsPacked_length]; exact u.isLt)

theorem orbitRepsPacked_getElem? (k : Fin 209) :
    Cert.orbitRepsPacked[k.val]? = some (repCodeAt k) :=
  List.getElem?_eq_getElem (by rw [orbitRepsPacked_length]; exact k.isLt)

theorem gOrbitNat_getElem? (k : Fin 209) :
    Cert.gOrbitNat[k.val]? = some (gNatAt k) :=
  List.getElem?_eq_getElem (by rw [gOrbitNat_length]; exact k.isLt)

theorem rOrbitNat_getElem? (k : Fin 209) :
    Cert.rOrbitNat[k.val]? = some (rNatAt k) :=
  List.getElem?_eq_getElem (by rw [rOrbitNat_length]; exact k.isLt)

attribute [irreducible] orbRowCode sdRowCode repCodeAt gNatAt rNatAt

def orbRaw (u v : Fin 121) : ℕ :=
  (orbRowCode u >>> (8 * v.val)) &&& 255

def sdRaw (u v : Fin 121) : ℕ :=
  (sdRowCode u >>> (8 * v.val)) &&& 255

def orbId (u v : Fin 121) : Fin 209 :=
  ⟨orbRaw u v % 209, Nat.mod_lt _ (by decide)⟩

def repU (k : Fin 209) : Fin 121 :=
  ⟨(repCodeAt k &&& 127) % 121, Nat.mod_lt _ (by decide)⟩

def repV (k : Fin 209) : Fin 121 :=
  ⟨(repCodeAt k >>> 7) % 121, Nat.mod_lt _ (by decide)⟩

def gOrbitZ (k : Fin 209) : ℤ :=
  (gNatAt k : ℤ) - 60000

def rOrbitZ (k : Fin 209) : ℤ :=
  (rNatAt k : ℤ) - 450000

/-- The symmetric `121 × 121` integer Kazhdan SOS Gram matrix `G_ℤ` (`8192 Δ² - 1024 Δ = B₂ᵀ G_ℤ B₂`). -/
def gMatZ (u v : Fin 121) : ℤ :=
  gOrbitZ (orbId u v)

/-- The symmetric `121 × 121` integer Cholesky-like factor `R_ℤ`. -/
def rMatZ (u v : Fin 121) : ℤ :=
  rOrbitZ (orbId u v)

/-- The graph-Laplacian residual `W = 121 · 2048² G_ℤ - 121 R_ℤ R_ℤᵀ`. -/
def wMatZ (u v : Fin 121) : ℤ :=
  507510784 * gMatZ u v - 121 * ∑ w : Fin 121, rMatZ u w * rMatZ v w

private theorem map_getElem?_of_getElem? {α β : Type} {xs : List α} {i : ℕ} {x : α}
    (f : α → β) (h : xs[i]? = some x) :
    (xs.map f)[i]? = some (f x) := by
  rw [List.getElem?_map, h]; rfl

private def tOrbCert : PTree (PTree ℕ) :=
  PTree.ofList 8 ((Cert.orbitRowsPacked.map (unpackRow 121)).map (PTree.ofList 8))

private def tSDCert : PTree (PTree ℕ) :=
  PTree.ofList 8 ((Cert.stepDistRowsPacked.map (unpackRow 121)).map (PTree.ofList 8))

private def tAutCert : PTree (PTree ℕ) :=
  PTree.ofList 3 ((Cert.autPermsPacked.map (unpackRow 121)).map (PTree.ofList 8))

private def tOrbRowsCert : PTree (List ℕ) :=
  PTree.ofList 8 (Cert.orbitRowsPacked.map (unpackRow 121))

private def tRepsCert : PTree ℕ :=
  PTree.ofList 9 Cert.orbitRepsPacked

private def tGCert : PTree ℕ :=
  PTree.ofList 9 Cert.gOrbitNat

private def tRCert : PTree ℕ :=
  PTree.ofList 9 Cert.rOrbitNat

private theorem tOrbCert_lookup (u v : Fin 121) :
    ∃ tRow : PTree ℕ,
      ptreeLookupFast tOrbCert u.val = some tRow ∧
      ptreeLookupFast tRow v.val = some (orbRaw u v) := by
  refine ⟨PTree.ofList 8 (unpackRow 121 (orbRowCode u)), ?_, ?_⟩
  · unfold tOrbCert
    rw [ptreeLookupFast_ofList 8 _ u.val
      (by rw [List.length_map, List.length_map, orbitRowsPacked_length]; decide)
      (by rw [List.length_map, List.length_map, orbitRowsPacked_length]; exact u.isLt)]
    exact map_getElem?_of_getElem? (PTree.ofList 8)
      (map_getElem?_of_getElem? (unpackRow 121) (orbitRowsPacked_getElem? u))
  · rw [ptreeLookupFast_ofList 8 _ v.val (by rw [unpackRow_length]; decide)
      (by rw [unpackRow_length]; exact v.isLt)]
    exact unpackRow_getElem? 121 (orbRowCode u) v.val v.isLt

private theorem tSDCert_lookup (u v : Fin 121) :
    ∃ tRow : PTree ℕ,
      ptreeLookupFast tSDCert u.val = some tRow ∧
      ptreeLookupFast tRow v.val = some (sdRaw u v) := by
  refine ⟨PTree.ofList 8 (unpackRow 121 (sdRowCode u)), ?_, ?_⟩
  · unfold tSDCert
    rw [ptreeLookupFast_ofList 8 _ u.val
      (by rw [List.length_map, List.length_map, stepDistRowsPacked_length]; decide)
      (by rw [List.length_map, List.length_map, stepDistRowsPacked_length]; exact u.isLt)]
    exact map_getElem?_of_getElem? (PTree.ofList 8)
      (map_getElem?_of_getElem? (unpackRow 121) (stepDistRowsPacked_getElem? u))
  · rw [ptreeLookupFast_ofList 8 _ v.val (by rw [unpackRow_length]; decide)
      (by rw [unpackRow_length]; exact v.isLt)]
    exact unpackRow_getElem? 121 (sdRowCode u) v.val v.isLt

private theorem tAutCert_lookup (a : Fin 4) (u : Fin 121) :
    ∃ tRow : PTree ℕ,
      ptreeLookupFast tAutCert a.val = some tRow ∧
      ptreeLookupFast tRow u.val = some (autPerm a u).val := by
  refine ⟨PTree.ofList 8 (unpackRow 121
    (Cert.autPermsPacked[a.val]'(by rw [autPermsPacked_length]; exact a.isLt))), ?_, ?_⟩
  · unfold tAutCert
    rw [ptreeLookupFast_ofList 3 _ a.val
      (by rw [List.length_map, List.length_map, autPermsPacked_length]; decide)
      (by rw [List.length_map, List.length_map, autPermsPacked_length]; exact a.isLt)]
    exact map_getElem?_of_getElem? (PTree.ofList 8)
      (map_getElem?_of_getElem? (unpackRow 121)
        (List.getElem?_eq_getElem (by rw [autPermsPacked_length]; exact a.isLt)))
  · rw [ptreeLookupFast_ofList 8 _ u.val (by rw [unpackRow_length]; decide)
      (by rw [unpackRow_length]; exact u.isLt),
      (autPerm_raw_spec a u).2.1]
    exact unpackRow_getElem? 121 _ u.val u.isLt

private theorem tOrbRowsCert_lookup (u : Fin 121) :
    ptreeLookupFast tOrbRowsCert u.val = some (unpackRow 121 (orbRowCode u)) := by
  unfold tOrbRowsCert
  rw [ptreeLookupFast_ofList 8 _ u.val
    (by rw [List.length_map, orbitRowsPacked_length]; decide)
    (by rw [List.length_map, orbitRowsPacked_length]; exact u.isLt)]
  exact map_getElem?_of_getElem? (unpackRow 121) (orbitRowsPacked_getElem? u)

private theorem tRepsCert_lookup (k : Fin 209) :
    ptreeLookupFast tRepsCert k.val = some (repCodeAt k) := by
  unfold tRepsCert
  rw [ptreeLookupFast_ofList 9 _ k.val
    (by rw [orbitRepsPacked_length]; decide)
    (by rw [orbitRepsPacked_length]; exact k.isLt)]
  exact orbitRepsPacked_getElem? k

private theorem tGCert_lookup (k : Fin 209) :
    ptreeLookupFast tGCert k.val = some (gNatAt k) := by
  unfold tGCert
  rw [ptreeLookupFast_ofList 9 _ k.val
    (by rw [gOrbitNat_length]; decide)
    (by rw [gOrbitNat_length]; exact k.isLt)]
  exact gOrbitNat_getElem? k

private theorem tRCert_lookup (k : Fin 209) :
    ptreeLookupFast tRCert k.val = some (rNatAt k) := by
  unfold tRCert
  rw [ptreeLookupFast_ofList 9 _ k.val
    (by rw [rOrbitNat_length]; decide)
    (by rw [rOrbitNat_length]; exact k.isLt)]
  exact rOrbitNat_getElem? k

private theorem verifyOrbitsAndGramPSDOn_sound
    (opL sdpL apL repsL gL rL : List ℕ)
    (h : Cert.verifyOrbitsAndGramPSDOn opL sdpL apL repsL gL rL = true) :
    Cert.checkOrbitRepsValid
      (PTree.ofList 8 ((opL.map (unpackRow 121)).map (PTree.ofList 8))) 0 repsL = true ∧
    Cert.checkWitnessAll
      (PTree.ofList 8 ((opL.map (unpackRow 121)).map (PTree.ofList 8)))
      (PTree.ofList 8 ((sdpL.map (unpackRow 121)).map (PTree.ofList 8)))
      (PTree.ofList 3 ((apL.map (unpackRow 121)).map (PTree.ofList 8)))
      (PTree.ofList 9 repsL) 0
      (opL.map (unpackRow 121))
      (sdpL.map (unpackRow 121)) = true ∧
    Cert.checkRowSumsFromOrbits (PTree.ofList 9 gL) 7260000
      (opL.map (unpackRow 121)) = true ∧
    Cert.checkRowSumsFromOrbits (PTree.ofList 9 rL) 54450000
      (opL.map (unpackRow 121)) = true ∧
    Cert.checkPSDOnOrbitReps
      (PTree.ofList 8 (opL.map (unpackRow 121)))
      (PTree.ofList 9 gL) (PTree.ofList 9 rL) 0 repsL = true := by
  delta Cert.verifyOrbitsAndGramPSDOn at h
  rw [strictListNat_eq, strictListNat_eq, strictListNat_eq,
      strictListNat_eq, strictListNat_eq, strictListNat_eq] at h
  dsimp only at h
  rw [unpackAllRows121_eq, unpackAllRows121_eq, unpackAllRows121_eq] at h
  dsimp only at h
  rw [expandStrictOrbitRows_eq] at h
  dsimp only at h
  rw [buildRowPTrees_eq, buildRowPTrees_eq, buildRowPTrees_eq,
      strictPTreeNat_eq, strictPTreeNat_eq, strictPTreeNat_eq, strictPTreeList_eq] at h
  dsimp only at h
  rw [strictPTree2_eq, strictPTree2_eq, strictPTree2_eq] at h
  dsimp only at h
  rw [listLen_eq, listLen_eq] at h
  cases hg : Nat.beq gL.length 209 <;> rw [hg] at h <;> dsimp only at h <;> (try contradiction)
  cases hr : Nat.beq rL.length 209 <;> rw [hr] at h <;> dsimp only at h <;> (try contradiction)
  cases h1 : Cert.checkOrbitRepsValid
    (PTree.ofList 8 ((opL.map (unpackRow 121)).map (PTree.ofList 8))) 0 repsL <;>
    rw [h1] at h <;> dsimp only at h <;> (try contradiction)
  cases h2 : Cert.checkWitnessAll
    (PTree.ofList 8 ((opL.map (unpackRow 121)).map (PTree.ofList 8)))
    (PTree.ofList 8 ((sdpL.map (unpackRow 121)).map (PTree.ofList 8)))
    (PTree.ofList 3 ((apL.map (unpackRow 121)).map (PTree.ofList 8)))
    (PTree.ofList 9 repsL) 0 (opL.map (unpackRow 121)) (sdpL.map (unpackRow 121)) <;>
    rw [h2] at h <;> dsimp only at h <;> (try contradiction)
  cases h3 : Cert.checkRowSumsFromOrbits (PTree.ofList 9 gL) 7260000
    (opL.map (unpackRow 121)) <;>
    rw [h3] at h <;> dsimp only at h <;> (try contradiction)
  cases h4 : Cert.checkRowSumsFromOrbits (PTree.ofList 9 rL) 54450000
    (opL.map (unpackRow 121)) <;>
    rw [h4] at h <;> dsimp only at h <;> (try contradiction)
  exact ⟨rfl, rfl, rfl, rfl, h⟩

private theorem orbitsAndGramPSD_unpacked :
    Cert.checkOrbitRepsValid tOrbCert 0 Cert.orbitRepsPacked = true ∧
    Cert.checkWitnessAll tOrbCert tSDCert tAutCert tRepsCert 0
      (Cert.orbitRowsPacked.map (unpackRow 121))
      (Cert.stepDistRowsPacked.map (unpackRow 121)) = true ∧
    Cert.checkRowSumsFromOrbits tGCert 7260000
      (Cert.orbitRowsPacked.map (unpackRow 121)) = true ∧
    Cert.checkRowSumsFromOrbits tRCert 54450000
      (Cert.orbitRowsPacked.map (unpackRow 121)) = true ∧
    Cert.checkPSDOnOrbitReps tOrbRowsCert tGCert tRCert 0
      Cert.orbitRepsPacked = true := by
  delta tOrbCert tSDCert tAutCert tOrbRowsCert tRepsCert tGCert tRCert
  exact verifyOrbitsAndGramPSDOn_sound _ _ _ _ _ _ Cert.verifyOrbitsAndGramPSD_true

private theorem verifyAutPreservesOrbitsOn_sound
    (opL apL : List ℕ)
    (h : Cert.verifyAutPreservesOrbitsOn opL apL = true) :
    Cert.checkAllPermsPreserveOrb
      (PTree.ofList 8 ((opL.map (unpackRow 121)).map (PTree.ofList 8)))
      (opL.map (unpackRow 121))
      (apL.map (unpackRow 121)) = true := by
  delta Cert.verifyAutPreservesOrbitsOn at h
  rw [strictListNat_eq, strictListNat_eq] at h
  dsimp only at h
  rw [unpackAllRows121_eq, unpackAllRows121_eq] at h
  dsimp only at h
  rw [expandStrictOrbitRows_eq] at h
  dsimp only at h
  rw [buildRowPTrees_eq] at h
  dsimp only at h
  rw [strictPTree2_eq] at h
  dsimp only at h
  exact h

private theorem autPreservesOrbits_unpacked :
    Cert.checkAllPermsPreserveOrb tOrbCert
      (Cert.orbitRowsPacked.map (unpackRow 121))
      (Cert.autPermsPacked.map (unpackRow 121)) = true := by
  delta tOrbCert
  exact verifyAutPreservesOrbitsOn_sound _ _ Cert.verifyAutPreservesOrbits_true

attribute [irreducible] tOrbCert tSDCert tAutCert tOrbRowsCert tRepsCert tGCert tRCert

private theorem checkOrbitRepsValid_sound (tOrb : PTree (PTree ℕ)) :
    ∀ (k0 : ℕ) (codes : List ℕ),
      Cert.checkOrbitRepsValid tOrb k0 codes = true →
      ∀ d < codes.length,
        ∃ (code : ℕ) (tRow : PTree ℕ),
          codes[d]? = some code ∧
          code &&& 127 < 121 ∧
          code >>> 7 < 121 ∧
          ptreeLookupFast tOrb (code &&& 127) = some tRow ∧
          ptreeLookupFast tRow (code >>> 7) = some (k0 + d)
  | _, [], _, _, hd => by simp at hd
  | k0, code :: rest, h, d, hd => by
    unfold Cert.checkOrbitRepsValid at h
    dsimp only [nat_land_eq, nat_shiftRight_eq] at h
    cases hru : natLt (code &&& 127) 121 <;> rw [hru] at h <;> dsimp only at h <;> try simp at h
    cases hrv : natLt (code >>> 7) 121 <;> rw [hrv] at h <;> dsimp only at h <;> try simp at h
    cases htr : ptreeLookupFast tOrb (code &&& 127) <;> rw [htr] at h <;> dsimp only at h <;> try simp at h
    rename_i tRow
    cases hoid : ptreeLookupFast tRow (code >>> 7) <;> rw [hoid] at h <;> dsimp only at h <;> try simp at h
    rename_i oid
    cases hbeq : Nat.beq oid k0 <;> rw [hbeq] at h <;> dsimp only at h <;> try simp at h
    simp only [forceNatK_eq] at h
    cases d with
    | zero =>
      simp only [Nat.add_zero]
      exact ⟨code, tRow, rfl, natLt_eq_true.mp hru, natLt_eq_true.mp hrv, htr,
        by simpa [Nat.beq_eq.mp hbeq] using hoid⟩
    | succ d' =>
      simp only [List.length_cons] at hd
      have ih := checkOrbitRepsValid_sound tOrb (k0 + 1) rest h d' (by omega)
      have hadd : k0 + 1 + d' = k0 + (d' + 1) := by omega
      rw [hadd] at ih
      exact ih

theorem repUV_spec (k : Fin 209) :
    repCodeAt k &&& 127 < 121 ∧
    repCodeAt k >>> 7 < 121 ∧
    (repU k).val = repCodeAt k &&& 127 ∧
    (repV k).val = repCodeAt k >>> 7 ∧
    orbRaw (repU k) (repV k) = k.val := by
  rcases checkOrbitRepsValid_sound tOrbCert 0 Cert.orbitRepsPacked orbitsAndGramPSD_unpacked.1
      k.val (by rw [orbitRepsPacked_length]; exact k.isLt) with
    ⟨code, tRow, hcode, hru_lt, hrv_lt, htr, hoid⟩
  simp only [Nat.zero_add] at hoid
  rw [orbitRepsPacked_getElem? k] at hcode
  have hcode_eq := (Option.some.inj hcode).symm
  subst hcode_eq
  have hru_val : (repU k).val = repCodeAt k &&& 127 := by
    dsimp [repU]; exact Nat.mod_eq_of_lt hru_lt
  have hrv_val : (repV k).val = repCodeAt k >>> 7 := by
    dsimp [repV]; exact Nat.mod_eq_of_lt hrv_lt
  rcases tOrbCert_lookup (repU k) (repV k) with ⟨tRow2, htr2, hlk2⟩
  rw [hru_val] at htr2
  rw [hrv_val] at hlk2
  rw [htr2] at htr
  have htr_eq := Option.some.inj htr
  subst htr_eq
  rw [hlk2] at hoid
  exact ⟨hru_lt, hrv_lt, hru_val, hrv_val, Option.some.inj hoid⟩

private theorem checkWitnessRow_sound (tOrb tSD tAut : PTree (PTree ℕ)) (tReps : PTree ℕ)
    (u : ℕ) :
    ∀ (v0 : ℕ) (oids sds : List ℕ),
      Cert.checkWitnessRow tOrb tSD tAut tReps u v0 oids sds = true →
      ∀ d < oids.length,
        ∃ (oid sd : ℕ) (tOrbV : PTree ℕ),
          oids[d]? = some oid ∧
          sds[d]? = some sd ∧
          ptreeLookupFast tOrb (v0 + d) = some tOrbV ∧
          ptreeLookupFast tOrbV u = some oid ∧
          Cert.checkWitnessCell tOrb tSD tAut tReps u (v0 + d) oid sd = true
  | _, [], [], _, _, hd => by simp at hd
  | _, [], _ :: _, h, _, _ => by simp [Cert.checkWitnessRow] at h
  | _, _ :: _, [], h, _, _ => by simp [Cert.checkWitnessRow] at h
  | v0, oid :: oids, sd :: sds, h, d, hd => by
    unfold Cert.checkWitnessRow at h
    cases htv : ptreeLookupFast tOrb v0 <;> rw [htv] at h <;> dsimp only at h <;> try simp at h
    rename_i tOrbV
    cases hvu : ptreeLookupFast tOrbV u <;> rw [hvu] at h <;> dsimp only at h <;> try simp at h
    rename_i oid_vu
    cases hsym : Nat.beq oid oid_vu <;> rw [hsym] at h <;> dsimp only at h <;> try simp at h
    cases hcell : Cert.checkWitnessCell tOrb tSD tAut tReps u v0 oid sd <;>
      rw [hcell] at h <;> dsimp only at h <;> try simp at h
    simp only [forceNatK_eq] at h
    cases d with
    | zero =>
      simp only [Nat.add_zero]
      exact ⟨oid, sd, tOrbV, rfl, rfl, htv, by simpa [← Nat.beq_eq.mp hsym] using hvu, hcell⟩
    | succ d' =>
      simp only [List.length_cons] at hd
      have ih := checkWitnessRow_sound tOrb tSD tAut tReps u (v0 + 1) oids sds h d' (by omega)
      have hadd : v0 + 1 + d' = v0 + (d' + 1) := by omega
      rw [hadd] at ih
      exact ih

private theorem checkWitnessAll_sound (tOrb tSD tAut : PTree (PTree ℕ)) (tReps : PTree ℕ) :
    ∀ (u0 : ℕ) (oRows sdRows : List (List ℕ)),
      Cert.checkWitnessAll tOrb tSD tAut tReps u0 oRows sdRows = true →
      ∀ d < oRows.length,
        ∃ (oRow sdRow : List ℕ),
          oRows[d]? = some oRow ∧
          sdRows[d]? = some sdRow ∧
          Cert.checkWitnessRow tOrb tSD tAut tReps (u0 + d) 0 oRow sdRow = true
  | _, [], [], _, _, hd => by simp at hd
  | _, [], _ :: _, h, _, _ => by simp [Cert.checkWitnessAll] at h
  | _, _ :: _, [], h, _, _ => by simp [Cert.checkWitnessAll] at h
  | u0, oRow :: oRows, sdRow :: sdRows, h, d, hd => by
    unfold Cert.checkWitnessAll at h
    cases hrow : Cert.checkWitnessRow tOrb tSD tAut tReps u0 0 oRow sdRow <;>
      rw [hrow] at h <;> dsimp only at h <;> try simp at h
    simp only [forceNatK_eq] at h
    cases d with
    | zero =>
      simp only [Nat.add_zero]
      exact ⟨oRow, sdRow, rfl, rfl, hrow⟩
    | succ d' =>
      simp only [List.length_cons] at hd
      have ih := checkWitnessAll_sound tOrb tSD tAut tReps (u0 + 1) oRows sdRows h d' (by omega)
      have hadd : u0 + 1 + d' = u0 + (d' + 1) := by omega
      rw [hadd] at ih
      exact ih

theorem witnessCell_spec (u v : Fin 121) :
    orbRaw u v < 209 ∧
    (orbId u v).val = orbRaw u v ∧
    orbId u v = orbId v u ∧
    (sdRaw u v >>> 3 = 0 →
      u = repU (orbId u v) ∧ v = repV (orbId u v)) ∧
    (0 < sdRaw u v >>> 3 →
      (∃ a : Fin 4, sdRaw (autPerm a u) (autPerm a v) >>> 3 + 1 = sdRaw u v >>> 3) ∨
      sdRaw v u >>> 3 + 1 = sdRaw u v >>> 3) := by
  have hall := orbitsAndGramPSD_unpacked.2.1
  have hlenO : (Cert.orbitRowsPacked.map (unpackRow 121)).length = 121 := by
    rw [List.length_map, orbitRowsPacked_length]
  rcases checkWitnessAll_sound _ _ _ _ 0 _ _ hall u.val (by rw [hlenO]; exact u.isLt) with
    ⟨oRow, sdRow, hoRow, hsdRow, hrow⟩
  clear hall hlenO
  simp only [Nat.zero_add] at hrow
  rw [map_getElem?_of_getElem? (unpackRow 121) (orbitRowsPacked_getElem? u)] at hoRow
  rw [map_getElem?_of_getElem? (unpackRow 121) (stepDistRowsPacked_getElem? u)] at hsdRow
  have ho_eq := (Option.some.inj hoRow).symm
  have hsd_eq := (Option.some.inj hsdRow).symm
  subst ho_eq; subst hsd_eq
  rcases checkWitnessRow_sound _ _ _ _ u.val 0 _ _ hrow v.val
      (by rw [unpackRow_length]; exact v.isLt) with
    ⟨oid, sd, tOrbV, hoid, hsd, htv, hvu, hcell⟩
  clear hrow
  simp only [Nat.zero_add] at htv hcell
  rw [unpackRow_getElem? 121 (orbRowCode u) v.val v.isLt] at hoid
  rw [unpackRow_getElem? 121 (sdRowCode u) v.val v.isLt] at hsd
  have hoid_eq : oid = orbRaw u v := (Option.some.inj hoid).symm
  have hsd_eq' : sd = sdRaw u v := (Option.some.inj hsd).symm
  subst hoid_eq; subst hsd_eq'
  rcases tOrbCert_lookup v u with ⟨tOrbV2, htv2, hvu2⟩
  rw [htv2] at htv
  have htv_eq := Option.some.inj htv; subst htv_eq
  rw [hvu2] at hvu
  have hsym_raw : orbRaw v u = orbRaw u v := Option.some.inj hvu
  unfold Cert.checkWitnessCell at hcell
  dsimp only [nat_shiftRight_eq, nat_land_eq] at hcell
  rcases bool_casesOn_false_eq_true hcell with ⟨hlt209, hcell⟩
  have horb_lt : orbRaw u v < 209 := natLt_eq_true.mp hlt209
  have horb_val : (orbId u v).val = orbRaw u v := Nat.mod_eq_of_lt horb_lt
  have horb_sym : orbId u v = orbId v u := by
    apply Fin.ext; dsimp [orbId]; rw [hsym_raw]
  refine ⟨horb_lt, horb_val, horb_sym, ?_, ?_⟩
  · intro hd0
    have hbeq0 : Nat.beq (sdRaw u v >>> 3) 0 = true := Nat.beq_eq.mpr hd0
    rw [hbeq0] at hcell; dsimp only at hcell
    rcases bool_casesOn_false_eq_true hcell with ⟨_, hcell⟩
    have hrep_lk := tRepsCert_lookup (orbId u v)
    rw [horb_val] at hrep_lk
    rw [hrep_lk] at hcell; dsimp only at hcell
    rcases bool_casesOn_false_eq_true hcell with ⟨hu_eq, hcell⟩
    have hv_val := Nat.beq_eq.mp hcell
    have hu_val := Nat.beq_eq.mp hu_eq
    have hrep := repUV_spec (orbId u v)
    exact ⟨Fin.ext (by rw [hrep.2.2.1]; exact hu_val),
           Fin.ext (by rw [hrep.2.2.2.1]; exact hv_val)⟩
  · intro hd_pos
    have hbeq0 : Nat.beq (sdRaw u v >>> 3) 0 = false :=
      Bool.eq_false_iff.mpr fun hh => by have := Nat.beq_eq.mp hh; omega
    rw [hbeq0] at hcell; dsimp only at hcell
    rcases bool_casesOn_false_eq_true hcell with ⟨_, hcell⟩
    unfold Cert.movePair at hcell
    by_cases hst4 : sdRaw u v &&& 7 = 4
    · rw [Nat.beq_eq.mpr hst4] at hcell; dsimp only at hcell
      rcases tOrbCert_lookup v u with ⟨tO2, htO2, hvO2⟩
      rcases tSDCert_lookup v u with ⟨tS2, htS2, hvS2⟩
      rw [htO2, htS2] at hcell; dsimp only at hcell
      rw [hvO2, hvS2] at hcell; dsimp only at hcell
      rcases bool_casesOn_false_eq_true hcell with ⟨_, hcell⟩
      exact Or.inr (Nat.beq_eq.mp hcell)
    · have hb4 : Nat.beq (sdRaw u v &&& 7) 4 = false :=
        Bool.eq_false_iff.mpr fun hh => hst4 (Nat.beq_eq.mp hh)
      rw [hb4] at hcell; dsimp only at hcell
      cases hst_lt : natLt (sdRaw u v &&& 7) 4
      · rw [hst_lt] at hcell; dsimp only at hcell; exact absurd hcell Bool.false_ne_true
      · rw [hst_lt] at hcell; dsimp only at hcell
        let a : Fin 4 := ⟨sdRaw u v &&& 7, natLt_eq_true.mp hst_lt⟩
        rcases tAutCert_lookup a u with ⟨tAu, htAu, hpu⟩
        rcases tAutCert_lookup a v with ⟨tAv, htAv, hpv⟩
        dsimp only [a] at htAu htAv
        rw [htAu] at hcell; dsimp only at hcell
        rw [htAu] at htAv
        have htA_eq := Option.some.inj htAv; subst htA_eq
        rw [hpu, hpv] at hcell; dsimp only at hcell
        rcases tOrbCert_lookup (autPerm a u) (autPerm a v) with ⟨tO2, htO2, hvO2⟩
        rcases tSDCert_lookup (autPerm a u) (autPerm a v) with ⟨tS2, htS2, hvS2⟩
        rw [htO2, htS2] at hcell; dsimp only at hcell
        rw [hvO2, hvS2] at hcell; dsimp only at hcell
        rcases bool_casesOn_false_eq_true hcell with ⟨_, hcell⟩
        exact Or.inl ⟨a, Nat.beq_eq.mp hcell⟩

theorem orbId_symm (u v : Fin 121) : orbId u v = orbId v u :=
  (witnessCell_spec u v).2.2.1

/-- Universal Schreier witness induction across all `14,641` pairs `(u, v) ∈ (Fin 121)²`. -/
theorem orb_induction (P : Fin 121 → Fin 121 → Prop)
    (hBase : ∀ k : Fin 209, P (repU k) (repV k))
    (hAut : ∀ (a : Fin 4) (u v : Fin 121), P (autPerm a u) (autPerm a v) → P u v)
    (hSwap : ∀ u v : Fin 121, P v u → P u v) :
    ∀ u v : Fin 121, P u v := by
  suffices hstep : ∀ (d : ℕ) (u v : Fin 121), sdRaw u v >>> 3 = d → P u v by
    intro u v
    exact hstep (sdRaw u v >>> 3) u v rfl
  intro d
  induction d with
  | zero =>
    intro u v hd
    let k := orbId u v
    have hbase := hBase k
    rcases (witnessCell_spec u v).2.2.2.1 hd with ⟨hu, hv⟩
    change u = repU k at hu
    change v = repV k at hv
    rw [← hu, ← hv] at hbase
    exact hbase
  | succ d ih =>
    intro u v hd
    rcases (witnessCell_spec u v).2.2.2.2 (by omega) with ⟨a, ha⟩ | hsw
    · exact hAut a u v (ih (autPerm a u) (autPerm a v) (by omega))
    · exact hSwap u v (ih v u (by omega))

/-! ### Extraction of `Cert.verifyAutPreservesOrbits_true` -/

private theorem checkPermPreservesOrbRow_sound (tOrb : PTree (PTree ℕ)) (tPerm : PTree ℕ) (pu : ℕ) :
    ∀ (v0 : ℕ) (oids : List ℕ),
      Cert.checkPermPreservesOrbRow tOrb tPerm pu v0 oids = true →
      ∀ d < oids.length,
        ∃ (oid pv oidP : ℕ) (tOrbPu : PTree ℕ),
          oids[d]? = some oid ∧
          ptreeLookupFast tPerm (v0 + d) = some pv ∧
          ptreeLookupFast tOrb pu = some tOrbPu ∧
          ptreeLookupFast tOrbPu pv = some oidP ∧
          oidP = oid
  | _, [], _, _, hd => by simp at hd
  | v0, oid :: oids, h, d, hd => by
    unfold Cert.checkPermPreservesOrbRow at h
    cases hpv : ptreeLookupFast tPerm v0 <;> rw [hpv] at h <;> dsimp only at h <;> try simp at h
    cases htr : ptreeLookupFast tOrb pu <;> rw [htr] at h <;> dsimp only at h <;> try simp at h
    rename_i pv tOrbPu
    cases hlk : ptreeLookupFast tOrbPu pv <;> rw [hlk] at h <;> dsimp only at h <;> try simp at h
    rename_i oidP
    cases hbeq : Nat.beq oidP oid <;> rw [hbeq] at h <;> dsimp only at h <;> try simp at h
    simp only [forceNatK_eq] at h
    cases d with
    | zero =>
      simp only [Nat.add_zero]
      exact ⟨oid, pv, oidP, tOrbPu, rfl, hpv, rfl, hlk, Nat.beq_eq.mp hbeq⟩
    | succ d' =>
      simp only [List.length_cons] at hd
      have ih := checkPermPreservesOrbRow_sound tOrb tPerm pu (v0 + 1) oids h d' (by omega)
      have hadd : v0 + 1 + d' = v0 + (d' + 1) := by omega
      rw [hadd, htr] at ih
      exact ih

private theorem checkPermPreservesOrbAll_sound (tOrb : PTree (PTree ℕ)) (tPerm : PTree ℕ) :
    ∀ (u0 : ℕ) (oRows : List (List ℕ)),
      Cert.checkPermPreservesOrbAll tOrb tPerm u0 oRows = true →
      ∀ d < oRows.length,
        ∃ (oRow : List ℕ) (pu : ℕ),
          oRows[d]? = some oRow ∧
          ptreeLookupFast tPerm (u0 + d) = some pu ∧
          Cert.checkPermPreservesOrbRow tOrb tPerm pu 0 oRow = true
  | _, [], _, _, hd => by simp at hd
  | u0, oRow :: oRows, h, d, hd => by
    unfold Cert.checkPermPreservesOrbAll at h
    cases hpu : ptreeLookupFast tPerm u0 <;> rw [hpu] at h <;> dsimp only at h <;> try simp at h
    rename_i pu
    cases hrow : Cert.checkPermPreservesOrbRow tOrb tPerm pu 0 oRow <;>
      rw [hrow] at h <;> dsimp only at h <;> try simp at h
    simp only [forceNatK_eq] at h
    cases d with
    | zero =>
      simp only [Nat.add_zero]
      exact ⟨oRow, pu, rfl, hpu, hrow⟩
    | succ d' =>
      simp only [List.length_cons] at hd
      have ih := checkPermPreservesOrbAll_sound tOrb tPerm (u0 + 1) oRows h d' (by omega)
      have hadd : u0 + 1 + d' = u0 + (d' + 1) := by omega
      rw [hadd] at ih
      exact ih

private theorem checkAllPermsPreserveOrb_sound (tOrb : PTree (PTree ℕ)) (orbRows : List (List ℕ)) :
    ∀ (perms : List (List ℕ)),
      Cert.checkAllPermsPreserveOrb tOrb orbRows perms = true →
      ∀ a < perms.length,
        ∃ perm : List ℕ,
          perms[a]? = some perm ∧
          Cert.checkPermPreservesOrbAll tOrb (PTree.ofList 8 perm) 0 orbRows = true
  | [], _, _, ha => by simp at ha
  | perm :: perms, h, a, ha => by
    unfold Cert.checkAllPermsPreserveOrb at h
    rw [strictPTreeNat_eq] at h
    dsimp only at h
    cases h1 : Cert.checkPermPreservesOrbAll tOrb (PTree.ofList 8 perm) 0 orbRows <;>
      rw [h1] at h <;> dsimp only at h <;> try simp at h
    cases a with
    | zero => exact ⟨perm, rfl, h1⟩
    | succ a' =>
      simp only [List.length_cons] at ha
      exact checkAllPermsPreserveOrb_sound tOrb orbRows perms h a' (by omega)

theorem orbId_autPerm (a : Fin 4) (u v : Fin 121) :
    orbId (autPerm a u) (autPerm a v) = orbId u v := by
  have h := autPreservesOrbits_unpacked
  have hlenA : (Cert.autPermsPacked.map (unpackRow 121)).length = 4 := by
    rw [List.length_map, autPermsPacked_length]
  have hlenO : (Cert.orbitRowsPacked.map (unpackRow 121)).length = 121 := by
    rw [List.length_map, orbitRowsPacked_length]
  rcases checkAllPermsPreserveOrb_sound _ _ _ h a.val (by rw [hlenA]; exact a.isLt) with
    ⟨perm, hperm, hall⟩
  rw [map_getElem?_of_getElem? (unpackRow 121)
    (List.getElem?_eq_getElem (by rw [autPermsPacked_length]; exact a.isLt))] at hperm
  have hp_eq := (Option.some.inj hperm).symm; subst hp_eq
  rcases checkPermPreservesOrbAll_sound _ _ 0 _ hall u.val (by rw [hlenO]; exact u.isLt) with
    ⟨oRow, pu, hoRow, hpu, hrow⟩
  simp only [Nat.zero_add] at hpu
  rw [map_getElem?_of_getElem? (unpackRow 121) (orbitRowsPacked_getElem? u)] at hoRow
  have ho_eq := (Option.some.inj hoRow).symm; subst ho_eq
  rw [ptreeLookupFast_ofList 8 _ u.val (by rw [unpackRow_length]; decide)
    (by rw [unpackRow_length]; exact u.isLt),
    unpackRow_getElem? 121 _ u.val u.isLt] at hpu
  have hpu_eq : pu = (autPerm a u).val := by
    rw [(autPerm_raw_spec a u).2.1]
    exact (Option.some.inj hpu).symm
  subst hpu_eq
  rcases checkPermPreservesOrbRow_sound _ _ _ 0 _ hrow v.val
      (by rw [unpackRow_length]; exact v.isLt) with
    ⟨oid, pv, oidP, tOrbPu, hoid, hpv, htr, hlk, heq⟩
  simp only [Nat.zero_add] at hpv
  rw [unpackRow_getElem? 121 (orbRowCode u) v.val v.isLt] at hoid
  have hoid_eq : oid = orbRaw u v := (Option.some.inj hoid).symm
  subst hoid_eq
  rw [ptreeLookupFast_ofList 8 _ v.val (by rw [unpackRow_length]; decide)
    (by rw [unpackRow_length]; exact v.isLt),
    unpackRow_getElem? 121 _ v.val v.isLt] at hpv
  have hpv_eq : pv = (autPerm a v).val := by
    rw [(autPerm_raw_spec a v).2.1]
    exact (Option.some.inj hpv).symm
  subst hpv_eq
  rcases tOrbCert_lookup (autPerm a u) (autPerm a v) with ⟨tOrbPu2, htr2, hlk2⟩
  rw [htr2] at htr
  have htr_eq := Option.some.inj htr; subst htr_eq
  rw [hlk2] at hlk
  have hraw_eq : orbRaw (autPerm a u) (autPerm a v) = orbRaw u v := by
    rw [Option.some.inj hlk, heq]
  apply Fin.ext
  dsimp [orbId]
  rw [hraw_eq]

/-! ### Row Sums, Off-Diagonal Inequality `wMatZ u v ≤ 0`, and Graph-Laplacian PSD -/

theorem gMatZ_symm (u v : Fin 121) : gMatZ u v = gMatZ v u := by
  simp only [gMatZ, orbId_symm u v]

theorem rMatZ_symm (u v : Fin 121) : rMatZ u v = rMatZ v u := by
  simp only [rMatZ, orbId_symm u v]

theorem gMatZ_autPerm (a : Fin 4) (u v : Fin 121) :
    gMatZ (autPerm a u) (autPerm a v) = gMatZ u v := by
  simp only [gMatZ, orbId_autPerm]

theorem rMatZ_autPerm (a : Fin 4) (u v : Fin 121) :
    rMatZ (autPerm a u) (autPerm a v) = rMatZ u v := by
  simp only [rMatZ, orbId_autPerm]

theorem wMatZ_symm (u v : Fin 121) : wMatZ u v = wMatZ v u := by
  simp only [wMatZ, gMatZ_symm u v]
  congr 2
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem wMatZ_autPerm (a : Fin 4) (u v : Fin 121) :
    wMatZ (autPerm a u) (autPerm a v) = wMatZ u v := by
  simp only [wMatZ, gMatZ_autPerm]
  congr 2
  rw [← Equiv.sum_comp (autPermEquiv a)]
  apply Finset.sum_congr rfl
  intro w _
  dsimp [autPermEquiv]
  rw [rMatZ_autPerm, rMatZ_autPerm]

private theorem list_sum_range_eq_fin_sum : ∀ (n : ℕ) (g : ℕ → ℕ),
    ((List.range n).map g).sum = ∑ j : Fin n, g j.val
  | 0, _ => by simp
  | n + 1, g => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, list_sum_range_eq_fin_sum n g, Fin.sum_univ_castSucc]
    rfl

private theorem list_zipWith_range_sum : ∀ (n : ℕ) (f : ℕ → ℕ) (g₁ g₂ : ℕ → ℕ),
    (List.zipWith (fun a b => f a * f b) ((List.range n).map g₁) ((List.range n).map g₂)).sum =
      ∑ j : Fin n, f (g₁ j.val) * f (g₂ j.val)
  | 0, _, _, _ => by simp
  | n + 1, f, g₁, g₂ => by
    rw [List.range_succ, List.map_append, List.map_append,
        List.zipWith_append (by simp), List.sum_append,
        list_zipWith_range_sum n f g₁ g₂, Fin.sum_univ_castSucc]
    simp

private theorem sumOrbitRow_sound (tW : PTree ℕ) (f : ℕ → ℕ)
    (hf : ∀ oid : Fin 209, ptreeLookupFast tW oid.val = some (f oid.val)) :
    ∀ (oids : List ℕ) (acc s : ℕ),
      (∀ oid ∈ oids, oid < 209) →
      Cert.sumOrbitRow tW oids acc = some s →
      s = acc + (oids.map f).sum
  | [], acc, s, _, h => by
    simp only [Cert.sumOrbitRow, Option.some.injEq] at h
    simp [← h]
  | oid :: oids, acc, s, hmem, h => by
    unfold Cert.sumOrbitRow at h
    have hlt : oid < 209 := hmem oid List.mem_cons_self
    rw [hf ⟨oid, hlt⟩] at h; dsimp only at h
    rw [forceNatK_eq, nat_add_eq] at h
    have ih := sumOrbitRow_sound tW f hf oids (acc + f oid) s
      (fun x hx => hmem x (List.mem_cons_of_mem oid hx)) h
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem checkRowSumsFromOrbits_sound (tW : PTree ℕ) (target : ℕ) :
    ∀ (rows : List (List ℕ)),
      Cert.checkRowSumsFromOrbits tW target rows = true →
      ∀ u < rows.length,
        ∃ oRow : List ℕ,
          rows[u]? = some oRow ∧
          Cert.sumOrbitRow tW oRow 0 = some target
  | [], _, _, hu => by simp at hu
  | oRow :: rows, h, u, hu => by
    unfold Cert.checkRowSumsFromOrbits at h
    cases hs : Cert.sumOrbitRow tW oRow 0 <;> rw [hs] at h <;> dsimp only at h <;> try simp at h
    rename_i s
    cases hbeq : Nat.beq s target <;> rw [hbeq] at h <;> dsimp only at h <;> try simp at h
    cases u with
    | zero => exact ⟨oRow, rfl, by simpa [Nat.beq_eq.mp hbeq] using hs⟩
    | succ u' =>
      simp only [List.length_cons] at hu
      exact checkRowSumsFromOrbits_sound tW target rows h u' (by omega)

private theorem unpackRow_orb_eq_range (u : Fin 121) :
    unpackRow 121 (orbRowCode u) =
      (List.range 121).map (fun j =>
        if hj : j < 121 then (orbId u ⟨j, hj⟩).val else 0) := by
  apply List.ext_getElem
  · rw [unpackRow_length, List.length_map, List.length_range]
  · intro j hj1 hj2
    rw [unpackRow_length] at hj1
    have hget := unpackRow_getElem? 121 (orbRowCode u) j hj1
    rw [List.getElem?_eq_getElem (by rw [unpackRow_length]; exact hj1)] at hget
    rw [Option.some.inj hget]
    simp only [List.getElem_map, List.getElem_range, dite_eq_left_of_eq_true (eq_true hj1)]
    exact ((witnessCell_spec u ⟨j, hj1⟩).2.1).symm

theorem gNat_row_sum (u : Fin 121) :
    (∑ v : Fin 121, gNatAt (orbId u v)) = 7260000 := by
  have hall := orbitsAndGramPSD_unpacked.2.2.1
  have hlenO : (Cert.orbitRowsPacked.map (unpackRow 121)).length = 121 := by
    rw [List.length_map, orbitRowsPacked_length]
  rcases checkRowSumsFromOrbits_sound _ _ _ hall u.val (by rw [hlenO]; exact u.isLt) with
    ⟨oRow, hoRow, hsum⟩
  rw [map_getElem?_of_getElem? (unpackRow 121) (orbitRowsPacked_getElem? u)] at hoRow
  have ho_eq := (Option.some.inj hoRow).symm; subst ho_eq
  let f : ℕ → ℕ := fun oid => if h : oid < 209 then gNatAt ⟨oid, h⟩ else 0
  have hf : ∀ oid : Fin 209, ptreeLookupFast tGCert oid.val = some (f oid.val) := by
    intro oid; rw [tGCert_lookup oid]; simp only [f, dite_eq_left_of_eq_true (eq_true oid.isLt)]
  have hmem : ∀ oid ∈ unpackRow 121 (orbRowCode u), oid < 209 := by
    rw [unpackRow_orb_eq_range u]
    intro oid hmem
    rcases List.mem_map.mp hmem with ⟨j, hj, rfl⟩
    have hj_lt : j < 121 := List.mem_range.mp hj
    simp only [dite_eq_left_of_eq_true (eq_true hj_lt)]
    exact (orbId u ⟨j, hj_lt⟩).isLt
  have hval := sumOrbitRow_sound _ f hf _ 0 7260000 hmem hsum
  rw [Nat.zero_add, unpackRow_orb_eq_range u, List.map_map] at hval
  have hsum_eq := list_sum_range_eq_fin_sum 121 (f ∘ fun j =>
    if hj : j < 121 then (orbId u ⟨j, hj⟩).val else 0)
  rw [hsum_eq] at hval
  rw [hval]
  apply Finset.sum_congr rfl
  intro v _
  dsimp only [Function.comp_apply, f]
  simp only [dite_eq_left_of_eq_true (eq_true v.isLt), dite_eq_left_of_eq_true (eq_true (orbId u v).isLt)]

theorem rNat_row_sum (u : Fin 121) :
    (∑ v : Fin 121, rNatAt (orbId u v)) = 54450000 := by
  have hall := orbitsAndGramPSD_unpacked.2.2.2.1
  have hlenO : (Cert.orbitRowsPacked.map (unpackRow 121)).length = 121 := by
    rw [List.length_map, orbitRowsPacked_length]
  rcases checkRowSumsFromOrbits_sound _ _ _ hall u.val (by rw [hlenO]; exact u.isLt) with
    ⟨oRow, hoRow, hsum⟩
  rw [map_getElem?_of_getElem? (unpackRow 121) (orbitRowsPacked_getElem? u)] at hoRow
  have ho_eq := (Option.some.inj hoRow).symm; subst ho_eq
  let f : ℕ → ℕ := fun oid => if h : oid < 209 then rNatAt ⟨oid, h⟩ else 0
  have hf : ∀ oid : Fin 209, ptreeLookupFast tRCert oid.val = some (f oid.val) := by
    intro oid; rw [tRCert_lookup oid]; simp only [f, dite_eq_left_of_eq_true (eq_true oid.isLt)]
  have hmem : ∀ oid ∈ unpackRow 121 (orbRowCode u), oid < 209 := by
    rw [unpackRow_orb_eq_range u]
    intro oid hmem
    rcases List.mem_map.mp hmem with ⟨j, hj, rfl⟩
    have hj_lt : j < 121 := List.mem_range.mp hj
    simp only [dite_eq_left_of_eq_true (eq_true hj_lt)]
    exact (orbId u ⟨j, hj_lt⟩).isLt
  have hval := sumOrbitRow_sound _ f hf _ 0 54450000 hmem hsum
  rw [Nat.zero_add, unpackRow_orb_eq_range u, List.map_map] at hval
  have hsum_eq := list_sum_range_eq_fin_sum 121 (f ∘ fun j =>
    if hj : j < 121 then (orbId u ⟨j, hj⟩).val else 0)
  rw [hsum_eq] at hval
  rw [hval]
  apply Finset.sum_congr rfl
  intro v _
  dsimp only [Function.comp_apply, f]
  simp only [dite_eq_left_of_eq_true (eq_true v.isLt), dite_eq_left_of_eq_true (eq_true (orbId u v).isLt)]

theorem gMatZ_row_sum (u : Fin 121) : ∑ v : Fin 121, gMatZ u v = 0 := by
  dsimp only [gMatZ, gOrbitZ]
  rw [Finset.sum_sub_distrib]
  have hcast : (∑ v : Fin 121, (gNatAt (orbId u v) : ℤ)) = 7260000 := by
    exact_mod_cast gNat_row_sum u
  rw [hcast]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem rMatZ_row_sum (u : Fin 121) : ∑ v : Fin 121, rMatZ u v = 0 := by
  dsimp only [rMatZ, rOrbitZ]
  rw [Finset.sum_sub_distrib]
  have hcast : (∑ v : Fin 121, (rNatAt (orbId u v) : ℤ)) = 54450000 := by
    exact_mod_cast rNat_row_sum u
  rw [hcast]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem wMatZ_row_sum (u : Fin 121) : ∑ v : Fin 121, wMatZ u v = 0 := by
  dsimp only [wMatZ]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, gMatZ_row_sum u, mul_zero, zero_sub,
      ← Finset.mul_sum, Finset.sum_comm]
  have h0 : (∑ w : Fin 121, ∑ v : Fin 121, rMatZ u w * rMatZ v w) = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    rw [← Finset.mul_sum]
    have hcol : (∑ v : Fin 121, rMatZ v w) = 0 := by
      have : (∑ v : Fin 121, rMatZ v w) = ∑ v : Fin 121, rMatZ w v :=
        Finset.sum_congr rfl fun v _ => rMatZ_symm v w
      rw [this, rMatZ_row_sum w]
    rw [hcol, mul_zero]
  rw [h0, mul_zero, neg_zero]

private theorem dotOrbitRows_sound (tR : PTree ℕ) (f : ℕ → ℕ)
    (hf : ∀ oid : Fin 209, ptreeLookupFast tR oid.val = some (f oid.val)) :
    ∀ (us vs : List ℕ) (acc s : ℕ),
      (∀ oid ∈ us, oid < 209) →
      (∀ oid ∈ vs, oid < 209) →
      Cert.dotOrbitRows tR us vs acc = some s →
      s = acc + (List.zipWith (fun a b => f a * f b) us vs).sum
  | [], [], acc, s, _, _, h => by
    simp only [Cert.dotOrbitRows, Option.some.injEq] at h
    simp [← h]
  | [], _ :: _, _, _, _, _, h => by simp [Cert.dotOrbitRows] at h
  | _ :: _, [], _, _, _, _, h => by simp [Cert.dotOrbitRows] at h
  | ou :: us, ov :: vs, acc, s, hmu, hmv, h => by
    unfold Cert.dotOrbitRows at h
    rw [hf ⟨ou, hmu ou List.mem_cons_self⟩, hf ⟨ov, hmv ov List.mem_cons_self⟩] at h
    dsimp only at h
    rw [forceNatK_eq, forceNatK_eq, nat_mul_eq, nat_add_eq] at h
    have ih := dotOrbitRows_sound tR f hf us vs (acc + f ou * f ov) s
      (fun x hx => hmu x (List.mem_cons_of_mem ou hx))
      (fun x hx => hmv x (List.mem_cons_of_mem ov hx)) h
    simp only [List.zipWith_cons_cons, List.sum_cons]
    omega

private theorem forceNatK_ble_true {a b : ℕ} {rest : Bool}
    (h : forceNatK false a (fun lhs =>
           forceNatK false b (fun rhs =>
             Bool.casesOn (Nat.ble lhs rhs) false rest)) = true) :
    a ≤ b ∧ rest = true := by
  rw [forceNatK_eq, forceNatK_eq] at h
  rcases bool_casesOn_false_eq_true h with ⟨hble, hrest⟩
  exact ⟨Nat.ble_eq.mp hble, hrest⟩

private theorem checkPSDOnOrbitReps_sound (tOrbRows : PTree (List ℕ)) (tG tR : PTree ℕ) :
    ∀ (k0 : ℕ) (reps : List ℕ),
      Cert.checkPSDOnOrbitReps tOrbRows tG tR k0 reps = true →
      ∀ d < reps.length,
        ∃ repCode : ℕ,
          reps[d]? = some repCode ∧
          (repCode &&& 127 ≠ repCode >>> 7 →
            ∃ (oRowU oRowV : List ℕ) (g_uv dotUV : ℕ),
              ptreeLookupFast tOrbRows (repCode &&& 127) = some oRowU ∧
              ptreeLookupFast tOrbRows (repCode >>> 7) = some oRowV ∧
              ptreeLookupFast tG (k0 + d) = some g_uv ∧
              Cert.dotOrbitRows tR oRowU oRowV 0 = some dotUV ∧
              2964802500000000 + 507510784 * g_uv ≤ 30450647040000 + 121 * dotUV)
  | _, [], _, _, hd => by simp at hd
  | k0, repCode :: rest, h, d, hd => by
    rw [Cert.checkPSDOnOrbitReps.eq_2] at h
    rw [nat_land_eq, nat_shiftRight_eq] at h
    by_cases heq : repCode &&& 127 = repCode >>> 7
    · rw [Nat.beq_eq.mpr heq] at h
      replace h : forceNatK false (Nat.add k0 (nat_lit 1))
          (fun k1 => Cert.checkPSDOnOrbitReps tOrbRows tG tR k1 rest) = true := h
      rw [forceNatK_eq, nat_add_eq] at h
      cases d with
      | zero => exact ⟨repCode, rfl, fun hne => absurd heq hne⟩
      | succ d' =>
        simp only [List.length_cons] at hd
        have ih := checkPSDOnOrbitReps_sound tOrbRows tG tR (k0 + 1) rest h d' (by omega)
        have hadd : k0 + 1 + d' = k0 + (d' + 1) := by omega
        rw [hadd] at ih; exact ih
    · have hbeq : Nat.beq (repCode &&& 127) (repCode >>> 7) = false :=
        Bool.eq_false_iff.mpr fun hh => heq (Nat.beq_eq.mp hh)
      rw [hbeq] at h
      rcases hru : ptreeLookupFast tOrbRows (repCode &&& 127) with _ | oRowU
      · rw [hru] at h; exact absurd h Bool.false_ne_true
      · rcases hrv : ptreeLookupFast tOrbRows (repCode >>> 7) with _ | oRowV
        · rw [hru, hrv] at h; exact absurd h Bool.false_ne_true
        · rcases hg : ptreeLookupFast tG k0 with _ | g_uv
          · rw [hru, hrv, hg] at h; exact absurd h Bool.false_ne_true
          · rw [hru, hrv, hg] at h
            replace h : (match Cert.dotOrbitRows tR oRowU oRowV 0 with
              | none => false
              | some dotUV =>
                forceNatK false (Nat.add (Nat.mul (nat_lit 507510784) g_uv) (nat_lit 2964802500000000)) fun lhs =>
                forceNatK false (Nat.add (nat_lit 30450647040000) (Nat.mul (nat_lit 121) dotUV)) fun rhs =>
                  Bool.casesOn (Nat.ble lhs rhs) false
                    (forceNatK false (Nat.add k0 (nat_lit 1)) fun k1 =>
                      Cert.checkPSDOnOrbitReps tOrbRows tG tR k1 rest)) = true := h
            rcases hdot : Cert.dotOrbitRows tR oRowU oRowV 0 with _ | dotUV
            · rw [hdot] at h; exact absurd h Bool.false_ne_true
            · rw [hdot] at h
              replace h :
                (forceNatK false (Nat.add (Nat.mul (nat_lit 507510784) g_uv) (nat_lit 2964802500000000)) fun lhs =>
                 forceNatK false (Nat.add (nat_lit 30450647040000) (Nat.mul (nat_lit 121) dotUV)) fun rhs =>
                   Bool.casesOn (Nat.ble lhs rhs) false
                     (forceNatK false (Nat.add k0 (nat_lit 1)) fun k1 =>
                       Cert.checkPSDOnOrbitReps tOrbRows tG tR k1 rest)) = true := h
              rcases forceNatK_ble_true h with ⟨hle0, hrest⟩
              rw [forceNatK_eq, nat_add_eq] at hrest
              cases d with
              | zero =>
                simp only [Nat.add_zero]
                have hle : 2964802500000000 + 507510784 * g_uv ≤ 30450647040000 + 121 * dotUV := by
                  rw [nat_add_eq, nat_mul_eq, nat_add_eq, nat_mul_eq] at hle0
                  rw [Nat.add_comm]
                  exact hle0
                exact ⟨repCode, rfl, fun _ => ⟨oRowU, oRowV, g_uv, dotUV, hru, hrv, hg, hdot, hle⟩⟩
              | succ d' =>
                simp only [List.length_cons] at hd
                have ih := checkPSDOnOrbitReps_sound tOrbRows tG tR (k0 + 1) rest hrest d' (by omega)
                have hadd : k0 + 1 + d' = k0 + (d' + 1) := by omega
                rw [hadd] at ih; exact ih

theorem wMatZ_rep_nonpos (k : Fin 209) (hne : repU k ≠ repV k) :
    wMatZ (repU k) (repV k) ≤ 0 := by
  have hrep := repUV_spec k
  have hcode_ne : repCodeAt k &&& 127 ≠ repCodeAt k >>> 7 := by
    intro hh; apply hne; apply Fin.ext; rw [hrep.2.2.1, hrep.2.2.2.1, hh]
  rcases checkPSDOnOrbitReps_sound _ _ _ 0 Cert.orbitRepsPacked
      orbitsAndGramPSD_unpacked.2.2.2.2 k.val (by rw [orbitRepsPacked_length]; exact k.isLt) with
    ⟨repCode, hrc, himp⟩
  simp only [Nat.zero_add] at himp
  rw [orbitRepsPacked_getElem? k] at hrc
  have hrc_eq := (Option.some.inj hrc).symm; subst hrc_eq
  rcases himp hcode_ne with ⟨oRowU, oRowV, g_uv, dotUV, hru, hrv, hg, hdot, hineq⟩
  rw [← hrep.2.2.1, tOrbRowsCert_lookup (repU k)] at hru
  rw [← hrep.2.2.2.1, tOrbRowsCert_lookup (repV k)] at hrv
  have hou_eq := (Option.some.inj hru).symm; subst hou_eq
  have hov_eq := (Option.some.inj hrv).symm; subst hov_eq
  rw [tGCert_lookup k] at hg
  have hguv_eq : g_uv = gNatAt k := (Option.some.inj hg).symm
  let f : ℕ → ℕ := fun oid => if h : oid < 209 then rNatAt ⟨oid, h⟩ else 0
  have hf : ∀ oid : Fin 209, ptreeLookupFast tRCert oid.val = some (f oid.val) := by
    intro oid; rw [tRCert_lookup oid]; simp only [f, dite_eq_left_of_eq_true (eq_true oid.isLt)]
  have hmemU : ∀ oid ∈ unpackRow 121 (orbRowCode (repU k)), oid < 209 := by
    rw [unpackRow_orb_eq_range (repU k)]
    intro oid hm; rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩
    have hj_lt := List.mem_range.mp hj
    simp only [dite_eq_left_of_eq_true (eq_true hj_lt)]; exact (orbId _ ⟨j, hj_lt⟩).isLt
  have hmemV : ∀ oid ∈ unpackRow 121 (orbRowCode (repV k)), oid < 209 := by
    rw [unpackRow_orb_eq_range (repV k)]
    intro oid hm; rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩
    have hj_lt := List.mem_range.mp hj
    simp only [dite_eq_left_of_eq_true (eq_true hj_lt)]; exact (orbId _ ⟨j, hj_lt⟩).isLt
  have hdot_eq := dotOrbitRows_sound _ f hf _ _ 0 dotUV hmemU hmemV hdot
  rw [Nat.zero_add, unpackRow_orb_eq_range (repU k), unpackRow_orb_eq_range (repV k),
      list_zipWith_range_sum] at hdot_eq
  have hdot_fin : dotUV = ∑ w : Fin 121,
      rNatAt (orbId (repU k) w) * rNatAt (orbId (repV k) w) := by
    rw [hdot_eq]
    apply Finset.sum_congr rfl
    intro w _
    dsimp only [f]
    simp only [dite_eq_left_of_eq_true (eq_true w.isLt),
      dite_eq_left_of_eq_true (eq_true (orbId (repU k) w).isLt),
      dite_eq_left_of_eq_true (eq_true (orbId (repV k) w).isLt)]
  have horb_rep : orbId (repU k) (repV k) = k := by
    apply Fin.ext; dsimp only [orbId]; rw [hrep.2.2.2.2, Nat.mod_eq_of_lt k.isLt]
  have hg_mat : gMatZ (repU k) (repV k) = (g_uv : ℤ) - 60000 := by
    simp only [gMatZ, horb_rep, gOrbitZ, hguv_eq]
  have hr_dot : (∑ w : Fin 121, rMatZ (repU k) w * rMatZ (repV k) w) =
      (dotUV : ℤ) - 24502500000000 := by
    have hexp : ∀ w : Fin 121, rMatZ (repU k) w * rMatZ (repV k) w =
        ((rNatAt (orbId (repU k) w) : ℤ) * (rNatAt (orbId (repV k) w) : ℤ)) -
        450000 * (rNatAt (orbId (repU k) w) : ℤ) -
        450000 * (rNatAt (orbId (repV k) w) : ℤ) +
        450000 * 450000 := by
      intro w; dsimp only [rMatZ, rOrbitZ]; ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hdZ : (∑ w : Fin 121,
        (rNatAt (orbId (repU k) w) : ℤ) * (rNatAt (orbId (repV k) w) : ℤ)) = (dotUV : ℤ) := by
      exact_mod_cast hdot_fin.symm
    have hsuZ : (∑ w : Fin 121, (rNatAt (orbId (repU k) w) : ℤ)) = 54450000 := by
      exact_mod_cast rNat_row_sum (repU k)
    have hsvZ : (∑ w : Fin 121, (rNatAt (orbId (repV k) w) : ℤ)) = 54450000 := by
      exact_mod_cast rNat_row_sum (repV k)
    rw [hdZ, hsuZ, hsvZ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hineqZ : 2964802500000000 + (507510784 : ℤ) * (g_uv : ℤ) ≤
      30450647040000 + 121 * (dotUV : ℤ) := by
    exact_mod_cast hineq
  dsimp only [wMatZ]
  rw [hg_mat, hr_dot]
  omega

theorem wMatZ_offDiag_nonpos : ∀ (u v : Fin 121), u ≠ v → wMatZ u v ≤ 0 := by
  apply orb_induction (fun u v => u ≠ v → wMatZ u v ≤ 0)
  · intro k hne; exact wMatZ_rep_nonpos k hne
  · intro a u v ih hne
    rw [← wMatZ_autPerm a u v]
    exact ih fun heq => hne (autPerm_injective a heq)
  · intro u v ih hne
    rw [wMatZ_symm u v]
    exact ih (Ne.symm hne)

theorem wMatZ_quadForm_nonneg (x : Fin 121 → ℝ) :
    0 ≤ ∑ u : Fin 121, ∑ v : Fin 121, (wMatZ u v : ℝ) * x u * x v := by
  have hlap : 2 * (∑ u : Fin 121, ∑ v : Fin 121, (wMatZ u v : ℝ) * x u * x v) =
      ∑ u : Fin 121, ∑ v : Fin 121, (-(wMatZ u v : ℝ)) * (x u - x v) ^ 2 := by
    have hexp : ∀ u v : Fin 121,
        (-(wMatZ u v : ℝ)) * (x u - x v) ^ 2 =
          2 * ((wMatZ u v : ℝ) * x u * x v) -
          (wMatZ u v : ℝ) * (x u) ^ 2 -
          (wMatZ u v : ℝ) * (x v) ^ 2 := by
      intro u v; ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hrow : (∑ u : Fin 121, ∑ v : Fin 121, (wMatZ u v : ℝ) * (x u) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      rw [← Finset.sum_mul]
      have hz : (∑ v : Fin 121, (wMatZ u v : ℝ)) = 0 := by
        exact_mod_cast wMatZ_row_sum u
      rw [hz, zero_mul]
    have hcol : (∑ u : Fin 121, ∑ v : Fin 121, (wMatZ u v : ℝ) * (x v) ^ 2) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro v _
      rw [← Finset.sum_mul]
      have hsym : (∑ u : Fin 121, (wMatZ u v : ℝ)) = ∑ u : Fin 121, (wMatZ v u : ℝ) :=
        Finset.sum_congr rfl fun u _ => by rw [wMatZ_symm u v]
      rw [hsym]
      have hz : (∑ u : Fin 121, (wMatZ v u : ℝ)) = 0 := by
        exact_mod_cast wMatZ_row_sum v
      rw [hz, zero_mul]
    linarith
  have hnn : 0 ≤ ∑ u : Fin 121, ∑ v : Fin 121, (-(wMatZ u v : ℝ)) * (x u - x v) ^ 2 := by
    apply Finset.sum_nonneg
    intro u _
    apply Finset.sum_nonneg
    intro v _
    by_cases huv : u = v
    · subst huv; simp
    · apply mul_nonneg
      · have hle : (wMatZ u v : ℝ) ≤ 0 := by exact_mod_cast wMatZ_offDiag_nonpos u v huv
        linarith
      · exact sq_nonneg _
  linarith

/-- Non-negativity (positive semidefiniteness) of the `121 × 121` integer Kazhdan SOS Gram matrix `gMatZ`. -/
theorem gMatZ_quadForm_nonneg (x : Fin 121 → ℝ) :
    0 ≤ ∑ u : Fin 121, ∑ v : Fin 121, (gMatZ u v : ℝ) * x u * x v := by
  have hdecomp : (507510784 : ℝ) * (∑ u : Fin 121, ∑ v : Fin 121, (gMatZ u v : ℝ) * x u * x v) =
      (∑ u : Fin 121, ∑ v : Fin 121, (wMatZ u v : ℝ) * x u * x v) +
      121 * ∑ w : Fin 121, (∑ u : Fin 121, (rMatZ u w : ℝ) * x u) ^ 2 := by
    have hw : ∀ u v : Fin 121, (wMatZ u v : ℝ) =
        507510784 * (gMatZ u v : ℝ) -
        121 * ∑ w : Fin 121, (rMatZ u w : ℝ) * (rMatZ v w : ℝ) := by
      intro u v
      dsimp only [wMatZ]
      push_cast
      rfl
    have hcell : ∀ u v : Fin 121,
        (wMatZ u v : ℝ) * x u * x v =
          507510784 * ((gMatZ u v : ℝ) * x u * x v) -
          121 * ∑ w : Fin 121, ((rMatZ u w : ℝ) * x u) * ((rMatZ v w : ℝ) * x v) := by
      intro u v
      rw [hw u v]
      have hsum_mul : (∑ w : Fin 121, (rMatZ u w : ℝ) * (rMatZ v w : ℝ)) * x u * x v =
          ∑ w : Fin 121, ((rMatZ u w : ℝ) * x u) * ((rMatZ v w : ℝ) * x v) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro w _; ring
      linarith
    simp_rw [hcell, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsq : (∑ u : Fin 121, ∑ v : Fin 121, ∑ w : Fin 121,
        ((rMatZ u w : ℝ) * x u) * ((rMatZ v w : ℝ) * x v)) =
        ∑ w : Fin 121, (∑ u : Fin 121, (rMatZ u w : ℝ) * x u) ^ 2 := by
      calc (∑ u : Fin 121, ∑ v : Fin 121, ∑ w : Fin 121,
              ((rMatZ u w : ℝ) * x u) * ((rMatZ v w : ℝ) * x v))
          = ∑ u : Fin 121, ∑ w : Fin 121, ∑ v : Fin 121,
              ((rMatZ u w : ℝ) * x u) * ((rMatZ v w : ℝ) * x v) := by
            apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
        _ = ∑ w : Fin 121, ∑ u : Fin 121, ∑ v : Fin 121,
              ((rMatZ u w : ℝ) * x u) * ((rMatZ v w : ℝ) * x v) := Finset.sum_comm
        _ = ∑ w : Fin 121, (∑ u : Fin 121, (rMatZ u w : ℝ) * x u) ^ 2 := by
            apply Finset.sum_congr rfl
            intro w _
            rw [sq, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro u _
            rw [Finset.mul_sum]
    rw [hsq]
    ring
  have h1 := wMatZ_quadForm_nonneg x
  have h2 : 0 ≤ (121 : ℝ) * ∑ w : Fin 121, (∑ u : Fin 121, (rMatZ u w : ℝ) * x u) ^ 2 := by
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun w _ => sq_nonneg _
  linarith

/-! ## 5. Group-Ring Convolution Identity `∑_{b_u⁻¹ b_v = g} G_{ℤ,u,v} = 8192 (Δ²)_g - 1024 Δ_g` -/

/-- Total 9-entry unpacking matching `Cert.unpackMat9Opt`. -/
def unpackMat9Total (p : ℕ) : Cert.Mat9 :=
  Cert.Mat9.mk (p &&& 31) ((p >>> 5) &&& 31) ((p >>> 10) &&& 31)
    ((p >>> 15) &&& 31) ((p >>> 20) &&& 31) ((p >>> 25) &&& 31)
    ((p >>> 30) &&& 31) ((p >>> 35) &&& 31) ((p >>> 40) &&& 31)

theorem unpackMat9Opt_eq (p : ℕ) : Cert.unpackMat9Opt p = some (unpackMat9Total p) :=
  rfl

theorem decodeMat9_unpackMat9Total (p : ℕ) :
    decodeMat9 (unpackMat9Total p) = decodeMat p := by
  rcases unpackMat9Opt_sound p with ⟨m, hm, hdec⟩
  rw [unpackMat9Opt_eq p] at hm
  rw [Option.some.inj hm]
  exact hdec

attribute [irreducible] unpackMat9Total

theorem unpackMat9ListStrict_eq : ∀ (ps : List ℕ),
    Cert.unpackMat9ListStrict ps = some (ps.map unpackMat9Total)
  | [] => rfl
  | p :: ps => by
    simp only [Cert.unpackMat9ListStrict, unpackMat9Opt_eq p,
      unpackMat9ListStrict_eq ps, List.map_cons]

/-- Integer group-ring coefficient `(B₂ᵀ G_ℤ B₂)_g = ∑_{b_u⁻¹ b_v = g} G_{ℤ,u,v}` on `SL₃(ℤ)`. -/
def gramCoeffZ (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) : ℤ :=
  ∑ u : Fin 121, ∑ v : Fin 121,
    if (b2SL3 u)⁻¹ * b2SL3 v = g then gMatZ u v else 0

/-- Integer group-ring coefficient `Δ_g = ∑_{b1Gen(i) = g} c_i` on `SL₃(ℤ)`. -/
def lap1CoeffZ (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) : ℤ :=
  ∑ i : Fin 13, if b1Gen i = g then lapCoeffZ i else 0

/-- Integer group-ring coefficient `(Δ²)_g = ∑_{b1Gen(i) b1Gen(j) = g} c_i c_j` on `SL₃(ℤ)`. -/
def lap2CoeffZ (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) : ℤ :=
  ∑ i : Fin 13, ∑ j : Fin 13,
    if b1Gen i * b1Gen j = g then lapCoeffZ i * lapCoeffZ j else 0

/-- Target Kazhdan polynomial coefficient `(8192 Δ² - 1024 Δ)_g` on `SL₃(ℤ)`. -/
def lapSqCoeffZ (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) : ℤ :=
  8192 * lap2CoeffZ g - 1024 * lap1CoeffZ g

def b2CodeAt (u : Fin 121) : ℕ :=
  Cert.b2Packed[u.val]'(by rw [b2Structure_unpacked.1]; exact u.isLt)

def b2InvCodeAt (u : Fin 121) : ℕ :=
  Cert.b2InvPacked[u.val]'(by rw [b2Structure_unpacked.2.1]; exact u.isLt)

def b2SortedKeyAt (m : Fin 121) : ℕ :=
  Cert.b2SortedKeys[m.val]'(by rw [b2Structure_unpacked.2.2.2.1]; exact m.isLt)

def b2SortedIdxAt (m : Fin 121) : ℕ :=
  Cert.b2SortedIdx[m.val]'(by rw [b2Structure_unpacked.2.2.2.2.1]; exact m.isLt)

def b2RhsAt (m : Fin 121) : ℕ :=
  Cert.b2RhsShifted[m.val]'(by rw [Cert.b2RhsShifted_length]; exact m.isLt)

theorem b2Packed_getElem? (u : Fin 121) :
    Cert.b2Packed[u.val]? = some (b2CodeAt u) :=
  List.getElem?_eq_getElem (by rw [b2Structure_unpacked.1]; exact u.isLt)

theorem b2InvPacked_getElem? (u : Fin 121) :
    Cert.b2InvPacked[u.val]? = some (b2InvCodeAt u) :=
  List.getElem?_eq_getElem (by rw [b2Structure_unpacked.2.1]; exact u.isLt)

theorem b2SortedKeys_getElem? (m : Fin 121) :
    Cert.b2SortedKeys[m.val]? = some (b2SortedKeyAt m) :=
  List.getElem?_eq_getElem (by rw [b2Structure_unpacked.2.2.2.1]; exact m.isLt)

theorem b2SortedIdx_getElem? (m : Fin 121) :
    Cert.b2SortedIdx[m.val]? = some (b2SortedIdxAt m) :=
  List.getElem?_eq_getElem (by rw [b2Structure_unpacked.2.2.2.2.1]; exact m.isLt)

theorem b2RhsShifted_getElem? (m : Fin 121) :
    Cert.b2RhsShifted[m.val]? = some (b2RhsAt m) :=
  List.getElem?_eq_getElem (by rw [Cert.b2RhsShifted_length]; exact m.isLt)

theorem b2CodeAt_spec (u : Fin 121) :
    WellFormedCode (b2CodeAt u) ∧
    decodeMat (b2CodeAt u) = (b2SL3 u : Matrix (Fin 3) (Fin 3) ℤ) :=
  ⟨(b2Factor_spec u).2.2.2.2.1, (b2Factor_spec u).2.2.2.2.2.2.1⟩

theorem b2InvCodeAt_spec (u : Fin 121) :
    WellFormedCode (b2InvCodeAt u) ∧
    decodeMat (b2InvCodeAt u) =
      (((b2SL3 u)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) :=
  ⟨(b2Factor_spec u).2.2.2.2.2.1, (b2Factor_spec u).2.2.2.2.2.2.2⟩

theorem b2SortedKeyIdx_spec (m : Fin 121) :
    ∃ u : Fin 121,
      b2SortedIdxAt m = u.val ∧ b2CodeAt u = b2SortedKeyAt m :=
  b2SortedKeys_pairwise.2 m

theorem b2SortedIdxAt_bijective :
    Function.Bijective (fun m : Fin 121 =>
      (⟨b2SortedIdxAt m % 121, Nat.mod_lt _ (by decide)⟩ : Fin 121)) :=
  b2SortedIdx_bijective

attribute [irreducible] b2CodeAt b2InvCodeAt b2SortedKeyAt b2SortedIdxAt b2RhsAt

private def tB2MCert : PTree Cert.Mat9 :=
  PTree.ofList 8 (Cert.b2Packed.map unpackMat9Total)

private def tB2InvMCert : PTree Cert.Mat9 :=
  PTree.ofList 8 (Cert.b2InvPacked.map unpackMat9Total)

private theorem tB2MCert_lookup (u : Fin 121) :
    ptreeLookupFast tB2MCert u.val = some (unpackMat9Total (b2CodeAt u)) := by
  unfold tB2MCert
  rw [ptreeLookupFast_ofList 8 _ u.val
    (by rw [List.length_map, b2Structure_unpacked.1]; decide)
    (by rw [List.length_map, b2Structure_unpacked.1]; exact u.isLt)]
  exact map_getElem?_of_getElem? unpackMat9Total (b2Packed_getElem? u)

private theorem tB2InvMCert_lookup (u : Fin 121) :
    ptreeLookupFast tB2InvMCert u.val = some (unpackMat9Total (b2InvCodeAt u)) := by
  unfold tB2InvMCert
  rw [ptreeLookupFast_ofList 8 _ u.val
    (by rw [List.length_map, b2Structure_unpacked.2.1]; decide)
    (by rw [List.length_map, b2Structure_unpacked.2.1]; exact u.isLt)]
  exact map_getElem?_of_getElem? unpackMat9Total (b2InvPacked_getElem? u)

private theorem verifyConvolutionOn_sound
    (b1L b2L b2InvL skL siL rhsL opL gL repsL : List ℕ)
    (hsk : skL.length = 121)
    (h : Cert.verifyConvolutionOn b1L b2L b2InvL skL siL rhsL opL gL repsL = true) :
    ∃ (b2IdxTree b2RhsTree : Cert.KVTree),
      KVTree.toList b2IdxTree = List.zip skL siL ∧
      KVTree.toList b2RhsTree = List.zip skL rhsL ∧
      Cert.checkB1SqInB2 b2IdxTree (b1L.map unpackMat9Total) (b1L.map unpackMat9Total) = true ∧
      Cert.checkB2RhsTable (Cert.headNat b1L) (b1L.map unpackMat9Total) b1L skL rhsL = true ∧
      Cert.checkAllRepConvolutions b2IdxTree b2RhsTree
        (PTree.ofList 8 (b2L.map unpackMat9Total))
        (PTree.ofList 8 (b2InvL.map unpackMat9Total))
        (PTree.ofList 8 ((opL.map (unpackRow 121)).map (PTree.ofList 8)))
        (PTree.ofList 9 gL) (b2L.map unpackMat9Total) repsL = true := by
  delta Cert.verifyConvolutionOn at h
  rw [strictListNat_eq, strictListNat_eq, strictListNat_eq,
      strictListNat_eq, strictListNat_eq, strictListNat_eq,
      strictListNat_eq, strictListNat_eq, strictListNat_eq] at h
  dsimp only at h
  rw [forceNatK_eq] at h
  rw [unpackMat9ListStrict_eq, unpackMat9ListStrict_eq, unpackMat9ListStrict_eq,
      zipLists_eq_zip, zipLists_eq_zip, unpackAllRows121_eq, strictPTreeNat_eq] at h
  have hlen_idx : (List.zip skL siL).length < 2 ^ 8 := by
    rw [List.length_zip, hsk]; omega
  have hlen_rhs : (List.zip skL rhsL).length < 2 ^ 8 := by
    rw [List.length_zip, hsk]; omega
  rcases buildKVTree_toList 8 (List.zip skL siL) hlen_idx with ⟨tIdx, htIdx, hIdxList⟩
  rcases buildKVTree_toList 8 (List.zip skL rhsL) hlen_rhs with ⟨tRhs, htRhs, hRhsList⟩
  rw [htIdx, htRhs] at h
  dsimp only at h
  rw [listLen_eq, listLen_eq] at h
  rcases bool_casesOn_false_eq_true h with ⟨_, h⟩
  rcases bool_casesOn_false_eq_true h with ⟨_, h⟩
  rcases bool_casesOn_false_eq_true h with ⟨hcSq, h⟩
  rcases bool_casesOn_false_eq_true h with ⟨hcRhs, h⟩
  rw [buildRowPTrees_eq, strictPTreeMat9_eq, strictPTreeMat9_eq] at h
  dsimp only at h
  rw [strictPTree2_eq] at h
  dsimp only at h
  exact ⟨tIdx, tRhs, hIdxList, hRhsList, hcSq, hcRhs, h⟩

private theorem convolution_unpacked :
    ∃ (b2IdxTree b2RhsTree : Cert.KVTree),
      KVTree.toList b2IdxTree = List.zip Cert.b2SortedKeys Cert.b2SortedIdx ∧
      KVTree.toList b2RhsTree = List.zip Cert.b2SortedKeys Cert.b2RhsShifted ∧
      Cert.checkB1SqInB2 b2IdxTree
        (Cert.b1Packed.map unpackMat9Total) (Cert.b1Packed.map unpackMat9Total) = true ∧
      Cert.checkB2RhsTable (Cert.headNat Cert.b1Packed)
        (Cert.b1Packed.map unpackMat9Total) Cert.b1Packed
        Cert.b2SortedKeys Cert.b2RhsShifted = true ∧
      Cert.checkAllRepConvolutions b2IdxTree b2RhsTree tB2MCert tB2InvMCert
        tOrbCert tGCert (Cert.b2Packed.map unpackMat9Total) Cert.orbitRepsPacked = true := by
  delta tB2MCert tB2InvMCert tOrbCert tGCert
  exact verifyConvolutionOn_sound _ _ _ _ _ _ _ _ _
    b2Structure_unpacked.2.2.2.1 Cert.verifyConvolution_true

attribute [irreducible] tB2MCert tB2InvMCert

private theorem pairwise_fst_zip {α β : Type} {r : α → α → Prop} :
    ∀ {xs : List α} (ys : List β),
      List.Pairwise r xs →
      List.Pairwise (fun a b : α × β => r a.1 b.1) (List.zip xs ys)
  | [], _, _ => List.Pairwise.nil
  | _ :: _, [], _ => List.Pairwise.nil
  | x :: xs, y :: ys, hpw => by
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hrel, hpw'⟩
    simp only [List.zip_cons_cons, List.pairwise_cons]
    refine ⟨fun p hp => ?_, pairwise_fst_zip ys hpw'⟩
    exact hrel p.1 (List.of_mem_zip hp).1

private theorem mem_zip_fin121 {xs ys : List ℕ}
    (hx : xs.length = 121) (hy : ys.length = 121) {q v : ℕ} :
    (q, v) ∈ List.zip xs ys ↔
      ∃ m : Fin 121, xs[m.val]? = some q ∧ ys[m.val]? = some v := by
  constructor
  · intro hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hget⟩
    rw [List.length_zip, hx, hy, Nat.min_self] at hi
    rw [List.getElem_zip] at hget
    rcases Prod.mk.inj hget with ⟨hq, hv⟩
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem (by omega), hq]
    · rw [List.getElem?_eq_getElem (by omega), hv]
  · rintro ⟨m, hxm, hym⟩
    rw [List.getElem?_eq_getElem (by omega)] at hxm
    rw [List.getElem?_eq_getElem (by omega)] at hym
    have hlen : m.val < (List.zip xs ys).length := by
      rw [List.length_zip, hx, hy]; exact m.isLt
    refine List.mem_iff_getElem.mpr ⟨m.val, hlen, ?_⟩
    rw [List.getElem_zip, Option.some.inj hxm, Option.some.inj hym]

private theorem b2IdxTree_lookup_iff (tIdx : Cert.KVTree)
    (htIdx : KVTree.toList tIdx = List.zip Cert.b2SortedKeys Cert.b2SortedIdx)
    {q : ℕ} (hq : WellFormedCode q) {g : Matrix.SpecialLinearGroup (Fin 3) ℤ}
    (hdec : decodeMat q = (g : Matrix (Fin 3) (Fin 3) ℤ)) (y : ℕ) :
    Cert.kvLookup tIdx q = some y ↔ ∃ u : Fin 121, y = u.val ∧ b2SL3 u = g := by
  have hpw : List.Pairwise (fun a b : ℕ × ℕ => a.1 < b.1) (KVTree.toList tIdx) := by
    rw [htIdx]; exact pairwise_fst_zip _ b2SortedKeys_pairwise.1
  rw [kvLookup_iff_mem tIdx hpw q y, htIdx,
      mem_zip_fin121 b2Structure_unpacked.2.2.2.1 b2Structure_unpacked.2.2.2.2.1]
  constructor
  · rintro ⟨m, hsk, hsi⟩
    rw [b2SortedKeys_getElem? m] at hsk
    rw [b2SortedIdx_getElem? m] at hsi
    rcases b2SortedKeyIdx_spec m with ⟨u, hu_idx, hu_code⟩
    have hy_eq : y = u.val := by rw [← Option.some.inj hsi, hu_idx]
    have hq_eq : b2CodeAt u = q := by rw [hu_code, Option.some.inj hsk]
    have hg_mat : (b2SL3 u : Matrix (Fin 3) (Fin 3) ℤ) = (g : Matrix (Fin 3) (Fin 3) ℤ) := by
      rw [← (b2CodeAt_spec u).2, hq_eq, hdec]
    exact ⟨u, hy_eq, Subtype.ext hg_mat⟩
  · rintro ⟨u, rfl, rfl⟩
    rcases b2SortedIdxAt_bijective.2 u with ⟨m, hm⟩
    rcases b2SortedKeyIdx_spec m with ⟨u', hu'_idx, hu'_code⟩
    have hu_eq : u' = u := by
      have hv := congrArg Fin.val hm; dsimp only at hv
      rw [hu'_idx, Nat.mod_eq_of_lt u'.isLt] at hv
      exact Fin.ext hv
    subst hu_eq
    have hq_eq : q = b2SortedKeyAt m := by
      rw [← hu'_code]
      exact decodeMat_inj hq (b2CodeAt_spec u').1 (by rw [hdec, (b2CodeAt_spec u').2])
    refine ⟨m, ?_, ?_⟩
    · rw [b2SortedKeys_getElem? m, hq_eq]
    · rw [b2SortedIdx_getElem? m, hu'_idx]

private theorem checkB1SqInB2Row_sound (tIdx : Cert.KVTree) (m1 : Cert.Mat9) :
    ∀ (ms : List Cert.Mat9),
      Cert.checkB1SqInB2Row tIdx m1 ms = true →
      ∀ m2 ∈ ms, ∃ p y : ℕ,
        Cert.mulMat9ToCode m1 m2 = some p ∧ Cert.kvLookup tIdx p = some y
  | [], _, _, hm => by simp at hm
  | m2 :: ms, h, m, hm => by
    unfold Cert.checkB1SqInB2Row at h
    rcases hmul : Cert.mulMat9ToCode m1 m2 with _ | p
    · rw [hmul] at h; exact absurd h Bool.false_ne_true
    · rw [hmul] at h; dsimp only at h
      rcases hlk : Cert.kvLookup tIdx p with _ | y
      · rw [hlk] at h; exact absurd h Bool.false_ne_true
      · rw [hlk] at h; dsimp only at h
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨p, y, hmul, hlk⟩
        · exact checkB1SqInB2Row_sound tIdx m1 ms h m hm'

private theorem checkB1SqInB2_sound (tIdx : Cert.KVTree) (b1M : List Cert.Mat9) :
    ∀ (ms : List Cert.Mat9),
      Cert.checkB1SqInB2 tIdx b1M ms = true →
      ∀ m1 ∈ ms, ∀ m2 ∈ b1M, ∃ p y : ℕ,
        Cert.mulMat9ToCode m1 m2 = some p ∧ Cert.kvLookup tIdx p = some y
  | [], _, _, hm, _, _ => by simp at hm
  | m1 :: ms, h, m, hm, m2, hm2 => by
    unfold Cert.checkB1SqInB2 at h
    rcases bool_casesOn_false_eq_true h with ⟨hrow, hrest⟩
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact checkB1SqInB2Row_sound tIdx m b1M hrow m2 hm2
    · exact checkB1SqInB2_sound tIdx b1M ms hrest m hm' m2 hm2

theorem b1_mul_b1_in_b2 (i j : Fin 13) :
    ∃ u : Fin 121, b2SL3 u = b1Gen i * b1Gen j := by
  rcases convolution_unpacked with ⟨tIdx, _, htIdx, _, hcSq, _, _⟩
  let m1 := unpackMat9Total (Cert.b1Packed[i.val]'(by rw [b1Packed_length]; exact i.isLt))
  let m2 := unpackMat9Total (Cert.b1Packed[j.val]'(by rw [b1Packed_length]; exact j.isLt))
  have hm1 : m1 ∈ Cert.b1Packed.map unpackMat9Total :=
    List.mem_map_of_mem (List.getElem_mem _)
  have hm2 : m2 ∈ Cert.b1Packed.map unpackMat9Total :=
    List.mem_map_of_mem (List.getElem_mem _)
  rcases checkB1SqInB2_sound tIdx _ _ hcSq m1 hm1 m2 hm2 with ⟨p, y, hmul, hlk⟩
  rcases mulMat9ToCode_sound hmul with ⟨hwfP, hdecP⟩
  rw [decodeMat9_unpackMat9Total, decodeMat9_unpackMat9Total,
      decodeMat_b1Packed i, decodeMat_b1Packed j] at hdecP
  have hdecSL3 : decodeMat p = ((b1Gen i * b1Gen j : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
      Matrix (Fin 3) (Fin 3) ℤ) := hdecP
  rcases (b2IdxTree_lookup_iff tIdx htIdx hwfP hdecSL3 y).mp hlk with ⟨u, _, hu⟩
  exact ⟨u, hu⟩

theorem lapSqCoeffZ_eq_zero_of_not_mem_b2 {g : Matrix.SpecialLinearGroup (Fin 3) ℤ}
    (hnot : ∀ u : Fin 121, b2SL3 u ≠ g) :
    lapSqCoeffZ g = 0 := by
  have hl1 : lap1CoeffZ g = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hne : b1Gen i ≠ g := by
      rw [← b2SL3_prefix_b1Gen i]; exact hnot _
    simp [hne]
  have hl2 : lap2CoeffZ g = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rcases b1_mul_b1_in_b2 i j with ⟨u, hu⟩
    have hne : b1Gen i * b1Gen j ≠ g := by rw [← hu]; exact hnot u
    simp [hne]
  simp [lapSqCoeffZ, hl1, hl2]

private theorem forceNatK_beq_true {a b : ℕ} {rest : Bool}
    (h : forceNatK false a (fun lhs =>
           forceNatK false b (fun rhs =>
             Bool.casesOn (Nat.beq lhs rhs) false rest)) = true) :
    a = b ∧ rest = true := by
  rw [forceNatK_eq, forceNatK_eq] at h
  rcases bool_casesOn_false_eq_true h with ⟨hbeq, hrest⟩
  exact ⟨Nat.beq_eq.mp hbeq, hrest⟩

private theorem ite_congr_cond {α : Type} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (a b : α) : (if P then a else b) = (if Q then a else b) := by
  by_cases hq : Q
  · have hp : P := h.mpr hq
    simp only [hp, hq, ↓reduceIte]
  · have hp : ¬ P := fun hp => hq (h.mp hp)
    simp only [hp, hq, ↓reduceIte]

private theorem list_zsum_range_eq_fin_sum : ∀ (n : ℕ) (g : ℕ → ℤ),
    ((List.range n).map g).sum = ∑ j : Fin n, g j.val
  | 0, _ => by simp
  | n + 1, g => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, list_zsum_range_eq_fin_sum n g, Fin.sum_univ_castSucc]
    rfl

private def codeWeightZ (idKey g : ℕ) : ℤ :=
  if g = idKey then 12 else -1

private theorem codeWeightZ_b1Packed (i : Fin 13) :
    codeWeightZ (Cert.headNat Cert.b1Packed)
      (Cert.b1Packed[i.val]'(by rw [b1Packed_length]; exact i.isLt)) = lapCoeffZ i :=
  ite_congr_cond (b1Packed_eq_head_iff i) 12 (-1)

private theorem b1Packed_eq_map_range :
    Cert.b1Packed = (List.range 13).map (fun i =>
      if hi : i < 13 then Cert.b1Packed[i]'(by rw [b1Packed_length]; exact hi) else 0) := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]
    exact b1Packed_length
  · intro i hi1 hi2
    have hi13 : i < 13 := by rw [← b1Packed_length]; exact hi1
    simp only [List.getElem_map, List.getElem_range, dite_eq_left_of_eq_true (eq_true hi13)]

private theorem delta1Nat_sound (idKey pKey : ℕ) :
    ∀ (gs : List ℕ) (pos neg : ℕ),
      ((Cert.delta1Nat idKey pKey gs pos neg).1 : ℤ) -
        ((Cert.delta1Nat idKey pKey gs pos neg).2 : ℤ) =
        (pos : ℤ) - (neg : ℤ) +
          (gs.map (fun g => if g = pKey then codeWeightZ idKey g else 0)).sum
  | [], pos, neg => by simp [Cert.delta1Nat]
  | g :: gs, pos, neg => by
    rw [Cert.delta1Nat.eq_2]
    by_cases hgp : g = pKey
    · subst hgp
      rw [Nat.beq_refl]
      by_cases hgi : g = idKey
      · rw [Nat.beq_eq.mpr hgi]
        change ((forceNatK _ (Nat.add pos 12) fun pos1 =>
          Cert.delta1Nat idKey g gs pos1 neg).1 : ℤ) -
          ((forceNatK _ (Nat.add pos 12) fun pos1 =>
          Cert.delta1Nat idKey g gs pos1 neg).2 : ℤ) = _
        rw [forceNatK_eq, nat_add_eq, delta1Nat_sound idKey g gs (pos + 12) neg]
        simp only [List.map_cons, List.sum_cons, ↓reduceIte, codeWeightZ, hgi]
        push_cast; ring
      · have hbgi : Nat.beq g idKey = false :=
          Bool.eq_false_iff.mpr fun hh => hgi (Nat.beq_eq.mp hh)
        rw [hbgi]
        change ((forceNatK _ (Nat.add neg 1) fun neg1 =>
          Cert.delta1Nat idKey g gs pos neg1).1 : ℤ) -
          ((forceNatK _ (Nat.add neg 1) fun neg1 =>
          Cert.delta1Nat idKey g gs pos neg1).2 : ℤ) = _
        rw [forceNatK_eq, nat_add_eq, delta1Nat_sound idKey g gs pos (neg + 1)]
        simp only [List.map_cons, List.sum_cons, ↓reduceIte, codeWeightZ, hgi]
        push_cast; ring
    · have hbgp : Nat.beq g pKey = false :=
        Bool.eq_false_iff.mpr fun hh => hgp (Nat.beq_eq.mp hh)
      rw [hbgp]
      change ((Cert.delta1Nat idKey pKey gs pos neg).1 : ℤ) -
        ((Cert.delta1Nat idKey pKey gs pos neg).2 : ℤ) = _
      rw [delta1Nat_sound idKey pKey gs pos neg]
      simp only [List.map_cons, List.sum_cons, hgp, ↓reduceIte, zero_add]

private theorem delta1Nat_b1_eq_lap1CoeffZ {pKey : ℕ} (hp : WellFormedCode pKey)
    {g : Matrix.SpecialLinearGroup (Fin 3) ℤ}
    (hdec : decodeMat pKey = (g : Matrix (Fin 3) (Fin 3) ℤ)) :
    let d1 := Cert.delta1Nat (Cert.headNat Cert.b1Packed) pKey Cert.b1Packed 0 0
    (d1.1 : ℤ) - (d1.2 : ℤ) = lap1CoeffZ g := by
  dsimp only
  rw [delta1Nat_sound]
  conv_lhs =>
    arg 2; arg 1; arg 2
    rw [b1Packed_eq_map_range]
  rw [List.map_map, list_zsum_range_eq_fin_sum 13]
  simp only [Nat.cast_zero, sub_self, zero_add]
  unfold lap1CoeffZ
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [Function.comp_apply]
  simp only [dite_eq_left_of_eq_true (eq_true i.isLt)]
  rw [codeWeightZ_b1Packed i]
  apply ite_congr_cond
  constructor
  · intro hcode
    apply Subtype.ext
    rw [← decodeMat_b1Packed i, hcode, hdec]
  · intro hgrp
    apply decodeMat_inj (wellFormed_b1Packed i) hp
    rw [decodeMat_b1Packed i, hdec, hgrp]

private theorem delta2RowNat_sound (idKey pKey g1 : ℕ) (hp : WellFormedCode pKey) :
    ∀ (gs : List ℕ) (pos neg pos1 neg1 : ℕ),
      Cert.delta2RowNat idKey pKey (unpackMat9Total g1) g1
        (gs.map unpackMat9Total) gs pos neg = some (pos1, neg1) →
      (pos1 : ℤ) - (neg1 : ℤ) =
        (pos : ℤ) - (neg : ℤ) +
          (gs.map (fun g2 =>
            if decodeMat g1 * decodeMat g2 = decodeMat pKey then
              codeWeightZ idKey g1 * codeWeightZ idKey g2
            else 0)).sum
  | [], pos, neg, pos1, neg1, h => by
    simp only [List.map_nil, Cert.delta2RowNat, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | g2 :: gs, pos, neg, pos1, neg1, h => by
    simp only [List.map_cons] at h
    rw [Cert.delta2RowNat.eq_2] at h
    rcases hmul : Cert.mulMat9ToCode (unpackMat9Total g1) (unpackMat9Total g2) with _ | prod12
    · rw [hmul] at h; simp at h
    · rw [hmul] at h
      replace h : (Bool.casesOn (Nat.beq prod12 pKey)
        (Cert.delta2RowNat idKey pKey (unpackMat9Total g1) g1 (gs.map unpackMat9Total) gs pos neg)
        (Bool.casesOn (Nat.beq g1 idKey)
          (Bool.casesOn (Nat.beq g2 idKey)
            (forceNatK none (Nat.add pos 1) fun p1 =>
              Cert.delta2RowNat idKey pKey (unpackMat9Total g1) g1 (gs.map unpackMat9Total) gs p1 neg)
            (forceNatK none (Nat.add neg 12) fun n1 =>
              Cert.delta2RowNat idKey pKey (unpackMat9Total g1) g1 (gs.map unpackMat9Total) gs pos n1))
          (Bool.casesOn (Nat.beq g2 idKey)
            (forceNatK none (Nat.add neg 12) fun n1 =>
              Cert.delta2RowNat idKey pKey (unpackMat9Total g1) g1 (gs.map unpackMat9Total) gs pos n1)
            (forceNatK none (Nat.add pos 144) fun p1 =>
              Cert.delta2RowNat idKey pKey (unpackMat9Total g1) g1 (gs.map unpackMat9Total) gs p1 neg)))) =
          some (pos1, neg1) := h
      rcases mulMat9ToCode_sound hmul with ⟨hwf12, hdec12⟩
      rw [decodeMat9_unpackMat9Total, decodeMat9_unpackMat9Total] at hdec12
      have hiff : prod12 = pKey ↔ decodeMat g1 * decodeMat g2 = decodeMat pKey := by
        constructor
        · intro heq; rw [← hdec12, heq]
        · intro hmat; exact decodeMat_inj hwf12 hp (by rw [hdec12, hmat])
      by_cases hp12 : prod12 = pKey
      · rw [Nat.beq_eq.mpr hp12] at h
        have hmat : decodeMat g1 * decodeMat g2 = decodeMat pKey := hiff.mp hp12
        simp only [List.map_cons, List.sum_cons, hmat, ↓reduceIte]
        by_cases hg1 : g1 = idKey <;> by_cases hg2 : g2 = idKey
        · rw [Nat.beq_eq.mpr hg1, Nat.beq_eq.mpr hg2] at h
          replace h : Cert.delta2RowNat idKey pKey (unpackMat9Total g1) g1
            (gs.map unpackMat9Total) gs (pos + 144) neg = some (pos1, neg1) := by
            simpa only [forceNatK_eq, nat_add_eq] using h
          rw [delta2RowNat_sound idKey pKey g1 hp gs (pos + 144) neg pos1 neg1 h]
          have hw1 : codeWeightZ idKey g1 = 12 := by simp [codeWeightZ, hg1]
          have hw2 : codeWeightZ idKey g2 = 12 := by simp [codeWeightZ, hg2]
          rw [hw1, hw2]; push_cast; ring
        · have hb2 : Nat.beq g2 idKey = false :=
            Bool.eq_false_iff.mpr fun hh => hg2 (Nat.beq_eq.mp hh)
          rw [Nat.beq_eq.mpr hg1, hb2] at h
          replace h : Cert.delta2RowNat idKey pKey (unpackMat9Total g1) g1
            (gs.map unpackMat9Total) gs pos (neg + 12) = some (pos1, neg1) := by
            simpa only [forceNatK_eq, nat_add_eq] using h
          rw [delta2RowNat_sound idKey pKey g1 hp gs pos (neg + 12) pos1 neg1 h]
          have hw1 : codeWeightZ idKey g1 = 12 := by simp [codeWeightZ, hg1]
          have hw2 : codeWeightZ idKey g2 = -1 := by simp [codeWeightZ, hg2]
          rw [hw1, hw2]; push_cast; ring
        · have hb1 : Nat.beq g1 idKey = false :=
            Bool.eq_false_iff.mpr fun hh => hg1 (Nat.beq_eq.mp hh)
          rw [hb1, Nat.beq_eq.mpr hg2] at h
          replace h : Cert.delta2RowNat idKey pKey (unpackMat9Total g1) g1
            (gs.map unpackMat9Total) gs pos (neg + 12) = some (pos1, neg1) := by
            simpa only [forceNatK_eq, nat_add_eq] using h
          rw [delta2RowNat_sound idKey pKey g1 hp gs pos (neg + 12) pos1 neg1 h]
          have hw1 : codeWeightZ idKey g1 = -1 := by simp [codeWeightZ, hg1]
          have hw2 : codeWeightZ idKey g2 = 12 := by simp [codeWeightZ, hg2]
          rw [hw1, hw2]; push_cast; ring
        · have hb1 : Nat.beq g1 idKey = false :=
            Bool.eq_false_iff.mpr fun hh => hg1 (Nat.beq_eq.mp hh)
          have hb2 : Nat.beq g2 idKey = false :=
            Bool.eq_false_iff.mpr fun hh => hg2 (Nat.beq_eq.mp hh)
          rw [hb1, hb2] at h
          replace h : Cert.delta2RowNat idKey pKey (unpackMat9Total g1) g1
            (gs.map unpackMat9Total) gs (pos + 1) neg = some (pos1, neg1) := by
            simpa only [forceNatK_eq, nat_add_eq] using h
          rw [delta2RowNat_sound idKey pKey g1 hp gs (pos + 1) neg pos1 neg1 h]
          have hw1 : codeWeightZ idKey g1 = -1 := by simp [codeWeightZ, hg1]
          have hw2 : codeWeightZ idKey g2 = -1 := by simp [codeWeightZ, hg2]
          rw [hw1, hw2]; push_cast; ring
      · have hbp : Nat.beq prod12 pKey = false :=
          Bool.eq_false_iff.mpr fun hh => hp12 (Nat.beq_eq.mp hh)
        rw [hbp] at h
        replace h : Cert.delta2RowNat idKey pKey (unpackMat9Total g1) g1
          (gs.map unpackMat9Total) gs pos neg = some (pos1, neg1) := h
        have hmat_ne : decodeMat g1 * decodeMat g2 ≠ decodeMat pKey :=
          fun hm => hp12 (hiff.mpr hm)
        rw [delta2RowNat_sound idKey pKey g1 hp gs pos neg pos1 neg1 h]
        simp only [List.map_cons, List.sum_cons, hmat_ne, ↓reduceIte, zero_add]

private theorem delta2Nat_sound (idKey pKey : ℕ) (hp : WellFormedCode pKey) (b1S : List ℕ) :
    ∀ (gs : List ℕ) (pos neg posF negF : ℕ),
      Cert.delta2Nat idKey pKey (b1S.map unpackMat9Total) b1S
        (gs.map unpackMat9Total) gs pos neg = some (posF, negF) →
      (posF : ℤ) - (negF : ℤ) =
        (pos : ℤ) - (neg : ℤ) +
          (gs.map (fun g1 =>
            (b1S.map (fun g2 =>
              if decodeMat g1 * decodeMat g2 = decodeMat pKey then
                codeWeightZ idKey g1 * codeWeightZ idKey g2
              else 0)).sum)).sum
  | [], pos, neg, posF, negF, h => by
    simp only [List.map_nil, Cert.delta2Nat, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | g1 :: gs, pos, neg, posF, negF, h => by
    simp only [List.map_cons] at h
    rw [Cert.delta2Nat.eq_2] at h
    rcases hrow : Cert.delta2RowNat idKey pKey (unpackMat9Total g1) g1
        (b1S.map unpackMat9Total) b1S pos neg with _ | ⟨pos1, neg1⟩
    · rw [hrow] at h; simp at h
    · rw [hrow] at h
      replace h : Cert.delta2Nat idKey pKey (b1S.map unpackMat9Total) b1S
          (gs.map unpackMat9Total) gs pos1 neg1 = some (posF, negF) := h
      have h1 := delta2RowNat_sound idKey pKey g1 hp b1S pos neg pos1 neg1 hrow
      have h2 := delta2Nat_sound idKey pKey hp b1S gs pos1 neg1 posF negF h
      simp only [List.map_cons, List.sum_cons]
      linarith

private theorem delta2Nat_b1_eq_lap2CoeffZ {pKey : ℕ} (hp : WellFormedCode pKey)
    {g : Matrix.SpecialLinearGroup (Fin 3) ℤ}
    (hdec : decodeMat pKey = (g : Matrix (Fin 3) (Fin 3) ℤ))
    {d2p d2n : ℕ}
    (hd2 : Cert.delta2Nat (Cert.headNat Cert.b1Packed) pKey
      (Cert.b1Packed.map unpackMat9Total) Cert.b1Packed
      (Cert.b1Packed.map unpackMat9Total) Cert.b1Packed 0 0 = some (d2p, d2n)) :
    (d2p : ℤ) - (d2n : ℤ) = lap2CoeffZ g := by
  have hs := delta2Nat_sound (Cert.headNat Cert.b1Packed) pKey hp Cert.b1Packed
    Cert.b1Packed 0 0 d2p d2n hd2
  rw [hs]
  simp only [Nat.cast_zero, sub_self, zero_add]
  let fRow : ℕ → ℤ := fun g1 =>
    (Cert.b1Packed.map (fun g2 =>
      if decodeMat g1 * decodeMat g2 = decodeMat pKey then
        codeWeightZ (Cert.headNat Cert.b1Packed) g1 *
          codeWeightZ (Cert.headNat Cert.b1Packed) g2
      else 0)).sum
  change (Cert.b1Packed.map fRow).sum = lap2CoeffZ g
  rw [b1Packed_eq_map_range, List.map_map, list_zsum_range_eq_fin_sum 13]
  unfold lap2CoeffZ
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [Function.comp_apply, fRow]
  simp only [dite_eq_left_of_eq_true (eq_true i.isLt)]
  let g1 := Cert.b1Packed[i.val]'(by rw [b1Packed_length]; exact i.isLt)
  conv_lhs =>
    arg 1; arg 2
    rw [b1Packed_eq_map_range]
  rw [List.map_map, list_zsum_range_eq_fin_sum 13]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [Function.comp_apply]
  simp only [dite_eq_left_of_eq_true (eq_true j.isLt)]
  rw [codeWeightZ_b1Packed i, codeWeightZ_b1Packed j]
  apply ite_congr_cond
  rw [decodeMat_b1Packed i, decodeMat_b1Packed j, hdec]
  constructor
  · intro hm; exact Subtype.ext hm
  · intro hg; rw [← hg]; rfl

private theorem checkB2RhsTable_sound (idKey : ℕ) (b1M : List Cert.Mat9) (b1S : List ℕ) :
    ∀ (ks rhss : List ℕ),
      Cert.checkB2RhsTable idKey b1M b1S ks rhss = true →
      ∀ d < ks.length,
        ∃ (k rhsS d2p d2n : ℕ),
          ks[d]? = some k ∧
          rhss[d]? = some rhsS ∧
          Cert.delta2Nat idKey k b1M b1S b1M b1S 0 0 = some (d2p, d2n) ∧
          (8192 * d2p + 1024 * (Cert.delta1Nat idKey k b1S 0 0).2) + 250000 =
            rhsS + (8192 * d2n + 1024 * (Cert.delta1Nat idKey k b1S 0 0).1)
  | [], _, _, _, hd => by simp at hd
  | _ :: _, [], h, _, _ => absurd h Bool.false_ne_true
  | k :: ks, rhsS :: rhss, h, d, hd => by
    rw [Cert.checkB2RhsTable.eq_2] at h
    rcases hd2 : Cert.delta2Nat idKey k b1M b1S b1M b1S 0 0 with _ | ⟨d2p, d2n⟩
    · rw [hd2] at h; exact absurd h Bool.false_ne_true
    · rw [hd2] at h
      replace h :
        (forceNatK false
          (Nat.add (Nat.add (Nat.mul (nat_lit 8192) d2p)
            (Nat.mul (nat_lit 1024) (Cert.delta1Nat idKey k b1S 0 0).2)) (nat_lit 250000)) fun lhs =>
         forceNatK false
          (Nat.add rhsS (Nat.add (Nat.mul (nat_lit 8192) d2n)
            (Nat.mul (nat_lit 1024) (Cert.delta1Nat idKey k b1S 0 0).1))) fun rhs =>
           Bool.casesOn (Nat.beq lhs rhs) false
             (Cert.checkB2RhsTable idKey b1M b1S ks rhss)) = true := h
      rcases forceNatK_beq_true h with ⟨heq0, hrest⟩
      cases d with
      | zero =>
        refine ⟨k, rhsS, d2p, d2n, rfl, rfl, hd2, ?_⟩
        simpa only [nat_add_eq, nat_mul_eq] using heq0
      | succ d' =>
        simp only [List.length_cons] at hd
        exact checkB2RhsTable_sound idKey b1M b1S ks rhss hrest d' (by omega)

private theorem b2RhsTree_lookup_spec (tIdx tRhs : Cert.KVTree)
    (htIdx : KVTree.toList tIdx = List.zip Cert.b2SortedKeys Cert.b2SortedIdx)
    (htRhs : KVTree.toList tRhs = List.zip Cert.b2SortedKeys Cert.b2RhsShifted)
    (hcRhs : Cert.checkB2RhsTable (Cert.headNat Cert.b1Packed)
      (Cert.b1Packed.map unpackMat9Total) Cert.b1Packed
      Cert.b2SortedKeys Cert.b2RhsShifted = true)
    {q : ℕ} (hq : WellFormedCode q)
    {g : Matrix.SpecialLinearGroup (Fin 3) ℤ}
    (hdec : decodeMat q = (g : Matrix (Fin 3) (Fin 3) ℤ)) :
    (((match Cert.kvLookup tRhs q with | none => 250000 | some r => r : ℕ) : ℤ) - 250000) =
      lapSqCoeffZ g := by
  have hpwR : List.Pairwise (fun a b : ℕ × ℕ => a.1 < b.1) (KVTree.toList tRhs) := by
    rw [htRhs]; exact pairwise_fst_zip _ b2SortedKeys_pairwise.1
  rcases hlk : Cert.kvLookup tRhs q with _ | r
  · have hnot : ∀ u : Fin 121, b2SL3 u ≠ g := by
      intro u hu
      have hidx_lk := (b2IdxTree_lookup_iff tIdx htIdx hq hdec u.val).mpr ⟨u, rfl, hu⟩
      have hpwI : List.Pairwise (fun a b : ℕ × ℕ => a.1 < b.1) (KVTree.toList tIdx) := by
        rw [htIdx]; exact pairwise_fst_zip _ b2SortedKeys_pairwise.1
      rw [kvLookup_iff_mem tIdx hpwI, htIdx,
          mem_zip_fin121 b2Structure_unpacked.2.2.2.1 b2Structure_unpacked.2.2.2.2.1] at hidx_lk
      rcases hidx_lk with ⟨m, hsk, _⟩
      have hmemR : (q, b2RhsAt m) ∈ KVTree.toList tRhs := by
        rw [htRhs, mem_zip_fin121 b2Structure_unpacked.2.2.2.1 Cert.b2RhsShifted_length]
        exact ⟨m, hsk, b2RhsShifted_getElem? m⟩
      have hsome := (kvLookup_iff_mem tRhs hpwR q (b2RhsAt m)).mpr hmemR
      rw [hlk] at hsome; simp at hsome
    rw [lapSqCoeffZ_eq_zero_of_not_mem_b2 hnot]
    norm_num
  · have hmem := (kvLookup_iff_mem tRhs hpwR q r).mp hlk
    rw [htRhs, mem_zip_fin121 b2Structure_unpacked.2.2.2.1 Cert.b2RhsShifted_length] at hmem
    rcases hmem with ⟨m, hsk, hrhs⟩
    rcases checkB2RhsTable_sound _ _ _ _ _ hcRhs m.val
        (by rw [b2Structure_unpacked.2.2.2.1]; exact m.isLt) with
      ⟨k, rhsS, d2p, d2n, hk, hrhs2, hd2, heqNat⟩
    rw [hsk] at hk
    rw [hrhs] at hrhs2
    have hk_eq : q = k := Option.some.inj hk
    have hr_eq : r = rhsS := Option.some.inj hrhs2
    rw [← hk_eq] at hd2 heqNat
    rw [← hr_eq] at heqNat
    have hd1Z := delta1Nat_b1_eq_lap1CoeffZ hq hdec
    have hd2Z := delta2Nat_b1_eq_lap2CoeffZ hq hdec hd2
    have heqZ : (8192 : ℤ) * (d2p : ℤ) + 1024 * ((Cert.delta1Nat (Cert.headNat Cert.b1Packed)
        q Cert.b1Packed 0 0).2 : ℤ) + 250000 =
        (r : ℤ) + (8192 * (d2n : ℤ) + 1024 * ((Cert.delta1Nat (Cert.headNat Cert.b1Packed)
          q Cert.b1Packed 0 0).1 : ℤ)) := by
      exact_mod_cast heqNat
    dsimp only at hd1Z
    unfold lapSqCoeffZ
    linarith

private theorem sum_fin_succ_shift (g : Fin 121 → ℤ) (x n : ℕ) (hx : x + (n + 1) = 121) :
    (∑ d : Fin (n + 1), g ⟨x + d.val, by omega⟩) =
      g ⟨x, by omega⟩ + ∑ d : Fin n, g ⟨(x + 1) + d.val, by omega⟩ := by
  rw [Fin.sum_univ_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  exact congrArg g (Fin.ext (by simp [Fin.val_succ]; omega))

private def bucketRowSum (gk : Matrix.SpecialLinearGroup (Fin 3) ℤ) (u : Fin 121) : ℤ :=
  ∑ v : Fin 121, if (b2SL3 u)⁻¹ * b2SL3 v = gk then gMatZ u v else 0

private theorem sumBucketForRep_sound (tIdx : Cert.KVTree)
    (htIdx : KVTree.toList tIdx = List.zip Cert.b2SortedKeys Cert.b2SortedIdx)
    (gkM : Cert.Mat9) (gk : Matrix.SpecialLinearGroup (Fin 3) ℤ)
    (hgk : decodeMat9 gkM = (gk : Matrix (Fin 3) (Fin 3) ℤ)) :
    ∀ (rem : List ℕ) (x cnt sumG cntF sumGF : ℕ) (hx_sum : x + rem.length = 121),
      (∀ (d : ℕ) (hd : d < rem.length),
        rem[d]'hd = b2CodeAt ⟨x + d, by omega⟩) →
      Cert.sumBucketForRep tIdx tOrbCert tGCert gkM x
        (rem.map unpackMat9Total) cnt sumG = some (cntF, sumGF) →
      (sumGF : ℤ) - 60000 * (cntF : ℤ) =
        (sumG : ℤ) - 60000 * (cnt : ℤ) +
          ∑ d : Fin rem.length, bucketRowSum gk ⟨x + d.val, by omega⟩
  | [], x, cnt, sumG, cntF, sumGF, hx_sum, _, h => by
    simp only [List.length_nil, Nat.add_zero] at hx_sum
    subst hx_sum
    simp only [List.map_nil, Cert.sumBucketForRep, Nat.beq_refl,
      Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | bxCode :: rem, x, cnt, sumG, cntF, sumGF, hx_sum, hrem, h => by
    have hx_lt : x < 121 := by simp only [List.length_cons] at hx_sum; omega
    have hbx0 : bxCode = b2CodeAt ⟨x, hx_lt⟩ := by
      have h0 := hrem 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      convert h0 using 2
    have hrem' : ∀ (d : ℕ) (hd : d < rem.length),
        rem[d]'hd = b2CodeAt ⟨(x + 1) + d, by simp only [List.length_cons] at hx_sum; omega⟩ := by
      intro d hd
      have h1 := hrem (d + 1) (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_succ] at h1
      convert h1 using 2
      apply Fin.ext; dsimp only; omega
    have hx_sum' : (x + 1) + rem.length = 121 := by
      simp only [List.length_cons] at hx_sum; omega
    simp only [List.map_cons] at h
    rw [Cert.sumBucketForRep.eq_2] at h
    rcases hmul : Cert.mulMat9ToCode (unpackMat9Total bxCode) gkM with _ | prodCode
    · rw [hmul] at h; simp only at h; simp at h
    · rw [hmul] at h
      simp only [forceNatK_eq, nat_add_eq] at h
      rcases mulMat9ToCode_sound hmul with ⟨hwfProd, hdecProd⟩
      rw [hbx0, decodeMat9_unpackMat9Total, (b2CodeAt_spec ⟨x, hx_lt⟩).2, hgk] at hdecProd
      have hdecSL3 : decodeMat prodCode =
          ((b2SL3 ⟨x, hx_lt⟩ * gk : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
            Matrix (Fin 3) (Fin 3) ℤ) := hdecProd
      have hsplit_sum :
          (∑ d : Fin (bxCode :: rem).length, bucketRowSum gk ⟨x + d.val, by omega⟩) =
          bucketRowSum gk ⟨x, hx_lt⟩ +
          ∑ d : Fin rem.length, bucketRowSum gk ⟨(x + 1) + d.val, by omega⟩ :=
        sum_fin_succ_shift (bucketRowSum gk) x rem.length hx_sum
      rw [hsplit_sum]
      rcases hlk : Cert.kvLookup tIdx prodCode with _ | y_val
      · rw [hlk] at h
        simp only at h
        have hzero : bucketRowSum gk ⟨x, hx_lt⟩ = 0 := by
          unfold bucketRowSum
          apply Finset.sum_eq_zero
          intro v _
          have hne : (b2SL3 ⟨x, hx_lt⟩)⁻¹ * b2SL3 v ≠ gk := by
            intro heq
            have hbv : b2SL3 v = b2SL3 ⟨x, hx_lt⟩ * gk := by
              rw [← heq, ← mul_assoc, mul_inv_cancel, one_mul]
            have hsome := (b2IdxTree_lookup_iff tIdx htIdx hwfProd hdecSL3 v.val).mpr ⟨v, rfl, hbv⟩
            rw [hlk] at hsome; simp at hsome
          simp [hne]
        rw [hzero, zero_add]
        exact sumBucketForRep_sound tIdx htIdx gkM gk hgk rem (x + 1) cnt sumG cntF sumGF
          hx_sum' hrem' h
      · rw [hlk] at h
        simp only at h
        rcases (b2IdxTree_lookup_iff tIdx htIdx hwfProd hdecSL3 y_val).mp hlk with
          ⟨v0, rfl, hbv0⟩
        rcases tOrbCert_lookup ⟨x, hx_lt⟩ v0 with ⟨tOrbX, htX, hvX⟩
        dsimp only at htX
        rw [htX] at h
        simp only at h
        rw [hvX] at h
        simp only at h
        have hoid_eq : orbRaw ⟨x, hx_lt⟩ v0 = (orbId ⟨x, hx_lt⟩ v0).val :=
          ((witnessCell_spec ⟨x, hx_lt⟩ v0).2.1).symm
        have hg_lk := tGCert_lookup (orbId ⟨x, hx_lt⟩ v0)
        rw [← hoid_eq] at hg_lk
        rw [hg_lk] at h
        dsimp only at h
        have hone : bucketRowSum gk ⟨x, hx_lt⟩ = gMatZ ⟨x, hx_lt⟩ v0 := by
          unfold bucketRowSum
          have hiff : ∀ v : Fin 121,
              ((b2SL3 ⟨x, hx_lt⟩)⁻¹ * b2SL3 v = gk) ↔ v = v0 := by
            intro v
            constructor
            · intro heq
              apply b2SL3_injective
              rw [hbv0, ← heq, ← mul_assoc, mul_inv_cancel, one_mul]
            · rintro rfl
              rw [hbv0, ← mul_assoc, inv_mul_cancel, one_mul]
          simp_rw [hiff]
          simp
        rw [hone,
            sumBucketForRep_sound tIdx htIdx gkM gk hgk rem (x + 1) (cnt + 1)
              (sumG + gNatAt (orbId ⟨x, hx_lt⟩ v0)) cntF sumGF hx_sum' hrem' h]
        dsimp only [gMatZ, gOrbitZ]
        push_cast
        ring

private theorem checkAllRepConvolutions_sound
    (tIdx tRhs : Cert.KVTree) (tB2M tB2InvM : PTree Cert.Mat9)
    (tOrb : PTree (PTree ℕ)) (tG : PTree ℕ) (b2M : List Cert.Mat9) :
    ∀ (reps : List ℕ),
      Cert.checkAllRepConvolutions tIdx tRhs tB2M tB2InvM tOrb tG b2M reps = true →
      ∀ d < reps.length,
        ∃ (repCode gkCode cnt sumG : ℕ) (invRuM rvM : Cert.Mat9),
          reps[d]? = some repCode ∧
          ptreeLookupFast tB2InvM (repCode &&& 127) = some invRuM ∧
          ptreeLookupFast tB2M (repCode >>> 7) = some rvM ∧
          Cert.mulMat9ToCode invRuM rvM = some gkCode ∧
          Cert.sumBucketForRep tIdx tOrb tG (unpackMat9Total gkCode) 0 b2M 0 0 =
            some (cnt, sumG) ∧
          sumG + 250000 =
            (match Cert.kvLookup tRhs gkCode with | none => 250000 | some r => r) +
              cnt * 60000
  | [], _, _, hd => by simp at hd
  | repCode :: rest, h, d, hd => by
    rw [Cert.checkAllRepConvolutions.eq_2] at h
    rw [nat_land_eq, nat_shiftRight_eq] at h
    rcases h1 : ptreeLookupFast tB2InvM (repCode &&& 127) with _ | invRuM
    · rw [h1] at h; exact absurd h Bool.false_ne_true
    · rcases h2 : ptreeLookupFast tB2M (repCode >>> 7) with _ | rvM
      · rw [h1, h2] at h; exact absurd h Bool.false_ne_true
      · rw [h1, h2] at h
        replace h :
          (match Cert.mulMat9ToCode invRuM rvM with
           | none => false
           | some gkCode =>
             match Cert.unpackMat9Opt gkCode with
             | none => false
             | some gkM =>
               let rhsS := match Cert.kvLookup tRhs gkCode with
                 | none => nat_lit 250000
                 | some r => r
               match Cert.sumBucketForRep tIdx tOrb tG gkM 0 b2M 0 0 with
               | none => false
               | some (cnt, sumG) =>
                 forceNatK false (Nat.add sumG (nat_lit 250000)) fun lhs =>
                 forceNatK false (Nat.add rhsS (Nat.mul cnt (nat_lit 60000))) fun rhs =>
                   Bool.casesOn (Nat.beq lhs rhs) false
                     (Cert.checkAllRepConvolutions tIdx tRhs tB2M tB2InvM tOrb tG b2M rest)) =
            true := h
        rcases hmul : Cert.mulMat9ToCode invRuM rvM with _ | gkCode
        · rw [hmul] at h; exact absurd h Bool.false_ne_true
        · rw [hmul] at h
          replace h :
            (match Cert.unpackMat9Opt gkCode with
             | none => false
             | some gkM =>
               let rhsS := match Cert.kvLookup tRhs gkCode with
                 | none => nat_lit 250000
                 | some r => r
               match Cert.sumBucketForRep tIdx tOrb tG gkM 0 b2M 0 0 with
               | none => false
               | some (cnt, sumG) =>
                 forceNatK false (Nat.add sumG (nat_lit 250000)) fun lhs =>
                 forceNatK false (Nat.add rhsS (Nat.mul cnt (nat_lit 60000))) fun rhs =>
                   Bool.casesOn (Nat.beq lhs rhs) false
                     (Cert.checkAllRepConvolutions tIdx tRhs tB2M tB2InvM tOrb tG b2M rest)) =
              true := h
          rw [unpackMat9Opt_eq gkCode] at h
          replace h :
            (let rhsS := match Cert.kvLookup tRhs gkCode with
               | none => nat_lit 250000
               | some r => r
             match Cert.sumBucketForRep tIdx tOrb tG (unpackMat9Total gkCode) 0 b2M 0 0 with
             | none => false
             | some (cnt, sumG) =>
               forceNatK false (Nat.add sumG (nat_lit 250000)) fun lhs =>
               forceNatK false (Nat.add rhsS (Nat.mul cnt (nat_lit 60000))) fun rhs =>
                 Bool.casesOn (Nat.beq lhs rhs) false
                   (Cert.checkAllRepConvolutions tIdx tRhs tB2M tB2InvM tOrb tG b2M rest)) =
              true := h
          rcases hbucket : Cert.sumBucketForRep tIdx tOrb tG
              (unpackMat9Total gkCode) 0 b2M 0 0 with _ | ⟨cnt, sumG⟩
          · rw [hbucket] at h; exact absurd h Bool.false_ne_true
          · rw [hbucket] at h
            replace h :
              (forceNatK false (Nat.add sumG (nat_lit 250000)) fun lhs =>
               forceNatK false (Nat.add
                 (match Cert.kvLookup tRhs gkCode with | none => nat_lit 250000 | some r => r)
                 (Nat.mul cnt (nat_lit 60000))) fun rhs =>
                 Bool.casesOn (Nat.beq lhs rhs) false
                   (Cert.checkAllRepConvolutions tIdx tRhs tB2M tB2InvM tOrb tG b2M rest)) =
                true := h
            rcases forceNatK_beq_true h with ⟨heq0, hrest⟩
            cases d with
            | zero =>
              refine ⟨repCode, gkCode, cnt, sumG, invRuM, rvM, rfl, h1, h2, hmul, hbucket, ?_⟩
              simpa only [nat_add_eq, nat_mul_eq] using heq0
            | succ d' =>
              simp only [List.length_cons] at hd
              exact checkAllRepConvolutions_sound tIdx tRhs tB2M tB2InvM tOrb tG b2M
                rest hrest d' (by omega)

theorem gramCoeffZ_rep (k : Fin 209) :
    gramCoeffZ ((b2SL3 (repU k))⁻¹ * b2SL3 (repV k)) =
      lapSqCoeffZ ((b2SL3 (repU k))⁻¹ * b2SL3 (repV k)) := by
  rcases convolution_unpacked with ⟨tIdx, tRhs, htIdx, htRhs, _, hcRhs, hcAll⟩
  have hrep := repUV_spec k
  rcases checkAllRepConvolutions_sound tIdx tRhs tB2MCert tB2InvMCert tOrbCert tGCert
      (Cert.b2Packed.map unpackMat9Total) Cert.orbitRepsPacked hcAll k.val
      (by rw [orbitRepsPacked_length]; exact k.isLt) with
    ⟨repCode, gkCode, cnt, sumG, invRuM, rvM, hrc, h1, h2, hmul, hbucket, heqNat⟩
  rw [orbitRepsPacked_getElem? k] at hrc
  have hrc_eq := (Option.some.inj hrc).symm; subst hrc_eq
  rw [← hrep.2.2.1, tB2InvMCert_lookup (repU k)] at h1
  rw [← hrep.2.2.2.1, tB2MCert_lookup (repV k)] at h2
  have h1_eq := (Option.some.inj h1).symm; subst h1_eq
  have h2_eq := (Option.some.inj h2).symm; subst h2_eq
  rcases mulMat9ToCode_sound hmul with ⟨hwfGk, hdecGk⟩
  rw [decodeMat9_unpackMat9Total, decodeMat9_unpackMat9Total,
      (b2InvCodeAt_spec (repU k)).2, (b2CodeAt_spec (repV k)).2] at hdecGk
  let gk := (b2SL3 (repU k))⁻¹ * b2SL3 (repV k)
  have hdecSL3 : decodeMat gkCode = (gk : Matrix (Fin 3) (Fin 3) ℤ) := hdecGk
  have hdec9 : decodeMat9 (unpackMat9Total gkCode) = (gk : Matrix (Fin 3) (Fin 3) ℤ) := by
    rw [decodeMat9_unpackMat9Total, hdecSL3]
  have hlenB2 : Cert.b2Packed.length = 121 := b2Structure_unpacked.1
  have hrem0 : ∀ (d : ℕ) (hd : d < Cert.b2Packed.length),
      Cert.b2Packed[d]'hd = b2CodeAt ⟨0 + d, by omega⟩ := by
    intro d hd
    have hlt : d < 121 := by omega
    have hg := b2Packed_getElem? ⟨d, hlt⟩
    rw [List.getElem?_eq_getElem hd] at hg
    have h0 := Option.some.inj hg
    convert h0 using 2
    simp
  have hsumZ := sumBucketForRep_sound tIdx htIdx (unpackMat9Total gkCode) gk hdec9
    Cert.b2Packed 0 0 0 cnt sumG (by omega) hrem0 hbucket
  have hsum_gram :
      (∑ d : Fin Cert.b2Packed.length, bucketRowSum gk ⟨0 + d.val, by omega⟩) =
        gramCoeffZ gk := by
    change (∑ d : Fin Cert.b2Packed.length, bucketRowSum gk ⟨0 + d.val, by omega⟩) =
      ∑ u : Fin 121, bucketRowSum gk u
    refine Finset.sum_bij
      (fun (d : Fin Cert.b2Packed.length) _ => (⟨d.val, by omega⟩ : Fin 121))
      (fun _ _ => Finset.mem_univ _)
      (fun d₁ _ d₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun u _ => ⟨⟨u.val, by omega⟩, Finset.mem_univ _, rfl⟩)
      (fun d _ => congrArg (bucketRowSum gk) (Fin.ext (Nat.zero_add d.val)))
  rw [hsum_gram] at hsumZ
  simp only [Nat.cast_zero, mul_zero, sub_self, zero_add] at hsumZ
  let rhsNat : ℕ := match Cert.kvLookup tRhs gkCode with | none => 250000 | some r => r
  have hrhsZ : (rhsNat : ℤ) - 250000 = lapSqCoeffZ gk :=
    b2RhsTree_lookup_spec tIdx tRhs htIdx htRhs hcRhs hwfGk hdecSL3
  have heqNat' : sumG + 250000 = rhsNat + cnt * 60000 := heqNat
  have heqZ : (sumG : ℤ) + 250000 = (rhsNat : ℤ) + (cnt : ℤ) * 60000 := by
    exact_mod_cast heqNat'
  change gramCoeffZ gk = lapSqCoeffZ gk
  linarith

/-! ### `<autSL3, inv>`-Invariance of `gramCoeffZ` and `lapSqCoeffZ` and Full Group-Ring Equality -/

@[simp]
private theorem autPermEquiv_apply (a : Fin 4) (u : Fin 121) :
    autPermEquiv a u = autPerm a u := rfl

@[simp]
private theorem autPerm13Equiv_apply (a : Fin 4) (i : Fin 13) :
    autPerm13Equiv a i = autPerm13 a i := rfl

theorem gramCoeffZ_autSL3 (a : Fin 4) (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    gramCoeffZ (autSL3 a g) = gramCoeffZ g := by
  unfold gramCoeffZ
  rw [← Equiv.sum_comp (autPermEquiv a)]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Equiv.sum_comp (autPermEquiv a)]
  apply Finset.sum_congr rfl
  intro v _
  simp only [autPermEquiv_apply, gMatZ_autPerm a u v]
  apply ite_congr_cond
  rw [← autSL3_b2SL3 a u, ← autSL3_b2SL3 a v, ← map_inv, ← map_mul]
  exact (autSL3_bijective a).1.eq_iff

theorem gramCoeffZ_inv (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    gramCoeffZ g⁻¹ = gramCoeffZ g := by
  unfold gramCoeffZ
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [gMatZ_symm v u]
  apply ite_congr_cond
  constructor
  · intro h
    have h1 := congrArg Inv.inv h
    simpa [mul_inv_rev, inv_inv] using h1
  · intro h
    rw [← h, mul_inv_rev, inv_inv]

theorem lapSqCoeffZ_autSL3 (a : Fin 4) (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    lapSqCoeffZ (autSL3 a g) = lapSqCoeffZ g := by
  have hl1 : lap1CoeffZ (autSL3 a g) = lap1CoeffZ g := by
    unfold lap1CoeffZ
    rw [← Equiv.sum_comp (autPerm13Equiv a)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [autPerm13Equiv_apply, lapCoeffZ_autPerm13 a i]
    apply ite_congr_cond
    rw [← autSL3_b1Gen a i]
    exact (autSL3_bijective a).1.eq_iff
  have hl2 : lap2CoeffZ (autSL3 a g) = lap2CoeffZ g := by
    unfold lap2CoeffZ
    rw [← Equiv.sum_comp (autPerm13Equiv a)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp (autPerm13Equiv a)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [autPerm13Equiv_apply, lapCoeffZ_autPerm13 a i, lapCoeffZ_autPerm13 a j]
    apply ite_congr_cond
    rw [← autSL3_b1Gen a i, ← autSL3_b1Gen a j, ← map_mul]
    exact (autSL3_bijective a).1.eq_iff
  simp only [lapSqCoeffZ, hl1, hl2]

theorem lapCoeffZ_b1InvFin (i : Fin 13) :
    lapCoeffZ (b1InvFin i) = lapCoeffZ i := by
  unfold lapCoeffZ
  by_cases h0 : i.val = 0
  · simp [h0, (b1InvFin_zero_iff i).mpr h0]
  · have h1 : (b1InvFin i).val ≠ 0 := fun hh => h0 ((b1InvFin_zero_iff i).mp hh)
    simp [h0, h1]

theorem lapSqCoeffZ_inv (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    lapSqCoeffZ g⁻¹ = lapSqCoeffZ g := by
  let invEquiv : Fin 13 ≃ Fin 13 := Equiv.ofBijective b1InvFin b1InvFin_bijective
  have hinv_apply : ∀ i : Fin 13, invEquiv i = b1InvFin i := fun _ => rfl
  have hl1 : lap1CoeffZ g⁻¹ = lap1CoeffZ g := by
    unfold lap1CoeffZ
    rw [← Equiv.sum_comp invEquiv]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hinv_apply, lapCoeffZ_b1InvFin i]
    apply ite_congr_cond
    rw [← b1Gen_inv i]
    exact inv_inj
  have hl2 : lap2CoeffZ g⁻¹ = lap2CoeffZ g := by
    unfold lap2CoeffZ
    rw [Finset.sum_comm, ← Equiv.sum_comp invEquiv]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp invEquiv]
    apply Finset.sum_congr rfl
    intro j _
    simp only [hinv_apply, lapCoeffZ_b1InvFin j, lapCoeffZ_b1InvFin i,
      mul_comm (lapCoeffZ j) (lapCoeffZ i)]
    apply ite_congr_cond
    rw [← b1Gen_inv j, ← b1Gen_inv i, ← mul_inv_rev]
    exact inv_inj
  simp only [lapSqCoeffZ, hl1, hl2]

theorem gramCoeffZ_eq_lapSqCoeffZ_on_pairs :
    ∀ u v : Fin 121,
      gramCoeffZ ((b2SL3 u)⁻¹ * b2SL3 v) = lapSqCoeffZ ((b2SL3 u)⁻¹ * b2SL3 v) := by
  apply orb_induction (fun u v =>
    gramCoeffZ ((b2SL3 u)⁻¹ * b2SL3 v) = lapSqCoeffZ ((b2SL3 u)⁻¹ * b2SL3 v))
  · intro k; exact gramCoeffZ_rep k
  · intro a u v ih
    have haut : (b2SL3 (autPerm a u))⁻¹ * b2SL3 (autPerm a v) =
        autSL3 a ((b2SL3 u)⁻¹ * b2SL3 v) := by
      rw [map_mul, map_inv, autSL3_b2SL3, autSL3_b2SL3]
    rw [haut, gramCoeffZ_autSL3, lapSqCoeffZ_autSL3] at ih
    exact ih
  · intro u v ih
    have hinv : (b2SL3 v)⁻¹ * b2SL3 u = ((b2SL3 u)⁻¹ * b2SL3 v)⁻¹ := by
      rw [mul_inv_rev, inv_inv]
    rw [hinv, gramCoeffZ_inv, lapSqCoeffZ_inv] at ih
    exact ih

/-- Pointwise integer group-ring identity `(B₂ᵀ G_ℤ B₂)_g = (8192 Δ² - 1024 Δ)_g` for all
`g ∈ SL₃(ℤ)`. -/
theorem gramCoeffZ_eq_lapSqCoeffZ (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    gramCoeffZ g = lapSqCoeffZ g := by
  by_cases hex : ∃ p : Fin 121 × Fin 121, (b2SL3 p.1)⁻¹ * b2SL3 p.2 = g
  · rcases hex with ⟨⟨u, v⟩, rfl⟩
    exact gramCoeffZ_eq_lapSqCoeffZ_on_pairs u v
  · have hex' : ∀ u v : Fin 121, (b2SL3 u)⁻¹ * b2SL3 v ≠ g :=
      fun u v h => hex ⟨(u, v), h⟩
    have hg0 : gramCoeffZ g = 0 := by
      unfold gramCoeffZ
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v _
      simp [hex' u v]
    have hnotB2 : ∀ v : Fin 121, b2SL3 v ≠ g := by
      intro v hv
      apply hex' 0 v
      rw [b2SL3_zero, inv_one, one_mul, hv]
    rw [hg0, lapSqCoeffZ_eq_zero_of_not_mem_b2 hnotB2]

private theorem groupRing_eval_eq_of_coeff_eq {G : Type} [Group G] [DecidableEq G] {n m : ℕ}
    (b2 : Fin n → G) (h0 : ∃ u0 : Fin n, b2 u0 = 1)
    (b1 : Fin m → G) (hb1 : ∀ i : Fin m, ∃ u : Fin n, b2 u = b1 i)
    (hb1sq : ∀ i j : Fin m, ∃ u : Fin n, b2 u = b1 i * b1 j)
    (gMat : Fin n → Fin n → ℤ) (c : Fin m → ℤ)
    (hpt : ∀ g : G,
      (∑ u : Fin n, ∑ v : Fin n, if (b2 u)⁻¹ * b2 v = g then gMat u v else 0) =
      8192 * (∑ i : Fin m, ∑ j : Fin m, if b1 i * b1 j = g then c i * c j else 0) -
      1024 * (∑ i : Fin m, if b1 i = g then c i else 0))
    (F : G → ℝ) :
    (∑ u : Fin n, ∑ v : Fin n, (gMat u v : ℝ) * F ((b2 u)⁻¹ * b2 v)) =
      8192 * (∑ i : Fin m, ∑ j : Fin m, (c i : ℝ) * (c j : ℝ) * F (b1 i * b1 j)) -
      1024 * (∑ i : Fin m, (c i : ℝ) * F (b1 i)) := by
  let S : Finset G :=
    Finset.univ.biUnion (fun u : Fin n => Finset.univ.image (fun v : Fin n => (b2 u)⁻¹ * b2 v))
  have hmem_pair : ∀ u v : Fin n, (b2 u)⁻¹ * b2 v ∈ S :=
    fun u v => Finset.mem_biUnion.mpr
      ⟨u, Finset.mem_univ u, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  rcases h0 with ⟨u0, hu0⟩
  have hmem_b2 : ∀ u : Fin n, b2 u ∈ S := by
    intro u
    have hp := hmem_pair u0 u
    rw [hu0, inv_one, one_mul] at hp
    exact hp
  have hmem_b1 : ∀ i : Fin m, b1 i ∈ S := by
    intro i
    rcases hb1 i with ⟨u, hu⟩
    rw [← hu]; exact hmem_b2 u
  have hmem_b1sq : ∀ i j : Fin m, b1 i * b1 j ∈ S := by
    intro i j
    rcases hb1sq i j with ⟨u, hu⟩
    rw [← hu]; exact hmem_b2 u
  have hgram :
      (∑ g ∈ S, ((∑ u : Fin n, ∑ v : Fin n,
          if (b2 u)⁻¹ * b2 v = g then gMat u v else 0 : ℤ) : ℝ) * F g) =
      ∑ u : Fin n, ∑ v : Fin n, (gMat u v : ℝ) * F ((b2 u)⁻¹ * b2 v) := by
    have hexp : ∀ g ∈ S,
        ((∑ u : Fin n, ∑ v : Fin n,
            if (b2 u)⁻¹ * b2 v = g then gMat u v else 0 : ℤ) : ℝ) * F g =
        ∑ u : Fin n, ∑ v : Fin n,
          if (b2 u)⁻¹ * b2 v = g then (gMat u v : ℝ) * F g else 0 := by
      intro g _
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro v _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    have hp := hmem_pair u v
    simp only [Finset.sum_ite_eq, hp, ↓reduceIte]
  have hlap1 :
      (∑ g ∈ S, ((∑ i : Fin m, if b1 i = g then c i else 0 : ℤ) : ℝ) * F g) =
      ∑ i : Fin m, (c i : ℝ) * F (b1 i) := by
    have hexp : ∀ g ∈ S,
        ((∑ i : Fin m, if b1 i = g then c i else 0 : ℤ) : ℝ) * F g =
        ∑ i : Fin m, if b1 i = g then (c i : ℝ) * F g else 0 := by
      intro g _
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    have hp := hmem_b1 i
    simp only [Finset.sum_ite_eq, hp, ↓reduceIte]
  have hlap2 :
      (∑ g ∈ S, ((∑ i : Fin m, ∑ j : Fin m,
          if b1 i * b1 j = g then c i * c j else 0 : ℤ) : ℝ) * F g) =
      ∑ i : Fin m, ∑ j : Fin m, (c i : ℝ) * (c j : ℝ) * F (b1 i * b1 j) := by
    have hexp : ∀ g ∈ S,
        ((∑ i : Fin m, ∑ j : Fin m,
            if b1 i * b1 j = g then c i * c j else 0 : ℤ) : ℝ) * F g =
        ∑ i : Fin m, ∑ j : Fin m,
          if b1 i * b1 j = g then (c i : ℝ) * (c j : ℝ) * F g else 0 := by
      intro g _
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    have hp := hmem_b1sq i j
    simp only [Finset.sum_ite_eq, hp, ↓reduceIte]
  rw [← hgram, ← hlap2, ← hlap1]
  have hptR : ∀ g ∈ S,
      ((∑ u : Fin n, ∑ v : Fin n,
          if (b2 u)⁻¹ * b2 v = g then gMat u v else 0 : ℤ) : ℝ) * F g =
      8192 * (((∑ i : Fin m, ∑ j : Fin m,
          if b1 i * b1 j = g then c i * c j else 0 : ℤ) : ℝ) * F g) -
      1024 * (((∑ i : Fin m, if b1 i = g then c i else 0 : ℤ) : ℝ) * F g) := by
    intro g _
    rw [hpt g]
    push_cast
    ring
  rw [Finset.sum_congr rfl hptR, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Evaluation of the exact `SL₃(ℤ)` Kazhdan group-ring SOS identity `8192 Δ² - 1024 Δ = B₂ᵀ G_ℤ B₂`
against any real-valued test function `F : SL₃(ℤ) → ℝ`. -/
theorem kazhdan_groupRing_eval_eq (F : Matrix.SpecialLinearGroup (Fin 3) ℤ → ℝ) :
    (∑ u : Fin 121, ∑ v : Fin 121, (gMatZ u v : ℝ) * F ((b2SL3 u)⁻¹ * b2SL3 v)) =
      8192 * (∑ i : Fin 13, ∑ j : Fin 13, lapCoeff i * lapCoeff j * F (b1Gen i * b1Gen j)) -
      1024 * (∑ i : Fin 13, lapCoeff i * F (b1Gen i)) := by
  have h := groupRing_eval_eq_of_coeff_eq
    b2SL3 ⟨0, b2SL3_zero⟩
    b1Gen (fun i => ⟨⟨i.val, by omega⟩, b2SL3_prefix_b1Gen i⟩)
    b1_mul_b1_in_b2
    gMatZ lapCoeffZ
    (fun g => gramCoeffZ_eq_lapSqCoeffZ g)
    F
  simp_rw [cast_lapCoeffZ] at h
  exact h

end TruthMines.Core.GroupTheory.SL3Kazhdan
