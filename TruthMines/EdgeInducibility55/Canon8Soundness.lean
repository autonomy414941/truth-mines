module

public import TruthMines.EdgeInducibility55.PTree

/-!
# Inductive `4 → 5 → 6 → 7 → 8` Pure-Kernel Graph Canonization Soundness

Verifies that every 8-vertex simple graph `H : SimpleGraph (Fin 8)` (or its complement `Hᶜ`) is
isomorphic to one of the `6,178` certified canonical 8-vertex orbit graphs `orb8[0..6177]` via a
5-stage inductive 1-vertex extension certificate (`64 + 176 + 1,088 + 9,984 + 66,816 = 78,128`
leaves total, zero runtime search).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.EdgeInducibility55

/-! ## 1. Binary Bit-List Encoding `encodeBits` -/

/-- Pack `B` Boolean values `pred 0, ..., pred (B - 1)` into a natural number `< 2 ^ B`. -/
def encodeBits (pred : Nat → Bool) : Nat → Nat
  | 0 => 0
  | B + 1 => encodeBits pred B + (if pred B then 2 ^ B else 0)

theorem encodeBits_lt (pred : Nat → Bool) : ∀ (B : Nat), encodeBits pred B < 2 ^ B
  | 0 => by simp [encodeBits]
  | B + 1 => by
    have ih := encodeBits_lt pred B
    have hpow : 2 ^ (B + 1) = 2 ^ B + 2 ^ B := by ring
    unfold encodeBits
    split_ifs <;> omega

theorem maskHasBit_add_mul_two_pow_of_lt (a c B idx : Nat) (hidx : idx < B) :
    maskHasBit (a + c * 2 ^ B) idx = maskHasBit a idx := by
  unfold maskHasBit
  have hsplit : B = (B - 1 - idx) + 1 + idx := by omega
  have hmul : c * 2 ^ B = (2 * (c * 2 ^ (B - 1 - idx))) * 2 ^ idx := by
    conv_lhs => rw [hsplit]
    rw [Nat.pow_add, Nat.pow_succ]
    ring
  have hpos : 0 < 2 ^ idx := Nat.two_pow_pos idx
  rw [hmul, Nat.add_mul_div_right _ _ hpos]
  have hmod : (a / 2 ^ idx + 2 * (c * 2 ^ (B - 1 - idx))) % 2 = (a / 2 ^ idx) % 2 := by omega
  rw [hmod]

theorem maskHasBit_add_mul_two_pow_ge (a c B k : Nat) (ha : a < 2 ^ B) :
    maskHasBit (a + c * 2 ^ B) (B + k) = maskHasBit c k := by
  unfold maskHasBit
  have hposB : 0 < 2 ^ B := Nat.two_pow_pos B
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hposB,
    Nat.div_eq_of_lt ha, Nat.zero_add]

theorem maskHasBit_encodeBits (pred : Nat → Bool) :
    ∀ (B idx : Nat), idx < B → maskHasBit (encodeBits pred B) idx = pred idx
  | 0, _, h => by omega
  | B + 1, idx, h => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
    · unfold encodeBits
      cases hp : pred B
      · dsimp
        exact maskHasBit_encodeBits pred B idx hlt
      · dsimp
        have h1 : encodeBits pred B + 2 ^ B = encodeBits pred B + 1 * 2 ^ B := by ring
        rw [h1, maskHasBit_add_mul_two_pow_of_lt _ _ _ _ hlt]
        exact maskHasBit_encodeBits pred B idx hlt
    · unfold encodeBits
      have hltB := encodeBits_lt pred idx
      cases hp : pred idx
      · dsimp
        unfold maskHasBit
        rw [Nat.div_eq_of_lt hltB]
        rfl
      · dsimp
        have h1 : encodeBits pred idx + 2 ^ idx = encodeBits pred idx + 1 * 2 ^ idx := by ring
        have h2 := maskHasBit_add_mul_two_pow_ge (encodeBits pred idx) 1 idx 0 hltB
        rw [Nat.add_zero] at h2
        rw [h1, h2]
        rfl

/-! ## 2. Base Case `r = 4` and 1-Vertex Inductive Extension `r → r + 1` -/

private def pair4Endpoints : Nat → Fin 4 × Fin 4
  | 0 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 1 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 2 => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | 3 => (⟨0, by decide⟩, ⟨3, by decide⟩)
  | 4 => (⟨1, by decide⟩, ⟨3, by decide⟩)
  | _ => (⟨2, by decide⟩, ⟨3, by decide⟩)

private lemma pair4Endpoints_bitIdx :
    ∀ u v : Fin 4, u < v →
      pairBitIdx u.val v.val < 6 ∧
      pair4Endpoints (pairBitIdx u.val v.val) = (u, v) := by
  decide

/-- Every 4-vertex simple graph equals `maskGraph 4 m` for some `m < 64`. -/
theorem exists_mask4 (H : SimpleGraph (Fin 4)) :
    ∃ m < 64, H = maskGraph 4 m := by
  classical
  let pred (k : Nat) : Bool :=
    let p := pair4Endpoints k
    decide (H.Adj p.1 p.2)
  refine ⟨encodeBits pred 6, encodeBits_lt pred 6, ?_⟩
  ext u v
  change H.Adj u v ↔ maskAdj (encodeBits pred 6) u.val v.val = true
  by_cases huv : u = v
  · subst huv; simp [maskAdj_irrefl]
  · wlog hlt : u < v generalizing u v
    · have hvu : v < u := by omega
      rw [H.adj_comm, maskAdj_symm]
      exact this v u (Ne.symm huv) hvu
    obtain ⟨hb_lt, hb_ep⟩ := pair4Endpoints_bitIdx u v hlt
    have hval_ne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    unfold maskAdj
    rw [beq_false_of_ne hval_ne, Bool.not_false, Bool.true_and,
      maskHasBit_encodeBits pred 6 _ hb_lt]
    dsimp [pred]
    rw [hb_ep]
    simp

/-- Restriction of a graph on `Fin (r + 1)` to its first `r` vertices `Fin.castSucc`. -/
def restrictFinGraph {r : Nat} (H : SimpleGraph (Fin (r + 1))) : SimpleGraph (Fin r) where
  Adj u v := H.Adj u.castSucc v.castSucc
  symm := ⟨fun _ _ h => (H.adj_comm _ _).mp h⟩
  loopless := ⟨fun u h => H.loopless.irrefl u.castSucc h⟩

/-- Extend a permutation of `Fin r` to `Fin (r + 1)` by fixing `Fin.last r`. -/
def extendPermFin {r : Nat} (φ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r + 1)) where
  toFun := Fin.lastCases (Fin.last r) (fun i => (φ i).castSucc)
  invFun := Fin.lastCases (Fin.last r) (fun i => (φ.symm i).castSucc)
  left_inv x := Fin.lastCases (by simp) (fun i => by simp) x
  right_inv x := Fin.lastCases (by simp) (fun i => by simp) x

@[simp]
theorem extendPermFin_last {r : Nat} (φ : Equiv.Perm (Fin r)) :
    extendPermFin φ (Fin.last r) = Fin.last r := by
  change Fin.lastCases (Fin.last r) (fun i => (φ i).castSucc) (Fin.last r) = Fin.last r
  simp

@[simp]
theorem extendPermFin_castSucc {r : Nat} (φ : Equiv.Perm (Fin r)) (i : Fin r) :
    extendPermFin φ i.castSucc = (φ i).castSucc := by
  change Fin.lastCases (Fin.last r) (fun j => (φ j).castSucc) i.castSucc = (φ i).castSucc
  simp

/-- **1-Vertex Extension Lemma**: if `maskGraph r baseMask ≃g restrictFinGraph H` with
`baseMask < 2 ^ (r * (r - 1) / 2)`, then
`maskGraph (r + 1) (baseMask + e * 2 ^ (r * (r - 1) / 2)) ≃g H` for some `e < 2 ^ r`. -/
theorem exists_ext_iso {r baseMask : Nat} (hbase : baseMask < 2 ^ (r * (r - 1) / 2))
    (H : SimpleGraph (Fin (r + 1)))
    (hiso : Nonempty (maskGraph r baseMask ≃g restrictFinGraph H)) :
    ∃ e < 2 ^ r,
      Nonempty (maskGraph (r + 1) (baseMask + e * 2 ^ (r * (r - 1) / 2)) ≃g H) := by
  classical
  rcases hiso with ⟨φ⟩
  let B := r * (r - 1) / 2
  let pred (i : Nat) : Bool :=
    if hi : i < r then decide (H.Adj (φ ⟨i, hi⟩).castSucc (Fin.last r)) else false
  let e := encodeBits pred r
  refine ⟨e, encodeBits_lt pred r, ⟨{ toEquiv := extendPermFin φ.toEquiv, map_rel_iff' := ?_ }⟩⟩
  intro u v
  change H.Adj (extendPermFin φ.toEquiv u) (extendPermFin φ.toEquiv v) ↔
    (maskGraph (r + 1) (baseMask + e * 2 ^ B)).Adj u v
  refine Fin.lastCases ?_ (fun i => ?_) u
  · refine Fin.lastCases ?_ (fun j => ?_) v
    · rw [extendPermFin_last]
      simp [maskGraph]
    · rw [extendPermFin_last, extendPermFin_castSucc]
      change H.Adj (Fin.last r) (φ j).castSucc ↔
        maskAdj (baseMask + e * 2 ^ B) r j.val = true
      rw [H.adj_comm, maskAdj_symm]
      have hne : j.val ≠ r := Nat.ne_of_lt j.isLt
      unfold maskAdj
      rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and, pairBitIdx_of_lt j.isLt]
      change _ ↔ maskHasBit (baseMask + e * 2 ^ B) (B + j.val) = true
      rw [maskHasBit_add_mul_two_pow_ge baseMask e B j.val hbase,
        maskHasBit_encodeBits pred r j.val j.isLt]
      dsimp only [pred]
      rw [dite_eq_left_of_eq_true (eq_true j.isLt)]
      simp
  · refine Fin.lastCases ?_ (fun j => ?_) v
    · rw [extendPermFin_castSucc, extendPermFin_last]
      change H.Adj (φ i).castSucc (Fin.last r) ↔
        maskAdj (baseMask + e * 2 ^ B) i.val r = true
      have hne : i.val ≠ r := Nat.ne_of_lt i.isLt
      unfold maskAdj
      rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and, pairBitIdx_of_lt i.isLt]
      change _ ↔ maskHasBit (baseMask + e * 2 ^ B) (B + i.val) = true
      rw [maskHasBit_add_mul_two_pow_ge baseMask e B i.val hbase,
        maskHasBit_encodeBits pred r i.val i.isLt]
      dsimp only [pred]
      rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
      simp
    · rw [extendPermFin_castSucc, extendPermFin_castSucc]
      change (restrictFinGraph H).Adj (φ i) (φ j) ↔ _
      rw [φ.map_rel_iff]
      change maskAdj baseMask i.val j.val = true ↔
        maskAdj (baseMask + e * 2 ^ B) i.val j.val = true
      by_cases hij : i = j
      · subst hij; simp [maskAdj_irrefl]
      · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hlt : pairBitIdx i.val j.val < B := pairBitIdx_lt i.isLt j.isLt hval
        unfold maskAdj
        rw [maskHasBit_add_mul_two_pow_of_lt baseMask e B _ hlt]

/-! ## 3. Octal Permutation Witnesses `checkPermIso` -/

/-- Extract octal digit `i` (`0 ≤ digit < 8`) from a packed permutation word `pCode`. -/
def permDigit (pCode i : Nat) : Nat :=
  (pCode / 8 ^ i) % 8

/-- Check that `pCode` encodes a bijection on `Fin r` mapping `maskGraph r dstMask`
isomorphically onto `maskGraph r srcMask`. -/
def checkPermIso (r srcMask dstMask pCode : Nat) : Bool :=
  (List.range r).all (fun x => decide (permDigit pCode x < r)) &&
  (List.range r).all (fun y => (List.range r).any (fun x => permDigit pCode x == y)) &&
  (List.range r).all (fun j =>
    (List.range j).all (fun i =>
      maskHasBit dstMask (j * (j - 1) / 2 + i) ==
        maskAdj srcMask (permDigit pCode i) (permDigit pCode j)))

theorem checkPermIso_sound {r srcMask dstMask pCode : Nat}
    (h : checkPermIso r srcMask dstMask pCode = true) :
    Nonempty (maskGraph r dstMask ≃g maskGraph r srcMask) := by
  unfold checkPermIso at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨h_lt, h_surj⟩, h_adj⟩
  let f (x : Fin r) : Fin r := ⟨permDigit pCode x.val, h_lt x.val x.isLt⟩
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨x, hx_lt, hx_eq⟩ := h_surj y.val y.isLt
    exact ⟨⟨x, hx_lt⟩, Fin.ext hx_eq⟩
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, rfl⟩
  let e := Equiv.ofBijective f hf_bij
  have hrel : ∀ u v : Fin r,
      maskAdj srcMask (permDigit pCode u.val) (permDigit pCode v.val) =
      maskAdj dstMask u.val v.val := by
    intro u v
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · have hval_ne : u.val ≠ v.val := Nat.ne_of_lt hlt
      have hbit := h_adj v.val v.isLt u.val hlt
      unfold maskAdj
      rw [beq_false_of_ne hval_ne, Bool.not_false, Bool.true_and, pairBitIdx_of_lt hlt, hbit]
      unfold maskAdj
      rfl
    · have h_eq : permDigit pCode u.val = permDigit pCode u.val := rfl
      simp [maskAdj_irrefl]
    · have hval_ne : v.val ≠ u.val := Nat.ne_of_lt hgt
      have hbit := h_adj u.val u.isLt v.val hgt
      rw [maskAdj_symm srcMask, maskAdj_symm dstMask]
      unfold maskAdj
      rw [beq_false_of_ne hval_ne, Bool.not_false, Bool.true_and, pairBitIdx_of_lt hgt, hbit]
      unfold maskAdj
      rfl
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  change maskAdj srcMask (permDigit pCode u.val) (permDigit pCode v.val) = true ↔
    maskAdj dstMask u.val v.val = true
  rw [hrel u v]

/-! ## 4. Full 5-Stage `4 → 5 → 6 → 7 → 8` Canonization Certificate -/

/-- Bundled pure-kernel 1-vertex extension tables reducing all 8-vertex graphs modulo
complement and isomorphism to the `6,178` canonical 8-graph orbits. -/
structure Canon8Cert where
  g4    : PTree Nat  -- 11 canonical 4-graph masks (depth 4)
  g5    : PTree Nat  -- 34 canonical 5-graph masks (depth 6)
  g6    : PTree Nat  -- 156 canonical 6-graph masks (depth 8)
  orb7  : PTree Nat  -- 522 canonical 7-graph complement-orbit masks (depth 10)
  orb8  : PTree Nat  -- 6,178 canonical 8-graph complement-orbit masks (depth 13)
  wit4  : PTree Nat  -- 64 witnesses (depth 6)
  wit5  : PTree Nat  -- 176 = 11 * 16 witnesses (depth 8)
  wit6  : PTree Nat  -- 1,088 = 34 * 32 witnesses (depth 11)
  wit7  : PTree Nat  -- 9,984 = 156 * 64 witnesses (depth 14)
  wit8A : PTree Nat  -- 32,768 witnesses for 0..32767 of 522 * 128 = 66,816 (depth 15)
  wit8B : PTree Nat  -- 32,768 witnesses for 32768..65535 (depth 15)
  wit8C : PTree Nat  -- 1,280 witnesses for 65536..66815 (depth 11)

/-- Check one packed witness word `w` (`pCode = w % 2^24`, `flip = (w / 2^24) % 2 == 1`,
`targetIdx = w / 2^25`) with complement disabled (`allowFlip = false`) or enabled. -/
def checkWitnessEntry (r : Nat) (allowFlip : Bool) (dstCount : Nat) (dstTable : PTree Nat)
    (srcMask w : Nat) : Bool :=
  let pCode := w % 16777216
  let flip := (w / 16777216) % 2 == 1
  let dstIdx := w / 33554432
  (allowFlip || !flip) &&
  decide (dstIdx < dstCount) &&
  let effSrc := if flip then complementMask r srcMask else srcMask
  checkPermIso r effSrc (dstTable.lookup 0 dstIdx) pCode

/-- Full Boolean validation of a `Canon8Cert`. -/
def Canon8Cert.valid (C : Canon8Cert) : Bool :=
  PTree.checkBounded (fun i m => !(decide (i < 11)) || decide (m < 64)) 4 C.g4 0 1 &&
  PTree.checkBounded (fun i m => !(decide (i < 34)) || decide (m < 1024)) 6 C.g5 0 1 &&
  PTree.checkBounded (fun i m => !(decide (i < 156)) || decide (m < 32768)) 8 C.g6 0 1 &&
  PTree.checkBounded (fun i m => !(decide (i < 522)) || decide (m < 2097152)) 10 C.orb7 0 1 &&
  PTree.checkBounded (fun i m => !(decide (i < 6178)) || decide (m < 268435456)) 13 C.orb8 0 1 &&
  PTree.checkBounded (fun m4 w =>
    checkWitnessEntry 4 false 11 C.g4 m4 w) 6 C.wit4 0 1 &&
  PTree.checkBounded (fun idx w =>
    !(decide (idx < 176)) ||
    let i4 := idx / 16
    let e4 := idx % 16
    checkWitnessEntry 5 false 34 C.g5 (C.g4.lookup 0 i4 + e4 * 64) w) 8 C.wit5 0 1 &&
  PTree.checkBounded (fun idx w =>
    !(decide (idx < 1088)) ||
    let i5 := idx / 32
    let e5 := idx % 32
    checkWitnessEntry 6 false 156 C.g6 (C.g5.lookup 0 i5 + e5 * 1024) w) 11 C.wit6 0 1 &&
  PTree.checkBounded (fun idx w =>
    !(decide (idx < 9984)) ||
    let i6 := idx / 64
    let e6 := idx % 64
    checkWitnessEntry 7 true 522 C.orb7 (C.g6.lookup 0 i6 + e6 * 32768) w) 14 C.wit7 0 1 &&
  PTree.checkBounded (fun idx w =>
    let i7 := idx / 128
    let e7 := idx % 128
    checkWitnessEntry 8 true 6178 C.orb8 (C.orb7.lookup 0 i7 + e7 * 2097152) w) 15 C.wit8A 0 1 &&
  PTree.checkBounded (fun k w =>
    let idx := 32768 + k
    let i7 := idx / 128
    let e7 := idx % 128
    checkWitnessEntry 8 true 6178 C.orb8 (C.orb7.lookup 0 i7 + e7 * 2097152) w) 15 C.wit8B 0 1 &&
  PTree.checkBounded (fun k w =>
    !(decide (k < 1280)) ||
    let idx := 65536 + k
    let i7 := idx / 128
    let e7 := idx % 128
    checkWitnessEntry 8 true 6178 C.orb8 (C.orb7.lookup 0 i7 + e7 * 2097152) w) 11 C.wit8C 0 1

private lemma checkWitnessEntry_noFlip_sound {r dstCount srcMask w : Nat} {dstTable : PTree Nat}
    (h : checkWitnessEntry r false dstCount dstTable srcMask w = true) :
    ∃ dstIdx < dstCount,
      Nonempty (maskGraph r (dstTable.lookup 0 dstIdx) ≃g maskGraph r srcMask) := by
  unfold checkWitnessEntry at h
  simp only [Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ⟨⟨hflip, hlt⟩, hiso⟩
  rw [hflip] at hiso
  dsimp at hiso
  exact ⟨w / 33554432, hlt, checkPermIso_sound hiso⟩

private lemma checkWitnessEntry_flip_sound {r dstCount srcMask w : Nat} {dstTable : PTree Nat}
    (hsrc : srcMask < 2 ^ (r * (r - 1) / 2))
    (h : checkWitnessEntry r true dstCount dstTable srcMask w = true) :
    ∃ dstIdx < dstCount,
      Nonempty (maskGraph r (dstTable.lookup 0 dstIdx) ≃g maskGraph r srcMask) ∨
      Nonempty (maskGraph r (dstTable.lookup 0 dstIdx) ≃g (maskGraph r srcMask)ᶜ) := by
  unfold checkWitnessEntry at h
  simp only [Bool.true_or, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hlt, hiso⟩
  refine ⟨w / 33554432, hlt, ?_⟩
  by_cases hfl : ((w / 16777216) % 2 == 1) = true
  · rw [hfl] at hiso; dsimp at hiso
    right
    rw [← maskGraph_complementMask hsrc]
    exact checkPermIso_sound hiso
  · have hfl_f : ((w / 16777216) % 2 == 1) = false := Bool.eq_false_iff.mpr hfl
    rw [hfl_f] at hiso; dsimp at hiso
    left
    exact checkPermIso_sound hiso

private def complIsoOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    have hmap : H.Adj (e a) (e b) ↔ G.Adj a b := e.map_rel_iff
    change (e.toEquiv a ≠ e.toEquiv b ∧ ¬ H.Adj (e a) (e b)) ↔ (a ≠ b ∧ ¬ G.Adj a b)
    rw [e.toEquiv.injective.ne_iff, hmap]

private lemma restrictFinGraph_compl {r : Nat} (H : SimpleGraph (Fin (r + 1))) :
    restrictFinGraph (Hᶜ) = (restrictFinGraph H)ᶜ := by
  ext u v
  by_cases h : u = v
  · subst h; simp [restrictFinGraph]
  · have hc : u.castSucc ≠ v.castSucc := fun hc => h (Fin.castSucc_inj.mp hc)
    change (u.castSucc ≠ v.castSucc ∧ ¬ H.Adj u.castSucc v.castSucc) ↔
      (u ≠ v ∧ ¬ H.Adj u.castSucc v.castSucc)
    simp [h, hc]

/-- **Main Canonization Soundness Theorem**: if `C.valid = true`, then for every 8-vertex simple
graph `H : SimpleGraph (Fin 8)`, there exists `i < 6178` with `C.orb8.lookup 0 i < 2 ^ 28` such
that `maskGraph 8 (C.orb8.lookup 0 i)` is isomorphic to `H` or to `Hᶜ`. -/
theorem Canon8Cert.sound {C : Canon8Cert} (hvalid : C.valid = true)
    (H8 : SimpleGraph (Fin 8)) :
    ∃ i < 6178, C.orb8.lookup 0 i < 268435456 ∧
      (Nonempty (maskGraph 8 (C.orb8.lookup 0 i) ≃g H8) ∨
       Nonempty (maskGraph 8 (C.orb8.lookup 0 i) ≃g H8ᶜ)) := by
  unfold Canon8Cert.valid at hvalid
  simp only [Bool.and_eq_true] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg4, hg5⟩, hg6⟩, horb7⟩, horb8⟩, hw4⟩, hw5⟩, hw6⟩, hw7⟩, hw8A⟩, hw8B⟩, hw8C⟩
  let H7 := restrictFinGraph H8
  let H6 := restrictFinGraph H7
  let H5 := restrictFinGraph H6
  let H4 := restrictFinGraph H5
  -- Stage 4
  obtain ⟨m4, hm4, hH4_eq⟩ := exists_mask4 H4
  have hw4_k := PTree.checkBounded_sound 0
    (fun m w => checkWitnessEntry 4 false 11 C.g4 m w) 6 C.wit4 0 1 m4 hm4 hw4
  simp only [Nat.zero_add, Nat.mul_one] at hw4_k
  obtain ⟨i4, hi4, hiso4⟩ := checkWitnessEntry_noFlip_sound hw4_k
  rw [← hH4_eq] at hiso4
  have hg4_lt : C.g4.lookup 0 i4 < 64 := by
    have h := PTree.checkRange_sound 0 (fun _ m => decide (m < 64)) 4 11 C.g4 hg4 hi4 (by decide)
    exact of_decide_eq_true h
  -- Stage 5
  obtain ⟨e4, he4, hiso5_ext⟩ := exists_ext_iso hg4_lt H5 hiso4
  have hidx5_lt : i4 * 16 + e4 < 176 := by omega
  have hw5_k := PTree.checkRange_sound 0
    (fun idx w => checkWitnessEntry 5 false 34 C.g5 (C.g4.lookup 0 (idx / 16) + (idx % 16) * 64) w)
    8 176 C.wit5 hw5 hidx5_lt (by decide)
  have hdiv5 : (i4 * 16 + e4) / 16 = i4 := by omega
  have hmod5 : (i4 * 16 + e4) % 16 = e4 := by omega
  rw [hdiv5, hmod5] at hw5_k
  obtain ⟨i5, hi5, hiso5_step⟩ := checkWitnessEntry_noFlip_sound hw5_k
  have hiso5 : Nonempty (maskGraph 5 (C.g5.lookup 0 i5) ≃g H5) := by
    rcases hiso5_step with ⟨a⟩; rcases hiso5_ext with ⟨b⟩; exact ⟨a.trans b⟩
  have hg5_lt : C.g5.lookup 0 i5 < 1024 := by
    have h := PTree.checkRange_sound 0 (fun _ m => decide (m < 1024)) 6 34 C.g5 hg5 hi5 (by decide)
    exact of_decide_eq_true h
  -- Stage 6
  obtain ⟨e5, he5, hiso6_ext⟩ := exists_ext_iso hg5_lt H6 hiso5
  have hidx6_lt : i5 * 32 + e5 < 1088 := by omega
  have hw6_k := PTree.checkRange_sound 0
    (fun idx w => checkWitnessEntry 6 false 156 C.g6 (C.g5.lookup 0 (idx / 32) + (idx % 32) * 1024) w)
    11 1088 C.wit6 hw6 hidx6_lt (by decide)
  have hdiv6 : (i5 * 32 + e5) / 32 = i5 := by omega
  have hmod6 : (i5 * 32 + e5) % 32 = e5 := by omega
  rw [hdiv6, hmod6] at hw6_k
  obtain ⟨i6, hi6, hiso6_step⟩ := checkWitnessEntry_noFlip_sound hw6_k
  have hiso6 : Nonempty (maskGraph 6 (C.g6.lookup 0 i6) ≃g H6) := by
    rcases hiso6_step with ⟨a⟩; rcases hiso6_ext with ⟨b⟩; exact ⟨a.trans b⟩
  have hg6_lt : C.g6.lookup 0 i6 < 32768 := by
    have h := PTree.checkRange_sound 0 (fun _ m => decide (m < 32768)) 8 156 C.g6 hg6 hi6 (by decide)
    exact of_decide_eq_true h
  -- Stage 7 (with complement!)
  obtain ⟨e6, he6, hiso7_ext⟩ := exists_ext_iso hg6_lt H7 hiso6
  have hidx7_lt : i6 * 64 + e6 < 9984 := by omega
  have hw7_k := PTree.checkRange_sound 0
    (fun idx w => checkWitnessEntry 7 true 522 C.orb7 (C.g6.lookup 0 (idx / 64) + (idx % 64) * 32768) w)
    14 9984 C.wit7 hw7 hidx7_lt (by decide)
  have hdiv7 : (i6 * 64 + e6) / 64 = i6 := by omega
  have hmod7 : (i6 * 64 + e6) % 64 = e6 := by omega
  rw [hdiv7, hmod7] at hw7_k
  have hm7_lt : C.g6.lookup 0 i6 + e6 * 32768 < 2 ^ (7 * (7 - 1) / 2) := by
    change C.g6.lookup 0 i6 + e6 * 32768 < 2097152
    omega
  obtain ⟨i7, hi7, hiso7_step⟩ := checkWitnessEntry_flip_sound hm7_lt hw7_k
  have horb7_lt : C.orb7.lookup 0 i7 < 2097152 := by
    have h := PTree.checkRange_sound 0 (fun _ m => decide (m < 2097152)) 10 522 C.orb7 horb7 hi7 (by decide)
    exact of_decide_eq_true h
  have h7_eff : ∃ H8_eff : SimpleGraph (Fin 8),
      (H8_eff = H8 ∨ H8_eff = H8ᶜ) ∧
      Nonempty (maskGraph 7 (C.orb7.lookup 0 i7) ≃g restrictFinGraph H8_eff) := by
    rcases hiso7_ext with ⟨b⟩
    rcases hiso7_step with hL | hR
    · rcases hL with ⟨a⟩
      exact ⟨H8, Or.inl rfl, ⟨a.trans b⟩⟩
    · rcases hR with ⟨a⟩
      refine ⟨H8ᶜ, Or.inr rfl, ?_⟩
      rw [restrictFinGraph_compl]
      exact ⟨a.trans (complIsoOfIso b)⟩
  obtain ⟨H8_eff, hH8_cases, hiso7_eff⟩ := h7_eff
  -- Stage 8
  obtain ⟨e7, he7, hiso8_ext⟩ := exists_ext_iso horb7_lt H8_eff hiso7_eff
  let idx8 := i7 * 128 + e7
  have hidx8_lt : idx8 < 66816 := by dsimp [idx8]; omega
  have hdiv8 : idx8 / 128 = i7 := by dsimp [idx8]; omega
  have hmod8 : idx8 % 128 = e7 := by dsimp [idx8]; omega
  have hw8_any : ∃ w : Nat,
      checkWitnessEntry 8 true 6178 C.orb8 (C.orb7.lookup 0 i7 + e7 * 2097152) w = true := by
    by_cases hA : idx8 < 32768
    · refine ⟨C.wit8A.lookup 0 idx8, ?_⟩
      have h := PTree.checkBounded_sound 0
        (fun idx w => checkWitnessEntry 8 true 6178 C.orb8
          (C.orb7.lookup 0 (idx / 128) + (idx % 128) * 2097152) w)
        15 C.wit8A 0 1 idx8 hA hw8A
      simp only [Nat.zero_add, Nat.mul_one, hdiv8, hmod8] at h
      exact h
    · by_cases hB : idx8 < 65536
      · let k := idx8 - 32768
        have hk_lt : k < 32768 := by dsimp [k]; omega
        have hk_eq : 32768 + k = idx8 := by dsimp [k]; omega
        refine ⟨C.wit8B.lookup 0 k, ?_⟩
        have h := PTree.checkBounded_sound 0
          (fun k w =>
            let idx := 32768 + k
            checkWitnessEntry 8 true 6178 C.orb8
              (C.orb7.lookup 0 (idx / 128) + (idx % 128) * 2097152) w)
          15 C.wit8B 0 1 k hk_lt hw8B
        simp only [Nat.zero_add, Nat.mul_one, hk_eq, hdiv8, hmod8] at h
        exact h
      · let k := idx8 - 65536
        have hk_lt : k < 1280 := by dsimp [k]; omega
        have hk_eq : 65536 + k = idx8 := by dsimp [k]; omega
        refine ⟨C.wit8C.lookup 0 k, ?_⟩
        have h := PTree.checkRange_sound 0
          (fun k w =>
            let idx := 65536 + k
            checkWitnessEntry 8 true 6178 C.orb8
              (C.orb7.lookup 0 (idx / 128) + (idx % 128) * 2097152) w)
          11 1280 C.wit8C hw8C hk_lt (by decide)
        dsimp only at h
        rw [hk_eq, hdiv8, hmod8] at h
        exact h
  obtain ⟨w8, hw8_k⟩ := hw8_any
  have hm8_lt : C.orb7.lookup 0 i7 + e7 * 2097152 < 2 ^ (8 * (8 - 1) / 2) := by
    change C.orb7.lookup 0 i7 + e7 * 2097152 < 268435456
    omega
  obtain ⟨i8, hi8, hiso8_step⟩ := checkWitnessEntry_flip_sound hm8_lt hw8_k
  have horb8_lt : C.orb8.lookup 0 i8 < 268435456 := by
    have h := PTree.checkRange_sound 0 (fun _ m => decide (m < 268435456))
      13 6178 C.orb8 horb8 hi8 (by decide)
    exact of_decide_eq_true h
  refine ⟨i8, hi8, horb8_lt, ?_⟩
  rcases hiso8_ext with ⟨b⟩
  rcases hH8_cases with rfl | rfl
  · rcases hiso8_step with hL | hR
    · rcases hL with ⟨a⟩; exact Or.inl ⟨a.trans b⟩
    · rcases hR with ⟨a⟩; exact Or.inr ⟨a.trans (complIsoOfIso b)⟩
  · rcases hiso8_step with hL | hR
    · rcases hL with ⟨a⟩; exact Or.inr ⟨a.trans b⟩
    · rcases hR with ⟨a⟩
      left
      have hcc : H8ᶜᶜ = H8 := compl_compl H8
      rw [← hcc]
      exact ⟨a.trans (complIsoOfIso b)⟩

end TruthMines.EdgeInducibility55
