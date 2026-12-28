module

public import TruthMines.Results.InverseGaloisOverQ.L2448Fast

/-!
# Low-Memory Bit-Packed `L2448` Multiplication and Modular Reduction (`L2448Packed`)

This module provides zero-CPS factored bilinear multiplication (`ok18MulDirect`, `ok18Kron2DFast2`,
`ok18Kron2DPairDirectCps`) and three-stage bit-packed modular reduction (`l2448RedPacked`) in `L2448`,
reducing per-declaration kernel WHNF cache memory from `17–24 GiB` down to `5.5–10 GiB` so every
heavy certificate module compiles comfortably within 16 GB CI runners.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048

@[expose] public section

namespace TruthMines.Results.InverseGaloisOverQ

open Polynomial

/-! ## Section 1: Zero-CPS Factored Bilinear `Ok18` Multiplication (`= ok18Mul`) -/

def addScaledRowDirect : ℤ → List ℤ → List ℤ → List ℤ
  | _, [], acc => acc
  | c, m :: ms, acc =>
    match acc with
    | [] => Int.mul c m :: addScaledRowDirect c ms []
    | a :: as => Int.add a (Int.mul c m) :: addScaledRowDirect c ms as

lemma addScaledRowDirect_eq (c : ℤ) :
    ∀ (m acc : List ℤ), addScaledRowDirect c m acc = intVecAdd acc (intVecScale c m)
  | [], acc => by simp [addScaledRowDirect, intVecScale, intVecAdd_nil_right]
  | x :: xs, [] => by
    change c * x :: addScaledRowDirect c xs [] = c * x :: intVecScale c xs
    rw [addScaledRowDirect_eq c xs []]; simp [intVecAdd]
  | x :: xs, a :: as => by
    change (a + c * x) :: addScaledRowDirect c xs as = (a + c * x) :: intVecAdd as (intVecScale c xs)
    rw [addScaledRowDirect_eq c xs as]

def addScaledMatDirect : ℤ → List (List ℤ) → List (List ℤ) → List (List ℤ)
  | _, [], acc => acc
  | c, r :: rs, acc =>
    match acc with
    | [] => addScaledRowDirect c r [] :: addScaledMatDirect c rs []
    | ar :: ars => addScaledRowDirect c r ar :: addScaledMatDirect c rs ars

lemma addScaledMatDirect_eq (c : ℤ) :
    ∀ (m acc : List (List ℤ)), addScaledMatDirect c m acc = intMatAdd acc (intMatScale c m)
  | [], acc => by simp [addScaledMatDirect, intMatScale, intMatAdd_nil_right]
  | r :: rs, [] => by
    have h0 : intVecAdd [] (intVecScale c r) = intVecScale c r := by cases intVecScale c r <;> rfl
    simp [addScaledMatDirect, intMatScale, intMatAdd, addScaledRowDirect_eq, h0,
      addScaledMatDirect_eq c rs []]
  | r :: rs, ar :: ars => by
    simp [addScaledMatDirect, intMatScale, intMatAdd, addScaledRowDirect_eq,
      addScaledMatDirect_eq c rs ars]

def linCombMatsDirect : List ℤ → List (List (List ℤ)) → List (List ℤ)
  | [], _ => []
  | _, [] => []
  | ai :: as, tRow :: tRows =>
    if isZeroIntFast ai then linCombMatsDirect as tRows
    else addScaledMatDirect ai tRow (linCombMatsDirect as tRows)

lemma getD_intMatScale (c : ℤ) (m : List (List ℤ)) (j k : ℕ) :
    ((intMatScale c m).getD j []).getD k 0 = c * (m.getD j []).getD k 0 := by
  unfold intMatScale
  by_cases hj : j < m.length
  · have h1 : (m.map (intVecScale c)).getD j [] = intVecScale c m[j] := by
      simp [List.getD, List.getElem?_eq_getElem hj]
    have h2 : m.getD j [] = m[j] := by simp [List.getD, List.getElem?_eq_getElem hj]
    rw [h1, h2, getD_intVecScale]
  · have h1 : (m.map (intVecScale c)).getD j [] = [] := by
      simp [List.getD, List.getElem?_eq_none (by simpa using Nat.not_lt.mp hj)]
    have h2 : m.getD j [] = [] := by
      simp [List.getD, List.getElem?_eq_none (Nat.not_lt.mp hj)]
    rw [h1, h2]; simp

lemma getD_intMatAdd :
    ∀ (m1 m2 : List (List ℤ)) (j k : ℕ),
      ((intMatAdd m1 m2).getD j []).getD k 0 =
        (m1.getD j []).getD k 0 + (m2.getD j []).getD k 0
  | [], m2, j, k => by simp [intMatAdd]
  | m1, [], j, k => by cases m1 <;> simp [intMatAdd]
  | r1 :: rs1, r2 :: rs2, 0, k => by
    change (intVecAdd r1 r2).getD k 0 = r1.getD k 0 + r2.getD k 0
    exact getD_intVecAdd r1 r2 k
  | r1 :: rs1, r2 :: rs2, j + 1, k => by
    simpa [intMatAdd, List.getD] using getD_intMatAdd rs1 rs2 j k

lemma getD_linCombMatsDirect :
    ∀ (pa : List ℤ) (ts : List (List (List ℤ))) (j k : ℕ),
      ((linCombMatsDirect pa ts).getD j []).getD k 0 =
        ∑ i ∈ Finset.range ts.length, pa.getD i 0 * ((ts.getD i []).getD j []).getD k 0
  | [], ts, j, k => by simp [linCombMatsDirect]
  | pa, [], j, k => by cases pa <;> simp [linCombMatsDirect]
  | ai :: as, tRow :: tRows, j, k => by
    rw [linCombMatsDirect, isZeroIntFast_eq, List.length_cons, Finset.sum_range_succ']
    split_ifs with ha0
    · have hai : ai = 0 := beq_iff_eq.mp ha0
      rw [getD_linCombMatsDirect as tRows j k]
      simp [List.getD, hai]
    · rw [addScaledMatDirect_eq, getD_intMatAdd, getD_intMatScale,
        getD_linCombMatsDirect as tRows j k]
      simp [List.getD, add_comm]

lemma length_intVecScale (c : ℤ) : ∀ (v : List ℤ), (intVecScale c v).length = v.length
  | [] => rfl
  | _ :: as => by simp [intVecScale, length_intVecScale c as]

lemma length_intVecAdd : ∀ (u v : List ℤ), (intVecAdd u v).length = max u.length v.length
  | [], v => by simp [intVecAdd]
  | u, [] => by cases u <;> simp [intVecAdd]
  | _ :: us, _ :: vs => by simp [intVecAdd, length_intVecAdd us vs, Nat.succ_max_succ]

lemma length_intMatAdd : ∀ (m1 m2 : List (List ℤ)), (intMatAdd m1 m2).length = max m1.length m2.length
  | [], m2 => by simp [intMatAdd]
  | m1, [] => by cases m1 <;> simp [intMatAdd]
  | _ :: rs1, _ :: rs2 => by simp [intMatAdd, length_intMatAdd rs1 rs2, Nat.succ_max_succ]

def ok18MulDirect (mt : List (List (List ℤ))) (pa pb : List ℤ) : List ℤ :=
  (transposeMatS 18 (linCombMatsDirect pa mt)).map (fun col => dotVecAcc col pb (.ofNat 0))

lemma mtOk18_entry_lengths :
    mtOk18.length = 18 ∧
    (∀ tRow ∈ mtOk18, tRow.length = 18 ∧ ∀ v ∈ tRow, v.length = 18) := by
  decide

lemma length_contractRowOk18_eighteen (row : List ℤ) (tRow : List (List ℤ))
    (h1 : row.length = 18) (h2 : tRow.length = 18) (hv : ∀ v ∈ tRow, v.length = 18) :
    (contractRowOk18 row tRow).length = 18 := by
  have hrec : ∀ (r : List ℤ) (t : List (List ℤ)),
      r.length = t.length → r ≠ [] → (∀ v ∈ t, v.length = 18) →
      (contractRowOk18 r t).length = 18 := by
    intro r t hrt hne hvt
    induction r generalizing t with
    | nil => exact absurd rfl hne
    | cons c rs ih =>
      rcases t with _ | ⟨m, ts⟩
      · simp at hrt
      · rcases rs with _ | ⟨c', rs'⟩
        · have hts : ts = [] := List.eq_nil_of_length_eq_zero (by simpa using hrt.symm)
          subst hts
          simp [contractRowOk18, intVecAdd_nil_right, length_intVecScale,
            hvt m List.mem_cons_self]
        · rcases ts with _ | ⟨m', ts'⟩
          · simp at hrt
          · rw [contractRowOk18, length_intVecAdd, length_intVecScale,
              hvt m List.mem_cons_self,
              ih (m' :: ts') (by simpa using hrt) (by simp)
                (fun v hv' => hvt v (List.mem_cons_of_mem _ hv'))]
            simp
  exact hrec row tRow (by omega) (by intro h; simp [h] at h1) hv

lemma length_contractOk18Aux_eighteen (pa pb : List ℤ) (hpa : pa.length = 18) (hpb : pb.length = 18) :
    (contractOk18Aux (outerInt pa pb) mtOk18).length = 18 := by
  have hout_len : (outerInt pa pb).length = 18 := by unfold outerInt; simp [hpa]
  have hout_row : ∀ row ∈ outerInt pa pb, row.length = 18 := by
    intro row hrow
    unfold outerInt at hrow
    rcases List.mem_map.mp hrow with ⟨ui, _, rfl⟩
    rw [length_intVecScale, hpb]
  obtain ⟨hmt_len, hmt_rows⟩ := mtOk18_entry_lengths
  have hgen : ∀ (mat : List (List ℤ)) (ts : List (List (List ℤ))),
      mat.length = ts.length → mat ≠ [] →
      (∀ row ∈ mat, row.length = 18) →
      (∀ tRow ∈ ts, tRow.length = 18 ∧ ∀ v ∈ tRow, v.length = 18) →
      (contractOk18Aux mat ts).length = 18 := by
    intro mat ts hlen hne hmr htr
    induction mat generalizing ts with
    | nil => exact absurd rfl hne
    | cons r rs ih =>
      rcases ts with _ | ⟨tRow, tRows⟩
      · simp at hlen
      · have hr18 : (contractRowOk18 r tRow).length = 18 :=
          length_contractRowOk18_eighteen r tRow (hmr r List.mem_cons_self)
            (htr tRow List.mem_cons_self).1 (htr tRow List.mem_cons_self).2
        rcases rs with _ | ⟨r2, rs'⟩
        · have ht0 : tRows = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
          subst ht0
          simp [contractOk18Aux, intVecAdd_nil_right, hr18]
        · rcases tRows with _ | ⟨tRow2, tRows'⟩
          · simp at hlen
          · rw [contractOk18Aux, length_intVecAdd, hr18,
              ih (tRow2 :: tRows') (by simpa using hlen) (by simp)
                (fun x hx => hmr x (List.mem_cons_of_mem _ hx))
                (fun x hx => htr x (List.mem_cons_of_mem _ hx))]
            simp
  exact hgen (outerInt pa pb) mtOk18 (by omega) (by intro h; simp [h] at hout_len) hout_row hmt_rows

theorem ok18MulDirect_eq (pa pb : List ℤ) (hpa : pa.length = 18) (hpb : pb.length = 18) :
    ok18MulDirect mtOk18 pa pb = contractOk18Aux (outerInt pa pb) mtOk18 := by
  have hl1 : (ok18MulDirect mtOk18 pa pb).length = 18 := by
    unfold ok18MulDirect
    rw [transposeMatS_eq, transposeMat_eq_range]
    simp
  have hl2 : (contractOk18Aux (outerInt pa pb) mtOk18).length = 18 :=
    length_contractOk18Aux_eighteen pa pb hpa hpb
  apply List.ext_getElem (by omega)
  intro k hk1 hk2
  have hk18 : k < 18 := hl1 ▸ hk1
  have hget_rhs : (contractOk18Aux (outerInt pa pb) mtOk18)[k] = (ok18Mul pa pb).getD k 0 := by
    unfold ok18Mul contractOk18
    simp [List.getD, List.getElem?_eq_getElem hk2]
  rw [hget_rhs, getD_ok18Mul]
  unfold ok18MulDirect
  simp only [transposeMatS_eq, transposeMat_eq_range, List.getElem_map, List.getElem_range]
  change dotVecAcc ((linCombMatsDirect pa mtOk18).map (fun col => col.getD k 0)) pb 0 = _
  rw [dotVecAcc_eq, zero_add, dotVecPure_eq_sum, hpb]
  have hsum_pad :
      ∑ j ∈ Finset.range 18,
        ((linCombMatsDirect pa mtOk18).map (fun col => col.getD k 0)).getD j 0 * pb.getD j 0 =
      ∑ j ∈ Finset.range 18,
        ((linCombMatsDirect pa mtOk18).getD j []).getD k 0 * pb.getD j 0 := by
    apply Finset.sum_congr rfl
    intro j _
    set mpa := linCombMatsDirect pa mtOk18
    by_cases hj : j < mpa.length
    · simp [List.getD, List.getElem?_eq_getElem hj]
    · simp [List.getD, List.getElem?_eq_none (Nat.not_lt.mp hj)]
  rw [hsum_pad]
  simp only [getD_linCombMatsDirect, mtOk18_entry_lengths.1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold mtEntry
  ring

def ok18Kron1DFast2 (mt : List (List (List ℤ))) (treeDepth : ℕ)
    (p q : List (List ℤ)) : List (List ℤ) :=
  forceNat (p.length + q.length) fun L =>
  if L = 0 then [] else
  forcePoly1DS ((List.range 18).map (coord1D p)) fun colsP =>
  forcePoly1DS ((List.range 18).map (coord1D q)) fun colsQ =>
  forceNat ((colsP.map (fun c => sumNatAbsAcc c 0)).foldl Nat.add 0) fun sumP =>
  forceNat ((colsQ.map (fun c => sumNatAbsAcc c 0)).foldl Nat.add 0) fun sumQ =>
  forceNat (((sumP * sumQ) <<< 64) + 1) fun bnd1 =>
  forceNat (findHalfBits bnd1) fun halfBits =>
  forceNat (1 <<< halfBits) fun M =>
  forceNat (halfBits + 1) fun b =>
  forceVecS (colsP.map (packTreeShift treeDepth b)) fun pa =>
  forceVecS (colsQ.map (packTreeShift treeDepth b)) fun pb =>
  forceVecS (ok18MulDirect mt pa pb) fun pc =>
  forceInt (packTreeShift treeDepth b (List.replicate L (.ofNat M))) fun bias =>
  let colsC := pc.map (fun z =>
    forceNat (Int.add z bias).toNat fun uNat =>
      unpackShiftAcc (.ofNat M) b treeDepth L uNat [])
  transposeMatS L colsC

lemma ok18Kron1DFast2_eq (treeDepth : ℕ) (p q : List (List ℤ)) :
    ok18Kron1DFast2 mtOk18 treeDepth p q = ok18Kron1DFast treeDepth p q := by
  rw [← ok18Kron1DShiftMt_eq]
  unfold ok18Kron1DFast2 ok18Kron1DShiftMt
  simp only [forceNat_eq, forcePoly1DS_eq, forceVecS_eq, forceInt_eq]
  split_ifs with hL
  · rfl
  · congr 1
    rw [ok18MulDirect_eq _ _ (by simp) (by simp)]

def ok18Kron2DFast2 (mt : List (List (List ℤ))) (K : ℕ)
    (A B : List (List (List ℤ))) : List (List (List ℤ)) :=
  forceNat (A.length + B.length) fun N =>
  if N = 0 then [] else
  forcePoly2DS (unflatSlicesS K N (ok18Kron1DFast2 mt 9 (flatPoly2D K A) (flatPoly2D K B))) id

theorem ok18Kron2DFast2_eq (K : ℕ) (A B : List (List (List ℤ))) :
    ok18Kron2DFast2 mtOk18 K A B = ok18Kron2DFast K A B := by
  unfold ok18Kron2DFast2 ok18Kron2DFast
  simp only [forceNat_eq, forcePoly2DS_eq, id_eq, unflatSlicesS_eq, ok18Kron1DFast2_eq]

def ok18Kron1DPairDirect (isSub : Bool) (mt : List (List (List ℤ))) (treeDepth L : ℕ)
    (p1 q1 p2 q2 : List (List ℤ)) : List (List ℤ) :=
  if L = 0 then [] else
  forcePoly1DS ((List.range 18).map (coord1D p1)) fun colsA =>
  forcePoly1DS ((List.range 18).map (coord1D q1)) fun colsB =>
  forcePoly1DS ((List.range 18).map (coord1D p2)) fun colsC =>
  forcePoly1DS ((List.range 18).map (coord1D q2)) fun colsD =>
  forceNat ((colsA.map (fun c => sumNatAbsAcc c 0)).foldl Nat.add 0) fun sumA =>
  forceNat ((colsB.map (fun c => sumNatAbsAcc c 0)).foldl Nat.add 0) fun sumB =>
  forceNat ((colsC.map (fun c => sumNatAbsAcc c 0)).foldl Nat.add 0) fun sumC =>
  forceNat ((colsD.map (fun c => sumNatAbsAcc c 0)).foldl Nat.add 0) fun sumD =>
  forceNat (((sumA * sumB + sumC * sumD) <<< 64) + 1) fun bnd =>
  forceNat (findHalfBits bnd) fun halfBits =>
  forceNat (1 <<< halfBits) fun M =>
  forceNat (halfBits + 1) fun b =>
  forceVecS (colsA.map (packTreeShift treeDepth b)) fun pa =>
  forceVecS (colsB.map (packTreeShift treeDepth b)) fun pb =>
  forceVecS (ok18MulDirect mt pa pb) fun pc1 =>
  forceVecS (colsC.map (packTreeShift treeDepth b)) fun pc_in =>
  forceVecS (colsD.map (packTreeShift treeDepth b)) fun pd_in =>
  forceVecS (ok18MulDirect mt pc_in pd_in) fun pc2 =>
  (if isSub then vecSubFusedGo pc1 pc2 [] else vecAddFusedGo pc1 pc2 []) fun pcPair =>
  forceInt (packTreeShift treeDepth b (List.replicate L (.ofNat M))) fun bias =>
  let colsOut := pcPair.map (fun z =>
    forceNat (Int.add z bias).toNat fun uNat =>
      unpackShiftAcc (.ofNat M) b treeDepth L uNat [])
  transposeMatS L colsOut

lemma ok18Kron1DPairDirect_eq (isSub : Bool) (treeDepth L : ℕ)
    (p1 q1 p2 q2 : List (List ℤ)) :
    ok18Kron1DPairDirect isSub mtOk18 treeDepth L p1 q1 p2 q2 =
      ok18Kron1DPairShiftMt isSub mtOk18 treeDepth L p1 q1 p2 q2 := by
  unfold ok18Kron1DPairDirect ok18Kron1DPairShiftMt
  simp only [forceNat_eq, forcePoly1DS_eq, forceVecS_eq, forceInt_eq]
  by_cases hL : L = 0
  · simp [hL]
  · simp only [hL, ↓reduceIte]
    rw [ok18MulDirect_eq _ _ (by simp) (by simp), ok18MulDirect_eq _ _ (by simp) (by simp)]

def ok18Kron2DPairDirectCps {α : Type*} (isSub : Bool) (mt : List (List (List ℤ))) (K : ℕ)
    (A B C D : List (List (List ℤ))) (k : List (List (List ℤ)) → α) : α :=
  forceNat (max (A.length + B.length) (C.length + D.length)) fun N =>
  if N = 0 then k [] else
  forcePoly1DS (flatPoly2D K A) fun p1 =>
  forcePoly1DS (flatPoly2D K B) fun q1 =>
  forcePoly1DS (flatPoly2D K C) fun p2 =>
  forcePoly1DS (flatPoly2D K D) fun q2 =>
  forcePoly1DS (ok18Kron1DPairDirect isSub mt 9 (K * N) p1 q1 p2 q2) fun rows =>
  forcePoly2DS (unflatSlicesS K N rows) k

lemma ok18Kron2DPairDirectCps_eq {α : Type*} (isSub : Bool) (K : ℕ)
    (A B C D : List (List (List ℤ))) (k : List (List (List ℤ)) → α) :
    ok18Kron2DPairDirectCps isSub mtOk18 K A B C D k =
      ok18Kron2DPairShiftCps isSub mtOk18 K A B C D k := by
  unfold ok18Kron2DPairDirectCps ok18Kron2DPairShiftCps
  simp only [forceNat_eq, forcePoly1DS_eq, forcePoly2DS_eq, ok18Kron1DPairDirect_eq]

/-! ## Section 2: Master Bit-Shift Unpack Inversion Lemma -/

theorem unpackShiftAcc_evalIntPoly_eq (d halfBits L : ℕ) (ws : List ℤ)
    (hL : ws.length = L) (hcap : L ≤ 2 ^ d)
    (hbnd : ∀ w ∈ ws, w.natAbs < 1 <<< halfBits)
    (z : ℤ) (hz : z = evalIntPoly (Int.cast : ℤ → ℤ) ws ((1 <<< (halfBits + 1) : ℕ) : ℤ)) :
    unpackShiftAcc (.ofNat (1 <<< halfBits)) (halfBits + 1) d L
      (Int.add z (packTreeShift d (halfBits + 1)
        (List.replicate L (.ofNat (1 <<< halfBits))))).toNat [] = ws := by
  set M : ℕ := 1 <<< halfBits
  set X : ℕ := 1 <<< (halfBits + 1)
  have hM_pos : 0 < M := by
    dsimp only [M]
    rw [shiftLeft_one_eq_two_pow]
    exact Nat.two_pow_pos halfBits
  have hX_eq : X = 2 * M := by
    dsimp only [X, M]
    rw [shiftLeft_one_eq_two_pow, shiftLeft_one_eq_two_pow, pow_succ']
  have hX_pos : 0 < X := by omega
  have hws_bnd : ∀ w ∈ ws, -(M : ℤ) ≤ w ∧ w < (M : ℤ) := by
    intro w hw
    have hlt : (w.natAbs : ℤ) < (M : ℤ) := by exact_mod_cast hbnd w hw
    have h1 : -(w.natAbs : ℤ) ≤ w := neg_le_of_abs_le (by rw [← Int.natCast_natAbs])
    have h2 : w ≤ (w.natAbs : ℤ) := le_of_abs_le (by rw [← Int.natCast_natAbs])
    omega
  change unpackShiftAcc (M : ℤ) (halfBits + 1) d L
    (z + packTreeShift d (halfBits + 1) (List.replicate L (M : ℤ))).toNat [] = ws
  rw [unpackShiftAcc_eq, unpackSubAcc_eq, List.append_nil,
    packTreeShift_eq, evalIntPoly_id_packTreeAux]
  change (unpackPrunedNat (makePowsDesc X d).1 L
    (z + evalIntPoly (Int.cast : ℤ → ℤ) (List.replicate L (M : ℤ)) (X : ℤ)).toNat).map
      (fun x : ℕ => (x : ℤ) - (M : ℤ)) = ws
  rw [hz, ← hL]
  rw [evalIntPoly_add_replicate_bias X M ws hws_bnd, Int.toNat_natCast]
  set us : List ℕ := ws.map (fun w => (w + (M : ℤ)).toNat)
  have hus_len : us.length = ws.length := by simp [us]
  have hus_lt : ∀ u ∈ us, u < X := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩
    obtain ⟨hlo, hhi⟩ := hws_bnd w hw
    have hltZ : w + (M : ℤ) < (X : ℤ) := by rw [hX_eq]; push_cast; omega
    exact (Int.toNat_lt (by omega)).mpr hltZ
  obtain ⟨hvalid, hpow⟩ := makePowsDesc_valid X d
  rw [← hus_len, unpackPrunedNat_evalBaseNat hX_pos hvalid us
    (by rw [hus_len, hL, hpow]; exact hcap) hus_lt]
  rw [show List.map (fun (x : ℕ) => (x : ℤ) - (M : ℤ)) us =
      ws.map (fun w => (((w + (M : ℤ)).toNat : ℕ) : ℤ) - (M : ℤ)) by simp [us, List.map_map]]
  conv_rhs => rw [← List.map_id ws]
  apply List.map_congr_left
  intro w hw
  dsimp only [id_eq]
  obtain ⟨hlo, _⟩ := hws_bnd w hw
  rw [Int.toNat_of_nonneg (by omega)]
  ring

/-! ## Section 3A: Structural Norms, Padding, Flattening, and 3D Transposition -/

def sumNatAbs2D : List (List ℤ) → ℕ
  | [] => 0
  | v :: vs => sumNatAbs v + sumNatAbs2D vs

def sumNatAbs3D : List (List (List ℤ)) → ℕ
  | [] => 0
  | P :: Ps => sumNatAbs2D P + sumNatAbs3D Ps

def sumNatAbs2DAcc : List (List ℤ) → ℕ → ℕ
  | [], acc => acc
  | v :: vs, acc => sumNatAbs2DAcc vs (sumNatAbsAcc v acc)

lemma sumNatAbs2DAcc_eq : ∀ (P : List (List ℤ)) (acc : ℕ),
    sumNatAbs2DAcc P acc = acc + sumNatAbs2D P
  | [], acc => by simp [sumNatAbs2DAcc, sumNatAbs2D]
  | v :: vs, acc => by
    simp only [sumNatAbs2DAcc, sumNatAbs2D, sumNatAbsAcc_eq, sumNatAbs2DAcc_eq vs]
    omega

def sumNatAbs3DAcc : List (List (List ℤ)) → ℕ → ℕ
  | [], acc => acc
  | P :: Ps, acc => sumNatAbs3DAcc Ps (sumNatAbs2DAcc P acc)

lemma sumNatAbs3DAcc_eq : ∀ (A : List (List (List ℤ))) (acc : ℕ),
    sumNatAbs3DAcc A acc = acc + sumNatAbs3D A
  | [], acc => by simp [sumNatAbs3DAcc, sumNatAbs3D]
  | P :: Ps, acc => by
    simp only [sumNatAbs3DAcc, sumNatAbs3D, sumNatAbs2DAcc_eq, sumNatAbs3DAcc_eq Ps]
    omega

lemma natAbs_mem_le_sumNatAbs : ∀ {x : ℤ} {v : List ℤ}, x ∈ v → x.natAbs ≤ sumNatAbs v
  | _, [], h => nomatch h
  | x, y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · simp [sumNatAbs]
    · have ih := natAbs_mem_le_sumNatAbs hmem
      simp only [sumNatAbs]; omega

lemma natAbs_getD_le_sumNatAbs : ∀ (v : List ℤ) (i : ℕ), (v.getD i 0).natAbs ≤ sumNatAbs v
  | [], _ => by simp [sumNatAbs]
  | x :: _, 0 => by simp [List.getD, sumNatAbs]
  | _ :: xs, i + 1 => by
    have ih := natAbs_getD_le_sumNatAbs xs i
    simp only [List.getD, List.getElem?_cons_succ, sumNatAbs] at ih ⊢
    omega

lemma sumNatAbs_getD_le_sumNatAbs2D :
    ∀ (P : List (List ℤ)) (j : ℕ), sumNatAbs (P.getD j []) ≤ sumNatAbs2D P
  | [], _ => by simp [sumNatAbs, sumNatAbs2D]
  | v :: _, 0 => by simp [List.getD, sumNatAbs2D]
  | _ :: vs, j + 1 => by
    have ih := sumNatAbs_getD_le_sumNatAbs2D vs j
    simp only [List.getD, List.getElem?_cons_succ, sumNatAbs2D] at ih ⊢
    omega

lemma sumNatAbs2D_mem_le_sumNatAbs3D :
    ∀ {P : List (List ℤ)} {A : List (List (List ℤ))}, P ∈ A → sumNatAbs2D P ≤ sumNatAbs3D A
  | _, [], h => nomatch h
  | P, Q :: Qs, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · simp [sumNatAbs3D]
    · have ih := sumNatAbs2D_mem_le_sumNatAbs3D hmem
      simp only [sumNatAbs3D]; omega

lemma sumNatAbs2D_getD_le_sumNatAbs3D :
    ∀ (A : List (List (List ℤ))) (k : ℕ), sumNatAbs2D (A.getD k []) ≤ sumNatAbs3D A
  | [], _ => by simp [sumNatAbs2D, sumNatAbs3D]
  | P :: _, 0 => by simp [List.getD, sumNatAbs3D]
  | _ :: Ps, k + 1 => by
    have ih := sumNatAbs2D_getD_le_sumNatAbs3D Ps k
    simp only [List.getD, List.getElem?_cons_succ, sumNatAbs3D] at ih ⊢
    omega

lemma natAbs_dotVecPure_le : ∀ (u v : List ℤ),
    (dotVecPure u v).natAbs ≤ sumNatAbs u * sumNatAbs v
  | [], _ => by simp [dotVecPure, sumNatAbs]
  | _ :: _, [] => by simp [dotVecPure, sumNatAbs]
  | a :: as, b :: bs => by
    simp only [dotVecPure, sumNatAbs]
    calc (a * b + dotVecPure as bs).natAbs
        ≤ (a * b).natAbs + (dotVecPure as bs).natAbs := Int.natAbs_add_le _ _
      _ = a.natAbs * b.natAbs + (dotVecPure as bs).natAbs := by rw [Int.natAbs_mul]
      _ ≤ a.natAbs * b.natAbs + sumNatAbs as * sumNatAbs bs :=
          Nat.add_le_add_left (natAbs_dotVecPure_le as bs) _
      _ ≤ (a.natAbs + sumNatAbs as) * (b.natAbs + sumNatAbs bs) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega

def applyMatPacked (matT : List (List ℤ)) (v : List ℤ) : List ℤ :=
  matT.map (fun col => dotVecAcc col v (.ofNat 0))

lemma sumNatAbs_applyMatPacked_le : ∀ (matT : List (List ℤ)) (v : List ℤ),
    sumNatAbs (applyMatPacked matT v) ≤ sumNatAbs2D matT * sumNatAbs v
  | [], _ => by simp [applyMatPacked, sumNatAbs, sumNatAbs2D]
  | col :: cols, v => by
    simp only [applyMatPacked, List.map_cons, sumNatAbs, sumNatAbs2D]
    have h0 : dotVecAcc col v (.ofNat 0) = dotVecPure col v := by
      change dotVecAcc col v 0 = dotVecPure col v
      rw [dotVecAcc_eq, zero_add]
    rw [h0, Nat.add_mul]
    exact Nat.add_le_add (natAbs_dotVecPure_le col v) (sumNatAbs_applyMatPacked_le cols v)

lemma dotVecPure_comm : ∀ (u v : List ℤ), dotVecPure u v = dotVecPure v u
  | [], v => by cases v <;> simp [dotVecPure]
  | u, [] => by cases u <;> simp [dotVecPure]
  | a :: as, b :: bs => by simp only [dotVecPure, mul_comm a b, dotVecPure_comm as bs]

lemma evalOk18_applyMatPacked (c v : List ℤ) :
    evalOk18 (applyMatPacked (transpose18 (mtOk18.map (contractRowOk18 c))) v) =
      evalOk18 v * evalOk18 c := by
  rw [← evalOk18_applyMatT]
  unfold applyMatPacked applyMatT
  by_cases hv0 : intVecAllZero v = true
  · simp only [hv0, ↓reduceIte]
    have hzero_dot : ∀ (col : List ℤ), dotVecPure v col = 0 := by
      have hgen : ∀ (u col : List ℤ), intVecAllZero u = true → dotVecPure u col = 0 := by
        intro u
        induction u with
        | nil => intro _; simp [dotVecPure]
        | cons x xs ih =>
          intro col hx
          cases col with
          | nil => simp [dotVecPure]
          | cons y ys =>
            simp only [intVecAllZero, Bool.and_eq_true, beq_iff_eq] at hx
            simp [dotVecPure, hx.1, ih ys hx.2]
      exact fun col => hgen v col hv0
    have hall0 : intVecAllZero
        ((transpose18 (mtOk18.map (contractRowOk18 c))).map
          (fun col => dotVecAcc col v (.ofNat 0))) = true := by
      have hgen2 : ∀ (ms : List (List ℤ)),
          intVecAllZero (ms.map (fun col => dotVecAcc col v (.ofNat 0))) = true := by
        intro ms
        induction ms with
        | nil => rfl
        | cons col cols ih =>
          change (dotVecAcc col v 0 == 0) && _ = true
          rw [dotVecAcc_eq, zero_add, dotVecPure_comm, hzero_dot col]
          simpa using ih
      exact hgen2 _
    rw [evalOk18_eq_zero_of_allZero hall0, evalOk18_nil]
  · have hvfalse : intVecAllZero v = false := Bool.eq_false_iff.mpr hv0
    simp only [hvfalse, Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply List.map_congr_left
    intro col _
    change dotVecAcc col v 0 = dotVec v col 0
    rw [dotVecAcc_eq, dotVec_eq, dotVecPure_comm]

def vecSubDirect : List ℤ → List ℤ → List ℤ
  | [], [] => []
  | [], q :: qs => Int.neg q :: vecSubDirect [] qs
  | r :: rs, [] => r :: rs
  | r :: rs, q :: qs => Int.sub r q :: vecSubDirect rs qs

lemma vecSubDirect_eq : ∀ (r q : List ℤ), vecSubDirect r q = intVecSub r q
  | [], [] => rfl
  | [], q :: qs => by
    change -q :: vecSubDirect [] qs = -q :: intVecNeg qs
    rw [vecSubDirect_eq [] qs]; rfl
  | r :: rs, [] => by simp [vecSubDirect, intVecSub, intVecNeg]
  | r :: rs, q :: qs => by
    change (r - q) :: vecSubDirect rs qs = (r + -q) :: intVecSub rs qs
    rw [vecSubDirect_eq rs qs, sub_eq_add_neg]

lemma length_vecSubDirect : ∀ (r q : List ℤ), (vecSubDirect r q).length = max r.length q.length
  | [], [] => rfl
  | [], _ :: qs => by simp [vecSubDirect, length_vecSubDirect [] qs]
  | _ :: rs, [] => by simp [vecSubDirect]
  | _ :: rs, _ :: qs => by simp [vecSubDirect, length_vecSubDirect rs qs, Nat.succ_max_succ]

lemma sumNatAbs_vecSubDirect_le : ∀ (r q : List ℤ),
    sumNatAbs (vecSubDirect r q) ≤ sumNatAbs r + sumNatAbs q
  | [], [] => by simp [vecSubDirect, sumNatAbs]
  | [], q :: qs => by
    change (-q).natAbs + sumNatAbs (vecSubDirect [] qs) ≤ 0 + (q.natAbs + sumNatAbs qs)
    have ih : sumNatAbs (vecSubDirect [] qs) ≤ 0 + sumNatAbs qs := sumNatAbs_vecSubDirect_le [] qs
    rw [Int.natAbs_neg]; omega
  | r :: rs, [] => by simp [vecSubDirect, sumNatAbs]
  | r :: rs, q :: qs => by
    change (r - q).natAbs + sumNatAbs (vecSubDirect rs qs) ≤
      (r.natAbs + sumNatAbs rs) + (q.natAbs + sumNatAbs qs)
    have h1 : (r - q).natAbs ≤ r.natAbs + q.natAbs := by
      simpa [sub_eq_add_neg] using Int.natAbs_add_le r (-q)
    have ih := sumNatAbs_vecSubDirect_le rs qs
    omega

def matSubDirect : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], [] => []
  | [], q :: qs => vecSubDirect [] q :: matSubDirect [] qs
  | r :: rs, [] => r :: rs
  | r :: rs, q :: qs => vecSubDirect r q :: matSubDirect rs qs

lemma matSubDirect_eq : ∀ (R Q : List (List ℤ)), matSubDirect R Q = poly2DSub R Q
  | [], [] => rfl
  | [], q :: qs => by
    simp [matSubDirect, poly2DSub, poly2DAdd, poly2DNeg, intMatAdd, vecSubDirect_eq,
      intVecSub, intVecAdd, matSubDirect_eq [] qs]
  | r :: rs, [] => by simp [matSubDirect, poly2DSub, poly2DAdd, poly2DNeg]
  | r :: rs, q :: qs => by
    simp [matSubDirect, poly2DSub, poly2DAdd, poly2DNeg, intMatAdd, vecSubDirect_eq,
      intVecSub, matSubDirect_eq rs qs]

def lenLeNat {α : Type*} : ℕ → List α → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, _ :: xs => lenLeNat n xs

lemma lenLeNat_iff {α : Type*} : ∀ (n : ℕ) (xs : List α), lenLeNat n xs = true ↔ xs.length ≤ n
  | _, [] => by simp [lenLeNat]
  | 0, _ :: _ => by simp [lenLeNat]
  | n + 1, _ :: xs => by simp [lenLeNat, lenLeNat_iff n xs]

def fits35x15 (A : List (List (List ℤ))) : Bool :=
  lenLeNat 35 A && A.all (lenLeNat 15)

lemma fits35x15_iff (A : List (List (List ℤ))) :
    fits35x15 A = true ↔ A.length ≤ 35 ∧ ∀ P ∈ A, P.length ≤ 15 := by
  simp [fits35x15, lenLeNat_iff]

def padVec18 : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | n + 1, [] => .ofNat 0 :: padVec18 n []
  | n + 1, x :: xs => x :: padVec18 n xs

lemma padVec18_length : ∀ (n : ℕ) (v : List ℤ), (padVec18 n v).length = n
  | 0, _ => rfl
  | n + 1, [] => by simp [padVec18, padVec18_length n []]
  | n + 1, _ :: xs => by simp [padVec18, padVec18_length n xs]

lemma padVec18_eq_self : ∀ (n : ℕ) (v : List ℤ), v.length = n → padVec18 n v = v
  | 0, [], _ => rfl
  | n + 1, _ :: xs, h => by
    simp only [padVec18, List.cons.injEq, true_and]
    exact padVec18_eq_self n xs (by simpa using h)

lemma getD_padVec18 : ∀ (n : ℕ) (v : List ℤ) (i : ℕ),
    i < n → (padVec18 n v).getD i 0 = v.getD i 0
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, [], 0, _ => rfl
  | n + 1, [], i + 1, hi => by
    simpa [padVec18, List.getD] using getD_padVec18 n [] i (Nat.lt_of_succ_lt_succ hi)
  | _ + 1, _ :: _, 0, _ => rfl
  | n + 1, _ :: xs, i + 1, hi => by
    simpa [padVec18, List.getD] using getD_padVec18 n xs i (Nat.lt_of_succ_lt_succ hi)

lemma evalOk18_padVec18 (v : List ℤ) : evalOk18 (padVec18 18 v) = evalOk18 v := by
  rw [evalOk18_eq_range18 (padVec18 18 v), evalOk18_eq_range18 v]
  congr 1
  apply List.map_congr_left
  intro k hk
  exact getD_padVec18 18 v k (List.mem_range.mp hk)

def padMatRows : ℕ → List (List ℤ) → List (List ℤ)
  | 0, _ => []
  | n + 1, [] => padVec18 18 [] :: padMatRows n []
  | n + 1, v :: vs => padVec18 18 v :: padMatRows n vs

lemma padMatRows_shape : ∀ (n : ℕ) (P : List (List ℤ)),
    (padMatRows n P).length = n ∧ ∀ u ∈ padMatRows n P, u.length = 18
  | 0, _ => by simp [padMatRows]
  | n + 1, [] => by
    obtain ⟨hl, hu⟩ := padMatRows_shape n []
    refine ⟨by simp [padMatRows, hl], ?_⟩
    intro u hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact padVec18_length 18 []
    · exact hu u hm
  | n + 1, v :: vs => by
    obtain ⟨hl, hu⟩ := padMatRows_shape n vs
    refine ⟨by simp [padMatRows, hl], ?_⟩
    intro u hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact padVec18_length 18 v
    · exact hu u hm

lemma getD_padMatRows : ∀ (n : ℕ) (P : List (List ℤ)) (j : ℕ),
    j < n → (padMatRows n P).getD j [] = padVec18 18 (P.getD j [])
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ + 1, [], 0, _ => rfl
  | n + 1, [], j + 1, hj => by
    simpa [padMatRows, List.getD] using getD_padMatRows n [] j (Nat.lt_of_succ_lt_succ hj)
  | _ + 1, _ :: _, 0, _ => rfl
  | n + 1, _ :: vs, j + 1, hj => by
    simpa [padMatRows, List.getD] using getD_padMatRows n vs j (Nat.lt_of_succ_lt_succ hj)

lemma evalE144_padMatRows (P : List (List ℤ)) (hP : P.length ≤ 15) :
    evalE144 (padMatRows 15 P) = evalE144 P := by
  unfold evalE144
  apply evalOk18Poly_eq_of_getD_eq betaE 15 (padMatRows 15 P) P (by rw [(padMatRows_shape 15 P).1]) hP
  intro j hj
  rw [getD_padMatRows 15 P j hj, evalOk18_padVec18]

def flatMat15x18 : ℕ → List (List ℤ) → List ℤ
  | 0, _ => []
  | n + 1, [] => padVec18 18 [] ++ flatMat15x18 n []
  | n + 1, v :: vs => padVec18 18 v ++ flatMat15x18 n vs

lemma flatMat15x18_eq_flatten : ∀ (n : ℕ) (P : List (List ℤ)),
    flatMat15x18 n P = (padMatRows n P).flatten
  | 0, _ => rfl
  | n + 1, [] => by simp [flatMat15x18, padMatRows, flatMat15x18_eq_flatten n []]
  | n + 1, v :: vs => by simp [flatMat15x18, padMatRows, flatMat15x18_eq_flatten n vs]

def unflatMat18 : ℕ → List ℤ → List (List ℤ)
  | 0, _ => []
  | n + 1, xs => splitAtS 18 xs [] fun row rest => row :: unflatMat18 n rest

lemma splitAtS_append_exact {T α : Type*} :
    ∀ (u rest acc : List T) (k : List T → List T → α),
      splitAtS u.length (u ++ rest) acc k = k (acc.reverse ++ u) rest
  | [], rest, acc, k => by simp [splitAtS, revListGo_eq]
  | x :: xs, rest, acc, k => by
    simpa [splitAtS] using splitAtS_append_exact xs rest (x :: acc) k

lemma unflatMat18_flatten_eq : ∀ (n : ℕ) (U : List (List ℤ)),
    U.length = n → (∀ v ∈ U, v.length = 18) → unflatMat18 n U.flatten = U
  | 0, [], _, _ => rfl
  | n + 1, v :: vs, hlen, hv => by
    have hv18 : v.length = 18 := hv v List.mem_cons_self
    simp only [unflatMat18, List.flatten_cons]
    conv_lhs => rw [← hv18]
    rw [splitAtS_append_exact v vs.flatten [], List.reverse_nil, List.nil_append,
      unflatMat18_flatten_eq n vs (by simpa using hlen)
        (fun w hw => hv w (List.mem_cons_of_mem v hw))]

def splitHeadsTails3D {α : Type*} :
    List (List (List ℤ)) → List (List ℤ) → List (List (List ℤ)) →
      (List (List ℤ) → List (List (List ℤ)) → α) → α
  | [], hs, ts, k => revListGo hs [] fun hs' => revListGo ts [] fun ts' => k hs' ts'
  | [] :: cs, hs, ts, k => splitHeadsTails3D cs (padVec18 18 [] :: hs) ([] :: ts) k
  | (x :: xs) :: cs, hs, ts, k => splitHeadsTails3D cs (padVec18 18 x :: hs) (xs :: ts) k

lemma splitHeadsTails3D_eq {α : Type*} :
    ∀ (cs : List (List (List ℤ))) (hs : List (List ℤ)) (ts : List (List (List ℤ)))
      (k : List (List ℤ) → List (List (List ℤ)) → α),
      splitHeadsTails3D cs hs ts k =
        k (hs.reverse ++ cs.map (fun P => padVec18 18 (P.getD 0 [])))
          (ts.reverse ++ cs.map List.tail)
  | [], hs, ts, k => by simp [splitHeadsTails3D, revListGo_eq]
  | [] :: cs, hs, ts, k => by
    simpa [splitHeadsTails3D, List.getD] using
      splitHeadsTails3D_eq cs (padVec18 18 [] :: hs) ([] :: ts) k
  | (x :: xs) :: cs, hs, ts, k => by
    simpa [splitHeadsTails3D, List.getD] using
      splitHeadsTails3D_eq cs (padVec18 18 x :: hs) (xs :: ts) k

def transpose3D : ℕ → List (List (List ℤ)) → List (List (List ℤ))
  | 0, _ => []
  | n + 1, rows =>
    splitHeadsTails3D rows [] [] fun hs ts => hs :: transpose3D n ts

lemma transpose3D_eq_range : ∀ (n : ℕ) (rows : List (List (List ℤ))),
    transpose3D n rows =
      (List.range n).map (fun j => rows.map (fun P => padVec18 18 (P.getD j [])))
  | 0, _ => rfl
  | n + 1, rows => by
    rw [transpose3D, splitHeadsTails3D_eq]
    simp only [List.reverse_nil, List.nil_append,
      transpose3D_eq_range n (rows.map List.tail), List.range_succ_eq_map,
      List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    apply List.map_congr_left
    intro P _
    dsimp only [Function.comp_apply]
    cases P <;> simp [List.getD]

/-! ## Section 3B: Stage 1 — Bit-Packed `redF18Packed` -/

def zipSubScalarPacked (q : ℤ) : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _, [] => []
  | r :: rs, f :: fs =>
    if isZeroIntFast f then r :: zipSubScalarPacked q rs fs
    else Int.sub r (Int.mul f q) :: zipSubScalarPacked q rs fs

lemma zipSubScalarPacked_eq (q : ℤ) :
    ∀ (rs fs : List ℤ),
      zipSubScalarPacked q rs fs = List.zipWith (fun r f => r - f * q) rs fs
  | [], _ => by simp [zipSubScalarPacked]
  | _ :: _, [] => by simp [zipSubScalarPacked]
  | r :: rs, f :: fs => by
    rw [zipSubScalarPacked, isZeroIntFast_eq, zipSubScalarPacked_eq q rs fs]
    split_ifs with hf
    · have hf0 : f = 0 := beq_iff_eq.mp hf
      simp [hf0]
    · rfl

def redF18PackedFold (f18t : List ℤ) : List ℤ → List ℤ
  | [] => List.replicate 18 (.ofNat 0)
  | z :: zs =>
    forceVecS (redF18PackedFold f18t zs) fun st =>
    match st with
    | [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17] =>
      if isZeroIntFast u17 then
        [z, u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]
      else
        zipSubScalarPacked u17
          [z, u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16] f18t
    | _ => st

def redF18Packed (f18t : List ℤ) (A : List (List (List ℤ))) : List (List (List ℤ)) :=
  forceNat (((sumNatAbs3DAcc A 0) <<< 1160) + 1) fun bnd =>
  forceNat (findHalfBits bnd) fun halfBits =>
  forceNat (1 <<< halfBits) fun M =>
  forceNat (halfBits + 1) fun b =>
  forceVecS (A.map (fun P => packTreeShift 9 b (flatMat15x18 15 P))) fun zs =>
  forceVecS (redF18PackedFold f18t zs) fun remZs =>
  forceInt (packTreeShift 9 b (List.replicate 270 (.ofNat M))) fun bias =>
  remZs.map (fun z =>
    forceNat (Int.add z bias).toNat fun uNat =>
      unflatMat18 15 (unpackShiftAcc (.ofNat M) b 9 270 uNat []))

def redF18FlatStep (w : List ℤ) (st : List (List ℤ)) : List (List ℤ) :=
  let w17 := st.getD 17 []
  List.zipWith (fun r f => List.zipWith (fun a b => a - f * b) r w17) (w :: st.take 17) f18IntTail

def redF18FlatFold : List (List ℤ) → List (List ℤ)
  | [] => List.replicate 18 (List.replicate 270 0)
  | w :: ws => redF18FlatStep w (redF18FlatFold ws)

lemma f18IntTail_length : f18IntTail.length = 18 := rfl

lemma redF18FlatFold_shape :
    ∀ (ws : List (List ℤ)), (∀ w ∈ ws, w.length = 270) →
      (redF18FlatFold ws).length = 18 ∧ ∀ u ∈ redF18FlatFold ws, u.length = 270
  | [], _ => by simp [redF18FlatFold]
  | w :: ws, hw => by
    obtain ⟨hlen, hu⟩ := redF18FlatFold_shape ws (fun x hx => hw x (List.mem_cons_of_mem w hx))
    have hw270 : w.length = 270 := hw w List.mem_cons_self
    have hw17 : ((redF18FlatFold ws).getD 17 []).length = 270 := by
      have hlt : 17 < (redF18FlatFold ws).length := by omega
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hu _ (List.getElem_mem hlt)
    have htake_len : ((redF18FlatFold ws).take 17).length = 17 :=
      List.length_take_of_le (by omega)
    have hcons_mem : ∀ r ∈ w :: (redF18FlatFold ws).take 17, r.length = 270 := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hrt
      · exact hw270
      · exact hu r (List.mem_of_mem_take hrt)
    refine ⟨?_, ?_⟩
    · simp [redF18FlatFold, redF18FlatStep, htake_len, f18IntTail_length]
    · intro u hmem
      simp only [redF18FlatFold, redF18FlatStep] at hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, rfl⟩
      simp only [List.getElem_zipWith]
      rw [List.length_zipWith, hcons_mem _ (List.getElem_mem _), hw17, min_self]

lemma evalIntPoly_replicate_zero : ∀ (n : ℕ) (X : ℤ),
    evalIntPoly (Int.cast : ℤ → ℤ) (List.replicate n 0) X = 0
  | 0, _ => rfl
  | n + 1, X => by simp [List.replicate_succ, evalIntPoly, evalIntPoly_replicate_zero n X]

lemma evalIntPoly_zipWith_sub_mul (f X : ℤ) :
    ∀ (r q : List ℤ), r.length = q.length →
      evalIntPoly (Int.cast : ℤ → ℤ) (List.zipWith (fun a b => a - f * b) r q) X =
        evalIntPoly (Int.cast : ℤ → ℤ) r X - f * evalIntPoly (Int.cast : ℤ → ℤ) q X
  | [], [], _ => by simp [evalIntPoly]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | a :: as, b :: bs, h => by
    simp only [List.zipWith_cons_cons, evalIntPoly,
      evalIntPoly_zipWith_sub_mul f X as bs (by simpa using h)]
    push_cast
    ring

lemma redF18PackedFold_eq_map_eval (X : ℤ) :
    ∀ (ws : List (List ℤ)), (∀ w ∈ ws, w.length = 270) →
      redF18PackedFold f18IntTail (ws.map (fun w => evalIntPoly (Int.cast : ℤ → ℤ) w X)) =
        (redF18FlatFold ws).map (fun u => evalIntPoly (Int.cast : ℤ → ℤ) u X)
  | [], _ => by
    simp only [List.map_nil, redF18PackedFold, redF18FlatFold, List.map_replicate,
      evalIntPoly_replicate_zero]
    rfl
  | w :: ws, hw => by
    have ih := redF18PackedFold_eq_map_eval X ws (fun x hx => hw x (List.mem_cons_of_mem w hx))
    obtain ⟨hlen, hu⟩ := redF18FlatFold_shape ws (fun x hx => hw x (List.mem_cons_of_mem w hx))
    have hw270 : w.length = 270 := hw w List.mem_cons_self
    simp only [List.map_cons, redF18PackedFold, forceVecS_eq, ih, redF18FlatFold]
    rcases hst : redF18FlatFold ws with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5,
      _ | ⟨v6, _ | ⟨v7, _ | ⟨v8, _ | ⟨v9, _ | ⟨v10, _ | ⟨v11, _ | ⟨v12, _ | ⟨v13, _ | ⟨v14,
      _ | ⟨v15, _ | ⟨v16, _ | ⟨v17, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (rw [hst] at hlen; simp at hlen; done)
    rw [hst] at hu
    have hv17 : v17.length = 270 := hu v17 (by simp)
    set Rs := [w, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]
    have hcons : ∀ r ∈ Rs, r.length = 270 := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hw270
      · exact hu r (List.mem_append_left [v17] hr')
    dsimp only [List.map, redF18FlatStep, List.getD, List.take,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [isZeroIntFast_eq, zipSubScalarPacked_eq]
    have hRs_len : Rs.length = 18 := rfl
    have hzip_eval :
        List.zipWith (fun r f => r - f * evalIntPoly (Int.cast : ℤ → ℤ) v17 X)
          (Rs.map (fun u => evalIntPoly (Int.cast : ℤ → ℤ) u X)) f18IntTail =
        (List.zipWith (fun r f => List.zipWith (fun a b => a - f * b) r v17) Rs f18IntTail).map
          (fun u => evalIntPoly (Int.cast : ℤ → ℤ) u X) := by
      apply List.ext_getElem (by simp [hRs_len, f18IntTail_length])
      intro k hk1 hk2
      have hkR : k < Rs.length := by simpa [hRs_len, f18IntTail_length] using hk1
      have hkf : k < f18IntTail.length := by simpa [hRs_len, f18IntTail_length] using hk1
      simp only [List.getElem_zipWith, List.getElem_map]
      exact (evalIntPoly_zipWith_sub_mul f18IntTail[k] X Rs[k] v17
        ((hcons Rs[k] (List.getElem_mem hkR)).trans hv17.symm)).symm
    have hmap_Rs :
        [evalIntPoly (Int.cast : ℤ → ℤ) w X, evalIntPoly (Int.cast : ℤ → ℤ) v0 X,
         evalIntPoly (Int.cast : ℤ → ℤ) v1 X, evalIntPoly (Int.cast : ℤ → ℤ) v2 X,
         evalIntPoly (Int.cast : ℤ → ℤ) v3 X, evalIntPoly (Int.cast : ℤ → ℤ) v4 X,
         evalIntPoly (Int.cast : ℤ → ℤ) v5 X, evalIntPoly (Int.cast : ℤ → ℤ) v6 X,
         evalIntPoly (Int.cast : ℤ → ℤ) v7 X, evalIntPoly (Int.cast : ℤ → ℤ) v8 X,
         evalIntPoly (Int.cast : ℤ → ℤ) v9 X, evalIntPoly (Int.cast : ℤ → ℤ) v10 X,
         evalIntPoly (Int.cast : ℤ → ℤ) v11 X, evalIntPoly (Int.cast : ℤ → ℤ) v12 X,
         evalIntPoly (Int.cast : ℤ → ℤ) v13 X, evalIntPoly (Int.cast : ℤ → ℤ) v14 X,
         evalIntPoly (Int.cast : ℤ → ℤ) v15 X, evalIntPoly (Int.cast : ℤ → ℤ) v16 X] =
        Rs.map (fun u => evalIntPoly (Int.cast : ℤ → ℤ) u X) := rfl
    rw [hmap_Rs]
    split_ifs with hz17
    · have hev0 : evalIntPoly (Int.cast : ℤ → ℤ) v17 X = 0 := beq_iff_eq.mp hz17
      rw [← hzip_eval, hev0]
      apply List.ext_getElem (by simp [hRs_len, f18IntTail_length])
      intro k hk1 _
      simp
    · exact hzip_eval

lemma f18IntTail_lyapunov_bound :
    ∀ r < 18, (f18IntTail.getD r 0).natAbs * 2 ^ (32 * r) ≤ 2 ^ (32 * 17 + 32) := by
  have h : (List.range 18).all
      (fun r => decide ((f18IntTail.getD r 0).natAbs * 2 ^ (32 * r) ≤ 2 ^ (32 * 17 + 32))) = true := by
    decide
  intro r hr
  have hall := List.all_eq_true.mp h r (List.mem_range.mpr hr)
  exact of_decide_eq_true hall

lemma redF18FlatFold_lyapunov (S : ℕ) :
    ∀ (ws : List (List ℤ)),
      (∀ w ∈ ws, w.length = 270 ∧ ∀ x ∈ w, x.natAbs ≤ S) →
      ∀ r < 18, ∀ l < 270,
        (((redF18FlatFold ws).getD r []).getD l 0).natAbs * 2 ^ (32 * r) ≤
          S * 2 ^ (33 * ws.length)
  | [], _, r, hr, l, hl => by
    have hget1 : (List.replicate 18 (List.replicate 270 (0 : ℤ))).getD r [] =
        List.replicate 270 (0 : ℤ) := by
      simp only [List.getD, List.getElem?_replicate, hr, ↓reduceIte, Option.getD_some]
    have hget2 : (List.replicate 270 (0 : ℤ)).getD l 0 = 0 := by
      simp only [List.getD, List.getElem?_replicate, hl, ↓reduceIte, Option.getD_some]
    simp only [redF18FlatFold, hget1, hget2, Int.natAbs_zero, Nat.zero_mul, Nat.zero_le]
  | w :: ws, hw, r, hr, l, hl => by
    have hw_rest : ∀ u ∈ ws, u.length = 270 ∧ ∀ x ∈ u, x.natAbs ≤ S :=
      fun u hu => hw u (List.mem_cons_of_mem w hu)
    have ih := redF18FlatFold_lyapunov S ws hw_rest
    obtain ⟨hw_len, hw_bnd⟩ := hw w List.mem_cons_self
    obtain ⟨hst_len, hst_u⟩ := redF18FlatFold_shape ws (fun u hu => (hw_rest u hu).1)
    set st := redF18FlatFold ws
    set w17 := st.getD 17 []
    have hw17_len : w17.length = 270 := by
      have h17 : 17 < st.length := by omega
      simp only [w17, List.getD, List.getElem?_eq_getElem h17, Option.getD_some]
      exact hst_u _ (List.getElem_mem h17)
    set Rs := w :: st.take 17
    have hRs_len : Rs.length = 18 := by
      simp [Rs, List.length_take_of_le (by omega : 17 ≤ st.length)]
    have hRr_len : (Rs.getD r []).length = 270 := by
      cases r with
      | zero => simpa [Rs, List.getD] using hw_len
      | succ m =>
        have hm17 : m < 17 := by omega
        have hm_st : m < st.length := by omega
        have hget : Rs.getD (m + 1) [] = st[m] := by
          simp [Rs, List.getD, hm17, List.getElem?_eq_getElem hm_st]
        rw [hget]
        exact hst_u _ (List.getElem_mem hm_st)
    have hentry :
        (((redF18FlatFold (w :: ws)).getD r []).getD l 0) =
          (Rs.getD r []).getD l 0 - f18IntTail.getD r 0 * w17.getD l 0 := by
      have hr_Rs : r < Rs.length := by omega
      have hr_f : r < f18IntTail.length := by change r < 18; exact hr
      have hrow : (redF18FlatFold (w :: ws)).getD r [] =
          List.zipWith (fun a b => a - f18IntTail[r] * b) Rs[r] w17 := by
        change (List.zipWith (fun u f => List.zipWith (fun a b => a - f * b) u w17) Rs f18IntTail)[r]?.getD [] = _
        simp [List.getElem?_zipWith, List.getElem?_eq_getElem hr_Rs, List.getElem?_eq_getElem hr_f]
      rw [hrow]
      have hRs_eq : Rs.getD r [] = Rs[r] := by simp [List.getD, List.getElem?_eq_getElem hr_Rs]
      have hf_eq : f18IntTail.getD r 0 = f18IntTail[r] := by
        simp [List.getD, List.getElem?_eq_getElem hr_f]
      rw [hRs_eq, hf_eq]
      have hl_Rs : l < Rs[r].length := by rw [← hRs_eq, hRr_len]; exact hl
      have hl_w17 : l < w17.length := by rw [hw17_len]; exact hl
      have hl_z : l < (List.zipWith (fun a b => a - f18IntTail[r] * b) Rs[r] w17).length := by
        simp [hl_Rs, hl_w17]
      simp [List.getD, List.getElem?_eq_getElem hl_z, List.getElem?_eq_getElem hl_Rs,
        List.getElem?_eq_getElem hl_w17]
    rw [hentry]
    have htri : ((Rs.getD r []).getD l 0 - f18IntTail.getD r 0 * w17.getD l 0).natAbs ≤
        ((Rs.getD r []).getD l 0).natAbs +
          (f18IntTail.getD r 0).natAbs * (w17.getD l 0).natAbs := by
      calc ((Rs.getD r []).getD l 0 - f18IntTail.getD r 0 * w17.getD l 0).natAbs
          ≤ ((Rs.getD r []).getD l 0).natAbs + (f18IntTail.getD r 0 * w17.getD l 0).natAbs := by
              simpa [sub_eq_add_neg] using
                Int.natAbs_add_le ((Rs.getD r []).getD l 0) (-(f18IntTail.getD r 0 * w17.getD l 0))
        _ = ((Rs.getD r []).getD l 0).natAbs +
              (f18IntTail.getD r 0).natAbs * (w17.getD l 0).natAbs := by rw [Int.natAbs_mul]
    have hterm1 : ((Rs.getD r []).getD l 0).natAbs * 2 ^ (32 * r) ≤
        S * 2 ^ (33 * ws.length + 32) := by
      cases r with
      | zero =>
        have hwl : l < w.length := hw_len ▸ hl
        have hmem : w.getD l 0 ∈ w := by
          simp only [List.getD, List.getElem?_eq_getElem hwl, Option.getD_some]
          exact List.getElem_mem hwl
        have hb0 : (w.getD l 0).natAbs ≤ S := hw_bnd _ hmem
        have h1 : 1 ≤ 2 ^ (33 * ws.length + 32) := Nat.one_le_two_pow
        simpa [Rs, List.getD] using Nat.mul_le_mul hb0 h1
      | succ m =>
        have hm17 : m < 17 := by omega
        have hm_st : m < st.length := by omega
        have hget : Rs.getD (m + 1) [] = st.getD m [] := by
          simp [Rs, List.getD, hm17, List.getElem?_eq_getElem hm_st]
        rw [hget, show 32 * (m + 1) = 32 * m + 32 by omega, pow_add, ← Nat.mul_assoc]
        have ihm := ih m (by omega) l hl
        calc ((st.getD m []).getD l 0).natAbs * 2 ^ (32 * m) * 2 ^ 32
            ≤ (S * 2 ^ (33 * ws.length)) * 2 ^ 32 := Nat.mul_le_mul_right _ ihm
          _ = S * 2 ^ (33 * ws.length + 32) := by rw [Nat.mul_assoc, ← pow_add]
    have hterm2 : (f18IntTail.getD r 0).natAbs * (w17.getD l 0).natAbs * 2 ^ (32 * r) ≤
        S * 2 ^ (33 * ws.length + 32) := by
      have hf := f18IntTail_lyapunov_bound r hr
      have ih17 := ih 17 (by decide) l hl
      calc (f18IntTail.getD r 0).natAbs * (w17.getD l 0).natAbs * 2 ^ (32 * r)
          = ((f18IntTail.getD r 0).natAbs * 2 ^ (32 * r)) * (w17.getD l 0).natAbs := by ring
        _ ≤ 2 ^ (32 * 17 + 32) * (w17.getD l 0).natAbs := Nat.mul_le_mul_right _ hf
        _ = 2 ^ 32 * ((w17.getD l 0).natAbs * 2 ^ (32 * 17)) := by rw [pow_add]; ring
        _ ≤ 2 ^ 32 * (S * 2 ^ (33 * ws.length)) := Nat.mul_le_mul_left _ ih17
        _ = S * 2 ^ (33 * ws.length + 32) := by
              rw [← Nat.mul_left_comm, ← pow_add, Nat.add_comm 32 (33 * ws.length)]
    calc (((Rs.getD r []).getD l 0 - f18IntTail.getD r 0 * w17.getD l 0).natAbs) * 2 ^ (32 * r)
        ≤ (((Rs.getD r []).getD l 0).natAbs +
            (f18IntTail.getD r 0).natAbs * (w17.getD l 0).natAbs) * 2 ^ (32 * r) :=
          Nat.mul_le_mul_right _ htri
      _ = ((Rs.getD r []).getD l 0).natAbs * 2 ^ (32 * r) +
            (f18IntTail.getD r 0).natAbs * (w17.getD l 0).natAbs * 2 ^ (32 * r) := Nat.add_mul _ _ _
      _ ≤ S * 2 ^ (33 * ws.length + 32) + S * 2 ^ (33 * ws.length + 32) :=
          Nat.add_le_add hterm1 hterm2
      _ = S * 2 ^ (33 * (ws.length + 1)) := by
          rw [show 33 * (ws.length + 1) = (33 * ws.length + 32) + 1 by omega, pow_succ]
          ring

lemma flatMat15x18_length_and_bound (P : List (List ℤ)) :
    (flatMat15x18 15 P).length = 270 ∧
    ∀ x ∈ flatMat15x18 15 P, x.natAbs ≤ sumNatAbs2D P := by
  rw [flatMat15x18_eq_flatten]
  obtain ⟨hlen, hrows⟩ := padMatRows_shape 15 P
  refine ⟨?_, ?_⟩
  · have hgen : ∀ (M : List (List ℤ)), (∀ v ∈ M, v.length = 18) → M.flatten.length = 18 * M.length := by
      intro M
      induction M with
      | nil => intro _; rfl
      | cons v vs ih =>
        intro hv
        simp only [List.flatten_cons, List.length_append, List.length_cons,
          hv v List.mem_cons_self, ih (fun w hw => hv w (List.mem_cons_of_mem v hw))]
        omega
    rw [hgen _ hrows, hlen]
  · intro x hx
    rcases List.mem_flatten.mp hx with ⟨row, hrow, hx_row⟩
    rcases List.mem_iff_getElem.mp hrow with ⟨j, hj, rfl⟩
    have hj15 : j < 15 := hlen ▸ hj
    have hrow_eq : (padMatRows 15 P)[j] = padVec18 18 (P.getD j []) := by
      have hg := getD_padMatRows 15 P j hj15
      simpa [List.getD, List.getElem?_eq_getElem hj] using hg
    rw [hrow_eq] at hx_row
    rcases List.mem_iff_getElem.mp hx_row with ⟨i, hi, rfl⟩
    have hi18 : i < 18 := (padVec18_length 18 _) ▸ hi
    have hx_eq : (padVec18 18 (P.getD j []))[i] = (P.getD j []).getD i 0 := by
      have hg := getD_padVec18 18 (P.getD j []) i hi18
      change (padVec18 18 (P.getD j []))[i]?.getD 0 = (P.getD j []).getD i 0 at hg
      rw [List.getElem?_eq_getElem hi] at hg
      exact hg
    rw [hx_eq]
    exact le_trans (natAbs_getD_le_sumNatAbs _ i) (sumNatAbs_getD_le_sumNatAbs2D P j)

theorem redF18Packed_eq_flatFold (A : List (List (List ℤ))) (hA : A.length ≤ 35) :
    redF18Packed f18IntTail A =
      (redF18FlatFold (A.map (flatMat15x18 15))).map (unflatMat18 15) := by
  unfold redF18Packed
  simp only [forceNat_eq, forceVecS_eq, forceInt_eq, sumNatAbs3DAcc_eq, zero_add]
  set S := sumNatAbs3D A
  set bnd := (S <<< 1160) + 1
  set halfBits := findHalfBits bnd
  set b := halfBits + 1
  set ws := A.map (flatMat15x18 15)
  have hws : ∀ w ∈ ws, w.length = 270 ∧ ∀ x ∈ w, x.natAbs ≤ S := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨P, hP, rfl⟩
    obtain ⟨hl, hb⟩ := flatMat15x18_length_and_bound P
    exact ⟨hl, fun x hx => le_trans (hb x hx) (sumNatAbs2D_mem_le_sumNatAbs3D hP)⟩
  have hpack_map :
      A.map (fun P => packTreeShift 9 b (flatMat15x18 15 P)) =
        ws.map (fun w => evalIntPoly (Int.cast : ℤ → ℤ) w ((1 <<< b : ℕ) : ℤ)) := by
    simp only [ws, List.map_map]
    apply List.map_congr_left
    intro P _
    dsimp only [Function.comp_apply]
    rw [packTreeShift_eq, evalIntPoly_id_packTreeAux]
  rw [hpack_map, redF18PackedFold_eq_map_eval _ ws (fun w hw => (hws w hw).1), List.map_map]
  obtain ⟨hst_len, hst_u⟩ := redF18FlatFold_shape ws (fun w hw => (hws w hw).1)
  have hbnd_lt : S * 2 ^ 1155 < 1 <<< halfBits := by
    rw [shiftLeft_one_eq_two_pow]
    have h1 : S * 2 ^ 1155 ≤ S * 2 ^ 1160 :=
      Nat.mul_le_mul_left S (Nat.pow_le_pow_right (by decide) (by decide))
    have h2 : S * 2 ^ 1160 < bnd := by
      dsimp only [bnd]; rw [Nat.shiftLeft_eq]; omega
    exact lt_of_le_of_lt h1 (lt_trans h2 (lt_two_pow_findHalfBits bnd))
  apply List.map_congr_left
  intro u hu
  dsimp only [Function.comp_apply]
  congr 1
  apply unpackShiftAcc_evalIntPoly_eq 9 halfBits 270 u (hst_u u hu) (by decide) _ _ rfl
  intro x hx
  rcases List.mem_iff_getElem.mp hu with ⟨r, hr, rfl⟩
  rcases List.mem_iff_getElem.mp hx with ⟨l, hl, rfl⟩
  have hr18 : r < 18 := hst_len ▸ hr
  have hl270 : l < 270 := (hst_u _ hu) ▸ hl
  have hly := redF18FlatFold_lyapunov S ws hws r hr18 l hl270
  have hget_eq : (((redF18FlatFold ws).getD r []).getD l 0) = (redF18FlatFold ws)[r][l] := by
    simp [List.getD, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hl]
  rw [hget_eq] at hly
  have hpow_pos : 1 ≤ 2 ^ (32 * r) := Nat.one_le_two_pow
  have hws_le : 33 * ws.length ≤ 1155 := by
    have : ws.length ≤ 35 := by simpa [ws] using hA
    omega
  have hle_S : ((redF18FlatFold ws)[r][l]).natAbs ≤ S * 2 ^ 1155 := by
    calc ((redF18FlatFold ws)[r][l]).natAbs
        ≤ ((redF18FlatFold ws)[r][l]).natAbs * 2 ^ (32 * r) := Nat.le_mul_of_pos_right _ hpow_pos
      _ ≤ S * 2 ^ (33 * ws.length) := hly
      _ ≤ S * 2 ^ 1155 := Nat.mul_le_mul_left S (Nat.pow_le_pow_right (by decide) hws_le)
  exact lt_of_le_of_lt hle_S hbnd_lt

lemma splitAtS_take_drop {T α : Type*} (m : ℕ) (u : List T) (hm : m ≤ u.length)
    (k : List T → List T → α) :
    splitAtS m u [] k = k (u.take m) (u.drop m) := by
  have h1 : (u.take m).length = m := List.length_take_of_le hm
  have h2 := splitAtS_append_exact (u.take m) (u.drop m) [] k
  rw [h1, List.take_append_drop, List.reverse_nil, List.nil_append] at h2
  exact h2

lemma unflatMat18_shape : ∀ (n : ℕ) (u : List ℤ),
    u.length = 18 * n →
    (unflatMat18 n u).length = n ∧ ∀ v ∈ unflatMat18 n u, v.length = 18
  | 0, _, _ => by simp [unflatMat18]
  | n + 1, u, hu => by
    rw [unflatMat18, splitAtS_take_drop 18 u (by omega)]
    have htake : (u.take 18).length = 18 := List.length_take_of_le (by omega)
    have hdrop : (u.drop 18).length = 18 * n := by simp [hu]; omega
    obtain ⟨hl, hv⟩ := unflatMat18_shape n (u.drop 18) hdrop
    refine ⟨by simp [hl], ?_⟩
    intro v hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact htake
    · exact hv v hm

lemma unflatMat18_zipWith_sub_mul (f : ℤ) :
    ∀ (n : ℕ) (u q : List ℤ), u.length = 18 * n → q.length = 18 * n →
      unflatMat18 n (List.zipWith (fun a b => a - f * b) u q) =
        poly2DSub (unflatMat18 n u) (poly2DScaleZ f (unflatMat18 n q))
  | 0, _, _, _, _ => by simp [unflatMat18, poly2DSub, poly2DAdd, poly2DNeg, poly2DScaleZ]
  | n + 1, u, q, hu, hq => by
    set z := List.zipWith (fun a b => a - f * b) u q
    have hz_len : z.length = 18 * (n + 1) := by simp [z, hu, hq]
    have htu : (u.take 18).length = 18 := List.length_take_of_le (by omega)
    have htq : (q.take 18).length = 18 := List.length_take_of_le (by omega)
    rw [unflatMat18, splitAtS_take_drop 18 z (by omega),
      unflatMat18, splitAtS_take_drop 18 u (by omega),
      unflatMat18, splitAtS_take_drop 18 q (by omega)]
    have htake_zip : z.take 18 =
        intVecAdd (u.take 18) (intVecNeg (intVecScale f (q.take 18))) := by
      have h1 : z.take 18 = List.zipWith (fun a b => a - f * b) (u.take 18) (q.take 18) := by
        simp [z, List.take_zipWith]
      rw [h1]
      have hvec : ∀ (a b : List ℤ), a.length = b.length →
          List.zipWith (fun x y => x - f * y) a b = intVecAdd a (intVecNeg (intVecScale f b)) := by
        intro a
        induction a with
        | nil => intro b hb; cases b <;> simp at hb ⊢; rfl
        | cons x xs ih =>
          intro b hb
          rcases b with _ | ⟨y, ys⟩
          · simp at hb
          · simp only [List.zipWith_cons_cons, intVecScale, intVecNeg, intVecAdd, List.cons.injEq]
            refine ⟨?_, ih ys (by simpa using hb)⟩
            change x - f * y = x + -(f * y)
            ring
      exact hvec _ _ (by omega)
    have hdrop_zip : z.drop 18 = List.zipWith (fun a b => a - f * b) (u.drop 18) (q.drop 18) := by
      simp [z, List.drop_zipWith]
    rw [htake_zip, hdrop_zip,
      unflatMat18_zipWith_sub_mul f n (u.drop 18) (q.drop 18)
        (by simp [hu]; omega) (by simp [hq]; omega)]
    rfl

lemma redF18Packed_shape (A : List (List (List ℤ))) (hA : A.length ≤ 35) :
    (redF18Packed f18IntTail A).length = 18 ∧
    ∀ U ∈ redF18Packed f18IntTail A, U.length = 15 ∧ ∀ v ∈ U, v.length = 18 := by
  rw [redF18Packed_eq_flatFold A hA]
  set ws := A.map (flatMat15x18 15)
  have hws : ∀ w ∈ ws, w.length = 270 := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨P, _, rfl⟩
    exact (flatMat15x18_length_and_bound P).1
  obtain ⟨hlen, hu⟩ := redF18FlatFold_shape ws hws
  refine ⟨by simp [hlen], ?_⟩
  intro U hU
  rcases List.mem_map.mp hU with ⟨u, hu_mem, rfl⟩
  exact unflatMat18_shape 15 u (hu u hu_mem)

theorem evalL2448_redF18Packed (A : List (List (List ℤ)))
    (hA : A.length ≤ 35) (hrows : ∀ P ∈ A, P.length ≤ 15) :
    evalL2448 (redF18Packed f18IntTail A) = evalL2448 A := by
  rw [redF18Packed_eq_flatFold A hA]
  clear hA
  induction A with
  | nil =>
    set M0 : List (List ℤ) := List.replicate 15 (List.replicate 18 (0 : ℤ))
    have h0 : unflatMat18 15 (List.replicate 270 (0 : ℤ)) = M0 := by
      have hflat : M0.flatten = List.replicate 270 (0 : ℤ) := by decide
      rw [← hflat]
      exact unflatMat18_flatten_eq 15 M0 (by simp [M0]) (by simp [M0])
    have hev_mat0 : evalE144 M0 = 0 :=
      evalE144_zero_of_allZero2D (by decide)
    simp only [List.map_nil, redF18FlatFold, List.map_replicate, h0]
    have hrep : ∀ n : ℕ, evalL2448 (List.replicate n M0) = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp only [List.replicate_succ, evalL2448, hev_mat0, ih, map_zero, mul_zero, add_zero]
    exact hrep 18
  | cons P Ps ih =>
    have hPs : ∀ Q ∈ Ps, Q.length ≤ 15 := fun Q hQ => hrows Q (List.mem_cons_of_mem P hQ)
    have hP15 : P.length ≤ 15 := hrows P List.mem_cons_self
    simp only [List.map_cons, redF18FlatFold]
    set ws := Ps.map (flatMat15x18 15)
    have hws : ∀ w ∈ ws, w.length = 270 := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨Q, _, rfl⟩
      exact (flatMat15x18_length_and_bound Q).1
    obtain ⟨hst_len, hst_u⟩ := redF18FlatFold_shape ws hws
    set st := redF18FlatFold ws
    set wP := flatMat15x18 15 P
    have hwP_len : wP.length = 270 := (flatMat15x18_length_and_bound P).1
    have hwP_unflat : unflatMat18 15 wP = padMatRows 15 P := by
      dsimp only [wP]
      rw [flatMat15x18_eq_flatten]
      obtain ⟨hl, hr⟩ := padMatRows_shape 15 P
      exact unflatMat18_flatten_eq 15 _ hl hr
    set w17 := st.getD 17 []
    have hw17_len : w17.length = 270 := by
      have h17 : 17 < st.length := by omega
      simp only [w17, List.getD, List.getElem?_eq_getElem h17, Option.getD_some]
      exact hst_u _ (List.getElem_mem h17)
    have hstep_map :
        (redF18FlatStep wP st).map (unflatMat18 15) =
          List.zipWith (fun R f => poly2DSub R (poly2DScaleZ f (unflatMat18 15 w17)))
            (padMatRows 15 P :: (st.map (unflatMat18 15)).take 17) f18IntTail := by
      have htake_map : (st.take 17).map (unflatMat18 15) = (st.map (unflatMat18 15)).take 17 := by
        rw [List.map_take]
      set Rs := wP :: st.take 17
      have hRs_u : ∀ r ∈ Rs, r.length = 270 := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hrt
        · exact hwP_len
        · exact hst_u r (List.mem_of_mem_take hrt)
      have hRs_len : Rs.length = 18 := by
        simp [Rs, List.length_take_of_le (by omega : 17 ≤ st.length)]
      have hcons_eq : Rs.map (unflatMat18 15) =
          padMatRows 15 P :: (st.map (unflatMat18 15)).take 17 := by
        simp [Rs, hwP_unflat, htake_map]
      rw [← hcons_eq]
      have hstep_len : (redF18FlatStep wP st).length = 18 := by
        unfold redF18FlatStep
        rw [List.length_zipWith]
        change min Rs.length f18IntTail.length = 18
        rw [hRs_len, f18IntTail_length, min_self]
      apply List.ext_getElem (by simp [hstep_len, hRs_len, f18IntTail_length])
      intro k hk1 hk2
      have hkR : k < Rs.length := by simpa [hstep_len, hRs_len] using hk1
      have hkf : k < f18IntTail.length := by simpa [hstep_len, f18IntTail_length] using hk1
      simp only [redF18FlatStep, List.getElem_map, List.getElem_zipWith]
      exact unflatMat18_zipWith_sub_mul f18IntTail[k] 15 Rs[k] w17
        (hRs_u _ (List.getElem_mem hkR)) hw17_len
    rw [hstep_map]
    set stM := st.map (unflatMat18 15)
    have hstM_len : stM.length = 18 := by simp [stM, hst_len]
    have hQ17 : stM.getD 17 [] = unflatMat18 15 w17 := by
      have h17 : 17 < st.length := by omega
      simp [stM, w17, List.getD, List.getElem?_eq_getElem h17]
    have hsplit : stM = stM.take 17 ++ [unflatMat18 15 w17] := by
      rw [← hQ17]; exact list_eq_take_append_last [] stM hstM_len
    have ht17 : (stM.take 17).length = 17 := List.length_take_of_le (by omega)
    have hstM_eval : evalL2448 stM =
        evalL2448 (stM.take 17) + bL ^ 17 * algebraMap E144 L2448 (evalE144 (unflatMat18 15 w17)) := by
      conv_lhs => rw [hsplit]
      rw [evalL2448_append, ht17]
      simp [evalL2448]
    have hzip_ev : ∀ (Q : List (List ℤ)) (Ms : List (List (List ℤ))) (fs : List ℤ),
        Ms.length = fs.length →
        evalL2448 (List.zipWith (fun R f => poly2DSub R (poly2DScaleZ f Q)) Ms fs) =
          evalL2448 Ms - algebraMap E144 L2448 (evalE144 Q) *
            evalIntPoly (Int.cast : ℤ → L2448) fs bL := by
      intro Q Ms fs
      induction Ms generalizing fs with
      | nil => intro h; cases fs <;> simp at h ⊢; simp [evalL2448, evalIntPoly]
      | cons R Ms' ihM =>
        intro h
        rcases fs with _ | ⟨f, fs'⟩
        · simp at h
        · simp only [List.zipWith_cons_cons, evalL2448, evalE144_poly2DSub,
            evalE144_poly2DScaleZ, map_sub, map_mul, map_intCast, evalIntPoly,
            ihM fs' (by simpa using h)]
          ring
    rw [hzip_ev (unflatMat18 15 w17) (padMatRows 15 P :: stM.take 17) f18IntTail
          (by change (padMatRows 15 P :: stM.take 17).length = 18; simp [ht17]),
      evalIntPoly_f18IntTail_bL]
    simp only [evalL2448, evalE144_padMatRows P hP15]
    rw [← ih hPs]
    change _ = _ + bL * evalL2448 stM
    rw [hstM_eval]
    ring

/-! ## Section 3C: Universal Packed Matrix-Vector Homomorphism & Stage 2 (`redB17Packed`) -/

lemma dotVecPure_map_evalIntPoly (X : ℤ) (col : List ℤ) (hcol : col.length = 18) :
    ∀ (vs : List (List ℤ)),
      dotVecPure col ((List.range 18).map (fun i =>
        evalIntPoly (Int.cast : ℤ → ℤ) (vs.map (fun v => v.getD i 0)) X)) =
      evalIntPoly (Int.cast : ℤ → ℤ) (vs.map (fun v => dotVecPure col v)) X
  | [] => by
    simp only [List.map_nil, evalIntPoly]
    have hrep : (List.range 18).map (fun _ => (0 : ℤ)) = List.replicate 18 0 := rfl
    rw [hrep, dotVecPure_eq_sum]
    apply Finset.sum_eq_zero
    intro i _
    have h0 : (List.replicate 18 (0 : ℤ)).getD i 0 = 0 := by
      simp only [List.getD, List.getElem?_replicate]
      split_ifs <;> rfl
    rw [h0, mul_zero]
  | v :: vs => by
    simp only [List.map_cons, evalIntPoly, Int.cast_id]
    rw [← dotVecPure_map_evalIntPoly X col hcol vs]
    set es := fun i => evalIntPoly (Int.cast : ℤ → ℤ) (vs.map (fun u => u.getD i 0)) X
    have hlhs :
        dotVecPure col ((List.range 18).map (fun i => v.getD i 0 + X * es i)) =
          ∑ i ∈ Finset.range 18, col.getD i 0 * (v.getD i 0 + X * es i) := by
      rw [dotVecPure_eq_sum]
      simp only [List.length_map, List.length_range]
      apply Finset.sum_congr rfl
      intro i hi
      have hi18 : i < 18 := Finset.mem_range.mp hi
      simp [List.getD, hi18]
    have hr1 : dotVecPure col v = ∑ i ∈ Finset.range 18, col.getD i 0 * v.getD i 0 := by
      rw [dotVecPure_comm, dotVecPure_eq_sum, hcol]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hr2 :
        dotVecPure col ((List.range 18).map es) =
          ∑ i ∈ Finset.range 18, col.getD i 0 * es i := by
      rw [dotVecPure_eq_sum]
      simp only [List.length_map, List.length_range]
      apply Finset.sum_congr rfl
      intro i hi
      have hi18 : i < 18 := Finset.mem_range.mp hi
      simp [List.getD, hi18]
    rw [hlhs, hr1, hr2, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

lemma applyMatPacked_transposeMat_evalIntPoly (X : ℤ) (matT : List (List ℤ))
    (vs : List (List ℤ)) (hmat : ∀ col ∈ matT, col.length = 18) :
    applyMatPacked matT ((transposeMat 18 vs).map (fun c => evalIntPoly (Int.cast : ℤ → ℤ) c X)) =
      matT.map (fun col => evalIntPoly (Int.cast : ℤ → ℤ) (vs.map (fun v => dotVecPure col v)) X) := by
  unfold applyMatPacked
  rw [transposeMat_eq_range, List.map_map]
  apply List.map_congr_left
  intro col hcol
  change dotVecAcc col _ 0 = _
  rw [dotVecAcc_eq, zero_add]
  exact dotVecPure_map_evalIntPoly X col (hmat col hcol) vs

def redB17Packed (mGs : List (List (List ℤ))) (st1 : List (List (List ℤ))) :
    List (List (List ℤ)) :=
  match st1 with
  | [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17] =>
    if matAllZeroFast u17 then
      [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]
    else
      let cols17 := transposeMatS 18 (u17.map (padVec18 18))
      forcePoly1DS cols17 fun cols17' =>
      forceNat (((sumNatAbs2DAcc u17 0) <<< 560) + 1) fun bnd =>
      forceNat (findHalfBits bnd) fun halfBits =>
      forceNat (1 <<< halfBits) fun M =>
      forceNat (halfBits + 1) fun b =>
      forceVecS (cols17'.map (packTreeShift 4 b)) fun p17 =>
      forceInt (packTreeShift 4 b (List.replicate 15 (.ofNat M))) fun bias =>
      List.zipWith (fun R matT =>
        forceVecS (applyMatPacked matT p17) fun mp =>
        let colsSub := mp.map (fun z =>
          forceNat (Int.add z bias).toNat fun uNat =>
            unpackShiftAcc (.ofNat M) b 4 15 uNat [])
        matSubDirect R (transposeMatS 15 colsSub))
        [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16] mGs
  | _ => st1.take 17

lemma mGsT_props :
    mGsT.length = 17 ∧
    ∀ matT ∈ mGsT, matT.length = 18 ∧ (∀ col ∈ matT, col.length = 18) ∧ sumNatAbs2D matT ≤ 2 ^ 500 := by
  have h1 : mGsT.length = 17 := by decide
  have h2 : mGsT.all (fun matT =>
      decide (matT.length = 18) &&
      matT.all (fun col => decide (col.length = 18)) &&
      decide (sumNatAbs2D matT ≤ 2 ^ 500)) = true := by decide
  refine ⟨h1, ?_⟩
  intro matT hmem
  have hm := List.all_eq_true.mp h2 matT hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  refine ⟨hm.1.1, ?_, hm.2⟩
  intro col hcol
  exact of_decide_eq_true (List.all_eq_true.mp hm.1.2 col hcol)

lemma sumNatAbs_mem_le_sumNatAbs2D :
    ∀ {v : List ℤ} {P : List (List ℤ)}, v ∈ P → sumNatAbs v ≤ sumNatAbs2D P
  | _, [], h => nomatch h
  | v, w :: ws, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · simp [sumNatAbs2D]
    · have ih := sumNatAbs_mem_le_sumNatAbs2D hm
      simp only [sumNatAbs2D]; omega

lemma matSubDirect_shape_15x18 :
    ∀ (n : ℕ) (R Q : List (List ℤ)),
      R.length = n → (∀ v ∈ R, v.length = 18) →
      Q.length = n → (∀ v ∈ Q, v.length = 18) →
      (matSubDirect R Q).length = n ∧ ∀ v ∈ matSubDirect R Q, v.length = 18
  | 0, [], [], _, _, _, _ => by simp [matSubDirect]
  | n + 1, r :: rs, q :: qs, hR, hr, hQ, hq => by
    obtain ⟨hl, hv⟩ := matSubDirect_shape_15x18 n rs qs
      (by simpa using hR) (fun v hv' => hr v (List.mem_cons_of_mem r hv'))
      (by simpa using hQ) (fun v hv' => hq v (List.mem_cons_of_mem q hv'))
    refine ⟨by simp [matSubDirect, hl], ?_⟩
    intro v hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · rw [length_vecSubDirect, hr r List.mem_cons_self, hq q List.mem_cons_self, max_self]
    · exact hv v hm

lemma redB17Packed_block_eq (u17 : List (List ℤ)) (hu17_len : u17.length = 15)
    (hu17_rows : ∀ v ∈ u17, v.length = 18)
    (matT : List (List ℤ)) (_hmat_len : matT.length = 18)
    (hmat_cols : ∀ col ∈ matT, col.length = 18) (hmat_bnd : sumNatAbs2D matT ≤ 2 ^ 500) :
    let bnd := ((sumNatAbs2D u17) <<< 560) + 1
    let halfBits := findHalfBits bnd
    let M := 1 <<< halfBits
    let b := halfBits + 1
    let p17 := (transposeMat 18 (u17.map (padVec18 18))).map (packTreeShift 4 b)
    let bias := packTreeShift 4 b (List.replicate 15 (.ofNat M))
    let mp := applyMatPacked matT p17
    let colsSub := mp.map (fun z => unpackShiftAcc (.ofNat M) b 4 15 (Int.add z bias).toNat [])
    transposeMat 15 colsSub = u17.map (applyMatPacked matT) := by
  dsimp only
  set S2 := sumNatAbs2D u17
  set bnd := (S2 <<< 560) + 1
  set halfBits := findHalfBits bnd
  set b := halfBits + 1
  set X := ((1 <<< b : ℕ) : ℤ)
  have hpad_u17 : u17.map (padVec18 18) = u17 := by
    conv_rhs => rw [← List.map_id u17]
    apply List.map_congr_left
    intro v hv
    exact padVec18_eq_self 18 v (hu17_rows v hv)
  rw [hpad_u17]
  have hpack_fn : packTreeShift 4 b = fun c => evalIntPoly (Int.cast : ℤ → ℤ) c X := by
    funext c
    rw [packTreeShift_eq, evalIntPoly_id_packTreeAux]
  have hp17_eq :
      (transposeMat 18 u17).map (packTreeShift 4 b) =
        (transposeMat 18 u17).map (fun c => evalIntPoly (Int.cast : ℤ → ℤ) c X) := by
    rw [hpack_fn]
  rw [hp17_eq, applyMatPacked_transposeMat_evalIntPoly X matT u17 hmat_cols, List.map_map]
  have hbnd_lt : 2 ^ 500 * S2 < 1 <<< halfBits := by
    rw [shiftLeft_one_eq_two_pow]
    have h1 : 2 ^ 500 * S2 ≤ S2 * 2 ^ 560 := by
      rw [Nat.mul_comm (2 ^ 500) S2]
      exact Nat.mul_le_mul_left S2 (Nat.pow_le_pow_right (by decide) (by decide))
    have h2 : S2 * 2 ^ 560 < bnd := by
      dsimp only [bnd]; rw [Nat.shiftLeft_eq]; omega
    exact lt_of_le_of_lt h1 (lt_trans h2 (lt_two_pow_findHalfBits bnd))
  have hcolsSub :
      matT.map ((fun z => unpackShiftAcc (.ofNat (1 <<< halfBits)) b 4 15
          (Int.add z (packTreeShift 4 b (List.replicate 15 (.ofNat (1 <<< halfBits))))).toNat []) ∘
        fun col => evalIntPoly (Int.cast : ℤ → ℤ) (u17.map (fun v => dotVecPure col v)) X) =
      matT.map (fun col => u17.map (fun v => dotVecPure col v)) := by
    apply List.map_congr_left
    intro col hcol
    dsimp only [Function.comp_apply]
    apply unpackShiftAcc_evalIntPoly_eq 4 halfBits 15
      (u17.map (fun v => dotVecPure col v)) (by simp [hu17_len]) (by decide) _ _ rfl
    intro w hw
    rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
    have hle : (dotVecPure col v).natAbs ≤ 2 ^ 500 * S2 := by
      calc (dotVecPure col v).natAbs
          ≤ sumNatAbs col * sumNatAbs v := natAbs_dotVecPure_le col v
        _ ≤ sumNatAbs2D matT * S2 :=
            Nat.mul_le_mul (sumNatAbs_mem_le_sumNatAbs2D hcol) (sumNatAbs_mem_le_sumNatAbs2D hv)
        _ ≤ 2 ^ 500 * S2 := Nat.mul_le_mul_right S2 hmat_bnd
    exact lt_of_le_of_lt hle hbnd_lt
  rw [hcolsSub, transposeMat_eq_range]
  apply List.ext_getElem (by simp [hu17_len])
  intro j hj1 hj2
  have hj15 : j < 15 := by simpa using hj1
  have hju : j < u17.length := hu17_len ▸ hj15
  simp only [List.getElem_map, List.getElem_range, List.map_map]
  unfold applyMatPacked
  apply List.map_congr_left
  intro col _
  dsimp only [Function.comp_apply]
  change (u17.map (fun v => dotVecPure col v)).getD j 0 = dotVecAcc col u17[j] 0
  rw [dotVecAcc_eq, zero_add]
  simp [List.getD, List.getElem?_eq_getElem hju]

theorem redB17Packed_shape_and_eval (st1 : List (List (List ℤ)))
    (hst1_len : st1.length = 18)
    (hst1_mat : ∀ U ∈ st1, U.length = 15 ∧ ∀ v ∈ U, v.length = 18) :
    ((redB17Packed mGsT st1).length = 17 ∧
      ∀ U ∈ redB17Packed mGsT st1, U.length = 15 ∧ ∀ v ∈ U, v.length = 18) ∧
    evalL2448 (redB17Packed mGsT st1) = evalL2448 st1 := by
  rcases st1 with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7,
    _ | ⟨u8, _ | ⟨u9, _ | ⟨u10, _ | ⟨u11, _ | ⟨u12, _ | ⟨u13, _ | ⟨u14, _ | ⟨u15, _ | ⟨u16,
    _ | ⟨u17, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hst1_len; done)
  set Us17 := [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]
  have hUs17_shape : ∀ U ∈ Us17, U.length = 15 ∧ ∀ v ∈ U, v.length = 18 :=
    fun U hU => hst1_mat U (List.mem_append_left [u17] hU)
  obtain ⟨hu17_len, hu17_rows⟩ := hst1_mat u17 (by simp)
  have hsplit_eval :
      evalL2448 [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17] =
        evalL2448 Us17 + bL ^ 17 * algebraMap E144 L2448 (evalE144 u17) := by
    have happ : [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17] =
        Us17 ++ [u17] := rfl
    rw [happ, evalL2448_append]
    have hlen17 : Us17.length = 17 := rfl
    rw [hlen17]
    simp [evalL2448]
  have hmGs_ev : mGsT = g17TailOk18.map (fun g => transpose18 (mtOk18.map (contractRowOk18 g))) :=
    mGsT_eq
  obtain ⟨hmGs_len, hmGs_all⟩ := mGsT_props
  generalize hmGs_def : mGsT = mGs at hmGs_ev hmGs_len hmGs_all ⊢
  clear hmGs_def
  unfold redB17Packed
  dsimp only
  rw [matAllZeroFast_eq]
  by_cases hQ0 : allZero2D u17 = true
  · simp only [hQ0, ↓reduceIte]
    refine ⟨⟨rfl, hUs17_shape⟩, ?_⟩
    rw [hsplit_eval, evalE144_zero_of_allZero2D hQ0, map_zero, mul_zero, add_zero]
  · have hQf : allZero2D u17 = false := Bool.eq_false_iff.mpr hQ0
    simp only [hQf, Bool.false_eq_true, ↓reduceIte, forcePoly1DS_eq, forceNat_eq,
      forceVecS_eq, forceInt_eq, transposeMatS_eq, sumNatAbs2DAcc_eq, zero_add]
    have hzip_eq :
        List.zipWith (fun R matT =>
          matSubDirect R (transposeMat 15
            ((applyMatPacked matT
              ((transposeMat 18 (u17.map (padVec18 18))).map
                (packTreeShift 4 (findHalfBits (((sumNatAbs2D u17) <<< 560) + 1) + 1)))).map
              (fun z => unpackShiftAcc
                (.ofNat (1 <<< findHalfBits (((sumNatAbs2D u17) <<< 560) + 1)))
                (findHalfBits (((sumNatAbs2D u17) <<< 560) + 1) + 1) 4 15
                (Int.add z (packTreeShift 4
                  (findHalfBits (((sumNatAbs2D u17) <<< 560) + 1) + 1)
                  (List.replicate 15
                    (.ofNat (1 <<< findHalfBits (((sumNatAbs2D u17) <<< 560) + 1)))))).toNat []))))
          Us17 mGs =
        List.zipWith (fun R matT => matSubDirect R (u17.map (applyMatPacked matT))) Us17 mGs := by
      have hUs_len : Us17.length = 17 := rfl
      apply List.ext_getElem (by rw [List.length_zipWith, List.length_zipWith])
      intro k hk1 hk2
      rw [List.length_zipWith, hUs_len, hmGs_len, min_self] at hk1
      have hkM : k < mGs.length := hmGs_len.symm ▸ hk1
      obtain ⟨hml, hmc, hmb⟩ := hmGs_all mGs[k] (List.getElem_mem hkM)
      simp only [List.getElem_zipWith]
      exact congrArg (matSubDirect Us17[k])
        (redB17Packed_block_eq u17 hu17_len hu17_rows mGs[k] hml hmc hmb)
    rw [hzip_eq]
    have hUs_len : Us17.length = 17 := rfl
    refine ⟨⟨by rw [List.length_zipWith, hUs_len, hmGs_len, min_self], ?_⟩, ?_⟩
    · intro U hU
      rcases List.mem_iff_getElem.mp hU with ⟨k, hk, rfl⟩
      have hk17 : k < 17 := by
        rw [List.length_zipWith, hUs_len, hmGs_len, min_self] at hk
        exact hk
      have hkU : k < Us17.length := hUs_len.symm ▸ hk17
      have hkM : k < mGs.length := hmGs_len.symm ▸ hk17
      obtain ⟨hRl, hRr⟩ := hUs17_shape Us17[k] (List.getElem_mem hkU)
      obtain ⟨hml, _, _⟩ := hmGs_all mGs[k] (List.getElem_mem hkM)
      simp only [List.getElem_zipWith]
      apply matSubDirect_shape_15x18 15 _ _ hRl hRr (by simp [hu17_len])
      intro w hw
      rcases List.mem_map.mp hw with ⟨v, _, rfl⟩
      unfold applyMatPacked
      simp [hml]
    · rw [hsplit_eval, hmGs_ev]
      have hev_mul : ∀ (g : List ℤ),
          evalE144 (u17.map (applyMatPacked (transpose18 (mtOk18.map (contractRowOk18 g))))) =
            algebraMap K18 E144 (evalOk18 g) * evalE144 u17 := by
        intro g
        have hgen : ∀ (Q : List (List ℤ)),
            evalE144 (Q.map (applyMatPacked (transpose18 (mtOk18.map (contractRowOk18 g))))) =
              algebraMap K18 E144 (evalOk18 g) * evalE144 Q := by
          intro Q
          induction Q with
          | nil => simp [evalE144, evalOk18Poly]
          | cons v vs ih =>
            unfold evalE144 at ih ⊢
            simp only [List.map_cons, evalOk18Poly, evalOk18_applyMatPacked, map_mul, ih]
            ring
        exact hgen u17
      have hzip_ev : ∀ (Rs : List (List (List ℤ))) (gs : List (List ℤ)),
          Rs.length = gs.length →
          evalL2448 (List.zipWith (fun R matT => matSubDirect R (u17.map (applyMatPacked matT)))
            Rs (gs.map (fun g => transpose18 (mtOk18.map (contractRowOk18 g))))) =
            evalL2448 Rs - algebraMap E144 L2448 (evalE144 u17) *
              evalL2448 (gs.map (fun g => [g])) := by
        intro Rs gs
        induction Rs generalizing gs with
        | nil => intro h; cases gs <;> simp at h ⊢; simp [evalL2448]
        | cons R Rs' ihR =>
          intro h
          rcases gs with _ | ⟨g, gs'⟩
          · simp at h
          · have hrhs : evalL2448 ((g :: gs').map (fun x => [x])) =
                algebraMap E144 L2448 (algebraMap K18 E144 (evalOk18 g)) +
                  bL * evalL2448 (gs'.map (fun x => [x])) := by
              simp [evalL2448, evalE144, evalOk18Poly]
            rw [hrhs, List.map_cons, List.zipWith_cons_cons, evalL2448, evalL2448,
              ihR gs' (by simpa using h)]
            simp only [matSubDirect_eq, evalE144_poly2DSub, hev_mul, map_sub, map_mul]
            ring
      rw [hzip_ev Us17 g17TailOk18 (hUs_len.trans g17TailOk18_length.symm), evalL2448_g17TailOk18]
      ring

/-! ## Section 3D: Stage 3 (`mapE144RedPacked`), Guarded `l2448RedPacked`, and Checkpoints -/

def isMat18Bound (B : ℕ) (matT : List (List ℤ)) : Prop :=
  matT.length = 18 ∧ (∀ col ∈ matT, col.length = 18) ∧ sumNatAbs2D matT ≤ B

lemma mCT_props :
    isMat18Bound (2 ^ (58 * 8)) mC0T ∧
    isMat18Bound (2 ^ (58 * 6)) mC2T ∧
    isMat18Bound (2 ^ (58 * 4)) mC4T ∧
    isMat18Bound (2 ^ (58 * 2)) mC6T := by
  have checkMat (B : ℕ) (m : List (List ℤ)) :
      (decide (m.length = 18) && m.all (fun col => decide (col.length = 18)) &&
        decide (sumNatAbs2D m ≤ B)) = true → isMat18Bound B m := by
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, fun col hc => of_decide_eq_true (List.all_eq_true.mp h.1.2 col hc), h.2⟩
  exact ⟨checkMat _ mC0T (by decide), checkMat _ mC2T (by decide),
         checkMat _ mC4T (by decide), checkMat _ mC6T (by decide)⟩

def e144PackedFold (m0 m2 m4 m6 : List (List ℤ)) :
    List (List ℤ) → List (List ℤ)
  | [] => List.replicate 8 (List.replicate 18 (.ofNat 0))
  | c :: cs =>
    forcePoly1DS (e144PackedFold m0 m2 m4 m6 cs) fun st =>
    match st with
    | [u0, u1, u2, u3, u4, u5, u6, u7] =>
      if vecAllZeroFast u7 then [c, u0, u1, u2, u3, u4, u5, u6]
      else
        [vecSubDirect c  (applyMatPacked m0 u7), u0,
         vecSubDirect u1 (applyMatPacked m2 u7), u2,
         vecSubDirect u3 (applyMatPacked m4 u7), u4,
         vecSubDirect u5 (applyMatPacked m6 u7), u6]
    | _ => st

def mapE144RedPacked (m0 m2 m4 m6 : List (List ℤ)) (st2 : List (List (List ℤ))) :
    List (List (List ℤ)) :=
  forceNat (((sumNatAbs3DAcc st2 0) <<< 900) + 1) fun bnd =>
  forceNat (findHalfBits bnd) fun halfBits =>
  forceNat (1 <<< halfBits) fun M =>
  forceNat (halfBits + 1) fun b =>
  let byZ := transpose3D 15 st2
  let zsp := byZ.map (fun yVecs17 =>
    (transposeMatS 18 yVecs17).map (packTreeShift 5 b))
  forcePoly1DS zsp fun zsp' =>
  forcePoly1DS (e144PackedFold m0 m2 m4 m6 zsp') fun rem8 =>
  forceInt (packTreeShift 5 b (List.replicate 17 (.ofNat M))) fun bias =>
  let unpackedByZ := rem8.map (fun w18 =>
    let cols18 := w18.map (fun z =>
      forceNat (Int.add z bias).toNat fun uNat =>
        unpackShiftAcc (.ofNat M) b 5 17 uNat [])
    transposeMatS 17 cols18)
  forcePoly2DS unpackedByZ fun uByZ =>
  transpose3D 17 uByZ

def e144PadStep (m0 m2 m4 m6 : List (List ℤ)) (c : List ℤ) (st : List (List ℤ)) : List (List ℤ) :=
  let u7 := st.getD 7 []
  [vecSubDirect c               (applyMatPacked m0 u7), st.getD 0 [],
   vecSubDirect (st.getD 1 []) (applyMatPacked m2 u7), st.getD 2 [],
   vecSubDirect (st.getD 3 []) (applyMatPacked m4 u7), st.getD 4 [],
   vecSubDirect (st.getD 5 []) (applyMatPacked m6 u7), st.getD 6 []]

def e144PadFold (m0 m2 m4 m6 : List (List ℤ)) : List (List ℤ) → List (List ℤ)
  | [] => List.replicate 8 (List.replicate 18 0)
  | c :: cs => e144PadStep m0 m2 m4 m6 c (e144PadFold m0 m2 m4 m6 cs)

lemma e144PadFold_shape {m0 m2 m4 m6 : List (List ℤ)}
    (hm0 : m0.length = 18) (hm2 : m2.length = 18) (hm4 : m4.length = 18) (hm6 : m6.length = 18) :
    ∀ (P : List (List ℤ)), (∀ c ∈ P, c.length = 18) →
      (e144PadFold m0 m2 m4 m6 P).length = 8 ∧
      ∀ u ∈ e144PadFold m0 m2 m4 m6 P, u.length = 18
  | [], _ => by simp [e144PadFold]
  | c :: cs, hP => by
    obtain ⟨hlen, hu⟩ := e144PadFold_shape hm0 hm2 hm4 hm6 cs
      (fun v hv => hP v (List.mem_cons_of_mem c hv))
    have hc18 : c.length = 18 := hP c List.mem_cons_self
    have hget18 : ∀ r < 8, ((e144PadFold m0 m2 m4 m6 cs).getD r []).length = 18 := by
      intro r hr
      have hlt : r < (e144PadFold m0 m2 m4 m6 cs).length := hlen.symm ▸ hr
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hu _ (List.getElem_mem hlt)
    have happ18 : ∀ {m : List (List ℤ)} (hm : m.length = 18) (v : List ℤ),
        (applyMatPacked m v).length = 18 := by
      intro m hm v; unfold applyMatPacked; simp [hm]
    refine ⟨rfl, ?_⟩
    intro u hmem
    simp only [e144PadFold, e144PadStep, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [length_vecSubDirect, hc18, happ18 hm0, max_self]
    · exact hget18 0 (by decide)
    · rw [length_vecSubDirect, hget18 1 (by decide), happ18 hm2, max_self]
    · exact hget18 2 (by decide)
    · rw [length_vecSubDirect, hget18 3 (by decide), happ18 hm4, max_self]
    · exact hget18 4 (by decide)
    · rw [length_vecSubDirect, hget18 5 (by decide), happ18 hm6, max_self]
    · exact hget18 6 (by decide)

lemma evalE144_e144PadFold :
    ∀ (P : List (List ℤ)), evalE144 (e144PadFold mC0T mC2T mC4T mC6T P) = evalE144 P
  | [] => by
    have hz0 : intVecAllZero (List.replicate 18 (0 : ℤ)) = true := by decide
    have hev0 : evalOk18 (List.replicate 18 (0 : ℤ)) = 0 := evalOk18_eq_zero_of_allZero hz0
    unfold e144PadFold evalE144
    change evalOk18Poly [List.replicate 18 0, List.replicate 18 0, List.replicate 18 0,
      List.replicate 18 0, List.replicate 18 0, List.replicate 18 0,
      List.replicate 18 0, List.replicate 18 0] betaE = evalOk18Poly [] betaE
    simp only [evalOk18Poly, hev0, map_zero, mul_zero, add_zero]
  | c :: cs => by
    have ih := evalE144_e144PadFold cs
    have hlen8 : ∀ (Q : List (List ℤ)), (e144PadFold mC0T mC2T mC4T mC6T Q).length = 8 := by
      intro Q; induction Q <;> rfl
    have hst_len := hlen8 cs
    simp only [e144PadFold]
    rcases hst : e144PadFold mC0T mC2T mC4T mC6T cs with
      _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (rw [hst] at hst_len; simp at hst_len; done)
    rw [hst] at ih
    dsimp only [e144PadStep, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some]
    unfold evalE144 at ih ⊢
    conv_rhs => rw [evalOk18Poly, ← ih]
    simp only [evalOk18Poly, vecSubDirect_eq, evalOk18_sub,
      mC0T_eq, mC2T_eq, mC4T_eq, mC6T_eq, evalOk18_applyMatPacked, map_sub, map_mul]
    have hb8 := betaE_pow_eight
    linear_combination (algebraMap K18 E144 (evalOk18 u7)) * hb8.symm

lemma e144PadFold_lyapunov {m0 m2 m4 m6 : List (List ℤ)}
    (hm0 : sumNatAbs2D m0 ≤ 2 ^ (58 * 8)) (hm2 : sumNatAbs2D m2 ≤ 2 ^ (58 * 6))
    (hm4 : sumNatAbs2D m4 ≤ 2 ^ (58 * 4)) (hm6 : sumNatAbs2D m6 ≤ 2 ^ (58 * 2))
    (S : ℕ) :
    ∀ (P : List (List ℤ)),
      (∀ c ∈ P, sumNatAbs c ≤ S) →
      ∀ r < 8,
        sumNatAbs ((e144PadFold m0 m2 m4 m6 P).getD r []) * 2 ^ (58 * r) ≤
          S * 2 ^ (59 * P.length)
  | [], _, r, hr => by
    have hrep0 : sumNatAbs (List.replicate 18 (0 : ℤ)) = 0 := rfl
    simp only [e144PadFold, List.getD, List.getElem?_replicate, hr, ↓reduceIte,
      Option.getD_some, hrep0, Nat.zero_mul, Nat.zero_le]
  | c :: cs, hP, r, hr => by
    have ih := e144PadFold_lyapunov hm0 hm2 hm4 hm6 S cs
      (fun v hv => hP v (List.mem_cons_of_mem c hv))
    have hcS : sumNatAbs c ≤ S := hP c List.mem_cons_self
    set st := e144PadFold m0 m2 m4 m6 cs
    set k := cs.length
    have ih7 : sumNatAbs (st.getD 7 []) * 2 ^ (58 * 7) ≤ S * 2 ^ (59 * k) := ih 7 (by decide)
    have hpow_step : 2 ^ 58 * (S * 2 ^ (59 * k)) + 2 ^ 58 * (S * 2 ^ (59 * k)) =
        S * 2 ^ (59 * (k + 1)) := by
      have he : 59 * (k + 1) = 59 * k + 58 + 1 := by omega
      rw [he, pow_succ, pow_add]
      ring
    have hpow_half : 2 ^ 58 * (S * 2 ^ (59 * k)) ≤ S * 2 ^ (59 * (k + 1)) := by omega
    have hS_le : S ≤ 2 ^ 58 * (S * 2 ^ (59 * k)) := by
      have h1 : 1 ≤ 2 ^ 58 * 2 ^ (59 * k) :=
        Nat.mul_le_mul (Nat.one_le_two_pow) (Nat.one_le_two_pow)
      calc S = S * 1 := (Nat.mul_one S).symm
        _ ≤ S * (2 ^ 58 * 2 ^ (59 * k)) := Nat.mul_le_mul_left S h1
        _ = 2 ^ 58 * (S * 2 ^ (59 * k)) := by ring
    change sumNatAbs ((e144PadStep m0 m2 m4 m6 c st).getD r []) * 2 ^ (58 * r) ≤
      S * 2 ^ (59 * (k + 1))
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [e144PadStep, List.getD, List.getElem?_cons_zero, Option.getD_some]
      calc sumNatAbs (vecSubDirect c (applyMatPacked m0 (st.getD 7 []))) * 2 ^ (58 * 0)
          = sumNatAbs (vecSubDirect c (applyMatPacked m0 (st.getD 7 []))) := by simp
        _ ≤ sumNatAbs c + sumNatAbs (applyMatPacked m0 (st.getD 7 [])) :=
            sumNatAbs_vecSubDirect_le _ _
        _ ≤ S + sumNatAbs2D m0 * sumNatAbs (st.getD 7 []) :=
            Nat.add_le_add hcS (sumNatAbs_applyMatPacked_le _ _)
        _ ≤ 2 ^ 58 * (S * 2 ^ (59 * k)) + 2 ^ (58 * 8) * sumNatAbs (st.getD 7 []) :=
            Nat.add_le_add (le_trans hcS hS_le |> fun _ => hS_le)
              (Nat.mul_le_mul_right _ hm0)
        _ = 2 ^ 58 * (S * 2 ^ (59 * k)) + 2 ^ 58 * (sumNatAbs (st.getD 7 []) * 2 ^ (58 * 7)) := by
            have hp : (2 : ℕ) ^ (58 * 8) = 2 ^ 58 * 2 ^ (58 * 7) := by rw [← pow_add]
            rw [hp]; ring
        _ ≤ 2 ^ 58 * (S * 2 ^ (59 * k)) + 2 ^ 58 * (S * 2 ^ (59 * k)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ ih7) _
        _ = S * 2 ^ (59 * (k + 1)) := hpow_step
    · dsimp only [e144PadStep, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some]
      have ih0 := ih 0 (by decide)
      calc sumNatAbs (st.getD 0 []) * 2 ^ (58 * 1)
          = 2 ^ 58 * (sumNatAbs (st.getD 0 []) * 2 ^ (58 * 0)) := by simp [Nat.mul_comm]
        _ ≤ 2 ^ 58 * (S * 2 ^ (59 * k)) := Nat.mul_le_mul_left _ ih0
        _ ≤ S * 2 ^ (59 * (k + 1)) := hpow_half
    · dsimp only [e144PadStep, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some]
      have ih1 := ih 1 (by decide)
      calc sumNatAbs (vecSubDirect (st.getD 1 []) (applyMatPacked m2 (st.getD 7 []))) * 2 ^ (58 * 2)
          ≤ (sumNatAbs (st.getD 1 []) + sumNatAbs2D m2 * sumNatAbs (st.getD 7 [])) * 2 ^ (58 * 2) :=
            Nat.mul_le_mul_right _ (le_trans (sumNatAbs_vecSubDirect_le _ _)
              (Nat.add_le_add_left (sumNatAbs_applyMatPacked_le _ _) _))
        _ ≤ (sumNatAbs (st.getD 1 []) + 2 ^ (58 * 6) * sumNatAbs (st.getD 7 [])) * 2 ^ (58 * 2) :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm2) _)
        _ = sumNatAbs (st.getD 1 []) * 2 ^ (58 * 2) +
              (2 ^ (58 * 6) * 2 ^ (58 * 2)) * sumNatAbs (st.getD 7 []) := by ring
        _ = 2 ^ 58 * (sumNatAbs (st.getD 1 []) * 2 ^ (58 * 1)) +
              2 ^ 58 * (sumNatAbs (st.getD 7 []) * 2 ^ (58 * 7)) := by
            have hp1 : (2 : ℕ) ^ (58 * 2) = 2 ^ 58 * 2 ^ (58 * 1) := by rw [← pow_add]
            have hp2 : (2 : ℕ) ^ (58 * 6) * 2 ^ (58 * 2) = 2 ^ 58 * 2 ^ (58 * 7) := by
              rw [← pow_add, ← pow_add]
            rw [hp2, hp1]; ring
        _ ≤ 2 ^ 58 * (S * 2 ^ (59 * k)) + 2 ^ 58 * (S * 2 ^ (59 * k)) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ ih1) (Nat.mul_le_mul_left _ ih7)
        _ = S * 2 ^ (59 * (k + 1)) := hpow_step
    · dsimp only [e144PadStep, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some]
      have ih2 := ih 2 (by decide)
      calc sumNatAbs (st.getD 2 []) * 2 ^ (58 * 3)
          = 2 ^ 58 * (sumNatAbs (st.getD 2 []) * 2 ^ (58 * 2)) := by
            have hp : (2 : ℕ) ^ (58 * 3) = 2 ^ 58 * 2 ^ (58 * 2) := by rw [← pow_add]
            rw [hp]; ring
        _ ≤ 2 ^ 58 * (S * 2 ^ (59 * k)) := Nat.mul_le_mul_left _ ih2
        _ ≤ S * 2 ^ (59 * (k + 1)) := hpow_half
    · dsimp only [e144PadStep, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some]
      have ih3 := ih 3 (by decide)
      calc sumNatAbs (vecSubDirect (st.getD 3 []) (applyMatPacked m4 (st.getD 7 []))) * 2 ^ (58 * 4)
          ≤ (sumNatAbs (st.getD 3 []) + 2 ^ (58 * 4) * sumNatAbs (st.getD 7 [])) * 2 ^ (58 * 4) :=
            Nat.mul_le_mul_right _ (le_trans (sumNatAbs_vecSubDirect_le _ _)
              (Nat.add_le_add_left (le_trans (sumNatAbs_applyMatPacked_le _ _)
                (Nat.mul_le_mul_right _ hm4)) _))
        _ = sumNatAbs (st.getD 3 []) * 2 ^ (58 * 4) +
              (2 ^ (58 * 4) * 2 ^ (58 * 4)) * sumNatAbs (st.getD 7 []) := by ring
        _ = 2 ^ 58 * (sumNatAbs (st.getD 3 []) * 2 ^ (58 * 3)) +
              2 ^ 58 * (sumNatAbs (st.getD 7 []) * 2 ^ (58 * 7)) := by
            have hp1 : (2 : ℕ) ^ (58 * 4) = 2 ^ 58 * 2 ^ (58 * 3) := by rw [← pow_add]
            have hp2 : (2 : ℕ) ^ (58 * 4) * 2 ^ (58 * 4) = 2 ^ 58 * 2 ^ (58 * 7) := by
              rw [← pow_add, ← pow_add]
            rw [hp2, hp1]; ring
        _ ≤ 2 ^ 58 * (S * 2 ^ (59 * k)) + 2 ^ 58 * (S * 2 ^ (59 * k)) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ ih3) (Nat.mul_le_mul_left _ ih7)
        _ = S * 2 ^ (59 * (k + 1)) := hpow_step
    · dsimp only [e144PadStep, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some]
      have ih4 := ih 4 (by decide)
      calc sumNatAbs (st.getD 4 []) * 2 ^ (58 * 5)
          = 2 ^ 58 * (sumNatAbs (st.getD 4 []) * 2 ^ (58 * 4)) := by
            have hp : (2 : ℕ) ^ (58 * 5) = 2 ^ 58 * 2 ^ (58 * 4) := by rw [← pow_add]
            rw [hp]; ring
        _ ≤ 2 ^ 58 * (S * 2 ^ (59 * k)) := Nat.mul_le_mul_left _ ih4
        _ ≤ S * 2 ^ (59 * (k + 1)) := hpow_half
    · dsimp only [e144PadStep, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some]
      have ih5 := ih 5 (by decide)
      calc sumNatAbs (vecSubDirect (st.getD 5 []) (applyMatPacked m6 (st.getD 7 []))) * 2 ^ (58 * 6)
          ≤ (sumNatAbs (st.getD 5 []) + 2 ^ (58 * 2) * sumNatAbs (st.getD 7 [])) * 2 ^ (58 * 6) :=
            Nat.mul_le_mul_right _ (le_trans (sumNatAbs_vecSubDirect_le _ _)
              (Nat.add_le_add_left (le_trans (sumNatAbs_applyMatPacked_le _ _)
                (Nat.mul_le_mul_right _ hm6)) _))
        _ = sumNatAbs (st.getD 5 []) * 2 ^ (58 * 6) +
              (2 ^ (58 * 2) * 2 ^ (58 * 6)) * sumNatAbs (st.getD 7 []) := by ring
        _ = 2 ^ 58 * (sumNatAbs (st.getD 5 []) * 2 ^ (58 * 5)) +
              2 ^ 58 * (sumNatAbs (st.getD 7 []) * 2 ^ (58 * 7)) := by
            have hp1 : (2 : ℕ) ^ (58 * 6) = 2 ^ 58 * 2 ^ (58 * 5) := by rw [← pow_add]
            have hp2 : (2 : ℕ) ^ (58 * 2) * 2 ^ (58 * 6) = 2 ^ 58 * 2 ^ (58 * 7) := by
              rw [← pow_add, ← pow_add]
            rw [hp2, hp1]; ring
        _ ≤ 2 ^ 58 * (S * 2 ^ (59 * k)) + 2 ^ 58 * (S * 2 ^ (59 * k)) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ ih5) (Nat.mul_le_mul_left _ ih7)
        _ = S * 2 ^ (59 * (k + 1)) := hpow_step
    · dsimp only [e144PadStep, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some]
      have ih6 := ih 6 (by decide)
      calc sumNatAbs (st.getD 6 []) * 2 ^ (58 * 7)
          = 2 ^ 58 * (sumNatAbs (st.getD 6 []) * 2 ^ (58 * 6)) := by
            have hp : (2 : ℕ) ^ (58 * 7) = 2 ^ 58 * 2 ^ (58 * 6) := by rw [← pow_add]
            rw [hp]; ring
        _ ≤ 2 ^ 58 * (S * 2 ^ (59 * k)) := Nat.mul_le_mul_left _ ih6
        _ ≤ S * 2 ^ (59 * (k + 1)) := hpow_half

lemma vecSubDirect_replicate_zero :
    ∀ (n : ℕ) (r : List ℤ), r.length = n → vecSubDirect r (List.replicate n 0) = r
  | 0, [], _ => rfl
  | n + 1, x :: xs, h => by
    change (x - 0) :: vecSubDirect xs (List.replicate n 0) = x :: xs
    rw [sub_zero, vecSubDirect_replicate_zero n xs (by simpa using h)]

lemma eq_replicate_zero_of_intVecAllZero :
    ∀ (u : List ℤ), intVecAllZero u = true → u = List.replicate u.length 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [intVecAllZero, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, List.length_cons, List.replicate_succ, ← eq_replicate_zero_of_intVecAllZero xs h.2]

lemma applyMatPacked_replicate_zero (matT : List (List ℤ)) (n : ℕ) :
    applyMatPacked matT (List.replicate n 0) = List.replicate matT.length 0 := by
  have hdot0 : ∀ (col : List ℤ) (m : ℕ), dotVecPure col (List.replicate m 0) = 0 := by
    intro col
    induction col with
    | nil => intro _; rfl
    | cons a as ih =>
      intro m
      cases m with
      | zero => rfl
      | succ m' => simp only [List.replicate_succ, dotVecPure, mul_zero, zero_add, ih m']
  induction matT with
  | nil => rfl
  | cons col cols ih =>
    unfold applyMatPacked at ih ⊢
    rw [List.map_cons, List.length_cons, List.replicate_succ, ih]
    congr 1
    change dotVecAcc col (List.replicate n 0) 0 = 0
    rw [dotVecAcc_eq, zero_add, hdot0 col n]

lemma getD_of_lt {α : Type*} (xs : List α) (d : α) (k : ℕ) (hk : k < xs.length) :
    xs.getD k d = xs[k] := by
  unfold List.getD
  rw [List.getElem?_eq_getElem hk, Option.getD_some]

lemma getD_map_of_lt {α β : Type*} (f : α → β) (xs : List α) (d : β) (k : ℕ) (hk : k < xs.length) :
    (xs.map f).getD k d = f xs[k] := by
  unfold List.getD
  rw [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]

def pack17 (X : ℤ) (ys : List (List ℤ)) : List ℤ :=
  (transposeMat 18 ys).map (fun col => evalIntPoly (Int.cast : ℤ → ℤ) col X)

lemma pack17_length (X : ℤ) (ys : List (List ℤ)) : (pack17 X ys).length = 18 := by
  unfold pack17
  rw [transposeMat_eq_range, List.length_map, List.length_map, List.length_range]

lemma pack17_replicate_zero (X : ℤ) (n : ℕ) :
    pack17 X (List.replicate n (List.replicate 18 0)) = List.replicate 18 0 := by
  unfold pack17
  rw [transposeMat_eq_range]
  apply List.ext_getElem (by
    rw [List.length_map, List.length_map, List.length_range, List.length_replicate])
  intro i hi1 hi2
  have hi18 : i < 18 := by rw [List.length_replicate] at hi2; exact hi2
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
  have hget0 : (List.replicate 18 (0 : ℤ)).getD i 0 = 0 := by
    simp only [List.getD, List.getElem?_replicate, hi18, ↓reduceIte, Option.getD_some]
  rw [List.map_replicate, hget0, evalIntPoly_replicate_zero]

lemma applyMatPacked_pack17 (X : ℤ) (matT ys : List (List ℤ))
    (hml : matT.length = 18) (hmc : ∀ col ∈ matT, col.length = 18) :
    applyMatPacked matT (pack17 X ys) = pack17 X (ys.map (applyMatPacked matT)) := by
  unfold pack17
  rw [applyMatPacked_transposeMat_evalIntPoly X matT ys hmc, transposeMat_eq_range, List.map_map]
  apply List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, hml])
  intro k hk1 hk2
  have hkm : k < matT.length := by rw [List.length_map] at hk1; exact hk1
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro v _
  dsimp only [Function.comp_apply]
  unfold applyMatPacked
  simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hkm,
    Option.map_some, Option.getD_some]
  change dotVecPure matT[k] v = dotVecAcc matT[k] v 0
  rw [dotVecAcc_eq, zero_add]

lemma getD_vecSubDirect (r q : List ℤ) (i : ℕ) :
    (vecSubDirect r q).getD i 0 = r.getD i 0 - q.getD i 0 := by
  rw [vecSubDirect_eq, intVecSub, getD_intVecAdd, getD_intVecNeg, sub_eq_add_neg]

lemma vecSubDirect_pack17 (X : ℤ) (ys1 ys2 : List (List ℤ)) (h12 : ys1.length = ys2.length) :
    vecSubDirect (pack17 X ys1) (pack17 X ys2) = pack17 X (List.zipWith vecSubDirect ys1 ys2) := by
  have hl1 : (pack17 X ys1).length = 18 := pack17_length X ys1
  have hl2 : (pack17 X ys2).length = 18 := pack17_length X ys2
  have hsub_len : (vecSubDirect (pack17 X ys1) (pack17 X ys2)).length = 18 := by
    rw [length_vecSubDirect, hl1, hl2, max_self]
  have hrhs_len : (pack17 X (List.zipWith vecSubDirect ys1 ys2)).length = 18 :=
    pack17_length X _
  apply List.ext_getElem (hsub_len.trans hrhs_len.symm)
  intro i hi1 hi2
  have hi18 : i < 18 := hsub_len ▸ hi1
  have hget_lhs : (vecSubDirect (pack17 X ys1) (pack17 X ys2))[i] =
      (pack17 X ys1).getD i 0 - (pack17 X ys2).getD i 0 := by
    rw [← getD_vecSubDirect]
    simp only [List.getD, List.getElem?_eq_getElem hi1, Option.getD_some]
  rw [hget_lhs]
  have hi_p1 : i < (pack17 X ys1).length := hl1.symm ▸ hi18
  have hi_p2 : i < (pack17 X ys2).length := hl2.symm ▸ hi18
  have hp1_i : (pack17 X ys1).getD i 0 = (pack17 X ys1)[i] := by
    simp only [List.getD, List.getElem?_eq_getElem hi_p1, Option.getD_some]
  have hp2_i : (pack17 X ys2).getD i 0 = (pack17 X ys2)[i] := by
    simp only [List.getD, List.getElem?_eq_getElem hi_p2, Option.getD_some]
  rw [hp1_i, hp2_i]
  unfold pack17
  simp only [transposeMat_eq_range, List.map_map, Function.comp_apply,
    List.getElem_map, List.getElem_range]
  have hzip_col :
      (List.zipWith vecSubDirect ys1 ys2).map (fun row => row.getD i 0) =
        List.zipWith (fun a b => a - 1 * b)
          (ys1.map (fun row => row.getD i 0))
          (ys2.map (fun row => row.getD i 0)) := by
    apply List.ext_getElem (by
      rw [List.length_map, List.length_zipWith, List.length_zipWith, List.length_map,
        List.length_map])
    intro j hj1 hj2
    have hj_y1 : j < ys1.length := by
      rw [List.length_map, List.length_zipWith, h12, min_self] at hj1
      exact h12.symm ▸ hj1
    have hj_y2 : j < ys2.length := h12 ▸ hj_y1
    simp only [List.getElem_map, List.getElem_zipWith, one_mul]
    exact getD_vecSubDirect (ys1[j]'hj_y1) (ys2[j]'hj_y2) i
  change evalIntPoly (Int.cast : ℤ → ℤ) (ys1.map (fun row => row.getD i 0)) X -
      evalIntPoly (Int.cast : ℤ → ℤ) (ys2.map (fun row => row.getD i 0)) X =
    evalIntPoly (Int.cast : ℤ → ℤ)
      ((List.zipWith vecSubDirect ys1 ys2).map (fun row => row.getD i 0)) X
  rw [hzip_col, evalIntPoly_zipWith_sub_mul 1 X _ _
    (by rw [List.length_map, List.length_map, h12]), one_mul]

def col3D (zs : List (List (List ℤ))) (y : ℕ) : List (List ℤ) :=
  zs.map (fun ys => ys.getD y [])

lemma zipWith_vecSubDirect_map_range (n : ℕ) (f g : ℕ → List ℤ) :
    List.zipWith vecSubDirect ((List.range n).map f) ((List.range n).map g) =
      (List.range n).map (fun y => vecSubDirect (f y) (g y)) := by
  apply List.ext_getElem (by simp)
  intro y hy1 hy2
  simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]

lemma e144PackedFold_eq_pack17 (X : ℤ) {m0 m2 m4 m6 : List (List ℤ)}
    (hm0l : m0.length = 18) (hm0c : ∀ col ∈ m0, col.length = 18)
    (hm2l : m2.length = 18) (hm2c : ∀ col ∈ m2, col.length = 18)
    (hm4l : m4.length = 18) (hm4c : ∀ col ∈ m4, col.length = 18)
    (hm6l : m6.length = 18) (hm6c : ∀ col ∈ m6, col.length = 18) :
    ∀ (zs : List (List (List ℤ))), (∀ ys ∈ zs, ys.length = 17) →
      e144PackedFold m0 m2 m4 m6 (zs.map (pack17 X)) =
        (List.range 8).map (fun r =>
          pack17 X ((List.range 17).map
            (fun y => (e144PadFold m0 m2 m4 m6 (col3D zs y)).getD r [])))
  | [], _ => by
    rw [List.map_nil,
      show e144PackedFold m0 m2 m4 m6 [] = (List.range 8).map (fun _ => List.replicate 18 0) from rfl]
    apply List.map_congr_left
    intro r hr
    have hr8 : r < 8 := List.mem_range.mp hr
    have hget : ∀ y, (e144PadFold m0 m2 m4 m6 (col3D [] y)).getD r [] = List.replicate 18 0 := by
      intro y
      simp only [col3D, List.map_nil, e144PadFold, List.getD, List.getElem?_replicate,
        hr8, ↓reduceIte, Option.getD_some]
    simp only [hget]
    have hrep17 : (List.range 17).map (fun _ => List.replicate 18 (0 : ℤ)) =
        List.replicate 17 (List.replicate 18 0) := rfl
    rw [hrep17, pack17_replicate_zero]
  | ys :: zs, hzs => by
    have hys17 : ys.length = 17 := hzs ys List.mem_cons_self
    have ih := e144PackedFold_eq_pack17 X hm0l hm0c hm2l hm2c hm4l hm4c hm6l hm6c zs
      (fun u hu => hzs u (List.mem_cons_of_mem ys hu))
    set U : ℕ → List (List ℤ) := fun r =>
      (List.range 17).map (fun y => (e144PadFold m0 m2 m4 m6 (col3D zs y)).getD r [])
    have hU_len : ∀ r, (U r).length = 17 := fun r => by simp only [U, List.length_map, List.length_range]
    have hrange8 : (List.range 8).map (fun r => pack17 X (U r)) =
        [pack17 X (U 0), pack17 X (U 1), pack17 X (U 2), pack17 X (U 3),
         pack17 X (U 4), pack17 X (U 5), pack17 X (U 6), pack17 X (U 7)] := rfl
    rw [List.map_cons, e144PackedFold, forcePoly1DS_eq, ih, hrange8]
    dsimp only
    have hbranch :
        (if vecAllZeroFast (pack17 X (U 7)) then
          [pack17 X ys, pack17 X (U 0), pack17 X (U 1), pack17 X (U 2),
           pack17 X (U 3), pack17 X (U 4), pack17 X (U 5), pack17 X (U 6)]
         else
          [vecSubDirect (pack17 X ys)    (applyMatPacked m0 (pack17 X (U 7))), pack17 X (U 0),
           vecSubDirect (pack17 X (U 1)) (applyMatPacked m2 (pack17 X (U 7))), pack17 X (U 2),
           vecSubDirect (pack17 X (U 3)) (applyMatPacked m4 (pack17 X (U 7))), pack17 X (U 4),
           vecSubDirect (pack17 X (U 5)) (applyMatPacked m6 (pack17 X (U 7))), pack17 X (U 6)]) =
        [vecSubDirect (pack17 X ys)    (applyMatPacked m0 (pack17 X (U 7))), pack17 X (U 0),
         vecSubDirect (pack17 X (U 1)) (applyMatPacked m2 (pack17 X (U 7))), pack17 X (U 2),
         vecSubDirect (pack17 X (U 3)) (applyMatPacked m4 (pack17 X (U 7))), pack17 X (U 4),
         vecSubDirect (pack17 X (U 5)) (applyMatPacked m6 (pack17 X (U 7))), pack17 X (U 6)] := by
      rw [vecAllZeroFast_eq]
      split_ifs with hz
      · have hu7_rep : pack17 X (U 7) = List.replicate 18 0 := by
          have h1 := eq_replicate_zero_of_intVecAllZero _ hz
          rw [pack17_length] at h1
          exact h1
        rw [hu7_rep, applyMatPacked_replicate_zero, applyMatPacked_replicate_zero,
          applyMatPacked_replicate_zero, applyMatPacked_replicate_zero,
          hm0l, hm2l, hm4l, hm6l,
          vecSubDirect_replicate_zero 18 _ (pack17_length X ys),
          vecSubDirect_replicate_zero 18 _ (pack17_length X (U 1)),
          vecSubDirect_replicate_zero 18 _ (pack17_length X (U 3)),
          vecSubDirect_replicate_zero 18 _ (pack17_length X (U 5))]
      · rfl
    rw [hbranch,
      applyMatPacked_pack17 X m0 (U 7) hm0l hm0c,
      applyMatPacked_pack17 X m2 (U 7) hm2l hm2c,
      applyMatPacked_pack17 X m4 (U 7) hm4l hm4c,
      applyMatPacked_pack17 X m6 (U 7) hm6l hm6c,
      vecSubDirect_pack17 X ys    ((U 7).map (applyMatPacked m0)) (by simp [U, hys17]),
      vecSubDirect_pack17 X (U 1) ((U 7).map (applyMatPacked m2)) (by simp [U]),
      vecSubDirect_pack17 X (U 3) ((U 7).map (applyMatPacked m4)) (by simp [U]),
      vecSubDirect_pack17 X (U 5) ((U 7).map (applyMatPacked m6)) (by simp [U])]
    have hys_range : ys = (List.range 17).map (fun y => ys.getD y []) := by
      apply List.ext_getElem (by rw [hys17, List.length_map, List.length_range])
      intro y hy1 hy2
      simp only [List.getElem_map, List.getElem_range, List.getD, List.getElem?_eq_getElem hy1,
        Option.getD_some]
    have hslot0 : List.zipWith vecSubDirect ys ((U 7).map (applyMatPacked m0)) =
        (List.range 17).map (fun y =>
          vecSubDirect (ys.getD y [])
            (applyMatPacked m0 ((e144PadFold m0 m2 m4 m6 (col3D zs y)).getD 7 []))) := by
      conv_lhs => rw [hys_range]
      dsimp only [U]
      rw [List.map_map, zipWith_vecSubDirect_map_range]
      rfl
    have hslot (r : ℕ) (m : List (List ℤ)) :
        List.zipWith vecSubDirect (U r) ((U 7).map (applyMatPacked m)) =
          (List.range 17).map (fun y =>
            vecSubDirect ((e144PadFold m0 m2 m4 m6 (col3D zs y)).getD r [])
              (applyMatPacked m ((e144PadFold m0 m2 m4 m6 (col3D zs y)).getD 7 []))) := by
      dsimp only [U]
      rw [List.map_map, zipWith_vecSubDirect_map_range]
      rfl
    rw [hslot0, hslot 1 m2, hslot 3 m4, hslot 5 m6]
    rfl

lemma transposeMat_transposeMat (m n : ℕ) (U : List (List ℤ))
    (hU : U.length = m) (hrows : ∀ v ∈ U, v.length = n) :
    transposeMat m (transposeMat n U) = U := by
  rw [transposeMat_eq_range, transposeMat_eq_range]
  apply List.ext_getElem (by rw [List.length_map, List.length_range, hU])
  intro y hy1 hy2
  simp only [List.getElem_map, List.getElem_range]
  have hv_len : U[y].length = n := hrows U[y] (List.getElem_mem hy2)
  apply List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, hv_len])
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_map_of_lt _ U 0 y hy2, getD_of_lt U[y] 0 i hi2]

theorem mapE144RedPacked_eq_map_padFold {m0 m2 m4 m6 : List (List ℤ)}
    (hm0 : isMat18Bound (2 ^ (58 * 8)) m0) (hm2 : isMat18Bound (2 ^ (58 * 6)) m2)
    (hm4 : isMat18Bound (2 ^ (58 * 4)) m4) (hm6 : isMat18Bound (2 ^ (58 * 2)) m6)
    (st2 : List (List (List ℤ))) (hst2_len : st2.length = 17)
    (hst2_mat : ∀ P ∈ st2, P.length = 15 ∧ ∀ c ∈ P, c.length = 18) :
    mapE144RedPacked m0 m2 m4 m6 st2 = st2.map (e144PadFold m0 m2 m4 m6) := by
  unfold mapE144RedPacked
  simp only [forceNat_eq, forcePoly1DS_eq, forceInt_eq, forcePoly2DS_eq,
    transposeMatS_eq, sumNatAbs3DAcc_eq, zero_add]
  set S := sumNatAbs3D st2
  generalize hbnd_def : (S <<< 900) + 1 = bnd
  have hbnd_gt : S * 2 ^ 900 < bnd := by
    rw [← hbnd_def, Nat.shiftLeft_eq]; omega
  clear hbnd_def
  generalize hhb_def : findHalfBits bnd = halfBits
  have hS_lt_M : S * 2 ^ 900 < 1 <<< halfBits := by
    rw [shiftLeft_one_eq_two_pow, ← hhb_def]
    exact lt_trans hbnd_gt (lt_two_pow_findHalfBits bnd)
  clear hhb_def hbnd_gt bnd
  set b := halfBits + 1
  set X := ((1 <<< b : ℕ) : ℤ)
  have hpack_fn : packTreeShift 5 b = fun c => evalIntPoly (Int.cast : ℤ → ℤ) c X := by
    funext c; rw [packTreeShift_eq, evalIntPoly_id_packTreeAux]
  set byZ := transpose3D 15 st2
  have hzsp_eq :
      byZ.map (fun yVecs17 => (transposeMat 18 yVecs17).map (packTreeShift 5 b)) =
        byZ.map (pack17 X) := by
    rw [hpack_fn]; rfl
  rw [hzsp_eq]
  have hbyZ_len17 : ∀ ys ∈ byZ, ys.length = 17 := by
    intro ys hys
    dsimp only [byZ] at hys
    rw [transpose3D_eq_range] at hys
    rcases List.mem_map.mp hys with ⟨_, _, rfl⟩
    rw [List.length_map, hst2_len]
  rw [e144PackedFold_eq_pack17 X hm0.1 hm0.2.1 hm2.1 hm2.2.1 hm4.1 hm4.2.1 hm6.1 hm6.2.1
    byZ hbyZ_len17]
  have hcol3D_eq : ∀ y (hy : y < 17), col3D byZ y = st2[y]'(hst2_len.symm ▸ hy) := by
    intro y hy
    have hys_st2 : y < st2.length := hst2_len.symm ▸ hy
    obtain ⟨hPl, hPr⟩ := hst2_mat st2[y] (List.getElem_mem hys_st2)
    unfold col3D
    dsimp only [byZ]
    rw [transpose3D_eq_range, List.map_map]
    apply List.ext_getElem (by rw [List.length_map, List.length_range, hPl])
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    rw [getD_map_of_lt _ st2 [] y hys_st2, getD_of_lt st2[y] [] j hj2]
    exact padVec18_eq_self 18 st2[y][j] (hPr _ (List.getElem_mem hj2))
  set U : ℕ → List (List ℤ) := fun r =>
    st2.map (fun P => (e144PadFold m0 m2 m4 m6 P).getD r [])
  have hU_eq_range : ∀ r,
      (List.range 17).map (fun y => (e144PadFold m0 m2 m4 m6 (col3D byZ y)).getD r []) = U r := by
    intro r
    apply List.ext_getElem (by rw [List.length_map, List.length_range, List.length_map, hst2_len])
    intro y hy1 hy2
    have hy17 : y < 17 := by rw [List.length_map, List.length_range] at hy1; exact hy1
    simp only [U, List.getElem_map, List.getElem_range, hcol3D_eq y hy17]
  have hU_shape_bnd : ∀ r < 8,
      (U r).length = 17 ∧ (∀ v ∈ U r, v.length = 18) ∧
      ∀ v ∈ U r, ∀ x ∈ v, x.natAbs < 1 <<< halfBits := by
    intro r hr
    refine ⟨by rw [List.length_map, hst2_len], ?_, ?_⟩
    · intro v hv
      rcases List.mem_map.mp hv with ⟨P, hP, rfl⟩
      obtain ⟨_, hPc⟩ := hst2_mat P hP
      obtain ⟨hfl, hfu⟩ := e144PadFold_shape hm0.1 hm2.1 hm4.1 hm6.1 P hPc
      have hlt : r < (e144PadFold m0 m2 m4 m6 P).length := hfl.symm ▸ hr
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hfu _ (List.getElem_mem hlt)
    · intro v hv x hx
      rcases List.mem_map.mp hv with ⟨P, hP, rfl⟩
      obtain ⟨hPl, _⟩ := hst2_mat P hP
      have hP_S : ∀ c ∈ P, sumNatAbs c ≤ S := fun c hc =>
        le_trans (sumNatAbs_mem_le_sumNatAbs2D hc) (sumNatAbs2D_mem_le_sumNatAbs3D hP)
      have hlyap := e144PadFold_lyapunov hm0.2.2 hm2.2.2 hm4.2.2 hm6.2.2 S P hP_S r hr
      rw [hPl] at hlyap
      have hle_sum : x.natAbs ≤ sumNatAbs ((e144PadFold m0 m2 m4 m6 P).getD r []) :=
        natAbs_mem_le_sumNatAbs hx
      have hle_pow : sumNatAbs ((e144PadFold m0 m2 m4 m6 P).getD r []) ≤
          sumNatAbs ((e144PadFold m0 m2 m4 m6 P).getD r []) * 2 ^ (58 * r) :=
        Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      have h885 : S * 2 ^ (59 * 15) ≤ S * 2 ^ 900 :=
        Nat.mul_le_mul_left S (Nat.pow_le_pow_right (by decide) (by decide))
      exact lt_of_le_of_lt (le_trans hle_sum (le_trans hle_pow (le_trans hlyap h885))) hS_lt_M
  have hunpack_all :
      ((List.range 8).map (fun r =>
        pack17 X ((List.range 17).map
          (fun y => (e144PadFold m0 m2 m4 m6 (col3D byZ y)).getD r [])))).map
        (fun w18 => transposeMat 17 (w18.map (fun z =>
          unpackShiftAcc (.ofNat (1 <<< halfBits)) b 5 17
            (Int.add z (packTreeShift 5 b
              (List.replicate 17 (.ofNat (1 <<< halfBits))))).toNat []))) =
      (List.range 8).map U := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr_mem
    have hr : r < 8 := List.mem_range.mp hr_mem
    dsimp only [Function.comp_apply]
    rw [hU_eq_range r]
    obtain ⟨hUl, hUr, hUb⟩ := hU_shape_bnd r hr
    unfold pack17
    rw [List.map_map]
    have hcols_eq :
        (transposeMat 18 (U r)).map
          ((fun z => unpackShiftAcc (.ofNat (1 <<< halfBits)) b 5 17
            (Int.add z (packTreeShift 5 b
              (List.replicate 17 (.ofNat (1 <<< halfBits))))).toNat []) ∘
          fun col => evalIntPoly (Int.cast : ℤ → ℤ) col X) =
        transposeMat 18 (U r) := by
      conv_rhs => rw [← List.map_id (transposeMat 18 (U r))]
      apply List.map_congr_left
      intro col hcol
      dsimp only [Function.comp_apply, id_eq]
      rw [transposeMat_eq_range] at hcol
      rcases List.mem_map.mp hcol with ⟨i, hi_mem, rfl⟩
      have hi18 : i < 18 := List.mem_range.mp hi_mem
      apply unpackShiftAcc_evalIntPoly_eq 5 halfBits 17 _
        (by rw [List.length_map, hUl]) (by decide) _ _ rfl
      intro x hx
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      have hv18 : i < v.length := (hUr v hv).symm ▸ hi18
      have hget_v : v.getD i 0 = v[i] := by
        simp only [List.getD, List.getElem?_eq_getElem hv18, Option.getD_some]
      rw [hget_v]
      exact hUb v hv v[i] (List.getElem_mem hv18)
    rw [hcols_eq]
    exact transposeMat_transposeMat 17 18 (U r) hUl hUr
  rw [hunpack_all, transpose3D_eq_range]
  apply List.ext_getElem (by rw [List.length_map, List.length_range, List.length_map, hst2_len])
  intro y hy1 hy2
  have hy17 : y < 17 := by rw [List.length_map, List.length_range] at hy1; exact hy1
  have hy_st2 : y < st2.length := hst2_len.symm ▸ hy17
  simp only [List.getElem_map, List.getElem_range]
  rw [List.map_map]
  obtain ⟨_, hPc⟩ := hst2_mat st2[y] (List.getElem_mem hy_st2)
  obtain ⟨hfl, hfu⟩ := e144PadFold_shape hm0.1 hm2.1 hm4.1 hm6.1 st2[y] hPc
  apply List.ext_getElem (by rw [List.length_map, List.length_range, hfl])
  intro r hr1 hr2
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
  rw [getD_map_of_lt _ st2 [] y hy_st2, getD_of_lt _ [] r hr2]
  exact padVec18_eq_self 18 _ (hfu _ (List.getElem_mem hr2))

theorem evalL2448_mapE144RedPacked (st2 : List (List (List ℤ)))
    (hst2_len : st2.length = 17)
    (hst2_mat : ∀ P ∈ st2, P.length = 15 ∧ ∀ c ∈ P, c.length = 18) :
    evalL2448 (mapE144RedPacked mC0T mC2T mC4T mC6T st2) = evalL2448 st2 := by
  obtain ⟨hm0, hm2, hm4, hm6⟩ := mCT_props
  rw [mapE144RedPacked_eq_map_padFold hm0 hm2 hm4 hm6 st2 hst2_len hst2_mat]
  have hmap : ∀ (Bs : List (List (List ℤ))),
      evalL2448 (Bs.map (e144PadFold mC0T mC2T mC4T mC6T)) = evalL2448 Bs := by
    intro Bs
    induction Bs with
    | nil => rfl
    | cons P Ps ih => simp only [List.map_cons, evalL2448, evalE144_e144PadFold, ih]
  exact hmap st2

def l2448RedPacked (A : List (List (List ℤ))) : List (List (List ℤ)) :=
  if fits35x15 A then
    forcePoly2DS (redF18Packed f18IntTail A) fun st1 =>
    forcePoly2DS (redB17Packed mGsT st1) fun st2 =>
    forcePoly2DS (mapE144RedPacked mC0T mC2T mC4T mC6T st2) id
  else
    l2448RedFused A

theorem evalL2448_l2448RedPacked (A : List (List (List ℤ))) :
    evalL2448 (l2448RedPacked A) = evalL2448 A := by
  unfold l2448RedPacked
  by_cases hfit : fits35x15 A = true
  · simp only [hfit, ↓reduceIte, forcePoly2DS_eq, id_eq]
    obtain ⟨hA35, hA15⟩ := (fits35x15_iff A).mp hfit
    obtain ⟨hst1_len, hst1_mat⟩ := redF18Packed_shape A hA35
    have hst1_ev := evalL2448_redF18Packed A hA35 hA15
    obtain ⟨⟨hst2_len, hst2_mat⟩, hst2_ev⟩ :=
      redB17Packed_shape_and_eval (redF18Packed f18IntTail A) hst1_len hst1_mat
    rw [evalL2448_mapE144RedPacked _ hst2_len hst2_mat, hst2_ev, hst1_ev]
  · simp only [hfit, Bool.false_eq_true, ↓reduceIte, evalL2448_l2448RedFused]

theorem evalL2448_zero_of_l2448RedPacked {A : List (List (List ℤ))}
    (h : poly3DAllZeroFast (l2448RedPacked A) = true) :
    evalL2448 A = 0 := by
  rw [poly3DAllZeroFast_eq] at h
  rw [← evalL2448_l2448RedPacked A]
  exact evalL2448_zero_of_allZero3D h

def cert2DSubCheckPacked (K : ℕ) (A B C D : List (List (List ℤ))) : Bool :=
  forcePoly2DS mtOk18 fun mt =>
  forcePoly2DS A fun A' =>
  forcePoly2DS B fun B' =>
  forcePoly2DS C fun C' =>
  forcePoly2DS D fun D' =>
  ok18Kron2DPairDirectCps true mt K A' B' C' D' fun diff =>
  poly3DAllZeroFast (l2448RedPacked diff)

def cert2DAddCheckPacked (K : ℕ) (A B C D : List (List (List ℤ))) : Bool :=
  forcePoly2DS mtOk18 fun mt =>
  forcePoly2DS A fun A' =>
  forcePoly2DS B fun B' =>
  forcePoly2DS C fun C' =>
  forcePoly2DS D fun D' =>
  ok18Kron2DPairDirectCps false mt K A' B' C' D' fun sum =>
  poly3DAllZeroFast (l2448RedPacked sum)

theorem cert2D_mul_eq_of_subCheckPacked {A B C D : List (List (List ℤ))}
    (hA : valid2D 17 8 A = true) (hB : valid2D 17 8 B = true)
    (hC : valid2D 17 8 C = true) (hD : valid2D 17 8 D = true)
    (hz : cert2DSubCheckPacked 15 A B C D = true) :
    evalL2448 A * evalL2448 B = evalL2448 C * evalL2448 D := by
  unfold cert2DSubCheckPacked at hz
  simp only [forcePoly2DS_eq, ok18Kron2DPairDirectCps_eq] at hz
  have hcont :
      ok18Kron2DPairShiftCps true mtOk18 15 A B C D
        (fun diff => poly3DAllZeroFast (l2448RedPacked diff)) =
      poly3DAllZeroFast (l2448RedPacked (ok18Kron2DPairShiftCps true mtOk18 15 A B C D id)) := by
    unfold ok18Kron2DPairShiftCps
    simp only [forceNat_eq, forcePoly1DS_eq, forcePoly2DS_eq]
    split_ifs <;> rfl
  rw [hcont] at hz
  have h0 := evalL2448_zero_of_l2448RedPacked hz
  rw [evalL2448_ok18Kron2DPairShiftCps true A B C D hA hB hC hD
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)] at h0
  simpa [sub_eq_zero] using h0

theorem cert2D_mul_dl_of_subCheckPacked {A B C : List (List (List ℤ))}
    (hA : valid2D 17 8 A = true) (hB : valid2D 17 8 B = true)
    (hC : valid2D 17 8 C = true)
    (hz : cert2DSubCheckPacked 15 A B C dlOk18 = true) :
    evalL2448 A * evalL2448 B = evalL2448 C * evalL2448 dlOk18 :=
  cert2D_mul_eq_of_subCheckPacked hA hB hC (by decide) hz

theorem cert2D_add_zero_of_addCheckPacked {A B C D : List (List (List ℤ))}
    (hA : valid2D 17 8 A = true) (hB : valid2D 17 8 B = true)
    (hC : valid2D 17 8 C = true) (hD : valid2D 17 8 D = true)
    (hz : cert2DAddCheckPacked 15 A B C D = true) :
    evalL2448 A * evalL2448 B + evalL2448 C * evalL2448 D = 0 := by
  unfold cert2DAddCheckPacked at hz
  simp only [forcePoly2DS_eq, ok18Kron2DPairDirectCps_eq] at hz
  have hcont :
      ok18Kron2DPairShiftCps false mtOk18 15 A B C D
        (fun sum => poly3DAllZeroFast (l2448RedPacked sum)) =
      poly3DAllZeroFast (l2448RedPacked (ok18Kron2DPairShiftCps false mtOk18 15 A B C D id)) := by
    unfold ok18Kron2DPairShiftCps
    simp only [forceNat_eq, forcePoly1DS_eq, forcePoly2DS_eq]
    split_ifs <;> rfl
  rw [hcont] at hz
  have h0 := evalL2448_zero_of_l2448RedPacked hz
  rw [evalL2448_ok18Kron2DPairShiftCps false A B C D hA hB hC hD
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)] at h0
  simpa using h0

end TruthMines.Results.InverseGaloisOverQ
