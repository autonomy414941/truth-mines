module

public import TruthMines.Results.InverseGaloisOverQ.TowerPolyRing

/-!
# Certified 3D Kronecker Polynomial Arithmetic Modulo `(f18, h8, g17)`

This module implements kernel-computable 3-variable integer polynomial multiplication via 1D
unsigned binary-tree Kronecker substitution (`kroneckerMul1D`, `kroneckerMul3D`) together with
certified modular reduction in `L2448` (`rlMul3D` and `eval3D_rlMul3D`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.InverseGaloisOverQ

open Polynomial

/-! ## Section 1: 1D `List ℤ` Polynomial Multiplication and `ℓ₁` Norm Bound -/

def shift1D : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | k + 1, xs => 0 :: shift1D k xs

lemma shift1D_nil_eq_zeros (k : ℕ) : shift1D k [] = List.replicate k 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [shift1D, List.replicate_succ, ih]

def polyMul1D : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => intVecAdd (intVecScale a bs) (0 :: polyMul1D as bs)

lemma evalIntPoly_zero_cons {R : Type*} [CommRing R] (x : R) (cs : List ℤ) :
    evalIntPoly (Int.cast : ℤ → R) (0 :: cs) x = x * evalIntPoly (Int.cast : ℤ → R) cs x := by
  simp [evalIntPoly]

lemma evalIntPoly_shift1D {R : Type*} [CommRing R] (x : R) :
    ∀ (k : ℕ) (cs : List ℤ),
      evalIntPoly (Int.cast : ℤ → R) (shift1D k cs) x =
        x ^ k * evalIntPoly (Int.cast : ℤ → R) cs x
  | 0, cs => by simp [shift1D]
  | k + 1, cs => by
    rw [shift1D, evalIntPoly_zero_cons, evalIntPoly_shift1D x k cs, pow_succ']
    ring

lemma evalIntPoly_polyMul1D {R : Type*} [CommRing R] (x : R) :
    ∀ (as bs : List ℤ),
      evalIntPoly (Int.cast : ℤ → R) (polyMul1D as bs) x =
        evalIntPoly (Int.cast : ℤ → R) as x * evalIntPoly (Int.cast : ℤ → R) bs x
  | [], _ => by simp [polyMul1D, evalIntPoly]
  | a :: as, bs => by
    rw [polyMul1D, evalIntPoly_intVecAdd, evalIntPoly_intVecScale,
      evalIntPoly_zero_cons, evalIntPoly_polyMul1D x as bs, evalIntPoly]
    ring

lemma intVecAdd_length (u v : List ℤ) :
    (intVecAdd u v).length = max u.length v.length := by
  induction u generalizing v with
  | nil => simp [intVecAdd]
  | cons a u ih =>
    cases v with
    | nil => simp [intVecAdd]
    | cons b v => simp [intVecAdd, ih, Nat.succ_max_succ]

lemma intVecScale_length (c : ℤ) (u : List ℤ) :
    (intVecScale c u).length = u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [intVecScale, ih]

lemma polyMul1D_length_le :
    ∀ (as bs : List ℤ), (polyMul1D as bs).length ≤ as.length + bs.length
  | [], _ => by simp [polyMul1D]
  | a :: as, bs => by
    rw [polyMul1D, intVecAdd_length, intVecScale_length]
    simp only [List.length_cons, Nat.max_le]
    refine ⟨by omega, ?_⟩
    have ih := polyMul1D_length_le as bs
    omega

def sumNatAbs : List ℤ → ℕ
  | [] => 0
  | c :: cs => c.natAbs + sumNatAbs cs

lemma natAbs_le_sumNatAbs : ∀ {c : ℤ} {cs : List ℤ}, c ∈ cs → c.natAbs ≤ sumNatAbs cs
  | _, [], h => nomatch h
  | c, a :: cs, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · simp [sumNatAbs]
    · have ih := natAbs_le_sumNatAbs hmem
      simp only [sumNatAbs]
      omega

lemma sumNatAbs_intVecAdd : ∀ (u v : List ℤ),
    sumNatAbs (intVecAdd u v) ≤ sumNatAbs u + sumNatAbs v
  | [], v => by simp [intVecAdd, sumNatAbs]
  | u, [] => by cases u <;> simp [intVecAdd, sumNatAbs]
  | a :: u, b :: v => by
    simp only [intVecAdd, sumNatAbs]
    have hab : (Int.add a b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le a b
    have ih := sumNatAbs_intVecAdd u v
    omega

lemma sumNatAbs_intVecScale (c : ℤ) : ∀ (u : List ℤ),
    sumNatAbs (intVecScale c u) = c.natAbs * sumNatAbs u
  | [] => by simp [intVecScale, sumNatAbs]
  | a :: u => by
    simp only [intVecScale, sumNatAbs, sumNatAbs_intVecScale c u]
    have hm : (Int.mul c a).natAbs = c.natAbs * a.natAbs := Int.natAbs_mul c a
    rw [hm, Nat.mul_add]

lemma sumNatAbs_polyMul1D : ∀ (as bs : List ℤ),
    sumNatAbs (polyMul1D as bs) ≤ sumNatAbs as * sumNatAbs bs
  | [], _ => by simp [polyMul1D, sumNatAbs]
  | a :: as, bs => by
    rw [polyMul1D]
    have h1 := sumNatAbs_intVecAdd (intVecScale a bs) (0 :: polyMul1D as bs)
    rw [sumNatAbs_intVecScale] at h1
    simp only [sumNatAbs, Int.natAbs_zero, zero_add, Nat.add_mul] at h1 ⊢
    have ih := sumNatAbs_polyMul1D as bs
    omega

/-! ## Section 2: 1D Unsigned Binary-Tree Kronecker Multiplication -/

def padZ : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | k + 1, [] => 0 :: padZ k []
  | k + 1, x :: xs => x :: padZ k xs

lemma padZ_length (k : ℕ) (xs : List ℤ) : (padZ k xs).length = k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs <;> simp [padZ, ih]

lemma evalIntPoly_padZ {R : Type*} [CommRing R] (x : R) :
    ∀ (k : ℕ) (xs : List ℤ), xs.length ≤ k →
      evalIntPoly (Int.cast : ℤ → R) (padZ k xs) x = evalIntPoly (Int.cast : ℤ → R) xs x
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | k + 1, [], _ => by
    have h0 : evalIntPoly (Int.cast : ℤ → R) (padZ k []) x = 0 := by
      simpa [evalIntPoly] using evalIntPoly_padZ x k [] (Nat.zero_le k)
    simp [padZ, evalIntPoly, h0]
  | k + 1, a :: xs, h => by
    simp only [List.length_cons] at h
    simp [padZ, evalIntPoly, evalIntPoly_padZ x k xs (by omega)]

lemma mem_padZ {c : ℤ} : ∀ {k : ℕ} {xs : List ℤ}, c ∈ padZ k xs → c = 0 ∨ c ∈ xs
  | 0, _, h => nomatch h
  | k + 1, [], h => by
    simp only [padZ, List.mem_cons] at h
    rcases h with rfl | hm
    · exact Or.inl rfl
    · exact mem_padZ hm
  | k + 1, a :: xs, h => by
    simp only [padZ, List.mem_cons] at h
    rcases h with rfl | hm
    · exact Or.inr List.mem_cons_self
    · rcases mem_padZ hm with rfl | hxs
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem a hxs)

def packPairsInt (P : ℤ) : List ℤ → List ℤ
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x + P * y) :: packPairsInt P rest

lemma evalIntPoly_id_packPairsInt (P : ℤ) : ∀ (xs : List ℤ),
    evalIntPoly (Int.cast : ℤ → ℤ) (packPairsInt P xs) (P * P) =
      evalIntPoly (Int.cast : ℤ → ℤ) xs P
  | [] => rfl
  | [x] => by simp [packPairsInt, evalIntPoly]
  | x :: y :: rest => by
    simp only [packPairsInt, evalIntPoly, Int.cast_id, evalIntPoly_id_packPairsInt P rest]
    ring

def packTreeAux : ℕ → ℤ → List ℤ → ℤ
  | 0, P, xs => evalIntPoly (Int.cast : ℤ → ℤ) xs P
  | d + 1, P, xs =>
    match xs with
    | [] => 0
    | [x] => x
    | _ :: _ :: _ => packTreeAux d (P * P) (packPairsInt P xs)

lemma evalIntPoly_id_packTreeAux : ∀ (d : ℕ) (P : ℤ) (xs : List ℤ),
    packTreeAux d P xs = evalIntPoly (Int.cast : ℤ → ℤ) xs P
  | 0, _, _ => rfl
  | d + 1, P, [] => by simp [packTreeAux, evalIntPoly]
  | d + 1, P, [x] => by simp [packTreeAux, evalIntPoly]
  | d + 1, P, x :: y :: rest => by
    simp only [packTreeAux]
    rw [evalIntPoly_id_packTreeAux d (P * P) (packPairsInt P (x :: y :: rest)),
      evalIntPoly_id_packPairsInt]

def evalBaseNat (X : ℕ) : List ℕ → ℕ
  | [] => 0
  | u :: us => u + X * evalBaseNat X us

lemma evalBaseNat_lt_pow {X : ℕ} (hX : 0 < X) :
    ∀ (us : List ℕ), (∀ u ∈ us, u < X) → evalBaseNat X us < X ^ us.length
  | [], _ => by simp [evalBaseNat]
  | u :: us, h => by
    have hu : u < X := h u List.mem_cons_self
    have hus : evalBaseNat X us < X ^ us.length :=
      evalBaseNat_lt_pow hX us (fun v hv => h v (List.mem_cons_of_mem u hv))
    simp only [evalBaseNat, List.length_cons, pow_succ']
    have hle : u + 1 ≤ X := hu
    have hle2 : evalBaseNat X us + 1 ≤ X ^ us.length := hus
    nlinarith

lemma evalBaseNat_append (X : ℕ) :
    ∀ (as bs : List ℕ),
      evalBaseNat X (as ++ bs) = evalBaseNat X as + X ^ as.length * evalBaseNat X bs
  | [], bs => by simp [evalBaseNat]
  | a :: as, bs => by
    simp only [List.cons_append, evalBaseNat, List.length_cons, pow_succ',
      evalBaseNat_append X as bs]
    ring

def unpackPrunedNat : List (ℕ × ℕ) → ℕ → ℕ → List ℕ
  | [], 0, _ => []
  | [], _ + 1, u => [u]
  | (half, P) :: rest, limit, u =>
    if limit ≤ half then
      unpackPrunedNat rest limit (u % P)
    else
      unpackPrunedNat rest half (u % P) ++ unpackPrunedNat rest (limit - half) (u / P)

def makePowsDesc (X : ℕ) : ℕ → List (ℕ × ℕ) × ℕ
  | 0 => ([], 1)
  | d + 1 =>
    let (ps, h) := makePowsDesc X d
    let P := match ps with
      | [] => X
      | (_, P₀) :: _ => P₀ * P₀
    ((h, P) :: ps, 2 * h)

inductive ValidPows (X : ℕ) : List (ℕ × ℕ) → ℕ → Prop
  | nil : ValidPows X [] 1
  | cons {ps : List (ℕ × ℕ)} {h : ℕ} :
      ValidPows X ps h → ValidPows X ((h, X ^ h) :: ps) (2 * h)

lemma makePowsDesc_valid (X : ℕ) :
    ∀ d : ℕ, ValidPows X (makePowsDesc X d).1 (makePowsDesc X d).2 ∧
      (makePowsDesc X d).2 = 2 ^ d
  | 0 => ⟨ValidPows.nil, rfl⟩
  | d + 1 => by
    obtain ⟨hv, hpow⟩ := makePowsDesc_valid X d
    dsimp only [makePowsDesc]
    rcases hmd : makePowsDesc X d with ⟨ps, h₀⟩
    rw [hmd] at hv hpow
    dsimp only at hv hpow ⊢
    have h2 : 2 * h₀ = 2 ^ (d + 1) := by rw [hpow, pow_succ']
    refine ⟨?_, h2⟩
    cases hv with
    | nil =>
      simpa using (ValidPows.cons ValidPows.nil : ValidPows X [(1, X ^ 1)] (2 * 1))
    | @cons ps' h' hv' =>
      dsimp only
      have hsq : X ^ h' * X ^ h' = X ^ (2 * h') := by rw [← pow_add, Nat.two_mul]
      rw [hsq]
      exact ValidPows.cons (ValidPows.cons hv')

lemma unpackPrunedNat_evalBaseNat {X : ℕ} (hX : 0 < X)
    {ps : List (ℕ × ℕ)} {cap : ℕ} (hv : ValidPows X ps cap) :
    ∀ (us : List ℕ), us.length ≤ cap → (∀ u ∈ us, u < X) →
      unpackPrunedNat ps us.length (evalBaseNat X us) = us := by
  induction hv with
  | nil =>
    intro us hlen _
    cases us with
    | nil => rfl
    | cons u rest =>
      cases rest with
      | nil => simp [unpackPrunedNat, evalBaseNat]
      | cons _ _ => simp at hlen
  | @cons ps h hv' ih =>
    intro us hlen hlt
    simp only [unpackPrunedNat]
    split_ifs with hle
    · have hval_lt : evalBaseNat X us < X ^ h := by
        calc evalBaseNat X us < X ^ us.length := evalBaseNat_lt_pow hX us hlt
          _ ≤ X ^ h := Nat.pow_le_pow_right hX hle
      rw [Nat.mod_eq_of_lt hval_lt]
      exact ih us hle hlt
    · have h_lt_len : h < us.length := Nat.lt_of_not_ge hle
      have hsplit : us = us.take h ++ us.drop h := (List.take_append_drop h us).symm
      have hlen_lo : (us.take h).length = h := List.length_take_of_le (le_of_lt h_lt_len)
      have hlen_hi : (us.drop h).length = us.length - h := List.length_drop
      have hlt_lo : ∀ u ∈ us.take h, u < X := fun u hu => hlt u (List.mem_of_mem_take hu)
      have hlt_hi : ∀ u ∈ us.drop h, u < X := fun u hu => hlt u (List.mem_of_mem_drop hu)
      have heval : evalBaseNat X us =
          evalBaseNat X (us.take h) + X ^ h * evalBaseNat X (us.drop h) := by
        conv_lhs => rw [hsplit]
        rw [evalBaseNat_append, hlen_lo]
      have hlo_lt : evalBaseNat X (us.take h) < X ^ h := by
        calc evalBaseNat X (us.take h) < X ^ (us.take h).length :=
            evalBaseNat_lt_pow hX (us.take h) hlt_lo
          _ = X ^ h := by rw [hlen_lo]
      have hXh_pos : 0 < X ^ h := Nat.pow_pos hX
      have hmod : evalBaseNat X us % (X ^ h) = evalBaseNat X (us.take h) := by
        rw [heval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
      have hdiv : evalBaseNat X us / (X ^ h) = evalBaseNat X (us.drop h) := by
        rw [heval, mul_comm (X ^ h), Nat.add_mul_div_right _ _ hXh_pos,
          Nat.div_eq_of_lt hlo_lt, zero_add]
      rw [hmod, hdiv]
      have h1 := ih (us.take h) (by omega) hlt_lo
      have h2 := ih (us.drop h) (by omega) hlt_hi
      rw [hlen_lo] at h1
      rw [hlen_hi] at h2
      rw [h1, h2, ← hsplit]

def kroneckerMul1D (treeDepth : ℕ) (as bs : List ℤ) : List ℤ :=
  let L := as.length + bs.length
  if L = 0 then [] else
  let Bnd := sumNatAbs as * sumNatAbs bs
  let halfBits := Nat.log2 (Bnd + 1) + 1
  let M : ℕ := 1 <<< halfBits
  let X : ℕ := 1 <<< (halfBits + 1)
  let pa := packTreeAux treeDepth (X : ℤ) as
  let pb := packTreeAux treeDepth (X : ℤ) bs
  let bias := packTreeAux treeDepth (X : ℤ) (List.replicate L (M : ℤ))
  let uNat : ℕ := (pa * pb + bias).toNat
  let (pows, _) := makePowsDesc X treeDepth
  (unpackPrunedNat pows L uNat).map (fun (u : ℕ) => (u : ℤ) - (M : ℤ))

lemma evalIntPoly_add_replicate_bias (X : ℕ) (M : ℕ) :
    ∀ (ws : List ℤ),
      (∀ w ∈ ws, -(M : ℤ) ≤ w ∧ w < (M : ℤ)) →
      evalIntPoly (Int.cast : ℤ → ℤ) ws (X : ℤ) +
        evalIntPoly (Int.cast : ℤ → ℤ) (List.replicate ws.length (M : ℤ)) (X : ℤ) =
        ((evalBaseNat X (ws.map (fun w => (w + (M : ℤ)).toNat)) : ℕ) : ℤ)
  | [], _ => rfl
  | w :: ws, hw => by
    have hw0 := hw w List.mem_cons_self
    have hnonneg : 0 ≤ w + (M : ℤ) := by omega
    have htoNat : (((w + (M : ℤ)).toNat : ℕ) : ℤ) = w + (M : ℤ) := Int.toNat_of_nonneg hnonneg
    have ih := evalIntPoly_add_replicate_bias X M ws
      (fun v hv => hw v (List.mem_cons_of_mem w hv))
    simp only [List.length_cons, List.replicate_succ, evalIntPoly, Int.cast_id,
      List.map_cons, evalBaseNat, Nat.cast_add, Nat.cast_mul, htoNat]
    linear_combination (X : ℤ) * ih

theorem kroneckerMul1D_eq_padZ_polyMul1D (treeDepth : ℕ) (as bs : List ℤ)
    (hcap : as.length + bs.length ≤ 2 ^ treeDepth) :
    kroneckerMul1D treeDepth as bs = padZ (as.length + bs.length) (polyMul1D as bs) := by
  unfold kroneckerMul1D
  set L := as.length + bs.length
  by_cases hL : L = 0
  · simp [hL, padZ]
  · simp only [hL, ↓reduceIte]
    set Bnd := sumNatAbs as * sumNatAbs bs
    set halfBits := Nat.log2 (Bnd + 1) + 1
    set M : ℕ := 1 <<< halfBits
    set X : ℕ := 1 <<< (halfBits + 1)
    have hM_eq : M = 2 ^ (Nat.log2 (Bnd + 1) + 1) := by simp [M, halfBits, Nat.shiftLeft_eq]
    have hX_eq : X = 2 * M := by
      simp [X, M, Nat.shiftLeft_eq, pow_succ']
    have hBnd_lt : Bnd < M := by
      rw [hM_eq]
      have hlt : Bnd + 1 < 2 ^ (Nat.log2 (Bnd + 1) + 1) := Nat.lt_log2_self
      omega
    have hX_pos : 0 < X := by rw [hX_eq]; omega
    set ws := padZ L (polyMul1D as bs)
    have hws_len : ws.length = L := padZ_length L (polyMul1D as bs)
    have hws_bnd : ∀ w ∈ ws, -(M : ℤ) ≤ w ∧ w < (M : ℤ) := by
      intro w hw
      rcases mem_padZ hw with rfl | hmem
      · refine ⟨by omega, by exact_mod_cast (by omega : 0 < M)⟩
      · have habs : w.natAbs ≤ Bnd :=
          le_trans (natAbs_le_sumNatAbs hmem) (sumNatAbs_polyMul1D as bs)
        have habs_lt : (w.natAbs : ℤ) < (M : ℤ) := by exact_mod_cast lt_of_le_of_lt habs hBnd_lt
        have h1 : -(w.natAbs : ℤ) ≤ w := neg_le_of_abs_le (by rw [← Int.natCast_natAbs])
        have h2 : w ≤ (w.natAbs : ℤ) := le_of_abs_le (by rw [← Int.natCast_natAbs])
        omega
    have hpa : packTreeAux treeDepth (X : ℤ) as = evalIntPoly (Int.cast : ℤ → ℤ) as (X : ℤ) :=
      evalIntPoly_id_packTreeAux treeDepth (X : ℤ) as
    have hpb : packTreeAux treeDepth (X : ℤ) bs = evalIntPoly (Int.cast : ℤ → ℤ) bs (X : ℤ) :=
      evalIntPoly_id_packTreeAux treeDepth (X : ℤ) bs
    have hbias : packTreeAux treeDepth (X : ℤ) (List.replicate L (M : ℤ)) =
        evalIntPoly (Int.cast : ℤ → ℤ) (List.replicate ws.length (M : ℤ)) (X : ℤ) := by
      rw [hws_len, evalIntPoly_id_packTreeAux]
    have hmul : evalIntPoly (Int.cast : ℤ → ℤ) as (X : ℤ) * evalIntPoly (Int.cast : ℤ → ℤ) bs (X : ℤ) =
        evalIntPoly (Int.cast : ℤ → ℤ) ws (X : ℤ) := by
      rw [← evalIntPoly_polyMul1D, ← evalIntPoly_padZ (X : ℤ) L (polyMul1D as bs)
        (polyMul1D_length_le as bs)]
    have hsum : packTreeAux treeDepth (X : ℤ) as * packTreeAux treeDepth (X : ℤ) bs +
        packTreeAux treeDepth (X : ℤ) (List.replicate L (M : ℤ)) =
        ((evalBaseNat X (ws.map (fun w => (w + (M : ℤ)).toNat)) : ℕ) : ℤ) := by
      rw [hpa, hpb, hmul, hbias]
      exact evalIntPoly_add_replicate_bias X M ws hws_bnd
    set us : List ℕ := ws.map (fun w => (w + (M : ℤ)).toNat)
    have huNat : (packTreeAux treeDepth (X : ℤ) as * packTreeAux treeDepth (X : ℤ) bs +
        packTreeAux treeDepth (X : ℤ) (List.replicate L (M : ℤ))).toNat = evalBaseNat X us := by
      rw [hsum, Int.toNat_natCast]
    have hus_len : us.length = L := by simp [us, hws_len]
    have hus_lt : ∀ u ∈ us, u < X := by
      intro u hu
      simp only [us, List.mem_map] at hu
      rcases hu with ⟨w, hw, rfl⟩
      obtain ⟨hlo, hhi⟩ := hws_bnd w hw
      have hltZ : w + (M : ℤ) < (X : ℤ) := by rw [hX_eq]; push_cast; omega
      exact (Int.toNat_lt (by omega)).mpr hltZ
    obtain ⟨hvalid, hpow⟩ := makePowsDesc_valid X treeDepth
    rw [huNat, ← hus_len,
      unpackPrunedNat_evalBaseNat hX_pos hvalid us (by rw [hus_len, hpow]; exact hcap) hus_lt]
    rw [show List.map (fun (u : ℕ) => (u : ℤ) - (M : ℤ)) us =
        ws.map (fun w => (((w + (M : ℤ)).toNat : ℕ) : ℤ) - (M : ℤ)) by simp [us, List.map_map]]
    conv_rhs => rw [← List.map_id ws]
    apply List.map_congr_left
    intro w hw
    dsimp only [id_eq]
    obtain ⟨hlo, _⟩ := hws_bnd w hw
    rw [Int.toNat_of_nonneg (by omega)]
    ring

/-! ## Section 3: Strided 2D & 3D Flattening via `ℤ[X]` Homomorphism Inversion -/

abbrev Poly1D : Type := List ℤ
abbrev Poly2D : Type := List Poly1D
abbrev Poly3D : Type := List Poly2D

noncomputable def toZPoly : List ℤ → ℤ[X]
  | [] => 0
  | c :: cs => (C c : ℤ[X]) + X * toZPoly cs

lemma evalIntPoly_eq_eval₂_toZPoly {R : Type*} [CommRing R] (x : R) :
    ∀ (cs : List ℤ),
      evalIntPoly (Int.cast : ℤ → R) cs x = (toZPoly cs).eval₂ (Int.castRingHom R) x
  | [] => by simp [evalIntPoly, toZPoly]
  | c :: cs => by
    rw [evalIntPoly, toZPoly, Polynomial.eval₂_add, Polynomial.eval₂_C,
      Polynomial.eval₂_mul, Polynomial.eval₂_X, evalIntPoly_eq_eval₂_toZPoly x cs]
    rfl

lemma coeff_toZPoly : ∀ (cs : List ℤ) (i : ℕ), (toZPoly cs).coeff i = cs.getD i 0
  | [], _ => by simp [toZPoly, List.getD]
  | c :: _, 0 => by
    rw [toZPoly, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
      add_zero]
    rfl
  | c :: cs, i + 1 => by
    rw [toZPoly, Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero i),
      zero_add, Polynomial.coeff_X_mul, coeff_toZPoly cs i]
    rfl

lemma coeff_toZPoly_eq_zero_of_le {cs : List ℤ} {i : ℕ} (hi : cs.length ≤ i) :
    (toZPoly cs).coeff i = 0 := by
  rw [coeff_toZPoly, List.getD, List.getElem?_eq_none hi, Option.getD_none]

lemma toZPoly_append : ∀ (as bs : List ℤ),
    toZPoly (as ++ bs) = toZPoly as + X ^ as.length * toZPoly bs
  | [], bs => by simp [toZPoly]
  | a :: as, bs => by
    simp only [List.cons_append, toZPoly, List.length_cons, pow_succ', toZPoly_append as bs]
    ring

lemma toZPoly_padZ : ∀ (k : ℕ) (cs : List ℤ), cs.length ≤ k →
    toZPoly (padZ k cs) = toZPoly cs
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | k + 1, [], _ => by
    have h0 : toZPoly (padZ k []) = 0 := by
      simpa [toZPoly] using toZPoly_padZ k [] (Nat.zero_le k)
    simp [padZ, toZPoly, h0]
  | k + 1, c :: cs', h => by
    simp only [List.length_cons] at h
    simp [padZ, toZPoly, toZPoly_padZ k cs' (by omega)]

lemma toZPoly_intVecAdd : ∀ (u v : List ℤ),
    toZPoly (intVecAdd u v) = toZPoly u + toZPoly v
  | [], v => by simp [intVecAdd, toZPoly]
  | u, [] => by cases u <;> simp [intVecAdd, toZPoly]
  | a :: u, b :: v => by
    have hab : C (Int.add a b) = (C a : ℤ[X]) + C b := by
      change C (a + b) = C a + C b
      exact map_add C a b
    simp only [intVecAdd, toZPoly, hab, toZPoly_intVecAdd u v]
    ring

lemma toZPoly_intVecScale (c : ℤ) : ∀ (u : List ℤ),
    toZPoly (intVecScale c u) = C c * toZPoly u
  | [] => by simp [intVecScale, toZPoly]
  | a :: u => by
    have hca : C (Int.mul c a) = (C c : ℤ[X]) * C a := by
      change C (c * a) = C c * C a
      exact map_mul C c a
    simp only [intVecScale, toZPoly, hca, toZPoly_intVecScale c u]
    ring

lemma toZPoly_polyMul1D : ∀ (as bs : List ℤ),
    toZPoly (polyMul1D as bs) = toZPoly as * toZPoly bs
  | [], _ => by simp [polyMul1D, toZPoly]
  | a :: as, bs => by
    simp only [polyMul1D, toZPoly_intVecAdd, toZPoly_intVecScale, toZPoly, map_zero, zero_add,
      toZPoly_polyMul1D as bs]
    ring

lemma coeff_mul_eq_zero_of_bounds {F G : ℤ[X]} {d₁ d₂ : ℕ} (hd₁ : 0 < d₁)
    (hF : ∀ i, d₁ ≤ i → F.coeff i = 0) (hG : ∀ j, d₂ ≤ j → G.coeff j = 0) :
    ∀ k, d₁ + d₂ - 1 ≤ k → (F * G).coeff k = 0 := by
  intro k hk
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  by_cases hi : d₁ ≤ i
  · rw [hF i hi, zero_mul]
  · have hj : d₂ ≤ j := by omega
    rw [hG j hj, mul_zero]

def flatStride (K : ℕ) : List (List ℤ) → List ℤ
  | [] => []
  | r :: rs => padZ K r ++ flatStride K rs

lemma flatStride_length (K : ℕ) : ∀ (rs : List (List ℤ)),
    (flatStride K rs).length = K * rs.length
  | [] => by simp [flatStride]
  | r :: rs => by
    simp only [flatStride, List.length_append, padZ_length, List.length_cons,
      flatStride_length K rs]
    ring

def unflatStride (K : ℕ) : ℕ → List ℤ → List (List ℤ)
  | 0, _ => []
  | n + 1, xs => (xs.take K) :: unflatStride K n (xs.drop K)

lemma unflatStride_length (K : ℕ) : ∀ (n : ℕ) (xs : List ℤ),
    (unflatStride K n xs).length = n
  | 0, _ => rfl
  | n + 1, xs => by simp [unflatStride, unflatStride_length K n]

lemma unflatStride_row_length_le (K : ℕ) : ∀ (n : ℕ) (xs : List ℤ) {r : List ℤ},
    r ∈ unflatStride K n xs → r.length ≤ K
  | 0, _, _, h => nomatch h
  | n + 1, xs, r, h => by
    simp only [unflatStride, List.mem_cons] at h
    rcases h with rfl | hm
    · exact List.length_take_le K xs
    · exact unflatStride_row_length_le K n (xs.drop K) hm

lemma getD_unflatStride (K : ℕ) : ∀ (n : ℕ) (xs : List ℤ) (m : ℕ),
    m < n → (unflatStride K n xs).getD m [] = (xs.drop (K * m)).take K
  | 0, _, _, hm => nomatch hm
  | n + 1, xs, 0, _ => by simp [unflatStride, List.getD]
  | n + 1, xs, m + 1, hm => by
    simp only [unflatStride, List.getD, List.getElem?_cons_succ]
    have ih := getD_unflatStride K n (xs.drop K) m (by omega)
    simp only [List.getD] at ih
    rw [ih, List.drop_drop, show K + K * m = K * (m + 1) by ring]

noncomputable def toZPoly2D : List (List ℤ) → (ℤ[X])[X]
  | [] => 0
  | r :: rs => C (toZPoly r) + X * toZPoly2D rs

lemma coeff_toZPoly2D : ∀ (rs : List (List ℤ)) (m : ℕ),
    (toZPoly2D rs).coeff m = toZPoly (rs.getD m [])
  | [], _ => by simp [toZPoly2D, toZPoly, List.getD]
  | r :: _, 0 => by simp [toZPoly2D, List.getD]
  | _ :: rs, m + 1 => by
    simp [toZPoly2D, Polynomial.coeff_X_mul, coeff_toZPoly2D rs m, List.getD]

noncomputable def strideHom (K : ℕ) : (ℤ[X])[X] →+* ℤ[X] :=
  Polynomial.eval₂RingHom (RingHom.id ℤ[X]) (X ^ K)

lemma toZPoly_flatStride (K : ℕ) :
    ∀ (rs : List (List ℤ)), (∀ r ∈ rs, r.length ≤ K) →
      toZPoly (flatStride K rs) = strideHom K (toZPoly2D rs)
  | [], _ => by simp [flatStride, toZPoly, toZPoly2D]
  | r :: rs, hlen => by
    rw [flatStride, toZPoly_append, padZ_length,
      toZPoly_padZ K r (hlen r List.mem_cons_self),
      toZPoly_flatStride K rs (fun s hs => hlen s (List.mem_cons_of_mem r hs))]
    simp [toZPoly2D, strideHom, mul_comm (X ^ K)]

lemma coeff_strideHom {K : ℕ} (_hK : 0 < K) (H : (ℤ[X])[X])
    (hdeg : ∀ n j, K ≤ j → (H.coeff n).coeff j = 0) (m i : ℕ) (hi : i < K) :
    (strideHom K H).coeff (K * m + i) = (H.coeff m).coeff i := by
  unfold strideHom
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  simp only [RingHom.id_apply, Polynomial.finsetSum_coeff]
  by_cases hm : m < H.natDegree + 1
  · rw [Finset.sum_eq_single m]
    · rw [← pow_mul, mul_comm (H.coeff m), add_comm (K * m) i, Polynomial.coeff_X_pow_mul]
    · intro n _ hnm
      rw [← pow_mul]
      by_cases hlt : n < m
      · have hle : K * n ≤ K * m + i := by
          have : K * n ≤ K * m := Nat.mul_le_mul_left K (le_of_lt hlt)
          omega
        rw [Polynomial.coeff_mul_X_pow']
        simp only [hle, ↓reduceIte]
        apply hdeg n
        have h1 : K * n + K ≤ K * m := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left K hlt
        omega
      · have hgt : m < n := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hnm)
        have hnotle : ¬ (K * n ≤ K * m + i) := by
          have h1 : K * m + K ≤ K * n := by
            simpa [Nat.mul_add] using Nat.mul_le_mul_left K hgt
          omega
        rw [Polynomial.coeff_mul_X_pow']
        simp only [hnotle, ↓reduceIte]
    · intro hnotmem
      exact absurd (Finset.mem_range.mpr hm) hnotmem
  · have hm_gt : H.natDegree < m := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm_gt, Polynomial.coeff_zero]
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_range] at hn
    have hlt : n < m := by omega
    rw [← pow_mul]
    have hle : K * n ≤ K * m + i := by
      have : K * n ≤ K * m := Nat.mul_le_mul_left K (le_of_lt hlt)
      omega
    rw [Polynomial.coeff_mul_X_pow']
    simp only [hle, ↓reduceIte]
    apply hdeg n
    have h1 : K * n + K ≤ K * m := by
      simpa [Nat.mul_add] using Nat.mul_le_mul_left K hlt
    omega

lemma toZPoly2D_unflatStride_eq {K N : ℕ} (hK : 0 < K) (H : (ℤ[X])[X]) (ws : List ℤ)
    (hws : toZPoly ws = strideHom K H)
    (hN : ∀ m, N ≤ m → H.coeff m = 0)
    (hK_deg : ∀ n j, K ≤ j → (H.coeff n).coeff j = 0) :
    toZPoly2D (unflatStride K N ws) = H := by
  ext m i
  rw [coeff_toZPoly2D]
  by_cases hm : m < N
  · rw [getD_unflatStride K N ws m hm, coeff_toZPoly]
    by_cases hi : i < K
    · have hget : ((ws.drop (K * m)).take K).getD i 0 = ws.getD (K * m + i) 0 := by
        simp only [List.getD, List.getElem?_take_of_lt hi, List.getElem?_drop]
      rw [hget, ← coeff_toZPoly, hws, coeff_strideHom hK H hK_deg m i hi]
    · have hle : ((ws.drop (K * m)).take K).length ≤ i :=
        le_trans (List.length_take_le K _) (Nat.not_lt.mp hi)
      rw [← coeff_toZPoly, coeff_toZPoly_eq_zero_of_le hle, hK_deg m i (Nat.not_lt.mp hi)]
  · have hlen : (unflatStride K N ws).length ≤ m := by
      rw [unflatStride_length]; exact Nat.not_lt.mp hm
    have hget_nil : (unflatStride K N ws).getD m [] = [] := by
      simp [List.getD, List.getElem?_eq_none hlen]
    rw [hget_nil, toZPoly, Polynomial.coeff_zero, hN m (Nat.not_lt.mp hm), Polynomial.coeff_zero]

/-! ## Section 4: 3D Kronecker Multiplication and Certified Reduction in `L2448` -/

noncomputable def toZPoly3D : Poly3D → ((ℤ[X])[X])[X]
  | [] => 0
  | q :: qs => (C (toZPoly2D q) : ((ℤ[X])[X])[X]) + X * toZPoly3D qs

lemma coeff_toZPoly3D : ∀ (qs : Poly3D) (n : ℕ),
    (toZPoly3D qs).coeff n = toZPoly2D (qs.getD n [])
  | [], _ => by simp [toZPoly3D, toZPoly2D, List.getD]
  | q :: _, 0 => by
    rw [toZPoly3D, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
      add_zero]
    rfl
  | _ :: qs, n + 1 => by
    rw [toZPoly3D, Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero n),
      zero_add, Polynomial.coeff_X_mul, coeff_toZPoly3D qs n]
    rfl

def validShape3D (A : Poly3D) : Bool :=
  decide (A.length ≤ 17) &&
    A.all (fun q => decide (q.length ≤ 8) && q.all (fun p => decide (p.length ≤ 18)))

lemma validShape3D_iff (A : Poly3D) :
    validShape3D A = true ↔
      A.length ≤ 17 ∧ ∀ q ∈ A, q.length ≤ 8 ∧ ∀ p ∈ q, p.length ≤ 18 := by
  simp [validShape3D]

def flat3D (A : Poly3D) : List ℤ :=
  flatStride 525 (A.map (flatStride 35))

def kroneckerMul3D (A B : Poly3D) : Poly3D :=
  let N := A.length + B.length
  let ws := kroneckerMul1D 15 (flat3D A) (flat3D B)
  (unflatStride 525 N ws).map (unflatStride 35 15)

lemma map_strideHom_toZPoly3D :
    ∀ (A : Poly3D), (∀ q ∈ A, ∀ p ∈ q, p.length ≤ 35) →
      (toZPoly3D A).map (strideHom 35) = toZPoly2D (A.map (flatStride 35))
  | [], _ => by simp [toZPoly3D, toZPoly2D]
  | q :: qs, h => by
    simp only [toZPoly3D, List.map_cons, toZPoly2D, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_X]
    rw [toZPoly_flatStride 35 q (fun p hp => h q List.mem_cons_self p hp),
      map_strideHom_toZPoly3D qs (fun q' hq' => h q' (List.mem_cons_of_mem q hq'))]

lemma coeff_toZPoly3D_bounds {A : Poly3D}
    (hA : ∀ q ∈ A, q.length ≤ 8 ∧ ∀ p ∈ q, p.length ≤ 18) :
    (∀ n, A.length ≤ n → (toZPoly3D A).coeff n = 0) ∧
    (∀ n m, 8 ≤ m → ((toZPoly3D A).coeff n).coeff m = 0) ∧
    (∀ n m i, 18 ≤ i → (((toZPoly3D A).coeff n).coeff m).coeff i = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [coeff_toZPoly3D, List.getD, List.getElem?_eq_none hn, Option.getD_none, toZPoly2D]
  · intro n m hm
    rw [coeff_toZPoly3D, coeff_toZPoly2D]
    by_cases hn : n < A.length
    · have hq_mem : A.getD n [] ∈ A := by
        simp only [List.getD, List.getElem?_eq_getElem hn, Option.getD_some]
        exact List.getElem_mem hn
      have hq_len : (A.getD n []).length ≤ m := le_trans (hA _ hq_mem).1 hm
      rw [List.getD, List.getElem?_eq_none hq_len, Option.getD_none, toZPoly]
    · have hge : A.length ≤ n := Nat.not_lt.mp hn
      have hnil : A.getD n [] = [] := by simp [List.getD, List.getElem?_eq_none hge]
      rw [hnil]; simp [List.getD, toZPoly]
  · intro n m i hi
    rw [coeff_toZPoly3D, coeff_toZPoly2D]
    by_cases hn : n < A.length
    · have hq_mem : A.getD n [] ∈ A := by
        simp only [List.getD, List.getElem?_eq_getElem hn, Option.getD_some]
        exact List.getElem_mem hn
      set q := A.getD n []
      by_cases hm : m < q.length
      · have hp_mem : q.getD m [] ∈ q := by
          simp only [List.getD, List.getElem?_eq_getElem hm, Option.getD_some]
          exact List.getElem_mem hm
        have hp_len : (q.getD m []).length ≤ i :=
          le_trans ((hA q hq_mem).2 _ hp_mem) hi
        exact coeff_toZPoly_eq_zero_of_le hp_len
      · have hge : q.length ≤ m := Nat.not_lt.mp hm
        have hnil : q.getD m [] = [] := by simp [List.getD, List.getElem?_eq_none hge]
        rw [hnil]; simp [toZPoly]
    · have hge : A.length ≤ n := Nat.not_lt.mp hn
      have hnil : A.getD n [] = [] := by simp [List.getD, List.getElem?_eq_none hge]
      rw [hnil]; simp [List.getD, toZPoly]

theorem toZPoly3D_kroneckerMul3D {A B : Poly3D}
    (hA : validShape3D A = true) (hB : validShape3D B = true) :
    toZPoly3D (kroneckerMul3D A B) = toZPoly3D A * toZPoly3D B := by
  obtain ⟨hAlen, hAq⟩ := (validShape3D_iff A).mp hA
  obtain ⟨hBlen, hBq⟩ := (validShape3D_iff B).mp hB
  obtain ⟨hAn, hAm, hAi⟩ := coeff_toZPoly3D_bounds hAq
  obtain ⟨hBn, hBm, hBi⟩ := coeff_toZPoly3D_bounds hBq
  set H₃ := toZPoly3D A * toZPoly3D B
  set N := A.length + B.length
  have hH₃_n : ∀ n, N ≤ n → H₃.coeff n = 0 := by
    intro n hn
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ huv
    rw [Finset.mem_antidiagonal] at huv
    by_cases hu : A.length ≤ u
    · rw [hAn u hu, zero_mul]
    · rw [hBn v (by omega), mul_zero]
  have hH₃_m : ∀ n m, 15 ≤ m → (H₃.coeff n).coeff m = 0 := by
    intro n m hm
    rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ _
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨r, s⟩ hrs
    rw [Finset.mem_antidiagonal] at hrs
    by_cases hr : 8 ≤ r
    · rw [hAm u r hr, zero_mul]
    · rw [hBm v s (by omega), mul_zero]
  have hH₃_i : ∀ n m i, 35 ≤ i → ((H₃.coeff n).coeff m).coeff i = 0 := by
    intro n m i hi
    rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ _
    rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    rintro ⟨r, s⟩ _
    exact coeff_mul_eq_zero_of_bounds (by decide : 0 < 18) (hAi u r) (hBi v s) i hi
  set H₂ := H₃.map (strideHom 35)
  have hH₂_eq : H₂ = toZPoly2D (A.map (flatStride 35)) * toZPoly2D (B.map (flatStride 35)) := by
    dsimp only [H₂, H₃]
    rw [Polynomial.map_mul,
      map_strideHom_toZPoly3D A (fun q hq p hp => le_trans ((hAq q hq).2 p hp) (by omega)),
      map_strideHom_toZPoly3D B (fun q hq p hp => le_trans ((hBq q hq).2 p hp) (by omega))]
  have hflatA_rows : ∀ r ∈ A.map (flatStride 35), r.length ≤ 525 := by
    intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨q, hq, rfl⟩
    rw [flatStride_length]
    have := (hAq q hq).1
    omega
  have hflatB_rows : ∀ r ∈ B.map (flatStride 35), r.length ≤ 525 := by
    intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨q, hq, rfl⟩
    rw [flatStride_length]
    have := (hBq q hq).1
    omega
  have hcap : (flat3D A).length + (flat3D B).length ≤ 2 ^ 15 := by
    simp only [flat3D, flatStride_length, List.length_map]
    omega
  set ws := kroneckerMul1D 15 (flat3D A) (flat3D B)
  have hws : toZPoly ws = strideHom 525 H₂ := by
    dsimp only [ws]
    rw [kroneckerMul1D_eq_padZ_polyMul1D 15 (flat3D A) (flat3D B) hcap,
      toZPoly_padZ _ _ (polyMul1D_length_le _ _), toZPoly_polyMul1D,
      flat3D, toZPoly_flatStride 525 _ hflatA_rows,
      flat3D, toZPoly_flatStride 525 _ hflatB_rows, ← map_mul, ← hH₂_eq]
  have hH₂_n : ∀ n, N ≤ n → H₂.coeff n = 0 := by
    intro n hn
    rw [Polynomial.coeff_map, hH₃_n n hn, map_zero]
  have hH₂_s : ∀ n s, 525 ≤ s → (H₂.coeff n).coeff s = 0 := by
    intro n s hs
    rw [Polynomial.coeff_map]
    have hsplit : s = 35 * (s / 35) + s % 35 := (Nat.div_add_mod s 35).symm
    rw [hsplit, coeff_strideHom (by decide : 0 < 35) (H₃.coeff n) (hH₃_i n)
      (s / 35) (s % 35) (Nat.mod_lt s (by decide)),
      hH₃_m n (s / 35) (by omega), Polynomial.coeff_zero]
  set rows525 := unflatStride 525 N ws
  have hrows525 : toZPoly2D rows525 = H₂ :=
    toZPoly2D_unflatStride_eq (by decide : 0 < 525) H₂ ws hws hH₂_n hH₂_s
  change toZPoly3D (rows525.map (unflatStride 35 15)) = H₃
  ext n m i
  rw [coeff_toZPoly3D]
  have hlen525 : rows525.length = N := unflatStride_length 525 N ws
  by_cases hn : n < N
  · have hget_map : (rows525.map (unflatStride 35 15)).getD n [] =
        unflatStride 35 15 (rows525.getD n []) := by
      have hn' : n < rows525.length := hlen525 ▸ hn
      simp [List.getD, List.getElem?_eq_getElem hn']
    rw [hget_map]
    have hrow_eq : toZPoly (rows525.getD n []) = strideHom 35 (H₃.coeff n) := by
      rw [← coeff_toZPoly2D, hrows525, Polynomial.coeff_map]
    have hunf35 : toZPoly2D (unflatStride 35 15 (rows525.getD n [])) = H₃.coeff n :=
      toZPoly2D_unflatStride_eq (by decide : 0 < 35) (H₃.coeff n) (rows525.getD n [])
        hrow_eq (hH₃_m n) (hH₃_i n)
    rw [hunf35]
  · have hge : (rows525.map (unflatStride 35 15)).length ≤ n := by
      rw [List.length_map, hlen525]; exact Nat.not_lt.mp hn
    have hnil : (rows525.map (unflatStride 35 15)).getD n [] = [] := by
      simp [List.getD, List.getElem?_eq_none hge]
    rw [hnil, toZPoly2D, hH₃_n n (Nat.not_lt.mp hn), Polynomial.coeff_zero, Polynomial.coeff_zero]

/-! ## Section 5: Evaluation in `L2448` and Certified Modular Reduction `rlMul3D` -/

noncomputable def aL : L2448 := algebraMap K18 L2448 a18
noncomputable def betaL : L2448 := algebraMap E144 L2448 betaE

noncomputable def evalA (p : Poly1D) : L2448 :=
  evalIntPoly (Int.cast : ℤ → L2448) p aL

noncomputable def evalAB : Poly2D → L2448
  | [] => 0
  | p :: ps => evalA p + betaL * evalAB ps

noncomputable def eval3D : Poly3D → L2448
  | [] => 0
  | q :: qs => evalAB q + bL * eval3D qs

noncomputable def evARingHom : ℤ[X] →+* L2448 :=
  Polynomial.eval₂RingHom (Int.castRingHom L2448) aL

noncomputable def evABRingHom : (ℤ[X])[X] →+* L2448 :=
  Polynomial.eval₂RingHom evARingHom betaL

noncomputable def ev3DRingHom : ((ℤ[X])[X])[X] →+* L2448 :=
  Polynomial.eval₂RingHom evABRingHom bL

lemma evalA_eq_evARingHom (p : Poly1D) : evalA p = evARingHom (toZPoly p) :=
  evalIntPoly_eq_eval₂_toZPoly aL p

lemma evalAB_eq_evABRingHom : ∀ (q : Poly2D), evalAB q = evABRingHom (toZPoly2D q)
  | [] => by simp [evalAB, toZPoly2D]
  | p :: ps => by
    unfold evABRingHom
    rw [evalAB, toZPoly2D, map_add, map_mul, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_X, ← evalA_eq_evARingHom,
      evalAB_eq_evABRingHom ps]
    rfl

lemma eval3D_eq_ev3DRingHom : ∀ (A : Poly3D), eval3D A = ev3DRingHom (toZPoly3D A)
  | [] => by simp [eval3D, toZPoly3D]
  | q :: qs => by
    unfold ev3DRingHom
    rw [eval3D, toZPoly3D, map_add, map_mul, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_X, ← evalAB_eq_evABRingHom,
      eval3D_eq_ev3DRingHom qs]
    rfl

theorem eval3D_kroneckerMul3D {A B : Poly3D}
    (hA : validShape3D A = true) (hB : validShape3D B = true) :
    eval3D (kroneckerMul3D A B) = eval3D A * eval3D B := by
  rw [eval3D_eq_ev3DRingHom, toZPoly3D_kroneckerMul3D hA hB, map_mul,
    ← eval3D_eq_ev3DRingHom, ← eval3D_eq_ev3DRingHom]

/-! ### Vector / Matrix / 3D Linear Operations -/

def poly2DAdd : Poly2D → Poly2D → Poly2D := intMatAdd

def poly2DNeg (q : Poly2D) : Poly2D := q.map intVecNeg

def poly2DSub (q₁ q₂ : Poly2D) : Poly2D := poly2DAdd q₁ (poly2DNeg q₂)

def poly2DScaleZ (c : ℤ) (q : Poly2D) : Poly2D := q.map (intVecScale c)

def poly3DAdd : Poly3D → Poly3D → Poly3D
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => poly2DAdd a b :: poly3DAdd as bs

def poly3DNeg (A : Poly3D) : Poly3D := A.map poly2DNeg

def poly3DSub (A B : Poly3D) : Poly3D := poly3DAdd A (poly3DNeg B)

def poly3DScaleZ (c : ℤ) (A : Poly3D) : Poly3D := A.map (poly2DScaleZ c)

def allZero2D (q : Poly2D) : Bool := q.all intVecAllZero

def allZero3D (A : Poly3D) : Bool := A.all allZero2D

lemma evalA_zero_of_intVecAllZero {p : Poly1D} (h : intVecAllZero p = true) : evalA p = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [intVecAllZero, Bool.and_eq_true, beq_iff_eq] at h
    have hcs : evalIntPoly (Int.cast : ℤ → L2448) cs aL = 0 := ih h.2
    simp [evalA, evalIntPoly, h.1, hcs]

lemma evalAB_zero_of_allZero2D {q : Poly2D} (h : allZero2D q = true) : evalAB q = 0 := by
  induction q with
  | nil => rfl
  | cons p ps ih =>
    unfold allZero2D at h
    rw [List.all_cons, Bool.and_eq_true] at h
    simp [evalAB, evalA_zero_of_intVecAllZero h.1, ih h.2]

theorem eval3D_zero_of_allZero3D {A : Poly3D} (h : allZero3D A = true) : eval3D A = 0 := by
  induction A with
  | nil => rfl
  | cons q qs ih =>
    unfold allZero3D at h
    rw [List.all_cons, Bool.and_eq_true] at h
    simp [eval3D, evalAB_zero_of_allZero2D h.1, ih h.2]

lemma evalA_intVecAdd (u v : Poly1D) : evalA (intVecAdd u v) = evalA u + evalA v :=
  evalIntPoly_intVecAdd aL u v

lemma evalA_intVecNeg (u : Poly1D) : evalA (intVecNeg u) = -evalA u :=
  evalIntPoly_intVecNeg aL u

lemma evalA_intVecSub (u v : Poly1D) : evalA (intVecSub u v) = evalA u - evalA v := by
  rw [intVecSub, evalA_intVecAdd, evalA_intVecNeg, sub_eq_add_neg]

lemma evalA_intVecScale (c : ℤ) (u : Poly1D) : evalA (intVecScale c u) = (c : L2448) * evalA u :=
  evalIntPoly_intVecScale aL c u

lemma evalAB_poly2DAdd : ∀ (q₁ q₂ : Poly2D),
    evalAB (poly2DAdd q₁ q₂) = evalAB q₁ + evalAB q₂
  | [], q₂ => by simp [poly2DAdd, intMatAdd, evalAB]
  | q₁, [] => by cases q₁ <;> simp [poly2DAdd, intMatAdd, evalAB]
  | p₁ :: q₁, p₂ :: q₂ => by
    have ih := evalAB_poly2DAdd q₁ q₂
    unfold poly2DAdd at ih ⊢
    simp only [intMatAdd, evalAB, evalA_intVecAdd, ih]
    ring

lemma evalAB_poly2DNeg : ∀ (q : Poly2D), evalAB (poly2DNeg q) = -evalAB q
  | [] => by simp [poly2DNeg, evalAB]
  | p :: q => by
    have ih := evalAB_poly2DNeg q
    unfold poly2DNeg at ih ⊢
    simp only [List.map_cons, evalAB, evalA_intVecNeg, ih]
    ring

lemma evalAB_poly2DSub (q₁ q₂ : Poly2D) :
    evalAB (poly2DSub q₁ q₂) = evalAB q₁ - evalAB q₂ := by
  rw [poly2DSub, evalAB_poly2DAdd, evalAB_poly2DNeg, sub_eq_add_neg]

lemma evalAB_poly2DScaleZ (c : ℤ) : ∀ (q : Poly2D),
    evalAB (poly2DScaleZ c q) = (c : L2448) * evalAB q
  | [] => by simp [poly2DScaleZ, evalAB]
  | p :: q => by
    have ih := evalAB_poly2DScaleZ c q
    unfold poly2DScaleZ at ih ⊢
    simp only [List.map_cons, evalAB, evalA_intVecScale, ih]
    ring

lemma eval3D_poly3DAdd : ∀ (A B : Poly3D), eval3D (poly3DAdd A B) = eval3D A + eval3D B
  | [], B => by simp [poly3DAdd, eval3D]
  | A, [] => by cases A <;> simp [poly3DAdd, eval3D]
  | q₁ :: A, q₂ :: B => by
    simp only [poly3DAdd, eval3D, evalAB_poly2DAdd, eval3D_poly3DAdd A B]
    ring

lemma eval3D_poly3DNeg : ∀ (A : Poly3D), eval3D (poly3DNeg A) = -eval3D A
  | [] => by simp [poly3DNeg, eval3D]
  | q :: A => by
    have ih := eval3D_poly3DNeg A
    unfold poly3DNeg at ih ⊢
    simp only [List.map_cons, eval3D, evalAB_poly2DNeg, ih]
    ring

lemma eval3D_poly3DSub (A B : Poly3D) : eval3D (poly3DSub A B) = eval3D A - eval3D B := by
  rw [poly3DSub, eval3D_poly3DAdd, eval3D_poly3DNeg, sub_eq_add_neg]

lemma eval3D_poly3DScaleZ (c : ℤ) : ∀ (A : Poly3D),
    eval3D (poly3DScaleZ c A) = (c : L2448) * eval3D A
  | [] => by simp [poly3DScaleZ, eval3D]
  | q :: A => by
    have ih := eval3D_poly3DScaleZ c A
    unfold poly3DScaleZ at ih ⊢
    simp only [List.map_cons, eval3D, evalAB_poly2DScaleZ, ih]
    ring

/-! ### `Ok18` Conversion Helpers -/

def okToZa (v : List ℤ) : Poly1D :=
  linCombPolys v pZk18

lemma evalA_okToZa (v : List ℤ) :
    evalA (okToZa v) = (dZk18 : L2448) * algebraMap K18 L2448 (evalOk18 v) := by
  have hK18 : (dZk18 : K18) * evalOk18 v = evalIntPoly (Int.cast : ℤ → K18) (linCombPolys v pZk18) a18 := by
    unfold evalOk18 zkBasisVec
    have hlin : ∀ (row : List ℤ) (ps : List (List ℤ)),
        (dZk18 : K18) * evalLinearInt (Int.cast : ℤ → K18)
          (ps.map (fun cs => (dZk18 : K18)⁻¹ * evalIntPoly (Int.cast : ℤ → K18) cs a18)) row =
          evalIntPoly (Int.cast : ℤ → K18) (linCombPolys row ps) a18 := by
      intro row ps
      induction ps generalizing row with
      | nil => cases row <;> simp [linCombPolys, evalLinearInt, evalIntPoly]
      | cons cs ps' ih =>
        cases row with
        | nil => simp [linCombPolys, evalLinearInt, evalIntPoly]
        | cons r rs =>
          simp only [List.map_cons, evalLinearInt, linCombPolys, evalIntPoly_intVecAdd,
            evalIntPoly_intVecScale]
          rw [mul_add, ih rs]
          congr 1
          calc (dZk18 : K18) * ((r : K18) * ((dZk18 : K18)⁻¹ * evalIntPoly (Int.cast : ℤ → K18) cs a18))
              = ((dZk18 : K18) * (dZk18 : K18)⁻¹) * ((r : K18) * evalIntPoly (Int.cast : ℤ → K18) cs a18) := by ring
            _ = (r : K18) * evalIntPoly (Int.cast : ℤ → K18) cs a18 := by
                rw [mul_inv_cancel₀ dZk18_ne_zero, one_mul]
    exact hlin v pZk18
  have hmap := congrArg (algebraMap K18 L2448) hK18
  rw [map_mul, map_intCast, map_evalIntPoly] at hmap
  exact hmap.symm

/-! ### Reduction 1: Modulo `f18(a)` on `Poly1D` -/

def intStepMod (c : ℤ) (acc qTail : List ℤ) : List ℤ :=
  let xs := c :: acc
  let d := qTail.length
  match xs.drop d with
  | [top] => intVecSub (xs.take d) (intVecScale top qTail)
  | _ => xs

def intModMonic : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: cs, qTail => intStepMod c (intModMonic cs qTail) qTail

def redF18A (p : Poly1D) : Poly1D :=
  if intVecAllZero p then [] else intModMonic p f18IntTail

lemma evalIntPoly_take_add_drop {R : Type*} [CommRing R] (x : R) :
    ∀ (d : ℕ) (xs : List ℤ),
      evalIntPoly (Int.cast : ℤ → R) xs x =
        evalIntPoly (Int.cast : ℤ → R) (xs.take d) x +
          x ^ d * evalIntPoly (Int.cast : ℤ → R) (xs.drop d) x
  | 0, xs => by simp [evalIntPoly]
  | d + 1, [] => by simp [evalIntPoly]
  | d + 1, c :: cs => by
    simp only [List.take_succ_cons, List.drop_succ_cons, evalIntPoly,
      evalIntPoly_take_add_drop x d cs, pow_succ']
    ring

lemma f18_evalIntPoly_eq_zero {x : L2448} (hx : aeval x f18 = 0) :
    evalIntPoly (Int.cast : ℤ → L2448) f18IntTail x + x ^ 18 = 0 := by
  have haev : aeval x (toPoly ((f18IntTail ++ [1]).map (Int.cast : ℤ → ℚ))) = 0 := by
    have h1 : (f18IntTail.map (Int.cast : ℤ → ℚ)) ++ [1] =
        (f18IntTail ++ [1]).map (Int.cast : ℤ → ℚ) := by simp
    rw [← h1]
    exact hx
  rw [← evalIntPoly_eq_aeval] at haev
  have hsplit := evalIntPoly_take_add_drop x 18 (f18IntTail ++ [1])
  have hlen : f18IntTail.length = 18 := rfl
  rw [List.take_append_of_le_length (le_of_eq hlen.symm), List.take_of_length_le (le_of_eq hlen),
    List.drop_append_of_le_length (le_of_eq hlen.symm), List.drop_eq_nil_of_le (le_of_eq hlen),
    List.nil_append] at hsplit
  simp only [evalIntPoly, Int.cast_one, mul_zero, add_zero, mul_one] at hsplit
  rw [← hsplit, haev]

lemma evalA_f18_zero : evalA f18IntTail + aL ^ 18 = 0 := by
  apply f18_evalIntPoly_eq_zero
  have h : aeval aL f18 = algebraMap K18 L2448 (aeval a18 f18) := by
    simpa [aL] using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ K18 L2448) a18 f18)
  rw [h, aeval_a18_f18, map_zero]

lemma evalA_intStepMod_f18 (c : ℤ) (acc : List ℤ) :
    evalA (intStepMod c acc f18IntTail) = (c : L2448) + aL * evalA acc := by
  have hd : f18IntTail.length = 18 := rfl
  unfold intStepMod
  dsimp only
  rw [hd]
  generalize hdrop : (c :: acc).drop 18 = hi
  cases hi with
  | nil => rfl
  | cons top rest =>
    cases rest with
    | nil =>
      rw [evalA_intVecSub, evalA_intVecScale]
      have hsplit := evalIntPoly_take_add_drop aL 18 (c :: acc)
      rw [hdrop] at hsplit
      simp only [evalIntPoly, mul_zero, add_zero] at hsplit
      change evalIntPoly (Int.cast : ℤ → L2448) (c :: acc) aL =
        evalA ((c :: acc).take 18) + aL ^ 18 * (top : L2448) at hsplit
      have hcons : evalIntPoly (Int.cast : ℤ → L2448) (c :: acc) aL = (c : L2448) + aL * evalA acc := rfl
      rw [hcons] at hsplit
      linear_combination -hsplit - (top : L2448) * evalA_f18_zero
    | cons _ _ => rfl

lemma evalA_intModMonic_f18 : ∀ (p : Poly1D), evalA (intModMonic p f18IntTail) = evalA p
  | [] => rfl
  | c :: cs => by
    rw [intModMonic, evalA_intStepMod_f18, evalA_intModMonic_f18 cs]
    rfl

lemma intModMonic_length_le : ∀ (p qTail : List ℤ),
    (intModMonic p qTail).length ≤ qTail.length
  | [], _ => Nat.zero_le _
  | c :: cs, qTail => by
    have ih := intModMonic_length_le cs qTail
    unfold intModMonic intStepMod
    dsimp only
    generalize hdrop : (c :: intModMonic cs qTail).drop qTail.length = hi
    cases hi with
    | nil =>
      exact List.drop_eq_nil_iff.mp hdrop
    | cons top rest =>
      cases rest with
      | nil =>
        unfold intVecSub
        rw [intVecAdd_length]
        have h1 : ((c :: intModMonic cs qTail).take qTail.length).length ≤ qTail.length :=
          List.length_take_le _ _
        have h2 : (intVecNeg (intVecScale top qTail)).length = qTail.length := by
          have hneg : ∀ xs : List ℤ, (intVecNeg xs).length = xs.length := by
            intro xs; induction xs <;> simp [intVecNeg, *]
          rw [hneg, intVecScale_length]
        omega
      | cons r₂ rs =>
        have hlen : (top :: r₂ :: rs).length = (c :: intModMonic cs qTail).length - qTail.length := by
          rw [← hdrop, List.length_drop]
        simp only [List.length_cons] at hlen
        omega

lemma evalA_redF18A (p : Poly1D) : evalA (redF18A p) = evalA p := by
  unfold redF18A
  split_ifs with hz
  · exact (evalA_zero_of_intVecAllZero hz).symm
  · exact evalA_intModMonic_f18 p

lemma redF18A_length_le (p : Poly1D) : (redF18A p).length ≤ 18 := by
  unfold redF18A
  split_ifs
  · exact Nat.zero_le 18
  · exact intModMonic_length_le p f18IntTail

/-! ### Reduction 2: Modulo `f18(b)` and `g17(a, b)` on `Poly3D` -/

lemma eval3D_take_add_drop :
    ∀ (d : ℕ) (qs : Poly3D),
      eval3D qs = eval3D (qs.take d) + bL ^ d * eval3D (qs.drop d)
  | 0, qs => by simp [eval3D]
  | d + 1, [] => by simp [eval3D]
  | d + 1, q :: qs => by
    simp only [List.take_succ_cons, List.drop_succ_cons, eval3D,
      eval3D_take_add_drop d qs, pow_succ']
    ring

lemma aeval_bL_f18 : aeval bL f18 = 0 := by
  have hroot : (g17.map (algebraMap K18 L2448)).eval bL = 0 := by
    have h1 : g17.map (algebraMap K18 L2448) = g17E.map (algebraMap E144 L2448) := by
      change g17.map (algebraMap K18 L2448) = (g17.map (algebraMap K18 E144)).map (algebraMap E144 L2448)
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K18 E144 L2448]
    rw [h1]
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using aeval_bL_g17E
  exact aeval_f18_eq_zero_of_eval_map_g17 (IsScalarTower.toAlgHom ℚ K18 L2448) hroot

lemma evalB_f18_zero : evalIntPoly (Int.cast : ℤ → L2448) f18IntTail bL + bL ^ 18 = 0 :=
  f18_evalIntPoly_eq_zero aeval_bL_f18

lemma eval3D_map_scaleZ (top : Poly2D) :
    ∀ (cs : List ℤ),
      eval3D (cs.map (fun c => poly2DScaleZ c top)) =
        evalAB top * evalIntPoly (Int.cast : ℤ → L2448) cs bL
  | [] => by simp [eval3D, evalIntPoly]
  | c :: cs => by
    simp only [List.map_cons, eval3D, evalAB_poly2DScaleZ, eval3D_map_scaleZ top cs, evalIntPoly]
    ring

def stepModB_F18 (q : Poly2D) (acc : Poly3D) : Poly3D :=
  let qs := q :: acc
  match qs.drop 18 with
  | [top] => poly3DSub (qs.take 18) (f18IntTail.map (fun c => poly2DScaleZ c top))
  | _ => qs

def redB_F18 : Poly3D → Poly3D
  | [] => []
  | q :: qs => stepModB_F18 q (redB_F18 qs)

lemma eval3D_stepModB_F18 (q : Poly2D) (acc : Poly3D) :
    eval3D (stepModB_F18 q acc) = evalAB q + bL * eval3D acc := by
  unfold stepModB_F18
  dsimp only
  generalize hdrop : (q :: acc).drop 18 = hi
  cases hi with
  | nil => rfl
  | cons top rest =>
    cases rest with
    | nil =>
      rw [eval3D_poly3DSub, eval3D_map_scaleZ]
      have hsplit := eval3D_take_add_drop 18 (q :: acc)
      rw [hdrop] at hsplit
      simp only [eval3D, mul_zero, add_zero] at hsplit
      linear_combination -hsplit - evalAB top * evalB_f18_zero
    | cons _ _ => rfl

lemma eval3D_redB_F18 : ∀ (A : Poly3D), eval3D (redB_F18 A) = eval3D A
  | [] => rfl
  | q :: qs => by rw [redB_F18, eval3D_stepModB_F18, eval3D_redB_F18 qs]; rfl

lemma redB_F18_length_le : ∀ (A : Poly3D), (redB_F18 A).length ≤ 18
  | [] => Nat.zero_le 18
  | q :: qs => by
    have ih := redB_F18_length_le qs
    unfold redB_F18 stepModB_F18
    dsimp only
    generalize hdrop : (q :: redB_F18 qs).drop 18 = hi
    cases hi with
    | nil => exact List.drop_eq_nil_iff.mp hdrop
    | cons top rest =>
      cases rest with
      | nil =>
        have hlen_sub : ∀ (u v : Poly3D), (poly3DSub u v).length = max u.length v.length := by
          have hadd : ∀ (u v : Poly3D), (poly3DAdd u v).length = max u.length v.length := by
            intro u
            induction u with
            | nil => simp [poly3DAdd]
            | cons x u ihu =>
              intro v
              cases v <;> simp [poly3DAdd, ihu, Nat.succ_max_succ]
          intro u v
          rw [poly3DSub, hadd, poly3DNeg, List.length_map]
        rw [hlen_sub]
        have h1 : ((q :: redB_F18 qs).take 18).length ≤ 18 := List.length_take_le _ _
        have h2 : (f18IntTail.map (fun c => poly2DScaleZ c top)).length = 18 := by
          rw [List.length_map]; rfl
        omega
      | cons r₂ rs =>
        have hlen : (top :: r₂ :: rs).length = (q :: redB_F18 qs).length - 18 := by
          rw [← hdrop, List.length_drop]
        simp only [List.length_cons] at hlen
        omega

def divXSubA1D : List ℤ → List Poly1D
  | [] => []
  | [_] => []
  | _ :: c' :: cs' => (c' :: cs') :: divXSubA1D (c' :: cs')

def g17ZaFull : List Poly1D :=
  divXSubA1D (f18IntTail ++ [1])

def g17ZaTail : List Poly1D :=
  g17ZaFull.take 17

lemma evalA_divXSubA1D :
    ∀ (cs : List ℤ),
      (divXSubA1D cs).map evalA =
        (listDivXSubC a18 (cs.map (Int.cast : ℤ → K18))).map (algebraMap K18 L2448)
  | [] => rfl
  | [_] => rfl
  | _ :: c' :: cs' => by
    simp only [divXSubA1D, List.map_cons, listDivXSubC, evalA_divXSubA1D (c' :: cs')]
    congr 1
    have hle : ∀ xs : List ℤ,
        algebraMap K18 L2448 (listEval (xs.map (Int.cast : ℤ → K18)) a18) = evalA xs := by
      intro xs
      induction xs with
      | nil => simp [listEval, listEvalMap, evalA, evalIntPoly]
      | cons x xs' ih =>
        simp only [List.map_cons, listEval, listEvalMap, id_eq, map_add, map_mul,
          evalA, evalIntPoly] at ih ⊢
        rw [ih, map_intCast]
        rfl
    exact (hle (c' :: cs')).symm

lemma eval_g17ZaTail_add_pow17 :
    eval3D (g17ZaTail.map (fun p => [p])) + bL ^ 17 = 0 := by
  have hfull : g17ZaFull = g17ZaTail ++ [[1]] := by decide
  have h17_len : g17ZaTail.length = 17 := by decide
  have hev_list :
      ∀ (ps : List Poly1D),
        eval3D (ps.map (fun p => [p])) = listEval (ps.map evalA) bL := by
    intro ps
    induction ps with
    | nil => simp [eval3D, listEval, listEvalMap]
    | cons p ps' ih =>
      simp [eval3D, evalAB, listEval, listEvalMap, ih]
  have hsplit := eval3D_take_add_drop 17 (g17ZaFull.map (fun p => [p]))
  have hmap_full : g17ZaFull.map (fun p => [p]) =
      (g17ZaTail.map (fun p => [p])) ++ [[[1]]] := by
    rw [hfull, List.map_append]; rfl
  rw [hmap_full] at hsplit
  have hmap_len : (g17ZaTail.map (fun p => [p])).length = 17 := by rw [List.length_map, h17_len]
  rw [List.take_append_of_le_length (le_of_eq hmap_len.symm),
    List.take_of_length_le (le_of_eq hmap_len),
    List.drop_append_of_le_length (le_of_eq hmap_len.symm),
    List.drop_eq_nil_of_le (le_of_eq hmap_len),
    List.nil_append] at hsplit
  simp only [eval3D, evalAB, evalA, evalIntPoly, Int.cast_one, mul_zero, add_zero, mul_one] at hsplit
  rw [← hsplit, ← hmap_full, hev_list, ← eval_toPoly]
  unfold g17ZaFull
  rw [evalA_divXSubA1D, ← map_toPoly]
  have hg17 : toPoly (listDivXSubC a18 ((f18IntTail ++ [1]).map (Int.cast : ℤ → K18))) = g17 := by
    rw [g17_eq_toPoly]
    unfold g17Coeffs
    simp
  rw [hg17]
  have hmap_g17 : g17.map (algebraMap K18 L2448) = g17E.map (algebraMap E144 L2448) := by
    change g17.map (algebraMap K18 L2448) = (g17.map (algebraMap K18 E144)).map (algebraMap E144 L2448)
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K18 E144 L2448]
  rw [hmap_g17]
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using aeval_bL_g17E

def redB_G17 (qs : Poly3D) : Poly3D :=
  match qs.drop 17 with
  | [top17] =>
    poly3DSub (qs.take 17)
      (g17ZaTail.map (fun g_j => top17.map (fun p => redF18A (polyMul1D g_j p))))
  | _ => qs

lemma evalAB_mul_evalA (g : Poly1D) :
    ∀ (q : Poly2D),
      evalAB (q.map (fun p => redF18A (polyMul1D g p))) = evalA g * evalAB q
  | [] => by simp [evalAB]
  | p :: ps => by
    rw [List.map_cons, evalAB, evalA_redF18A]
    have hmul : evalA (polyMul1D g p) = evalA g * evalA p := evalIntPoly_polyMul1D aL g p
    rw [hmul, evalAB_mul_evalA g ps]
    simp only [evalAB]
    ring

lemma eval3D_redB_G17 (qs : Poly3D) : eval3D (redB_G17 qs) = eval3D qs := by
  unfold redB_G17
  generalize hdrop : qs.drop 17 = hi
  cases hi with
  | nil => rfl
  | cons top17 rest =>
    cases rest with
    | nil =>
      rw [eval3D_poly3DSub]
      have hmap : ∀ (gs : List Poly1D),
          eval3D (gs.map (fun g_j => top17.map (fun p => redF18A (polyMul1D g_j p)))) =
            evalAB top17 * eval3D (gs.map (fun p => [p])) := by
        intro gs
        induction gs with
        | nil => simp [eval3D]
        | cons g gs' ih =>
          simp only [List.map_cons, eval3D, evalAB_mul_evalA, evalAB, mul_zero, add_zero, ih]
          ring
      rw [hmap]
      have hsplit := eval3D_take_add_drop 17 qs
      rw [hdrop] at hsplit
      simp only [eval3D, mul_zero, add_zero] at hsplit
      linear_combination -hsplit - evalAB top17 * eval_g17ZaTail_add_pow17
    | cons _ _ => rfl

lemma redB_G17_length_le {qs : Poly3D} (h : qs.length ≤ 18) : (redB_G17 qs).length ≤ 17 := by
  unfold redB_G17
  generalize hdrop : qs.drop 17 = hi
  cases hi with
  | nil => exact List.drop_eq_nil_iff.mp hdrop
  | cons top17 rest =>
    cases rest with
    | nil =>
      have hadd : ∀ (u v : Poly3D), (poly3DAdd u v).length = max u.length v.length := by
        intro u; induction u with
        | nil => simp [poly3DAdd]
        | cons x u ihu => intro v; cases v <;> simp [poly3DAdd, ihu, Nat.succ_max_succ]
      unfold poly3DSub
      rw [hadd, poly3DNeg, List.length_map, List.length_map]
      have h1 : (qs.take 17).length ≤ 17 := List.length_take_le _ _
      have h2 : g17ZaTail.length = 17 := by decide
      omega
    | cons r₂ rs =>
      have hlen : (top17 :: r₂ :: rs).length = qs.length - 17 := by
        rw [← hdrop, List.length_drop]
      simp only [List.length_cons] at hlen
      omega

/-! ### Reduction 3 & 4: Exact Division by `dZk18` and Reduction Modulo `h8(a, β)` -/

def exactDivInt (d c : ℤ) : Option ℤ :=
  let q := c / d
  if d * q == c then some q else none

lemma exactDivInt_sound {d c q : ℤ} (h : exactDivInt d c = some q) :
    (d : L2448) * (q : L2448) = (c : L2448) := by
  unfold exactDivInt at h
  dsimp only at h
  split_ifs at h with heq
  injection h with hq
  have hZ : d * q = c := by rw [← hq]; exact eq_of_beq heq
  exact_mod_cast hZ

def exactDiv1D (d : ℤ) (p : Poly1D) : Option Poly1D :=
  p.mapM (exactDivInt d)

def exactDiv2D (d : ℤ) (q : Poly2D) : Option Poly2D :=
  q.mapM (exactDiv1D d)

def exactDiv3D (d : ℤ) (A : Poly3D) : Option Poly3D :=
  A.mapM (exactDiv2D d)

lemma exactDiv1D_sound {d : ℤ} :
    ∀ {p p' : Poly1D}, exactDiv1D d p = some p' →
      (d : L2448) * evalA p' = evalA p ∧ p'.length = p.length
  | [], _, h => by
    change some [] = some _ at h
    injection h with hp'
    subst hp'
    simp [evalA, evalIntPoly]
  | c :: cs, _, h => by
    unfold exactDiv1D at h
    rw [List.mapM_cons] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨qc, hqc, hrest⟩
    rcases Option.bind_eq_some_iff.mp hrest with ⟨qcs, hqcs, hp'⟩
    injection hp' with hp'_eq
    subst hp'_eq
    obtain ⟨ih_ev, ih_len⟩ := exactDiv1D_sound hqcs
    refine ⟨?_, by simp [ih_len]⟩
    simp only [evalA, evalIntPoly] at ih_ev ⊢
    linear_combination exactDivInt_sound hqc + aL * ih_ev

lemma exactDiv2D_eval_and_len {d : ℤ} :
    ∀ {q q' : Poly2D}, exactDiv2D d q = some q' →
      (d : L2448) * evalAB q' = evalAB q ∧ q'.length = q.length ∧
        ((∀ p ∈ q, p.length ≤ 18) → ∀ p' ∈ q', p'.length ≤ 18)
  | [], _, h => by
    change some [] = some _ at h
    injection h with hq'
    subst hq'
    simp [evalAB]
  | p :: ps, _, h => by
    unfold exactDiv2D at h
    rw [List.mapM_cons] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨p', hp', hrest⟩
    rcases Option.bind_eq_some_iff.mp hrest with ⟨ps', hps', hq'⟩
    injection hq' with hq'_eq
    subst hq'_eq
    obtain ⟨hp_ev, hp_len⟩ := exactDiv1D_sound hp'
    obtain ⟨ih_ev, ih_len, ih_plen⟩ := exactDiv2D_eval_and_len hps'
    refine ⟨?_, by simp [ih_len], ?_⟩
    · simp only [evalAB]
      linear_combination hp_ev + betaL * ih_ev
    · intro hplen x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · rw [hp_len]; exact hplen p List.mem_cons_self
      · exact ih_plen (fun y hy => hplen y (List.mem_cons_of_mem p hy)) x hmem

lemma exactDiv3D_eval_and_len {d : ℤ} :
    ∀ {A A' : Poly3D}, exactDiv3D d A = some A' →
      (d : L2448) * eval3D A' = eval3D A ∧ A'.length = A.length ∧
        ((∀ q ∈ A, ∀ p ∈ q, p.length ≤ 18) → ∀ q' ∈ A', ∀ p' ∈ q', p'.length ≤ 18)
  | [], _, h => by
    change some [] = some _ at h
    injection h with hA'
    subst hA'
    simp [eval3D]
  | q :: qs, _, h => by
    unfold exactDiv3D at h
    rw [List.mapM_cons] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨q', hq', hrest⟩
    rcases Option.bind_eq_some_iff.mp hrest with ⟨qs', hqs', hA'⟩
    injection hA' with hA'_eq
    subst hA'_eq
    obtain ⟨hq_ev, _, hq_plen⟩ := exactDiv2D_eval_and_len hq'
    obtain ⟨ih_ev, ih_len, ih_plen⟩ := exactDiv3D_eval_and_len hqs'
    refine ⟨?_, by simp [ih_len], ?_⟩
    · simp only [eval3D]
      linear_combination hq_ev + bL * ih_ev
    · intro hplen x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact hq_plen (hplen q List.mem_cons_self)
      · exact ih_plen (fun y hy => hplen y (List.mem_cons_of_mem q hy)) x hmem

def h8ZaTail : List Poly1D :=
  [okToZa c0Ok18, [], okToZa c2Ok18, [], okToZa c4Ok18, [], okToZa c6Ok18, []]

lemma evalAB_take_add_drop :
    ∀ (d : ℕ) (ps : Poly2D),
      evalAB ps = evalAB (ps.take d) + betaL ^ d * evalAB (ps.drop d)
  | 0, ps => by simp [evalAB]
  | d + 1, [] => by simp [evalAB]
  | d + 1, p :: ps => by
    simp only [List.take_succ_cons, List.drop_succ_cons, evalAB,
      evalAB_take_add_drop d ps, pow_succ']
    ring

lemma evalAB_h8ZaTail_add_pow8 :
    evalAB h8ZaTail + (dZk18 : L2448) * betaL ^ 8 = 0 := by
  have hroot : (h8.map (algebraMap K18 L2448)).eval betaL = 0 := by
    have hE : (h8.map (algebraMap K18 E144)).eval betaE = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using aeval_betaE_h8
    have hmap := congrArg (algebraMap E144 L2448) hE
    rw [map_zero, ← UniformizerValuation.eval_map_apply, Polynomial.map_map] at hmap
    simpa [betaL, IsScalarTower.algebraMap_eq K18 E144 L2448] using hmap
  have hh8_eq : h8.map (algebraMap K18 L2448) =
      toPoly (([evalOk18 c0Ok18, 0, evalOk18 c2Ok18, 0, evalOk18 c4Ok18, 0,
        evalOk18 c6Ok18, 0] ++ [1]).map (algebraMap K18 L2448)) := by
    change (toPoly (h8Tail ++ [1])).map (algebraMap K18 L2448) = _
    rw [map_toPoly]; rfl
  rw [hh8_eq, eval_toPoly] at hroot
  simp only [List.map_cons, List.map_nil, map_zero, map_one,
    List.cons_append, List.nil_append, listEval, listEvalMap, id_eq] at hroot
  have hmul := congrArg (fun x : L2448 => (dZk18 : L2448) * x) hroot
  simp only [mul_zero] at hmul
  have hab : evalAB h8ZaTail =
      evalA (okToZa c0Ok18) + betaL ^ 2 * evalA (okToZa c2Ok18) +
        betaL ^ 4 * evalA (okToZa c4Ok18) + betaL ^ 6 * evalA (okToZa c6Ok18) := by
    dsimp only [h8ZaTail, evalAB]
    have h0 : evalA [] = 0 := rfl
    rw [h0]
    ring
  rw [hab, evalA_okToZa, evalA_okToZa, evalA_okToZa, evalA_okToZa]
  linear_combination hmul

def stepModBeta_H8 (p : Poly1D) (acc : Poly2D) : Option Poly2D :=
  let ps := p :: acc
  match ps.drop 8 with
  | [top] => do
    let subTerm ← h8ZaTail.mapM (fun h_m => exactDiv1D dZk18 (redF18A (polyMul1D h_m top)))
    some (poly2DSub (ps.take 8) subTerm)
  | _ => some ps

def redBeta_H8 : Poly2D → Option Poly2D
  | [] => some []
  | p :: ps => do
    let acc ← redBeta_H8 ps
    stepModBeta_H8 p acc

lemma dZk18_L2448_ne_zero : (dZk18 : L2448) ≠ 0 :=
  Int.cast_ne_zero.mpr (by decide)

lemma stepModBeta_H8_sound {p : Poly1D} {acc res : Poly2D}
    (hp : p.length ≤ 18) (hacc_len : acc.length ≤ 8) (hacc_p : ∀ r ∈ acc, r.length ≤ 18)
    (h : stepModBeta_H8 p acc = some res) :
    evalAB res = evalA p + betaL * evalAB acc ∧
      res.length ≤ 8 ∧ (∀ r ∈ res, r.length ≤ 18) := by
  unfold stepModBeta_H8 at h
  dsimp only at h
  generalize hdrop : (p :: acc).drop 8 = hi at h
  cases hi with
  | nil =>
    injection h with hres
    subst hres
    refine ⟨rfl, List.drop_eq_nil_iff.mp hdrop, ?_⟩
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hm
    · exact hp
    · exact hacc_p r hm
  | cons top rest =>
    cases rest with
    | nil =>
      rcases Option.bind_eq_some_iff.mp h with ⟨subTerm, hsub, hres⟩
      injection hres with hres_eq
      subst hres_eq
      have hmapM :
          ∀ (hs : List Poly1D) (out : Poly2D),
            hs.mapM (fun h_m => exactDiv1D dZk18 (redF18A (polyMul1D h_m top))) = some out →
              (dZk18 : L2448) * evalAB out = evalA top * evalAB hs ∧
                out.length = hs.length ∧ (∀ r ∈ out, r.length ≤ 18) := by
        intro hs
        induction hs with
        | nil =>
          intro out hout
          change some [] = some out at hout
          injection hout with hout_eq
          subst hout_eq
          simp [evalAB]
        | cons h₀ hs' ih =>
          intro out hout
          rw [List.mapM_cons] at hout
          rcases Option.bind_eq_some_iff.mp hout with ⟨r₀, hr₀, hrest'⟩
          rcases Option.bind_eq_some_iff.mp hrest' with ⟨rs', hrs', hout_eq⟩
          injection hout_eq with hout_eq'
          subst hout_eq'
          obtain ⟨hr₀_ev, hr₀_len⟩ := exactDiv1D_sound hr₀
          rw [evalA_redF18A] at hr₀_ev
          have hmul0 : evalA (polyMul1D h₀ top) = evalA h₀ * evalA top :=
            evalIntPoly_polyMul1D aL h₀ top
          rw [hmul0] at hr₀_ev
          obtain ⟨ih_ev, ih_len, ih_p⟩ := ih rs' hrs'
          refine ⟨?_, by simp [ih_len], ?_⟩
          · simp only [evalAB]
            linear_combination hr₀_ev + betaL * ih_ev
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hm
            · rw [hr₀_len]; exact redF18A_length_le _
            · exact ih_p x hm
      obtain ⟨hsub_ev, hsub_len, hsub_p⟩ := hmapM h8ZaTail subTerm hsub
      have hsplit := evalAB_take_add_drop 8 (p :: acc)
      rw [hdrop] at hsplit
      simp only [evalAB, mul_zero, add_zero] at hsplit
      refine ⟨?_, ?_, ?_⟩
      · rw [evalAB_poly2DSub]
        apply mul_left_cancel₀ dZk18_L2448_ne_zero
        linear_combination -hsub_ev - (dZk18 : L2448) * hsplit -
          evalA top * evalAB_h8ZaTail_add_pow8
      · unfold poly2DSub poly2DAdd
        have hadd : ∀ (u v : Poly2D), (intMatAdd u v).length = max u.length v.length := by
          intro u; induction u with
          | nil => simp [intMatAdd]
          | cons x u ihu => intro v; cases v <;> simp [intMatAdd, ihu, Nat.succ_max_succ]
        rw [hadd, poly2DNeg, List.length_map, hsub_len]
        have h1 : ((p :: acc).take 8).length ≤ 8 := List.length_take_le _ _
        have h2 : h8ZaTail.length = 8 := rfl
        omega
      · have hsub2D_p : ∀ (u v : Poly2D),
            (∀ r ∈ u, r.length ≤ 18) → (∀ r ∈ v, r.length ≤ 18) →
            ∀ r ∈ poly2DSub u v, r.length ≤ 18 := by
          have hneg1D : ∀ x : Poly1D, (intVecNeg x).length = x.length := by
            intro x; induction x <;> simp [intVecNeg, *]
          have hadd2D : ∀ (u v : Poly2D),
              (∀ r ∈ u, r.length ≤ 18) → (∀ r ∈ v, r.length ≤ 18) →
              ∀ r ∈ intMatAdd u v, r.length ≤ 18 := by
            intro u; induction u with
            | nil => intro v _ hv; simpa [intMatAdd] using hv
            | cons x u ihu =>
              intro v hu hv r hr
              cases v with
              | nil => simpa [intMatAdd] using hu r hr
              | cons y v' =>
                simp only [intMatAdd, List.mem_cons] at hr
                rcases hr with rfl | hm
                · rw [intVecAdd_length]
                  have hx := hu x List.mem_cons_self
                  have hy := hv y List.mem_cons_self
                  omega
                · exact ihu v' (fun z hz => hu z (List.mem_cons_of_mem x hz))
                    (fun z hz => hv z (List.mem_cons_of_mem y hz)) r hm
          intro u v hu hv
          apply hadd2D u (poly2DNeg v) hu
          intro r hr
          rw [poly2DNeg, List.mem_map] at hr
          rcases hr with ⟨z, hz, rfl⟩
          rw [hneg1D]
          exact hv z hz
        apply hsub2D_p _ _ _ hsub_p
        intro r hr
        have hmem := List.mem_of_mem_take hr
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hm
        · exact hp
        · exact hacc_p r hm
    | cons r₂ rs =>
      have hlen : (top :: r₂ :: rs).length = (p :: acc).length - 8 := by
        rw [← hdrop, List.length_drop]
      simp only [List.length_cons] at hlen
      omega

lemma redBeta_H8_sound :
    ∀ {q res : Poly2D}, (∀ p ∈ q, p.length ≤ 18) →
      redBeta_H8 q = some res →
      evalAB res = evalAB q ∧ res.length ≤ 8 ∧ (∀ r ∈ res, r.length ≤ 18)
  | [], _, _, h => by
    change some [] = some _ at h
    injection h with hres
    subst hres
    simp [evalAB]
  | p :: ps, _, hq, h => by
    unfold redBeta_H8 at h
    rcases Option.bind_eq_some_iff.mp h with ⟨acc, hacc, hstep⟩
    obtain ⟨ih_ev, ih_len, ih_p⟩ := redBeta_H8_sound
      (fun r hr => hq r (List.mem_cons_of_mem p hr)) hacc
    obtain ⟨hs_ev, hs_len, hs_p⟩ := stepModBeta_H8_sound
      (hq p List.mem_cons_self) ih_len ih_p hstep
    rw [ih_ev] at hs_ev
    exact ⟨hs_ev, hs_len, hs_p⟩

/-! ### Top-Level Certified Multiplication `rlMul3D` -/

def rlMul3D (A B : Poly3D) : Option Poly3D :=
  if !(validShape3D A && validShape3D B) then none else do
    let W0 := (kroneckerMul3D A B).map (fun q => q.map redF18A)
    let W1 := redB_G17 (redB_F18 W0)
    let W2 ← exactDiv3D dZk18 W1
    W2.mapM redBeta_H8

lemma poly2D_ops_preserve_len18 :
    ∀ (A : Poly3D), (∀ q ∈ A, ∀ p ∈ q, p.length ≤ 18) →
      (∀ q ∈ redB_G17 (redB_F18 A), ∀ p ∈ q, p.length ≤ 18) := by
  have hneg1D : ∀ x : Poly1D, (intVecNeg x).length = x.length := by
    intro x; induction x <;> simp [intVecNeg, *]
  have hadd2D : ∀ (u v : Poly2D),
      (∀ p ∈ u, p.length ≤ 18) → (∀ p ∈ v, p.length ≤ 18) →
      ∀ p ∈ poly2DAdd u v, p.length ≤ 18 := by
    intro u; induction u with
    | nil => intro v _ hv; simpa [poly2DAdd, intMatAdd] using hv
    | cons x u ihu =>
      intro v hu hv p hp
      cases v with
      | nil => simpa [poly2DAdd, intMatAdd] using hu p hp
      | cons y v' =>
        simp only [poly2DAdd, intMatAdd, List.mem_cons] at hp
        rcases hp with rfl | hm
        · rw [intVecAdd_length]; have := hu x List.mem_cons_self; have := hv y List.mem_cons_self; omega
        · exact ihu v' (fun z hz => hu z (List.mem_cons_of_mem x hz))
            (fun z hz => hv z (List.mem_cons_of_mem y hz)) p hm
  have hsub2D : ∀ (u v : Poly2D),
      (∀ p ∈ u, p.length ≤ 18) → (∀ p ∈ v, p.length ≤ 18) →
      ∀ p ∈ poly2DSub u v, p.length ≤ 18 := by
    intro u v hu hv
    apply hadd2D u (poly2DNeg v) hu
    intro p hp; rw [poly2DNeg, List.mem_map] at hp; rcases hp with ⟨z, hz, rfl⟩
    rw [hneg1D]; exact hv z hz
  have hadd3D : ∀ (U V : Poly3D),
      (∀ q ∈ U, ∀ p ∈ q, p.length ≤ 18) → (∀ q ∈ V, ∀ p ∈ q, p.length ≤ 18) →
      ∀ q ∈ poly3DAdd U V, ∀ p ∈ q, p.length ≤ 18 := by
    intro U; induction U with
    | nil => intro V _ hV; simpa [poly3DAdd] using hV
    | cons q₁ U ihU =>
      intro V hU hV q hq
      cases V with
      | nil => simpa [poly3DAdd] using hU q hq
      | cons q₂ V' =>
        simp only [poly3DAdd, List.mem_cons] at hq
        rcases hq with rfl | hm
        · exact hadd2D q₁ q₂ (hU q₁ List.mem_cons_self) (hV q₂ List.mem_cons_self)
        · exact ihU V' (fun z hz => hU z (List.mem_cons_of_mem q₁ hz))
            (fun z hz => hV z (List.mem_cons_of_mem q₂ hz)) q hm
  have hsub3D : ∀ (U V : Poly3D),
      (∀ q ∈ U, ∀ p ∈ q, p.length ≤ 18) → (∀ q ∈ V, ∀ p ∈ q, p.length ≤ 18) →
      ∀ q ∈ poly3DSub U V, ∀ p ∈ q, p.length ≤ 18 := by
    intro U V hU hV
    apply hadd3D U (poly3DNeg V) hU
    intro q hq p hp
    rw [poly3DNeg, List.mem_map] at hq
    obtain ⟨qv, hqv, rfl⟩ := hq
    rw [poly2DNeg, List.mem_map] at hp
    obtain ⟨pv, hpv, rfl⟩ := hp
    rw [hneg1D]; exact hV qv hqv pv hpv
  have hredF18 : ∀ (U : Poly3D), (∀ q ∈ U, ∀ p ∈ q, p.length ≤ 18) →
      ∀ q ∈ redB_F18 U, ∀ p ∈ q, p.length ≤ 18 := by
    intro U; induction U with
    | nil => simp [redB_F18]
    | cons q₀ U' ih =>
      intro hU
      have hih := ih (fun z hz => hU z (List.mem_cons_of_mem q₀ hz))
      have hcons : ∀ q ∈ q₀ :: redB_F18 U', ∀ p ∈ q, p.length ≤ 18 := by
        intro q hq; simp only [List.mem_cons] at hq
        rcases hq with hq_eq | hm
        · rw [hq_eq]; exact hU q₀ List.mem_cons_self
        · exact hih q hm
      unfold redB_F18 stepModB_F18; dsimp only
      generalize hdrop : (q₀ :: redB_F18 U').drop 18 = hi
      cases hi with
      | nil => exact hcons
      | cons top rest =>
        cases rest with
        | nil =>
          apply hsub3D
          · intro q hq; exact hcons q (List.mem_of_mem_take hq)
          · intro q hq p hp
            rw [List.mem_map] at hq; rcases hq with ⟨c, _, rfl⟩
            rw [poly2DScaleZ, List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
            rw [intVecScale_length]
            have htop : top ∈ q₀ :: redB_F18 U' := by
              have : top ∈ (q₀ :: redB_F18 U').drop 18 := by rw [hdrop]; exact List.mem_cons_self
              exact List.mem_of_mem_drop this
            exact hcons top htop p₀ hp₀
        | cons _ _ => exact hcons
  intro A hA
  have h1 := hredF18 A hA
  unfold redB_G17
  generalize hdrop : (redB_F18 A).drop 17 = hi
  cases hi with
  | nil => exact h1
  | cons top17 rest =>
    cases rest with
    | nil =>
      have hsub3D_top : ∀ q ∈ g17ZaTail.map (fun g_j => top17.map (fun p => redF18A (polyMul1D g_j p))),
          ∀ p ∈ q, p.length ≤ 18 := by
        intro q hq p hp
        rw [List.mem_map] at hq; obtain ⟨g_j, _, rfl⟩ := hq
        rw [List.mem_map] at hp; obtain ⟨p₀, _, rfl⟩ := hp
        exact redF18A_length_le _
      exact hsub3D _ _ (fun q hq => h1 q (List.mem_of_mem_take hq)) hsub3D_top
    | cons _ _ => exact h1

theorem eval3D_rlMul3D {A B C : Poly3D} (h : rlMul3D A B = some C) :
    (dZk18 : L2448) * eval3D C = eval3D A * eval3D B ∧ validShape3D C = true := by
  unfold rlMul3D at h
  by_cases hv : validShape3D A && validShape3D B
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rw [Bool.and_eq_true] at hv
    rcases Option.bind_eq_some_iff.mp h with ⟨W2, hW2, hC⟩
    set W0 := (kroneckerMul3D A B).map (fun q => q.map redF18A)
    set W1 := redB_G17 (redB_F18 W0)
    have hW0_ev : eval3D W0 = eval3D A * eval3D B := by
      rw [← eval3D_kroneckerMul3D hv.1 hv.2]
      have hmap : ∀ U : Poly3D, eval3D (U.map (fun q => q.map redF18A)) = eval3D U := by
        intro U; induction U with
        | nil => rfl
        | cons q U' ihU =>
          have hq : ∀ r : Poly2D, evalAB (r.map redF18A) = evalAB r := by
            intro r; induction r with
            | nil => rfl
            | cons p r' ihr => simp [evalAB, evalA_redF18A, ihr]
          simp [eval3D, hq, ihU]
      exact hmap (kroneckerMul3D A B)
    have hW0_p : ∀ q ∈ W0, ∀ p ∈ q, p.length ≤ 18 := by
      intro q hq p hp
      rw [List.mem_map] at hq; obtain ⟨qw, _, rfl⟩ := hq
      rw [List.mem_map] at hp; obtain ⟨pw, _, rfl⟩ := hp
      exact redF18A_length_le _
    have hW1_ev : eval3D W1 = eval3D A * eval3D B := by
      dsimp only [W1]
      rw [eval3D_redB_G17, eval3D_redB_F18, hW0_ev]
    have hW1_len : W1.length ≤ 17 := redB_G17_length_le (redB_F18_length_le W0)
    have hW1_p : ∀ q ∈ W1, ∀ p ∈ q, p.length ≤ 18 := poly2D_ops_preserve_len18 W0 hW0_p
    obtain ⟨hW2_ev, hW2_len, hW2_p⟩ := exactDiv3D_eval_and_len hW2
    have hW2_p' : ∀ q' ∈ W2, ∀ p' ∈ q', p'.length ≤ 18 := hW2_p hW1_p
    have hmapM : ∀ (U V : Poly3D),
        (∀ q ∈ U, ∀ p ∈ q, p.length ≤ 18) →
        U.mapM redBeta_H8 = some V →
        eval3D V = eval3D U ∧ V.length = U.length ∧
          (∀ q ∈ V, q.length ≤ 8 ∧ ∀ p ∈ q, p.length ≤ 18) := by
      intro U; induction U with
      | nil =>
        intro V _ hV
        change some [] = some V at hV
        injection hV with hV_eq; subst hV_eq
        simp [eval3D]
      | cons q₀ U' ih =>
        intro V hUp hV
        rw [List.mapM_cons] at hV
        rcases Option.bind_eq_some_iff.mp hV with ⟨r₀, hr₀, hrest⟩
        rcases Option.bind_eq_some_iff.mp hrest with ⟨rs', hrs', hV_eq⟩
        injection hV_eq with hV_eq'; subst hV_eq'
        obtain ⟨hr₀_ev, hr₀_len, hr₀_p⟩ := redBeta_H8_sound (hUp q₀ List.mem_cons_self) hr₀
        obtain ⟨ih_ev, ih_len, ih_q⟩ := ih rs' (fun z hz => hUp z (List.mem_cons_of_mem q₀ hz)) hrs'
        refine ⟨?_, by simp [ih_len], ?_⟩
        · simp [eval3D, hr₀_ev, ih_ev]
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hm
          · exact ⟨hr₀_len, hr₀_p⟩
          · exact ih_q x hm
    obtain ⟨hC_ev, hC_len, hC_q⟩ := hmapM W2 C hW2_p' hC
    refine ⟨?_, ?_⟩
    · rw [hC_ev, hW2_ev, hW1_ev]
    · rw [validShape3D_iff]
      exact ⟨by omega, hC_q⟩
  · simp [hv] at h

end TruthMines.Results.InverseGaloisOverQ
