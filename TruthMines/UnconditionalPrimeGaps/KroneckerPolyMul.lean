import TruthMines.UnconditionalPrimeGaps.Witness49BgCore

/-!
# Balanced-Tree Kronecker Bit-Packed Polynomial and Chebyshev Multiplication

Implements Peano-free balanced-binary-tree Kronecker bit-packing (`mkTreePows`, `treePack`,
`treeUnpack`) backed by native GMP `Nat.mul` in Lean's kernel, with unconditional correctness
theorems for 1D polynomial convolution (`fastPolyMulGuarded`) and Chebyshev multiplication
(`fastChebMulK`, `inChebTube_sTubeMul88K`).
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Base-`B` Positional Packing and Balanced Binary Tree Evaluators -/

def packNat (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + B * packNat B xs

lemma packNat_append (B : ℕ) :
    ∀ (xs ys : List ℕ), packNat B (xs ++ ys) = packNat B xs + B ^ xs.length * packNat B ys
  | [], ys => by simp [packNat]
  | x :: xs, ys => by
      simp only [List.cons_append, packNat, List.length_cons, packNat_append B xs ys, pow_succ']
      ring

lemma packNat_replicate_zero (B : ℕ) : ∀ (k : ℕ), packNat B (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, packNat, packNat_replicate_zero B k]

lemma packNat_lt_pow {B : ℕ} :
    ∀ (zs : List ℕ), (∀ c ∈ zs, c < B) → packNat B zs < B ^ zs.length
  | [], _ => by simp [packNat]
  | z :: zs, hlt => by
      have hz : z < B := hlt z List.mem_cons_self
      have hzs : packNat B zs < B ^ zs.length :=
        packNat_lt_pow zs (fun c hc => hlt c (List.mem_cons_of_mem _ hc))
      simp only [packNat, List.length_cons, pow_succ']
      have hle : packNat B zs + 1 ≤ B ^ zs.length := Nat.succ_le_of_lt hzs
      calc z + B * packNat B zs
          < B + B * packNat B zs := Nat.add_lt_add_right hz _
        _ = B * (packNat B zs + 1) := by ring
        _ ≤ B * B ^ zs.length := Nat.mul_le_mul_left B hle

def specTreePows : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d + 1, B => (B ^ (2 ^ d)) :: specTreePows d B

def mkTreePows : ℕ → ℕ → ℕ × List ℕ
  | 0, B => (B, [])
  | d + 1, B =>
      match mkTreePows d B with
      | (p, ps) =>
          optBind (forceNatB (p * p)) (0, []) fun p2 =>
          (p2, p :: ps)

lemma mkTreePows_eq :
    ∀ (d B : ℕ), mkTreePows d B = (B ^ (2 ^ d), specTreePows d B)
  | 0, B => by simp [mkTreePows, specTreePows]
  | d + 1, B => by
      simp only [mkTreePows, specTreePows, mkTreePows_eq d B, forceNatB_eq, optBind_some]
      refine Prod.ext ?_ rfl
      rw [← pow_add, ← Nat.mul_two, ← pow_succ]

def treePack : List ℕ → List ℕ → ℕ × List ℕ
  | _, [] => (0, [])
  | [], x :: xs => (x, xs)
  | p :: ps, x :: xs =>
      match treePack ps (x :: xs) with
      | (lo, []) => (lo, [])
      | (lo, y :: ys) =>
          match treePack ps (y :: ys) with
          | (hi, xs2) =>
              optBind (forceNatB (lo + p * hi)) (0, []) fun v =>
              (v, xs2)

lemma treePack_spec (B : ℕ) :
    ∀ (d : ℕ) (xs : List ℕ),
      treePack (specTreePows d B) xs = (packNat B (xs.take (2 ^ d)), xs.drop (2 ^ d))
  | 0, [] => by simp [specTreePows, treePack, packNat]
  | 0, x :: xs => by
      have h1 : (2 ^ 0 : ℕ) = 1 := rfl
      rw [h1]; simp [specTreePows, treePack, packNat]
  | d + 1, [] => by simp [specTreePows, treePack, packNat]
  | d + 1, x :: xs => by
      have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ, Nat.mul_two]
      simp only [specTreePows, treePack]
      have ih1 := treePack_spec B d (x :: xs)
      rw [ih1]
      cases hdrop : List.drop (2 ^ d) (x :: xs) with
      | nil =>
          dsimp only
          have hlen : (x :: xs).length ≤ 2 ^ d := List.drop_eq_nil_iff.mp hdrop
          have hlen2 : (x :: xs).length ≤ 2 ^ (d + 1) := by omega
          rw [List.take_of_length_le hlen, List.take_of_length_le hlen2,
            List.drop_eq_nil_iff.mpr hlen2]
      | cons y ys =>
          dsimp only
          have ih2 := treePack_spec B d (y :: ys)
          rw [ih2]
          simp only [forceNatB_eq, optBind_some]
          have hnotle : ¬ (x :: xs).length ≤ 2 ^ d := by
            intro hle
            have := List.drop_eq_nil_iff.mpr hle
            rw [hdrop] at this
            nomatch this
          have hlen_lo : (List.take (2 ^ d) (x :: xs)).length = 2 ^ d := by
            rw [List.length_take]; omega
          rw [← hdrop, h2d, List.take_add, packNat_append, hlen_lo, List.drop_drop]

def treeUnpack : List ℕ → ℕ → List ℕ → List ℕ
  | [], n, acc => n :: acc
  | p :: ps, n, acc =>
      optBind (forceNatB (n / p)) [] fun hi =>
      optBind (forceNatB (n % p)) [] fun lo =>
      treeUnpack ps lo (treeUnpack ps hi acc)

lemma treeUnpack_spec {B : ℕ} :
    ∀ (d : ℕ) (zs acc : List ℕ),
      zs.length = 2 ^ d → (∀ c ∈ zs, c < B) →
        treeUnpack (specTreePows d B) (packNat B zs) acc = zs ++ acc
  | 0, zs, acc, hlen, _ => by
      rcases zs with _ | ⟨z0, _ | _⟩
      · simp at hlen
      · simp [specTreePows, treeUnpack, packNat]
      · simp at hlen
  | d + 1, zs, acc, hlen, hlt => by
      have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ, Nat.mul_two]
      set zlo := zs.take (2 ^ d)
      set zhi := zs.drop (2 ^ d)
      have hzs_eq : zs = zlo ++ zhi := (List.take_append_drop (2 ^ d) zs).symm
      have hzlo_len : zlo.length = 2 ^ d := by dsimp [zlo]; rw [List.length_take]; omega
      have hzhi_len : zhi.length = 2 ^ d := by dsimp [zhi]; rw [List.length_drop]; omega
      have hzlo_lt : ∀ c ∈ zlo, c < B := fun c hc => hlt c (List.mem_of_mem_take hc)
      have hzhi_lt : ∀ c ∈ zhi, c < B := fun c hc => hlt c (List.mem_of_mem_drop hc)
      have hB_pos : 0 < B := by
        rcases zlo with _ | ⟨c0, _⟩
        · have := Nat.pos_of_ne_zero (by positivity : 2 ^ d ≠ 0)
          simp at hzlo_len; omega
        · exact Nat.zero_lt_of_lt (hzlo_lt c0 List.mem_cons_self)
      have hpow_pos : 0 < B ^ (2 ^ d) := pow_pos hB_pos _
      have hlo_lt : packNat B zlo < B ^ (2 ^ d) := by
        simpa [hzlo_len] using packNat_lt_pow zlo hzlo_lt
      have hpack : packNat B zs = packNat B zlo + B ^ (2 ^ d) * packNat B zhi := by
        conv_lhs => rw [hzs_eq]
        rw [packNat_append, hzlo_len]
      have hdiv : packNat B zs / B ^ (2 ^ d) = packNat B zhi := by
        rw [hpack, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hlo_lt, zero_add]
      have hmod : packNat B zs % B ^ (2 ^ d) = packNat B zlo := by
        rw [hpack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
      simp only [specTreePows, treeUnpack, forceNatB_eq, optBind_some, hdiv, hmod]
      rw [treeUnpack_spec d zhi acc hzhi_len hzhi_lt,
        treeUnpack_spec d zlo (zhi ++ acc) hzlo_len hzlo_lt,
        ← List.append_assoc, ← hzs_eq]

/-! ## Section 2: Non-Negative and Signed 1D Polynomial Convolution -/

def vecAddNat : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAddNat xs ys

def polyMulNat : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, ys => vecAddNat (ys.map (x * ·)) (0 :: polyMulNat xs ys)

def sListSumNat : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + sListSumNat xs

lemma packNat_vecAddNat (B : ℕ) :
    ∀ (u v : List ℕ), packNat B (vecAddNat u v) = packNat B u + packNat B v
  | [], v => by simp [vecAddNat, packNat]
  | x :: xs, [] => by simp [vecAddNat, packNat]
  | x :: xs, y :: ys => by
      simp only [vecAddNat, packNat, packNat_vecAddNat B xs ys]
      ring

lemma packNat_map_mul (B a : ℕ) :
    ∀ (v : List ℕ), packNat B (v.map (a * ·)) = a * packNat B v
  | [] => by simp [packNat]
  | y :: ys => by
      simp only [List.map_cons, packNat, packNat_map_mul B a ys]
      ring

lemma packNat_polyMulNat (B : ℕ) :
    ∀ (u v : List ℕ), packNat B (polyMulNat u v) = packNat B u * packNat B v
  | [], _ => by simp [polyMulNat, packNat]
  | x :: xs, v => by
      simp only [polyMulNat, packNat_vecAddNat, packNat_map_mul, packNat, zero_add,
        packNat_polyMulNat B xs v]
      ring

lemma sListSumNat_vecAddNat :
    ∀ (u v : List ℕ), sListSumNat (vecAddNat u v) = sListSumNat u + sListSumNat v
  | [], v => by simp [vecAddNat, sListSumNat]
  | x :: xs, [] => by simp [vecAddNat, sListSumNat]
  | x :: xs, y :: ys => by
      simp only [vecAddNat, sListSumNat, sListSumNat_vecAddNat xs ys]
      omega

lemma sListSumNat_map_mul (a : ℕ) :
    ∀ (v : List ℕ), sListSumNat (v.map (a * ·)) = a * sListSumNat v
  | [] => by simp [sListSumNat]
  | y :: ys => by
      simp only [List.map_cons, sListSumNat, sListSumNat_map_mul a ys]
      ring

lemma sListSumNat_polyMulNat :
    ∀ (u v : List ℕ), sListSumNat (polyMulNat u v) = sListSumNat u * sListSumNat v
  | [], _ => by simp [polyMulNat, sListSumNat]
  | x :: xs, v => by
      simp only [polyMulNat, sListSumNat_vecAddNat, sListSumNat_map_mul, sListSumNat, zero_add,
        sListSumNat_polyMulNat xs v]
      ring

lemma le_sListSumNat_of_mem :
    ∀ {c : ℕ} {zs : List ℕ}, c ∈ zs → c ≤ sListSumNat zs
  | _, [], h => nomatch h
  | c, z :: zs, h => by
      simp only [sListSumNat]
      rcases List.mem_cons.mp h with rfl | hmem
      · omega
      · have := le_sListSumNat_of_mem hmem; omega

lemma length_vecAddNat :
    ∀ (u v : List ℕ), (vecAddNat u v).length = max u.length v.length
  | [], v => by simp [vecAddNat]
  | x :: xs, [] => by simp [vecAddNat]
  | x :: xs, y :: ys => by
      simp only [vecAddNat, List.length_cons, length_vecAddNat xs ys]
      omega

lemma length_polyMulNat_ne_nil :
    ∀ {u v : List ℕ}, u ≠ [] → v ≠ [] → (polyMulNat u v).length = u.length + v.length - 1
  | [], _, hu, _ => absurd rfl hu
  | [x], v, _, hv => by
      have hv_pos : 1 ≤ v.length := List.length_pos_iff_ne_nil.mpr hv
      simp only [polyMulNat, length_vecAddNat, List.length_map, List.length_cons, List.length_nil]
      omega
  | x1 :: x2 :: xs, v, _, hv => by
      have hv_pos : 1 ≤ v.length := List.length_pos_iff_ne_nil.mpr hv
      have ih := length_polyMulNat_ne_nil (List.cons_ne_nil x2 xs) hv
      simp only [polyMulNat, length_vecAddNat, List.length_map, List.length_cons] at ih ⊢
      omega

def polyMulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => chebAddZ (chebScaleZ a bs) (0 :: polyMulZ as bs)

private lemma chebAddZ_nil_right : ∀ (u : List ℤ), chebAddZ u [] = u
  | [] => rfl
  | _ :: _ => rfl

private lemma chebAddZ_comm : ∀ (u v : List ℤ), chebAddZ u v = chebAddZ v u
  | [], v => by rw [chebAddZ_nil_right]; rfl
  | u, [] => by rw [chebAddZ_nil_right]; rfl
  | a :: u, b :: v => by simp [chebAddZ, add_comm, chebAddZ_comm u v]

private lemma chebAddZ_assoc :
    ∀ (u v w : List ℤ), chebAddZ (chebAddZ u v) w = chebAddZ u (chebAddZ v w)
  | [], v, w => rfl
  | a :: u, [], w => rfl
  | a :: u, b :: v, [] => by simp [chebAddZ_nil_right]
  | a :: u, b :: v, c :: w => by simp [chebAddZ, add_assoc, chebAddZ_assoc u v w]

private lemma chebScaleZ_chebAddZ (c : ℤ) :
    ∀ (u v : List ℤ), chebScaleZ c (chebAddZ u v) = chebAddZ (chebScaleZ c u) (chebScaleZ c v)
  | [], v => rfl
  | a :: u, [] => by simp [chebScaleZ, chebAddZ_nil_right]
  | a :: u, b :: v => by simp [chebAddZ, chebScaleZ, mul_add, chebScaleZ_chebAddZ c u v]

private lemma chebAddZ_chebScaleZ (a b : ℤ) :
    ∀ (v : List ℤ), chebAddZ (chebScaleZ a v) (chebScaleZ b v) = chebScaleZ (a + b) v
  | [] => rfl
  | x :: v => by simp [chebScaleZ, chebAddZ, add_mul, chebAddZ_chebScaleZ a b v]

private lemma polyMulZ_add_left :
    ∀ (u1 u2 : List ℤ), u1.length = u2.length →
      ∀ (v : List ℤ), polyMulZ (chebAddZ u1 u2) v = chebAddZ (polyMulZ u1 v) (polyMulZ u2 v)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a1 :: u1, a2 :: u2, hlen, v => by
      have ih := polyMulZ_add_left u1 u2 (Nat.succ.inj hlen) v
      simp only [chebAddZ, polyMulZ, ← chebAddZ_chebScaleZ a1 a2 v, ih]
      have h0 : (0 :: chebAddZ (polyMulZ u1 v) (polyMulZ u2 v) : List ℤ) =
          chebAddZ (0 :: polyMulZ u1 v) (0 :: polyMulZ u2 v) := by simp [chebAddZ]
      rw [h0, chebAddZ_assoc, ← chebAddZ_assoc (chebScaleZ a2 v),
        chebAddZ_comm (chebScaleZ a2 v), chebAddZ_assoc, ← chebAddZ_assoc]

private lemma polyMulZ_scale_left (c : ℤ) :
    ∀ (u v : List ℤ), polyMulZ (chebScaleZ c u) v = chebScaleZ c (polyMulZ u v)
  | [], _ => rfl
  | a :: u, v => by
      have hscale : chebScaleZ (c * a) v = chebScaleZ c (chebScaleZ a v) := by
        induction v with
        | nil => rfl
        | cons x xs ih => simp [chebScaleZ, mul_assoc, ih]
      have h0 : (0 :: chebScaleZ c (polyMulZ u v) : List ℤ) =
          chebScaleZ c (0 :: polyMulZ u v) := by simp [chebScaleZ]
      simp only [chebScaleZ, polyMulZ, hscale, polyMulZ_scale_left c u v]
      rw [h0, ← chebScaleZ_chebAddZ]

private lemma polyMulZ_add_right :
    ∀ (u : List ℤ) {v1 v2 : List ℤ}, v1.length = v2.length →
      polyMulZ u (chebAddZ v1 v2) = chebAddZ (polyMulZ u v1) (polyMulZ u v2)
  | [], _, _, _ => rfl
  | a :: u, v1, v2, hlen => by
      have ih := polyMulZ_add_right u hlen
      simp only [polyMulZ, chebScaleZ_chebAddZ, ih]
      have h0 : (0 :: chebAddZ (polyMulZ u v1) (polyMulZ u v2) : List ℤ) =
          chebAddZ (0 :: polyMulZ u v1) (0 :: polyMulZ u v2) := by simp [chebAddZ]
      rw [h0, chebAddZ_assoc, ← chebAddZ_assoc (chebScaleZ a v2),
        chebAddZ_comm (chebScaleZ a v2), chebAddZ_assoc, ← chebAddZ_assoc]

private lemma polyMulZ_scale_right (c : ℤ) :
    ∀ (u v : List ℤ), polyMulZ u (chebScaleZ c v) = chebScaleZ c (polyMulZ u v)
  | [], _ => rfl
  | a :: u, v => by
      have hcomm : chebScaleZ a (chebScaleZ c v) = chebScaleZ c (chebScaleZ a v) := by
        induction v with
        | nil => rfl
        | cons x xs ih => simp [chebScaleZ, ih]; ring
      have h0 : (0 :: chebScaleZ c (polyMulZ u v) : List ℤ) =
          chebScaleZ c (0 :: polyMulZ u v) := by simp [chebScaleZ]
      simp only [polyMulZ, hcomm, polyMulZ_scale_right c u v]
      rw [h0, ← chebScaleZ_chebAddZ]

private lemma map_ofNat_vecAddNat :
    ∀ (u v : List ℕ), (vecAddNat u v).map Int.ofNat = chebAddZ (u.map Int.ofNat) (v.map Int.ofNat)
  | [], v => rfl
  | _ :: _, [] => rfl
  | x :: u, y :: v => by simp [vecAddNat, chebAddZ, map_ofNat_vecAddNat u v]

private lemma map_ofNat_polyMulNat :
    ∀ (u v : List ℕ), (polyMulNat u v).map Int.ofNat = polyMulZ (u.map Int.ofNat) (v.map Int.ofNat)
  | [], _ => rfl
  | x :: u, v => by
      have hmap : (v.map (x * ·)).map Int.ofNat = chebScaleZ (Int.ofNat x) (v.map Int.ofNat) := by
        induction v with
        | nil => rfl
        | cons y ys ih => simp [chebScaleZ, ih]
      simp [polyMulNat, polyMulZ, map_ofNat_vecAddNat, hmap, map_ofNat_polyMulNat u v]

/-! ## Section 3: Guarded Balanced-Tree Kronecker 1D Signed Convolution -/

def splitPosNeg : List ℤ → List ℕ × List ℕ
  | [] => ([], [])
  | z :: zs =>
      let (ps, ns) := splitPosNeg zs
      match z with
      | .ofNat n => (n :: ps, 0 :: ns)
      | .negSucc n => (0 :: ps, (n + 1) :: ns)

private lemma splitPosNeg_spec :
    ∀ (zs : List ℤ),
      (splitPosNeg zs).1.length = zs.length ∧
      (splitPosNeg zs).2.length = zs.length ∧
      chebSubZ ((splitPosNeg zs).1.map Int.ofNat) ((splitPosNeg zs).2.map Int.ofNat) = zs
  | [] => ⟨rfl, rfl, rfl⟩
  | .ofNat n :: zs => by
      rcases splitPosNeg_spec zs with ⟨h1, h2, h3⟩
      refine ⟨by simp [splitPosNeg, h1], by simp [splitPosNeg, h2], ?_⟩
      change chebSubZ (Int.ofNat n :: (splitPosNeg zs).1.map Int.ofNat)
          (Int.ofNat 0 :: (splitPosNeg zs).2.map Int.ofNat) = Int.ofNat n :: zs
      unfold chebSubZ at h3 ⊢
      simp only [chebScaleZ, chebAddZ, h3]
      simp
  | .negSucc n :: zs => by
      rcases splitPosNeg_spec zs with ⟨h1, h2, h3⟩
      refine ⟨by simp [splitPosNeg, h1], by simp [splitPosNeg, h2], ?_⟩
      change chebSubZ (Int.ofNat 0 :: (splitPosNeg zs).1.map Int.ofNat)
          (Int.ofNat (n + 1) :: (splitPosNeg zs).2.map Int.ofNat) = Int.negSucc n :: zs
      unfold chebSubZ at h3 ⊢
      simp only [chebScaleZ, chebAddZ, h3]
      refine congrArg (· :: zs) ?_
      change (0 : ℤ) + (-1) * ((n + 1 : ℕ) : ℤ) = Int.negSucc n
      omega

def zipDiff4 : List ℕ → List ℕ → List ℕ → List ℕ → List SInt
  | a :: as, b :: bs, c :: cs, d :: ds =>
      sSub (.pos (a + b)) (.pos (c + d)) :: zipDiff4 as bs cs ds
  | _, _, _, _ => []

private lemma take_zipDiff4_append :
    ∀ (k : ℕ) (u1 u2 u3 u4 p1 p2 p3 p4 : List ℕ),
      u1.length = k → u2.length = k → u3.length = k → u4.length = k →
        (zipDiff4 (u1 ++ p1) (u2 ++ p2) (u3 ++ p3) (u4 ++ p4)).take k = zipDiff4 u1 u2 u3 u4
  | 0, [], [], [], [], _, _, _, _, _, _, _, _ => rfl
  | 0, _ :: _, _, _, _, _, _, _, _, h1, _, _, _ => by simp at h1
  | _ + 1, [], _, _, _, _, _, _, _, h1, _, _, _ => by simp at h1
  | _ + 1, _ :: _, [], _, _, _, _, _, _, _, h2, _, _ => by simp at h2
  | _ + 1, _ :: _, _ :: _, [], _, _, _, _, _, _, _, h3, _ => by simp at h3
  | _ + 1, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, h4 => by simp at h4
  | k + 1, a :: u1, b :: u2, c :: u3, d :: u4, p1, p2, p3, p4, h1, h2, h3, h4 => by
      simp only [List.cons_append, zipDiff4, List.take_succ_cons]
      rw [take_zipDiff4_append k u1 u2 u3 u4 p1 p2 p3 p4
        (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3) (Nat.succ.inj h4)]

private lemma map_toIntS_zipDiff4 :
    ∀ (k : ℕ) (u1 u2 u3 u4 : List ℕ),
      u1.length = k → u2.length = k → u3.length = k → u4.length = k →
        (zipDiff4 u1 u2 u3 u4).map toIntS =
          chebSubZ (chebAddZ (u1.map Int.ofNat) (u2.map Int.ofNat))
            (chebAddZ (u3.map Int.ofNat) (u4.map Int.ofNat))
  | 0, [], [], [], [], _, _, _, _ => rfl
  | 0, _ :: _, _, _, _, h1, _, _, _ => by simp at h1
  | _ + 1, [], _, _, _, h1, _, _, _ => by simp at h1
  | _ + 1, _ :: _, [], _, _, _, h2, _, _ => by simp at h2
  | _ + 1, _ :: _, _ :: _, [], _, _, _, h3, _ => by simp at h3
  | _ + 1, _ :: _, _ :: _, _ :: _, [], _, _, _, h4 => by simp at h4
  | k + 1, a :: u1, b :: u2, c :: u3, d :: u4, h1, h2, h3, h4 => by
      have ih := map_toIntS_zipDiff4 k u1 u2 u3 u4
        (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3) (Nat.succ.inj h4)
      unfold chebSubZ at ih ⊢
      simp only [zipDiff4, List.map_cons, toIntS_sSub, ih, chebAddZ, chebScaleZ]
      refine congrArg (· :: _) ?_
      dsimp [toIntS]
      omega

def fastPolyMulGuarded (cap B : ℕ) (pows : List ℕ) (as bs : List ℤ) : List SInt :=
  match as, bs with
  | [], _ => []
  | as, [] => (polyMulZ as []).map ofIntS
  | _, _ =>
      let outLen := as.length + bs.length - 1
      let (ap, an) := splitPosNeg as
      let (bp, bn) := splitPosNeg bs
      let bound := (sListSumNat ap + sListSumNat an) * (sListSumNat bp + sListSumNat bn)
      if Nat.ble outLen cap && Nat.ble (bound + 1) B then
        optBind (forceNatB (treePack pows ap).1) [] fun Ap =>
        optBind (forceNatB (treePack pows an).1) [] fun An =>
        optBind (forceNatB (treePack pows bp).1) [] fun Bp =>
        optBind (forceNatB (treePack pows bn).1) [] fun Bn =>
        optBind (forceNatB (Ap * Bp)) [] fun pp =>
        optBind (forceNatB (An * Bn)) [] fun nn =>
        optBind (forceNatB (Ap * Bn)) [] fun pn =>
        optBind (forceNatB (An * Bp)) [] fun np =>
        let uPP := treeUnpack pows pp []
        let uNN := treeUnpack pows nn []
        let uPN := treeUnpack pows pn []
        let uNP := treeUnpack pows np []
        (zipDiff4 uPP uNN uPN uNP).take outLen
      else
        (polyMulZ as bs).map ofIntS

private lemma unpack_mul_eq {d B : ℕ} {u v : List ℕ}
    (hu_ne : u ≠ []) (hv_ne : v ≠ [])
    (hout_le : u.length + v.length - 1 ≤ 2 ^ d)
    (hprod_lt : sListSumNat u * sListSumNat v < B) :
    treeUnpack (specTreePows d B)
      ((treePack (specTreePows d B) u).1 * (treePack (specTreePows d B) v).1) [] =
      polyMulNat u v ++ List.replicate (2 ^ d - (u.length + v.length - 1)) 0 := by
  have hu_pos : 1 ≤ u.length := List.length_pos_iff_ne_nil.mpr hu_ne
  have hv_pos : 1 ≤ v.length := List.length_pos_iff_ne_nil.mpr hv_ne
  have hu_le : u.length ≤ 2 ^ d := by omega
  have hv_le : v.length ≤ 2 ^ d := by omega
  rw [treePack_spec, treePack_spec, List.take_of_length_le hu_le, List.take_of_length_le hv_le,
    ← packNat_polyMulNat]
  set w := polyMulNat u v
  set pad := List.replicate (2 ^ d - (u.length + v.length - 1)) 0
  have hw_len : w.length = u.length + v.length - 1 := length_polyMulNat_ne_nil hu_ne hv_ne
  have hB_pos : 0 < B := Nat.zero_lt_of_lt hprod_lt
  have hpad_pack : packNat B (w ++ pad) = packNat B w := by
    rw [packNat_append, packNat_replicate_zero, mul_zero, add_zero]
  have htot_len : (w ++ pad).length = 2 ^ d := by
    rw [List.length_append, hw_len, List.length_replicate]; omega
  have htot_lt : ∀ c ∈ w ++ pad, c < B := by
    intro c hc
    rcases List.mem_append.mp hc with hcw | hcp
    · have hle : c ≤ sListSumNat w := le_sListSumNat_of_mem hcw
      rw [sListSumNat_polyMulNat] at hle
      exact Nat.lt_of_le_of_lt hle hprod_lt
    · have hc0 : c = 0 := List.eq_of_mem_replicate hcp
      subst hc0; exact hB_pos
  rw [← hpad_pack, treeUnpack_spec d (w ++ pad) [] htot_len htot_lt, List.append_nil]

theorem map_toIntS_fastPolyMulGuarded (d B : ℕ) (as bs : List ℤ) :
    (fastPolyMulGuarded (fastPow2 d) B (mkTreePows d B).2 as bs).map toIntS = polyMulZ as bs := by
  rcases as with _ | ⟨a0, asTail⟩
  · rfl
  rcases bs with _ | ⟨b0, bsTail⟩
  · simp [fastPolyMulGuarded, List.map_map, Function.comp_def]
  set aList := a0 :: asTail
  set bList := b0 :: bsTail
  dsimp only [fastPolyMulGuarded]
  set outLen := aList.length + bList.length - 1
  set ap := (splitPosNeg aList).1
  set an := (splitPosNeg aList).2
  set bp := (splitPosNeg bList).1
  set bn := (splitPosNeg bList).2
  set bound := (sListSumNat ap + sListSumNat an) * (sListSumNat bp + sListSumNat bn)
  split_ifs with hcond
  · simp only [Bool.and_eq_true, Nat.ble_eq, fastPow2_eq] at hcond
    rcases hcond with ⟨hout_le, hbound_le⟩
    have hbound_lt : bound < B := Nat.lt_of_succ_le hbound_le
    rcases splitPosNeg_spec aList with ⟨hap_len, han_len, ha_sub⟩
    rcases splitPosNeg_spec bList with ⟨hbp_len, hbn_len, hb_sub⟩
    change ap.length = aList.length at hap_len
    change an.length = aList.length at han_len
    change bp.length = bList.length at hbp_len
    change bn.length = bList.length at hbn_len
    have hap_ne : ap ≠ [] := List.ne_nil_of_length_pos (by rw [hap_len]; simp [aList])
    have han_ne : an ≠ [] := List.ne_nil_of_length_pos (by rw [han_len]; simp [aList])
    have hbp_ne : bp ≠ [] := List.ne_nil_of_length_pos (by rw [hbp_len]; simp [bList])
    have hbn_ne : bn ≠ [] := List.ne_nil_of_length_pos (by rw [hbn_len]; simp [bList])
    rw [mkTreePows_eq]
    simp only [forceNatB_eq, optBind_some]
    have hpp := unpack_mul_eq (d := d) (B := B) hap_ne hbp_ne
      (by rw [hap_len, hbp_len]; exact hout_le)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hbound_lt)
    have hnn := unpack_mul_eq (d := d) (B := B) han_ne hbn_ne
      (by rw [han_len, hbn_len]; exact hout_le)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _)) hbound_lt)
    have hpn := unpack_mul_eq (d := d) (B := B) hap_ne hbn_ne
      (by rw [hap_len, hbn_len]; exact hout_le)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _)) hbound_lt)
    have hnp := unpack_mul_eq (d := d) (B := B) han_ne hbp_ne
      (by rw [han_len, hbp_len]; exact hout_le)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hbound_lt)
    rw [hpp, hnn, hpn, hnp]
    have lpp : (polyMulNat ap bp).length = outLen := by
      rw [length_polyMulNat_ne_nil hap_ne hbp_ne, hap_len, hbp_len]
    have lnn : (polyMulNat an bn).length = outLen := by
      rw [length_polyMulNat_ne_nil han_ne hbn_ne, han_len, hbn_len]
    have lpn : (polyMulNat ap bn).length = outLen := by
      rw [length_polyMulNat_ne_nil hap_ne hbn_ne, hap_len, hbn_len]
    have lnp : (polyMulNat an bp).length = outLen := by
      rw [length_polyMulNat_ne_nil han_ne hbp_ne, han_len, hbp_len]
    rw [take_zipDiff4_append outLen _ _ _ _ _ _ _ _ lpp lnn lpn lnp,
      map_toIntS_zipDiff4 outLen _ _ _ _ lpp lnn lpn lnp,
      map_ofNat_polyMulNat, map_ofNat_polyMulNat, map_ofNat_polyMulNat, map_ofNat_polyMulNat]
    set apZ := ap.map Int.ofNat
    set anZ := an.map Int.ofNat
    set bpZ := bp.map Int.ofNat
    set bnZ := bn.map Int.ofNat
    have hsc : ∀ (c : ℤ) (l : List ℤ), (chebScaleZ c l).length = l.length := by
      intro c l; induction l with | nil => rfl | cons _ _ ih => simp [chebScaleZ, ih]
    have hla : apZ.length = (chebScaleZ (-1) anZ).length := by
      dsimp [apZ, anZ]; rw [hsc, List.length_map, List.length_map, hap_len, han_len]
    have hlb : bpZ.length = (chebScaleZ (-1) bnZ).length := by
      dsimp [bpZ, bnZ]; rw [hsc, List.length_map, List.length_map, hbp_len, hbn_len]
    calc chebSubZ (chebAddZ (polyMulZ apZ bpZ) (polyMulZ anZ bnZ))
            (chebAddZ (polyMulZ apZ bnZ) (polyMulZ anZ bpZ))
        = chebAddZ (chebAddZ (polyMulZ apZ bpZ) (polyMulZ apZ (chebScaleZ (-1) bnZ)))
            (chebAddZ (polyMulZ (chebScaleZ (-1) anZ) bpZ)
              (polyMulZ (chebScaleZ (-1) anZ) (chebScaleZ (-1) bnZ))) := by
            unfold chebSubZ
            rw [polyMulZ_scale_right, polyMulZ_scale_left, polyMulZ_scale_left, polyMulZ_scale_right]
            have hneg_neg : ∀ (u : List ℤ), chebScaleZ (-1) (chebScaleZ (-1) u) = u := by
              intro u; induction u with | nil => rfl | cons x xs ih => simp [chebScaleZ, ih]
            rw [hneg_neg, chebScaleZ_chebAddZ, chebAddZ_assoc,
              ← chebAddZ_assoc (polyMulZ anZ bnZ),
              chebAddZ_comm (polyMulZ anZ bnZ) (chebScaleZ (-1) (polyMulZ apZ bnZ)),
              chebAddZ_assoc, ← chebAddZ_assoc]
            rw [chebAddZ_comm (polyMulZ anZ bnZ)]
      _ = polyMulZ (chebSubZ apZ anZ) (chebSubZ bpZ bnZ) := by
            unfold chebSubZ
            rw [polyMulZ_add_left _ _ hla, polyMulZ_add_right _ hlb, polyMulZ_add_right _ hlb]
      _ = polyMulZ aList bList := by rw [ha_sub, hb_sub]
  · simp [List.map_map, Function.comp_def]


/-! ## Section 4: Kronecker Chebyshev Multiplication and `S = 88` Tube Product -/

def corrZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs =>
      chebAddZ (chebScaleZ a (b :: bs))
        (chebAddZ (0 :: chebScaleZ b as) (corrZ as bs))

private lemma evalChebAux_addZ :
    ∀ (u v : List ℤ) (k : ℕ) (z : ℝ),
      evalChebAux k (chebAddZ u v) z = evalChebAux k u z + evalChebAux k v z
  | [], v, k, z => by simp [chebAddZ]
  | a :: u, [], k, z => by simp [chebAddZ]
  | a :: u, b :: v, k, z => by
      simp only [chebAddZ, evalChebAux_cons, Int.cast_add, evalChebAux_addZ u v (k + 1) z]
      ring

private lemma evalChebAux_scaleZ (c : ℤ) :
    ∀ (u : List ℤ) (k : ℕ) (z : ℝ),
      evalChebAux k (chebScaleZ c u) z = (c : ℝ) * evalChebAux k u z
  | [], _, _ => by simp [chebScaleZ]
  | a :: u, k, z => by
      simp only [chebScaleZ, evalChebAux_cons, Int.cast_mul, evalChebAux_scaleZ c u (k + 1) z]
      ring

private lemma evalChebAux_polyMulZ_nil_right :
    ∀ (as : List ℤ) (k : ℕ) (z : ℝ), evalChebAux k (polyMulZ as []) z = 0
  | [], _, _ => rfl
  | a :: as, k, z => by
      simp [polyMulZ, chebScaleZ, chebAddZ, evalChebAux_polyMulZ_nil_right as (k + 1) z]

private lemma evalChebAux_polyMulZ_cons_right (b : ℤ) (bs : List ℤ) :
    ∀ (as : List ℤ) (k : ℕ) (z : ℝ),
      evalChebAux k (polyMulZ as (b :: bs)) z =
        (b : ℝ) * evalChebAux k as z + evalChebAux (k + 1) (polyMulZ as bs) z
  | [], _, _ => by simp [polyMulZ]
  | a :: as, k, z => by
      simp only [polyMulZ, chebScaleZ, chebAddZ, evalChebAux_cons, evalChebAux_addZ,
        evalChebAux_scaleZ, Int.cast_mul, add_zero,
        evalChebAux_polyMulZ_cons_right b bs as (k + 1) z]
      ring

private lemma two_mul_chebT_mul_evalChebAux (d : ℕ) (z : ℝ) :
    ∀ (cs : List ℤ) (j : ℕ),
      2 * (chebT d z * evalChebAux (d + 1 + j) cs z) =
        evalChebAux (2 * d + 1 + j) cs z + evalChebAux (1 + j) cs z
  | [], _ => by simp
  | c :: cs, j => by
      have ih := two_mul_chebT_mul_evalChebAux d z cs (j + 1)
      have h1 : d + 1 + (j + 1) = d + 1 + j + 1 := by omega
      have h2 : 2 * d + 1 + (j + 1) = 2 * d + 1 + j + 1 := by omega
      have h3 : 1 + (j + 1) = 1 + j + 1 := by omega
      rw [h1, h2, h3] at ih
      simp only [evalChebAux_cons]
      have hmul : 2 * (chebT d z * ((c : ℝ) * chebT (d + 1 + j) z + evalChebAux (d + 1 + j + 1) cs z)) =
          (c : ℝ) * (2 * (chebT d z * chebT (d + 1 + j) z)) +
            2 * (chebT d z * evalChebAux (d + 1 + j + 1) cs z) := by ring
      rw [hmul, two_mul_chebT_mul d (d + 1 + j) z, ih]
      have hsum_idx : d + (d + 1 + j) = 2 * d + 1 + j := by omega
      have hdist_idx : natDist d (d + 1 + j) = 1 + j := by unfold natDist; omega
      rw [hsum_idx, hdist_idx]
      ring

private lemma two_mul_evalChebAux_mul :
    ∀ (as bs : List ℤ) (d : ℕ) (z : ℝ),
      2 * (evalChebAux d as z * evalChebAux d bs z) =
        evalChebAux (2 * d) (polyMulZ as bs) z + evalChebZ (corrZ as bs) z
  | [], bs, d, z => by simp [polyMulZ, corrZ, evalChebZ]
  | a :: as, [], d, z => by simp [corrZ, evalChebZ, evalChebAux_polyMulZ_nil_right]
  | a :: as, b :: bs, d, z => by
      have ih := two_mul_evalChebAux_mul as bs (d + 1) z
      have hd2 : 2 * (d + 1) = 2 * d + 2 := by omega
      rw [hd2] at ih
      have hTd : 2 * (chebT d z * chebT d z) = chebT (2 * d) z + chebT 0 z := by
        have h := two_mul_chebT_mul d d z
        have hs : d + d = 2 * d := by omega
        have hdist : natDist d d = 0 := by unfold natDist; omega
        rwa [hs, hdist] at h
      have hB := two_mul_chebT_mul_evalChebAux d z bs 0
      have hA := two_mul_chebT_mul_evalChebAux d z as 0
      simp only [Nat.add_zero] at hB hA
      have hrhs1 : evalChebAux (2 * d) (polyMulZ (a :: as) (b :: bs)) z =
          (a : ℝ) * (b : ℝ) * chebT (2 * d) z + (a : ℝ) * evalChebAux (2 * d + 1) bs z +
            (b : ℝ) * evalChebAux (2 * d + 1) as z +
            evalChebAux (2 * d + 2) (polyMulZ as bs) z := by
        simp only [polyMulZ, evalChebAux_addZ, evalChebAux_scaleZ, evalChebAux_cons,
          Int.cast_zero, zero_mul, zero_add, evalChebAux_polyMulZ_cons_right]
        have hk : 2 * d + 1 + 1 = 2 * d + 2 := by omega
        rw [hk]; ring
      have hrhs2 : evalChebZ (corrZ (a :: as) (b :: bs)) z =
          (a : ℝ) * (b : ℝ) * chebT 0 z + (a : ℝ) * evalChebAux 1 bs z +
            (b : ℝ) * evalChebAux 1 as z + evalChebZ (corrZ as bs) z := by
        dsimp only [corrZ, evalChebZ]
        simp only [evalChebAux_addZ, evalChebAux_scaleZ, evalChebAux_cons,
          Int.cast_zero, zero_mul, zero_add]
        ring
      rw [hrhs1, hrhs2]
      simp only [evalChebAux_cons]
      have hexp : 2 * (((a : ℝ) * chebT d z + evalChebAux (d + 1) as z) *
          ((b : ℝ) * chebT d z + evalChebAux (d + 1) bs z)) =
          (a : ℝ) * (b : ℝ) * (2 * (chebT d z * chebT d z)) +
          (a : ℝ) * (2 * (chebT d z * evalChebAux (d + 1) bs z)) +
          (b : ℝ) * (2 * (chebT d z * evalChebAux (d + 1) as z)) +
          2 * (evalChebAux (d + 1) as z * evalChebAux (d + 1) bs z) := by ring
      rw [hexp, hTd, hB, hA, ih]
      ring

private lemma getD_nil_zero (i : ℕ) : ([] : List ℤ).getD i 0 = 0 := by
  cases i <;> rfl

private lemma getD_cons_zero (x : ℤ) (xs : List ℤ) : (x :: xs).getD 0 0 = x := rfl

private lemma getD_cons_succ (x : ℤ) (xs : List ℤ) (i : ℕ) :
    (x :: xs).getD (i + 1) 0 = xs.getD i 0 := rfl

private lemma evalChebAux_eq_of_getD_eq :
    ∀ (u v : List ℤ) (k : ℕ) (z : ℝ),
      (∀ i : ℕ, u.getD i 0 = v.getD i 0) → evalChebAux k u z = evalChebAux k v z
  | [], [], _, _, _ => rfl
  | a :: u, [], k, z, h => by
      have ha : a = 0 := h 0
      have htail : ∀ i, u.getD i 0 = ([] : List ℤ).getD i 0 := fun i => h (i + 1)
      simp [ha, evalChebAux_eq_of_getD_eq u [] (k + 1) z htail]
  | [], b :: v, k, z, h => by
      have hb : 0 = b := h 0
      have htail : ∀ i, ([] : List ℤ).getD i 0 = v.getD i 0 := fun i => h (i + 1)
      simp [← hb, ← evalChebAux_eq_of_getD_eq [] v (k + 1) z htail]
  | a :: u, b :: v, k, z, h => by
      have hab : a = b := h 0
      have htail : ∀ i, u.getD i 0 = v.getD i 0 := fun i => h (i + 1)
      simp [hab, evalChebAux_eq_of_getD_eq u v (k + 1) z htail]

private lemma getD_chebAddZ :
    ∀ (u v : List ℤ) (i : ℕ), (chebAddZ u v).getD i 0 = u.getD i 0 + v.getD i 0
  | [], v, i => by dsimp only [chebAddZ]; rw [getD_nil_zero, zero_add]
  | a :: u, [], 0 => by dsimp only [chebAddZ]; rw [getD_cons_zero, getD_nil_zero, add_zero]
  | a :: u, [], i + 1 => by dsimp only [chebAddZ]; rw [getD_cons_succ, getD_nil_zero, add_zero]
  | a :: u, b :: v, 0 => rfl
  | a :: u, b :: v, i + 1 => by
      change (chebAddZ u v).getD i 0 = u.getD i 0 + v.getD i 0
      exact getD_chebAddZ u v i

private lemma getD_chebScaleZ (c : ℤ) :
    ∀ (u : List ℤ) (i : ℕ), (chebScaleZ c u).getD i 0 = c * u.getD i 0
  | [], i => by dsimp only [chebScaleZ]; rw [getD_nil_zero, mul_zero]
  | a :: u, 0 => rfl
  | a :: u, i + 1 => getD_chebScaleZ c u i

private lemma getD_polyMulZ :
    ∀ (as bs : List ℤ) (k : ℕ),
      (polyMulZ as bs).getD k 0 =
        ∑ m ∈ Finset.range as.length, if m ≤ k then as.getD m 0 * bs.getD (k - m) 0 else 0
  | [], bs, k => by dsimp only [polyMulZ]; rw [getD_nil_zero]; simp
  | a :: as, bs, 0 => by
      dsimp only [polyMulZ]
      rw [getD_chebAddZ, getD_chebScaleZ, getD_cons_zero, add_zero,
        List.length_cons, Finset.sum_range_succ']
      have hsum0 : (∑ x ∈ Finset.range as.length,
          if x + 1 ≤ 0 then (a :: as).getD (x + 1) 0 * bs.getD (0 - (x + 1)) 0 else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by split_ifs with h <;> omega
      rw [hsum0, zero_add]; rfl
  | a :: as, bs, k + 1 => by
      dsimp only [polyMulZ]
      rw [getD_chebAddZ, getD_chebScaleZ, getD_cons_succ,
        List.length_cons, Finset.sum_range_succ', getD_polyMulZ as bs k]
      have h0 : (if (0 : ℕ) ≤ k + 1 then (a :: as).getD 0 0 * bs.getD (k + 1 - 0) 0 else 0) =
          a * bs.getD (k + 1) 0 := by
        split_ifs with h
        · rfl
        · omega
      rw [h0, add_comm]
      refine congrArg (· + a * bs.getD (k + 1) 0) (Finset.sum_congr rfl fun m _ => ?_)
      split_ifs with hm hmk hmk
      · have hsub : k + 1 - (m + 1) = k - m := by omega
        rw [hsub]; rfl
      · omega
      · omega
      · rfl

private lemma getD_corrZ_zero :
    ∀ (as bs : List ℤ),
      (corrZ as bs).getD 0 0 = ∑ m ∈ Finset.range as.length, as.getD m 0 * bs.getD m 0
  | [], _ => by dsimp only [corrZ]; rw [getD_nil_zero]; simp
  | a :: as, [] => by
      dsimp only [corrZ]; rw [getD_nil_zero]
      symm
      exact Finset.sum_eq_zero fun m _ => by rw [getD_nil_zero, mul_zero]
  | a :: as, b :: bs => by
      dsimp only [corrZ]
      rw [getD_chebAddZ, getD_chebScaleZ, getD_chebAddZ, getD_cons_zero, getD_cons_zero,
        zero_add, List.length_cons, Finset.sum_range_succ', getD_corrZ_zero as bs, add_comm]
      rfl

private lemma getD_corrZ_succ :
    ∀ (as bs : List ℤ) (k : ℕ),
      (corrZ as bs).getD (k + 1) 0 =
        ∑ m ∈ Finset.range as.length,
          ((if k + 1 ≤ m then as.getD m 0 * bs.getD (m - (k + 1)) 0 else 0) +
            as.getD m 0 * bs.getD (m + k + 1) 0)
  | [], _, _ => by dsimp only [corrZ]; rw [getD_nil_zero]; simp
  | a :: as, [], k => by
      dsimp only [corrZ]; rw [getD_nil_zero]
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [getD_nil_zero, getD_nil_zero, mul_zero, add_zero]
      split_ifs <;> rfl
  | a :: as, b :: bs, k => by
      dsimp only [corrZ]
      rw [getD_chebAddZ, getD_chebScaleZ, getD_chebAddZ, getD_cons_succ, getD_cons_succ,
        getD_chebScaleZ, List.length_cons, Finset.sum_range_succ', getD_corrZ_succ as bs k]
      have hm0 : ((if k + 1 ≤ 0 then (a :: as).getD 0 0 * (b :: bs).getD (0 - (k + 1)) 0 else 0) +
          (a :: as).getD 0 0 * (b :: bs).getD (0 + k + 1) 0) = a * bs.getD k 0 := by
        split_ifs with h
        · omega
        · rw [zero_add, zero_add]; rfl
      rw [hm0]
      have hsplit : (∑ x ∈ Finset.range as.length,
          ((if k + 1 ≤ x + 1 then (a :: as).getD (x + 1) 0 * (b :: bs).getD (x + 1 - (k + 1)) 0 else 0) +
            (a :: as).getD (x + 1) 0 * (b :: bs).getD (x + 1 + k + 1) 0)) =
          (∑ x ∈ Finset.range as.length, if x = k then as.getD x 0 * b else 0) +
          (∑ x ∈ Finset.range as.length,
            ((if k + 1 ≤ x then as.getD x 0 * bs.getD (x - (k + 1)) 0 else 0) +
              as.getD x 0 * bs.getD (x + k + 1) 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hright : (a :: as).getD (x + 1) 0 * (b :: bs).getD (x + 1 + k + 1) 0 =
            as.getD x 0 * bs.getD (x + k + 1) 0 := by
          have hx : x + 1 + k + 1 = (x + k + 1) + 1 := by omega
          rw [hx]; rfl
        rw [hright]
        split_ifs with h1 h2 h3 h3 h2 h3 h3
        · omega
        · subst h2; rw [Nat.sub_self, getD_cons_succ, getD_cons_zero]; ring
        · have hsub : x + 1 - (k + 1) = (x - (k + 1)) + 1 := by omega
          rw [hsub, getD_cons_succ, getD_cons_succ]; ring
        · omega
        · omega
        · omega
        · omega
        · ring
      rw [hsplit]
      have hpoint : (∑ x ∈ Finset.range as.length, if x = k then as.getD x 0 * b else 0) =
          b * as.getD k 0 := by
        by_cases hk : k < as.length
        · have hother : ∀ x ∈ Finset.range as.length, x ≠ k →
              (if x = k then as.getD x 0 * b else 0) = 0 := by
            intro x _ hxk
            split_ifs with h
            · exact absurd h hxk
            · rfl
          rw [Finset.sum_eq_single k hother (fun hnot => absurd (Finset.mem_range.mpr hk) hnot)]
          split_ifs with h
          · exact mul_comm _ _
          · exact absurd rfl h
        · have hzero : as.getD k 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          rw [hzero, mul_zero]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hne : x ≠ k := by have := Finset.mem_range.mp hx; omega
          split_ifs with h
          · exact absurd h hne
          · rfl
      rw [hpoint]; ring

private lemma getD_of_ge_len : ∀ (xs : List ℤ) (i : ℕ), xs.length ≤ i → xs.getD i 0 = 0
  | [], i, _ => getD_nil_zero i
  | _ :: _, 0, h => by simp at h
  | _ :: xs, i + 1, h => getD_of_ge_len xs i (by simp at h; omega)

private lemma getD_drop_zero : ∀ (n : ℕ) (xs : List ℤ) (i : ℕ),
    (xs.drop n).getD i 0 = xs.getD (n + i) 0
  | 0, xs, i => by simp
  | n + 1, [], i => by rw [List.drop_nil, getD_nil_zero, getD_nil_zero]
  | n + 1, _ :: xs, i => by
      rw [List.drop_succ_cons, getD_drop_zero n xs i]
      have h : n + 1 + i = (n + i) + 1 := by omega
      rw [h]; rfl

private lemma getD_take_zero : ∀ (n : ℕ) (xs : List ℤ) (i : ℕ),
    (xs.take n).getD i 0 = if i < n then xs.getD i 0 else 0
  | 0, _, i => by
      rw [List.take_zero, getD_nil_zero]
      split_ifs with h
      · omega
      · rfl
  | _ + 1, [], i => by
      rw [List.take_nil, getD_nil_zero]
      split_ifs <;> rfl
  | _ + 1, x :: _, 0 => by
      split_ifs with h
      · rfl
      · omega
  | n + 1, _ :: xs, i + 1 => by
      rw [List.take_succ_cons, getD_cons_succ, getD_cons_succ, getD_take_zero n xs i]
      split_ifs <;> omega

private lemma getD_reverse_zero :
    ∀ (xs : List ℤ) (j : ℕ),
      xs.reverse.getD j 0 = if j < xs.length then xs.getD (xs.length - 1 - j) 0 else 0
  | [], j => by
      rw [List.reverse_nil, getD_nil_zero]
      split_ifs with h
      · simp at h
      · rfl
  | x :: xs, j => by
      rw [List.reverse_cons, List.length_cons]
      by_cases hj : j < xs.length
      · have hjr : j < xs.reverse.length := by simpa using hj
        rw [getD_append_left5 hjr, getD_reverse_zero xs j]
        have hj1 : j < xs.length + 1 := Nat.lt_succ_of_lt hj
        split_ifs
        have hidx : xs.length + 1 - 1 - j = (xs.length - 1 - j) + 1 := by omega
        rw [hidx]; rfl
      · have hjr : xs.reverse.length ≤ j := by simp; omega
        rw [getD_append_right5 hjr]
        by_cases hjeq : j = xs.length
        · subst hjeq
          have h0 : xs.length - xs.reverse.length = 0 := by simp
          have hlt : xs.length < xs.length + 1 := Nat.lt_succ_self _
          rw [h0, getD_cons_zero]
          split_ifs
          rw [Nat.add_sub_cancel, Nat.sub_self, getD_cons_zero]
        · have hsub : ([x] : List ℤ).length ≤ j - xs.reverse.length := by simp; omega
          rw [getD_of_ge_len [x] (j - xs.reverse.length) hsub]
          split_ifs with h
          · omega
          · rfl

private lemma length_chebScaleZ (c : ℤ) : ∀ (l : List ℤ), (chebScaleZ c l).length = l.length
  | [] => rfl
  | _ :: xs => by simp [chebScaleZ, length_chebScaleZ c xs]

private lemma length_chebAddZ :
    ∀ (u v : List ℤ), (chebAddZ u v).length = max u.length v.length
  | [], v => by simp [chebAddZ]
  | a :: u, [] => by simp [chebAddZ]
  | a :: u, b :: v => by simp [chebAddZ, length_chebAddZ u v]

private lemma length_polyMulZ_ne_nil :
    ∀ {u v : List ℤ}, u ≠ [] → v ≠ [] → (polyMulZ u v).length = u.length + v.length - 1
  | [], _, hu, _ => absurd rfl hu
  | [a], v, _, hv => by
      have hv_pos : 1 ≤ v.length := List.length_pos_iff_ne_nil.mpr hv
      simp only [polyMulZ, length_chebAddZ, length_chebScaleZ, List.length_cons, List.length_nil]
      omega
  | a1 :: a2 :: u, v, _, hv => by
      have hv_pos : 1 ≤ v.length := List.length_pos_iff_ne_nil.mpr hv
      have ih := length_polyMulZ_ne_nil (List.cons_ne_nil a2 u) hv
      simp only [polyMulZ, length_chebAddZ, length_chebScaleZ, List.length_cons] at ih ⊢
      omega

def fastChebMulK (cap B : ℕ) (pows : List ℕ) (as bs : List ℤ) : List SInt :=
  match as, bs with
  | [], _ => []
  | _, [] => []
  | _, _ =>
      optBind (forceSList (fastPolyMulGuarded cap B pows as bs)) [] fun c1 =>
      optBind (forceSList (fastPolyMulGuarded cap B pows as bs.reverse)) [] fun r =>
      let m1 := bs.length - 1
      let c2 := r.drop m1
      let c3 := .pos 0 :: (r.take m1).reverse
      optBind (forceSList (sVecAdd c1 (sVecAdd c2 c3))) [] fun res =>
      res

lemma evalChebZ_fastChebMulK (d B : ℕ) (as bs : List ℤ) (z : ℝ) :
    evalChebZ ((fastChebMulK (fastPow2 d) B (mkTreePows d B).2 as bs).map toIntS) z =
      2 * (evalChebZ as z * evalChebZ bs z) := by
  rcases as with _ | ⟨a0, asTail⟩
  · simp [fastChebMulK, evalChebZ]
  rcases bs with _ | ⟨b0, bsTail⟩
  · simp [fastChebMulK, evalChebZ]
  dsimp only [fastChebMulK]
  simp only [forceSList_eq, optBind_some, map_toIntS_normS, map_toIntS_sVecAdd]
  set aList := a0 :: asTail
  set bList := b0 :: bsTail
  have hc1 : (fastPolyMulGuarded (fastPow2 d) B (mkTreePows d B).2 aList bList).map toIntS =
      polyMulZ aList bList := map_toIntS_fastPolyMulGuarded d B aList bList
  set rS := (fastPolyMulGuarded (fastPow2 d) B (mkTreePows d B).2 aList bList.reverse).map normS
  have hr : rS.map toIntS = polyMulZ aList bList.reverse := by
    dsimp [rS]; rw [map_toIntS_normS, map_toIntS_fastPolyMulGuarded]
  set m1 := bList.length - 1
  have hm1_def : m1 = bList.length - 1 := rfl
  set r := polyMulZ aList bList.reverse
  have hc2 : (rS.drop m1).map toIntS = r.drop m1 := by rw [List.map_drop, hr]
  have hc3 : (SInt.pos 0 :: (rS.take m1).reverse).map toIntS = 0 :: (r.take m1).reverse := by
    simp [toIntS, List.map_reverse, List.map_take, hr]
  rw [hc1, hc2, hc3, evalChebZ_chebAddZ]
  have htwo := two_mul_evalChebAux_mul aList bList 0 z
  simp only [Nat.mul_zero] at htwo
  change _ = 2 * (evalChebAux 0 aList z * evalChebAux 0 bList z)
  rw [htwo, ← evalChebZ_chebAddZ, evalChebZ_chebAddZ]
  refine congrArg (evalChebZ (polyMulZ aList bList) z + ·) ?_
  apply evalChebAux_eq_of_getD_eq
  intro idx
  have ha_ne : aList ≠ [] := List.cons_ne_nil _ _
  have hbr_ne : bList.reverse ≠ [] := by simp [bList]
  have hr_len : r.length = aList.length + bList.length - 1 := by
    dsimp [r]; rw [length_polyMulZ_ne_nil ha_ne hbr_ne, List.length_reverse]
  have ha1 : 1 ≤ aList.length := by simp [aList]
  have hb1 : 1 ≤ bList.length := by simp [bList]
  have htake_len : (r.take m1).length = m1 := by
    rw [List.length_take]; omega
  rw [getD_chebAddZ, getD_drop_zero]
  cases idx with
  | zero =>
      rw [getD_cons_zero, add_zero, Nat.add_zero, getD_corrZ_zero, getD_polyMulZ]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [getD_reverse_zero]
      split_ifs with h1 h2
      · have hsub : bList.length - 1 - (m1 - m) = m := by omega
        rw [hsub]
      · omega
      · rw [getD_of_ge_len bList m (by omega), mul_zero]
  | succ k =>
      rw [getD_cons_succ, getD_corrZ_succ]
      have hterm1 : r.getD (m1 + (k + 1)) 0 =
          ∑ m ∈ Finset.range aList.length,
            if k + 1 ≤ m then aList.getD m 0 * bList.getD (m - (k + 1)) 0 else 0 := by
        rw [getD_polyMulZ]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [getD_reverse_zero]
        split_ifs with h1 h2 h3 h3
        · have hsub : bList.length - 1 - (m1 + (k + 1) - m) = m - (k + 1) := by omega
          rw [hsub]
        · omega
        · omega
        · rw [mul_zero]
        · rw [getD_of_ge_len bList (m - (k + 1)) (by omega), mul_zero]
        · rfl
      have hterm2 : ((r.take m1).reverse).getD k 0 =
          ∑ m ∈ Finset.range aList.length, aList.getD m 0 * bList.getD (m + k + 1) 0 := by
        rw [getD_reverse_zero, htake_len]
        split_ifs with hkm1
        · rw [getD_take_zero]
          have hlt_m1 : m1 - 1 - k < m1 := by omega
          split_ifs
          rw [getD_polyMulZ]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [getD_reverse_zero]
          split_ifs with h3 h4
          · have hsub : bList.length - 1 - (m1 - 1 - k - m) = m + k + 1 := by omega
            rw [hsub]
          · omega
          · rw [getD_of_ge_len bList (m + k + 1) (by omega), mul_zero]
        · symm
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [getD_of_ge_len bList (m + k + 1) (by omega), mul_zero]
      rw [hterm1, hterm2, ← Finset.sum_add_distrib]

lemma evalChebScaled_fastChebMulK (S₁ S₂ : ℕ) (γ : ℝ) (d B : ℕ) (as bs : List ℤ) (x : ℝ) :
    evalChebScaled (S₁ + S₂ + 1) γ
      ((fastChebMulK (fastPow2 d) B (mkTreePows d B).2 as bs).map toIntS) x =
      evalChebScaled S₁ γ as x * evalChebScaled S₂ γ bs x := by
  unfold evalChebScaled
  rw [evalChebZ_fastChebMulK, pow_add, pow_add, pow_one]
  ring

def sTubeMul88K (cap B : ℕ) (pows : List ℕ) (sh89 nKeep : ℕ) (t1 t2 : List ℤ × ℕ) :
    List ℤ × ℕ :=
  optBind (forceSList (t1.1.map ofIntS)) ([], 0) fun s1 =>
  optBind (forceSList (t2.1.map ofIntS)) ([], 0) fun s2 =>
  optBind (forceSList (fastChebMulK cap B pows t1.1 t2.1)) ([], 0) fun c12S =>
  optBind (forceNatB (2 * (t1.2 * (sL1Nat s2 + t2.2) + sL1Nat s1 * t2.2))) ([], 0) fun e177 =>
  optBind (forceSList ((c12S.take nKeep).map (fun x => sEdivNat x sh89))) ([], 0) fun cLoS =>
  optBind (forceIntBList (cLoS.map toIntS)) ([], 0) fun cLoZ =>
  optBind (forceNatB (sShiftDownErr e177 89 c12S cLoS)) ([], 0) fun eLo =>
  (cLoZ, eLo)

theorem inChebTube_sTubeMul88K {γ : ℝ} (hγ : 0 < γ) (d B nKeep : ℕ)
    {t1 t2 : List ℤ × ℕ} {f1 f2 : ℝ → ℝ}
    (h1 : InChebTube 88 γ t1.1 t1.2 f1) (h2 : InChebTube 88 γ t2.1 t2.2 f2) :
    let out := sTubeMul88K (fastPow2 d) B (mkTreePows d B).2 (fastPow2 89) nKeep t1 t2
    InChebTube 88 γ out.1 out.2 (fun x => f1 x * f2 x) := by
  dsimp only [sTubeMul88K]
  rw [forceSList_eq, optBind_some, forceSList_eq, optBind_some, forceSList_eq, optBind_some,
    forceNatB_eq, optBind_some, forceSList_eq, optBind_some, forceIntBList_eq, optBind_some,
    forceNatB_eq, optBind_some]
  set s1 := (t1.1.map ofIntS).map normS
  set s2 := (t2.1.map ofIntS).map normS
  set c12S := (fastChebMulK (fastPow2 d) B (mkTreePows d B).2 t1.1 t2.1).map normS
  set e177 := 2 * (t1.2 * (sL1Nat s2 + t2.2) + sL1Nat s1 * t2.2)
  set cLoS := ((c12S.take nKeep).map (fun x => sEdivNat x (fastPow2 89))).map normS
  have hs1 : sL1Nat s1 = chebL1Nat t1.1 := by
    dsimp [s1]; rw [sL1Nat_eq, map_toIntS_normS]; simp [List.map_map, Function.comp_def]
  have hs2 : sL1Nat s2 = chebL1Nat t2.1 := by
    dsimp [s2]; rw [sL1Nat_eq, map_toIntS_normS]; simp [List.map_map, Function.comp_def]
  have he177 : e177 = 2 * (t1.2 * (chebL1Nat t2.1 + t2.2) + chebL1Nat t1.1 * t2.2) := by
    dsimp [e177]; rw [hs1, hs2]
  have h177 : InChebTube (88 + 89) γ (c12S.map toIntS) e177 (fun x => f1 x * f2 x) := by
    refine ⟨h1.1.mul h2.1, fun x hx => ?_⟩
    have hmul_eq : evalChebScaled (88 + 89) γ (c12S.map toIntS) x =
        evalChebScaled 88 γ t1.1 x * evalChebScaled 88 γ t2.1 x := by
      dsimp [c12S]
      rw [map_toIntS_normS]
      exact evalChebScaled_fastChebMulK 88 88 γ d B t1.1 t2.1 x
    rw [hmul_eq]
    have hsplit : f1 x * f2 x - evalChebScaled 88 γ t1.1 x * evalChebScaled 88 γ t2.1 x =
        (f1 x - evalChebScaled 88 γ t1.1 x) * f2 x +
          evalChebScaled 88 γ t1.1 x * (f2 x - evalChebScaled 88 γ t2.1 x) := by ring
    rw [hsplit]
    have hf2_sup : |f2 x| ≤ ((chebL1Nat t2.1 + t2.2 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) :=
      h2.sup_le hγ hx
    have hP1_sup : |evalChebScaled 88 γ t1.1 x| ≤ (chebL1Nat t1.1 : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
      simpa using (InChebTube.of_poly 88 γ t1.1).sup_le hγ hx
    have hp1 : |(f1 x - evalChebScaled 88 γ t1.1 x) * f2 x| ≤
        ((t1.2 * (chebL1Nat t2.1 + t2.2) : ℕ) : ℝ) * (((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ 88)) := by
      rw [abs_mul]
      calc |f1 x - evalChebScaled 88 γ t1.1 x| * |f2 x|
          ≤ ((t1.2 : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) *
              (((chebL1Nat t2.1 + t2.2 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) :=
            mul_le_mul (h1.2 x hx) hf2_sup (abs_nonneg _) (by positivity)
        _ = _ := by push_cast; ring
    have hp2 : |evalChebScaled 88 γ t1.1 x * (f2 x - evalChebScaled 88 γ t2.1 x)| ≤
        ((chebL1Nat t1.1 * t2.2 : ℕ) : ℝ) * (((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ 88)) := by
      rw [abs_mul]
      calc |evalChebScaled 88 γ t1.1 x| * |f2 x - evalChebScaled 88 γ t2.1 x|
          ≤ ((chebL1Nat t1.1 : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) * ((t2.2 : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) :=
            mul_le_mul hP1_sup (h2.2 x hx) (abs_nonneg _) (by positivity)
        _ = _ := by push_cast; ring
    have hpow : ((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ 88) = 2 * ((2 : ℝ)⁻¹ ^ (88 + 89)) := by
      have h177_eq : (88 + 89 : ℕ) = 88 + 88 + 1 := rfl
      rw [h177_eq, pow_add, pow_add, pow_one]; ring
    refine (abs_add_le _ _).trans ((add_le_add hp1 hp2).trans ?_)
    rw [he177, hpow]; push_cast; linarith
  have hsh := h177.shiftDown hγ 88 89 (cLoS.map toIntS)
  rwa [← sShiftDownErr_eq] at hsh

end TruthMines.UnconditionalPrimeGaps
