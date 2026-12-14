import TruthMines.EdgeInducibility55.AsymptoticSqueeze
import TruthMines.EdgeInducibility55.FlagEval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-`n` Flag-Algebra Soundness for `(5, 5)`-Edge-Inducibility (`N = 8`)

Proves that any valid pure-kernel `FlagSOSCert` (`cert.validHeader C = true` together with
`checkOrbitRange C cert 0 6178 = true` and `C.valid = true`) implies the explicit finite-`n`
upper bound

$$\frac{\Lambda_{5, 5}(n)}{\binom{n}{5}} \;\le\; \frac{45}{128} + \frac{C_{\mathrm{ub}}}{n - 7}
  \qquad (\forall\, n \ge 8),$$

and hence via `AsymptoticSqueeze.lean` establishes full convergence
`maxEdgeInducibilityDensity 5 5 n → 45 / 128`, `edgeInducibility 5 5 = 45 / 128`, and
`edgeInducibilityUpper 5 5 = 45 / 128`.
-/

set_option autoImplicit false

open scoped Topology

namespace TruthMines.EdgeInducibility55

/-! ## 1. Triangular Bit Decoding and `pullbackMask` / `extractExtDirect` Soundness -/

private lemma two_mul_tri : ∀ k : Nat, 2 * (k * (k - 1) / 2) = k * (k - 1)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have ih := two_mul_tri (k + 1)
    simp only [Nat.add_sub_cancel] at ih
    have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    have h2 : ((k + 1) * k + 2 * (k + 1)) / 2 = (k + 1) * k / 2 + (k + 1) := by
      have h := Nat.add_mul_div_left ((k + 1) * k) (k + 1) (by decide : 0 < 2)
      simpa [Nat.mul_comm] using h
    change 2 * (((k + 2) * (k + 1)) / 2) = (k + 2) * (k + 1)
    rw [h1, h2]
    omega

private lemma tri_succ_eq {cur : Nat} (hcur : 1 ≤ cur) :
    (cur + 1) * cur / 2 = cur * (cur - 1) / 2 + cur := by
  have h1 := two_mul_tri cur
  have h2 := two_mul_tri (cur + 1)
  have h3 : cur * (cur - 1) + 2 * cur = (cur + 1) * cur := by
    cases cur with
    | zero => omega
    | succ m => simp; ring
  omega

private lemma tri_mono {a b : Nat} (hab : a ≤ b) :
    a * (a - 1) / 2 ≤ b * (b - 1) / 2 := by
  have h1 : a * (a - 1) ≤ b * (b - 1) := Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1)
  exact Nat.div_le_div_right h1

private lemma decodePairAux_step :
    ∀ (d cur i j : Nat), 1 ≤ cur → i < j → cur + d = j →
      decodePairAux ((j * (j - 1) / 2 - cur * (cur - 1) / 2) + i) cur = (i, j)
  | 0, cur, i, j, hcur, hij, hsum => by
    have hcj : cur = j := by omega
    subst hcj
    simp only [Nat.sub_self, Nat.zero_add]
    rw [decodePairAux]
    have hne : cur ≠ 0 := by omega
    rw [dif_neg hne, if_pos hij]
  | d + 1, cur, i, j, hcur, hij, hsum => by
    have hlt_cj : cur + 1 ≤ j := by omega
    have htri_le : (cur + 1) * cur / 2 ≤ j * (j - 1) / 2 := tri_mono hlt_cj
    have htri_s := tri_succ_eq hcur
    let bit := (j * (j - 1) / 2 - cur * (cur - 1) / 2) + i
    have hge : ¬ (bit < cur) := by dsimp [bit]; omega
    have hsub : bit - cur = (j * (j - 1) / 2 - (cur + 1) * cur / 2) + i := by
      dsimp [bit]; omega
    change decodePairAux bit cur = (i, j)
    rw [decodePairAux]
    have hne : cur ≠ 0 := by omega
    rw [dif_neg hne, if_neg hge, hsub]
    exact decodePairAux_step d (cur + 1) i j (by omega) hij (by omega)

theorem decodePair_pairBitIdx {i j : Nat} (hij : i < j) :
    decodePair (j * (j - 1) / 2 + i) = (i, j) := by
  unfold decodePair
  have h := decodePairAux_step (j - 1) 1 i j (by omega) hij (by omega)
  simpa using h

theorem maskAdj_pullbackMask {r : Nat} (adj : Nat → Nat → Bool)
    (hsym : ∀ u v, u < r → v < r → adj u v = adj v u)
    (hirr : ∀ u, u < r → adj u u = false)
    {u v : Nat} (hu : u < r) (hv : v < r) :
    maskAdj (pullbackMask r adj) u v = adj u v := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have hne : u ≠ v := Nat.ne_of_lt hlt
    have hb_lt : pairBitIdx u v < r * (r - 1) / 2 := pairBitIdx_lt hu hv hne
    unfold maskAdj pullbackMask
    rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and,
      maskHasBit_encodeBits _ _ _ hb_lt, pairBitIdx_of_lt hlt, decodePair_pairBitIdx hlt]
  · rw [maskAdj_irrefl, hirr u hu]
  · rw [maskAdj_symm, hsym u v hu hv]
    have hne : v ≠ u := Nat.ne_of_lt hgt
    have hb_lt : pairBitIdx v u < r * (r - 1) / 2 := pairBitIdx_lt hv hu hne
    unfold maskAdj pullbackMask
    rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and,
      maskHasBit_encodeBits _ _ _ hb_lt, pairBitIdx_of_lt hgt, decodePair_pairBitIdx hgt]

theorem extractExtDirect_lt (hm k s : Nat) (va : Nat → Nat) :
    extractExtDirect hm k s va < 2 ^ ((k + s) * (k + s - 1) / 2 - k * (k - 1) / 2) := by
  unfold extractExtDirect
  exact encodeBits_lt _ _

theorem maskAdj_tau_add_extractExtDirect {hm k s tau : Nat}
    (htau : tau < 2 ^ (k * (k - 1) / 2)) (va : Nat → Nat)
    (hroot : ∀ i j, i < k → j < k → maskAdj hm (va i) (va j) = maskAdj tau i j)
    {u v : Nat} (hu : u < k + s) (hv : v < k + s) :
    maskAdj (tau + extractExtDirect hm k s va * 2 ^ (k * (k - 1) / 2)) u v =
      maskAdj hm (va u) (va v) := by
  let kbits := k * (k - 1) / 2
  let m := k + s
  let ebits := m * (m - 1) / 2 - kbits
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have hne : u ≠ v := Nat.ne_of_lt hlt
    by_cases hvk : v < k
    · have huk : u < k := Nat.lt_trans hlt hvk
      have hb_lt : pairBitIdx u v < kbits := pairBitIdx_lt huk hvk hne
      rw [hroot u v huk hvk]
      simp only [maskAdj, beq_false_of_ne hne, Bool.not_false, Bool.true_and]
      exact maskHasBit_add_mul_two_pow_of_lt _ _ _ _ hb_lt
    · have hkv : k ≤ v := by omega
      have hb_ge : kbits ≤ pairBitIdx u v := by
        rw [pairBitIdx_of_lt hlt]
        exact Nat.le_add_right_of_le (tri_mono hkv)
      have hb_lt_m : pairBitIdx u v < m * (m - 1) / 2 := pairBitIdx_lt hu hv hne
      have hk_le_m : kbits ≤ m * (m - 1) / 2 := tri_mono (Nat.le_add_right k s)
      let d := pairBitIdx u v - kbits
      have hd_lt : d < ebits := by dsimp [d, ebits]; omega
      have hb_eq : pairBitIdx u v = kbits + d := by dsimp [d]; omega
      conv_lhs => unfold maskAdj
      rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and, hb_eq,
        maskHasBit_add_mul_two_pow_ge _ _ _ _ htau]
      unfold extractExtDirect
      rw [maskHasBit_encodeBits _ _ _ hd_lt, ← hb_eq, pairBitIdx_of_lt hlt,
        decodePair_pairBitIdx hlt]
  · simp [maskAdj_irrefl]
  · rw [maskAdj_symm, maskAdj_symm hm]
    -- Symmetric case `v < u`: recurse cleanly via `wlog`-free helper or inline!
    have hne : v ≠ u := Nat.ne_of_lt hgt
    by_cases huk : u < k
    · have hvk : v < k := Nat.lt_trans hgt huk
      have hb_lt : pairBitIdx v u < kbits := pairBitIdx_lt hvk huk hne
      rw [hroot v u hvk huk]
      simp only [maskAdj, beq_false_of_ne hne, Bool.not_false, Bool.true_and]
      exact maskHasBit_add_mul_two_pow_of_lt _ _ _ _ hb_lt
    · have hku : k ≤ u := by omega
      have hb_ge : kbits ≤ pairBitIdx v u := by
        rw [pairBitIdx_of_lt hgt]
        exact Nat.le_add_right_of_le (tri_mono hku)
      have hk_le_m : kbits ≤ m * (m - 1) / 2 := tri_mono (Nat.le_add_right k s)
      have hb_lt_m : pairBitIdx v u < m * (m - 1) / 2 := pairBitIdx_lt hv hu hne
      let d := pairBitIdx v u - kbits
      have hd_lt : d < ebits := by dsimp [d, ebits]; omega
      have hb_eq : pairBitIdx v u = kbits + d := by dsimp [d]; omega
      conv_lhs => unfold maskAdj
      rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and, hb_eq,
        maskHasBit_add_mul_two_pow_ge _ _ _ _ htau]
      unfold extractExtDirect
      rw [maskHasBit_encodeBits _ _ _ hd_lt, ← hb_eq, pairBitIdx_of_lt hgt,
        decodePair_pairBitIdx hgt]

/-! ## 2. Completeness and Uniqueness of `allPermCodes` and `checkCanonTables46` -/

theorem permDigit_encodePermList :
    ∀ (ds : List Nat) (i : Nat), (∀ d ∈ ds, d < 8) → i < ds.length →
      permDigit (encodePermList ds) i = ds.getD i 0
  | [], _, _, hi => by simp at hi
  | d :: ds, 0, hlt, _ => by
    have hd : d < 8 := hlt d List.mem_cons_self
    unfold permDigit encodePermList
    change (d + 8 * encodePermList ds) / 1 % 8 = d
    rw [Nat.div_one, Nat.mul_comm 8, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
  | d :: ds, i + 1, hlt, hi => by
    have hd : d < 8 := hlt d List.mem_cons_self
    have hds : ∀ x ∈ ds, x < 8 := fun x hx => hlt x (List.mem_cons_of_mem d hx)
    have hi' : i < ds.length := by simpa using hi
    unfold permDigit encodePermList
    rw [Nat.pow_succ, Nat.mul_comm (8 ^ i) 8, ← Nat.div_div_eq_div_mul]
    have hdiv : (d + 8 * encodePermList ds) / 8 = encodePermList ds := by
      rw [Nat.mul_comm 8, Nat.add_mul_div_right _ _ (by decide : 0 < 8),
        Nat.div_eq_of_lt hd, Nat.zero_add]
    rw [hdiv]
    exact permDigit_encodePermList ds i hds hi'

private lemma list_eq_of_getD_eq :
    ∀ (xs ys : List Nat), xs.length = ys.length →
      (∀ i < xs.length, xs.getD i 0 = ys.getD i 0) → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, hlen, hget => by
    have h0 : x = y := hget 0 (by simp)
    have hrest : xs = ys :=
      list_eq_of_getD_eq xs ys (by simpa using hlen)
        (fun i hi => hget (i + 1) (by simpa using Nat.succ_lt_succ hi))
    rw [h0, hrest]

private lemma insertEverywhere_props (x : Nat) :
    ∀ (l : List Nat), x ∉ l → l.Nodup →
      (insertEverywhere x l).Nodup ∧
      ∀ l' ∈ insertEverywhere x l,
        l'.length = l.length + 1 ∧ l'.Nodup ∧ l'.erase x = l ∧
        ∀ z, z ∈ l' ↔ z = x ∨ z ∈ l
  | [], _, _ => by
    simp [insertEverywhere]
  | y :: ys, hx, hnd => by
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
    obtain ⟨hy_not, hnd_ys⟩ := List.nodup_cons.mp hnd
    obtain ⟨ih_nd, ih_mem⟩ := insertEverywhere_props x ys hxs hnd_ys
    refine ⟨?_, ?_⟩
    · simp only [insertEverywhere, List.nodup_cons]
      refine ⟨?_, ih_nd.map (fun a b h => by simpa using h)⟩
      intro hmem
      obtain ⟨z, _, hz_eq⟩ := List.mem_map.mp hmem
      have hhead : y = x := by injection hz_eq
      exact hxy hhead.symm
    · intro l' hl'
      simp only [insertEverywhere, List.mem_cons, List.mem_map] at hl'
      rcases hl' with rfl | ⟨z, hz, rfl⟩
      · refine ⟨by simp, List.nodup_cons.mpr ⟨hx, hnd⟩, by simp, ?_⟩
        intro w; simp
      · obtain ⟨hlen, hnd_z, herase_z, hmem_z⟩ := ih_mem z hz
        have hy_not_z : y ∉ z := by
          intro hyz
          rcases (hmem_z y).mp hyz with rfl | hys
          · exact hxy.symm rfl
          · exact hy_not hys
        have herase_cons : (y :: z).erase x = y :: z.erase x :=
          List.erase_cons_tail (fun h => hxy (beq_iff_eq.mp h).symm)
        refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hy_not_z, hnd_z⟩, ?_, ?_⟩
        · rw [herase_cons, herase_z]
        · intro w
          simp only [List.mem_cons, hmem_z]
          tauto

private lemma mem_insertEverywhere_append (x : Nat) :
    ∀ (a b : List Nat), a ++ x :: b ∈ insertEverywhere x (a ++ b)
  | [], b => by cases b <;> simp [insertEverywhere]
  | y :: a, b => by
    simp only [List.cons_append, insertEverywhere, List.mem_cons, List.mem_map]
    right
    exact ⟨a ++ x :: b, mem_insertEverywhere_append x a b, rfl⟩

private lemma nodup_length_le_of_lt :
    ∀ (m : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < m) → xs.length ≤ m
  | 0, xs, _, hlt => by
    cases xs with
    | nil => simp
    | cons x _ => exact False.elim (Nat.not_lt_zero x (hlt x List.mem_cons_self))
  | m + 1, xs, hnd, hlt => by
    by_cases hm : m ∈ xs
    · obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hm
      have hnd_ab : (a ++ b).Nodup := hnd.sublist (by simp)
      have hm_not_a : m ∉ a := by
        have hdisj := (List.nodup_append.mp hnd).2.2
        exact fun ha => hdisj m ha m List.mem_cons_self rfl
      have hm_not_b : m ∉ b := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
      have hlt_ab : ∀ x ∈ a ++ b, x < m := by
        intro x hx
        have hx_orig : x ∈ a ++ m :: b := by
          rcases List.mem_append.mp hx with ha | hb
          · exact List.mem_append_left _ ha
          · exact List.mem_append_right _ (List.mem_cons_of_mem m hb)
        have h1 := hlt x hx_orig
        have hne : x ≠ m := by
          rintro rfl
          rcases List.mem_append.mp hx with ha | hb
          · exact hm_not_a ha
          · exact hm_not_b hb
        omega
      have ih := nodup_length_le_of_lt m (a ++ b) hnd_ab hlt_ab
      simp only [List.length_append, List.length_cons] at ih ⊢
      omega
    · have hlt_m : ∀ x ∈ xs, x < m := by
        intro x hx
        have h1 := hlt x hx
        have hne : x ≠ m := fun h => hm (h ▸ hx)
        omega
      exact Nat.le_trans (nodup_length_le_of_lt m xs hnd hlt_m) (Nat.le_succ m)

theorem allPermLists_spec :
    ∀ (r : Nat),
      (allPermLists r).Nodup ∧
      ∀ l : List Nat, l ∈ allPermLists r ↔ (l.length = r ∧ l.Nodup ∧ ∀ x ∈ l, x < r)
  | 0 => by
    refine ⟨by simp [allPermLists], fun l => ?_⟩
    simp only [allPermLists, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _, _⟩
      exact List.eq_nil_of_length_eq_zero hlen
  | r + 1 => by
    obtain ⟨ih_nd, ih_iff⟩ := allPermLists_spec r
    refine ⟨?_, fun l => ?_⟩
    · unfold allPermLists
      rw [List.nodup_flatMap]
      refine ⟨fun base hbase => ?_, ?_⟩
      · obtain ⟨_, hbase_nd, hbase_lt⟩ := (ih_iff base).mp hbase
        have hr_not : r ∉ base := fun hr => Nat.lt_irrefl r (hbase_lt r hr)
        exact (insertEverywhere_props r base hr_not hbase_nd).1
      · refine ih_nd.pairwise_of_forall_ne (fun b1 hb1 b2 hb2 hne => ?_)
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro l' hl1 hl2
        obtain ⟨_, hb1_nd, hb1_lt⟩ := (ih_iff b1).mp hb1
        obtain ⟨_, hb2_nd, hb2_lt⟩ := (ih_iff b2).mp hb2
        have e1 := ((insertEverywhere_props r b1 (fun h => Nat.lt_irrefl r (hb1_lt r h)) hb1_nd).2 l' hl1).2.2.1
        have e2 := ((insertEverywhere_props r b2 (fun h => Nat.lt_irrefl r (hb2_lt r h)) hb2_nd).2 l' hl2).2.2.1
        exact hne (e1.symm.trans e2)
    · unfold allPermLists
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨base, hbase, hl⟩
        obtain ⟨hb_len, hb_nd, hb_lt⟩ := (ih_iff base).mp hbase
        have hr_not : r ∉ base := fun h => Nat.lt_irrefl r (hb_lt r h)
        obtain ⟨hlen, hnd, _, hmem⟩ := (insertEverywhere_props r base hr_not hb_nd).2 l hl
        refine ⟨by omega, hnd, fun z hz => ?_⟩
        rcases (hmem z).mp hz with rfl | hzb
        · omega
        · exact Nat.lt_succ_of_lt (hb_lt z hzb)
      · rintro ⟨hlen, hnd, hlt⟩
        have hr_mem : r ∈ l := by
          by_contra hr_not
          have hlt_r : ∀ x ∈ l, x < r := by
            intro x hx
            have h1 := hlt x hx
            have hne : x ≠ r := fun h => hr_not (h ▸ hx)
            omega
          have hle := nodup_length_le_of_lt r l hnd hlt_r
          omega
        obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hr_mem
        have hnd_ab : (a ++ b).Nodup := hnd.sublist (by simp)
        have hr_not_a : r ∉ a := by
          have hdisj := (List.nodup_append.mp hnd).2.2
          exact fun ha => hdisj r ha r List.mem_cons_self rfl
        have hr_not_b : r ∉ b := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
        have hlt_ab : ∀ x ∈ a ++ b, x < r := by
          intro x hx
          have hx_orig : x ∈ a ++ r :: b := by
            rcases List.mem_append.mp hx with ha | hb
            · exact List.mem_append_left _ ha
            · exact List.mem_append_right _ (List.mem_cons_of_mem r hb)
          have h1 := hlt x hx_orig
          have hne : x ≠ r := by
            rintro rfl
            rcases List.mem_append.mp hx with ha | hb
            · exact hr_not_a ha
            · exact hr_not_b hb
          omega
        have hlen_ab : (a ++ b).length = r := by
          simp only [List.length_append, List.length_cons] at hlen ⊢
          omega
        exact ⟨a ++ b, (ih_iff (a ++ b)).mpr ⟨hlen_ab, hnd_ab, hlt_ab⟩,
          mem_insertEverywhere_append r a b⟩

theorem nodup_allPermCodes {r : Nat} (hr : r ≤ 7) : (allPermCodes r).Nodup := by
  unfold allPermCodes
  obtain ⟨hnd, hiff⟩ := allPermLists_spec r
  refine hnd.map_on (fun l1 hl1 l2 hl2 heq => ?_)
  obtain ⟨hl1_len, _, hl1_lt⟩ := (hiff l1).mp hl1
  obtain ⟨hl2_len, _, hl2_lt⟩ := (hiff l2).mp hl2
  refine list_eq_of_getD_eq l1 l2 (hl1_len.trans hl2_len.symm) (fun i hi => ?_)
  have hi1 : i < l1.length := hi
  have hi2 : i < l2.length := by omega
  rw [← permDigit_encodePermList l1 i (fun x hx => Nat.lt_of_lt_of_le (hl1_lt x hx) (by omega)) hi1,
    heq, permDigit_encodePermList l2 i (fun x hx => Nat.lt_of_lt_of_le (hl2_lt x hx) (by omega)) hi2]

/-- Code of an explicit `Equiv.Perm (Fin r)` (`r ≤ 7`) in `allPermCodes r`. -/
def codeOfPerm {r : Nat} (e : Equiv.Perm (Fin r)) : Nat :=
  encodePermList (List.ofFn (fun i : Fin r => (e i).val))

theorem codeOfPerm_mem_allPermCodes {r : Nat} (e : Equiv.Perm (Fin r)) :
    codeOfPerm e ∈ allPermCodes r := by
  unfold codeOfPerm allPermCodes
  refine List.mem_map.mpr ⟨List.ofFn (fun i : Fin r => (e i).val), ?_, rfl⟩
  rw [(allPermLists_spec r).2]
  refine ⟨List.length_ofFn, ?_, ?_⟩
  · rw [List.nodup_ofFn]
    intro i j hij
    exact e.injective (Fin.ext hij)
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (e i).isLt

theorem permDigit_codeOfPerm {r : Nat} (hr : r ≤ 7) (e : Equiv.Perm (Fin r)) (i : Fin r) :
    permDigit (codeOfPerm e) i.val = (e i).val := by
  unfold codeOfPerm
  have hlt : ∀ d ∈ List.ofFn (fun j : Fin r => (e j).val), d < 8 := by
    intro d hd
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    exact Nat.lt_of_lt_of_le (e j).isLt (by omega)
  have hi : i.val < (List.ofFn (fun j : Fin r => (e j).val)).length := by
    rw [List.length_ofFn]; exact i.isLt
  rw [permDigit_encodePermList _ _ hlt hi]
  simp [List.getD_eq_getElem?_getD, i.isLt]

/-! ## 3. Non-Negativity of `TypeSOSCert.evalQ` Quadratic Forms -/

private lemma evalPivots_quadForm_nonneg (nf : Nat) (cnt : Nat → Int) :
    ∀ (pivs : List (Nat × List Int)),
      0 ≤ ∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf, evalPivots pivs a b * cnt a * cnt b
  | [] => by simp [evalPivots]
  | (W, z) :: rest => by
    have ih := evalPivots_quadForm_nonneg nf cnt rest
    set S : Int := ∑ a ∈ Finset.range nf, z.getD a 0 * cnt a
    have hsplit :
        (∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf,
          evalPivots ((W, z) :: rest) a b * cnt a * cnt b) =
        (W : Int) * S ^ 2 +
          ∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf, evalPivots rest a b * cnt a * cnt b := by
      have h1 :
          (∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf,
            evalPivots ((W, z) :: rest) a b * cnt a * cnt b) =
          (∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf,
            ((W : Int) * z.getD a 0 * z.getD b 0 * cnt a * cnt b)) +
          (∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf,
            evalPivots rest a b * cnt a * cnt b) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun b _ => by dsimp [evalPivots]; ring)
      rw [h1]
      refine congrArg (fun u => u + ∑ a ∈ Finset.range nf, ∑ b ∈ Finset.range nf,
        evalPivots rest a b * cnt a * cnt b) ?_
      have hsq : S ^ 2 = S * S := sq S
      rw [hsq]
      dsimp [S]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => by ring)
    rw [hsplit]
    have hpos : (0 : Int) ≤ (W : Int) * S ^ 2 := by positivity
    exact Int.add_nonneg hpos ih

theorem evalQ_quadForm_nonneg {T : TypeSOSCert} (bulkScale : Nat)
    (hBulk : checkPackedSOS T.nf T.B T.off T.M T.Q_bulk T.sqs = true) (cnt : Nat → Int) :
    0 ≤ ∑ a ∈ Finset.range T.nf, ∑ b ∈ Finset.range T.nf,
      T.evalQ bulkScale a b * cnt a * cnt b := by
  have h1 := quadForm_nonneg_of_checkPackedSOS hBulk cnt
  have h2 := evalPivots_quadForm_nonneg T.nf cnt T.pivots
  have hsplit :
      (∑ a ∈ Finset.range T.nf, ∑ b ∈ Finset.range T.nf,
        T.evalQ bulkScale a b * cnt a * cnt b) =
      (bulkScale : Int) *
        (∑ a ∈ Finset.range T.nf, ∑ b ∈ Finset.range T.nf, symQ T.Q_bulk a b * cnt a * cnt b) +
      (∑ a ∈ Finset.range T.nf, ∑ b ∈ Finset.range T.nf, evalPivots T.pivots a b * cnt a * cnt b) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => by dsimp [TypeSOSCert.evalQ]; ring)
  rw [hsplit]
  exact Int.add_nonneg (Int.mul_nonneg (Nat.cast_nonneg bulkScale) h1) h2

/-! ## 4. Mathematical Flag Indexing, Petal Invariance, and Graph Isomorphism Invariance -/

private lemma decodePairAux_lt_of_lt :
    ∀ (bit cur m : Nat), 1 ≤ cur → cur * (cur - 1) / 2 + bit < m * (m - 1) / 2 →
      (decodePairAux bit cur).1 < (decodePairAux bit cur).2 ∧ (decodePairAux bit cur).2 < m
  | bit, cur, m, hcur, hbound => by
    have hcur_lt_m : cur < m := by
      by_contra hge
      have h1 : m ≤ cur := by omega
      have h2 := tri_mono h1
      omega
    rw [decodePairAux]
    have hne : cur ≠ 0 := by omega
    rw [dif_neg hne]
    by_cases hlt : bit < cur
    · rw [if_pos hlt]
      exact ⟨hlt, hcur_lt_m⟩
    · rw [if_neg hlt]
      have htri := tri_succ_eq hcur
      have hbound' : (cur + 1) * cur / 2 + (bit - cur) < m * (m - 1) / 2 := by omega
      exact decodePairAux_lt_of_lt (bit - cur) (cur + 1) m (by omega) hbound'
termination_by bit => bit
decreasing_by omega

theorem decodePair_lt_of_lt {m b : Nat} (hb : b < m * (m - 1) / 2) :
    (decodePair b).1 < (decodePair b).2 ∧ (decodePair b).2 < m := by
  unfold decodePair
  exact decodePairAux_lt_of_lt b 1 m (by omega) (by simpa using hb)

/-- Root embedding predicate `θ : Fin T.k → Fin r` inducing `maskGraph T.k T.tauMask` inside `G₀`. -/
def isRootEmbed (T : TypeSOSCert) {r : Nat} (G₀ : SimpleGraph (Fin r))
    (θ : Fin T.k → Fin r) : Prop :=
  Function.Injective θ ∧
  ∀ i j : Fin T.k, G₀.Adj (θ i) (θ j) ↔ (maskGraph T.k T.tauMask).Adj i j

/-- Canonical flag index `< T.nf` of an `s`-element petal `S ⊆ Fin r` attached to root `θ`. -/
noncomputable def graphFlagIdx (T : TypeSOSCert) {r : Nat} (G₀ : SimpleGraph (Fin r))
    (θ : Fin T.k → Fin r) (S : Finset (Fin r)) : Nat :=
  open Classical in
  if hS : S.card = T.s then
    let embS := S.orderEmbOfFin hS
    let vAt (idx : Nat) : Option (Fin r) :=
      if hk : idx < T.k then some (θ ⟨idx, hk⟩)
      else if hs : idx - T.k < T.s then some (embS ⟨idx - T.k, hs⟩)
      else none
    let kbits := T.k * (T.k - 1) / 2
    let m := T.k + T.s
    let ebits := m * (m - 1) / 2 - kbits
    let ext := encodeBits (fun b =>
      let p := decodePair (kbits + b)
      match vAt p.1, vAt p.2 with
      | some u, some v => decide (G₀.Adj u v)
      | _, _ => false) ebits
    T.flagOfExt ext
  else 0

lemma tauMask_lt_of_valid {C : Canon8Cert} {T : TypeSOSCert}
    (hC : C.valid = true) (hT : T.valid C = true) :
    T.tauMask < 2 ^ (T.k * (T.k - 1) / 2) ∧ T.k + 2 * T.s = 8 ∧ 1 ≤ T.s ∧ T.s ≤ 4 ∧ 0 < T.nf := by
  unfold TypeSOSCert.valid at hT
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hT
  rcases hT with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk2s, hs1⟩, hs4⟩, htau_case⟩, _⟩, _⟩, hf_lt⟩, _⟩, _⟩, _⟩
  have hnf_pos : 0 < T.nf := by
    have h0 : 0 < 2 ^ ((T.k + T.s) * (T.k + T.s - 1) / 2 - T.k * (T.k - 1) / 2) :=
      Nat.two_pow_pos _
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hf_lt 0 h0).1
  unfold Canon8Cert.valid at hC
  simp only [Bool.and_eq_true] at hC
  rcases hC with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg4, _⟩, hg6⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  by_cases hk0 : T.k = 0
  · simp [hk0] at htau_case
    exact ⟨by rw [hk0, htau_case.2]; decide, hk2s, hs1, hs4, hnf_pos⟩
  · by_cases hk2 : T.k = 2
    · simp [hk0, hk2] at htau_case
      exact ⟨by rw [hk2, htau_case.2]; decide, hk2s, hs1, hs4, hnf_pos⟩
    · by_cases hk4 : T.k = 4
      · simp [hk0, hk2, hk4] at htau_case
        have hlt4 : C.g4.lookup 0 T.canonIdx < 64 := by
          have h := PTree.checkRange_sound 0 (fun _ m => decide (m < 64)) 4 11 C.g4 hg4 htau_case.1 (by decide)
          exact of_decide_eq_true h
        exact ⟨by rw [hk4, htau_case.2]; exact hlt4, hk2s, hs1, hs4, hnf_pos⟩
      · by_cases hk6 : T.k = 6
        · simp [hk0, hk2, hk4, hk6] at htau_case
          have hlt6 : C.g6.lookup 0 T.canonIdx < 32768 := by
            have h := PTree.checkRange_sound 0 (fun _ m => decide (m < 32768)) 8 156 C.g6 hg6 htau_case.1.1 (by decide)
            exact of_decide_eq_true h
          exact ⟨by rw [hk6, htau_case.1.2]; exact hlt6, hk2s, hs1, hs4, hnf_pos⟩
        · simp [hk0, hk2, hk4, hk6] at htau_case

theorem graphFlagIdx_lt {C : Canon8Cert} {T : TypeSOSCert}
    (hC : C.valid = true) (hT : T.valid C = true)
    {r : Nat} (G₀ : SimpleGraph (Fin r)) (θ : Fin T.k → Fin r) (S : Finset (Fin r)) :
    graphFlagIdx T G₀ θ S < T.nf := by
  obtain ⟨_, _, _, _, hnf_pos⟩ := tauMask_lt_of_valid hC hT
  unfold graphFlagIdx
  split_ifs with hS
  · unfold TypeSOSCert.valid at hT
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hT
    rcases hT with ⟨⟨⟨⟨_, hpet⟩, _⟩, _⟩, _⟩
    exact (hpet _ (encodeBits_lt _ _)).1
  · exact hnf_pos

/-- Strictly order-preserving embeddings `ι : Fin r ↪o Fin n` preserve `graphFlagIdx` identically. -/
theorem graphFlagIdx_of_orderEmb (T : TypeSOSCert) {r n : Nat}
    (G₀ : SimpleGraph (Fin n)) (ι : Fin r ↪o Fin n)
    (θ : Fin T.k → Fin r) (S : Finset (Fin r)) :
    graphFlagIdx T G₀ (ι ∘ θ) (S.map ι.toEmbedding) =
      graphFlagIdx T (G₀.comap ι.toEmbedding) θ S := by
  classical
  unfold graphFlagIdx
  have hcard : (S.map ι.toEmbedding).card = S.card := Finset.card_map _
  by_cases hS : S.card = T.s
  · have hS' : (S.map ι.toEmbedding).card = T.s := hcard.trans hS
    rw [dif_pos hS', dif_pos hS]
    have hemb_fn : ⇑((S.orderEmbOfFin hS).trans ι) = ⇑((S.map ι.toEmbedding).orderEmbOfFin hS') := by
      refine Finset.orderEmbOfFin_unique hS' (fun i => ?_) (OrderEmbedding.strictMono ((S.orderEmbOfFin hS).trans ι))
      simp only [RelEmbedding.trans_apply, Finset.mem_map, RelEmbedding.coe_toEmbedding]
      exact ⟨S.orderEmbOfFin hS i, Finset.orderEmbOfFin_mem S hS i, rfl⟩
    have hemb : (S.map ι.toEmbedding).orderEmbOfFin hS' = (S.orderEmbOfFin hS).trans ι :=
      RelEmbedding.ext (fun i => (congrFun hemb_fn i).symm)
    apply congrArg T.flagOfExt
    have henc_eq : ∀ (m : Nat) (f g : Nat → Bool), (∀ b, f b = g b) → encodeBits f m = encodeBits g m := by
      intro m f g hfg; congr; funext b; exact hfg b
    apply henc_eq
    intro b
    dsimp only
    rw [hemb]
    cases hk1 : decide ((decodePair (T.k * (T.k - 1) / 2 + b)).1 < T.k) <;>
      cases hk2 : decide ((decodePair (T.k * (T.k - 1) / 2 + b)).2 < T.k)
    all_goals
      by_cases p1 : (decodePair (T.k * (T.k - 1) / 2 + b)).1 < T.k <;>
      by_cases p2 : (decodePair (T.k * (T.k - 1) / 2 + b)).2 < T.k <;>
      by_cases s1 : (decodePair (T.k * (T.k - 1) / 2 + b)).1 - T.k < T.s <;>
      by_cases s2 : (decodePair (T.k * (T.k - 1) / 2 + b)).2 - T.k < T.s <;>
      simp [p1, p2, s1, s2, SimpleGraph.comap_adj]
  · have hS' : ¬ ((S.map ι.toEmbedding).card = T.s) := by rw [hcard]; exact hS
    rw [dif_neg hS', dif_neg hS]

/-- Arbitrary graph isomorphisms `φ : H₁ ≃g H₂` preserve `graphFlagIdx` via petal invariance. -/
theorem graphFlagIdx_of_iso {C : Canon8Cert} {T : TypeSOSCert}
    (hC : C.valid = true) (hT : T.valid C = true)
    {r : Nat} {H₁ H₂ : SimpleGraph (Fin r)} (φ : H₁ ≃g H₂)
    {θ : Fin T.k → Fin r} (hθ : isRootEmbed T H₁ θ) (S : Finset (Fin r)) :
    graphFlagIdx T H₂ (φ.toEquiv ∘ θ) (S.map φ.toEquiv.toEmbedding) =
      graphFlagIdx T H₁ θ S := by
  classical
  obtain ⟨htau_lt, _, _, hs4, _⟩ := tauMask_lt_of_valid hC hT
  unfold graphFlagIdx
  have hcard : (S.map φ.toEquiv.toEmbedding).card = S.card := Finset.card_map _
  by_cases hS : S.card = T.s
  · have hS' : (S.map φ.toEquiv.toEmbedding).card = T.s := hcard.trans hS
    rw [dif_pos hS', dif_pos hS]
    let S' := S.map φ.toEquiv.toEmbedding
    let emb1 := S.orderEmbOfFin hS
    let emb2 := S'.orderEmbOfFin hS'
    have hex_ρ : ∀ i : Fin T.s, ∃ j : Fin T.s, emb2 j = φ.toEquiv (emb1 i) := by
      intro i
      have hmem : φ.toEquiv (emb1 i) ∈ Set.range emb2 := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨emb1 i, Finset.orderEmbOfFin_mem S hS i, rfl⟩)
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, hj⟩
    let ρ_fn (i : Fin T.s) : Fin T.s := (hex_ρ i).choose
    have hρ_fn : ∀ i : Fin T.s, emb2 (ρ_fn i) = φ.toEquiv (emb1 i) := fun i => (hex_ρ i).choose_spec
    have hρ_inj : Function.Injective ρ_fn := fun i j hij =>
      emb1.injective (φ.toEquiv.injective (by rw [← hρ_fn i, ← hρ_fn j, hij]))
    let ρ : Equiv.Perm (Fin T.s) :=
      Equiv.ofBijective ρ_fn ((Fintype.bijective_iff_injective_and_card ρ_fn).mpr ⟨hρ_inj, rfl⟩)
    have hρ : ∀ i : Fin T.s, emb2 (ρ i) = φ.toEquiv (emb1 i) := hρ_fn
    let ps := codeOfPerm ρ
    have hps_mem : ps ∈ allPermCodes T.s := codeOfPerm_mem_allPermCodes ρ
    have hps_dig : ∀ i : Fin T.s, permDigit ps i.val = (ρ i).val :=
      permDigit_codeOfPerm (by omega) ρ
    let kbits := T.k * (T.k - 1) / 2
    let m := T.k + T.s
    let ebits := m * (m - 1) / 2 - kbits
    let vAt1 (idx : Nat) : Option (Fin r) :=
      if hk : idx < T.k then some (θ ⟨idx, hk⟩)
      else if hs : idx - T.k < T.s then some (emb1 ⟨idx - T.k, hs⟩)
      else none
    let vAt2 (idx : Nat) : Option (Fin r) :=
      if hk : idx < T.k then some (φ.toEquiv (θ ⟨idx, hk⟩))
      else if hs : idx - T.k < T.s then some (emb2 ⟨idx - T.k, hs⟩)
      else none
    let ext1 := encodeBits (fun b =>
      let p := decodePair (kbits + b)
      match vAt1 p.1, vAt1 p.2 with
      | some u, some v => decide (H₁.Adj u v)
      | _, _ => false) ebits
    let ext2 := encodeBits (fun b =>
      let p := decodePair (kbits + b)
      match vAt2 p.1, vAt2 p.2 with
      | some u, some v => decide (H₂.Adj u v)
      | _, _ => false) ebits
    change T.flagOfExt ext2 = T.flagOfExt ext1
    have hext_eq : ext1 = permutePetalExt T.k T.s T.tauMask ext2 ps := by
      unfold permutePetalExt extractExtDirect
      dsimp only [ext1]
      have hk_le_m : kbits ≤ m * (m - 1) / 2 := tri_mono (Nat.le_add_right T.k T.s)
      -- Both sides are `encodeBits _ ebits`; show their bit functions agree on `b < ebits`!
      have hbits : ∀ b < ebits,
          (let p := decodePair (kbits + b)
           match vAt1 p.1, vAt1 p.2 with
           | some u, some v => decide (H₁.Adj u v)
           | _, _ => false) =
          (let p := decodePair (kbits + b)
           let fullM := T.tauMask + ext2 * 2 ^ kbits
           let va (idx : Nat) : Nat := if idx < T.k then idx else T.k + permDigit ps (idx - T.k)
           maskAdj fullM (va p.1) (va p.2)) := by
        intro b hb
        have hkb_lt : kbits + b < m * (m - 1) / 2 := by omega
        obtain ⟨hp12, hp2m⟩ := decodePair_lt_of_lt hkb_lt
        set a := (decodePair (kbits + b)).1
        set c := (decodePair (kbits + b)).2
        have ham : a < m := Nat.lt_trans hp12 hp2m
        let fullM := T.tauMask + ext2 * 2 ^ kbits
        let va (idx : Nat) : Nat := if idx < T.k then idx else T.k + permDigit ps (idx - T.k)
        have hva_lt : ∀ idx < m, va idx < m := by
          intro idx hidx
          dsimp [va]
          split_ifs with hlt_k
          · exact hidx
          · have hsub : idx - T.k < T.s := by omega
            have hdig := hps_dig ⟨idx - T.k, hsub⟩
            have hρ_lt := (ρ ⟨idx - T.k, hsub⟩).isLt
            dsimp at hdig
            omega
        have hva_map : ∀ idx < m, vAt2 (va idx) = Option.map φ.toEquiv (vAt1 idx) := by
          intro idx hidx
          dsimp [va, vAt1, vAt2]
          by_cases hlt_k : idx < T.k
          · simp [hlt_k]
          · have hsub : idx - T.k < T.s := by omega
            have hdig := hps_dig ⟨idx - T.k, hsub⟩
            dsimp at hdig
            have h_not_k : ¬ (T.k + permDigit ps (idx - T.k) < T.k) := by omega
            have h_sub2 : (T.k + permDigit ps (idx - T.k)) - T.k = (ρ ⟨idx - T.k, hsub⟩).val := by omega
            have hρ_lt := (ρ ⟨idx - T.k, hsub⟩).isLt
            simp only [hlt_k, if_false, dite_false, hsub, dite_true, h_not_k, Option.map_some]
            rw [dif_pos (by omega : (T.k + permDigit ps (idx - T.k)) - T.k < T.s)]
            congr 1
            have heq_fin : (⟨(T.k + permDigit ps (idx - T.k)) - T.k, by omega⟩ : Fin T.s) =
                ρ ⟨idx - T.k, hsub⟩ := Fin.ext h_sub2
            rw [heq_fin]
            exact hρ ⟨idx - T.k, hsub⟩
        -- Evaluate `maskAdj fullM (va a) (va c)`!
        have hfull_adj : ∀ x y, x < m → y < m →
            maskAdj fullM x y =
              (match vAt2 x, vAt2 y with
               | some u, some v => decide (H₂.Adj u v)
               | _, _ => false) := by
          intro x y hx hy
          have hsome : ∀ z < m, ∃ w : Fin r, vAt2 z = some w := by
            intro z hz
            dsimp [vAt2]
            by_cases hzk : z < T.k
            · exact ⟨_, dif_pos hzk⟩
            · have hzs : z - T.k < T.s := by omega
              rw [dif_neg hzk, dif_pos hzs]
              exact ⟨_, rfl⟩
          obtain ⟨wx, hwx⟩ := hsome x hx
          obtain ⟨wy, hwy⟩ := hsome y hy
          rcases lt_trichotomy x y with hxy | rfl | hyx
          · have hne : x ≠ y := Nat.ne_of_lt hxy
            by_cases hyk : y < T.k
            · have hxk : x < T.k := Nat.lt_trans hxy hyk
              have hb_lt : pairBitIdx x y < kbits := pairBitIdx_lt hxk hyk hne
              unfold maskAdj
              rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and,
                maskHasBit_add_mul_two_pow_of_lt _ _ _ _ hb_lt]
              have hwx_eq : wx = φ.toEquiv (θ ⟨x, hxk⟩) := by
                dsimp [vAt2] at hwx; rw [dif_pos hxk] at hwx; exact Option.some.inj hwx.symm
              have hwy_eq : wy = φ.toEquiv (θ ⟨y, hyk⟩) := by
                dsimp [vAt2] at hwy; rw [dif_pos hyk] at hwy; exact Option.some.inj hwy.symm
              rw [hwx, hwy, hwx_eq, hwy_eq]
              have hadj_iff : H₂.Adj (φ.toEquiv (θ ⟨x, hxk⟩)) (φ.toEquiv (θ ⟨y, hyk⟩)) ↔
                  (maskGraph T.k T.tauMask).Adj ⟨x, hxk⟩ ⟨y, hyk⟩ :=
                φ.map_rel_iff.trans (hθ.2 ⟨x, hxk⟩ ⟨y, hyk⟩)
              change maskHasBit T.tauMask (pairBitIdx x y) = decide (H₂.Adj _ _)
              have hm_adj : (maskGraph T.k T.tauMask).Adj ⟨x, hxk⟩ ⟨y, hyk⟩ ↔
                  maskHasBit T.tauMask (pairBitIdx x y) = true := by
                change maskAdj T.tauMask x y = true ↔ _
                unfold maskAdj
                rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and]
              rw [Bool.eq_iff_iff, decide_eq_true_eq]
              exact (hadj_iff.trans hm_adj).symm
            · have hky : T.k ≤ y := by omega
              have hb_ge : kbits ≤ pairBitIdx x y := by
                rw [pairBitIdx_of_lt hxy]; exact Nat.le_add_right_of_le (tri_mono hky)
              have hb_lt_m : pairBitIdx x y < m * (m - 1) / 2 := pairBitIdx_lt hx hy hne
              let d := pairBitIdx x y - kbits
              have hd_lt : d < ebits := by dsimp [d, ebits]; omega
              have hb_eq : pairBitIdx x y = kbits + d := by dsimp [d]; omega
              unfold maskAdj
              rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and, hb_eq,
                maskHasBit_add_mul_two_pow_ge _ _ _ _ htau_lt]
              dsimp [ext2]
              rw [maskHasBit_encodeBits _ _ _ hd_lt, ← hb_eq, pairBitIdx_of_lt hxy,
                decodePair_pairBitIdx hxy, hwx, hwy]
          · rw [maskAdj_irrefl, hwx]
            simp [H₂.loopless.irrefl wx]
          · have hne : y ≠ x := Nat.ne_of_lt hyx
            rw [maskAdj_symm]
            -- Symmetric `y < x`
            by_cases hxk : x < T.k
            · have hyk : y < T.k := Nat.lt_trans hyx hxk
              have hb_lt : pairBitIdx y x < kbits := pairBitIdx_lt hyk hxk hne
              unfold maskAdj
              rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and,
                maskHasBit_add_mul_two_pow_of_lt _ _ _ _ hb_lt]
              have hwx_eq : wx = φ.toEquiv (θ ⟨x, hxk⟩) := by
                dsimp [vAt2] at hwx; rw [dif_pos hxk] at hwx; exact Option.some.inj hwx.symm
              have hwy_eq : wy = φ.toEquiv (θ ⟨y, hyk⟩) := by
                dsimp [vAt2] at hwy; rw [dif_pos hyk] at hwy; exact Option.some.inj hwy.symm
              rw [hwx, hwy, hwx_eq, hwy_eq]; dsimp only; rw [H₂.adj_comm]
              have hadj_iff : H₂.Adj (φ.toEquiv (θ ⟨y, hyk⟩)) (φ.toEquiv (θ ⟨x, hxk⟩)) ↔
                  (maskGraph T.k T.tauMask).Adj ⟨y, hyk⟩ ⟨x, hxk⟩ :=
                φ.map_rel_iff.trans (hθ.2 ⟨y, hyk⟩ ⟨x, hxk⟩)
              have hm_adj : (maskGraph T.k T.tauMask).Adj ⟨y, hyk⟩ ⟨x, hxk⟩ ↔
                  maskHasBit T.tauMask (pairBitIdx y x) = true := by
                change maskAdj T.tauMask y x = true ↔ _
                unfold maskAdj
                rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and]
              rw [Bool.eq_iff_iff, decide_eq_true_eq]
              exact (hadj_iff.trans hm_adj).symm
            · have hkx : T.k ≤ x := by omega
              have hb_ge : kbits ≤ pairBitIdx y x := by
                rw [pairBitIdx_of_lt hyx]; exact Nat.le_add_right_of_le (tri_mono hkx)
              have hb_lt_m : pairBitIdx y x < m * (m - 1) / 2 := pairBitIdx_lt hy hx hne
              let d := pairBitIdx y x - kbits
              have hd_lt : d < ebits := by dsimp [d, ebits]; omega
              have hb_eq : pairBitIdx y x = kbits + d := by dsimp [d]; omega
              unfold maskAdj
              rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and, hb_eq,
                maskHasBit_add_mul_two_pow_ge _ _ _ _ htau_lt]
              dsimp [ext2]
              rw [maskHasBit_encodeBits _ _ _ hd_lt, ← hb_eq, pairBitIdx_of_lt hyx,
                decodePair_pairBitIdx hyx, hwx, hwy]; dsimp only; rw [H₂.adj_comm]
        change (match vAt1 a, vAt1 c with
          | some u, some v => decide (H₁.Adj u v)
          | _, _ => false) = maskAdj fullM (va a) (va c)
        rw [hfull_adj (va a) (va c) (hva_lt a ham) (hva_lt c hp2m),
          hva_map a ham, hva_map c hp2m]
        cases vAt1 a <;> cases vAt1 c <;> simp [φ.map_rel_iff]
      -- Equality of `encodeBits` from pointwise agreement on `< ebits`:
      clear * - hbits
      have henc : ∀ (n : Nat) (f g : Nat → Bool), (∀ i < n, f i = g i) →
          encodeBits f n = encodeBits g n := by
        intro n f g hfg
        induction n with
        | zero => rfl
        | succ n ih =>
          unfold encodeBits
          rw [ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi)), hfg n (Nat.lt_succ_self n)]
      exact henc ebits _ _ hbits
    rw [hext_eq]
    unfold TypeSOSCert.valid at hT
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hT
    rcases hT with ⟨⟨⟨⟨_, hpet⟩, _⟩, _⟩, _⟩
    exact ((hpet ext2 (encodeBits_lt _ _)).2 ps hps_mem).symm
  · have hS' : ¬ ((S.map φ.toEquiv.toEmbedding).card = T.s) := by rw [hcard]; exact hS
    rw [dif_neg hS', dif_neg hS]

/-- Mathematical all-injections flag quadratic contribution of type `T` on `H₀ : SimpleGraph (Fin 8)`. -/
noncomputable def graphTypeTerm (bulkScale : Nat) (T : TypeSOSCert)
    (H₀ : SimpleGraph (Fin 8)) : Int :=
  open Classical in
  ∑ θ ∈ (Finset.univ : Finset (Fin T.k → Fin 8)).filter (isRootEmbed T H₀),
    let rem : Finset (Fin 8) := Finset.univ \ Finset.image θ Finset.univ
    ∑ S₁ ∈ Finset.powersetCard T.s rem,
      T.evalQ bulkScale (graphFlagIdx T H₀ θ S₁) (graphFlagIdx T H₀ θ (rem \ S₁))

theorem evalQ_symm (T : TypeSOSCert) (bulkScale a b : Nat) :
    T.evalQ bulkScale a b = T.evalQ bulkScale b a := by
  unfold TypeSOSCert.evalQ
  rw [symQ_symm]
  congr 1
  unfold evalPivots
  induction T.pivots with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldr_cons]
    rw [ih]
    ring

/-- Graph isomorphisms on `Fin 8` preserve `graphTypeTerm`. -/
theorem graphTypeTerm_of_iso {C : Canon8Cert} {T : TypeSOSCert}
    (hC : C.valid = true) (hT : T.valid C = true) (bulkScale : Nat)
    {H₁ H₂ : SimpleGraph (Fin 8)} (φ : H₁ ≃g H₂) :
    graphTypeTerm bulkScale T H₁ = graphTypeTerm bulkScale T H₂ := by
  classical
  unfold graphTypeTerm
  refine Finset.sum_bij (fun θ _ => φ.toEquiv ∘ θ) ?_ ?_ ?_ ?_
  · intro θ hθ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ ⊢
    refine ⟨φ.toEquiv.injective.comp hθ.1, fun i j => ?_⟩
    exact φ.map_rel_iff.trans (hθ.2 i j)
  · intro θ₁ _ θ₂ _ heq
    funext i
    exact φ.toEquiv.injective (congrFun heq i)
  · intro θ₂ hθ₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ₂
    refine ⟨φ.toEquiv.symm ∘ θ₂, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨φ.toEquiv.symm.injective.comp hθ₂.1, fun i j => ?_⟩
      have hiff : H₂.Adj (φ.toEquiv (φ.toEquiv.symm (θ₂ i))) (φ.toEquiv (φ.toEquiv.symm (θ₂ j))) ↔
          H₁.Adj (φ.toEquiv.symm (θ₂ i)) (φ.toEquiv.symm (θ₂ j)) := φ.map_rel_iff
      simp only [Equiv.apply_symm_apply] at hiff
      exact hiff.symm.trans (hθ₂.2 i j)
    · funext i
      exact φ.toEquiv.apply_symm_apply (θ₂ i)
  · intro θ hθ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
    let rem₁ : Finset (Fin 8) := Finset.univ \ Finset.image θ Finset.univ
    let rem₂ : Finset (Fin 8) := Finset.univ \ Finset.image (φ.toEquiv ∘ θ) Finset.univ
    have hrem_map : rem₁.map φ.toEquiv.toEmbedding = rem₂ := by
      ext y
      simp only [rem₁, rem₂, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_image, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rintro ⟨i, hi⟩
        exact hx ⟨i, φ.toEquiv.injective hi⟩
      · intro hy
        refine ⟨φ.toEquiv.symm y, ?_, by simp⟩
        rintro ⟨i, hi⟩
        apply hy
        refine ⟨i, ?_⟩
        change φ.toEquiv (θ i) = y
        rw [hi]; simp
    refine Finset.sum_bij (fun S₁ _ => S₁.map φ.toEquiv.toEmbedding) ?_ ?_ ?_ ?_
    · intro S₁ hS₁
      rw [Finset.mem_powersetCard] at hS₁ ⊢
      refine ⟨?_, by rw [Finset.card_map]; exact hS₁.2⟩
      change S₁.map φ.toEquiv.toEmbedding ⊆ rem₂
      rw [← hrem_map]
      exact Finset.map_subset_map.mpr hS₁.1
    · intro S₁ _ S₂ _ heq
      exact Finset.map_injective φ.toEquiv.toEmbedding heq
    · intro T₂ hT₂
      rw [Finset.mem_powersetCard] at hT₂
      let S₁ := T₂.map φ.toEquiv.symm.toEmbedding
      have hmap : S₁.map φ.toEquiv.toEmbedding = T₂ := by
        ext y; simp [S₁]
      refine ⟨S₁, ?_, hmap⟩
      rw [Finset.mem_powersetCard]
      refine ⟨?_, by dsimp [S₁]; rw [Finset.card_map]; exact hT₂.2⟩
      intro x hx
      have hx' : φ.toEquiv x ∈ T₂ := by
        dsimp [S₁] at hx
        obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp hx
        change φ.toEquiv.symm y = x at heq
        rw [← heq]; simp [hy]
      have hmem2 : φ.toEquiv x ∈ rem₂ := hT₂.1 hx'
      rw [← hrem_map] at hmem2
      obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp hmem2
      have hzx' : z = x := φ.toEquiv.injective hzx
      rwa [← hzx']
    · intro S₁ hS₁
      have hsdiff : (rem₁ \ S₁).map φ.toEquiv.toEmbedding = rem₂ \ S₁.map φ.toEquiv.toEmbedding := by
        rw [← hrem_map, Finset.map_sdiff]
      change T.evalQ bulkScale (graphFlagIdx T H₁ θ S₁) (graphFlagIdx T H₁ θ (rem₁ \ S₁)) =
        T.evalQ bulkScale (graphFlagIdx T H₂ (φ.toEquiv ∘ θ) (S₁.map φ.toEquiv.toEmbedding))
          (graphFlagIdx T H₂ (φ.toEquiv ∘ θ) (rem₂ \ S₁.map φ.toEquiv.toEmbedding))
      rw [← hsdiff, graphFlagIdx_of_iso hC hT φ hθ S₁, graphFlagIdx_of_iso hC hT φ hθ (rem₁ \ S₁)]

/-! ### Sublist Combinatorics and Half-Split Symmetry on `Fin 8` -/

theorem mem_sublistsOfLen_iff :
    ∀ (c : Nat) (xs L : List Nat), L ∈ sublistsOfLen c xs ↔ L.Sublist xs ∧ L.length = c
  | 0, xs, L => by
    simp only [sublistsOfLen, List.mem_singleton]
    exact ⟨fun h => ⟨h ▸ List.nil_sublist xs, by simp [h]⟩,
           fun ⟨_, hl⟩ => List.eq_nil_of_length_eq_zero hl⟩
  | c + 1, [], L => by
    simp only [sublistsOfLen, List.not_mem_nil, List.sublist_nil, false_iff, not_and]
    rintro rfl; simp
  | c + 1, x :: xs, L => by
    simp only [sublistsOfLen, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨A, hA, rfl⟩ | hR)
      · obtain ⟨hsub, hlen⟩ := (mem_sublistsOfLen_iff c xs A).mp hA
        exact ⟨List.Sublist.cons_cons x hsub, by simp [hlen]⟩
      · obtain ⟨hsub, hlen⟩ := (mem_sublistsOfLen_iff (c + 1) xs L).mp hR
        exact ⟨List.Sublist.cons x hsub, hlen⟩
    · rintro ⟨hsub, hlen⟩
      cases hsub with
      | cons _ hsub' =>
        right
        exact (mem_sublistsOfLen_iff (c + 1) xs L).mpr ⟨hsub', hlen⟩
      | @cons_cons A _ _ hsub' =>
        left
        exact ⟨A, (mem_sublistsOfLen_iff c xs A).mpr ⟨hsub', by simpa using hlen⟩, rfl⟩

theorem nodup_sublistsOfLen :
    ∀ (c : Nat) {xs : List Nat}, xs.Nodup → (sublistsOfLen c xs).Nodup
  | 0, _, _ => by simp [sublistsOfLen]
  | _ + 1, [], _ => by simp [sublistsOfLen]
  | c + 1, x :: xs, hnd => by
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    simp only [sublistsOfLen]
    rw [List.nodup_append]
    refine ⟨(nodup_sublistsOfLen c hnd_xs).map (fun a b h => by simpa using h),
            nodup_sublistsOfLen (c + 1) hnd_xs, ?_⟩
    intro L₁ hL₁ L₂ hL₂ heq
    subst heq
    obtain ⟨A, _, rfl⟩ := List.mem_map.mp hL₁
    obtain ⟨hsub₂, _⟩ := (mem_sublistsOfLen_iff (c + 1) xs (x :: A)).mp hL₂
    exact hx_not (hsub₂.subset List.mem_cons_self)

theorem sublist_of_pairwise_lt :
    ∀ {xs L : List Nat}, xs.Pairwise (· < ·) → L.Pairwise (· < ·) → (∀ z ∈ L, z ∈ xs) → L.Sublist xs
  | _, [], _, _, _ => List.nil_sublist _
  | [], y :: _, _, _, hmem => by simpa using hmem y List.mem_cons_self
  | x :: xs, y :: ys, hpx, hpy, hmem => by
    obtain ⟨hx_lt, hpx_tail⟩ := List.pairwise_cons.mp hpx
    obtain ⟨hy_lt, hpy_tail⟩ := List.pairwise_cons.mp hpy
    rcases List.mem_cons.mp (hmem y List.mem_cons_self) with rfl | hy_xs
    · refine List.Sublist.cons_cons _ (sublist_of_pairwise_lt hpx_tail hpy_tail (fun z hz => ?_))
      rcases List.mem_cons.mp (hmem z (List.mem_cons_of_mem _ hz)) with rfl | hz_xs
      · exact False.elim (Nat.lt_irrefl z (hy_lt z hz))
      · exact hz_xs
    · refine List.Sublist.cons x (sublist_of_pairwise_lt hpx_tail hpy (fun z hz => ?_))
      rcases List.mem_cons.mp (hmem z hz) with rfl | hz_xs
      · have hxy := hx_lt _ hy_xs
        rcases List.mem_cons.mp hz with rfl | hz_ys
        · exact False.elim (Nat.lt_irrefl _ hxy)
        · exact False.elim (Nat.lt_asymm hxy (hy_lt z hz_ys))
      · exact hz_xs

private lemma filter_not_contains_sublist :
    ∀ (xs A : List Nat), xs.Nodup → A.Sublist xs →
      let B := xs.filter (fun v => !(A.contains v))
      B.Sublist xs ∧ B.length = xs.length - A.length ∧
      xs.filter (fun v => !(B.contains v)) = A
  | [], A, _, hsub => by
    have hA : A = [] := List.eq_nil_of_sublist_nil hsub
    subst hA; simp
  | x :: xs, A, hnd, hsub => by
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    cases hsub with
    | cons _ hsub' =>
      obtain ⟨ih_sub, ih_len, ih_inv⟩ := filter_not_contains_sublist xs A hnd_xs hsub'
      have hx_not_A : A.contains x = false := by
        rw [List.contains_eq_mem, decide_eq_false_iff_not]
        exact fun h => hx_not (hsub'.subset h)
      have hA_le : A.length ≤ xs.length := hsub'.length_le
      have hB_eq : (x :: xs).filter (fun v => !(A.contains v)) =
          x :: xs.filter (fun v => !(A.contains v)) :=
        List.filter_cons_of_pos (by rw [hx_not_A]; decide)
      refine ⟨?_, ?_, ?_⟩
      · rw [hB_eq]; exact List.Sublist.cons_cons x ih_sub
      · rw [hB_eq, List.length_cons, List.length_cons, ih_len]; omega
      · rw [hB_eq]
        have hx_in_B : ((x :: xs.filter (fun v => !(A.contains v))).contains x) = true := by
          simp
        rw [List.filter_cons_of_neg (by simp [hx_in_B])]
        have h_tail : xs.filter (fun v => !((x :: xs.filter (fun u => !(A.contains u))).contains v)) =
            xs.filter (fun v => !((xs.filter (fun u => !(A.contains u))).contains v)) := by
          refine List.filter_congr (fun v hv => ?_)
          have hvx : v ≠ x := fun h => hx_not (h ▸ hv)
          simp [List.contains_eq_mem, hvx]
        rw [h_tail, ih_inv]
    | @cons_cons A' _ _ hsub' =>
      obtain ⟨ih_sub, ih_len, ih_inv⟩ := filter_not_contains_sublist xs A' hnd_xs hsub'
      have hx_in_A : ((x :: A').contains x) = true := by simp
      have hB_eq : (x :: xs).filter (fun v => !((x :: A').contains v)) =
          xs.filter (fun v => !(A'.contains v)) := by
        rw [List.filter_cons_of_neg (by simp [hx_in_A])]
        refine List.filter_congr (fun v hv => ?_)
        have hvx : v ≠ x := fun h => hx_not (h ▸ hv)
        simp [List.contains_eq_mem, hvx]
      refine ⟨?_, ?_, ?_⟩
      · rw [hB_eq]; exact List.Sublist.cons x ih_sub
      · rw [hB_eq, List.length_cons, List.length_cons, Nat.succ_sub_succ_eq_sub, ih_len]
      · rw [hB_eq]
        have hx_not_B : (xs.filter (fun v => !(A'.contains v))).contains x = false := by
          rw [List.contains_eq_mem, decide_eq_false_iff_not]
          exact fun h => hx_not (ih_sub.subset h)
        rw [List.filter_cons_of_pos (by rw [hx_not_B]; decide), ih_inv]

/-- **Half-Split Symmetry Factor of `2`**: for `rem = r0 :: remTail` of length `2 * s` (`1 ≤ s`,
`rem.Nodup`) and any symmetric `F : List Nat → List Nat → Int`, summing `F S₁ (rem \ S₁)` over
`S₁ ∈ sublistsOfLen s rem` equals `2 *` the sum over `A ∈ sublistsOfLen (s - 1) remTail`. -/
theorem sum_sublistsOfLen_halfSplits {r0 : Nat} {remTail : List Nat} {s : Nat}
    (hs : 1 ≤ s) (hnd : (r0 :: remTail).Nodup) (hlen : (r0 :: remTail).length = 2 * s)
    (F : List Nat → List Nat → Int) (hsym : ∀ X Y, F X Y = F Y X) :
    ((sublistsOfLen s (r0 :: remTail)).map (fun S₁ =>
      F S₁ ((r0 :: remTail).filter (fun v => !(S₁.contains v))))).sum =
    ((sublistsOfLen (s - 1) remTail).map (fun A =>
      2 * F (r0 :: A) (remTail.filter (fun v => !(A.contains v))))).sum := by
  obtain ⟨hr0_not, hnd_tail⟩ := List.nodup_cons.mp hnd
  have htail_len : remTail.length = 2 * s - 1 := by
    simp only [List.length_cons] at hlen; omega
  rcases Nat.exists_eq_add_of_le hs with ⟨k, rfl⟩
  have hk_eq : 1 + k = k + 1 := Nat.add_comm 1 k
  have hk_sub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hk_eq, hk_sub]
  simp only [sublistsOfLen, List.map_append, List.sum_append, List.map_map, Function.comp_def]
  have hleft :
      ((sublistsOfLen k remTail).map (fun A =>
        F (r0 :: A) ((r0 :: remTail).filter (fun v => !((r0 :: A).contains v))))) =
      (sublistsOfLen k remTail).map (fun A =>
        F (r0 :: A) (remTail.filter (fun v => !(A.contains v)))) := by
    refine List.map_congr_left (fun A _ => ?_)
    have hfilt : (r0 :: remTail).filter (fun v => !((r0 :: A).contains v)) =
        remTail.filter (fun v => !(A.contains v)) := by
      rw [List.filter_cons_of_neg (by simp)]
      refine List.filter_congr (fun v hv => ?_)
      have hne : v ≠ r0 := fun h => hr0_not (h ▸ hv)
      simp [List.contains_eq_mem, hne]
    rw [hfilt]
  rw [hleft]
  -- Show the right sum over `B ∈ sublistsOfLen (k + 1) remTail` equals the left sum via `A ↦ remTail \ A`!
  let comp (X : List Nat) : List Nat := remTail.filter (fun v => !(X.contains v))
  have hcomp_bij :
      ((sublistsOfLen (k + 1) remTail).map (fun B =>
        F B ((r0 :: remTail).filter (fun v => !(B.contains v))))).sum =
      ((sublistsOfLen k remTail).map (fun A =>
        F (r0 :: A) (comp A))).sum := by
    -- Show `(sublistsOfLen k remTail).map comp` is a permutation of `sublistsOfLen (k + 1) remTail`!
    have hperm : ((sublistsOfLen k remTail).map comp).Perm (sublistsOfLen (k + 1) remTail) := by
      have hnd1 : ((sublistsOfLen k remTail).map comp).Nodup := by
        refine (nodup_sublistsOfLen k hnd_tail).map_on (fun A₁ hA₁ A₂ hA₂ heq => ?_)
        obtain ⟨hs1, _⟩ := (mem_sublistsOfLen_iff k remTail A₁).mp hA₁
        obtain ⟨hs2, _⟩ := (mem_sublistsOfLen_iff k remTail A₂).mp hA₂
        have i1 := (filter_not_contains_sublist remTail A₁ hnd_tail hs1).2.2
        have i2 := (filter_not_contains_sublist remTail A₂ hnd_tail hs2).2.2
        dsimp [comp] at heq
        rw [← i1, heq, i2]
      have hnd2 : (sublistsOfLen (k + 1) remTail).Nodup := nodup_sublistsOfLen (k + 1) hnd_tail
      refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr (fun B => ?_)
      rw [List.mem_map]
      constructor
      · rintro ⟨A, hA, rfl⟩
        obtain ⟨hsubA, hlenA⟩ := (mem_sublistsOfLen_iff k remTail A).mp hA
        obtain ⟨hsubB, hlenB, _⟩ := filter_not_contains_sublist remTail A hnd_tail hsubA
        rw [mem_sublistsOfLen_iff]
        exact ⟨hsubB, by dsimp [comp]; omega⟩
      · intro hB
        obtain ⟨hsubB, hlenB⟩ := (mem_sublistsOfLen_iff (k + 1) remTail B).mp hB
        obtain ⟨hsubA, hlenA, hinv⟩ := filter_not_contains_sublist remTail B hnd_tail hsubB
        refine ⟨comp B, ?_, hinv⟩
        rw [mem_sublistsOfLen_iff]
        exact ⟨hsubA, by dsimp [comp]; omega⟩
    have hsum_perm :
        ((sublistsOfLen (k + 1) remTail).map (fun B =>
          F B ((r0 :: remTail).filter (fun v => !(B.contains v))))).sum =
        (((sublistsOfLen k remTail).map comp).map (fun B =>
          F B ((r0 :: remTail).filter (fun v => !(B.contains v))))).sum :=
      (hperm.map _).sum_eq.symm
    rw [hsum_perm, List.map_map]
    refine congrArg List.sum (List.map_congr_left (fun A hA => ?_))
    obtain ⟨hsubA, _⟩ := (mem_sublistsOfLen_iff k remTail A).mp hA
    obtain ⟨hsubB, _, hinv⟩ := filter_not_contains_sublist remTail A hnd_tail hsubA
    have hr0_not_B : (comp A).contains r0 = false := by
      rw [List.contains_eq_mem, decide_eq_false_iff_not]
      exact fun h => hr0_not (hsubB.subset h)
    have hfiltB : (r0 :: remTail).filter (fun v => !((comp A).contains v)) = r0 :: A := by
      rw [List.filter_cons_of_pos (by rw [hr0_not_B]; decide), hinv]
    dsimp only [Function.comp]
    rw [hfiltB, hsym (comp A) (r0 :: A)]
  rw [hcomp_bij]
  clear * -
  induction (sublistsOfLen k remTail) with
  | nil => simp
  | cons A rest ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    linarith

/-! ### Fast `127`-Subset Evaluator Equals Mathematical All-Injections Flag Sum -/

def listToFinset8 (L : List Nat) : Finset (Fin 8) :=
  (Finset.univ : Finset (Fin 8)).filter (fun v => L.contains v.val)

private lemma mem_listToFinset8 {L : List Nat} {v : Fin 8} :
    v ∈ listToFinset8 L ↔ v.val ∈ L := by
  simp [listToFinset8, List.contains_eq_mem]

private lemma listToFinset8_range8 : listToFinset8 (List.range 8) = Finset.univ := by
  ext v
  simp [mem_listToFinset8, v.isLt]

private lemma listToFinset8_filter_not_contains (xs R : List Nat) :
    listToFinset8 (xs.filter (fun u => !(R.contains u))) = listToFinset8 xs \ listToFinset8 R := by
  ext v
  simp [mem_listToFinset8, List.contains_eq_mem]

private lemma sortedList8_card_and_orderEmb {L : List Nat}
    (hpw : L.Pairwise (· < ·)) (hlt : ∀ x ∈ L, x < 8) :
    (listToFinset8 L).card = L.length ∧
    ∀ (hL : (listToFinset8 L).card = L.length) (i : Fin L.length),
      ((listToFinset8 L).orderEmbOfFin hL i).val = L.getD i.val 0 := by
  let f : Fin L.length ↪o Fin 8 :=
    OrderEmbedding.ofStrictMono
      (fun i => ⟨L[i.val]'i.isLt, hlt _ (List.getElem_mem i.isLt)⟩)
      (fun i j hij => (List.pairwise_iff_getElem.mp hpw) i.val j.val i.isLt j.isLt hij)
  have himg : Finset.univ.map f.toEmbedding = listToFinset8 L := by
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_listToFinset8,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨i, rfl⟩
      exact List.getElem_mem i.isLt
    · intro hv
      obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hv
      refine ⟨⟨idx, hidx⟩, Fin.ext ?_⟩
      dsimp [f]
      exact hval
  have hcard : (listToFinset8 L).card = L.length := by
    rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard, fun hL i => ?_⟩
  have heq_fn : ⇑f = ⇑((listToFinset8 L).orderEmbOfFin hL) := by
    refine Finset.orderEmbOfFin_unique hL (fun j => ?_) (OrderEmbedding.strictMono f)
    rw [← himg]
    exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hfv : (f i).val = L[i.val]'i.isLt := rfl
  rw [← congrFun heq_fn i, hfv]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]

private lemma sublistsOfLen_toFinset_perm (c : Nat) {xs : List Nat}
    (hpw : xs.Pairwise (· < ·)) (hlt : ∀ x ∈ xs, x < 8) :
    ((sublistsOfLen c xs).map listToFinset8).Nodup ∧
    ∀ S : Finset (Fin 8),
      S ∈ (sublistsOfLen c xs).map listToFinset8 ↔ S ∈ Finset.powersetCard c (listToFinset8 xs) := by
  have hnd_xs : xs.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hnd_sub : (sublistsOfLen c xs).Nodup := nodup_sublistsOfLen c hnd_xs
  have hspec : ∀ L ∈ sublistsOfLen c xs,
      L.Pairwise (· < ·) ∧ L.length = c ∧ ∀ x ∈ L, x ∈ xs := by
    intro L hL
    obtain ⟨hsub, hlen⟩ := (mem_sublistsOfLen_iff c xs L).mp hL
    exact ⟨hpw.sublist hsub, hlen, fun x hx => hsub.subset hx⟩
  refine ⟨?_, fun S => ?_⟩
  · refine hnd_sub.map_on (fun L₁ hL₁ L₂ hL₂ heq => ?_)
    obtain ⟨hp1, _, hm1⟩ := hspec L₁ hL₁
    obtain ⟨hp2, _, hm2⟩ := hspec L₂ hL₂
    have hsub12 : L₁.Sublist L₂ := by
      refine sublist_of_pairwise_lt hp2 hp1 (fun z hz => ?_)
      have hlt_z : z < 8 := hlt z (hm1 z hz)
      have hv : (⟨z, hlt_z⟩ : Fin 8) ∈ listToFinset8 L₁ := mem_listToFinset8.mpr hz
      rw [heq] at hv
      exact mem_listToFinset8.mp hv
    have hsub21 : L₂.Sublist L₁ := by
      refine sublist_of_pairwise_lt hp1 hp2 (fun z hz => ?_)
      have hlt_z : z < 8 := hlt z (hm2 z hz)
      have hv : (⟨z, hlt_z⟩ : Fin 8) ∈ listToFinset8 L₂ := mem_listToFinset8.mpr hz
      rw [← heq] at hv
      exact mem_listToFinset8.mp hv
    exact List.Sublist.antisymm hsub12 hsub21
  · rw [List.mem_map, Finset.mem_powersetCard]
    constructor
    · rintro ⟨L, hL, rfl⟩
      obtain ⟨hpL, hlenL, hmL⟩ := hspec L hL
      have hcardL := (sortedList8_card_and_orderEmb hpL (fun x hx => hlt x (hmL x hx))).1
      refine ⟨fun v hv => mem_listToFinset8.mpr (hmL v.val (mem_listToFinset8.mp hv)),
              hcardL.trans hlenL⟩
    · rintro ⟨hsubS, hcardS⟩
      let emb := S.orderEmbOfFin hcardS
      let L : List Nat := List.ofFn (fun i : Fin c => (emb i).val)
      have hlenL : L.length = c := List.length_ofFn
      have hpL : L.Pairwise (· < ·) := by
        rw [List.pairwise_ofFn]
        intro i j hij
        exact emb.strictMono hij
      have hmL : ∀ x ∈ L, x ∈ xs := by
        intro x hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact mem_listToFinset8.mp (hsubS (Finset.orderEmbOfFin_mem S hcardS i))
      have hsubL : L.Sublist xs := sublist_of_pairwise_lt hpw hpL hmL
      refine ⟨L, (mem_sublistsOfLen_iff c xs L).mpr ⟨hsubL, hlenL⟩, ?_⟩
      ext v
      rw [mem_listToFinset8]
      dsimp [L]
      rw [List.mem_ofFn]
      constructor
      · rintro ⟨i, hi⟩
        have hv : emb i = v := Fin.ext hi
        rw [← hv]
        exact Finset.orderEmbOfFin_mem S hcardS i
      · intro hv
        have hrng : v ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr hv
        obtain ⟨i, rfl⟩ := hrng
        exact ⟨i, rfl⟩

/-- Canonical table uniqueness: if `gTab[0] < ... < gTab[cnt - 1]` and each `gTab[i]` is minimal
under `permuteMask k _ p` across `p ∈ allPermCodes k`, then `maskGraph k (gTab[i]) ≃g maskGraph k (gTab[j])`
implies `i = j`. -/
private lemma canonTable_unique_of_iso {k cnt : Nat} (hk : k ≤ 7) {gTab : PTree Nat}
    (hmono : ∀ i, i + 1 < cnt → gTab.lookup 0 i < gTab.lookup 0 (i + 1))
    (hmin : ∀ i < cnt, ∀ p ∈ allPermCodes k, gTab.lookup 0 i ≤ permuteMask k (gTab.lookup 0 i) p)
    (hbound : ∀ i < cnt, gTab.lookup 0 i < 2 ^ (k * (k - 1) / 2))
    {i j : Nat} (hi : i < cnt) (hj : j < cnt)
    (hiso : Nonempty (maskGraph k (gTab.lookup 0 i) ≃g maskGraph k (gTab.lookup 0 j))) :
    i = j := by
  rcases hiso with ⟨φ⟩
  -- For any `a, b < cnt` and `ψ : maskGraph k (gTab[a]) ≃g maskGraph k (gTab[b])`,
  -- `gTab[a] = permuteMask k (gTab[b]) (codeOfPerm ψ.toEquiv)`, so `gTab[b] ≤ gTab[a]`!
  have hle_of_iso : ∀ {a b : Nat}, a < cnt → b < cnt →
      (maskGraph k (gTab.lookup 0 a) ≃g maskGraph k (gTab.lookup 0 b)) →
      gTab.lookup 0 b ≤ gTab.lookup 0 a := by
    intro a b ha hb ψ
    let p := codeOfPerm ψ.toEquiv
    have hp_mem : p ∈ allPermCodes k := codeOfPerm_mem_allPermCodes ψ.toEquiv
    have hp_dig : ∀ x : Fin k, permDigit p x.val = (ψ.toEquiv x).val := permDigit_codeOfPerm hk ψ.toEquiv
    have heq_mask : permuteMask k (gTab.lookup 0 b) p = gTab.lookup 0 a := by
      -- Both are `< 2 ^ (k * (k - 1) / 2)` and agree on every bit `< k * (k - 1) / 2`!
      let B := k * (k - 1) / 2
      have hltL : permuteMask k (gTab.lookup 0 b) p < 2 ^ B := encodeBits_lt _ B
      have hltR : gTab.lookup 0 a < 2 ^ B := hbound a ha
      -- Two naturals `< 2 ^ B` with identical `maskHasBit` for all `idx < B` are equal!
      have hbits_eq : ∀ (n x y : Nat), x < 2 ^ n → y < 2 ^ n →
          (∀ idx < n, maskHasBit x idx = maskHasBit y idx) → x = y := by
        intro n
        induction n with
        | zero => intro x y hx hy _; simp at hx hy; omega
        | succ n ih =>
          intro x y hx hy hbit
          have hx_div : x / 2 < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
          have hy_div : y / 2 < 2 ^ n := by rw [Nat.pow_succ] at hy; omega
          have h0 : x % 2 = y % 2 := by
            have hb0 := hbit 0 (Nat.zero_lt_succ n)
            unfold maskHasBit at hb0
            simp only [Nat.pow_zero, Nat.div_one, beq_iff_eq] at hb0
            by_cases hx1 : x % 2 = 1 <;> by_cases hy1 : y % 2 = 1 <;> simp_all <;> omega
          have hrest : x / 2 = y / 2 := by
            refine ih (x / 2) (y / 2) hx_div hy_div (fun idx hidx => ?_)
            have hbi := hbit (idx + 1) (Nat.succ_lt_succ hidx)
            unfold maskHasBit at hbi ⊢
            have hdiv2 : ∀ z : Nat, z / 2 ^ (idx + 1) = z / 2 / 2 ^ idx := fun z => by
              rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
            rw [hdiv2 x, hdiv2 y] at hbi
            exact hbi
          omega
      refine hbits_eq B _ _ hltL hltR (fun idx hidx => ?_)
      unfold permuteMask pullbackMask
      rw [maskHasBit_encodeBits _ B idx hidx]
      obtain ⟨h12, h2k⟩ := decodePair_lt_of_lt hidx
      set u := (decodePair idx).1
      set v := (decodePair idx).2
      have huk : u < k := Nat.lt_trans h12 h2k
      have hu_ne_v : u ≠ v := Nat.ne_of_lt h12
      have hidx_eq : v * (v - 1) / 2 + u = idx := by
        -- Notice `decodePair (v * (v - 1) / 2 + u) = (u, v) = decodePair idx`, and `decodePair`
        -- is injective! Even simpler: prove `v * (v - 1) / 2 + u = idx` directly!
        have hinv : ∀ (bit cur : Nat), 1 ≤ cur →
            (decodePairAux bit cur).2 * ((decodePairAux bit cur).2 - 1) / 2 + (decodePairAux bit cur).1 =
              cur * (cur - 1) / 2 + bit := by
          intro bit
          induction bit using Nat.strongRecOn with
          | ind bit ih_b =>
            intro cur hcur
            rw [decodePairAux]
            rw [dif_neg (by omega : cur ≠ 0)]
            by_cases hlt_bc : bit < cur
            · rw [if_pos hlt_bc]
            · rw [if_neg hlt_bc]
              rw [ih_b (bit - cur) (by omega) (cur + 1) (by omega)]
              simp only [Nat.add_sub_cancel]
              rw [tri_succ_eq hcur]
              omega
        simpa [u, v, decodePair] using hinv idx 1 (by omega)
      have hadj_iff := ψ.map_rel_iff (a := (⟨u, huk⟩ : Fin k)) (b := (⟨v, h2k⟩ : Fin k))
      have hdig_u := hp_dig ⟨u, huk⟩
      have hdig_v := hp_dig ⟨v, h2k⟩
      dsimp at hdig_u hdig_v
      rw [Bool.eq_iff_iff]
      change maskAdj (gTab.lookup 0 b) (permDigit p u) (permDigit p v) = true ↔
        maskHasBit (gTab.lookup 0 a) idx = true
      rw [hdig_u, hdig_v]
      change (maskGraph k (gTab.lookup 0 b)).Adj (ψ ⟨u, huk⟩) (ψ ⟨v, h2k⟩) ↔ _
      rw [hadj_iff]
      change maskAdj (gTab.lookup 0 a) u v = true ↔ _
      unfold maskAdj
      rw [beq_false_of_ne hu_ne_v, Bool.not_false, Bool.true_and, pairBitIdx_of_lt h12, hidx_eq]
    have hmin_b := hmin b hb p hp_mem
    omega
  have h1 := hle_of_iso hi hj φ
  have h2 := hle_of_iso hj hi φ.symm
  have heq_val : gTab.lookup 0 i = gTab.lookup 0 j := Nat.le_antisymm h2 h1
  -- Strict monotonicity `hmono` gives `a < b < cnt → gTab[a] < gTab[b]`!
  have hstrict : ∀ a b, a < b → b < cnt → gTab.lookup 0 a < gTab.lookup 0 b := by
    intro a b hab hbc
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | rfl
      · exact Nat.lt_trans (ih hlt (Nat.lt_of_succ_lt hbc)) (hmono b hbc)
      · exact hmono a hbc
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim (Nat.ne_of_lt (hstrict i j hij hj) heq_val)
  · rfl
  · exact False.elim (Nat.ne_of_lt (hstrict j i hji hi) heq_val.symm)

private lemma foldr_add_eq_map_sum {α : Type*} (f : α → Int) :
    ∀ xs : List α, xs.foldr (fun x acc => f x + acc) 0 = (xs.map f).sum
  | [] => rfl
  | _ :: xs => by simp [foldr_add_eq_map_sum f xs]

private lemma map_mul_sum {α : Type*} (c : Int) (f : α → Int) :
    ∀ xs : List α, (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum
  | [] => by simp
  | x :: xs => by simp [map_mul_sum c f xs]; ring

private lemma map_add_sum {α : Type*} (f g : α → Int) :
    ∀ xs : List α, (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum
  | [] => by simp
  | x :: xs => by simp [map_add_sum f g xs]; ring

private lemma sum_map_comm {α β : Type*} (xs : List α) (ys : List β) (f : α → β → Int) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    have h0 : (ys.map (fun _ => (0 : Int))).sum = 0 := by
      induction ys with | nil => rfl | cons _ tl ih => simp [ih]
    simpa using h0.symm
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← map_add_sum]

theorem evalTypeFromPairs_append (bulkScale : Nat) (T : TypeSOSCert)
    (p1 p2 : List (Nat × Nat)) :
    evalTypeFromPairs bulkScale T (p1 ++ p2) =
      evalTypeFromPairs bulkScale T p1 + evalTypeFromPairs bulkScale T p2 := by
  unfold evalTypeFromPairs
  simp only [List.map_append, List.sum_append]
  have hpiv :
      (T.pivots.map (fun p =>
        (p.1 : Int) *
          ((p1.map (fun ab =>
            2 * (T.autPerms.map (fun ag =>
              p.2.getD (ag.2.getD ab.1 0) 0 * p.2.getD (ag.2.getD ab.2 0) 0)).sum)).sum +
           (p2.map (fun ab =>
            2 * (T.autPerms.map (fun ag =>
              p.2.getD (ag.2.getD ab.1 0) 0 * p.2.getD (ag.2.getD ab.2 0) 0)).sum)).sum))).sum =
      (T.pivots.map (fun p =>
        (p.1 : Int) *
          (p1.map (fun ab =>
            2 * (T.autPerms.map (fun ag =>
              p.2.getD (ag.2.getD ab.1 0) 0 * p.2.getD (ag.2.getD ab.2 0) 0)).sum)).sum)).sum +
      (T.pivots.map (fun p =>
        (p.1 : Int) *
          (p2.map (fun ab =>
            2 * (T.autPerms.map (fun ag =>
              p.2.getD (ag.2.getD ab.1 0) 0 * p.2.getD (ag.2.getD ab.2 0) 0)).sum)).sum)).sum := by
    rw [← map_add_sum]
    refine congrArg List.sum (List.map_congr_left (fun p _ => by ring))
  rw [hpiv]
  ring

theorem evalTypeFromPairs_flatMap {α : Type*} (bulkScale : Nat) (T : TypeSOSCert)
    (xs : List α) (f : α → List (Nat × Nat)) :
    evalTypeFromPairs bulkScale T (xs.flatMap f) =
      (xs.map (fun x => evalTypeFromPairs bulkScale T (f x))).sum := by
  induction xs with
  | nil => simp [evalTypeFromPairs]
  | cons x tl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [evalTypeFromPairs_append, ih]

theorem evalTypeFromPairs_eq {C : Canon8Cert} {T : TypeSOSCert}
    (hT : T.valid C = true) (bulkScale : Nat) (pairs : List (Nat × Nat))
    (hbound : ∀ ab ∈ pairs, ab.1 < T.nf ∧ ab.2 < T.nf) :
    evalTypeFromPairs bulkScale T pairs =
      (pairs.map (fun ab =>
        2 * (T.autPerms.map (fun ag =>
          T.evalQ bulkScale (ag.2.getD ab.1 0) (ag.2.getD ab.2 0))).sum)).sum := by
  unfold TypeSOSCert.valid at hT
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hT
  rcases hT with ⟨_, hsym_q⟩
  have hQ_sym_eq : ∀ a b, a < T.nf → b < T.nf →
      symQ T.Q_sym_bulk a b =
        (T.autPerms.map (fun ag => symQ T.Q_bulk (ag.2.getD a 0) (ag.2.getD b 0))).sum := by
    intro a b ha hb
    by_cases hab : a ≤ b
    · rw [symQ_of_le T.Q_sym_bulk hab, hsym_q b hb a (Nat.lt_succ_of_le hab), foldr_add_eq_map_sum]
    · have hba : b ≤ a := by omega
      rw [symQ_symm T.Q_sym_bulk a b, symQ_of_le T.Q_sym_bulk hba,
        hsym_q a ha b (Nat.lt_succ_of_le hba), foldr_add_eq_map_sum]
      refine congrArg List.sum (List.map_congr_left (fun ag _ => symQ_symm T.Q_bulk _ _))
  unfold evalTypeFromPairs
  have hbulk :
      (bulkScale : Int) * (pairs.map (fun ab => 2 * symQ T.Q_sym_bulk ab.1 ab.2)).sum =
      (pairs.map (fun ab =>
        2 * (T.autPerms.map (fun ag =>
          (bulkScale : Int) * symQ T.Q_bulk (ag.2.getD ab.1 0) (ag.2.getD ab.2 0))).sum)).sum := by
    rw [← map_mul_sum]
    refine congrArg List.sum (List.map_congr_left (fun ab hab => ?_))
    obtain ⟨ha, hb⟩ := hbound ab hab
    rw [hQ_sym_eq ab.1 ab.2 ha hb]
    have hc2 : (bulkScale : Int) * (2 * (T.autPerms.map (fun ag =>
          symQ T.Q_bulk (ag.2.getD ab.1 0) (ag.2.getD ab.2 0))).sum) =
        2 * ((bulkScale : Int) * (T.autPerms.map (fun ag =>
          symQ T.Q_bulk (ag.2.getD ab.1 0) (ag.2.getD ab.2 0))).sum) := by ring
    rw [hc2, ← map_mul_sum]
  have hpiv :
      (T.pivots.map (fun p =>
        (p.1 : Int) *
          (pairs.map (fun ab =>
            2 * (T.autPerms.map (fun ag =>
              p.2.getD (ag.2.getD ab.1 0) 0 * p.2.getD (ag.2.getD ab.2 0) 0)).sum)).sum)).sum =
      (pairs.map (fun ab =>
        2 * (T.autPerms.map (fun ag =>
          evalPivots T.pivots (ag.2.getD ab.1 0) (ag.2.getD ab.2 0))).sum)).sum := by
    have h1 :
        (T.pivots.map (fun p =>
          (p.1 : Int) *
            (pairs.map (fun ab =>
              2 * (T.autPerms.map (fun ag =>
                p.2.getD (ag.2.getD ab.1 0) 0 * p.2.getD (ag.2.getD ab.2 0) 0)).sum)).sum)).sum =
        (T.pivots.map (fun p =>
          (pairs.map (fun ab =>
            2 * (T.autPerms.map (fun ag =>
              (p.1 : Int) * p.2.getD (ag.2.getD ab.1 0) 0 * p.2.getD (ag.2.getD ab.2 0) 0)).sum)).sum)).sum := by
      refine congrArg List.sum (List.map_congr_left (fun p _ => ?_))
      rw [← map_mul_sum]
      refine congrArg List.sum (List.map_congr_left (fun ab _ => ?_))
      have hmul :
          (p.1 : Int) * (2 * (T.autPerms.map (fun ag =>
            p.2.getD (ag.2.getD ab.1 0) 0 * p.2.getD (ag.2.getD ab.2 0) 0)).sum) =
          2 * ((p.1 : Int) * (T.autPerms.map (fun ag =>
            p.2.getD (ag.2.getD ab.1 0) 0 * p.2.getD (ag.2.getD ab.2 0) 0)).sum) := by ring
      rw [hmul, ← map_mul_sum]
      congr 1
      refine congrArg List.sum (List.map_congr_left (fun _ _ => by ring))
    rw [h1, sum_map_comm T.pivots pairs]
    refine congrArg List.sum (List.map_congr_left (fun ab _ => ?_))
    rw [map_mul_sum, sum_map_comm T.pivots T.autPerms]
    congr 1
    refine congrArg List.sum (List.map_congr_left (fun ag _ => ?_))
    unfold evalPivots
    rw [foldr_add_eq_map_sum]
  dsimp only
  rw [hbulk, hpiv, ← map_add_sum]
  refine congrArg List.sum (List.map_congr_left (fun ab _ => ?_))
  rw [← mul_add, ← map_add_sum]
  rfl

private lemma graphFlagIdx_mask8_root_aut {C : Canon8Cert} {T : TypeSOSCert}
    (hC : C.valid = true) (hT : T.valid C = true) (hm : Nat)
    {rootFn : Nat → Nat} (hroot_lt : ∀ i < T.k, rootFn i < 8)
    (hθ₀ : isRootEmbed T (maskGraph 8 hm) (fun i : Fin T.k => ⟨rootFn i.val, hroot_lt i.val i.isLt⟩))
    {ag : Nat × List Nat} (hag : ag ∈ T.autPerms)
    (hpr_lt : ∀ i < T.k, permDigit ag.1 i < T.k)
    {S_list : List Nat} (hpw : S_list.Pairwise (· < ·)) (hlen : S_list.length = T.s)
    (hS_lt : ∀ x ∈ S_list, x < 8) :
    let θ_ag : Fin T.k → Fin 8 := fun i =>
      ⟨rootFn (permDigit ag.1 i.val), hroot_lt _ (hpr_lt i.val i.isLt)⟩
    let va (idx : Nat) : Nat := if idx < T.k then rootFn idx else S_list.getD (idx - T.k) 0
    graphFlagIdx T (maskGraph 8 hm) θ_ag (listToFinset8 S_list) =
      ag.2.getD (T.flagOfExt (extractExtDirect hm T.k T.s va)) 0 := by
  classical
  obtain ⟨htau_lt, _, _, _, _⟩ := tauMask_lt_of_valid hC hT
  obtain ⟨hcardS, hembS⟩ := sortedList8_card_and_orderEmb hpw hS_lt
  have hcard_eq : (listToFinset8 S_list).card = T.s := hcardS.trans hlen
  intro θ_ag va
  have hgidx :
      graphFlagIdx T (maskGraph 8 hm) θ_ag (listToFinset8 S_list) =
        T.flagOfExt (extractExtDirect hm T.k T.s
          (fun idx => if idx < T.k then rootFn (permDigit ag.1 idx) else S_list.getD (idx - T.k) 0)) := by
    unfold graphFlagIdx
    rw [dif_pos hcard_eq]
    apply congrArg T.flagOfExt
    unfold extractExtDirect
    have hk_le_m : T.k * (T.k - 1) / 2 ≤ (T.k + T.s) * (T.k + T.s - 1) / 2 :=
      tri_mono (Nat.le_add_right T.k T.s)
    let ebits := (T.k + T.s) * (T.k + T.s - 1) / 2 - T.k * (T.k - 1) / 2
    have henc : ∀ (n : Nat) (f g : Nat → Bool), (∀ i < n, f i = g i) →
        encodeBits f n = encodeBits g n := by
      intro n f g hfg
      induction n with
      | zero => rfl
      | succ n ih =>
        unfold encodeBits
        rw [ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi)), hfg n (Nat.lt_succ_self n)]
    refine henc ebits _ _ (fun b hb => ?_)
    have hkb : T.k * (T.k - 1) / 2 + b < (T.k + T.s) * (T.k + T.s - 1) / 2 := by omega
    obtain ⟨hp12, hp2m⟩ := decodePair_lt_of_lt hkb
    set a := (decodePair (T.k * (T.k - 1) / 2 + b)).1
    set c := (decodePair (T.k * (T.k - 1) / 2 + b)).2
    have ham : a < T.k + T.s := Nat.lt_trans hp12 hp2m
    -- Show `vAt a` has `.val = if a < T.k then rootFn (permDigit ag.1 a) else S_list.getD (a - T.k) 0`
    have hvAt : ∀ z (hz : z < T.k + T.s),
        ∃ u : Fin 8,
          (if hk : z < T.k then some (θ_ag ⟨z, hk⟩)
           else if hs : z - T.k < T.s then some ((listToFinset8 S_list).orderEmbOfFin hcard_eq ⟨z - T.k, hs⟩)
           else none) = some u ∧
          u.val = (if z < T.k then rootFn (permDigit ag.1 z) else S_list.getD (z - T.k) 0) := by
      intro z hz
      by_cases hzk : z < T.k
      · refine ⟨θ_ag ⟨z, hzk⟩, dif_pos hzk, ?_⟩
        rw [if_pos hzk]
      · have hzs : z - T.k < T.s := by omega
        refine ⟨(listToFinset8 S_list).orderEmbOfFin hcard_eq ⟨z - T.k, hzs⟩, ?_, ?_⟩
        · rw [dif_neg hzk, dif_pos hzs]
        · rw [if_neg hzk]
          have hzs_len : z - T.k < S_list.length := by omega
          have h1 := hembS hcardS ⟨z - T.k, hzs_len⟩
          have hcast : ((listToFinset8 S_list).orderEmbOfFin hcard_eq ⟨z - T.k, hzs⟩) =
              ((listToFinset8 S_list).orderEmbOfFin hcardS ⟨z - T.k, hzs_len⟩) := by
            have hgen : ∀ (k1 k2 : Nat) (_ : k1 = k2) (hc1 : (listToFinset8 S_list).card = k1)
                (hc2 : (listToFinset8 S_list).card = k2) (i1 : Fin k1) (i2 : Fin k2),
                i1.val = i2.val →
                (listToFinset8 S_list).orderEmbOfFin hc1 i1 =
                  (listToFinset8 S_list).orderEmbOfFin hc2 i2 := by
              rintro k1 _ rfl hc1 hc2 i1 i2 hval
              cases Fin.ext hval
              rfl
            exact hgen T.s S_list.length hlen.symm hcard_eq hcardS _ _ rfl
          rw [hcast, h1]
    obtain ⟨ua, hua_eq, hua_val⟩ := hvAt a ham
    obtain ⟨uc, huc_eq, huc_val⟩ := hvAt c hp2m
    dsimp only
    rw [hua_eq, huc_eq]
    dsimp only
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    change maskAdj hm ua.val uc.val = true ↔ _
    rw [hua_val, huc_val]
  rw [hgidx]
  -- Now relate `extractExtDirect` with `permuteRootExt`:
  have hperm_ext :
      extractExtDirect hm T.k T.s
        (fun idx => if idx < T.k then rootFn (permDigit ag.1 idx) else S_list.getD (idx - T.k) 0) =
      permuteRootExt T.k T.s T.tauMask (extractExtDirect hm T.k T.s va) ag.1 := by
    unfold permuteRootExt
    have hroot_adj : ∀ i j, i < T.k → j < T.k → maskAdj hm (va i) (va j) = maskAdj T.tauMask i j := by
      intro i j hi hj
      have h1 : va i = rootFn i := if_pos hi
      have h2 : va j = rootFn j := if_pos hj
      rw [h1, h2]
      have hiff := hθ₀.2 ⟨i, hi⟩ ⟨j, hj⟩
      change (maskAdj hm (rootFn i) (rootFn j) = true ↔ maskAdj T.tauMask i j = true) at hiff
      exact Bool.eq_iff_iff.mpr hiff
    unfold extractExtDirect
    let ebits := (T.k + T.s) * (T.k + T.s - 1) / 2 - T.k * (T.k - 1) / 2
    have hk_le_m : T.k * (T.k - 1) / 2 ≤ (T.k + T.s) * (T.k + T.s - 1) / 2 :=
      tri_mono (Nat.le_add_right T.k T.s)
    have henc : ∀ (n : Nat) (f g : Nat → Bool), (∀ i < n, f i = g i) →
        encodeBits f n = encodeBits g n := by
      intro n f g hfg
      induction n with
      | zero => rfl
      | succ n ih =>
        unfold encodeBits
        rw [ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi)), hfg n (Nat.lt_succ_self n)]
    refine henc ebits _ _ (fun b hb => ?_)
    have hkb : T.k * (T.k - 1) / 2 + b < (T.k + T.s) * (T.k + T.s - 1) / 2 := by omega
    obtain ⟨hp12, hp2m⟩ := decodePair_lt_of_lt hkb
    set a := (decodePair (T.k * (T.k - 1) / 2 + b)).1
    set c := (decodePair (T.k * (T.k - 1) / 2 + b)).2
    have ham : a < T.k + T.s := Nat.lt_trans hp12 hp2m
    let rva (idx : Nat) : Nat := if idx < T.k then permDigit ag.1 idx else idx
    have hrva_lt : ∀ idx < T.k + T.s, rva idx < T.k + T.s := by
      intro idx hidx; dsimp [rva]
      split_ifs with hlt
      · exact Nat.lt_of_lt_of_le (hpr_lt idx hlt) (Nat.le_add_right _ _)
      · exact hidx
    have hva_comp : ∀ idx < T.k + T.s,
        va (rva idx) = (if idx < T.k then rootFn (permDigit ag.1 idx) else S_list.getD (idx - T.k) 0) := by
      intro idx hidx; dsimp [va, rva]
      by_cases hlt : idx < T.k
      · simp only [if_pos hlt, if_pos (hpr_lt idx hlt)]
      · simp only [if_neg hlt]
    dsimp only
    have hadj_full := maskAdj_tau_add_extractExtDirect (hm := hm) (k := T.k) (s := T.s) htau_lt va hroot_adj
      (hrva_lt a ham) (hrva_lt c hp2m)
    change maskAdj hm _ _ = maskAdj (T.tauMask + extractExtDirect hm T.k T.s va * 2 ^ (T.k * (T.k - 1) / 2))
      (rva a) (rva c)
    rw [hadj_full, hva_comp a ham, hva_comp c hp2m]
  rw [hperm_ext]
  have hext_lt := extractExtDirect_lt hm T.k T.s va
  unfold TypeSOSCert.valid at hT
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hT
  rcases hT with ⟨⟨_, haut_act⟩, _⟩
  exact (haut_act ag hag).2 _ hext_lt

private lemma matchedSubset_eq_fiber {C : Canon8Cert} {T : TypeSOSCert}
    (hC : C.valid = true) (hT : T.valid C = true) (bulkScale hm : Nat)
    {R : List Nat} (hR : R ∈ sublistsOfLen T.k (List.range 8))
    {rootFn : Nat → Nat} (hroot_lt : ∀ i < T.k, rootFn i < 8)
    (hθ₀ : isRootEmbed T (maskGraph 8 hm) (fun i : Fin T.k => ⟨rootFn i.val, hroot_lt i.val i.isLt⟩))
    (himg₀ : Finset.image (fun i : Fin T.k => (⟨rootFn i.val, hroot_lt i.val i.isLt⟩ : Fin 8)) Finset.univ =
      listToFinset8 R) :
    let rem := (List.range 8).filter (fun v => !(R.contains v))
    evalTypeFromPairs bulkScale T (matchedFlagPairs hm T rootFn rem) =
      open Classical in
      ∑ θ ∈ ((Finset.univ : Finset (Fin T.k → Fin 8)).filter (isRootEmbed T (maskGraph 8 hm))).filter
        (fun θ => Finset.image θ Finset.univ = listToFinset8 R),
        let remF : Finset (Fin 8) := Finset.univ \ Finset.image θ Finset.univ
        ∑ S₁ ∈ Finset.powersetCard T.s remF,
          T.evalQ bulkScale (graphFlagIdx T (maskGraph 8 hm) θ S₁)
            (graphFlagIdx T (maskGraph 8 hm) θ (remF \ S₁)) := by
  classical
  obtain ⟨_, hk2s, hs1, hs4, _⟩ := tauMask_lt_of_valid hC hT
  have hk_le6 : T.k ≤ 6 := by omega
  let v8 := List.range 8
  have hv8_pw : v8.Pairwise (· < ·) := List.pairwise_lt_range
  have hv8_nd : v8.Nodup := List.nodup_range
  have hv8_lt : ∀ x ∈ v8, x < 8 := fun _ hx => List.mem_range.mp hx
  obtain ⟨hR_sub, hR_len⟩ := (mem_sublistsOfLen_iff T.k v8 R).mp hR
  let rem := v8.filter (fun v => !(R.contains v))
  obtain ⟨hrem_sub, hrem_len_raw, _⟩ := filter_not_contains_sublist v8 R hv8_nd hR_sub
  have hrem_len : rem.length = 2 * T.s := by
    have hv8_len : v8.length = 8 := List.length_range
    dsimp [rem] at hrem_len_raw ⊢
    omega
  have hrem_pw : rem.Pairwise (· < ·) := hv8_pw.sublist hrem_sub
  have hrem_nd : rem.Nodup := hrem_pw.imp (fun h => Nat.ne_of_lt h)
  have hrem_lt : ∀ x ∈ rem, x < 8 := fun x hx => hv8_lt x (hrem_sub.subset hx)
  have hremF_eq : listToFinset8 rem = Finset.univ \ listToFinset8 R := by
    dsimp [rem, v8]
    rw [listToFinset8_filter_not_contains, listToFinset8_range8]
  -- Extract `T.autPerms` facts from `hT`:
  have hT_copy := hT
  unfold TypeSOSCert.valid at hT_copy
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hT_copy
  rcases hT_copy with ⟨⟨⟨⟨_, hf_lt⟩, haut_fst⟩, haut_act⟩, _⟩
  let θ₀ : Fin T.k → Fin 8 := fun i => ⟨rootFn i.val, hroot_lt i.val i.isLt⟩
  -- Every `ag ∈ T.autPerms` has `checkPermIso T.k T.tauMask T.tauMask ag.1 = true`:
  have hag_iso : ∀ ag ∈ T.autPerms, checkPermIso T.k T.tauMask T.tauMask ag.1 = true := by
    intro ag hag
    have hmem : ag.1 ∈ (allPermCodes T.k).filter (fun pr => checkPermIso T.k T.tauMask T.tauMask pr) := by
      rw [← haut_fst]; exact List.mem_map_of_mem hag
    exact (List.mem_filter.mp hmem).2
  have hag_pr_lt : ∀ ag ∈ T.autPerms, ∀ i < T.k, permDigit ag.1 i < T.k := by
    intro ag hag i hi
    have hiso := hag_iso ag hag
    unfold checkPermIso at hiso
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hiso
    exact hiso.1.1 i hi
  -- Map `ag ∈ T.autPerms` to `θOf ag : Fin T.k → Fin 8`:
  let θOf (ag : Nat × List Nat) : Fin T.k → Fin 8 := fun i =>
    if h : permDigit ag.1 i.val < T.k then θ₀ ⟨permDigit ag.1 i.val, h⟩ else θ₀ i
  -- Check `matchedFlagPairs` bounds and expand `evalTypeFromPairs`:
  cases hrem_case : rem with
  | nil =>
    have : (0 : Nat) = 2 * T.s := by simpa [hrem_case] using hrem_len
    omega
  | cons r0 remTail =>
    have hpairs_lt : ∀ ab ∈ matchedFlagPairs hm T rootFn (r0 :: remTail), ab.1 < T.nf ∧ ab.2 < T.nf := by
      intro ab hab
      unfold matchedFlagPairs at hab
      obtain ⟨A, _, rfl⟩ := List.mem_map.mp hab
      exact ⟨(hf_lt _ (extractExtDirect_lt _ _ _ _)).1, (hf_lt _ (extractExtDirect_lt _ _ _ _)).1⟩
    change evalTypeFromPairs bulkScale T (matchedFlagPairs hm T rootFn rem) = _
    rw [hrem_case, evalTypeFromPairs_eq hT bulkScale _ hpairs_lt]
    unfold matchedFlagPairs
    rw [List.map_map]
    -- Use `sum_map_comm` after pulling `2 *` inside `T.autPerms.map`:
    have hpull2 :
        (((sublistsOfLen (T.s - 1) remTail).map (fun A =>
          let S1 := r0 :: A
          let S2 := remTail.filter (fun v => !(A.contains v))
          let va1 (idx : Nat) : Nat := if idx < T.k then rootFn idx else S1.getD (idx - T.k) 0
          let va2 (idx : Nat) : Nat := if idx < T.k then rootFn idx else S2.getD (idx - T.k) 0
          2 * (T.autPerms.map (fun ag =>
            T.evalQ bulkScale (ag.2.getD (T.flagOfExt (extractExtDirect hm T.k T.s va1)) 0)
              (ag.2.getD (T.flagOfExt (extractExtDirect hm T.k T.s va2)) 0))).sum)).sum) =
        (T.autPerms.map (fun ag =>
          ((sublistsOfLen (T.s - 1) remTail).map (fun A =>
            let S1 := r0 :: A
            let S2 := remTail.filter (fun v => !(A.contains v))
            let va1 (idx : Nat) : Nat := if idx < T.k then rootFn idx else S1.getD (idx - T.k) 0
            let va2 (idx : Nat) : Nat := if idx < T.k then rootFn idx else S2.getD (idx - T.k) 0
            2 * T.evalQ bulkScale (ag.2.getD (T.flagOfExt (extractExtDirect hm T.k T.s va1)) 0)
              (ag.2.getD (T.flagOfExt (extractExtDirect hm T.k T.s va2)) 0))).sum)).sum := by
      rw [← sum_map_comm]
      refine congrArg List.sum (List.map_congr_left (fun A _ => ?_))
      dsimp only
      rw [← map_mul_sum]
    rw [Function.comp_def]
    dsimp only
    rw [hpull2]
    -- For each `ag ∈ T.autPerms`, rewrite the inner sum over `A` to `∑ S₁ ∈ powersetCard T.s remF, ...`:
    have hinner_ag : ∀ ag ∈ T.autPerms,
        ((sublistsOfLen (T.s - 1) remTail).map (fun A =>
          let S1 := r0 :: A
          let S2 := remTail.filter (fun v => !(A.contains v))
          let va1 (idx : Nat) : Nat := if idx < T.k then rootFn idx else S1.getD (idx - T.k) 0
          let va2 (idx : Nat) : Nat := if idx < T.k then rootFn idx else S2.getD (idx - T.k) 0
          2 * T.evalQ bulkScale (ag.2.getD (T.flagOfExt (extractExtDirect hm T.k T.s va1)) 0)
            (ag.2.getD (T.flagOfExt (extractExtDirect hm T.k T.s va2)) 0))).sum =
        ∑ S₁ ∈ Finset.powersetCard T.s (Finset.univ \ listToFinset8 R),
          T.evalQ bulkScale (graphFlagIdx T (maskGraph 8 hm) (θOf ag) S₁)
            (graphFlagIdx T (maskGraph 8 hm) (θOf ag) ((Finset.univ \ listToFinset8 R) \ S₁)) := by
      intro ag hag
      let F_ag (S1 S2 : List Nat) : Int :=
        let va1 (idx : Nat) : Nat := if idx < T.k then rootFn idx else S1.getD (idx - T.k) 0
        let va2 (idx : Nat) : Nat := if idx < T.k then rootFn idx else S2.getD (idx - T.k) 0
        T.evalQ bulkScale (ag.2.getD (T.flagOfExt (extractExtDirect hm T.k T.s va1)) 0)
          (ag.2.getD (T.flagOfExt (extractExtDirect hm T.k T.s va2)) 0)
      have hF_sym : ∀ X Y, F_ag X Y = F_ag Y X := fun X Y => evalQ_symm T bulkScale _ _
      have hnd_r : (r0 :: remTail).Nodup := hrem_case ▸ hrem_nd
      have hlen_r : (r0 :: remTail).length = 2 * T.s := hrem_case ▸ hrem_len
      have hhalf := sum_sublistsOfLen_halfSplits hs1 hnd_r hlen_r F_ag hF_sym
      dsimp only [F_ag] at hhalf
      rw [← hhalf]
      -- Now match `(sublistsOfLen T.s (r0 :: remTail))` with `Finset.powersetCard T.s (listToFinset8 (r0 :: remTail))`!
      have hpw_r : (r0 :: remTail).Pairwise (· < ·) := hrem_case ▸ hrem_pw
      have hlt_r : ∀ x ∈ (r0 :: remTail), x < 8 := hrem_case ▸ hrem_lt
      obtain ⟨hmap_nd, hmap_iff⟩ := sublistsOfLen_toFinset_perm T.s hpw_r hlt_r
      have hremF_r : Finset.univ \ listToFinset8 R = listToFinset8 (r0 :: remTail) := by
        rw [← hrem_case, hremF_eq]
      rw [hremF_r]
      -- Convert `Finset.sum` over `powersetCard` to `List.sum` over `sublistsOfLen T.s (r0 :: remTail)`:
      let g_fn (S₁ : Finset (Fin 8)) : Int :=
        T.evalQ bulkScale (graphFlagIdx T (maskGraph 8 hm) (θOf ag) S₁)
          (graphFlagIdx T (maskGraph 8 hm) (θOf ag) (listToFinset8 (r0 :: remTail) \ S₁))
      have hperm_fin :
          ((sublistsOfLen T.s (r0 :: remTail)).map listToFinset8).Perm
            (Finset.powersetCard T.s (listToFinset8 (r0 :: remTail))).toList :=
        (List.perm_ext_iff_of_nodup hmap_nd (Finset.nodup_toList _)).mpr
          (fun S => (hmap_iff S).trans (Finset.mem_toList.symm))
      have hfin_sum :
          ∑ S₁ ∈ Finset.powersetCard T.s (listToFinset8 (r0 :: remTail)), g_fn S₁ =
          (((sublistsOfLen T.s (r0 :: remTail)).map listToFinset8).map g_fn).sum := by
        rw [← Finset.sum_map_toList]
        exact (hperm_fin.map g_fn).sum_eq.symm
      rw [hfin_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left (fun S1 hS1 => ?_))
      dsimp only [Function.comp, g_fn]
      obtain ⟨hS1_sub, hS1_len⟩ := (mem_sublistsOfLen_iff T.s (r0 :: remTail) S1).mp hS1
      let S2 := (r0 :: remTail).filter (fun v => !(S1.contains v))
      obtain ⟨hS2_sub, hS2_len_raw, _⟩ := filter_not_contains_sublist (r0 :: remTail) S1 hnd_r hS1_sub
      have hS2_len : S2.length = T.s := by rw [hS2_len_raw, hlen_r, hS1_len]; omega
      have hS1_pw : S1.Pairwise (· < ·) := hpw_r.sublist hS1_sub
      have hS2_pw : S2.Pairwise (· < ·) := hpw_r.sublist hS2_sub
      have hS1_lt : ∀ x ∈ S1, x < 8 := fun x hx => hlt_r x (hS1_sub.subset hx)
      have hS2_lt : ∀ x ∈ S2, x < 8 := fun x hx => hlt_r x (hS2_sub.subset hx)
      have hθOf_eq : θOf ag = fun i : Fin T.k =>
          ⟨rootFn (permDigit ag.1 i.val), hroot_lt _ (hag_pr_lt ag hag i.val i.isLt)⟩ := by
        funext i
        dsimp [θOf, θ₀]
        rw [dif_pos (hag_pr_lt ag hag i.val i.isLt)]
      have hsdiff_eq : listToFinset8 (r0 :: remTail) \ listToFinset8 S1 = listToFinset8 S2 :=
        (listToFinset8_filter_not_contains (r0 :: remTail) S1).symm
      rw [hsdiff_eq, hθOf_eq,
        graphFlagIdx_mask8_root_aut hC hT hm hroot_lt hθ₀ hag (hag_pr_lt ag hag) hS1_pw hS1_len hS1_lt,
        graphFlagIdx_mask8_root_aut hC hT hm hroot_lt hθ₀ hag (hag_pr_lt ag hag) hS2_pw hS2_len hS2_lt]
    -- Rewrite with `hinner_ag` and match `T.autPerms.map θOf` bijectively with the root fiber!
    have hmap_inner :
        (T.autPerms.map (fun ag =>
          ((sublistsOfLen (T.s - 1) remTail).map (fun A =>
            let S1 := r0 :: A
            let S2 := remTail.filter (fun v => !(A.contains v))
            let va1 (idx : Nat) : Nat := if idx < T.k then rootFn idx else S1.getD (idx - T.k) 0
            let va2 (idx : Nat) : Nat := if idx < T.k then rootFn idx else S2.getD (idx - T.k) 0
            2 * T.evalQ bulkScale (ag.2.getD (T.flagOfExt (extractExtDirect hm T.k T.s va1)) 0)
              (ag.2.getD (T.flagOfExt (extractExtDirect hm T.k T.s va2)) 0))).sum)) =
        T.autPerms.map (fun ag =>
          ∑ S₁ ∈ Finset.powersetCard T.s (Finset.univ \ listToFinset8 R),
            T.evalQ bulkScale (graphFlagIdx T (maskGraph 8 hm) (θOf ag) S₁)
              (graphFlagIdx T (maskGraph 8 hm) (θOf ag) ((Finset.univ \ listToFinset8 R) \ S₁))) :=
      List.map_congr_left hinner_ag
    rw [hmap_inner]
    let Fib := ((Finset.univ : Finset (Fin T.k → Fin 8)).filter (isRootEmbed T (maskGraph 8 hm))).filter
      (fun θ => Finset.image θ Finset.univ = listToFinset8 R)
    let hFn (θ : Fin T.k → Fin 8) : Int :=
      ∑ S₁ ∈ Finset.powersetCard T.s (Finset.univ \ Finset.image θ Finset.univ),
        T.evalQ bulkScale (graphFlagIdx T (maskGraph 8 hm) θ S₁)
          (graphFlagIdx T (maskGraph 8 hm) θ ((Finset.univ \ Finset.image θ Finset.univ) \ S₁))
    -- Show `(T.autPerms.map θOf).Perm Fib.toList`!
    have haut_nd : (T.autPerms.map Prod.fst).Nodup := by
      rw [haut_fst]
      exact (nodup_allPermCodes (by omega)).filter _
    have hθOf_fib : ∀ ag ∈ T.autPerms, θOf ag ∈ Fib := by
      intro ag hag
      have hiso := hag_iso ag hag
      unfold checkPermIso at hiso
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
        decide_eq_true_eq, beq_iff_eq] at hiso
      rcases hiso with ⟨⟨h_lt, h_surj⟩, h_adj⟩
      let α : Fin T.k → Fin T.k := fun i => ⟨permDigit ag.1 i.val, h_lt i.val i.isLt⟩
      have hα_surj : Function.Surjective α := by
        intro y; obtain ⟨x, hx, hxy⟩ := h_surj y.val y.isLt; exact ⟨⟨x, hx⟩, Fin.ext hxy⟩
      have hα_bij : Function.Bijective α :=
        (Fintype.bijective_iff_surjective_and_card α).mpr ⟨hα_surj, rfl⟩
      have hθ_eq : θOf ag = θ₀ ∘ α := by
        funext i; dsimp [θOf, α]; rw [dif_pos (h_lt i.val i.isLt)]
      rw [hθ_eq]
      simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hθ₀.1.comp hα_bij.1, fun i j => ?_⟩, ?_⟩
      · rw [Function.comp_apply, Function.comp_apply, hθ₀.2 (α i) (α j)]
        rcases lt_trichotomy i j with hij | rfl | hji
        · have hne : i.val ≠ j.val := Nat.ne_of_lt hij
          have hb := h_adj j.val j.isLt i.val hij
          change maskAdj T.tauMask (α i).val (α j).val = true ↔ maskAdj T.tauMask i.val j.val = true
          dsimp [α]
          rw [← hb]
          unfold maskAdj
          rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and, pairBitIdx_of_lt hij]
        · simp [maskGraph]
        · have hne : j.val ≠ i.val := Nat.ne_of_lt hji
          have hb := h_adj i.val i.isLt j.val hji
          change maskAdj T.tauMask (α i).val (α j).val = true ↔ maskAdj T.tauMask i.val j.val = true
          dsimp [α]
          rw [maskAdj_symm T.tauMask (permDigit ag.1 i.val), ← hb, maskAdj_symm T.tauMask i.val]
          unfold maskAdj
          rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and, pairBitIdx_of_lt hji]
      · ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        rw [← himg₀]
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨i, hi⟩ => ⟨α i, hi⟩, fun ⟨j, hj⟩ => ⟨(Equiv.ofBijective α hα_bij).symm j, ?_⟩⟩
        have happ : α ((Equiv.ofBijective α hα_bij).symm j) = j := (Equiv.ofBijective α hα_bij).apply_symm_apply j
        rw [happ]
        exact hj
    have hθOf_nd : (T.autPerms.map θOf).Nodup := by
      have hnd_ag : T.autPerms.Nodup := List.Nodup.of_map Prod.fst haut_nd
      -- Even cleaner: `haut_nd` says `Prod.fst` is injective on `T.autPerms`!
      rw [List.nodup_map_iff_inj_on hnd_ag]
      intro ag1 hag1 ag2 hag2 heq
      -- First show `ag1.1 = ag2.1`: both are in `allPermCodes T.k`, so `ag1.1 = encodePermList l1`, `ag2.1 = encodePermList l2`
      have hm1 : ag1.1 ∈ allPermCodes T.k := by
        have h : ag1.1 ∈ (allPermCodes T.k).filter (fun pr => checkPermIso T.k T.tauMask T.tauMask pr) := by
          rw [← haut_fst]; exact List.mem_map_of_mem hag1
        exact (List.mem_filter.mp h).1
      have hm2 : ag2.1 ∈ allPermCodes T.k := by
        have h : ag2.1 ∈ (allPermCodes T.k).filter (fun pr => checkPermIso T.k T.tauMask T.tauMask pr) := by
          rw [← haut_fst]; exact List.mem_map_of_mem hag2
        exact (List.mem_filter.mp h).1
      obtain ⟨l1, hl1, hl1_enc⟩ := List.mem_map.mp hm1
      obtain ⟨l2, hl2, hl2_enc⟩ := List.mem_map.mp hm2
      obtain ⟨hl1_len, _, hl1_lt⟩ := ((allPermLists_spec T.k).2 l1).mp hl1
      obtain ⟨hl2_len, _, hl2_lt⟩ := ((allPermLists_spec T.k).2 l2).mp hl2
      have hl_eq : l1 = l2 := by
        refine list_eq_of_getD_eq l1 l2 (hl1_len.trans hl2_len.symm) (fun i hi => ?_)
        have hi_k : i < T.k := by omega
        have hd1 := permDigit_encodePermList l1 i (fun x hx => Nat.lt_of_lt_of_le (hl1_lt x hx) (by omega)) hi
        have hd2 := permDigit_encodePermList l2 i (fun x hx => Nat.lt_of_lt_of_le (hl2_lt x hx) (by omega)) (by omega)
        rw [hl1_enc] at hd1; rw [hl2_enc] at hd2
        rw [← hd1, ← hd2]
        have hfi := congrFun heq ⟨i, hi_k⟩
        dsimp [θOf] at hfi
        rw [dif_pos (hag_pr_lt ag1 hag1 i hi_k), dif_pos (hag_pr_lt ag2 hag2 i hi_k)] at hfi
        exact congrArg Fin.val (hθ₀.1 hfi)
      have hfst_eq : ag1.1 = ag2.1 := by rw [← hl1_enc, ← hl2_enc, hl_eq]
      exact (List.nodup_map_iff_inj_on hnd_ag).mp haut_nd ag1 hag1 ag2 hag2 hfst_eq
    have hperm_fib : (T.autPerms.map θOf).Perm Fib.toList := by
      refine (List.perm_ext_iff_of_nodup hθOf_nd (Finset.nodup_toList _)).mpr (fun θ => ?_)
      rw [List.mem_map, Finset.mem_toList]
      constructor
      · rintro ⟨ag, hag, rfl⟩; exact hθOf_fib ag hag
      · intro hθ_mem
        simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and] at hθ_mem
        rcases hθ_mem with ⟨hθ_emb, hθ_img⟩
        -- Build `α : Equiv.Perm (Fin T.k)` such that `θ = θ₀ ∘ α`:
        have hsub : ∀ i : Fin T.k, ∃ j : Fin T.k, θ₀ j = θ i := by
          intro i
          have h1 : θ i ∈ Finset.image θ₀ Finset.univ := by
            rw [himg₀, ← hθ_img]
            exact Finset.mem_image_of_mem θ (Finset.mem_univ i)
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1
          exact ⟨j, hj⟩
        let α_fn (i : Fin T.k) : Fin T.k := (hsub i).choose
        have hα_spec : ∀ i : Fin T.k, θ₀ (α_fn i) = θ i := fun i => (hsub i).choose_spec
        have hα_inj : Function.Injective α_fn := fun i j hij =>
          hθ_emb.1 ((hα_spec i).symm.trans ((congrArg θ₀ hij).trans (hα_spec j)))
        let α : Equiv.Perm (Fin T.k) :=
          Equiv.ofBijective α_fn ((Fintype.bijective_iff_injective_and_card α_fn).mpr ⟨hα_inj, rfl⟩)
        let pr := codeOfPerm α
        have hpr_dig : ∀ i : Fin T.k, permDigit pr i.val = (α i).val :=
          permDigit_codeOfPerm (by omega) α
        have hpr_iso : checkPermIso T.k T.tauMask T.tauMask pr = true := by
          unfold checkPermIso
          simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
            decide_eq_true_eq, beq_iff_eq]
          refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, fun j hj i hij => ?_⟩
          · rw [hpr_dig ⟨x, hx⟩]; exact (α ⟨x, hx⟩).isLt
          · refine ⟨(α.symm ⟨y, hy⟩).val, (α.symm ⟨y, hy⟩).isLt, ?_⟩
            rw [hpr_dig (α.symm ⟨y, hy⟩)]; simp
          · have hne : i ≠ j := Nat.ne_of_lt hij
            have hi_k : i < T.k := Nat.lt_trans hij hj
            rw [hpr_dig ⟨i, hi_k⟩, hpr_dig ⟨j, hj⟩]
            have hrel : (maskGraph T.k T.tauMask).Adj (α ⟨i, hi_k⟩) (α ⟨j, hj⟩) ↔
                (maskGraph T.k T.tauMask).Adj ⟨i, hi_k⟩ ⟨j, hj⟩ := by
              rw [← hθ₀.2 (α ⟨i, hi_k⟩) (α ⟨j, hj⟩), ← hθ_emb.2 ⟨i, hi_k⟩ ⟨j, hj⟩]
              change (maskGraph 8 hm).Adj (θ₀ (α_fn ⟨i, hi_k⟩)) (θ₀ (α_fn ⟨j, hj⟩)) ↔ _
              rw [hα_spec, hα_spec]
            rw [Bool.eq_iff_iff]
            have hm_rhs : maskAdj T.tauMask (α ⟨i, hi_k⟩).val (α ⟨j, hj⟩).val = true ↔
                (maskGraph T.k T.tauMask).Adj ⟨i, hi_k⟩ ⟨j, hj⟩ := hrel
            rw [hm_rhs]
            change maskHasBit T.tauMask (j * (j - 1) / 2 + i) = true ↔ maskAdj T.tauMask i j = true
            unfold maskAdj
            rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and, pairBitIdx_of_lt hij]
        have hpr_in : pr ∈ T.autPerms.map Prod.fst := by
          rw [haut_fst, List.mem_filter]
          exact ⟨codeOfPerm_mem_allPermCodes α, hpr_iso⟩
        obtain ⟨ag, hag, hpr_eq⟩ := List.mem_map.mp hpr_in
        refine ⟨ag, hag, ?_⟩
        funext i
        dsimp [θOf]
        rw [hpr_eq, hpr_dig i, dif_pos (α i).isLt]
        exact hα_spec i
    have hfib_sum : ∑ θ ∈ Fib, hFn θ = ((T.autPerms.map θOf).map hFn).sum := by
      rw [← Finset.sum_map_toList]
      exact (hperm_fib.map hFn).sum_eq.symm
    rw [hfib_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left (fun ag hag => ?_))
    dsimp only [Function.comp, hFn]
    have himg_ag : Finset.image (θOf ag) Finset.univ = listToFinset8 R :=
      (Finset.mem_filter.mp (hθOf_fib ag hag)).2
    rw [himg_ag]

private lemma partition_sum_by_image {k : Nat} (H₀ : SimpleGraph (Fin 8)) (T : TypeSOSCert)
    (hk : T.k = k) (f : (Fin T.k → Fin 8) → Int) :
    open Classical in
    ∑ θ ∈ (Finset.univ : Finset (Fin T.k → Fin 8)).filter (isRootEmbed T H₀), f θ =
      ((sublistsOfLen T.k (List.range 8)).map (fun R =>
        ∑ θ ∈ ((Finset.univ : Finset (Fin T.k → Fin 8)).filter (isRootEmbed T H₀)).filter
          (fun θ => Finset.image θ Finset.univ = listToFinset8 R), f θ)).sum := by
  classical
  let E := (Finset.univ : Finset (Fin T.k → Fin 8)).filter (isRootEmbed T H₀)
  have himg_mem : ∀ θ ∈ E, Finset.image θ Finset.univ ∈ Finset.powersetCard T.k (Finset.univ : Finset (Fin 8)) := by
    intro θ hθ
    have hinj : Function.Injective θ := (Finset.mem_filter.mp hθ).2.1
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, (Finset.card_image_of_injective _ hinj).trans (by simp)⟩
  have hpart : ∑ θ ∈ E, f θ =
      ∑ W ∈ Finset.powersetCard T.k (Finset.univ : Finset (Fin 8)),
        ∑ θ ∈ E.filter (fun θ => Finset.image θ Finset.univ = W), f θ :=
    (Finset.sum_fiberwise_of_maps_to himg_mem f).symm
  rw [hpart]
  obtain ⟨hnd_map, hiff_map⟩ :=
    sublistsOfLen_toFinset_perm T.k (xs := List.range 8) List.pairwise_lt_range (fun _ hx => List.mem_range.mp hx)
  rw [listToFinset8_range8] at hiff_map
  have hperm :
      ((sublistsOfLen T.k (List.range 8)).map listToFinset8).Perm
        (Finset.powersetCard T.k (Finset.univ : Finset (Fin 8))).toList :=
    (List.perm_ext_iff_of_nodup hnd_map (Finset.nodup_toList _)).mpr
      (fun W => (hiff_map W).trans Finset.mem_toList.symm)
  let gW (W : Finset (Fin 8)) : Int := ∑ θ ∈ E.filter (fun θ => Finset.image θ Finset.univ = W), f θ
  have hsum_eq : ∑ W ∈ Finset.powersetCard T.k (Finset.univ : Finset (Fin 8)), gW W =
      (((sublistsOfLen T.k (List.range 8)).map listToFinset8).map gW).sum := by
    rw [← Finset.sum_map_toList]
    exact (hperm.map gW).sum_eq.symm
  rw [hsum_eq, List.map_map]
  rfl

private lemma evalTypeK_canon_eq {C : Canon8Cert} {T : TypeSOSCert}
    (hC : C.valid = true) (hT : T.valid C = true) (bulkScale hm : Nat)
    {k cnt : Nat} {gTab : PTree Nat} {canonOf : Nat → Nat × Nat}
    (hk_eq : T.k = k) (hk_le : k ≤ 6)
    (hcIdx : T.canonIdx < cnt) (htau_eq : T.tauMask = gTab.lookup 0 T.canonIdx)
    (hmono : ∀ i, i + 1 < cnt → gTab.lookup 0 i < gTab.lookup 0 (i + 1))
    (hmin : ∀ i < cnt, ∀ p ∈ allPermCodes k, gTab.lookup 0 i ≤ permuteMask k (gTab.lookup 0 i) p)
    (hg_bound : ∀ i < cnt, gTab.lookup 0 i < 2 ^ (k * (k - 1) / 2))
    (hcanon_valid : ∀ mk < 2 ^ (k * (k - 1) / 2),
      (canonOf mk).1 < cnt ∧ checkPermIso k mk (gTab.lookup 0 (canonOf mk).1) (canonOf mk).2 = true) :
    let v8 := List.range 8
    let subResults := (sublistsOfLen k v8).map (fun R =>
      let mk := pullbackMask k (fun a b => maskAdj hm (R.getD a 0) (R.getD b 0))
      let cp := canonOf mk
      let rem := v8.filter (fun x => !(R.contains x))
      (cp.1, cp.2, R, rem))
    evalTypeFromPairs bulkScale T (subResults.flatMap (fun item =>
      if item.1 == T.canonIdx then
        matchedFlagPairs hm T (fun i => item.2.2.1.getD (permDigit item.2.1 i) 0) item.2.2.2
      else [])) =
    graphTypeTerm bulkScale T (maskGraph 8 hm) := by
  classical
  intro v8 subResults
  rw [evalTypeFromPairs_flatMap]
  dsimp only [subResults]
  rw [List.map_map]
  unfold graphTypeTerm
  rw [partition_sum_by_image (maskGraph 8 hm) T hk_eq]
  subst hk_eq
  refine congrArg List.sum (List.map_congr_left (fun R hR => ?_))
  dsimp only [Function.comp]
  obtain ⟨hR_sub, hR_len⟩ := (mem_sublistsOfLen_iff T.k v8 R).mp hR
  have hR_pw : R.Pairwise (· < ·) := List.pairwise_lt_range.sublist hR_sub
  have hR_lt : ∀ x ∈ R, x < 8 := fun x hx => List.mem_range.mp (hR_sub.subset hx)
  let mk := pullbackMask T.k (fun a b => maskAdj hm (R.getD a 0) (R.getD b 0))
  have hmk_lt : mk < 2 ^ (T.k * (T.k - 1) / 2) := encodeBits_lt _ _
  obtain ⟨hik_lt, hpk_iso⟩ := hcanon_valid mk hmk_lt
  set ik := (canonOf mk).1
  set pk := (canonOf mk).2
  have hmk_adj : ∀ a b, a < T.k → b < T.k →
      maskAdj mk a b = maskAdj hm (R.getD a 0) (R.getD b 0) := fun a b ha hb =>
    maskAdj_pullbackMask (r := T.k) (fun a b => maskAdj hm (R.getD a 0) (R.getD b 0))
      (fun u v _ _ => maskAdj_symm hm (R.getD u 0) (R.getD v 0))
      (fun u _ => maskAdj_irrefl hm (R.getD u 0)) ha hb
  by_cases hik : ik = T.canonIdx
  · rw [if_pos (beq_iff_eq.mpr hik)]
    rw [hik, ← htau_eq] at hpk_iso
    -- Unpack `checkPermIso T.k mk T.tauMask pk = true`:
    have hp_copy := hpk_iso
    unfold checkPermIso at hp_copy
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
      decide_eq_true_eq, beq_iff_eq] at hp_copy
    rcases hp_copy with ⟨⟨hp_lt, hp_surj⟩, hp_adj⟩
    let rootFn (i : Nat) : Nat := R.getD (permDigit pk i) 0
    have hR_get_lt : ∀ j < T.k, R.getD j 0 < 8 := by
      intro j hj
      have hj' : j < R.length := by omega
      have hmem : R[j]'hj' ∈ R := List.getElem_mem hj'
      simpa [List.getD_eq_getElem?_getD, hj'] using hR_lt _ hmem
    have hroot_lt : ∀ i < T.k, rootFn i < 8 := fun i hi => hR_get_lt _ (hp_lt i hi)
    have hR_inj : ∀ a b, a < T.k → b < T.k → R.getD a 0 = R.getD b 0 → a = b := by
      intro a b ha hb heq
      have ha' : a < R.length := by omega
      have hb' : b < R.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha',
        List.getElem?_eq_getElem hb', Option.getD_some] at heq
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact False.elim (Nat.ne_of_lt ((List.pairwise_iff_getElem.mp hR_pw) a b ha' hb' hab) heq)
      · rfl
      · exact False.elim (Nat.ne_of_lt ((List.pairwise_iff_getElem.mp hR_pw) b a hb' ha' hba) heq.symm)
    let α_p : Fin T.k → Fin T.k := fun i => ⟨permDigit pk i.val, hp_lt i.val i.isLt⟩
    have hα_surj : Function.Surjective α_p := by
      intro y; obtain ⟨x, hx, hxy⟩ := hp_surj y.val y.isLt; exact ⟨⟨x, hx⟩, Fin.ext hxy⟩
    have hα_bij : Function.Bijective α_p :=
      (Fintype.bijective_iff_surjective_and_card α_p).mpr ⟨hα_surj, rfl⟩
    have hθ₀ : isRootEmbed T (maskGraph 8 hm) (fun i : Fin T.k => ⟨rootFn i.val, hroot_lt i.val i.isLt⟩) := by
      refine ⟨fun i j hij => ?_, fun i j => ?_⟩
      · have hv := congrArg Fin.val hij
        dsimp [rootFn] at hv
        have hd_eq := hR_inj _ _ (hp_lt i.val i.isLt) (hp_lt j.val j.isLt) hv
        exact hα_bij.1 (Fin.ext hd_eq)
      · change maskAdj hm (rootFn i.val) (rootFn j.val) = true ↔ maskAdj T.tauMask i.val j.val = true
        dsimp [rootFn]
        rw [← hmk_adj _ _ (hp_lt i.val i.isLt) (hp_lt j.val j.isLt)]
        rcases lt_trichotomy i j with hij | rfl | hji
        · have hne : i.val ≠ j.val := Nat.ne_of_lt hij
          rw [← hp_adj j.val j.isLt i.val hij]
          unfold maskAdj
          rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and, pairBitIdx_of_lt hij]
        · simp [maskAdj_irrefl]
        · have hne : j.val ≠ i.val := Nat.ne_of_lt hji
          rw [maskAdj_symm mk, ← hp_adj i.val i.isLt j.val hji, maskAdj_symm T.tauMask]
          unfold maskAdj
          rw [beq_false_of_ne hne, Bool.not_false, Bool.true_and, pairBitIdx_of_lt hji]
    have himg₀ : Finset.image (fun i : Fin T.k => (⟨rootFn i.val, hroot_lt i.val i.isLt⟩ : Fin 8)) Finset.univ =
        listToFinset8 R := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_listToFinset8]
      constructor
      · rintro ⟨i, rfl⟩
        have hj : permDigit pk i.val < R.length := by have := hp_lt i.val i.isLt; omega
        simpa [rootFn, List.getD_eq_getElem?_getD, hj] using List.getElem_mem hj
      · intro hv
        obtain ⟨j, hj, hval⟩ := List.getElem_of_mem hv
        have hj_k : j < T.k := by omega
        obtain ⟨x, hx_lt, hxj⟩ := hp_surj j hj_k
        refine ⟨⟨x, hx_lt⟩, Fin.ext ?_⟩
        dsimp [rootFn]
        rw [hxj]
        simpa [List.getD_eq_getElem?_getD, hj] using hval
    exact matchedSubset_eq_fiber hC hT bulkScale hm hR hroot_lt hθ₀ himg₀
  · rw [if_neg (by simpa [beq_iff_eq] using hik)]
    have hzero : evalTypeFromPairs bulkScale T [] = 0 := by simp [evalTypeFromPairs]
    rw [hzero]
    symm
    refine Finset.sum_eq_zero (fun θ hθ => ?_)
    exfalso
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
    rcases hθ with ⟨hθ_emb, hθ_img⟩
    -- Map each `i : Fin T.k` to the unique `j : Fin T.k` with `R.getD j 0 = (θ i).val`:
    have hex_j : ∀ i : Fin T.k, ∃ j : Fin T.k, R.getD j.val 0 = (θ i).val := by
      intro i
      have hmem : (θ i).val ∈ R := by
        rw [← mem_listToFinset8, ← hθ_img]
        exact Finset.mem_image_of_mem θ (Finset.mem_univ i)
      obtain ⟨j, hj, hj_val⟩ := List.getElem_of_mem hmem
      refine ⟨⟨j, by omega⟩, ?_⟩
      simpa [List.getD_eq_getElem?_getD, hj] using hj_val
    let β_fn (i : Fin T.k) : Fin T.k := (hex_j i).choose
    have hβ_spec : ∀ i : Fin T.k, R.getD (β_fn i).val 0 = (θ i).val := fun i => (hex_j i).choose_spec
    have hβ_inj : Function.Injective β_fn := by
      intro i1 i2 h12
      apply hθ_emb.1
      ext
      rw [← hβ_spec i1, ← hβ_spec i2, h12]
    let β := Equiv.ofBijective β_fn ((Fintype.bijective_iff_injective_and_card β_fn).mpr ⟨hβ_inj, rfl⟩)
    have hiso_tau_mk : maskGraph T.k T.tauMask ≃g maskGraph T.k mk :=
      { toEquiv := β
        map_rel_iff' := by
          intro i1 i2
          change maskAdj mk (β_fn i1).val (β_fn i2).val = true ↔ (maskGraph T.k T.tauMask).Adj i1 i2
          rw [hmk_adj _ _ (β_fn i1).isLt (β_fn i2).isLt, hβ_spec i1, hβ_spec i2]
          exact hθ_emb.2 i1 i2 }
    obtain ⟨hiso_ik_mk⟩ := checkPermIso_sound hpk_iso
    have hiso_ik_tau : Nonempty (maskGraph T.k (gTab.lookup 0 ik) ≃g maskGraph T.k (gTab.lookup 0 T.canonIdx)) := by
      rw [← htau_eq]
      exact ⟨hiso_ik_mk.trans hiso_tau_mk.symm⟩
    exact hik (canonTable_unique_of_iso (by omega) hmono hmin hg_bound hik_lt hcIdx hiso_ik_tau)

/-- **Exact Single-Mask Equivalence**: the fast subset-dispatched pure-kernel evaluator
`evalSingleMaskQuad C cert hm` equals the mathematical all-injections sum of `graphTypeTerm`
across `cert.allTypes`. -/
theorem evalSingleMaskQuad_eq_graphSum {C : Canon8Cert} {cert : FlagSOSCert}
    (hC : C.valid = true) (h46 : checkCanonTables46 C = true)
    (hHdr : cert.validHeader C = true) (hm : Nat) :
    evalSingleMaskQuad C cert hm =
      (cert.allTypes.map (fun T => graphTypeTerm cert.bulkScale T (maskGraph 8 hm))).sum := by
  classical
  -- Unpack `hHdr`, `hC`, and `h46`:
  unfold FlagSOSCert.validHeader at hHdr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hHdr
  rcases hHdr with ⟨⟨⟨⟨⟨⟨_, hT0⟩, hT2⟩, hT4⟩, hT6⟩, _⟩, _⟩
  unfold checkCanonTables46 at h46
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h46
  rcases h46 with ⟨⟨⟨⟨⟨h4_mono, h4_min⟩, h4_can⟩, h6_mono⟩, h6_min⟩, h6_can⟩
  have hC_copy := hC
  unfold Canon8Cert.valid at hC_copy
  simp only [Bool.and_eq_true] at hC_copy
  rcases hC_copy with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg4_b, _⟩, hg6_b⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hg4_lt : ∀ i < 11, C.g4.lookup 0 i < 64 := fun i hi =>
    of_decide_eq_true (PTree.checkRange_sound 0 (fun _ m => decide (m < 64)) 4 11 C.g4 hg4_b hi (by decide))
  have hg6_lt : ∀ i < 156, C.g6.lookup 0 i < 32768 := fun i hi =>
    of_decide_eq_true (PTree.checkRange_sound 0 (fun _ m => decide (m < 32768)) 8 156 C.g6 hg6_b hi (by decide))
  unfold evalSingleMaskQuad FlagSOSCert.allTypes
  simp only [List.map_append, List.sum_append]
  -- Match `sum0`, `sum2`, `sum4`, `sum6` separately!
  have heq0 :
      (match cert.type0 with
       | none => 0
       | some T => evalTypeFromPairs cert.bulkScale T (matchedFlagPairs hm T (fun _ => 0) (List.range 8))) =
      (cert.type0.toList.map (fun T => graphTypeTerm cert.bulkScale T (maskGraph 8 hm))).sum := by
    cases hc0 : cert.type0 with
    | none => simp
    | some T =>
      rw [hc0] at hT0
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      simp only [Bool.and_eq_true, beq_iff_eq] at hT0
      rcases hT0 with ⟨hk0, hTv⟩
      have hR0 : ([] : List Nat) ∈ sublistsOfLen T.k (List.range 8) := by rw [hk0]; simp [sublistsOfLen]
      have hroot0 : ∀ i < T.k, (0 : Nat) < 8 := fun _ _ => by decide
      have hθ₀ : isRootEmbed T (maskGraph 8 hm) (fun i : Fin T.k => ⟨0, by decide⟩) := by
        refine ⟨fun i j _ => ?_, fun i j => ?_⟩
        · exact Fin.elim0 (hk0 ▸ i)
        · exact Fin.elim0 (hk0 ▸ i)
      have himg0 : Finset.image (fun _ : Fin T.k => (⟨0, by decide⟩ : Fin 8)) Finset.univ = listToFinset8 [] := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_listToFinset8, List.not_mem_nil, iff_false]
        rintro ⟨i, _⟩
        exact Fin.elim0 (hk0 ▸ i)
      have hfib := matchedSubset_eq_fiber hC hTv cert.bulkScale hm hR0 hroot0 hθ₀ himg0
      have hfilt_nil : (List.range 8).filter (fun v => !(([] : List Nat).contains v)) = List.range 8 := by simp
      dsimp only at hfib
      rw [hfilt_nil] at hfib
      rw [hfib]
      unfold graphTypeTerm
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext θ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro _
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_listToFinset8, List.not_mem_nil, iff_false]
      rintro ⟨i, _⟩
      exact Fin.elim0 (hk0 ▸ i)
  have heq2 :
      (match cert.type2 with
       | none => 0
       | some T =>
         let pairs2 := (sublistsOfLen 2 (List.range 8)).flatMap (fun R =>
           if maskAdj hm (R.getD 0 0) (R.getD 1 0) then []
           else
             let rem := (List.range 8).filter (fun x => !(R.contains x))
             matchedFlagPairs hm T (fun i => R.getD i 0) rem)
         evalTypeFromPairs cert.bulkScale T pairs2) =
      (cert.type2.toList.map (fun T => graphTypeTerm cert.bulkScale T (maskGraph 8 hm))).sum := by
    cases hc2 : cert.type2 with
    | none => simp
    | some T =>
      rw [hc2] at hT2
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      simp only [Bool.and_eq_true, beq_iff_eq] at hT2
      rcases hT2 with ⟨hk2, hTv⟩
      have htau2 : T.tauMask = 0 := by
        unfold TypeSOSCert.valid at hTv
        simp only [Bool.and_eq_true, beq_iff_eq] at hTv
        rcases hTv with ⟨⟨⟨⟨⟨⟨⟨_, htc⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
        simp [hk2] at htc
        exact htc.2
      rw [evalTypeFromPairs_flatMap]
      unfold graphTypeTerm
      rw [partition_sum_by_image (maskGraph 8 hm) T hk2]
      have hsub2 : sublistsOfLen 2 (List.range 8) = sublistsOfLen T.k (List.range 8) := by rw [hk2]
      rw [hsub2]
      refine congrArg List.sum (List.map_congr_left (fun R hR => ?_))
      dsimp only
      obtain ⟨hR_sub, hR_len⟩ := (mem_sublistsOfLen_iff T.k (List.range 8) R).mp hR
      rw [hk2] at hR_len
      have hR_pw : R.Pairwise (· < ·) := List.pairwise_lt_range.sublist hR_sub
      have hR_lt : ∀ x ∈ R, x < 8 := fun x hx => List.mem_range.mp (hR_sub.subset hx)
      rcases R with _ | ⟨u, _ | ⟨v, _ | _⟩⟩
      · simp at hR_len
      · simp at hR_len
      · have huv_lt : u < v := (List.pairwise_cons.mp hR_pw).1 v List.mem_cons_self
        have hu8 : u < 8 := hR_lt u List.mem_cons_self
        have hv8 : v < 8 := hR_lt v (List.mem_cons_of_mem u List.mem_cons_self)
        have hget0 : ([u, v] : List Nat).getD 0 0 = u := rfl
        have hget1 : ([u, v] : List Nat).getD 1 0 = v := rfl
        rw [hget0, hget1]
        by_cases hadj : maskAdj hm u v = true
        · rw [if_pos hadj]
          have hz : evalTypeFromPairs cert.bulkScale T [] = 0 := by simp [evalTypeFromPairs]
          rw [hz]
          symm
          refine Finset.sum_eq_zero (fun θ hθ => ?_)
          exfalso
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
          rcases hθ with ⟨hθ_emb, hθ_img⟩
          let i0 : Fin T.k := ⟨0, by omega⟩
          let i1 : Fin T.k := ⟨1, by omega⟩
          have h0_mem : (θ i0).val ∈ [u, v] := by
            rw [← mem_listToFinset8, ← hθ_img]; exact Finset.mem_image_of_mem θ (Finset.mem_univ i0)
          have h1_mem : (θ i1).val ∈ [u, v] := by
            rw [← mem_listToFinset8, ← hθ_img]; exact Finset.mem_image_of_mem θ (Finset.mem_univ i1)
          have h01_ne : (θ i0).val ≠ (θ i1).val := fun h =>
            (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val (hθ_emb.1 (Fin.ext h)))
          have hadj_θ : maskAdj hm (θ i0).val (θ i1).val = true := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h0_mem h1_mem
            rcases h0_mem with h0u | h0v <;> rcases h1_mem with h1u | h1v
            · omega
            · rw [h0u, h1v]; exact hadj
            · rw [h0v, h1u, maskAdj_symm]; exact hadj
            · omega
          have htau_adj := (hθ_emb.2 i0 i1).mp hadj_θ
          rw [htau2] at htau_adj
          change maskAdj 0 0 1 = true at htau_adj
          revert htau_adj; decide
        · have hadj_f : maskAdj hm u v = false := Bool.eq_false_iff.mpr hadj
          rw [if_neg hadj]
          let rootFn (i : Nat) : Nat := ([u, v] : List Nat).getD i 0
          have hr0 : rootFn 0 = u := rfl
          have hr1 : rootFn 1 = v := rfl
          have hroot_lt : ∀ i < T.k, rootFn i < 8 := by
            intro i hi; have : i = 0 ∨ i = 1 := by omega
            rcases this with rfl | rfl
            · rw [hr0]; exact hu8
            · rw [hr1]; exact hv8
          have hθ₀ : isRootEmbed T (maskGraph 8 hm) (fun i : Fin T.k => ⟨rootFn i.val, hroot_lt i.val i.isLt⟩) := by
            refine ⟨fun i j hij => ?_, fun i j => ?_⟩
            · have hi : i.val = 0 ∨ i.val = 1 := by omega
              have hj : j.val = 0 ∨ j.val = 1 := by omega
              have hv : rootFn i.val = rootFn j.val := congrArg Fin.val hij
              rcases hi with h1 | h1 <;> rcases hj with h2 | h2
              · exact Fin.ext (h1.trans h2.symm)
              · rw [h1, h2, hr0, hr1] at hv; omega
              · rw [h1, h2, hr1, hr0] at hv; omega
              · exact Fin.ext (h1.trans h2.symm)
            · rw [htau2]
              change maskAdj hm (rootFn i.val) (rootFn j.val) = true ↔ maskAdj 0 i.val j.val = true
              have hi : i.val = 0 ∨ i.val = 1 := by omega
              have hj : j.val = 0 ∨ j.val = 1 := by omega
              rcases hi with h1 | h1 <;> rcases hj with h2 | h2 <;>
                rw [h1, h2] <;> simp only [hr0, hr1]
              · simp [maskAdj_irrefl]
              · rw [hadj_f]; decide
              · rw [maskAdj_symm hm v u, hadj_f]; decide
              · simp [maskAdj_irrefl]
          have himg₀ : Finset.image (fun i : Fin T.k => (⟨rootFn i.val, hroot_lt i.val i.isLt⟩ : Fin 8)) Finset.univ =
              listToFinset8 [u, v] := by
            ext w
            simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_listToFinset8,
              List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨i, rfl⟩
              change rootFn i.val = u ∨ rootFn i.val = v
              have hi : i.val = 0 ∨ i.val = 1 := by omega
              rcases hi with h1 | h1 <;> rw [h1]
              · exact Or.inl hr0
              · exact Or.inr hr1
            · rintro (hw | hw)
              · exact ⟨⟨0, by omega⟩, Fin.ext (hr0.trans hw.symm)⟩
              · exact ⟨⟨1, by omega⟩, Fin.ext (hr1.trans hw.symm)⟩
          exact matchedSubset_eq_fiber hC hTv cert.bulkScale hm hR hroot_lt hθ₀ himg₀
      · simp at hR_len
  have heq4 :
      (cert.types4.map (fun T =>
        let pairs4 := ((sublistsOfLen 4 (List.range 8)).map (fun R =>
          let m4 := pullbackMask 4 (fun a b => maskAdj hm (R.getD a 0) (R.getD b 0))
          let cp := canon4Of C m4
          let rem := (List.range 8).filter (fun x => !(R.contains x))
          (cp.1, cp.2, R, rem))).flatMap (fun item =>
          if item.1 == T.canonIdx then
            matchedFlagPairs hm T (fun i => item.2.2.1.getD (permDigit item.2.1 i) 0) item.2.2.2
          else [])
        evalTypeFromPairs cert.bulkScale T pairs4)) =
      cert.types4.map (fun T => graphTypeTerm cert.bulkScale T (maskGraph 8 hm)) := by
    refine List.map_congr_left (fun T hTm => ?_)
    have h4 := hT4 T hTm
    simp only [Bool.and_eq_true, beq_iff_eq] at h4
    rcases h4 with ⟨hk4, hTv⟩
    have hc4 : T.canonIdx < 11 ∧ T.tauMask = C.g4.lookup 0 T.canonIdx := by
      unfold TypeSOSCert.valid at hTv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hTv
      rcases hTv with ⟨⟨⟨⟨⟨⟨⟨_, htc⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      simpa [hk4] using htc
    exact evalTypeK_canon_eq hC hTv cert.bulkScale hm hk4 (by decide) hc4.1 hc4.2
      (fun i hi => h4_mono i (by omega)) h4_min hg4_lt h4_can
  have heq6 :
      (cert.types6.map (fun T =>
        let pairs6 := ((sublistsOfLen 6 (List.range 8)).map (fun R =>
          let m6 := pullbackMask 6 (fun a b => maskAdj hm (R.getD a 0) (R.getD b 0))
          let cp := canon6Of C m6
          let rem := (List.range 8).filter (fun x => !(R.contains x))
          (cp.1, cp.2, R, rem))).flatMap (fun item =>
          if item.1 == T.canonIdx then
            matchedFlagPairs hm T (fun i => item.2.2.1.getD (permDigit item.2.1 i) 0) item.2.2.2
          else [])
        evalTypeFromPairs cert.bulkScale T pairs6)) =
      cert.types6.map (fun T => graphTypeTerm cert.bulkScale T (maskGraph 8 hm)) := by
    refine List.map_congr_left (fun T hTm => ?_)
    have h6 := hT6 T hTm
    simp only [Bool.and_eq_true, beq_iff_eq] at h6
    rcases h6 with ⟨hk6, hTv⟩
    have hc6 : T.canonIdx < 156 ∧ T.tauMask = C.g6.lookup 0 T.canonIdx := by
      unfold TypeSOSCert.valid at hTv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hTv
      rcases hTv with ⟨⟨⟨⟨⟨⟨⟨_, htc⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      simp [hk6] at htc
      exact ⟨htc.1.1, htc.1.2⟩
    exact evalTypeK_canon_eq hC hTv cert.bulkScale hm hk6 (by decide) hc6.1 hc6.2
      (fun i hi => h6_mono i (by omega)) h6_min hg6_lt h6_can
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) heq0 heq2) (congrArg List.sum heq4))
    (congrArg List.sum heq6)

private def complIsoOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro a b
    simp [SimpleGraph.compl_adj, φ.map_rel_iff]

/-- Complement-orbit invariance of `evalOrbitQuad`: if `maskGraph 8 hm` (`hm < 2 ^ 28`) is
isomorphic to `H` or `Hᶜ`, then `evalOrbitQuad C cert hm` equals the sum of
`graphTypeTerm _ T H + graphTypeTerm _ T Hᶜ` over `T ∈ cert.allTypes`. -/
theorem evalOrbitQuad_eq_graphSum_of_iso_or_compl {C : Canon8Cert} {cert : FlagSOSCert}
    (hC : C.valid = true) (h46 : checkCanonTables46 C = true)
    (hHdr : cert.validHeader C = true)
    {hm : Nat} (hhm : hm < 2 ^ (8 * (8 - 1) / 2)) {H : SimpleGraph (Fin 8)}
    (hiso : Nonempty (maskGraph 8 hm ≃g H) ∨ Nonempty (maskGraph 8 hm ≃g Hᶜ)) :
    evalOrbitQuad C cert hm =
      (cert.allTypes.map (fun T =>
        graphTypeTerm cert.bulkScale T H + graphTypeTerm cert.bulkScale T Hᶜ)).sum := by
  have hT_all : ∀ T ∈ cert.allTypes, T.valid C = true := by
    unfold FlagSOSCert.validHeader at hHdr
    simp only [Bool.and_eq_true, List.all_eq_true] at hHdr
    rcases hHdr with ⟨⟨⟨⟨⟨⟨_, h0⟩, h2⟩, h4⟩, h6⟩, _⟩, _⟩
    intro T hT
    unfold FlagSOSCert.allTypes at hT
    simp only [List.mem_append] at hT
    rcases hT with ((h | h) | h) | h
    · cases hc : cert.type0 with
      | none => simp [hc] at h
      | some T0 =>
        simp [hc] at h h0; subst h; exact h0.2
    · cases hc : cert.type2 with
      | none => simp [hc] at h
      | some T2 =>
        simp [hc] at h h2; subst h; exact h2.2
    · exact (h4 T h).2
    · exact (h6 T h).2
  unfold evalOrbitQuad
  rw [evalSingleMaskQuad_eq_graphSum hC h46 hHdr hm,
    evalSingleMaskQuad_eq_graphSum hC h46 hHdr (complementMask 8 hm),
    maskGraph_complementMask hhm, ← map_add_sum]
  refine congrArg List.sum (List.map_congr_left (fun T hTm => ?_))
  have hTv := hT_all T hTm
  rcases hiso with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  · rw [graphTypeTerm_of_iso hC hTv cert.bulkScale φ,
      graphTypeTerm_of_iso hC hTv cert.bulkScale (complIsoOfIso φ)]
  · have hcc : Hᶜᶜ = H := compl_compl H
    rw [graphTypeTerm_of_iso hC hTv cert.bulkScale φ,
      graphTypeTerm_of_iso hC hTv cert.bulkScale (complIsoOfIso φ), hcc, add_comm]

/-! ## 5. Finite-`n` Global Flag Reindexing, Overlapping-Pair Bound, and Asymptotic Squeeze -/

private def fall : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 0
  | k + 1, n + 1 => (n + 1) * fall k n

private lemma fall_zero_of_lt : ∀ {k n : Nat}, n < k → fall k n = 0
  | 0, _, h => by omega
  | _ + 1, 0, _ => rfl
  | k + 1, n + 1, h => by
    dsimp [fall]
    rw [fall_zero_of_lt (Nat.lt_of_succ_lt_succ h), Nat.mul_zero]

private lemma fall_succ_eq : ∀ (k n : Nat), fall (k + 1) n = (n - k) * fall k n
  | _, 0 => by simp [fall]
  | 0, n + 1 => by simp [fall]
  | k + 1, n + 1 => by
    change (n + 1) * fall (k + 1) n = (n + 1 - (k + 1)) * ((n + 1) * fall k n)
    rw [fall_succ_eq k n, Nat.succ_sub_succ_eq_sub]
    ring

private lemma factorial_mul_choose_eq_fall :
    ∀ (n k : Nat), Nat.factorial k * Nat.choose n k = fall k n
  | 0, 0 => rfl
  | 0, _ + 1 => by simp [fall]
  | n + 1, 0 => by simp [fall]
  | n + 1, k + 1 => by
    have ih1 := factorial_mul_choose_eq_fall n k
    have ih2 := factorial_mul_choose_eq_fall n (k + 1)
    have hexp : Nat.factorial (k + 1) * Nat.choose (n + 1) (k + 1) =
        (k + 1) * (Nat.factorial k * Nat.choose n k) + Nat.factorial (k + 1) * Nat.choose n (k + 1) := by
      rw [Nat.choose_succ_succ, Nat.factorial_succ]
      ring
    rw [hexp, ih1, ih2, fall_succ_eq]
    by_cases hkn : k ≤ n
    · dsimp [fall]
      have hsum : (k + 1) + (n - k) = n + 1 := by omega
      calc (k + 1) * fall k n + (n - k) * fall k n
          = ((k + 1) + (n - k)) * fall k n := by ring
        _ = (n + 1) * fall k n := by rw [hsum]
    · have hlt : n < k := by omega
      rw [fall_zero_of_lt hlt]
      simp [fall, fall_zero_of_lt hlt]

theorem pow7_mul_sub7_le_choose8 {n : Nat} (hn : 8 ≤ n) :
    n ^ 7 * (n - 7) ≤ 7741440 * Nat.choose n 8 := by
  have hfall := factorial_mul_choose_eq_fall n 8
  have hfact8 : Nat.factorial 8 = 40320 := by decide
  rw [hfact8] at hfall
  -- Expand `fall 8 n = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) * (n - 7)`
  have hfall_exp : fall 8 n =
      n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) * (n - 7) := by
    rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
    have hm8 : 8 + m = m + 8 := Nat.add_comm 8 m
    rw [hm8]
    have hs1 : m + 8 - 1 = m + 7 := by omega
    have hs2 : m + 8 - 2 = m + 6 := by omega
    have hs3 : m + 8 - 3 = m + 5 := by omega
    have hs4 : m + 8 - 4 = m + 4 := by omega
    have hs5 : m + 8 - 5 = m + 3 := by omega
    have hs6 : m + 8 - 6 = m + 2 := by omega
    have hs7 : m + 8 - 7 = m + 1 := by omega
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7]
    dsimp [fall]
    ring
  rw [hfall_exp] at hfall
  have h1 : n ≤ 2 * (n - 1) := by omega
  have h2 : n ≤ 2 * (n - 2) := by omega
  have h3 : n ≤ 2 * (n - 3) := by omega
  have h4 : n ≤ 2 * (n - 4) := by omega
  have h5 : n ≤ 3 * (n - 5) := by omega
  have h6 : n ≤ 4 * (n - 6) := by omega
  have hp : n * n * n * n * n * n * n ≤
      n * (2 * (n - 1)) * (2 * (n - 2)) * (2 * (n - 3)) * (2 * (n - 4)) * (3 * (n - 5)) * (4 * (n - 6)) := by
    exact Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul
          (Nat.mul_le_mul
            (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.le_refl n) h1) h2) h3) h4) h5) h6
  have hp7 : n ^ 7 * (n - 7) ≤
      192 * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) * (n - 7)) := by
    have hpow : n ^ 7 = n * n * n * n * n * n * n := by ring
    rw [hpow]
    calc (n * n * n * n * n * n * n) * (n - 7)
        ≤ (n * (2 * (n - 1)) * (2 * (n - 2)) * (2 * (n - 3)) * (2 * (n - 4)) * (3 * (n - 5)) * (4 * (n - 6))) * (n - 7) :=
          Nat.mul_le_mul_right (n - 7) hp
      _ = 192 * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) * (n - 7)) := by ring
  rw [← hfall] at hp7
  omega

private lemma choose_le_pow_small (n d : Nat) (hd : d ≤ 3) :
    Nat.choose n d ≤ n ^ d := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · simp
  · simp
  · have hf := factorial_mul_choose_eq_fall n 2
    have hfe : fall 2 n ≤ n * n := by
      cases n with
      | zero => simp [fall]
      | succ m =>
        dsimp [fall]
        have : fall 1 m ≤ m + 1 := by
          cases m with | zero => simp [fall] | succ k => dsimp [fall]; omega
        nlinarith
    have h2 : 2 * Nat.choose n 2 ≤ 2 * (n ^ 2) := by
      have : Nat.factorial 2 = 2 := by decide
      rw [this] at hf
      nlinarith
    omega
  · have hf := factorial_mul_choose_eq_fall n 3
    have hfe : fall 3 n ≤ n * n * n := by
      cases n with
      | zero => simp [fall]
      | succ m =>
        cases m with
        | zero => simp [fall]
        | succ k =>
          cases k with
          | zero => simp [fall]
          | succ r =>
            dsimp [fall]
            nlinarith
    have h6 : 6 * Nat.choose n 3 ≤ 6 * (n ^ 3) := by
      have : Nat.factorial 3 = 6 := by decide
      rw [this] at hf
      nlinarith
    omega

private lemma overlapping_pairs_card_le {n s : Nat} (hn : 1 ≤ n) (R_rem : Finset (Fin n))
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    let P_s := Finset.powersetCard s R_rem
    ((P_s ×ˢ P_s).filter (fun p => ¬ Disjoint p.1 p.2)).card ≤ n ^ (2 * s - 1) := by
  classical
  intro P_s
  let Over := (P_s ×ˢ P_s).filter (fun p => ¬ Disjoint p.1 p.2)
  let Target : Finset (Fin n × (Finset (Fin n) × Finset (Fin n))) :=
    (Finset.univ : Finset (Fin n)) ×ˢ
      ((Finset.powersetCard (s - 1) (Finset.univ : Finset (Fin n))) ×ˢ
       (Finset.powersetCard (s - 1) (Finset.univ : Finset (Fin n))))
  let fwd (p : Finset (Fin n) × Finset (Fin n)) : Fin n × (Finset (Fin n) × Finset (Fin n)) :=
    if hne : (p.1 ∩ p.2).Nonempty then
      let x := (p.1 ∩ p.2).min' hne
      (x, (p.1.erase x, p.2.erase x))
    else
      (⟨0, hn⟩, (∅, ∅))
  have hcard_le : Over.card ≤ Target.card := by
    refine Finset.card_le_card_of_injOn fwd (fun p hp => ?_) (fun p1 hp1 p2 hp2 heq => ?_)
    · change p ∈ (P_s ×ˢ P_s).filter (fun p => ¬ Disjoint p.1 p.2) at hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_powersetCard, Finset.not_disjoint_iff] at hp
      rcases hp with ⟨⟨⟨_, h1_c⟩, ⟨_, h2_c⟩⟩, ⟨z, hz1, hz2⟩⟩
      have hne : (p.1 ∩ p.2).Nonempty := ⟨z, Finset.mem_inter.mpr ⟨hz1, hz2⟩⟩
      dsimp [fwd]
      rw [dif_pos hne]
      set x := (p.1 ∩ p.2).min' hne
      have hx_mem := Finset.min'_mem (p.1 ∩ p.2) hne
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx_mem
      change (x, (p.1.erase x, p.2.erase x)) ∈
        (Finset.univ : Finset (Fin n)) ×ˢ
          ((Finset.powersetCard (s - 1) (Finset.univ : Finset (Fin n))) ×ˢ
           (Finset.powersetCard (s - 1) (Finset.univ : Finset (Fin n))))
      rw [Finset.mem_product, Finset.mem_product]
      refine ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩
      · rw [Finset.card_erase_of_mem hx1, h1_c]
      · rw [Finset.card_erase_of_mem hx2, h2_c]
    · change p1 ∈ (P_s ×ˢ P_s).filter (fun p => ¬ Disjoint p.1 p.2) at hp1
      change p2 ∈ (P_s ×ˢ P_s).filter (fun p => ¬ Disjoint p.1 p.2) at hp2
      rw [Finset.mem_filter, Finset.not_disjoint_iff] at hp1 hp2
      obtain ⟨z1, hz1a, hz1b⟩ := hp1.2
      obtain ⟨z2, hz2a, hz2b⟩ := hp2.2
      have hne1 : (p1.1 ∩ p1.2).Nonempty := ⟨z1, Finset.mem_inter.mpr ⟨hz1a, hz1b⟩⟩
      have hne2 : (p2.1 ∩ p2.2).Nonempty := ⟨z2, Finset.mem_inter.mpr ⟨hz2a, hz2b⟩⟩
      dsimp [fwd] at heq
      rw [dif_pos hne1, dif_pos hne2] at heq
      set x1 := (p1.1 ∩ p1.2).min' hne1
      set x2 := (p2.1 ∩ p2.2).min' hne2
      have hx1m : x1 ∈ p1.1 ∩ p1.2 := Finset.min'_mem _ hne1
      have hx2m : x2 ∈ p2.1 ∩ p2.2 := Finset.min'_mem _ hne2
      obtain ⟨hx1a, hx1b⟩ := Finset.mem_inter.mp hx1m
      obtain ⟨hx2a, hx2b⟩ := Finset.mem_inter.mp hx2m
      have hx_eq : x1 = x2 := congrArg Prod.fst heq
      have he1 : p1.1.erase x1 = p2.1.erase x2 := congrArg (fun q => q.2.1) heq
      have he2 : p1.2.erase x1 = p2.2.erase x2 := congrArg (fun q => q.2.2) heq
      ext1
      · rw [← Finset.insert_erase hx1a, ← Finset.insert_erase hx2a, he1, hx_eq]
      · rw [← Finset.insert_erase hx1b, ← Finset.insert_erase hx2b, he2, hx_eq]
  have hT_card : Target.card = n * (Nat.choose n (s - 1) * Nat.choose n (s - 1)) := by
    simp [Target, Finset.card_product, Finset.card_powersetCard, Fintype.card_fin]
  have hch_le : Nat.choose n (s - 1) ≤ n ^ (s - 1) := choose_le_pow_small n (s - 1) (by omega)
  have hmul_le : n * (Nat.choose n (s - 1) * Nat.choose n (s - 1)) ≤ n * (n ^ (s - 1) * n ^ (s - 1)) :=
    Nat.mul_le_mul_left n (Nat.mul_le_mul hch_le hch_le)
  have hpow_eq : n * (n ^ (s - 1) * n ^ (s - 1)) = n ^ (2 * s - 1) := by
    have hexp : 1 + (s - 1) + (s - 1) = 2 * s - 1 := by omega
    calc n * (n ^ (s - 1) * n ^ (s - 1))
        = n ^ 1 * n ^ (s - 1) * n ^ (s - 1) := by ring
      _ = n ^ (1 + (s - 1) + (s - 1)) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ = n ^ (2 * s - 1) := by rw [hexp]
  exact hcard_le.trans (hT_card.le.trans (hmul_le.trans hpow_eq.le))

/-- Simple upper bound on `|T.evalQ bulkScale a b|` over `a, b < T.nf`. -/
def typeEntryBound (bulkScale : Nat) (T : TypeSOSCert) : Nat :=
  ((List.range T.nf).map (fun a =>
    ((List.range T.nf).map (fun b => (T.evalQ bulkScale a b).natAbs)).sum)).sum

private lemma nat_le_list_sum : ∀ {x : Nat} {xs : List Nat}, x ∈ xs → x ≤ xs.sum
  | _, [], h => by simp at h
  | x, y :: ys, h => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · omega
    · have ih := nat_le_list_sum hmem; omega

private lemma evalQ_le_typeEntryBound (bulkScale : Nat) (T : TypeSOSCert)
    {a b : Nat} (ha : a < T.nf) (hb : b < T.nf) :
    T.evalQ bulkScale a b ≤ (typeEntryBound bulkScale T : Int) := by
  have h1 : (T.evalQ bulkScale a b).natAbs ≤
      ((List.range T.nf).map (fun x => (T.evalQ bulkScale a x).natAbs)).sum :=
    nat_le_list_sum (List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩)
  have h2 : ((List.range T.nf).map (fun x => (T.evalQ bulkScale a x).natAbs)).sum ≤
      typeEntryBound bulkScale T :=
    nat_le_list_sum (List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩)
  have h3 : T.evalQ bulkScale a b ≤ ((T.evalQ bulkScale a b).natAbs : Int) := Int.le_natAbs
  exact le_trans h3 (by exact_mod_cast Nat.le_trans h1 h2)

/-- Exact finite-`n` reindexing between `8`-vertex induced subgraphs `G₀|_U` and global disjoint
petal pairs `(A₁, A₂)` over global root embeddings `Θ : Fin T.k → Fin n`. -/
private lemma sum_powersetCard8_graphTypeTerm_eq {C : Canon8Cert} {T : TypeSOSCert}
    (hC : C.valid = true) (hT : T.valid C = true) (bulkScale : Nat)
    {n : Nat} (G₀ : SimpleGraph (Fin n)) :
    open Classical in
    (∑ U ∈ Finset.powersetCard 8 (Finset.univ : Finset (Fin n)),
      if hU : U.card = 8 then
        graphTypeTerm bulkScale T (G₀.comap (U.orderEmbOfFin hU).toEmbedding)
      else 0) =
    ∑ Θ ∈ (Finset.univ : Finset (Fin T.k → Fin n)).filter (isRootEmbed T G₀),
      let R_rem := Finset.univ \ Finset.image Θ Finset.univ
      let P_s := Finset.powersetCard T.s R_rem
      ∑ p ∈ (P_s ×ˢ P_s).filter (fun p => Disjoint p.1 p.2),
        T.evalQ bulkScale (graphFlagIdx T G₀ Θ p.1) (graphFlagIdx T G₀ Θ p.2) := by
  classical
  obtain ⟨_, hk2s, _, _, _⟩ := tauMask_lt_of_valid hC hT
  let U8 := Finset.powersetCard 8 (Finset.univ : Finset (Fin n))
  -- Rewrite `dite` on `U ∈ U8` using `Finset.mem_powersetCard`:
  have hlhs_clean :
      (∑ U ∈ U8,
        if hU : U.card = 8 then
          graphTypeTerm bulkScale T (G₀.comap (U.orderEmbOfFin hU).toEmbedding)
        else 0) =
      ∑ U ∈ U8.attach,
        graphTypeTerm bulkScale T
          (G₀.comap (U.1.orderEmbOfFin (Finset.mem_powersetCard.mp U.2).2).toEmbedding) := by
    rw [← Finset.sum_attach U8]
    refine Finset.sum_congr rfl (fun U _ => ?_)
    exact dif_pos (Finset.mem_powersetCard.mp U.2).2
  rw [hlhs_clean]
  unfold graphTypeTerm
  -- Flatten both sides into sigma finsets and exhibit the explicit bijection:
  let L_sig := (U8.attach.sigma (fun U =>
    (Finset.univ : Finset (Fin T.k → Fin 8)).filter
      (isRootEmbed T (G₀.comap (U.1.orderEmbOfFin (Finset.mem_powersetCard.mp U.2).2).toEmbedding)))).sigma
    (fun Uθ => Finset.powersetCard T.s (Finset.univ \ Finset.image Uθ.2 Finset.univ))
  let R_sig := ((Finset.univ : Finset (Fin T.k → Fin n)).filter (isRootEmbed T G₀)).sigma
    (fun Θ =>
      let P_s := Finset.powersetCard T.s (Finset.univ \ Finset.image Θ Finset.univ)
      (P_s ×ˢ P_s).filter (fun p => Disjoint p.1 p.2))
  rw [Finset.sum_sigma', Finset.sum_sigma']
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun x _ =>
      let U := x.1.1
      let θ := x.1.2
      let S₁ := x.2
      let ι := (U.1.orderEmbOfFin (Finset.mem_powersetCard.mp U.2).2).toEmbedding
      let rem8 : Finset (Fin 8) := Finset.univ \ Finset.image θ Finset.univ
      ⟨ι ∘ θ, (S₁.map ι, (rem8 \ S₁).map ι)⟩)
    ?_ ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨⟨U, θ⟩, S₁⟩
    simp only [L_sig, Finset.mem_sigma, Finset.mem_attach, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_powersetCard] at hx
    rcases hx with ⟨hθ, hS₁_sub, hS₁_card⟩
    let hU8 := (Finset.mem_powersetCard.mp U.2).2
    let ι := (U.1.orderEmbOfFin hU8).toEmbedding
    let rem8 : Finset (Fin 8) := Finset.univ \ Finset.image θ Finset.univ
    have hΘ : isRootEmbed T G₀ (ι ∘ θ) :=
      ⟨ι.injective.comp hθ.1, fun i j => hθ.2 i j⟩
    have hrem8_card : rem8.card = 2 * T.s := by
      dsimp [rem8]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ hθ.1,
        Finset.card_univ, Fintype.card_fin]
      omega
    have hS₂_card : (rem8 \ S₁).card = T.s := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS₁_sub, hrem8_card, hS₁_card]
      omega
    have hdisj_im : ∀ S ⊆ rem8, S.map ι ⊆ Finset.univ \ Finset.image (ι ∘ θ) Finset.univ := by
      intro S hS y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
      have hz_rem := hS hz
      simp only [rem8, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at hz_rem ⊢
      rintro ⟨i, hi⟩
      exact hz_rem ⟨i, ι.injective hi⟩
    have hdisj12 : Disjoint (S₁.map ι) ((rem8 \ S₁).map ι) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨z1, hz1, rfl⟩ := Finset.mem_map.mp hy1
      obtain ⟨z2, hz2, heq⟩ := Finset.mem_map.mp hy2
      cases ι.injective heq
      exact Finset.disjoint_left.mp Finset.disjoint_sdiff hz1 hz2
    simp only [R_sig, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_powersetCard]
    exact ⟨hΘ, ⟨⟨hdisj_im S₁ hS₁_sub, (Finset.card_map ι).trans hS₁_card⟩,
                ⟨hdisj_im (rem8 \ S₁) Finset.sdiff_subset, (Finset.card_map ι).trans hS₂_card⟩⟩,
           hdisj12⟩
  · intro x1 hx1 x2 hx2 heq
    rcases x1 with ⟨⟨U1, θ1⟩, S1⟩
    rcases x2 with ⟨⟨U2, θ2⟩, S2⟩
    simp only [L_sig, Finset.mem_sigma, Finset.mem_attach, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_powersetCard] at hx1 hx2
    let hU1 := (Finset.mem_powersetCard.mp U1.2).2
    let hU2 := (Finset.mem_powersetCard.mp U2.2).2
    let ι1 := (U1.1.orderEmbOfFin hU1).toEmbedding
    let ι2 := (U2.1.orderEmbOfFin hU2).toEmbedding
    have hΘ_eq : ι1 ∘ θ1 = ι2 ∘ θ2 := congrArg Sigma.fst heq
    have hAB_eq := congrArg Sigma.snd heq
    have hA1_eq := congrArg Prod.fst hAB_eq
    have hA2_eq := congrArg Prod.snd hAB_eq
    dsimp only at hA1_eq hA2_eq
    -- Notice `U = image (ι ∘ θ) univ ∪ S.map ι ∪ ((rem8 \ S).map ι)`!
    have hU_recover : ∀ (U : {x // x ∈ U8}) (θ : Fin T.k → Fin 8) (S : Finset (Fin 8)),
        S ⊆ Finset.univ \ Finset.image θ Finset.univ →
        let ι := (U.1.orderEmbOfFin (Finset.mem_powersetCard.mp U.2).2).toEmbedding
        U.1 = Finset.image (ι ∘ θ) Finset.univ ∪ S.map ι ∪
          ((Finset.univ \ Finset.image θ Finset.univ) \ S).map ι := by
      intro U θ S hS_sub ι
      have hunion8 : (Finset.univ : Finset (Fin 8)) =
          Finset.image θ Finset.univ ∪ (S ∪ ((Finset.univ \ Finset.image θ Finset.univ) \ S)) := by
        rw [Finset.union_sdiff_of_subset hS_sub, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      ext v
      constructor
      · intro hv
        have hrng : v ∈ Set.range (U.1.orderEmbOfFin (Finset.mem_powersetCard.mp U.2).2) := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hv
        obtain ⟨z, rfl⟩ := hrng
        have hz : z ∈ (Finset.univ : Finset (Fin 8)) := Finset.mem_univ z
        rw [hunion8] at hz
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_map, Function.comp_apply] at hz ⊢
        rcases hz with ⟨i, rfl⟩ | (hzS | hzR)
        · exact Or.inl (Or.inl ⟨i, rfl⟩)
        · exact Or.inl (Or.inr ⟨z, hzS, rfl⟩)
        · exact Or.inr ⟨z, hzR, rfl⟩
      · intro hv
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_map, Function.comp_apply] at hv
        rcases hv with (⟨i, rfl⟩ | ⟨z, _, rfl⟩) | ⟨z, _, rfl⟩ <;>
          exact Finset.orderEmbOfFin_mem U.1 _ _
    have hU1_eq := hU_recover U1 θ1 S1 hx1.2.1
    have hU2_eq := hU_recover U2 θ2 S2 hx2.2.1
    dsimp only at hU1_eq hU2_eq
    have hU_sub_eq : U1 = U2 := Subtype.ext (by rw [hU1_eq, hU2_eq, hΘ_eq, hA1_eq, hA2_eq])
    subst hU_sub_eq
    have hθ_eq : θ1 = θ2 := by
      funext i
      exact ι1.injective (congrFun hΘ_eq i)
    subst hθ_eq
    have hS_eq : S1 = S2 := Finset.map_injective ι1 hA1_eq
    subst hS_eq
    rfl
  · intro y hy
    rcases y with ⟨Θ, ⟨A₁, A₂⟩⟩
    simp only [R_sig, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_powersetCard] at hy
    rcases hy with ⟨hΘ, ⟨⟨hA1_sub, hA1_c⟩, ⟨hA2_sub, hA2_c⟩⟩, hdisj12⟩
    let W := Finset.image Θ Finset.univ
    have hdisj_W1 : Disjoint W A₁ := Finset.disjoint_left.mpr (fun x hxW hx1 =>
      (Finset.mem_sdiff.mp (hA1_sub hx1)).2 hxW)
    have hdisj_W2 : Disjoint W A₂ := Finset.disjoint_left.mpr (fun x hxW hx2 =>
      (Finset.mem_sdiff.mp (hA2_sub hx2)).2 hxW)
    let U := W ∪ A₁ ∪ A₂
    have hW_c : W.card = T.k := (Finset.card_image_of_injective _ hΘ.1).trans (by simp)
    have hdisj_WA1_A2 : Disjoint (W ∪ A₁) A₂ := Finset.disjoint_union_left.mpr ⟨hdisj_W2, hdisj12⟩
    have hU_c : U.card = 8 := by
      dsimp [U]
      rw [Finset.card_union_of_disjoint hdisj_WA1_A2, Finset.card_union_of_disjoint hdisj_W1,
        hW_c, hA1_c, hA2_c]
      omega
    have hU_mem : U ∈ U8 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU_c⟩
    let U_att : {x // x ∈ U8} := ⟨U, hU_mem⟩
    let embU := U.orderEmbOfFin hU_c
    let ι := embU.toEmbedding
    have hΘ_in_U : ∀ i : Fin T.k, ∃ z : Fin 8, ι z = Θ i := by
      intro i
      have hmem : Θ i ∈ Set.range embU := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (Finset.subset_union_left (Finset.subset_union_left (Finset.mem_image_of_mem Θ (Finset.mem_univ i))))
      obtain ⟨z, hz⟩ := hmem
      exact ⟨z, hz⟩
    let θ (i : Fin T.k) : Fin 8 := (hΘ_in_U i).choose
    have hθ_spec : ∀ i : Fin T.k, ι (θ i) = Θ i := fun i => (hΘ_in_U i).choose_spec
    have hιθ : ι ∘ θ = Θ := funext hθ_spec
    let S₁ : Finset (Fin 8) := Finset.univ.filter (fun z => ι z ∈ A₁)
    have hS₁_map : S₁.map ι = A₁ := by
      ext v
      simp only [S₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hv
        have hvU : v ∈ Set.range embU := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr (Finset.subset_union_left (Finset.subset_union_right hv))
        obtain ⟨z, hz⟩ := hvU
        exact ⟨z, by change embU z ∈ A₁; rw [hz]; exact hv, hz⟩
    let rem8 : Finset (Fin 8) := Finset.univ \ Finset.image θ Finset.univ
    have hS₁_sub : S₁ ⊆ rem8 := by
      intro z hz
      simp only [S₁, rem8, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_image] at hz ⊢
      rintro ⟨i, rfl⟩
      have hW_mem : Θ i ∈ W := Finset.mem_image_of_mem Θ (Finset.mem_univ i)
      rw [← hθ_spec i] at hW_mem
      exact Finset.disjoint_left.mp hdisj_W1 hW_mem hz
    have hrem8_sdiff_map : (rem8 \ S₁).map ι = A₂ := by
      ext v
      simp only [rem8, S₁, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨z, ⟨hz_not_θ, hz_not_A1⟩, rfl⟩
        have hvU : ι z ∈ U := Finset.orderEmbOfFin_mem U hU_c z
        simp only [U, W, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hvU
        rcases hvU with (⟨i, hi⟩ | h1) | h2
        · exfalso; apply hz_not_θ; refine ⟨i, ι.injective (by rw [hθ_spec, hi])⟩
        · exact False.elim (hz_not_A1 h1)
        · exact h2
      · intro hv2
        have hvU : v ∈ Set.range embU := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr (Finset.subset_union_right hv2)
        obtain ⟨z, hz⟩ := hvU
        have hιz : ι z = v := hz
        refine ⟨z, ⟨?_, ?_⟩, hιz⟩
        · rintro ⟨i, rfl⟩
          have hw : Θ i ∈ W := Finset.mem_image_of_mem Θ (Finset.mem_univ i)
          rw [← hθ_spec i, hιz] at hw
          exact Finset.disjoint_left.mp hdisj_W2 hw hv2
        · intro h1
          rw [hιz] at h1
          exact Finset.disjoint_left.mp hdisj12 h1 hv2
    refine ⟨⟨⟨U_att, θ⟩, S₁⟩, ?_, ?_⟩
    · simp only [L_sig, Finset.mem_sigma, Finset.mem_attach, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_powersetCard]
      refine ⟨⟨fun i j hij => hΘ.1 (by rw [← hθ_spec i, ← hθ_spec j, hij]),
              fun i j => by change G₀.Adj (ι (θ i)) (ι (θ j)) ↔ _; rw [hθ_spec, hθ_spec]; exact hΘ.2 i j⟩,
              hS₁_sub, ?_⟩
      have hc := Finset.card_map ι (s := S₁)
      rw [hS₁_map] at hc
      exact hc.symm.trans hA1_c
    · exact Sigma.ext hιθ (heq_of_eq (Prod.ext hS₁_map hrem8_sdiff_map))
  · intro x hx
    rcases x with ⟨⟨U, θ⟩, S₁⟩
    let ι := U.1.orderEmbOfFin (Finset.mem_powersetCard.mp U.2).2
    dsimp only
    rw [← graphFlagIdx_of_orderEmb T G₀ ι θ S₁,
      ← graphFlagIdx_of_orderEmb T G₀ ι θ ((Finset.univ \ Finset.image θ Finset.univ) \ S₁)]
    rfl

/-- Lower bound on the global `8`-subset flag sum of type `T`: the full square sum is `≥ 0` by SOS,
leaving at most `typeEntryBound * n ^ 7` from overlapping petal pairs! -/
private lemma sum_powersetCard8_graphTypeTerm_ge {C : Canon8Cert} {T : TypeSOSCert}
    (hC : C.valid = true) (hT : T.valid C = true) (bulkScale : Nat)
    {n : Nat} (hn : 8 ≤ n) (G₀ : SimpleGraph (Fin n)) :
    open Classical in
    - ((typeEntryBound bulkScale T : Int) * ((n ^ 7 : Nat) : Int)) ≤
      ∑ U ∈ Finset.powersetCard 8 (Finset.univ : Finset (Fin n)),
        if hU : U.card = 8 then
          graphTypeTerm bulkScale T (G₀.comap (U.orderEmbOfFin hU).toEmbedding)
        else 0 := by
  classical
  obtain ⟨_, hk2s, hs1, hs4, _⟩ := tauMask_lt_of_valid hC hT
  have hBulk : checkPackedSOS T.nf T.B T.off T.M T.Q_bulk T.sqs = true := by
    unfold TypeSOSCert.valid at hT
    simp only [Bool.and_eq_true] at hT
    rcases hT with ⟨⟨⟨⟨⟨⟨_, hb⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    exact hb
  rw [sum_powersetCard8_graphTypeTerm_eq hC hT bulkScale G₀]
  let E := (Finset.univ : Finset (Fin T.k → Fin n)).filter (isRootEmbed T G₀)
  -- Bound each `Θ ∈ E` from below by `-(typeEntryBound * n ^ (2 * T.s - 1))`!
  have h_each : ∀ Θ ∈ E,
      - ((typeEntryBound bulkScale T : Int) * ((n ^ (2 * T.s - 1) : Nat) : Int)) ≤
        let R_rem := Finset.univ \ Finset.image Θ Finset.univ
        let P_s := Finset.powersetCard T.s R_rem
        ∑ p ∈ (P_s ×ˢ P_s).filter (fun p => Disjoint p.1 p.2),
          T.evalQ bulkScale (graphFlagIdx T G₀ Θ p.1) (graphFlagIdx T G₀ Θ p.2) := by
    intro Θ _
    let R_rem := Finset.univ \ Finset.image Θ Finset.univ
    let P_s := Finset.powersetCard T.s R_rem
    let fl (A : Finset (Fin n)) : Nat := graphFlagIdx T G₀ Θ A
    let term (p : Finset (Fin n) × Finset (Fin n)) : Int := T.evalQ bulkScale (fl p.1) (fl p.2)
    have hsplit := Finset.sum_filter_add_sum_filter_not (P_s ×ˢ P_s) (fun p => Disjoint p.1 p.2) term
    -- Full product sum is `≥ 0`:
    have hfull_nonneg : 0 ≤ ∑ p ∈ P_s ×ˢ P_s, term p := by
      let cnt (a : Nat) : Int := ((P_s.filter (fun A => fl A = a)).card : Int)
      have hprod : ∑ p ∈ P_s ×ˢ P_s, term p =
          ∑ a ∈ Finset.range T.nf, ∑ b ∈ Finset.range T.nf, T.evalQ bulkScale a b * cnt a * cnt b := by
        have hfl_mem : ∀ A ∈ P_s, fl A ∈ Finset.range T.nf := fun A _ =>
          Finset.mem_range.mpr (graphFlagIdx_lt hC hT G₀ Θ A)
        rw [Finset.sum_product]
        have h1 : ∀ A ∈ P_s,
            ∑ B ∈ P_s, T.evalQ bulkScale (fl A) (fl B) =
              ∑ b ∈ Finset.range T.nf, T.evalQ bulkScale (fl A) b * cnt b := by
          intro A _
          rw [← Finset.sum_fiberwise_of_maps_to hfl_mem]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          have hconst : ∀ B ∈ P_s.filter (fun B => fl B = b),
              T.evalQ bulkScale (fl A) (fl B) = T.evalQ bulkScale (fl A) b := by
            intro B hB; rw [(Finset.mem_filter.mp hB).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_fiberwise_of_maps_to hfl_mem]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have hconstA : ∀ A ∈ P_s.filter (fun A => fl A = a),
            (∑ b ∈ Finset.range T.nf, T.evalQ bulkScale (fl A) b * cnt b) =
            (∑ b ∈ Finset.range T.nf, T.evalQ bulkScale a b * cnt b) := by
          intro A hA; rw [(Finset.mem_filter.mp hA).2]
        rw [Finset.sum_congr rfl hconstA, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => by ring)
      rw [hprod]
      exact evalQ_quadForm_nonneg bulkScale hBulk cnt
    -- Overlapping sum is `≤ Over.card * typeEntryBound`:
    let Over := (P_s ×ˢ P_s).filter (fun p => ¬ Disjoint p.1 p.2)
    have hover_le : ∑ p ∈ Over, term p ≤
        (typeEntryBound bulkScale T : Int) * ((n ^ (2 * T.s - 1) : Nat) : Int) := by
      have hpt : ∀ p ∈ Over, term p ≤ (typeEntryBound bulkScale T : Int) := fun p _ =>
        evalQ_le_typeEntryBound bulkScale T (graphFlagIdx_lt hC hT G₀ Θ p.1) (graphFlagIdx_lt hC hT G₀ Θ p.2)
      have h1 : ∑ p ∈ Over, term p ≤ ∑ _ ∈ Over, (typeEntryBound bulkScale T : Int) :=
        Finset.sum_le_sum hpt
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard_ov : (Over.card : Int) ≤ ((n ^ (2 * T.s - 1) : Nat) : Int) := by
        exact_mod_cast overlapping_pairs_card_le (by omega) R_rem hs1 hs4
      have h2 : (Over.card : Int) * (typeEntryBound bulkScale T : Int) ≤
          ((n ^ (2 * T.s - 1) : Nat) : Int) * (typeEntryBound bulkScale T : Int) :=
        mul_le_mul_of_nonneg_right hcard_ov (Nat.cast_nonneg _)
      linarith
    dsimp only
    change _ ≤ ∑ p ∈ (P_s ×ˢ P_s).filter (fun p => Disjoint p.1 p.2), term p
    linarith
  have hsum_ge := Finset.sum_le_sum h_each
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
  have hE_card : E.card ≤ n ^ T.k := by
    have hle : E.card ≤ (Finset.univ : Finset (Fin T.k → Fin n)).card := Finset.card_filter_le _ _
    simpa [Fintype.card_fin] using hle
  have hprod_pow : E.card * n ^ (2 * T.s - 1) ≤ n ^ 7 := by
    calc E.card * n ^ (2 * T.s - 1)
        ≤ n ^ T.k * n ^ (2 * T.s - 1) := Nat.mul_le_mul_right _ hE_card
      _ = n ^ (T.k + (2 * T.s - 1)) := (Nat.pow_add n T.k (2 * T.s - 1)).symm
      _ = n ^ 7 := by congr 1; omega
  have hprod_int : ((E.card : Int) * ((n ^ (2 * T.s - 1) : Nat) : Int)) * (typeEntryBound bulkScale T : Int) ≤
      ((n ^ 7 : Nat) : Int) * (typeEntryBound bulkScale T : Int) := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast hprod_pow
  linarith

/-- Total finite-`n` error constant across all active types in `cert`. -/
def certErrorNat (cert : FlagSOSCert) : Nat :=
  (cert.allTypes.map (typeEntryBound cert.bulkScale)).sum

/-- **Main Finite-`n` Flag-Algebra Upper Bound**: any valid pure-kernel `FlagSOSCert` implies
`maxEdgeInducibilityDensity 5 5 n ≤ 45 / 128 + C_ub / (n - 7)` for every `n ≥ 8`. -/
theorem maxEdgeInducibilityDensity_55_le_of_cert {C : Canon8Cert} {cert : FlagSOSCert}
    (hC : C.valid = true) (h46 : checkCanonTables46 C = true)
    (hHdr : cert.validHeader C = true) (hOrbs : checkOrbitRange C cert 0 6178 = true) :
    let C_ub : ℝ := (1792 * (certErrorNat cert : ℝ) * 7741440) / (896 * (cert.D_cert : ℝ))
    ∀ {n : Nat}, 8 ≤ n →
      maxEdgeInducibilityDensity 5 5 n ≤ (45 : ℝ) / 128 + C_ub / ((n : ℝ) - 7) := by
  classical
  intro C_ub n hn
  have hD_pos : 0 < cert.D_cert := by
    unfold FlagSOSCert.validHeader at hHdr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hHdr
    exact hHdr.1.1.1.1.1.1
  have hT_all : ∀ T ∈ cert.allTypes, T.valid C = true := by
    unfold FlagSOSCert.validHeader at hHdr
    simp only [Bool.and_eq_true, List.all_eq_true] at hHdr
    rcases hHdr with ⟨⟨⟨⟨⟨⟨_, h0⟩, h2⟩, h4⟩, h6⟩, _⟩, _⟩
    intro T hT
    unfold FlagSOSCert.allTypes at hT
    simp only [List.mem_append] at hT
    rcases hT with ((h | h) | h) | h
    · cases hc : cert.type0 with | none => simp [hc] at h | some T0 => simp [hc] at h h0; subst h; exact h0.2
    · cases hc : cert.type2 with | none => simp [hc] at h | some T2 => simp [hc] at h h2; subst h; exact h2.2
    · exact (h4 T h).2
    · exact (h6 T h).2
  apply maxEdgeInducibilityDensity_le_of_forall
  intro G
  let U8 := Finset.powersetCard 8 (Finset.univ : Finset (Fin n))
  -- 1. Pointwise 8-subset inequality for every `U ∈ U8`:
  have hU_ineq : ∀ U ∈ U8,
      (if hU : U.card = 8 then
        16 * (cert.D_cert : Int) * (edgeInducibilityCount 5 5 (G.comap (U.orderEmbOfFin hU).toEmbedding) : Int) +
        896 * (cert.allTypes.map (fun T =>
          graphTypeTerm cert.bulkScale T (G.comap (U.orderEmbOfFin hU).toEmbedding) +
          graphTypeTerm cert.bulkScale T ((Gᶜ).comap (U.orderEmbOfFin hU).toEmbedding))).sum
       else 0) ≤ 315 * (cert.D_cert : Int) := by
    intro U hU_mem
    have hU : U.card = 8 := (Finset.mem_powersetCard.mp hU_mem).2
    rw [dif_pos hU]
    let ι := (U.orderEmbOfFin hU).toEmbedding
    let H_U := G.comap ι
    have hcompl_U : H_Uᶜ = (Gᶜ).comap ι := by
      ext a b
      change (a ≠ b ∧ ¬ G.Adj (ι a) (ι b)) ↔ (ι a ≠ ι b ∧ ¬ G.Adj (ι a) (ι b))
      exact and_congr_left (fun _ => not_congr ι.injective.eq_iff.symm)
    rw [← hcompl_U]
    obtain ⟨i8, hi8, hm8_lt, hiso8⟩ := Canon8Cert.sound hC H_U
    set m8 := C.orb8.lookup 0 i8
    rw [edgeInducibilityCount_55_eq_maskCount55_of_iso_or_compl hiso8,
      ← evalOrbitQuad_eq_graphSum_of_iso_or_compl hC h46 hHdr hm8_lt hiso8]
    unfold checkOrbitRange at hOrbs
    simp only [List.all_eq_true, List.mem_range, Nat.zero_add, decide_eq_true_eq] at hOrbs
    exact hOrbs i8 hi8
  -- 2. Sum over all `U ∈ U8`:
  have hsum_U := Finset.sum_le_sum hU_ineq
  have hrhs_U : ∑ _ ∈ U8, (315 * (cert.D_cert : Int)) = (Nat.choose n 8 : Int) * (315 * (cert.D_cert : Int)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : U8.card = Nat.choose n 8 := by simp [U8, Finset.card_powersetCard, Fintype.card_fin]
    rw [hc]
  rw [hrhs_U] at hsum_U
  -- Split LHS sum into `edgeInducibilityCount` part and `graphTypeTerm` part:
  have hlhs_split :
      (∑ U ∈ U8,
        if hU : U.card = 8 then
          16 * (cert.D_cert : Int) * (edgeInducibilityCount 5 5 (G.comap (U.orderEmbOfFin hU).toEmbedding) : Int) +
          896 * (cert.allTypes.map (fun T =>
            graphTypeTerm cert.bulkScale T (G.comap (U.orderEmbOfFin hU).toEmbedding) +
            graphTypeTerm cert.bulkScale T ((Gᶜ).comap (U.orderEmbOfFin hU).toEmbedding))).sum
        else 0) =
      16 * (cert.D_cert : Int) *
        ((∑ U ∈ U8, if hU : U.card = 8 then
            edgeInducibilityCount 5 5 (G.comap (U.orderEmbOfFin hU).toEmbedding) else 0 : Nat) : Int) +
      896 * (∑ U ∈ U8,
        if hU : U.card = 8 then
          (cert.allTypes.map (fun T =>
            graphTypeTerm cert.bulkScale T (G.comap (U.orderEmbOfFin hU).toEmbedding) +
            graphTypeTerm cert.bulkScale T ((Gᶜ).comap (U.orderEmbOfFin hU).toEmbedding))).sum
        else 0) := by
    rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun U hUm => ?_)
    have hU : U.card = 8 := (Finset.mem_powersetCard.mp hUm).2
    simp [hU]
  rw [hlhs_split, ← choose_sub_mul_edgeInducibilityCount_55 G] at hsum_U
  -- Lower bound the flag sum over `U ∈ U8` by `- 2 * certErrorNat cert * n ^ 7`:
  have hflag_ge :
      - (2 * (certErrorNat cert : Int) * ((n ^ 7 : Nat) : Int)) ≤
      ∑ U ∈ U8,
        if hU : U.card = 8 then
          (cert.allTypes.map (fun T =>
            graphTypeTerm cert.bulkScale T (G.comap (U.orderEmbOfFin hU).toEmbedding) +
            graphTypeTerm cert.bulkScale T ((Gᶜ).comap (U.orderEmbOfFin hU).toEmbedding))).sum
        else 0 := by
    -- Exchange `∑ U ∈ U8` and `cert.allTypes.map.sum`:
    have hexch : ∀ (ts : List TypeSOSCert), (∀ T ∈ ts, T.valid C = true) →
        - (2 * ((ts.map (typeEntryBound cert.bulkScale)).sum : Nat) * ((n ^ 7 : Nat) : Int)) ≤
        ∑ U ∈ U8,
          if hU : U.card = 8 then
            (ts.map (fun T =>
              graphTypeTerm cert.bulkScale T (G.comap (U.orderEmbOfFin hU).toEmbedding) +
              graphTypeTerm cert.bulkScale T ((Gᶜ).comap (U.orderEmbOfFin hU).toEmbedding))).sum
          else 0 := by
      intro ts hts
      induction ts with
      | nil =>
        simp
      | cons T rest ih =>
        have hTv : T.valid C = true := hts T List.mem_cons_self
        have ih_rest := ih (fun T' h' => hts T' (List.mem_cons_of_mem T h'))
        have hsplit_cons :
            (∑ U ∈ U8,
              if hU : U.card = 8 then
                (((T :: rest).map (fun T' =>
                  graphTypeTerm cert.bulkScale T' (G.comap (U.orderEmbOfFin hU).toEmbedding) +
                  graphTypeTerm cert.bulkScale T' ((Gᶜ).comap (U.orderEmbOfFin hU).toEmbedding))).sum)
              else 0) =
            (∑ U ∈ U8, if hU : U.card = 8 then
              graphTypeTerm cert.bulkScale T (G.comap (U.orderEmbOfFin hU).toEmbedding) else 0) +
            (∑ U ∈ U8, if hU : U.card = 8 then
              graphTypeTerm cert.bulkScale T ((Gᶜ).comap (U.orderEmbOfFin hU).toEmbedding) else 0) +
            (∑ U ∈ U8, if hU : U.card = 8 then
              (rest.map (fun T' =>
                graphTypeTerm cert.bulkScale T' (G.comap (U.orderEmbOfFin hU).toEmbedding) +
                graphTypeTerm cert.bulkScale T' ((Gᶜ).comap (U.orderEmbOfFin hU).toEmbedding))).sum
              else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun U hUm => ?_)
          have hU : U.card = 8 := (Finset.mem_powersetCard.mp hUm).2
          simp [hU]
        rw [hsplit_cons]
        have hG1 := sum_powersetCard8_graphTypeTerm_ge hC hTv cert.bulkScale hn G
        have hG2 := sum_powersetCard8_graphTypeTerm_ge hC hTv cert.bulkScale hn (Gᶜ)
        simp only [List.map_cons, List.sum_cons, Nat.cast_add] at ih_rest ⊢
        linarith
    exact hexch cert.allTypes hT_all
  -- Combine `hsum_U` and `hflag_ge` in `Int`, multiply by `56`, and divide over `ℝ`:
  have hint_main :
      896 * (cert.D_cert : Int) * ((Nat.choose (n - 5) 3 * edgeInducibilityCount 5 5 G : Nat) : Int) ≤
      315 * (cert.D_cert : Int) * ((56 * Nat.choose n 8 : Nat) : Int) +
      56 * 1792 * (certErrorNat cert : Int) * ((n ^ 7 : Nat) : Int) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hsum_U ⊢
    linarith
  rw [fifty_six_mul_choose_eight n] at hint_main
  have hreal_main :
      896 * (cert.D_cert : ℝ) * ((Nat.choose (n - 5) 3 : ℝ) * (edgeInducibilityCount 5 5 G : ℝ)) ≤
      315 * (cert.D_cert : ℝ) * ((Nat.choose n 5 : ℝ) * (Nat.choose (n - 5) 3 : ℝ)) +
      56 * 1792 * (certErrorNat cert : ℝ) * ((n : ℝ) ^ 7) := by
    exact_mod_cast hint_main
  -- Positivity of `Nat.choose n 5`, `Nat.choose (n - 5) 3`, `Nat.choose n 8`, `n - 7`:
  have hch8_pos : (0 : ℝ) < (Nat.choose n 8 : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  have h56_eq : (56 : ℝ) * (Nat.choose n 8 : ℝ) = (Nat.choose n 5 : ℝ) * (Nat.choose (n - 5) 3 : ℝ) := by
    exact_mod_cast fifty_six_mul_choose_eight n
  have hprod_pos : (0 : ℝ) < (Nat.choose n 5 : ℝ) * (Nat.choose (n - 5) 3 : ℝ) := by linarith
  have hch5_pos : (0 : ℝ) < (Nat.choose n 5 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 5 ≤ n)
  have hch3_pos : (0 : ℝ) < (Nat.choose (n - 5) 3 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 3 ≤ n - 5)
  have hD_rpos : (0 : ℝ) < (cert.D_cert : ℝ) := by exact_mod_cast hD_pos
  have hnm7_pos : (0 : ℝ) < (n : ℝ) - 7 := by
    have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow7_real : ((n : ℝ) ^ 7) * ((n : ℝ) - 7) ≤ 7741440 * (Nat.choose n 8 : ℝ) := by
    have hnat := pow7_mul_sub7_le_choose8 hn
    have hcast : ((n : ℝ) ^ 7) * ((n - 7 : Nat) : ℝ) ≤ 7741440 * (Nat.choose n 8 : ℝ) := by
      exact_mod_cast hnat
    have hsub_cast : ((n - 7 : Nat) : ℝ) = (n : ℝ) - 7 := Nat.cast_sub (by omega : 7 ≤ n)
    rwa [hsub_cast] at hcast
  unfold edgeInducibilityDensity
  -- Divide `hreal_main` by `896 * cert.D_cert * C(n, 5) * C(n - 5, 3) > 0`:
  have hden_pos : (0 : ℝ) < 896 * (cert.D_cert : ℝ) * ((Nat.choose n 5 : ℝ) * (Nat.choose (n - 5) 3 : ℝ)) := by
    positivity
  have hdiv1 :
      (edgeInducibilityCount 5 5 G : ℝ) / (Nat.choose n 5 : ℝ) ≤
      (45 : ℝ) / 128 +
        (56 * 1792 * (certErrorNat cert : ℝ) * ((n : ℝ) ^ 7)) /
          (896 * (cert.D_cert : ℝ) * (56 * (Nat.choose n 8 : ℝ))) := by
    rw [h56_eq]
    have hlhs_eq :
        (edgeInducibilityCount 5 5 G : ℝ) / (Nat.choose n 5 : ℝ) =
        (896 * (cert.D_cert : ℝ) * ((Nat.choose (n - 5) 3 : ℝ) * (edgeInducibilityCount 5 5 G : ℝ))) /
          (896 * (cert.D_cert : ℝ) * ((Nat.choose n 5 : ℝ) * (Nat.choose (n - 5) 3 : ℝ))) := by
      field_simp
    have hrhs_eq :
        (45 : ℝ) / 128 +
          (56 * 1792 * (certErrorNat cert : ℝ) * ((n : ℝ) ^ 7)) /
            (896 * (cert.D_cert : ℝ) * ((Nat.choose n 5 : ℝ) * (Nat.choose (n - 5) 3 : ℝ))) =
        (315 * (cert.D_cert : ℝ) * ((Nat.choose n 5 : ℝ) * (Nat.choose (n - 5) 3 : ℝ)) +
          56 * 1792 * (certErrorNat cert : ℝ) * ((n : ℝ) ^ 7)) /
          (896 * (cert.D_cert : ℝ) * ((Nat.choose n 5 : ℝ) * (Nat.choose (n - 5) 3 : ℝ))) := by
      field_simp
      ring
    rw [hlhs_eq, hrhs_eq]
    exact div_le_div_of_nonneg_right hreal_main hden_pos.le
  suffices herr_bd :
      (56 * 1792 * (certErrorNat cert : ℝ) * ((n : ℝ) ^ 7)) /
        (896 * (cert.D_cert : ℝ) * (56 * (Nat.choose n 8 : ℝ))) ≤
      C_ub / ((n : ℝ) - 7) by linarith
  dsimp only [C_ub]
  -- Bound `(n : ℝ) ^ 7 / (Nat.choose n 8 : ℝ) ≤ 7741440 / ((n : ℝ) - 7)`:
  have herr_ratio : ((n : ℝ) ^ 7) / (Nat.choose n 8 : ℝ) ≤ 7741440 / ((n : ℝ) - 7) := by
    rw [div_le_div_iff₀ hch8_pos hnm7_pos]
    linarith
  have hrewrite_L :
      (56 * 1792 * (certErrorNat cert : ℝ) * ((n : ℝ) ^ 7)) /
        (896 * (cert.D_cert : ℝ) * (56 * (Nat.choose n 8 : ℝ))) =
      ((1792 * (certErrorNat cert : ℝ)) / (896 * (cert.D_cert : ℝ))) *
        (((n : ℝ) ^ 7) / (Nat.choose n 8 : ℝ)) := by
    field_simp
  have hrewrite_R :
      ((1792 * (certErrorNat cert : ℝ) * 7741440) / (896 * (cert.D_cert : ℝ))) / ((n : ℝ) - 7) =
      ((1792 * (certErrorNat cert : ℝ)) / (896 * (cert.D_cert : ℝ))) *
        (7741440 / ((n : ℝ) - 7)) := by
    field_simp
  rw [hrewrite_L, hrewrite_R]
  exact mul_le_mul_of_nonneg_left herr_ratio (by positivity)

/-- **Full Convergence Theorem from Pure-Kernel Certificate**:
`maxEdgeInducibilityDensity 5 5 n → 45 / 128` as `n → ∞`. -/
theorem tendsto_maxEdgeInducibilityDensity_55_of_cert {C : Canon8Cert} {cert : FlagSOSCert}
    (hC : C.valid = true) (h46 : checkCanonTables46 C = true)
    (hHdr : cert.validHeader C = true) (hOrbs : checkOrbitRange C cert 0 6178 = true) :
    Filter.Tendsto (maxEdgeInducibilityDensity 5 5) Filter.atTop (𝓝 ((45 : ℝ) / 128)) :=
  tendsto_maxEdgeInducibilityDensity_55_of_upper _
    (maxEdgeInducibilityDensity_55_le_of_cert hC h46 hHdr hOrbs)

theorem edgeInducibility_55_eq_of_cert {C : Canon8Cert} {cert : FlagSOSCert}
    (hC : C.valid = true) (h46 : checkCanonTables46 C = true)
    (hHdr : cert.validHeader C = true) (hOrbs : checkOrbitRange C cert 0 6178 = true) :
    edgeInducibility 5 5 = (45 : ℝ) / 128 :=
  edgeInducibility_55_eq_of_upper _
    (maxEdgeInducibilityDensity_55_le_of_cert hC h46 hHdr hOrbs)

theorem edgeInducibilityUpper_55_eq_of_cert {C : Canon8Cert} {cert : FlagSOSCert}
    (hC : C.valid = true) (h46 : checkCanonTables46 C = true)
    (hHdr : cert.validHeader C = true) (hOrbs : checkOrbitRange C cert 0 6178 = true) :
    edgeInducibilityUpper 5 5 = (45 : ℝ) / 128 :=
  edgeInducibilityUpper_55_eq_of_upper _
    (maxEdgeInducibilityDensity_55_le_of_cert hC h46 hHdr hOrbs)

end TruthMines.EdgeInducibility55
