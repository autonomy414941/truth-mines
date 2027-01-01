module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TruthMines.Core.Verification.HypercubeFlagChecks

/-!
# Soundness of hypercube edge-mask operations

The existing extraction, population count, and permutation recursions are evaluated
by the pure checker. These exact sum and bit identities, together with the common
facet and pairing incidence tables, connect the checker to graph-theoretic flags.
-/

set_option autoImplicit false
set_option maxRecDepth 2000

@[expose] public section

namespace TruthMines.Core.Verification.HypercubeMask

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

lemma bit_eq (m i : ℕ) : bit m i = (m / 2 ^ i) % 2 := rfl

lemma bit_le_one (m i : ℕ) : bit m i ≤ 1 := by
  rw [bit_eq]; omega

lemma bit_lt_two (m i : ℕ) : bit m i < 2 := by
  rw [bit_eq]; omega

lemma bit_add_pow_of_bit_zero {b x y : ℕ} (hbx : bit b x = 0) :
    bit (2 ^ x + b) y = if y = x then 1 else bit b y := by
  rw [bit_eq] at hbx
  have hpow_pos : ∀ k : ℕ, 0 < 2 ^ k := fun k => pow_pos (by decide) k
  split_ifs with hy
  · subst hy
    rw [bit_eq]
    have h1 : 2 ^ y + b = 2 ^ y * 1 + b := by ring
    rw [h1, Nat.mul_add_div (hpow_pos y)]
    omega
  · rw [bit_eq, bit_eq]
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have hsub : x = y + (x - y) := by omega
      have hmul : 2 ^ x + b = 2 ^ y * 2 ^ (x - y) + b := by
        conv_lhs => rw [hsub, pow_add]
      rw [hmul, Nat.mul_add_div (hpow_pos y)]
      have heven : 2 ^ (x - y) % 2 = 0 := by
        have : x - y = (x - y - 1) + 1 := by omega
        rw [this, pow_succ]; omega
      omega
    · have hb_decomp : b = b % 2 ^ x + (b / 2 ^ (x + 1)) * 2 ^ (x + 1) := by
        have h1 : b = b % 2 ^ x + 2 ^ x * (b / 2 ^ x) := (Nat.mod_add_div b (2 ^ x)).symm
        have h2 : b / 2 ^ x = 2 * (b / 2 ^ (x + 1)) := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul]
          omega
        calc b = b % 2 ^ x + 2 ^ x * (b / 2 ^ x) := h1
          _ = b % 2 ^ x + 2 ^ x * (2 * (b / 2 ^ (x + 1))) := by rw [h2]
          _ = b % 2 ^ x + (b / 2 ^ (x + 1)) * 2 ^ (x + 1) := by rw [pow_succ]; ring
      have hlt_pow : 2 ^ x + b % 2 ^ x < 2 ^ (x + 1) := by
        have hmod : b % 2 ^ x < 2 ^ x := Nat.mod_lt _ (hpow_pos x)
        rw [pow_succ]; omega
      have hsub : y = (x + 1) + (y - (x + 1)) := by omega
      have hdiv_lhs : (2 ^ x + b) / 2 ^ y = (b / 2 ^ (x + 1)) / 2 ^ (y - (x + 1)) := by
        conv_lhs => rw [hsub, pow_add, ← Nat.div_div_eq_div_mul]
        have h1 : (2 ^ x + b) / 2 ^ (x + 1) = b / 2 ^ (x + 1) := by
          conv_lhs => rw [hb_decomp]
          have : 2 ^ x + (b % 2 ^ x + b / 2 ^ (x + 1) * 2 ^ (x + 1)) =
              (2 ^ x + b % 2 ^ x) + b / 2 ^ (x + 1) * 2 ^ (x + 1) := by ring
          rw [this, Nat.add_mul_div_right _ _ (hpow_pos (x + 1)),
            Nat.div_eq_of_lt hlt_pow, Nat.zero_add]
        rw [h1]
      have hdiv_rhs : b / 2 ^ y = (b / 2 ^ (x + 1)) / 2 ^ (y - (x + 1)) := by
        conv_lhs => rw [hsub, pow_add, ← Nat.div_div_eq_div_mul]
      rw [hdiv_lhs, hdiv_rhs]

lemma extractMaskGo_mul (m p : ℕ) (es : List ℕ) :
    extractMaskGo m p es = p * extractMaskGo m 1 es := by
  induction es generalizing p with
  | nil => simp [extractMaskGo]
  | cons e rest ih =>
    simp only [extractMaskGo, nat_add_eq, nat_mul_eq]
    rw [ih (p * 2), ih 2]
    ring

lemma extractMask_lt (m : ℕ) (es : List ℕ) : extractMask m es < 2 ^ es.length := by
  unfold extractMask
  induction es with
  | nil => simp [extractMaskGo]
  | cons e rest ih =>
    simp only [extractMaskGo, nat_add_eq, nat_mul_eq, List.length_cons, pow_succ']
    rw [extractMaskGo_mul m 2 rest]
    have hb : bit m e ≤ 1 := bit_le_one m e
    omega

lemma extractMask_eq_sum (m : ℕ) (es : List ℕ) :
    extractMask m es = ∑ k : Fin es.length, bit m (es.getD k.1 0) * 2 ^ k.1 := by
  unfold extractMask
  induction es with
  | nil => simp [extractMaskGo]
  | cons e rest ih =>
    simp only [extractMaskGo, nat_add_eq, nat_mul_eq, mul_one, List.length_cons]
    rw [extractMaskGo_mul m 2 rest, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, List.getD_cons_zero,
      Fin.val_succ, List.getD_cons_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]; ring

lemma bit_extractMask (m : ℕ) (es : List ℕ) (k : ℕ) :
    bit (extractMask m es) k = if k < es.length then bit m (es.getD k 0) else 0 := by
  unfold extractMask
  induction es generalizing k with
  | nil => simp [extractMaskGo, bit_eq]
  | cons e rest ih =>
    simp only [extractMaskGo, nat_add_eq, nat_mul_eq, mul_one, List.length_cons]
    rw [extractMaskGo_mul m 2 rest]
    cases k with
    | zero =>
      simp only [bit_eq, pow_zero, Nat.div_one, Nat.zero_lt_succ, ite_true, List.getD_cons_zero]
      have hb := bit_lt_two m e
      omega
    | succ k' =>
      have hdiv : (bit m e + 2 * extractMaskGo m 1 rest) / 2 ^ (k' + 1) =
          extractMaskGo m 1 rest / 2 ^ k' := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have hb := bit_lt_two m e
        have h1 : (bit m e + 2 * extractMaskGo m 1 rest) / 2 = extractMaskGo m 1 rest := by omega
        rw [h1]
      rw [bit_eq, hdiv, ← bit_eq, ih k']
      simp

lemma popcountN_eq_sum_bit (len m : ℕ) :
    popcountN len m = ∑ i : Fin len, bit m i.1 := by
  induction len generalizing m with
  | zero => simp [popcountN]
  | succ len ih =>
    simp only [popcountN, nat_add_eq, nat_mod_eq, nat_div_eq]
    rw [ih (m / 2), Fin.sum_univ_succ]
    congr 1
    · simp [bit_eq]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [bit_eq, pow_succ', Nat.div_div_eq_div_mul]

lemma popcountN_le (len m : ℕ) : popcountN len m ≤ len := by
  rw [popcountN_eq_sum_bit]
  calc ∑ i : Fin len, bit m i.1
      ≤ ∑ _i : Fin len, 1 := Finset.sum_le_sum fun i _ => bit_le_one m i.1
    _ = len := by simp

lemma popcountList_eq_sum_bit (m : ℕ) (es : List ℕ) :
    popcountList m es = ∑ i : Fin es.length, bit m (es.getD i.1 0) := by
  induction es with
  | nil => simp [popcountList]
  | cons e rest ih =>
    simp only [popcountList, nat_add_eq, List.length_cons]
    rw [ih, Fin.sum_univ_succ]
    simp

lemma permMaskGo_eq_sum (m : ℕ) (idx : ℕ) (ep : List ℕ) :
    permMaskGo m idx ep =
      ∑ i : Fin ep.length, bit m (idx + i.1) * 2 ^ (ep.getD i.1 0) := by
  induction ep generalizing idx with
  | nil => simp [permMaskGo]
  | cons ni rest ih =>
    simp only [permMaskGo, nat_add_eq, nat_mul_eq, nat_pow_eq, List.length_cons]
    rw [ih (idx + 1), Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc, Nat.add_comm 1 i.1]

lemma permMask_eq_sum (m : ℕ) (ep : List ℕ) :
    permMask m ep = ∑ i : Fin ep.length, bit m i.1 * 2 ^ (ep.getD i.1 0) := by
  unfold permMask
  simpa using permMaskGo_eq_sum m 0 ep

lemma sum_bit_mul_pow_eq_bit (n : ℕ) (f : Fin n → ℕ) (hf : ∀ i, f i < 2) (k : ℕ) :
    bit (∑ i : Fin n, f i * 2 ^ i.1) k = if h : k < n then f ⟨k, h⟩ else 0 := by
  induction n generalizing k with
  | zero => simp [bit_eq]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have hshift : ∑ i : Fin n, f i.succ * 2 ^ (i.1 + 1) =
        2 * ∑ i : Fin n, f i.succ * 2 ^ i.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
    rw [hshift]
    set S := ∑ i : Fin n, f i.succ * 2 ^ i.1
    cases k with
    | zero =>
      simp only [bit_eq, pow_zero, Nat.div_one, Nat.zero_lt_succ, dite_true]
      have h0 : f 0 < 2 := hf 0
      change (f 0 + 2 * S) % 2 = f 0
      omega
    | succ k' =>
      have h0 : f 0 < 2 := hf 0
      have hdiv : (f 0 + 2 * S) / 2 ^ (k' + 1) = S / 2 ^ k' := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have h1 : (f 0 + 2 * S) / 2 = S := by omega
        rw [h1]
      rw [bit_eq, hdiv, ← bit_eq, ih (fun i => f i.succ) (fun i => hf i.succ) k']
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl

lemma sum_bit_mul_pow_lt (n : ℕ) (f : Fin n → ℕ) (hf : ∀ i, f i < 2) :
    ∑ i : Fin n, f i * 2 ^ i.1 < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have hshift : ∑ i : Fin n, f i.succ * 2 ^ (i.1 + 1) =
        2 * ∑ i : Fin n, f i.succ * 2 ^ i.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
    rw [hshift, pow_succ']
    have h0 := hf 0
    have htail := ih (fun i => f i.succ) (fun i => hf i.succ)
    omega

lemma nodup_of_toFinset_card_eq {α : Type*} [DecidableEq α] {l : List α}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  have hdedup : l.dedup.length = l.length := by
    rw [← List.card_toFinset]; exact h
  have heq : l.dedup = l := l.dedup_sublist.eq_of_length hdedup
  exact List.dedup_eq_self.mp heq

/-- If `ep` is a permutation of `0..L-1`, `permMask m ep` is `< 2^L` and moves bit `i` to `ep[i]`. -/
lemma permMask_perm_spec {L : ℕ} {ep : List ℕ}
    (hlen : ep.length = L)
    (hbij : ∀ k < L, k ∈ ep) (m : ℕ) :
    permMask m ep < 2 ^ L ∧
    ∀ i : Fin L, bit (permMask m ep) (ep.getD i.1 0) = bit m i.1 := by
  have hnodup : ep.Nodup := by
    have hsub : List.range L ⊆ ep := fun x hx => hbij x (List.mem_range.mp hx)
    have hnd_r : (List.range L).Nodup := List.nodup_range
    have hcard_le : L ≤ ep.toFinset.card := by
      calc L = (List.range L).toFinset.card := by rw [List.toFinset_card_of_nodup hnd_r, List.length_range]
        _ ≤ ep.toFinset.card := Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
    have hcard_eq : ep.toFinset.card = ep.length := by
      have hle := List.toFinset_card_le ep
      omega
    exact nodup_of_toFinset_card_eq hcard_eq
  have hlt : ∀ i : Fin ep.length, ep.getD i.1 0 < L := by
    intro i
    by_contra hge
    have hmem_range : ∀ x ∈ ep, x < L := by
      have hcard_r : (List.range L).toFinset.card = L := by
        rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      have hcard_e : ep.toFinset.card = L := by
        rw [List.toFinset_card_of_nodup hnodup, hlen]
      have hsub : (List.range L).toFinset ⊆ ep.toFinset := fun x hx =>
        List.mem_toFinset.mpr (hbij x (List.mem_range.mp (List.mem_toFinset.mp hx)))
      have heq : (List.range L).toFinset = ep.toFinset :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      intro x hx
      have : x ∈ (List.range L).toFinset := heq ▸ List.mem_toFinset.mpr hx
      exact List.mem_range.mp (List.mem_toFinset.mp this)
    have : ep.getD i.1 0 = ep[i.1]'i.2 := by simp [List.getD_eq_getElem?_getD, i.2]
    exact hge (hmem_range _ (this ▸ List.getElem_mem i.2))
  let f : Fin L → Fin L := fun i => ⟨ep.getD i.1 0, hlt ⟨i.1, hlen ▸ i.2⟩⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hval : ep.getD a.1 0 = ep.getD b.1 0 := congrArg Fin.val hab
    have ha : a.1 < ep.length := hlen ▸ a.2
    have hb : b.1 < ep.length := hlen ▸ b.2
    have h1 : ep[a.1]'ha = ep[b.1]'hb := by
      simpa [List.getD_eq_getElem?_getD, ha, hb] using hval
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h1)
  let e : Fin L ≃ Fin L := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hsum : permMask m ep = ∑ j : Fin L, bit m (e.symm j).1 * 2 ^ j.1 := by
    rw [permMask_eq_sum]
    have hcast : ∑ i : Fin ep.length, bit m i.1 * 2 ^ ep.getD i.1 0 =
        ∑ i : Fin L, bit m i.1 * 2 ^ (e i).1 := by
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => rfl
    rw [hcast]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    simp
  constructor
  · rw [hsum]
    exact sum_bit_mul_pow_lt L _ (fun j => bit_lt_two m _)
  · intro i
    rw [hsum]
    have hlt_e : (e i).1 < L := (e i).2
    have := sum_bit_mul_pow_eq_bit L (fun j => bit m (e.symm j).1) (fun j => bit_lt_two m _) (e i).1
    rw [dite_eq_left hlt_e] at this
    simpa [e, f] using this

lemma q2ExtPerm_isPerm (g : ℕ) (hg : g < 8) :
    (q2ExtPerms.getD g []).length = 8 ∧ ∀ k < 8, k ∈ q2ExtPerms.getD g [] := by
  interval_cases g <;> decide

lemma extPerm_lt (g em : ℕ) (hg : g < 8) : extPerm g em < 256 := by
  have h := q2ExtPerm_isPerm g hg
  simpa [extPerm] using (permMask_perm_spec h.1 h.2 em).1

lemma permMask_comp_of_extPerm {gA gB gC gD : ℕ}
    (hA : gA < 8) (hB : gB < 8) (hC : gC < 8) (hD : gD < 8)
    (heq : ∀ i < 8,
      (q2ExtPerms.getD gB []).getD ((q2ExtPerms.getD gA []).getD i 0) 0 =
      (q2ExtPerms.getD gD []).getD ((q2ExtPerms.getD gC []).getD i 0) 0)
    (em : ℕ) :
    extPerm gB (extPerm gA em) = extPerm gD (extPerm gC em) := by
  have hpA := q2ExtPerm_isPerm gA hA
  have hpB := q2ExtPerm_isPerm gB hB
  have hpC := q2ExtPerm_isPerm gC hC
  have hpD := q2ExtPerm_isPerm gD hD
  have hbitA := (permMask_perm_spec hpA.1 hpA.2 em).2
  have hbitB := (permMask_perm_spec hpB.1 hpB.2 (extPerm gA em)).2
  have hbitC := (permMask_perm_spec hpC.1 hpC.2 em).2
  have hbitD := (permMask_perm_spec hpD.1 hpD.2 (extPerm gC em)).2
  have hltL : extPerm gB (extPerm gA em) < 2 ^ 8 := (permMask_perm_spec hpB.1 hpB.2 _).1
  have hltR : extPerm gD (extPerm gC em) < 2 ^ 8 := (permMask_perm_spec hpD.1 hpD.2 _).1
  have heq_bits : ∀ k < 8, bit (extPerm gB (extPerm gA em)) k = bit (extPerm gD (extPerm gC em)) k := by
    intro k hk
    obtain ⟨jB, hjB_eq⟩ : ∃ jB : Fin 8, (q2ExtPerms.getD gB []).getD jB.1 0 = k := by
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (hpB.2 k hk)
      refine ⟨⟨j, hpB.1 ▸ hj⟩, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact hget
    obtain ⟨iA, hiA_eq⟩ : ∃ iA : Fin 8, (q2ExtPerms.getD gA []).getD iA.1 0 = jB.1 := by
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (hpA.2 jB.1 jB.2)
      refine ⟨⟨j, hpA.1 ▸ hj⟩, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact hget
    have hlhs : bit (extPerm gB (extPerm gA em)) k = bit em iA.1 := by
      rw [← hjB_eq, extPerm, hbitB jB, ← hiA_eq, extPerm, hbitA iA]
    have hcomp : (q2ExtPerms.getD gD []).getD ((q2ExtPerms.getD gC []).getD iA.1 0) 0 = k := by
      rw [← heq iA.1 iA.2, hiA_eq, hjB_eq]
    have hjC_lt : (q2ExtPerms.getD gC []).getD iA.1 0 < 8 := by
      have hall : ∀ x ∈ q2ExtPerms.getD gC [], x < 8 := by interval_cases gC <;> decide
      set lC := q2ExtPerms.getD gC []
      have hiA' : iA.1 < lC.length := by rw [hpC.1]; exact iA.2
      have hmem : lC.getD iA.1 0 ∈ lC := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiA']
        exact List.getElem_mem hiA'
      exact hall _ hmem
    have hrhs : bit (extPerm gD (extPerm gC em)) k = bit em iA.1 := by
      rw [← hcomp, extPerm, hbitD ⟨(q2ExtPerms.getD gC []).getD iA.1 0, hjC_lt⟩, extPerm, hbitC iA]
    rw [hlhs, hrhs]
  have hrec : ∀ x < 2 ^ 8, x = ∑ k : Fin 8, bit x k.1 * 2 ^ k.1 := by
    intro x hx
    have hgo : ∀ n y, y < 2 ^ n → y = ∑ k : Fin n, bit y k.1 * 2 ^ k.1 := by
      intro n
      induction n with
      | zero => intro y hy; simp; omega
      | succ n ihn =>
        intro y hy
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
        have hshift : ∑ k : Fin n, bit y (k.1 + 1) * 2 ^ (k.1 + 1) =
            2 * ∑ k : Fin n, bit (y / 2) k.1 * 2 ^ k.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [bit_eq, pow_succ', Nat.div_div_eq_div_mul]
          ring
        rw [hshift, ← ihn (y / 2) (by rw [pow_succ'] at hy; omega)]
        simp only [bit_eq, pow_zero, Nat.div_one]
        omega
    exact hgo 8 x hx
  rw [hrec _ hltL, hrec _ hltR]
  refine Finset.sum_congr rfl fun k _ => by rw [heq_bits k.1 k.2]

lemma listDotInt_symm : ∀ xs ys : List ℤ, listDotInt xs ys = listDotInt ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp only [listDotInt, mul_comm x y, listDotInt_symm xs ys]

/-- Extract the 12-bit `Q₃` mask of facet `f : Fin 8` from a 32-bit `Q₄` mask `m4`. -/
def facetMask (m4 : ℕ) (f : Fin 8) : ℕ :=
  extractMask m4 (q4FacetEdges.getD f.1 [])

lemma facetMask_lt (m4 : ℕ) (f : Fin 8) : facetMask m4 f < 4096 := by
  have hlen : (q4FacetEdges.getD f.1 []).length = 12 := by fin_cases f <;> decide
  have := extractMask_lt m4 (q4FacetEdges.getD f.1 [])
  rw [hlen] at this; exact this

/-- Every pairing in `pairings24` shares the exact same 4 edges of `Q₄` on its two local `Q₂`-faces. -/
lemma pairings24_shared_q2_edges (idx : Fin 24) :
    let p := pairings24.getD idx.1 (0, 0, 0, 0)
    let eA := (q3FaceExtEdges.getD (p.2.1 % 6) ([], [])).1.map fun k => (q4FacetEdges.getD (p.1 % 8) []).getD k 99
    let eB := (q3FaceExtEdges.getD (p.2.2.2 % 6) ([], [])).1.map fun k => (q4FacetEdges.getD (p.2.2.1 % 8) []).getD k 99
    eA = eB ∧ p.1 < 8 ∧ p.2.1 < 6 ∧ p.2.2.1 < 8 ∧ p.2.2.2 < 6 := by
  fin_cases idx <;> decide

lemma extractMask_compose_facet (m4 : ℕ) (f : Fin 8) (es : List ℕ)
    (hes : ∀ k ∈ es, k < 12) :
    extractMask (facetMask m4 f) es =
      extractMask m4 (es.map fun k => (q4FacetEdges.getD f.1 []).getD k 99) := by
  have hlen : (q4FacetEdges.getD f.1 []).length = 12 := by fin_cases f <;> decide
  rw [extractMask_eq_sum, extractMask_eq_sum]
  refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i => ?_
  dsimp only [finCongr, Equiv.coe_fn_mk]
  have hi : i.1 < es.length := i.2
  have hk_mem : es.getD i.1 0 ∈ es := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  have hk12 : es.getD i.1 0 < 12 := hes _ hk_mem
  have hmap_get : (es.map fun k => (q4FacetEdges.getD f.1 []).getD k 99).getD i.1 0 =
      (q4FacetEdges.getD f.1 []).getD (es.getD i.1 0) 99 := by
    simp [List.getD_eq_getElem?_getD, hi]
  have hbit : bit (facetMask m4 f) (es.getD i.1 0) =
      bit m4 ((q4FacetEdges.getD f.1 []).getD (es.getD i.1 0) 99) := by
    unfold facetMask
    rw [bit_extractMask, ite_eq_left (by omega)]
    have hget : (q4FacetEdges.getD f.1 []).getD (es.getD i.1 0) 0 =
        (q4FacetEdges.getD f.1 []).getD (es.getD i.1 0) 99 := by
      set l := q4FacetEdges.getD f.1 []
      set k := es.getD i.1 0
      have hklen : k < l.length := by omega
      change l.getD k 0 = l.getD k 99
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklen]
      rfl
    rw [hget]
  simp only [Fin.val_cast]
  rw [hmap_get, hbit]

private lemma fin8_0 (h : 0 < 8) : (⟨0, h⟩ : Fin 8) = 0 := rfl
private lemma fin8_1 (h : 1 < 8) : (⟨1, h⟩ : Fin 8) = 1 := rfl
private lemma fin8_2 (h : 2 < 8) : (⟨2, h⟩ : Fin 8) = 2 := rfl
private lemma fin8_3 (h : 3 < 8) : (⟨3, h⟩ : Fin 8) = 3 := rfl
private lemma fin8_4 (h : 4 < 8) : (⟨4, h⟩ : Fin 8) = 4 := rfl
private lemma fin8_5 (h : 5 < 8) : (⟨5, h⟩ : Fin 8) = 5 := rfl
private lemma fin8_6 (h : 6 < 8) : (⟨6, h⟩ : Fin 8) = 6 := rfl
private lemma fin8_7 (h : 7 < 8) : (⟨7, h⟩ : Fin 8) = 7 := rfl

private lemma fin6_0 (h : 0 < 6) : (⟨0, h⟩ : Fin 6) = 0 := rfl
private lemma fin6_1 (h : 1 < 6) : (⟨1, h⟩ : Fin 6) = 1 := rfl
private lemma fin6_2 (h : 2 < 6) : (⟨2, h⟩ : Fin 6) = 2 := rfl
private lemma fin6_3 (h : 3 < 6) : (⟨3, h⟩ : Fin 6) = 3 := rfl
private lemma fin6_4 (h : 4 < 6) : (⟨4, h⟩ : Fin 6) = 4 := rfl
private lemma fin6_5 (h : 5 < 6) : (⟨5, h⟩ : Fin 6) = 5 := rfl

lemma sum_fin24 {α : Type*} [AddCommMonoid α] (f : Fin 24 → α) :
    ∑ idx : Fin 24, f idx =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
      f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
      f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩ + f ⟨15, by decide⟩ +
      f ⟨16, by decide⟩ + f ⟨17, by decide⟩ + f ⟨18, by decide⟩ + f ⟨19, by decide⟩ +
      f ⟨20, by decide⟩ + f ⟨21, by decide⟩ + f ⟨22, by decide⟩ + f ⟨23, by decide⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

/-- Every `(f, lf) : Fin 8 × Fin 6` appears exactly once across the 48 endpoints of `pairings24`. -/
lemma pairings24_sum_partition (val : Fin 8 → Fin 6 → ℤ) :
    ∑ idx : Fin 24,
      (val ⟨(pairings24.getD idx.1 (0, 0, 0, 0)).1 % 8, Nat.mod_lt _ (by decide)⟩
           ⟨(pairings24.getD idx.1 (0, 0, 0, 0)).2.1 % 6, Nat.mod_lt _ (by decide)⟩ +
       val ⟨(pairings24.getD idx.1 (0, 0, 0, 0)).2.2.1 % 8, Nat.mod_lt _ (by decide)⟩
           ⟨(pairings24.getD idx.1 (0, 0, 0, 0)).2.2.2 % 6, Nat.mod_lt _ (by decide)⟩) =
      ∑ f : Fin 8, ∑ lf : Fin 6, val f lf := by
  rw [sum_fin24]
  simp only [Fin.sum_univ_eight, Fin.sum_univ_six, pairings24, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  norm_num only
  simp only [fin8_0, fin8_1, fin8_2, fin8_3, fin8_4, fin8_5, fin8_6, fin8_7,
    fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]
  ring

lemma q3FaceExtEdges_fst_lt (lf : Fin 6) :
    ∀ k ∈ (q3FaceExtEdges.getD lf.1 ([], [])).1, k < 12 := by
  fin_cases lf <;> decide

lemma checkStabPreservesCleanGo_sound (cleanBits s : ℕ) :
    ∀ (em0 : ℕ) (gTbl : List ℕ),
      checkStabPreservesCleanGo cleanBits s em0 gTbl = true →
      ∀ (i : ℕ) (hi : i < gTbl.length),
        let em := em0 + i
        let g := gTbl[i]'hi
        let inClean := Nat.beq (bit cleanBits em) 1
        let inClean' := Nat.beq (bit cleanBits (extPerm s em)) 1
        inClean = inClean' ∧ (if inClean = true then 0 < g else g = 0)
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | em0, g :: rest, hchk, 0, _ => by
    unfold checkStabPreservesCleanGo at hchk
    dsimp only at hchk
    set inClean := Nat.beq (bit cleanBits em0) 1
    set inClean' := Nat.beq (bit cleanBits (extPerm s em0)) 1
    have hstep :
        ((inClean == inClean') && (if inClean = true then Nat.blt 0 g else Nat.beq g 0)) = true := by
      cases hok : ((inClean == inClean') && (if inClean = true then Nat.blt 0 g else Nat.beq g 0))
      · rw [hok] at hchk; simp at hchk
      · rfl
    simp only [Bool.and_eq_true, beq_iff_eq] at hstep
    dsimp only
    rw [Nat.add_zero]
    refine ⟨hstep.1, ?_⟩
    by_cases hc : Nat.beq (bit cleanBits em0) 1 = true
    · have h2 := hstep.2
      simp only [inClean, hc, ↓reduceIte] at h2 ⊢
      exact Nat.blt_eq.mp h2
    · have h2 := hstep.2
      simp only [inClean, hc] at h2 ⊢
      exact Nat.beq_eq.mp h2
  | em0, g :: rest, hchk, i + 1, hi => by
    unfold checkStabPreservesCleanGo at hchk
    dsimp only at hchk
    set inClean := Nat.beq (bit cleanBits em0) 1
    set inClean' := Nat.beq (bit cleanBits (extPerm s em0)) 1
    have hrest : checkStabPreservesCleanGo cleanBits s (em0 + 1) rest = true := by
      cases hok : ((inClean == inClean') && (if inClean = true then Nat.blt 0 g else Nat.beq g 0))
      · rw [hok] at hchk; simp at hchk
      · rw [hok] at hchk; simpa [nat_add_eq] using hchk
    have ih := checkStabPreservesCleanGo_sound cleanBits s (em0 + 1) rest hrest i (Nat.lt_of_succ_lt_succ hi)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih

end TruthMines.Core.Verification.HypercubeMask
