import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic

/-!
# Davenport's Constant on Homocyclic Groups and the van Emde Boas–Kruyswijk Conjecture

Foundational definitions and structural lemmas for zero-sumfree indexed sequences over finite
additive abelian groups, the classical basis lower bound `r * (n - 1) + 1` on
`HomocyclicGroup n r := Fin r → ZMod n`, the van Emde Boas–Kruyswijk homocyclic conjecture,
direct-sum zero-sumfree concatenation, injective homomorphism transport, and exactness in rank one.
-/

set_option autoImplicit false

namespace TruthMines.DavenportConstantHomocyclicBounds

open scoped BigOperators

/-- The rank-`r` homocyclic group `(ℤ/nℤ)^r` of exponent `n`. -/
abbrev HomocyclicGroup (n r : ℕ) : Type := Fin r → ZMod n

/-- An indexed sequence of length `len` over an additive group `G`. -/
abbrev IndexedSeq (G : Type*) (len : ℕ) : Type _ := Fin len → G

/-- The subset sum of an indexed sequence `S` over an index subset `I`. -/
def subseqSum {G : Type*} [AddCommMonoid G] {len : ℕ}
    (S : IndexedSeq G len) (I : Finset (Fin len)) : G :=
  ∑ i ∈ I, S i

/-- An indexed sequence `S` over `G` is **zero-sumfree** if every nonempty index subset has
nonzero sum in `G`. -/
def IsZeroSumFree {G : Type*} [AddCommMonoid G] {len : ℕ}
    (S : IndexedSeq G len) : Prop :=
  ∀ I : Finset (Fin len), I.Nonempty → subseqSum S I ≠ 0

/-- `AdmitsZeroSumFreeOfLength G len` holds when `G` admits a zero-sumfree sequence of length `len`. -/
def AdmitsZeroSumFreeOfLength (G : Type*) [AddCommMonoid G] (len : ℕ) : Prop :=
  ∃ S : IndexedSeq G len, IsZeroSumFree S

/-- `EverySeqHasNonemptyZeroSum G len` holds when every sequence of length `len` over `G` admits a
nonempty zero-sum subsequence (`len ≥ D(G)`). -/
def EverySeqHasNonemptyZeroSum (G : Type*) [AddCommMonoid G] (len : ℕ) : Prop :=
  ∀ S : IndexedSeq G len, ¬ IsZeroSumFree S

/-- The classical basis lower bound `r * (n - 1) + 1` for `D(C_n^r)`. -/
def homocyclicClassicalBound (n r : ℕ) : ℕ :=
  r * (n - 1) + 1

/-- The 1969 van Emde Boas–Kruyswijk homocyclic conjecture at `(n, r)`:
`D(C_n^r) = r * (n - 1) + 1`. -/
def VanEmdeBoasKruyswijkAt (n r : ℕ) : Prop :=
  AdmitsZeroSumFreeOfLength (HomocyclicGroup n r) (r * (n - 1)) ∧
    EverySeqHasNonemptyZeroSum (HomocyclicGroup n r) (homocyclicClassicalBound n r)

/-- The global 1969 van Emde Boas–Kruyswijk conjecture across all positive exponents and ranks. -/
def VanEmdeBoasKruyswijkConjecture : Prop :=
  ∀ n r : ℕ, 1 ≤ n → 1 ≤ r → VanEmdeBoasKruyswijkAt n r

@[simp]
theorem subseqSum_empty {G : Type*} [AddCommMonoid G] {len : ℕ}
    (S : IndexedSeq G len) : subseqSum S ∅ = 0 := by
  simp [subseqSum]

@[simp]
theorem subseqSum_singleton {G : Type*} [AddCommMonoid G] {len : ℕ}
    (S : IndexedSeq G len) (i : Fin len) : subseqSum S {i} = S i := by
  simp [subseqSum]

theorem subseqSum_union_disjoint {G : Type*} [AddCommMonoid G] {len : ℕ}
    (S : IndexedSeq G len) {I J : Finset (Fin len)} (hIJ : Disjoint I J) :
    subseqSum S (I ∪ J) = subseqSum S I + subseqSum S J := by
  simp [subseqSum, Finset.sum_union hIJ]

theorem isZeroSumFree_empty (G : Type*) [AddCommMonoid G] :
    IsZeroSumFree (Fin.elim0 : IndexedSeq G 0) := by
  intro I hI
  rcases hI with ⟨i, _⟩
  exact Fin.elim0 i

theorem admitsZeroSumFree_zero (G : Type*) [AddCommMonoid G] :
    AdmitsZeroSumFreeOfLength G 0 :=
  ⟨Fin.elim0, isZeroSumFree_empty G⟩

/-- Restricting a zero-sumfree sequence along an injective index map preserves zero-sumfreeness. -/
theorem isZeroSumFree_comp_injective {G : Type*} [AddCommMonoid G] {a b : ℕ}
    {S : IndexedSeq G b} (hS : IsZeroSumFree S) {emb : Fin a → Fin b}
    (hemb : Function.Injective emb) :
    IsZeroSumFree (fun i => S (emb i)) := by
  intro I hI hsum
  let J : Finset (Fin b) := I.map ⟨emb, hemb⟩
  have hJ : J.Nonempty := hI.map
  have hJsum : subseqSum S J = 0 := by
    simpa [subseqSum, J] using hsum
  exact hS J hJ hJsum

theorem admitsZeroSumFree_mono {G : Type*} [AddCommMonoid G] {a b : ℕ}
    (hab : a ≤ b) (h : AdmitsZeroSumFreeOfLength G b) :
    AdmitsZeroSumFreeOfLength G a := by
  rcases h with ⟨S, hS⟩
  refine ⟨fun i => S (Fin.castLE hab i), ?_⟩
  exact isZeroSumFree_comp_injective hS (Fin.castLE_injective hab)

/-- Pushing a zero-sumfree sequence forward along an injective `AddMonoidHom` preserves
zero-sumfreeness. -/
theorem isZeroSumFree_map_injective {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    {len : ℕ} {S : IndexedSeq G len} (hS : IsZeroSumFree S)
    (φ : G →+ H) (hφ : Function.Injective φ) :
    IsZeroSumFree (fun i => φ (S i)) := by
  intro I hI hsum
  apply hS I hI
  apply hφ
  rw [map_zero]
  simpa [subseqSum, map_sum] using hsum

theorem admitsZeroSumFree_of_addEquiv {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    {len : ℕ} (e : G ≃+ H) (h : AdmitsZeroSumFreeOfLength G len) :
    AdmitsZeroSumFreeOfLength H len := by
  rcases h with ⟨S, hS⟩
  exact ⟨fun i => e (S i), isZeroSumFree_map_injective hS e.toAddMonoidHom e.injective⟩

/-- Splitting a subset sum over `Fin (a + b)` into its left `Fin a` and right `Fin b` slices. -/
theorem sum_fin_add_filter {M : Type*} [AddCommMonoid M] {a b : ℕ}
    (f : Fin (a + b) → M) (I : Finset (Fin (a + b))) :
    (∑ x ∈ I, f x) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin a => Fin.castAdd b i ∈ I), f (Fin.castAdd b i)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin b => Fin.natAdd a j ∈ I), f (Fin.natAdd a j)) := by
  have h1 : (∑ x ∈ I, f x) = ∑ x : Fin (a + b), (if x ∈ I then f x else 0) := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  rw [h1, Fin.sum_univ_add, ← Finset.sum_filter, ← Finset.sum_filter]

/-- Direct-sum concatenation `(S, 0) ++ (0, T)` over `G × H`. -/
def directSumSeq {G H : Type*} [Zero G] [Zero H] {a b : ℕ}
    (S : IndexedSeq G a) (T : IndexedSeq H b) : IndexedSeq (G × H) (a + b) :=
  Fin.addCases (fun i => (S i, 0)) (fun j => (0, T j))

/-- Direct-sum concatenation of two zero-sumfree sequences is zero-sumfree of length `a + b`. -/
theorem isZeroSumFree_directSumSeq {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    {a b : ℕ} {S : IndexedSeq G a} {T : IndexedSeq H b}
    (hS : IsZeroSumFree S) (hT : IsZeroSumFree T) :
    IsZeroSumFree (directSumSeq S T) := by
  intro I hI hsum
  let IL : Finset (Fin a) := Finset.univ.filter (fun i => Fin.castAdd b i ∈ I)
  let IR : Finset (Fin b) := Finset.univ.filter (fun j => Fin.natAdd a j ∈ I)
  have hsplit := sum_fin_add_filter (directSumSeq S T) I
  change subseqSum (directSumSeq S T) I =
    (∑ i ∈ IL, directSumSeq S T (Fin.castAdd b i)) +
    (∑ j ∈ IR, directSumSeq S T (Fin.natAdd a j)) at hsplit
  rw [hsum] at hsplit
  have hfst_sum : ∀ {α : Type} (u : Finset α) (g : α → G × H),
      (∑ x ∈ u, g x).1 = ∑ x ∈ u, (g x).1 := by
    intro α u g
    classical
    refine Finset.induction_on u (by simp) fun a s ha ih => ?_
    simp [Finset.sum_insert ha, ih]
  have hsnd_sum : ∀ {α : Type} (u : Finset α) (g : α → G × H),
      (∑ x ∈ u, g x).2 = ∑ x ∈ u, (g x).2 := by
    intro α u g
    classical
    refine Finset.induction_on u (by simp) fun a s ha ih => ?_
    simp [Finset.sum_insert ha, ih]
  have hfst : subseqSum S IL = 0 := by
    have h1 := congrArg Prod.fst hsplit.symm
    rw [Prod.fst_add, hfst_sum, hfst_sum, Prod.fst_zero] at h1
    simpa [directSumSeq, subseqSum] using h1
  have hsnd : subseqSum T IR = 0 := by
    have h2 := congrArg Prod.snd hsplit.symm
    rw [Prod.snd_add, hsnd_sum, hsnd_sum, Prod.snd_zero] at h2
    simpa [directSumSeq, subseqSum] using h2
  rcases hI with ⟨x, hx⟩
  revert hx
  refine Fin.addCases (fun i hxi => ?_) (fun j hxj => ?_) x
  · exact hS IL ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩ hfst
  · exact hT IR ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩⟩ hsnd

theorem admitsZeroSumFree_prod {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    {a b : ℕ} (hG : AdmitsZeroSumFreeOfLength G a) (hH : AdmitsZeroSumFreeOfLength H b) :
    AdmitsZeroSumFreeOfLength (G × H) (a + b) := by
  rcases hG with ⟨S, hS⟩
  rcases hH with ⟨T, hT⟩
  exact ⟨directSumSeq S T, isZeroSumFree_directSumSeq hS hT⟩

/-- Additive equivalence `HomocyclicGroup n (a + b) ≃+ HomocyclicGroup n a × HomocyclicGroup n b`. -/
def homocyclicSplitEquiv (n a b : ℕ) :
    HomocyclicGroup n (a + b) ≃+ HomocyclicGroup n a × HomocyclicGroup n b where
  toFun v := (fun i => v (Fin.castAdd b i), fun j => v (Fin.natAdd a j))
  invFun p := Fin.addCases p.1 p.2
  left_inv v := by
    ext x
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) x <;> simp
  right_inv p := by
    rcases p with ⟨u, w⟩
    ext i <;> simp
  map_add' u w := by
    ext i <;> simp

theorem admitsZeroSumFree_homocyclic_add {n a b p q : ℕ}
    (ha : AdmitsZeroSumFreeOfLength (HomocyclicGroup n a) p)
    (hb : AdmitsZeroSumFreeOfLength (HomocyclicGroup n b) q) :
    AdmitsZeroSumFreeOfLength (HomocyclicGroup n (a + b)) (p + q) :=
  admitsZeroSumFree_of_addEquiv (homocyclicSplitEquiv n a b).symm (admitsZeroSumFree_prod ha hb)

/-- `n - 1` copies of `1` in `ℤ/nℤ` form a zero-sumfree sequence whenever `1 ≤ n`. -/
def cyclicUnitSeq (n : ℕ) : IndexedSeq (ZMod n) (n - 1) :=
  fun _ => (1 : ZMod n)

theorem isZeroSumFree_cyclicUnitSeq {n : ℕ} (hn : 1 ≤ n) :
    IsZeroSumFree (cyclicUnitSeq n) := by
  intro I hI hsum
  have hcard_pos : 0 < I.card := Finset.Nonempty.card_pos hI
  have hcard_le : I.card ≤ n - 1 := by
    simpa using Finset.card_le_univ I
  have hcard_lt : I.card < n := by omega
  have hval : subseqSum (cyclicUnitSeq n) I = (I.card : ZMod n) := by
    simp [subseqSum, cyclicUnitSeq]
  rw [hval] at hsum
  have : NeZero n := ⟨by omega⟩
  have hdiv : n ∣ I.card := (ZMod.natCast_eq_zero_iff I.card n).mp hsum
  have hge : n ≤ I.card := Nat.le_of_dvd hcard_pos hdiv
  omega

/-- Additive equivalence `ZMod n ≃+ HomocyclicGroup n 1`. -/
def zmodEquivHomocyclicOne (n : ℕ) : ZMod n ≃+ HomocyclicGroup n 1 where
  toFun x _ := x
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by
    ext i
    fin_cases i
    rfl
  map_add' _ _ := rfl

/-- Classical basis lower bound: `C_n^r` admits a zero-sumfree sequence of length `r * (n - 1)`
for all `n ≥ 1` and all `r ≥ 0` (`D(C_n^r) ≥ r * (n - 1) + 1`). -/
theorem admitsZeroSumFree_homocyclic_classical {n : ℕ} (hn : 1 ≤ n) :
    ∀ r : ℕ, AdmitsZeroSumFreeOfLength (HomocyclicGroup n r) (r * (n - 1))
  | 0 => by
      simpa using admitsZeroSumFree_zero (HomocyclicGroup n 0)
  | r + 1 => by
      have h1 : AdmitsZeroSumFreeOfLength (HomocyclicGroup n 1) (n - 1) :=
        admitsZeroSumFree_of_addEquiv (zmodEquivHomocyclicOne n)
          ⟨cyclicUnitSeq n, isZeroSumFree_cyclicUnitSeq hn⟩
      have hr := admitsZeroSumFree_homocyclic_classical hn r
      have hsum := admitsZeroSumFree_homocyclic_add hr h1
      simpa [Nat.add_mul] using hsum

/-- Pigeonhole upper bound on finite additive groups: every sequence of length `|G|` over a finite
additive group `G` contains a nonempty zero-sum subsequence (`D(G) ≤ |G|`). -/
theorem everySeqHasNonemptyZeroSum_card (G : Type*) [AddCommGroup G] [Fintype G] :
    EverySeqHasNonemptyZeroSum G (Fintype.card G) := by
  intro S hS
  let pref : Fin (Fintype.card G + 1) → G := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card G) => i.val < k.val), S i
  have hlt : Fintype.card G < Fintype.card (Fin (Fintype.card G + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt pref hlt with ⟨a, b, hab, heq⟩
  wlog hlt_ab : a.val < b.val generalizing a b
  · exact this b a hab.symm heq.symm (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt_ab)
      (fun h => hab (Fin.ext h.symm)))
  let A : Finset (Fin (Fintype.card G)) := Finset.univ.filter (fun i => i.val < a.val)
  let D : Finset (Fin (Fintype.card G)) :=
    Finset.univ.filter (fun i => a.val ≤ i.val ∧ i.val < b.val)
  have hdisj : Disjoint A D := by
    rw [Finset.disjoint_left]
    intro i hiA hiD
    simp only [A, D, Finset.mem_filter] at hiA hiD
    omega
  have hunion : A ∪ D = Finset.univ.filter (fun i : Fin (Fintype.card G) => i.val < b.val) := by
    ext i
    simp only [A, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hpref_b : pref b = pref a + subseqSum S D := by
    simp only [pref, ← hunion, Finset.sum_union hdisj, A, subseqSum]
  have hDsum : subseqSum S D = 0 := by
    have hEq : pref a + 0 = pref a + subseqSum S D :=
      calc
        pref a + 0 = pref a := add_zero (pref a)
        _ = pref b := heq
        _ = pref a + subseqSum S D := hpref_b
    exact (add_left_cancel hEq).symm
  have ha_lt : a.val < Fintype.card G := by omega
  have hmem : (⟨a.val, ha_lt⟩ : Fin (Fintype.card G)) ∈ D := by
    simp [D, hlt_ab]
  exact hS D ⟨⟨a.val, ha_lt⟩, hmem⟩ hDsum

/-- In rank one (`r = 1`), the van Emde Boas–Kruyswijk equality `D(C_n) = n` holds unconditionally
for every `n ≥ 1`. -/
theorem vanEmdeBoasKruyswijkAt_rank_one {n : ℕ} (hn : 1 ≤ n) :
    VanEmdeBoasKruyswijkAt n 1 := by
  refine ⟨?_, ?_⟩
  · simpa using admitsZeroSumFree_homocyclic_classical hn 1
  · have : NeZero n := ⟨by omega⟩
    have hcard : Fintype.card (HomocyclicGroup n 1) = n := by
      simp [HomocyclicGroup]
    have hbound : homocyclicClassicalBound n 1 = Fintype.card (HomocyclicGroup n 1) := by
      rw [hcard, homocyclicClassicalBound]
      omega
    rw [hbound]
    exact everySeqHasNonemptyZeroSum_card (HomocyclicGroup n 1)

end TruthMines.DavenportConstantHomocyclicBounds
