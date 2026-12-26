module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Ring
public import TruthMines.Results.ParitySeparatedPartitions.BoundedPartitions

/-!
# Gauss's Triangular-Number Identity, Length-Shifted Bijection, and Shift Dominance

Proves the three structural engines supporting Conjecture 10.3 (second part) of
Alanazi–Kalita–Mahanta–Saikia (`arXiv:2611.38934v1`):

1. **Gauss's triangular-number identity** (`oddPartCount_eq_sum_triangular`):
   proved purely combinatorially via the finite beta-set 2-core / 2-quotient bijection
   on `betaFinset (2 * n) n`, together with subset extraction corollaries.
2. **Exact length-shifted bijection for `p_ou_ed .bw`** (`p_ou_ed_bw_eq_sum_oddPartLenGe`):
   relates `p_ou_ed .bw n` to odd-part partitions of `n - j^2` of length at least `j`,
   together with elementary polynomial upper bounds on the low-length deficit
   `oddPartLenLtCount j n`.
3. **Shift dominance of `partCount` over `noOnePartCount`**
   (`noOnePartCount_le_partCount_sub_12`):
   proves `noOnePartCount m ≤ partCount (m - 12)` for all `m ≥ 65` via tail domination
   (`L ≥ 14`), telescoping polynomial bounds (`m ≥ 600`), and kernel-verified `O(N)` DP
   (`65 ≤ m < 600`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ParitySeparatedPartitions

open scoped BigOperators

/-! ### Section 1: Gauss's Triangular-Number Identity via Beta-Sets -/

/-- Helper: a multiset of even natural numbers has an even sum. -/
private theorem even_sum_of_forall_even (s : Multiset ℕ) (hs : ∀ x ∈ s, Even x) :
    Even s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact Even.zero
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact (hs a (Multiset.mem_cons_self a s)).add
      (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))

/-- Helper: `partCount 0 = 1`. -/
private theorem partCount_zero : partCount 0 = 1 := by
  unfold partCount
  exact Fintype.card_unique

/-- Even/odd parity decomposition of integer partitions:
`partCount n = ∑ a ≤ n / 2, partCount a * oddPartCount (n - 2 * a)`. -/
theorem partCount_eq_sum_even_odd (n : ℕ) :
    partCount n =
      ∑ a ∈ Finset.range (n / 2 + 1), partCount a * oddPartCount (n - 2 * a) := by
  unfold partCount oddPartCount
  have hcard_rhs :
      (∑ a ∈ Finset.range (n / 2 + 1),
          Fintype.card (Nat.Partition a) * (Nat.Partition.odds (n - 2 * a)).card) =
        ((Finset.range (n / 2 + 1)).sigma fun a =>
          (Finset.univ : Finset (Nat.Partition a)) ×ˢ Nat.Partition.odds (n - 2 * a)).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_product, Finset.card_univ]
  rw [← Finset.card_univ, hcard_rhs]
  refine Finset.card_bij
    (fun p _ =>
      let e := partsOfParity .even p
      let o := partsOfParity .odd p
      have he_even : ∀ x ∈ e, Even x := fun x hx => (mem_partsOfParity.mp hx).2
      have hsum_even : Even e.sum := even_sum_of_forall_even e he_even
      have h2a : 2 * (e.sum / 2) = e.sum := by
        rcases hsum_even with ⟨k, hk⟩
        omega
      have hsum_eo : e.sum + o.sum = n := partsOfParity_sum_add_flip .even p
      let pe : {q : Nat.Partition (2 * (e.sum / 2)) // ∀ i ∈ q.parts, Even i} :=
        ⟨{ parts := e
           parts_pos := fun hx => p.parts_pos (mem_partsOfParity.mp hx).1
           parts_sum := h2a.symm }, he_even⟩
      let p₁ : Nat.Partition (e.sum / 2) := (evenPartsEquiv (e.sum / 2)).symm pe
      let p₂ : Nat.Partition (n - 2 * (e.sum / 2)) :=
        { parts := o
          parts_pos := fun hx => p.parts_pos (mem_partsOfParity.mp hx).1
          parts_sum := by omega }
      ⟨e.sum / 2, (p₁, p₂)⟩)
    ?hi ?inj ?surj
  · intro p _
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_univ, true_and]
    have hsum_eo : (partsOfParity .even p).sum + (partsOfParity .odd p).sum = n :=
      partsOfParity_sum_add_flip .even p
    refine ⟨by omega, ?_⟩
    simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
      true_and]
    intro i hi
    exact Nat.not_even_iff_odd.mpr (mem_partsOfParity.mp hi).2
  · intro p₁ _ p₂ _ h
    have ha : (partsOfParity .even p₁).sum / 2 = (partsOfParity .even p₂).sum / 2 :=
      congrArg Sigma.fst h
    have he₁_even : Even (partsOfParity .even p₁).sum :=
      even_sum_of_forall_even _ (fun x hx => (mem_partsOfParity.mp hx).2)
    have he₂_even : Even (partsOfParity .even p₂).sum :=
      even_sum_of_forall_even _ (fun x hx => (mem_partsOfParity.mp hx).2)
    have h2a₁ : 2 * ((partsOfParity .even p₁).sum / 2) = (partsOfParity .even p₁).sum := by
      rcases he₁_even with ⟨k, hk⟩; omega
    have h2a₂ : 2 * ((partsOfParity .even p₂).sum / 2) = (partsOfParity .even p₂).sum := by
      rcases he₂_even with ⟨k, hk⟩; omega
    have ho : partsOfParity .odd p₁ = partsOfParity .odd p₂ := by
      have hsnd := congrArg (fun x : Σ a, Nat.Partition a × Nat.Partition (n - 2 * a) => x.2.2.parts) h
      simpa using hsnd
    have hp₁_eq :
        (partsOfParity .even p₁).map (· / 2) = (partsOfParity .even p₂).map (· / 2) := by
      have hsnd := congrArg (fun x : Σ a, Nat.Partition a × Nat.Partition (n - 2 * a) => x.2.1.parts) h
      simpa [evenPartsEquiv] using hsnd
    have he : partsOfParity .even p₁ = partsOfParity .even p₂ := by
      have hreconst : ∀ p : Nat.Partition n,
          ((partsOfParity .even p).map (· / 2)).map (2 * ·) = partsOfParity .even p := by
        intro p
        rw [Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id (partsOfParity .even p)]
        refine Multiset.map_congr rfl fun i hi => ?_
        rcases (mem_partsOfParity.mp hi).2 with ⟨r, hr⟩
        dsimp
        omega
      rw [← hreconst p₁, ← hreconst p₂, hp₁_eq]
    apply Nat.Partition.ext
    rw [← partsOfParity_add_flip .even p₁, ← partsOfParity_add_flip .even p₂,
      Parity.flip_even, he, ho]
  · rintro ⟨a, p₁, p₂⟩ hmem
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_univ,
      true_and] at hmem
    rcases hmem with ⟨ha, hp₂_odd⟩
    have h2a_le : 2 * a ≤ n := by omega
    have hp₂_mem : ∀ i ∈ p₂.parts, Odd i := by
      simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp₂_odd
      intro i hi
      exact Nat.not_even_iff_odd.mp (hp₂_odd i hi)
    let pe := evenPartsEquiv a p₁
    let p : Nat.Partition n :=
      { parts := pe.1.parts + p₂.parts
        parts_pos := by
          intro i hi
          rcases Multiset.mem_add.mp hi with hi1 | hi2
          · exact pe.1.parts_pos hi1
          · exact p₂.parts_pos hi2
        parts_sum := by
          rw [Multiset.sum_add, pe.1.parts_sum, p₂.parts_sum]
          omega }
    have hpe_even : partsOfParity .even p = pe.1.parts := by
      unfold partsOfParity
      simp only [p, Multiset.filter_add, Parity.matches_even]
      have h1 : pe.1.parts.filter Even = pe.1.parts :=
        Multiset.filter_eq_self.mpr fun i hi => pe.2 i hi
      have h2 : p₂.parts.filter Even = 0 :=
        Multiset.filter_eq_nil.mpr fun i hi => Nat.not_even_iff_odd.mpr (hp₂_mem i hi)
      rw [h1, h2, add_zero]
    have hpe_odd : partsOfParity .odd p = p₂.parts := by
      unfold partsOfParity
      simp only [p, Multiset.filter_add, Parity.matches_odd]
      have h1 : pe.1.parts.filter Odd = 0 :=
        Multiset.filter_eq_nil.mpr fun i hi => Nat.not_odd_iff_even.mpr (pe.2 i hi)
      have h2 : p₂.parts.filter Odd = p₂.parts :=
        Multiset.filter_eq_self.mpr fun i hi => hp₂_mem i hi
      rw [h1, h2, zero_add]
    have hsum_e : (partsOfParity .even p).sum = 2 * a := by
      rw [hpe_even, pe.1.parts_sum]
    have hdiv_e : (partsOfParity .even p).sum / 2 = a := by omega
    refine ⟨p, Finset.mem_univ p, ?_⟩
    have hsigma :
        ∀ {a₁ a₂ : ℕ} {q₁ : Nat.Partition a₁} {r₁ : Nat.Partition (n - 2 * a₁)}
          {q₂ : Nat.Partition a₂} {r₂ : Nat.Partition (n - 2 * a₂)},
          a₁ = a₂ → q₁.parts = q₂.parts → r₁.parts = r₂.parts →
          (⟨a₁, (q₁, r₁)⟩ : Σ a, Nat.Partition a × Nat.Partition (n - 2 * a)) =
            ⟨a₂, (q₂, r₂)⟩ := by
      intro a₁ a₂ q₁ r₁ q₂ r₂ hEq hq hr
      subst hEq
      exact congrArg (Sigma.mk a₁) (Prod.ext (Nat.Partition.ext hq) (Nat.Partition.ext hr))
    refine hsigma hdiv_e ?_ hpe_odd
    simp only [evenPartsEquiv, Equiv.coe_fn_symm_mk, hpe_even, pe, Equiv.coe_fn_mk,
      Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id p₁.parts]
    refine Multiset.map_congr rfl fun i _ => ?_
    dsimp
    omega

/-! #### Finite Beta-Sets -/

/-- Helper: `2 * (k * (k - 1) / 2) = k * (k - 1)` for all `k : ℕ`. -/
private theorem two_mul_choose2 (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have h2 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    have hEq : (k + 1) * (k + 1 - 1) = k * (k + 1) := by
      simp [mul_comm]
    rw [hEq]
    exact Nat.mul_div_cancel' h2

/-- Helper: `2 * (k * (k + 1) / 2) = k * (k + 1)` for all `k : ℕ`. -/
private theorem two_mul_tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

/-- Helper: `k ≤ k * (k + 1) / 2` for all `k : ℕ`. -/
private theorem le_tri (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  have h2 := two_mul_tri k
  have hle : 2 * k ≤ k * (k + 1) := by
    cases k with
    | zero => simp
    | succ k =>
      calc
        2 * (k + 1) = (k + 1) * 2 := mul_comm _ _
        _ ≤ (k + 1) * (k + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Helper: `(k + 1) * k / 2 = k + k * (k - 1) / 2` for all `k : ℕ`. -/
private theorem choose2_succ (k : ℕ) : (k + 1) * k / 2 = k + k * (k - 1) / 2 := by
  have h1 := two_mul_choose2 k
  have h2 := two_mul_choose2 (k + 1)
  have hsub : (k + 1) * (k + 1 - 1) = (k + 1) * k := by simp
  rw [hsub] at h2
  have hring : (k + 1) * k = 2 * k + k * (k - 1) := by
    cases k with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

/-- Helper: sum of `0 .. M - 1` equals `M * (M - 1) / 2`. -/
private theorem sum_range_id_eq (M : ℕ) :
    (∑ k ∈ Finset.range M, k) = M * (M - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 := two_mul_choose2 M
    have h2 := two_mul_choose2 (M + 1)
    have hmul : 2 * (M * (M - 1) / 2 + M) = (M + 1) * M := by
      cases M with
      | zero => simp
      | succ k =>
        have hEq : 2 * ((k + 1) * k / 2) = (k + 1) * k := by
          simpa using h1
        calc
          2 * ((k + 1) * (k + 1 - 1) / 2 + (k + 1))
              = 2 * ((k + 1) * k / 2) + 2 * (k + 1) := by simp [mul_add]
          _ = (k + 1) * k + 2 * (k + 1) := by rw [hEq]
          _ = (k + 1 + 1) * (k + 1) := by ring
    have hsub : (M + 1) * (M + 1 - 1) = (M + 1) * M := by simp
    omega

/-- Helper: `∑ i : Fin M, (M - 1 - i.1) = M * (M - 1) / 2`. -/
private theorem sum_fin_rev_eq (M : ℕ) :
    (∑ i : Fin M, (M - 1 - i.1)) = M * (M - 1) / 2 := by
  rw [← sum_range_id_eq M]
  refine Finset.sum_bij (fun i _ => M - 1 - i.1) ?hi ?inj ?surj ?eq
  · intro i _
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by omega)
  · intro k hk
    have hklt : k < M := Finset.mem_range.mp hk
    exact ⟨⟨M - 1 - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro _ _; rfl

/-- Minimum sum of any finite set of natural numbers of cardinality `k`:
`S.card * (S.card - 1) / 2 ≤ ∑ x ∈ S, x`. -/
private theorem finset_choose2_le_sum (S : Finset ℕ) :
    S.card * (S.card - 1) / 2 ≤ ∑ x ∈ S, x := by
  induction hcard : S.card generalizing S with
  | zero =>
    simp
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hne
    have hm : m ∈ S := Finset.max'_mem S hne
    let S' := S.erase m
    have hcard' : S'.card = k := by
      rw [Finset.card_erase_of_mem hm, hcard]
      simp
    have hsub : S' ⊆ Finset.range m := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hne_m, hxS⟩
      have hle : x ≤ m := Finset.le_max' S x hxS
      exact Finset.mem_range.mpr (lt_of_le_of_ne hle hne_m)
    have hkm : k ≤ m := by
      calc
        k = S'.card := hcard'.symm
        _ ≤ (Finset.range m).card := Finset.card_le_card hsub
        _ = m := Finset.card_range m
    have hsum_split : ∑ x ∈ S, x = m + ∑ x ∈ S', x := by
      rw [← Finset.add_sum_erase S (fun x => x) hm]
    have hih := ih S' hcard'
    have hstep := choose2_succ k
    have hsubEq : (k + 1) * (k + 1 - 1) / 2 = (k + 1) * k / 2 := by simp
    omega

/-- Finite set of `M`-element beta-sets of weight `n`:
subsets `B ⊆ ℕ` of size `M` with `∑ x ∈ B, x = n + M * (M - 1) / 2`. -/
def betaFinset (M n : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (n + M)).powerset.filter fun B =>
    B.card = M ∧ (∑ x ∈ B, x) = n + M * (M - 1) / 2

/-- Membership characterization for `betaFinset M n`: the powerset ambient bound
`B ⊆ Finset.range (n + M)` holds automatically from cardinality and sum. -/
theorem mem_betaFinset {M n : ℕ} {B : Finset ℕ} :
    B ∈ betaFinset M n ↔ B.card = M ∧ (∑ x ∈ B, x) = n + M * (M - 1) / 2 := by
  unfold betaFinset
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact fun h => h.2
  · rintro ⟨hcard, hsum⟩
    refine ⟨?_, hcard, hsum⟩
    intro x hx
    rw [Finset.mem_range]
    have hMpos : 1 ≤ M := by
      have : 0 < B.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    let B' := B.erase x
    have hcard' : B'.card = k := by
      rw [Finset.card_erase_of_mem hx, hcard]
      simp
    have hmin := finset_choose2_le_sum B'
    rw [hcard'] at hmin
    have hsplit : x + ∑ y ∈ B', y = ∑ y ∈ B, y :=
      Finset.add_sum_erase B (fun y => y) hx
    have hdiff := choose2_succ k
    simp only [Nat.add_sub_cancel] at hsum
    omega

/-- Helper: strictly decreasing `w : Fin M → ℕ` satisfies `M - 1 - i.1 ≤ w i`. -/
private theorem rev_le_of_strictAnti {M : ℕ} {w : Fin M → ℕ}
    (hw : ∀ i : Fin M, (hi : i.1 + 1 < M) → w ⟨i.1 + 1, hi⟩ < w i) (i : Fin M) :
    M - 1 - i.1 ≤ w i := by
  have haux : ∀ d (k : Fin M), M - 1 - k.1 = d → d ≤ w k := by
    intro d
    induction d with
    | zero => intro k _; exact Nat.zero_le _
    | succ d ih =>
      intro k hk
      have hlt : k.1 + 1 < M := by omega
      have hih := ih ⟨k.1 + 1, hlt⟩ (by dsimp; omega)
      have hstep := hw k hlt
      omega
  exact haux (M - 1 - i.1) i rfl

/-- Helper: filtering out zeros does not change the sum of a `Multiset ℕ`. -/
private theorem multiset_sum_filter_ne_zero (s : Multiset ℕ) :
    (s.filter (· ≠ 0)).sum = s.sum := by
  have hsplit := congrArg Multiset.sum (Multiset.filter_add_not (· ≠ 0) s)
  rw [Multiset.sum_add] at hsplit
  have hzero : (s.filter (fun x => ¬ x ≠ 0)).sum = 0 := by
    have hrep : s.filter (fun x => ¬ x ≠ 0) =
        Multiset.replicate (s.filter (fun x => ¬ x ≠ 0)).card 0 :=
      Multiset.eq_replicate_card.mpr fun x hx => by
        simpa using (Multiset.mem_filter.mp hx).2
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_zero]
  omega

/-- Helper: `StrictAnti` from adjacent steps (local copy for `betaFinset` proofs). -/
private theorem strictAnti_of_step {L : ℕ} {v : Fin L → ℕ}
    (hv : ∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ < v i) :
    StrictAnti v := by
  intro i j hij
  have haux : ∀ d (a : ℕ) (ha : a + (d + 1) < L), v ⟨a + (d + 1), ha⟩ < v ⟨a, by omega⟩ := by
    intro d
    induction d with
    | zero => intro a ha; exact hv ⟨a, by omega⟩ ha
    | succ d ih =>
      intro a ha
      exact (hv ⟨a + (d + 1), by omega⟩ ha).trans (ih a (by omega))
  have h1 : (⟨i.1 + (j.1 - i.1 - 1 + 1), by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
  have h2 : (⟨i.1, i.2⟩ : Fin L) = i := Fin.ext rfl
  have hres := haux (j.1 - i.1 - 1) i.1 (by omega)
  rwa [h1, h2] at hres

/-- Exact beta-set bijection: for every `n ≤ M`, `betaFinset M n` has cardinality `partCount n`. -/
theorem card_betaFinset_eq_partCount {M n : ℕ} (h : n ≤ M) :
    (betaFinset M n).card = partCount n := by
  unfold partCount
  rw [← Finset.card_univ]
  symm
  refine Finset.card_bij
    (fun p _ =>
      have hcard_le : p.parts.card ≤ M := by
        have h1 : ∀ x ∈ p.parts, 1 ≤ x := fun x hx => p.parts_pos hx
        have hle := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) h1
        rw [smul_eq_mul, mul_one, p.parts_sum] at hle
        exact hle.trans h
      let s : {s : Multiset ℕ // s.card = M} :=
        ⟨p.parts + Multiset.replicate (M - p.parts.card) 0, by simp; omega⟩
      let v := sortedListEquiv M s
      Finset.univ.image (fun i : Fin M => v.1 i + (M - 1 - i.1)))
    ?hi ?inj ?surj
  · intro p _
    have hcard_le : p.parts.card ≤ M := by
      have h1 : ∀ x ∈ p.parts, 1 ≤ x := fun x hx => p.parts_pos hx
      have hle := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) h1
      rw [smul_eq_mul, mul_one, p.parts_sum] at hle
      exact hle.trans h
    let s : {s : Multiset ℕ // s.card = M} :=
      ⟨p.parts + Multiset.replicate (M - p.parts.card) 0, by simp; omega⟩
    let v := sortedListEquiv M s
    let β : Fin M → ℕ := fun i => v.1 i + (M - 1 - i.1)
    have hβ_step : ∀ i : Fin M, (hi : i.1 + 1 < M) → β ⟨i.1 + 1, hi⟩ < β i := by
      intro i hi
      have hv := v.2 i hi
      dsimp only [β]
      omega
    have hβ_inj : Function.Injective β := (strictAnti_of_step hβ_step).injective
    rw [mem_betaFinset]
    refine ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hβ_inj, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.sum_image (fun _ _ _ _ hEq => hβ_inj hEq)]
      simp only [β, Finset.sum_add_distrib, sum_fin_rev_eq]
      have hvsum : (∑ i : Fin M, v.1 i) = n := by
        rw [sortedListEquiv_sum M s]
        simp [s, p.parts_sum]
      rw [hvsum]
  · intro p₁ _ p₂ _ hEq
    have hrec : ∀ p : Nat.Partition n,
        have hcard_le : p.parts.card ≤ M := by
          have h1 : ∀ x ∈ p.parts, 1 ≤ x := fun x hx => p.parts_pos hx
          have hle := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) h1
          rw [smul_eq_mul, mul_one, p.parts_sum] at hle
          exact hle.trans h
        let s : {s : Multiset ℕ // s.card = M} :=
          ⟨p.parts + Multiset.replicate (M - p.parts.card) 0, by simp; omega⟩
        let v := sortedListEquiv M s
        let B := Finset.univ.image (fun i : Fin M => v.1 i + (M - 1 - i.1))
        have hBcard : B.card = M := by
          have hstep : ∀ i : Fin M, (hi : i.1 + 1 < M) →
              v.1 ⟨i.1 + 1, hi⟩ + (M - 1 - (i.1 + 1)) < v.1 i + (M - 1 - i.1) := by
            intro i hi; have := v.2 i hi; omega
          rw [Finset.card_image_of_injective _ (strictAnti_of_step hstep).injective,
            Finset.card_univ, Fintype.card_fin]
        ((List.ofFn (fun i : Fin M =>
          (sortedListEquiv M ⟨B.val, hBcard⟩).1 i - (M - 1 - i.1)) : Multiset ℕ).filter (· ≠ 0)) =
          p.parts := by
      intro p hcard_le s v B hBcard
      let β : Fin M → ℕ := fun i => v.1 i + (M - 1 - i.1)
      have hβ_step : ∀ i : Fin M, (hi : i.1 + 1 < M) → β ⟨i.1 + 1, hi⟩ < β i := by
        intro i hi; have := v.2 i hi; dsimp only [β]; omega
      have hβ_inj : Function.Injective β := (strictAnti_of_step hβ_step).injective
      have hBval : B.val = (List.ofFn β : Multiset ℕ) := by
        refine (Multiset.Nodup.ext B.nodup
          (Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr hβ_inj))).mpr fun x => ?_
        simp only [Finset.mem_val, B, Finset.mem_image, Finset.mem_univ, true_and,
          Multiset.mem_coe, List.mem_ofFn, β]
      have hw_eq : (sortedListEquiv M ⟨B.val, hBcard⟩).1 = β := by
        let βsub : {u : Fin M → ℕ // ∀ i : Fin M, (hi : i.1 + 1 < M) → u ⟨i.1 + 1, hi⟩ ≤ u i} :=
          ⟨β, fun i hi => le_of_lt (hβ_step i hi)⟩
        have hs_eq : (⟨B.val, hBcard⟩ : {t : Multiset ℕ // t.card = M}) =
            (sortedListEquiv M).symm βsub := by
          apply Subtype.ext
          exact hBval
        rw [hs_eq, (sortedListEquiv M).apply_symm_apply]
      have hfun : (fun i : Fin M =>
          (sortedListEquiv M ⟨B.val, hBcard⟩).1 i - (M - 1 - i.1)) = v.1 := by
        funext i
        rw [hw_eq]
        exact Nat.add_sub_cancel (v.1 i) (M - 1 - i.1)
      rw [hfun]
      have hofFn : (List.ofFn v.1 : Multiset ℕ) = s.1 :=
        congrArg Subtype.val ((sortedListEquiv M).left_inv s)
      rw [hofFn]
      simp only [s, Multiset.filter_add]
      have h1 : p.parts.filter (· ≠ 0) = p.parts :=
        Multiset.filter_eq_self.mpr fun x hx => Nat.ne_of_gt (p.parts_pos hx)
      have h2 : (Multiset.replicate (M - p.parts.card) 0).filter (· ≠ 0) = 0 :=
        Multiset.filter_eq_nil.mpr fun x hx => by
          rw [Multiset.mem_replicate] at hx
          simp [hx.2]
      rw [h1, h2, add_zero]
    apply Nat.Partition.ext
    rw [← hrec p₁, ← hrec p₂]
    simp only [hEq]
  · intro B hB
    rcases mem_betaFinset.mp hB with ⟨hBcard, hBsum⟩
    let w := sortedListEquiv M ⟨B.val, hBcard⟩
    have hw_strict : ∀ i : Fin M, (hi : i.1 + 1 < M) → w.1 ⟨i.1 + 1, hi⟩ < w.1 i :=
      (sortedListEquiv_nodup_iff M ⟨B.val, hBcard⟩).mp B.nodup
    have hw_ge : ∀ i : Fin M, M - 1 - i.1 ≤ w.1 i := rev_le_of_strictAnti hw_strict
    let v_fun : Fin M → ℕ := fun i => w.1 i - (M - 1 - i.1)
    have hv_dec : ∀ i : Fin M, (hi : i.1 + 1 < M) → v_fun ⟨i.1 + 1, hi⟩ ≤ v_fun i := by
      intro i hi
      have hst := hw_strict i hi
      dsimp only [v_fun]
      omega
    have hv_sum : (∑ i : Fin M, v_fun i) = n := by
      have hadd : (∑ i : Fin M, v_fun i) + (∑ i : Fin M, (M - 1 - i.1)) = ∑ i : Fin M, w.1 i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hw_ge i)
      have hwsum : (∑ i : Fin M, w.1 i) = n + M * (M - 1) / 2 := by
        rw [sortedListEquiv_sum M ⟨B.val, hBcard⟩]
        simpa using hBsum
      rw [sum_fin_rev_eq, hwsum] at hadd
      omega
    let ms : Multiset ℕ := (List.ofFn v_fun : Multiset ℕ)
    let p : Nat.Partition n :=
      { parts := ms.filter (· ≠ 0)
        parts_pos := fun hx => Nat.pos_of_ne_zero (Multiset.mem_filter.mp hx).2
        parts_sum := by
          rw [multiset_sum_filter_ne_zero]
          simpa [ms, List.sum_ofFn] using hv_sum }
    refine ⟨p, Finset.mem_univ p, ?_⟩
    have hms_card : ms.card = M := by simp [ms]
    have hms_split_raw := Multiset.filter_add_not (· ≠ 0) ms
    have hp_card_le : p.parts.card ≤ M := by
      have hc := congrArg Multiset.card hms_split_raw
      rw [Multiset.card_add, hms_card] at hc
      change p.parts.card + (ms.filter (fun x => ¬ x ≠ 0)).card = M at hc
      omega
    have hms_split : p.parts + Multiset.replicate (M - p.parts.card) 0 = ms := by
      have hzero_card : (ms.filter (fun x => ¬ x ≠ 0)).card = M - p.parts.card := by
        have hc := congrArg Multiset.card hms_split_raw
        rw [Multiset.card_add, hms_card] at hc
        change p.parts.card + (ms.filter (fun x => ¬ x ≠ 0)).card = M at hc
        omega
      have hzero_rep : ms.filter (fun x => ¬ x ≠ 0) = Multiset.replicate (M - p.parts.card) 0 := by
        rw [← hzero_card]
        exact Multiset.eq_replicate_card.mpr fun x hx => by
          simpa using (Multiset.mem_filter.mp hx).2
      rw [← hzero_rep]
      exact hms_split_raw
    have hv_eq :
        (sortedListEquiv M
          ⟨p.parts + Multiset.replicate (M - p.parts.card) 0, by simp; omega⟩).1 = v_fun := by
      let vsub : {u : Fin M → ℕ // ∀ i : Fin M, (hi : i.1 + 1 < M) → u ⟨i.1 + 1, hi⟩ ≤ u i} :=
        ⟨v_fun, hv_dec⟩
      have hs_eq :
          (⟨p.parts + Multiset.replicate (M - p.parts.card) 0, by simp; omega⟩ :
            {t : Multiset ℕ // t.card = M}) = (sortedListEquiv M).symm vsub := by
        apply Subtype.ext
        exact hms_split
      rw [hs_eq, (sortedListEquiv M).apply_symm_apply]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hv_eq]
    constructor
    · rintro ⟨i, rfl⟩
      have hcancel : v_fun i + (M - 1 - i.1) = w.1 i := Nat.sub_add_cancel (hw_ge i)
      rw [hcancel]
      exact (sortedListEquiv_mem M ⟨B.val, hBcard⟩ (w.1 i)).mpr ⟨i, rfl⟩
    · intro hxB
      rcases (sortedListEquiv_mem M ⟨B.val, hBcard⟩ x).mp hxB with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [Nat.sub_add_cancel (hw_ge i), hi]

/-! #### 2-Core / 2-Quotient Decomposition of `betaFinset (2 * n) n` -/

/-- Even-quotient cardinality `c₀` indexed by the triangular parameter `m : ℕ`. -/
private def triC0 (n m : ℕ) : ℕ :=
  if m % 2 = 0 then n - m / 2 else n + m / 2 + 1

/-- Odd-quotient cardinality `c₁` indexed by the triangular parameter `m : ℕ`. -/
private def triC1 (n m : ℕ) : ℕ :=
  if m % 2 = 0 then n + m / 2 else n - (m / 2 + 1)

/-- Inverse index recovering `m` from `c₀ ∈ {0, ..., 2 * n}`. -/
private def triIndex (n c₀ : ℕ) : ℕ :=
  if c₀ ≤ n then 2 * (n - c₀) else 2 * (c₀ - n) - 1

private theorem triC0_add_triC1 {n m : ℕ} (hm : m ≤ 2 * n) :
    triC0 n m + triC1 n m = 2 * n := by
  unfold triC0 triC1
  split_ifs <;> omega

private theorem triC0_triIndex {n c₀ : ℕ} (hc : c₀ ≤ 2 * n) :
    triC0 n (triIndex n c₀) = c₀ := by
  unfold triC0 triIndex
  split_ifs <;> omega

private theorem triIndex_triC0 {n m : ℕ} (hm : m ≤ 2 * n) :
    triIndex n (triC0 n m) = m := by
  unfold triIndex triC0
  split_ifs <;> omega

private theorem triIndex_le {n c₀ : ℕ} (hc : c₀ ≤ 2 * n) :
    triIndex n c₀ ≤ 2 * n := by
  unfold triIndex
  split_ifs <;> omega

/-- Core 2-core weight identity in pure `ℕ`:
`2 * C(c₀, 2) + 2 * C(c₁, 2) + c₁ = C(2 * n, 2) + m * (m + 1) / 2`. -/
private theorem two_core_sum_identity {n m : ℕ} (hm : m ≤ 2 * n) :
    2 * (triC0 n m * (triC0 n m - 1) / 2) +
      2 * (triC1 n m * (triC1 n m - 1) / 2) + triC1 n m =
    (2 * n) * (2 * n - 1) / 2 + m * (m + 1) / 2 := by
  rw [two_mul_choose2, two_mul_choose2]
  have h2n : (2 * n) * (2 * n - 1) / 2 = n * (2 * n - 1) := by
    have : (2 * n) * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by decide)]
  rw [h2n]
  unfold triC0 triC1
  by_cases hpar : m % 2 = 0
  · rw [ite_eq_left hpar, ite_eq_left hpar]
    set r := m / 2
    have hm_eq : m = 2 * r := by omega
    have hr_le : r ≤ n := by omega
    have htri : m * (m + 1) / 2 = r * (2 * r + 1) := by
      rw [hm_eq]
      have : 2 * r * (2 * r + 1) = 2 * (r * (2 * r + 1)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by decide)]
    rw [htri]
    rcases eq_or_lt_of_le hr_le with rfl | hlt
    · cases r with
      | zero => simp
      | succ k =>
        have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        have h2 : k + 1 + (k + 1) = 2 * (k + 1) := by omega
        rw [Nat.sub_self, h2, h1]
        ring
    · obtain ⟨d, hd⟩ : ∃ d, n = r + d + 1 := ⟨n - r - 1, by omega⟩
      subst hd
      have h1 : r + d + 1 - r = d + 1 := by omega
      have h2 : r + d + 1 + r = 2 * r + d + 1 := by omega
      have h3 : 2 * (r + d + 1) - 1 = 2 * r + 2 * d + 1 := by omega
      rw [h1, h2, h3]
      simp only [Nat.add_sub_cancel]
      ring
  · rw [ite_eq_right hpar, ite_eq_right hpar]
    set r := m / 2
    have hm_eq : m = 2 * r + 1 := by omega
    have hr_le : r + 1 ≤ n := by omega
    have htri : m * (m + 1) / 2 = (2 * r + 1) * (r + 1) := by
      rw [hm_eq]
      have : (2 * r + 1) * (2 * r + 1 + 1) = 2 * ((2 * r + 1) * (r + 1)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by decide)]
    rw [htri]
    obtain ⟨d, hd⟩ : ∃ d, n = r + 1 + d := ⟨n - (r + 1), by omega⟩
    subst hd
    have h1 : r + 1 + d - (r + 1) = d := by omega
    have h2 : 2 * (r + 1 + d) - 1 = 2 * r + 2 * d + 1 := by omega
    rw [h1, h2]
    cases d with
    | zero =>
      simp only [Nat.add_sub_cancel, zero_mul, add_zero]
      ring
    | succ d' =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Automatic beta-set size bounds: whenever `2 * a + 2 * b + m * (m + 1) / 2 = n`,
both `a ≤ triC0 n m` and `b ≤ triC1 n m` hold automatically. -/
private theorem beta_bounds_of_two_core {n m a b : ℕ}
    (hsum : 2 * a + 2 * b + m * (m + 1) / 2 = n) :
    m ≤ 2 * n ∧ a ≤ triC0 n m ∧ b ≤ triC1 n m := by
  have hm_le_n : m ≤ n := (le_tri m).trans (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · unfold triC0
    by_cases hpar : m % 2 = 0
    · rw [ite_eq_left hpar]
      set r := m / 2
      have hm_eq : m = 2 * r := by omega
      have htri : m * (m + 1) / 2 = 2 * (r * r) + r := by
        rw [hm_eq]
        have : 2 * r * (2 * r + 1) = 2 * (2 * (r * r) + r) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      have hrr : r ≤ r * r := by
        cases r with
        | zero => simp
        | succ k =>
          have : (k + 1) * 1 ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
      omega
    · rw [ite_eq_right hpar]
      omega
  · unfold triC1
    by_cases hpar : m % 2 = 0
    · rw [ite_eq_left hpar]
      omega
    · rw [ite_eq_right hpar]
      set r := m / 2
      have hm_eq : m = 2 * r + 1 := by omega
      have htri : m * (m + 1) / 2 = 2 * (r * r) + 3 * r + 1 := by
        rw [hm_eq]
        have : (2 * r + 1) * (2 * r + 1 + 1) = 2 * (2 * (r * r) + 3 * r + 1) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      omega

/-- Helper: reconstructing a `Finset ℕ` from its even and odd half-sets. -/
private theorem even_odd_halves_reconstruct (B : Finset ℕ) :
    ((B.filter Even).image (· / 2)).image (2 * ·) ∪
      ((B.filter Odd).image (· / 2)).image (fun y => 2 * y + 1) = B := by
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (⟨y, ⟨z, ⟨hzB, hze⟩, rfl⟩, rfl⟩ | ⟨y, ⟨z, ⟨hzB, hzo⟩, rfl⟩, rfl⟩)
    · rcases hze with ⟨r, hr⟩
      have : 2 * (z / 2) = z := by omega
      rwa [this]
    · rcases hzo with ⟨r, hr⟩
      have : 2 * (z / 2) + 1 = z := by omega
      rwa [this]
  · intro hxB
    rcases Nat.even_or_odd x with hxe | hxo
    · left
      refine ⟨x / 2, ⟨x, ⟨hxB, hxe⟩, rfl⟩, ?_⟩
      rcases hxe with ⟨r, hr⟩
      omega
    · right
      refine ⟨x / 2, ⟨x, ⟨hxB, hxo⟩, rfl⟩, ?_⟩
      rcases hxo with ⟨r, hr⟩
      omega

/-- Helper: disjointness of `2 * B₀` and `2 * B₁ + 1`. -/
private theorem disjoint_image_two_mul_odd (B₀ B₁ : Finset ℕ) :
    Disjoint (B₀.image (2 * ·)) (B₁.image (fun y => 2 * y + 1)) := by
  rw [Finset.disjoint_left]
  intro x hx0 hx1
  rcases Finset.mem_image.mp hx0 with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hx1 with ⟨b, _, hEq⟩
  omega

/-- Helper: recovering `B₀` from `2 * B₀ ∪ (2 * B₁ + 1)`. -/
private theorem filter_even_halves_union (B₀ B₁ : Finset ℕ) :
    ((B₀.image (2 * ·) ∪ B₁.image (fun y => 2 * y + 1)).filter Even).image (· / 2) = B₀ := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨x, ⟨hx0 | hx1, hxe⟩, rfl⟩
    · rcases hx0 with ⟨a, ha, rfl⟩
      have : 2 * a / 2 = a := by omega
      rwa [this]
    · rcases hx1 with ⟨b, _, rfl⟩
      rcases hxe with ⟨r, hr⟩
      omega
  · intro hy
    refine ⟨2 * y, ⟨Or.inl ⟨y, hy, rfl⟩, even_two_mul y⟩, by omega⟩

/-- Helper: recovering `B₁` from `2 * B₀ ∪ (2 * B₁ + 1)`. -/
private theorem filter_odd_halves_union (B₀ B₁ : Finset ℕ) :
    ((B₀.image (2 * ·) ∪ B₁.image (fun y => 2 * y + 1)).filter Odd).image (· / 2) = B₁ := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨x, ⟨hx0 | hx1, hxo⟩, rfl⟩
    · rcases hx0 with ⟨a, _, rfl⟩
      rcases hxo with ⟨r, hr⟩
      omega
    · rcases hx1 with ⟨b, hb, rfl⟩
      have : (2 * b + 1) / 2 = b := by omega
      rwa [this]
  · intro hy
    refine ⟨2 * y + 1, ⟨Or.inr ⟨y, hy, rfl⟩, ⟨y, rfl⟩⟩, by omega⟩

/-- Helper: cardinality of `2 * B₀ ∪ (2 * B₁ + 1)` is `B₀.card + B₁.card`. -/
private theorem card_union_even_odd_images (B₀ B₁ : Finset ℕ) :
    (B₀.image (2 * ·) ∪ B₁.image (fun y => 2 * y + 1)).card = B₀.card + B₁.card := by
  rw [Finset.card_union_of_disjoint (disjoint_image_two_mul_odd B₀ B₁)]
  rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
  rw [Finset.card_image_of_injective _ (fun a b h => by omega)]

/-- Helper: sum of `2 * B₀ ∪ (2 * B₁ + 1)` is `2 * ∑ B₀ + 2 * ∑ B₁ + B₁.card`. -/
private theorem sum_union_even_odd_images (B₀ B₁ : Finset ℕ) :
    (∑ x ∈ B₀.image (2 * ·) ∪ B₁.image (fun y => 2 * y + 1), x) =
      2 * (∑ y ∈ B₀, y) + 2 * (∑ y ∈ B₁, y) + B₁.card := by
  rw [Finset.sum_union (disjoint_image_two_mul_odd B₀ B₁)]
  rw [Finset.sum_image (fun a _ b _ h => by omega)]
  rw [Finset.sum_image (fun a _ b _ h => by omega)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
    mul_one, add_assoc]

/-- 2-core / 2-quotient convolution identity for `partCount n` via `betaFinset (2 * n) n`. -/
theorem partCount_eq_sum_triangular_conv (n : ℕ) :
    partCount n =
      ∑ a ∈ Finset.range (n / 2 + 1),
        partCount a *
          (∑ k ∈ Finset.range (n - 2 * a + 1),
            if k * (k + 1) / 2 ≤ n - 2 * a ∧ Even (n - 2 * a - k * (k + 1) / 2) then
              partCount ((n - 2 * a - k * (k + 1) / 2) / 2)
            else 0) := by
  let idx : Finset (ℕ × ℕ) :=
    ((Finset.range (n / 2 + 1)) ×ˢ (Finset.range (n + 1))).filter fun ak =>
      2 * ak.1 + ak.2 * (ak.2 + 1) / 2 ≤ n ∧ Even (n - 2 * ak.1 - ak.2 * (ak.2 + 1) / 2)
  have hrhs_idx :
      (∑ a ∈ Finset.range (n / 2 + 1),
          partCount a *
            (∑ k ∈ Finset.range (n - 2 * a + 1),
              if k * (k + 1) / 2 ≤ n - 2 * a ∧ Even (n - 2 * a - k * (k + 1) / 2) then
                partCount ((n - 2 * a - k * (k + 1) / 2) / 2)
              else 0)) =
        ∑ ak ∈ idx,
          partCount ak.1 * partCount ((n - 2 * ak.1 - ak.2 * (ak.2 + 1) / 2) / 2) := by
    have hinner : ∀ a ∈ Finset.range (n / 2 + 1),
        (∑ k ∈ Finset.range (n - 2 * a + 1),
          if k * (k + 1) / 2 ≤ n - 2 * a ∧ Even (n - 2 * a - k * (k + 1) / 2) then
            partCount ((n - 2 * a - k * (k + 1) / 2) / 2)
          else 0) =
        ∑ k ∈ Finset.range (n + 1),
          if 2 * a + k * (k + 1) / 2 ≤ n ∧ Even (n - 2 * a - k * (k + 1) / 2) then
            partCount ((n - 2 * a - k * (k + 1) / 2) / 2)
          else 0 := by
      intro a ha
      have ha_le : 2 * a ≤ n := by
        have := Finset.mem_range.mp ha
        omega
      have hsub : Finset.range (n - 2 * a + 1) ⊆ Finset.range (n + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hiff : k * (k + 1) / 2 ≤ n - 2 * a ↔ 2 * a + k * (k + 1) / 2 ≤ n := by omega
        simp [hiff]
      · intro k _ hk_not
        have hgt : n - 2 * a < k := by
          rw [Finset.mem_range] at hk_not
          omega
        have htri : k ≤ k * (k + 1) / 2 := le_tri k
        have hneg : ¬ (2 * a + k * (k + 1) / 2 ≤ n ∧ Even (n - 2 * a - k * (k + 1) / 2)) := by
          intro h
          omega
        rw [ite_eq_right hneg]
    calc
      (∑ a ∈ Finset.range (n / 2 + 1),
          partCount a *
            (∑ k ∈ Finset.range (n - 2 * a + 1),
              if k * (k + 1) / 2 ≤ n - 2 * a ∧ Even (n - 2 * a - k * (k + 1) / 2) then
                partCount ((n - 2 * a - k * (k + 1) / 2) / 2)
              else 0))
          = ∑ a ∈ Finset.range (n / 2 + 1),
              ∑ k ∈ Finset.range (n + 1),
                if 2 * a + k * (k + 1) / 2 ≤ n ∧ Even (n - 2 * a - k * (k + 1) / 2) then
                  partCount a * partCount ((n - 2 * a - k * (k + 1) / 2) / 2)
                else 0 := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [hinner a ha, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> simp
      _ = ∑ ak ∈ (Finset.range (n / 2 + 1)) ×ˢ (Finset.range (n + 1)),
            if 2 * ak.1 + ak.2 * (ak.2 + 1) / 2 ≤ n ∧ Even (n - 2 * ak.1 - ak.2 * (ak.2 + 1) / 2) then
              partCount ak.1 * partCount ((n - 2 * ak.1 - ak.2 * (ak.2 + 1) / 2) / 2)
            else 0 := by
            rw [Finset.sum_product]
      _ = ∑ ak ∈ idx,
            partCount ak.1 * partCount ((n - 2 * ak.1 - ak.2 * (ak.2 + 1) / 2) / 2) := by
            rw [Finset.sum_filter]
  rw [hrhs_idx]
  have hbeta_rhs :
      (∑ ak ∈ idx,
          partCount ak.1 * partCount ((n - 2 * ak.1 - ak.2 * (ak.2 + 1) / 2) / 2)) =
        (idx.sigma fun ak =>
          betaFinset (triC0 n ak.2) ak.1 ×ˢ
            betaFinset (triC1 n ak.2) ((n - 2 * ak.1 - ak.2 * (ak.2 + 1) / 2) / 2)).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun ak hak => ?_
    rcases Finset.mem_filter.mp hak with ⟨_, hle, heven⟩
    have hsum :
        2 * ak.1 + 2 * ((n - 2 * ak.1 - ak.2 * (ak.2 + 1) / 2) / 2) +
          ak.2 * (ak.2 + 1) / 2 = n := by
      rcases heven with ⟨r, hr⟩
      omega
    have hbounds := beta_bounds_of_two_core hsum
    rw [Finset.card_product, card_betaFinset_eq_partCount hbounds.2.1,
      card_betaFinset_eq_partCount hbounds.2.2]
  rw [hbeta_rhs, ← card_betaFinset_eq_partCount (M := 2 * n) (by omega)]
  refine Finset.card_bij
    (fun B _ =>
      let B₀ := (B.filter Even).image (· / 2)
      let B₁ := (B.filter Odd).image (· / 2)
      let a := (∑ y ∈ B₀, y) - B₀.card * (B₀.card - 1) / 2
      let k := triIndex n B₀.card
      ⟨(a, k), (B₀, B₁)⟩)
    ?hi ?inj ?surj
  · intro B hB
    rcases mem_betaFinset.mp hB with ⟨hBcard, hBsum⟩
    dsimp only
    set B₀ := (B.filter Even).image (· / 2)
    set B₁ := (B.filter Odd).image (· / 2)
    have hrec : B₀.image (2 * ·) ∪ B₁.image (fun y => 2 * y + 1) = B :=
      even_odd_halves_reconstruct B
    have hc_add : B₀.card + B₁.card = 2 * n := by
      rw [← card_union_even_odd_images B₀ B₁, hrec, hBcard]
    have hsum_split :
        2 * (∑ y ∈ B₀, y) + 2 * (∑ y ∈ B₁, y) + B₁.card = n + (2 * n) * (2 * n - 1) / 2 := by
      rw [← sum_union_even_odd_images B₀ B₁, hrec, hBsum]
    have hmin₀ : B₀.card * (B₀.card - 1) / 2 ≤ ∑ y ∈ B₀, y := finset_choose2_le_sum B₀
    have hmin₁ : B₁.card * (B₁.card - 1) / 2 ≤ ∑ y ∈ B₁, y := finset_choose2_le_sum B₁
    set a := (∑ y ∈ B₀, y) - B₀.card * (B₀.card - 1) / 2
    set b := (∑ y ∈ B₁, y) - B₁.card * (B₁.card - 1) / 2
    set k := triIndex n B₀.card
    have hk_le : k ≤ 2 * n := triIndex_le (by omega)
    have hc0 : triC0 n k = B₀.card := triC0_triIndex (by omega)
    have hc1 : triC1 n k = B₁.card := by
      have := triC0_add_triC1 hk_le
      omega
    have hid := two_core_sum_identity hk_le
    rw [hc0, hc1] at hid
    have h2abk : 2 * a + 2 * b + k * (k + 1) / 2 = n := by
      have ha_eq : ∑ y ∈ B₀, y = a + B₀.card * (B₀.card - 1) / 2 := (Nat.sub_add_cancel hmin₀).symm
      have hb_eq : ∑ y ∈ B₁, y = b + B₁.card * (B₁.card - 1) / 2 := (Nat.sub_add_cancel hmin₁).symm
      omega
    have hk_le_n : k ≤ n := (le_tri k).trans (by omega)
    have hb_eq_div : (n - 2 * a - k * (k + 1) / 2) / 2 = b := by omega
    simp only [Finset.mem_sigma, Finset.mem_product, mem_betaFinset]
    refine ⟨?_, ⟨hc0.symm, ?_⟩, ⟨hc1.symm, ?_⟩⟩
    · simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, by omega, ⟨b, by omega⟩⟩
    · rw [hc0]
      omega
    · rw [hc1, hb_eq_div]
      omega
  · intro B₁ _ B₂ _ h
    have hpair :
        ((B₁.filter Even).image (· / 2), (B₁.filter Odd).image (· / 2)) =
          ((B₂.filter Even).image (· / 2), (B₂.filter Odd).image (· / 2)) :=
      congrArg Sigma.snd h
    rcases Prod.mk.inj hpair with ⟨h0, h1⟩
    rw [← even_odd_halves_reconstruct B₁, ← even_odd_halves_reconstruct B₂, h0, h1]
  · rintro ⟨⟨a, k⟩, ⟨B₀, B₁⟩⟩ hmem
    simp only [Finset.mem_sigma, Finset.mem_product, idx, Finset.mem_filter, Finset.mem_range,
      mem_betaFinset] at hmem
    rcases hmem with ⟨⟨⟨_, _⟩, hle, heven⟩, ⟨hc0, hsum0⟩, ⟨hc1, hsum1⟩⟩
    set b := (n - 2 * a - k * (k + 1) / 2) / 2
    have h2abk : 2 * a + 2 * b + k * (k + 1) / 2 = n := by
      rcases heven with ⟨r, hr⟩
      omega
    have hk_le : k ≤ 2 * n := (beta_bounds_of_two_core h2abk).1
    let B := B₀.image (2 * ·) ∪ B₁.image (fun y => 2 * y + 1)
    have hB_mem : B ∈ betaFinset (2 * n) n := by
      rw [mem_betaFinset]
      refine ⟨?_, ?_⟩
      · rw [card_union_even_odd_images, hc0, hc1, triC0_add_triC1 hk_le]
      · rw [sum_union_even_odd_images, hsum0, hsum1, hc1]
        have hid := two_core_sum_identity hk_le
        omega
    refine ⟨B, hB_mem, ?_⟩
    have hB0 : (B.filter Even).image (· / 2) = B₀ := filter_even_halves_union B₀ B₁
    have hB1 : (B.filter Odd).image (· / 2) = B₁ := filter_odd_halves_union B₀ B₁
    have ha_rec : (∑ y ∈ B₀, y) - B₀.card * (B₀.card - 1) / 2 = a := by
      rw [hsum0, hc0]
      omega
    have hk_rec : triIndex n B₀.card = k := by
      rw [hc0, triIndex_triC0 hk_le]
    dsimp only
    rw [hB0, hB1, ha_rec, hk_rec]

/-- **Gauss's triangular-number identity** for odd-part partitions:
`oddPartCount n = ∑_{k, T_k ≤ n, 2 ∣ (n - T_k)} partCount ((n - T_k) / 2)`. -/
theorem oddPartCount_eq_sum_triangular (n : ℕ) :
    oddPartCount n =
      ∑ k ∈ Finset.range (n + 1),
        if k * (k + 1) / 2 ≤ n ∧ Even (n - k * (k + 1) / 2) then
          partCount ((n - k * (k + 1) / 2) / 2)
        else 0 := by
  let G : ℕ → ℕ := fun m =>
    ∑ k ∈ Finset.range (m + 1),
      if k * (k + 1) / 2 ≤ m ∧ Even (m - k * (k + 1) / 2) then
        partCount ((m - k * (k + 1) / 2) / 2)
      else 0
  change oddPartCount n = G n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hconv :
        (∑ a ∈ Finset.range (n / 2 + 1), partCount a * oddPartCount (n - 2 * a)) =
          ∑ a ∈ Finset.range (n / 2 + 1), partCount a * G (n - 2 * a) := by
      rw [← partCount_eq_sum_even_odd n]
      exact partCount_eq_sum_triangular_conv n
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hconv
    simp only [mul_zero, Nat.sub_zero, partCount_zero, one_mul] at hconv
    have htail :
        (∑ a ∈ Finset.range (n / 2), partCount (a + 1) * oddPartCount (n - 2 * (a + 1))) =
          ∑ a ∈ Finset.range (n / 2), partCount (a + 1) * G (n - 2 * (a + 1)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_lt : a < n / 2 := Finset.mem_range.mp ha
      have hsub_lt : n - 2 * (a + 1) < n := by omega
      rw [ih (n - 2 * (a + 1)) hsub_lt]
    rw [htail] at hconv
    exact Nat.add_left_cancel hconv

/-- General subset extraction from Gauss's triangular-number identity: any finite set `S`
of triangular indices with `T_k ≤ n` and `Even (n - T_k)` yields a lower bound on
`oddPartCount n`. -/
theorem sum_triangular_subset_le_oddPartCount (n : ℕ) (S : Finset ℕ)
    (hS : ∀ k ∈ S, k * (k + 1) / 2 ≤ n ∧ Even (n - k * (k + 1) / 2)) :
    (∑ k ∈ S, partCount ((n - k * (k + 1) / 2) / 2)) ≤ oddPartCount n := by
  rw [oddPartCount_eq_sum_triangular n]
  have hsub : S ⊆ Finset.range (n + 1) := by
    intro k hk
    have hle := (hS k hk).1
    have hkt := le_tri k
    exact Finset.mem_range.mpr (by omega)
  calc
    (∑ k ∈ S, partCount ((n - k * (k + 1) / 2) / 2))
        = ∑ k ∈ S,
            if k * (k + 1) / 2 ≤ n ∧ Even (n - k * (k + 1) / 2) then
              partCount ((n - k * (k + 1) / 2) / 2)
            else 0 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [ite_eq_left (hS k hk)]
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          if k * (k + 1) / 2 ≤ n ∧ Even (n - k * (k + 1) / 2) then
            partCount ((n - k * (k + 1) / 2) / 2)
          else 0 :=
        Finset.sum_le_sum_of_subset hsub

/-- Four-term Gauss lower bound for even arguments (`k = 0, 3, 4, 7`):
`p(r) + p(r - 3) + p(r - 5) + p(r - 14) ≤ oddPartCount (2 * r)`. -/
theorem oddPartCount_even_ge_4_terms (r : ℕ) :
    partCount r + (if 3 ≤ r then partCount (r - 3) else 0) +
      (if 5 ≤ r then partCount (r - 5) else 0) +
      (if 14 ≤ r then partCount (r - 14) else 0) ≤ oddPartCount (2 * r) := by
  rw [oddPartCount_eq_sum_triangular (2 * r)]
  let f : ℕ → ℕ := fun k =>
    if k * (k + 1) / 2 ≤ 2 * r ∧ Even (2 * r - k * (k + 1) / 2) then
      partCount ((2 * r - k * (k + 1) / 2) / 2)
    else 0
  let S : Finset ℕ := ({0, 3, 4, 7} : Finset ℕ).filter (fun k => k < 2 * r + 1)
  have hsub : S ⊆ Finset.range (2 * r + 1) := by
    intro k hk
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
  have hle := Finset.sum_le_sum_of_subset (f := f) hsub
  have hS_eq : (∑ k ∈ S, f k) = f 0 + f 3 + f 4 + f 7 := by
    have hsplit : ∑ k ∈ S, f k = ∑ k ∈ ({0, 3, 4, 7} : Finset ℕ), if k < 2 * r + 1 then f k else 0 := by
      rw [Finset.sum_filter]
    rw [hsplit]
    have hterm : ∀ k ∈ ({0, 3, 4, 7} : Finset ℕ), (if k < 2 * r + 1 then f k else 0) = f k := by
      intro k _
      by_cases hlt : k < 2 * r + 1
      · rw [ite_eq_left hlt]
      · rw [ite_eq_right hlt]
        symm
        dsimp only [f]
        have hkt := le_tri k
        rw [ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl hterm]
    simp [Finset.sum_insert, add_assoc]
  have hf0 : f 0 = partCount r := by
    dsimp only [f]
    rw [ite_eq_left ⟨by omega, ⟨r, by omega⟩⟩]
    congr 1; omega
  have hf3 : f 3 = if 3 ≤ r then partCount (r - 3) else 0 := by
    dsimp only [f]
    by_cases h3 : 3 ≤ r
    · rw [ite_eq_left h3, ite_eq_left ⟨by omega, ⟨r - 3, by omega⟩⟩]
      congr 1; omega
    · rw [ite_eq_right h3, ite_eq_right (by omega)]
  have hf4 : f 4 = if 5 ≤ r then partCount (r - 5) else 0 := by
    dsimp only [f]
    by_cases h5 : 5 ≤ r
    · rw [ite_eq_left h5, ite_eq_left ⟨by omega, ⟨r - 5, by omega⟩⟩]
      congr 1; omega
    · rw [ite_eq_right h5, ite_eq_right (by omega)]
  have hf7 : f 7 = if 14 ≤ r then partCount (r - 14) else 0 := by
    dsimp only [f]
    by_cases h14 : 14 ≤ r
    · rw [ite_eq_left h14, ite_eq_left ⟨by omega, ⟨r - 14, by omega⟩⟩]
      congr 1; omega
    · rw [ite_eq_right h14, ite_eq_right (by omega)]
  rw [hS_eq, hf0, hf3, hf4, hf7] at hle
  exact hle

/-- Four-term Gauss lower bound for odd arguments (`k = 1, 2, 5, 6`):
`p(r) + p(r - 1) + p(r - 7) + p(r - 10) ≤ oddPartCount (2 * r + 1)`. -/
theorem oddPartCount_odd_ge_4_terms (r : ℕ) :
    partCount r + (if 1 ≤ r then partCount (r - 1) else 0) +
      (if 7 ≤ r then partCount (r - 7) else 0) +
      (if 10 ≤ r then partCount (r - 10) else 0) ≤ oddPartCount (2 * r + 1) := by
  rw [oddPartCount_eq_sum_triangular (2 * r + 1)]
  let f : ℕ → ℕ := fun k =>
    if k * (k + 1) / 2 ≤ 2 * r + 1 ∧ Even (2 * r + 1 - k * (k + 1) / 2) then
      partCount ((2 * r + 1 - k * (k + 1) / 2) / 2)
    else 0
  let S : Finset ℕ := ({1, 2, 5, 6} : Finset ℕ).filter (fun k => k < 2 * r + 2)
  have hsub : S ⊆ Finset.range (2 * r + 2) := by
    intro k hk
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
  have hle := Finset.sum_le_sum_of_subset (f := f) hsub
  have hS_eq : (∑ k ∈ S, f k) = f 1 + f 2 + f 5 + f 6 := by
    have hsplit : ∑ k ∈ S, f k = ∑ k ∈ ({1, 2, 5, 6} : Finset ℕ), if k < 2 * r + 2 then f k else 0 := by
      rw [Finset.sum_filter]
    rw [hsplit]
    have hterm : ∀ k ∈ ({1, 2, 5, 6} : Finset ℕ), (if k < 2 * r + 2 then f k else 0) = f k := by
      intro k _
      by_cases hlt : k < 2 * r + 2
      · rw [ite_eq_left hlt]
      · rw [ite_eq_right hlt]
        symm
        dsimp only [f]
        have hkt := le_tri k
        rw [ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl hterm]
    simp [Finset.sum_insert, add_assoc]
  have hf1 : f 1 = partCount r := by
    dsimp only [f]
    rw [ite_eq_left ⟨by omega, ⟨r, by omega⟩⟩]
    congr 1; omega
  have hf2 : f 2 = if 1 ≤ r then partCount (r - 1) else 0 := by
    dsimp only [f]
    by_cases h1 : 1 ≤ r
    · rw [ite_eq_left h1, ite_eq_left ⟨by omega, ⟨r - 1, by omega⟩⟩]
      congr 1; omega
    · rw [ite_eq_right h1, ite_eq_right (by omega)]
  have hf5 : f 5 = if 7 ≤ r then partCount (r - 7) else 0 := by
    dsimp only [f]
    by_cases h7 : 7 ≤ r
    · rw [ite_eq_left h7, ite_eq_left ⟨by omega, ⟨r - 7, by omega⟩⟩]
      congr 1; omega
    · rw [ite_eq_right h7, ite_eq_right (by omega)]
  have hf6 : f 6 = if 10 ≤ r then partCount (r - 10) else 0 := by
    dsimp only [f]
    by_cases h10 : 10 ≤ r
    · rw [ite_eq_left h10, ite_eq_left ⟨by omega, ⟨r - 10, by omega⟩⟩]
      congr 1; omega
    · rw [ite_eq_right h10, ite_eq_right (by omega)]
  rw [hS_eq, hf1, hf2, hf5, hf6] at hle
  exact hle

/-! ### Section 2: Exact Length-Shifted Bijection for `p_ou_ed .bw` -/

/-- Partitions of `n` into odd parts having length at least `j`. -/
def oddPartLenGe (j n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.odds n).filter (fun p => j ≤ p.parts.card)

/-- Count of odd-part partitions of `n` having length at least `j`. -/
def oddPartLenGeCount (j n : ℕ) : ℕ :=
  (oddPartLenGe j n).card

/-- Partitions of `n` into odd parts having length strictly less than `j`. -/
def oddPartLenLt (j n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.odds n).filter (fun p => p.parts.card < j)

/-- Count of odd-part partitions of `n` having length strictly less than `j`. -/
def oddPartLenLtCount (j n : ℕ) : ℕ :=
  (oddPartLenLt j n).card

theorem oddPartLenGeCount_add_lt (j n : ℕ) :
    oddPartLenGeCount j n + oddPartLenLtCount j n = oddPartCount n := by
  unfold oddPartLenGeCount oddPartLenLtCount oddPartLenGe oddPartLenLt oddPartCount
  have hlt :
      ((Nat.Partition.odds n).filter fun p => p.parts.card < j) =
        (Nat.Partition.odds n).filter fun p => ¬ j ≤ p.parts.card := by
    ext p
    simp
  rw [hlt]
  exact Finset.card_filter_add_card_filter_not (s := Nat.Partition.odds n)
    (fun p => j ≤ p.parts.card)

theorem oddPartLenGeCount_zero (n : ℕ) :
    oddPartLenGeCount 0 n = oddPartCount n := by
  unfold oddPartLenGeCount oddPartLenGe oddPartCount
  congr 1
  ext p
  simp

theorem oddPartLenGeCount_one {n : ℕ} (hn : 1 ≤ n) :
    oddPartLenGeCount 1 n = oddPartCount n := by
  unfold oddPartLenGeCount oddPartLenGe oddPartCount
  congr 1
  ext p
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro _
  have hne : p.parts ≠ 0 := by
    intro h0
    have hsum := p.parts_sum
    rw [h0, Multiset.sum_zero] at hsum
    omega
  exact Nat.one_le_iff_ne_zero.mpr (fun hc => hne (Multiset.card_eq_zero.mp hc))

/-- Helper: `∑ i : Fin j, (2 * (j - 1 - i.1) + 1) = j * j`. -/
private theorem sum_fin_rev_odd_eq_sq (j : ℕ) :
    (∑ i : Fin j, (2 * (j - 1 - i.1) + 1)) = j * j := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fin_rev_eq, two_mul_choose2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  cases j with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    ring

/-- Helper: strictly decreasing positive even integers `e : Fin j → ℕ` satisfy
`2 * (j - 1 - i.1) + 2 ≤ e i`. -/
private theorem rev_even_le_of_strictAnti {j : ℕ} {e : Fin j → ℕ}
    (he_pos : ∀ i : Fin j, 0 < e i)
    (he_even : ∀ i : Fin j, Even (e i))
    (he_strict : ∀ i : Fin j, (hi : i.1 + 1 < j) → e ⟨i.1 + 1, hi⟩ < e i) (i : Fin j) :
    2 * (j - 1 - i.1) + 2 ≤ e i := by
  have haux : ∀ d (k : Fin j), j - 1 - k.1 = d → 2 * d + 2 ≤ e k := by
    intro d
    induction d with
    | zero =>
      intro k _
      have hp := he_pos k
      rcases he_even k with ⟨r, hr⟩
      omega
    | succ d ih =>
      intro k hk
      have hlt : k.1 + 1 < j := by omega
      have hih := ih ⟨k.1 + 1, hlt⟩ (by dsimp; omega)
      have hst := he_strict k hlt
      rcases he_even k with ⟨r1, hr1⟩
      rcases he_even ⟨k.1 + 1, hlt⟩ with ⟨r2, hr2⟩
      omega
  exact haux (j - 1 - i.1) i rfl

/-- Helper: `List.ofFn v` is `Pairwise (· ≥ ·)` for weakly decreasing `v`. -/
private theorem pairwise_ofFn_ge {L : ℕ} {v : Fin L → ℕ}
    (hv : ∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ ≤ v i) :
    (List.ofFn v).Pairwise (· ≥ ·) := by
  have hanti : Antitone v := by
    intro i j hij
    have haux : ∀ d (a : ℕ) (ha : a + d < L), v ⟨a + d, ha⟩ ≤ v ⟨a, by omega⟩ := by
      intro d
      induction d with
      | zero => intro a _; exact le_rfl
      | succ d ih =>
        intro a ha
        exact (hv ⟨a + d, by omega⟩ ha).trans (ih a (by omega))
    have h1 : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
    have h2 : (⟨i.1, i.2⟩ : Fin L) = i := Fin.ext rfl
    have hres := haux (j.1 - i.1) i.1 (by omega)
    rwa [h1, h2] at hres
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn]
  exact hanti (Nat.le_of_lt hij)

/-- Exact length-shifted bijection for `p_ou_ed .bw n`:
`p_ou_ed .bw n = ∑_{j, j^2 ≤ n} oddPartLenGeCount j (n - j^2)`. -/
theorem p_ou_ed_bw_eq_sum_oddPartLenGe (n : ℕ) :
    p_ou_ed .bw n =
      ∑ j ∈ Finset.range (n + 1), if j * j ≤ n then oddPartLenGeCount j (n - j * j) else 0 := by
  unfold p_ou_ed
  have hmaps : ∀ p ∈ P_ou_ed .bw n, (partsOfParity .even p).card ∈ Finset.range (n + 1) := by
    intro p _
    have hcard_le : (partsOfParity .even p).card ≤ n := by
      have h1 : ∀ x ∈ partsOfParity .even p, 1 ≤ x :=
        fun x hx => p.parts_pos (mem_partsOfParity.mp hx).1
      have hle := Multiset.card_nsmul_le_sum (s := partsOfParity .even p) (a := 1) h1
      rw [smul_eq_mul, mul_one] at hle
      have hsum := partsOfParity_sum_add_flip .even p
      omega
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj2 : j * j ≤ n
  · rw [ite_eq_left hj2]
    unfold oddPartLenGeCount
    refine Finset.card_bij
      (fun p hp =>
        let U := partsOfParity .even p
        let L := partsOfParity .odd p
        have hUcard : U.card = j := (Finset.mem_filter.mp hp).2
        have hp_mem : p ∈ P_ou_ed .bw n := (Finset.mem_filter.mp hp).1
        have hUnodup : U.Nodup := by
          simp only [P_ou_ed, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            separatedPred, Parity.flip_odd, satisfiesMult_distinct] at hp_mem
          exact hp_mem.1
        let e := sortedListEquiv j ⟨U, hUcard⟩
        have he_pos : ∀ i : Fin j, 0 < e.1 i := fun i =>
          p.parts_pos (mem_partsOfParity.mp
            ((sortedListEquiv_mem j ⟨U, hUcard⟩ _).mpr ⟨i, rfl⟩)).1
        have he_even : ∀ i : Fin j, Even (e.1 i) := fun i =>
          (mem_partsOfParity.mp
            ((sortedListEquiv_mem j ⟨U, hUcard⟩ _).mpr ⟨i, rfl⟩)).2
        have he_strict : ∀ i : Fin j, (hi : i.1 + 1 < j) → e.1 ⟨i.1 + 1, hi⟩ < e.1 i :=
          (sortedListEquiv_nodup_iff j ⟨U, hUcard⟩).mp hUnodup
        have he_lb : ∀ i : Fin j, 2 * (j - 1 - i.1) + 2 ≤ e.1 i :=
          rev_even_le_of_strictAnti he_pos he_even he_strict
        let o : Fin j → ℕ := fun i => e.1 i - (2 * (j - 1 - i.1) + 1)
        { parts := (List.ofFn o : Multiset ℕ) + L
          parts_pos := by
            intro x hx
            rcases Multiset.mem_add.mp hx with hxo | hxL
            · rw [Multiset.mem_coe, List.mem_ofFn] at hxo
              rcases hxo with ⟨i, rfl⟩
              have := he_lb i
              dsimp only [o]
              omega
            · exact p.parts_pos (mem_partsOfParity.mp hxL).1
          parts_sum := by
            rw [Multiset.sum_add]
            have ho_sum : ((List.ofFn o : Multiset ℕ)).sum + j * j = U.sum := by
              rw [Multiset.sum_coe, List.sum_ofFn, ← sum_fin_rev_odd_eq_sq j,
                ← Finset.sum_add_distrib, ← sortedListEquiv_sum j ⟨U, hUcard⟩]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hlb := he_lb i
              dsimp only [o, e] at hlb ⊢
              omega
            have hUL := partsOfParity_sum_add_flip .even p
            dsimp only [U, L] at ho_sum ⊢
            rw [Parity.flip_even] at hUL
            omega })
      ?hi ?inj ?surj
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_mem, hUcard⟩
      let U := partsOfParity .even p
      let L := partsOfParity .odd p
      have hUnodup : U.Nodup := by
        simp only [P_ou_ed, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          separatedPred, Parity.flip_odd, satisfiesMult_distinct] at hp_mem
        exact hp_mem.1
      let e := sortedListEquiv j ⟨U, hUcard⟩
      have he_pos : ∀ i : Fin j, 0 < e.1 i := fun i =>
        p.parts_pos (mem_partsOfParity.mp
          ((sortedListEquiv_mem j ⟨U, hUcard⟩ _).mpr ⟨i, rfl⟩)).1
      have he_even : ∀ i : Fin j, Even (e.1 i) := fun i =>
        (mem_partsOfParity.mp
          ((sortedListEquiv_mem j ⟨U, hUcard⟩ _).mpr ⟨i, rfl⟩)).2
      have he_strict : ∀ i : Fin j, (hi : i.1 + 1 < j) → e.1 ⟨i.1 + 1, hi⟩ < e.1 i :=
        (sortedListEquiv_nodup_iff j ⟨U, hUcard⟩).mp hUnodup
      have he_lb : ∀ i : Fin j, 2 * (j - 1 - i.1) + 2 ≤ e.1 i :=
        rev_even_le_of_strictAnti he_pos he_even he_strict
      simp only [oddPartLenGe, Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨?_, by simp⟩
      intro x hx
      rcases Multiset.mem_add.mp hx with hxo | hxL
      · rw [Multiset.mem_coe, List.mem_ofFn] at hxo
        rcases hxo with ⟨i, rfl⟩
        rcases he_even i with ⟨r, hr⟩
        have hlb := he_lb i
        dsimp only [e, U] at hr hlb
        intro ⟨k, hk⟩
        omega
      · exact Nat.not_even_iff_odd.mpr (mem_partsOfParity.mp hxL).2
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hsort_of : ∀ (p : Nat.Partition n) (hp : p ∈ (P_ou_ed .bw n).filter fun p =>
          (partsOfParity .even p).card = j),
          let U := partsOfParity .even p
          let L := partsOfParity .odd p
          have hUcard : U.card = j := (Finset.mem_filter.mp hp).2
          let e := sortedListEquiv j ⟨U, hUcard⟩
          let o : Fin j → ℕ := fun i => e.1 i - (2 * (j - 1 - i.1) + 1)
          ((List.ofFn o : Multiset ℕ) + L).sort (· ≥ ·) = List.ofFn o ++ L.sort (· ≥ ·) := by
        intro p hp U L hUcard e o
        have hp_mem : p ∈ P_ou_ed .bw n := (Finset.mem_filter.mp hp).1
        simp only [P_ou_ed, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          separatedPred, Parity.flip_odd, satisfiesMult_distinct] at hp_mem
        rcases hp_mem with ⟨hUnodup, _, hsep, _, _⟩
        have he_pos : ∀ i : Fin j, 0 < e.1 i := fun i =>
          p.parts_pos (mem_partsOfParity.mp
            ((sortedListEquiv_mem j ⟨U, hUcard⟩ _).mpr ⟨i, rfl⟩)).1
        have he_even : ∀ i : Fin j, Even (e.1 i) := fun i =>
          (mem_partsOfParity.mp
            ((sortedListEquiv_mem j ⟨U, hUcard⟩ _).mpr ⟨i, rfl⟩)).2
        have he_strict : ∀ i : Fin j, (hi : i.1 + 1 < j) → e.1 ⟨i.1 + 1, hi⟩ < e.1 i :=
          (sortedListEquiv_nodup_iff j ⟨U, hUcard⟩).mp hUnodup
        have ho_dec : ∀ i : Fin j, (hi : i.1 + 1 < j) → o ⟨i.1 + 1, hi⟩ ≤ o i := by
          intro i hi
          have hst := he_strict i hi
          rcases he_even i with ⟨r1, hr1⟩
          rcases he_even ⟨i.1 + 1, hi⟩ with ⟨r2, hr2⟩
          dsimp only [o]
          omega
        have hpair_app : (List.ofFn o ++ L.sort (· ≥ ·)).Pairwise (· ≥ ·) := by
          refine List.pairwise_append.mpr ⟨pairwise_ofFn_ge ho_dec, Multiset.pairwise_sort L _, ?_⟩
          intro a ha b hb
          rw [List.mem_ofFn] at ha
          rcases ha with ⟨i, rfl⟩
          have hj_pos : 0 < j := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
          have hbL : b ∈ L := (Multiset.mem_sort (· ≥ ·)).mp hb
          have hlast_le : o ⟨j - 1, by omega⟩ ≤ o i := by
            have hanti := pairwise_ofFn_ge ho_dec
            by_cases hEq_i : i.1 = j - 1
            · have : (⟨j - 1, by omega⟩ : Fin j) = i := Fin.ext hEq_i.symm
              rw [this]
            · have hlt : i.1 < j - 1 := by omega
              have hget := List.pairwise_iff_getElem.mp hanti i.1 (j - 1)
                (by simp) (by simp; omega) hlt
              simpa using hget
          have he_last_mem : e.1 ⟨j - 1, by omega⟩ ∈ U :=
            (sortedListEquiv_mem j ⟨U, hUcard⟩ _).mpr ⟨⟨j - 1, by omega⟩, rfl⟩
          have hlt_b : b < e.1 ⟨j - 1, by omega⟩ := hsep _ he_last_mem b hbL
          have ho_last : o ⟨j - 1, by omega⟩ = e.1 ⟨j - 1, by omega⟩ - 1 := by
            dsimp only [o]
            have : j - 1 - (j - 1) = 0 := Nat.sub_self _
            rw [this]
            omega
          omega
        have hperm :
            (((List.ofFn o : Multiset ℕ) + L).sort (· ≥ ·)).Perm (List.ofFn o ++ L.sort (· ≥ ·)) := by
          rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.coe_add, Multiset.sort_eq]
        exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
          (Multiset.pairwise_sort _ _) hpair_app
      have hparts :
          ((List.ofFn (fun i : Fin j =>
              (sortedListEquiv j ⟨partsOfParity .even p₁, (Finset.mem_filter.mp hp₁).2⟩).1 i -
                (2 * (j - 1 - i.1) + 1)) : Multiset ℕ) + partsOfParity .odd p₁) =
          ((List.ofFn (fun i : Fin j =>
              (sortedListEquiv j ⟨partsOfParity .even p₂, (Finset.mem_filter.mp hp₂).2⟩).1 i -
                (2 * (j - 1 - i.1) + 1)) : Multiset ℕ) + partsOfParity .odd p₂) :=
        congrArg Nat.Partition.parts hEq
      have hsort_eq := congrArg (fun m : Multiset ℕ => m.sort (· ≥ ·)) hparts
      rw [hsort_of p₁ hp₁, hsort_of p₂ hp₂] at hsort_eq
      have htake := congrArg (List.take j) hsort_eq
      have hdrop := congrArg (List.drop j) hsort_eq
      rw [List.take_left' (List.length_ofFn), List.take_left' (List.length_ofFn)] at htake
      rw [List.drop_left' (List.length_ofFn), List.drop_left' (List.length_ofFn)] at hdrop
      have hL_eq : partsOfParity .odd p₁ = partsOfParity .odd p₂ := by
        have := congrArg (fun l : List ℕ => (l : Multiset ℕ)) hdrop
        simpa [Multiset.sort_eq] using this
      have hU_eq : partsOfParity .even p₁ = partsOfParity .even p₂ := by
        have he_lb_of : ∀ (p : Nat.Partition n)
            (hp : p ∈ (P_ou_ed .bw n).filter fun p => (partsOfParity .even p).card = j)
            (i : Fin j),
            2 * (j - 1 - i.1) + 2 ≤
              (sortedListEquiv j ⟨partsOfParity .even p, (Finset.mem_filter.mp hp).2⟩).1 i := by
          intro p hp i
          have hp_mem := (Finset.mem_filter.mp hp).1
          have hUc : (partsOfParity .even p).card = j := (Finset.mem_filter.mp hp).2
          simp only [P_ou_ed, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            separatedPred, Parity.flip_odd, satisfiesMult_distinct] at hp_mem
          exact rev_even_le_of_strictAnti
            (fun k => p.parts_pos (mem_partsOfParity.mp
              ((sortedListEquiv_mem j ⟨partsOfParity .even p, hUc⟩ _).mpr ⟨k, rfl⟩)).1)
            (fun k => (mem_partsOfParity.mp
              ((sortedListEquiv_mem j ⟨partsOfParity .even p, hUc⟩ _).mpr ⟨k, rfl⟩)).2)
            ((sortedListEquiv_nodup_iff j ⟨partsOfParity .even p, hUc⟩).mp hp_mem.1) i
        have he_eq :
            sortedListEquiv j ⟨partsOfParity .even p₁, (Finset.mem_filter.mp hp₁).2⟩ =
              sortedListEquiv j ⟨partsOfParity .even p₂, (Finset.mem_filter.mp hp₂).2⟩ := by
          apply Subtype.ext
          funext i
          have hi := congrArg (fun l : List ℕ => l[i.1]?) htake
          simp only [List.getElem?_ofFn, i.2, ↓reduceDIte, Option.some.injEq, Fin.eta] at hi
          have h1 := he_lb_of p₁ hp₁ i
          have h2 := he_lb_of p₂ hp₂ i
          omega
        exact congrArg Subtype.val ((sortedListEquiv j).injective he_eq)
      apply Nat.Partition.ext
      rw [← partsOfParity_add_flip .even p₁, ← partsOfParity_add_flip .even p₂,
        Parity.flip_even, hU_eq, hL_eq]
    · intro q hq
      simp only [oddPartLenGe, Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and] at hq
      rcases hq with ⟨hq_odd, hq_len⟩
      let s := q.parts.sort (· ≥ ·)
      have hs_len : s.length = q.parts.card := Multiset.length_sort _
      let top := s.take j
      let bot := s.drop j
      have htop_len : top.length = j := by
        simp [top, hs_len, Nat.min_eq_left hq_len]
      have hs_eq : top ++ bot = s := List.take_append_drop j s
      have hs_pair : (top ++ bot).Pairwise (· ≥ ·) := by
        rw [hs_eq]
        exact Multiset.pairwise_sort q.parts (· ≥ ·)
      rcases List.pairwise_append.mp hs_pair with ⟨htop_pair, _, hcross⟩
      let e : Fin j → ℕ := fun i => top[i.1]'(by omega) + (2 * (j - 1 - i.1) + 1)
      have he_strict : ∀ i : Fin j, (hi : i.1 + 1 < j) → e ⟨i.1 + 1, hi⟩ < e i := by
        intro i hi
        have hle := List.pairwise_iff_getElem.mp htop_pair i.1 (i.1 + 1)
          (by omega) (by omega) (Nat.lt_succ_self i.1)
        dsimp only [e]
        omega
      have he_even : ∀ i : Fin j, Even (e i) := by
        intro i
        have hmem_top : top[i.1]'(by omega) ∈ top := List.getElem_mem _
        have hmem_s : top[i.1]'(by omega) ∈ s := by
          rw [← hs_eq]
          exact List.mem_append_left bot hmem_top
        have hmem_q : top[i.1]'(by omega) ∈ q.parts := (Multiset.mem_sort (· ≥ ·)).mp hmem_s
        rcases Nat.not_even_iff_odd.mp (hq_odd _ hmem_q) with ⟨r, hr⟩
        refine ⟨r + (j - 1 - i.1) + 1, ?_⟩
        dsimp only [e]
        omega
      have hbot_odd : ∀ x ∈ bot, Odd x := by
        intro x hx
        have hmem_s : x ∈ s := by
          rw [← hs_eq]
          exact List.mem_append_right top hx
        exact Nat.not_even_iff_odd.mp (hq_odd x ((Multiset.mem_sort (· ≥ ·)).mp hmem_s))
      have hsum_top_bot : top.sum + bot.sum = n - j * j := by
        rw [← List.sum_append, hs_eq]
        have : (s : Multiset ℕ).sum = q.parts.sum := by
          rw [Multiset.sort_eq]
        simpa [q.parts_sum] using this
      let p : Nat.Partition n :=
        { parts := (List.ofFn e : Multiset ℕ) + (bot : Multiset ℕ)
          parts_pos := by
            intro x hx
            rcases Multiset.mem_add.mp hx with hxe | hxb
            · rw [Multiset.mem_coe, List.mem_ofFn] at hxe
              rcases hxe with ⟨i, rfl⟩
              dsimp only [e]
              omega
            · have hxb' : x ∈ bot := Multiset.mem_coe.mp hxb
              have hmem_s : x ∈ s := by
                rw [← hs_eq]
                exact List.mem_append_right top hxb'
              exact q.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hmem_s)
          parts_sum := by
            rw [Multiset.sum_add, Multiset.sum_coe, Multiset.sum_coe, List.sum_ofFn]
            have he_sum : (∑ i : Fin j, e i) = top.sum + j * j := by
              dsimp only [e]
              rw [Finset.sum_add_distrib, sum_fin_rev_odd_eq_sq]
              congr 1
              have htop_ofFn : List.ofFn (fun i : Fin j => top[i.1]'(by omega)) = top := by
                refine List.ext_getElem (by simp [htop_len]) fun k h1 h2 => ?_
                simp
              rw [← List.sum_ofFn, htop_ofFn]
            omega }
      have hp_even : partsOfParity .even p = (List.ofFn e : Multiset ℕ) := by
        unfold partsOfParity
        simp only [p, Multiset.filter_add, Parity.matches_even]
        have h1 : (List.ofFn e : Multiset ℕ).filter Even = (List.ofFn e : Multiset ℕ) :=
          Multiset.filter_eq_self.mpr fun x hx => by
            rw [Multiset.mem_coe, List.mem_ofFn] at hx
            rcases hx with ⟨i, rfl⟩
            exact he_even i
        have h2 : (bot : Multiset ℕ).filter Even = 0 :=
          Multiset.filter_eq_nil.mpr fun x hx =>
            Nat.not_even_iff_odd.mpr (hbot_odd x (Multiset.mem_coe.mp hx))
        rw [h1, h2, add_zero]
      have hp_odd : partsOfParity .odd p = (bot : Multiset ℕ) := by
        unfold partsOfParity
        simp only [p, Multiset.filter_add, Parity.matches_odd]
        have h1 : (List.ofFn e : Multiset ℕ).filter Odd = 0 :=
          Multiset.filter_eq_nil.mpr fun x hx => by
            rw [Multiset.mem_coe, List.mem_ofFn] at hx
            rcases hx with ⟨i, rfl⟩
            exact Nat.not_odd_iff_even.mpr (he_even i)
        have h2 : (bot : Multiset ℕ).filter Odd = (bot : Multiset ℕ) :=
          Multiset.filter_eq_self.mpr fun x hx => hbot_odd x (Multiset.mem_coe.mp hx)
        rw [h1, h2, zero_add]
      have hp_mem : p ∈ (P_ou_ed .bw n).filter fun p => (partsOfParity .even p).card = j := by
        rw [Finset.mem_filter]
        refine ⟨?_, by simp [hp_even]⟩
        simp only [P_ou_ed, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          separatedPred, Parity.flip_odd, satisfiesMult_distinct, satisfiesMult_unrestricted,
          Bool.false_eq_true, false_implies, reduceCtorEq, and_true, true_and, hp_even, hp_odd]
        refine ⟨Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr (strictAnti_of_step he_strict).injective),
          ?_⟩
        intro u hu l hl
        rw [Multiset.mem_coe, List.mem_ofFn] at hu
        rcases hu with ⟨i, rfl⟩
        have hl_bot : l ∈ bot := Multiset.mem_coe.mp hl
        have hge : top[i.1]'(by omega) ≥ l := hcross _ (List.getElem_mem _) l hl_bot
        dsimp only [e]
        omega
      refine ⟨p, hp_mem, ?_⟩
      apply Nat.Partition.ext
      dsimp only
      have hU_eq :
          (⟨partsOfParity .even p, (Finset.mem_filter.mp hp_mem).2⟩ :
            {t : Multiset ℕ // t.card = j}) =
          (sortedListEquiv j).symm ⟨e, fun i hi => le_of_lt (he_strict i hi)⟩ := by
        apply Subtype.ext
        exact hp_even
      rw [hU_eq, (sortedListEquiv j).apply_symm_apply, hp_odd]
      have htop_ofFn :
          List.ofFn (fun i : Fin j => e i - (2 * (j - 1 - i.1) + 1)) = top := by
        refine List.ext_getElem (by simp [htop_len]) fun k h1 h2 => ?_
        simp only [List.getElem_ofFn, e]
        exact Nat.add_sub_cancel _ _
      rw [htop_ofFn, Multiset.coe_add, hs_eq, Multiset.sort_eq]
  · rw [ite_eq_right hj2]
    suffices h : ((P_ou_ed .bw n).filter fun p => (partsOfParity .even p).card = j) = ∅ by
      rw [h, Finset.card_empty]
    ext p
    simp only [Finset.mem_filter, P_ou_ed, separatedFinset, Finset.mem_univ, true_and,
      separatedPred, Parity.flip_odd, satisfiesMult_distinct, Finset.notMem_empty, iff_false,
      not_and]
    rintro ⟨hUnodup, _, _, _, _⟩ hUcard
    let U := partsOfParity .even p
    let e := sortedListEquiv j ⟨U, hUcard⟩
    have he_pos : ∀ i : Fin j, 0 < e.1 i := fun i =>
      p.parts_pos (mem_partsOfParity.mp
        ((sortedListEquiv_mem j ⟨U, hUcard⟩ _).mpr ⟨i, rfl⟩)).1
    have he_even : ∀ i : Fin j, Even (e.1 i) := fun i =>
      (mem_partsOfParity.mp
        ((sortedListEquiv_mem j ⟨U, hUcard⟩ _).mpr ⟨i, rfl⟩)).2
    have he_strict : ∀ i : Fin j, (hi : i.1 + 1 < j) → e.1 ⟨i.1 + 1, hi⟩ < e.1 i :=
      (sortedListEquiv_nodup_iff j ⟨U, hUcard⟩).mp hUnodup
    have he_lb := rev_even_le_of_strictAnti he_pos he_even he_strict
    have hsum_ge : j * j ≤ U.sum := by
      rw [← sum_fin_rev_odd_eq_sq j, ← sortedListEquiv_sum j ⟨U, hUcard⟩]
      refine Finset.sum_le_sum fun i _ => ?_
      have hlb := he_lb i
      dsimp only [e] at hlb
      omega
    have hUL := partsOfParity_sum_add_flip .even p
    dsimp only [U] at hsum_ge
    omega

/-- Elementary polynomial upper bound on low-length odd partitions:
every odd-part partition of `n` of length `l < j` conjugates (via `gapEquiv`) into a
partition of `n` with all parts at most `l`. -/
theorem oddPartLenLtCount_le_sum_bounded (j n : ℕ) :
    oddPartLenLtCount j n ≤ ∑ l ∈ Finset.range j, boundedPartCount l n := by
  unfold oddPartLenLtCount
  have hmaps : ∀ p ∈ oddPartLenLt j n, p.parts.card ∈ Finset.range j := fun p hp =>
    Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_le_sum fun l _ => ?_
  unfold boundedPartCount partCountSet
  refine Finset.card_le_card_of_injOn
    (fun p =>
      if h : p.parts.card = l then
        let v := sortedListEquiv l ⟨p.parts, h⟩
        (gapEquiv l n ⟨v.1, ⟨v.2, (sortedListEquiv_sum l ⟨p.parts, h⟩).trans p.parts_sum⟩⟩).1
      else default)
    ?maps ?inj
  · intro p hp
    have hc : p.parts.card = l := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_coe, dite_eq_left hc, partsInFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_Icc]
    intro x hx
    let v := sortedListEquiv l ⟨p.parts, hc⟩
    let q := gapEquiv l n ⟨v.1, ⟨v.2, (sortedListEquiv_sum l ⟨p.parts, hc⟩).trans p.parts_sum⟩⟩
    exact ⟨q.1.parts_pos hx, q.2 x hx⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    have hc₁ : p₁.parts.card = l := (Finset.mem_filter.mp hp₁).2
    have hc₂ : p₂.parts.card = l := (Finset.mem_filter.mp hp₂).2
    dsimp only at hEq
    rw [dite_eq_left hc₁, dite_eq_left hc₂] at hEq
    have hsubEq :
        gapEquiv l n ⟨(sortedListEquiv l ⟨p₁.parts, hc₁⟩).1,
            ⟨(sortedListEquiv l ⟨p₁.parts, hc₁⟩).2,
              (sortedListEquiv_sum l ⟨p₁.parts, hc₁⟩).trans p₁.parts_sum⟩⟩ =
          gapEquiv l n ⟨(sortedListEquiv l ⟨p₂.parts, hc₂⟩).1,
            ⟨(sortedListEquiv l ⟨p₂.parts, hc₂⟩).2,
              (sortedListEquiv_sum l ⟨p₂.parts, hc₂⟩).trans p₂.parts_sum⟩⟩ :=
      Subtype.ext hEq
    have hvec := (gapEquiv l n).injective hsubEq
    have hval := congrArg Subtype.val hvec
    have hv_eq :
        sortedListEquiv l ⟨p₁.parts, hc₁⟩ = sortedListEquiv l ⟨p₂.parts, hc₂⟩ :=
      Subtype.ext hval
    have hs := (sortedListEquiv l).injective hv_eq
    exact Nat.Partition.ext (congrArg Subtype.val hs)

theorem oddPartLenLtCount_le_mul_bounded (j n : ℕ) :
    oddPartLenLtCount j n ≤ j * boundedPartCount (j - 1) n := by
  refine (oddPartLenLtCount_le_sum_bounded j n).trans ?_
  calc
    (∑ l ∈ Finset.range j, boundedPartCount l n)
        ≤ ∑ _l ∈ Finset.range j, boundedPartCount (j - 1) n := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hlt : l < j := Finset.mem_range.mp hl
          exact boundedPartCount_mono_K (by omega) n
    _ = j * boundedPartCount (j - 1) n := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem oddPartLenLtCount_le_pred_mul_bounded {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    oddPartLenLtCount j n ≤ (j - 1) * boundedPartCount (j - 1) n := by
  cases j with
  | zero =>
    have h0 : oddPartLenLtCount 0 n = 0 := by
      unfold oddPartLenLtCount oddPartLenLt
      simp
    simp [h0]
  | succ j' =>
    refine (oddPartLenLtCount_le_sum_bounded (j' + 1) n).trans ?_
    rw [Finset.sum_range_succ']
    have hb0 : boundedPartCount 0 n = 0 := by
      unfold boundedPartCount
      have hIcc : Finset.Icc 1 0 = ∅ := by simp
      rw [hIcc, partCountSet_empty, ite_eq_right (by omega)]
    rw [hb0, add_zero]
    calc
      (∑ l ∈ Finset.range j', boundedPartCount (l + 1) n)
          ≤ ∑ _l ∈ Finset.range j', boundedPartCount j' n := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hlt : l < j' := Finset.mem_range.mp hl
            exact boundedPartCount_mono_K (by omega) n
      _ = j' * boundedPartCount j' n := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ### Section 3: Shift Dominance `noOnePartCount m ≤ partCount (m - 12)` (`m ≥ 65`) -/

/-- Helper: tail comparison for `L ≥ 14`, mapping `L ↦ L + 2`. -/
private theorem noOne_tail_le_partCount_tail {m : ℕ} (hm : 65 ≤ m) :
    (∑ L ∈ Finset.Icc 14 m, if 2 * L ≤ m then boundedPartCount L (m - 2 * L) else 0) ≤
      ∑ M ∈ Finset.Icc 16 (m - 12), boundedPartCount M ((m - 12) - M) := by
  rw [← Finset.sum_filter]
  let S := (Finset.Icc 14 m).filter (fun L => 2 * L ≤ m)
  have hle :
      (∑ L ∈ S, boundedPartCount L (m - 2 * L)) ≤
        ∑ L ∈ S, boundedPartCount (L + 2) ((m - 12) - (L + 2)) := by
    refine Finset.sum_le_sum fun L hL => ?_
    rcases Finset.mem_filter.mp hL with ⟨hLIcc, h2L⟩
    rcases Finset.mem_Icc.mp hLIcc with ⟨h14, _⟩
    exact (boundedPartCount_mono_K (by omega : L ≤ L + 2) (m - 2 * L)).trans
      (boundedPartCount_mono_n (by omega : 1 ≤ L + 2) (by omega))
  refine hle.trans ?_
  have himg :
      (∑ L ∈ S, boundedPartCount (L + 2) ((m - 12) - (L + 2))) =
        ∑ M ∈ S.image (· + 2), boundedPartCount M ((m - 12) - M) := by
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
  rw [himg]
  refine Finset.sum_le_sum_of_subset ?_
  intro M hM
  rcases Finset.mem_image.mp hM with ⟨L, hL, rfl⟩
  rcases Finset.mem_filter.mp hL with ⟨hLIcc, h2L⟩
  rcases Finset.mem_Icc.mp hLIcc with ⟨h14, _⟩
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Helper: asymptotic head bound `∑_{L=1}^{13} boundedPartCount L (m - 2 * L) ≤ boundedPartCount 15 (m - 12)`
for all `m ≥ 600` via telescoping polynomial bounds. -/
private theorem noOne_head_le_bounded15_large {m : ℕ} (hm : 600 ≤ m) :
    (∑ L ∈ Finset.Icc 1 13, boundedPartCount L (m - 2 * L)) ≤
      boundedPartCount 15 (m - 12) := by
  have hsplit13 :
      (∑ L ∈ Finset.Icc 1 13, boundedPartCount L (m - 2 * L)) =
        (∑ L ∈ Finset.Icc 1 11, boundedPartCount L (m - 2 * L)) +
          boundedPartCount 12 (m - 24) + boundedPartCount 13 (m - 26) := by
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 13),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 12)]
  have h11 :
      (∑ L ∈ Finset.Icc 1 11, boundedPartCount L (m - 2 * L)) ≤
        11 * boundedPartCount 11 (m - 2) := by
    calc
      (∑ L ∈ Finset.Icc 1 11, boundedPartCount L (m - 2 * L))
          ≤ ∑ _L ∈ Finset.Icc 1 11, boundedPartCount 11 (m - 2) := by
            refine Finset.sum_le_sum fun L hL => ?_
            rcases Finset.mem_Icc.mp hL with ⟨h1, h11⟩
            exact (boundedPartCount_mono_K h11 (m - 2 * L)).trans
              (boundedPartCount_mono_n (by decide : 1 ≤ 11) (by omega))
      _ = 11 * boundedPartCount 11 (m - 2) := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  rw [hsplit13]
  set C15 := Nat.factorial 14 * Nat.factorial 15
  have hC15_pos : 0 < C15 := Nat.mul_pos (Nat.factorial_pos 14) (Nat.factorial_pos 15)
  refine Nat.le_of_mul_le_mul_left ?_ hC15_pos
  have hfac13 : C15 = 38220 * (Nat.factorial 12 * Nat.factorial 13) := by decide
  have hfac12 : C15 = 5962320 * (Nat.factorial 11 * Nat.factorial 12) := by decide
  have hfac11 : C15 = 787026240 * (Nat.factorial 10 * Nat.factorial 11) := by decide
  set t := m - 12
  have ht : 588 ≤ t := by omega
  have hub13 :
      C15 * boundedPartCount 13 (m - 26) ≤ 38220 * (t + 77) ^ 12 := by
    rw [hfac13, mul_assoc]
    have h := boundedPartCount_telescoping_ub (K := 13) (by decide) (m - 26)
    have harg : m - 26 + 13 * (13 + 1) / 2 = t + 77 := by omega
    rw [harg] at h
    exact Nat.mul_le_mul_left 38220 h
  have hub12 :
      C15 * boundedPartCount 12 (m - 24) ≤ 5962320 * (t + 77) ^ 11 := by
    rw [hfac12, mul_assoc]
    have h := boundedPartCount_telescoping_ub (K := 12) (by decide) (m - 24)
    have harg : m - 24 + 12 * (12 + 1) / 2 ≤ t + 77 := by omega
    exact Nat.mul_le_mul_left 5962320 (h.trans (Nat.pow_le_pow_left harg 11))
  have hub11 :
      C15 * (11 * boundedPartCount 11 (m - 2)) ≤ 8657288640 * (t + 77) ^ 10 := by
    have hEq : C15 * (11 * boundedPartCount 11 (m - 2)) =
        8657288640 * (Nat.factorial 10 * Nat.factorial 11 * boundedPartCount 11 (m - 2)) := by
      rw [hfac11]; ring
    rw [hEq]
    have h := boundedPartCount_telescoping_ub (K := 11) (by decide) (m - 2)
    have harg : m - 2 + 11 * (11 + 1) / 2 ≤ t + 77 := by omega
    exact Nat.mul_le_mul_left 8657288640 (h.trans (Nat.pow_le_pow_left harg 10))
  have hlb15 : t ^ 14 ≤ C15 * boundedPartCount 15 t :=
    boundedPartCount_telescoping_lb (K := 15) (by decide) t
  have hstep1 :
      C15 * ((∑ L ∈ Finset.Icc 1 11, boundedPartCount L (m - 2 * L)) +
          boundedPartCount 12 (m - 24) + boundedPartCount 13 (m - 26)) ≤
        8657288640 * (t + 77) ^ 10 + 5962320 * (t + 77) ^ 11 + 38220 * (t + 77) ^ 12 := by
    calc
      C15 * ((∑ L ∈ Finset.Icc 1 11, boundedPartCount L (m - 2 * L)) +
            boundedPartCount 12 (m - 24) + boundedPartCount 13 (m - 26))
          ≤ C15 * (11 * boundedPartCount 11 (m - 2) +
              boundedPartCount 12 (m - 24) + boundedPartCount 13 (m - 26)) :=
            Nat.mul_le_mul_left C15 (by omega)
      _ = C15 * (11 * boundedPartCount 11 (m - 2)) +
            C15 * boundedPartCount 12 (m - 24) + C15 * boundedPartCount 13 (m - 26) := by ring
      _ ≤ 8657288640 * (t + 77) ^ 10 + 5962320 * (t + 77) ^ 11 + 38220 * (t + 77) ^ 12 := by
            omega
  refine hstep1.trans (le_trans ?_ hlb15)
  have hlin : 50 * (t + 77) ≤ 57 * t := by omega
  have hp12 : 50 ^ 12 * (t + 77) ^ 12 ≤ 57 ^ 12 * t ^ 12 := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hlin 12
  have hp11 : 50 ^ 11 * (t + 77) ^ 11 ≤ 57 ^ 11 * t ^ 11 := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hlin 11
  have hp10 : 50 ^ 10 * (t + 77) ^ 10 ≤ 57 ^ 10 * t ^ 10 := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hlin 10
  have hscale_pos : 0 < 50 ^ 12 * 588 ^ 4 := by decide
  refine Nat.le_of_mul_le_mul_left ?_ hscale_pos
  have ht2 : 588 ^ 2 * t ^ 12 ≤ t ^ 14 := by
    have hpow : 588 ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left ht 2
    calc
      588 ^ 2 * t ^ 12 ≤ t ^ 2 * t ^ 12 := Nat.mul_le_mul_right _ hpow
      _ = t ^ 14 := by ring
  have ht3 : 588 ^ 3 * t ^ 11 ≤ t ^ 14 := by
    have hpow : 588 ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left ht 3
    calc
      588 ^ 3 * t ^ 11 ≤ t ^ 3 * t ^ 11 := Nat.mul_le_mul_right _ hpow
      _ = t ^ 14 := by ring
  have ht4 : 588 ^ 4 * t ^ 10 ≤ t ^ 14 := by
    have hpow : 588 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht 4
    calc
      588 ^ 4 * t ^ 10 ≤ t ^ 4 * t ^ 10 := Nat.mul_le_mul_right _ hpow
      _ = t ^ 14 := by ring
  have hterm12 :
      50 ^ 12 * 588 ^ 4 * (38220 * (t + 77) ^ 12) ≤
        (38220 * 57 ^ 12 * 588 ^ 2) * t ^ 14 := by
    calc
      50 ^ 12 * 588 ^ 4 * (38220 * (t + 77) ^ 12)
          = (38220 * 588 ^ 4) * (50 ^ 12 * (t + 77) ^ 12) := by ring
      _ ≤ (38220 * 588 ^ 4) * (57 ^ 12 * t ^ 12) := Nat.mul_le_mul_left _ hp12
      _ = (38220 * 57 ^ 12 * 588 ^ 2) * (588 ^ 2 * t ^ 12) := by ring
      _ ≤ (38220 * 57 ^ 12 * 588 ^ 2) * t ^ 14 := Nat.mul_le_mul_left _ ht2
  have hterm11 :
      50 ^ 12 * 588 ^ 4 * (5962320 * (t + 77) ^ 11) ≤
        (5962320 * 50 * 57 ^ 11 * 588) * t ^ 14 := by
    calc
      50 ^ 12 * 588 ^ 4 * (5962320 * (t + 77) ^ 11)
          = (5962320 * 50 * 588 ^ 4) * (50 ^ 11 * (t + 77) ^ 11) := by ring
      _ ≤ (5962320 * 50 * 588 ^ 4) * (57 ^ 11 * t ^ 11) := Nat.mul_le_mul_left _ hp11
      _ = (5962320 * 50 * 57 ^ 11 * 588) * (588 ^ 3 * t ^ 11) := by ring
      _ ≤ (5962320 * 50 * 57 ^ 11 * 588) * t ^ 14 := Nat.mul_le_mul_left _ ht3
  have hterm10 :
      50 ^ 12 * 588 ^ 4 * (8657288640 * (t + 77) ^ 10) ≤
        (8657288640 * 50 ^ 2 * 57 ^ 10) * t ^ 14 := by
    calc
      50 ^ 12 * 588 ^ 4 * (8657288640 * (t + 77) ^ 10)
          = (8657288640 * 50 ^ 2 * 588 ^ 4) * (50 ^ 10 * (t + 77) ^ 10) := by ring
      _ ≤ (8657288640 * 50 ^ 2 * 588 ^ 4) * (57 ^ 10 * t ^ 10) := Nat.mul_le_mul_left _ hp10
      _ = (8657288640 * 50 ^ 2 * 57 ^ 10) * (588 ^ 4 * t ^ 10) := by ring
      _ ≤ (8657288640 * 50 ^ 2 * 57 ^ 10) * t ^ 14 := Nat.mul_le_mul_left _ ht4
  have hnum :
      8657288640 * 50 ^ 2 * 57 ^ 10 + 5962320 * 50 * 57 ^ 11 * 588 +
        38220 * 57 ^ 12 * 588 ^ 2 ≤ 50 ^ 12 * 588 ^ 4 := by decide
  calc
    50 ^ 12 * 588 ^ 4 *
        (8657288640 * (t + 77) ^ 10 + 5962320 * (t + 77) ^ 11 + 38220 * (t + 77) ^ 12)
        = 50 ^ 12 * 588 ^ 4 * (8657288640 * (t + 77) ^ 10) +
          50 ^ 12 * 588 ^ 4 * (5962320 * (t + 77) ^ 11) +
          50 ^ 12 * 588 ^ 4 * (38220 * (t + 77) ^ 12) := by ring
    _ ≤ (8657288640 * 50 ^ 2 * 57 ^ 10) * t ^ 14 +
        (5962320 * 50 * 57 ^ 11 * 588) * t ^ 14 +
        (38220 * 57 ^ 12 * 588 ^ 2) * t ^ 14 := by omega
    _ = (8657288640 * 50 ^ 2 * 57 ^ 10 + 5962320 * 50 * 57 ^ 11 * 588 +
          38220 * 57 ^ 12 * 588 ^ 2) * t ^ 14 := by ring
    _ ≤ (50 ^ 12 * 588 ^ 4) * t ^ 14 := Nat.mul_le_mul_right _ hnum

/-! #### Fast Single-Pass Kernel-Verified DP for `65 ≤ m < 600` -/

/-- Elementwise sum of two lists truncated to the shorter length. -/
private def listZipAdd : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (x + y) :: listZipAdd xs ys
  | _, _ => []

/-- Pointwise `≤` check on two lists up to the shorter length. -/
private def listAllLe : List ℕ → List ℕ → Bool
  | x :: xs, y :: ys => decide (x ≤ y) && listAllLe xs ys
  | _, _ => true

private theorem listZipAdd_length (xs ys : List ℕ) (h : xs.length ≤ ys.length) :
    (listZipAdd xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [listZipAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [listZipAdd, List.length_cons] at h ⊢
      rw [ih ys (by omega)]

private theorem listZipAdd_getElem! (xs ys : List ℕ) (h : xs.length ≤ ys.length)
    (i : ℕ) (hi : i < xs.length) :
    (listZipAdd xs ys)[i]! = xs[i]! + ys[i]! := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      cases i with
      | zero => simp [listZipAdd]
      | succ i' =>
        simp only [List.length_cons] at h hi
        simp only [listZipAdd, List.getElem!_cons_succ]
        exact ih ys (by omega) i' (by omega)

private theorem listAllLe_spec (xs ys : List ℕ) (h : listAllLe xs ys = true)
    (i : ℕ) (hi1 : i < xs.length) (hi2 : i < ys.length) :
    xs[i]! ≤ ys[i]! := by
  induction xs generalizing ys i with
  | nil => simp at hi1
  | cons x xs ih =>
    cases ys with
    | nil => simp at hi2
    | cons y ys =>
      simp only [listAllLe, Bool.and_eq_true, decide_eq_true_eq] at h
      cases i with
      | zero => simpa using h.1
      | succ i' =>
        simp only [List.length_cons] at hi1 hi2
        simp only [List.getElem!_cons_succ]
        exact ih ys h.2 i' (by omega) (by omega)

private theorem range'_one_succ (K : ℕ) :
    List.range' 1 (K + 1) = List.range' 1 K ++ [K + 1] := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_range'] at h1
  by_cases hi : i < K
  · rw [List.getElem_append_left (by simp [hi])]
    simp
  · have hiK : i = K := by omega
    subst hiK
    rw [List.getElem_append_right (by simp)]
    simp [add_comm]

private theorem dpBoundedList_zero (N : ℕ) :
    dpBoundedList 0 N = dpInitList N := rfl

private theorem dpBoundedList_succ (K N : ℕ) :
    dpBoundedList (K + 1) N = dpAddPartList (K + 1) (dpBoundedList K N) := by
  unfold dpBoundedList dpPartsList
  rw [range'_one_succ K, List.foldl_append]
  rfl

private theorem dpBoundedList_length (K N : ℕ) :
    (dpBoundedList K N).length = N + 1 := by
  unfold dpBoundedList
  refine dpPartsList_length List.nodup_range' ?_ N
  intro a ha
  rw [List.mem_range'] at ha
  omega

/-- Single-pass DP accumulator computing `(dpBoundedList (L + rem - 1) N, acc)` where
`acc[i]` accumulates `∑ l ∈ [L, L + rem - 1], boundedPartCount l (base + i - 2 * l)`. -/
private def dpHeadStep (base : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, _, cur, acc => (cur, acc)
  | rem + 1, L, cur, acc =>
    let next := dpAddPartList L cur
    dpHeadStep base rem (L + 1) next (listZipAdd acc (next.drop (base - 2 * L)))

private theorem dpHeadStep_spec (base N len : ℕ) :
    ∀ (rem L : ℕ) (cur acc : List ℕ),
      1 ≤ L →
      cur = dpBoundedList (L - 1) N →
      acc.length = len →
      base + len ≤ N + 1 →
      2 * (L + rem - 1) ≤ base →
      (dpHeadStep base rem L cur acc).1 = dpBoundedList (L + rem - 1) N ∧
      (dpHeadStep base rem L cur acc).2.length = len ∧
      ∀ i < len,
        (dpHeadStep base rem L cur acc).2[i]! =
          acc[i]! + ∑ l ∈ Finset.Icc L (L + rem - 1), boundedPartCount l (base + i - 2 * l) := by
  intro rem
  induction rem with
  | zero =>
    intro L cur acc hL hcur hacc _ _
    have hIcc : Finset.Icc L (L - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    refine ⟨by simpa [dpHeadStep] using hcur, by simpa [dpHeadStep] using hacc, ?_⟩
    intro i _
    simp [dpHeadStep, hIcc]
  | succ rem ih =>
    intro L cur acc hL hcur hacc hbound h2L
    dsimp only [dpHeadStep]
    have hnext : dpAddPartList L cur = dpBoundedList L N := by
      rw [hcur]
      have hEq : L = (L - 1) + 1 := by omega
      conv_lhs => rw [hEq]
      conv_rhs => rw [hEq]
      exact (dpBoundedList_succ (L - 1) N).symm
    let next := dpAddPartList L cur
    let shifted := next.drop (base - 2 * L)
    have hnext_len : next.length = N + 1 := by
      dsimp only [next]
      rw [hnext, dpBoundedList_length]
    have hshifted_len : len ≤ shifted.length := by
      dsimp only [shifted]
      rw [List.length_drop, hnext_len]
      omega
    have hacc'_len : (listZipAdd acc shifted).length = len := by
      rw [listZipAdd_length acc shifted (by omega), hacc]
    have hih := ih (L + 1) next (listZipAdd acc shifted)
      (by omega) (by simpa [next] using hnext) hacc'_len hbound (by omega)
    have htopEq : L + 1 + rem - 1 = L + (rem + 1) - 1 := by omega
    rw [htopEq] at hih
    refine ⟨hih.1, hih.2.1, ?_⟩
    intro i hi
    rw [hih.2.2 i hi]
    rw [listZipAdd_getElem! acc shifted (by omega) i (by omega)]
    have hdrop_get : shifted[i]! = boundedPartCount L (base + i - 2 * L) := by
      dsimp only [shifted, next]
      rw [hnext]
      have hidx_lt : (base - 2 * L) + i < (dpBoundedList L N).length := by
        rw [dpBoundedList_length]
        omega
      have hdi_lt : i < ((dpBoundedList L N).drop (base - 2 * L)).length := by
        rw [List.length_drop, dpBoundedList_length]
        omega
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hdi_lt, Option.getD_some,
        List.getElem_drop]
      have hget! :
          (dpBoundedList L N)[base - 2 * L + i] = (dpBoundedList L N)[base - 2 * L + i]! := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      rw [hget!, dpBoundedList_getElem_eq_boundedPartCount L (by omega)]
      congr 1
      omega
    rw [hdrop_get, add_assoc]
    congr 1
    have hIcc_split :
        Finset.Icc L (L + (rem + 1) - 1) = insert L (Finset.Icc (L + 1) (L + (rem + 1) - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : L ∉ Finset.Icc (L + 1) (L + (rem + 1) - 1) := by
      simp
    rw [hIcc_split, Finset.sum_insert hnotmem]

/-- Single-pass kernel check verifying
`∑_{L=1}^{rem} boundedPartCount L (m - 2 * L) ≤ boundedPartCount (rem + 2) (m - 12)`
for all `m ∈ [base, base + len - 1]`. -/
private def dpHeadCheck (base N len rem : ℕ) : Bool :=
  let res := dpHeadStep base rem 1 (dpInitList N) (List.replicate len 0)
  let t1 := dpAddPartList (rem + 1) res.1
  let t2 := dpAddPartList (rem + 2) t1
  listAllLe res.2 (t2.drop (base - 12))

private theorem dpHeadCheck65To599_eq_true : dpHeadCheck 65 599 535 13 = true := by
  decide +kernel

/-- Generic soundness lemma for `dpHeadCheck`, kept fully symbolic in `base`, `N`, `len`, `rem`
so that `dpHeadStep` and `List.replicate` are never unfolded during elaboration. -/
private theorem noOne_head_le_bounded_of_check {base N len rem m : ℕ}
    (hcheck : dpHeadCheck base N len rem = true)
    (hbound : base + len ≤ N + 1) (h2rem : 2 * rem ≤ base) (h12 : 12 ≤ base)
    (hm1 : base ≤ m) (hm2 : m < base + len) :
    (∑ L ∈ Finset.Icc 1 rem, boundedPartCount L (m - 2 * L)) ≤
      boundedPartCount (rem + 2) (m - 12) := by
  unfold dpHeadCheck at hcheck
  dsimp only at hcheck
  have hspec := dpHeadStep_spec base N len rem 1 (dpInitList N) (List.replicate len 0)
    (by decide) rfl (List.length_replicate) hbound (by omega)
  rcases hspec with ⟨hcur, hacc_len, hacc_get⟩
  have hcur' : (dpHeadStep base rem 1 (dpInitList N) (List.replicate len 0)).1 =
      dpBoundedList rem N := by
    have hEq : 1 + rem - 1 = rem := by omega
    rwa [hEq] at hcur
  have ht2 :
      dpAddPartList (rem + 2) (dpAddPartList (rem + 1)
        (dpHeadStep base rem 1 (dpInitList N) (List.replicate len 0)).1) =
        dpBoundedList (rem + 2) N := by
    rw [hcur', ← dpBoundedList_succ rem N, ← dpBoundedList_succ (rem + 1) N]
  rw [ht2] at hcheck
  set i := m - base
  have hi : i < len := by omega
  have hdrop_len : i < ((dpBoundedList (rem + 2) N).drop (base - 12)).length := by
    rw [List.length_drop, dpBoundedList_length]
    omega
  have hle := listAllLe_spec _ _ hcheck i (by omega) hdrop_len
  rw [hacc_get i hi] at hle
  have hrep0 : (List.replicate len 0)[i]! = 0 := by
    have hlt : i < (List.replicate len 0).length := by rw [List.length_replicate]; exact hi
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some, List.getElem_replicate]
  rw [hrep0, zero_add] at hle
  have hrhs :
      ((dpBoundedList (rem + 2) N).drop (base - 12))[i]! = boundedPartCount (rem + 2) (m - 12) := by
    have hidx_lt : (base - 12) + i < (dpBoundedList (rem + 2) N).length := by
      rw [dpBoundedList_length]
      omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hdrop_len, Option.getD_some,
      List.getElem_drop]
    have hget! :
        (dpBoundedList (rem + 2) N)[(base - 12) + i] =
          (dpBoundedList (rem + 2) N)[(base - 12) + i]! := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
    rw [hget!, dpBoundedList_getElem_eq_boundedPartCount (rem + 2) (by omega)]
    congr 1
    omega
  rw [hrhs] at hle
  have htopEq : 1 + rem - 1 = rem := by omega
  rw [htopEq] at hle
  have hlhs :
      (∑ l ∈ Finset.Icc 1 rem, boundedPartCount l (base + i - 2 * l)) =
        ∑ L ∈ Finset.Icc 1 rem, boundedPartCount L (m - 2 * L) := by
    refine Finset.sum_congr rfl fun L _ => ?_
    congr 1
    omega
  rwa [hlhs] at hle

/-- Kernel-verified head bound for `65 ≤ m < 600`. -/
private theorem noOne_head_le_bounded15_small {m : ℕ} (hm1 : 65 ≤ m) (hm2 : m < 600) :
    (∑ L ∈ Finset.Icc 1 13, boundedPartCount L (m - 2 * L)) ≤
      boundedPartCount 15 (m - 12) :=
  noOne_head_le_bounded_of_check dpHeadCheck65To599_eq_true
    (by decide) (by decide) (by decide) hm1 (by omega)

/-- Shift dominance of `partCount` over `noOnePartCount`:
for all `m ≥ 65`, `noOnePartCount m ≤ partCount (m - 12)`. -/
theorem noOnePartCount_le_partCount_sub_12 {m : ℕ} (hm : 65 ≤ m) :
    noOnePartCount m ≤ partCount (m - 12) := by
  rw [noOnePartCount_eq_sum_bounded m (by omega), partCount_eq_bounded_add_tail 15 (m - 12)]
  have hunion : Finset.Icc 1 13 ∪ Finset.Icc 14 m = Finset.Icc 1 m := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 13) (Finset.Icc 14 m) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [← hunion, Finset.sum_union hdisj]
  have hhead_if :
      (∑ L ∈ Finset.Icc 1 13, if 2 * L ≤ m then boundedPartCount L (m - 2 * L) else 0) =
        ∑ L ∈ Finset.Icc 1 13, boundedPartCount L (m - 2 * L) := by
    refine Finset.sum_congr rfl fun L hL => ?_
    have hL13 : L ≤ 13 := (Finset.mem_Icc.mp hL).2
    rw [ite_eq_left (by omega)]
  rw [hhead_if]
  have hhead :
      (∑ L ∈ Finset.Icc 1 13, boundedPartCount L (m - 2 * L)) ≤ boundedPartCount 15 (m - 12) := by
    by_cases h600 : 600 ≤ m
    · exact noOne_head_le_bounded15_large h600
    · exact noOne_head_le_bounded15_small hm (by omega)
  have htail := noOne_tail_le_partCount_tail hm
  exact Nat.add_le_add hhead htail

end TruthMines.Results.ParitySeparatedPartitions
