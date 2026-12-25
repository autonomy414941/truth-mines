module

public import TruthMines.Results.IdentityFreeDimension.UpperBound
public import TruthMines.Results.IdentityFreeDimension.Unital
public import TruthMines.Results.IdentityFreeDimension.Expansion
public import TruthMines.Results.IdentityFreeDimension.Relabel
public import TruthMines.Results.IdentityFreeDimension.Orbit

@[expose] public section

/-!
# Arbitrary identities over infinite fields of characteristic different from two

`identity_of_W`: over an infinite field `K` in which `2 ≠ 0`, every polynomial identity of degree
`≤ k + 1` of the suffix-sum algebra `W k K` (multilinear or not, in any set of variables) is a
consequence of commutativity.

The proof evaluates at a generic point.  The coefficient of the monomial attached to the canonical
annotation of a tree `T` is the class sum of `T` times the number of labellings of `T` that are
equivalent to the canonical one, plus contributions of classes of larger potential
(`ann_unique`).  So the class sums vanish as soon as these multiplicities are non-zero in `K`
(`classSum_eq_zero_of_card_ne_zero`, valid in every characteristic).  In general the multiplicity
is a power of two (`exists_card_commRel_lab`), hence invertible when `2 ≠ 0`.
-/

namespace TruthMines.Results.IdentityFreeDimension

open Finset

variable {X : Type*} [DecidableEq X] {K : Type*} [Field K] {k : ℕ}

/-- Weak counts with labels in any `L ⊆ range k`, summed over the labellings with a prescribed
leaf multiset, are killed by an identity of `W k K`. -/
theorem sum_wc_lab_eq_zero [Infinite K] (hk : 0 < k) {f : FreeNonUnitalNonAssocAlgebra K X}
    (hW : ∀ x : X → W k K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0)
    {L : Finset ℕ} (hL : L ⊆ range k) (m : Multiset (X × ℕ)) :
    ∑ w ∈ f.coeff.support, f.coeff w *
      ∑ t ∈ lab (range k) w with leaves t = m, ((wc L (tmap Prod.snd t) 0 : ℤ) : K) = 0 := by
  have hleaf : ∀ (p : X × ℕ), leaves (FreeMagma.of p) = m → Multiset.card m = 1 := by
    intro p hp
    rw [← hp]; simp [leaves]
  have hnode : ∀ (u v : FreeMagma (X × ℕ)), leaves (FreeMagma.mul u v) = m →
      2 ≤ Multiset.card m := by
    intro u v huv
    rw [← huv, card_leaves]
    simp only [ni]
    omega
  rcases Nat.lt_or_ge (Multiset.card m) 2 with hcard | hcard
  · -- every labelled tree with leaf multiset `m` is a single leaf
    rw [← coeff_sum_eq_zero hk f hW m]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have hl : leaves t = m := (Finset.mem_filter.mp ht).2
    cases t with
    | of p => rfl
    | mul u v => have := hnode u v hl; omega
  · by_cases hmL : ∀ p ∈ m, p.2 ∈ L
    · obtain ⟨g, hg, hinj, hcomp⟩ := exists_compress L k hk hL
      rw [← coeff_sum_eq_zero hk f hW (m.map (Prod.map id g))]
      refine Finset.sum_congr rfl fun w _ => ?_
      congr 1
      rw [← sum_lab_relabel hL (fun a _ => Finset.mem_range.mpr (hg a)) hinj hmL
        (fun t => ((wc (range k) (tmap Prod.snd t) 0 : ℤ) : K)) w]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hl : leaves t = m := (Finset.mem_filter.mp ht).2
      cases t with
      | of p => have := hleaf p hl; omega
      | mul u v =>
        have e1 : tmap Prod.snd (tmap (Prod.map id g) (FreeMagma.mul u v))
            = tmap g (FreeMagma.mul (tmap Prod.snd u) (tmap Prod.snd v)) := by
          show _ = tmap g (tmap Prod.snd (FreeMagma.mul u v))
          rw [tmap_tmap, tmap_tmap]
          rfl
        have e2 := hcomp (tmap Prod.snd u) (tmap Prod.snd v) (by
          intro a ha
          have ha' : a ∈ leaves (tmap Prod.snd (FreeMagma.mul u v)) := ha
          rw [leaves_tmap, hl, Multiset.mem_map] at ha'
          obtain ⟨p, hp, rfl⟩ := ha'
          exact hmL p hp)
        rw [e1, ← e2]
        rfl
    · obtain ⟨p, hp⟩ := not_forall.mp hmL
      obtain ⟨hpm, hpL⟩ := Classical.not_imp.mp hp
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [Finset.sum_eq_zero, mul_zero]
      intro t ht
      have hl : leaves t = m := (Finset.mem_filter.mp ht).2
      cases t with
      | of q => have := hleaf q hl; omega
      | mul u v =>
        have hmem : p.2 ∈ leaves (FreeMagma.mul (tmap Prod.snd u) (tmap Prod.snd v)) := by
          have : p.2 ∈ leaves (tmap Prod.snd (FreeMagma.mul u v)) := by
            rw [leaves_tmap, hl]
            exact Multiset.mem_map_of_mem _ hpm
          exact this
        have hz := wc_eq_zero_of_letter_notMem L (tmap Prod.snd u) (tmap Prod.snd v) 0 p.2
          hmem hpL
        have hz' : wc L (tmap Prod.snd (FreeMagma.mul u v)) 0 = 0 := hz
        rw [hz', Int.cast_zero]

/-- Exact-image counts, summed over the labellings with a prescribed leaf multiset, are killed by
an identity of `W k K`. -/
theorem sum_sc_lab_eq_zero [Infinite K] (hk : 0 < k) {f : FreeNonUnitalNonAssocAlgebra K X}
    (hW : ∀ x : X → W k K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0)
    {Ks : Finset ℕ} (hKs : Ks ⊆ range k) (m : Multiset (X × ℕ)) :
    ∑ w ∈ f.coeff.support, f.coeff w *
      ∑ t ∈ lab (range k) w with leaves t = m, ((sc (tmap Prod.snd t) Ks 0 : ℤ) : K) = 0 := by
  have key : ∀ w : FreeMagma X,
      ∑ t ∈ lab (range k) w with leaves t = m, ((sc (tmap Prod.snd t) Ks 0 : ℤ) : K)
        = ∑ L ∈ Ks.powerset, (((-1 : ℤ) ^ (Ks.card - L.card) : ℤ) : K) *
            ∑ t ∈ lab (range k) w with leaves t = m, ((wc L (tmap Prod.snd t) 0 : ℤ) : K) := by
    intro w
    simp only [sc_eq_alternating_sum, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp only [key, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun L hL => ?_
  have h0 := sum_wc_lab_eq_zero hk hW ((Finset.mem_powerset.mp hL).trans hKs) m
  rw [← mul_zero (((-1 : ℤ) ^ (Ks.card - L.card) : ℤ) : K), ← h0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- For `k ≥ 1`, the canonical annotation of a tree with at most `k` internal nodes is a
labelling by `range k`. -/
theorem ann_mem_lab (hk : 0 < k) {T : FreeMagma X} (hT : ni T ≤ k) :
    ann T 0 0 ∈ lab (range k) T := by
  refine mem_lab.mpr ⟨tmap_fst_ann T 0 0, fun p hp => ?_⟩
  rw [Finset.mem_range]
  rcases ann_snd_mem T 0 0 p hp with h | h <;> omega

/-- Let `K` be an infinite field, `k ≥ 1`, and `f` an identity of `W k K` all of whose monomials
have at most `k` internal nodes.  If for every commutativity class met by `f` the number of
labellings equivalent to the canonical annotation is non-zero in `K`, then the coefficients of
`f` on every commutativity class of trees with at most `k` internal nodes sum to zero. -/
theorem classSum_eq_zero_of_card_ne_zero [Infinite K] [DecidableRel (CommRel (α := X))]
    [DecidableRel (CommRel (α := X × ℕ))]
    (hk : 0 < k) {f : FreeNonUnitalNonAssocAlgebra K X}
    (hdeg : ∀ w ∈ f.coeff.support, ni w ≤ k)
    (hW : ∀ x : X → W k K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0)
    (hcard : ∀ T : FreeMagma X, (∃ w ∈ f.coeff.support, CommRel w T) →
      ((((lab (range k) T).filter fun t => CommRel t (ann T 0 0)).card : ℕ) : K) ≠ 0) :
    ∀ T : FreeMagma X, ni T ≤ k →
      ∑ w ∈ f.coeff.support with CommRel w T, f.coeff w = 0 := by
  have hbound : ∀ T : FreeMagma X, ni T ≤ k → psi (k + 2) T ≤ (k + 2) * (k + 2) ^ (k + 2) := by
    intro T hT
    have h1 := psi_le (M := k + 2) (by omega) T
    exact h1.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
  intro T hT
  induction hd : (k + 2) * (k + 2) ^ (k + 2) - psi (k + 2) T using Nat.strong_induction_on
    generalizing T with
  | _ d ih =>
    set m := leaves (ann T 0 0) with hm
    set Ks := Ico 0 (0 + ni T) with hKs
    have hKk : Ks ⊆ range k := by
      intro r hr
      rw [hKs, Finset.mem_Ico] at hr
      rw [Finset.mem_range]; omega
    set N : FreeMagma X → K := fun w =>
      ∑ t ∈ lab (range k) w with leaves t = m, ((sc (tmap Prod.snd t) Ks 0 : ℤ) : K) with hN
    have hsum : ∑ w ∈ f.coeff.support, f.coeff w * N w = 0 := sum_sc_lab_eq_zero hk hW hKk m
    have hinv : ∀ w w' : FreeMagma X, CommRel w w' → N w = N w' := fun w w' h =>
      sum_lab_commRel (range k) m (fun t => ((sc (tmap Prod.snd t) Ks 0 : ℤ) : K))
        (fun t t' ht => by rw [sc_commRel (ht.tmap Prod.snd)]) h
    have hsum' := sum_by_class f.coeff.support (fun w => f.coeff w) N hinv
    simp only [smul_eq_mul] at hsum'
    rw [hsum] at hsum'
    have hsc1 : sc (tmap Prod.snd (ann T 0 0)) Ks 0 = 1 :=
      sc_ann T 0 0 0 (fun _ => rfl) (fun _ => le_rfl)
    -- the multiplicity of the class of `T` is the number of labellings in the class of `ann T`
    have hNT : (∃ w ∈ f.coeff.support, CommRel w T) → N T ≠ 0 := by
      intro hexT
      have h01 : ∀ t ∈ (lab (range k) T).filter (fun t => leaves t = m),
          ((sc (tmap Prod.snd t) Ks 0 : ℤ) : K)
            = if sc (tmap Prod.snd t) Ks 0 ≠ 0 then 1 else 0 := by
        intro t ht
        obtain ⟨htl, hl⟩ := Finset.mem_filter.mp ht
        have hfst : tmap Prod.fst t = T := (mem_lab.mp htl).1
        by_cases hs : sc (tmap Prod.snd t) Ks 0 = 0
        · simp [hs]
        · rcases ann_unique (k + 2) T 0 0 0 (by omega) t hl hs with h | h
          · rw [psi_ann, ← psi_tmap (k + 2) Prod.fst t, hfst] at h
            exact absurd h (lt_irrefl _)
          · rw [sc_commRel (h.tmap Prod.snd), hsc1]
            simp
      show ∑ t ∈ lab (range k) T with leaves t = m, ((sc (tmap Prod.snd t) Ks 0 : ℤ) : K) ≠ 0
      rw [Finset.sum_congr rfl h01, Finset.sum_boole]
      have hfilt : ((lab (range k) T).filter (fun t => leaves t = m)).filter
          (fun t => sc (tmap Prod.snd t) Ks 0 ≠ 0)
            = (lab (range k) T).filter (fun t => CommRel t (ann T 0 0)) := by
        ext t
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨htl, hl⟩, hs⟩
          have hfst : tmap Prod.fst t = T := (mem_lab.mp htl).1
          rcases ann_unique (k + 2) T 0 0 0 (by omega) t hl hs with h | h
          · rw [psi_ann, ← psi_tmap (k + 2) Prod.fst t, hfst] at h
            exact absurd h (lt_irrefl _)
          · exact ⟨htl, h⟩
        · rintro ⟨htl, h⟩
          exact ⟨⟨htl, h.leaves_eq⟩, by rw [sc_commRel (h.tmap Prod.snd), hsc1]; exact one_ne_zero⟩
      rw [hfilt]
      exact hcard T hexT
    -- classes other than the class of `T` do not contribute
    have hzero : ∀ r ∈ f.coeff.support.image rep, ¬ CommRel r T →
        (∑ w ∈ f.coeff.support with CommRel w r, f.coeff w) * N r = 0 := by
      intro r hr hrT
      obtain ⟨w0, hw0, rfl⟩ := Finset.mem_image.mp hr
      have hni : ni (rep w0) ≤ k := by
        rw [(rep_rel w0).ni_eq]; exact hdeg w0 hw0
      by_cases hz : N (rep w0) = 0
      · rw [hz, mul_zero]
      · obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
        obtain ⟨htl, hl⟩ := Finset.mem_filter.mp ht
        have hfst : tmap Prod.fst t = rep w0 := (mem_lab.mp htl).1
        have hs : sc (tmap Prod.snd t) Ks 0 ≠ 0 := fun h => hne (by rw [h, Int.cast_zero])
        rcases ann_unique (k + 2) T 0 0 0 (by omega) t hl hs with h | h
        · rw [psi_ann, ← psi_tmap (k + 2) Prod.fst t, hfst] at h
          have hb := hbound (rep w0) hni
          rw [ih ((k + 2) * (k + 2) ^ (k + 2) - psi (k + 2) (rep w0)) (by omega) (rep w0) hni rfl,
            zero_mul]
        · exfalso
          apply hrT
          have h' := h.tmap Prod.fst
          rwa [hfst, tmap_fst_ann] at h'
    by_cases hex : ∃ r ∈ f.coeff.support.image rep, CommRel r T
    · obtain ⟨r0, hr0, hr0T⟩ := hex
      have hexT : ∃ w ∈ f.coeff.support, CommRel w T := by
        obtain ⟨w2, hw2, rfl⟩ := Finset.mem_image.mp hr0
        exact ⟨w2, hw2, (rep_rel w2).symm.trans hr0T⟩
      have hz' : ∀ r ∈ f.coeff.support.image rep, r ≠ r0 →
          (∑ w ∈ f.coeff.support with CommRel w r, f.coeff w) * N r = 0 := by
        intro r hr hne
        apply hzero r hr
        intro hrT
        apply hne
        obtain ⟨w1, _, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨w2, _, rfl⟩ := Finset.mem_image.mp hr0
        rw [← rep_rep w1, ← rep_rep w2]
        exact rep_eq (hrT.trans hr0T.symm)
      have hs1 := Finset.sum_eq_single_of_mem r0 hr0 hz'
      rw [hs1, hinv r0 T hr0T] at hsum'
      have hfil : (f.coeff.support.filter fun w => CommRel w T)
          = f.coeff.support.filter fun w => CommRel w r0 := by
        ext w
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨a, b⟩ => ⟨a, b.trans hr0T.symm⟩, fun ⟨a, b⟩ => ⟨a, b.trans hr0T⟩⟩
      rw [hfil]
      rcases mul_eq_zero.mp hsum'.symm with h | h
      · exact h
      · exact absurd h (hNT hexT)
    · refine Finset.sum_eq_zero fun w hw => ?_
      rw [Finset.mem_filter] at hw
      exact absurd ⟨rep w, Finset.mem_image_of_mem _ hw.1, (rep_rel w).trans hw.2⟩ hex

/-- Under the same hypotheses on `K`, `k` and `f`, and if `2 ≠ 0` in `K`, the coefficients of
`f` on every commutativity class of trees with at most `k` internal nodes sum to zero: the
multiplicity is a power of two (`exists_card_commRel_lab`), hence invertible. -/
theorem classSum_eq_zero_of_identity [Infinite K] [DecidableRel (CommRel (α := X))]
    [DecidableRel (CommRel (α := X × ℕ))] (h2 : (2 : K) ≠ 0)
    (hk : 0 < k) {f : FreeNonUnitalNonAssocAlgebra K X}
    (hdeg : ∀ w ∈ f.coeff.support, ni w ≤ k)
    (hW : ∀ x : X → W k K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) :
    ∀ T : FreeMagma X, ni T ≤ k →
      ∑ w ∈ f.coeff.support with CommRel w T, f.coeff w = 0 := by
  refine classSum_eq_zero_of_card_ne_zero hk hdeg hW fun T hexT => ?_
  obtain ⟨w, hw, hwT⟩ := hexT
  have hT : ni T ≤ k := by rw [← hwT.ni_eq]; exact hdeg w hw
  have hmem : ann T 0 0 ∈ (lab (range k) T).filter (fun t => CommRel t (ann T 0 0)) :=
    Finset.mem_filter.mpr ⟨ann_mem_lab hk hT, CommRel.refl _⟩
  obtain ⟨e, he⟩ := exists_card_commRel_lab (range k) (ann T 0 0)
  rcases he T with h0 | hpow
  · exact absurd h0 (Finset.card_ne_zero.mpr ⟨_, hmem⟩)
  · rw [hpow, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero e h2

omit [DecidableEq X] in
/-- **Arbitrary identities.**  Let `K` be an infinite field of characteristic different from two
and `k ≥ 1`.  A non-associative polynomial (in any set of variables, not necessarily multilinear)
all of whose monomials have degree at most `k + 1` and which vanishes identically on the
suffix-sum algebra `W k K` of dimension `k` vanishes identically on every commutative
non-associative `K`-algebra. -/
theorem identity_of_W [Infinite K] (h2 : (2 : K) ≠ 0) (hk : 0 < k)
    {f : FreeNonUnitalNonAssocAlgebra K X}
    (hdeg : ∀ w ∈ f.coeff.support, Multiset.card (leaves w) ≤ k + 1)
    (hW : ∀ x : X → W k K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0)
    {A : Type*} [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
    [SMulCommClass K A A] (x : X → A) :
    FreeNonUnitalNonAssocAlgebra.lift K x f = 0 := by
  classical
  have hdeg' : ∀ w ∈ f.coeff.support, ni w ≤ k := fun w hw => by
    have h := hdeg w hw
    rw [card_leaves] at h
    omega
  rw [lift_eq_sum, sum_by_class f.coeff.support (fun w => f.coeff w)
    (fun w => FreeMagma.lift x w) (fun w w' h => h.lift_eq x)]
  refine Finset.sum_eq_zero fun r hr => ?_
  obtain ⟨w0, hw0, rfl⟩ := Finset.mem_image.mp hr
  rw [classSum_eq_zero_of_identity h2 hk hdeg' hW (rep w0)
    (by rw [(rep_rel w0).ni_eq]; exact hdeg' w0 hw0), zero_smul]

omit [DecidableEq X] in
/-- The same statement for the unital hull `Unitization K (W k K)`, of dimension `k + 1`. -/
theorem identity_of_unitization [Infinite K] (h2 : (2 : K) ≠ 0) (hk : 0 < k)
    {f : FreeNonUnitalNonAssocAlgebra K X}
    (hdeg : ∀ w ∈ f.coeff.support, Multiset.card (leaves w) ≤ k + 1)
    (hU : ∀ x : X → Unitization K (W k K), FreeNonUnitalNonAssocAlgebra.lift K x f = 0)
    {A : Type*} [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
    [SMulCommClass K A A] (x : X → A) :
    FreeNonUnitalNonAssocAlgebra.lift K x f = 0 :=
  identity_of_W h2 hk hdeg (lift_eq_zero_of_unitization hU) x

end TruthMines.Results.IdentityFreeDimension
