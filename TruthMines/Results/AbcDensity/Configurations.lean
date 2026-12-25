module

public import TruthMines.Results.AbcDensity.Capacity

/-!
# Counting one prescription on each coordinate

The three supports must be disjoint. The same pool is used to
decode every coordinate, including primes selected for other entries.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {P : Finset ℕ} {a b c X W Z C ε H A : ℝ} {w v u n : ℕ}

structure Pool (P : Finset ℕ) (n : ℕ) (H A Z : ℝ) : Prop where
  primes : ∀ p ∈ P, p.Prime ∧ log p ≤ H
  large : ∀ p ∈ P, 107 < p
  reserve : Reserve P n A
  cost : ∀ S ⊆ P, #S ≤ n → price (tests P S) Z ≤ 1/20

lemma Pool.fresh (h : Pool P n H A Z) {p : ℕ} (hp : p ≤ 107) : p ∉ P :=
  fun hi => (h.large p hi).not_ge hp

lemma Prepared.cover {M : Level} (h : Prepared M P a b c X w v u) :
    M.Covers (tests P (w.primeFactors ∪ v.primeFactors ∪ u.primeFactors)) := by
  apply covers_of_support
  rw [Level.index,Nat.primeFactors_mul (Nat.mul_pos M.ha M.hb).ne' M.hc.ne',
    Nat.primeFactors_mul M.ha.ne' M.hb.ne',h.left.factors,h.middle.factors,h.right.factors]
  intro p hp
  simp only [anchors,mem_insert,mem_singleton,mem_union] at *
  tauto

lemma Prepared.output {M : Level} {s : Signed} {S : Finset ℕ}
    (h : Prepared M P a b c X w v u) (hp : ∀ p ∈ P, p.Prime)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hw : w.primeFactors ⊆ S) (hv : v.primeFactors ⊆ S) (hu : u.primeFactors ⊆ S)
    (hs : M.Good (tests P S) s) (hs' : (peak s:ℝ) ≤ X) :
    ((Eligible a b c X s ∧ Decodes P w s.1.natAbs) ∧ Decodes P v s.2.1.natAbs) ∧
      Decodes P u s.2.2.natAbs := by
  obtain ⟨hs,hi,hj,hk⟩ := hs
  obtain ⟨_,hx,hy,hz⟩ := hs.1
  obtain ⟨ha',hb',hc'⟩ := peak_le.mp hs'
  exact ⟨⟨⟨⟨hs,hs',h.left.strong ha hx ha' hi,h.middle.strong hb hy hb' hj,
    h.right.strong hc hz hc' hk⟩,
    h.left.decode hp (fun _ hh => mem_selected (hw hh)) (fun _ hh => mem_pool hh)
      (Int.natAbs_pos.mpr hx) hi⟩,
    h.middle.decode hp (fun _ hh => mem_selected (hv hh)) (fun _ hh => mem_pool hh)
      (Int.natAbs_pos.mpr hy) hj⟩,
    h.right.decode hp (fun _ hh => mem_selected (hu hh)) (fun _ hh => mem_pool hh)
      (Int.natAbs_pos.mpr hz) hk⟩

theorem configuration (h : Capacity a b c X W Z ε C) (hp : Pool P n H A Z)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hw : supported P w ∧ (w:ℝ) ≤ X^(1-a) ∧ (ABC.radical w:ℝ) ≤ W)
    (hv : supported P v ∧ (v:ℝ) ≤ X^(1-b) ∧ (ABC.radical v:ℝ) ≤ W)
    (hu : supported P u ∧ (u:ℝ) ≤ X^(1-c) ∧ (ABC.radical u:ℝ) ≤ W)
    (hd : Disjoint w.primeFactors v.primeFactors)
    (he : Disjoint v.primeFactors u.primeFactors)
    (hf : Disjoint u.primeFactors w.primeFactors)
    (hn : #w.primeFactors + #v.primeFactors + #u.primeFactors ≤ n) :
    ∃ t : Finset Signed, mainTerm a b c X ≤
      (ABC.radical w:ℝ)*ABC.radical v*ABC.radical u * #t ∧
      ∀ s ∈ t, ((Eligible a b c X s ∧ Decodes P w s.1.natAbs) ∧
        Decodes P v s.2.1.natAbs) ∧ Decodes P u s.2.2.natAbs := by
  obtain ⟨d,h₁⟩ := prescribe (by decide : Nat.Prime 101) (hp.fresh (by decide)) hw.1 hw.2.1
  obtain ⟨e,h₂⟩ := prescribe (by decide : Nat.Prime 103) (hp.fresh (by decide)) hv.1 hv.2.1
  obtain ⟨f,h₃⟩ := prescribe (by decide : Nat.Prime 107) (hp.fresh le_rfl) hu.1 hu.2.1
  let M : Level := ⟨d,e,f,h₁.pos,h₂.pos,h₃.pos,h₁.coprime h₂ (by decide) hd,
    h₂.coprime h₃ (by decide) he,h₃.coprime h₁ (by decide) hf⟩
  have hm : Prepared M P a b c X w v u := ⟨h₁,h₂,h₃⟩
  let S := w.primeFactors ∪ v.primeFactors ∪ u.primeFactors
  have hs : S ⊆ P := union_subset (union_subset hw.1.2 hv.1.2) hu.1.2
  have hn' : #S ≤ n := (card_union_le ..).trans
    ((Nat.add_le_add_right (card_union_le ..) _).trans hn)
  have hq : ∀ p ∈ P, p.Prime := fun p hh => (hp.primes p hh).1
  obtain ⟨t,ht,ht'⟩ := Level.density h.x h.z h.pos h.lower (hm.room h hw.2.2 hv.2.2 hu.2.2)
    hm.cover (tests_prime hq hs) (hp.cost S hs hn')
  exact ⟨t,hm.main (zero_lt_one.trans_le h.x) ht,fun s hs' =>
    hm.output hq ha hb hc ((subset_union_left ..).trans (subset_union_left ..))
      ((subset_union_right ..).trans (subset_union_left ..)) (subset_union_right ..)
      (ht' s hs').1 (ht' s hs').2⟩

end TruthMines.Results.AbcDensity
