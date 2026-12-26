module

public import TruthMines.Results.AbcDensity.Configurations

/-!
# Multiplying the three gains

For each coordinate, recover the selection from the output and sum
the disjoint contributions. After that coordinate is selected, erase
its support from the pool available to the next coordinate.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {P Q : Finset ℕ} {a b c X W Z C ε H A B D Y : ℝ} {n i j k : ℕ}

def Many (G : Signed → Prop) (B D : ℝ) :=
  ∃ t : Finset Signed, B ≤ D * #t ∧ ∀ s ∈ t, G s

theorem collect (s : Finset ℕ) {G : Signed → Prop} (f : Signed → ℕ)
    (h : ∀ w ∈ s, Many (fun u => G u ∧ Decodes P w (f u)) B (D * ABC.radical w)) :
    Many G (B * weight s) D := by
  classical
  unfold Many at h
  choose! t ht hu using h
  have hd : (s : Set ℕ).PairwiseDisjoint t := by
    intro w hw v hv hne
    exact disjoint_left.mpr fun {u} hi hj =>
      hne ((hu w hw u hi).2.unique (hu v hv u hj).2)
  refine ⟨s.biUnion t,?_,?_⟩
  · rw [card_biUnion hd,Nat.cast_sum,weight,mul_sum,mul_sum]
    apply sum_le_sum
    intro w hw
    have hr : (0:ℝ) < ABC.radical w := Nat.cast_pos.mpr (rad_pos w)
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hr]
    exact (ht w hw).trans_eq (by ring)
  · intro u hm
    obtain ⟨w,hw,hi⟩ := mem_biUnion.mp hm
    exact (hu w hw u hi).1

structure Plan (a X W H A : ℝ) (n : ℕ) (Y : ℝ) : Prop extends Width a X W H n Y where
  nonneg : 0 ≤ Y
  count : (n:ℝ)^2 ≤ A*Y

theorem Plan.collect (h : Plan a X W H A n Y) (hp : ∀ p ∈ P, p.Prime ∧ log p ≤ H)
    (hq : Q ⊆ P) (hr : Reserve Q n A) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {G : Signed → Prop} (f : Signed → ℕ)
    (ht : ∀ w ∈ block Q n (n*H+Y),
      Many (fun u => G u ∧ Decodes P w (f u)) B (D * ABC.radical w)) :
    Many G (B * bonus n) D := by
  have hl := block_bonus ha hr (fun p hh => hp p (hq hh)) h.nonneg h.count
  obtain ⟨t,ht',hs⟩ := AbcDensity.collect _ f ht
  exact ⟨t,(mul_le_mul_of_nonneg_left hl hb).trans ht',hs⟩

theorem assemble {Y₁ Y₂ Y₃ : ℝ} (h : Capacity a b c X W Z ε C)
    (hp : Pool P (i+j+k) H A Z) (hA : 0 ≤ A) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (h₁ : Plan a X W H A i Y₁) (h₂ : Plan b X W H A j Y₂) (h₃ : Plan c X W H A k Y₃) :
    ∃ t : Finset Signed, mainTerm a b c X * bonus k * bonus j * bonus i ≤ #t ∧
      ∀ s ∈ t, Eligible a b c X s := by
  have hx := zero_lt_one.trans_le h.x
  have hB := mainTerm_pos a b c hx
  have hK := bonus_pos k
  have hJ := bonus_pos j
  have hH := fun p hh => (hp.primes p hh).2
  suffices Many (Eligible a b c X) (mainTerm a b c X * bonus k * bonus j * bonus i) 1 by
    simpa only [Many,one_mul] using this
  refine h₁.collect hp.primes (Subset.refl _) (hp.reserve.weaken (by omega)) hA
    (by positivity) (fun u => u.1.natAbs) ?_
  intro w hw
  obtain ⟨_,hi,_⟩ := mem_block.mp hw
  have hw' := h₁.selection hx hH (Subset.refl _) hw
  have hr : Reserve (P \ w.primeFactors) (j+k) A := hp.reserve.delete (by omega)
  refine h₂.collect hp.primes sdiff_subset (hr.weaken (by omega)) hA
    (by positivity) (fun u => u.2.1.natAbs) ?_
  intro v hv
  obtain ⟨hv₀,hj,_⟩ := mem_block.mp hv
  have hv' := h₂.selection hx hH sdiff_subset hv
  have hr' : Reserve ((P \ w.primeFactors) \ v.primeFactors) k A := hr.delete (by omega)
  have he := (sdiff_subset (s := P \ w.primeFactors) (t := v.primeFactors)).trans sdiff_subset
  refine h₃.collect hp.primes he hr' hA hB.le (fun u => u.2.2.natAbs) ?_
  intro u hu
  obtain ⟨hu₀,hk,_⟩ := mem_block.mp hu
  have hu' := h₃.selection hx hH he hu
  have hd : Disjoint w.primeFactors v.primeFactors :=
    disjoint_left.mpr (fun _ hw hv => (Finset.mem_sdiff.mp (hv₀.2 hv)).2 hw)
  have hd' : Disjoint v.primeFactors u.primeFactors :=
    disjoint_left.mpr (fun _ hv hu => (Finset.mem_sdiff.mp (hu₀.2 hu)).2 hv)
  have hd'' : Disjoint u.primeFactors w.primeFactors :=
    disjoint_left.mpr (fun _ hu hw => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hu₀.2 hu)).1).2 hw)
  rw [one_mul]
  exact configuration h hp ha hb hc hw' hv' hu' hd hd' hd'' (by omega)

end TruthMines.Results.AbcDensity
