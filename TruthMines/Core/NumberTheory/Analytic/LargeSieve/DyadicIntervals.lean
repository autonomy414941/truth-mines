module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Complex.Basic

/-!
# Dyadic interval decompositions for maximal sieve estimates

Maximal contained dyadic blocks partition an interval. The bound on the number at each
level gives a uniform square-function bound for families of disjoint row intervals.
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.LargeSieve

open Finset

/-- A block of length `2^r`, indexed from one in the ambient grid. -/
def dyadicBlock (p : ℕ × ℕ) : Finset ℕ :=
  Ioc (p.2 * 2^p.1) ((p.2+1) * 2^p.1)

/-- All complete dyadic blocks in the grid `(0,2^D]`. -/
def dyadicIndices (D : ℕ) : Finset (ℕ × ℕ) :=
  ((range (D+1)) ×ˢ (range (2^D))).filter (fun p => p.2 < 2^(D-p.1))

/-- The unique aligned parent, irrespective of whether it is in the ambient grid. -/
def dyadicParent (p : ℕ × ℕ) : ℕ × ℕ := (p.1+1,p.2/2)

/-- The maximal aligned blocks contained in a subset of the grid. -/
def maximalDyadic (D : ℕ) (J : Finset ℕ) : Finset (ℕ × ℕ) :=
  (dyadicIndices D).filter (fun p => dyadicBlock p ⊆ J ∧
    (p.1 = D ∨ ¬ dyadicBlock (dyadicParent p) ⊆ J))

/-- Finite order convexity, including the empty interval. -/
def intervalConvex (J : Finset ℕ) : Prop :=
  ∀ ⦃a b x : ℕ⦄, a ∈ J → b ∈ J → a ≤ x → x ≤ b → x ∈ J

private theorem pow_mul_split {s r : ℕ} (h : r ≤ s) :
    (2:ℕ)^r * 2^(s-r) = 2^s := by rw [← pow_add,Nat.add_sub_of_le h]

theorem mem_dyadicIndices {D : ℕ} {p : ℕ × ℕ} :
    p ∈ dyadicIndices D ↔ p.1 ≤ D ∧ p.2 < 2^(D-p.1) := by
  simp only [dyadicIndices,mem_filter,mem_product,mem_range]
  constructor
  · rintro ⟨⟨h,_⟩,hi⟩
    exact ⟨by omega,hi⟩
  · rintro ⟨hr,hi⟩
    exact ⟨⟨by omega,hi.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩,hi⟩

theorem mem_maximalDyadic {D : ℕ} {J : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ maximalDyadic D J ↔ p ∈ dyadicIndices D ∧ dyadicBlock p ⊆ J ∧
      (p.1 = D ∨ ¬ dyadicBlock (dyadicParent p) ⊆ J) := by
  simp [maximalDyadic]

theorem dyadicBlock_nonempty (p : ℕ × ℕ) : (dyadicBlock p).Nonempty := by
  refine ⟨(p.2+1)*2^p.1,mem_Ioc.mpr ⟨?_,le_rfl⟩⟩
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

theorem dyadicBlock_subset_grid {D : ℕ} {p : ℕ × ℕ} (hp : p ∈ dyadicIndices D) :
    dyadicBlock p ⊆ Ioc 0 (2^D) := by
  obtain ⟨hr,hi⟩ := mem_dyadicIndices.mp hp
  intro x hx
  rw [dyadicBlock,mem_Ioc] at hx
  refine mem_Ioc.mpr ⟨by omega,hx.2.trans ?_⟩
  calc (p.2+1)*2^p.1 ≤ 2^(D-p.1)*2^p.1 := Nat.mul_le_mul_right _ (by omega)
    _ = 2^D := by rw [mul_comm,pow_mul_split hr]

private theorem mem_block_iff {p : ℕ × ℕ} {x : ℕ} :
    x ∈ dyadicBlock p ↔ 0 < x ∧ (x-1)/2^p.1 = p.2 := by
  have hp : 0 < (2:ℕ)^p.1 := by positivity
  rw [dyadicBlock,mem_Ioc]
  constructor
  · rintro ⟨hlo,hhi⟩
    have hl : p.2 ≤ (x-1)/2^p.1 := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have hu : (x-1)/2^p.1 < p.2+1 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    exact ⟨by omega,by omega⟩
  · rintro ⟨hx,h⟩
    have hl := (Nat.le_div_iff_mul_le hp).mp (show p.2 ≤ (x-1)/2^p.1 by omega)
    have hu := (Nat.div_lt_iff_lt_mul hp).mp (show (x-1)/2^p.1 < p.2+1 by omega)
    exact ⟨by omega,by omega⟩

private theorem block_nesting {p q : ℕ × ℕ} (h : p.1 ≤ q.1) {x : ℕ}
    (hxp : x ∈ dyadicBlock p) (hxq : x ∈ dyadicBlock q) :
    dyadicBlock p ⊆ dyadicBlock q := by
  obtain ⟨_,hp⟩ := mem_block_iff.mp hxp
  obtain ⟨_,hq⟩ := mem_block_iff.mp hxq
  have he : p.2 / 2^(q.1-p.1) = q.2 := by
    rw [← hp,Nat.div_div_eq_div_mul,pow_mul_split h,hq]
  intro y hy
  obtain ⟨hy0,hy'⟩ := mem_block_iff.mp hy
  refine mem_block_iff.mpr ⟨hy0,?_⟩
  calc
    (y-1)/2^q.1 = ((y-1)/2^p.1)/2^(q.1-p.1) := by
      rw [Nat.div_div_eq_div_mul,pow_mul_split h]
    _ = q.2 := by rw [hy',he]

theorem block_subset_parent (p : ℕ × ℕ) : dyadicBlock p ⊆ dyadicBlock (dyadicParent p) := by
  intro x hx
  obtain ⟨hx0,h⟩ := mem_block_iff.mp hx
  apply mem_block_iff.mpr
  refine ⟨hx0,?_⟩
  simp only [dyadicParent,pow_succ,← Nat.div_div_eq_div_mul,h]

private theorem maximal_disjoint {D : ℕ} {J : Finset ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ maximalDyadic D J) (hq : q ∈ maximalDyadic D J) (hn : p ≠ q) :
    Disjoint (dyadicBlock p) (dyadicBlock q) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨hpi,hpj,hpm⟩ := mem_maximalDyadic.mp hp
  obtain ⟨hqi,hqj,hqm⟩ := mem_maximalDyadic.mp hq
  have hpr := (mem_dyadicIndices.mp hpi).1
  have hqr := (mem_dyadicIndices.mp hqi).1
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · have hmem := block_subset_parent p hx
    have hsub := block_nesting (show (dyadicParent p).1 ≤ q.1 by simp [dyadicParent]; omega) hmem hy
    exact hpm.elim (fun e => by omega) (fun e => e (hsub.trans hqj))
  · have hpx := (mem_block_iff.mp hx).2
    have hqx := (mem_block_iff.mp hy).2
    rw [h] at hpx
    exact hn (Prod.ext h (hpx.symm.trans hqx))
  · have hmem := block_subset_parent q hy
    have hsub := block_nesting (show (dyadicParent q).1 ≤ p.1 by simp [dyadicParent]; omega) hmem hx
    exact hqm.elim (fun e => by omega) (fun e => e (hsub.trans hpj))

theorem maximalDyadic_pairwiseDisjoint (D : ℕ) (J : Finset ℕ) :
    (maximalDyadic D J : Set (ℕ × ℕ)).PairwiseDisjoint dyadicBlock := by
  intro p hp q hq hn
  exact maximal_disjoint hp hq hn

private theorem block_index {D r x : ℕ} (hr : r ≤ D) (hx : x ∈ Ioc 0 (2^D)) :
    (r,(x-1)/2^r) ∈ dyadicIndices D := by
  rw [mem_dyadicIndices]
  refine ⟨hr,(Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_⟩
  rw [mul_comm,pow_mul_split hr]
  have := mem_Ioc.mp hx
  omega

theorem maximalDyadic_cover {D : ℕ} {J : Finset ℕ} (hJ : J ⊆ Ioc 0 (2^D)) :
    (maximalDyadic D J).biUnion dyadicBlock = J := by
  ext x
  rw [mem_biUnion]
  constructor
  · rintro ⟨p,hp,hx⟩
    exact (mem_maximalDyadic.mp hp).2.1 hx
  · intro hx
    have hx0 := (mem_Ioc.mp (hJ hx)).1
    let S := (range (D+1)).filter fun r => dyadicBlock (r,(x-1)/2^r) ⊆ J
    have h0 : 0 ∈ S := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      intro y hy
      have hy' := mem_block_iff.mp hy
      have : y = x := by simp at hy'; omega
      simpa [this]
    let r := S.max' ⟨0,h0⟩
    have hr := mem_filter.mp (S.max'_mem ⟨0,h0⟩)
    have hrD : r ≤ D := by have := mem_range.mp hr.1; omega
    refine ⟨(r,(x-1)/2^r),mem_maximalDyadic.mpr ⟨block_index hrD (hJ hx),hr.2,?_⟩,
      mem_block_iff.mpr ⟨hx0,rfl⟩⟩
    by_cases h : r = D
    · exact Or.inl h
    · right
      intro hp
      have hr1 : r+1 ∈ S := by
        refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
        simpa [dyadicParent,pow_succ,Nat.div_div_eq_div_mul] using hp
      have hle := S.le_max' (r+1) hr1
      omega


private theorem parent_even {r i : ℕ} (hi : i % 2 = 0) :
    dyadicBlock (dyadicParent (r,i)) = Ioc (i*2^r) ((i+2)*2^r) := by
  have h1 : i/2*2 = i := by omega
  have h2 : (i/2+1)*2 = i+2 := by omega
  simp only [dyadicBlock,dyadicParent,pow_succ]
  congr 1
  · calc _ = (i/2*2)*2^r := by ring
      _ = _ := by rw [h1]
  · calc _ = ((i/2+1)*2)*2^r := by ring
      _ = _ := by rw [h2]

private theorem parent_odd {r i : ℕ} (hi : i % 2 = 1) :
    dyadicBlock (dyadicParent (r,i)) = Ioc ((i-1)*2^r) ((i+1)*2^r) := by
  have h1 : i/2*2 = i-1 := by omega
  have h2 : (i/2+1)*2 = i+1 := by omega
  simp only [dyadicBlock,dyadicParent,pow_succ]
  congr 1
  · calc _ = (i/2*2)*2^r := by ring
      _ = _ := by rw [h1]
  · calc _ = ((i/2+1)*2)*2^r := by ring
      _ = _ := by rw [h2]

private theorem maximal_parity_unique_aux {D r i j : ℕ} {J : Finset ℕ}
    (hc : intervalConvex J) (hi : (r,i) ∈ maximalDyadic D J)
    (hj : (r,j) ∈ maximalDyadic D J) (hij : i < j) (hpar : i%2=j%2) : False := by
  obtain ⟨hii,his,him⟩ := mem_maximalDyadic.mp hi
  obtain ⟨hji,hjs,hjm⟩ := mem_maximalDyadic.mp hj
  obtain ⟨hr,hi'⟩ := mem_dyadicIndices.mp hii
  have hj' := (mem_dyadicIndices.mp hji).2
  have hrlt : r < D := by
    by_contra! h
    have he : r = D := by omega
    rw [he,Nat.sub_self,pow_zero] at hi' hj'
    omega
  have hstep : i+2 ≤ j := by omega
  have hx : i*2^r+1 ∈ J := his (by
    change i*2^r+1 ∈ Ioc (i*2^r) ((i+1)*2^r)
    rw [mem_Ioc]
    refine ⟨by omega,?_⟩
    have w : 0 < (2:ℕ)^r := by positivity
    rw [Nat.add_mul,one_mul]
    omega)
  have hy : (j+1)*2^r ∈ J := hjs (mem_Ioc.mpr
    ⟨Nat.mul_lt_mul_of_pos_right (by omega) (by positivity),le_rfl⟩)
  by_cases hpar0 : i%2=0
  · have hsub : dyadicBlock (dyadicParent (r,i)) ⊆ J := by
      rw [parent_even hpar0]
      intro y hy'
      obtain ⟨ha,hb⟩ := mem_Ioc.mp hy'
      exact hc hx hy (by omega) (hb.trans (Nat.mul_le_mul_right _ (by omega)))
    exact him.elim (fun h => by omega) (fun h => h hsub)
  · have hpar1 : j%2=1 := by omega
    have hsub : dyadicBlock (dyadicParent (r,j)) ⊆ J := by
      rw [parent_odd hpar1]
      intro y hy'
      obtain ⟨ha,hb⟩ := mem_Ioc.mp hy'
      have hm : i*2^r ≤ (j-1)*2^r := Nat.mul_le_mul_right _ (by omega)
      exact hc hx hy (by omega) hb
    exact hjm.elim (fun h => by omega) (fun h => h hsub)

private theorem maximal_parity_unique {D : ℕ} {J : Finset ℕ}
    (hc : intervalConvex J) {p q : ℕ × ℕ} (hp : p ∈ maximalDyadic D J)
    (hq : q ∈ maximalDyadic D J) (hr : p.1=q.1) (hpar : p.2%2=q.2%2) : p=q := by
  rcases p with ⟨r,i⟩
  rcases q with ⟨s,j⟩
  change r=s at hr
  change i%2=j%2 at hpar
  subst s
  rcases lt_trichotomy i j with h | h | h
  · exact (maximal_parity_unique_aux hc hp hq h hpar).elim
  · subst j
    rfl
  · exact (maximal_parity_unique_aux hc hq hp h hpar.symm).elim

theorem maximalDyadic_card_le {D : ℕ} {J : Finset ℕ} (hc : intervalConvex J) :
    (maximalDyadic D J).card ≤ 2*(D+1) := by
  have h := card_le_card_of_injOn (s := maximalDyadic D J)
    (t := range (D+1) ×ˢ range 2) (fun p => (p.1,p.2%2))
    (fun p hp => by
      have hr := (mem_dyadicIndices.mp (mem_maximalDyadic.mp hp).1).1
      change (p.1,p.2%2) ∈ range (D+1) ×ˢ range 2
      exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)
    (fun p hp q hq he => by
      change (p.1,p.2%2) = (q.1,q.2%2) at he
      exact maximal_parity_unique hc hp hq (Prod.mk.inj he).1 (Prod.mk.inj he).2)
  simpa [card_product, mul_comm] using h

theorem intervalConvex_Ioc (a b : ℕ) : intervalConvex (Ioc a b) := by
  intro i j x hi hj hx hy
  exact mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1.trans_le hx,hy.trans (mem_Ioc.mp hj).2⟩

/-- Precisely the threshold test for a maximal block in a prefix. -/
theorem mem_maximalDyadic_prefix {D k : ℕ} {p : ℕ × ℕ} :
    p ∈ maximalDyadic D (Ioc 0 k) ↔ p ∈ dyadicIndices D ∧
      (p.2+1)*2^p.1 ≤ k ∧
      (p.1 = D ∨ k < ((dyadicParent p).2+1)*2^(dyadicParent p).1) := by
  have h (p : ℕ × ℕ) : dyadicBlock p ⊆ Ioc 0 k ↔ (p.2+1)*2^p.1 ≤ k := by
    constructor
    · intro hs
      have hm : (p.2+1)*2^p.1 ∈ dyadicBlock p :=
        mem_Ioc.mpr ⟨Nat.mul_lt_mul_of_pos_right (by omega) (by positivity),le_rfl⟩
      exact (mem_Ioc.mp (hs hm)).2
    · intro hs x hx
      exact mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hx).1; omega,(mem_Ioc.mp hx).2.trans hs⟩
  simp [mem_maximalDyadic,h,not_le]

private theorem maximal_prefix_even {D k : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ maximalDyadic D (Ioc 0 k)) : p.2%2=0 := by
  obtain ⟨hi,hs,hm⟩ := mem_maximalDyadic_prefix.mp hp
  rcases p with ⟨r,i⟩
  by_contra hn
  have ho : i%2=1 := by omega
  have hroot : r ≠ D := by
    intro h
    have hi' := (mem_dyadicIndices.mp hi).2
    simp [h] at hi'
    omega
  have hmul : (i/2+1)*2^(r+1)=(i+1)*2^r := by
    rw [pow_succ]
    calc _ = ((i/2+1)*2)*2^r := by ring
      _ = _ := by congr 1; omega
  rcases hm with he | hlt
  · exact hroot he
  · change k < (i/2+1)*2^(r+1) at hlt
    change (i+1)*2^r ≤ k at hs
    omega

theorem maximalDyadic_prefix_unique {D k : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ maximalDyadic D (Ioc 0 k)) (hq : q ∈ maximalDyadic D (Ioc 0 k))
    (hr : p.1=q.1) : p=q :=
  maximal_parity_unique (intervalConvex_Ioc 0 k) hp hq hr
    ((maximal_prefix_even hp).trans (maximal_prefix_even hq).symm)


/-- Sum over blocks, grouped by dyadic levels. -/
theorem sum_dyadicIndices {R : Type*} [AddCommMonoid R] (D : ℕ) (f : ℕ × ℕ → R) :
    ∑ p ∈ dyadicIndices D, f p =
      ∑ r ∈ range (D+1), ∑ i ∈ range (2^(D-r)), f (r,i) := by
  rw [dyadicIndices,sum_filter,sum_product]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter,mem_range]
  have h : (2:ℕ)^(D-r) ≤ 2^D := Nat.pow_le_pow_right (by decide) (Nat.sub_le D r)
  exact ⟨And.right,fun hi => ⟨hi.trans_le h,hi⟩⟩

private theorem level_pairwiseDisjoint (D r : ℕ) :
    (range (2^(D-r)) : Set ℕ).PairwiseDisjoint (fun i => dyadicBlock (r,i)) := by
  intro i _ j _ hn
  change Disjoint (dyadicBlock (r,i)) (dyadicBlock (r,j))
  rw [Finset.disjoint_left]
  intro x hx hy
  exact hn ((mem_block_iff.mp hx).2.symm.trans (mem_block_iff.mp hy).2)

private theorem level_cover {D r : ℕ} (hr : r ≤ D) :
    (range (2^(D-r))).biUnion (fun i => dyadicBlock (r,i)) = Ioc 0 (2^D) := by
  ext x
  rw [mem_biUnion]
  constructor
  · rintro ⟨i,hi,hx⟩
    exact dyadicBlock_subset_grid (mem_dyadicIndices.mpr ⟨hr,mem_range.mp hi⟩) hx
  · intro hx
    exact ⟨(x-1)/2^r,mem_range.mpr (mem_dyadicIndices.mp (block_index hr hx)).2,
      mem_block_iff.mpr ⟨(mem_Ioc.mp hx).1,rfl⟩⟩

theorem sum_dyadic_level {R : Type*} [AddCommMonoid R] {D r : ℕ} (hr : r ≤ D)
    (f : ℕ → R) :
    ∑ i ∈ range (2^(D-r)), ∑ n ∈ dyadicBlock (r,i), f n =
      ∑ n ∈ Ioc 0 (2^D), f n := by
  rw [← sum_biUnion (level_pairwiseDisjoint D r),level_cover hr]

/-- Square function of sums over aligned dyadic blocks. -/
noncomputable def dyadicSquare (D : ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ p ∈ dyadicIndices D, ‖∑ n ∈ dyadicBlock p, a n‖^2

theorem dyadicSquare_nonneg (D : ℕ) (a : ℕ → ℂ) : 0 ≤ dyadicSquare D a := by
  exact sum_nonneg fun _ _ => sq_nonneg _

private theorem norm_interval_sum_sq_le {D : ℕ} {J : Finset ℕ}
    (hJ : J ⊆ Ioc 0 (2^D)) (hc : intervalConvex J) (a : ℕ → ℂ) :
    ‖∑ n ∈ J, a n‖^2 ≤ (2*(D+1):ℝ) *
      ∑ p ∈ maximalDyadic D J, ‖∑ n ∈ dyadicBlock p, a n‖^2 := by
  classical
  conv_lhs => rw [← maximalDyadic_cover hJ,sum_biUnion (maximalDyadic_pairwiseDisjoint D J)]
  let T := maximalDyadic D J
  let f := fun p => ‖∑ n ∈ dyadicBlock p, a n‖
  have hcard : (T.card:ℝ) ≤ 2*(D+1) := by
    dsimp [T]
    exact_mod_cast maximalDyadic_card_le (D := D) hc
  have hcs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  calc
    _ ≤ (∑ p ∈ T, f p)^2 := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ (T.card : ℝ) * ∑ p ∈ T, f p^2 := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ => sq_nonneg _)

/-- Uniform square-function bound over pairwise disjoint intervals. -/
theorem interval_family_sq_le {ι : Type*} (S : Finset ι) (J : ι → Finset ℕ)
    (D : ℕ) (a : ℕ → ℂ)
    (hJ : ∀ i ∈ S, J i ⊆ Ioc 0 (2^D))
    (hc : ∀ i ∈ S, intervalConvex (J i))
    (hd : (S : Set ι).PairwiseDisjoint J) :
    ∑ i ∈ S, ‖∑ n ∈ J i, a n‖^2 ≤ (2*(D+1):ℝ)*dyadicSquare D a := by
  classical
  have hpair : (S : Set ι).PairwiseDisjoint (fun i => maximalDyadic D (J i)) := by
    intro i hi j hj hij
    change Disjoint (maximalDyadic D (J i)) (maximalDyadic D (J j))
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨x,hx⟩ := dyadicBlock_nonempty p
    exact (Finset.disjoint_left.mp (hd hi hj hij)) ((mem_maximalDyadic.mp hp).2.1 hx)
      ((mem_maximalDyadic.mp hq).2.1 hx)
  have hsub : S.biUnion (fun i => maximalDyadic D (J i)) ⊆ dyadicIndices D := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact (mem_maximalDyadic.mp hi).1
  calc
    _ ≤ ∑ i ∈ S, (2*(D+1):ℝ)*∑ p ∈ maximalDyadic D (J i), ‖∑ n ∈ dyadicBlock p,a n‖^2 :=
      sum_le_sum fun i hi => norm_interval_sum_sq_le (hJ i hi) (hc i hi) a
    _ ≤ _ := by
      rw [← mul_sum,← sum_biUnion hpair,dyadicSquare]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => by positivity)) (by positivity)

end TruthMines.Core.NumberTheory.Analytic.LargeSieve
