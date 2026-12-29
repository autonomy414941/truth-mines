/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Observations

/-!
# Schur labels, frequencies and grouped coefficients
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

namespace Canonical

/-!
## Recovery of all independent exponents from one degree and three partitions
-/

section

open Whittaker.Spherical

@[expose] public def rows (s : Label) (n : ℤ) : Rows := fun i =>
  ![(n + s.k i - s.u i - s.tail i).toNat,s.u i,s.tail i]

@[expose] public def tag (t : Base × ℤ) : Label × ℤ :=
  (label t.1,frequency t.1 t.2)

@[expose] public def active (t : Base × ℤ) : Prop := t.1.integral ∧ t.1.dominant t.2

@[expose] public def charge (s : Label) (n : ℤ) : ℤ := 2 * n + ∑ i, s.k i

public lemma charge_eq (x : Base) (p : ℤ) :
    charge (label x) (frequency x p) = degreeAt x p := by
  rw [charge,sum_singleton,frequency,degreeAt,Base.mass_eq]
  omega

public lemma charge_order (x : Base) (n : ℤ) :
    degreeAt x (orderAt x n) = charge (label x) n := by
  rw [← charge_eq,frequency,orderAt,sub_add_cancel]

variable {x : Base} {p : ℤ} {s s' : Label} {n n' : ℤ}

public lemma rows_highest (hi : x.integral) (p : ℤ) :
    rows (label x) (frequency x p) = x.highest p := by
  funext i
  have := hi i
  simp only [rows,label,Base.highest,frequency]
  congr 2
  omega

public lemma rows_sorted (hi : x.integral) (hd : x.dominant p) :
    ∀ i, Antitone (rows (label x) (frequency x p) i) := by
  rw [rows_highest hi]
  exact fun i => (Base.partition hi hd i).property

public lemma row_sum (hn : lower s ≤ n) (i : B) :
    (size (rows s n i) : ℤ) = n + s.k i := by
  have ht : 2 * (s.u i : ℤ) + s.tail i - s.k i ≤ n :=
    (le_sup' (fun j => 2 * (s.u j : ℤ) + s.tail j - s.k j) (mem_univ i)).trans hn
  rw [size,Fin.sum_univ_three]
  change (((n + s.k i - s.u i - s.tail i).toNat + s.u i + s.tail i : ℕ) : ℤ) = _
  omega

public lemma recover_frequency (hn : lower s ≤ n) :
    (∑ i, (size (rows s n i) : ℤ)) - charge s n = n := by
  simp only [row_sum hn,Fin.sum_univ_three,charge]
  ring

public lemma recover (hn : lower s ≤ n) (hn' : lower s' ≤ n')
    (hd : charge s n = charge s' n') (hr : rows s n = rows s' n') :
    s = s' ∧ n = n' := by
  have h := recover_frequency hn
  rw [hd,hr,recover_frequency hn'] at h
  subst n'
  have hu : s.u = s'.u := funext fun i => congrFun (congrFun hr i) 1
  have ht : s.tail = s'.tail := funext fun i => congrFun (congrFun hr i) 2
  have hk : s.k = s'.k := by
    funext i
    have he := row_sum hn i
    rw [hr,row_sum hn'] at he
    exact add_left_cancel he.symm
  cases s
  cases s'
  exact ⟨by congr,rfl⟩

end

/-!
## Finite active fibers of the map to highest weights
-/

section

@[expose] public def atFrequency (n : ℤ) (x : Base) : Base × ℤ := (x,orderAt x n)

@[expose] public def packet (s : Label) (n : ℤ) : Finset (Base × ℤ) :=
  (members s).image (atFrequency n)

variable {s : Label} {n : ℤ} {t : Base × ℤ} {x : Base}

public lemma tagged (n : ℤ) (x : Base) : tag (atFrequency n x) = (label x,n) := by
  simp only [tag,atFrequency,frequency,orderAt,sub_add_cancel]

public lemma untag (t : Base × ℤ) : atFrequency (tag t).2 t.1 = t := by
  simp only [tag,atFrequency,frequency,orderAt,add_sub_cancel_right]

public lemma active_lower (ht : active t) : lower (tag t).1 ≤ (tag t).2 :=
  (dominant_iff ht.1).mp ht.2

public lemma active_frequency (hx : x ∈ members s) (hn : lower s ≤ n) :
    active (atFrequency n x) := by
  obtain ⟨hi,rfl⟩ := mem_members.mp hx
  exact ⟨hi,(dominant_order hi).mpr hn⟩

public lemma mem_packet (hn : lower s ≤ n) :
    t ∈ packet s n ↔ active t ∧ tag t = (s,n) := by
  rw [packet,mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨active_frequency hy hn,by rw [tagged,(mem_members.mp hy).2]⟩
  · rintro ⟨ht,he⟩
    have hn' : (tag t).2 = n := congrArg Prod.snd he
    exact ⟨t.1,mem_members.mpr ⟨ht.1,congrArg Prod.fst he⟩,hn' ▸ untag t⟩

public lemma sum_packet {E : Type} [AddCommMonoid E] (F : Base × ℤ → E) :
    ∑ t ∈ packet s n, F t = ∑ y ∈ members s, F (atFrequency n y) :=
  sum_image (fun _ _ _ _ h => congrArg Prod.fst h)

public lemma packet_eq (hn : lower s ≤ n) :
    (blockAt (charge s n)).filter (fun j => rows (tag j).1 (tag j).2 = rows s n) =
      packet s n := by
  ext j
  rw [mem_filter,mem_block,mem_packet hn]
  constructor
  · rintro ⟨⟨hi,hd,hc⟩,hr⟩
    have htag : charge (tag j).1 (tag j).2 = charge s n :=
      (charge_eq j.1 j.2).trans hc
    have ha : active j := ⟨hi,hd⟩
    obtain ⟨h₁,h₂⟩ := recover (active_lower ha) hn htag hr
    exact ⟨ha,Prod.ext h₁ h₂⟩
  · rintro ⟨ha,he⟩
    refine ⟨⟨ha.1,ha.2,?_⟩,by rw [he]⟩
    rw [← charge_eq]
    change charge (tag j).1 (tag j).2 = _
    rw [he]

end

/-!
## Separating the geometry and the four independent Mellin arguments
-/

section

open Whittaker.Spherical

@[expose] public def monomial (P : Parameters) (s : Label) (n : ℤ) : ℂ :=
  P.X ^ n * ∏ i, P.Y i ^ s.k i

@[expose] public def schursAt (D : Roots) (m : Rows) : ℂ :=
  if h : ∀ i, Antitone (m i) then
    ∏ i, MvPolynomial.eval (D i) (schurPolynomial ⟨m i,h i⟩)
  else 0

@[expose] public def spectrum (P : Parameters) (W : Functions v) (s : Label) (n : ℤ) : ℂ :=
  monomial P s n * schursAt P.D (rows s n) * ∏ i, W i 1

variable (x : Base) (p : ℤ) {P : Parameters}

public lemma monomial_eq {S : ℂ} (hc : P.cone S) (hs : S ≠ 0) :
    monomial P (label x) (frequency x p) * S ^ (-(size x.T : ℤ)) =
    P.X ^ p * ∏ i, P.Y i ^ x.κ i * P.Z S i ^ x.T i := by
  apply mul_right_cancel₀ (zpow_ne_zero (p + (x.mass : ℤ)) hs)
  rw [mul_assoc,← zpow_add₀ hs,show -(size x.T : ℤ) + (p + x.mass) = Level.total x + p by
    simp only [Base.mass_eq,Nat.cast_add,Level.total,size,Nat.cast_sum]; abel]
  exact Level.joint_parameter x p hc hs

public lemma coefficient_eq :
    coefficient v x = (rootQ v : ℂ) ^ (-(size x.T : ℤ)) *
      ∏ i, q v ^ (-(x.a i : ℤ) - 2 * x.b i) := by
  have hs := Complex.ofReal_ne_zero.mpr (root_pos v).ne'
  have ht : index x = -(size x.T : ℤ) + 2 * (-(size x.a : ℤ) - size x.b) := by
    rw [index]
    ring
  rw [coefficient,factor,ht,zpow_add₀ hs,zpow_mul,zpow_ofNat,rootQ_sq,mul_left_comm,
    Fin.prod_univ_three,← zpow_add₀ (q_ne_zero v),← zpow_add₀ (q_ne_zero v),
    ← zpow_add₀ (q_ne_zero v)]
  congr 2
  simp only [size,Fin.sum_univ_three,Nat.cast_add]
  ring

variable {v} {χ : Scale v} {α : Satake} {W : Functions v}

public lemma weight_formula (hc : P.cone (rootQ v))
    (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹) (hw : unramified v χ α W)
    (hi : x.integral) (hd : x.dominant p) :
    weight v P α W x p = spectrum v P W (label x) (frequency x p) * coefficient v x := by
  have hD' (i : B) : (fun j => (α i j : ℂ)⁻¹) = P.D i := funext fun j => (hD i j).symm
  have he : schursAt P.D (rows (label x) (frequency x p)) =
      ∏ i, MvPolynomial.eval (P.D i) (schurPolynomial (Base.partition hi hd i)) := by
    rw [schursAt,dite_eq_left (rows_sorted hi hd)]
    congr 1
    funext i
    have ht : (⟨rows (label x) (frequency x p) i,rows_sorted hi hd i⟩ : SchurPartition 3) =
        Base.partition hi hd i := Subtype.ext (congrFun (rows_highest hi p) i)
    rw [ht]
  rw [weight,spectrum,he,coefficient_eq]
  simp_rw [fun i => radial_value v hw hi hd i (Base.partition hi hd i) rfl,hD']
  rw [prod_mul_distrib,prod_mul_distrib (f := fun i =>
      q v ^ (-(x.a i : ℤ) - 2 * x.b i) * W i 1),prod_mul_distrib (f := fun i =>
      q v ^ (-(x.a i : ℤ) - 2 * x.b i)),← mul_assoc,← monomial_eq x p hc
      (Complex.ofReal_ne_zero.mpr (root_pos v).ne')]
  ring

end

/-!
## Summability and reindexing on active frequency packets
-/

section

public abbrev Indices := Base × ℤ

variable {E : Type} [AddCommMonoid E] [TopologicalSpace E]

public lemma finite_packet (F : Indices → E) (hf : ∀ j, ¬ active j → F j = 0) (s : Label) (n : ℤ) :
    (∑' j : ↥(tag ⁻¹' {(s,n)}), F j.val) =
    if lower s ≤ n then ∑ j ∈ packet s n, F j else 0 := by
  rw [_root_.tsum_subtype]
  split
  next hn =>
    rw [tsum_eq_sum (s := packet s n)]
    · exact sum_congr rfl fun j hj => Set.indicator_of_mem
        (show j ∈ tag ⁻¹' {(s,n)} from ((mem_packet hn).mp hj).2) _
    · intro j hj
      by_cases ht : j ∈ tag ⁻¹' {(s,n)}
      · rw [Set.indicator_of_mem ht]
        exact hf j fun ha => hj ((mem_packet hn).mpr ⟨ha,ht⟩)
      · exact Set.indicator_of_notMem ht _
  next hn =>
    refine Eq.trans (tsum_congr ?_) tsum_zero
    intro j
    by_cases ht : j ∈ tag ⁻¹' {(s,n)}
    · rw [Set.indicator_of_mem ht]
      apply hf
      intro ha
      have hm := active_lower ha
      change tag j = (s,n) at ht
      rw [ht] at hm
      exact hn hm
    · exact Set.indicator_of_notMem ht _

public lemma transfer_summable {F G : Indices → ℝ}
    (hp : ∀ j, 0 ≤ F j) (hq : ∀ j, 0 ≤ G j)
    (hf : ∀ j, ¬ active j → F j = 0) (hg : ∀ j, ¬ active j → G j = 0)
    (hs : Summable G)
    (hd : ∀ s n, lower s ≤ n → ∑ j ∈ packet s n, F j ≤ ∑ j ∈ packet s n, G j) :
    Summable F := by
  have he : (∑' j, ENNReal.ofReal (F j)) ≤ ∑' j, ENNReal.ofReal (G j) := by
    rw [← ENNReal.tsum_fiberwise _ tag,← ENNReal.tsum_fiberwise (fun j => ENNReal.ofReal (G j)) tag]
    apply ENNReal.tsum_le_tsum
    rintro ⟨s,n⟩
    rw [finite_packet (fun j => ENNReal.ofReal (F j)) (fun j h => by rw [hf j h,ENNReal.ofReal_zero]),
      finite_packet (fun j => ENNReal.ofReal (G j)) (fun j h => by rw [hg j h,ENNReal.ofReal_zero])]
    split
    next hn =>
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hp j),
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hq j)]
      exact ENNReal.ofReal_le_ofReal (hd s n hn)
    next => exact le_rfl
  have ht := ENNReal.summable_toReal ((he.trans_lt hs.tsum_ofReal_lt_top).ne)
  exact ht.congr fun j => ENNReal.toReal_ofReal (hp j)

public lemma transfer_sum {F G : Indices → ℂ} {a : ℂ}
    (hf : ∀ j, ¬ active j → F j = 0) (hg : ∀ j, ¬ active j → G j = 0)
    (hs : Summable F) (ht : HasSum G a)
    (hd : ∀ s n, lower s ≤ n → ∑ j ∈ packet s n, F j = ∑ j ∈ packet s n, G j) :
    HasSum F a := by
  apply hs.hasSum_iff.mpr
  apply (hs.hasSum.tsum_fiberwise tag).unique
  apply (ht.tsum_fiberwise tag).congr_fun
  rintro ⟨s,n⟩
  rw [finite_packet F hf,finite_packet G hg]
  split
  · exact hd s n ‹_›
  · rfl

end

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
