/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.WilsonHaarTopWinding
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# The staggered monomer-dimer coefficient on the actual torus

Every directed nearest-neighbour entry carries its own link character
with the opposite frequency on the reverse edge. The zero-frequency
part of the determinant therefore retains precisely the fixed
points and paired exchanges of nonzero Leibniz terms. Restricting to
one perfect matching gives the stated lower estimate.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Matrix Finset MeasureTheory Set Filter
open scoped BigOperators Matrix ENNReal ComplexConjugate Topology ComplexOrder
open TruthMines.Core.MeasureTheory.GaugeTheory

section Graph

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
private theorem one_ne_zero_axis (hL : ∀ μ, 4 ≤ L μ) (μ : Fin 4) :
    (1 : ZMod (L μ)) ≠ 0 := by
  have h : 1 < L μ := by have := hL μ; omega
  let _ : Fact (1 < L μ) := ⟨h⟩
  exact one_ne_zero

omit [∀ μ, NeZero (L μ)] in
private theorem two_ne_zero_axis (hL : ∀ μ, 4 ≤ L μ) (μ : Fin 4) :
    (2 : ZMod (L μ)) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 2 (L μ)).mp h
  have hl := Nat.le_of_dvd (by decide : 0 < 2) hd
  have := hL μ
  omega

omit [∀ μ, NeZero (L μ)] in
private theorem shift_ne_self (hL : ∀ μ, 4 ≤ L μ) (x : Site4D L) (μ : Fin 4) :
    shiftSite x μ ≠ x := by
  intro h
  have h' := congrFun h μ
  simp [shiftSite] at h'
  exact one_ne_zero_axis hL μ h'

omit [∀ μ, NeZero (L μ)] in
private theorem shift_direction_injective (hL : ∀ μ, 4 ≤ L μ) (x : Site4D L) :
    Function.Injective (shiftSite x) := by
  intro μ ν h
  by_contra hn
  have h' := congrFun h μ
  simp [shiftSite, hn] at h'
  exact one_ne_zero_axis hL μ h'

omit [∀ μ, NeZero (L μ)] in
private theorem shift_no_reverse (hL : ∀ μ, 4 ≤ L μ) (x : Site4D L) (μ ν : Fin 4) :
    shiftSite (shiftSite x μ) ν ≠ x := by
  intro h
  by_cases he : μ=ν
  · subst ν
    have h' := congrFun h μ
    simp only [shiftSite, Function.update_self] at h'
    apply two_ne_zero_axis hL μ
    linear_combination h'
  · have h' := congrFun h μ
    simp [shiftSite, he] at h'
    exact one_ne_zero_axis hL μ h'

private def forwardAdjacent (x y : Site4D L) : Prop := ∃ μ, y=shiftSite x μ
private def adjacent (x y : Site4D L) : Prop := forwardAdjacent x y ∨ forwardAdjacent y x

/-- The oriented frequency is an integer on every actual link. -/
def staggeredEntryFrequency (x y : Site4D L) : Link4D L → ℤ :=
  fun p => (if x=p.1 ∧ y=shiftSite p.1 p.2 then 1 else 0) -
    (if y=p.1 ∧ x=shiftSite p.1 p.2 then 1 else 0)

/-- The actual real scalar multiplying an entry's character. -/
def staggeredEntryScalar (m : ℝ) (x y : Site4D L) : ℝ :=
  (if x=y then m else 0) + 1/2 * ∑ μ : Fin 4, staggeredEta x μ *
    ((if y=shiftSite x μ then (antiperiodicSign x μ).re else 0) -
     (if x=shiftSite y μ then (antiperiodicSign y μ).re else 0))

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredEntryFrequency_diag (x : Site4D L) :
    staggeredEntryFrequency x x = 0 := by
  funext p
  simp [staggeredEntryFrequency]

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredEntryFrequency_swap (x y : Site4D L) :
    staggeredEntryFrequency y x = -staggeredEntryFrequency x y := by
  funext p
  simp only [staggeredEntryFrequency, Pi.neg_apply]
  ring

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredEntryFrequency_forward (hL : ∀ μ, 4 ≤ L μ) (x : Site4D L) (μ : Fin 4) :
    staggeredEntryFrequency x (shiftSite x μ) = linkFrequency (x,μ) := by
  classical
  funext p
  have hback : ¬(shiftSite x μ=p.1 ∧ x=shiftSite p.1 p.2) := by
    rintro ⟨he,h⟩
    rw [← he] at h
    exact shift_no_reverse hL x μ p.2 h.symm
  have hfront : (x=p.1 ∧ shiftSite x μ=shiftSite p.1 p.2) ↔ p=(x,μ) := by
    constructor
    · rintro ⟨hx,hs⟩
      have hμ := shift_direction_injective hL x (by simpa [← hx] using hs)
      exact Prod.ext hx.symm hμ.symm
    · rintro rfl; simp
  rw [staggeredEntryFrequency, ite_eq_right hback, sub_zero, linkFrequency, Pi.single_apply]
  simp [hfront]

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredEntryFrequency_none {x y : Site4D L} (h : ¬adjacent x y) :
    staggeredEntryFrequency x y = 0 := by
  funext p
  have hp : ¬(x=p.1 ∧ y=shiftSite p.1 p.2) := by
    rintro ⟨rfl,hy⟩; exact h (Or.inl ⟨_,hy⟩)
  have hq : ¬(y=p.1 ∧ x=shiftSite p.1 p.2) := by
    rintro ⟨rfl,hx⟩; exact h (Or.inr ⟨_,hx⟩)
  simp [staggeredEntryFrequency, hp, hq]

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredEntryScalar_diag (m : ℝ) (x : Site4D L) :
    staggeredEntryScalar m x x = m := by
  simp [staggeredEntryScalar]

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredEntryScalar_forward (hL : ∀ μ, 4 ≤ L μ) (m : ℝ)
    (x : Site4D L) (μ : Fin 4) :
    staggeredEntryScalar m x (shiftSite x μ) =
      1/2 * staggeredEta x μ * (antiperiodicSign x μ).re := by
  classical
  unfold staggeredEntryScalar
  have hx : x ≠ shiftSite x μ := (shift_ne_self hL x μ).symm
  simp only [ite_eq_right hx, zero_add]
  have hsum :
      (∑ ν : Fin 4, staggeredEta x ν *
        ((if shiftSite x μ=shiftSite x ν then (antiperiodicSign x ν).re else 0) -
         (if x=shiftSite (shiftSite x μ) ν then (antiperiodicSign (shiftSite x μ) ν).re else 0))) =
        staggeredEta x μ * (antiperiodicSign x μ).re := by
    rw [Finset.sum_eq_single μ]
    · simp [Ne.symm (shift_no_reverse hL x μ μ)]
    · intro ν _ hν
      have hne : shiftSite x μ ≠ shiftSite x ν := fun he => hν (shift_direction_injective hL x he).symm
      simp [hne, Ne.symm (shift_no_reverse hL x μ ν)]
    · simp
  rw [hsum]
  ring

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredEntryScalar_reverse (hL : ∀ μ, 4 ≤ L μ) (m : ℝ)
    (x : Site4D L) (μ : Fin 4) :
    staggeredEntryScalar m (shiftSite x μ) x =
      -(1/2 * staggeredEta x μ * (antiperiodicSign x μ).re) := by
  classical
  unfold staggeredEntryScalar
  simp only [ite_eq_right (shift_ne_self hL x μ), zero_add]
  have hsum :
      (∑ ν : Fin 4, staggeredEta (shiftSite x μ) ν *
        ((if x=shiftSite (shiftSite x μ) ν then (antiperiodicSign (shiftSite x μ) ν).re else 0) -
         (if shiftSite x μ=shiftSite x ν then (antiperiodicSign x ν).re else 0))) =
        -(staggeredEta x μ * (antiperiodicSign x μ).re) := by
    rw [Finset.sum_eq_single μ]
    · simp [Ne.symm (shift_no_reverse hL x μ μ), staggeredEta_shift]
    · intro ν _ hν
      have hne : shiftSite x μ ≠ shiftSite x ν := fun he => hν (shift_direction_injective hL x he).symm
      simp [hne, Ne.symm (shift_no_reverse hL x μ ν)]
    · simp
  rw [hsum]
  ring

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredEntryScalar_none (m : ℝ) {x y : Site4D L}
    (hne : x ≠ y) (h : ¬adjacent x y) : staggeredEntryScalar m x y = 0 := by
  unfold staggeredEntryScalar
  simp only [ite_eq_right hne, zero_add]
  have hs (μ : Fin 4) : y ≠ shiftSite x μ := fun he => h (Or.inl ⟨_,he⟩)
  have ht (μ : Fin 4) : x ≠ shiftSite y μ := fun he => h (Or.inr ⟨_,he⟩)
  simp [hs,ht]

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredEntryScalar_adjacent_sq (hL : ∀ μ, 4 ≤ L μ) (m : ℝ)
    {x y : Site4D L} (h : adjacent x y) : staggeredEntryScalar m x y ^ 2 = 1/4 := by
  have heta (z : Site4D L) (μ : Fin 4) : staggeredEta z μ ^ 2 = 1 := by
    unfold staggeredEta
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hap (z : Site4D L) (μ : Fin 4) : (antiperiodicSign z μ).re ^ 2=1 := by
    unfold antiperiodicSign
    split <;> norm_num
  rcases h with ⟨μ,rfl⟩ | ⟨μ,rfl⟩
  · rw [staggeredEntryScalar_forward hL, mul_pow, mul_pow, heta, hap]; norm_num
  · rw [staggeredEntryScalar_reverse hL, neg_sq, mul_pow, mul_pow, heta, hap]; norm_num

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredEntryScalar_skew (hL : ∀ μ, 4 ≤ L μ) (m : ℝ)
    {x y : Site4D L} (hne : x≠y) :
    staggeredEntryScalar m y x = -staggeredEntryScalar m x y := by
  by_cases h : adjacent x y
  · rcases h with ⟨μ,rfl⟩ | ⟨μ,rfl⟩
    · rw [staggeredEntryScalar_forward hL, staggeredEntryScalar_reverse hL]
    · rw [staggeredEntryScalar_forward hL, staggeredEntryScalar_reverse hL, neg_neg]
  · rw [staggeredEntryScalar_none m hne h,
      staggeredEntryScalar_none m hne.symm (fun h' => h h'.symm), neg_zero]

/-- Each actual nearest-neighbour matrix entry is one Laurent monomial;
the diagonal and absent entries are constant monomials. -/
def staggeredFourierMatrix (m : ℝ) :
    Matrix (Site4D L) (Site4D L) (LinkFourier (Link4D L)) :=
  fun x y => AddMonoidAlgebra.single (staggeredEntryFrequency x y) (staggeredEntryScalar m x y : ℂ)

theorem staggeredFourierMatrix_eval (hL : ∀ μ, 4 ≤ L μ) (m : ℝ) (θ : NoncompactGaugeConfig L) :
    (staggeredFourierMatrix (L := L) m).map (linkFourierEval θ) =
      staggeredDiracMatrix L m 1 θ := by
  classical
  rw [staggeredDiracMatrix_eq_linkMatrix]
  ext x y
  rw [Matrix.map_apply, staggeredFourierMatrix, linkFourierEval_single]
  by_cases he : x=y
  · subst y
    rw [staggeredEntryFrequency_diag, staggeredEntryScalar_diag]
    have hs (μ : Fin 4) : x ≠ shiftSite x μ := (shift_ne_self hL x μ).symm
    simp [linkFourierChar, boundaryCharacter, staggeredLinkMatrix, hs]
  · by_cases h : adjacent x y
    · rcases h with ⟨μ,rfl⟩ | ⟨μ,rfl⟩
      · rw [staggeredEntryFrequency_forward hL, staggeredEntryScalar_forward hL]
        have hp : ((antiperiodicSign x μ).re : ℂ) = antiperiodicSign x μ := by
          unfold antiperiodicSign; split <;> simp
        have hc : linkFourierChar (linkFrequency (x,μ)) θ = linkU1 1 θ x μ := by
          unfold linkFourierChar boundaryCharacter linkFrequency linkU1
          simp [Pi.single_apply, Finset.sum_ite_eq']
        unfold staggeredLinkMatrix
        simp only [ite_eq_right he, zero_add]
        rw [Finset.sum_eq_single μ]
        · push_cast
          rw [hp, hc]
          simp [antiperiodicLinks, Ne.symm (shift_no_reverse hL x μ μ)]
          ring
        · intro ν _ hν
          simp [show shiftSite x μ ≠ shiftSite x ν from fun hh =>
            hν (shift_direction_injective hL x hh).symm, Ne.symm (shift_no_reverse hL x μ ν)]
        · simp
      · rw [staggeredEntryFrequency_swap y (shiftSite y μ), staggeredEntryFrequency_forward hL,
          staggeredEntryScalar_reverse hL]
        have hp : ((antiperiodicSign y μ).re : ℂ) = antiperiodicSign y μ := by
          unfold antiperiodicSign; split <;> simp
        have hc : linkFourierChar (-linkFrequency (y,μ)) θ = star (linkU1 1 θ y μ) := by
          unfold linkFourierChar boundaryCharacter linkFrequency linkU1
          rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
          simp [Pi.single_apply, Finset.sum_ite_eq', Finset.sum_neg_distrib, mul_neg, neg_mul]
        unfold staggeredLinkMatrix
        simp only [ite_eq_right he, zero_add]
        rw [Finset.sum_eq_single μ]
        · push_cast
          rw [hp, hc]
          simp [antiperiodicLinks, antiperiodicSign_star, staggeredEta_shift,
            Ne.symm (shift_no_reverse hL y μ μ)]
          ring
        · intro ν _ hν
          simp [show shiftSite y μ ≠ shiftSite y ν from fun hh =>
            hν (shift_direction_injective hL y hh).symm, Ne.symm (shift_no_reverse hL y μ ν)]
        · simp
    · rw [staggeredEntryScalar_none m he h]
      have hs (μ : Fin 4) : y ≠ shiftSite x μ := fun hh => h (Or.inl ⟨_,hh⟩)
      have ht (μ : Fin 4) : x ≠ shiftSite y μ := fun hh => h (Or.inr ⟨_,hh⟩)
      simp [staggeredLinkMatrix, he, hs, ht]

end Graph


section Dimer

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private def stagPermFrequency (σ : Equiv.Perm (Site4D L)) : Link4D L → ℤ :=
  ∑ i : Site4D L, staggeredEntryFrequency (σ i) i

private def stagPermScalar (m : ℝ) (σ : Equiv.Perm (Site4D L)) : ℝ :=
  (↑(Equiv.Perm.sign σ) : ℤ) * ∏ i : Site4D L, staggeredEntryScalar m (σ i) i

private theorem stagPermFrequency_apply (σ : Equiv.Perm (Site4D L)) (p : Link4D L) :
    stagPermFrequency σ p =
      (if σ (shiftSite p.1 p.2)=p.1 then 1 else 0) -
      (if σ p.1=shiftSite p.1 p.2 then 1 else 0) := by
  classical
  unfold stagPermFrequency
  simp only [Finset.sum_apply, staggeredEntryFrequency, Finset.sum_sub_distrib]
  have h₁ : (∑ i : Site4D L, if σ i=p.1 ∧ i=shiftSite p.1 p.2 then (1:ℤ) else 0) =
      if σ (shiftSite p.1 p.2)=p.1 then 1 else 0 := by
    rw [Finset.sum_eq_single (shiftSite p.1 p.2)]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  have h₂ : (∑ i : Site4D L, if i=p.1 ∧ σ i=shiftSite p.1 p.2 then (1:ℤ) else 0) =
      if σ p.1=shiftSite p.1 p.2 then 1 else 0 := by
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  rw [h₁,h₂]

private theorem stagPerm_involutive (m : ℝ) (σ : Equiv.Perm (Site4D L))
    (hzero : stagPermFrequency σ=0) (hNZ : ∀ i, staggeredEntryScalar m (σ i) i ≠ 0) :
    Function.Involutive σ := by
  intro i
  by_cases he : σ i=i
  · rw [he,he]
  · have hadj : adjacent (σ i) i := by
      by_contra h
      exact hNZ i (staggeredEntryScalar_none m he h)
    have hn (p : Link4D L) :
        (if σ (shiftSite p.1 p.2)=p.1 then (1:ℤ) else 0) =
          (if σ p.1=shiftSite p.1 p.2 then 1 else 0) := by
      have hh := congrFun hzero p
      rw [stagPermFrequency_apply] at hh
      exact sub_eq_zero.mp hh
    rcases hadj with ⟨μ,hμ⟩ | ⟨μ,hμ⟩
    · have hh := hn (σ i,μ)
      change (if σ (shiftSite (σ i) μ)=σ i then (1:ℤ) else 0) =
        (if σ (σ i)=shiftSite (σ i) μ then 1 else 0) at hh
      rw [← hμ, ite_eq_left rfl] at hh
      by_contra hn
      rw [ite_eq_right hn] at hh
      omega
    · have hh := hn (i,μ)
      change (if σ (shiftSite i μ)=i then (1:ℤ) else 0) =
        (if σ i=shiftSite i μ then 1 else 0) at hh
      rw [← hμ, ite_eq_left rfl] at hh
      by_contra hn
      rw [ite_eq_right hn] at hh
      omega

private theorem stagPermScalar_nonneg (hL : ∀ μ, 4 ≤ L μ) (m : ℝ) (hm : 0 ≤ m)
    (σ : Equiv.Perm (Site4D L)) (hzero : stagPermFrequency σ=0) :
    0 ≤ stagPermScalar m σ := by
  classical
  by_cases hNZ : ∀ i, staggeredEntryScalar m (σ i) i ≠ 0
  · have hinv := stagPerm_involutive m σ hzero hNZ
    let s : Finset (Site4D L) := Finset.univ.filter fun i => forwardAdjacent i (σ i)
    let t := s.image σ
    have hs (i : Site4D L) : i ∈ s ↔ forwardAdjacent i (σ i) := by simp [s]
    have hdisj : Disjoint s t := by
      rw [Finset.disjoint_left]
      intro i hi hit
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hit
      obtain ⟨μ,hμ⟩ := (hs j).mp hj
      obtain ⟨ν,hν⟩ := (hs (σ j)).mp hi
      rw [hinv j,hμ] at hν
      exact shift_no_reverse hL j μ ν hν.symm
    have hcover : σ.support = s ∪ t := by
      ext i
      rw [Equiv.Perm.mem_support, Finset.mem_union, hs]
      constructor
      · intro he
        have hadj : adjacent (σ i) i := by
          by_contra h
          exact hNZ i (staggeredEntryScalar_none m he h)
        rcases hadj with hf | hb
        · exact Or.inr (Finset.mem_image.mpr ⟨σ i, (hs _).mpr (by simpa [hinv i] using hf), hinv i⟩)
        · exact Or.inl hb
      · rintro (hf | ht)
        · obtain ⟨μ,hμ⟩ := hf
          rw [hμ]
          exact shift_ne_self hL i μ
        · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
          rw [hinv j]
          obtain ⟨μ,hμ⟩ := (hs j).mp hj
          rw [hμ]
          exact (shift_ne_self hL j μ).symm
    have htcard : t.card = s.card := Finset.card_image_of_injective _ σ.injective
    have hscard : σ.support.card = 2*s.card := by
      rw [hcover, Finset.card_union_of_disjoint hdisj, htcard]
      omega
    have hpairs : (∏ i ∈ σ.support, staggeredEntryScalar m (σ i) i) =
        (-1/4 : ℝ)^s.card := by
      have htprod : (∏ i ∈ t, staggeredEntryScalar m (σ i) i) =
          ∏ i ∈ s, staggeredEntryScalar m (σ (σ i)) (σ i) := by
        dsimp [t]
        rw [Finset.prod_image σ.injective.injOn]
      rw [hcover, Finset.prod_union hdisj, htprod, ← Finset.prod_mul_distrib]
      trans ∏ _i ∈ s, (-1/4 : ℝ)
      · apply Finset.prod_congr rfl
        intro i hi
        have hadj : adjacent i (σ i) := Or.inl ((hs i).mp hi)
        obtain ⟨μ,hμ⟩ := (hs i).mp hi
        have hne : i ≠ σ i := by rw [hμ]; exact (shift_ne_self hL i μ).symm
        rw [hinv i, staggeredEntryScalar_skew hL m hne, neg_mul, ← pow_two,
          staggeredEntryScalar_adjacent_sq hL m hadj]
        ring
      · exact Finset.prod_const _
    have hfixed : (∏ i ∈ σ.supportᶜ, staggeredEntryScalar m (σ i) i) =
        m^σ.supportᶜ.card := by
      trans ∏ _i ∈ σ.supportᶜ, m
      · apply Finset.prod_congr rfl
        intro i hi
        have he : σ i=i := by simpa [Equiv.Perm.mem_support] using hi
        rw [he, staggeredEntryScalar_diag]
      · exact Finset.prod_const _
    have hprod : (∏ i : Site4D L, staggeredEntryScalar m (σ i) i) =
        (-1/4 : ℝ)^s.card * m^σ.supportᶜ.card := by
      have hd : Disjoint σ.support σ.supportᶜ := Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_compl.mp hj) hi
      rw [← Finset.union_compl σ.support, Finset.prod_union hd, hpairs, hfixed]
    have hσ : σ ^ 2 = 1 := by
      apply Equiv.ext
      intro i
      simpa [pow_two, Equiv.Perm.mul_apply] using hinv i
    have hsign : ((↑(Equiv.Perm.sign σ) : ℤ) : ℝ) = (-1)^s.card := by
      rw [Equiv.Perm.sign_of_pow_two_eq_one hσ, Equiv.Perm.card_fixedPoints,
        Nat.sub_sub_self σ.sum_cycleType_le, Equiv.Perm.sum_cycleType, hscard]
      simp
    rw [stagPermScalar, hsign, hprod, ← mul_assoc, ← mul_pow]
    norm_num
    positivity
  · push Not at hNZ
    obtain ⟨i,hi⟩ := hNZ
    rw [stagPermScalar, Finset.prod_eq_zero (f := fun j => staggeredEntryScalar m (σ j) j) (Finset.mem_univ i) hi, mul_zero]

private theorem stagPermTerm_eq (m : ℝ) (σ : Equiv.Perm (Site4D L)) :
    (↑(Equiv.Perm.sign σ) : LinkFourier (Link4D L)) *
      ∏ i, staggeredFourierMatrix m (σ i) i =
      AddMonoidAlgebra.single (stagPermFrequency σ) (stagPermScalar m σ : ℂ) := by
  classical
  simp_rw [staggeredFourierMatrix]
  rw [AddMonoidAlgebra.prod_single]
  rw [show (↑(Equiv.Perm.sign σ) : LinkFourier (Link4D L)) =
      algebraMap ℂ _ (↑(Equiv.Perm.sign σ) : ℂ) by simp]
  change AddMonoidAlgebra.single 0 _ * AddMonoidAlgebra.single _ _ = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add]
  congr 1
  simp [stagPermScalar]

private theorem stagPermTerm_coeff_nonneg (hL : ∀ μ, 4 ≤ L μ) (m : ℝ) (hm : 0 ≤ m)
    (σ : Equiv.Perm (Site4D L)) :
    0 ≤ (((↑(Equiv.Perm.sign σ) : LinkFourier (Link4D L)) *
      ∏ i, staggeredFourierMatrix m (σ i) i).coeff 0).re := by
  classical
  rw [stagPermTerm_eq]
  by_cases h : stagPermFrequency σ=0
  · simpa [h] using stagPermScalar_nonneg hL m hm σ h
  · simp [h]

/-- A restricted determinant keeps only the chosen entries. -/
private def staggeredRestricted (m : ℝ) (allow : Site4D L → Site4D L → Prop) :
    Matrix (Site4D L) (Site4D L) (LinkFourier (Link4D L)) := by
  classical
  exact fun x y => if allow x y then staggeredFourierMatrix m x y else 0

private theorem staggeredRestricted_coeff_le (hL : ∀ μ, 4 ≤ L μ) (m : ℝ) (hm : 0 ≤ m)
    (allow : Site4D L → Site4D L → Prop) :
    ((staggeredRestricted m allow).det.coeff 0).re ≤ ((staggeredFourierMatrix (L := L) m).det.coeff 0).re := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply']
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Complex.re_sum]
  apply Finset.sum_le_sum
  intro σ _
  by_cases h : ∀ i, allow (σ i) i
  · simp [staggeredRestricted, h]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    rw [Finset.prod_eq_zero (f := fun j => staggeredRestricted m allow (σ j) j) (Finset.mem_univ i) (show staggeredRestricted m allow (σ i) i=0 by
      simp [staggeredRestricted,hi]), mul_zero]
    simpa using stagPermTerm_coeff_nonneg hL m hm σ

end Dimer


section Matching

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private abbrev EvenTemporalSite (L : Fin 4 → ℕ) :=
  {x : Site4D L // (x 0).val % 2=0}

private theorem temporal_shift_parity (hL : ∀ μ, 4 ≤ L μ) (he : 2 ∣ L 0)
    (x : Site4D L) : ((shiftSite x 0) 0).val % 2 = (x 0).val % 2 + 1 - 2*((x 0).val % 2) := by
  have hlt : 1 < L 0 := by have := hL 0; omega
  let _ : Fact (1 < L 0) := ⟨hlt⟩
  have hv : ((shiftSite x 0) 0).val = ((x 0).val+1) % L 0 := by
    simp [shiftSite, ZMod.val_add, ZMod.val_one]
  rw [hv, Nat.mod_mod_of_dvd _ he]
  omega

private theorem temporal_shift_even_iff (hL : ∀ μ, 4 ≤ L μ) (he : 2 ∣ L 0)
    (x : Site4D L) : ((shiftSite x 0) 0).val % 2=0 ↔ (x 0).val % 2≠0 := by
  have hh := temporal_shift_parity hL he x
  omega

/-- A true perfect matching in the temporal direction; each even
temporal site is paired with its one-step forward neighbour. -/
private def temporalPairEquiv (hL : ∀ μ, 4 ≤ L μ) (he : 2 ∣ L 0) :
    Fin 2 × EvenTemporalSite L ≃ Site4D L where
  toFun p := if p.1=0 then p.2.1 else shiftSite p.2.1 0
  invFun x := if hx : (x 0).val % 2=0 then (0,⟨x,hx⟩) else
    (1,⟨(Wegner.shiftEquiv (L := L) 0).symm x, by
      have hq := (temporal_shift_even_iff hL he ((Wegner.shiftEquiv (L := L) 0).symm x))
      rw [← Wegner.shiftEquiv_apply, Equiv.apply_symm_apply] at hq
      by_contra hn
      exact hx (hq.mpr hn)⟩)
  left_inv := by
    rintro ⟨i,x⟩
    fin_cases i
    · simp [x.2]
    · have hnot : ¬ ((shiftSite x.1 0) 0).val % 2=0 := by
        rw [temporal_shift_even_iff hL he]; simp [x.2]
      have hp : ((Wegner.shiftEquiv (L := L) 0 x.1) 0).val % 2=1 := by
        rw [Wegner.shiftEquiv_apply]
        omega
      simp [hp, ← Wegner.shiftEquiv_apply]
  right_inv := by
    intro x
    by_cases hx : (x 0).val % 2=0
    · simp [hx]
    · simp [hx, ← Wegner.shiftEquiv_apply]

private theorem temporalPairEquiv_zero (hL : ∀ μ, 4 ≤ L μ) (he : 2 ∣ L 0)
    (x : EvenTemporalSite L) : temporalPairEquiv hL he (0,x) = x.1 := rfl

private theorem temporalPairEquiv_one (hL : ∀ μ, 4 ≤ L μ) (he : 2 ∣ L 0)
    (x : EvenTemporalSite L) : temporalPairEquiv hL he (1,x) = shiftSite x.1 0 := rfl

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredPairDet (hL : ∀ μ, 4 ≤ L μ) (m : ℝ) (x : Site4D L) :
    Matrix.det (Matrix.of fun i j : Fin 2 =>
      staggeredFourierMatrix m (if i=0 then x else shiftSite x 0)
        (if j=0 then x else shiftSite x 0) : Matrix (Fin 2) (Fin 2) (LinkFourier (Link4D L))) =
      algebraMap ℂ _ ((m^2+1/4 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  norm_num
  unfold staggeredFourierMatrix
  rw [staggeredEntryFrequency_diag, staggeredEntryFrequency_diag, staggeredEntryScalar_diag,
    staggeredEntryScalar_diag, staggeredEntryFrequency_forward hL,
    staggeredEntryFrequency_swap x (shiftSite x 0), staggeredEntryFrequency_forward hL,
    staggeredEntryScalar_skew hL m (show x ≠ shiftSite x 0 from (shift_ne_self hL x 0).symm)]
  simp only [AddMonoidAlgebra.single_mul_single, add_zero, add_neg_cancel, ← AddMonoidAlgebra.single_sub]
  rw [← AddMonoidAlgebra.single_add]
  change AddMonoidAlgebra.single (0 : Link4D L → ℤ) (_ : ℂ) =
    AddMonoidAlgebra.single 0 (_ : ℂ)
  congr 1
  have hc := staggeredEntryScalar_adjacent_sq hL m (Or.inl ⟨0,rfl⟩ : adjacent x (shiftSite x 0))
  push_cast
  have hcC := congrArg Complex.ofReal hc
  push_cast at hcC
  linear_combination hcC

private theorem temporalRestricted_det (hL : ∀ μ, 4 ≤ L μ) (he : 2 ∣ L 0) (m : ℝ) :
    (staggeredRestricted m (fun x y => ((temporalPairEquiv hL he).symm x).2 =
      ((temporalPairEquiv hL he).symm y).2)).det =
      algebraMap ℂ (LinkFourier (Link4D L))
        (((m^2+1/4)^(Fintype.card (Site4D L)/2) : ℝ) : ℂ) := by
  classical
  let e := temporalPairEquiv hL he
  let M : EvenTemporalSite L → Matrix (Fin 2) (Fin 2) (LinkFourier (Link4D L)) :=
    fun x i j => staggeredFourierMatrix m (e (i,x)) (e (j,x))
  have hm : Matrix.reindex e.symm e.symm
      (staggeredRestricted m (fun x y => (e.symm x).2 = (e.symm y).2)) = Matrix.blockDiagonal M := by
    apply Matrix.ext
    rintro ⟨i,x⟩ ⟨j,y⟩
    rw [Matrix.blockDiagonal_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, staggeredRestricted,
      Equiv.symm_apply_apply, M]
    split <;> simp_all
  change (staggeredRestricted m (fun x y => (e.symm x).2 = (e.symm y).2)).det = _
  rw [← Matrix.det_reindex_self e.symm, hm, Matrix.det_blockDiagonal]
  have hdet (x : EvenTemporalSite L) : (M x).det = algebraMap ℂ _ ((m^2+1/4 : ℝ) : ℂ) := by
    apply (Eq.trans _ (staggeredPairDet hL m x.1))
    congr 1
  simp_rw [hdet, Finset.prod_const, Finset.card_univ]
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fin] at hc
  rw [show Fintype.card (Site4D L)/2=Fintype.card (EvenTemporalSite L) by omega]
  rw [← map_pow, ← Complex.ofReal_pow]

private theorem staggered_zero_coeff_lower (hL : ∀ μ, 4 ≤ L μ) (he : 2 ∣ L 0)
    (m : ℝ) (hm : 0 ≤ m) :
    (m^2+1/4)^(Fintype.card (Site4D L)/2) ≤ ((staggeredFourierMatrix (L := L) m).det.coeff 0).re := by
  have h := staggeredRestricted_coeff_le hL m hm
    (fun x y => ((temporalPairEquiv hL he).symm x).2 = ((temporalPairEquiv hL he).symm y).2)
  rw [temporalRestricted_det hL he] at h
  change ((AddMonoidAlgebra.single 0 (((m^2+1/4)^(Fintype.card (Site4D L)/2) : ℝ) : ℂ)).coeff 0).re ≤ _ at h
  simpa only [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same,Complex.ofReal_re] using h

/-- Under the even-torus condition the actual staggered real weight is
the modulus power, including zero mass. -/
theorem staggered_weight_norm (hEven : ∀ μ, 2 ∣ L μ) (Nf : ℕ) (m e₀ : ℝ) (hm : 0 ≤ m)
    (A : NoncompactGaugeConfig L) :
    ((staggeredDiracMatrix L m e₀ A).det^Nf).re =
      ‖(staggeredDiracMatrix L m e₀ A).det‖^Nf := by
  rw [← staggeredDet_real hEven m e₀ A, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (staggeredDet_nonneg hEven m e₀ hm A)]

/-- Exact monomer-dimer restriction and Jensen for the frozen partition. -/
theorem staggeredCompactHaarPartition_monomerDimer_lower (hL : ∀ μ, 4 ≤ L μ)
    (hEven : ∀ μ, 2 ∣ L μ) (Nf : ℕ) (_hN : 1 ≤ Nf) (m₀ : ℝ) (hm : 0 ≤ m₀) :
    (m₀^2+1/4)^(Nf*(Fintype.card (Site4D L)/2)) ≤ staggeredCompactHaarPartition L Nf m₀ := by
  rw [staggeredCompactHaarPartition, ← fullAngleProduct_integral_real]
  have h := linkFourier_coeff_norm_pow_le_integral (staggeredFourierMatrix (L := L) m₀).det 0 Nf
  have he (θ : NoncompactGaugeConfig L) :
      linkFourierEval θ (staggeredFourierMatrix (L := L) m₀).det =
        (staggeredDiracMatrix L m₀ 1 θ).det := by
    rw [RingHom.map_det]
    change ((staggeredFourierMatrix m₀).map (linkFourierEval θ)).det = _
    rw [staggeredFourierMatrix_eval hL]
  simp_rw [he, ← staggered_weight_norm hEven Nf m₀ 1 hm] at h
  rw [mul_comm Nf, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) ((staggered_zero_coeff_lower hL (hEven 0) m₀ hm).trans
    (Complex.re_le_norm _)) Nf).trans h

theorem staggeredCompactHaarPartition_positive (hL : ∀ μ, 4 ≤ L μ)
    (hEven : ∀ μ, 2 ∣ L μ) (Nf : ℕ) (hN : 1 ≤ Nf) (m₀ : ℝ) (hm : 0 ≤ m₀) :
    0 < staggeredCompactHaarPartition L Nf m₀ :=
  lt_of_lt_of_le (by positivity : 0 < (m₀^2+1/4)^(Nf*(Fintype.card (Site4D L)/2)))
    (staggeredCompactHaarPartition_monomerDimer_lower hL hEven Nf hN m₀ hm)

end Matching


section UpperBound

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredScalar_sq_le_rows (hL : ∀ μ, 4 ≤ L μ) (m : ℝ)
    (x y : Site4D L) :
    staggeredEntryScalar m x y ^ 2 ≤ (if x=y then m^2 else 0) +
      ∑ μ : Fin 4, ((if y=shiftSite x μ then 1/4 else 0)+(if x=shiftSite y μ then 1/4 else 0)) := by
  let f := fun μ : Fin 4 => (if y=shiftSite x μ then (1/4:ℝ) else 0) +
    (if x=shiftSite y μ then 1/4 else 0)
  have hn (μ : Fin 4) : 0 ≤ f μ := by unfold f; positivity
  change staggeredEntryScalar m x y ^ 2 ≤ (if x=y then m^2 else 0) + ∑ μ, f μ
  by_cases he : x=y
  · subst y
    rw [staggeredEntryScalar_diag, ite_eq_left rfl]
    linarith [Finset.sum_nonneg (fun μ _ => hn μ : ∀ μ ∈ Finset.univ, 0 ≤ f μ)]
  · rw [ite_eq_right he, zero_add]
    by_cases ha : adjacent x y
    · rw [staggeredEntryScalar_adjacent_sq hL m ha]
      rcases ha with ⟨μ,hμ⟩ | ⟨μ,hμ⟩
      · have hh := Finset.single_le_sum (f := f) (fun ν _ => hn ν) (Finset.mem_univ μ)
        exact (show (1/4:ℝ) ≤ f μ by unfold f; rw [ite_eq_left hμ]; split <;> norm_num).trans hh
      · have hh := Finset.single_le_sum (f := f) (fun ν _ => hn ν) (Finset.mem_univ μ)
        exact (show (1/4:ℝ) ≤ f μ by unfold f; rw [ite_eq_left hμ]; split <;> norm_num).trans hh
    · rw [staggeredEntryScalar_none m he ha, zero_pow (by decide)]
      exact Finset.sum_nonneg fun μ _ => hn μ

private theorem staggered_row_energy (hL : ∀ μ, 4 ≤ L μ) (m : ℝ)
    (θ : NoncompactGaugeConfig L) (x : Site4D L) :
    (∑ y : Site4D L, ‖staggeredDiracMatrix L m 1 θ x y‖^2) ≤ m^2+4 := by
  classical
  have he (y : Site4D L) :
      ‖staggeredDiracMatrix L m 1 θ x y‖^2 = staggeredEntryScalar m x y ^ 2 := by
    rw [← staggeredFourierMatrix_eval hL, Matrix.map_apply, staggeredFourierMatrix,
      linkFourierEval_single, norm_mul, linkFourierChar_norm, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  simp_rw [he]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Site4D L)))
    (fun y _ => staggeredScalar_sq_le_rows hL m x y)
  refine h.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  have hsum (μ : Fin 4) :
      (∑ y : Site4D L, ((if y=shiftSite x μ then (1/4:ℝ) else 0)+
        (if x=shiftSite y μ then 1/4 else 0))) = 1/2 := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    let y₀ := (Wegner.shiftEquiv (L := L) μ).symm x
    have hy : shiftSite y₀ μ = x := (Wegner.shiftEquiv μ).apply_symm_apply x
    rw [Finset.sum_eq_single y₀]
    · simp [hy]; norm_num
    · intro y _ hne
      have hh : x ≠ shiftSite y μ := by
        intro hh
        apply hne
        exact (Wegner.shiftEquiv μ).injective (hh.symm.trans hy.symm)
      simp [hh]
    · simp
  simp_rw [hsum]
  norm_num [Finset.sum_const, Fintype.card_fin]

private theorem det_norm_sq_le_of_energy {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (D : Matrix S S ℂ) (B : ℝ) (_hB : 0 ≤ B)
    (hrow : ∀ x, ∑ y : S, ‖D x y‖^2 ≤ B) :
    ‖D.det‖^2 ≤ B^(Fintype.card S) := by
  classical
  let G := D * Dᴴ
  have hG : G.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose D
  let e := hG.isHermitian.eigenvalues
  have he : ∀ i, 0 ≤ e i := hG.eigenvalues_nonneg
  have hdet : ‖D.det‖^2 = ∏ i : S, e i := by
    have hz : G.det = (‖D.det‖^2 : ℝ) := by
      rw [show G=D*Dᴴ by rfl, Matrix.det_mul, Matrix.det_conjTranspose,
        Complex.star_def, Complex.mul_conj']
      norm_cast
    have hh := hG.isHermitian.det_eq_prod_eigenvalues
    rw [hz] at hh
    change ((‖D.det‖^2 : ℝ) : ℂ) = ∏ i : S, (e i : ℂ) at hh
    have hcast := map_prod Complex.ofRealHom e Finset.univ
    change ((∏ i : S, e i : ℝ) : ℂ) = ∏ i : S, (e i : ℂ) at hcast
    rw [← hcast] at hh
    exact Complex.ofReal_injective hh
  have htrace : (∑ i : S, e i) ≤ (Fintype.card S : ℝ)*B := by
    have htr : G.trace = ((∑ x : S, ∑ y : S, ‖D x y‖^2 : ℝ) : ℂ) := by
      unfold G Matrix.trace
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def, Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow]
    have hz := hG.isHermitian.trace_eq_sum_eigenvalues
    rw [htr] at hz
    have hr := congrArg Complex.re hz
    simp only [Complex.ofReal_re, Complex.re_sum] at hr
    change (∑ x : S, ∑ y : S, ‖D x y‖ ^ 2) = (∑ i : S, e i) at hr
    rw [← hr]
    exact (Finset.sum_le_sum fun i _ => hrow i).trans_eq (by simp)
  have hn : 0 < (Fintype.card S : ℝ) := by positivity
  have hg := Real.geom_mean_le_arith_mean Finset.univ (fun _ : S => (1:ℝ)) e
    (fun _ _ => zero_le_one) (by simpa using hn) (fun i _ => he i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul] at hg
  have hg' : (∏ i : S, e i) ^ (Fintype.card S : ℝ)⁻¹ ≤ B :=
    hg.trans ((div_le_iff₀ hn).2 (by simpa [mul_comm] using htrace))
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => he i) _) hg'
    (Fintype.card S)
  rw [Real.rpow_inv_natCast_pow (Finset.prod_nonneg fun i _ => he i) Fintype.card_ne_zero] at hp
  rw [hdet]
  exact hp

private theorem staggered_det_upper (hL : ∀ μ, 4 ≤ L μ) (hEven : ∀ μ, 2 ∣ L μ)
    (m : ℝ) (θ : NoncompactGaugeConfig L) :
    ‖(staggeredDiracMatrix L m 1 θ).det‖ ≤ (m^2+4)^(Fintype.card (Site4D L)/2) := by
  have h := det_norm_sq_le_of_energy (staggeredDiracMatrix L m 1 θ) (m^2+4)
    (by positivity) (staggered_row_energy hL m θ)
  have hc := Fintype.card_congr (temporalPairEquiv hL (hEven 0))
  rw [Fintype.card_prod, Fintype.card_fin] at hc
  rw [show Fintype.card (Site4D L)=Fintype.card (Site4D L)/2*2 by omega, pow_mul] at h
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h

/-- Pointwise modulus bound used by the zero-mode average and the
actual relative-density comparison. -/
theorem staggered_weight_upper (hL : ∀ μ, 4≤L μ) (hEven : ∀ μ, 2∣L μ)
    (Nf : ℕ) (m : ℝ) (hm : 0≤m) (θ : NoncompactGaugeConfig L) :
    |staggeredFermionWeight Nf m 1 θ|≤(m^2+4)^(Nf*(Fintype.card (Site4D L)/2)) := by
  unfold staggeredFermionWeight
  rw [staggered_weight_norm hEven Nf m 1 hm,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
    mul_comm Nf,pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (staggered_det_upper hL hEven m θ) Nf

theorem staggeredZeroModeAverage_upper (hL : ∀ μ, 4 ≤ L μ) (hEven : ∀ μ, 2 ∣ L μ)
    (Nf : ℕ) (m₀ : ℝ) (hm : 0 ≤ m₀) :
    staggeredZeroModeAverage L Nf m₀ ≤ (m₀^2+4)^(Nf*(Fintype.card (Site4D L)/2)) := by
  unfold staggeredZeroModeAverage
  have he := fullAngleProduct_integral_real (ι := Fin 4) (fun φ =>
    ((staggeredDiracMatrix L m₀ 1 (fun p => φ p.2 / (L p.2 : ℝ))).det ^ Nf).re)
  simp only [Fintype.card_fin] at he
  rw [← he]
  let A : (Fin 4 → ℝ) → NoncompactGaugeConfig L := fun φ p => φ p.2 / (L p.2 : ℝ)
  have hA : Continuous A := by unfold A; fun_prop
  let f := fun φ => staggeredFermionWeight (L := L) Nf m₀ 1 (A φ)
  have hf : Integrable f (fullAngleProduct (Fin 4)) := by
    obtain ⟨B,hB⟩ := staggeredFermionWeight_bounded (L := L) Nf m₀ 1
    exact fullAngleProduct_integrable_of_continuous_bound
      ((continuous_staggeredFermionWeight Nf m₀ 1).comp hA) ⟨B,fun φ => hB (A φ)⟩
  have hb (φ : Fin 4 → ℝ) : f φ ≤ (m₀^2+4)^(Nf*(Fintype.card (Site4D L)/2)) := by
    rw [show f φ=((staggeredDiracMatrix L m₀ 1 (A φ)).det^Nf).re by rfl,
      staggered_weight_norm hEven Nf m₀ 1 hm, mul_comm Nf, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (staggered_det_upper hL hEven m₀ (A φ)) Nf
  have h := integral_mono hf (integrable_const ((m₀^2+4)^(Nf*(Fintype.card (Site4D L)/2)))) hb
  simpa [f,A,staggeredFermionWeight] using h

end UpperBound


section StaggeredFlatWitness

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private def temporalAngularDirection (μ : Fin 4) : ℤ := if μ=0 then 1 else 0

private theorem temporalAngularDegree_stagPerm (σ : Equiv.Perm (Site4D L)) :
    angularDegree (fun p : Link4D L => temporalAngularDirection p.2) (stagPermFrequency σ) =
      ∑ x : Site4D L, ((if σ (shiftSite x 0)=x then 1 else 0) -
        (if σ x=shiftSite x 0 then 1 else 0)) := by
  unfold angularDegree
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp [temporalAngularDirection, stagPermFrequency_apply]

private def temporalForwardPerm (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Equiv.Perm (Site4D L) := (Wegner.shiftEquiv 0).symm

private theorem temporalForwardPerm_apply_shift (x : Site4D L) :
    temporalForwardPerm L (shiftSite x 0)=x := (Wegner.shiftEquiv 0).symm_apply_apply x

private theorem temporalForwardPerm_not_forward (hL : ∀ μ, 4 ≤ L μ) (x : Site4D L) :
    temporalForwardPerm L x ≠ shiftSite x 0 := by
  intro h
  have hx : shiftSite (temporalForwardPerm L x) 0=x := (Wegner.shiftEquiv 0).apply_symm_apply x
  rw [h] at hx
  exact shift_no_reverse hL x 0 0 hx

private theorem temporalForward_degree (hL : ∀ μ, 4 ≤ L μ) :
    angularDegree (fun p : Link4D L => temporalAngularDirection p.2)
      (stagPermFrequency (temporalForwardPerm L))=Fintype.card (Site4D L) := by
  rw [temporalAngularDegree_stagPerm]
  simp [temporalForwardPerm_apply_shift, temporalForwardPerm_not_forward hL]

private theorem temporalForward_unique (σ : Equiv.Perm (Site4D L))
    (h : (Fintype.card (Site4D L) : ℤ) ≤
      angularDegree (fun p : Link4D L => temporalAngularDirection p.2) (stagPermFrequency σ)) :
    σ=temporalForwardPerm L := by
  rw [temporalAngularDegree_stagPerm] at h
  have hall (x : Site4D L) : σ (shiftSite x 0)=x := by
    by_contra hn
    let f := fun y : Site4D L => (if σ (shiftSite y 0)=y then (1:ℤ) else 0) -
      (if σ y=shiftSite y 0 then 1 else 0)
    have hf (y : Site4D L) : f y ≤ 1 := by unfold f; split <;> split <;> omega
    have hx : f x < 1 := by unfold f; rw [ite_eq_right hn]; split <;> omega
    have hh := Finset.sum_lt_sum (s := Finset.univ) (f := f) (g := fun _ => (1:ℤ))
      (fun y _ => hf y) ⟨x,Finset.mem_univ x,hx⟩
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hh
    exact (not_lt_of_ge h) hh
  apply Equiv.ext
  intro x
  let y := temporalForwardPerm L x
  have hy : shiftSite y 0=x := (Wegner.shiftEquiv 0).apply_symm_apply x
  have hh := hall y
  rw [hy] at hh
  exact hh

private theorem temporalForward_high_coeff (m : ℝ) (n : Link4D L → ℤ)
    (hd : angularDegree (fun p : Link4D L => temporalAngularDirection p.2) n =
      (Fintype.card (Site4D L) : ℤ)) :
    (staggeredFourierMatrix (L := L) m).det.coeff n =
      (AddMonoidAlgebra.single (stagPermFrequency (temporalForwardPerm L))
        (stagPermScalar m (temporalForwardPerm L) : ℂ)).coeff n := by
  classical
  rw [Matrix.det_apply']
  simp_rw [stagPermTerm_eq, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single (temporalForwardPerm L)]
  · intro σ _ hn
    have hne : stagPermFrequency σ ≠ n := by
      intro hf
      apply hn
      exact temporalForward_unique σ (by rw [hf,hd])
    simp [hne]
  · simp

private theorem temporalForward_coefficient_ne_zero (hL : ∀ μ, 4 ≤ L μ) (m : ℝ) :
    (staggeredFourierMatrix (L := L) m).det.coeff
      (stagPermFrequency (temporalForwardPerm L)) ≠ 0 := by
  rw [temporalForward_high_coeff m _ (temporalForward_degree hL)]
  simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same,Complex.ofReal_ne_zero,stagPermScalar]
  apply mul_ne_zero
  · exact_mod_cast Units.ne_zero (Equiv.Perm.sign (temporalForwardPerm L))
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hx : shiftSite (temporalForwardPerm L i) 0=i := (Wegner.shiftEquiv 0).apply_symm_apply i
    have hh := staggeredEntryScalar_adjacent_sq hL m (Or.inl ⟨0,hx.symm⟩ :
      adjacent (temporalForwardPerm L i) i)
    exact fun he => by rw [he,zero_pow (by decide)] at hh; norm_num at hh

theorem exists_staggered_flat_interior_positive (hL : ∀ μ, 4 ≤ L μ) (hEven : ∀ μ, 2 ∣ L μ)
    (Nf : ℕ) (m₀ e₀ : ℝ) (hm : 0≤m₀) (he : 0<e₀) :
    ∃ a : Fin 4 → ℝ,
      (fun p : Link4D L => a p.2/e₀) ∈ interior (zeroModeDomain L e₀) ∧
      0 < ((staggeredDiracMatrix L m₀ e₀ (fun p => a p.2/e₀)).det^Nf).re := by
  let p := (staggeredFourierMatrix (L := L) m₀).det
  let w := stagPermFrequency (temporalForwardPerm L)
  obtain ⟨a,ha,hn⟩ := linkFourier_exists_flatAngle p w temporalAngularDirection
    (fun μ => by unfold temporalAngularDirection; split <;> omega)
    (temporalForward_coefficient_ne_zero hL m₀)
    (fun n hn hd => by
      have hw := temporalForward_degree (L := L) hL
      change angularDegree (fun p : Link4D L => temporalAngularDirection p.2) n =
        angularDegree (fun p : Link4D L => temporalAngularDirection p.2) w at hd
      rw [show angularDegree (fun p : Link4D L => temporalAngularDirection p.2) w =
        Fintype.card (Site4D L) from hw] at hd
      by_contra hne
      apply Finsupp.mem_support_iff.mp hn
      rw [temporalForward_high_coeff m₀ n hd]
      simp [w,hne])
  refine ⟨a,flatAngle_mem_interior e₀ he a ha,?_⟩
  rw [flatAngle_staggered_eq m₀ e₀ he, staggered_weight_norm hEven Nf m₀ 1 hm]
  have hd : (staggeredDiracMatrix L m₀ 1 (fun r => a r.2)).det ≠ 0 := by
    unfold p at hn
    rw [RingHom.map_det] at hn
    change ((staggeredFourierMatrix m₀).map (linkFourierEval (fun r => a r.2))).det ≠ 0 at hn
    rw [staggeredFourierMatrix_eval hL] at hn
    exact hn
  positivity

theorem exists_staggered_interior_positive (hL : ∀ μ, 4 ≤ L μ) (hEven : ∀ μ, 2 ∣ L μ)
    (Nf : ℕ) (m₀ e₀ : ℝ) (hm : 0≤m₀) (he : 0<e₀) :
    ∃ A ∈ interior (zeroModeDomain L e₀), 0 < ((staggeredDiracMatrix L m₀ e₀ A).det^Nf).re := by
  obtain ⟨a,ha,hp⟩ := exists_staggered_flat_interior_positive hL hEven Nf m₀ e₀ hm he
  exact ⟨fun p => a p.2/e₀,ha,hp⟩

end StaggeredFlatWitness

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
