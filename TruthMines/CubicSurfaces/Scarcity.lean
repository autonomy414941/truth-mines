import TruthMines.CubicSurfaces.Bezout
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Nonconcentration on plane curves -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {α : Type} (π : α → Plane) (d : ℕ) (s : Finset α)

def locus (p : Curve) := s.filter fun x => eval (π x) p = 0

def Sparse (k : ℕ) : Prop :=
  ∀ p : Curve, Prime p → p.totalDegree ≤ d → k * #(locus π s p) ≤ #s

def traces : Finset (Finset α) :=
  s.powerset.filter fun u => ∃ p : Curve, Prime p ∧ p.totalDegree ≤ d ∧ u = locus π s p

variable {π d s} {k : ℕ}

lemma locus_sub (π : α → Plane) (s : Finset α) (p : Curve) : locus π s p ⊆ s :=
  filter_subset _ _

lemma trace_mem {u : Finset α} (hu : u ∈ traces π d s) :
    u ⊆ s ∧ ∃ p : Curve, Prime p ∧ p.totalDegree ≤ d ∧ u = locus π s p :=
  ⟨mem_powerset.mp (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩

lemma locus_mem (π : α → Plane) (s : Finset α)
    {p : Curve} (hp : Prime p) (hd : p.totalDegree ≤ d) :
    locus π s p ∈ traces π d s :=
  mem_filter.mpr ⟨mem_powerset.mpr (locus_sub π s p),p,hp,hd,rfl⟩

lemma trace_size (h : Sparse π d s k) {u : Finset α} (hu : u ∈ traces π d s) :
    k * #u ≤ #s := by
  obtain ⟨_,p,hp,hd,rfl⟩ := trace_mem hu
  exact h p hp hd

lemma trace_overlap [DecidableEq α] (inj : Set.InjOn π s)
    {u v : Finset α} (hu : u ∈ traces π d s) (hv : v ∈ traces π d s)
    (hne : u ≠ v) : #(u ∩ v) ≤ (2*d+1)^2 := by
  obtain ⟨hs,p,hp,hpd,rfl⟩ := trace_mem hu
  obtain ⟨_,q,hq,hqd,rfl⟩ := trace_mem hv
  have hn : ¬ p ∣ q := by
    intro he
    have ha := ((hp.irreducible.dvd_irreducible_iff_associated hq.irreducible).mp he)
    apply hne
    ext x
    simp only [locus, mem_filter]
    exact and_congr_right fun _ => (ha.map (eval (π x))).eq_zero_iff
  rw [← card_image_of_injOn (f := π) (inj.mono (show ↑(locus π s p ∩ locus π s q) ⊆
    (s : Set α) from fun _ hx => hs (mem_inter.mp hx).1))]
  apply plane_bezout hp hn hpd hqd
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  simp only [mem_inter, locus, mem_filter] at hx
  exact ⟨hx.1.2,hx.2.2⟩

lemma pos_degree {p : Curve} (hp : Prime p) : 1 ≤ p.totalDegree := by
  by_contra! h
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (by omega : p.totalDegree ≤ 0))
  have hz : p.coeff 0 ≠ 0 := fun h => hp.ne_zero (he.trans (by rw [h, map_zero]))
  exact hp.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hz).map C)

lemma Sparse.count (h : Sparse π d s k) (p : Curve) (hp : p ≠ 0) (hd : p.totalDegree ≤ d) :
    k * #(locus π s p) ≤ p.totalDegree * #s := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ p hunit =>
    have hz : locus π s p = ∅ := by
      exact filter_eq_empty_iff.mpr fun x _ => (hunit.map (eval (π x))).ne_zero
    simp [hz]
  | h₃ a p ha hpr ih =>
    rw [totalDegree_mul_of_isDomain hpr.ne_zero ha] at hd ⊢
    have he : locus π s (p*a) ⊆ locus π s p ∪ locus π s a := by
      intro x hx
      simp only [locus, mem_filter, map_mul, mul_eq_zero] at hx
      simp only [locus, mem_union, mem_filter, hx.1, true_and]
      exact hx.2
    have hl := (card_le_card he).trans (card_union_le _ _)
    refine (Nat.mul_le_mul_left k hl).trans ?_
    rw [mul_add, add_mul]
    exact Nat.add_le_add ((h p hpr (by omega)).trans (Nat.le_mul_of_pos_left #s (pos_degree hpr)))
      (ih ha (by omega))

lemma Sparse.avoid (h : Sparse π d s k) (hk : d < k) (hs : 0 < #s)
    (p : Curve) (hp : p ≠ 0) (hd : p.totalDegree ≤ d) :
    ∃ x ∈ s, eval (π x) p ≠ 0 := by
  by_contra! he
  have hc := h.count p hp hd
  rw [show locus π s p = s from filter_true_of_mem he] at hc
  exact (not_lt_of_ge hc) (Nat.mul_lt_mul_of_pos_right (hd.trans_lt hk) hs)

end CubicSurfaces
