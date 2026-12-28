module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring


/-!
# A finite set covering the possible smaller degrees
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeSparsity

open Finset

variable {N g m n j b : ℕ}

/-- Fix the gcd g and write N = gn. When D divides nj, one recovers m
from D and b. When D divides mj, use v = b(mj/D) and a divisor of vn−v/b. -/
def choices (g n i : ℕ) : Finset ℕ :=
  ((n*i).divisors.biUnion fun D =>
    (D+1).divisors.image fun b => g*((D+1)/b-n)) ∪
  (i.divisors.biUnion fun l => (i*n-l).divisors.image fun m => g*m)

/-- For each fixed gcd, enumerate the shorter of the two ranges. -/
def candidates (N g : ℕ) : Finset ℕ :=
  if g ≤ N.sqrt then (Icc 1 (g-1)).biUnion (choices g (N/g))
  else (Icc 1 N.sqrt).image fun m => g*m

/-- The extra entries cover a zero degree and the divisors of N. -/
def cover (N : ℕ) : Finset ℕ :=
  insert 0 (N.divisors.biUnion fun g => insert g (candidates N g))

private theorem hit_right (hm : 2 ≤ m) (hn : 2 ≤ n) (hb : 0 < b) (hj : 0 < j)
    (hd : ((m+n)*b-1) ∣ n*j) (g : ℕ) : g*m ∈ choices g n j := by
  let D := (m+n)*b-1
  have he : D+1 = (m+n)*b := Nat.sub_add_cancel (Nat.mul_pos (by omega) hb)
  refine mem_union.mpr (.inl (mem_biUnion.mpr ⟨D,Nat.mem_divisors.mpr
    ⟨hd,(Nat.mul_pos (by omega : 0 < n) hj).ne'⟩,mem_image.mpr ⟨b,?_,?_⟩⟩))
  · rw [he]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,(Nat.mul_pos (by omega) hb).ne'⟩
  rw [he, Nat.mul_div_cancel _ hb, Nat.add_sub_cancel]

private theorem hit_left (hm : 2 ≤ m) (hn : 2 ≤ n) (hb : 0 < b) (hj : 0 < j)
    (hd : ((m+n)*b-1) ∣ m*j) (g : ℕ) :
    ∃ i, 0 < i ∧ i < j ∧ g*m ∈ choices g n i := by
  obtain ⟨l,hl⟩ := hd
  have h₁ : 0 < (m+n)*b := Nat.mul_pos (by omega) hb
  have h₂ : 0 < l := Nat.pos_of_mul_pos_left
    (hl ▸ Nat.mul_pos (by omega : 0 < m) hj : 0 < ((m+n)*b-1)*l)
  let i := b*l
  have hi : 0 < i := Nat.mul_pos hb h₂
  have hli : l ≤ i := Nat.le_mul_of_pos_left _ hb
  have hpos : l < i*n := by nlinarith
  have he : m*j+l = m*i+i*n := by
    rw [hl]
    have h₃ := congrArg (fun x => x*l) (Nat.sub_add_cancel (show 1 ≤ (m+n)*b from h₁))
    rw [Nat.add_mul,one_mul] at h₃
    rw [h₃]
    unfold i
    ring
  have hij : i < j := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le m)
    omega
  refine ⟨i,hi,hij,mem_union.mpr (.inr (mem_biUnion.mpr ⟨l,
    Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,hi.ne'⟩,mem_image.mpr ⟨m,?_,rfl⟩⟩))⟩
  refine Nat.mem_divisors.mpr ⟨⟨j-i,?_⟩,(Nat.sub_pos_of_lt hpos).ne'⟩
  rw [Nat.mul_sub]
  omega

theorem mem_cover {a : ℕ} (hN : 0 < N) (ha : a ≤ N)
    (H : ∀ {g m n : ℕ}, 0 < g → 2 ≤ m → 2 ≤ n → m.Coprime n →
        a = g*m → N = g*n →
        ∃ j b : ℕ, 0 < b ∧ b < j ∧ j+2 ≤ g ∧
          (((m+n)*b-1) ∣ m*j ∨ ((m+n)*b-1) ∣ n*j)) :
    a ∈ cover N := by
  rcases (Nat.zero_le a).eq_or_lt with h|h
  · exact mem_insert.mpr (.inl h.symm)
  let g := a.gcd N
  let m := a/g
  let n := N/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ h
  have ha' : a = g*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a N)).symm
  have hN' : N = g*n := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a N)).symm
  have hm : 0 < m := Nat.pos_of_mul_pos_left (ha' ▸ h : 0 < g*m)
  have hmn : m ≤ n := le_of_mul_le_mul_left (by omega : g*m ≤ g*n) hg
  refine mem_insert.mpr (.inr (mem_biUnion.mpr ⟨g,
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a N,hN.ne'⟩,mem_insert.mpr ?_⟩))
  rcases (show 1 ≤ m by omega).eq_or_lt with h₁|h₁
  · left
    rwa [← h₁,mul_one] at ha'
  right
  rw [ha',candidates]
  split_ifs with hs
  · have h₂ : 2 ≤ n := by omega
    obtain ⟨j,b,hb,hbj,hj,hd|hd⟩ := H hg h₁ h₂ (Nat.coprime_div_gcd_div_gcd hg) ha' hN'
    · obtain ⟨i,hi,hij,hh⟩ := hit_left h₁ h₂ hb (hb.trans hbj) hd g
      exact mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨hi,by omega⟩,hh⟩
    exact mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨by omega,by omega⟩,
      hit_right h₁ h₂ hb (hb.trans hbj) hd g⟩
  have hgn : N < g*g := Nat.sqrt_lt.mp (by omega)
  have hng : n < g := lt_of_mul_lt_mul_left (by omega : g*n < g*g) hg.le
  have hn : n ≤ N.sqrt := Nat.le_sqrt.mpr
    ((Nat.mul_le_mul_right _ hng.le).trans_eq hN'.symm)
  exact mem_image.mpr ⟨m,mem_Icc.mpr ⟨hm,hmn.trans hn⟩,rfl⟩

end TruthMines.JacobianDegreeSparsity
