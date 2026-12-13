import TruthMines.CubicMoment.Residues
import TruthMines.CubicMoment.Fibers
import Mathlib.NumberTheory.Bertrand

/-! # Large level sets give large residue classes with small coordinate fibers -/

open Filter Finset
open scoped Classical
noncomputable section
namespace CubicMoment

structure Rep (B U n : ℕ) (x : Triple) : Prop where
  box : Box B x
  prim : Primitive x
  eq : cubes x = n
  far : Long U x

def Few (K j : ℕ) :=
  ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, ∀ s : Finset Triple, (∀ x ∈ s, Rep (X^K) (X^j) n x) →
    #s ≤ X ^ (2*(K-j)+6)

structure Cluster (K j : ℕ) where
  X : ℕ
  p : ℕ
  n : ℕ
  pts : Finset Triple
  pos : 2 ≤ X
  prime : p.Prime
  large : X^(K-j+1) < p
  many : X^2 < #pts
  rep : ∀ x ∈ pts, Rep (X^K) (X^j) n x
  thin : ∀ i t, #{x ∈ pts | x i = t} ≤ X
  near : ∀ x ∈ pts, ∀ y ∈ pts, ∀ i, (p:ℤ) ∣ (x i:ℤ) - y i

variable {K j : ℕ}

lemma Cluster.nonempty (c : Cluster K j) : c.pts.Nonempty :=
  card_pos.mp ((Nat.zero_le _).trans_lt c.many)

lemma clusters (h : ¬ Few K j) (M : ℕ) :
    ∃ c : Cluster K j, M ≤ c.X := by
  by_contra! hM
  apply h
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 4,limit_divisors K]
    with X hX hx hd n s hs
  by_contra! he
  have hp : 0 < X := by omega
  obtain ⟨p,hp',hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (X^(K-j+1)) (by positivity)
  have he' : X^2 * (3*p^2) < #s := by
    refine lt_of_le_of_lt ?_ he
    calc
      _ ≤ X^2 * (3*(2*X^(K-j+1))^2) := by gcongr
      _ = 12 * X^(2*(K-j)+4) := by
        rw [show 2*(K-j)+4 = 2+(K-j+1)*2 by omega,pow_add X 2,pow_mul X (K-j+1)]
        ring
      _ ≤ X^2 * X^(2*(K-j)+4) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by rw [← pow_add]; congr 1; omega
  obtain ⟨t,ht,ht',heq⟩ := large_class hp' (fun x hx => (hs x hx).eq) he'
  have hr (x) (hx : x ∈ t) := hs x (ht hx)
  let c : Cluster K j := ⟨X,p,n,t,by omega,hp',hl,ht',hr,
    fibers hd (fun x hx => ⟨(hr x hx).box,(hr x hx).eq⟩),heq⟩
  exact (hM c).not_ge hX

end CubicMoment
