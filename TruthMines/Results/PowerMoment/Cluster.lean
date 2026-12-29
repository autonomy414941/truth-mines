module

public import TruthMines.Results.PowerMoment.Residues
public import TruthMines.Results.PowerMoment.Fibers
public import Mathlib.NumberTheory.Bertrand

/-! # Large level sets give large residue classes with small coordinate fibers -/

@[expose] public section

open Filter Finset
open scoped Classical
noncomputable section
namespace PowerMoment

structure Rep (ℓ B U n : ℕ) (x : Triple) : Prop where
  box : Box B x
  prim : Primitive x
  eq : sumPow ℓ x = n
  far : Long ℓ U x

def Few (ℓ K j : ℕ) :=
  ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, ∀ s : Finset Triple, (∀ x ∈ s, Rep ℓ (X^K) (X^j) n x) →
    #s ≤ X ^ (2*(K-j)+6)

structure Cluster (ℓ K j : ℕ) where
  degree : 3 ≤ ℓ
  X : ℕ
  p : ℕ
  n : ℕ
  pts : Finset Triple
  pos : 2 ≤ X
  prime : p.Prime
  large : X^(K-j+1) < p
  many : X^2 < #pts
  rep : ∀ x ∈ pts, Rep ℓ (X^K) (X^j) n x
  thin : ∀ i t, #{x ∈ pts | x i = t} ≤ X
  near : ∀ x ∈ pts, ∀ y ∈ pts, ∀ i, (p:ℤ) ∣ (x i:ℤ) - y i

variable {ℓ K j : ℕ}

lemma clusters (hℓ : 3 ≤ ℓ) (h : ¬ Few ℓ K j) (M : ℕ) :
    ∃ c : Cluster ℓ K j, M ≤ c.X := by
  by_contra! hM
  apply h
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (4*ℓ),fibers hℓ K]
    with X hX hx hd n s hs
  by_contra! he
  have hp : 0 < X := by omega
  obtain ⟨p,hp',hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (X^(K-j+1)) (by positivity)
  have he' : X^2 * (ℓ*p^2) < #s := by
    refine lt_of_le_of_lt ?_ he
    calc
      _ ≤ X^2 * (ℓ*(2*X^(K-j+1))^2) := by gcongr
      _ = 4*ℓ * X^(2*(K-j)+4) := by
        rw [show 2*(K-j)+4 = 2+(K-j+1)*2 by omega,pow_add X 2,pow_mul X (K-j+1)]
        ring
      _ ≤ X^2 * X^(2*(K-j)+4) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by rw [← pow_add]; congr 1; omega
  obtain ⟨t,ht,ht',heq⟩ := large_class (by omega : 0 < ℓ) hp' (fun x hx => (hs x hx).eq) he'
  have hr (x) (hx : x ∈ t) := hs x (ht hx)
  let c : Cluster ℓ K j := ⟨hℓ,X,p,n,t,by omega,hp',hl,ht',hr,
    hd (fun x hx => ⟨(hr x hx).box,(hr x hx).eq⟩),heq⟩
  exact (hM c).not_ge hX

end PowerMoment
