module

public import TruthMines.Results.FesenkoCentralZeros.Statement.Sections

/-!
# Simultaneous lifts of two prime directions
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

variable {A B C : ℤ} {r : ℕ → ℤ} {X p q : ℕ} {P Q : Finset ℕ}

private theorem small_vector (r : ℕ → ℤ) (hp : p.Prime) (hq : q.Prime)
    (hp' : p ≤ 2*X) (hq' : q ≤ 2*X) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a.natAbs ≤ 2*X ∧ b.natAbs ≤ 2*X ∧
      reducesTo r p a b ∧ reducesTo r q a b := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let I := Fin (2*X+1)
  let f (u : I × I) (l : ℕ) : ℤ := u.1.val - r l * u.2.val
  let g : I × I → ZMod p × ZMod q := fun u ↦ ((f u p : ZMod p), (f u q : ZMod q))
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    simp only [I, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    exact (Nat.mul_le_mul hp' hq').trans_lt (by nlinarith))
  let a := (u.1.val : ℤ) - v.1.val
  let b := (u.2.val : ℤ) - v.2.val
  have aux (l : ℕ) (h : (f u l : ZMod l) = (f v l : ZMod l)) : reducesTo r l a b := by
    unfold reducesTo
    rw [show a - r l * b = f u l - f v l by unfold f a b; ring,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]
  have ht (x y : I) : ((x.val : ℤ) - y.val).natAbs ≤ 2*X := by
    have hx := x.isLt
    have hy := y.isLt
    omega
  refine ⟨a, b, ?_, ht _ _, ht _ _, aux _ (congrArg Prod.fst he), aux _ (congrArg Prod.snd he)⟩
  by_contra! h
  apply huv
  exact Prod.ext (Fin.ext (by have := h.1; unfold a at this; omega))
    (Fin.ext (by have := h.2; unfold b at this; omega))

theorem int_prime (hp : p.Prime) : Prime (p : ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by simpa using hp)

theorem avoids (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : ¬(p : ℤ) ∣ q := by
  rw [Int.natCast_dvd_natCast]
  exact (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr hne))

private theorem unit_den {a b : ℤ} (hp : goodRoot A B C X r p)
    (hq : goodRoot A B C X r q) (hne : p ≠ q)
    (ha : a.natAbs ≤ 2*X) (hb : b.natAbs ≤ 2*X) (hb' : b ≠ 0)
    (h1 : reducesTo r p a b) (h2 : reducesTo r q a b) : ¬ (p : ℤ) ∣ b := by
  intro hpb
  have hpa : (p : ℤ) ∣ a := by
    rw [← sub_add_cancel a (r p * b)]
    exact dvd_add h1 (dvd_mul_of_dvd_right hpb _)
  obtain ⟨u, rfl⟩ := hpa
  obtain ⟨v, rfl⟩ := hpb
  have hsmall (t : ℤ) (h : ((p : ℤ)*t).natAbs ≤ 2*X) : t.natAbs ≤ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact Nat.le_of_mul_le_mul_left (h.trans (by nlinarith [hp.2.1] : 2*X ≤ p*2)) hp.1.pos
  have hq' : reducesTo r q u v := by
    unfold reducesTo at h2 ⊢
    rw [show (p : ℤ)*u - r q*(p*v) = p*(u - r q*v) by ring] at h2
    exact ((int_prime hq.1).dvd_or_dvd h2).resolve_left (avoids hq.1 hp.1 hne.symm)
  have hv := hq.2.2.2.2.2 u v (hsmall u ha) (hsmall v hb) hq'
  exact hb' (by rw [hv, mul_zero])

/-- Coordinate bounds and reductions before removing repeated factors. -/
structure Lift (A B C : ℤ) (X : ℕ) (r : ℕ → ℤ) (p q : ℕ) (a b : ℤ) : Prop where
  smallA : a.natAbs ≤ 2*X
  smallB : b.natAbs ≤ 2*X
  unitP : ¬ (p : ℤ) ∣ b
  unitQ : ¬ (q : ℤ) ∣ b
  redP : reducesTo r p a b
  redQ : reducesTo r q a b
  nonzero : binary A B C a b ≠ 0

theorem Lift.swap {a b : ℤ} (h : Lift A B C X r p q a b) : Lift A B C X r q p a b :=
  ⟨h.smallA,h.smallB,h.unitQ,h.unitP,h.redQ,h.redP,h.nonzero⟩

theorem lift_pair (hd : directions A B C X P Q r) (hx : 2 ≤ X)
    (hP : p ∈ P) (hQ : q ∈ Q) : ∃ a b : ℤ, Lift A B C X r p q a b := by
  have hp := hd.2.1 p (mem_union_left _ hP)
  have hq := hd.2.1 q (mem_union_right _ hQ)
  have hn : p ≠ q := fun e ↦ disjoint_left.mp hd.1 hP (e.symm ▸ hQ)
  obtain ⟨a,b,hne,ha,hb,h1,h2⟩ := small_vector r hp.1 hq.1 hp.2.2.1 hq.2.2.1
  have hb' : b ≠ 0 := by
    rintro rfl
    simp only [reducesTo, mul_zero, sub_zero, Int.natCast_dvd] at h1 h2
    have h := Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr
      (hne.resolve_right (not_not.mpr rfl)))) (((Nat.coprime_primes hp.1 hq.1).mpr hn
        ).mul_dvd_of_dvd_of_dvd h1 h2)
    have := Nat.mul_lt_mul_of_lt_of_lt hp.2.1 hq.2.1
    nlinarith
  have up := unit_den hp hq hn ha hb hb' h1 h2
  have uq := unit_den hq hp hn.symm ha hb hb' h2 h1
  exact ⟨a,b,ha,hb,up,uq,h1,h2,hd.2.2 p hP q hQ a b up uq h1 h2⟩

end TruthMines.Results.FesenkoCentralZeros
