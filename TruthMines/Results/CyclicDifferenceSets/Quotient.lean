module

public import TruthMines.Results.CyclicDifferenceSets.PrimeMultiplier

/-!
# A quotient with a prime-size kernel

Write the group as a product of cyclic groups of orders `s` and `q`. When a multiplier
power acts as the identity on the first factor, the translation in that factor vanishes
by summing the first coordinates. On each fiber the resulting affine map has one
fixed point. Taking the product of the displacements from that point shows that
the size of the fiber is zero or one modulo the multiplicative order.
-/

@[expose] public section

namespace TruthMines.Results.CyclicDifferenceSets
open Finset

variable {s q k l n e : ℕ}

theorem IsDifferenceSet.map {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] {D : Finset G} (hd : IsDifferenceSet D k l)
    (f : G ≃+ H) : IsDifferenceSet (D.map f.toEquiv.toEmbedding) k l where
  card := by rw [card_map, hd.card]
  diff t ht := by
    obtain ⟨u, rfl⟩ := f.surjective t
    have hu : u ≠ 0 := by intro h; simp [h] at ht
    rw [← hd.diff u hu]
    simp [mixed, filter_map, Function.comp_def, ← map_sub]

private theorem affine_power {G : Type*} [AddCommGroup G] {D : Finset G} {t : G}
    (ht : ∀ x ∈ D, n • x - t ∈ D) (e : ℕ) :
    ∃ b : G, ∀ x ∈ D, n ^ e • x - b ∈ D := by
  induction e with
  | zero => exact ⟨0, by simp⟩
  | succ e ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨n • b + t, fun x hx => ?_⟩
    simpa only [smul_sub, pow_succ', mul_smul, sub_add_eq_sub_sub] using ht _ (hb x hx)

variable [NeZero s] [NeZero q] {D : Finset (ZMod s × ZMod q)}

/-- The second coordinates in a fiber. -/
def fiber (D : Finset (ZMod s × ZMod q)) (i : ZMod s) : Finset (ZMod q) :=
  univ.filter fun x => (i,x) ∈ D

omit [NeZero s] in
private lemma fiber_card (D : Finset (ZMod s × ZMod q)) (i : ZMod s) :
    (fiber D i).card = (D.filter fun x => x.1 = i).card := by
  apply card_nbij (fun x => (i,x))
  · intro x hx
    simpa [fiber] using hx
  · exact (fun _ _ _ _ h => (Prod.mk.inj h).2)
  · rintro ⟨j,x⟩ hx
    simp only [mem_coe, mem_filter] at hx
    obtain ⟨hx, rfl⟩ := hx
    exact ⟨x, by simpa [fiber], rfl⟩

theorem IsDifferenceSet.moments (hd : IsDifferenceSet D k l) (hk : k = n+l) :
    (∑ i, (fiber D i).card) = k ∧
    (∑ i, (fiber D i).card ^ 2) = n + q*l := by
  constructor
  · have hs := sum_fiberwise D Prod.fst (fun _ => (1 : ℕ))
    simpa [fiber_card, hd.card] using hs
  have hc (t : ZMod q) : mixed D id (0,t) = (if t = 0 then n else 0) + l := by
    rw [hd.count]
    by_cases h : t = 0 <;> simp [h, hk]
  have ht (x : ZMod s × ZMod q) :
      (∑ t : ZMod q, if id x - (0,t) ∈ D then 1 else 0 : ℕ) = (fiber D x.1).card := by
    rw [fiber, card_filter, ← (Equiv.subLeft x.2).sum_comp]
    obtain ⟨i,x⟩ := x
    simp [Prod.mk_sub_mk]
  calc
    _ = ∑ x ∈ D, (fiber D x.1).card := by
      rw [← sum_fiberwise D Prod.fst (fun x => (fiber D x.1).card)]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_const_nat (m := (fiber D i).card) (fun x hx => by rw [(mem_filter.mp hx).2])]
      rw [sq, fiber_card]
    _ = ∑ t : ZMod q, mixed D id (0,t) := by
      simp only [mixed, card_filter (fun x => id x - _ ∈ D)]
      rw [sum_comm (s := univ)]
      simp only [ht]
    _ = _ := by simp [hc, sum_add_distrib, ZMod.card]

private theorem affine_fibers (hd : IsDifferenceSet D k l)
    [Fact n.Prime] (hk : k = n+l) (hl : l < n) (hks : k.Coprime s)
    (hs : (n : ZMod s)^e = 1) (ha : IsUnit ((n : ZMod q)^e)) :
    ∃ b : ZMod q, ∀ i, ∀ x ∈ fiber D i, (n : ZMod q)^e*x - b ∈ fiber D i := by
  obtain ⟨t, ht⟩ := hd.prime_multiplier hk hl
  obtain ⟨⟨c,b⟩, hb⟩ := affine_power ht e
  let f (z : ZMod s × ZMod q) := (z.1 - c, (n : ZMod q)^e * z.2 - b)
  have hf : Set.MapsTo f D D := by
    rintro ⟨i,x⟩ hx
    simpa only [mem_coe, f, Prod.smul_mk, nsmul_eq_mul, Nat.cast_pow, hs, one_mul,
      Prod.mk_sub_mk] using hb (i,x) hx
  have hinj : Set.InjOn f D := by
    rintro ⟨i,x⟩ _ ⟨j,y⟩ _ h
    simpa [f, ha.mul_right_inj] using h
  have hsum : ∑ z ∈ D, (z.1 - c) = ∑ z ∈ D, z.1 :=
    sum_nbij f (fun _ h => hf h) hinj
      (surjOn_of_injOn_of_card_le f hf hinj le_rfl) (fun _ _ => rfl)
  rw [sum_sub_distrib, sum_const, hd.card, nsmul_eq_mul] at hsum
  have hc : c = 0 := ((ZMod.isUnit_iff_coprime k s).mpr hks).mul_right_inj.mp
    (by rw [mul_zero]; exact sub_eq_self.mp hsum)
  refine ⟨b, fun i x hx => ?_⟩
  simpa [f, hc, fiber] using hf (show (i,x) ∈ D by simpa [fiber] using hx)

private theorem affine_card {F : Type*} [Field F] [DecidableEq F] (S : Finset F)
    {a b : F} (ha : a ≠ 0) (hn : a ≠ 1) (hf : ∀ x ∈ S, a*x-b ∈ S) :
    ∃ j : ℕ, S.card = orderOf a * j ∨ S.card = orderOf a * j + 1 := by
  let c := b / (a-1)
  have hc : (a-1)*c = b := mul_div_cancel₀ _ (sub_ne_zero.mpr hn)
  have lin (x : F) : a*x-b-c = a*(x-c) := by
    rw [sub_mul, one_mul] at hc
    rw [← hc]
    ring
  let T := S.erase c
  let f (x : F) := a*x-b
  have hm : Set.MapsTo f T T := by
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    refine mem_erase.mpr ⟨sub_ne_zero.mp ?_, hf _ hx⟩
    unfold f
    rw [lin]
    exact mul_ne_zero ha (sub_ne_zero.mpr hne)
  have hi : Set.InjOn f T := by
    intro x _ y _ h
    exact mul_left_cancel₀ ha (sub_left_inj.mp h)
  have hp : (∏ x ∈ T, a*(x-c)) = ∏ x ∈ T, (x-c) :=
    prod_nbij f (fun _ h => hm h) hi (surjOn_of_injOn_of_card_le f hm hi le_rfl)
      (fun x _ => (lin x).symm)
  rw [prod_mul_distrib, prod_const] at hp
  have hz : (∏ x ∈ T, (x-c)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun x hx => sub_ne_zero.mpr (mem_erase.mp hx).1
  obtain ⟨j,hj⟩ := orderOf_dvd_of_pow_eq_one
    (show a^T.card = 1 from mul_right_cancel₀ hz (hp.trans (one_mul _).symm))
  refine ⟨j, ?_⟩
  rw [← hj]
  by_cases h : c ∈ S
  · exact Or.inr (card_erase_add_one h).symm
  · exact Or.inl (by rw [show T = S from erase_eq_of_notMem h])

theorem IsDifferenceSet.fiber_sizes (hd : IsDifferenceSet D k l)
    [Fact n.Prime] [Fact q.Prime] (hk : k = n+l) (hl : l < n) (hks : k.Coprime s)
    (hs : (n : ZMod s)^e = 1) (ha : (n : ZMod q)^e ≠ 0) (hn : (n : ZMod q)^e ≠ 1)
    (i : ZMod s) :
    ∃ j : ℕ, (fiber D i).card = orderOf ((n : ZMod q)^e) * j ∨
      (fiber D i).card = orderOf ((n : ZMod q)^e) * j + 1 := by
  obtain ⟨b,hb⟩ := affine_fibers hd hk hl hks hs (isUnit_iff_ne_zero.mpr ha)
  exact affine_card _ ha hn (hb i)

end TruthMines.Results.CyclicDifferenceSets
