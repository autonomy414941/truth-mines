module

public import TruthMines.Results.OddFuglede.Primary

/-!
# The two-coordinate lemma over arbitrary algebraically closed fields

At an ambiguous step the fixed spectrum determines which quotient to use.
A partner constant modulo the singleton prime but varying modulo the repeated
prime forces a collision in the short prime-power projection. A partner constant
modulo the repeated prime cannot have that collision at the same cardinality.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] [IsAlgClosed K] {N m p r n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ}

lemma singleBase (K : Type) [Field K] [IsAlgClosed K] (hr : r.Prime) (B : J → ℤ) :
    Uniform K r 1 r B := by
  obtain ⟨L, _, D, hd⟩ : Uniform K r r 1 B := by simpa using primary K hr 1 B
  refine ⟨L, inferInstance, D, ?_⟩
  intro I _ A h
  have H := (hd A h).1
  refine ⟨H, fun hk => ?_⟩
  have hc : Fintype.card J ∣ r := ⟨_, h.card ▸ H.size.symm⟩
  have ht := (Nat.dvd_prime hr).mp hc
  have h1 := ht.resolve_right (fun he => hk (he ▸ dvd_refl _))
  exact ⟨Sep.of_one (h.card.trans h1) _, Sep.of_one h1 _⟩

lemma lastChoice [NeZero p] [NeZero r] (hp : p.Prime) (hr : r.Prime)
    (hc : p.Coprime r) (ih : Uniform K (r*p^n) (p^n) r B)
    (alt : ∀ {I : Type} [Fintype I] (A : I → ℤ), Pair K (p*(r*p^n)) A B →
      Flat p A ∨ Flat r A) : Uniform K (p*(r*p^n)) (p*p^n) r B := by
  have e : p * (r*p^n) = r * p^(n+1) := by ring
  by_cases test : ¬r ∣ Fintype.card J ∧ ¬Sep (p^n) B
  · rw [e, ← pow_succ']
    refine Uniform.singleA (hc.symm.pow_right _) ?_ (primary K hp _ B)
    intro I _ A h
    rw [← e] at h
    rcases alt A h with ha | ha
    · obtain ⟨_, _, _, hd⟩ := ih
      exact (test.2 (((hd _ (h.lower ha)).2 test.1).2)).elim
    exact ha
  refine Uniform.flatA ?_ ih
  intro I _ A h
  by_contra hn
  have ha := (alt A h).resolve_left hn
  rw [e] at h
  exact test (h.single hp hr hc hn ha)

theorem twoCoordinates (K : Type) [Field K] [IsAlgClosed K]
    (hp : p.Prime) (hr : r.Prime) (hc : p.Coprime r) (ho : 2 < p)
    (n : ℕ) (B : J → ℤ) : Uniform K (r*p^n) (p^n) r B := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  induction n generalizing J with
  | zero => simpa only [pow_zero, mul_one] using singleBase K hr B
  | succ n ih =>
    by_cases hrB : Flat r B
    · exact Uniform.singleB (hc.symm.pow_right _) hrB (primary K hp _ _)
    have e : p * (r*p^n) = r * p^(n+1) := by ring
    rw [← e, pow_succ']
    by_cases hpB : Flat p B
    · exact Uniform.flatB hpB (ih _)
    by_cases hB : Cycles p (r*p^n) B
    · exact Uniform.fullB hc hB (ih _)
    by_cases ht : Tracks p r B
    · refine lastChoice hp hr hc (ih B) ?_
      intro I _ A h
      by_cases ha : Flat p A
      · exact .inl ha
      right
      by_contra hb
      exact hB (h.cycles_of_tracks hp hr ho hc ha hb hpB ht)
    refine Uniform.fullA hc ?_ (fun _ => ih _)
    intro I _ A h
    by_contra hn
    exact ht (h.flip.tracks hp hr e hpB hrB hn)

end TruthMines.Results.OddFuglede
