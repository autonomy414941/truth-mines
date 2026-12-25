module

public import TruthMines.Results.OddFuglede.Conjugates

/-!
# Adjoining an arbitrary power of a large prime independently of an unused component
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

variable {ℓ a : ℕ}

/-- The first list is the spectrum, fixed before choosing the common complement. -/
def Common (ℓ N : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] (A : I → ℤ),
    ∃ (L : Type) (_ : Fintype L) (D : L → ℤ), ∀ {J : Type} [Fintype J] (B : J → ℤ),
      Pair ℂ N A B → ¬ ℓ ∣ Fintype.card J → Complete N B D

lemma Common.step [Fact ℓ.Prime] [NeZero p] [NeZero m] (hp : p.Prime) (ho : 2 < p)
    (hm : m = p^n) (hb : b = ℓ^a * R) (hc : ℓ.Coprime R)
    (hu : ℓ.Coprime p) (hR : p.Coprime R) (hlt : R < p)
    (ih : Common ℓ (m*b)) : Common ℓ (p*m*b) := by
  have hp' : p.Coprime b := by rw [hb]; exact (hu.symm.pow_right _).mul_right hR
  obtain ⟨c, hs, hd⟩ := splitter (prime_step hp' hm)
  intro I _ A
  by_cases ha : AllLow p A
  · obtain ⟨u, hsmall⟩ := choose_low (p := p) A
    obtain ⟨L, _, D, hD⟩ := ih (child p A u)
    refine ⟨L, inferInstance, sectionD m c D, ?_⟩
    intro J _ B h hk
    have H := h.reduced hb hc hu hm hk
    have hs' := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right p m)) hs
    apply Complete.selectors hs' hd
    intro f
    obtain ⟨hf, hf'⟩ := h.erase hp ho hm hp' hR H hlt ha hsmall f
    refine ⟨hf, hD _ hf' ?_⟩
    rw [hf] at hk
    exact fun hh => hk (dvd_mul_of_dvd_right hh _)
  obtain ⟨L, _, D, hD⟩ := ih (cut p c A)
  refine ⟨L × ZMod p, inferInstance, spread p (m*b) D, ?_⟩
  intro J _ B h hk
  have H := h.reduced hb hc hu hm hk
  have hh := h.drop hp hm hp' hR H hlt ha hs hd
  rw [mul_assoc]
  exact (hD B hh hk).expand hh.pos.ne'

theorem Common.adjoin (hℓ : ℓ.Prime) (hp : p.Prime) (ho : 2 < p) (hu : ℓ.Coprime p)
    (hc : ℓ.Coprime R) (hr : 0 < R) (hlt : R < p)
    (ih : Common ℓ (ℓ^a * R)) (n : ℕ) : Common ℓ (ℓ^a * (p^n*R)) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hR := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr hlt)
  rw [show ℓ^a * (p^n*R) = p^n * (ℓ^a*R) by ring]
  induction n with
  | zero => simpa
  | succ n ih' =>
    rw [pow_succ']
    intro I _ A
    exact Common.step (n := n) (a := a) (m := p^n) (b := ℓ^a * R) hp ho rfl rfl hc hu hR hlt ih' A

lemma Common.base {q r : ℕ} (hℓ : ℓ.Prime) (hq : q.Prime) (hr : r.Prime)
    (ho : 2 < q) (hc : q.Coprime r) (hu : ℓ.Coprime (r*q^n)) :
    Common ℓ (ℓ^a * (r*q^n)) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  intro I _ A
  have : NeZero (ℓ^a) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  obtain ⟨L, _, D, hD⟩ := twoCoordinates (AlgebraicClosure (ZMod ℓ)) hq hr hc ho n A
  refine ⟨L × ZMod (ℓ^a), inferInstance, spread (ℓ^a) (r*q^n) D, ?_⟩
  intro J _ B h hk
  have H := h.flip.spectral.modulo (K := AlgebraicClosure (ZMod ℓ))
    (hℓ.coprime_iff_not_dvd.mp hu) hk
  exact (hD _ H).1.expand H.pos.ne'

end TruthMines.Results.OddFuglede
