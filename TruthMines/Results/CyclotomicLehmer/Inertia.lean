module

public import TruthMines.Results.CyclotomicLehmer.Twist
public import TruthMines.Results.CyclotomicLehmer.Lifts

/-!
# A family of inertia translates

The translates agree below the last r levels. A collision after
powering gives an automorphism as in the twisting argument.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CyclotomicLehmer

open Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {x y : A}

variable {s r : ℕ} {ζ : A}

/-- Choose representatives indexed by the last r digits. -/
theorem translates (hs : 2 ≤ s) (hζ : IsPrimitiveRoot ζ (p.val^(s+r))) :
    ∃ θ : ℕ → Aut, (∀ i, Fixes (level p s) (θ i)) ∧
      Set.InjOn (fun i ↦ θ i ζ) (range (p.val^r)) := by
  let e (i : ℕ) := 1 + i * p.val^s
  have he (i : ℕ) : (e i).Coprime (p.val^(s+r)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm,p.property.coprime_iff_not_dvd]
    have hd : p.val ∣ i * p.val^s := dvd_mul_of_dvd_right
      (dvd_pow_self p.val (by omega)) i
    exact fun h ↦ p.property.not_dvd_one ((Nat.dvd_add_left hd).mp h)
  choose θ hθ hθ' using fun i ↦ lift_inertia hζ (hζ.pow_of_coprime _ (he i))
  refine ⟨θ,fun i ↦ ?_,?_⟩
  · have hζ' := hζ.pow (pow_pos p.property.pos _)
      (show p.val^(s+r) = p.val^r*p.val^s by rw [pow_add,mul_comm])
    refine fixes_level (hθ i) hζ' ?_
    rw [map_pow,hθ',show e i = _ from rfl,pow_add,pow_one,mul_pow,← pow_mul,
      show i * p.val^s * p.val^r = p.val^(s+r)*i by rw [pow_add]; ring,
      pow_mul,hζ.pow_eq_one,one_pow,mul_one]
  · have H := hζ.pow (pow_pos p.property.pos _) (pow_add p.val s r)
    have hz := hζ.ne_zero (pow_pos p.property.pos _).ne'
    intro i hi j hj h
    change θ i ζ = θ j ζ at h
    rw [hθ',hθ',show e i = _ from rfl,show e j = _ from rfl,pow_add,pow_one,
      pow_add,pow_one,mul_comm i,mul_comm j,pow_mul,pow_mul] at h
    exact H.pow_inj (mem_range.mp hi) (mem_range.mp hj) (mul_left_cancel₀ hz h)

lemma translate_collision (hs : 2 ≤ s) {t : ℕ} (ht : t+1=s+r)
    (hx : Nontorsion x) (hζ : IsPrimitiveRoot ζ (p.val^(s+r)))
    {σ τ : Aut} (hσ : Fixes (level p s) σ) (hτ : Fixes (level p s) τ) (hne : σ ζ ≠ τ ζ)
    {z : A} (hy : y ∈ orbit (level p (s+r)) x) (hz : z ∈ orbit (level p (s+r)) x)
    (he : (σ y)^(p.val^r) = (τ z)^(p.val^r)) :
    ∃ b : A, Nontorsion b ∧ height b = height x ∧
      degreeOver (level p t) b ≤ degreeOver (level p (s+r)) x := by
  obtain ⟨u,hu,rfl⟩ := get_aut hy
  obtain ⟨v,hv,rfl⟩ := get_aut hz
  let g := (τ*v).symm * (σ*u)
  have hg : (g x)^(p.val^r) = x^(p.val^r) := by
    unfold g
    rw [AlgEquiv.mul_apply,← map_pow,AlgEquiv.mul_apply,he]
    change (τ*v).symm (((τ*v) x)^(p.val^r)) = _
    rw [map_pow,AlgEquiv.symm_apply_apply]
  have hb : Fixes (level p 2) g :=
    fixes_mul (fixes_symm (fixes_mul (fixes_le (level_mono p hs) hτ)
      (fixes_le (level_mono p (by omega)) hv)))
      (fixes_mul (fixes_le (level_mono p hs) hσ) (fixes_le (level_mono p (by omega)) hu))
  have hn : ¬ Fixes (level p (t+1)) g := by
    rw [ht]
    intro h
    have H := h ζ (root_mem_level hζ.pow_eq_one)
    rw [show g = _ from rfl,AlgEquiv.mul_apply,AlgEquiv.symm_apply_eq,
      AlgEquiv.mul_apply,AlgEquiv.mul_apply,hu _ (root_mem_level hζ.pow_eq_one),
      hv _ (root_mem_level hζ.pow_eq_one)] at H
    exact hne H
  have ht2 : 2 ≤ t := by
    by_contra! h
    exact hn (fixes_le (level_mono p (by omega)) hb)
  simpa only [ht] using twist_down ht2 hx hg hb hn

end TruthMines.Results.CyclotomicLehmer
