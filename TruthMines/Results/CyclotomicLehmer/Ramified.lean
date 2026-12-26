module

public import TruthMines.Results.CyclotomicLehmer.Inertia
public import TruthMines.Results.CyclotomicLehmer.Contract
public import TruthMines.Results.CyclotomicLehmer.Energy
public import TruthMines.Results.RelativeLehmer.Descent

/-!
# Comparison or descent at a ramified level

Use all p^r choices for the last r digits. After the common power,
every pair of distinct layers gains a full factor of p in each row.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CyclotomicLehmer

open RelativeLehmer Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset Real
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {x y : A}

variable {s r : ℕ} {ζ : A} {θ : ℕ → Aut}

private def translate (p : Nat.Primes) (r : ℕ) (θ : ℕ → Aut) (i : ℕ) (y : A) :=
  (θ i y)^(p.val^r)

private lemma ram_rows (hs : 2 ≤ s) (hr : 0 < r)
    (hζ : IsPrimitiveRoot ζ (p.val^(s+r))) (hθ : ∀ i, Fixes (level p s) (θ i)) (x : A) :
    Rows p (orbit (level p (s+r)) x) (p.val^r) (translate p r θ) (fun _ ↦ 1) := by
  intro σ i j _ _ y hy
  let τ := σ.comp (θ i).toRingHom
  let υ := σ.comp (θ j).toRingHom
  have he (a) (ha : a ∈ level p s) : τ a = υ a := by
    change σ (θ i a) = σ (θ j a)
    rw [hθ _ _ ha,hθ _ _ ha]
  have hζ' := hζ.pow (pow_pos p.property.pos _)
    (show p.val^(s+r) = p.val^r*p.val^s by rw [pow_add,mul_comm])
  have H := ramified_row (by omega : 0 < s+r) hr τ υ
    (fun a ha ↦ he a (base_le p s ha)) hζ
    (by rw [← map_pow,← map_pow,he _ (root_mem_level hζ'.pow_eq_one)]) hy
  simp only [translate,map_pow,pow_one]
  exact H

private lemma unit_weights (M : ℕ) :
    2 * (∑ i ∈ range M, ∑ _j ∈ range i, ((1:ℕ):ℝ)) = M * ((M:ℝ)-1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ,mul_add,ih,sum_const,card_range,nsmul_eq_mul]
    push_cast
    ring

theorem ram_comparison (hs : 2 ≤ s) (hr : 0 < r) {t : ℕ} (ht : t+1=s+r)
    (hx : Nontorsion x) (h : FreePowers p (level p (s+r)) x) :
    ((p.val:ℝ)^r-1) * log p.val - 1 - log (degreeOver (level p (s+r)) x * (p.val:ℝ)^r+1) ≤
      2 * ((p.val:ℝ)^r)^2 * (degreeOver (level p (s+r)) x * height x) ∨
    ∃ b : A, Nontorsion b ∧ height b = height x ∧
      degreeOver (level p t) b ≤ degreeOver (level p (s+r)) x := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A (p.val^(s+r))
  obtain ⟨θ,hθ,hne⟩ := translates hs hζ
  by_cases hd : ∃ b : A, Nontorsion b ∧ height b = height x ∧
      degreeOver (level p t) b ≤ degreeOver (level p (s+r)) x
  · exact Or.inr hd
  left
  have hin : Set.InjOn (fun z : ℕ × A ↦ translate p r θ z.1 z.2)
      (range (p.val^r) ×ˢ orbit (level p (s+r)) x : Finset (ℕ × A)) := by
    rintro ⟨i,y⟩ hi ⟨j,z⟩ hj he
    obtain ⟨hi,hy⟩ := mem_product.mp hi
    obtain ⟨hj,hz⟩ := mem_product.mp hj
    change (θ i y)^(p.val^r) = (θ j z)^(p.val^r) at he
    have hij : i = j := by
      by_contra hij
      exact hd (translate_collision hs ht hx hζ (hθ i) (hθ j)
        (fun H ↦ hij (hne hi hj H)) hy hz he)
    subst j
    rw [← map_pow,← map_pow] at he
    exact Prod.ext rfl (h r hy hz ((θ i).injective he))
  have H := layers (pow_pos p.property.pos _) (ram_rows hs hr hζ hθ x) hin
    (fun _ ↦ (p.val:ℝ)^r)
    (fun i y hy ↦ by rw [translate,height_pow,height_map,orbit_height hy,Nat.cast_pow])
    (unit_weights _)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,← sq] at H
  exact H

end TruthMines.Results.CyclotomicLehmer
