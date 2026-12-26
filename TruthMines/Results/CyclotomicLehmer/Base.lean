module

public import TruthMines.Results.CyclotomicLehmer.Energy
public import TruthMines.Results.CyclotomicLehmer.Congruences
public import TruthMines.Results.RelativeLehmer.Exponent

/-!
# The unramified comparison

Use forward powers of one Frobenius lift in reverse order, so the
coefficient embeddings in every pair differ by the required iterate.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CyclotomicLehmer

open RelativeLehmer Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset Local Real
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {x y : A}

private def layer (p : Nat.Primes) (θ : Aut) (m i : ℕ) (y : A) :=
  ((θ^(m-i)) y)^(p.val^i)

private lemma base_rows {θ : Aut} {g : GQp p.val} (hg : IsGeoFrob g p.val)
    (hθ : ∀ (σ : Place p) (a : A), a ∈ base p → σ (θ a) = g⁻¹ (σ a)) (x : A) (m : ℕ) :
    Rows p (orbit (base p) x) m (layer p θ m) (fun j ↦ j+1) := by
  intro σ i j hi hj y hy
  let τ := σ.comp (θ^(m-i)).toRingHom
  have H := (frob_match τ hg hθ (i-j)).row hy
  have he : τ.comp (θ^(i-j)).toRingHom = σ.comp (θ^(m-j)).toRingHom := by
    ext a
    change σ ((θ^(m-i)) ((θ^(i-j)) a)) = σ ((θ^(m-j)) a)
    rw [← AlgEquiv.mul_apply,← pow_add,show m-i+(i-j) = m-j by omega]
  rw [he] at H
  have h := amplify _ _ _ H j
  simp only [← pow_mul,← pow_add,show i-j+j=i by omega] at h
  simp only [layer,map_pow]
  exact h

private lemma layer_height (p : Nat.Primes) (θ : Aut) (m i : ℕ) (y : A)
    (hy : y ∈ orbit (base p) x) : height (layer p θ m i y) = (p.val:ℝ)^i * height x := by
  rw [layer,height_pow,height_map,orbit_height hy,Nat.cast_pow]

private lemma base_inj (hx : Nontorsion x) (h : FreePowers p (base p) x) (θ : Aut) (m : ℕ) :
    Set.InjOn (fun z : ℕ × A ↦ layer p θ m z.1 z.2)
      (range m ×ˢ orbit (base p) x : Finset (ℕ × A)) := by
  have hn := relativeDegree_pos p x
  have hp := p.property.pos
  have hh : 0 < height x := lt_of_lt_of_le (by positivity) (relative_lehmer_bound_proof p hx)
  rintro ⟨i,y⟩ hi ⟨j,z⟩ hj he
  have hy : y ∈ orbit (base p) x := (mem_product.mp hi).2
  have hz : z ∈ orbit (base p) x := (mem_product.mp hj).2
  change layer p θ m i y = layer p θ m j z at he
  have H := congrArg height he
  rw [layer_height p θ m i y hy,layer_height p θ m j z hz] at H
  have hij := (pow_right_strictMono₀ (show (1:ℝ)<p.val by exact_mod_cast p.property.one_lt)).injective
    (mul_right_cancel₀ hh.ne' H)
  subst j
  rw [layer,layer,← map_pow,← map_pow] at he
  exact Prod.ext rfl (h i hy hz ((θ^(m-i)).injective he))

private lemma triangle (m : ℕ) :
    2 * (∑ i ∈ range m, ∑ j ∈ range i, ((j+1:ℕ):ℝ)) = m * (((m:ℝ)^2-1)/3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih]
    simp only [Nat.cast_add,Nat.cast_one,RelativeLehmer.sum_succ]
    ring

/-- All iterates contribute at this prime even with arbitrary
prime-to-p roots of unity in the coefficient field. -/
theorem base_comparison (hx : Nontorsion x) (h : FreePowers p (base p) x) {m : ℕ}
    (hm : 0 < m) :
    ((m:ℝ)^2-1)/3 * log p.val - 1 - log (degreeOver (base p) x * (m:ℝ)+1) ≤
      2 * (∑ i ∈ range m, (p.val:ℝ)^i) * (degreeOver (base p) x * height x) := by
  obtain ⟨θ,g,hg,hθ⟩ := lift_frobenius p
  exact layers hm (base_rows hg hθ x m) (base_inj hx h θ m) _ (layer_height p θ m) (triangle m)

end TruthMines.Results.CyclotomicLehmer
