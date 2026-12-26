module

public import TruthMines.Results.TotallyPadic.Statement
public import TruthMines.Core.NumberTheory.TotallyPadic.Orbit
public import TruthMines.Core.NumberTheory.TotallyPadic.Hensel

/-!
# An infinite family with valuation one at a specified embedding

Use the full backward tree of 1 for the Petsche–Stacy map
$z \mapsto (z^p-z)/p$. At one chosen p-adic embedding retain unit
preimages, then take a last preimage divisible by p exactly once.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TotallyPadic

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic Polynomial Real
open scoped Classical
attribute [local instance] primes_fact

/-- The height bound on the backward orbit. -/


private lemma cap_nonneg (p : Nat.Primes) : 0 ≤ cap p := by
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  exact div_nonneg (log_nonneg (by simp)) (by linarith)

private lemma exp_cap (p : Nat.Primes) : exp (cap p) ^ (p.val - 1) = p.val + (1:ℝ) := by
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  rw [← exp_nat_mul, Nat.cast_sub p.property.pos, Nat.cast_one, cap,
    mul_div_cancel₀ _ (by linarith : (p.val : ℝ) - 1 ≠ 0), exp_log (by positivity)]

private lemma backward_bound {p : Nat.Primes} {b z : A} (hz : z^p.val = z + p.val*b)
    (v : Emb A) (h : v.abv b ≤ exp (v.arch (cap p))) : v.abv z ≤ exp (v.arch (cap p)) := by
  by_contra! hlt
  have h1 := (one_le_exp (v.arch_nonneg (cap_nonneg p))).trans_lt hlt
  have hr : v.abv z ^ p.val = v.abv (z + p.val*b) := by rw [← map_pow, hz]
  by_cases hv : v.base = none
  · have hp : v.abv (p.val : A) = p.val := by
      obtain ⟨q,σ⟩ := v
      change q = none at hv
      subst q
      change ‖σ (p.val : A)‖ = _
      rw [map_natCast]
      exact Complex.norm_natCast _
    have hb := (v.abv.add_le z (p.val * b))
    rw [← hr, map_mul, hp] at hb
    have H := pow_lt_pow_left₀ hlt (exp_pos _).le (Nat.sub_pos_of_lt p.property.one_lt).ne'
    rw [Emb.arch, ite_eq_left hv, exp_cap] at H
    have hu := mul_lt_mul_of_pos_right H (by linarith : 0 < v.abv z)
    rw [← pow_succ, Nat.sub_add_cancel p.property.pos] at hu
    have ht := mul_le_mul_of_nonneg_left (h.trans hlt.le) (Nat.cast_nonneg (α := ℝ) p.val)
    linarith
  · have hu := v.isNonarchimedean hv z (p.val*b)
    have hp : v.abv (p.val : A) ≤ 1 :=
      IsNonarchimedean.apply_natCast_le_one (by simp) (map_one _) (v.isNonarchimedean hv)
    rw [← hr, map_mul] at hu
    have hl := pow_lt_pow_right₀ h1 p.property.one_lt
    rw [pow_one] at hl
    exact hl.not_ge (hu.trans (max_le le_rfl ((mul_le_of_le_one_left
      (v.abv.nonneg _) hp).trans (h.trans hlt.le))))

private structure Good (p : Nat.Primes) (b : A) : Prop where
  split : ∀ σ : A →+* PadicAlgCl p.val, ∃ t : ℤ_[p.val], includeInt p.val t = σ b
  bound : ∀ v : Emb A, v.abv b ≤ exp (v.arch (cap p))

private lemma good_one (p : Nat.Primes) : Good p 1 where
  split σ := ⟨1,by simp⟩
  bound v := by rw [map_one]; exact one_le_exp (v.arch_nonneg (cap_nonneg p))

variable {p : Nat.Primes} {b z : A}

private lemma Good.back (hb : Good p b) (hz : z^p.val = z + p.val*b) : Good p z where
  split σ := by
    obtain ⟨a,ha⟩ := hb.split σ
    apply split_fiber a
    rw [ha]
    simpa only [map_pow, map_add, map_mul, map_natCast] using congrArg σ hz
  bound v := backward_bound hz v (hb.bound v)

lemma lift_branch (σ : A →+* PadicAlgCl p.val) (b : A) {u : PadicAlgCl p.val}
    (hu : u^p.val = u + p.val * σ b) :
    ∃ z : A, z^p.val = z + p.val*b ∧ σ z = u := by
  let P := fiberPoly p.val b
  have h : u ∈ (P.map σ).roots := by
    rw [mem_roots (map_ne_zero (fiber_ne _))]
    simp [IsRoot, fiberPoly, hu]
  rw [(IsAlgClosed.splits P).roots_map σ] at h
  obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp h
  refine ⟨z,?_,he⟩
  rw [mem_roots (fiber_ne _)] at hz
  simpa [IsRoot, fiberPoly, sub_eq_zero] using hz

private theorem unit_lift {p : ℕ} [Fact p.Prime] (b : ℤ_[p]) :
    ∃ z : ℤ_[p], z ^ p = z + p * b ∧ ‖z‖ = 1 := by
  obtain ⟨z, hz, he⟩ := lift_residue b 1
  exact ⟨z, hz, norm_one_of_residue (he ▸ one_ne_zero)⟩

private theorem uniformizer_lift {p : ℕ} [hp : Fact p.Prime] {b : ℤ_[p]} (hb : ‖b‖ = 1) :
    ∃ z : ℤ_[p], z ^ p = z + p * b ∧ ‖z‖ = (p : ℝ)⁻¹ := by
  obtain ⟨z, hz, he⟩ := lift_residue b 0
  refine ⟨z, hz, ?_⟩
  have h1 : ‖z ^ (p - 1) - 1‖ = 1 := by
    apply norm_one_of_residue
    have hp1 := Nat.sub_pos_of_lt hp.out.one_lt
    rw [map_sub, map_pow, he, zero_pow hp1.ne', map_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have h2 : z * (z ^ (p - 1) - 1) = p * b := by
    rw [mul_sub, ← pow_succ', Nat.sub_add_cancel hp.out.pos, hz, mul_one, add_sub_cancel_left]
  simpa only [norm_mul, h1, hb, mul_one, PadicInt.norm_p] using congrArg norm h2

private def unitsAt (p : Nat.Primes) (σ : A →+* PadicAlgCl p.val) : Set A :=
  {b | Good p b ∧ ‖σ b‖ = 1}

private lemma many_units (p : Nat.Primes) (σ : A →+* PadicAlgCl p.val) :
    (unitsAt p σ).Infinite := by
  have hpre (b : unitsAt p σ) : ∃ z : unitsAt p σ,
      (z : A)^p.val = (z : A) + p.val*(b : A) := by
    obtain ⟨a,ha⟩ := b.property.1.split σ
    obtain ⟨u,hu,hu1⟩ := unit_lift a
    have hh := congrArg (includeInt p.val) hu
    rw [map_pow, map_add, map_mul, map_natCast, ha] at hh
    obtain ⟨z,hz,he⟩ := lift_branch σ _ hh
    exact ⟨⟨z,b.property.1.back hz,by rw [he, norm_includeInt, hu1]⟩,hz⟩
  choose f hf using hpre
  have hp : (p.val : A) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have hinj : Function.Injective f := by
    intro b c h
    have H := hf b
    rw [h, hf c] at H
    exact Subtype.ext (mul_left_cancel₀ hp (add_left_cancel H.symm))
  intro hfin
  have := hfin.fintype
  let e : unitsAt p σ := ⟨1,good_one p,by simp⟩
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective hinj e
  have h := hf b
  rw [hb] at h
  change (1:A)^p.val = 1 + p.val*(b : A) at h
  have hb0 := (mul_eq_zero.mp (show (p.val : A)*(b : A) = 0 by simpa using h.symm)).resolve_left hp
  have he := b.property.2
  rw [hb0, map_zero, norm_zero] at he
  exact zero_ne_one he

theorem many_uniformizers (p : Nat.Primes) (σ : A →+* PadicAlgCl p.val) :
    {z : A | z ∈ totallyPadic p ∧ height z ≤ cap p ∧ ‖σ z‖ = (p.val : ℝ)⁻¹}.Infinite := by
  intro hfin
  apply many_units p σ
  refine (hfin.image (fun z : A ↦ (z^p.val - z) / p.val)).subset ?_
  rintro b ⟨hb,hb1⟩
  obtain ⟨a,ha⟩ := hb.split σ
  have ha1 : ‖a‖ = 1 := by rw [← norm_includeInt, ha, hb1]
  obtain ⟨u,hu,hu1⟩ := uniformizer_lift ha1
  have hh := congrArg (includeInt p.val) hu
  rw [map_pow, map_add, map_mul, map_natCast, ha] at hh
  obtain ⟨z,hz,he⟩ := lift_branch σ _ hh
  have hgood := hb.back hz
  refine ⟨z,⟨mem_totallyPadic.mpr ?_, (Emb.Budget.arch (cap_nonneg p)).height_le hgood.bound,
    by rw [he, norm_includeInt, hu1]⟩, ?_⟩
  · intro τ
    obtain ⟨u',hu'⟩ := hgood.split τ
    exact ⟨u',hu'⟩
  · dsimp
    rw [hz, add_sub_cancel_left, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr p.property.ne_zero)]

end TruthMines.Results.TotallyPadic
