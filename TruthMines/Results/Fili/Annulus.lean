module

public import TruthMines.Results.Fili.UnitFiber
public import TruthMines.Core.NumberTheory.TotallyPadic.Orbit

/-!
# An infinite family in a fixed complex annulus

The two extreme coefficients of the unit equation give control at every
finite place. Its balanced middle exponent gives control in both complex
directions, independently of the depth in the tree.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Fili

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic Polynomial
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {b z : A}

private lemma double_half (hp : 7 ≤ p.val) : p.val-1 = half p.val * 2 := by
  have := p.property.eq_two_or_odd
  unfold half
  omega

private lemma exp_large (hp : 7 ≤ p.val) : (p.val : ℝ) * 3 + 1 < 3 ^ half p.val := by
  have h (t : ℕ) (ht : 3 ≤ t) : (2*(t : ℝ)+1)*3 + 1 < 3^t := by
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ t ht ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) t]
  have hh : p.val = 2 * half p.val + 1 := by have := double_half hp; omega
  have he : (p.val : ℝ) = 2 * (half p.val : ℝ) + 1 := by exact_mod_cast hh
  rw [he]
  exact h _ (by omega)

lemma abv_prime {v : Emb A} (p : Nat.Primes) (hv : v.base = none) :
    v.abv (p.val : A) = p.val := by
  obtain ⟨q,σ⟩ := v
  change q = none at hv
  subst q
  change ‖σ (p.val : A)‖ = _
  rw [map_natCast]
  exact Complex.norm_natCast _

lemma abv_prime_le {v : Emb A} (p : Nat.Primes) (hv : v.base ≠ none) :
    v.abv (p.val : A) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (by simp) (map_one _) (v.isNonarchimedean hv)

private def step (p : Nat.Primes) (b z : A) :=
  z^(p.val-1) = 1 + p.val*b*z^half p.val

private lemma step.ne (h : step p b z) (hp : 7 ≤ p.val) : z ≠ 0 := by
  have ht : 0 < half p.val := by unfold half; omega
  intro he
  unfold step at h
  rw [he, zero_pow (show p.val-1 ≠ 0 by omega), zero_pow ht.ne', mul_zero, add_zero] at h
  exact zero_ne_one h

private lemma step.inv (h : step p b z) (hp : 7 ≤ p.val) : step p (-b) z⁻¹ := by
  have hn := pow_ne_zero (half p.val) (h.ne hp)
  unfold step at h ⊢
  rw [double_half hp, pow_mul] at h
  rw [double_half hp, pow_mul, inv_pow]
  field_simp
  linear_combination -h

private lemma step.complex (h : step p b z) (hp : 7 ≤ p.val) {v : Emb A}
    (hv : v.base = none) (hb : v.abv b ≤ 3) : v.abv z ≤ 3 := by
  by_contra! hlt
  have ht : 0 < half p.val := by unfold half; omega
  have hr := (exp_large hp).trans (pow_lt_pow_left₀ hlt (by norm_num) ht.ne')
  have h1 : 1 < v.abv z ^ half p.val := by linarith [Nat.cast_nonneg (α := ℝ) p.val]
  have he := v.abv.add_le 1 (p.val*b*z^half p.val)
  unfold step at h
  rw [← h, map_pow, double_half hp, pow_mul, map_one, map_mul, map_mul,
      abv_prime p hv, map_pow] at he
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) p.val))
    (zero_lt_one.trans h1).le
  linarith [mul_lt_mul_of_pos_right hr (zero_lt_one.trans h1)]

private lemma step.finite (h : step p b z) (hp : 7 ≤ p.val) {v : Emb A}
    (hv : v.base ≠ none) (hb : v.abv b ≤ 1) : v.abv z ≤ 1 := by
  by_contra! hlt
  have ht : 0 < half p.val := by unfold half; omega
  have h1 := one_lt_pow₀ hlt ht.ne'
  have he := v.isNonarchimedean hv 1 (p.val*b*z^half p.val)
  unfold step at h
  rw [← h, map_pow, double_half hp, pow_mul, map_one, map_mul, map_mul, map_pow] at he
  have hu := (mul_le_of_le_one_left (v.abv.nonneg _) (abv_prime_le p hv)).trans hb
  exact (pow_lt_pow_right₀ h1 (by decide : 1 < 2)).not_ge (by
    rw [pow_one]
    exact he.trans (max_le h1.le (mul_le_of_le_one_left (zero_lt_one.trans h1).le hu)))

/-- Units in the annulus, including the splitting condition. -/
structure Annulus (p : Nat.Primes) (b : A) : Prop where
  split : b ∈ totallyPadic p
  finite : ∀ v : Emb A, v.base ≠ none → v.abv b = 1
  complex : ∀ v : Emb A, v.base = none → v.abv b ≤ 3 ∧ 1 ≤ 3 * v.abv b

lemma Annulus.ne (hb : Annulus p b) : b ≠ 0 := by
  let σ : A →+* PadicAlgCl p.val :=
    (IsAlgClosed.lift (R := ℚ) (S := A) (M := PadicAlgCl p.val)).toRingHom
  intro h
  have he := hb.finite ⟨some p,σ⟩ (by simp)
  rw [h, map_zero] at he
  exact zero_ne_one he

lemma Annulus.at_prime (hb : Annulus p b) (σ : A →+* PadicAlgCl p.val) :
    ∃ a : ℤ_[p.val], includeInt p.val a = σ b := by
  obtain ⟨a,ha⟩ := mem_totallyPadic.mp hb.split σ
  have hu : ‖σ b‖ = 1 := hb.finite ⟨some p,σ⟩ (by simp)
  have he : ‖a‖ ≤ 1 := by rw [← norm_algebraMap' (PadicAlgCl p.val), ha, hu]
  exact ⟨⟨a,he⟩,ha⟩

private lemma Annulus.back (hp : 7 ≤ p.val) (hb : Annulus p b) (hz : step p b z) :
    Annulus p z where
  split := by
    apply mem_totallyPadic.mpr
    intro σ
    obtain ⟨a,ha⟩ := hb.at_prime σ
    have H := congrArg σ hz
    rw [map_pow, map_add, map_one, map_mul, map_mul, map_natCast, map_pow, ← ha] at H
    obtain ⟨w,hw⟩ := unit_split a H
    exact ⟨w,hw⟩
  finite v hv := by
    have hu := hz.finite hp hv (hb.finite v hv).le
    have hl := (hz.inv hp).finite hp hv (by rw [v.abv.map_neg, hb.finite v hv])
    rw [map_inv₀] at hl
    exact le_antisymm hu ((inv_le_one₀ (v.abv.pos (hz.ne hp))).mp hl)
  complex v hv := by
    have hu := hz.complex hp hv (hb.complex v hv).1
    have hl := (hz.inv hp).complex hp hv (by rw [v.abv.map_neg]; exact (hb.complex v hv).1)
    rw [map_inv₀, ← one_div] at hl
    exact ⟨hu,(div_le_iff₀ (v.abv.pos (hz.ne hp))).mp hl⟩

theorem infinite_annulus (p : Nat.Primes) (hp : 7 ≤ p.val) :
    {b : A | Annulus p b}.Infinite := by
  let S := {b : A | Annulus p b}
  have hpre (b : S) : ∃ z : S, step p b z := by
    have hd := unit_degree (p := p.val) (b : A)
    have hdeg := natDegree_pos_iff_degree_pos.mp ((Nat.sub_pos_of_lt
      p.property.one_lt).trans_eq hd.symm)
    obtain ⟨z,hz⟩ := (IsAlgClosed.splits _).exists_eval_eq_zero hdeg.ne'
    have h : step p b z := by simpa [unitPoly, step, sub_eq_zero] using hz
    exact ⟨⟨z,b.property.back hp h⟩,h⟩
  choose f hf using hpre
  have hpn := Nat.cast_ne_zero (R := A) |>.mpr p.property.ne_zero
  have hi : Function.Injective f := by
    intro b c h
    have he := hf b
    rw [h] at he
    have hu := he.symm.trans (hf c)
    exact Subtype.ext (mul_left_cancel₀ hpn (mul_right_cancel₀
      (pow_ne_zero _ ((hf c).ne hp)) (add_left_cancel hu)))
  intro hs
  have : Fintype S := hs.fintype
  let e : S := ⟨1,one_mem _, fun _ _ ↦ map_one _, fun _ _ ↦ by norm_num⟩
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective hi e
  have h := hf b
  rw [hb] at h
  change (1:A)^(p.val-1) = 1 + p.val*(b : A)*1^half p.val at h
  exact b.property.ne ((mul_eq_zero.mp (show (p.val : A)*(b : A) = 0 by
    simpa using h.symm)).resolve_left hpn)

end TruthMines.Results.Fili
