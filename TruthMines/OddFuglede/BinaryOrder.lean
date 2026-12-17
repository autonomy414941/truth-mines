module

public import TruthMines.OddFuglede.Projectors
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Binary valuation gaps and two-power cyclotomic divisibility
-/

@[expose] public noncomputable section

namespace TruthMines.OddFuglede

open scoped Classical
open Finset Function Polynomial

section UltrametricTrie

def activeLevels {α : Type} [Fintype α] (a : ℕ) (f : α → ℤ) : Finset ℕ :=
  (range a).filter fun v => ∃ x y : α,
    ((2 ^ v : ℕ) : ℤ) ∣ f x - f y ∧ ¬ ((2 ^ (v + 1) : ℕ) : ℤ) ∣ f x - f y

lemma exact_two_val : ∀ {a : ℕ} {d : ℤ}, ¬ ((2 ^ a : ℕ) : ℤ) ∣ d →
    ∃ v < a, ((2 ^ v : ℕ) : ℤ) ∣ d ∧ ¬ ((2 ^ (v + 1) : ℕ) : ℤ) ∣ d
  | 0, _, hnd => absurd (by simp) hnd
  | a + 1, d, hnd => by
    by_cases h : ((2 ^ a : ℕ) : ℤ) ∣ d
    · exact ⟨a, Nat.lt_succ_self a, h, hnd⟩
    · obtain ⟨v, hv, h1, h2⟩ := exact_two_val h
      exact ⟨v, Nat.lt_succ_of_lt hv, h1, h2⟩

lemma sep_two_pow_card_le : ∀ (a : ℕ) {α : Type} [Fintype α] (f : α → ℤ),
    Sep (2 ^ a) f → Fintype.card α ≤ 2 ^ (activeLevels a f).card
  | 0, α, _, f, hs => by
    have : Subsingleton α := ⟨fun x y => hs (by simp)⟩
    exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance |>.trans Nat.one_le_two_pow
  | a + 1, α, _, f, hs => by
    let α₀ := {x : α // (2 : ℤ) ∣ f x}
    let α₁ := {x : α // ¬ (2 : ℤ) ∣ f x}
    have hcard : Fintype.card α = Fintype.card α₀ + Fintype.card α₁ := by
      rw [Fintype.card_subtype_compl, Nat.add_sub_of_le (Fintype.card_subtype_le _)]
    let f₀ : α₀ → ℤ := fun x => f x.val / 2
    let f₁ : α₁ → ℤ := fun x => (f x.val - 1) / 2
    have hf₀ : ∀ x : α₀, 2 * f₀ x = f x.val := fun x => Int.mul_ediv_cancel' x.property
    have hf₁ : ∀ x : α₁, 2 * f₁ x + 1 = f x.val := fun x => by
      have hodd : (2 : ℤ) ∣ f x.val - 1 := by
        rcases Int.emod_two_eq_zero_or_one (f x.val) with h0 | h1
        · exact absurd (Int.dvd_of_emod_eq_zero h0) x.property
        · refine ⟨f x.val / 2, ?_⟩
          have hdiv := Int.emod_add_mul_ediv (f x.val) 2
          omega
      have hmul := Int.mul_ediv_cancel' hodd
      dsimp [f₁]
      omega
    have hdiff₀ : ∀ x y : α₀, 2 * (f₀ x - f₀ y) = f x.val - f y.val := fun x y => by
      linear_combination hf₀ x - hf₀ y
    have hdiff₁ : ∀ x y : α₁, 2 * (f₁ x - f₁ y) = f x.val - f y.val := fun x y => by
      linear_combination hf₁ x - hf₁ y
    have htwo_pow : ∀ m : ℕ, ((2 ^ (m + 1) : ℕ) : ℤ) = 2 * ((2 ^ m : ℕ) : ℤ) := fun m => by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
    have hsep₀ : Sep (2 ^ a) f₀ := by
      intro x y hd
      apply Subtype.ext
      apply hs
      rw [htwo_pow, ← hdiff₀]
      exact mul_dvd_mul_left 2 hd
    have hsep₁ : Sep (2 ^ a) f₁ := by
      intro x y hd
      apply Subtype.ext
      apply hs
      rw [htwo_pow, ← hdiff₁]
      exact mul_dvd_mul_left 2 hd
    have hsub₀ : (activeLevels a f₀).map ⟨(· + 1), add_left_injective 1⟩ ⊆
        (activeLevels (a + 1) f).erase 0 := by
      intro w hw
      simp only [mem_map, Function.Embedding.coeFn_mk] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      rw [activeLevels, mem_filter, mem_range] at hv
      obtain ⟨hva, x, y, h1, h2⟩ := hv
      rw [mem_erase]
      refine ⟨Nat.succ_ne_zero v, ?_⟩
      rw [activeLevels, mem_filter, mem_range]
      refine ⟨Nat.add_lt_add_right hva 1, x.val, y.val, ?_, ?_⟩
      · rw [htwo_pow, ← hdiff₀]; exact mul_dvd_mul_left 2 h1
      · intro hc
        rw [htwo_pow, ← hdiff₀] at hc
        exact h2 ((mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hc)
    have hsub₁ : (activeLevels a f₁).map ⟨(· + 1), add_left_injective 1⟩ ⊆
        (activeLevels (a + 1) f).erase 0 := by
      intro w hw
      simp only [mem_map, Function.Embedding.coeFn_mk] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      rw [activeLevels, mem_filter, mem_range] at hv
      obtain ⟨hva, x, y, h1, h2⟩ := hv
      rw [mem_erase]
      refine ⟨Nat.succ_ne_zero v, ?_⟩
      rw [activeLevels, mem_filter, mem_range]
      refine ⟨Nat.add_lt_add_right hva 1, x.val, y.val, ?_, ?_⟩
      · rw [htwo_pow, ← hdiff₁]; exact mul_dvd_mul_left 2 h1
      · intro hc
        rw [htwo_pow, ← hdiff₁] at hc
        exact h2 ((mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hc)
    have ih₀ := sep_two_pow_card_le a f₀ hsep₀
    have ih₁ := sep_two_pow_card_le a f₁ hsep₁
    have hle₀ : (activeLevels a f₀).card ≤ ((activeLevels (a + 1) f).erase 0).card := by
      rw [← card_map ⟨(· + 1), add_left_injective 1⟩]
      exact card_le_card hsub₀
    have hle₁ : (activeLevels a f₁).card ≤ ((activeLevels (a + 1) f).erase 0).card := by
      rw [← card_map ⟨(· + 1), add_left_injective 1⟩]
      exact card_le_card hsub₁
    by_cases he₀ : IsEmpty α₀
    · have hc₀ : Fintype.card α₀ = 0 := Fintype.card_eq_zero
      rw [hcard, hc₀, zero_add]
      exact ih₁.trans (Nat.pow_le_pow_right (by decide) (hle₁.trans card_erase_le))
    by_cases he₁ : IsEmpty α₁
    · have hc₁ : Fintype.card α₁ = 0 := Fintype.card_eq_zero
      rw [hcard, hc₁, add_zero]
      exact ih₀.trans (Nat.pow_le_pow_right (by decide) (hle₀.trans card_erase_le))
    rw [not_isEmpty_iff] at he₀ he₁
    obtain ⟨x₀⟩ := he₀
    obtain ⟨x₁⟩ := he₁
    have h0_mem : 0 ∈ activeLevels (a + 1) f := by
      rw [activeLevels, mem_filter, mem_range]
      refine ⟨Nat.zero_lt_succ a, x₁.val, x₀.val, by simp, ?_⟩
      intro hd2
      simp only [zero_add, pow_one, Nat.cast_ofNat] at hd2
      exact x₁.property ((dvd_sub_left x₀.property).mp hd2)
    have herase : ((activeLevels (a + 1) f).erase 0).card + 1 = (activeLevels (a + 1) f).card :=
      card_erase_add_one h0_mem
    calc
      Fintype.card α = Fintype.card α₀ + Fintype.card α₁ := hcard
      _ ≤ 2 ^ ((activeLevels (a + 1) f).erase 0).card +
            2 ^ ((activeLevels (a + 1) f).erase 0).card :=
          Nat.add_le_add
            (ih₀.trans (Nat.pow_le_pow_right (by decide) hle₀))
            (ih₁.trans (Nat.pow_le_pow_right (by decide) hle₁))
      _ = 2 ^ (((activeLevels (a + 1) f).erase 0).card + 1) := by rw [pow_succ', two_mul]
      _ = 2 ^ (activeLevels (a + 1) f).card := by rw [herase]

end UltrametricTrie

section CyclotomicEvalOne

lemma prim_two_pow_of_val {a v : ℕ} {d : ℤ} {ζ₂ : ℂ}
    (hζ : IsPrimitiveRoot ζ₂ (2 ^ a)) (hv : v < a)
    (h1 : ((2 ^ v : ℕ) : ℤ) ∣ d) (h2 : ¬ ((2 ^ (v + 1) : ℕ) : ℤ) ∣ d) :
    IsPrimitiveRoot (ζ₂ ^ d) (2 ^ (a - v)) := by
  obtain ⟨q, hq⟩ := h1
  have hnq : ¬ (2 : ℤ) ∣ q := by
    intro h2q
    apply h2
    rw [hq, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_dvd_mul_left _ h2q
  have hpow : IsPrimitiveRoot (ζ₂ ^ (2 ^ v)) (2 ^ (a - v)) :=
    hζ.pow (pow_pos (by decide) a) (by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hv)])
  have hcop : q.natAbs.Coprime (2 ^ (a - v)) :=
    (coprime_int Nat.prime_two hnq).pow_right (a - v)
  rw [hq, zpow_mul, zpow_natCast]
  exact root_pow_int hpow hcop

lemma cyclotomic_coprime_rat {n₁ n₂ : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂) (hne : n₁ ≠ n₂) :
    IsCoprime (cyclotomic n₁ ℚ) (cyclotomic n₂ ℚ) := by
  rw [(cyclotomic.irreducible_rat h1).coprime_iff_not_dvd]
  rintro ⟨q, hq⟩
  have hqu : IsUnit q :=
    ((cyclotomic.irreducible_rat h2).isUnit_or_isUnit hq).resolve_left
      (cyclotomic.irreducible_rat h1).not_isUnit
  have hqC := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hq
  rw [Polynomial.map_mul, map_cyclotomic, map_cyclotomic] at hqC
  have hquC : IsUnit (q.map (algebraMap ℚ ℂ)) := hqu.map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
  let e := Complex.exp (2 * Real.pi * Complex.I / n₂)
  have hw2 : IsPrimitiveRoot e n₂ := Complex.isPrimitiveRoot_exp n₂ h2.ne'
  have : NeZero (n₁ : ℂ) := ⟨by exact_mod_cast h1.ne'⟩
  have : NeZero (n₂ : ℂ) := ⟨by exact_mod_cast h2.ne'⟩
  have hr2 : eval e (cyclotomic n₂ ℂ) = 0 := ((isRoot_cyclotomic_iff).mpr hw2).eq_zero
  rw [hqC, Polynomial.eval_mul] at hr2
  have hqe_ne : eval e (q.map (algebraMap ℚ ℂ)) ≠ 0 :=
    (hquC.map (Polynomial.evalRingHom e)).ne_zero
  have hr1 : IsRoot (cyclotomic n₁ ℂ) e := (mul_eq_zero.mp hr2).resolve_right hqe_ne
  have hw1 := (isRoot_cyclotomic_iff).mp hr1
  exact hne (hw1.unique hw2)

lemma two_pow_card_dvd_eval_one {a : ℕ} {V : Finset ℕ} (hV : ∀ v ∈ V, v < a)
    {D : ℤ[X]} (hroot : ∀ v ∈ V, ∃ ξ : ℂ, IsPrimitiveRoot ξ (2 ^ (a - v)) ∧ aeval ξ D = 0) :
    ((2 ^ V.card : ℕ) : ℤ) ∣ eval 1 D := by
  have hdvd_int : ∀ v ∈ V, cyclotomic (2 ^ (a - v)) ℤ ∣ D := by
    intro v hv
    obtain ⟨ξ, hξ, h0⟩ := hroot v hv
    have hpos : 0 < 2 ^ (a - v) := pow_pos (by decide) _
    rw [cyclotomic_eq_minpoly hξ hpos]
    exact minpoly.isIntegrallyClosed_dvd (hξ.isIntegral hpos) h0
  have hdvd_rat : (∏ v ∈ V, cyclotomic (2 ^ (a - v)) ℚ) ∣ D.map (algebraMap ℤ ℚ) := by
    apply Finset.prod_dvd_of_coprime
    · intro v₁ hv₁ v₂ hv₂ hne
      apply cyclotomic_coprime_rat (pow_pos (by decide) _) (pow_pos (by decide) _)
      intro heq
      have hsub := Nat.pow_right_injective (by decide : 1 < 2) heq
      have hlt₁ := hV v₁ hv₁
      have hlt₂ := hV v₂ hv₂
      omega
    · intro v hv
      have hm := Polynomial.map_dvd (algebraMap ℤ ℚ) (hdvd_int v hv)
      rwa [map_cyclotomic] at hm
  let P : ℤ[X] := ∏ v ∈ V, cyclotomic (2 ^ (a - v)) ℤ
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun v _ => cyclotomic.monic _ ℤ
  have hP_map : P.map (algebraMap ℤ ℚ) = ∏ v ∈ V, cyclotomic (2 ^ (a - v)) ℚ := by
    simp [P, Polynomial.map_prod]
  have hP_dvd : P ∣ D :=
    (Polynomial.map_dvd_map (algebraMap ℤ ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))
      hP_monic).mp (hP_map.symm ▸ hdvd_rat)
  have heval_dvd : eval 1 P ∣ eval 1 D := Polynomial.eval_dvd hP_dvd
  have heval_P : eval 1 P = ((2 ^ V.card : ℕ) : ℤ) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    dsimp [P]
    rw [Polynomial.eval_prod]
    have h2 : ∀ v ∈ V, eval 1 (cyclotomic (2 ^ (a - v)) ℤ) = (2 : ℤ) := by
      intro v hv
      have hlt := hV v hv
      have hsub : a - v = (a - v - 1) + 1 := by omega
      rw [hsub]
      simp
    rw [Finset.prod_congr rfl h2, Finset.prod_const]
  rwa [← heval_P]

lemma eval_one_mask (N : ℕ) {α : Type} [Fintype α] (g : α → ℤ) :
    eval 1 (mask N g) = (Fintype.card α : ℤ) := by
  simp [mask, Polynomial.eval_finsetSum]

end CyclotomicEvalOne

section SpectralBinaryDivisibility

variable {p m a R n : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {A : I → ℤ} {B : J → ℤ}

lemma Pair.col_mult_dvd_low_diff [NeZero p] [NeZero m]
    (h : Pair ℂ (p * m * (2 ^ a * R)) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p ^ n)
    (hR_odd : Odd R) (hR_cop : p.Coprime R)
    (hne_low : ∃ u₁ u₂ : ZMod p, Fintype.card (Class p A u₁) ≠ Fintype.card (Class p A u₂))
    (x : ZMod m) {α : Type} [Fintype α] (tOf : α → ZMod p) (ht_inj : Injective tOf)
    (jOf : α → J)
    (hj_dig : ∀ s : α, (B (jOf s) : ZMod (p * m)) = assemble x (tOf s))
    (hj_res : ∀ s₁ s₂ : α, (R : ℤ) ∣ B (jOf s₁) - B (jOf s₂)) :
    ∃ r : ℕ, Fintype.card α ≤ 2 ^ r ∧
      ∀ u v : ZMod p,
        ((2 ^ r : ℕ) : ℤ) ∣
          (Fintype.card (Class p A u) : ℤ) - (Fintype.card (Class p A v) : ℤ) := by
  let f : α → ℤ := fun s => B (jOf s)
  have hpm_ndvd : ∀ {s₁ s₂ : α}, s₁ ≠ s₂ → ¬ ((p * m : ℕ) : ℤ) ∣ f s₁ - f s₂ := by
    intro s₁ s₂ hne hd
    apply hne
    apply ht_inj
    apply digit_inj x
    rw [← hj_dig s₁, ← hj_dig s₂, ← same_iff]
    exact hd
  have hm_dvd : ∀ s₁ s₂ : α, (m : ℤ) ∣ f s₁ - f s₂ := by
    intro s₁ s₂
    rw [same_iff, ← map_intCast (parentDigit p m), ← map_intCast (parentDigit p m) (f s₂)]
    dsimp [f]
    rw [hj_dig s₁, hj_dig s₂, parentDigit_assemble, parentDigit_assemble]
  have hmR_cop : m.Coprime R := by rw [hm]; exact hR_cop.pow_left _
  have hm2_cop : m.Coprime (2 ^ a) := by
    rw [hm]
    exact ((Nat.coprime_two_right.mpr (hp.odd_of_ne_two ho.ne')).pow_left _).pow_right _
  have hR2_cop : R.Coprime (2 ^ a) := (Nat.coprime_two_right.mpr hR_odd).pow_right _
  have hb_cop : p.Coprime (2 ^ a * R) :=
    ((Nat.coprime_two_right.mpr (hp.odd_of_ne_two ho.ne')).pow_right a).mul_right hR_cop
  have : NeZero ((p * m * (2 ^ a * R) : ℕ) : ℂ) := ⟨h.modulus⟩
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ (p * m * (2 ^ a * R))
  have hpn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hsep : Sep (2 ^ a) f := by
    intro s₁ s₂ hd2
    by_contra hne
    have hmb_dvd : ((m * (2 ^ a * R) : ℕ) : ℤ) ∣ f s₁ - f s₂ := by
      have hmR_dvd : ((m * R : ℕ) : ℤ) ∣ f s₁ - f s₂ := by
        rw [Nat.cast_mul]
        exact (cop_int hmR_cop).mul_dvd (hm_dvd s₁ s₂) (hj_res s₁ s₂)
      have hmR2_cop : (m * R).Coprime (2 ^ a) := hm2_cop.mul_left hR2_cop
      rw [show m * (2 ^ a * R) = (m * R) * 2 ^ a by ring, Nat.cast_mul]
      exact (cop_int hmR2_cop).mul_dvd hmR_dvd hd2
    have hω : IsPrimitiveRoot (w ^ (m * (2 ^ a * R))) p := hw.pow h.pos (by ring)
    have ht_zero : ∀ q : ℕ, ¬ p ∣ q →
        ∑ i : I, (1 : ℂ) * (w ^ (m * (2 ^ a * R))) ^ ((q : ℤ) * A i) = 0 := by
      intro q hqp
      have he := h.flip.shift hp hm hw (hpm_ndvd hne)
        (raise_shift hp (NeZero.ne m) hb_cop hqp)
        (dvd_sub (dvd_mul_right _ (q : ℤ)) hmb_dvd)
      rw [← he]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_mul, ← zpow_natCast w (m * (2 ^ a * R)), ← zpow_mul, ← mul_assoc]
    obtain ⟨u₁, u₂, hu_ne⟩ := hne_low
    have he₁ := equal_on_low hω hpn A (fun _ => (1 : ℂ)) u₁ ht_zero
    have he₂ := equal_on_low hω hpn A (fun _ => (1 : ℂ)) u₂ ht_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at he₁ he₂
    have hce : (Fintype.card (Class p A u₁) : ℂ) = Fintype.card (Class p A u₂) :=
      mul_left_cancel₀ hpn (he₁.symm.trans he₂)
    exact hu_ne (by exact_mod_cast hce)
  let V := activeLevels a f
  refine ⟨V.card, sep_two_pow_card_le a f hsep, ?_⟩
  intro u v
  have hV_lt : ∀ l ∈ V, l < a := fun l hl => mem_range.mp (mem_filter.mp hl).1
  let D : ℤ[X] := mask (2 ^ a) (fun i : Class p A u => A i.val) -
    mask (2 ^ a) (fun i : Class p A v => A i.val)
  have hdvd := two_pow_card_dvd_eval_one hV_lt (D := D) ?_
  · simpa [D, eval_one_mask] using hdvd
  intro l hl
  obtain ⟨hla, s₁, s₂, h1, h2⟩ := mem_filter.mp hl
  rw [mem_range] at hla
  have hne : s₁ ≠ s₂ := by rintro rfl; simp at h2
  have hpmR_cop : (p * m * R).Coprime (2 ^ a) := by
    have hpm2 : (p * m).Coprime (2 ^ a) :=
      ((Nat.coprime_two_right.mpr (hp.odd_of_ne_two ho.ne')).pow_right a).mul_left hm2_cop
    exact hpm2.mul_left hR2_cop
  obtain ⟨c₂, hc₂_dvd, hc₂_one⟩ := splitter hpmR_cop
  have hw_ord : p * m * (2 ^ a * R) = (p * m * R) * 2 ^ a := by ring
  have hw' : IsPrimitiveRoot w ((p * m * R) * 2 ^ a) := hw_ord ▸ hw
  have hpos' : 0 < (p * m * R) * 2 ^ a := hw_ord ▸ h.pos
  have hζ₂ : IsPrimitiveRoot (w ^ c₂) (2 ^ a) := isPrimitiveRoot_strip hpos' hc₂_dvd hc₂_one hw'
  let ξ := (w ^ c₂) ^ (f s₁ - f s₂)
  have hξ : IsPrimitiveRoot ξ (2 ^ (a - l)) := prim_two_pow_of_val hζ₂ hla h1 h2
  refine ⟨ξ, hξ, ?_⟩
  have h2a_ne : (2 ^ a : ℕ) ≠ 0 := pow_ne_zero a (by decide)
  have h2el_ne : (2 ^ (a - l) : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have h2dvd : 2 ^ (a - l) ∣ 2 ^ a := Nat.pow_dvd_pow 2 (Nat.sub_le a l)
  dsimp [D]
  rw [map_sub, eval_mask h2a_ne h2el_ne h2dvd hξ, eval_mask h2a_ne h2el_ne h2dvd hξ, sub_eq_zero]
  have hω : IsPrimitiveRoot (w ^ (m * (2 ^ a * R))) p := hw.pow h.pos (by ring)
  have ht_zero : ∀ q : ℕ, ¬ p ∣ q →
      ∑ i : I, ξ ^ A i * (w ^ (m * (2 ^ a * R))) ^ ((q : ℤ) * A i) = 0 := by
    intro q hqp
    have hpm_c₂ : ((p * m : ℕ) : ℤ) ∣ c₂ :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right (p * m) R)) hc₂_dvd
    have hnd : ¬ ((p * m : ℕ) : ℤ) ∣
        c₂ * (f s₁ - f s₂) + ((m * (2 ^ a * R) : ℕ) : ℤ) * (q : ℤ) :=
      mt (dvd_add_right (dvd_mul_of_dvd_left hpm_c₂ _)).mp
        (raise_shift hp (NeZero.ne m) hb_cop hqp)
    have hmod : ((m * (2 ^ a * R) : ℕ) : ℤ) ∣
        (c₂ * (f s₁ - f s₂) + ((m * (2 ^ a * R) : ℕ) : ℤ) * (q : ℤ)) - (f s₁ - f s₂) := by
      have hmR_dvd : ((m * R : ℕ) : ℤ) ∣ f s₁ - f s₂ := by
        rw [Nat.cast_mul]
        exact (cop_int hmR_cop).mul_dvd (hm_dvd s₁ s₂) (hj_res s₁ s₂)
      have h1_part : ((m * (2 ^ a * R) : ℕ) : ℤ) ∣ (c₂ - 1) * (f s₁ - f s₂) := by
        rw [show ((m * (2 ^ a * R) : ℕ) : ℤ) = ((2 ^ a : ℕ) : ℤ) * ((m * R : ℕ) : ℤ) by
          push_cast; ring]
        exact mul_dvd_mul hc₂_one hmR_dvd
      convert dvd_add h1_part (dvd_mul_right ((m * (2 ^ a * R) : ℕ) : ℤ) (q : ℤ)) using 1
      ring
    have he := h.flip.shift hp hm hw (hpm_ndvd hne) hnd hmod
    rw [← he]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [ξ]
    simp only [← zpow_natCast w (m * (2 ^ a * R)), ← zpow_mul, ← zpow_add₀ (hw.ne_zero h.pos.ne')]
    congr 1
    push_cast
    ring
  have heu := equal_on_low hω hpn A (fun i => ξ ^ A i) u ht_zero
  have hev := equal_on_low hω hpn A (fun i => ξ ^ A i) v ht_zero
  exact mul_left_cancel₀ hpn (heu.symm.trans hev)

lemma Pair.row_share_dvd_high_diff [NeZero p] [NeZero m]
    (h : Pair ℂ (p * m * (2 ^ a * R)) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p ^ n)
    (hR_odd : Odd R) (hR_cop : p.Coprime R)
    (hne_high : ¬ EvenHigh p m B)
    {α : Type} [Fintype α] (uOf : α → ZMod p) (hu_inj : Injective uOf)
    (iOf : α → I)
    (hi_dig : ∀ s : α, (A (iOf s) : ZMod p) = uOf s)
    (hi_res : ∀ s₁ s₂ : α, (R : ℤ) ∣ A (iOf s₁) - A (iOf s₂)) :
    ∃ r : ℕ, Fintype.card α ≤ 2 ^ r ∧
      ∀ (x : ZMod m) (t₁ t₂ : ZMod p),
        ((2 ^ r : ℕ) : ℤ) ∣
          (Fintype.card (Class (p * m) B (assemble x t₁)) : ℤ) -
            (Fintype.card (Class (p * m) B (assemble x t₂)) : ℤ) := by
  let f : α → ℤ := fun s => A (iOf s)
  have hp_ndvd : ∀ {s₁ s₂ : α}, s₁ ≠ s₂ → ¬ (p : ℤ) ∣ f s₁ - f s₂ := by
    intro s₁ s₂ hne hd
    apply hne
    apply hu_inj
    rw [← hi_dig s₁, ← hi_dig s₂, ← same_iff]
    exact hd
  have hb_cop : p.Coprime (2 ^ a * R) :=
    ((Nat.coprime_two_right.mpr (hp.odd_of_ne_two ho.ne')).pow_right a).mul_right hR_cop
  have hpm_b_cop : (p * m).Coprime (2 ^ a * R) := by
    rw [hm, ← pow_succ']
    exact hb_cop.pow_left _
  obtain ⟨c, hs_c, hd_c⟩ := splitter hpm_b_cop
  have : NeZero ((p * m * (2 ^ a * R) : ℕ) : ℂ) := ⟨h.modulus⟩
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ (p * m * (2 ^ a * R))
  have hζ : IsPrimitiveRoot (w ^ c) (2 ^ a * R) := isPrimitiveRoot_strip h.pos hs_c hd_c hw
  have hR2_cop : R.Coprime (2 ^ a) := (Nat.coprime_two_right.mpr hR_odd).pow_right _
  have hsep : Sep (2 ^ a) f := by
    intro s₁ s₂ hd2
    by_contra hne
    have hb_dvd : ((2 ^ a * R : ℕ) : ℤ) ∣ f s₁ - f s₂ := by
      rw [mul_comm (2 ^ a) R, Nat.cast_mul]
      exact (cop_int hR2_cop).mul_dvd (hi_res s₁ s₂) hd2
    apply hne_high
    intro x t₁ t₂
    have hcr := h.cross hp hm hb_cop hs_c hd_c hw (assembled x t₁ t₂) (hp_ndvd hne)
    have hblk : ∀ y : ZMod (p * m),
        block (w ^ c) (p * m) B y (f s₁ - f s₂) = Fintype.card (Class (p * m) B y) := by
      intro y
      rw [block_sum]
      have h1 : ∀ j : Class (p * m) B y, (w ^ c) ^ ((f s₁ - f s₂) * B j.val) = 1 := fun j =>
        (root_eq hζ _).mpr (dvd_mul_of_dvd_left hb_dvd _)
      simp [h1]
    rw [hblk, hblk] at hcr
    exact_mod_cast hcr
  let V := activeLevels a f
  refine ⟨V.card, sep_two_pow_card_le a f hsep, ?_⟩
  intro x t₁ t₂
  have hV_lt : ∀ l ∈ V, l < a := fun l hl => mem_range.mp (mem_filter.mp hl).1
  let D : ℤ[X] := mask (2 ^ a) (fun j : Class (p * m) B (assemble x t₁) => B j.val) -
    mask (2 ^ a) (fun j : Class (p * m) B (assemble x t₂) => B j.val)
  have hdvd := two_pow_card_dvd_eval_one hV_lt (D := D) ?_
  · simpa [D, eval_one_mask] using hdvd
  intro l hl
  obtain ⟨hla, s₁, s₂, h1, h2⟩ := mem_filter.mp hl
  rw [mem_range] at hla
  have hne : s₁ ≠ s₂ := by rintro rfl; simp at h2
  obtain ⟨qR, hqR⟩ := hi_res s₁ s₂
  have hb_pos : 0 < 2 ^ a * R := Nat.pos_of_mul_pos_left h.pos
  have hζ₂ : IsPrimitiveRoot ((w ^ c) ^ R) (2 ^ a) :=
    hζ.pow hb_pos (mul_comm (2 ^ a) R)
  have h1' : ((2 ^ l : ℕ) : ℤ) ∣ qR := by
    rw [hqR] at h1
    exact (cop_int ((Nat.coprime_two_left.mpr hR_odd).pow_left l)).dvd_of_dvd_mul_left h1
  have h2' : ¬ ((2 ^ (l + 1) : ℕ) : ℤ) ∣ qR := by
    intro hc
    apply h2
    rw [hqR]
    exact dvd_mul_of_dvd_right hc _
  let ξ := ((w ^ c) ^ R) ^ qR
  have hξ : IsPrimitiveRoot ξ (2 ^ (a - l)) := prim_two_pow_of_val hζ₂ hla h1' h2'
  refine ⟨ξ, hξ, ?_⟩
  have h2a_ne : (2 ^ a : ℕ) ≠ 0 := pow_ne_zero a (by decide)
  have h2el_ne : (2 ^ (a - l) : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have h2dvd : 2 ^ (a - l) ∣ 2 ^ a := Nat.pow_dvd_pow 2 (Nat.sub_le a l)
  dsimp [D]
  rw [map_sub, eval_mask h2a_ne h2el_ne h2dvd hξ, eval_mask h2a_ne h2el_ne h2dvd hξ, sub_eq_zero]
  have hcr := h.cross hp hm hb_cop hs_c hd_c hw (assembled x t₁ t₂) (hp_ndvd hne)
  rw [block_sum, block_sum] at hcr
  have hξ_eq : ∀ b_val : ℤ, ξ ^ b_val = (w ^ c) ^ ((f s₁ - f s₂) * b_val) := by
    intro b_val
    dsimp [ξ]
    rw [hqR, ← zpow_natCast (w ^ c) R, ← zpow_mul, ← zpow_mul, mul_assoc]
  simpa only [hξ_eq] using hcr

end SpectralBinaryDivisibility

end TruthMines.OddFuglede
