module

public import TruthMines.Results.SparseLehmer.Angular
public import TruthMines.Results.SparseLehmer.OrbitEnergy
public import TruthMines.Results.SparseLehmer.PrimePowers
public import TruthMines.Results.SparseLehmer.PrimeStar
public import TruthMines.Results.SparseLehmer.Primes

/-!
# The cubic bound for an orbit without a common exponent

The common radial displacement is `ε/d`, where `ε = 1/(100 m³)`. At exponents
up to `T = m² log m`, arithmetic and smoothing together cost at most
`5 T ε` per conjugate. The diagonal costs an additional `2200 k log m`.
There are at least `m²/16` prime layers. For `m = 100000 k` their combined
gain in the positive quadratic form dominates both costs if the logarithmic
Mahler measure is smaller than `ε`.
-/

@[expose] public section

namespace TruthMines.Results.SparseLehmer

open Core.NumberTheory.MahlerMeasure.LogKernel Real Polynomial Finset

private lemma cross_error {a b d t H T ε : ℝ}
    (hH : 0 ≤ H) (hH' : H ≤ ε) (he : d * t = ε) (ha : a ≤ T) (hb : b ≤ T)
    (hT : 0 ≤ T) : (a + b) * (H + d * t / 2) ≤ 5 * T * ε := by
  have he' : 0 ≤ ε := hH.trans hH'
  rw [he]
  have h := mul_le_mul_of_nonneg_right (add_le_add ha hb) (show 0 ≤ H + ε / 2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hH' hT]

private lemma diagonal_error {a d t H T ε : ℝ} (hH : 0 ≤ H) (hH' : H ≤ ε)
    (he : d * t = ε) (ha : a ≤ T) (hT : 1 ≤ T) :
    (2 * a + 2) * H + (a - 1) * (d * t) ≤ 5 * T * ε := by
  have he' := hH.trans hH'
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right ha hH, mul_le_mul_of_nonneg_right ha he',
    mul_le_mul_of_nonneg_left hH' (show 0 ≤ T by linarith),
    mul_le_mul_of_nonneg_right hT hH]

private lemma common_error {m : ℝ} (hm : 0 < m) (d : ℝ) :
    d * (5 * (m ^ 2 * log m) * (1 / (100 * m ^ 3))) = d * log m / (20 * m) := by
  field_simp
  ring

/-- The prime argument only needs an estimate on the diagonal entries.
The sparse proof supplies one by angular transfer. A degree bound can instead
use the discriminant of each orbit of powered conjugates. -/
theorem orbit_bound_of_diagonal {P : ℤ[X]} {s : Finset O} (hs : Orbit s)
    (hP : P.map (algebraMap ℤ O) = poly s)
    (φ : O →+* ℂ) (hφ : Function.Injective φ) (hH : 0 < logMass s φ)
    {m : ℕ} (hm100 : (100 : ℝ) ≤ m)
    (hdiagonal : ∀ t : ℝ, 0 < t → (#s : ℝ) * t = 1 / (100 * (m : ℝ)^3) →
      ∀ a : ℕ, 0 < a → (a : ℝ) ≤ m^2 * log m → a = 1 ∨ (a.Prime ∧ m < a) →
        energy s (layer φ t a) (layer φ t a) ≤
          m * ((#s : ℝ) * log m) / 40 +
            #s * ((2 * a + 2 : ℝ) * logMass s φ + (a - 1 : ℝ) * (#s * t))) :
    1 / (100 * (m : ℝ) ^ 3) ≤ logMass s φ := by
  by_contra! hsmall
  let d : ℝ := #s
  let T := (m : ℝ) ^ 2 * log m
  let ε := 1 / (100 * (m : ℝ) ^ 3)
  let t := ε / d
  let L := d * log m
  let U := L / (20 * m)
  let D := m * L / 40
  have hd : 0 < d := Nat.cast_pos.mpr (card_pos.mpr hs.inhabited)
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hlog := one_le_log_large hm100
  have hlog0 : 0 < log m := by linarith
  have hL : 0 < L := mul_pos hd hlog0
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) hlog
  have hε : 0 < ε := by unfold ε; positivity
  have ht : 0 < t := div_pos hε hd
  have htε : d * t = ε := mul_div_cancel₀ _ hd.ne'
  have hu : d * (5 * T * ε) = U := common_error hm0 d
  have hM : logMass s φ ≤ ε := hsmall.le
  obtain ⟨S, hN, hS⟩ := select_primes hm100
  have h1S : 1 ∉ S := fun h ↦ (hS 1 h).1.ne_one rfl
  have hdiag (a : ℕ) (ha1 : 0 < a) (haT : (a : ℝ) ≤ T)
      (hadm : a = 1 ∨ (a.Prime ∧ m < a)) :
      energy s (layer φ t a) (layer φ t a) ≤ U + D := by
    apply (hdiagonal t ht htε a ha1 haT hadm).trans
    rw [add_comm U D, ← hu]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (diagonal_error hH.le hM htε haT hT) hd.le)
  have hcross (a b n : ℕ) (hab : a ≠ b) (haT : (a : ℝ) ≤ T) (hbT : (b : ℝ) ≤ T)
      (hn : 0 < n) (hdiv : ∀ x ∈ s, (n : O) ∣ ∏ y ∈ s, (x ^ a - y ^ b)) :
      energy s (layer φ t a) (layer φ t b) ≤ U - d * log n := by
    apply (layers_cross hs hφ hH ht hab hn hdiv).trans
    rw [mul_sub, ← hu]
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (cross_error hH.le hM htε haT hbT (by linarith)) hd.le) le_rfl
  have hf (a : ℕ) (haS : a ∈ insert 1 S) (x : O) (_hx : x ∈ s) :
      ‖layer φ t a x‖ < 1 := by
    apply layer_inside ht
    rcases mem_insert.mp haS with rfl | haS
    · exact one_pos
    · exact (hS a haS).1.pos
  refine star_contradiction hm1 hL hN (star_bound (f := layer φ t) (s := s)
    (U := U) (D := D) (L := L) h1S hf (by positivity) ?_ ?_ ?_ ?_)
  · exact hdiag 1 one_pos (by simpa) (.inl rfl)
  · intro p hp
    obtain ⟨hpp, hpm, hpT⟩ := hS p hp
    have h := hcross p 1 p hpp.ne_one hpT (by simpa) hpp.pos
      (fun x hx ↦ by simpa using orbit_eval_div P hP hpp x hx)
    exact h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (log_le_log hm0 (Nat.cast_le.mpr hpm.le)) hd.le) _)
  · intro p hp
    obtain ⟨hpp, hpm, hpT⟩ := hS p hp
    exact hdiag p hpp.pos hpT (.inr ⟨hpp,hpm⟩)
  · intro p hp q hq hpq
    simpa using hcross p q 1 hpq (hS p hp).2.2 (hS q hq).2.2 one_pos (by simp)

/-- Orbit form of the sparse bound, using an arbitrary complex embedding.
The last hypothesis excludes only removable common exponents. -/
theorem orbit_bound {P : ℤ[X]} {s : Finset O} (hs : Orbit s)
    (hP : P.map (algebraMap ℤ O) = poly s)
    (φ : O →+* ℂ) (hφ : Function.Injective φ) (hH : 0 < logMass s φ)
    {k m : ℕ} (hk : #P.support = k) (hk1 : 1 ≤ k) (hkd : k ≤ 2 * #s)
    (hm : (100000 : ℝ) * k ≤ m)
    (hred : ∀ p : ℕ, p.Prime → k < p → expand ℤ p (contract p P) ≠ P) :
    1 / (100 * (m : ℝ) ^ 3) ≤ logMass s φ := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hm100 : (100 : ℝ) ≤ m := by linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hlog := one_le_log_large hm100
  apply orbit_bound_of_diagonal hs hP φ hφ hH hm100
  intro t ht htε a ha1 _ hadm
  let d : ℝ := #s
  let L := d * log m
  let D := m * L / 40
  have hL : 0 < L := mul_pos (Nat.cast_pos.mpr (card_pos.mpr hs.inhabited)) (by linarith)
  have hkφ : #(∏ x ∈ s, (X - C (φ x))).support ≤ k := by
    have h : P.map (φ.comp (algebraMap ℤ O)) = ∏ x ∈ s, (X - C (φ x)) := by
      rw [← Polynomial.map_map, hP, poly, Polynomial.map_prod]
      simp
    rw [← h, ← hk]
    exact card_le_card (support_map_subset _ _)
  have ht1 : t * d ≤ (k : ℝ) := by
    rw [mul_comm, htε]
    have h3 := one_le_pow₀ hm1 (n := 3)
    exact le_trans ((div_le_iff₀ (by positivity : 0 < 100 * (m : ℝ) ^ 3)).mpr
      (show (1 : ℝ) ≤ 1 * (100 * (m : ℝ) ^ 3) by linarith)) hk'
  have ht2 : (k : ℝ) ≤ (m : ℝ) ^ 4 * (t * d) := by
    rw [mul_comm t, htε]
    field_simp
    linarith
  have ha : circleEnergy s (phase ∘ φ) t ≤ D := by
    apply (sparse_energy (fun x hx ↦ ((hs.unit x hx).map φ).ne_zero) hkφ
      (card_pos.mpr hs.inhabited) hk1 hkd ht hlog hm0 ht1 ht2).trans
    have he : 2200 * (k : ℝ) ≤ m / 40 := by linarith
    have := mul_le_mul_of_nonneg_right he hL.le
    unfold D
    change 2200 * (k : ℝ) * d * log m ≤ m * L / 40
    rw [mul_assoc, show d * log m = L from rfl]
    linarith
  have hinj : Set.InjOn (fun x : O ↦ x ^ a) ↑s := by
    rcases hadm with rfl | ⟨hpp,hpm⟩
    · intro x _ y _
      simp
    · have hkm : k ≤ m := by exact_mod_cast (show (k : ℝ) ≤ m by linarith)
      have : Fact a.Prime := ⟨hpp⟩
      exact prime_injOn hs hP (by rw [hk]; omega) (hred a hpp (by omega))
  exact (layers_diagonal hs hφ ht ha1 hinj).trans (add_le_add ha le_rfl)

end TruthMines.Results.SparseLehmer
