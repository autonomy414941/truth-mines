module

public import TruthMines.Results.TotallyRealFiniteFold.DoublePell
public import TruthMines.Results.TotallyRealFiniteFold.Scales
public import TruthMines.Results.TotallyRealFiniteFold.Window

/-!
# A finite-fiber test for the natural numbers in the ring of integers

One parameter per real place prevents a large conjugate of the input
from escaping the norm estimate. A single elliptic height test controls
both Pell indices at the largest parameter. Conversely, powers of fixed
algebraic integers realize every sufficiently large natural number.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField Real

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

def Good (S : Finset (EC K)) (r q N : ℕ) (t : 𝓞 K) (A : InfinitePlace K → 𝓞 K) : Prop :=
  Nonneg t ∧ (∀ w, (places K : ℝ) * (16 * (1 + ev w t ^ 2)) ^ places K ≤ ev w (scale A)) ∧
  ∃ H, Window S (scale A ^ r) H ∧ ∀ v, Shape N v (A v) ∧ DoublePell q (A v) t H

/-- S, r, q and N are fixed once and for all, independently of t. -/
theorem natural_test (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ (S : Finset (EC K)) (r q N n₀ : ℕ), Threshold K N ∧
      (∀ J : 𝓞 K, {H | Window S J H}.Finite) ∧
      (∀ t : 𝓞 K, {A | Good S r q N t A}.Finite) ∧
      ∀ x : 𝓞 K, (∃ n : ℕ, x = n) ↔ Nonneg x ∧ ∃ A, Good S r q N (x + n₀) A := by
  classical
  obtain ⟨S, a, B, ha, hb, hi, lo⟩ := height_test K
  obtain ⟨D, hd, hp⟩ := parameters K
  obtain ⟨k, r, q, hs⟩ := choose_scales ha hb hd
  obtain ⟨N, hN, hcut⟩ := index_cutoff hb (places_pos K) r
  have hn : Threshold K N := hN
  obtain ⟨n₀, hn₀, hoff⟩ := choose_offset N (places K)
  have pin (t : 𝓞 K) (A : InfinitePlace K → 𝓞 K) (h : Good S r q N t A) :
      ∃ n : ℕ, t = n ∧ ∀ i w, |ev w (A i)| ≤ parameterBound q n := by
    obtain ⟨ht, ht', H, hh, hu⟩ := h
    obtain ⟨v, hm, hall, hscale⟩ := Shape.peak (A := A) (fun i => (hu i).1) hn
    let M := ev v (A v)
    have hm' : 1 ≤ M := le_trans (by norm_num : (1 : ℝ) ≤ 2) (hn.two.trans hm)
    have hl : 1 ≤ ((places K : ℝ) * M ^ 2) ^ r := by
      have hd' : (1 : ℝ) ≤ places K := by exact_mod_cast places_pos K
      exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hd' (one_le_pow₀ hm'))
    have hj (w : InfinitePlace K) : ev w (scale A ^ r) ≤ ((places K : ℝ) * M ^ 2) ^ r := by
      rw [map_pow]
      exact pow_le_pow_left₀ (le_trans (by positivity) (ht' w)) (hscale w) _
    have hhi := (hi _ _ _ hl hj hh v).2
    have hsmall := small_of_scale (zero_le_one.trans hm') ht' hscale
    obtain ⟨n, he, hu'⟩ := (hu v).2.pin (hu v).1 hn hsmall (ht v)
      (mul_nonneg (zero_le_one.trans hb) (sq_nonneg _)) hhi (fun i => hcut M i hm)
    exact ⟨n, he, fun i w => (hall i w).trans hu'⟩
  refine ⟨S, r, q, N, n₀, hn, ?_, ?_, ?_⟩
  · intro J
    obtain ⟨L, hl, hj⟩ := upper (fun w => ev w J)
    apply (finite_box K (exp (B * (1 + log L) ^ 2))).subset
    intro H h v
    obtain ⟨h1, h2⟩ := hi J H L hl hj h v
    rwa [abs_of_nonneg (zero_le_one.trans h1)]
  · intro t
    by_cases h : ∃ n : ℕ, t = n
    · obtain ⟨n, rfl⟩ := h
      apply (Set.Finite.pi' (fun _ : InfinitePlace K => finite_box K (parameterBound q n))).subset
      intro A hA
      obtain ⟨m, hm, hu⟩ := pin _ _ hA
      have hmn : n = m := Nat.cast_injective (R := 𝓞 K) hm
      subst m
      exact hu
    · exact Set.finite_empty.subset fun A hA =>
        False.elim (h (let ⟨n, he, _⟩ := pin _ _ hA; ⟨n, he⟩))
  · intro x
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨fun w => by rw [map_natCast]; positivity, ?_⟩
      rw [← Nat.cast_add]
      let n := m + n₀
      have he : n₀ ≤ n := Nat.le_add_left _ _
      have hn' := hn₀.trans he
      obtain ⟨hN', ht⟩ := hoff n he
      obtain ⟨A, hshape, hv, hl⟩ := hp n N hn' hN'
      obtain ⟨hj, h2, h4, hu⟩ := hs n hn'
      have hJ (w : InfinitePlace K) : exp (B * (((k * n : ℕ) : ℝ) + 1)) ≤ ev w (scale A ^ r) := by
        rw [map_pow]
        exact hj.trans (pow_le_pow_left₀ (exp_pos _).le (hl w) r)
      obtain ⟨H, hh, hH⟩ := lo (k * n) _ hJ
      exact ⟨A, fun w => by rw [map_natCast]; positivity,
        fun w => by rw [map_natCast]; exact ht.trans (hl w),
        H, hh, fun v => ⟨hshape v, DoublePell.realize (hshape v) hn hn' (hv v) h2
          (fun w => h4.trans (hH w)) (fun w => hu.trans (hH w))⟩⟩
    · rintro ⟨hx, A, h⟩
      obtain ⟨n, he, _⟩ := pin _ _ h
      obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
      have he' := congrArg (ev v) he
      rw [map_add, map_natCast, map_natCast] at he'
      have hle : n₀ ≤ n := by exact_mod_cast (show (n₀ : ℝ) ≤ n by linarith [hx v])
      exact ⟨n - n₀, by rw [Nat.cast_sub hle, ← he, add_sub_cancel_right]⟩

end TruthMines.Results.TotallyRealFiniteFold
