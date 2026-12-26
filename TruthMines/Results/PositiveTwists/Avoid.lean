module

public import TruthMines.Results.PositiveTwists.Cutoff
public import TruthMines.Results.PositiveTwists.TraceBounds
public import Mathlib.Analysis.Real.Cardinality

/-! # Avoiding an arbitrary sequence of countable sets, simultaneously at all primes -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

variable {ℓ : Nat.Primes} {R : ℝ} {p : Nat.Primes} {a a' : ℂ × ℂ}
variable {S : Cutoff b ℓ R} {v : Free b → Nat.Primes → ℂ × ℂ} {s : Nat.Primes → ℂ}

def Cutoff.values (S : Cutoff b ℓ R) (s : Nat.Primes → ℂ) (v : Free b → Nat.Primes → ℂ × ℂ)
    (t : Free b) (p : Nat.Primes) :=
  scaled (s p) (spectrum S.large (S.knobs p t (v t p)))

theorem Cutoff.collision (hv : Controls R v) (hs : s p ≠ 0)
    {t u : Free b} {z : ℂ} (ht : z ∈ S.values s v t p) (hu : z ∈ S.values s v u p) : t = u := by
  unfold Cutoff.values scaled at ht hu
  obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp ht
  obtain ⟨w',hw',he⟩ := Multiset.mem_map.mp hu
  have he' : w' = w := mul_left_cancel₀ hs he
  subst w'
  have hm := S.disp p t u (hv.size t p) (hv.size u p)
  have hn : S.scale p * ‖v t p - v u p‖ ≤ dist t u / 10 := by
    refine (mul_le_mul_of_nonneg_left (hv.lip t u p) (S.nonneg _)).trans ?_
    rw [← mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right
      ((S.reserve p).trans (min_le_right _ _)) (dist_nonneg (x := t) (y := u))]
  apply Subtype.ext
  rw [← S.middle p t (v t p), ← S.middle p u (v u p)]
  apply root_unique (spectrum_unit S.large _ w hw)
    ((root_eval S.large _ _).mp hw) ((root_eval S.large _ _).mp hw')
  · rw [S.middle, S.middle]
    exact hm.1.trans hn
  · rw [S.middle, S.middle]
    exact hm.2.trans hn

theorem Cutoff.avoid (S : Cutoff b ℓ R) (hv : Controls R v) (hs : ∀ p, s p ≠ 0)
    (Z : Nat.Primes → Set ℂ) (hZ : ∀ p, (Z p).Countable) :
    ∃ t, ∀ p, ∀ z ∈ S.values s v t p, z ∉ Z p := by
  let Bad (p : Nat.Primes) (z : ℂ) := {t : Free b | z ∈ S.values s v t p}
  have hb (p : Nat.Primes) (z : ℂ) : (Bad p z).Subsingleton :=
    fun _ ht _ hu => Cutoff.collision hv (hs p) ht hu
  have hm : (⋃ p, ⋃ z ∈ Z p, Bad p z).Countable :=
    countable_iUnion fun p => (hZ p).biUnion (fun z _ => (hb p z).countable)
  by_contra! hf
  have hc : (Icc (10*width b) (11*width b)).Countable := by
    apply (hm.image (fun t => t.val)).mono
    intro y hy
    let t : Free b := ⟨y,hy⟩
    obtain ⟨p,z,h1,h2⟩ := hf t
    exact ⟨t, mem_iUnion.mpr ⟨p, mem_iUnion₂.mpr ⟨z,h2,h1⟩⟩, rfl⟩
  linarith [Cardinal.Real.Icc_countable_iff.mp hc, width_pos S.large]

theorem scaled_conj (hb : 7 ≤ b) (c : Box b) {g : ℂ} (h : conj g = g) :
    (scaled g (spectrum hb c)).map conj = scaled g (spectrum hb c) := by
  have he := congrArg (scaled g) (closed_conj hb c)
  simpa only [scaled, Multiset.map_map, Function.comp_def, map_mul, h] using he

theorem Cutoff.parameters (S : Cutoff b ℓ R) (hv : Controls R v)
    (hs : ∀ p, s p = 1 ∨ s p = -1)
    (Z : Nat.Primes → Set ℂ) (hZ : ∀ p, (Z p).Countable) :
    ∃ t, Parameters b Z (S.values s v t) := by
  have hu (p : Nat.Primes) : ‖s p‖ = 1 := by rcases hs p with h|h <;> simp [h]
  have hn (p : Nat.Primes) : s p ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  obtain ⟨t,ht⟩ := S.avoid hv hn Z hZ
  refine ⟨t, fun p => ?_⟩
  let c := S.knobs p t (v t p)
  have hh := scaled_conj S.large c (g := s p) (by rcases hs p with h|h <;> simp [h])
  refine ⟨by simp [values,scaled], Multiset.Nodup.map (mul_right_injective₀ (hn p))
    (spectrum_nodup _ _), fun z hz => ⟨?_,ht p z hz⟩, hh, ?_, power_positive _ hh⟩
  · unfold Cutoff.values scaled at hz
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hz
    rw [norm_mul, hu, spectrum_unit S.large _ w hw, one_mul]
  · change (scaled (s p) (spectrum S.large c)).prod = 1
    rcases hs p with h|h
    · simp [scaled, h, determinant]
    · simp [scaled, h, Multiset.prod_map_neg, determinant, pow_mul]

end Local

end TruthMines.Results.PositiveTwists
