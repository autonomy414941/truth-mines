module

public import TruthMines.Results.ExponentialSubspace.Weights

/-! # A sharp zero estimate on a minimal stable space

The multiplicity count at zero first rules out a drop of rank. The
remaining degree then bounds the number of derivatives needed at one.
All parameters are integral and homogeneous in the scale t.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Module Finset
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods

/-- At scale t the degree is Nt, the order at weight b is Rbt,
and the number of derivatives used is Kt. -/
structure Budget (r c B R N K : ℕ) : Prop where
  rows : R*c < r*N
  room : N+K+1 ≤ R*B
  rank : r ≤ K
  orders : r*N + 2*(r*r) < R*c + K

lemma choose_budget {c B r : ℕ} (h : c < B*r) :
    ∃ R N K : ℕ, 0 < R ∧ Budget r c B R N K := by
  let K := r + 2*(r*r) + 1
  have hr : r ≠ 0 := by intro hz; simp [hz] at h
  refine ⟨r*(K+2), c*(K+2)+1, K, by positivity, ⟨?_, ?_, ?_, ?_⟩⟩
  · nlinarith
  · calc
      _ = (c+1)*(K+2) := by ring
      _ ≤ B*r*(K+2) := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  · unfold K; omega
  · rw [show r * (c*(K+2)+1) = r*(K+2)*c+r by ring]
    unfold K
    omega

variable {V J : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [Fintype J]
variable {A : End ℚ V} {p : ℕ → V} {f : J → Dual ℚ V} {b : J → ℕ} {B R N K t : ℕ}

/-- The linear equations imposed at zero. -/
def Vanishes (A : End ℚ V) (p : ℕ → V) (f : J → Dual ℚ V) (b : J → ℕ) (s : ℕ) : Prop :=
  ∀ j k, k < s*b j → f j ((D A ^ k) p 0) = 0

omit [FiniteDimensional ℚ V] [Fintype J] in
lemma vanishes_restrict (hz : Vanishes A p f b t)
    {U : Submodule ℚ V} (hU : ∀ v ∈ U, A v ∈ U) (q : ℕ → U)
    (hq : U.subtype ∘ q = p) :
    Vanishes (A.restrict hU) q (fun j => (f j).comp U.subtype) b t := by
  intro j k hk
  rw [LinearMap.comp_apply, D_pow_map (A.restrict hU) q U.subtype A (fun _ => rfl), hq]
  exact hz j k hk

omit [FiniteDimensional ℚ V] in
lemma jetSpan_restrict {U : Submodule ℚ V} (hU : ∀ v ∈ U, A v ∈ U) (q : ℕ → U)
    (hq : jetSpan A (U.subtype ∘ q) = U) :
    jetSpan (A.restrict hU) q = ⊤ := by
  apply Submodule.map_injective_of_injective U.subtype_injective
  rw [Submodule.map_subtype_top, jetSpan, Submodule.map_span, ← Set.range_comp]
  simpa only [jetSpan, Function.comp_def, D_pow_map (A.restrict hU) q U.subtype A (fun _ => rfl)] using hq

lemma origin_cost (hp : Bounded N p) (hz : Vanishes A p f b t) (hs : (tests f b).Spans)
    (hspan : jetSpan A p = ⊤) :
    t * cost (tests f b) ≤ finrank ℚ V * N + finrank ℚ V * finrank ℚ V := by
  obtain ⟨u, hu⟩ := hs.exists_optimal
  rw [← weight_sum hu, mul_sum]
  refine origin_bound hp hspan hu.isBasis.basis _ ?_
  intro j k hk
  rw [hu.isBasis.basis_apply]
  exact hz (u j) k hk

private lemma impossible_rank {r h c d : ℕ} (hb : Budget r c B R N K) (ht : 0 < t)
    (hh : 0 < h) (hr : h < r) (hd : B*h ≤ d)
    (hu : R*t*d ≤ h*(N*t)+h*h) : False := by
  have hl : N+h < R*B := by have := hb.room; have := hb.rank; omega
  have hv : h*(N*t)+h*h < R*t*d := by
    calc
      _ ≤ h*(N*t)+h*h*t := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ ht) _
      _ = h*t*(N+h) := by ring
      _ < h*t*(R*B) := Nat.mul_lt_mul_of_pos_left hl (by positivity)
      _ = R*t*(B*h) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hd
  exact hv.not_ge hu

lemma full_rank (hA : Split A) (hs : (tests f b).Spans) (hm : Minimal A (tests f b) B)
    (hb : Budget (finrank ℚ V) (cost (tests f b)) B R N K)
    (ht : 0 < t) (hp : Bounded (N*t) p) (hn : p ≠ 0)
    (hz : Vanishes A p f b (R*t)) : jetSpan A p = ⊤ := by
  let U := jetSpan A p
  let hU := hA.stable hp
  let q : ℕ → U := fun m => ⟨p m, hA.coeff_mem hp m⟩
  have hq : U.subtype ∘ q = p := rfl
  have hbound : Bounded (N*t) q := fun m h => Subtype.ext (hp m h)
  have he := origin_cost hbound (vanishes_restrict hz hU q hq)
    (hs.restrict U) (jetSpan_restrict hU q rfl)
  have hu : U ≠ ⊥ := by
    intro hu
    apply hn
    ext m
    have hc : p m ∈ U := hA.coeff_mem hp m
    simpa [hu] using hc
  by_contra ht'
  have hl : finrank ℚ U < finrank ℚ V := Submodule.finrank_lt ht'
  exact impossible_rank hb ht (Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr hu)) hl (hm.high U hU hl) he

lemma zero_estimate (hA : Split A) (hs : (tests f b).Spans) (hm : Minimal A (tests f b) B)
    (hb : Budget (finrank ℚ V) (cost (tests f b)) B R N K)
    (ht : 0 < t) (hp : Bounded (N*t) p) (hn : p ≠ 0)
    (hz : Vanishes A p f b (R*t)) {y : Dual ℚ V}
    (hy : ∀ k, k < K*t → y (value (N*t) 1 ((D A ^ k) p)) = 0) : y = 0 := by
  by_contra hne
  have hspan := full_rank hA hs hm hb ht hp hn hz
  obtain ⟨u, hu⟩ := hs.exists_optimal
  have hl := two_point_bound hp hspan hu.isBasis.basis (fun j => R*t*b (u j)) (by
    intro j k hk
    rw [hu.isBasis.basis_apply]
    exact hz (u j) k hk) hne hy
  rw [← mul_sum, weight_sum hu] at hl
  let r := finrank ℚ V
  have he : r*(N*t) + 2*(r*r) < R*t*cost (tests f b) + K*t := by
    calc
      _ ≤ r*(N*t) + 2*(r*r)*t := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ ht) _
      _ = (r*N + 2*(r*r))*t := by ring
      _ < (R*cost (tests f b) + K)*t := Nat.mul_lt_mul_of_pos_right hb.orders ht
      _ = _ := by ring
  exact he.not_ge hl

end TruthMines.ExponentialSubspace
