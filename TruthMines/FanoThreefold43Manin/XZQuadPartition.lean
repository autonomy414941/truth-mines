module

public import TruthMines.FanoThreefold43Manin.PolyaVinogradov
public import TruthMines.FanoThreefold43Manin.XZHyperbola

/-!
# Step 4c-1: Prime-Power Cyclic Sublattice Partition & Squarefull Remainder Bounds

This module constructs the exact pairwise-disjoint partition of the quadratic congruence set
`{ x ∈ ℤ² | Int.gcd x₁ x₂ = 1 ∧ (m : ℤ) ∣ sQuad z x }` (`Int.gcd z₁ z₂ = 1`, `z₁ ≠ 0`, `z₂ ≠ 0`)
into at most `(τ(m))²` cyclic linear sublattices `{ x ∈ ℤ² | Int.gcd x₁ x₂ = 1 ∧ (d : ℤ) ∣ F₁(v, x) }`
(`d ∣ m`, `rad(d) = rad(m)`, `Int.gcd v₁ v₂ = 1`), proves the multiplicative character identity
`quadSublatWeight z m = quadSublatWeight z (sqfullPart m) · (1 / sqfreeUnitary m) · ∑_{u ∣ sqfreeUnitary m} chiZ (z₁ z₂) u`,
establishes the finite double-counting identity on `(ZMod m₂)² × (ZMod m₂)²` equating the mod-`m₂`
expectation of `quadSublatWeight z m₂` with the Regime-1 local density, and proves the squarefull
tail bound over `sqfullPart m > M2_cut`.
-/

open scoped BigOperators Classical ENNReal Pointwise Topology
open MeasureTheory

@[expose] public noncomputable section

namespace TruthMines.FanoThreefold43Manin

/-! ### Section 1: Cyclic Linear Sublattices & CRT Vector Lifting -/

/-- A pair `(d, v) ∈ ℕ × (ℤ × ℤ)` defines a `z`-compatible cyclic linear sublattice at modulus `m`
if `1 ≤ d`, `d ∣ m`, `d` and `m` share the exact same prime divisors (`p ∣ m → p ∣ d`),
`Int.gcd v.1 v.2 = 1`, and every integer vector `u ∈ ℤ²` (not necessarily primitive) satisfying
`(d : ℤ) ∣ F1Int v u` satisfies `(m : ℤ) ∣ sQuad z u`. -/
def IsQuadCyclicSublat (z : ℤ × ℤ) (m : ℕ) (dv : ℕ × (ℤ × ℤ)) : Prop :=
  1 ≤ dv.1 ∧
  dv.1 ∣ m ∧
  (∀ p : ℕ, p.Prime → p ∣ m → p ∣ dv.1) ∧
  Int.gcd dv.2.1 dv.2.2 = 1 ∧
  (∀ u : ℤ × ℤ, (dv.1 : ℤ) ∣ F1Int dv.2 u → (m : ℤ) ∣ sQuad z u)

/-- Bézout scalar congruence: if `Int.gcd v.1 v.2 = 1` and `(q : ℤ) ∣ F1Int v u`, then setting
`t = u.1 * Int.gcdA v.1 v.2 + u.2 * Int.gcdB v.1 v.2` yields `(q : ℤ) ∣ (t * v.1 - u.1)` and
`(q : ℤ) ∣ (t * v.2 - u.2)`, hence `(q : ℤ) ∣ (sQuad z u - t ^ 2 * sQuad z v)`. -/
lemma bezout_sQuad_congr_of_dvd_F1Int (z : ℤ × ℤ) {v u : ℤ × ℤ} {q : ℕ}
    (hv : Int.gcd v.1 v.2 = 1) (hdvd : (q : ℤ) ∣ F1Int v u) :
    ∃ t : ℤ, (q : ℤ) ∣ (t * v.1 - u.1) ∧ (q : ℤ) ∣ (t * v.2 - u.2) ∧
      (q : ℤ) ∣ (sQuad z u - t ^ 2 * sQuad z v) := by
  let a := Int.gcdA v.1 v.2
  let b := Int.gcdB v.1 v.2
  have hbez : v.1 * a + v.2 * b = 1 := by
    have h := Int.gcd_eq_gcd_ab v.1 v.2
    rw [hv, Nat.cast_one] at h
    exact h.symm
  let t : ℤ := u.1 * a + u.2 * b
  have h1 : t * v.1 - u.1 = b * F1Int v u := by
    calc t * v.1 - u.1 = (u.1 * a + u.2 * b) * v.1 - u.1 * (v.1 * a + v.2 * b) := by
          dsimp [t]; rw [hbez, mul_one]
      _ = b * F1Int v u := by unfold F1Int; ring
  have h2 : t * v.2 - u.2 = -a * F1Int v u := by
    calc t * v.2 - u.2 = (u.1 * a + u.2 * b) * v.2 - u.2 * (v.1 * a + v.2 * b) := by
          dsimp [t]; rw [hbez, mul_one]
      _ = -a * F1Int v u := by unfold F1Int; ring
  have hd1 : (q : ℤ) ∣ (t * v.1 - u.1) := by rw [h1]; exact dvd_mul_of_dvd_right hdvd b
  have hd2 : (q : ℤ) ∣ (t * v.2 - u.2) := by rw [h2]; exact dvd_mul_of_dvd_right hdvd (-a)
  have hsq : sQuad z u - t ^ 2 * sQuad z v =
      -z.2 * (t * v.1 + u.1) * (t * v.1 - u.1) +
        z.1 * (t * v.2 + u.2) * (t * v.2 - u.2) := by
    unfold sQuad; ring
  refine ⟨t, hd1, hd2, ?_⟩
  rw [hsq]
  exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)

/-- For any `(d, v)` satisfying `IsQuadCyclicSublat z m (d, v)` and any divisor `q ∣ d`, every
`u ∈ ℤ²` with `(q : ℤ) ∣ F1Int v u` satisfies `(q : ℤ) ∣ sQuad z u`. In particular, when
`m' ∣ d` and `(u, w)` is a sublattice basis of `{x' | (m' : ℤ) ∣ F1Int v x'}`, `u_prim = canonVec2 u`
satisfies `((m' / Int.gcd u.1 u.2 : ℕ) : ℤ) ∣ sQuad z u_prim`. -/
lemma dvd_sQuad_of_isQuadCyclicSublat_of_dvd {z : ℤ × ℤ} {m q : ℕ} {dv : ℕ × (ℤ × ℤ)}
    (hsub : IsQuadCyclicSublat z m dv) (hq : q ∣ dv.1) {u : ℤ × ℤ}
    (hdvd : (q : ℤ) ∣ F1Int dv.2 u) :
    (q : ℤ) ∣ sQuad z u := by
  have hself : (dv.1 : ℤ) ∣ F1Int dv.2 dv.2 := by
    have : F1Int dv.2 dv.2 = 0 := by unfold F1Int; ring
    rw [this]; exact dvd_zero _
  have hm_v : (m : ℤ) ∣ sQuad z dv.2 := hsub.2.2.2.2 dv.2 hself
  have hq_m : (q : ℤ) ∣ (m : ℤ) := Int.ofNat_dvd.mpr (hq.trans hsub.2.1)
  have hq_v : (q : ℤ) ∣ sQuad z dv.2 := hq_m.trans hm_v
  obtain ⟨t, _, _, hdiff⟩ := bezout_sQuad_congr_of_dvd_F1Int z hsub.2.2.2.1 hdvd
  have ht_v : (q : ℤ) ∣ t ^ 2 * sQuad z dv.2 := dvd_mul_of_dvd_right hq_v (t ^ 2)
  have hsum := dvd_add hdiff ht_v
  simpa using hsum

/-- CRT primitive vector combining `(v₁ mod d₁)` and `(v₂ mod d₂)` when `Nat.Coprime d₁ d₂`. -/
def crtPrimVec (d₁ d₂ : ℕ) (v₁ v₂ : ℤ × ℤ) : ℤ × ℤ :=
  let c₁ : ℤ := (d₂ : ℤ) * Int.gcdA (d₂ : ℤ) (d₁ : ℤ)
  let c₂ : ℤ := (d₁ : ℤ) * Int.gcdB (d₂ : ℤ) (d₁ : ℤ)
  let w : ℤ × ℤ := (c₁ * v₁.1 + c₂ * v₂.1, c₁ * v₁.2 + c₂ * v₂.2)
  let g : ℕ := Int.gcd w.1 w.2
  if g = 0 then (1, 0) else (w.1 / (g : ℤ), w.2 / (g : ℤ))

lemma crtPrimVec_spec {d₁ d₂ : ℕ} (hcop : Nat.Coprime d₁ d₂)
    {v₁ v₂ : ℤ × ℤ} (hv₁ : Int.gcd v₁.1 v₁.2 = 1) (hv₂ : Int.gcd v₂.1 v₂.2 = 1) :
    let v := crtPrimVec d₁ d₂ v₁ v₂
    Int.gcd v.1 v.2 = 1 ∧
    ∀ u : ℤ × ℤ,
      ((d₁ * d₂ : ℕ) : ℤ) ∣ F1Int v u ↔
        ((d₁ : ℤ) ∣ F1Int v₁ u ∧ (d₂ : ℤ) ∣ F1Int v₂ u) := by
  dsimp only
  let c₁ : ℤ := (d₂ : ℤ) * Int.gcdA (d₂ : ℤ) (d₁ : ℤ)
  let c₂ : ℤ := (d₁ : ℤ) * Int.gcdB (d₂ : ℤ) (d₁ : ℤ)
  let w : ℤ × ℤ := (c₁ * v₁.1 + c₂ * v₂.1, c₁ * v₁.2 + c₂ * v₂.2)
  let g : ℕ := Int.gcd w.1 w.2
  have hc_sum : c₁ + c₂ = 1 := by
    have h1 := Int.gcd_eq_gcd_ab (d₂ : ℤ) (d₁ : ℤ)
    have h2 : Int.gcd (d₂ : ℤ) (d₁ : ℤ) = 1 := by
      rw [Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast]
      exact hcop.symm
    rw [h2, Nat.cast_one] at h1
    exact h1.symm
  have hw1_d1 : (d₁ : ℤ) ∣ (w.1 - v₁.1) := by
    have hid : w.1 - v₁.1 = c₂ * (v₂.1 - v₁.1) := by
      calc w.1 - v₁.1 = (c₁ * v₁.1 + c₂ * v₂.1) - (c₁ + c₂) * v₁.1 := by rw [hc_sum, one_mul]
        _ = c₂ * (v₂.1 - v₁.1) := by ring
    rw [hid]
    exact dvd_mul_of_dvd_left (dvd_mul_right (d₁ : ℤ) _) _
  have hw2_d1 : (d₁ : ℤ) ∣ (w.2 - v₁.2) := by
    have hid : w.2 - v₁.2 = c₂ * (v₂.2 - v₁.2) := by
      calc w.2 - v₁.2 = (c₁ * v₁.2 + c₂ * v₂.2) - (c₁ + c₂) * v₁.2 := by rw [hc_sum, one_mul]
        _ = c₂ * (v₂.2 - v₁.2) := by ring
    rw [hid]
    exact dvd_mul_of_dvd_left (dvd_mul_right (d₁ : ℤ) _) _
  have hw1_d2 : (d₂ : ℤ) ∣ (w.1 - v₂.1) := by
    have hid : w.1 - v₂.1 = c₁ * (v₁.1 - v₂.1) := by
      calc w.1 - v₂.1 = (c₁ * v₁.1 + c₂ * v₂.1) - (c₁ + c₂) * v₂.1 := by rw [hc_sum, one_mul]
        _ = c₁ * (v₁.1 - v₂.1) := by ring
    rw [hid]
    exact dvd_mul_of_dvd_left (dvd_mul_right (d₂ : ℤ) _) _
  have hw2_d2 : (d₂ : ℤ) ∣ (w.2 - v₂.2) := by
    have hid : w.2 - v₂.2 = c₁ * (v₁.2 - v₂.2) := by
      calc w.2 - v₂.2 = (c₁ * v₁.2 + c₂ * v₂.2) - (c₁ + c₂) * v₂.2 := by rw [hc_sum, one_mul]
        _ = c₁ * (v₁.2 - v₂.2) := by ring
    rw [hid]
    exact dvd_mul_of_dvd_left (dvd_mul_right (d₂ : ℤ) _) _
  have hcop_g1 : Nat.Coprime g d₁ := by
    rw [Nat.Coprime]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpg : (p : ℤ) ∣ (g : ℤ) := Int.ofNat_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))
    have hpd1 : (p : ℤ) ∣ (d₁ : ℤ) := Int.ofNat_dvd.mpr (hpd.trans (Nat.gcd_dvd_right _ _))
    have hpw1 : (p : ℤ) ∣ w.1 := hpg.trans (Int.gcd_dvd_left w.1 w.2)
    have hpw2 : (p : ℤ) ∣ w.2 := hpg.trans (Int.gcd_dvd_right w.1 w.2)
    have hpv1 : (p : ℤ) ∣ v₁.1 := by simpa using dvd_sub hpw1 (hpd1.trans hw1_d1)
    have hpv2 : (p : ℤ) ∣ v₁.2 := by simpa using dvd_sub hpw2 (hpd1.trans hw2_d1)
    have hp1 : p ∣ Int.gcd v₁.1 v₁.2 :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpv1) (Int.ofNat_dvd_left.mp hpv2)
    rw [hv₁] at hp1
    exact hp.not_dvd_one hp1
  have hcop_g2 : Nat.Coprime g d₂ := by
    rw [Nat.Coprime]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpg : (p : ℤ) ∣ (g : ℤ) := Int.ofNat_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))
    have hpd2 : (p : ℤ) ∣ (d₂ : ℤ) := Int.ofNat_dvd.mpr (hpd.trans (Nat.gcd_dvd_right _ _))
    have hpw1 : (p : ℤ) ∣ w.1 := hpg.trans (Int.gcd_dvd_left w.1 w.2)
    have hpw2 : (p : ℤ) ∣ w.2 := hpg.trans (Int.gcd_dvd_right w.1 w.2)
    have hpv1 : (p : ℤ) ∣ v₂.1 := by simpa using dvd_sub hpw1 (hpd2.trans hw1_d2)
    have hpv2 : (p : ℤ) ∣ v₂.2 := by simpa using dvd_sub hpw2 (hpd2.trans hw2_d2)
    have hp1 : p ∣ Int.gcd v₂.1 v₂.2 :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpv1) (Int.ofNat_dvd_left.mp hpv2)
    rw [hv₂] at hp1
    exact hp.not_dvd_one hp1
  have hcop_g : Nat.Coprime g (d₁ * d₂) := hcop_g1.mul_right hcop_g2
  have hw_iff : ∀ u : ℤ × ℤ,
      ((d₁ * d₂ : ℕ) : ℤ) ∣ F1Int w u ↔ ((d₁ : ℤ) ∣ F1Int v₁ u ∧ (d₂ : ℤ) ∣ F1Int v₂ u) := by
    intro u
    have hdf1 : (d₁ : ℤ) ∣ (F1Int w u - F1Int v₁ u) := by
      have : F1Int w u - F1Int v₁ u = (w.1 - v₁.1) * u.2 - (w.2 - v₁.2) * u.1 := by
        unfold F1Int; ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_left hw1_d1 _) (dvd_mul_of_dvd_left hw2_d1 _)
    have hdf2 : (d₂ : ℤ) ∣ (F1Int w u - F1Int v₂ u) := by
      have : F1Int w u - F1Int v₂ u = (w.1 - v₂.1) * u.2 - (w.2 - v₂.2) * u.1 := by
        unfold F1Int; ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_left hw1_d2 _) (dvd_mul_of_dvd_left hw2_d2 _)
    have heq1 : (d₁ : ℤ) ∣ F1Int w u ↔ (d₁ : ℤ) ∣ F1Int v₁ u :=
      ⟨fun h => by simpa using dvd_sub h hdf1, fun h => by simpa using dvd_add hdf1 h⟩
    have heq2 : (d₂ : ℤ) ∣ F1Int w u ↔ (d₂ : ℤ) ∣ F1Int v₂ u :=
      ⟨fun h => by simpa using dvd_sub h hdf2, fun h => by simpa using dvd_add hdf2 h⟩
    rw [← heq1, ← heq2]
    constructor
    · intro h
      exact ⟨(Int.ofNat_dvd.mpr (dvd_mul_right d₁ d₂)).trans h,
        (Int.ofNat_dvd.mpr (dvd_mul_left d₂ d₁)).trans h⟩
    · rintro ⟨h1, h2⟩
      exact Int.ofNat_dvd_left.mpr
        (hcop.mul_dvd_of_dvd_of_dvd (Int.ofNat_dvd_left.mp h1) (Int.ofNat_dvd_left.mp h2))
  unfold crtPrimVec
  change Int.gcd (if g = 0 then (1, 0) else (w.1 / (g : ℤ), w.2 / (g : ℤ))).1
      (if g = 0 then (1, 0) else (w.1 / (g : ℤ), w.2 / (g : ℤ))).2 = 1 ∧
    ∀ u : ℤ × ℤ,
      ((d₁ * d₂ : ℕ) : ℤ) ∣
        F1Int (if g = 0 then (1, 0) else (w.1 / (g : ℤ), w.2 / (g : ℤ))) u ↔
        ((d₁ : ℤ) ∣ F1Int v₁ u ∧ (d₂ : ℤ) ∣ F1Int v₂ u)
  by_cases hg0 : g = 0
  · simp only [hg0, ↓reduceIte]
    have hd12 : d₁ * d₂ = 1 := by simpa [hg0] using hcop_g
    have hd1 : d₁ = 1 := Nat.eq_one_of_mul_eq_one_right hd12
    have hd2 : d₂ = 1 := Nat.eq_one_of_mul_eq_one_left hd12
    subst hd1; subst hd2
    simp
  · simp only [hg0, ↓reduceIte]
    have hgw1 : w.1 = (g : ℤ) * (w.1 / (g : ℤ)) :=
      (Int.mul_ediv_cancel' (Int.gcd_dvd_left w.1 w.2)).symm
    have hgw2 : w.2 = (g : ℤ) * (w.2 / (g : ℤ)) :=
      (Int.mul_ediv_cancel' (Int.gcd_dvd_right w.1 w.2)).symm
    have hgcd_v : Int.gcd (w.1 / (g : ℤ)) (w.2 / (g : ℤ)) = 1 := by
      have hmul : g * Int.gcd (w.1 / (g : ℤ)) (w.2 / (g : ℤ)) = g * 1 := by
        calc g * Int.gcd (w.1 / (g : ℤ)) (w.2 / (g : ℤ))
            = Int.gcd ((g : ℤ) * (w.1 / (g : ℤ))) ((g : ℤ) * (w.2 / (g : ℤ))) := by
                simp [Int.gcd, Int.natAbs_mul, Nat.gcd_mul_left]
          _ = g := by rw [← hgw1, ← hgw2]
          _ = g * 1 := (mul_one g).symm
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0) hmul
    refine ⟨hgcd_v, fun u => ?_⟩
    rw [← hw_iff u]
    have hf1 : F1Int w u = (g : ℤ) * F1Int (w.1 / (g : ℤ), w.2 / (g : ℤ)) u := by
      unfold F1Int
      conv_lhs => rw [hgw1, hgw2]
      ring
    rw [hf1]
    constructor
    · intro h
      exact dvd_mul_of_dvd_right h (g : ℤ)
    · intro h
      have hnat : d₁ * d₂ ∣ g * (F1Int (w.1 / (g : ℤ), w.2 / (g : ℤ)) u).natAbs := by
        have := Int.ofNat_dvd_left.mp h
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact Int.ofNat_dvd_left.mpr (hcop_g.symm.dvd_of_dvd_mul_left hnat)

/-- CRT combination of two cyclic linear sublattices `(d₁, v₁)` and `(d₂, v₂)` at coprime moduli. -/
def crtQuadSublat (dv₁ dv₂ : ℕ × (ℤ × ℤ)) : ℕ × (ℤ × ℤ) :=
  (dv₁.1 * dv₂.1, crtPrimVec dv₁.1 dv₂.1 dv₁.2 dv₂.2)

lemma isQuadCyclicSublat_crt {z : ℤ × ℤ} {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    {dv₁ dv₂ : ℕ × (ℤ × ℤ)}
    (h₁ : IsQuadCyclicSublat z m₁ dv₁) (h₂ : IsQuadCyclicSublat z m₂ dv₂) :
    IsQuadCyclicSublat z (m₁ * m₂) (crtQuadSublat dv₁ dv₂) := by
  have hcop_d : Nat.Coprime dv₁.1 dv₂.1 :=
    (hcop.coprime_dvd_left h₁.2.1).coprime_dvd_right h₂.2.1
  obtain ⟨hgcd, hiff⟩ := crtPrimVec_spec hcop_d h₁.2.2.2.1 h₂.2.2.2.1
  refine ⟨Nat.mul_pos h₁.1 h₂.1, mul_dvd_mul h₁.2.1 h₂.2.1, ?_, hgcd, ?_⟩
  · intro p hp hpm
    rcases hp.dvd_mul.mp hpm with hpm1 | hpm2
    · exact (h₁.2.2.1 p hp hpm1).trans (dvd_mul_right _ _)
    · exact (h₂.2.2.1 p hp hpm2).trans (dvd_mul_left _ _)
  · intro u hu
    obtain ⟨hu1, hu2⟩ := (hiff u).mp hu
    exact Int.ofNat_dvd_left.mpr (hcop.mul_dvd_of_dvd_of_dvd
      (Int.ofNat_dvd_left.mp (h₁.2.2.2.2 u hu1))
      (Int.ofNat_dvd_left.mp (h₂.2.2.2.2 u hu2)))

/-! ### Section 2: Prime-Power Exact Disjoint Cyclic Sublattice Partition -/

/-- Coordinate-swapped cyclic sublattice `(d, (v₂, v₁))`. -/
def swapQuadSublat (dv : ℕ × (ℤ × ℤ)) : ℕ × (ℤ × ℤ) :=
  (dv.1, (dv.2.2, dv.2.1))

lemma swapQuadSublat_involutive : Function.Involutive swapQuadSublat := by
  rintro ⟨d, v₁, v₂⟩
  rfl

lemma isQuadCyclicSublat_swap {z : ℤ × ℤ} {m : ℕ} {dv : ℕ × (ℤ × ℤ)}
    (h : IsQuadCyclicSublat (z.2, z.1) m dv) :
    IsQuadCyclicSublat z m (swapQuadSublat dv) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
  · dsimp [swapQuadSublat]
    rw [Int.gcd_comm]
    exact h.2.2.2.1
  · intro u hu
    have hf1 : F1Int dv.2 (u.2, u.1) = -F1Int (swapQuadSublat dv).2 u := by
      dsimp [swapQuadSublat]; unfold F1Int; ring
    have hu' : (dv.1 : ℤ) ∣ F1Int dv.2 (u.2, u.1) := by
      rw [hf1]; exact dvd_neg.mpr hu
    have hsq := h.2.2.2.2 (u.2, u.1) hu'
    have hsq_eq : sQuad (z.2, z.1) (u.2, u.1) = -sQuad z u := by
      unfold sQuad; ring
    rw [hsq_eq] at hsq
    exact dvd_neg.mp hsq

/-- Explicit modular inverse of `(b : ZMod m)` when `Nat.Coprime m b.natAbs`. -/
def zmodInvOfCoprime (m : ℕ) (b : ℤ) : ZMod m :=
  (Int.gcdA b (m : ℤ) : ZMod m)

lemma mul_zmodInvOfCoprime {m : ℕ} {b : ℤ} (hcop : Nat.Coprime m b.natAbs) :
    (b : ZMod m) * zmodInvOfCoprime m b = 1 := by
  have hg : Int.gcd b (m : ℤ) = 1 := by
    rw [Int.gcd, Int.natAbs_natCast]; exact hcop.symm
  have hbez := Int.gcd_eq_gcd_ab b (m : ℤ)
  rw [hg, Nat.cast_one] at hbez
  have hcast := congrArg (fun x : ℤ => (x : ZMod m)) hbez.symm
  push_cast at hcast
  simpa [zmodInvOfCoprime] using hcast

private lemma pow_ceil_half_dvd_of_pow_dvd_sq_quad {p : ℕ} (hp : p.Prime) :
    ∀ {a : ℕ} {w : ℤ}, ((p ^ a : ℕ) : ℤ) ∣ w ^ 2 → ((p ^ ((a + 1) / 2) : ℕ) : ℤ) ∣ w := by
  intro a w hdvd
  by_cases hw0 : w = 0
  · subst hw0; simp
  · have hnat : p ^ a ∣ (w.natAbs) ^ 2 := by
      have : p ^ a ∣ (w ^ 2).natAbs := Int.ofNat_dvd_left.mp hdvd
      rwa [Int.natAbs_pow] at this
    have hw_ne : w.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hw0
    have hfac : a ≤ 2 * (w.natAbs.factorization p) := by
      have h1 := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hw_ne)).mp hnat
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
      exact h1
    have hle : (a + 1) / 2 ≤ w.natAbs.factorization p := by omega
    exact Int.ofNat_dvd_left.mpr ((hp.pow_dvd_iff_le_factorization hw_ne).mpr hle)

/-- Prime-power cyclic sublattice partition when `¬ ((p : ℤ) ∣ z.1)` and `z.2 ≠ 0`. -/
def primePowQuadSublatsUnram1 (z : ℤ × ℤ) (p a : ℕ) : List (ℕ × (ℤ × ℤ)) :=
  if a = 0 then [(1, (1, 0))]
  else
    let k : ℕ := z.2.natAbs.factorization p
    if a ≤ k then
      [(p ^ ((a + 1) / 2), (1, 0))]
    else if k % 2 = 1 then
      []
    else
      let s : ℕ := k / 2
      let r : ℕ := a - 2 * s
      let z₂' : ℤ := z.2 / ((p ^ (2 * s) : ℕ) : ℤ)
      let inv_z2' : ZMod (p ^ r) := zmodInvOfCoprime (p ^ r) z₂'
      (zmodSqrts (z.1 * z₂') (p ^ r)).toList.map fun t =>
        (p ^ (s + r), (((t * inv_z2').val : ℤ), ((p ^ s : ℕ) : ℤ)))

/-- Prime-power cyclic sublattice partition for arbitrary primitive `z` (`z.1 ≠ 0`, `z.2 ≠ 0`). -/
def primePowQuadSublats (z : ℤ × ℤ) (p a : ℕ) : List (ℕ × (ℤ × ℤ)) :=
  if (p : ℤ) ∣ z.1 then
    (primePowQuadSublatsUnram1 (z.2, z.1) p a).map swapQuadSublat
  else
    primePowQuadSublatsUnram1 z p a

private lemma card_zmodSqrts_two_pow_le_four_quad {c : ℤ} {r : ℕ}
    (hcop : Nat.Coprime 2 c.natAbs) :
    (zmodSqrts c (2 ^ r)).card ≤ 4 := by
  rcases r with _ | _ | k'
  · unfold zmodSqrts; simp
    exact (Finset.card_filter_le _ _).trans (by norm_num)
  · unfold zmodSqrts; simp
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, ZMod.card 2]; norm_num)
  · set m := k' + 2
    have hm0 : 2 ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    let _ : NeZero (2 ^ m) := ⟨hm0⟩
    unfold zmodSqrts
    simp only [hm0, ↓reduceDIte]
    set F := (Finset.univ : Finset (ZMod (2 ^ m))).filter fun t => t ^ 2 = (c : ZMod (2 ^ m))
    by_cases hne : F.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      have ht₀_sq : t₀ ^ 2 = (c : ZMod (2 ^ m)) := (Finset.mem_filter.mp ht₀).2
      let h : ℕ := 2 ^ (k' + 1)
      let hz : ZMod (2 ^ m) := (h : ZMod (2 ^ m))
      have hsub : F ⊆ ({t₀, t₀ + hz, -t₀, -t₀ + hz} : Finset (ZMod (2 ^ m))) := by
        intro t ht
        have ht_sq : t ^ 2 = (c : ZMod (2 ^ m)) := (Finset.mem_filter.mp ht).2
        have hdvd_int : ((2 ^ m : ℕ) : ℤ) ∣
            ((t.val : ℤ) - (t₀.val : ℤ)) * ((t.val : ℤ) + (t₀.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          have hdiff : (t - t₀) * (t + t₀) = 0 := by
            calc (t - t₀) * (t + t₀) = t ^ 2 - t₀ ^ 2 := by ring
              _ = 0 := by rw [ht_sq, ht₀_sq, sub_self]
          simpa [ZMod.natCast_zmod_val] using hdiff
        have ht₀_odd : ¬ ((2 : ℤ) ∣ (t₀.val : ℤ)) := by
          intro h2t0
          have h2_pk : (2 : ℤ) ∣ ((2 ^ m : ℕ) : ℤ) := by
            dsimp [m]; exact_mod_cast dvd_pow_self 2 (by omega)
          have hdiff_c : ((2 ^ m : ℕ) : ℤ) ∣ ((t₀.val : ℤ) ^ 2 - c) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [ht₀_sq]
          have h2c : (2 : ℤ) ∣ c := by
            have h1' := h2_pk.trans hdiff_c
            have h2' : (2 : ℤ) ∣ (t₀.val : ℤ) ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left h2t0 _
            simpa using dvd_sub h2' h1'
          have : 2 ∣ Nat.gcd 2 c.natAbs := Nat.dvd_gcd (dvd_refl 2) (Int.ofNat_dvd_left.mp h2c)
          rw [hcop.gcd_eq_one] at this; omega
        have hnot4 : ¬ ((4 : ℤ) ∣ ((t.val : ℤ) - (t₀.val : ℤ)) ∧
            (4 : ℤ) ∣ ((t.val : ℤ) + (t₀.val : ℤ))) := by
          rintro ⟨h1, h2⟩
          have h4_2t0 : (4 : ℤ) ∣ 2 * (t₀.val : ℤ) := by
            have := dvd_sub h2 h1; convert this using 1; ring
          rcases h4_2t0 with ⟨q, hq⟩
          exact ht₀_odd ⟨2 * q, by omega⟩
        have hdvd_h : ∀ A B : ℤ, ¬ ((4 : ℤ) ∣ B) →
            ((2 ^ m : ℕ) : ℤ) ∣ A * B → ((h : ℕ) : ℤ) ∣ A := by
          intro A B hn4 hAB
          by_cases h2B : (2 : ℤ) ∣ B
          · rcases h2B with ⟨B', rfl⟩
            have hodd_B' : ¬ ((2 : ℤ) ∣ B') := fun ⟨q, hq⟩ => hn4 ⟨q, by rw [hq]; ring⟩
            have hcop_B' : Nat.Coprime h B'.natAbs := by
              dsimp [h]
              refine (Nat.prime_two.coprime_iff_not_dvd.mpr fun hdv => hodd_B' ?_).pow_left _
              exact Int.ofNat_dvd_left.mpr hdv
            have hAB' : ((h : ℕ) : ℤ) ∣ A * B' := by
              rcases hAB with ⟨q, hq⟩
              refine ⟨q, ?_⟩
              have h2h : ((2 ^ m : ℕ) : ℤ) = 2 * ((h : ℕ) : ℤ) := by
                dsimp [h, m]; ring
              rw [h2h] at hq
              linarith
            have hnat : h ∣ A.natAbs * B'.natAbs := by
              rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hAB'
            exact Int.ofNat_dvd_left.mpr (hcop_B'.dvd_of_dvd_mul_right hnat)
          · have hcop_B : Nat.Coprime (2 ^ m) B.natAbs :=
              (Nat.prime_two.coprime_iff_not_dvd.mpr fun hdv =>
                h2B (Int.ofNat_dvd_left.mpr hdv)).pow_left m
            have hnat : 2 ^ m ∣ A.natAbs * B.natAbs := by
              rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hAB
            have hdA : ((2 ^ m : ℕ) : ℤ) ∣ A :=
              Int.ofNat_dvd_left.mpr (hcop_B.dvd_of_dvd_mul_right hnat)
            have h_dvd_2m : ((h : ℕ) : ℤ) ∣ ((2 ^ m : ℕ) : ℤ) := by
              dsimp [h, m]; exact ⟨2, by ring⟩
            exact h_dvd_2m.trans hdA
        have hzmod_two_vals : ∀ U : ℤ, ((h : ℕ) : ℤ) ∣ U →
            (U : ZMod (2 ^ m)) = 0 ∨ (U : ZMod (2 ^ m)) = hz := by
          intro U ⟨q, hq⟩
          rcases Int.even_or_odd q with ⟨r', rfl⟩ | ⟨r', rfl⟩
          · left
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
            refine ⟨r', ?_⟩
            have : ((2 ^ m : ℕ) : ℤ) = 2 * ((h : ℕ) : ℤ) := by dsimp [h, m]; ring
            rw [hq, this]; ring
          · right
            rw [← sub_eq_zero]
            have : (U : ZMod (2 ^ m)) - hz = (((U - (h : ℕ)) : ℤ) : ZMod (2 ^ m)) := by
              dsimp [hz]; push_cast; ring
            rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
            refine ⟨r', ?_⟩
            have : ((2 ^ m : ℕ) : ℤ) = 2 * ((h : ℕ) : ℤ) := by dsimp [h, m]; ring
            rw [hq, this]; ring
        by_cases h4_plus : (4 : ℤ) ∣ ((t.val : ℤ) + (t₀.val : ℤ))
        · have hn4_minus : ¬ ((4 : ℤ) ∣ ((t.val : ℤ) - (t₀.val : ℤ))) :=
            fun hm4 => hnot4 ⟨hm4, h4_plus⟩
          have hdvh_add := hdvd_h ((t.val : ℤ) + (t₀.val : ℤ))
            ((t.val : ℤ) - (t₀.val : ℤ)) hn4_minus (by rw [mul_comm]; exact hdvd_int)
          rcases hzmod_two_vals _ hdvh_add with hz0 | hzh
          · have hteq : t = -t₀ := by
              push_cast at hz0; simp only [ZMod.natCast_zmod_val] at hz0
              exact eq_neg_of_add_eq_zero_left hz0
            simp [hteq]
          · have hteq : t = -t₀ + hz := by
              push_cast at hzh; simp only [ZMod.natCast_zmod_val] at hzh
              linear_combination hzh
            simp [hteq]
        · have hdvh_sub := hdvd_h ((t.val : ℤ) - (t₀.val : ℤ))
            ((t.val : ℤ) + (t₀.val : ℤ)) h4_plus hdvd_int
          rcases hzmod_two_vals _ hdvh_sub with hz0 | hzh
          · have hteq : t = t₀ := by
              push_cast at hz0; simp only [ZMod.natCast_zmod_val] at hz0
              exact sub_eq_zero.mp hz0
            simp [hteq]
          · have hteq : t = t₀ + hz := by
              push_cast at hzh; simp only [ZMod.natCast_zmod_val] at hzh
              linear_combination hzh
            simp [hteq]
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)) 1))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; norm_num

/-- Exact pairwise-disjoint cyclic linear sublattice partition specification at modulus `m`. -/
def IsQuadSublatPartition (z : ℤ × ℤ) (m : ℕ) (L : List (ℕ × (ℤ × ℤ))) : Prop :=
  L.Nodup ∧
  L.length ≤ (m.divisors.card) ^ 2 ∧
  (∀ dv ∈ L, IsQuadCyclicSublat z m dv) ∧
  (∀ x : ℤ × ℤ, Int.gcd x.1 x.2 = 1 → (m : ℤ) ∣ sQuad z x →
    ∃ dv ∈ L, (dv.1 : ℤ) ∣ F1Int dv.2 x) ∧
  (∀ dv₁ ∈ L, ∀ dv₂ ∈ L, ∀ x : ℤ × ℤ,
    Int.gcd x.1 x.2 = 1 → (dv₁.1 : ℤ) ∣ F1Int dv₁.2 x → (dv₂.1 : ℤ) ∣ F1Int dv₂.2 x →
      dv₁ = dv₂)

lemma isQuadSublatPartition_swap {z : ℤ × ℤ} {m : ℕ} {L : List (ℕ × (ℤ × ℤ))}
    (h : IsQuadSublatPartition (z.2, z.1) m L) :
    IsQuadSublatPartition z m (L.map swapQuadSublat) := by
  obtain ⟨hnodup, hlen, hsub, hcov, huniq⟩ := h
  have hinj : Function.Injective swapQuadSublat := swapQuadSublat_involutive.injective
  refine ⟨hnodup.map hinj, by simpa using hlen, ?_, ?_, ?_⟩
  · intro dv_sw hmem
    obtain ⟨dv, hdv, rfl⟩ := List.mem_map.mp hmem
    exact isQuadCyclicSublat_swap (hsub dv hdv)
  · intro x hgcd hdvd
    have hgcd' : Int.gcd x.2 x.1 = 1 := by rw [Int.gcd_comm]; exact hgcd
    have hdvd' : (m : ℤ) ∣ sQuad (z.2, z.1) (x.2, x.1) := by
      have : sQuad (z.2, z.1) (x.2, x.1) = -sQuad z x := by unfold sQuad; ring
      rw [this]; exact dvd_neg.mpr hdvd
    obtain ⟨dv, hdv, hf1⟩ := hcov (x.2, x.1) hgcd' hdvd'
    refine ⟨swapQuadSublat dv, List.mem_map.mpr ⟨dv, hdv, rfl⟩, ?_⟩
    have : F1Int (swapQuadSublat dv).2 x = -F1Int dv.2 (x.2, x.1) := by
      dsimp [swapQuadSublat]; unfold F1Int; ring
    rw [this]; exact dvd_neg.mpr hf1
  · intro dv1_sw hmem1 dv2_sw hmem2 x hgcd hf₁ hf₂
    obtain ⟨dv₁, h₁, rfl⟩ := List.mem_map.mp hmem1
    obtain ⟨dv₂, h₂, rfl⟩ := List.mem_map.mp hmem2
    have hgcd' : Int.gcd x.2 x.1 = 1 := by rw [Int.gcd_comm]; exact hgcd
    have hf₁' : (dv₁.1 : ℤ) ∣ F1Int dv₁.2 (x.2, x.1) := by
      have : F1Int dv₁.2 (x.2, x.1) = -F1Int (swapQuadSublat dv₁).2 x := by
        dsimp [swapQuadSublat]; unfold F1Int; ring
      rw [this]; exact dvd_neg.mpr hf₁
    have hf₂' : (dv₂.1 : ℤ) ∣ F1Int dv₂.2 (x.2, x.1) := by
      have : F1Int dv₂.2 (x.2, x.1) = -F1Int (swapQuadSublat dv₂).2 x := by
        dsimp [swapQuadSublat]; unfold F1Int; ring
      rw [this]; exact dvd_neg.mpr hf₂
    exact congrArg swapQuadSublat (huniq dv₁ h₁ dv₂ h₂ (x.2, x.1) hgcd' hf₁' hf₂')

private lemma card_zmodSqrts_prime_pow_le_divisors_sq {c : ℤ} {p a r : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (_hr : 1 ≤ r) (hra : r ≤ a)
    (hcop : Nat.Coprime p c.natAbs) :
    (zmodSqrts c (p ^ r)).card ≤ ((p ^ a).divisors.card) ^ 2 := by
  have hdiv_pa : (p ^ a).divisors.card = a + 1 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  rw [hdiv_pa]
  by_cases hp2 : p = 2
  · subst hp2
    have h4 : 4 ≤ (a + 1) ^ 2 := by nlinarith
    exact (card_zmodSqrts_two_pow_le_four_quad hcop).trans h4
  · have hcop2 : Nat.Coprime p 2 :=
      hp.coprime_iff_not_dvd.mpr fun hdv =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdv)
    have hcop_all : Nat.Coprime (p ^ r) (2 * c.natAbs) :=
      (hcop2.mul_right hcop).pow_left r
    have hdiv_pr : (p ^ r).divisors.card = r + 1 := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    have h1 := card_zmodSqrts_le_divisors_card (Nat.one_le_pow r p hp.pos) hcop_all
    rw [hdiv_pr] at h1
    exact h1.trans (by nlinarith)

private lemma primePowQuadSublatsUnram1_case_le {z : ℤ × ℤ} {p a : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hpz1 : ¬ ((p : ℤ) ∣ z.1)) (hz2 : z.2 ≠ 0)
    (hle : a ≤ z.2.natAbs.factorization p) :
    IsQuadSublatPartition z (p ^ a) [(p ^ ((a + 1) / 2), (1, 0))] := by
  have hdiv_pa : (p ^ a).divisors.card = a + 1 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have hpaz2 : ((p ^ a : ℕ) : ℤ) ∣ z.2 :=
    Int.ofNat_dvd_left.mpr ((hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz2)).mpr hle)
  have hb_pos : 1 ≤ (a + 1) / 2 := by omega
  have hb_le : (a + 1) / 2 ≤ a := by omega
  refine ⟨List.nodup_singleton _, ?_, ?_, ?_, ?_⟩
  · rw [List.length_singleton, hdiv_pa]; nlinarith
  · intro dv hdv
    rw [List.mem_singleton] at hdv; subst hdv
    refine ⟨Nat.one_le_pow _ _ hp.pos, Nat.pow_dvd_pow p hb_le, ?_, by simp, ?_⟩
    · intro q hq hqd
      obtain rfl : p = q := (Nat.Prime.dvd_iff_eq hp hq.ne_one).mp (hq.dvd_of_dvd_pow hqd)
      exact dvd_pow_self p (by omega)
    · intro u hu
      have hf1 : F1Int (1, 0) u = u.2 := by unfold F1Int; ring
      rw [hf1] at hu
      have hu2_sq : ((p ^ (2 * ((a + 1) / 2)) : ℕ) : ℤ) ∣ u.2 ^ 2 := by
        rcases hu with ⟨q, hq⟩
        refine ⟨q ^ 2, ?_⟩
        rw [hq]; push_cast; rw [pow_mul']; ring
      have ha_2b : a ≤ 2 * ((a + 1) / 2) := by omega
      have hpa_u2 : ((p ^ a : ℕ) : ℤ) ∣ u.2 ^ 2 :=
        (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p ha_2b)).trans hu2_sq
      unfold sQuad
      exact dvd_sub (dvd_mul_of_dvd_left hpaz2 _) (dvd_mul_of_dvd_right hpa_u2 _)
  · intro x _ hdvd
    refine ⟨(p ^ ((a + 1) / 2), (1, 0)), List.mem_singleton_self _, ?_⟩
    have hf1 : F1Int (1, 0) x = x.2 := by unfold F1Int; ring
    rw [hf1]
    have hzx2 : ((p ^ a : ℕ) : ℤ) ∣ z.1 * x.2 ^ 2 := by
      have h1 : ((p ^ a : ℕ) : ℤ) ∣ z.2 * x.1 ^ 2 := dvd_mul_of_dvd_left hpaz2 _
      simpa [sQuad] using dvd_sub h1 hdvd
    have hcop_z1 : Nat.Coprime (p ^ a) z.1.natAbs :=
      (hp.coprime_iff_not_dvd.mpr fun hdv => hpz1 (Int.ofNat_dvd_left.mpr hdv)).pow_left a
    have hnat : p ^ a ∣ z.1.natAbs * (x.2 ^ 2).natAbs := by
      rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hzx2
    have hx2_sq : ((p ^ a : ℕ) : ℤ) ∣ x.2 ^ 2 :=
      Int.ofNat_dvd_left.mpr (hcop_z1.dvd_of_dvd_mul_left hnat)
    exact pow_ceil_half_dvd_of_pow_dvd_sq_quad hp hx2_sq
  · intro dv₁ h₁ dv₂ h₂ _ _ _ _
    rw [List.mem_singleton] at h₁ h₂
    rw [h₁, h₂]

private lemma primePowQuadSublatsUnram1_case_odd {z : ℤ × ℤ} {p a : ℕ}
    (hp : p.Prime) (hpz1 : ¬ ((p : ℤ) ∣ z.1)) (hz2 : z.2 ≠ 0)
    (hlt : z.2.natAbs.factorization p < a) (hodd : z.2.natAbs.factorization p % 2 = 1) :
    IsQuadSublatPartition z (p ^ a) [] := by
  set k := z.2.natAbs.factorization p
  refine ⟨List.nodup_nil, Nat.zero_le _, by simp, ?_, by simp⟩
  intro x hgcd hdvd
  exfalso
  have hz2_ne : z.2.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz2
  have hpk_z2 : ((p ^ k : ℕ) : ℤ) ∣ z.2 :=
    Int.ofNat_dvd_left.mpr ((hp.pow_dvd_iff_le_factorization hz2_ne).mpr le_rfl)
  have hpk1_nz2 : ¬ (((p ^ (k + 1) : ℕ) : ℤ) ∣ z.2) := by
    intro hdv
    have := (hp.pow_dvd_iff_le_factorization hz2_ne).mp (Int.ofNat_dvd_left.mp hdv)
    omega
  have hk_pos : 1 ≤ k := by omega
  have hpa_k1 : ((p ^ (k + 1) : ℕ) : ℤ) ∣ ((p ^ a : ℕ) : ℤ) :=
    Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))
  have hdvd_k1 : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (z.2 * x.1 ^ 2 - z.1 * x.2 ^ 2) :=
    hpa_k1.trans hdvd
  by_cases hx20 : x.2 = 0
  · rw [hx20] at hdvd_k1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
      at hdvd_k1
    have hpx1 : (p : ℤ) ∣ x.1 := by
      by_contra hnpx1
      have hcop_x1 : Nat.Coprime (p ^ (k + 1)) (x.1 ^ 2).natAbs := by
        rw [Int.natAbs_pow]
        exact ((hp.coprime_iff_not_dvd.mpr fun hdv =>
          hnpx1 (Int.ofNat_dvd_left.mpr hdv)).pow_right 2).pow_left (k + 1)
      have hnat : p ^ (k + 1) ∣ z.2.natAbs * (x.1 ^ 2).natAbs := by
        rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdvd_k1
      exact hpk1_nz2 (Int.ofNat_dvd_left.mpr (hcop_x1.dvd_of_dvd_mul_right hnat))
    have : p ∣ Int.gcd x.1 x.2 := by
      rw [hx20]; simpa [Int.gcd] using Int.ofNat_dvd_left.mp hpx1
    rw [hgcd] at this
    exact hp.not_dvd_one this
  · set m := x.2.natAbs.factorization p
    have hx2_ne : x.2.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx20
    by_cases h2m_lt : 2 * m < k
    · have h2m1_le_k : 2 * m + 1 ≤ k := by omega
      have hdv_2m1 : ((p ^ (2 * m + 1) : ℕ) : ℤ) ∣ (z.2 * x.1 ^ 2 - z.1 * x.2 ^ 2) :=
        (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega : 2 * m + 1 ≤ k + 1))).trans hdvd_k1
      have hdv_z2 : ((p ^ (2 * m + 1) : ℕ) : ℤ) ∣ z.2 * x.1 ^ 2 :=
        dvd_mul_of_dvd_left
          ((Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p h2m1_le_k)).trans hpk_z2) _
      have hdv_zx2 : ((p ^ (2 * m + 1) : ℕ) : ℤ) ∣ z.1 * x.2 ^ 2 := by
        simpa using dvd_sub hdv_z2 hdv_2m1
      have hcop_z1 : Nat.Coprime (p ^ (2 * m + 1)) z.1.natAbs :=
        (hp.coprime_iff_not_dvd.mpr fun hdv => hpz1 (Int.ofNat_dvd_left.mpr hdv)).pow_left _
      have hnat : p ^ (2 * m + 1) ∣ z.1.natAbs * (x.2.natAbs ^ 2) := by
        have := Int.ofNat_dvd_left.mp hdv_zx2
        rwa [Int.natAbs_mul, Int.natAbs_pow] at this
      have hdv_x2sq : p ^ (2 * m + 1) ∣ x.2.natAbs ^ 2 := hcop_z1.dvd_of_dvd_mul_left hnat
      have hfac := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hx2_ne)).mp hdv_x2sq
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac
      omega
    · have hk1_le_2m : k + 1 ≤ 2 * m := by omega
      have hm_pos : 1 ≤ m := by omega
      have hpx2 : (p : ℤ) ∣ x.2 :=
        Int.ofNat_dvd_left.mpr (pow_one p ▸ (hp.pow_dvd_iff_le_factorization hx2_ne).mpr hm_pos)
      have hpm_x2 : ((p ^ m : ℕ) : ℤ) ∣ x.2 :=
        Int.ofNat_dvd_left.mpr ((hp.pow_dvd_iff_le_factorization hx2_ne).mpr le_rfl)
      have hp2m_x2sq : ((p ^ (2 * m) : ℕ) : ℤ) ∣ x.2 ^ 2 := by
        rcases hpm_x2 with ⟨q, hq⟩
        refine ⟨q ^ 2, ?_⟩
        rw [hq]; push_cast; rw [pow_mul']; ring
      have hdv_zx2 : ((p ^ (k + 1) : ℕ) : ℤ) ∣ z.1 * x.2 ^ 2 :=
        dvd_mul_of_dvd_right
          ((Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hk1_le_2m)).trans hp2m_x2sq) _
      have hdv_z2x1 : ((p ^ (k + 1) : ℕ) : ℤ) ∣ z.2 * x.1 ^ 2 := by
        simpa using dvd_add hdvd_k1 hdv_zx2
      have hpx1 : (p : ℤ) ∣ x.1 := by
        by_contra hnpx1
        have hcop_x1 : Nat.Coprime (p ^ (k + 1)) (x.1 ^ 2).natAbs := by
          rw [Int.natAbs_pow]
          exact ((hp.coprime_iff_not_dvd.mpr fun hdv =>
            hnpx1 (Int.ofNat_dvd_left.mpr hdv)).pow_right 2).pow_left (k + 1)
        have hnat : p ^ (k + 1) ∣ z.2.natAbs * (x.1 ^ 2).natAbs := by
          rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdv_z2x1
        exact hpk1_nz2 (Int.ofNat_dvd_left.mpr (hcop_x1.dvd_of_dvd_mul_right hnat))
      have : p ∣ Int.gcd x.1 x.2 :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpx1) (Int.ofNat_dvd_left.mp hpx2)
      rw [hgcd] at this
      exact hp.not_dvd_one this

private lemma z2_ediv_pow_props {z₂ : ℤ} {p s : ℕ} (hp : p.Prime) (hz2 : z₂ ≠ 0)
    (hfac : z₂.natAbs.factorization p = 2 * s) :
    let z₂' : ℤ := z₂ / ((p ^ (2 * s) : ℕ) : ℤ)
    z₂ = ((p ^ (2 * s) : ℕ) : ℤ) * z₂' ∧ ¬ ((p : ℤ) ∣ z₂') ∧
      Nat.Coprime p z₂'.natAbs := by
  dsimp only
  have hz2_ne : z₂.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz2
  have hp2s_z2 : ((p ^ (2 * s) : ℕ) : ℤ) ∣ z₂ :=
    Int.ofNat_dvd_left.mpr ((hp.pow_dvd_iff_le_factorization hz2_ne).mpr (by omega))
  have heq : z₂ = ((p ^ (2 * s) : ℕ) : ℤ) * (z₂ / ((p ^ (2 * s) : ℕ) : ℤ)) :=
    (Int.mul_ediv_cancel' hp2s_z2).symm
  have hndvd : ¬ ((p : ℤ) ∣ (z₂ / ((p ^ (2 * s) : ℕ) : ℤ))) := by
    intro ⟨q, hq⟩
    have hdv_succ : ((p ^ (2 * s + 1) : ℕ) : ℤ) ∣ z₂ := by
      refine ⟨q, ?_⟩
      conv_lhs => rw [heq, hq]
      push_cast; rw [pow_succ]; ring
    have := (hp.pow_dvd_iff_le_factorization hz2_ne).mp (Int.ofNat_dvd_left.mp hdv_succ)
    omega
  refine ⟨heq, hndvd, hp.coprime_iff_not_dvd.mpr fun hdv => hndvd (Int.ofNat_dvd_left.mpr hdv)⟩

private lemma isQuadCyclicSublat_even_root {z : ℤ × ℤ} {p a s r : ℕ} {z₂' : ℤ}
    (hp : p.Prime) (hpz1 : ¬ ((p : ℤ) ∣ z.1))
    (hz2_eq : z.2 = ((p ^ (2 * s) : ℕ) : ℤ) * z₂')
    (hcop_z2' : Nat.Coprime p z₂'.natAbs)
    (hr_pos : 1 ≤ r) (ha_eq : 2 * s + r = a)
    {t : ZMod (p ^ r)} (ht : t ∈ zmodSqrts (z.1 * z₂') (p ^ r)) :
    let inv_z2' : ZMod (p ^ r) := zmodInvOfCoprime (p ^ r) z₂'
    IsQuadCyclicSublat z (p ^ a)
      (p ^ (s + r), (((t * inv_z2').val : ℤ), ((p ^ s : ℕ) : ℤ))) := by
  dsimp only
  have hpr0 : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  let _ : NeZero (p ^ r) := ⟨hpr0⟩
  have ht_sq : t ^ 2 = ((z.1 * z₂' : ℤ) : ZMod (p ^ r)) := by
    unfold zmodSqrts at ht
    simp only [hpr0, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact ht
  let inv_z2' : ZMod (p ^ r) := zmodInvOfCoprime (p ^ r) z₂'
  have hinv_eq : (z₂' : ZMod (p ^ r)) * inv_z2' = 1 :=
    mul_zmodInvOfCoprime (hcop_z2'.pow_left r)
  set u_t : ℤ := ((t * inv_z2').val : ℤ)
  have hut_zmod : (u_t : ZMod (p ^ r)) = t * inv_z2' := by
    dsimp [u_t]; simp
  have hp_ndvd_ut : ¬ ((p : ℤ) ∣ u_t) := by
    intro hput
    have hp_pr : ((p : ℤ)) ∣ ((p ^ r : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self p (by omega : r ≠ 0)
    have h1 : (z₂' : ZMod (p ^ r)) * (u_t : ZMod (p ^ r)) = t := by
      rw [hut_zmod]
      calc (z₂' : ZMod (p ^ r)) * (t * inv_z2')
          = ((z₂' : ZMod (p ^ r)) * inv_z2') * t := by ring
        _ = t := by rw [hinv_eq, one_mul]
    have hsq_u : (((z₂' * u_t) ^ 2 - z.1 * z₂' : ℤ) : ZMod (p ^ r)) = 0 := by
      calc (((z₂' * u_t) ^ 2 - z.1 * z₂' : ℤ) : ZMod (p ^ r))
          = ((z₂' : ZMod (p ^ r)) * (u_t : ZMod (p ^ r))) ^ 2 -
              ((z.1 * z₂' : ℤ) : ZMod (p ^ r)) := by push_cast; ring
        _ = 0 := by rw [h1, ht_sq, sub_self]
    have hdv_pr : ((p ^ r : ℕ) : ℤ) ∣ ((z₂' * u_t) ^ 2 - z.1 * z₂') :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ r)).mp hsq_u
    have hdv_p : (p : ℤ) ∣ ((z₂' * u_t) ^ 2 - z.1 * z₂') := hp_pr.trans hdv_pr
    have hdv_sq : (p : ℤ) ∣ (z₂' * u_t) ^ 2 := by
      rw [sq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hput _) _
    have hdv_prod : (p : ℤ) ∣ z.1 * z₂' := by simpa using dvd_sub hdv_sq hdv_p
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hdv_prod with h1' | h2'
    · exact hpz1 h1'
    · have : p ∣ Nat.gcd p z₂'.natAbs := Nat.dvd_gcd (dvd_refl p) (Int.ofNat_dvd_left.mp h2')
      rw [hcop_z2'.gcd_eq_one] at this
      exact hp.not_dvd_one this
  have hcop_ut : Nat.Coprime u_t.natAbs (p ^ s) :=
    (hp.coprime_iff_not_dvd.mpr fun hdv => hp_ndvd_ut (Int.ofNat_dvd_left.mpr hdv)).symm.pow_right s
  have hgcd_v : Int.gcd u_t ((p ^ s : ℕ) : ℤ) = 1 := by
    rw [Int.gcd, Int.natAbs_natCast]; exact hcop_ut
  refine ⟨Nat.one_le_pow _ _ hp.pos, Nat.pow_dvd_pow p (by omega : s + r ≤ a), ?_, hgcd_v, ?_⟩
  · intro q hq hqd
    obtain rfl : p = q := (Nat.Prime.dvd_iff_eq hp hq.ne_one).mp (hq.dvd_of_dvd_pow hqd)
    exact dvd_pow_self p (by omega)
  · intro u hu
    have hf1 : F1Int (u_t, ((p ^ s : ℕ) : ℤ)) u = u_t * u.2 - ((p ^ s : ℕ) : ℤ) * u.1 := rfl
    rw [hf1] at hu
    have hps_ut_u2 : ((p ^ s : ℕ) : ℤ) ∣ u_t * u.2 := by
      have h1 : ((p ^ s : ℕ) : ℤ) ∣ (u_t * u.2 - ((p ^ s : ℕ) : ℤ) * u.1) :=
        (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (Nat.le_add_right s r))).trans hu
      have h2 : ((p ^ s : ℕ) : ℤ) ∣ ((p ^ s : ℕ) : ℤ) * u.1 := dvd_mul_right _ _
      simpa using dvd_add h1 h2
    have hnat_u2 : p ^ s ∣ u_t.natAbs * u.2.natAbs := by
      rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hps_ut_u2
    obtain ⟨u₂', hu2_eq⟩ : ((p ^ s : ℕ) : ℤ) ∣ u.2 :=
      Int.ofNat_dvd_left.mpr (hcop_ut.symm.dvd_of_dvd_mul_left hnat_u2)
    have hpr_lin : ((p ^ r : ℕ) : ℤ) ∣ (u_t * u₂' - u.1) := by
      rcases hu with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hpow : ((p ^ (s + r) : ℕ) : ℤ) = ((p ^ s : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) := by
        push_cast; rw [pow_add]
      have hps_ne : (p : ℤ) ^ s ≠ 0 := pow_ne_zero s (Int.natCast_ne_zero.mpr hp.ne_zero)
      apply mul_left_cancel₀ hps_ne
      calc (p ^ s : ℤ) * (u_t * u₂' - u.1)
          = u_t * (((p ^ s : ℕ) : ℤ) * u₂') - ((p ^ s : ℕ) : ℤ) * u.1 := by push_cast; ring
        _ = ((p ^ (s + r) : ℕ) : ℤ) * q := by rw [← hu2_eq, hq]
        _ = (p ^ s : ℤ) * (((p ^ r : ℕ) : ℤ) * q) := by rw [hpow]; push_cast; ring
    have hu1_zmod : (u.1 : ZMod (p ^ r)) = (u_t : ZMod (p ^ r)) * (u₂' : ZMod (p ^ r)) := by
      have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ r)).mpr hpr_lin
      push_cast at hz0
      exact (sub_eq_zero.mp hz0).symm
    have hzu1_zmod : (z₂' : ZMod (p ^ r)) * (u.1 : ZMod (p ^ r)) = t * (u₂' : ZMod (p ^ r)) := by
      rw [hu1_zmod, hut_zmod, ← mul_assoc, ← mul_assoc, mul_comm (z₂' : ZMod (p ^ r)) t,
          mul_assoc t, hinv_eq, mul_one]
    have hsq_zmod : (((z₂' * u.1 ^ 2 - z.1 * u₂' ^ 2 : ℤ)) : ZMod (p ^ r)) = 0 := by
      have hmul : (z₂' : ZMod (p ^ r)) * (((z₂' * u.1 ^ 2 - z.1 * u₂' ^ 2 : ℤ)) : ZMod (p ^ r)) = 0 := by
        calc (z₂' : ZMod (p ^ r)) * (((z₂' * u.1 ^ 2 - z.1 * u₂' ^ 2 : ℤ)) : ZMod (p ^ r))
            = ((z₂' : ZMod (p ^ r)) * (u.1 : ZMod (p ^ r))) ^ 2 -
                ((z.1 * z₂' : ℤ) : ZMod (p ^ r)) * (u₂' : ZMod (p ^ r)) ^ 2 := by
                push_cast; ring
          _ = 0 := by rw [hzu1_zmod, mul_pow, ht_sq, sub_self]
      calc (((z₂' * u.1 ^ 2 - z.1 * u₂' ^ 2 : ℤ)) : ZMod (p ^ r))
          = (inv_z2' * (z₂' : ZMod (p ^ r))) *
              (((z₂' * u.1 ^ 2 - z.1 * u₂' ^ 2 : ℤ)) : ZMod (p ^ r)) := by
              rw [mul_comm inv_z2', hinv_eq, one_mul]
        _ = inv_z2' * 0 := by rw [mul_assoc, hmul]
        _ = 0 := mul_zero _
    have hpr_sq : ((p ^ r : ℕ) : ℤ) ∣ (z₂' * u.1 ^ 2 - z.1 * u₂' ^ 2) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ r)).mp hsq_zmod
    have hsquad_eq : sQuad z u = ((p ^ (2 * s) : ℕ) : ℤ) * (z₂' * u.1 ^ 2 - z.1 * u₂' ^ 2) := by
      unfold sQuad; rw [hz2_eq, hu2_eq]; push_cast; ring
    have hpa_eq : ((p ^ a : ℕ) : ℤ) = ((p ^ (2 * s) : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) := by
      rw [← ha_eq]; push_cast; rw [pow_add]
    rw [hsquad_eq, hpa_eq]
    exact mul_dvd_mul_left _ hpr_sq

private lemma primePowQuadSublatsUnram1_case_even {z : ℤ × ℤ} {p a : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hpz1 : ¬ ((p : ℤ) ∣ z.1)) (hz2 : z.2 ≠ 0)
    (hlt : z.2.natAbs.factorization p < a) (heven : z.2.natAbs.factorization p % 2 = 0) :
    let s : ℕ := z.2.natAbs.factorization p / 2
    let r : ℕ := a - 2 * s
    let z₂' : ℤ := z.2 / ((p ^ (2 * s) : ℕ) : ℤ)
    let inv_z2' : ZMod (p ^ r) := zmodInvOfCoprime (p ^ r) z₂'
    IsQuadSublatPartition z (p ^ a)
      ((zmodSqrts (z.1 * z₂') (p ^ r)).toList.map fun t =>
        (p ^ (s + r), (((t * inv_z2').val : ℤ), ((p ^ s : ℕ) : ℤ)))) := by
  dsimp only
  set k := z.2.natAbs.factorization p
  set s := k / 2
  set r := a - 2 * s
  have h2s : 2 * s = k := by omega
  have hr_pos : 1 ≤ r := by omega
  have hr_le : r ≤ a := Nat.sub_le a (2 * s)
  have ha_eq : 2 * s + r = a := by omega
  have hpr0 : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  let _ : NeZero (p ^ r) := ⟨hpr0⟩
  obtain ⟨hz2_eq, hp_ndvd_z2', hcop_z2'⟩ := z2_ediv_pow_props hp hz2 h2s.symm
  set z₂' : ℤ := z.2 / ((p ^ (2 * s) : ℕ) : ℤ)
  set inv_z2' : ZMod (p ^ r) := zmodInvOfCoprime (p ^ r) z₂'
  have hinv_eq : (z₂' : ZMod (p ^ r)) * inv_z2' = 1 :=
    mul_zmodInvOfCoprime (hcop_z2'.pow_left r)
  let mkSub (t : ZMod (p ^ r)) : ℕ × (ℤ × ℤ) :=
    (p ^ (s + r), (((t * inv_z2').val : ℤ), ((p ^ s : ℕ) : ℤ)))
  have hmk_inj : Function.Injective mkSub := by
    intro t₁ t₂ heq
    have hval : (t₁ * inv_z2').val = (t₂ * inv_z2').val := by
      have h1 : (((t₁ * inv_z2').val : ℤ)) = (((t₂ * inv_z2').val : ℤ)) :=
        congrArg (fun dv => dv.2.1) heq
      exact_mod_cast h1
    have hmul := ZMod.val_injective (p ^ r) hval
    calc t₁ = (t₁ * inv_z2') * (z₂' : ZMod (p ^ r)) := by
            rw [mul_assoc, mul_comm inv_z2', hinv_eq, mul_one]
      _ = (t₂ * inv_z2') * (z₂' : ZMod (p ^ r)) := by rw [hmul]
      _ = t₂ := by rw [mul_assoc, mul_comm inv_z2', hinv_eq, mul_one]
  have hcop_prod : Nat.Coprime p (z.1 * z₂').natAbs := by
    rw [Int.natAbs_mul]
    exact (hp.coprime_iff_not_dvd.mpr fun hdv =>
      hpz1 (Int.ofNat_dvd_left.mpr hdv)).mul_right hcop_z2'
  refine ⟨(Finset.nodup_toList _).map hmk_inj, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList]
    exact card_zmodSqrts_prime_pow_le_divisors_sq hp ha hr_pos hr_le hcop_prod
  · intro dv hmem
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
    exact isQuadCyclicSublat_even_root hp hpz1 hz2_eq hcop_z2' hr_pos ha_eq
      (Finset.mem_toList.mp ht)
  · intro x hgcd hdvd
    have hpa_eq : ((p ^ a : ℕ) : ℤ) = ((p ^ (2 * s) : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) := by
      rw [← ha_eq]; push_cast; rw [pow_add]
    have hp2s_zx2 : ((p ^ (2 * s) : ℕ) : ℤ) ∣ z.1 * x.2 ^ 2 := by
      have h1 : ((p ^ (2 * s) : ℕ) : ℤ) ∣ (z.2 * x.1 ^ 2 - z.1 * x.2 ^ 2) :=
        (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega : 2 * s ≤ a))).trans hdvd
      have h2 : ((p ^ (2 * s) : ℕ) : ℤ) ∣ z.2 * x.1 ^ 2 := by
        rw [hz2_eq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      simpa using dvd_sub h2 h1
    have hcop_z1_2s : Nat.Coprime (p ^ (2 * s)) z.1.natAbs :=
      (hp.coprime_iff_not_dvd.mpr fun hdv => hpz1 (Int.ofNat_dvd_left.mpr hdv)).pow_left _
    have hnat_x2sq : p ^ (2 * s) ∣ z.1.natAbs * (x.2 ^ 2).natAbs := by
      rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hp2s_zx2
    have hp2s_x2sq : ((p ^ (2 * s) : ℕ) : ℤ) ∣ x.2 ^ 2 :=
      Int.ofNat_dvd_left.mpr (hcop_z1_2s.dvd_of_dvd_mul_left hnat_x2sq)
    have hps_x2 : ((p ^ s : ℕ) : ℤ) ∣ x.2 := by
      have := pow_ceil_half_dvd_of_pow_dvd_sq_quad hp hp2s_x2sq
      have hdiv_eq : (2 * s + 1) / 2 = s := by omega
      rwa [hdiv_eq] at this
    rcases hps_x2 with ⟨x₂', hx2_eq⟩
    have hpr_red : ((p ^ r : ℕ) : ℤ) ∣ (z₂' * x.1 ^ 2 - z.1 * x₂' ^ 2) := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hp2s_ne : ((p ^ (2 * s) : ℕ) : ℤ) ≠ 0 :=
        Int.natCast_ne_zero.mpr (pow_ne_zero (2 * s) hp.ne_zero)
      apply mul_left_cancel₀ hp2s_ne
      calc ((p ^ (2 * s) : ℕ) : ℤ) * (z₂' * x.1 ^ 2 - z.1 * x₂' ^ 2)
          = sQuad z x := by unfold sQuad; rw [hz2_eq, hx2_eq]; push_cast; ring
        _ = ((p ^ a : ℕ) : ℤ) * q := hq
        _ = ((p ^ (2 * s) : ℕ) : ℤ) * (((p ^ r : ℕ) : ℤ) * q) := by rw [hpa_eq]; ring
    have hp_ndvd_x2' : ¬ ((p : ℤ) ∣ x₂') := by
      intro hpx2'
      have hpx2 : (p : ℤ) ∣ x.2 := by
        rw [hx2_eq]
        rcases eq_zero_or_pos s with hs0 | hs_pos
        · rw [hs0]; simpa using hpx2'
        · exact dvd_mul_of_dvd_left (by exact_mod_cast dvd_pow_self p hs_pos.ne') _
      have hp_red : (p : ℤ) ∣ (z₂' * x.1 ^ 2 - z.1 * x₂' ^ 2) :=
        (by exact_mod_cast dvd_pow_self p (by omega : r ≠ 0) :
          (p : ℤ) ∣ ((p ^ r : ℕ) : ℤ)).trans hpr_red
      have hp_z1x2 : (p : ℤ) ∣ z.1 * x₂' ^ 2 := by
        rw [sq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpx2' _) _
      have hp_z2x1 : (p : ℤ) ∣ z₂' * x.1 ^ 2 := by simpa using dvd_add hp_red hp_z1x2
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hpx1_sq : (p : ℤ) ∣ x.1 ^ 2 :=
        (hp_int.dvd_or_dvd hp_z2x1).resolve_left hp_ndvd_z2'
      have hpx1 : (p : ℤ) ∣ x.1 := hp_int.dvd_of_dvd_pow hpx1_sq
      have : p ∣ Int.gcd x.1 x.2 :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpx1) (Int.ofNat_dvd_left.mp hpx2)
      rw [hgcd] at this
      exact hp.not_dvd_one this
    have hcop_x2' : Nat.Coprime (p ^ r) x₂'.natAbs :=
      (hp.coprime_iff_not_dvd.mpr fun hdv => hp_ndvd_x2' (Int.ofNat_dvd_left.mpr hdv)).pow_left r
    let inv_x2' : ZMod (p ^ r) := zmodInvOfCoprime (p ^ r) x₂'
    have hinv_x2' : (x₂' : ZMod (p ^ r)) * inv_x2' = 1 := mul_zmodInvOfCoprime hcop_x2'
    let t : ZMod (p ^ r) := (z₂' : ZMod (p ^ r)) * (x.1 : ZMod (p ^ r)) * inv_x2'
    have ht_mem : t ∈ zmodSqrts (z.1 * z₂') (p ^ r) := by
      unfold zmodSqrts
      simp only [hpr0, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ r)).mpr hpr_red
      have hsq_eq : (z₂' : ZMod (p ^ r)) * (x.1 : ZMod (p ^ r)) ^ 2 =
          (z.1 : ZMod (p ^ r)) * (x₂' : ZMod (p ^ r)) ^ 2 := by
        push_cast at hz0; exact sub_eq_zero.mp hz0
      calc t ^ 2
          = (z₂' : ZMod (p ^ r)) * ((z₂' : ZMod (p ^ r)) * (x.1 : ZMod (p ^ r)) ^ 2) *
              inv_x2' ^ 2 := by dsimp [t]; ring
        _ = ((z.1 * z₂' : ℤ) : ZMod (p ^ r)) * ((x₂' : ZMod (p ^ r)) * inv_x2') ^ 2 := by
              rw [hsq_eq]; push_cast; ring
        _ = ((z.1 * z₂' : ℤ) : ZMod (p ^ r)) := by rw [hinv_x2', one_pow, mul_one]
    refine ⟨mkSub t, List.mem_map.mpr ⟨t, Finset.mem_toList.mpr ht_mem, rfl⟩, ?_⟩
    have hut_x2 : (((((t * inv_z2').val : ℤ) * x₂' - x.1 : ℤ)) : ZMod (p ^ r)) = 0 := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      dsimp [t]
      calc ((z₂' : ZMod (p ^ r)) * (x.1 : ZMod (p ^ r)) * inv_x2' * inv_z2') *
              (x₂' : ZMod (p ^ r)) - (x.1 : ZMod (p ^ r))
          = ((z₂' : ZMod (p ^ r)) * inv_z2') * ((x₂' : ZMod (p ^ r)) * inv_x2') *
              (x.1 : ZMod (p ^ r)) - (x.1 : ZMod (p ^ r)) := by ring
        _ = 0 := by rw [hinv_eq, hinv_x2', one_mul, one_mul, sub_self]
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ r)).mp hut_x2
    refine ⟨q, ?_⟩
    dsimp [mkSub]; unfold F1Int
    rw [hx2_eq]
    have hpow : ((p ^ (s + r) : ℕ) : ℤ) = ((p ^ s : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) := by
      push_cast; rw [pow_add]
    calc ((t * inv_z2').val : ℤ) * (((p ^ s : ℕ) : ℤ) * x₂') - ((p ^ s : ℕ) : ℤ) * x.1
        = ((p ^ s : ℕ) : ℤ) * (((t * inv_z2').val : ℤ) * x₂' - x.1) := by ring
      _ = ((p ^ s : ℕ) : ℤ) * (((p ^ r : ℕ) : ℤ) * q) := by rw [hq]
      _ = ((p ^ (s + r) : ℕ) : ℤ) * q := by rw [hpow]; ring
  · intro dv₁ hmem₁ dv₂ hmem₂ x hgcd hf₁ hf₂
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hmem₁
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hmem₂
    change mkSub t₁ = mkSub t₂
    congr 1
    -- Both `mkSub t₁` and `mkSub t₂` satisfy `IsQuadCyclicSublat`; cancel `p^s` from `x.2`
    have hsub₁ := isQuadCyclicSublat_even_root hp hpz1 hz2_eq hcop_z2' hr_pos ha_eq
      (Finset.mem_toList.mp ht₁)
    have hgcd_v₁ : Int.gcd (((t₁ * inv_z2').val : ℤ)) ((p ^ s : ℕ) : ℤ) = 1 := hsub₁.2.2.2.1
    have hcop_ut₁ : Nat.Coprime ((t₁ * inv_z2').val : ℤ).natAbs (p ^ s) := by
      have := hgcd_v₁; rwa [Int.gcd, Int.natAbs_natCast] at this
    have hps_x2 : ((p ^ s : ℕ) : ℤ) ∣ x.2 := by
      have h1 : ((p ^ s : ℕ) : ℤ) ∣ F1Int (mkSub t₁).2 x :=
        (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (Nat.le_add_right s r))).trans hf₁
      have h2 : ((p ^ s : ℕ) : ℤ) ∣ ((t₁ * inv_z2').val : ℤ) * x.2 := by
        dsimp only [mkSub, F1Int] at h1
        have := dvd_add h1 (dvd_mul_right ((p ^ s : ℕ) : ℤ) x.1)
        simpa using this
      have hnat : p ^ s ∣ ((t₁ * inv_z2').val : ℤ).natAbs * x.2.natAbs := by
        rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp h2
      exact Int.ofNat_dvd_left.mpr (hcop_ut₁.symm.dvd_of_dvd_mul_left hnat)
    rcases hps_x2 with ⟨x₂', hx2_eq⟩
    have hlin : ∀ t : ZMod (p ^ r), ((p ^ (s + r) : ℕ) : ℤ) ∣ F1Int (mkSub t).2 x →
        (x.1 : ZMod (p ^ r)) = (t * inv_z2') * (x₂' : ZMod (p ^ r)) := by
      intro t hft
      rcases hft with ⟨q, hq⟩
      have hpr_d : ((p ^ r : ℕ) : ℤ) ∣ (((t * inv_z2').val : ℤ) * x₂' - x.1) := by
        refine ⟨q, ?_⟩
        have hps_ne : ((p ^ s : ℕ) : ℤ) ≠ 0 :=
          Int.natCast_ne_zero.mpr (pow_ne_zero s hp.ne_zero)
        apply mul_left_cancel₀ hps_ne
        have hpow : ((p ^ (s + r) : ℕ) : ℤ) = ((p ^ s : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) := by
          push_cast; rw [pow_add]
        dsimp [mkSub, F1Int] at hq
        rw [hx2_eq] at hq
        calc ((p ^ s : ℕ) : ℤ) * (((t * inv_z2').val : ℤ) * x₂' - x.1)
            = ((t * inv_z2').val : ℤ) * (((p ^ s : ℕ) : ℤ) * x₂') - ((p ^ s : ℕ) : ℤ) * x.1 := by
                ring
          _ = ((p ^ (s + r) : ℕ) : ℤ) * q := hq
          _ = ((p ^ s : ℕ) : ℤ) * (((p ^ r : ℕ) : ℤ) * q) := by rw [hpow]; ring
      have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ r)).mpr hpr_d
      push_cast at hz0
      simp only [ZMod.natCast_zmod_val] at hz0
      exact (sub_eq_zero.mp hz0).symm
    have he1 := hlin t₁ hf₁
    have he2 := hlin t₂ hf₂
    have hp_ndvd_x2' : ¬ ((p : ℤ) ∣ x₂') := by
      intro hpx2'
      have hpx2 : (p : ℤ) ∣ x.2 := by
        rw [hx2_eq]
        rcases eq_zero_or_pos s with hs0 | hs_pos
        · rw [hs0]; simpa using hpx2'
        · exact dvd_mul_of_dvd_left (by exact_mod_cast dvd_pow_self p hs_pos.ne') _
      have hz_x1 : (x.1 : ZMod (p ^ r)) = (t₁ * inv_z2') * (x₂' : ZMod (p ^ r)) := he1
      have hdv_pr : ((p ^ r : ℕ) : ℤ) ∣ (x.1 - ((t₁ * inv_z2').val : ℤ) * x₂') := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; simp only [ZMod.natCast_zmod_val]; rw [hz_x1, sub_self]
      have hdv_p : (p : ℤ) ∣ (x.1 - ((t₁ * inv_z2').val : ℤ) * x₂') :=
        (by exact_mod_cast dvd_pow_self p (by omega : r ≠ 0) :
          (p : ℤ) ∣ ((p ^ r : ℕ) : ℤ)).trans hdv_pr
      have hpx1 : (p : ℤ) ∣ x.1 := by
        have := dvd_add hdv_p (dvd_mul_of_dvd_right hpx2' ((t₁ * inv_z2').val : ℤ))
        simpa using this
      have : p ∣ Int.gcd x.1 x.2 :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpx1) (Int.ofNat_dvd_left.mp hpx2)
      rw [hgcd] at this
      exact hp.not_dvd_one this
    have hcop_x2' : Nat.Coprime (p ^ r) x₂'.natAbs :=
      (hp.coprime_iff_not_dvd.mpr fun hdv => hp_ndvd_x2' (Int.ofNat_dvd_left.mpr hdv)).pow_left r
    let inv_x2' : ZMod (p ^ r) := zmodInvOfCoprime (p ^ r) x₂'
    have hinv_x2' : (x₂' : ZMod (p ^ r)) * inv_x2' = 1 := mul_zmodInvOfCoprime hcop_x2'
    have heq_m : (t₁ * inv_z2') * (x₂' : ZMod (p ^ r)) = (t₂ * inv_z2') * (x₂' : ZMod (p ^ r)) :=
      he1.symm.trans he2
    calc t₁ = ((t₁ * inv_z2') * (x₂' : ZMod (p ^ r))) * inv_x2' * (z₂' : ZMod (p ^ r)) := by
            calc t₁ = t₁ * ((z₂' : ZMod (p ^ r)) * inv_z2') * ((x₂' : ZMod (p ^ r)) * inv_x2') := by
                    rw [hinv_eq, hinv_x2', mul_one, mul_one]
              _ = ((t₁ * inv_z2') * (x₂' : ZMod (p ^ r))) * inv_x2' * (z₂' : ZMod (p ^ r)) := by ring
      _ = ((t₂ * inv_z2') * (x₂' : ZMod (p ^ r))) * inv_x2' * (z₂' : ZMod (p ^ r)) := by rw [heq_m]
      _ = t₂ := by
            calc ((t₂ * inv_z2') * (x₂' : ZMod (p ^ r))) * inv_x2' * (z₂' : ZMod (p ^ r))
                = t₂ * ((z₂' : ZMod (p ^ r)) * inv_z2') * ((x₂' : ZMod (p ^ r)) * inv_x2') := by ring
              _ = t₂ := by rw [hinv_eq, hinv_x2', mul_one, mul_one]

lemma primePowQuadSublatsUnram1_spec {z : ℤ × ℤ} {p : ℕ} (hp : p.Prime)
    (hpz1 : ¬ ((p : ℤ) ∣ z.1)) (hz2 : z.2 ≠ 0) (a : ℕ) :
    IsQuadSublatPartition z (p ^ a) (primePowQuadSublatsUnram1 z p a) := by
  unfold primePowQuadSublatsUnram1
  by_cases ha0 : a = 0
  · subst ha0
    simp only [↓reduceIte, pow_zero]
    refine ⟨List.nodup_singleton _, by simp, ?_, ?_, ?_⟩
    · intro dv hdv
      rw [List.mem_singleton] at hdv; subst hdv
      refine ⟨le_rfl, dvd_refl 1, fun q hq hqd => absurd hqd hq.not_dvd_one, by simp,
        fun _ _ => one_dvd _⟩
    · intro x _ _
      exact ⟨(1, (1, 0)), List.mem_singleton_self _, one_dvd _⟩
    · intro dv₁ h₁ dv₂ h₂ _ _ _ _
      rw [List.mem_singleton] at h₁ h₂; rw [h₁, h₂]
  · simp only [ha0, ↓reduceIte]
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
    by_cases hle : a ≤ z.2.natAbs.factorization p
    · simp only [hle, ↓reduceIte]
      exact primePowQuadSublatsUnram1_case_le hp ha1 hpz1 hz2 hle
    · simp only [hle, ↓reduceIte]
      have hlt : z.2.natAbs.factorization p < a := Nat.lt_of_not_ge hle
      by_cases hodd : z.2.natAbs.factorization p % 2 = 1
      · simp only [hodd, ↓reduceIte]
        exact primePowQuadSublatsUnram1_case_odd hp hpz1 hz2 hlt hodd
      · simp only [hodd, ↓reduceIte]
        have heven : z.2.natAbs.factorization p % 2 = 0 := by omega
        exact primePowQuadSublatsUnram1_case_even hp ha1 hpz1 hz2 hlt heven

theorem primePowQuadSublats_spec {z : ℤ × ℤ} (hz_cop : Int.gcd z.1 z.2 = 1)
    (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    IsQuadSublatPartition z (p ^ a) (primePowQuadSublats z p a) := by
  unfold primePowQuadSublats
  by_cases hpz1 : (p : ℤ) ∣ z.1
  · simp only [hpz1, ↓reduceIte]
    have hp_ndvd_z2 : ¬ ((p : ℤ) ∣ z.2) := by
      intro hpz2
      have : p ∣ Int.gcd z.1 z.2 :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpz1) (Int.ofNat_dvd_left.mp hpz2)
      rw [hz_cop] at this
      exact hp.not_dvd_one this
    exact isQuadSublatPartition_swap (primePowQuadSublatsUnram1_spec hp hp_ndvd_z2 hz1 a)
  · simp only [hpz1, ↓reduceIte]
    exact primePowQuadSublatsUnram1_spec hp hpz1 hz2 a

/-! ### Section 3: Composite CRT Sublattice Partition & Multiplicative `chiZ` Decomposition -/

/-- Cartesian CRT combination of two cyclic sublattice lists. -/
def combineQuadSublatLists (L₁ L₂ : List (ℕ × (ℤ × ℤ))) : List (ℕ × (ℤ × ℤ)) :=
  L₁.flatMap fun dv₁ => L₂.map fun dv₂ => crtQuadSublat dv₁ dv₂

/-- Inverse-determinant sum `∑_{(d, v) ∈ L} 1 / d` of a sublattice list. -/
def quadSublatListWeight (L : List (ℕ × (ℤ × ℤ))) : ℝ :=
  (L.map fun dv => (1 : ℝ) / (dv.1 : ℝ)).sum

lemma quadSublatListWeight_nonneg (L : List (ℕ × (ℤ × ℤ))) :
    0 ≤ quadSublatListWeight L := by
  unfold quadSublatListWeight
  induction L with
  | nil => simp
  | cons dv rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (by positivity) ih

lemma quadSublatListWeight_swap (L : List (ℕ × (ℤ × ℤ))) :
    quadSublatListWeight (L.map swapQuadSublat) = quadSublatListWeight L := by
  unfold quadSublatListWeight
  rw [List.map_map]
  rfl

lemma quadSublatListWeight_combine (L₁ L₂ : List (ℕ × (ℤ × ℤ))) :
    quadSublatListWeight (combineQuadSublatLists L₁ L₂) =
      quadSublatListWeight L₁ * quadSublatListWeight L₂ := by
  induction L₁ with
  | nil =>
    simp [combineQuadSublatLists, quadSublatListWeight]
  | cons dv₁ rest ih =>
    have hmap :
        quadSublatListWeight (L₂.map fun dv₂ => crtQuadSublat dv₁ dv₂) =
          ((1 : ℝ) / (dv₁.1 : ℝ)) * quadSublatListWeight L₂ := by
      clear ih
      induction L₂ with
      | nil => simp [quadSublatListWeight]
      | cons dv₂ rs ih2 =>
        unfold quadSublatListWeight at ih2 ⊢
        simp only [List.map_cons, List.sum_cons]
        rw [ih2]
        dsimp [crtQuadSublat]
        push_cast; ring
    have happ : ∀ A B : List (ℕ × (ℤ × ℤ)),
        quadSublatListWeight (A ++ B) = quadSublatListWeight A + quadSublatListWeight B := by
      intro A B; unfold quadSublatListWeight; simp
    unfold combineQuadSublatLists
    simp only [List.flatMap_cons]
    rw [happ, hmap]
    change ((1 : ℝ) / (dv₁.1 : ℝ)) * quadSublatListWeight L₂ +
        quadSublatListWeight (combineQuadSublatLists rest L₂) = _
    rw [ih]
    unfold quadSublatListWeight
    simp only [List.map_cons, List.sum_cons]
    ring

lemma isQuadSublatPartition_combine {z : ℤ × ℤ} {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    {L₁ L₂ : List (ℕ × (ℤ × ℤ))}
    (h₁ : IsQuadSublatPartition z m₁ L₁) (h₂ : IsQuadSublatPartition z m₂ L₂) :
    IsQuadSublatPartition z (m₁ * m₂) (combineQuadSublatLists L₁ L₂) := by
  obtain ⟨hnod₁, hlen₁, hsub₁, hcov₁, huniq₁⟩ := h₁
  obtain ⟨hnod₂, hlen₂, hsub₂, hcov₂, huniq₂⟩ := h₂
  have hinj_pair : ∀ dv₁ ∈ L₁, ∀ dv₁' ∈ L₁, ∀ dv₂ ∈ L₂, ∀ dv₂' ∈ L₂,
      crtQuadSublat dv₁ dv₂ = crtQuadSublat dv₁' dv₂' → dv₁ = dv₁' ∧ dv₂ = dv₂' := by
    intro dv₁ hm₁ dv₁' hm₁' dv₂ hm₂ dv₂' hm₂' heq
    have hs₁ := hsub₁ dv₁ hm₁
    have hs₁' := hsub₁ dv₁' hm₁'
    have hs₂ := hsub₂ dv₂ hm₂
    have hs₂' := hsub₂ dv₂' hm₂'
    have hcop_d : Nat.Coprime dv₁.1 dv₂.1 :=
      (hcop.coprime_dvd_left hs₁.2.1).coprime_dvd_right hs₂.2.1
    have hcop_d' : Nat.Coprime dv₁'.1 dv₂'.1 :=
      (hcop.coprime_dvd_left hs₁'.2.1).coprime_dvd_right hs₂'.2.1
    obtain ⟨hgcd_v, hiff⟩ := crtPrimVec_spec hcop_d hs₁.2.2.2.1 hs₂.2.2.2.1
    obtain ⟨_, hiff'⟩ := crtPrimVec_spec hcop_d' hs₁'.2.2.2.1 hs₂'.2.2.2.1
    set v := (crtQuadSublat dv₁ dv₂).2
    have hv_self : (((crtQuadSublat dv₁ dv₂).1 : ℕ) : ℤ) ∣ F1Int v v := by
      have : F1Int v v = 0 := by unfold F1Int; ring
      rw [this]; exact dvd_zero _
    have hv_self' : (((crtQuadSublat dv₁' dv₂').1 : ℕ) : ℤ) ∣
        F1Int (crtQuadSublat dv₁' dv₂').2 v := by
      rw [← heq]; exact hv_self
    obtain ⟨hf₁, hf₂⟩ := (hiff v).mp hv_self
    obtain ⟨hf₁', hf₂'⟩ := (hiff' v).mp hv_self'
    exact ⟨huniq₁ dv₁ hm₁ dv₁' hm₁' v hgcd_v hf₁ hf₁',
      huniq₂ dv₂ hm₂ dv₂' hm₂' v hgcd_v hf₂ hf₂'⟩
  have hnodup_map : ∀ dv₁ ∈ L₁, (L₂.map fun dv₂ => crtQuadSublat dv₁ dv₂).Nodup := by
    intro dv₁ hm₁
    have : ∀ (S : List (ℕ × (ℤ × ℤ))), S.Nodup → (∀ x ∈ S, x ∈ L₂) →
        (S.map fun dv₂ => crtQuadSublat dv₁ dv₂).Nodup := by
      intro S hSn hSsub
      induction S with
      | nil => simp
      | cons a as iha =>
        obtain ⟨ha_not, hasn⟩ := List.nodup_cons.mp hSn
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, iha hasn fun x hx => hSsub x (List.mem_cons_of_mem _ hx)⟩
        rintro ⟨b, hb, heq⟩
        have hba := (hinj_pair dv₁ hm₁ dv₁ hm₁ b (hSsub b (List.mem_cons_of_mem _ hb))
          a (hSsub a List.mem_cons_self) heq).2
        exact ha_not (hba ▸ hb)
    exact this L₂ hnod₂ fun _ h => h
  have hnodup_comb : (combineQuadSublatLists L₁ L₂).Nodup := by
    have : ∀ (S : List (ℕ × (ℤ × ℤ))), S.Nodup → (∀ x ∈ S, x ∈ L₁) →
        (combineQuadSublatLists S L₂).Nodup := by
      intro S hSn hSsub
      induction S with
      | nil => simp [combineQuadSublatLists]
      | cons a as iha =>
        obtain ⟨ha_not, hasn⟩ := List.nodup_cons.mp hSn
        unfold combineQuadSublatLists
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨hnodup_map a (hSsub a List.mem_cons_self),
          iha hasn fun x hx => hSsub x (List.mem_cons_of_mem _ hx), ?_⟩
        intro u hu_left v hv_right huv
        obtain ⟨b₁, hb₁, rfl⟩ := List.mem_map.mp hu_left
        obtain ⟨a', ha'_as, hv_map⟩ := List.mem_flatMap.mp hv_right
        obtain ⟨b₂, hb₂, rfl⟩ := List.mem_map.mp hv_map
        have haa' := (hinj_pair a (hSsub a List.mem_cons_self)
          a' (hSsub a' (List.mem_cons_of_mem _ ha'_as)) b₁ hb₁ b₂ hb₂ huv).1
        exact ha_not (haa' ▸ ha'_as)
    exact this L₁ hnod₁ fun _ h => h
  have hlen_all : ∀ S : List (ℕ × (ℤ × ℤ)),
      (combineQuadSublatLists S L₂).length = S.length * L₂.length := by
    intro S
    induction S with
    | nil => simp [combineQuadSublatLists]
    | cons a as ih =>
      unfold combineQuadSublatLists at ih ⊢
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
      rw [ih]; ring
  have hlen_comb : (combineQuadSublatLists L₁ L₂).length = L₁.length * L₂.length := hlen_all L₁
  have hdiv_mul : (m₁ * m₂).divisors.card = m₁.divisors.card * m₂.divisors.card :=
    hcop.card_divisors_mul
  refine ⟨hnodup_comb, ?_, ?_, ?_, ?_⟩
  · rw [hlen_comb, hdiv_mul, mul_pow]
    exact Nat.mul_le_mul hlen₁ hlen₂
  · intro dv hmem
    unfold combineQuadSublatLists at hmem
    obtain ⟨dv₁, hm₁, hmap⟩ := List.mem_flatMap.mp hmem
    obtain ⟨dv₂, hm₂, rfl⟩ := List.mem_map.mp hmap
    exact isQuadCyclicSublat_crt hcop (hsub₁ dv₁ hm₁) (hsub₂ dv₂ hm₂)
  · intro x hgcd hdvd
    have hd1 : (m₁ : ℤ) ∣ sQuad z x :=
      (Int.ofNat_dvd.mpr (dvd_mul_right m₁ m₂)).trans hdvd
    have hd2 : (m₂ : ℤ) ∣ sQuad z x :=
      (Int.ofNat_dvd.mpr (dvd_mul_left m₂ m₁)).trans hdvd
    obtain ⟨dv₁, hm₁, hf₁⟩ := hcov₁ x hgcd hd1
    obtain ⟨dv₂, hm₂, hf₂⟩ := hcov₂ x hgcd hd2
    have hs₁ := hsub₁ dv₁ hm₁
    have hs₂ := hsub₂ dv₂ hm₂
    have hcop_d : Nat.Coprime dv₁.1 dv₂.1 :=
      (hcop.coprime_dvd_left hs₁.2.1).coprime_dvd_right hs₂.2.1
    obtain ⟨_, hiff⟩ := crtPrimVec_spec hcop_d hs₁.2.2.2.1 hs₂.2.2.2.1
    refine ⟨crtQuadSublat dv₁ dv₂, ?_, (hiff x).mpr ⟨hf₁, hf₂⟩⟩
    unfold combineQuadSublatLists
    exact List.mem_flatMap.mpr ⟨dv₁, hm₁, List.mem_map.mpr ⟨dv₂, hm₂, rfl⟩⟩
  · intro dv hmem dv' hmem' x hgcd hf hf'
    unfold combineQuadSublatLists at hmem hmem'
    obtain ⟨dv₁, hm₁, hmap⟩ := List.mem_flatMap.mp hmem
    obtain ⟨dv₂, hm₂, rfl⟩ := List.mem_map.mp hmap
    obtain ⟨dv₁', hm₁', hmap'⟩ := List.mem_flatMap.mp hmem'
    obtain ⟨dv₂', hm₂', rfl⟩ := List.mem_map.mp hmap'
    have hs₁ := hsub₁ dv₁ hm₁
    have hs₂ := hsub₂ dv₂ hm₂
    have hs₁' := hsub₁ dv₁' hm₁'
    have hs₂' := hsub₂ dv₂' hm₂'
    have hcop_d : Nat.Coprime dv₁.1 dv₂.1 :=
      (hcop.coprime_dvd_left hs₁.2.1).coprime_dvd_right hs₂.2.1
    have hcop_d' : Nat.Coprime dv₁'.1 dv₂'.1 :=
      (hcop.coprime_dvd_left hs₁'.2.1).coprime_dvd_right hs₂'.2.1
    obtain ⟨hf₁, hf₂⟩ := (crtPrimVec_spec hcop_d hs₁.2.2.2.1 hs₂.2.2.2.1).2 x |>.mp hf
    obtain ⟨hf₁', hf₂'⟩ := (crtPrimVec_spec hcop_d' hs₁'.2.2.2.1 hs₂'.2.2.2.1).2 x |>.mp hf'
    rw [huniq₁ dv₁ hm₁ dv₁' hm₁' x hgcd hf₁ hf₁',
        huniq₂ dv₂ hm₂ dv₂' hm₂' x hgcd hf₂ hf₂']

/-- Recursive CRT assembly of `primePowQuadSublats` across a list of primes. -/
def quadSublatsAux (z : ℤ × ℤ) (m : ℕ) : List ℕ → List (ℕ × (ℤ × ℤ))
  | [] => [(1, (1, 0))]
  | p :: ps =>
      combineQuadSublatLists (primePowQuadSublats z p (m.factorization p)) (quadSublatsAux z m ps)

/-- Exact pairwise-disjoint cyclic sublattice partition of `{x | Int.gcd x₁ x₂ = 1 ∧ (m : ℤ) ∣ sQuad z x}`. -/
def quadSublats (z : ℤ × ℤ) (m : ℕ) : List (ℕ × (ℤ × ℤ)) :=
  if m = 0 then [] else quadSublatsAux z m m.primeFactors.toList

/-- Total inverse-determinant weight `W_m(z) = ∑_{(d, v) ∈ quadSublats z m} 1 / d`. -/
def quadSublatWeight (z : ℤ × ℤ) (m : ℕ) : ℝ :=
  quadSublatListWeight (quadSublats z m)

private lemma quadSublatsAux_spec {z : ℤ × ℤ} (hz_cop : Int.gcd z.1 z.2 = 1)
    (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0) (m : ℕ) :
    ∀ (ps : List ℕ), ps.Nodup → (∀ p ∈ ps, p.Prime) →
      IsQuadSublatPartition z ((ps.map fun p => p ^ (m.factorization p)).prod)
        (quadSublatsAux z m ps) ∧
      quadSublatListWeight (quadSublatsAux z m ps) =
        (ps.map fun p => quadSublatListWeight (primePowQuadSublats z p (m.factorization p))).prod := by
  intro ps hnod hpr
  induction ps with
  | nil =>
    simp only [List.map_nil, List.prod_nil, quadSublatsAux]
    refine ⟨⟨List.nodup_singleton _, by simp, ?_, ?_, ?_⟩, ?_⟩
    · intro dv hdv
      rw [List.mem_singleton] at hdv; subst hdv
      refine ⟨le_rfl, dvd_refl 1, fun q hq hqd => absurd hqd hq.not_dvd_one, by simp,
        fun _ _ => one_dvd _⟩
    · intro x _ _
      exact ⟨(1, (1, 0)), List.mem_singleton_self _, one_dvd _⟩
    · intro dv₁ h₁ dv₂ h₂ _ _ _ _
      rw [List.mem_singleton] at h₁ h₂; rw [h₁, h₂]
    · unfold quadSublatListWeight; simp
  | cons p rs ih =>
    obtain ⟨hp_not, hrs_nod⟩ := List.nodup_cons.mp hnod
    have hp_pr : p.Prime := hpr p List.mem_cons_self
    have hrs_pr : ∀ q ∈ rs, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    obtain ⟨hpart_rs, hw_rs⟩ := ih hrs_nod hrs_pr
    have hcop_p_rs : Nat.Coprime (p ^ (m.factorization p))
        ((rs.map fun q => q ^ (m.factorization q)).prod) := by
      clear ih hpart_rs hw_rs hnod hpr hrs_nod
      induction rs with
      | nil => simp
      | cons q qs ihq =>
        have hq_pr : q.Prime := hrs_pr q List.mem_cons_self
        have hp_ne_q : p ≠ q := fun heq => hp_not (heq ▸ List.mem_cons_self)
        have hcop_pq : Nat.Coprime (p ^ (m.factorization p)) (q ^ (m.factorization q)) :=
          Nat.Coprime.pow _ _ ((hp_pr.coprime_iff_not_dvd).mpr fun hdv =>
            hp_ne_q ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hdv))
        simp only [List.map_cons, List.prod_cons]
        exact hcop_pq.mul_right (ihq (fun h => hp_not (List.mem_cons_of_mem _ h))
          (fun r hr => hrs_pr r (List.mem_cons_of_mem _ hr)))
    simp only [List.map_cons, List.prod_cons, quadSublatsAux]
    refine ⟨isQuadSublatPartition_combine hcop_p_rs
      (primePowQuadSublats_spec hz_cop hz1 hz2 hp_pr (m.factorization p)) hpart_rs, ?_⟩
    rw [quadSublatListWeight_combine, hw_rs]

/-- **Master Exact Partition Theorem for `quadSublats`**:
For any primitive `z` with `z.1 ≠ 0, z.2 ≠ 0` and any `m ≥ 1`, `quadSublats z m` is an exact
pairwise-disjoint cyclic linear sublattice partition of `{x | Int.gcd x₁ x₂ = 1 ∧ (m : ℤ) ∣ sQuad z x}`
with length `≤ (τ(m))²` and `quadSublatWeight z m = ∏_{p ∈ m.primeFactors} W_{p^{v_p(m)}}(z)`. -/
theorem quadSublats_spec {z : ℤ × ℤ} (hz_cop : Int.gcd z.1 z.2 = 1)
    (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    IsQuadSublatPartition z m (quadSublats z m) ∧
    quadSublatWeight z m =
      ∏ p ∈ m.primeFactors,
        quadSublatListWeight (primePowQuadSublats z p (m.factorization p)) := by
  have hm0 : m ≠ 0 := by omega
  unfold quadSublatWeight quadSublats
  simp only [hm0, ↓reduceIte]
  obtain ⟨hpart, hw⟩ := quadSublatsAux_spec hz_cop hz1 hz2 m m.primeFactors.toList
    (Finset.nodup_toList _) (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp))
  have hprod_m : (m.primeFactors.toList.map fun p => p ^ (m.factorization p)).prod = m := by
    rw [Finset.prod_map_toList m.primeFactors]
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm0
  have hw_eq :
      (m.primeFactors.toList.map fun p =>
        quadSublatListWeight (primePowQuadSublats z p (m.factorization p))).prod =
      ∏ p ∈ m.primeFactors,
        quadSublatListWeight (primePowQuadSublats z p (m.factorization p)) := by
    rw [Finset.prod_map_toList m.primeFactors]
  rw [hprod_m] at hpart
  exact ⟨hpart, hw.trans hw_eq⟩

/-- Finset-sum partition identity for `quadSublats z m` on any `S : Finset (ℤ × ℤ)` consisting of
primitive integer pairs (`∀ x ∈ S, Int.gcd x.1 x.2 = 1`). -/
theorem sum_filter_dvd_sQuad_eq_sum_quadSublats {z : ℤ × ℤ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) {S : Finset (ℤ × ℤ)} (hprim : ∀ x ∈ S, Int.gcd x.1 x.2 = 1)
    (f : (ℤ × ℤ) → ℝ) :
    (∑ x ∈ S.filter (fun x => (m : ℤ) ∣ sQuad z x), f x) =
      ((quadSublats z m).map fun dv =>
        ∑ x ∈ S.filter (fun x => (dv.1 : ℤ) ∣ F1Int dv.2 x), f x).sum := by
  obtain ⟨⟨hnodup, _, hsub, hcov, huniq⟩, _⟩ := quadSublats_spec hz_cop hz1 hz2 hm
  let F : Finset (ℕ × (ℤ × ℤ)) := (quadSublats z m).toFinset
  have hbiU :
      S.filter (fun x => (m : ℤ) ∣ sQuad z x) =
        F.biUnion (fun dv => S.filter (fun x => (dv.1 : ℤ) ∣ F1Int dv.2 x)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset, F]
    constructor
    · rintro ⟨hxS, hdvd⟩
      obtain ⟨dv, hdv, hf1⟩ := hcov x (hprim x hxS) hdvd
      exact ⟨dv, hdv, hxS, hf1⟩
    · rintro ⟨dv, hdv, hxS, hf1⟩
      exact ⟨hxS, (hsub dv hdv).2.2.2.2 x hf1⟩
  have hdisj : Set.PairwiseDisjoint (F : Set (ℕ × (ℤ × ℤ)))
      (fun dv => S.filter (fun x => (dv.1 : ℤ) ∣ F1Int dv.2 x)) := by
    intro dv₁ h₁ dv₂ h₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨hxS, hf₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨_, hf₂⟩ := Finset.mem_filter.mp hx₂
    exact hne (huniq dv₁ (List.mem_toFinset.mp h₁) dv₂ (List.mem_toFinset.mp h₂)
      x (hprim x hxS) hf₁ hf₂)
  rw [hbiU, Finset.sum_biUnion hdisj]
  dsimp [F]
  rw [List.sum_toFinset _ hnodup]

lemma quadSublatWeight_nonneg (z : ℤ × ℤ) (m : ℕ) : 0 ≤ quadSublatWeight z m :=
  quadSublatListWeight_nonneg _

lemma quadSublatWeight_one (z : ℤ × ℤ) : quadSublatWeight z 1 = 1 := by
  unfold quadSublatWeight quadSublats
  simp [quadSublatsAux, quadSublatListWeight]

lemma quadSublatWeight_mul_of_coprime {z : ℤ × ℤ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hcop : Nat.Coprime m₁ m₂) :
    quadSublatWeight z (m₁ * m₂) = quadSublatWeight z m₁ * quadSublatWeight z m₂ := by
  have hm₁0 : m₁ ≠ 0 := by omega
  have hm₂0 : m₂ ≠ 0 := by omega
  rw [(quadSublats_spec hz_cop hz1 hz2 (Nat.mul_pos hm₁ hm₂)).2,
      (quadSublats_spec hz_cop hz1 hz2 hm₁).2,
      (quadSublats_spec hz_cop hz1 hz2 hm₂).2]
  rw [hcop.primeFactors_mul]
  have hdisj : Disjoint m₁.primeFactors m₂.primeFactors := hcop.disjoint_primeFactors
  rw [Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot2 : ¬ (p ∣ m₂) := fun hdv =>
      Finset.disjoint_left.mp hdisj hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdv, hm₂0⟩)
    rw [Nat.factorization_mul hm₁0 hm₂0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot1 : ¬ (p ∣ m₁) := fun hdv =>
      Finset.disjoint_right.mp hdisj hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdv, hm₁0⟩)
    rw [Nat.factorization_mul hm₁0 hm₂0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot1, zero_add]

/-! ### Section 4: Prime-Modulus `chiZ` Identity & Squarefree–Squarefull Factorization -/

private lemma card_zmodSqrts_prime_eq {c : ℤ} {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ ((p : ℤ) ∣ c)) :
    ((zmodSqrts c p).card : ℤ) = 1 + chiZ c p := by
  have hp0 : p ≠ 0 := hp.ne_zero
  let _ : Fact p.Prime := ⟨hp⟩
  have hc_ne0_zmod : (c : ZMod p) ≠ 0 := fun h0 =>
    hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
  by_cases hp2 : p = 2
  · subst hp2
    have hchi0 : chiZ c 2 = 0 := by
      unfold chiZ
      have hnc : ¬ Nat.Coprime 2 (2 * c.natAbs) := fun hc => by
        have : 2 ∣ Nat.gcd 2 (2 * c.natAbs) := Nat.dvd_gcd (dvd_refl 2) (dvd_mul_right 2 _)
        rw [hc.gcd_eq_one] at this; omega
      simp [hnc]
    rw [hchi0, add_zero]
    have hc1 : (c : ZMod 2) = 1 := by
      have hv : (c : ZMod 2).val < 2 := ZMod.val_lt (c : ZMod 2)
      have hne0 : (c : ZMod 2).val ≠ 0 := fun hv0 =>
        hc_ne0_zmod (by rw [← ZMod.natCast_zmod_val (c : ZMod 2), hv0, Nat.cast_zero])
      have hv1 : (c : ZMod 2).val = 1 := by omega
      rw [← ZMod.natCast_zmod_val (c : ZMod 2), hv1, Nat.cast_one]
    unfold zmodSqrts
    simp only [OfNat.ofNat_ne_zero, ↓reduceDIte, hc1]
    have hset : ((Finset.univ : Finset (ZMod 2)).filter fun t : ZMod 2 => t ^ 2 = 1) = {1} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hsq
        by_contra hne1
        have hv : t.val < 2 := ZMod.val_lt t
        have hne_v1 : t.val ≠ 1 := fun hv1 =>
          hne1 (by rw [← ZMod.natCast_zmod_val t, hv1, Nat.cast_one])
        have hv0 : t.val = 0 := by omega
        have ht0 : t = 0 := by rw [← ZMod.natCast_zmod_val t, hv0, Nat.cast_zero]
        rw [ht0] at hsq
        norm_num at hsq
      · rintro rfl; norm_num
    rw [hset, Finset.card_singleton]; rfl
  · have hcop_p2 : Nat.Coprime p 2 :=
      hp.coprime_iff_not_dvd.mpr fun hdv =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdv)
    have hcop_pc : Nat.Coprime p c.natAbs :=
      hp.coprime_iff_not_dvd.mpr fun hdv => hndvd (Int.ofNat_dvd_left.mpr hdv)
    have hcop_all : Nat.Coprime p (2 * c.natAbs) := hcop_p2.mul_right hcop_pc
    rw [chiZ_of_coprime hcop_all]
    rcases jacobiSym.eq_one_or_neg_one hcop_pc.symm with hpos1 | hneg1
    · rw [hpos1]
      have hleg : legendreSym p c = 1 := by
        rw [jacobiSym.legendreSym.to_jacobiSym p c]; exact hpos1
      obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff p hc_ne0_zmod).mp hleg
      have hr_sq : r ^ 2 = (c : ZMod p) := by rw [sq, ← hr]
      have hr_ne_neg : r ≠ -r := by
        intro heq
        have h2r : (2 : ZMod p) * r = 0 := by
          calc (2 : ZMod p) * r = r + r := two_mul r
            _ = r + (-r) := by nth_rw 2 [heq]
            _ = 0 := add_neg_cancel r
        rcases mul_eq_zero.mp h2r with h20 | hr0
        · have h2z : ((2 : ℤ) : ZMod p) = 0 := by exact_mod_cast h20
          have hpd2 : p ∣ 2 := Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h2z)
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpd2)
        · rw [hr0, zero_pow (by norm_num)] at hr_sq
          exact hc_ne0_zmod hr_sq.symm
      unfold zmodSqrts
      simp only [hp0, ↓reduceDIte]
      have hset : ((Finset.univ : Finset (ZMod p)).filter fun t : ZMod p =>
          t ^ 2 = (c : ZMod p)) = {r, -r} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro htsq
          have hmul : (t - r) * (t + r) = 0 := by
            calc (t - r) * (t + r) = t ^ 2 - r ^ 2 := by ring
              _ = 0 := by rw [htsq, hr_sq, sub_self]
          rcases mul_eq_zero.mp hmul with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
        · rintro (rfl | rfl)
          · exact hr_sq
          · rw [neg_sq]; exact hr_sq
      rw [hset, Finset.card_pair hr_ne_neg]
      norm_num
    · rw [hneg1]
      have hleg : legendreSym p c = -1 := by
        rw [jacobiSym.legendreSym.to_jacobiSym p c]; exact hneg1
      have hnsq : ¬ IsSquare (c : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hleg
      unfold zmodSqrts
      simp only [hp0, ↓reduceDIte]
      have hemp : ((Finset.univ : Finset (ZMod p)).filter fun t : ZMod p =>
          t ^ 2 = (c : ZMod p)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t _ htsq
        exact hnsq ⟨t, by rw [← sq, htsq]⟩
      rw [hemp, Finset.card_empty]
      norm_num

/-- **Exact Prime-Modulus Weight Identity**:
For **every** prime `p` (including `p = 2` and primes dividing `z.1 * z.2`) and every primitive
`z` (`z.1 ≠ 0`, `z.2 ≠ 0`), `quadSublatWeight z p = (1 + chiZ (z.1 * z.2) p) / p`. -/
theorem quadSublatWeight_prime {z : ℤ × ℤ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    {p : ℕ} (hp : p.Prime) :
    quadSublatWeight z p = (1 + (chiZ (z.1 * z.2) p : ℝ)) / (p : ℝ) := by
  have hw_unram : ∀ (w : ℤ × ℤ), ¬ ((p : ℤ) ∣ w.1) → w.2 ≠ 0 →
      quadSublatListWeight (primePowQuadSublatsUnram1 w p 1) =
        (1 + (chiZ (w.1 * w.2) p : ℝ)) / (p : ℝ) := by
    intro w hpw1 hw2
    unfold primePowQuadSublatsUnram1
    dsimp only
    generalize hkf : w.2.natAbs.factorization p = kf
    simp only [one_ne_zero, ↓reduceIte]
    by_cases hle : 1 ≤ kf
    · simp only [hle, ↓reduceIte]
      have hpw2 : p ∣ w.2.natAbs :=
        pow_one p ▸ (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hw2)).mpr
          (hkf ▸ hle)
      have hchi0 : chiZ (w.1 * w.2) p = 0 := by
        unfold chiZ
        have hnc : ¬ Nat.Coprime p (2 * (w.1 * w.2).natAbs) := fun hc => by
          have hdv : p ∣ 2 * (w.1 * w.2).natAbs := by
            rw [Int.natAbs_mul]
            exact hpw2.trans ⟨2 * w.1.natAbs, by ring⟩
          have : p ∣ Nat.gcd p (2 * (w.1 * w.2).natAbs) := Nat.dvd_gcd (dvd_refl p) hdv
          rw [hc.gcd_eq_one] at this
          exact hp.not_dvd_one this
        simp [hnc]
      rw [hchi0]
      unfold quadSublatListWeight
      simp
    · obtain rfl : kf = 0 := by omega
      simp only [hle, ↓reduceIte, Nat.zero_mod, zero_ne_one, Nat.zero_div, mul_zero,
        tsub_zero, pow_zero, Nat.cast_one, Int.ediv_one, zero_add, pow_one]
      have hpw2_not : ¬ ((p : ℤ) ∣ w.2) := fun hdv => by
        have := Nat.Prime.factorization_pos_of_dvd hp (Int.natAbs_ne_zero.mpr hw2)
          (Int.ofNat_dvd_left.mp hdv)
        omega
      have hp_ndvd_prod : ¬ ((p : ℤ) ∣ w.1 * w.2) := fun hdv => by
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdv with h1 | h2
        · exact hpw1 h1
        · exact hpw2_not h2
      have hsum_const : ∀ {α : Type} (S : List α) (f : α → ℤ × ℤ),
          quadSublatListWeight (S.map fun t => (p, f t)) =
            (S.length : ℝ) / (p : ℝ) := by
        intro α S f
        induction S with
        | nil => simp [quadSublatListWeight]
        | cons a as ih =>
          unfold quadSublatListWeight at ih ⊢
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [ih]; ring
      rw [hsum_const, Finset.length_toList]
      have hp1_eq : p ^ (1 - 2 * (0 / 2)) = p := by simp
      rw [hp1_eq]
      have hcard_z := card_zmodSqrts_prime_eq hp hp_ndvd_prod
      have hcard_r : ((zmodSqrts (w.1 * w.2) p).card : ℝ) =
          1 + (chiZ (w.1 * w.2) p : ℝ) := by exact_mod_cast hcard_z
      rw [hcard_r]
  rw [(quadSublats_spec hz_cop hz1 hz2 hp.one_le).2, hp.primeFactors,
      Finset.prod_singleton, hp.factorization_self]
  unfold primePowQuadSublats
  by_cases hpz1 : (p : ℤ) ∣ z.1
  · simp only [hpz1, ↓reduceIte, quadSublatListWeight_swap]
    have hp_ndvd_z2 : ¬ ((p : ℤ) ∣ z.2) := fun hpz2 => by
      have : p ∣ Int.gcd z.1 z.2 :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpz1) (Int.ofNat_dvd_left.mp hpz2)
      rw [hz_cop] at this
      exact hp.not_dvd_one this
    rw [hw_unram (z.2, z.1) hp_ndvd_z2 hz1, mul_comm z.2 z.1]
  · simp only [hpz1, ↓reduceIte]
    exact hw_unram z hpz1 hz2

/-- Unitary squarefree part `∏_{p ‖ m} p` of `m` (`1` when `m = 0`). -/
def sqfreeUnitary (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p = 1), p

/-- Squarefull cofactor `∏_{p^a ‖ m, a ≥ 2} p^a` of `m` (`1` when `m = 0`). -/
def sqfullPart (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => 2 ≤ m.factorization p), p ^ (m.factorization p)

lemma sqfreeUnitary_sqfullPart_props {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ sqfreeUnitary m ∧
    1 ≤ sqfullPart m ∧
    sqfreeUnitary m * sqfullPart m = m ∧
    Nat.Coprime (sqfreeUnitary m) (sqfullPart m) ∧
    Squarefree (sqfreeUnitary m) ∧
    (∀ p ∈ (sqfullPart m).primeFactors, 2 ≤ (sqfullPart m).factorization p) := by
  have hm0 : m ≠ 0 := by omega
  let P₁ := m.primeFactors.filter (fun p => m.factorization p = 1)
  let P₂ := m.primeFactors.filter (fun p => 2 ≤ m.factorization p)
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hunion : P₁ ∪ P₂ = m.primeFactors := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, P₁, P₂]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hpos : 1 ≤ m.factorization p :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm0
          (Nat.dvd_of_mem_primeFactors hp)
      by_cases h1 : m.factorization p = 1
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, by omega⟩
  have hpos1 : 1 ≤ sqfreeUnitary m :=
    Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
  have hpos2 : 1 ≤ sqfullPart m :=
    Finset.one_le_prod fun p hp =>
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hmul : sqfreeUnitary m * sqfullPart m = m := by
    have h1 : sqfreeUnitary m = ∏ p ∈ P₁, p ^ (m.factorization p) := by
      unfold sqfreeUnitary
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2, pow_one]
    have h2 : sqfullPart m = ∏ p ∈ P₂, p ^ (m.factorization p) := rfl
    rw [h1, h2, ← Finset.prod_union hdisj, hunion]
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm0
  have hcop : Nat.Coprime (sqfreeUnitary m) (sqfullPart m) := by
    unfold sqfreeUnitary sqfullPart
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hne : p ≠ q := fun heq => Finset.disjoint_left.mp hdisj hp (heq ▸ hq)
    exact ((hp_pr.coprime_iff_not_dvd).mpr fun hdv =>
      hne ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hdv)).pow_right _
  have hsqfree : Squarefree (sqfreeUnitary m) := by
    unfold sqfreeUnitary
    have : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
      intro S hSpr
      induction S using Finset.cons_induction with
      | empty => simp [Squarefree]
      | cons p s hps ih =>
        rw [Finset.prod_cons]
        have hp_pr := hSpr p (Finset.mem_cons_self p s)
        have hs_pr : ∀ q ∈ s, q.Prime := fun q hq => hSpr q (Finset.mem_cons_of_mem hq)
        have hcop_ps : Nat.Coprime p (∏ q ∈ s, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (hp_pr.coprime_iff_not_dvd).mpr fun hdv =>
              hps (((Nat.prime_dvd_prime_iff_eq hp_pr (hs_pr q hq)).mp hdv) ▸ hq)
        exact (Nat.squarefree_mul hcop_ps).mpr ⟨hp_pr.squarefree, ih hs_pr⟩
    exact this P₁ fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hsqfull : ∀ p ∈ (sqfullPart m).primeFactors, 2 ≤ (sqfullPart m).factorization p := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_m : p ∣ m :=
      (Nat.dvd_of_mem_primeFactors hp).trans
        ⟨sqfreeUnitary m, ((mul_comm (sqfullPart m) (sqfreeUnitary m)).trans hmul).symm⟩
    have hp_not1 : ¬ (p ∣ sqfreeUnitary m) := fun hdv1 => by
      have : p ∣ Nat.gcd (sqfreeUnitary m) (sqfullPart m) :=
        Nat.dvd_gcd hdv1 (Nat.dvd_of_mem_primeFactors hp)
      rw [hcop.gcd_eq_one] at this
      exact hp_pr.not_dvd_one this
    have hfac_mul := Nat.factorization_mul (by omega : sqfreeUnitary m ≠ 0)
      (by omega : sqfullPart m ≠ 0)
    have hfac_eq : m.factorization p = (sqfullPart m).factorization p := by
      calc m.factorization p = (sqfreeUnitary m * sqfullPart m).factorization p := by rw [hmul]
        _ = (sqfreeUnitary m).factorization p + (sqfullPart m).factorization p := by
              rw [hfac_mul, Finsupp.add_apply]
        _ = (sqfullPart m).factorization p := by
              rw [Nat.factorization_eq_zero_of_not_dvd hp_not1, zero_add]
    have hp_m : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd_m, hm0⟩
    have hp_pos2 : 1 ≤ (sqfullPart m).factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp_pr (by omega) (Nat.dvd_of_mem_primeFactors hp)
    by_contra hlt2
    have heq1 : m.factorization p = 1 := by omega
    have hp_in1 : p ∈ P₁ := Finset.mem_filter.mpr ⟨hp_m, heq1⟩
    exact hp_not1 (Finset.dvd_prod_of_mem _ hp_in1)
  exact ⟨hpos1, hpos2, hmul, hcop, hsqfree, hsqfull⟩

/-- **Exact Squarefree–Squarefull `chiZ` Character Decomposition of `quadSublatWeight`**:
For every primitive `z` (`z.1 ≠ 0`, `z.2 ≠ 0`) and every `m ≥ 1`,
`quadSublatWeight z m = quadSublatWeight z (sqfullPart m) * (1 / sqfreeUnitary m) * ∑_{u ∣ sqfreeUnitary m} chiZ (z.1 * z.2) u`. -/
theorem quadSublatWeight_eq_sqfull_mul_sum_chiZ {z : ℤ × ℤ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    quadSublatWeight z m =
      quadSublatWeight z (sqfullPart m) * ((1 : ℝ) / (sqfreeUnitary m : ℝ)) *
        ∑ u ∈ (sqfreeUnitary m).divisors, (chiZ (z.1 * z.2) u : ℝ) := by
  obtain ⟨hpos1, hpos2, hmul, hcop, _, _⟩ := sqfreeUnitary_sqfullPart_props hm
  conv_lhs => rw [← hmul]
  rw [quadSublatWeight_mul_of_coprime hz_cop hz1 hz2 hpos1 hpos2 hcop,
      mul_comm (quadSublatWeight z (sqfreeUnitary m)), mul_assoc]
  congr 1
  unfold sqfreeUnitary
  let P₁ := m.primeFactors.filter (fun p => m.factorization p = 1)
  have hSpr : ∀ p ∈ P₁, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hind : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      quadSublatWeight z (∏ p ∈ S, p) =
        ((1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) *
          ∑ u ∈ (∏ p ∈ S, p).divisors, (chiZ (z.1 * z.2) u : ℝ) := by
    intro S hpr
    induction S using Finset.cons_induction with
    | empty =>
      simp [quadSublatWeight_one]
    | cons p s hps ih =>
      have hp_pr := hpr p (Finset.mem_cons_self p s)
      have hs_pr : ∀ q ∈ s, q.Prime := fun q hq => hpr q (Finset.mem_cons_of_mem hq)
      have hs_pos : 1 ≤ ∏ q ∈ s, q := Finset.one_le_prod fun q hq => (hs_pr q hq).one_le
      have hcop_ps : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (hp_pr.coprime_iff_not_dvd).mpr fun hdv =>
            hps (((Nat.prime_dvd_prime_iff_eq hp_pr (hs_pr q hq)).mp hdv) ▸ hq)
      have hdiv_conv :
          (∑ u ∈ (p * ∏ q ∈ s, q).divisors, (chiZ (z.1 * z.2) u : ℝ)) =
            (1 + (chiZ (z.1 * z.2) p : ℝ)) *
              ∑ v ∈ (∏ q ∈ s, q).divisors, (chiZ (z.1 * z.2) v : ℝ) := by
        have hp_div : (∑ d ∈ p.divisors, (chiZ (z.1 * z.2) d : ℝ)) =
            1 + (chiZ (z.1 * z.2) p : ℝ) := by
          rw [hp_pr.divisors, Finset.sum_pair hp_pr.ne_one.symm, chiZ_one, Int.cast_one]
        rw [← hp_div, Finset.sum_mul_sum, ← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun uv _ => uv.1 * uv.2) ?_ ?_ ?_ ?_
        · intro ⟨d₁, d₂⟩ huv
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp huv
          exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.mem_divisors.mp h1).1
            (Nat.mem_divisors.mp h2).1, mul_ne_zero hp_pr.ne_zero (by omega)⟩
        · intro ⟨d₁, d₂⟩ h1 ⟨e₁, e₂⟩ h2 heq
          dsimp only at heq
          obtain ⟨hd1, hd2⟩ := Finset.mem_product.mp h1
          obtain ⟨he1, he2⟩ := Finset.mem_product.mp h2
          have h1_eq : d₁ = e₁ := by
            apply Nat.dvd_antisymm
            · exact (hcop_ps.coprime_dvd_left (Nat.mem_divisors.mp hd1).1).coprime_dvd_right
                (Nat.mem_divisors.mp he2).1 |>.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right d₁ d₂)
            · exact (hcop_ps.coprime_dvd_left (Nat.mem_divisors.mp he1).1).coprime_dvd_right
                (Nat.mem_divisors.mp hd2).1 |>.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right e₁ e₂)
          subst h1_eq
          have hd1_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd1
          exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hd1_pos heq)
        · intro u hu
          obtain ⟨hud, _⟩ := Nat.mem_divisors.mp hu
          let d₁ := Nat.gcd u p
          let d₂ := Nat.gcd u (∏ q ∈ s, q)
          have hcop_d : Nat.Coprime d₁ d₂ :=
            (hcop_ps.coprime_dvd_left (Nat.gcd_dvd_right u p)).coprime_dvd_right
              (Nat.gcd_dvd_right u _)
          have hmul_dvd : d₁ * d₂ ∣ u :=
            hcop_d.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
          have hu_dvd_mul : u ∣ d₁ * d₂ := by
            have h3 : u ∣ Nat.gcd (u * ∏ q ∈ s, q) (p * ∏ q ∈ s, q) :=
              Nat.dvd_gcd (dvd_mul_right u _) hud
            rw [Nat.gcd_mul_right] at h3
            have h5 : u ∣ Nat.gcd (d₁ * u) (d₁ * ∏ q ∈ s, q) :=
              Nat.dvd_gcd (dvd_mul_left u d₁) h3
            rwa [Nat.gcd_mul_left] at h5
          exact ⟨(d₁, d₂), Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right u p, hp_pr.ne_zero⟩,
             Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right u _, by omega⟩⟩,
            Nat.dvd_antisymm hmul_dvd hu_dvd_mul⟩
        · intro ⟨d₁, d₂⟩ _
          exact ((Int.cast_mul _ _).symm.trans (congrArg Int.cast (chiZ_mul _ d₁ d₂).symm))
      rw [Finset.prod_cons,
          quadSublatWeight_mul_of_coprime hz_cop hz1 hz2 hp_pr.one_le hs_pos hcop_ps,
          quadSublatWeight_prime hz_cop hz1 hz2 hp_pr, ih hs_pr, hdiv_conv]
      push_cast; ring
  exact hind P₁ hSpr

/-! ### Section 5: Pure-`ℕ` Mod-`m₂` Double-Counting Expectation & Squarefull Tail Bound -/

/-- Canonical residue in `{0, ..., Q - 1}` of `x : ℤ` for `Q ≥ 1`. -/
def intModNat (Q : ℕ) (x : ℤ) : ℕ :=
  (x % (Q : ℤ)).toNat

lemma intModNat_lt {Q : ℕ} (hQ : 1 ≤ Q) (x : ℤ) : intModNat Q x < Q := by
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  have hnn : 0 ≤ x % (Q : ℤ) := Int.emod_nonneg x hQ_pos.ne'
  have hlt : x % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos x hQ_pos
  unfold intModNat
  have hcast : (((x % (Q : ℤ)).toNat : ℕ) : ℤ) = x % (Q : ℤ) := Int.toNat_of_nonneg hnn
  exact_mod_cast (hcast.trans_lt hlt)

lemma dvd_sub_intModNat {Q : ℕ} (hQ : 1 ≤ Q) (x : ℤ) :
    (Q : ℤ) ∣ (x - (intModNat Q x : ℤ)) := by
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  unfold intModNat
  rw [Int.toNat_of_nonneg (Int.emod_nonneg x hQ_pos.ne')]
  exact Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod x (Q : ℤ)).symm)

lemma intModNat_eq_of_dvd_sub {Q : ℕ} (hQ : 1 ≤ Q) {x y : ℤ}
    (hdvd : (Q : ℤ) ∣ (x - y)) : intModNat Q x = intModNat Q y := by
  have _ : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  have hmod : x % (Q : ℤ) = y % (Q : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  unfold intModNat
  rw [hmod]

lemma intModNat_natCast_of_lt {Q n : ℕ} (hlt : n < Q) :
    intModNat Q (n : ℤ) = n := by
  unfold intModNat
  have hmod : (n : ℤ) % (Q : ℤ) = (n : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg n) (by exact_mod_cast hlt)
  rw [hmod, Int.toNat_natCast]

lemma intModNat_dvd_trans {d Q : ℕ} (hd : 1 ≤ d) (hQ : 1 ≤ Q) (hdvd : d ∣ Q) (x : ℤ) :
    intModNat d (intModNat Q x : ℤ) = intModNat d x := by
  refine intModNat_eq_of_dvd_sub hd ?_
  have h1 : (d : ℤ) ∣ (Q : ℤ) := Int.ofNat_dvd.mpr hdvd
  have h2 : (d : ℤ) ∣ (x - (intModNat Q x : ℤ)) := h1.trans (dvd_sub_intModNat hQ x)
  have := dvd_neg.mpr h2
  simpa using this

/-- Local primitivity at prime `p` on `ℕ × ℕ`: not both coordinates divisible by `p`. -/
def isPPPrimNat (p : ℕ) (u : ℕ × ℕ) : Prop :=
  ¬ (p ∣ u.1 ∧ p ∣ u.2)

private lemma exists_pp_prim_lift_nat_unram1 {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {u₀ : ℕ × ℕ} (h1 : ¬ (p ∣ u₀.1)) :
    ∃ u : ℤ × ℤ, Int.gcd u.1 u.2 = 1 ∧ u.1 ≠ 0 ∧ u.2 ≠ 0 ∧
      ((p ^ a : ℕ) : ℤ) ∣ (u.1 - (u₀.1 : ℤ)) ∧ ((p ^ a : ℕ) : ℤ) ∣ (u.2 - (u₀.2 : ℤ)) := by
  set Q : ℕ := p ^ a
  have hQ_ge2 : 2 ≤ Q :=
    calc 2 ≤ p ^ 1 := by simpa using hp.two_le
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
  have hQz_ge2 : (2 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ_ge2
  set u₁ : ℤ := (u₀.1 : ℤ) + (Q : ℤ)
  have hu₁_ge2 : 2 ≤ u₁ := by
    have : (0 : ℤ) ≤ (u₀.1 : ℤ) := Nat.cast_nonneg _
    linarith
  have hp_ndvd_u₁ : ¬ ((p : ℤ) ∣ u₁) := by
    intro hdv
    have hpQ : (p : ℤ) ∣ (Q : ℤ) := by
      dsimp [Q]; exact_mod_cast dvd_pow_self p (by omega : a ≠ 0)
    have hpu0 : (p : ℤ) ∣ (u₀.1 : ℤ) := by
      have := dvd_sub hdv hpQ; dsimp [u₁] at this; simpa using this
    exact h1 (Int.ofNat_dvd.mp hpu0)
  have hcop_Qu₁ : Nat.Coprime Q u₁.natAbs := by
    dsimp [Q]
    exact (hp.coprime_iff_not_dvd.mpr fun hdv => hp_ndvd_u₁ (Int.ofNat_dvd_left.mpr hdv)).pow_left a
  have hgcd_Qu₁ : Int.gcd (Q : ℤ) u₁ = 1 := by
    rw [Int.gcd, Int.natAbs_natCast]; exact hcop_Qu₁
  let A : ℤ := Int.gcdA (Q : ℤ) u₁
  let B : ℤ := Int.gcdB (Q : ℤ) u₁
  have hbez : (Q : ℤ) * A + u₁ * B = 1 := by
    have h := Int.gcd_eq_gcd_ab (Q : ℤ) u₁
    rw [hgcd_Qu₁, Nat.cast_one] at h
    exact h.symm
  let δ : ℤ := 1 - (u₀.2 : ℤ)
  let M : ℤ := |δ| * |A| + 1
  let k : ℤ := δ * A + M * u₁
  have hk_pos : 1 ≤ k := by
    have hle_abs : -( |δ| * |A| ) ≤ δ * A := by
      rw [← abs_mul]; exact neg_abs_le (δ * A)
    have hM_ge1 : 1 ≤ M := by
      have : 0 ≤ |δ| * |A| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      dsimp [M]; linarith
    have hMu₁ : |δ| * |A| + 1 ≤ M * u₁ := by
      calc |δ| * |A| + 1 = M * 1 := by dsimp [M]; ring
        _ ≤ M * u₁ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    dsimp [k]; linarith
  set u₂ : ℤ := (u₀.2 : ℤ) + k * (Q : ℤ)
  have hu₂_ge2 : 2 ≤ u₂ := by
    have : (0 : ℤ) ≤ (u₀.2 : ℤ) := Nat.cast_nonneg _
    have h2 : 2 ≤ k * (Q : ℤ) := by nlinarith
    linarith
  have hu₂_mod_u₁ : u₂ - u₁ * (M * (Q : ℤ) - δ * B) = 1 := by
    calc u₂ - u₁ * (M * (Q : ℤ) - δ * B)
        = (u₀.2 : ℤ) + δ * ((Q : ℤ) * A + u₁ * B) := by dsimp [u₂, k]; ring
      _ = (u₀.2 : ℤ) + δ * 1 := by rw [hbez]
      _ = 1 := by dsimp [δ]; ring
  have hgcd12 : Int.gcd u₁ u₂ = 1 := by
    refine Nat.eq_one_of_dvd_one ?_
    have hd1 : ((Int.gcd u₁ u₂ : ℕ) : ℤ) ∣ u₁ := Int.gcd_dvd_left u₁ u₂
    have hd2 : ((Int.gcd u₁ u₂ : ℕ) : ℤ) ∣ u₂ := Int.gcd_dvd_right u₁ u₂
    have hd_one : ((Int.gcd u₁ u₂ : ℕ) : ℤ) ∣ 1 := by
      rw [← hu₂_mod_u₁]
      exact dvd_sub hd2 (dvd_mul_of_dvd_left hd1 _)
    exact Int.ofNat_dvd.mp hd_one
  refine ⟨(u₁, u₂), hgcd12, by linarith, by linarith, ?_, ?_⟩
  · exact ⟨1, by dsimp [u₁]; ring⟩
  · exact ⟨k, by dsimp [u₂]; ring⟩

lemma exists_pp_prim_lift_nat {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {u₀ : ℕ × ℕ} (hprim : isPPPrimNat p u₀) :
    ∃ u : ℤ × ℤ, Int.gcd u.1 u.2 = 1 ∧ u.1 ≠ 0 ∧ u.2 ≠ 0 ∧
      ((p ^ a : ℕ) : ℤ) ∣ (u.1 - (u₀.1 : ℤ)) ∧ ((p ^ a : ℕ) : ℤ) ∣ (u.2 - (u₀.2 : ℤ)) := by
  by_cases h1 : p ∣ u₀.1
  · have h2 : ¬ (p ∣ u₀.2) := fun h2' => hprim ⟨h1, h2'⟩
    obtain ⟨w, hgw, hw1, hw2, hc1, hc2⟩ :=
      exists_pp_prim_lift_nat_unram1 hp ha (u₀ := (u₀.2, u₀.1)) h2
    exact ⟨(w.2, w.1), by rw [Int.gcd_comm]; exact hgw, hw2, hw1, hc2, hc1⟩
  · exact exists_pp_prim_lift_nat_unram1 hp ha h1

private lemma card_range_dvd_prime {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ((Finset.range (p ^ a)).filter (fun x => p ∣ x)).card = p ^ (a - 1) := by
  have hmul_pow : p * p ^ (a - 1) = p ^ a := by
    conv_rhs => rw [← Nat.sub_add_cancel ha, pow_succ']
  rw [← Finset.card_range (p ^ (a - 1))]
  symm
  refine Finset.card_bij (fun j _ => p * j) ?_ ?_ ?_
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right p j⟩
    rw [← hmul_pow]
    exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hp.pos
  · intro j₁ _ j₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hp.pos heq
  · intro x hx
    obtain ⟨hxr, q, rfl⟩ := Finset.mem_filter.mp hx
    have hq_lt : q < p ^ (a - 1) := by
      have : p * q < p * p ^ (a - 1) := by rw [hmul_pow]; exact Finset.mem_range.mp hxr
      exact (Nat.mul_lt_mul_left hp.pos).mp this
    exact ⟨q, Finset.mem_range.mpr hq_lt, rfl⟩

private lemma card_isPPPrimNat {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ((((Finset.range (p ^ a) ×ˢ Finset.range (p ^ a)).filter (isPPPrimNat p)).card : ℕ) : ℝ) =
      (((p ^ a : ℕ) : ℝ) ^ 2) * (1 - 1 / ((p : ℝ) ^ 2)) := by
  set Q := p ^ a
  set Q' := p ^ (a - 1)
  let All := Finset.range Q ×ˢ Finset.range Q
  let S_p := (Finset.range Q).filter (fun x => p ∣ x)
  have hSp_card : S_p.card = Q' := card_range_dvd_prime hp ha
  let P_set := All.filter (isPPPrimNat p)
  have hcompl : All.filter (fun u => ¬ isPPPrimNat p u) = S_p ×ˢ S_p := by
    ext u; simp [All, S_p, isPPPrimNat]; tauto
  have hunion : P_set ∪ (S_p ×ˢ S_p) = All := by
    rw [← hcompl]
    ext u
    simp only [P_set, Finset.mem_union, Finset.mem_filter]
    by_cases h : isPPPrimNat p u <;> simp [h]
  have hdisj : Disjoint P_set (S_p ×ˢ S_p) := by
    rw [← hcompl, Finset.disjoint_left]
    intro u h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hsum_card : P_set.card + (Q' * Q') = Q * Q := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_product, Finset.card_product, Finset.card_range, hSp_card] at h1
    exact h1.symm
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hQ_eq : (Q : ℝ) = (p : ℝ) * (Q' : ℝ) := by
    have : Q = p * Q' := by
      dsimp [Q, Q']; conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
    exact_mod_cast this
  have hr : (P_set.card : ℝ) + (Q' : ℝ) * (Q' : ℝ) = (Q : ℝ) * (Q : ℝ) := by
    exact_mod_cast hsum_card
  calc (P_set.card : ℝ) = (Q : ℝ) * (Q : ℝ) - (Q' : ℝ) * (Q' : ℝ) := by linarith
    _ = ((Q : ℝ) ^ 2) * (1 - 1 / ((p : ℝ) ^ 2)) := by
          rw [hQ_eq]; field_simp [hp_ne]

private lemma card_range_mod_eq {M D r₀ : ℕ} (hD_pos : 0 < D) (hdvd : D ∣ M) (hr₀ : r₀ < D) :
    ((Finset.range M).filter (fun x => x % D = r₀)).card = M / D := by
  have hDK : D * (M / D) = M := Nat.mul_div_cancel' hdvd
  rw [← Finset.card_range (M / D)]
  symm
  refine Finset.card_bij (fun j _ => r₀ + D * j) ?_ ?_ ?_
  · intro j hj
    have h1 : j + 1 ≤ M / D := Finset.mem_range.mp hj
    have hlt_M : r₀ + D * j < M := by
      calc r₀ + D * j < D + D * j := Nat.add_lt_add_right hr₀ _
        _ = D * (j + 1) := by ring
        _ ≤ D * (M / D) := Nat.mul_le_mul_left D h1
        _ = M := hDK
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_M, ?_⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₀]
  · intro j₁ _ j₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hD_pos (Nat.add_left_cancel heq)
  · intro x hx
    obtain ⟨hxr, hmod⟩ := Finset.mem_filter.mp hx
    let j := x / D
    have hdecomp : r₀ + D * j = x := by
      dsimp [j]; rw [← hmod]; exact Nat.mod_add_div x D
    have hj_lt : j < M / D := by
      by_contra hge
      have hle : D * (M / D) ≤ D * j := Nat.mul_le_mul_left D (Nat.le_of_not_lt hge)
      have hx_lt : x < M := Finset.mem_range.mp hxr
      omega
    exact ⟨j, Finset.mem_range.mpr hj_lt, hdecomp⟩

/-- Locally primitive points in `{0, ..., p^a - 1}²` lying on the cyclic linear sublattice `dv`. -/
def ppCyclicNatSet (p a : ℕ) (dv : ℕ × (ℤ × ℤ)) : Finset (ℕ × ℕ) :=
  ((Finset.range (p ^ a) ×ˢ Finset.range (p ^ a)).filter (isPPPrimNat p)).filter
    fun x₀ => (dv.1 : ℤ) ∣ F1Int dv.2 ((x₀.1 : ℤ), (x₀.2 : ℤ))

private lemma card_ppCyclicNatSet_unram1 {p a b : ℕ} {v : ℤ × ℤ}
    (hp : p.Prime) (hb : 1 ≤ b) (hba : b ≤ a) (hpv1 : ¬ ((p : ℤ) ∣ v.1)) :
    ((ppCyclicNatSet p a (p ^ b, v)).card : ℝ) =
      (((p ^ a : ℕ) : ℝ) ^ 2) * (1 - 1 / (p : ℝ)) * ((1 : ℝ) / ((p ^ b : ℕ) : ℝ)) := by
  have ha : 1 ≤ a := hb.trans hba
  set Q := p ^ a
  set Q' := p ^ (a - 1)
  set D := p ^ b
  have hD_pos : 0 < D := Nat.pow_pos hp.pos
  have hD_ge1 : 1 ≤ D := hD_pos
  have hcop_v1 : Nat.Coprime D v.1.natAbs :=
    (hp.coprime_iff_not_dvd.mpr fun hdv => hpv1 (Int.ofNat_dvd_left.mpr hdv)).pow_left b
  have hgcd_v1 : Int.gcd v.1 (D : ℤ) = 1 := by
    rw [Int.gcd, Int.natAbs_natCast]; exact hcop_v1.symm
  let inv_v1 : ℤ := Int.gcdA v.1 (D : ℤ)
  have hinv_dvd : (D : ℤ) ∣ (v.1 * inv_v1 - 1) := by
    refine ⟨-Int.gcdB v.1 (D : ℤ), ?_⟩
    have h := Int.gcd_eq_gcd_ab v.1 (D : ℤ)
    rw [hgcd_v1, Nat.cast_one] at h
    dsimp [inv_v1]; linarith
  let U₁ : Finset ℕ := (Finset.range Q).filter (fun x₁ => ¬ (p ∣ x₁))
  have hU₁_card : U₁.card + Q' = Q := by
    let S_p := (Finset.range Q).filter (fun x₁ => p ∣ x₁)
    have hSp : S_p.card = Q' := card_range_dvd_prime hp ha
    have hunion : U₁ ∪ S_p = Finset.range Q := by
      ext x₁
      simp only [U₁, S_p, Finset.mem_union, Finset.mem_filter]
      by_cases h : p ∣ x₁ <;> simp [h]
    have hdisj : Disjoint U₁ S_p := by
      rw [Finset.disjoint_left]
      intro x₁ h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_range, hSp] at hc
    exact hc.symm
  let r₀ (x₁ : ℕ) : ℕ := intModNat D (inv_v1 * v.2 * (x₁ : ℤ))
  have hmem_iff : ∀ x₀ : ℕ × ℕ,
      x₀ ∈ ppCyclicNatSet p a (D, v) ↔
        x₀.1 ∈ U₁ ∧ x₀.2 ∈ Finset.range Q ∧ x₀.2 % D = r₀ x₀.1 := by
    intro x₀
    unfold ppCyclicNatSet
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, U₁]
    constructor
    · rintro ⟨⟨⟨hx1_lt, hx2_lt⟩, hprim⟩, hdvd⟩
      have hx1_ndvd : ¬ (p ∣ x₀.1) := by
        intro hpx1
        have hp_D : (p : ℤ) ∣ (D : ℤ) := by
          dsimp [D]; exact_mod_cast dvd_pow_self p (by omega : b ≠ 0)
        have hp_f1 : (p : ℤ) ∣ (v.1 * (x₀.2 : ℤ) - v.2 * (x₀.1 : ℤ)) := hp_D.trans hdvd
        have hp_v1x2 : (p : ℤ) ∣ v.1 * (x₀.2 : ℤ) := by
          have h2 : (p : ℤ) ∣ v.2 * (x₀.1 : ℤ) :=
            dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hpx1) _
          simpa using dvd_add hp_f1 h2
        have hpx2_z : (p : ℤ) ∣ (x₀.2 : ℤ) :=
          ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp_v1x2).resolve_left hpv1
        exact hprim ⟨hpx1, Int.ofNat_dvd.mp hpx2_z⟩
      have hdvd_diff : (D : ℤ) ∣ ((x₀.2 : ℤ) - inv_v1 * v.2 * (x₀.1 : ℤ)) := by
        have h1 : (D : ℤ) ∣ inv_v1 * (v.1 * (x₀.2 : ℤ) - v.2 * (x₀.1 : ℤ)) :=
          dvd_mul_of_dvd_right hdvd inv_v1
        have h2 : (D : ℤ) ∣ (v.1 * inv_v1 - 1) * (x₀.2 : ℤ) :=
          dvd_mul_of_dvd_left hinv_dvd (x₀.2 : ℤ)
        have := dvd_sub h1 h2
        convert this using 1; ring
      have heq_mod : intModNat D (x₀.2 : ℤ) = r₀ x₀.1 :=
        intModNat_eq_of_dvd_sub hD_ge1 hdvd_diff
      have hx2_mod : intModNat D (x₀.2 : ℤ) = x₀.2 % D := by
        unfold intModNat
        rw [← Int.natCast_emod, Int.toNat_natCast]
      rw [hx2_mod] at heq_mod
      exact ⟨⟨hx1_lt, hx1_ndvd⟩, hx2_lt, heq_mod⟩
    · rintro ⟨⟨hx1_lt, hx1_ndvd⟩, hx2_lt, hmod⟩
      have hprim : isPPPrimNat p x₀ := fun ⟨h1, _⟩ => hx1_ndvd h1
      have hdvd_r0 : (D : ℤ) ∣ ((x₀.2 : ℤ) - (r₀ x₀.1 : ℤ)) := by
        rw [← hmod]
        refine ⟨(x₀.2 / D : ℕ), ?_⟩
        have := Nat.mod_add_div x₀.2 D
        have hr : ((x₀.2 % D : ℕ) : ℤ) + (D : ℤ) * ((x₀.2 / D : ℕ) : ℤ) = (x₀.2 : ℤ) := by
          exact_mod_cast this
        linarith
      have hdvd_lin : (D : ℤ) ∣ ((x₀.2 : ℤ) - inv_v1 * v.2 * (x₀.1 : ℤ)) := by
        have h2 := dvd_sub_intModNat hD_ge1 (inv_v1 * v.2 * (x₀.1 : ℤ))
        have := dvd_sub hdvd_r0 h2
        dsimp [r₀] at this ⊢
        convert this using 1; ring
      have hdvd_f1 : (D : ℤ) ∣ F1Int v ((x₀.1 : ℤ), (x₀.2 : ℤ)) := by
        have h1 : (D : ℤ) ∣ v.1 * ((x₀.2 : ℤ) - inv_v1 * v.2 * (x₀.1 : ℤ)) :=
          dvd_mul_of_dvd_right hdvd_lin v.1
        have h2 : (D : ℤ) ∣ (v.1 * inv_v1 - 1) * (v.2 * (x₀.1 : ℤ)) :=
          dvd_mul_of_dvd_left hinv_dvd _
        have := dvd_add h1 h2
        unfold F1Int
        convert this using 1; ring
      exact ⟨⟨⟨hx1_lt, hx2_lt⟩, hprim⟩, hdvd_f1⟩
  have hmaps : ∀ x₀ ∈ ppCyclicNatSet p a (D, v), x₀.1 ∈ U₁ :=
    fun x₀ hx₀ => (hmem_iff x₀).mp hx₀ |>.1
  have hcard_fib : (ppCyclicNatSet p a (D, v)).card = U₁.card * (Q / D) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ x₁ ∈ U₁,
        ((ppCyclicNatSet p a (D, v)).filter (fun x₀ => x₀.1 = x₁)).card = Q / D := by
      intro x₁ hx₁
      rw [← card_range_mod_eq hD_pos (Nat.pow_dvd_pow p hba) (r₀ := r₀ x₁) (intModNat_lt hD_ge1 _)]
      refine Finset.card_bij (fun x₀ _ => x₀.2) ?_ ?_ ?_
      · intro x₀ hx₀
        obtain ⟨hmem, rfl⟩ := Finset.mem_filter.mp hx₀
        obtain ⟨_, hx2_r, hmod⟩ := (hmem_iff x₀).mp hmem
        exact Finset.mem_filter.mpr ⟨hx2_r, hmod⟩
      · intro u₁ h₁ u₂ h₂ heq2
        obtain ⟨_, he1⟩ := Finset.mem_filter.mp h₁
        obtain ⟨_, he2⟩ := Finset.mem_filter.mp h₂
        exact Prod.ext (he1.trans he2.symm) heq2
      · intro x₂ hx₂
        obtain ⟨hx2_r, hmod⟩ := Finset.mem_filter.mp hx₂
        refine ⟨(x₁, x₂), Finset.mem_filter.mpr
          ⟨(hmem_iff (x₁, x₂)).mpr ⟨hx₁, hx2_r, hmod⟩, rfl⟩, rfl⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hU₁_r : (U₁.card : ℝ) = (Q : ℝ) - (Q' : ℝ) := by
    have hr : (U₁.card : ℝ) + (Q' : ℝ) = (Q : ℝ) := by exact_mod_cast hU₁_card
    linarith
  have hdiv_r : (((Q / D : ℕ)) : ℝ) = (Q : ℝ) / (D : ℝ) := by
    have hmul_nat : D * (Q / D) = Q := Nat.mul_div_cancel' (Nat.pow_dvd_pow p hba)
    have hmul_r : (D : ℝ) * (((Q / D : ℕ)) : ℝ) = (Q : ℝ) := by exact_mod_cast hmul_nat
    have hD_ne : (D : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hD_ne, mul_comm]; exact hmul_r
  have hQ_eq : (Q : ℝ) = (p : ℝ) * (Q' : ℝ) := by
    have : Q = p * Q' := by
      dsimp [Q, Q']; conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
    exact_mod_cast this
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hD_ne : (D : ℝ) ≠ 0 := by positivity
  change ((ppCyclicNatSet p a (D, v)).card : ℝ) = ((Q : ℝ) ^ 2) * (1 - 1 / (p : ℝ)) * (1 / (D : ℝ))
  rw [hcard_fib, Nat.cast_mul, hU₁_r, hdiv_r, hQ_eq]
  field_simp [hp_ne, hD_ne]

lemma card_ppCyclicNatSet {p a : ℕ} (hp : p.Prime) (_ha : 1 ≤ a)
    {dv : ℕ × (ℤ × ℤ)} (hd_dvd : dv.1 ∣ p ^ a) (hp_dvd : p ∣ dv.1)
    (hv : Int.gcd dv.2.1 dv.2.2 = 1) :
    ((ppCyclicNatSet p a dv).card : ℝ) =
      (((p ^ a : ℕ) : ℝ) ^ 2) * (1 - 1 / (p : ℝ)) * ((1 : ℝ) / (dv.1 : ℝ)) := by
  rcases dv with ⟨d, v⟩
  dsimp only at hd_dvd hp_dvd hv ⊢
  obtain ⟨b, hb_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd_dvd
  have hb_pos : 1 ≤ b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0, pow_zero] at hp_dvd
    exact hp.not_dvd_one hp_dvd
  by_cases hpv1 : (p : ℤ) ∣ v.1
  · have hpv2 : ¬ ((p : ℤ) ∣ v.2) := fun h2 => by
      have : p ∣ Int.gcd v.1 v.2 :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpv1) (Int.ofNat_dvd_left.mp h2)
      rw [hv] at this
      exact hp.not_dvd_one this
    have hbij : (ppCyclicNatSet p a (p ^ b, v)).card =
        (ppCyclicNatSet p a (p ^ b, (v.2, v.1))).card := by
      refine Finset.card_bij (fun x₀ _ => (x₀.2, x₀.1)) ?_ ?_ ?_
      · intro x₀ hx₀
        obtain ⟨h1, hdvd⟩ := Finset.mem_filter.mp hx₀
        obtain ⟨hprod, hprim⟩ := Finset.mem_filter.mp h1
        obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hprod
        have hprim' : isPPPrimNat p (x₀.2, x₀.1) := fun ⟨g2, g1⟩ => hprim ⟨g1, g2⟩
        have hf1 : F1Int (v.2, v.1) ((x₀.2 : ℤ), (x₀.1 : ℤ)) =
            -F1Int v ((x₀.1 : ℤ), (x₀.2 : ℤ)) := by unfold F1Int; ring
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr2, hr1⟩, hprim'⟩,
            by rw [hf1]; exact dvd_neg.mpr hdvd⟩
      · intro u₁ _ u₂ _ heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro y₀ hy₀
        obtain ⟨h1, hdvd⟩ := Finset.mem_filter.mp hy₀
        obtain ⟨hprod, hprim⟩ := Finset.mem_filter.mp h1
        obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hprod
        have hprim' : isPPPrimNat p (y₀.2, y₀.1) := fun ⟨g2, g1⟩ => hprim ⟨g1, g2⟩
        have hf1 : F1Int v ((y₀.2 : ℤ), (y₀.1 : ℤ)) =
            -F1Int (v.2, v.1) ((y₀.1 : ℤ), (y₀.2 : ℤ)) := by unfold F1Int; ring
        exact ⟨(y₀.2, y₀.1), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr2, hr1⟩, hprim'⟩,
            by rw [hf1]; exact dvd_neg.mpr hdvd⟩, by simp⟩
    rw [hbij]
    exact card_ppCyclicNatSet_unram1 hp hb_pos hb_le hpv2
  · exact card_ppCyclicNatSet_unram1 hp hb_pos hb_le hpv1

/-- Prime-power mod-`p^a` representation of `W_{p^a}(z)` on `ℕ × ℕ`. -/
def ppModWeightNat (p a : ℕ) (z₀ : ℕ × ℕ) : ℝ :=
  if isPPPrimNat p z₀ then
    (((((Finset.range (p ^ a) ×ˢ Finset.range (p ^ a)).filter (isPPPrimNat p)).filter
      (fun x₀ => ((p ^ a : ℕ) : ℤ) ∣
        sQuad ((z₀.1 : ℤ), (z₀.2 : ℤ)) ((x₀.1 : ℤ), (x₀.2 : ℤ)))).card : ℕ) : ℝ) /
      ((((p ^ a : ℕ) : ℝ) ^ 2) * (1 - 1 / (p : ℝ)))
  else 0

lemma ppModWeightNat_nonneg {p a : ℕ} (hp : p.Prime) (z₀ : ℕ × ℕ) :
    0 ≤ ppModWeightNat p a z₀ := by
  unfold ppModWeightNat
  split_ifs with h
  · have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have h1 : (0 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpr
      linarith
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) h1)
  · exact le_rfl

theorem primePowQuadSublats_weight_eq_ppModWeightNat {z : ℤ × ℤ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    quadSublatListWeight (primePowQuadSublats z p a) =
      ppModWeightNat p a (intModNat (p ^ a) z.1, intModNat (p ^ a) z.2) := by
  set Q := p ^ a
  have hQ_ge1 : 1 ≤ Q := Nat.one_le_pow a p hp.pos
  let z₀ : ℕ × ℕ := (intModNat Q z.1, intModNat Q z.2)
  have hdz1 : (Q : ℤ) ∣ (z.1 - (z₀.1 : ℤ)) := dvd_sub_intModNat hQ_ge1 z.1
  have hdz2 : (Q : ℤ) ∣ (z.2 - (z₀.2 : ℤ)) := dvd_sub_intModNat hQ_ge1 z.2
  have hp_Q : (p : ℤ) ∣ (Q : ℤ) := by
    dsimp [Q]; exact_mod_cast dvd_pow_self p (by omega : a ≠ 0)
  have hz₀_prim : isPPPrimNat p z₀ := by
    rintro ⟨h1, h2⟩
    have hpz1 : (p : ℤ) ∣ z.1 := by
      simpa using dvd_add (hp_Q.trans hdz1) (Int.ofNat_dvd.mpr h1)
    have hpz2 : (p : ℤ) ∣ z.2 := by
      simpa using dvd_add (hp_Q.trans hdz2) (Int.ofNat_dvd.mpr h2)
    have : p ∣ Int.gcd z.1 z.2 :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpz1) (Int.ofNat_dvd_left.mp hpz2)
    rw [hz_cop] at this
    exact hp.not_dvd_one this
  have hsQuad_z_iff : ∀ u : ℤ × ℤ,
      (Q : ℤ) ∣ sQuad ((z₀.1 : ℤ), (z₀.2 : ℤ)) u ↔ (Q : ℤ) ∣ sQuad z u := by
    intro u
    have hdiff : (Q : ℤ) ∣ (sQuad z u - sQuad ((z₀.1 : ℤ), (z₀.2 : ℤ)) u) := by
      have : sQuad z u - sQuad ((z₀.1 : ℤ), (z₀.2 : ℤ)) u =
          (z.2 - (z₀.2 : ℤ)) * u.1 ^ 2 - (z.1 - (z₀.1 : ℤ)) * u.2 ^ 2 := by
        unfold sQuad; ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_left hdz2 _) (dvd_mul_of_dvd_left hdz1 _)
    exact ⟨fun h => by simpa using dvd_add hdiff h,
      fun h => by simpa using dvd_sub h hdiff⟩
  obtain ⟨hnodup, _, hsub, hcov, huniq⟩ := primePowQuadSublats_spec hz_cop hz1 hz2 hp a
  let F : Finset (ℕ × (ℤ × ℤ)) := (primePowQuadSublats z p a).toFinset
  let Q_set : Finset (ℕ × ℕ) :=
    ((Finset.range Q ×ˢ Finset.range Q).filter (isPPPrimNat p)).filter
      (fun x₀ => (Q : ℤ) ∣ sQuad ((z₀.1 : ℤ), (z₀.2 : ℤ)) ((x₀.1 : ℤ), (x₀.2 : ℤ)))
  have hbiU : Q_set = F.biUnion (fun dv => ppCyclicNatSet p a dv) := by
    ext x₀
    simp only [Q_set, ppCyclicNatSet, Finset.mem_filter, Finset.mem_biUnion,
      List.mem_toFinset, F]
    constructor
    · rintro ⟨⟨hx_box, hx_prim⟩, hsq0⟩
      obtain ⟨x, hgx, _, _, hdx1, hdx2⟩ := exists_pp_prim_lift_nat hp ha hx_prim
      have hsq_z0 : (Q : ℤ) ∣ sQuad z ((x₀.1 : ℤ), (x₀.2 : ℤ)) := (hsQuad_z_iff _).mp hsq0
      have hsq_diff : (Q : ℤ) ∣ (sQuad z x - sQuad z ((x₀.1 : ℤ), (x₀.2 : ℤ))) := by
        have : sQuad z x - sQuad z ((x₀.1 : ℤ), (x₀.2 : ℤ)) =
            z.2 * (x.1 + (x₀.1 : ℤ)) * (x.1 - (x₀.1 : ℤ)) -
              z.1 * (x.2 + (x₀.2 : ℤ)) * (x.2 - (x₀.2 : ℤ)) := by
          unfold sQuad; ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_right hdx1 _) (dvd_mul_of_dvd_right hdx2 _)
      have hdvd_sqx : ((p ^ a : ℕ) : ℤ) ∣ sQuad z x := by
        have : (Q : ℤ) ∣ sQuad z x := by simpa using dvd_add hsq_diff hsq_z0
        exact this
      obtain ⟨dv, hdv, hf1_x⟩ := hcov x hgx hdvd_sqx
      have hdv_Q : (dv.1 : ℤ) ∣ (Q : ℤ) := Int.ofNat_dvd.mpr (hsub dv hdv).2.1
      have hdf1 : (dv.1 : ℤ) ∣ (F1Int dv.2 x - F1Int dv.2 ((x₀.1 : ℤ), (x₀.2 : ℤ))) := by
        have : F1Int dv.2 x - F1Int dv.2 ((x₀.1 : ℤ), (x₀.2 : ℤ)) =
            dv.2.1 * (x.2 - (x₀.2 : ℤ)) - dv.2.2 * (x.1 - (x₀.1 : ℤ)) := by
          unfold F1Int; ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_right (hdv_Q.trans hdx2) _)
          (dvd_mul_of_dvd_right (hdv_Q.trans hdx1) _)
      exact ⟨dv, hdv, ⟨hx_box, hx_prim⟩, by simpa using dvd_sub hf1_x hdf1⟩
    · rintro ⟨dv, hdv, ⟨hx_box, hx_prim⟩, hf1_0⟩
      exact ⟨⟨hx_box, hx_prim⟩, (hsQuad_z_iff _).mpr ((hsub dv hdv).2.2.2.2 _ hf1_0)⟩
  have hdisj : Set.PairwiseDisjoint (F : Set (ℕ × (ℤ × ℤ))) (fun dv => ppCyclicNatSet p a dv) := by
    intro dv₁ h₁ dv₂ h₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x₀ hx₁ hx₂
    obtain ⟨hmem_p, hf₁⟩ := Finset.mem_filter.mp hx₁
    have hx_prim : isPPPrimNat p x₀ := (Finset.mem_filter.mp hmem_p).2
    obtain ⟨_, hf₂⟩ := Finset.mem_filter.mp hx₂
    obtain ⟨x, hgx, _, _, hdx1, hdx2⟩ := exists_pp_prim_lift_nat hp ha hx_prim
    have hlift : ∀ dv ∈ primePowQuadSublats z p a,
        (dv.1 : ℤ) ∣ F1Int dv.2 ((x₀.1 : ℤ), (x₀.2 : ℤ)) → (dv.1 : ℤ) ∣ F1Int dv.2 x := by
      intro dv hdv hf0
      have hdv_Q : (dv.1 : ℤ) ∣ (Q : ℤ) := Int.ofNat_dvd.mpr (hsub dv hdv).2.1
      have hdf : (dv.1 : ℤ) ∣ (F1Int dv.2 x - F1Int dv.2 ((x₀.1 : ℤ), (x₀.2 : ℤ))) := by
        have : F1Int dv.2 x - F1Int dv.2 ((x₀.1 : ℤ), (x₀.2 : ℤ)) =
            dv.2.1 * (x.2 - (x₀.2 : ℤ)) - dv.2.2 * (x.1 - (x₀.1 : ℤ)) := by
          unfold F1Int; ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_right (hdv_Q.trans hdx2) _)
          (dvd_mul_of_dvd_right (hdv_Q.trans hdx1) _)
      simpa using dvd_add hdf hf0
    exact hne (huniq dv₁ (List.mem_toFinset.mp h₁) dv₂ (List.mem_toFinset.mp h₂) x hgx
      (hlift dv₁ (List.mem_toFinset.mp h₁) hf₁)
      (hlift dv₂ (List.mem_toFinset.mp h₂) hf₂))
  have hQ_card : (Q_set.card : ℝ) =
      (((Q : ℝ) ^ 2) * (1 - 1 / (p : ℝ))) *
        quadSublatListWeight (primePowQuadSublats z p a) := by
    rw [hbiU, Finset.card_biUnion hdisj, Nat.cast_sum]
    have hpt : ∀ dv ∈ F, ((ppCyclicNatSet p a dv).card : ℝ) =
        (((Q : ℝ) ^ 2) * (1 - 1 / (p : ℝ))) * ((1 : ℝ) / (dv.1 : ℝ)) := by
      intro dv hdv
      have hs := hsub dv (List.mem_toFinset.mp hdv)
      exact card_ppCyclicNatSet hp ha hs.2.1
        (hs.2.2.1 p hp (dvd_pow_self p (by omega : a ≠ 0))) hs.2.2.2.1
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    congr 1
    dsimp [F, quadSublatListWeight]
    rw [List.sum_toFinset _ hnodup]
  have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hden_ne : (((Q : ℝ) ^ 2) * (1 - 1 / (p : ℝ))) ≠ 0 := by
    have h1 : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
    have h2 : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpr
      linarith
    exact (mul_pos h1 h2).ne'
  change quadSublatListWeight (primePowQuadSublats z p a) = ppModWeightNat p a z₀
  unfold ppModWeightNat
  simp only [hz₀_prim, ↓reduceIte]
  change quadSublatListWeight (primePowQuadSublats z p a) =
    (Q_set.card : ℝ) / (((Q : ℝ) ^ 2) * (1 - 1 / (p : ℝ)))
  rw [hQ_card, mul_div_cancel_left₀ _ hden_ne]

/-- **Prime-Power Finite Double-Counting Identity on `{0, ..., p^a - 1}²`**:
`∑_{z₀ ∈ [0, p^a)²} ppModWeightNat p a z₀ = p^a * (1 - 1 / p²)`. -/
theorem sum_ppModWeightNat_eq {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (∑ z₀ ∈ Finset.range (p ^ a) ×ˢ Finset.range (p ^ a), ppModWeightNat p a z₀) =
      ((p ^ a : ℕ) : ℝ) * (1 - 1 / ((p : ℝ) ^ 2)) := by
  set Q := p ^ a
  have hQ_pos : 0 < Q := Nat.pow_pos hp.pos
  let P_set : Finset (ℕ × ℕ) :=
    (Finset.range Q ×ˢ Finset.range Q).filter (isPPPrimNat p)
  let D : ℝ := ((Q : ℝ) ^ 2) * (1 - 1 / (p : ℝ))
  have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hD_ne : D ≠ 0 := by
    have h1 : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
    have h2 : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpr
      linarith
    exact (mul_pos h1 h2).ne'
  have hsum_z :
      (∑ z₀ ∈ Finset.range Q ×ˢ Finset.range Q, ppModWeightNat p a z₀) =
        (1 / D) * ∑ z₀ ∈ P_set,
          (((P_set.filter (fun x₀ =>
            (Q : ℤ) ∣ sQuad ((z₀.1 : ℤ), (z₀.2 : ℤ)) ((x₀.1 : ℤ), (x₀.2 : ℤ)))).card : ℕ) : ℝ) := by
    unfold ppModWeightNat
    rw [← Finset.sum_filter]
    change (∑ z₀ ∈ P_set, ((P_set.filter _).card : ℝ) / D) = _
    rw [← Finset.sum_div]; ring
  have hdouble :
      (∑ z₀ ∈ P_set,
        (((P_set.filter (fun x₀ =>
          (Q : ℤ) ∣ sQuad ((z₀.1 : ℤ), (z₀.2 : ℤ)) ((x₀.1 : ℤ), (x₀.2 : ℤ)))).card : ℕ) : ℝ)) =
      ∑ x₀ ∈ P_set,
        (((P_set.filter (fun z₀ =>
          (Q : ℤ) ∣ sQuad ((z₀.1 : ℤ), (z₀.2 : ℤ)) ((x₀.1 : ℤ), (x₀.2 : ℤ)))).card : ℕ) : ℝ) := by
    have h1 : ∀ z₀ : ℕ × ℕ,
        (((P_set.filter (fun x₀ =>
          (Q : ℤ) ∣ sQuad ((z₀.1 : ℤ), (z₀.2 : ℤ)) ((x₀.1 : ℤ), (x₀.2 : ℤ)))).card : ℕ) : ℝ) =
        ∑ x₀ ∈ P_set,
          if (Q : ℤ) ∣ sQuad ((z₀.1 : ℤ), (z₀.2 : ℤ)) ((x₀.1 : ℤ), (x₀.2 : ℤ))
          then (1 : ℝ) else 0 := by
      intro z₀; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∀ x₀ : ℕ × ℕ,
        (((P_set.filter (fun z₀ =>
          (Q : ℤ) ∣ sQuad ((z₀.1 : ℤ), (z₀.2 : ℤ)) ((x₀.1 : ℤ), (x₀.2 : ℤ)))).card : ℕ) : ℝ) =
        ∑ z₀ ∈ P_set,
          if (Q : ℤ) ∣ sQuad ((z₀.1 : ℤ), (z₀.2 : ℤ)) ((x₀.1 : ℤ), (x₀.2 : ℤ))
          then (1 : ℝ) else 0 := by
      intro x₀; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl fun z₀ _ => h1 z₀,
        Finset.sum_congr rfl fun x₀ _ => h2 x₀]
    exact Finset.sum_comm
  have hfib_x : ∀ x₀ ∈ P_set,
      (((P_set.filter (fun z₀ =>
        (Q : ℤ) ∣ sQuad ((z₀.1 : ℤ), (z₀.2 : ℤ)) ((x₀.1 : ℤ), (x₀.2 : ℤ)))).card : ℕ) : ℝ) =
      D * ((1 : ℝ) / (Q : ℝ)) := by
    intro x₀ hx₀
    have hx_prim : isPPPrimNat p x₀ := (Finset.mem_filter.mp hx₀).2
    obtain ⟨x, hgx, _, _, hdx1, hdx2⟩ := exists_pp_prim_lift_nat hp ha hx_prim
    have hgx_sq : Int.gcd (x.1 ^ 2) (x.2 ^ 2) = 1 := by
      have hc : Nat.Coprime x.1.natAbs x.2.natAbs := hgx
      simpa [Int.gcd, Int.natAbs_pow] using (hc.pow_left 2).pow_right 2
    have hset_eq : P_set.filter (fun z₀ =>
        (Q : ℤ) ∣ sQuad ((z₀.1 : ℤ), (z₀.2 : ℤ)) ((x₀.1 : ℤ), (x₀.2 : ℤ))) =
        ppCyclicNatSet p a (Q, (x.1 ^ 2, x.2 ^ 2)) := by
      ext z₀
      simp only [P_set, ppCyclicNatSet, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have hdiff : (Q : ℤ) ∣
          (F1Int (x.1 ^ 2, x.2 ^ 2) ((z₀.1 : ℤ), (z₀.2 : ℤ)) -
            sQuad ((z₀.1 : ℤ), (z₀.2 : ℤ)) ((x₀.1 : ℤ), (x₀.2 : ℤ))) := by
        have : F1Int (x.1 ^ 2, x.2 ^ 2) ((z₀.1 : ℤ), (z₀.2 : ℤ)) -
            sQuad ((z₀.1 : ℤ), (z₀.2 : ℤ)) ((x₀.1 : ℤ), (x₀.2 : ℤ)) =
            (z₀.2 : ℤ) * (x.1 + (x₀.1 : ℤ)) * (x.1 - (x₀.1 : ℤ)) -
              (z₀.1 : ℤ) * (x.2 + (x₀.2 : ℤ)) * (x.2 - (x₀.2 : ℤ)) := by
          unfold F1Int sQuad; ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_right hdx1 _) (dvd_mul_of_dvd_right hdx2 _)
      exact ⟨fun h => by simpa using dvd_add hdiff h,
        fun h => by simpa using dvd_sub h hdiff⟩
    rw [hset_eq]
    exact card_ppCyclicNatSet hp ha (dvd_refl Q) (dvd_pow_self p (by omega : a ≠ 0)) hgx_sq
  have hQ_ne : (Q : ℝ) ≠ 0 := by positivity
  rw [hsum_z, hdouble, Finset.sum_congr rfl hfib_x, Finset.sum_const, nsmul_eq_mul]
  dsimp [P_set]
  rw [card_isPPPrimNat hp ha]
  field_simp [hD_ne, hQ_ne]
  dsimp [Q]; ring

private lemma sum_range2_crt_mul {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hcop : Nat.Coprime A B)
    (F G : ℕ × ℕ → ℝ) :
    (∑ u ∈ Finset.range (A * B) ×ˢ Finset.range (A * B),
        F (u.1 % A, u.2 % A) * G (u.1 % B, u.2 % B)) =
      (∑ a ∈ Finset.range A ×ˢ Finset.range A, F a) *
        (∑ b ∈ Finset.range B ×ˢ Finset.range B, G b) := by
  have hA_pos : 0 < A := hA
  have hB_pos : 0 < B := hB
  have hAB_ge1 : 1 ≤ A * B := Nat.mul_pos hA_pos hB_pos
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun u _ => ((u.1 % A, u.2 % A), (u.1 % B, u.2 % B))) ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hA_pos), Finset.mem_range.mpr (Nat.mod_lt _ hA_pos)⟩,
       Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hB_pos), Finset.mem_range.mpr (Nat.mod_lt _ hB_pos)⟩⟩
  · intro u₁ h₁ u₂ h₂ heq
    have h1d : ∀ x y : ℕ, x < A * B → y < A * B → x % A = y % A → x % B = y % B → x = y := by
      intro x y hx hy hmA hmB
      have hdA : (A : ℤ) ∣ ((x : ℤ) - (y : ℤ)) :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hmA))
      have hdB : (B : ℤ) ∣ ((x : ℤ) - (y : ℤ)) :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hmB))
      have hdAB : A * B ∣ ((x : ℤ) - (y : ℤ)).natAbs :=
        hcop.mul_dvd_of_dvd_of_dvd (Int.ofNat_dvd_left.mp hdA) (Int.ofNat_dvd_left.mp hdB)
      have hlt_abs : ((x : ℤ) - (y : ℤ)).natAbs < A * B := by omega
      have h0 : ((x : ℤ) - (y : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdAB hlt_abs
      omega
    obtain ⟨hu11, hu12⟩ := Finset.mem_product.mp h₁
    obtain ⟨hu21, hu22⟩ := Finset.mem_product.mp h₂
    have heA := congrArg Prod.fst heq
    have heB := congrArg Prod.snd heq
    exact Prod.ext
      (h1d u₁.1 u₂.1 (Finset.mem_range.mp hu11) (Finset.mem_range.mp hu21)
        (congrArg Prod.fst heA) (congrArg Prod.fst heB))
      (h1d u₁.2 u₂.2 (Finset.mem_range.mp hu12) (Finset.mem_range.mp hu22)
        (congrArg Prod.snd heA) (congrArg Prod.snd heB))
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hab
    obtain ⟨ha_p, hb_p⟩ := Finset.mem_product.mp hab
    have hcrt1 : ∀ rA rB : ℕ, rA < A → rB < B →
        ∃ u < A * B, u % A = rA ∧ u % B = rB := by
      intro rA rB hrA hrB
      have hgcd_BA : Int.gcd (B : ℤ) (A : ℤ) = 1 := by
        rw [Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop.symm
      have hbez := Int.gcd_eq_gcd_ab (B : ℤ) (A : ℤ)
      rw [hgcd_BA, Nat.cast_one] at hbez
      let cA : ℤ := (B : ℤ) * Int.gcdA (B : ℤ) (A : ℤ)
      let cB : ℤ := (A : ℤ) * Int.gcdB (B : ℤ) (A : ℤ)
      have hc_sum : cA + cB = 1 := hbez.symm
      let w : ℤ := (rA : ℤ) * cA + (rB : ℤ) * cB
      let u : ℕ := intModNat (A * B) w
      have hu_lt : u < A * B := intModNat_lt hAB_ge1 w
      have hdw : ((A * B : ℕ) : ℤ) ∣ (w - (u : ℤ)) := dvd_sub_intModNat hAB_ge1 w
      have hdA_u : (A : ℤ) ∣ ((u : ℤ) - (rA : ℤ)) := by
        have h1 : (A : ℤ) ∣ (w - (u : ℤ)) :=
          (Int.ofNat_dvd.mpr (dvd_mul_right A B)).trans hdw
        have h2 : (A : ℤ) ∣ (w - (rA : ℤ)) := by
          have : w - (rA : ℤ) = cB * ((rB : ℤ) - (rA : ℤ)) := by
            calc w - (rA : ℤ) = ((rA : ℤ) * cA + (rB : ℤ) * cB) - (rA : ℤ) * (cA + cB) := by
                  rw [hc_sum, mul_one]
              _ = cB * ((rB : ℤ) - (rA : ℤ)) := by ring
          rw [this]
          exact dvd_mul_of_dvd_left (dvd_mul_right (A : ℤ) _) _
        have := dvd_sub h2 h1
        convert this using 1; ring
      have hdB_u : (B : ℤ) ∣ ((u : ℤ) - (rB : ℤ)) := by
        have h1 : (B : ℤ) ∣ (w - (u : ℤ)) :=
          (Int.ofNat_dvd.mpr (dvd_mul_left B A)).trans hdw
        have h2 : (B : ℤ) ∣ (w - (rB : ℤ)) := by
          have : w - (rB : ℤ) = cA * ((rA : ℤ) - (rB : ℤ)) := by
            calc w - (rB : ℤ) = ((rA : ℤ) * cA + (rB : ℤ) * cB) - (rB : ℤ) * (cA + cB) := by
                  rw [hc_sum, mul_one]
              _ = cA * ((rA : ℤ) - (rB : ℤ)) := by ring
          rw [this]
          exact dvd_mul_of_dvd_left (dvd_mul_right (B : ℤ) _) _
        have := dvd_sub h2 h1
        convert this using 1; ring
      have hmA : u % A = rA := by
        have h := intModNat_eq_of_dvd_sub hA hdA_u
        have h1 : intModNat A (u : ℤ) = u % A := by
          unfold intModNat; rw [← Int.natCast_emod, Int.toNat_natCast]
        rw [h1, intModNat_natCast_of_lt hrA] at h
        exact h
      have hmB : u % B = rB := by
        have h := intModNat_eq_of_dvd_sub hB hdB_u
        have h1 : intModNat B (u : ℤ) = u % B := by
          unfold intModNat; rw [← Int.natCast_emod, Int.toNat_natCast]
        rw [h1, intModNat_natCast_of_lt hrB] at h
        exact h
      exact ⟨u, hu_lt, hmA, hmB⟩
    obtain ⟨u₁, hu₁, hm1A, hm1B⟩ := hcrt1 a₁ b₁
      (Finset.mem_range.mp (Finset.mem_product.mp ha_p).1)
      (Finset.mem_range.mp (Finset.mem_product.mp hb_p).1)
    obtain ⟨u₂, hu₂, hm2A, hm2B⟩ := hcrt1 a₂ b₂
      (Finset.mem_range.mp (Finset.mem_product.mp ha_p).2)
      (Finset.mem_range.mp (Finset.mem_product.mp hb_p).2)
    refine ⟨(u₁, u₂), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hu₁, Finset.mem_range.mpr hu₂⟩, ?_⟩
    simp [hm1A, hm1B, hm2A, hm2B]
  · intro _ _; rfl

/-- Periodic mod-`m₂` representation of `quadSublatWeight z m₂` on arbitrary `z : ℤ × ℤ`. -/
def modQuadWeight (m₂ : ℕ) (z : ℤ × ℤ) : ℝ :=
  ∏ p ∈ m₂.primeFactors,
    ppModWeightNat p (m₂.factorization p)
      (intModNat (p ^ (m₂.factorization p)) z.1, intModNat (p ^ (m₂.factorization p)) z.2)

lemma modQuadWeight_nonneg (m₂ : ℕ) (z : ℤ × ℤ) : 0 ≤ modQuadWeight m₂ z :=
  Finset.prod_nonneg fun _p hp =>
    ppModWeightNat_nonneg (Nat.prime_of_mem_primeFactors hp) _

/-- At every primitive nonzero `z ∈ ℤ²`, `quadSublatWeight z m₂ = modQuadWeight m₂ z`. -/
theorem quadSublatWeight_eq_modQuadWeight {z : ℤ × ℤ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    quadSublatWeight z m₂ = modQuadWeight m₂ z := by
  have hm₂0 : m₂ ≠ 0 := by omega
  rw [(quadSublats_spec hz_cop hz1 hz2 hm₂).2]
  unfold modQuadWeight
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have ha1 : 1 ≤ m₂.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp_pr hm₂0 (Nat.dvd_of_mem_primeFactors hp)
  exact primePowQuadSublats_weight_eq_ppModWeightNat hz_cop hz1 hz2 hp_pr ha1

/-- `z ↦ modQuadWeight m₂ z` is periodic with period `m₂` in both coordinates. -/
lemma modQuadWeight_periodic {m₂ : ℕ} (_hm₂ : 1 ≤ m₂) {z w : ℤ × ℤ}
    (h1 : (m₂ : ℤ) ∣ (z.1 - w.1)) (h2 : (m₂ : ℤ) ∣ (z.2 - w.2)) :
    modQuadWeight m₂ z = modQuadWeight m₂ w := by
  unfold modQuadWeight
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  set Q := p ^ (m₂.factorization p)
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ hp_pr.pos
  have hQ_dvd : (Q : ℤ) ∣ (m₂ : ℤ) :=
    Int.ofNat_dvd.mpr (Nat.ordProj_dvd m₂ p)
  rw [intModNat_eq_of_dvd_sub hQ1 (hQ_dvd.trans h1),
      intModNat_eq_of_dvd_sub hQ1 (hQ_dvd.trans h2)]

/-- **Composite Mod-`m₂` Period Sum Identity**:
Summing `modQuadWeight m₂ ((u.1 : ℤ), (u.2 : ℤ))` over `{0, ..., m₂ - 1}²` equals
`m₂ * ∏_{p ∣ m₂} (1 - 1 / p²)`. -/
theorem sum_modQuadWeight_period_eq {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    (∑ u ∈ Finset.range m₂ ×ˢ Finset.range m₂, modQuadWeight m₂ ((u.1 : ℤ), (u.2 : ℤ))) =
      (m₂ : ℝ) * ∏ p ∈ m₂.primeFactors, (1 - 1 / ((p : ℝ) ^ 2)) := by
  have hm₂0 : m₂ ≠ 0 := by omega
  have hprod_m₂ : (∏ p ∈ m₂.primeFactors, p ^ (m₂.factorization p)) = m₂ := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm₂0
  have hind : ∀ S : Finset ℕ, S ⊆ m₂.primeFactors →
      (∑ u ∈ Finset.range (∏ p ∈ S, p ^ (m₂.factorization p)) ×ˢ
            Finset.range (∏ p ∈ S, p ^ (m₂.factorization p)),
          ∏ p ∈ S, ppModWeightNat p (m₂.factorization p)
            (u.1 % (p ^ (m₂.factorization p)), u.2 % (p ^ (m₂.factorization p)))) =
        ∏ p ∈ S, (((p ^ (m₂.factorization p) : ℕ) : ℝ) * (1 - 1 / ((p : ℝ) ^ 2))) := by
    intro S hS_sub
    induction S using Finset.cons_induction with
    | empty =>
      simp
    | cons p s hps ih =>
      have hp_m : p ∈ m₂.primeFactors := hS_sub (Finset.mem_cons_self p s)
      have hs_sub : s ⊆ m₂.primeFactors := fun q hq => hS_sub (Finset.mem_cons_of_mem hq)
      have hp_pr := Nat.prime_of_mem_primeFactors hp_m
      have ha1 : 1 ≤ m₂.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp_pr hm₂0 (Nat.dvd_of_mem_primeFactors hp_m)
      set A := p ^ (m₂.factorization p)
      set B := ∏ q ∈ s, q ^ (m₂.factorization q)
      have hA1 : 1 ≤ A := Nat.one_le_pow _ _ hp_pr.pos
      have hB1 : 1 ≤ B := Finset.one_le_prod fun q hq =>
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (hs_sub hq)).pos
      have hcop_AB : Nat.Coprime A B := by
        dsimp [A, B]
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_pr := Nat.prime_of_mem_primeFactors (hs_sub hq)
        exact Nat.Coprime.pow _ _ ((hp_pr.coprime_iff_not_dvd).mpr fun hdv =>
          hps (((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hdv) ▸ hq))
      rw [Finset.prod_cons (s := s)]
      change (∑ u ∈ Finset.range (A * B) ×ˢ Finset.range (A * B), _) = _
      have hrew : ∀ u ∈ Finset.range (A * B) ×ˢ Finset.range (A * B),
          (∏ q ∈ Finset.cons p s hps, ppModWeightNat q (m₂.factorization q)
            (u.1 % (q ^ (m₂.factorization q)), u.2 % (q ^ (m₂.factorization q)))) =
          ppModWeightNat p (m₂.factorization p) (u.1 % A, u.2 % A) *
            (∏ q ∈ s, ppModWeightNat q (m₂.factorization q)
              ((u.1 % B) % (q ^ (m₂.factorization q)),
               (u.2 % B) % (q ^ (m₂.factorization q)))) := by
        intro u _
        rw [Finset.prod_cons]
        congr 1
        refine Finset.prod_congr rfl fun q hq => ?_
        have hdvd_B : q ^ (m₂.factorization q) ∣ B := Finset.dvd_prod_of_mem _ hq
        rw [Nat.mod_mod_of_dvd u.1 hdvd_B, Nat.mod_mod_of_dvd u.2 hdvd_B]
      rw [Finset.sum_congr rfl hrew,
          sum_range2_crt_mul hA1 hB1 hcop_AB
            (fun a => ppModWeightNat p (m₂.factorization p) a)
            (fun b => ∏ q ∈ s, ppModWeightNat q (m₂.factorization q)
              (b.1 % (q ^ (m₂.factorization q)), b.2 % (q ^ (m₂.factorization q)))),
          sum_ppModWeightNat_eq hp_pr ha1, ih hs_sub, Finset.prod_cons]
  have hmod_nat : ∀ (u : ℕ × ℕ) (p : ℕ),
      intModNat (p ^ (m₂.factorization p)) (u.1 : ℤ) = u.1 % (p ^ (m₂.factorization p)) ∧
      intModNat (p ^ (m₂.factorization p)) (u.2 : ℤ) = u.2 % (p ^ (m₂.factorization p)) := by
    intro u p
    unfold intModNat
    exact ⟨by rw [← Int.natCast_emod, Int.toNat_natCast],
      by rw [← Int.natCast_emod, Int.toNat_natCast]⟩
  have hlhs :
      (∑ u ∈ Finset.range m₂ ×ˢ Finset.range m₂, modQuadWeight m₂ ((u.1 : ℤ), (u.2 : ℤ))) =
      ∑ u ∈ Finset.range (∏ p ∈ m₂.primeFactors, p ^ (m₂.factorization p)) ×ˢ
            Finset.range (∏ p ∈ m₂.primeFactors, p ^ (m₂.factorization p)),
          ∏ p ∈ m₂.primeFactors, ppModWeightNat p (m₂.factorization p)
            (u.1 % (p ^ (m₂.factorization p)), u.2 % (p ^ (m₂.factorization p))) := by
    rw [hprod_m₂]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold modQuadWeight
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [(hmod_nat u p).1, (hmod_nat u p).2]
  rw [hlhs, hind m₂.primeFactors (Finset.Subset.refl _), Finset.prod_mul_distrib]
  congr 1
  exact_mod_cast hprod_m₂


/-! ### Subsection 5B: Uniform `z`-Box `quadSublatWeight` Bound & Squarefull Tail Sum -/

/-- Largest square-divisor root `∏_{p ∈ m.primeFactors} p ^ (min (v_p(m)) (v_p(n)) / 2)`
whose square divides both `m` and `n`. -/
def sqRootGcd (m n : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p ^ (min (m.factorization p) (n.factorization p) / 2)

private lemma sqRootGcd_props {m n : ℕ} (hm : 1 ≤ m) (hn : n ≠ 0) :
    1 ≤ sqRootGcd m n ∧ (sqRootGcd m n) ^ 2 ∣ m ∧
      (sqRootGcd m n) ^ 2 ∣ n ∧ sqRootGcd m n ∈ m.divisors := by
  have hm0 : m ≠ 0 := by omega
  have h1 : 1 ≤ sqRootGcd m n :=
    Finset.one_le_prod fun p hp =>
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have hprod_m : (∏ p ∈ m.primeFactors, p ^ (m.factorization p)) = m := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm0
  have hdvd_m : (sqRootGcd m n) ^ 2 ∣ m := by
    conv_rhs => rw [← hprod_m]
    unfold sqRootGcd
    rw [← Finset.prod_pow]
    refine Finset.prod_dvd_prod_of_dvd
      (fun p : ℕ => (p ^ (min (m.factorization p) (n.factorization p) / 2)) ^ 2)
      (fun p : ℕ => p ^ (m.factorization p)) fun p _ => ?_
    rw [← pow_mul]
    exact Nat.pow_dvd_pow p (by omega)
  have hdvd_n : ∀ S : Finset ℕ, S ⊆ m.primeFactors →
      (∏ p ∈ S, p ^ (min (m.factorization p) (n.factorization p) / 2)) ^ 2 ∣ n := by
    intro S hS
    induction S using Finset.cons_induction with
    | empty => simp
    | cons p s hps ih =>
      have hp_m := hS (Finset.mem_cons_self p s)
      have hs_sub : s ⊆ m.primeFactors := fun q hq => hS (Finset.mem_cons_of_mem hq)
      have hp_pr := Nat.prime_of_mem_primeFactors hp_m
      set ep := min (m.factorization p) (n.factorization p) / 2
      set Ps := ∏ q ∈ s, q ^ (min (m.factorization q) (n.factorization q) / 2)
      rw [Finset.prod_cons, mul_pow]
      have hcop : Nat.Coprime ((p ^ ep) ^ 2) (Ps ^ 2) := by
        refine (Nat.Coprime.prod_right fun q hq => ?_).pow 2 2
        have hq_pr := Nat.prime_of_mem_primeFactors (hs_sub hq)
        exact Nat.Coprime.pow _ _ ((hp_pr.coprime_iff_not_dvd).mpr fun hdv =>
          hps (((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hdv) ▸ hq))
      have hdv_p : (p ^ ep) ^ 2 ∣ n := by
        rw [← pow_mul]
        exact (hp_pr.pow_dvd_iff_le_factorization hn).mpr (by dsimp [ep]; omega)
      exact hcop.mul_dvd_of_dvd_of_dvd hdv_p (ih hs_sub)
  have hdvd_m1 : sqRootGcd m n ∣ m :=
    (show sqRootGcd m n ∣ (sqRootGcd m n) ^ 2 by rw [sq]; exact dvd_mul_right _ _).trans hdvd_m
  exact ⟨h1, hdvd_m, hdvd_n m.primeFactors (Finset.Subset.refl _),
    Nat.mem_divisors.mpr ⟨hdvd_m1, hm0⟩⟩

private lemma primePowQuadSublatsUnram1_weight_le {z : ℤ × ℤ} {p a : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hpz1 : ¬ ((p : ℤ) ∣ z.1)) (hz2 : z.2 ≠ 0) :
    quadSublatListWeight (primePowQuadSublatsUnram1 z p a) ≤
      ((((p ^ a).divisors.card : ℝ) ^ 2) *
        ((p ^ (min a (z.2.natAbs.factorization p) / 2) : ℕ) : ℝ)) /
        ((p ^ a : ℕ) : ℝ) := by
  have ha0 : a ≠ 0 := by omega
  have hdiv_pa : (p ^ a).divisors.card = a + 1 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have hpa_pos : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow a p hp.pos
  have hspec := primePowQuadSublatsUnram1_spec hp hpz1 hz2 a
  have hlen : (primePowQuadSublatsUnram1 z p a).length ≤ ((p ^ a).divisors.card) ^ 2 :=
    hspec.2.1
  unfold primePowQuadSublatsUnram1
  simp only [ha0, ↓reduceIte]
  set k := z.2.natAbs.factorization p
  by_cases hle : a ≤ k
  · simp only [hle, ↓reduceIte, Nat.min_eq_left hle]
    unfold quadSublatListWeight
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hpow_eq : p ^ ((a + 1) / 2) * p ^ (a / 2) = p ^ a := by
      rw [← pow_add]; congr 1; omega
    have h1_ge : (1 : ℝ) ≤ (((p ^ a).divisors.card : ℝ) ^ 2) := by
      rw [hdiv_pa]; exact_mod_cast (show 1 ≤ (a + 1) ^ 2 by nlinarith)
    have hdiv_id : (1 : ℝ) / ((p ^ ((a + 1) / 2) : ℕ) : ℝ) =
        ((p ^ (a / 2) : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ) := by
      have hp1 : (0 : ℝ) < ((p ^ ((a + 1) / 2) : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow _ p hp.pos
      rw [div_eq_div_iff hp1.ne' hpa_pos.ne', one_mul]
      rw [mul_comm] at hpow_eq
      exact_mod_cast hpow_eq.symm
    rw [hdiv_id]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (Nat.cast_nonneg _) h1_ge) hpa_pos.le
  · simp only [hle, ↓reduceIte]
    have hlt : k < a := Nat.lt_of_not_ge hle
    rw [Nat.min_eq_right hlt.le]
    by_cases hodd : k % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have h0 : quadSublatListWeight [] = 0 := by simp [quadSublatListWeight]
      rw [h0]
      positivity
    · simp only [hodd, ↓reduceIte]
      set s := k / 2
      set r := a - 2 * s
      have hsr : (s + r) + s = a := by omega
      have hpow_eq : p ^ (s + r) * p ^ s = p ^ a := by
        rw [← pow_add, hsr]
      have hdiv_id : (1 : ℝ) / ((p ^ (s + r) : ℕ) : ℝ) =
          ((p ^ s : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ) := by
        have hp1 : (0 : ℝ) < ((p ^ (s + r) : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow _ p hp.pos
        rw [div_eq_div_iff hp1.ne' hpa_pos.ne', one_mul]
        rw [mul_comm] at hpow_eq
        exact_mod_cast hpow_eq.symm
      set L_roots := (zmodSqrts (z.1 * (z.2 / ((p ^ (2 * s) : ℕ) : ℤ))) (p ^ r)).toList
      let fn : ZMod (p ^ r) → ℕ × (ℤ × ℤ) := fun t =>
        (p ^ (s + r),
          (((t * zmodInvOfCoprime (p ^ r) (z.2 / ((p ^ (2 * s) : ℕ) : ℤ))).val : ℤ),
           ((p ^ s : ℕ) : ℤ)))
      have hlen_roots : L_roots.length ≤ ((p ^ a).divisors.card) ^ 2 := by
        have hlen' := hlen
        unfold primePowQuadSublatsUnram1 at hlen'
        change (if a = 0 then [(1, (1, 0))] else if a ≤ k then [(p ^ ((a + 1) / 2), (1, 0))]
          else if k % 2 = 1 then [] else L_roots.map fn).length ≤ _ at hlen'
        simp only [ha0, hle, hodd, ↓reduceIte, List.length_map] at hlen'
        exact hlen'
      have hsum_const : ∀ (T : Type) (xs : List T) (c : ℝ) (f : T → ℕ × (ℤ × ℤ)),
          (∀ x ∈ xs, (1 : ℝ) / ((f x).1 : ℝ) = c) →
          quadSublatListWeight (xs.map f) = (xs.length : ℝ) * c := by
        intro T xs c f hf
        unfold quadSublatListWeight
        induction xs with
        | nil => simp
        | cons x rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [hf x List.mem_cons_self, ih fun y hy => hf y (List.mem_cons_of_mem _ hy)]
          push_cast; ring
      change quadSublatListWeight (L_roots.map fn) ≤ _
      rw [hsum_const (ZMod (p ^ r)) L_roots (((p ^ s : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ)) fn
        (fun _ _ => hdiv_id)]
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen_roots) (Nat.cast_nonneg _))
        hpa_pos.le

/-- Pointwise bound on `quadSublatWeight z m` in terms of `sqRootGcd m |z₁|` and `sqRootGcd m |z₂|`. -/
theorem quadSublatWeight_le_sqRootGcd {z : ℤ × ℤ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    quadSublatWeight z m ≤
      (((m.divisors.card : ℝ) ^ 2) *
        (sqRootGcd m z.1.natAbs : ℝ) * (sqRootGcd m z.2.natAbs : ℝ)) / (m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hprod_m : (∏ p ∈ m.primeFactors, p ^ (m.factorization p)) = m := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm0
  have hdiv_prod : ∀ S : Finset ℕ, S ⊆ m.primeFactors →
      (∏ p ∈ S, p ^ (m.factorization p)).divisors.card =
        ∏ p ∈ S, (p ^ (m.factorization p)).divisors.card := by
    intro S hS
    induction S using Finset.cons_induction with
    | empty => simp
    | cons p s hps ih =>
      have hp_m := hS (Finset.mem_cons_self p s)
      have hs_sub : s ⊆ m.primeFactors := fun q hq => hS (Finset.mem_cons_of_mem hq)
      have hp_pr := Nat.prime_of_mem_primeFactors hp_m
      have hcop : Nat.Coprime (p ^ (m.factorization p))
          (∏ q ∈ s, q ^ (m.factorization q)) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_pr := Nat.prime_of_mem_primeFactors (hs_sub hq)
        exact Nat.Coprime.pow _ _ ((hp_pr.coprime_iff_not_dvd).mpr fun hdv =>
          hps (((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hdv) ▸ hq))
      rw [Finset.prod_cons, hcop.card_divisors_mul, ih hs_sub, Finset.prod_cons]
  have hcard_eq : m.divisors.card =
      ∏ p ∈ m.primeFactors, (p ^ (m.factorization p)).divisors.card := by
    rw [← hdiv_prod m.primeFactors (Finset.Subset.refl _), hprod_m]
  rw [(quadSublats_spec hz_cop hz1 hz2 hm).2]
  have hpt : ∀ p ∈ m.primeFactors,
      quadSublatListWeight (primePowQuadSublats z p (m.factorization p)) ≤
        ((((p ^ (m.factorization p)).divisors.card : ℝ) ^ 2) *
          ((p ^ (min (m.factorization p) (z.1.natAbs.factorization p) / 2) : ℕ) : ℝ) *
          ((p ^ (min (m.factorization p) (z.2.natAbs.factorization p) / 2) : ℕ) : ℝ)) /
          ((p ^ (m.factorization p) : ℕ) : ℝ) := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have ha1 : 1 ≤ m.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp_pr hm0 (Nat.dvd_of_mem_primeFactors hp)
    unfold primePowQuadSublats
    by_cases hpz1 : (p : ℤ) ∣ z.1
    · simp only [hpz1, ↓reduceIte, quadSublatListWeight_swap]
      have hp_ndvd_z2 : ¬ ((p : ℤ) ∣ z.2) := fun hpz2 => by
        have : p ∣ Int.gcd z.1 z.2 :=
          Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpz1) (Int.ofNat_dvd_left.mp hpz2)
        rw [hz_cop] at this
        exact hp_pr.not_dvd_one this
      have hfac2 : z.2.natAbs.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdv => hp_ndvd_z2 (Int.ofNat_dvd_left.mpr hdv)
      rw [hfac2, Nat.min_zero, Nat.zero_div, pow_zero, Nat.cast_one, mul_one]
      exact primePowQuadSublatsUnram1_weight_le hp_pr ha1 hp_ndvd_z2 hz1
    · simp only [hpz1, ↓reduceIte]
      have hfac1 : z.1.natAbs.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdv => hpz1 (Int.ofNat_dvd_left.mpr hdv)
      rw [hfac1, Nat.min_zero, Nat.zero_div, pow_zero, Nat.cast_one, mul_one]
      exact primePowQuadSublatsUnram1_weight_le hp_pr ha1 hpz1 hz2
  have hprod_le_real : ∀ (S : Finset ℕ) (f₁ f₂ : ℕ → ℝ),
      (∀ p ∈ S, 0 ≤ f₁ p) → (∀ p ∈ S, f₁ p ≤ f₂ p) →
      (∏ p ∈ S, f₁ p) ≤ ∏ p ∈ S, f₂ p := by
    intro S f₁ f₂ hnn hle
    induction S using Finset.cons_induction with
    | empty => simp
    | cons p s hps ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have h1 := hle p (Finset.mem_cons_self p s)
      have h2 := ih (fun q hq => hnn q (Finset.mem_cons_of_mem hq))
        (fun q hq => hle q (Finset.mem_cons_of_mem hq))
      have hs_nn : 0 ≤ ∏ q ∈ s, f₁ q :=
        Finset.prod_nonneg fun q hq => hnn q (Finset.mem_cons_of_mem hq)
      have hp2_nn : 0 ≤ f₂ p := (hnn p (Finset.mem_cons_self p s)).trans h1
      exact mul_le_mul h1 h2 hs_nn hp2_nn
  calc (∏ p ∈ m.primeFactors,
          quadSublatListWeight (primePowQuadSublats z p (m.factorization p)))
      ≤ ∏ p ∈ m.primeFactors,
          (((((p ^ (m.factorization p)).divisors.card : ℝ) ^ 2) *
            ((p ^ (min (m.factorization p) (z.1.natAbs.factorization p) / 2) : ℕ) : ℝ) *
            ((p ^ (min (m.factorization p) (z.2.natAbs.factorization p) / 2) : ℕ) : ℝ)) /
            ((p ^ (m.factorization p) : ℕ) : ℝ)) :=
        hprod_le_real m.primeFactors _ _ (fun _ _ => quadSublatListWeight_nonneg _) hpt
    _ = (((m.divisors.card : ℝ) ^ 2) *
          (sqRootGcd m z.1.natAbs : ℝ) * (sqRootGcd m z.2.natAbs : ℝ)) / (m : ℝ) := by
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            Finset.prod_pow]
        have hm_cast :
            (∏ x ∈ m.primeFactors, ((x ^ (m.factorization x) : ℕ) : ℝ)) = (m : ℝ) := by
          exact_mod_cast hprod_m
        rw [hm_cast, hcard_eq]
        unfold sqRootGcd
        push_cast; rfl

private lemma card_filter_Icc_neg_ne_zero_dvd_le (R : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => t ≠ 0 ∧ (q : ℤ) ∣ t)).card : ℝ) ≤
      (2 * (R : ℝ)) / (q : ℝ) := by
  let K : ℕ := R / q
  let posSet : Finset ℤ := (Finset.Icc 1 K).image fun k : ℕ => (q : ℤ) * (k : ℤ)
  let negSet : Finset ℤ := (Finset.Icc 1 K).image fun k : ℕ => -((q : ℤ) * (k : ℤ))
  have hsub :
      (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => t ≠ 0 ∧ (q : ℤ) ∣ t) ⊆
        posSet ∪ negSet := by
    intro t ht
    obtain ⟨ht_icc, ht_ne, ⟨u, rfl⟩⟩ := Finset.mem_filter.mp ht
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp ht_icc
    have hu_ne : u ≠ 0 := fun hu0 => ht_ne (by simp [hu0])
    have hu_pos : 1 ≤ u.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hu_ne)
    have hqu_le : q * u.natAbs ≤ R := by
      have h1 : |((q : ℤ) * u)| ≤ (R : ℤ) := abs_le.mpr ⟨hlo, hhi⟩
      have h2 : (((q * u.natAbs : ℕ) : ℤ)) ≤ (R : ℤ) := by
        have habs : |((q : ℤ) * u)| = ((q * u.natAbs : ℕ) : ℤ) := by
          rw [← Int.natCast_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
        rwa [habs] at h1
      exact_mod_cast h2
    have hu_le_K : u.natAbs ≤ K := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hqu_le)
    have hu_mem : u.natAbs ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hu_pos, hu_le_K⟩
    rw [Finset.mem_union]
    rcases Int.natAbs_eq u with hu_eq | hu_eq
    · left
      have hEq : (q : ℤ) * (u.natAbs : ℤ) = (q : ℤ) * u := by
        conv_rhs => rw [hu_eq]
      exact Finset.mem_image.mpr ⟨u.natAbs, hu_mem, hEq⟩
    · right
      have hEq : -((q : ℤ) * (u.natAbs : ℤ)) = (q : ℤ) * u := by
        conv_rhs => rw [hu_eq]
        ring
      exact Finset.mem_image.mpr ⟨u.natAbs, hu_mem, hEq⟩
  have hcard_nat :
      ((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => t ≠ 0 ∧ (q : ℤ) ∣ t)).card ≤
        2 * K := by
    calc ((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => t ≠ 0 ∧ (q : ℤ) ∣ t)).card
        ≤ (posSet ∪ negSet).card := Finset.card_le_card hsub
      _ ≤ posSet.card + negSet.card := Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 K).card + (Finset.Icc 1 K).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ K + K := by simp [Nat.card_Icc]
      _ = 2 * K := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [le_div_iff₀ hq_pos]
  have hKq : K * q ≤ R := Nat.div_mul_le_self R q
  have hreal : ((2 * K : ℕ) : ℝ) * (q : ℝ) ≤ 2 * (R : ℝ) := by
    exact_mod_cast (show (2 * K) * q ≤ 2 * R by nlinarith)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_nat) hq_pos.le).trans hreal

/-- **Uniform `z`-Box `quadSublatWeight` Sum Bound**:
For every `m ≥ 1`, every `Z_hi : ℕ`, and every subset `S ⊆ intBox2 Z_hi` of primitive pairs `z`
with `z.1 ≠ 0` and `z.2 ≠ 0`,
`∑ z ∈ S, quadSublatWeight z m ≤ 4 * Z_hi² * (τ(m))⁴ / m`. -/
theorem sum_zBox_quadSublatWeight_le {m : ℕ} (hm : 1 ≤ m) (Z_hi : ℕ)
    {S : Finset (ℤ × ℤ)} (hS_box : S ⊆ intBox2 Z_hi)
    (hS_prim : ∀ z ∈ S, Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0) :
    (∑ z ∈ S, quadSublatWeight z m) ≤
      (4 * ((Z_hi : ℝ) ^ 2) * ((m.divisors.card : ℝ) ^ 4)) / (m : ℝ) := by
  let T : Finset ℤ := (Finset.Icc (-(Z_hi : ℤ)) (Z_hi : ℤ)).filter (fun t : ℤ => t ≠ 0)
  let g : ℤ → ℝ := fun t =>
    ∑ u ∈ m.divisors, if ((u ^ 2 : ℕ) : ℤ) ∣ t then (u : ℝ) else 0
  have hg_nn : ∀ t : ℤ, 0 ≤ g t := fun _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hS_sub : S ⊆ T ×ˢ T := by
    intro z hz
    obtain ⟨hz1_icc, hz2_icc⟩ := Finset.mem_product.mp (hS_box hz)
    obtain ⟨_, hz1, hz2⟩ := hS_prim z hz
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hz1_icc, hz1⟩, Finset.mem_filter.mpr ⟨hz2_icc, hz2⟩⟩
  have hpt : ∀ z ∈ S,
      quadSublatWeight z m ≤ (((m.divisors.card : ℝ) ^ 2) / (m : ℝ)) * (g z.1 * g z.2) := by
    intro z hz
    obtain ⟨hcop, hz1, hz2⟩ := hS_prim z hz
    obtain ⟨_, _, hd1_z, hd1_m⟩ := sqRootGcd_props hm (Int.natAbs_ne_zero.mpr hz1)
    obtain ⟨_, _, hd2_z, hd2_m⟩ := sqRootGcd_props hm (Int.natAbs_ne_zero.mpr hz2)
    have h1_le : (sqRootGcd m z.1.natAbs : ℝ) ≤ g z.1 := by
      have hdv1 : (((sqRootGcd m z.1.natAbs) ^ 2 : ℕ) : ℤ) ∣ z.1 := Int.ofNat_dvd_left.mpr hd1_z
      dsimp [g]
      have hle_sum := Finset.single_le_sum
        (f := fun u : ℕ => if ((u ^ 2 : ℕ) : ℤ) ∣ z.1 then (u : ℝ) else 0)
        (fun _ _ => by split_ifs <;> positivity) hd1_m
      simp only [hdv1, ↓reduceIte] at hle_sum
      exact hle_sum
    have h2_le : (sqRootGcd m z.2.natAbs : ℝ) ≤ g z.2 := by
      have hdv2 : (((sqRootGcd m z.2.natAbs) ^ 2 : ℕ) : ℤ) ∣ z.2 := Int.ofNat_dvd_left.mpr hd2_z
      dsimp [g]
      have hle_sum := Finset.single_le_sum
        (f := fun u : ℕ => if ((u ^ 2 : ℕ) : ℤ) ∣ z.2 then (u : ℝ) else 0)
        (fun _ _ => by split_ifs <;> positivity) hd2_m
      simp only [hdv2, ↓reduceIte] at hle_sum
      exact hle_sum
    calc quadSublatWeight z m
        ≤ (((m.divisors.card : ℝ) ^ 2) *
            (sqRootGcd m z.1.natAbs : ℝ) * (sqRootGcd m z.2.natAbs : ℝ)) / (m : ℝ) :=
          quadSublatWeight_le_sqRootGcd hcop hz1 hz2 hm
      _ = (((m.divisors.card : ℝ) ^ 2) / (m : ℝ)) *
            ((sqRootGcd m z.1.natAbs : ℝ) * (sqRootGcd m z.2.natAbs : ℝ)) := by ring
      _ ≤ (((m.divisors.card : ℝ) ^ 2) / (m : ℝ)) * (g z.1 * g z.2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1_le h2_le (Nat.cast_nonneg _) (hg_nn z.1))
            (by positivity)
  have hsum_T : (∑ t ∈ T, g t) ≤ 2 * (Z_hi : ℝ) * (m.divisors.card : ℝ) := by
    dsimp [g]
    rw [Finset.sum_comm]
    have hu_le : ∀ u ∈ m.divisors,
        (∑ t ∈ T, if ((u ^ 2 : ℕ) : ℤ) ∣ t then (u : ℝ) else 0) ≤ 2 * (Z_hi : ℝ) := by
      intro u hu
      have hu1 : 1 ≤ u := Nat.pos_of_mem_divisors hu
      have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
      have hu2_pos : 1 ≤ u ^ 2 := Nat.one_le_pow 2 u hu1
      have hfilt_eq :
          T.filter (fun t : ℤ => ((u ^ 2 : ℕ) : ℤ) ∣ t) =
            (Finset.Icc (-(Z_hi : ℤ)) (Z_hi : ℤ)).filter
              (fun t : ℤ => t ≠ 0 ∧ ((u ^ 2 : ℕ) : ℤ) ∣ t) := by
        dsimp [T]; rw [Finset.filter_filter]
      rw [← Finset.sum_filter, hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
      calc (u : ℝ) *
            (((Finset.Icc (-(Z_hi : ℤ)) (Z_hi : ℤ)).filter
              (fun t : ℤ => t ≠ 0 ∧ ((u ^ 2 : ℕ) : ℤ) ∣ t)).card : ℝ)
          ≤ (u : ℝ) * ((2 * (Z_hi : ℝ)) / ((u ^ 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (card_filter_Icc_neg_ne_zero_dvd_le Z_hi hu2_pos) hu_pos.le
        _ = (2 * (Z_hi : ℝ)) / (u : ℝ) := by
            push_cast; field_simp [hu_pos.ne']
        _ ≤ (2 * (Z_hi : ℝ)) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one (by exact_mod_cast hu1)
        _ = 2 * (Z_hi : ℝ) := div_one _
    calc (∑ u ∈ m.divisors, ∑ t ∈ T, if ((u ^ 2 : ℕ) : ℤ) ∣ t then (u : ℝ) else 0)
        ≤ ∑ _u ∈ m.divisors, (2 * (Z_hi : ℝ)) := Finset.sum_le_sum hu_le
      _ = 2 * (Z_hi : ℝ) * (m.divisors.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc (∑ z ∈ S, quadSublatWeight z m)
      ≤ ∑ z ∈ S, (((m.divisors.card : ℝ) ^ 2) / (m : ℝ)) * (g z.1 * g z.2) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ z ∈ T ×ˢ T, (((m.divisors.card : ℝ) ^ 2) / (m : ℝ)) * (g z.1 * g z.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun z _ _ =>
          mul_nonneg (by positivity) (mul_nonneg (hg_nn z.1) (hg_nn z.2))
    _ = (((m.divisors.card : ℝ) ^ 2) / (m : ℝ)) * ((∑ t ∈ T, g t) * (∑ t ∈ T, g t)) := by
        rw [← Finset.mul_sum, Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (((m.divisors.card : ℝ) ^ 2) / (m : ℝ)) *
          ((2 * (Z_hi : ℝ) * (m.divisors.card : ℝ)) *
            (2 * (Z_hi : ℝ) * (m.divisors.card : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsum_T hsum_T
            (Finset.sum_nonneg fun t _ => hg_nn t) (by positivity))
          (by positivity)
    _ = (4 * ((Z_hi : ℝ) ^ 2) * ((m.divisors.card : ℝ) ^ 4)) / (m : ℝ) := by ring

/-- A positive natural number `m ≥ 1` is squarefull (`2`-full) if every prime divisor of `m`
appears with multiplicity `≥ 2`. -/
def IsSquarefullNat (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ p ∈ m.primeFactors, 2 ≤ m.factorization p

lemma isSquarefullNat_sqfullPart {m : ℕ} (hm : 1 ≤ m) :
    IsSquarefullNat (sqfullPart m) := by
  obtain ⟨_, hpos2, _, _, _, hsqfull⟩ := sqfreeUnitary_sqfullPart_props hm
  exact ⟨hpos2, hsqfull⟩

private def sqfullA (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors,
    p ^ ((m.factorization p - (if m.factorization p % 2 = 1 then 3 else 0)) / 2)

private def sqfullB (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors,
    p ^ (if m.factorization p % 2 = 1 then 1 else 0)

private lemma sqfullAB_props {m : ℕ} (hm : IsSquarefullNat m) :
    1 ≤ sqfullA m ∧ sqfullA m ≤ m ∧
      1 ≤ sqfullB m ∧ sqfullB m ≤ m ∧
      (sqfullA m) ^ 2 * (sqfullB m) ^ 3 = m := by
  obtain ⟨hm1, hsqf⟩ := hm
  have hm0 : m ≠ 0 := by omega
  have hprod_m : (∏ p ∈ m.primeFactors, p ^ (m.factorization p)) = m := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm0
  have ha1 : 1 ≤ sqfullA m :=
    Finset.one_le_prod fun p hp =>
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have hb1 : 1 ≤ sqfullB m :=
    Finset.one_le_prod fun p hp =>
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have heq : (sqfullA m) ^ 2 * (sqfullB m) ^ 3 = m := by
    unfold sqfullA sqfullB
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    conv_rhs => rw [← hprod_m]
    refine Finset.prod_congr rfl fun p hp => ?_
    have he2 : 2 ≤ m.factorization p := hsqf p hp
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    split_ifs with hodd <;> omega
  have ha_le : sqfullA m ≤ m := by
    have ha_dvd : sqfullA m ∣ m := by
      conv_rhs => rw [← heq]
      rw [sq]
      exact (dvd_mul_right (sqfullA m) (sqfullA m)).trans (dvd_mul_right _ _)
    exact Nat.le_of_dvd hm1 ha_dvd
  have hb_le : sqfullB m ≤ m := by
    have hb_dvd : sqfullB m ∣ m := by
      conv_rhs => rw [← heq]
      have : sqfullB m ∣ (sqfullB m) ^ 3 := dvd_pow_self _ (by omega)
      exact this.trans (dvd_mul_left _ _)
    exact Nat.le_of_dvd hm1 hb_dvd
  exact ⟨ha1, ha_le, hb1, hb_le, heq⟩

/-- **Bateman–Grosswald Squarefull Tail Sum Bound**:
For every `1 ≤ M` and `1 ≤ N`, summing `(τ(m₂))⁴ / m₂` over squarefull `m₂ ∈ [M, N]` is bounded by
`3 * divisorsPow16Const * (1 + log N) / M^{1/4}`. -/
theorem sum_sqfull_divisors_pow4_div_le {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    (∑ m₂ ∈ (Finset.Icc M N).filter IsSquarefullNat,
        ((m₂.divisors.card : ℝ) ^ 4) / (m₂ : ℝ)) ≤
      (3 * divisorsPow16Const * (1 + Real.log (N : ℝ))) /
        Real.sqrt (Real.sqrt (M : ℝ)) := by
  have hC1 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hqM_pos : 0 < Real.sqrt (Real.sqrt (M : ℝ)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hM_pos)
  have hpow4 : ∀ n : ℕ, 1 ≤ n →
      ((n.divisors.card : ℝ) ^ 4) ≤ divisorsPow16Const * Real.sqrt (Real.sqrt (n : ℝ)) := by
    intro n hn
    have h16 : ((n.divisors.card : ℝ) ^ 16) ≤ divisorsPow16Const * (n : ℝ) :=
      (exists_divisors_pow_le_real 16 (by omega)).choose_spec.2 n hn
    set q := Real.sqrt (Real.sqrt (n : ℝ))
    have hq4 : q ^ 4 = (n : ℝ) := by
      have h2 : q ^ 4 = (q ^ 2) ^ 2 := by ring
      rw [h2, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg n)]
    have hC4 : divisorsPow16Const ≤ divisorsPow16Const ^ 4 := by
      simpa using pow_le_pow_right₀ hC1 (by omega : 1 ≤ 4)
    have hp4 : (((n.divisors.card : ℝ) ^ 4) ^ 4) ≤ (divisorsPow16Const * q) ^ 4 := by
      calc (((n.divisors.card : ℝ) ^ 4) ^ 4) = ((n.divisors.card : ℝ) ^ 16) := by ring
        _ ≤ divisorsPow16Const * (n : ℝ) := h16
        _ ≤ (divisorsPow16Const ^ 4) * (q ^ 4) := by
            rw [hq4]; exact mul_le_mul_of_nonneg_right hC4 (Nat.cast_nonneg n)
        _ = (divisorsPow16Const * q) ^ 4 := by ring
    exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (by positivity) hp4
  let S_sqf : Finset ℕ := (Finset.Icc M N).filter IsSquarefullNat
  let termAB : ℕ × ℕ → ℝ := fun ab =>
    ((1 : ℝ) / (ab.1 : ℝ)) * ((1 : ℝ) / ((ab.2 : ℝ) * Real.sqrt (ab.2 : ℝ)))
  have hpt : ∀ m₂ ∈ S_sqf,
      ((m₂.divisors.card : ℝ) ^ 4) / (m₂ : ℝ) ≤
        (divisorsPow16Const / Real.sqrt (Real.sqrt (M : ℝ))) *
          termAB (sqfullA m₂, sqfullB m₂) := by
    intro m₂ hm₂
    obtain ⟨hm₂_icc, hsqf⟩ := Finset.mem_filter.mp hm₂
    obtain ⟨hMm₂, _⟩ := Finset.mem_Icc.mp hm₂_icc
    obtain ⟨ha1, _, hb1, _, hab_eq⟩ := sqfullAB_props hsqf
    have hm₂1 : 1 ≤ m₂ := hM.trans hMm₂
    have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast hm₂1
    set q := Real.sqrt (Real.sqrt (m₂ : ℝ))
    have hq_pos : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hm₂_pos)
    have hq_ge : Real.sqrt (Real.sqrt (M : ℝ)) ≤ q :=
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast hMm₂))
    have hm₂_q : (m₂ : ℝ) = (q ^ 2) * Real.sqrt (m₂ : ℝ) := by
      dsimp [q]
      rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.mul_self_sqrt hm₂_pos.le]
    have hsqrt_ab : Real.sqrt (m₂ : ℝ) =
        (sqfullA m₂ : ℝ) * (sqfullB m₂ : ℝ) * Real.sqrt (sqfullB m₂ : ℝ) := by
      have hcast : (m₂ : ℝ) =
          ((sqfullA m₂ : ℝ) * (sqfullB m₂ : ℝ)) ^ 2 * (sqfullB m₂ : ℝ) := by
        conv_lhs => rw [← hab_eq]
        push_cast; ring
      rw [hcast, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity), mul_assoc]
    calc ((m₂.divisors.card : ℝ) ^ 4) / (m₂ : ℝ)
        ≤ (divisorsPow16Const * q) / (m₂ : ℝ) :=
          div_le_div_of_nonneg_right (hpow4 m₂ hm₂1) hm₂_pos.le
      _ = divisorsPow16Const / (q * Real.sqrt (m₂ : ℝ)) := by
          conv_lhs => rw [hm₂_q]
          field_simp [hq_pos.ne', (Real.sqrt_pos.mpr hm₂_pos).ne']
      _ ≤ divisorsPow16Const / (Real.sqrt (Real.sqrt (M : ℝ)) * Real.sqrt (m₂ : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hq_ge (Real.sqrt_nonneg _))
      _ = (divisorsPow16Const / Real.sqrt (Real.sqrt (M : ℝ))) *
            termAB (sqfullA m₂, sqfullB m₂) := by
          dsimp [termAB]
          rw [hsqrt_ab]
          have ha_pos : (0 : ℝ) < (sqfullA m₂ : ℝ) := by exact_mod_cast ha1
          have hb_pos : (0 : ℝ) < (sqfullB m₂ : ℝ) := by exact_mod_cast hb1
          field_simp [hqM_pos.ne', ha_pos.ne', hb_pos.ne', (Real.sqrt_pos.mpr hb_pos).ne']
  have hinj : Set.InjOn (fun m₂ : ℕ => (sqfullA m₂, sqfullB m₂)) (S_sqf : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 := (sqfullAB_props (Finset.mem_filter.mp hm₁).2).2.2.2.2
    have h2 := (sqfullAB_props (Finset.mem_filter.mp hm₂).2).2.2.2.2
    obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj heq
    rw [← h1, ← h2, ha_eq, hb_eq]
  have himg_sub : S_sqf.image (fun m₂ => (sqfullA m₂, sqfullB m₂)) ⊆
      Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
    intro ab hab
    obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hab
    obtain ⟨hm₂_icc, hsqf⟩ := Finset.mem_filter.mp hm₂
    have hm₂N : m₂ ≤ N := (Finset.mem_Icc.mp hm₂_icc).2
    obtain ⟨ha1, ha_m, hb1, hb_m, _⟩ := sqfullAB_props hsqf
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha1, ha_m.trans hm₂N⟩,
       Finset.mem_Icc.mpr ⟨hb1, hb_m.trans hm₂N⟩⟩
  have hsum_ab :
      (∑ m₂ ∈ S_sqf, termAB (sqfullA m₂, sqfullB m₂)) ≤ 3 * (1 + Real.log (N : ℝ)) := by
    rw [← Finset.sum_image hinj]
    calc (∑ ab ∈ S_sqf.image (fun m₂ => (sqfullA m₂, sqfullB m₂)), termAB ab)
        ≤ ∑ ab ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, termAB ab :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun ab _ _ => by
            dsimp [termAB]; positivity
      _ = (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ)) *
            (∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ))) := by
          dsimp [termAB]; rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ (1 + Real.log (N : ℝ)) * 3 :=
          mul_le_mul (harmonic_Icc_le_one_add_log hN) (sum_inv_mul_sqrt_le_three N)
            (Finset.sum_nonneg fun _ _ => by positivity)
            (by have := Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ)); linarith)
      _ = 3 * (1 + Real.log (N : ℝ)) := by ring
  calc (∑ m₂ ∈ S_sqf, ((m₂.divisors.card : ℝ) ^ 4) / (m₂ : ℝ))
      ≤ ∑ m₂ ∈ S_sqf,
          (divisorsPow16Const / Real.sqrt (Real.sqrt (M : ℝ))) *
            termAB (sqfullA m₂, sqfullB m₂) :=
        Finset.sum_le_sum hpt
    _ = (divisorsPow16Const / Real.sqrt (Real.sqrt (M : ℝ))) *
          (∑ m₂ ∈ S_sqf, termAB (sqfullA m₂, sqfullB m₂)) := by
        rw [← Finset.mul_sum]
    _ ≤ (divisorsPow16Const / Real.sqrt (Real.sqrt (M : ℝ))) *
          (3 * (1 + Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_ab (by positivity)
    _ = (3 * divisorsPow16Const * (1 + Real.log (N : ℝ))) /
          Real.sqrt (Real.sqrt (M : ℝ)) := by ring

end TruthMines.FanoThreefold43Manin

end
