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

end TruthMines.FanoThreefold43Manin

end
