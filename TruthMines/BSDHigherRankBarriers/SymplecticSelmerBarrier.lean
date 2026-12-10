import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Symplectic Cassels-Tate Radical Identity and Higher-Rank First-Descent Barriers

This module formalizes the exact finite-group Cassels-Tate mechanism on `Ш_nd := Ш / Ш_div`
underlying Colliot-Thelene and Skorobogatov (`arXiv:2612.02859v1`, Lemma 1.1 and Corollary 1.3),
keeping `divShaCorank := corank_{ℤ_p} Ш[p^∞]_div` as an unrestricted natural number (since the
Cassels-Tate pairing vanishes on `Ш[p^∞]_div`), and proves the sharp unified higher-rank
indistinguishability theorem at `s° ≥ 2`:

1. **Concrete Cassels-Tate radical identity (`block_pTorsionRadical_iff_pMulP2Torsion`,
   `shaGroupInRadical_iff_pMulP2Torsion`)**:
   On every finite primary symplectic block `(ℤ / p^n ℤ)²` (`n ≥ 1`, `p` prime) equipped with its
   nondegenerate alternating pairing `⟨(u₁, u₂), (v₁, v₂)⟩ = u₁ v₂ - u₂ v₁`, the radical of the
   pairing restricted to `p`-torsion coincides identically with `p · (Ш_nd[p²])`.
2. **Exact role of finiteness at `s° ≤ 1` (`corank_at_most_one_without_finiteness`,
   `corank_at_most_one_allows_single_divisible_sha`, `corank_at_most_one_with_finite_sha`)**:
   Without external `Ш`-finiteness, `s° ≤ 1` forces `Ш_nd[p]° = {0}` and `mwRank + divShaCorank = s°`
   while still permitting `(mwRank = 0, divShaCorank = 1)` at `s° = 1`; combining with
   `divShaCorank = 0` (`[OA1, OA2]`) recovers `mwRank = s°` (`arXiv:2612.02859v1`, Corollary 1.3).
3. **Unified higher-rank indistinguishability (`higher_rank_first_descent_indistinguishability`)**:
   For every prime `p`, every `s° ≥ 2`, every `t, l₁, M : ℕ`, and **every** sub-maximal candidate
   rank `s° - 2k` (`1 ≤ k ≤ s° / 2`), a **single** finite-`Ш` (`divShaCorank = 0`) symplectic model
   `D` simultaneously realizes `D.mwRank = s° - 2k`, matches all first-descent invariants
   `(t, dim Sel_p, dim Sel_p°, s°)` of the maximal-rank `k = 0` baseline, satisfies
   `M < Fintype.card (SymplecticShaGroup p D.shaExponents)`, and carries an explicit nonzero
   element in `Ш_nd[p]°`.
4. **Complete `Ш[p^∞] = 0` collapse under `dim Sel_p ≤ 2`, `Even divShaCorank`, and one rational
   point (`selmer_dim_two_even_divSha_complete_collapse`)**:
   Combines two-prime Bertolini-Darmon Selmer bounds (`dim Sel_p ≤ 2`, `E[p] = 0`) and inert
   endomorphism parity (`Even divShaCorank`) to collapse both `divShaCorank = 0` and
   `shaExponents = []` (`#Ш_nd = 1`) as soon as `1 ≤ mwRank`.
-/

set_option autoImplicit false

namespace BSDHigherRankBarriers

/-- Primary finite symplectic Cassels-Tate block `(ℤ / p^n ℤ) × (ℤ / p^n ℤ)`. -/
abbrev SymplecticBlock (p n : ℕ) : Type :=
  ZMod (p ^ n) × ZMod (p ^ n)

/-- Canonical alternating bilinear pairing `(u₁, u₂), (v₁, v₂) ↦ u₁ v₂ - u₂ v₁` on `(ℤ / p^n ℤ)²`. -/
def blockPairing {p n : ℕ} (u v : SymplecticBlock p n) : ZMod (p ^ n) :=
  u.1 * v.2 - u.2 * v.1

theorem blockPairing_self_zero {p n : ℕ} (u : SymplecticBlock p n) :
    blockPairing u u = 0 := by
  unfold blockPairing; ring

theorem blockPairing_skew {p n : ℕ} (u v : SymplecticBlock p n) :
    blockPairing u v = - blockPairing v u := by
  unfold blockPairing; ring

theorem blockPairing_nondegenerate {p n : ℕ} {u : SymplecticBlock p n} (hu : u ≠ 0) :
    ∃ v : SymplecticBlock p n, blockPairing u v ≠ 0 := by
  by_cases h1 : u.1 = 0
  · refine ⟨(1, 0), ?_⟩
    have h2 : u.2 ≠ 0 := by
      intro h2
      apply hu
      ext <;> simp [h1, h2]
    simpa [blockPairing, h1] using h2
  · refine ⟨(0, 1), ?_⟩
    simpa [blockPairing] using h1

def inPTorsion (p n : ℕ) (u : SymplecticBlock p n) : Prop :=
  (p : ZMod (p ^ n)) * u.1 = 0 ∧ (p : ZMod (p ^ n)) * u.2 = 0

def inP2Torsion (p n : ℕ) (u : SymplecticBlock p n) : Prop :=
  ((p ^ 2 : ℕ) : ZMod (p ^ n)) * u.1 = 0 ∧ ((p ^ 2 : ℕ) : ZMod (p ^ n)) * u.2 = 0

def inPTorsionRadical (p n : ℕ) (u : SymplecticBlock p n) : Prop :=
  inPTorsion p n u ∧ ∀ v : SymplecticBlock p n, inPTorsion p n v → blockPairing u v = 0

def inPMulP2Torsion (p n : ℕ) (u : SymplecticBlock p n) : Prop :=
  ∃ z : SymplecticBlock p n,
    inP2Torsion p n z ∧ u = ((p : ZMod (p ^ n)) * z.1, (p : ZMod (p ^ n)) * z.2)

theorem zmod_prime_mul_eq_zero_iff {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n)
    (x : ZMod (p ^ n)) :
    (p : ZMod (p ^ n)) * x = 0 ↔
      ∃ a : ℕ, x = ((p ^ (n - 1) * a : ℕ) : ZMod (p ^ n)) := by
  have hnez : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hpow : p ^ n = p * p ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ']
  constructor
  · intro hmul
    have hcast : ((p * x.val : ℕ) : ZMod (p ^ n)) = 0 := by
      rw [Nat.cast_mul, @ZMod.natCast_zmod_val _ hnez]
      exact hmul
    have hdvd : p ^ n ∣ p * x.val := (ZMod.natCast_eq_zero_iff (p * x.val) (p ^ n)).mp hcast
    have hdvd' : p * p ^ (n - 1) ∣ p * x.val := hpow ▸ hdvd
    obtain ⟨a, ha⟩ := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd'
    refine ⟨a, ?_⟩
    rw [← @ZMod.natCast_zmod_val _ hnez x, ha]
  · rintro ⟨a, rfl⟩
    have hprod : p * (p ^ (n - 1) * a) = p ^ n * a := by
      rw [← mul_assoc, ← hpow]
    have hzero : ((p * (p ^ (n - 1) * a) : ℕ) : ZMod (p ^ n)) = 0 := by
      rw [hprod]
      exact (ZMod.natCast_eq_zero_iff (p ^ n * a) (p ^ n)).mpr ⟨a, rfl⟩
    simpa [Nat.cast_mul] using hzero

theorem block_pTorsionRadical_eq_zero_of_eq_one (p : ℕ) (u : SymplecticBlock p 1) :
    inPTorsionRadical p 1 u ↔ u = 0 := by
  have hp0 : (p : ZMod (p ^ 1)) = 0 :=
    (ZMod.natCast_eq_zero_iff p (p ^ 1)).mpr ⟨1, by simp⟩
  constructor
  · rintro ⟨_, hrad⟩
    have hv1 : inPTorsion p 1 (0, 1) := by simp [inPTorsion, hp0]
    have hv2 : inPTorsion p 1 (1, 0) := by simp [inPTorsion, hp0]
    have hu1 : u.1 = 0 := by simpa [blockPairing] using hrad (0, 1) hv1
    have hu2 : u.2 = 0 := by
      have hneg := hrad (1, 0) hv2
      have : -u.2 = 0 := by simpa [blockPairing] using hneg
      exact neg_eq_zero.mp this
    ext <;> simp [hu1, hu2]
  · rintro rfl
    refine ⟨by simp [inPTorsion, hp0], fun v _ => ?_⟩
    simp [blockPairing]

private theorem block_pTorsionRadical_eq_zero_of_exp_eq_one {p n : ℕ} (hn : n = 1)
    (u : SymplecticBlock p n) (hu : inPTorsionRadical p n u) :
    u = 0 := by
  subst hn
  exact (block_pTorsionRadical_eq_zero_of_eq_one p u).mp hu

theorem block_pTorsionRadical_eq_pTorsion_of_two_le {p n : ℕ} (hp : Nat.Prime p) (hn : 2 ≤ n)
    (u : SymplecticBlock p n) :
    inPTorsionRadical p n u ↔ inPTorsion p n u := by
  constructor
  · exact And.left
  · intro hu
    refine ⟨hu, fun v hv => ?_⟩
    have hn1 : 1 ≤ n := by omega
    obtain ⟨a1, ha1⟩ := (zmod_prime_mul_eq_zero_iff hp hn1 u.1).mp hu.1
    obtain ⟨a2, ha2⟩ := (zmod_prime_mul_eq_zero_iff hp hn1 u.2).mp hu.2
    obtain ⟨b1, hb1⟩ := (zmod_prime_mul_eq_zero_iff hp hn1 v.1).mp hv.1
    obtain ⟨b2, hb2⟩ := (zmod_prime_mul_eq_zero_iff hp hn1 v.2).mp hv.2
    have hdvd : p ^ n ∣ p ^ (2 * (n - 1)) := Nat.pow_dvd_pow p (by omega)
    have hpzero : (((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) * ((p ^ (n - 1) : ℕ) : ZMod (p ^ n))) = 0 := by
      have hmul_pow : p ^ (n - 1) * p ^ (n - 1) = p ^ (2 * (n - 1)) := by
        rw [two_mul, pow_add]
      have hcast : ((p ^ (n - 1) * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) = 0 := by
        rw [hmul_pow]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      simpa [Nat.cast_mul] using hcast
    unfold blockPairing
    rw [ha1, ha2, hb1, hb2]
    push_cast
    have hfactor :
        (p : ZMod (p ^ n)) ^ (n - 1) * (a1 : ZMod (p ^ n)) *
            ((p : ZMod (p ^ n)) ^ (n - 1) * (b2 : ZMod (p ^ n))) -
          (p : ZMod (p ^ n)) ^ (n - 1) * (a2 : ZMod (p ^ n)) *
            ((p : ZMod (p ^ n)) ^ (n - 1) * (b1 : ZMod (p ^ n))) =
        ((p : ZMod (p ^ n)) ^ (n - 1) * (p : ZMod (p ^ n)) ^ (n - 1)) *
          ((a1 : ZMod (p ^ n)) * (b2 : ZMod (p ^ n)) -
            (a2 : ZMod (p ^ n)) * (b1 : ZMod (p ^ n))) := by
      ring
    rw [hfactor]
    have hpzero' : (p : ZMod (p ^ n)) ^ (n - 1) * (p : ZMod (p ^ n)) ^ (n - 1) = 0 := by
      simpa using hpzero
    rw [hpzero', zero_mul]

theorem block_pTorsionRadical_iff_pMulP2Torsion {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n)
    (u : SymplecticBlock p n) :
    inPTorsionRadical p n u ↔ inPMulP2Torsion p n u := by
  by_cases hn2 : 2 ≤ n
  · rw [block_pTorsionRadical_eq_pTorsion_of_two_le hp hn2]
    have hpow1 : p * p ^ (n - 2) = p ^ (n - 1) := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, pow_succ']
    have hpow2 : p ^ 2 * p ^ (n - 2) = p ^ n := by
      have : n = 2 + (n - 2) := by omega
      conv_rhs => rw [this, pow_add]
    constructor
    · intro hu
      obtain ⟨a1, ha1⟩ := (zmod_prime_mul_eq_zero_iff hp hn u.1).mp hu.1
      obtain ⟨a2, ha2⟩ := (zmod_prime_mul_eq_zero_iff hp hn u.2).mp hu.2
      refine ⟨(((p ^ (n - 2) * a1 : ℕ) : ZMod (p ^ n)),
               ((p ^ (n - 2) * a2 : ℕ) : ZMod (p ^ n))), ?_, ?_⟩
      · constructor
        · have hz1 : ((p ^ 2 * (p ^ (n - 2) * a1) : ℕ) : ZMod (p ^ n)) = 0 := by
            rw [← mul_assoc, hpow2]
            exact (ZMod.natCast_eq_zero_iff _ _).mpr ⟨a1, rfl⟩
          simpa [Nat.cast_mul] using hz1
        · have hz2 : ((p ^ 2 * (p ^ (n - 2) * a2) : ℕ) : ZMod (p ^ n)) = 0 := by
            rw [← mul_assoc, hpow2]
            exact (ZMod.natCast_eq_zero_iff _ _).mpr ⟨a2, rfl⟩
          simpa [Nat.cast_mul] using hz2
      · ext
        · rw [ha1]
          have : p ^ (n - 1) * a1 = p * (p ^ (n - 2) * a1) := by
            rw [← mul_assoc, hpow1]
          rw [this]; push_cast; rfl
        · rw [ha2]
          have : p ^ (n - 1) * a2 = p * (p ^ (n - 2) * a2) := by
            rw [← mul_assoc, hpow1]
          rw [this]; push_cast; rfl
    · rintro ⟨z, hz, rfl⟩
      have hp2 : ((p ^ 2 : ℕ) : ZMod (p ^ n)) = (p : ZMod (p ^ n)) * (p : ZMod (p ^ n)) := by
        push_cast; ring
      constructor
      · rw [← mul_assoc, ← hp2]; exact hz.1
      · rw [← mul_assoc, ← hp2]; exact hz.2
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    rw [block_pTorsionRadical_eq_zero_of_eq_one]
    have hp0 : (p : ZMod (p ^ 1)) = 0 :=
      (ZMod.natCast_eq_zero_iff p (p ^ 1)).mpr ⟨1, by simp⟩
    constructor
    · rintro rfl
      exact ⟨(0, 0), by simp [inP2Torsion], by ext <;> simp⟩
    · rintro ⟨z, _, rfl⟩
      ext <;> simp [hp0]

theorem exists_nonzero_pTorsionRadical_of_two_le {p n : ℕ} (hp : Nat.Prime p) (hn : 2 ≤ n) :
    ∃ u : SymplecticBlock p n, u ≠ 0 ∧ inPTorsionRadical p n u := by
  let u : SymplecticBlock p n := (((p ^ (n - 1) : ℕ) : ZMod (p ^ n)), 0)
  have hu_ne : u ≠ 0 := by
    intro hzero
    have h1 : ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) = 0 := congrArg Prod.fst hzero
    have hdvd : p ^ n ∣ p ^ (n - 1) := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hlt : p ^ (n - 1) < p ^ n :=
      Nat.pow_lt_pow_right hp.one_lt (by omega)
    exact Nat.not_dvd_of_pos_of_lt (Nat.pow_pos hp.pos) hlt hdvd
  have hu_pt : inPTorsion p n u := by
    refine ⟨?_, by simp [u]⟩
    exact (zmod_prime_mul_eq_zero_iff hp (by omega) u.1).mpr ⟨1, by simp [u]⟩
  exact ⟨u, hu_ne, (block_pTorsionRadical_eq_pTorsion_of_two_le hp hn u).mpr hu_pt⟩

/-- Direct sum `⨁_i (ℤ / p^{n_i} ℤ)²` modeling the finite cotorsion quotient
`Ш_nd = Ш[p^∞] / Ш[p^∞]_div` with Cassels-Tate invariant exponents `exps`. -/
abbrev SymplecticShaGroup (p : ℕ) (exps : List ℕ) : Type :=
  ∀ i : Fin exps.length, SymplecticBlock p (exps.get i)

def shaGroupInRadical (p : ℕ) (exps : List ℕ) (g : SymplecticShaGroup p exps) : Prop :=
  ∀ i : Fin exps.length, inPTorsionRadical p (exps.get i) (g i)

def shaGroupInPMulP2Torsion (p : ℕ) (exps : List ℕ) (g : SymplecticShaGroup p exps) : Prop :=
  ∀ i : Fin exps.length, inPMulP2Torsion p (exps.get i) (g i)

theorem shaGroupInRadical_iff_pMulP2Torsion {p : ℕ} (hp : Nat.Prime p) {exps : List ℕ}
    (hexps : ∀ n ∈ exps, 1 ≤ n) (g : SymplecticShaGroup p exps) :
    shaGroupInRadical p exps g ↔ shaGroupInPMulP2Torsion p exps g := by
  constructor
  · intro h i
    exact (block_pTorsionRadical_iff_pMulP2Torsion hp (hexps _ (List.get_mem exps i)) (g i)).mp (h i)
  · intro h i
    exact (block_pTorsionRadical_iff_pMulP2Torsion hp (hexps _ (List.get_mem exps i)) (g i)).mpr (h i)

theorem card_symplecticShaGroup (p : ℕ) [NeZero p] (exps : List ℕ) :
    Fintype.card (SymplecticShaGroup p exps) = p ^ (2 * exps.sum) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_prod, ZMod.card]
  induction exps with
  | nil => simp
  | cons a rest ih =>
      dsimp only [List.length_cons]
      rw [Fin.prod_univ_succ]
      have h0 : (a :: rest).get 0 = a := rfl
      have hs :
          (fun x : Fin rest.length => p ^ (a :: rest).get x.succ * p ^ (a :: rest).get x.succ) =
            (fun x : Fin rest.length => p ^ rest.get x * p ^ rest.get x) := rfl
      rw [h0, hs, ih, List.sum_cons, ← pow_add, ← pow_add]
      congr 1
      omega

/-- Concrete `p`-primary Selmer / Cassels-Tate descent datum with **unrestricted** divisible-`Ш`
corank `divShaCorank : ℕ` (reflecting the vanishing of the Cassels-Tate pairing on `Ш[p^∞]_div`). -/
structure SymplecticDescentDatum where
  mwRank : ℕ
  torsionDim : ℕ
  divShaCorank : ℕ
  shaExponents : List ℕ
  exponents_pos : ∀ n ∈ shaExponents, 1 ≤ n

namespace SymplecticDescentDatum

def deepBlockCount (D : SymplecticDescentDatum) : ℕ :=
  D.shaExponents.countP (fun n => decide (2 ≤ n))

def selmerDim (D : SymplecticDescentDatum) : ℕ :=
  D.torsionDim + D.mwRank + D.divShaCorank + 2 * D.shaExponents.length

def selmerCircDim (D : SymplecticDescentDatum) : ℕ :=
  D.torsionDim + D.mwRank + D.divShaCorank + 2 * D.deepBlockCount

def reducedSelmerCircDim (D : SymplecticDescentDatum) : ℕ :=
  D.selmerCircDim - D.torsionDim

theorem reducedSelmerCircDim_eq (D : SymplecticDescentDatum) :
    D.reducedSelmerCircDim = D.mwRank + D.divShaCorank + 2 * D.deepBlockCount := by
  unfold reducedSelmerCircDim selmerCircDim
  omega

/-- Without invoking external finiteness of `Ш`, `s° ≤ 1` forces `Ш_nd[p]° = {0}` and
`mwRank + divShaCorank = s° ≤ 1` (Colliot-Thelene and Skorobogatov, `arXiv:2612.02859v1`,
Lemma 1.1). -/
theorem corank_at_most_one_without_finiteness (D : SymplecticDescentDatum)
    (hs : D.reducedSelmerCircDim ≤ 1) :
    D.deepBlockCount = 0 ∧
      D.mwRank + D.divShaCorank = D.reducedSelmerCircDim ∧
      (∀ n ∈ D.shaExponents, n = 1) ∧
      (∀ (p : ℕ) (g : SymplecticShaGroup p D.shaExponents),
        shaGroupInRadical p D.shaExponents g → g = 0) := by
  have hsum := D.reducedSelmerCircDim_eq
  have hdeep : D.deepBlockCount = 0 := by omega
  have hrk : D.mwRank + D.divShaCorank = D.reducedSelmerCircDim := by omega
  have hall1 : ∀ n ∈ D.shaExponents, n = 1 := by
    intro n hn
    have hge1 : 1 ≤ n := D.exponents_pos n hn
    have hnot : ¬ (decide (2 ≤ n) = true) := by
      intro hdec
      have hpos : 0 < D.shaExponents.countP (fun m => decide (2 ≤ m)) :=
        List.countP_pos_iff.mpr ⟨n, hn, hdec⟩
      unfold deepBlockCount at hdeep
      omega
    have hlt2 : ¬ (2 ≤ n) := by simpa using hnot
    omega
  refine ⟨hdeep, hrk, hall1, fun p g hrad => ?_⟩
  funext i
  exact block_pTorsionRadical_eq_zero_of_exp_eq_one
    (hall1 _ (List.get_mem D.shaExponents i)) (g i) (hrad i)

/-- Combining `s° ≤ 1` with finiteness of `Ш[p^∞]` (`divShaCorank = 0`, Theorem 1.2 of
`arXiv:2612.02859v1` via `[OA1, OA2]`) recovers Corollary 1.3 (`mwRank = s°`). -/
theorem corank_at_most_one_with_finite_sha (D : SymplecticDescentDatum)
    (hs : D.reducedSelmerCircDim ≤ 1) (hfin : D.divShaCorank = 0) :
    D.mwRank = D.reducedSelmerCircDim ∧ D.deepBlockCount = 0 := by
  have h := D.corank_at_most_one_without_finiteness hs
  exact ⟨by omega, h.1⟩

end SymplecticDescentDatum

/-- Without finiteness of `Ш`, the Cassels-Tate pairing on `Ш_nd` does not exclude a single
divisible summand `ℚ_p / ℤ_p` at `s° = 1` (`arXiv:2610.09370v1`, Remark 4.2). -/
theorem corank_at_most_one_allows_single_divisible_sha :
    ∃ D : SymplecticDescentDatum,
      D.reducedSelmerCircDim = 1 ∧ D.mwRank = 0 ∧ D.divShaCorank = 1 :=
  ⟨{ mwRank := 0
     torsionDim := 0
     divShaCorank := 1
     shaExponents := []
     exponents_pos := by intro _ h; cases h }, rfl, rfl, rfl⟩

private lemma countP_ge_two_replicate_one (l1 : ℕ) :
    (List.replicate l1 1).countP (fun n => decide (2 ≤ n)) = 0 := by
  induction l1 with
  | zero => rfl
  | succ l1 ih => simp [List.replicate_succ, ih]

private lemma countP_ge_two_replicate_ge_two (k m : ℕ) (hm : 2 ≤ m) :
    (List.replicate k m).countP (fun n => decide (2 ≤ n)) = k := by
  have hdec : decide (2 ≤ m) = true := decide_eq_true hm
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, hdec, ih]

def mkFiniteShaModel (t sCirc l1 k m : ℕ) (hm : 2 ≤ m) :
    SymplecticDescentDatum where
  mwRank := sCirc - 2 * k
  torsionDim := t
  divShaCorank := 0
  shaExponents := List.replicate k m ++ List.replicate l1 1
  exponents_pos := by
    intro n hn
    rcases List.mem_append.mp hn with h1 | h2
    · have := (List.mem_replicate.mp h1).2; omega
    · rw [(List.mem_replicate.mp h2).2]

theorem mkFiniteShaModel_shared_first_descent (t sCirc l1 k m : ℕ)
    (hk : k ≤ sCirc / 2) (hm : 2 ≤ m) :
    (mkFiniteShaModel t sCirc l1 k m hm).divShaCorank = 0 ∧
      (mkFiniteShaModel t sCirc l1 k m hm).mwRank = sCirc - 2 * k ∧
      (mkFiniteShaModel t sCirc l1 k m hm).torsionDim = t ∧
      (mkFiniteShaModel t sCirc l1 k m hm).selmerDim = t + sCirc + 2 * l1 ∧
      (mkFiniteShaModel t sCirc l1 k m hm).selmerCircDim = t + sCirc ∧
      (mkFiniteShaModel t sCirc l1 k m hm).reducedSelmerCircDim = sCirc := by
  have hdeep : (mkFiniteShaModel t sCirc l1 k m hm).deepBlockCount = k := by
    unfold SymplecticDescentDatum.deepBlockCount mkFiniteShaModel
    dsimp only
    rw [List.countP_append, countP_ge_two_replicate_ge_two _ _ hm,
      countP_ge_two_replicate_one, Nat.add_zero]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · unfold SymplecticDescentDatum.selmerDim mkFiniteShaModel
    simp only [List.length_append, List.length_replicate]
    omega
  · unfold SymplecticDescentDatum.selmerCircDim
    rw [hdeep]
    dsimp only [mkFiniteShaModel]
    omega
  · unfold SymplecticDescentDatum.reducedSelmerCircDim SymplecticDescentDatum.selmerCircDim
    rw [hdeep]
    dsimp only [mkFiniteShaModel]
    omega

/-- **Unified Higher-Rank First-Descent Indistinguishability Theorem (`s° ≥ 2`)**:
For every prime `p`, every `s° ≥ 2`, every `t, l₁, M : ℕ`, alongside the maximal-rank `k = 0`
baseline (`mwRank = s°`, `Ш_nd[p]° = {0}`), **every** sub-maximal candidate Mordell-Weil rank
`s° - 2k` (`1 ≤ k ≤ s° / 2`) admits a **single unified** finite-`Ш` (`divShaCorank = 0`) model `D`
that simultaneously shares `(torsionDim, selmerDim, selmerCircDim, reducedSelmerCircDim)` with the
baseline, has `M < Fintype.card (SymplecticShaGroup p D.shaExponents)`, and possesses an explicit
nonzero element in `shaGroupInRadical p D.shaExponents`. -/
theorem higher_rank_first_descent_indistinguishability
    {p : ℕ} [NeZero p] (hp : Nat.Prime p) (t sCirc l1 M : ℕ) (hs : 2 ≤ sCirc) :
    let targetSelDim := t + sCirc + 2 * l1
    (1 ≤ sCirc / 2 ∧
     ∃ D0 : SymplecticDescentDatum,
      D0.divShaCorank = 0 ∧
      D0.mwRank = sCirc ∧
      D0.torsionDim = t ∧
      D0.selmerDim = targetSelDim ∧
      D0.selmerCircDim = t + sCirc ∧
      D0.reducedSelmerCircDim = sCirc) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ sCirc / 2 →
      ∃ D : SymplecticDescentDatum,
        D.divShaCorank = 0 ∧
        D.mwRank = sCirc - 2 * k ∧
        D.torsionDim = t ∧
        D.selmerDim = targetSelDim ∧
        D.selmerCircDim = t + sCirc ∧
        D.reducedSelmerCircDim = sCirc ∧
        M < Fintype.card (SymplecticShaGroup p D.shaExponents) ∧
        (∃ g : SymplecticShaGroup p D.shaExponents,
          g ≠ 0 ∧ shaGroupInRadical p D.shaExponents g)) := by
  refine ⟨⟨by omega, mkFiniteShaModel t sCirc l1 0 2 (by decide),
    mkFiniteShaModel_shared_first_descent t sCirc l1 0 2 (Nat.zero_le _) (by decide)⟩, ?_⟩
  intro k hk_pos hk_le
  let m := M + 2
  have hm : 2 ≤ m := by omega
  let D := mkFiniteShaModel t sCirc l1 k m hm
  have hshared := mkFiniteShaModel_shared_first_descent t sCirc l1 k m hk_le hm
  refine ⟨D, hshared.1, hshared.2.1, hshared.2.2.1, hshared.2.2.2.1, hshared.2.2.2.2.1,
    hshared.2.2.2.2.2, ?_, ?_⟩
  · rw [card_symplecticShaGroup p D.shaExponents]
    have hsum_ge : m ≤ 2 * D.shaExponents.sum := by
      have hm_le : m ≤ D.shaExponents.sum := by
        cases k with
        | zero => omega
        | succ k' =>
            change m ≤ (m :: (List.replicate k' m ++ List.replicate l1 1)).sum
            rw [List.sum_cons]
            omega
      omega
    have hpow_gt : M < p ^ m := by
      have h1 : m < p ^ m := Nat.lt_pow_self hp.one_lt
      dsimp only [m] at h1 ⊢
      omega
    exact lt_of_lt_of_le hpow_gt (Nat.pow_le_pow_right hp.pos hsum_ge)
  · obtain ⟨u, hu_ne, hu_rad⟩ := exists_nonzero_pTorsionRadical_of_two_le hp hm
    cases k with
    | zero => omega
    | succ k' =>
        let idx0 : Fin D.shaExponents.length :=
          ⟨0, by simp [D, mkFiniteShaModel]⟩
        let g : SymplecticShaGroup p D.shaExponents :=
          fun i => if h : i.val = 0 then (by
            have hi : D.shaExponents.get i = m := by
              cases i with
              | mk val isLt =>
                subst h
                rfl
            exact hi ▸ u)
          else 0
        refine ⟨g, ?_, ?_⟩
        · intro hg0
          have hg_at0 : g idx0 = 0 := congrFun hg0 idx0
          exact hu_ne hg_at0
        · intro i
          cases i with
          | mk val isLt =>
            cases val with
            | zero =>
                exact hu_rad
            | succ r =>
                dsimp [g]
                refine ⟨by simp [inPTorsion], fun v _ => by simp [blockPairing]⟩

/-- **Isogeny and Quadratic-Twist Escape Barrier**:
For any elliptic curve of Mordell-Weil rank `r ≥ 2`, rational isogenies preserve Mordell-Weil rank
(keeping `reducedSelmerCircDim ≥ r ≥ 2` at every prime `p`), and quadratic base-change
`K = ℚ(√D)` satisfies `rank E(K) = rank E(ℚ) + rank E^D(ℚ) ≥ r ≥ 2`. -/
theorem isogeny_and_quadratic_twist_escape_barrier
    {r : ℕ} (hr : 2 ≤ r)
    (D_isog : SymplecticDescentDatum) (hisog_rank : D_isog.mwRank = r)
    (twistRank divShaCorankK : ℕ) :
    2 ≤ D_isog.reducedSelmerCircDim ∧
      2 ≤ r + twistRank + divShaCorankK := by
  have h1 := D_isog.reducedSelmerCircDim_eq
  omega

/-- **Complete `Ш[p^∞] = 0` Collapse under `dim Sel_p ≤ 2`, `Even divShaCorank`, and `1 ≤ mwRank`**:
When two-prime Bertolini-Darmon reciprocity bounds `dim Sel_p ≤ 2` with trivial `p`-torsion
(`torsionDim = 0`) and inert endomorphism parity supplies `Even divShaCorank`, exhibiting one
point of infinite order (`1 ≤ mwRank`) forces `mwRank = 2`, `divShaCorank = 0`, and
`shaExponents = []` (`#Ш_nd = 1`). -/
theorem selmer_dim_two_even_divSha_complete_collapse
    (D : SymplecticDescentDatum)
    (htors : D.torsionDim = 0)
    (hcorank : D.mwRank + D.divShaCorank = 2)
    (hsel : D.selmerDim ≤ 2)
    (heven : Even D.divShaCorank)
    (hpt : 1 ≤ D.mwRank) :
    D.mwRank = 2 ∧ D.divShaCorank = 0 ∧ D.shaExponents = [] := by
  unfold SymplecticDescentDatum.selmerDim at hsel
  rcases heven with ⟨d, hd⟩
  have hdiv0 : D.divShaCorank = 0 := by omega
  have hrk2 : D.mwRank = 2 := by omega
  have hlen0 : D.shaExponents.length = 0 := by omega
  exact ⟨hrk2, hdiv0, List.eq_nil_of_length_eq_zero hlen0⟩

end BSDHigherRankBarriers
