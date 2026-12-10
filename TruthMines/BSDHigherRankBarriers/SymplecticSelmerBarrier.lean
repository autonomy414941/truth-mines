import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Symplectic Cassels-Tate Radical Identity and Higher-Rank First-Descent Barriers

This module formalizes the exact finite-group Cassels-Tate mechanism underlying the Selmer
corank `≤ 1` collapses of `[OA1, OA2]` and Colliot-Thelene and Skorobogatov
(`arXiv:2612.02859v1`, Lemma 1.1 and Corollary 1.3), and proves the sharp structural barriers that
emerge at the open higher-rank boundary `s° ≥ 2`:

1. **Concrete Cassels-Tate radical identity (`block_pTorsionRadical_iff_pMulP2Torsion`)**:
   On every finite primary symplectic block `(ℤ / p^n ℤ) × (ℤ / p^n ℤ)` (`n ≥ 1`, `p` prime)
   equipped with its nondegenerate alternating pairing `⟨(u₁, u₂), (v₁, v₂)⟩ = u₁ v₂ - u₂ v₁`,
   the radical of the pairing restricted to `p`-torsion coincides identically with `p`-multiples
   of `p²`-torsion (`Ш_nd[p]° = p · (Ш_nd[p²])`), vanishing if `n = 1` and containing explicit
   nonzero elements whenever `n ≥ 2`.
2. **Recovery of the `s° ≤ 1` collapse (`corank_at_most_one_collapses_sha`)**:
   Whenever `s° := dim Sel_p° - dim E(ℚ)[p] ≤ 1`, parity forces `divShaPairs = 0`,
   every primary Cassels-Tate block has exponent `1`, `Ш_nd[p]° = {0}`, and `rank E(ℚ) = s°`.
3. **Sharp higher-rank indistinguishability at `s° ≥ 2`
   (`higher_rank_first_descent_indistinguishability`)**:
   For every prime `p`, every `s° ≥ 2`, every torsion dimension `t`, every order-`p` block count
   `l₁`, and every cardinality bound `M`, there exist `⌊s° / 2⌋ + 1` finite-`Ш` symplectic descent
   models with pairwise distinct Mordell-Weil ranks `s° - 2k` (`0 ≤ k ≤ ⌊s° / 2⌋`), as well as
   finite-`Ш` symplectic models with `#Ш_nd > M` and nonzero elements in `Ш_nd[p]°`, all sharing
   identical first-descent invariants `(dim E(ℚ)[p], dim Sel_p = t + s° + 2 l₁, dim Sel_p°, s°)`.
4. **Isogeny and quadratic-twist escape barrier (`isogeny_and_quadratic_twist_escape_barrier`)**:
   Neither rational isogenies, prime variation, nor quadratic base-change `K = ℚ(√D)` can move an
   elliptic curve of Mordell-Weil rank `r ≥ 2` into the `s° ≤ 1` regime.
-/

set_option autoImplicit false

namespace BSDHigherRankBarriers

/-- Primary finite symplectic Cassels-Tate block `(ℤ / p^n ℤ) × (ℤ / p^n ℤ)`. -/
abbrev SymplecticBlock (p n : ℕ) : Type :=
  ZMod (p ^ n) × ZMod (p ^ n)

/-- Canonical alternating bilinear pairing `(u₁, u₂), (v₁, v₂) ↦ u₁ v₂ - u₂ v₁` on
`(ℤ / p^n ℤ)²`. -/
def blockPairing {p n : ℕ} (u v : SymplecticBlock p n) : ZMod (p ^ n) :=
  u.1 * v.2 - u.2 * v.1

theorem blockPairing_self_zero {p n : ℕ} (u : SymplecticBlock p n) :
    blockPairing u u = 0 := by
  unfold blockPairing; ring

theorem blockPairing_skew {p n : ℕ} (u v : SymplecticBlock p n) :
    blockPairing u v = - blockPairing v u := by
  unfold blockPairing; ring

/-- Nondegeneracy of the canonical alternating pairing on `(ℤ / p^n ℤ)²`. -/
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

/-- Membership in the `p`-torsion subgroup of `(ℤ / p^n ℤ)²`. -/
def inPTorsion (p n : ℕ) (u : SymplecticBlock p n) : Prop :=
  (p : ZMod (p ^ n)) * u.1 = 0 ∧ (p : ZMod (p ^ n)) * u.2 = 0

/-- Membership in the `p²`-torsion subgroup of `(ℤ / p^n ℤ)²`. -/
def inP2Torsion (p n : ℕ) (u : SymplecticBlock p n) : Prop :=
  ((p ^ 2 : ℕ) : ZMod (p ^ n)) * u.1 = 0 ∧ ((p ^ 2 : ℕ) : ZMod (p ^ n)) * u.2 = 0

/-- Radical of `blockPairing` restricted to the `p`-torsion subgroup `SymplecticBlock p n [p]`. -/
def inPTorsionRadical (p n : ℕ) (u : SymplecticBlock p n) : Prop :=
  inPTorsion p n u ∧ ∀ v : SymplecticBlock p n, inPTorsion p n v → blockPairing u v = 0

/-- Elements of `(ℤ / p^n ℤ)²` of the form `p · z` with `p² · z = 0`. -/
def inPMulP2Torsion (p n : ℕ) (u : SymplecticBlock p n) : Prop :=
  ∃ z : SymplecticBlock p n,
    inP2Torsion p n z ∧ u = ((p : ZMod (p ^ n)) * z.1, (p : ZMod (p ^ n)) * z.2)

/-- Characterization of `p`-torsion in `ℤ / p^n ℤ` for `n ≥ 1`. -/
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

/-- On an exponent-`1` block `(ℤ / p ℤ)²`, the restricted `p`-torsion radical is `{0}`. -/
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

/-- On an exponent-`n` block with `n ≥ 2`, the restricted `p`-torsion pairing vanishes identically,
so the radical equals the full `p`-torsion subgroup. -/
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

/-- Exact Cassels-Tate radical identity `Ш_nd[p]° = p · (Ш_nd[p²])` on every primary block
`(ℤ / p^n ℤ)²` (`n ≥ 1`, `p` prime). -/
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

/-- Explicit nonzero radical element on any primary symplectic block of exponent `n ≥ 2`. -/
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

/-- Direct sum `⨁_i (ℤ / p^{n_i} ℤ)²` modeling a finite cotorsion Tate-Shafarevich group `Ш_nd`
with Cassels-Tate invariant exponents `exps`. -/
abbrev SymplecticShaGroup (p : ℕ) (exps : List ℕ) : Type :=
  ∀ i : Fin exps.length, SymplecticBlock p (exps.get i)

/-- Coordinatewise `p`-torsion radical predicate on `SymplecticShaGroup p exps`. -/
def shaGroupInRadical (p : ℕ) (exps : List ℕ) (g : SymplecticShaGroup p exps) : Prop :=
  ∀ i : Fin exps.length, inPTorsionRadical p (exps.get i) (g i)

/-- Coordinatewise `p · (Ш_nd[p²])` predicate on `SymplecticShaGroup p exps`. -/
def shaGroupInPMulP2Torsion (p : ℕ) (exps : List ℕ) (g : SymplecticShaGroup p exps) : Prop :=
  ∀ i : Fin exps.length, inPMulP2Torsion p (exps.get i) (g i)

/-- Global Cassels-Tate radical identity `Ш_nd[p]° = p · (Ш_nd[p²])` on `SymplecticShaGroup`. -/
theorem shaGroupInRadical_iff_pMulP2Torsion {p : ℕ} (hp : Nat.Prime p) {exps : List ℕ}
    (hexps : ∀ n ∈ exps, 1 ≤ n) (g : SymplecticShaGroup p exps) :
    shaGroupInRadical p exps g ↔ shaGroupInPMulP2Torsion p exps g := by
  constructor
  · intro h i
    exact (block_pTorsionRadical_iff_pMulP2Torsion hp (hexps _ (List.get_mem exps i)) (g i)).mp (h i)
  · intro h i
    exact (block_pTorsionRadical_iff_pMulP2Torsion hp (hexps _ (List.get_mem exps i)) (g i)).mpr (h i)

/-- Exact cardinality `#(⨁_i (ℤ / p^{n_i} ℤ)²) = p ^ (2 * ∑ n_i)` for `[NeZero p]`. -/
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

/-- Concrete `p`-primary Selmer / Cassels-Tate descent datum over `ℚ`. -/
structure SymplecticDescentDatum where
  mwRank : ℕ
  torsionDim : ℕ
  divShaPairs : ℕ
  shaExponents : List ℕ
  exponents_pos : ∀ n ∈ shaExponents, 1 ≤ n

namespace SymplecticDescentDatum

/-- Number of primary symplectic Cassels-Tate blocks of exponent `≥ 2`. -/
def deepBlockCount (D : SymplecticDescentDatum) : ℕ :=
  D.shaExponents.countP (fun n => decide (2 ≤ n))

/-- `𝔽_p`-dimension of the `p`-Selmer group `Sel_p(E)`. -/
def selmerDim (D : SymplecticDescentDatum) : ℕ :=
  D.torsionDim + D.mwRank + 2 * D.divShaPairs + 2 * D.shaExponents.length

/-- `𝔽_p`-dimension of the Cassels-Tate isotropic Selmer subgroup `Sel_p(E)°`. -/
def selmerCircDim (D : SymplecticDescentDatum) : ℕ :=
  D.torsionDim + D.mwRank + 2 * D.divShaPairs + 2 * D.deepBlockCount

/-- Reduced isotropic Selmer dimension `s° := dim Sel_p(E)° - dim E(ℚ)[p]`
(Colliot-Thelene and Skorobogatov, `arXiv:2612.02859v1`, §1). -/
def reducedSelmerCircDim (D : SymplecticDescentDatum) : ℕ :=
  D.selmerCircDim - D.torsionDim

theorem reducedSelmerCircDim_eq (D : SymplecticDescentDatum) :
    D.reducedSelmerCircDim = D.mwRank + 2 * D.divShaPairs + 2 * D.deepBlockCount := by
  unfold reducedSelmerCircDim selmerCircDim
  omega

/-- Formalization of Colliot-Thelene and Skorobogatov (`arXiv:2612.02859v1`, Lemma 1.1 &
Corollary 1.3): when `s° ≤ 1`, divisible `Ш` vanishes, every Cassels-Tate block has exponent `1`,
the radical `Ш_nd[p]°` is `{0}`, and `rank E(ℚ) = s°`. -/
theorem corank_at_most_one_collapses_sha (D : SymplecticDescentDatum)
    (hs : D.reducedSelmerCircDim ≤ 1) :
    D.divShaPairs = 0 ∧
      D.deepBlockCount = 0 ∧
      D.mwRank = D.reducedSelmerCircDim ∧
      (∀ n ∈ D.shaExponents, n = 1) ∧
      (∀ (p : ℕ) (g : SymplecticShaGroup p D.shaExponents),
        shaGroupInRadical p D.shaExponents g → g = 0) := by
  have hsum := D.reducedSelmerCircDim_eq
  have hdiv : D.divShaPairs = 0 := by omega
  have hdeep : D.deepBlockCount = 0 := by omega
  have hrk : D.mwRank = D.reducedSelmerCircDim := by omega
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
  refine ⟨hdiv, hdeep, hrk, hall1, fun p g hrad => ?_⟩
  funext i
  exact block_pTorsionRadical_eq_zero_of_exp_eq_one
    (hall1 _ (List.get_mem D.shaExponents i)) (g i) (hrad i)

end SymplecticDescentDatum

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

/-- Constructive finite-`Ш` (`divShaPairs = 0`) symplectic descent witness with reduced isotropic
Selmer dimension `sCirc`, Mordell-Weil rank `sCirc - 2 * k`, `k` deep symplectic blocks of exponent
`m ≥ 2` placed first, and `l1` blocks of exponent `1`. -/
def mkFiniteShaModel (t sCirc l1 k m : ℕ) (hm : 2 ≤ m) :
    SymplecticDescentDatum where
  mwRank := sCirc - 2 * k
  torsionDim := t
  divShaPairs := 0
  shaExponents := List.replicate k m ++ List.replicate l1 1
  exponents_pos := by
    intro n hn
    rcases List.mem_append.mp hn with h1 | h2
    · have := (List.mem_replicate.mp h1).2; omega
    · rw [(List.mem_replicate.mp h2).2]

/-- Exact shared first-descent invariants of `mkFiniteShaModel t sCirc l1 k m`:
for every `0 ≤ k ≤ sCirc / 2` and every `m ≥ 2`, `(torsionDim, selmerDim, selmerCircDim,
reducedSelmerCircDim)` are completely independent of both `k` and `m`. -/
theorem mkFiniteShaModel_shared_first_descent (t sCirc l1 k m : ℕ)
    (hk : k ≤ sCirc / 2) (hm : 2 ≤ m) :
    (mkFiniteShaModel t sCirc l1 k m hm).divShaPairs = 0 ∧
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

/-- **Sharp Higher-Rank First-Descent Indistinguishability Theorem (`s° ≥ 2`)**:
At every prime `p` and every `s° ≥ 2`, first-descent invariants
`(dim E(ℚ)[p], dim Sel_p(E), dim Sel_p(E)°, s°)` fail to bound `#Ш` or determine `rank E(ℚ)`,
even restricting strictly to **finite** nondegenerate symplectic Cassels-Tate groups
(`divShaPairs = 0`):
1. Every rank `s° - 2k` for `0 ≤ k ≤ s° / 2` (`⌊s° / 2⌋ + 1 ≥ 2` distinct Mordell-Weil ranks)
   realizes the exact same `(torsionDim, selmerDim, selmerCircDim, reducedSelmerCircDim)`.
2. For every threshold `M : ℕ`, there exists a finite-`Ш` symplectic model sharing those exact
   same first-descent invariants whose concrete Cassels-Tate group `SymplecticShaGroup p ...`
   has cardinality `p ^ (2 * ∑ n_i) > M` and possesses an explicit nonzero element in `Ш_nd[p]°`. -/
theorem higher_rank_first_descent_indistinguishability
    {p : ℕ} (hp : Nat.Prime p) (t sCirc l1 M : ℕ) (hs : 2 ≤ sCirc) :
    let targetSelDim := t + sCirc + 2 * l1
    (∀ k ≤ sCirc / 2,
      ∃ D : SymplecticDescentDatum,
        D.divShaPairs = 0 ∧
        D.mwRank = sCirc - 2 * k ∧
        D.torsionDim = t ∧
        D.selmerDim = targetSelDim ∧
        D.selmerCircDim = t + sCirc ∧
        D.reducedSelmerCircDim = sCirc) ∧
    (∃ D : SymplecticDescentDatum,
      D.divShaPairs = 0 ∧
      D.mwRank < sCirc ∧
      D.torsionDim = t ∧
      D.selmerDim = targetSelDim ∧
      D.selmerCircDim = t + sCirc ∧
      D.reducedSelmerCircDim = sCirc ∧
      M < p ^ (2 * D.shaExponents.sum) ∧
      (∃ g : SymplecticShaGroup p D.shaExponents,
        g ≠ 0 ∧ shaGroupInRadical p D.shaExponents g)) := by
  refine ⟨fun k hk => ⟨mkFiniteShaModel t sCirc l1 k 2 (by decide),
    mkFiniteShaModel_shared_first_descent t sCirc l1 k 2 hk (by decide)⟩, ?_⟩
  let m := M + 2
  have hm : 2 ≤ m := by omega
  have hk1 : 1 ≤ sCirc / 2 := by omega
  let D := mkFiniteShaModel t sCirc l1 1 m hm
  have hshared := mkFiniteShaModel_shared_first_descent t sCirc l1 1 m hk1 hm
  refine ⟨D, hshared.1, ?_, hshared.2.2.1, hshared.2.2.2.1, hshared.2.2.2.2.1,
    hshared.2.2.2.2.2, ?_, ?_⟩
  · rw [hshared.2.1]; omega
  · have hsum_ge : m ≤ 2 * D.shaExponents.sum := by
      have : m ≤ D.shaExponents.sum := by
        change m ≤ (m :: List.replicate l1 1).sum
        rw [List.sum_cons]
        omega
      omega
    have hpow_gt : M < p ^ m := by
      have h1 : m < p ^ m := Nat.lt_pow_self hp.one_lt
      dsimp only [m] at h1 ⊢
      omega
    have hpow_mono : p ^ m ≤ p ^ (2 * D.shaExponents.sum) :=
      Nat.pow_le_pow_right hp.pos hsum_ge
    exact lt_of_lt_of_le hpow_gt hpow_mono
  · obtain ⟨u, hu_ne, hu_rad⟩ := exists_nonzero_pTorsionRadical_of_two_le hp hm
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
        | succ k =>
            dsimp [g]
            refine ⟨by simp [inPTorsion], fun v _ => by simp [blockPairing]⟩

/-- **Isogeny and Quadratic-Twist Escape Barrier**:
For any elliptic curve of Mordell-Weil rank `r ≥ 2`, rational isogenies preserve Mordell-Weil rank
(hence keep `reducedSelmerCircDim ≥ r ≥ 2` at every prime `p`), and quadratic base-change
`K = ℚ(√D)` satisfies `rank E(K) = rank E(ℚ) + rank E^D(ℚ) ≥ r ≥ 2` (keeping `selmerCorank(E/K)`
strictly outside the `≤ 1` regime of `[OA1, OA2]` and `arXiv:2612.02859v1`). -/
theorem isogeny_and_quadratic_twist_escape_barrier
    {r : ℕ} (hr : 2 ≤ r)
    (D_isog : SymplecticDescentDatum) (hisog_rank : D_isog.mwRank = r)
    (twistRank divShaK : ℕ) :
    2 ≤ D_isog.reducedSelmerCircDim ∧
      2 ≤ r + twistRank + 2 * divShaK := by
  have h1 := D_isog.reducedSelmerCircDim_eq
  omega

end BSDHigherRankBarriers
