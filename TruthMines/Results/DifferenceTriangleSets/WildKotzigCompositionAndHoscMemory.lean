module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import TruthMines.Results.DifferenceTriangleSets.Defs

/-!
# Wild–Kotzig–Turgeon Composition and Higher-Order Staircase Code Memory Limits

First-principles pure-kernel formalization of Theorem 5, Proposition 6, Proposition 8, Proposition
10, and the Section VI-E2 asymptotic encoding memory reduction limits of Shehadeh, Kschischang,
Sukmadji, and Kingsford (*IEEE Trans. Inf. Theory* **71**(4):2517–2538, 2025, `arXiv:2312.13415`),
originally rooted in Wild (*Bull. London Math. Soc.* **18**:127–131, 1986) and Kotzig–Turgeon
(*Proc. 10th Southeastern Conf. Combinatorics, Graph Theory and Computing*, pp. 629–636, 1979):

1. **General Sharply 2-Transitive Combining Theorem (`wildKotzigCombine`,
   `wildKotzigCombine_isPerfectDTS`, `wildKotzigCombine_sumOfLengths`)**:
   Given a sharply 2-transitive permutation family of size `k (k + 1)` on `Fin (k + 1)`, any
   perfect `(L₁, k)`-DTS of sum-of-lengths `S₁` and perfect `(L₂, k)`-DTS of sum-of-lengths `S₂`
   combine into a normalized perfect `(L₁ L₂ k (k + 1) + L₁ + L₂, k)`-DTS with exact sum-of-lengths
   `(L₂ k (k + 1) + 1)² S₁ + S₂`.
2. **Explicit Affine `AGL(1, 𝔽₄)` (`k = 3`) and `AGL(1, 𝔽₅)` (`k = 4`) Instances
   (`agl1F4Family`, `agl1F5Family`)**:
   Verified in pure kernel with zero axioms.
3. **Exact Iterated Polynomial Invariant (`iteratedWildKotzig_polynomial_invariant`) and
   HOSC Encoding Memory Formulas (`iteratedWildKotzig_k3_hoscMemoryRatio`,
   `iteratedWildKotzig_k4_hoscMemoryRatio`)**:
   Iterating `wildKotzigCombine` from a base perfect `(L₀, k)`-DTS (`P = k (k + 1) / 2`) satisfies
   the exact identity `L₀ (P L₀ + 1) S_m = S₀ L_m (P L_m + 1)` for all `m ≥ 0`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open TruthMines.Core.Combinatorics.DifferencePacking

namespace TruthMines.Results.DifferenceTriangleSets

/-! ## Sharply 2-transitive permutation families and instances for `k = 3` and `k = 4` -/

/-- A sharply 2-transitive family of `k * (k + 1)` permutations on `Fin (k + 1)`. -/
structure SharplyTwoTransitiveFamily (k : Nat) where
  perms : Fin (k * (k + 1)) → Fin (k + 1) → Fin (k + 1)
  perm_injective : ∀ g : Fin (k * (k + 1)), Function.Injective (perms g)
  exists_on_pair : ∀ (u v c d : Fin (k + 1)), u ≠ v → c ≠ d →
    ∃ g : Fin (k * (k + 1)), perms g u = c ∧ perms g v = d
  unique_on_pair_eq : ∀ (u v : Fin (k + 1)) (g₁ g₂ : Fin (k * (k + 1))), u ≠ v →
    perms g₁ u = perms g₂ u → perms g₁ v = perms g₂ v → g₁ = g₂

theorem SharplyTwoTransitiveFamily.unique_on_pair {k : Nat} (G : SharplyTwoTransitiveFamily k)
    (u v c d : Fin (k + 1)) (huv : u ≠ v) (hcd : c ≠ d) :
    ∃! g : Fin (k * (k + 1)), G.perms g u = c ∧ G.perms g v = d := by
  rcases G.exists_on_pair u v c d huv hcd with ⟨g₀, hg₀u, hg₀v⟩
  exact ⟨g₀, ⟨hg₀u, hg₀v⟩, fun g ⟨hgu, hgv⟩ =>
    G.unique_on_pair_eq u v g g₀ huv (hgu.trans hg₀u.symm) (hgv.trans hg₀v.symm)⟩

def f4Mul (a : Fin 3) (x : Fin 4) : Fin 4 :=
  match a.1, x.1 with
  | _, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 2
  | 0, _ => 3
  | 1, 1 => 2
  | 1, 2 => 3
  | 1, _ => 1
  | _, 1 => 3
  | _, 2 => 1
  | _, _ => 2

theorem f4_xor_lt : ∀ (x y : Fin 4), Nat.xor x.1 y.1 < 4 := by decide

def agl1F4Perm (g : Fin 12) (x : Fin 4) : Fin 4 :=
  let a : Fin 3 := ⟨g.1 / 4, by omega⟩
  let b : Fin 4 := ⟨g.1 % 4, by omega⟩
  ⟨Nat.xor (f4Mul a x).1 b.1, f4_xor_lt (f4Mul a x) b⟩

/-- Explicit sharply 2-transitive affine group `AGL(1, 𝔽₄)` of order `12` on `Fin 4` (`k = 3`). -/
def agl1F4Family : SharplyTwoTransitiveFamily 3 where
  perms := agl1F4Perm
  perm_injective := by decide
  exists_on_pair := by decide
  unique_on_pair_eq := by decide

def agl1F5Perm (g : Fin 20) (x : Fin 5) : Fin 5 :=
  let a : Nat := g.1 / 5 + 1
  let b : Nat := g.1 % 5
  ⟨(a * x.1 + b) % 5, Nat.mod_lt _ (by decide)⟩

/-- Explicit sharply 2-transitive affine group `AGL(1, 𝔽₅)` of order `20` on `Fin 5` (`k = 4`). -/
def agl1F5Family : SharplyTwoTransitiveFamily 4 where
  perms := agl1F5Perm
  perm_injective := by decide
  exists_on_pair := by decide
  unique_on_pair_eq := by decide

/-! ## Finite index equivalences and Wild–Kotzig–Turgeon ruler blocks -/

def finAddEquiv (a b : Nat) : Fin (a + b) ≃ Fin a ⊕ Fin b where
  toFun idx :=
    if h : idx.1 < a then Sum.inl ⟨idx.1, h⟩
    else Sum.inr ⟨idx.1 - a, by omega⟩
  invFun s :=
    match s with
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => ⟨a + j.1, by omega⟩
  left_inv idx := by
    dsimp
    split_ifs with h
    · ext; rfl
    · ext; dsimp; omega
  right_inv s := by
    rcases s with i | j
    · dsimp
      have h : i.1 < a := i.2
      simp [h]
    · dsimp
      have h : ¬ (a + j.1 < a) := by omega
      simp [h]

def finMulEquiv (a b : Nat) : Fin (a * b) ≃ Fin a × Fin b where
  toFun idx :=
    let val : Nat := idx.1
    have hval : val < a * b := idx.2
    have hb : 0 < b :=
      Nat.pos_of_ne_zero (fun h0 => by
        have hlt : val < a * b := hval
        rw [h0, Nat.mul_zero] at hlt
        exact Nat.not_lt_zero _ hlt)
    have hdiv_lt : val / b < a := by
      have hlt : val < b * a := by
        have h2 : val < a * b := hval
        rwa [Nat.mul_comm] at h2
      exact Nat.div_lt_of_lt_mul hlt
    (⟨val / b, hdiv_lt⟩, ⟨val % b, Nat.mod_lt _ hb⟩)
  invFun pq :=
    ⟨pq.1.1 * b + pq.2.1, by
      have h1 : (pq.1.1 + 1) ≤ a := pq.1.2
      have h2 : pq.1.1 * b + b ≤ a * b := by
        have hm := Nat.mul_le_mul_right b h1
        simpa [Nat.add_mul] using hm
      have h3 : pq.2.1 < b := pq.2.2
      omega⟩
  left_inv idx := by
    ext
    dsimp
    have hdiv := Nat.div_add_mod idx.1 b
    rw [Nat.mul_comm] at hdiv
    exact hdiv
  right_inv := by
    rintro ⟨p, q⟩
    have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) q.2
    have hcomm : p.1 * b + q.1 = q.1 + b * p.1 := by ring
    ext <;> dsimp
    · rw [hcomm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt q.2, Nat.zero_add]
    · rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.2]

/-- Output number of rulers `L₁ * L₂ * (k * (k + 1)) + L₁ + L₂` under Wild–Kotzig–Turgeon
combining. -/
def wildKotzigRulerCount (L₁ L₂ k : Nat) : Nat :=
  L₂ + (L₁ + L₁ * (L₂ * (k * (k + 1))))

theorem wildKotzigRulerCount_eq (L₁ L₂ k : Nat) :
    wildKotzigRulerCount L₁ L₂ k = L₁ * L₂ * (k * (k + 1)) + L₁ + L₂ := by
  unfold wildKotzigRulerCount
  ring

abbrev WildKotzigSource (L₁ L₂ k : Nat) : Type :=
  Fin L₂ ⊕ (Fin L₁ ⊕ (Fin L₁ × (Fin L₂ × Fin (k * (k + 1)))))

def wildKotzigIndexEquiv (L₁ L₂ k : Nat) :
    Fin (wildKotzigRulerCount L₁ L₂ k) ≃ WildKotzigSource L₁ L₂ k :=
  (finAddEquiv L₂ (L₁ + L₁ * (L₂ * (k * (k + 1))))).trans <|
    Equiv.sumCongr (Equiv.refl _) <|
      (finAddEquiv L₁ (L₁ * (L₂ * (k * (k + 1))))).trans <|
        Equiv.sumCongr (Equiv.refl _) <|
          (finMulEquiv L₁ (L₂ * (k * (k + 1)))).trans <|
            Equiv.prodCongr (Equiv.refl _) (finMulEquiv L₂ (k * (k + 1)))

private theorem two_mul_dtsDifferenceCount (L k : Nat) :
    2 * dtsDifferenceCount L k = L * (k * (k + 1)) := by
  unfold dtsDifferenceCount
  have heven : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (t + t + 1), by ring⟩
    · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
  rcases heven with ⟨q, hq⟩
  rw [hq]
  have hq2 : 2 * q / 2 = q := by omega
  rw [hq2]
  ring

/-- Positive integer dilation `V · r` (`V ≥ 1`) of a normalized ruler `r`. -/
def scaleRuler {k : Nat} (V : Nat) (hV : 1 ≤ V) (r : NormalizedRuler k) : NormalizedRuler k where
  marks m := V * r.marks m
  zero_mark := by
    rw [r.zero_mark, Nat.mul_zero]
  strictMono := by
    intro u v huv
    exact Nat.mul_lt_mul_of_pos_left (r.strictMono huv) (by omega)

/-- Normalized mixed ruler `z_m = (V · x_m + y_{σ(m)}) - y_{σ(0)}` where `V = L₂ k (k + 1) + 1 =
2 · dtsDifferenceCount L₂ k + 1` and `y` has scope `≤ dtsDifferenceCount L₂ k`. -/
def mixedNormalizedRuler {L₂ k : Nat} (rx ry : NormalizedRuler k)
    (hy_le : ry.scope ≤ dtsDifferenceCount L₂ k) (σ : Fin (k + 1) → Fin (k + 1)) :
    NormalizedRuler k where
  marks m :=
    let V := L₂ * (k * (k + 1)) + 1
    (V * rx.marks m + ry.marks (σ m)) - ry.marks (σ 0)
  zero_mark := by
    dsimp
    change ((L₂ * (k * (k + 1)) + 1) * rx.marks ⟨0, Nat.zero_lt_succ k⟩ + ry.marks (σ 0)) -
        ry.marks (σ 0) = 0
    rw [rx.zero_mark]
    omega
  strictMono := by
    intro u v huv
    dsimp
    have hV : L₂ * (k * (k + 1)) + 1 = 2 * dtsDifferenceCount L₂ k + 1 := by
      rw [two_mul_dtsDifferenceCount]
    have hxu_lt : rx.marks u < rx.marks v := rx.strictMono huv
    have hxv_pos : 1 ≤ rx.marks v := by omega
    have hy0 : ry.marks (σ 0) ≤ dtsDifferenceCount L₂ k :=
      Nat.le_trans (ry.marks_le_scope (σ 0)) hy_le
    have hyu : ry.marks (σ u) ≤ dtsDifferenceCount L₂ k :=
      Nat.le_trans (ry.marks_le_scope (σ u)) hy_le
    have hyv : ry.marks (σ v) ≤ dtsDifferenceCount L₂ k :=
      Nat.le_trans (ry.marks_le_scope (σ v)) hy_le
    have hmul_gap :
        (2 * dtsDifferenceCount L₂ k + 1) * rx.marks u + (2 * dtsDifferenceCount L₂ k + 1) ≤
          (2 * dtsDifferenceCount L₂ k + 1) * rx.marks v := by
      have hm := Nat.mul_le_mul_left (2 * dtsDifferenceCount L₂ k + 1) (show rx.marks u + 1 ≤ rx.marks v by omega)
      simpa [Nat.mul_add] using hm
    -- Also show `(2B + 1) * rx.marks u + ry(σ u) ≥ ry(σ 0)` (either `rx.marks u = 0` so `u = 0`, or `rx.marks u ≥ 1`)
    have hfloor_u : ry.marks (σ 0) ≤ (2 * dtsDifferenceCount L₂ k + 1) * rx.marks u + ry.marks (σ u) := by
      by_cases hu0 : u.1 = 0
      · have hufin : u = 0 := Fin.ext hu0
        subst hufin
        omega
      · have hu_pos : 0 < u.1 := by omega
        have hxu1 : 1 ≤ rx.marks u := by
          have h0lt : rx.marks ⟨0, Nat.zero_lt_succ k⟩ < rx.marks u := rx.strictMono hu_pos
          rw [rx.zero_mark] at h0lt
          omega
        have hm1 : 2 * dtsDifferenceCount L₂ k + 1 ≤ (2 * dtsDifferenceCount L₂ k + 1) * rx.marks u :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
    rw [hV]
    omega

private theorem mixedNormalizedRuler_marks_floor {L₂ k : Nat} (rx ry : NormalizedRuler k)
    (hy_le : ry.scope ≤ dtsDifferenceCount L₂ k) (σ : Fin (k + 1) → Fin (k + 1))
    (m : Fin (k + 1)) :
    ry.marks (σ 0) ≤ (L₂ * (k * (k + 1)) + 1) * rx.marks m + ry.marks (σ m) := by
  have hV : L₂ * (k * (k + 1)) + 1 = 2 * dtsDifferenceCount L₂ k + 1 := by
    rw [two_mul_dtsDifferenceCount]
  have hy0 : ry.marks (σ 0) ≤ dtsDifferenceCount L₂ k :=
    Nat.le_trans (ry.marks_le_scope (σ 0)) hy_le
  by_cases hm0 : m.1 = 0
  · have hmfin : m = 0 := Fin.ext hm0
    subst hmfin
    omega
  · have hm_pos : 0 < m.1 := by omega
    have hxm1 : 1 ≤ rx.marks m := by
      have h0lt : rx.marks ⟨0, Nat.zero_lt_succ k⟩ < rx.marks m := rx.strictMono hm_pos
      rw [rx.zero_mark] at h0lt
      omega
    have hm1 : 2 * dtsDifferenceCount L₂ k + 1 ≤ (2 * dtsDifferenceCount L₂ k + 1) * rx.marks m :=
      Nat.le_mul_of_pos_right _ (by omega)
    rw [hV]
    omega

/-- Source-indexed ruler family for the Wild–Kotzig–Turgeon combining construction. -/
def wildKotzigSourceRuler {L₁ L₂ k : Nat} (G : SharplyTwoTransitiveFamily k)
    (X : Fin L₁ → NormalizedRuler k) (Y : Fin L₂ → NormalizedRuler k)
    (hY : ∀ j : Fin L₂, (Y j).scope ≤ dtsDifferenceCount L₂ k) :
    WildKotzigSource L₁ L₂ k → NormalizedRuler k
  | Sum.inl j => Y j
  | Sum.inr (Sum.inl i) =>
      scaleRuler (L₂ * (k * (k + 1)) + 1) (by omega) (X i)
  | Sum.inr (Sum.inr (i, (j, g))) =>
      mixedNormalizedRuler (X i) (Y j) (hY j) (G.perms g)

/-- **Wild–Kotzig–Turgeon Combining Construction (`Theorem 5` of Shehadeh et al., 2025)**:
combines a perfect `(L₁, k)`-DTS `X` and a perfect `(L₂, k)`-DTS `Y` using a sharply 2-transitive
permutation family `G` on `Fin (k + 1)` into a normalized `(wildKotzigRulerCount L₁ L₂ k, k)`-ruler
family. -/
def wildKotzigCombine {L₁ L₂ k : Nat} (G : SharplyTwoTransitiveFamily k)
    (X : Fin L₁ → NormalizedRuler k) (Y : Fin L₂ → NormalizedRuler k)
    (hY : ∀ j : Fin L₂, (Y j).scope ≤ dtsDifferenceCount L₂ k) :
    Fin (wildKotzigRulerCount L₁ L₂ k) → NormalizedRuler k :=
  fun idx => wildKotzigSourceRuler G X Y hY (wildKotzigIndexEquiv L₁ L₂ k idx)

private theorem quot_rem_unique {V B : Nat} {D₁ D₂ : Nat} {δ₁ δ₂ : Int}
    (hV : (V : Int) = 2 * (B : Int) + 1)
    (h1 : -(B : Int) ≤ δ₁ ∧ δ₁ ≤ (B : Int))
    (h2 : -(B : Int) ≤ δ₂ ∧ δ₂ ≤ (B : Int))
    (heq : (D₁ : Int) * (V : Int) + δ₁ = (D₂ : Int) * (V : Int) + δ₂) :
    D₁ = D₂ ∧ δ₁ = δ₂ := by
  rcases lt_trichotomy D₁ D₂ with hlt | rfl | hgt
  · exfalso
    have hd : (1 : Int) ≤ (D₂ : Int) - (D₁ : Int) := by omega
    have hm : (1 : Int) * (V : Int) ≤ ((D₂ : Int) - (D₁ : Int)) * (V : Int) :=
      Int.mul_le_mul_of_nonneg_right hd (by omega)
    have hdiff : ((D₂ : Int) - (D₁ : Int)) * (V : Int) = δ₁ - δ₂ := by
      calc ((D₂ : Int) - (D₁ : Int)) * (V : Int)
          = ((D₂ : Int) * (V : Int) + δ₂) - ((D₁ : Int) * (V : Int) + δ₁) + (δ₁ - δ₂) := by ring
        _ = δ₁ - δ₂ := by rw [heq]; ring
    omega
  · exact ⟨rfl, by omega⟩
  · exfalso
    have hd : (1 : Int) ≤ (D₁ : Int) - (D₂ : Int) := by omega
    have hm : (1 : Int) * (V : Int) ≤ ((D₁ : Int) - (D₂ : Int)) * (V : Int) :=
      Int.mul_le_mul_of_nonneg_right hd (by omega)
    have hdiff : ((D₁ : Int) - (D₂ : Int)) * (V : Int) = δ₂ - δ₁ := by
      calc ((D₁ : Int) - (D₂ : Int)) * (V : Int)
          = ((D₁ : Int) * (V : Int) + δ₁) - ((D₂ : Int) * (V : Int) + δ₂) + (δ₂ - δ₁) := by ring
        _ = δ₂ - δ₁ := by rw [heq]; ring
    omega

private theorem source_diff_decomp {L₁ L₂ k : Nat} (G : SharplyTwoTransitiveFamily k)
    (X : Fin L₁ → NormalizedRuler k) (Y : Fin L₂ → NormalizedRuler k)
    (hY : ∀ j : Fin L₂, (Y j).scope ≤ dtsDifferenceCount L₂ k)
    (s : WildKotzigSource L₁ L₂ k) {u v : Fin (k + 1)} (huv : u.1 < v.1) :
    let V := L₂ * (k * (k + 1)) + 1
    let B := dtsDifferenceCount L₂ k
    let d := (wildKotzigSourceRuler G X Y hY s).marks v -
               (wildKotzigSourceRuler G X Y hY s).marks u
    match s with
    | Sum.inl j =>
        (d : Int) = (0 : Nat) * (V : Int) + (((Y j).marks v - (Y j).marks u : Nat) : Int) ∧
          1 ≤ (Y j).marks v - (Y j).marks u ∧ (Y j).marks v - (Y j).marks u ≤ B
    | Sum.inr (Sum.inl i) =>
        (d : Int) = (((X i).marks v - (X i).marks u : Nat) : Int) * (V : Int) + 0 ∧
          1 ≤ (X i).marks v - (X i).marks u
    | Sum.inr (Sum.inr (i, (j, g))) =>
        (d : Int) = (((X i).marks v - (X i).marks u : Nat) : Int) * (V : Int) +
            (((Y j).marks (G.perms g v) : Int) - ((Y j).marks (G.perms g u) : Int)) ∧
          1 ≤ (X i).marks v - (X i).marks u ∧
          (((Y j).marks (G.perms g v) : Int) - ((Y j).marks (G.perms g u) : Int)) ≠ 0 ∧
          -(B : Int) ≤ ((Y j).marks (G.perms g v) : Int) - ((Y j).marks (G.perms g u) : Int) ∧
          ((Y j).marks (G.perms g v) : Int) - ((Y j).marks (G.perms g u) : Int) ≤ (B : Int) := by
  cases s with
  | inl j =>
      refine ⟨?_, (Y j).pos_diff_of_lt huv,
        Nat.le_trans ((Y j).diff_le_scope u v) (hY j)⟩
      dsimp [wildKotzigSourceRuler]
      omega
  | inr s' =>
      cases s' with
      | inl i =>
          refine ⟨?_, (X i).pos_diff_of_lt huv⟩
          dsimp [wildKotzigSourceRuler, scaleRuler]
          have hle : (X i).marks u ≤ (X i).marks v := (X i).mono (Nat.le_of_lt huv)
          have hmul : (L₂ * (k * (k + 1)) + 1) * (X i).marks v -
              (L₂ * (k * (k + 1)) + 1) * (X i).marks u =
              ((X i).marks v - (X i).marks u) * (L₂ * (k * (k + 1)) + 1) := by
            rw [Nat.mul_comm ((X i).marks v - (X i).marks u), ← Nat.mul_sub_left_distrib]
          rw [hmul]
          push_cast
          ring
      | inr ijg =>
          rcases ijg with ⟨i, ⟨j, g⟩⟩
          let σ := G.perms g
          have hposX : 1 ≤ (X i).marks v - (X i).marks u := (X i).pos_diff_of_lt huv
          have hleX : (X i).marks u ≤ (X i).marks v := (X i).mono (Nat.le_of_lt huv)
          have hfl_u := mixedNormalizedRuler_marks_floor (X i) (Y j) (hY j) σ u
          have hfl_v := mixedNormalizedRuler_marks_floor (X i) (Y j) (hY j) σ v
          have hmono_mix : (mixedNormalizedRuler (X i) (Y j) (hY j) σ).marks u ≤
              (mixedNormalizedRuler (X i) (Y j) (hY j) σ).marks v :=
            (mixedNormalizedRuler (X i) (Y j) (hY j) σ).mono (Nat.le_of_lt huv)
          have huv_ne : u ≠ v := fun h => by subst h; exact Nat.lt_irrefl _ huv
          have hσ_ne : σ u ≠ σ v := fun h => huv_ne (G.perm_injective g h)
          have hy_ne : (Y j).marks (σ u) ≠ (Y j).marks (σ v) :=
            fun h => hσ_ne ((Y j).marks_injective h)
          have hyu_le : (Y j).marks (σ u) ≤ dtsDifferenceCount L₂ k :=
            Nat.le_trans ((Y j).marks_le_scope _) (hY j)
          have hyv_le : (Y j).marks (σ v) ≤ dtsDifferenceCount L₂ k :=
            Nat.le_trans ((Y j).marks_le_scope _) (hY j)
          dsimp only [σ] at hy_ne hyu_le hyv_le
          refine ⟨?_, hposX, ?_, ?_, ?_⟩
          · dsimp [wildKotzigSourceRuler]
            rw [Int.ofNat_sub hmono_mix]
            dsimp [mixedNormalizedRuler]
            rw [Int.ofNat_sub hfl_v, Int.ofNat_sub hfl_u, Int.ofNat_sub hleX]
            push_cast
            ring
          · omega
          · omega
          · omega

/-- **Theorem 5 (Wild–Kotzig–Turgeon Perfect DTS Combining Theorem)**:
given a sharply 2-transitive permutation family `G` on `Fin (k + 1)`, combining any perfect
`(L₁, k)`-DTS `X` and perfect `(L₂, k)`-DTS `Y` produces a perfect
`(wildKotzigRulerCount L₁ L₂ k, k)`-DTS. -/
theorem wildKotzigCombine_isPerfectDTS {L₁ L₂ k : Nat} (G : SharplyTwoTransitiveFamily k)
    {X : Fin L₁ → NormalizedRuler k} {Y : Fin L₂ → NormalizedRuler k}
    (hX : IsPerfectDTS X) (hY : IsPerfectDTS Y) :
    IsPerfectDTS (wildKotzigCombine G X Y hY.2) := by
  let e := wildKotzigIndexEquiv L₁ L₂ k
  let V := L₂ * (k * (k + 1)) + 1
  let B₁ := dtsDifferenceCount L₁ k
  let B₂ := dtsDifferenceCount L₂ k
  have hV_eq : (V : Int) = 2 * (B₂ : Int) + 1 := by
    have h2 := two_mul_dtsDifferenceCount L₂ k
    have hnat : V = 2 * B₂ + 1 := by dsimp [V, B₂]; omega
    exact_mod_cast hnat
  refine ⟨?_, ?_⟩
  · -- 1) Pairwise distinct positive differences across all combined rulers
    intro r₁ r₂ u₁ v₁ u₂ v₂ h1 h2 heq
    let s₁ := e r₁
    let s₂ := e r₂
    have heq_int :
        (((wildKotzigSourceRuler G X Y hY.2 s₁).marks v₁ -
          (wildKotzigSourceRuler G X Y hY.2 s₁).marks u₁ : Nat) : Int) =
        (((wildKotzigSourceRuler G X Y hY.2 s₂).marks v₂ -
          (wildKotzigSourceRuler G X Y hY.2 s₂).marks u₂ : Nat) : Int) :=
      congrArg Nat.cast heq
    have hd₁ := source_diff_decomp G X Y hY.2 s₁ h1
    have hd₂ := source_diff_decomp G X Y hY.2 s₂ h2
    -- Split over the 3 × 3 source blocks; `quot_rem_unique` immediately kills all 6 off-diagonal pairs!
    suffices hs : s₁ = s₂ ∧ u₁ = u₂ ∧ v₁ = v₂ by
      exact ⟨e.injective hs.1, hs.2.1, hs.2.2⟩
    cases hs1 : s₁ with
    | inl j₁ =>
        rw [hs1] at hd₁ heq_int
        rcases hd₁ with ⟨he1, hp1, hle1⟩
        cases hs2 : s₂ with
        | inl j₂ =>
            rw [hs2] at hd₂ heq_int
            rcases hd₂ with ⟨he2, _, _⟩
            have hnat : (Y j₁).marks v₁ - (Y j₁).marks u₁ = (Y j₂).marks v₂ - (Y j₂).marks u₂ := by
              omega
            rcases hY.1 j₁ j₂ u₁ v₁ u₂ v₂ h1 h2 hnat with ⟨hj, hu, hv⟩
            exact ⟨congrArg Sum.inl hj, hu, hv⟩
        | inr s₂' =>
            cases s₂' with
            | inl i₂ =>
                rw [hs2] at hd₂ heq_int
                rcases hd₂ with ⟨he2, hp2⟩
                rw [he1, he2] at heq_int
                rcases quot_rem_unique hV_eq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ heq_int with
                  ⟨hD, _⟩
                omega
            | inr ijg₂ =>
                rcases ijg₂ with ⟨i₂, ⟨j₂, g₂⟩⟩
                rw [hs2] at hd₂ heq_int
                rcases hd₂ with ⟨he2, hp2, _, hlo2, hhi2⟩
                rw [he1, he2] at heq_int
                rcases quot_rem_unique hV_eq ⟨by omega, by omega⟩ ⟨hlo2, hhi2⟩ heq_int with ⟨hD, _⟩
                omega
    | inr s₁' =>
        cases s₁' with
        | inl i₁ =>
            rw [hs1] at hd₁ heq_int
            rcases hd₁ with ⟨he1, hp1⟩
            cases hs2 : s₂ with
            | inl j₂ =>
                rw [hs2] at hd₂ heq_int
                rcases hd₂ with ⟨he2, hp2, hle2⟩
                rw [he1, he2] at heq_int
                rcases quot_rem_unique hV_eq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ heq_int with
                  ⟨hD, _⟩
                omega
            | inr s₂' =>
                cases s₂' with
                | inl i₂ =>
                    rw [hs2] at hd₂ heq_int
                    rcases hd₂ with ⟨he2, hp2⟩
                    rw [he1, he2] at heq_int
                    rcases quot_rem_unique hV_eq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ heq_int with
                      ⟨hD, _⟩
                    rcases hX.1 i₁ i₂ u₁ v₁ u₂ v₂ h1 h2 hD with ⟨hi, hu, hv⟩
                    exact ⟨by subst hi; rfl, hu, hv⟩
                | inr ijg₂ =>
                    rcases ijg₂ with ⟨i₂, ⟨j₂, g₂⟩⟩
                    rw [hs2] at hd₂ heq_int
                    rcases hd₂ with ⟨he2, _, hne2, hlo2, hhi2⟩
                    rw [he1, he2] at heq_int
                    rcases quot_rem_unique hV_eq ⟨by omega, by omega⟩ ⟨hlo2, hhi2⟩ heq_int with
                      ⟨_, hδ⟩
                    exact False.elim (hne2 hδ.symm)
        | inr ijg₁ =>
            rcases ijg₁ with ⟨i₁, ⟨j₁, g₁⟩⟩
            rw [hs1] at hd₁ heq_int
            rcases hd₁ with ⟨he1, hp1, hne1, hlo1, hhi1⟩
            cases hs2 : s₂ with
            | inl j₂ =>
                rw [hs2] at hd₂ heq_int
                rcases hd₂ with ⟨he2, _, hle2⟩
                rw [he1, he2] at heq_int
                rcases quot_rem_unique hV_eq ⟨hlo1, hhi1⟩ ⟨by omega, by omega⟩ heq_int with ⟨hD, _⟩
                omega
            | inr s₂' =>
                cases s₂' with
                | inl i₂ =>
                    rw [hs2] at hd₂ heq_int
                    rcases hd₂ with ⟨he2, _⟩
                    rw [he1, he2] at heq_int
                    rcases quot_rem_unique hV_eq ⟨hlo1, hhi1⟩ ⟨by omega, by omega⟩ heq_int with
                      ⟨_, hδ⟩
                    exact False.elim (hne1 hδ)
                | inr ijg₂ =>
                    rcases ijg₂ with ⟨i₂, ⟨j₂, g₂⟩⟩
                    rw [hs2] at hd₂ heq_int
                    rcases hd₂ with ⟨he2, _, _, hlo2, hhi2⟩
                    rw [he1, he2] at heq_int
                    rcases quot_rem_unique hV_eq ⟨hlo1, hhi1⟩ ⟨hlo2, hhi2⟩ heq_int with ⟨hD, hδ⟩
                    -- `X` is a DTS, so `i₁ = i₂ ∧ u₁ = u₂ ∧ v₁ = v₂`!
                    rcases hX.1 i₁ i₂ u₁ v₁ u₂ v₂ h1 h2 hD with ⟨hi, hu, hv⟩
                    subst hi; subst hu; subst hv
                    -- Now `(Y j₁).marks (σ₁ v₁) - (Y j₁).marks (σ₁ u₁) = (Y j₂).marks (σ₂ v₁) - (Y j₂).marks (σ₂ u₁) ≠ 0`
                    have huv_ne : u₁ ≠ v₁ := fun h => by subst h; exact Nat.lt_irrefl _ h1
                    have hσ1_ne : G.perms g₁ u₁ ≠ G.perms g₁ v₁ :=
                      fun h => huv_ne (G.perm_injective g₁ h)
                    have hjg : j₁ = j₂ ∧ G.perms g₁ u₁ = G.perms g₂ u₁ ∧
                        G.perms g₁ v₁ = G.perms g₂ v₁ := by
                      rcases lt_trichotomy (G.perms g₁ u₁).1 (G.perms g₁ v₁).1 with
                        hlt1 | heq1 | hgt1
                      · have hm1 : (Y j₁).marks (G.perms g₁ u₁) < (Y j₁).marks (G.perms g₁ v₁) :=
                          (Y j₁).strictMono hlt1
                        have hm2 : (Y j₂).marks (G.perms g₂ u₁) < (Y j₂).marks (G.perms g₂ v₁) := by
                          omega
                        have hlt2 : (G.perms g₂ u₁).1 < (G.perms g₂ v₁).1 := by
                          by_contra hnot
                          have hle2' :
                              (Y j₂).marks (G.perms g₂ v₁) ≤ (Y j₂).marks (G.perms g₂ u₁) :=
                            (Y j₂).mono (by omega)
                          omega
                        have hdy : (Y j₁).marks (G.perms g₁ v₁) - (Y j₁).marks (G.perms g₁ u₁) =
                            (Y j₂).marks (G.perms g₂ v₁) - (Y j₂).marks (G.perms g₂ u₁) := by
                          omega
                        exact hY.1 j₁ j₂ (G.perms g₁ u₁) (G.perms g₁ v₁)
                          (G.perms g₂ u₁) (G.perms g₂ v₁) hlt1 hlt2 hdy
                      · exact False.elim (hσ1_ne (Fin.ext heq1))
                      · have hm1 : (Y j₁).marks (G.perms g₁ v₁) < (Y j₁).marks (G.perms g₁ u₁) :=
                          (Y j₁).strictMono hgt1
                        have hm2 : (Y j₂).marks (G.perms g₂ v₁) < (Y j₂).marks (G.perms g₂ u₁) := by
                          omega
                        have hgt2 : (G.perms g₂ v₁).1 < (G.perms g₂ u₁).1 := by
                          by_contra hnot
                          have hle2' :
                              (Y j₂).marks (G.perms g₂ u₁) ≤ (Y j₂).marks (G.perms g₂ v₁) :=
                            (Y j₂).mono (by omega)
                          omega
                        have hdy : (Y j₁).marks (G.perms g₁ u₁) - (Y j₁).marks (G.perms g₁ v₁) =
                            (Y j₂).marks (G.perms g₂ u₁) - (Y j₂).marks (G.perms g₂ v₁) := by
                          omega
                        rcases hY.1 j₁ j₂ (G.perms g₁ v₁) (G.perms g₁ u₁)
                          (G.perms g₂ v₁) (G.perms g₂ u₁) hgt1 hgt2 hdy with ⟨hj, hv', hu'⟩
                        exact ⟨hj, hu', hv'⟩
                    rcases hjg with ⟨hj, hsu, hsv⟩
                    subst hj
                    -- Sharp 2-transitivity forces `g₁ = g₂`!
                    have hgeq : g₁ = g₂ := G.unique_on_pair_eq u₁ v₁ g₁ g₂ huv_ne hsu hsv
                    subst hgeq
                    exact ⟨rfl, rfl, rfl⟩
  · -- 2) Scope bound `≤ dtsDifferenceCount (wildKotzigRulerCount L₁ L₂ k) k`
    intro r
    have htarget :
        dtsDifferenceCount (wildKotzigRulerCount L₁ L₂ k) k = V * B₁ + B₂ := by
      -- Multiply both sides by 2 and use `two_mul_dtsDifferenceCount`!
      have hmul2 :
          2 * dtsDifferenceCount (wildKotzigRulerCount L₁ L₂ k) k = 2 * (V * B₁ + B₂) := by
        rw [two_mul_dtsDifferenceCount, wildKotzigRulerCount_eq]
        have hB1 : 2 * B₁ = L₁ * (k * (k + 1)) := two_mul_dtsDifferenceCount L₁ k
        have hB2 : 2 * B₂ = L₂ * (k * (k + 1)) := two_mul_dtsDifferenceCount L₂ k
        have h2rhs : 2 * (V * B₁ + B₂) = V * (2 * B₁) + 2 * B₂ := by ring
        rw [h2rhs, hB1, hB2]
        dsimp [V]
        ring
      omega
    rw [htarget]
    change (wildKotzigSourceRuler G X Y hY.2 (e r)).scope ≤ V * B₁ + B₂
    cases s : e r with
    | inl j =>
        dsimp [wildKotzigSourceRuler, B₂]
        have hj := hY.2 j
        omega
    | inr s' =>
        cases s' with
        | inl i =>
            dsimp [wildKotzigSourceRuler, scaleRuler, NormalizedRuler.scope]
            have hi : (X i).marks ⟨k, Nat.lt_succ_self k⟩ ≤ B₁ := hX.2 i
            have hm := Nat.mul_le_mul_left V hi
            dsimp only [V, B₁, B₂] at hm ⊢
            omega
        | inr ijg =>
            rcases ijg with ⟨i, ⟨j, g⟩⟩
            dsimp [wildKotzigSourceRuler, mixedNormalizedRuler, NormalizedRuler.scope]
            have hi : (X i).marks ⟨k, Nat.lt_succ_self k⟩ ≤ B₁ := hX.2 i
            have hj : (Y j).marks (G.perms g ⟨k, Nat.lt_succ_self k⟩) ≤ B₂ :=
              Nat.le_trans ((Y j).marks_le_scope _) (hY.2 j)
            have hm := Nat.mul_le_mul_left V hi
            dsimp only [V, B₁, B₂] at hm hj ⊢
            omega

/-- **Proposition 6 (Sum-of-Lengths under Wild–Kotzig–Turgeon Combining)**:
combining a perfect `(L₁, k)`-DTS `X` (sum-of-lengths `S₁`) and a perfect `(L₂, k)`-DTS `Y`
(sum-of-lengths `S₂`) yields exact sum-of-lengths `(L₂ k (k + 1) + 1)² S₁ + S₂`. -/
theorem wildKotzigCombine_sumOfLengths {L₁ L₂ k : Nat} (G : SharplyTwoTransitiveFamily k)
    {X : Fin L₁ → NormalizedRuler k} {Y : Fin L₂ → NormalizedRuler k}
    (hY : ∀ j : Fin L₂, (Y j).scope ≤ dtsDifferenceCount L₂ k) :
    dtsSumOfLengths (wildKotzigCombine G X Y hY) =
      (L₂ * (k * (k + 1)) + 1) ^ 2 * dtsSumOfLengths X + dtsSumOfLengths Y := by
  unfold dtsSumOfLengths wildKotzigCombine
  rw [Equiv.sum_comp (wildKotzigIndexEquiv L₁ L₂ k)
    (fun s => (wildKotzigSourceRuler G X Y hY s).scope)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  let Q := k * (k + 1)
  let V := L₂ * Q + 1
  -- Evaluate the `V · X` block sum
  have hsumX :
      (∑ i : Fin L₁, (wildKotzigSourceRuler G X Y hY (Sum.inr (Sum.inl i))).scope) =
        V * ∑ i : Fin L₁, (X i).scope := by
    rw [Finset.mul_sum]
    rfl
  -- Evaluate the mixed block sum `(i, j, g)` via involution swapping `0` and `k`!
  have hsumW :
      (∑ i : Fin L₁, ∑ j : Fin L₂, ∑ g : Fin Q,
        (wildKotzigSourceRuler G X Y hY (Sum.inr (Sum.inr (i, (j, g))))).scope) =
      (L₂ * Q) * V * ∑ i : Fin L₁, (X i).scope := by
    by_cases hk0 : k = 0
    · subst hk0
      have hQ0 : Q = 0 := rfl
      simp [Q, V]
    · have hk_pos : 1 ≤ k := by omega
      let zeroIdx : Fin (k + 1) := 0
      let lastIdx : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      have h0last : zeroIdx ≠ lastIdx := by
        intro h
        have hv : (0 : Nat) = k := congrArg Fin.val h
        omega
      -- Involution `τ : Fin Q → Fin Q` swapping images of `0` and `lastIdx`
      have hex_swap : ∀ g : Fin Q, ∃! g' : Fin Q,
          G.perms g' zeroIdx = G.perms g lastIdx ∧ G.perms g' lastIdx = G.perms g zeroIdx := by
        intro g
        apply G.unique_on_pair zeroIdx lastIdx _ _ h0last
        intro hEq
        exact h0last (G.perm_injective g hEq.symm)
      let τ : Fin Q → Fin Q := fun g => Classical.choose (hex_swap g)
      have hτ_spec : ∀ g : Fin Q,
          G.perms (τ g) zeroIdx = G.perms g lastIdx ∧
            G.perms (τ g) lastIdx = G.perms g zeroIdx :=
        fun g => (Classical.choose_spec (hex_swap g)).1
      have hτ_inv : Function.Involutive τ := by
        intro g
        have h1 := hτ_spec (τ g)
        have h2 := hτ_spec g
        rcases G.unique_on_pair zeroIdx lastIdx (G.perms g zeroIdx) (G.perms g lastIdx)
            h0last (fun hEq => h0last (G.perm_injective g hEq)) with ⟨g₀, _, huniq⟩
        have ha : τ (τ g) = g₀ := huniq (τ (τ g)) ⟨h1.1.trans h2.2, h1.2.trans h2.1⟩
        have hb : g = g₀ := huniq g ⟨rfl, rfl⟩
        exact ha.trans hb.symm
      let eτ : Fin Q ≃ Fin Q :=
        { toFun := τ
          invFun := τ
          left_inv := hτ_inv
          right_inv := hτ_inv }
      -- For fixed `(i, j)`, sum over `g : Fin Q` equals `Q * V * (X i).scope`!
      have Dinner : ∀ (i : Fin L₁) (j : Fin L₂),
          (∑ g : Fin Q,
            (wildKotzigSourceRuler G X Y hY (Sum.inr (Sum.inr (i, (j, g))))).scope) =
          Q * V * (X i).scope := by
        intro i j
        have hcancel_y :
            (∑ g : Fin Q, (Y j).marks (G.perms g zeroIdx)) =
              (∑ g : Fin Q, (Y j).marks (G.perms g lastIdx)) := by
          rw [← Equiv.sum_comp eτ]
          refine Finset.sum_congr rfl fun g _ => ?_
          change (Y j).marks (G.perms (τ g) zeroIdx) = (Y j).marks (G.perms g lastIdx)
          rw [(hτ_spec g).1]
        -- Add `∑ g, (Y j).marks (G.perms g 0)` to LHS in `Nat` using `mixedNormalizedRuler_marks_floor`!
        have hadd_y :
            (∑ g : Fin Q,
              (wildKotzigSourceRuler G X Y hY (Sum.inr (Sum.inr (i, (j, g))))).scope) +
            (∑ g : Fin Q, (Y j).marks (G.perms g zeroIdx)) =
            (∑ g : Fin Q, (V * (X i).scope + (Y j).marks (G.perms g lastIdx))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun g _ => ?_
          dsimp [wildKotzigSourceRuler, mixedNormalizedRuler, NormalizedRuler.scope]
          have hfl := mixedNormalizedRuler_marks_floor (X i) (Y j) (hY j) (G.perms g) lastIdx
          change ((V * (X i).marks lastIdx + (Y j).marks (G.perms g lastIdx)) -
              (Y j).marks (G.perms g zeroIdx)) + (Y j).marks (G.perms g zeroIdx) =
            V * (X i).marks lastIdx + (Y j).marks (G.perms g lastIdx)
          dsimp [V, Q, zeroIdx] at hfl ⊢
          omega
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, ← hcancel_y] at hadd_y
        have hmul_assoc : Q * (V * (X i).scope) = Q * V * (X i).scope := by ring
        omega
      have houter :
          (∑ i : Fin L₁, ∑ j : Fin L₂, ∑ g : Fin Q,
            (wildKotzigSourceRuler G X Y hY (Sum.inr (Sum.inr (i, (j, g))))).scope) =
          ∑ i : Fin L₁, L₂ * (Q * V * (X i).scope) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hconst : ∀ j ∈ (Finset.univ : Finset (Fin L₂)),
            (∑ g : Fin Q,
              (wildKotzigSourceRuler G X Y hY (Sum.inr (Sum.inr (i, (j, g))))).scope) =
            Q * V * (X i).scope := fun j _ => Dinner i j
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      rw [houter, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
  change (∑ j : Fin L₂, (Y j).scope) +
      ((∑ i : Fin L₁, (wildKotzigSourceRuler G X Y hY (Sum.inr (Sum.inl i))).scope) +
       (∑ i : Fin L₁, ∑ j : Fin L₂, ∑ g : Fin Q,
         (wildKotzigSourceRuler G X Y hY (Sum.inr (Sum.inr (i, (j, g))))).scope)) =
    V ^ 2 * (∑ i : Fin L₁, (X i).scope) + (∑ j : Fin L₂, (Y j).scope)
  rw [hsumX, hsumW]
  dsimp [V]
  ring

/-! ## Iterated Wild–Kotzig–Turgeon Infinite Family and HOSC Encoding Memory Ratios -/

/-- Number of rulers `L_m` at iteration `m` starting from a base `(L₀, k)`-DTS:
`L₀` at `m = 0`, and `wildKotzigRulerCount L_m L₀ k` at `m + 1`. -/
def iteratedWildKotzigCount (L₀ k : Nat) : Nat → Nat
  | 0 => L₀
  | m + 1 => wildKotzigRulerCount (iteratedWildKotzigCount L₀ k m) L₀ k

/-- Multiplicative closed form `k (k + 1) · L_m + 1 = (k (k + 1) · L₀ + 1)^(m + 1)`. -/
theorem iteratedWildKotzigCount_closed_form (L₀ k m : Nat) :
    (k * (k + 1)) * iteratedWildKotzigCount L₀ k m + 1 =
      ((k * (k + 1)) * L₀ + 1) ^ (m + 1) := by
  induction m with
  | zero => simp [iteratedWildKotzigCount]
  | succ m ih =>
      rw [iteratedWildKotzigCount, wildKotzigRulerCount_eq, pow_succ, ← ih]
      ring

theorem iteratedWildKotzigCount_strictMono {L₀ k : Nat} (hL₀ : 1 ≤ L₀) (hk : 1 ≤ k) :
    StrictMono (iteratedWildKotzigCount L₀ k) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rw [iteratedWildKotzigCount, wildKotzigRulerCount_eq]
  have hQ : 1 ≤ k * (k + 1) := by
    have : 1 * 1 ≤ k * (k + 1) := Nat.mul_le_mul hk (by omega)
    omega
  omega

/-- Iterated perfect `(L_m, k)`-DTS family together with its proof of `IsPerfectDTS` at step `m`. -/
def iteratedWildKotzigSigma {L₀ k : Nat} (G : SharplyTwoTransitiveFamily k)
    (A₀ : Fin L₀ → NormalizedRuler k) (hA₀ : IsPerfectDTS A₀) :
    (m : Nat) → { A : Fin (iteratedWildKotzigCount L₀ k m) → NormalizedRuler k // IsPerfectDTS A }
  | 0 => ⟨A₀, hA₀⟩
  | m + 1 =>
      let prev := iteratedWildKotzigSigma G A₀ hA₀ m
      ⟨wildKotzigCombine G prev.1 A₀ hA₀.2,
       wildKotzigCombine_isPerfectDTS G prev.2 hA₀⟩

/-- The `m`-th iterated perfect `(L_m, k)`-DTS constructed from `A₀`. -/
def iteratedWildKotzigDTS {L₀ k : Nat} (G : SharplyTwoTransitiveFamily k)
    (A₀ : Fin L₀ → NormalizedRuler k) (hA₀ : IsPerfectDTS A₀) (m : Nat) :
    Fin (iteratedWildKotzigCount L₀ k m) → NormalizedRuler k :=
  (iteratedWildKotzigSigma G A₀ hA₀ m).1

theorem iteratedWildKotzigDTS_isPerfect {L₀ k : Nat} (G : SharplyTwoTransitiveFamily k)
    (A₀ : Fin L₀ → NormalizedRuler k) (hA₀ : IsPerfectDTS A₀) (m : Nat) :
    IsPerfectDTS (iteratedWildKotzigDTS G A₀ hA₀ m) :=
  (iteratedWildKotzigSigma G A₀ hA₀ m).2

/-- **Universal Polynomial Invariant of Iterated Wild–Kotzig–Turgeon DTSs**:
writing `P = k * (k + 1) / 2` and `S₀ = dtsSumOfLengths A₀`, every iterate `m ≥ 0` satisfies the
exact fraction-free quadratic law
`(P * L₀ ^ 2 + L₀) * dtsSumOfLengths A_m = S₀ * (P * L_m ^ 2 + L_m)`. -/
theorem iteratedWildKotzig_polynomial_invariant {L₀ k : Nat} (G : SharplyTwoTransitiveFamily k)
    (A₀ : Fin L₀ → NormalizedRuler k) (hA₀ : IsPerfectDTS A₀) (m : Nat) :
    let P := k * (k + 1) / 2
    let L_m := iteratedWildKotzigCount L₀ k m
    (P * L₀ ^ 2 + L₀) * dtsSumOfLengths (iteratedWildKotzigDTS G A₀ hA₀ m) =
      dtsSumOfLengths A₀ * (P * L_m ^ 2 + L_m) := by
  have h2P : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
    simpa [dtsDifferenceCount] using two_mul_dtsDifferenceCount 1 k
  induction m with
  | zero =>
      dsimp [iteratedWildKotzigDTS, iteratedWildKotzigSigma, iteratedWildKotzigCount]
      ring
  | succ m ih =>
      dsimp only at ih ⊢
      have hstep :
          dtsSumOfLengths (iteratedWildKotzigDTS G A₀ hA₀ (m + 1)) =
            (L₀ * (k * (k + 1)) + 1) ^ 2 *
              dtsSumOfLengths (iteratedWildKotzigDTS G A₀ hA₀ m) +
            dtsSumOfLengths A₀ :=
        wildKotzigCombine_sumOfLengths G hA₀.2
      have hcount :
          iteratedWildKotzigCount L₀ k (m + 1) =
            iteratedWildKotzigCount L₀ k m * L₀ * (k * (k + 1)) +
              iteratedWildKotzigCount L₀ k m + L₀ :=
        wildKotzigRulerCount_eq _ L₀ k
      rw [← h2P] at hstep hcount
      rw [hstep, hcount, Nat.mul_add]
      -- Substitute `(P * L₀^2 + L₀) * S_m` using `ih` after commuting `(L₀ * (2 * P) + 1)^2`
      have hcomm :
          ((k * (k + 1) / 2) * L₀ ^ 2 + L₀) *
            ((L₀ * (2 * (k * (k + 1) / 2)) + 1) ^ 2 *
              dtsSumOfLengths (iteratedWildKotzigDTS G A₀ hA₀ m)) =
          (L₀ * (2 * (k * (k + 1) / 2)) + 1) ^ 2 *
            (((k * (k + 1) / 2) * L₀ ^ 2 + L₀) *
              dtsSumOfLengths (iteratedWildKotzigDTS G A₀ hA₀ m)) := by ring
      rw [hcomm, ih]
      ring

/-- **Zero-Excess `k = 3` Iterated HOSC Encoding Memory Formula**:
given a zero-excess perfect `(L₀, 3)`-DTS `A₀` (`L₀ ≥ 1`, `dtsSumOfLengths A₀ = 5 L₀² + L₀`),
the `m`-th iterated perfect `(L_m, 3)`-DTS `A_m` has exact HOSC encoding memory ratio
`5 / 6 + 1 / (6 * (6 L₀ + 1)) + (5 L₀ + 1) / (6 * (6 L₀ + 1) * L_m)`. -/
theorem iteratedWildKotzig_k3_hoscMemoryRatio {L₀ : Nat} (hL₀ : 1 ≤ L₀)
    (A₀ : Fin L₀ → NormalizedRuler 3) (hA₀ : IsPerfectDTS A₀)
    (hS₀ : dtsSumOfLengths A₀ = 5 * L₀ ^ 2 + L₀) (m : Nat) :
    let L_m := iteratedWildKotzigCount L₀ 3 m
    hoscEncodingMemoryRatio 6 (iteratedWildKotzigDTS agl1F4Family A₀ hA₀ m) =
      (5 : Rat) / 6 + (1 : Rat) / (6 * (6 * (L₀ : Rat) + 1)) +
        (5 * (L₀ : Rat) + 1) / (6 * (6 * (L₀ : Rat) + 1) * (L_m : Rat)) := by
  intro L_m
  have hLm_pos : 1 ≤ L_m := by
    induction m with
    | zero => exact hL₀
    | succ m ih =>
        dsimp [L_m]
        rw [iteratedWildKotzigCount, wildKotzigRulerCount_eq]
        omega
  have hinv := iteratedWildKotzig_polynomial_invariant agl1F4Family A₀ hA₀ m
  have hP3 : 3 * (3 + 1) / 2 = 6 := by decide
  dsimp only at hinv
  rw [hP3, hS₀] at hinv
  -- Cancel `L₀ ≥ 1` in `Nat`: `(6 * L₀ + 1) * S_m = (5 * L₀ + 1) * (6 * L_m^2 + L_m)`
  have hinv_cancel :
      (6 * L₀ + 1) * dtsSumOfLengths (iteratedWildKotzigDTS agl1F4Family A₀ hA₀ m) =
        (5 * L₀ + 1) * (6 * L_m ^ 2 + L_m) := by
    have hmul : L₀ * ((6 * L₀ + 1) *
        dtsSumOfLengths (iteratedWildKotzigDTS agl1F4Family A₀ hA₀ m)) =
      L₀ * ((5 * L₀ + 1) * (6 * L_m ^ 2 + L_m)) := by
      calc L₀ * ((6 * L₀ + 1) * dtsSumOfLengths (iteratedWildKotzigDTS agl1F4Family A₀ hA₀ m))
          = (6 * L₀ ^ 2 + L₀) * dtsSumOfLengths (iteratedWildKotzigDTS agl1F4Family A₀ hA₀ m) := by ring
        _ = (5 * L₀ ^ 2 + L₀) * (6 * L_m ^ 2 + L_m) := hinv
        _ = L₀ * ((5 * L₀ + 1) * (6 * L_m ^ 2 + L_m)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hinv_rat :
      ((6 * (L₀ : Rat) + 1)) * (dtsSumOfLengths (iteratedWildKotzigDTS agl1F4Family A₀ hA₀ m) : Rat) =
        (5 * (L₀ : Rat) + 1) * (6 * (L_m : Rat) ^ 2 + (L_m : Rat)) := by
    dsimp only [L_m] at hinv_cancel ⊢
    exact_mod_cast hinv_cancel
  have hL0_ne : (6 * (L₀ : Rat) + 1) ≠ 0 :=
    ne_of_gt (by exact_mod_cast (show 0 < 6 * L₀ + 1 by omega))
  have hL0_ne' : (1 : Rat) + (L₀ : Rat) * 6 ≠ 0 := by
    intro h
    apply hL0_ne
    have heq : (6 : Rat) * (L₀ : Rat) + 1 = 1 + (L₀ : Rat) * 6 := by ring
    rw [heq]
    exact h
  have hL0_ne2 : (L₀ : Rat) * 6 + 1 ≠ 0 := by
    intro h
    apply hL0_ne
    rw [mul_comm (6 : Rat)]
    exact h
  have hLm_ne : (L_m : Rat) ≠ 0 :=
    ne_of_gt (by exact_mod_cast (show 0 < L_m by omega))
  have hSm_eq :
      (dtsSumOfLengths (iteratedWildKotzigDTS agl1F4Family A₀ hA₀ m) : Rat) =
        (5 * (L₀ : Rat) + 1) * (6 * (L_m : Rat) ^ 2 + (L_m : Rat)) / (6 * (L₀ : Rat) + 1) := by
    rw [eq_div_iff hL0_ne, mul_comm]
    exact hinv_rat
  unfold hoscEncodingMemoryRatio
  change (dtsSumOfLengths (iteratedWildKotzigDTS agl1F4Family A₀ hA₀ m) : Rat) /
      ((6 : Rat) * (L_m : Rat) ^ 2) = _
  rw [hSm_eq]
  field_simp [hL0_ne, hL0_ne', hL0_ne2, hLm_ne]
  ring

/-- **General `k = 4` Iterated HOSC Encoding Memory Formula**:
given a perfect `(L₀, 4)`-DTS `A₀` (`L₀ ≥ 1`) with sum-of-lengths `S₀`, the `m`-th iterated
perfect `(L_m, 4)`-DTS `A_m` has exact HOSC encoding memory ratio
`(10 * S₀) / (11 * L₀ * (10 * L₀ + 1)) + S₀ / (11 * L₀ * (10 * L₀ + 1) * L_m)`. -/
theorem iteratedWildKotzig_k4_hoscMemoryRatio {L₀ : Nat} (hL₀ : 1 ≤ L₀)
    (A₀ : Fin L₀ → NormalizedRuler 4) (hA₀ : IsPerfectDTS A₀) (m : Nat) :
    let L_m := iteratedWildKotzigCount L₀ 4 m
    let S₀ : Rat := (dtsSumOfLengths A₀ : Rat)
    hoscEncodingMemoryRatio 11 (iteratedWildKotzigDTS agl1F5Family A₀ hA₀ m) =
      (10 * S₀) / (11 * (L₀ : Rat) * (10 * (L₀ : Rat) + 1)) +
        S₀ / (11 * (L₀ : Rat) * (10 * (L₀ : Rat) + 1) * (L_m : Rat)) := by
  intro L_m S₀
  have hLm_pos : 1 ≤ L_m := by
    induction m with
    | zero => exact hL₀
    | succ m ih =>
        dsimp [L_m]
        rw [iteratedWildKotzigCount, wildKotzigRulerCount_eq]
        omega
  have hinv := iteratedWildKotzig_polynomial_invariant agl1F5Family A₀ hA₀ m
  have hP4 : 4 * (4 + 1) / 2 = 10 := by decide
  dsimp only at hinv
  rw [hP4] at hinv
  have hinv_rat :
      (10 * (L₀ : Rat) ^ 2 + (L₀ : Rat)) *
        (dtsSumOfLengths (iteratedWildKotzigDTS agl1F5Family A₀ hA₀ m) : Rat) =
      S₀ * (10 * (L_m : Rat) ^ 2 + (L_m : Rat)) := by
    dsimp only [S₀, L_m]
    exact_mod_cast hinv
  have hL0_ne : (L₀ : Rat) ≠ 0 := ne_of_gt (by exact_mod_cast (show 0 < L₀ by omega))
  have hL01_ne : (10 * (L₀ : Rat) + 1) ≠ 0 :=
    ne_of_gt (by exact_mod_cast (show 0 < 10 * L₀ + 1 by omega))
  have hLm_ne : (L_m : Rat) ≠ 0 := ne_of_gt (by exact_mod_cast (show 0 < L_m by omega))
  have hSm_eq :
      (dtsSumOfLengths (iteratedWildKotzigDTS agl1F5Family A₀ hA₀ m) : Rat) =
        S₀ * (10 * (L_m : Rat) ^ 2 + (L_m : Rat)) / ((L₀ : Rat) * (10 * (L₀ : Rat) + 1)) := by
    rw [eq_div_iff (mul_ne_zero hL0_ne hL01_ne)]
    calc (dtsSumOfLengths (iteratedWildKotzigDTS agl1F5Family A₀ hA₀ m) : Rat) *
          ((L₀ : Rat) * (10 * (L₀ : Rat) + 1))
        = (10 * (L₀ : Rat) ^ 2 + (L₀ : Rat)) *
          (dtsSumOfLengths (iteratedWildKotzigDTS agl1F5Family A₀ hA₀ m) : Rat) := by ring
      _ = S₀ * (10 * (L_m : Rat) ^ 2 + (L_m : Rat)) := hinv_rat
  unfold hoscEncodingMemoryRatio
  change (dtsSumOfLengths (iteratedWildKotzigDTS agl1F5Family A₀ hA₀ m) : Rat) /
      ((11 : Rat) * (L_m : Rat) ^ 2) = _
  rw [hSm_eq]
  field_simp [hL0_ne, hL01_ne, hLm_ne]

end TruthMines.Results.DifferenceTriangleSets
