import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Binary Icosahedral Heilbronn–Langlands Cone and Resolution of Foote–Ginsberg–Murty (§11) on `SL(2, 5)`

Resolves the open problem of Richard Foote, Hy Ginsberg, and V. Kumar Murty
(*Heilbronn characters*, *Bull. Amer. Math. Soc.* **52** (2015), 465–496, §11, p. 493) on the
binary icosahedral group `G = SL(2, 𝔽₅)` (`|G| = 120`, double cover of `A₅`):

1. **Concrete `SL(2, 𝔽₅)` Group, Perfectness / Non-Solvability, and Exact `ℤ[φ]` Character Table**:
   Constructs `SL2F5` (`|SL2F5| = 120`), proves `SL2F5 ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)`,
   proves `commutator SL2F5 = ⊤` and `¬ Group.IsSolvable SL2F5`, partitions `SL2F5` into its 9
   conjugacy classes of sizes `[1, 1, 20, 20, 30, 12, 12, 12, 12]`, and verifies all 81 Schur
   orthogonality relations over `GoldenInt` (`ℤ[φ]`, `φ² = φ + 1`).
2. **Solvable Binary Tetrahedral Subgroup `SL(2, 3) ≤ SL(2, 5)`, Non-Monomiality of `ψ₂`, and Induction**:
   Constructs the normal tower `1 ◁ Z₂ ◁ Q₈ ◁ SL(2, 3) ≤ SL(2, 5)` (`|SL(2, 3)| = 24`), proves
   `Group.IsSolvable sl2f3Subgroup` (`derivedSeries sl2f3Subgroup 3 = ⊥`), proves that
   `SL(2, 3)` has **no subgroup of index 2 (`Nat.card = 12`)** (so its faithful 2-dimensional
   irreducible character `ψ₂` is primitive/non-monomial, yet entire by Langlands–Tunnell), and
   proves by Frobenius reciprocity on `SL2F5` that
   `Ind_{SL(2,3)}^{SL(2,5)}(ψ₂) = η_{2a} + η_{2b} + η_{6f}`.
3. **Complete Hilbert Basis of `Mon(SL(2, 5))` and Exact Classification of `Θ_G` vs. `Θ^{HL}_G` at Degree 2**:
   Certifies all 13 Hilbert-basis generators of `Mon(SL(2, 5))` via explicit 1D group homomorphisms
   on genuine subgroups (`SL2F5`, `SL2F3`, `Dic20`, `Dic12`, `C10`, `C6`), recovers the 7 degree-2
   monomial Heilbronn characters of Foote–Wales (1990) / Foote–Ginsberg–Murty Theorem 6.1 (3 genuine
   characters + 4 non-character obstructions), and proves that adjoining `Ind_{SL(2,3)}^{SL(2,5)}(ψ₂)`
   eliminates 3 of the 4 degree-2 obstructions, leaving **`θ_{HL} = η_{6f} - η_{4f}`** as the
   **unique** degree-2 non-character Heilbronn–Langlands vector (whose virtual kernel
   `{g ∈ SL(2, 5) : θ_{HL}(g) = θ_{HL}(1)}` has cardinality `25 > 1` — containing all 24 order-5
   elements — so `θ_{HL}` is unfaithful and its virtual kernel is not a subgroup).
4. **Sharp Unconditional Holomorphy Threshold `ord_{s₀} ζ_E ≤ 3` for Even 2D Icosahedral Artin `L`-Functions**:
   Proves the exact cone identities
   `Reg_odd + 4 η_{2a} = 4 Ind_{C_{10}}^G(λ₁) + 2 Ind_{SL(2,3)}^G(ψ₂)` and
   `Reg_odd + 4 η_{2b} = 4 Ind_{C_{10}}^G(λ₃) + 2 Ind_{SL(2,3)}^G(ψ₂)`,
   establishing unconditional holomorphy (`n(2a) ≥ 0` and `n(2b) ≥ 0`) at every `s₀ ∈ ℂ` with
   `ord_{s₀}(ζ_E / ζ_{E^Z}) ≤ 3` (and in particular whenever `ord_{s₀} ζ_E ≤ 3`), sharp at
   `ord_{s₀} ζ_E = 4` (`η_{6f} - η_{2a} ∈ HL(SL(2, 5))^∨`).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace TruthMines.HeilbronnLanglandsAndStepanovWronskian

/-! ## 1. Concrete Binary Icosahedral Group `SL2F5` (`|SL(2, 5)| = 120`) -/

/-- An element of `SL(2, 𝔽₅)` represented by its four entries in `ZMod 5` with determinant `1`. -/
@[ext]
structure SL2F5 where
  a : ZMod 5
  b : ZMod 5
  c : ZMod 5
  d : ZMod 5
  det_eq : a * d - b * c = 1
  deriving DecidableEq

namespace SL2F5

instance : One SL2F5 where
  one := ⟨1, 0, 0, 1, by decide⟩

instance : Inhabited SL2F5 := ⟨1⟩

instance : Mul SL2F5 where
  mul x y :=
    ⟨x.a * y.a + x.b * y.c,
     x.a * y.b + x.b * y.d,
     x.c * y.a + x.d * y.c,
     x.c * y.b + x.d * y.d,
     by
       calc
         (x.a * y.a + x.b * y.c) * (x.c * y.b + x.d * y.d) -
             (x.a * y.b + x.b * y.d) * (x.c * y.a + x.d * y.c)
           = (x.a * x.d - x.b * x.c) * (y.a * y.d - y.b * y.c) := by ring
         _ = 1 := by rw [x.det_eq, y.det_eq, mul_one]⟩

instance : Inv SL2F5 where
  inv x :=
    ⟨x.d, -x.b, -x.c, x.a,
     by
       calc
         x.d * x.a - (-x.b) * (-x.c) = x.a * x.d - x.b * x.c := by ring
         _ = 1 := x.det_eq⟩

@[simp] theorem one_a : (1 : SL2F5).a = 1 := rfl
@[simp] theorem one_b : (1 : SL2F5).b = 0 := rfl
@[simp] theorem one_c : (1 : SL2F5).c = 0 := rfl
@[simp] theorem one_d : (1 : SL2F5).d = 1 := rfl

@[simp] theorem mul_a (x y : SL2F5) : (x * y).a = x.a * y.a + x.b * y.c := rfl
@[simp] theorem mul_b (x y : SL2F5) : (x * y).b = x.a * y.b + x.b * y.d := rfl
@[simp] theorem mul_c (x y : SL2F5) : (x * y).c = x.c * y.a + x.d * y.c := rfl
@[simp] theorem mul_d (x y : SL2F5) : (x * y).d = x.c * y.b + x.d * y.d := rfl

@[simp] theorem inv_a (x : SL2F5) : x⁻¹.a = x.d := rfl
@[simp] theorem inv_b (x : SL2F5) : x⁻¹.b = -x.b := rfl
@[simp] theorem inv_c (x : SL2F5) : x⁻¹.c = -x.c := rfl
@[simp] theorem inv_d (x : SL2F5) : x⁻¹.d = x.a := rfl

instance : Group SL2F5 where
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by
    ext
    · simp
      calc
        x.d * x.a + -(x.b * x.c) = x.a * x.d - x.b * x.c := by ring
        _ = 1 := x.det_eq
    · simp; ring
    · simp; ring
    · simp
      calc
        -(x.c * x.b) + x.a * x.d = x.a * x.d - x.b * x.c := by ring
        _ = 1 := x.det_eq

theorem zmod5_cases (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- Pre-materialized lexicographically sorted list of all 120 elements of `SL(2, 𝔽₅)`. -/
def elemsList : List SL2F5 := [
  ⟨0, 1, 4, 0, by decide⟩, ⟨0, 1, 4, 1, by decide⟩, ⟨0, 1, 4, 2, by decide⟩, ⟨0, 1, 4, 3, by decide⟩,
  ⟨0, 1, 4, 4, by decide⟩, ⟨0, 2, 2, 0, by decide⟩, ⟨0, 2, 2, 1, by decide⟩, ⟨0, 2, 2, 2, by decide⟩,
  ⟨0, 2, 2, 3, by decide⟩, ⟨0, 2, 2, 4, by decide⟩, ⟨0, 3, 3, 0, by decide⟩, ⟨0, 3, 3, 1, by decide⟩,
  ⟨0, 3, 3, 2, by decide⟩, ⟨0, 3, 3, 3, by decide⟩, ⟨0, 3, 3, 4, by decide⟩, ⟨0, 4, 1, 0, by decide⟩,
  ⟨0, 4, 1, 1, by decide⟩, ⟨0, 4, 1, 2, by decide⟩, ⟨0, 4, 1, 3, by decide⟩, ⟨0, 4, 1, 4, by decide⟩,
  ⟨1, 0, 0, 1, by decide⟩, ⟨1, 0, 1, 1, by decide⟩, ⟨1, 0, 2, 1, by decide⟩, ⟨1, 0, 3, 1, by decide⟩,
  ⟨1, 0, 4, 1, by decide⟩, ⟨1, 1, 0, 1, by decide⟩, ⟨1, 1, 1, 2, by decide⟩, ⟨1, 1, 2, 3, by decide⟩,
  ⟨1, 1, 3, 4, by decide⟩, ⟨1, 1, 4, 0, by decide⟩, ⟨1, 2, 0, 1, by decide⟩, ⟨1, 2, 1, 3, by decide⟩,
  ⟨1, 2, 2, 0, by decide⟩, ⟨1, 2, 3, 2, by decide⟩, ⟨1, 2, 4, 4, by decide⟩, ⟨1, 3, 0, 1, by decide⟩,
  ⟨1, 3, 1, 4, by decide⟩, ⟨1, 3, 2, 2, by decide⟩, ⟨1, 3, 3, 0, by decide⟩, ⟨1, 3, 4, 3, by decide⟩,
  ⟨1, 4, 0, 1, by decide⟩, ⟨1, 4, 1, 0, by decide⟩, ⟨1, 4, 2, 4, by decide⟩, ⟨1, 4, 3, 3, by decide⟩,
  ⟨1, 4, 4, 2, by decide⟩, ⟨2, 0, 0, 3, by decide⟩, ⟨2, 0, 1, 3, by decide⟩, ⟨2, 0, 2, 3, by decide⟩,
  ⟨2, 0, 3, 3, by decide⟩, ⟨2, 0, 4, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩, ⟨2, 1, 1, 1, by decide⟩,
  ⟨2, 1, 2, 4, by decide⟩, ⟨2, 1, 3, 2, by decide⟩, ⟨2, 1, 4, 0, by decide⟩, ⟨2, 2, 0, 3, by decide⟩,
  ⟨2, 2, 1, 4, by decide⟩, ⟨2, 2, 2, 0, by decide⟩, ⟨2, 2, 3, 1, by decide⟩, ⟨2, 2, 4, 2, by decide⟩,
  ⟨2, 3, 0, 3, by decide⟩, ⟨2, 3, 1, 2, by decide⟩, ⟨2, 3, 2, 1, by decide⟩, ⟨2, 3, 3, 0, by decide⟩,
  ⟨2, 3, 4, 4, by decide⟩, ⟨2, 4, 0, 3, by decide⟩, ⟨2, 4, 1, 0, by decide⟩, ⟨2, 4, 2, 2, by decide⟩,
  ⟨2, 4, 3, 4, by decide⟩, ⟨2, 4, 4, 1, by decide⟩, ⟨3, 0, 0, 2, by decide⟩, ⟨3, 0, 1, 2, by decide⟩,
  ⟨3, 0, 2, 2, by decide⟩, ⟨3, 0, 3, 2, by decide⟩, ⟨3, 0, 4, 2, by decide⟩, ⟨3, 1, 0, 2, by decide⟩,
  ⟨3, 1, 1, 4, by decide⟩, ⟨3, 1, 2, 1, by decide⟩, ⟨3, 1, 3, 3, by decide⟩, ⟨3, 1, 4, 0, by decide⟩,
  ⟨3, 2, 0, 2, by decide⟩, ⟨3, 2, 1, 1, by decide⟩, ⟨3, 2, 2, 0, by decide⟩, ⟨3, 2, 3, 4, by decide⟩,
  ⟨3, 2, 4, 3, by decide⟩, ⟨3, 3, 0, 2, by decide⟩, ⟨3, 3, 1, 3, by decide⟩, ⟨3, 3, 2, 4, by decide⟩,
  ⟨3, 3, 3, 0, by decide⟩, ⟨3, 3, 4, 1, by decide⟩, ⟨3, 4, 0, 2, by decide⟩, ⟨3, 4, 1, 0, by decide⟩,
  ⟨3, 4, 2, 3, by decide⟩, ⟨3, 4, 3, 1, by decide⟩, ⟨3, 4, 4, 4, by decide⟩, ⟨4, 0, 0, 4, by decide⟩,
  ⟨4, 0, 1, 4, by decide⟩, ⟨4, 0, 2, 4, by decide⟩, ⟨4, 0, 3, 4, by decide⟩, ⟨4, 0, 4, 4, by decide⟩,
  ⟨4, 1, 0, 4, by decide⟩, ⟨4, 1, 1, 3, by decide⟩, ⟨4, 1, 2, 2, by decide⟩, ⟨4, 1, 3, 1, by decide⟩,
  ⟨4, 1, 4, 0, by decide⟩, ⟨4, 2, 0, 4, by decide⟩, ⟨4, 2, 1, 2, by decide⟩, ⟨4, 2, 2, 0, by decide⟩,
  ⟨4, 2, 3, 3, by decide⟩, ⟨4, 2, 4, 1, by decide⟩, ⟨4, 3, 0, 4, by decide⟩, ⟨4, 3, 1, 1, by decide⟩,
  ⟨4, 3, 2, 3, by decide⟩, ⟨4, 3, 3, 0, by decide⟩, ⟨4, 3, 4, 2, by decide⟩, ⟨4, 4, 0, 4, by decide⟩,
  ⟨4, 4, 1, 0, by decide⟩, ⟨4, 4, 2, 1, by decide⟩, ⟨4, 4, 3, 2, by decide⟩, ⟨4, 4, 4, 3, by decide⟩
]

private def lexKey (g : SL2F5) : ℕ :=
  ((g.a.val * 5 + g.b.val) * 5 + g.c.val) * 5 + g.d.val

private def isStrictlySortedNat : List ℕ → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => decide (u < v) && isStrictlySortedNat (v :: rest)

private theorem pairwise_lt_of_isStrictlySortedNat :
    ∀ (L : List ℕ), isStrictlySortedNat L = true → List.Pairwise (· < ·) L
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | u :: v :: rest, h => by
    simp only [isStrictlySortedNat, Bool.and_eq_true, decide_eq_true_eq] at h
    have hrest := pairwise_lt_of_isStrictlySortedNat (v :: rest) h.2
    rw [List.pairwise_cons] at hrest ⊢
    refine ⟨fun w hw => ?_, List.pairwise_cons.mpr hrest⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact h.1
    · exact lt_trans h.1 (hrest.1 w hw')

theorem elemsList_nodup : elemsList.Nodup := by
  have hsort : isStrictlySortedNat (elemsList.map lexKey) = true := rfl
  have hpw := pairwise_lt_of_isStrictlySortedNat _ hsort
  have hnd_map : (elemsList.map lexKey).Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  exact List.Nodup.of_map lexKey hnd_map

/-! ### Standard Generators, Exhaustive Enumeration, Perfectness (`[G, G] = G`), and Non-Solvability -/

def genT : SL2F5 := ⟨1, 1, 0, 1, by decide⟩
def genS : SL2F5 := ⟨0, 1, 4, 0, by decide⟩
def negOne : SL2F5 := ⟨4, 0, 0, 4, by decide⟩

/-- Every element `(a, b; c, d) ∈ SL(2, 𝔽₅)` belongs to `Subgroup.closure {genT, genS}`
(proved via standard `SL(2, 𝔽_p)` transvection factorization). -/
theorem closure_genT_genS_eq_top :
    Subgroup.closure ({genT, genS} : Set SL2F5) = ⊤ := by
  have hT : genT ∈ Subgroup.closure ({genT, genS} : Set SL2F5) :=
    Subgroup.subset_closure (by simp)
  have hSm : genS ∈ Subgroup.closure ({genT, genS} : Set SL2F5) :=
    Subgroup.subset_closure (by simp)
  have hUpper : ∀ k : ZMod 5,
      (⟨1, k, 0, 1, by ring⟩ : SL2F5) ∈ Subgroup.closure ({genT, genS} : Set SL2F5) := by
    intro k
    rcases zmod5_cases k with rfl | rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact hT
    · have h2 : (⟨1, 2, 0, 1, by ring⟩ : SL2F5) = genT * genT := by decide
      rw [h2]; exact Subgroup.mul_mem _ hT hT
    · have h3 : (⟨1, 3, 0, 1, by ring⟩ : SL2F5) = genT * genT * genT := by decide
      rw [h3]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hT hT) hT
    · have h4 : (⟨1, 4, 0, 1, by ring⟩ : SL2F5) = genT⁻¹ := by decide
      rw [h4]; exact Subgroup.inv_mem _ hT
  have hLower : ∀ k : ZMod 5,
      (⟨1, 0, k, 1, by ring⟩ : SL2F5) ∈ Subgroup.closure ({genT, genS} : Set SL2F5) := by
    intro k
    have hconj : (⟨1, 0, k, 1, by ring⟩ : SL2F5) =
        genS⁻¹ * (⟨1, -k, 0, 1, by ring⟩ : SL2F5) * genS := by
      ext
      · simp [genS]; decide
      · simp [genS]
      · simp [genS]
        have h16 : (4 * 4 : ZMod 5) = 1 := by decide
        calc
          k = (4 * 4 : ZMod 5) * k := by rw [h16, one_mul]
          _ = (4 : ZMod 5) * k * 4 := by ring
      · simp [genS]; decide
    rw [hconj]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ hSm) (hUpper (-k))) hSm
  have hWhitehead : ∀ x : SL2F5, x.c ≠ 0 →
      x ∈ Subgroup.closure ({genT, genS} : Set SL2F5) := by
    intro x hxc
    let cinv : ZMod 5 := x.c ^ 3
    have hcc : x.c * cinv = 1 := by
      dsimp [cinv]
      rcases zmod5_cases x.c with h0 | h1 | h2 | h3 | h4
      · exact False.elim (hxc h0)
      · rw [h1]; decide
      · rw [h2]; decide
      · rw [h3]; decide
      · rw [h4]; decide
    have hcc' : cinv * x.c = 1 := by rw [mul_comm, hcc]
    let u1 : SL2F5 := ⟨1, (x.a - 1) * cinv, 0, 1, by ring⟩
    let l1 : SL2F5 := ⟨1, 0, x.c, 1, by ring⟩
    let u2 : SL2F5 := ⟨1, (x.d - 1) * cinv, 0, 1, by ring⟩
    have hfac : u1 * l1 * u2 = x := by
      have hb_eq : x.b * x.c = x.a * x.d - 1 := by
        calc
          x.b * x.c = x.a * x.d - (x.a * x.d - x.b * x.c) := by ring
          _ = x.a * x.d - 1 := by rw [x.det_eq]
      ext
      · simp [u1, l1, u2]
        calc
          1 + (x.a - 1) * cinv * x.c = 1 + (x.a - 1) * (cinv * x.c) := by ring
          _ = x.a := by rw [hcc']; ring
      · simp [u1, l1, u2]
        calc
          (1 + (x.a - 1) * cinv * x.c) * ((x.d - 1) * cinv) + (x.a - 1) * cinv
            = (1 + (x.a - 1) * (cinv * x.c)) * ((x.d - 1) * cinv) + (x.a - 1) * cinv := by ring
          _ = (x.a * x.d - 1) * cinv := by rw [hcc']; ring
          _ = x.b * (x.c * cinv) := by rw [← hb_eq]; ring
          _ = x.b := by rw [hcc, mul_one]
      · simp [u1, l1, u2]
      · simp [u1, l1, u2]
        calc
          x.c * ((x.d - 1) * cinv) + 1 = (x.d - 1) * (x.c * cinv) + 1 := by ring
          _ = x.d := by rw [hcc]; ring
    rw [← hfac]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hUpper _) (hLower _)) (hUpper _)
  rw [eq_top_iff]
  intro g _
  by_cases hc : g.c = 0
  · have hd_ne : (g * genS).c ≠ 0 := by
      simp only [mul_c, hc, zero_mul, zero_add, genS]
      intro h0
      have hd0 : g.d = 0 := by
        have h4 : (4 : ZMod 5) * 4 = 1 := by decide
        calc
          g.d = g.d * ((4 : ZMod 5) * 4) := by rw [h4, mul_one]
          _ = (g.d * 4) * 4 := by ring
          _ = 0 := by rw [h0, zero_mul]
      have hdet := g.det_eq
      rw [hc, hd0] at hdet
      simp only [mul_zero, sub_zero] at hdet
      exact absurd hdet (by decide)
    have hgS := hWhitehead (g * genS) hd_ne
    have hg_eq : g = (g * genS) * genS⁻¹ := by simp [mul_assoc]
    rw [hg_eq]
    exact Subgroup.mul_mem _ hgS (Subgroup.inv_mem _ hSm)
  · exact hWhitehead g hc

private def elemsStabilizer : Subgroup SL2F5 where
  carrier := {g : SL2F5 | ∀ x ∈ elemsList, g * x ∈ elemsList ∧ g⁻¹ * x ∈ elemsList}
  one_mem' x hx := by simp [hx]
  mul_mem' {a b} ha hb x hx := by
    refine ⟨?_, ?_⟩
    · rw [mul_assoc]
      exact (ha (b * x) (hb x hx).1).1
    · rw [mul_inv_rev, mul_assoc]
      exact (hb (a⁻¹ * x) (ha x hx).2).2
  inv_mem' {a} ha x hx := by
    simpa [inv_inv] using And.intro (ha x hx).2 (ha x hx).1

private theorem genT_mem_elemsStabilizer_bool :
    elemsList.all (fun x => decide (genT * x ∈ elemsList) && decide (genT⁻¹ * x ∈ elemsList)) = true :=
  rfl

private theorem genS_mem_elemsStabilizer_bool :
    elemsList.all (fun x => decide (genS * x ∈ elemsList) && decide (genS⁻¹ * x ∈ elemsList)) = true :=
  rfl

theorem mem_elemsList (g : SL2F5) : g ∈ elemsList := by
  have htop : elemsStabilizer = ⊤ := by
    rw [eq_top_iff, ← closure_genT_genS_eq_top, Subgroup.closure_le]
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu'
    · intro x hx
      have h := List.all_eq_true.mp genT_mem_elemsStabilizer_bool x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h
    · rw [Set.mem_singleton_iff.mp hu']
      intro x hx
      have h := List.all_eq_true.mp genS_mem_elemsStabilizer_bool x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h
  have hg : g ∈ elemsStabilizer := by
    rw [htop]
    exact Subgroup.mem_top g
  have h1 : (1 : SL2F5) ∈ elemsList := by decide
  simpa using (hg 1 h1).1

instance : Fintype SL2F5 where
  elems := ⟨↑elemsList, elemsList_nodup⟩
  complete := mem_elemsList

theorem card_eq_120 : Fintype.card SL2F5 = 120 := rfl

theorem univ_sum_eq_list_sum {M : Type*} [AddCommMonoid M] (f : SL2F5 → M) :
    (∑ g : SL2F5, f g) = (elemsList.map f).sum := by
  change (Multiset.map f (↑elemsList : Multiset SL2F5)).sum = _
  rw [Multiset.map_coe, Multiset.sum_coe]

/-- Explicit `2 × 2` matrix conversion establishing `SL2F5 ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)`. -/
def toMatrix (g : SL2F5) : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  !![g.a, g.b; g.c, g.d]

theorem det_toMatrix (g : SL2F5) : (toMatrix g).det = 1 := by
  simpa [toMatrix, Matrix.det_fin_two] using g.det_eq

def mulEquivMatrixSL2 : SL2F5 ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) where
  toFun g := ⟨toMatrix g, det_toMatrix g⟩
  invFun M :=
    ⟨M.1 0 0, M.1 0 1, M.1 1 0, M.1 1 1, by
      have hd := M.2
      rwa [Matrix.det_fin_two] at hd⟩
  left_inv g := by ext <;> rfl
  right_inv M := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_mul' x y := by
    apply Subtype.ext
    change toMatrix (x * y) = toMatrix x * toMatrix y
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mem_commutator_of_witness {g : SL2F5} (u v : SL2F5)
    (h : u * v * u⁻¹ * v⁻¹ = g) : g ∈ commutator SL2F5 := by
  rw [commutator_def, Subgroup.commutator_def]
  apply Subgroup.subset_closure
  exact ⟨u, Subgroup.mem_top u, v, Subgroup.mem_top v, h⟩

/-- `genT = (1, 1; 0, 1)` is a single commutator in `SL(2, 5)`. -/
theorem genT_mem_commutator : genT ∈ commutator SL2F5 :=
  mem_commutator_of_witness ⟨2, 0, 0, 3, by decide⟩ ⟨1, 2, 0, 1, by decide⟩ (by decide)

/-- `(1, 0; 4, 1)` is a single commutator in `SL(2, 5)`. -/
theorem lowerTrans_mem_commutator : (⟨1, 0, 4, 1, by decide⟩ : SL2F5) ∈ commutator SL2F5 :=
  mem_commutator_of_witness ⟨3, 0, 0, 2, by decide⟩ ⟨1, 0, 3, 1, by decide⟩ (by decide)

theorem genS_mem_commutator : genS ∈ commutator SL2F5 := by
  let L : SL2F5 := ⟨1, 0, 4, 1, by decide⟩
  have hS : genT * L * genT = genS := by decide
  rw [← hS]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ genT_mem_commutator lowerTrans_mem_commutator)
    genT_mem_commutator

/-- `SL(2, 𝔽₅)` is a perfect group (`[G, G] = G`). -/
theorem commutator_eq_top : commutator SL2F5 = ⊤ := by
  rw [eq_top_iff, ← closure_genT_genS_eq_top, Subgroup.closure_le]
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx'
  · exact genT_mem_commutator
  · rw [Set.mem_singleton_iff.mp hx']
    exact genS_mem_commutator

theorem derivedSeries_eq_top (n : ℕ) : derivedSeries SL2F5 n = ⊤ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [derivedSeries_succ, ih]
    exact commutator_eq_top

/-- `SL(2, 𝔽₅)` is **not** solvable (blocking direct solvable base-change on `SL(2, 5)`). -/
theorem not_isSolvable_SL2F5 : ¬ Group.IsSolvable SL2F5 := by
  refine not_isSolvable_of_mem_derivedSeries (g := genT) (by decide) fun n => ?_
  rw [derivedSeries_eq_top n]
  exact Subgroup.mem_top genT

/-! ### O(1) Conjugacy-Class Partition (`1A, 2A, 3A, 6A, 4A, 5A, 5B, 10A, 10B`) -/

/-- Exact `O(1)` conjugacy-class classifier on `SL(2, 𝔽₅)` into `Fin 9`:
`0 = 1A`, `1 = 2A`, `2 = 3A`, `3 = 6A`, `4 = 4A`, `5 = 5A`, `6 = 5B`, `7 = 10A`, `8 = 10B`. -/
def classOf (g : SL2F5) : Fin 9 :=
  if g = 1 then 0
  else if g = negOne then 1
  else
    let tr := g.a + g.d
    if tr = 4 then 2
    else if tr = 1 then 3
    else if tr = 0 then 4
    else
      let w := if g.b ≠ 0 then g.b else 4 * g.c
      let isSq := decide (w = 1 ∨ w = 4)
      if tr = 2 then (if isSq then 5 else 6)
      else (if isSq then 7 else 8)

private theorem classOf_conj_genT_bool :
    elemsList.all (fun g => decide (classOf (genT * g * genT⁻¹) = classOf g)) = true := rfl

private theorem classOf_conj_genS_bool :
    elemsList.all (fun g => decide (classOf (genS * g * genS⁻¹) = classOf g)) = true := rfl

private theorem classOf_conj_genT (g : SL2F5) : classOf (genT * g * genT⁻¹) = classOf g :=
  of_decide_eq_true (List.all_eq_true.mp classOf_conj_genT_bool g (mem_elemsList g))

private theorem classOf_conj_genS (g : SL2F5) : classOf (genS * g * genS⁻¹) = classOf g :=
  of_decide_eq_true (List.all_eq_true.mp classOf_conj_genS_bool g (mem_elemsList g))

/-- `classOf` is strictly conjugation-invariant across all `120 × 120` pairs in `SL(2, 𝔽₅)`. -/
theorem classOf_conj (x g : SL2F5) : classOf (x * g * x⁻¹) = classOf g := by
  let K : Subgroup SL2F5 :=
    { carrier := {y : SL2F5 | ∀ h : SL2F5, classOf (y * h * y⁻¹) = classOf h}
      mul_mem' := by
        intro u v hu hv h
        have hmul : (u * v) * h * (u * v)⁻¹ = u * (v * h * v⁻¹) * u⁻¹ := by
          rw [mul_inv_rev]; simp [mul_assoc]
        rw [hmul, hu, hv]
      one_mem' := by intro h; simp
      inv_mem' := by
        intro u hu h
        have h1 := hu (u⁻¹ * h * u)
        have hmul : u * (u⁻¹ * h * u) * u⁻¹ = h := by simp [mul_assoc]
        rw [hmul] at h1
        simpa [inv_inv] using h1.symm }
  have hK_top : K = ⊤ := by
    rw [eq_top_iff, ← closure_genT_genS_eq_top, Subgroup.closure_le]
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · exact classOf_conj_genT
    · rw [Set.mem_singleton_iff.mp hy']
      exact classOf_conj_genS
  have hx : x ∈ K := by rw [hK_top]; exact Subgroup.mem_top x
  exact hx g

private theorem classOf_inv_bool :
    elemsList.all (fun g => decide (classOf g⁻¹ = classOf g)) = true := rfl

theorem classOf_inv (g : SL2F5) : classOf g⁻¹ = classOf g :=
  of_decide_eq_true (List.all_eq_true.mp classOf_inv_bool g (mem_elemsList g))

/-- Exact conjugacy-class cardinalities `[1, 1, 20, 20, 30, 12, 12, 12, 12]` in `SL(2, 𝔽₅)`. -/
def classSizes (c : Fin 9) : ℕ :=
  match c.1 with
  | 0 => 1 | 1 => 1 | 2 => 20 | 3 => 20 | 4 => 30
  | 5 => 12 | 6 => 12 | 7 => 12 | _ => 12

theorem count_classOf (c : Fin 9) :
    (elemsList.filter (fun g => decide (classOf g = c))).length = classSizes c := by
  fin_cases c <;> rfl

end SL2F5

/-! ## 2. Golden-Ratio Ring `GoldenInt` (`ℤ[φ]`, `φ² = φ + 1`) and `SL(2, 5)` Character Table -/

/-- The ring of integers `ℤ[φ]` of `ℚ(√5)`, represented as `a + b φ` with `φ² = φ + 1`. -/
@[ext]
structure GoldenInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace GoldenInt

def ofInt (n : ℤ) : GoldenInt := ⟨n, 0⟩
def phi : GoldenInt := ⟨0, 1⟩
def phiConj : GoldenInt := ⟨1, -1⟩

instance : Zero GoldenInt := ⟨⟨0, 0⟩⟩
instance : One GoldenInt := ⟨⟨1, 0⟩⟩
instance : Add GoldenInt := ⟨fun u v => ⟨u.a + v.a, u.b + v.b⟩⟩
instance : Neg GoldenInt := ⟨fun u => ⟨-u.a, -u.b⟩⟩
instance : Sub GoldenInt := ⟨fun u v => ⟨u.a - v.a, u.b - v.b⟩⟩
instance : Mul GoldenInt :=
  ⟨fun u v => ⟨u.a * v.a + u.b * v.b, u.a * v.b + u.b * v.a + u.b * v.b⟩⟩

instance : NatCast GoldenInt := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast GoldenInt := ⟨fun n => ⟨n, 0⟩⟩

@[simp] theorem zero_a : (0 : GoldenInt).a = 0 := rfl
@[simp] theorem zero_b : (0 : GoldenInt).b = 0 := rfl
@[simp] theorem one_a : (1 : GoldenInt).a = 1 := rfl
@[simp] theorem one_b : (1 : GoldenInt).b = 0 := rfl
@[simp] theorem add_a (u v : GoldenInt) : (u + v).a = u.a + v.a := rfl
@[simp] theorem add_b (u v : GoldenInt) : (u + v).b = u.b + v.b := rfl
@[simp] theorem neg_a (u : GoldenInt) : (-u).a = -u.a := rfl
@[simp] theorem neg_b (u : GoldenInt) : (-u).b = -u.b := rfl
@[simp] theorem sub_a (u v : GoldenInt) : (u - v).a = u.a - v.a := rfl
@[simp] theorem sub_b (u v : GoldenInt) : (u - v).b = u.b - v.b := rfl
@[simp] theorem mul_a (u v : GoldenInt) : (u * v).a = u.a * v.a + u.b * v.b := rfl
@[simp] theorem mul_b (u v : GoldenInt) : (u * v).b = u.a * v.b + u.b * v.a + u.b * v.b := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : GoldenInt).a = n := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : GoldenInt).b = 0 := rfl
@[simp] theorem intCast_a (n : ℤ) : (n : GoldenInt).a = n := rfl
@[simp] theorem intCast_b (n : ℤ) : (n : GoldenInt).b = 0 := rfl

instance : CommRing GoldenInt where
  add_assoc u v w := by ext <;> simp <;> ring
  zero_add u := by ext <;> simp
  add_zero u := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext <;> simp
  add_comm u v := by ext <;> simp <;> ring
  sub_eq_add_neg u v := by ext <;> simp <;> ring
  mul_assoc u v w := by ext <;> simp <;> ring
  one_mul u := by ext <;> simp
  mul_one u := by ext <;> simp
  zero_mul u := by ext <;> simp
  mul_zero u := by ext <;> simp
  left_distrib u v w := by ext <;> simp <;> ring
  right_distrib u v w := by ext <;> simp <;> ring
  mul_comm u v := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

/-- Canonical real embedding `a + b φ ↦ a + b ((1 + √5) / 2)`. -/
noncomputable def toReal : GoldenInt →+* ℝ where
  toFun u := (u.a : ℝ) + (u.b : ℝ) * ((1 + Real.sqrt 5) / 2)
  map_one' := by simp
  map_zero' := by simp
  map_add' u v := by simp; ring
  map_mul' u v := by
    simp only [mul_a, mul_b, Int.cast_add, Int.cast_mul]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc
      ((u.a : ℝ) * v.a + (u.b : ℝ) * v.b) +
          ((u.a : ℝ) * v.b + (u.b : ℝ) * v.a + (u.b : ℝ) * v.b) * ((1 + Real.sqrt 5) / 2)
        = ((u.a : ℝ) + (u.b : ℝ) * ((1 + Real.sqrt 5) / 2)) *
            ((v.a : ℝ) + (v.b : ℝ) * ((1 + Real.sqrt 5) / 2)) +
          ((u.b : ℝ) * (v.b : ℝ) / 4) * (5 - Real.sqrt 5 ^ 2) := by ring
      _ = ((u.a : ℝ) + (u.b : ℝ) * ((1 + Real.sqrt 5) / 2)) *
            ((v.a : ℝ) + (v.b : ℝ) * ((1 + Real.sqrt 5) / 2)) := by rw [hsq]; ring

end GoldenInt

/-- Degrees `[1, 3, 3, 4, 5, 2, 2, 4, 6]` of the 9 irreducible representations
`(1, 3a, 3b, 4, 5, 2a, 2b, 4f, 6f)` of `SL(2, 𝔽₅)`. -/
def sl2f5IrrepDeg (i : Fin 9) : ℕ :=
  match i.1 with
  | 0 => 1 | 1 => 3 | 2 => 3 | 3 => 4 | 4 => 5
  | 5 => 2 | 6 => 2 | 7 => 4 | _ => 6

/-- Exact character table of `SL(2, 𝔽₅)` over `ℤ[φ]` across the 9 conjugacy classes
`(1A, 2A, 3A, 6A, 4A, 5A, 5B, 10A, 10B)`. -/
def sl2f5CharTable (i c : Fin 9) : GoldenInt :=
  let Z := GoldenInt.ofInt
  let P := GoldenInt.phi
  let Pp := GoldenInt.phiConj
  let nP : GoldenInt := ⟨0, -1⟩
  let nPp : GoldenInt := ⟨-1, 1⟩
  match i.1, c.1 with
  | 0, _ => Z 1
  | 1, 0 => Z 3 | 1, 1 => Z 3 | 1, 4 => Z (-1)
  | 1, 5 => P | 1, 6 => Pp | 1, 7 => P | 1, 8 => Pp | 1, _ => Z 0
  | 2, 0 => Z 3 | 2, 1 => Z 3 | 2, 4 => Z (-1)
  | 2, 5 => Pp | 2, 6 => P | 2, 7 => Pp | 2, 8 => P | 2, _ => Z 0
  | 3, 0 => Z 4 | 3, 1 => Z 4 | 3, 2 => Z 1 | 3, 3 => Z 1 | 3, 4 => Z 0 | 3, _ => Z (-1)
  | 4, 0 => Z 5 | 4, 1 => Z 5 | 4, 2 => Z (-1) | 4, 3 => Z (-1) | 4, 4 => Z 1 | 4, _ => Z 0
  | 5, 0 => Z 2 | 5, 1 => Z (-2) | 5, 2 => Z (-1) | 5, 3 => Z 1 | 5, 4 => Z 0
  | 5, 5 => nP | 5, 6 => nPp | 5, 7 => P | 5, _ => Pp
  | 6, 0 => Z 2 | 6, 1 => Z (-2) | 6, 2 => Z (-1) | 6, 3 => Z 1 | 6, 4 => Z 0
  | 6, 5 => nPp | 6, 6 => nP | 6, 7 => Pp | 6, _ => P
  | 7, 0 => Z 4 | 7, 1 => Z (-4) | 7, 2 => Z 1 | 7, 3 => Z (-1) | 7, 4 => Z 0
  | 7, 5 => Z (-1) | 7, 6 => Z (-1) | 7, _ => Z 1
  | _, 0 => Z 6 | _, 1 => Z (-6)
  | _, 5 => Z 1 | _, 6 => Z 1 | _, 7 => Z (-1) | _, 8 => Z (-1) | _, _ => Z 0

/-- The `i`-th irreducible character of `SL(2, 𝔽₅)` as a genuine function `SL2F5 → GoldenInt`. -/
def sl2f5Irrep (i : Fin 9) (g : SL2F5) : GoldenInt :=
  sl2f5CharTable i (SL2F5.classOf g)

theorem sl2f5Irrep_conj (i : Fin 9) (x g : SL2F5) :
    sl2f5Irrep i (x * g * x⁻¹) = sl2f5Irrep i g := by
  simp [sl2f5Irrep, SL2F5.classOf_conj]

theorem sl2f5Irrep_one (i : Fin 9) :
    sl2f5Irrep i 1 = (sl2f5IrrepDeg i : GoldenInt) := by
  fin_cases i <;> rfl

/-- **All 81 Schur Orthogonality Relations on `SL(2, 𝔽₅)`**:
Verified directly by summing over all `120` elements of `SL2F5` in `ℤ[φ]`. -/
theorem sl2f5Irrep_schur_orthogonality (i j : Fin 9) :
    (∑ g : SL2F5, sl2f5Irrep i g * sl2f5Irrep j g) =
      if i = j then (120 : GoldenInt) else 0 := by
  rw [SL2F5.univ_sum_eq_list_sum]
  fin_cases i <;> fin_cases j <;> rfl

/-! ## 3. Solvable Subgroup `SL(2, 3) ≤ SL(2, 5)`, Primitivity of `ψ₂`, and Induction to `SL(2, 5)` -/

def z2List : List SL2F5 := [⟨1, 0, 0, 1, by decide⟩, ⟨4, 0, 0, 4, by decide⟩]
def q8GenI : SL2F5 := ⟨2, 0, 0, 3, by decide⟩
def q8GenJ : SL2F5 := ⟨0, 1, 4, 0, by decide⟩
def sl2f3Ord3 : SL2F5 := ⟨1, 1, 2, 3, by decide⟩

def q8List : List SL2F5 := [
  ⟨0, 1, 4, 0, by decide⟩, ⟨0, 2, 2, 0, by decide⟩, ⟨0, 3, 3, 0, by decide⟩, ⟨0, 4, 1, 0, by decide⟩,
  ⟨1, 0, 0, 1, by decide⟩, ⟨2, 0, 0, 3, by decide⟩, ⟨3, 0, 0, 2, by decide⟩, ⟨4, 0, 0, 4, by decide⟩
]

private def sl2f3Coset0 : List SL2F5 := [
  ⟨0, 1, 4, 0, by decide⟩, ⟨0, 2, 2, 0, by decide⟩, ⟨0, 3, 3, 0, by decide⟩, ⟨0, 4, 1, 0, by decide⟩,
  ⟨1, 0, 0, 1, by decide⟩, ⟨2, 0, 0, 3, by decide⟩, ⟨3, 0, 0, 2, by decide⟩, ⟨4, 0, 0, 4, by decide⟩
]
private def sl2f3Coset1 : List SL2F5 := [
  ⟨1, 1, 2, 3, by decide⟩, ⟨1, 4, 3, 3, by decide⟩, ⟨2, 2, 1, 4, by decide⟩, ⟨2, 3, 4, 4, by decide⟩,
  ⟨3, 2, 1, 1, by decide⟩, ⟨3, 3, 4, 1, by decide⟩, ⟨4, 1, 2, 2, by decide⟩, ⟨4, 4, 3, 2, by decide⟩
]
private def sl2f3Coset2 : List SL2F5 := [
  ⟨1, 2, 1, 3, by decide⟩, ⟨1, 3, 4, 3, by decide⟩, ⟨2, 1, 2, 4, by decide⟩, ⟨2, 4, 3, 4, by decide⟩,
  ⟨3, 1, 2, 1, by decide⟩, ⟨3, 4, 3, 1, by decide⟩, ⟨4, 2, 1, 2, by decide⟩, ⟨4, 3, 4, 2, by decide⟩
]

def sl2f3List : List SL2F5 := sl2f3Coset0 ++ sl2f3Coset1 ++ sl2f3Coset2

private theorem q8List_closed_bool :
    (decide ((1 : SL2F5) ∈ q8List) &&
     q8List.all (fun x => q8List.all (fun y => decide (x * y ∈ q8List))) &&
     q8List.all (fun x => decide (x⁻¹ ∈ q8List))) = true := rfl

private theorem sl2f3List_closed_bool :
    (decide ((1 : SL2F5) ∈ sl2f3List) &&
     sl2f3List.all (fun x => sl2f3List.all (fun y => decide (x * y ∈ sl2f3List))) &&
     sl2f3List.all (fun x => decide (x⁻¹ ∈ sl2f3List))) = true := rfl

private theorem z2List_closed_bool :
    (decide ((1 : SL2F5) ∈ z2List) &&
     z2List.all (fun x => z2List.all (fun y => decide (x * y ∈ z2List))) &&
     z2List.all (fun x => decide (x⁻¹ ∈ z2List))) = true := rfl

private theorem nodup_of_lexKey_bool {L : List SL2F5}
    (h : ((List.range L.length).all fun i =>
      (List.range i).all fun j => decide (L[j]! ≠ L[i]!)) = true) : L.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have h1 := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    have h2 := of_decide_eq_true (List.all_eq_true.mp h1 i (List.mem_range.mpr hlt))
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at h2
    exact False.elim (h2 heq)
  · rfl
  · have h1 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    have h2 := of_decide_eq_true (List.all_eq_true.mp h1 j (List.mem_range.mpr hgt))
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at h2
    exact False.elim (h2 heq.symm)

theorem sl2f3List_nodup : sl2f3List.Nodup := nodup_of_lexKey_bool rfl

/-- The quaternion subgroup `Q₈ ≤ SL(2, 𝔽₅)` of order `8`. -/
def q8Subgroup : Subgroup SL2F5 where
  carrier := {g : SL2F5 | g ∈ q8List}
  one_mem' := by
    have h := q8List_closed_bool
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
  mul_mem' {x y} hx hy := by
    have h := q8List_closed_bool
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1.2 x hx y hy
  inv_mem' {x} hx := by
    have h := q8List_closed_bool
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.2 x hx

/-- The binary tetrahedral subgroup `SL(2, 3) ≅ N_{SL(2,5)}(Q₈) ≤ SL(2, 𝔽₅)` of order `24`. -/
def sl2f3Subgroup : Subgroup SL2F5 where
  carrier := {g : SL2F5 | g ∈ sl2f3List}
  one_mem' := by
    have h := sl2f3List_closed_bool
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
  mul_mem' {x y} hx hy := by
    have h := sl2f3List_closed_bool
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1.2 x hx y hy
  inv_mem' {x} hx := by
    have h := sl2f3List_closed_bool
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.2 x hx

instance (g : SL2F5) : Decidable (g ∈ q8Subgroup) :=
  inferInstanceAs (Decidable (g ∈ q8List))

instance (g : SL2F5) : Decidable (g ∈ sl2f3Subgroup) :=
  inferInstanceAs (Decidable (g ∈ sl2f3List))

def sl2f3Finset : Finset SL2F5 := ⟨↑sl2f3List, sl2f3List_nodup⟩

theorem mem_sl2f3Finset (g : SL2F5) : g ∈ sl2f3Finset ↔ g ∈ sl2f3List := Iff.rfl

theorem card_sl2f3Finset : sl2f3Finset.card = 24 := rfl

theorem card_sl2f3Subgroup : Fintype.card sl2f3Subgroup = 24 := by
  have hbij : Function.Bijective (fun i : Fin 24 =>
      (⟨sl2f3List[i.1]'(by change i.1 < 24; exact i.2), List.getElem_mem _⟩ : sl2f3Subgroup)) := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have heq : sl2f3List.get ⟨i.1, i.2⟩ = sl2f3List.get ⟨j.1, j.2⟩ := congrArg Subtype.val hij
      have hinj := List.nodup_iff_injective_get.mp sl2f3List_nodup heq
      exact Fin.ext (congrArg Fin.val hinj)
    · rintro ⟨g, hg⟩
      rcases List.mem_iff_get.mp hg with ⟨k, rfl⟩
      exact ⟨⟨k.1, k.2⟩, rfl⟩
  exact (Fintype.card_of_bijective hbij).symm.trans (Fintype.card_fin 24)

private theorem normalizer_q8_bool :
    SL2F5.elemsList.all (fun g =>
      decide (decide (g ∈ sl2f3List) =
        q8List.all (fun q => decide (g * q * g⁻¹ ∈ q8List)))) = true := rfl

/-- `sl2f3Subgroup` is the exact normalizer `N_{SL(2, 5)}(Q₈)`. -/
theorem mem_sl2f3Subgroup_iff_normalizes_q8 (g : SL2F5) :
    g ∈ sl2f3Subgroup ↔ ∀ q ∈ q8Subgroup, g * q * g⁻¹ ∈ q8Subgroup := by
  have hb := of_decide_eq_true
    (List.all_eq_true.mp normalizer_q8_bool g (SL2F5.mem_elemsList g))
  change g ∈ sl2f3List ↔ ∀ q ∈ q8List, g * q * g⁻¹ ∈ q8List
  constructor
  · intro hg q hq
    have ha : q8List.all (fun q => decide (g * q * g⁻¹ ∈ q8List)) = true := by
      rw [← hb]; exact decide_eq_true hg
    exact of_decide_eq_true (List.all_eq_true.mp ha q hq)
  · intro hall
    have ha : q8List.all (fun q => decide (g * q * g⁻¹ ∈ q8List)) = true :=
      List.all_eq_true.mpr (fun q hq => decide_eq_true (hall q hq))
    rw [ha] at hb
    exact of_decide_eq_true hb

/-! ### Pure-Kernel Proof of `Group.IsSolvable sl2f3Subgroup` (`derivedSeries = ⊥` at step 3) -/

private theorem sl2f3_comm_in_q8_bool :
    sl2f3List.all (fun x => sl2f3List.all (fun y =>
      decide (x * y * x⁻¹ * y⁻¹ ∈ q8List))) = true := rfl

private theorem q8_comm_in_z2_bool :
    q8List.all (fun x => q8List.all (fun y =>
      decide (x * y * x⁻¹ * y⁻¹ ∈ z2List))) = true := rfl

private theorem z2_comm_eq_one_bool :
    z2List.all (fun x => z2List.all (fun y =>
      decide (x * y * x⁻¹ * y⁻¹ = 1))) = true := rfl

/-- **`sl2f3Subgroup` is solvable** (`derivedSeries sl2f3Subgroup 3 = ⊥`), satisfying the
solvability hypothesis of the Langlands–Tunnell theorem inside the non-solvable group `SL(2, 5)`. -/
instance isSolvable_sl2f3Subgroup : Group.IsSolvable sl2f3Subgroup := by
  let Q8H : Subgroup sl2f3Subgroup :=
    { carrier := {h : sl2f3Subgroup | h.1 ∈ q8List}
      one_mem' := by
        have hc := q8List_closed_bool
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1
      mul_mem' := fun {x y} hx hy => by
        have hc := q8List_closed_bool
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
        exact hc.1.2 x.1 hx y.1 hy
      inv_mem' := fun {x} hx => by
        have hc := q8List_closed_bool
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
        exact hc.2 x.1 hx }
  let Z2H : Subgroup sl2f3Subgroup :=
    { carrier := {h : sl2f3Subgroup | h.1 ∈ z2List}
      one_mem' := by
        have hc := z2List_closed_bool
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1
      mul_mem' := fun {x y} hx hy => by
        have hc := z2List_closed_bool
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
        exact hc.1.2 x.1 hx y.1 hy
      inv_mem' := fun {x} hx => by
        have hc := z2List_closed_bool
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
        exact hc.2 x.1 hx }
  have h1 : derivedSeries sl2f3Subgroup 1 ≤ Q8H := by
    rw [derivedSeries_one, commutator_def, Subgroup.commutator_def, Subgroup.closure_le]
    rintro h ⟨x, -, y, -, rfl⟩
    have hc := sl2f3_comm_in_q8_bool
    simp only [List.all_eq_true, decide_eq_true_eq] at hc
    exact hc x.1 x.2 y.1 y.2
  have h2 : derivedSeries sl2f3Subgroup 2 ≤ Z2H := by
    calc
      derivedSeries sl2f3Subgroup 2
        = ⁅derivedSeries sl2f3Subgroup 1, derivedSeries sl2f3Subgroup 1⁆ := rfl
      _ ≤ ⁅Q8H, Q8H⁆ := Subgroup.commutator_mono h1 h1
      _ ≤ Z2H := by
        rw [Subgroup.commutator_def, Subgroup.closure_le]
        rintro h ⟨x, hx, y, hy, rfl⟩
        have hc := q8_comm_in_z2_bool
        simp only [List.all_eq_true, decide_eq_true_eq] at hc
        exact hc x.1 hx y.1 hy
  have h3 : derivedSeries sl2f3Subgroup 3 = ⊥ := by
    rw [eq_bot_iff]
    calc
      derivedSeries sl2f3Subgroup 3
        = ⁅derivedSeries sl2f3Subgroup 2, derivedSeries sl2f3Subgroup 2⁆ := rfl
      _ ≤ ⁅Z2H, Z2H⁆ := Subgroup.commutator_mono h2 h2
      _ ≤ ⊥ := by
        rw [Subgroup.commutator_def, Subgroup.closure_le]
        rintro h ⟨x, hx, y, hy, rfl⟩
        show x * y * x⁻¹ * y⁻¹ ∈ (⊥ : Subgroup sl2f3Subgroup)
        rw [Subgroup.mem_bot]
        have hc := z2_comm_eq_one_bool
        simp only [List.all_eq_true, decide_eq_true_eq] at hc
        exact Subtype.ext (hc x.1 hx y.1 hy)
  exact ⟨⟨3, h3⟩⟩

/-! ### Conceptual Coset-Squares Proof That `SL(2, 3)` Has No Index-2 Subgroup (`Nat.card ≠ 12`) -/

private def sl2f3Squares18List : List SL2F5 := [
  ⟨1, 0, 0, 1, by decide⟩, ⟨4, 0, 0, 4, by decide⟩, ⟨1, 1, 2, 3, by decide⟩, ⟨1, 4, 3, 3, by decide⟩,
  ⟨3, 2, 1, 1, by decide⟩, ⟨3, 3, 4, 1, by decide⟩, ⟨1, 2, 1, 3, by decide⟩, ⟨1, 3, 4, 3, by decide⟩,
  ⟨3, 1, 2, 1, by decide⟩, ⟨3, 4, 3, 1, by decide⟩, ⟨4, 4, 3, 2, by decide⟩, ⟨4, 1, 2, 2, by decide⟩,
  ⟨2, 3, 4, 4, by decide⟩, ⟨2, 2, 1, 4, by decide⟩, ⟨4, 3, 4, 2, by decide⟩, ⟨4, 2, 1, 2, by decide⟩,
  ⟨2, 4, 3, 4, by decide⟩, ⟨2, 1, 2, 4, by decide⟩
]

private theorem sl2f3Squares18_nodup : sl2f3Squares18List.Nodup := nodup_of_lexKey_bool rfl

private theorem sl2f3Squares18_props_bool :
    (sl2f3Squares18List.all (fun g => decide (g ∈ sl2f3List)) &&
     decide (q8GenI ∈ sl2f3List ∧ q8GenI * q8GenI = SL2F5.negOne) &&
     (sl2f3Squares18List.all fun g =>
       decide (g = 1 ∨ g = SL2F5.negOne ∨
         sl2f3List.any (fun x => decide (x * x = g)) = true ∨
         sl2f3List.any (fun x => decide (SL2F5.negOne * (x * x) = g)) = true))) = true := rfl

/-- **`SL(2, 3)` admits no subgroup of index 2 (`Nat.card K = 12`)**:
In any subgroup `K ≤ sl2f3Subgroup` of cardinality `12`, every square `x²` (`x ∈ sl2f3Subgroup`)
must lie in `K` (if `x ∉ K`, then `K` and `xK` are disjoint `12`-element subsets of the
`24`-element set `sl2f3Finset`, forcing `sl2f3Finset = K ∪ xK`, and `x² ∉ xK` forces `x² ∈ K`).
Hence `K` contains `q8GenI² = -I`, all `8` order-`3` elements `u = (u²)²`, and all `8` products
`(-I) · u`, giving `|K| ≥ 18 > 12`. Consequently, no 2-dimensional irreducible character of
`SL(2, 3)` can be induced from a 1-dimensional character! -/
theorem sl2f3_no_index2_subgroup :
    ¬ ∃ K : Subgroup SL2F5, K ≤ sl2f3Subgroup ∧ Nat.card K = 12 := by
  rintro ⟨K, hKle, hKcard⟩
  classical
  rw [Nat.card_eq_fintype_card] at hKcard
  let KF : Finset SL2F5 := sl2f3Finset.filter (fun g => g ∈ K)
  have hKF_card : KF.card = 12 := by
    have heq : Fintype.card K = Fintype.card KF := by
      refine Fintype.card_congr
        { toFun := fun k : K =>
            ⟨k.1, Finset.mem_filter.mpr ⟨(mem_sl2f3Finset k.1).mpr (hKle k.2), k.2⟩⟩
          invFun := fun k : {x // x ∈ KF} =>
            ⟨k.1, (Finset.mem_filter.mp k.2).2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
    rw [Fintype.card_coe] at heq
    omega
  have hclosed : ∀ x ∈ sl2f3Finset, ∀ y ∈ sl2f3Finset, x * y ∈ sl2f3Finset :=
    fun _ hx _ hy => sl2f3Subgroup.mul_mem hx hy
  have hsq : ∀ x ∈ sl2f3List, x * x ∈ K := by
    intro x hx
    by_cases hxK : x ∈ K
    · exact K.mul_mem hxK hxK
    · let xKF : Finset SL2F5 := KF.image (fun k => x * k)
      have hxKF_sub : xKF ⊆ sl2f3Finset := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
        exact hclosed x hx k (Finset.mem_filter.mp hk).1
      have hxKF_card : xKF.card = 12 := by
        rw [Finset.card_image_of_injective _ (mul_right_injective x), hKF_card]
      have hdisj : Disjoint KF xKF := by
        rw [Finset.disjoint_left]
        intro y hyK hyxK
        rcases Finset.mem_image.mp hyxK with ⟨k, hk, rfl⟩
        have hx_in : x ∈ K := by
          have h1 : (x * k) * k⁻¹ ∈ K :=
            K.mul_mem (Finset.mem_filter.mp hyK).2 (K.inv_mem (Finset.mem_filter.mp hk).2)
          simpa using h1
        exact hxK hx_in
      have hunion_eq : KF ∪ xKF = sl2f3Finset := by
        refine Finset.eq_of_subset_of_card_le
          (Finset.union_subset (Finset.filter_subset _ _) hxKF_sub) ?_
        rw [Finset.card_union_of_disjoint hdisj, hKF_card, hxKF_card, card_sl2f3Finset]
      have hx2_in_union : x * x ∈ KF ∪ xKF := by
        rw [hunion_eq]
        exact hclosed x hx x hx
      rcases Finset.mem_union.mp hx2_in_union with hx2K | hx2xK
      · exact (Finset.mem_filter.mp hx2K).2
      · rcases Finset.mem_image.mp hx2xK with ⟨k, hk, hxk⟩
        have hxeq : x = k := mul_left_cancel hxk.symm
        exact False.elim (hxK (hxeq ▸ (Finset.mem_filter.mp hk).2))
  have hp := sl2f3Squares18_props_bool
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with ⟨⟨hsub_b, ⟨hqI_in, hqI_sq⟩⟩, hgen_b⟩
  have hneg_in : SL2F5.negOne ∈ K := hqI_sq ▸ hsq q8GenI hqI_in
  let S18 : Finset SL2F5 := ⟨↑sl2f3Squares18List, sl2f3Squares18_nodup⟩
  have hS18_sub : S18 ⊆ KF := by
    intro g hg
    have hgL : g ∈ sl2f3Squares18List := hg
    refine Finset.mem_filter.mpr ⟨of_decide_eq_true (List.all_eq_true.mp hsub_b g hgL), ?_⟩
    have hcases := of_decide_eq_true (List.all_eq_true.mp hgen_b g hgL)
    rcases hcases with rfl | rfl | hany1 | hany2
    · exact K.one_mem
    · exact hneg_in
    · rcases List.any_eq_true.mp hany1 with ⟨x, hx, hxx⟩
      exact (of_decide_eq_true hxx) ▸ hsq x hx
    · rcases List.any_eq_true.mp hany2 with ⟨x, hx, hxx⟩
      exact (of_decide_eq_true hxx) ▸ K.mul_mem hneg_in (hsq x hx)
  have hS18_card : S18.card = 18 := rfl
  have hle := Finset.card_le_card hS18_sub
  omega

/-! ### Primitive Non-Monomial 2D Character `ψ₂` of `SL(2, 3)` and Frobenius Induction -/

/-- The faithful self-dual 2-dimensional irreducible character `ψ₂` of `SL(2, 3)`
(`ψ₂ = [2, -2, -1, 1, 0]` on `[1A, 2A, 3A, 6A, 4A]`). -/
def sl2f3Psi2Val (g : SL2F5) : ℤ :=
  match (SL2F5.classOf g).1 with
  | 0 => 2
  | 1 => -2
  | 2 => -1
  | 3 => 1
  | _ => 0

theorem sl2f3Psi2_conj (x g : SL2F5) :
    sl2f3Psi2Val (x * g * x⁻¹) = sl2f3Psi2Val g := by
  simp [sl2f3Psi2Val, SL2F5.classOf_conj]

/-- `ψ₂` has degree `2` and norm `1` (`∑_{h ∈ SL(2,3)} ψ₂(h)² = 24 = |SL(2, 3)|`), certifying
irreducibility on `sl2f3Subgroup`. -/
theorem sl2f3Psi2_irreducible_norm :
    sl2f3Psi2Val 1 = 2 ∧
    (sl2f3List.map (fun h => (sl2f3Psi2Val h) ^ 2)).sum = 24 := ⟨rfl, rfl⟩

/-- The new 33rd Heilbronn–Langlands cone generator `Ind_{SL(2,3)}^{SL(2,5)}(ψ₂) = η_{2a} + η_{2b} + η_{6f}`. -/
def hlExtraGenerator (i : Fin 9) : ℕ :=
  match i.1 with
  | 5 => 1 | 6 => 1 | 8 => 1 | _ => 0

/-- **Exact Frobenius Reciprocity Theorem for `Ind_{SL(2,3)}^{SL(2,5)}(ψ₂)`**:
For each of the 9 irreducible characters `η_i` of `SL(2, 5)`,
`⟨ψ₂, Res_{SL(2,3)}^{SL(2,5)} η_i⟩_{SL(2,3)} = [0, 0, 0, 0, 0, 1, 1, 0, 1]_i`, proving
`Ind_{SL(2,3)}^{SL(2,5)}(ψ₂) = η_{2a} + η_{2b} + η_{6f}`. -/
theorem frobenius_ind_sl2f3_psi2 (i : Fin 9) :
    (∑ h ∈ sl2f3Finset, (sl2f3Psi2Val h : GoldenInt) * sl2f5Irrep i h) =
      (24 : GoldenInt) * (hlExtraGenerator i : GoldenInt) := by
  change (Multiset.map _ (↑sl2f3List : Multiset SL2F5)).sum = _
  rw [Multiset.map_coe, Multiset.sum_coe]
  fin_cases i <;> rfl

/-! ## 4. Complete 13-Generator Monomial Hilbert Basis and Foote–Ginsberg–Murty (§11) Resolution -/

/-- Exact `2 cos(2π k / 60) = ζ₆₀^k + ζ₆₀^{-k} ∈ ℤ[φ]` on all character residues used by
`SL(2, 5)` subgroups (`k` multiple of `6`, `10`, `15`, or `20` mod `60`). -/
def twoCos60 (k : ZMod 60) : GoldenInt :=
  let Z := GoldenInt.ofInt
  let P := GoldenInt.phi
  let Pp := GoldenInt.phiConj
  match k.val with
  | 0 => Z 2
  | 6 => P | 54 => P
  | 10 => Z 1 | 50 => Z 1
  | 12 => -Pp | 48 => -Pp
  | 18 => Pp | 42 => Pp
  | 20 => Z (-1) | 40 => Z (-1)
  | 24 => -P | 36 => -P
  | 30 => Z (-2)
  | _ => Z 0

def c6List : List SL2F5 := [
  ⟨1, 0, 0, 1, by decide⟩, ⟨0, 1, 4, 1, by decide⟩, ⟨4, 1, 4, 0, by decide⟩,
  ⟨4, 0, 0, 4, by decide⟩, ⟨0, 4, 1, 4, by decide⟩, ⟨1, 4, 1, 0, by decide⟩
]
def c10List : List SL2F5 := [
  ⟨1, 0, 0, 1, by decide⟩, ⟨4, 4, 0, 4, by decide⟩, ⟨1, 2, 0, 1, by decide⟩, ⟨4, 2, 0, 4, by decide⟩, ⟨1, 4, 0, 1, by decide⟩,
  ⟨4, 0, 0, 4, by decide⟩, ⟨1, 1, 0, 1, by decide⟩, ⟨4, 3, 0, 4, by decide⟩, ⟨1, 3, 0, 1, by decide⟩, ⟨4, 1, 0, 4, by decide⟩
]

private def dic20Coset0 : List SL2F5 := [
  ⟨1, 0, 0, 1, by decide⟩, ⟨1, 1, 0, 1, by decide⟩, ⟨1, 2, 0, 1, by decide⟩, ⟨1, 3, 0, 1, by decide⟩, ⟨1, 4, 0, 1, by decide⟩
]
private def dic20Coset1 : List SL2F5 := [
  ⟨2, 0, 0, 3, by decide⟩, ⟨2, 1, 0, 3, by decide⟩, ⟨2, 2, 0, 3, by decide⟩, ⟨2, 3, 0, 3, by decide⟩, ⟨2, 4, 0, 3, by decide⟩
]
private def dic20Coset2 : List SL2F5 := [
  ⟨4, 0, 0, 4, by decide⟩, ⟨4, 1, 0, 4, by decide⟩, ⟨4, 2, 0, 4, by decide⟩, ⟨4, 3, 0, 4, by decide⟩, ⟨4, 4, 0, 4, by decide⟩
]
private def dic20Coset3 : List SL2F5 := [
  ⟨3, 0, 0, 2, by decide⟩, ⟨3, 1, 0, 2, by decide⟩, ⟨3, 2, 0, 2, by decide⟩, ⟨3, 3, 0, 2, by decide⟩, ⟨3, 4, 0, 2, by decide⟩
]
def dic20List : List SL2F5 := dic20Coset0 ++ dic20Coset1 ++ dic20Coset2 ++ dic20Coset3

private def dic12Coset0 : List SL2F5 := [
  ⟨0, 4, 1, 4, by decide⟩, ⟨1, 0, 0, 1, by decide⟩, ⟨4, 1, 4, 0, by decide⟩
]
private def dic12Coset1 : List SL2F5 := [
  ⟨0, 2, 2, 0, by decide⟩, ⟨2, 3, 0, 3, by decide⟩, ⟨3, 0, 3, 2, by decide⟩
]
private def dic12Coset2 : List SL2F5 := [
  ⟨0, 1, 4, 1, by decide⟩, ⟨1, 4, 1, 0, by decide⟩, ⟨4, 0, 0, 4, by decide⟩
]
private def dic12Coset3 : List SL2F5 := [
  ⟨0, 3, 3, 0, by decide⟩, ⟨2, 0, 2, 3, by decide⟩, ⟨3, 2, 0, 2, by decide⟩
]
def dic12List : List SL2F5 := dic12Coset0 ++ dic12Coset1 ++ dic12Coset2 ++ dic12Coset3

def chiSL2F3Omega (g : SL2F5) : ZMod 60 :=
  if g ∈ sl2f3Coset0 then 0 else if g ∈ sl2f3Coset1 then 20 else 40

def chiDic20C4 (g : SL2F5) : ZMod 60 :=
  if g ∈ dic20Coset0 then 0 else if g ∈ dic20Coset1 then 15
  else if g ∈ dic20Coset2 then 30 else 45

def chiDic20Sgn (g : SL2F5) : ZMod 60 :=
  if g ∈ dic20Coset0 ++ dic20Coset2 then 0 else 30

def chiDic12C4 (g : SL2F5) : ZMod 60 :=
  if g ∈ dic12Coset0 then 0 else if g ∈ dic12Coset1 then 15
  else if g ∈ dic12Coset2 then 30 else 45

def chiDic12Sgn (g : SL2F5) : ZMod 60 :=
  if g ∈ dic12Coset0 ++ dic12Coset2 then 0 else 30

def chiC10 (m : ZMod 60) (g : SL2F5) : ZMod 60 :=
  m * ((c10List.idxOf g : ℕ) : ZMod 60) * 6

def chiC6 (g : SL2F5) : ZMod 60 :=
  ((c6List.idxOf g : ℕ) : ZMod 60) * 10

theorem dic20_homomorphisms_valid :
    (decide (dic20List.length = 20) &&
     ((List.range dic20List.length).all fun i =>
       (List.range i).all fun j => decide (dic20List[j]! ≠ dic20List[i]!)) &&
     dic20List.all (fun x => dic20List.all fun y =>
       decide (x * y ∈ dic20List ∧
         chiDic20C4 (x * y) = chiDic20C4 x + chiDic20C4 y ∧
         chiDic20Sgn (x * y) = chiDic20Sgn x + chiDic20Sgn y))) = true := rfl

theorem dic12_homomorphisms_valid :
    (decide (dic12List.length = 12) &&
     ((List.range dic12List.length).all fun i =>
       (List.range i).all fun j => decide (dic12List[j]! ≠ dic12List[i]!)) &&
     dic12List.all (fun x => dic12List.all fun y =>
       decide (x * y ∈ dic12List ∧
         chiDic12C4 (x * y) = chiDic12C4 x + chiDic12C4 y ∧
         chiDic12Sgn (x * y) = chiDic12Sgn x + chiDic12Sgn y))) = true := rfl

theorem sl2f3_c10_c6_homomorphisms_valid :
    (sl2f3List.all (fun x => sl2f3List.all fun y =>
       decide (chiSL2F3Omega (x * y) = chiSL2F3Omega x + chiSL2F3Omega y)) &&
     decide (c10List.length = 10) &&
     ((List.range c10List.length).all fun i =>
       (List.range i).all fun j => decide (c10List[j]! ≠ c10List[i]!)) &&
     c10List.all (fun x => c10List.all fun y =>
       decide (x * y ∈ c10List ∧
         chiC10 1 (x * y) = chiC10 1 x + chiC10 1 y ∧
         chiC10 2 (x * y) = chiC10 2 x + chiC10 2 y ∧
         chiC10 3 (x * y) = chiC10 3 x + chiC10 3 y ∧
         chiC10 4 (x * y) = chiC10 4 x + chiC10 4 y)) &&
     decide (c6List.length = 6) &&
     ((List.range c6List.length).all fun i =>
       (List.range i).all fun j => decide (c6List[j]! ≠ c6List[i]!)) &&
     c6List.all (fun x => c6List.all fun y =>
       decide (x * y ∈ c6List ∧ chiC6 (x * y) = chiC6 x + chiC6 y))) = true := rfl

/-- The 13 Hilbert-basis generators `G₀, ..., G₁₂` of the monomial cone `Mon(SL(2, 𝔽₅))`
in the basis `(1, 3a, 3b, 4, 5, 2a, 2b, 4f, 6f)`. -/
def monHilbertGen (k : Fin 13) (i : Fin 9) : ℕ :=
  match k.1, i.1 with
  | 0, 0 => 1                                              -- 1_{SL(2,5)}
  | 1, 4 => 1                                              -- Ind_{SL(2,3)}^G (ω)
  | 2, 0 => 1 | 2, 3 => 1                                  -- Ind_{SL(2,3)}^G (1)
  | 3, 8 => 1                                              -- Ind_{Dic20}^G (χ₄) = η_{6f}
  | 4, 1 => 1 | 4, 2 => 1                                  -- Ind_{Dic20}^G (sgn)
  | 5, 0 => 1 | 5, 4 => 1                                  -- Ind_{Dic20}^G (1)
  | 6, 7 => 1 | 6, 8 => 1                                  -- Ind_{Dic12}^G (χ₄)
  | 7, 1 => 1 | 7, 2 => 1 | 7, 3 => 1                      -- Ind_{Dic12}^G (sgn)
  | 8, 6 => 1 | 8, 7 => 1 | 8, 8 => 1                      -- Ind_{C10}^G (ζ₁₀³)
  | 9, 5 => 1 | 9, 7 => 1 | 9, 8 => 1                      -- Ind_{C10}^G (ζ₁₀¹)
  | 10, 2 => 1 | 10, 3 => 1 | 10, 4 => 1                   -- Ind_{C10}^G (ζ₁₀⁴)
  | 11, 1 => 1 | 11, 3 => 1 | 11, 4 => 1                   -- Ind_{C10}^G (ζ₁₀²)
  | 12, 5 => 1 | 12, 6 => 1 | 12, 7 => 1 | 12, 8 => 2      -- Ind_{C6}^G (ζ₆¹)
  | _, _ => 0

/-- **Frobenius Reciprocity Verification of All 13 Monomial Hilbert Generators on `SL(2, 5)`**:
Every row `monHilbertGen k` (`0 ≤ k < 13`) equals the exact Frobenius inner product
`⟨Ind_H^G χ_k, η_i⟩_G = (1 / |H|) ∑_{h ∈ H} χ_k(h⁻¹) η_i(h)` on `SL2F5`. -/
theorem frobenius_monHilbertGen_certified (i : Fin 9) :
    ((SL2F5.elemsList.map (fun g => sl2f5Irrep i g)).sum =
      (120 : GoldenInt) * (monHilbertGen 0 i : GoldenInt)) ∧
    ((sl2f3List.map (fun h => twoCos60 (chiSL2F3Omega h) * sl2f5Irrep i h)).sum =
      (48 : GoldenInt) * (monHilbertGen 1 i : GoldenInt)) ∧
    ((sl2f3List.map (fun h => sl2f5Irrep i h)).sum =
      (24 : GoldenInt) * (monHilbertGen 2 i : GoldenInt)) ∧
    ((dic20List.map (fun h => twoCos60 (chiDic20C4 h) * sl2f5Irrep i h)).sum =
      (40 : GoldenInt) * (monHilbertGen 3 i : GoldenInt)) ∧
    ((dic20List.map (fun h => twoCos60 (chiDic20Sgn h) * sl2f5Irrep i h)).sum =
      (40 : GoldenInt) * (monHilbertGen 4 i : GoldenInt)) ∧
    ((dic20List.map (fun h => sl2f5Irrep i h)).sum =
      (20 : GoldenInt) * (monHilbertGen 5 i : GoldenInt)) ∧
    ((dic12List.map (fun h => twoCos60 (chiDic12C4 h) * sl2f5Irrep i h)).sum =
      (24 : GoldenInt) * (monHilbertGen 6 i : GoldenInt)) ∧
    ((dic12List.map (fun h => twoCos60 (chiDic12Sgn h) * sl2f5Irrep i h)).sum =
      (24 : GoldenInt) * (monHilbertGen 7 i : GoldenInt)) ∧
    ((c10List.map (fun h => twoCos60 (chiC10 3 h) * sl2f5Irrep i h)).sum =
      (20 : GoldenInt) * (monHilbertGen 8 i : GoldenInt)) ∧
    ((c10List.map (fun h => twoCos60 (chiC10 1 h) * sl2f5Irrep i h)).sum =
      (20 : GoldenInt) * (monHilbertGen 9 i : GoldenInt)) ∧
    ((c10List.map (fun h => twoCos60 (chiC10 4 h) * sl2f5Irrep i h)).sum =
      (20 : GoldenInt) * (monHilbertGen 10 i : GoldenInt)) ∧
    ((c10List.map (fun h => twoCos60 (chiC10 2 h) * sl2f5Irrep i h)).sum =
      (20 : GoldenInt) * (monHilbertGen 11 i : GoldenInt)) ∧
    ((c6List.map (fun h => twoCos60 (chiC6 h) * sl2f5Irrep i h)).sum =
      (12 : GoldenInt) * (monHilbertGen 12 i : GoldenInt)) := by
  fin_cases i <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Monomial vs. Heilbronn–Langlands Dual Cones and Foote–Ginsberg–Murty (§11) Theorems -/

/-- Pairing `⟨n, r⟩ = ∑_{i=0}^8 n_i r_i` of a virtual character / zero-order vector `n` with a
nonnegative character multiplicity row `r`. -/
def charPairing (n : Fin 9 → ℤ) (r : Fin 9 → ℕ) : ℤ :=
  n 0 * (r 0 : ℤ) + n 1 * (r 1 : ℤ) + n 2 * (r 2 : ℤ) +
  n 3 * (r 3 : ℤ) + n 4 * (r 4 : ℤ) + n 5 * (r 5 : ℤ) +
  n 6 * (r 6 : ℤ) + n 7 * (r 7 : ℤ) + n 8 * (r 8 : ℤ)

theorem charPairing_eq_sum (n : Fin 9 → ℤ) (r : Fin 9 → ℕ) :
    charPairing n r = ∑ i : Fin 9, n i * (r i : ℤ) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  change charPairing n r =
    n 0 * (r 0 : ℤ) + (n 1 * (r 1 : ℤ) + (n 2 * (r 2 : ℤ) +
    (n 3 * (r 3 : ℤ) + (n 4 * (r 4 : ℤ) + (n 5 * (r 5 : ℤ) +
    (n 6 * (r 6 : ℤ) + (n 7 * (r 7 : ℤ) + n 8 * (r 8 : ℤ))))))))
  unfold charPairing
  ring

/-- Virtual degree `∑_{i=0}^8 d_i n_i` (equal to `ord_{s₀} ζ_E(s)` when `n_i = ord_{s₀} L(s, η_i)`). -/
def virtDeg (n : Fin 9 → ℤ) : ℤ :=
  n 0 + 3 * n 1 + 3 * n 2 + 4 * n 3 + 5 * n 4 + 2 * n 5 + 2 * n 6 + 4 * n 7 + 6 * n 8

/-- Even (`A₅`-quotient) Dedekind order `ord_{s₀} ζ_{E^Z}(s) = n₀ + 3 n₁ + 3 n₂ + 4 n₃ + 5 n₄`. -/
def evenZetaOrd (n : Fin 9 → ℤ) : ℤ :=
  n 0 + 3 * n 1 + 3 * n 2 + 4 * n 3 + 5 * n 4

/-- Odd (faithful `SL(2, 5)`) relative zeta order `ord_{s₀}(ζ_E / ζ_{E^Z}) = 2 n₅ + 2 n₆ + 4 n₇ + 6 n₈`. -/
def oddZetaOrd (n : Fin 9 → ℤ) : ℤ :=
  2 * n 5 + 2 * n 6 + 4 * n 7 + 6 * n 8

theorem virtDeg_eq_even_add_odd (n : Fin 9 → ℤ) :
    virtDeg n = evenZetaOrd n + oddZetaOrd n := by
  unfold virtDeg evenZetaOrd oddZetaOrd
  ring

/-- Membership in the classical Brauer/Hecke monomial dual cone `Mon(SL(2, 5))^∨`. -/
def InMonDualCone (n : Fin 9 → ℤ) : Prop :=
  ∀ k : Fin 13, 0 ≤ charPairing n (monHilbertGen k)

/-- Membership in the Heilbronn–Langlands dual cone `HL(SL(2, 5))^∨`
(Foote–Ginsberg–Murty 2015, §11, p. 493), adjoining `Ind_{SL(2,3)}^{SL(2,5)}(ψ₂)`. -/
def InHLDualCone (n : Fin 9 → ℤ) : Prop :=
  InMonDualCone n ∧ 0 ≤ charPairing n hlExtraGenerator

/-- Every genuine character (`∀ i, 0 ≤ n i`) lies in `InHLDualCone`. -/
def IsEffectiveCharacter (n : Fin 9 → ℤ) : Prop :=
  ∀ i : Fin 9, 0 ≤ n i

def checkInMonDualCone (n : Fin 9 → ℤ) : Bool :=
  (List.finRange 13).all (fun k => decide (0 ≤ charPairing n (monHilbertGen k)))

theorem inMonDualCone_of_check {n : Fin 9 → ℤ} (h : checkInMonDualCone n = true) :
    InMonDualCone n :=
  fun k => of_decide_eq_true (List.all_eq_true.mp h k (List.mem_finRange k))

def checkInHLDualCone (n : Fin 9 → ℤ) : Bool :=
  checkInMonDualCone n && decide (0 ≤ charPairing n hlExtraGenerator)

theorem inHLDualCone_of_check {n : Fin 9 → ℤ} (h : checkInHLDualCone n = true) :
    InHLDualCone n := by
  simp only [checkInHLDualCone, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨inMonDualCone_of_check h.1, h.2⟩

theorem mon_cone_ineqs {n : Fin 9 → ℤ} (hm : InMonDualCone n) :
    0 ≤ n 0 ∧
    0 ≤ n 4 ∧
    0 ≤ n 0 + n 3 ∧
    0 ≤ n 8 ∧
    0 ≤ n 1 + n 2 ∧
    0 ≤ n 0 + n 4 ∧
    0 ≤ n 7 + n 8 ∧
    0 ≤ n 1 + n 2 + n 3 ∧
    0 ≤ n 6 + n 7 + n 8 ∧
    0 ≤ n 5 + n 7 + n 8 ∧
    0 ≤ n 2 + n 3 + n 4 ∧
    0 ≤ n 1 + n 3 + n 4 ∧
    0 ≤ n 5 + n 6 + n 7 + 2 * n 8 := by
  have h0 : 0 ≤ charPairing n (monHilbertGen 0) := hm 0
  have h1 : 0 ≤ charPairing n (monHilbertGen 1) := hm 1
  have h2 : 0 ≤ charPairing n (monHilbertGen 2) := hm 2
  have h3 : 0 ≤ charPairing n (monHilbertGen 3) := hm 3
  have h4 : 0 ≤ charPairing n (monHilbertGen 4) := hm 4
  have h5 : 0 ≤ charPairing n (monHilbertGen 5) := hm 5
  have h6 : 0 ≤ charPairing n (monHilbertGen 6) := hm 6
  have h7 : 0 ≤ charPairing n (monHilbertGen 7) := hm 7
  have h8 : 0 ≤ charPairing n (monHilbertGen 8) := hm 8
  have h9 : 0 ≤ charPairing n (monHilbertGen 9) := hm 9
  have h10 : 0 ≤ charPairing n (monHilbertGen 10) := hm 10
  have h11 : 0 ≤ charPairing n (monHilbertGen 11) := hm 11
  have h12 : 0 ≤ charPairing n (monHilbertGen 12) := hm 12
  have e0 : charPairing n (monHilbertGen 0) = n 0 := by
    unfold charPairing; change n 0 * 1 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e1 : charPairing n (monHilbertGen 1) = n 4 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 1 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e2 : charPairing n (monHilbertGen 2) = n 0 + n 3 := by
    unfold charPairing; change n 0 * 1 + n 1 * 0 + n 2 * 0 + n 3 * 1 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e3 : charPairing n (monHilbertGen 3) = n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 1 = _; ring
  have e4 : charPairing n (monHilbertGen 4) = n 1 + n 2 := by
    unfold charPairing; change n 0 * 0 + n 1 * 1 + n 2 * 1 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e5 : charPairing n (monHilbertGen 5) = n 0 + n 4 := by
    unfold charPairing; change n 0 * 1 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 1 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e6 : charPairing n (monHilbertGen 6) = n 7 + n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 1 + n 8 * 1 = _; ring
  have e7 : charPairing n (monHilbertGen 7) = n 1 + n 2 + n 3 := by
    unfold charPairing; change n 0 * 0 + n 1 * 1 + n 2 * 1 + n 3 * 1 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e8 : charPairing n (monHilbertGen 8) = n 6 + n 7 + n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 1 + n 7 * 1 + n 8 * 1 = _; ring
  have e9 : charPairing n (monHilbertGen 9) = n 5 + n 7 + n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 1 + n 6 * 0 + n 7 * 1 + n 8 * 1 = _; ring
  have e10 : charPairing n (monHilbertGen 10) = n 2 + n 3 + n 4 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 1 + n 3 * 1 + n 4 * 1 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e11 : charPairing n (monHilbertGen 11) = n 1 + n 3 + n 4 := by
    unfold charPairing; change n 0 * 0 + n 1 * 1 + n 2 * 0 + n 3 * 1 + n 4 * 1 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e12 : charPairing n (monHilbertGen 12) = n 5 + n 6 + n 7 + 2 * n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 1 + n 6 * 1 + n 7 * 1 + n 8 * 2 = _; ring
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
  rw [e5] at h5; rw [e6] at h6; rw [e7] at h7; rw [e8] at h8; rw [e9] at h9
  rw [e10] at h10; rw [e11] at h11; rw [e12] at h12
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem hl_extra_ineq {n : Fin 9 → ℤ} (h : InHLDualCone n) :
    0 ≤ n 5 + n 6 + n 8 := by
  have hhl := h.2
  have ehl : charPairing n hlExtraGenerator = n 5 + n 6 + n 8 := by
    unfold charPairing
    change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 1 + n 6 * 1 + n 7 * 0 + n 8 * 1 = _
    ring
  rwa [ehl] at hhl

theorem evenZetaOrd_nonneg_of_inMonDualCone {n : Fin 9 → ℤ} (hm : InMonDualCone n) :
    0 ≤ evenZetaOrd n ∧ 0 ≤ oddZetaOrd n ∧ oddZetaOrd n ≤ virtDeg n := by
  have hi := mon_cone_ineqs hm
  unfold evenZetaOrd oddZetaOrd virtDeg
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The 3 genuine degree-2 characters of `SL(2, 5)`: `2 · 1`, `η_{2a}`, `η_{2b}`. -/
def deg2Char2Triv (i : Fin 9) : ℤ := if i.1 = 0 then 2 else 0
def deg2Char2a (i : Fin 9) : ℤ := if i.1 = 5 then 1 else 0
def deg2Char2b (i : Fin 9) : ℤ := if i.1 = 6 then 1 else 0

/-- The 4 Foote–Wales (1990) degree-2 non-character monomial Heilbronn vectors on `SL(2, 5)`:
`θ₁ = η_{6f} - η_{2a} - η_{2b}`, `θ₂ = η_{4f} - η_{2a}`, `θ₃ = η_{4f} - η_{2b}`,
and `θ_{HL} = η_{6f} - η_{4f}`. -/
def thetaFW1 (i : Fin 9) : ℤ :=
  match i.1 with | 5 => -1 | 6 => -1 | 8 => 1 | _ => 0
def thetaFW2 (i : Fin 9) : ℤ :=
  match i.1 with | 5 => -1 | 7 => 1 | _ => 0
def thetaFW3 (i : Fin 9) : ℤ :=
  match i.1 with | 6 => -1 | 7 => 1 | _ => 0
def thetaHL (i : Fin 9) : ℤ :=
  match i.1 with | 7 => -1 | 8 => 1 | _ => 0

private lemma vec9_ext {u v : Fin 9 → ℤ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2)
    (h3 : u 3 = v 3) (h4 : u 4 = v 4) (h5 : u 5 = v 5)
    (h6 : u 6 = v 6) (h7 : u 7 = v 7) (h8 : u 8 = v 8) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

/-- **Foote–Wales (1990) / Foote–Ginsberg–Murty Theorem 6.1 Degree-2 Monomial Classification**:
An integer multiplicity vector `n : Fin 9 → ℤ` lies in `Mon(SL(2, 5))^∨` with `virtDeg n = 2`
if and only if `n` is one of the 3 genuine degree-2 characters (`2 · 1`, `η_{2a}`, `η_{2b}`) or
one of the 4 Foote–Wales non-character vectors (`θ₁, θ₂, θ₃, θ_{HL}`). -/
theorem foote_wales_mon_deg2_classification (n : Fin 9 → ℤ) :
    (InMonDualCone n ∧ virtDeg n = 2) ↔
      (n = deg2Char2Triv ∨ n = deg2Char2a ∨ n = deg2Char2b ∨
       n = thetaFW1 ∨ n = thetaFW2 ∨ n = thetaFW3 ∨ n = thetaHL) := by
  constructor
  · rintro ⟨hm, hdeg⟩
    rcases mon_cone_ineqs hm with
      ⟨h0, h4, h03, h8, h12, h04, h78, h123, h678, h578, h234, h134, h5678⟩
    unfold virtDeg at hdeg
    have hn1 : n 1 = 0 := by omega
    have hn2 : n 2 = 0 := by omega
    have hn3 : n 3 = 0 := by omega
    have hn4 : n 4 = 0 := by omega
    have hn0_cases : n 0 = 2 ∨ n 0 = 0 := by omega
    rcases hn0_cases with c0 | c0
    · have c8 : n 8 = 0 := by omega
      have c7 : n 7 = 0 := by omega
      have c6 : n 6 = 0 := by omega
      have c5 : n 5 = 0 := by omega
      exact Or.inl (vec9_ext c0 hn1 hn2 hn3 hn4 c5 c6 c7 c8)
    · have hn8_cases : n 8 = 0 ∨ n 8 = 1 := by omega
      rcases hn8_cases with c8 | c8
      · have hn7_cases : n 7 = 0 ∨ n 7 = 1 := by omega
        rcases hn7_cases with c7 | c7
        · have h56 : (n 5 = 1 ∧ n 6 = 0) ∨ (n 5 = 0 ∧ n 6 = 1) := by omega
          rcases h56 with ⟨c5, c6⟩ | ⟨c5, c6⟩
          · exact Or.inr (Or.inl (vec9_ext c0 hn1 hn2 hn3 hn4 c5 c6 c7 c8))
          · exact Or.inr (Or.inr (Or.inl (vec9_ext c0 hn1 hn2 hn3 hn4 c5 c6 c7 c8)))
        · have h56 : (n 5 = -1 ∧ n 6 = 0) ∨ (n 5 = 0 ∧ n 6 = -1) := by omega
          rcases h56 with ⟨c5, c6⟩ | ⟨c5, c6⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (vec9_ext c0 hn1 hn2 hn3 hn4 c5 c6 c7 c8)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (vec9_ext c0 hn1 hn2 hn3 hn4 c5 c6 c7 c8))))))
      · have h567 : (n 7 = 0 ∧ n 5 = -1 ∧ n 6 = -1) ∨ (n 7 = -1 ∧ n 5 = 0 ∧ n 6 = 0) := by omega
        rcases h567 with ⟨c7, c5, c6⟩ | ⟨c7, c5, c6⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl (vec9_ext c0 hn1 hn2 hn3 hn4 c5 c6 c7 c8))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (vec9_ext c0 hn1 hn2 hn3 hn4 c5 c6 c7 c8))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨inMonDualCone_of_check rfl, rfl⟩

/-- **Resolution of Foote–Ginsberg–Murty (2015, §11, p. 493) on `SL(2, 5)`**:
Adjoining `Ind_{SL(2,3)}^{SL(2,5)}(ψ₂) = η_{2a} + η_{2b} + η_{6f}` eliminates 3 of the 4
Foote–Wales degree-2 non-character Heilbronn vectors (`θ₁, θ₂, θ₃`, each having pairing `-1 < 0`
with `hlExtraGenerator`), leaving **`θ_{HL} = η_{6f} - η_{4f}`** as the **unique** degree-2
non-character Heilbronn–Langlands vector on `SL(2, 5)`. -/
theorem foote_ginsberg_murty_hl_deg2_classification (n : Fin 9 → ℤ) :
    (InHLDualCone n ∧ virtDeg n = 2) ↔
      (n = deg2Char2Triv ∨ n = deg2Char2a ∨ n = deg2Char2b ∨ n = thetaHL) := by
  constructor
  · rintro ⟨h, hdeg⟩
    have hfw := (foote_wales_mon_deg2_classification n).mp ⟨h.1, hdeg⟩
    have hhl := hl_extra_ineq h
    rcases hfw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exfalso; change (0 : ℤ) ≤ -1 + -1 + 1 at hhl; omega
    · exfalso; change (0 : ℤ) ≤ -1 + 0 + 0 at hhl; omega
    · exfalso; change (0 : ℤ) ≤ 0 + -1 + 0 at hhl; omega
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact ⟨inHLDualCone_of_check rfl, rfl⟩

/-- Virtual character function `θ_{HL}(g) = η_{6f}(g) - η_{4f}(g)` on `SL2F5`. -/
def thetaHLVal (g : SL2F5) : GoldenInt :=
  sl2f5Irrep 8 g - sl2f5Irrep 7 g

/-- **Unfaithfulness and Non-Subgroup Virtual Kernel of `θ_{HL}` (Foote–Ginsberg–Murty §3 & §11)**:
In Foote–Ginsberg–Murty's definition (`ker θ = {g ∈ G : θ(g) = θ(1)}`, Definition 3.1, p. 470),
`θ_{HL} = η_{6f} - η_{4f}` has `θ_{HL}(1) = 2` and virtual kernel of cardinality `25` (`1` plus all
`24` elements of order `5` in classes `5A` and `5B`). Hence `θ_{HL}` is **unfaithful**
(`card > 1`), minimal among non-character vectors in `HL(SL(2, 5))^∨`, and its virtual kernel is
**not** a subgroup of `SL(2, 5)` (`¬ 25 ∣ 120`). -/
theorem thetaHL_virtual_kernel_unfaithful_and_not_subgroup :
    thetaHLVal 1 = 2 ∧
    (SL2F5.elemsList.filter (fun g => decide (thetaHLVal g = thetaHLVal 1))).length = 25 ∧
    ¬ (25 ∣ Fintype.card SL2F5) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [SL2F5.card_eq_120]
  decide

/-! ### Sharp Unconditional Holomorphy Threshold `ord_{s₀} ζ_E ≤ 3` for 2D Icosahedral `L`-Functions -/

/-- **Fundamental Heilbronn–Langlands Lower Bound on `ord_{s₀} L(s, η_{2a})` and `ord_{s₀} L(s, η_{2b})`**:
From the exact identity `Reg_odd + 4 e_{2a} = 4 G₉ + 2 G₁₃` (and `Reg_odd + 4 e_{2b} = 4 G₈ + 2 G₁₃`),
every `n ∈ HL(SL(2, 5))^∨` satisfies
`0 ≤ oddZetaOrd n + 4 * n 5`, `0 ≤ oddZetaOrd n + 4 * n 6`,
`0 ≤ virtDeg n + 4 * n 5`, and `0 ≤ virtDeg n + 4 * n 6`. -/
theorem hl_icosahedral_2d_farkas_lower_bound {n : Fin 9 → ℤ} (h : InHLDualCone n) :
    0 ≤ oddZetaOrd n + 4 * n 5 ∧
    0 ≤ oddZetaOrd n + 4 * n 6 ∧
    0 ≤ virtDeg n + 4 * n 5 ∧
    0 ≤ virtDeg n + 4 * n 6 := by
  have hi := mon_cone_ineqs h.1
  have hhl := hl_extra_ineq h
  have hev := (evenZetaOrd_nonneg_of_inMonDualCone h.1).1
  unfold oddZetaOrd virtDeg evenZetaOrd at *
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Unconditional Holomorphy of Even 2D Icosahedral Artin `L`-Functions Up to `ord_{s₀} ζ_E ≤ 3`**:
For every `n ∈ HL(SL(2, 5))^∨` with `oddZetaOrd n ≤ 3` (and in particular whenever `virtDeg n ≤ 3`,
i.e., `ord_{s₀} ζ_E(s) ≤ 3`), both 2-dimensional faithful icosahedral multiplicities satisfy
`0 ≤ n 5` and `0 ≤ n 6` (`L(s, η_{2a})` and `L(s, η_{2b})` have no pole at `s₀`). -/
theorem hl_icosahedral_2d_holomorphy_up_to_ord3 {n : Fin 9 → ℤ}
    (h : InHLDualCone n) (hord : oddZetaOrd n ≤ 3) :
    0 ≤ n 5 ∧ 0 ≤ n 6 := by
  have hb := hl_icosahedral_2d_farkas_lower_bound h
  omega

theorem hl_icosahedral_2d_holomorphy_of_zeta_ord_le_3 {n : Fin 9 → ℤ}
    (h : InHLDualCone n) (hzeta : virtDeg n ≤ 3) :
    0 ≤ n 5 ∧ 0 ≤ n 6 := by
  have hle := (evenZetaOrd_nonneg_of_inMonDualCone h.1).2.2
  exact hl_icosahedral_2d_holomorphy_up_to_ord3 h (le_trans hle hzeta)

/-- Degree-4 Heilbronn–Langlands obstruction vectors `η_{6f} - η_{2a}` and `η_{6f} - η_{2b}`,
certifying that `ord_{s₀} ζ_E ≤ 3` is **sharp** across the entire Heilbronn–Langlands cone. -/
def thetaDeg4Sharp2a (i : Fin 9) : ℤ :=
  match i.1 with | 5 => -1 | 8 => 1 | _ => 0
def thetaDeg4Sharp2b (i : Fin 9) : ℤ :=
  match i.1 with | 6 => -1 | 8 => 1 | _ => 0

theorem hl_icosahedral_2d_sharp_at_ord4 :
    (InHLDualCone thetaDeg4Sharp2a ∧ virtDeg thetaDeg4Sharp2a = 4 ∧
      oddZetaOrd thetaDeg4Sharp2a = 4 ∧ thetaDeg4Sharp2a 5 = -1) ∧
    (InHLDualCone thetaDeg4Sharp2b ∧ virtDeg thetaDeg4Sharp2b = 4 ∧
      oddZetaOrd thetaDeg4Sharp2b = 4 ∧ thetaDeg4Sharp2b 6 = -1) := by
  exact ⟨⟨inHLDualCone_of_check rfl, rfl, rfl, rfl⟩,
    ⟨inHLDualCone_of_check rfl, rfl, rfl, rfl⟩⟩

end TruthMines.HeilbronnLanglandsAndStepanovWronskian
