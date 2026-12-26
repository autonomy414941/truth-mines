module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Order.Basic
public import TruthMines.Results.MulticolorRamsey.Foundations

/-!
# Four-Vertex Star-Weight, Three-Root Cap, and Edge-Square Certificate Engine

This module formalizes a general `r`-color four-vertex certificate engine for classical multicolor
Ramsey upper bounds `RamseyUpperBound t n` (`n ≥ 4`).

On an avoiding symmetric `r`-coloring `c` of `K_n`, summing three local integer functionals over
all ordered `4`-tuples `v : Fin 4 ↪ Fin n` of pairwise distinct vertices produces opposite signs:
1. **Three-edge star weights** at `v 0`: for every vertex `v₀`, the sum over distinct neighbors
   `(v₁, v₂, v₃)` equals the falling-factorial degree polynomial at `d col = colorDegree c v₀ col`,
   which the certificate checks to be `≤ 0` at every degree tuple summing to `n - 1` below the
   single-vertex degree caps.
2. **Three-root common-neighborhood caps** on `(v 0, v 1, v 2)`: for every root triangle matching
   the prescribed edge colors, the number of outside vertices `v 3 ∉ {v 0, v 1, v 2}` satisfying
   the root color prescriptions is bounded above by `outsideCap` via
   `subset_card_lt_of_clique_extensions`, making `∑_{v₃} ((n - 3) · hit - outsideCap) ≤ 0`.
3. **Two-root edge-rooted squares** on `(v 0, v 1)`: for every root edge of prescribed color,
   `∑_{v₂ ≠ v₃ ∉ {v₀, v₁}} f(v₂) (f(v₂) + (n - 3) f(v₃)) = (n - 3) (∑_{u ∉ {v₀, v₁}} f(u))² ≥ 0`.

Averaging over all `24` vertex permutations `Equiv.Perm (Fin 4)` and a certificate-specified group of color automorphisms of `t`
yields a nonpositive total sum over `orderedFourTuples n`, contradicting positivity of the
symmetrized orbit score on every `t`-avoiding `K_4` pattern.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.MulticolorRamsey

open scoped BigOperators

/-- Edge colors of an ordered `4`-tuple `(v₀, v₁, v₂, v₃)` on the six pairs
`(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`. -/
structure FourPattern (r : ℕ) where
  c01 : Fin r
  c02 : Fin r
  c03 : Fin r
  c12 : Fin r
  c13 : Fin r
  c23 : Fin r
  deriving DecidableEq

@[ext]
theorem FourPattern.ext {r : ℕ} {a b : FourPattern r}
    (h01 : a.c01 = b.c01) (h02 : a.c02 = b.c02)
    (h03 : a.c03 = b.c03) (h12 : a.c12 = b.c12)
    (h13 : a.c13 = b.c13) (h23 : a.c23 = b.c23) :
    a = b := by
  cases a; cases b; simp_all

/-- Symmetric edge lookup on `Fin 4` from a `FourPattern r` (diagonal defaults to `c01`). -/
def FourPattern.edge {r : ℕ} (p : FourPattern r) (i j : Fin 4) : Fin r :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => p.c01
  | 0, 2 | 2, 0 => p.c02
  | 0, 3 | 3, 0 => p.c03
  | 1, 2 | 2, 1 => p.c12
  | 1, 3 | 3, 1 => p.c13
  | 2, 3 | 3, 2 => p.c23
  | _, _ => p.c01

theorem FourPattern.edge_symm {r : ℕ} (p : FourPattern r) (i j : Fin 4) :
    p.edge i j = p.edge j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The `FourPattern r` induced by a coloring `c` on a `4`-tuple `v : Fin 4 → Fin n`. -/
def inducedFourPattern {n r : ℕ} (c : Fin n → Fin n → Fin r) (v : Fin 4 → Fin n) : FourPattern r :=
  { c01 := c (v 0) (v 1)
    c02 := c (v 0) (v 2)
    c03 := c (v 0) (v 3)
    c12 := c (v 1) (v 2)
    c13 := c (v 1) (v 3)
    c23 := c (v 2) (v 3) }

theorem inducedFourPattern_edge {n r : ℕ} {c : Fin n → Fin n → Fin r}
    (hsym : IsSymmetricColoring c) (v : Fin 4 → Fin n) {i j : Fin 4} (hij : i ≠ j) :
    (inducedFourPattern c v).edge i j = c (v i) (v j) := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · rfl
  · rfl
  · rfl
  · exact hsym (v 0) (v 1)
  · exact (hij rfl).elim
  · rfl
  · rfl
  · exact hsym (v 0) (v 2)
  · exact hsym (v 1) (v 2)
  · exact (hij rfl).elim
  · rfl
  · exact hsym (v 0) (v 3)
  · exact hsym (v 1) (v 3)
  · exact hsym (v 2) (v 3)
  · exact (hij rfl).elim

/-- Action of a map `σ : Fin 4 → Fin 4` on `FourPattern r` by pulling back edges. -/
def FourPattern.permute {r : ℕ} (σ : Fin 4 → Fin 4) (p : FourPattern r) : FourPattern r :=
  { c01 := p.edge (σ 0) (σ 1)
    c02 := p.edge (σ 0) (σ 2)
    c03 := p.edge (σ 0) (σ 3)
    c12 := p.edge (σ 1) (σ 2)
    c13 := p.edge (σ 1) (σ 3)
    c23 := p.edge (σ 2) (σ 3) }

/-- Action of a color map `τ : Fin r → Fin r` on `FourPattern r`. -/
def FourPattern.relabel {r : ℕ} (τ : Fin r → Fin r) (p : FourPattern r) : FourPattern r :=
  { c01 := τ p.c01
    c02 := τ p.c02
    c03 := τ p.c03
    c12 := τ p.c12
    c13 := τ p.c13
    c23 := τ p.c23 }

theorem inducedFourPattern_comp_perm {n r : ℕ} {c : Fin n → Fin n → Fin r}
    (hsym : IsSymmetricColoring c) (v : Fin 4 → Fin n) (σ : Equiv.Perm (Fin 4)) :
    inducedFourPattern c (v ∘ σ) = (inducedFourPattern c v).permute σ := by
  have h01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have h02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have h03 : σ 0 ≠ σ 3 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have h12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have h13 : σ 1 ≠ σ 3 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have h23 : σ 2 ≠ σ 3 := fun h => by have := σ.injective h; exact absurd this (by decide)
  simp only [FourPattern.permute, inducedFourPattern_edge hsym v h01,
    inducedFourPattern_edge hsym v h02, inducedFourPattern_edge hsym v h03,
    inducedFourPattern_edge hsym v h12, inducedFourPattern_edge hsym v h13,
    inducedFourPattern_edge hsym v h23]
  rfl

theorem inducedFourPattern_relabel {n r : ℕ} (c : Fin n → Fin n → Fin r)
    (τ : Fin r → Fin r) (v : Fin 4 → Fin n) :
    inducedFourPattern (fun x y => τ (c x y)) v = (inducedFourPattern c v).relabel τ :=
  rfl

theorem FourPattern.relabel_edge {r : ℕ} (τ : Fin r → Fin r) (p : FourPattern r) (i j : Fin 4) :
    (p.relabel τ).edge i j = τ (p.edge i j) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem FourPattern.permute_edge {r : ℕ} (σ : Equiv.Perm (Fin 4)) (p : FourPattern r)
    {i j : Fin 4} (hij : i ≠ j) :
    (p.permute σ).edge i j = p.edge (σ i) (σ j) := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · rfl
  · rfl
  · rfl
  · exact p.edge_symm (σ 0) (σ 1)
  · exact (hij rfl).elim
  · rfl
  · rfl
  · exact p.edge_symm (σ 0) (σ 2)
  · exact p.edge_symm (σ 1) (σ 2)
  · exact (hij rfl).elim
  · rfl
  · exact p.edge_symm (σ 0) (σ 3)
  · exact p.edge_symm (σ 1) (σ 3)
  · exact p.edge_symm (σ 2) (σ 3)
  · exact (hij rfl).elim

theorem FourPattern.permute_permute {r : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin 4)) (p : FourPattern r) :
    (p.permute σ₁).permute σ₂ = p.permute ⇑(σ₁ * σ₂) := by
  apply FourPattern.ext
  · exact FourPattern.permute_edge σ₁ p (i := σ₂ 0) (j := σ₂ 1) (fun h => absurd (σ₂.injective h) (by decide))
  · exact FourPattern.permute_edge σ₁ p (i := σ₂ 0) (j := σ₂ 2) (fun h => absurd (σ₂.injective h) (by decide))
  · exact FourPattern.permute_edge σ₁ p (i := σ₂ 0) (j := σ₂ 3) (fun h => absurd (σ₂.injective h) (by decide))
  · exact FourPattern.permute_edge σ₁ p (i := σ₂ 1) (j := σ₂ 2) (fun h => absurd (σ₂.injective h) (by decide))
  · exact FourPattern.permute_edge σ₁ p (i := σ₂ 1) (j := σ₂ 3) (fun h => absurd (σ₂.injective h) (by decide))
  · exact FourPattern.permute_edge σ₁ p (i := σ₂ 2) (j := σ₂ 3) (fun h => absurd (σ₂.injective h) (by decide))

theorem FourPattern.permute_relabel {r : ℕ} (σ : Equiv.Perm (Fin 4)) (τ : Fin r → Fin r)
    (p : FourPattern r) :
    (p.relabel τ).permute σ = (p.permute σ).relabel τ := by
  apply FourPattern.ext <;> exact FourPattern.relabel_edge τ p _ _

theorem FourPattern.relabel_relabel {r : ℕ} (τ₁ τ₂ : Fin r → Fin r) (p : FourPattern r) :
    (p.relabel τ₂).relabel τ₁ = p.relabel (τ₁ ∘ τ₂) :=
  rfl

/-- Boolean test checking whether a `FourPattern r` contains a monochromatic clique of size
`t col` (`≤ 4`) in some color `col : Fin r`. -/
def patternHasForbiddenClique {r : ℕ} (t : Fin r → ℕ) (p : FourPattern r) : Bool :=
  (List.finRange r).any fun col =>
    let m := t col
    if m == 0 || m == 1 then true
    else if m == 2 then
      (p.c01 == col) || (p.c02 == col) || (p.c03 == col) ||
      (p.c12 == col) || (p.c13 == col) || (p.c23 == col)
    else if m == 3 then
      ((p.c01 == col) && (p.c02 == col) && (p.c12 == col)) ||
      ((p.c01 == col) && (p.c03 == col) && (p.c13 == col)) ||
      ((p.c02 == col) && (p.c03 == col) && (p.c23 == col)) ||
      ((p.c12 == col) && (p.c13 == col) && (p.c23 == col))
    else if m == 4 then
      (p.c01 == col) && (p.c02 == col) && (p.c03 == col) &&
      (p.c12 == col) && (p.c13 == col) && (p.c23 == col)
    else false

/-- On an avoiding coloring `c` and an injective `4`-tuple `v`, `patternHasForbiddenClique` is
always `false`. -/
theorem patternHasForbiddenClique_eq_false_of_avoiding {n r : ℕ}
    {c : Fin n → Fin n → Fin r} {t : Fin r → ℕ}
    (havoid : IsAvoidingColoring c t) {v : Fin 4 → Fin n} (hinj : Function.Injective v) :
    patternHasForbiddenClique t (inducedFourPattern c v) = false := by
  by_contra htrue
  have htr : patternHasForbiddenClique t (inducedFourPattern c v) = true :=
    Bool.eq_true_of_not_eq_false htrue
  unfold patternHasForbiddenClique at htr
  rw [List.any_eq_true] at htr
  rcases htr with ⟨col, _, hcol⟩
  dsimp only at hcol
  have mkClique : ∀ (L : List (Fin 4)), L.Nodup →
      (∀ i ∈ L, ∀ j ∈ L, i < j → (inducedFourPattern c v).edge i j = col) →
      L.length = t col → False := by
    intro L hnodup hmono hlen
    let S : Finset (Fin n) := (L.toFinset).map ⟨v, hinj⟩
    refine havoid.2 col ⟨S, ?_, ?_⟩
    · rw [Finset.card_map, List.card_toFinset, List.dedup_eq_self.mpr hnodup, hlen]
    · intro x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
      rw [List.mem_toFinset] at hi hj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have he := hmono i hi j hj hlt
        rw [inducedFourPattern_edge havoid.1 v (ne_of_lt hlt)] at he
        exact he
      · exact (hxy rfl).elim
      · have he := hmono j hj i hi hgt
        rw [inducedFourPattern_edge havoid.1 v (ne_of_lt hgt), havoid.1 (v j) (v i)] at he
        exact he
  by_cases hm01 : (t col == 0 || t col == 1) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at hm01
    rcases hm01 with h0 | h1
    · exact mkClique [] List.nodup_nil (fun _ h => (List.not_mem_nil h).elim) h0.symm
    · exact mkClique [0] (by decide)
        (fun i hi j hj hlt => by simp at hi hj; subst hi hj; exact (lt_irrefl _ hlt).elim) h1.symm
  · rw [Bool.not_eq_true] at hm01
    simp only [hm01, Bool.false_eq_true, ↓reduceIte] at hcol
    by_cases hm2 : (t col == 2) = true
    · simp only [hm2, ↓reduceIte] at hcol
      have ht2 : t col = 2 := beq_iff_eq.mp hm2
      simp only [Bool.or_eq_true, beq_iff_eq] at hcol
      have tryPair : ∀ (a b : Fin 4), a < b →
          (inducedFourPattern c v).edge a b = col → False := fun a b hab hedge =>
        mkClique [a, b] (by simpa using ne_of_lt hab)
          (fun i hi j hj hlt => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
            rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
            · exact (lt_irrefl _ hlt).elim
            · exact hedge
            · exact (lt_asymm hab hlt).elim
            · exact (lt_irrefl _ hlt).elim) ht2.symm
      rcases hcol with ((((h | h) | h) | h) | h) | h
      · exact tryPair 0 1 (by decide) h
      · exact tryPair 0 2 (by decide) h
      · exact tryPair 0 3 (by decide) h
      · exact tryPair 1 2 (by decide) h
      · exact tryPair 1 3 (by decide) h
      · exact tryPair 2 3 (by decide) h
    · rw [Bool.not_eq_true] at hm2
      simp only [hm2, Bool.false_eq_true, ↓reduceIte] at hcol
      by_cases hm3 : (t col == 3) = true
      · simp only [hm3, ↓reduceIte] at hcol
        have ht3 : t col = 3 := beq_iff_eq.mp hm3
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcol
        have tryTri : ∀ (a b d : Fin 4), a < b → b < d →
            (inducedFourPattern c v).edge a b = col →
            (inducedFourPattern c v).edge a d = col →
            (inducedFourPattern c v).edge b d = col → False := fun a b d hab hbd e1 e2 e3 =>
          mkClique [a, b, d] (by
              simp [ne_of_lt hab, ne_of_lt hbd, ne_of_lt (lt_trans hab hbd)])
            (fun i hi j hj hlt => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
              rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
              · exact (lt_irrefl _ hlt).elim
              · exact e1
              · exact e2
              · exact (lt_asymm hab hlt).elim
              · exact (lt_irrefl _ hlt).elim
              · exact e3
              · exact (lt_asymm (lt_trans hab hbd) hlt).elim
              · exact (lt_asymm hbd hlt).elim
              · exact (lt_irrefl _ hlt).elim) ht3.symm
        rcases hcol with ((⟨⟨e1, e2⟩, e3⟩ | ⟨⟨e1, e2⟩, e3⟩) | ⟨⟨e1, e2⟩, e3⟩) | ⟨⟨e1, e2⟩, e3⟩
        · exact tryTri 0 1 2 (by decide) (by decide) e1 e2 e3
        · exact tryTri 0 1 3 (by decide) (by decide) e1 e2 e3
        · exact tryTri 0 2 3 (by decide) (by decide) e1 e2 e3
        · exact tryTri 1 2 3 (by decide) (by decide) e1 e2 e3
      · rw [Bool.not_eq_true] at hm3
        simp only [hm3, Bool.false_eq_true, ↓reduceIte] at hcol
        by_cases hm4 : (t col == 4) = true
        · simp only [hm4, ↓reduceIte] at hcol
          have ht4 : t col = 4 := beq_iff_eq.mp hm4
          simp only [Bool.and_eq_true, beq_iff_eq] at hcol
          rcases hcol with ⟨⟨⟨⟨⟨e01, e02⟩, e03⟩, e12⟩, e13⟩, e23⟩
          refine mkClique [0, 1, 2, 3] (by decide) ?_ ht4.symm
          intro i _ j _ hlt
          fin_cases i <;> fin_cases j <;> first | exact ( absurd hlt (by decide)) | assumption
        · rw [Bool.not_eq_true] at hm4
          simp only [hm4, Bool.false_eq_true, ↓reduceIte] at hcol



/-! ## Ordered Four-Tuples and Double-Counting Decomposition -/

/-- The `Finset` of all injective `4`-tuples `Fin 4 → Fin n`. -/
def orderedFourTuples (n : ℕ) : Finset (Fin 4 → Fin n) :=
  Finset.univ.filter Function.Injective

theorem orderedFourTuples_nonempty {n : ℕ} (hn : 4 ≤ n) :
    (orderedFourTuples n).Nonempty := by
  let v : Fin 4 → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
  refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩⟩
  intro i j hij
  exact Fin.ext (Fin.mk.inj hij)

theorem sum_orderedFourTuples_perm {n : ℕ} (F : (Fin 4 → Fin n) → ℤ) (σ : Equiv.Perm (Fin 4)) :
    ∑ v ∈ orderedFourTuples n, F (v ∘ σ) = ∑ v ∈ orderedFourTuples n, F v := by
  refine Finset.sum_bij (fun v _ => v ∘ σ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    have hinj : Function.Injective v := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj.comp σ.injective⟩
  · intro u _ w _ huw
    funext i
    have h := congrFun huw (σ.symm i)
    simpa using h
  · intro w hw
    have hinj : Function.Injective w := (Finset.mem_filter.mp hw).2
    refine ⟨w ∘ σ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj.comp σ.symm.injective⟩, ?_⟩
    funext i
    simp

theorem sum_orderedFourTuples_eq {n : ℕ} (F : (Fin 4 → Fin n) → ℤ) :
    ∑ v ∈ orderedFourTuples n, F v =
      ∑ x₀ : Fin n,
        ∑ x₁ ∈ Finset.univ.erase x₀,
          ∑ x₂ ∈ (Finset.univ.erase x₀).erase x₁,
            ∑ x₃ ∈ ((Finset.univ.erase x₀).erase x₁).erase x₂,
              F ![x₀, x₁, x₂, x₃] := by
  let S : Finset (Σ _ : Fin n, Σ _ : Fin n, Σ _ : Fin n, Fin n) :=
    Finset.univ.sigma fun x₀ =>
      (Finset.univ.erase x₀).sigma fun x₁ =>
        ((Finset.univ.erase x₀).erase x₁).sigma fun x₂ =>
          ((Finset.univ.erase x₀).erase x₁).erase x₂
  have hS : ∑ s ∈ S, F ![s.1, s.2.1, s.2.2.1, s.2.2.2] =
      ∑ x₀ : Fin n,
        ∑ x₁ ∈ Finset.univ.erase x₀,
          ∑ x₂ ∈ (Finset.univ.erase x₀).erase x₁,
            ∑ x₃ ∈ ((Finset.univ.erase x₀).erase x₁).erase x₂,
              F ![x₀, x₁, x₂, x₃] := by
    simp only [S, Finset.sum_sigma]
  rw [← hS]
  symm
  refine Finset.sum_bij (fun s _ => ![s.1, s.2.1, s.2.2.1, s.2.2.2]) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨x₀, x₁, x₂, x₃⟩ hs
    simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hs
    rcases hs with ⟨hx₁₀, ⟨hx₂₁, hx₂₀⟩, ⟨hx₃₂, hx₃₁, hx₃₀⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hx₁₀ hab.symm).elim
    · exact (hx₂₀ hab.symm).elim
    · exact (hx₃₀ hab.symm).elim
    · exact (hx₁₀ hab).elim
    · rfl
    · exact (hx₂₁ hab.symm).elim
    · exact (hx₃₁ hab.symm).elim
    · exact (hx₂₀ hab).elim
    · exact (hx₂₁ hab).elim
    · rfl
    · exact (hx₃₂ hab.symm).elim
    · exact (hx₃₀ hab).elim
    · exact (hx₃₁ hab).elim
    · exact (hx₃₂ hab).elim
    · rfl
  · intro ⟨a₀, a₁, a₂, a₃⟩ _ ⟨b₀, b₁, b₂, b₃⟩ _ heq
    have e₀ : a₀ = b₀ := congrFun heq 0
    have e₁ : a₁ = b₁ := congrFun heq 1
    have e₂ : a₂ = b₂ := congrFun heq 2
    have e₃ : a₃ = b₃ := congrFun heq 3
    subst e₀ e₁ e₂ e₃
    rfl
  · intro v hv
    have hinj : Function.Injective v := (Finset.mem_filter.mp hv).2
    refine ⟨⟨v 0, v 1, v 2, v 3⟩, ?_, ?_⟩
    · simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
      refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
        exact fun h => absurd (hinj h) (by decide)
    · funext i
      fin_cases i <;> rfl

/-! ## Falling-Factorial Star Counting -/

/-- Exact natural-number count of ordered distinct neighbor triples of color pattern `(i, j, k)`
given single-vertex color degrees `d : Fin r → ℕ`. -/
def tripleColorMult {r : ℕ} (d : Fin r → ℕ) (i j k : Fin r) : ℕ :=
  if i = j ∧ j = k then d i * (d i - 1) * (d i - 2)
  else if i = j then d i * (d i - 1) * d k
  else if i = k then d i * (d i - 1) * d j
  else if j = k then d j * (d j - 1) * d i
  else d i * d j * d k

private theorem sum_filter_partition {n r : ℕ} (A : Finset (Fin n)) (g : Fin n → Fin r)
    (f : Fin n → ℤ) :
    ∑ u ∈ A, f u = ∑ col : Fin r, ∑ u ∈ A.filter (fun u => g u = col), f u := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hui huj
    exact hij ((Finset.mem_filter.mp hui).2.symm.trans (Finset.mem_filter.mp huj).2)

private theorem erase_filter_comm {n : ℕ} (A : Finset (Fin n)) (x : Fin n) (P : Fin n → Prop)
    [DecidablePred P] :
    (A.erase x).filter P = (A.filter P).erase x := by
  ext u
  simp [and_assoc]

private theorem sum_card_erase_pair {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ x ∈ A, (A.erase x).card = A.card * (A.card - 1) := by
  by_cases h : A.card = 0
  · rw [Finset.card_eq_zero.mp h]
    simp
  · have hcongr : ∀ x ∈ A, (A.erase x).card = A.card - 1 :=
      fun x hx => Finset.card_erase_of_mem hx
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const]; simp

private theorem sum_card_erase_triple {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ x ∈ A, ∑ y ∈ A.erase x, ((A.erase x).erase y).card =
      A.card * (A.card - 1) * (A.card - 2) := by
  have hinner : ∀ x ∈ A,
      ∑ y ∈ A.erase x, ((A.erase x).erase y).card = (A.card - 1) * (A.card - 2) := by
    intro x hx
    rw [sum_card_erase_pair (A.erase x), Finset.card_erase_of_mem hx]
    rfl
  rw [Finset.sum_congr rfl hinner, Finset.sum_const]; simp [mul_assoc]

theorem sum_star_at_vertex {n r : ℕ} (c : Fin n → Fin n → Fin r)
    (w : Fin r → Fin r → Fin r → ℤ) (x₀ : Fin n) :
    ∑ x₁ ∈ Finset.univ.erase x₀,
      ∑ x₂ ∈ (Finset.univ.erase x₀).erase x₁,
        ∑ x₃ ∈ ((Finset.univ.erase x₀).erase x₁).erase x₂,
          w (c x₀ x₁) (c x₀ x₂) (c x₀ x₃) =
      ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r,
        w i j k * (tripleColorMult (colorDegree c x₀) i j k : ℤ) := by
  set S := Finset.univ.erase x₀
  have hN : ∀ col : Fin r, S.filter (fun u => c x₀ u = col) = colorNeighborhood c x₀ col := by
    intro col
    ext u
    simp [S, colorNeighborhood, and_comm]
  have hdisj : ∀ {a b : Fin r}, a ≠ b →
      Disjoint (colorNeighborhood c x₀ a) (colorNeighborhood c x₀ b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro u hua hub
    exact hab ((Finset.mem_filter.mp hua).2.2.symm.trans (Finset.mem_filter.mp hub).2.2)
  rw [sum_filter_partition S (c x₀)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hN i]
  have step2 : ∀ x₁ ∈ colorNeighborhood c x₀ i,
      ∑ x₂ ∈ S.erase x₁, ∑ x₃ ∈ (S.erase x₁).erase x₂, w (c x₀ x₁) (c x₀ x₂) (c x₀ x₃) =
        ∑ j : Fin r, ∑ k : Fin r,
          w i j k * ((∑ x₂ ∈ (colorNeighborhood c x₀ j).erase x₁,
            (((colorNeighborhood c x₀ k).erase x₁).erase x₂).card : ℕ) : ℤ) := by
    intro x₁ hx₁
    have hc₁ : c x₀ x₁ = i := (Finset.mem_filter.mp hx₁).2.2
    rw [sum_filter_partition (S.erase x₁) (c x₀)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [erase_filter_comm, hN j]
    have step3 : ∀ x₂ ∈ (colorNeighborhood c x₀ j).erase x₁,
        ∑ x₃ ∈ (S.erase x₁).erase x₂, w (c x₀ x₁) (c x₀ x₂) (c x₀ x₃) =
          ∑ k : Fin r, w i j k * ((((colorNeighborhood c x₀ k).erase x₁).erase x₂).card : ℤ) := by
      intro x₂ hx₂
      have hc₂ : c x₀ x₂ = j := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx₂)).2.2
      rw [sum_filter_partition ((S.erase x₁).erase x₂) (c x₀)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [erase_filter_comm, erase_filter_comm, hN k]
      have hconst : ∀ x₃ ∈ ((colorNeighborhood c x₀ k).erase x₁).erase x₂,
          w (c x₀ x₁) (c x₀ x₂) (c x₀ x₃) = w i j k := by
        intro x₃ hx₃
        have hc₃ : c x₀ x₃ = k :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx₃))).2.2
        rw [hc₁, hc₂, hc₃]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl step3, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, Nat.cast_sum]
  rw [Finset.sum_congr rfl step2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Nat.cast_sum]
  congr 2
  -- Now prove exact Nat equality with tripleColorMult!
  unfold tripleColorMult colorDegree
  set Ni := colorNeighborhood c x₀ i
  set Nj := colorNeighborhood c x₀ j
  set Nk := colorNeighborhood c x₀ k
  by_cases hij : i = j
  · subst hij
    by_cases hjk : i = k
    · subst hjk
      simp only [and_self, ↓reduceIte]
      exact sum_card_erase_triple Ni
    · simp only [hjk, and_false, ↓reduceIte]
      have hnot₁ : ∀ x₁ ∈ Ni, x₁ ∉ Nk := fun x₁ hx₁ => Finset.disjoint_left.mp (hdisj hjk) hx₁
      have hrewrite : ∀ x₁ ∈ Ni,
          ∑ x₂ ∈ Ni.erase x₁, ((Nk.erase x₁).erase x₂).card = (Ni.erase x₁).card * Nk.card := by
        intro x₁ hx₁
        have he₁ : Nk.erase x₁ = Nk := Finset.erase_eq_of_notMem (hnot₁ x₁ hx₁)
        rw [he₁]
        have hrewrite₂ : ∀ x₂ ∈ Ni.erase x₁, (Nk.erase x₂).card = Nk.card := by
          intro x₂ hx₂
          rw [Finset.erase_eq_of_notMem (hnot₁ x₂ (Finset.mem_of_mem_erase hx₂))]
        rw [Finset.sum_congr rfl hrewrite₂, Finset.sum_const]; simp
      rw [Finset.sum_congr rfl hrewrite, ← Finset.sum_mul, sum_card_erase_pair Ni]
  · by_cases hik : i = k
    · subst hik
      have hji : j ≠ i := fun h => hij h.symm
      simp only [hij, false_and, ↓reduceIte]
      have hnot_ji : ∀ x₂ ∈ Nj, x₂ ∉ Ni := fun x₂ hx₂ => Finset.disjoint_left.mp (hdisj hji) hx₂
      have hnot_ij : ∀ x₁ ∈ Ni, x₁ ∉ Nj := fun x₁ hx₁ => Finset.disjoint_left.mp (hdisj hij) hx₁
      have hrewrite : ∀ x₁ ∈ Ni,
          ∑ x₂ ∈ Nj.erase x₁, ((Ni.erase x₁).erase x₂).card = Nj.card * (Ni.erase x₁).card := by
        intro x₁ hx₁
        rw [Finset.erase_eq_of_notMem (hnot_ij x₁ hx₁)]
        have hrewrite₂ : ∀ x₂ ∈ Nj, ((Ni.erase x₁).erase x₂).card = (Ni.erase x₁).card := by
          intro x₂ hx₂
          rw [Finset.erase_eq_of_notMem (fun hm => hnot_ji x₂ hx₂ (Finset.mem_of_mem_erase hm))]
        rw [Finset.sum_congr rfl hrewrite₂, Finset.sum_const]; simp
      rw [Finset.sum_congr rfl hrewrite, ← Finset.mul_sum, sum_card_erase_pair Ni, mul_comm Nj.card,
        mul_assoc]
    · by_cases hjk : j = k
      · subst hjk
        simp only [hij, false_and, ↓reduceIte]
        have hnot_ij : ∀ x₁ ∈ Ni, x₁ ∉ Nj := fun x₁ hx₁ => Finset.disjoint_left.mp (hdisj hij) hx₁
        have hrewrite : ∀ x₁ ∈ Ni,
            ∑ x₂ ∈ Nj.erase x₁, ((Nj.erase x₁).erase x₂).card = Nj.card * (Nj.card - 1) := by
          intro x₁ hx₁
          rw [Finset.erase_eq_of_notMem (hnot_ij x₁ hx₁)]
          exact sum_card_erase_pair Nj
        rw [Finset.sum_congr rfl hrewrite, Finset.sum_const]; simp [mul_comm]
      · simp only [hij, hik, hjk, false_and, ↓reduceIte]
        have hnot_ij : ∀ x₁ ∈ Ni, x₁ ∉ Nj := fun x₁ hx₁ => Finset.disjoint_left.mp (hdisj hij) hx₁
        have hnot_ik : ∀ x₁ ∈ Ni, x₁ ∉ Nk := fun x₁ hx₁ => Finset.disjoint_left.mp (hdisj hik) hx₁
        have hnot_jk : ∀ x₂ ∈ Nj, x₂ ∉ Nk := fun x₂ hx₂ => Finset.disjoint_left.mp (hdisj hjk) hx₂
        have hrewrite : ∀ x₁ ∈ Ni,
            ∑ x₂ ∈ Nj.erase x₁, ((Nk.erase x₁).erase x₂).card = Nj.card * Nk.card := by
          intro x₁ hx₁
          rw [Finset.erase_eq_of_notMem (hnot_ij x₁ hx₁), Finset.erase_eq_of_notMem (hnot_ik x₁ hx₁)]
          have hrewrite₂ : ∀ x₂ ∈ Nj, (Nk.erase x₂).card = Nk.card := by
            intro x₂ hx₂
            rw [Finset.erase_eq_of_notMem (hnot_jk x₂ hx₂)]
          rw [Finset.sum_congr rfl hrewrite₂, Finset.sum_const]; simp
        rw [Finset.sum_congr rfl hrewrite, Finset.sum_const]; simp [mul_assoc]

/-! ## Edge-Rooted Cauchy–Schwarz Square Nonnegativity -/

theorem sum_square_at_root_edge_nonneg {n : ℕ} (hn : 3 ≤ n) {x₀ x₁ : Fin n} (hx₁₀ : x₁ ≠ x₀)
    (w : ℕ) (f : Fin n → ℤ) :
    0 ≤ ∑ x₂ ∈ (Finset.univ.erase x₀).erase x₁,
          ∑ x₃ ∈ ((Finset.univ.erase x₀).erase x₁).erase x₂,
            (w : ℤ) * f x₂ * (f x₂ + ((n - 3 : ℕ) : ℤ) * f x₃) := by
  set U := (Finset.univ.erase x₀).erase x₁
  have hcardU : U.card = n - 2 := by
    have hm₁ : x₁ ∈ (Finset.univ : Finset (Fin n)).erase x₀ :=
      Finset.mem_erase.mpr ⟨hx₁₀, Finset.mem_univ x₁⟩
    rw [Finset.card_erase_of_mem hm₁, Finset.card_erase_of_mem (Finset.mem_univ x₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  set S := ∑ u ∈ U, f u
  have hinner : ∀ x₂ ∈ U,
      ∑ x₃ ∈ U.erase x₂, (w : ℤ) * f x₂ * (f x₂ + ((n - 3 : ℕ) : ℤ) * f x₃) =
        (w : ℤ) * ((n - 3 : ℕ) : ℤ) * S * f x₂ := by
    intro x₂ hx₂
    have hcardE : (U.erase x₂).card = n - 3 := by
      rw [Finset.card_erase_of_mem hx₂, hcardU]
      omega
    have hsumE : ∑ x₃ ∈ U.erase x₂, f x₃ = S - f x₂ := by
      have hadd := Finset.add_sum_erase U f hx₂
      linarith
    have hsplit : ∀ x₃ ∈ U.erase x₂,
        (w : ℤ) * f x₂ * (f x₂ + ((n - 3 : ℕ) : ℤ) * f x₃) =
          (w : ℤ) * f x₂ * f x₂ + (w : ℤ) * f x₂ * ((n - 3 : ℕ) : ℤ) * f x₃ := by
      intro _ _; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      hcardE, ← Finset.mul_sum, hsumE]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  change 0 ≤ (w : ℤ) * ((n - 3 : ℕ) : ℤ) * S * S
  have hw : (0 : ℤ) ≤ (w : ℤ) := Nat.cast_nonneg w
  have hn3 : (0 : ℤ) ≤ ((n - 3 : ℕ) : ℤ) := Nat.cast_nonneg (n - 3)
  have hwn : (0 : ℤ) ≤ (w : ℤ) * ((n - 3 : ℕ) : ℤ) := mul_nonneg hw hn3
  have hsq : (0 : ℤ) ≤ S * S := mul_self_nonneg S
  have hprod : (0 : ℤ) ≤ ((w : ℤ) * ((n - 3 : ℕ) : ℤ)) * (S * S) := mul_nonneg hwn hsq
  linarith


/-! ## Fast Kernel Data Structures and Symmetrization Tables -/

/-- Fixed four-way branching tuple used for `O(1)` color-indexed tables (`r ≤ 4`). -/
structure Quad (α : Type) where
  b0 : α
  b1 : α
  b2 : α
  b3 : α
  deriving DecidableEq

def Quad.get {α : Type} (q : Quad α) (i : ℕ) : α :=
  match i with
  | 0 => q.b0
  | 1 => q.b1
  | 2 => q.b2
  | _ => q.b3

def Quad.map {α β : Type} (f : α → β) (q : Quad α) : Quad β :=
  ⟨f q.b0, f q.b1, f q.b2, f q.b3⟩

theorem Quad.get_map {α β : Type} (f : α → β) (q : Quad α) (i : ℕ) :
    (q.map f).get i = f (q.get i) := by
  cases i with
  | zero => rfl
  | succ i₁ =>
    cases i₁ with
    | zero => rfl
    | succ i₂ =>
      cases i₂ with
      | zero => rfl
      | succ _ => rfl

def idQuad : Quad ℕ := ⟨0, 1, 2, 3⟩

def Quad.comp (a b : Quad ℕ) : Quad ℕ :=
  ⟨a.get b.b0, a.get b.b1, a.get b.b2, a.get b.b3⟩

def Quad.boundedFour (q : Quad ℕ) : Prop :=
  q.b0 < 4 ∧ q.b1 < 4 ∧ q.b2 < 4 ∧ q.b3 < 4

theorem Quad.get_comp (a b : Quad ℕ) {i : ℕ} (hi : i < 4) :
    (Quad.comp a b).get i = a.get (b.get i) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem Quad.comp_assoc (a b d : Quad ℕ) (hd : d.boundedFour) :
    Quad.comp (Quad.comp a b) d = Quad.comp a (Quad.comp b d) := by
  rcases hd with ⟨h0, h1, h2, h3⟩
  change Quad.mk ((a.comp b).get d.b0) ((a.comp b).get d.b1)
      ((a.comp b).get d.b2) ((a.comp b).get d.b3) =
    Quad.mk (a.get (b.get d.b0)) (a.get (b.get d.b1))
      (a.get (b.get d.b2)) (a.get (b.get d.b3))
  rw [Quad.get_comp a b h0, Quad.get_comp a b h1, Quad.get_comp a b h2, Quad.get_comp a b h3]

theorem Quad.comp_id_right (a : Quad ℕ) : Quad.comp a idQuad = a := by
  cases a; rfl

/-- Binary lookup tree indexed by binary bits of a `ℕ` index. -/
inductive BinLookup (α : Type) where
  | leaf (val : α) : BinLookup α
  | node (evens odds : BinLookup α) : BinLookup α

def BinLookup.get {α : Type} : BinLookup α → ℕ → α
  | .leaf v, _ => v
  | .node ev od, idx =>
    if Nat.beq (Nat.mod idx 2) 0 then ev.get (Nat.div idx 2) else od.get (Nat.div idx 2)

/-- Raw `ℕ`-valued `6`-edge pattern for fast kernel evaluation without `Fin` proof terms. -/
structure RawPat where
  e0 : ℕ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ
  e4 : ℕ
  e5 : ℕ
  deriving DecidableEq

def RawPat.beq (a b : RawPat) : Bool :=
  Nat.beq a.e0 b.e0 && Nat.beq a.e1 b.e1 && Nat.beq a.e2 b.e2 &&
  Nat.beq a.e3 b.e3 && Nat.beq a.e4 b.e4 && Nat.beq a.e5 b.e5

theorem RawPat.beq_iff {a b : RawPat} : a.beq b = true ↔ a = b := by
  cases a; cases b
  simp [RawPat.beq, Nat.beq_eq, and_assoc]

def RawPat.atIdx (p : RawPat) (i : ℕ) : ℕ :=
  match i with
  | 0 => p.e0
  | 1 => p.e1
  | 2 => p.e2
  | 3 => p.e3
  | 4 => p.e4
  | _ => p.e5

def FourPattern.toRawPat {r : ℕ} (p : FourPattern r) : RawPat :=
  ⟨p.c01.val, p.c02.val, p.c03.val,
   p.c12.val, p.c13.val, p.c23.val⟩

theorem FourPattern.toRawPat_injective {r : ℕ} :
    Function.Injective (@FourPattern.toRawPat r) := by
  intro a b h
  cases a; cases b
  simp only [FourPattern.toRawPat, RawPat.mk.injEq] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  exact FourPattern.ext (Fin.ext h0) (Fin.ext h1) (Fin.ext h2) (Fin.ext h3) (Fin.ext h4) (Fin.ext h5)

def applyPermAndCol (colMap : Quad ℕ) (vp rep : RawPat) : RawPat :=
  ⟨colMap.get (rep.atIdx vp.e0), colMap.get (rep.atIdx vp.e1),
   colMap.get (rep.atIdx vp.e2), colMap.get (rep.atIdx vp.e3),
   colMap.get (rep.atIdx vp.e4), colMap.get (rep.atIdx vp.e5)⟩

/-- Explicit enumeration of all `24` elements of `Equiv.Perm (Fin 4)`. -/
def permFourAt (k : Fin 24) : Equiv.Perm (Fin 4) :=
  match k.val with
  | 0 => 1
  | 1 => Equiv.swap 2 3
  | 2 => Equiv.swap 1 2
  | 3 => Equiv.swap 1 3 * Equiv.swap 1 2
  | 4 => Equiv.swap 2 3 * Equiv.swap 1 2
  | 5 => Equiv.swap 1 3
  | 6 => Equiv.swap 0 1
  | 7 => Equiv.swap 2 3 * Equiv.swap 0 1
  | 8 => Equiv.swap 0 2 * Equiv.swap 0 1
  | 9 => Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1
  | 10 => Equiv.swap 2 3 * Equiv.swap 0 2 * Equiv.swap 0 1
  | 11 => Equiv.swap 0 3 * Equiv.swap 0 1
  | 12 => Equiv.swap 1 2 * Equiv.swap 0 1
  | 13 => Equiv.swap 1 3 * Equiv.swap 1 2 * Equiv.swap 0 1
  | 14 => Equiv.swap 0 2
  | 15 => Equiv.swap 0 3 * Equiv.swap 0 2
  | 16 => Equiv.swap 1 3 * Equiv.swap 0 2
  | 17 => Equiv.swap 1 2 * Equiv.swap 0 3 * Equiv.swap 0 1
  | 18 => Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1
  | 19 => Equiv.swap 1 3 * Equiv.swap 0 1
  | 20 => Equiv.swap 2 3 * Equiv.swap 0 2
  | 21 => Equiv.swap 0 3
  | 22 => Equiv.swap 1 3 * Equiv.swap 0 2 * Equiv.swap 0 1
  | _ => Equiv.swap 1 2 * Equiv.swap 0 3

theorem permFourAt_injective : Function.Injective permFourAt := by
  have hcheck : ∀ i j : Fin 24, i ≠ j → ∃ x : Fin 4, permFourAt i x ≠ permFourAt j x := by
    decide
  intro i j hij
  by_contra hne
  obtain ⟨x, hx⟩ := hcheck i j hne
  exact hx (congrFun (congrArg DFunLike.coe hij) x)

theorem permFourAt_bijective : Function.Bijective permFourAt := by
  refine (Fintype.bijective_iff_injective_and_card permFourAt).mpr ⟨permFourAt_injective, ?_⟩
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

/-- Induced edge-index permutation `RawPat` for `permFourAt k`. -/
def rawVpAt (k : Fin 24) : RawPat :=
  match k.val with
  | 0 => ⟨0, 1, 2, 3, 4, 5⟩
  | 1 => ⟨0, 2, 1, 4, 3, 5⟩
  | 2 => ⟨1, 0, 2, 3, 5, 4⟩
  | 3 => ⟨1, 2, 0, 5, 3, 4⟩
  | 4 => ⟨2, 0, 1, 4, 5, 3⟩
  | 5 => ⟨2, 1, 0, 5, 4, 3⟩
  | 6 => ⟨0, 3, 4, 1, 2, 5⟩
  | 7 => ⟨0, 4, 3, 2, 1, 5⟩
  | 8 => ⟨3, 0, 4, 1, 5, 2⟩
  | 9 => ⟨3, 4, 0, 5, 1, 2⟩
  | 10 => ⟨4, 0, 3, 2, 5, 1⟩
  | 11 => ⟨4, 3, 0, 5, 2, 1⟩
  | 12 => ⟨1, 3, 5, 0, 2, 4⟩
  | 13 => ⟨1, 5, 3, 2, 0, 4⟩
  | 14 => ⟨3, 1, 5, 0, 4, 2⟩
  | 15 => ⟨3, 5, 1, 4, 0, 2⟩
  | 16 => ⟨5, 1, 3, 2, 4, 0⟩
  | 17 => ⟨5, 3, 1, 4, 2, 0⟩
  | 18 => ⟨2, 4, 5, 0, 1, 3⟩
  | 19 => ⟨2, 5, 4, 1, 0, 3⟩
  | 20 => ⟨4, 2, 5, 0, 3, 1⟩
  | 21 => ⟨4, 5, 2, 3, 0, 1⟩
  | 22 => ⟨5, 2, 4, 1, 3, 0⟩
  | _ => ⟨5, 4, 2, 3, 1, 0⟩

def allRawVps : List RawPat := (List.finRange 24).map rawVpAt

def buildBinLookupAux {α : Type} (dflt : α) : ℕ → List α → BinLookup α
  | _, [] => .leaf dflt
  | _, [x] => .leaf x
  | 0, x :: _ => .leaf x
  | fuel + 1, xs =>
    let rec splitParity : List α → List α × List α
      | [] => ([], [])
      | [a] => ([a], [])
      | a :: b :: rest =>
        let p := splitParity rest
        (a :: p.1, b :: p.2)
    let sp := splitParity xs
    .node (buildBinLookupAux dflt fuel sp.1) (buildBinLookupAux dflt fuel sp.2)

def allRawVpsTree : BinLookup RawPat :=
  buildBinLookupAux (rawVpAt 0) 6 allRawVps

theorem allRawVpsTree_get (k : Fin 24) : allRawVpsTree.get k.val = rawVpAt k := by
  revert k; decide

theorem applyPermAndCol_toRawPat {r : ℕ} (τ : Fin r → Fin r) (colMap : Quad ℕ)
    (hcm : ∀ c : Fin r, colMap.get c.val = (τ c).val) (k : Fin 24) (p : FourPattern r) :
    applyPermAndCol colMap (rawVpAt k) p.toRawPat =
      ((p.relabel τ).permute (permFourAt k)).toRawPat := by
  fin_cases k <;>
    (simp only [rawVpAt, permFourAt, applyPermAndCol, RawPat.atIdx,
      FourPattern.toRawPat, FourPattern.permute, FourPattern.relabel, hcm]; rfl)

/-! ## Unsigned Kernel Certificate Components and Exact Integer Score -/

structure SignedNat where
  isNeg : Bool
  mag : ℕ

def SignedNat.toInt (s : SignedNat) : ℤ :=
  if s.isNeg then -(s.mag : ℤ) else (s.mag : ℤ)

structure CapNat where
  weight : ℕ
  req0 : Option ℕ
  req1 : Option ℕ
  req2 : Option ℕ
  outsideCap : ℕ
  subIdx : ℕ
  clqMask : Quad ℕ

structure SqNat where
  weight : ℕ
  vec : Quad (Quad SignedNat)

structure FourVertexCertData where
  sPos : Quad (Quad (Quad ℕ))
  sNeg : Quad (Quad (Quad ℕ))
  caps : Quad (Quad (Quad (List CapNat)))
  sqs : Quad (List SqNat)
  cols : List (Quad ℕ)
  reps : List RawPat
  repsTree : BinLookup RawPat
  colsTree : BinLookup (Quad ℕ)
  witGrid : Quad (Quad (Quad (Quad ℕ)))

def optMatchNat : Option ℕ → ℕ → Bool
  | none, _ => true
  | some c, x => Nat.beq c x

def sumCapsPos (nMinus3 e2 e4 e5 : ℕ) : List CapNat → ℕ
  | [] => 0
  | item :: rest =>
    let cur :=
      if optMatchNat item.req0 e2 && optMatchNat item.req1 e4 &&
         optMatchNat item.req2 e5 then
        Nat.mul item.weight nMinus3
      else 0
    Nat.add cur (sumCapsPos nMinus3 e2 e4 e5 rest)

def sumCapsNeg : List CapNat → ℕ
  | [] => 0
  | item :: rest => Nat.add (Nat.mul item.weight item.outsideCap) (sumCapsNeg rest)

def sumSqsPos (nMinus3 e1 e2 e3 e4 : ℕ) : List SqNat → ℕ
  | [] => 0
  | item :: rest =>
    let f1 := (item.vec.get e1).get e3
    let f2 := (item.vec.get e2).get e4
    let cur :=
      if Bool.beq f1.isNeg f2.isNeg then 0
      else Nat.mul (Nat.mul item.weight nMinus3) (Nat.mul f1.mag f2.mag)
    Nat.add cur (sumSqsPos nMinus3 e1 e2 e3 e4 rest)

def sumSqsNeg (nMinus3 e1 e2 e3 e4 : ℕ) : List SqNat → ℕ
  | [] => 0
  | item :: rest =>
    let f1 := (item.vec.get e1).get e3
    let f2 := (item.vec.get e2).get e4
    let diag := Nat.mul item.weight (Nat.mul f1.mag f1.mag)
    let cross :=
      if Bool.beq f1.isNeg f2.isNeg then
        Nat.mul (Nat.mul item.weight nMinus3) (Nat.mul f1.mag f2.mag)
      else 0
    Nat.add (Nat.add diag cross) (sumSqsNeg nMinus3 e1 e2 e3 e4 rest)

def rawPosNat (nMinus3 : ℕ) (sPos : Quad (Quad (Quad ℕ)))
    (caps : Quad (Quad (Quad (List CapNat)))) (sqs : Quad (List SqNat)) (p : RawPat) : ℕ :=
  Nat.add (((sPos.get p.e0).get p.e1).get p.e2)
    (Nat.add (sumCapsPos nMinus3 p.e2 p.e4 p.e5 (((caps.get p.e0).get p.e1).get p.e3))
      (sumSqsPos nMinus3 p.e1 p.e2 p.e3 p.e4 (sqs.get p.e0)))

def rawNegNat (nMinus3 : ℕ) (sNeg : Quad (Quad (Quad ℕ)))
    (caps : Quad (Quad (Quad (List CapNat)))) (sqs : Quad (List SqNat)) (p : RawPat) : ℕ :=
  Nat.add (((sNeg.get p.e0).get p.e1).get p.e2)
    (Nat.add (sumCapsNeg (((caps.get p.e0).get p.e1).get p.e3))
      (sumSqsNeg nMinus3 p.e1 p.e2 p.e3 p.e4 (sqs.get p.e0)))

def rawScoreInt (nMinus3 : ℕ) (cert : FourVertexCertData) (p : RawPat) : ℤ :=
  (rawPosNat nMinus3 cert.sPos cert.caps cert.sqs p : ℤ) -
    (rawNegNat nMinus3 cert.sNeg cert.caps cert.sqs p : ℤ)

def capItemIntEval (nMinus3 e2 e4 e5 : ℕ) (item : CapNat) : ℤ :=
  let hit : ℤ :=
    if optMatchNat item.req0 e2 && optMatchNat item.req1 e4 &&
       optMatchNat item.req2 e5 then 1 else 0
  (item.weight : ℤ) * ((nMinus3 : ℤ) * hit - (item.outsideCap : ℤ))

def sqItemIntEval (nMinus3 e1 e2 e3 e4 : ℕ) (item : SqNat) : ℤ :=
  let f1 := ((item.vec.get e1).get e3).toInt
  let f2 := ((item.vec.get e2).get e4).toInt
  (item.weight : ℤ) * f1 * (f1 + (nMinus3 : ℤ) * f2)

theorem sumCapsPos_sub_neg (nMinus3 e2 e4 e5 : ℕ) (L : List CapNat) :
    (sumCapsPos nMinus3 e2 e4 e5 L : ℤ) - (sumCapsNeg L : ℤ) =
      (L.map (capItemIntEval nMinus3 e2 e4 e5)).sum := by
  induction L with
  | nil => simp [sumCapsPos, sumCapsNeg]
  | cons item rest ih =>
    rw [sumCapsPos, sumCapsNeg, List.map_cons, List.sum_cons, Nat.add_eq, Nat.add_eq,
      Nat.cast_add, Nat.cast_add]
    have hhead :
        ((if (optMatchNat item.req0 e2 && optMatchNat item.req1 e4 &&
              optMatchNat item.req2 e5) = true
          then Nat.mul item.weight nMinus3 else 0 : ℕ) : ℤ) -
        ((Nat.mul item.weight item.outsideCap : ℕ) : ℤ) =
        capItemIntEval nMinus3 e2 e4 e5 item := by
      unfold capItemIntEval
      by_cases h : (optMatchNat item.req0 e2 && optMatchNat item.req1 e4 &&
          optMatchNat item.req2 e5) = true
      · simp only [h, ↓reduceIte, Nat.mul_eq, Nat.cast_mul]; ring
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.mul_eq, Nat.cast_mul, Nat.cast_zero]; ring
    linarith [ih, hhead]

theorem sumSqsPos_sub_neg (nMinus3 e1 e2 e3 e4 : ℕ) (L : List SqNat) :
    (sumSqsPos nMinus3 e1 e2 e3 e4 L : ℤ) -
      (sumSqsNeg nMinus3 e1 e2 e3 e4 L : ℤ) =
      -((L.map (sqItemIntEval nMinus3 e1 e2 e3 e4)).sum) := by
  induction L with
  | nil => simp [sumSqsPos, sumSqsNeg]
  | cons item rest ih =>
    rw [sumSqsPos, sumSqsNeg, List.map_cons, List.sum_cons, Nat.add_eq, Nat.add_eq,
      Nat.cast_add, Nat.cast_add]
    have hcur :
        ((if Bool.beq ((item.vec.get e1).get e3).isNeg ((item.vec.get e2).get e4).isNeg
          then 0
          else Nat.mul (Nat.mul item.weight nMinus3)
            (Nat.mul ((item.vec.get e1).get e3).mag ((item.vec.get e2).get e4).mag) : ℕ) : ℤ) -
        ((Nat.add (Nat.mul item.weight (Nat.mul ((item.vec.get e1).get e3).mag ((item.vec.get e1).get e3).mag))
          (if Bool.beq ((item.vec.get e1).get e3).isNeg ((item.vec.get e2).get e4).isNeg
           then Nat.mul (Nat.mul item.weight nMinus3)
             (Nat.mul ((item.vec.get e1).get e3).mag ((item.vec.get e2).get e4).mag)
           else 0) : ℕ) : ℤ) =
        -(sqItemIntEval nMinus3 e1 e2 e3 e4 item) := by
      unfold sqItemIntEval SignedNat.toInt
      cases (item.vec.get e1).get e3 with
      | mk neg1 mag1 =>
        cases (item.vec.get e2).get e4 with
        | mk neg2 mag2 =>
          cases neg1 <;> cases neg2 <;>
            simp [Bool.beq, Nat.add_eq, Nat.mul_eq] <;>
            ring
    linarith [ih, hcur]

theorem rawScoreInt_decomp (nMinus3 : ℕ) (cert : FourVertexCertData) (p : RawPat) :
    rawScoreInt nMinus3 cert p =
      ((((cert.sPos.get p.e0).get p.e1).get p.e2 : ℤ) -
        (((cert.sNeg.get p.e0).get p.e1).get p.e2 : ℤ)) +
      ((((cert.caps.get p.e0).get p.e1).get p.e3).map
        (capItemIntEval nMinus3 p.e2 p.e4 p.e5)).sum -
      ((cert.sqs.get p.e0).map
        (sqItemIntEval nMinus3 p.e1 p.e2 p.e3 p.e4)).sum := by
  unfold rawScoreInt rawPosNat rawNegNat
  simp only [Nat.add_eq, Nat.cast_add]
  have hc := sumCapsPos_sub_neg nMinus3 p.e2 p.e4 p.e5
    (((cert.caps.get p.e0).get p.e1).get p.e3)
  have hs := sumSqsPos_sub_neg nMinus3 p.e1 p.e2 p.e3 p.e4
    (cert.sqs.get p.e0)
  linarith

/-! ## Three-Root Common-Neighborhood Cap Soundness -/

def optColorValid (r : ℕ) : Option ℕ → Bool
  | none => true
  | some c => Nat.blt c r

def reqEdgeBool {n r : ℕ} (c : Fin n → Fin n → Fin r) (req : Option ℕ) (root w : Fin n) : Bool :=
  match req with
  | none => true
  | some col => decide (w ≠ root) && Nat.beq col (c root w).val

def inStotBool {n r : ℕ} (c : Fin n → Fin n → Fin r) (x₀ x₁ x₂ : Fin n) (item : CapNat)
    (w : Fin n) : Bool :=
  reqEdgeBool c item.req0 x₀ w &&
  reqEdgeBool c item.req1 x₁ w &&
  reqEdgeBool c item.req2 x₂ w

def checkCapItemValid {r : ℕ} (t tSub : Fin r → ℕ) (B a b d : ℕ) (item : CapNat) : Bool :=
  optColorValid r item.req0 && optColorValid r item.req1 && optColorValid r item.req2 &&
  ((List.finRange r).all fun col =>
    let m := item.clqMask.get col.val
    let b0 := Nat.beq (m % 2) 1
    let b1 := Nat.beq ((m / 2) % 2) 1
    let b2 := Nat.beq ((m / 4) % 2) 1
    (!b0 || item.req0 == some col.val) &&
    (!b1 || item.req1 == some col.val) &&
    (!b2 || item.req2 == some col.val) &&
    (!(b0 && b1) || Nat.beq a col.val) &&
    (!(b0 && b2) || Nat.beq b col.val) &&
    (!(b1 && b2) || Nat.beq d col.val) &&
    Nat.beq (t col - ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0)))
      (tSub col)) &&
  (let u0 := item.req0.isNone && optMatchNat item.req1 a && optMatchNat item.req2 b
   let u1 := optMatchNat item.req0 a && item.req1.isNone && optMatchNat item.req2 d
   let u2 := optMatchNat item.req0 b && optMatchNat item.req1 d && item.req2.isNone
   let used := (if u0 then 1 else 0) + (if u1 then 1 else 0) + (if u2 then 1 else 0)
   Nat.ble B (item.outsideCap + used + 1))

private theorem reqEdgeBool_eq_optMatch_of_ne {n r : ℕ} (c : Fin n → Fin n → Fin r)
    (req : Option ℕ) {root w : Fin n} (hne : w ≠ root) :
    reqEdgeBool c req root w = optMatchNat req (c root w).val := by
  cases req with
  | none => rfl
  | some col => simp [reqEdgeBool, optMatchNat, hne]

private theorem reqEdgeBool_self {n r : ℕ} (c : Fin n → Fin n → Fin r)
    (req : Option ℕ) (root : Fin n) :
    reqEdgeBool c req root root = req.isNone := by
  cases req <;> simp [reqEdgeBool]

theorem sum_capItem_at_root_le_zero {n r B : ℕ} (hn : 3 ≤ n)
    {c : Fin n → Fin n → Fin r} {t tSub : Fin r → ℕ}
    (havoid : IsAvoidingColoring c t) (hB : RamseyUpperBound tSub B)
    {x₀ x₁ x₂ : Fin n} (hx₁₀ : x₁ ≠ x₀) (hx₂₁ : x₂ ≠ x₁) (hx₂₀ : x₂ ≠ x₀)
    {item : CapNat}
    (hvalid : checkCapItemValid t tSub B (c x₀ x₁).val (c x₀ x₂).val (c x₁ x₂).val item = true) :
    ∑ x₃ ∈ ((Finset.univ.erase x₀).erase x₁).erase x₂,
      capItemIntEval (n - 3) (c x₀ x₃).val (c x₁ x₃).val (c x₂ x₃).val item ≤ 0 := by
  unfold checkCapItemValid at hvalid
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, Nat.ble_eq] at hvalid
  rcases hvalid with ⟨⟨⟨⟨hOpt0, hOpt1⟩, hOpt2⟩, hCols⟩, hBle⟩
  set U := ((Finset.univ.erase x₀).erase x₁).erase x₂
  have hcardU : U.card = n - 3 := by
    have hm₂ : x₂ ∈ ((Finset.univ : Finset (Fin n)).erase x₀).erase x₁ :=
      Finset.mem_erase.mpr ⟨hx₂₁, Finset.mem_erase.mpr ⟨hx₂₀, Finset.mem_univ x₂⟩⟩
    have hm₁ : x₁ ∈ (Finset.univ : Finset (Fin n)).erase x₀ :=
      Finset.mem_erase.mpr ⟨hx₁₀, Finset.mem_univ x₁⟩
    rw [Finset.card_erase_of_mem hm₂, Finset.card_erase_of_mem hm₁,
      Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_fin]
    omega
  let Stot : Finset (Fin n) := Finset.univ.filter (fun w => inStotBool c x₀ x₁ x₂ item w = true)
  -- Build clique witnesses Q col ⊆ {x₀, x₁, x₂}
  let Q : Fin r → Finset (Fin n) := fun col =>
    let m := item.clqMask.get col.val
    (if Nat.beq (m % 2) 1 then {x₀} else ∅) ∪
    (if Nat.beq ((m / 2) % 2) 1 then {x₁} else ∅) ∪
    (if Nat.beq ((m / 4) % 2) 1 then {x₂} else ∅)
  have hQ_sub : (fun col => t col - (Q col).card) = tSub := by
    funext col
    have hc := hCols col trivial
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Nat.beq_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hsub_eq⟩
    rw [← hsub_eq]
    congr 1
    dsimp only [Q]
    by_cases h0 : item.clqMask.get col.val % 2 = 1 <;>
    by_cases h1 : item.clqMask.get col.val / 2 % 2 = 1 <;>
    by_cases h2 : item.clqMask.get col.val / 4 % 2 = 1 <;>
      simp [Nat.beq_eq, h0, h1, h2, Finset.card_insert_of_notMem, hx₁₀.symm, hx₂₀.symm, hx₂₁.symm]
  have hStot_lt : Stot.card < B := by
    refine subset_card_lt_of_clique_extensions havoid Stot Q ?_ ?_ ?_ (by rw [hQ_sub]; exact hB)
    · intro col
      have hc := hCols col trivial
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Nat.beq_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, _⟩, _⟩, _⟩, _⟩
      rw [Finset.disjoint_left]
      intro u huQ huS
      have hS : inStotBool c x₀ x₁ x₂ item u = true := (Finset.mem_filter.mp huS).2
      unfold inStotBool at hS
      simp only [Bool.and_eq_true] at hS
      dsimp only [Q] at huQ
      simp only [Finset.mem_union] at huQ
      rcases huQ with (hu0 | hu1) | hu2
      · split_ifs at hu0 with h0
        · rw [Finset.mem_singleton] at hu0; subst hu0
          rcases hb0 with hfalse | hreq
          · exact Bool.noConfusion (hfalse.symm.trans h0)
          · rw [hreq] at hS; simp [reqEdgeBool] at hS
        · exact (Finset.notMem_empty _ hu0).elim
      · split_ifs at hu1 with h1
        · rw [Finset.mem_singleton] at hu1; subst hu1
          rcases hb1 with hfalse | hreq
          · exact Bool.noConfusion (hfalse.symm.trans h1)
          · rw [hreq] at hS; simp [reqEdgeBool] at hS
        · exact (Finset.notMem_empty _ hu1).elim
      · split_ifs at hu2 with h2
        · rw [Finset.mem_singleton] at hu2; subst hu2
          rcases hb2 with hfalse | hreq
          · exact Bool.noConfusion (hfalse.symm.trans h2)
          · rw [hreq] at hS; simp [reqEdgeBool] at hS
        · exact (Finset.notMem_empty _ hu2).elim
    · intro col u hu v hv huv
      have hc := hCols col trivial
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Nat.beq_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, he01⟩, he02⟩, he12⟩, _⟩
      dsimp only [Q] at hu hv
      simp only [Finset.mem_union] at hu hv
      have mem_case : ∀ {z : Fin n} {cond : Bool} {rtx : Fin n},
          z ∈ (if cond = true then ({rtx} : Finset (Fin n)) else ∅) → cond = true ∧ z = rtx := by
        intro z cond rtx hm
        cases cond
        · simp at hm
        · simpa using hm
      apply Fin.ext
      rcases hu with (hu0 | hu1) | hu2 <;> rcases hv with (hv0 | hv1) | hv2
      · obtain ⟨_, rfl⟩ := mem_case hu0; obtain ⟨_, rfl⟩ := mem_case hv0; exact (huv rfl).elim
      · obtain ⟨h0, rfl⟩ := mem_case hu0; obtain ⟨h1, rfl⟩ := mem_case hv1
        rcases he01 with hf | he; · simp [h0, h1] at hf
        exact he
      · obtain ⟨h0, rfl⟩ := mem_case hu0; obtain ⟨h2, rfl⟩ := mem_case hv2
        rcases he02 with hf | he; · simp [h0, h2] at hf
        exact he
      · obtain ⟨h1, rfl⟩ := mem_case hu1; obtain ⟨h0, rfl⟩ := mem_case hv0
        rcases he01 with hf | he; · simp [h0, h1] at hf
        rw [havoid.1 u v]; exact he
      · obtain ⟨_, rfl⟩ := mem_case hu1; obtain ⟨_, rfl⟩ := mem_case hv1; exact (huv rfl).elim
      · obtain ⟨h1, rfl⟩ := mem_case hu1; obtain ⟨h2, rfl⟩ := mem_case hv2
        rcases he12 with hf | he; · simp [h1, h2] at hf
        exact he
      · obtain ⟨h2, rfl⟩ := mem_case hu2; obtain ⟨h0, rfl⟩ := mem_case hv0
        rcases he02 with hf | he; · simp [h0, h2] at hf
        rw [havoid.1 u v]; exact he
      · obtain ⟨h2, rfl⟩ := mem_case hu2; obtain ⟨h1, rfl⟩ := mem_case hv1
        rcases he12 with hf | he; · simp [h1, h2] at hf
        rw [havoid.1 u v]; exact he
      · obtain ⟨_, rfl⟩ := mem_case hu2; obtain ⟨_, rfl⟩ := mem_case hv2; exact (huv rfl).elim
    · intro col u huQ w hwS
      have hc := hCols col trivial
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Nat.beq_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, _⟩, _⟩, _⟩, _⟩
      have hS : inStotBool c x₀ x₁ x₂ item w = true := (Finset.mem_filter.mp hwS).2
      unfold inStotBool at hS
      simp only [Bool.and_eq_true] at hS
      dsimp only [Q] at huQ
      simp only [Finset.mem_union] at huQ
      apply Fin.ext
      rcases huQ with (hu0 | hu1) | hu2
      · split_ifs at hu0 with h0
        · rw [Finset.mem_singleton] at hu0; subst hu0
          rcases hb0 with hf | hreq; · exact Bool.noConfusion (hf.symm.trans h0)
          have hr := hS.1.1; rw [hreq] at hr
          simp only [reqEdgeBool, Bool.and_eq_true, Nat.beq_eq] at hr
          exact hr.2.symm
        · exact (Finset.notMem_empty _ hu0).elim
      · split_ifs at hu1 with h1
        · rw [Finset.mem_singleton] at hu1; subst hu1
          rcases hb1 with hf | hreq; · exact Bool.noConfusion (hf.symm.trans h1)
          have hr := hS.1.2; rw [hreq] at hr
          simp only [reqEdgeBool, Bool.and_eq_true, Nat.beq_eq] at hr
          exact hr.2.symm
        · exact (Finset.notMem_empty _ hu1).elim
      · split_ifs at hu2 with h2
        · rw [Finset.mem_singleton] at hu2; subst hu2
          rcases hb2 with hf | hreq; · exact Bool.noConfusion (hf.symm.trans h2)
          have hr := hS.2; rw [hreq] at hr
          simp only [reqEdgeBool, Bool.and_eq_true, Nat.beq_eq] at hr
          exact hr.2.symm
        · exact (Finset.notMem_empty _ hu2).elim
  -- Split Stot into outside hits H ⊆ U and root hits UsedRoots ⊆ {x₀, x₁, x₂}
  let H : Finset (Fin n) := U.filter (fun w => inStotBool c x₀ x₁ x₂ item w = true)
  let Roots : Finset (Fin n) := {x₀, x₁, x₂}
  let UsedRoots : Finset (Fin n) := Roots.filter (fun w => inStotBool c x₀ x₁ x₂ item w = true)
  have hDisjHR : Disjoint H UsedRoots := by
    rw [Finset.disjoint_left]
    intro w hwH hwR
    have hU : w ∈ U := (Finset.mem_filter.mp hwH).1
    have hR : w ∈ Roots := (Finset.mem_filter.mp hwR).1
    simp only [U, Roots, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hU hR
    rcases hR with rfl | rfl | rfl
    · exact hU.2.2.1 rfl
    · exact hU.2.1 rfl
    · exact hU.1 rfl
  have hSubStot : H ∪ UsedRoots ⊆ Stot := by
    intro w hw
    simp only [Finset.mem_union] at hw
    rcases hw with hwH | hwR
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hwH).2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hwR).2⟩
  have hCardSum : H.card + UsedRoots.card ≤ Stot.card := by
    rw [← Finset.card_union_of_disjoint hDisjHR]
    exact Finset.card_le_card hSubStot
  have hIn0 : inStotBool c x₀ x₁ x₂ item x₀ =
      (item.req0.isNone && optMatchNat item.req1 (c x₀ x₁).val &&
       optMatchNat item.req2 (c x₀ x₂).val) := by
    unfold inStotBool
    rw [reqEdgeBool_self, reqEdgeBool_eq_optMatch_of_ne c item.req1 hx₁₀.symm,
      reqEdgeBool_eq_optMatch_of_ne c item.req2 hx₂₀.symm,
      havoid.1 x₁ x₀, havoid.1 x₂ x₀]
  have hIn1 : inStotBool c x₀ x₁ x₂ item x₁ =
      (optMatchNat item.req0 (c x₀ x₁).val && item.req1.isNone &&
       optMatchNat item.req2 (c x₁ x₂).val) := by
    unfold inStotBool
    rw [reqEdgeBool_eq_optMatch_of_ne c item.req0 hx₁₀, reqEdgeBool_self,
      reqEdgeBool_eq_optMatch_of_ne c item.req2 hx₂₁.symm, havoid.1 x₂ x₁]
  have hIn2 : inStotBool c x₀ x₁ x₂ item x₂ =
      (optMatchNat item.req0 (c x₀ x₂).val && optMatchNat item.req1 (c x₁ x₂).val &&
       item.req2.isNone) := by
    unfold inStotBool
    rw [reqEdgeBool_eq_optMatch_of_ne c item.req0 hx₂₀,
      reqEdgeBool_eq_optMatch_of_ne c item.req1 hx₂₁, reqEdgeBool_self]
  have hUsedCard : UsedRoots.card =
      (if item.req0.isNone && optMatchNat item.req1 (c x₀ x₁).val &&
          optMatchNat item.req2 (c x₀ x₂).val then 1 else 0) +
      (if optMatchNat item.req0 (c x₀ x₁).val && item.req1.isNone &&
          optMatchNat item.req2 (c x₁ x₂).val then 1 else 0) +
      (if optMatchNat item.req0 (c x₀ x₂).val && optMatchNat item.req1 (c x₁ x₂).val &&
          item.req2.isNone then 1 else 0) := by
    dsimp only [UsedRoots, Roots]
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton, hIn0, hIn1, hIn2]
    have hnot0 : x₀ ∉ ({x₁, x₂} : Finset (Fin n)) := by
      simp [hx₁₀.symm, hx₂₀.symm]
    have hnot1 : x₁ ∉ ({x₂} : Finset (Fin n)) := by
      simp [hx₂₁.symm]
    split_ifs <;> simp [Finset.card_insert_of_notMem, hx₁₀.symm, hx₂₀.symm, hx₂₁.symm]
  have hH_le : H.card ≤ item.outsideCap := by
    simp only [Bool.and_eq_true] at hUsedCard
    rw [hUsedCard] at hCardSum
    omega
  -- Evaluate the sum over x₃ ∈ U in terms of H.card and U.card = n - 3
  have hHitEq : ∀ x₃ ∈ U,
      (optMatchNat item.req0 (c x₀ x₃).val && optMatchNat item.req1 (c x₁ x₃).val &&
       optMatchNat item.req2 (c x₂ x₃).val) = inStotBool c x₀ x₁ x₂ item x₃ := by
    intro x₃ hx₃
    have hm : x₃ ∈ ((Finset.univ.erase x₀).erase x₁).erase x₂ := hx₃
    simp only [Finset.mem_erase] at hm
    unfold inStotBool
    rw [reqEdgeBool_eq_optMatch_of_ne c item.req0 hm.2.2.1,
      reqEdgeBool_eq_optMatch_of_ne c item.req1 hm.2.1,
      reqEdgeBool_eq_optMatch_of_ne c item.req2 hm.1]
  have hSumHit : ∑ x₃ ∈ U,
      (if (optMatchNat item.req0 (c x₀ x₃).val && optMatchNat item.req1 (c x₁ x₃).val &&
           optMatchNat item.req2 (c x₂ x₃).val) = true then (1 : ℤ) else 0) = (H.card : ℤ) := by
    have hc : ∀ x₃ ∈ U,
        (if (optMatchNat item.req0 (c x₀ x₃).val && optMatchNat item.req1 (c x₁ x₃).val &&
             optMatchNat item.req2 (c x₂ x₃).val) = true then (1 : ℤ) else 0) =
        (if inStotBool c x₀ x₁ x₂ item x₃ = true then (1 : ℤ) else 0) := by
      intro x₃ hx₃; rw [hHitEq x₃ hx₃]
    rw [Finset.sum_congr rfl hc, Finset.sum_boole]
  have hExpand : ∀ x₃ ∈ U,
      capItemIntEval (n - 3) (c x₀ x₃).val (c x₁ x₃).val (c x₂ x₃).val item =
        (item.weight : ℤ) * ((n - 3 : ℕ) : ℤ) *
          (if (optMatchNat item.req0 (c x₀ x₃).val && optMatchNat item.req1 (c x₁ x₃).val &&
               optMatchNat item.req2 (c x₂ x₃).val) = true then (1 : ℤ) else 0) -
        (item.weight : ℤ) * (item.outsideCap : ℤ) := by
    intro x₃ _
    unfold capItemIntEval
    ring
  rw [Finset.sum_congr rfl hExpand, Finset.sum_sub_distrib, ← Finset.mul_sum, hSumHit,
    Finset.sum_const, nsmul_eq_mul, hcardU]
  have hdiff : ((H.card : ℤ) - (item.outsideCap : ℤ)) ≤ 0 := by
    have hcast : (H.card : ℤ) ≤ (item.outsideCap : ℤ) := Nat.cast_le.mpr hH_le
    linarith
  have hw_nn : (0 : ℤ) ≤ (item.weight : ℤ) * ((n - 3 : ℕ) : ℤ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmul : ((item.weight : ℤ) * ((n - 3 : ℕ) : ℤ)) * ((H.card : ℤ) - (item.outsideCap : ℤ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw_nn hdiff
  linarith

/-! ## Flat Falling-Factorial Profile Evaluator and Checker -/

def evalFlatQuad (s : Quad (Quad (Quad ℕ))) (d0 d1 d2 d3 : ℕ) : ℕ :=
  let f0 := Nat.mul d0 (Nat.sub d0 1)
  let f1 := Nat.mul d1 (Nat.sub d1 1)
  let f2 := Nat.mul d2 (Nat.sub d2 1)
  let f3 := Nat.mul d3 (Nat.sub d3 1)
  let tCube :=
    Nat.add (Nat.mul (((s.get 0).get 0).get 0) (Nat.mul f0 (Nat.sub d0 2)))
    (Nat.add (Nat.mul (((s.get 1).get 1).get 1) (Nat.mul f1 (Nat.sub d1 2)))
    (Nat.add (Nat.mul (((s.get 2).get 2).get 2) (Nat.mul f2 (Nat.sub d2 2)))
             (Nat.mul (((s.get 3).get 3).get 3) (Nat.mul f3 (Nat.sub d3 2)))))
  let sPair (i j : ℕ) :=
    Nat.add (((s.get i).get i).get j) (Nat.add (((s.get i).get j).get i) (((s.get j).get i).get i))
  let tPair :=
    Nat.add (Nat.mul (sPair 0 1) (Nat.mul f0 d1))
    (Nat.add (Nat.mul (sPair 0 2) (Nat.mul f0 d2))
    (Nat.add (Nat.mul (sPair 0 3) (Nat.mul f0 d3))
    (Nat.add (Nat.mul (sPair 1 0) (Nat.mul f1 d0))
    (Nat.add (Nat.mul (sPair 1 2) (Nat.mul f1 d2))
    (Nat.add (Nat.mul (sPair 1 3) (Nat.mul f1 d3))
    (Nat.add (Nat.mul (sPair 2 0) (Nat.mul f2 d0))
    (Nat.add (Nat.mul (sPair 2 1) (Nat.mul f2 d1))
    (Nat.add (Nat.mul (sPair 2 3) (Nat.mul f2 d3))
    (Nat.add (Nat.mul (sPair 3 0) (Nat.mul f3 d0))
    (Nat.add (Nat.mul (sPair 3 1) (Nat.mul f3 d1))
             (Nat.mul (sPair 3 2) (Nat.mul f3 d2))))))))))))
  let sDist (i j k : ℕ) :=
    Nat.add (((s.get i).get j).get k) (Nat.add (((s.get i).get k).get j)
    (Nat.add (((s.get j).get i).get k) (Nat.add (((s.get j).get k).get i)
    (Nat.add (((s.get k).get i).get j) (((s.get k).get j).get i)))))
  let tDist :=
    Nat.add (Nat.mul (sDist 0 1 2) (Nat.mul d0 (Nat.mul d1 d2)))
    (Nat.add (Nat.mul (sDist 0 1 3) (Nat.mul d0 (Nat.mul d1 d3)))
    (Nat.add (Nat.mul (sDist 0 2 3) (Nat.mul d0 (Nat.mul d2 d3)))
             (Nat.mul (sDist 1 2 3) (Nat.mul d1 (Nat.mul d2 d3)))))
  Nat.add tCube (Nat.add tPair tDist)

private theorem sum_fin_three {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [hu]
  simp [add_assoc]

private theorem sum_fin_four {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [hu]
  simp [add_assoc]

theorem sum_tripleColorMult_three (s : Quad (Quad (Quad ℕ))) (d : Fin 3 → ℕ) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      (((s.get i.val).get j.val).get k.val) * tripleColorMult d i j k =
      evalFlatQuad s (d 0) (d 1) (d 2) 0 := by
  simp only [sum_fin_three, evalFlatQuad, tripleColorMult, Nat.add_eq, Nat.mul_eq, Nat.sub_eq,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  have h01 : ((0 : Fin 3) = 1) = False := by decide
  have h02 : ((0 : Fin 3) = 2) = False := by decide
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h12 : ((1 : Fin 3) = 2) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  simp only [h01, h02, h10, h12, h20, h21, and_self, and_false, false_and,
    ↓reduceIte, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  ring

theorem sum_tripleColorMult_four (s : Quad (Quad (Quad ℕ))) (d : Fin 4 → ℕ) :
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      (((s.get i.val).get j.val).get k.val) * tripleColorMult d i j k =
      evalFlatQuad s (d 0) (d 1) (d 2) (d 3) := by
  simp only [sum_fin_four, evalFlatQuad, tripleColorMult, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  have v3 : ((3 : Fin 4).val) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, v3]
  have h01 : ((0 : Fin 4) = 1) = False := by decide
  have h02 : ((0 : Fin 4) = 2) = False := by decide
  have h03 : ((0 : Fin 4) = 3) = False := by decide
  have h10 : ((1 : Fin 4) = 0) = False := by decide
  have h12 : ((1 : Fin 4) = 2) = False := by decide
  have h13 : ((1 : Fin 4) = 3) = False := by decide
  have h20 : ((2 : Fin 4) = 0) = False := by decide
  have h21 : ((2 : Fin 4) = 1) = False := by decide
  have h23 : ((2 : Fin 4) = 3) = False := by decide
  have h30 : ((3 : Fin 4) = 0) = False := by decide
  have h31 : ((3 : Fin 4) = 1) = False := by decide
  have h32 : ((3 : Fin 4) = 2) = False := by decide
  simp only [h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32,
    and_self, and_false, false_and, ↓reduceIte]
  ring

def allRange : ℕ → (ℕ → Bool) → Bool
  | 0, fn => fn 0
  | k + 1, fn =>
    match fn (k + 1) with
    | true => allRange k fn
    | false => false

theorem allRange_iff {m : ℕ} {fn : ℕ → Bool} :
    allRange m fn = true ↔ ∀ x ≤ m, fn x = true := by
  induction m with
  | zero => simp [allRange]
  | succ k ih =>
    unfold allRange
    cases hfk : fn (k + 1)
    · constructor
      · intro h; exact Bool.noConfusion h
      · intro hall
        have h1 := hall (k + 1) (le_refl _)
        rw [hfk] at h1
        exact Bool.noConfusion h1
    · rw [ih]
      constructor
      · intro hall x hx
        rcases Nat.of_le_succ hx with hle | rfl
        · exact hall x hle
        · exact hfk
      · intro hall x hx
        exact hall x (Nat.le_succ_of_le hx)

def natMin (a b : ℕ) : ℕ := if Nat.ble a b then a else b

theorem le_natMin {x a b : ℕ} (ha : x ≤ a) (hb : x ≤ b) : x ≤ natMin a b := by
  unfold natMin
  split_ifs <;> assumption

def checkProfilesQuad (sPos sNeg : Quad (Quad (Quad ℕ)))
    (c0 c1 c2 c3 deficit : ℕ) : Bool :=
  allRange (natMin deficit c0) fun x0 =>
    let rem1 := Nat.sub deficit x0
    allRange (natMin rem1 c1) fun x1 =>
      let rem2 := Nat.sub rem1 x1
      allRange (natMin rem2 c2) fun x2 =>
        let x3 := Nat.sub rem2 x2
        if Nat.ble x3 c3 then
          Nat.ble (evalFlatQuad sPos (Nat.sub c0 x0) (Nat.sub c1 x1)
                    (Nat.sub c2 x2) (Nat.sub c3 x3))
                  (evalFlatQuad sNeg (Nat.sub c0 x0) (Nat.sub c1 x1)
                    (Nat.sub c2 x2) (Nat.sub c3 x3))
        else true

theorem checkProfilesQuad_sound {sPos sNeg : Quad (Quad (Quad ℕ))}
    {c0 c1 c2 c3 nMinus1 : ℕ}
    (hsum_le : nMinus1 ≤ c0 + c1 + c2 + c3)
    (hprof : checkProfilesQuad sPos sNeg c0 c1 c2 c3
      (c0 + c1 + c2 + c3 - nMinus1) = true)
    {d0 d1 d2 d3 : ℕ}
    (hd₀ : d0 ≤ c0) (hd₁ : d1 ≤ c1) (hd₂ : d2 ≤ c2) (hd₃ : d3 ≤ c3)
    (hsum_d : d0 + d1 + d2 + d3 = nMinus1) :
    evalFlatQuad sPos d0 d1 d2 d3 ≤ evalFlatQuad sNeg d0 d1 d2 d3 := by
  set deficit := c0 + c1 + c2 + c3 - nMinus1
  let x₀ := c0 - d0
  let x₁ := c1 - d1
  let x₂ := c2 - d2
  let x₃ := c3 - d3
  have hxsum : x₀ + x₁ + x₂ + x₃ = deficit := by omega
  unfold checkProfilesQuad at hprof
  have h₀ := (allRange_iff.mp hprof) x₀ (le_natMin (by omega) (by omega))
  have h₁ := (allRange_iff.mp h₀) x₁ (le_natMin (by rw [Nat.sub_eq]; omega) (by omega))
  have h₂ := (allRange_iff.mp h₁) x₂ (le_natMin (by simp only [Nat.sub_eq]; omega) (by omega))
  dsimp only at h₂
  have hx₃_eq : Nat.sub (Nat.sub (Nat.sub deficit x₀) x₁) x₂ = x₃ := by
    simp only [Nat.sub_eq]; omega
  rw [hx₃_eq] at h₂
  have hble₃ : Nat.ble x₃ c3 = true := Nat.ble_eq.mpr (by omega)
  simp only [hble₃, ↓reduceIte] at h₂
  have r₀ : Nat.sub c0 x₀ = d0 := by simp only [Nat.sub_eq]; omega
  have r₁ : Nat.sub c1 x₁ = d1 := by simp only [Nat.sub_eq]; omega
  have r₂ : Nat.sub c2 x₂ = d2 := by simp only [Nat.sub_eq]; omega
  have r₃ : Nat.sub c3 x₃ = d3 := by simp only [Nat.sub_eq]; omega
  rw [r₀, r₁, r₂, r₃] at h₂
  exact Nat.ble_eq.mp h₂

/-! ## Fast Orbit Positivity and Packed Witness Checkers -/

def checkOrbitsFast (nMinus3 : ℕ) (sPos sNeg : Quad (Quad (Quad ℕ)))
    (caps : Quad (Quad (Quad (List CapNat)))) (sqs : Quad (List SqNat))
    (cols : List (Quad ℕ)) (vps : List RawPat) (reps : List RawPat) : Bool :=
  let capsNeg : Quad (Quad (Quad ℕ)) := caps.map (fun q1 => q1.map (fun q2 => q2.map sumCapsNeg))
  checkOrbitsLoop nMinus3 sPos sNeg caps capsNeg sqs cols vps reps
where
  checkOrbitsLoop (nMinus3 : ℕ) (sp sn : Quad (Quad (Quad ℕ)))
      (cp : Quad (Quad (Quad (List CapNat)))) (cn : Quad (Quad (Quad ℕ)))
      (sq : Quad (List SqNat)) (cols : List (Quad ℕ)) (vps : List RawPat) : List RawPat → Bool
    | [] => true
    | rep :: rest =>
      let evalPos (p : RawPat) : ℕ :=
        Nat.add (((sp.get p.e0).get p.e1).get p.e2)
          (Nat.add (sumCapsPos nMinus3 p.e2 p.e4 p.e5 (((cp.get p.e0).get p.e1).get p.e3))
            (sumSqsPos nMinus3 p.e1 p.e2 p.e3 p.e4 (sq.get p.e0)))
      let evalNeg (p : RawPat) : ℕ :=
        Nat.add (((sn.get p.e0).get p.e1).get p.e2)
          (Nat.add (((cn.get p.e0).get p.e1).get p.e3)
            (sumSqsNeg nMinus3 p.e1 p.e2 p.e3 p.e4 (sq.get p.e0)))
      let pos := cols.foldr (fun cm acc => Nat.add (vps.foldr (fun vp a => Nat.add (evalPos (applyPermAndCol cm vp rep)) a) 0) acc) 0
      let neg := cols.foldr (fun cm acc => Nat.add (vps.foldr (fun vp a => Nat.add (evalNeg (applyPermAndCol cm vp rep)) a) 0) acc) 0
      match Nat.blt neg pos with
      | true => checkOrbitsLoop nMinus3 sp sn cp cn sq cols vps rest
      | false => false

theorem checkOrbitsFast_append {nMinus3 : ℕ} {sPos sNeg : Quad (Quad (Quad ℕ))}
    {caps : Quad (Quad (Quad (List CapNat)))} {sqs : Quad (List SqNat)}
    {cols : List (Quad ℕ)} {vps rs1 rs2 : List RawPat}
    (h1 : checkOrbitsFast nMinus3 sPos sNeg caps sqs cols vps rs1 = true)
    (h2 : checkOrbitsFast nMinus3 sPos sNeg caps sqs cols vps rs2 = true) :
    checkOrbitsFast nMinus3 sPos sNeg caps sqs cols vps (rs1 ++ rs2) = true := by
  unfold checkOrbitsFast at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  induction rs1 with
  | nil => exact h2
  | cons rep rest ih =>
    rw [List.cons_append]
    unfold checkOrbitsFast.checkOrbitsLoop at h1 ⊢
    dsimp only at h1 ⊢
    split at h1
    · exact ih h1
    · simp at h1

def symScoreList (nMinus3 : ℕ) (cert : FourVertexCertData) (p : RawPat) : ℤ :=
  (cert.cols.map fun cm =>
    (allRawVps.map fun vp => rawScoreInt nMinus3 cert (applyPermAndCol cm vp p)).sum).sum

private theorem foldr_natAdd_sub {α : Type*} (L : List α) (fPos fNeg : α → ℕ) :
    ((L.foldr (fun x acc => Nat.add (fPos x) acc) 0 : ℕ) : ℤ) -
      ((L.foldr (fun x acc => Nat.add (fNeg x) acc) 0 : ℕ) : ℤ) =
      (L.map (fun x => (fPos x : ℤ) - (fNeg x : ℤ))).sum := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    rw [List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons,
      Nat.add_eq, Nat.add_eq, Nat.cast_add, Nat.cast_add]
    linarith [ih]

theorem checkOrbitsFast_sound {nMinus3 : ℕ} {cert : FourVertexCertData}
    (horb : checkOrbitsFast nMinus3 cert.sPos cert.sNeg cert.caps cert.sqs
      cert.cols allRawVps cert.reps = true) :
    ∀ rep ∈ cert.reps, 0 < symScoreList nMinus3 cert rep := by
  unfold checkOrbitsFast at horb
  set cn := cert.caps.map (fun q1 => q1.map (fun q2 => q2.map sumCapsNeg))
  have hNegEq : ∀ p : RawPat,
      Nat.add (((cert.sNeg.get p.e0).get p.e1).get p.e2)
        (Nat.add (((cn.get p.e0).get p.e1).get p.e3)
          (sumSqsNeg nMinus3 p.e1 p.e2 p.e3 p.e4 (cert.sqs.get p.e0))) =
      rawNegNat nMinus3 cert.sNeg cert.caps cert.sqs p := by
    intro p
    simp only [cn, rawNegNat, Quad.get_map]
  suffices hloop : ∀ (rs : List RawPat),
      checkOrbitsFast.checkOrbitsLoop nMinus3 cert.sPos cert.sNeg cert.caps cn cert.sqs
        cert.cols allRawVps rs = true →
      ∀ rep ∈ rs, 0 < symScoreList nMinus3 cert rep from
    hloop cert.reps horb
  intro rs
  induction rs with
  | nil => intro _ _ hm; exact (List.not_mem_nil hm).elim
  | cons hd tl ih =>
    intro hcons rep hmem
    unfold checkOrbitsFast.checkOrbitsLoop at hcons
    dsimp only at hcons
    simp_rw [hNegEq] at hcons
    change (match Nat.blt
        (cert.cols.foldr (fun cm acc => Nat.add (allRawVps.foldr (fun vp a =>
          Nat.add (rawNegNat nMinus3 cert.sNeg cert.caps cert.sqs (applyPermAndCol cm vp hd)) a) 0) acc) 0)
        (cert.cols.foldr (fun cm acc => Nat.add (allRawVps.foldr (fun vp a =>
          Nat.add (rawPosNat nMinus3 cert.sPos cert.caps cert.sqs (applyPermAndCol cm vp hd)) a) 0) acc) 0) with
      | true => checkOrbitsFast.checkOrbitsLoop nMinus3 cert.sPos cert.sNeg cert.caps cn cert.sqs cert.cols allRawVps tl
      | false => false) = true at hcons
    cases hblt : Nat.blt
        (cert.cols.foldr (fun cm acc => Nat.add (allRawVps.foldr (fun vp a =>
          Nat.add (rawNegNat nMinus3 cert.sNeg cert.caps cert.sqs (applyPermAndCol cm vp hd)) a) 0) acc) 0)
        (cert.cols.foldr (fun cm acc => Nat.add (allRawVps.foldr (fun vp a =>
          Nat.add (rawPosNat nMinus3 cert.sPos cert.caps cert.sqs (applyPermAndCol cm vp hd)) a) 0) acc) 0)
    · rw [hblt] at hcons; exact Bool.noConfusion hcons
    · rw [hblt] at hcons
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hlt := Nat.blt_eq.mp hblt
        have hcast :
            ((cert.cols.foldr (fun cm acc => Nat.add (allRawVps.foldr (fun vp a =>
              Nat.add (rawNegNat nMinus3 cert.sNeg cert.caps cert.sqs (applyPermAndCol cm vp rep)) a) 0) acc) 0 : ℕ) : ℤ) <
            ((cert.cols.foldr (fun cm acc => Nat.add (allRawVps.foldr (fun vp a =>
              Nat.add (rawPosNat nMinus3 cert.sPos cert.caps cert.sqs (applyPermAndCol cm vp rep)) a) 0) acc) 0 : ℕ) : ℤ) :=
          Nat.cast_lt.mpr hlt
        have hdiff : (0 : ℤ) <
            ((cert.cols.foldr (fun cm acc => Nat.add (allRawVps.foldr (fun vp a =>
              Nat.add (rawPosNat nMinus3 cert.sPos cert.caps cert.sqs (applyPermAndCol cm vp rep)) a) 0) acc) 0 : ℕ) : ℤ) -
            ((cert.cols.foldr (fun cm acc => Nat.add (allRawVps.foldr (fun vp a =>
              Nat.add (rawNegNat nMinus3 cert.sNeg cert.caps cert.sqs (applyPermAndCol cm vp rep)) a) 0) acc) 0 : ℕ) : ℤ) := by
          linarith
        rw [foldr_natAdd_sub] at hdiff
        unfold symScoreList
        have hinner : ∀ cm : Quad ℕ,
            ((allRawVps.foldr (fun vp a => Nat.add (rawPosNat nMinus3 cert.sPos cert.caps cert.sqs (applyPermAndCol cm vp rep)) a) 0 : ℕ) : ℤ) -
            ((allRawVps.foldr (fun vp a => Nat.add (rawNegNat nMinus3 cert.sNeg cert.caps cert.sqs (applyPermAndCol cm vp rep)) a) 0 : ℕ) : ℤ) =
            (allRawVps.map (fun vp => rawScoreInt nMinus3 cert (applyPermAndCol cm vp rep))).sum :=
          fun cm => foldr_natAdd_sub allRawVps _ _
        simpa only [hinner] using hdiff
      · exact ih hcons rep htl

def forbidsRaw {r : ℕ} (t : Fin r → ℕ) (p : RawPat) : Bool :=
  (List.finRange r).any fun col =>
    let c := col.val
    let m := t col
    if Nat.beq m 0 || Nat.beq m 1 then true
    else if Nat.beq m 2 then
      Nat.beq p.e0 c || Nat.beq p.e1 c || Nat.beq p.e2 c ||
      Nat.beq p.e3 c || Nat.beq p.e4 c || Nat.beq p.e5 c
    else if Nat.beq m 3 then
      (Nat.beq p.e0 c && Nat.beq p.e1 c && Nat.beq p.e3 c) ||
      (Nat.beq p.e0 c && Nat.beq p.e2 c && Nat.beq p.e4 c) ||
      (Nat.beq p.e1 c && Nat.beq p.e2 c && Nat.beq p.e5 c) ||
      (Nat.beq p.e3 c && Nat.beq p.e4 c && Nat.beq p.e5 c)
    else if Nat.beq m 4 then
      Nat.beq p.e0 c && Nat.beq p.e1 c && Nat.beq p.e2 c &&
      Nat.beq p.e3 c && Nat.beq p.e4 c && Nat.beq p.e5 c
    else false

private theorem nat_beq_false_of_ne {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact (h (Nat.beq_eq.mp hb)).elim

private theorem nat_ble_false_of_lt {x y : ℕ} (h : y < x) : Nat.ble x y = false := by
  cases hb : Nat.ble x y
  · rfl
  · have hle := Nat.ble_eq.mp hb
    omega

theorem forbidsRaw_toRawPat {r : ℕ} (t : Fin r → ℕ) (p : FourPattern r) :
    forbidsRaw t p.toRawPat = patternHasForbiddenClique t p := by
  unfold forbidsRaw patternHasForbiddenClique FourPattern.toRawPat
  have hfin_beq : ∀ a b : Fin r, (a == b) = Nat.beq a.val b.val := by
    intro a b
    by_cases h : a = b
    · subst h; simp
    · have hv : a.val ≠ b.val := fun hv => h (Fin.ext hv)
      have hb1 : (a == b) = false := beq_false_of_ne h
      have hb2 : Nat.beq a.val b.val = false := nat_beq_false_of_ne hv
      rw [hb1, hb2]
  have hnat_beq : ∀ x y : ℕ, (x == y) = Nat.beq x y := fun _ _ => rfl
  simp only [hfin_beq, hnat_beq]

def stepQuad {α : Type} (fn : ℕ → α → Option α) (st : α) : Option α :=
  match fn 0 st with
  | none => none
  | some s1 => match fn 1 s1 with
    | none => none
    | some s2 => match fn 2 s2 with
      | none => none
      | some s3 => fn 3 s3

def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, fn =>
    match fn k with
    | false => false
    | true => allBelow k fn

theorem allBelow_iff {r : ℕ} {fn : ℕ → Bool} :
    allBelow r fn = true ↔ ∀ i < r, fn i = true := by
  induction r with
  | zero => simp [allBelow]
  | succ k ih =>
    unfold allBelow
    cases hfk : fn k
    · constructor
      · intro h; exact Bool.noConfusion h
      · intro hall
        have h1 := hall k (Nat.lt_succ_self k)
        rw [hfk] at h1
        exact Bool.noConfusion h1
    · rw [ih]
      constructor
      · intro h i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact h i hlt
        · exact hfk
      · intro h i hi
        exact h i (Nat.lt_succ_of_lt hi)

def checkWitnessLeaf {r : ℕ} (t : Fin r → ℕ) (numReps numCols : ℕ)
    (reps : BinLookup RawPat) (cols : BinLookup (Quad ℕ)) (vps : BinLookup RawPat)
    (e0 e1 e2 e3 e4 e5 code : ℕ) : Bool :=
  if Nat.ble r e4 || Nat.ble r e5 then true
  else
    let p : RawPat := ⟨e0, e1, e2, e3, e4, e5⟩
    if Nat.beq code 65535 then forbidsRaw t p
    else
      let ri := Nat.div code 256
      let rem := Nat.mod code 256
      let ci := Nat.div rem 32
      let vi := Nat.mod rem 32
      Nat.blt ri numReps && Nat.blt ci numCols && Nat.blt vi 24 &&
        RawPat.beq (applyPermAndCol (cols.get ci) (vps.get vi) (reps.get ri)) p

def checkWitnessBlock {r : ℕ} (t : Fin r → ℕ) (numReps numCols : ℕ)
    (reps : BinLookup RawPat) (cols : BinLookup (Quad ℕ)) (vps : BinLookup RawPat)
    (e0 e1 e2 e3 packed : ℕ) : Bool :=
  let step (e4 e5 w : ℕ) : Option ℕ :=
    if checkWitnessLeaf t numReps numCols reps cols vps e0 e1 e2 e3 e4 e5
         (Nat.mod w 65536) then
      some (Nat.div w 65536)
    else none
  match stepQuad (fun e4 => stepQuad (fun e5 => step e4 e5)) packed with
  | some _ => true
  | none => false

def checkAllPatsQuad {r : ℕ} (t : Fin r → ℕ) (numReps numCols : ℕ)
    (reps : BinLookup RawPat) (cols : BinLookup (Quad ℕ)) (vps : BinLookup RawPat)
    (grid : Quad (Quad (Quad (Quad ℕ)))) : Bool :=
  allBelow r fun e0 =>
    allBelow r fun e1 =>
      allBelow r fun e2 =>
        allBelow r fun e3 =>
          checkWitnessBlock t numReps numCols reps cols vps e0 e1 e2 e3
            ((((grid.get e0).get e1).get e2).get e3)

private theorem stepQuad_some {α : Type} {fn : ℕ → α → Option α} {st out : α}
    (h : stepQuad fn st = some out) :
    ∃ s₁ s₂ s₃, fn 0 st = some s₁ ∧ fn 1 s₁ = some s₂ ∧ fn 2 s₂ = some s₃ ∧ fn 3 s₃ = some out := by
  unfold stepQuad at h
  cases h0 : fn 0 st with
  | none => simp [h0] at h
  | some s₁ =>
    simp only [h0] at h
    cases h1 : fn 1 s₁ with
    | none => simp [h1] at h
    | some s₂ =>
      simp only [h1] at h
      cases h2 : fn 2 s₂ with
      | none => simp [h2] at h
      | some s₃ =>
        simp only [h2] at h
        exact ⟨s₁, s₂, s₃, rfl, h1, h2, h⟩

theorem checkAllPatsQuad_sound {r : ℕ} (hr : r ≤ 4) {t : Fin r → ℕ} {numReps numCols : ℕ}
    {reps : BinLookup RawPat} {cols : BinLookup (Quad ℕ)} {vps : BinLookup RawPat}
    {grid : Quad (Quad (Quad (Quad ℕ)))}
    (hwit : checkAllPatsQuad t numReps numCols reps cols vps grid = true)
    {p : FourPattern r} (havoid : patternHasForbiddenClique t p = false) :
    ∃ ri < numReps, ∃ ci < numCols, ∃ vi < 24,
      applyPermAndCol (cols.get ci) (vps.get vi) (reps.get ri) = p.toRawPat := by
  unfold checkAllPatsQuad at hwit
  have h₀ := (allBelow_iff.mp hwit) p.c01.val p.c01.isLt
  have h₁ := (allBelow_iff.mp h₀) p.c02.val p.c02.isLt
  have h₂ := (allBelow_iff.mp h₁) p.c03.val p.c03.isLt
  have h₃ := (allBelow_iff.mp h₂) p.c12.val p.c12.isLt
  unfold checkWitnessBlock at h₃
  dsimp only at h₃
  cases hres :
    stepQuad (fun e4 => stepQuad (fun e5 w =>
      if checkWitnessLeaf t numReps numCols reps cols vps
           p.c01.val p.c02.val p.c03.val p.c12.val e4 e5
           (Nat.mod w 65536) = true then
        some (Nat.div w 65536)
      else none))
      ((((grid.get p.c01.val).get p.c02.val).get p.c03.val).get p.c12.val) with
  | none => rw [hres] at h₃; exact Bool.noConfusion h₃
  | some finalW =>
    obtain ⟨w₁, w₂, w₃, hw0, hw1, hw2, hw3⟩ := stepQuad_some hres
    have hFourLt : p.c13.val < 4 := lt_of_lt_of_le p.c13.isLt hr
    have hFiveLt : p.c23.val < 4 := lt_of_lt_of_le p.c23.isLt hr
    have hex_row : ∃ rowIn rowOut,
        stepQuad (fun e5 w =>
          if checkWitnessLeaf t numReps numCols reps cols vps
               p.c01.val p.c02.val p.c03.val p.c12.val p.c13.val e5
               (Nat.mod w 65536) = true then
            some (Nat.div w 65536)
          else none) rowIn = some rowOut := by
      rcases (by omega : p.c13.val = 0 ∨ p.c13.val = 1 ∨ p.c13.val = 2 ∨ p.c13.val = 3)
        with h4 | h4 | h4 | h4 <;> rw [h4]
      · exact ⟨_, _, hw0⟩
      · exact ⟨_, _, hw1⟩
      · exact ⟨_, _, hw2⟩
      · exact ⟨_, _, hw3⟩
    obtain ⟨rowIn, rowOut, hrow⟩ := hex_row
    obtain ⟨u₁, u₂, u₃, hu0, hu1, hu2, hu3⟩ := stepQuad_some hrow
    have hex_leaf : ∃ wIn wOut,
        (if checkWitnessLeaf t numReps numCols reps cols vps
              p.c01.val p.c02.val p.c03.val p.c12.val
              p.c13.val p.c23.val (Nat.mod wIn 65536) = true then
           some (Nat.div wIn 65536)
         else none) = some wOut := by
      rcases (by omega : p.c23.val = 0 ∨ p.c23.val = 1 ∨ p.c23.val = 2 ∨ p.c23.val = 3)
        with h5 | h5 | h5 | h5 <;> rw [h5]
      · exact ⟨_, _, hu0⟩
      · exact ⟨_, _, hu1⟩
      · exact ⟨_, _, hu2⟩
      · exact ⟨_, _, hu3⟩
    obtain ⟨wIn, _, hleaf_opt⟩ := hex_leaf
    split_ifs at hleaf_opt with hleaf
    unfold checkWitnessLeaf at hleaf
    have hnot_ge : (Nat.ble r p.c13.val || Nat.ble r p.c23.val) = false := by
      rw [nat_ble_false_of_lt p.c13.isLt, nat_ble_false_of_lt p.c23.isLt]
      rfl
    rw [hnot_ge] at hleaf
    simp only [Bool.false_eq_true, ↓reduceIte] at hleaf
    change (if Nat.beq (Nat.mod wIn 65536) 65535 then forbidsRaw t p.toRawPat else _) = true at hleaf
    by_cases hskip : Nat.beq (Nat.mod wIn 65536) 65535 = true
    · simp only [hskip, ↓reduceIte, forbidsRaw_toRawPat, havoid] at hleaf
      exact Bool.noConfusion hleaf
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq,
        RawPat.beq_iff] at hleaf
      rcases hleaf with ⟨⟨⟨hri, hci⟩, hvi⟩, heq⟩
      exact ⟨_, hri, _, hci, _, hvi, heq⟩

/-! ## Metadata Validation and Master Certificate Soundness Theorem -/

def checkRawPatValid (r : ℕ) (p : RawPat) : Bool :=
  Nat.blt p.e0 r && Nat.blt p.e1 r && Nat.blt p.e2 r &&
  Nat.blt p.e3 r && Nat.blt p.e4 r && Nat.blt p.e5 r

def rawPatToFourPattern {r : ℕ} (p : RawPat) (hv : checkRawPatValid r p = true) :
    FourPattern r := by
  unfold checkRawPatValid at hv
  simp only [Bool.and_eq_true, Nat.blt_eq] at hv
  exact ⟨⟨p.e0, hv.1.1.1.1.1⟩, ⟨p.e1, hv.1.1.1.1.2⟩, ⟨p.e2, hv.1.1.1.2⟩,
         ⟨p.e3, hv.1.1.2⟩, ⟨p.e4, hv.1.2⟩, ⟨p.e5, hv.2⟩⟩

theorem rawPatToFourPattern_toRawPat {r : ℕ} (p : RawPat) (hv : checkRawPatValid r p = true) :
    (rawPatToFourPattern p hv).toRawPat = p := by
  cases p; rfl

def checkNoDupQuads : List (Quad ℕ) → Bool
  | [] => true
  | q :: rest => !(rest.any (fun x => decide (x = q))) && checkNoDupQuads rest

theorem checkNoDupQuads_nodup {L : List (Quad ℕ)} (h : checkNoDupQuads L = true) :
    L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons q rest ih =>
    unfold checkNoDupQuads at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 q hm (decide_eq_true rfl), ih h.2⟩

def checkColGroupValid {r : ℕ} (t : Fin r → ℕ) (cols : List (Quad ℕ)) : Bool :=
  checkNoDupQuads cols &&
  (cols.all fun cm =>
    (Nat.blt cm.b0 4 && (Nat.blt cm.b1 4 && (Nat.blt cm.b2 4 && Nat.blt cm.b3 4))) &&
    allBelow r (fun i =>
      Nat.blt (cm.get i) r &&
      allBelow r (fun j => Nat.beq i j || !Nat.beq (cm.get i) (cm.get j))) &&
    ((List.finRange r).all fun i =>
      if hlt : cm.get i.val < r then Nat.beq (t ⟨cm.get i.val, hlt⟩) (t i) else false) &&
    (cols.any fun inv => decide (Quad.comp cm inv = idQuad) && decide (Quad.comp inv cm = idQuad))) &&
  (cols.all fun cm₁ => cols.all fun cm₂ => cols.any fun prod => decide (prod = Quad.comp cm₁ cm₂))

def checkCertMeta {r k : ℕ} (n : ℕ) (t degCap : Fin r → ℕ)
    (subBounds : Fin k → (Fin r → ℕ) × ℕ) (cert : FourVertexCertData) : Bool :=
  Nat.ble (n - 1) (∑ col : Fin r, degCap col) &&
  checkColGroupValid t cert.cols &&
  (cert.reps.all (checkRawPatValid r)) &&
  allBelow cert.reps.length (fun idx =>
    match cert.reps[idx]? with
    | none => false
    | some rep => decide (cert.repsTree.get idx = rep)) &&
  allBelow cert.cols.length (fun idx =>
    match cert.cols[idx]? with
    | none => false
    | some cm => decide (cert.colsTree.get idx = cm)) &&
  allBelow r (fun a => allBelow r (fun b => allBelow r (fun d =>
    (((cert.caps.get a).get b).get d).all fun item =>
      if hlt : item.subIdx < k then
        let pair := subBounds ⟨item.subIdx, hlt⟩
        checkCapItemValid t pair.1 pair.2 a b d item
      else false)))

private theorem sum_list_map_eq_finset {α : Type*} [DecidableEq α] {L : List α}
    (hnodup : L.Nodup) (g : α → ℤ) :
    (L.map g).sum = ∑ x ∈ L.toFinset, g x := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hnot, htl⟩
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hnot), ih htl]

private theorem sum_allRawVps_eq_fin (g : RawPat → ℤ) :
    (allRawVps.map g).sum = ∑ k : Fin 24, g (rawVpAt k) := by
  unfold allRawVps
  rw [List.map_map]
  have hnodup : (List.finRange 24).Nodup := List.nodup_finRange 24
  rw [sum_list_map_eq_finset hnodup]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp

private theorem sum_finset_list_le_zero {α β : Type*} (U : Finset α) (L : List β)
    (g : β → α → ℤ) (h : ∀ item ∈ L, ∑ x ∈ U, g item x ≤ 0) :
    ∑ x ∈ U, (L.map (fun item => g item x)).sum ≤ 0 := by
  induction L with
  | nil => simp
  | cons item rest ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    have h₁ := h item List.mem_cons_self
    have h₂ := ih (fun it hm => h it (List.mem_cons_of_mem _ hm))
    linarith

private theorem sum_finset_list_nonneg {α β : Type*} (U : Finset α) (L : List β)
    (g : β → α → ℤ) (h : ∀ item ∈ L, 0 ≤ ∑ x ∈ U, g item x) :
    0 ≤ ∑ x ∈ U, (L.map (fun item => g item x)).sum := by
  induction L with
  | nil => simp
  | cons item rest ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    have h₁ := h item List.mem_cons_self
    have h₂ := ih (fun it hm => h it (List.mem_cons_of_mem _ hm))
    linarith

/-- **Master Four-Vertex Certificate Soundness Theorem (`r = 3` or `r = 4`)**:
Whenever all four boolean certificate checks (`checkCertMeta`, `checkProfilesQuad`,
`checkOrbitsFast`, and `checkAllPatsQuad`) evaluate to `true` by pure kernel `decide`,
`RamseyUpperBound t n` follows from the degree-cap and sub-bound hypotheses. -/
theorem ramseyUpperBound_of_fourVertexCert {r k : ℕ} (hr : r = 3 ∨ r = 4)
    {n : ℕ} (hn : 4 ≤ n) {t degCap : Fin r → ℕ}
    (hDegCap : ∀ col : Fin r, RamseyUpperBound (decrementAt t col) (degCap col + 1))
    {subBounds : Fin k → (Fin r → ℕ) × ℕ}
    (hSub : ∀ j : Fin k, RamseyUpperBound (subBounds j).1 (subBounds j).2)
    (cert : FourVertexCertData)
    (c0 c1 c2 c3 : ℕ)
    (hDegQuad : r = 3 ∧ (∃ h3 : r = 3,
        c0 = degCap (h3 ▸ 0) ∧ c1 = degCap (h3 ▸ 1) ∧ c2 = degCap (h3 ▸ 2) ∧ c3 = 0) ∨
      r = 4 ∧ (∃ h4 : r = 4,
        c0 = degCap (h4 ▸ 0) ∧ c1 = degCap (h4 ▸ 1) ∧ c2 = degCap (h4 ▸ 2) ∧ c3 = degCap (h4 ▸ 3)))
    (hMeta : checkCertMeta n t degCap subBounds cert = true)
    (hProf : checkProfilesQuad cert.sPos cert.sNeg c0 c1 c2 c3
      (c0 + c1 + c2 + c3 - (n - 1)) = true)
    (hOrb : checkOrbitsFast (n - 3) cert.sPos cert.sNeg cert.caps cert.sqs
      cert.cols allRawVps cert.reps = true)
    (hWit : checkAllPatsQuad t cert.reps.length cert.cols.length
      cert.repsTree cert.colsTree allRawVpsTree cert.witGrid = true) :
    RamseyUpperBound t n := by
  have hr_le : r ≤ 4 := by rcases hr with rfl | rfl <;> omega
  unfold checkCertMeta at hMeta
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, allBelow_iff] at hMeta
  rcases hMeta with ⟨⟨⟨⟨⟨hDeficitLe, hColGrp⟩, hRepsValid⟩, hRepsTree⟩, hColsTree⟩, hCapsValid⟩
  unfold checkColGroupValid at hColGrp
  simp only [Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, List.mem_finRange, allBelow_iff, Nat.blt_eq, decide_eq_true_eq] at hColGrp
  rcases hColGrp with ⟨⟨hColsNodupB, hColsProps⟩, hColsClosed⟩
  have hColsNodup : cert.cols.Nodup := checkNoDupQuads_nodup hColsNodupB
  -- Step 1: Global upper bound `≤ 0` on ANY `t`-avoiding coloring `c'` of `K_n`
  have hGlobalLeZero : ∀ c' : Fin n → Fin n → Fin r, IsAvoidingColoring c' t →
      ∑ v ∈ orderedFourTuples n, rawScoreInt (n - 3) cert (inducedFourPattern c' v).toRawPat ≤ 0 := by
    intro c' havoid'
    rw [sum_orderedFourTuples_eq]
    have hDecompPt : ∀ (x₀ x₁ x₂ x₃ : Fin n),
        rawScoreInt (n - 3) cert (inducedFourPattern c' ![x₀, x₁, x₂, x₃]).toRawPat =
          ((((cert.sPos.get (c' x₀ x₁).val).get (c' x₀ x₂).val).get (c' x₀ x₃).val : ℤ) -
           (((cert.sNeg.get (c' x₀ x₁).val).get (c' x₀ x₂).val).get (c' x₀ x₃).val : ℤ)) +
          ((((cert.caps.get (c' x₀ x₁).val).get (c' x₀ x₂).val).get (c' x₁ x₂).val).map
            (capItemIntEval (n - 3) (c' x₀ x₃).val (c' x₁ x₃).val (c' x₂ x₃).val)).sum -
          ((cert.sqs.get (c' x₀ x₁).val).map
            (sqItemIntEval (n - 3) (c' x₀ x₂).val (c' x₀ x₃).val (c' x₁ x₂).val (c' x₁ x₃).val)).sum := by
      intro x₀ x₁ x₂ x₃
      exact rawScoreInt_decomp (n - 3) cert (inducedFourPattern c' ![x₀, x₁, x₂, x₃]).toRawPat
    simp_rw [hDecompPt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    -- 1a. Star sum ≤ 0
    have hStarLe :
        ∑ x₀ : Fin n, ∑ x₁ ∈ Finset.univ.erase x₀, ∑ x₂ ∈ (Finset.univ.erase x₀).erase x₁,
          ∑ x₃ ∈ ((Finset.univ.erase x₀).erase x₁).erase x₂,
            ((((cert.sPos.get (c' x₀ x₁).val).get (c' x₀ x₂).val).get (c' x₀ x₃).val : ℤ) -
             (((cert.sNeg.get (c' x₀ x₁).val).get (c' x₀ x₂).val).get (c' x₀ x₃).val : ℤ)) ≤ 0 := by
      refine Finset.sum_nonpos fun x₀ _ => ?_
      let wStar : Fin r → Fin r → Fin r → ℤ := fun i j l =>
        (((cert.sPos.get i.val).get j.val).get l.val : ℤ) -
        (((cert.sNeg.get i.val).get j.val).get l.val : ℤ)
      rw [show (∑ x₁ ∈ Finset.univ.erase x₀, ∑ x₂ ∈ (Finset.univ.erase x₀).erase x₁,
          ∑ x₃ ∈ ((Finset.univ.erase x₀).erase x₁).erase x₂,
            ((((cert.sPos.get (c' x₀ x₁).val).get (c' x₀ x₂).val).get (c' x₀ x₃).val : ℤ) -
             (((cert.sNeg.get (c' x₀ x₁).val).get (c' x₀ x₂).val).get (c' x₀ x₃).val : ℤ))) =
          ∑ x₁ ∈ Finset.univ.erase x₀, ∑ x₂ ∈ (Finset.univ.erase x₀).erase x₁,
          ∑ x₃ ∈ ((Finset.univ.erase x₀).erase x₁).erase x₂,
            wStar (c' x₀ x₁) (c' x₀ x₂) (c' x₀ x₃) from rfl,
        sum_star_at_vertex c' wStar x₀]
      have hsplit_w : ∑ i : Fin r, ∑ j : Fin r, ∑ l : Fin r,
          wStar i j l * (tripleColorMult (colorDegree c' x₀) i j l : ℤ) =
          ((∑ i : Fin r, ∑ j : Fin r, ∑ l : Fin r,
              (((cert.sPos.get i.val).get j.val).get l.val) *
                tripleColorMult (colorDegree c' x₀) i j l : ℕ) : ℤ) -
          ((∑ i : Fin r, ∑ j : Fin r, ∑ l : Fin r,
              (((cert.sNeg.get i.val).get j.val).get l.val) *
                tripleColorMult (colorDegree c' x₀) i j l : ℕ) : ℤ) := by
        simp only [wStar, sub_mul, Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_mul]
      rw [hsplit_w]
      have hdeg_le : ∀ col : Fin r, colorDegree c' x₀ col ≤ degCap col := by
        intro col
        have hlt := colorDegree_lt_of_avoiding havoid' x₀ col (hDegCap col)
        omega
      have hdeg_sum : ∑ col : Fin r, colorDegree c' x₀ col = n - 1 := sum_colorDegree c' x₀
      rcases hDegQuad with ⟨_, ⟨h3, hc0, hc1, hc2, hc3⟩⟩ | ⟨_, ⟨h4, hc0, hc1, hc2, hc3⟩⟩
      · subst h3
        subst hc0 hc1 hc2 hc3
        rw [sum_tripleColorMult_three cert.sPos, sum_tripleColorMult_three cert.sNeg]
        rw [sum_fin_three] at hdeg_sum hDeficitLe
        have hle_eval : evalFlatQuad cert.sPos (colorDegree c' x₀ 0) (colorDegree c' x₀ 1)
            (colorDegree c' x₀ 2) 0 ≤
          evalFlatQuad cert.sNeg (colorDegree c' x₀ 0) (colorDegree c' x₀ 1)
            (colorDegree c' x₀ 2) 0 := by
          exact checkProfilesQuad_sound (by omega) hProf
            (hdeg_le 0) (hdeg_le 1) (hdeg_le 2) (le_refl 0) (by omega)
        have hcast : (evalFlatQuad cert.sPos (colorDegree c' x₀ 0) (colorDegree c' x₀ 1)
            (colorDegree c' x₀ 2) 0 : ℤ) ≤
          (evalFlatQuad cert.sNeg (colorDegree c' x₀ 0) (colorDegree c' x₀ 1)
            (colorDegree c' x₀ 2) 0 : ℤ) := Nat.cast_le.mpr hle_eval
        linarith
      · subst h4
        subst hc0 hc1 hc2 hc3
        rw [sum_tripleColorMult_four cert.sPos, sum_tripleColorMult_four cert.sNeg]
        rw [sum_fin_four] at hdeg_sum hDeficitLe
        have hle_eval : evalFlatQuad cert.sPos (colorDegree c' x₀ 0) (colorDegree c' x₀ 1)
            (colorDegree c' x₀ 2) (colorDegree c' x₀ 3) ≤
          evalFlatQuad cert.sNeg (colorDegree c' x₀ 0) (colorDegree c' x₀ 1)
            (colorDegree c' x₀ 2) (colorDegree c' x₀ 3) := by
          exact checkProfilesQuad_sound (by omega) hProf
            (hdeg_le 0) (hdeg_le 1) (hdeg_le 2) (hdeg_le 3) (by omega)
        have hcast : (evalFlatQuad cert.sPos (colorDegree c' x₀ 0) (colorDegree c' x₀ 1)
            (colorDegree c' x₀ 2) (colorDegree c' x₀ 3) : ℤ) ≤
          (evalFlatQuad cert.sNeg (colorDegree c' x₀ 0) (colorDegree c' x₀ 1)
            (colorDegree c' x₀ 2) (colorDegree c' x₀ 3) : ℤ) := Nat.cast_le.mpr hle_eval
        linarith
    -- 1b. Cap sum ≤ 0
    have hCapLe :
        ∑ x₀ : Fin n, ∑ x₁ ∈ Finset.univ.erase x₀, ∑ x₂ ∈ (Finset.univ.erase x₀).erase x₁,
          ∑ x₃ ∈ ((Finset.univ.erase x₀).erase x₁).erase x₂,
            ((((cert.caps.get (c' x₀ x₁).val).get (c' x₀ x₂).val).get (c' x₁ x₂).val).map
              (capItemIntEval (n - 3) (c' x₀ x₃).val (c' x₁ x₃).val (c' x₂ x₃).val)).sum ≤ 0 := by
      refine Finset.sum_nonpos fun x₀ _ => Finset.sum_nonpos fun x₁ hx₁ =>
        Finset.sum_nonpos fun x₂ hx₂ => ?_
      have hx₁₀ : x₁ ≠ x₀ := (Finset.mem_erase.mp hx₁).1
      have hm₂ := Finset.mem_erase.mp hx₂
      have hx₂₁ : x₂ ≠ x₁ := hm₂.1
      have hx₂₀ : x₂ ≠ x₀ := (Finset.mem_erase.mp hm₂.2).1
      refine sum_finset_list_le_zero _ _
        (fun item x₃ => capItemIntEval (n - 3) (c' x₀ x₃).val (c' x₁ x₃).val (c' x₂ x₃).val item) ?_
      intro item hitem
      have hv := hCapsValid (c' x₀ x₁).val (c' x₀ x₁).isLt (c' x₀ x₂).val (c' x₀ x₂).isLt
        (c' x₁ x₂).val (c' x₁ x₂).isLt item hitem
      by_cases hlt : item.subIdx < k
      · simp only [hlt, ↓reduceDIte] at hv
        exact sum_capItem_at_root_le_zero (by omega) havoid' (hSub ⟨item.subIdx, hlt⟩)
          hx₁₀ hx₂₁ hx₂₀ hv
      · simp only [hlt, ↓reduceDIte] at hv
        exact Bool.noConfusion hv
    -- 1c. Square sum ≥ 0
    have hSqGe :
        0 ≤ ∑ x₀ : Fin n, ∑ x₁ ∈ Finset.univ.erase x₀, ∑ x₂ ∈ (Finset.univ.erase x₀).erase x₁,
          ∑ x₃ ∈ ((Finset.univ.erase x₀).erase x₁).erase x₂,
            ((cert.sqs.get (c' x₀ x₁).val).map
              (sqItemIntEval (n - 3) (c' x₀ x₂).val (c' x₀ x₃).val (c' x₁ x₂).val (c' x₁ x₃).val)).sum := by
      refine Finset.sum_nonneg fun x₀ _ => Finset.sum_nonneg fun x₁ hx₁ => ?_
      have hx₁₀ : x₁ ≠ x₀ := (Finset.mem_erase.mp hx₁).1
      let U₂ := (Finset.univ.erase x₀).erase x₁
      have hswap : ∑ x₂ ∈ U₂, ∑ x₃ ∈ U₂.erase x₂,
          ((cert.sqs.get (c' x₀ x₁).val).map
            (sqItemIntEval (n - 3) (c' x₀ x₂).val (c' x₀ x₃).val (c' x₁ x₂).val (c' x₁ x₃).val)).sum =
          ∑ x₂ ∈ U₂, ((cert.sqs.get (c' x₀ x₁).val).map (fun item =>
            ∑ x₃ ∈ U₂.erase x₂,
              sqItemIntEval (n - 3) (c' x₀ x₂).val (c' x₀ x₃).val (c' x₁ x₂).val (c' x₁ x₃).val item)).sum := by
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        induction (cert.sqs.get (c' x₀ x₁).val) with
        | nil => simp
        | cons it rest ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      rw [hswap]
      refine sum_finset_list_nonneg U₂ (cert.sqs.get (c' x₀ x₁).val)
        (fun item x₂ => ∑ x₃ ∈ U₂.erase x₂,
          sqItemIntEval (n - 3) (c' x₀ x₂).val (c' x₀ x₃).val (c' x₁ x₂).val (c' x₁ x₃).val item) ?_
      intro item _
      exact sum_square_at_root_edge_nonneg (by omega) hx₁₀ item.weight
        (fun u => ((item.vec.get (c' x₀ u).val).get (c' x₁ u).val).toInt)
    linarith
  -- Step 2: Lift every `cm ∈ cert.cols` to an injective `t`-preserving color map `τ : Fin r → Fin r`
  have liftColMap : ∀ cm ∈ cert.cols, ∃ τ : Fin r → Fin r,
      Function.Bijective τ ∧ (∀ i : Fin r, t (τ i) = t i) ∧
      (∀ i : Fin r, cm.get i.val = (τ i).val) := by
    intro cm hcm
    have hp := hColsProps cm hcm
    rcases hp with ⟨⟨⟨_, hMapR⟩, hFixT⟩, _⟩
    let τ : Fin r → Fin r := fun i => ⟨cm.get i.val, (hMapR i.val i.isLt).1⟩
    have hinj : Function.Injective τ := by
      intro i j hij
      by_contra hne
      have hne_val : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
      have h₂ := (hMapR i.val i.isLt).2 j.val j.isLt
      have hij_eq : cm.get i.val = cm.get j.val := congrArg Fin.val hij
      rw [nat_beq_false_of_ne hne_val, hij_eq] at h₂
      simp at h₂
    have hbij : Function.Bijective τ :=
      (Fintype.bijective_iff_injective_and_card τ).mpr ⟨hinj, rfl⟩
    have hfix : ∀ i : Fin r, t (τ i) = t i := by
      intro i
      have ht := hFixT i trivial
      have hlt : cm.get i.val < r := (hMapR i.val i.isLt).1
      simp only [hlt, ↓reduceDIte] at ht
      exact Nat.beq_eq.mp ht
    exact ⟨τ, hbij, hfix, fun _ => rfl⟩
  -- Step 3: Prove invariance of `symScoreList` under `((rep.relabel τ₀).permute σ₀)`
  let ePerm : Fin 24 ≃ Equiv.Perm (Fin 4) := Equiv.ofBijective permFourAt permFourAt_bijective
  have hSymScoreEq : ∀ (rep : FourPattern r) (cm₀ : Quad ℕ) (_ : cm₀ ∈ cert.cols) (k₀ : Fin 24),
      symScoreList (n - 3) cert (applyPermAndCol cm₀ (rawVpAt k₀) rep.toRawPat) =
        symScoreList (n - 3) cert rep.toRawPat := by
    intro rep cm₀ hcm₀ k₀
    obtain ⟨τ₀, _, _, hτ₀_get⟩ := liftColMap cm₀ hcm₀
    rw [applyPermAndCol_toRawPat τ₀ cm₀ hτ₀_get k₀ rep]
    unfold symScoreList
    rw [sum_list_map_eq_finset hColsNodup, sum_list_map_eq_finset hColsNodup]
    simp_rw [sum_allRawVps_eq_fin]
    -- For each cm ∈ cert.cols, rewrite inner sum over Fin 24 to match `Quad.comp cm cm₀`
    have hInnerEq : ∀ cm ∈ cert.cols.toFinset,
        ∑ k : Fin 24, rawScoreInt (n - 3) cert
            (applyPermAndCol cm (rawVpAt k) ((rep.relabel τ₀).permute (permFourAt k₀)).toRawPat) =
          ∑ k : Fin 24, rawScoreInt (n - 3) cert
            (applyPermAndCol (Quad.comp cm cm₀) (rawVpAt k) rep.toRawPat) := by
      intro cm hcmF
      have hcm : cm ∈ cert.cols := List.mem_toFinset.mp hcmF
      obtain ⟨τ, _, _, hτ_get⟩ := liftColMap cm hcm
      have hCompGet : ∀ c : Fin r, (Quad.comp cm cm₀).get c.val = ((τ ∘ τ₀) c).val := by
        intro c
        rw [Quad.get_comp cm cm₀ (lt_of_lt_of_le c.isLt hr_le), hτ₀_get c, hτ_get (τ₀ c)]
        rfl
      have hLhs : ∀ k : Fin 24,
          applyPermAndCol cm (rawVpAt k) ((rep.relabel τ₀).permute (permFourAt k₀)).toRawPat =
            ((rep.relabel (τ ∘ τ₀)).permute ⇑(permFourAt k₀ * permFourAt k)).toRawPat := by
        intro k
        rw [applyPermAndCol_toRawPat τ cm hτ_get k ((rep.relabel τ₀).permute (permFourAt k₀)),
          ← FourPattern.permute_relabel (permFourAt k₀) τ (rep.relabel τ₀),
          FourPattern.relabel_relabel τ τ₀ rep,
          FourPattern.permute_permute (permFourAt k₀) (permFourAt k) (rep.relabel (τ ∘ τ₀))]
      have hRhs : ∀ k : Fin 24,
          applyPermAndCol (Quad.comp cm cm₀) (rawVpAt k) rep.toRawPat =
            ((rep.relabel (τ ∘ τ₀)).permute ⇑(permFourAt k)).toRawPat := by
        intro k
        exact applyPermAndCol_toRawPat (τ ∘ τ₀) (Quad.comp cm cm₀) hCompGet k rep
      simp_rw [hLhs, hRhs]
      refine Finset.sum_bij (fun k _ => ePerm.symm (permFourAt k₀ * permFourAt k))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ hab
        have hmul : permFourAt k₀ * permFourAt a = permFourAt k₀ * permFourAt b := by
          simpa using congrArg ePerm hab
        exact permFourAt_injective (mul_left_cancel hmul)
      · intro b _
        let a := ePerm.symm ((permFourAt k₀)⁻¹ * permFourAt b)
        refine ⟨a, Finset.mem_univ a, ?_⟩
        apply ePerm.injective
        rw [ePerm.apply_symm_apply]
        have ha : permFourAt a = (permFourAt k₀)⁻¹ * permFourAt b :=
          ePerm.apply_symm_apply _
        have heB : ePerm b = permFourAt b := rfl
        rw [heB, ha, mul_inv_cancel_left]
      · intro k _
        have hk : permFourAt (ePerm.symm (permFourAt k₀ * permFourAt k)) =
            permFourAt k₀ * permFourAt k := ePerm.apply_symm_apply _
        rw [hk]
    rw [Finset.sum_congr rfl hInnerEq]
    -- Outer bijection cm ↦ Quad.comp cm cm₀ on cert.cols.toFinset
    have hcm₀_props := hColsProps cm₀ hcm₀
    obtain ⟨inv₀, hinv₀_mem, hcm₀_inv, hinv_cm₀⟩ := hcm₀_props.2
    have hinv₀_bnd : inv₀.boundedFour := (hColsProps inv₀ hinv₀_mem).1.1.1
    have hcm₀_bnd : cm₀.boundedFour := hcm₀_props.1.1.1
    refine Finset.sum_bij (fun cm _ => Quad.comp cm cm₀) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro cm hcmF
      obtain ⟨prod, hprod_mem, hprod_eq⟩ := hColsClosed cm (List.mem_toFinset.mp hcmF) cm₀ hcm₀
      rw [← hprod_eq]
      exact List.mem_toFinset.mpr hprod_mem
    · intro a _ b _ hab
      have h1 : Quad.comp (Quad.comp a cm₀) inv₀ = Quad.comp (Quad.comp b cm₀) inv₀ :=
        congrArg (fun q => Quad.comp q inv₀) hab
      rw [Quad.comp_assoc a cm₀ inv₀ hinv₀_bnd, Quad.comp_assoc b cm₀ inv₀ hinv₀_bnd,
        hcm₀_inv, Quad.comp_id_right, Quad.comp_id_right] at h1
      exact h1
    · intro w hwF
      obtain ⟨pre, hpre_mem, hpre_eq⟩ := hColsClosed w (List.mem_toFinset.mp hwF) inv₀ hinv₀_mem
      refine ⟨pre, List.mem_toFinset.mpr hpre_mem, ?_⟩
      rw [hpre_eq, Quad.comp_assoc w inv₀ cm₀ hcm₀_bnd, hinv_cm₀, Quad.comp_id_right]
  -- Step 4: Derive the contradiction on any avoiding coloring `c`!
  refine ramseyUpperBound_of_not_avoiding fun c havoid => ?_
  have hOrbPos := checkOrbitsFast_sound hOrb
  -- 4a. Strictly positive sum over orderedFourTuples n
  have hPtPos : ∀ v ∈ orderedFourTuples n,
      0 < symScoreList (n - 3) cert (inducedFourPattern c v).toRawPat := by
    intro v hv
    have hinj : Function.Injective v := (Finset.mem_filter.mp hv).2
    have hforb := patternHasForbiddenClique_eq_false_of_avoiding havoid hinj
    obtain ⟨ri, hri, ci, hci, vi, hvi, heq⟩ := checkAllPatsQuad_sound hr_le hWit hforb
    let repRaw := cert.reps[ri]'hri
    have hrep_mem : repRaw ∈ cert.reps := List.getElem_mem hri
    have hrep_tree : cert.repsTree.get ri = repRaw := by
      have ht := hRepsTree ri hri
      simp only [List.getElem?_eq_getElem hri, decide_eq_true_eq] at ht
      exact ht
    let cm₀ := cert.cols[ci]'hci
    have hcm₀_mem : cm₀ ∈ cert.cols := List.getElem_mem hci
    have hcm₀_tree : cert.colsTree.get ci = cm₀ := by
      have ht := hColsTree ci hci
      simp only [List.getElem?_eq_getElem hci, decide_eq_true_eq] at ht
      exact ht
    let k₀ : Fin 24 := ⟨vi, hvi⟩
    have hvp_tree : allRawVpsTree.get vi = rawVpAt k₀ := allRawVpsTree_get k₀
    rw [hrep_tree, hcm₀_tree, hvp_tree] at heq
    let repFin := rawPatToFourPattern repRaw (hRepsValid repRaw hrep_mem)
    have hrep_to : repFin.toRawPat = repRaw :=
      rawPatToFourPattern_toRawPat repRaw (hRepsValid repRaw hrep_mem)
    rw [← heq, ← hrep_to, hSymScoreEq repFin cm₀ hcm₀_mem k₀, hrep_to]
    exact hOrbPos repRaw hrep_mem
  have hTotalPos : 0 < ∑ v ∈ orderedFourTuples n,
      symScoreList (n - 3) cert (inducedFourPattern c v).toRawPat :=
    Finset.sum_pos hPtPos (orderedFourTuples_nonempty hn)
  -- 4b. Nonpositive sum over orderedFourTuples n by swapping sums with color/vertex symmetries
  have hTotalLe : ∑ v ∈ orderedFourTuples n,
      symScoreList (n - 3) cert (inducedFourPattern c v).toRawPat ≤ 0 := by
    have hRewritePt : ∀ v ∈ orderedFourTuples n,
        symScoreList (n - 3) cert (inducedFourPattern c v).toRawPat =
          ∑ cm ∈ cert.cols.toFinset, ∑ k : Fin 24,
            rawScoreInt (n - 3) cert
              (applyPermAndCol cm (rawVpAt k) (inducedFourPattern c v).toRawPat) := by
      intro v _
      unfold symScoreList
      rw [sum_list_map_eq_finset hColsNodup]
      refine Finset.sum_congr rfl fun cm _ => sum_allRawVps_eq_fin _
    rw [Finset.sum_congr rfl hRewritePt, Finset.sum_comm]
    refine Finset.sum_nonpos fun cm hcmF => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_nonpos fun k _ => ?_
    obtain ⟨τ, hτ_bij, hτ_fix, hτ_get⟩ := liftColMap cm (List.mem_toFinset.mp hcmF)
    let cτ : Fin n → Fin n → Fin r := fun x y => τ (c x y)
    have havoidτ : IsAvoidingColoring cτ t := by
      refine ⟨fun x y => by simp [cτ, havoid.1 x y], fun col ⟨S, hScard, hSmono⟩ => ?_⟩
      obtain ⟨col₀, rfl⟩ := hτ_bij.2 col
      refine havoid.2 col₀ ⟨S, ?_, ?_⟩
      · rw [hScard, hτ_fix col₀]
      · intro x hx y hy hxy
        exact hτ_bij.1 (hSmono x hx y hy hxy)
    have hPointwise : ∀ v ∈ orderedFourTuples n,
        rawScoreInt (n - 3) cert
            (applyPermAndCol cm (rawVpAt k) (inducedFourPattern c v).toRawPat) =
          rawScoreInt (n - 3) cert
            (inducedFourPattern cτ (v ∘ permFourAt k)).toRawPat := by
      intro v _
      rw [applyPermAndCol_toRawPat τ cm hτ_get k (inducedFourPattern c v),
        ← inducedFourPattern_relabel c τ v,
        ← inducedFourPattern_comp_perm havoidτ.1 v (permFourAt k)]
    rw [Finset.sum_congr rfl hPointwise,
      sum_orderedFourTuples_perm (fun w => rawScoreInt (n - 3) cert (inducedFourPattern cτ w).toRawPat)
        (permFourAt k)]
    exact hGlobalLeZero cτ havoidτ
  linarith

/-! ## Fast Kernel-Checked Proof Helpers -/

/-- Construct a `Quad` from its four entries `0, 1, 2, 3`. -/
def Quad.ofFn {α : Type} (f : ℕ → α) : Quad α :=
  ⟨f 0, f 1, f 2, f 3⟩

private theorem Quad.get_ofFn_eq {α : Type} (f : ℕ → α) (i : ℕ)
    (hclamp : ∀ n ≥ 3, f n = f 3) : (Quad.ofFn f).get i = f i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => exact (hclamp (n + 3) (by omega)).symm

private theorem Quad.get_ge_three {α : Type} (q : Quad α) {i : ℕ} (hi : 3 ≤ i) :
    q.get i = q.get 3 := by
  match i with
  | 0 | 1 | 2 => omega
  | _ + 3 => rfl

/-! ### Fast Metadata Proof Helpers -/

private def splitParityList {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest =>
    let p := splitParityList rest
    (a :: p.1, b :: p.2)

private theorem buildBinLookupAux_splitParity_eq {α : Type} (xs : List α) :
    buildBinLookupAux.splitParity xs = splitParityList xs := by
  match xs with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    unfold buildBinLookupAux.splitParity splitParityList
    rw [buildBinLookupAux_splitParity_eq rest]

private theorem splitParityList_length {α : Type} (xs : List α) :
    (splitParityList xs).1.length = (xs.length + 1) / 2 ∧
      (splitParityList xs).2.length = xs.length / 2 := by
  match xs with
  | [] => simp [splitParityList]
  | [a] => simp [splitParityList]
  | a :: b :: rest =>
    have ih := splitParityList_length rest
    simp only [splitParityList, List.length_cons]
    omega

private theorem splitParityList_getElem? {α : Type} (xs : List α) (k : ℕ) :
    (splitParityList xs).1[k]? = xs[2 * k]? ∧
      (splitParityList xs).2[k]? = xs[2 * k + 1]? := by
  match xs with
  | [] => simp [splitParityList]
  | [a] =>
    cases k with
    | zero => simp [splitParityList]
    | succ k' => simp [splitParityList]
  | a :: b :: rest =>
    cases k with
    | zero => simp [splitParityList]
    | succ k' =>
      have ih := splitParityList_getElem? rest k'
      simp only [splitParityList, List.getElem?_cons_succ]
      rw [show 2 * (k' + 1) = 2 * k' + 2 by omega]
      simpa only [show 2 * k' + 2 + 1 = (2 * k' + 1) + 2 by omega, List.getElem?_cons_succ] using ih

private theorem buildBinLookupAux_getElem? {α : Type} (dflt : α) (fuel : ℕ) (xs : List α)
    (hfuel : xs.length ≤ 2 ^ fuel) (idx : ℕ) (hidx : idx < xs.length) :
    (buildBinLookupAux dflt fuel xs).get idx = xs[idx]'hidx := by
  induction fuel generalizing xs idx with
  | zero =>
    match xs with
    | [] => simp at hidx
    | [a] =>
      have h0 : idx = 0 := by simp at hidx; omega
      subst h0; rfl
    | _ :: _ :: _ => simp at hfuel
  | succ f ih =>
    match xs with
    | [] => simp at hidx
    | [a] =>
      have h0 : idx = 0 := by simp at hidx; omega
      subst h0; rfl
    | a :: b :: rest =>
      unfold buildBinLookupAux
      rw [buildBinLookupAux_splitParity_eq]
      dsimp only
      unfold BinLookup.get
      have hlen := splitParityList_length (a :: b :: rest)
      have hget := splitParityList_getElem? (a :: b :: rest) (idx / 2)
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      by_cases hmod : idx % 2 = 0
      · have hbeq : Nat.beq (Nat.mod idx 2) 0 = true := Nat.beq_eq.mpr hmod
        simp only [hbeq, ↓reduceIte]
        have hlt1 : idx / 2 < (splitParityList (a :: b :: rest)).1.length := by omega
        have hrec := ih (splitParityList (a :: b :: rest)).1 (by omega) (idx / 2) hlt1
        change (buildBinLookupAux dflt f (splitParityList (a :: b :: rest)).1).get (idx / 2) = _
        rw [hrec]
        have heq := hget.1
        rw [List.getElem?_eq_getElem hlt1, show 2 * (idx / 2) = idx by omega,
          List.getElem?_eq_getElem hidx] at heq
        exact Option.some.inj heq
      · have hbeq : Nat.beq (Nat.mod idx 2) 0 = false := nat_beq_false_of_ne hmod
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hlt2 : idx / 2 < (splitParityList (a :: b :: rest)).2.length := by omega
        have hrec := ih (splitParityList (a :: b :: rest)).2 (by omega) (idx / 2) hlt2
        change (buildBinLookupAux dflt f (splitParityList (a :: b :: rest)).2).get (idx / 2) = _
        rw [hrec]
        have heq := hget.2
        rw [List.getElem?_eq_getElem hlt2, show 2 * (idx / 2) + 1 = idx by omega,
          List.getElem?_eq_getElem hidx] at heq
        exact Option.some.inj heq

/-- Linear-time check that `tree.get (off + i) = xs[i]` for every `i < xs.length`. -/
def checkTreeRange {α : Type} [DecidableEq α] (tree : BinLookup α) : ℕ → List α → Bool
  | _, [] => true
  | off, x :: xs => decide (tree.get off = x) && checkTreeRange tree (off + 1) xs

theorem checkTreeRange_append {α : Type} [DecidableEq α] (tree : BinLookup α)
    (off : ℕ) (xs ys : List α)
    (hx : checkTreeRange tree off xs = true)
    (hy : checkTreeRange tree (off + xs.length) ys = true) :
    checkTreeRange tree off (xs ++ ys) = true := by
  induction xs generalizing off with
  | nil => simpa using hy
  | cons x rest ih =>
    simp only [List.cons_append, checkTreeRange, Bool.and_eq_true] at hx ⊢
    refine ⟨hx.1, ih (off + 1) hx.2 ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using hy

private theorem checkTreeRange_sound {α : Type} [DecidableEq α] (tree : BinLookup α)
    (off : ℕ) (xs : List α) (h : checkTreeRange tree off xs = true) :
    ∀ idx (hidx : idx < xs.length), tree.get (off + idx) = xs[idx]'hidx := by
  induction xs generalizing off with
  | nil => intro _ hidx; simp at hidx
  | cons x rest ih =>
    simp only [checkTreeRange, Bool.and_eq_true, decide_eq_true_eq] at h
    intro idx hidx
    cases idx with
    | zero => simpa using h.1
    | succ k =>
      have hlt : k < rest.length := by simpa using hidx
      have hrec := ih (off + 1) h.2 k hlt
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrec

/-- Proves `checkCertMeta` using linear `checkTreeRange` verification for `cert.repsTree`. -/
theorem checkCertMeta_of_checkTreeRange {r k : ℕ} (n : ℕ) (t degCap : Fin r → ℕ)
    (subBounds : Fin k → (Fin r → ℕ) × ℕ) (cert : FourVertexCertData)
    (hDeg : Nat.ble (n - 1) (∑ col : Fin r, degCap col) = true)
    (hCols : checkColGroupValid t cert.cols = true)
    (hRepsValid : cert.reps.all (checkRawPatValid r) = true)
    (hRepsTree : checkTreeRange cert.repsTree 0 cert.reps = true)
    (hColsTree : checkTreeRange cert.colsTree 0 cert.cols = true)
    (hCaps : allBelow r (fun a => allBelow r (fun b => allBelow r (fun d =>
      (((cert.caps.get a).get b).get d).all fun item =>
        if hlt : item.subIdx < k then
          let pair := subBounds ⟨item.subIdx, hlt⟩
          checkCapItemValid t pair.1 pair.2 a b d item
        else false))) = true) :
    checkCertMeta n t degCap subBounds cert = true := by
  unfold checkCertMeta
  simp only [hDeg, hCols, hRepsValid, hCaps, Bool.true_and, Bool.and_true, Bool.and_eq_true]
  constructor
  · rw [allBelow_iff]
    intro idx hidx
    rw [List.getElem?_eq_getElem hidx]
    have heq := checkTreeRange_sound cert.repsTree 0 cert.reps hRepsTree idx hidx
    simpa using heq
  · rw [allBelow_iff]
    intro idx hidx
    rw [List.getElem?_eq_getElem hidx]
    have heq := checkTreeRange_sound cert.colsTree 0 cert.cols hColsTree idx hidx
    simpa using heq

/-- Proves `checkCertMeta` when `repsTree` and `colsTree` are built via `buildBinLookupAux`. -/
theorem checkCertMeta_of_buildBinLookup {r k : ℕ} (n : ℕ) (t degCap : Fin r → ℕ)
    (subBounds : Fin k → (Fin r → ℕ) × ℕ) (cert : FourVertexCertData)
    (dfltR : RawPat) (fuelR : ℕ) (dfltC : Quad ℕ) (fuelC : ℕ)
    (hDeg : Nat.ble (n - 1) (∑ col : Fin r, degCap col) = true)
    (hCols : checkColGroupValid t cert.cols = true)
    (hRepsValid : cert.reps.all (checkRawPatValid r) = true)
    (hRepsTreeEq : cert.repsTree = buildBinLookupAux dfltR fuelR cert.reps)
    (hRepsFuel : cert.reps.length ≤ 2 ^ fuelR)
    (hColsTreeEq : cert.colsTree = buildBinLookupAux dfltC fuelC cert.cols)
    (hColsFuel : cert.cols.length ≤ 2 ^ fuelC)
    (hCaps : allBelow r (fun a => allBelow r (fun b => allBelow r (fun d =>
      (((cert.caps.get a).get b).get d).all fun item =>
        if hlt : item.subIdx < k then
          let pair := subBounds ⟨item.subIdx, hlt⟩
          checkCapItemValid t pair.1 pair.2 a b d item
        else false))) = true) :
    checkCertMeta n t degCap subBounds cert = true := by
  unfold checkCertMeta
  simp only [hDeg, hCols, hRepsValid, hCaps, Bool.true_and, Bool.and_true, Bool.and_eq_true]
  constructor
  · rw [allBelow_iff]
    intro idx hidx
    rw [List.getElem?_eq_getElem hidx, hRepsTreeEq]
    exact decide_eq_true (buildBinLookupAux_getElem? dfltR fuelR cert.reps hRepsFuel idx hidx)
  · rw [allBelow_iff]
    intro idx hidx
    rw [List.getElem?_eq_getElem hidx, hColsTreeEq]
    exact decide_eq_true (buildBinLookupAux_getElem? dfltC fuelC cert.cols hColsFuel idx hidx)

/-! ### Fast Paired-Permutation Orbit Positivity Checker -/

/-- Sum of cap weights matching `(e2, e4, e5)` without multiplying by `n - 3` in the inner loop. -/
def sumCapsHit (e2 e4 e5 : ℕ) : List CapNat → ℕ
  | [] => 0
  | item :: rest =>
    let cur :=
      if optMatchNat item.req0 e2 && optMatchNat item.req1 e4 &&
         optMatchNat item.req2 e5 then item.weight else 0
    Nat.add cur (sumCapsHit e2 e4 e5 rest)

private theorem sumCapsPos_eq_mul_sumCapsHit (nMinus3 e2 e4 e5 : ℕ) (L : List CapNat) :
    sumCapsPos nMinus3 e2 e4 e5 L = sumCapsHit e2 e4 e5 L * nMinus3 := by
  induction L with
  | nil => simp [sumCapsPos, sumCapsHit]
  | cons item rest ih =>
    unfold sumCapsPos sumCapsHit
    dsimp only
    rw [Nat.add_eq, Nat.add_eq, ih]
    split_ifs <;> simp [Nat.mul_eq, Nat.add_mul]

/-- Diagonal square contribution `∑ w * f(e1, e3)^2` independent of `n - 3`. -/
def sumSqDiag (e1 e3 : ℕ) : List SqNat → ℕ
  | [] => 0
  | item :: rest =>
    let f1 := (item.vec.get e1).get e3
    Nat.add (Nat.mul item.weight (Nat.mul f1.mag f1.mag)) (sumSqDiag e1 e3 rest)

/-- Cross square contribution `(pos, neg)` independent of `n - 3`, skipping zero entries. -/
def sumSqCross (e1 e3 e2 e4 : ℕ) : List SqNat → ℕ × ℕ
  | [] => (0, 0)
  | item :: rest =>
    let acc := sumSqCross e1 e3 e2 e4 rest
    let f1 := (item.vec.get e1).get e3
    let f2 := (item.vec.get e2).get e4
    if Nat.beq f1.mag 0 || Nat.beq f2.mag 0 then acc
    else
      let term := Nat.mul item.weight (Nat.mul f1.mag f2.mag)
      if Bool.beq f1.isNeg f2.isNeg then (acc.1, Nat.add term acc.2)
      else (Nat.add term acc.1, acc.2)

private theorem sumSqsPos_eq_mul_sumSqCross (nMinus3 e1 e2 e3 e4 : ℕ) (L : List SqNat) :
    sumSqsPos nMinus3 e1 e2 e3 e4 L = (sumSqCross e1 e3 e2 e4 L).1 * nMinus3 := by
  induction L with
  | nil => simp [sumSqsPos, sumSqCross]
  | cons item rest ih =>
    unfold sumSqsPos sumSqCross
    dsimp only
    set f1 := (item.vec.get e1).get e3
    set f2 := (item.vec.get e2).get e4
    by_cases hz : (Nat.beq f1.mag 0 || Nat.beq f2.mag 0) = true
    · simp only [hz, ↓reduceIte]
      have hmul0 : f1.mag * f2.mag = 0 := by
        simp only [Bool.or_eq_true, Nat.beq_eq] at hz
        rcases hz with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [Nat.add_eq, ih]
      split_ifs <;> simp [Nat.mul_eq, hmul0]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_eq, ih]
      split_ifs
      · simp
      · simp [Nat.add_eq, Nat.mul_eq]; ring

private theorem sumSqsNeg_eq_diag_add_mul_sumSqCross (nMinus3 e1 e2 e3 e4 : ℕ) (L : List SqNat) :
    sumSqsNeg nMinus3 e1 e2 e3 e4 L =
      sumSqDiag e1 e3 L + (sumSqCross e1 e3 e2 e4 L).2 * nMinus3 := by
  induction L with
  | nil => simp [sumSqsNeg, sumSqDiag, sumSqCross]
  | cons item rest ih =>
    unfold sumSqsNeg sumSqDiag sumSqCross
    dsimp only
    set f1 := (item.vec.get e1).get e3
    set f2 := (item.vec.get e2).get e4
    by_cases hz : (Nat.beq f1.mag 0 || Nat.beq f2.mag 0) = true
    · simp only [hz, ↓reduceIte]
      have hmul0 : f1.mag * f2.mag = 0 := by
        simp only [Bool.or_eq_true, Nat.beq_eq] at hz
        rcases hz with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [Nat.add_eq, Nat.add_eq, Nat.add_eq, ih]
      split_ifs <;> simp [Nat.mul_eq, hmul0] <;> ring
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_eq, Nat.add_eq, Nat.add_eq, ih]
      split_ifs <;> simp [Nat.add_eq, Nat.mul_eq] <;> ring

private theorem sumSqCross_symm (e1 e3 e2 e4 : ℕ) (L : List SqNat) :
    sumSqCross e1 e3 e2 e4 L = sumSqCross e2 e4 e1 e3 L := by
  induction L with
  | nil => rfl
  | cons item rest ih =>
    unfold sumSqCross
    dsimp only
    rw [ih]
    set f1 := (item.vec.get e1).get e3
    set f2 := (item.vec.get e2).get e4
    have hor : (Nat.beq f1.mag 0 || Nat.beq f2.mag 0) = (Nat.beq f2.mag 0 || Nat.beq f1.mag 0) :=
      Bool.or_comm _ _
    have hbeq : Bool.beq f1.isNeg f2.isNeg = Bool.beq f2.isNeg f1.isNeg := by
      cases f1.isNeg <;> cases f2.isNeg <;> rfl
    have hmul : Nat.mul f1.mag f2.mag = Nat.mul f2.mag f1.mag := by
      simp [Nat.mul_eq, Nat.mul_comm]
    rw [hor, hbeq, hmul]

/-- Cancel common mass in a `(pos, neg)` pair of natural numbers while preserving `pos - neg`. -/
def cancelPair (a b : ℕ) : ℕ × ℕ :=
  if Nat.ble a b then (0, Nat.sub b a) else (Nat.sub a b, 0)

private theorem cancelPair_sub (a b : ℕ) :
    ((cancelPair a b).1 : ℤ) - ((cancelPair a b).2 : ℤ) = (a : ℤ) - (b : ℤ) := by
  unfold cancelPair
  cases h : Nat.ble a b
  · have hlt : b < a := by
      have hne : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; exact Bool.noConfusion h
      omega
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_eq, Nat.cast_zero, sub_zero]
    omega
  · have hle : a ≤ b := Nat.ble_eq.mp h
    simp only [↓reduceIte, Nat.sub_eq, Nat.cast_zero, zero_sub]
    omega

/-- Precomputed per-certificate tables factoring `n - 3` out of the orbit score loop. -/
structure OrbitEvalTables where
  starPair : Quad (Quad (Quad (ℕ × ℕ)))
  caps : Quad (Quad (Quad (List CapNat)))
  capSqNeg : Quad (Quad (Quad ℕ))
  sqCross : Quad (Quad (Quad (Quad (Quad (ℕ × ℕ)))))

def mkOrbitEvalTables (sPos sNeg : Quad (Quad (Quad ℕ)))
    (caps : Quad (Quad (Quad (List CapNat)))) (sqs : Quad (List SqNat)) : OrbitEvalTables :=
  { starPair := Quad.ofFn fun e0 => Quad.ofFn fun e1 => Quad.ofFn fun e2 =>
      cancelPair (Nat.add (((sPos.get e0).get e1).get e2) (((sPos.get e0).get e2).get e1))
                 (Nat.add (((sNeg.get e0).get e1).get e2) (((sNeg.get e0).get e2).get e1))
    caps := caps
    capSqNeg := Quad.ofFn fun e0 => Quad.ofFn fun e1 => Quad.ofFn fun e3 =>
      Nat.add (sumCapsNeg (((caps.get e0).get e1).get e3)) (sumSqDiag e1 e3 (sqs.get e0))
    sqCross := sqs.map fun L =>
      Quad.ofFn fun e1 => Quad.ofFn fun e3 => Quad.ofFn fun e2 => Quad.ofFn fun e4 =>
        let pn := sumSqCross e1 e3 e2 e4 L
        cancelPair pn.1 pn.2 }

structure OrbAcc where
  constPos : ℕ
  constNeg : ℕ
  linPos : ℕ
  linNeg : ℕ

private def OrbAcc.toInt (nMinus3 : ℕ) (a : OrbAcc) : ℤ :=
  ((a.constPos : ℤ) - (a.constNeg : ℤ)) +
    (nMinus3 : ℤ) * ((a.linPos : ℤ) - (a.linNeg : ℤ))

def addPairScore (tbl : OrbitEvalTables) (e0 e1 e2 e3 e4 e5 : ℕ) (acc : OrbAcc) : OrbAcc :=
  let st := ((tbl.starPair.get e0).get e1).get e2
  let cn := Nat.add (((tbl.capSqNeg.get e0).get e1).get e3) (((tbl.capSqNeg.get e0).get e2).get e4)
  let ch := Nat.add (sumCapsHit e2 e4 e5 (((tbl.caps.get e0).get e1).get e3))
                    (sumCapsHit e1 e3 e5 (((tbl.caps.get e0).get e2).get e4))
  let sq0 := tbl.sqCross.get e0
  let cr :=
    if Nat.blt e2 e1 || (Nat.beq e1 e2 && Nat.blt e4 e3) then
      (((sq0.get e2).get e4).get e1).get e3
    else
      (((sq0.get e1).get e3).get e2).get e4
  { constPos := Nat.add acc.constPos st.1
    constNeg := Nat.add acc.constNeg (Nat.add st.2 cn)
    linPos := Nat.add acc.linPos (Nat.add ch (Nat.add cr.1 cr.1))
    linNeg := Nat.add acc.linNeg (Nat.add cr.2 cr.2) }

private theorem sumSqDiag_clamp (e1 e3 : ℕ) (L : List SqNat) :
    (∀ n ≥ 3, sumSqDiag n e3 L = sumSqDiag 3 e3 L) ∧
      (∀ n ≥ 3, sumSqDiag e1 n L = sumSqDiag e1 3 L) := by
  induction L with
  | nil => simp [sumSqDiag]
  | cons item rest ih =>
    constructor
    · intro n hn
      unfold sumSqDiag
      rw [Quad.get_ge_three item.vec hn, ih.1 n hn]
    · intro n hn
      unfold sumSqDiag
      rw [Quad.get_ge_three (item.vec.get e1) hn, ih.2 n hn]

private theorem sumSqCross_clamp (e1 e3 e2 e4 : ℕ) (L : List SqNat) :
    (∀ n ≥ 3, sumSqCross n e3 e2 e4 L = sumSqCross 3 e3 e2 e4 L) ∧
      (∀ n ≥ 3, sumSqCross e1 n e2 e4 L = sumSqCross e1 3 e2 e4 L) ∧
      (∀ n ≥ 3, sumSqCross e1 e3 n e4 L = sumSqCross e1 e3 3 e4 L) ∧
      (∀ n ≥ 3, sumSqCross e1 e3 e2 n L = sumSqCross e1 e3 e2 3 L) := by
  induction L with
  | nil => simp [sumSqCross]
  | cons item rest ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n hn; unfold sumSqCross; rw [Quad.get_ge_three item.vec hn, ih.1 n hn]
    · intro n hn; unfold sumSqCross; rw [Quad.get_ge_three (item.vec.get e1) hn, ih.2.1 n hn]
    · intro n hn; unfold sumSqCross; rw [Quad.get_ge_three item.vec hn, ih.2.2.1 n hn]
    · intro n hn; unfold sumSqCross; rw [Quad.get_ge_three (item.vec.get e2) hn, ih.2.2.2 n hn]

private theorem addPairScore_toInt (nMinus3 : ℕ) (cert : FourVertexCertData)
    (e0 e1 e2 e3 e4 e5 : ℕ) (acc : OrbAcc) :
    (addPairScore (mkOrbitEvalTables cert.sPos cert.sNeg cert.caps cert.sqs)
        e0 e1 e2 e3 e4 e5 acc).toInt nMinus3 =
      acc.toInt nMinus3 +
        rawScoreInt nMinus3 cert ⟨e0, e1, e2, e3, e4, e5⟩ +
        rawScoreInt nMinus3 cert ⟨e0, e2, e1, e4, e3, e5⟩ := by
  set tbl := mkOrbitEvalTables cert.sPos cert.sNeg cert.caps cert.sqs
  have hStar : ((tbl.starPair.get e0).get e1).get e2 =
      cancelPair (Nat.add (((cert.sPos.get e0).get e1).get e2) (((cert.sPos.get e0).get e2).get e1))
                 (Nat.add (((cert.sNeg.get e0).get e1).get e2) (((cert.sNeg.get e0).get e2).get e1)) := by
    simp only [tbl, mkOrbitEvalTables]
    rw [Quad.get_ofFn_eq _ e0 (fun n hn => by
          congr 1; funext a; congr 1; funext b
          rw [Quad.get_ge_three cert.sPos hn, Quad.get_ge_three cert.sNeg hn]),
        Quad.get_ofFn_eq _ e1 (fun n hn => by
          congr 1; funext b
          rw [Quad.get_ge_three (cert.sPos.get e0) hn, Quad.get_ge_three (cert.sNeg.get e0) hn,
            Quad.get_ge_three ((cert.sPos.get e0).get b) hn,
            Quad.get_ge_three ((cert.sNeg.get e0).get b) hn]),
        Quad.get_ofFn_eq _ e2 (fun n hn => by
          rw [Quad.get_ge_three ((cert.sPos.get e0).get e1) hn,
            Quad.get_ge_three ((cert.sNeg.get e0).get e1) hn,
            Quad.get_ge_three (cert.sPos.get e0) hn, Quad.get_ge_three (cert.sNeg.get e0) hn])]
  have hCapSq : ∀ a b : ℕ, ((tbl.capSqNeg.get e0).get a).get b =
      Nat.add (sumCapsNeg (((cert.caps.get e0).get a).get b)) (sumSqDiag a b (cert.sqs.get e0)) := by
    intro a b
    simp only [tbl, mkOrbitEvalTables]
    rw [Quad.get_ofFn_eq _ e0 (fun n hn => by
          congr 1; funext u; congr 1; funext v
          rw [Quad.get_ge_three cert.caps hn, Quad.get_ge_three cert.sqs hn]),
        Quad.get_ofFn_eq _ a (fun n hn => by
          congr 1; funext v
          rw [Quad.get_ge_three (cert.caps.get e0) hn, (sumSqDiag_clamp n v _).1 n hn]),
        Quad.get_ofFn_eq _ b (fun n hn => by
          rw [Quad.get_ge_three ((cert.caps.get e0).get a) hn, (sumSqDiag_clamp a n _).2 n hn])]
  have hCross : ∀ a b c d : ℕ, ((((tbl.sqCross.get e0).get a).get b).get c).get d =
      cancelPair (sumSqCross a b c d (cert.sqs.get e0)).1
                 (sumSqCross a b c d (cert.sqs.get e0)).2 := by
    intro a b c d
    simp only [tbl, mkOrbitEvalTables, Quad.get_map]
    rw [Quad.get_ofFn_eq _ a (fun n hn => by
          congr 1; funext u; congr 1; funext v; congr 1; funext w
          rw [(sumSqCross_clamp n u v w _).1 n hn]),
        Quad.get_ofFn_eq _ b (fun n hn => by
          congr 1; funext v; congr 1; funext w
          rw [(sumSqCross_clamp a n v w _).2.1 n hn]),
        Quad.get_ofFn_eq _ c (fun n hn => by
          congr 1; funext w
          rw [(sumSqCross_clamp a b n w _).2.2.1 n hn]),
        Quad.get_ofFn_eq _ d (fun n hn => by
          rw [(sumSqCross_clamp a b c n _).2.2.2 n hn])]
  have hCrSub :
      let sq0 := tbl.sqCross.get e0
      let cr :=
        if Nat.blt e2 e1 || (Nat.beq e1 e2 && Nat.blt e4 e3) then
          (((sq0.get e2).get e4).get e1).get e3
        else
          (((sq0.get e1).get e3).get e2).get e4
      (cr.1 : ℤ) - (cr.2 : ℤ) =
        ((sumSqCross e1 e3 e2 e4 (cert.sqs.get e0)).1 : ℤ) -
        ((sumSqCross e1 e3 e2 e4 (cert.sqs.get e0)).2 : ℤ) := by
    dsimp only
    split_ifs
    · rw [hCross e2 e4 e1 e3, cancelPair_sub, sumSqCross_symm e2 e4 e1 e3]
    · rw [hCross e1 e3 e2 e4, cancelPair_sub]
  unfold addPairScore OrbAcc.toInt rawScoreInt rawPosNat rawNegNat
  dsimp only
  rw [hStar, hCapSq e1 e3, hCapSq e2 e4]
  have hCapsEq : tbl.caps = cert.caps := rfl
  rw [hCapsEq]
  have hst := cancelPair_sub
    (Nat.add (((cert.sPos.get e0).get e1).get e2) (((cert.sPos.get e0).get e2).get e1))
    (Nat.add (((cert.sNeg.get e0).get e1).get e2) (((cert.sNeg.get e0).get e2).get e1))
  simp only [Nat.add_eq, Nat.cast_add,
    sumCapsPos_eq_mul_sumCapsHit, sumSqsPos_eq_mul_sumSqCross,
    sumSqsNeg_eq_diag_add_mul_sumSqCross, sumSqCross_symm e2 e4 e1 e3] at hst ⊢
  have hcr : ((if Nat.blt e2 e1 || (Nat.beq e1 e2 && Nat.blt e4 e3) then
      ((((tbl.sqCross.get e0).get e2).get e4).get e1).get e3
    else ((((tbl.sqCross.get e0).get e1).get e3).get e2).get e4).1 : ℤ) -
    ((if Nat.blt e2 e1 || (Nat.beq e1 e2 && Nat.blt e4 e3) then
      ((((tbl.sqCross.get e0).get e2).get e4).get e1).get e3
    else ((((tbl.sqCross.get e0).get e1).get e3).get e2).get e4).2 : ℤ) =
    ((sumSqCross e1 e3 e2 e4 (cert.sqs.get e0)).1 : ℤ) -
    ((sumSqCross e1 e3 e2 e4 (cert.sqs.get e0)).2 : ℤ) := hCrSub
  have hcrMul :
      (nMinus3 : ℤ) *
        (((if Nat.blt e2 e1 || (Nat.beq e1 e2 && Nat.blt e4 e3) then
            ((((tbl.sqCross.get e0).get e2).get e4).get e1).get e3
          else ((((tbl.sqCross.get e0).get e1).get e3).get e2).get e4).1 : ℤ) -
         ((if Nat.blt e2 e1 || (Nat.beq e1 e2 && Nat.blt e4 e3) then
            ((((tbl.sqCross.get e0).get e2).get e4).get e1).get e3
          else ((((tbl.sqCross.get e0).get e1).get e3).get e2).get e4).2 : ℤ)) =
      (nMinus3 : ℤ) *
        (((sumSqCross e1 e3 e2 e4 (cert.sqs.get e0)).1 : ℤ) -
         ((sumSqCross e1 e3 e2 e4 (cert.sqs.get e0)).2 : ℤ)) :=
    congrArg ((nMinus3 : ℤ) * ·) hcr
  push_cast
  linarith [hst, hcrMul]

def addAllPairs24 (tbl : OrbitEvalTables) (a0 a1 a2 a3 a4 a5 : ℕ) (acc : OrbAcc) : OrbAcc :=
  let acc := addPairScore tbl a0 a1 a2 a3 a4 a5 acc
  let acc := addPairScore tbl a1 a0 a2 a3 a5 a4 acc
  let acc := addPairScore tbl a2 a0 a1 a4 a5 a3 acc
  let acc := addPairScore tbl a0 a3 a4 a1 a2 a5 acc
  let acc := addPairScore tbl a3 a0 a4 a1 a5 a2 acc
  let acc := addPairScore tbl a4 a0 a3 a2 a5 a1 acc
  let acc := addPairScore tbl a1 a3 a5 a0 a2 a4 acc
  let acc := addPairScore tbl a3 a1 a5 a0 a4 a2 acc
  let acc := addPairScore tbl a5 a1 a3 a2 a4 a0 acc
  let acc := addPairScore tbl a2 a4 a5 a0 a1 a3 acc
  let acc := addPairScore tbl a4 a2 a5 a0 a3 a1 acc
  addPairScore tbl a5 a2 a4 a1 a3 a0 acc

private theorem addAllPairs24_toInt (nMinus3 : ℕ) (cert : FourVertexCertData)
    (cm : Quad ℕ) (rep : RawPat) (acc : OrbAcc) :
    (addAllPairs24 (mkOrbitEvalTables cert.sPos cert.sNeg cert.caps cert.sqs)
        (cm.get rep.e0) (cm.get rep.e1) (cm.get rep.e2)
        (cm.get rep.e3) (cm.get rep.e4) (cm.get rep.e5) acc).toInt nMinus3 =
      acc.toInt nMinus3 +
        (allRawVps.map fun vp => rawScoreInt nMinus3 cert (applyPermAndCol cm vp rep)).sum := by
  have hall : allRawVps =
      [⟨0, 1, 2, 3, 4, 5⟩, ⟨0, 2, 1, 4, 3, 5⟩, ⟨1, 0, 2, 3, 5, 4⟩, ⟨1, 2, 0, 5, 3, 4⟩,
       ⟨2, 0, 1, 4, 5, 3⟩, ⟨2, 1, 0, 5, 4, 3⟩, ⟨0, 3, 4, 1, 2, 5⟩, ⟨0, 4, 3, 2, 1, 5⟩,
       ⟨3, 0, 4, 1, 5, 2⟩, ⟨3, 4, 0, 5, 1, 2⟩, ⟨4, 0, 3, 2, 5, 1⟩, ⟨4, 3, 0, 5, 2, 1⟩,
       ⟨1, 3, 5, 0, 2, 4⟩, ⟨1, 5, 3, 2, 0, 4⟩, ⟨3, 1, 5, 0, 4, 2⟩, ⟨3, 5, 1, 4, 0, 2⟩,
       ⟨5, 1, 3, 2, 4, 0⟩, ⟨5, 3, 1, 4, 2, 0⟩, ⟨2, 4, 5, 0, 1, 3⟩, ⟨2, 5, 4, 1, 0, 3⟩,
       ⟨4, 2, 5, 0, 3, 1⟩, ⟨4, 5, 2, 3, 0, 1⟩, ⟨5, 2, 4, 1, 3, 0⟩, ⟨5, 4, 2, 3, 1, 0⟩] := rfl
  rw [hall]
  unfold addAllPairs24
  simp only [addPairScore_toInt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    applyPermAndCol, RawPat.atIdx]
  ring

def evalOrbitCols (tbl : OrbitEvalTables) (rep : RawPat) : List (Quad ℕ) → OrbAcc → OrbAcc
  | [], acc => acc
  | cm :: rest, acc =>
    evalOrbitCols tbl rep rest
      (addAllPairs24 tbl (cm.get rep.e0) (cm.get rep.e1) (cm.get rep.e2)
        (cm.get rep.e3) (cm.get rep.e4) (cm.get rep.e5) acc)

private theorem evalOrbitCols_toInt (nMinus3 : ℕ) (cert : FourVertexCertData)
    (rep : RawPat) (cols : List (Quad ℕ)) (acc : OrbAcc) :
    (evalOrbitCols (mkOrbitEvalTables cert.sPos cert.sNeg cert.caps cert.sqs) rep cols acc).toInt nMinus3 =
      acc.toInt nMinus3 +
        (cols.map fun cm =>
          (allRawVps.map fun vp => rawScoreInt nMinus3 cert (applyPermAndCol cm vp rep)).sum).sum := by
  induction cols generalizing acc with
  | nil => simp [evalOrbitCols]
  | cons cm rest ih =>
    unfold evalOrbitCols
    rw [ih, addAllPairs24_toInt, List.map_cons, List.sum_cons]
    ring

/-- Fast paired-permutation orbit positivity checker using precomputed `OrbitEvalTables`. -/
def checkOrbitsWithTables (nMinus3 : ℕ) (tbl : OrbitEvalTables) (cols : List (Quad ℕ)) :
    List RawPat → Bool
  | [] => true
  | rep :: rest =>
    let acc := evalOrbitCols tbl rep cols ⟨0, 0, 0, 0⟩
    let pos := Nat.add acc.constPos (Nat.mul nMinus3 acc.linPos)
    let neg := Nat.add acc.constNeg (Nat.mul nMinus3 acc.linNeg)
    match Nat.blt neg pos with
    | true => checkOrbitsWithTables nMinus3 tbl cols rest
    | false => false

/-- Fast orbit positivity checker computing tables once per list of representatives. -/
def checkOrbitsOpt (nMinus3 : ℕ) (sPos sNeg : Quad (Quad (Quad ℕ)))
    (caps : Quad (Quad (Quad (List CapNat)))) (sqs : Quad (List SqNat))
    (cols : List (Quad ℕ)) (reps : List RawPat) : Bool :=
  checkOrbitsWithTables nMinus3 (mkOrbitEvalTables sPos sNeg caps sqs) cols reps

private theorem checkOrbitsFast_of_symScorePos {nMinus3 : ℕ} {cert : FourVertexCertData}
    {rs : List RawPat} (h : ∀ rep ∈ rs, 0 < symScoreList nMinus3 cert rep) :
    checkOrbitsFast nMinus3 cert.sPos cert.sNeg cert.caps cert.sqs
      cert.cols allRawVps rs = true := by
  unfold checkOrbitsFast
  set cn := cert.caps.map (fun q1 => q1.map (fun q2 => q2.map sumCapsNeg))
  have hNegEq : ∀ p : RawPat,
      Nat.add (((cert.sNeg.get p.e0).get p.e1).get p.e2)
        (Nat.add (((cn.get p.e0).get p.e1).get p.e3)
          (sumSqsNeg nMinus3 p.e1 p.e2 p.e3 p.e4 (cert.sqs.get p.e0))) =
      rawNegNat nMinus3 cert.sNeg cert.caps cert.sqs p := fun p => by
    simp only [cn, rawNegNat, Quad.get_map]
  induction rs with
  | nil => rfl
  | cons rep rest ih =>
    unfold checkOrbitsFast.checkOrbitsLoop
    dsimp only
    simp_rw [hNegEq]
    have hpos : 0 < symScoreList nMinus3 cert rep := h rep List.mem_cons_self
    have hinner : ∀ cm : Quad ℕ,
        ((allRawVps.foldr (fun vp a => Nat.add (rawPosNat nMinus3 cert.sPos cert.caps cert.sqs (applyPermAndCol cm vp rep)) a) 0 : ℕ) : ℤ) -
        ((allRawVps.foldr (fun vp a => Nat.add (rawNegNat nMinus3 cert.sNeg cert.caps cert.sqs (applyPermAndCol cm vp rep)) a) 0 : ℕ) : ℤ) =
        (allRawVps.map (fun vp => rawScoreInt nMinus3 cert (applyPermAndCol cm vp rep))).sum :=
      fun cm => foldr_natAdd_sub allRawVps _ _
    have hsub :
        ((cert.cols.foldr (fun cm acc => Nat.add (allRawVps.foldr (fun vp a =>
          Nat.add (rawPosNat nMinus3 cert.sPos cert.caps cert.sqs (applyPermAndCol cm vp rep)) a) 0) acc) 0 : ℕ) : ℤ) -
        ((cert.cols.foldr (fun cm acc => Nat.add (allRawVps.foldr (fun vp a =>
          Nat.add (rawNegNat nMinus3 cert.sNeg cert.caps cert.sqs (applyPermAndCol cm vp rep)) a) 0) acc) 0 : ℕ) : ℤ) =
        symScoreList nMinus3 cert rep := by
      rw [foldr_natAdd_sub]
      unfold symScoreList
      simp only [hinner]
    have hlt :
        cert.cols.foldr (fun cm acc => Nat.add (allRawVps.foldr (fun vp a =>
          Nat.add (rawNegNat nMinus3 cert.sNeg cert.caps cert.sqs (applyPermAndCol cm vp rep)) a) 0) acc) 0 <
        cert.cols.foldr (fun cm acc => Nat.add (allRawVps.foldr (fun vp a =>
          Nat.add (rawPosNat nMinus3 cert.sPos cert.caps cert.sqs (applyPermAndCol cm vp rep)) a) 0) acc) 0 := by
      omega
    have hblt : Nat.blt
        (cert.cols.foldr (fun cm acc => Nat.add (allRawVps.foldr (fun vp a =>
          Nat.add (rawNegNat nMinus3 cert.sNeg cert.caps cert.sqs (applyPermAndCol cm vp rep)) a) 0) acc) 0)
        (cert.cols.foldr (fun cm acc => Nat.add (allRawVps.foldr (fun vp a =>
          Nat.add (rawPosNat nMinus3 cert.sPos cert.caps cert.sqs (applyPermAndCol cm vp rep)) a) 0) acc) 0) = true :=
      Nat.blt_eq.mpr hlt
    change (match Nat.blt
        (cert.cols.foldr (fun cm acc => Nat.add (allRawVps.foldr (fun vp a =>
          Nat.add (rawNegNat nMinus3 cert.sNeg cert.caps cert.sqs (applyPermAndCol cm vp rep)) a) 0) acc) 0)
        (cert.cols.foldr (fun cm acc => Nat.add (allRawVps.foldr (fun vp a =>
          Nat.add (rawPosNat nMinus3 cert.sPos cert.caps cert.sqs (applyPermAndCol cm vp rep)) a) 0) acc) 0) with
      | true => checkOrbitsFast.checkOrbitsLoop nMinus3 cert.sPos cert.sNeg cert.caps cn cert.sqs cert.cols allRawVps rest
      | false => false) = true
    rw [hblt]
    exact ih (fun r hr => h r (List.mem_cons_of_mem _ hr))

/-- Converts a `checkOrbitsOpt` proof into `checkOrbitsFast = true`. -/
theorem checkOrbitsFast_of_opt {nMinus3 : ℕ} {sPos sNeg : Quad (Quad (Quad ℕ))}
    {caps : Quad (Quad (Quad (List CapNat)))} {sqs : Quad (List SqNat)}
    {cols : List (Quad ℕ)} {reps : List RawPat}
    (h : checkOrbitsOpt nMinus3 sPos sNeg caps sqs cols reps = true) :
    checkOrbitsFast nMinus3 sPos sNeg caps sqs cols allRawVps reps = true := by
  let cert : FourVertexCertData :=
    ⟨sPos, sNeg, caps, sqs, cols, reps, .leaf ⟨0, 0, 0, 0, 0, 0⟩, .leaf idQuad,
      ⟨⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
        ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
        ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
        ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩,
       ⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
        ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
        ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
        ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩,
       ⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
        ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
        ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
        ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩,
       ⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
        ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
        ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
        ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩⟩⟩
  refine checkOrbitsFast_of_symScorePos (cert := cert) ?_
  unfold checkOrbitsOpt at h
  suffices hloop : ∀ rs : List RawPat,
      checkOrbitsWithTables nMinus3 (mkOrbitEvalTables cert.sPos cert.sNeg cert.caps cert.sqs)
        cert.cols rs = true →
      ∀ rep ∈ rs, 0 < symScoreList nMinus3 cert rep from
    hloop reps h
  intro rs
  induction rs with
  | nil => intro _ _ hm; exact (List.not_mem_nil hm).elim
  | cons hd tl ih =>
    intro hcons rep hmem
    unfold checkOrbitsWithTables at hcons
    set acc := evalOrbitCols (mkOrbitEvalTables cert.sPos cert.sNeg cert.caps cert.sqs) hd cert.cols ⟨0, 0, 0, 0⟩
    change (match Nat.blt (Nat.add acc.constNeg (Nat.mul nMinus3 acc.linNeg))
        (Nat.add acc.constPos (Nat.mul nMinus3 acc.linPos)) with
      | true => checkOrbitsWithTables nMinus3 (mkOrbitEvalTables cert.sPos cert.sNeg cert.caps cert.sqs) cert.cols tl
      | false => false) = true at hcons
    cases hblt : Nat.blt (Nat.add acc.constNeg (Nat.mul nMinus3 acc.linNeg))
        (Nat.add acc.constPos (Nat.mul nMinus3 acc.linPos))
    · rw [hblt] at hcons; exact Bool.noConfusion hcons
    · rw [hblt] at hcons
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hlt : acc.constNeg + nMinus3 * acc.linNeg < acc.constPos + nMinus3 * acc.linPos := by
          simpa [Nat.add_eq, Nat.mul_eq] using Nat.blt_eq.mp hblt
        have hval := evalOrbitCols_toInt nMinus3 cert rep cert.cols ⟨0, 0, 0, 0⟩
        have hzero : (⟨0, 0, 0, 0⟩ : OrbAcc).toInt nMinus3 = 0 := by simp [OrbAcc.toInt]
        rw [hzero, zero_add] at hval
        change acc.toInt nMinus3 = symScoreList nMinus3 cert rep at hval
        rw [← hval]
        unfold OrbAcc.toInt
        have hcast : ((acc.constNeg + nMinus3 * acc.linNeg : ℕ) : ℤ) <
            ((acc.constPos + nMinus3 * acc.linPos : ℕ) : ℤ) := Nat.cast_lt.mpr hlt
        push_cast at hcast
        linarith
      · exact ih hcons rep htl

/-! ### Fast Sliced Witness Coverage Checkers -/

/-- Direct `Nat`-based forbidden clique check for a single color `c` with clique threshold `m`. -/
def forbidsColorNat (m c e0 e1 e2 e3 e4 e5 : ℕ) : Bool :=
  if Nat.beq m 0 || Nat.beq m 1 then true
  else if Nat.beq m 2 then
    Nat.beq e0 c || Nat.beq e1 c || Nat.beq e2 c ||
    Nat.beq e3 c || Nat.beq e4 c || Nat.beq e5 c
  else if Nat.beq m 3 then
    (Nat.beq e0 c && Nat.beq e1 c && Nat.beq e3 c) ||
    (Nat.beq e0 c && Nat.beq e2 c && Nat.beq e4 c) ||
    (Nat.beq e1 c && Nat.beq e2 c && Nat.beq e5 c) ||
    (Nat.beq e3 c && Nat.beq e4 c && Nat.beq e5 c)
  else if Nat.beq m 4 then
    Nat.beq e0 c && Nat.beq e1 c && Nat.beq e2 c &&
    Nat.beq e3 c && Nat.beq e4 c && Nat.beq e5 c
  else false

/-- Direct `24`-way vertex-permutation and color-relabeling application without `allRawVpsTree`. -/
def applyVpCol (cm : Quad ℕ) (vi : ℕ) (rep : RawPat) : RawPat :=
  match vi with
  | 0 => ⟨cm.get rep.e0, cm.get rep.e1, cm.get rep.e2, cm.get rep.e3, cm.get rep.e4, cm.get rep.e5⟩
  | 1 => ⟨cm.get rep.e0, cm.get rep.e2, cm.get rep.e1, cm.get rep.e4, cm.get rep.e3, cm.get rep.e5⟩
  | 2 => ⟨cm.get rep.e1, cm.get rep.e0, cm.get rep.e2, cm.get rep.e3, cm.get rep.e5, cm.get rep.e4⟩
  | 3 => ⟨cm.get rep.e1, cm.get rep.e2, cm.get rep.e0, cm.get rep.e5, cm.get rep.e3, cm.get rep.e4⟩
  | 4 => ⟨cm.get rep.e2, cm.get rep.e0, cm.get rep.e1, cm.get rep.e4, cm.get rep.e5, cm.get rep.e3⟩
  | 5 => ⟨cm.get rep.e2, cm.get rep.e1, cm.get rep.e0, cm.get rep.e5, cm.get rep.e4, cm.get rep.e3⟩
  | 6 => ⟨cm.get rep.e0, cm.get rep.e3, cm.get rep.e4, cm.get rep.e1, cm.get rep.e2, cm.get rep.e5⟩
  | 7 => ⟨cm.get rep.e0, cm.get rep.e4, cm.get rep.e3, cm.get rep.e2, cm.get rep.e1, cm.get rep.e5⟩
  | 8 => ⟨cm.get rep.e3, cm.get rep.e0, cm.get rep.e4, cm.get rep.e1, cm.get rep.e5, cm.get rep.e2⟩
  | 9 => ⟨cm.get rep.e3, cm.get rep.e4, cm.get rep.e0, cm.get rep.e5, cm.get rep.e1, cm.get rep.e2⟩
  | 10 => ⟨cm.get rep.e4, cm.get rep.e0, cm.get rep.e3, cm.get rep.e2, cm.get rep.e5, cm.get rep.e1⟩
  | 11 => ⟨cm.get rep.e4, cm.get rep.e3, cm.get rep.e0, cm.get rep.e5, cm.get rep.e2, cm.get rep.e1⟩
  | 12 => ⟨cm.get rep.e1, cm.get rep.e3, cm.get rep.e5, cm.get rep.e0, cm.get rep.e2, cm.get rep.e4⟩
  | 13 => ⟨cm.get rep.e1, cm.get rep.e5, cm.get rep.e3, cm.get rep.e2, cm.get rep.e0, cm.get rep.e4⟩
  | 14 => ⟨cm.get rep.e3, cm.get rep.e1, cm.get rep.e5, cm.get rep.e0, cm.get rep.e4, cm.get rep.e2⟩
  | 15 => ⟨cm.get rep.e3, cm.get rep.e5, cm.get rep.e1, cm.get rep.e4, cm.get rep.e0, cm.get rep.e2⟩
  | 16 => ⟨cm.get rep.e5, cm.get rep.e1, cm.get rep.e3, cm.get rep.e2, cm.get rep.e4, cm.get rep.e0⟩
  | 17 => ⟨cm.get rep.e5, cm.get rep.e3, cm.get rep.e1, cm.get rep.e4, cm.get rep.e2, cm.get rep.e0⟩
  | 18 => ⟨cm.get rep.e2, cm.get rep.e4, cm.get rep.e5, cm.get rep.e0, cm.get rep.e1, cm.get rep.e3⟩
  | 19 => ⟨cm.get rep.e2, cm.get rep.e5, cm.get rep.e4, cm.get rep.e1, cm.get rep.e0, cm.get rep.e3⟩
  | 20 => ⟨cm.get rep.e4, cm.get rep.e2, cm.get rep.e5, cm.get rep.e0, cm.get rep.e3, cm.get rep.e1⟩
  | 21 => ⟨cm.get rep.e4, cm.get rep.e5, cm.get rep.e2, cm.get rep.e3, cm.get rep.e0, cm.get rep.e1⟩
  | 22 => ⟨cm.get rep.e5, cm.get rep.e2, cm.get rep.e4, cm.get rep.e1, cm.get rep.e3, cm.get rep.e0⟩
  | _ => ⟨cm.get rep.e5, cm.get rep.e4, cm.get rep.e2, cm.get rep.e3, cm.get rep.e1, cm.get rep.e0⟩

private theorem applyVpCol_eq (cm : Quad ℕ) (vi : ℕ) (hvi : vi < 24) (rep : RawPat) :
    applyVpCol cm vi rep = applyPermAndCol cm (allRawVpsTree.get vi) rep := by
  have hk := allRawVpsTree_get ⟨vi, hvi⟩
  rw [hk]
  rcases (by omega :
      vi = 0 ∨ vi = 1 ∨ vi = 2 ∨ vi = 3 ∨ vi = 4 ∨ vi = 5 ∨
      vi = 6 ∨ vi = 7 ∨ vi = 8 ∨ vi = 9 ∨ vi = 10 ∨ vi = 11 ∨
      vi = 12 ∨ vi = 13 ∨ vi = 14 ∨ vi = 15 ∨ vi = 16 ∨ vi = 17 ∨
      vi = 18 ∨ vi = 19 ∨ vi = 20 ∨ vi = 21 ∨ vi = 22 ∨ vi = 23) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Fast witness leaf check using a caller-supplied `forbids` function and `applyVpCol`. -/
def checkWitnessLeafFast (forbids : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (numReps numCols : ℕ)
    (reps : BinLookup RawPat) (cols : BinLookup (Quad ℕ))
    (e0 e1 e2 e3 e4 e5 code : ℕ) : Bool :=
  if Nat.beq code 65535 then forbids e0 e1 e2 e3 e4 e5
  else
    let ri := Nat.div code 256
    let rem := Nat.mod code 256
    let ci := Nat.div rem 32
    let vi := Nat.mod rem 32
    if Nat.blt ri numReps && Nat.blt ci numCols && Nat.blt vi 24 then
      RawPat.beq (applyVpCol (cols.get ci) vi (reps.get ri)) ⟨e0, e1, e2, e3, e4, e5⟩
    else false

private theorem checkWitnessLeafFast_eq {r : ℕ} (t : Fin r → ℕ)
    (forbids : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hforb : ∀ e0 e1 e2 e3 e4 e5, forbids e0 e1 e2 e3 e4 e5 = forbidsRaw t ⟨e0, e1, e2, e3, e4, e5⟩)
    (numReps numCols : ℕ) (reps : BinLookup RawPat) (cols : BinLookup (Quad ℕ))
    (e0 e1 e2 e3 e4 e5 code : ℕ) (h4 : e4 < r) (h5 : e5 < r) :
    checkWitnessLeafFast forbids numReps numCols reps cols e0 e1 e2 e3 e4 e5 code =
      checkWitnessLeaf t numReps numCols reps cols allRawVpsTree e0 e1 e2 e3 e4 e5 code := by
  unfold checkWitnessLeafFast checkWitnessLeaf
  have hge : (Nat.ble r e4 || Nat.ble r e5) = false := by
    rw [nat_ble_false_of_lt h4, nat_ble_false_of_lt h5]; rfl
  rw [hge]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hc : Nat.beq code 65535 = true
  · simp only [hc, ↓reduceIte, hforb]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    set ri := Nat.div code 256
    set rem := Nat.mod code 256
    set ci := Nat.div rem 32
    set vi := Nat.mod rem 32
    by_cases hbd : (Nat.blt ri numReps && Nat.blt ci numCols && Nat.blt vi 24) = true
    · simp only [hbd, ↓reduceIte, Bool.true_and]
      have hvi : vi < 24 := by
        simp only [Bool.and_eq_true, Nat.blt_eq] at hbd
        exact hbd.2
      rw [applyVpCol_eq _ vi hvi]
    · simp only [hbd, Bool.false_eq_true, ↓reduceIte, Bool.false_and]

/-- Fast `3`-color witness block check (only tests the `3 × 3 = 9` active `(e4, e5)` pairs). -/
def checkWitnessBlock3 (t0 t1 t2 numReps numCols : ℕ)
    (reps : BinLookup RawPat) (cols : BinLookup (Quad ℕ))
    (e0 e1 e2 e3 packed : ℕ) : Bool :=
  let forb (a0 a1 a2 a3 a4 a5 : ℕ) : Bool :=
    forbidsColorNat t0 0 a0 a1 a2 a3 a4 a5 ||
    forbidsColorNat t1 1 a0 a1 a2 a3 a4 a5 ||
    forbidsColorNat t2 2 a0 a1 a2 a3 a4 a5
  let checkRow (e4 w : ℕ) : Option ℕ :=
    if checkWitnessLeafFast forb numReps numCols reps cols e0 e1 e2 e3 e4 0 (Nat.mod w 65536) then
      let w1 := Nat.div w 65536
      if checkWitnessLeafFast forb numReps numCols reps cols e0 e1 e2 e3 e4 1 (Nat.mod w1 65536) then
        let w2 := Nat.div w1 65536
        if checkWitnessLeafFast forb numReps numCols reps cols e0 e1 e2 e3 e4 2 (Nat.mod w2 65536) then
          some (Nat.div (Nat.div w2 65536) 65536)
        else none
      else none
    else none
  match checkRow 0 packed with
  | none => false
  | some r1 =>
    match checkRow 1 r1 with
    | none => false
    | some r2 =>
      match checkRow 2 r2 with
      | none => false
      | some _ => true

/-- Fast `3`-color witness slice for a fixed `e0 ∈ {0, 1, 2}`. -/
def checkWitnessSlice3 (t0 t1 t2 numReps numCols : ℕ)
    (reps : BinLookup RawPat) (cols : BinLookup (Quad ℕ))
    (e0 : ℕ) (slice : Quad (Quad (Quad ℕ))) : Bool :=
  let checkE1 (e1 : ℕ) (q1 : Quad (Quad ℕ)) : Bool :=
    let checkE2 (e2 : ℕ) (q2 : Quad ℕ) : Bool :=
      checkWitnessBlock3 t0 t1 t2 numReps numCols reps cols e0 e1 e2 0 q2.b0 &&
      checkWitnessBlock3 t0 t1 t2 numReps numCols reps cols e0 e1 e2 1 q2.b1 &&
      checkWitnessBlock3 t0 t1 t2 numReps numCols reps cols e0 e1 e2 2 q2.b2
    checkE2 0 q1.b0 && checkE2 1 q1.b1 && checkE2 2 q1.b2
  checkE1 0 slice.b0 && checkE1 1 slice.b1 && checkE1 2 slice.b2

private theorem stepQuad_congr {α : Type} {f g : ℕ → α → Option α}
    (h : ∀ i < 4, ∀ st, f i st = g i st) (st : α) :
    stepQuad f st = stepQuad g st := by
  unfold stepQuad
  rw [h 0 (by omega)]
  cases g 0 st with
  | none => rfl
  | some s1 =>
    dsimp only
    rw [h 1 (by omega)]
    cases g 1 s1 with
    | none => rfl
    | some s2 =>
      dsimp only
      rw [h 2 (by omega)]
      cases g 2 s2 with
      | none => rfl
      | some s3 => exact h 3 (by omega) s3

private theorem stepQuad_eq_some {α : Type} {f : ℕ → α → Option α} {st s1 s2 s3 s4 : α}
    (h0 : f 0 st = some s1) (h1 : f 1 s1 = some s2) (h2 : f 2 s2 = some s3) (h3 : f 3 s3 = some s4) :
    stepQuad f st = some s4 := by
  unfold stepQuad
  simp only [h0, h1, h2, h3]

private theorem forbidsRaw_three_eq (t0 t1 t2 e0 e1 e2 e3 e4 e5 : ℕ) :
    (forbidsColorNat t0 0 e0 e1 e2 e3 e4 e5 ||
     forbidsColorNat t1 1 e0 e1 e2 e3 e4 e5 ||
     forbidsColorNat t2 2 e0 e1 e2 e3 e4 e5) =
      forbidsRaw ![t0, t1, t2] ⟨e0, e1, e2, e3, e4, e5⟩ := by
  have hfr : List.finRange 3 = [0, 1, 2] := by decide
  unfold forbidsRaw forbidsColorNat
  rw [hfr]
  simp only [List.any_cons, List.any_nil, Bool.or_false, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Bool.or_assoc]
  rfl

private theorem checkWitnessBlock3_sound (t0 t1 t2 numReps numCols : ℕ)
    (reps : BinLookup RawPat) (cols : BinLookup (Quad ℕ))
    (e0 e1 e2 e3 packed : ℕ)
    (h : checkWitnessBlock3 t0 t1 t2 numReps numCols reps cols e0 e1 e2 e3 packed = true) :
    checkWitnessBlock ![t0, t1, t2] numReps numCols reps cols allRawVpsTree e0 e1 e2 e3 packed = true := by
  have hforb := forbidsRaw_three_eq t0 t1 t2
  let forb (a0 a1 a2 a3 a4 a5 : ℕ) : Bool :=
    forbidsColorNat t0 0 a0 a1 a2 a3 a4 a5 ||
    forbidsColorNat t1 1 a0 a1 a2 a3 a4 a5 ||
    forbidsColorNat t2 2 a0 a1 a2 a3 a4 a5
  let checkRow (e4 w : ℕ) : Option ℕ :=
    if checkWitnessLeafFast forb numReps numCols reps cols e0 e1 e2 e3 e4 0 (Nat.mod w 65536) then
      let w1 := Nat.div w 65536
      if checkWitnessLeafFast forb numReps numCols reps cols e0 e1 e2 e3 e4 1 (Nat.mod w1 65536) then
        let w2 := Nat.div w1 65536
        if checkWitnessLeafFast forb numReps numCols reps cols e0 e1 e2 e3 e4 2 (Nat.mod w2 65536) then
          some (Nat.div (Nat.div w2 65536) 65536)
        else none
      else none
    else none
  have hRow : ∀ e4 w wOut, e4 < 3 → checkRow e4 w = some wOut →
      stepQuad (fun e5 w =>
        if checkWitnessLeaf ![t0, t1, t2] numReps numCols reps cols allRawVpsTree
            e0 e1 e2 e3 e4 e5 (Nat.mod w 65536) = true then
          some (Nat.div w 65536)
        else none) w = some wOut := by
    intro e4 w wOut he4 hr
    dsimp only [checkRow] at hr
    split_ifs at hr with h0 h1 h2
    · injection hr with hr
      subst hr
      unfold stepQuad
      rw [checkWitnessLeafFast_eq ![t0, t1, t2] forb hforb _ _ _ _ _ _ _ _ e4 0 _ he4 (by omega)] at h0
      rw [checkWitnessLeafFast_eq ![t0, t1, t2] forb hforb _ _ _ _ _ _ _ _ e4 1 _ he4 (by omega)] at h1
      rw [checkWitnessLeafFast_eq ![t0, t1, t2] forb hforb _ _ _ _ _ _ _ _ e4 2 _ he4 (by omega)] at h2
      have h3 : checkWitnessLeaf ![t0, t1, t2] numReps numCols reps cols allRawVpsTree
          e0 e1 e2 e3 e4 3 (Nat.mod (Nat.div (Nat.div (Nat.div w 65536) 65536) 65536) 65536) = true := by
        simp [checkWitnessLeaf]
      simp [h0, h1, h2, h3]
  have h' :
      (match checkRow 0 packed with
      | none => false
      | some r1 =>
        match checkRow 1 r1 with
        | none => false
        | some r2 =>
          match checkRow 2 r2 with
          | none => false
          | some _ => true) = true := h
  cases h0 : checkRow 0 packed with
  | none => rw [h0] at h'; exact Bool.noConfusion h'
  | some r1 =>
    rw [h0] at h'
    dsimp only at h'
    cases h1 : checkRow 1 r1 with
    | none => rw [h1] at h'; exact Bool.noConfusion h'
    | some r2 =>
      rw [h1] at h'
      dsimp only at h'
      cases h2 : checkRow 2 r2 with
      | none => rw [h2] at h'; exact Bool.noConfusion h'
      | some r3 =>
        have hs0 := hRow 0 packed r1 (by omega) h0
        have hs1 := hRow 1 r1 r2 (by omega) h1
        have hs2 := hRow 2 r2 r3 (by omega) h2
        have hs3 : ∀ w, ∃ w',
            stepQuad (fun e5 w =>
              if checkWitnessLeaf ![t0, t1, t2] numReps numCols reps cols allRawVpsTree
                  e0 e1 e2 e3 3 e5 (Nat.mod w 65536) = true then
                some (Nat.div w 65536)
              else none) w = some w' := fun w => by
          refine ⟨Nat.div (Nat.div (Nat.div (Nat.div w 65536) 65536) 65536) 65536, ?_⟩
          simp [stepQuad, checkWitnessLeaf]
        obtain ⟨r4, hs3⟩ := hs3 r3
        unfold checkWitnessBlock
        dsimp only
        rw [stepQuad_eq_some hs0 hs1 hs2 hs3]

/-- Proves `checkAllPatsQuad` for `r = 3` from three `e0`-slices. -/
theorem checkAllPatsQuad_three_of_slices {t0 t1 t2 numReps numCols : ℕ}
    {reps : BinLookup RawPat} {cols : BinLookup (Quad ℕ)}
    {grid : Quad (Quad (Quad (Quad ℕ)))}
    (h0 : checkWitnessSlice3 t0 t1 t2 numReps numCols reps cols 0 grid.b0 = true)
    (h1 : checkWitnessSlice3 t0 t1 t2 numReps numCols reps cols 1 grid.b1 = true)
    (h2 : checkWitnessSlice3 t0 t1 t2 numReps numCols reps cols 2 grid.b2 = true) :
    checkAllPatsQuad ![t0, t1, t2] numReps numCols reps cols allRawVpsTree grid = true := by
  have hSlice : ∀ e0 slice, checkWitnessSlice3 t0 t1 t2 numReps numCols reps cols e0 slice = true →
      allBelow 3 (fun e1 => allBelow 3 (fun e2 => allBelow 3 (fun e3 =>
        checkWitnessBlock ![t0, t1, t2] numReps numCols reps cols allRawVpsTree e0 e1 e2 e3
          (((slice.get e1).get e2).get e3)))) = true := by
    have hOneE1 : ∀ e0 e1 (q1 : Quad (Quad ℕ)),
        ((checkWitnessBlock3 t0 t1 t2 numReps numCols reps cols e0 e1 0 0 q1.b0.b0 &&
          checkWitnessBlock3 t0 t1 t2 numReps numCols reps cols e0 e1 0 1 q1.b0.b1 &&
          checkWitnessBlock3 t0 t1 t2 numReps numCols reps cols e0 e1 0 2 q1.b0.b2) &&
         (checkWitnessBlock3 t0 t1 t2 numReps numCols reps cols e0 e1 1 0 q1.b1.b0 &&
          checkWitnessBlock3 t0 t1 t2 numReps numCols reps cols e0 e1 1 1 q1.b1.b1 &&
          checkWitnessBlock3 t0 t1 t2 numReps numCols reps cols e0 e1 1 2 q1.b1.b2) &&
         (checkWitnessBlock3 t0 t1 t2 numReps numCols reps cols e0 e1 2 0 q1.b2.b0 &&
          checkWitnessBlock3 t0 t1 t2 numReps numCols reps cols e0 e1 2 1 q1.b2.b1 &&
          checkWitnessBlock3 t0 t1 t2 numReps numCols reps cols e0 e1 2 2 q1.b2.b2)) = true →
        allBelow 3 (fun e2 => allBelow 3 (fun e3 =>
          checkWitnessBlock ![t0, t1, t2] numReps numCols reps cols allRawVpsTree e0 e1 e2 e3
            ((q1.get e2).get e3))) = true := by
      intro e0 e1 q1 hq
      simp only [Bool.and_eq_true] at hq
      rcases hq with ⟨⟨⟨⟨h00, h01⟩, h02⟩, ⟨⟨h10, h11⟩, h12⟩⟩, ⟨⟨h20, h21⟩, h22⟩⟩
      simp only [allBelow_iff]
      intro e2 he2 e3 he3
      rcases (by omega : e2 = 0 ∨ e2 = 1 ∨ e2 = 2) with rfl | rfl | rfl <;>
        rcases (by omega : e3 = 0 ∨ e3 = 1 ∨ e3 = 2) with rfl | rfl | rfl <;>
        (simp only [Quad.get]; exact checkWitnessBlock3_sound t0 t1 t2 numReps numCols reps cols _ _ _ _ _ (by assumption))
    intro e0 slice hs
    unfold checkWitnessSlice3 at hs
    dsimp only at hs
    rw [Bool.and_eq_true, Bool.and_eq_true] at hs
    rcases hs with ⟨⟨ha, hb⟩, hc⟩
    rw [allBelow_iff]
    intro e1 he1
    rcases (by omega : e1 = 0 ∨ e1 = 1 ∨ e1 = 2) with rfl | rfl | rfl
    · exact hOneE1 e0 0 slice.b0 ha
    · exact hOneE1 e0 1 slice.b1 hb
    · exact hOneE1 e0 2 slice.b2 hc
  unfold checkAllPatsQuad
  rw [allBelow_iff]
  intro e0 he0
  rcases (by omega : e0 = 0 ∨ e0 = 1 ∨ e0 = 2) with rfl | rfl | rfl
  · exact hSlice 0 grid.b0 h0
  · exact hSlice 1 grid.b1 h1
  · exact hSlice 2 grid.b2 h2

/-- Fast `4`-color witness block check using direct `forbidsColorNat` and `applyVpCol`. -/
def checkWitnessBlock4 (t0 t1 t2 t3 numReps numCols : ℕ)
    (reps : BinLookup RawPat) (cols : BinLookup (Quad ℕ))
    (e0 e1 e2 e3 packed : ℕ) : Bool :=
  let forb (a0 a1 a2 a3 a4 a5 : ℕ) : Bool :=
    forbidsColorNat t0 0 a0 a1 a2 a3 a4 a5 ||
    forbidsColorNat t1 1 a0 a1 a2 a3 a4 a5 ||
    forbidsColorNat t2 2 a0 a1 a2 a3 a4 a5 ||
    forbidsColorNat t3 3 a0 a1 a2 a3 a4 a5
  let step (e4 e5 w : ℕ) : Option ℕ :=
    if checkWitnessLeafFast forb numReps numCols reps cols e0 e1 e2 e3 e4 e5 (Nat.mod w 65536) then
      some (Nat.div w 65536)
    else none
  match stepQuad (fun e4 => stepQuad (fun e5 => step e4 e5)) packed with
  | some _ => true
  | none => false

/-- Fast `4`-color witness half-slice for fixed `e0` and two `e1` values (`e1a`, `e1b`). -/
def checkWitnessHalfSlice4 (t0 t1 t2 t3 numReps numCols : ℕ)
    (reps : BinLookup RawPat) (cols : BinLookup (Quad ℕ))
    (e0 e1a e1b : ℕ) (qa qb : Quad (Quad ℕ)) : Bool :=
  let checkE1 (e1 : ℕ) (q1 : Quad (Quad ℕ)) : Bool :=
    let checkE2 (e2 : ℕ) (q2 : Quad ℕ) : Bool :=
      checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 e2 0 q2.b0 &&
      checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 e2 1 q2.b1 &&
      checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 e2 2 q2.b2 &&
      checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 e2 3 q2.b3
    checkE2 0 q1.b0 && checkE2 1 q1.b1 && checkE2 2 q1.b2 && checkE2 3 q1.b3
  checkE1 e1a qa && checkE1 e1b qb

private theorem forbidsRaw_four_eq (t0 t1 t2 t3 e0 e1 e2 e3 e4 e5 : ℕ) :
    (forbidsColorNat t0 0 e0 e1 e2 e3 e4 e5 ||
     forbidsColorNat t1 1 e0 e1 e2 e3 e4 e5 ||
     forbidsColorNat t2 2 e0 e1 e2 e3 e4 e5 ||
     forbidsColorNat t3 3 e0 e1 e2 e3 e4 e5) =
      forbidsRaw ![t0, t1, t2, t3] ⟨e0, e1, e2, e3, e4, e5⟩ := by
  have hfr : List.finRange 4 = [0, 1, 2, 3] := by decide
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  unfold forbidsRaw forbidsColorNat
  rw [hfr]
  simp only [List.any_cons, List.any_nil, Bool.or_false, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    hv3, Bool.or_assoc]
  rfl

private theorem checkWitnessBlock4_sound (t0 t1 t2 t3 numReps numCols : ℕ)
    (reps : BinLookup RawPat) (cols : BinLookup (Quad ℕ))
    (e0 e1 e2 e3 packed : ℕ)
    (h : checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 e2 e3 packed = true) :
    checkWitnessBlock ![t0, t1, t2, t3] numReps numCols reps cols allRawVpsTree e0 e1 e2 e3 packed = true := by
  have hforb := forbidsRaw_four_eq t0 t1 t2 t3
  let forb (a0 a1 a2 a3 a4 a5 : ℕ) : Bool :=
    forbidsColorNat t0 0 a0 a1 a2 a3 a4 a5 ||
    forbidsColorNat t1 1 a0 a1 a2 a3 a4 a5 ||
    forbidsColorNat t2 2 a0 a1 a2 a3 a4 a5 ||
    forbidsColorNat t3 3 a0 a1 a2 a3 a4 a5
  let stepNew (e4 e5 w : ℕ) : Option ℕ :=
    if checkWitnessLeafFast forb numReps numCols reps cols e0 e1 e2 e3 e4 e5 (Nat.mod w 65536) then
      some (Nat.div w 65536)
    else none
  let stepOld (e4 e5 w : ℕ) : Option ℕ :=
    if checkWitnessLeaf ![t0, t1, t2, t3] numReps numCols reps cols allRawVpsTree
        e0 e1 e2 e3 e4 e5 (Nat.mod w 65536) then
      some (Nat.div w 65536)
    else none
  have hStep : ∀ e4 e5 w, e4 < 4 → e5 < 4 → stepNew e4 e5 w = stepOld e4 e5 w := fun e4 e5 w h4 h5 => by
    dsimp only [stepNew, stepOld]
    rw [checkWitnessLeafFast_eq ![t0, t1, t2, t3] forb hforb _ _ _ _ _ _ _ _ e4 e5 _ h4 h5]
  have hRow : ∀ e4 < 4, ∀ w, stepQuad (stepNew e4) w = stepQuad (stepOld e4) w := fun e4 h4 w =>
    stepQuad_congr (fun e5 h5 w' => hStep e4 e5 w' h4 h5) w
  have hOuter : stepQuad (fun e4 => stepQuad (stepNew e4)) packed =
      stepQuad (fun e4 => stepQuad (stepOld e4)) packed :=
    stepQuad_congr hRow packed
  change (match stepQuad (fun e4 => stepQuad (stepNew e4)) packed with | some _ => true | none => false) = true at h
  change (match stepQuad (fun e4 => stepQuad (stepOld e4)) packed with | some _ => true | none => false) = true
  rw [← hOuter]
  exact h

/-- Proves `checkAllPatsQuad` for `r = 4` from eight `(e0, e1)` half-slices. -/
theorem checkAllPatsQuad_four_of_halfSlices {t0 t1 t2 t3 numReps numCols : ℕ}
    {reps : BinLookup RawPat} {cols : BinLookup (Quad ℕ)}
    {grid : Quad (Quad (Quad (Quad ℕ)))}
    (h0a : checkWitnessHalfSlice4 t0 t1 t2 t3 numReps numCols reps cols 0 0 1 grid.b0.b0 grid.b0.b1 = true)
    (h0b : checkWitnessHalfSlice4 t0 t1 t2 t3 numReps numCols reps cols 0 2 3 grid.b0.b2 grid.b0.b3 = true)
    (h1a : checkWitnessHalfSlice4 t0 t1 t2 t3 numReps numCols reps cols 1 0 1 grid.b1.b0 grid.b1.b1 = true)
    (h1b : checkWitnessHalfSlice4 t0 t1 t2 t3 numReps numCols reps cols 1 2 3 grid.b1.b2 grid.b1.b3 = true)
    (h2a : checkWitnessHalfSlice4 t0 t1 t2 t3 numReps numCols reps cols 2 0 1 grid.b2.b0 grid.b2.b1 = true)
    (h2b : checkWitnessHalfSlice4 t0 t1 t2 t3 numReps numCols reps cols 2 2 3 grid.b2.b2 grid.b2.b3 = true)
    (h3a : checkWitnessHalfSlice4 t0 t1 t2 t3 numReps numCols reps cols 3 0 1 grid.b3.b0 grid.b3.b1 = true)
    (h3b : checkWitnessHalfSlice4 t0 t1 t2 t3 numReps numCols reps cols 3 2 3 grid.b3.b2 grid.b3.b3 = true) :
    checkAllPatsQuad ![t0, t1, t2, t3] numReps numCols reps cols allRawVpsTree grid = true := by
  have hPair : ∀ e0 e1a e1b qa qb,
      checkWitnessHalfSlice4 t0 t1 t2 t3 numReps numCols reps cols e0 e1a e1b qa qb = true →
      (allBelow 4 (fun e2 => allBelow 4 (fun e3 =>
        checkWitnessBlock ![t0, t1, t2, t3] numReps numCols reps cols allRawVpsTree e0 e1a e2 e3
          ((qa.get e2).get e3))) = true) ∧
      (allBelow 4 (fun e2 => allBelow 4 (fun e3 =>
        checkWitnessBlock ![t0, t1, t2, t3] numReps numCols reps cols allRawVpsTree e0 e1b e2 e3
          ((qb.get e2).get e3))) = true) := by
    have hOneE1 : ∀ e0 e1 (q1 : Quad (Quad ℕ)),
        ((checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 0 0 q1.b0.b0 &&
          checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 0 1 q1.b0.b1 &&
          checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 0 2 q1.b0.b2 &&
          checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 0 3 q1.b0.b3) &&
         (checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 1 0 q1.b1.b0 &&
          checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 1 1 q1.b1.b1 &&
          checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 1 2 q1.b1.b2 &&
          checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 1 3 q1.b1.b3) &&
         (checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 2 0 q1.b2.b0 &&
          checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 2 1 q1.b2.b1 &&
          checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 2 2 q1.b2.b2 &&
          checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 2 3 q1.b2.b3) &&
         (checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 3 0 q1.b3.b0 &&
          checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 3 1 q1.b3.b1 &&
          checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 3 2 q1.b3.b2 &&
          checkWitnessBlock4 t0 t1 t2 t3 numReps numCols reps cols e0 e1 3 3 q1.b3.b3)) = true →
        allBelow 4 (fun e2 => allBelow 4 (fun e3 =>
          checkWitnessBlock ![t0, t1, t2, t3] numReps numCols reps cols allRawVpsTree e0 e1 e2 e3
            ((q1.get e2).get e3))) = true := by
      intro e0 e1 q1 hq
      simp only [Bool.and_eq_true] at hq
      rcases hq with ⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h03⟩, ⟨⟨⟨h10, h11⟩, h12⟩, h13⟩⟩,
        ⟨⟨⟨h20, h21⟩, h22⟩, h23⟩⟩, ⟨⟨⟨h30, h31⟩, h32⟩, h33⟩⟩
      simp only [allBelow_iff]
      intro e2 he2 e3 he3
      rcases (by omega : e2 = 0 ∨ e2 = 1 ∨ e2 = 2 ∨ e2 = 3) with rfl | rfl | rfl | rfl <;>
        rcases (by omega : e3 = 0 ∨ e3 = 1 ∨ e3 = 2 ∨ e3 = 3) with rfl | rfl | rfl | rfl <;>
        (simp only [Quad.get]; exact checkWitnessBlock4_sound t0 t1 t2 t3 numReps numCols reps cols _ _ _ _ _ (by assumption))
    intro e0 e1a e1b qa qb hs
    unfold checkWitnessHalfSlice4 at hs
    dsimp only at hs
    rw [Bool.and_eq_true] at hs
    exact ⟨hOneE1 e0 e1a qa hs.1, hOneE1 e0 e1b qb hs.2⟩
  have hQuad : ∀ e0 (s : Quad (Quad (Quad ℕ))),
      checkWitnessHalfSlice4 t0 t1 t2 t3 numReps numCols reps cols e0 0 1 s.b0 s.b1 = true →
      checkWitnessHalfSlice4 t0 t1 t2 t3 numReps numCols reps cols e0 2 3 s.b2 s.b3 = true →
      allBelow 4 (fun e1 => allBelow 4 (fun e2 => allBelow 4 (fun e3 =>
        checkWitnessBlock ![t0, t1, t2, t3] numReps numCols reps cols allRawVpsTree e0 e1 e2 e3
          (((s.get e1).get e2).get e3)))) = true := by
    intro e0 s ha hb
    have pa := hPair e0 0 1 s.b0 s.b1 ha
    have pb := hPair e0 2 3 s.b2 s.b3 hb
    rw [allBelow_iff]
    intro e1 he1
    rcases (by omega : e1 = 0 ∨ e1 = 1 ∨ e1 = 2 ∨ e1 = 3) with rfl | rfl | rfl | rfl
    · exact pa.1
    · exact pa.2
    · exact pb.1
    · exact pb.2
  unfold checkAllPatsQuad
  rw [allBelow_iff]
  intro e0 he0
  rcases (by omega : e0 = 0 ∨ e0 = 1 ∨ e0 = 2 ∨ e0 = 3) with rfl | rfl | rfl | rfl
  · exact hQuad 0 grid.b0 h0a h0b
  · exact hQuad 1 grid.b1 h1a h1b
  · exact hQuad 2 grid.b2 h2a h2b
  · exact hQuad 3 grid.b3 h3a h3b

end TruthMines.Results.MulticolorRamsey
