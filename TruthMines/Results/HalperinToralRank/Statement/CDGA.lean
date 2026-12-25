module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TruthMines.Results.HalperinToralRank.Statement.Lie

/-!
# Minimal Sullivan Exterior CDGA Definitions for Halperin's Toral Rank Obstruction

Defines the simply connected minimal Sullivan rational exterior CDGA `HalperinCDGA s m`, its
Koszul product `cdgaMul`, Chevalley–Eilenberg differential `cdgaDiff`, cohomological grading
`cdgaDegSubmodule`, word filtration `wordFiltration`, Poincaré top trace `topTrace`, cohomology
`HalperinCohomology s m`, and compatible `ℤ^r`-multigradings `IsCDGAMultigrading`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators DirectSum

namespace TruthMines.Results.HalperinToralRank

/-- Total dimension `M = n + w + u` of `HalperinLie s m` (number of exterior CDGA generators). -/
abbrev dimLie (s m : ℕ) : ℕ :=
  dimV s m + dimW s m + dimU s m

/-- Raw disjoint-union generator index `(V) ⊕ (W) ⊕ (U)` for `HalperinLie s m`. -/
abbrev RawGenIdx (s m : ℕ) : Type :=
  Fin (dimV s m) ⊕ PairIdx (dimV s m) ⊕ IdxU s m

theorem card_rawGenIdx (s m : ℕ) : Fintype.card (RawGenIdx s m) = dimLie s m := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, card_pairIdx, card_idxU]
  unfold dimLie dimV dimW
  ring

/-- Linearly ordered finite generator index `Fin (dimLie s m)`. -/
abbrev GenIdx (s m : ℕ) : Type :=
  Fin (dimLie s m)

/-- Equivalence between `GenIdx s m` and `RawGenIdx s m`. -/
noncomputable def genIdxEquivRaw (s m : ℕ) : GenIdx s m ≃ RawGenIdx s m :=
  (Fintype.equivFinOfCardEq (card_rawGenIdx s m)).symm

/-- Natural Lie weight `1, 2, 3` of generator `i : GenIdx s m`. -/
noncomputable def genWeight (s m : ℕ) (i : GenIdx s m) : ℕ :=
  match genIdxEquivRaw s m i with
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 2
  | Sum.inr (Sum.inr _) => 3

/-- Odd cohomological degree `2 * weight + 1 ∈ {3, 5, 7}` of generator `i : GenIdx s m`. -/
noncomputable def genCohomDeg (s m : ℕ) (i : GenIdx s m) : ℕ :=
  2 * genWeight s m i + 1

/-- `ℚ`-linear equivalence `(GenIdx s m → ℚ) ≃ₗ[ℚ] HalperinLie s m`. -/
noncomputable def lieEquivPi (s m : ℕ) : HalperinLie s m ≃ₗ[ℚ] (GenIdx s m → ℚ) where
  toFun x i :=
    match genIdxEquivRaw s m i with
    | Sum.inl a => x.v a
    | Sum.inr (Sum.inl p) => x.w p
    | Sum.inr (Sum.inr u) => x.u u
  invFun f :=
    { v := fun a => f ((genIdxEquivRaw s m).symm (Sum.inl a))
      w := fun p => f ((genIdxEquivRaw s m).symm (Sum.inr (Sum.inl p)))
      u := fun u => f ((genIdxEquivRaw s m).symm (Sum.inr (Sum.inr u))) }
  left_inv x := by
    ext <;> simp
  right_inv f := by
    ext i
    rcases h : genIdxEquivRaw s m i with a | p | u
    · have : (genIdxEquivRaw s m).symm (Sum.inl a) = i := (Equiv.symm_apply_eq _).mpr h.symm
      simp [h, this]
    · have : (genIdxEquivRaw s m).symm (Sum.inr (Sum.inl p)) = i :=
        (Equiv.symm_apply_eq _).mpr h.symm
      simp [h, this]
    · have : (genIdxEquivRaw s m).symm (Sum.inr (Sum.inr u)) = i :=
        (Equiv.symm_apply_eq _).mpr h.symm
      simp [h, this]
  map_add' x y := by
    ext i; dsimp
    cases genIdxEquivRaw s m i with
    | inl _ => rfl
    | inr r => cases r <;> rfl
  map_smul' r x := by
    ext i; dsimp
    cases genIdxEquivRaw s m i with
    | inl _ => rfl
    | inr r => cases r <;> rfl

/-- Standard weight-homogeneous basis of `HalperinLie s m` indexed by `GenIdx s m`. -/
noncomputable def lieStdBasis (s m : ℕ) : Module.Basis (GenIdx s m) ℚ (HalperinLie s m) :=
  Module.Basis.ofRepr
    ((lieEquivPi s m).trans (Finsupp.linearEquivFunOnFinite ℚ ℚ (GenIdx s m)).symm)

/-- Underlying vector space of `HalperinCDGA s m`: functions on subsets `Finset (GenIdx s m) → ℚ`,
representing `Λ(V* ⊕ W* ⊕ U*)` in the sorted exterior monomial basis. -/
abbrev HalperinCDGA (s m : ℕ) : Type :=
  Finset (GenIdx s m) → ℚ

/-- Basis exterior monomial `e_S` (`S : Finset (GenIdx s m)`). -/
def cdgaMonomial (s m : ℕ) (S : Finset (GenIdx s m)) : HalperinCDGA s m :=
  Pi.single S 1

/-- Inversion count `|{(a, b) ∈ S × T : b < a}|` governing exterior shuffle signs. -/
def invCount {N : ℕ} (S T : Finset (Fin N)) : ℕ :=
  ((S ×ˢ T).filter (fun p => p.2 < p.1)).card

/-- Koszul shuffle sign `(-1) ^ invCount S T ∈ ℚ`. -/
def koszulSign {N : ℕ} (S T : Finset (Fin N)) : ℚ :=
  (-1 : ℚ) ^ invCount S T



/-- Exterior product on `HalperinCDGA s m`. -/
def cdgaMul {s m : ℕ} (f g : HalperinCDGA s m) : HalperinCDGA s m :=
  fun U => ∑ S ∈ U.powerset, koszulSign S (U \ S) * f S * g (U \ S)

theorem cdgaMul_add_right {s m : ℕ} (f g₁ g₂ : HalperinCDGA s m) :
    cdgaMul f (g₁ + g₂) = cdgaMul f g₁ + cdgaMul f g₂ := by
  ext U
  simp only [cdgaMul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

theorem cdgaMul_smul_right {s m : ℕ} (r : ℚ) (f g : HalperinCDGA s m) :
    cdgaMul f (r • g) = r • cdgaMul f g := by
  ext U
  simp only [cdgaMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

/-- Bilinear `ℚ`-linear exterior product map on `HalperinCDGA s m`. -/
def cdgaLeftMul (s m : ℕ) (x : HalperinCDGA s m) : HalperinCDGA s m →ₗ[ℚ] HalperinCDGA s m where
  toFun y := cdgaMul x y
  map_add' := cdgaMul_add_right x
  map_smul' r y := cdgaMul_smul_right r x y

/-- Cohomological degree `∑_{i ∈ S} genCohomDeg i` of an exterior monomial `e_S`. -/
noncomputable def monomCohomDeg (s m : ℕ) (S : Finset (GenIdx s m)) : ℕ :=
  ∑ i ∈ S, genCohomDeg s m i


/-- Cohomological degree-`k` subspace `C^k ⊆ HalperinCDGA s m`. -/
noncomputable def cdgaDegSubmodule (s m : ℕ) (k : ℕ) : Submodule ℚ (HalperinCDGA s m) where
  carrier := { f | ∀ S : Finset (GenIdx s m), monomCohomDeg s m S ≠ k → f S = 0 }
  add_mem' {f g} hf hg S hS := by simp [hf S hS, hg S hS]
  zero_mem' _ _ := rfl
  smul_mem' r {f} hf S hS := by simp [hf S hS]

/-- Canonical projection `projCohomDeg s m k : C →ₗ[ℚ] C` onto `C^k`. -/
noncomputable def projCohomDeg (s m : ℕ) (k : ℕ) :
    HalperinCDGA s m →ₗ[ℚ] HalperinCDGA s m where
  toFun f S := if monomCohomDeg s m S = k then f S else 0
  map_add' f g := by ext S; by_cases h : monomCohomDeg s m S = k <;> simp [h]
  map_smul' r f := by ext S; by_cases h : monomCohomDeg s m S = k <;> simp [h]

/-- Word-length filtration `F^p C = span { e_S | p ≤ |S| }` (`F^1 C = C^+`, `F^p C = (C^+)^p`). -/
def wordFiltration (s m : ℕ) (p : ℕ) : Submodule ℚ (HalperinCDGA s m) where
  carrier := { f | ∀ S : Finset (GenIdx s m), S.card < p → f S = 0 }
  add_mem' {f g} hf hg S hS := by simp [hf S hS, hg S hS]
  zero_mem' _ _ := rfl
  smul_mem' r {f} hf S hS := by simp [hf S hS]

/-- Interior contraction `ι_j` by standard basis vector `b_j` of `HalperinLie s m`. -/
def cdgaContract (s m : ℕ) (j : GenIdx s m) : HalperinCDGA s m →ₗ[ℚ] HalperinCDGA s m where
  toFun f T := if j ∈ T then 0 else koszulSign {j} T * f (insert j T)
  map_add' f g := by ext T; by_cases h : j ∈ T <;> simp [h, mul_add]
  map_smul' r f := by ext T; by_cases h : j ∈ T <;> simp [h]; ring

/-- Structure constant `c_{a, b}^k = (lieStdBasis s m).repr ⁅b_a, b_b⁆ k` of `HalperinLie s m`. -/
noncomputable def structConst (s m : ℕ) (a b k : GenIdx s m) : ℚ :=
  (lieStdBasis s m).repr ⁅lieStdBasis s m a, lieStdBasis s m b⁆ k

/-- Quadratic Chevalley–Eilenberg image `ω_k = d(e_{k}) = -(1/2) ∑_{a, b} c_{a,b}^k (e_{a} ∧ e_{b})`. -/
noncomputable def genQuadDiff (s m : ℕ) (k : GenIdx s m) : HalperinCDGA s m :=
  (-(1 / 2 : ℚ)) •
    ∑ a : GenIdx s m, ∑ b : GenIdx s m,
      structConst s m a b k • cdgaMul (cdgaMonomial s m {a}) (cdgaMonomial s m {b})

/-- Chevalley–Eilenberg differential `cdgaDiff s m : C →ₗ[ℚ] C` of degree `+1`. -/
noncomputable def cdgaDiff (s m : ℕ) : HalperinCDGA s m →ₗ[ℚ] HalperinCDGA s m :=
  ∑ k : GenIdx s m, (cdgaLeftMul s m (genQuadDiff s m k)).comp (cdgaContract s m k)

/-- Formal cohomological dimension `N = 3 n + 5 w + 7 u` of `HalperinCDGA s m`. -/
def formalDim (s m : ℕ) : ℕ :=
  3 * dimV s m + 5 * dimW s m + 7 * dimU s m

/-- Top-degree Poincaré trace extracting the `Finset.univ` exterior monomial coefficient. -/
def topTrace (s m : ℕ) : HalperinCDGA s m →ₗ[ℚ] ℚ :=
  LinearMap.proj (Finset.univ : Finset (GenIdx s m))

/-- A `ℤ^r`-multigrading `G_C` of `HalperinCDGA s m` compatible with cohomological degree,
exterior multiplication, and the Chevalley–Eilenberg differential `cdgaDiff s m`. -/
def IsCDGAMultigrading {s m r : ℕ}
    (G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA s m)) : Prop :=
  DirectSum.IsInternal G_C ∧
  (∀ (k : ℕ) (α : Fin r → ℤ) {x : HalperinCDGA s m},
    x ∈ G_C α → projCohomDeg s m k x ∈ G_C α) ∧
  (∀ (α β : Fin r → ℤ) {x y : HalperinCDGA s m},
    x ∈ G_C α → y ∈ G_C β → cdgaMul x y ∈ G_C (α + β)) ∧
  (∀ (α : Fin r → ℤ) {x : HalperinCDGA s m},
    x ∈ G_C α → cdgaDiff s m x ∈ G_C α)

/-- Natural weight `∑_{i ∈ S} genWeight i` of an exterior monomial `e_S`. -/
noncomputable def monomWeight (s m : ℕ) (S : Finset (GenIdx s m)) : ℕ :=
  ∑ i ∈ S, genWeight s m i

/-- Natural `ℤ¹`-grading on `HalperinCDGA s m` induced by `monomWeight`. -/
noncomputable def naturalCDGAGrading (s m : ℕ) (α : Fin 1 → ℤ) :
    Submodule ℚ (HalperinCDGA s m) where
  carrier := { f | ∀ S : Finset (GenIdx s m), (monomWeight s m S : ℤ) ≠ α 0 → f S = 0 }
  add_mem' {f g} hf hg S hS := by simp [hf S hS, hg S hS]
  zero_mem' _ _ := rfl
  smul_mem' r {f} hf S hS := by simp [hf S hS]

/-- Multivariable Laurent Euler–Poincaré series of a compatible CDGA multigrading `G_C`:
`∑_α (∑_{k=0}^N (-1)^k dim_ℚ (G_C α ∩ C^k)) x^α ∈ AddMonoidAlgebra ℤ (Fin r → ℤ)`. -/
noncomputable def cdgaEulerPoly {s m r : ℕ}
    (G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA s m))
    (hInt : DirectSum.IsInternal G_C) : AddMonoidAlgebra ℤ (Fin r → ℤ) :=
  ∑ α ∈ gradingSupport G_C hInt,
    AddMonoidAlgebra.single α
      (∑ k ∈ Finset.range (formalDim s m + 1),
        (-1 : ℤ) ^ k * (Module.finrank ℚ ↥(G_C α ⊓ cdgaDegSubmodule s m k) : ℤ))

/-- Total cocycle space `Z(C, d) = ker (cdgaDiff s m)`. -/
noncomputable def cdgaCocycles (s m : ℕ) : Submodule ℚ (HalperinCDGA s m) :=
  LinearMap.ker (cdgaDiff s m)

/-- Total coboundary space `B(C, d) = range (cdgaDiff s m)`. -/
noncomputable def cdgaCoboundaries (s m : ℕ) : Submodule ℚ (HalperinCDGA s m) :=
  LinearMap.range (cdgaDiff s m)

/-- Total rational cohomology vector space `H*(HalperinCDGA s m, cdgaDiff s m) = ker d / im d`. -/
abbrev HalperinCohomology (s m : ℕ) : Type :=
  ↥(cdgaCocycles s m) ⧸ (cdgaCoboundaries s m).comap (cdgaCocycles s m).subtype


end TruthMines.Results.HalperinToralRank
