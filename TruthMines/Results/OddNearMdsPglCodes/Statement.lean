module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Option
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Statements for Odd-Characteristic `PGL(2, q)`-Invariant Near-MDS Codes

Core definitions for `PG(1, F)`, the natural Möbius action of `PGL(2, F)`, monomial
`PGL(2, F)`-actions, `canonicalCode9`, diagonal/monomial equivalence, near-MDS codes, weight
shells, and nontrivial `t`-designs, together with all headline claims resolving Problem 1(2) of
Baek and Kim (`arXiv:2611.39596`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.OddNearMdsPglCodes

open scoped BigOperators

/-- The projective line `PG(1, F)`, with `none` representing `∞` and `some t` representing `t`. -/
abbrev ProjLine (F : Type*) := Option F

/-- The general linear group `GL(2, F)`. -/
abbrev GL2 (F : Type*) [Field F] := Matrix.GeneralLinearGroup (Fin 2) F

/-- The projective general linear group `PGL(2, F) = GL(2, F) / Z(GL(2, F))`. -/
abbrev PGL2 (F : Type*) [Field F] := Matrix.ProjGenLinGroup (Fin 2) F

section HomogeneousCoords

variable {F : Type*} [Field F]

/-- Projectivize a pair `(u, v)` to `PG(1, F)`: `(u, 0) ↦ ∞`, `(u, v) ↦ u / v` for `v ≠ 0`. -/
noncomputable def projOfVec (u v : F) : ProjLine F := by
  classical
  exact if v = 0 then none else some (u / v)

/-- Canonical homogeneous lift of a point of `PG(1, F)` to `F^2 \ {0}`. -/
def vecOfProj : ProjLine F → (Fin 2 → F)
  | none => ![1, 0]
  | some t => ![t, 1]

/-- Canonical nonzero scaling coordinate of a vector in `F^2 \ {0}`. -/
noncomputable def scaleOfVec (vec : Fin 2 → F) : F := by
  classical
  exact if vec 1 = 0 then vec 0 else vec 1

lemma vecOfProj_ne_zero (pt : ProjLine F) : vecOfProj pt ≠ 0 := by
  cases pt with
  | none =>
      intro hzero
      have hfst := congr_fun hzero 0
      simp [vecOfProj] at hfst
  | some t =>
      intro hzero
      have hsnd := congr_fun hzero 1
      simp [vecOfProj] at hsnd

lemma scaleOfVec_ne_zero_of_ne_zero {vec : Fin 2 → F} (hne : vec ≠ 0) :
    scaleOfVec vec ≠ 0 := by
  classical
  unfold scaleOfVec
  split_ifs with hsnd
  · intro hfst
    apply hne
    ext idx
    fin_cases idx
    · simpa using hfst
    · simpa using hsnd
  · exact hsnd

lemma projOfVec_smul {scalar : F} (hscalar : scalar ≠ 0) (u v : F) :
    projOfVec (scalar * u) (scalar * v) = projOfVec u v := by
  classical
  unfold projOfVec
  by_cases hv : v = 0
  · simp [hv]
  · have hmul : scalar * v ≠ 0 := mul_ne_zero hscalar hv
    simp [hv, hmul, mul_div_mul_left _ _ hscalar]

lemma vec_eq_scaleOfVec_smul_vecOfProj (vec : Fin 2 → F) :
    vec = scaleOfVec vec • vecOfProj (projOfVec (vec 0) (vec 1)) := by
  classical
  unfold scaleOfVec projOfVec
  by_cases hsnd : vec 1 = 0
  · simp only [hsnd, ↓reduceIte, vecOfProj]
    ext idx
    fin_cases idx
    · simp
    · simp [hsnd]
  · simp only [hsnd, ↓reduceIte, vecOfProj]
    ext idx
    fin_cases idx
    · simp [mul_div_cancel₀ _ hsnd]
    · simp

/-- Natural Möbius action of `GL(2, F)` on `PG(1, F)`. -/
noncomputable def mobiusAct (mat : GL2 F) (pt : ProjLine F) : ProjLine F :=
  let img := mat.val.mulVec (vecOfProj pt)
  projOfVec (img 0) (img 1)

/-- Cocycle factor satisfying
`mat.val.mulVec (vecOfProj pt) = cocycleVal mat pt • vecOfProj (mobiusAct mat pt)`. -/
noncomputable def cocycleVal (mat : GL2 F) (pt : ProjLine F) : F :=
  scaleOfVec (mat.val.mulVec (vecOfProj pt))

lemma mulVec_vecOfProj_ne_zero (mat : GL2 F) (pt : ProjLine F) :
    mat.val.mulVec (vecOfProj pt) ≠ 0 := by
  intro hzero
  have hinv := congr_arg (mat⁻¹.val.mulVec) hzero
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact vecOfProj_ne_zero pt hinv

lemma cocycleVal_ne_zero (mat : GL2 F) (pt : ProjLine F) : cocycleVal mat pt ≠ 0 :=
  scaleOfVec_ne_zero_of_ne_zero (mulVec_vecOfProj_ne_zero mat pt)

lemma mulVec_vecOfProj_eq (mat : GL2 F) (pt : ProjLine F) :
    mat.val.mulVec (vecOfProj pt) = cocycleVal mat pt • vecOfProj (mobiusAct mat pt) :=
  vec_eq_scaleOfVec_smul_vecOfProj (mat.val.mulVec (vecOfProj pt))

@[simp]
lemma mobiusAct_one (pt : ProjLine F) : mobiusAct (1 : GL2 F) pt = pt := by
  classical
  cases pt <;> simp [mobiusAct, vecOfProj, projOfVec]

lemma mobiusAct_mul (matLeft matRight : GL2 F) (pt : ProjLine F) :
    mobiusAct (matLeft * matRight) pt = mobiusAct matLeft (mobiusAct matRight pt) := by
  conv_lhs => unfold mobiusAct
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, mulVec_vecOfProj_eq matRight pt,
    Matrix.mulVec_smul]
  exact projOfVec_smul (cocycleVal_ne_zero matRight pt)
    ((matLeft.val.mulVec (vecOfProj (mobiusAct matRight pt))) 0)
    ((matLeft.val.mulVec (vecOfProj (mobiusAct matRight pt))) 1)

@[simp]
lemma mobiusAct_scalar (unit : Fˣ) (pt : ProjLine F) :
    mobiusAct (Matrix.GeneralLinearGroup.scalar (Fin 2) unit) pt = pt := by
  conv_lhs => unfold mobiusAct
  have hmul : (Matrix.GeneralLinearGroup.scalar (Fin 2) unit).val.mulVec (vecOfProj pt) =
      (unit : F) • vecOfProj pt := by
    ext idx
    fin_cases idx <;> simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.mulVec, dotProduct]
  rw [hmul]
  have hproj := projOfVec_smul unit.ne_zero (vecOfProj pt 0) (vecOfProj pt 1)
  exact hproj.trans (by simpa [mobiusAct] using mobiusAct_one pt)

/-- Möbius action of `GL(2, F)` as a group homomorphism into permutations of `PG(1, F)`. -/
noncomputable def mobiusPermHom : GL2 F →* Equiv.Perm (ProjLine F) where
  toFun mat :=
    { toFun := mobiusAct mat
      invFun := mobiusAct mat⁻¹
      left_inv := fun pt => by rw [← mobiusAct_mul, inv_mul_cancel, mobiusAct_one]
      right_inv := fun pt => by rw [← mobiusAct_mul, mul_inv_cancel, mobiusAct_one] }
  map_one' := Equiv.ext fun pt => mobiusAct_one pt
  map_mul' matLeft matRight := Equiv.ext fun pt => mobiusAct_mul matLeft matRight pt

/-- Möbius action of `PGL(2, F)` as a group homomorphism into permutations of `PG(1, F)`. -/
noncomputable def pglMobiusHom : PGL2 F →* Equiv.Perm (ProjLine F) :=
  Matrix.ProjGenLinGroup.lift mobiusPermHom <|
    MonoidHom.ext fun unit => Equiv.ext fun pt => mobiusAct_scalar unit pt

/-- Natural Möbius action of `PGL(2, F)` on `PG(1, F)`. -/
noncomputable def pglMobiusAct (elem : PGL2 F) (pt : ProjLine F) : ProjLine F :=
  pglMobiusHom elem pt

end HomogeneousCoords

section ActionsAndMonomials

/-- A monomial representation of `PGL(2, F)` on `ProjLine F → F` inducing its natural Möbius
action on `PG(1, F)` (Section 7.2 of Baek–Kim). -/
structure PglMonomialAction (F : Type*) [Field F] where
  act : PGL2 F →* ((ProjLine F → F) ≃ₗ[F] (ProjLine F → F))
  monomial : ∀ (elem : PGL2 F) (pt : ProjLine F),
    ∃ scalar : Fˣ, ∀ vec : ProjLine F → F,
      act elem vec pt = (scalar : F) * vec (pglMobiusAct elem⁻¹ pt)

/-- A linear code `code` is invariant under a `PGL(2, F)` monomial action `action`. -/
def IsPglInvariant {F : Type*} [Field F] (action : PglMonomialAction F)
    (code : Submodule F (ProjLine F → F)) : Prop :=
  ∀ (elem : PGL2 F) {vec : ProjLine F → F}, vec ∈ code → action.act elem vec ∈ code

/-- Canonical degree-`deg` evaluation of the monomial `t ^ exp` on `PG(1, F)`:
evaluates to `t ^ exp` at `some t`, and to `1` at `∞` iff `exp = deg`. -/
def monomEval {F : Type*} [Field F] (deg exp : ℕ) : ProjLine F → F
  | none => if exp = deg then 1 else 0
  | some elem => elem ^ exp

/-- Canonical `[10, 6]` near-MDS `PGL(2, 9)`-invariant code over any field `F` (used for `|F| = 9`). -/
def canonicalCode9 (F : Type*) [Field F] : Submodule F (ProjLine F → F) :=
  Submodule.span F
    ({monomEval 4 0, monomEval 4 1, monomEval 4 2,
      monomEval 4 3, monomEval 4 4, monomEval 4 6} : Set (ProjLine F → F))

end ActionsAndMonomials

section CodingAndDesigns

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

/-- Pointwise nonzero diagonal coordinate rescaling on `ι → F`. -/
def diagRescaleMap (scale : ι → Fˣ) : (ι → F) ≃ₗ[F] (ι → F) where
  toFun vec pt := (scale pt : F) * vec pt
  invFun vec pt := ((scale pt)⁻¹ : Fˣ) * vec pt
  map_add' _ _ := by ext pt; simp [mul_add]
  map_smul' _ _ := by ext pt; simp [mul_left_comm]
  left_inv _ := by ext pt; simp
  right_inv _ := by ext pt; simp

/-- Two linear codes on `ι` are equivalent by diagonal coordinate rescaling. -/
def IsDiagRescaleEquiv (codeLeft codeRight : Submodule F (ι → F)) : Prop :=
  ∃ scale : ι → Fˣ, Submodule.map (diagRescaleMap scale).toLinearMap codeLeft = codeRight

/-- Monomial linear equivalence (coordinate permutation combined with diagonal rescaling). -/
def monomialEquivMap (perm : Equiv.Perm ι) (scale : ι → Fˣ) : (ι → F) ≃ₗ[F] (ι → F) where
  toFun vec pt := (scale pt : F) * vec (perm⁻¹ pt)
  invFun vec pt := ((scale (perm pt))⁻¹ : Fˣ) * vec (perm pt)
  map_add' _ _ := by ext pt; simp [mul_add]
  map_smul' _ _ := by ext pt; simp [mul_left_comm]
  left_inv _ := by ext pt; simp
  right_inv _ := by ext pt; simp

/-- Two linear codes on `ι` are monomially equivalent. -/
def IsMonomialEquiv (codeLeft codeRight : Submodule F (ι → F)) : Prop :=
  ∃ (perm : Equiv.Perm ι) (scale : ι → Fˣ),
    Submodule.map (monomialEquivMap perm scale).toLinearMap codeLeft = codeRight

/-- Support of a codeword `vec : ι → F`. -/
noncomputable def codeSupport (vec : ι → F) : Finset ι := by
  classical
  exact Finset.univ.filter (fun pt => vec pt ≠ 0)

/-- Hamming weight of a codeword `vec : ι → F`. -/
noncomputable def hammingWeight (vec : ι → F) : ℕ :=
  (codeSupport vec).card

/-- Orthogonal complement (dual code) with respect to the standard dot product. -/
def dualCode (code : Submodule F (ι → F)) : Submodule F (ι → F) where
  carrier := {dualVec | ∀ vec ∈ code, ∑ pt : ι, dualVec pt * vec pt = 0}
  add_mem' {leftVec rightVec} hLeft hRight vec hvec := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hLeft vec hvec, hRight vec hvec, add_zero]
  zero_mem' vec _ := by simp
  smul_mem' scalar dualVec hDual vec hvec := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hDual vec hvec, mul_zero]

/-- Minimum Hamming distance of a linear code equals `dist`. -/
def HasMinDist (code : Submodule F (ι → F)) (dist : ℕ) : Prop :=
  (∀ vec ∈ code, vec ≠ 0 → dist ≤ hammingWeight vec) ∧
  (∃ vec ∈ code, vec ≠ 0 ∧ hammingWeight vec = dist)

/-- A linear code is almost MDS (AMDS) if its minimum distance equals `n - k`. -/
def IsAlmostMds (code : Submodule F (ι → F)) : Prop :=
  HasMinDist code (Fintype.card ι - Module.finrank F code)

/-- A linear code is near-MDS (NMDS) if both `code` and `dualCode code` are almost MDS. -/
def IsNearMds (code : Submodule F (ι → F)) : Prop :=
  IsAlmostMds code ∧ IsAlmostMds (dualCode code)

/-- Set of distinct supports of weight-`wt` codewords in `code`. -/
noncomputable def weightShell (code : Submodule F (ι → F)) (wt : ℕ) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter (fun supp => ∃ vec ∈ code, codeSupport vec = supp ∧ supp.card = wt)

/-- Number of blocks in `blocks` containing the subset `sub`. -/
noncomputable def blockCountContaining (blocks : Finset (Finset ι)) (sub : Finset ι) : ℕ := by
  classical
  exact (blocks.filter (fun blk => sub ⊆ blk)).card

/-- A block family `blocks` of `blockSize`-subsets of `ι` forms a simple `tVal`-design. -/
def IsTDesign (tVal blockSize : ℕ) (blocks : Finset (Finset ι)) : Prop :=
  (∀ blk ∈ blocks, blk.card = blockSize) ∧
  ∃ lam : ℕ, ∀ sub : Finset ι, sub.card = tVal →
    blockCountContaining blocks sub = lam

/-- The complete design of all `blockSize`-subsets of `ι`. -/
def IsCompleteDesign (blockSize : ℕ) (blocks : Finset (Finset ι)) : Prop :=
  blocks = Finset.powersetCard blockSize Finset.univ

/-- A nontrivial simple `tVal`-design: nonempty and not complete. -/
def IsNontrivialTDesign (tVal blockSize : ℕ) (blocks : Finset (Finset ι)) : Prop :=
  IsTDesign tVal blockSize blocks ∧ blocks.Nonempty ∧ ¬ IsCompleteDesign blockSize blocks

end CodingAndDesigns

/-- Complete classification of `6`-dimensional near-MDS codes on `PG(1, F)` over odd finite
fields `F` invariant under a monomial `PGL(2, F)`-action inducing the natural Möbius action. -/
def Claim.oddPglMonomialNearMdsDim6Classification_proved : Prop :=
  (∀ (F : Type) [Field F] [Fintype F],
    Odd (Fintype.card F) →
    ∀ (action : PglMonomialAction F) (code : Submodule F (ProjLine F → F)),
      IsPglInvariant action code →
      Module.finrank F code = 6 →
      IsNearMds code →
      Fintype.card F = 9 ∧ IsDiagRescaleEquiv code (canonicalCode9 F)) ∧
  (∀ (F : Type) [Field F] [Fintype F],
    Fintype.card F = 9 →
    Module.finrank F (canonicalCode9 F) = 6 ∧
    IsNearMds (canonicalCode9 F) ∧
    ∃ action : PglMonomialAction F, IsPglInvariant action (canonicalCode9 F))

/-- Non-existence of nontrivial `4`-designs across all weight shells of every such code and its
dual. -/
def Claim.oddPglMonomialNearMdsDim6No4Design_proved : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
    Odd (Fintype.card F) →
    ∀ (action : PglMonomialAction F) (code : Submodule F (ProjLine F → F)),
      IsPglInvariant action code →
      Module.finrank F code = 6 →
      IsNearMds code →
      ∀ wt : ℕ,
        ¬ IsNontrivialTDesign 4 wt (weightShell code wt) ∧
        ¬ IsNontrivialTDesign 4 wt (weightShell (dualCode code) wt)

universe u

/-- Universe-polymorphic uniqueness classification (Problem 1(2) of Baek–Kim). -/
def Claim.odd_pgl_invariant_dim_6_nearMds_unique : Prop :=
  ∀ {F : Type u} [Field F] [Fintype F],
    Odd (Fintype.card F) →
    ∀ (action : PglMonomialAction F) (code : Submodule F (ProjLine F → F)),
      IsPglInvariant action code →
      Module.finrank F code = 6 →
      IsNearMds code →
      Fintype.card F = 9 ∧ IsDiagRescaleEquiv code (canonicalCode9 F)

/-- Monomial-equivalence corollary of `odd_pgl_invariant_dim_6_nearMds_unique`. -/
def Claim.odd_pgl_invariant_dim_6_nearMds_unique_monomial : Prop :=
  ∀ {F : Type u} [Field F] [Fintype F],
    Odd (Fintype.card F) →
    ∀ (action : PglMonomialAction F) (code : Submodule F (ProjLine F → F)),
      IsPglInvariant action code →
      Module.finrank F code = 6 →
      IsNearMds code →
      Fintype.card F = 9 ∧ IsMonomialEquiv code (canonicalCode9 F)

/-- Existence over `𝔽_9`: whenever `|F| = 9`, `canonicalCode9 F` is a `6`-dimensional
near-MDS code invariant under a monomial `PGL(2, F)`-action inducing the natural action on
`PG(1, F)`. -/
def Claim.exists_pgl_invariant_dim_6_nearMds_over_9 : Prop :=
  ∀ {F : Type u} [Field F] [Fintype F],
    Fintype.card F = 9 →
    Module.finrank F (canonicalCode9 F) = 6 ∧
    IsNearMds (canonicalCode9 F) ∧
    ∃ action : PglMonomialAction F, IsPglInvariant action (canonicalCode9 F)

/-- Universe-polymorphic absence of nontrivial `4`-designs across all weight shells of primal
and dual codes. -/
def Claim.odd_pgl_invariant_dim_6_nearMds_no_nontrivial_4_design : Prop :=
  ∀ {F : Type u} [Field F] [Fintype F],
    Odd (Fintype.card F) →
    ∀ (action : PglMonomialAction F) (code : Submodule F (ProjLine F → F)),
      IsPglInvariant action code →
      Module.finrank F code = 6 →
      IsNearMds code →
      ∀ wt : ℕ,
        ¬ IsNontrivialTDesign 4 wt (weightShell code wt) ∧
        ¬ IsNontrivialTDesign 4 wt (weightShell (dualCode code) wt)

end TruthMines.Results.OddNearMdsPglCodes
