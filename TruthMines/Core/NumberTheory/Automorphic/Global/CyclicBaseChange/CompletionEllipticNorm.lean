/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PadicEllipticNorm
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.ArchimedeanEllipticNorm
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.AdelicAction
public import TruthMines.Core.NumberTheory.Arith.Place.BaseField
public import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.CycleNorm

/-!
# Regular elliptic norm criteria on actual number-field completions

Arthur–Clozel I §1 Lemma 1.4 (pp. 8–9) on the native `PlaceGL` groups.
The local Galois group is the decomposition subgroup via Core's
`Place.stabilizerEquiv`. The ordered norm uses the very same local
coefficient action as the adelic ordered-norm evaluation theorem,
and the scalar norm on the right is the existing `Place.normMap`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open NumberField Matrix
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Shintani

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]

private theorem orderedNorm_blocks {G : Type*} [Group G] (φ : MulAut G)
    (x : G) (r d : ℕ) :
    twistedNorm φ (r*d) x = twistedNorm (φ^r) d (twistedNorm φ r x) := by
  induction d with
  | zero => simp [twistedNorm]
  | succ d ih => rw [Nat.mul_succ,twistedNorm_add,ih,twistedNorm,pow_mul]

omit [NumberField K] [IsGalois K L] in
/-- At a split or partially split place, decompose the ambient ordered
norm into a full return block and the local ordered norm of its evaluation.
Here the chosen positive power of the global automorphism fixes the place. -/
theorem adelicGLEval_twistedNorm_blocks (σ : Gal(L/K)) (n r d : ℕ) (w : Place L)
    (hfix : w.comap (σ^r).toRingHom = w) (x : AdelicGL n L) :
    adelicGLEval n w (twistedNorm (adelicGalois n σ) (r*d) x) =
      twistedNorm (placeGalois (σ^r) n w hfix) d
        (adelicGLEval n w (twistedNorm (adelicGalois n σ) r x)) := by
  rw [orderedNorm_blocks,← map_pow]
  exact adelicGLEval_twistedNorm_fixed (σ^r) n d w hfix
    (twistedNorm (adelicGalois n σ) r x)

omit [NumberField K] [IsGalois K L] in
/-- In a first return block only the initial factor of a one-place
inclusion contributes at the chosen place. -/
theorem adelicGLEval_twistedNorm_single (σ : Gal(L/K)) (n r : ℕ) (w : Place L)
    (hr : 0 < r) (hno : ∀ j : ℕ, 0 < j → j < r → w.comap (σ^j).toRingHom ≠ w)
    (a : PlaceGL n w) :
    adelicGLEval n w (twistedNorm (adelicGalois n σ) r (placeGLEmbed n w a)) = a := by
  induction r with
  | zero => exact (Nat.not_lt_zero _ hr).elim
  | succ r ih =>
    by_cases h₀ : r = 0
    · subst r
      simp [twistedNorm]
    · rw [twistedNorm,map_mul,ih (Nat.pos_of_ne_zero h₀)
        (fun j hj hjr => hno j hj (hjr.trans (Nat.lt_succ_self _))),← map_pow,adelicGalois_eval,
        adelicGLEval_placeGLEmbed_ne n (hno r (Nat.pos_of_ne_zero h₀) (Nat.lt_succ_self _)),map_one,mul_one]

omit [NumberField K] [IsGalois K L] in
/-- The exact set of possible evaluations of the full ambient ordered
norm at a place with first return r is its genuine completion norm set.
Every local witness lifts by the actual one-place inclusion. This
identifies the chosen component, not yet the simultaneous rational
norm condition over all places of a number field. -/
theorem adelicGLEval_twistedNorm_range_iff (σ : Gal(L/K)) (n r d : ℕ) (w : Place L)
    (hr : 0 < r) (hfix : w.comap (σ^r).toRingHom = w)
    (hno : ∀ j : ℕ, 0 < j → j < r → w.comap (σ^j).toRingHom ≠ w)
    (u : PlaceGL n w) :
    (∃ a : AdelicGL n L, adelicGLEval n w (twistedNorm (adelicGalois n σ) (r*d) a) = u) ↔
    ∃ b : PlaceGL n w, twistedNorm (placeGalois (σ^r) n w hfix) d b = u := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨adelicGLEval n w (twistedNorm (adelicGalois n σ) r a),
      (adelicGLEval_twistedNorm_blocks σ n r d w hfix a).symm.trans ha⟩
  · rintro ⟨b,hb⟩
    refine ⟨placeGLEmbed n w b,?_⟩
    rw [adelicGLEval_twistedNorm_blocks σ n r d w hfix,
      adelicGLEval_twistedNorm_single σ n r w hr hno,hb]

/-- A generator of the actual decomposition subgroup induces a generator
of the Galois group of the completion extension. -/
theorem completionGenerator {v : Place K} {w : Place L}
    (h : w.comap (algebraMap K L) = v)
    (σ : MulAction.stabilizer Gal(L/K) w) (hσ : Subgroup.zpowers σ = ⊤) :
    letI := Place.mapAlgebra (algebraMap K L) h
    Subgroup.zpowers (Place.stabilizerEquiv h σ) = ⊤ := by
  let := Place.mapAlgebra (algebraMap K L) h
  let e := Place.stabilizerEquiv h
  change Subgroup.zpowers (e.toMonoidHom σ) = ⊤
  rw [← MonoidHom.map_zpowers e.toMonoidHom σ,hσ]
  exact Subgroup.map_top_of_surjective e.toMonoidHom e.surjective

/-- The field norm on actual completion matrices is precisely the ordered
product of the local action already used by adelic evaluation. -/
theorem completionCyclicNorm_eq_placeNorm {v : Place K} {w : Place L}
    (h : w.comap (algebraMap K L) = v)
    (σ : MulAction.stabilizer Gal(L/K) w) (n : ℕ) (a : PlaceGL n w) :
    letI := Place.mapAlgebra (algebraMap K L) h
    cyclicNorm (Place.stabilizerEquiv h σ) n a =
      twistedNorm (placeGalois σ.val n w (Place.stabilizer_comap σ)) (orderOf σ) a := by
  let := Place.mapAlgebra (algebraMap K L) h
  have he : glCoefficients n (Place.stabilizerEquiv h σ) =
      placeGalois σ.val n w (Place.stabilizer_comap σ) := by
    apply MulEquiv.ext
    intro g
    apply Units.ext
    ext i j
    exact Place.stabilizerEquiv_apply h σ (g i j)
  rw [cyclicNorm,(Place.stabilizerEquiv h).orderOf_eq,he]

/-- Lemma 1.4 at every finite place of a cyclic number-field extension,
using the generator of its actual decomposition subgroup. The completion
may be ramified or trivial, and the scalar norm is the native local norm. -/
theorem padicPlace_elliptic_norm_iff_det {p : ℕ} [Fact p.Prime]
    {v : PPlace K p} {w : PPlace L p} (h : w.place.comap (algebraMap K L) = v.place)
    (σ : MulAction.stabilizer Gal(L/K) w.place) (hσ : Subgroup.zpowers σ = ⊤)
    {n : ℕ} (u : PlaceGL n v.place) (hu : Irreducible u.val.charpoly) :
    (∃ a : PlaceGL n w.place,
      twistedNorm (placeGalois σ.val n w.place (Place.stabilizer_comap σ)) (orderOf σ) a =
        GeneralLinearGroup.map (Place.map (algebraMap K L) h) u) ↔
    ∃ y : w.place.Completionˣ, (Place.normMap h y).val = u.val.det := by
  let := Place.mapAlgebra (algebraMap K L) h
  let := Place.mapAlgebra_isGalois h
  let := PPlace.map_tower (algebraMap K L) h
  simp_rw [← completionCyclicNorm_eq_placeNorm h σ n]
  exact PadicEllipticNorm.elliptic_exact_norm_iff_det (p:=p) u hu
    (Place.stabilizerEquiv h σ) (completionGenerator h σ hσ)

/-- The same determinant criterion on native real/complex completions
at every infinite place. -/
theorem infinityPlace_elliptic_norm_iff_det
    {v : InfinitePlace K} {w : InfinitePlace L}
    (h : (Place.inf w).comap (algebraMap K L) = Place.inf v)
    (σ : MulAction.stabilizer Gal(L/K) (Place.inf w)) (hσ : Subgroup.zpowers σ = ⊤)
    {n : ℕ} (u : PlaceGL n (Place.inf v)) (hu : Irreducible u.val.charpoly) :
    (∃ a : PlaceGL n (Place.inf w),
      twistedNorm (placeGalois σ.val n (Place.inf w) (Place.stabilizer_comap σ)) (orderOf σ) a =
        GeneralLinearGroup.map (Place.map (algebraMap K L) h) u) ↔
    ∃ y : (Place.inf w).Completionˣ, (Place.normMap h y).val = u.val.det := by
  let := Place.mapAlgebra (algebraMap K L) h
  let := Place.mapAlgebra_isGalois h
  let := Place.Infinity.map_tower h
  simp_rw [← completionCyclicNorm_eq_placeNorm h σ n]
  exact ArchimedeanEllipticNorm.elliptic_exact_norm_iff_det u hu
    (Place.stabilizerEquiv h σ) (completionGenerator h σ hσ)

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
