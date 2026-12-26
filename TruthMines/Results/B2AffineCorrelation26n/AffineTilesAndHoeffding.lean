module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Finset.Sort
public import TruthMines.Results.B2AffineCorrelation26n.Statement

/-!
# Unitriangular Affine Tiles, Discrete Hoeffding MGF Bound, and Extractor Transfer

Self-contained algebraic and analytic engine for `TruthMines.Results.B2AffineCorrelation26n`:

1. **Unitriangular affine-equation systems (`AffineEq`, `Unitriangular`, `tileOfUnitriangular`)**:
   back-substitution builds an explicit injective `AffineSubspaceTile n` of dimension
   `n - eqs.length` and mass `2^{-eqs.length}` whose point set is `{x ∈ 𝔽₂ⁿ | ∀ eq ∈ eqs, eq.Sat x}`.
2. **Pure-real discrete Hoeffding MGF bound (`finite_hoeffding_step`)**:
   convexity of `Real.exp` and second-derivative positivity of the cumulant potential prove
   `∑ p_ℓ exp(t y_ℓ) ≤ exp(t² (b - a)² / 8)` for every discrete step distribution on `[a, b]`
   (`a < 0 < b`) of nonpositive mean.
3. **Affine-extractor correlation transfer (`extractor_correlation_of_partition`)**:
   derives `Claim.b2_affineExtractor_correlation_bound_26n` directly from
   `Claim.b2_pureAffine_subspace_partition_26n` by slicing good tiles of dimension `≥ d` into
   `d`-dimensional cosets.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.B2AffineCorrelation26n

open scoped BigOperators
open TruthMines.Results.PvsNPCircuitReductions

/-! ## Section 1: Basic `ZMod 2` and `AffineSubspaceTile` Properties -/

lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 :=
  match z with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

lemma card_vec_zmod2 (m : ℕ) : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
  simp

lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide

lemma zmod2_vec_add_self {m : ℕ} (v : Fin m → ZMod 2) : v + v = 0 := by
  ext i
  exact zmod2_add_self (v i)

lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

namespace AffineSubspaceTile

lemma point_injective {n : ℕ} (T : AffineSubspaceTile n) :
    Function.Injective T.point := by
  intro u₁ u₂ h
  apply T.dir_injective
  have h' : T.shift + T.dir u₁ = T.shift + T.dir u₂ := h
  exact add_left_cancel h'

lemma card_points {n : ℕ} (T : AffineSubspaceTile n) :
    T.points.card = 2 ^ T.dim := by
  unfold points
  rw [Finset.card_image_of_injective _ T.point_injective, Finset.card_univ, card_vec_zmod2]

lemma sum_points {n : ℕ} (T : AffineSubspaceTile n) (g : (Fin n → ZMod 2) → ℝ) :
    (∑ x ∈ T.points, g x) = ∑ u : Fin T.dim → ZMod 2, g (T.point u) := by
  unfold points
  exact Finset.sum_image fun _ _ _ _ h => T.point_injective h

lemma mass_nonneg {n : ℕ} (T : AffineSubspaceTile n) : 0 ≤ T.mass := by
  unfold mass
  positivity

end AffineSubspaceTile

/-! ## Section 2: Unitriangular Affine Systems and Back-Substitution Tiles -/

/-- A single affine equation `x(lhs) = (∑_{j ∈ rhs} x(j)) + cst` over `𝔽₂ⁿ`. -/
structure AffineEq (n : ℕ) where
  lhs : Fin n
  rhs : Finset (Fin n)
  cst : ZMod 2

namespace AffineEq

/-- Satisfaction of `eq : AffineEq n` at `x : Fin n → ZMod 2`. -/
def Sat {n : ℕ} (eq : AffineEq n) (x : Fin n → ZMod 2) : Prop :=
  x eq.lhs = (∑ j ∈ eq.rhs, x j) + eq.cst

/-- Back-substitution update `x ↦ x[lhs := (∑_{j ∈ rhs} x(j)) + cst]`. -/
def apply {n : ℕ} (eq : AffineEq n) (x : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  Function.update x eq.lhs ((∑ j ∈ eq.rhs, x j) + eq.cst)

/-- Homogeneous linear part `x ↦ x[lhs := ∑_{j ∈ rhs} x(j)]`. -/
def applyHomog {n : ℕ} (eq : AffineEq n) (x : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  Function.update x eq.lhs (∑ j ∈ eq.rhs, x j)

lemma applyHomog_add {n : ℕ} (eq : AffineEq n) (x y : Fin n → ZMod 2) :
    eq.applyHomog (x + y) = eq.applyHomog x + eq.applyHomog y := by
  ext k
  unfold applyHomog
  by_cases hk : k = eq.lhs
  · subst hk
    simp [Finset.sum_add_distrib]
  · simp [Function.update_of_ne hk]

lemma applyHomog_smul {n : ℕ} (eq : AffineEq n) (c : ZMod 2) (x : Fin n → ZMod 2) :
    eq.applyHomog (c • x) = c • eq.applyHomog x := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · ext k
    unfold applyHomog
    by_cases hk : k = eq.lhs <;> simp [hk]
  · simp

/-- `eq.applyHomog` as a `ZMod 2`-linear endomorphism of `Fin n → ZMod 2`. -/
def homogLinearMap {n : ℕ} (eq : AffineEq n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun := eq.applyHomog
  map_add' := eq.applyHomog_add
  map_smul' := eq.applyHomog_smul

lemma apply_eq_add_homog {n : ℕ} (eq : AffineEq n) (b v : Fin n → ZMod 2) :
    eq.apply (b + v) = eq.apply b + eq.applyHomog v := by
  ext k
  unfold apply applyHomog
  by_cases hk : k = eq.lhs
  · subst hk
    simp only [Function.update_self, Pi.add_apply, Finset.sum_add_distrib]
    ring
  · simp [Function.update_of_ne hk]

lemma sat_apply {n : ℕ} (eq : AffineEq n) (hnot : eq.lhs ∉ eq.rhs) (x : Fin n → ZMod 2) :
    eq.Sat (eq.apply x) := by
  unfold Sat apply
  rw [Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjne : j ≠ eq.lhs := fun h => hnot (h ▸ hj)
  exact (Function.update_of_ne hjne _ _).symm

lemma sat_congr {n : ℕ} (eq : AffineEq n) {x y : Fin n → ZMod 2}
    (hlhs : x eq.lhs = y eq.lhs) (hrhs : ∀ j ∈ eq.rhs, x j = y j) :
    eq.Sat x ↔ eq.Sat y := by
  unfold Sat
  rw [hlhs, Finset.sum_congr rfl fun j hj => hrhs j hj]

end AffineEq

/-- Chronological unitriangularity of a list of affine equations: each equation's `lhs` does not
appear in its own `rhs`, nor as `lhs` or in `rhs` of any subsequent equation. -/
inductive Unitriangular {n : ℕ} : List (AffineEq n) → Prop
  | nil : Unitriangular []
  | cons {eq : AffineEq n} {rest : List (AffineEq n)}
      (hself : eq.lhs ∉ eq.rhs)
      (hfresh : ∀ eq' ∈ rest, eq'.lhs ≠ eq.lhs ∧ eq.lhs ∉ eq'.rhs)
      (hrest : Unitriangular rest) :
      Unitriangular (eq :: rest)

/-- Set of bound left-hand-side variables of `eqs`. -/
def boundVars {n : ℕ} (eqs : List (AffineEq n)) : Finset (Fin n) :=
  (eqs.map AffineEq.lhs).toFinset

/-- Right-to-left affine back-substitution of `eqs`. -/
def backSub {n : ℕ} (eqs : List (AffineEq n)) (base : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  eqs.foldr AffineEq.apply base

/-- Homogeneous linear part of `backSub eqs` as a `ZMod 2`-linear map. -/
def backSubLinear {n : ℕ} :
    List (AffineEq n) → ((Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
  | [] => LinearMap.id
  | eq :: rest => eq.homogLinearMap.comp (backSubLinear rest)

lemma backSub_add_linear {n : ℕ} (eqs : List (AffineEq n)) (b v : Fin n → ZMod 2) :
    backSub eqs (b + v) = backSub eqs b + backSubLinear eqs v := by
  induction eqs with
  | nil => rfl
  | cons eq rest ih =>
      change eq.apply (backSub rest (b + v)) =
        eq.apply (backSub rest b) + eq.applyHomog (backSubLinear rest v)
      rw [ih]
      exact eq.apply_eq_add_homog _ _

lemma not_mem_boundVars_of_fresh {n : ℕ} {i : Fin n} {rest : List (AffineEq n)}
    (hfresh : ∀ eq' ∈ rest, eq'.lhs ≠ i ∧ i ∉ eq'.rhs) :
    i ∉ boundVars rest := by
  simp only [boundVars, List.mem_toFinset, List.mem_map]
  rintro ⟨eq', heq', rfl⟩
  exact (hfresh eq' heq').1 rfl

lemma card_boundVars {n : ℕ} {eqs : List (AffineEq n)} (hu : Unitriangular eqs) :
    (boundVars eqs).card = eqs.length := by
  induction hu with
  | nil => simp [boundVars]
  | @cons eq rest hself hfresh hrest ih =>
      have hni : eq.lhs ∉ boundVars rest := not_mem_boundVars_of_fresh hfresh
      have hins : boundVars (eq :: rest) = insert eq.lhs (boundVars rest) := by
        simp [boundVars]
      rw [hins, Finset.card_insert_of_notMem hni, ih, List.length_cons]

lemma Unitriangular.length_le {n : ℕ} {eqs : List (AffineEq n)} (hu : Unitriangular eqs) :
    eqs.length ≤ n := by
  rw [← card_boundVars hu]
  exact (boundVars eqs).card_le_univ.trans (by simp)

lemma backSub_eq_on_compl {n : ℕ} (eqs : List (AffineEq n)) (base : Fin n → ZMod 2)
    {k : Fin n} (hk : k ∉ boundVars eqs) :
    backSub eqs base k = base k := by
  induction eqs with
  | nil => rfl
  | cons eq rest ih =>
      have hne : k ≠ eq.lhs := by
        intro h
        apply hk
        simp [boundVars, h]
      have hk' : k ∉ boundVars rest := by
        intro h
        apply hk
        simp only [boundVars, List.map_cons, List.toFinset_cons, Finset.mem_insert]
        exact Or.inr h
      simp only [backSub, List.foldr_cons, AffineEq.apply, Function.update_of_ne hne]
      exact ih hk'

lemma backSubLinear_eq_on_compl {n : ℕ} (eqs : List (AffineEq n)) (v : Fin n → ZMod 2)
    {k : Fin n} (hk : k ∉ boundVars eqs) :
    backSubLinear eqs v k = v k := by
  have h0 := backSub_add_linear eqs 0 v
  rw [zero_add] at h0
  have h1 := congrFun h0 k
  simp only [Pi.add_apply] at h1
  rw [backSub_eq_on_compl eqs v hk, backSub_eq_on_compl eqs 0 hk, Pi.zero_apply, zero_add] at h1
  exact h1.symm

lemma backSub_sat_all {n : ℕ} {eqs : List (AffineEq n)} (hu : Unitriangular eqs)
    (base : Fin n → ZMod 2) :
    ∀ eq1 ∈ eqs, eq1.Sat (backSub eqs base) := by
  induction hu with
  | nil => intro _ h; cases h
  | @cons eq0 rest hself hfresh hrest ih =>
      intro eq' heq'
      simp only [backSub, List.foldr_cons]
      rcases List.mem_cons.mp heq' with rfl | hmem
      · exact AffineEq.sat_apply eq' hself _
      · have hprev := ih eq' hmem
        obtain ⟨hlne, hrnot⟩ := hfresh eq' hmem
        refine (AffineEq.sat_congr eq' ?_ ?_).mp hprev
        · exact (Function.update_of_ne hlne _ _).symm
        · intro j hj
          have hjne : j ≠ eq0.lhs := fun h => hrnot (h ▸ hj)
          exact (Function.update_of_ne hjne _ _).symm

private lemma backSub_update_unused {n : ℕ} (eqs : List (AffineEq n))
    (base : Fin n → ZMod 2) (i : Fin n) (val : ZMod 2)
    (hfresh : ∀ eq' ∈ eqs, eq'.lhs ≠ i ∧ i ∉ eq'.rhs) :
    ∀ {k : Fin n}, k ≠ i →
      backSub eqs base k = backSub eqs (Function.update base i val) k := by
  induction eqs with
  | nil =>
      intro k hkne
      simp [backSub, Function.update_of_ne hkne]
  | cons eq1 rest1 ih1 =>
      intro k hkne
      have h1_not : i ∉ eq1.rhs := (hfresh eq1 (List.mem_cons_self ..)).2
      have hf_sub : ∀ eq' ∈ rest1, eq'.lhs ≠ i ∧ i ∉ eq'.rhs :=
        fun eq' h => hfresh eq' (List.mem_cons_of_mem _ h)
      simp only [backSub, List.foldr_cons, AffineEq.apply]
      by_cases hk1 : k = eq1.lhs
      · subst hk1
        simp only [Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : j ≠ i := fun h => h1_not (h ▸ hj)
        exact ih1 hf_sub hjne
      · simp only [Function.update_of_ne hk1]
        exact ih1 hf_sub hkne

lemma backSub_eq_self_of_sat {n : ℕ} {eqs : List (AffineEq n)} (hu : Unitriangular eqs)
    {x base : Fin n → ZMod 2}
    (hsat : ∀ eq ∈ eqs, eq.Sat x)
    (hfree : ∀ k : Fin n, k ∉ boundVars eqs → base k = x k) :
    backSub eqs base = x := by
  induction hu generalizing base with
  | nil =>
      ext k
      exact hfree k (by simp [boundVars])
  | @cons eq rest hself hfresh hrest ih =>
      have hsat_rest : ∀ eq' ∈ rest, eq'.Sat x := fun eq' h => hsat eq' (List.mem_cons_of_mem _ h)
      have hfree_rest :
          ∀ k : Fin n, k ∉ boundVars rest →
            (Function.update base eq.lhs (x eq.lhs)) k = x k := by
        intro k hk
        by_cases hkeq : k = eq.lhs
        · subst hkeq; simp
        · rw [Function.update_of_ne hkeq]
          refine hfree k ?_
          simp only [boundVars, List.map_cons, List.toFinset_cons, Finset.mem_insert, not_or]
          exact ⟨hkeq, hk⟩
      have h_rest_agree : ∀ k : Fin n, k ≠ eq.lhs → backSub rest base k = x k := by
        intro k hkne
        rw [backSub_update_unused rest base eq.lhs (x eq.lhs) hfresh hkne]
        exact congrFun (ih hsat_rest hfree_rest) k
      simp only [backSub, List.foldr_cons, AffineEq.apply]
      ext k
      by_cases hkeq : k = eq.lhs
      · subst hkeq
        rw [Function.update_self]
        have heq_sat : x eq.lhs = (∑ j ∈ eq.rhs, x j) + eq.cst := hsat eq (List.mem_cons_self ..)
        rw [heq_sat]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : j ≠ eq.lhs := fun h => hself (h ▸ hj)
        exact h_rest_agree j hjne
      · rw [Function.update_of_ne hkeq]
        exact h_rest_agree k hkeq

/-- Free variables `Finset.univ \ boundVars eqs` of a unitriangular list `eqs`. -/
def freeVars {n : ℕ} (eqs : List (AffineEq n)) : Finset (Fin n) :=
  Finset.univ \ boundVars eqs

lemma card_freeVars {n : ℕ} {eqs : List (AffineEq n)} (hu : Unitriangular eqs) :
    (freeVars eqs).card = n - eqs.length := by
  unfold freeVars
  rw [Finset.card_sdiff, Finset.inter_univ, card_boundVars hu, Finset.card_univ, Fintype.card_fin]

/-- Zero-extension linear map `(Fin (n - eqs.length) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)`
placing coordinates along `freeVars eqs` via `Finset.orderEmbOfFin`. -/
noncomputable def freeExtendLinear {n : ℕ} {eqs : List (AffineEq n)} (hu : Unitriangular eqs) :
    (Fin (n - eqs.length) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) := by
  let emb := (freeVars eqs).orderEmbOfFin (card_freeVars hu)
  refine
    { toFun := fun u k =>
        ∑ j : Fin (n - eqs.length), if emb j = k then u j else 0
      map_add' := fun u v => by
        ext k
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      map_smul' := fun c u => by
        ext k
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring }

lemma freeExtendLinear_apply_emb {n : ℕ} {eqs : List (AffineEq n)} (hu : Unitriangular eqs)
    (u : Fin (n - eqs.length) → ZMod 2) (j : Fin (n - eqs.length)) :
    freeExtendLinear hu u ((freeVars eqs).orderEmbOfFin (card_freeVars hu) j) = u j := by
  let emb := (freeVars eqs).orderEmbOfFin (card_freeVars hu)
  change (∑ i : Fin (n - eqs.length), if emb i = emb j then u i else 0) = u j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : emb i ≠ emb j := fun h => hij (emb.injective h)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ j)).elim

lemma freeExtendLinear_eq_on_freeVars {n : ℕ} {eqs : List (AffineEq n)} (hu : Unitriangular eqs)
    (x : Fin n → ZMod 2) {k : Fin n} (hk : k ∈ freeVars eqs) :
    freeExtendLinear hu (fun j => x ((freeVars eqs).orderEmbOfFin (card_freeVars hu) j)) k = x k := by
  let emb := (freeVars eqs).orderEmbOfFin (card_freeVars hu)
  have hk_range : k ∈ Set.range emb := by
    rw [Finset.range_orderEmbOfFin]
    exact hk
  rcases hk_range with ⟨j, rfl⟩
  exact freeExtendLinear_apply_emb hu _ j

/-- Canonical `AffineSubspaceTile n` of dimension `n - eqs.length` associated to a unitriangular
affine-equation system `eqs`. -/
noncomputable def tileOfUnitriangular {n : ℕ} (eqs : List (AffineEq n)) (hu : Unitriangular eqs) :
    AffineSubspaceTile n where
  dim := n - eqs.length
  shift := backSub eqs 0
  dir := (backSubLinear eqs).comp (freeExtendLinear hu)
  dir_injective := by
    intro u₁ u₂ h
    ext j
    let emb := (freeVars eqs).orderEmbOfFin (card_freeVars hu)
    have hmem : emb j ∈ freeVars eqs := Finset.orderEmbOfFin_mem (freeVars eqs) (card_freeVars hu) j
    have hnot : emb j ∉ boundVars eqs := (Finset.mem_sdiff.mp hmem).2
    have hval := congrFun h (emb j)
    simp only [LinearMap.comp_apply] at hval
    rw [backSubLinear_eq_on_compl eqs _ hnot, backSubLinear_eq_on_compl eqs _ hnot,
      freeExtendLinear_apply_emb hu u₁ j, freeExtendLinear_apply_emb hu u₂ j] at hval
    exact hval

@[simp]
lemma tileOfUnitriangular_dim {n : ℕ} (eqs : List (AffineEq n)) (hu : Unitriangular eqs) :
    (tileOfUnitriangular eqs hu).dim = n - eqs.length := rfl

lemma tileOfUnitriangular_point_eq {n : ℕ} (eqs : List (AffineEq n)) (hu : Unitriangular eqs)
    (u : Fin (n - eqs.length) → ZMod 2) :
    (tileOfUnitriangular eqs hu).point u = backSub eqs (freeExtendLinear hu u) := by
  unfold AffineSubspaceTile.point tileOfUnitriangular
  dsimp
  have h := backSub_add_linear eqs 0 (freeExtendLinear hu u)
  rw [zero_add] at h
  exact h.symm

lemma sat_of_point_tileOfUnitriangular {n : ℕ} (eqs : List (AffineEq n)) (hu : Unitriangular eqs)
    (u : Fin (tileOfUnitriangular eqs hu).dim → ZMod 2) :
    ∀ eq ∈ eqs, eq.Sat ((tileOfUnitriangular eqs hu).point u) := by
  have hpt : (tileOfUnitriangular eqs hu).point u = backSub eqs (freeExtendLinear hu u) :=
    tileOfUnitriangular_point_eq eqs hu u
  rw [hpt]
  exact backSub_sat_all hu _

lemma mem_points_tileOfUnitriangular_iff {n : ℕ} (eqs : List (AffineEq n)) (hu : Unitriangular eqs)
    (x : Fin n → ZMod 2) :
    x ∈ (tileOfUnitriangular eqs hu).points ↔ ∀ eq ∈ eqs, eq.Sat x := by
  constructor
  · intro hx
    unfold AffineSubspaceTile.points at hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact sat_of_point_tileOfUnitriangular eqs hu u
  · intro hsat
    unfold AffineSubspaceTile.points
    refine Finset.mem_image.mpr ?_
    let emb := (freeVars eqs).orderEmbOfFin (card_freeVars hu)
    let u : Fin (n - eqs.length) → ZMod 2 := fun j => x (emb j)
    refine ⟨u, Finset.mem_univ _, ?_⟩
    rw [tileOfUnitriangular_point_eq]
    refine backSub_eq_self_of_sat hu hsat fun k hk => ?_
    have hk_free : k ∈ freeVars eqs := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
    exact freeExtendLinear_eq_on_freeVars hu x hk_free

lemma mass_tileOfUnitriangular {n : ℕ} (eqs : List (AffineEq n)) (hu : Unitriangular eqs) :
    (tileOfUnitriangular eqs hu).mass = ((2 : ℝ)⁻¹) ^ eqs.length := by
  have hle : eqs.length ≤ n := hu.length_le
  unfold AffineSubspaceTile.mass
  rw [tileOfUnitriangular_dim]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - eqs.length) * (2 : ℝ) ^ eqs.length := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hpos1 : (2 : ℝ) ^ (n - eqs.length) ≠ 0 := by positivity
  have hpos2 : (2 : ℝ) ^ eqs.length ≠ 0 := by positivity
  rw [hpow, inv_pow]
  field_simp [hpos1, hpos2]

/-! ## Section 3: Pure-Real Discrete Hoeffding MGF Bound -/

/-- Cumulant upper bound `log (1 - p + p e^u) ≤ p u + u² / 8` (equivalently
`(1 - p + p e^u) e^{-p u} ≤ e^{u² / 8}`) for `p ∈ [0, 1]` and `u ≥ 0`. -/
private lemma hoeffding_cumulant_bound {p u : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu : 0 ≤ u) :
    (1 - p + p * Real.exp u) * Real.exp (-p * u) ≤ Real.exp (u ^ 2 / 8) := by
  by_cases hp_zero : p = 0
  · subst hp_zero
    simp only [sub_zero, zero_mul, add_zero, neg_zero, Real.exp_zero, mul_one]
    exact Real.one_le_exp (by positivity)
  by_cases hp_one : p = 1
  · subst hp_one
    simp only [sub_self, one_mul, zero_add, neg_one_mul]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact Real.one_le_exp (by positivity)
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
  have hp_lt : p < 1 := lt_of_le_of_ne hp1 hp_one
  let D : ℝ → ℝ := fun x => 1 - p + p * Real.exp x
  have hD_pos : ∀ x : ℝ, 0 < D x := fun x => by
    have hexp : 0 < Real.exp x := Real.exp_pos x
    nlinarith
  let g : ℝ → ℝ := fun x => x ^ 2 / 8 + p * x - Real.log (D x)
  let g1 : ℝ → ℝ := fun x => x / 4 + p - (p * Real.exp x) / D x
  let g2 : ℝ → ℝ := fun x =>
    1 / 4 - ((p * Real.exp x) / D x) * (1 - (p * Real.exp x) / D x)
  have hderiv_D : ∀ x : ℝ, HasDerivAt D (p * Real.exp x) x := fun x => by
    have h1 : HasDerivAt (fun y => p * Real.exp y) (p * Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).const_mul p
    simpa [D] using h1.const_add (1 - p)
  have hderiv_g : ∀ x : ℝ, HasDerivAt g (g1 x) x := fun x => by
    have h_quad : HasDerivAt (fun y : ℝ => y ^ 2 / 8 + p * y) (x / 4 + p) x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 8) (x / 4) x := by
        convert ((hasDerivAt_pow 2 x).div_const (8 : ℝ)) using 1
        ring
      have hlin : HasDerivAt (fun y : ℝ => p * y) p x := by
        simpa using (hasDerivAt_id x).const_mul p
      exact hsq.add hlin
    have h_log : HasDerivAt (fun y : ℝ => Real.log (D y)) ((p * Real.exp x) / D x) x :=
      (hderiv_D x).log (ne_of_gt (hD_pos x))
    exact h_quad.sub h_log
  have hderiv_g1 : ∀ x : ℝ, HasDerivAt g1 (g2 x) x := fun x => by
    have h_lin : HasDerivAt (fun y : ℝ => y / 4 + p) (1 / 4) x := by
      simpa using ((hasDerivAt_id x).div_const (4 : ℝ)).add_const p
    have h_num : HasDerivAt (fun y : ℝ => p * Real.exp y) (p * Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).const_mul p
    have h_quot : HasDerivAt (fun y : ℝ => (p * Real.exp y) / D y)
        (((p * Real.exp x) * D x - (p * Real.exp x) * (p * Real.exp x)) / (D x) ^ 2) x :=
      h_num.div (hderiv_D x) (ne_of_gt (hD_pos x))
    convert h_lin.sub h_quot using 1
    unfold g2
    have hDne : D x ≠ 0 := ne_of_gt (hD_pos x)
    field_simp [hDne]
  have hg2_nonneg : ∀ x : ℝ, 0 ≤ g2 x := fun x => by
    unfold g2
    set q := (p * Real.exp x) / D x
    have hsq : 0 ≤ (q - 1 / 2) ^ 2 := sq_nonneg (q - 1 / 2)
    linarith
  have hg1_mono : Monotone g1 :=
    monotone_of_deriv_nonneg (fun x => (hderiv_g1 x).differentiableAt)
      (fun x => by rw [(hderiv_g1 x).deriv]; exact hg2_nonneg x)
  have hg1_zero : g1 0 = 0 := by
    unfold g1 D
    simp only [Real.exp_zero, mul_one, zero_div, zero_add]
    have h1 : 1 - p + p = 1 := sub_add_cancel 1 p
    rw [h1, div_one, sub_self]
  have hg1_nonneg : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g1 x := fun x hx => by
    rw [← hg1_zero]
    exact hg1_mono hx
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv_g x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv_g x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hderiv_g x).deriv]
        exact hg1_nonneg x (interior_subset hx))
  have hg_zero : g 0 = 0 := by
    unfold g D
    simp
  have hg_u : 0 ≤ g u := by
    rw [← hg_zero]
    exact hg_mono (le_refl (0 : ℝ)) hu hu
  have hlog_le : Real.log (D u) ≤ u ^ 2 / 8 + p * u := by
    unfold g at hg_u
    linarith
  have hexp_le : D u ≤ Real.exp (u ^ 2 / 8 + p * u) := by
    rw [← Real.exp_log (hD_pos u)]
    exact Real.exp_le_exp.mpr hlog_le
  calc
    D u * Real.exp (-p * u)
      ≤ Real.exp (u ^ 2 / 8 + p * u) * Real.exp (-p * u) :=
        mul_le_mul_of_nonneg_right hexp_le (Real.exp_nonneg _)
    _ = Real.exp (u ^ 2 / 8) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- Exponential chord bound on `[a, b]` (`a < b`) for `t ≥ 0`. -/
private lemma exp_mul_le_chord {a b t y : ℝ} (hab : a < b) (hy0 : a ≤ y) (hy1 : y ≤ b) :
    Real.exp (t * y) ≤
      ((b - y) / (b - a)) * Real.exp (t * a) + ((y - a) / (b - a)) * Real.exp (t * b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let u := (b - y) / (b - a)
  let v := (y - a) / (b - a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hy1) hba.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hy0) hba.le
  have huv : u + v = 1 := by
    dsimp [u, v]
    field_simp [hba.ne']
    ring
  have hcomb : u * (t * a) + v * (t * b) = t * y := by
    dsimp [u, v]
    field_simp [hba.ne']
    ring
  rw [← hcomb]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv

/-- **Discrete Hoeffding Step Bound**: for any finite list of `(p_ℓ, y_ℓ)` pairs with `p_ℓ ≥ 0`,
`∑ p_ℓ = 1`, `y_ℓ ∈ [a, b]` (`a < 0 < b`), `∑ p_ℓ y_ℓ ≤ 0`, and `t ≥ 0`,
`∑ p_ℓ exp(t y_ℓ) ≤ exp(t² (b - a)² / 8)`. -/
theorem finite_hoeffding_step {a b t : ℝ} (ha : a < 0) (hb : 0 < b) (ht : 0 ≤ t)
    (items : List (ℝ × ℝ))
    (hbounds : ∀ py ∈ items, 0 ≤ py.1 ∧ a ≤ py.2 ∧ py.2 ≤ b)
    (hprob : (items.map Prod.fst).sum = 1)
    (hmean : (items.map fun py => py.1 * py.2).sum ≤ 0) :
    (items.map fun py => py.1 * Real.exp (t * py.2)).sum ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  have hab : a < b := ha.trans hb
  have hba : 0 < b - a := sub_pos.mpr hab
  have h_list_map_le :
      ∀ (L : List (ℝ × ℝ)),
        (∀ py ∈ L, 0 ≤ py.1 ∧ a ≤ py.2 ∧ py.2 ≤ b) →
        (L.map fun py => py.1 * Real.exp (t * py.2)).sum ≤
          ((b * (L.map Prod.fst).sum - (L.map fun py => py.1 * py.2).sum) / (b - a)) *
              Real.exp (t * a) +
            (((L.map fun py => py.1 * py.2).sum - a * (L.map Prod.fst).sum) / (b - a)) *
              Real.exp (t * b) := by
    intro L hL
    induction L with
    | nil => simp
    | cons py rest ih =>
        obtain ⟨hp, hy0, hy1⟩ := hL py (List.mem_cons_self ..)
        have hrest := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
        have hpy := mul_le_mul_of_nonneg_left (exp_mul_le_chord hab hy0 hy1 (t := t)) hp
        simp only [List.map_cons, List.sum_cons]
        have hlin_eq :
            py.1 * (((b - py.2) / (b - a)) * Real.exp (t * a) +
                ((py.2 - a) / (b - a)) * Real.exp (t * b)) +
              (((b * (rest.map Prod.fst).sum - (rest.map fun q => q.1 * q.2).sum) / (b - a)) *
                  Real.exp (t * a) +
                (((rest.map fun q => q.1 * q.2).sum - a * (rest.map Prod.fst).sum) / (b - a)) *
                  Real.exp (t * b)) =
            ((b * (py.1 + (rest.map Prod.fst).sum) -
                  (py.1 * py.2 + (rest.map fun q => q.1 * q.2).sum)) / (b - a)) *
                Real.exp (t * a) +
              (((py.1 * py.2 + (rest.map fun q => q.1 * q.2).sum) -
                  a * (py.1 + (rest.map Prod.fst).sum)) / (b - a)) *
                Real.exp (t * b) := by
          field_simp [hba.ne']
          ring
        linarith
  have h1 := h_list_map_le items hbounds
  rw [hprob, mul_one, mul_one] at h1
  set μ := (items.map fun py => py.1 * py.2).sum
  let p : ℝ := (-a) / (b - a)
  have hp0 : 0 ≤ p := div_nonneg (neg_nonneg.mpr ha.le) hba.le
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one hba]
    linarith
  have hexp_le : Real.exp (t * a) ≤ Real.exp (t * b) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab.le ht)
  have h2 :
      ((b - μ) / (b - a)) * Real.exp (t * a) + ((μ - a) / (b - a)) * Real.exp (t * b) ≤
        (1 - p) * Real.exp (t * a) + p * Real.exp (t * b) := by
    have hdiff :
        ((1 - p) * Real.exp (t * a) + p * Real.exp (t * b)) -
          (((b - μ) / (b - a)) * Real.exp (t * a) + ((μ - a) / (b - a)) * Real.exp (t * b)) =
        ((-μ) / (b - a)) * (Real.exp (t * b) - Real.exp (t * a)) := by
      dsimp [p]
      field_simp [hba.ne']
      ring
    have h_nonneg : 0 ≤ ((-μ) / (b - a)) * (Real.exp (t * b) - Real.exp (t * a)) :=
      mul_nonneg (div_nonneg (neg_nonneg.mpr hmean) hba.le) (sub_nonneg.mpr hexp_le)
    linarith
  let u : ℝ := t * (b - a)
  have hu : 0 ≤ u := mul_nonneg ht hba.le
  have h_id :
      (1 - p) * Real.exp (t * a) + p * Real.exp (t * b) =
        (1 - p + p * Real.exp u) * Real.exp (-p * u) := by
    have hpu : -p * u = t * a := by
      dsimp [p, u]
      field_simp [hba.ne']
    have hpu2 : u + (-p * u) = t * b := by
      rw [hpu]
      dsimp [u]
      ring
    calc
      (1 - p) * Real.exp (t * a) + p * Real.exp (t * b)
        = (1 - p) * Real.exp (-p * u) + p * Real.exp (u + (-p * u)) := by rw [← hpu, ← hpu2]
      _ = (1 - p) * Real.exp (-p * u) + p * (Real.exp u * Real.exp (-p * u)) := by
          rw [Real.exp_add]
      _ = (1 - p + p * Real.exp u) * Real.exp (-p * u) := by ring
  have h3 := hoeffding_cumulant_bound hp0 hp1 hu
  have hu_sq : u ^ 2 / 8 = t ^ 2 * (b - a) ^ 2 / 8 := by
    dsimp [u]
    ring
  rw [hu_sq] at h3
  linarith

/-! ## Section 4: Partition Summation and Affine-Extractor Correlation Transfer -/

private lemma list_filter_mem_points_sum {n : ℕ} (L : List (AffineSubspaceTile n))
    (g : (Fin n → ZMod 2) → ℝ) :
    (L.map fun T => ∑ u : Fin T.dim → ZMod 2, g (T.point u)).sum =
      ∑ x : Fin n → ZMod 2, ((L.filter fun T => x ∈ T.points).length : ℝ) * g x := by
  induction L with
  | nil => simp
  | cons T rest ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      rw [← T.sum_points g]
      have hT : (∑ x ∈ T.points, g x) = ∑ x : Fin n → ZMod 2, if x ∈ T.points then g x else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext x
        simp
      rw [hT, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ T.points
      · simp [hx, add_mul, one_mul]
        ring
      · simp [hx]

lemma disjoint_partition_sum_eq {n : ℕ} {good bad : List (AffineSubspaceTile n)}
    (hpart : IsDisjointAffinePartition good bad) (g : (Fin n → ZMod 2) → ℝ) :
    (∑ x : Fin n → ZMod 2, g x) =
      (good.map fun T => ∑ u : Fin T.dim → ZMod 2, g (T.point u)).sum +
        (bad.map fun T => ∑ u : Fin T.dim → ZMod 2, g (T.point u)).sum := by
  rw [← List.sum_append, ← List.map_append, list_filter_mem_points_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hpart x, Nat.cast_one, one_mul]

lemma disjoint_partition_mass_sum_eq_one {n : ℕ} {good bad : List (AffineSubspaceTile n)}
    (hpart : IsDisjointAffinePartition good bad) :
    (good.map AffineSubspaceTile.mass).sum + (bad.map AffineSubspaceTile.mass).sum = 1 := by
  have h1 := disjoint_partition_sum_eq hpart (fun _ => (1 : ℝ))
  have h_univ : (∑ _x : Fin n → ZMod 2, (1 : ℝ)) = (2 : ℝ) ^ n := by
    simp
  rw [h_univ] at h1
  have h_tile : ∀ L : List (AffineSubspaceTile n),
      (L.map fun T => ∑ _u : Fin T.dim → ZMod 2, (1 : ℝ)).sum / (2 : ℝ) ^ n =
        (L.map AffineSubspaceTile.mass).sum := by
    intro L
    induction L with
    | nil => simp
    | cons T rest ih =>
        simp only [List.map_cons, List.sum_cons, add_div, ih]
        congr 1
        simp [AffineSubspaceTile.mass]
  have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hdiv : ((good.map fun T => ∑ _u : Fin T.dim → ZMod 2, (1 : ℝ)).sum +
      (bad.map fun T => ∑ _u : Fin T.dim → ZMod 2, (1 : ℝ)).sum) / (2 : ℝ) ^ n = 1 := by
    rw [← h1, div_self hpos]
  rw [add_div, h_tile good, h_tile bad] at hdiv
  exact hdiv

/-- On any exact `d`-dimensional affine slice `u ↦ b + L u` (`L` injective), an affine extractor
`IsAffineExtractor d ε f` has signed correlation against any fixed constant `c : ZMod 2` bounded by
`2 ε · 2^d`. -/
private lemma affineExtractor_slice_bound {n d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hext : IsAffineExtractor d ε f)
    (b : Fin n → ZMod 2) (L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (hinj : Function.Injective L) (c : ZMod 2) :
    |∑ u : Fin d → ZMod 2, if f (b + L u) = c then (1 : ℝ) else (-1 : ℝ)| ≤
      2 * ε * (2 : ℝ) ^ d := by
  have hbias := hext.2 b L hinj
  let ones : ℝ := ((Finset.univ.filter fun u : Fin d → ZMod 2 => f (b + L u) = 1).card : ℝ)
  have hcard_univ : (∑ _u : Fin d → ZMod 2, (1 : ℝ)) = (2 : ℝ) ^ d := by
    simp
  have hones_sum : (∑ u : Fin d → ZMod 2, if f (b + L u) = 1 then (1 : ℝ) else 0) = ones := by
    dsimp [ones]
    rw [← Finset.sum_filter]
    simp
  have h_sign_eq :
      |∑ u : Fin d → ZMod 2, if f (b + L u) = c then (1 : ℝ) else (-1 : ℝ)| =
        |2 * ones - (2 : ℝ) ^ d| := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · have hpt : ∀ u : Fin d → ZMod 2,
          (if f (b + L u) = 0 then (1 : ℝ) else (-1 : ℝ)) =
            1 - 2 * (if f (b + L u) = 1 then (1 : ℝ) else 0) := by
        intro u
        rcases zmod2_eq_zero_or_one (f (b + L u)) with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; norm_num
      simp_rw [hpt]
      rw [Finset.sum_sub_distrib, hcard_univ, ← Finset.mul_sum, hones_sum, abs_sub_comm]
    · have hpt : ∀ u : Fin d → ZMod 2,
          (if f (b + L u) = 1 then (1 : ℝ) else (-1 : ℝ)) =
            2 * (if f (b + L u) = 1 then (1 : ℝ) else 0) - 1 := by
        intro u
        rcases zmod2_eq_zero_or_one (f (b + L u)) with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; norm_num
      simp_rw [hpt]
      rw [Finset.sum_sub_distrib, hcard_univ, ← Finset.mul_sum, hones_sum]
  rw [h_sign_eq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hrew : 2 * ones - (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ d * (ones / (2 : ℝ) ^ d - 1 / 2) := by
    field_simp [hpos.ne']
  rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ d)]
  nlinarith

/-- On any `AffineSubspaceTile n` of dimension `T.dim ≥ d`, a `(d, ε)`-affine extractor `f` has
signed sum against a constant `c : ZMod 2` bounded by `2 ε · 2^{T.dim}`. -/
lemma affineExtractor_tile_bound {n d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hext : IsAffineExtractor d ε f)
    (T : AffineSubspaceTile n) (hd : d ≤ T.dim) (c : ZMod 2) :
    |∑ w : Fin T.dim → ZMod 2, if f (T.point w) = c then (1 : ℝ) else (-1 : ℝ)| ≤
      2 * ε * (2 : ℝ) ^ T.dim := by
  let r := T.dim - d
  have hsplit : d + r = T.dim := Nat.add_sub_of_le hd
  let eqv : Fin d ⊕ Fin r ≃ Fin T.dim := finSumFinEquiv.trans (finCongr hsplit)
  let pack : (Fin d → ZMod 2) → (Fin r → ZMod 2) → (Fin T.dim → ZMod 2) :=
    fun u v i => Sum.elim u v (eqv.symm i)
  let hpack_equiv : ((Fin d → ZMod 2) × (Fin r → ZMod 2)) ≃ (Fin T.dim → ZMod 2) :=
    { toFun := fun p => pack p.1 p.2
      invFun := fun w => (fun i => w (eqv (Sum.inl i)), fun j => w (eqv (Sum.inr j)))
      left_inv := fun ⟨u, v⟩ => by
        ext i <;> simp [pack]
      right_inv := fun w => by
        ext i
        dsimp [pack]
        rcases h : eqv.symm i with a | b
        · have hi : eqv (Sum.inl a) = i := by rw [← h, eqv.apply_symm_apply]
          simp [hi]
        · have hi : eqv (Sum.inr b) = i := by rw [← h, eqv.apply_symm_apply]
          simp [hi] }
  have hpack_decomp : ∀ (u : Fin d → ZMod 2) (v : Fin r → ZMod 2),
      pack u v = pack 0 v + pack u 0 := by
    intro u v
    ext i
    dsimp [pack]
    rcases eqv.symm i with a | b <;> simp
  let L₁ : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun u => T.dir (pack u 0)
      map_add' := fun u₁ u₂ => by
        rw [← T.dir.map_add]
        congr 1
        ext i
        dsimp [pack]
        rcases eqv.symm i with a | b <;> simp
      map_smul' := fun s u => by
        rw [← T.dir.map_smul]
        congr 1
        ext i
        dsimp [pack]
        rcases eqv.symm i with a | b <;> simp }
  have hL₁_inj : Function.Injective L₁ := by
    intro u₁ u₂ h
    have hdir := T.dir_injective h
    ext a
    have hval := congrFun hdir (eqv (Sum.inl a))
    simpa [pack] using hval
  have hsum_prod :
      (∑ w : Fin T.dim → ZMod 2, if f (T.point w) = c then (1 : ℝ) else (-1 : ℝ)) =
        ∑ v : Fin r → ZMod 2, ∑ u : Fin d → ZMod 2,
          if f ((T.shift + T.dir (pack 0 v)) + L₁ u) = c then (1 : ℝ) else (-1 : ℝ) := by
    rw [← hpack_equiv.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    have hpt : T.point (pack u v) = (T.shift + T.dir (pack 0 v)) + L₁ u := by
      unfold AffineSubspaceTile.point
      rw [hpack_decomp u v, T.dir.map_add, ← add_assoc]
      rfl
    have hpt' : T.point (hpack_equiv (u, v)) = (T.shift + T.dir (pack 0 v)) + L₁ u := hpt
    rw [hpt']
  rw [hsum_prod]
  calc
    |∑ v : Fin r → ZMod 2, ∑ u : Fin d → ZMod 2,
        if f ((T.shift + T.dir (pack 0 v)) + L₁ u) = c then (1 : ℝ) else (-1 : ℝ)|
      ≤ ∑ v : Fin r → ZMod 2,
          |∑ u : Fin d → ZMod 2,
            if f ((T.shift + T.dir (pack 0 v)) + L₁ u) = c then (1 : ℝ) else (-1 : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Fin r → ZMod 2, (2 * ε * (2 : ℝ) ^ d) :=
        Finset.sum_le_sum fun v _ => affineExtractor_slice_bound hext _ L₁ hL₁_inj c
    _ = 2 * ε * (2 : ℝ) ^ T.dim := by
        simp only [Finset.sum_const, Finset.card_univ, card_vec_zmod2,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [← hsplit, pow_add]
        ring

/-- **Extractor Transfer Theorem**: `Claim.b2_pureAffine_subspace_partition_26n` directly implies
`Claim.b2_affineExtractor_correlation_bound_26n`. -/
theorem extractor_correlation_of_partition
    (hpart_claim : Claim.b2_pureAffine_subspace_partition_26n) :
    Claim.b2_affineExtractor_correlation_bound_26n := by
  intro n d hd ε Δ hΔ f C hext hsize
  have hk3 : 3 ≤ d + 3 := Nat.le_add_left 3 d
  have hkn : d + 3 < n := by omega
  obtain ⟨good, bad, hdisj, hgood, hbad_mass⟩ := hpart_claim hk3 hkn hΔ C hsize
  let g : (Fin n → ZMod 2) → ℝ := fun x => if f x = C.eval x then (1 : ℝ) else (-1 : ℝ)
  have hpos_2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  unfold uniformCorrelation
  change |(∑ x : Fin n → ZMod 2, g x) / (2 : ℝ) ^ n| ≤ _
  rw [abs_div, abs_of_pos hpos_2n, disjoint_partition_sum_eq hdisj g]
  have hgood_bound :
      |(good.map fun T => ∑ u : Fin T.dim → ZMod 2, g (T.point u)).sum| / (2 : ℝ) ^ n ≤
        2 * ε * (good.map AffineSubspaceTile.mass).sum := by
    have h_ind : ∀ L : List (AffineSubspaceTile n),
        (∀ T ∈ L, d ≤ T.dim ∧ ∃ c : ZMod 2, ∀ u : Fin T.dim → ZMod 2, C.eval (T.point u) = c) →
        |(L.map fun T => ∑ u : Fin T.dim → ZMod 2, g (T.point u)).sum| ≤
          2 * ε * (L.map fun T => (2 : ℝ) ^ T.dim).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons T rest ih =>
          obtain ⟨hdT, c, hcT⟩ := hL T (List.mem_cons_self ..)
          have hrest := ih fun T' hT' => hL T' (List.mem_cons_of_mem _ hT')
          simp only [List.map_cons, List.sum_cons]
          have hT_eq : (∑ u : Fin T.dim → ZMod 2, g (T.point u)) =
              ∑ u : Fin T.dim → ZMod 2, if f (T.point u) = c then (1 : ℝ) else (-1 : ℝ) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp [g]
            rw [hcT u]
          have hT_le : |∑ u : Fin T.dim → ZMod 2, g (T.point u)| ≤ 2 * ε * (2 : ℝ) ^ T.dim := by
            rw [hT_eq]
            exact affineExtractor_tile_bound hext T hdT c
          calc
            |(∑ u : Fin T.dim → ZMod 2, g (T.point u)) +
                (rest.map fun T' => ∑ u : Fin T'.dim → ZMod 2, g (T'.point u)).sum|
              ≤ |∑ u : Fin T.dim → ZMod 2, g (T.point u)| +
                  |(rest.map fun T' => ∑ u : Fin T'.dim → ZMod 2, g (T'.point u)).sum| :=
                abs_add_le _ _
            _ ≤ 2 * ε * (2 : ℝ) ^ T.dim + 2 * ε * (rest.map fun T' => (2 : ℝ) ^ T'.dim).sum :=
                add_le_add hT_le hrest
            _ = 2 * ε * ((2 : ℝ) ^ T.dim + (rest.map fun T' => (2 : ℝ) ^ T'.dim).sum) := by ring
    have hL_good : ∀ T ∈ good, d ≤ T.dim ∧
        ∃ c : ZMod 2, ∀ u : Fin T.dim → ZMod 2, C.eval (T.point u) = c := by
      intro T hT
      obtain ⟨hdim, hc⟩ := hgood T hT
      exact ⟨by omega, hc⟩
    have h1 := div_le_div_of_nonneg_right (h_ind good hL_good) hpos_2n.le
    have h_mass_eq : ∀ L : List (AffineSubspaceTile n),
        (2 * ε * (L.map fun T => (2 : ℝ) ^ T.dim).sum) / (2 : ℝ) ^ n =
          2 * ε * (L.map AffineSubspaceTile.mass).sum := by
      intro L
      induction L with
      | nil => simp
      | cons T rest ih =>
          simp only [List.map_cons, List.sum_cons, mul_add, add_div, ih]
          congr 1
          unfold AffineSubspaceTile.mass
          ring
    rwa [h_mass_eq] at h1
  have hbad_bound :
      |(bad.map fun T => ∑ u : Fin T.dim → ZMod 2, g (T.point u)).sum| / (2 : ℝ) ^ n ≤
        (bad.map AffineSubspaceTile.mass).sum := by
    have h_ind : ∀ L : List (AffineSubspaceTile n),
        |(L.map fun T => ∑ u : Fin T.dim → ZMod 2, g (T.point u)).sum| ≤
          (L.map fun T => (2 : ℝ) ^ T.dim).sum := by
      intro L
      induction L with
      | nil => simp
      | cons T rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have hT_le : |∑ u : Fin T.dim → ZMod 2, g (T.point u)| ≤ (2 : ℝ) ^ T.dim := by
            calc
              |∑ u : Fin T.dim → ZMod 2, g (T.point u)|
                ≤ ∑ u : Fin T.dim → ZMod 2, |g (T.point u)| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ _u : Fin T.dim → ZMod 2, (1 : ℝ) := by
                  refine Finset.sum_congr rfl fun u _ => ?_
                  dsimp [g]
                  split_ifs <;> norm_num
              _ = (2 : ℝ) ^ T.dim := by simp
          exact (abs_add_le _ _).trans (add_le_add hT_le ih)
    have h1 := div_le_div_of_nonneg_right (h_ind bad) hpos_2n.le
    have h_mass_eq : ∀ L : List (AffineSubspaceTile n),
        (L.map fun T => (2 : ℝ) ^ T.dim).sum / (2 : ℝ) ^ n =
          (L.map AffineSubspaceTile.mass).sum := by
      intro L
      induction L with
      | nil => simp
      | cons T rest ih =>
          simp only [List.map_cons, List.sum_cons, add_div, ih, AffineSubspaceTile.mass]
    rwa [h_mass_eq] at h1
  have hmass_one := disjoint_partition_mass_sum_eq_one hdisj
  have hbad_nonneg : 0 ≤ (bad.map AffineSubspaceTile.mass).sum :=
    List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨T, _, rfl⟩
      exact T.mass_nonneg
  have hgood_mass_le_one : (good.map AffineSubspaceTile.mass).sum ≤ 1 := by linarith
  have h_tri :
      |(good.map fun T => ∑ u : Fin T.dim → ZMod 2, g (T.point u)).sum +
          (bad.map fun T => ∑ u : Fin T.dim → ZMod 2, g (T.point u)).sum| / (2 : ℝ) ^ n ≤
        |(good.map fun T => ∑ u : Fin T.dim → ZMod 2, g (T.point u)).sum| / (2 : ℝ) ^ n +
          |(bad.map fun T => ∑ u : Fin T.dim → ZMod 2, g (T.point u)).sum| / (2 : ℝ) ^ n := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) hpos_2n.le
  have h2eps_good : 2 * ε * (good.map AffineSubspaceTile.mass).sum ≤ 2 * ε := by
    have h0 : 0 ≤ 2 * ε := by linarith [hext.1]
    nlinarith
  linarith

/-! ## Section 5: Pure-Affine `SplitPlan` and Subtree Concentration Runner -/

private lemma ite_of_pos {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs
  rfl

private lemma ite_of_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs
  rfl

private lemma dite_of_pos {α : Type*} {P : Prop} [Decidable P] (h : P)
    (a : P → α) (b : ¬ P → α) :
    (if hp : P then a hp else b hp) = a h := by
  split_ifs
  rfl

private lemma dite_of_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (a : P → α) (b : ¬ P → α) :
    (if hp : P then a hp else b hp) = b h := by
  split_ifs
  rfl

instance instDecidableAffineEqSat {n : ℕ} (eq : AffineEq n) (x : Fin n → ZMod 2) :
    Decidable (eq.Sat x) := by
  unfold AffineEq.Sat
  infer_instance

lemma boundVars_append {n : ℕ} (a b : List (AffineEq n)) :
    boundVars (a ++ b) = boundVars a ∪ boundVars b := by
  simp [boundVars, List.map_append]

lemma unitriangular_append_singleton {n : ℕ} {eqs : List (AffineEq n)}
    (hu : Unitriangular eqs) {eq : AffineEq n}
    (hself : eq.lhs ∉ eq.rhs)
    (hlhs : eq.lhs ∉ boundVars eqs)
    (hrhs : Disjoint eq.rhs (boundVars eqs)) :
    Unitriangular (eqs ++ [eq]) := by
  induction hu with
  | nil =>
      exact Unitriangular.cons hself (fun _ h => nomatch h) Unitriangular.nil
  | @cons eq0 rest hself0 hfresh0 hrest ih =>
      have hsub : boundVars rest ⊆ boundVars (eq0 :: rest) := by
        intro x hx
        simp only [boundVars, List.map_cons, List.toFinset_cons, Finset.mem_insert] at hx ⊢
        exact Or.inr hx
      have hmem0 : eq0.lhs ∈ boundVars (eq0 :: rest) := by
        simp [boundVars]
      have hlhs_rest : eq.lhs ∉ boundVars rest := fun h => hlhs (hsub h)
      have hrhs_rest : Disjoint eq.rhs (boundVars rest) := hrhs.mono_right hsub
      refine Unitriangular.cons hself0 ?_ (ih hlhs_rest hrhs_rest)
      intro eq' heq'
      rcases List.mem_append.mp heq' with hmem | hsingle
      · exact hfresh0 eq' hmem
      · rcases List.mem_singleton.mp hsingle with rfl
        refine ⟨?_, ?_⟩
        · intro h
          exact hlhs (h ▸ hmem0)
        · exact Finset.disjoint_right.mp hrhs hmem0

lemma sat_zero_xor_one {n : ℕ} (lhs : Fin n) (rhs : Finset (Fin n)) (x : Fin n → ZMod 2) :
    ((⟨lhs, rhs, 0⟩ : AffineEq n).Sat x ∧ ¬ (⟨lhs, rhs, 1⟩ : AffineEq n).Sat x) ∨
      (¬ (⟨lhs, rhs, 0⟩ : AffineEq n).Sat x ∧ (⟨lhs, rhs, 1⟩ : AffineEq n).Sat x) := by
  unfold AffineEq.Sat
  dsimp
  rcases zmod2_eq_zero_or_one (x lhs - ∑ j ∈ rhs, x j) with h0 | h1
  · left
    have hx : x lhs = (∑ j ∈ rhs, x j) + 0 := by
      rw [sub_eq_zero.mp h0, add_zero]
    refine ⟨hx, ?_⟩
    rw [hx]
    intro hbad
    exact zero_ne_one (add_left_cancel hbad)
  · right
    have hx : x lhs = (∑ j ∈ rhs, x j) + 1 := by
      calc
        x lhs = (x lhs - ∑ j ∈ rhs, x j) + ∑ j ∈ rhs, x j := (sub_add_cancel _ _).symm
        _ = (∑ j ∈ rhs, x j) + 1 := by rw [h1, add_comm]
    refine ⟨?_, hx⟩
    rw [hx]
    intro hbad
    exact one_ne_zero (add_left_cancel hbad)

/-- Finite binary decision tree of pure-affine substitutions (`cst = 0` vs `cst = 1`) over `𝔽₂ⁿ`,
storing the resulting circuit state and guaranteed potential drop `drop : ℝ` at each leaf. -/
inductive SplitPlan (n : ℕ) (State : Type*)
  | leaf (state : State) (drop : ℝ)
  | branch (lhs : Fin n) (rhs : Finset (Fin n))
      (child0 child1 : SplitPlan n State)

namespace SplitPlan

/-- Collect `(leafState, accumulatedNewEqs, depth, drop)` across all leaves of a `SplitPlan`. -/
def exec {n : ℕ} {State : Type*}
    (acc : List (AffineEq n)) (depth : ℕ) :
    SplitPlan n State → List (State × List (AffineEq n) × ℕ × ℝ)
  | .leaf S' a => [(S', acc, depth, a)]
  | .branch lhs rhs p0 p1 =>
      p0.exec (acc ++ [⟨lhs, rhs, 0⟩]) (depth + 1) ++
        p1.exec (acc ++ [⟨lhs, rhs, 1⟩]) (depth + 1)

/-- Local structural validity of a `SplitPlan` starting at circuit state `S` (independent of prior
accumulated equations). -/
def LocalValid {n : ℕ} {State : Type*}
    (evalS : State → (Fin n → ZMod 2) → ZMod 2)
    (varsS : State → Finset (Fin n))
    (S : State) (newEqs : List (AffineEq n)) : SplitPlan n State → Prop
  | .leaf S' _ =>
      varsS S' ⊆ varsS S \ boundVars newEqs ∧
      ∀ x : Fin n → ZMod 2, (∀ eq ∈ newEqs, eq.Sat x) → evalS S' x = evalS S x
  | .branch lhs rhs p0 p1 =>
      lhs ∈ varsS S \ boundVars newEqs ∧
      rhs ⊆ (varsS S \ boundVars newEqs) \ {lhs} ∧
      p0.LocalValid evalS varsS S (newEqs ++ [⟨lhs, rhs, 0⟩]) ∧
      p1.LocalValid evalS varsS S (newEqs ++ [⟨lhs, rhs, 1⟩])

/-- Quantitative `8.6`-gain validity (`Lemma 3AN.2`) of a `SplitPlan`. -/
def QuantValid {n : ℕ} {State : Type*}
    (nontrivialS : State → Prop) (muS : State → ℝ)
    (S : State) (P : SplitPlan n State) : Prop :=
  (∀ L ∈ P.exec [] 0,
    1 ≤ L.2.2.1 ∧ L.2.2.1 ≤ 3 ∧
    -(23 : ℝ) / 5 ≤ (43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2 ∧
    (43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2 ≤ 2 ∧
    (nontrivialS L.1 → L.2.2.2 ≤ muS S - muS L.1)) ∧
  ((P.exec [] 0).map fun L =>
    (((2 : ℝ)⁻¹) ^ L.2.2.1) * ((43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2)).sum ≤ 0

lemma exec_length_aux {n : ℕ} {State : Type*} (P : SplitPlan n State)
    (acc : List (AffineEq n)) (depth : ℕ) :
    ∀ L ∈ P.exec acc depth, L.2.1.length + depth = acc.length + L.2.2.1 := by
  induction P generalizing acc depth with
  | leaf S' a =>
      intro L hL
      rcases List.mem_singleton.mp hL with rfl
      rfl
  | branch lhs rhs p0 p1 ih0 ih1 =>
      intro L hL
      rcases List.mem_append.mp hL with h0 | h1
      · have h := ih0 (acc ++ [⟨lhs, rhs, 0⟩]) (depth + 1) L h0
        simp only [List.length_append, List.length_singleton] at h
        omega
      · have h := ih1 (acc ++ [⟨lhs, rhs, 1⟩]) (depth + 1) L h1
        simp only [List.length_append, List.length_singleton] at h
        omega

lemma exec_length {n : ℕ} {State : Type*} (P : SplitPlan n State) :
    ∀ L ∈ P.exec [] 0, L.2.1.length = L.2.2.1 := by
  intro L hL
  have h := P.exec_length_aux [] 0 L hL
  simpa using h

lemma exec_prob_sum_aux {n : ℕ} {State : Type*} (P : SplitPlan n State)
    (acc : List (AffineEq n)) (depth : ℕ) :
    ((P.exec acc depth).map fun L => ((2 : ℝ)⁻¹) ^ L.2.2.1).sum = ((2 : ℝ)⁻¹) ^ depth := by
  induction P generalizing acc depth with
  | leaf S' a =>
      simp [exec]
  | branch lhs rhs p0 p1 ih0 ih1 =>
      simp only [exec, List.map_append, List.sum_append, ih0, ih1, pow_succ]
      ring

lemma exec_prob_sum {n : ℕ} {State : Type*} (P : SplitPlan n State) :
    ((P.exec [] 0).map fun L => ((2 : ℝ)⁻¹) ^ L.2.2.1).sum = 1 := by
  simpa using P.exec_prob_sum_aux [] 0

lemma exec_filter_sat_aux {n : ℕ} {State : Type*} (P : SplitPlan n State)
    (acc : List (AffineEq n)) (depth : ℕ) (x : Fin n → ZMod 2) :
    ((P.exec acc depth).filter fun L => decide (∀ eq ∈ L.2.1, eq.Sat x)).length =
      if (∀ eq ∈ acc, eq.Sat x) then 1 else 0 := by
  induction P generalizing acc depth with
  | leaf S' a =>
      simp only [exec]
      by_cases h : ∀ eq ∈ acc, eq.Sat x
      · rw [ite_of_pos h]
        have hd : decide (∀ eq ∈ acc, eq.Sat x) = true := decide_eq_true h
        simp [hd]
      · rw [ite_of_neg h]
        have hd : decide (∀ eq ∈ acc, eq.Sat x) = false := decide_eq_false h
        simp [hd]
  | branch lhs rhs p0 p1 ih0 ih1 =>
      simp only [exec, List.filter_append, List.length_append, ih0, ih1]
      by_cases hacc : ∀ eq ∈ acc, eq.Sat x
      · rw [ite_of_pos hacc]
        rcases sat_zero_xor_one lhs rhs x with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have hs0 : ∀ eq ∈ acc ++ [⟨lhs, rhs, 0⟩], eq.Sat x := by
            intro eq heq
            rcases List.mem_append.mp heq with ha | hb
            · exact hacc eq ha
            · rcases List.mem_singleton.mp hb with rfl; exact h0
          have hs1 : ¬ (∀ eq ∈ acc ++ [⟨lhs, rhs, 1⟩], eq.Sat x) := by
            intro hall
            exact h1 (hall _ (List.mem_append_right _ (List.mem_singleton_self _)))
          rw [ite_of_pos hs0, ite_of_neg hs1]
        · have hs0 : ¬ (∀ eq ∈ acc ++ [⟨lhs, rhs, 0⟩], eq.Sat x) := by
            intro hall
            exact h0 (hall _ (List.mem_append_right _ (List.mem_singleton_self _)))
          have hs1 : ∀ eq ∈ acc ++ [⟨lhs, rhs, 1⟩], eq.Sat x := by
            intro eq heq
            rcases List.mem_append.mp heq with ha | hb
            · exact hacc eq ha
            · rcases List.mem_singleton.mp hb with rfl; exact h1
          rw [ite_of_neg hs0, ite_of_pos hs1]
      · rw [ite_of_neg hacc]
        have hs0 : ¬ (∀ eq ∈ acc ++ [⟨lhs, rhs, 0⟩], eq.Sat x) := by
          intro hall
          exact hacc fun eq heq => hall eq (List.mem_append_left _ heq)
        have hs1 : ¬ (∀ eq ∈ acc ++ [⟨lhs, rhs, 1⟩], eq.Sat x) := by
          intro hall
          exact hacc fun eq heq => hall eq (List.mem_append_left _ heq)
        rw [ite_of_neg hs0, ite_of_neg hs1]

lemma exec_filter_sat {n : ℕ} {State : Type*} (P : SplitPlan n State) (x : Fin n → ZMod 2) :
    ((P.exec [] 0).filter fun L => decide (∀ eq ∈ L.2.1, eq.Sat x)).length = 1 := by
  simpa using P.exec_filter_sat_aux [] 0 x

lemma exec_localValid_aux {n : ℕ} {State : Type*}
    {evalS : State → (Fin n → ZMod 2) → ZMod 2}
    {varsS : State → Finset (Fin n)}
    {S : State} (P : SplitPlan n State)
    (eqs newEqs : List (AffineEq n)) (depth : ℕ)
    (hu : Unitriangular (eqs ++ newEqs))
    (hdisj : Disjoint (varsS S) (boundVars eqs))
    (hv : P.LocalValid evalS varsS S newEqs) :
    ∀ L ∈ P.exec newEqs depth,
      Unitriangular (eqs ++ L.2.1) ∧
      Disjoint (varsS L.1) (boundVars (eqs ++ L.2.1)) ∧
      (∀ x : Fin n → ZMod 2, (∀ eq ∈ L.2.1, eq.Sat x) → evalS L.1 x = evalS S x) := by
  induction P generalizing newEqs depth with
  | leaf S' a =>
      intro L hL
      rcases List.mem_singleton.mp hL with rfl
      obtain ⟨hsub, heval⟩ := hv
      refine ⟨hu, ?_, heval⟩
      rw [boundVars_append, Finset.disjoint_left]
      intro v hv'
      have hv_sdiff := hsub hv'
      obtain ⟨hvS, hvNotNew⟩ := Finset.mem_sdiff.mp hv_sdiff
      rw [Finset.mem_union, not_or]
      exact ⟨Finset.disjoint_left.mp hdisj hvS, hvNotNew⟩
  | branch lhs rhs p0 p1 ih0 ih1 =>
      obtain ⟨hlhs, hrhs, hv0, hv1⟩ := hv
      obtain ⟨hlhs_S, hlhs_notNew⟩ := Finset.mem_sdiff.mp hlhs
      have hself : lhs ∉ rhs := fun h =>
        (Finset.mem_sdiff.mp (hrhs h)).2 (Finset.mem_singleton_self _)
      have hlhs_notAll : lhs ∉ boundVars (eqs ++ newEqs) := by
        rw [boundVars_append, Finset.mem_union, not_or]
        exact ⟨Finset.disjoint_left.mp hdisj hlhs_S, hlhs_notNew⟩
      have hrhs_disj : Disjoint rhs (boundVars (eqs ++ newEqs)) := by
        rw [boundVars_append, Finset.disjoint_left]
        intro j hj
        obtain ⟨hj_sdiff, _⟩ := Finset.mem_sdiff.mp (hrhs hj)
        obtain ⟨hj_S, hj_notNew⟩ := Finset.mem_sdiff.mp hj_sdiff
        rw [Finset.mem_union, not_or]
        exact ⟨Finset.disjoint_left.mp hdisj hj_S, hj_notNew⟩
      have hu0 : Unitriangular (eqs ++ (newEqs ++ [⟨lhs, rhs, 0⟩])) := by
        rw [← List.append_assoc]
        exact unitriangular_append_singleton hu hself hlhs_notAll hrhs_disj
      have hu1 : Unitriangular (eqs ++ (newEqs ++ [⟨lhs, rhs, 1⟩])) := by
        rw [← List.append_assoc]
        exact unitriangular_append_singleton hu hself hlhs_notAll hrhs_disj
      intro L hL
      rcases List.mem_append.mp hL with h0 | h1
      · exact ih0 (newEqs ++ [⟨lhs, rhs, 0⟩]) (depth + 1) hu0 hv0 L h0
      · exact ih1 (newEqs ++ [⟨lhs, rhs, 1⟩]) (depth + 1) hu1 hv1 L h1

lemma exec_localValid {n : ℕ} {State : Type*}
    {evalS : State → (Fin n → ZMod 2) → ZMod 2}
    {varsS : State → Finset (Fin n)}
    {S : State} (P : SplitPlan n State)
    (eqs : List (AffineEq n))
    (hu : Unitriangular eqs)
    (hdisj : Disjoint (varsS S) (boundVars eqs))
    (hv : P.LocalValid evalS varsS S []) :
    ∀ L ∈ P.exec [] 0,
      Unitriangular (eqs ++ L.2.1) ∧
      Disjoint (varsS L.1) (boundVars (eqs ++ L.2.1)) ∧
      (∀ x : Fin n → ZMod 2, (∀ eq ∈ L.2.1, eq.Sat x) → evalS L.1 x = evalS S x) := by
  refine P.exec_localValid_aux eqs [] 0 ?_ hdisj hv
  simpa using hu

end SplitPlan

/-- Certified terminal witness for a zero-gate circuit state (`constant c` or `x(i) + c`). -/
inductive TrivialSpec {n : ℕ} (evalFn : (Fin n → ZMod 2) → ZMod 2) (vars : Finset (Fin n)) : Type
  | const (c : ZMod 2) (heval : ∀ x : Fin n → ZMod 2, evalFn x = c)
  | literal (i : Fin n) (c : ZMod 2) (hmem : i ∈ vars)
      (heval : ∀ x : Fin n → ZMod 2, evalFn x = x i + c)

/-- Bundled pure-affine splitting engine (`Lemma 3AN.1 + Lemma 3AN.2`) over a circuit state space
`State`, turning local `8.6`-gain `SplitPlan`s into global disjoint affine-subspace partitions. -/
structure PureAffineEngine (n : ℕ) (State : Type*) where
  evalS : State → (Fin n → ZMod 2) → ZMod 2
  varsS : State → Finset (Fin n)
  nontrivialS : State → Bool
  muS : State → ℝ
  mu_nonneg : ∀ S : State, nontrivialS S = true → 0 ≤ muS S
  trivialOut : ∀ S : State, ¬ (nontrivialS S = true) → TrivialSpec (evalS S) (varsS S)
  stepOracle : ∀ S : State, nontrivialS S = true → SplitPlan n State
  stepOracle_spec :
    ∀ (S : State) (h : nontrivialS S = true),
      (stepOracle S h).LocalValid evalS varsS S [] ∧
      (stepOracle S h).QuantValid (fun T => nontrivialS T = true) muS S

namespace PureAffineEngine

/-- Terminal `(good, bad)` tiles emitted when a circuit state `S` has zero internal gates. -/
noncomputable def trivialLeafTiles {n : ℕ} {State : Type*}
    (E : PureAffineEngine n State) (S : State) (hnt : ¬ (E.nontrivialS S = true))
    (eqs : List (AffineEq n)) (hu : Unitriangular eqs)
    (hdisj : Disjoint (E.varsS S) (boundVars eqs)) :
    List (AffineSubspaceTile n) × List (AffineSubspaceTile n) :=
  match E.trivialOut S hnt with
  | .const _c _heval => ([tileOfUnitriangular eqs hu], [])
  | .literal i _c hmem _heval =>
      have hi_not : i ∉ boundVars eqs := Finset.disjoint_left.mp hdisj hmem
      have hu0 : Unitriangular (eqs ++ [⟨i, ∅, 0⟩]) :=
        unitriangular_append_singleton hu (Finset.notMem_empty i) hi_not
          (Finset.disjoint_empty_left _)
      have hu1 : Unitriangular (eqs ++ [⟨i, ∅, 1⟩]) :=
        unitriangular_append_singleton hu (Finset.notMem_empty i) hi_not
          (Finset.disjoint_empty_left _)
      ([tileOfUnitriangular (eqs ++ [⟨i, ∅, 0⟩]) hu0,
        tileOfUnitriangular (eqs ++ [⟨i, ∅, 1⟩]) hu1], [])

/-- Terminal `(good, bad)` tile emitted when `n - k ≤ eqs.length` while `S` remains nontrivial. -/
noncomputable def badLeafTiles {n : ℕ} (eqs : List (AffineEq n)) (hu : Unitriangular eqs) :
    List (AffineSubspaceTile n) × List (AffineSubspaceTile n) :=
  ([], [tileOfUnitriangular eqs hu])

/-- Recursive construction of `(good, bad)` unitriangular affine tiles from fuel `fuel`. -/
noncomputable def buildSubtree {n : ℕ} {State : Type*}
    (E : PureAffineEngine n State) (R : ℕ) :
    ∀ (_fuel : ℕ) (S : State) (eqs : List (AffineEq n))
      (_hu : Unitriangular eqs) (_hdisj : Disjoint (E.varsS S) (boundVars eqs)),
      List (AffineSubspaceTile n) × List (AffineSubspaceTile n)
  | fuel, S, eqs, hu, hdisj =>
      if hnt : E.nontrivialS S = true then
        match fuel with
        | 0 => badLeafTiles eqs hu
        | fuel' + 1 =>
            if _hstop : R ≤ eqs.length then
              badLeafTiles eqs hu
            else
              let P := E.stepOracle S hnt
              let hloc := (E.stepOracle_spec S hnt).1
              let hpres := P.exec_localValid eqs hu hdisj hloc
              let children :=
                (P.exec [] 0).attach.map fun ⟨L, hmem⟩ =>
                  let hL := hpres L hmem
                  E.buildSubtree R fuel' L.1 (eqs ++ L.2.1) hL.1 hL.2.1
              (children.flatMap Prod.fst, children.flatMap Prod.snd)
      else
        E.trivialLeafTiles S hnt eqs hu hdisj

private lemma buildSubtree_snd_eq_nil_of_trivial {n : ℕ} {State : Type*}
    (E : PureAffineEngine n State) (R fuel : ℕ) (S : State)
    (hnt : ¬ (E.nontrivialS S = true))
    (eqs : List (AffineEq n)) (hu : Unitriangular eqs)
    (hdisj : Disjoint (E.varsS S) (boundVars eqs)) :
    (E.buildSubtree R fuel S eqs hu hdisj).2 = [] := by
  unfold buildSubtree
  rw [dite_of_neg hnt]
  unfold trivialLeafTiles
  cases E.trivialOut S hnt <;> rfl

private lemma trivialLeafTiles_spec {n k : ℕ} {State : Type*}
    (E : PureAffineEngine n State) (hk3 : 3 ≤ k) (hkn : k < n)
    (target : (Fin n → ZMod 2) → ZMod 2) (lam : ℝ)
    (S : State) (hnt : ¬ (E.nontrivialS S = true))
    (eqs : List (AffineEq n)) (hu : Unitriangular eqs)
    (hdisj : Disjoint (E.varsS S) (boundVars eqs))
    (hdepth : eqs.length ≤ (n - k) + 2)
    (heval : ∀ x : Fin n → ZMod 2, (∀ eq ∈ eqs, eq.Sat x) → E.evalS S x = target x) :
    let res := E.trivialLeafTiles S hnt eqs hu hdisj
    (∀ x : Fin n → ZMod 2,
      ((res.1 ++ res.2).filter fun T => x ∈ T.points).length =
        if (∀ eq ∈ eqs, eq.Sat x) then 1 else 0) ∧
    (∀ T ∈ res.1,
      k - 3 ≤ T.dim ∧
      ∃ c : ZMod 2, ∀ u : Fin T.dim → ZMod 2, target (T.point u) = c) ∧
    (res.2.map AffineSubspaceTile.mass).sum ≤
      ((2 : ℝ)⁻¹) ^ eqs.length *
        Real.exp (lam * (E.muS S - (43 : ℝ) / 5 * (((n - k : ℕ) : ℝ) - (eqs.length : ℝ))) +
          (((n - k) - eqs.length : ℕ) : ℝ) * (lam ^ 2 * ((33 : ℝ) / 5) ^ 2 / 8)) := by
  unfold trivialLeafTiles
  cases E.trivialOut S hnt with
  | const c hsp =>
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · intro x
        by_cases hx : ∀ eq ∈ eqs, eq.Sat x
        · rw [ite_of_pos hx]
          have hmem := (mem_points_tileOfUnitriangular_iff eqs hu x).mpr hx
          simp [hmem]
        · rw [ite_of_neg hx]
          have hmem : x ∉ (tileOfUnitriangular eqs hu).points := fun hm =>
            hx ((mem_points_tileOfUnitriangular_iff eqs hu x).mp hm)
          simp [hmem]
      · intro T hT
        rcases List.mem_singleton.mp hT with rfl
        refine ⟨by rw [tileOfUnitriangular_dim]; omega, c, fun u => ?_⟩
        rw [← heval _ (sat_of_point_tileOfUnitriangular eqs hu u), hsp]
      · simp only [List.map_nil, List.sum_nil]
        positivity
  | literal i c hmem_i hsp =>
      dsimp only
      have hi_not : i ∉ boundVars eqs := Finset.disjoint_left.mp hdisj hmem_i
      have hu0 : Unitriangular (eqs ++ [⟨i, ∅, 0⟩]) :=
        unitriangular_append_singleton hu (Finset.notMem_empty i) hi_not
          (Finset.disjoint_empty_left _)
      have hu1 : Unitriangular (eqs ++ [⟨i, ∅, 1⟩]) :=
        unitriangular_append_singleton hu (Finset.notMem_empty i) hi_not
          (Finset.disjoint_empty_left _)
      refine ⟨?_, ?_, ?_⟩
      · intro x
        by_cases hx : ∀ eq ∈ eqs, eq.Sat x
        · rw [ite_of_pos hx]
          rcases sat_zero_xor_one i ∅ x with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · have hm0 : x ∈ (tileOfUnitriangular (eqs ++ [⟨i, ∅, 0⟩]) hu0).points := by
              rw [mem_points_tileOfUnitriangular_iff]
              intro eq heq
              rcases List.mem_append.mp heq with ha | hb
              · exact hx eq ha
              · rcases List.mem_singleton.mp hb with rfl; exact h0
            have hm1 : x ∉ (tileOfUnitriangular (eqs ++ [⟨i, ∅, 1⟩]) hu1).points := by
              rw [mem_points_tileOfUnitriangular_iff]
              intro hall
              exact h1 (hall _ (List.mem_append_right _ (List.mem_singleton_self _)))
            simp [hm0, hm1]
          · have hm0 : x ∉ (tileOfUnitriangular (eqs ++ [⟨i, ∅, 0⟩]) hu0).points := by
              rw [mem_points_tileOfUnitriangular_iff]
              intro hall
              exact h0 (hall _ (List.mem_append_right _ (List.mem_singleton_self _)))
            have hm1 : x ∈ (tileOfUnitriangular (eqs ++ [⟨i, ∅, 1⟩]) hu1).points := by
              rw [mem_points_tileOfUnitriangular_iff]
              intro eq heq
              rcases List.mem_append.mp heq with ha | hb
              · exact hx eq ha
              · rcases List.mem_singleton.mp hb with rfl; exact h1
            simp [hm0, hm1]
        · rw [ite_of_neg hx]
          have hm0 : x ∉ (tileOfUnitriangular (eqs ++ [⟨i, ∅, 0⟩]) hu0).points := by
            rw [mem_points_tileOfUnitriangular_iff]
            intro hall
            exact hx fun eq heq => hall eq (List.mem_append_left _ heq)
          have hm1 : x ∉ (tileOfUnitriangular (eqs ++ [⟨i, ∅, 1⟩]) hu1).points := by
            rw [mem_points_tileOfUnitriangular_iff]
            intro hall
            exact hx fun eq heq => hall eq (List.mem_append_left _ heq)
          simp [hm0, hm1]
      · intro T hT
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl
        · refine ⟨by simp [tileOfUnitriangular_dim]; omega, c, fun u => ?_⟩
          have hsat := sat_of_point_tileOfUnitriangular (eqs ++ [⟨i, ∅, 0⟩]) hu0 u
          have hsat_eqs :
              ∀ eq ∈ eqs, eq.Sat ((tileOfUnitriangular (eqs ++ [⟨i, ∅, 0⟩]) hu0).point u) :=
            fun eq heq => hsat eq (List.mem_append_left _ heq)
          have hsat_i :
              (⟨i, ∅, 0⟩ : AffineEq n).Sat
                ((tileOfUnitriangular (eqs ++ [⟨i, ∅, 0⟩]) hu0).point u) :=
            hsat _ (List.mem_append_right _ (List.mem_singleton_self _))
          unfold AffineEq.Sat at hsat_i
          simp only [Finset.sum_empty, zero_add] at hsat_i
          rw [← heval _ hsat_eqs, hsp, hsat_i, zero_add]
        · refine ⟨by simp [tileOfUnitriangular_dim]; omega, 1 + c, fun u => ?_⟩
          have hsat := sat_of_point_tileOfUnitriangular (eqs ++ [⟨i, ∅, 1⟩]) hu1 u
          have hsat_eqs :
              ∀ eq ∈ eqs, eq.Sat ((tileOfUnitriangular (eqs ++ [⟨i, ∅, 1⟩]) hu1).point u) :=
            fun eq heq => hsat eq (List.mem_append_left _ heq)
          have hsat_i :
              (⟨i, ∅, 1⟩ : AffineEq n).Sat
                ((tileOfUnitriangular (eqs ++ [⟨i, ∅, 1⟩]) hu1).point u) :=
            hsat _ (List.mem_append_right _ (List.mem_singleton_self _))
          unfold AffineEq.Sat at hsat_i
          simp only [Finset.sum_empty, zero_add] at hsat_i
          rw [← heval _ hsat_eqs, hsp, hsat_i]
      · simp only [List.map_nil, List.sum_nil]
        positivity

private lemma badLeafTiles_spec {n k : ℕ} {State : Type*}
    (E : PureAffineEngine n State)
    (target : (Fin n → ZMod 2) → ZMod 2) {lam : ℝ} (hlam : 0 ≤ lam)
    (S : State) (hnt : E.nontrivialS S = true)
    (eqs : List (AffineEq n)) (hu : Unitriangular eqs)
    (hstop : n - k ≤ eqs.length) :
    let res := badLeafTiles eqs hu
    (∀ x : Fin n → ZMod 2,
      ((res.1 ++ res.2).filter fun T => x ∈ T.points).length =
        if (∀ eq ∈ eqs, eq.Sat x) then 1 else 0) ∧
    (∀ T ∈ res.1,
      k - 3 ≤ T.dim ∧
      ∃ c : ZMod 2, ∀ u : Fin T.dim → ZMod 2, target (T.point u) = c) ∧
    (res.2.map AffineSubspaceTile.mass).sum ≤
      ((2 : ℝ)⁻¹) ^ eqs.length *
        Real.exp (lam * (E.muS S - (43 : ℝ) / 5 * (((n - k : ℕ) : ℝ) - (eqs.length : ℝ))) +
          (((n - k) - eqs.length : ℕ) : ℝ) * (lam ^ 2 * ((33 : ℝ) / 5) ^ 2 / 8)) := by
  unfold badLeafTiles
  dsimp only
  refine ⟨?_, by simp, ?_⟩
  · intro x
    by_cases hx : ∀ eq ∈ eqs, eq.Sat x
    · rw [ite_of_pos hx]
      have hmem := (mem_points_tileOfUnitriangular_iff eqs hu x).mpr hx
      simp [hmem]
    · rw [ite_of_neg hx]
      have hmem : x ∉ (tileOfUnitriangular eqs hu).points := fun hm =>
        hx ((mem_points_tileOfUnitriangular_iff eqs hu x).mp hm)
      simp [hmem]
  · simp only [List.map_singleton, List.sum_singleton, mass_tileOfUnitriangular]
    have hmu0 : 0 ≤ E.muS S := E.mu_nonneg S hnt
    have hle_cast : ((n - k : ℕ) : ℝ) - (eqs.length : ℝ) ≤ 0 := by
      have : ((n - k : ℕ) : ℝ) ≤ (eqs.length : ℝ) := Nat.cast_le.mpr hstop
      linarith
    have hrem0 : ((n - k) - eqs.length : ℕ) = 0 := Nat.sub_eq_zero_of_le hstop
    rw [hrem0, Nat.cast_zero, zero_mul, add_zero]
    have hexp_ge :
        1 ≤ Real.exp (lam * (E.muS S - (43 : ℝ) / 5 * (((n - k : ℕ) : ℝ) - (eqs.length : ℝ)))) :=
      Real.one_le_exp (mul_nonneg hlam (by linarith))
    exact le_mul_of_one_le_right (by positivity) hexp_ge

private lemma filter_flatMap_pair_length {α β : Type*} (p : β → Bool)
    (xs : List α) (f : α → List β × List β) :
    (((xs.map f).flatMap Prod.fst ++ (xs.map f).flatMap Prod.snd).filter p).length =
      (xs.map fun a => (((f a).1 ++ (f a).2).filter p).length).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.flatMap_cons, List.filter_append, List.length_append,
        List.sum_cons]
      simp only [List.filter_append, List.length_append] at ih ⊢
      omega

private lemma flatMap_snd_mass_sum {n : ℕ} {α : Type*}
    (xs : List α) (f : α → List (AffineSubspaceTile n) × List (AffineSubspaceTile n)) :
    (((xs.map f).flatMap Prod.snd).map AffineSubspaceTile.mass).sum =
      (xs.map fun a => ((f a).2.map AffineSubspaceTile.mass).sum).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp [List.map_cons, List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_attach_sum_le {α : Type*} (xs : List α)
    (f : {a // a ∈ xs} → ℝ) (g : α → ℝ)
    (hle : ∀ x ∈ xs.attach, f x ≤ g x.1) :
    (xs.attach.map f).sum ≤ (xs.map g).sum := by
  have h1 : ∀ (ys : List {a // a ∈ xs}),
      (∀ y ∈ ys, f y ≤ g y.1) →
        (ys.map f).sum ≤ ((ys.map Subtype.val).map g).sum := by
    intro ys hys
    induction ys with
    | nil => simp
    | cons y rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hys y (List.mem_cons_self ..))
          (ih fun z hz => hys z (List.mem_cons_of_mem _ hz))
  have h2 := h1 xs.attach hle
  rwa [xs.attach_map_subtype_val] at h2

private lemma list_attach_nat_sum_eq {α : Type*} (xs : List α)
    (f : {a // a ∈ xs} → ℕ) (g : α → ℕ)
    (heq : ∀ x ∈ xs.attach, f x = g x.1) :
    (xs.attach.map f).sum = (xs.map g).sum := by
  have h1 : (xs.attach.map f).sum = ((xs.attach.map Subtype.val).map g).sum := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left heq
  rwa [xs.attach_map_subtype_val] at h1

private lemma list_sum_ite_eq_filter_length {α : Type*} (xs : List α) (p : α → Bool) :
    (xs.map fun a => if p a then (1 : ℕ) else 0).sum = (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      by_cases ha : p a <;> simp [ha, ih, Nat.add_comm]

/-- Subtree inductive specification: disjoint partition of `{x | ∀ eq ∈ eqs, eq.Sat x}`,
dimension `≥ k - 3` and constancy of `target` on all `good` tiles, and exponential MGF bound on
`bad` tiles. -/
lemma buildSubtree_spec {n k : ℕ} {State : Type*}
    (E : PureAffineEngine n State)
    (hk3 : 3 ≤ k) (hkn : k < n)
    (target : (Fin n → ZMod 2) → ZMod 2)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ (fuel : ℕ) (S : State) (eqs : List (AffineEq n))
      (hu : Unitriangular eqs) (hdisj : Disjoint (E.varsS S) (boundVars eqs)),
      (n - k) - eqs.length ≤ fuel →
      eqs.length ≤ (n - k) + 2 →
      (∀ x : Fin n → ZMod 2, (∀ eq ∈ eqs, eq.Sat x) → E.evalS S x = target x) →
      let res := E.buildSubtree (n - k) fuel S eqs hu hdisj
      (∀ x : Fin n → ZMod 2,
        ((res.1 ++ res.2).filter fun T => x ∈ T.points).length =
          if (∀ eq ∈ eqs, eq.Sat x) then 1 else 0) ∧
      (∀ T ∈ res.1,
        k - 3 ≤ T.dim ∧
        ∃ c : ZMod 2, ∀ u : Fin T.dim → ZMod 2, target (T.point u) = c) ∧
      (res.2.map AffineSubspaceTile.mass).sum ≤
        ((2 : ℝ)⁻¹) ^ eqs.length *
          Real.exp (lam * (E.muS S - (43 : ℝ) / 5 * (((n - k : ℕ) : ℝ) - (eqs.length : ℝ))) +
            (((n - k) - eqs.length : ℕ) : ℝ) * (lam ^ 2 * ((33 : ℝ) / 5) ^ 2 / 8)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro S eqs hu hdisj hfuel hdepth heval
      unfold buildSubtree
      by_cases hnt : E.nontrivialS S = true
      · rw [dite_of_pos hnt]
        exact E.badLeafTiles_spec target hlam S hnt eqs hu (by omega)
      · rw [dite_of_neg hnt]
        exact E.trivialLeafTiles_spec hk3 hkn target lam S hnt eqs hu hdisj hdepth heval
  | succ fuel' ih =>
      intro S eqs hu hdisj hfuel hdepth heval
      unfold buildSubtree
      by_cases hnt : E.nontrivialS S = true
      · rw [dite_of_pos hnt]
        dsimp only
        split_ifs with hstop
        · exact E.badLeafTiles_spec target hlam S hnt eqs hu hstop
        · have hlt : eqs.length < n - k := Nat.lt_of_not_ge hstop
          let P := E.stepOracle S hnt
          obtain ⟨hloc, hquant⟩ := E.stepOracle_spec S hnt
          let hpres := P.exec_localValid eqs hu hdisj hloc
          let childFn : {L // L ∈ P.exec [] 0} →
              List (AffineSubspaceTile n) × List (AffineSubspaceTile n) :=
            fun ⟨L, hmem⟩ =>
              let hL := hpres L hmem
              E.buildSubtree (n - k) fuel' L.1 (eqs ++ L.2.1) hL.1 hL.2.1
          have hchild_spec : ∀ xL : {L // L ∈ P.exec [] 0},
              let L := xL.1
              let resL := childFn xL
              (∀ x : Fin n → ZMod 2,
                ((resL.1 ++ resL.2).filter fun T => x ∈ T.points).length =
                  if (∀ eq ∈ eqs ++ L.2.1, eq.Sat x) then 1 else 0) ∧
              (∀ T ∈ resL.1,
                k - 3 ≤ T.dim ∧
                ∃ c : ZMod 2, ∀ u : Fin T.dim → ZMod 2, target (T.point u) = c) ∧
              (resL.2.map AffineSubspaceTile.mass).sum ≤
                ((2 : ℝ)⁻¹) ^ (eqs ++ L.2.1).length *
                  Real.exp (lam * (E.muS L.1 - (43 : ℝ) / 5 *
                      (((n - k : ℕ) : ℝ) - ((eqs ++ L.2.1).length : ℝ))) +
                    (((n - k) - (eqs ++ L.2.1).length : ℕ) : ℝ) *
                      (lam ^ 2 * ((33 : ℝ) / 5) ^ 2 / 8)) := by
            intro ⟨L, hmem⟩
            have hlen : L.2.1.length = L.2.2.1 := P.exec_length L hmem
            obtain ⟨ht1, ht3, _, _, _⟩ := hquant.1 L hmem
            have hL := hpres L hmem
            refine ih L.1 (eqs ++ L.2.1) hL.1 hL.2.1 ?_ ?_ ?_
            · simp only [List.length_append, hlen]; omega
            · simp only [List.length_append, hlen]; omega
            · intro x hx
              have hx_eqs : ∀ eq ∈ eqs, eq.Sat x :=
                fun eq heq => hx eq (List.mem_append_left _ heq)
              have hx_new : ∀ eq ∈ L.2.1, eq.Sat x :=
                fun eq heq => hx eq (List.mem_append_right _ heq)
              rw [hL.2.2 x hx_new, heval x hx_eqs]
          refine ⟨?_, ?_, ?_⟩
          · intro x
            change ((((P.exec [] 0).attach.map childFn).flatMap Prod.fst ++
              ((P.exec [] 0).attach.map childFn).flatMap Prod.snd).filter
                fun T => decide (x ∈ T.points)).length = _
            rw [filter_flatMap_pair_length]
            by_cases hx : ∀ eq ∈ eqs, eq.Sat x
            · rw [ite_of_pos hx]
              rw [list_attach_nat_sum_eq (P.exec [] 0) _
                (fun L => if decide (∀ eq ∈ L.2.1, eq.Sat x) then 1 else 0)]
              · rw [list_sum_ite_eq_filter_length]
                exact P.exec_filter_sat x
              · intro ⟨L, hmem⟩ _
                have hp := (hchild_spec ⟨L, hmem⟩).1 x
                have hiff : (∀ eq ∈ eqs ++ L.2.1, eq.Sat x) ↔ (∀ eq ∈ L.2.1, eq.Sat x) := by
                  constructor
                  · intro hall eq heq; exact hall eq (List.mem_append_right _ heq)
                  · intro hnew eq heq
                    rcases List.mem_append.mp heq with ha | hb
                    · exact hx eq ha
                    · exact hnew eq hb
                by_cases hnew : ∀ eq ∈ L.2.1, eq.Sat x
                · have hall : ∀ eq ∈ eqs ++ L.2.1, eq.Sat x := hiff.mpr hnew
                  have hd : decide (∀ eq ∈ L.2.1, eq.Sat x) = true := decide_eq_true hnew
                  rw [ite_of_pos hall] at hp
                  rw [hd]
                  exact hp
                · have hall : ¬ (∀ eq ∈ eqs ++ L.2.1, eq.Sat x) := fun h => hnew (hiff.mp h)
                  have hd : decide (∀ eq ∈ L.2.1, eq.Sat x) = false := decide_eq_false hnew
                  rw [ite_of_neg hall] at hp
                  rw [hd]
                  exact hp
            · rw [ite_of_neg hx]
              rw [list_attach_nat_sum_eq (P.exec [] 0) _ (fun _ => 0)]
              · simp
              · intro ⟨L, hmem⟩ _
                have hp := (hchild_spec ⟨L, hmem⟩).1 x
                have hall : ¬ (∀ eq ∈ eqs ++ L.2.1, eq.Sat x) := fun h =>
                  hx fun eq heq => h eq (List.mem_append_left _ heq)
                rw [ite_of_neg hall] at hp
                exact hp
          · intro T hT
            change T ∈ ((P.exec [] 0).attach.map childFn).flatMap Prod.fst at hT
            rcases List.mem_flatMap.mp hT with ⟨pair, hpair, hT1⟩
            rcases List.mem_map.mp hpair with ⟨xL, _, rfl⟩
            exact (hchild_spec xL).2.1 T hT1
          · change ((((P.exec [] 0).attach.map childFn).flatMap Prod.snd).map
              AffineSubspaceTile.mass).sum ≤ _
            rw [flatMap_snd_mass_sum]
            let V : ℝ := lam ^ 2 * ((33 : ℝ) / 5) ^ 2 / 8
            have hV_nonneg : 0 ≤ V := by dsimp [V]; positivity
            let baseExp : ℝ :=
              lam * (E.muS S - (43 : ℝ) / 5 * (((n - k : ℕ) : ℝ) - (eqs.length : ℝ))) +
                ((((n - k) - eqs.length : ℕ) : ℝ) - 1) * V
            let C0 : ℝ := ((2 : ℝ)⁻¹) ^ eqs.length * Real.exp baseExp
            have hC0_nonneg : 0 ≤ C0 := by dsimp [C0]; positivity
            have h_each : ∀ xL ∈ (P.exec [] 0).attach,
                ((childFn xL).2.map AffineSubspaceTile.mass).sum ≤
                  C0 * ((((2 : ℝ)⁻¹) ^ xL.1.2.2.1) *
                    Real.exp (lam * ((43 : ℝ) / 5 * (xL.1.2.2.1 : ℝ) - xL.1.2.2.2))) := by
              intro ⟨L, hmem⟩ _
              by_cases hntL : E.nontrivialS L.1 = true
              · have hih := (hchild_spec ⟨L, hmem⟩).2.2
                have hlen : (eqs ++ L.2.1).length = eqs.length + L.2.2.1 := by
                  rw [List.length_append, P.exec_length L hmem]
                obtain ⟨ht1, _, _, _, hdrop_fn⟩ := hquant.1 L hmem
                have hdrop : L.2.2.2 ≤ E.muS S - E.muS L.1 := hdrop_fn hntL
                have hrem_nat : ((n - k) - (eqs.length + L.2.2.1) : ℕ) + 1 ≤
                    (n - k) - eqs.length := by omega
                have hrem_real :
                    (((n - k) - (eqs.length + L.2.2.1) : ℕ) : ℝ) ≤
                      (((n - k) - eqs.length : ℕ) : ℝ) - 1 := by
                  have hc : (((n - k) - (eqs.length + L.2.2.1) : ℕ) : ℝ) + 1 ≤
                      (((n - k) - eqs.length : ℕ) : ℝ) := by
                    exact_mod_cast hrem_nat
                  linarith
                have hexp_arg :
                    lam * (E.muS L.1 - (43 : ℝ) / 5 *
                        (((n - k : ℕ) : ℝ) - ((eqs.length + L.2.2.1 : ℕ) : ℝ))) +
                      (((n - k) - (eqs.length + L.2.2.1) : ℕ) : ℝ) * V ≤
                    baseExp + lam * ((43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2) := by
                  dsimp [baseExp]
                  push_cast
                  have hV_step :
                      (((n - k) - (eqs.length + L.2.2.1) : ℕ) : ℝ) * V ≤
                        ((((n - k) - eqs.length : ℕ) : ℝ) - 1) * V :=
                    mul_le_mul_of_nonneg_right hrem_real hV_nonneg
                  have hmu_step :
                      lam * (E.muS L.1 - (43 : ℝ) / 5 *
                          (((n - k : ℕ) : ℝ) - ((eqs.length : ℝ) + (L.2.2.1 : ℝ)))) ≤
                        lam * (E.muS S - (43 : ℝ) / 5 * (((n - k : ℕ) : ℝ) - (eqs.length : ℝ))) +
                          lam * ((43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2) := by
                    have hlin :
                        E.muS L.1 - (43 : ℝ) / 5 *
                            (((n - k : ℕ) : ℝ) - ((eqs.length : ℝ) + (L.2.2.1 : ℝ))) ≤
                          (E.muS S - (43 : ℝ) / 5 * (((n - k : ℕ) : ℝ) - (eqs.length : ℝ))) +
                            ((43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2) := by linarith
                    calc
                      lam * (E.muS L.1 - (43 : ℝ) / 5 *
                          (((n - k : ℕ) : ℝ) - ((eqs.length : ℝ) + (L.2.2.1 : ℝ))))
                        ≤ lam * ((E.muS S - (43 : ℝ) / 5 *
                            (((n - k : ℕ) : ℝ) - (eqs.length : ℝ))) +
                            ((43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2)) :=
                          mul_le_mul_of_nonneg_left hlin hlam
                      _ = _ := by ring
                  linarith
                rw [hlen] at hih
                calc
                  ((childFn ⟨L, hmem⟩).2.map AffineSubspaceTile.mass).sum
                    ≤ ((2 : ℝ)⁻¹) ^ (eqs.length + L.2.2.1) *
                        Real.exp (baseExp +
                          lam * ((43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2)) := by
                        refine hih.trans ?_
                        exact mul_le_mul_of_nonneg_left
                          (Real.exp_le_exp.mpr hexp_arg) (by positivity)
                  _ = C0 * ((((2 : ℝ)⁻¹) ^ L.2.2.1) *
                        Real.exp (lam * ((43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2))) := by
                        dsimp [C0]
                        rw [pow_add, Real.exp_add]
                        ring
              · have hnil : (childFn ⟨L, hmem⟩).2 = [] :=
                  E.buildSubtree_snd_eq_nil_of_trivial (n - k) fuel' L.1 hntL _ _ _
                rw [hnil, List.map_nil, List.sum_nil]
                positivity
            have hsum_le :=
              list_attach_sum_le (P.exec [] 0)
                (fun xL => ((childFn xL).2.map AffineSubspaceTile.mass).sum)
                (fun L => C0 * ((((2 : ℝ)⁻¹) ^ L.2.2.1) *
                  Real.exp (lam * ((43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2))))
                h_each
            have hfactor :
                ((P.exec [] 0).map fun L =>
                  C0 * ((((2 : ℝ)⁻¹) ^ L.2.2.1) *
                    Real.exp (lam * ((43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2)))).sum =
                C0 * ((P.exec [] 0).map fun L =>
                  (((2 : ℝ)⁻¹) ^ L.2.2.1) *
                    Real.exp (lam * ((43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2))).sum := by
              have hmul : ∀ (xs : List (State × List (AffineEq n) × ℕ × ℝ)),
                  (xs.map fun L =>
                    C0 * ((((2 : ℝ)⁻¹) ^ L.2.2.1) *
                      Real.exp (lam * ((43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2)))).sum =
                  C0 * (xs.map fun L =>
                    (((2 : ℝ)⁻¹) ^ L.2.2.1) *
                      Real.exp (lam * ((43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2))).sum := by
                intro xs
                induction xs with
                | nil => simp
                | cons _ _ ihx => simp only [List.map_cons, List.sum_cons, ihx, mul_add]
              exact hmul (P.exec [] 0)
            let items : List (ℝ × ℝ) :=
              (P.exec [] 0).map fun L =>
                (((2 : ℝ)⁻¹) ^ L.2.2.1, (43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2)
            have hhoeff :=
              finite_hoeffding_step (a := -(23 : ℝ) / 5) (b := (2 : ℝ)) (t := lam)
                (by norm_num) (by norm_num) hlam items
                (by
                  intro py hpy
                  rcases List.mem_map.mp hpy with ⟨L, hL, rfl⟩
                  obtain ⟨_, _, hlo, hhi, _⟩ := hquant.1 L hL
                  exact ⟨by positivity, hlo, hhi⟩)
                (by
                  dsimp [items]
                  rw [List.map_map]
                  exact P.exec_prob_sum)
                (by
                  dsimp [items]
                  rw [List.map_map]
                  exact hquant.2)
            have hitems_eq :
                (items.map fun py => py.1 * Real.exp (lam * py.2)).sum =
                  ((P.exec [] 0).map fun L =>
                    (((2 : ℝ)⁻¹) ^ L.2.2.1) *
                      Real.exp (lam * ((43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2))).sum := by
              dsimp [items]
              rw [List.map_map]
              rfl
            rw [hitems_eq] at hhoeff
            have hV_eq : lam ^ 2 * ((2 : ℝ) - -(23 : ℝ) / 5) ^ 2 / 8 = V := by
              dsimp [V]
              ring
            rw [hV_eq] at hhoeff
            calc
              (((P.exec [] 0).attach.map fun a =>
                  ((childFn a).2.map AffineSubspaceTile.mass).sum)).sum
                ≤ C0 * ((P.exec [] 0).map fun L =>
                    (((2 : ℝ)⁻¹) ^ L.2.2.1) *
                      Real.exp (lam * ((43 : ℝ) / 5 * (L.2.2.1 : ℝ) - L.2.2.2))).sum := by
                    rwa [hfactor] at hsum_le
              _ ≤ C0 * Real.exp V := mul_le_mul_of_nonneg_left hhoeff hC0_nonneg
              _ = ((2 : ℝ)⁻¹) ^ eqs.length *
                    Real.exp (lam * (E.muS S - (43 : ℝ) / 5 *
                        (((n - k : ℕ) : ℝ) - (eqs.length : ℝ))) +
                      (((n - k) - eqs.length : ℕ) : ℝ) * V) := by
                    dsimp [C0, baseExp]
                    rw [mul_assoc, ← Real.exp_add]
                    congr 2
                    ring
      · rw [dite_of_neg hnt]
        exact E.trivialLeafTiles_spec hk3 hkn target lam S hnt eqs hu hdisj hdepth heval

/-- Top-level concentration theorem turning a `PureAffineEngine n State` and root state `S₀` with
`μ(S₀) ≤ (43/5) n - Δ` (whenever `S₀` is nontrivial) into a global disjoint affine-subspace
partition meeting the exact bounds of `Claim.b2_pureAffine_subspace_partition_26n`. -/
theorem run_partition {n k : ℕ} {State : Type*}
    (E : PureAffineEngine n State)
    (hk3 : 3 ≤ k) (hkn : k < n)
    {Δ : ℝ} (hΔ : (43 : ℝ) / 5 * (k : ℝ) < Δ)
    (S₀ : State) (target : (Fin n → ZMod 2) → ZMod 2)
    (heval₀ : ∀ x : Fin n → ZMod 2, E.evalS S₀ x = target x)
    (hmu₀ : E.nontrivialS S₀ = true → E.muS S₀ ≤ (43 : ℝ) / 5 * (n : ℝ) - Δ) :
    ∃ (good bad : List (AffineSubspaceTile n)),
      IsDisjointAffinePartition good bad ∧
      (∀ T ∈ good,
        k - 3 ≤ T.dim ∧
        ∃ c : ZMod 2, ∀ u : Fin T.dim → ZMod 2, target (T.point u) = c) ∧
      (bad.map AffineSubspaceTile.mass).sum ≤
        Real.exp (- (Δ - (43 : ℝ) / 5 * (k : ℝ)) ^ 2 /
          ((1089 : ℝ) / 50 * ((n - k : ℕ) : ℝ))) := by
  let D : ℝ := Δ - (43 : ℝ) / 5 * (k : ℝ)
  have hD_pos : 0 < D := sub_pos.mpr hΔ
  have hR_pos_nat : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hR_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr hR_pos_nat
  let W : ℝ := (33 : ℝ) / 5
  let lam : ℝ := 4 * D / (((n - k : ℕ) : ℝ) * W ^ 2)
  have hlam : 0 ≤ lam := by dsimp [lam, W]; positivity
  have hdisj₀ : Disjoint (E.varsS S₀) (boundVars ([] : List (AffineEq n))) := by
    simp [boundVars]
  let res := E.buildSubtree (n - k) (n - k) S₀ [] Unitriangular.nil hdisj₀
  have hspec :=
    E.buildSubtree_spec hk3 hkn target hlam (n - k) S₀ [] Unitriangular.nil hdisj₀
      (by simp) (by simp) (fun x _ => heval₀ x)
  refine ⟨res.1, res.2, ?_, hspec.2.1, ?_⟩
  · intro x
    have hp := hspec.1 x
    simpa using hp
  · by_cases hnt₀ : E.nontrivialS S₀ = true
    · have hmass := hspec.2.2
      simp only [List.length_nil, pow_zero, one_mul, Nat.cast_zero, sub_zero,
        Nat.sub_zero] at hmass
      have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
      have hmu_bound : E.muS S₀ - (43 : ℝ) / 5 * ((n - k : ℕ) : ℝ) ≤ -D := by
        have h0 := hmu₀ hnt₀
        rw [hnk_cast]
        dsimp [D]
        linarith
      have hexp_opt :
          lam * (E.muS S₀ - (43 : ℝ) / 5 * ((n - k : ℕ) : ℝ)) +
            ((n - k : ℕ) : ℝ) * (lam ^ 2 * ((33 : ℝ) / 5) ^ 2 / 8) ≤
          - D ^ 2 / ((1089 : ℝ) / 50 * ((n - k : ℕ) : ℝ)) := by
        calc
          lam * (E.muS S₀ - (43 : ℝ) / 5 * ((n - k : ℕ) : ℝ)) +
              ((n - k : ℕ) : ℝ) * (lam ^ 2 * ((33 : ℝ) / 5) ^ 2 / 8)
            ≤ lam * (-D) + ((n - k : ℕ) : ℝ) * (lam ^ 2 * ((33 : ℝ) / 5) ^ 2 / 8) := by
                linarith [mul_le_mul_of_nonneg_left hmu_bound hlam]
          _ = - D ^ 2 / ((1089 : ℝ) / 50 * ((n - k : ℕ) : ℝ)) := by
                dsimp [lam, W]
                have hRne : ((n - k : ℕ) : ℝ) ≠ 0 := hR_pos.ne'
                field_simp [hRne]
                ring
      exact hmass.trans (Real.exp_le_exp.mpr hexp_opt)
    · have hnil : res.2 = [] :=
        E.buildSubtree_snd_eq_nil_of_trivial (n - k) (n - k) S₀ hnt₀ [] Unitriangular.nil hdisj₀
      rw [hnil, List.map_nil, List.sum_nil]
      positivity

end PureAffineEngine

end TruthMines.Results.B2AffineCorrelation26n
