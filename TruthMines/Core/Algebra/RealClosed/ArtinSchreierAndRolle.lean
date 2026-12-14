module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Sign.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.Zorn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Artin–Schreier Real Closure, Real Closedness of `ℝ`, and Algebraic Calculus on `IsRealClosed`

Establishes the foundational algebraic and real-algebraic-geometric infrastructure for real closed
ordered fields (`[Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]`):

1. **Real Closedness of `ℝ` (`Real.instIsRealClosed`)**:
   Every nonnegative real is a square (`Real.mul_self_sqrt`) and every odd-degree real polynomial
   has a real root (via `Irreducible.natDegree_le_two`).
2. **Artin–Schreier Preorderings and Real Closure (`exists_realClosed_ordered_extension`)**:
   - Any subsemiring `Q₀` of a field `F` containing all squares and excluding `-1` extends to a
     total, antisymmetric positive cone `Q ≥ Q₀` (`exists_total_cone_extending`).
   - Over any ordered field `R`, no odd-degree polynomial divides `1 + s` for a sum of squares `s`
     in `R[X]` (`not_odd_natDegree_dvd_one_add_sumSq`), and every non-square `a > 0` admits an
     explicit positive-cone extension on `QuadraticAlgebra R a 0`.
   - By Zorn's lemma on ordered subfields of `AlgebraicClosure K`, every ordered field `K` embeds
     via a strictly monotone ring homomorphism `f : K →+* R` into a real closed ordered field `R`
     in the same universe.
3. **Artin's Sylow-2 Theorem and Irreducible Factorization over `IsRealClosed`**:
   For any real closed ordered field `R`, every irreducible polynomial in `R[X]` has degree `1` or
   `2` (`IsRealClosed.irreducible_natDegree_le_two`), and every nonzero polynomial in `R[X]`
   factors into a nonzero constant, linear factors `(X - C r)`, and a factor `q` taking strictly
   positive values everywhere on `R` (`IsRealClosed.exists_linear_pos_factorization`).
4. **Algebraic Intermediate Value Theorem, Rolle's Theorem, and Mean Value Theorem**:
   Purely algebraic proofs of `IsRealClosed.exists_root_Ioo`, constant sign on root-free intervals,
   `IsRealClosed.exists_derivative_root_Ioo`, `IsRealClosed.exists_derivative_eq_slope_Ioo`, and
   strict monotonicity/antitonicity on derivative-sign-definite intervals over arbitrary real
   closed ordered fields `R`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Algebra.RealClosed

open Polynomial
open scoped QuadraticAlgebra

/-! ## Section 1: `ℝ` is a Real Closed Field -/

section RealIsRealClosed

private theorem exists_irreducible_odd_factor {F : Type*} [Field F] {p : F[X]}
    (hp : Odd p.natDegree) :
    ∃ q : F[X], Irreducible q ∧ q ∣ p ∧ Odd q.natDegree := by
  induction hdeg : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    have hd_pos : 0 < d := by
      rcases hp with ⟨k, hk⟩
      omega
    have hp0 : p ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hdeg
      omega
    have hnotunit : ¬ IsUnit p := by
      intro hu
      have h0 := natDegree_eq_zero_of_isUnit hu
      omega
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotunit hp0
    rcases hq_dvd with ⟨r, rfl⟩
    have hq0 : q ≠ 0 := hq_irr.ne_zero
    have hr0 : r ≠ 0 := right_ne_zero_of_mul hp0
    have hsum : q.natDegree + r.natDegree = d := by
      rw [← hdeg, natDegree_mul hq0 hr0]
    rcases Nat.even_or_odd q.natDegree with hq_even | hq_odd
    · have hr_odd : Odd r.natDegree := by
        rcases hp with ⟨k₁, hk₁⟩
        rcases hq_even with ⟨k₂, hk₂⟩
        refine ⟨k₁ - k₂, ?_⟩
        omega
      have hq_pos : 0 < q.natDegree := hq_irr.natDegree_pos
      have hr_lt : r.natDegree < d := by omega
      obtain ⟨q', hq'_irr, hq'_dvd, hq'_odd⟩ := ih r.natDegree hr_lt hr_odd rfl
      exact ⟨q', hq'_irr, dvd_mul_of_dvd_right hq'_dvd q, hq'_odd⟩
    · exact ⟨q, hq_irr, dvd_mul_right q r, hq_odd⟩

/-- Every odd-degree polynomial over `ℝ` has a real root. -/
theorem Real.exists_isRoot_of_odd_natDegree {p : ℝ[X]} (hp : Odd p.natDegree) :
    ∃ x : ℝ, p.IsRoot x := by
  obtain ⟨q, hq_irr, hq_dvd, hq_odd⟩ := exists_irreducible_odd_factor hp
  have hle2 : q.natDegree ≤ 2 := hq_irr.natDegree_le_two
  have hpos : 0 < q.natDegree := hq_irr.natDegree_pos
  have hdeg1 : q.natDegree = 1 := by
    rcases hq_odd with ⟨k, hk⟩
    omega
  obtain ⟨x, hx⟩ :=
    exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos one_pos).mpr hdeg1)
  rcases hq_dvd with ⟨r, rfl⟩
  refine ⟨x, ?_⟩
  rw [IsRoot.def, eval_mul, hx, zero_mul]

/-- `ℝ` is a real closed field. -/
instance Real.instIsRealClosed : IsRealClosed ℝ :=
  IsRealClosed.of_linearOrderedField
    (fun {x} hx => ⟨Real.sqrt x, (Real.mul_self_sqrt hx).symm⟩)
    (fun hf => Real.exists_isRoot_of_odd_natDegree hf)

end RealIsRealClosed

/-! ## Section 2: Artin–Schreier Preorderings and Real Closure Existence -/

section ArtinSchreier

universe u

/-- A field preordering (positive-cone candidate): a subsemiring containing all squares and
excluding `-1`. -/
structure IsPreordering {F : Type u} [Field F] (Q : Subsemiring F) : Prop where
  sq_mem : ∀ x : F, x * x ∈ Q
  neg_one_notMem : (-1 : F) ∉ Q

/-- **Artin–Schreier Cone Extension Lemma**:
Any subsemiring `Q₀` of a field `F` containing all squares and excluding `-1` extends to a total,
antisymmetric positive cone `Q ≥ Q₀` on `F`. -/
theorem exists_total_cone_extending {F : Type u} [Field F] (Q₀ : Subsemiring F)
    (hsq₀ : ∀ x : F, x * x ∈ Q₀) (hneg₀ : (-1 : F) ∉ Q₀) :
    ∃ Q : Subsemiring F, Q₀ ≤ Q ∧ IsPreordering Q ∧
      (∀ x : F, x ∈ Q → -x ∈ Q → x = 0) ∧
      (∀ x : F, x ∈ Q ∨ -x ∈ Q) := by
  let S : Set (Subsemiring F) := {Q | Q₀ ≤ Q ∧ IsPreordering Q}
  have hQ₀S : Q₀ ∈ S := ⟨le_rfl, ⟨hsq₀, hneg₀⟩⟩
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch
    by_cases hne : c.Nonempty
    · have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
      rcases hne with ⟨Q₁, hQ₁⟩
      let ub : Subsemiring F :=
        { carrier := ⋃ Q ∈ c, (Q : Set F)
          mul_mem' := by
            intro a b ha hb
            rw [Set.mem_iUnion₂] at ha hb ⊢
            rcases ha with ⟨Qa, hQa, ha₁⟩
            rcases hb with ⟨Qb, hQb, hb₂⟩
            obtain ⟨Qc, hQc, h₁₃, h₂₃⟩ := hdir Qa hQa Qb hQb
            exact ⟨Qc, hQc, Qc.mul_mem (h₁₃ ha₁) (h₂₃ hb₂)⟩
          one_mem' := Set.mem_iUnion₂.mpr ⟨Q₁, hQ₁, Q₁.one_mem⟩
          add_mem' := by
            intro a b ha hb
            rw [Set.mem_iUnion₂] at ha hb ⊢
            rcases ha with ⟨Qa, hQa, ha₁⟩
            rcases hb with ⟨Qb, hQb, hb₂⟩
            obtain ⟨Qc, hQc, h₁₃, h₂₃⟩ := hdir Qa hQa Qb hQb
            exact ⟨Qc, hQc, Qc.add_mem (h₁₃ ha₁) (h₂₃ hb₂)⟩
          zero_mem' := Set.mem_iUnion₂.mpr ⟨Q₁, hQ₁, Q₁.zero_mem⟩ }
      refine ⟨ub, ⟨?_, ⟨?_, ?_⟩⟩, fun z hz x hx => Set.mem_iUnion₂.mpr ⟨z, hz, hx⟩⟩
      · intro x hx
        exact Set.mem_iUnion₂.mpr ⟨Q₁, hQ₁, (hc hQ₁).1 hx⟩
      · intro x
        exact Set.mem_iUnion₂.mpr ⟨Q₁, hQ₁, (hc hQ₁).2.sq_mem x⟩
      · intro hneg
        have hneg' : (-1 : F) ∈ ⋃ Q ∈ c, (Q : Set F) := hneg
        rw [Set.mem_iUnion₂] at hneg'
        rcases hneg' with ⟨Q₂, hQ₂, hm⟩
        exact (hc hQ₂).2.neg_one_notMem hm
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨Q₀, hQ₀S, by simp⟩
  obtain ⟨Q, ⟨hQ₀Q, hQS⟩, hQmax⟩ := zorn_le₀ S hchain
  have hanti : ∀ x : F, x ∈ Q → -x ∈ Q → x = 0 := by
    intro x hx hnx
    by_contra hx0
    have hinv2 : x⁻¹ * x⁻¹ ∈ Q := hQS.sq_mem x⁻¹
    have hxinv : x⁻¹ ∈ Q := by
      have h1 : x * (x⁻¹ * x⁻¹) ∈ Q := Q.mul_mem hx hinv2
      have h2 : x * (x⁻¹ * x⁻¹) = x⁻¹ := by field_simp [hx0]
      rwa [h2] at h1
    have hneg1 : (-x) * x⁻¹ ∈ Q := Q.mul_mem hnx hxinv
    have h3 : (-x) * x⁻¹ = -1 := by field_simp [hx0]
    rw [h3] at hneg1
    exact hQS.neg_one_notMem hneg1
  have htot : ∀ x : F, x ∈ Q ∨ -x ∈ Q := by
    intro a
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨ha, hna⟩
    let mkCone (u : F) : Subsemiring F :=
      { carrier := {z : F | ∃ p ∈ Q, ∃ q ∈ Q, z = p + u * q}
        zero_mem' := ⟨0, Q.zero_mem, 0, Q.zero_mem, by ring⟩
        one_mem' := ⟨1, Q.one_mem, 0, Q.zero_mem, by ring⟩
        add_mem' := by
          rintro _ _ ⟨p₁, hp₁, q₁, hq₁, rfl⟩ ⟨p₂, hp₂, q₂, hq₂, rfl⟩
          exact ⟨p₁ + p₂, Q.add_mem hp₁ hp₂, q₁ + q₂, Q.add_mem hq₁ hq₂, by ring⟩
        mul_mem' := by
          rintro _ _ ⟨p₁, hp₁, q₁, hq₁, rfl⟩ ⟨p₂, hp₂, q₂, hq₂, rfl⟩
          refine ⟨p₁ * p₂ + (u * u) * (q₁ * q₂),
            Q.add_mem (Q.mul_mem hp₁ hp₂) (Q.mul_mem (hQS.sq_mem u) (Q.mul_mem hq₁ hq₂)),
            p₁ * q₂ + q₁ * p₂,
            Q.add_mem (Q.mul_mem hp₁ hq₂) (Q.mul_mem hq₁ hp₂), by ring⟩ }
    have hle_mk (u : F) : Q ≤ mkCone u := fun z hz => ⟨z, hz, 0, Q.zero_mem, by ring⟩
    have hu_mem (u : F) : u ∈ mkCone u := ⟨0, Q.zero_mem, 1, Q.one_mem, by ring⟩
    have hsq_mk (u : F) (x : F) : x * x ∈ mkCone u := hle_mk u (hQS.sq_mem x)
    have hnot_pre_a : ¬ IsPreordering (mkCone a) := fun hpre =>
      ha (hQmax ⟨hQ₀Q.trans (hle_mk a), hpre⟩ (hle_mk a) (hu_mem a))
    have hnot_pre_na : ¬ IsPreordering (mkCone (-a)) := fun hpre =>
      hna (hQmax ⟨hQ₀Q.trans (hle_mk (-a)), hpre⟩ (hle_mk (-a)) (hu_mem (-a)))
    have hneg1_a : (-1 : F) ∈ mkCone a := by
      by_contra h1
      exact hnot_pre_a ⟨hsq_mk a, h1⟩
    have hneg1_na : (-1 : F) ∈ mkCone (-a) := by
      by_contra h1
      exact hnot_pre_na ⟨hsq_mk (-a), h1⟩
    rcases hneg1_a with ⟨p₁, hp₁, q₁, hq₁, heq₁⟩
    rcases hneg1_na with ⟨p₂, hp₂, q₂, hq₂, heq₂⟩
    have hq₁0 : q₁ ≠ 0 := by
      rintro rfl
      rw [mul_zero, add_zero] at heq₁
      exact hQS.neg_one_notMem (heq₁ ▸ hp₁)
    have hsum_q : q₁ + q₂ ∈ Q := Q.add_mem hq₁ hq₂
    have hsum_ne : q₁ + q₂ ≠ 0 := by
      intro hzero
      have hnq : -q₁ = q₂ := by linear_combination -hzero
      exact hq₁0 (hanti q₁ hq₁ (hnq.symm ▸ hq₂))
    have hcomb : -(q₁ + q₂) = p₁ * q₂ + p₂ * q₁ := by
      linear_combination q₂ * heq₁ + q₁ * heq₂
    have hneg_sum_mem : -(q₁ + q₂) ∈ Q := by
      rw [hcomb]
      exact Q.add_mem (Q.mul_mem hp₁ hq₂) (Q.mul_mem hp₂ hq₁)
    exact hsum_ne (hanti (q₁ + q₂) hsum_q hneg_sum_mem)
  exact ⟨Q, hQ₀Q, hQS, hanti, htot⟩

private theorem sum_sq_poly_natDegree_even {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (gs : List R[X]) :
    let L : R[X] := 1 + (gs.map fun g => g * g).sum
    L ≠ 0 ∧ Even L.natDegree ∧ L.natDegree ≤ 2 * (gs.map natDegree).foldr max 0 := by
  have hsum_nonneg_coeff_zero : ∀ l : List R[X],
      (0 : R) ≤ ((l.map fun g => g * g).sum).coeff 0 := by
    intro l
    induction l with
    | nil => simp
    | cons g rest ih =>
      simp only [List.map_cons, List.sum_cons, coeff_add, mul_coeff_zero]
      exact add_nonneg (mul_self_nonneg (g.coeff 0)) ih
  intro L
  let M := (gs.map natDegree).foldr max 0
  have hdeg_le_M : ∀ g ∈ gs, g.natDegree ≤ M := by
    intro g hg
    induction gs with
    | nil => cases hg
    | cons h hs ih =>
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact le_max_left _ _
      · exact (ih hg').trans (le_max_right _ _)
  have hL_ne_zero : L ≠ 0 := by
    intro h0
    have hc0 : L.coeff 0 = 0 := by rw [h0, coeff_zero]
    have hL0 : L.coeff 0 = 1 + ((gs.map fun g => g * g).sum).coeff 0 := by
      simp [L]
    have hpos : (0 : R) < L.coeff 0 := by
      rw [hL0]
      linarith [hsum_nonneg_coeff_zero gs]
    exact hpos.ne' hc0
  have hL_le : L.natDegree ≤ 2 * M := by
    dsimp [L]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    have hlist : ∀ l : List R[X], (∀ g ∈ l, g.natDegree ≤ M) →
        ((l.map fun g => g * g).sum).natDegree ≤ 2 * M := by
      intro l hl
      induction l with
      | nil => simp
      | cons g rest ih =>
        simp only [List.map_cons, List.sum_cons]
        refine (natDegree_add_le _ _).trans
          (max_le ?_ (ih fun h hh => hl h (List.mem_cons_of_mem _ hh)))
        have hgM := hl g List.mem_cons_self
        calc
          (g * g).natDegree ≤ g.natDegree + g.natDegree := natDegree_mul_le
          _ ≤ 2 * M := by omega
    exact hlist gs hdeg_le_M
  by_cases hL0_deg : L.natDegree = 0
  · exact ⟨hL_ne_zero, ⟨0, by omega⟩, hL_le⟩
  · have hex_nz : ∃ g ∈ gs, g ≠ 0 ∧ 0 < g.natDegree := by
      by_contra hall
      push Not at hall
      have hsum_deg0 : ((gs.map fun g => g * g).sum).natDegree = 0 := by
        have hlist : ∀ l : List R[X], (∀ g ∈ l, g ≠ 0 → g.natDegree ≤ 0) →
            ((l.map fun g => g * g).sum).natDegree = 0 := by
          intro l hl
          induction l with
          | nil => simp
          | cons g rest ih =>
            simp only [List.map_cons, List.sum_cons]
            apply Nat.eq_zero_of_le_zero
            refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
            · by_cases hg0 : g = 0
              · simp [hg0]
              · have h0 := hl g List.mem_cons_self hg0
                calc (g * g).natDegree ≤ g.natDegree + g.natDegree := natDegree_mul_le
                  _ ≤ 0 := by omega
            · rw [ih (fun h hh => hl h (List.mem_cons_of_mem _ hh))]
        exact hlist gs (fun g hg hnz => hall g hg hnz)
      have hLd0 : L.natDegree = 0 := by
        apply Nat.eq_zero_of_le_zero
        dsimp [L]
        exact (natDegree_add_le _ _).trans (max_le (by simp) (by omega))
      exact hL0_deg hLd0
    let K := ((gs.filter fun g => g ≠ 0).map natDegree).foldr max 0
    have hK_pos : 0 < K := by
      rcases hex_nz with ⟨g₀, hg₀, hnz₀, hpos₀⟩
      have hmem : g₀ ∈ gs.filter (fun g => g ≠ 0) :=
        List.mem_filter.mpr ⟨hg₀, decide_eq_true hnz₀⟩
      have hle : ∀ l : List R[X], g₀ ∈ l → g₀.natDegree ≤ (l.map natDegree).foldr max 0 := by
        intro l hl
        induction l with
        | nil => cases hl
        | cons h hs ih =>
          rcases List.mem_cons.mp hl with rfl | h'
          · exact le_max_left _ _
          · exact (ih h').trans (le_max_right _ _)
      exact lt_of_lt_of_le hpos₀ (hle _ hmem)
    have hnz_le_K : ∀ g ∈ gs, g ≠ 0 → g.natDegree ≤ K := by
      intro g hg hnz
      have hmem : g ∈ gs.filter (fun g => g ≠ 0) :=
        List.mem_filter.mpr ⟨hg, decide_eq_true hnz⟩
      have hle : ∀ l : List R[X], g ∈ l → g.natDegree ≤ (l.map natDegree).foldr max 0 := by
        intro l hl
        induction l with
        | nil => cases hl
        | cons h hs ih =>
          rcases List.mem_cons.mp hl with rfl | h'
          · exact le_max_left _ _
          · exact (ih h').trans (le_max_right _ _)
      exact hle _ hmem
    have hex_att : ∃ g ∈ gs, g ≠ 0 ∧ g.natDegree = K := by
      have hne_filt : (gs.filter fun g => g ≠ 0) ≠ [] := by
        rcases hex_nz with ⟨g₀, hg₀, hnz₀, _⟩
        intro hemp
        have : g₀ ∈ ([] : List R[X]) := hemp ▸ List.mem_filter.mpr ⟨hg₀, decide_eq_true hnz₀⟩
        cases this
      have hlem : ∀ l : List R[X], l ≠ [] →
          ∃ g ∈ l, g.natDegree = (l.map natDegree).foldr max 0 := by
        intro l hl
        induction l with
        | nil => exact (hl rfl).elim
        | cons h hs ih =>
          cases hs with
          | nil => exact ⟨h, List.mem_cons_self, by simp⟩
          | cons h₂ hs₂ =>
            obtain ⟨g', hg', heq'⟩ := ih (List.cons_ne_nil _ _)
            simp only [List.map_cons, List.foldr_cons]
            by_cases hge : (List.foldr max 0 (List.map natDegree (h₂ :: hs₂))) ≤ h.natDegree
            · exact ⟨h, List.mem_cons_self, (max_eq_left hge).symm⟩
            · push Not at hge
              exact ⟨g', List.mem_cons_of_mem _ hg', heq'.trans (max_eq_right hge.le).symm⟩
      obtain ⟨g, hg, heq⟩ := hlem _ hne_filt
      obtain ⟨hgs, hdec⟩ := List.mem_filter.mp hg
      exact ⟨g, hgs, of_decide_eq_true hdec, heq⟩
    have hcoeff_above : ∀ n : ℕ, 2 * K < n → L.coeff n = 0 := by
      intro n hn
      have h10 : (1 : R[X]).coeff n = 0 := coeff_one.trans (ite_eq_right (by omega))
      have hlist : ∀ l : List R[X], (∀ g ∈ l, g ≠ 0 → g.natDegree ≤ K) →
          ((l.map fun g => g * g).sum).coeff n = 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons g rest ih =>
          simp only [List.map_cons, List.sum_cons, coeff_add]
          rw [ih (fun h hh => hl h (List.mem_cons_of_mem _ hh)), add_zero]
          by_cases hg0 : g = 0
          · simp [hg0]
          · apply coeff_eq_zero_of_natDegree_lt
            have hgk := hl g List.mem_cons_self hg0
            calc (g * g).natDegree ≤ g.natDegree + g.natDegree := natDegree_mul_le
              _ ≤ 2 * K := by omega
              _ < n := hn
      simp only [L, coeff_add, h10, zero_add]
      exact hlist gs hnz_le_K
    have hcoeff_2K_pos : 0 < L.coeff (2 * K) := by
      have h10 : (1 : R[X]).coeff (2 * K) = 0 := coeff_one.trans (ite_eq_right (by omega))
      simp only [L, coeff_add, h10, zero_add]
      have hnonneg_each : ∀ g ∈ gs, 0 ≤ (g * g).coeff (2 * K) := by
        intro g hg
        by_cases hg0 : g = 0
        · simp [hg0]
        · have hgk := hnz_le_K g hg hg0
          rcases lt_or_eq_of_le hgk with hlt | heq
          · rw [coeff_eq_zero_of_natDegree_lt]
            calc (g * g).natDegree ≤ g.natDegree + g.natDegree := natDegree_mul_le
              _ < 2 * K := by omega
          · have hmul_deg : (g * g).natDegree = 2 * K := by
              rw [natDegree_mul hg0 hg0, heq]; ring
            have hlc : (g * g).coeff (2 * K) = g.leadingCoeff * g.leadingCoeff := by
              rw [← hmul_deg, ← leadingCoeff, leadingCoeff_mul]
            rw [hlc]
            exact mul_self_nonneg _
      have hpos_att : ∀ g : R[X], g ≠ 0 → g.natDegree = K → 0 < (g * g).coeff (2 * K) := by
        intro g hg0 heq
        have hmul_deg : (g * g).natDegree = 2 * K := by
          rw [natDegree_mul hg0 hg0, heq]; ring
        have hlc : (g * g).coeff (2 * K) = g.leadingCoeff * g.leadingCoeff := by
          rw [← hmul_deg, ← leadingCoeff, leadingCoeff_mul]
        rw [hlc]
        exact mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hg0)
      rcases hex_att with ⟨g_star, hg_star, hnz_star, hdeg_star⟩
      have hlist_pos : ∀ l : List R[X], (∀ g ∈ l, 0 ≤ (g * g).coeff (2 * K)) →
          g_star ∈ l → 0 < ((l.map fun g => g * g).sum).coeff (2 * K) := by
        intro l hnn hmem
        induction l with
        | nil => cases hmem
        | cons h hs ih =>
          simp only [List.map_cons, List.sum_cons, coeff_add]
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · have hrest_nn : ∀ l' : List R[X], (∀ g ∈ l', 0 ≤ (g * g).coeff (2 * K)) →
                0 ≤ ((l'.map fun g => g * g).sum).coeff (2 * K) := by
              intro l' hnn'
              induction l' with
              | nil => simp
              | cons u us ih' =>
                simp only [List.map_cons, List.sum_cons, coeff_add]
                exact add_nonneg (hnn' u List.mem_cons_self)
                  (ih' fun v hv => hnn' v (List.mem_cons_of_mem _ hv))
            have h1 := hpos_att g_star hnz_star hdeg_star
            have h2 := hrest_nn hs (fun v hv => hnn v (List.mem_cons_of_mem _ hv))
            linarith
          · have h1 := hnn h List.mem_cons_self
            have h2 := ih (fun v hv => hnn v (List.mem_cons_of_mem _ hv)) hmem'
            linarith
      exact hlist_pos gs hnonneg_each hg_star
    have hdeg_eq : L.natDegree = 2 * K :=
      natDegree_eq_of_le_of_coeff_ne_zero
        (natDegree_le_iff_coeff_eq_zero.mpr hcoeff_above)
        hcoeff_2K_pos.ne'
    exact ⟨hL_ne_zero, ⟨K, by omega⟩, hL_le⟩

/-- Over any ordered field `R`, no polynomial `f ∈ R[X]` of odd `natDegree` can divide `1 + s` for
a sum of squares `s` in `R[X]`. -/
theorem not_odd_natDegree_dvd_one_add_sumSq {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ∀ {f : R[X]}, Odd f.natDegree → ∀ (gs : List R[X]), ¬ (f ∣ 1 + (gs.map fun g => g * g).sum) := by
  intro f hf_odd
  induction hd : f.natDegree using Nat.strong_induction_on generalizing f with
  | h d ih =>
    intro gs hdvd
    have hd_pos : 0 < d := by rcases hf_odd with ⟨k, hk⟩; omega
    have hf0 : f ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hd; omega
    by_cases hd1 : d = 1
    · have hdeg1 : f.degree = 1 :=
        (degree_eq_iff_natDegree_eq_of_pos one_pos).mpr (hd.trans hd1)
      obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one hdeg1
      rcases hdvd with ⟨q, hq⟩
      have hev := congrArg (eval r) hq
      rw [eval_mul, hr, zero_mul, eval_add, eval_one] at hev
      have hsum_nn : ∀ l : List R[X], 0 ≤ eval r (l.map fun g => g * g).sum := by
        intro l
        induction l with
        | nil => simp
        | cons g rest ih' =>
          simp only [List.map_cons, List.sum_cons, eval_add, eval_mul]
          exact add_nonneg (mul_self_nonneg _) ih'
      linarith [hsum_nn gs]
    · let gs' : List R[X] := gs.map (fun g => g % f)
      have hmod_dvd : f ∣ 1 + (gs'.map fun g => g * g).sum := by
        have hdiff_dvd : ∀ l : List R[X],
            f ∣ (l.map fun g => g * g).sum - ((l.map (· % f)).map fun g => g * g).sum := by
          intro l
          induction l with
          | nil => simp
          | cons g rest ih' =>
            simp only [List.map_cons, List.sum_cons]
            have h1 : g * g - (g % f) * (g % f) = (g - g % f) * (g + g % f) := by ring
            have h2 : f ∣ g - g % f := by
              refine ⟨g / f, ?_⟩
              have hdiv := EuclideanDomain.div_add_mod g f
              calc g - g % f = (f * (g / f) + g % f) - g % f := by rw [hdiv]
                _ = f * (g / f) := by ring
            have h3 : f ∣ g * g - (g % f) * (g % f) := by
              rw [h1]; exact dvd_mul_of_dvd_left h2 _
            convert dvd_add h3 ih' using 1
            ring
        have hsub := hdiff_dvd gs
        have h := dvd_sub hdvd hsub
        convert h using 1
        dsimp [gs']
        ring
      have hdeg_gs' : (gs'.map natDegree).foldr max 0 ≤ d - 1 := by
        have hlist : ∀ l : List R[X],
            (((l.map (· % f)).map natDegree).foldr max 0) ≤ d - 1 := by
          intro l
          induction l with
          | nil => simp
          | cons g rest ih' =>
            simp only [List.map_cons, List.foldr_cons, max_le_iff]
            refine ⟨?_, ih'⟩
            by_cases hrem0 : g % f = 0
            · simp [hrem0]
            · have hlt : (g % f).degree < f.degree := EuclideanDomain.mod_lt g hf0
              have hnatlt : (g % f).natDegree < f.natDegree :=
                natDegree_lt_natDegree hrem0 hlt
              omega
        exact hlist gs
      obtain ⟨hL_nz, hL_even, hL_le⟩ := sum_sq_poly_natDegree_even gs'
      rcases hmod_dvd with ⟨h, hh⟩
      have hh0 : h ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hh
        exact hL_nz hh
      have hdeg_sum : d + h.natDegree = (1 + (gs'.map fun g => g * g).sum).natDegree := by
        rw [← hd, ← natDegree_mul hf0 hh0, ← hh]
      have hh_lt : h.natDegree < d := by omega
      have hh_odd : Odd h.natDegree := by
        rcases hL_even with ⟨m, hm⟩
        rcases hf_odd with ⟨k, hk⟩
        refine ⟨m - k - 1, ?_⟩
        omega
      exact ih h.natDegree hh_lt hh_odd rfl gs' ⟨f, by rw [mul_comm, hh]⟩

/-- Construct a `LinearOrder` on any field `F` equipped with a total, antisymmetric positive cone
`Q : Subsemiring F`. -/
private noncomputable abbrev linearOrderOfCone {F : Type u} [Field F] (Q : Subsemiring F)
    (hanti : ∀ x : F, x ∈ Q → -x ∈ Q → x = 0)
    (htot : ∀ x : F, x ∈ Q ∨ -x ∈ Q) : LinearOrder F :=
  { le := fun a b => b - a ∈ Q
    lt := fun a b => b - a ∈ Q ∧ ¬ (a - b ∈ Q)
    le_refl := fun a => by simp
    le_trans := fun a b c hab hbc => by
      have h := Q.add_mem hbc hab
      have heq : (c - b) + (b - a) = c - a := by ring
      rwa [heq] at h
    lt_iff_le_not_ge := fun _ _ => Iff.rfl
    le_antisymm := fun a b hab hba => by
      have hneg : -(b - a) = a - b := by ring
      have h0 := hanti (b - a) hab (hneg ▸ hba)
      exact (sub_eq_zero.mp h0).symm
    le_total := fun a b => by
      rcases htot (b - a) with h | h
      · exact Or.inl h
      · right
        have heq : -(b - a) = a - b := by ring
        rwa [heq] at h
    toDecidableLE := Classical.decRel _
    toDecidableEq := Classical.decEq _
    toDecidableLT := Classical.decRel _ }

private theorem isStrictOrderedRing_of_cone {F : Type u} [Field F] (Q : Subsemiring F)
    (hanti : ∀ x : F, x ∈ Q → -x ∈ Q → x = 0)
    (htot : ∀ x : F, x ∈ Q ∨ -x ∈ Q) :
    @IsStrictOrderedRing F _ (linearOrderOfCone Q hanti htot).toPartialOrder := by
  let _ : LinearOrder F := linearOrderOfCone Q hanti htot
  have hle_iff (a b : F) : a ≤ b ↔ b - a ∈ Q := Iff.rfl
  have hlt_iff (a b : F) : a < b ↔ b - a ∈ Q ∧ a ≠ b := by
    rw [lt_iff_le_and_ne, hle_iff]
  refine
    { add_le_add_left := fun a b hab c => by
        rw [hle_iff] at hab ⊢
        have heq : (b + c) - (a + c) = b - a := by ring
        rwa [heq]
      le_of_add_le_add_left := fun a b c hab => by
        rw [hle_iff] at hab ⊢
        have heq : (a + c) - (a + b) = c - b := by ring
        rwa [heq] at hab
      zero_le_one := by
        rw [hle_iff, sub_zero]
        exact Q.one_mem
      exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_lt_mul_of_pos_left := fun a ha b c hbc => by
        rw [hlt_iff] at ha hbc ⊢
        rcases ha with ⟨haQ, ha0⟩
        rcases hbc with ⟨hbcQ, hbc0⟩
        rw [sub_zero] at haQ
        have hmul : a * c - a * b = a * (c - b) := by ring
        rw [hmul]
        exact ⟨Q.mul_mem haQ hbcQ, fun heq => hbc0 (mul_left_cancel₀ ha0.symm heq)⟩
      mul_lt_mul_of_pos_right := fun a ha b c hbc => by
        rw [hlt_iff] at ha hbc ⊢
        rcases ha with ⟨haQ, ha0⟩
        rcases hbc with ⟨hbcQ, hbc0⟩
        rw [sub_zero] at haQ
        have hmul : c * a - b * a = (c - b) * a := by ring
        rw [hmul]
        exact ⟨Q.mul_mem hbcQ haQ, fun heq => hbc0 (mul_right_cancel₀ ha0.symm heq)⟩ }

/-- An ordered algebraic subfield `(F, P)` inside `Ω = AlgebraicClosure K` extending `(K, ≤)`. -/
private structure OrderedSubfield {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  field : Subfield (AlgebraicClosure K)
  cone : Subsemiring (AlgebraicClosure K)
  base_le : ∀ x : K, algebraMap K (AlgebraicClosure K) x ∈ field
  cone_le_field : ∀ z, z ∈ cone → z ∈ field
  base_pos : ∀ x : K, 0 ≤ x → algebraMap K (AlgebraicClosure K) x ∈ cone
  neg_one_notMem : (-1 : AlgebraicClosure K) ∉ cone
  antisymm : ∀ z, z ∈ cone → -z ∈ cone → z = 0
  total : ∀ z ∈ field, z ∈ cone ∨ -z ∈ cone

/-- **Artin–Schreier Real Closure Theorem (`exists_realClosed_ordered_extension`)**:
Every ordered field `(K : Type u)` embeds via a strictly monotone ring homomorphism `f : K →+* R`
into a real closed ordered field `(R : Type u)` in the same universe. -/
theorem exists_realClosed_ordered_extension (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    ∃ (R : Type u) (_ : Field R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R)
      (_ : IsRealClosed R) (f : K →+* R), StrictMono f := by
  let Ω : Type u := AlgebraicClosure K
  let ι : K →+* Ω := algebraMap K Ω
  have hι_inj : Function.Injective ι := ι.injective
  let base : OrderedSubfield (K := K) :=
    { field := ι.fieldRange
      cone :=
        { carrier := {z : Ω | ∃ x : K, 0 ≤ x ∧ ι x = z}
          mul_mem' := by
            rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
            exact ⟨x * y, mul_nonneg hx hy, map_mul ι x y⟩
          one_mem' := ⟨1, zero_le_one, map_one ι⟩
          add_mem' := by
            rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
            exact ⟨x + y, add_nonneg hx hy, map_add ι x y⟩
          zero_mem' := ⟨0, le_rfl, map_zero ι⟩ }
      base_le := fun x => ⟨x, rfl⟩
      cone_le_field := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
      base_pos := fun x hx => ⟨x, hx, rfl⟩
      neg_one_notMem := by
        rintro ⟨x, hx, heq⟩
        have h1 : ι (-1) = -1 := (map_neg ι 1).trans (congrArg Neg.neg (map_one ι))
        have hx_eq : x = -1 := hι_inj (heq.trans h1.symm)
        linarith
      antisymm := by
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hy_eq⟩
        have hxy : y = -x := hι_inj (hy_eq.trans (map_neg ι x).symm)
        have hx0 : x = 0 := by linarith
        simp [hx0]
      total := by
        rintro _ ⟨x, rfl⟩
        rcases le_total 0 x with hx | hx
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr ⟨-x, by linarith, map_neg ι x⟩ }
  let instPO : PartialOrder (OrderedSubfield (K := K)) :=
    { le := fun A B => A.field ≤ B.field ∧ A.cone ≤ B.cone
      le_refl := fun _ => ⟨le_rfl, le_rfl⟩
      le_trans := fun _ _ _ h₁ h₂ => ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
      le_antisymm := fun A B h₁ h₂ => by
        cases A; cases B
        simp only [OrderedSubfield.mk.injEq]
        exact ⟨le_antisymm h₁.1 h₂.1, le_antisymm h₁.2 h₂.2⟩ }
  let _ : PartialOrder (OrderedSubfield (K := K)) := instPO
  have hchain_ub : ∀ c : Set (OrderedSubfield (K := K)), IsChain (· ≤ ·) c → BddAbove c := by
    intro c hch
    by_cases hne : c.Nonempty
    · have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
      rcases hne with ⟨A₀, hA₀⟩
      let F_ub : Subfield Ω :=
        { carrier := ⋃ A ∈ c, (A.field : Set Ω)
          mul_mem' := by
            intro a b ha hb
            rw [Set.mem_iUnion₂] at ha hb ⊢
            rcases ha with ⟨A₁, hA₁, ha₁⟩
            rcases hb with ⟨A₂, hA₂, hb₂⟩
            obtain ⟨A₃, hA₃, h₁₃, h₂₃⟩ := hdir A₁ hA₁ A₂ hA₂
            exact ⟨A₃, hA₃, A₃.field.mul_mem (h₁₃.1 ha₁) (h₂₃.1 hb₂)⟩
          one_mem' := Set.mem_iUnion₂.mpr ⟨A₀, hA₀, A₀.field.one_mem⟩
          add_mem' := by
            intro a b ha hb
            rw [Set.mem_iUnion₂] at ha hb ⊢
            rcases ha with ⟨A₁, hA₁, ha₁⟩
            rcases hb with ⟨A₂, hA₂, hb₂⟩
            obtain ⟨A₃, hA₃, h₁₃, h₂₃⟩ := hdir A₁ hA₁ A₂ hA₂
            exact ⟨A₃, hA₃, A₃.field.add_mem (h₁₃.1 ha₁) (h₂₃.1 hb₂)⟩
          zero_mem' := Set.mem_iUnion₂.mpr ⟨A₀, hA₀, A₀.field.zero_mem⟩
          neg_mem' := by
            intro a ha
            rw [Set.mem_iUnion₂] at ha ⊢
            rcases ha with ⟨A₁, hA₁, ha₁⟩
            exact ⟨A₁, hA₁, A₁.field.neg_mem ha₁⟩
          inv_mem' := by
            intro a ha
            rw [Set.mem_iUnion₂] at ha ⊢
            rcases ha with ⟨A₁, hA₁, ha₁⟩
            exact ⟨A₁, hA₁, A₁.field.inv_mem ha₁⟩ }
      let P_ub : Subsemiring Ω :=
        { carrier := ⋃ A ∈ c, (A.cone : Set Ω)
          mul_mem' := by
            intro a b ha hb
            rw [Set.mem_iUnion₂] at ha hb ⊢
            rcases ha with ⟨A₁, hA₁, ha₁⟩
            rcases hb with ⟨A₂, hA₂, hb₂⟩
            obtain ⟨A₃, hA₃, h₁₃, h₂₃⟩ := hdir A₁ hA₁ A₂ hA₂
            exact ⟨A₃, hA₃, A₃.cone.mul_mem (h₁₃.2 ha₁) (h₂₃.2 hb₂)⟩
          one_mem' := Set.mem_iUnion₂.mpr ⟨A₀, hA₀, A₀.cone.one_mem⟩
          add_mem' := by
            intro a b ha hb
            rw [Set.mem_iUnion₂] at ha hb ⊢
            rcases ha with ⟨A₁, hA₁, ha₁⟩
            rcases hb with ⟨A₂, hA₂, hb₂⟩
            obtain ⟨A₃, hA₃, h₁₃, h₂₃⟩ := hdir A₁ hA₁ A₂ hA₂
            exact ⟨A₃, hA₃, A₃.cone.add_mem (h₁₃.2 ha₁) (h₂₃.2 hb₂)⟩
          zero_mem' := Set.mem_iUnion₂.mpr ⟨A₀, hA₀, A₀.cone.zero_mem⟩ }
      let ub : OrderedSubfield (K := K) :=
        { field := F_ub
          cone := P_ub
          base_le := fun x => Set.mem_iUnion₂.mpr ⟨A₀, hA₀, A₀.base_le x⟩
          cone_le_field := by
            intro z hz
            change z ∈ ⋃ A ∈ c, (A.cone : Set Ω) at hz
            change z ∈ ⋃ A ∈ c, (A.field : Set Ω)
            rw [Set.mem_iUnion₂] at hz ⊢
            rcases hz with ⟨A₁, hA₁, hz₁⟩
            exact ⟨A₁, hA₁, A₁.cone_le_field z hz₁⟩
          base_pos := fun x hx => Set.mem_iUnion₂.mpr ⟨A₀, hA₀, A₀.base_pos x hx⟩
          neg_one_notMem := by
            intro hm
            change (-1 : Ω) ∈ ⋃ A ∈ c, (A.cone : Set Ω) at hm
            rw [Set.mem_iUnion₂] at hm
            rcases hm with ⟨A₁, hA₁, hm₁⟩
            exact A₁.neg_one_notMem hm₁
          antisymm := by
            intro z hz hnz
            change z ∈ ⋃ A ∈ c, (A.cone : Set Ω) at hz
            change -z ∈ ⋃ A ∈ c, (A.cone : Set Ω) at hnz
            rw [Set.mem_iUnion₂] at hz hnz
            rcases hz with ⟨A₁, hA₁, hz₁⟩
            rcases hnz with ⟨A₂, hA₂, hnz₂⟩
            obtain ⟨A₃, _, h₁₃, h₂₃⟩ := hdir A₁ hA₁ A₂ hA₂
            exact A₃.antisymm z (h₁₃.2 hz₁) (h₂₃.2 hnz₂)
          total := by
            intro z hz
            change z ∈ ⋃ A ∈ c, (A.field : Set Ω) at hz
            rw [Set.mem_iUnion₂] at hz
            rcases hz with ⟨A₁, hA₁, hz₁⟩
            rcases A₁.total z hz₁ with h | h
            · exact Or.inl (Set.mem_iUnion₂.mpr ⟨A₁, hA₁, h⟩)
            · exact Or.inr (Set.mem_iUnion₂.mpr ⟨A₁, hA₁, h⟩) }
      exact ⟨ub, fun A hA => ⟨fun _ hx => Set.mem_iUnion₂.mpr ⟨A, hA, hx⟩,
        fun _ hx => Set.mem_iUnion₂.mpr ⟨A, hA, hx⟩⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨base, by simp [upperBounds]⟩
  obtain ⟨M, hM_max⟩ := zorn_le hchain_ub
  let R : Type u := ↥M.field
  let subR : R →+* Ω := M.field.subtype
  let Q_R : Subsemiring R :=
    { carrier := {x : R | subR x ∈ M.cone}
      mul_mem' := fun {a b} ha hb => M.cone.mul_mem ha hb
      one_mem' := M.cone.one_mem
      add_mem' := fun {a b} ha hb => M.cone.add_mem ha hb
      zero_mem' := M.cone.zero_mem }
  have hanti_R : ∀ x : R, x ∈ Q_R → -x ∈ Q_R → x = 0 := by
    intro x hx hnx
    ext
    exact M.antisymm x.1 hx hnx
  have htot_R : ∀ x : R, x ∈ Q_R ∨ -x ∈ Q_R := fun x => M.total x.1 x.2
  let lo_R : LinearOrder R := linearOrderOfCone Q_R hanti_R htot_R
  let _ : LinearOrder R := lo_R
  have hsor_R : IsStrictOrderedRing R := isStrictOrderedRing_of_cone Q_R hanti_R htot_R
  have _ : IsStrictOrderedRing R := hsor_R
  have hnonneg_R (x : R) : 0 ≤ x ↔ subR x ∈ M.cone := by
    change subR (x - 0) ∈ M.cone ↔ subR x ∈ M.cone
    rw [sub_zero]
  have hmax_embed : ∀ {E : Type u} [Field E] (Q_E : Subsemiring E),
      IsPreordering Q_E →
      (∀ w : E, w ∈ Q_E → -w ∈ Q_E → w = 0) →
      (∀ w : E, w ∈ Q_E ∨ -w ∈ Q_E) →
      ∀ (j : R →+* E), (∀ r : R, 0 ≤ r → j r ∈ Q_E) →
      ∀ (ψ : E →+* Ω), (∀ r : R, ψ (j r) = subR r) →
      ∀ w : E, ψ w ∈ M.field := by
    intro E _ Q_E hpreE hantiE htotE j hj_pos ψ hψ_comp w
    have hψ_inj : Function.Injective ψ := ψ.injective
    let M' : OrderedSubfield (K := K) :=
      { field := ψ.fieldRange
        cone := Q_E.map ψ
        base_le := fun x => ⟨j ⟨ι x, M.base_le x⟩, hψ_comp ⟨ι x, M.base_le x⟩⟩
        cone_le_field := by rintro _ ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
        base_pos := fun x hx => by
          have hr_pos : (0 : R) ≤ ⟨ι x, M.base_le x⟩ :=
            (hnonneg_R _).mpr (M.base_pos x hx)
          exact ⟨j ⟨ι x, M.base_le x⟩, hj_pos _ hr_pos, hψ_comp _⟩
        neg_one_notMem := by
          rintro ⟨u, hu, heq⟩
          have hu_eq : u = -1 := hψ_inj (heq.trans (by simp))
          exact hpreE.neg_one_notMem (hu_eq ▸ hu)
        antisymm := by
          rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hveq⟩
          have hvu : v = -u := hψ_inj (hveq.trans (map_neg ψ u).symm)
          have hu0 : u = 0 := hantiE u hu (hvu ▸ hv)
          simp [hu0]
        total := by
          rintro _ ⟨u, rfl⟩
          rcases htotE u with hu | hnu
          · exact Or.inl ⟨u, hu, rfl⟩
          · exact Or.inr ⟨-u, hnu, map_neg ψ u⟩ }
    have hM_le_M' : M ≤ M' := by
      refine ⟨fun z hz => ⟨j ⟨z, hz⟩, hψ_comp ⟨z, hz⟩⟩, fun z hz => ?_⟩
      have hzF : z ∈ M.field := M.cone_le_field z hz
      have hr_pos : (0 : R) ≤ ⟨z, hzF⟩ := (hnonneg_R _).mpr hz
      exact ⟨j ⟨z, hzF⟩, hj_pos _ hr_pos, hψ_comp ⟨z, hzF⟩⟩
    have hM'_eq : M' = M := le_antisymm (hM_max hM_le_M') hM_le_M'
    have hw_mem : ψ w ∈ M'.field := ⟨w, rfl⟩
    rwa [hM'_eq] at hw_mem
  have hsq_of_nonneg : ∀ {a : R}, 0 ≤ a → IsSquare a := by
    intro a ha
    by_contra hnsq
    have _ : Fact (¬ IsSquare a) := ⟨hnsq⟩
    let E : Type u := QuadraticAlgebra R a 0
    have hdeg_ne : (X ^ 2 - C (subR a) : Ω[X]).degree ≠ 0 := by
      rw [degree_X_pow_sub_C (by decide) (subR a)]
      decide
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (X ^ 2 - C (subR a) : Ω[X]) hdeg_ne
    have hα_sq : α * α = subR a := by
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sq, sub_eq_zero] at hα
      exact hα
    let ψ : E →+* Ω :=
      { toFun := fun z => subR z.re + subR z.im * α
        map_one' := by
          change subR 1 + subR 0 * α = 1
          simp
        map_mul' := fun z₁ z₂ => by
          change subR (z₁.re * z₂.re + a * z₁.im * z₂.im) +
              subR (z₁.re * z₂.im + z₁.im * z₂.re + 0 * z₁.im * z₂.im) * α =
            (subR z₁.re + subR z₁.im * α) * (subR z₂.re + subR z₂.im * α)
          simp only [map_add, map_mul, zero_mul, add_zero]
          linear_combination -(subR z₁.im * subR z₂.im) * hα_sq
        map_zero' := by
          change subR 0 + subR 0 * α = 0
          simp
        map_add' := fun z₁ z₂ => by
          change subR (z₁.re + z₂.re) + subR (z₁.im + z₂.im) * α =
            (subR z₁.re + subR z₁.im * α) + (subR z₂.re + subR z₂.im * α)
          simp only [map_add]
          ring }
    let C₀ : Subsemiring E :=
      { carrier := {u : E | ∃ (l : List (R × E)), (∀ p ∈ l, 0 ≤ p.1) ∧
          u = (l.map fun p : R × E => QuadraticAlgebra.C p.1 * (p.2 * p.2)).sum}
        zero_mem' := ⟨[], by simp, by simp⟩
        one_mem' := ⟨[(1, 1)], by simp, by ext <;> simp⟩
        add_mem' := by
          rintro _ _ ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, rfl⟩
          refine ⟨l₁ ++ l₂, ?_, by simp [List.map_append, List.sum_append]⟩
          intro p hp
          rcases List.mem_append.mp hp with h | h
          · exact hl₁ p h
          · exact hl₂ p h
        mul_mem' := by
          rintro _ _ ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, rfl⟩
          refine ⟨l₁.flatMap (fun p₁ => l₂.map fun p₂ => (p₁.1 * p₂.1, p₁.2 * p₂.2)), ?_, ?_⟩
          · intro p hp
            rw [List.mem_flatMap] at hp
            rcases hp with ⟨p₁, hp₁, hp₂⟩
            rw [List.mem_map] at hp₂
            rcases hp₂ with ⟨p₂, hp₂, rfl⟩
            exact mul_nonneg (hl₁ p₁ hp₁) (hl₂ p₂ hp₂)
          · induction l₁ with
            | nil => simp
            | cons p₁ rest ih =>
              simp only [List.map_cons, List.sum_cons, add_mul, List.flatMap_cons,
                List.map_append, List.sum_append,
                ih (fun q hq => hl₁ q (List.mem_cons_of_mem _ hq))]
              congr 1
              clear ih hl₁ rest
              induction l₂ with
              | nil => simp
              | cons p₂ rest₂ ih₂ =>
                simp only [List.map_cons, List.sum_cons, mul_add,
                  ih₂ (fun q hq => hl₂ q (List.mem_cons_of_mem _ hq))]
                congr 1
                have hC : (QuadraticAlgebra.C (p₁.1 * p₂.1) : E) =
                    QuadraticAlgebra.C p₁.1 * QuadraticAlgebra.C p₂.1 := by
                  ext <;> simp
                rw [hC]
                ring }
    have hre_nonneg : ∀ z ∈ C₀, 0 ≤ z.re := by
      rintro z ⟨l, hl, rfl⟩
      induction l with
      | nil => simp
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [QuadraticAlgebra.re_add]
        have hp0 : 0 ≤ p.1 := hl p List.mem_cons_self
        have hterm : (QuadraticAlgebra.C p.1 * (p.2 * p.2)).re =
            p.1 * (p.2.re * p.2.re + a * (p.2.im * p.2.im)) := by
          change p.1 * (p.2.re * p.2.re + a * p.2.im * p.2.im) +
              a * 0 * (p.2.re * p.2.im + p.2.im * p.2.re + 0 * p.2.im * p.2.im) =
            p.1 * (p.2.re * p.2.re + a * (p.2.im * p.2.im))
          ring
        rw [hterm]
        have hinner : 0 ≤ p.2.re * p.2.re + a * (p.2.im * p.2.im) :=
          add_nonneg (mul_self_nonneg _) (mul_nonneg ha (mul_self_nonneg _))
        exact add_nonneg (mul_nonneg hp0 hinner)
          (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have hneg1_C₀ : (-1 : E) ∉ C₀ := by
      intro hm
      have hre := hre_nonneg (-1) hm
      have h1 : (-1 : E).re = -1 := rfl
      rw [h1] at hre
      linarith
    have hsq_C₀ : ∀ w : E, w * w ∈ C₀ := fun w =>
      ⟨[(1, w)], by simp, by ext <;> simp⟩
    obtain ⟨Q_E, hC₀_le_QE, hpreE, hantiE, htotE⟩ :=
      exists_total_cone_extending C₀ hsq_C₀ hneg1_C₀
    let jE : R →+* E := algebraMap R E
    have hjE_C (r : R) : jE r = QuadraticAlgebra.C r := congrFun QuadraticAlgebra.C_eq_algebraMap.symm r
    have hα_mem : α ∈ M.field := by
      have h := hmax_embed Q_E hpreE hantiE htotE jE
        (fun r hr => hC₀_le_QE ⟨[(r, 1)], by simpa using hr, by rw [hjE_C]; ext <;> simp⟩)
        ψ (fun r => by rw [hjE_C]; change subR r + subR 0 * α = subR r; simp)
        QuadraticAlgebra.omega
      have hω : ψ QuadraticAlgebra.omega = α := by
        change subR 0 + subR 1 * α = α
        simp
      rwa [hω] at h
    refine hnsq ⟨⟨α, hα_mem⟩, ?_⟩
    ext
    exact hα_sq.symm
  have hodd_root : ∀ {f : R[X]}, Odd f.natDegree → ∃ x : R, f.IsRoot x := by
    intro f hf_odd
    obtain ⟨q, hq_irr, hq_dvd, hq_odd⟩ := exists_irreducible_odd_factor hf_odd
    have _ : Fact (Irreducible q) := ⟨hq_irr⟩
    let E : Type u := AdjoinRoot q
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (q.map subR) (by
      rw [degree_map_eq_of_injective subR.injective]
      exact (degree_pos_of_irreducible hq_irr).ne')
    have hα_eval : eval₂ subR α q = 0 := by
      simpa [IsRoot.def, eval_map] using hα
    let ψ : E →+* Ω := AdjoinRoot.lift subR α hα_eval
    let C₀ : Subsemiring E :=
      { carrier := {z : E | ∃ gs : List R[X], z = AdjoinRoot.mk q ((gs.map fun g => g * g).sum)}
        zero_mem' := ⟨[], by simp⟩
        one_mem' := ⟨[1], by simp⟩
        add_mem' := by
          rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
          exact ⟨l₁ ++ l₂, by simp [List.map_append, List.sum_append]⟩
        mul_mem' := by
          rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
          refine ⟨l₁.flatMap (fun g₁ => l₂.map fun g₂ => g₁ * g₂), ?_⟩
          rw [← map_mul]
          congr 1
          induction l₁ with
          | nil => simp
          | cons g₁ rest ih =>
            simp only [List.map_cons, List.sum_cons, add_mul, List.flatMap_cons,
              List.map_append, List.sum_append, ← ih]
            congr 1
            clear ih rest
            induction l₂ with
            | nil => simp
            | cons g₂ rest₂ ih₂ =>
              simp only [List.map_cons, List.sum_cons, mul_add, ← ih₂]
              ring }
    have hsq_C₀ : ∀ w : E, w * w ∈ C₀ := by
      intro w
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective w
      exact ⟨[g], by simp⟩
    have hneg1_C₀ : (-1 : E) ∉ C₀ := by
      rintro ⟨gs, hgs⟩
      have hzero : AdjoinRoot.mk q (1 + (gs.map fun g => g * g).sum) = 0 := by
        rw [map_add, map_one, ← hgs, add_neg_cancel]
      have hdvd : q ∣ 1 + (gs.map fun g => g * g).sum := AdjoinRoot.mk_eq_zero.mp hzero
      exact not_odd_natDegree_dvd_one_add_sumSq hq_odd gs hdvd
    obtain ⟨Q_E, hC₀_le_QE, hpreE, hantiE, htotE⟩ :=
      exists_total_cone_extending C₀ hsq_C₀ hneg1_C₀
    have hα_mem : α ∈ M.field := by
      have h := hmax_embed Q_E hpreE hantiE htotE (AdjoinRoot.of q)
        (fun r hr => by
          obtain ⟨s, rfl⟩ := hsq_of_nonneg hr
          rw [map_mul]
          exact hC₀_le_QE (hsq_C₀ (AdjoinRoot.of q s)))
        ψ (fun r => AdjoinRoot.lift_of hα_eval)
        (AdjoinRoot.root q)
      have hroot : ψ (AdjoinRoot.root q) = α := AdjoinRoot.lift_root hα_eval
      rwa [hroot] at h
    rcases hq_dvd with ⟨p₂, rfl⟩
    refine ⟨⟨α, hα_mem⟩, ?_⟩
    rw [IsRoot.def, eval_mul]
    have hq0 : q.eval ⟨α, hα_mem⟩ = 0 := by
      apply subR.injective
      rw [map_zero, ← eval₂_hom]
      exact hα_eval
    rw [hq0, zero_mul]
  have hrc_R : IsRealClosed R := IsRealClosed.of_linearOrderedField hsq_of_nonneg hodd_root
  let f : K →+* R :=
    { toFun := fun x => ⟨ι x, M.base_le x⟩
      map_one' := by ext; exact map_one ι
      map_mul' := fun x y => by ext; exact map_mul ι x y
      map_zero' := by ext; exact map_zero ι
      map_add' := fun x y => by ext; exact map_add ι x y }
  have hf_mono : StrictMono f := by
    intro a b hab
    have hpos : 0 < b - a := sub_pos.mpr hab
    have hle : f a ≤ f b := by
      change subR (f b - f a) ∈ M.cone
      have heq : subR (f b - f a) = ι (b - a) := by
        change ι b - ι a = ι (b - a)
        exact (map_sub ι b a).symm
      rw [heq]
      exact M.base_pos (b - a) hpos.le
    refine lt_of_le_of_ne hle ?_
    intro heq
    have : ι a = ι b := congrArg Subtype.val heq
    exact hab.ne (hι_inj this)
  exact ⟨R, inferInstance, lo_R, hsor_R, hrc_R, f, hf_mono⟩

end ArtinSchreier

/-! ## Section 3: Artin's Sylow-2 Theorem and Factorization over `IsRealClosed` -/

section ArtinSylowAndFactorization

universe u

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

private theorem exists_sq_eq_of_nonneg {x : R} (hx : 0 ≤ x) : ∃ s : R, 0 ≤ s ∧ s * s = x := by
  obtain ⟨s₀, rfl⟩ := IsSquare.of_nonneg hx
  refine ⟨|s₀|, abs_nonneg s₀, ?_⟩
  rw [← sq, sq_abs, sq]

private theorem exists_mul_self_quadratic_neg_one (z : QuadraticAlgebra R (-1) 0) :
    ∃ w : QuadraticAlgebra R (-1) 0, w * w = z := by
  by_cases him : z.im = 0
  · rcases le_total 0 z.re with hre | hre
    · obtain ⟨s, _, hs⟩ := exists_sq_eq_of_nonneg hre
      refine ⟨⟨s, 0⟩, ?_⟩
      ext <;> simp [hs, him]
    · obtain ⟨s, _, hs⟩ := exists_sq_eq_of_nonneg (neg_nonneg.mpr hre)
      refine ⟨⟨0, s⟩, ?_⟩
      ext
      · simp [hs]
      · simp [him]
  · have hnorm_pos : 0 < z.re * z.re + z.im * z.im :=
      add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr him)
    obtain ⟨r, hr0, hr_sq⟩ := exists_sq_eq_of_nonneg hnorm_pos.le
    have hre_lt_r : -r < z.re := by
      by_contra hle
      push Not at hle
      have h1 : r ≤ -z.re := by linarith
      have h2 : r * r ≤ (-z.re) * (-z.re) := mul_le_mul h1 h1 hr0 (by linarith)
      have h3 : 0 < z.im * z.im := mul_self_pos.mpr him
      linarith
    have hhalf_pos : 0 < (r + z.re) / 2 := by linarith
    obtain ⟨u, hu0, hu_sq⟩ := exists_sq_eq_of_nonneg hhalf_pos.le
    have hu_pos : 0 < u := lt_of_le_of_ne hu0 (by
      rintro rfl
      linarith)
    let v : R := z.im / (2 * u)
    refine ⟨⟨u, v⟩, ?_⟩
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have h2u_ne : (2 : R) * u ≠ 0 := mul_ne_zero two_ne_zero hu_ne
    ext
    · change u * u + (-1) * v * v = z.re
      dsimp [v]
      have him_sq : z.im * z.im = r * r - z.re * z.re := by linarith
      have h2u2 : 2 * (u * u) = r + z.re := by linarith
      have h4u2_ne : 4 * (u * u) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hu_ne hu_ne)
      apply mul_right_cancel₀ h4u2_ne
      have hv_cancel : (v * v) * (4 * (u * u)) = z.im * z.im := by
        dsimp [v]; field_simp [h2u_ne]; ring
      calc (u * u + -1 * v * v) * (4 * (u * u))
          = (2 * (u * u)) * (2 * (u * u)) - (v * v) * (4 * (u * u)) := by ring
        _ = (r + z.re) * (r + z.re) - (r * r - z.re * z.re) := by rw [h2u2, hv_cancel, him_sq]
        _ = z.re * (2 * (r + z.re)) := by ring
        _ = z.re * (2 * (2 * (u * u))) := by rw [← h2u2]
        _ = z.re * (4 * (u * u)) := by ring
    · change u * v + v * u + 0 * v * v = z.im
      dsimp [v]
      field_simp [h2u_ne]
      ring

private theorem poly_eq_quad_of_natDegree_two {F : Type u} [Field F] {q : F[X]}
    (hq : q.natDegree = 2) :
    q = C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp
  · have hlt : q.natDegree < n + 3 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt]
    simp

private theorem odd_irreducible_natDegree_eq_one {q : R[X]} (hq_irr : Irreducible q)
    (hq_odd : Odd q.natDegree) : q.natDegree = 1 := by
  obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hq_odd
  have hdvd : X - C r ∣ q := dvd_iff_isRoot.mpr hr
  rcases hdvd with ⟨s, hs⟩
  have hunit_or := hq_irr.isUnit_or_isUnit hs
  rcases hunit_or with hu | hu
  · exfalso
    have hdeg := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at hdeg
    omega
  · have hs0 : s ≠ 0 := hu.ne_zero
    have hdeg_s : s.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    rw [hs, natDegree_mul (X_sub_C_ne_zero r) hs0, natDegree_X_sub_C, hdeg_s]

/-- **Emil Artin's Sylow-2 Irreducibility Theorem over `IsRealClosed`**:
Over any real closed ordered field `R`, every irreducible polynomial `p ∈ R[X]` has
`p.natDegree ≤ 2`. -/
theorem IsRealClosed.irreducible_natDegree_le_two {p : R[X]} (hp : Irreducible p) :
    p.natDegree ≤ 2 := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hX2_ne : (X ^ 2 + 1 : R[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : R[X] => f.coeff 0) h0
    simp at hc
  let g : R[X] := p * (X ^ 2 + 1)
  let E := SplittingField g
  have _ : FiniteDimensional R E := Polynomial.IsSplittingField.finiteDimensional E g
  have _ : Normal R E := Polynomial.SplittingField.instNormal g
  have _ : IsGalois R E := IsGalois.mk
  -- Step 1: finrank R E is a power of 2 via Sylow 2-subgroup of Gal(E/R).
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 Gal(E/R)) := inferInstance
  let F_odd : IntermediateField R E := IntermediateField.fixedField P.toSubgroup
  have hcard_gal : Nat.card Gal(E/R) = Module.finrank R E := IsGalois.card_aut_eq_finrank R E
  have hfin_fixed : Module.finrank F_odd E = Nat.card P.toSubgroup :=
    IntermediateField.finrank_fixedField_eq_card P.toSubgroup
  have hmul_fin : Module.finrank R F_odd * Module.finrank F_odd E = Module.finrank R E :=
    Module.finrank_mul_finrank R F_odd E
  have hmul_idx : P.toSubgroup.index * Nat.card P.toSubgroup = Nat.card Gal(E/R) :=
    Subgroup.index_mul_card P.toSubgroup
  have hcardP_pos : 0 < Nat.card P.toSubgroup := Nat.card_pos
  have hfin_eq_idx : Module.finrank R F_odd = P.toSubgroup.index := by
    apply Nat.eq_of_mul_eq_mul_right hcardP_pos
    calc Module.finrank R F_odd * Nat.card P.toSubgroup
        = Module.finrank R F_odd * Module.finrank F_odd E := by rw [hfin_fixed]
      _ = Module.finrank R E := hmul_fin
      _ = Nat.card Gal(E/R) := hcard_gal.symm
      _ = P.toSubgroup.index * Nat.card P.toSubgroup := hmul_idx.symm
  have hnot_even : ¬ (2 ∣ Module.finrank R F_odd) := by
    rw [hfin_eq_idx]
    exact P.not_dvd_index
  have hodd_fin : Odd (Module.finrank R F_odd) := Nat.odd_iff.mpr (by omega)
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element R F_odd
  have hα_int : IsIntegral R α := Algebra.IsIntegral.isIntegral α
  have hdeg_minα : (minpoly R α).natDegree = Module.finrank R F_odd := by
    rw [← IntermediateField.adjoin.finrank hα_int, hα_top]
    exact (IntermediateField.topEquiv (F := R) (E := F_odd)).toLinearEquiv.finrank_eq
  have hminα_deg1 : (minpoly R α).natDegree = 1 :=
    odd_irreducible_natDegree_eq_one (minpoly.irreducible hα_int) (hdeg_minα ▸ hodd_fin)
  have hfin_F_one : Module.finrank R F_odd = 1 := hdeg_minα.symm.trans hminα_deg1
  obtain ⟨k, hk_pow⟩ := P.isPGroup'.exists_card_eq
  have hfin_RE_pow : Module.finrank R E = 2 ^ k := by
    calc Module.finrank R E = Module.finrank R F_odd * Module.finrank F_odd E := hmul_fin.symm
      _ = 1 * Nat.card P.toSubgroup := by rw [hfin_F_one, hfin_fixed]
      _ = 2 ^ k := by rw [one_mul]; exact hk_pow
  -- Step 2: Embed C_R = QuadraticAlgebra R (-1) 0 into E as an IntermediateField C_E of degree 2.
  have hsplits_g : (g.map (algebraMap R E)).Splits := Polynomial.SplittingField.splits g
  have hsplits_X2 : ((X ^ 2 + 1 : R[X]).map (algebraMap R E)).Splits :=
    (splits_mul (map_ne_zero hp0) (map_ne_zero hX2_ne)).mp
      (by simpa [g, Polynomial.map_mul] using hsplits_g) |>.2
  have hdeg_X2_ne : ((X ^ 2 + 1 : R[X]).map (algebraMap R E)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (algebraMap R E).injective]
    have hnat : (X ^ 2 + 1 : R[X]).natDegree = 2 := by compute_degree!
    rw [degree_eq_natDegree hX2_ne, hnat]
    decide
  obtain ⟨iE, hiE⟩ := hsplits_X2.exists_eval_eq_zero hdeg_X2_ne
  have hiE_sq : iE * iE = -1 := by
    simp only [eval_map, eval₂_add, eval₂_one, sq, eval₂_mul, eval₂_X] at hiE
    linear_combination hiE
  have hnsq_neg1 : ¬ IsSquare (-1 : R) := by
    rintro ⟨r, hr⟩
    have : 0 ≤ r * r := mul_self_nonneg r
    linarith
  have _ : Fact (¬ IsSquare (-1 : R)) := ⟨hnsq_neg1⟩
  let φC : QuadraticAlgebra R (-1) 0 →ₐ[R] E :=
    { toFun := fun z => algebraMap R E z.re + algebraMap R E z.im * iE
      map_one' := by change algebraMap R E 1 + algebraMap R E 0 * iE = 1; simp
      map_mul' := fun z₁ z₂ => by
        change algebraMap R E (z₁.re * z₂.re + (-1) * z₁.im * z₂.im) +
            algebraMap R E (z₁.re * z₂.im + z₁.im * z₂.re + 0 * z₁.im * z₂.im) * iE =
          (algebraMap R E z₁.re + algebraMap R E z₁.im * iE) *
            (algebraMap R E z₂.re + algebraMap R E z₂.im * iE)
        simp only [map_add, map_mul, map_neg, map_one, zero_mul, add_zero]
        linear_combination -(algebraMap R E z₁.im * algebraMap R E z₂.im) * hiE_sq
      map_zero' := by change algebraMap R E 0 + algebraMap R E 0 * iE = 0; simp
      map_add' := fun z₁ z₂ => by
        change algebraMap R E (z₁.re + z₂.re) + algebraMap R E (z₁.im + z₂.im) * iE = _
        simp only [map_add]; ring
      commutes' := fun r => by
        rw [← QuadraticAlgebra.C_eq_algebraMap]
        change algebraMap R E r + algebraMap R E 0 * iE = algebraMap R E r
        simp }
  let C_E : IntermediateField R E := φC.fieldRange
  have hφC_equiv : QuadraticAlgebra R (-1) 0 ≃ₐ[R] C_E :=
    AlgEquiv.ofInjectiveField φC
  have hsq_CE : ∀ z : C_E, ∃ w : C_E, w * w = z := by
    intro z
    obtain ⟨w₀, hw₀⟩ := exists_mul_self_quadratic_neg_one (hφC_equiv.symm z)
    refine ⟨hφC_equiv w₀, ?_⟩
    rw [← map_mul, hw₀, AlgEquiv.apply_symm_apply]
  have hfin_CE : Module.finrank R C_E = 2 := by
    rw [← hφC_equiv.toLinearEquiv.finrank_eq]
    have hbasis : ∃ (b : Module.Basis (Fin 2) R (QuadraticAlgebra R (-1) 0)), True := by
      refine ⟨Module.Basis.ofEquivFun
        { toFun := fun z i => if i = 0 then z.re else z.im
          invFun := fun f => ⟨f 0, f 1⟩
          left_inv := fun z => by ext <;> simp
          right_inv := fun f => by funext i; fin_cases i <;> simp
          map_add' := fun z₁ z₂ => by funext i; fin_cases i <;> simp
          map_smul' := fun r z => by
            funext i; fin_cases i
            · change (r • z).re = r * z.re; rfl
            · change (r • z).im = r * z.im; rfl }, trivial⟩
    rcases hbasis with ⟨b, _⟩
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  -- Step 3: Show finrank C_E E = 1 (hence finrank R E = 2).
  have hmul_CE : Module.finrank R C_E * Module.finrank C_E E = Module.finrank R E :=
    Module.finrank_mul_finrank R C_E E
  have hk_ge1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0, pow_zero] at hfin_RE_pow
    rw [hfin_CE, hfin_RE_pow] at hmul_CE
    omega
  have hfin_CEE_pow : Module.finrank C_E E = 2 ^ (k - 1) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, hkm⟩
    have h1 : 2 * Module.finrank C_E E = 2 * 2 ^ (k - 1) := by
      calc 2 * Module.finrank C_E E
          = Module.finrank R C_E * Module.finrank C_E E := by rw [hfin_CE]
        _ = Module.finrank R E := hmul_CE
        _ = 2 ^ k := hfin_RE_pow
        _ = 2 * 2 ^ (k - 1) := by rw [hkm]; simp [pow_succ']
    omega
  have hk1 : k = 1 := by
    by_contra hkne1
    have hm_pos : 1 ≤ k - 1 := by omega
    let m := k - 2
    have hkm : k - 1 = m + 1 := by omega
    have _ : IsGalois C_E E := inferInstance
    have hcard_galCE : Nat.card Gal(E/C_E) = 2 ^ (m + 1) := by
      rw [IsGalois.card_aut_eq_finrank C_E E, hfin_CEE_pow, hkm]
    have hdvd_pow : 2 ^ m ∣ Nat.card Gal(E/C_E) := by
      rw [hcard_galCE, pow_succ]
      exact dvd_mul_right (2 ^ m) 2
    obtain ⟨H₁, hcard_H₁⟩ := Sylow.exists_subgroup_card_pow_prime (G := Gal(E/C_E)) 2 hdvd_pow
    let L₁ : IntermediateField C_E E := IntermediateField.fixedField H₁
    have hfin_L₁E : Module.finrank L₁ E = 2 ^ m := by
      rw [IntermediateField.finrank_fixedField_eq_card H₁, hcard_H₁]
    have hmul_L₁ : Module.finrank C_E L₁ * Module.finrank L₁ E = Module.finrank C_E E :=
      Module.finrank_mul_finrank C_E L₁ E
    have hfin_CEL₁ : Module.finrank C_E L₁ = 2 := by
      rw [hfin_L₁E, hfin_CEE_pow, hkm, pow_succ'] at hmul_L₁
      have hp2 : 0 < 2 ^ m := pow_pos (by decide) m
      exact Nat.eq_of_mul_eq_mul_right hp2 hmul_L₁
    obtain ⟨β, hβ_top⟩ := Field.exists_primitive_element C_E L₁
    have hβ_int : IsIntegral C_E β := Algebra.IsIntegral.isIntegral β
    have hdeg_minβ : (minpoly C_E β).natDegree = 2 := by
      rw [← IntermediateField.adjoin.finrank hβ_int, hβ_top,
        (IntermediateField.topEquiv (F := C_E) (E := L₁)).toLinearEquiv.finrank_eq, hfin_CEL₁]
    let qβ := minpoly C_E β
    have hqβ_irr : Irreducible qβ := minpoly.irreducible hβ_int
    have hqβ_eq := poly_eq_quad_of_natDegree_two hdeg_minβ
    have ha_ne : qβ.coeff 2 ≠ 0 := by
      rw [← hdeg_minβ, ← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hqβ_irr.ne_zero
    obtain ⟨δ, hδ⟩ := hsq_CE (qβ.coeff 1 * qβ.coeff 1 - 4 * qβ.coeff 2 * qβ.coeff 0)
    have h2a_ne : (2 : C_E) * qβ.coeff 2 ≠ 0 := mul_ne_zero two_ne_zero ha_ne
    let rootβ : C_E := (-qβ.coeff 1 + δ) / (2 * qβ.coeff 2)
    have hrootβ : qβ.IsRoot rootβ := by
      change (minpoly C_E β).eval rootβ = 0
      rw [hqβ_eq]
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      change qβ.coeff 2 * rootβ ^ 2 + qβ.coeff 1 * rootβ + qβ.coeff 0 = 0
      have h4a_ne : (4 : C_E) * qβ.coeff 2 ≠ 0 := mul_ne_zero (by norm_num) ha_ne
      apply mul_right_cancel₀ h4a_ne
      have h1 : rootβ * (2 * qβ.coeff 2) = -qβ.coeff 1 + δ := div_mul_cancel₀ _ h2a_ne
      calc (qβ.coeff 2 * rootβ ^ 2 + qβ.coeff 1 * rootβ + qβ.coeff 0) * (4 * qβ.coeff 2)
          = (rootβ * (2 * qβ.coeff 2)) ^ 2 + 2 * qβ.coeff 1 * (rootβ * (2 * qβ.coeff 2)) +
              4 * qβ.coeff 2 * qβ.coeff 0 := by ring
        _ = (-qβ.coeff 1 + δ) ^ 2 + 2 * qβ.coeff 1 * (-qβ.coeff 1 + δ) +
              4 * qβ.coeff 2 * qβ.coeff 0 := by rw [h1]
        _ = δ * δ - (qβ.coeff 1 * qβ.coeff 1 - 4 * qβ.coeff 2 * qβ.coeff 0) := by ring
        _ = 0 * (4 * qβ.coeff 2) := by rw [hδ]; ring
    have hdvdβ : X - C rootβ ∣ qβ := dvd_iff_isRoot.mpr hrootβ
    rcases hdvdβ with ⟨sβ, hsβ⟩
    rcases hqβ_irr.isUnit_or_isUnit hsβ with hu | hu
    · have h0 := natDegree_eq_zero_of_isUnit hu
      rw [natDegree_X_sub_C] at h0
      omega
    · have hs0 : sβ ≠ 0 := hu.ne_zero
      have hds : sβ.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      have hdq : qβ.natDegree = 1 := by
        rw [hsβ, natDegree_mul (X_sub_C_ne_zero rootβ) hs0, natDegree_X_sub_C, hds]
      have hdq2 : qβ.natDegree = 2 := hdeg_minβ
      omega
  have hfin_RE_two : Module.finrank R E = 2 := by
    rw [hfin_RE_pow, hk1, pow_one]
  -- Step 4: p splits in E, so any root γ ∈ E of p has minpoly R γ = (monic normalization of p),
  -- bounding p.natDegree ≤ finrank R E = 2.
  have hsplits_p : (p.map (algebraMap R E)).Splits := by
    have hmul : (p.map (algebraMap R E) * (X ^ 2 + 1 : R[X]).map (algebraMap R E)).Splits := by
      rw [← Polynomial.map_mul]; exact hsplits_g
    exact ((splits_mul (map_ne_zero hp0) (map_ne_zero hX2_ne)).mp hmul).1
  have hdeg_p_ne : (p.map (algebraMap R E)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (algebraMap R E).injective]
    exact (degree_pos_of_irreducible hp).ne'
  obtain ⟨γ, hγ⟩ := hsplits_p.exists_eval_eq_zero hdeg_p_ne
  have hγ_aeval : aeval γ p = 0 := by
    simpa [eval_map, aeval_def] using hγ
  have hmin_dvd : minpoly R γ ∣ p := minpoly.dvd R γ hγ_aeval
  have hγ_int : IsIntegral R γ := Algebra.IsIntegral.isIntegral γ
  have hdeg_eq_min : p.natDegree = (minpoly R γ).natDegree := by
    rcases hmin_dvd with ⟨u, hpu⟩
    rcases hp.isUnit_or_isUnit hpu with hu | hu
    · exfalso
      exact (minpoly.irreducible hγ_int).not_isUnit hu
    · rw [hpu, natDegree_mul (minpoly.ne_zero hγ_int) hu.ne_zero, natDegree_eq_zero_of_isUnit hu,
        add_zero]
  rw [hdeg_eq_min, ← hfin_RE_two]
  exact minpoly.natDegree_le γ

/-- **Real-Closed Linear & Strictly-Positive Factorization (`exists_linear_pos_factorization`)**:
Over any real closed ordered field `R`, every nonzero polynomial `p ∈ R[X]` factors as
`p = C c * (rs.map (fun r => X - C r)).prod * q` where `c ≠ 0` and `∀ x : R, 0 < q.eval x`. -/
theorem IsRealClosed.exists_linear_pos_factorization {p : R[X]} (hp : p ≠ 0) :
    ∃ (c : R) (rs : List R) (q : R[X]),
      c ≠ 0 ∧ (∀ x : R, 0 < q.eval x) ∧
      p = C c * (rs.map fun r => X - C r).prod * q := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases hd0 : d = 0
    · have hp_eq : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (hd.trans hd0)
      have hc0 : p.coeff 0 ≠ 0 := by
        intro h0
        apply hp
        rw [hp_eq, h0, map_zero]
      exact ⟨p.coeff 0, [], 1, hc0, fun _ => by simp, by simp [← hp_eq]⟩
    · have hnotunit : ¬ IsUnit p := fun hu => hd0 (hd.symm.trans (natDegree_eq_zero_of_isUnit hu))
      obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotunit hp
      rcases hg_dvd with ⟨h, rfl⟩
      have hg0 : g ≠ 0 := hg_irr.ne_zero
      have hh0 : h ≠ 0 := right_ne_zero_of_mul hp
      have hg_pos : 0 < g.natDegree := hg_irr.natDegree_pos
      have hh_lt : h.natDegree < d := by
        rw [← hd, natDegree_mul hg0 hh0]
        omega
      obtain ⟨ch, rsh, qh, hch0, hqh_pos, hh_eq⟩ := ih h.natDegree hh_lt hh0 rfl
      have hg_le2 : g.natDegree ≤ 2 := IsRealClosed.irreducible_natDegree_le_two hg_irr
      by_cases hg1 : g.natDegree = 1
      · obtain ⟨r, hr⟩ :=
          exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos one_pos).mpr hg1)
        rcases dvd_iff_isRoot.mpr hr with ⟨ug, hug⟩
        have hug0 : ug ≠ 0 := fun h0 => hg0 (by rw [hug, h0, mul_zero])
        have hug_deg0 : ug.natDegree = 0 := by
          have := natDegree_mul (X_sub_C_ne_zero r) hug0
          rw [← hug, hg1, natDegree_X_sub_C] at this
          omega
        let a₀ := ug.coeff 0
        have hug_C : ug = C a₀ := eq_C_of_natDegree_eq_zero hug_deg0
        have ha0 : a₀ ≠ 0 := fun h0 => hug0 (by rw [hug_C, h0, map_zero])
        refine ⟨a₀ * ch, r :: rsh, qh, mul_ne_zero ha0 hch0, hqh_pos, ?_⟩
        rw [hug, hug_C, hh_eq]
        simp only [List.map_cons, List.prod_cons, map_mul]
        ring
      · have hg2 : g.natDegree = 2 := by omega
        have hg_quad := poly_eq_quad_of_natDegree_two hg2
        let a := g.coeff 2
        let b := g.coeff 1
        let c₀ := g.coeff 0
        have ha0 : a ≠ 0 := by
          dsimp [a]
          rw [← hg2, ← leadingCoeff]
          exact leadingCoeff_ne_zero.mpr hg0
        let g_monic : R[X] := X ^ 2 + C (b / a) * X + C (c₀ / a)
        have hg_split : g = C a * g_monic := by
          have hba : a * (b / a) = b := mul_div_cancel₀ b ha0
          have hca : a * (c₀ / a) = c₀ := mul_div_cancel₀ c₀ ha0
          calc g = C a * X ^ 2 + C b * X + C c₀ := hg_quad
            _ = C a * X ^ 2 + C (a * (b / a)) * X + C (a * (c₀ / a)) := by rw [hba, hca]
            _ = C a * g_monic := by
                dsimp [g_monic]
                simp only [mul_add, ← mul_assoc, ← C_mul]
        have hg_no_root : ∀ x : R, g.eval x ≠ 0 := by
          intro x hx
          rcases dvd_iff_isRoot.mpr hx with ⟨s, hs⟩
          rcases hg_irr.isUnit_or_isUnit hs with hu | hu
          · have h0 := natDegree_eq_zero_of_isUnit hu
            rw [natDegree_X_sub_C] at h0
            omega
          · have hs0 : s ≠ 0 := hu.ne_zero
            have hds := natDegree_eq_zero_of_isUnit hu
            have hdg : g.natDegree = 1 := by
              rw [hs, natDegree_mul (X_sub_C_ne_zero x) hs0, natDegree_X_sub_C, hds]
            omega
        have hdisc_neg : (b / a) * (b / a) - 4 * (c₀ / a) < 0 := by
          by_contra hge
          push Not at hge
          obtain ⟨δ, _, hδ⟩ := exists_sq_eq_of_nonneg hge
          let x₀ : R := (-(b / a) + δ) / 2
          have hgm0 : g_monic.eval x₀ = 0 := by
            dsimp [g_monic, x₀]
            simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
            have hid : ((-(b / a) + δ) / 2) ^ 2 + (b / a) * ((-(b / a) + δ) / 2) + c₀ / a =
                (δ * δ - ((b / a) * (b / a) - 4 * (c₀ / a))) / 4 := by ring
            rw [hid, hδ, sub_self, zero_div]
          apply hg_no_root x₀
          rw [hg_split, eval_mul, eval_C, hgm0, mul_zero]
        have hgm_pos : ∀ x : R, 0 < g_monic.eval x := by
          intro x
          dsimp [g_monic]
          simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
          have hid : x ^ 2 + (b / a) * x + c₀ / a =
              (x + (b / a) / 2) * (x + (b / a) / 2) +
                (4 * (c₀ / a) - (b / a) * (b / a)) / 4 := by ring
          rw [hid]
          have h1 : 0 ≤ (x + (b / a) / 2) * (x + (b / a) / 2) := mul_self_nonneg _
          linarith
        refine ⟨a * ch, rsh, g_monic * qh, mul_ne_zero ha0 hch0,
          fun x => by rw [eval_mul]; exact mul_pos (hgm_pos x) (hqh_pos x), ?_⟩
        calc g * h = (C a * g_monic) * (C ch * (rsh.map fun r => X - C r).prod * qh) := by
              rw [hg_split, hh_eq]
          _ = (C a * C ch) * (rsh.map fun r => X - C r).prod * (g_monic * qh) := by ring
          _ = C (a * ch) * (rsh.map fun r => X - C r).prod * (g_monic * qh) := by rw [C_mul]

end ArtinSylowAndFactorization

/-! ## Section 4: Algebraic IVT, Rolle's Theorem, Mean Value Theorem, and Monotonicity -/

section AlgebraicCalculus

universe u

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem eval_list_linear_prod (rs : List R) (x : R) :
    ((rs.map fun r => X - C r).prod).eval x = (rs.map fun r => x - r).prod := by
  induction rs with
  | nil => simp
  | cons r rest ih =>
    simp [ih]

omit [IsRealClosed R] in
private theorem sign_list_prod (xs : List R) :
    SignType.sign xs.prod = (xs.map SignType.sign).prod := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, sign_mul, ih]

/-- **Polynomial Intermediate Value Theorem over `IsRealClosed` (`exists_root_Ioo`)**:
If `a < b` in a real closed ordered field `R` and `p.eval a * p.eval b < 0`, then `p` has a root
`c` strictly between `a` and `b`. -/
theorem IsRealClosed.exists_root_Ioo {p : R[X]} {a b : R} (hab : a < b)
    (hsign : p.eval a * p.eval b < 0) :
    ∃ c : R, a < c ∧ c < b ∧ p.eval c = 0 := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hsign
  obtain ⟨c₀, rs, q, hc₀, hq_pos, hp_eq⟩ := IsRealClosed.exists_linear_pos_factorization hp0
  have heval (x : R) : p.eval x = c₀ * (rs.map fun r => x - r).prod * q.eval x := by
    rw [hp_eq, eval_mul, eval_mul, eval_C, eval_list_linear_prod]
  have hpa_ne : p.eval a ≠ 0 := fun h => by rw [h, zero_mul] at hsign; exact lt_irrefl 0 hsign
  have hpb_ne : p.eval b ≠ 0 := fun h => by rw [h, mul_zero] at hsign; exact lt_irrefl 0 hsign
  by_contra hno
  push Not at hno
  have hsame_factor : ∀ r ∈ rs, SignType.sign (a - r) = SignType.sign (b - r) := by
    intro r hr
    have hra : r ≠ a := by
      intro hra_eq
      apply hpa_ne
      rw [← hra_eq, heval r]
      have h0 : (0 : R) ∈ rs.map (fun r' => r - r') :=
        List.mem_map.mpr ⟨r, hr, sub_self r⟩
      rw [List.prod_eq_zero h0, mul_zero, zero_mul]
    have hrb : r ≠ b := by
      intro hrb_eq
      apply hpb_ne
      rw [← hrb_eq, heval r]
      have h0 : (0 : R) ∈ rs.map (fun r' => r - r') :=
        List.mem_map.mpr ⟨r, hr, sub_self r⟩
      rw [List.prod_eq_zero h0, mul_zero, zero_mul]
    rcases lt_trichotomy r a with hlt | rfl | hgt
    · rw [sign_pos (sub_pos.mpr hlt), sign_pos (sub_pos.mpr (hlt.trans hab))]
    · exact (hra rfl).elim
    · have hge_b : b ≤ r := by
        by_contra hlt_b
        push Not at hlt_b
        apply hno r hgt hlt_b
        rw [heval r]
        have h0 : (0 : R) ∈ rs.map (fun r' => r - r') :=
          List.mem_map.mpr ⟨r, hr, sub_self r⟩
        rw [List.prod_eq_zero h0, mul_zero, zero_mul]
      have hgt_b : b < r := lt_of_le_of_ne hge_b hrb.symm
      rw [sign_neg (sub_neg.mpr hgt), sign_neg (sub_neg.mpr hgt_b)]
  have hprod_sign_eq :
      SignType.sign ((rs.map fun r => a - r).prod) =
        SignType.sign ((rs.map fun r => b - r).prod) := by
    rw [sign_list_prod, sign_list_prod, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left hsame_factor
  have hsign_p_eq : SignType.sign (p.eval a) = SignType.sign (p.eval b) := by
    rw [heval a, heval b, sign_mul, sign_mul, sign_mul, sign_mul, hprod_sign_eq,
      sign_pos (hq_pos a), sign_pos (hq_pos b)]
  have hneg_sign : SignType.sign (p.eval a * p.eval b) = -1 := sign_neg hsign
  rw [sign_mul, ← hsign_p_eq] at hneg_sign
  rcases lt_trichotomy (p.eval a) 0 with hlt | heq | hgt
  · rw [sign_neg hlt] at hneg_sign; revert hneg_sign; decide
  · exact hpa_ne heq
  · rw [sign_pos hgt] at hneg_sign; revert hneg_sign; decide

/-- On any interval `(a, b)` free of roots of `p`, `p.eval` has constant nonzero sign. -/
theorem IsRealClosed.sign_eq_on_rootFree_Ioo {p : R[X]} {a b : R}
    (hfree : ∀ z : R, a < z → z < b → p.eval z ≠ 0)
    {x y : R} (hax : a < x) (hxb : x < b) (hay : a < y) (hyb : y < b) :
    SignType.sign (p.eval x) = SignType.sign (p.eval y) := by
  by_contra hne
  have hpx0 : p.eval x ≠ 0 := hfree x hax hxb
  have hpy0 : p.eval y ≠ 0 := hfree y hay hyb
  have hprod_neg : p.eval x * p.eval y < 0 := by
    rcases lt_or_gt_of_ne hpx0 with hx_neg | hx_pos <;>
      rcases lt_or_gt_of_ne hpy0 with hy_neg | hy_pos
    · exfalso; apply hne; rw [sign_neg hx_neg, sign_neg hy_neg]
    · exact mul_neg_of_neg_of_pos hx_neg hy_pos
    · exact mul_neg_of_pos_of_neg hx_pos hy_neg
    · exfalso; apply hne; rw [sign_pos hx_pos, sign_pos hy_pos]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨c, hxc, hcy, hc0⟩ := IsRealClosed.exists_root_Ioo hxy hprod_neg
    exact hfree c (hax.trans hxc) (hcy.trans hyb) hc0
  · exact hne rfl
  · rw [mul_comm] at hprod_neg
    obtain ⟨c, hyc, hcx, hc0⟩ := IsRealClosed.exists_root_Ioo hyx hprod_neg
    exact hfree c (hay.trans hyc) (hcx.trans hxb) hc0

/-- Same-sign property at endpoints `[u, v]` when `p` has no roots on the closed interval `[u, v]`. -/
theorem IsRealClosed.mul_pos_of_rootFree_Icc {p : R[X]} {u v : R} (huv : u ≤ v)
    (hfree : ∀ z : R, u ≤ z → z ≤ v → p.eval z ≠ 0) :
    0 < p.eval u * p.eval v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact mul_self_pos.mpr (hfree u le_rfl le_rfl)
  · by_contra hnot
    push Not at hnot
    have hne : p.eval u * p.eval v ≠ 0 :=
      mul_ne_zero (hfree u le_rfl hlt.le) (hfree v hlt.le le_rfl)
    have hneg : p.eval u * p.eval v < 0 := lt_of_le_of_ne hnot hne
    obtain ⟨c, huc, hcv, hc0⟩ := IsRealClosed.exists_root_Ioo hlt hneg
    exact hfree c huc.le hcv.le hc0

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem factor_root_multiplicity {p : R[X]} (hp : p ≠ 0) (r : R) (hr : p.eval r = 0) :
    ∃ (m : ℕ) (q : R[X]), 1 ≤ m ∧ q.eval r ≠ 0 ∧ p = (X - C r) ^ m * q := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    rcases dvd_iff_isRoot.mpr hr with ⟨p₁, hp₁⟩
    have hp₁0 : p₁ ≠ 0 := fun h0 => hp (by rw [hp₁, h0, mul_zero])
    by_cases hr₁ : p₁.eval r = 0
    · have hd₁ : p₁.natDegree < d := by
        rw [← hd, hp₁, natDegree_mul (X_sub_C_ne_zero r) hp₁0, natDegree_X_sub_C]
        omega
      obtain ⟨m, q, hm, hqr, hq_eq⟩ := ih p₁.natDegree hd₁ hp₁0 hr₁ rfl
      refine ⟨m + 1, q, by omega, hqr, ?_⟩
      rw [hp₁, hq_eq, pow_succ']
      ring
    · exact ⟨1, p₁, le_rfl, hr₁, by rw [pow_one, hp₁]⟩

/-- **Algebraic Rolle's Theorem over `IsRealClosed` (`exists_derivative_root_Ioo`)**:
For every polynomial `p ∈ R[X]` and `a < b` in `R` with `p.eval a = p.eval b`, there exists
`c ∈ (a, b)` with `(derivative p).eval c = 0`. -/
theorem IsRealClosed.exists_derivative_root_Ioo (p : R[X]) {a b : R} (hab : a < b)
    (heq : p.eval a = p.eval b) :
    ∃ c : R, a < c ∧ c < b ∧ (derivative p).eval c = 0 := by
  let p₀ : R[X] := p - C (p.eval a)
  have hderiv : derivative p₀ = derivative p := by
    simp [p₀]
  rw [← hderiv]
  by_cases hp₀ : p₀ = 0
  · refine ⟨(a + b) / 2, by linarith, by linarith, ?_⟩
    simp [hp₀]
  · have hpa0 : p₀.eval a = 0 := by simp [p₀]
    have hpb0 : p₀.eval b = 0 := by simp [p₀, heq]
    obtain ⟨c₀, rs, q_pos, _, hq_pos, hp₀_fact⟩ :=
      IsRealClosed.exists_linear_pos_factorization hp₀
    -- Filter roots of p₀ strictly above a and at most b; b itself is one such root!
    let cand : List R := b :: (rs.filter fun r => decide (a < r ∧ r ≤ b))
    have hcand_mem_gt : ∀ r ∈ cand, a < r ∧ r ≤ b ∧ p₀.eval r = 0 := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact ⟨hab, le_rfl, hpb0⟩
      · obtain ⟨hrs, hdec⟩ := List.mem_filter.mp hr'
        obtain ⟨har, hrb⟩ := of_decide_eq_true hdec
        refine ⟨har, hrb, ?_⟩
        rw [hp₀_fact, eval_mul, eval_mul, eval_C, eval_list_linear_prod]
        have h0 : (0 : R) ∈ rs.map (fun r' => r - r') :=
          List.mem_map.mpr ⟨r, hrs, sub_self r⟩
        rw [List.prod_eq_zero h0, mul_zero, zero_mul]
    -- Choose the minimum v of cand
    have hex_min : ∀ (l : List R), l ≠ [] → ∃ v ∈ l, ∀ w ∈ l, v ≤ w := by
      intro l hl
      induction l with
      | nil => exact (hl rfl).elim
      | cons x xs ih =>
        cases xs with
        | nil => exact ⟨x, List.mem_cons_self, fun w hw => by
            rcases List.mem_singleton.mp hw with rfl; exact le_rfl⟩
        | cons y ys =>
          obtain ⟨v', hv'_mem, hv'_min⟩ := ih (List.cons_ne_nil _ _)
          rcases le_total x v' with hxv | hvx
          · refine ⟨x, List.mem_cons_self, fun w hw => ?_⟩
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact le_rfl
            · exact hxv.trans (hv'_min w hw')
          · refine ⟨v', List.mem_cons_of_mem _ hv'_mem, fun w hw => ?_⟩
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hvx
            · exact hv'_min w hw'
    obtain ⟨v, hv_mem, hv_min⟩ := hex_min cand (List.cons_ne_nil _ _)
    obtain ⟨hav, hvb, hpv0⟩ := hcand_mem_gt v hv_mem
    have hfree_av : ∀ z : R, a < z → z < v → p₀.eval z ≠ 0 := by
      intro z haz hzv hpz0
      -- Since p₀.eval z = 0 and q_pos.eval z > 0 and c₀ ≠ 0, z ∈ rs!
      have hz_in_rs : z ∈ rs := by
        rw [hp₀_fact, eval_mul, eval_mul, eval_C, eval_list_linear_prod] at hpz0
        have hprod0 : (rs.map fun r => z - r).prod = 0 := by
          rcases mul_eq_zero.mp hpz0 with h1 | h2
          · rcases mul_eq_zero.mp h1 with hc0 | hp'
            · exfalso; apply hp₀; rw [hp₀_fact, hc0, map_zero, zero_mul, zero_mul]
            · exact hp'
          · exfalso; exact (hq_pos z).ne' h2
        obtain ⟨r, hr, hzr⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hprod0)
        have : z = r := sub_eq_zero.mp hzr
        rwa [this]
      have hz_cand : z ∈ cand := List.mem_cons_of_mem _
        (List.mem_filter.mpr ⟨hz_in_rs, decide_eq_true ⟨haz, hzv.le.trans hvb⟩⟩)
      exact not_le_of_gt hzv (hv_min z hz_cand)
    -- Factor out multiplicities at a and v: p₀ = (X - C a)^m₁ * (X - C v)^m₂ * h
    obtain ⟨m₁, q₁, hm₁, hq₁a, hp₀_q₁⟩ := factor_root_multiplicity hp₀ a hpa0
    have hq₁0 : q₁ ≠ 0 := fun h0 => hp₀ (by rw [hp₀_q₁, h0, mul_zero])
    have hq₁v : q₁.eval v = 0 := by
      have hv := hpv0
      rw [hp₀_q₁, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hv
      have hpow_ne : (v - a) ^ m₁ ≠ 0 := pow_ne_zero m₁ (sub_ne_zero.mpr hav.ne')
      exact (mul_eq_zero.mp hv).resolve_left hpow_ne
    obtain ⟨m₂, h, hm₂, hhv, hq₁_h⟩ := factor_root_multiplicity hq₁0 v hq₁v
    have hp₀_eq : p₀ = (X - C a) ^ m₁ * ((X - C v) ^ m₂ * h) := by
      rw [hp₀_q₁, hq₁_h]
    have hha : h.eval a ≠ 0 := by
      intro h0
      apply hq₁a
      rw [hq₁_h, eval_mul, h0, mul_zero]
    have hh_free_Icc : ∀ z : R, a ≤ z → z ≤ v → h.eval z ≠ 0 := by
      intro z haz hzv hhz
      rcases eq_or_lt_of_le haz with rfl | haz'
      · exact hha hhz
      · rcases eq_or_lt_of_le hzv with rfl | hzv'
        · exact hhv hhz
        · apply hfree_av z haz' hzv'
          rw [hp₀_eq, eval_mul, eval_mul, hhz, mul_zero, mul_zero]
    have hh_same_sign : 0 < h.eval a * h.eval v :=
      IsRealClosed.mul_pos_of_rootFree_Icc hav.le hh_free_Icc
    let g : R[X] :=
      C (m₁ : R) * (X - C v) * h + C (m₂ : R) * (X - C a) * h +
        (X - C a) * (X - C v) * derivative h
    have hderiv_fact :
        derivative p₀ = (X - C a) ^ (m₁ - 1) * (X - C v) ^ (m₂ - 1) * g := by
      have hpow_deriv (r : R) (m : ℕ) (hm : 1 ≤ m) :
          derivative ((X - C r) ^ m) = C (m : R) * (X - C r) ^ (m - 1) := by
        cases m with
        | zero => omega
        | succ k =>
          simp [derivative_pow, derivative_sub, derivative_X, derivative_C]
      have hpow_split (r : R) (m : ℕ) (hm : 1 ≤ m) :
          (X - C r) ^ m = (X - C r) ^ (m - 1) * (X - C r) := by
        cases m with
        | zero => omega
        | succ k => simp [pow_succ]
      rw [hp₀_eq, derivative_mul, derivative_mul, hpow_deriv a m₁ hm₁, hpow_deriv v m₂ hm₂]
      conv_lhs =>
        rw [hpow_split a m₁ hm₁, hpow_split v m₂ hm₂]
      dsimp [g]
      ring
    have hga : g.eval a = (m₁ : R) * (a - v) * h.eval a := by
      dsimp [g]
      simp [sub_self]
    have hgv : g.eval v = (m₂ : R) * (v - a) * h.eval v := by
      dsimp [g]
      simp [sub_self]
    have hm₁_pos : (0 : R) < (m₁ : R) := Nat.cast_pos.mpr (by omega)
    have hm₂_pos : (0 : R) < (m₂ : R) := Nat.cast_pos.mpr (by omega)
    have hg_prod_neg : g.eval a * g.eval v < 0 := by
      rw [hga, hgv]
      have hid : ((m₁ : R) * (a - v) * h.eval a) * ((m₂ : R) * (v - a) * h.eval v) =
          - ((m₁ : R) * (m₂ : R) * ((v - a) * (v - a)) * (h.eval a * h.eval v)) := by ring
      rw [hid]
      have hva_pos : 0 < v - a := sub_pos.mpr hav
      have hpos : 0 < (m₁ : R) * (m₂ : R) * ((v - a) * (v - a)) * (h.eval a * h.eval v) :=
        mul_pos (mul_pos (mul_pos hm₁_pos hm₂_pos) (mul_pos hva_pos hva_pos)) hh_same_sign
      linarith
    obtain ⟨c, hac, hcv, hgc0⟩ := IsRealClosed.exists_root_Ioo hav hg_prod_neg
    refine ⟨c, hac, hcv.trans_le hvb, ?_⟩
    rw [hderiv_fact, eval_mul, hgc0, mul_zero]

/-- **Algebraic Mean Value Theorem over `IsRealClosed` (`exists_derivative_eq_slope_Ioo`)**:
For every polynomial `p ∈ R[X]` and `a < b` in `R`, there exists `c ∈ (a, b)` such that
`(b - a) * (derivative p).eval c = p.eval b - p.eval a`. -/
theorem IsRealClosed.exists_derivative_eq_slope_Ioo (p : R[X]) {a b : R} (hab : a < b) :
    ∃ c : R, a < c ∧ c < b ∧ (b - a) * (derivative p).eval c = p.eval b - p.eval a := by
  let P : R[X] := C (b - a) * p - C (p.eval b - p.eval a) * (X - C a)
  have hPa_eq_Pb : P.eval a = P.eval b := by
    dsimp [P]
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    ring
  obtain ⟨c, hac, hcb, hdP⟩ := IsRealClosed.exists_derivative_root_Ioo P hab hPa_eq_Pb
  refine ⟨c, hac, hcb, ?_⟩
  have hdP_eq : derivative P = C (b - a) * derivative p - C (p.eval b - p.eval a) := by
    dsimp [P]
    simp [derivative_sub, derivative_mul, derivative_C, derivative_X]
  rw [hdP_eq, eval_sub, eval_mul, eval_C, eval_C, sub_eq_zero] at hdP
  exact hdP

/-- If `(derivative p).eval z > 0` on `(a, b)`, then `p.eval` is strictly increasing on `[a, b]`. -/
theorem IsRealClosed.strictMonoOn_Icc_of_derivative_pos {p : R[X]} {a b : R}
    (hpos : ∀ z : R, a < z → z < b → 0 < (derivative p).eval z)
    {x y : R} (hax : a ≤ x) (hyb : y ≤ b) (hxy : x < y) :
    p.eval x < p.eval y := by
  obtain ⟨c, hxc, hcy, hmvt⟩ := IsRealClosed.exists_derivative_eq_slope_Ioo p hxy
  have hcp : 0 < (derivative p).eval c := hpos c (lt_of_le_of_lt hax hxc) (lt_of_lt_of_le hcy hyb)
  have hprod : 0 < (y - x) * (derivative p).eval c := mul_pos (sub_pos.mpr hxy) hcp
  linarith

/-- If `(derivative p).eval z < 0` on `(a, b)`, then `p.eval` is strictly decreasing on `[a, b]`. -/
theorem IsRealClosed.strictAntiOn_Icc_of_derivative_neg {p : R[X]} {a b : R}
    (hneg : ∀ z : R, a < z → z < b → (derivative p).eval z < 0)
    {x y : R} (hax : a ≤ x) (hyb : y ≤ b) (hxy : x < y) :
    p.eval y < p.eval x := by
  obtain ⟨c, hxc, hcy, hmvt⟩ := IsRealClosed.exists_derivative_eq_slope_Ioo p hxy
  have hcn : (derivative p).eval c < 0 := hneg c (lt_of_le_of_lt hax hxc) (lt_of_lt_of_le hcy hyb)
  have hprod : (y - x) * (derivative p).eval c < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hcn
  linarith

/-- Polynomial asymptotic dominance at `+∞` and `-∞` over any ordered field `R`:
for every `p ∈ R[X]` with `1 ≤ p.natDegree`, there exists `B > 0` such that
`SignType.sign (p.eval x) = SignType.sign p.leadingCoeff` for all `x ≥ B` and
`SignType.sign (p.eval x) = (-1) ^ p.natDegree * SignType.sign p.leadingCoeff` for all `x ≤ -B`. -/
theorem exists_asymptotic_sign_bound {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F[X]} (hp : 1 ≤ p.natDegree) :
    ∃ B : F, 0 < B ∧
      (∀ x : F, B ≤ x → SignType.sign (p.eval x) = SignType.sign p.leadingCoeff) ∧
      (∀ x : F, x ≤ -B →
        SignType.sign (p.eval x) =
          (if Even p.natDegree then 1 else -1) * SignType.sign p.leadingCoeff) := by
  have hp0 : p ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hp; omega
  let d := p.natDegree
  let lc := p.leadingCoeff
  have hlc0 : lc ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  let S : F := ∑ i ∈ Finset.range d, |p.coeff i|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  let B : F := 1 + S / |lc|
  have hlc_abs_pos : 0 < |lc| := abs_pos.mpr hlc0
  have hB_ge1 : 1 ≤ B := by
    dsimp [B]
    have : 0 ≤ S / |lc| := div_nonneg hS_nn hlc_abs_pos.le
    linarith
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  have htail_lt : ∀ x : F, B ≤ |x| →
      |∑ i ∈ Finset.range d, p.coeff i * x ^ i| < |lc * x ^ d| := by
    intro x hx
    have hx_ge1 : 1 ≤ |x| := hB_ge1.trans hx
    have hx_pos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx_ge1
    have hd1 : 1 ≤ d := hp
    have hsum_le : |∑ i ∈ Finset.range d, p.coeff i * x ^ i| ≤ S * |x| ^ (d - 1) := by
      calc |∑ i ∈ Finset.range d, p.coeff i * x ^ i|
          ≤ ∑ i ∈ Finset.range d, |p.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range d, |p.coeff i| * |x| ^ i := by
            refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_pow]
        _ ≤ ∑ i ∈ Finset.range d, |p.coeff i| * |x| ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ d - 1 := by
              have := Finset.mem_range.mp hi; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx_ge1 hi_le) (abs_nonneg _)
        _ = S * |x| ^ (d - 1) := by rw [← Finset.sum_mul]
    have hS_lt : S < |lc| * |x| := by
      have h1 : 1 + S / |lc| ≤ |x| := hx
      have h2 := mul_le_mul_of_nonneg_left h1 hlc_abs_pos.le
      have h3 : |lc| * (1 + S / |lc|) = |lc| + S := by field_simp [hlc_abs_pos.ne']
      linarith
    have hpow_pos : 0 < |x| ^ (d - 1) := pow_pos hx_pos (d - 1)
    have hstrict : S * |x| ^ (d - 1) < |lc| * |x| ^ d := by
      have hd_split : |x| ^ d = |x| * |x| ^ (d - 1) := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨k, hdk⟩
        rw [hdk]
        simp [pow_succ']
      rw [hd_split, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hS_lt hpow_pos
    rw [abs_mul, abs_pow]
    exact lt_of_le_of_lt hsum_le hstrict
  have heval_split (x : F) :
      p.eval x = lc * x ^ d + ∑ i ∈ Finset.range d, p.coeff i * x ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  have hsign_dom {u v : F} (h : |v| < |u|) : SignType.sign (u + v) = SignType.sign u := by
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp only [abs_zero] at h
      exact not_lt_of_ge (abs_nonneg v) h
    have habs : -|u| < v ∧ v < |u| := abs_lt.mp h
    rcases lt_or_gt_of_ne hu0 with huneg | hupos
    · rw [abs_of_neg huneg] at habs
      rw [sign_neg huneg, sign_neg (by linarith)]
    · rw [abs_of_pos hupos] at habs
      rw [sign_pos hupos, sign_pos (by linarith)]
  refine ⟨B, hB_pos, ?_, ?_⟩
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hB_pos hx
    have habs_x : B ≤ |x| := hx.trans (le_abs_self x)
    rw [heval_split x, hsign_dom (htail_lt x habs_x), sign_mul, sign_pos (pow_pos hx_pos d),
      mul_one]
  · intro x hx
    have hx_neg : x < 0 := lt_of_le_of_lt hx (neg_lt_zero.mpr hB_pos)
    have habs_x : B ≤ |x| := by
      rw [abs_of_neg hx_neg]; linarith
    rw [heval_split x, hsign_dom (htail_lt x habs_x), sign_mul, mul_comm]
    congr 1
    have hneg_x : x = -(-x) := (neg_neg x).symm
    have hpos_nx : 0 < -x := neg_pos.mpr hx_neg
    rcases Nat.even_or_odd d with hev | hodd
    · rw [ite_eq_left hev, hneg_x, Even.neg_pow hev, sign_pos (pow_pos hpos_nx d)]
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), hneg_x, Odd.neg_pow hodd,
        sign_neg (neg_lt_zero.mpr (pow_pos hpos_nx d))]

end AlgebraicCalculus

end TruthMines.Core.Algebra.RealClosed
