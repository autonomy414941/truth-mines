/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.SmoothPoincare4D.MarkedExteriorTopology
import TruthMines.SmoothPoincare4D.FrickeMatchingRigidity
import TruthMines.SmoothPoincare4D.GlobalMatchingElimination
import TruthMines.SmoothPoincare4D.SurgerySkeinObstruction

/-!
# Width-Zero Boundary Compression, Omitted-Seam Sign Splitting, `δ`-Grading Bounds, and Surgery Audit

Formalizes Pillar VI of the `TruthMines.SmoothPoincare4D` verification and gap-audit campaign,
covering the final algebraic and homological reduction steps in both December 2026 Khovanov skein
lasagna manuscripts (OpenAI's `F-sweep.tex` §4.4, `F-surgery.tex` §6, and `X-close.tex` §§1–4 of
December 4, 2026; Qiuyu Ren's *An exotic four-sphere detected by Khovanov homology*, §§5, 8.3, 10,
and 13 of December 10, 2026):

1. **Width-Zero Boundary Skein Telescope Reduction (`F-sweep.tex` Prop. 4.19, `F-surgery.tex`
   Lemma `lem:derived-width-removal`, Ren Lemma 8.7)**:
   * Proves the cofiber cohomology vanishing criterion
     `exact_middle_trivial_of_injective_and_locallyNilpotent`: whenever an exact sequence of
     abelian groups `B →+ C →+ A` (`H^n(M_Z(y)) → H^n(D(y)) → H^{n+1}((i_! i^* M_Z)(y))`) is
     intertwined by a leading sweep pole operator acting injectively (or bijectively) on `C` and
     locally nilpotently on `B` and `A`, `C = 0`.
   * Proves non-commutative nilpotence transfer under commuting perturbations
     `commuting_perturbation_nilpotent`: if `Commute f g`, `g ^ r₁ = 0` (modeling `P_{-m}(x) = 0`
     on objects `x` of width `< m`), and `(f - g) ^ r₂ = 0` (the locally nilpotent sweep commutator
     across `Hom(y, x)`), then `f ^ (r₁ + r₂) = 0`.
   * Proves multi-slot width-zero induction `multislot_width_zero_reduction` across all `k`-slot
     width profiles `w : Fin k → ℕ` (specialized to the `11` torus slots of `Y = ∂O`).

2. **Seam-Slot Double-Incidence Graph, Centrality of the Sign Involution `ς`, and Idempotent
   Sector Splitting (`X-close.tex` §1.1 Eq. `(sew:paths)` & Ren Section 13, Lemma 13.8)**:
   * Encodes the exact `8`-seam × `11`-slot incidence graph of `Y = ∂O` (`slotEndpoints`,
     `incidentSlots`), machine-checking seam degrees (`3` on pants seams `0..5`, `2` on cable seams
     `6, 7`), omitted seam-`3` neighbors `{0, 1, 2}`, and universal slot valence `2`
     (`slot_incident_seams_card_two`).
   * Proves `seam_sign_involution_sq_eq_one`: whenever `θ_i² = ∏_{ℓ inc i} t_ℓ` for `i : Fin 8`,
     the global sign element `ς = (∏_i θ_i) · (∏_ℓ t_ℓ⁻¹)` satisfies `ς² = 1`.
   * Proves `commuting_involutions_eq_of_nilpotent_sub` (Ren Lemma 13.8 Step 3): for any commuting
     additive involutions `L_u, R_u` on a `2`-torsion-free abelian group `M`, `D := L_u - R_u`
     satisfies the universal cubic identity `D³(x) = 4 • D(x)`; hence local nilpotence of
     `L_u - R_u` forces `L_u = R_u` (centrality of `ς` after sewing).
   * Proves orthogonal central-idempotent splitting `e_± = (1 ± ς)/2` and the explicit `R`-linear
     isomorphism `quadExt_plus_sector_equiv : R ≃ₗ[R] {x : QuadExt R 0 1 // gen * x = x}`
     modeling `F' →~ F₁⁺` in `X-close.tex` Eq. `(sew:paths)`.

3. **`δ`-Grading Bar-Suspension Bounds, Core-Torus Polynomial Independence `k[t₀] ↪ H^{0,0}`,
   Filling-Ball Bidegree Audit, and Punctured-Double Determinant Collapse**:
   * Proves `bar_word_delta_lower_bound` (`δ = h + q` preservation under bar suspension `[-s]` of
     `s` relative-bound-`1` letters) and `strict_extension_H0_injective` /
     `strict_extension_H0_bijective`.
   * Proves `polynomial_core_torus_monomials_linearIndependent`: any injective `k`-linear core-torus
     map `Φ : k[X] →ₗ[k] H` (`t₀^j ↦ c_j`) makes `{Φ(1), Φ(X), ..., Φ(X^{d-1})}` linearly
     independent over `k` for **every** `d : ℕ` (simultaneously certifying `dim ≥ 2`, `dim ≥ 5`,
     and arbitrary finite dimension lower bounds).
   * Audits every `(h, q)` and `δ = h + q` degree shift in the sphere-band / filling-ball surgery
     sequence (`b` at `(-1, -2)` with `δ = -3`, `β` at `(2, 2)` with `δ = +4`, ghost bracket
     `z[b]` shifting by `(-2, -2)` so `β ∘ (-)[b]` returns to `(h, q)`), and proves the
     unimodular punctured-double collapse `dim(P^\circ) = dim((-P)^\circ) = 1` for 1-handle-free
     homotopy 4-spheres (`1 ≤ c₁, c₃` and `2 ≤ c₂` for `X`).
-/

open scoped Polynomial

namespace TruthMines.SmoothPoincare4D

/-! ## Section 1: Width-Zero Boundary Skein Telescope Reduction (Ren Lemma 8.7) -/

section WidthZeroTelescopeReduction

/-- Iterated intertwining identity `g (φM^[n] x) = φN^[n] (g x)` for additive homomorphisms. -/
theorem addMonoidHom_iterate_comm {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (g : M →+ N) (φM : M →+ M) (φN : N →+ N)
    (hcomm : ∀ x : M, g (φM x) = φN (g x)) (n : ℕ) (x : M) :
    g ((φM^[n]) x) = (φN^[n]) (g x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [hcomm, ih]

/-- **Cofiber Vanishing from Quotient Injectivity and Two-Source Local Nilpotence
(Ren Lemma 8.7 / `F-surgery.tex` Lemma `lem:derived-width-removal`)**:
let `B →+ C →+ A` be an exact sequence of abelian groups at `C`
(`∀ c, δ c = 0 → ∃ b, β b = c`, modeling `H^n(M_Z(y)) → H^n(D(y)) → H^{n+1}((i_! i^* M_Z)(y))`)
intertwined by additive endomorphisms `(φB, φC, φA)` (action of the leading sweep pole `P_{-m}`).
If `φC` is injective (in particular an automorphism, because `cone(P_{-m}) ∈ C_{< m}` and
`i^* D = 0`) while `φB` and `φA` are locally nilpotent, then **`C` vanishes identically**
(`∀ c : C, c = 0`). -/
theorem exact_middle_trivial_of_injective_and_locallyNilpotent
    {B C A : Type*} [AddCommGroup B] [AddCommGroup C] [AddCommGroup A]
    (β : B →+ C) (δ : C →+ A)
    (φB : B →+ B) (φC : C →+ C) (φA : A →+ A)
    (hβ : ∀ b : B, β (φB b) = φC (β b))
    (hδ : ∀ c : C, δ (φC c) = φA (δ c))
    (hexact : ∀ c : C, δ c = 0 → ∃ b : B, β b = c)
    (hφC_inj : Function.Injective φC)
    (hφB_nil : ∀ b : B, ∃ n : ℕ, (φB^[n]) b = 0)
    (hφA_nil : ∀ a : A, ∃ n : ℕ, (φA^[n]) a = 0) :
    ∀ c : C, c = 0 := by
  have hzero_iter : ∀ k : ℕ, (φC^[k]) (0 : C) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [Function.iterate_succ_apply', ih]
  intro c
  obtain ⟨n₁, hn₁⟩ := hφA_nil (δ c)
  have hδ_zero : δ ((φC^[n₁]) c) = 0 := by
    rw [addMonoidHom_iterate_comm δ φC φA hδ n₁ c, hn₁]
  obtain ⟨b, hb⟩ := hexact ((φC^[n₁]) c) hδ_zero
  obtain ⟨n₂, hn₂⟩ := hφB_nil b
  have hiter_eq : (φC^[n₂]) ((φC^[n₁]) c) = (φC^[n₂]) ((φC^[n₁]) 0) := by
    rw [← hb, ← addMonoidHom_iterate_comm β φB φC hβ n₂ b, hn₂, map_zero,
      hzero_iter n₁, hzero_iter n₂]
  exact (hφC_inj.iterate n₁) ((hφC_inj.iterate n₂) hiter_eq)

private theorem commute_add_pow_eq_zero_aux {E : Type*} [Ring E] {u v : E}
    (huv : Commute u v) {r₁ r₂ : ℕ} (hu : u ^ r₂ = 0) (hv : v ^ r₁ = 0) :
    ∀ (m a b : ℕ), a + b + m = r₁ + r₂ → u ^ a * v ^ b * (u + v) ^ m = 0 := by
  intro m
  induction m with
  | zero =>
    intro a b hab
    rw [pow_zero, mul_one]
    by_cases ha : r₂ ≤ a
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
      rw [pow_add, hu, zero_mul, zero_mul]
    · have hb : r₁ ≤ b := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
      rw [pow_add, hv, zero_mul, mul_zero]
  | succ k ih =>
    intro a b hab
    have hvu : v ^ b * u = u * v ^ b := (huv.symm.pow_left b).eq
    calc
      u ^ a * v ^ b * (u + v) ^ (k + 1)
        = u ^ a * v ^ b * ((u + v) * (u + v) ^ k) := by rw [pow_succ']
      _ = (u ^ a * (v ^ b * u)) * (u + v) ^ k +
            (u ^ a * (v ^ b * v)) * (u + v) ^ k := by
          simp only [mul_add, add_mul, mul_assoc]
      _ = (u ^ (a + 1) * v ^ b * (u + v) ^ k) +
            (u ^ a * v ^ (b + 1) * (u + v) ^ k) := by
          rw [hvu, ← mul_assoc (u ^ a) u (v ^ b), ← pow_succ, ← pow_succ]
      _ = 0 + 0 := by
          rw [ih (a + 1) b (by omega), ih a (b + 1) (by omega)]
      _ = 0 := add_zero 0

/-- **Non-Commutative Nilpotence Transfer Across Lower-Width Hom Spaces (Ren Lemma 8.7)**:
in any (not necessarily commutative) endomorphism ring `E`, if `f` (precomposition by `P_{-m}(y)`)
and `g` (postcomposition by `P_{-m}(x)`) commute (`Commute f g`), `g ^ r₁ = 0` (in particular
`g = 0` with `r₁ = 1` when `width(x) < m`), and `(f - g) ^ r₂ = 0` (nilpotent commutator across
`Hom(y, x)`), then `f ^ (r₁ + r₂) = 0`. -/
theorem commuting_perturbation_nilpotent {E : Type*} [Ring E] {f g : E}
    (hfg : Commute f g) {r₁ r₂ : ℕ} (hg : g ^ r₁ = 0) (hsub : (f - g) ^ r₂ = 0) :
    f ^ (r₁ + r₂) = 0 := by
  have hcomm : Commute (f - g) g := hfg.sub_left (Commute.refl g)
  have h := commute_add_pow_eq_zero_aux hcomm hsub hg (r₁ + r₂) 0 0 (by omega)
  have hsum : (f - g) + g = f := sub_add_cancel f g
  simpa only [pow_zero, one_mul, hsum] using h

/-- Special case `g = 0` (`P_{-m}(x) = 0` for `width(x) < m`): `(f - 0)^r = 0 → f^r = 0`, and more
generally `g = 0` with `(f - g)^r = 0` gives `f^r = 0`. -/
theorem nilpotent_of_nilpotent_commutator_with_zero_pole {E : Type*} [Ring E] {f g : E}
    (hg0 : g = 0) {r : ℕ} (hsub : (f - g) ^ r = 0) :
    f ^ r = 0 := by
  simpa [hg0] using hsub

/-- **Multi-Slot Width-Zero Boundary Reduction (`F-sweep.tex` Prop. 4.19 / Ren Lemma 8.7)**:
for any `numSlots`-component boundary width filtration `w : Fin numSlots → ℕ`, if every single-slot
width step `w ↦ Function.update w i (w i - 1)` (`0 < w i`, whose cofiber vanishes by
`exact_middle_trivial_of_injective_and_locallyNilpotent`) preserves an invariant `Inv`, then
`Inv w = Inv 0` for every multi-width profile `w`. -/
theorem multislot_width_zero_reduction {numSlots : ℕ} {α : Type*}
    (Inv : (Fin numSlots → ℕ) → α)
    (hstep : ∀ (w : Fin numSlots → ℕ) (i : Fin numSlots),
      0 < w i → Inv w = Inv (Function.update w i (w i - 1))) :
    ∀ w : Fin numSlots → ℕ, Inv w = Inv 0 := by
  suffices hsum : ∀ (S : ℕ) (w : Fin numSlots → ℕ),
      (∑ j : Fin numSlots, w j) = S → Inv w = Inv 0 by
    intro w
    exact hsum (∑ j : Fin numSlots, w j) w rfl
  intro S
  induction S with
  | zero =>
    intro w hw
    have hw0 : w = 0 := by
      ext i
      have hle : w i ≤ ∑ j : Fin numSlots, w j :=
        Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      change w i = 0
      omega
    rw [hw0]
  | succ S ih =>
    intro w hw
    have hex : ∃ i : Fin numSlots, 0 < w i := by
      by_contra hnone
      have h0 : (∑ j : Fin numSlots, w j) = 0 :=
        Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_not_pos (fun hp => hnone ⟨j, hp⟩))
      omega
    obtain ⟨i, hi⟩ := hex
    rw [hstep w i hi]
    apply ih (Function.update w i (w i - 1))
    have hsplit : (∑ j : Fin numSlots, Function.update w i (w i - 1) j) + 1 =
        ∑ j : Fin numSlots, w j := by
      have hadd := Finset.add_sum_erase Finset.univ (Function.update w i (w i - 1))
        (Finset.mem_univ i)
      have hadd_w := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
      have herase : ∑ j ∈ Finset.univ.erase i, Function.update w i (w i - 1) j =
          ∑ j ∈ Finset.univ.erase i, w j := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ w
      rw [← hadd, ← hadd_w, Function.update_self, herase]
      omega
    omega

/-- Specialization of `multislot_width_zero_reduction` to the `11` torus slots of `Y = ∂O`. -/
theorem eleven_slot_width_zero_reduction {α : Type*}
    (Inv : (Fin 11 → ℕ) → α)
    (hstep : ∀ (w : Fin 11 → ℕ) (i : Fin 11),
      0 < w i → Inv w = Inv (Function.update w i (w i - 1)))
    (w : Fin 11 → ℕ) :
    Inv w = Inv 0 :=
  multislot_width_zero_reduction Inv hstep w

end WidthZeroTelescopeReduction

/-! ## Section 2: Seam-Slot Double-Incidence Graph, Centrality of `ς`, and Idempotent Splitting -/

section OmittedSeamSignSplitting

/-- The `11` exposed torus interface slots of `Y = ∂O` as ordered pairs `(s₁, s₂)` of seams in
`Fin 8`, matching Eq. `(eq:top-circuits)` of `X-geometry.tex` and Table 3 of Ren:
* Polygon `0` (`0..3`): `03, 06, 57, 05`,
* Polygon `1` (`4..5`): `13, 23`,
* Polygon `2` (`6..8`): `14, 17, 46`,
* Polygon `3` (`9..10`): `24, 25`. -/
def slotEndpoints : Fin 11 → Fin 8 × Fin 8
  | 0  => (0, 3)
  | 1  => (0, 6)
  | 2  => (5, 7)
  | 3  => (0, 5)
  | 4  => (1, 3)
  | 5  => (2, 3)
  | 6  => (1, 4)
  | 7  => (1, 7)
  | 8  => (4, 6)
  | 9  => (2, 4)
  | 10 => (2, 5)

/-- The set of exposed torus slots `ℓ ∈ Fin 11` incident to seam `i ∈ Fin 8`. -/
def incidentSlots (i : Fin 8) : Finset (Fin 11) :=
  Finset.univ.filter (fun ℓ => (slotEndpoints ℓ).1 = i ∨ (slotEndpoints ℓ).2 = i)

/-- Every slot joins two distinct seams `s₁ < s₂`, and all `11` slots are distinct edges. -/
theorem slotEndpoints_ordered_and_injective :
    (∀ ℓ : Fin 11, (slotEndpoints ℓ).1 < (slotEndpoints ℓ).2) ∧
      Function.Injective slotEndpoints := by
  decide

/-- Pants seams `0..5` have exposed slot valence `3`, whereas cable seams `6, 7` (whose third leg
is filled by an order-two solid torus) have exposed slot valence `2` (`6 · 3 + 2 · 2 = 22`). -/
theorem seam_slot_degree_table :
    (∀ i : Fin 8, i.val < 6 → (incidentSlots i).card = 3) ∧
      (incidentSlots 6).card = 2 ∧
      (incidentSlots 7).card = 2 := by
  decide

/-- The omitted seam `A = 3` in `X-close.tex` Eq. `(sew:paths)` / Ren §13.4 meets exclusively the
three distinct neighboring pants seams `H = {0, 1, 2}` along slots `{0, 4, 5}` (`03, 13, 23`). -/
theorem omitted_seam3_incident_slots :
    incidentSlots 3 = ({0, 4, 5} : Finset (Fin 11)) ∧
      ((slotEndpoints 0).1 = 0 ∧ (slotEndpoints 4).1 = 1 ∧ (slotEndpoints 5).1 = 2) := by
  decide

/-- **Universal Slot Double-Incidence Identity**:
every one of the `11` torus slots of `Y = ∂O` is incident to **exactly `2`** seams in `Fin 8`. -/
theorem slot_incident_seams_card_two :
    ∀ ℓ : Fin 11,
      (Finset.univ.filter (fun i : Fin 8 => ℓ ∈ incidentSlots i)).card = 2 := by
  decide

/-- Bipartite product double-counting across the `8`-seam × `11`-slot graph of `Y = ∂O`:
`∏_{i=0}^7 ∏_{ℓ ∈ incidentSlots i} f(ℓ) = ∏_{ℓ=0}^{10} f(ℓ)²` in any commutative monoid `M`. -/
theorem prod_seams_prod_incidentSlots_eq_sq {M : Type*} [CommMonoid M] (f : Fin 11 → M) :
    (∏ i : Fin 8, ∏ ℓ ∈ incidentSlots i, f ℓ) = ∏ ℓ : Fin 11, f ℓ ^ 2 := by
  have hfilter : ∀ i : Fin 8,
      (∏ ℓ ∈ incidentSlots i, f ℓ) =
        ∏ ℓ : Fin 11, (if ℓ ∈ incidentSlots i then f ℓ else 1) := by
    intro i
    rw [← Finset.prod_filter]
    congr 1
    ext ℓ
    simp
  simp_rw [hfilter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl (fun ℓ _ => ?_)
  rw [← Finset.prod_filter, Finset.prod_const, slot_incident_seams_card_two ℓ]

/-- Global sewn sign element `ς := (∏_{i=0}^7 θ_i) · (∏_{ℓ=0}^{10} t_ℓ⁻¹)` (`X-close.tex` §1.1,
Ren Lemma 13.8). -/
def seamSignInvolution {A : Type*} [CommRing A] (θ : Fin 8 → A) (t : Fin 11 → Aˣ) : A :=
  (∏ i : Fin 8, θ i) * (∏ ℓ : Fin 11, (↑((t ℓ)⁻¹) : A))

/-- **Global Seam-Slot Sign Involution Identity (`ς² = 1`, Ren Lemma 13.8 / `X-close.tex` §1.1)**:
whenever the seam generators `θ : Fin 8 → A` and invertible slot parameters `t : Fin 11 → Aˣ`
satisfy the local seam-cuff relation `θ_i² = ∏_{ℓ ∈ incidentSlots i} t_ℓ` for each `i ∈ Fin 8`,
the global sign element `seamSignInvolution θ t` satisfies `(seamSignInvolution θ t)² = 1`. -/
theorem seam_sign_involution_sq_eq_one {A : Type*} [CommRing A]
    (θ : Fin 8 → A) (t : Fin 11 → Aˣ)
    (hθ : ∀ i : Fin 8, θ i ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t ℓ) : A)) :
    (seamSignInvolution θ t) ^ 2 = 1 := by
  unfold seamSignInvolution
  rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  have hlhs : (∏ i : Fin 8, θ i ^ 2) = ∏ ℓ : Fin 11, (↑(t ℓ) : A) ^ 2 := by
    calc
      (∏ i : Fin 8, θ i ^ 2) = ∏ i : Fin 8, ∏ ℓ ∈ incidentSlots i, (↑(t ℓ) : A) :=
        Finset.prod_congr rfl (fun i _ => hθ i)
      _ = ∏ ℓ : Fin 11, (↑(t ℓ) : A) ^ 2 :=
        prod_seams_prod_incidentSlots_eq_sq (fun ℓ => (↑(t ℓ) : A))
  rw [hlhs, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one (fun ℓ _ => ?_)
  rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]

/-- **Universal Cubic Identity for the Difference of Two Commuting Additive Involutions**:
if `L_u, R_u : M →+ M` are commuting involutions (`L_u² = id`, `R_u² = id`, `L_u ∘ R_u = R_u ∘ L_u`),
then `D := L_u - R_u` satisfies `D(D(D x)) = 4 • D x` for all `x ∈ M`. -/
theorem commuting_involutions_cubic_sub {M : Type*} [AddCommGroup M]
    (L_u R_u : M →+ M)
    (hL : ∀ x : M, L_u (L_u x) = x)
    (hR : ∀ x : M, R_u (R_u x) = x)
    (hLR : ∀ x : M, L_u (R_u x) = R_u (L_u x))
    (x : M) :
    let D : M →+ M := L_u - R_u
    D (D (D x)) = (4 : ℕ) • D x := by
  intro D
  have hRL : ∀ y : M, R_u (L_u (R_u y)) = L_u y := by
    intro y
    rw [hLR y, hR (L_u y)]
  have hLRL : ∀ y : M, L_u (R_u (L_u y)) = R_u y := by
    intro y
    rw [← hLR y, hL (R_u y)]
  change (L_u - R_u) ((L_u - R_u) ((L_u - R_u) x)) = (4 : ℕ) • (L_u x - R_u x)
  simp only [AddMonoidHom.sub_apply, map_sub, hL, hR, hRL, hLRL]
  abel_nf

/-- Odd-iterate scaling `(D^[2 k + 1]) x = (4^k) • D x` for `D = L_u - R_u`. -/
theorem commuting_involutions_odd_iterate {M : Type*} [AddCommGroup M]
    (L_u R_u : M →+ M)
    (hL : ∀ x : M, L_u (L_u x) = x)
    (hR : ∀ x : M, R_u (R_u x) = x)
    (hLR : ∀ x : M, L_u (R_u x) = R_u (L_u x))
    (k : ℕ) (x : M) :
    ((L_u - R_u)^[2 * k + 1]) x = (4 ^ k : ℕ) • ((L_u - R_u) x) := by
  let D : M →+ M := L_u - R_u
  change (D^[2 * k + 1]) x = (4 ^ k : ℕ) • D x
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : 2 * (k + 1) + 1 = 2 + (2 * k + 1) := by omega
    rw [hstep, Function.iterate_add_apply, ih]
    change D (D ((4 ^ k : ℕ) • D x)) = (4 ^ (k + 1) : ℕ) • D x
    rw [map_nsmul, map_nsmul, commuting_involutions_cubic_sub L_u R_u hL hR hLR x,
      ← mul_nsmul', pow_succ]

/-- **Centrality Theorem for Nilpotent-Commutator Involutions (Ren Lemma 13.8 Step 3)**:
if `L_u, R_u : M →+ M` are commuting involutions on a `2`-torsion-free abelian group `M`
(`∀ y : M, y + y = 0 → y = 0`, in particular any module over a ring where `2` is invertible) and
their commutator difference `L_u - R_u` is locally nilpotent (as induced by the skeletal filtration
of the sewing bar complex), then **`L_u = R_u`** (`∀ x : M, L_u x = R_u x`). -/
theorem commuting_involutions_eq_of_nilpotent_sub {M : Type*} [AddCommGroup M]
    (L_u R_u : M →+ M)
    (hL : ∀ x : M, L_u (L_u x) = x)
    (hR : ∀ x : M, R_u (R_u x) = x)
    (hLR : ∀ x : M, L_u (R_u x) = R_u (L_u x))
    (hno2 : ∀ y : M, y + y = 0 → y = 0)
    (hnil : ∀ x : M, ∃ n : ℕ, (((L_u - R_u) : M →+ M)^[n]) x = 0) :
    ∀ x : M, L_u x = R_u x := by
  have hno_pow2 : ∀ (m : ℕ) (y : M), (2 ^ m : ℕ) • y = 0 → y = 0 := by
    intro m
    induction m with
    | zero =>
      intro y hy
      simpa using hy
    | succ m ih =>
      intro y hy
      rw [pow_succ', mul_nsmul', two_nsmul] at hy
      exact ih y (hno2 _ hy)
  let D : M →+ M := L_u - R_u
  have hD_zero_iter : ∀ (r : ℕ) {y : M}, y = 0 → (D^[r]) y = 0 := by
    intro r
    induction r with
    | zero => intro y hy; exact hy
    | succ r ih =>
      intro y hy
      rw [Function.iterate_succ_apply, hy, map_zero]
      exact ih rfl
  intro x
  obtain ⟨n, hn⟩ := hnil x
  have hodd_zero : (D^[2 * n + 1]) x = 0 := by
    have hdecomp : 2 * n + 1 = (n + 1) + n := by omega
    rw [hdecomp, Function.iterate_add_apply]
    exact hD_zero_iter (n + 1) hn
  have h4n : (4 ^ n : ℕ) • D x = 0 := by
    rw [← commuting_involutions_odd_iterate L_u R_u hL hR hLR n x]
    exact hodd_zero
  have h2pow : (2 ^ (2 * n) : ℕ) • D x = 0 := by
    have hp : (2 ^ (2 * n) : ℕ) = 4 ^ n := by
      rw [pow_mul]
      norm_num
    rwa [hp]
  have hDx : D x = 0 := hno_pow2 (2 * n) (D x) h2pow
  exact sub_eq_zero.mp hDx

/-- **Sharpness of `2`-Torsion-Freeness in `commuting_involutions_eq_of_nilpotent_sub`**:
on `M = ZMod 4` (which has `2`-torsion `(2 : ZMod 4) + 2 = 0`), `L_u = id` and `R_u = -id` are
commuting involutions whose difference `D = L_u - R_u` is nilpotent of index `2`
(`(D^[2]) x = 0` for all `x : ZMod 4`), yet `L_u 1 ≠ R_u 1`. Thus the `2`-torsion-free hypothesis
`hno2` is strictly necessary for centrality `L_u = R_u`. -/
theorem commuting_involutions_nilpotent_sub_ne_on_zmod4 :
    let L_u : ZMod 4 →+ ZMod 4 := AddMonoidHom.id (ZMod 4)
    let R_u : ZMod 4 →+ ZMod 4 := -AddMonoidHom.id (ZMod 4)
    (∀ x : ZMod 4, L_u (L_u x) = x) ∧
      (∀ x : ZMod 4, R_u (R_u x) = x) ∧
      (∀ x : ZMod 4, L_u (R_u x) = R_u (L_u x)) ∧
      (∀ x : ZMod 4, (((L_u - R_u) : ZMod 4 →+ ZMod 4)^[2]) x = 0) ∧
      L_u 1 ≠ R_u 1 := by
  dsimp only
  refine ⟨fun _ => rfl, fun x => by simp, fun x => by simp, ?_, by decide⟩
  intro x
  fin_cases x <;> decide

/-- **Central Involution Orthogonal Idempotent Splitting (`X-close.tex` §1.1, Ren Lemma 13.8)**:
in any commutative ring `A` with `2 * half = 1` and involution `ς² = 1`, the elements
`e₊ = half * (1 + ς)` and `e₋ = half * (1 - ς)` form a complete orthogonal pair of idempotents
with `ς * e₊ = e₊` and `ς * e₋ = -e₋`. -/
theorem central_involution_idempotents {A : Type*} [CommRing A] {half ς : A}
    (h2 : (2 : A) * half = 1) (hς : ς ^ 2 = 1) :
    let ePlus := half * (1 + ς)
    let eMinus := half * (1 - ς)
    ePlus + eMinus = 1 ∧
      ePlus * eMinus = 0 ∧
      ePlus ^ 2 = ePlus ∧
      eMinus ^ 2 = eMinus ∧
      ς * ePlus = ePlus ∧
      ς * eMinus = -eMinus := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h2
  · linear_combination -half ^ 2 * hς
  · linear_combination half ^ 2 * hς + half * (1 + ς) * h2
  · linear_combination half ^ 2 * hς + half * (1 - ς) * h2
  · linear_combination half * hς
  · linear_combination -half * hς

/-- The `+1`-eigenspace (`+`-sector) submodule `{x ∈ R[ς]/(ς² - 1) | ς · x = x}` inside the
rank-`2` free quadratic extension `QuadExt R 0 1` (`X-close.tex` Eq. `(sew:paths)`). -/
def plusSectorSubmodule (R : Type*) [CommRing R] :
    Submodule R (QuadExt R (0 : R) (1 : R)) where
  carrier := {x | (QuadExt.gen : QuadExt R (0 : R) (1 : R)) * x = x}
  add_mem' {x y} hx hy := by
    change QuadExt.gen * (x + y) = x + y
    rw [mul_add, hx, hy]
  zero_mem' := by simp
  smul_mem' r {x} hx := by
    change QuadExt.gen * (QuadExt.ofBase r * x) = QuadExt.ofBase r * x
    rw [← mul_assoc, mul_comm QuadExt.gen (QuadExt.ofBase r), mul_assoc, hx]

/-- **Explicit Rank-`2` Sector Equivalence `R ≃ₗ[R] (R[ς]/(ς² - 1))⁺` (`F' →~ F₁⁺`)**:
when `(2 : R) * half = 1`, scalar inclusion projected by `e₊ = half * (1 + ς)` identifies `R`
isomorphically with the `+`-sector of the rank-`2` free involution extension `QuadExt R 0 1`. -/
def quadExtPlusSectorEquiv {R : Type*} [CommRing R] (half : R) (h2 : (2 : R) * half = 1) :
    R ≃ₗ[R] plusSectorSubmodule R where
  toFun r :=
    ⟨⟨half * r, half * r⟩, by
      change (QuadExt.gen : QuadExt R (0 : R) (1 : R)) * ⟨half * r, half * r⟩ =
        ⟨half * r, half * r⟩
      ext <;> simp⟩
  map_add' r s := by
    apply Subtype.ext
    ext <;> simp [mul_add]
  map_smul' a r := by
    apply Subtype.ext
    ext
    · simp; ring
    · simp; ring
  invFun x := x.1.re + x.1.im
  left_inv r := by
    dsimp only
    linear_combination r * h2
  right_inv x := by
    rcases x with ⟨⟨xre, xim⟩, hx⟩
    have hre_im : xim = xre := by
      have h := congrArg QuadExt.re hx
      simpa using h
    apply Subtype.ext
    ext
    · dsimp only
      rw [hre_im]
      linear_combination xre * h2
    · dsimp only
      rw [hre_im]
      linear_combination xre * h2

end OmittedSeamSignSplitting

/-! ## Section 3: `δ`-Grading Bar Bounds, Core-Torus Polynomial Independence, and Surgery Audit -/

section DeltaGradingAndSurgeryBounds

/-- Total `δ`-grading `δ(h, q) := h + q` in bigraded Khovanov skein lasagna cohomology
(Ren §5.1 & §13.3; corresponding to `h + q` where strict cofibers live in `δ ≥ 1`). -/
def deltaGrade (hq : ℤ × ℤ) : ℤ :=
  hq.1 + hq.2

/-- **Bar-Complex Suspension `δ`-Lower Bound (Ren Proposition 13.7 & Theorem 5.2)**:
in the bar resolution, a word of bar length `s : ℕ` joining a left factor of `δ`-degree `dL ≥ bL`,
`s` relative letters of strict bound `∀ i : Fin s, 1 ≤ d i`, and a right factor of `δ`-degree
`dR ≥ bR` carries bar suspension `-s` in cohomological degree, hence has net `δ`-degree at least
`bL + bR` (`≥ 0` whenever `bL, bR ≥ 0`). -/
theorem bar_word_delta_lower_bound {s : ℕ} {bL bR dL dR : ℤ} {d : Fin s → ℤ}
    (hL : bL ≤ dL) (hR : bR ≤ dR) (hd : ∀ i : Fin s, 1 ≤ d i) :
    bL + bR ≤ (dL + (∑ i : Fin s, d i) + dR) - (s : ℤ) := by
  have hsum : (s : ℤ) ≤ ∑ i : Fin s, d i := by
    calc
      (s : ℤ) = ∑ _i : Fin s, (1 : ℤ) := by simp
      _ ≤ ∑ i : Fin s, d i := Finset.sum_le_sum (fun i _ => hd i)
  linarith

/-- **Strict Extension `H⁰_δ` Injectivity and Bijectivity (`X-close.tex` §1.1, Ren Theorem 5.2)**:
for any exact cohomology sequence `C_prev →+ H0_F →+ H0_G →+ C_curr`
(modeling `H^{-1}_δ(Cofib) → H⁰_δ(M ⊗_F N) → H⁰_δ(M ⊗_G N) → H⁰_δ(Cofib)`):
1. Vanishing of `C_prev` (`Cofib ∈ D^{≥ 0}_δ`, so `H^{-1}_δ(Cofib) = 0`) makes `H0_F →+ H0_G`
   **injective**;
2. Vanishing of both `C_prev` and `C_curr` (`Cofib ∈ D^{≥ 1}_δ`, so `H^{-1}_δ = H⁰_δ = 0`) makes
   `H0_F →+ H0_G` **bijective**. -/
theorem strict_extension_H0_injective_and_bijective
    {Cprev H0F H0G Ccurr : Type*}
    [AddCommGroup Cprev] [AddCommGroup H0F] [AddCommGroup H0G] [AddCommGroup Ccurr]
    (α : Cprev →+ H0F) (ι : H0F →+ H0G) (π : H0G →+ Ccurr)
    (hex_F : ∀ x : H0F, ι x = 0 → ∃ u : Cprev, α u = x)
    (hprev_zero : ∀ u : Cprev, u = 0) :
    Function.Injective ι ∧
      ((∀ y : H0G, π y = 0 → ∃ x : H0F, ι x = y) →
        (∀ v : Ccurr, v = 0) →
        Function.Bijective ι) := by
  have hinj : Function.Injective ι := by
    intro x₁ x₂ hx
    have h0 : ι (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
    obtain ⟨u, hu⟩ := hex_F (x₁ - x₂) h0
    rw [hprev_zero u, map_zero] at hu
    exact sub_eq_zero.mp hu.symm
  refine ⟨hinj, fun hex_G hcurr_zero => ⟨hinj, ?_⟩⟩
  intro y
  exact hex_G y (hcurr_zero (π y))

/-- **Infinite-Rank Linear Independence of the Core-Torus Polynomial Family
(`X-head.tex` Theorem 1.1 & Ren Theorem 1.1)**:
given any field `k`, `k`-vector space `H`, and injective `k`-linear map `Φ : k[X] →ₗ[k] H`
(modeling the core-torus family `t₀^j ↦ c_j = [t₀^j ⊗ k_O] ∈ H^{0,0}(X^\circ)` embedded via
`k[t₀] ↪ H⁰_δ(N)⁺ ↪ H⁰_δ(N ⊗_R K)` where `t₀` is transcendental over `k`), the first `d` core-torus
classes `{Φ(1), Φ(X), ..., Φ(X^{d-1})}` are `k`-linearly independent for **every** `d : ℕ`. -/
theorem polynomial_core_torus_monomials_linearIndependent
    {k H : Type*} [Field k] [AddCommGroup H] [Module k H]
    (Φ : k[X] →ₗ[k] H) (hΦ_inj : Function.Injective Φ) (d : ℕ) :
    LinearIndependent k (fun j : Fin d => Φ (Polynomial.X ^ (j : ℕ))) := by
  rw [linearIndependent_iff']
  intro s c hsum j₀ hj₀
  have hpoly_zero : (∑ j ∈ s, Polynomial.monomial (j : ℕ) (c j)) = 0 := by
    apply hΦ_inj
    rw [map_zero, map_sum]
    have hrew : (∑ j ∈ s, Φ (Polynomial.monomial (j : ℕ) (c j))) =
        ∑ j ∈ s, c j • Φ (Polynomial.X ^ (j : ℕ)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul]
    rw [hrew, hsum]
  have hcoeff := congrArg (fun p : k[X] => p.coeff (j₀ : ℕ)) hpoly_zero
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
  rw [Finset.sum_eq_single j₀] at hcoeff
  · simpa using hcoeff
  · intro j _ hne
    have hval_ne : (j : ℕ) ≠ (j₀ : ℕ) := fun hv => hne (Fin.ext hv)
    simp [Polynomial.coeff_monomial, hval_ne]
  · intro hnot
    exact absurd hj₀ hnot

/-- Exact bigradings `(h, q)` of the sphere-band generators `U, D`, the bar-suspended filling-ball
class `b = [U D⁻¹]`, the secondary surgery class `β ∈ Ext_B^{2,2}(k, k)`, and the ghost bracket
`z ↦ z[b]` (`F-surgery.tex` Section 6, Theorems `thm:derived-surgery-exclusion` &
`eval:ghost-criterion`). -/
def bidegreeSphereU : ℤ × ℤ := (0, -2)
def bidegreeSphereD : ℤ × ℤ := (0, 0)
def bidegreeFillingBall : ℤ × ℤ :=
  (bidegreeSphereU.1 - bidegreeSphereD.1 - 1, bidegreeSphereU.2 - bidegreeSphereD.2)
def bidegreeSurgeryBeta : ℤ × ℤ := (2, 2)
def ghostBracketBidegree (hq : ℤ × ℤ) : ℤ × ℤ := (hq.1 - 2, hq.2 - 2)

/-- **Bidegree and `δ`-Grading Audit of the Filling-Ball / Double-Surgery Sequence
(`F-surgery.tex` §6)**:
verifies that `b = [U D⁻¹]` sits at `(-1, -2)` (`δ = -3`), `β` sits at `(2, 2)` (`δ = +4`), the
ghost bracket `z[b]` shifts `(h, q)` by `(-2, -2)` (`δ` by `-4`), and the composite `β ∘ (-)[b]`
returns identically to `(h, q)` with zero bidegree or `δ`-degree discrepancy. -/
theorem fillingBall_bidegree_and_delta_audit (hq : ℤ × ℤ) :
    bidegreeFillingBall = (-1, -2) ∧
      deltaGrade bidegreeFillingBall = -3 ∧
      deltaGrade bidegreeSurgeryBeta = 4 ∧
      deltaGrade (ghostBracketBidegree hq) = deltaGrade hq - 4 ∧
      ((ghostBracketBidegree hq).1 + bidegreeSurgeryBeta.1,
        (ghostBracketBidegree hq).2 + bidegreeSurgeryBeta.2) = hq := by
  rcases hq with ⟨h, q⟩
  simp only [bidegreeFillingBall, bidegreeSphereU, bidegreeSphereD, bidegreeSurgeryBeta,
    ghostBracketBidegree, deltaGrade, Prod.mk.injEq]
  omega

/-- **Unimodular Punctured-Double Determinant Collapse and Handle Lower Bounds
(`F-surgery.tex` Theorem 6.9 & `X-head.tex` Corollary 1.2)**:
1. Whenever a 1-handle-free homotopy 4-sphere `P` has punctured-double 2-handle surgery dimension
   `dim(P^\circ ♮ (-P)^\circ) = |det A| = 1` and satisfies the corner Künneth bound
   `dimP * dimNegP ≤ 1` with `1 ≤ dimP, dimNegP`, both `dimP = 1` and `dimNegP = 1`.
2. Consequently, any closed homotopy 4-sphere `X` (`h.eulerChar = 2`) with `2 ≤ dimX` and
   `1 ≤ dimNegX` cannot admit any 1-handle-free (`c₁ = 0`) or 3-handle-free (`c₃ = 0`, dual to a
   1-handle-free presentation of `-X`) handle decomposition, forcing `1 ≤ c₁`, `1 ≤ c₃`, and
   `2 ≤ c₂`. -/
theorem punctured_double_unimodular_det_collapse_and_handle_bounds
    {dimP dimNegP : ℕ}
    (hposP : 1 ≤ dimP) (hposNegP : 1 ≤ dimNegP)
    (hkunneth_det : dimP * dimNegP ≤ 1) :
    dimP = 1 ∧ dimNegP = 1 := by
  have hleP : dimP ≤ 1 := by
    nlinarith
  have hleNegP : dimNegP ≤ 1 := by
    nlinarith
  exact ⟨by omega, by omega⟩

theorem exotic_handle_lower_bounds_of_punctured_double_collapse
    (h : ClosedHandleCounts4D) (hchi : h.eulerChar = 2)
    {dimX dimNegX : ℕ} (hX : 2 ≤ dimX) (hNegX : 1 ≤ dimNegX)
    (hno_1handle : h.c1 = 0 → dimX * dimNegX ≤ 1)
    (hno_3handle : h.c3 = 0 → dimX * dimNegX ≤ 1) :
    1 ≤ h.c1 ∧ 1 ≤ h.c3 ∧ 2 ≤ h.c2 := by
  have hc1_ne : h.c1 ≠ 0 := by
    intro hc1
    have hcol :=
      punctured_double_unimodular_det_collapse_and_handle_bounds
        (by omega) hNegX (hno_1handle hc1)
    omega
  have hc3_ne : h.c3 ≠ 0 := by
    intro hc3
    have hcol :=
      punctured_double_unimodular_det_collapse_and_handle_bounds
        (by omega) hNegX (hno_3handle hc3)
    omega
  have hc2 := h.c2_eq_c1_add_c3_of_eulerChar_two hchi
  omega

end DeltaGradingAndSurgeryBounds

end TruthMines.SmoothPoincare4D
