import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Quadratic Boolean functions, Walsh weight spectrum, and backwards readout bounds

This module develops the algebraic and Fourier-analytic machinery over `𝔽₂` (`ZMod 2`) used to
flatten small XOR–AND circuits computing quadratic maps:

* Affine and quadratic Boolean functions (`affSub`, `quadSub`), alternating polarization forms, and
  Dickson's symplectic wedge decomposition (`alt_wedge_decomp`).
* The quadratic Walsh-spectrum theorem (`walshSum_sq_quad`) and Hamming-weight thresholds for
  one-wedge and two-wedge decompositions (`quad_one_wedge_of_weight_lt`,
  `quad_two_wedges_of_weight_lt`).
* The four-fiber light-support one-wedge step (`lightSupportOneWedgeStep`) and sixteen-cell
  two-wedge step (`sixteenCellTwoWedgeStep`).
* Pure-blade weight and shared-factor intersection normalization (`pure_wedge_weight_eq`,
  `two_blades_inter_pos`), early-birth light anchors (`gate_one_light_anchor`,
  `gate_two_light_anchor`, `gate_one_two_low_joint_light_anchor`), and backwards Walsh correlation
  readout bounds (`walsh_readout_wedges`, `three_gate_coupled_readout_wedges`,
  `two_gate_mixed_readout_wedges`).
-/

namespace TruthMines.MultiplicativeComplexity

open Finset

abbrev F := ZMod 2
abbrev Bfn (n : ℕ) := (Fin n → F) → F

theorem f_add_self (a : F) : a + a = 0 := by revert a; decide
theorem f_mul_self (a : F) : a * a = a := by revert a; decide
theorem f_eq_neg (a : F) : -a = a := by revert a; decide
theorem f_sub_eq_add (a b : F) : a - b = a + b := by revert a b; decide
theorem f_zero_or_one (a : F) : a = 0 ∨ a = 1 := by revert a; decide
theorem f_eq_of_add_zero (a b : F) (h : a + b = 0) : a = b := by revert a b h; decide

private theorem f_aff_map_add (a b c d : F) (h : a + b = c + d) : a + d = (b + d) + (c + d) := by
  revert a b c d h; decide

private theorem f_cancel_right (a b c : F) (h : a + b = c) : a = b + c := by
  revert a b c h; decide

private theorem f_polar_add_alg (vA vB vC vD vE vG vH vZ : F)
    (h : vA + vB + vC + vD = vE + vG + vH + vZ) :
    vA + vB + vH + vZ = (vC + vD + vH + vZ) + (vE + vG + vH + vZ) := by
  revert vA vB vC vD vE vG vH vZ h; decide

private theorem f_four_zero_alg (a b c d : F) (h : a + b + c + d = 0) : a + b = c + d := by
  revert a b c d h; decide

private theorem f_aff_quad_alg (vA vB vC vD vE vG vH vZ : F)
    (h1 : vA + vB = vH + vZ) (h2 : vC + vD = vH + vZ) (h3 : vE + vG = vH + vZ) :
    vA + vB + vC + vD = vE + vG + vH + vZ := by
  revert vA vB vC vD vE vG vH vZ h1 h2 h3; decide

private theorem f_mul_quad_alg (cf cg fx fa fb gx ga gb : F) :
    (cf + (fx + fa + fb)) * (cg + (gx + ga + gb)) + (cf + (fx + fa)) * (cg + (gx + ga)) +
      (cf + (fx + fb)) * (cg + (gx + gb)) + (cf + fx) * (cg + gx) =
    (cf + (fa + fb)) * (cg + (ga + gb)) + (cf + fa) * (cg + ga) +
      (cf + fb) * (cg + gb) + (cf + 0) * (cg + 0) := by
  revert cf cg fx fa fb gx ga gb; decide

private theorem f_mul_polar_alg (cf cg fa fb ga gb : F) :
    (cf + (fa + fb)) * (cg + (ga + gb)) + (cf + fa) * (cg + ga) +
      (cf + fb) * (cg + gb) + (cf + 0) * (cg + 0) =
    ((cf + fa) + (cf + 0)) * ((cg + gb) + (cg + 0)) +
      ((cf + fb) + (cf + 0)) * ((cg + ga) + (cg + 0)) := by
  revert cf cg fa fb ga gb; decide

private theorem f_shift_polar_alg (fxa fx fa fz : F) :
    fxa + fx = (fxa + fx + fa + fz) + (fa + fz) := by
  revert fxa fx fa fz; decide

def linForm {n : ℕ} (u x : Fin n → F) : F := ∑ i, u i * x i

theorem linForm_zero {n : ℕ} (u : Fin n → F) : linForm u 0 = 0 := by
  simp [linForm]

theorem linForm_add {n : ℕ} (u x y : Fin n → F) :
    linForm u (x + y) = linForm u x + linForm u y := by
  simp [linForm, mul_add, Finset.sum_add_distrib]

theorem linForm_smul {n : ℕ} (u : Fin n → F) (c : F) (x : Fin n → F) :
    linForm u (c • x) = c * linForm u x := by
  simp only [linForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem linForm_single {n : ℕ} (u : Fin n → F) (i : Fin n) :
    linForm u (Pi.single i 1) = u i := by
  simp [linForm, Pi.single_apply]

def IsAffineFn {n : ℕ} (f : Bfn n) : Prop :=
  ∀ x a, f (x + a) + f x = f a + f 0

theorem isAffineFn_const {n : ℕ} (c : F) : IsAffineFn (fun (_ : Fin n → F) => c) := by
  intro x a; simp

theorem isAffineFn_add {n : ℕ} {f g : Bfn n} (hf : IsAffineFn f) (hg : IsAffineFn g) :
    IsAffineFn (fun x => f x + g x) := by
  intro x a
  have h1 := hf x a; have h2 := hg x a
  linear_combination h1 + h2

theorem isAffineFn_const_add_linForm {n : ℕ} (c : F) (u : Fin n → F) :
    IsAffineFn (fun x => c + linForm u x) := by
  intro x a
  simp only [linForm_add, linForm_zero]
  generalize linForm u x = lx; generalize linForm u a = la
  revert c lx la; decide

theorem vec_eq_sum_single {n : ℕ} (x : Fin n → F) :
    x = ∑ i : Fin n, x i • Pi.single i (1 : F) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem isAffineFn_iff_exists {n : ℕ} (f : Bfn n) :
    IsAffineFn f ↔ ∃ (c : F) (u : Fin n → F), ∀ x, f x = c + linForm u x := by
  constructor
  · intro hf
    let u : Fin n → F := fun i => f (Pi.single i 1) + f 0
    refine ⟨f 0, u, fun x => ?_⟩
    let L : (Fin n → F) →+ F :=
      { toFun := fun y => f y + f 0
        map_zero' := f_add_self (f 0)
        map_add' := fun y z => f_aff_map_add _ _ _ _ (hf y z) }
    have hL_smul : ∀ (c : F) (y : Fin n → F), L (c • y) = c * L y := by
      intro c y
      rcases f_zero_or_one c with rfl | rfl <;> simp
    have hLx : L x = linForm u x := by
      conv_lhs => rw [vec_eq_sum_single x]
      rw [map_sum]
      simp only [linForm, u]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hL_smul]
      show x i * (f (Pi.single i 1) + f 0) = (f (Pi.single i 1) + f 0) * x i
      ring
    exact f_cancel_right _ _ _ hLx
  · rintro ⟨c, u, h⟩
    have hfun : f = fun x => c + linForm u x := funext h
    rw [hfun]
    exact isAffineFn_const_add_linForm c u

def affSub (n : ℕ) : Submodule F (Bfn n) where
  carrier := {f | IsAffineFn f}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg => isAffineFn_add hf hg
  smul_mem' := fun c {f} hf x a => by
    have h1 := hf x a
    show c * f (x + a) + c * f x = c * f a + c * f 0
    linear_combination c * h1

def polarForm {n : ℕ} (f : Bfn n) (a b : Fin n → F) : F :=
  f (a + b) + f a + f b + f 0

def IsQuadFn {n : ℕ} (f : Bfn n) : Prop :=
  ∀ x a b, f (x + a + b) + f (x + a) + f (x + b) + f x = polarForm f a b

theorem polarForm_self {n : ℕ} (f : Bfn n) (a : Fin n → F) :
    polarForm f a a = 0 := by
  simp only [polarForm]
  have ha : a + a = 0 := by ext i; exact f_add_self (a i)
  rw [ha]
  linear_combination f_add_self (f a) + f_add_self (f 0)

theorem polarForm_comm {n : ℕ} (f : Bfn n) (a b : Fin n → F) :
    polarForm f a b = polarForm f b a := by
  simp only [polarForm, add_comm a b]; ring

theorem polarForm_add_left {n : ℕ} {f : Bfn n} (hf : IsQuadFn f) (a c b : Fin n → F) :
    polarForm f (a + c) b = polarForm f a b + polarForm f c b :=
  f_polar_add_alg _ _ _ _ _ _ _ _ (hf a c b)

theorem polarForm_add_right {n : ℕ} {f : Bfn n} (hf : IsQuadFn f) (a b c : Fin n → F) :
    polarForm f a (b + c) = polarForm f a b + polarForm f a c := by
  rw [polarForm_comm, polarForm_add_left hf, polarForm_comm f b a, polarForm_comm f c a]

theorem isAffineFn_of_polarForm_zero {n : ℕ} (f : Bfn n) (h : ∀ a b, polarForm f a b = 0) :
    IsAffineFn f :=
  fun x a => f_four_zero_alg _ _ _ _ (h x a)

theorem isQuadFn_of_isAffineFn {n : ℕ} {f : Bfn n} (hf : IsAffineFn f) : IsQuadFn f :=
  fun x a b => f_aff_quad_alg _ _ _ _ _ _ _ _ (hf (x + a) b) (hf x b) (hf a b)

theorem isQuadFn_const {n : ℕ} (c : F) : IsQuadFn (fun (_ : Fin n → F) => c) :=
  isQuadFn_of_isAffineFn (isAffineFn_const c)

theorem isQuadFn_add {n : ℕ} {f g : Bfn n} (hf : IsQuadFn f) (hg : IsQuadFn g) :
    IsQuadFn (fun x => f x + g x) := by
  intro x a b
  have h1 := hf x a b; have h2 := hg x a b
  simp only [polarForm] at h1 h2 ⊢
  linear_combination h1 + h2

theorem isQuadFn_smul {n : ℕ} (c : F) {f : Bfn n} (hf : IsQuadFn f) :
    IsQuadFn (fun x => c * f x) := by
  intro x a b
  have h1 := hf x a b
  simp only [polarForm] at h1 ⊢
  linear_combination c * h1

def quadSub (n : ℕ) : Submodule F (Bfn n) where
  carrier := {f | IsQuadFn f}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hf hg => isQuadFn_add hf hg
  smul_mem' := fun c {_} hf => isQuadFn_smul c hf

theorem affSub_le_quadSub (n : ℕ) : affSub n ≤ quadSub n :=
  fun _ hf => isQuadFn_of_isAffineFn hf

theorem isQuadFn_mul_affine {n : ℕ} {f g : Bfn n} (hf : IsAffineFn f) (hg : IsAffineFn g) :
    IsQuadFn (fun x => f x * g x) ∧
      ∀ a b, polarForm (fun x => f x * g x) a b =
        (f a + f 0) * (g b + g 0) + (f b + f 0) * (g a + g 0) := by
  obtain ⟨cf, uf, hfeq⟩ := (isAffineFn_iff_exists f).mp hf
  obtain ⟨cg, ug, hgeq⟩ := (isAffineFn_iff_exists g).mp hg
  constructor
  · intro x a b
    simp only [polarForm, hfeq, hgeq, linForm_add, linForm_zero]
    simpa [add_assoc] using f_mul_quad_alg cf cg
      (linForm uf x) (linForm uf a) (linForm uf b) (linForm ug x) (linForm ug a) (linForm ug b)
  · intro a b
    simp only [polarForm, hfeq, hgeq, linForm_add, linForm_zero]
    exact f_mul_polar_alg cf cg (linForm uf a) (linForm uf b) (linForm ug a) (linForm ug b)

def polarBilin {n : ℕ} (f : Bfn n) (hf : IsQuadFn f) :
    (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F where
  toFun a :=
    { toFun := fun b => polarForm f a b
      map_add' := fun b c => polarForm_add_right hf a b c
      map_smul' := fun c b => by
        rcases f_zero_or_one c with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply, polarForm, add_zero]
          linear_combination f_add_self (f a) + f_add_self (f 0)
        · simp }
  map_add' a c := LinearMap.ext fun b => polarForm_add_left hf a c b
  map_smul' c a := LinearMap.ext fun b => by
    rcases f_zero_or_one c with rfl | rfl
    · simp only [zero_smul, RingHom.id_apply, LinearMap.zero_apply]
      change polarForm f 0 b = 0
      simp only [polarForm, zero_add]
      linear_combination f_add_self (f b) + f_add_self (f 0)
    · simp

theorem alt_symm {n : ℕ} (B : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F)
    (halt : ∀ a, B a a = 0) (a b : Fin n → F) : B a b = B b a := by
  have h := halt (a + b)
  simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
  exact (f_eq_of_add_zero _ _ h).symm

private theorem ker_disj_span_pair {n : ℕ} (B : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F)
    (halt : ∀ a, B a a = 0) {p q : Fin n → F} (hpq : B p q = 1) (hqp : B q p = 1) :
    LinearMap.ker B ⊓ Submodule.span F ({p, q} : Set (Fin n → F)) = ⊥ ∧
      Module.finrank F (Submodule.span F ({p, q} : Set (Fin n → F))) = 2 := by
  let S := Submodule.span F ({p, q} : Set (Fin n → F))
  have hdisj : LinearMap.ker B ⊓ S = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z ⟨hzker, hzS⟩
    have hzS' : z ∈ Submodule.span F ({p, q} : Set (Fin n → F)) := hzS
    rw [Submodule.mem_span_pair] at hzS'
    obtain ⟨c1, c2, rfl⟩ := hzS'
    have hzker' : B (c1 • p + c2 • q) = 0 := hzker
    have hzq : B (c1 • p + c2 • q) q = 0 := by rw [hzker']; rfl
    have hzp : B (c1 • p + c2 • q) p = 0 := by rw [hzker']; rfl
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      halt, hpq, hqp, mul_zero, mul_one, add_zero, zero_add] at hzq hzp
    simp [hzq, hzp]
  have hpair_indep : LinearIndependent F ![p, q] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have hgq := congrArg (fun x => B x q) hg
    have hgp := congrArg (fun x => B x p) hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, halt, hpq, hqp, mul_zero, mul_one,
      add_zero, zero_add] at hgq hgp
    intro i; fin_cases i
    · exact hgq
    · exact hgp
  have hS_dim : Module.finrank F S = 2 := by
    have hrange : Set.range ![p, q] = ({p, q} : Set (Fin n → F)) := by
      ext x; simp [or_comm]
    change Module.finrank F (Submodule.span F ({p, q} : Set (Fin n → F))) = 2
    rw [← hrange, finrank_span_eq_card hpair_indep, Fintype.card_fin]
  exact ⟨hdisj, hS_dim⟩

theorem alt_wedge_decomp {n : ℕ} :
    ∀ (t : ℕ) (B : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F),
      (∀ a, B a a = 0) →
      n - Module.finrank F (LinearMap.ker B) ≤ 2 * t + 1 →
      ∃ (u v : Fin t → Fin n → F),
        ∀ a b, B a b = ∑ r : Fin t, (linForm (u r) a * linForm (v r) b +
          linForm (u r) b * linForm (v r) a) := by
  intro t
  induction t with
  | zero =>
    intro B halt hcodim
    by_cases hB : B = 0
    · refine ⟨0, 0, fun a b => ?_⟩
      simp [hB]
    · exfalso
      have hex : ∃ p q : Fin n → F, B p q = 1 := by
        by_contra hno
        apply hB
        refine LinearMap.ext fun p => LinearMap.ext fun q => ?_
        rcases f_zero_or_one (B p q) with h0 | h1
        · exact h0
        · exact False.elim (hno ⟨p, q, h1⟩)
      obtain ⟨p, q, hpq⟩ := hex
      have hqp : B q p = 1 := by rw [alt_symm B halt q p]; exact hpq
      obtain ⟨hdisj, hS_dim⟩ := ker_disj_span_pair B halt hpq hqp
      let S : Submodule F (Fin n → F) := Submodule.span F ({p, q} : Set (Fin n → F))
      let U : Submodule F (Fin n → F) := LinearMap.ker B ⊔ S
      let I : Submodule F (Fin n → F) := LinearMap.ker B ⊓ S
      have hsup : Module.finrank F U + Module.finrank F I = Module.finrank F (LinearMap.ker B) + Module.finrank F S := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker B) S
      have hIdim : Module.finrank F I = 0 := by change Module.finrank F ↥(LinearMap.ker B ⊓ S) = 0; rw [hdisj, finrank_bot]
      rw [hIdim, add_zero, hS_dim] at hsup
      have hle : Module.finrank F U ≤ n := by
        have := Submodule.finrank_le U
        simpa [Module.finrank_fin_fun] using this
      omega
  | succ t ih =>
    intro B halt hcodim
    by_cases hB : B = 0
    · refine ⟨0, 0, fun a b => ?_⟩
      simp [hB, linForm]
    · have hex : ∃ p q : Fin n → F, B p q = 1 := by
        by_contra hno
        apply hB
        refine LinearMap.ext fun p => LinearMap.ext fun q => ?_
        rcases f_zero_or_one (B p q) with h0 | h1
        · exact h0
        · exact False.elim (hno ⟨p, q, h1⟩)
      obtain ⟨p, q, hpq⟩ := hex
      have hqp : B q p = 1 := by rw [alt_symm B halt q p]; exact hpq
      let u0 : Fin n → F := fun i => B (Pi.single i 1) q
      let v0 : Fin n → F := fun i => B p (Pi.single i 1)
      have hu0 : ∀ x, linForm u0 x = B x q := by
        intro x
        conv_rhs => rw [vec_eq_sum_single x]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul, linForm, u0]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hv0 : ∀ x, linForm v0 x = B p x := by
        intro x
        conv_rhs => rw [vec_eq_sum_single x]
        simp only [map_sum, map_smul, smul_eq_mul, linForm, v0]
        refine Finset.sum_congr rfl fun i _ => by ring
      let W0 : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F :=
        { toFun := fun a =>
            { toFun := fun b => linForm u0 a * linForm v0 b + linForm u0 b * linForm v0 a
              map_add' := fun b c => by simp only [linForm_add]; ring
              map_smul' := fun c b => by
                simp only [linForm_smul, RingHom.id_apply, smul_eq_mul]; ring }
          map_add' := fun a c => LinearMap.ext fun b => by
            show linForm u0 (a + c) * linForm v0 b + linForm u0 b * linForm v0 (a + c) =
              (linForm u0 a * linForm v0 b + linForm u0 b * linForm v0 a) +
              (linForm u0 c * linForm v0 b + linForm u0 b * linForm v0 c)
            simp only [linForm_add]; ring
          map_smul' := fun c a => LinearMap.ext fun b => by
            show linForm u0 (c • a) * linForm v0 b + linForm u0 b * linForm v0 (c • a) =
              c * (linForm u0 a * linForm v0 b + linForm u0 b * linForm v0 a)
            simp only [linForm_smul]; ring }
      let B' := B + W0
      have halt' : ∀ a, B' a a = 0 := by
        intro a
        show B a a + (linForm u0 a * linForm v0 a + linForm u0 a * linForm v0 a) = 0
        rw [halt, zero_add, f_add_self]
      obtain ⟨hdisj, hS_dim⟩ := ker_disj_span_pair B halt hpq hqp
      let S : Submodule F (Fin n → F) := Submodule.span F ({p, q} : Set (Fin n → F))
      have hsup_le : LinearMap.ker B ⊔ S ≤ LinearMap.ker B' := by
        rw [sup_le_iff]
        constructor
        · intro z hz
          have hz' : B z = 0 := hz
          change B' z = 0
          refine LinearMap.ext fun b => ?_
          show B z b + (linForm u0 z * linForm v0 b + linForm u0 b * linForm v0 z) = 0
          have hzb : B z b = 0 := by rw [hz']; rfl
          have hzq : B z q = 0 := by rw [hz']; rfl
          have hzp : B p z = 0 := by rw [alt_symm B halt p z, hz']; rfl
          rw [hu0, hu0, hv0, hv0, hzb, hzq, hzp]; ring
        · rw [Submodule.span_le]
          intro z hz
          change B' z = 0
          refine LinearMap.ext fun b => ?_
          show B z b + (linForm u0 z * linForm v0 b + linForm u0 b * linForm v0 z) = 0
          rw [hu0, hu0, hv0, hv0]
          rcases Set.mem_insert_iff.mp hz with rfl | hzq'
          · rw [hpq, halt, one_mul, mul_zero, add_zero, f_add_self]
          · rw [Set.mem_singleton_iff.mp hzq', halt, hpq, zero_mul, mul_one, zero_add,
              alt_symm B halt q b, alt_symm B halt b q, f_add_self]
      have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker B) S
      rw [hdisj, finrank_bot, add_zero, hS_dim] at hsup_dim
      have hker_mono := Submodule.finrank_mono hsup_le
      have hcodim' : n - Module.finrank F (LinearMap.ker B') ≤ 2 * t + 1 := by omega
      obtain ⟨ut, vt, hB'⟩ := ih B' halt' hcodim'
      refine ⟨Fin.cons u0 ut, Fin.cons v0 vt, fun a b => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact f_cancel_right _ _ _ (hB' a b)

/-! ### Walsh spectrum and weight bounds -/

def chiVal (z : F) : ℤ := if z = 0 then 1 else -1

theorem chiVal_zero : chiVal 0 = 1 := rfl
theorem chiVal_one : chiVal 1 = -1 := rfl
theorem chiVal_add (a b : F) : chiVal (a + b) = chiVal a * chiVal b := by
  revert a b; decide
theorem chiVal_sq (a : F) : chiVal a * chiVal a = 1 := by
  revert a; decide
theorem chiVal_mul_step (w l r : F) :
    2 * chiVal (w + l * r) =
      chiVal w + chiVal (w + l) + chiVal (w + r) - chiVal (w + l + r) := by
  revert w l r; decide

def walshSum {n : ℕ} (f : Bfn n) : ℤ := ∑ x : Fin n → F, chiVal (f x)

def weightFn {n : ℕ} (f : Bfn n) : ℕ := (Finset.univ.filter (fun x => f x ≠ 0)).card

theorem weightFn_eq_sum_val {n : ℕ} (f : Bfn n) :
    weightFn f = ∑ x : Fin n → F, (f x).val := by
  unfold weightFn
  have hpoint : ∀ x : Fin n → F, (f x).val = if f x ≠ 0 then 1 else 0 := by
    intro x
    rcases f_zero_or_one (f x) with hzero | hone
    · rw [hzero]; decide
    · rw [hone]; decide
  simp_rw [hpoint, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    mul_one]

theorem walshSum_eq_weight {n : ℕ} (f : Bfn n) :
    walshSum f = (2 : ℤ) ^ n - 2 * (weightFn f : ℤ) := by
  unfold walshSum
  rw [weightFn_eq_sum_val, Nat.cast_sum]
  have hpoint : ∀ x : Fin n → F, chiVal (f x) = 1 - 2 * ((f x).val : ℤ) := by
    intro x
    rcases f_zero_or_one (f x) with hzero | hone
    · rw [hzero]; decide
    · rw [hone]; decide
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, ← Finset.mul_sum]
  simp

theorem sum_chiVal_linear_subspace {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
    (L : V →ₗ[F] F) :
    (∑ v : V, chiVal (L v)) = (Fintype.card V : ℤ) ∨ (∑ v : V, chiVal (L v)) = 0 := by
  by_cases hL : L = 0
  · left; simp [hL, chiVal]
  · right
    have hex : ∃ v0 : V, L v0 = 1 := by
      by_contra hno
      apply hL
      refine LinearMap.ext fun v => ?_
      rcases f_zero_or_one (L v) with h0 | h1
      · exact h0
      · exact False.elim (hno ⟨v, h1⟩)
    obtain ⟨v0, hv0⟩ := hex
    set S := ∑ v : V, chiVal (L v)
    have hshift : S = -S := by
      calc S = ∑ v : V, chiVal (L (v + v0)) :=
            (Equiv.sum_comp (Equiv.addRight v0) (fun v => chiVal (L v))).symm
        _ = ∑ v : V, (- chiVal (L v)) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [map_add, chiVal_add, hv0, chiVal_one]
            ring
        _ = -S := by simp [S, Finset.sum_neg_distrib]
    omega

theorem sum_chiVal_linear_eq_ite {n : ℕ} (B : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F)
    (a : Fin n → F) [Decidable (a ∈ LinearMap.ker B)] :
    (∑ x : Fin n → F, chiVal (B a x)) = if a ∈ LinearMap.ker B then (2 : ℤ) ^ n else 0 := by
  split_ifs with ha
  · have ha' : B a = 0 := ha
    simp [ha', chiVal]
  · rcases sum_chiVal_linear_subspace (B a) with hcard | hzero
    · exfalso
      apply ha
      rw [LinearMap.mem_ker]
      by_contra hne
      have hex : ∃ x0 : Fin n → F, B a x0 = 1 := by
        by_contra hno
        apply hne
        refine LinearMap.ext fun x => ?_
        rcases f_zero_or_one (B a x) with h0 | h1
        · exact h0
        · exact False.elim (hno ⟨x, h1⟩)
      obtain ⟨x0, hx0⟩ := hex
      set S := ∑ x : Fin n → F, chiVal (B a x)
      have hshift : S = -S := by
        calc S = ∑ x : Fin n → F, chiVal (B a (x + x0)) :=
              (Equiv.sum_comp (Equiv.addRight x0) (fun x => chiVal (B a x))).symm
          _ = -S := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [map_add, chiVal_add, hx0, chiVal_one]; ring
      have hpos : 0 < Fintype.card (Fin n → F) := Fintype.card_pos
      omega
    · exact hzero

theorem walshSum_sq_quad {n : ℕ} {f : Bfn n} (hf : IsQuadFn f) :
    walshSum f * walshSum f = 0 ∨
      walshSum f * walshSum f =
        (2 : ℤ) ^ (n + Module.finrank F (LinearMap.ker (polarBilin f hf))) := by
  classical
  let B := polarBilin f hf
  have hsq : walshSum f * walshSum f =
      ∑ a : Fin n → F, chiVal (f a + f 0) * ∑ x : Fin n → F, chiVal (B a x) := by
    unfold walshSum
    rw [Finset.sum_mul]
    have hinner : ∀ x : Fin n → F,
        chiVal (f x) * (∑ y : Fin n → F, chiVal (f y)) =
          ∑ a : Fin n → F, chiVal (f a + f 0) * chiVal (B a x) := by
      intro x
      rw [Finset.mul_sum]
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [Equiv.coe_addLeft]
      rw [← chiVal_add, add_comm (f x), f_shift_polar_alg (f (x + a)) (f x) (f a) (f 0), chiVal_add]
      have hcomm : f (x + a) + f x + f a + f 0 = B a x := by
        show f (x + a) + f x + f a + f 0 = polarForm f a x
        simp only [polarForm, add_comm x a]
        ring
      rw [hcomm, mul_comm]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
  simp_rw [sum_chiVal_linear_eq_ite B, mul_ite, mul_zero] at hsq
  rw [← Finset.sum_filter] at hsq
  let K := LinearMap.ker B
  have hsub : (∑ a ∈ Finset.univ.filter (· ∈ K), chiVal (f a + f 0) * (2 : ℤ) ^ n) =
      (2 : ℤ) ^ n * ∑ u : K, chiVal (f u.val + f 0) := by
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    refine Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext_iff.mp h)
      (fun u _ => ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hsub] at hsq
  let Lrad : K →ₗ[F] F :=
    { toFun := fun u => f u.val + f 0
      map_add' := fun u v => by
        have hu : B u.val = 0 := u.property
        have huv : polarForm f u.val v.val = 0 := by
          change B u.val v.val = 0
          rw [hu]; rfl
        exact f_aff_map_add _ _ _ _ (f_four_zero_alg _ _ _ _ huv)
      map_smul' := fun c u => by
        rcases f_zero_or_one c with rfl | rfl
        · simp only [zero_smul, Submodule.coe_zero, RingHom.id_apply, f_add_self]
        · simp }
  rcases sum_chiVal_linear_subspace Lrad with hcard | hzero
  · right
    have hcard' : Fintype.card K = 2 ^ Module.finrank F K := by
      rw [Fintype.card_congr (Module.finBasis F K).equivFun.toEquiv, Fintype.card_fun,
        ZMod.card, Fintype.card_fin]
    have hLsum : (∑ u : K, chiVal (f u.val + f 0)) = (Fintype.card K : ℤ) := hcard
    rw [hLsum, hcard', Nat.cast_pow, Nat.cast_ofNat, ← pow_add] at hsq
    exact hsq
  · left
    have hLsum : (∑ u : K, chiVal (f u.val + f 0)) = 0 := hzero
    rw [hLsum, mul_zero] at hsq
    exact hsq

def wedgeFn {n : ℕ} (u v : Fin n → F) : Bfn n :=
  fun x => linForm u x * linForm v x

theorem polarForm_sum {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → Bfn n) (a b : Fin n → F) :
    polarForm (fun x => ∑ i ∈ s, f i x) a b = ∑ i ∈ s, polarForm (f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polarForm]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hadd : polarForm (fun x => f j x + ∑ i ∈ s, f i x) a b =
        polarForm (f j) a b + polarForm (fun x => ∑ i ∈ s, f i x) a b := by
      simp only [polarForm]; ring
    rw [hadd, ih]

theorem quad_wedge_decomp_of_walsh_sq {n : ℕ} {f : Bfn n} (hf : IsQuadFn f) (r : ℕ)
    (hgt : (2 : ℤ) ^ (2 * n) < (2 : ℤ) ^ (2 * r + 2) * (walshSum f * walshSum f)) :
    ∃ (a : Bfn n) (u v : Fin r → Fin n → F),
      IsAffineFn a ∧ ∀ x, f x = a x + ∑ k : Fin r, wedgeFn (u k) (v k) x := by
  rcases walshSum_sq_quad hf with hzero | hpow
  · rw [hzero, mul_zero] at hgt
    exact absurd hgt (not_lt_of_ge (by positivity))
  · rw [hpow, ← pow_add] at hgt
    have hexp : 2 * n < (2 * r + 2) + (n + Module.finrank F (LinearMap.ker (polarBilin f hf))) := by
      by_contra hle
      push Not at hle
      have hpow_le : (2 : ℤ) ^ ((2 * r + 2) + (n + Module.finrank F (LinearMap.ker (polarBilin f hf)))) ≤
          (2 : ℤ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) hle
      linarith
    have hcodim : n - Module.finrank F (LinearMap.ker (polarBilin f hf)) ≤ 2 * r + 1 := by omega
    obtain ⟨u, v, huv⟩ := alt_wedge_decomp r (polarBilin f hf) (polarForm_self f) hcodim
    let g : Bfn n := fun x => ∑ k : Fin r, wedgeFn (u k) (v k) x
    have hdiff_aff : IsAffineFn (fun x => f x + g x) := by
      apply isAffineFn_of_polarForm_zero
      intro x y
      have hpol_g : polarForm g x y = ∑ k : Fin r,
          (linForm (u k) x * linForm (v k) y + linForm (u k) y * linForm (v k) x) := by
        rw [polarForm_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hlin_u : IsAffineFn (linForm (u k)) := by
          simpa using isAffineFn_const_add_linForm 0 (u k)
        have hlin_v : IsAffineFn (linForm (v k)) := by
          simpa using isAffineFn_const_add_linForm 0 (v k)
        have hp := (isQuadFn_mul_affine hlin_u hlin_v).2 x y
        simp only [linForm_zero, add_zero] at hp
        exact hp
      have hpol_add : polarForm (fun z => f z + g z) x y = polarForm f x y + polarForm g x y := by
        simp only [polarForm]; ring
      rw [hpol_add, hpol_g, ← huv x y]
      exact f_add_self _
    refine ⟨fun x => f x + g x, u, v, hdiff_aff, fun x => ?_⟩
    linear_combination - f_add_self (g x)

theorem quad_one_wedge_of_weight_lt {n : ℕ} {f : Bfn n} (hf : IsQuadFn f)
    (hwt : 8 * weightFn f < 3 * 2 ^ n) :
    ∃ (a : Bfn n) (u v : Fin n → F),
      IsAffineFn a ∧ ∀ x, f x = a x + wedgeFn u v x := by
  have hws : (2 : ℤ) ^ n < 4 * walshSum f := by
    rw [walshSum_eq_weight]
    have hwt' : (8 : ℤ) * (weightFn f : ℤ) < 3 * (2 : ℤ) ^ n := by exact_mod_cast hwt
    linarith
  have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  have hsq : (2 : ℤ) ^ (2 * n) < (2 : ℤ) ^ (2 * 1 + 2) * (walshSum f * walshSum f) := by
    have hmul : (2 : ℤ) ^ n * (2 : ℤ) ^ n < (4 * walshSum f) * (4 * walshSum f) :=
      mul_lt_mul'' hws hws (le_of_lt hpos) (le_of_lt hpos)
    calc (2 : ℤ) ^ (2 * n) = (2 : ℤ) ^ n * (2 : ℤ) ^ n := by rw [← pow_add, two_mul]
      _ < (4 * walshSum f) * (4 * walshSum f) := hmul
      _ = (2 : ℤ) ^ (2 * 1 + 2) * (walshSum f * walshSum f) := by ring
  obtain ⟨a, u, v, ha, hfeq⟩ := quad_wedge_decomp_of_walsh_sq hf 1 hsq
  refine ⟨a, u 0, v 0, ha, fun x => ?_⟩
  simpa using hfeq x

theorem quad_two_wedges_of_weight_lt {n : ℕ} {f : Bfn n} (hf : IsQuadFn f)
    (hwt : 16 * weightFn f < 7 * 2 ^ n) :
    ∃ (a : Bfn n) (uA vA uB vB : Fin n → F),
      IsAffineFn a ∧ ∀ x, f x = a x + wedgeFn uA vA x + wedgeFn uB vB x := by
  have hws : (2 : ℤ) ^ n < 8 * walshSum f := by
    rw [walshSum_eq_weight]
    have hwt' : (16 : ℤ) * (weightFn f : ℤ) < 7 * (2 : ℤ) ^ n := by exact_mod_cast hwt
    linarith
  have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  have hsq : (2 : ℤ) ^ (2 * n) < (2 : ℤ) ^ (2 * 2 + 2) * (walshSum f * walshSum f) := by
    have hmul : (2 : ℤ) ^ n * (2 : ℤ) ^ n < (8 * walshSum f) * (8 * walshSum f) :=
      mul_lt_mul'' hws hws (le_of_lt hpos) (le_of_lt hpos)
    calc (2 : ℤ) ^ (2 * n) = (2 : ℤ) ^ n * (2 : ℤ) ^ n := by rw [← pow_add, two_mul]
      _ < (8 * walshSum f) * (8 * walshSum f) := hmul
      _ = (2 : ℤ) ^ (2 * 2 + 2) * (walshSum f * walshSum f) := by ring
  obtain ⟨a, u, v, ha, hfeq⟩ := quad_wedge_decomp_of_walsh_sq hf 2 hsq
  refine ⟨a, u 0, v 0, u 1, v 1, ha, fun x => ?_⟩
  have hx := hfeq x
  rw [Fin.sum_univ_two] at hx
  rw [hx]; ring

/-! ### Four-fiber light-support one-wedge step and sixteen-cell two-wedge step -/

private theorem four_fiber_sum_exact (pl pr : F) :
    ∑ ab : F × F, (pl * pr + ab.2 * pl + ab.1 * pr + ab.1 * ab.2).val = 1 := by
  revert pl pr; decide

private theorem four_fiber_sum_le_three (q pl pr : F) :
    ∑ ab : F × F, (q + ab.2 * pl + ab.1 * pr + ab.1 * ab.2).val ≤ 3 := by
  revert q pl pr; decide

theorem lightSupportOneWedgeStep {n : ℕ} (E : Finset (Fin n → F)) (hE : 4 * E.card < 2 ^ n)
    {pL pR qFn : Bfn n} (hpL : IsQuadFn pL) (hpR : IsQuadFn pR) (hq : IsQuadFn qFn)
    (hagree : ∀ x, x ∉ E → qFn x = pL x * pR x) :
    ∃ (cL cR : F) (a : Bfn n) (u v : Fin n → F),
      IsAffineFn a ∧ ∀ x, qFn x = cL * pL x + cR * pR x + a x + wedgeFn u v x := by
  let g : F × F → Bfn n := fun ab x => qFn x + ab.2 * pL x + ab.1 * pR x + ab.1 * ab.2
  have hg_quad : ∀ ab : F × F, IsQuadFn (g ab) := fun ab =>
    isQuadFn_add (isQuadFn_add (isQuadFn_add hq (isQuadFn_smul ab.2 hpL))
      (isQuadFn_smul ab.1 hpR)) (isQuadFn_const (ab.1 * ab.2))
  have hsum_wt : ∑ ab : F × F, weightFn (g ab) ≤ 2 ^ n + 2 * E.card := by
    simp_rw [weightFn_eq_sum_val]
    rw [Finset.sum_comm]
    have hpt : ∀ x : Fin n → F,
        ∑ ab : F × F, (g ab x).val ≤ 1 + 2 * (if x ∈ E then 1 else 0) := by
      intro x
      by_cases hx : x ∈ E
      · simp only [hx, ite_true]
        exact four_fiber_sum_le_three (qFn x) (pL x) (pR x)
      · simp only [hx, ite_false, mul_zero, add_zero, g, hagree x hx]
        exact le_of_eq (four_fiber_sum_exact (pL x) (pR x))
    calc ∑ x : Fin n → F, ∑ ab : F × F, (g ab x).val
        ≤ ∑ x : Fin n → F, (1 + 2 * (if x ∈ E then 1 else 0)) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = 2 ^ n + 2 * E.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            ZMod.card, Fintype.card_fin, ← Finset.mul_sum, Finset.sum_ite,
            Finset.sum_const_zero, add_zero, Finset.sum_const]
          simp
  have hex_ab : ∃ ab : F × F, 8 * weightFn (g ab) < 3 * 2 ^ n := by
    by_contra hno
    push Not at hno
    have hlow : ∑ _ab : F × F, (3 * 2 ^ n) ≤ ∑ ab : F × F, (8 * weightFn (g ab)) :=
      Finset.sum_le_sum fun ab _ => hno ab
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
      ← Finset.mul_sum] at hlow
    have hpow_pos : 0 < 2 ^ n := Nat.two_pow_pos n
    simp only [smul_eq_mul] at hlow
    omega
  obtain ⟨ab, hab⟩ := hex_ab
  obtain ⟨a', u, v, ha', hgeq⟩ := quad_one_wedge_of_weight_lt (hg_quad ab) hab
  refine ⟨ab.2, ab.1, fun x => a' x + ab.1 * ab.2, u, v,
    isAffineFn_add ha' (isAffineFn_const _), fun x => ?_⟩
  have hx := hgeq x
  dsimp only [g] at hx
  linear_combination hx - ab.2 * f_add_self (pL x) - ab.1 * f_add_self (pR x) - f_add_self (ab.1 * ab.2)

private theorem sixteen_cell_sum_exact (pa ya pb yb : F) :
    ∑ t : (F × F) × (F × F),
      (pa * ya + pb * yb + t.1.2 * pa + t.1.1 * ya + t.1.1 * t.1.2 +
        t.2.2 * pb + t.2.1 * yb + t.2.1 * t.2.2).val = 6 := by
  revert pa ya pb yb; decide

private theorem sixteen_cell_sum_le_ten (q pa ya pb yb : F) :
    ∑ t : (F × F) × (F × F),
      (q + t.1.2 * pa + t.1.1 * ya + t.1.1 * t.1.2 +
        t.2.2 * pb + t.2.1 * yb + t.2.1 * t.2.2).val ≤ 10 := by
  revert q pa ya pb yb; decide

theorem sixteenCellTwoWedgeStep {n : ℕ} (E : Finset (Fin n → F)) (hE : 8 * E.card ≤ 2 ^ n)
    {pA yA pB yB qFn : Bfn n} (hpA : IsQuadFn pA) (hyA : IsQuadFn yA)
    (hpB : IsQuadFn pB) (hyB : IsQuadFn yB) (hq : IsQuadFn qFn)
    (hagree : ∀ x, x ∉ E → qFn x = pA x * yA x + pB x * yB x) :
    ∃ (cPA cYA cPB cYB : F) (a : Bfn n) (uA vA uB vB : Fin n → F),
      IsAffineFn a ∧
        ∀ x, qFn x = cPA * pA x + cYA * yA x + cPB * pB x + cYB * yB x + a x +
          wedgeFn uA vA x + wedgeFn uB vB x := by
  let g : (F × F) × (F × F) → Bfn n := fun t x =>
    qFn x + t.1.2 * pA x + t.1.1 * yA x + t.1.1 * t.1.2 +
      t.2.2 * pB x + t.2.1 * yB x + t.2.1 * t.2.2
  have hg_quad : ∀ t : (F × F) × (F × F), IsQuadFn (g t) := fun t =>
    isQuadFn_add
      (isQuadFn_add
        (isQuadFn_add
          (isQuadFn_add
            (isQuadFn_add (isQuadFn_add hq (isQuadFn_smul t.1.2 hpA)) (isQuadFn_smul t.1.1 hyA))
            (isQuadFn_const _))
          (isQuadFn_smul t.2.2 hpB))
        (isQuadFn_smul t.2.1 hyB))
      (isQuadFn_const _)
  have hsum_wt : ∑ t : (F × F) × (F × F), weightFn (g t) ≤ 6 * 2 ^ n + 4 * E.card := by
    simp_rw [weightFn_eq_sum_val]
    rw [Finset.sum_comm]
    have hpt : ∀ x : Fin n → F,
        ∑ t : (F × F) × (F × F), (g t x).val ≤ 6 + 4 * (if x ∈ E then 1 else 0) := by
      intro x
      by_cases hx : x ∈ E
      · simp only [hx, ite_true]
        exact sixteen_cell_sum_le_ten (qFn x) (pA x) (yA x) (pB x) (yB x)
      · simp only [hx, ite_false, mul_zero, add_zero, g, hagree x hx]
        exact le_of_eq (sixteen_cell_sum_exact (pA x) (yA x) (pB x) (yB x))
    calc ∑ x : Fin n → F, ∑ t : (F × F) × (F × F), (g t x).val
        ≤ ∑ x : Fin n → F, (6 + 4 * (if x ∈ E then 1 else 0)) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = 6 * 2 ^ n + 4 * E.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            ZMod.card, Fintype.card_fin, ← Finset.mul_sum, Finset.sum_ite,
            Finset.sum_const_zero, add_zero, Finset.sum_const]
          simp [mul_comm]
  have hex_t : ∃ t : (F × F) × (F × F), 16 * weightFn (g t) < 7 * 2 ^ n := by
    by_contra hno
    push Not at hno
    have hlow : ∑ _t : (F × F) × (F × F), (7 * 2 ^ n) ≤
        ∑ t : (F × F) × (F × F), (16 * weightFn (g t)) :=
      Finset.sum_le_sum fun t _ => hno t
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card,
      ← Finset.mul_sum] at hlow
    have hpow_pos : 0 < 2 ^ n := Nat.two_pow_pos n
    simp only [smul_eq_mul] at hlow
    omega
  obtain ⟨t, ht⟩ := hex_t
  obtain ⟨a', uA, vA, uB, vB, ha', hgeq⟩ := quad_two_wedges_of_weight_lt (hg_quad t) ht
  refine ⟨t.1.2, t.1.1, t.2.2, t.2.1, fun x => a' x + t.1.1 * t.1.2 + t.2.1 * t.2.2,
    uA, vA, uB, vB,
    isAffineFn_add (isAffineFn_add ha' (isAffineFn_const _)) (isAffineFn_const _), fun x => ?_⟩
  have hx := hgeq x
  dsimp only [g] at hx
  linear_combination hx - t.1.2 * f_add_self (pA x) - t.1.1 * f_add_self (yA x) -
    t.2.2 * f_add_self (pB x) - t.2.1 * f_add_self (yB x) -
    f_add_self (t.1.1 * t.1.2) - f_add_self (t.2.1 * t.2.2)


/-! ### Walsh sums of affine functions, blade weights, and shared-factor normalization -/

private theorem f_solve_add (a b c : F) (h : a + b = c) : b = a + c := by
  revert a b c h; decide

private theorem abs_four_step_int (w a b c d : ℤ) (hw : 2 * w = a + b + c - d) :
    2 * |w| ≤ |a| + |b| + |c| + |d| := by
  rcases le_total 0 w with hw0 | hw0 <;>
    rcases le_total 0 a with ha0 | ha0 <;>
    rcases le_total 0 b with hb0 | hb0 <;>
    rcases le_total 0 c with hc0 | hc0 <;>
    rcases le_total 0 d with hd0 | hd0 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, *] <;>
    omega

theorem walshSum_affine_eq_zero {n : ℕ} {a : Bfn n} (ha : IsAffineFn a)
    (hnc : ∀ c : F, ∃ x, a x ≠ c) : walshSum a = 0 := by
  obtain ⟨c, u, hcu⟩ := (isAffineFn_iff_exists a).mp ha
  let L : (Fin n → F) →ₗ[F] F :=
    { toFun := linForm u
      map_add' := fun x y => linForm_add u x y
      map_smul' := fun r x => by simp [linForm_smul] }
  have hLne : L ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hnc c
    apply hx
    have hLx : L x = 0 := by rw [h0]; rfl
    change linForm u x = 0 at hLx
    rw [hcu x, hLx, add_zero]
  have hex : ∃ x0 : Fin n → F, L x0 = 1 := by
    by_contra hno
    apply hLne
    refine LinearMap.ext fun x => ?_
    rcases f_zero_or_one (L x) with hz | ho
    · exact hz
    · exact False.elim (hno ⟨x, ho⟩)
  obtain ⟨x0, hx0⟩ := hex
  have hsumL : (∑ x : Fin n → F, chiVal (linForm u x)) = 0 := by
    set S := ∑ x : Fin n → F, chiVal (linForm u x)
    have hshift : S = -S := by
      calc S = ∑ x : Fin n → F, chiVal (linForm u (x + x0)) :=
            (Equiv.sum_comp (Equiv.addRight x0) (fun x => chiVal (linForm u x))).symm
        _ = ∑ x : Fin n → F, (- chiVal (linForm u x)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            change chiVal (L (x + x0)) = - chiVal (L x)
            rw [map_add, chiVal_add, hx0, chiVal_one]; ring
        _ = -S := by simp [S, Finset.sum_neg_distrib]
    omega
  unfold walshSum
  have hexp : (∑ x : Fin n → F, chiVal (a x)) =
      chiVal c * ∑ x : Fin n → F, chiVal (linForm u x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hcu x, chiVal_add]
  rw [hexp, hsumL, mul_zero]

private theorem mul_self_add_const_alg (p c : F) : p * (p + c) = (1 + c) * p := by
  revert p c; decide

theorem not_const_of_mul_not_affine {n : ℕ} {p q : Bfn n}
    (hp : IsAffineFn p) (hq : IsAffineFn q) (hnot : ¬ IsAffineFn (fun x => p x * q x)) :
    ∀ c : F, (∃ x, p x ≠ c) ∧ (∃ x, q x ≠ c) ∧ (∃ x, p x + q x ≠ c) := by
  intro c
  refine ⟨?_, ?_, ?_⟩
  · by_contra hno
    push Not at hno
    apply hnot
    have heq : (fun x => p x * q x) = fun x => c * q x := funext fun x => by rw [hno x]
    rw [heq]
    exact (affSub n).smul_mem c hq
  · by_contra hno
    push Not at hno
    apply hnot
    have heq : (fun x => p x * q x) = fun x => c * p x := funext fun x => by
      rw [hno x, mul_comm]
    rw [heq]
    exact (affSub n).smul_mem c hp
  · by_contra hno
    push Not at hno
    apply hnot
    have heq : (fun x => p x * q x) = fun x => (1 + c) * p x := funext fun x => by
      have hqx : q x = p x + c := f_solve_add (p x) (q x) c (hno x)
      rw [hqx, mul_self_add_const_alg]
    rw [heq]
    exact (affSub n).smul_mem (1 + c) hp

theorem pure_wedge_weight_eq {n : ℕ} {p q : Bfn n}
    (hp : IsAffineFn p) (hq : IsAffineFn q) (hnot : ¬ IsAffineFn (fun x => p x * q x)) :
    4 * weightFn (fun x => p x * q x) = 2 ^ n ∧ 0 < weightFn (fun x => p x * q x) := by
  have hnc := not_const_of_mul_not_affine hp hq hnot
  have hwp : walshSum p = 0 := walshSum_affine_eq_zero hp (fun c => (hnc c).1)
  have hwq : walshSum q = 0 := walshSum_affine_eq_zero hq (fun c => (hnc c).2.1)
  have hwpq : walshSum (fun x => p x + q x) = 0 :=
    walshSum_affine_eq_zero (isAffineFn_add hp hq) (fun c => (hnc c).2.2)
  have hstep : 2 * walshSum (fun x => p x * q x) =
      (2 : ℤ) ^ n + walshSum p + walshSum q - walshSum (fun x => p x + q x) := by
    unfold walshSum
    rw [Finset.mul_sum]
    have hpt : ∀ x : Fin n → F,
        2 * chiVal (p x * q x) = 1 + chiVal (p x) + chiVal (q x) - chiVal (p x + q x) := by
      intro x
      have h := chiVal_mul_step 0 (p x) (q x)
      simpa [chiVal_zero] using h
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    simp
  rw [hwp, hwq, hwpq, walshSum_eq_weight] at hstep
  have hwt : 4 * weightFn (fun x => p x * q x) = 2 ^ n := by
    have hint : (4 : ℤ) * (weightFn (fun x => p x * q x) : ℤ) = (2 : ℤ) ^ n := by linarith
    exact_mod_cast hint
  refine ⟨hwt, ?_⟩
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

theorem affine_mul_one_wedge {n : ℕ} {p q : Bfn n} (hp : IsAffineFn p) (hq : IsAffineFn q) :
    ∃ (a : Bfn n) (u v : Fin n → F),
      IsAffineFn a ∧ ∀ x, p x * q x = a x + wedgeFn u v x := by
  obtain ⟨cp, up, hpeq⟩ := (isAffineFn_iff_exists p).mp hp
  obtain ⟨cq, uq, hqeq⟩ := (isAffineFn_iff_exists q).mp hq
  refine ⟨fun x => cp * cq + linForm (fun i => cp * uq i + cq * up i) x, up, uq,
    isAffineFn_const_add_linForm _ _, fun x => ?_⟩
  have hlin : linForm (fun i => cp * uq i + cq * up i) x =
      cp * linForm uq x + cq * linForm up x := by
    simp only [linForm, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  dsimp only
  rw [hpeq x, hqeq x, wedgeFn, hlin]
  ring

private theorem four_prod_walsh_alg (a b c d : F) :
    (16 : ℤ) * ((a * b * c * d).val : ℤ) =
      ∑ e : Fin 4 → F,
        (-1 : ℤ) ^ ((e 0).val + (e 1).val + (e 2).val + (e 3).val) *
          chiVal (e 0 * a + e 1 * b + e 2 * c + e 3 * d) := by
  revert a b c d; decide

private theorem three_prod_walsh_alg (a b c : F) :
    (8 : ℤ) * ((a * b * c).val : ℤ) =
      ∑ e : Fin 3 → F,
        (-1 : ℤ) ^ ((e 0).val + (e 1).val + (e 2).val) *
          chiVal (e 0 * a + e 1 * b + e 2 * c) := by
  revert a b c; decide

private theorem factorize_affine_pair {n : ℕ} {p q : Bfn n}
    (hp : IsAffineFn p) (hq : IsAffineFn q) {u v : F} (huv : u ≠ 0 ∨ v ≠ 0) :
    ∃ (m a : Bfn n), IsAffineFn m ∧ IsAffineFn a ∧
      ∀ x, p x * q x = (u * p x + v * q x) * m x + a x := by
  rcases f_zero_or_one u with rfl | rfl <;> rcases f_zero_or_one v with rfl | rfl
  · exfalso; rcases huv with h | h <;> exact h rfl
  · refine ⟨p, fun _ => 0, hp, isAffineFn_const 0, fun x => ?_⟩
    simp [mul_comm]
  · refine ⟨q, fun _ => 0, hq, isAffineFn_const 0, fun x => ?_⟩
    simp
  · refine ⟨p, p, hp, hp, fun x => ?_⟩
    have hp2 := f_mul_self (p x)
    have hpp := f_add_self (p x)
    linear_combination - hp2 - hpp

theorem two_blades_inter_pos {n : ℕ} {pA qA pB qB : Bfn n}
    (hpA : IsAffineFn pA) (hqA : IsAffineFn qA) (hpB : IsAffineFn pB) (hqB : IsAffineFn qB)
    (hind : ∀ cA cB : F, IsAffineFn (fun x => cA * (pA x * qA x) + cB * (pB x * qB x)) →
      cA = 0 ∧ cB = 0) :
    ∃ (dA dB aA aB : Bfn n),
      IsQuadFn dA ∧ IsQuadFn dB ∧ IsAffineFn aA ∧ IsAffineFn aB ∧
      (∀ x, pA x * qA x = dA x + aA x) ∧
      (∀ x, pB x * qB x = dB x + aB x) ∧
      4 * weightFn dA = 2 ^ n ∧ 4 * weightFn dB = 2 ^ n ∧
      0 < weightFn (fun x => dA x * dB x) := by
  have hnotA : ¬ IsAffineFn (fun x => pA x * qA x) := fun h => by
    have := (hind 1 0 (by simpa using h)).1; exact one_ne_zero this
  have hnotB : ¬ IsAffineFn (fun x => pB x * qB x) := fun h => by
    have := (hind 0 1 (by simpa using h)).2; exact one_ne_zero this
  by_cases hpos : 0 < weightFn (fun x => (pA x * qA x) * (pB x * qB x))
  · refine ⟨fun x => pA x * qA x, fun x => pB x * qB x, fun _ => 0, fun _ => 0,
      (isQuadFn_mul_affine hpA hqA).1, (isQuadFn_mul_affine hpB hqB).1,
      isAffineFn_const 0, isAffineFn_const 0,
      fun x => by simp, fun x => by simp,
      (pure_wedge_weight_eq hpA hqA hnotA).1, (pure_wedge_weight_eq hpB hqB hnotB).1, hpos⟩
  · have hwt0 : weightFn (fun x => pA x * qA x * pB x * qB x) = 0 := by
      have heq : (fun x => pA x * qA x * pB x * qB x) =
          (fun x => (pA x * qA x) * (pB x * qB x)) := funext fun x => by ring
      rw [heq]; omega
    have hsum4 : (16 : ℤ) * (weightFn (fun x => pA x * qA x * pB x * qB x) : ℤ) =
        ∑ e : Fin 4 → F,
          (-1 : ℤ) ^ ((e 0).val + (e 1).val + (e 2).val + (e 3).val) *
            walshSum (fun x => e 0 * pA x + e 1 * qA x + e 2 * pB x + e 3 * qB x) := by
      rw [weightFn_eq_sum_val, Nat.cast_sum, Finset.mul_sum]
      simp_rw [four_prod_walsh_alg]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.mul_sum]; rfl
    rw [hwt0, Nat.cast_zero, mul_zero] at hsum4
    have hex_e : ∃ e : Fin 4 → F, e ≠ 0 ∧
        walshSum (fun x => e 0 * pA x + e 1 * qA x + e 2 * pB x + e 3 * qB x) ≠ 0 := by
      by_contra hno
      push Not at hno
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun e : Fin 4 → F =>
          (-1 : ℤ) ^ ((e 0).val + (e 1).val + (e 2).val + (e 3).val) *
            walshSum (fun x => e 0 * pA x + e 1 * qA x + e 2 * pB x + e 3 * qB x))
        (Finset.mem_univ (0 : Fin 4 → F))
      have herase : ∑ e ∈ Finset.univ.erase (0 : Fin 4 → F),
          (-1 : ℤ) ^ ((e 0).val + (e 1).val + (e 2).val + (e 3).val) *
            walshSum (fun x => e 0 * pA x + e 1 * qA x + e 2 * pB x + e 3 * qB x) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        rw [hno e (Finset.ne_of_mem_erase he), mul_zero]
      rw [herase, add_zero] at hsplit
      have hzero_term : walshSum (fun _ : Fin n → F => (0 : F)) = (2 : ℤ) ^ n := by
        unfold walshSum
        simp [chiVal_zero]
      simp only [Pi.zero_apply, ZMod.val_zero, add_zero, pow_zero, zero_mul, one_mul] at hsplit
      rw [hzero_term] at hsplit
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
      linarith
    obtain ⟨e, he_ne, hws_ne⟩ := hex_e
    let comb : Bfn n := fun x => e 0 * pA x + e 1 * qA x + e 2 * pB x + e 3 * qB x
    have hcomb_aff : IsAffineFn comb :=
      isAffineFn_add
        (isAffineFn_add
          (isAffineFn_add ((affSub n).smul_mem (e 0) hpA) ((affSub n).smul_mem (e 1) hqA))
          ((affSub n).smul_mem (e 2) hpB))
        ((affSub n).smul_mem (e 3) hqB)
    have hex_c : ∃ c : F, ∀ x, comb x = c := by
      by_contra hno
      push Not at hno
      exact hws_ne (walshSum_affine_eq_zero hcomb_aff hno)
    obtain ⟨c, hcomb_c⟩ := hex_c
    have heA : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
      by_contra hA0
      push Not at hA0
      have heB : e 2 ≠ 0 ∨ e 3 ≠ 0 := by
        by_contra hB0
        push Not at hB0
        apply he_ne
        ext i; fin_cases i
        · exact hA0.1
        · exact hA0.2
        · exact hB0.1
        · exact hB0.2
      obtain ⟨mB, aB, hmB, haB, hfacB⟩ := factorize_affine_pair hpB hqB heB
      apply hnotB
      have heqB : (fun x => pB x * qB x) = fun x => c * mB x + aB x := funext fun x => by
        have hc := hcomb_c x
        dsimp only [comb] at hc
        rw [hA0.1, hA0.2, zero_mul, zero_mul, add_zero, zero_add] at hc
        rw [hfacB x, hc]
      rw [heqB]
      exact isAffineFn_add ((affSub n).smul_mem c hmB) haB
    have heB : e 2 ≠ 0 ∨ e 3 ≠ 0 := by
      by_contra hB0
      push Not at hB0
      obtain ⟨mA, aA, hmA, haA, hfacA⟩ := factorize_affine_pair hpA hqA heA
      apply hnotA
      have heqA : (fun x => pA x * qA x) = fun x => c * mA x + aA x := funext fun x => by
        have hc := hcomb_c x
        dsimp only [comb] at hc
        rw [hB0.1, hB0.2, zero_mul, zero_mul, add_zero, add_zero] at hc
        rw [hfacA x, hc]
      rw [heqA]
      exact isAffineFn_add ((affSub n).smul_mem c hmA) haA
    obtain ⟨mA, aA, hmA, haA, hfacA⟩ := factorize_affine_pair hpA hqA heA
    obtain ⟨mB, aB', hmB, haB', hfacB⟩ := factorize_affine_pair hpB hqB heB
    let l : Bfn n := fun x => e 0 * pA x + e 1 * qA x
    have hl_aff : IsAffineFn l :=
      isAffineFn_add ((affSub n).smul_mem (e 0) hpA) ((affSub n).smul_mem (e 1) hqA)
    let dA : Bfn n := fun x => l x * mA x
    let dB : Bfn n := fun x => l x * mB x
    let aB : Bfn n := fun x => c * mB x + aB' x
    have haB : IsAffineFn aB := isAffineFn_add ((affSub n).smul_mem c hmB) haB'
    have hwA_eq : ∀ x, pA x * qA x = dA x + aA x := hfacA
    have hwB_eq : ∀ x, pB x * qB x = dB x + aB x := fun x => by
      have hc := hcomb_c x
      dsimp only [comb] at hc
      have hpair : l x + (e 2 * pB x + e 3 * qB x) = c := by
        dsimp only [l]; linear_combination hc
      have hlB : e 2 * pB x + e 3 * qB x = l x + c := f_solve_add _ _ _ hpair
      rw [hfacB x, hlB]
      dsimp only [dB, aB]; ring
    have hind_d : ∀ cA cB : F, IsAffineFn (fun x => cA * dA x + cB * dB x) → cA = 0 ∧ cB = 0 := by
      intro cA cB haff
      apply hind cA cB
      have heq : (fun x => cA * (pA x * qA x) + cB * (pB x * qB x)) =
          fun x => (cA * dA x + cB * dB x) + (cA * aA x + cB * aB x) := funext fun x => by
        rw [hwA_eq x, hwB_eq x]; ring
      rw [heq]
      exact isAffineFn_add haff
        (isAffineFn_add ((affSub n).smul_mem cA haA) ((affSub n).smul_mem cB haB))
    have hnot_dA : ¬ IsAffineFn dA := fun h => one_ne_zero (hind_d 1 0 (by simpa using h)).1
    have hnot_dB : ¬ IsAffineFn dB := fun h => one_ne_zero (hind_d 0 1 (by simpa using h)).2
    have hnot_dAB : ¬ IsAffineFn (fun x => l x * (mA x + mB x)) := fun h => by
      have heq : (fun x => 1 * dA x + 1 * dB x) = fun x => l x * (mA x + mB x) :=
        funext fun x => by dsimp only [dA, dB]; ring
      exact one_ne_zero (hind_d 1 1 (by rw [heq]; exact h)).1
    have hprod_eq : ∀ x, dA x * dB x = l x * mA x * mB x := fun x => by
      dsimp only [dA, dB]
      have hl2 := f_mul_self (l x)
      linear_combination (mA x * mB x) * hl2
    have hsum3 : (8 : ℤ) * (weightFn (fun x => l x * mA x * mB x) : ℤ) =
        ∑ t : Fin 3 → F,
          (-1 : ℤ) ^ ((t 0).val + (t 1).val + (t 2).val) *
            walshSum (fun x => t 0 * l x + t 1 * mA x + t 2 * mB x) := by
      rw [weightFn_eq_sum_val, Nat.cast_sum, Finset.mul_sum]
      simp_rw [three_prod_walsh_alg]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum]; rfl
    have hzero3 : ∀ t : Fin 3 → F, t ≠ 0 →
        walshSum (fun x => t 0 * l x + t 1 * mA x + t 2 * mB x) = 0 := by
      intro t ht_ne
      apply walshSum_affine_eq_zero
        (isAffineFn_add
          (isAffineFn_add ((affSub n).smul_mem (t 0) hl_aff) ((affSub n).smul_mem (t 1) hmA))
          ((affSub n).smul_mem (t 2) hmB))
      intro c'
      by_contra hno
      push Not at hno
      rcases f_zero_or_one (t 1) with ht1 | ht1 <;> rcases f_zero_or_one (t 2) with ht2 | ht2
      · have ht0 : t 0 = 1 := by
          rcases f_zero_or_one (t 0) with ht0 | ht0
          · exfalso; apply ht_ne; ext i; fin_cases i <;> assumption
          · exact ht0
        obtain ⟨x, hx⟩ := (not_const_of_mul_not_affine hl_aff hmA hnot_dA c').1
        apply hx
        have h := hno x
        rw [ht0, ht1, ht2] at h
        simpa using h
      · rcases f_zero_or_one (t 0) with ht0 | ht0
        · obtain ⟨x, hx⟩ := (not_const_of_mul_not_affine hl_aff hmB hnot_dB c').2.1
          apply hx; have h := hno x; rw [ht0, ht1, ht2] at h; simpa using h
        · obtain ⟨x, hx⟩ := (not_const_of_mul_not_affine hl_aff hmB hnot_dB c').2.2
          apply hx; have h := hno x; rw [ht0, ht1, ht2] at h; simpa using h
      · rcases f_zero_or_one (t 0) with ht0 | ht0
        · obtain ⟨x, hx⟩ := (not_const_of_mul_not_affine hl_aff hmA hnot_dA c').2.1
          apply hx; have h := hno x; rw [ht0, ht1, ht2] at h; simpa using h
        · obtain ⟨x, hx⟩ := (not_const_of_mul_not_affine hl_aff hmA hnot_dA c').2.2
          apply hx; have h := hno x; rw [ht0, ht1, ht2] at h; simpa using h
      · rcases f_zero_or_one (t 0) with ht0 | ht0
        · obtain ⟨x, hx⟩ := (not_const_of_mul_not_affine hl_aff (isAffineFn_add hmA hmB) hnot_dAB c').2.1
          apply hx; have h := hno x; rw [ht0, ht1, ht2] at h; simpa using h
        · obtain ⟨x, hx⟩ := (not_const_of_mul_not_affine hl_aff (isAffineFn_add hmA hmB) hnot_dAB c').2.2
          apply hx
          have h := hno x
          rw [ht0, ht1, ht2] at h
          simpa [add_assoc] using h
    have hsplit3 := Finset.add_sum_erase Finset.univ
      (fun t : Fin 3 → F =>
        (-1 : ℤ) ^ ((t 0).val + (t 1).val + (t 2).val) *
          walshSum (fun x => t 0 * l x + t 1 * mA x + t 2 * mB x))
      (Finset.mem_univ (0 : Fin 3 → F))
    have herase3 : ∑ t ∈ Finset.univ.erase (0 : Fin 3 → F),
        (-1 : ℤ) ^ ((t 0).val + (t 1).val + (t 2).val) *
          walshSum (fun x => t 0 * l x + t 1 * mA x + t 2 * mB x) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [hzero3 t (Finset.ne_of_mem_erase ht), mul_zero]
    rw [herase3, add_zero] at hsplit3
    have hzero_term : walshSum (fun _ : Fin n → F => (0 : F)) = (2 : ℤ) ^ n := by
      unfold walshSum; simp [chiVal_zero]
    simp only [Pi.zero_apply, ZMod.val_zero, add_zero, pow_zero, zero_mul, one_mul] at hsplit3
    rw [hzero_term] at hsplit3
    rw [← hsplit3] at hsum3
    have hwt3_pos : 0 < weightFn (fun x => dA x * dB x) := by
      rw [show (fun x => dA x * dB x) = (fun x => l x * mA x * mB x) from funext hprod_eq]
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
      have h8 : (8 : ℤ) * (weightFn (fun x => l x * mA x * mB x) : ℤ) = (2 : ℤ) ^ n := hsum3
      have hposZ : (0 : ℤ) < (weightFn (fun x => l x * mA x * mB x) : ℤ) := by linarith
      exact_mod_cast hposZ
    exact ⟨dA, dB, aA, aB,
      (isQuadFn_mul_affine hl_aff hmA).1, (isQuadFn_mul_affine hl_aff hmB).1,
      haA, haB, hwA_eq, hwB_eq,
      (pure_wedge_weight_eq hl_aff hmA hnot_dA).1,
      (pure_wedge_weight_eq hl_aff hmB hnot_dB).1, hwt3_pos⟩

/-! ### Light-anchor lemmas for birth gates and backwards Walsh wedge bounds -/

private theorem mul_complement_val_alg (d b : F) :
    (d * b).val + (d * (b + 1)).val = d.val := by
  revert d b; decide

theorem half_weight_mul_shift {n : ℕ} (d b : Bfn n) :
    ∃ c : F, 2 * weightFn (fun x => d x * (b x + c)) ≤ weightFn d := by
  have hsum : weightFn (fun x => d x * (b x + 0)) + weightFn (fun x => d x * (b x + 1)) =
      weightFn d := by
    simp_rw [weightFn_eq_sum_val, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simpa using mul_complement_val_alg (d x) (b x)
  by_cases hle : 2 * weightFn (fun x => d x * (b x + 0)) ≤ weightFn d
  · exact ⟨0, hle⟩
  · exact ⟨1, by omega⟩

private theorem add_val_inter_alg (a b : F) :
    (a + b).val + 2 * (a * b).val = a.val + b.val := by
  revert a b; decide

theorem weightFn_add_inter {n : ℕ} (dA dB : Bfn n) :
    weightFn (fun x => dA x + dB x) + 2 * weightFn (fun x => dA x * dB x) =
      weightFn dA + weightFn dB := by
  simp_rw [weightFn_eq_sum_val]
  have hrhs : (∑ x : Fin n → F, (dA x + dB x).val) + 2 * (∑ x : Fin n → F, (dA x * dB x).val) =
      ∑ x : Fin n → F, ((dA x + dB x).val + 2 * (dA x * dB x).val) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hrhs, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => add_val_inter_alg (dA x) (dB x)

private theorem dep_two_vectors_f (lA lB rA rB : F) (hdep : lA * rB + lB * rA = 0) :
    ∃ (dA dB gL gR : F), lA = gL * dA ∧ lB = gL * dB ∧ rA = gR * dA ∧ rB = gR * dB := by
  revert lA lB rA rB hdep; decide

private theorem indep_two_blades_avg_alg (lA lB rA rB dA dB aL aR : F)
    (hind : lA * rB + lB * rA = 1) :
    (∑ c : F × F,
      ((lA * dA + lB * dB) * (rA * dA + rB * dB) +
        (aR + c.2) * (lA * dA + lB * dB) +
        (aL + c.1) * (rA * dA + rB * dB)).val) + 2 * (dA * dB).val =
    2 * dA.val + 2 * dB.val := by
  revert lA lB rA rB dA dB aL aR hind; decide

theorem gate_one_light_anchor {n : ℕ} {d aL aR : Bfn n}
    (hd_wt : 4 * weightFn d = 2 ^ n) (haL : IsAffineFn aL) (haR : IsAffineFn aR)
    (cL cR : F) :
    ∃ (H a rA : Bfn n) (cD : F) (u v : Fin n → F),
      IsAffineFn a ∧ IsAffineFn rA ∧
      8 * weightFn H ≤ 2 ^ n ∧
      (∀ x, H x = d x * rA x) ∧
      (∀ x, (cL * d x + aL x) * (cR * d x + aR x) = H x + cD * d x + a x + wedgeFn u v x) ∧
      (∀ x, d x = 0 → H x = 0) := by
  obtain ⟨aW, u, v, haW, hw_eq⟩ := affine_mul_one_wedge haL haR
  let b : Bfn n := fun x => cL * aR x + cR * aL x + cL * cR
  have hb_aff : IsAffineFn b :=
    isAffineFn_add
      (isAffineFn_add ((affSub n).smul_mem cL haR) ((affSub n).smul_mem cR haL))
      (isAffineFn_const (cL * cR))
  obtain ⟨c, hc_wt⟩ := half_weight_mul_shift d b
  refine ⟨fun x => d x * (b x + c), aW, fun x => b x + c, c, u, v,
    haW, isAffineFn_add hb_aff (isAffineFn_const c), by omega, fun _ => rfl, fun x => ?_,
    fun x hdx => by simp [hdx]⟩
  have hd2 := f_mul_self (d x)
  have hw := hw_eq x
  dsimp only [b]
  linear_combination cL * cR * hd2 + hw - c * f_add_self (d x)

theorem gate_two_light_anchor {n : ℕ} {dA dB aL aR : Bfn n}
    (hdA_wt : 4 * weightFn dA = 2 ^ n) (hdB_wt : 4 * weightFn dB = 2 ^ n)
    (hinter : 0 < weightFn (fun x => dA x * dB x))
    (haL : IsAffineFn aL) (haR : IsAffineFn aR)
    (lA lB rA rB : F) :
    ∃ (H a : Bfn n) (cA cB : F) (u v : Fin n → F),
      IsAffineFn a ∧
      4 * weightFn H < 2 ^ n ∧
      (∀ x, (lA * dA x + lB * dB x + aL x) * (rA * dA x + rB * dB x + aR x) =
        H x + cA * dA x + cB * dB x + a x + wedgeFn u v x) := by
  obtain ⟨aW, u, v, haW, hw_eq⟩ := affine_mul_one_wedge haL haR
  rcases f_zero_or_one (lA * rB + lB * rA) with hdep | hind
  · obtain ⟨pA, pB, gL, gR, hlA, hlB, hrA, hrB⟩ := dep_two_vectors_f lA lB rA rB hdep
    let D : Bfn n := fun x => pA * dA x + pB * dB x
    have hD_wt : 2 * weightFn D < 2 ^ n := by
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      rcases f_zero_or_one pA with rfl | rfl <;> rcases f_zero_or_one pB with rfl | rfl
      · have h0 : weightFn D = 0 := by
          unfold weightFn
          have : (Finset.univ.filter fun x => D x ≠ 0) = ∅ := by
            ext x; simp [D]
          rw [this, Finset.card_empty]
        omega
      · have hD : D = dB := funext fun x => by simp [D]
        rw [hD]; omega
      · have hD : D = dA := funext fun x => by simp [D]
        rw [hD]; omega
      · have hD : D = fun x => dA x + dB x := funext fun x => by simp [D]
        have hadd := weightFn_add_inter dA dB
        rw [hD]; omega
    let b : Bfn n := fun x => gL * aR x + gR * aL x + gL * gR
    obtain ⟨c, hc_wt⟩ := half_weight_mul_shift D b
    refine ⟨fun x => D x * (b x + c), aW, c * pA, c * pB, u, v, haW, by omega, fun x => ?_⟩
    rw [hlA, hlB, hrA, hrB]
    have hD2 := f_mul_self (D x)
    have hw := hw_eq x
    have hDx : gL * pA * dA x + gL * pB * dB x = gL * D x := by dsimp only [D]; ring
    have hRx : gR * pA * dA x + gR * pB * dB x = gR * D x := by dsimp only [D]; ring
    rw [show gL * pA * dA x + gL * pB * dB x + aL x = gL * D x + aL x by rw [hDx],
        show gR * pA * dA x + gR * pB * dB x + aR x = gR * D x + aR x by rw [hRx]]
    dsimp only [b]
    have hcD : c * D x = c * pA * dA x + c * pB * dB x := by dsimp only [D]; ring
    linear_combination gL * gR * hD2 + hw - c * f_add_self (D x) + hcD
  · let Hc : F × F → Bfn n := fun c x =>
      (lA * dA x + lB * dB x) * (rA * dA x + rB * dB x) +
        (aR x + c.2) * (lA * dA x + lB * dB x) +
        (aL x + c.1) * (rA * dA x + rB * dB x)
    have hsum_wt : (∑ c : F × F, weightFn (Hc c)) + 2 * weightFn (fun x => dA x * dB x) =
        2 * weightFn dA + 2 * weightFn dB := by
      simp_rw [weightFn_eq_sum_val]
      rw [Finset.sum_comm]
      have hlhs : (∑ x : Fin n → F, ∑ c : F × F, (Hc c x).val) +
          2 * (∑ x : Fin n → F, (dA x * dB x).val) =
          ∑ x : Fin n → F, ((∑ c : F × F, (Hc c x).val) + 2 * (dA x * dB x).val) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hrhs : 2 * (∑ x : Fin n → F, (dA x).val) + 2 * (∑ x : Fin n → F, (dB x).val) =
          ∑ x : Fin n → F, (2 * (dA x).val + 2 * (dB x).val) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [hlhs, hrhs]
      exact Finset.sum_congr rfl fun x _ =>
        indep_two_blades_avg_alg lA lB rA rB (dA x) (dB x) (aL x) (aR x) hind
    have hex_c : ∃ c : F × F, 4 * weightFn (Hc c) < 2 ^ n := by
      by_contra hno
      push Not at hno
      have hlow : ∑ _c : F × F, (2 ^ n) ≤ ∑ c : F × F, (4 * weightFn (Hc c)) :=
        Finset.sum_le_sum fun c _ => hno c
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
        ← Finset.mul_sum] at hlow
      simp only [smul_eq_mul] at hlow
      omega
    obtain ⟨c, hc_lt⟩ := hex_c
    refine ⟨Hc c, aW, c.2 * lA + c.1 * rA, c.2 * lB + c.1 * rB, u, v, haW, hc_lt, fun x => ?_⟩
    have hw := hw_eq x
    dsimp only [Hc]
    linear_combination hw - (c.2 * lA + c.1 * rA) * f_add_self (dA x) -
      (c.2 * lB + c.1 * rB) * f_add_self (dB x)

theorem gate_one_two_low_joint_light_anchor {n : ℕ} {d : Bfn n}
    (hd_wt : 4 * weightFn d = 2 ^ n) (hd_pos : 0 < weightFn d)
    {aLA aRA aLB aRB : Bfn n}
    (haLA : IsAffineFn aLA) (haRA : IsAffineFn aRA)
    (haLB : IsAffineFn aLB) (haRB : IsAffineFn aRB)
    (cLA cRA cLB cRB : F) :
    ∃ (hA hB aA aB : Bfn n) (cA cB : F) (uA vA uB vB : Fin n → F)
      (E : Finset (Fin n → F)),
      IsAffineFn aA ∧ IsAffineFn aB ∧
      4 * E.card < 2 ^ n ∧
      (∀ x, x ∉ E → hA x = 0 ∧ hB x = 0) ∧
      (∀ x, (cLA * d x + aLA x) * (cRA * d x + aRA x) =
        hA x + cA * d x + aA x + wedgeFn uA vA x) ∧
      (∀ x, (cLB * d x + aLB x) * (cRB * d x + aRB x) =
        hB x + cB * d x + aB x + wedgeFn uB vB x) := by
  obtain ⟨hRawA, aA, _, cDA, uA, vA, haA, _, _, _, hEqA, hZeroA⟩ :=
    gate_one_light_anchor hd_wt haLA haRA cLA cRA
  obtain ⟨hRawB, aB, _, cDB, uB, vB, haB, _, _, _, hEqB, hZeroB⟩ :=
    gate_one_light_anchor hd_wt haLB haRB cLB cRB
  let suppD : Finset (Fin n → F) := Finset.univ.filter (fun x => d x ≠ 0)
  have hSupp_nonempty : suppD.Nonempty := Finset.card_pos.mp hd_pos
  obtain ⟨xStar, hxStar_mem⟩ := hSupp_nonempty
  have hxStar : d xStar = 1 := by
    have hne : d xStar ≠ 0 := (Finset.mem_filter.mp hxStar_mem).2
    rcases f_zero_or_one (d xStar) with h0 | h1
    · exact absurd h0 hne
    · exact h1
  let hA : Bfn n := fun x => hRawA x + hRawA xStar * d x
  let hB : Bfn n := fun x => hRawB x + hRawB xStar * d x
  let E : Finset (Fin n → F) := suppD.erase xStar
  have hE_card : E.card + 1 = weightFn d := Finset.card_erase_add_one hxStar_mem
  refine ⟨hA, hB, aA, aB, cDA + hRawA xStar, cDB + hRawB xStar, uA, vA, uB, vB, E,
    haA, haB, by omega, fun x hxE => ?_, fun x => ?_, fun x => ?_⟩
  · by_cases hxx : x = xStar
    · subst hxx
      simp [hA, hB, hxStar, f_add_self]
    · have hdx0 : d x = 0 := by
        by_contra hne
        exact hxE (Finset.mem_erase.mpr ⟨hxx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)
      simp [hA, hB, hZeroA x hdx0, hZeroB x hdx0, hdx0]
  · rw [hEqA x]
    dsimp only [hA]
    linear_combination - hRawA xStar * f_add_self (d x)
  · rw [hEqB x]
    dsimp only [hB]
    linear_combination - hRawB xStar * f_add_self (d x)

theorem corr_one_gate_step {n : ℕ} (Q h l m : Bfn n) (c : F) :
    ∃ δ : Bfn n, (δ = 0 ∨ δ = l ∨ δ = m ∨ δ = l + m) ∧
      |walshSum (fun x => Q x + (h x + c * (l x * m x)))| ≤
        2 * |walshSum (fun x => Q x + (h x + δ x))| := by
  rcases f_zero_or_one c with rfl | rfl
  · refine ⟨0, Or.inl rfl, ?_⟩
    have heq : (fun x => Q x + (h x + 0 * (l x * m x))) =
        (fun x => Q x + (h x + (0 : Bfn n) x)) := funext fun x => by simp
    rw [heq]
    have hnonneg : 0 ≤ |walshSum (fun x => Q x + (h x + (0 : Bfn n) x))| := abs_nonneg _
    omega
  · let fW : Bfn n := fun x => Q x + (h x + 1 * (l x * m x))
    let fZ : Bfn n := fun x => Q x + (h x + (0 : Bfn n) x)
    let fL : Bfn n := fun x => Q x + (h x + l x)
    let fM : Bfn n := fun x => Q x + (h x + m x)
    let fLM : Bfn n := fun x => Q x + (h x + (l + m) x)
    have hstep : 2 * walshSum fW =
        walshSum fZ + walshSum fL + walshSum fM - walshSum fLM := by
      dsimp only [walshSum, fW, fZ, fL, fM, fLM]
      rw [Finset.mul_sum]
      have hpt : ∀ x : Fin n → F,
          2 * chiVal (Q x + (h x + 1 * (l x * m x))) =
            chiVal (Q x + (h x + (0 : Bfn n) x)) + chiVal (Q x + (h x + l x)) +
              chiVal (Q x + (h x + m x)) - chiVal (Q x + (h x + (l + m) x)) := by
        intro x
        have h1 := chiVal_mul_step (Q x + h x) (l x) (m x)
        simpa [Pi.add_apply, add_assoc] using h1
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have habs := abs_four_step_int (walshSum fW) (walshSum fZ) (walshSum fL)
      (walshSum fM) (walshSum fLM) hstep
    by_cases h1 : |walshSum fL| ≤ |walshSum fZ| ∧ |walshSum fM| ≤ |walshSum fZ| ∧
        |walshSum fLM| ≤ |walshSum fZ|
    · exact ⟨0, Or.inl rfl, by change |walshSum fW| ≤ 2 * |walshSum fZ|; omega⟩
    · by_cases h2 : |walshSum fZ| ≤ |walshSum fL| ∧ |walshSum fM| ≤ |walshSum fL| ∧
          |walshSum fLM| ≤ |walshSum fL|
      · exact ⟨l, Or.inr (Or.inl rfl), by change |walshSum fW| ≤ 2 * |walshSum fL|; omega⟩
      · by_cases h3 : |walshSum fZ| ≤ |walshSum fM| ∧ |walshSum fL| ≤ |walshSum fM| ∧
            |walshSum fLM| ≤ |walshSum fM|
        · exact ⟨m, Or.inr (Or.inr (Or.inl rfl)),
            by change |walshSum fW| ≤ 2 * |walshSum fM|; omega⟩
        · exact ⟨l + m, Or.inr (Or.inr (Or.inr rfl)),
            by change |walshSum fW| ≤ 2 * |walshSum fLM|; omega⟩

theorem mem_span_of_corr_delta {n : ℕ} {B : Submodule F (Bfn n)} {l m δ : Bfn n}
    (hl : l ∈ B) (hm : m ∈ B) (hδ : δ = 0 ∨ δ = l ∨ δ = m ∨ δ = l + m) : δ ∈ B := by
  rcases hδ with rfl | rfl | rfl | rfl
  · exact B.zero_mem
  · exact hl
  · exact hm
  · exact B.add_mem hl hm

theorem walsh_corr_tower {n : ℕ} (B : Submodule F (Bfn n)) (Q : Bfn n) :
    ∀ (r : ℕ) (g l m : Fin r → Bfn n),
      (∀ k : Fin r, g k = fun x => l k x * m k x) →
      (∀ k : Fin r,
        l k ∈ B ⊔ Submodule.span F {f : Bfn n | ∃ j : Fin r, j.val < k.val ∧ f = g j} ∧
        m k ∈ B ⊔ Submodule.span F {f : Bfn n | ∃ j : Fin r, j.val < k.val ∧ f = g j}) →
      ∀ h ∈ B ⊔ Submodule.span F (Set.range g),
        ∃ b ∈ B, |walshSum (fun x => Q x + h x)| ≤ (2 : ℤ) ^ r * |walshSum (fun x => Q x + b x)| := by
  intro r
  induction r with
  | zero =>
    intro g l m _ _ h hh
    have hrange : Set.range g = ∅ := by ext x; simp
    rw [hrange, Submodule.span_empty, sup_bot_eq] at hh
    exact ⟨h, hh, by simp⟩
  | succ r ih =>
    intro g l m hg hlm h hh
    let gInit : Fin r → Bfn n := fun j => g j.castSucc
    let lInit : Fin r → Bfn n := fun j => l j.castSucc
    let mInit : Fin r → Bfn n := fun j => m j.castSucc
    let Bprev : Submodule F (Bfn n) := B ⊔ Submodule.span F (Set.range gInit)
    have hsup_eq : B ⊔ Submodule.span F (Set.range g) =
        Bprev ⊔ Submodule.span F ({g (Fin.last r)} : Set (Bfn n)) := by
      have hrng : Set.range g = Set.range gInit ∪ {g (Fin.last r)} := by
        ext f
        simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, gInit]
        constructor
        · rintro ⟨k, rfl⟩
          by_cases hk : k.val < r
          · exact Or.inl ⟨⟨k.val, hk⟩, congrArg g (Fin.ext rfl)⟩
          · have hkl : k = Fin.last r := Fin.ext (by simp [Fin.val_last]; omega)
            exact Or.inr (congrArg g hkl)
        · rintro (⟨j, rfl⟩ | rfl)
          · exact ⟨j.castSucc, rfl⟩
          · exact ⟨Fin.last r, rfl⟩
      rw [hrng, Submodule.span_union, ← sup_assoc]
    rw [hsup_eq, Submodule.mem_sup] at hh
    obtain ⟨hPrev, hhPrev, hLast, hhLast, rfl⟩ := hh
    rw [Submodule.mem_span_singleton] at hhLast
    obtain ⟨c, rfl⟩ := hhLast
    have hPrev_set : {f : Bfn n | ∃ j : Fin (r + 1), j.val < (Fin.last r).val ∧ f = g j} =
        Set.range gInit := by
      ext f
      simp only [Set.mem_range, gInit, Fin.val_last]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j.val, hj⟩, congrArg g (Fin.ext rfl)⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.castSucc, j.isLt, rfl⟩
    have hlLast : l (Fin.last r) ∈ Bprev := by
      dsimp only [Bprev]
      rw [← hPrev_set]
      exact (hlm (Fin.last r)).1
    have hmLast : m (Fin.last r) ∈ Bprev := by
      dsimp only [Bprev]
      rw [← hPrev_set]
      exact (hlm (Fin.last r)).2
    obtain ⟨δ, hδ_cases, hcorr_step⟩ :=
      corr_one_gate_step Q hPrev (l (Fin.last r)) (m (Fin.last r)) c
    have hδ_mem : δ ∈ Bprev := mem_span_of_corr_delta hlLast hmLast hδ_cases
    have hh'_mem : hPrev + δ ∈ Bprev := Bprev.add_mem hhPrev hδ_mem
    have hgInit : ∀ k : Fin r, gInit k = fun x => lInit k x * mInit k x :=
      fun k => hg k.castSucc
    have hlmInit : ∀ k : Fin r,
        lInit k ∈ B ⊔ Submodule.span F {f : Bfn n | ∃ j : Fin r, j.val < k.val ∧ f = gInit j} ∧
        mInit k ∈ B ⊔ Submodule.span F {f : Bfn n | ∃ j : Fin r, j.val < k.val ∧ f = gInit j} := by
      intro k
      have hset : {f : Bfn n | ∃ j : Fin (r + 1), j.val < k.castSucc.val ∧ f = g j} =
          {f : Bfn n | ∃ j : Fin r, j.val < k.val ∧ f = gInit j} := by
        ext f
        constructor
        · rintro ⟨j, hj, rfl⟩
          rw [Fin.val_castSucc] at hj
          exact ⟨⟨j.val, lt_trans hj k.isLt⟩, hj, congrArg g (Fin.ext rfl)⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j.castSucc, by simpa [Fin.val_castSucc] using hj, rfl⟩
      dsimp only [lInit, mInit]
      rw [← hset]
      exact hlm k.castSucc
    obtain ⟨b, hbB, hih⟩ := ih gInit lInit mInit hgInit hlmInit (hPrev + δ) hh'_mem
    refine ⟨b, hbB, ?_⟩
    have hfun_eq : (fun x => Q x + (hPrev + c • g (Fin.last r)) x) =
        (fun x => Q x + (hPrev x + c * (l (Fin.last r) x * m (Fin.last r) x))) := by
      funext x
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg (Fin.last r)]
    rw [hfun_eq]
    calc |walshSum (fun x => Q x + (hPrev x + c * (l (Fin.last r) x * m (Fin.last r) x)))|
        ≤ 2 * |walshSum (fun x => Q x + (hPrev x + δ x))| := hcorr_step
      _ = 2 * |walshSum (fun x => Q x + (hPrev + δ) x)| := rfl
      _ ≤ 2 * ((2 : ℤ) ^ r * |walshSum (fun x => Q x + b x)|) := by linarith
      _ = (2 : ℤ) ^ (r + 1) * |walshSum (fun x => Q x + b x)| := by rw [pow_succ']; ring

theorem two_wedges_of_corr_eight {n : ℕ} {B : Submodule F (Bfn n)}
    (hBq : B ≤ quadSub n) {Q b : Bfn n} (hQ : IsQuadFn Q) (hbB : b ∈ B)
    (hcorr : (2 : ℤ) ^ n < 8 * |walshSum (fun x => Q x + b x)|) :
    ∃ (a : Bfn n) (uA vA uB vB : Fin n → F),
      IsAffineFn a ∧
      ∀ x, Q x = b x + a x + wedgeFn uA vA x + wedgeFn uB vB x := by
  have hQb_quad : IsQuadFn (fun x => Q x + b x) := isQuadFn_add hQ (hBq hbB)
  have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  have hmul : (2 : ℤ) ^ n * (2 : ℤ) ^ n <
      (8 * |walshSum (fun x => Q x + b x)|) * (8 * |walshSum (fun x => Q x + b x)|) :=
    mul_lt_mul'' hcorr hcorr (le_of_lt hpos) (le_of_lt hpos)
  have habs_sq : |walshSum (fun x => Q x + b x)| * |walshSum (fun x => Q x + b x)| =
      walshSum (fun x => Q x + b x) * walshSum (fun x => Q x + b x) := abs_mul_abs_self _
  have hsq : (2 : ℤ) ^ (2 * n) <
      (2 : ℤ) ^ (2 * 2 + 2) * (walshSum (fun x => Q x + b x) * walshSum (fun x => Q x + b x)) := by
    calc (2 : ℤ) ^ (2 * n) = (2 : ℤ) ^ n * (2 : ℤ) ^ n := by rw [← pow_add, two_mul]
      _ < (8 * |walshSum (fun x => Q x + b x)|) * (8 * |walshSum (fun x => Q x + b x)|) := hmul
      _ = 64 * (|walshSum (fun x => Q x + b x)| * |walshSum (fun x => Q x + b x)|) := by ring
      _ = (2 : ℤ) ^ (2 * 2 + 2) *
            (walshSum (fun x => Q x + b x) * walshSum (fun x => Q x + b x)) := by
          rw [habs_sq]; ring
  obtain ⟨a, u, v, ha, hQb_eq⟩ := quad_wedge_decomp_of_walsh_sq hQb_quad 2 hsq
  refine ⟨a, u 0, v 0, u 1, v 1, ha, fun x => ?_⟩
  have hx := hQb_eq x
  rw [Fin.sum_univ_two] at hx
  linear_combination hx - f_add_self (b x)

theorem walsh_readout_wedges {n : ℕ} {B : Submodule F (Bfn n)}
    (hBq : B ≤ quadSub n) {Q : Bfn n} (hQ : IsQuadFn Q)
    (r : ℕ) (g l m : Fin r → Bfn n)
    (hg : ∀ k : Fin r, g k = fun x => l k x * m k x)
    (hlm : ∀ k : Fin r,
      l k ∈ B ⊔ Submodule.span F {f : Bfn n | ∃ j : Fin r, j.val < k.val ∧ f = g j} ∧
      m k ∈ B ⊔ Submodule.span F {f : Bfn n | ∃ j : Fin r, j.val < k.val ∧ f = g j})
    (hQmem : Q ∈ B ⊔ Submodule.span F (Set.range g)) :
    ∃ (b a : Bfn n) (u v : Fin r → Fin n → F),
      b ∈ B ∧ IsAffineFn a ∧ ∀ x, Q x = b x + a x + ∑ k : Fin r, wedgeFn (u k) (v k) x := by
  obtain ⟨b, hbB, hcorr⟩ := walsh_corr_tower B Q r g l m hg hlm Q hQmem
  have hQQ : walshSum (fun x => Q x + Q x) = (2 : ℤ) ^ n := by
    unfold walshSum
    simp [f_add_self, chiVal_zero]
  rw [hQQ, abs_of_pos (by positivity)] at hcorr
  have hQb_quad : IsQuadFn (fun x => Q x + b x) := isQuadFn_add hQ (hBq hbB)
  have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  have hsq : (2 : ℤ) ^ (2 * n) <
      (2 : ℤ) ^ (2 * r + 2) * (walshSum (fun x => Q x + b x) * walshSum (fun x => Q x + b x)) := by
    have hmul : (2 : ℤ) ^ n * (2 : ℤ) ^ n ≤
        ((2 : ℤ) ^ r * |walshSum (fun x => Q x + b x)|) *
          ((2 : ℤ) ^ r * |walshSum (fun x => Q x + b x)|) :=
      mul_le_mul hcorr hcorr (le_of_lt hpos) (by positivity)
    have habs_sq : |walshSum (fun x => Q x + b x)| * |walshSum (fun x => Q x + b x)| =
        walshSum (fun x => Q x + b x) * walshSum (fun x => Q x + b x) := abs_mul_abs_self _
    have hle : (2 : ℤ) ^ (2 * n) ≤
        (2 : ℤ) ^ (2 * r) * (walshSum (fun x => Q x + b x) * walshSum (fun x => Q x + b x)) := by
      calc (2 : ℤ) ^ (2 * n) = (2 : ℤ) ^ n * (2 : ℤ) ^ n := by rw [← pow_add, two_mul]
        _ ≤ ((2 : ℤ) ^ r * |walshSum (fun x => Q x + b x)|) *
              ((2 : ℤ) ^ r * |walshSum (fun x => Q x + b x)|) := hmul
        _ = (2 : ℤ) ^ (2 * r) *
              (|walshSum (fun x => Q x + b x)| * |walshSum (fun x => Q x + b x)|) := by
              rw [two_mul, pow_add]; ring
        _ = (2 : ℤ) ^ (2 * r) *
              (walshSum (fun x => Q x + b x) * walshSum (fun x => Q x + b x)) := by rw [habs_sq]
    have hws_pos : 0 < walshSum (fun x => Q x + b x) * walshSum (fun x => Q x + b x) := by
      by_contra h0
      push Not at h0
      have hsq_nn := mul_self_nonneg (walshSum (fun x => Q x + b x))
      have hzero : walshSum (fun x => Q x + b x) * walshSum (fun x => Q x + b x) = 0 := by linarith
      rw [hzero, mul_zero] at hle
      have h2n_pos : (0 : ℤ) < (2 : ℤ) ^ (2 * n) := by positivity
      linarith
    have h4 : (2 : ℤ) ^ (2 * r + 2) = 4 * (2 : ℤ) ^ (2 * r) := by rw [pow_add]; ring
    rw [h4]
    have h2r_pos : (0 : ℤ) < (2 : ℤ) ^ (2 * r) := by positivity
    nlinarith
  obtain ⟨a, u, v, ha, hQb_eq⟩ := quad_wedge_decomp_of_walsh_sq hQb_quad r hsq
  refine ⟨b, a, u, v, hbB, ha, fun x => ?_⟩
  have hx := hQb_eq x
  linear_combination hx - f_add_self (b x)

private theorem corr_max_four {n : ℕ} {B : Submodule F (Bfn n)} (Q : Bfn n)
    {w bZ bL bM bLM : Bfn n} (hbZ : bZ ∈ B) (hbL : bL ∈ B) (hbM : bM ∈ B) (hbLM : bLM ∈ B)
    (kZ kL kM kLM : ℤ)
    (hsum : 2 * |walshSum (fun x => Q x + w x)| ≤
      kZ * |walshSum (fun x => Q x + bZ x)| + kL * |walshSum (fun x => Q x + bL x)| +
        kM * |walshSum (fun x => Q x + bM x)| + kLM * |walshSum (fun x => Q x + bLM x)|)
    (hkZ : 0 ≤ kZ) (hkL : 0 ≤ kL) (hkM : 0 ≤ kM) (hkLM : 0 ≤ kLM) :
    ∃ b ∈ B, 2 * |walshSum (fun x => Q x + w x)| ≤
      (kZ + kL + kM + kLM) * |walshSum (fun x => Q x + b x)| := by
  set aZ := |walshSum (fun x => Q x + bZ x)|
  set aL := |walshSum (fun x => Q x + bL x)|
  set aM := |walshSum (fun x => Q x + bM x)|
  set aLM := |walshSum (fun x => Q x + bLM x)|
  by_cases h1 : aL ≤ aZ ∧ aM ≤ aZ ∧ aLM ≤ aZ
  · exact ⟨bZ, hbZ, by nlinarith⟩
  · by_cases h2 : aZ ≤ aL ∧ aM ≤ aL ∧ aLM ≤ aL
    · exact ⟨bL, hbL, by nlinarith⟩
    · by_cases h3 : aZ ≤ aM ∧ aL ≤ aM ∧ aLM ≤ aM
      · exact ⟨bM, hbM, by nlinarith⟩
      · have h4 : aZ ≤ aLM ∧ aL ≤ aLM ∧ aM ≤ aLM := by omega
        exact ⟨bLM, hbLM, by nlinarith⟩

private theorem corr_coupled_two_gate_bound {n : ℕ} {B : Submodule F (Bfn n)}
    (Q : Bfn n) {lA mA pLB pRB : Bfn n}
    (hlA : lA ∈ B) (hmA : mA ∈ B) (hpLB : pLB ∈ B) (hpRB : pRB ∈ B)
    {gL gR : F} (hcoupled : gL ≠ 0 ∨ gR ≠ 0)
    (q : Bfn n) (hq : q ∈ B) (c d : F) :
    let gA : Bfn n := fun x => lA x * mA x
    let gB : Bfn n := fun x => (pLB x + gL * gA x) * (pRB x + gR * gA x)
    ∃ b ∈ B, |walshSum (fun x => Q x + (q x + d * gA x + c * gB x))| ≤
      3 * |walshSum (fun x => Q x + b x)| := by
  intro gA gB
  have h1step : ∀ (q' : Bfn n), q' ∈ B → ∀ d' : F,
      ∃ b ∈ B, |walshSum (fun x => Q x + (q' x + d' * gA x))| ≤
        (if d' = 0 then (1 : ℤ) else 2) * |walshSum (fun x => Q x + b x)| := by
    intro q' hq' d'
    rcases f_zero_or_one d' with rfl | rfl
    · refine ⟨q', hq', ?_⟩
      have heq : (fun x => Q x + (q' x + 0 * gA x)) = (fun x => Q x + q' x) :=
        funext fun x => by simp
      rw [heq]; simp
    · obtain ⟨δ, hδ_cases, hstep⟩ := corr_one_gate_step Q q' lA mA 1
      refine ⟨q' + δ, B.add_mem hq' (mem_span_of_corr_delta hlA hmA hδ_cases), ?_⟩
      simpa [gA] using hstep
  rcases f_zero_or_one c with rfl | rfl
  · obtain ⟨b, hb, hbd⟩ := h1step q hq d
    refine ⟨b, hb, ?_⟩
    have heq : (fun x => Q x + (q x + d * gA x + 0 * gB x)) =
        (fun x => Q x + (q x + d * gA x)) := funext fun x => by simp
    rw [heq]
    have hnn : 0 ≤ |walshSum (fun x => Q x + b x)| := abs_nonneg _
    split_ifs at hbd <;> omega
  · let qZ : Bfn n := q
    let qL : Bfn n := q + pLB
    let qM : Bfn n := q + pRB
    let qLM : Bfn n := q + pLB + pRB
    obtain ⟨bZ, hbZ, hZ⟩ := h1step qZ hq d
    obtain ⟨bL, hbL, hL⟩ := h1step qL (B.add_mem hq hpLB) (d + gL)
    obtain ⟨bM, hbM, hM⟩ := h1step qM (B.add_mem hq hpRB) (d + gR)
    obtain ⟨bLM, hbLM, hLM⟩ := h1step qLM (B.add_mem (B.add_mem hq hpLB) hpRB) (d + gL + gR)
    let fW : Bfn n := fun x => Q x + (q x + d * gA x + 1 * gB x)
    let uZ : Bfn n := fun x => Q x + (qZ x + d * gA x)
    let uL : Bfn n := fun x => Q x + (qL x + (d + gL) * gA x)
    let uM : Bfn n := fun x => Q x + (qM x + (d + gR) * gA x)
    let uLM : Bfn n := fun x => Q x + (qLM x + (d + gL + gR) * gA x)
    have hstep : 2 * walshSum fW =
        walshSum uZ + walshSum uL + walshSum uM - walshSum uLM := by
      dsimp only [walshSum, fW, uZ, uL, uM, uLM, qZ, qL, qM, qLM, gB]
      rw [Finset.mul_sum]
      have hpt : ∀ x : Fin n → F,
          2 * chiVal (Q x + (q x + d * gA x + 1 * ((pLB x + gL * gA x) * (pRB x + gR * gA x)))) =
            chiVal (Q x + (q x + d * gA x)) +
              chiVal (Q x + ((q + pLB) x + (d + gL) * gA x)) +
              chiVal (Q x + ((q + pRB) x + (d + gR) * gA x)) -
              chiVal (Q x + ((q + pLB + pRB) x + (d + gL + gR) * gA x)) := by
        intro x
        have h := chiVal_mul_step (Q x + (q x + d * gA x))
          (pLB x + gL * gA x) (pRB x + gR * gA x)
        have ha1 : Q x + (q x + d * gA x) + (pLB x + gL * gA x) =
            Q x + ((q + pLB) x + (d + gL) * gA x) := by simp only [Pi.add_apply]; ring
        have ha2 : Q x + (q x + d * gA x) + (pRB x + gR * gA x) =
            Q x + ((q + pRB) x + (d + gR) * gA x) := by simp only [Pi.add_apply]; ring
        have ha3 : Q x + (q x + d * gA x) + (pLB x + gL * gA x) + (pRB x + gR * gA x) =
            Q x + ((q + pLB + pRB) x + (d + gL + gR) * gA x) := by simp only [Pi.add_apply]; ring
        have ha0 : Q x + (q x + d * gA x) + (pLB x + gL * gA x) * (pRB x + gR * gA x) =
            Q x + (q x + d * gA x + 1 * ((pLB x + gL * gA x) * (pRB x + gR * gA x))) := by ring
        rw [ha0, ha3, ha1, ha2] at h
        exact h
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have habs := abs_four_step_int (walshSum fW) (walshSum uZ) (walshSum uL)
      (walshSum uM) (walshSum uLM) hstep
    have hsum6 : (if d = 0 then (1 : ℤ) else 2) + (if d + gL = 0 then 1 else 2) +
        (if d + gR = 0 then 1 else 2) + (if d + gL + gR = 0 then 1 else 2) = 6 := by
      rcases f_zero_or_one gL with rfl | rfl <;> rcases f_zero_or_one gR with rfl | rfl
      · exfalso; rcases hcoupled with h | h <;> exact h rfl
      · rcases f_zero_or_one d with rfl | rfl <;> decide
      · rcases f_zero_or_one d with rfl | rfl <;> decide
      · rcases f_zero_or_one d with rfl | rfl <;> decide
    have hk_nn : ∀ x : F, (0 : ℤ) ≤ if x = 0 then 1 else 2 := fun x => by split_ifs <;> omega
    have hcomb : 2 * |walshSum fW| ≤
        (if d = 0 then (1 : ℤ) else 2) * |walshSum (fun x => Q x + bZ x)| +
          (if d + gL = 0 then 1 else 2) * |walshSum (fun x => Q x + bL x)| +
          (if d + gR = 0 then 1 else 2) * |walshSum (fun x => Q x + bM x)| +
          (if d + gL + gR = 0 then 1 else 2) * |walshSum (fun x => Q x + bLM x)| := by
      change |walshSum uZ| ≤ _ at hZ
      change |walshSum uL| ≤ _ at hL
      change |walshSum uM| ≤ _ at hM
      change |walshSum uLM| ≤ _ at hLM
      linarith
    obtain ⟨b, hb, hb6⟩ := corr_max_four Q hbZ hbL hbM hbLM _ _ _ _ hcomb
      (hk_nn d) (hk_nn (d + gL)) (hk_nn (d + gR)) (hk_nn (d + gL + gR))
    rw [hsum6] at hb6
    have hnn : 0 ≤ |walshSum (fun x => Q x + b x)| := abs_nonneg _
    refine ⟨b, hb, ?_⟩
    have hb3 : |walshSum fW| ≤ 3 * |walshSum (fun x => Q x + b x)| := by linarith
    simpa [fW] using hb3

theorem three_gate_coupled_readout_wedges {n : ℕ} {B : Submodule F (Bfn n)}
    (hBq : B ≤ quadSub n) {lA mA pLB pRB pLC pRC Q : Bfn n}
    (hlA : lA ∈ B) (hmA : mA ∈ B) (hpLB : pLB ∈ B) (hpRB : pRB ∈ B)
    (hpLC : pLC ∈ B) (hpRC : pRC ∈ B) (hQ : IsQuadFn Q)
    {gL gR : F} (hcoupled : gL ≠ 0 ∨ gR ≠ 0)
    (eLA eLB eRA eRB aA aB : F) (bZ : Bfn n) (hbZ : bZ ∈ B)
    (hQeq : ∀ x,
      let gA := lA x * mA x
      let gB := (pLB x + gL * gA) * (pRB x + gR * gA)
      let gC := (pLC x + eLA * gA + eLB * gB) * (pRC x + eRA * gA + eRB * gB)
      Q x = bZ x + gC + aB * gB + aA * gA) :
    ∃ (b a : Bfn n) (uA vA uB vB : Fin n → F),
      b ∈ B ∧ IsAffineFn a ∧
      ∀ x, Q x = b x + a x + wedgeFn uA vA x + wedgeFn uB vB x := by
  let gA : Bfn n := fun x => lA x * mA x
  let gB : Bfn n := fun x => (pLB x + gL * gA x) * (pRB x + gR * gA x)
  obtain ⟨b0, hb0, h0⟩ := corr_coupled_two_gate_bound Q hlA hmA hpLB hpRB hcoupled
    bZ hbZ aB aA
  obtain ⟨b1, hb1, h1⟩ := corr_coupled_two_gate_bound Q hlA hmA hpLB hpRB hcoupled
    (bZ + pLC) (B.add_mem hbZ hpLC) (aB + eLB) (aA + eLA)
  obtain ⟨b2, hb2, h2⟩ := corr_coupled_two_gate_bound Q hlA hmA hpLB hpRB hcoupled
    (bZ + pRC) (B.add_mem hbZ hpRC) (aB + eRB) (aA + eRA)
  obtain ⟨b3, hb3, h3⟩ := corr_coupled_two_gate_bound Q hlA hmA hpLB hpRB hcoupled
    (bZ + pLC + pRC) (B.add_mem (B.add_mem hbZ hpLC) hpRC) (aB + eLB + eRB) (aA + eLA + eRA)
  let a0 : Bfn n := fun x => bZ x + aA * gA x + aB * gB x
  let a1 : Bfn n := fun x => (bZ + pLC) x + (aA + eLA) * gA x + (aB + eLB) * gB x
  let a2 : Bfn n := fun x => (bZ + pRC) x + (aA + eRA) * gA x + (aB + eRB) * gB x
  let a3 : Bfn n := fun x => (bZ + pLC + pRC) x + (aA + eLA + eRA) * gA x + (aB + eLB + eRB) * gB x
  have hstep : 2 * walshSum (fun x => Q x + Q x) =
      walshSum (fun x => Q x + a0 x) + walshSum (fun x => Q x + a1 x) +
        walshSum (fun x => Q x + a2 x) - walshSum (fun x => Q x + a3 x) := by
    unfold walshSum
    rw [Finset.mul_sum]
    have hpt : ∀ x : Fin n → F,
        2 * chiVal (Q x + Q x) =
          chiVal (Q x + a0 x) + chiVal (Q x + a1 x) +
            chiVal (Q x + a2 x) - chiVal (Q x + a3 x) := by
      intro x
      have hQx : Q x + Q x =
          Q x + a0 x + (pLC x + eLA * gA x + eLB * gB x) * (pRC x + eRA * gA x + eRB * gB x) := by
        conv_lhs => rhs; rw [hQeq x]
        dsimp only [a0, gA, gB]; ring
      have hm := chiVal_mul_step (Q x + a0 x)
        (pLC x + eLA * gA x + eLB * gB x) (pRC x + eRA * gA x + eRB * gB x)
      rw [← hQx] at hm
      have he1 : Q x + a0 x + (pLC x + eLA * gA x + eLB * gB x) = Q x + a1 x := by
        dsimp only [a0, a1]; simp only [Pi.add_apply]; ring
      have he2 : Q x + a0 x + (pRC x + eRA * gA x + eRB * gB x) = Q x + a2 x := by
        dsimp only [a0, a2]; simp only [Pi.add_apply]; ring
      have he3 : Q x + a0 x + (pLC x + eLA * gA x + eLB * gB x) +
          (pRC x + eRA * gA x + eRB * gB x) = Q x + a3 x := by
        dsimp only [a0, a3]; simp only [Pi.add_apply]; ring
      rw [he3, he1, he2] at hm
      exact hm
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have habs := abs_four_step_int (walshSum (fun x => Q x + Q x))
    (walshSum (fun x => Q x + a0 x)) (walshSum (fun x => Q x + a1 x))
    (walshSum (fun x => Q x + a2 x)) (walshSum (fun x => Q x + a3 x)) hstep
  have hcomb : 2 * |walshSum (fun x => Q x + Q x)| ≤
      3 * |walshSum (fun x => Q x + b0 x)| + 3 * |walshSum (fun x => Q x + b1 x)| +
        3 * |walshSum (fun x => Q x + b2 x)| + 3 * |walshSum (fun x => Q x + b3 x)| := by
    change |walshSum (fun x => Q x + a0 x)| ≤ _ at h0
    change |walshSum (fun x => Q x + a1 x)| ≤ _ at h1
    change |walshSum (fun x => Q x + a2 x)| ≤ _ at h2
    change |walshSum (fun x => Q x + a3 x)| ≤ _ at h3
    linarith
  obtain ⟨b, hbB, hb12⟩ := corr_max_four Q hb0 hb1 hb2 hb3 3 3 3 3 hcomb
    (by omega) (by omega) (by omega) (by omega)
  have hQQ : walshSum (fun x => Q x + Q x) = (2 : ℤ) ^ n := by
    unfold walshSum; simp [f_add_self, chiVal_zero]
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  rw [hQQ, abs_of_pos h2pos] at hb12
  have hlt8 : (2 : ℤ) ^ n < 8 * |walshSum (fun x => Q x + b x)| := by omega
  obtain ⟨a, uA, vA, uB, vB, ha, hQdecomp⟩ := two_wedges_of_corr_eight hBq hQ hbB hlt8
  exact ⟨b, a, uA, vA, uB, vB, hbB, ha, hQdecomp⟩

theorem two_gate_mixed_readout_wedges {n : ℕ} {B : Submodule F (Bfn n)}
    (hBq : B ≤ quadSub n) {hA pLB pRB pLC pRC Q : Bfn n}
    (hhA_wt : 8 * weightFn hA ≤ 2 ^ n)
    (hpLB : pLB ∈ B) (hpRB : pRB ∈ B) (hpLC : pLC ∈ B) (hpRC : pRC ∈ B)
    (hQ : IsQuadFn Q) (gL gR dL dR eL eR mB mA : F) (bZ : Bfn n) (hbZ : bZ ∈ B)
    (hhA_fac : ∃ lA rA : Bfn n, lA ∈ B ∧ rA ∈ B ∧ ∀ x, hA x = lA x * rA x)
    (hQeq : ∀ x,
      let gB := (pLB x + gL * hA x) * (pRB x + gR * hA x)
      let gC := (pLC x + dL * hA x + eL * gB) * (pRC x + dR * hA x + eR * gB)
      Q x = bZ x + gC + mB * gB + mA * hA x) :
    ∃ (b a : Bfn n) (uA vA uB vB : Fin n → F),
      b ∈ B ∧ IsAffineFn a ∧
      ∀ x, Q x = b x + a x + wedgeFn uA vA x + wedgeFn uB vB x := by
  by_cases he0 : eL = 0 ∧ eR = 0
  · let E : Finset (Fin n → F) := Finset.univ.filter (fun x => hA x ≠ 0)
    have hE_wt : 8 * E.card ≤ 2 ^ n := hhA_wt
    let qStar : Bfn n := fun x => Q x + bZ x
    have hqStar : IsQuadFn qStar := isQuadFn_add hQ (hBq hbZ)
    have hagree : ∀ x, x ∉ E → qStar x = pLC x * pRC x + (mB * pLB x) * pRB x := by
      intro x hxE
      have hh0 : hA x = 0 := by
        by_contra hne
        exact hxE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      dsimp only [qStar]
      rw [hQeq x]
      simp only [he0.1, he0.2, hh0, mul_zero, add_zero]
      linear_combination f_add_self (bZ x)
    obtain ⟨cPA, cYA, cPB, cYB, a, uA, vA, uB, vB, ha, hdecomp⟩ :=
      sixteenCellTwoWedgeStep E hE_wt (hBq hpLC) (hBq hpRC)
        (hBq (B.smul_mem mB hpLB)) (hBq hpRB) hqStar hagree
    let b : Bfn n := bZ + cPA • pLC + cYA • pRC + (cPB * mB) • pLB + cYB • pRB
    have hbB : b ∈ B :=
      B.add_mem (B.add_mem (B.add_mem (B.add_mem hbZ (B.smul_mem cPA hpLC))
        (B.smul_mem cYA hpRC)) (B.smul_mem (cPB * mB) hpLB)) (B.smul_mem cYB hpRB)
    refine ⟨b, a, uA, vA, uB, vB, hbB, ha, fun x => ?_⟩
    have hx := hdecomp x
    dsimp only [qStar, b] at hx ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
    linear_combination hx - f_add_self (bZ x)
  · have he_ne : eL ≠ 0 ∨ eR ≠ 0 := by
      by_contra hno; push Not at hno; exact he0 hno
    obtain ⟨lA, rA, hlA, hrA, hhA_eq⟩ := hhA_fac
    let gA : Bfn n := fun x => lA x * rA x
    let gB : Bfn n := fun x => (pLB x + gL * gA x) * (pRB x + gR * gA x)
    have hstep12 : ∀ (q' : Bfn n), q' ∈ B → ∀ (cB cA : F),
        ∃ b ∈ B, |walshSum (fun x => Q x + (q' x + cA * gA x + cB * gB x))| ≤
          (if cB = 0 then (2 : ℤ) else 4) * |walshSum (fun x => Q x + b x)| := by
      intro q' hq' cB cA
      rcases f_zero_or_one cB with rfl | rfl
      · obtain ⟨δ, hδ_cases, hstep⟩ := corr_one_gate_step Q q' lA rA cA
        refine ⟨q' + δ, B.add_mem hq' (mem_span_of_corr_delta hlA hrA hδ_cases), ?_⟩
        have heq : (fun x => Q x + (q' x + cA * gA x + 0 * gB x)) =
            (fun x => Q x + (q' x + cA * (lA x * rA x))) := funext fun x => by simp [gA]
        rw [heq]; simpa using hstep
      · let gVec : Fin 2 → Bfn n := ![gA, gB]
        let lVec : Fin 2 → Bfn n := ![lA, fun x => pLB x + gL * gA x]
        let mVec : Fin 2 → Bfn n := ![rA, fun x => pRB x + gR * gA x]
        have hgV : ∀ k : Fin 2, gVec k = fun x => lVec k x * mVec k x := by
          intro k; fin_cases k <;> rfl
        have hlmV : ∀ k : Fin 2,
            lVec k ∈ B ⊔ Submodule.span F {f : Bfn n | ∃ j : Fin 2, j.val < k.val ∧ f = gVec j} ∧
            mVec k ∈ B ⊔ Submodule.span F {f : Bfn n | ∃ j : Fin 2, j.val < k.val ∧ f = gVec j} := by
          intro k; fin_cases k
          · exact ⟨Submodule.mem_sup_left hlA, Submodule.mem_sup_left hrA⟩
          · have hgA_mem : gA ∈ Submodule.span F
                {f : Bfn n | ∃ j : Fin 2, j.val < (1 : Fin 2).val ∧ f = gVec j} :=
              Submodule.subset_span ⟨0, by decide, rfl⟩
            exact ⟨(B ⊔ _).add_mem (Submodule.mem_sup_left hpLB)
                ((B ⊔ _).smul_mem gL (Submodule.mem_sup_right hgA_mem)),
              (B ⊔ _).add_mem (Submodule.mem_sup_left hpRB)
                ((B ⊔ _).smul_mem gR (Submodule.mem_sup_right hgA_mem))⟩
        have hh_mem : q' + cA • gA + (1 : F) • gB ∈ B ⊔ Submodule.span F (Set.range gVec) := by
          refine (B ⊔ _).add_mem ((B ⊔ _).add_mem (Submodule.mem_sup_left hq') ?_) ?_
          · exact (B ⊔ _).smul_mem cA (Submodule.mem_sup_right (Submodule.subset_span ⟨0, rfl⟩))
          · exact (B ⊔ _).smul_mem 1 (Submodule.mem_sup_right (Submodule.subset_span ⟨1, rfl⟩))
        obtain ⟨b, hb, htw⟩ := walsh_corr_tower B Q 2 gVec lVec mVec hgV hlmV _ hh_mem
        refine ⟨b, hb, ?_⟩
        have heq : (fun x => Q x + (q' x + cA * gA x + 1 * gB x)) =
            (fun x => Q x + (q' + cA • gA + (1 : F) • gB) x) := funext fun x => by
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [heq]
        simpa using htw
    obtain ⟨b0, hb0, h0⟩ := hstep12 bZ hbZ mB mA
    obtain ⟨b1, hb1, h1⟩ := hstep12 (bZ + pLC) (B.add_mem hbZ hpLC) (mB + eL) (mA + dL)
    obtain ⟨b2, hb2, h2⟩ := hstep12 (bZ + pRC) (B.add_mem hbZ hpRC) (mB + eR) (mA + dR)
    obtain ⟨b3, hb3, h3⟩ := hstep12 (bZ + pLC + pRC)
      (B.add_mem (B.add_mem hbZ hpLC) hpRC) (mB + eL + eR) (mA + dL + dR)
    let a0 : Bfn n := fun x => bZ x + mA * gA x + mB * gB x
    let a1 : Bfn n := fun x => (bZ + pLC) x + (mA + dL) * gA x + (mB + eL) * gB x
    let a2 : Bfn n := fun x => (bZ + pRC) x + (mA + dR) * gA x + (mB + eR) * gB x
    let a3 : Bfn n := fun x => (bZ + pLC + pRC) x + (mA + dL + dR) * gA x + (mB + eL + eR) * gB x
    have hstep : 2 * walshSum (fun x => Q x + Q x) =
        walshSum (fun x => Q x + a0 x) + walshSum (fun x => Q x + a1 x) +
          walshSum (fun x => Q x + a2 x) - walshSum (fun x => Q x + a3 x) := by
      unfold walshSum
      rw [Finset.mul_sum]
      have hpt : ∀ x : Fin n → F,
          2 * chiVal (Q x + Q x) =
            chiVal (Q x + a0 x) + chiVal (Q x + a1 x) +
              chiVal (Q x + a2 x) - chiVal (Q x + a3 x) := by
        intro x
        have hQx : Q x + Q x =
            Q x + a0 x + (pLC x + dL * gA x + eL * gB x) * (pRC x + dR * gA x + eR * gB x) := by
          conv_lhs => rhs; rw [hQeq x]
          dsimp only [a0]
          simp only [hhA_eq x]
          dsimp only [gA, gB]; ring
        have hm := chiVal_mul_step (Q x + a0 x)
          (pLC x + dL * gA x + eL * gB x) (pRC x + dR * gA x + eR * gB x)
        rw [← hQx] at hm
        have he1 : Q x + a0 x + (pLC x + dL * gA x + eL * gB x) = Q x + a1 x := by
          dsimp only [a0, a1]; simp only [Pi.add_apply]; ring
        have he2 : Q x + a0 x + (pRC x + dR * gA x + eR * gB x) = Q x + a2 x := by
          dsimp only [a0, a2]; simp only [Pi.add_apply]; ring
        have he3 : Q x + a0 x + (pLC x + dL * gA x + eL * gB x) +
            (pRC x + dR * gA x + eR * gB x) = Q x + a3 x := by
          dsimp only [a0, a3]; simp only [Pi.add_apply]; ring
        rw [he3, he1, he2] at hm
        exact hm
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have habs := abs_four_step_int (walshSum (fun x => Q x + Q x))
      (walshSum (fun x => Q x + a0 x)) (walshSum (fun x => Q x + a1 x))
      (walshSum (fun x => Q x + a2 x)) (walshSum (fun x => Q x + a3 x)) hstep
    have hsum12 : (if mB = 0 then (2 : ℤ) else 4) + (if mB + eL = 0 then 2 else 4) +
        (if mB + eR = 0 then 2 else 4) + (if mB + eL + eR = 0 then 2 else 4) = 12 := by
      rcases f_zero_or_one eL with rfl | rfl <;> rcases f_zero_or_one eR with rfl | rfl
      · exfalso; rcases he_ne with h | h <;> exact h rfl
      · rcases f_zero_or_one mB with rfl | rfl <;> decide
      · rcases f_zero_or_one mB with rfl | rfl <;> decide
      · rcases f_zero_or_one mB with rfl | rfl <;> decide
    have hk_nn : ∀ x : F, (0 : ℤ) ≤ if x = 0 then 2 else 4 := fun x => by split_ifs <;> omega
    have hcomb : 2 * |walshSum (fun x => Q x + Q x)| ≤
        (if mB = 0 then (2 : ℤ) else 4) * |walshSum (fun x => Q x + b0 x)| +
          (if mB + eL = 0 then 2 else 4) * |walshSum (fun x => Q x + b1 x)| +
          (if mB + eR = 0 then 2 else 4) * |walshSum (fun x => Q x + b2 x)| +
          (if mB + eL + eR = 0 then 2 else 4) * |walshSum (fun x => Q x + b3 x)| := by
      change |walshSum (fun x => Q x + a0 x)| ≤ _ at h0
      change |walshSum (fun x => Q x + a1 x)| ≤ _ at h1
      change |walshSum (fun x => Q x + a2 x)| ≤ _ at h2
      change |walshSum (fun x => Q x + a3 x)| ≤ _ at h3
      linarith
    obtain ⟨b, hbB, hb12⟩ := corr_max_four Q hb0 hb1 hb2 hb3 _ _ _ _ hcomb
      (hk_nn mB) (hk_nn (mB + eL)) (hk_nn (mB + eR)) (hk_nn (mB + eL + eR))
    rw [hsum12] at hb12
    have hQQ : walshSum (fun x => Q x + Q x) = (2 : ℤ) ^ n := by
      unfold walshSum; simp [f_add_self, chiVal_zero]
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
    rw [hQQ, abs_of_pos h2pos] at hb12
    have hlt8 : (2 : ℤ) ^ n < 8 * |walshSum (fun x => Q x + b x)| := by omega
    obtain ⟨a, uA, vA, uB, vB, ha, hQdecomp⟩ := two_wedges_of_corr_eight hBq hQ hbB hlt8
    exact ⟨b, a, uA, vA, uB, vB, hbB, ha, hQdecomp⟩

end TruthMines.MultiplicativeComplexity
