import TruthMines.CubicSurfaces.Projective
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Smooth del Pezzo surfaces of degree four in `ℙ⁴`

Every smooth del Pezzo surface `X` of degree `4` over `ℚ` is realized by its
anticanonical embedding `-K_X = O_X(1)` as a smooth complete intersection of two
quadrics `X = V(Q₁, Q₂) ⊂ ℙ⁴`, where `Q₁, Q₂ ∈ ℤ[X₀, X₁, X₂, X₃, X₄]` are homogeneous
quadratic forms whose `2 × 5` Jacobian matrix `(∂_j Q₁(u), ∂_j Q₂(u))` has rank `2` at
every nonzero point `u ∈ ℚ̄⁵` of `V(Q₁, Q₂)`.

This module sets up the `5`-variable projective model, coordinate permutation charts
(`x 4 ≠ 0` and `M₂₃(x) ≠ 0`, shown to cover `X(ℚ)` via Euler's quadratic identity),
the `≤ 25` vertical fiber bound over `(x₀ / x₄, x₁ / x₄)` away from `ℚ`-rational lines,
non-proportionality of hyperplane restrictions `Q₁|_{X_r = 0}` and `Q₂|_{X_r = 0}`, and
the `5`-variable Nullstellensatz lower bound across the `10` Jacobian `2 × 2` minors on
the `v`-adic unit sphere at every place `v` of `ℚ`.
-/

open Real Finset Filter MvPolynomial CubicSurfaces
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge
open scoped Classical
noncomputable section

namespace TruthMines.DelPezzoDegreeFour

abbrev Point5 := Fin 5 → ℤ
abbrev Vec5 (R : Type) := Fin 5 → R
abbrev QuadricForm := MvPolynomial (Fin 5) ℤ
abbrev RatForm5 := MvPolynomial (Fin 5) ℚ
abbrev Perm5 := Equiv.Perm (Fin 5)

/-- Evaluation of an integer polynomial in `5` variables over any commutative ring `R`. -/
def q5Value {R : Type} [CommRing R] (G : QuadricForm) (u : Vec5 R) : R :=
  eval u (MvPolynomial.map (Int.castRingHom R) G)

/-- Affine normalized coordinates `(x₀ / x₄, …, x₃ / x₄, 1)` over a field `R`. -/
def frame5 (x : Point5) (R : Type) [Field R] : Vec5 R :=
  fun i => (x i : R) / (x 4 : R)

/-- First two coordinate indices `(0, 1) : Fin 2 → Fin 5`. -/
def ax5 : Fin 2 → Fin 5 := ![0, 1]

/-- Base plane projection `(x₀ / x₄, x₁ / x₄) ∈ ℚ²`. -/
def proj5 (x : Point5) : Plane :=
  fun i => frame5 x ℚ (ax5 i)

/-- Base plane projection `(x₀ / x₄, x₁ / x₄) ∈ R²` over an arbitrary field `R`. -/
def planeImage5 (x : Point5) (R : Type) [Field R] : Fin 2 → R :=
  fun i => (x (ax5 i) : R) / (x 4 : R)

/-- Partial derivative evaluation `∂_j G(x) ∈ ℤ` at an integer vector `x ∈ ℤ⁵`. -/
def part5 (G : QuadricForm) (j : Fin 5) (x : Point5) : ℤ :=
  eval x (pderiv j G)

/-- The `(j, k)` Jacobian `2 × 2` minor polynomial `∂_j Q₁ ∂_k Q₂ - ∂_k Q₁ ∂_j Q₂`. -/
def jacMinorPoly (Q₁ Q₂ : QuadricForm) (j k : Fin 5) : QuadricForm :=
  pderiv j Q₁ * pderiv k Q₂ - pderiv k Q₁ * pderiv j Q₂

/-- Membership on the complete intersection `V(Q₁, Q₂) ⊂ ℙ⁴`. -/
def OnDP4 (Q₁ Q₂ : QuadricForm) (x : Point5) : Prop :=
  eval x Q₁ = 0 ∧ eval x Q₂ = 0

/-- Anticanonical projective height bound `max_{0 ≤ i ≤ 4} |x_i| ≤ B`. -/
def Small5 (B : ℕ) (x : Point5) : Prop :=
  ∀ i : Fin 5, (x i).natAbs ≤ B

/-- Pairwise distinctness in `ℙ⁴(ℚ)`: no two vectors are rational scalar multiples. -/
def Separated5 (s : Finset Point5) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, (∃ c : ℚ, ∀ i : Fin 5, (x i : ℚ) = c * y i) → x = y

/-- Projective smoothness of `X = V(Q₁, Q₂) ⊂ ℙ⁴` over `ℚ̄`: at every nonzero point of
`V(Q₁, Q₂)(ℚ̄)`, some `2 × 2` minor of the `2 × 5` Jacobian matrix is nonzero. -/
def SmoothPair (Q₁ Q₂ : QuadricForm) : Prop :=
  ∀ u : Vec5 (AlgebraicClosure ℚ),
    q5Value Q₁ u = 0 → q5Value Q₂ u = 0 →
      (∀ j k : Fin 5, q5Value (jacMinorPoly Q₁ Q₂ j k) u = 0) → u = 0

/-- Exclusion of `ℚ`-rational lines on `V(Q₁, Q₂) ⊂ ℙ⁴`: every rational direction `v`
through `x` along which both `Q₁` and `Q₂` vanish identically is radial. -/
def OffLines5 (Q₁ Q₂ : QuadricForm) (x : Point5) : Prop :=
  ∀ v : Vec5 ℚ,
    (∀ t : ℚ, q5Value Q₁ (fun i => (x i : ℚ) + t * v i) = 0 ∧
      q5Value Q₂ (fun i => (x i : ℚ) + t * v i) = 0) →
    ∃ c : ℚ, ∀ i : Fin 5, v i = c * x i

/-- Points on the affine coordinate chart `x₄ ≠ 0` with nonvanishing vertical Jacobian
minor `M₂₃(x) ≠ 0`, lying on `V(Q₁, Q₂)` away from `ℚ`-rational lines. -/
structure ChartDP4 (Q₁ Q₂ : QuadricForm) (B : ℕ) (x : Point5) : Prop where
  small : Small5 B x
  last : x 4 ≠ 0
  minor23 : eval x (jacMinorPoly Q₁ Q₂ 2 3) ≠ 0
  surface : OnDP4 Q₁ Q₂ x
  off : OffLines5 Q₁ Q₂ x

/-! ## Homogeneity, Euler quadratic identity, and coordinate permutations -/

lemma q5Value_scale {R : Type} [CommRing R] {G : QuadricForm} {n : ℕ}
    (h : G.IsHomogeneous n) (u : Vec5 R) (t : R) :
    q5Value G (fun i => t * u i) = t ^ n * q5Value G u :=
  scale_eval (h.map _) u t

lemma q5Value_int {R : Type} [CommRing R] (G : QuadricForm) (x : Point5) :
    q5Value G (fun i => (x i : R)) = (eval x G : R) :=
  (map_eval (Int.castRingHom R) x G).symm

lemma cast_scale5 {G : QuadricForm} {n : ℕ} (h : G.IsHomogeneous n)
    (x : Point5) (R : Type) [Field R] :
    q5Value G (frame5 x R) = ((x 4 : R)⁻¹) ^ n * (eval x G : R) := by
  rw [show frame5 x R = fun i => (x 4 : R)⁻¹ * (x i : R)
    from funext fun _ => by rw [frame5, div_eq_mul_inv, mul_comm]]
  rw [q5Value_scale h, q5Value_int]

lemma frame5_last (x : Point5) (R : Type) [Field R] (hx : (x 4 : R) ≠ 0) :
    frame5 x R 4 = 1 :=
  div_self hx

lemma frame5_zero {G : QuadricForm} {n : ℕ} (h : G.IsHomogeneous n)
    {x : Point5} (R : Type) [Field R] (he : eval x G = 0) :
    q5Value G (frame5 x R) = 0 := by
  rw [cast_scale5 h, he, Int.cast_zero, mul_zero]

lemma planeImage5_rat (x : Point5) : planeImage5 x ℚ = proj5 x := rfl

lemma jacMinorPoly_isHomogeneous {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (j k : Fin 5) :
    (jacMinorPoly Q₁ Q₂ j k).IsHomogeneous 2 := by
  have hp1j : (pderiv j Q₁).IsHomogeneous 1 := h₁.pderiv
  have hp1k : (pderiv k Q₁).IsHomogeneous 1 := h₁.pderiv
  have hp2j : (pderiv j Q₂).IsHomogeneous 1 := h₂.pderiv
  have hp2k : (pderiv k Q₂).IsHomogeneous 1 := h₂.pderiv
  exact (hp1j.mul hp2k).sub (hp1k.mul hp2j)

lemma q5Value_jacMinorPoly {R : Type} [CommRing R] (Q₁ Q₂ : QuadricForm)
    (j k : Fin 5) (u : Vec5 R) :
    q5Value (jacMinorPoly Q₁ Q₂ j k) u =
      q5Value (pderiv j Q₁) u * q5Value (pderiv k Q₂) u -
        q5Value (pderiv k Q₁) u * q5Value (pderiv j Q₂) u := by
  simp [jacMinorPoly, q5Value, map_sub, map_mul]

lemma jacMinorPoly_self (Q₁ Q₂ : QuadricForm) (j : Fin 5) :
    jacMinorPoly Q₁ Q₂ j j = 0 := by
  simp [jacMinorPoly]

lemma jacMinorPoly_swap (Q₁ Q₂ : QuadricForm) (j k : Fin 5) :
    jacMinorPoly Q₁ Q₂ k j = -jacMinorPoly Q₁ Q₂ j k := by
  unfold jacMinorPoly
  ring

lemma euler_quadric_val {R : Type} [CommRing R] {Q : QuadricForm}
    (h : Q.IsHomogeneous 2) (u : Vec5 R) :
    ∑ j : Fin 5, u j * q5Value (pderiv j Q) u = 2 * q5Value Q u := by
  have he := congrArg (fun P => q5Value P u) h.sum_X_mul_pderiv
  simpa [q5Value, map_sum, map_mul, map_X, eval_X, map_nsmul, nsmul_eq_mul] using he

/-- Permute the `5` homogeneous coordinates of `ℤ⁵`. -/
def permute5 (e : Perm5) (x : Point5) : Point5 :=
  fun i => x (e.symm i)

lemma permute5_injective (e : Perm5) : Function.Injective (permute5 e) := by
  intro x y h
  ext i
  simpa [permute5] using congrFun h (e i)

lemma eval_rename5 (G : QuadricForm) (e : Perm5) (x : Point5) :
    eval (permute5 e x) (rename e G) = eval x G := by
  rw [eval_rename]
  exact congrArg (fun u => eval u G) (funext fun i => by simp [permute5])

lemma q5Value_rename {R : Type} [CommRing R] (G : QuadricForm) (e : Perm5) (u : Vec5 R) :
    q5Value (rename e G) u = q5Value G (u ∘ e) := by
  rw [q5Value, map_rename, eval_rename, q5Value]

lemma jacMinorPoly_rename (Q₁ Q₂ : QuadricForm) (e : Perm5) (j k : Fin 5) :
    jacMinorPoly (rename e Q₁) (rename e Q₂) (e j) (e k) =
      rename e (jacMinorPoly Q₁ Q₂ j k) := by
  simp [jacMinorPoly, pderiv_rename e.injective, map_sub, map_mul]

lemma OnDP4.perm {Q₁ Q₂ : QuadricForm} {x : Point5}
    (hs : OnDP4 Q₁ Q₂ x) (e : Perm5) :
    OnDP4 (rename e Q₁) (rename e Q₂) (permute5 e x) :=
  ⟨(eval_rename5 Q₁ e x).trans hs.1, (eval_rename5 Q₂ e x).trans hs.2⟩

lemma Small5.perm {B : ℕ} {x : Point5} (hb : Small5 B x) (e : Perm5) :
    Small5 B (permute5 e x) :=
  fun i => hb (e.symm i)

lemma SmoothPair.perm {Q₁ Q₂ : QuadricForm} (hs : SmoothPair Q₁ Q₂) (e : Perm5) :
    SmoothPair (rename e Q₁) (rename e Q₂) := by
  intro u h1 h2 hm
  rw [q5Value_rename] at h1 h2
  have he : u ∘ e = 0 := by
    refine hs (u ∘ e) h1 h2 fun j k => ?_
    have hh := hm (e j) (e k)
    rwa [jacMinorPoly_rename, q5Value_rename] at hh
  ext i
  simpa using congrFun he (e.symm i)

lemma OffLines5.perm {Q₁ Q₂ : QuadricForm} {x : Point5}
    (ho : OffLines5 Q₁ Q₂ x) (e : Perm5) :
    OffLines5 (rename e Q₁) (rename e Q₂) (permute5 e x) := by
  intro v hv
  obtain ⟨c, hc⟩ := ho (v ∘ e) fun t => by
    have ht := hv t
    rw [q5Value_rename, q5Value_rename] at ht
    simpa [Function.comp_def, permute5] using ht
  exact ⟨c, fun i => by simpa [permute5] using hc (e.symm i)⟩

lemma Separated5.perm {s : Finset Point5} (hs : Separated5 s) (e : Perm5) :
    Separated5 (s.image (permute5 e)) := by
  intro u hu v hv ⟨c, hc⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  refine congrArg (permute5 e) (hs x hx y hy ⟨c, fun i => ?_⟩)
  simpa [permute5] using hc (e i)

lemma Separated5.injOn_frame5 {s : Finset Point5} (hs : Separated5 s)
    (h4 : ∀ x ∈ s, x 4 ≠ 0) :
    Set.InjOn (fun x => frame5 x ℚ) s := by
  intro x hx y hy he
  have hx4 : (x 4 : ℚ) ≠ 0 := by exact_mod_cast h4 x hx
  have hy4 : (y 4 : ℚ) ≠ 0 := by exact_mod_cast h4 y hy
  refine hs x hx y hy ⟨(x 4 : ℚ) / (y 4 : ℚ), fun i => ?_⟩
  have hi : frame5 x ℚ i = frame5 y ℚ i := congrFun he i
  simp only [frame5] at hi
  rw [div_eq_div_iff hx4 hy4] at hi
  field_simp
  linarith

/-- Given three pairwise distinct indices `j, k, l ∈ Fin 5`, build a permutation `e`
sending `j ↦ 2`, `k ↦ 3`, and `l ↦ 4`. -/
private lemma exists_perm5_triple {j k l : Fin 5}
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ e : Perm5, e j = 2 ∧ e k = 3 ∧ e l = 4 := by
  let rest : Finset (Fin 5) := ((univ.erase j).erase k).erase l
  have hcard : #rest = 2 := by
    have hj : j ∈ (univ : Finset (Fin 5)) := mem_univ j
    have hk : k ∈ univ.erase j := mem_erase.mpr ⟨hjk.symm, mem_univ k⟩
    have hl : l ∈ (univ.erase j).erase k :=
      mem_erase.mpr ⟨hkl.symm, mem_erase.mpr ⟨hjl.symm, mem_univ l⟩⟩
    rw [card_erase_of_mem hl, card_erase_of_mem hk, card_erase_of_mem hj]
    rfl
  obtain ⟨a, b, hab, hrest⟩ := card_eq_two.mp hcard
  have ha_mem : a ∈ rest := by rw [hrest]; simp
  have hb_mem : b ∈ rest := by rw [hrest]; simp
  have ha_ne : a ≠ l ∧ a ≠ k ∧ a ≠ j := by
    have h1 := mem_erase.mp ha_mem
    have h2 := mem_erase.mp h1.2
    exact ⟨h1.1, h2.1, (mem_erase.mp h2.2).1⟩
  have hb_ne : b ≠ l ∧ b ≠ k ∧ b ≠ j := by
    have h1 := mem_erase.mp hb_mem
    have h2 := mem_erase.mp h1.2
    exact ⟨h1.1, h2.1, (mem_erase.mp h2.2).1⟩
  let g : Fin 5 → Fin 5 := ![a, b, j, k, l]
  have hginj : Function.Injective g := by
    intro r s hrs
    fin_cases r <;> fin_cases s <;> simp [g] at hrs ⊢ <;> tauto
  let e0 : Perm5 := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  refine ⟨e0.symm, ?_, ?_, ?_⟩
  · exact e0.symm_apply_eq.mpr rfl
  · exact e0.symm_apply_eq.mpr rfl
  · exact e0.symm_apply_eq.mpr rfl

/-- Every nonzero integral solution `x ∈ V(Q₁, Q₂)` away from `ℚ`-rational lines lies in
at least one permuted affine chart `x 4 ≠ 0` with `M₂₃(x) ≠ 0`. -/
lemma exists_chartDP4 {Q₁ Q₂ : QuadricForm} {B : ℕ} {x : Point5}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (hs : SmoothPair Q₁ Q₂)
    (hx : x ≠ 0) (hb : Small5 B x) (hon : OnDP4 Q₁ Q₂ x) (ho : OffLines5 Q₁ Q₂ x) :
    ∃ e : Perm5, ChartDP4 (rename e Q₁) (rename e Q₂) B (permute5 e x) := by
  have hminor : ∃ j k : Fin 5, eval x (jacMinorPoly Q₁ Q₂ j k) ≠ 0 := by
    by_contra! hall
    let uK : Vec5 (AlgebraicClosure ℚ) := fun i => (x i : AlgebraicClosure ℚ)
    have hu0 : uK = 0 := hs uK
      (by rw [q5Value_int, hon.1, Int.cast_zero])
      (by rw [q5Value_int, hon.2, Int.cast_zero])
      (fun j k => by rw [q5Value_int, hall j k, Int.cast_zero])
    apply hx
    ext i
    exact Int.cast_injective (α := AlgebraicClosure ℚ) (by simpa [uK] using congrFun hu0 i)
  obtain ⟨j, k, hjk_val⟩ := hminor
  have hjk : j ≠ k := fun he => hjk_val (by rw [he, jacMinorPoly_self, map_zero])
  have hex_l : ∃ l : Fin 5, l ≠ j ∧ l ≠ k ∧ x l ≠ 0 := by
    by_contra! hzero
    have he1 := euler_quadric_val h₁ (fun i => (x i : ℚ))
    have he2 := euler_quadric_val h₂ (fun i => (x i : ℚ))
    rw [q5Value_int, hon.1, Int.cast_zero, mul_zero] at he1
    rw [q5Value_int, hon.2, Int.cast_zero, mul_zero] at he2
    have hsum (Q : QuadricForm)
        (he : ∑ i : Fin 5, (x i : ℚ) * q5Value (pderiv i Q) (fun r => (x r : ℚ)) = 0) :
        (x j : ℚ) * q5Value (pderiv j Q) (fun r => (x r : ℚ)) +
          (x k : ℚ) * q5Value (pderiv k Q) (fun r => (x r : ℚ)) = 0 := by
      rw [← he, ← add_sum_erase _ _ (mem_univ j),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hjk.symm, mem_univ k⟩)]
      have hrest : ∑ i ∈ (univ.erase j).erase k,
          (x i : ℚ) * q5Value (pderiv i Q) (fun r => (x r : ℚ)) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        have hik := (mem_erase.mp hi).1
        have hij := (mem_erase.mp (mem_erase.mp hi).2).1
        rw [hzero i hij hik, Int.cast_zero, zero_mul]
      rw [hrest, add_zero]
    have hs1 := hsum Q₁ he1
    have hs2 := hsum Q₂ he2
    have hm_rat : q5Value (jacMinorPoly Q₁ Q₂ j k) (fun r => (x r : ℚ)) ≠ 0 := by
      rw [q5Value_int]
      exact_mod_cast hjk_val
    rw [q5Value_jacMinorPoly] at hm_rat
    have hxj0 : (x j : ℚ) = 0 := by
      apply mul_right_cancel₀ hm_rat
      linear_combination q5Value (pderiv k Q₂) (fun r => (x r : ℚ)) * hs1 -
        q5Value (pderiv k Q₁) (fun r => (x r : ℚ)) * hs2
    have hxk0 : (x k : ℚ) = 0 := by
      apply mul_right_cancel₀ hm_rat
      linear_combination -q5Value (pderiv j Q₂) (fun r => (x r : ℚ)) * hs1 +
        q5Value (pderiv j Q₁) (fun r => (x r : ℚ)) * hs2
    apply hx
    ext i
    by_cases hij : i = j
    · subst hij; exact_mod_cast hxj0
    · by_cases hik : i = k
      · subst hik; exact_mod_cast hxk0
      · exact hzero i hij hik
  obtain ⟨l, hlj, hlk, hxl⟩ := hex_l
  obtain ⟨e, hej, hek, hel⟩ := exists_perm5_triple hjk hlj.symm hlk.symm
  refine ⟨e, hb.perm e, ?_, ?_, hon.perm e, ho.perm e⟩
  · have hsymm : e.symm 4 = l := e.symm_apply_eq.mpr hel.symm
    simpa [permute5, hsymm] using hxl
  · rw [← hej, ← hek, jacMinorPoly_rename, eval_rename5]
    exact hjk_val

/-! ## Line restrictions in `ℙ⁴` and the `≤ 25` vertical fiber bound -/

def along5 {R : Type} [CommRing R] (u v : Vec5 R) (t : R) : Vec5 R :=
  fun i => u i + t * v i

def restrictLine5 {R : Type} [Field R] (u v : Vec5 R) : QuadricForm →+* Polynomial R :=
  eval₂Hom (Polynomial.C.comp (Int.castRingHom R))
    (fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i))

lemma line5_value {R : Type} [Field R] (G : QuadricForm) (u v : Vec5 R) (t : R) :
    (restrictLine5 u v G).eval t = q5Value G (along5 u v t) := by
  unfold q5Value
  induction G using MvPolynomial.induction_on with
  | C a => simp [restrictLine5]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp]
    simp only [restrictLine5, eval₂Hom_X', Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, map_mul, map_X, eval_X, along5]

lemma line5_degree {R : Type} [Field R] (G : QuadricForm) (u v : Vec5 R) :
    (restrictLine5 u v G).natDegree ≤ G.totalDegree := by
  let g (i : Fin 5) := Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)
  have hg (i : Fin 5) : (g i).natDegree ≤ 1 := by
    refine Polynomial.natDegree_add_le_of_degree_le (by simp) ?_
    exact Polynomial.natDegree_mul_le.trans (by simp)
  conv_lhs => rw [G.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [restrictLine5, eval₂Hom_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [RingHom.comp_apply, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le m.support (fun i => g i ^ m i)).trans ?_
  refine le_trans (b := ∑ i ∈ m.support, m i) ?_ (le_totalDegree hm)
  refine sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hg i)

lemma nonzero_line5 {Q₁ Q₂ : QuadricForm} (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    {x : Point5} (hw : x 4 ≠ 0) (ho : OffLines5 Q₁ Q₂ x)
    {v : Vec5 ℚ} (hv : v 4 = 0) (hn : v ≠ 0) :
    restrictLine5 (frame5 x ℚ) v Q₁ ≠ 0 ∨ restrictLine5 (frame5 x ℚ) v Q₂ ≠ 0 := by
  by_contra! hboth
  have hx : (x 4 : ℚ) ≠ 0 := by exact_mod_cast hw
  obtain ⟨c, hc⟩ := ho v fun t => by
    have hut1 : q5Value Q₁ (along5 (frame5 x ℚ) v (t / x 4)) = 0 := by
      rw [← line5_value, hboth.1, Polynomial.eval_zero]
    have hut2 : q5Value Q₂ (along5 (frame5 x ℚ) v (t / x 4)) = 0 := by
      rw [← line5_value, hboth.2, Polynomial.eval_zero]
    have hvec : (fun i => (x i : ℚ) + t * v i) =
        fun i => (x 4 : ℚ) * along5 (frame5 x ℚ) v (t / x 4) i := by
      ext i
      simp only [along5, frame5]
      field_simp
    rw [hvec, q5Value_scale h₁, q5Value_scale h₂, hut1, hut2]
    simp
  have hc' := (mul_eq_zero.mp ((hc 4).symm.trans hv)).resolve_right hx
  exact hn (funext fun i => by rw [hc, hc', zero_mul]; rfl)

lemma isUnit_curve_of_totalDegree_zero {p : Curve} (hp : p ≠ 0) (hd : p.totalDegree = 0) :
    IsUnit p := by
  have he := totalDegree_eq_zero_iff_eq_C.mp hd
  have hz : coeff 0 p ≠ 0 := fun h0 =>
    hp (he.trans (by change C (coeff 0 p) = 0; rw [h0, map_zero]))
  exact he ▸ (isUnit_iff_ne_zero.mpr hz).map C

lemma prime_of_totalDegree_one {p : Curve} (hd : p.totalDegree = 1) : Prime p := by
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, totalDegree_zero] at hd
    omega
  refine UniqueFactorizationMonoid.irreducible_iff_prime.mp ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    have hmul := totalDegree_mul_of_isDomain (Units.ne_zero u) (Units.ne_zero u⁻¹)
    rw [Units.mul_inv, totalDegree_one] at hmul
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hp0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hp0 (by rw [hab, h, mul_zero])
    have hsum : a.totalDegree + b.totalDegree = 1 := by
      rw [← totalDegree_mul_of_isDomain ha0 hb0, ← hab, hd]
    rcases ( show a.totalDegree = 0 ∨ b.totalDegree = 0 by omega ) with ha | hb
    · exact Or.inl (isUnit_curve_of_totalDegree_zero ha0 ha)
    · exact Or.inr (isUnit_curve_of_totalDegree_zero hb0 hb)

/-- Specialization of a `5`-variable integer polynomial to the vertical fiber over
`b = (b₀, b₁) ∈ ℚ²` (`X₀ = b₀, X₁ = b₁, X₂ = U, X₃ = V, X₄ = 1`). -/
def verticalSlice (b : Plane) (G : QuadricForm) : Curve :=
  eval₂Hom (C.comp (Int.castRingHom ℚ)) ![C (b 0), C (b 1), X 0, X 1, 1] G

lemma verticalSlice_eval (b : Plane) (G : QuadricForm) (c : Plane) :
    eval c (verticalSlice b G) = q5Value G ![b 0, b 1, c 0, c 1, 1] := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [verticalSlice, q5Value]
  | add p q hp hq =>
    simp only [verticalSlice, q5Value, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [verticalSlice, q5Value, map_mul, eval₂Hom_X', map_X, eval_X] at hp ⊢
    rw [hp]
    fin_cases i <;> simp

lemma verticalSlice_totalDegree (b : Plane) {G : QuadricForm} {n : ℕ}
    (h : G.IsHomogeneous n) :
    (verticalSlice b G).totalDegree ≤ n := by
  let ψ : Fin 5 → Curve := ![C (b 0), C (b 1), X 0, X 1, 1]
  have hψ (i : Fin 5) : (ψ i).totalDegree ≤ 1 := by
    fin_cases i <;> simp [ψ]
  unfold verticalSlice
  conv_lhs => rw [G.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [eval₂Hom_monomial, RingHom.comp_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have hdeg : ∑ i ∈ m.support, m i = n := by
    simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using
      (h.degree_eq_sum_deg_support hm).symm
  rw [Finsupp.prod]
  refine (totalDegree_finsetProd m.support _).trans ?_
  refine le_trans (sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_) hdeg.le
  simpa using Nat.mul_le_mul_left (m i) (hψ i)

lemma pderiv_verticalSlice_eval (b : Plane) (G : QuadricForm) (c : Plane) (r : Fin 2) :
    eval c (pderiv r (verticalSlice b G)) =
      q5Value (pderiv (if r = 0 then 2 else 3) G) ![b 0, b 1, c 0, c 1, 1] := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [verticalSlice, q5Value]
  | add p q hp hq =>
    simp only [verticalSlice, q5Value, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    have hmul_l : verticalSlice b (p * X i) =
        verticalSlice b p * (![C (b 0), C (b 1), X 0, X 1, 1] i) := by
      simp [verticalSlice]
    rw [hmul_l, pderiv_mul, map_add, map_mul, map_mul, hp, verticalSlice_eval, pderiv_mul]
    simp only [q5Value, map_add, map_mul]
    fin_cases i <;> fin_cases r <;> simp [pderiv_X]

lemma mvPoly_coeff_add {σ R : Type} [CommSemiring R] (a b : MvPolynomial σ R) (m : σ →₀ ℕ) :
    AddMonoidAlgebra.coeff (a + b) m =
      AddMonoidAlgebra.coeff a m + AddMonoidAlgebra.coeff b m := by
  simp

lemma mvPoly_coeff_sum {σ R ι : Type} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (m : σ →₀ ℕ) :
    AddMonoidAlgebra.coeff (∑ x ∈ s, f x) m =
      ∑ x ∈ s, AddMonoidAlgebra.coeff (f x) m := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    exact mvPoly_coeff_add (f a) (∑ x ∈ s, f x) m

/-- Every polynomial `p ∈ ℚ[U, V]` of total degree `≤ 1` has the affine linear form
`p = C α₀ + C α₁ * X 0 + C α₂ * X 1`. -/
lemma eq_linear_of_totalDegree_le_one {p : Curve} (hd : p.totalDegree ≤ 1) :
    p = C (AddMonoidAlgebra.coeff p 0) +
      C (AddMonoidAlgebra.coeff p (Finsupp.single 0 1)) * X 0 +
      C (AddMonoidAlgebra.coeff p (Finsupp.single 1 1)) * X 1 := by
  ext m
  rw [mvPoly_coeff_add, mvPoly_coeff_add, coeff_C, C_mul_X_eq_monomial, C_mul_X_eq_monomial,
    coeff_monomial, coeff_monomial]
  have hsupp : m 0 + m 1 ≤ 1 →
      m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 := by
    intro hm
    by_cases h0 : m 0 = 0
    · by_cases h1 : m 1 = 0
      · left; ext i; fin_cases i <;> assumption
      · right; right; ext i; fin_cases i <;> simp [h0]; omega
    · right; left; ext i; fin_cases i <;> simp <;> omega
  have h01_ne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h; simpa using congrArg (fun f => f 0) h
  have h02_ne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h; simpa using congrArg (fun f => f 1) h
  have h12_ne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
    intro h; simpa using congrArg (fun f => f 0) h
  by_cases hm : m 0 + m 1 ≤ 1
  · rcases hsupp hm with rfl | rfl | rfl
    · simp [h01_ne.symm, h02_ne.symm]
    · simp [h01_ne, h12_ne.symm]
    · simp [h02_ne, h12_ne]
  · have hnot : m ∉ p.support := by
      intro hs
      have hle := (le_totalDegree hs).trans hd
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
      exact hm hle
    have hp0 : AddMonoidAlgebra.coeff p m = 0 := notMem_support_iff.mp hnot
    have hm0 : 0 ≠ m := fun h => hm (by simp [← h])
    have hms0 : Finsupp.single 0 1 ≠ m := fun h => hm (by simp [← h])
    have hms1 : Finsupp.single 1 1 ≠ m := fun h => hm (by simp [← h])
    simp [hp0, hm0, hms0, hms1]

private lemma vertical_line_card {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    (b : Plane) {p : Curve} (hp1 : p.totalDegree = 1)
    {s : Finset Point5} (hinj : Set.InjOn (fun x => frame5 x ℚ) s)
    (hs : ∀ x ∈ s, x 4 ≠ 0 ∧ proj5 x = b ∧ OnDP4 Q₁ Q₂ x ∧ OffLines5 Q₁ Q₂ x ∧
      eval ![frame5 x ℚ 2, frame5 x ℚ 3] p = 0) :
    #s ≤ 2 := by
  by_cases hse : s = ∅
  · simp [hse]
  obtain ⟨x0, hx0⟩ := nonempty_iff_ne_empty.mpr hse
  obtain ⟨hw0, hb0, hon0, ho0, hp0⟩ := hs x0 hx0
  have hlin := eq_linear_of_totalDegree_le_one hp1.le
  let α₁ := AddMonoidAlgebra.coeff p (Finsupp.single 0 1)
  let α₂ := AddMonoidAlgebra.coeff p (Finsupp.single 1 1)
  have hα_ne : α₁ ≠ 0 ∨ α₂ ≠ 0 := by
    by_contra! hh
    have hp_const : p = C (AddMonoidAlgebra.coeff p 0) := by
      conv_lhs => rw [hlin]
      change C (AddMonoidAlgebra.coeff p 0) + C α₁ * X 0 + C α₂ * X 1 =
        C (AddMonoidAlgebra.coeff p 0)
      rw [hh.1, hh.2]
      simp
    rw [hp_const, totalDegree_C] at hp1
    omega
  let v : Vec5 ℚ := ![0, 0, -α₂, α₁, 0]
  have hv_ne : v ≠ 0 := by
    intro hv0
    rcases hα_ne with h1 | h2
    · exact h1 (congrFun hv0 3)
    · exact h2 (neg_eq_zero.mp (congrFun hv0 2))
  have hv4 : v 4 = 0 := rfl
  have hline_ne := nonzero_line5 h₁ h₂ hw0 ho0 hv4 hv_ne
  let tOf (x : Point5) : ℚ :=
    if α₁ ≠ 0 then (frame5 x ℚ 3 - frame5 x0 ℚ 3) / α₁
    else -(frame5 x ℚ 2 - frame5 x0 ℚ 2) / α₂
  have htOf (x : Point5) (hx : x ∈ s) :
      frame5 x ℚ = along5 (frame5 x0 ℚ) v (tOf x) := by
    obtain ⟨hw, hbx, _, _, hpx⟩ := hs x hx
    have hrel : α₁ * (frame5 x ℚ 2 - frame5 x0 ℚ 2) +
        α₂ * (frame5 x ℚ 3 - frame5 x0 ℚ 3) = 0 := by
      have e1 : eval ![frame5 x ℚ 2, frame5 x ℚ 3] p =
          AddMonoidAlgebra.coeff p 0 + α₁ * frame5 x ℚ 2 + α₂ * frame5 x ℚ 3 := by
        conv_lhs => rw [hlin]
        simp [α₁, α₂]
      have e0 : eval ![frame5 x0 ℚ 2, frame5 x0 ℚ 3] p =
          AddMonoidAlgebra.coeff p 0 + α₁ * frame5 x0 ℚ 2 + α₂ * frame5 x0 ℚ 3 := by
        conv_lhs => rw [hlin]
        simp [α₁, α₂]
      rw [hpx] at e1
      rw [hp0] at e0
      linear_combination -e1 + e0
    ext i
    fin_cases i
    · have : proj5 x 0 = proj5 x0 0 := by rw [hbx, hb0]
      simpa [along5, v, proj5, ax5] using this
    · have : proj5 x 1 = proj5 x0 1 := by rw [hbx, hb0]
      simpa [along5, v, proj5, ax5] using this
    · dsimp [along5, v, tOf]
      by_cases h1 : α₁ ≠ 0
      · simp only [h1, not_false_eq_true, ite_true]
        field_simp [h1]
        linear_combination hrel
      · simp only [h1, ite_false]
        have h2 : α₂ ≠ 0 := hα_ne.resolve_left h1
        field_simp [h2]
        ring
    · dsimp [along5, v, tOf]
      by_cases h1 : α₁ ≠ 0
      · simp only [h1, not_false_eq_true, ite_true]
        field_simp [h1]
        ring
      · simp only [h1, ite_false]
        have h2 : α₂ ≠ 0 := hα_ne.resolve_left h1
        field_simp [h2]
        linear_combination hrel
    · have h4x := frame5_last x ℚ (by exact_mod_cast hw)
      have h40 := frame5_last x0 ℚ (by exact_mod_cast hw0)
      simp [along5, v, h4x, h40]
  have hit : Set.InjOn tOf s := by
    intro x hx y hy he
    apply hinj hx hy
    dsimp only
    rw [htOf x hx, htOf y hy, he]
  rw [← card_image_of_injOn hit]
  rcases hline_ne with hP1 | hP2
  · have hdeg : (restrictLine5 (frame5 x0 ℚ) v Q₁).natDegree ≤ 2 :=
      (line5_degree Q₁ _ _).trans h₁.totalDegree_le
    refine (Polynomial.card_le_degree_of_subset_roots fun r hr => ?_).trans hdeg
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    rw [Polynomial.mem_roots hP1, Polynomial.IsRoot, line5_value, ← htOf x hx]
    exact frame5_zero h₁ ℚ (hs x hx).2.2.1.1
  · have hdeg : (restrictLine5 (frame5 x0 ℚ) v Q₂).natDegree ≤ 2 :=
      (line5_degree Q₂ _ _).trans h₂.totalDegree_le
    refine (Polynomial.card_le_degree_of_subset_roots fun r hr => ?_).trans hdeg
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    rw [Polynomial.mem_roots hP2, Polynomial.IsRoot, line5_value, ← htOf x hx]
    exact frame5_zero h₂ ℚ (hs x hx).2.2.1.2

lemma fiber_dp4_card {Q₁ Q₂ : QuadricForm} {B : ℕ}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    (b : Plane) {s : Finset Point5} (hinj : Set.InjOn (fun x => frame5 x ℚ) s)
    (hs : ∀ x ∈ s, ChartDP4 Q₁ Q₂ B x ∧ proj5 x = b) :
    #s ≤ 25 := by
  by_cases hse : s = ∅
  · simp [hse]
  obtain ⟨x0, hx0⟩ := nonempty_iff_ne_empty.mpr hse
  obtain ⟨hcx0, hb0⟩ := hs x0 hx0
  let q₁ := verticalSlice b Q₁
  let q₂ := verticalSlice b Q₂
  have hd1 : q₁.totalDegree ≤ 2 := verticalSlice_totalDegree b h₁
  have hd2 : q₂.totalDegree ≤ 2 := verticalSlice_totalDegree b h₂
  let c0 : Plane := ![frame5 x0 ℚ 2, frame5 x0 ℚ 3]
  have hfr0 : ![b 0, b 1, c0 0, c0 1, 1] = frame5 x0 ℚ := by
    ext i
    fin_cases i
    · simpa [proj5, ax5] using (congrFun hb0 0).symm
    · simpa [proj5, ax5] using (congrFun hb0 1).symm
    · rfl
    · rfl
    · exact (frame5_last x0 ℚ (by exact_mod_cast hcx0.last)).symm
  have hjac0 : eval c0 (pderiv 0 q₁) * eval c0 (pderiv 1 q₂) -
      eval c0 (pderiv 1 q₁) * eval c0 (pderiv 0 q₂) ≠ 0 := by
    simp only [q₁, q₂, pderiv_verticalSlice_eval, ite_true,
      show ¬ ((1 : Fin 2) = 0) by decide, ite_false, hfr0]
    rw [← q5Value_jacMinorPoly, cast_scale5 (jacMinorPoly_isHomogeneous h₁ h₂ 2 3)]
    have hx04 : (x0 4 : ℚ) ≠ 0 := by exact_mod_cast hcx0.last
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hx04)) (by exact_mod_cast hcx0.minor23)
  have hq1_ne : q₁ ≠ 0 := by
    intro hz
    simp [hz] at hjac0
  have hq2_ne : q₂ ≠ 0 := by
    intro hz
    simp [hz] at hjac0
  have hnot_prop (μ : ℚ) : q₂ ≠ C μ * q₁ := by
    intro hprop
    apply hjac0
    simp [hprop, Derivation.leibniz, smul_eq_mul, map_mul]
    ring
  have hpts_zero (x : Point5) (hx : x ∈ s) :
      eval ![frame5 x ℚ 2, frame5 x ℚ 3] q₁ = 0 ∧
        eval ![frame5 x ℚ 2, frame5 x ℚ 3] q₂ = 0 := by
    obtain ⟨hcx, hbx⟩ := hs x hx
    have hfrx : ![b 0, b 1, frame5 x ℚ 2, frame5 x ℚ 3, 1] = frame5 x ℚ := by
      ext i
      fin_cases i
      · simpa [proj5, ax5] using (congrFun hbx 0).symm
      · simpa [proj5, ax5] using (congrFun hbx 1).symm
      · rfl
      · rfl
      · exact (frame5_last x ℚ (by exact_mod_cast hcx.last)).symm
    dsimp [q₁, q₂]
    simp only [verticalSlice_eval, Matrix.cons_val_zero, Matrix.cons_val_one, hfrx]
    exact ⟨frame5_zero h₁ ℚ hcx.surface.1, frame5_zero h₂ ℚ hcx.surface.2⟩
  by_cases hq1_irr : Irreducible q₁
  · have hp1 : Prime q₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq1_irr
    have hdeg1_ge : 1 ≤ q₁.totalDegree := pos_degree hp1
    rcases (show q₁.totalDegree = 1 ∨ q₁.totalDegree = 2 by omega) with hdeg1 | hdeg1
    · refine (vertical_line_card h₁ h₂ b hdeg1 hinj fun x hx => ?_).trans (by decide)
      obtain ⟨hcx, hbx⟩ := hs x hx
      exact ⟨hcx.last, hbx, hcx.surface, hcx.off, (hpts_zero x hx).1⟩
    · have hndvd : ¬ q₁ ∣ q₂ := by
        rintro ⟨f, hf⟩
        have hf0 : f ≠ 0 := fun h0 => hq2_ne (by rw [hf, h0, mul_zero])
        have hdf : f.totalDegree = 0 := by
          have hm := totalDegree_mul_of_isDomain hq1_ne hf0
          rw [← hf, hdeg1] at hm
          omega
        have hfC := totalDegree_eq_zero_iff_eq_C.mp hdf
        exact hnot_prop (coeff 0 f) (by
          rw [hf, mul_comm]
          exact congrArg (· * q₁) hfC)
      let π23 (x : Point5) : Plane := ![frame5 x ℚ 2, frame5 x ℚ 3]
      have hinj23 : Set.InjOn π23 s := by
        intro x hx y hy he
        apply hinj hx hy
        ext i
        fin_cases i
        · have : proj5 x 0 = proj5 y 0 := (congrFun (hs x hx).2 0).trans
            (congrFun (hs y hy).2 0).symm
          simpa [proj5, ax5] using this
        · have : proj5 x 1 = proj5 y 1 := (congrFun (hs x hx).2 1).trans
            (congrFun (hs y hy).2 1).symm
          simpa [proj5, ax5] using this
        · exact congrFun he 0
        · exact congrFun he 1
        · change frame5 x ℚ 4 = frame5 y ℚ 4
          rw [frame5_last x ℚ (by exact_mod_cast (hs x hx).1.last),
            frame5_last y ℚ (by exact_mod_cast (hs y hy).1.last)]
      rw [← card_image_of_injOn hinj23]
      exact plane_bezout hp1 hndvd hd1 hd2 _ fun z hz => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        exact hpts_zero x hx
  · have hq1_nunit : ¬ IsUnit q₁ := by
      rintro ⟨u, hu⟩
      have hmul := totalDegree_mul_of_isDomain (Units.ne_zero u) (Units.ne_zero u⁻¹)
      rw [Units.mul_inv, totalDegree_one] at hmul
      have hu0 : (u : Curve).totalDegree = 0 := by omega
      have huC := totalDegree_eq_zero_iff_eq_C.mp hu0
      have hval := (hpts_zero x0 hx0).1
      rw [← hu, huC, eval_C] at hval
      exact Units.ne_zero u (by rw [huC, hval, map_zero])
    rw [irreducible_iff] at hq1_irr
    push Not at hq1_irr
    obtain ⟨f, g, hfg, hfu, hgu⟩ := hq1_irr hq1_nunit
    have hf0 : f ≠ 0 := fun h0 => hq1_ne (by rw [hfg, h0, zero_mul])
    have hg0 : g ≠ 0 := fun h0 => hq1_ne (by rw [hfg, h0, mul_zero])
    have hdf_pos : 1 ≤ f.totalDegree := by
      by_contra! h0
      exact hfu (isUnit_curve_of_totalDegree_zero hf0 (by omega))
    have hdg_pos : 1 ≤ g.totalDegree := by
      by_contra! h0
      exact hgu (isUnit_curve_of_totalDegree_zero hg0 (by omega))
    have hsum_fg : f.totalDegree + g.totalDegree ≤ 2 := by
      rw [← totalDegree_mul_of_isDomain hf0 hg0, ← hfg]
      exact hd1
    have hdf1 : f.totalDegree = 1 := by omega
    have hdg1 : g.totalDegree = 1 := by omega
    let sf := s.filter fun x => eval ![frame5 x ℚ 2, frame5 x ℚ 3] f = 0
    let sg := s.filter fun x => eval ![frame5 x ℚ 2, frame5 x ℚ 3] g = 0
    have hsub : s ⊆ sf ∪ sg := by
      intro x hx
      have hprod := (hpts_zero x hx).1
      rw [hfg, map_mul] at hprod
      rcases mul_eq_zero.mp hprod with hzf | hzg
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, hzf⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, hzg⟩)
    have hbf : #sf ≤ 2 := vertical_line_card h₁ h₂ b hdf1
      (hinj.mono (filter_subset _ _)) fun x hx => by
        obtain ⟨hxs, hfx⟩ := mem_filter.mp hx
        obtain ⟨hcx, hbx⟩ := hs x hxs
        exact ⟨hcx.last, hbx, hcx.surface, hcx.off, hfx⟩
    have hbg : #sg ≤ 2 := vertical_line_card h₁ h₂ b hdg1
      (hinj.mono (filter_subset _ _)) fun x hx => by
        obtain ⟨hxs, hgx⟩ := mem_filter.mp hx
        obtain ⟨hcx, hbx⟩ := hs x hxs
        exact ⟨hcx.last, hbx, hcx.surface, hcx.off, hgx⟩
    exact ((card_le_card hsub).trans (card_union_le _ _)).trans (by omega)

lemma choose_lifts_dp4 {Q₁ Q₂ : QuadricForm} {B : ℕ}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    {s : Finset Point5} (hs : Separated5 s)
    (hchart : ∀ x ∈ s, ChartDP4 Q₁ Q₂ B x) :
    ∃ r : Finset Point5, r ⊆ s ∧ Set.InjOn proj5 r ∧ #s ≤ 25 * #r := by
  obtain ⟨r, hr, hp, he⟩ := exists_subset_injOn_image_eq_of_surjOn (f := proj5)
    (s : Set Point5) (s.image proj5) (by rw [coe_image]; exact Set.surjOn_image _ _)
  refine ⟨r, hr, hp, ?_⟩
  rw [← card_image_of_injOn hp, he]
  apply card_le_mul_card_image
  intro b _
  refine fiber_dp4_card (B := B) h₁ h₂ b
    ((hs.injOn_frame5 fun x hx => (hchart x hx).last).mono (filter_subset _ _))
    fun x hx => ?_
  obtain ⟨hxs, hbx⟩ := mem_filter.mp hx
  exact ⟨hchart x hxs, hbx⟩

/-! ## Hyperplane non-proportionality and `5`-variable Nullstellensatz loss -/

private lemma exists_quadric_zero_on_hyperplane {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (r : Fin 5) (c : Fin 5 → K) {Q : QuadricForm} (hQ : Q.IsHomogeneous 2) :
    ∃ u : Vec5 K, u ≠ 0 ∧ u r = 0 ∧ (∑ i : Fin 5, c i * u i = 0) ∧
      eval u (MvPolynomial.map (Int.castRingHom K) Q) = 0 := by
  let emb : Fin 4 → Fin 5 := Fin.succAbove r
  have hemb_inj : Function.Injective emb := Fin.succAbove_right_injective
  have hemb_ne (i : Fin 4) : emb i ≠ r := Fin.succAbove_ne r i
  let d : Fin 4 → K := fun i => c (emb i)
  have hex_pair : ∃ w₁ w₂ : Fin 4 → K,
      (∀ t : K, (fun i => w₁ i + t * w₂ i) ≠ 0) ∧ w₂ ≠ 0 ∧
      (∑ i : Fin 4, d i * w₁ i = 0) ∧ (∑ i : Fin 4, d i * w₂ i = 0) := by
    by_cases hd0 : d 0 = 0
    · by_cases hd1 : d 1 = 0
      · refine ⟨![(1 : K), 0, 0, 0], ![(0 : K), 1, 0, 0], ?_, ?_, ?_, ?_⟩
        · intro t h0; have h00 := congrFun h0 0; simp at h00
        · intro h0; have h01 := congrFun h0 1; simp at h01
        · simp [Fin.sum_univ_four, hd0, hd1]
        · simp [Fin.sum_univ_four, hd0, hd1]
      · refine ⟨![(1 : K), 0, 0, 0], ![0, -d 2, d 1, 0], ?_, ?_, ?_, ?_⟩
        · intro t h0; have h00 := congrFun h0 0; simp at h00
        · intro h0; exact hd1 (by simpa using congrFun h0 2)
        · simp [Fin.sum_univ_four, hd0]
        · simp [Fin.sum_univ_four, hd0]; ring
    · refine ⟨![-d 1, d 0, 0, 0], ![-d 2, 0, d 0, 0], ?_, ?_, ?_, ?_⟩
      · intro t h0; exact hd0 (by simpa using congrFun h0 1)
      · intro h0; exact hd0 (by simpa using congrFun h0 2)
      · simp [Fin.sum_univ_four]; ring
      · simp [Fin.sum_univ_four]; ring
  obtain ⟨w₁, w₂, hw_lin_ne, hw2_ne, hdw1, hdw2⟩ := hex_pair
  let mkVec (w : Fin 4 → K) : Vec5 K :=
    r.insertNth (α := fun _ => K) 0 w
  have hmk_r (w : Fin 4 → K) : mkVec w r = 0 :=
    r.insertNth_apply_same (α := fun _ => K) 0 w
  have hmk_emb (w : Fin 4 → K) (i : Fin 4) : mkVec w (emb i) = w i :=
    r.insertNth_apply_succAbove (α := fun _ => K) 0 w i
  have hmk_ne {w : Fin 4 → K} (hw : w ≠ 0) : mkVec w ≠ 0 := by
    intro h0
    apply hw
    ext i
    rw [← hmk_emb w i, h0]
    rfl
  have hmk_sum (w : Fin 4 → K) (hdw : ∑ i : Fin 4, d i * w i = 0) :
      ∑ j : Fin 5, c j * mkVec w j = 0 := by
    rw [Fin.sum_univ_succAbove _ r, hmk_r, mul_zero, zero_add]
    simpa [d, emb, hmk_emb] using hdw
  let u₁ := mkVec w₁
  let u₂ := mkVec w₂
  have halong (t : K) : along5 u₁ u₂ t = mkVec (fun i => w₁ i + t * w₂ i) := by
    ext j
    refine r.succAboveCases (by simp [along5, u₁, u₂, hmk_r]) (fun i => ?_) j
    change u₁ (emb i) + t * u₂ (emb i) = mkVec (fun i => w₁ i + t * w₂ i) (emb i)
    simp [u₁, u₂, hmk_emb]
  let P : Polynomial K := restrictLine5 u₁ u₂ Q
  have hP_val (t : K) : P.eval t = eval (along5 u₁ u₂ t) (MvPolynomial.map (Int.castRingHom K) Q) :=
    line5_value Q u₁ u₂ t
  by_cases hQ2 : eval u₂ (MvPolynomial.map (Int.castRingHom K) Q) = 0
  · exact ⟨u₂, hmk_ne hw2_ne, hmk_r w₂, hmk_sum w₂ hdw2, hQ2⟩
  · have hP_deg_le : P.natDegree ≤ 2 := (line5_degree Q u₁ u₂).trans hQ.totalDegree_le
    have hP_top : P.coeff 2 = eval u₂ (MvPolynomial.map (Int.castRingHom K) Q) := by
      have hlin_sq (a b : K) :
          ((Polynomial.C a + Polynomial.X * Polynomial.C b) ^ 2).coeff 2 = b ^ 2 := by
        have hexp : (Polynomial.C a + Polynomial.X * Polynomial.C b) ^ 2 =
            Polynomial.C (a ^ 2) + Polynomial.C (2 * a * b) * Polynomial.X +
              Polynomial.C (b ^ 2) * (Polynomial.X ^ 2) := by
          simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
          ring
        rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_C]
        simp [Polynomial.coeff_X]
      have hlin_mul (a₁ b₁ a₂ b₂ : K) :
          ((Polynomial.C a₁ + Polynomial.X * Polynomial.C b₁) *
            (Polynomial.C a₂ + Polynomial.X * Polynomial.C b₂)).coeff 2 = b₁ * b₂ := by
        have hexp : (Polynomial.C a₁ + Polynomial.X * Polynomial.C b₁) *
            (Polynomial.C a₂ + Polynomial.X * Polynomial.C b₂) =
            Polynomial.C (a₁ * a₂) + Polynomial.C (a₁ * b₂ + b₁ * a₂) * Polynomial.X +
              Polynomial.C (b₁ * b₂) * (Polynomial.X ^ 2) := by
          simp only [Polynomial.C_add, Polynomial.C_mul]
          ring
        rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_C]
        simp [Polynomial.coeff_X]
      have hquad : ∀ G : QuadricForm, G.IsHomogeneous 2 →
          (restrictLine5 u₁ u₂ G).coeff 2 = q5Value G u₂ := by
        intro G hG
        conv_lhs => rw [G.as_sum, map_sum, Polynomial.finsetSum_coeff]
        conv_rhs => unfold q5Value; rw [G.as_sum, map_sum, map_sum]
        refine sum_congr rfl fun m hm => ?_
        have hdeg : ∑ i ∈ m.support, m i = 2 := by
          simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using
            (hG.degree_eq_sum_deg_support hm).symm
        rw [sum_subset (subset_univ m.support) (fun i _ hi =>
          Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_five] at hdeg
        rw [restrictLine5, eval₂Hom_monomial, RingHom.comp_apply, Polynomial.coeff_C_mul,
          map_monomial, eval_monomial, Int.coe_castRingHom]
        congr 1
        rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
          Fin.prod_univ_five, Fin.prod_univ_five]
        have hm_cases : ∀ a : ℕ, a ≤ 2 → (a = 0 ∨ a = 1 ∨ a = 2) := by omega
        rcases hm_cases (m 0) (by omega) with h0' | h0' | h0' <;>
        rcases hm_cases (m 1) (by omega) with h1' | h1' | h1' <;>
        rcases hm_cases (m 2) (by omega) with h2' | h2' | h2' <;>
        rcases hm_cases (m 3) (by omega) with h3' | h3' | h3' <;>
        rcases hm_cases (m 4) (by omega) with h4' | h4' | h4'
        all_goals try omega
        all_goals
          rw [h0', h1', h2', h3', h4']
          simp only [pow_zero, pow_one, one_mul, mul_one, hlin_sq, hlin_mul]
      exact hquad Q hQ
    have hP_deg_pos : 0 < P.degree := by
      apply Polynomial.natDegree_pos_iff_degree_pos.mp
      by_contra! hd0
      have hc2 : P.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      exact hQ2 (hP_top ▸ hc2)
    obtain ⟨t0, ht0⟩ := IsAlgClosed.exists_root P hP_deg_pos.ne'
    rw [Polynomial.IsRoot, hP_val, halong] at ht0
    have hlin_t0 : ∑ i : Fin 4, d i * (w₁ i + t0 * w₂ i) = 0 := by
      calc
        ∑ i : Fin 4, d i * (w₁ i + t0 * w₂ i)
            = (∑ i : Fin 4, d i * w₁ i) + t0 * ∑ i : Fin 4, d i * w₂ i := by
              rw [mul_sum, ← sum_add_distrib]
              refine sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hdw1, hdw2]; ring
    exact ⟨mkVec (fun i => w₁ i + t0 * w₂ i), hmk_ne (hw_lin_ne t0), hmk_r _,
      hmk_sum _ hlin_t0, ht0⟩

/-- Setting coordinate `X_r = 0` in `ℚ[X₀, …, X₄]`. -/
def killCoord5 (r : Fin 5) : RatForm5 →+* RatForm5 :=
  eval₂Hom C (fun i => if i = r then 0 else X i)

lemma killCoord5_factor {P : RatForm5} (hP : P.IsHomogeneous 2) (r : Fin 5)
    (hkill : killCoord5 r P = 0) :
    ∃ c : Fin 5 → ℚ, P = X r * ∑ i : Fin 5, C (c i) * X i := by
  have hdiv : ∀ m ∈ P.support, 1 ≤ m r := by
    intro m hm
    by_contra! hmr0
    have hmr : m r = 0 := by omega
    have hcoeff : AddMonoidAlgebra.coeff (killCoord5 r P) m = AddMonoidAlgebra.coeff P m := by
      conv_lhs => rw [P.as_sum, map_sum, mvPoly_coeff_sum]
      rw [sum_eq_single m]
      · rw [killCoord5, eval₂Hom_monomial, Finsupp.prod]
        have hprod : ∏ i ∈ m.support, (if i = r then (0 : RatForm5) else X i) ^ m i =
            monomial m 1 := by
          have hno_r : ∀ i ∈ m.support, i ≠ r := fun i hi he =>
            (Finsupp.mem_support_iff.mp hi) (he ▸ hmr)
          calc
            ∏ i ∈ m.support, (if i = r then (0 : RatForm5) else X i) ^ m i
                = ∏ i ∈ m.support, (X i : RatForm5) ^ m i :=
                  prod_congr rfl fun i hi => by simp [hno_r i hi]
            _ = monomial m 1 := by
                  rw [monomial_eq, C_1, one_mul, Finsupp.prod]
        rw [hprod, C_mul_monomial, mul_one, coeff_monomial]
        simp
      · intro m' hm' hne
        rw [killCoord5, eval₂Hom_monomial]
        by_cases hr' : m' r = 0
        · have hno_r : ∀ i ∈ m'.support, i ≠ r := fun i hi he =>
            (Finsupp.mem_support_iff.mp hi) (he ▸ hr')
          have hprod : ∏ i ∈ m'.support, (if i = r then (0 : RatForm5) else X i) ^ m' i =
              monomial m' 1 := by
            calc
              ∏ i ∈ m'.support, (if i = r then (0 : RatForm5) else X i) ^ m' i
                  = ∏ i ∈ m'.support, (X i : RatForm5) ^ m' i :=
                    prod_congr rfl fun i hi => by simp [hno_r i hi]
              _ = monomial m' 1 := by rw [monomial_eq, C_1, one_mul, Finsupp.prod]
          rw [Finsupp.prod, hprod, C_mul_monomial, mul_one, coeff_monomial]
          simp [hne]
        · have hmem : r ∈ m'.support := Finsupp.mem_support_iff.mpr hr'
          have hzero : ∏ i ∈ m'.support, (if i = r then (0 : RatForm5) else X i) ^ m' i = 0 :=
            prod_eq_zero hmem (by simp [zero_pow hr'])
          rw [Finsupp.prod, hzero, mul_zero]
          rfl
      · intro hnot; exact (hnot hm).elim
    rw [hkill] at hcoeff
    exact (mem_support_iff.mp hm) hcoeff.symm
  refine ⟨fun i => AddMonoidAlgebra.coeff P (Finsupp.single r 1 + Finsupp.single i 1), ?_⟩
  ext m
  have hterm (j : Fin 5) :
      X r * (C (AddMonoidAlgebra.coeff P (Finsupp.single r 1 + Finsupp.single j 1)) * X j) =
        monomial (Finsupp.single r 1 + Finsupp.single j 1)
          (AddMonoidAlgebra.coeff P (Finsupp.single r 1 + Finsupp.single j 1)) := by
    have hXr : (X r : RatForm5) = monomial (Finsupp.single r 1) 1 := by
      rw [← one_mul (X r), ← C_1, C_mul_X_eq_monomial]
    rw [hXr, C_mul_X_eq_monomial, monomial_mul_monomial, one_mul]
  by_cases hm : m ∈ P.support
  · have hdeg : ∑ i ∈ m.support, m i = 2 := by
      simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using
        (hP.degree_eq_sum_deg_support hm).symm
    have hmr1 : 1 ≤ m r := hdiv m hm
    let m' : Fin 5 →₀ ℕ := m - Finsupp.single r 1
    have hm_eq : m = Finsupp.single r 1 + m' := by
      ext j
      by_cases hj : j = r
      · subst hj; simp [m']; omega
      · simp [m', hj]
    have hm'_sum : ∑ i : Fin 5, m' i = 1 := by
      have htot : ∑ i : Fin 5, m i = 2 := by
        rw [← sum_subset (subset_univ m.support)
          (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
        exact hdeg
      have h1 : ∑ i : Fin 5, (Finsupp.single r 1 + m' : Fin 5 →₀ ℕ) i = 2 := hm_eq ▸ htot
      simp only [Finsupp.add_apply, sum_add_distrib] at h1
      have hr_single : ∑ i : Fin 5, (Finsupp.single r 1 : Fin 5 →₀ ℕ) i = 1 := by
        fin_cases r <;> simp [Finsupp.single_apply]
      omega
    obtain ⟨i0, hi0_pos⟩ : ∃ i0 : Fin 5, 0 < m' i0 := by
      by_contra! hall0
      have hzero_all (i : Fin 5) : m' i = 0 := Nat.eq_zero_of_le_zero (hall0 i)
      simp [hzero_all] at hm'_sum
    have hm'_eq : m' = Finsupp.single i0 1 := by
      ext j
      by_cases hj : j = i0
      · rw [hj]
        have hle : m' i0 ≤ ∑ i : Fin 5, m' i :=
          single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i0)
        simp; omega
      · have hle : m' i0 + m' j ≤ ∑ i : Fin 5, m' i := by
          rw [← sum_pair (Ne.symm hj)]
          exact sum_le_sum_of_subset (subset_univ _)
        simp [Ne.symm hj]; omega
    rw [hm_eq, hm'_eq, mul_sum, mvPoly_coeff_sum, sum_eq_single i0]
    · rw [hterm i0, coeff_monomial]
      simp
    · intro j _ hj
      rw [hterm j, coeff_monomial]
      split_ifs with heq
      · exfalso
        have hcancel : Finsupp.single j 1 = Finsupp.single i0 1 := add_left_cancel heq
        have : (Finsupp.single j 1 : Fin 5 →₀ ℕ) j = Finsupp.single i0 1 j :=
          congrArg (fun f => f j) hcancel
        simp [hj] at this
      · rfl
    · simp
  · have hp0 : AddMonoidAlgebra.coeff P m = 0 := notMem_support_iff.mp hm
    rw [hp0, mul_sum, mvPoly_coeff_sum]
    symm
    refine sum_eq_zero fun j _ => ?_
    rw [hterm j, coeff_monomial]
    split_ifs with heq
    · simpa [← heq] using hp0
    · rfl

/-- On a smooth degree-`4` del Pezzo surface `V(Q₁, Q₂) ⊂ ℙ⁴`, the restrictions of `Q₁`
and `Q₂` to any coordinate hyperplane `{X_r = 0}` are `ℚ`-linearly independent. -/
lemma hyperplane_nonproportional {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (hs : SmoothPair Q₁ Q₂)
    (r : Fin 5) {μ₁ μ₂ : ℚ}
    (hrel : killCoord5 r (C μ₁ * MvPolynomial.map (Int.castRingHom ℚ) Q₁ +
      C μ₂ * MvPolynomial.map (Int.castRingHom ℚ) Q₂) = 0) :
    μ₁ = 0 ∧ μ₂ = 0 := by
  by_contra hnot
  have hne : μ₁ ≠ 0 ∨ μ₂ ≠ 0 := by tauto
  let P : RatForm5 :=
    C μ₁ * MvPolynomial.map (Int.castRingHom ℚ) Q₁ +
      C μ₂ * MvPolynomial.map (Int.castRingHom ℚ) Q₂
  have hP_hom : P.IsHomogeneous 2 := by
    refine IsHomogeneous.add ?_ ?_
    · simpa using (isHomogeneous_C (Fin 5) μ₁).mul (h₁.map (Int.castRingHom ℚ))
    · simpa using (isHomogeneous_C (Fin 5) μ₂).mul (h₂.map (Int.castRingHom ℚ))
  obtain ⟨c, hP_eq⟩ := killCoord5_factor hP_hom r hrel
  let K := AlgebraicClosure ℚ
  let ι : ℚ →+* K := algebraMap ℚ K
  have hQ_pick : ∃ Qstar : QuadricForm, Qstar.IsHomogeneous 2 ∧
      (Qstar = Q₁ ∧ μ₂ ≠ 0 ∨ Qstar = Q₂ ∧ μ₁ ≠ 0) := by
    rcases hne with h1 | h2
    · exact ⟨Q₂, h₂, Or.inr ⟨rfl, h1⟩⟩
    · exact ⟨Q₁, h₁, Or.inl ⟨rfl, h2⟩⟩
  obtain ⟨Qstar, hQstar_hom, hQstar_case⟩ := hQ_pick
  obtain ⟨u, hu_ne, hur0, hlin0, hQstar0⟩ :=
    exists_quadric_zero_on_hyperplane (K := K) r (fun i => ι (c i)) hQstar_hom
  have hmap_int (G : QuadricForm) :
      MvPolynomial.map ι (MvPolynomial.map (Int.castRingHom ℚ) G) =
        MvPolynomial.map (Int.castRingHom K) G := by
    rw [MvPolynomial.map_map]
    congr 1
  have hP_eval0 : eval u (MvPolynomial.map ι P) = 0 := by
    rw [hP_eq, map_mul, map_X, map_sum, eval_mul, eval_X, hur0, zero_mul]
  have hP_val : ι μ₁ * q5Value Q₁ u + ι μ₂ * q5Value Q₂ u = 0 := by
    simpa [P, map_add, map_mul, hmap_int, q5Value] using hP_eval0
  have hQ12_0 : q5Value Q₁ u = 0 ∧ q5Value Q₂ u = 0 := by
    rcases hQstar_case with ⟨hQeq, hμ2⟩ | ⟨hQeq, hμ1⟩
    · have h10 : q5Value Q₁ u = 0 := hQeq ▸ hQstar0
      rw [h10, mul_zero, zero_add] at hP_val
      exact ⟨h10, (mul_eq_zero.mp hP_val).resolve_left (by simpa using hμ2)⟩
    · have h20 : q5Value Q₂ u = 0 := hQeq ▸ hQstar0
      rw [h20, mul_zero, add_zero] at hP_val
      exact ⟨(mul_eq_zero.mp hP_val).resolve_left (by simpa using hμ1), h20⟩
  have hpderiv_P0 (j : Fin 5) :
      ι μ₁ * q5Value (pderiv j Q₁) u + ι μ₂ * q5Value (pderiv j Q₂) u = 0 := by
    have hpd_eq : eval u (MvPolynomial.map ι (pderiv j P)) =
        ι μ₁ * q5Value (pderiv j Q₁) u + ι μ₂ * q5Value (pderiv j Q₂) u := by
      have hpderiv_map (G : QuadricForm) :
          pderiv j (MvPolynomial.map (Int.castRingHom ℚ) G) =
            MvPolynomial.map (Int.castRingHom ℚ) (pderiv j G) := by
        ext m; simp [coeff_pderiv, coeff_map]
      simp [P, hpderiv_map, map_add, map_mul, hmap_int, q5Value]
    rw [← hpd_eq, hP_eq, pderiv_mul, map_add, map_mul, map_mul,
      eval_add, eval_mul, eval_mul]
    have heur : eval u (MvPolynomial.map ι (X r)) = 0 := by simp [hur0]
    have hlin_eval : eval u (MvPolynomial.map ι (∑ i : Fin 5, C (c i) * X i)) = 0 := by
      simpa [map_sum, map_mul] using hlin0
    rw [heur, hlin_eval, mul_zero, zero_mul, add_zero]
  have hmin0 (j k : Fin 5) : q5Value (jacMinorPoly Q₁ Q₂ j k) u = 0 := by
    rw [q5Value_jacMinorPoly]
    have hj := hpderiv_P0 j
    have hk := hpderiv_P0 k
    rcases hne with hμ1 | hμ2
    · apply mul_left_cancel₀ (show ι μ₁ ≠ 0 by simpa using hμ1)
      linear_combination q5Value (pderiv k Q₂) u * hj - q5Value (pderiv j Q₂) u * hk
    · apply mul_left_cancel₀ (show ι μ₂ ≠ 0 by simpa using hμ2)
      linear_combination -q5Value (pderiv k Q₁) u * hj + q5Value (pderiv j Q₁) u * hk
  exact hu_ne (hs u hQ12_0.1 hQ12_0.2 hmin0)

/-- The `10` ordered coordinate pairs `(j, k)` with `0 ≤ j < k ≤ 4` indexing the
ordinary logarithmic coordinate charts and Jacobian `2 × 2` minors. -/
def tenPairs : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

lemma tenPairs_lt (α : Fin 10) : (tenPairs α).1 < (tenPairs α).2 := by
  fin_cases α <;> decide

lemma exists_tenPairs_of_ne {j k : Fin 5} (h : j ≠ k) :
    ∃ α : Fin 10, (tenPairs α = (j, k)) ∨ (tenPairs α = (k, j)) := by
  fin_cases j <;> fin_cases k <;> try contradiction
  · exact ⟨0, Or.inl rfl⟩
  · exact ⟨1, Or.inl rfl⟩
  · exact ⟨2, Or.inl rfl⟩
  · exact ⟨3, Or.inl rfl⟩
  · exact ⟨0, Or.inr rfl⟩
  · exact ⟨4, Or.inl rfl⟩
  · exact ⟨5, Or.inl rfl⟩
  · exact ⟨6, Or.inl rfl⟩
  · exact ⟨1, Or.inr rfl⟩
  · exact ⟨4, Or.inr rfl⟩
  · exact ⟨7, Or.inl rfl⟩
  · exact ⟨8, Or.inl rfl⟩
  · exact ⟨2, Or.inr rfl⟩
  · exact ⟨5, Or.inr rfl⟩
  · exact ⟨7, Or.inr rfl⟩
  · exact ⟨9, Or.inl rfl⟩
  · exact ⟨3, Or.inr rfl⟩
  · exact ⟨6, Or.inr rfl⟩
  · exact ⟨8, Or.inr rfl⟩
  · exact ⟨9, Or.inr rfl⟩

/-- Unit polydisc in `ℚ⁵` at a place `v`. -/
def UnitBox5 (v : Place ℚ) (u : Vec5 ℚ) : Prop :=
  ∀ j : Fin 5, v.abv (u j) ≤ 1

private lemma local_poly5 (P : RatForm5) :
    ∃ C : Place ℚ → ℝ, Light C ∧ ∀ (v : Place ℚ) (u : Vec5 ℚ), UnitBox5 v u →
      v.abv (eval u P) ≤ exp (C v) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨_, light_log (P := Place ℚ) a, fun v _ _ => ?_⟩
    rw [eval_C, abv_place]
    exact le_exp_log _
  | add p q hp hq =>
    obtain ⟨A, hA, hp⟩ := hp
    obtain ⟨B, hB, hq⟩ := hq
    refine ⟨_, (light_arch (log 2)).add (hA.max hB), fun v u hu => ?_⟩
    rw [map_add]
    exact abv_sum v ((hp v u hu).trans (exp_le_exp.mpr (le_max_left _ _)))
      ((hq v u hu).trans (exp_le_exp.mpr (le_max_right _ _)))
  | mul_X p i hp =>
    obtain ⟨A, hA, hp⟩ := hp
    refine ⟨A, hA, fun v u hu => ?_⟩
    rw [map_mul, eval_X, map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (hu i)).trans (hp v u hu)

private lemma ideal_bound5 {ι : Type} (g : ι → RatForm5) {P : RatForm5}
    (h : P ∈ Ideal.span (Set.range g)) :
    ∃ C : Place ℚ → ℝ, Light C ∧
      ∀ (v : Place ℚ) (u : Vec5 ℚ), UnitBox5 v u → ∀ A : ℝ,
        (∀ j : ι, v.abv (eval u (g j)) ≤ exp A) → v.abv (eval u P) ≤ exp (C v + A) := by
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨j, rfl⟩ := hp
    exact ⟨_, light_zero, fun _ _ _ _ hj => by simpa using hj j⟩
  | zero =>
    exact ⟨_, light_zero, fun _ _ _ _ _ => by simp [exp_nonneg]⟩
  | add p q _ _ hp hq =>
    obtain ⟨C, hC, hp⟩ := hp
    obtain ⟨D, hD, hq⟩ := hq
    refine ⟨_, (light_arch (log 2)).add (hC.max hD), fun v u hu A hj => ?_⟩
    rw [map_add, add_assoc]
    exact abv_sum v
      ((hp v u hu A hj).trans (exp_le_exp.mpr (add_le_add_left (le_max_left _ _) _)))
      ((hq v u hu A hj).trans (exp_le_exp.mpr (add_le_add_left (le_max_right _ _) _)))
  | smul p q _ hq =>
    obtain ⟨C, hC, hp⟩ := local_poly5 p
    obtain ⟨D, hD, hq⟩ := hq
    refine ⟨_, hC.add hD, fun v u hu A hj => ?_⟩
    rw [smul_eq_mul, map_mul, map_mul, add_assoc, exp_add]
    exact mul_le_mul (hp v u hu) (hq v u hu A hj) (v.abv.nonneg _) (exp_pos _).le

private lemma alg_eval5 (G : QuadricForm) {L : Type} [Field L] [CharZero L] (u : Vec5 L) :
    aeval u (MvPolynomial.map (Int.castRingHom ℚ) G) = q5Value G u := by
  unfold q5Value
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p i hp => simp only [map_mul, map_X, aeval_X, eval_X, hp]

private def smoothGen (Q₁ Q₂ : QuadricForm) : Fin 2 ⊕ Fin 10 → RatForm5
  | Sum.inl 0 => MvPolynomial.map (Int.castRingHom ℚ) Q₁
  | Sum.inl 1 => MvPolynomial.map (Int.castRingHom ℚ) Q₂
  | Sum.inr α => MvPolynomial.map (Int.castRingHom ℚ)
      (jacMinorPoly Q₁ Q₂ (tenPairs α).1 (tenPairs α).2)

private lemma SmoothPair.coordinate {Q₁ Q₂ : QuadricForm}
    (hs : SmoothPair Q₁ Q₂) (r : Fin 5) :
    ∃ k : ℕ, (X r : RatForm5) ^ k ∈ Ideal.span (Set.range (smoothGen Q₁ Q₂)) := by
  change X r ∈ (Ideal.span (Set.range (smoothGen Q₁ Q₂))).radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ), mem_vanishingIdeal_iff]
  intro u hu
  have hmem := mem_zeroLocus_iff.mp hu
  have h1 : q5Value Q₁ u = 0 := by
    rw [← alg_eval5]
    exact hmem _ (Ideal.subset_span ⟨Sum.inl 0, rfl⟩)
  have h2 : q5Value Q₂ u = 0 := by
    rw [← alg_eval5]
    exact hmem _ (Ideal.subset_span ⟨Sum.inl 1, rfl⟩)
  have hmin (j k : Fin 5) : q5Value (jacMinorPoly Q₁ Q₂ j k) u = 0 := by
    by_cases hjk : j = k
    · subst hjk; simp [jacMinorPoly_self, q5Value]
    · obtain ⟨α, hα | hα⟩ := exists_tenPairs_of_ne hjk
      · have hα0 : q5Value (jacMinorPoly Q₁ Q₂ (tenPairs α).1 (tenPairs α).2) u = 0 := by
          rw [← alg_eval5]
          exact hmem _ (Ideal.subset_span ⟨Sum.inr α, rfl⟩)
        simpa [hα] using hα0
      · have hα0 : q5Value (jacMinorPoly Q₁ Q₂ (tenPairs α).1 (tenPairs α).2) u = 0 := by
          rw [← alg_eval5]
          exact hmem _ (Ideal.subset_span ⟨Sum.inr α, rfl⟩)
        rw [show (tenPairs α).1 = k from congrArg Prod.fst hα,
          show (tenPairs α).2 = j from congrArg Prod.snd hα,
          jacMinorPoly_swap, q5Value, map_neg, eval_neg, neg_eq_zero] at hα0
        exact hα0
  have hu0 : u = 0 := hs u h1 h2 hmin
  rw [aeval_X, hu0]
  rfl

/-- Uniform Nullstellensatz lower bound for the `10` Jacobian `2 × 2` minors on the
`v`-adic unit sphere of `V(Q₁, Q₂)` at every place `v` of `ℚ`. -/
structure LossDP4 (Q₁ Q₂ : QuadricForm) where
  e : Place ℚ → ℝ
  light : Light e
  nonneg : ∀ v, 0 ≤ e v
  bound : ∀ (v : Place ℚ) (u : Vec5 ℚ), UnitBox5 v u →
    (∃ r : Fin 5, v.abv (u r) = 1) → q5Value Q₁ u = 0 → q5Value Q₂ u = 0 →
      ∃ α : Fin 10,
        exp (-e v) ≤ v.abv (q5Value (jacMinorPoly Q₁ Q₂ (tenPairs α).1 (tenPairs α).2) u)

theorem SmoothPair.loss {Q₁ Q₂ : QuadricForm} (hs : SmoothPair Q₁ Q₂) :
    Nonempty (LossDP4 Q₁ Q₂) := by
  choose k hk using hs.coordinate
  choose C hC hc using fun r => ideal_bound5 (smoothGen Q₁ Q₂) (hk r)
  let e (v : Place ℚ) := ∑ r : Fin 5, |C r v|
  have hl : Light e := light_sum (f := fun r v => |C r v|) (fun r _ => (hC r).abs)
  refine ⟨⟨e, hl, fun _ => sum_nonneg fun _ _ => abs_nonneg _, ?_⟩⟩
  rintro v u hu ⟨r, hr⟩ h1 h2
  have he : C r v ≤ e v := (le_abs_self _).trans
    (single_le_sum (f := fun i => |C i v|) (fun _ _ => abs_nonneg _) (mem_univ r))
  obtain ⟨α, _, hα⟩ := exists_max_image univ
    (fun β : Fin 10 =>
      v.abv (q5Value (jacMinorPoly Q₁ Q₂ (tenPairs β).1 (tenPairs β).2) u))
    univ_nonempty
  refine ⟨α, ?_⟩
  by_contra! hlt
  let a := (v.abv (q5Value (jacMinorPoly Q₁ Q₂ (tenPairs α).1 (tenPairs α).2) u) +
    exp (-e v)) / 2
  have hp : 0 < a := by
    have := v.abv.nonneg (q5Value (jacMinorPoly Q₁ Q₂ (tenPairs α).1 (tenPairs α).2) u)
    unfold a
    positivity
  have ha : a < exp (-e v) := by unfold a; linarith
  have hh := hc r v u hu (log a) fun idx => by
    rw [exp_log hp]
    rcases idx with idx2 | β
    · fin_cases idx2
      · change v.abv (q5Value Q₁ u) ≤ a
        rw [h1, map_zero]
        exact hp.le
      · change v.abv (q5Value Q₂ u) ≤ a
        rw [h2, map_zero]
        exact hp.le
    · exact (hα β (mem_univ _)).trans (by unfold a; linarith)
  rw [map_pow, eval_X, map_pow, hr, one_pow, one_le_exp_iff] at hh
  have : log a < -e v := (log_lt_iff_lt_exp hp).mpr ha
  linarith

end TruthMines.DelPezzoDegreeFour
