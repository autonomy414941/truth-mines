import TruthMines.DelPezzoDegreeFour.Model
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Uniform auxiliary curve bound on smooth del Pezzo surfaces of degree four

For `X = V(Q₁, Q₂) ⊂ ℙ⁴` projected to `𝔸²` via `proj5(x) = (x₀ / x₄, x₁ / x₄)`, we prove
`#(locus proj5 s p) ≤ X^(K + 3)` uniformly in the coefficients of **every** irreducible
plane curve `p ∈ ℚ[U, V]` of total degree `≤ d` (including lines `deg p = 1`!).

Unlike degree-`2` del Pezzo double covers of `ℙ²`, a line `p(a, b) = 0` in the `(a, b)`
plane lifts to a hyperplane `H(X₀, X₁, X₄) = 0` in `ℙ⁴` independent of `(X₂, X₃)`. At a
good prime `q ∈ (X^(K + 1), X^(K + 2)]` (`q > 2 X^K`) with `x₄ ≢ 0`, `M₂₃(x) ≢ 0`, and
`(∂₀ H(x), ∂₁ H(x)) ≢ (0, 0) (mod q)`, the `3 × 5` tangent matrix `(∇ Q₁, ∇ Q₂, ∇ H)` on
`{v₄ = 0}` is block-triangular of rank `2 + 1 = 3`. Thus any three points in a single
mod-`q` residue class satisfy `q³ ∣ minor5 x y z i j` (`|minor5| ≤ 6 X^(3K) < q³`), making
them collinear in `ℙ⁴(ℚ)` and restricting each residue class to at most `2` points off the
`ℚ`-rational lines of `X`.
-/

open Real Finset Filter MvPolynomial CubicSurfaces
open scoped Classical
noncomputable section

namespace TruthMines.DelPezzoDegreeFour

/-! ## Base-plane packing, `5`-variable homogeneous cones, and polynomial growth -/

/-- Pack `(x₀, x₁, 0, x₄)` into `CubicSurfaces.Point` (`Fin 4 → ℤ`) to reuse the
`CubicSurfaces` linear elimination, cone, and mod-`q` base-curve bounds directly. -/
def packBase (x : Point5) : Point :=
  ![x 0, x 1, 0, x 4]

/-- Lift `Fin 4` into `Fin 5` sending `(0, 1, 2, 3) ↦ (0, 1, 2, 4)`. -/
def liftBase : Fin 4 → Fin 5 :=
  ![0, 1, 2, 4]

lemma liftBase_injective : Function.Injective liftBase := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [liftBase] at h ⊢

lemma packBase_small {B : ℕ} {x : Point5} (h : Small5 B x) : Small B (packBase x) := by
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · simp [packBase]
  · exact h 4

@[simp] lemma packBase_three (x : Point5) : packBase x 3 = x 4 := rfl

lemma packBase_proj (x : Point5) : proj (packBase x) = proj5 x := by
  ext i
  fin_cases i <;> rfl

lemma packBase_planeImage (x : Point5) (R : Type) [Field R] :
    planeImage (packBase x) R = planeImage5 x R := by
  ext i
  fin_cases i <;> rfl

/-- Homogeneous `5`-variable cone `∑ v_m X₀^{m₀} X₁^{m₁} X₄^{n - (m₀ + m₁)}`. -/
def cone5 (n : ℕ) (s : Finset Power) (v : Power → ℤ) : QuadricForm :=
  rename liftBase (cone n s v)

lemma cone5_homogeneous {n : ℕ} {s : Finset Power} (hs : ∀ m ∈ s, m 0 + m 1 ≤ n)
    (v : Power → ℤ) : (cone5 n s v).IsHomogeneous n :=
  (cone_homogeneous hs).rename_isHomogeneous

lemma cone5_eval (n : ℕ) (s : Finset Power) (v : Power → ℤ) (x : Point5) :
    eval x (cone5 n s v) = eval (packBase x) (cone n s v) := by
  rw [cone5, eval_rename]
  simp only [cone, coneTerm, map_sum, map_mul, eval_C, map_pow, eval_X]
  rfl

lemma cone5_pderiv_two (n : ℕ) (s : Finset Power) (v : Power → ℤ) :
    pderiv 2 (cone5 n s v) = 0 := by
  rw [cone5, show (2 : Fin 5) = liftBase 2 from rfl,
    pderiv_rename liftBase_injective, cone_independent, map_zero]

lemma cone5_pderiv_three (n : ℕ) (s : Finset Power) (v : Power → ℤ) :
    pderiv 3 (cone5 n s v) = 0 := by
  unfold cone5
  induction (cone n s v) using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, rename_X, pderiv_mul, hp, zero_mul, zero_add]
    have hne : (3 : Fin 5) ≠ liftBase j := by fin_cases j <;> decide
    simp [pderiv_X, hne]

lemma cone5_part_ax5 (n : ℕ) (s : Finset Power) (v : Power → ℤ) (i : Fin 2) (x : Point5) :
    part5 (cone5 n s v) (ax5 i) x = part (cone n s v) (ax i) (packBase x) := by
  fin_cases i
  · change eval x (pderiv (liftBase 0) (rename liftBase (cone n s v))) =
      eval (packBase x) (pderiv 0 (cone n s v))
    rw [pderiv_rename liftBase_injective, eval_rename]
    have hterm (m : Power) :
        eval (x ∘ liftBase) (pderiv 0 (coneTerm n m)) =
          eval (packBase x) (pderiv 0 (coneTerm n m)) := by
      simp [coneTerm, Derivation.leibniz_pow, smul_eq_mul, pderiv_X, liftBase, packBase]
    simp [cone, map_sum, map_mul, hterm]
  · change eval x (pderiv (liftBase 1) (rename liftBase (cone n s v))) =
      eval (packBase x) (pderiv 1 (cone n s v))
    rw [pderiv_rename liftBase_injective, eval_rename]
    have hterm (m : Power) :
        eval (x ∘ liftBase) (pderiv 1 (coneTerm n m)) =
          eval (packBase x) (pderiv 1 (coneTerm n m)) := by
      simp [coneTerm, Derivation.leibniz_pow, smul_eq_mul, pderiv_X, liftBase, packBase]
    simp [cone, map_sum, map_mul, hterm]

lemma form5_growth (K : ℕ) (G : QuadricForm) :
    ∃ c : ℕ, ∀ {X : ℕ}, 2 ≤ X → ∀ {x : Point5}, Small5 (X ^ K) x →
      (eval x G).natAbs ≤ X ^ c := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs, fun {X} hX {_} _ => ?_⟩
    rw [eval_C]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX _)
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨max a b + 1, fun {X} hX {x} hx => ?_⟩
    rw [map_add, pow_succ]
    refine (Int.natAbs_add_le _ _).trans ?_
    have hpos : 0 < X := by omega
    calc
      (eval x p).natAbs + (eval x q).natAbs
          ≤ X ^ max a b + X ^ max a b := Nat.add_le_add
            ((ha hX hx).trans (Nat.pow_le_pow_right hpos (le_max_left a b)))
            ((hb hX hx).trans (Nat.pow_le_pow_right hpos (le_max_right a b)))
      _ = X ^ max a b * 2 := by rw [← mul_two]
      _ ≤ X ^ max a b * X := Nat.mul_le_mul_left _ hX
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨a + K, fun {X} hX {x} hx => ?_⟩
    rw [map_mul, eval_X, Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul (ha hX hx) (hx i)

def cost5 (K : ℕ) (G : QuadricForm) : ℕ := (form5_growth K G).choose

lemma eval5_bound {K X : ℕ} (hX : 2 ≤ X) {x : Point5} (hx : Small5 (X ^ K) x)
    (G : QuadricForm) :
    (eval x G).natAbs ≤ X ^ cost5 K G :=
  (form5_growth K G).choose_spec hX hx

/-! ## `5`-variable mod-`q` tangent rank, `3 × 3` minors, and `≤ 2` collinearity -/

def jet5 (G : QuadricForm) (x v : Point5) : ℤ :=
  ∑ i : Fin 5, v i * part5 G i x

private lemma jet5_mul_X (p : QuadricForm) (x v : Point5) (j : Fin 5) :
    jet5 (p * X j) x v = jet5 p x v * x j + v j * eval x p := by
  simp only [jet5, part5, pderiv_mul, map_add, map_mul, eval_X, mul_add,
    sum_add_distrib, sum_mul]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => (mul_assoc _ _ _).symm) ?_
  rw [sum_eq_single j]
  · simp
  · intro i _ h
    simp [pderiv_X, Ne.symm h]
  · simp

private lemma taylor5 (G : QuadricForm) (x v : Point5) (q : ℤ) :
    ∃ t : ℤ, eval (fun i => x i + q * v i) G =
      eval x G + q * jet5 G x v + q ^ 2 * t := by
  induction G using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [jet5, part5]⟩
  | add p r hp hr =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hr
    refine ⟨a + b, ?_⟩
    rw [map_add, ha, hb, map_add, show jet5 (p + r) x v = jet5 p x v + jet5 r x v by
      simp only [jet5, part5, map_add, mul_add, sum_add_distrib]]
    ring
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨a * (x i + q * v i) + v i * jet5 p x v, ?_⟩
    rw [map_mul, eval_X, ha, map_mul, eval_X, jet5_mul_X]
    ring

lemma jet5_mod {q : ℕ} [Fact q.Prime] {x y v : Point5} {G : QuadricForm} {n : ℕ}
    (h : G.IsHomogeneous n) (hx : eval x G = 0) (hy : eval y G = 0)
    (hw : (y 4 : ZMod q) ≠ 0) (hv : ∀ i : Fin 5, x 4 * y i - y 4 * x i = q * v i) :
    (jet5 G x v : ZMod q) = 0 := by
  obtain ⟨t, ht⟩ := taylor5 G (fun i => y 4 * x i) v q
  rw [show (fun i => y 4 * x i + q * v i) = (fun i => x 4 * y i) from
    funext fun i => by rw [← hv i]; ring,
    scale_eval h, scale_eval h, hy, hx, mul_zero, mul_zero, zero_add] at ht
  have he : jet5 G (fun i => y 4 * x i) v = y 4 ^ (n - 1) * jet5 G x v := by
    unfold jet5 part5
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [scale_eval h.pderiv, mul_left_comm]
  rw [he, pow_two, mul_assoc (q : ℤ) q t, ← mul_add] at ht
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hz := congrArg (Int.castRingHom (ZMod q)) ((mul_eq_zero.mp ht.symm).resolve_left hq)
  simpa [pow_ne_zero _ hw] using hz

private lemma rank5 {R : Type} [Field R] (f g h v u : Vec5 R)
    (hm23 : f 2 * g 3 - f 3 * g 2 ≠ 0)
    (hh2 : h 2 = 0) (hh3 : h 3 = 0) (hi : h 0 ≠ 0 ∨ h 1 ≠ 0)
    (hv4 : v 4 = 0) (hu4 : u 4 = 0)
    (fv : ∑ i : Fin 5, v i * f i = 0) (fu : ∑ i : Fin 5, u i * f i = 0)
    (gv : ∑ i : Fin 5, v i * g i = 0) (gu : ∑ i : Fin 5, u i * g i = 0)
    (hv_h : ∑ i : Fin 5, v i * h i = 0) (hu_h : ∑ i : Fin 5, u i * h i = 0)
    (i j : Fin 5) :
    v i * u j - u i * v j = 0 := by
  simp only [Fin.sum_univ_five, hv4, hu4, zero_mul, add_zero] at fv fu gv gu
  simp only [Fin.sum_univ_five, hv4, hu4, hh2, hh3, mul_zero, zero_mul, add_zero] at hv_h hu_h
  have w01 : v 0 * u 1 - u 0 * v 1 = 0 := by
    rcases hi with h0 | h1
    · apply mul_left_cancel₀ h0
      linear_combination u 1 * hv_h - v 1 * hu_h
    · apply mul_left_cancel₀ h1
      linear_combination v 0 * hu_h - u 0 * hv_h
  have cv2 : (f 2 * g 3 - f 3 * g 2) * v 2 =
      -(g 3 * (f 0 * v 0 + f 1 * v 1) - f 3 * (g 0 * v 0 + g 1 * v 1)) := by
    linear_combination g 3 * fv - f 3 * gv
  have cu2 : (f 2 * g 3 - f 3 * g 2) * u 2 =
      -(g 3 * (f 0 * u 0 + f 1 * u 1) - f 3 * (g 0 * u 0 + g 1 * u 1)) := by
    linear_combination g 3 * fu - f 3 * gu
  have cv3 : (f 2 * g 3 - f 3 * g 2) * v 3 =
      -(f 2 * (g 0 * v 0 + g 1 * v 1) - g 2 * (f 0 * v 0 + f 1 * v 1)) := by
    linear_combination f 2 * gv - g 2 * fv
  have cu3 : (f 2 * g 3 - f 3 * g 2) * u 3 =
      -(f 2 * (g 0 * u 0 + g 1 * u 1) - g 2 * (f 0 * u 0 + f 1 * u 1)) := by
    linear_combination f 2 * gu - g 2 * fu
  have w02 : v 0 * u 2 - u 0 * v 2 = 0 := by
    apply mul_left_cancel₀ hm23
    linear_combination v 0 * cu2 - u 0 * cv2 - (g 3 * f 1 - f 3 * g 1) * w01
  have w12 : v 1 * u 2 - u 1 * v 2 = 0 := by
    apply mul_left_cancel₀ hm23
    linear_combination v 1 * cu2 - u 1 * cv2 + (g 3 * f 0 - f 3 * g 0) * w01
  have w03 : v 0 * u 3 - u 0 * v 3 = 0 := by
    apply mul_left_cancel₀ hm23
    linear_combination v 0 * cu3 - u 0 * cv3 - (f 2 * g 1 - g 2 * f 1) * w01
  have w13 : v 1 * u 3 - u 1 * v 3 = 0 := by
    apply mul_left_cancel₀ hm23
    linear_combination v 1 * cu3 - u 1 * cv3 + (f 2 * g 0 - g 2 * f 0) * w01
  have w23 : v 2 * u 3 - u 2 * v 3 = 0 := by
    have h23 : (f 2 * g 3 - f 3 * g 2) ^ 2 * (v 2 * u 3 - u 2 * v 3) =
        ((f 2 * g 3 - f 3 * g 2) * v 2) * ((f 2 * g 3 - f 3 * g 2) * u 3) -
          ((f 2 * g 3 - f 3 * g 2) * u 2) * ((f 2 * g 3 - f 3 * g 2) * v 3) := by
      ring
    rw [cv2, cu2, cv3, cu3] at h23
    have hrhs : (-(g 3 * (f 0 * v 0 + f 1 * v 1) - f 3 * (g 0 * v 0 + g 1 * v 1))) *
          (-(f 2 * (g 0 * u 0 + g 1 * u 1) - g 2 * (f 0 * u 0 + f 1 * u 1))) -
        (-(g 3 * (f 0 * u 0 + f 1 * u 1) - f 3 * (g 0 * u 0 + g 1 * u 1))) *
          (-(f 2 * (g 0 * v 0 + g 1 * v 1) - g 2 * (f 0 * v 0 + f 1 * v 1))) =
        (f 2 * g 3 - f 3 * g 2) * (f 0 * g 1 - f 1 * g 0) * (v 0 * u 1 - u 0 * v 1) := by
      ring
    rw [hrhs, w01, mul_zero] at h23
    exact (mul_eq_zero.mp h23).resolve_left (pow_ne_zero 2 hm23)
  rw [sub_eq_zero] at w01 w02 w12 w03 w13 w23 ⊢
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hv4, hu4, mul_zero, zero_mul] <;>
    first
    | exact mul_comm _ _
    | exact w01 | exact w02 | exact w12 | exact w03 | exact w13 | exact w23
    | exact (mul_comm _ _).trans (w01.symm.trans (mul_comm _ _))
    | exact (mul_comm _ _).trans (w02.symm.trans (mul_comm _ _))
    | exact (mul_comm _ _).trans (w12.symm.trans (mul_comm _ _))
    | exact (mul_comm _ _).trans (w03.symm.trans (mul_comm _ _))
    | exact (mul_comm _ _).trans (w13.symm.trans (mul_comm _ _))
    | exact (mul_comm _ _).trans (w23.symm.trans (mul_comm _ _))

lemma wedge5_mod {q : ℕ} [Fact q.Prime] {x y z v u : Point5}
    {Q₁ Q₂ H : QuadricForm} {n : ℕ}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (g : H.IsHomogeneous n)
    (hx : OnDP4 Q₁ Q₂ x ∧ eval x H = 0)
    (hy : OnDP4 Q₁ Q₂ y ∧ eval y H = 0)
    (hz : OnDP4 Q₁ Q₂ z ∧ eval z H = 0)
    (hwy : (y 4 : ZMod q) ≠ 0) (hwz : (z 4 : ZMod q) ≠ 0)
    (hm23 : (eval x (jacMinorPoly Q₁ Q₂ 2 3) : ZMod q) ≠ 0)
    (hh2 : pderiv 2 H = 0) (hh3 : pderiv 3 H = 0)
    (hi : (part5 H 0 x : ZMod q) ≠ 0 ∨ (part5 H 1 x : ZMod q) ≠ 0)
    (hv : ∀ i : Fin 5, x 4 * y i - y 4 * x i = q * v i)
    (hu : ∀ i : Fin 5, x 4 * z i - z 4 * x i = q * u i)
    (i j : Fin 5) :
    (q : ℤ) ∣ v i * u j - u i * v j := by
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have v4 : v 4 = 0 := (mul_eq_zero.mp ((hv 4).symm.trans
    (sub_eq_zero.mpr (mul_comm _ _)))).resolve_left hq
  have u4 : u 4 = 0 := (mul_eq_zero.mp ((hu 4).symm.trans
    (sub_eq_zero.mpr (mul_comm _ _)))).resolve_left hq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul]
  have hm23' : (part5 Q₁ 2 x : ZMod q) * (part5 Q₂ 3 x : ZMod q) -
      (part5 Q₁ 3 x : ZMod q) * (part5 Q₂ 2 x : ZMod q) ≠ 0 := by
    simpa [jacMinorPoly, part5, map_sub, map_mul] using hm23
  refine rank5 (fun r => (part5 Q₁ r x : ZMod q)) (fun r => (part5 Q₂ r x : ZMod q))
    (fun r => (part5 H r x : ZMod q)) (fun r => (v r : ZMod q)) (fun r => (u r : ZMod q))
    hm23' (by simp [part5, hh2]) (by simp [part5, hh3]) hi
    (by simp [v4]) (by simp [u4]) ?_ ?_ ?_ ?_ ?_ ?_ i j
  · simpa [jet5] using jet5_mod h₁ hx.1.1 hy.1.1 hwy hv
  · simpa [jet5] using jet5_mod h₁ hx.1.1 hz.1.1 hwz hu
  · simpa [jet5] using jet5_mod h₂ hx.1.2 hy.1.2 hwy hv
  · simpa [jet5] using jet5_mod h₂ hx.1.2 hz.1.2 hwz hu
  · simpa [jet5] using jet5_mod g hx.2 hy.2 hwy hv
  · simpa [jet5] using jet5_mod g hx.2 hz.2 hwz hu

def minor5 (x y z : Point5) (i j : Fin 5) : ℤ :=
  x 4 * (y i * z j - z i * y j) - y 4 * (x i * z j - z i * x j) +
    z 4 * (x i * y j - y i * x j)

lemma minor5_bound {B : ℕ} {x y z : Point5}
    (hx : Small5 B x) (hy : Small5 B y) (hz : Small5 B z) (i j : Fin 5) :
    (minor5 x y z i j).natAbs ≤ 6 * B ^ 3 := by
  have hb {a b c : Point5} (ha : Small5 B a) (hb' : Small5 B b) (hc : Small5 B c) :
      (a 4 * (b i * c j - c i * b j)).natAbs ≤ B * (B * B + B * B) := by
    rw [Int.natAbs_mul]
    refine Nat.mul_le_mul (ha 4) ((Int.natAbs_sub_le _ _).trans ?_)
    rw [Int.natAbs_mul, Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (hb' i) (hc j)) (Nat.mul_le_mul (hc i) (hb' j))
  unfold minor5
  exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add
    ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hb hx hy hz) (hb hy hx hz)))
    (hb hz hx hy)).trans (by ring_nf; exact le_rfl))

lemma difference5 {q : ℕ} [Fact q.Prime] {x y : Point5}
    (hx : (x 4 : ZMod q) ≠ 0) (hy : (y 4 : ZMod q) ≠ 0)
    (he : frame5 x (ZMod q) = frame5 y (ZMod q)) :
    ∃ v : Point5, ∀ i : Fin 5, x 4 * y i - y 4 * x i = q * v i := by
  have h (i : Fin 5) : (q : ℤ) ∣ x 4 * y i - y 4 * x i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul,
      sub_eq_zero]
    have hi := congrFun he i
    unfold frame5 at hi
    exact (mul_comm _ _).trans (((div_eq_div_iff hx hy).mp hi).symm.trans (mul_comm _ _))
  exact Classical.axiomOfChoice h

lemma minor5_zero {q B : ℕ} [Fact q.Prime] {x y z v u : Point5}
    (hq : 2 * B < q) (hw : (x 4 : ZMod q) ≠ 0)
    (hx : Small5 B x) (hy : Small5 B y) (hz : Small5 B z)
    (hv : ∀ i : Fin 5, x 4 * y i - y 4 * x i = q * v i)
    (hu : ∀ i : Fin 5, x 4 * z i - z 4 * x i = q * u i)
    {i j : Fin 5} (hd : (q : ℤ) ∣ v i * u j - u i * v j) :
    minor5 x y z i j = 0 := by
  have hco : IsCoprime (q : ℤ) (x 4) :=
    (Nat.prime_iff_prime_int.mp (Fact.out : q.Prime)).coprime_iff_not_dvd.mpr
      fun h => hw ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
  have he : x 4 * minor5 x y z i j = (q : ℤ) ^ 2 * (v i * u j - u i * v j) := by
    calc
      x 4 * minor5 x y z i j
          = (q * v i) * (q * u j) - (q * u i) * (q * v j) := by
            rw [← hv, ← hu, ← hu, ← hv, minor5]
            ring
      _ = (q : ℤ) ^ 2 * (v i * u j - u i * v j) := by ring
  have hc : (q : ℤ) ^ 3 ∣ minor5 x y z i j := by
    apply hco.pow_left.dvd_of_dvd_mul_left
    rw [he, show (q : ℤ) ^ 3 = (q : ℤ) ^ 2 * q by ring]
    exact mul_dvd_mul_left _ hd
  by_contra hn
  have hlo := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hc)
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hlo
  apply not_lt_of_ge (hlo.trans (minor5_bound hx hy hz i j))
  calc
    6 * B ^ 3 ≤ (2 * B) ^ 3 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide)
    _ < q ^ 3 := Nat.pow_lt_pow_left hq (by decide)

private lemma parallel5 {x y z : Point5} (hx : x 4 ≠ 0) (hy : y 4 ≠ 0) (hz : z 4 ≠ 0)
    {i j : Fin 5} (he : minor5 x y z i j = 0) :
    (frame5 y ℚ i - frame5 x ℚ i) * (frame5 z ℚ j - frame5 x ℚ j) =
      (frame5 z ℚ i - frame5 x ℚ i) * (frame5 y ℚ j - frame5 x ℚ j) := by
  have ax : (x 4 : ℚ) ≠ 0 := by exact_mod_cast hx
  have ay : (y 4 : ℚ) ≠ 0 := by exact_mod_cast hy
  have az : (z 4 : ℚ) ≠ 0 := by exact_mod_cast hz
  have h : (minor5 x y z i j : ℚ) = 0 := by exact_mod_cast he
  simp only [minor5, Int.cast_mul, Int.cast_sub, Int.cast_add] at h
  unfold frame5
  field_simp
  linear_combination (x 4 : ℚ) * h

lemma collinear5_card {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) {s : Finset Point5}
    (hs : ∀ x ∈ s, x 4 ≠ 0 ∧ OnDP4 Q₁ Q₂ x ∧ OffLines5 Q₁ Q₂ x)
    (hin : Set.InjOn (fun x => frame5 x ℚ) s)
    (he : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ i j : Fin 5, minor5 x y z i j = 0) :
    #s ≤ 2 := by
  by_cases hc : #s ≤ 1
  · omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (lt_of_not_ge hc)
  let v : Vec5 ℚ := frame5 y ℚ - frame5 x ℚ
  have hn : v ≠ 0 := sub_ne_zero.mpr fun e => hxy (hin hx hy e.symm)
  have hl (z : Point5) (hz : z ∈ s) : frame5 z ℚ 4 = 1 :=
    frame5_last z ℚ (by exact_mod_cast (hs z hz).1)
  have hv4 : v 4 = 0 := by simp [v, hl x hx, hl y hy]
  obtain ⟨j, hj⟩ : ∃ j : Fin 5, v j ≠ 0 := by
    by_contra! h'
    exact hn (funext h')
  let t (z : Point5) : ℚ := (frame5 z ℚ j - frame5 x ℚ j) / v j
  have ht (z : Point5) (hz : z ∈ s) : frame5 z ℚ = along5 (frame5 x ℚ) v (t z) := by
    ext i
    unfold t
    rw [along5, ← sub_eq_iff_eq_add', div_mul_eq_mul_div, eq_div_iff hj]
    change _ = _ * (frame5 y ℚ i - frame5 x ℚ i)
    rw [mul_comm (frame5 z ℚ j - _)]
    exact (parallel5 (hs x hx).1 (hs y hy).1 (hs z hz).1 (he x hx y hy z hz i j)).symm
  have hit : Set.InjOn t s := by
    intro a ha b hb hab
    exact hin ha hb (by dsimp only; rw [ht a ha, ht b hb, hab])
  rw [← card_image_of_injOn hit]
  rcases nonzero_line5 h₁ h₂ (hs x hx).1 (hs x hx).2.2 hv4 hn with hP1 | hP2
  · have hdeg : (restrictLine5 (frame5 x ℚ) v Q₁).natDegree ≤ 2 :=
      (line5_degree Q₁ _ _).trans h₁.totalDegree_le
    refine (Polynomial.card_le_degree_of_subset_roots fun r hr => ?_).trans hdeg
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
    rw [Polynomial.mem_roots hP1, Polynomial.IsRoot, line5_value, ← ht z hz]
    exact frame5_zero h₁ ℚ (hs z hz).2.1.1
  · have hdeg : (restrictLine5 (frame5 x ℚ) v Q₂).natDegree ≤ 2 :=
      (line5_degree Q₂ _ _).trans h₂.totalDegree_le
    refine (Polynomial.card_le_degree_of_subset_roots fun r hr => ?_).trans hdeg
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
    rw [Polynomial.mem_roots hP2, Polynomial.IsRoot, line5_value, ← ht z hz]
    exact frame5_zero h₂ ℚ (hs z hz).2.1.2

/-! ## Polymorphic vertical conic-pair bound over any field `R` (in particular `ZMod q`) -/

def coeffV2 (R : Type) [Field R] (G : QuadricForm) : R :=
  q5Value G ![0, 0, 0, 1, 0]

def coeffV1 (R : Type) [Field R] (b : Fin 2 → R) (G : QuadricForm) : Polynomial R :=
  restrictLine5 ![b 0, b 1, 0, 0, 1] ![0, 0, 1, 0, 0] (pderiv 3 G)

def coeffV0 (R : Type) [Field R] (b : Fin 2 → R) (G : QuadricForm) : Polynomial R :=
  restrictLine5 ![b 0, b 1, 0, 0, 1] ![0, 0, 1, 0, 0] G

lemma coeffV1_degree {R : Type} [Field R] (b : Fin 2 → R) {G : QuadricForm}
    (hG : G.IsHomogeneous 2) : (coeffV1 R b G).natDegree ≤ 1 :=
  (line5_degree (pderiv 3 G) _ _).trans (hG.pderiv (i := 3)).totalDegree_le

lemma coeffV0_degree {R : Type} [Field R] (b : Fin 2 → R) {G : QuadricForm}
    (hG : G.IsHomogeneous 2) : (coeffV0 R b G).natDegree ≤ 2 :=
  (line5_degree G _ _).trans hG.totalDegree_le

lemma quadric_fiber_expand {R : Type} [Field R] (b : Fin 2 → R) {G : QuadricForm}
    (hG : G.IsHomogeneous 2) (u v : R) :
    q5Value G ![b 0, b 1, u, v, 1] =
      coeffV2 R G * v ^ 2 + (coeffV1 R b G).eval u * v + (coeffV0 R b G).eval u ∧
    q5Value (pderiv 3 G) ![b 0, b 1, u, v, 1] =
      2 * coeffV2 R G * v + (coeffV1 R b G).eval u ∧
    q5Value (pderiv 2 G) ![b 0, b 1, u, v, 1] =
      (Polynomial.derivative (coeffV1 R b G)).eval u * v +
        (Polynomial.derivative (coeffV0 R b G)).eval u := by
  have h0_eval : (coeffV0 R b G).eval u = q5Value G ![b 0, b 1, u, 0, 1] := by
    rw [coeffV0, line5_value]
    congr 1; ext i; fin_cases i <;> simp [along5]
  have h1_eval : (coeffV1 R b G).eval u = q5Value (pderiv 3 G) ![b 0, b 1, u, 0, 1] := by
    rw [coeffV1, line5_value]
    congr 1; ext i; fin_cases i <;> simp [along5]
  have hderiv_line (H : QuadricForm) :
      Polynomial.derivative (restrictLine5 ![b 0, b 1, (0 : R), 0, 1] ![0, 0, 1, 0, 0] H) =
        restrictLine5 ![b 0, b 1, 0, 0, 1] ![0, 0, 1, 0, 0] (pderiv 2 H) := by
    induction H using MvPolynomial.induction_on with
    | C a => simp [restrictLine5]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, map_add, map_mul, map_mul]
      fin_cases i <;> simp [restrictLine5, pderiv_X]
  have hd1_eval : (Polynomial.derivative (coeffV1 R b G)).eval u =
      q5Value (pderiv 2 (pderiv 3 G)) ![b 0, b 1, u, 0, 1] := by
    rw [coeffV1, hderiv_line, line5_value]
    congr 1; ext i; fin_cases i <;> simp [along5]
  have hd0_eval : (Polynomial.derivative (coeffV0 R b G)).eval u =
      q5Value (pderiv 2 G) ![b 0, b 1, u, 0, 1] := by
    rw [coeffV0, hderiv_line, line5_value]
    congr 1; ext i; fin_cases i <;> simp [along5]
  rw [h0_eval, h1_eval, hd1_eval, hd0_eval]
  unfold coeffV2 q5Value
  rw [G.as_sum]
  simp only [map_sum]
  have hsum3 {f₁ f₂ f₃ f₄ : (Fin 5 →₀ ℕ) → R}
      (h : ∀ m ∈ G.support, f₁ m = f₂ m + f₃ m + f₄ m) :
      ∑ m ∈ G.support, f₁ m =
        (∑ m ∈ G.support, f₂ m) + (∑ m ∈ G.support, f₃ m) + (∑ m ∈ G.support, f₄ m) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl h
  have hsum2 {f₁ f₂ f₃ : (Fin 5 →₀ ℕ) → R}
      (h : ∀ m ∈ G.support, f₁ m = f₂ m + f₃ m) :
      ∑ m ∈ G.support, f₁ m = (∑ m ∈ G.support, f₂ m) + (∑ m ∈ G.support, f₃ m) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl h
  have hfp (w : Vec5 R) (μ : Fin 5 →₀ ℕ) :
      μ.prod (fun i e => w i ^ e) =
        w 0 ^ μ 0 * w 1 ^ μ 1 * w 2 ^ μ 2 * w 3 ^ μ 3 * w 4 ^ μ 4 := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_five]
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_mul, sum_mul, hsum3]
    intro m hm
    have hdeg : m 0 + m 1 + m 2 + m 3 + m 4 = 2 := by
      have hd := hG.degree_eq_sum_deg_support hm
      rw [sum_subset (subset_univ m.support) (fun i _ hi =>
        Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_five] at hd
      exact hd.symm
    have hm_cases : ∀ a : ℕ, a ≤ 2 → (a = 0 ∨ a = 1 ∨ a = 2) := by omega
    simp only [pderiv_monomial, map_monomial, eval_monomial, Int.coe_castRingHom, hfp,
      Finsupp.tsub_apply, Finsupp.single_apply]
    rcases hm_cases (m 0) (by omega) with h0 | h0 | h0 <;>
    rcases hm_cases (m 1) (by omega) with h1 | h1 | h1 <;>
    rcases hm_cases (m 2) (by omega) with h2 | h2 | h2 <;>
    rcases hm_cases (m 3) (by omega) with h3 | h3 | h3 <;>
    rcases hm_cases (m 4) (by omega) with h4 | h4 | h4
    all_goals try omega
    all_goals
      rw [h0, h1, h2, h3, h4]
      simp
      try ring
  · rw [mul_sum, sum_mul, hsum2]
    intro m hm
    have hdeg : m 0 + m 1 + m 2 + m 3 + m 4 = 2 := by
      have hd := hG.degree_eq_sum_deg_support hm
      rw [sum_subset (subset_univ m.support) (fun i _ hi =>
        Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_five] at hd
      exact hd.symm
    have hm_cases : ∀ a : ℕ, a ≤ 2 → (a = 0 ∨ a = 1 ∨ a = 2) := by omega
    simp only [pderiv_monomial, map_monomial, eval_monomial, Int.coe_castRingHom, hfp,
      Finsupp.tsub_apply, Finsupp.single_apply]
    rcases hm_cases (m 0) (by omega) with h0 | h0 | h0 <;>
    rcases hm_cases (m 1) (by omega) with h1 | h1 | h1 <;>
    rcases hm_cases (m 2) (by omega) with h2 | h2 | h2 <;>
    rcases hm_cases (m 3) (by omega) with h3 | h3 | h3 <;>
    rcases hm_cases (m 4) (by omega) with h4 | h4 | h4
    all_goals try omega
    all_goals
      rw [h0, h1, h2, h3, h4]
      simp
      try (left; ring)
  · rw [sum_mul, hsum2]
    intro m hm
    have hdeg : m 0 + m 1 + m 2 + m 3 + m 4 = 2 := by
      have hd := hG.degree_eq_sum_deg_support hm
      rw [sum_subset (subset_univ m.support) (fun i _ hi =>
        Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_five] at hd
      exact hd.symm
    have hm_cases : ∀ a : ℕ, a ≤ 2 → (a = 0 ∨ a = 1 ∨ a = 2) := by omega
    simp only [pderiv_monomial, map_monomial, eval_monomial, Int.coe_castRingHom, hfp,
      Finsupp.tsub_apply, Finsupp.single_apply]
    rcases hm_cases (m 0) (by omega) with h0 | h0 | h0 <;>
    rcases hm_cases (m 1) (by omega) with h1 | h1 | h1 <;>
    rcases hm_cases (m 2) (by omega) with h2 | h2 | h2 <;>
    rcases hm_cases (m 3) (by omega) with h3 | h3 | h3 <;>
    rcases hm_cases (m 4) (by omega) with h4 | h4 | h4
    all_goals try omega
    all_goals
      rw [h0, h1, h2, h3, h4]
      simp

lemma quadric_fiber_eq_zero_iff {R : Type} [Field R] (b : Fin 2 → R)
    {G : QuadricForm} (hG : G.IsHomogeneous 2) :
    (coeffV2 R G = 0 ∧ coeffV1 R b G = 0 ∧ coeffV0 R b G = 0) →
      ∀ u v : R, q5Value (pderiv 2 G) ![b 0, b 1, u, v, 1] = 0 ∧
        q5Value (pderiv 3 G) ![b 0, b 1, u, v, 1] = 0 := by
  rintro ⟨ha, hb1, hb0⟩ u v
  obtain ⟨_, e3, e2⟩ := quadric_fiber_expand b hG u v
  simp [e2, e3, ha, hb1, hb0]

lemma common_section_kills_minor {R : Type} [Field R] (b : Fin 2 → R)
    {Q₁ Q₂ : QuadricForm} (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    (H : Polynomial R)
    (he1 : Polynomial.C (coeffV2 R Q₁) * H ^ 2 + coeffV1 R b Q₁ * H + coeffV0 R b Q₁ = 0)
    (he2 : Polynomial.C (coeffV2 R Q₂) * H ^ 2 + coeffV1 R b Q₂ * H + coeffV0 R b Q₂ = 0)
    (u : R) :
    q5Value (jacMinorPoly Q₁ Q₂ 2 3) ![b 0, b 1, u, H.eval u, 1] = 0 := by
  obtain ⟨_, g13, g12⟩ := quadric_fiber_expand b h₁ u (H.eval u)
  obtain ⟨_, g23, g22⟩ := quadric_fiber_expand b h₂ u (H.eval u)
  have he1' : Polynomial.C (coeffV2 R Q₁) * (H * H) + coeffV1 R b Q₁ * H + coeffV0 R b Q₁ = 0 := by
    simpa [sq] using he1
  have he2' : Polynomial.C (coeffV2 R Q₂) * (H * H) + coeffV1 R b Q₂ * H + coeffV0 R b Q₂ = 0 := by
    simpa [sq] using he2
  have hd1 := congrArg (fun P => (Polynomial.derivative P).eval u) he1'
  have hd2 := congrArg (fun P => (Polynomial.derivative P).eval u) he2'
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_zero, zero_mul, zero_add, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero] at hd1 hd2
  rw [q5Value_jacMinorPoly, g12, g13, g22, g23]
  linear_combination (2 * coeffV2 R Q₂ * H.eval u + (coeffV1 R b Q₂).eval u) * hd1 -
    (2 * coeffV2 R Q₁ * H.eval u + (coeffV1 R b Q₁).eval u) * hd2

private lemma poly_prime_of_natDegree_one {R : Type} [Field R] {P : Polynomial R}
    (h : P.natDegree = 1) : Prime P := by
  have hd : P.degree = 1 := by
    rw [Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at h), h, Nat.cast_one]
  exact (Polynomial.irreducible_of_degree_eq_one hd).prime

private lemma vertical_fixed_u_card {R : Type} [Field R] [DecidableEq R]
    (b : Fin 2 → R) {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (u : R)
    {S : Finset (R × R)}
    (hS : ∀ p ∈ S, p.1 = u ∧
      q5Value Q₁ ![b 0, b 1, p.1, p.2, 1] = 0 ∧
      q5Value Q₂ ![b 0, b 1, p.1, p.2, 1] = 0 ∧
      q5Value (jacMinorPoly Q₁ Q₂ 2 3) ![b 0, b 1, p.1, p.2, 1] ≠ 0) :
    #S ≤ 2 := by
  by_cases hSe : S = ∅
  · simp [hSe]
  obtain ⟨p0, hp0⟩ := nonempty_iff_ne_empty.mpr hSe
  obtain ⟨rfl, h10, h20, hm0⟩ := hS p0 hp0
  let P₁ : Polynomial R := restrictLine5 ![b 0, b 1, p0.1, 0, 1] ![0, 0, 0, 1, 0] Q₁
  let P₂ : Polynomial R := restrictLine5 ![b 0, b 1, p0.1, 0, 1] ![0, 0, 0, 1, 0] Q₂
  have hP_eval (G : QuadricForm) (v : R) :
      (restrictLine5 ![b 0, b 1, p0.1, 0, 1] ![0, 0, 0, 1, 0] G).eval v =
        q5Value G ![b 0, b 1, p0.1, v, 1] := by
    rw [line5_value]
    congr 1; ext i; fin_cases i <;> simp [along5]
  have hP_deriv (G : QuadricForm) (v : R) :
      (Polynomial.derivative
        (restrictLine5 ![b 0, b 1, p0.1, 0, 1] ![0, 0, 0, 1, 0] G)).eval v =
        q5Value (pderiv 3 G) ![b 0, b 1, p0.1, v, 1] := by
    have hd : Polynomial.derivative
        (restrictLine5 ![b 0, b 1, p0.1, 0, 1] ![0, 0, 0, 1, 0] G) =
        restrictLine5 ![b 0, b 1, p0.1, 0, 1] ![0, 0, 0, 1, 0] (pderiv 3 G) := by
      induction G using MvPolynomial.induction_on with
      | C a => simp [restrictLine5]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, map_add, map_mul, map_mul]
        fin_cases i <;> simp [restrictLine5, pderiv_X]
    rw [hd, hP_eval]
  have hne : P₁ ≠ 0 ∨ P₂ ≠ 0 := by
    by_contra! hboth
    apply hm0
    rw [q5Value_jacMinorPoly, ← hP_deriv Q₁ p0.2, ← hP_deriv Q₂ p0.2]
    change _ * (Polynomial.derivative P₂).eval p0.2 -
      (Polynomial.derivative P₁).eval p0.2 * _ = 0
    simp [hboth.1, hboth.2]
  have hinj : Set.InjOn Prod.snd (S : Set (R × R)) := by
    intro x hx y hy he
    exact Prod.ext ((hS x hx).1.trans (hS y hy).1.symm) he
  rw [← card_image_of_injOn hinj]
  rcases hne with hP1 | hP2
  · have hdeg : P₁.natDegree ≤ 2 := (line5_degree Q₁ _ _).trans h₁.totalDegree_le
    refine (Polynomial.card_le_degree_of_subset_roots fun v hv => ?_).trans hdeg
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    rw [Polynomial.mem_roots hP1, Polynomial.IsRoot, hP_eval, ← (hS p hp).1]
    exact (hS p hp).2.1
  · have hdeg : P₂.natDegree ≤ 2 := (line5_degree Q₂ _ _).trans h₂.totalDegree_le
    refine (Polynomial.card_le_degree_of_subset_roots fun v hv => ?_).trans hdeg
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    rw [Polynomial.mem_roots hP2, Polynomial.IsRoot, hP_eval, ← (hS p hp).1]
    exact (hS p hp).2.2.1

private lemma vertical_conics_main_sub {R : Type} [Field R] [DecidableEq R]
    (b : Fin 2 → R) {S : Finset (R × R)} (p1 : R × R) (hp1S : p1 ∈ S)
    (Q_a Q_b : QuadricForm)
    (ha_hom : Q_a.IsHomogeneous 2) (hb_hom : Q_b.IsHomogeneous 2)
    (hαa : coeffV2 R Q_a ≠ 0)
    (hSa : ∀ p ∈ S, q5Value Q_a ![b 0, b 1, p.1, p.2, 1] = 0 ∧
      q5Value Q_b ![b 0, b 1, p.1, p.2, 1] = 0 ∧
      q5Value (jacMinorPoly Q_a Q_b 2 3) ![b 0, b 1, p.1, p.2, 1] ≠ 0)
    (hBa0 : Polynomial.C (coeffV2 R Q_b) * coeffV1 R b Q_a -
      Polynomial.C (coeffV2 R Q_a) * coeffV1 R b Q_b ≠ 0)
    (hBa_u1 : (Polynomial.C (coeffV2 R Q_b) * coeffV1 R b Q_a -
      Polynomial.C (coeffV2 R Q_a) * coeffV1 R b Q_b).eval p1.1 ≠ 0) :
    #((S.image Prod.fst).filter fun u =>
      (Polynomial.C (coeffV2 R Q_b) * coeffV1 R b Q_a -
        Polynomial.C (coeffV2 R Q_a) * coeffV1 R b Q_b).eval u ≠ 0) ≤ 4 := by
  let αa := coeffV2 R Q_a
  let αb := coeffV2 R Q_b
  let βa := coeffV1 R b Q_a
  let βb := coeffV1 R b Q_b
  let γa := coeffV0 R b Q_a
  let γb := coeffV0 R b Q_b
  let Ba := Polynomial.C αb * βa - Polynomial.C αa * βb
  let Γa := Polynomial.C αb * γa - Polynomial.C αa * γb
  have hdβa : βa.natDegree ≤ 1 := coeffV1_degree b ha_hom
  have hdβb : βb.natDegree ≤ 1 := coeffV1_degree b hb_hom
  have hdγa : γa.natDegree ≤ 2 := coeffV0_degree b ha_hom
  have hdγb : γb.natDegree ≤ 2 := coeffV0_degree b hb_hom
  have hdBa : Ba.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hdβa
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hdβb
  have hdΓa : Γa.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hdγa
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hdγb
  let D : Polynomial R := Polynomial.C αa * Γa ^ 2 - βa * Γa * Ba + γa * Ba ^ 2
  have hD_deg : D.natDegree ≤ 4 := by
    have h1 : (Polynomial.C αa * Γa ^ 2).natDegree ≤ 4 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      exact Polynomial.natDegree_pow_le.trans (by omega)
    have h2 : (βa * Γa * Ba).natDegree ≤ 4 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      have h12 : (βa * Γa).natDegree ≤ 3 := Polynomial.natDegree_mul_le.trans (by omega)
      omega
    have h3 : (γa * Ba ^ 2).natDegree ≤ 4 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      have hB2 : (Ba ^ 2).natDegree ≤ 2 := Polynomial.natDegree_pow_le.trans (by omega)
      omega
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)) h3)
  have hlin_a (p : R × R) (hp : p ∈ S) : Ba.eval p.1 * p.2 + Γa.eval p.1 = 0 := by
    obtain ⟨eq1, _, _⟩ := quadric_fiber_expand b ha_hom p.1 p.2
    obtain ⟨eq2, _, _⟩ := quadric_fiber_expand b hb_hom p.1 p.2
    have h1p := (hSa p hp).1
    have h2p := (hSa p hp).2.1
    rw [eq1] at h1p; rw [eq2] at h2p
    simp only [Ba, Γa, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination αb * h1p - αa * h2p
  have hD_ne : D ≠ 0 := by
    intro hD0
    have hBa0' : Ba ≠ 0 := hBa0
    have hexH : ∃ H : Polynomial R, Γa = -Ba * H := by
      by_cases hdB0 : Ba.natDegree = 0
      · let c0 := Ba.coeff 0
        have hBC : Ba = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero hdB0
        have hc0 : c0 ≠ 0 := fun h0 => hBa0' (hBC.trans (by rw [h0, map_zero]))
        refine ⟨-(Polynomial.C c0⁻¹ * Γa), ?_⟩
        rw [hBC, mul_neg, neg_mul, neg_neg, ← mul_assoc, ← Polynomial.C_mul,
          mul_inv_cancel₀ hc0, Polynomial.C_1, one_mul]
      · have hdB1 : Ba.natDegree = 1 := by omega
        have hprB : Prime Ba := poly_prime_of_natDegree_one hdB1
        have hdvd_sq : Ba ∣ Polynomial.C αa * Γa ^ 2 := by
          refine ⟨βa * Γa - γa * Ba, ?_⟩
          linear_combination hD0
        have hdvd_C : ¬ Ba ∣ Polynomial.C αa := by
          intro hd
          have := Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr hαa)
          rw [Polynomial.natDegree_C] at this
          omega
        have hdvd_G2 : Ba ∣ Γa ^ 2 := (hprB.dvd_or_dvd hdvd_sq).resolve_left hdvd_C
        rw [sq] at hdvd_G2
        obtain ⟨K, hK⟩ := (hprB.dvd_or_dvd hdvd_G2).elim id id
        exact ⟨-K, by rw [hK]; ring⟩
    obtain ⟨H, hΓH⟩ := hexH
    have he_a : Polynomial.C αa * H ^ 2 + βa * H + γa = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hBa0')
      rw [mul_zero]
      have hid : Ba ^ 2 * (Polynomial.C αa * H ^ 2 + βa * H + γa) - D = 0 := by
        dsimp only [D]; rw [hΓH]; ring
      linear_combination hD0 + hid
    have he_b : Polynomial.C αb * H ^ 2 + βb * H + γb = 0 := by
      apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hαa)
      rw [mul_zero]
      have hBH : Ba * H + Γa = 0 := by rw [hΓH]; ring
      have hid : Polynomial.C αa * (Polynomial.C αb * H ^ 2 + βb * H + γb) -
          (Polynomial.C αb * (Polynomial.C αa * H ^ 2 + βa * H + γa) - (Ba * H + Γa)) = 0 := by
        dsimp only [Ba, Γa]; ring
      linear_combination Polynomial.C αb * he_a - hBH + hid
    have hv1 : p1.2 = H.eval p1.1 := by
      have hl := hlin_a p1 hp1S
      rw [hΓH, Polynomial.eval_mul, Polynomial.eval_neg] at hl
      have hl' : Ba.eval p1.1 * (p1.2 - H.eval p1.1) = 0 := by linear_combination hl
      exact sub_eq_zero.mp ((mul_eq_zero.mp hl').resolve_left hBa_u1)
    have hm_zero := common_section_kills_minor b ha_hom hb_hom H he_a he_b p1.1
    rw [← hv1] at hm_zero
    exact (hSa p1 hp1S).2.2 hm_zero
  refine (Polynomial.card_le_degree_of_subset_roots (p := D) fun u hu => ?_).trans hD_deg
  obtain ⟨huU, _⟩ := mem_filter.mp hu
  obtain ⟨p, hp, rfl⟩ := mem_image.mp huU
  obtain ⟨eq1, _, _⟩ := quadric_fiber_expand b ha_hom p.1 p.2
  have h1p := (hSa p hp).1
  rw [eq1] at h1p
  have hl := hlin_a p hp
  rw [Polynomial.mem_roots hD_ne, Polynomial.IsRoot]
  simp only [D, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C]
  linear_combination (Ba.eval p.1) ^ 2 * h1p -
    (αa * (Ba.eval p.1 * p.2 - Γa.eval p.1) + βa.eval p.1 * Ba.eval p.1) * hl

private lemma vertical_conics_card {R : Type} [Field R] [DecidableEq R]
    (b : Fin 2 → R) {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    {S : Finset (R × R)}
    (hS : ∀ p ∈ S, q5Value Q₁ ![b 0, b 1, p.1, p.2, 1] = 0 ∧
      q5Value Q₂ ![b 0, b 1, p.1, p.2, 1] = 0 ∧
      q5Value (jacMinorPoly Q₁ Q₂ 2 3) ![b 0, b 1, p.1, p.2, 1] ≠ 0) :
    #S ≤ 10 := by
  by_cases hSe : S = ∅
  · simp [hSe]
  obtain ⟨p0, hp0⟩ := nonempty_iff_ne_empty.mpr hSe
  have hbase_le : #(S.image Prod.fst) ≤ 5 → #S ≤ 10 := by
    intro hub
    rw [show 10 = 2 * 5 by decide]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 hub)
    apply card_le_mul_card_image
    intro u _
    exact vertical_fixed_u_card b h₁ h₂ u fun p hp => by
      obtain ⟨hpS, hpu⟩ := mem_filter.mp hp
      exact ⟨hpu, hS p hpS⟩
  apply hbase_le
  let α₁ := coeffV2 R Q₁
  let α₂ := coeffV2 R Q₂
  let β₁ := coeffV1 R b Q₁
  let β₂ := coeffV1 R b Q₂
  let γ₁ := coeffV0 R b Q₁
  let γ₂ := coeffV0 R b Q₂
  have hdβ1 : β₁.natDegree ≤ 1 := coeffV1_degree b h₁
  have hdβ2 : β₂.natDegree ≤ 1 := coeffV1_degree b h₂
  have hdγ1 : γ₁.natDegree ≤ 2 := coeffV0_degree b h₁
  have hdγ2 : γ₂.natDegree ≤ 2 := coeffV0_degree b h₂
  have hnot_prop (μ₁ μ₂ : R) (hμ : μ₁ ≠ 0 ∨ μ₂ ≠ 0) :
      ¬ (μ₁ * α₁ + μ₂ * α₂ = 0 ∧
        Polynomial.C μ₁ * β₁ + Polynomial.C μ₂ * β₂ = 0 ∧
        Polynomial.C μ₁ * γ₁ + Polynomial.C μ₂ * γ₂ = 0) := by
    rintro ⟨ha, hb_eq, hc_eq⟩
    obtain ⟨_, g13, g12⟩ := quadric_fiber_expand b h₁ p0.1 p0.2
    obtain ⟨_, g23, g22⟩ := quadric_fiber_expand b h₂ p0.1 p0.2
    have hb_ev := congrArg (Polynomial.eval p0.1) hb_eq
    have hb_der := congrArg (fun P => (Polynomial.derivative P).eval p0.1) hb_eq
    have hc_der := congrArg (fun P => (Polynomial.derivative P).eval p0.1) hc_eq
    simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero, Polynomial.derivative_zero] at hb_ev hb_der hc_der
    have hrel3 : μ₁ * q5Value (pderiv 3 Q₁) ![b 0, b 1, p0.1, p0.2, 1] +
        μ₂ * q5Value (pderiv 3 Q₂) ![b 0, b 1, p0.1, p0.2, 1] = 0 := by
      rw [g13, g23]
      change μ₁ * (2 * α₁ * p0.2 + β₁.eval p0.1) + μ₂ * (2 * α₂ * p0.2 + β₂.eval p0.1) = 0
      linear_combination 2 * p0.2 * ha + hb_ev
    have hrel2 : μ₁ * q5Value (pderiv 2 Q₁) ![b 0, b 1, p0.1, p0.2, 1] +
        μ₂ * q5Value (pderiv 2 Q₂) ![b 0, b 1, p0.1, p0.2, 1] = 0 := by
      rw [g12, g22]
      change μ₁ * ((Polynomial.derivative β₁).eval p0.1 * p0.2 +
          (Polynomial.derivative γ₁).eval p0.1) +
        μ₂ * ((Polynomial.derivative β₂).eval p0.1 * p0.2 +
          (Polynomial.derivative γ₂).eval p0.1) = 0
      linear_combination p0.2 * hb_der + hc_der
    apply (hS p0 hp0).2.2
    rw [q5Value_jacMinorPoly]
    rcases hμ with h1 | h2
    · apply mul_left_cancel₀ h1
      linear_combination q5Value (pderiv 3 Q₂) ![b 0, b 1, p0.1, p0.2, 1] * hrel2 -
        q5Value (pderiv 2 Q₂) ![b 0, b 1, p0.1, p0.2, 1] * hrel3
    · apply mul_left_cancel₀ h2
      linear_combination -q5Value (pderiv 3 Q₁) ![b 0, b 1, p0.1, p0.2, 1] * hrel2 +
        q5Value (pderiv 2 Q₁) ![b 0, b 1, p0.1, p0.2, 1] * hrel3
  by_cases hα : α₁ = 0 ∧ α₂ = 0
  · let D : Polynomial R := β₁ * γ₂ - β₂ * γ₁
    have hD_deg : D.natDegree ≤ 3 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_mul_le.trans (by omega)
      · exact Polynomial.natDegree_mul_le.trans (by omega)
    have hD_ne : D ≠ 0 := by
      intro hD0
      have hbg : β₁ * γ₂ = β₂ * γ₁ := sub_eq_zero.mp hD0
      by_cases hb10 : β₁ = 0
      · by_cases hb20 : β₂ = 0
        · obtain ⟨_, g13, _⟩ := quadric_fiber_expand b h₁ p0.1 p0.2
          obtain ⟨_, g23, _⟩ := quadric_fiber_expand b h₂ p0.1 p0.2
          apply (hS p0 hp0).2.2
          rw [q5Value_jacMinorPoly, g13, g23]
          simp [α₁, α₂, β₁, β₂, hα.1, hα.2, hb10, hb20]
        · rw [hb10, zero_mul] at hbg
          have hg10 : γ₁ = 0 := (mul_eq_zero.mp hbg.symm).resolve_left hb20
          exact hnot_prop 1 0 (Or.inl one_ne_zero) ⟨by simp [hα.1], by simp [hb10], by simp [hg10]⟩
      · by_cases hd1_0 : β₁.natDegree = 0
        · have hb1C := Polynomial.eq_C_of_natDegree_eq_zero hd1_0
          have hc0 : β₁.coeff 0 ≠ 0 := fun h0 => hb10 (hb1C.trans (by rw [h0, map_zero]))
          by_cases hd2_0 : β₂.natDegree = 0
          · have hb2C := Polynomial.eq_C_of_natDegree_eq_zero hd2_0
            have hγ_rel : Polynomial.C (β₂.coeff 0) * γ₁ +
                Polynomial.C (-β₁.coeff 0) * γ₂ = 0 := by
              rw [hb1C, hb2C] at hbg
              rw [map_neg]
              linear_combination -hbg
            exact hnot_prop (β₂.coeff 0) (-β₁.coeff 0) (Or.inr (neg_ne_zero.mpr hc0))
              ⟨by simp [hα.1, hα.2],
                by rw [hb1C, hb2C, map_neg]; simp only [Polynomial.coeff_C_zero]; ring, hγ_rel⟩
          · have hd2_1 : β₂.natDegree = 1 := by omega
            have hpr2 : Prime β₂ := poly_prime_of_natDegree_one hd2_1
            have hdvd : β₂ ∣ γ₂ := by
              have h1 : β₂ ∣ β₁ * γ₂ := ⟨γ₁, hbg⟩
              rcases hpr2.dvd_or_dvd h1 with h21 | h2g
              · exfalso
                have := Polynomial.natDegree_le_of_dvd h21 hb10
                omega
              · exact h2g
            obtain ⟨K, hK⟩ := hdvd
            have hg2' : γ₂ = -β₂ * (-K) := by rw [hK]; ring
            have hg1' : γ₁ = -β₁ * (-K) := by
              have hb20 : β₂ ≠ 0 := by
                intro h; rw [h, Polynomial.natDegree_zero] at hd2_1; omega
              apply mul_left_cancel₀ hb20
              rw [← hbg, hK]
              ring
            have he1 : Polynomial.C α₁ * (-K) ^ 2 + β₁ * (-K) + γ₁ = 0 := by
              rw [hα.1, hg1']; simp
            have he2 : Polynomial.C α₂ * (-K) ^ 2 + β₂ * (-K) + γ₂ = 0 := by
              rw [hα.2, hg2']; simp
            obtain ⟨eq10, g13, _⟩ := quadric_fiber_expand b h₁ p0.1 p0.2
            obtain ⟨eq20, g23, _⟩ := quadric_fiber_expand b h₂ p0.1 p0.2
            have hv_eq : p0.2 = (-K).eval p0.1 := by
              have h1v : β₁.eval p0.1 * (p0.2 - (-K).eval p0.1) = 0 := by
                have e := (hS p0 hp0).1
                rw [eq10, show coeffV2 R Q₁ = α₁ from rfl, show coeffV1 R b Q₁ = β₁ from rfl,
                  show coeffV0 R b Q₁ = γ₁ from rfl, hα.1, hg1'] at e
                simp only [zero_mul, zero_add, Polynomial.eval_mul, Polynomial.eval_neg] at e
                rw [Polynomial.eval_neg]
                linear_combination e
              have hb1_ne : β₁.eval p0.1 ≠ 0 := by rw [hb1C, Polynomial.eval_C]; exact hc0
              exact sub_eq_zero.mp ((mul_eq_zero.mp h1v).resolve_left hb1_ne)
            have hm_zero := common_section_kills_minor b h₁ h₂ (-K) he1 he2 p0.1
            rw [← hv_eq] at hm_zero
            exact (hS p0 hp0).2.2 hm_zero
        · have hd1_1 : β₁.natDegree = 1 := by omega
          have hpr1 : Prime β₁ := poly_prime_of_natDegree_one hd1_1
          by_cases hdvd2 : β₁ ∣ β₂
          · obtain ⟨c, hc⟩ := hdvd2
            have hc0 : c ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hc
              rw [hc, zero_mul] at hbg
              have hg20 : γ₂ = 0 := (mul_eq_zero.mp hbg).resolve_left hb10
              exact hnot_prop 0 1 (Or.inr one_ne_zero)
                ⟨by simp [hα.2], by simp [hc], by simp [hg20]⟩
            have hdc : c.natDegree = 0 := by
              have hm := Polynomial.natDegree_mul hb10 hc0
              rw [← hc, hd1_1] at hm
              omega
            have hcC := Polynomial.eq_C_of_natDegree_eq_zero hdc
            have hγ_rel : Polynomial.C (c.coeff 0) * γ₁ + Polynomial.C (-1) * γ₂ = 0 := by
              have h1 : β₁ * (Polynomial.C (c.coeff 0) * γ₁ + Polynomial.C (-1) * γ₂) = 0 := by
                rw [hc, hcC] at hbg
                rw [map_neg, map_one]
                linear_combination -hbg
              exact (mul_eq_zero.mp h1).resolve_left hb10
            exact hnot_prop (c.coeff 0) (-1) (Or.inr (neg_ne_zero.mpr one_ne_zero))
              ⟨by simp [hα.1, hα.2],
                by rw [hc, hcC, map_neg, map_one]; simp only [Polynomial.coeff_C_zero]; ring,
                hγ_rel⟩
          · have hdvd1 : β₁ ∣ γ₁ := by
              have h1 : β₁ ∣ β₂ * γ₁ := ⟨γ₂, hbg.symm⟩
              exact (hpr1.dvd_or_dvd h1).resolve_left hdvd2
            obtain ⟨K, hK⟩ := hdvd1
            have hg2' : γ₂ = -β₂ * (-K) := by
              apply mul_left_cancel₀ hb10
              rw [hbg, hK]
              ring
            have hg1' : γ₁ = -β₁ * (-K) := by rw [hK]; ring
            have he1 : Polynomial.C α₁ * (-K) ^ 2 + β₁ * (-K) + γ₁ = 0 := by
              rw [hα.1, hg1']; simp
            have he2 : Polynomial.C α₂ * (-K) ^ 2 + β₂ * (-K) + γ₂ = 0 := by
              rw [hα.2, hg2']; simp
            obtain ⟨eq10, g13, _⟩ := quadric_fiber_expand b h₁ p0.1 p0.2
            obtain ⟨eq20, g23, _⟩ := quadric_fiber_expand b h₂ p0.1 p0.2
            have hv_eq : p0.2 = (-K).eval p0.1 := by
              have h1v : β₁.eval p0.1 * (p0.2 - (-K).eval p0.1) = 0 := by
                have e := (hS p0 hp0).1
                rw [eq10, show coeffV2 R Q₁ = α₁ from rfl, show coeffV1 R b Q₁ = β₁ from rfl,
                  show coeffV0 R b Q₁ = γ₁ from rfl, hα.1, hg1'] at e
                simp only [zero_mul, zero_add, Polynomial.eval_mul, Polynomial.eval_neg] at e
                rw [Polynomial.eval_neg]
                linear_combination e
              have h2v : β₂.eval p0.1 * (p0.2 - (-K).eval p0.1) = 0 := by
                have e := (hS p0 hp0).2.1
                rw [eq20, show coeffV2 R Q₂ = α₂ from rfl, show coeffV1 R b Q₂ = β₂ from rfl,
                  show coeffV0 R b Q₂ = γ₂ from rfl, hα.2, hg2'] at e
                simp only [zero_mul, zero_add, Polynomial.eval_mul, Polynomial.eval_neg] at e
                rw [Polynomial.eval_neg]
                linear_combination e
              by_cases hb1_ev : β₁.eval p0.1 ≠ 0
              · exact sub_eq_zero.mp ((mul_eq_zero.mp h1v).resolve_left hb1_ev)
              · push Not at hb1_ev
                have hb2_ev : β₂.eval p0.1 ≠ 0 := by
                  intro hb2_0
                  apply (hS p0 hp0).2.2
                  rw [q5Value_jacMinorPoly, g13, g23]
                  simp [α₁, α₂, β₁, β₂, hα.1, hα.2, hb1_ev, hb2_0]
                exact sub_eq_zero.mp ((mul_eq_zero.mp h2v).resolve_left hb2_ev)
            have hm_zero := common_section_kills_minor b h₁ h₂ (-K) he1 he2 p0.1
            rw [← hv_eq] at hm_zero
            exact (hS p0 hp0).2.2 hm_zero
    refine ((Polynomial.card_le_degree_of_subset_roots (p := D) fun u hu => ?_).trans hD_deg).trans
      (by decide)
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    obtain ⟨eq1, _, _⟩ := quadric_fiber_expand b h₁ p.1 p.2
    obtain ⟨eq2, _, _⟩ := quadric_fiber_expand b h₂ p.1 p.2
    have h1p := (hS p hp).1
    have h2p := (hS p hp).2.1
    rw [eq1, show coeffV2 R Q₁ = α₁ from rfl, show coeffV1 R b Q₁ = β₁ from rfl,
      show coeffV0 R b Q₁ = γ₁ from rfl, hα.1, zero_mul, zero_add] at h1p
    rw [eq2, show coeffV2 R Q₂ = α₂ from rfl, show coeffV1 R b Q₂ = β₂ from rfl,
      show coeffV0 R b Q₂ = γ₂ from rfl, hα.2, zero_mul, zero_add] at h2p
    rw [Polynomial.mem_roots hD_ne, Polynomial.IsRoot]
    simp only [D, Polynomial.eval_sub, Polynomial.eval_mul]
    linear_combination β₁.eval p.1 * h2p - β₂.eval p.1 * h1p
  · have hα_ne : α₁ ≠ 0 ∨ α₂ ≠ 0 := by tauto
    let B : Polynomial R := Polynomial.C α₂ * β₁ - Polynomial.C α₁ * β₂
    let Γ : Polynomial R := Polynomial.C α₂ * γ₁ - Polynomial.C α₁ * γ₂
    have hdB : B.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_C_mul_le _ _ |>.trans hdβ1
      · exact Polynomial.natDegree_C_mul_le _ _ |>.trans hdβ2
    have hdΓ : Γ.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_C_mul_le _ _ |>.trans hdγ1
      · exact Polynomial.natDegree_C_mul_le _ _ |>.trans hdγ2
    have hlin_rel (p : R × R) (hp : p ∈ S) : B.eval p.1 * p.2 + Γ.eval p.1 = 0 := by
      obtain ⟨eq1, _, _⟩ := quadric_fiber_expand b h₁ p.1 p.2
      obtain ⟨eq2, _, _⟩ := quadric_fiber_expand b h₂ p.1 p.2
      have h1p := (hS p hp).1
      have h2p := (hS p hp).2.1
      rw [eq1] at h1p
      rw [eq2] at h2p
      simp only [B, Γ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      linear_combination α₂ * h1p - α₁ * h2p
    by_cases hB0 : B = 0
    · have hΓ_ne : Γ ≠ 0 := by
        intro hΓ0
        exact hnot_prop α₂ (-α₁)
          (by rcases hα_ne with h1 | h2; exact Or.inr (neg_ne_zero.mpr h1); exact Or.inl h2)
          ⟨by ring, by simpa [B, sub_eq_add_neg] using hB0,
            by simpa [Γ, sub_eq_add_neg] using hΓ0⟩
      refine ((Polynomial.card_le_degree_of_subset_roots (p := Γ) fun u hu => ?_).trans
        hdΓ).trans (by decide)
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      have hr := hlin_rel p hp
      rw [hB0, Polynomial.eval_zero, zero_mul, zero_add] at hr
      exact (Polynomial.mem_roots hΓ_ne).mpr hr
    · let U := S.image Prod.fst
      let U₀ := U.filter fun u => B.eval u = 0
      let U₁ := U.filter fun u => B.eval u ≠ 0
      have hU_split : #U = #U₀ + #U₁ :=
        (U.card_filter_add_card_filter_not (fun u => B.eval u = 0)).symm
      have hU0_le : #U₀ ≤ 1 := by
        refine (Polynomial.card_le_degree_of_subset_roots (p := B) fun u hu => ?_).trans hdB
        exact (Polynomial.mem_roots hB0).mpr (mem_filter.mp hu).2
      have hU1_le : #U₁ ≤ 4 := by
        by_cases hU1e : U₁ = ∅
        · simp [hU1e]
        obtain ⟨u1, hu1⟩ := nonempty_iff_ne_empty.mpr hU1e
        obtain ⟨hu1U, hBu1_ne⟩ := mem_filter.mp hu1
        obtain ⟨p1, hp1S, rfl⟩ := mem_image.mp hu1U
        rcases hα_ne with h1 | h2
        · exact vertical_conics_main_sub b p1 hp1S Q₁ Q₂ h₁ h₂ h1 hS hB0 hBu1_ne
        · have hBa0_2 : Polynomial.C (coeffV2 R Q₁) * coeffV1 R b Q₂ -
              Polynomial.C (coeffV2 R Q₂) * coeffV1 R b Q₁ ≠ 0 := by
            intro h0
            exact hB0 (sub_eq_zero.mpr (sub_eq_zero.mp h0).symm)
          have hswap_eval (u : R) :
              (Polynomial.C (coeffV2 R Q₁) * coeffV1 R b Q₂ -
                Polynomial.C (coeffV2 R Q₂) * coeffV1 R b Q₁).eval u ≠ 0 ↔ B.eval u ≠ 0 := by
            refine not_congr ⟨fun h0 => ?_, fun h0 => ?_⟩
            · rw [Polynomial.eval_sub] at h0 ⊢
              exact sub_eq_zero.mpr (sub_eq_zero.mp h0).symm
            · rw [Polynomial.eval_sub] at h0 ⊢
              exact sub_eq_zero.mpr (sub_eq_zero.mp h0).symm
          have hfilt_eq : ((S.image Prod.fst).filter fun u =>
              (Polynomial.C (coeffV2 R Q₁) * coeffV1 R b Q₂ -
                Polynomial.C (coeffV2 R Q₂) * coeffV1 R b Q₁).eval u ≠ 0) = U₁ := by
            ext u
            simp only [U₁, U, mem_filter, hswap_eval]
          rw [← hfilt_eq]
          refine vertical_conics_main_sub b p1 hp1S Q₂ Q₁ h₂ h₁ h2
            (fun p hp => ⟨(hS p hp).2.1, (hS p hp).1, ?_⟩)
            hBa0_2 ((hswap_eval p1.1).mpr hBu1_ne)
          intro h0
          apply (hS p hp).2.2
          rw [q5Value_jacMinorPoly] at h0 ⊢
          linear_combination -h0
      change #U ≤ 5
      omega

def forget5 {R : Type} (u : Vec5 R) : Fin 2 → R :=
  fun i => u (ax5 i)

lemma projection5_card {R : Type} [Field R] [DecidableEq R]
    {Q₁ Q₂ : QuadricForm} (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    {s : Finset Point5}
    (hs : ∀ x ∈ s, (x 4 : R) ≠ 0 ∧ OnDP4 Q₁ Q₂ x ∧
      (eval x (jacMinorPoly Q₁ Q₂ 2 3) : R) ≠ 0) :
    #(s.image fun x => frame5 x R) ≤ 10 * #(s.image fun x => planeImage5 x R) := by
  apply card_le_mul_card_image_of_maps_to (f := forget5)
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    refine mem_image.mpr ⟨x, hx, ?_⟩
    ext i
    fin_cases i <;> rfl
  intro b _
  let F_b := (s.image fun x => frame5 x R).filter fun u => forget5 u = b
  let π23 (u : Vec5 R) : R × R := (u 2, u 3)
  have hu_props (u : Vec5 R) (hu : u ∈ F_b) :
      u 4 = 1 ∧ forget5 u = b ∧
        q5Value Q₁ u = 0 ∧ q5Value Q₂ u = 0 ∧
        q5Value (jacMinorPoly Q₁ Q₂ 2 3) u ≠ 0 := by
    obtain ⟨hu_im, hfb⟩ := mem_filter.mp hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu_im
    obtain ⟨hw, hon, hmin⟩ := hs x hx
    refine ⟨frame5_last x R hw, hfb, frame5_zero h₁ R hon.1, frame5_zero h₂ R hon.2, ?_⟩
    rw [cast_scale5 (jacMinorPoly_isHomogeneous h₁ h₂ 2 3)]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hw)) hmin
  have hinj : Set.InjOn π23 F_b := by
    intro u₁ hu₁ u₂ hu₂ he
    obtain ⟨h4₁, hfb₁, _⟩ := hu_props u₁ hu₁
    obtain ⟨h4₂, hfb₂, _⟩ := hu_props u₂ hu₂
    ext i
    fin_cases i
    · exact (congrFun hfb₁ 0).trans (congrFun hfb₂ 0).symm
    · exact (congrFun hfb₁ 1).trans (congrFun hfb₂ 1).symm
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
    · exact h4₁.trans h4₂.symm
  change #F_b ≤ 10
  rw [← card_image_of_injOn hinj]
  refine vertical_conics_card b h₁ h₂ fun p hp => ?_
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
  obtain ⟨h4, hfb, hq1, hq2, hqm⟩ := hu_props u hu
  have hu_eq : ![b 0, b 1, u 2, u 3, 1] = u := by
    ext i
    fin_cases i
    · exact (congrFun hfb 0).symm
    · exact (congrFun hfb 1).symm
    · rfl
    · rfl
    · exact h4.symm
  simpa [π23, hu_eq] using ⟨hq1, hq2, hqm⟩

/-! ## Single-prime cover, uniform curve bound, and multi-prime generic extraction -/

def test5 (Q₁ Q₂ H : QuadricForm) (i : Fin 2) (x : Point5) : ℤ :=
  x 4 * eval x (jacMinorPoly Q₁ Q₂ 2 3) * part5 H (ax5 i) x

lemma mod_parts5 {q : ℕ} [Fact q.Prime] {Q₁ Q₂ H : QuadricForm} {i : Fin 2} {x : Point5}
    (hg : ¬ (q : ℤ) ∣ test5 Q₁ Q₂ H i x) :
    (x 4 : ZMod q) ≠ 0 ∧ (eval x (jacMinorPoly Q₁ Q₂ 2 3) : ZMod q) ≠ 0 ∧
      (part5 H (ax5 i) x : ZMod q) ≠ 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, test5, Int.cast_mul, Int.cast_mul] at hg
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hg),
    right_ne_zero_of_mul (left_ne_zero_of_mul hg), right_ne_zero_of_mul hg⟩

private lemma class_card5 {q B : ℕ} [Fact q.Prime] {Q₁ Q₂ H : QuadricForm} {n : ℕ} {i : Fin 2}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (g : H.IsHomogeneous n)
    (hz2 : pderiv 2 H = 0) (hz3 : pderiv 3 H = 0) (hq : 2 * B < q)
    {s : Finset Point5}
    (hs : ∀ x ∈ s, ChartDP4 Q₁ Q₂ B x ∧ eval x H = 0 ∧ ¬ (q : ℤ) ∣ test5 Q₁ Q₂ H i x)
    (hi : Set.InjOn proj5 s) {a : Vec5 (ZMod q)}
    (ha : ∀ x ∈ s, frame5 x (ZMod q) = a) :
    #s ≤ 2 := by
  apply collinear5_card h₁ h₂
    (fun x hx => ⟨(hs x hx).1.last, (hs x hx).1.surface, (hs x hx).1.off⟩)
  · intro x hx y hy e
    change frame5 x ℚ = frame5 y ℚ at e
    exact hi hx hy (by unfold proj5; rw [e])
  intro x hx y hy z hze
  obtain ⟨cx, ex, dx⟩ := hs x hx
  obtain ⟨cy, ey, dy⟩ := hs y hy
  obtain ⟨cz, ez, dz⟩ := hs z hze
  obtain ⟨wx, fx, gx⟩ := mod_parts5 dx
  have wy := (mod_parts5 dy).1
  have wz := (mod_parts5 dz).1
  obtain ⟨v, hv⟩ := difference5 wx wy ((ha x hx).trans (ha y hy).symm)
  obtain ⟨u, hu⟩ := difference5 wx wz ((ha x hx).trans (ha z hze).symm)
  have hg : (part5 H 0 x : ZMod q) ≠ 0 ∨ (part5 H 1 x : ZMod q) ≠ 0 := by
    fin_cases i
    · exact Or.inl gx
    · exact Or.inr gx
  exact fun j k => minor5_zero hq wx cx.small cy.small cz.small hv hu
    (wedge5_mod h₁ h₂ g ⟨cx.surface, ex⟩ ⟨cy.surface, ey⟩ ⟨cz.surface, ez⟩
      wy wz fx hz2 hz3 hg hv hu j k)

private lemma single_prime_dp4 {q B : ℕ} [Fact q.Prime] {Q₁ Q₂ : QuadricForm} {i : Fin 2}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (hq : 2 * B < q)
    {p : Curve} {v : Power → ℤ} {s : Finset Point5}
    (hs : ∀ x ∈ s, ChartDP4 Q₁ Q₂ B x ∧
      eval x (cone5 p.totalDegree p.support v) = 0 ∧
      ¬ (q : ℤ) ∣ test5 Q₁ Q₂ (cone5 p.totalDegree p.support v) i x)
    (hi : Set.InjOn proj5 s) :
    #s ≤ 20 * p.totalDegree * q := by
  let sp := s.image packBase
  have hn_sp : #(sp.image fun y => planeImage y (ZMod q)) ≤ p.totalDegree * q := by
    refine plane_mod (p := p) (q := q) (i := i) (v := v) (s := sp) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨wx, _, gx⟩ := mod_parts5 (hs x hx).2.2
    rw [packBase_three, ← cone5_eval, ← cone5_part_ax5]
    exact ⟨wx, (hs x hx).2.1, gx⟩
  have himg_eq : (s.image fun x => planeImage5 x (ZMod q)) =
      (sp.image fun y => planeImage y (ZMod q)) := by
    ext b
    simp [sp, packBase_planeImage]
  have hn : #(s.image fun x => planeImage5 x (ZMod q)) ≤ p.totalDegree * q :=
    himg_eq ▸ hn_sp
  have ht : #(s.image fun x => frame5 x (ZMod q)) ≤
      10 * #(s.image fun x => planeImage5 x (ZMod q)) :=
    projection5_card (R := ZMod q) h₁ h₂ fun x hx =>
      ⟨(mod_parts5 (hs x hx).2.2).1, (hs x hx).1.surface, (mod_parts5 (hs x hx).2.2).2.1⟩
  rw [show 20 * p.totalDegree * q = 2 * (10 * (p.totalDegree * q)) by ring]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (ht.trans (Nat.mul_le_mul_left 10 hn)))
  apply card_le_mul_card_image
  intro b _
  exact class_card5 (i := i) (a := b) h₁ h₂
    (cone5_homogeneous (fun _ hm => support_deg hm) v)
    (cone5_pderiv_two _ _ v) (cone5_pderiv_three _ _ v) hq
    (fun x hx => hs x (mem_filter.mp hx).1)
    (hi.mono (filter_subset _ _)) (fun _ hx => (mem_filter.mp hx).2)

def testCost5 (Q₁ Q₂ : QuadricForm) (K d : ℕ) : ℕ :=
  K + cost5 K (jacMinorPoly Q₁ Q₂ 2 3) + (1 + liftCost K d + coneCost K d)

private lemma regular_card_dp4 {Q₁ Q₂ : QuadricForm} {X K d : ℕ}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    {p : Curve} (hd : p.totalDegree ≤ d)
    (hX : 2 ≤ X) (hx : (d + 1) ^ 2 ≤ X) (hk : testCost5 Q₁ Q₂ K d + 1 ≤ X)
    (hh : 4 * X ^ (K + 1) ≤ (X ^ (K + 2)).primeCounting)
    {v : Power → ℤ} (hv : ∀ m ∈ p.support, (v m).natAbs ≤ X ^ liftCost K d)
    (i : Fin 2) {s : Finset Point5}
    (hs : ∀ x ∈ s, ChartDP4 Q₁ Q₂ (X ^ K) x ∧
      eval x (cone5 p.totalDegree p.support v) = 0 ∧
      part5 (cone5 p.totalDegree p.support v) (ax5 i) x ≠ 0)
    (hi : Set.InjOn proj5 s) :
    #s ≤ (testCost5 Q₁ Q₂ K d + 1) * (20 * d * X ^ (K + 2)) := by
  let H := cone5 p.totalDegree p.support v
  obtain ⟨t, ht, hq, hc⟩ := cover hX hk hh
  let f (q : ℕ) := s.filter fun x => ¬ (q : ℤ) ∣ test5 Q₁ Q₂ H i x
  have he : s ⊆ t.biUnion f := by
    intro x hx'
    obtain ⟨g, _, hz⟩ := hs x hx'
    have hb : (test5 Q₁ Q₂ H i x).natAbs ≤ X ^ testCost5 Q₁ Q₂ K d := by
      rw [test5, Int.natAbs_mul, Int.natAbs_mul, testCost5, pow_add, pow_add]
      refine Nat.mul_le_mul (Nat.mul_le_mul (g.small 4) (eval5_bound hX g.small _)) ?_
      dsimp [H]
      rw [cone5_part_ax5]
      exact cone_bound hX (packBase_small g.small) hd ((support_size hd).trans hx) hv i
    obtain ⟨q, hq', hnd⟩ := hc _ (mul_ne_zero (mul_ne_zero g.last g.minor23) hz) hb
    exact mem_biUnion.mpr ⟨q, hq', mem_filter.mpr ⟨hx', hnd⟩⟩
  rw [← ht]
  refine (card_le_card he).trans (card_biUnion_le_card_mul t f _ fun q hm => ?_)
  obtain ⟨hp, hl, hr⟩ := hq q hm
  let _ : Fact q.Prime := ⟨hp⟩
  refine le_trans ?_ (Nat.mul_le_mul (Nat.mul_le_mul_left 20 hd) hr)
  apply single_prime_dp4 (i := i) (v := v) (p := p) h₁ h₂ hl _
    (hi.mono (filter_subset _ _))
  intro x hm'
  obtain ⟨hx', hnd⟩ := mem_filter.mp hm'
  exact ⟨(hs x hx').1, (hs x hx').2.1, hnd⟩

/-- Uniform in all coefficients of every irreducible plane curve `p ∈ ℚ[U, V]` of
degree `≤ d` (including lines `deg p = 1`). -/
theorem curve_bound_dp4 {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (K d : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point5, (∀ x ∈ s, ChartDP4 Q₁ Q₂ (X ^ K) x) →
      Set.InjOn proj5 s → ∀ p : Curve, Prime p → p.totalDegree ≤ d →
        #(locus proj5 s p) ≤ X ^ (K + 3) := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ((d + 1) ^ 2),
    eventually_ge_atTop (testCost5 Q₁ Q₂ K d + 1), prime_supply (K + 1),
    eventually_ge_atTop ((2 * d + 1) ^ 2 + (testCost5 Q₁ Q₂ K d + 1) * (20 * d))]
      with X hX hx hk hh hb s hs hi p hp hd
  let r := locus proj5 s p
  have sub : r ⊆ s := locus_sub _ _ _
  have hr (x : Point5) (hx' : x ∈ r) : ChartDP4 Q₁ Q₂ (X ^ K) x := hs x (sub hx')
  obtain he | ⟨a, ha⟩ := r.eq_empty_or_nonempty
  · change #r ≤ _
    simp [he]
  have hr' (x : Point5) (hx' : x ∈ r) : eval (proj5 x) p = 0 := (mem_filter.mp hx').2
  let rp := r.image packBase
  have hinj_pack_r : Set.InjOn packBase r := by
    intro x hx' y hy' heq
    apply hi (sub hx') (sub hy')
    rw [← packBase_proj, ← packBase_proj, heq]
  obtain ⟨v, hv, hv', hz_rp⟩ := lift_relation (K := K) hp.ne_zero hX hx hd (s := rp)
    fun y hy => by
      obtain ⟨x, hx', rfl⟩ := mem_image.mp hy
      rw [packBase_three, packBase_proj]
      exact ⟨packBase_small (hr x hx').small, (hr x hx').last, hr' x hx'⟩
  have hz (x : Point5) (hx' : x ∈ r) : eval x (cone5 p.totalDegree p.support v) = 0 := by
    rw [cone5_eval]
    exact hz_rp (packBase x) (mem_image_of_mem _ hx')
  have hsh_a : eval (proj (packBase a)) (shadow p.totalDegree p.support v) = 0 :=
    shadow_value (p := p) (by simpa using (hr a ha).last)
      (hz_rp (packBase a) (mem_image_of_mem _ ha))
  obtain ⟨i, hg⟩ := derivative_exists (cone_nonzero _ _ _ hv) hsh_a
  let P (x : Point5) := part5 (cone5 p.totalDegree p.support v) (ax5 i) x = 0
  have hb₁ : #(r.filter P) ≤ (2 * d + 1) ^ 2 := by
    rw [← card_image_of_injOn (hinj_pack_r.mono (filter_subset _ _))]
    refine exceptional_card hp hd hg ?_ ?_
    · intro y hy
      obtain ⟨x, hx', rfl⟩ := mem_image.mp hy
      obtain ⟨hxr, hPx⟩ := mem_filter.mp hx'
      rw [packBase_three, packBase_proj, ← cone5_part_ax5]
      exact ⟨(hr x hxr).last, hr' x hxr, hPx⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp hy₁
      obtain ⟨x₂, hx₂, rfl⟩ := mem_image.mp hy₂
      rw [packBase_proj, packBase_proj] at heq
      exact congrArg packBase (hi (sub (mem_filter.mp hx₁).1) (sub (mem_filter.mp hx₂).1) heq)
  have hb₂ : #(r.filter fun x => ¬ P x) ≤
      (testCost5 Q₁ Q₂ K d + 1) * (20 * d * X ^ (K + 2)) := by
    refine regular_card_dp4 h₁ h₂ hd hX hx hk hh hv' i ?_
      (hi.mono ((filter_subset _ _).trans sub))
    intro x h'
    obtain ⟨hx', hne⟩ := mem_filter.mp h'
    exact ⟨hr x hx', hz x hx', hne⟩
  change #r ≤ _
  rw [← card_filter_add_card_filter_not P]
  refine (Nat.add_le_add hb₁ hb₂).trans ?_
  rw [pow_succ' X (K + 2), ← mul_assoc (testCost5 Q₁ Q₂ K d + 1)]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hb)
  rw [add_mul ((2 * d + 1) ^ 2)]
  refine Nat.add_le_add ?_ le_rfl
  exact Nat.le_mul_of_pos_right _ (by positivity)

/-! ## Separating linear label with `M₂₃` invertibility guard and multi-prime extraction -/

def labelDP4 (Q₁ Q₂ : QuadricForm) (X K : ℕ) (x : Point5) : Label :=
  ⟨x 0 + CubicSurfaces.slope X K * x 1, x 4, eval x (jacMinorPoly Q₁ Q₂ 2 3)⟩

def labelCostDP4 (K : ℕ) (Q₁ Q₂ : QuadricForm) : ℕ :=
  max (K + cost5 K (jacMinorPoly Q₁ Q₂ 2 3)) (4 * K + 3)

lemma labelDP4_det_expand (Q₁ Q₂ : QuadricForm) (X K : ℕ) (x y : Point5) :
    (labelDP4 Q₁ Q₂ X K x).det (labelDP4 Q₁ Q₂ X K y) =
      cross (packBase x) (packBase y) 0 +
        CubicSurfaces.slope X K * cross (packBase x) (packBase y) 1 := by
  simp [labelDP4, Label.det, cross, packBase]
  ring

lemma labelDP4_det_ne {Q₁ Q₂ : QuadricForm} {X K : ℕ} (hX : 3 ≤ X)
    {x y : Point5} (hx : ChartDP4 Q₁ Q₂ (X ^ K) x) (hy : ChartDP4 Q₁ Q₂ (X ^ K) y)
    (hne : proj5 x ≠ proj5 y) :
    (labelDP4 Q₁ Q₂ X K x).det (labelDP4 Q₁ Q₂ X K y) ≠ 0 := by
  intro he
  rw [labelDP4_det_expand, add_eq_zero_iff_eq_neg] at he
  have hsmx : Small (X ^ K) (packBase x) := packBase_small hx.small
  have hsmy : Small (X ^ K) (packBase y) := packBase_small hy.small
  have ha : cross (packBase x) (packBase y) 1 = 0 := by
    by_contra hn
    have hl := cross_bound hsmx hsmy 0
    rw [he, Int.natAbs_neg, Int.natAbs_mul,
      show CubicSurfaces.slope X K = (X : ℤ) ^ (2 * K + 1) from rfl,
      Int.natAbs_pow, Int.natAbs_natCast, pow_succ'] at hl
    exact (not_lt_of_ge ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hn)).trans hl))
      (Nat.mul_lt_mul_of_pos_right hX (by positivity))
  rw [ha, mul_zero, neg_zero] at he
  have hw : (x 4 : ℚ) ≠ 0 := by exact_mod_cast hx.last
  have hw' : (y 4 : ℚ) ≠ 0 := by exact_mod_cast hy.last
  have hh (i : Fin 2) (hc : cross (packBase x) (packBase y) (ax i) = 0) :
      proj5 x i = proj5 y i := by
    fin_cases i <;>
    · simp only [proj5, frame5, cross, ax, packBase] at hc ⊢
      exact (div_eq_div_iff hw hw').mpr (by exact_mod_cast sub_eq_zero.mp hc)
  exact hne (funext fun i => by fin_cases i; exact hh 0 he; exact hh 1 ha)

lemma labelDP4_good {Q₁ Q₂ : QuadricForm} {X K : ℕ} (hX : 3 ≤ X)
    {s : Finset Point5} (hs : ∀ x ∈ s, ChartDP4 Q₁ Q₂ (X ^ K) x)
    (hi : Set.InjOn proj5 s) :
    Good X (labelCostDP4 K Q₁ Q₂) (labelDP4 Q₁ Q₂ X K) s := by
  have hpos : 0 < X := by omega
  constructor
  · intro x hx
    have hcx := hs x hx
    refine ⟨mul_ne_zero hcx.last hcx.minor23, ?_⟩
    refine le_trans ?_ (Nat.pow_le_pow_right hpos (le_max_left _ _))
    rw [Label.guard, labelDP4, Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul (hcx.small 4) (eval5_bound (by omega) hcx.small _)
  · intro x hx y hy hn
    have hcx := hs x hx
    have hcy := hs y hy
    refine ⟨labelDP4_det_ne hX hcx hcy (fun e => hn (hi hx hy e)), ?_⟩
    refine le_trans ?_ (Nat.pow_le_pow_right hpos (le_max_right _ _))
    rw [labelDP4_det_expand]
    have hb (i : Fin 4) := cross_bound (packBase_small hcx.small) (packBase_small hcy.small) i
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, show CubicSurfaces.slope X K = (X : ℤ) ^ (2 * K + 1) from rfl,
      Int.natAbs_pow, Int.natAbs_natCast]
    have he (i : Fin 4) :
        (cross (packBase x) (packBase y) i).natAbs ≤ X ^ (2 * K + 1) := by
      rw [pow_succ']
      exact (hb i).trans (Nat.mul_le_mul_right _ (by omega))
    calc
      (cross (packBase x) (packBase y) 0).natAbs +
          X ^ (2 * K + 1) * (cross (packBase x) (packBase y) 1).natAbs
          ≤ X ^ (2 * K + 1) + X ^ (2 * K + 1) * X ^ (2 * K + 1) :=
            Nat.add_le_add (he 0) (Nat.mul_le_mul_left _ (he 1))
      _ ≤ X ^ (4 * K + 2) + X ^ (4 * K + 2) := by
            rw [← pow_add, show 2 * K + 1 + (2 * K + 1) = 4 * K + 2 by omega]
            exact Nat.add_le_add_right (Nat.pow_le_pow_right hpos (by omega)) _
      _ = 2 * X ^ (4 * K + 2) := (two_mul _).symm
      _ ≤ X * X ^ (4 * K + 2) := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ (4 * K + 3) := (pow_succ' X (4 * K + 2)).symm

theorem extract_dp4 {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    {K l n : ℕ} (hl : budget n ≤ l) (hk : budget n + (K + 3) ≤ stock l n) (d : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point5, Separated5 s →
      (∀ x ∈ s, ChartDP4 Q₁ Q₂ (X ^ K) x) →
      25 * X ^ stock l n ≤ #s →
      ∃ (v : Finset Point5) (t : Finset ℕ),
        (∀ x ∈ v, ChartDP4 Q₁ Q₂ (X ^ K) x) ∧
        0 < #v ∧ Sparse proj5 d v X ∧ #t = n ∧
        Close X l (labelDP4 Q₁ Q₂ X K) v t := by
  filter_upwards [curve_bound_dp4 h₁ h₂ K d, prime_supply l, eventually_ge_atTop 3,
    eventually_ge_atTop (64 * (labelCostDP4 K Q₁ Q₂ + 1)),
    eventually_ge_atTop (2 * (2 * d + 1) ^ 2),
    eventually_ge_atTop n] with X hc hpr hX hC hd hn s hsep hs hh
  obtain ⟨r, hr, hπ, hr'⟩ := choose_lifts_dp4 h₁ h₂ hsep hs
  have hsize : X ^ stock l n ≤ #r :=
    Nat.le_of_mul_le_mul_left (hh.trans hr') (by decide)
  have gs (x : Point5) (hx : x ∈ r) : ChartDP4 Q₁ Q₂ (X ^ K) x := hs x (hr hx)
  have sp : Sparse proj5 d r (X ^ budget n) := by
    intro p hp hg
    refine le_trans (Nat.mul_le_mul_left _ (hc r gs hπ p hp hg)) ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by omega) hk).trans hsize
  have hn' : #((∅ : Finset ℕ)) + n ≤ X ^ l := by
    simp only [card_empty, zero_add]
    exact hn.trans (Nat.le_self_pow (by have := budget_pos n; omega) X)
  obtain ⟨v, t, hv, hpos, hsp, ht, _, ht'⟩ :=
    iterate_sieve (labelDP4_good hX gs hπ) hπ hl hC hd hsize sp hpr ∅ hn'
  exact ⟨v, t, fun x hx => gs x (hv hx), hpos, hsp, ht, ht'⟩

end TruthMines.DelPezzoDegreeFour
