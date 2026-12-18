module

public import TruthMines.Core.NumberTheory.SurfaceSieve.PlaneCurveSieve
public import TruthMines.Core.NumberTheory.Transcendence.Shared.MvPolynomial.Support
import TruthMines.Core.NumberTheory.Transcendence.Shared.LinearNormalization
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# Projective forms, plane-curve cone lifts, division-free elimination, and mod-`q` tangency

Degree-general four-coordinate projective evaluation and mod-`q` tangent-collinearity machinery
shared between `CubicSurfaces` and `DelPezzoDegreeTwo`:

* **Projective coordinates and line restrictions**: `Vec`, `Point`, `Form`, `frame`, `proj`,
  `Small`, `part`, homogeneous scaling (`scale_eval`, `cast_scale`, `eval_scale`, `frame_last`,
  `frame_zero_deg`, `euler_deg`), and affine line restrictions (`value`, `along`, `restrictLine`,
  `line_X`, `line_value`, `line_derivative`, `line_degree`, `line_card_deg`,
  `restrictLine_top_coeff`, `map_line`).
* **Affine plane slices, homogeneous cone lifts, and division-free integer elimination**:
  `ax`, `planeImage`, `slice`, `Power`, `coneTerm`, `cone`, growth bounds (`cost`, `eval_bound`,
  `coneCost`, `cone_bound`), division-free pivot elimination (`coeffBound`, `small_relation`),
  and bounded-height auxiliary curve lifts (`liftCost`, `lift_relation`, `shadow`,
  `exceptional_card`).
* **Mod-`q` Taylor jets, `3 × 3` collinearity minors, and Schwartz–Zippel prime covers**:
  `jet`, `taylor`, `jet_mod`, `minor`, `minor_bound`, `unitAt`, `difference`, `minor_zero`,
  `parallel`, `field_zeros`, `plane_mod`, and `cover`.
-/

@[expose] public noncomputable section

open Finset Filter MvPolynomial
open scoped Classical NNRat

namespace TruthMines.Core.NumberTheory.SurfaceSieve

/-! ## Projective coordinates, homogeneous evaluation, and line restrictions -/

abbrev Vec (R : Type) := Fin 4 → R
abbrev Point := Vec ℤ
abbrev Form := MvPolynomial (Fin 4) ℤ

def frame (x : Point) (R : Type) [Field R] : Vec R := fun i => x i / (x 3 : R)

def proj (x : Point) : Plane := ![frame x ℚ 0, frame x ℚ 1]

def Small (B : ℕ) (x : Point) := ∀ i, (x i).natAbs ≤ B

def part (F : Form) (i : Fin 4) (x : Point) : ℤ := eval x (pderiv i F)

lemma scale_eval {R σ : Type} [CommRing R] {F : MvPolynomial σ R} {n : ℕ}
    (h : F.IsHomogeneous n) (x : σ → R) (t : R) :
    eval (fun i => t * x i) F = t ^ n * eval x F := by
  conv_lhs => rw [F.as_sum, map_sum]
  conv_rhs => rw [F.as_sum, map_sum, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [eval_monomial, eval_monomial, h.degree_eq_sum_deg_support hm,
    Finsupp.prod, Finsupp.prod, ← prod_pow_eq_pow_sum]
  simp only [mul_pow, prod_mul_distrib]
  ring

lemma cast_scale {F : Form} {n : ℕ} (h : F.IsHomogeneous n) (x : Point)
    (R : Type) [Field R] :
    eval (frame x R) (MvPolynomial.map (Int.castRingHom R) F) =
      (x 3 : R)⁻¹ ^ n * (eval x F : R) := by
  rw [show frame x R = fun i => (x 3 : R)⁻¹ * (x i : R)
    from funext fun _ => by rw [frame, div_eq_mul_inv, mul_comm]]
  rw [scale_eval (h.map _)]
  exact congrArg ((x 3 : R)⁻¹ ^ n * ·) (map_eval (Int.castRingHom R) x F).symm

lemma eval_scale {F : Form} {n : ℕ} (h : F.IsHomogeneous n) (x : Point)
    (R : Type) [Field R] (hx : (x 3 : R) ≠ 0) :
    (eval x F : R) = (x 3 : R) ^ n * eval (frame x R) (MvPolynomial.map (Int.castRingHom R) F) := by
  rw [cast_scale h, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hx), one_mul]

lemma frame_last (x : Point) (R : Type) [Field R] (hx : (x 3 : R) ≠ 0) :
    frame x R 3 = 1 := div_self hx

lemma euler_deg (F : Form) {n : ℕ} (h : F.IsHomogeneous n) (x : Point) (hx : eval x F = 0) :
    ∑ i, x i * part F i x = 0 := by
  simpa [part, hx] using congrArg (eval x) h.sum_X_mul_pderiv

def value {R : Type} [Field R] (F : Form) (u : Vec R) :=
  eval u (MvPolynomial.map (Int.castRingHom R) F)

lemma frame_zero_deg {F : Form} {n : ℕ} (h : F.IsHomogeneous n) {x : Point}
    (R : Type) [Field R] (he : eval x F = 0) :
    value F (frame x R) = 0 := by
  rw [value, cast_scale h, he, Int.cast_zero, mul_zero]

def along {R : Type} [Field R] (u v : Vec R) (t : R) : Vec R := fun i => u i + t * v i

def restrictLine {R : Type} [Field R] (u v : Vec R) : Form →+* Polynomial R :=
  eval₂Hom (Polynomial.C.comp (Int.castRingHom R))
    (fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i))

@[simp] lemma line_X {R : Type} [Field R] (u v : Vec R) (i : Fin 4) :
    restrictLine u v (X i) = Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i) := by
  simp [restrictLine]

lemma line_value {R : Type} [Field R] (F : Form) (u v : Vec R) (t : R) :
    (restrictLine u v F).eval t = value F (along u v t) := by
  unfold value
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp [hp, along]
    exact Or.inl (mul_comm _ _)

lemma line_derivative {R : Type} [Field R] (F : Form) (u v : Vec R) :
    Polynomial.derivative (restrictLine u v F) =
      ∑ i, restrictLine u v (pderiv i F) * Polynomial.C (v i) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, sum_mul]
    simp only [pderiv_mul, map_add, map_mul, add_mul, sum_add_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => mul_right_comm _ _ _) ?_
    rw [sum_eq_single j]
    · simp
    · intro i _ h
      simp [pderiv_X, Ne.symm h]
    · simp

private lemma restrictLine_eq_line {R : Type} [Field R] (F : Form) (u v : Vec R) :
    restrictLine u v F =
      Transcendence.Shared.LinearNormalization.line
        (MvPolynomial.map (Int.castRingHom R) F) u v := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [restrictLine, Transcendence.Shared.LinearNormalization.line]
  | add p q hp hq =>
    simp only [map_add, Transcendence.Shared.LinearNormalization.line] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, map_X, line_X, Transcendence.Shared.LinearNormalization.line,
      aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at hp ⊢
    rw [hp, mul_comm Polynomial.X (Polynomial.C (v i))]

lemma line_degree {R : Type} [Field R] (F : Form) (u v : Vec R) :
    (restrictLine u v F).natDegree ≤ F.totalDegree := by
  rw [restrictLine_eq_line]
  exact (Transcendence.Shared.LinearNormalization.natDegree_line_le _ u v).trans
    (Finset.sup_mono (MvPolynomial.support_map_subset _ _))

lemma line_card_deg {R : Type} [Field R] {F : Form} {n : ℕ} (h : F.IsHomogeneous n)
    {u v : Vec R} (hne : restrictLine u v F ≠ 0) {s : Finset R}
    (hs : ∀ t ∈ s, value F (along u v t) = 0) : #s ≤ n := by
  refine le_trans ?_ ((line_degree F u v).trans h.totalDegree_le)
  refine Polynomial.card_le_degree_of_subset_roots fun t ht =>
    (Polynomial.mem_roots hne).mpr ?_
  rw [Polynomial.IsRoot, line_value]
  exact hs t ht

lemma map_line {L E : Type} [Field L] [Field E] (u v : Vec L) (φ : L →+* E) (F : Form) :
    (restrictLine u v F).map φ = restrictLine (φ ∘ u) (φ ∘ v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp => simp [hp]

lemma restrictLine_top_coeff {R : Type} [Field R] {H : Form} {n : ℕ}
    (hH : H.IsHomogeneous n) (u v : Vec R) :
    (restrictLine u v H).coeff n = value H v := by
  rw [restrictLine_eq_line, value]
  set p : MvPolynomial (Fin 4) R := MvPolynomial.map (Int.castRingHom R) H
  by_cases hp0 : p = 0
  · simp [hp0, Transcendence.Shared.LinearNormalization.line]
  · have hp : p.IsHomogeneous n := hH.map (Int.castRingHom R)
    have hdeg : p.totalDegree = n := hp.totalDegree hp0
    rw [← hdeg, Transcendence.Shared.LinearNormalization.coeff_line_totalDegree,
      hdeg, MvPolynomial.homogeneousComponent_of_mem hp, Algebra.algebraMap_self,
      RingHom.id_apply]
    simp

/-! ## Affine plane slices, homogeneous cone lifts, and division-free integer elimination -/

def ax (i : Fin 2) : Fin 4 := ⟨i.val, by omega⟩

def planeImage (x : Point) (R : Type) [Field R] : Fin 2 → R :=
  fun i => frame x R (ax i)

lemma planeImage_rat (x : Point) : planeImage x ℚ = proj x := by
  ext i
  fin_cases i <;> rfl

def slice {R : Type} [Field R] (z : R) : Form →+* MvPolynomial (Fin 2) R :=
  eval₂Hom (C.comp (Int.castRingHom R)) ![X 0, X 1, C z, 1]

@[simp] lemma slice_X {R : Type} [Field R] (z : R) (i : Fin 4) :
    slice z (X i) = ![X 0, X 1, C z, 1] i := by
  simp [slice]

lemma deriv_slice {R : Type} [Field R] (z : R) (i : Fin 2) (F : Form) :
    pderiv i (slice z F) = slice z (pderiv (ax i) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    have he : pderiv i (slice z (X j)) = slice z (pderiv (ax i) (X j)) := by
      fin_cases i <;> fin_cases j <;> simp [ax, pderiv_X]
    rw [map_mul, pderiv_mul, hp, he, pderiv_mul]
    simp only [map_add, map_mul]

lemma slice_value {R : Type} [Field R] (x : Point) (F : Form) (hw : (x 3 : R) ≠ 0) :
    eval (planeImage x R) (slice (frame x R 2) F) =
      eval (frame x R) (MvPolynomial.map (Int.castRingHom R) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul]
    fin_cases j <;> simp [planeImage, ax, frame_last x R hw]

lemma derivative_value {R : Type} [Field R] (x : Point) (F : Form) {n : ℕ}
    (h : F.IsHomogeneous n) (hw : (x 3 : R) ≠ 0) (i : Fin 2) :
    (part F (ax i) x : R) = (x 3 : R) ^ (n - 1) *
      eval (planeImage x R) (pderiv i (slice (frame x R 2) F)) := by
  rw [deriv_slice, slice_value _ _ hw]
  exact eval_scale h.pderiv x R hw

lemma degree_two (m : Fin 2 →₀ ℕ) :
    (m.sum fun _ k => k) = m 0 + m 1 := by
  change Finsupp.degree m = _
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

lemma monomial_two {R : Type} [Field R] (m : Fin 2 →₀ ℕ) (r : R) :
    monomial m r = C r * (X 0 ^ m 0 * X 1 ^ m 1) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]

abbrev Power := Fin 2 →₀ ℕ

def coneTerm (n : ℕ) (m : Power) : Form := X 0 ^ m 0 * X 1 ^ m 1 * X 3 ^ (n - (m 0 + m 1))

def cone (n : ℕ) (s : Finset Power) (v : Power → ℤ) := ∑ m ∈ s, C (v m) * coneTerm n m

lemma coneTerm_homogeneous {n : ℕ} {m : Power} (hm : m 0 + m 1 ≤ n) :
    (coneTerm n m).IsHomogeneous n := by
  have h := (((isHomogeneous_X ℤ (0 : Fin 4)).pow (m 0)).mul
    ((isHomogeneous_X ℤ 1).pow (m 1))).mul
      ((isHomogeneous_X ℤ 3).pow (n - (m 0 + m 1)))
  simpa only [coneTerm, one_mul, Nat.add_sub_of_le hm] using h

lemma cone_homogeneous {n : ℕ} {s : Finset Power} {v : Power → ℤ}
    (hs : ∀ m ∈ s, m 0 + m 1 ≤ n) : (cone n s v).IsHomogeneous n :=
  IsHomogeneous.sum _ _ _ (fun m hm => (coneTerm_homogeneous (hs m hm)).C_mul _)

lemma cone_independent (n : ℕ) (s : Finset Power) (v : Power → ℤ) :
    pderiv 2 (cone n s v) = 0 := by
  simp [cone, coneTerm, pderiv_X]

lemma cone_slice (n : ℕ) (s : Finset Power) (v : Power → ℤ) {R : Type} [Field R] (z : R) :
    slice z (cone n s v) = ∑ m ∈ s, monomial m (v m : R) := by
  simp [cone, coneTerm, monomial_two]

lemma cone_degree {n : ℕ} {s : Finset Power} (hs : ∀ m ∈ s, m 0 + m 1 ≤ n)
    (v : Power → ℤ) {R : Type} [Field R] (z : R) :
    (slice z (cone n s v)).totalDegree ≤ n := by
  rw [cone_slice]
  refine totalDegree_finsetSum_le fun m hm => ?_
  by_cases h : (v m : R) = 0
  · simp [h]
  rw [totalDegree_monomial _ h, degree_two]
  exact hs m hm

lemma cone_nonzero (n : ℕ) (s : Finset Power) (v : Power → ℤ)
    (hv : ∃ m ∈ s, v m ≠ 0) : slice (0 : ℚ) (cone n s v) ≠ 0 := by
  obtain ⟨m, hm, he⟩ := hv
  intro h
  have h' := congrArg (fun p : Curve => MvPolynomial.coeff m p) h
  simp [cone_slice, coeff_sum_apply, hm, he] at h'

lemma coneTerm_value {n : ℕ} {m : Power} (x : Point) (hw : x 3 ≠ 0) (hm : m 0 + m 1 ≤ n) :
    (eval x (coneTerm n m) : ℚ) = (x 3 : ℚ) ^ n * ((proj x 0) ^ m 0 * (proj x 1) ^ m 1) := by
  have hx : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hw
  rw [eval_scale (coneTerm_homogeneous hm) x ℚ hx, ← slice_value x _ hx, planeImage_rat]
  simp [coneTerm]

lemma coneTerm_bound {n X K : ℕ} {m : Power} {x : Point} (hx : Small (X ^ K) x)
    (hm : m 0 + m 1 ≤ n) : (eval x (coneTerm n m)).natAbs ≤ X ^ (K * n) := by
  simp only [coneTerm, map_mul, map_pow, eval_X, Int.natAbs_mul, Int.natAbs_pow]
  calc
    _ ≤ (X ^ K) ^ m 0 * (X ^ K) ^ m 1 * (X ^ K) ^ (n - (m 0 + m 1)) := by gcongr <;> apply hx
    _ = _ := by rw [← pow_add, ← pow_add, Nat.add_sub_of_le hm, pow_mul]

lemma form_growth (K : ℕ) (F : Form) :
    ∃ c : ℕ, ∀ {X : ℕ}, 2 ≤ X → ∀ {x : Point}, Small (X ^ K) x →
      (eval x F).natAbs ≤ X ^ c := by
  induction F using MvPolynomial.induction_on with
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
    have h : 0 < X := by omega
    calc
      _ ≤ X ^ max a b + X ^ max a b := Nat.add_le_add
        ((ha hX hx).trans (Nat.pow_le_pow_right h (le_max_left a b)))
        ((hb hX hx).trans (Nat.pow_le_pow_right h (le_max_right a b)))
      _ = _ := by rw [← mul_two]
      _ ≤ _ := Nat.mul_le_mul_left _ hX
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨a + K, fun {X} hX {x} hx => ?_⟩
    rw [map_mul, eval_X, Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul (ha hX hx) (hx i)

def cost (K : ℕ) (F : Form) := (form_growth K F).choose

lemma eval_bound {K X : ℕ} (hX : 2 ≤ X) {x : Point} (hx : Small (X ^ K) x) (F : Form) :
    (eval x F).natAbs ≤ X ^ cost K F :=
  (form_growth K F).choose_spec hX hx

def coneCost (K d : ℕ) := univ.sup fun a : Grid d × Fin (d + 1) × Fin 2 =>
  cost K (pderiv (ax a.2.2) (coneTerm a.2.1.val (powerIndex a.1)))

private lemma coneCost_le (K d : ℕ) (a : Grid d) (n : Fin (d + 1)) (i : Fin 2) :
    cost K (pderiv (ax i) (coneTerm n.val (powerIndex a))) ≤ coneCost K d := by
  let f (z : Grid d × Fin (d + 1) × Fin 2) :=
    cost K (pderiv (ax z.2.2) (coneTerm z.2.1.val (powerIndex z.1)))
  change f (a, n, i) ≤ univ.sup f
  exact Finset.le_sup (f := f) (mem_univ (a, n, i))

lemma cone_bound {K X d h : ℕ} (hX : 2 ≤ X) {x : Point} (hx : Small (X ^ K) x)
    {p : Curve} (hd : p.totalDegree ≤ d) (hs : #p.support ≤ X)
    {v : Power → ℤ} (hv : ∀ m ∈ p.support, (v m).natAbs ≤ X ^ h)
    (i : Fin 2) :
    (part (cone p.totalDegree p.support v) (ax i) x).natAbs ≤ X ^ (1 + h + coneCost K d) := by
  simp only [part, cone, map_sum, pderiv_C_mul, map_mul, eval_C]
  refine (Int.natAbs_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _ ∈ p.support, X ^ h * X ^ coneCost K d)
  · refine sum_le_sum fun m hm => ?_
    rw [Int.natAbs_mul]
    refine Nat.mul_le_mul (hv m hm) ((eval_bound hX hx _).trans ?_)
    obtain ⟨a, rfl⟩ := grid_covers hd hm
    apply Nat.pow_le_pow_right (by omega)
    exact coneCost_le K d a ⟨p.totalDegree, Nat.lt_succ_of_le hd⟩ i
  rw [sum_const, smul_eq_mul, pow_add, pow_add, pow_one, mul_assoc]
  exact Nat.mul_le_mul_right _ hs

def coeffBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, h => 1 + h + coeffBound k (1 + h + h)

/-- Division-free integer pivot elimination over an arbitrary row set `t`. -/
theorem small_relation {ι α : Type} (k : ℕ) {s : Finset ι} (hs : #s ≤ k)
    {X h : ℕ} (hX : 2 ≤ X) (hx : #s ≤ X)
    (t : Finset α) (M : α → ι → ℤ)
    (hM : ∀ a ∈ t, ∀ i ∈ s, (M a i).natAbs ≤ X ^ h)
    (g : ι → ℚ) (hg : ∃ i ∈ s, g i ≠ 0)
    (he : ∀ a ∈ t, ∑ i ∈ s, g i * (M a i : ℚ) = 0) :
    ∃ f : ι → ℤ, (∃ i ∈ s, f i ≠ 0) ∧
      (∀ i ∈ s, (f i).natAbs ≤ X ^ coeffBound k h) ∧
      ∀ a ∈ t, ∑ i ∈ s, f i * M a i = 0 := by
  induction k generalizing h s M g with
  | zero =>
    obtain ⟨i, hi, _⟩ := hg
    have := card_pos.mpr ⟨i, hi⟩
    omega
  | succ k ih =>
    obtain ⟨i, hi, gi⟩ := hg
    have hpos : 0 < X := by omega
    by_cases hz : ∀ a ∈ t, M a i = 0
    · refine ⟨fun j => if i = j then 1 else 0, ⟨i, hi, by simp⟩, ?_, ?_⟩
      · intro j _
        have := Nat.one_le_pow (coeffBound (k + 1) h) X hpos
        by_cases e : i = j <;> simp [e, this]
      · intro a ha
        simp [ite_mul, hi, hz a ha]
    push Not at hz
    obtain ⟨b, hb, hbi⟩ := hz
    let u := s.erase i
    have hu : #u ≤ k := by unfold u; rw [card_erase_of_mem hi]; omega
    have hx' : #u ≤ X := (card_le_card (erase_subset i s)).trans hx
    let N (a : α) (j : ι) := M b i * M a j - M a i * M b j
    have hN (a) (ha : a ∈ t) (j) (hj : j ∈ u) : (N a j).natAbs ≤ X ^ (1 + h + h) := by
      have hjs := (mem_erase.mp hj).2
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul]
      refine (Nat.add_le_add (Nat.mul_le_mul (hM b hb i hi) (hM a ha j hjs))
        (Nat.mul_le_mul (hM a ha i hi) (hM b hb j hjs))).trans ?_
      rw [add_assoc, pow_add, pow_one, pow_add, ← two_mul]
      exact Nat.mul_le_mul_right _ hX
    have en (a) (ha : a ∈ t) : ∑ j ∈ u, g j * (N a j : ℚ) = 0 := by
      have e : ∑ j ∈ s, g j * (N a j : ℚ) = 0 := by
        calc
          _ = (M b i : ℚ) * (∑ j ∈ s, g j * (M a j : ℚ)) -
                (M a i : ℚ) * (∑ j ∈ s, g j * (M b j : ℚ)) := by
            rw [mul_sum, mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun j _ => ?_
            simp [N]; ring
          _ = 0 := by rw [he a ha, he b hb]; ring
      rw [← add_sum_erase _ _ hi] at e
      simpa only [show N a i = 0 by dsimp [N]; ring, Int.cast_zero, mul_zero, zero_add] using e
    have gn : ∃ j ∈ u, g j ≠ 0 := by
      by_contra! h0
      have e := he b hb
      rw [← add_sum_erase _ _ hi, sum_eq_zero (fun j hj => by rw [h0 j hj, zero_mul]),
        add_zero] at e
      exact (mul_ne_zero gi (Int.cast_ne_zero.mpr hbi)) e
    obtain ⟨f, ⟨j, hj, hfj⟩, hf, ef⟩ := ih hu hx' N hN g gn en
    let z := ∑ m ∈ u, f m * M b m
    let v (m : ι) := if i = m then -z else M b i * f m
    have hv (m) (hm : m ∈ u) : v m = M b i * f m :=
      ite_eq_right (Ne.symm (mem_erase.mp hm).1)
    refine ⟨v, ⟨j, (mem_erase.mp hj).2, by rw [hv j hj]; exact mul_ne_zero hbi hfj⟩, ?_, ?_⟩
    · intro m hm
      rw [coeffBound, pow_add, pow_add X 1, pow_one, mul_assoc]
      by_cases e : i = m
      · subst m
        rw [show v i = -z by simp [v], Int.natAbs_neg]
        refine (Int.natAbs_sum_le _ _).trans ?_
        apply le_trans (b := ∑ _ ∈ u, X ^ h * X ^ coeffBound k (1 + h + h))
        · refine sum_le_sum fun r hr => ?_
          rw [Int.natAbs_mul, mul_comm]
          exact Nat.mul_le_mul (hM b hb r (mem_erase.mp hr).2) (hf r hr)
        simpa using Nat.mul_le_mul_right (X ^ h * X ^ coeffBound k (1 + h + h)) hx'
      · have he' : m ∈ u := mem_erase.mpr ⟨Ne.symm e, hm⟩
        rw [hv m he', Int.natAbs_mul]
        exact (Nat.mul_le_mul (hM b hb i hi) (hf m he')).trans (Nat.le_mul_of_pos_left _ hpos)
    · intro a ha
      rw [← add_sum_erase _ _ hi, show v i = -z by simp [v]]
      refine Eq.trans ?_ (ef a ha)
      rw [neg_mul, neg_add_eq_sub]
      unfold z
      rw [sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun m hm => ?_
      rw [hv m hm]
      dsimp [N]
      ring


lemma derivative_exists {p : Curve} (hp : p ≠ 0) {x : Plane} (hx : eval x p = 0) :
    ∃ i : Fin 2, pderiv i p ≠ 0 := by
  by_contra! h
  have he : p = C (p.coeff 0) := by
    refine MvPolynomial.ext _ _ fun m => ?_
    by_cases hm : m = 0
    · simp [hm]
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! e
      exact hm (Finsupp.ext e)
    have hl : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (by omega)
    let k := m - Finsupp.single i 1
    have hg := coeff_pderiv (i := i) p k
    rw [h, tsub_add_cancel_of_le hl] at hg
    have hn : (k i : ℚ) + 1 ≠ 0 := by positivity
    have hz : (0 : ℚ) = p.coeff m * (k i + 1) := hg
    have hz' := (mul_eq_zero.mp hz.symm).resolve_right hn
    simp [hz', coeff_C, Ne.symm hm]
  rw [he, eval_C] at hx
  exact hp (he.trans (by rw [hx, map_zero]))

lemma degree_derivative {p : Curve} {n : ℕ} (h : p.totalDegree ≤ n) (i : Fin 2) :
    (pderiv i p).totalDegree ≤ n - 1 := by
  unfold totalDegree
  refine Finset.sup_le_iff.mpr fun m hm => ?_
  have hne := mem_support_iff.mp hm
  rw [coeff_pderiv] at hne
  have hg := (le_totalDegree (p := p) (s := m + Finsupp.single i 1)
    (mem_support_iff.mpr (left_ne_zero_of_mul hne))).trans h
  change Finsupp.degree m ≤ n - 1
  change Finsupp.degree (m + Finsupp.single i 1) ≤ n at hg
  rw [map_add, Finsupp.degree_single] at hg
  omega

def liftCost (K d : ℕ) := coeffBound ((d + 1) ^ 2) (K * d)

lemma support_deg {p : Curve} {m : Power} (hm : m ∈ p.support) :
    m 0 + m 1 ≤ p.totalDegree := by
  rw [← degree_two]
  exact le_totalDegree hm

lemma lift_relation {p : Curve} (hp : p ≠ 0) {X K d : ℕ} (hX : 2 ≤ X)
    (hx : (d + 1) ^ 2 ≤ X) (hd : p.totalDegree ≤ d)
    {s : Finset Point} (hs : ∀ x ∈ s, Small (X ^ K) x ∧ x 3 ≠ 0 ∧ eval (proj x) p = 0) :
    ∃ v : Power → ℤ, (∃ m ∈ p.support, v m ≠ 0) ∧
      (∀ m ∈ p.support, (v m).natAbs ≤ X ^ liftCost K d) ∧
      ∀ x ∈ s, eval x (cone p.totalDegree p.support v) = 0 := by
  let M (x : Point) (m : Power) := eval x (coneTerm p.totalDegree m)
  have hc : #p.support ≤ (d + 1) ^ 2 :=
    p.card_support_le.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) 2)
  have hb (x) (hx : x ∈ s) (m) (hm : m ∈ p.support) : (M x m).natAbs ≤ X ^ (K * d) :=
    (coneTerm_bound (hs x hx).1 (support_deg hm)).trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left K hd))
  obtain ⟨m, hm⟩ := support_nonempty.mpr hp
  have he (x) (hx : x ∈ s) : ∑ m ∈ p.support, p.coeff m * (M x m : ℚ) = 0 := by
    obtain ⟨_, hw, hp⟩ := hs x hx
    calc
      _ = (x 3 : ℚ) ^ p.totalDegree * eval (proj x) p := by
        conv_rhs => arg 2; rw [p.as_sum, map_sum]
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [show (M x i : ℚ) = _ from coneTerm_value x hw (support_deg hi),
          monomial_two, map_mul, eval_C, map_mul, map_pow, map_pow, eval_X, eval_X]
        ring
      _ = 0 := by rw [hp, mul_zero]
  obtain ⟨v, hv, hv', hz⟩ := small_relation _ hc hX (hc.trans hx) s M hb
    p.coeff ⟨m, hm, mem_support_iff.mp hm⟩ he
  refine ⟨v, hv, hv', fun x h => ?_⟩
  simpa only [cone, map_sum, map_mul, eval_C, M] using hz x h

def shadow (n : ℕ) (s : Finset Power) (v : Power → ℤ) := slice (0 : ℚ) (cone n s v)

lemma shadow_value {p : Curve} {v : Power → ℤ} {x : Point} (hw : x 3 ≠ 0)
    (he : eval x (cone p.totalDegree p.support v) = 0) :
    eval (proj x) (shadow p.totalDegree p.support v) = 0 := by
  have hx : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hw
  have h := slice_value x (cone p.totalDegree p.support v) hx
  rw [cast_scale (cone_homogeneous (fun _ hm => support_deg hm)), he, Int.cast_zero, mul_zero,
    planeImage_rat] at h
  simpa [shadow, cone_slice] using h

lemma exceptional_card {d : ℕ} {p : Curve} {v : Power → ℤ} {s : Finset Point}
    (hp : Prime p) (hd : p.totalDegree ≤ d)
    {i : Fin 2} (hg : pderiv i (shadow p.totalDegree p.support v) ≠ 0)
    (hs : ∀ x ∈ s, x 3 ≠ 0 ∧ eval (proj x) p = 0 ∧
      part (cone p.totalDegree p.support v) (ax i) x = 0)
    (hi : Set.InjOn proj s) : #s ≤ (2 * d + 1) ^ 2 := by
  let G := shadow p.totalDegree p.support v
  have hd' : G.totalDegree ≤ p.totalDegree :=
    cone_degree (fun _ hm => support_deg hm) v _
  have hn : (pderiv i G).totalDegree < p.totalDegree :=
    (degree_derivative hd' i).trans_lt (by have := pos_degree hp; omega)
  rw [← card_image_of_injOn hi]
  apply plane_bezout hp (fun h => hn.not_ge (totalDegree_le_of_dvd_of_isDomain h hg))
    hd (hn.le.trans hd)
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  obtain ⟨hw, he, hv⟩ := hs x hx
  have hx' : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hw
  have ha := derivative_value x (cone p.totalDegree p.support v)
    (cone_homogeneous (fun _ hm => support_deg hm)) hx' i
  rw [hv, Int.cast_zero, planeImage_rat] at ha
  have hb := (mul_eq_zero.mp ha.symm).resolve_left (pow_ne_zero _ hx')
  rw [show slice (frame x ℚ 2) (cone p.totalDegree p.support v) = G by
    simp only [G, shadow, cone_slice]] at hb
  exact ⟨he, hb⟩

/-! ## Mod-`q` Taylor jets, `3 × 3` collinearity minors, and Schwartz–Zippel prime covers -/

def jet (F : Form) (x v : Point) := ∑ i, v i * part F i x

private lemma jet_mul_X (p : Form) (x v : Point) (j : Fin 4) :
    jet (p * X j) x v = jet p x v * x j + v j * eval x p := by
  simp only [jet, part, pderiv_mul, map_add, map_mul, eval_X, mul_add, sum_add_distrib, sum_mul]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => (mul_assoc _ _ _).symm) ?_
  rw [sum_eq_single j]
  · simp
  · intro i _ h
    simp [pderiv_X, Ne.symm h]
  · simp

lemma taylor (F : Form) (x v : Point) (q : ℤ) :
    ∃ t : ℤ, eval (fun i => x i + q * v i) F = eval x F + q * jet F x v + q ^ 2 * t := by
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [jet, part]⟩
  | add p r hp hr =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hr
    refine ⟨a + b, ?_⟩
    rw [map_add, ha, hb, map_add, show jet (p + r) x v = jet p x v + jet r x v by
      simp only [jet, part, map_add, mul_add, sum_add_distrib]]
    ring
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨a * (x i + q * v i) + v i * jet p x v, ?_⟩
    rw [map_mul, eval_X, ha, map_mul, eval_X, jet_mul_X]
    ring

lemma jet_mod {q : ℕ} [Fact q.Prime] {x y v : Point} {F : Form} {n : ℕ}
    (h : F.IsHomogeneous n) (hx : eval x F = 0) (hy : eval y F = 0)
    (hw : (y 3 : ZMod q) ≠ 0) (hv : ∀ i, x 3 * y i - y 3 * x i = q * v i) :
    (jet F x v : ZMod q) = 0 := by
  obtain ⟨t, ht⟩ := taylor F (fun i => y 3 * x i) v q
  rw [show (fun i => y 3 * x i + q * v i) = (fun i => x 3 * y i) from
    funext fun i => by rw [← hv i]; ring, scale_eval h, scale_eval h, hy, hx,
    mul_zero, mul_zero, zero_add] at ht
  have he : jet F (fun i => y 3 * x i) v = y 3 ^ (n - 1) * jet F x v := by
    unfold jet part
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [scale_eval h.pderiv, mul_left_comm]
  rw [he, pow_two, mul_assoc (q : ℤ) q t, ← mul_add] at ht
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hz := congrArg (Int.castRingHom (ZMod q)) ((mul_eq_zero.mp ht.symm).resolve_left hq)
  simpa [pow_ne_zero _ hw] using hz

def minor (x y z : Point) (i j : Fin 4) :=
  x 3 * (y i * z j - z i * y j) - y 3 * (x i * z j - z i * x j) +
    z 3 * (x i * y j - y i * x j)

lemma minor_bound {x y z : Point} {B : ℕ}
    (hx : Small B x) (hy : Small B y) (hz : Small B z) (i j : Fin 4) :
    (minor x y z i j).natAbs ≤ 6 * B ^ 3 := by
  have hb {a b c} (ha : Small B a) (hb : Small B b) (hc : Small B c) :
      (a 3 * (b i * c j - c i * b j)).natAbs ≤ B * (B * B + B * B) := by
    rw [Int.natAbs_mul]
    refine Nat.mul_le_mul (ha _) ((Int.natAbs_sub_le _ _).trans ?_)
    rw [Int.natAbs_mul, Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (hb _) (hc _)) (Nat.mul_le_mul (hc _) (hb _))
  unfold minor
  exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add
    ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hb hx hy hz) (hb hy hx hz)))
    (hb hz hx hy)).trans (by ring_nf; exact le_rfl))

def unitAt (q : ℕ) (x : Point) := (x 3 : ZMod q) ≠ 0

lemma difference {q : ℕ} [Fact q.Prime] {x y : Point}
    (hx : unitAt q x) (hy : unitAt q y) (he : frame x (ZMod q) = frame y (ZMod q)) :
    ∃ v : Point, ∀ i, x 3 * y i - y 3 * x i = q * v i := by
  have h (i : Fin 4) : (q : ℤ) ∣ x 3 * y i - y 3 * x i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul, sub_eq_zero]
    have hi := congrFun he i
    unfold frame at hi
    exact (mul_comm _ _).trans (((div_eq_div_iff hx hy).mp hi).symm.trans (mul_comm _ _))
  exact Classical.axiomOfChoice h

lemma minor_zero {q B : ℕ} [Fact q.Prime] {x y z v u : Point}
    (hq : 2 * B < q) (hw : unitAt q x)
    (hx : Small B x) (hy : Small B y) (hz : Small B z)
    (hv : ∀ i, x 3 * y i - y 3 * x i = q * v i)
    (hu : ∀ i, x 3 * z i - z 3 * x i = q * u i)
    {i j : Fin 4} (hd : (q : ℤ) ∣ v i * u j - u i * v j) : minor x y z i j = 0 := by
  have hco : IsCoprime (q : ℤ) (x 3) :=
    (Nat.prime_iff_prime_int.mp (Fact.out : q.Prime)).coprime_iff_not_dvd.mpr
      fun h => hw ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
  have he : x 3 * minor x y z i j = (q : ℤ) ^ 2 * (v i * u j - u i * v j) := by
    calc
      _ = (q * v i) * (q * u j) - (q * u i) * (q * v j) := by
        rw [← hv, ← hu, ← hu, ← hv, minor]
        ring
      _ = _ := by ring
  have hc : (q : ℤ) ^ 3 ∣ minor x y z i j := by
    apply hco.pow_left.dvd_of_dvd_mul_left
    rw [he, show (q : ℤ) ^ 3 = (q : ℤ) ^ 2 * q by ring]
    exact mul_dvd_mul_left _ hd
  by_contra hn
  have hlo := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hc)
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hlo
  apply not_lt_of_ge (hlo.trans (minor_bound hx hy hz i j))
  calc
    _ ≤ (2 * B) ^ 3 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide)
    _ < q ^ 3 := Nat.pow_lt_pow_left hq (by decide)

lemma parallel {x y z : Point} (hx : x 3 ≠ 0) (hy : y 3 ≠ 0) (hz : z 3 ≠ 0)
    {i j : Fin 4} (he : minor x y z i j = 0) :
    (frame y ℚ i - frame x ℚ i) * (frame z ℚ j - frame x ℚ j) =
    (frame z ℚ i - frame x ℚ i) * (frame y ℚ j - frame x ℚ j) := by
  have ax : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hx
  have ay : (y 3 : ℚ) ≠ 0 := by exact_mod_cast hy
  have az : (z 3 : ℚ) ≠ 0 := by exact_mod_cast hz
  have h : (minor x y z i j : ℚ) = 0 := by exact_mod_cast he
  simp only [minor, Int.cast_mul, Int.cast_sub, Int.cast_add] at h
  unfold frame
  field_simp
  linear_combination (x 3 : ℚ) * h

lemma field_zeros {q : ℕ} [Fact q.Prime] {P : MvPolynomial (Fin 2) (ZMod q)} (h : P ≠ 0) :
    #{a : Fin 2 → ZMod q | eval a P = 0} ≤ P.totalDegree * q := by
  have hp := (Fact.out : q.Prime).pos
  have hg := schwartz_zippel_totalDegree h univ
  rw [Fintype.piFinset_univ, card_univ, ZMod.card] at hg
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_two, ← mul_assoc] at hg
  exact_mod_cast (le_of_mul_le_mul_right hg (show (0 : ℚ≥0) < q by positivity))

lemma plane_mod {q : ℕ} [Fact q.Prime] {p : Curve} {v : Power → ℤ} {i : Fin 2}
    {s : Finset Point} (hs : ∀ x ∈ s, (x 3 : ZMod q) ≠ 0 ∧
      eval x (cone p.totalDegree p.support v) = 0 ∧
      (part (cone p.totalDegree p.support v) (ax i) x : ZMod q) ≠ 0) :
    #(s.image fun x => planeImage x (ZMod q)) ≤ p.totalDegree * q := by
  obtain rfl | ⟨x, hx⟩ := s.eq_empty_or_nonempty
  · simp
  let H := cone p.totalDegree p.support v
  have h : H.IsHomogeneous p.totalDegree :=
    cone_homogeneous (fun _ hm => support_deg hm)
  let P := slice (0 : ZMod q) H
  have he (z : ZMod q) : slice z H = P := by simp [P, H, cone_slice]
  have hn : P ≠ 0 := by
    intro hz
    have hg : (part H (ax i) x : ZMod q) ≠ 0 := (hs x hx).2.2
    rw [derivative_value x H h (hs x hx).1, he, hz, map_zero, map_zero, mul_zero] at hg
    exact hg rfl
  have hd : P.totalDegree ≤ p.totalDegree := cone_degree (fun _ hm => support_deg hm) v _
  refine le_trans ?_ ((field_zeros hn).trans (Nat.mul_le_mul_right _ hd))
  refine card_le_card fun a ha => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
  have hy' : eval y H = 0 := (hs y hy).2.1
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  have hg := slice_value y H (hs y hy).1
  rw [he, cast_scale h, hy', Int.cast_zero, mul_zero] at hg
  exact hg

lemma cover {X K k : ℕ} (hX : 2 ≤ X) (hk : k + 1 ≤ X)
    (hh : 4 * X ^ (K + 1) ≤ (X ^ (K + 2)).primeCounting) :
    ∃ t : Finset ℕ, #t = k + 1 ∧
      (∀ q ∈ t, q.Prime ∧ 2 * X ^ K < q ∧ q ≤ X ^ (K + 2)) ∧
      ∀ z : ℤ, z ≠ 0 → z.natAbs ≤ X ^ k → ∃ q ∈ t, ¬ (q : ℤ) ∣ z := by
  obtain ⟨u, hu, hu'⟩ := fresh_primes hh ∅ (by simp)
  have he : X ≤ X ^ (K + 1) := Nat.le_self_pow (by omega) _
  obtain ⟨t, ht, ht'⟩ := exists_subset_card_eq ((hk.trans he).trans hu.ge)
  refine ⟨t, ht', fun q hq => ?_, fun z hz hb => ?_⟩
  · obtain ⟨hp, hl, hb, _⟩ := hu' q (ht hq)
    exact ⟨hp, (show 2 * X ^ K ≤ X ^ (K + 1) from by
      rw [pow_succ']; exact Nat.mul_le_mul_right _ hX).trans_lt hl, hb⟩
  · by_contra! h
    have hc := large_divisors hX hz hb t (fun q hq =>
      ⟨(hu' q (ht hq)).1, he.trans (hu' q (ht hq)).2.1.le, h q hq⟩)
    omega

end TruthMines.Core.NumberTheory.SurfaceSieve

end
