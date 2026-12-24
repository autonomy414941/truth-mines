module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots
public import TruthMines.Results.FanoThreefold43Manin.ThinFibers
public import TruthMines.Results.FanoThreefold43Manin.FiberBounds
public import TruthMines.Results.FanoThreefold43Manin.SmallZSlab

/-!
# Zariski-Closed Complement Bound Outside the Thin Exceptional Set on Smooth Fano Threefold No. 4-3

For every non-empty Zariski-open subset `U ⊆ X(ℚ)` (`ContainsNonemptyZariskiOpen U`) of smooth Fano
threefold **No. 4-3** (`X = Bl_C((ℙ¹_ℚ)³)`), this module proves that rational points of bounded
anticanonical height `H_{-K_X}(P) ≤ B` lying **outside** the thin Lehmann–Sengupta–Tanimoto set
`Z_LST(X)` (`¬ InThinLST P`) and **outside** `U` (`P ∉ U`) satisfy

`#({ P ∈ thinComplementBoundedHeight B | P ∉ U }) = O_U(B (log B)² (log log B)²)`

for all `B ≥ 3` (`thinComplement_zariskiClosed_le`).

Combined in `Main.lean` with `fano43_thin_manin_peyre_asymptotic` and
`thin_split_fiber_zariski_open_lower_bound`, this establishes `fano43_zariski_open_peyre_excess`:
every non-empty Zariski-open subset `U ⊆ X(ℚ)` satisfies
`liminf_{B → ∞} N(U, B) / (B (log B)³) > c_Peyre(X)`.
-/

open scoped Classical

@[expose] public noncomputable section

namespace TruthMines.Results.FanoThreefold43Manin

/-! ### Section 1: Homogeneous Anticanonical Polynomial Algebra and `x ↔ y` Symmetry -/

/-- Rational `20`-vector of integral anticanonical sections evaluated at `(x, y, z) ∈ (ℤ²)³`. -/
def psiRatVec (x y z : ℤ × ℤ) (i : Fin 20) : ℚ :=
  (intSection20 x y z (F1Int x y, F2Int x y z) i : ℚ)

private lemma eval_homog_smul20 {G : MvPolynomial (Fin 20) ℚ} {deg : ℕ}
    (hG : G.IsHomogeneous deg) (c : ℚ) (v : Fin 20 → ℚ) :
    MvPolynomial.eval (fun i => c * v i) G = c ^ deg * MvPolynomial.eval v G := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : deg = ∑ i ∈ s.support, s i := hG.degree_eq_sum_deg_support hs
  have hprod : (∏ i ∈ s.support, (c * v i) ^ s i) =
      c ^ (∑ i ∈ s.support, s i) * ∏ i ∈ s.support, (v i) ^ s i := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, ← hdeg]
  ring

private lemma isHomogeneous_finset_sum {σ : Type*} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → MvPolynomial σ ℚ) (n : ℕ)
    (hf : ∀ a ∈ S, (f a).IsHomogeneous n) :
    (∑ a ∈ S, f a).IsHomogeneous n := by
  induction S using Finset.cons_induction with
  | empty => simpa using MvPolynomial.isHomogeneous_zero σ ℚ n
  | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add
        (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

private lemma isHomogeneous_finset_prod_one {σ : Type*} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → MvPolynomial σ ℚ) (e : ι → ℕ)
    (hf : ∀ a ∈ S, (f a).IsHomogeneous 1) :
    (∏ a ∈ S, f a ^ e a).IsHomogeneous (∑ a ∈ S, e a) := by
  induction S using Finset.cons_induction with
  | empty => simpa using MvPolynomial.isHomogeneous_one σ ℚ
  | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons]
      have ha_pow : (f a ^ e a).IsHomogeneous (e a) := by
        simpa using (hf a (Finset.mem_cons_self a s)).pow (e a)
      exact ha_pow.mul (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

private lemma eval_bind₁_eq {σ τ : Type*} (w : σ → ℚ) (f : τ → MvPolynomial σ ℚ)
    (G : MvPolynomial τ ℚ) :
    MvPolynomial.eval w (MvPolynomial.bind₁ f G) =
      MvPolynomial.eval (fun i => MvPolynomial.eval w (f i)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma isHomogeneous_bind₁_linear {σ : Type*} {G : MvPolynomial (Fin 20) ℚ} {deg : ℕ}
    (hG : G.IsHomogeneous deg) (f : Fin 20 → MvPolynomial σ ℚ)
    (hf : ∀ i, (f i).IsHomogeneous 1) :
    (MvPolynomial.bind₁ f G).IsHomogeneous deg := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine isHomogeneous_finset_sum G.support _ deg fun d hd => ?_
  rw [MvPolynomial.bind₁_monomial]
  have hdeg : ∑ i ∈ d.support, d i = deg :=
    (hG.degree_eq_sum_deg_support hd).symm
  have hprod : (d.prod fun i k => f i ^ k).IsHomogeneous deg := by
    rw [Finsupp.prod, ← hdeg]
    exact isHomogeneous_finset_prod_one d.support f (fun i => d i) fun i _ => hf i
  have h0 := (MvPolynomial.isHomogeneous_C σ (G.coeff d)).mul hprod
  rwa [zero_add] at h0

/-- Signed coordinate involution on `Fin 20` induced by swapping `x ↔ y` in `(ℙ¹)³`:
`F₁(y, x) = -F₁(x, y)` and `F₂(y, x, z) = F₂(x, y, z)`. -/
private def swapXYPerm (i : Fin 20) : Fin 20 :=
  match i.val with
  | 0  => ⟨0, by decide⟩
  | 1  => ⟨1, by decide⟩
  | 2  => ⟨2, by decide⟩
  | 3  => ⟨6, by decide⟩
  | 4  => ⟨7, by decide⟩
  | 5  => ⟨8, by decide⟩
  | 6  => ⟨3, by decide⟩
  | 7  => ⟨4, by decide⟩
  | 8  => ⟨5, by decide⟩
  | 9  => ⟨9, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨11, by decide⟩
  | 12 => ⟨12, by decide⟩
  | 13 => ⟨13, by decide⟩
  | 14 => ⟨16, by decide⟩
  | 15 => ⟨17, by decide⟩
  | 16 => ⟨14, by decide⟩
  | 17 => ⟨15, by decide⟩
  | 18 => ⟨18, by decide⟩
  | _  => ⟨19, by decide⟩

private def swapXYSign (i : Fin 20) : ℚ :=
  if i.val < 12 then -1 else 1

private def swapXYLin (i : Fin 20) : MvPolynomial (Fin 20) ℚ :=
  MvPolynomial.C (swapXYSign i) * MvPolynomial.X (swapXYPerm i)

private def swapXYPoly (G : MvPolynomial (Fin 20) ℚ) : MvPolynomial (Fin 20) ℚ :=
  MvPolynomial.bind₁ swapXYLin G

private lemma isHomogeneous_swapXYPoly {G : MvPolynomial (Fin 20) ℚ} {deg : ℕ}
    (hG : G.IsHomogeneous deg) :
    (swapXYPoly G).IsHomogeneous deg := by
  refine isHomogeneous_bind₁_linear hG swapXYLin fun i => ?_
  dsimp [swapXYLin]
  simpa using (MvPolynomial.isHomogeneous_C (Fin 20) (swapXYSign i)).mul
    (MvPolynomial.isHomogeneous_X ℚ (swapXYPerm i))

private lemma eval_swapXYPoly (G : MvPolynomial (Fin 20) ℚ) (x y z : ℤ × ℤ) :
    MvPolynomial.eval (psiRatVec x y z) (swapXYPoly G) =
      MvPolynomial.eval (psiRatVec y x z) G := by
  dsimp [swapXYPoly]
  rw [eval_bind₁_eq]
  congr 2
  funext i
  dsimp [swapXYLin]
  rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  fin_cases i <;>
    { simp only [swapXYSign, swapXYPerm, psiRatVec, intSection20, F1Int, F2Int]
      norm_num only
      push_cast
      ring }

/-! ### Section 2: `3`-Variable Affine Specialization `(u, t, w) = (x₀/x₁, y₀/y₁, z₀/z₁)` -/

/-- `20`-tuple of anticanonical sections on the affine chart `x = (u, 1), y = (t, 1), z = (w, 1)`
in `MvPolynomial (Fin 3) ℚ` (`X 0 = u`, `X 1 = t`, `X 2 = w`). -/
private def affineSectionPoly3 (i : Fin 20) : MvPolynomial (Fin 3) ℚ :=
  let u := MvPolynomial.X (0 : Fin 3)
  let t := MvPolynomial.X (1 : Fin 3)
  let w := MvPolynomial.X (2 : Fin 3)
  let w1 := u - t
  let w2 := u * t - w
  match i.val with
  | 0  => w1 * u * t * w ^ 2
  | 1  => w1 * u * t * w
  | 2  => w1 * u * t
  | 3  => w1 * u * w ^ 2
  | 4  => w1 * u * w
  | 5  => w1 * u
  | 6  => w1 * t * w ^ 2
  | 7  => w1 * t * w
  | 8  => w1 * t
  | 9  => w1 * w ^ 2
  | 10 => w1 * w
  | 11 => w1
  | 12 => w2 * u * t * w
  | 13 => w2 * u * t
  | 14 => w2 * u * w
  | 15 => w2 * u
  | 16 => w2 * t * w
  | 17 => w2 * t
  | 18 => w2 * w
  | _  => w2

private def affinePoly3 (G : MvPolynomial (Fin 20) ℚ) : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.bind₁ affineSectionPoly3 G

/-- Full `6`-variable polynomial vector `(x₀, x₁, y₀, y₁, z₀, z₁)` in `MvPolynomial (Fin 6) ℚ`. -/
private def fullSectionPoly6 (i : Fin 20) : MvPolynomial (Fin 6) ℚ :=
  let x0 := MvPolynomial.X (0 : Fin 6)
  let x1 := MvPolynomial.X (1 : Fin 6)
  let y0 := MvPolynomial.X (2 : Fin 6)
  let y1 := MvPolynomial.X (3 : Fin 6)
  let z0 := MvPolynomial.X (4 : Fin 6)
  let z1 := MvPolynomial.X (5 : Fin 6)
  let w1 := x0 * y1 - x1 * y0
  let w2 := x0 * y0 * z1 - x1 * y1 * z0
  match i.val with
  | 0  => w1 * x0 * y0 * z0 ^ 2
  | 1  => w1 * x0 * y0 * z0 * z1
  | 2  => w1 * x0 * y0 * z1 ^ 2
  | 3  => w1 * x0 * y1 * z0 ^ 2
  | 4  => w1 * x0 * y1 * z0 * z1
  | 5  => w1 * x0 * y1 * z1 ^ 2
  | 6  => w1 * x1 * y0 * z0 ^ 2
  | 7  => w1 * x1 * y0 * z0 * z1
  | 8  => w1 * x1 * y0 * z1 ^ 2
  | 9  => w1 * x1 * y1 * z0 ^ 2
  | 10 => w1 * x1 * y1 * z0 * z1
  | 11 => w1 * x1 * y1 * z1 ^ 2
  | 12 => w2 * x0 * y0 * z0
  | 13 => w2 * x0 * y0 * z1
  | 14 => w2 * x0 * y1 * z0
  | 15 => w2 * x0 * y1 * z1
  | 16 => w2 * x1 * y0 * z0
  | 17 => w2 * x1 * y0 * z1
  | 18 => w2 * x1 * y1 * z0
  | _  => w2 * x1 * y1 * z1

private def fullPoly6 (G : MvPolynomial (Fin 20) ℚ) : MvPolynomial (Fin 6) ℚ :=
  MvPolynomial.bind₁ fullSectionPoly6 G

private lemma eval_fullSectionPoly6_int (x y z : ℤ × ℤ) (i : Fin 20) :
    MvPolynomial.eval ![(x.1 : ℚ), (x.2 : ℚ), (y.1 : ℚ), (y.2 : ℚ), (z.1 : ℚ), (z.2 : ℚ)]
        (fullSectionPoly6 i) =
      psiRatVec x y z i := by
  fin_cases i <;>
    simp [fullSectionPoly6, psiRatVec, intSection20, F1Int, F2Int]

private lemma eval_fullPoly6_int (G : MvPolynomial (Fin 20) ℚ) (x y z : ℤ × ℤ) :
    MvPolynomial.eval ![(x.1 : ℚ), (x.2 : ℚ), (y.1 : ℚ), (y.2 : ℚ), (z.1 : ℚ), (z.2 : ℚ)]
        (fullPoly6 G) =
      MvPolynomial.eval (psiRatVec x y z) G := by
  dsimp [fullPoly6]
  rw [eval_bind₁_eq]
  congr 2
  exact funext (eval_fullSectionPoly6_int x y z)

private lemma eval_affineSectionPoly3_scale {v : Fin 6 → ℚ}
    (hx1 : v 1 ≠ 0) (hy1 : v 3 ≠ 0) (hz1 : v 5 ≠ 0) (i : Fin 20) :
    MvPolynomial.eval ![v 0 / v 1, v 2 / v 3, v 4 / v 5] (affineSectionPoly3 i) =
      ((v 1)⁻¹ ^ 2 * (v 3)⁻¹ ^ 2 * (v 5)⁻¹ ^ 2) *
        MvPolynomial.eval v (fullSectionPoly6 i) := by
  fin_cases i <;>
    simp only [affineSectionPoly3, fullSectionPoly6, map_mul, map_sub, map_pow,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    field_simp [hx1, hy1, hz1]

private lemma eval_affinePoly3_scale {G : MvPolynomial (Fin 20) ℚ} {deg : ℕ}
    (hG : G.IsHomogeneous deg) {v : Fin 6 → ℚ}
    (hx1 : v 1 ≠ 0) (hy1 : v 3 ≠ 0) (hz1 : v 5 ≠ 0) :
    MvPolynomial.eval ![v 0 / v 1, v 2 / v 3, v 4 / v 5] (affinePoly3 G) =
      ((v 1)⁻¹ ^ 2 * (v 3)⁻¹ ^ 2 * (v 5)⁻¹ ^ 2) ^ deg *
        MvPolynomial.eval v (fullPoly6 G) := by
  dsimp [affinePoly3, fullPoly6]
  rw [eval_bind₁_eq, eval_bind₁_eq]
  simp_rw [eval_affineSectionPoly3_scale hx1 hy1 hz1]
  exact eval_homog_smul20 hG ((v 1)⁻¹ ^ 2 * (v 3)⁻¹ ^ 2 * (v 5)⁻¹ ^ 2) _

private lemma eval_affinePoly3_int_eq_zero {G : MvPolynomial (Fin 20) ℚ} {deg : ℕ}
    (hG : G.IsHomogeneous deg) {x y z : ℤ × ℤ}
    (hx2 : x.2 ≠ 0) (hy2 : y.2 ≠ 0) (hz2 : z.2 ≠ 0)
    (heval0 : MvPolynomial.eval (psiRatVec x y z) G = 0) :
    MvPolynomial.eval ![(x.1 : ℚ) / (x.2 : ℚ), (y.1 : ℚ) / (y.2 : ℚ), (z.1 : ℚ) / (z.2 : ℚ)]
      (affinePoly3 G) = 0 := by
  let v : Fin 6 → ℚ := ![(x.1 : ℚ), (x.2 : ℚ), (y.1 : ℚ), (y.2 : ℚ), (z.1 : ℚ), (z.2 : ℚ)]
  have hv1 : v 1 ≠ 0 := by dsimp [v]; exact Int.cast_ne_zero.mpr hx2
  have hv3 : v 3 ≠ 0 := by dsimp [v]; exact Int.cast_ne_zero.mpr hy2
  have hv5 : v 5 ≠ 0 := by dsimp [v]; exact Int.cast_ne_zero.mpr hz2
  have hsc := eval_affinePoly3_scale hG hv1 hv3 hv5
  dsimp [v] at hsc
  rw [hsc, eval_fullPoly6_int, heval0, mul_zero]

private lemma affinePoly3_ne_zero {G : MvPolynomial (Fin 20) ℚ} {deg : ℕ}
    (hG : G.IsHomogeneous deg)
    (hnz : ∃ x₀ y₀ z₀ : ℤ × ℤ, MvPolynomial.eval (psiRatVec x₀ y₀ z₀) G ≠ 0) :
    affinePoly3 G ≠ 0 := by
  intro hzero
  obtain ⟨x₀, y₀, z₀, hne⟩ := hnz
  have hfull_ne : fullPoly6 G ≠ 0 := by
    intro hf0
    apply hne
    rw [← eval_fullPoly6_int, hf0, map_zero]
  have hprod_zero :
      MvPolynomial.X (1 : Fin 6) * MvPolynomial.X (3 : Fin 6) *
        MvPolynomial.X (5 : Fin 6) * fullPoly6 G = 0 := by
    apply MvPolynomial.funext
    intro v
    simp only [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases hv1 : v 1 = 0
    · simp [hv1]
    · by_cases hv3 : v 3 = 0
      · simp [hv3]
      · by_cases hv5 : v 5 = 0
        · simp [hv5]
        · have hsc := eval_affinePoly3_scale hG hv1 hv3 hv5
          rw [hzero, map_zero] at hsc
          have hfac_ne : ((v 1)⁻¹ ^ 2 * (v 3)⁻¹ ^ 2 * (v 5)⁻¹ ^ 2) ^ deg ≠ 0 :=
            pow_ne_zero deg (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hv1))
              (pow_ne_zero 2 (inv_ne_zero hv3))) (pow_ne_zero 2 (inv_ne_zero hv5)))
          have hev0 : MvPolynomial.eval v (fullPoly6 G) = 0 :=
            (mul_eq_zero.mp hsc.symm).resolve_left hfac_ne
          simp [hev0]
  have hX1 : (MvPolynomial.X (1 : Fin 6) : MvPolynomial (Fin 6) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 1
  have hX3 : (MvPolynomial.X (3 : Fin 6) : MvPolynomial (Fin 6) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 3
  have hX5 : (MvPolynomial.X (5 : Fin 6) : MvPolynomial (Fin 6) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 5
  have h135 : MvPolynomial.X (1 : Fin 6) * MvPolynomial.X (3 : Fin 6) *
      MvPolynomial.X (5 : Fin 6) ≠ 0 := mul_ne_zero (mul_ne_zero hX1 hX3) hX5
  exact hfull_ne ((mul_eq_zero.mp hprod_zero).resolve_left h135)

/-! ### Section 3: Canonical `ℙ¹(ℚ)` Rational-Root Finset Bounds -/

/-- Canonical integer pair `(r.num, r.den)` attached to a rational `r ∈ ℚ`. -/
private def ratToCanon2 (r : ℚ) : ℤ × ℤ :=
  (r.num, (r.den : ℤ))

private lemma isCanon2_ratToCanon2 (r : ℚ) : IsCanon2 (ratToCanon2 r) := by
  refine ⟨?_, Or.inl (Nat.cast_pos.mpr r.pos)⟩
  dsimp [ratToCanon2, Int.gcd]
  simpa using r.reduced

private lemma eq_ratToCanon2_of_div_eq {p : ℤ × ℤ} {r : ℚ}
    (hp : IsCanon2 p) (hp2 : 0 < p.2) (hdiv : (p.1 : ℚ) / (p.2 : ℚ) = r) :
    p = ratToCanon2 r := by
  have hp2_ne : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp2.ne'
  have hrden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  let lval : ℚ := (p.2 : ℚ) / (r.den : ℚ)
  have hl_ne : lval ≠ 0 := div_ne_zero hp2_ne hrden_ne
  let l : ℚˣ := Units.mk0 lval hl_ne
  have hscale : ((p.1 : ℚ), (p.2 : ℚ)) =
      ((l : ℚ) * ((ratToCanon2 r).1 : ℚ), (l : ℚ) * ((ratToCanon2 r).2 : ℚ)) := by
    apply Prod.ext
    · dsimp [l, lval, ratToCanon2]
      have hp1 : (p.1 : ℚ) = r * (p.2 : ℚ) := (div_eq_iff hp2_ne).mp hdiv
      conv_lhs => rw [hp1, ← Rat.num_div_den r]
      field_simp [hrden_ne]
    · dsimp [l, lval, ratToCanon2]
      push_cast
      exact (div_mul_cancel₀ (p.2 : ℚ) hrden_ne).symm
  exact (canon2_unique_of_scaled (isCanon2_ratToCanon2 r) hp hscale).1

private lemma filter_canon2_eval_zero_subset {P : Polynomial ℚ} (hP : P ≠ 0)
    (S : Finset (ℤ × ℤ)) :
    S.filter (fun p => IsCanon2 p ∧ 0 < p.2 ∧ P.eval ((p.1 : ℚ) / (p.2 : ℚ)) = 0) ⊆
      P.roots.toFinset.image ratToCanon2 := by
  intro p hp
  obtain ⟨_, hcan, hp2, hev0⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_image.mpr ⟨(p.1 : ℚ) / (p.2 : ℚ), ?_,
    (eq_ratToCanon2_of_div_eq hcan hp2 rfl).symm⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
  exact hev0

private lemma card_filter_canon2_eval_zero_le {P : Polynomial ℚ} (hP : P ≠ 0)
    (S : Finset (ℤ × ℤ)) :
    (S.filter (fun p => IsCanon2 p ∧ 0 < p.2 ∧ P.eval ((p.1 : ℚ) / (p.2 : ℚ)) = 0)).card ≤
      P.natDegree := by
  calc (S.filter (fun p => IsCanon2 p ∧ 0 < p.2 ∧ P.eval ((p.1 : ℚ) / (p.2 : ℚ)) = 0)).card
      ≤ (P.roots.toFinset.image ratToCanon2).card :=
        Finset.card_le_card (filter_canon2_eval_zero_subset hP S)
    _ ≤ P.roots.toFinset.card := Finset.card_image_le
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P

/-! ### Section 4: Polynomial Elimination and Analytic Fiber-Sum Helpers -/

/-- Express `A ∈ ℚ[u, t, w]` as a univariate polynomial in `t = X 1` over `ℚ[u, w]`. -/
private def polyT (A : MvPolynomial (Fin 3) ℚ) : Polynomial (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
    ![Polynomial.C (MvPolynomial.X 0), Polynomial.X, Polynomial.C (MvPolynomial.X 1)] A

private lemma eval_map_polyT (A : MvPolynomial (Fin 3) ℚ) (u t w : ℚ) :
    ((polyT A).map (MvPolynomial.eval ![u, w])).eval t =
      MvPolynomial.eval ![u, t, w] A := by
  induction A using MvPolynomial.induction_on with
  | C a => simp [polyT]
  | add p q hp hq =>
      have hadd : polyT (p + q) = polyT p + polyT q := by
        dsimp [polyT]; exact MvPolynomial.eval₂_add _ _
      rw [hadd, Polynomial.map_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i hp =>
      have hmul : polyT (p * MvPolynomial.X i) = polyT p * polyT (MvPolynomial.X i) := by
        dsimp [polyT]; exact MvPolynomial.eval₂_mul _ _
      rw [hmul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hp]
      fin_cases i <;> simp [polyT]

private lemma polyT_ne_zero {A : MvPolynomial (Fin 3) ℚ} (hA : A ≠ 0) :
    polyT A ≠ 0 := by
  intro h0
  apply hA
  apply MvPolynomial.funext
  intro v
  have hv_eq : (![v 0, v 1, v 2] : Fin 3 → ℚ) = v := by
    ext i; fin_cases i <;> rfl
  rw [← hv_eq, ← eval_map_polyT, h0, Polynomial.map_zero, Polynomial.eval_zero, map_zero]

/-- Express `C ∈ ℚ[u, w]` as a univariate polynomial in `u = X 0` over `ℚ[w]`. -/
private def polyUW (C : MvPolynomial (Fin 2) ℚ) : Polynomial (Polynomial ℚ) :=
  MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C)
    ![Polynomial.X, Polynomial.C Polynomial.X] C

private lemma eval_map_polyUW (C : MvPolynomial (Fin 2) ℚ) (u w : ℚ) :
    ((polyUW C).map (Polynomial.evalRingHom w)).eval u =
      MvPolynomial.eval ![u, w] C := by
  induction C using MvPolynomial.induction_on with
  | C a => simp [polyUW]
  | add p q hp hq =>
      have hadd : polyUW (p + q) = polyUW p + polyUW q := by
        dsimp [polyUW]; exact MvPolynomial.eval₂_add _ _
      rw [hadd, Polynomial.map_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i hp =>
      have hmul : polyUW (p * MvPolynomial.X i) = polyUW p * polyUW (MvPolynomial.X i) := by
        dsimp [polyUW]; exact MvPolynomial.eval₂_mul _ _
      rw [hmul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hp]
      fin_cases i <;> simp [polyUW]

private lemma polyUW_ne_zero {C : MvPolynomial (Fin 2) ℚ} (hC : C ≠ 0) :
    polyUW C ≠ 0 := by
  intro h0
  apply hC
  apply MvPolynomial.funext
  intro v
  have hv_eq : (![v 0, v 1] : Fin 2 → ℚ) = v := by
    ext i; fin_cases i <;> rfl
  rw [← hv_eq, ← eval_map_polyUW, h0, Polynomial.map_zero, Polynomial.eval_zero, map_zero]

/-- Express `C ∈ ℚ[u, w]` as a univariate polynomial in `w = X 1` over `ℚ[u]`. -/
private def polyWU (C : MvPolynomial (Fin 2) ℚ) : Polynomial (Polynomial ℚ) :=
  MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C Polynomial.X, Polynomial.X] C

private lemma eval_map_polyWU (C : MvPolynomial (Fin 2) ℚ) (u w : ℚ) :
    ((polyWU C).map (Polynomial.evalRingHom u)).eval w =
      MvPolynomial.eval ![u, w] C := by
  induction C using MvPolynomial.induction_on with
  | C a => simp [polyWU]
  | add p q hp hq =>
      have hadd : polyWU (p + q) = polyWU p + polyWU q := by
        dsimp [polyWU]; exact MvPolynomial.eval₂_add _ _
      rw [hadd, Polynomial.map_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i hp =>
      have hmul : polyWU (p * MvPolynomial.X i) = polyWU p * polyWU (MvPolynomial.X i) := by
        dsimp [polyWU]; exact MvPolynomial.eval₂_mul _ _
      rw [hmul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hp]
      fin_cases i <;> simp [polyWU]

private lemma polyWU_ne_zero {C : MvPolynomial (Fin 2) ℚ} (hC : C ≠ 0) :
    polyWU C ≠ 0 := by
  intro h0
  apply hC
  apply MvPolynomial.funext
  intro v
  have hv_eq : (![v 0, v 1] : Fin 2 → ℚ) = v := by
    ext i; fin_cases i <;> rfl
  rw [← hv_eq, ← eval_map_polyWU, h0, Polynomial.map_zero, Polynomial.eval_zero, map_zero]

private lemma exists_coeff_ne_zero {R : Type*} [Semiring R] {P : Polynomial R} (hP : P ≠ 0) :
    ∃ m : ℕ, P.coeff m ≠ 0 := by
  by_contra h
  push Not at h
  exact hP (Polynomial.ext fun m => by simp [h m])

private lemma card_intBox2_le {M : ℕ} (hM : 1 ≤ M) :
    (intBox2 M).card ≤ 9 * M ^ 2 := by
  unfold intBox2
  rw [Finset.card_product]
  have hI : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card ≤ 3 * M := by
    rw [Int.card_Icc]
    omega
  calc (Finset.Icc (-(M : ℤ)) (M : ℤ)).card * (Finset.Icc (-(M : ℤ)) (M : ℤ)).card
      ≤ (3 * M) * (3 * M) := Nat.mul_le_mul hI hI
    _ = 9 * M ^ 2 := by ring

private lemma card_maxNorm2_shell_le {N : ℕ} (hN : 1 ≤ N) :
    ((intBox2 N).filter fun p => MaxNorm2 p = N).card ≤ 12 * N := by
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let E : Finset ℤ := {(N : ℤ), -(N : ℤ)}
  have hsub : (intBox2 N).filter (fun p => MaxNorm2 p = N) ⊆ (E ×ˢ I) ∪ (I ×ˢ E) := by
    intro ⟨a, b⟩ hp
    obtain ⟨hbox, hmax⟩ := Finset.mem_filter.mp hp
    obtain ⟨haI, hbI⟩ := Finset.mem_product.mp hbox
    unfold MaxNorm2 at hmax
    dsimp at hmax
    rcases max_choice a.natAbs b.natAbs with h1 | h2
    · apply Finset.mem_union_left
      refine Finset.mem_product.mpr ⟨?_, hbI⟩
      have habs : a.natAbs = N := h1 ▸ hmax
      rcases Int.natAbs_eq a with hpos | hneg
      · exact Finset.mem_insert.mpr (Or.inl (by omega))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by omega)))
    · apply Finset.mem_union_right
      refine Finset.mem_product.mpr ⟨haI, ?_⟩
      have habs : b.natAbs = N := h2 ▸ hmax
      rcases Int.natAbs_eq b with hpos | hneg
      · exact Finset.mem_insert.mpr (Or.inl (by omega))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by omega)))
  have hE_le : E.card ≤ 2 := Finset.card_le_two
  have hI_le : I.card ≤ 3 * N := by
    dsimp [I]; rw [Int.card_Icc]; omega
  calc ((intBox2 N).filter fun p => MaxNorm2 p = N).card
      ≤ ((E ×ˢ I) ∪ (I ×ˢ E)).card := Finset.card_le_card hsub
    _ ≤ (E ×ˢ I).card + (I ×ˢ E).card := Finset.card_union_le _ _
    _ = E.card * I.card + I.card * E.card := by simp [Finset.card_product]
    _ ≤ 2 * (3 * N) + (3 * N) * 2 :=
        Nat.add_le_add (Nat.mul_le_mul hE_le hI_le) (Nat.mul_le_mul hI_le hE_le)
    _ = 12 * N := by ring

/-- Hyperbola bound on pairs `(x, z)` in folded triples (`(MaxNorm2 x * MaxNorm2 z)² ≤ B_nat`). -/
private lemma card_xz_hyperbola_le {B_nat : ℕ} (hB : 1 ≤ B_nat) :
    ((((intBox2 B_nat ×ˢ intBox2 B_nat).filter fun xz =>
        1 ≤ MaxNorm2 xz.1 ∧ 1 ≤ MaxNorm2 xz.2 ∧
        (MaxNorm2 xz.1 * MaxNorm2 xz.2) ^ 2 ≤ B_nat).card : ℝ)) ≤
      108 * (B_nat : ℝ) * (1 + Real.log (B_nat : ℝ)) := by
  let S := Nat.sqrt B_nat
  have hS_pos : 1 ≤ S := by
    have : Nat.sqrt 1 ≤ Nat.sqrt B_nat := Nat.sqrt_le_sqrt hB
    simpa [S] using this
  have hS_sq : S ^ 2 ≤ B_nat := by simpa [S, sq] using Nat.sqrt_le B_nat
  have hS_le_B : S ≤ B_nat := le_trans (by nlinarith) hS_sq
  let ZShell (Z : ℕ) := (intBox2 Z).filter fun z => MaxNorm2 z = Z
  let PairShell (Z : ℕ) := intBox2 (S / Z) ×ˢ ZShell Z
  have hsub : (intBox2 B_nat ×ˢ intBox2 B_nat).filter
      (fun xz => 1 ≤ MaxNorm2 xz.1 ∧ 1 ≤ MaxNorm2 xz.2 ∧
        (MaxNorm2 xz.1 * MaxNorm2 xz.2) ^ 2 ≤ B_nat) ⊆
      (Finset.Icc 1 S).biUnion PairShell := by
    intro ⟨x, z⟩ hxz
    obtain ⟨_, hx1, hz1, hsq⟩ := Finset.mem_filter.mp hxz
    have hprod_S : MaxNorm2 x * MaxNorm2 z ≤ S :=
      Nat.le_sqrt.mpr (by simpa [sq] using hsq)
    have hz_le_S : MaxNorm2 z ≤ S := (Nat.le_mul_of_pos_left _ hx1).trans hprod_S
    have hx_le_div : MaxNorm2 x ≤ S / MaxNorm2 z :=
      (Nat.le_div_iff_mul_le hz1).mpr hprod_S
    exact Finset.mem_biUnion.mpr
      ⟨MaxNorm2 z, Finset.mem_Icc.mpr ⟨hz1, hz_le_S⟩,
       Finset.mem_product.mpr ⟨mem_intBox2_iff.mpr hx_le_div,
         Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr le_rfl, rfl⟩⟩⟩
  have hnat_le : (((intBox2 B_nat ×ˢ intBox2 B_nat).filter
      (fun xz => 1 ≤ MaxNorm2 xz.1 ∧ 1 ≤ MaxNorm2 xz.2 ∧
        (MaxNorm2 xz.1 * MaxNorm2 xz.2) ^ 2 ≤ B_nat)).card : ℝ) ≤
      ∑ Z ∈ Finset.Icc 1 S, ((PairShell Z).card : ℝ) := by
    have hn : (((intBox2 B_nat ×ˢ intBox2 B_nat).filter
        (fun xz => 1 ≤ MaxNorm2 xz.1 ∧ 1 ≤ MaxNorm2 xz.2 ∧
          (MaxNorm2 xz.1 * MaxNorm2 xz.2) ^ 2 ≤ B_nat)).card) ≤
        ∑ Z ∈ Finset.Icc 1 S, (PairShell Z).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hn
  have hshell_le : ∀ Z ∈ Finset.Icc 1 S,
      ((PairShell Z).card : ℝ) ≤ 108 * (B_nat : ℝ) * ((1 : ℝ) / (Z : ℝ)) := by
    intro Z hZ
    obtain ⟨hZ1, hZS⟩ := Finset.mem_Icc.mp hZ
    have hdiv1 : 1 ≤ S / Z := (Nat.le_div_iff_mul_le hZ1).mpr (by simpa using hZS)
    have hcard_nat : (PairShell Z).card ≤ 108 * Z * (S / Z) ^ 2 := by
      dsimp [PairShell]
      rw [Finset.card_product]
      calc (intBox2 (S / Z)).card * (ZShell Z).card
          ≤ (9 * (S / Z) ^ 2) * (12 * Z) :=
            Nat.mul_le_mul (card_intBox2_le hdiv1) (card_maxNorm2_shell_le hZ1)
        _ = 108 * Z * (S / Z) ^ 2 := by ring
    have hdiv_r : ((S / Z : ℕ) : ℝ) ≤ (S : ℝ) / (Z : ℝ) := by
      have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ1
      rw [le_div_iff₀ hZ_pos]
      exact_mod_cast Nat.div_mul_le_self S Z
    have hZ_ne : (Z : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ1
      exact this.ne'
    calc ((PairShell Z).card : ℝ)
        ≤ 108 * (Z : ℝ) * (((S / Z : ℕ) : ℝ) ^ 2) := by exact_mod_cast hcard_nat
      _ ≤ 108 * (Z : ℝ) * (((S : ℝ) / (Z : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv_r 2) (by positivity)
      _ = 108 * ((S : ℝ) ^ 2) * ((1 : ℝ) / (Z : ℝ)) := by field_simp [hZ_ne]
      _ ≤ 108 * (B_nat : ℝ) * ((1 : ℝ) / (Z : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hS_sq) (by norm_num))
            (by positivity)
  calc ((((intBox2 B_nat ×ˢ intBox2 B_nat).filter fun xz =>
          1 ≤ MaxNorm2 xz.1 ∧ 1 ≤ MaxNorm2 xz.2 ∧
          (MaxNorm2 xz.1 * MaxNorm2 xz.2) ^ 2 ≤ B_nat).card : ℝ))
      ≤ ∑ Z ∈ Finset.Icc 1 S, ((PairShell Z).card : ℝ) := hnat_le
    _ ≤ ∑ Z ∈ Finset.Icc 1 S, (108 * (B_nat : ℝ) * ((1 : ℝ) / (Z : ℝ))) :=
        Finset.sum_le_sum hshell_le
    _ = 108 * (B_nat : ℝ) * (∑ Z ∈ Finset.Icc 1 S, (1 : ℝ) / (Z : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 108 * (B_nat : ℝ) * (1 + Real.log (S : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_Icc_le_one_add_log hS_pos) (by positivity)
    _ ≤ 108 * (B_nat : ℝ) * (1 + Real.log (B_nat : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_right (Real.log_le_log (by exact_mod_cast hS_pos)
            (by exact_mod_cast hS_le_B)) 1) (by positivity)

private lemma sum_log_div_Icc_le {K : ℕ} (hK : 1 ≤ K) :
    (∑ q ∈ Finset.Icc 1 K, Real.log ((K : ℝ) / (q : ℝ))) ≤ (K : ℝ) := by
  induction K with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
        have hk_ne : (k : ℝ) ≠ 0 := by
          have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
          exact this.ne'
        have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [div_self hk1_ne, Real.log_one, add_zero]
        have hstep : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (1 : ℝ) / (k : ℝ) := by
          have hpos : 0 < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
          have h1 := Real.log_le_sub_one_of_pos hpos
          have hsub : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = (1 : ℝ) / (k : ℝ) := by
            push_cast; field_simp [hk_ne]; ring
          rwa [hsub] at h1
        have hpt : ∀ q ∈ Finset.Icc 1 k,
            Real.log (((k + 1 : ℕ) : ℝ) / (q : ℝ)) ≤
              Real.log ((k : ℝ) / (q : ℝ)) + (1 : ℝ) / (k : ℝ) := by
          intro q hq
          have hq_pos : (0 : ℝ) < (q : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp hq).1
          have hsplit : ((k + 1 : ℕ) : ℝ) / (q : ℝ) =
              ((k : ℝ) / (q : ℝ)) * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
            field_simp [hk_ne, hq_pos.ne']
          rw [hsplit, Real.log_mul (by positivity) (by positivity)]
          linarith
        calc (∑ q ∈ Finset.Icc 1 k, Real.log (((k + 1 : ℕ) : ℝ) / (q : ℝ)))
            ≤ ∑ q ∈ Finset.Icc 1 k, (Real.log ((k : ℝ) / (q : ℝ)) + (1 : ℝ) / (k : ℝ)) :=
              Finset.sum_le_sum hpt
          _ = (∑ q ∈ Finset.Icc 1 k, Real.log ((k : ℝ) / (q : ℝ))) +
              (k : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
                Nat.add_sub_cancel, nsmul_eq_mul]
          _ = (∑ q ∈ Finset.Icc 1 k, Real.log ((k : ℝ) / (q : ℝ))) + 1 := by
              rw [mul_one_div_cancel hk_ne]
          _ ≤ (k : ℝ) + 1 := add_le_add_left (ih hk_pos) 1
          _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma sum_divisors_mul_one_add_log_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ n ∈ Finset.Icc 1 M,
      (n.divisors.card : ℝ) * (1 + Real.log ((M : ℝ) / (n : ℝ)))) ≤
      3 * (M : ℝ) * (1 + Real.log (M : ℝ)) := by
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hdiv_eq : ∀ n ∈ Finset.Icc 1 M,
      (n.divisors.card : ℝ) =
        ∑ d ∈ Finset.Icc 1 M, if d ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
    rw [Finset.sum_boole]
    congr 2
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hn1,
      (Nat.le_of_dvd hn1 hd).trans hnM⟩, hd⟩, fun ⟨_, hd⟩ => ⟨hd, by omega⟩⟩
  have hswap :
      (∑ n ∈ Finset.Icc 1 M,
        (n.divisors.card : ℝ) * (1 + Real.log ((M : ℝ) / (n : ℝ)))) =
      ∑ d ∈ Finset.Icc 1 M,
        ∑ n ∈ (Finset.Icc 1 M).filter (fun n => d ∣ n),
          (1 + Real.log ((M : ℝ) / (n : ℝ))) := by
    calc (∑ n ∈ Finset.Icc 1 M,
            (n.divisors.card : ℝ) * (1 + Real.log ((M : ℝ) / (n : ℝ))))
        = ∑ n ∈ Finset.Icc 1 M,
            (∑ d ∈ Finset.Icc 1 M,
              if d ∣ n then (1 + Real.log ((M : ℝ) / (n : ℝ))) else 0) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [hdiv_eq n hn, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          split_ifs <;> ring
      _ = ∑ d ∈ Finset.Icc 1 M,
            ∑ n ∈ Finset.Icc 1 M,
              if d ∣ n then (1 + Real.log ((M : ℝ) / (n : ℝ))) else 0 :=
          Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 M,
            ∑ n ∈ (Finset.Icc 1 M).filter (fun n => d ∣ n),
              (1 + Real.log ((M : ℝ) / (n : ℝ))) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.sum_filter]
  rw [hswap]
  have hd_bound : ∀ d ∈ Finset.Icc 1 M,
      (∑ n ∈ (Finset.Icc 1 M).filter (fun n => d ∣ n),
        (1 + Real.log ((M : ℝ) / (n : ℝ)))) ≤ 3 * (M : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
    intro d hd
    obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
    let K := M / d
    have hK1 : 1 ≤ K := (Nat.le_div_iff_mul_le hd1).mpr (by simpa using hdM)
    have hbij :
        (∑ n ∈ (Finset.Icc 1 M).filter (fun n => d ∣ n),
          (1 + Real.log ((M : ℝ) / (n : ℝ)))) =
        ∑ q ∈ Finset.Icc 1 K, (1 + Real.log ((M : ℝ) / (((d * q : ℕ) : ℝ)))) := by
      symm
      refine Finset.sum_bij (fun q _ => d * q) ?_ ?_ ?_ ?_
      · intro q hq
        obtain ⟨hq1, hqK⟩ := Finset.mem_Icc.mp hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hq1, ?_⟩, dvd_mul_right d q⟩
        calc d * q ≤ d * K := Nat.mul_le_mul_left d hqK
          _ ≤ M := Nat.mul_div_le M d
      · intro q₁ _ q₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left hd1 heq
      · intro n hn
        obtain ⟨hnI, hdn⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hnI
        let q := n / d
        have hmul : d * q = n := Nat.mul_div_cancel' hdn
        have hq1 : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with hq0 | hqp
          · exfalso; rw [hq0, mul_zero] at hmul; omega
          · exact hqp
        have hqK : q ≤ K := Nat.div_le_div_right hnM
        exact ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqK⟩, hmul⟩
      · intro _ _; rfl
    rw [hbij]
    have hM_lt : M ≤ 2 * K * d := by
      have h1 : M < d * (K + 1) := by
        dsimp [K]
        rw [mul_add, mul_one]
        have hmod := Nat.div_add_mod M d
        have hlt := Nat.mod_lt M hd1
        omega
      have h2 : d * (K + 1) ≤ 2 * K * d := by
        calc d * (K + 1) ≤ d * (K + K) := Nat.mul_le_mul_left d (Nat.add_le_add_left hK1 K)
          _ = 2 * K * d := by ring
      exact h1.le.trans h2
    have hpt_q : ∀ q ∈ Finset.Icc 1 K,
        1 + Real.log ((M : ℝ) / (((d * q : ℕ) : ℝ))) ≤
          2 + Real.log ((K : ℝ) / (q : ℝ)) := by
      intro q hq
      obtain ⟨hq1, _⟩ := Finset.mem_Icc.mp hq
      have hd_ne : (d : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        exact this.ne'
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hratio : (M : ℝ) / (((d * q : ℕ) : ℝ)) ≤ 2 * ((K : ℝ) / (q : ℝ)) := by
        have hMr : (M : ℝ) ≤ 2 * (K : ℝ) * (d : ℝ) := by exact_mod_cast hM_lt
        calc (M : ℝ) / (((d * q : ℕ) : ℝ))
            ≤ (2 * (K : ℝ) * (d : ℝ)) / ((d : ℝ) * (q : ℝ)) := by
              push_cast
              exact div_le_div_of_nonneg_right hMr (by positivity)
          _ = 2 * ((K : ℝ) / (q : ℝ)) := by field_simp [hd_ne, hq_pos.ne']
      calc 1 + Real.log ((M : ℝ) / (((d * q : ℕ) : ℝ)))
          ≤ 1 + Real.log (2 * ((K : ℝ) / (q : ℝ))) :=
            add_le_add le_rfl (Real.log_le_log (by positivity) hratio)
        _ = 1 + Real.log 2 + Real.log ((K : ℝ) / (q : ℝ)) := by
            rw [Real.log_mul (by norm_num) (by positivity)]; ring
        _ ≤ 2 + Real.log ((K : ℝ) / (q : ℝ)) := by linarith
    have hK_le : (K : ℝ) ≤ (M : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      rw [mul_one_div, le_div_iff₀ hd_pos]
      exact_mod_cast Nat.div_mul_le_self M d
    calc (∑ q ∈ Finset.Icc 1 K, (1 + Real.log ((M : ℝ) / (((d * q : ℕ) : ℝ)))))
        ≤ ∑ q ∈ Finset.Icc 1 K, (2 + Real.log ((K : ℝ) / (q : ℝ))) :=
          Finset.sum_le_sum hpt_q
      _ = 2 * (K : ℝ) + ∑ q ∈ Finset.Icc 1 K, Real.log ((K : ℝ) / (q : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul]
          ring
      _ ≤ 2 * (K : ℝ) + (K : ℝ) := add_le_add le_rfl (sum_log_div_Icc_le hK1)
      _ = 3 * (K : ℝ) := by ring
      _ ≤ 3 * ((M : ℝ) * ((1 : ℝ) / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hK_le (by norm_num)
      _ = 3 * (M : ℝ) * ((1 : ℝ) / (d : ℝ)) := by ring
  calc (∑ d ∈ Finset.Icc 1 M,
          ∑ n ∈ (Finset.Icc 1 M).filter (fun n => d ∣ n),
            (1 + Real.log ((M : ℝ) / (n : ℝ))))
      ≤ ∑ d ∈ Finset.Icc 1 M, (3 * (M : ℝ) * ((1 : ℝ) / (d : ℝ))) :=
        Finset.sum_le_sum hd_bound
    _ = 3 * (M : ℝ) * (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 3 * (M : ℝ) * (1 + Real.log (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_Icc_le_one_add_log hM) (by positivity)

private lemma sum_sQuad_box_fixed_x_le {x₀ : ℤ × ℤ} (hx₀ : x₀ ≠ (0, 0))
    {Z₀ : ℕ} (hZ₀ : 1 ≤ Z₀) :
    let X₀ : ℕ := MaxNorm2 x₀
    let M : ℕ := 16 * X₀ ^ 2 * Z₀
    (∑ z ∈ (intBox2 (2 * Z₀)).filter (fun z => sQuad z x₀ ≠ 0),
      ((sQuad z x₀).natAbs.divisors.card : ℝ) *
        (1 + Real.log ((M : ℝ) / ((sQuad z x₀).natAbs : ℝ)))) ≤
      30 * (Z₀ : ℝ) * (M : ℝ) * (1 + Real.log (M : ℝ)) := by
  intro X₀ M
  have hX₀_pos : 1 ≤ X₀ := by
    dsimp [X₀]; unfold MaxNorm2
    by_contra h
    have h1 : x₀.1.natAbs = 0 := by omega
    have h2 : x₀.2.natAbs = 0 := by omega
    exact hx₀ (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
  have hM_pos : 1 ≤ M :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos hX₀_pos)) hZ₀
  let f (m : ℤ) : ℝ :=
    (m.natAbs.divisors.card : ℝ) * (1 + Real.log ((M : ℝ) / (m.natAbs : ℝ)))
  let J := (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0
  have hf_nn : ∀ m ∈ J, 0 ≤ f m := by
    intro m hm
    obtain ⟨hm0, hmI⟩ := Finset.mem_erase.mp hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmI
    have hm1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm0
    have hmM : m.natAbs ≤ M := by omega
    have hge1 : (1 : ℝ) ≤ (M : ℝ) / (m.natAbs : ℝ) :=
      (one_le_div (by exact_mod_cast hm1)).mpr (by exact_mod_cast hmM)
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (Real.log_nonneg hge1))
  have hJ_sum : (∑ m ∈ J, f m) ≤ 6 * (M : ℝ) * (1 + Real.log (M : ℝ)) := by
    let J_pos := Finset.Icc (1 : ℤ) (M : ℤ)
    let J_neg := Finset.Icc (-(M : ℤ)) (-1 : ℤ)
    have hJ_sub : J ⊆ J_pos ∪ J_neg := by
      intro m hm
      obtain ⟨hm0, hmI⟩ := Finset.mem_erase.mp hm
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmI
      rcases lt_or_gt_of_ne hm0 with hlt | hgt
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hlo, by omega⟩)
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, hhi⟩)
    have hdisj : Disjoint J_pos J_neg := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      have h1 := (Finset.mem_Icc.mp hm1).1
      have h2 := (Finset.mem_Icc.mp hm2).2
      omega
    have hJ_eq : J_pos ∪ J_neg = J := by
      apply Finset.Subset.antisymm
      · intro m hm
        rcases Finset.mem_union.mp hm with h1 | h2
        · obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp h1
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hb⟩⟩
        · obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp h2
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨ha, by omega⟩⟩
      · exact hJ_sub
    have hpos_eq : (∑ m ∈ J_pos, f m) =
        ∑ n ∈ Finset.Icc 1 M,
          (n.divisors.card : ℝ) * (1 + Real.log ((M : ℝ) / (n : ℝ))) := by
      symm
      refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
      · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro n₁ _ n₂ _ heq; exact Int.ofNat.inj heq
      · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
        exact ⟨m.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.natAbs_of_nonneg (by omega)⟩
      · intro n _; dsimp [f]
    have hneg_eq : (∑ m ∈ J_neg, f m) =
        ∑ n ∈ Finset.Icc 1 M,
          (n.divisors.card : ℝ) * (1 + Real.log ((M : ℝ) / (n : ℝ))) := by
      symm
      refine Finset.sum_bij (fun n _ => -(n : ℤ)) ?_ ?_ ?_ ?_
      · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro n₁ _ n₂ _ heq; omega
      · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
        exact ⟨m.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n _; dsimp [f]; simp
    rw [← hJ_eq, Finset.sum_union hdisj, hpos_eq, hneg_eq]
    linarith [sum_divisors_mul_one_add_log_le hM_pos]
  let I := Finset.Icc (-((2 * Z₀ : ℕ) : ℤ)) ((2 * Z₀ : ℕ) : ℤ)
  have hI_card : (I.card : ℝ) ≤ 5 * (Z₀ : ℝ) := by
    have hn : I.card ≤ 5 * Z₀ := by dsimp [I]; rw [Int.card_Icc]; omega
    exact_mod_cast hn
  have hS_in_J : ∀ z ∈ intBox2 (2 * Z₀), sQuad z x₀ ≠ 0 → sQuad z x₀ ∈ J := by
    intro z hz hne
    have hz_max : MaxNorm2 z ≤ 2 * Z₀ := mem_intBox2_iff.mp hz
    have hnat : (sQuad z x₀).natAbs ≤ M := by
      unfold sQuad
      have hx1 : x₀.1.natAbs ≤ X₀ := le_max_left _ _
      have hx2 : x₀.2.natAbs ≤ X₀ := le_max_right _ _
      have hz1 : z.1.natAbs ≤ 2 * Z₀ := (le_max_left _ _).trans hz_max
      have hz2 : z.2.natAbs ≤ 2 * Z₀ := (le_max_right _ _).trans hz_max
      calc (z.2 * x₀.1 ^ 2 - z.1 * x₀.2 ^ 2).natAbs
          ≤ (z.2 * x₀.1 ^ 2).natAbs + (z.1 * x₀.2 ^ 2).natAbs := Int.natAbs_sub_le _ _
        _ = z.2.natAbs * x₀.1.natAbs ^ 2 + z.1.natAbs * x₀.2.natAbs ^ 2 := by
            simp [Int.natAbs_mul, Int.natAbs_pow]
        _ ≤ (2 * Z₀) * X₀ ^ 2 + (2 * Z₀) * X₀ ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul hz2 (Nat.pow_le_pow_left hx1 2))
              (Nat.mul_le_mul hz1 (Nat.pow_le_pow_left hx2 2))
        _ ≤ M := by dsimp [M]; nlinarith
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  by_cases hx1_ne : x₀.1 ≠ 0
  · -- Fix `z.1 ∈ I`, injective map `z.2 ↦ sQuad (z.1, z.2) x₀`
    have hprod_eq : (∑ z ∈ (intBox2 (2 * Z₀)).filter (fun z => sQuad z x₀ ≠ 0), f (sQuad z x₀)) =
        ∑ z₁ ∈ I, ∑ z₂ ∈ I.filter (fun z₂ => sQuad (z₁, z₂) x₀ ≠ 0), f (sQuad (z₁, z₂) x₀) := by
      change (∑ z ∈ (I ×ˢ I).filter (fun z => sQuad z x₀ ≠ 0), f (sQuad z x₀)) = _
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [← Finset.sum_filter]
    rw [hprod_eq]
    have hrow : ∀ z₁ ∈ I,
        (∑ z₂ ∈ I.filter (fun z₂ => sQuad (z₁, z₂) x₀ ≠ 0), f (sQuad (z₁, z₂) x₀)) ≤
          6 * (M : ℝ) * (1 + Real.log (M : ℝ)) := by
      intro z₁ hz₁
      have hinj : Set.InjOn (fun z₂ => sQuad (z₁, z₂) x₀)
          (↑(I.filter (fun z₂ => sQuad (z₁, z₂) x₀ ≠ 0))) := by
        intro a _ b _ hab
        dsimp [sQuad] at hab
        have hsq_ne : x₀.1 ^ 2 ≠ 0 := pow_ne_zero 2 hx1_ne
        exact mul_right_cancel₀ hsq_ne (by linarith)
      have himg_sub : (I.filter (fun z₂ => sQuad (z₁, z₂) x₀ ≠ 0)).image
          (fun z₂ => sQuad (z₁, z₂) x₀) ⊆ J := by
        intro m hm
        obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hz₂I, hne⟩ := Finset.mem_filter.mp hz₂
        exact hS_in_J (z₁, z₂) (Finset.mem_product.mpr ⟨hz₁, hz₂I⟩) hne
      calc (∑ z₂ ∈ I.filter (fun z₂ => sQuad (z₁, z₂) x₀ ≠ 0), f (sQuad (z₁, z₂) x₀))
          = ∑ m ∈ (I.filter (fun z₂ => sQuad (z₁, z₂) x₀ ≠ 0)).image
              (fun z₂ => sQuad (z₁, z₂) x₀), f m :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑ m ∈ J, f m := Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun m hm _ => hf_nn m hm
        _ ≤ 6 * (M : ℝ) * (1 + Real.log (M : ℝ)) := hJ_sum
    calc (∑ z₁ ∈ I, ∑ z₂ ∈ I.filter (fun z₂ => sQuad (z₁, z₂) x₀ ≠ 0), f (sQuad (z₁, z₂) x₀))
        ≤ ∑ _z₁ ∈ I, (6 * (M : ℝ) * (1 + Real.log (M : ℝ))) := Finset.sum_le_sum hrow
      _ = (I.card : ℝ) * (6 * (M : ℝ) * (1 + Real.log (M : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 * (Z₀ : ℝ)) * (6 * (M : ℝ) * (1 + Real.log (M : ℝ))) :=
          mul_le_mul_of_nonneg_right hI_card
            (mul_nonneg (by positivity) (add_nonneg zero_le_one
              (Real.log_nonneg (by exact_mod_cast hM_pos))))
      _ = 30 * (Z₀ : ℝ) * (M : ℝ) * (1 + Real.log (M : ℝ)) := by ring
  · -- `x₀.1 = 0`, so `x₀.2 ≠ 0`; fix `z.2 ∈ I`, injective map `z.1 ↦ sQuad (z.1, z.2) x₀`
    have hx1_eq : x₀.1 = 0 := not_ne_iff.mp hx1_ne
    have hx2_ne : x₀.2 ≠ 0 := fun h2 => hx₀ (Prod.ext hx1_eq h2)
    have hprod_eq : (∑ z ∈ (intBox2 (2 * Z₀)).filter (fun z => sQuad z x₀ ≠ 0), f (sQuad z x₀)) =
        ∑ z₂ ∈ I, ∑ z₁ ∈ I.filter (fun z₁ => sQuad (z₁, z₂) x₀ ≠ 0), f (sQuad (z₁, z₂) x₀) := by
      change (∑ z ∈ (I ×ˢ I).filter (fun z => sQuad z x₀ ≠ 0), f (sQuad z x₀)) = _
      rw [Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [← Finset.sum_filter]
    rw [hprod_eq]
    have hcol : ∀ z₂ ∈ I,
        (∑ z₁ ∈ I.filter (fun z₁ => sQuad (z₁, z₂) x₀ ≠ 0), f (sQuad (z₁, z₂) x₀)) ≤
          6 * (M : ℝ) * (1 + Real.log (M : ℝ)) := by
      intro z₂ hz₂
      have hinj : Set.InjOn (fun z₁ => sQuad (z₁, z₂) x₀)
          (↑(I.filter (fun z₁ => sQuad (z₁, z₂) x₀ ≠ 0))) := by
        intro a _ b _ hab
        dsimp [sQuad] at hab
        have hsq_ne : x₀.2 ^ 2 ≠ 0 := pow_ne_zero 2 hx2_ne
        exact mul_right_cancel₀ hsq_ne (by linarith)
      have himg_sub : (I.filter (fun z₁ => sQuad (z₁, z₂) x₀ ≠ 0)).image
          (fun z₁ => sQuad (z₁, z₂) x₀) ⊆ J := by
        intro m hm
        obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hz₁I, hne⟩ := Finset.mem_filter.mp hz₁
        exact hS_in_J (z₁, z₂) (Finset.mem_product.mpr ⟨hz₁I, hz₂⟩) hne
      calc (∑ z₁ ∈ I.filter (fun z₁ => sQuad (z₁, z₂) x₀ ≠ 0), f (sQuad (z₁, z₂) x₀))
          = ∑ m ∈ (I.filter (fun z₁ => sQuad (z₁, z₂) x₀ ≠ 0)).image
              (fun z₁ => sQuad (z₁, z₂) x₀), f m :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑ m ∈ J, f m := Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun m hm _ => hf_nn m hm
        _ ≤ 6 * (M : ℝ) * (1 + Real.log (M : ℝ)) := hJ_sum
    calc (∑ z₂ ∈ I, ∑ z₁ ∈ I.filter (fun z₁ => sQuad (z₁, z₂) x₀ ≠ 0), f (sQuad (z₁, z₂) x₀))
        ≤ ∑ _z₂ ∈ I, (6 * (M : ℝ) * (1 + Real.log (M : ℝ))) := Finset.sum_le_sum hcol
      _ = (I.card : ℝ) * (6 * (M : ℝ) * (1 + Real.log (M : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 * (Z₀ : ℝ)) * (6 * (M : ℝ) * (1 + Real.log (M : ℝ))) :=
          mul_le_mul_of_nonneg_right hI_card
            (mul_nonneg (by positivity) (add_nonneg zero_le_one
              (Real.log_nonneg (by exact_mod_cast hM_pos))))
      _ = 30 * (Z₀ : ℝ) * (M : ℝ) * (1 + Real.log (M : ℝ)) := by ring

private lemma nat_lt_two_pow_floor_log {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ∃ k ∈ Finset.range (Nat.floor (2 * Real.log (N : ℝ)) + 2),
      2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  let k := Nat.log 2 n
  have hk_lo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hk_hi : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hk_range : k < Nat.floor (2 * Real.log (N : ℝ)) + 2 := by
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      rw [div_lt_iff₀ (by norm_num)]
      have h1 : Real.exp 1 < 4 := by linarith [exp_one_lt_three]
      have h2 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      have := Real.log_lt_log (Real.exp_pos 1) h1
      rw [Real.log_exp, h2, Real.log_pow] at this
      push_cast at this; linarith
    have hk_log : (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hk_lo.trans hnN)
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
    have hk_le_2log : (k : ℝ) ≤ 2 * Real.log (N : ℝ) := by nlinarith
    have hlt_fl : (k : ℝ) < (Nat.floor (2 * Real.log (N : ℝ)) : ℝ) + 1 :=
      lt_of_le_of_lt hk_le_2log (Nat.lt_floor_add_one _)
    have hnat : k < Nat.floor (2 * Real.log (N : ℝ)) + 1 := by exact_mod_cast hlt_fl
    omega
  exact ⟨k, Finset.mem_range.mpr hk_range, hk_lo, hk_hi⟩

/-- Fixed-`x₀` total `y`-fiber sum across all non-square canonical `z` is `O_{x₀}(B (log B)²)`. -/
private lemma sum_yFiberFolded_fixed_x_le {x₀ : ℤ × ℤ} (hx₀ : IsCanon2 x₀)
    {B : ℝ} (hB3 : 3 ≤ B) :
    let B_nat := Nat.floor B
    (∑ z ∈ (intBox2 B_nat).filter (fun z => IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2)),
      ((yFiberFolded x₀ z B_nat).card : ℝ)) ≤
      76800 * (6 + 2 * Real.log (MaxNorm2 x₀ : ℝ)) * B * (Real.log B) ^ 2 := by
  intro B_nat
  have hB_pos : 0 < B := by linarith
  have hL_gt1 : 1 < Real.log B := one_lt_log_of_three_le hB3
  have hBnat_le : (B_nat : ℝ) ≤ B := Nat.floor_le hB_pos.le
  have hBnat_pos : 1 ≤ B_nat := Nat.le_floor (by norm_num; linarith)
  let X₀ := MaxNorm2 x₀
  have hX₀_pos : 1 ≤ X₀ := hx₀.maxNorm2_pos
  have hX₀_ne : (X₀ : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast hX₀_pos
    exact this.ne'
  let Z_all := (intBox2 B_nat).filter fun z => IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2)
  let K_B := Nat.floor (2 * Real.log (B_nat : ℝ)) + 2
  have hKB_le : (K_B : ℝ) ≤ 4 * Real.log B := by
    have hfl : (Nat.floor (2 * Real.log (B_nat : ℝ)) : ℝ) ≤ 2 * Real.log (B_nat : ℝ) :=
      Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hBnat_pos)))
    have hlogB : Real.log (B_nat : ℝ) ≤ Real.log B :=
      Real.log_le_log (by exact_mod_cast hBnat_pos) hBnat_le
    have hcast : (K_B : ℝ) = (Nat.floor (2 * Real.log (B_nat : ℝ)) : ℝ) + 2 := Nat.cast_add _ _
    rw [hcast]; linarith
  let K_filt := (Finset.range K_B).filter fun k => 2 ^ k ≤ B_nat
  let ZShell (k : ℕ) := Z_all.filter fun z => 2 ^ k ≤ MaxNorm2 z ∧ MaxNorm2 z < 2 ^ (k + 1)
  have hcover : Z_all ⊆ K_filt.biUnion ZShell := by
    intro z hz
    obtain ⟨hz_box, hz_can, _⟩ := Finset.mem_filter.mp hz
    have hz_le : MaxNorm2 z ≤ B_nat := mem_intBox2_iff.mp hz_box
    obtain ⟨k, hk_r, hk_lo, hk_hi⟩ := nat_lt_two_pow_floor_log hz_can.maxNorm2_pos hz_le
    exact Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_filter.mpr ⟨hk_r, hk_lo.trans hz_le⟩,
       Finset.mem_filter.mpr ⟨hz, hk_lo, hk_hi⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑K_filt) ZShell := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨_, hlo1, hhi1⟩ := Finset.mem_filter.mp hz1
    obtain ⟨_, hlo2, hhi2⟩ := Finset.mem_filter.mp hz2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hlog16 : Real.log 16 ≤ 4 := by
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    rw [h16, Real.log_pow]; push_cast; linarith
  have hshell : ∀ k ∈ K_filt,
      (∑ z ∈ ZShell k, ((yFiberFolded x₀ z B_nat).card : ℝ)) ≤
        19200 * (6 + 2 * Real.log (X₀ : ℝ)) * B * Real.log B := by
    intro k hk
    obtain ⟨_, hk_B⟩ := Finset.mem_filter.mp hk
    let Z₀ : ℕ := 2 ^ k
    have hZ₀_pos : 1 ≤ Z₀ := Nat.one_le_pow k 2 (by norm_num)
    have hZ₀_ne : (Z₀ : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (Z₀ : ℝ) := by exact_mod_cast hZ₀_pos
      exact this.ne'
    let M : ℕ := 16 * X₀ ^ 2 * Z₀
    have hM_pos : 1 ≤ M :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos hX₀_pos)) hZ₀_pos
    have hsub_box : ZShell k ⊆ (intBox2 (2 * Z₀)).filter (fun z => sQuad z x₀ ≠ 0) := by
      intro z hz
      obtain ⟨hzA, _, hhi⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, _, hnsq⟩ := Finset.mem_filter.mp hzA
      have hle2 : MaxNorm2 z ≤ 2 * Z₀ := by
        have : 2 ^ (k + 1) = 2 * Z₀ := by dsimp [Z₀]; rw [pow_succ']
        omega
      exact Finset.mem_filter.mpr
        ⟨mem_intBox2_iff.mpr hle2, sQuad_ne_zero_of_not_isSquare hx₀.ne_zero hnsq⟩
    have hpt_z : ∀ z ∈ ZShell k,
        ((yFiberFolded x₀ z B_nat).card : ℝ) ≤
          (40 * B / ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) *
            (((sQuad z x₀).natAbs.divisors.card : ℝ) *
              (1 + Real.log ((M : ℝ) / ((sQuad z x₀).natAbs : ℝ)))) := by
      intro z hz
      obtain ⟨hzA, hlo, hhi⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, hz_can, hnsq⟩ := Finset.mem_filter.mp hzA
      have hsx : sQuad z x₀ ≠ 0 := sQuad_ne_zero_of_not_isSquare hx₀.ne_zero hnsq
      have hfib := card_y_fiber_folded_le hx₀ hz_can hsx hBnat_pos
      have hZ_lo_r : (Z₀ : ℝ) ≤ (MaxNorm2 z : ℝ) := by exact_mod_cast hlo
      have hZ_hi_nat : MaxNorm2 z ≤ 2 * Z₀ := by
        have : 2 ^ (k + 1) = 2 * Z₀ := by dsimp [Z₀]; rw [pow_succ']
        omega
      have hZ_hi_r : (MaxNorm2 z : ℝ) ≤ 2 * (Z₀ : ℝ) := by exact_mod_cast hZ_hi_nat
      have hS_le_M : (sQuad z x₀).natAbs ≤ M := by
        unfold sQuad
        have hx1 : x₀.1.natAbs ≤ X₀ := le_max_left _ _
        have hx2 : x₀.2.natAbs ≤ X₀ := le_max_right _ _
        have hz1 : z.1.natAbs ≤ 2 * Z₀ := (le_max_left _ _).trans hZ_hi_nat
        have hz2 : z.2.natAbs ≤ 2 * Z₀ := (le_max_right _ _).trans hZ_hi_nat
        calc (z.2 * x₀.1 ^ 2 - z.1 * x₀.2 ^ 2).natAbs
            ≤ (z.2 * x₀.1 ^ 2).natAbs + (z.1 * x₀.2 ^ 2).natAbs := Int.natAbs_sub_le _ _
          _ = z.2.natAbs * x₀.1.natAbs ^ 2 + z.1.natAbs * x₀.2.natAbs ^ 2 := by
              simp [Int.natAbs_mul, Int.natAbs_pow]
          _ ≤ (2 * Z₀) * X₀ ^ 2 + (2 * Z₀) * X₀ ^ 2 :=
              Nat.add_le_add (Nat.mul_le_mul hz2 (Nat.pow_le_pow_left hx1 2))
                (Nat.mul_le_mul hz1 (Nat.pow_le_pow_left hx2 2))
          _ ≤ M := by dsimp [M]; nlinarith
      have hdiv_le : (B_nat : ℝ) / ((X₀ : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) ≤
          B / ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by
        calc (B_nat : ℝ) / ((X₀ : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2)
            ≤ B / ((X₀ : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right hBnat_le (by positivity)
          _ ≤ B / ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left hB_pos.le (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hZ_lo_r 2)
                  (by positivity))
      have hmax_le_M : max ((4 * (X₀ : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) / ((sQuad z x₀).natAbs : ℝ)) 1 ≤
          (M : ℝ) / ((sQuad z x₀).natAbs : ℝ) := by
        have hS_pos : (0 : ℝ) < ((sQuad z x₀).natAbs : ℝ) := by
          exact_mod_cast Int.natAbs_pos.mpr hsx
        refine max_le ?_ ((one_le_div hS_pos).mpr (by exact_mod_cast hS_le_M))
        refine div_le_div_of_nonneg_right ?_ hS_pos.le
        have hM_cast : (M : ℝ) = 16 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) := by
          dsimp [M]; push_cast; ring
        rw [hM_cast]
        have hmulZ := mul_le_mul_of_nonneg_left hZ_hi_r (by positivity : (0 : ℝ) ≤ 4 * (X₀ : ℝ) ^ 2)
        linarith
      have hlog_le :
          1 + Real.log (max ((4 * (X₀ : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) / ((sQuad z x₀).natAbs : ℝ)) 1) ≤
          1 + Real.log ((M : ℝ) / ((sQuad z x₀).natAbs : ℝ)) :=
        add_le_add_right
          (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le_M) 1
      calc ((yFiberFolded x₀ z B_nat).card : ℝ)
          ≤ 40 * (((sQuad z x₀).natAbs.divisors.card : ℝ)) *
              (B / ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) *
              (1 + Real.log ((M : ℝ) / ((sQuad z x₀).natAbs : ℝ))) := by
            have h1 := mul_le_mul_of_nonneg_left hdiv_le
              (by positivity : (0 : ℝ) ≤ 40 * ((sQuad z x₀).natAbs.divisors.card : ℝ))
            exact hfib.trans (mul_le_mul h1 hlog_le
              (add_nonneg zero_le_one (Real.log_nonneg (le_max_right _ _))) (by positivity))
        _ = (40 * B / ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) *
              (((sQuad z x₀).natAbs.divisors.card : ℝ) *
                (1 + Real.log ((M : ℝ) / ((sQuad z x₀).natAbs : ℝ)))) := by ring
    have hsum_box :
        (∑ z ∈ ZShell k,
          (((sQuad z x₀).natAbs.divisors.card : ℝ) *
            (1 + Real.log ((M : ℝ) / ((sQuad z x₀).natAbs : ℝ))))) ≤
          30 * (Z₀ : ℝ) * (M : ℝ) * (1 + Real.log (M : ℝ)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun z hz _ => ?_).trans
        (sum_sQuad_box_fixed_x_le hx₀.ne_zero hZ₀_pos)
      obtain ⟨hzb, hsx⟩ := Finset.mem_filter.mp hz
      have hS_pos : (0 : ℝ) < ((sQuad z x₀).natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr hsx
      have hS_le : (sQuad z x₀).natAbs ≤ M := by
        unfold sQuad
        have hz_max := mem_intBox2_iff.mp hzb
        have hx1 : x₀.1.natAbs ≤ X₀ := le_max_left _ _
        have hx2 : x₀.2.natAbs ≤ X₀ := le_max_right _ _
        have hz1 : z.1.natAbs ≤ 2 * Z₀ := (le_max_left _ _).trans hz_max
        have hz2 : z.2.natAbs ≤ 2 * Z₀ := (le_max_right _ _).trans hz_max
        calc (z.2 * x₀.1 ^ 2 - z.1 * x₀.2 ^ 2).natAbs
            ≤ (z.2 * x₀.1 ^ 2).natAbs + (z.1 * x₀.2 ^ 2).natAbs := Int.natAbs_sub_le _ _
          _ = z.2.natAbs * x₀.1.natAbs ^ 2 + z.1.natAbs * x₀.2.natAbs ^ 2 := by
              simp [Int.natAbs_mul, Int.natAbs_pow]
          _ ≤ (2 * Z₀) * X₀ ^ 2 + (2 * Z₀) * X₀ ^ 2 :=
              Nat.add_le_add (Nat.mul_le_mul hz2 (Nat.pow_le_pow_left hx1 2))
                (Nat.mul_le_mul hz1 (Nat.pow_le_pow_left hx2 2))
          _ ≤ M := by dsimp [M]; nlinarith
      exact mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hS_pos).mpr (by exact_mod_cast hS_le))))
    have hlogM_le : 1 + Real.log (M : ℝ) ≤ (6 + 2 * Real.log (X₀ : ℝ)) * Real.log B := by
      have hM_le : (M : ℝ) ≤ 16 * (X₀ : ℝ) ^ 2 * B := by
        have hZ₀_le_B : (Z₀ : ℝ) ≤ B :=
          (show (Z₀ : ℝ) ≤ (B_nat : ℝ) by exact_mod_cast hk_B).trans hBnat_le
        have hMc : (M : ℝ) = 16 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) := by dsimp [M]; push_cast; ring
        rw [hMc]
        exact mul_le_mul_of_nonneg_left hZ₀_le_B (by positivity)
      have hlogX_nn : 0 ≤ Real.log (X₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hX₀_pos)
      calc 1 + Real.log (M : ℝ)
          ≤ 1 + Real.log (16 * (X₀ : ℝ) ^ 2 * B) :=
            add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hM_pos) hM_le)
        _ = 1 + Real.log 16 + 2 * Real.log (X₀ : ℝ) + Real.log B := by
            rw [Real.log_mul (by positivity) hB_pos.ne',
                Real.log_mul (by norm_num) (by positivity), Real.log_pow]
            push_cast; ring
        _ ≤ 5 + 2 * Real.log (X₀ : ℝ) + Real.log B := by linarith
        _ ≤ (5 + 2 * Real.log (X₀ : ℝ)) * Real.log B + Real.log B := by
            have : (5 + 2 * Real.log (X₀ : ℝ)) * 1 ≤ (5 + 2 * Real.log (X₀ : ℝ)) * Real.log B :=
              mul_le_mul_of_nonneg_left hL_gt1.le (by linarith)
            linarith
        _ = (6 + 2 * Real.log (X₀ : ℝ)) * Real.log B := by ring
    have hM_cast : (M : ℝ) = 16 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) := by dsimp [M]; push_cast; ring
    calc (∑ z ∈ ZShell k, ((yFiberFolded x₀ z B_nat).card : ℝ))
        ≤ ∑ z ∈ ZShell k,
            ((40 * B / ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) *
              (((sQuad z x₀).natAbs.divisors.card : ℝ) *
                (1 + Real.log ((M : ℝ) / ((sQuad z x₀).natAbs : ℝ))))) :=
          Finset.sum_le_sum hpt_z
      _ = (40 * B / ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) *
            (∑ z ∈ ZShell k,
              (((sQuad z x₀).natAbs.divisors.card : ℝ) *
                (1 + Real.log ((M : ℝ) / ((sQuad z x₀).natAbs : ℝ))))) := by
          rw [← Finset.mul_sum]
      _ ≤ (40 * B / ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) *
            (30 * (Z₀ : ℝ) * (M : ℝ) * (1 + Real.log (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_box (by positivity)
      _ = 19200 * B * (1 + Real.log (M : ℝ)) := by
          rw [hM_cast]; field_simp [hX₀_ne, hZ₀_ne]; ring
      _ ≤ 19200 * B * ((6 + 2 * Real.log (X₀ : ℝ)) * Real.log B) :=
          mul_le_mul_of_nonneg_left hlogM_le (by positivity)
      _ = 19200 * (6 + 2 * Real.log (X₀ : ℝ)) * B * Real.log B := by ring
  have hcard_Kf : (K_filt.card : ℝ) ≤ 4 * Real.log B := by
    have h1 : (K_filt.card : ℝ) ≤ (K_B : ℝ) := by
      have : K_filt.card ≤ (Finset.range K_B).card := Finset.card_le_card (Finset.filter_subset _ _)
      simpa using (show (K_filt.card : ℝ) ≤ ((Finset.range K_B).card : ℝ) by exact_mod_cast this)
    exact h1.trans hKB_le
  have hlogX_nn : 0 ≤ Real.log (X₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hX₀_pos)
  calc (∑ z ∈ Z_all, ((yFiberFolded x₀ z B_nat).card : ℝ))
      ≤ ∑ z ∈ K_filt.biUnion ZShell, ((yFiberFolded x₀ z B_nat).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
    _ = ∑ k ∈ K_filt, ∑ z ∈ ZShell k, ((yFiberFolded x₀ z B_nat).card : ℝ) :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ _k ∈ K_filt, (19200 * (6 + 2 * Real.log (X₀ : ℝ)) * B * Real.log B) :=
        Finset.sum_le_sum hshell
    _ = (K_filt.card : ℝ) * (19200 * (6 + 2 * Real.log (X₀ : ℝ)) * B * Real.log B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * Real.log B) * (19200 * (6 + 2 * Real.log (X₀ : ℝ)) * B * Real.log B) :=
        mul_le_mul_of_nonneg_right hcard_Kf (by positivity)
    _ = 76800 * (6 + 2 * Real.log (X₀ : ℝ)) * B * (Real.log B) ^ 2 := by ring

private lemma divisors_card_le_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (n.divisors.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  let S := Nat.sqrt n
  let D_le := n.divisors.filter fun d => d ≤ S
  let D_gt := n.divisors.filter fun d => ¬ d ≤ S
  have hsum : n.divisors.card = D_le.card + D_gt.card :=
    (Finset.card_filter_add_card_filter_not (s := n.divisors) (fun d => d ≤ S)).symm
  have hle_card : D_le.card ≤ S := by
    have hsub : D_le ⊆ Finset.Icc 1 S := fun d hd => by
      obtain ⟨hdv, hdS⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdv, hdS⟩
    simpa using Finset.card_le_card hsub
  have hgt_card : D_gt.card ≤ S := by
    have hbij : D_gt.card ≤ (Finset.Icc 1 S).card := by
      refine Finset.card_le_card_of_injOn (fun d => n / d) ?_ ?_
      · intro d hd
        obtain ⟨hdv, hgt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hdv).1
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hdv
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
        have hq_pos : 1 ≤ n / d := by
          rcases Nat.eq_zero_or_pos (n / d) with h0 | hp
          · exfalso; rw [h0, mul_zero] at hmul; omega
          · exact hp
        have hq_le : n / d ≤ S := by
          by_contra hnot
          have hS1 : S + 1 ≤ d := by omega
          have hS2 : S + 1 ≤ n / d := by omega
          have hlt : n < (S + 1) * (S + 1) := Nat.lt_succ_sqrt n
          have hge : (S + 1) * (S + 1) ≤ n := by
            calc (S + 1) * (S + 1) ≤ d * (n / d) := Nat.mul_le_mul hS1 hS2
              _ = n := hmul
          omega
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩)
      · intro d₁ hd₁ d₂ hd₂ heq
        dsimp at heq
        have h1 : d₁ ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hd₁)).1).1
        have h2 : d₂ ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hd₂)).1).1
        have hq_pos : 0 < n / d₁ := by
          have hmul := Nat.mul_div_cancel' h1
          rcases Nat.eq_zero_or_pos (n / d₁) with h0 | hp
          · exfalso; rw [h0, mul_zero] at hmul; omega
          · exact hp
        have hm1 := Nat.mul_div_cancel' h1
        have hm2 := Nat.mul_div_cancel' h2
        rw [← heq] at hm2
        exact Nat.eq_of_mul_eq_mul_right hq_pos (hm1.trans hm2.symm)
    simpa using hbij
  have hnat : n.divisors.card ≤ 2 * S := by omega
  have hS_le : (S : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg S) (Nat.cast_nonneg n)]
    exact_mod_cast (show S ^ 2 ≤ n by simpa [S, sq] using Nat.sqrt_le n)
  calc (n.divisors.card : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast hnat
    _ ≤ 2 * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left hS_le (by norm_num)

private lemma yFiberFolded_trivial_sqrt_le {x z : ℤ × ℤ} {B : ℝ}
    (hB3 : 3 ≤ B) (hx : IsCanon2 x) (hz : IsCanon2 z) (hnsq : ¬ IsSquare (z.1 * z.2))
    (hx_le : MaxNorm2 x ≤ Nat.floor B) (hz_le : MaxNorm2 z ≤ Nat.floor B) :
    ((yFiberFolded x z (Nat.floor B)).card : ℝ) ≤
      (1120 * B * Real.log B) /
        ((MaxNorm2 x : ℝ) * (MaxNorm2 z : ℝ) * Real.sqrt (MaxNorm2 z : ℝ)) := by
  set B_nat := Nat.floor B
  have hB_pos : 0 < B := by linarith
  have hL_gt1 : 1 < Real.log B := one_lt_log_of_three_le hB3
  have hBnat_le : (B_nat : ℝ) ≤ B := Nat.floor_le hB_pos.le
  have hBnat_pos : 1 ≤ B_nat := Nat.le_floor (by norm_num; linarith)
  have hsx : sQuad z x ≠ 0 := sQuad_ne_zero_of_not_isSquare hx.ne_zero hnsq
  have hS1 : 1 ≤ (sQuad z x).natAbs := Int.natAbs_pos.mpr hsx
  let X := MaxNorm2 x
  let Z := MaxNorm2 z
  have hX1 : 1 ≤ X := hx.maxNorm2_pos
  have hZ1 : 1 ≤ Z := hz.maxNorm2_pos
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ1
  have hS_le : (sQuad z x).natAbs ≤ 2 * X ^ 2 * Z := by
    unfold sQuad
    have hx1 : x.1.natAbs ≤ X := le_max_left _ _
    have hx2 : x.2.natAbs ≤ X := le_max_right _ _
    have hz1 : z.1.natAbs ≤ Z := le_max_left _ _
    have hz2 : z.2.natAbs ≤ Z := le_max_right _ _
    calc (z.2 * x.1 ^ 2 - z.1 * x.2 ^ 2).natAbs
        ≤ (z.2 * x.1 ^ 2).natAbs + (z.1 * x.2 ^ 2).natAbs := Int.natAbs_sub_le _ _
      _ = z.2.natAbs * x.1.natAbs ^ 2 + z.1.natAbs * x.2.natAbs ^ 2 := by
          simp [Int.natAbs_mul, Int.natAbs_pow]
      _ ≤ Z * X ^ 2 + Z * X ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul hz2 (Nat.pow_le_pow_left hx1 2))
            (Nat.mul_le_mul hz1 (Nat.pow_le_pow_left hx2 2))
      _ = 2 * X ^ 2 * Z := by ring
  have htau : (((sQuad z x).natAbs.divisors.card : ℝ)) ≤ 4 * (X : ℝ) * Real.sqrt (Z : ℝ) := by
    have hsqrt_le : 2 * Real.sqrt ((sQuad z x).natAbs : ℝ) ≤ 4 * (X : ℝ) * Real.sqrt (Z : ℝ) := by
      have hsq : (2 * Real.sqrt ((sQuad z x).natAbs : ℝ)) ^ 2 ≤
          (4 * (X : ℝ) * Real.sqrt (Z : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
            mul_pow, mul_pow, Real.sq_sqrt hZ_pos.le]
        have hSr : ((sQuad z x).natAbs : ℝ) ≤ 2 * (X : ℝ) ^ 2 * (Z : ℝ) := by
          exact_mod_cast hS_le
        linarith [mul_nonneg (sq_nonneg (X : ℝ)) hZ_pos.le]
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
    exact (divisors_card_le_two_sqrt hS1).trans hsqrt_le
  have hlog_le :
      1 + Real.log (max ((4 * (X : ℝ) ^ 2 * (Z : ℝ)) / ((sQuad z x).natAbs : ℝ)) 1) ≤
        7 * Real.log B := by
    have hlog4 : Real.log 4 ≤ 2 := by
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, Real.log_pow]; push_cast; linarith
    have hmax_le : max ((4 * (X : ℝ) ^ 2 * (Z : ℝ)) / ((sQuad z x).natAbs : ℝ)) 1 ≤ 4 * B ^ 3 := by
      have hS_ge1 : (1 : ℝ) ≤ ((sQuad z x).natAbs : ℝ) := by exact_mod_cast hS1
      have hXr : (X : ℝ) ≤ B := (show (X : ℝ) ≤ (B_nat : ℝ) by exact_mod_cast hx_le).trans hBnat_le
      have hZr : (Z : ℝ) ≤ B := (show (Z : ℝ) ≤ (B_nat : ℝ) by exact_mod_cast hz_le).trans hBnat_le
      refine max_le ?_ (by
        have : (1 : ℝ) ≤ B ^ 3 := one_le_pow₀ (by linarith)
        linarith)
      calc (4 * (X : ℝ) ^ 2 * (Z : ℝ)) / ((sQuad z x).natAbs : ℝ)
          ≤ (4 * (X : ℝ) ^ 2 * (Z : ℝ)) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hS_ge1
        _ ≤ 4 * B ^ 2 * B := by
            rw [div_one]
            exact mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hXr 2) (by norm_num)) hZr (by positivity) (by positivity)
        _ = 4 * B ^ 3 := by ring
    calc 1 + Real.log (max ((4 * (X : ℝ) ^ 2 * (Z : ℝ)) / ((sQuad z x).natAbs : ℝ)) 1)
        ≤ 1 + Real.log (4 * B ^ 3) :=
          add_le_add le_rfl
            (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le)
      _ = 1 + Real.log 4 + 3 * Real.log B := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          push_cast; ring
      _ ≤ 7 * Real.log B := by linarith
  have hfib := card_y_fiber_folded_le hx hz hsx hBnat_pos
  have hdiv_le : (B_nat : ℝ) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2) ≤
      B / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right hBnat_le (by positivity)
  have hsqrtZ_ne : Real.sqrt (Z : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hZ_pos).ne'
  calc ((yFiberFolded x z B_nat).card : ℝ)
      ≤ 40 * (4 * (X : ℝ) * Real.sqrt (Z : ℝ)) *
          (B / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) * (7 * Real.log B) := by
        have h1 : 40 * (((sQuad z x).natAbs.divisors.card : ℝ)) ≤
            40 * (4 * (X : ℝ) * Real.sqrt (Z : ℝ)) :=
          mul_le_mul_of_nonneg_left htau (by norm_num)
        have h2 := mul_le_mul h1 hdiv_le (by positivity) (by positivity)
        exact hfib.trans (mul_le_mul h2 hlog_le
          (add_nonneg zero_le_one (Real.log_nonneg (le_max_right _ _))) (by positivity))
    _ = (1120 * B * (Real.log B) * (Real.sqrt (Z : ℝ) ^ 2)) /
          ((X : ℝ) * (Z : ℝ) ^ 2 * Real.sqrt (Z : ℝ)) := by
        field_simp [hX_pos.ne', hZ_pos.ne', hsqrtZ_ne]; ring
    _ = (1120 * B * Real.log B) / ((X : ℝ) * (Z : ℝ) * Real.sqrt (Z : ℝ)) := by
        rw [Real.sq_sqrt hZ_pos.le]
        field_simp [hX_pos.ne', hZ_pos.ne', hsqrtZ_ne]

/-! ### Section 5: Coupled `(x, z)` Bounds and Full Zariski-Closed Complement Assembly -/

private lemma finset_sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    (s₁ s₂ : Finset α) (f : α → ℝ) (hf : ∀ x ∈ s₁ ∪ s₂, 0 ≤ f x) :
    (∑ x ∈ s₁ ∪ s₂, f x) ≤ (∑ x ∈ s₁, f x) + (∑ x ∈ s₂, f x) := by
  have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x hx =>
    hf x (Finset.mem_union_left s₂ (Finset.mem_inter.mp hx).1)
  linarith

private lemma finset_sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ)
    (hf : ∀ a ∈ s, ∀ x ∈ t a, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
      rw [Finset.sum_cons, Finset.cons_eq_insert, Finset.biUnion_insert]
      have hu : (∑ x ∈ t a ∪ s'.biUnion t, f x) ≤
          (∑ x ∈ t a, f x) + (∑ x ∈ s'.biUnion t, f x) := by
        refine finset_sum_union_le_of_nonneg _ _ _ fun x hx => ?_
        rcases Finset.mem_union.mp hx with hta | hbi
        · exact hf a (Finset.mem_cons_self a s') x hta
        · obtain ⟨b, hb, htb⟩ := Finset.mem_biUnion.mp hbi
          exact hf b (Finset.mem_cons_of_mem hb) x htb
      have hih := ih fun b hb x htb => hf b (Finset.mem_cons_of_mem hb) x htb
      linarith

private lemma sum_yFiberFolded_coupled_Z_le_X
    (C_uw : MvPolynomial (Fin 2) ℚ) {B : ℝ} (hB3 : 3 ≤ B) :
    let B_nat := Nat.floor B
    let d_U := (polyUW C_uw).natDegree
    (∑ xz ∈ (intBox2 B_nat ×ˢ intBox2 B_nat).filter (fun xz =>
        IsCanon2 xz.1 ∧ IsCanon2 xz.2 ∧ 0 < xz.1.2 ∧ 0 < xz.2.2 ∧
        ¬ IsSquare (xz.2.1 * xz.2.2) ∧ MaxNorm2 xz.2 ≤ MaxNorm2 xz.1 ∧
        MvPolynomial.eval ![(xz.1.1 : ℚ) / (xz.1.2 : ℚ), (xz.2.1 : ℚ) / (xz.2.2 : ℚ)] C_uw = 0 ∧
        (polyUW C_uw).map (Polynomial.evalRingHom ((xz.2.1 : ℚ) / (xz.2.2 : ℚ))) ≠ 0),
      ((yFiberFolded xz.1 xz.2 B_nat).card : ℝ)) ≤
      40320 * (d_U : ℝ) * B * Real.log B := by
  intro B_nat d_U
  have hB_pos : 0 < B := by linarith
  have hL_pos : 0 < Real.log B := lt_trans zero_lt_one (one_lt_log_of_three_le hB3)
  let Pairs := (intBox2 B_nat ×ˢ intBox2 B_nat).filter fun xz =>
    IsCanon2 xz.1 ∧ IsCanon2 xz.2 ∧ 0 < xz.1.2 ∧ 0 < xz.2.2 ∧
    ¬ IsSquare (xz.2.1 * xz.2.2) ∧ MaxNorm2 xz.2 ≤ MaxNorm2 xz.1 ∧
    MvPolynomial.eval ![(xz.1.1 : ℚ) / (xz.1.2 : ℚ), (xz.2.1 : ℚ) / (xz.2.2 : ℚ)] C_uw = 0 ∧
    (polyUW C_uw).map (Polynomial.evalRingHom ((xz.2.1 : ℚ) / (xz.2.2 : ℚ))) ≠ 0
  let Z_good := (intBox2 B_nat).filter fun z =>
    IsCanon2 z ∧ 0 < z.2 ∧ ¬ IsSquare (z.1 * z.2) ∧
    (polyUW C_uw).map (Polynomial.evalRingHom ((z.1 : ℚ) / (z.2 : ℚ))) ≠ 0
  let X_roots (z : ℤ × ℤ) := (intBox2 B_nat).filter fun x =>
    IsCanon2 x ∧ 0 < x.2 ∧
    ((polyUW C_uw).map (Polynomial.evalRingHom ((z.1 : ℚ) / (z.2 : ℚ)))).eval
      ((x.1 : ℚ) / (x.2 : ℚ)) = 0
  have hpt : ∀ xz ∈ Pairs,
      ((yFiberFolded xz.1 xz.2 B_nat).card : ℝ) ≤
        (1120 * B * Real.log B) /
          ((MaxNorm2 xz.2 : ℝ) ^ 2 * Real.sqrt (MaxNorm2 xz.2 : ℝ)) := by
    intro ⟨x, z⟩ hxz
    obtain ⟨hbox, hx_can, hz_can, _, _, hnsq, hZX, _, _⟩ := Finset.mem_filter.mp hxz
    obtain ⟨hxb, hzb⟩ := Finset.mem_product.mp hbox
    have h1 := yFiberFolded_trivial_sqrt_le hB3 hx_can hz_can hnsq
      (mem_intBox2_iff.mp hxb) (mem_intBox2_iff.mp hzb)
    have hZ_pos : (0 : ℝ) < (MaxNorm2 z : ℝ) := by exact_mod_cast hz_can.maxNorm2_pos
    have hZX_r : (MaxNorm2 z : ℝ) ≤ (MaxNorm2 x : ℝ) := by exact_mod_cast hZX
    have hden : (MaxNorm2 z : ℝ) ^ 2 * Real.sqrt (MaxNorm2 z : ℝ) ≤
        (MaxNorm2 x : ℝ) * (MaxNorm2 z : ℝ) * Real.sqrt (MaxNorm2 z : ℝ) := by
      have : (MaxNorm2 z : ℝ) ^ 2 ≤ (MaxNorm2 x : ℝ) * (MaxNorm2 z : ℝ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hZX_r hZ_pos.le
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  have hsub_pairs : Pairs ⊆ Z_good.biUnion fun z => (X_roots z).image fun x => (x, z) := by
    intro ⟨x, z⟩ hxz
    obtain ⟨hbox, hx_can, hz_can, hx2, hz2, hnsq, _, hev0, hmap_ne⟩ := Finset.mem_filter.mp hxz
    obtain ⟨hxb, hzb⟩ := Finset.mem_product.mp hbox
    refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨hzb, hz_can, hz2, hnsq, hmap_ne⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxb, hx_can, hx2, ?_⟩, rfl⟩
    rwa [eval_map_polyUW]
  have hX_card : ∀ z ∈ Z_good, ((X_roots z).card : ℝ) ≤ (d_U : ℝ) := by
    intro z hz
    have hmap_ne := (Finset.mem_filter.mp hz).2.2.2.2
    have hnat : (X_roots z).card ≤ d_U :=
      (card_filter_canon2_eval_zero_le hmap_ne (intBox2 B_nat)).trans Polynomial.natDegree_map_le
    exact_mod_cast hnat
  let ZShell (Z : ℕ) := (intBox2 Z).filter fun z => MaxNorm2 z = Z
  have hZ_sub : Z_good ⊆ (Finset.Icc 1 B_nat).biUnion ZShell := by
    intro z hz
    obtain ⟨hzb, hz_can, _, _, _⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_biUnion.mpr
      ⟨MaxNorm2 z, Finset.mem_Icc.mpr ⟨hz_can.maxNorm2_pos, mem_intBox2_iff.mp hzb⟩,
       Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr le_rfl, rfl⟩⟩
  have hsum_Z : (∑ z ∈ Z_good, (1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2 * Real.sqrt (MaxNorm2 z : ℝ))) ≤ 36 := by
    calc (∑ z ∈ Z_good, (1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2 * Real.sqrt (MaxNorm2 z : ℝ)))
        ≤ ∑ z ∈ (Finset.Icc 1 B_nat).biUnion ZShell,
            (1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2 * Real.sqrt (MaxNorm2 z : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hZ_sub fun _ _ _ => by positivity
      _ ≤ ∑ Z ∈ Finset.Icc 1 B_nat,
            ∑ z ∈ ZShell Z, (1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2 * Real.sqrt (MaxNorm2 z : ℝ)) :=
          finset_sum_biUnion_le_of_nonneg _ _ _ fun _ _ _ _ => by positivity
      _ = ∑ Z ∈ Finset.Icc 1 B_nat,
            ((ZShell Z).card : ℝ) * ((1 : ℝ) / ((Z : ℝ) ^ 2 * Real.sqrt (Z : ℝ))) := by
          refine Finset.sum_congr rfl fun Z _ => ?_
          calc ∑ z ∈ ZShell Z, (1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2 * Real.sqrt (MaxNorm2 z : ℝ))
              = ∑ _z ∈ ZShell Z, (1 : ℝ) / ((Z : ℝ) ^ 2 * Real.sqrt (Z : ℝ)) := by
                refine Finset.sum_congr rfl fun z hz => ?_
                rw [(Finset.mem_filter.mp hz).2]
            _ = ((ZShell Z).card : ℝ) * ((1 : ℝ) / ((Z : ℝ) ^ 2 * Real.sqrt (Z : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ Z ∈ Finset.Icc 1 B_nat, 12 * ((1 : ℝ) / ((Z : ℝ) * Real.sqrt (Z : ℝ))) := by
          refine Finset.sum_le_sum fun Z hZ => ?_
          have hZ1 := (Finset.mem_Icc.mp hZ).1
          have hZ_ne : (Z : ℝ) ≠ 0 := by
            have : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ1
            exact this.ne'
          have hsqrt_ne : Real.sqrt (Z : ℝ) ≠ 0 :=
            (Real.sqrt_pos.mpr (by exact_mod_cast hZ1)).ne'
          have hcard : ((ZShell Z).card : ℝ) ≤ 12 * (Z : ℝ) := by
            exact_mod_cast card_maxNorm2_shell_le hZ1
          calc ((ZShell Z).card : ℝ) * ((1 : ℝ) / ((Z : ℝ) ^ 2 * Real.sqrt (Z : ℝ)))
              ≤ (12 * (Z : ℝ)) * ((1 : ℝ) / ((Z : ℝ) ^ 2 * Real.sqrt (Z : ℝ))) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = 12 * ((1 : ℝ) / ((Z : ℝ) * Real.sqrt (Z : ℝ))) := by
                field_simp [hZ_ne, hsqrt_ne]
      _ = 12 * (∑ Z ∈ Finset.Icc 1 B_nat, (1 : ℝ) / ((Z : ℝ) * Real.sqrt (Z : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ 12 * 3 := mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three B_nat) (by norm_num)
      _ = 36 := by ring
  calc (∑ xz ∈ Pairs, ((yFiberFolded xz.1 xz.2 B_nat).card : ℝ))
      ≤ ∑ xz ∈ Pairs,
          ((1120 * B * Real.log B) /
            ((MaxNorm2 xz.2 : ℝ) ^ 2 * Real.sqrt (MaxNorm2 xz.2 : ℝ))) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ xz ∈ Z_good.biUnion (fun z => (X_roots z).image fun x => (x, z)),
          ((1120 * B * Real.log B) /
            ((MaxNorm2 xz.2 : ℝ) ^ 2 * Real.sqrt (MaxNorm2 xz.2 : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_pairs fun _ _ _ => by positivity
    _ ≤ ∑ z ∈ Z_good,
          ∑ xz ∈ (X_roots z).image (fun x => (x, z)),
            ((1120 * B * Real.log B) /
              ((MaxNorm2 xz.2 : ℝ) ^ 2 * Real.sqrt (MaxNorm2 xz.2 : ℝ))) :=
        finset_sum_biUnion_le_of_nonneg _ _ _ fun _ _ _ _ => by positivity
    _ ≤ ∑ z ∈ Z_good,
          ((d_U : ℝ) * ((1120 * B * Real.log B) /
            ((MaxNorm2 z : ℝ) ^ 2 * Real.sqrt (MaxNorm2 z : ℝ)))) := by
        refine Finset.sum_le_sum fun z hz => ?_
        have himg_card : (((X_roots z).image (fun x => (x, z))).card : ℝ) ≤ (d_U : ℝ) :=
          (show (((X_roots z).image (fun x => (x, z))).card : ℝ) ≤ ((X_roots z).card : ℝ) by
            exact_mod_cast Finset.card_image_le).trans (hX_card z hz)
        calc ∑ xz ∈ (X_roots z).image (fun x => (x, z)),
                ((1120 * B * Real.log B) /
                  ((MaxNorm2 xz.2 : ℝ) ^ 2 * Real.sqrt (MaxNorm2 xz.2 : ℝ)))
            = ∑ _xz ∈ (X_roots z).image (fun x => (x, z)),
                ((1120 * B * Real.log B) /
                  ((MaxNorm2 z : ℝ) ^ 2 * Real.sqrt (MaxNorm2 z : ℝ))) := by
              refine Finset.sum_congr rfl fun xz hxz => ?_
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hxz
              rfl
          _ = (((X_roots z).image (fun x => (x, z))).card : ℝ) *
                ((1120 * B * Real.log B) /
                  ((MaxNorm2 z : ℝ) ^ 2 * Real.sqrt (MaxNorm2 z : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d_U : ℝ) * ((1120 * B * Real.log B) /
                ((MaxNorm2 z : ℝ) ^ 2 * Real.sqrt (MaxNorm2 z : ℝ))) :=
              mul_le_mul_of_nonneg_right himg_card (by positivity)
    _ = (1120 * (d_U : ℝ) * B * Real.log B) *
          (∑ z ∈ Z_good, (1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2 * Real.sqrt (MaxNorm2 z : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by ring
    _ ≤ (1120 * (d_U : ℝ) * B * Real.log B) * 36 :=
        mul_le_mul_of_nonneg_left hsum_Z (by positivity)
    _ = 40320 * (d_U : ℝ) * B * Real.log B := by ring

private lemma sum_yFiberFolded_coupled_X_le_Z
    (C_uw : MvPolynomial (Fin 2) ℚ) {B : ℝ} (hB3 : 3 ≤ B) :
    let B_nat := Nat.floor B
    let d_W := (polyWU C_uw).natDegree
    (∑ xz ∈ (intBox2 B_nat ×ˢ intBox2 B_nat).filter (fun xz =>
        IsCanon2 xz.1 ∧ IsCanon2 xz.2 ∧ 0 < xz.1.2 ∧ 0 < xz.2.2 ∧
        ¬ IsSquare (xz.2.1 * xz.2.2) ∧ MaxNorm2 xz.1 ≤ MaxNorm2 xz.2 ∧
        MvPolynomial.eval ![(xz.1.1 : ℚ) / (xz.1.2 : ℚ), (xz.2.1 : ℚ) / (xz.2.2 : ℚ)] C_uw = 0 ∧
        (polyWU C_uw).map (Polynomial.evalRingHom ((xz.1.1 : ℚ) / (xz.1.2 : ℚ))) ≠ 0),
      ((yFiberFolded xz.1 xz.2 B_nat).card : ℝ)) ≤
      40320 * (d_W : ℝ) * B * Real.log B := by
  intro B_nat d_W
  have hB_pos : 0 < B := by linarith
  have hL_pos : 0 < Real.log B := lt_trans zero_lt_one (one_lt_log_of_three_le hB3)
  let Pairs := (intBox2 B_nat ×ˢ intBox2 B_nat).filter fun xz =>
    IsCanon2 xz.1 ∧ IsCanon2 xz.2 ∧ 0 < xz.1.2 ∧ 0 < xz.2.2 ∧
    ¬ IsSquare (xz.2.1 * xz.2.2) ∧ MaxNorm2 xz.1 ≤ MaxNorm2 xz.2 ∧
    MvPolynomial.eval ![(xz.1.1 : ℚ) / (xz.1.2 : ℚ), (xz.2.1 : ℚ) / (xz.2.2 : ℚ)] C_uw = 0 ∧
    (polyWU C_uw).map (Polynomial.evalRingHom ((xz.1.1 : ℚ) / (xz.1.2 : ℚ))) ≠ 0
  let X_good := (intBox2 B_nat).filter fun x =>
    IsCanon2 x ∧ 0 < x.2 ∧
    (polyWU C_uw).map (Polynomial.evalRingHom ((x.1 : ℚ) / (x.2 : ℚ))) ≠ 0
  let Z_roots (x : ℤ × ℤ) := (intBox2 B_nat).filter fun z =>
    IsCanon2 z ∧ 0 < z.2 ∧
    ((polyWU C_uw).map (Polynomial.evalRingHom ((x.1 : ℚ) / (x.2 : ℚ)))).eval
      ((z.1 : ℚ) / (z.2 : ℚ)) = 0
  have hpt : ∀ xz ∈ Pairs,
      ((yFiberFolded xz.1 xz.2 B_nat).card : ℝ) ≤
        (1120 * B * Real.log B) /
          ((MaxNorm2 xz.1 : ℝ) ^ 2 * Real.sqrt (MaxNorm2 xz.1 : ℝ)) := by
    intro ⟨x, z⟩ hxz
    obtain ⟨hbox, hx_can, hz_can, _, _, hnsq, hXZ, _, _⟩ := Finset.mem_filter.mp hxz
    obtain ⟨hxb, hzb⟩ := Finset.mem_product.mp hbox
    have h1 := yFiberFolded_trivial_sqrt_le hB3 hx_can hz_can hnsq
      (mem_intBox2_iff.mp hxb) (mem_intBox2_iff.mp hzb)
    have hX_pos : (0 : ℝ) < (MaxNorm2 x : ℝ) := by exact_mod_cast hx_can.maxNorm2_pos
    have hXZ_r : (MaxNorm2 x : ℝ) ≤ (MaxNorm2 z : ℝ) := by exact_mod_cast hXZ
    have hden : (MaxNorm2 x : ℝ) ^ 2 * Real.sqrt (MaxNorm2 x : ℝ) ≤
        (MaxNorm2 x : ℝ) * (MaxNorm2 z : ℝ) * Real.sqrt (MaxNorm2 z : ℝ) := by
      have hsq : (MaxNorm2 x : ℝ) ^ 2 ≤ (MaxNorm2 x : ℝ) * (MaxNorm2 z : ℝ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hXZ_r hX_pos.le
      exact mul_le_mul hsq (Real.sqrt_le_sqrt hXZ_r) (Real.sqrt_nonneg _) (by positivity)
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  have hsub_pairs : Pairs ⊆ X_good.biUnion fun x => (Z_roots x).image fun z => (x, z) := by
    intro ⟨x, z⟩ hxz
    obtain ⟨hbox, hx_can, hz_can, hx2, hz2, _, _, hev0, hmap_ne⟩ := Finset.mem_filter.mp hxz
    obtain ⟨hxb, hzb⟩ := Finset.mem_product.mp hbox
    refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hxb, hx_can, hx2, hmap_ne⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzb, hz_can, hz2, ?_⟩, rfl⟩
    rwa [eval_map_polyWU]
  have hZ_card : ∀ x ∈ X_good, ((Z_roots x).card : ℝ) ≤ (d_W : ℝ) := by
    intro x hx
    have hmap_ne := (Finset.mem_filter.mp hx).2.2.2
    have hnat : (Z_roots x).card ≤ d_W :=
      (card_filter_canon2_eval_zero_le hmap_ne (intBox2 B_nat)).trans Polynomial.natDegree_map_le
    exact_mod_cast hnat
  let XShell (X : ℕ) := (intBox2 X).filter fun x => MaxNorm2 x = X
  have hX_sub : X_good ⊆ (Finset.Icc 1 B_nat).biUnion XShell := by
    intro x hx
    obtain ⟨hxb, hx_can, _, _⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr
      ⟨MaxNorm2 x, Finset.mem_Icc.mpr ⟨hx_can.maxNorm2_pos, mem_intBox2_iff.mp hxb⟩,
       Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr le_rfl, rfl⟩⟩
  have hsum_X : (∑ x ∈ X_good, (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2 * Real.sqrt (MaxNorm2 x : ℝ))) ≤ 36 := by
    calc (∑ x ∈ X_good, (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2 * Real.sqrt (MaxNorm2 x : ℝ)))
        ≤ ∑ x ∈ (Finset.Icc 1 B_nat).biUnion XShell,
            (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2 * Real.sqrt (MaxNorm2 x : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hX_sub fun _ _ _ => by positivity
      _ ≤ ∑ X ∈ Finset.Icc 1 B_nat,
            ∑ x ∈ XShell X, (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2 * Real.sqrt (MaxNorm2 x : ℝ)) :=
          finset_sum_biUnion_le_of_nonneg _ _ _ fun _ _ _ _ => by positivity
      _ = ∑ X ∈ Finset.Icc 1 B_nat,
            ((XShell X).card : ℝ) * ((1 : ℝ) / ((X : ℝ) ^ 2 * Real.sqrt (X : ℝ))) := by
          refine Finset.sum_congr rfl fun X _ => ?_
          calc ∑ x ∈ XShell X, (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2 * Real.sqrt (MaxNorm2 x : ℝ))
              = ∑ _x ∈ XShell X, (1 : ℝ) / ((X : ℝ) ^ 2 * Real.sqrt (X : ℝ)) := by
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [(Finset.mem_filter.mp hx).2]
            _ = ((XShell X).card : ℝ) * ((1 : ℝ) / ((X : ℝ) ^ 2 * Real.sqrt (X : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ X ∈ Finset.Icc 1 B_nat, 12 * ((1 : ℝ) / ((X : ℝ) * Real.sqrt (X : ℝ))) := by
          refine Finset.sum_le_sum fun X hX => ?_
          have hX1 := (Finset.mem_Icc.mp hX).1
          have hX_ne : (X : ℝ) ≠ 0 := by
            have : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
            exact this.ne'
          have hsqrt_ne : Real.sqrt (X : ℝ) ≠ 0 :=
            (Real.sqrt_pos.mpr (by exact_mod_cast hX1)).ne'
          have hcard : ((XShell X).card : ℝ) ≤ 12 * (X : ℝ) := by
            exact_mod_cast card_maxNorm2_shell_le hX1
          calc ((XShell X).card : ℝ) * ((1 : ℝ) / ((X : ℝ) ^ 2 * Real.sqrt (X : ℝ)))
              ≤ (12 * (X : ℝ)) * ((1 : ℝ) / ((X : ℝ) ^ 2 * Real.sqrt (X : ℝ))) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = 12 * ((1 : ℝ) / ((X : ℝ) * Real.sqrt (X : ℝ))) := by
                field_simp [hX_ne, hsqrt_ne]
      _ = 12 * (∑ X ∈ Finset.Icc 1 B_nat, (1 : ℝ) / ((X : ℝ) * Real.sqrt (X : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ 12 * 3 := mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three B_nat) (by norm_num)
      _ = 36 := by ring
  calc (∑ xz ∈ Pairs, ((yFiberFolded xz.1 xz.2 B_nat).card : ℝ))
      ≤ ∑ xz ∈ Pairs,
          ((1120 * B * Real.log B) /
            ((MaxNorm2 xz.1 : ℝ) ^ 2 * Real.sqrt (MaxNorm2 xz.1 : ℝ))) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ xz ∈ X_good.biUnion (fun x => (Z_roots x).image fun z => (x, z)),
          ((1120 * B * Real.log B) /
            ((MaxNorm2 xz.1 : ℝ) ^ 2 * Real.sqrt (MaxNorm2 xz.1 : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_pairs fun _ _ _ => by positivity
    _ ≤ ∑ x ∈ X_good,
          ∑ xz ∈ (Z_roots x).image (fun z => (x, z)),
            ((1120 * B * Real.log B) /
              ((MaxNorm2 xz.1 : ℝ) ^ 2 * Real.sqrt (MaxNorm2 xz.1 : ℝ))) :=
        finset_sum_biUnion_le_of_nonneg _ _ _ fun _ _ _ _ => by positivity
    _ ≤ ∑ x ∈ X_good,
          ((d_W : ℝ) * ((1120 * B * Real.log B) /
            ((MaxNorm2 x : ℝ) ^ 2 * Real.sqrt (MaxNorm2 x : ℝ)))) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have himg_card : (((Z_roots x).image (fun z => (x, z))).card : ℝ) ≤ (d_W : ℝ) :=
          (show (((Z_roots x).image (fun z => (x, z))).card : ℝ) ≤ ((Z_roots x).card : ℝ) by
            exact_mod_cast Finset.card_image_le).trans (hZ_card x hx)
        calc ∑ xz ∈ (Z_roots x).image (fun z => (x, z)),
                ((1120 * B * Real.log B) /
                  ((MaxNorm2 xz.1 : ℝ) ^ 2 * Real.sqrt (MaxNorm2 xz.1 : ℝ)))
            = ∑ _xz ∈ (Z_roots x).image (fun z => (x, z)),
                ((1120 * B * Real.log B) /
                  ((MaxNorm2 x : ℝ) ^ 2 * Real.sqrt (MaxNorm2 x : ℝ))) := by
              refine Finset.sum_congr rfl fun xz hxz => ?_
              obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hxz
              rfl
          _ = (((Z_roots x).image (fun z => (x, z))).card : ℝ) *
                ((1120 * B * Real.log B) /
                  ((MaxNorm2 x : ℝ) ^ 2 * Real.sqrt (MaxNorm2 x : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d_W : ℝ) * ((1120 * B * Real.log B) /
                ((MaxNorm2 x : ℝ) ^ 2 * Real.sqrt (MaxNorm2 x : ℝ))) :=
              mul_le_mul_of_nonneg_right himg_card (by positivity)
    _ = (1120 * (d_W : ℝ) * B * Real.log B) *
          (∑ x ∈ X_good, (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2 * Real.sqrt (MaxNorm2 x : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
    _ ≤ (1120 * (d_W : ℝ) * B * Real.log B) * 36 :=
        mul_le_mul_of_nonneg_left hsum_X (by positivity)
    _ = 40320 * (d_W : ℝ) * B * Real.log B := by ring

/-- Core bound for folded (`MaxNorm2 x ≤ MaxNorm2 y`) open torsor triples on a proper anticanonical
hypersurface `V(G)`. -/
private lemma card_folded_zariskiClosed_openTriples_le
    {G : MvPolynomial (Fin 20) ℚ} {deg : ℕ} (hG : G.IsHomogeneous deg)
    (hnz : ∃ x₀ y₀ z₀ : ℤ × ℤ, MvPolynomial.eval (psiRatVec x₀ y₀ z₀) G ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 3 ≤ B →
      (((openTriplesFinset B).filter fun t =>
          MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧
          MvPolynomial.eval (psiRatVec t.1 t.2.1 t.2.2) G = 0).card : ℝ) ≤
        C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
  let A₃ := affinePoly3 G
  have hA₃_ne : A₃ ≠ 0 := affinePoly3_ne_zero hG hnz
  let P_t := polyT A₃
  have hPt_ne : P_t ≠ 0 := polyT_ne_zero hA₃_ne
  obtain ⟨m, hm_ne⟩ := exists_coeff_ne_zero hPt_ne
  let C_uw : MvPolynomial (Fin 2) ℚ := P_t.coeff m
  have hQuw_ne : polyUW C_uw ≠ 0 := polyUW_ne_zero hm_ne
  have hQwu_ne : polyWU C_uw ≠ 0 := polyWU_ne_zero hm_ne
  obtain ⟨j₀, hj₀_ne⟩ := exists_coeff_ne_zero hQuw_ne
  obtain ⟨k₀, hk₀_ne⟩ := exists_coeff_ne_zero hQwu_ne
  let R_w : Polynomial ℚ := (polyUW C_uw).coeff j₀
  let R_u : Polynomial ℚ := (polyWU C_uw).coeff k₀
  let d_t : ℕ := P_t.natDegree
  let d_U : ℕ := (polyUW C_uw).natDegree
  let d_W : ℕ := (polyWU C_uw).natDegree
  let Z_bad : Finset (ℤ × ℤ) := R_w.roots.toFinset.image ratToCanon2
  let Z_max : ℕ := Z_bad.sup MaxNorm2
  let X_bad : Finset (ℤ × ℤ) := (R_u.roots.toFinset.image ratToCanon2).filter IsCanon2
  obtain ⟨C_slab, hCslab_pos, hCslab⟩ := card_small_z_openTriples_le
  let B_cut : ℝ := max 3 (Real.exp ((Z_max : ℝ) + 1))
  let N_cut : ℝ := ((openTriplesFinset B_cut).card : ℝ)
  let C_Xbad : ℝ := ∑ x₀ ∈ X_bad, 76800 * (6 + 2 * Real.log (MaxNorm2 x₀ : ℝ))
  let ll3 : ℝ := Real.log (Real.log 3)
  have hll3_pos : 0 < ll3 := log_log_pos_of_three_le le_rfl
  let K_poly : ℝ :=
    81 + 460800 + 216 * (d_t : ℝ) + C_Xbad + 40320 * ((d_U : ℝ) + (d_W : ℝ))
  let C_high : ℝ := C_slab + K_poly / (ll3 ^ 2) + 1
  let C_low : ℝ := (N_cut + 1) / (3 * ll3 ^ 2)
  have hK_nn : 0 ≤ K_poly := by
    have hCX_nn : 0 ≤ C_Xbad := Finset.sum_nonneg fun x₀ hx₀ => by
      have hx_can : IsCanon2 x₀ := (Finset.mem_filter.mp hx₀).2
      have hlog_nn : 0 ≤ Real.log (MaxNorm2 x₀ : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hx_can.maxNorm2_pos)
      positivity
    dsimp [K_poly]; positivity
  refine ⟨max C_high C_low, lt_max_of_lt_left (by dsimp [C_high]; positivity), ?_⟩
  intro B hB3
  have hB_pos : 0 < B := by linarith
  have hL_gt1 : 1 < Real.log B := one_lt_log_of_three_le hB3
  have hLL_pos : 0 < Real.log (Real.log B) := log_log_pos_of_three_le hB3
  have hll_mono : ll3 ≤ Real.log (Real.log B) :=
    Real.log_le_log (one_lt_log_of_three_le le_rfl |>.trans' zero_lt_one)
      (Real.log_le_log (by norm_num) hB3)
  have hll_sq_le : ll3 ^ 2 ≤ (Real.log (Real.log B)) ^ 2 :=
    pow_le_pow_left₀ hll3_pos.le hll_mono 2
  by_cases hB_small : B ≤ B_cut
  · -- Compact range `3 ≤ B ≤ B_cut`
    have hsub : (openTriplesFinset B).filter
        (fun t => MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧
          MvPolynomial.eval (psiRatVec t.1 t.2.1 t.2.2) G = 0) ⊆
        openTriplesFinset B_cut := by
      intro t ht
      obtain ⟨hop, hch⟩ := mem_openTriplesFinset_iff.mp (Finset.mem_filter.mp ht).1
      exact mem_openTriplesFinset_iff.mpr ⟨hop, hch.trans hB_small⟩
    have hcard_le : (((openTriplesFinset B).filter fun t =>
        MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧
        MvPolynomial.eval (psiRatVec t.1 t.2.1 t.2.2) G = 0).card : ℝ) ≤ N_cut := by
      dsimp [N_cut]; exact_mod_cast Finset.card_le_card hsub
    have hBL2 : (3 : ℝ) ≤ B * (Real.log B) ^ 2 := by
      have : (1 : ℝ) ≤ (Real.log B) ^ 2 := by nlinarith
      nlinarith
    have hrhs_ge : 3 * ll3 ^ 2 ≤ B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 :=
      mul_le_mul hBL2 hll_sq_le (by positivity) (by positivity)
    have hClow_nn : 0 ≤ C_low := by dsimp [C_low, N_cut]; positivity
    calc (((openTriplesFinset B).filter fun t =>
            MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧
            MvPolynomial.eval (psiRatVec t.1 t.2.1 t.2.2) G = 0).card : ℝ)
        ≤ N_cut := hcard_le
      _ ≤ C_low * (3 * ll3 ^ 2) := by
          dsimp [C_low]; rw [div_mul_cancel₀ _ (by positivity)]; linarith
      _ ≤ C_low * (B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2) :=
          mul_le_mul_of_nonneg_left hrhs_ge hClow_nn
      _ ≤ max C_high C_low * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
          have : C_low ≤ max C_high C_low := le_max_right _ _
          have hmul := mul_le_mul_of_nonneg_right this
            (by positivity : 0 ≤ B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2)
          linarith
  · -- Asymptotic range `B > B_cut ≥ exp (Z_max + 1)` (so `(Z_max : ℝ) ≤ (Real.log B) ^ 4`)
    have hB_gt_exp : Real.exp ((Z_max : ℝ) + 1) ≤ B :=
      (le_max_right 3 _).trans (le_of_not_ge hB_small)
    have hZmax_le_L4 : (Z_max : ℝ) ≤ (Real.log B) ^ 4 := by
      have hL_ge : (Z_max : ℝ) + 1 ≤ Real.log B := by
        rw [← Real.log_exp ((Z_max : ℝ) + 1)]
        exact Real.log_le_log (Real.exp_pos _) hB_gt_exp
      have hL_le_L4 : Real.log B ≤ (Real.log B) ^ 4 := by
        simpa using pow_le_pow_right₀ hL_gt1.le (by norm_num : 1 ≤ 4)
      linarith
    set B_nat := Nat.floor B
    have hBnat_le : (B_nat : ℝ) ≤ B := Nat.floor_le hB_pos.le
    have hBnat_pos : 1 ≤ B_nat := Nat.le_floor (by norm_num; linarith)
    let T_G := (openTriplesFinset B).filter fun t =>
      MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧
      MvPolynomial.eval (psiRatVec t.1 t.2.1 t.2.2) G = 0
    -- Partition `T_G` into 6 pieces
    let T₁ := T_G.filter fun t => ¬ 0 < t.2.1.2
    let T₂ := T_G.filter fun t => 0 < t.2.1.2 ∧ ¬ 0 < t.1.2
    let T₃ := T_G.filter fun t =>
      0 < t.1.2 ∧ 0 < t.2.1.2 ∧
      P_t.map (MvPolynomial.eval ![(t.1.1 : ℚ) / (t.1.2 : ℚ), (t.2.2.1 : ℚ) / (t.2.2.2 : ℚ)]) ≠ 0
    let T₄ := (openTriplesFinset B).filter fun t => (MaxNorm2 t.2.2 : ℝ) ≤ (Real.log B) ^ 4
    let Z_all := (intBox2 B_nat).filter fun z => IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2)
    let T₅ := X_bad.biUnion fun x₀ =>
      Z_all.biUnion fun z => (yFiberFolded x₀ z B_nat).image fun y => (x₀, y, z)
    let Pairs_ZX := (intBox2 B_nat ×ˢ intBox2 B_nat).filter fun xz =>
      IsCanon2 xz.1 ∧ IsCanon2 xz.2 ∧ 0 < xz.1.2 ∧ 0 < xz.2.2 ∧
      ¬ IsSquare (xz.2.1 * xz.2.2) ∧ MaxNorm2 xz.2 ≤ MaxNorm2 xz.1 ∧
      MvPolynomial.eval ![(xz.1.1 : ℚ) / (xz.1.2 : ℚ), (xz.2.1 : ℚ) / (xz.2.2 : ℚ)] C_uw = 0 ∧
      (polyUW C_uw).map (Polynomial.evalRingHom ((xz.2.1 : ℚ) / (xz.2.2 : ℚ))) ≠ 0
    let Pairs_XZ := (intBox2 B_nat ×ˢ intBox2 B_nat).filter fun xz =>
      IsCanon2 xz.1 ∧ IsCanon2 xz.2 ∧ 0 < xz.1.2 ∧ 0 < xz.2.2 ∧
      ¬ IsSquare (xz.2.1 * xz.2.2) ∧ MaxNorm2 xz.1 ≤ MaxNorm2 xz.2 ∧
      MvPolynomial.eval ![(xz.1.1 : ℚ) / (xz.1.2 : ℚ), (xz.2.1 : ℚ) / (xz.2.2 : ℚ)] C_uw = 0 ∧
      (polyWU C_uw).map (Polynomial.evalRingHom ((xz.1.1 : ℚ) / (xz.1.2 : ℚ))) ≠ 0
    let T₆ := (Pairs_ZX ∪ Pairs_XZ).biUnion fun xz =>
      (yFiberFolded xz.1 xz.2 B_nat).image fun y => (xz.1, y, xz.2)
    have hcov : T_G ⊆ T₁ ∪ T₂ ∪ T₃ ∪ T₄ ∪ T₅ ∪ T₆ := by
      intro ⟨x, y, z⟩ ht
      obtain ⟨hopB, hxy_le, hev0⟩ := Finset.mem_filter.mp ht
      obtain ⟨⟨hx_can, hy_can, hz_can, hF1, hnsq⟩, hchart_r⟩ := mem_openTriplesFinset_iff.mp hopB
      dsimp at hxy_le hev0
      by_cases hy2 : 0 < y.2
      · by_cases hx2 : 0 < x.2
        · have hz2 : 0 < z.2 := (canon2_z_signs_of_not_isSquare hz_can hnsq).2
          let u : ℚ := (x.1 : ℚ) / (x.2 : ℚ)
          let w : ℚ := (z.1 : ℚ) / (z.2 : ℚ)
          by_cases hpt_nz : P_t.map (MvPolynomial.eval ![u, w]) ≠ 0
          · -- `T₃`
            simp only [Finset.mem_union]
            exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨ht, hx2, hy2, hpt_nz⟩))))
          · push Not at hpt_nz
            have hCuw0 : MvPolynomial.eval ![u, w] C_uw = 0 := by
              have hcoeff := congrArg (fun q : Polynomial ℚ => q.coeff m) hpt_nz
              simpa [C_uw, Polynomial.coeff_map] using hcoeff
            have hchart_nat : chartHeightNat x y z ≤ B_nat := Nat.le_floor hchart_r
            have hprod_le : MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 ≤ B_nat :=
              (prod_maxNorm2_le_chartHeightNat hF1).trans hchart_nat
            have hx1 : 1 ≤ MaxNorm2 x := hx_can.maxNorm2_pos
            have hy1 : 1 ≤ MaxNorm2 y := hy_can.maxNorm2_pos
            have hz1 : 1 ≤ MaxNorm2 z := hz_can.maxNorm2_pos
            have hx_B : MaxNorm2 x ≤ B_nat := by
              have : MaxNorm2 x ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by
                calc MaxNorm2 x = MaxNorm2 x * 1 * 1 := by ring
                  _ ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 :=
                      Nat.mul_le_mul (Nat.mul_le_mul_left _ hy1) (Nat.one_le_pow 2 _ hz1)
              exact this.trans hprod_le
            have hy_B : MaxNorm2 y ≤ B_nat := by
              have : MaxNorm2 y ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by
                calc MaxNorm2 y = 1 * MaxNorm2 y * 1 := by ring
                  _ ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 :=
                      Nat.mul_le_mul (Nat.mul_le_mul_right _ hx1) (Nat.one_le_pow 2 _ hz1)
              exact this.trans hprod_le
            have hz_B : MaxNorm2 z ≤ B_nat := by
              have : MaxNorm2 z ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by
                calc MaxNorm2 z = 1 * 1 * (MaxNorm2 z * 1) := by ring
                  _ ≤ (MaxNorm2 x * MaxNorm2 y) * (MaxNorm2 z * MaxNorm2 z) :=
                      Nat.mul_le_mul (Nat.mul_le_mul hx1 hy1) (Nat.mul_le_mul_left _ hz1)
                  _ = MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by ring
              exact this.trans hprod_le
            have hy_fib : y ∈ yFiberFolded x z B_nat :=
              Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hy_B, hy_can, hxy_le, hF1, hchart_nat⟩
            by_cases hQuw_w : (polyUW C_uw).map (Polynomial.evalRingHom w) = 0
            · -- `T₄`: `R_w.eval w = 0`, so `z ∈ Z_bad` and `MaxNorm2 z ≤ Z_max ≤ (log B) ^ 4`
              have hRw0 : R_w.eval w = 0 := by
                have hc := congrArg (fun q : Polynomial ℚ => q.coeff j₀) hQuw_w
                simpa [R_w, Polynomial.coeff_map] using hc
              have hz_in_bad : z ∈ Z_bad := by
                refine Finset.mem_image.mpr ⟨w, ?_, (eq_ratToCanon2_of_div_eq hz_can hz2 rfl).symm⟩
                rw [Multiset.mem_toFinset, Polynomial.mem_roots hj₀_ne]
                exact hRw0
              have hz_le_max : MaxNorm2 z ≤ Z_max := Finset.le_sup hz_in_bad
              have hz_le_L4 : (MaxNorm2 z : ℝ) ≤ (Real.log B) ^ 4 :=
                (show (MaxNorm2 z : ℝ) ≤ (Z_max : ℝ) by exact_mod_cast hz_le_max).trans hZmax_le_L4
              simp only [Finset.mem_union]
              exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hopB, hz_le_L4⟩)))
            · by_cases hQwu_u : (polyWU C_uw).map (Polynomial.evalRingHom u) = 0
              · -- `T₅`: `R_u.eval u = 0`, so `x ∈ X_bad`
                have hRu0 : R_u.eval u = 0 := by
                  have hc := congrArg (fun q : Polynomial ℚ => q.coeff k₀) hQwu_u
                  simpa [R_u, Polynomial.coeff_map] using hc
                have hx_in_bad : x ∈ X_bad := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
                    ⟨u, ?_, (eq_ratToCanon2_of_div_eq hx_can hx2 rfl).symm⟩, hx_can⟩
                  rw [Multiset.mem_toFinset, Polynomial.mem_roots hk₀_ne]
                  exact hRu0
                have hz_all : z ∈ Z_all :=
                  Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hz_B, hz_can, hnsq⟩
                simp only [Finset.mem_union]
                exact Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨x, hx_in_bad,
                  Finset.mem_biUnion.mpr ⟨z, hz_all, Finset.mem_image.mpr ⟨y, hy_fib, rfl⟩⟩⟩))
              · -- `T₆`: coupled `(x, z)`
                simp only [Finset.mem_union]
                apply Or.inr
                refine Finset.mem_biUnion.mpr ⟨(x, z), ?_, Finset.mem_image.mpr ⟨y, hy_fib, rfl⟩⟩
                rw [Finset.mem_union]
                rcases le_total (MaxNorm2 z) (MaxNorm2 x) with hZX | hXZ
                · exact Or.inl (Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨mem_intBox2_iff.mpr hx_B, mem_intBox2_iff.mpr hz_B⟩,
                     hx_can, hz_can, hx2, hz2, hnsq, hZX, hCuw0, hQuw_w⟩)
                · exact Or.inr (Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨mem_intBox2_iff.mpr hx_B, mem_intBox2_iff.mpr hz_B⟩,
                     hx_can, hz_can, hx2, hz2, hnsq, hXZ, hCuw0, hQwu_u⟩)
        · -- `T₂`: `0 < y.2 ∧ ¬ 0 < x.2`
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨ht, hy2, hx2⟩)))))
      · -- `T₁`: `¬ 0 < y.2`
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨ht, hy2⟩)))))
    -- Bound each `T₁..T₆`
    have hT₁_le : (T₁.card : ℝ) ≤ 81 * B := by
      let S := Nat.sqrt B_nat
      have hS_pos : 1 ≤ S := by
        have : Nat.sqrt 1 ≤ Nat.sqrt B_nat := Nat.sqrt_le_sqrt hBnat_pos
        simpa [S] using this
      have hS_sq : S ^ 2 ≤ B_nat := by simpa [S, sq] using Nat.sqrt_le B_nat
      have hsub1 : T₁ ⊆ intBox2 1 ×ˢ (({(1, 0)} : Finset (ℤ × ℤ)) ×ˢ intBox2 S) := by
        intro ⟨x, y, z⟩ ht
        obtain ⟨htG, hy_n⟩ := Finset.mem_filter.mp ht
        obtain ⟨hopB, hxy_le, _⟩ := Finset.mem_filter.mp htG
        obtain ⟨⟨hx_can, hy_can, hz_can, hF1, _⟩, hchart_r⟩ := mem_openTriplesFinset_iff.mp hopB
        dsimp at hy_n hxy_le
        have hy_eq : y = (1, 0) := by
          rcases hy_can.2 with hpos | ⟨hy20, hy11⟩
          · exact (hy_n hpos).elim
          · exact Prod.ext hy11 hy20
        have hy_norm : MaxNorm2 y = 1 := by rw [hy_eq]; decide
        have hx_le1 : MaxNorm2 x ≤ 1 := hxy_le.trans (le_of_eq hy_norm)
        have hprod := (prod_maxNorm2_le_chartHeightNat hF1).trans (Nat.le_floor hchart_r)
        have hz_sq : (MaxNorm2 z) ^ 2 ≤ B_nat := by
          have hx1 : 1 ≤ MaxNorm2 x := hx_can.maxNorm2_pos
          calc (MaxNorm2 z) ^ 2 = 1 * 1 * (MaxNorm2 z) ^ 2 := by ring
            _ ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul hx1 (by rw [hy_norm]))
            _ ≤ B_nat := hprod
        have hz_le_S : MaxNorm2 z ≤ S := Nat.le_sqrt.mpr (by simpa [sq] using hz_sq)
        exact Finset.mem_product.mpr ⟨mem_intBox2_iff.mpr hx_le1,
          Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hy_eq, mem_intBox2_iff.mpr hz_le_S⟩⟩
      have hnat : T₁.card ≤ 81 * B_nat := by
        calc T₁.card
            ≤ (intBox2 1 ×ˢ (({(1, 0)} : Finset (ℤ × ℤ)) ×ˢ intBox2 S)).card :=
              Finset.card_le_card hsub1
          _ = (intBox2 1).card * (1 * (intBox2 S).card) := by
              simp [Finset.card_product]
          _ ≤ (9 * 1 ^ 2) * (1 * (9 * S ^ 2)) :=
              Nat.mul_le_mul (card_intBox2_le le_rfl) (Nat.mul_le_mul_left 1 (card_intBox2_le hS_pos))
          _ = 81 * S ^ 2 := by ring
          _ ≤ 81 * B_nat := Nat.mul_le_mul_left 81 hS_sq
      exact (show (T₁.card : ℝ) ≤ 81 * (B_nat : ℝ) by exact_mod_cast hnat).trans
        (mul_le_mul_of_nonneg_left hBnat_le (by norm_num))
    have hT₂_le : (T₂.card : ℝ) ≤ 460800 * B * (Real.log B) ^ 2 := by
      have hcan10 : IsCanon2 ((1 : ℤ), (0 : ℤ)) := ⟨by decide, Or.inr ⟨rfl, rfl⟩⟩
      have hsub2 : T₂ ⊆ Z_all.biUnion fun z =>
          (yFiberFolded (1, 0) z B_nat).image fun y => ((1, 0), y, z) := by
        intro ⟨x, y, z⟩ ht
        obtain ⟨htG, _, hx_n⟩ := Finset.mem_filter.mp ht
        obtain ⟨hopB, hxy_le, _⟩ := Finset.mem_filter.mp htG
        obtain ⟨⟨hx_can, hy_can, hz_can, hF1, hnsq⟩, hchart_r⟩ := mem_openTriplesFinset_iff.mp hopB
        dsimp at hx_n hxy_le
        have hx_eq : x = (1, 0) := by
          rcases hx_can.2 with hpos | ⟨hx20, hx11⟩
          · exact (hx_n hpos).elim
          · exact Prod.ext hx11 hx20
        subst hx_eq
        have hchart_nat : chartHeightNat (1, 0) y z ≤ B_nat := Nat.le_floor hchart_r
        have hprod := (prod_maxNorm2_le_chartHeightNat hF1).trans hchart_nat
        have hy1 : 1 ≤ MaxNorm2 y := hy_can.maxNorm2_pos
        have hz1 : 1 ≤ MaxNorm2 z := hz_can.maxNorm2_pos
        have hy_B : MaxNorm2 y ≤ B_nat := by
          have : MaxNorm2 y ≤ MaxNorm2 ((1 : ℤ), (0 : ℤ)) * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by
            have hx1 : 1 ≤ MaxNorm2 ((1 : ℤ), (0 : ℤ)) := hcan10.maxNorm2_pos
            calc MaxNorm2 y = 1 * MaxNorm2 y * 1 := by ring
              _ ≤ MaxNorm2 ((1 : ℤ), (0 : ℤ)) * MaxNorm2 y * (MaxNorm2 z) ^ 2 :=
                  Nat.mul_le_mul (Nat.mul_le_mul_right _ hx1) (Nat.one_le_pow 2 _ hz1)
          exact this.trans hprod
        have hz_B : MaxNorm2 z ≤ B_nat := by
          have : MaxNorm2 z ≤ MaxNorm2 ((1 : ℤ), (0 : ℤ)) * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by
            have hx1 : 1 ≤ MaxNorm2 ((1 : ℤ), (0 : ℤ)) := hcan10.maxNorm2_pos
            calc MaxNorm2 z = 1 * 1 * (MaxNorm2 z * 1) := by ring
              _ ≤ (MaxNorm2 ((1 : ℤ), (0 : ℤ)) * MaxNorm2 y) * (MaxNorm2 z * MaxNorm2 z) :=
                  Nat.mul_le_mul (Nat.mul_le_mul hx1 hy1) (Nat.mul_le_mul_left _ hz1)
              _ = MaxNorm2 ((1 : ℤ), (0 : ℤ)) * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by ring
          exact this.trans hprod
        exact Finset.mem_biUnion.mpr
          ⟨z, Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hz_B, hz_can, hnsq⟩,
           Finset.mem_image.mpr
             ⟨y, Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hy_B, hy_can, hxy_le, hF1, hchart_nat⟩,
              rfl⟩⟩
      have hnat : T₂.card ≤ ∑ z ∈ Z_all, (yFiberFolded (1, 0) z B_nat).card :=
        (Finset.card_le_card hsub2).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
      have hfix := sum_yFiberFolded_fixed_x_le hcan10 hB3
      have hnorm10 : (MaxNorm2 ((1 : ℤ), (0 : ℤ)) : ℝ) = 1 := by
        have : MaxNorm2 ((1 : ℤ), (0 : ℤ)) = 1 := by decide
        exact_mod_cast this
      calc (T₂.card : ℝ)
          ≤ ∑ z ∈ Z_all, ((yFiberFolded (1, 0) z B_nat).card : ℝ) := by exact_mod_cast hnat
        _ ≤ 76800 * (6 + 2 * Real.log (MaxNorm2 ((1 : ℤ), (0 : ℤ)) : ℝ)) * B * (Real.log B) ^ 2 := hfix
        _ = 460800 * B * (Real.log B) ^ 2 := by rw [hnorm10, Real.log_one]; ring
    have hT₃_le : (T₃.card : ℝ) ≤ 216 * (d_t : ℝ) * B * (Real.log B) ^ 2 := by
      let XZ_hyp := (intBox2 B_nat ×ˢ intBox2 B_nat).filter fun xz =>
        1 ≤ MaxNorm2 xz.1 ∧ 1 ≤ MaxNorm2 xz.2 ∧
        (MaxNorm2 xz.1 * MaxNorm2 xz.2) ^ 2 ≤ B_nat
      let Y_gen (xz : (ℤ × ℤ) × (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
        if P_t.map (MvPolynomial.eval ![(xz.1.1 : ℚ) / (xz.1.2 : ℚ), (xz.2.1 : ℚ) / (xz.2.2 : ℚ)]) ≠ 0
        then (intBox2 B_nat).filter fun y =>
          IsCanon2 y ∧ 0 < y.2 ∧
          (P_t.map (MvPolynomial.eval ![(xz.1.1 : ℚ) / (xz.1.2 : ℚ),
            (xz.2.1 : ℚ) / (xz.2.2 : ℚ)])).eval ((y.1 : ℚ) / (y.2 : ℚ)) = 0
        else ∅
      have hsub3 : T₃ ⊆ XZ_hyp.biUnion fun xz => (Y_gen xz).image fun y => (xz.1, y, xz.2) := by
        intro ⟨x, y, z⟩ ht
        obtain ⟨htG, hx2, hy2, hpt_nz⟩ := Finset.mem_filter.mp ht
        obtain ⟨hopB, hxy_le, hev0⟩ := Finset.mem_filter.mp htG
        obtain ⟨⟨hx_can, hy_can, hz_can, hF1, hnsq⟩, hchart_r⟩ := mem_openTriplesFinset_iff.mp hopB
        dsimp at hx2 hy2 hpt_nz hxy_le hev0
        have hz2 : 0 < z.2 := (canon2_z_signs_of_not_isSquare hz_can hnsq).2
        have hchart_nat : chartHeightNat x y z ≤ B_nat := Nat.le_floor hchart_r
        have hprod := (prod_maxNorm2_le_chartHeightNat hF1).trans hchart_nat
        have hx1 : 1 ≤ MaxNorm2 x := hx_can.maxNorm2_pos
        have hy1 : 1 ≤ MaxNorm2 y := hy_can.maxNorm2_pos
        have hz1 : 1 ≤ MaxNorm2 z := hz_can.maxNorm2_pos
        have hxz_sq : (MaxNorm2 x * MaxNorm2 z) ^ 2 ≤ B_nat := by
          calc (MaxNorm2 x * MaxNorm2 z) ^ 2
              = (MaxNorm2 x * MaxNorm2 x) * (MaxNorm2 z) ^ 2 := by ring
            _ ≤ (MaxNorm2 x * MaxNorm2 y) * (MaxNorm2 z) ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hxy_le)
            _ ≤ B_nat := hprod
        have hx_B : MaxNorm2 x ≤ B_nat := by
          have : MaxNorm2 x ≤ (MaxNorm2 x * MaxNorm2 z) ^ 2 := by
            calc MaxNorm2 x = (MaxNorm2 x * 1) * 1 := by ring
              _ ≤ (MaxNorm2 x * MaxNorm2 z) * (MaxNorm2 x * MaxNorm2 z) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ hz1) (Nat.mul_pos hx1 hz1)
              _ = (MaxNorm2 x * MaxNorm2 z) ^ 2 := by ring
          exact this.trans hxz_sq
        have hz_B : MaxNorm2 z ≤ B_nat := by
          have : MaxNorm2 z ≤ (MaxNorm2 x * MaxNorm2 z) ^ 2 := by
            calc MaxNorm2 z = (1 * MaxNorm2 z) * 1 := by ring
              _ ≤ (MaxNorm2 x * MaxNorm2 z) * (MaxNorm2 x * MaxNorm2 z) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_right _ hx1) (Nat.mul_pos hx1 hz1)
              _ = (MaxNorm2 x * MaxNorm2 z) ^ 2 := by ring
          exact this.trans hxz_sq
        have hy_B : MaxNorm2 y ≤ B_nat := by
          have : MaxNorm2 y ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by
            calc MaxNorm2 y = 1 * MaxNorm2 y * 1 := by ring
              _ ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 :=
                  Nat.mul_le_mul (Nat.mul_le_mul_right _ hx1) (Nat.one_le_pow 2 _ hz1)
          exact this.trans hprod
        have hev_aff : MvPolynomial.eval
            ![(x.1 : ℚ) / (x.2 : ℚ), (y.1 : ℚ) / (y.2 : ℚ), (z.1 : ℚ) / (z.2 : ℚ)] A₃ = 0 :=
          eval_affinePoly3_int_eq_zero hG hx2.ne' hy2.ne' hz2.ne' hev0
        have hy_in_Y : y ∈ Y_gen (x, z) := by
          dsimp [Y_gen]
          rw [ite_eq_left_iff.mpr fun h => (h hpt_nz).elim]
          refine Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hy_B, hy_can, hy2, ?_⟩
          rwa [eval_map_polyT]
        exact Finset.mem_biUnion.mpr
          ⟨(x, z), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨mem_intBox2_iff.mpr hx_B, mem_intBox2_iff.mpr hz_B⟩,
             hx1, hz1, hxz_sq⟩,
           Finset.mem_image.mpr ⟨y, hy_in_Y, rfl⟩⟩
      have hY_card : ∀ xz ∈ XZ_hyp, (Y_gen xz).card ≤ d_t := by
        intro xz _
        dsimp [Y_gen]
        by_cases hnz_pt :
            P_t.map (MvPolynomial.eval ![(xz.1.1 : ℚ) / (xz.1.2 : ℚ),
              (xz.2.1 : ℚ) / (xz.2.2 : ℚ)]) ≠ 0
        · rw [ite_eq_left_iff.mpr fun h => (h hnz_pt).elim]
          exact (card_filter_canon2_eval_zero_le hnz_pt (intBox2 B_nat)).trans
            Polynomial.natDegree_map_le
        · rw [ite_eq_right_iff.mpr fun h => (hnz_pt h).elim]
          simp
      have hnat : T₃.card ≤ d_t * XZ_hyp.card := by
        calc T₃.card
            ≤ (XZ_hyp.biUnion fun xz => (Y_gen xz).image fun y => (xz.1, y, xz.2)).card :=
              Finset.card_le_card hsub3
          _ ≤ ∑ xz ∈ XZ_hyp, ((Y_gen xz).image fun y => (xz.1, y, xz.2)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _xz ∈ XZ_hyp, d_t :=
              Finset.sum_le_sum fun xz hxz => Finset.card_image_le.trans (hY_card xz hxz)
          _ = XZ_hyp.card * d_t := by rw [Finset.sum_const, smul_eq_mul]
          _ = d_t * XZ_hyp.card := Nat.mul_comm _ _
      have hlog1B : 1 + Real.log (B_nat : ℝ) ≤ 2 * (Real.log B) ^ 2 := by
        have h1 : Real.log (B_nat : ℝ) ≤ Real.log B :=
          Real.log_le_log (by exact_mod_cast hBnat_pos) hBnat_le
        have h2 : Real.log B ≤ (Real.log B) ^ 2 := by
          simpa using pow_le_pow_right₀ hL_gt1.le (by norm_num : 1 ≤ 2)
        have h3 : (1 : ℝ) ≤ (Real.log B) ^ 2 := one_le_pow₀ hL_gt1.le
        linarith
      calc (T₃.card : ℝ)
          ≤ (d_t : ℝ) * (XZ_hyp.card : ℝ) := by exact_mod_cast hnat
        _ ≤ (d_t : ℝ) * (108 * (B_nat : ℝ) * (1 + Real.log (B_nat : ℝ))) :=
            mul_le_mul_of_nonneg_left (card_xz_hyperbola_le hBnat_pos) (Nat.cast_nonneg d_t)
        _ ≤ (d_t : ℝ) * (108 * B * (2 * (Real.log B) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d_t)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hBnat_le (by norm_num)) hlog1B
              (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hBnat_pos)))
              (mul_nonneg (by norm_num) hB_pos.le)
        _ = 216 * (d_t : ℝ) * B * (Real.log B) ^ 2 := by ring
    have hT₄_le : (T₄.card : ℝ) ≤
        C_slab * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := hCslab B hB3
    have hT₅_le : (T₅.card : ℝ) ≤ C_Xbad * B * (Real.log B) ^ 2 := by
      have hnat : T₅.card ≤ ∑ x₀ ∈ X_bad, ∑ z ∈ Z_all, (yFiberFolded x₀ z B_nat).card := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x₀ _ => ?_)
        exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
      calc (T₅.card : ℝ)
          ≤ ∑ x₀ ∈ X_bad, ∑ z ∈ Z_all, ((yFiberFolded x₀ z B_nat).card : ℝ) := by
            exact_mod_cast hnat
        _ ≤ ∑ x₀ ∈ X_bad,
              (76800 * (6 + 2 * Real.log (MaxNorm2 x₀ : ℝ)) * B * (Real.log B) ^ 2) :=
            Finset.sum_le_sum fun x₀ hx₀ =>
              sum_yFiberFolded_fixed_x_le (Finset.mem_filter.mp hx₀).2 hB3
        _ = C_Xbad * B * (Real.log B) ^ 2 := by
            dsimp [C_Xbad]; rw [Finset.sum_mul, Finset.sum_mul]
    have hT₆_le : (T₆.card : ℝ) ≤
        40320 * ((d_U : ℝ) + (d_W : ℝ)) * B * (Real.log B) ^ 2 := by
      have hnat : T₆.card ≤
          (∑ xz ∈ Pairs_ZX, (yFiberFolded xz.1 xz.2 B_nat).card) +
          (∑ xz ∈ Pairs_XZ, (yFiberFolded xz.1 xz.2 B_nat).card) := by
        calc T₆.card
            ≤ ∑ xz ∈ Pairs_ZX ∪ Pairs_XZ,
                ((yFiberFolded xz.1 xz.2 B_nat).image fun y => (xz.1, y, xz.2)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ xz ∈ Pairs_ZX ∪ Pairs_XZ, (yFiberFolded xz.1 xz.2 B_nat).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ ≤ (∑ xz ∈ Pairs_ZX, (yFiberFolded xz.1 xz.2 B_nat).card) +
              (∑ xz ∈ Pairs_XZ, (yFiberFolded xz.1 xz.2 B_nat).card) := by
              have hsu := Finset.sum_union_inter (s₁ := Pairs_ZX) (s₂ := Pairs_XZ)
                (f := fun xz => (yFiberFolded xz.1 xz.2 B_nat).card)
              omega
      have hL_le_L2 : Real.log B ≤ (Real.log B) ^ 2 := by
        simpa using pow_le_pow_right₀ hL_gt1.le (by norm_num : 1 ≤ 2)
      have hcoeff_nn : 0 ≤ 40320 * ((d_U : ℝ) + (d_W : ℝ)) * B :=
        mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          hB_pos.le
      calc (T₆.card : ℝ)
          ≤ (∑ xz ∈ Pairs_ZX, ((yFiberFolded xz.1 xz.2 B_nat).card : ℝ)) +
            (∑ xz ∈ Pairs_XZ, ((yFiberFolded xz.1 xz.2 B_nat).card : ℝ)) := by
            exact_mod_cast hnat
        _ ≤ 40320 * (d_U : ℝ) * B * Real.log B + 40320 * (d_W : ℝ) * B * Real.log B :=
            add_le_add (sum_yFiberFolded_coupled_Z_le_X C_uw hB3)
              (sum_yFiberFolded_coupled_X_le_Z C_uw hB3)
        _ = (40320 * ((d_U : ℝ) + (d_W : ℝ)) * B) * Real.log B := by ring
        _ ≤ (40320 * ((d_U : ℝ) + (d_W : ℝ)) * B) * (Real.log B) ^ 2 :=
            mul_le_mul_of_nonneg_left hL_le_L2 hcoeff_nn
        _ = 40320 * ((d_U : ℝ) + (d_W : ℝ)) * B * (Real.log B) ^ 2 := by ring
    -- Sum `T₁..T₆`
    have htotal_nat : T_G.card ≤ T₁.card + T₂.card + T₃.card + T₄.card + T₅.card + T₆.card := by
      calc T_G.card ≤ (T₁ ∪ T₂ ∪ T₃ ∪ T₄ ∪ T₅ ∪ T₆).card := Finset.card_le_card hcov
        _ ≤ (T₁ ∪ T₂ ∪ T₃ ∪ T₄ ∪ T₅).card + T₆.card := Finset.card_union_le _ _
        _ ≤ (T₁ ∪ T₂ ∪ T₃ ∪ T₄).card + T₅.card + T₆.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (T₁ ∪ T₂ ∪ T₃).card + T₄.card + T₅.card + T₆.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ ≤ (T₁ ∪ T₂).card + T₃.card + T₄.card + T₅.card + T₆.card :=
            Nat.add_le_add_right
              (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
        _ ≤ T₁.card + T₂.card + T₃.card + T₄.card + T₅.card + T₆.card :=
            Nat.add_le_add_right (Nat.add_le_add_right
              (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _) _
    have hBL2_nn : 0 ≤ B * (Real.log B) ^ 2 := mul_nonneg hB_pos.le (sq_nonneg _)
    have hpos_rhs : 0 ≤ B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 :=
      mul_nonneg hBL2_nn (sq_nonneg _)
    have hB_le_BL2 : B ≤ B * (Real.log B) ^ 2 :=
      le_mul_of_one_le_right hB_pos.le (one_le_pow₀ hL_gt1.le)
    have hK_term : K_poly * B * (Real.log B) ^ 2 ≤
        (K_poly / (ll3 ^ 2)) * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (Real.log (Real.log B)) ^ 2 / (ll3 ^ 2) :=
        (one_le_div (pow_pos hll3_pos 2)).mpr hll_sq_le
      calc K_poly * B * (Real.log B) ^ 2
          = (K_poly * (B * (Real.log B) ^ 2)) * 1 := by ring
        _ ≤ (K_poly * (B * (Real.log B) ^ 2)) * ((Real.log (Real.log B)) ^ 2 / (ll3 ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hK_nn hBL2_nn)
        _ = (K_poly / (ll3 ^ 2)) * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by ring
    calc (T_G.card : ℝ)
        ≤ (T₁.card : ℝ) + (T₂.card : ℝ) + (T₃.card : ℝ) +
          (T₄.card : ℝ) + (T₅.card : ℝ) + (T₆.card : ℝ) := by exact_mod_cast htotal_nat
      _ ≤ 81 * B + 460800 * B * (Real.log B) ^ 2 +
          216 * (d_t : ℝ) * B * (Real.log B) ^ 2 +
          C_slab * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 +
          C_Xbad * B * (Real.log B) ^ 2 +
          40320 * ((d_U : ℝ) + (d_W : ℝ)) * B * (Real.log B) ^ 2 := by
          linarith [hT₁_le, hT₂_le, hT₃_le, hT₄_le, hT₅_le, hT₆_le]
      _ ≤ C_slab * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 +
          K_poly * B * (Real.log B) ^ 2 := by
          dsimp [K_poly]; linarith
      _ ≤ C_high * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
          dsimp [C_high]; linarith
      _ ≤ max C_high C_low * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
          have : C_high ≤ max C_high C_low := le_max_left _ _
          have hmul := mul_le_mul_of_nonneg_right this hpos_rhs
          linarith

/-- Full unfolded bound on open torsor triples `(x, y, z) ∈ openTriplesFinset B` vanishing on a
homogeneous anticanonical polynomial `G` whose basic open `D_+(G) ∩ X(ℚ)` is non-empty. -/
theorem card_zariskiClosed_openTriples_le
    {G : MvPolynomial (Fin 20) ℚ} {deg : ℕ} (hG : G.IsHomogeneous deg)
    {P₀ : Fano43Point} (hP₀ : P₀ ∈ basicProjectiveOpen G deg hG) :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ B : ℝ, 3 ≤ B →
      (((openTriplesFinset B).filter fun t =>
          MvPolynomial.eval (psiRatVec t.1 t.2.1 t.2.2) G = 0).card : ℝ) ≤
        C_G * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
  obtain ⟨a, xs, ys, _, _, hev_nz⟩ := exists_split_square_fiber_nonvanishing hG hP₀
  have hnz_G : ∃ x₀ y₀ z₀ : ℤ × ℤ, MvPolynomial.eval (psiRatVec x₀ y₀ z₀) G ≠ 0 :=
    ⟨xs, ys, ((a : ℤ) ^ 2, 1), hev_nz⟩
  have hG_sw : (swapXYPoly G).IsHomogeneous deg := isHomogeneous_swapXYPoly hG
  have hnz_sw : ∃ x₀ y₀ z₀ : ℤ × ℤ, MvPolynomial.eval (psiRatVec x₀ y₀ z₀) (swapXYPoly G) ≠ 0 :=
    ⟨ys, xs, ((a : ℤ) ^ 2, 1), by rw [eval_swapXYPoly]; exact hev_nz⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := card_folded_zariskiClosed_openTriples_le hG hnz_G
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := card_folded_zariskiClosed_openTriples_le hG_sw hnz_sw
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, ?_⟩
  intro B hB3
  let T_all := (openTriplesFinset B).filter fun t =>
    MvPolynomial.eval (psiRatVec t.1 t.2.1 t.2.2) G = 0
  let T_le := T_all.filter fun t => MaxNorm2 t.1 ≤ MaxNorm2 t.2.1
  let T_gt := T_all.filter fun t => ¬ MaxNorm2 t.1 ≤ MaxNorm2 t.2.1
  have hsum : T_all.card = T_le.card + T_gt.card :=
    (Finset.card_filter_add_card_filter_not
      (s := T_all) (fun t => MaxNorm2 t.1 ≤ MaxNorm2 t.2.1)).symm
  have hle_eq : T_le = (openTriplesFinset B).filter (fun t =>
      MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧
      MvPolynomial.eval (psiRatVec t.1 t.2.1 t.2.2) G = 0) := by
    ext t; simp only [T_le, T_all, Finset.mem_filter]; tauto
  have hgt_le : T_gt.card ≤ ((openTriplesFinset B).filter fun t =>
      MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧
      MvPolynomial.eval (psiRatVec t.1 t.2.1 t.2.2) (swapXYPoly G) = 0).card := by
    refine Finset.card_le_card_of_injOn (fun t => (t.2.1, t.1, t.2.2)) ?_ ?_
    · intro ⟨x, y, z⟩ ht
      obtain ⟨htA, hnot⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      obtain ⟨hopB, hev0⟩ := Finset.mem_filter.mp htA
      obtain ⟨⟨hx, hy, hz, hF1, hnsq⟩, hch⟩ := mem_openTriplesFinset_iff.mp hopB
      have hF1' : F1Int y x ≠ 0 := by rw [F1Int_swap]; exact neg_ne_zero.mpr hF1
      have hopB' : (y, x, z) ∈ openTriplesFinset B :=
        mem_openTriplesFinset_iff.mpr ⟨⟨hy, hx, hz, hF1', hnsq⟩, by rwa [chartHeightNat_swap]⟩
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hopB', ?_, ?_⟩)
      · dsimp at hnot ⊢; omega
      · dsimp at hev0 ⊢; rwa [eval_swapXYPoly]
    · rintro ⟨x₁, y₁, z₁⟩ _ ⟨x₂, y₂, z₂⟩ _ heq
      dsimp at heq
      obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rfl
  calc (T_all.card : ℝ)
      = (T_le.card : ℝ) + (T_gt.card : ℝ) := by exact_mod_cast hsum
    _ ≤ C₁ * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 +
        C₂ * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
        rw [hle_eq]
        exact add_le_add (hC₁ B hB3)
          ((show (T_gt.card : ℝ) ≤ _ by exact_mod_cast hgt_le).trans (hC₂ B hB3))
    _ = (C₁ + C₂) * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by ring

/-- **Zariski-Closed Complement Bound Outside `Z_LST(X)`**:
For every non-empty Zariski-open subset `U ⊆ X(ℚ)` (`ContainsNonemptyZariskiOpen U`), rational points of
anticanonical height `H_{-K_X}(P) ≤ B` outside `Z_LST(X)` and outside `U` satisfy
`#({ P ∈ thinComplementBoundedHeight B | P ∉ U }) = O_U(B (log B)² (log log B)²)` for all `B ≥ 3`. -/
theorem thinComplement_zariskiClosed_le {U : Set Fano43Point} (hU : ContainsNonemptyZariskiOpen U) :
    ∃ C_U : ℝ, 0 < C_U ∧ ∀ B : ℝ, 3 ≤ B →
      (({ P ∈ thinComplementBoundedHeight B | P ∉ U }).ncard : ℝ) ≤
        C_U * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
  rcases hU with ⟨deg, G, hG, ⟨P₀, hP₀⟩, hsubU⟩
  obtain ⟨C_G, hCG_pos, hCG⟩ := card_zariskiClosed_openTriples_le hG hP₀
  refine ⟨C_G, hCG_pos, ?_⟩
  intro B hB3
  let T_zero := (openTriplesFinset B).filter fun t =>
    MvPolynomial.eval (psiRatVec t.1 t.2.1 t.2.2) G = 0
  let Img : Finset Fano43Point := T_zero.attach.image fun ⟨t, ht⟩ =>
    let hop := (mem_openTriplesFinset_iff.mp (Finset.mem_filter.mp ht).1).1
    pointOfTriple t.1 t.2.1 t.2.2 hop.1 hop.2.1 hop.2.2.1 hop.2.2.2.1
  have hset_sub : { P ∈ thinComplementBoundedHeight B | P ∉ U } ⊆ (↑Img : Set Fano43Point) := by
    intro P ⟨hP_thin, hP_notU⟩
    rw [thinComplementBoundedHeight_eq_image B] at hP_thin
    simp only [Finset.coe_image, Set.mem_image, Finset.coe_attach, Set.mem_univ, true_and,
      Subtype.exists] at hP_thin
    obtain ⟨t, ht, rfl⟩ := hP_thin
    have hop := (mem_openTriplesFinset_iff.mp ht).1
    have hnot_basic :
        pointOfTriple t.1 t.2.1 t.2.2 hop.1 hop.2.1 hop.2.2.1 hop.2.2.2.1 ∉
          basicProjectiveOpen G deg hG :=
      fun hb => hP_notU (hsubU hb)
    have hev0 : MvPolynomial.eval (psiRatVec t.1 t.2.1 t.2.2) G = 0 := by
      by_contra hne0
      apply hnot_basic
      dsimp [basicProjectiveOpen, pointOfTriple]
      have hsec : anticanonicalSection20
          (coordOfIntTriple t.1 t.2.1 t.2.2 hop.1.ne_zero hop.2.1.ne_zero hop.2.2.1.ne_zero
            (fun h => hop.2.2.2.1 h.1)) = psiRatVec t.1 t.2.1 t.2.2 :=
        funext (anticanonicalSection20_coordOfIntTriple t.1 t.2.1 t.2.2
          hop.1.ne_zero hop.2.1.ne_zero hop.2.2.1.ne_zero (fun h => hop.2.2.2.1 h.1))
      rwa [hsec]
    have ht_zero : t ∈ T_zero := Finset.mem_filter.mpr ⟨ht, hev0⟩
    simp only [Img, Finset.coe_image, Set.mem_image, Finset.coe_attach, Set.mem_univ, true_and,
      Subtype.exists]
    exact ⟨t, ht_zero, rfl⟩
  have hncard_le : ({ P ∈ thinComplementBoundedHeight B | P ∉ U }).ncard ≤ T_zero.card := by
    calc ({ P ∈ thinComplementBoundedHeight B | P ∉ U }).ncard
        ≤ (↑Img : Set Fano43Point).ncard := Set.ncard_le_ncard hset_sub (Finset.finite_toSet Img)
      _ = Img.card := Set.ncard_coe_finset Img
      _ ≤ T_zero.attach.card := Finset.card_image_le
      _ = T_zero.card := Finset.card_attach
  exact (show (({ P ∈ thinComplementBoundedHeight B | P ∉ U }).ncard : ℝ) ≤ (T_zero.card : ℝ) by
    exact_mod_cast hncard_le).trans (hCG B hB3)

end TruthMines.Results.FanoThreefold43Manin

end
