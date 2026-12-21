import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Squarefree
import TruthMines.Core.NumberTheory.Campana.Powerful

/-!
# Squareful values of binary cubic forms, `SL₂(ℤ)` covariance, and squarefree-cube strata

For an integer binary cubic form
`F(X, Y) = c₃ X³ + c₂ X² Y + c₁ X Y² + c₀ Y³` with nonzero discriminant (`F.Separable`),
`squarefulPoints F B` counts canonical projective representatives `[x : y] ∈ ℙ¹(ℚ)`
(`gcd(|x|, |y|) = 1`, `y > 0` or `(x, y) = (1, 0)`) of naive height `max(|x|, |y|) ≤ B`
with `F(x, y) ≠ 0` whose value `|F(x, y)|` is squareful (`Campana.Full 2`).

When `F` is primitive (`gcd(c₃, c₂, c₁, c₀) = 1`) and irreducible over `ℚ`, `V(F)(ℚ) = ∅`
and the closure `V(F) ⊂ ℙ¹_ℤ` is a single horizontal prime divisor with no vertical fibers,
so `squarefulPoints F B` coincides with the Campana `ℤ`-points of bounded height on
`(ℙ¹_ℤ, (1/2) V(F))` (Pieropan–Smeets–Tanimoto–Várilly-Alvarado, Definition 3.4). When `F`
is primitive and reducible over `ℚ`, `F(x, y) ≠ 0` excludes the finitely many boundary points
in `V(F)(ℚ)` (which PSTVA Definition 3.3 admits with infinite multiplicity for weight `1/2`),
so `squarefulPoints F B` counts weak Campana points on the open complement `ℙ¹ \ V(F)`
(requiring the product `|F(x, y)|` rather than each irreducible factor separately to be
squareful); when `F` has nontrivial integer content, the condition depends on that scalar
content as well.

Because `F(-x, -y) = -F(x, y)` is homogeneous of odd degree `3`, choosing the antipodal
representative with `0 < F(x, y)` establishes an exact bijection between `squarefulPoints F B`
and `positiveSquareful F B`, which decomposes fiberwise over the positive squarefree residual
base `d = resRoot |F(x, y)|` satisfying `|F(x, y)| = d³ u²`.
-/

open Finset
open TruthMines.Core.NumberTheory
open scoped Classical

noncomputable section

namespace BinaryCubicCampana

/-- Integer binary cubic form `c₃ X³ + c₂ X² Y + c₁ X Y² + c₀ Y³`. -/
structure BinaryCubic where
  c3 : ℤ
  c2 : ℤ
  c1 : ℤ
  c0 : ℤ
deriving DecidableEq

namespace BinaryCubic

/-- Homogeneous evaluation `F(x, y)`. -/
def eval (F : BinaryCubic) (p : ℤ × ℤ) : ℤ :=
  F.c3 * p.1 ^ 3 + F.c2 * p.1 ^ 2 * p.2 + F.c1 * p.1 * p.2 ^ 2 + F.c0 * p.2 ^ 3

/-- Classical cubic discriminant `Δ(F)`. -/
def discr (F : BinaryCubic) : ℤ :=
  F.c2 ^ 2 * F.c1 ^ 2 - 4 * F.c3 * F.c1 ^ 3 - 4 * F.c2 ^ 3 * F.c0 -
    27 * F.c3 ^ 2 * F.c0 ^ 2 + 18 * F.c3 * F.c2 * F.c1 * F.c0

/-- Separability of `F` over `ℚ` (three distinct geometric roots in `ℙ¹(ℚ̄)`). -/
def Separable (F : BinaryCubic) : Prop := F.discr ≠ 0

lemma eval_zero (F : BinaryCubic) : F.eval (0, 0) = 0 := by
  simp [eval]

lemma eval_neg (F : BinaryCubic) (p : ℤ × ℤ) : F.eval (-p.1, -p.2) = -F.eval p := by
  simp only [eval]
  ring

lemma eval_smul (F : BinaryCubic) (k : ℤ) (p : ℤ × ℤ) :
    F.eval (k * p.1, k * p.2) = k ^ 3 * F.eval p := by
  simp only [eval]
  ring

lemma ne_zero_of_separable {F : BinaryCubic} (hF : F.Separable) :
    F.c3 ≠ 0 ∨ F.c2 ≠ 0 ∨ F.c1 ≠ 0 ∨ F.c0 ≠ 0 := by
  by_contra! h
  apply hF
  rcases h with ⟨h3, h2, h1, h0⟩
  simp [discr, h3, h2, h1, h0]

end BinaryCubic

/-! ## `SL₂(ℤ)` coordinate changes and positive leading-coefficient reduction -/

/-- Element of `SL₂(ℤ)`. -/
structure SL2Z where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  det_eq : a * d - b * c = 1

namespace SL2Z

/-- Linear action of `SL₂(ℤ)` on `ℤ × ℤ`. -/
def act (A : SL2Z) (p : ℤ × ℤ) : ℤ × ℤ :=
  (A.a * p.1 + A.b * p.2, A.c * p.1 + A.d * p.2)

/-- Inverse matrix in `SL₂(ℤ)`. -/
def inv (A : SL2Z) : SL2Z where
  a := A.d
  b := -A.b
  c := -A.c
  d := A.a
  det_eq := by linear_combination A.det_eq

lemma act_inv (A : SL2Z) (p : ℤ × ℤ) : A.act (A.inv.act p) = p := by
  ext <;> dsimp [act, inv]
  · linear_combination p.1 * A.det_eq
  · linear_combination p.2 * A.det_eq

lemma inv_act (A : SL2Z) (p : ℤ × ℤ) : A.inv.act (A.act p) = p := by
  ext <;> dsimp [act, inv]
  · linear_combination p.1 * A.det_eq
  · linear_combination p.2 * A.det_eq

lemma isCoprime_of_act (A : SL2Z) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    IsCoprime (A.act p).1 (A.act p).2 := by
  obtain ⟨u, v, huv⟩ := hp
  refine ⟨u * A.d - v * A.c, -u * A.b + v * A.a, ?_⟩
  dsimp [act]
  linear_combination huv + (u * p.1 + v * p.2) * A.det_eq

/-- Norm bound `|A(p)|_∞ ≤ (|a| + |b| + |c| + |d|) * |p|_∞`. -/
def norm1 (A : SL2Z) : ℕ :=
  A.a.natAbs + A.b.natAbs + A.c.natAbs + A.d.natAbs

lemma norm1_pos (A : SL2Z) : 0 < A.norm1 := by
  by_contra h
  have h0 : A.norm1 = 0 := Nat.eq_zero_of_not_pos h
  unfold norm1 at h0
  have ha : A.a = 0 := Int.natAbs_eq_zero.mp (by omega)
  have hb : A.b = 0 := Int.natAbs_eq_zero.mp (by omega)
  have hd := A.det_eq
  simp [ha, hb] at hd

end SL2Z

namespace BinaryCubic

/-- Pullback binary cubic `(F.transform A)(X, Y) = F(A(X, Y))`. -/
def transform (F : BinaryCubic) (A : SL2Z) : BinaryCubic where
  c3 := F.eval (A.a, A.c)
  c2 := 3 * F.c3 * A.a ^ 2 * A.b + F.c2 * (2 * A.a * A.b * A.c + A.a ^ 2 * A.d) +
          F.c1 * (A.b * A.c ^ 2 + 2 * A.a * A.c * A.d) + 3 * F.c0 * A.c ^ 2 * A.d
  c1 := 3 * F.c3 * A.a * A.b ^ 2 + F.c2 * (A.b ^ 2 * A.c + 2 * A.a * A.b * A.d) +
          F.c1 * (2 * A.b * A.c * A.d + A.a * A.d ^ 2) + 3 * F.c0 * A.c * A.d ^ 2
  c0 := F.eval (A.b, A.d)

lemma eval_transform (F : BinaryCubic) (A : SL2Z) (p : ℤ × ℤ) :
    (F.transform A).eval p = F.eval (A.act p) := by
  simp only [transform, eval, SL2Z.act]
  ring

lemma discr_transform (F : BinaryCubic) (A : SL2Z) :
    (F.transform A).discr = F.discr := by
  have h : (F.transform A).discr = (A.a * A.d - A.b * A.c) ^ 6 * F.discr := by
    simp only [transform, discr, eval]
    ring
  rw [h, A.det_eq, one_pow, one_mul]

lemma separable_transform {F : BinaryCubic} (hF : F.Separable) (A : SL2Z) :
    (F.transform A).Separable := by
  unfold Separable at *
  rwa [F.discr_transform A]

/-- Every separable binary cubic admits an `SL₂(ℤ)` frame with strictly positive `X³` coefficient. -/
lemma exists_pos_c3 {F : BinaryCubic} (hF : F.Separable) :
    ∃ A : SL2Z, 0 < (F.transform A).c3 := by
  have hnz : ∃ k : ℤ, F.eval (k, -1) ≠ 0 := by
    by_contra! hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    have h3 := hall 3
    simp only [eval] at h0 h1 h2 h3
    rcases F.ne_zero_of_separable hF with hc | hc | hc | hc <;> omega
  obtain ⟨k, hk⟩ := hnz
  rcases lt_trichotomy (F.eval (k, -1)) 0 with hlt | heq | hgt
  · refine ⟨⟨-k, -1, 1, 0, by ring⟩, ?_⟩
    change 0 < F.eval (-k, 1)
    have he : F.eval (-k, 1) = -F.eval (k, -1) := by simp only [eval]; ring
    omega
  · exact (hk heq).elim
  · exact ⟨⟨k, 1, -1, 0, by ring⟩, hgt⟩

end BinaryCubic

/-! ## Projective `ℙ¹(ℚ)` squareful-value count and positive-value antipodal bijection -/

/-- Canonical primitive representative of a point in `ℙ¹(ℚ)`. -/
def IsCanonical (p : ℤ × ℤ) : Prop :=
  IsCoprime p.1 p.2 ∧ (0 < p.2 ∨ (p.2 = 0 ∧ p.1 = 1))

/-- Naive projective Weil height `max(|x|, |y|)` on `ℙ¹(ℚ)`. -/
def height (p : ℤ × ℤ) : ℕ :=
  max p.1.natAbs p.2.natAbs

lemma height_neg (p : ℤ × ℤ) : height (-p.1, -p.2) = height p := by
  simp [height]

lemma height_act_le (A : SL2Z) (p : ℤ × ℤ) :
    height (A.act p) ≤ A.norm1 * height p := by
  have h1 : p.1.natAbs ≤ height p := le_max_left _ _
  have h2 : p.2.natAbs ≤ height p := le_max_right _ _
  have ha : (A.a * p.1 + A.b * p.2).natAbs ≤
      (A.a.natAbs + A.b.natAbs) * height p := by
    calc
      (A.a * p.1 + A.b * p.2).natAbs
        ≤ (A.a * p.1).natAbs + (A.b * p.2).natAbs := Int.natAbs_add_le _ _
      _ = A.a.natAbs * p.1.natAbs + A.b.natAbs * p.2.natAbs := by simp [Int.natAbs_mul]
      _ ≤ A.a.natAbs * height p + A.b.natAbs * height p :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
      _ = (A.a.natAbs + A.b.natAbs) * height p := by ring
  have hc : (A.c * p.1 + A.d * p.2).natAbs ≤
      (A.c.natAbs + A.d.natAbs) * height p := by
    calc
      (A.c * p.1 + A.d * p.2).natAbs
        ≤ (A.c * p.1).natAbs + (A.d * p.2).natAbs := Int.natAbs_add_le _ _
      _ = A.c.natAbs * p.1.natAbs + A.d.natAbs * p.2.natAbs := by simp [Int.natAbs_mul]
      _ ≤ A.c.natAbs * height p + A.d.natAbs * height p :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
      _ = (A.c.natAbs + A.d.natAbs) * height p := by ring
  unfold height SL2Z.act SL2Z.norm1
  refine max_le (ha.trans (Nat.mul_le_mul_right _ (by omega)))
    (hc.trans (Nat.mul_le_mul_right _ (by omega)))

/-- Ambient integer box containing all pairs of naive height at most `B`. -/
def heightBox (B : ℝ) : Finset (ℤ × ℤ) :=
  let M : ℤ := ⌊B⌋₊
  Icc (-M) M ×ˢ Icc (-M) M

lemma mem_heightBox_of_le {p : ℤ × ℤ} {B : ℝ} (h : (height p : ℝ) ≤ B) :
    p ∈ heightBox B := by
  have hB : 0 ≤ B := (Nat.cast_nonneg (height p)).trans h
  have hf : height p ≤ ⌊B⌋₊ := Nat.le_floor h
  have h1 : p.1.natAbs ≤ ⌊B⌋₊ := (le_max_left _ _).trans hf
  have h2 : p.2.natAbs ≤ ⌊B⌋₊ := (le_max_right _ _).trans hf
  simp only [heightBox, mem_product, mem_Icc]
  omega

/-- Canonical projective representatives `p = (x, y)` of naive height at most `B` with
`F(x, y) ≠ 0` and `|F(x, y)|` squareful (`Campana.Full 2`). For primitive `ℚ`-irreducible `F`
(`V(F)(ℚ) = ∅`), these are the Campana `ℤ`-points of height at most `B` on `(ℙ¹_ℤ, (1/2) V(F))`;
for primitive reducible `F`, these are the weak Campana points on `ℙ¹ \ V(F)` of height at most `B`. -/
def squarefulPoints (F : BinaryCubic) (B : ℝ) : Finset (ℤ × ℤ) :=
  (heightBox B).filter fun p =>
    IsCanonical p ∧ (height p : ℝ) ≤ B ∧ F.eval p ≠ 0 ∧ Campana.Full 2 (F.eval p).natAbs

lemma mem_squarefulPoints {F : BinaryCubic} {B : ℝ} {p : ℤ × ℤ} :
    p ∈ squarefulPoints F B ↔
      IsCanonical p ∧ (height p : ℝ) ≤ B ∧ F.eval p ≠ 0 ∧ Campana.Full 2 (F.eval p).natAbs := by
  rw [squarefulPoints, mem_filter, and_iff_right_of_imp]
  exact fun h => mem_heightBox_of_le h.2.1

/-- Primitive integer pairs of height at most `B` with strictly positive squareful `F(x, y)`. -/
def positiveSquareful (F : BinaryCubic) (B : ℝ) : Finset (ℤ × ℤ) :=
  (heightBox B).filter fun p =>
    IsCoprime p.1 p.2 ∧ (height p : ℝ) ≤ B ∧ 0 < F.eval p ∧ Campana.Full 2 (F.eval p).natAbs

lemma mem_positiveSquareful {F : BinaryCubic} {B : ℝ} {p : ℤ × ℤ} :
    p ∈ positiveSquareful F B ↔
      IsCoprime p.1 p.2 ∧ (height p : ℝ) ≤ B ∧ 0 < F.eval p ∧ Campana.Full 2 (F.eval p).natAbs := by
  rw [positiveSquareful, mem_filter, and_iff_right_of_imp]
  exact fun h => mem_heightBox_of_le h.2.1

private lemma isCoprime_neg_pair {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) :
    IsCoprime (-p.1) (-p.2) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨-u, -v, by linear_combination huv⟩

/-- Exact antipodal bijection `#(squarefulPoints F B) = #(positiveSquareful F B)`. -/
theorem card_squarefulPoints_eq_positive (F : BinaryCubic) (B : ℝ) :
    #(squarefulPoints F B) = #(positiveSquareful F B) := by
  apply card_bij (fun p _ => if 0 < F.eval p then p else (-p.1, -p.2))
  · intro p hp
    obtain ⟨hcan, hB, hne, hfull⟩ := mem_squarefulPoints.mp hp
    rw [mem_positiveSquareful]
    split_ifs with hpos
    · exact ⟨hcan.1, hB, hpos, hfull⟩
    · have hneg : 0 < F.eval (-p.1, -p.2) := by rw [F.eval_neg]; omega
      have habs : (F.eval (-p.1, -p.2)).natAbs = (F.eval p).natAbs := by
        rw [F.eval_neg, Int.natAbs_neg]
      exact ⟨isCoprime_neg_pair hcan.1, by rwa [height_neg], hneg, habs ▸ hfull⟩
  · intro p hp q hq heq
    obtain ⟨hcanp, _, hnep, _⟩ := mem_squarefulPoints.mp hp
    obtain ⟨hcanq, _, hneq, _⟩ := mem_squarefulPoints.mp hq
    split_ifs at heq with h1 h2 h2
    · exact heq
    · exfalso
      have he1 : p.1 = -q.1 := congrArg Prod.fst heq
      have he2 : p.2 = -q.2 := congrArg Prod.snd heq
      rcases hcanp.2 with hp2 | ⟨hp0, hp1⟩ <;> rcases hcanq.2 with hq2 | ⟨hq0, hq1⟩ <;> omega
    · exfalso
      have he1 : -p.1 = q.1 := congrArg Prod.fst heq
      have he2 : -p.2 = q.2 := congrArg Prod.snd heq
      rcases hcanp.2 with hp2 | ⟨hp0, hp1⟩ <;> rcases hcanq.2 with hq2 | ⟨hq0, hq1⟩ <;> omega
    · ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;> omega
  · intro q hq
    obtain ⟨hcop, hB, hpos, hfull⟩ := mem_positiveSquareful.mp hq
    by_cases hdir : 0 < q.2 ∨ (q.2 = 0 ∧ 0 < q.1)
    · have hcan : IsCanonical q := by
        refine ⟨hcop, ?_⟩
        rcases hdir with h2 | ⟨h0, h1⟩
        · exact Or.inl h2
        · refine Or.inr ⟨h0, ?_⟩
          have hu : IsUnit q.1 := isCoprime_zero_right.mp (h0 ▸ hcop)
          rcases Int.isUnit_iff.mp hu with hq1 | hq1 <;> omega
      refine ⟨q, mem_squarefulPoints.mpr ⟨hcan, hB, hpos.ne', hfull⟩, ?_⟩
      simp [hpos]
    · refine ⟨(-q.1, -q.2), ?_, ?_⟩
      · have hcan : IsCanonical (-q.1, -q.2) := by
          refine ⟨isCoprime_neg_pair hcop, ?_⟩
          rcases lt_trichotomy q.2 0 with hlt | h0 | hgt
          · exact Or.inl (by omega)
          · refine Or.inr ⟨by omega, ?_⟩
            have hu : IsUnit q.1 := isCoprime_zero_right.mp (h0 ▸ hcop)
            rcases Int.isUnit_iff.mp hu with hq1 | hq1 <;> omega
          · exact (hdir (Or.inl hgt)).elim
        have habs : (F.eval (-q.1, -q.2)).natAbs = (F.eval q).natAbs := by
          rw [F.eval_neg, Int.natAbs_neg]
        exact mem_squarefulPoints.mpr
          ⟨hcan, by rwa [height_neg], by rw [F.eval_neg]; omega, habs ▸ hfull⟩
      · have hnot : ¬ (0 < F.eval (-q.1, -q.2)) := by rw [F.eval_neg]; omega
        simp [hnot]

/-! ## Canonical squarefree-cube residual base `n = d³ u²` -/

/-- Unique squarefree positive integer `d` whose cube equals `Campana.coeff 2 n`. -/
def resRoot (n : ℕ) : ℕ :=
  ∏ p ∈ (Campana.coeff 2 n).primeFactors, p

lemma resRoot_pos (n : ℕ) : 0 < resRoot n := by
  unfold resRoot
  exact prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma resRoot_squarefree (n : ℕ) : Squarefree (resRoot n) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hmem : p ∈ (Campana.coeff 2 n).primeFactors := by
    unfold resRoot at hdvd
    obtain ⟨q, hq, hpdvd⟩ := hp.prime.exists_mem_finset_dvd ((dvd_mul_left p p).trans hdvd)
    have hqp := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp hpdvd
    rcases hqp with h1 | rfl
    · exact (hp.ne_one h1).elim
    · exact hq
  unfold resRoot at hdvd
  rw [← Finset.mul_prod_erase _ _ hmem] at hdvd
  have hd2 : p ∣ ∏ x ∈ (Campana.coeff 2 n).primeFactors.erase p, x := by
    have hmul : p * p ∣ p * ∏ x ∈ (Campana.coeff 2 n).primeFactors.erase p, x := hdvd
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hmul
  obtain ⟨q, hq, hpdvd⟩ := hp.prime.exists_mem_finset_dvd hd2
  have hne : q ≠ p := (mem_erase.mp hq).1
  have hqp := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2)).mp hpdvd
  exact hne (hqp.resolve_left hp.ne_one).symm

lemma resRoot_cube (n : ℕ) : resRoot n ^ 3 = Campana.coeff 2 n := by
  have h1 : (resRoot n ^ 3) ≠ 0 := (pow_pos (resRoot_pos n) 3).ne'
  have h2 : Campana.coeff 2 n ≠ 0 := (Campana.coeff_pos 2 n).ne'
  apply Nat.eq_of_factorization_eq h1 h2
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hr := Campana.coeff_residual 2 n p
  by_cases hp : p ∈ (Campana.coeff 2 n).primeFactors
  · have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ Campana.coeff 2 n := Nat.dvd_of_mem_primeFactors hp
    have hge1 : 1 ≤ (Campana.coeff 2 n).factorization p :=
      (hpr.dvd_iff_one_le_factorization h2).mp hdvd
    have hval3 : (Campana.coeff 2 n).factorization p = 3 := by omega
    have hrf : (resRoot n).factorization p = 1 := by
      unfold resRoot
      rw [← Finset.mul_prod_erase _ _ hp,
        Nat.factorization_mul hpr.ne_zero
          (prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2).pos).ne',
        Finsupp.add_apply, hpr.factorization_self]
      suffices hz : (∏ x ∈ (Campana.coeff 2 n).primeFactors.erase p, x).factorization p = 0 by
        omega
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      obtain ⟨q, hq, hpd⟩ := hpr.prime.exists_mem_finset_dvd hd
      exact (mem_erase.mp hq).1
        (((Nat.dvd_prime (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2)).mp hpd).resolve_left
          hpr.ne_one).symm
    rw [hrf, hval3]
  · have h0 : (Campana.coeff 2 n).factorization p = 0 := by
      by_cases hpr : p.Prime
      · by_contra hne
        exact hp (Nat.mem_primeFactors.mpr
          ⟨hpr, (hpr.dvd_iff_one_le_factorization h2).mpr (by omega), h2⟩)
      · exact Nat.factorization_eq_zero_of_not_prime _ hpr
    have hrf : (resRoot n).factorization p = 0 := by
      by_cases hpr : p.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        unfold resRoot at hd
        obtain ⟨q, hq, hpd⟩ := hpr.prime.exists_mem_finset_dvd hd
        have heq := ((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp hpd).resolve_left
          hpr.ne_one
        exact hp (heq ▸ hq)
      · exact Nat.factorization_eq_zero_of_not_prime _ hpr
    rw [hrf, h0]

lemma decompose_squareful {n : ℕ} (hn : 0 < n) (h : Campana.Full 2 n) :
    resRoot n ^ 3 * Campana.root 2 n ^ 2 = n := by
  rw [resRoot_cube]
  exact Campana.decompose (by decide) hn h

lemma radical_saving_resRoot {n : ℕ} (hn : 0 < n) (h : Campana.Full 2 n) :
    resRoot n ^ 3 * ABC.radical n ^ 6 ≤ n ^ 3 := by
  rw [resRoot_cube]
  exact Campana.radical_saving (k := 2) (by decide) hn h

/-- Fixed-residual stratum of `positiveSquareful F B` with squarefree cubic base `d`. -/
def stratum (F : BinaryCubic) (B : ℝ) (d : ℕ) : Finset (ℤ × ℤ) :=
  (positiveSquareful F B).filter fun p => resRoot (F.eval p).natAbs = d

end BinaryCubicCampana
