module

public import Mathlib.Algebra.Polynomial.Laurent
public import TruthMines.Core.NumberTheory.PadicHodge.RegularRing
public import TruthMines.Core.NumberTheory.PadicHodge.TateInvariants

/-!
# The ring `B_HT`

`B_HT = ℂ_p[t, t⁻¹]` is the ring of Laurent polynomials over `ℂ_p` with the semilinear action of
the absolute Galois group of `ℚ_p` for which `g t = χ(g) t`, where `χ` is the cyclotomic
character. Its component of degree `n` is the Tate twist `ℂ_p(n)`.

Let `K` be a finite extension of `ℚ_p` in `ℚ̄_p` and `G_K = Gal(ℚ̄_p/K)`. By the theorems of Tate
and Ax–Sen–Tate, `ℂ_p(n)` has no nonzero invariants under `G_K` for `n ≠ 0`, and those of `ℂ_p`
are the elements of `K`. This gives the two results of this file:

* `BHodgeTate.forall_smul_eq_iff`: the elements of `B_HT` fixed by `G_K` are those of `K`.
* `BHodgeTate.isRegularRing`: `B_HT` is a `(ℚ_p, G_K)`-regular ring.

## References

* J. Tate, *p-divisible groups*, Proc. Conf. Local Fields (Driebergen, 1966), 158–183.
* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184,
  3.5 and 3.6.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open TruthMines.Core.NumberTheory.Arith.Local AddMonoidAlgebra
open scoped TruthMines.Core.NumberTheory.Arith.Local

variable (p : ℕ) [Fact p.Prime]

variable {p} in
/-- The cyclotomic character with values in `ℂ_p`. -/
noncomputable def cycCp (g : GQp p) : ℂ_[p] := algebraMap ℚ_[p] ℂ_[p] (cyc p g : ℤ_[p])

variable {p} in
theorem cycCp_ne_zero (g : GQp p) : cycCp g ≠ 0 := by
  refine (map_ne_zero _).2 ?_
  rw [← norm_ne_zero_iff, ← PadicInt.norm_def, PadicInt.norm_units]
  exact one_ne_zero

variable {p} in
/-- The action of `g` on Laurent polynomials over `ℂ_p`: it maps `∑ a_n t^n` to
`∑ g(a_n) χ(g)^n t^n`. -/
noncomputable def laurentGalois (g : GQp p) :
    LaurentPolynomial ℂ_[p] →+* LaurentPolynomial ℂ_[p] :=
  AddMonoidAlgebra.liftNCRingHom
    (LaurentPolynomial.C.comp (MulSemiringAction.toRingHom (GQp p) ℂ_[p] g))
    { toFun n := AddMonoidAlgebra.single n.toAdd (cycCp g ^ n.toAdd)
      map_one' := by rw [toAdd_one, zpow_zero]; rfl
      map_mul' m n := by
        rw [AddMonoidAlgebra.single_mul_single, toAdd_mul, zpow_add₀ (cycCp_ne_zero g)] }
    fun _ _ ↦ Commute.all _ _

variable {p} in
theorem coeff_laurentGalois (g : GQp p) (x : LaurentPolynomial ℂ_[p]) (n : ℤ) :
    (laurentGalois g x).coeff n = cycCp g ^ n * g • x.coeff n := by
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy => rw [map_add, coeff_add, Finsupp.add_apply, hx, hy, coeff_add,
      Finsupp.add_apply, smul_add, mul_add]
  | C_mul_T m a =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, laurentGalois, liftNCRingHom_single]
    have h1 : (LaurentPolynomial.C (g • a) : LaurentPolynomial ℂ_[p]) * single m (cycCp g ^ m) =
        single m (g • a * cycCp g ^ m) := by
      rw [← LaurentPolynomial.single_eq_C, single_mul_single, zero_add]
    refine (congrArg (fun y : LaurentPolynomial ℂ_[p] ↦ y.coeff n) h1).trans ?_
    rw [coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [← h, mul_comm]
    · rw [smul_zero, mul_zero]

variable {p} in
theorem laurentGalois_one (x : LaurentPolynomial ℂ_[p]) : laurentGalois (1 : GQp p) x = x :=
  LaurentPolynomial.ext fun n ↦ by simp [coeff_laurentGalois, cycCp]

variable {p} in
theorem laurentGalois_mul (g h : GQp p) (x : LaurentPolynomial ℂ_[p]) :
    laurentGalois (g * h) x = laurentGalois g (laurentGalois h x) :=
  LaurentPolynomial.ext fun n ↦ by
    have h1 : cycCp (g * h) = cycCp g * cycCp h := by simp [cycCp]
    have h2 : g • cycCp h ^ n = cycCp h ^ n := by
      rw [cycCp, ← map_zpow₀, smul_algebraMap_padic]
    rw [coeff_laurentGalois, coeff_laurentGalois, coeff_laurentGalois, h1, mul_smul, smul_mul', h2,
      mul_zpow, mul_assoc]

/-- The ring `B_HT = ℂ_p[t, t⁻¹]`. It is a type synonym of the ring of Laurent polynomials, so
that it can carry the action of the Galois group with `g t = χ(g) t`. -/
def BHodgeTate : Type := LaurentPolynomial ℂ_[p]

noncomputable instance commRingBHodgeTate : CommRing (BHodgeTate p) :=
  inferInstanceAs (CommRing (LaurentPolynomial ℂ_[p]))

instance isDomain_bHodgeTate : IsDomain (BHodgeTate p) :=
  inferInstanceAs (IsDomain (LaurentPolynomial ℂ_[p]))

noncomputable instance algebraBHodgeTate {R : Type*} [CommSemiring R] [Algebra R ℂ_[p]] :
    Algebra R (BHodgeTate p) :=
  inferInstanceAs (Algebra R (LaurentPolynomial ℂ_[p]))

variable {p}

namespace BHodgeTate

/-- The coefficient of `t^n`. -/
noncomputable def coeff (x : BHodgeTate p) (n : ℤ) : ℂ_[p] := AddMonoidAlgebra.coeff x n

/-- The element `a t^n`. -/
noncomputable def monomial (n : ℤ) (a : ℂ_[p]) : BHodgeTate p := AddMonoidAlgebra.single n a

@[ext]
theorem ext {x y : BHodgeTate p} (h : ∀ n, x.coeff n = y.coeff n) : x = y :=
  LaurentPolynomial.ext h

@[simp] theorem coeff_zero (n : ℤ) : (0 : BHodgeTate p).coeff n = 0 := rfl

@[simp] theorem coeff_sub (x y : BHodgeTate p) (n : ℤ) :
    (x - y).coeff n = x.coeff n - y.coeff n := rfl

theorem coeff_smul {R : Type*} [CommSemiring R] [Algebra R ℂ_[p]] (a : R) (x : BHodgeTate p)
    (n : ℤ) : (a • x).coeff n = a • x.coeff n := rfl

instance isScalarTower {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Algebra R ℂ_[p]] [Algebra S ℂ_[p]] [IsScalarTower R S ℂ_[p]] :
    IsScalarTower R S (BHodgeTate p) :=
  ⟨fun r s x ↦ ext fun n ↦ smul_assoc r s (x.coeff n)⟩

@[simp] theorem coeff_monomial (m n : ℤ) (a : ℂ_[p]) :
    (monomial m a).coeff n = if m = n then a else 0 := by
  change Finsupp.single m a n = _
  rw [Finsupp.single_apply]

theorem isUnit_monomial (n : ℤ) {a : ℂ_[p]} (ha : a ≠ 0) : IsUnit (monomial n a) := by
  refine IsUnit.of_mul_eq_one (monomial (-n) a⁻¹) ?_
  change (single n a * single (-n) a⁻¹ : LaurentPolynomial ℂ_[p]) = 1
  rw [single_mul_single, add_neg_cancel, mul_inv_cancel₀ ha]
  rfl

/-- A nonzero element of `B_HT` has a nonzero coefficient of least degree. -/
theorem exists_order {x : BHodgeTate p} (hx : x ≠ 0) :
    ∃ m, x.coeff m ≠ 0 ∧ ∀ n < m, x.coeff n = 0 := by
  have h : (AddMonoidAlgebra.coeff x).support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun h ↦ hx (LaurentPolynomial.ext fun n ↦ by rw [h]; rfl)
  refine ⟨_, Finsupp.mem_support_iff.1 (Finset.min'_mem _ h), fun n hn ↦ ?_⟩
  by_contra h1
  exact (Finset.min'_le _ n (Finsupp.mem_support_iff.2 h1)).not_gt hn

/-- If `x` has no terms of degree less than `m`, and `y` none of degree less than `n`, then the
coefficient of `t^(m + n)` in `x y` is the product of those of `t^m` in `x` and `t^n` in `y`. -/
theorem coeff_mul_of_forall_lt {x y : BHodgeTate p} {m n : ℤ} (hx : ∀ k < m, x.coeff k = 0)
    (hy : ∀ k < n, y.coeff k = 0) : (x * y).coeff (m + n) = x.coeff m * y.coeff n := by
  refine AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd fun a b ha hb hab ↦ ?_
  have h1 : m ≤ a := not_lt.1 fun h ↦ Finsupp.mem_support_iff.1 ha (hx a h)
  have h2 : n ≤ b := not_lt.1 fun h ↦ Finsupp.mem_support_iff.1 hb (hy b h)
  lia

/-- The Galois group acts on `B_HT` by `g (∑ a_n t^n) = ∑ g(a_n) χ(g)^n t^n`. -/
noncomputable instance mulSemiringAction : MulSemiringAction (GQp p) (BHodgeTate p) where
  smul g := laurentGalois g
  one_smul := laurentGalois_one
  mul_smul := laurentGalois_mul
  smul_zero g := map_zero (laurentGalois g)
  smul_add g := map_add (laurentGalois g)
  smul_one g := map_one (laurentGalois g)
  smul_mul g := map_mul (laurentGalois g)

theorem coeff_galois_smul (g : GQp p) (x : BHodgeTate p) (n : ℤ) :
    (g • x).coeff n = cycCp g ^ n * g • x.coeff n :=
  coeff_laurentGalois g x n

instance smulCommClass : SMulCommClass (GQp p) ℚ_[p] (BHodgeTate p) where
  smul_comm g a x := ext fun n ↦ by
    rw [coeff_galois_smul, coeff_smul, coeff_smul, coeff_galois_smul, Algebra.smul_def,
      Algebra.smul_def, smul_mul', smul_algebraMap_padic, mul_left_comm]

variable (K : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] K]

/-- **Invariants of `B_HT`** (Tate). For `K` finite over `ℚ_p`, the elements of `B_HT` fixed by
`Gal(ℚ̄_p/K)` are those of `K`. -/
theorem forall_smul_eq_iff {x : BHodgeTate p} :
    (∀ g ∈ K.fixingSubgroup, g • x = x) ↔ ∃ a : K, algebraMap K (BHodgeTate p) a = x := by
  have halg (a : K) : algebraMap K (BHodgeTate p) a = monomial 0 (algebraMap K ℂ_[p] a) := rfl
  constructor
  · intro hx
    have h (g : GQp p) (hg : g ∈ K.fixingSubgroup) (n : ℤ) :
        cycCp g ^ n * g • x.coeff n = x.coeff n := by
      rw [← coeff_galois_smul, hx g hg]
    obtain ⟨a, ha⟩ := (mem_range_algebraMap_iff K (x := x.coeff 0)).2 fun g hg ↦ by
      simpa using h g hg 0
    refine ⟨a, ext fun n ↦ ?_⟩
    rw [halg, coeff_monomial]
    split_ifs with hn
    · rw [← hn, ← ha]
    · refine (eq_zero_of_forall_mem_fixingSubgroup_smul_eq K (n := -n) (by lia) fun g hg ↦ ?_).symm
      rw [map_zpow₀]
      change _ = cycCp g ^ (-n) * _
      conv_rhs => rw [← h g hg n]
      rw [← mul_assoc, ← zpow_add₀ (cycCp_ne_zero g), neg_add_cancel, zpow_zero, one_mul]
  · rintro ⟨a, rfl⟩ g hg
    refine ext fun n ↦ ?_
    rw [halg, coeff_galois_smul, coeff_monomial]
    split_ifs with hn
    · rw [← hn, zpow_zero, one_mul]
      exact (mem_range_algebraMap_iff K).1 ⟨a, rfl⟩ g hg
    · rw [smul_zero, mul_zero]

instance smulCommClass_fixingSubgroup : SMulCommClass K.fixingSubgroup K (BHodgeTate p) where
  smul_comm g a x := by
    have h : g • algebraMap K (BHodgeTate p) a = algebraMap K (BHodgeTate p) a :=
      (forall_smul_eq_iff K).2 ⟨a, rfl⟩ g g.2
    rw [Algebra.smul_def, smul_mul', h, ← Algebra.smul_def]

/-- `K` is the ring of invariants of `Gal(ℚ̄_p/K)` in `B_HT`. -/
instance isInvariant : Algebra.IsInvariant K (BHodgeTate p) K.fixingSubgroup where
  isInvariant _ hx := (forall_smul_eq_iff K).1 fun g hg ↦ hx ⟨g, hg⟩

/-- Let `a, b ∈ ℂ_p` be nonzero. If `a t^m / (b t^n)` is fixed by `Gal(ℚ̄_p/K)`, then `m = n` and
`a / b ∈ K`. The hypothesis is stated without denominators. -/
theorem eq_of_forall_mul_smul_eq {a b : ℂ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) {m n : ℤ}
    (h : ∀ g ∈ K.fixingSubgroup, (cycCp g ^ m * g • a) * b = a * (cycCp g ^ n * g • b)) :
    m = n ∧ a / b ∈ Set.range (algebraMap K ℂ_[p]) := by
  have key (g : GQp p) (hg : g ∈ K.fixingSubgroup) :
      g • (a / b) = algebraMap ℚ_[p] ℂ_[p] (((cyc p g : ℤ_[p]) : ℚ_[p]) ^ (n - m)) * (a / b) := by
    have hgb : g • b ≠ 0 := (smul_ne_zero_iff_ne g).2 hb
    rw [map_zpow₀, smul_div₀']
    change _ = cycCp g ^ (n - m) * (a / b)
    have h1 := cycCp_ne_zero g
    rw [zpow_sub₀ h1]
    have h2 := h g hg
    field_simp
    linear_combination h2
  have hmn : m = n := by
    by_contra hmn
    exact div_ne_zero ha hb
      (eq_zero_of_forall_mem_fixingSubgroup_smul_eq K (n := n - m) (by lia) key)
  refine ⟨hmn, (mem_range_algebraMap_iff K).2 fun g hg ↦ ?_⟩
  rw [key g hg, hmn, sub_self, zpow_zero, map_one, one_mul]

/-- `B_HT` is a `(ℚ_p, Gal(ℚ̄_p/K))`-regular ring. An element which generates a stable line over
`ℚ_p` has only one nonzero coefficient, so it is a unit. -/
instance isRegularRing : IsRegularRing ℚ_[p] K.fixingSubgroup (BHodgeTate p) where
  exists_fixed_mul_eq b c hc h := by
    obtain ⟨m, hcm, hcm'⟩ := exists_order hc
    have claim (y : BHodgeTate p) (hy : y ≠ 0)
        (hyc : ∀ g : K.fixingSubgroup, (g • y) * c = y * (g • c)) :
        y.coeff m ≠ 0 ∧ y.coeff m / c.coeff m ∈ Set.range (algebraMap K ℂ_[p]) := by
      obtain ⟨n, hyn, hyn'⟩ := exists_order hy
      obtain ⟨rfl, h2⟩ := eq_of_forall_mul_smul_eq K hyn hcm (m := n) (n := m) fun g hg ↦ by
        have h1 := congrArg (fun x ↦ coeff x (n + m)) (hyc ⟨g, hg⟩)
        change coeff ((g • y) * c) (n + m) = coeff (y * (g • c)) (n + m) at h1
        rwa [coeff_mul_of_forall_lt _ hcm', coeff_mul_of_forall_lt hyn', coeff_galois_smul,
          coeff_galois_smul] at h1
        · exact fun k hk ↦ by rw [coeff_galois_smul, hcm' k hk, smul_zero, mul_zero]
        · exact fun k hk ↦ by rw [coeff_galois_smul, hyn' k hk, smul_zero, mul_zero]
      exact ⟨hyn, h2⟩
    rcases eq_or_ne b 0 with rfl | hb
    · exact ⟨0, fun g ↦ smul_zero g, zero_mul c⟩
    obtain ⟨a, ha⟩ := (claim b hb h).2
    have hfix (g : K.fixingSubgroup) :
        g • algebraMap K (BHodgeTate p) a = algebraMap K (BHodgeTate p) a :=
      (forall_smul_eq_iff K).2 ⟨a, rfl⟩ g g.2
    refine ⟨algebraMap K (BHodgeTate p) a, hfix, ?_⟩
    by_contra hne
    refine (claim (b - algebraMap K (BHodgeTate p) a * c) (sub_ne_zero.2 (Ne.symm hne))
      fun g ↦ ?_).1 ?_
    · rw [smul_sub, smul_mul', hfix, sub_mul, sub_mul, h g]
      ring
    · have h1 : (algebraMap K (BHodgeTate p) a * c).coeff m = algebraMap K ℂ_[p] a * c.coeff m :=
        (congrArg (coeff · m) (Algebra.smul_def a c).symm).trans (Algebra.smul_def a (c.coeff m))
      rw [coeff_sub, h1, ha, div_mul_cancel₀ _ hcm, sub_self]
  isUnit_of_forall_smul_eq b hb h := by
    obtain ⟨m, hm, -⟩ := exists_order hb
    have key (n : ℤ) (hn : b.coeff n ≠ 0) : n = m :=
      (eq_of_forall_mul_smul_eq K hn hm fun g hg ↦ by
        obtain ⟨e, he⟩ := h ⟨g, hg⟩
        have h1 (k : ℤ) : cycCp g ^ k * g • b.coeff k = e • b.coeff k := by
          rw [← coeff_galois_smul, ← coeff_smul, ← he]
          rfl
        rw [h1, h1, smul_mul_assoc, mul_smul_comm]).1
    have hb' : b = monomial m (b.coeff m) := ext fun n ↦ by
      rw [coeff_monomial]
      split_ifs with hn
      · rw [hn]
      · by_contra h0
        exact hn (key n h0).symm
    rw [hb']
    exact isUnit_monomial m hm

end BHodgeTate

end TruthMines.Core.NumberTheory.PadicHodge
