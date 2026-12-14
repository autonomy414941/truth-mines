import TruthMines.FrobergIntegralFlags.Plans

/-!
# Integral Macaulay minors and a simultaneous principal open

The finite certificate interface is `IntegralTests`. Each test asserts that
the minors of a specified size generate the unit ideal over the integers.
One minor need not work in every characteristic. Lifting a Bézout combination
instead gives a *single* polynomial taking value 1 at the supplied integer
flag. Its nonvanishing suffices for all tests over any field.
-/

namespace TruthMines.FrobergIntegralFlags

open TruthMines.Core.ArtinianMinorEngine MvPolynomial Module

noncomputable section

variable {n d : ℕ} {R : Type*} [CommRing R] {K : Type*} [Field K]

/-- Variables are indexed by generator number and degree-`d` monomial.
Every polynomial in these variables uses just finitely many of them. -/
abbrev Vars (n d : ℕ) := ℕ × ↥(exps n d)

/-- Coefficient coordinates on the space of sequences of degree-`d` forms. -/
def forms (c : Vars n d → R) (i : ℕ) : MvPolynomial (Fin n) R :=
  ∑ v ∈ (exps n d).attach, monomial v.1 (c (i, v))

theorem forms_homogeneous (c : Vars n d → R) (i : ℕ) : (forms c i).IsHomogeneous d :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun v _ =>
    isHomogeneous_monomial _ ((mem_exps v.1).mp v.2)

abbrev Rows (n : ℕ) (t : Test) := ↥(exps n t.j)
abbrev Cols (n d : ℕ) (t : Test) := Fin t.r × ↥(exps n (t.j - d))

/-- The full degree-`j` Macaulay matrix for the first `r` forms. -/
def matrix (c : Vars n d → R) (t : Test) : Matrix (Rows n t) (Cols n d t) R :=
  Matrix.of fun w col => ∑ v ∈ (exps n d).attach,
    if col.2.1 + v.1 = w.1 then c (col.1.val, v) else 0

def size (n : ℕ) (t : Test) := dim n t.j - t.bound

abbrev Choice (n d : ℕ) (t : Test) :=
  (Fin (size n t) → Rows n t) × (Fin (size n t) → Cols n d t)

def minor (c : Vars n d → R) (t : Test) (a : Choice n d t) : R :=
  ((matrix c t).submatrix a.1 a.2).det

/-- This predicate only involves a finite list of integer matrices. -/
def IntegralTests (w : Vars n d → ℤ) (T : List Test) : Prop :=
  ∀ t ∈ T, d ≤ t.j ∧ (1 : ℤ) ∈ Ideal.span (Set.range (minor w t))

private theorem specialize_minor {S : Type*} [CommRing S] (f : R →+* S)
    (c : Vars n d → R) (t : Test) (a : Choice n d t) :
    f (minor c t a) = minor (f ∘ c) t a := by
  unfold minor
  rw [RingHom.map_det]
  congr 1
  ext i k
  simp [matrix, map_sum, apply_ite f]

private theorem pass_of_minor (hn : 0 < n) (c : Vars n d → K) (t : Test)
    (hj : d ≤ t.j) (a : Choice n d t) (ha : minor c t a ≠ 0) :
    hilbert (takeForms (forms c) t.r) t.j ≤ t.bound := by
  let F := takeForms (forms c) t.r
  have hF : ∀ i, (F i).IsHomogeneous d := fun i => forms_homogeneous c i.val
  have hdim : finrank K (part F t.j) =
      finrank K (Submodule.span K (Set.range fun col w => matrix c t w col)) := by
    refine finrank_eq_span_of_macaulayMap hj F hF (exps n) mem_exps
      _ (macaulayMap F hF t.j hj) (part_eq_range_macaulayMap F hF t.j hj)
      (mem_part F t.j) (fun _ => rfl) (matrix c t) ?_
    intro w col
    simp only [matrix, Matrix.of_apply, F, takeForms, forms, Finset.mul_sum,
      MvPolynomial.coeff_sum, monomial_mul_monomial, one_mul, coeff_monomial]
  have h := le_span_finrank_of_submatrix_det_ne_zero (matrix c t) a.1 a.2 ha
  rw [← hdim] at h
  have hr := hilbert_add_finrank hn F t.j
  change hilbert F t.j ≤ t.bound
  unfold size at h
  omega

/-- One Bézout combination of the universal minors for a single test. -/
private theorem open_test (hn : 0 < n) (w : Vars n d → ℤ) (t : Test)
    (hj : d ≤ t.j) (h : (1 : ℤ) ∈ Ideal.span (Set.range (minor w t))) :
    ∃ Δ : MvPolynomial (Vars n d) ℤ, eval w Δ = 1 ∧
      ∀ (L : Type*) [Field L] (c : Vars n d → L),
        eval₂Hom (Int.castRingHom L) c Δ ≠ 0 →
          hilbert (takeForms (forms c) t.r) t.j ≤ t.bound := by
  classical
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  let Δ : MvPolynomial (Vars n d) ℤ := ∑ a, C (b a) * minor X t a
  refine ⟨Δ, ?_, ?_⟩
  · unfold Δ
    rw [map_sum]
    simpa only [map_mul, eval_C, specialize_minor, Function.comp_def, eval_X] using hb
  · intro L _ c hc
    by_contra hbad
    apply hc
    unfold Δ
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hzero : minor c t a = 0 := by
      by_contra hne
      exact hbad (pass_of_minor hn c t hj a hne)
    simp only [map_mul, specialize_minor, Function.comp_def, eval₂Hom_X', hzero, mul_zero]
universe u

private theorem open_tests (hn : 0 < n) {w : Vars n d → ℤ} {T : List Test}
    (h : IntegralTests w T) :
    ∃ Δ : MvPolynomial (Vars n d) ℤ, eval w Δ = 1 ∧
      ∀ (L : Type u) [Field L] (c : Vars n d → L),
        eval₂Hom (Int.castRingHom L) c Δ ≠ 0 → Passes (forms c) T := by
  induction T with
  | nil => exact ⟨1, map_one _, fun _ _ _ _ _ ht => False.elim (List.not_mem_nil ht)⟩
  | cons t T ih =>
    obtain ⟨hj, hmin⟩ := h t List.mem_cons_self
    obtain ⟨A, hA, ha⟩ := open_test.{u} hn w t hj hmin
    obtain ⟨B, hB, hb⟩ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    refine ⟨A * B, by rw [map_mul, hA, hB, one_mul], ?_⟩
    intro L _ c hc s hs
    rw [map_mul, mul_ne_zero_iff] at hc
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ha L c hc.1
    · exact hb L c hc.2 s hs

/-- A common principal open over ℤ containing the specified integer flag.
The same nonvanishing condition controls every prefix and every degree. -/
def Universal (w : Vars n d → ℤ) : Prop :=
  ∃ Δ : MvPolynomial (Vars n d) ℤ, eval w Δ = 1 ∧
    ∀ (L : Type u) [Field L] (c : Vars n d → L),
      eval₂Hom (Int.castRingHom L) c Δ ≠ 0 →
      ∀ r j, hilbert (takeForms (forms c) r) j = frobergPredictedHilbert n d r j

/-- The reduction from arbitrary fields, degrees and generator counts to
a finite list of unit-ideal checks over ℤ. -/
theorem universal_of_tests (hn : 0 < n) (hd : 0 < d) {T : List Test}
    (hp : Plan n d T) {w : Vars n d → ℤ} (h : IntegralTests w T) : Universal.{u} w := by
  obtain ⟨Δ, he, hc⟩ := open_tests.{u} hn h
  exact ⟨Δ, he, fun L _ c hne =>
    all_prefixes hn hd hp (forms_homogeneous c) (hc L c hne)⟩

theorem Universal.specialize {w : Vars n d → ℤ} (h : Universal.{u} w)
    (L : Type u) [Field L] (r j : ℕ) :
    hilbert (takeForms (forms (Int.castRingHom L ∘ w)) r) j =
      frobergPredictedHilbert n d r j := by
  obtain ⟨Δ, he, hc⟩ := h
  refine hc L _ ?_ r j
  change eval₂ _ _ _ ≠ 0
  rw [← eval₂_comp, he, map_one]
  exact one_ne_zero

/-- Coefficient space of exactly `r` forms. -/
abbrev PrefixVars (n d r : ℕ) := Fin r × ↥(exps n d)

variable {r : ℕ}

def tuple (c : PrefixVars n d r → R) (i : Fin r) : MvPolynomial (Fin n) R :=
  ∑ v ∈ (exps n d).attach, monomial v.1 (c (i, v))

private def extend (w : Vars n d → ℤ) (c : PrefixVars n d r → R) : Vars n d → R :=
  fun x => if h : x.1 < r then c (⟨x.1, h⟩, x.2) else (w x : R)

/-- For each fixed length we can take a polynomial in just the coefficients
of that prefix, by fixing the later coefficients at the integer flag. -/
theorem Universal.finite_open {w : Vars n d → ℤ} (h : Universal.{u} w) (r : ℕ) :
    ∃ Δ : MvPolynomial (PrefixVars n d r) ℤ,
      eval (fun x => w (x.1.val, x.2)) Δ = 1 ∧
      ∀ (L : Type u) [Field L] (c : PrefixVars n d r → L),
        eval₂Hom (Int.castRingHom L) c Δ ≠ 0 →
        ∀ j, hilbert (tuple c) j = frobergPredictedHilbert n d r j := by
  obtain ⟨A, hA, ha⟩ := h
  let f : MvPolynomial (Vars n d) ℤ →+* MvPolynomial (PrefixVars n d r) ℤ :=
    eval₂Hom C (extend w X)
  refine ⟨f A, ?_, ?_⟩
  · have he : (eval fun x : PrefixVars n d r => w (x.1.val, x.2)).comp f = eval w := by
      ext x <;> simp [f, extend, apply_dite]
    exact (DFunLike.congr_fun he A).trans hA
  · intro L _ c hc j
    have he : (eval₂Hom (Int.castRingHom L) c).comp f =
        eval₂Hom (Int.castRingHom L) (extend w c) := by
      ext x
      · simp [f]
      · by_cases hx : x.1 < r <;> simp [f, extend, hx]
        exact map_intCast (eval₂Hom (Int.castRingHom L) c) (w x)
    have eq : tuple c = takeForms (forms (extend w c)) r := by
      funext i
      simp [tuple, takeForms, forms, extend, i.isLt]
    rw [eq]
    apply ha L _ _ r j
    rw [← he]
    exact hc

end
end TruthMines.FrobergIntegralFlags
