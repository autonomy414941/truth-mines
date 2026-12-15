module

public import TruthMines.EFunctions.RationalSpan
public import Mathlib.Algebra.Algebra.Operations

/-!
# Rational Taylor E-functions and finite differential systems

We use the strict size and denominator conditions. The scalar differential
equation can have arbitrary polynomial coefficients, with no restriction
on its singularities. Evaluation is at 1.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Module Finset PowerSeries

/-- A nontrivial homogeneous linear differential equation over ℚ[z]. -/
def Holonomic (f : Series) : Prop :=
  ∃ (n : ℕ) (p : Poly) (q : Fin n → Poly), p ≠ 0 ∧
    p • derivative^[n] f = ∑ i, q i • derivative^[i.val] f

/-- A strict E-function with rational Taylor coefficients. -/
def IsEFunction (f : Series) : Prop := Arithmetic f ∧ Holonomic f

/-- A finite polynomial module of arithmetic series whose rational span
is stable under differentiation. -/
structure Family where
  space : Submodule Poly Series
  finite : Module.Finite Poly space
  arithmetic : ∀ {y}, y ∈ space → Arithmetic y
  diff : ∀ {y}, y ∈ space → derivative y ∈ rationalSpan space

attribute [instance] Family.finite

lemma iter_deriv_arithmetic {x : Series} (hx : Arithmetic x) (n : ℕ) :
    Arithmetic (derivative^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.deriv

variable {W : Submodule Poly Series} {v : Series}

lemma family_span {s : Set Series} (hs : s.Finite) (ha : ∀ x ∈ s, Arithmetic x)
    (hd : ∀ x ∈ s, derivative x ∈ rationalSpan (Submodule.span Poly s)) :
    ∃ V : Family, V.space = Submodule.span Poly s := by
  refine ⟨⟨_,Module.Finite.span_of_finite Poly hs,?_,?_⟩,rfl⟩
  · intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact ha x hx
    | zero => exact arithmetic_zero
    | add x y _ _ ih ih' => exact ih.add ih'
    | smul p x _ ih => exact ih.smul p
  · intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hd x hx
    | zero => simp
    | add x y _ _ ih ih' => rw [map_add]; exact Submodule.add_mem _ ih ih'
    | smul p x hx ih =>
      rw [deriv_smul]
      exact Submodule.add_mem _ (le_rationalSpan (Submodule.smul_mem _ _ hx))
        (Submodule.smul_mem _ _ ih)

lemma IsEFunction.family (h : IsEFunction v) : ∃ V : Family, v ∈ V.space := by
  obtain ⟨ha,n,p,q,hp,he⟩ := h
  let f (i : Fin n) := derivative^[i.val] v
  have hd : ∀ x ∈ Set.range f, derivative x ∈ rationalSpan (Submodule.span Poly (Set.range f)) := by
    rintro _ ⟨i,rfl⟩
    unfold f
    rw [← Function.iterate_succ_apply' (derivative (R := ℚ))]
    by_cases h : i.val.succ = n
    · rw [h]; exact ⟨p,hp,(Submodule.mem_span_range_iff_exists_fun Poly).mpr ⟨q,he.symm⟩⟩
    · exact le_rationalSpan (Submodule.subset_span (Set.mem_range_self (f := f) ⟨i.val+1,by omega⟩))
  obtain ⟨V,hV⟩ := family_span (Set.finite_range f) (by
    rintro _ ⟨i,rfl⟩
    exact iter_deriv_arithmetic ha _) hd
  refine ⟨V,?_⟩
  rw [hV]
  by_cases hn : n = 0
  · subst n
    have hz : p • v = 0 := by simpa using he
    rw [(smul_eq_zero.mp hz).resolve_left hp]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span (Set.mem_range_self (f := f) ⟨0,by omega⟩)

namespace Family

variable (U V : Family)

lemma stable {x : Series} (hx : x ∈ rationalSpan V.space) :
    derivative x ∈ rationalSpan V.space :=
  diff_rationalSpan (fun _ => V.diff) hx

def polynomials : Family where
  space := 1
  finite := by rw [Submodule.one_eq_span]; infer_instance
  arithmetic := by
    intro x hx
    obtain ⟨p,rfl⟩ := Submodule.mem_one.mp hx
    exact arithmetic_poly p
  diff := by
    intro x hx
    obtain ⟨p,rfl⟩ := Submodule.mem_one.mp hx
    change derivative (p : Series) ∈ _
    rw [derivative_coe]
    exact le_rationalSpan (Submodule.mem_one.mpr ⟨_,rfl⟩)

def join : Family where
  space := U.space ⊔ V.space
  finite := inferInstance
  arithmetic := by
    intro x hx
    obtain ⟨_,hy,_,hz,rfl⟩ := Submodule.mem_sup.mp hx
    exact (U.arithmetic hy).add (V.arithmetic hz)
  diff := by
    intro x hx
    obtain ⟨_,hy,_,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem _ (rationalSpan_mono le_sup_left (U.diff hy))
      (rationalSpan_mono le_sup_right (V.diff hz))

def product : Family where
  space := U.space * V.space
  finite := by
    obtain ⟨s,hs,hs'⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp U.finite)
    obtain ⟨t,ht,ht'⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp V.finite)
    rw [← hs',← ht',Submodule.span_mul_span]
    exact Module.Finite.span_of_finite _ (hs.mul ht)
  arithmetic := by
    intro x hx
    exact Submodule.mul_induction_on hx (fun _ hy _ hz => (U.arithmetic hy).mul (V.arithmetic hz))
      (fun _ _ => Arithmetic.add)
  diff := by
    intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm z]
      obtain ⟨p,hp,hp'⟩ := U.diff hy
      obtain ⟨q,hq,hq'⟩ := V.diff hz
      exact Submodule.add_mem _ ⟨q,hq,by rw [← mul_smul_comm]; exact Submodule.mul_mem_mul hy hq'⟩
        ⟨p,hp,by rw [← smul_mul_assoc]; exact Submodule.mul_mem_mul hp' hz⟩
    · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy

end Family
end TruthMines.EFunctions
