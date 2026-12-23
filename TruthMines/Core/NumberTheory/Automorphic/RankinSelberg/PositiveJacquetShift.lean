module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.CompactCoinvariants

/-!
# Positive translation on the type of ordinary coinvariants

A compact fixed subspace gives a finite-dimensional invariant image in the
ordinary Jacquet quotient when the translating element is positive for the
chosen compact subgroup. This is the algebraic step used for uniform tail
recurrences of local Whittaker functions.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Representation Whittaker

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Ordinary Jacquet translation for an element acting by conjugation on
the unipotent subgroup. It uses Mathlib coinvariants without changing the
normalization of the representation. -/
def jacquetShift (ρ : Representation ℂ G V) (U : Subgroup G) (t : G)
    (ht : ∀ u : U, t * u.val * t⁻¹ ∈ U) :
    Module.End ℂ (Coinvariants (ρ.comp U.subtype)) :=
  Coinvariants.lift _ (Coinvariants.mk _ ∘ₗ ρ t) (fun u => LinearMap.ext fun x => by
    let c : U := ⟨t * u.val * t⁻¹, ht u⟩
    have htu : t * u.val = c.val * t := by simp [c, mul_assoc]
    let ρU := ρ.comp U.subtype
    change Coinvariants.mk ρU (ρ t (ρ u.val x)) = Coinvariants.mk ρU (ρ t x)
    rw [← Module.End.mul_apply, ← map_mul, htu, map_mul, Module.End.mul_apply]
    exact Coinvariants.mk_self_apply ρU c (ρ t x))

@[simp] theorem jacquetShift_mk (ρ : Representation ℂ G V) (U : Subgroup G)
    (t : G) (ht : ∀ u : U, t * u.val * t⁻¹ ∈ U) (x : V) :
    jacquetShift ρ U t ht (Coinvariants.mk (ρ.comp U.subtype) x) =
      Coinvariants.mk (ρ.comp U.subtype) (ρ t x) :=
  Coinvariants.lift_mk _ _ _ x


private theorem map_aeval_apply_of_intertwines
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (A : Module.End ℂ V) (B : Module.End ℂ W) (f : V →ₗ[ℂ] W)
    (h : ∀ x, f (A x) = B (f x)) (p : Polynomial ℂ) (x : V) :
    f (Polynomial.aeval A p x) = Polynomial.aeval B p (f x) := by
  have hpow (n : ℕ) : f ((A ^ n) x) = (B ^ n) (f x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    simp only [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, map_smul, hpow]

/-- Evaluating an operator polynomial before the ordinary Jacquet projection
agrees with evaluating the descended polynomial after projection. -/
theorem jacquetShift_aeval_mk (ρ : Representation ℂ G V) (U : Subgroup G) (t : G)
    (ht : ∀ u : U, t * u.val * t⁻¹ ∈ U) (p : Polynomial ℂ) (x : V) :
    Coinvariants.mk (ρ.comp U.subtype) (Polynomial.aeval (ρ t) p x) =
      Polynomial.aeval (jacquetShift ρ U t ht) p (Coinvariants.mk (ρ.comp U.subtype) x) :=
  map_aeval_apply_of_intertwines _ _ _ (fun y => (jacquetShift_mk ρ U t ht y).symm) p x

variable [TopologicalSpace G] [IsTopologicalGroup G]

private theorem jacquetShift_mem_fixed_image (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (U J : Subgroup G) (hJ : IsCompact (J : Set G)) (t : G)
    (ht : ∀ u : U, t * u.val * t⁻¹ ∈ U)
    (hfactor : ∀ j : J, ∃ u : U, ∃ k : J, j.val * t = u.val * t * k.val)
    {x : Coinvariants (ρ.comp U.subtype)}
    (hx : x ∈ (Representation.invariants (ρ.comp J.subtype)).map (Coinvariants.mk (ρ.comp U.subtype))) :
    jacquetShift ρ U t ht x ∈
      (Representation.invariants (ρ.comp J.subtype)).map (Coinvariants.mk (ρ.comp U.subtype)) := by
  rcases hx with ⟨y, hy, rfl⟩
  rw [jacquetShift_mk]
  let ρU := ρ.comp U.subtype
  have hconstant (j : J) :
      Coinvariants.mk ρU (ρ j.val (ρ t y)) = Coinvariants.mk ρU (ρ t y) := by
    obtain ⟨u, k, hk⟩ := hfactor j
    have hyk : ρ k.val y = y := hy k
    rw [← Module.End.mul_apply, ← map_mul, hk, map_mul, map_mul,
      Module.End.mul_apply, Module.End.mul_apply, hyk]
    exact Coinvariants.mk_self_apply ρU u (ρ t y)
  obtain ⟨z, _, hz, hfixed⟩ := SmoothAveraging.exists_compact_average_linearMap
    ρ hρ J hJ (ρ t y) (Coinvariants.mk ρU) hconstant
  exact ⟨z, hfixed, hz⟩

/-- The positive Jacquet translation satisfies a monic polynomial on the
image of a compact fixed subspace of finite dimension. -/
theorem jacquetShift_monic_on_fixed_image (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (U J : Subgroup G) (hJ : IsCompact (J : Set G)) (t : G)
    (ht : ∀ u : U, t * u.val * t⁻¹ ∈ U)
    (hfactor : ∀ j : J, ∃ u : U, ∃ k : J, j.val * t = u.val * t * k.val)
    [Module.Finite ℂ ↥(Representation.invariants (ρ.comp J.subtype))] :
    ∃ p : Polynomial ℂ, p.Monic ∧
      ∀ x : ↥(Representation.invariants (ρ.comp J.subtype)),
        Polynomial.aeval (jacquetShift ρ U t ht) p
          (Coinvariants.mk (ρ.comp U.subtype) x.val) = 0 := by
  let f := Coinvariants.mk (ρ.comp U.subtype)
  let I := (Representation.invariants (ρ.comp J.subtype)).map f
  let L : ↥(Representation.invariants (ρ.comp J.subtype)) →ₗ[ℂ] ↥I :=
    (f ∘ₗ (Representation.invariants (ρ.comp J.subtype)).subtype).codRestrict I (fun x =>
      ⟨x.val, x.property, rfl⟩)
  have hL : Function.Surjective L := by
    rintro ⟨x, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  let _ : Module.Finite ℂ ↥I := Module.Finite.of_surjective L hL
  let S := jacquetShift ρ U t ht
  have hSI : ∀ x ∈ I, S x ∈ I :=
    fun _ hx => jacquetShift_mem_fixed_image ρ hρ U J hJ t ht hfactor hx
  let T : Module.End ℂ ↥I := (S ∘ₗ I.subtype).codRestrict I (fun x => hSI x.val x.property)
  have hpol (p : Polynomial ℂ) (x : ↥I) :
      ((Polynomial.aeval T p) x).val = (Polynomial.aeval S p) x.val :=
    map_aeval_apply_of_intertwines T S I.subtype (fun _ => rfl) p x
  refine ⟨T.charpoly, T.charpoly_monic, fun x => ?_⟩
  exact (hpol T.charpoly (L x)).symm.trans (by rw [LinearMap.aeval_self_charpoly]; rfl)


omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Commutation after projection to ordinary coinvariants. -/
private theorem commute_jacquetShift
    (ρ : Representation ℂ G V) (U : Subgroup G) {t m : G}
    (ht : ∀ u : U, t * u.val * t⁻¹ ∈ U) (hm : ∀ u : U, m * u.val * m⁻¹ ∈ U)
    (hc : ∃ u : U, t * m = u.val * m * t) :
    Commute (jacquetShift ρ U t ht) (jacquetShift ρ U m hm) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective (ρ.comp U.subtype) x
  simp only [Module.End.mul_apply, jacquetShift_mk]
  obtain ⟨u, hu⟩ := hc
  rw [← Module.End.mul_apply, ← map_mul, hu, map_mul, map_mul, Module.End.mul_apply,
    Module.End.mul_apply]
  exact Coinvariants.mk_self_apply (ρ := ρ.comp U.subtype) u (ρ m (ρ t y))

/-- The same polynomial annihilates the entire ordinary Jacquet quotient
when the parabolic translates of the fixed vectors generate. -/
theorem jacquetShift_monic_of_generated (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (U J M : Subgroup G) (hJ : IsCompact (J : Set G)) (t : G)
    (ht : ∀ u : U, t * u.val * t⁻¹ ∈ U)
    (hfactor : ∀ j : J, ∃ u : U, ∃ k : J, j.val * t = u.val * t * k.val)
    (hM : ∀ (m : M) (u : U), m.val * u.val * m.val⁻¹ ∈ U)
    (hcent : ∀ m : M, ∃ u : U, t * m.val = u.val * m.val * t)
    (hgen : Submodule.span ℂ (Set.range
      (fun a : U × M × ↥(Representation.invariants (ρ.comp J.subtype)) =>
        ρ (a.1.val * a.2.1.val) a.2.2.val)) = ⊤)
    [Module.Finite ℂ ↥(Representation.invariants (ρ.comp J.subtype))] :
    ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval (jacquetShift ρ U t ht) p = 0 := by
  obtain ⟨p, hp, hann⟩ := jacquetShift_monic_on_fixed_image ρ hρ U J hJ t ht hfactor
  refine ⟨p, hp, LinearMap.ext fun v => ?_⟩
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective (ρ.comp U.subtype) v
  let B := Polynomial.aeval (jacquetShift ρ U t ht) p
  let f := B ∘ₗ Coinvariants.mk (ρ.comp U.subtype)
  suffices h : (⊤ : Submodule ℂ V) ≤ LinearMap.ker f from h Submodule.mem_top
  rw [← hgen]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨u, m, x⟩, rfl⟩
  let S := jacquetShift ρ U t ht
  let T := jacquetShift ρ U m.val (hM m)
  have hST : Commute S T := commute_jacquetShift ρ U ht (hM m) (hcent m)
  have hpol (r : Polynomial ℂ) : Commute (Polynomial.aeval S r) T := by
    induction r using Polynomial.induction_on' with
    | add r s hr hs =>
      rw [map_add]
      change (_ + _) * T = T * (_ + _)
      rw [add_mul, mul_add, hr.eq, hs.eq]
    | monomial n c =>
      rw [Polynomial.aeval_monomial]
      let a : Module.End ℂ (Coinvariants (ρ.comp U.subtype)) := algebraMap ℂ _ c
      change (a * S ^ n) * T = T * (a * S ^ n)
      calc
        (a * S ^ n) * T = a * (S ^ n * T) := mul_assoc _ _ _
        _ = (a * T) * S ^ n := by rw [(hST.pow_left n).eq, mul_assoc]
        _ = T * (a * S ^ n) := by rw [Algebra.commutes c T, mul_assoc]
  have hcomm : Commute B T := hpol p
  change B (Coinvariants.mk (ρ.comp U.subtype) (ρ (u.val * m.val) x.val)) = 0
  rw [map_mul, Module.End.mul_apply,
    show Coinvariants.mk (ρ.comp U.subtype) (ρ u.val (ρ m.val x.val)) =
      Coinvariants.mk (ρ.comp U.subtype) (ρ m.val x.val) from
        Coinvariants.mk_self_apply (ρ := ρ.comp U.subtype) u _,
    ← jacquetShift_mk ρ U m.val (hM m),
    ← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, hann x, map_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Pointwise evaluations that become invariant under the unipotent
subgroup annihilate every fixed vector in the ordinary coinvariant
kernel eventually. The index of eventual vanishing may depend on the
vector, not on the other coordinates. -/
theorem eventually_zero_of_jacquetProjection_zero
    {A : Type*} (l : Filter A) (ρ : Representation ℂ G V) (U : Subgroup G)
    (f : A → V →ₗ[ℂ] ℂ)
    (h : ∀ (u : U) (v : V), ∀ᶠ a in l, f a (ρ u.val v) = f a v)
    {v : V} (hv : Coinvariants.mk (ρ.comp U.subtype) v = 0) :
    ∀ᶠ a in l, f a v = 0 := by
  let S : Submodule ℂ V :=
    { carrier := {w | ∀ᶠ a in l, f a w = 0}
      zero_mem' := Filter.Eventually.of_forall fun a => (f a).map_zero
      add_mem' := fun hx hy => (hx.and hy).mono fun a h' => by rw [map_add, h'.1, h'.2, add_zero]
      smul_mem' := fun c _ hx => hx.mono fun a h' => by rw [map_smul, h', smul_zero] }
  have hS : Coinvariants.ker (ρ.comp U.subtype) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, w⟩, rfl⟩
    exact (h u w).mono fun a hw => by
      change f a (ρ u.val w - w) = 0
      rw [map_sub, hw, sub_self]
  exact hS ((Coinvariants.mk_eq_zero _).mp hv)


omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The polynomial annihilating an ordinary Jacquet translation gives the
corresponding eventual Whittaker recurrence once the conjugated simple
root character is trivial. -/
theorem eventually_aeval_zero_of_jacquetShift_aeval_zero
    {A : Type*} (l : Filter A) (ρ : Representation ℂ G V) (U : Subgroup G)
    (f : A → V →ₗ[ℂ] ℂ)
    (h : ∀ (u : U) (v : V), ∀ᶠ a in l, f a (ρ u.val v) = f a v)
    (t : G) (ht : ∀ u : U, t * u.val * t⁻¹ ∈ U)
    (p : Polynomial ℂ) (hp : Polynomial.aeval (jacquetShift ρ U t ht) p = 0)
    (w : V) :
    ∀ᶠ a in l, f a (Polynomial.aeval (ρ t) p w) = 0 := by
  apply eventually_zero_of_jacquetProjection_zero l ρ U f h
  rw [jacquetShift_aeval_mk ρ U t ht, hp, LinearMap.zero_apply]

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
