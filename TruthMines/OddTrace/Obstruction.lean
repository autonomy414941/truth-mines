module

public import TruthMines.OddTrace.Profile
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination

/-!
# No generalized Kummer embedding before twisting

For every nonempty prescribed support, the original trace form
fails the embedding condition at each prescribed prime and over
the rationals. The conclusion even excludes arbitrary nonzero
multipliers and an arbitrary last coefficient.
-/

@[expose] public section


namespace TruthMines.OddTrace

open Matrix
open scoped Matrix


noncomputable section

open Parameter

namespace Witt

variable {F : Type} [Field F] [CharZero F] {p N : ℕ} [Fact p.Prime] {S : Finset ℕ}

theorem middle (φ : F →+* ℚ_[p]) (hN : Prepared S N) (he : p ∈ S) (x y z w : F)
    (h : x^2 - 5*y^2 - (N : F)*z^2 + (-5*(N : F)*Δ N)*w^2 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  obtain ⟨hd,t,hn,ht⟩ := Local.at_member hN he
  let u : Spin.D (N : ℚ_[p]) := ⟨φ x,φ y,φ z,t*φ w⟩
  have hz : u = 0 := by
    by_contra hu
    apply hd u hu
    have eq := congrArg φ h
    simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,
      map_natCast,map_intCast] at eq
    simp only [u,Local.nrd,mul_pow,ht]
    linear_combination eq
  have hw : t*φ w = 0 := congrArg QuaternionAlgebra.imK hz
  exact ⟨(map_eq_zero_iff φ φ.injective).mp (congrArg QuaternionAlgebra.re hz),
    (map_eq_zero_iff φ φ.injective).mp (congrArg QuaternionAlgebra.imI hz),
    (map_eq_zero_iff φ φ.injective).mp (congrArg QuaternionAlgebra.imJ hz),
    (map_eq_zero_iff φ φ.injective).mp ((mul_eq_zero.mp hw).resolve_left hn)⟩

omit [CharZero F] in
theorem find_vector (f : ((Fin 5 → F) × F) →ₗ[F] (Fin 4 → F)) (a : F) :
    ∃ x, x ≠ 0 ∧ f x = 0 ∧ x.2 = a * x.1 0 := by
  let g : ((Fin 5 → F) × F) →ₗ[F] (Fin 5 → F) :=
    { toFun := fun x => ![f x 0, f x 1, f x 2, f x 3, x.2 - a * x.1 0]
      map_add' := by intro x y; funext i; fin_cases i <;> simp; ring
      map_smul' := by intro r x; funext i; fin_cases i <;> simp; ring }
  have hk : g.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp only [Module.finrank_prod,Module.finrank_pi, Fintype.card_fin,Module.finrank_self]
    decide)
  rw [Ne, LinearMap.ker_eq_bot'] at hk
  push Not at hk
  obtain ⟨x,hx,hne⟩ := hk
  refine ⟨x, hne, ?_, sub_eq_zero.mp (congrFun hx 4)⟩
  funext i
  fin_cases i
  · exact congrFun hx 0
  · exact congrFun hx 1
  · exact congrFun hx 2
  · exact congrFun hx 3

theorem force_line (φ : F →+* ℚ_[p]) (hN : Prepared S N) (he : p ∈ S) {x : (Fin 5 → F) × F} (hx : x ≠ 0)
    (h : normalForm F N x = 0) (h' : x.1 0 ^ 2 = x.2 ^ 2) :
    x.1 0 ≠ 0 ∧ x.1 1 = 0 ∧ x.1 2 = 0 ∧ x.1 3 = 0 ∧ x.1 4 = 0 := by
  rw [normalForm,Spin.six_apply] at h
  obtain ⟨ha,hb,hc,hd⟩ := middle φ hN he (x.1 1) (x.1 2) (x.1 3) (x.1 4) (by linear_combination h - h')
  refine ⟨fun h₀ => hx ?_, ha, hb, hc, hd⟩
  have h₅ : x.2 = 0 := by simpa [h₀] using h'.symm
  exact Prod.ext (by funext i;fin_cases i <;> first | exact h₀ | exact ha | exact hb | exact hc | exact hd) h₅

/-- The kernel of four linear forms cannot be totally isotropic. -/
theorem no_plane (φ : F →+* ℚ_[p]) (hN : Prepared S N) (he : p ∈ S) (f : ((Fin 5 → F) × F) →ₗ[F] (Fin 4 → F))
    (hz : ∀ x, f x = 0 → normalForm F N x = 0) : False := by
  obtain ⟨x,hx,px,ex⟩ := find_vector f 1
  obtain ⟨y,hy,py,ey⟩ := find_vector f (-1)
  obtain ⟨x₀,x₁,x₂,x₃,x₄⟩ := force_line φ hN he hx (hz x px) (by rw [ex]; ring)
  obtain ⟨y₀,y₁,y₂,y₃,y₄⟩ := force_line φ hN he hy (hz y py) (by rw [ey]; ring)
  have hh := hz (x+y) (by rw [map_add, px, py, add_zero])
  rw [normalForm,Spin.six_apply] at hh
  simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply, x₁,x₂,x₃,x₄,y₁,y₂,y₃,y₄,ex,ey] at hh
  apply mul_ne_zero (mul_ne_zero (by norm_num : (4 : F) ≠ 0) x₀) y₀
  linear_combination hh

def target (d : F) (x : Fin 7 → F) :=
  2*x 0*x 1 + 2*x 2*x 3 + 2*x 4*x 5 - d*x 6^2

/-- There is no map scaling the form by a nonzero factor. Injectivity
is not needed in the hypothesis. -/
theorem no_map (φ : F →+* ℚ_[p]) (hN : Prepared S N) (he : p ∈ S) (f : ((Fin 5 → F) × F) →ₗ[F] (Fin 7 → F)) (c d : F) (hc : c ≠ 0)
    (h : ∀ x, target d (f x) = c * normalForm F N x) : False := by
  let g : (Fin 7 → F) →ₗ[F] (Fin 4 → F) :=
    { toFun := fun x => ![x 0, x 2, x 4, x 6]
      map_add' := by intro x y; funext i; fin_cases i <;> rfl
      map_smul' := by intro r x; funext i; fin_cases i <;> rfl }
  apply no_plane φ hN he (g.comp f)
  intro x hx
  have h₀ : f x 0 = 0 := congrFun hx 0
  have h₂ : f x 2 = 0 := congrFun hx 1
  have h₄ : f x 4 = 0 := congrFun hx 2
  have h₆ : f x 6 = 0 := congrFun hx 3
  have he : target d (f x) = 0 := by simp [target,h₀,h₂,h₄,h₆]
  exact (mul_eq_zero.mp ((h x).symm.trans he)).resolve_left hc

theorem excludes (φ : F →+* ℚ_[p]) (hN : Prepared S N) (he : p ∈ S)
    (f : Six F →ₗ[F] (Fin 7 → F)) (c d : F) (hc : c ≠ 0) :
    ¬ ∀ x, target d (f x) = c * traceForm F N hN.pos x := by
  intro h
  apply no_map φ hN he (f.comp (normal F N hN.pos).symm.toLinearMap) c d hc
  intro x
  change target d (f ((normal F N hN.pos).symm x)) = _
  rw [h]
  change c * normalForm F N (normal F N hN.pos ((normal F N hN.pos).symm x)) = _
  rw [LinearEquiv.apply_symm_apply]

theorem no_kummer (hN : Prepared S N) (hS : S.Nonempty)
    (f : Six ℚ →ₗ[ℚ] (Fin 7 → ℚ)) (c : ℚ) (hc : c ≠ 0) (m : ℤ) :
    ¬ ∀ x, kummer m (f x) = c * tr N x := by
  obtain ⟨p,he⟩ := hS
  have hp := hN.eligible p he
  let _ : Fact p.Prime := ⟨hp.1⟩
  intro e
  apply excludes (algebraMap ℚ ℚ_[p]) hN he f c (m:ℚ) hc
  intro x
  rw [trace_eval]
  exact e x

/-- A simultaneous realization and exclusion for every prescribed
nonempty support, with an explicit integral coefficient on the partner. -/
theorem switch (S : Finset ℕ) (hS : Eligible S) (hn : S.Nonempty) :
    ∃ (N : ℕ) (h : 0 < N),
      signatures N ∧
      (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (p ∈ S ↔ ¬Clears N h p)) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
        ∀ (f : Six ℚ_[p] →ₗ[ℚ_[p]] (Fin 7 → ℚ_[p])) (c d : ℚ_[p]), c ≠ 0 →
        ¬ ∀ x, target d (f x) = c * traceForm ℚ_[p] N h x) ∧
      (∀ (f : Six ℚ →ₗ[ℚ] (Fin 7 → ℚ)) (c : ℚ), c ≠ 0 → ∀ m : ℤ,
        ¬ ∀ x, kummer m (f x) = c * tr N x) ∧
      ∃ m : ℤ, 0 < m ∧ ∃ f : Six ℚ →ₗ[ℚ] (Fin 7 → ℚ),
        Function.Injective f ∧ ∀ x, kummer m (f x) = twisted N x := by
  obtain ⟨N,h⟩ := prepare hS
  exact ⟨N,h.pos,signatures_of_pos h.pos,fun p _ => exact_profile h p,
    fun p _ he => excludes (RingHom.id ℚ_[p]) h he,no_kummer h hn,partner h.pos⟩

end Witt

end

end TruthMines.OddTrace
