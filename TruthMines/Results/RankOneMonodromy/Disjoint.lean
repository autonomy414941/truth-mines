module

public import TruthMines.Results.RankOneMonodromy.Statement
import TruthMines.Results.RankOneMonodromy.Moving

/-! Disjoint spectra force irreducibility without a splitting assumption. -/

public section

namespace TruthMines.Results.RankOneMonodromy

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {f g : V →ₗ[K] V} {S T : Submodule K V}

variable [FiniteDimensional K V]

/-- If an endomorphism of a quotient has eigenvalue a, so does the original. -/
theorem lift_quotient_eigenvalue {a : K} {Q : Type*} [AddCommGroup Q] [Module K Q]
    [FiniteDimensional K Q] (A : Q →ₗ[K] Q) (q : V →ₗ[K] Q)
    (hq : Function.Surjective q) (comm : ∀ x, q (f x) = A (q x))
    (ha : Module.End.HasEigenvalue A a) : Module.End.HasEigenvalue f a := by
  by_contra hn
  have hi : Function.Injective (f - a • (LinearMap.id : V →ₗ[K] V)) := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    by_contra hne
    apply hn
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := x)
      ⟨Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hx), hne⟩
  have hs : Function.Surjective (A - a • (LinearMap.id : Q →ₗ[K] Q)) := by
    intro y
    obtain ⟨x, rfl⟩ := hq y
    obtain ⟨z, rfl⟩ := LinearMap.surjective_of_injective hi x
    refine ⟨q z, ?_⟩
    change A (q z) - a • q z = q (f z - a • z)
    rw [map_sub, map_smul, comm]
  obtain ⟨y, hy⟩ := ha.exists_hasEigenvector
  apply hy.2
  apply (LinearMap.injective_iff_surjective.mpr hs)
  rw [map_zero]
  exact sub_eq_zero.mpr hy.apply_eq_smul

variable [IsAlgClosed K]

theorem Separate.no_stationary (h : Separate f g) (hS : Stable f g S)
    (he : ∀ x ∈ S, g x = f x) : S = ⊥ := by
  by_contra hn
  let _ : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (f.restrict hS.left)
  obtain ⟨x, hx⟩ := ha.exists_hasEigenvector
  have hx' : (x : V) ≠ 0 := fun e => hx.2 (Subtype.ext e)
  have hf : f x = a • (x : V) := congrArg Subtype.val hx.apply_eq_smul
  apply h a
  exact ⟨Module.End.hasEigenvalue_of_hasEigenvector (x := (x : V))
      ⟨Module.End.mem_eigenspace_iff.mpr hf, hx'⟩,
    Module.End.hasEigenvalue_of_hasEigenvector (x := (x : V))
      ⟨Module.End.mem_eigenspace_iff.mpr ((he x x.property).trans hf), hx'⟩⟩

theorem Separate.no_stationary_quotient (h : Separate f g) (hS : Stable f g S)
    (hd : range (g - f) ≤ S) : S = ⊤ := by
  by_contra hn
  let _ : Nontrivial (V ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hn
  let A := S.mapQ S f (fun {_} hx => hS.left _ hx)
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue A
  have hq : Function.Surjective S.mkQ := Submodule.Quotient.mk_surjective S
  apply h a
  refine ⟨lift_quotient_eigenvalue A S.mkQ hq (fun _ => rfl) ha,
    lift_quotient_eigenvalue A S.mkQ hq ?_ ha⟩
  intro x
  change S.mkQ (g x) = S.mkQ (f x)
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero S).mpr (hd (mem_range_self (g - f) x))

theorem Separate.full_moving (h : Separate f g) : moving f g = ⊤ :=
  h.no_stationary_quotient (moving_stable f g) (range_le_moving f g)

theorem Separate.simple (h : Separate f g) (hr : finrank K (range (g - f)) ≤ 1) :
    SimpleOn f g ⊤ := by
  refine ⟨⟨fun _ _ => Submodule.mem_top, fun _ _ => Submodule.mem_top⟩, ?_⟩
  intro S _ hs
  rcases hs.stationary_or_contains hr with he | he
  · exact Or.inl (h.no_stationary hs he)
  · exact Or.inr (top_unique (h.full_moving ▸ he))

end TruthMines.Results.RankOneMonodromy
