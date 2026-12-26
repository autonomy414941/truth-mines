module

public import TruthMines.Results.LefschetzPrimitiveLifting.Phase
public import TruthMines.Results.LefschetzPrimitiveLifting.Descent
public import TruthMines.Results.LefschetzPrimitiveLifting.Primitive

/-!
# From supertrace intersection to ordinary trace duality

The two radicals agree against all ambient vectors. The signed
intersection is exactly the ordinary adjoint square after the phase
change. The positive branch preserves rationality and degree.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K U : Type*} [Field K] [CharZero K] [AddCommGroup U] [Module K U]
  [Module ℚ U] [IsScalarTower ℚ K U] {n : ℕ} {R : Subalgebra ℚ (End K U)}
  {h e f ε x s : End K U} {D : End K (End K U)}

theorem mem_invisible : x ∈ invisible R ε D ↔ ∀ b ∈ R, intersection ε D x b = 0 := by
  rw [invisible, Submodule.mem_iInf]
  exact ⟨fun ha b hb => ha ⟨b,hb⟩, fun ha b => ha _ b.2⟩

namespace Correspondences

variable (hr : Correspondences n R h e ε D)
include hr

/-- Moving the parity across the trace converts the testing space
to the full ordinary trace annihilator, including for ambient vectors. -/
theorem invisibility : invisible R ε D = traceAnnihilator (linearHull R) := by
  ext x
  rw [mem_invisible]
  constructor
  · intro hx
    apply hr.system.null
    intro a ha
    have hb := R.mul_mem ha hr.parity_mem
    have he := hx _ (hr.closure _ hb).1
    rw [intersection, hr.involutive hb, mul_assoc, trace_mul_comm, mul_assoc,
      mul_assoc, hr.parity_sq, mul_one] at he
    exact he
  · intro hx b hb
    rw [intersection, mul_assoc, trace_mul_comm, mul_assoc]
    exact hx _ (hr.system.le (R.mul_mem (hr.closure _ hb).1 hr.parity_mem))

theorem lifting : liftable R e ε D = ambientLifts (linearHull R) e := by
  rw [liftable, hr.invisibility, ambientLifts]

theorem middle_iff : middle R h e ε D x ↔
    x ∈ R ∧ x ∈ numericalPrimitive (linearHull R) h e := by
  rw [middle, hr.invisibility]
  constructor
  · rintro ⟨ha, hb, hc⟩
    exact ⟨ha, ⟨hr.system.le ha, sub_eq_zero.mpr hb⟩, hc⟩
  · rintro ⟨ha, ⟨_, hb⟩, hc⟩
    exact ⟨ha, sub_eq_zero.mp hb, hc⟩

theorem square_intersection (hs : D s*s = ((-1 : K)^n) • ε) (x : End K U) :
    signedSquare D s x = (-1 : K)^n * intersection ε D x x := by
  rw [signedSquare, hr.anti, mul_assoc, ← mul_assoc (D s), hs, smul_mul_assoc,
    trace_mul_comm, smul_mul_assoc, map_smul, smul_eq_mul, intersection]

theorem repair_of_lowering [FiniteDimensional K U] (hf : f ∈ R)
    (hhe : ⁅h, e⁆ = (2 : K) • e) (hhf : ⁅h, f⁆ = (-2 : K) • f) (hef : ⁅e, f⁆ = h) :
    repair R h e ε D := by
  obtain ⟨s, hs, hss, hsh, hse, _⟩ := hr.phase_operator hhe
  have hi := hr.system
  have hz := zero_defect (hi.le hr.grading.mem) (hi.le hr.raising) (hi.le hf)
    hhe hhf hef (hi.le hs) hss hsh hse
  intro x hx
  obtain ⟨hxr,hxp⟩ := hr.middle_iff.mp hx
  obtain ⟨y, hy, _, hyh, hye, hxy⟩ := hz R hs hr.raising hf x hxr hxp
  rw [hr.invisibility]
  exact ⟨y, hy, hyh, hye, hxy⟩

end Correspondences
end
end TruthMines.Results.LefschetzPrimitiveLifting
