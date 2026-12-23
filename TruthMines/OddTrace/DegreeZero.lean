module

public import TruthMines.OddTrace.Pencils

/-!
# The two pencils send every degree-zero cycle to a principal divisor

The degree here is the ordinary sum of integer multiplicities over
the algebraically closed field. All correspondences are integral.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Divisors

variable {k : Type*} [Field k] {g σ τ ζ : k}

def degree (g σ : k) : Cycles g σ →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ => 1)

@[simp] theorem degree_pt (p : Surface g σ) : degree g σ (pt p) = 1 := by
  simp [degree,pt]

theorem by_pairs [IsDomain (Coord g τ)] (f : Correspondence g σ τ)
    (h : ∀ p q, Principal (f (pt p-pt q))) {z : Cycles g σ} (hz : degree g σ z = 0) :
    Principal (f z) := by
  cases isEmpty_or_nonempty (Surface g σ) with
  | inl he =>
    have hz' : z = 0 := by ext i; exact isEmptyElim i
    rw [hz',map_zero]
    exact Principal.zero
  | inr he =>
    obtain ⟨q⟩ := he
    suffices h₁ : ∀ x : Cycles g σ, Principal (f x - degree g σ x • f (pt q)) by
      simpa only [hz,zero_smul,sub_zero] using h₁ z
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero,zero_smul,sub_zero]; exact Principal.zero
    | add x y hx hy =>
      rw [map_add,map_add,add_smul,add_sub_add_comm]
      exact hx.add hy
    | single p m =>
      rw [show Finsupp.single p m = m • pt p by simp [pt,Finsupp.smul_single],
        map_smul,map_smul,degree_pt,smul_eq_mul,mul_one,← smul_sub,← map_sub]
      exact (Principal.subgroup g τ).zsmul_mem (h p q) m

variable [CharZero k] [IsAlgClosed k]
  (h : IsPrimitiveRoot ζ 5) (hs : σ^2 = 1) (ht : τ^2 = 1)

theorem degree_link (i : ℤ) (x : Cycles g σ) :
    degree g τ (link h g hs ht i x) = 2 • degree g σ x := by
  have he : (degree g τ).comp (link h g hs ht i) = 2 • degree g σ := by
    apply Finsupp.lhom_ext
    intro p m
    obtain ⟨a,rfl⟩ := project_surjective hs p
    rw [show Finsupp.single (project hs a) m = m • pt (project hs a) by
      simp [pt,Finsupp.smul_single],map_smul,map_smul]
    simp [link_at,entry,two_smul]
  exact LinearMap.congr_fun he x

theorem two_pencils (hg : g ≠ 2*σ) {z : Cycles g σ} (hz : degree g σ z = 0) :
    Principal (hyper g σ z) ∧ Principal (pentagon h g hs z) := by
  have := domain hs hg
  exact ⟨by_pairs _ hyper_pair hz,by_pairs _ (pentagon_pair h hs hg) hz⟩

end Divisors

end Twist

end

end TruthMines.OddTrace
