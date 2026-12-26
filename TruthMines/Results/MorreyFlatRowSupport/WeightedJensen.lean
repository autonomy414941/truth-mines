module

public import TruthMines.Results.MorreyFlatRowSupport.TaggedLeaves
public import TruthMines.Results.MorreyFlatRowSupport.TreeMoments
public import TruthMines.Results.MorreyFlatRowSupport.Statement
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Jensen on the actual tree and cancellation of the correcting plane.
Only convexity on true singular differences is used. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

def weightedIntegral (F : Mat₂ → ℝ) (μ : AtomicMass) : ℝ := μ.sum fun A w => w*F A

@[simp] theorem weightedIntegral_single (F : Mat₂ → ℝ) (A : Mat₂) (w : ℝ) :
    weightedIntegral F (Finsupp.single A w) = w*F A := by
  classical
  exact Finsupp.sum_single_index (zero_mul _)

@[simp] theorem weightedIntegral_add (F : Mat₂ → ℝ) (μ ν : AtomicMass) :
    weightedIntegral F (μ+ν) = weightedIntegral F μ + weightedIntegral F ν :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem FiniteLaminate.root_mem {S : Set Mat₂} {m : ℝ} {A : Mat₂} {μ : AtomicMass}
    (T : FiniteLaminate S m A μ) : A ∈ S := by cases T <;> assumption

/-- Weighted Jensen for the true finite rank-one split tree. -/
theorem FiniteLaminate.jensen {S : Set Mat₂} {m : ℝ} {A : Mat₂} {μ : AtomicMass}
    (T : FiniteLaminate S m A μ) (F : Mat₂ → ℝ) (hF : RankOneConvexOn S F) :
    m * F A ≤ weightedIntegral F μ := by
  induction T with
  | leaf => simp
  | @join A B C u v μ ν l r hdet _ hbar ih jh =>
    have hu := l.weight_pos
    have hv := r.weight_pos
    have hm := add_pos hu hv
    have ht : v/(u+v) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg hv.le hm.le,(div_le_one hm).mpr (by linarith)⟩
    have coeff : 1-v/(u+v)=u/(u+v) := by field_simp; ring
    have ca : (u+v)*(u/(u+v))=u := by field_simp
    have cb : (u+v)*(v/(u+v))=v := by field_simp
    have hb : (1-v/(u+v)) • A + (v/(u+v)) • B = C := by
      apply (smul_right_injective (M := Mat₂) (ne_of_gt hm))
      change (u+v) • ((1-v/(u+v)) • A + (v/(u+v)) • B) = (u+v) • C
      rw [hbar,smul_add,smul_smul,smul_smul,coeff,ca,cb]
    have h := hF A l.root_mem B r.root_mem hdet _ ht
    rw [hb,coeff] at h
    have hh : (u+v)*F C ≤ u*F A + v*F B := by
      simpa only [mul_add,← mul_assoc,ca,cb] using mul_le_mul_of_nonneg_left h hm.le
    simpa using hh.trans (add_le_add ih jh)

/-- The plane correction vanishes identically against an integrand normalized
to zero on that slice. -/
theorem CompletedTree.jensen_zero_slice {S : Set Mat₂} {b : Row} {m : ℝ} {A : Mat₂}
    {μ ν : AtomicMass} {n k : ℕ} (T : CompletedTree S b m A μ ν n k)
    (F : Mat₂ → ℝ) (hF : RankOneConvexOn S F) (flat : ∀ B ∈ S, B 0 = b → F B = 0) :
    m * F A ≤ weightedIntegral F μ := by
  have hz : weightedIntegral F ν = 0 := by
    unfold weightedIntegral Finsupp.sum
    apply Finset.sum_eq_zero
    intro B hb
    obtain ⟨hS,he⟩ := T.correcting_support B hb
    simp [flat B hS he]
  simpa [hz] using T.forget.jensen F hF

end TruthMines.Results.MorreyFlatRowSupport
end
