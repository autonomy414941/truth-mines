module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Precise
public import TruthMines.Results.DistributedReadoutBarrier.CornerMoments
public import TruthMines.Results.DistributedReadoutBarrier.FlagSpaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
/-! One port of access advances at most one level, and the pin joins the endpoints. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Corner

open Interlace

variable {α : Type} [Fintype α] [DecidableEq α] {M : Hidden α}
  {G H : Op α} {F : Finset (Fin M.ports)} {i : ℕ}

private theorem keep (hi : F.card + i ≤ M.q) (hg : M.access F G) :
    preserves G (level M F i) := by
  intro x hx
  have h := projected (level M F i) (G *ᵥ x)
  rwa [Matrix.mulVec_mulVec,← stable hi hg,← Matrix.mulVec_mulVec,fixes hx] at h

public theorem one_advance (h : M.valid) (hf : F.card ≤ 1) (hg : M.access F G) :
    advances (level M ∅) (M.q+1) G := by
  intro i hi v hv
  exact upper hf i (keep (show F.card + i ≤ M.q by omega) hg v (lower h F i hv))

omit [DecidableEq α] in
private theorem probe_width (hg : effect G) : width G (1/2) := by
  refine ⟨hg.1,1/2,fun v => ?_⟩
  rw [abs_le]
  constructor <;> linarith only [hg.2 v]

@[expose] public def exactTurn (M : Hidden α) :=
  let a := Real.pi / ((M.q+1:ℕ):ℝ)
  turn (level M ∅) (M.q+1) a a

public theorem precise_probe (h : M.valid) (hg : M.probe G) :
    pair (exactTurn M) G G (Band.gap (M.q+1)) := by
  obtain ⟨he,F,hf,hg⟩ := hg
  have hd : 2 ≤ M.q+1 := by have := h.1; omega
  have hz : fixed (level M ∅) (M.q+1) 0 :=
    ⟨by rw [Matrix.IsHermitian,Matrix.conjTranspose_zero],fun _ _ v _ => by
        rw [Matrix.zero_mulVec]; exact Submodule.zero_mem _⟩
  have hx : bridge (level M ∅) (M.q+1) 0 := by simp [bridge]
  have hw := corner_uniform (uniform_angles hd zero_le_one) (grows M ∅)
    (probe_width he) (one_advance h hf hg) hz hx (Or.inl rfl)
  have eq : (1:ℝ)/2 * (1-Real.cos (Real.pi / ((M.q+1:ℕ):ℝ))) = Band.gap (M.q+1) := by
    rw [Band.gap]; ring
  simpa only [exactTurn,eq,Matrix.conjTranspose_zero,add_zero,sub_zero] using hw

private theorem top_zero {k : ℕ} {X : Matrix α (Fin k) ℂ} (h : M.valid)
    (hx : ∀ v, X *ᵥ v ∈ M.positive) (hi : i ≤ M.q) {v : α → ℂ} (hv : v ∈ level M ∅ i) :
    Xᴴ *ᵥ v = 0 := by
  have hp : proj (level M ∅ i) * X = 0 := by
    apply Matrix.mulVec_injective
    funext w
    rw [← Matrix.mulVec_mulVec,Matrix.zero_mulVec]
    exact orthogonal h (by simp [hi]) (hx w)
  have he := congrArg Matrix.conjTranspose hp
  rw [Matrix.conjTranspose_mul,(self _).eq,Matrix.conjTranspose_zero] at he
  have hb := congrArg (fun L => L *ᵥ v) he
  simpa only [← Matrix.mulVec_mulVec,fixes hv,Matrix.zero_mulVec] using hb

public theorem pin_split (h : M.valid) (hp : M.pin G H) :
    ∃ D X : Op α, fixed (level M ∅) (M.q+1) D ∧ bridge (level M ∅) (M.q+1) X ∧
      G = D+(X+Xᴴ) ∧ H = D-(X+Xᴴ) := by
  obtain ⟨k,L,R,Q,A,ha,hq,hl,hr,rfl,rfl⟩ := hp
  refine ⟨A+L*Q*Lᴴ+R*Q*Rᴴ,R*Q*Lᴴ,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · simp only [Matrix.IsHermitian,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,ha.1.eq,hq.eq,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  · intro i hi v hv
    have h1 := keep (i:=i) (F:=∅) (by simp; omega) ha v hv
    have h2 : ∀ w, R *ᵥ w ∈ level M ∅ i := fun w =>
      grows M ∅ (Nat.zero_le i) (start h ∅ (hr w))
    rw [Matrix.add_mulVec, Matrix.add_mulVec,← Matrix.mulVec_mulVec,top_zero h hl
      (Nat.le_of_lt_succ hi) hv,Matrix.mulVec_zero, add_zero,← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    exact Submodule.add_mem _ h1 (h2 _)
  · intro v
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact start h ∅ (hr _)
  · intro v hv
    rw [Nat.add_sub_cancel] at hv
    rw [← Matrix.mulVec_mulVec,top_zero h hl le_rfl hv,Matrix.mulVec_zero]
  · simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      hq.eq,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
    abel
  · simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      hq.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel

end Corner

end
end TruthMines.Results.DistributedReadoutBarrier
