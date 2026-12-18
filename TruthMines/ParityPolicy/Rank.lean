import TruthMines.ParityPolicy.System

/-!
Even the rank tests need only binary linear systems. Inject the bounded
solutions into the coordinates outside an invertible minor. Together with
the equation count this identifies the rank by one integer division.
-/

open Matrix Polynomial Module TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

variable {ι : Type} [Fintype ι]

private theorem recover (M : Matrix ι ι Frac) {r : ℕ} (p q : Fin r ↪ ι)
    (h : (M.submatrix p q).det ≠ 0) {w : ι → Frac} (hw : M *ᵥ w = 0)
    (hz : ∀ i ∉ Set.range q, w i = 0) : w = 0 := by
  have he : M.submatrix p q *ᵥ (w ∘ q) = 0 := by
    funext j
    refine Eq.trans ?_ (congrFun hw (p j))
    exact Fintype.sum_of_injective q q.injective _ _
      (fun i hi => by rw [hz i hi,mul_zero]) (fun _ => rfl)
  have hc := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr h)) (he.trans (mulVec_zero _).symm)
  funext i
  by_cases hi : i ∈ Set.range q
  · obtain ⟨j,rfl⟩ := hi
    exact congrFun hc j
  · exact hz _ hi

private theorem solution_cap (A : Matrix ι ι Poly) (e : ℕ) :
    finrank Bit (solutions A e) ≤ (Fintype.card ι - (A.map up).rank) * e := by
  classical
  let M := A.map up
  obtain ⟨p,q,h⟩ := M.exists_submatrix_det_ne_zero
    (show Fintype.card (Fin M.rank) ≤ M.rank by rw [Fintype.card_fin])
  let J := {i : ι // i ∉ Set.range q}
  have hj : Fintype.card J = Fintype.card ι - M.rank := by
    unfold J
    rw [Fintype.card_subtype_compl, Fintype.card_range q, Fintype.card_fin]
  let T : solutions A e →ₗ[Bit] window J e :=
    { toFun := fun v => ⟨fun i => v.val i.val, mem_window.mpr fun i => mem_window.mp v.prop.1 i.val⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hu : up ∘ v.val = 0 := by
      apply recover M p q h (up_ker v.prop.2)
      intro i hi
      have hh : v.val i = 0 := congrFun (congrArg Subtype.val hv) ⟨i,hi⟩
      simp [hh]
    exact Subtype.ext (funext fun i => up_injective ((congrFun hu i).trans up.map_zero.symm))
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans_eq
    ((window_dim J e).trans (congrArg (· * e) hj))

variable [DecidableEq ι]

def bitRank (A : Matrix ι ι Poly) :=
  let L := Fintype.card ι * height A
  (system A L).rank / (L+1)

theorem bitRank_eq (A : Matrix ι ι Poly) : bitRank A = (A.map up).rank := by
  let H := height A
  let n := Fintype.card ι
  let e := n * H + 1
  let r := (A.map up).rank
  let z := finrank Bit (solutions A e)
  rw [bitRank,system_rank]
  have ha := entry_height A
  have hr : r ≤ n := Matrix.rank_le_card_height _
  have h₁ : z ≤ (n-r) * e := solution_cap A e
  have h₂ : n * e ≤ r * (H + n * H + 1) + z := solutions_lower A ha (n*H)
  have h₃ : r * H < e := Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hr)
  change (n * e - z) / e = r
  apply Nat.div_eq_of_lt_le
  · have hh : r * e + z ≤ n * e := by
      refine (Nat.add_le_add_left h₁ _).trans_eq ?_
      rw [← add_mul,Nat.add_sub_of_le hr]
    omega
  · have hh : n * e < (r+1)*e + z := by
      unfold e at *
      nlinarith only [h₂,h₃]
    have hp : 0 < (r+1)*e := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega

end

end TruthMines.ParityPolicy
