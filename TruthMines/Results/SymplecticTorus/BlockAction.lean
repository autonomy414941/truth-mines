module

public import TruthMines.Results.SymplecticTorus.Wreath

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Tetrahedron

open SumZero

lemma nonzero : tangent ≠ 0 := by
  intro he
  have h : basis 0 = 0 := congrArg (fun v : T => v.val 1) he
  exact basis.ne_zero 0 h

lemma faithful_linear : Function.Injective linear := by
  intro g h e
  have at_coord (i : B) (w : W) :
      perm (g.left i) (w (g.right.val⁻¹ i)) = perm (h.left i) (w (h.right.val⁻¹ i)) := by
    rw [← coord,← coord,e]
  have hl : g.left = h.left := by
    funext i
    exact faithful (LinearEquiv.ext fun x => at_coord i (WithLp.toLp 2 fun _ => x))
  apply SemidirectProduct.ext hl
  apply Subtype.ext
  apply inv_injective
  apply Equiv.ext
  intro i
  by_contra hn
  have hh := at_coord i (incl (g.right.val⁻¹ i) tangent)
  rw [hl,entry,ite_eq_left rfl,entry,ite_eq_right (Ne.symm hn)] at hh
  exact nonzero ((perm _).injective hh)

def diagonal (u : T ≃ₗᵢ[ℝ] T) : W ≃ₗᵢ[ℝ] W :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : B => u)

lemma diag_incl (u : T ≃ₗᵢ[ℝ] T) (i : B) (x : T) :
    diagonal u (incl i x) = incl i (u x) := by
  apply PiLp.ext
  intro j
  change u (incl i x j) = _
  rw [entry,entry]
  split <;> simp

lemma inner_diff (i : B) (p : P) (w : W) :
    w - linear (inside i p) w = incl i (action.move p (w i)) := by
  apply PiLp.ext
  intro j
  change w j - perm (Pi.mulSingle (M := fun _ : B => P) i p j) (w j) = _
  rw [entry]
  split
  · subst j
    rw [Pi.mulSingle_eq_same]
    rfl
  · rename_i h
    rw [Pi.mulSingle_eq_of_ne h,map_one]
    exact sub_self _

lemma lift_incl (g : Wreath) (i : B) (x : T) :
    linear g (incl i x) = incl (g.right.val i) (perm (g.left (g.right.val i)) x) := by
  apply PiLp.ext
  intro j
  simp only [coord,entry,Equiv.Perm.inv_def,g.right.val.symm_apply_eq]
  split
  · subst j
    rfl
  · exact map_zero _

lemma local_incl (i : B) (p : P) (v : T) :
    linear (inside i p) (incl i v) = incl i (perm p v) := by
  rw [lift_incl]
  change incl i (perm (Pi.mulSingle (M := fun _ : B => P) i p i) v) = _
  rw [Pi.mulSingle_eq_same]

lemma irreducible_linear (U : Submodule ℝ W)
    (hi : ∀ x ∈ U, diagonal action.I x ∈ U) (hj : ∀ x ∈ U, diagonal action.J x ∈ U)
    (hg : ∀ g, ∀ x ∈ U, linear g x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases hu : U = ⊥
  · exact Or.inl hu
  right
  obtain ⟨w,hw,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  obtain ⟨i,hn⟩ : ∃ i, w i ≠ 0 := by
    by_contra! e
    exact ne (PiLp.ext e)
  have hm : ∃ p, action.move p (w i) ≠ 0 := by
    by_contra! h
    have hv : action.FixedVector s (w i) :=
      ⟨⟨0,zero_sector⟩,hn,fun p _ => (sub_eq_zero.mp (h p)).symm⟩
    obtain ⟨p,_,hp⟩ := hv.some_move
    exact hp (h p)
  obtain ⟨p,hp⟩ := hm
  have hv : U.comap (incl i) = ⊤ := by
    refine (action.irreducible _ ?_ ?_ ?_).resolve_left ?_
    · exact fun x hx => show incl i (action.I x) ∈ U from diag_incl _ _ _ ▸ hi _ hx
    · exact fun x hx => show incl i (action.J x) ∈ U from diag_incl _ _ _ ▸ hj _ hx
    · intro a x hx
      have h := hg (inside i a) (incl i x) hx
      rw [local_incl] at h
      exact h
    · intro e
      have hm : action.move p (w i) ∈ U.comap (incl i) := by
        change incl i _ ∈ U
        rw [← inner_diff]
        exact U.sub_mem hw (hg _ _ hw)
      rw [e] at hm
      exact hp hm
  apply eq_top_iff.mpr
  intro y _
  rw [← whole y]
  apply U.sum_mem
  intro j _
  obtain ⟨a,ha⟩ := transitive i j
  have hh : y j ∈ U.comap (incl i) := hv ▸ Submodule.mem_top
  have hh' := hg (outside a) (incl i (y j)) hh
  rw [lift_incl] at hh'
  change incl (a.val i) (perm 1 (y j)) ∈ U at hh'
  rw [ha,map_one] at hh'
  exact hh'

end TruthMines.Results.SymplecticTorus.Tetrahedron
