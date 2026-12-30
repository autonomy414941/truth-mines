module

public import TruthMines.Results.JacobianConsecutive.Tools


/-!
# Comparing two supporting lines on a finite set of layers
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v w x o p k N M : ℤ} {F G : LaurentPolyY K}

/-- At the first k weights the second bound holds. At the following weight
only terms up to transverse exponent N can escape that bound. -/
structure Band (r s u v w o k N : ℤ) (F : LaurentPolyY K) : Prop where
  bound : Bound r s w F
  cut : ∀ a ∈ F.coeff.support, w-k ≤ weight r s a →
    weight u v a ≤ o ∨ (weight r s a = w-k ∧ (a.2:ℤ) ≤ N)

/-- The bound on the transverse degree used only on the top face. -/
def Cap (r s w N : ℤ) (F : LaurentPolyY K) : Prop :=
  ∀ a ∈ F.coeff.support, weight r s a = w → (a.2:ℤ) ≤ N

theorem cap_of_face (hr : r ≠ 0) (hd : ((face r s w F).natDegree:ℤ) ≤ N) :
    Cap r s w N F := by
  rintro ⟨i,j⟩ hp hw
  have hc : (face r s w F).coeff j ≠ 0 := by
    rw [coeff_face hr hw]
    exact Finsupp.mem_support_iff.mp hp
  exact (Int.ofNat_le.mpr (Polynomial.le_natDegree_of_ne_zero hc)).trans hd

theorem weights (r s u v : ℤ) (a : ℤ × ℕ) :
    r * weight u v a - u * weight r s a = (r*v-u*s)*a.2 := by
  unfold weight; ring

theorem cap_of_limits (hr : 0 < r) (hs : u*s < r*v)
    (hf : Bound u v o F) (h : r*o-u*w ≤ (r*v-u*s)*N) :
    Cap r s w N F := by
  intro a ha hw
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
  rw [← weights,hw]
  have := mul_le_mul_of_nonneg_left (hf a ha) hr.le
  omega

theorem Band.weaken (hf : Band r s u v w o k N F) (ho : o ≤ p) (hn : N ≤ M) :
    Band r s u v w p k M F :=
  ⟨hf.bound,fun a ha hh => (hf.cut a ha hh).imp (fun h => h.trans ho)
    (fun h => ⟨h.1,h.2.trans hn⟩)⟩

theorem Band.add (hf : Band r s u v w o k N F) (hg : Band r s u v w o k N G) :
    Band r s u v w o k N (F+G) := by
  refine ⟨hf.bound.add hg.bound,?_⟩
  intro a ha hh
  by_cases hp : a ∈ F.coeff.support
  · exact hf.cut a hp hh
  by_cases hq : a ∈ G.coeff.support
  · exact hg.cut a hq hh
  rw [Finsupp.notMem_support_iff] at hp hq
  exact (Finsupp.mem_support_iff.mp ha (by rw [coeff_add,hp,hq,add_zero])).elim

theorem Band.mul (hf : Band r s u v w o k N F) (hg : Band r s u v x p k N G)
    (cf : Cap r s w 0 F) (cg : Cap r s x 0 G) :
    Band r s u v (w+x) (o+p) k N (F*G) := by
  refine ⟨hf.bound.mul hg.bound,?_⟩
  intro a ha hh
  obtain ⟨i,hi,j,hj,rfl,-⟩ := exists_add_of_mem_support_mul ha
  rw [weight_add] at hh
  have bi := hf.bound i hi
  have bj := hg.bound j hj
  rw [weight_add,weight_add,Prod.snd_add,Nat.cast_add]
  rcases hf.cut i hi (by omega) with h|⟨h,c⟩
  · rcases hg.cut j hj (by omega) with l|⟨l,c⟩
    · exact .inl (add_le_add h l)
    have := cf i hi (by omega)
    right; constructor <;> omega
  have := cg j hj (by omega)
  right; constructor <;> omega

theorem Band.mul_regular (hf : Band r s u v w o k N F)
    (hg : Bound r s x G) (ho : Bound u v p G) (cg : Cap r s x M G) :
    Band r s u v (w+x) (o+p) k (N+M) (F*G) := by
  refine ⟨hf.bound.mul hg,?_⟩
  intro a ha hh
  obtain ⟨i,hi,j,hj,rfl,-⟩ := exists_add_of_mem_support_mul ha
  rw [weight_add] at hh
  have bj := hg j hj
  rw [weight_add,weight_add,Prod.snd_add,Nat.cast_add]
  rcases hf.cut i hi (by omega) with h|⟨h,c⟩
  · exact .inl (add_le_add h (ho j hj))
  exact .inr ⟨by omega,add_le_add c (cg j hj (by omega))⟩

theorem Band.vanish (hf : Band r s u v w o k N F) {i : ℤ} {j : ℕ}
    (hw : r*i+s*j=w-k) (ho : o < u*i+v*j) (hj : N < j) : F.coeff (i,j) = 0 := by
  by_contra he
  rcases hf.cut (i,j) (Finsupp.mem_support_iff.mpr he) hw.ge with hl | ⟨_,c⟩
  · exact ho.not_ge hl
  exact hj.not_ge c

theorem Band.recast (h : Band r s u v w o k N F) (hw : w=x) (ho : o ≤ p) (hn : N ≤ M) :
    Band r s u v x p k M F := hw ▸ h.weaken ho hn

end
end TruthMines.JacobianConsecutive
