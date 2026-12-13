import TruthMines.SquarefulTriples.Quadrant

/-!
# Comparing meshes by a residue class in each cell
-/

open Finset Real

noncomputable section

namespace SquarefulTriples

abbrev ClassPair (m : ℕ) := ZMod m × ZMod m

def residue (m : ℕ) (u : ℕ × ℕ) : ClassPair m := (u.1,u.2)

namespace Form

variable (f : Form) {r : ℝ} {m : ℕ} [NeZero m]

def cell (r : ℝ) (z : ClassPair m) := (f.disc r).filter (fun w => residue m w = z)

private lemma corner (a : ZMod m) {u : ℕ} (hu : 0 < u) :
    0 < m*u - (-a).val ∧ ((m*u - (-a).val : ℕ) : ZMod m) = a ∧ (-a).val ≤ m*u := by
  have h : (-a).val < m*u :=
    (ZMod.val_lt _).trans_le (Nat.le_mul_of_pos_right _ hu)
  exact ⟨by omega,by rw [Nat.cast_sub h.le]; simp,h.le⟩

lemma cell_lower (hr : 0 ≤ r) (z : ClassPair m) :
    #(f.disc r) ≤ #(f.cell (m*r) z) := by
  have hm := NeZero.pos m
  apply card_le_card_of_injOn
    (fun w => (m*w.1 - (-z.1).val, m*w.2 - (-z.2).val))
  · intro w hw
    obtain ⟨h,hx,hy⟩ := (f.mem_disc hr).mp hw
    obtain ⟨h₁,e₁,_⟩ := corner z.1 hx
    obtain ⟨h₂,e₂,_⟩ := corner z.2 hy
    refine mem_filter.mpr ⟨(f.mem_disc (by positivity)).mpr ⟨?_,h₁,h₂⟩,Prod.ext e₁ e₂⟩
    refine le_trans (Nat.cast_le.mpr (f.quad_mono (Nat.sub_le _ _) (Nat.sub_le _ _))) ?_
    rw [f.quad_scale,mul_pow,Nat.cast_mul,Nat.cast_pow]
    gcongr
  · intro w hw u hu h
    obtain ⟨_,hx,hy⟩ := (f.mem_disc hr).mp hw
    obtain ⟨_,hx',hy'⟩ := (f.mem_disc hr).mp hu
    change (_,_) = (_,_) at h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have := (corner z.1 hx).2.2
    have := (corner z.2 hy).2.2
    have := (corner z.1 hx').2.2
    have := (corner z.2 hy').2.2
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hm (by omega))
      (Nat.eq_of_mul_eq_mul_left hm (by omega))

lemma cell_upper (hr : 0 ≤ r) (z : ClassPair m) :
    #(f.cell (m*r) z) ≤ #(f.grid r) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  apply card_le_card_of_injOn (fun w => (w.1 / m,w.2 / m))
  · intro w hw
    have h := ((f.mem_disc (mul_nonneg hm.le hr)).mp (mem_filter.mp hw).1).1
    apply (f.mem_grid hr).mpr
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
    rw [← Nat.cast_pow,← Nat.cast_mul,← f.quad_scale,Nat.cast_pow,← mul_pow]
    exact le_trans (Nat.cast_le.mpr (f.quad_mono (Nat.mul_div_le _ _) (Nat.mul_div_le _ _))) h
  · intro w hw u hu h
    have he := (mem_filter.mp hw).2.trans (mem_filter.mp hu).2.symm
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    have h₁ := congrArg ZMod.val hx
    have h₂ := congrArg ZMod.val hy
    rw [ZMod.val_natCast,ZMod.val_natCast] at h₁ h₂
    obtain ⟨ex,ey⟩ := Prod.mk.inj h
    exact Prod.ext (by rw [← Nat.mod_add_div w.1 m,h₁,ex,Nat.mod_add_div])
      (by rw [← Nat.mod_add_div w.2 m,h₂,ey,Nat.mod_add_div])

lemma mesh (hr : 0 ≤ r) (k : ℕ) (hk : 0 < k) :
    k^2 * #(f.disc r) ≤ #(f.disc (k*r)) ∧ #(f.disc (k*r)) ≤ k^2 * #(f.grid r) := by
  have : NeZero k := ⟨hk.ne'⟩
  have h : #(f.disc (k*r)) = ∑ z : ClassPair k, #(f.cell (k*r) z) :=
    card_eq_sum_card_fiberwise (f := residue k) (fun _ _ => mem_univ _)
  rw [h]
  constructor
  · simpa only [sum_const,card_univ,Fintype.card_prod,ZMod.card,smul_eq_mul,sq]
      using sum_le_sum (s := univ) (fun z (_ : z ∈ (univ : Finset (ClassPair k))) =>
        f.cell_lower hr z)
  · simpa only [sum_const,card_univ,Fintype.card_prod,ZMod.card,smul_eq_mul,sq]
      using sum_le_sum (s := univ) (fun z (_ : z ∈ (univ : Finset (ClassPair k))) =>
        f.cell_upper hr z)

end Form
end SquarefulTriples
