module

public import TruthMines.Results.Saari.LocalFrame

/-!
# Separating the two largest terms

Of the directions with a pole in the inverse length, only the first
can maximize the unbarred evaluation. The second wins uniquely on the
other side. The product of the two evaluation scales is one.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Finset

namespace TruthMines.Results.Saari.Frame

variable {E : Type*} {D : Frame E} {x : Plane}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation ℂ Γ} {M P : Γ} {i j : E}

lemma Unimodular.coords (h : D.Unimodular v) (hij : i ≠ j)
    (hi : v (ev (D.l i) x) ≤ P) (hj : v (ev (D.l j) x) ≤ P) :
    v x.1 ≤ P ∧ v x.2 ≤ P := by
  constructor
  · rw [← one_mul (v x.1),← h.minor hij,← map_mul,frame_one]
    apply v.map_sub_le
    · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (h.snd j)).trans hi
    · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (h.snd i)).trans hj
  rw [← one_mul (v x.2),← h.minor hij,← map_mul,frame_two]
  apply v.map_sub_le
  · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (h.fst i)).trans hj
  · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (h.fst j)).trans hi

lemma Unimodular.eval_le (h : D.Unimodular v) (hx : v x.1 ≤ P ∧ v x.2 ≤ P) (k : E) :
    v (ev (D.l k) x) ≤ P := by
  apply v.map_add_le
  · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (h.fst k)).trans hx.1
  · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (h.snd k)).trans hx.2

structure Peak (D : Frame E) (x : Plane) (v : Valuation ℂ Γ) (M : Γ) (i j : E) : Prop where
  good : D.Good v
  free : D.free x
  inertia : v (ip x x) = 1
  large : 1 < M
  top : ∀ k, v (ir (ev (D.l k) x)) ≤ M
  distinct : i ≠ j
  first : v (ir (ev (D.l i) x)) = M
  second : v (ir (ev (D.l j) x)) = M
  unit : v (ev (D.l i) x) * opposite v (ev (D.l j) x) = 1

namespace Peak

variable (p : D.Peak x v M i j)
include p

lemma swap : D.Peak x (opposite v) M j i where
  good := p.good.swap
  free := p.free
  inertia := by rw [opp_apply,ip_conj,p.inertia]
  large := p.large
  top k := by rw [opp_apply,ir_conj]; exact p.top k
  distinct := p.distinct.symm
  first := by rw [opp_apply,ir_conj,p.second]
  second := by rw [opp_apply,ir_conj,p.first]
  unit := by rw [opp_opp,mul_comm,p.unit]

lemma small {k : E} (hk : v (ir (ev (D.l k) x)) = M) :
    v (ev (D.l k) x) * opposite v (ev (D.l k) x) < 1 := by
  rw [opp_apply,← map_mul]
  exact small_sq (p.free k) (p.large.trans_eq hk.symm)

lemma lesser : v (ev (D.l j) x) < v (ev (D.l i) x) :=
  lt_of_mul_lt_mul_right ((p.small p.second).trans_eq p.unit.symm) zero_le

lemma basis : v x.1 ≤ v (ev (D.l i) x) ∧ v x.2 ≤ v (ev (D.l i) x) :=
  p.good.left.coords p.distinct le_rfl p.lesser.le

lemma eval (k : E) : v (ev (D.l k) x) ≤ v (ev (D.l i) x) :=
  p.good.left.eval_le p.basis k

lemma off (k : E) : opposite v (ev (D.l k) (orth x)) ≤ v (ev (D.l i) x) := by
  apply p.good.right.eval_le
  simp only [orth, opp_apply, starRingEnd_apply, star_star, Valuation.map_neg]
  exact ⟨p.basis.2,p.basis.1⟩

lemma off_eq : opposite v (ev (D.l i) (orth x)) = v (ev (D.l i) x) := by
  apply le_antisymm (p.off i)
  apply le_of_mul_le_mul_left (a := opposite v (ev (D.l j) x)) _
    (vpos _ (p.free j))
  rw [mul_comm _ (v _),p.unit]
  have h := p.good.unit_orth p.free p.inertia (i := i)
    (small_sq (p.free i) (p.large.trans_eq p.first.symm))
  rw [sq,map_mul,← opp_apply] at h
  have hb := p.swap.off i
  rw [opp_opp] at hb
  exact h.ge.trans (mul_le_mul_of_nonneg_right hb zero_le)

lemma unique {k : E} (hk : v (ir (ev (D.l k) x)) = M) (hne : k ≠ i) :
    v (ev (D.l k) x) < v (ev (D.l i) x) := by
  by_contra! h
  have he := le_antisymm (p.eval k) h
  have hb := p.small hk
  rw [he] at hb
  have hlt : opposite v (ev (D.l k) x) < opposite v (ev (D.l j) x) :=
    lt_of_mul_lt_mul_left (hb.trans_eq p.unit.symm) zero_le
  have hg := p.good.right
  have hi := p.swap.lesser
  exact (not_le_of_gt (max_lt hlt hi)) (hg.eval_le
    (hg.coords hne (le_max_left _ _) (le_max_right _ _)) j)

variable [Fintype E]

lemma shear_size :
    v (D.shear x) = M^3 * v (ev (D.l i) x)^2 := by
  classical
  unfold shear pull
  rw [v.map_sum_eq_of_lt (j := i) (mem_univ i)]
  · rw [map_mul,map_mul,map_mul,p.good.weight,one_mul,map_pow,p.first,
      ← opp_apply,p.off_eq,pow_two,mul_assoc]
  intro k hk
  have hne : k ≠ i := by simpa using hk
  simp only [map_mul,map_pow,p.good.weight,one_mul]
  rw [← opp_apply v (ev (D.l k) (orth x)),← opp_apply v (ev (D.l i) (orth x)),
    p.off_eq, p.first,mul_assoc,mul_assoc (M^3)]
  have hp := vpos v (p.free i)
  rcases (p.top k).lt_or_eq with h|h
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul (p.eval k) (p.off k) zero_le zero_le) zero_le)
      (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h zero_le (by decide)) (mul_pos hp hp))
  rw [h]
  exact mul_lt_mul_of_pos_left
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (p.off k) zero_le)
      (mul_lt_mul_of_pos_right (p.unique h hne) hp))
    (pow_pos (one_pos.trans p.large) _)

lemma shear_sq : v (sq (D.shear x)) = M^6 := by
  rw [sq,map_mul,← opp_apply,p.shear_size,p.swap.shear_size,mul_mul_mul_comm,
    ← mul_pow _ _ 2,p.unit,one_pow,mul_one,← pow_add]

end Peak

variable [Fintype E]

lemma Good.exists_peak (h : D.Good v) (hx : D.free x) (hi : v (ip x x) = 1)
    (hp : v (D.potential x) ≤ 1) {k : E} (hk : 1 < v (ir (ev (D.l k) x))) :
    ∃ (M : Γ) (i j : E), D.Peak x v M i j := by
  obtain ⟨i,_,ht⟩ := univ.exists_max_image (fun b => v (ir (ev (D.l b) x)))
    ⟨k, mem_univ k⟩
  have ht' := fun b => ht b (mem_univ b)
  have hl := hk.trans_le (ht' k)
  obtain ⟨j,hij,hj⟩ := h.two_peaks hp hl rfl ht'
  rcases h.crossed hi hij (small_sq (hx i) hl) (small_sq (hx j) (hl.trans_eq hj.symm))
    with h1|h2
  · exact ⟨_,i,j,h,hx,hi,hl,ht',hij,rfl,hj,h1⟩
  exact ⟨_,j,i,h,hx,hi,hl,ht',hij.symm,hj,rfl,h2⟩

end TruthMines.Results.Saari.Frame
