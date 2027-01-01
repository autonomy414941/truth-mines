module

public import Mathlib.Topology.Sion
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import TruthMines.Core.Automata.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Fractional covers by cells of at most three points

The finite game has a state on one side and a nonempty cell on the
other. The payoff for a hit is the reciprocal of the price. After
rescaling, the state masses pay at most the price of every small set.
The cell weights certify that pulling back the cells by any common
word collects at least the initial total cost.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.FourRendezvous.Cover

variable {Q I α : Type*} [Fintype Q] [Fintype I]

private def simplex (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}

private lemma convex_simplex : Convex ℝ (simplex I) := by
  intro μ hμ ν hν a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hμ.1 i)) (mul_nonneg hb (hν.1 i)), ?_⟩
  simp [sum_add_distrib, ← Finset.mul_sum, hμ.2, hν.2, hab]

private lemma compact_simplex : IsCompact (simplex I) := by
  refine (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · change IsClosed ({p : I → ℝ | ∀ j, 0 ≤ p j} ∩ {p | ∑ j, p j = 1})
    refine IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  · rintro p ⟨hp, he⟩
    exact ⟨hp, fun j => (single_le_sum (f := p) (fun l _ => hp l)
      (mem_univ j)).trans he.le⟩

private lemma simplex_point [DecidableEq I] (x : I) : Pi.single x 1 ∈ simplex I := by
  refine ⟨fun j => ?_, by simp [Pi.single_apply]⟩
  simp only [Pi.single_apply]
  split <;> simp

/-- A finite game evaluated also at each pure strategy. -/
private lemma saddle [Nonempty Q] [Nonempty I] (r : I → Q → ℝ) :
    ∃ (p : Q → ℝ) (μ : I → ℝ) (v : ℝ), p ∈ simplex Q ∧ μ ∈ simplex I ∧
      (∀ i, ∑ x, p x * r i x ≤ v) ∧ ∀ x, v ≤ ∑ i, μ i * r i x := by
  classical
  let f (p : Q → ℝ) (μ : I → ℝ) := ∑ i, μ i * ∑ x, p x * r i x
  have hx (μ : I → ℝ) (_ : μ ∈ simplex I) : ConvexOn ℝ (simplex Q) (fun p => f p μ) := by
    refine ⟨convex_simplex, fun p _ q _ a b _ _ _ => le_of_eq ?_⟩
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      sum_add_distrib, ← Finset.mul_sum, mul_add]
    simp only [Finset.mul_sum]
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun x _ => by ring
  have hy (p : Q → ℝ) (_ : p ∈ simplex Q) : ConcaveOn ℝ (simplex I) (f p) := by
    refine ⟨convex_simplex, fun μ _ ν _ a b _ _ _ => le_of_eq ?_⟩
    simp [f, add_mul, mul_assoc, sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨p,hp,μ,hμ,h⟩ := Sion.exists_isSaddlePointOn (f := f)
    (show (simplex Q).Nonempty from ⟨_, simplex_point (Classical.arbitrary Q)⟩)
    convex_simplex compact_simplex
    (fun y _ => (show Continuous (fun x => f x y) by unfold f; fun_prop).continuousOn.lowerSemicontinuousOn)
    (fun y hy' => (hx y hy').quasiconvexOn)
    convex_simplex ⟨_, simplex_point (Classical.arbitrary I)⟩ compact_simplex
    (fun x _ => (show Continuous (f x) by unfold f; fun_prop).continuousOn.upperSemicontinuousOn)
    (fun x hx' => (hy x hx').quasiconcaveOn)
  exact ⟨p,μ,f p μ,hp,hμ,
    fun i => by simpa [f,Pi.single_apply,ite_mul] using h p hp _ (simplex_point i),
    fun x => by simpa [f,Pi.single_apply,ite_mul] using h _ (simplex_point x) μ hμ⟩

abbrev Idx (Q : Type*) := Q × Q × Q
noncomputable def load (p : Q → ℝ) (F : Finset Q) := ∑ x ∈ F, p x

variable [DecidableEq Q] {L : ℝ} {cost : Finset Q → ℝ}

def Eligible (L : ℝ) (cost : Finset Q → ℝ) (F : Finset Q) :=
  F.Nonempty ∧ F.card ≤ 3 ∧ cost F < 3*L

structure Prices (L : ℝ) (cost : Finset Q → ℝ) : Prop where
  pos : 0 < L
  base : ∀ F, F.Nonempty → L ≤ cost F
  empty : cost ∅ = 0
  cheap : ∀ x : Q, ∃ F, x ∈ F ∧ F.card ≤ 3 ∧ cost F = L

/-- The two strategies, with dual weights scaled to total cost `L`. -/
structure Book (L : ℝ) (cost : Finset Q → ℝ) where
  prices : Prices L cost
  cell : Idx Q → Finset Q
  valid : ∀ i, Eligible L cost (cell i)
  p : Q → ℝ
  pos : ∀ x, 0 ≤ p x
  le : ∀ x, p x ≤ L
  budget : ∀ F, F.card ≤ 3 → load p F ≤ cost F
  wt : Idx Q → ℝ
  nonneg : ∀ i, 0 ≤ wt i
  total : ∑ i, wt i * cost (cell i) = L
  lower : ∀ f : Q → Q, L ≤ ∑ i, wt i * ∑ x, if f x ∈ cell i then p x else 0

omit [Fintype Q] in
private lemma repr_cell {F : Finset Q} (h : F.Nonempty) (hf : F.card ≤ 3) :
    ∃ x y z, F = {x,y,z} := by
  have := card_pos.mpr h
  rcases show F.card = 1 ∨ F.card = 2 ∨ F.card = 3 by omega with h1|h2|h3
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h1
    exact ⟨x,x,x,by simp⟩
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h2
    exact ⟨x,y,y,by simp⟩
  · obtain ⟨x,y,z,_,_,_,he⟩ := card_eq_three.mp h3
    exact ⟨x,y,z,he⟩

omit [Fintype Q] in
private lemma list_cells [Nonempty Q] (h : Prices L cost) :
    ∃ g : Idx Q → Finset Q, (∀ i, Eligible L cost (g i)) ∧
      ∀ F, Eligible L cost F → ∃ i, g i = F := by
  classical
  obtain ⟨S,hx,hs,he⟩ := h.cheap (Classical.arbitrary Q)
  have hv : Eligible L cost S := ⟨⟨_,hx⟩,hs,by linarith [h.pos]⟩
  let G (i : Idx Q) : Finset Q := {i.1,i.2.1,i.2.2}
  let g (i : Idx Q) := if Eligible L cost (G i) then G i else S
  refine ⟨g,fun i => ?_,fun F hF => ?_⟩
  · unfold g; split <;> assumption
  · obtain ⟨x,y,z,rfl⟩ := repr_cell hF.1 hF.2.1
    exact ⟨(x,y,z),ite_eq_left hF⟩

lemma book_exists [Nonempty Q] (h : Prices L cost) : Nonempty (Book L cost) := by
  classical
  obtain ⟨g,hg,hall⟩ := list_cells h
  let r (i : Idx Q) (x : Q) : ℝ := if x ∈ g i then (cost (g i))⁻¹ else 0
  obtain ⟨p,μ,v,hp,hm,hl,hr⟩ := saddle r
  have hc (i : Idx Q) : 0 < cost (g i) := h.pos.trans_le (h.base _ (hg i).1)
  have hload (F : Finset Q) (hF : Eligible L cost F) : load p F ≤ v * cost F := by
    obtain ⟨i,rfl⟩ := hall _ hF
    have he : ∑ x, p x * r i x = load p (g i) / cost (g i) := by
      simp only [r,load,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,
        div_eq_mul_inv, sum_mul]
    exact (div_le_iff₀ (hc _)).mp (he ▸ hl i)
  have hpoint (x : Q) : p x ≤ v * L := by
    obtain ⟨F,hx,hf,hcost⟩ := h.cheap x
    have hv := hload F ⟨⟨x,hx⟩,hf,by linarith [h.pos]⟩
    rw [hcost] at hv
    exact (single_le_sum (f := p) (fun j _ => hp.1 j) hx).trans hv
  have hv : 0 < v := by
    by_contra! hle
    have ht := sum_nonpos (s := univ) (f := p) fun x _ =>
      (hpoint x).trans (mul_nonpos_of_nonpos_of_nonneg hle h.pos.le)
    linarith [hp.2]
  let z (x : Q) := p x / v
  let wt (i : Idx Q) := L * μ i / cost (g i)
  have hz (x : Q) : 0 ≤ z x := div_nonneg (hp.1 x) hv.le
  have hbound (x : Q) : z x ≤ L := (div_le_iff₀ hv).mpr (by rw [mul_comm]; exact hpoint x)
  have hzsum (F : Finset Q) : load z F = load p F / v := by
    simp [load,z,div_eq_mul_inv,sum_mul]
  have hw (i : Idx Q) : 0 ≤ wt i :=
    div_nonneg (mul_nonneg h.pos.le (hm.1 i)) (hc i).le
  refine ⟨⟨h,g,hg,z,hz,hbound,?_,wt,hw,?_,?_⟩⟩
  · intro F hF
    by_cases h0 : F.Nonempty
    · by_cases hb : cost F < 3*L
      · rw [hzsum,div_le_iff₀ hv, mul_comm]
        exact hload F ⟨h0,hF,hb⟩
      · have ht := sum_le_sum (s := F) (fun x _ => hbound x)
        rw [sum_const,nsmul_eq_mul] at ht
        exact ht.trans ((mul_le_mul_of_nonneg_right
          (show (F.card : ℝ) ≤ 3 by exact_mod_cast hF) h.pos.le).trans (not_lt.mp hb))
    · rw [not_nonempty_iff_eq_empty.mp h0,h.empty]; simp [load]
  · have eq (i : Idx Q) : wt i * cost (g i) = L * μ i := div_mul_cancel₀ _ (hc i).ne'
    simp_rw [eq]
    rw [← Finset.mul_sum,hm.2,mul_one]
  · intro f
    have hz1 : ∑ x, z x * (L * v) = L := by
      have hh := hzsum univ
      rw [← sum_mul]
      unfold load at hh
      rw [hh,hp.2]; field_simp
    calc
      L = ∑ x, z x * (L * v) := hz1.symm
      _ ≤ ∑ x, z x * (L * ∑ i, μ i * r i (f x)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hr _) h.pos.le) (hz x)
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
        by_cases hx : f x ∈ g i <;> simp [r,hx,wt,div_eq_mul_inv]; ring

namespace Book
variable (B : Book L cost)
include B

lemma mass : ∑ i, B.wt i ≤ 1 := by
  have ht := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (B.prices.base _ (B.valid i).1) (B.nonneg i))
  rw [← sum_mul, B.total] at ht
  exact le_of_mul_le_mul_right (ht.trans (one_mul L).symm.le) B.prices.pos

lemma heavy [Nonempty Q] : ∃ i, 1 ≤ 3 * (Fintype.card Q : ℝ)^3 * B.wt i := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image B.wt univ_nonempty
  have hle : L ≤ ∑ _ : Idx Q, B.wt i * (3*L) := by
    refine B.total.ge.trans (sum_le_sum fun j _ => ?_)
    exact mul_le_mul (hi j (mem_univ _)) (B.valid j).2.2.le
      (B.prices.pos.le.trans (B.prices.base _ (B.valid j).1)) (B.nonneg i)
  simp only [sum_const,card_univ,Idx,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul] at hle
  refine ⟨i,le_of_mul_le_mul_right ?_ B.prices.pos⟩
  linarith only [hle]

lemma pull_lower (A : Automaton Q α) (v : List α) :
    L ≤ ∑ i, B.wt i * load B.p (A.preimage (B.cell i) v) := by
  simpa only [load,Automaton.preimage,sum_filter] using B.lower (fun x => A.eval x v)

end Book
end TruthMines.Results.FourRendezvous.Cover
