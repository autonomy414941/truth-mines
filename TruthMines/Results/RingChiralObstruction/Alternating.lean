module

public import TruthMines.Results.RingChiralObstruction.Gap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Filter VectorField
open scoped ContDiff Topology

namespace TruthMines.Results.RingChiralObstruction

open Real
open scoped RealInnerProductSpace

namespace Frame

variable (F : Frame) {x : E}

lemma G_add (hx : x ∈ U) (a b c : V) :
    F.G a (b+c) x = F.G a b x + F.G a c x := by
  have d : F.dir (b+c) = F.dir b + F.dir c := funext fun _ => map_add _ _ _
  unfold G
  rw [d,lieBracket_add_right (F.dir_diff hx b) (F.dir_diff hx c),map_add]

lemma G_swap (a b : V) (x : E) : F.G a b x = -F.G b a x := by
  unfold G
  rw [lieBracket_swap, map_neg]

private lemma axes_zero (f : V → V) (add : ∀ a b, f (a+b) = f a + f b)
    (smul : ∀ s : ℝ, ∀ a, f (s • a) = s • f a) (z : ∀ i, f (basisV i) = 0)
    (v : V) : f v = 0 := by
  have e : v = v 0 • basisV 0 + v 1 • basisV 1 + v 2 • basisV 2 := by
    ext i
    fin_cases i <;> simp [basisV]
  rw [e,add,add,smul,smul,smul,z,z,z]
  simp

/-- In three dimensions an alternating bracket whose metric contraction
is alternating in all three arguments is scalar in an oriented frame. -/
theorem scalar_of_skew (hx : x ∈ U) (h : ∀ a b, ⟪b,F.G a b x⟫ = 0) :
    F.ScalarAt x := by
  let S := fun a b => F.G a b x - F.coefficient x • cross a b
  have opp (a b : V) : S a b = -S b a := by
    have e : cross a b = -cross b a := by
      unfold cross
      rw [← cross_anticomm b.ofLp a.ofLp,WithLp.toLp_neg]
    unfold S
    rw [F.G_swap a b, e]
    module
  have add (a b c : V) : S a (b+c) = S a b + S a c := by
    unfold S
    rw [F.G_add hx,cross_add]
    module
  have smul (a : V) (s : ℝ) (b : V) : S a (s • b) = s • S a b := by
    have d := F.G_scale hx a b 1 s
    rw [one_smul,one_smul] at d
    unfold S
    rw [d,cross_scale]
    module
  have skew (a b : V) : ⟪b,S a b⟫ = 0 := by
    simp [S,inner_sub_right,real_inner_smul_right,h]
  have cyc (a b c : V) : ⟪c,S a b⟫ = ⟪b,S c a⟫ := by
    have e := skew a (b+c)
    rw [add,inner_add_left,inner_add_right,inner_add_right,skew,skew] at e
    rw [opp c a, inner_neg_right]
    linarith
  let i := basisV 0
  let j := basisV 1
  let k := basisV 2
  have t : ⟪k,S i j⟫ = 0 := by
    simp [S,i,j,k,inner_sub_right,real_inner_smul_right,coefficient,vdot,basisV,
      cross,cross_apply,dotProduct]
  have t' := (cyc i j k).symm.trans t
  have t'' := (cyc k i j).symm.trans t'
  have rep (a b : V) : ⟪a,S a b⟫ = 0 := by rw [opp,inner_neg_right,skew,neg_zero]
  have test (a b c : V) (p : ⟪c,S a b⟫ = 0) (q : ∀ l, basisV l = a ∨
      basisV l = b ∨ basisV l = c) : S a b = 0 := by
    ext l
    have z : ⟪basisV l,S a b⟫ = 0 := by
      rcases q l with e|e|e
      · rw [e,rep]
      · rw [e,skew]
      · rw [e,p]
    simpa [vdot,basisV] using z
  have ij := test i j k t (by intro l; fin_cases l <;> simp [i,j,k])
  have ki := test k i j t' (by intro l; fin_cases l <;> simp [i,j,k])
  have jk := test j k i t'' (by intro l; fin_cases l <;> simp [i,j,k])
  have self (a : V) : S a a = 0 := by simp [S,G]
  have e (l m) : S (basisV l) (basisV m) = 0 := by
    have ji := (opp j i).trans (by rw [ij,neg_zero] : -S i j = 0)
    have ik := (opp i k).trans (by rw [ki,neg_zero] : -S k i = 0)
    have kj := (opp k j).trans (by rw [jk,neg_zero] : -S j k = 0)
    dsimp [i,j,k] at ij ji ki ik jk kj
    fin_cases l <;> fin_cases m <;> simp [self,ij,ji,ki,ik,jk,kj]
  refine ⟨F.coefficient x, fun a b => sub_eq_zero.mp ?_⟩
  change S a b = 0
  apply axes_zero (S a) (add a) (smul a) _ b
  intro l
  rw [opp,axes_zero _ (add (basisV l)) (smul _) (e l),neg_zero]

/-- Orthogonalizing the second argument can only increase the violation
after normalizing it back to unit length. -/
theorem orthogonal (hx : x ∈ U) (c : ℝ) {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : |c| / 48 < ‖F.G a b x + (2*c) • cross a b‖) :
    ∃ v : V, ‖v‖ = 1 ∧ ⟪a,v⟫ = 0 ∧ |c| / 48 < ‖F.G a v x + (2*c) • cross a v‖ := by
  obtain ⟨r,d,o,e⟩ := perp_split ha b
  obtain ⟨v,hv,ev⟩ := normalize_any d
  have op : ⟪r • a,d⟫ = 0 := by rw [real_inner_smul_left,o,mul_zero]
  have low : ‖d‖ ≤ 1 := by
    have p := pyth op
    rw [← e,hb] at p
    nlinarith [sq_nonneg ‖r • a‖]
  have u (s : ℝ) (w : V) : F.G a (s • w) x = s • F.G a w x := by
    simpa using F.G_scale hx a w 1 s
  have z : F.G a a x = 0 := by simp [G]
  have p : F.G a b x + (2*c) • cross a b =
      ‖d‖ • (F.G a v x + (2*c) • cross a v) := by
    rw [e,F.G_add hx,u,z,cross_add,cross_scale,cross_same]
    conv_lhs => rw [ev,u,cross_scale]
    module
  rw [p,norm_smul,Real.norm_of_nonneg (norm_nonneg _)] at h
  have nn : ‖d‖ ≠ 0 := by
    intro l
    rw [l,zero_mul] at h
    exact (by positivity : 0 ≤ |c|/48).not_gt h
  rw [ev,real_inner_smul_right] at o
  exact ⟨v,hv,(mul_eq_zero.mp o).resolve_left nn,h.trans_le
    (mul_le_of_le_one_left (norm_nonneg _) low)⟩

end Frame

end TruthMines.Results.RingChiralObstruction
