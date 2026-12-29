module

public import TruthMines.Results.VacuumLens.Expansion
public import TruthMines.Results.WeylBlackLens.Reconstruction
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clearing linear factors in the moving height chart
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

open Polynomial

def Numerators (S : Finset ℝ) (D : ℝ → ℝ) (A : ℝ → Mat) : Prop :=
  ∀ i j, ∃ p : Polynomial ℝ, ∀ x ∉ S, D x * A x i j = p.eval x

namespace Numerators

variable {S : Finset ℝ} {D E : ℝ → ℝ} {A B : ℝ → Mat}

theorem constant (S : Finset ℝ) (M : Mat) :
    Numerators S (fun _ => 1) (fun _ => M) :=
  fun i j => ⟨C (M i j),fun _ _ => by simp⟩

theorem mul (ha : Numerators S D A) (hb : Numerators S E B) :
    Numerators S (fun x => D x * E x) (fun x => A x * B x) := by
  choose p hp using ha
  choose q hq using hb
  refine fun i j => ⟨∑ l, p i l * q l j,fun x hx => ?_⟩
  dsimp only
  rw [mul_apply,Finset.mul_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro l _
  rw [eval_mul,← hp _ _ _ hx,← hq _ _ _ hx]
  ring

theorem mul_one (ha : Numerators S D A) (hb : Numerators S (fun _ => 1) B) :
    Numerators S D (fun x => A x * B x) := by
  simpa only [_root_.mul_one] using ha.mul hb

def chart (d : End) (h : ℝ) : Polynomial ℝ :=
  match d with
  | .left => C h-X
  | .right => X

theorem chart_eval (d : End) (h x : ℝ) : (chart d h).eval x = d.height h x := by
  cases d <;> simp [chart,End.height]

theorem front (S : Finset ℝ) (d : End) (h i : ℝ) (j : Rod) :
    Numerators S (fun _ => 1) (fun x => j.X i (d.height h x)) := by
  intro a b
  refine ⟨C ((-1:Mat) a b) + (C (j.b i a) + (chart d h-C i)*C (j.c a))*C (j.n b),
    fun x _ => ?_⟩
  simp only [Rod.X,Matrix.add_apply,vecMulVec_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    eval_add,eval_sub,eval_mul,eval_C,chart_eval,_root_.one_mul]

theorem back (d : End) {e : Rods} {i : ℝ} (hi : i ∈ cuts e) (j : Rod) :
    Numerators (d.cuts e) (fun x => x-d.height e.h i) (fun x => j.back i (d.height e.h x)) := by
  intro a b
  refine ⟨(X-C (d.height e.h i)) * C ((-1:Mat) a b + j.c a * j.n b) +
    C (d.sign * j.b i a * j.n b),fun x hx => ?_⟩
  have hk : d.height e.h x ≠ i := fun he => hx ((d.locate e x).mp (he ▸ hi))
  have hn := sub_ne_zero.mpr hk
  have ht := d.separation e.h x (d.height e.h i)
  rw [End.height_twice] at ht
  simp only [Rod.back,Matrix.add_apply,vecMulVec_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    eval_add,eval_sub,eval_mul,eval_C,eval_X,← ht]
  field_simp
  ring

end Numerators

end

/-! ## Rationality for every finite chain, allowing a double pole at the horizon -/

section

open Polynomial

/-- Each end is put into its own outward height and angular order. -/
def spectral (c : Line) (e : Rods) (d : End) (x : ℝ) :=
  d.view (c.matrix d (cuts e) (d.height e.h x))

namespace Numerators

def extra (h i x : ℝ) := if h = 0 ∧ i = 0 then x else 1

def divisor (d : End) (h : ℝ) (T : Finset ℝ) (x : ℝ) :=
  ∏ i ∈ T, (x-d.height h i)*extra h i x

variable {w : Weyl} {c : Line} {e : Rods} {T : Finset ℝ} {i : ℝ}

theorem jump (d side : End) (h : Horizon w c e.h) (hi : i ∈ cuts e) :
    Numerators (d.cuts e) (extra e.h i) (fun x => c.collar.jump side i (d.height e.h x)) := by
  by_cases h₀ : i = 0
  · subst i
    rcases h.length.eq_or_lt with hh|hh
    · have hz : e.h = 0 := hh.symm
      have he (x : ℝ) : d.height e.h x = d.sign*x := by cases d <;> simp [End.height,End.sign,hz]
      intro a b
      refine ⟨X * C ((1:Mat) a b) - C (side.sign * d.sign * c.collar.difference a b),fun x hx => ?_⟩
      have hn : x ≠ 0 := by
        intro hf
        apply hx
        rw [← d.locate,he,hf,mul_zero]
        exact hi
      simp only [extra,hz,and_self,ite_eq_left,Collar.jump,Matrix.sub_apply,Matrix.smul_apply,
        smul_eq_mul,eval_sub,eval_mul,eval_X,eval_C]
      cases d <;> simp only [End.sign,End.height] <;> field_simp
      ring
    · unfold extra
      simpa [hh.ne',Collar.jump,(h.rod hh).2.2] using constant (d.cuts e) 1
  · unfold extra
    simpa [h₀,Collar.jump] using constant (d.cuts e) 1

theorem walk (d side : End) (h : Horizon w c e.h) (ht : T ⊆ cuts e) :
    Numerators (d.cuts e) (divisor d e.h T)
      (fun x => c.walk side T (d.height e.h x)) := by
  induction T using End.induction side with
  | h₀ =>
    simp only [Line.walk_empty]
    exact constant _ _
  | step i T ho ih =>
    have hn : i ∉ T := fun hh => End.not_before _ _ (ho i hh)
    obtain ⟨hi,hs⟩ := Finset.insert_subset_iff.mp ht
    have ha := (back d hi (c.beside side i)).mul (jump d side h hi)
    have hb := ha.mul_one (front (d.cuts e) d e.h i (c.beside side.other i))
    have he := hb.mul (ih hs)
    unfold divisor
    simp only [Finset.prod_insert hn,(Line.walk_add ho c _).1]
    exact he

theorem total (d : End) (e : Rods) (hz : 0 ∈ cuts e) (x : ℝ) :
    divisor d e.h (cuts e) x = (if e.h = 0 then x else 1) * ∏ i ∈ d.cuts e, (x-i) := by
  have hs : (∏ i ∈ cuts e, (x-d.height e.h i)) = ∏ i ∈ d.cuts e, (x-i) := by
    apply Finset.prod_bij' (fun i _ => d.height e.h i) (fun j _ => d.height e.h j)
    · exact fun _ hi => (d.locate' e _).mpr hi
    · exact fun _ hj => (d.locate e _).mpr hj
    · exact fun _ _ => d.height_twice _ _
    · exact fun _ _ => d.height_twice _ _
    · exact fun _ _ => rfl
  rw [divisor,Finset.prod_mul_distrib,hs,mul_comm]
  by_cases hh : e.h = 0
  · simp only [extra,hh,true_and,Finset.prod_ite_eq',ite_eq_left hz,↓reduceIte]
  · simp [extra,hh]

end Numerators

namespace Exterior

variable {w : Weyl} {c : Line} {e : Rods}

theorem rational (h : Exterior w c e) (d : End) (a b : Fin 3) :
    Clears (d.cuts e) e.h (fun x => spectral c e d x a b) := by
  have hg := Numerators.walk d d h.horizon (Finset.Subset.refl (cuts e))
  have ht := hg.mul_one (Numerators.constant _ (-J))
  obtain ⟨p,hp⟩ := ht (d.labels a) (d.labels b)
  refine ⟨p,fun x hx => ?_⟩
  rw [← hp x hx,Numerators.total d e h.regular.origin]
  simp only [spectral,End.view,Line.matrix,mul_neg,submatrix_apply]

end Exterior

end

/-! ## One-sided metric limits determine both spectral limits -/

open Polynomial

variable {a b : ℝ} {f : ℝ → ℝ}

theorem extend_limit {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] a)
    (hf : MeromorphicAt f a) (ht : Tendsto f l (𝓝 b)) : Tendsto f (𝓝[≠] a) (𝓝 b) := by
  have hn : 0 ≤ meromorphicOrderAt f a := by
    by_contra! h
    exact not_tendsto_atTop_of_tendsto_nhds ht.norm
      (tendsto_norm_atTop_iff_cobounded.mpr
        ((tendsto_cobounded_of_meromorphicOrderAt_neg h).mono_left hl))
  obtain ⟨c,hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hf hn
  rwa [tendsto_nhds_unique ht (hc.mono_left hl)]

theorem from_right (hf : MeromorphicAt f a) (ht : Tendsto f (𝓝[>] a) (𝓝 b)) :
    Tendsto f (𝓝[≠] a) (𝓝 b) := extend_limit (nhdsGT_le_nhdsNE a) hf ht

theorem from_left (hf : MeromorphicAt f a) (ht : Tendsto f (𝓝[<] a) (𝓝 b)) :
    Tendsto f (𝓝[≠] a) (𝓝 b) := extend_limit (nhdsLT_le_nhdsNE a) hf ht

theorem mero_const (b : ℝ) : MeromorphicAt (fun _ => b) a :=
  analyticAt_const.meromorphicAt

theorem mero_id (a : ℝ) : MeromorphicAt (fun x => x) a :=
  analyticAt_id.meromorphicAt

theorem mero_eval (p : Polynomial ℝ) (a : ℝ) :
    MeromorphicAt (fun x => p.eval x) a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.fun_add hq
  | monomial n b => simpa only [eval_monomial] using (mero_const b).fun_mul ((mero_id a).fun_pow n)

theorem mero_cleared {S : Finset ℝ} {h : ℝ} (hf : Clears S h f) (a : ℝ) :
    MeromorphicAt f a := by
  obtain ⟨p,hp⟩ := hf
  apply ((mero_eval p a).fun_div (mero_eval (Clears.mult h * Clears.divisor S) a)).congr
  filter_upwards [avoid_near S a,punctured_ne a 0] with x hx hne
  rw [eval_mul,Clears.mult_eval,Clears.eval_divisor,← hp x hx]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (by split <;> simp [hne]) (Clears.outside hx))

namespace Exterior
variable {w : Weyl} {c : Line} {e : Rods}

theorem mero (h : Exterior w c e) (d : End) (a : ℝ) (i j : Fin 3) :
    MeromorphicAt (fun x => spectral c e d x i j) a := mero_cleared (h.rational d i j) a

theorem mero_weighted_trace (h : Exterior w c e) (d : End) (a : ℝ) (W : Vec) :
    MeromorphicAt (fun x => ∑ j, W j * spectral c e d x j j) a :=
  MeromorphicAt.fun_sum (G := fun j x => W j * spectral c e d x j j)
    fun j _ => (mero_const _).fun_mul (h.mero d a j j)

end Exterior

end

end TruthMines.Results.WeylBlackLens
