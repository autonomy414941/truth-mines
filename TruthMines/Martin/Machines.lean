module

public import TruthMines.Martin.Children
public import TruthMines.Martin.Oracle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Primitive recursive tapes for the affine generators and child maps -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


def machine (f : Tape → ℕ → Letter) (w : Tape) :=
  (List.range w.length).map (f w)

theorem machine_pr {f : Tape → ℕ → Letter} (hf : Primrec₂ f) : Primrec (machine f) :=
  Primrec.list_map (Primrec.list_range.comp Primrec.list_length) hf

theorem machine_below {x y : X} {f : Tape → ℕ → Letter} (hf : Primrec₂ f)
    (h : ∀ n k, k < n → f (read x n) k = col y k) : Below y x := by
  have he (n : ℕ) : machine f (read x n) = read y n := by
    rw [machine,read_length]
    exact List.map_congr_left fun k hk => h n k (List.mem_range.mp hk)
  refine ⟨⟨machine f,machine_pr hf⟩,?_⟩
  constructor
  · intro n; simp only [he,read_length]
  · simp only [he,read_length]; exact tendsto_id

def adjust (i : Row) (d : Letter × Bit) : Letter :=
  fun l => if l = i then d.1 l + d.2 else d.1 l

def addend (j : Row) (b : Bool) (r : ℕ) (w : Tape) (k : ℕ) : Bit :=
  if k < r then 0 else
    if b then w.getD (k-r) 0 j else if k = r then 1 else 0

theorem addend_pr (j : Row) (b : Bool) (r : ℕ) : Primrec₂ (addend j b r) := by
  apply Primrec.to₂ (f:=Function.uncurry (addend j b r))
  unfold Function.uncurry addend
  apply Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const r)) (Primrec.const _)
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const r)) (Primrec.const 1) (Primrec.const 0)
  · simp only [ite_true]
    exact (finite_pr (fun v : Letter => v j)).comp
      ((Primrec.list_getD 0).comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd (Primrec.const r)))

theorem addend_read (j : Row) (b : Bool) (r : ℕ) (x : X) {n k : ℕ} (h : k < n) :
    addend j b r (read x n) k = shift r (source b (x j)) k := by
  by_cases hu : k < r
  · simp [addend,shift,hu,not_le.mpr hu]
  · cases b
    · simp [addend,shift,hu,not_lt.mp hu,source,monomial,show k-r = 0 ↔ k = r by omega]
    · simp only [addend,shift,hu,ite_false,not_lt.mp hu,ite_true,source]
      rw [read_getD _ (by omega)]
      rfl

theorem gen_below (i j : Row) (b : Bool) (r : Fin 5) (x : X) : Below (gen i j b r x) x := by
  let f (w : Tape) (k : ℕ) := adjust i (w.getD k 0,addend j b r.val w k)
  have hf : Primrec₂ f := ((finite_pr (adjust i)).comp
    (((Primrec.list_getD 0).comp Primrec.fst Primrec.snd).pair
      ((addend_pr j b r.val).comp Primrec.fst Primrec.snd))).to₂
  apply machine_below hf
  intro n k hk
  unfold f
  rw [read_getD x hk, addend_read j b r.val x hk]
  funext l
  by_cases h : l = i <;> simp [col,adjust,gen,rowOp,h]

theorem gen_degree {i j : Row} (h : i ≠ j) (b : Bool) (r : Fin 5) (x : X) :
    SameDegree (gen i j b r x) x := by
  refine ⟨gen_below _ _ _ _ _,?_⟩
  have hh := gen_below i j b r (gen i j b r x)
  rwa [gen_inv h b r x] at hh

theorem act_degree (s : Step) (x : X) : SameDegree (act s x) x := by
  rcases s with _|(_|⟨i,b,r⟩)
  · exact same_equivalence.refl _
  · exact gen_degree (by decide : (none : Row) ≠ port) _ _ _
  · rw [act]
    exact gen_degree (by simp) _ _ _

theorem walk_degree (k : ℕ) (s : Path k) (x : X) : SameDegree (walk act k s x) x := by
  induction k generalizing x with
  | zero => exact same_equivalence.refl _
  | succ k ih => exact (ih (Fin.tail s) _).trans (act_degree _ _)

theorem read_succ (x : X) (n : ℕ) :
    read x (n+1) = col x 0 :: read (dropCol x) n := by
  simp only [read,List.range_succ_eq_map,List.map_cons,List.map_map]
  rfl

theorem drop_degree (x : X) : SameDegree (dropCol x) x := by
  constructor
  · refine ⟨⟨List.tail,Primrec.list_tail⟩,?_⟩
    constructor
    · rintro (_|n)
      · rfl
      · simp [read_succ]
    · apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (b+1)] with n hn
      simp only [List.length_tail,read_length]
      omega
  · refine ⟨⟨fun w => col x 0 :: w,Primrec.list_cons.comp (Primrec.const _) Primrec.id⟩,?_⟩
    constructor
    · intro n
      simp [read_succ]
    · apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop b] with n hn
      simp [hn.trans (Nat.le_succ n)]

theorem child_degree (k : ℕ) (s : Path k) (x : X) : SameDegree (child k s x) x :=
  (drop_degree _).trans (walk_degree k s x)

end TruthMines.Martin
