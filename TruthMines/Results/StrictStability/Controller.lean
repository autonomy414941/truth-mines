module

public import TruthMines.Results.StrictStability.Halving
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option

/-! A bounded-speed controller. Each edge reads a positive, bounded number
of symbols on each wire and only inspects the last symbol. The graph, wire
speeds and tests are independent of the input length M. The two external
flags come from a counter of period 2^M. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

def time (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => time s t + s (t+1)

def coord (s : ℕ → ℕ) (t : ℕ) : Z := time s t

theorem coord_succ (s : ℕ → ℕ) (t : ℕ) : coord s (t+1) = coord s t + s (t+1) := by
  simp [coord,time]

theorem coord_zero (s : ℕ → ℕ) : coord s 0 = 0 := by simp [coord,time]

theorem coord_linear (s r : ℕ → ℕ) (m t : ℕ) :
    coord (fun i => s i + m * r i) t = coord s t + m*coord r t := by
  induction t with
  | zero => simp [coord_zero]
  | succ t ih => rw [coord_succ, ih,coord_succ s,coord_succ r]; push_cast; ring

theorem coord_one : coord (fun _ => 1) = fun t : ℕ => (t:Z) := by
  funext t
  induction t with
  | zero => simp [coord_zero]
  | succ t ih => rw [coord_succ,ih]; simp

theorem coord_nonzero (s : ℕ → ℕ) (hs : ∀ t, 0 < s t) (t : ℕ) (ht : 0 < t) :
    coord s t ≠ 0 := by
  obtain _|t := t
  · omega
  · unfold coord
    exact_mod_cast (show time s (t+1) ≠ 0 by rw [time]; have := hs (t+1); omega)

structure Device (E I : Type) where
  src : E → Bool
  dst : E → Bool
  allow : E → Prop → Prop → Prop
  speed : E → I → ℕ
  out : E → I → Bool
  positive (e : E) (i : I) : 0 < speed e i

variable {E I : Type}

/-- Edge 0 is unused. The external flags are zero and odd respectively. -/
structure Path (D : Device E I) (M a : ℕ) (e : ℕ → E) : Prop where
  edge (t : ℕ) (ht : 0 < t) :
    D.allow (e t) (2^M ∣ a+t) (¬2 ∣ a+t)
  glue (t : ℕ) (ht : 0 < t) : D.src (e (t+1)) = D.dst (e t)
  clocks (i : I) : ∃ A : Clock, Reads A (coord (fun t => D.speed (e t) i))
    (fun t => D.out (e t) i)

def Device.Runs (D : Device E I) (M : ℕ) := ∃ a e, Path D M a e

variable {L : Type}

def slowStep (b : Bool) : ℕ := if b then 1 else 2
def rateStep (b : Bool) : ℕ := if b then 1 else 3

def toggle (b : Bool) (l : Lab L) (s : Bool) :=
  b ^^ (decide (l.1.val/2=1) ^^ (if l.1.val%2=0 then s else false))

theorem toggle_val (b : Bool) (l : Lab L) (s : Bool) (i : ℕ) (h : l.1=color i) :
    sgn (toggle b l s) =
      (-1:Z)^(i/2) * (if i%2=0 then sgn s else 1) * sgn b := by
  have hn : i/2=2*(i/4)+(i%4)/2 := by omega
  unfold toggle
  rw [h,hn,pow_add,pow_mul]
  simp only [color, show (-1:Z)^2=1 by norm_num, one_pow,one_mul,
    show i%4%2=i%2 by omega,sgn_xor]
  have hr : i%4/2=0 ∨ i%4/2=1 := by omega
  rcases hr with h₁|h₁ <;> split <;> simp [h₁] <;> ring

open scoped Classical

deriving instance Fintype for Face

set_option synthInstance.maxSize 1024 in
structure Edge (L : Type) where
  prev : Bool
  post : Bool
  x : Face (Lab L)
  y : Face (Lab L)
  z : Face (Lab L)
  p : Face (Lab L)
  deriving Fintype

abbrev Wire (L : Type) := Bool × Bool × Lane (Lab L)

variable [DecidableEq L]

def choice (e : Edge L) (i j : Bool) : Face (Lab L) :=
  if i then (if j then e.p else e.z) else (if j then e.y else e.x)

def speed (e : Edge L) (i j : Bool) : ℕ :=
  if j then slowStep e.x.sign else if i then rateStep e.prev else 1

omit [DecidableEq L] in
theorem speed_pos (e : Edge L) (i j : Bool) : 0 < speed e i j := by
  unfold speed slowStep rateStep
  split_ifs <;> decide

structure Permit (R : Rules L) (e : Edge L) (zero odd : Prop) : Prop where
  left : PairCheck R e.x e.y
  right : PairCheck R e.z e.p
  shared : e.p.sign=e.y.sign ∧ e.p.label=e.y.label
  half : halfCheck R e.x.label e.z.label
  pin : Pin R e.x.label zero odd
  state : e.post=toggle e.prev e.x.label e.x.sign

def controller (R : Rules L) : Device (Edge L) (Wire L) where
  src := Edge.prev
  dst := Edge.post
  allow := Permit R
  speed e i := speed e i.1 i.2.1 + slope i.2.2.1 * speed e i.1 (!i.2.1)
  out e i := (choice e i.1 i.2.1).out i.2.2
  positive _ _ := Nat.add_pos_left (speed_pos _ _ _) _

def traffic (e : ℕ → Edge L) (i j : Bool) := coord (fun t => speed (e t) i j)

theorem feed_iff (R : Rules L) (e : ℕ → Edge L) :
    (∀ i, ∃ A : Clock, Reads A (coord (fun t => (controller R).speed (e t) i))
      (fun t => (controller R).out (e t) i)) ↔
    ∀ i j : Bool, Feed (traffic e i j) (traffic e i (!j))
      (fun t => choice (e t) i j) := by
  have hc (i j : Bool) (k : Lane (Lab L)) :
      coord (fun t => (controller R).speed (e t) (i,j,k)) =
      (fun t => traffic e i j t + ↑(slope k.1)*traffic e i (!j) t) := by
    funext t
    exact coord_linear _ _ _ _
  constructor
  · intro h i j k
    have hh := h (i,j,k)
    rwa [hc] at hh
  · rintro h ⟨i,j,k⟩
    rw [hc]
    exact h i j k

end TruthMines.Results.StrictStability
