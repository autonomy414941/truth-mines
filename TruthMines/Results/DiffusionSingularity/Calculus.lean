module

public import TruthMines.Results.DiffusionSingularity.Cone

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

/-! Use independent coordinates. On the curve these will be
Z = s/D, D = s + 1 - cos x, and T = D^α, where s is the time to blowup.
The parameter n is fixed when differentiating. -/

def order (n : ℕ) := n + 1000000

def exponent (n : ℕ) : ℝ := (order n : ℝ)⁻¹

theorem order_ge (n : ℕ) : 1000000 ≤ order n := by unfold order; omega

theorem exponent_pos (n : ℕ) : 0 < exponent n :=
  inv_pos.mpr (by exact_mod_cast show 0 < order n by have := order_ge n; omega)

theorem exponent_le (n : ℕ) : exponent n ≤ 1/1000000 := by
  rw [exponent, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast order_ge n)

structure Coord where
  n : ℕ
  z : ℝ
  v : ℝ
  w : ℝ

abbrev R := Coord → ℝ
def a : R := fun p => exponent p.n
def z : R := Coord.z
def v : R := Coord.v
def w : R := Coord.w
def gap : R := 1-z
def h : R := v*gap
def c : R := 1-h
def b : R := gap*(C 2-h)

/-- Polynomial expressions in the normalized variables. -/
inductive Form where
  | K (k : ℝ)
  | A | Z | V | W
  | plus (p q : Form)
  | minus (p q : Form)
  | times (p q : Form)

namespace Form
instance : Add Form := ⟨plus⟩
instance : Sub Form := ⟨minus⟩
instance : Mul Form := ⟨times⟩

def val : Form → R
  | K k => C k
  | A => a
  | Z => z
  | V => v
  | W => w
  | plus p q => val p + val q
  | minus p q => val p - val q
  | times p q => val p * val q

/-- Two derivations on the auxiliary polynomial algebra.
The first is D ∂D at fixed s, the second is D ∂s at fixed D. -/
def der (i : Bool) : Form → Form
  | K _ | A => K 0
  | Z => if i then K 1 else K 0 - Z
  | V => if i then K 0 else V
  | W => if i then K 0 else A*W
  | plus p q => der i p + der i q
  | minus p q => der i p - der i q
  | times p q => der i p * q + p * der i q

@[simp] theorem val_add (p q : Form) : (p+q).val = p.val + q.val := rfl
@[simp] theorem val_sub (p q : Form) : (p-q).val = p.val - q.val := rfl
@[simp] theorem val_mul (p q : Form) : (p*q).val = p.val * q.val := rfl
@[simp] theorem val_K (k : ℝ) : (K k).val = C k := rfl
@[simp] theorem val_A : A.val = a := rfl
@[simp] theorem val_Z : Z.val = z := rfl
@[simp] theorem val_V : V.val = v := rfl
@[simp] theorem val_W : W.val = w := rfl

theorem der_add (i : Bool) (p q : Form) : der i (p+q) = der i p + der i q := rfl
theorem der_sub (i : Bool) (p q : Form) : der i (p-q) = der i p - der i q := rfl
theorem der_mul (i : Bool) (p q : Form) :
    der i (p*q) = der i p * q + p * der i q := rfl
theorem der_K (i : Bool) (k : ℝ) : der i (K k) = K 0 := rfl
theorem der_A (i : Bool) : der i A = K 0 := rfl
theorem der_Z : der false Z = K 0 - Z := rfl
theorem der_SZ : der true Z = K 1 := rfl
theorem der_V : der false V = V := rfl
theorem der_SV : der true V = K 0 := rfl
theorem der_W : der false W = A*W := rfl
theorem der_SW : der true W = K 0 := rfl

/-- Euler derivative of the unnormalized profile, divided by D^(-α). -/
def slope (p : Form) := der false p - A*p

/-- Derivatives of D^(-α) p, in units of D^(-1-α). -/
def time (p : Form) : R := 0 - (p.slope.val + (der true p).val)
def lap (p : Form) : R := c*p.slope.val + b*(p.slope.slope.val - p.slope.val)
def residual (p : Form) (d : ℝ) : R := p.time - C d*p.lap

theorem time_add (p q : Form) : (p+q).time = p.time + q.time := by
  simp only [time, slope, der_add, val_add, val_mul, val_sub]
  ring

theorem time_sub (p q : Form) : (p-q).time = p.time - q.time := by
  simp only [time, slope, der_sub, val_mul, val_sub]
  ring

theorem time_scale (k : ℝ) (p : Form) : (K k*p).time = C k*p.time := by
  simp only [time, slope, der_mul, der_K, val_add, val_mul, val_sub, val_K, c_zero]
  ring

theorem lap_add (p q : Form) : (p+q).lap = p.lap + q.lap := by
  simp only [lap, slope, der_sub, der_add, der_mul, val_add, val_mul, val_sub]
  ring

theorem lap_sub (p q : Form) : (p-q).lap = p.lap - q.lap := by
  simp only [lap, slope, der_sub, der_mul, val_add, val_mul, val_sub]
  ring

theorem lap_scale (k : ℝ) (p : Form) : (K k*p).lap = C k*p.lap := by
  simp only [lap, slope, der_sub, der_add, der_mul, der_K, val_add, val_mul, val_sub, val_K, c_zero]
  ring

theorem residual_add (p q : Form) (d : ℝ) :
    (p+q).residual d = p.residual d + q.residual d := by
  unfold residual
  rw [time_add,lap_add]
  ring

theorem residual_sub (p q : Form) (d : ℝ) :
    (p-q).residual d = p.residual d - q.residual d := by
  unfold residual
  rw [time_sub,lap_sub]
  ring

theorem residual_scale (k : ℝ) (p : Form) (d : ℝ) :
    (K k*p).residual d = C k*p.residual d := by
  unfold residual
  rw [time_scale,lap_scale]
  ring

end Form

end TruthMines.Results.DiffusionSingularity
