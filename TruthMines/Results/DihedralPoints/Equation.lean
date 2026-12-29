module

public import TruthMines.Results.DihedralPoints.Quadratic

/-!
# Signed solutions and norm bounds

The count is over the integer order. Including both signs makes the
archimedean condition a full ellipse after descent.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana QuadraticAlgebra Finset

noncomputable section

namespace DihedralPoints

variable (f : Form)

def pack (x y : ℤ) : O f := ⟨f.a * x,y⟩

lemma pack_injective {x y u v : ℤ} (h : pack f x y = pack f u v) : x = u ∧ y = v := by
  have ha : (f.a : ℤ) ≠ 0 := by exact_mod_cast f.ha.ne'
  exact ⟨mul_left_cancel₀ ha (congrArg re h : (f.a : ℤ) * x = f.a * u), congrArg im h⟩

lemma pack_norm (x y : ℤ) :
    N f (pack f x y) = f.a * (f.a * x.natAbs^2 + f.b * y.natAbs^2) := by
  simp only [N,disc,pack,Int.natAbs_mul,Int.natAbs_natCast]
  ring

structure Point (k : ℕ) (x y : ℤ) (z : ℕ) : Prop where
  pos : 0 < z
  eq : f.a * x.natAbs^2 + f.b * y.natAbs^2 = f.c * z^k
  prim : Nat.Coprime (f.a * x.natAbs^2) (f.b * y.natAbs^2)

def Signed (k : ℕ) (B : ℝ) (α : O f) : Prop :=
  ∃ (x y : ℤ) (z : ℕ), Point f k x y z ∧ ((f.c * z^k : ℕ) : ℝ) ≤ B ∧ pack f x y = α

variable {f} {x y : ℤ} {z k : ℕ} {B : ℝ} {α : O f}

lemma Point.norm (h : Point f k x y z) :
    N f (pack f x y) = f.a * f.c * z^k := by
  rw [pack_norm, h.eq,mul_assoc]

lemma Point.ne_zero (h : Point f k x y z) : pack f x y ≠ 0 := by
  have hp := h.norm
  have : 0 < f.a * f.c * z^k :=
    Nat.mul_pos (Nat.mul_pos f.ha f.hc) (pow_pos h.pos _)
  intro e
  rw [e] at hp
  have h0 : N f 0 = 0 := by simp [N]
  rw [h0] at hp
  exact this.ne hp

lemma Signed.ne_zero (h : Signed f k B α) : α ≠ 0 := by
  obtain ⟨x,y,z,h,_,rfl⟩ := h
  exact h.ne_zero

lemma Point.xy (h : Point f k x y z) : Nat.Coprime x.natAbs y.natAbs := by
  have dv (a b : ℕ) : b ∣ a * b^2 := by rw [sq]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  exact Nat.Coprime.of_dvd_right (dv _ _) (Nat.Coprime.of_dvd_left (dv _ _) h.prim)

lemma Point.yz (h : Point f k x y z) (hk : 0 < k) : Nat.Coprime y.natAbs z := by
  have e : Nat.Coprime (f.b * y.natAbs^2) (f.c * z^k) := by
    rw [← h.eq, Nat.coprime_add_self_right]
    exact h.prim.symm
  exact Nat.Coprime.of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ hk.ne') _)
    (Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) e)

lemma N_bounds {v : O f} {M : ℕ} (h : N f v ≤ M) :
    v.re.natAbs ≤ M ∧ v.im.natAbs ≤ M := by
  have ho : v.im.natAbs^2 ≤ disc f * v.im.natAbs^2 :=
    Nat.le_mul_of_pos_left _ (disc_pos f)
  unfold N at h
  constructor <;> nlinarith

variable (f)

def box (M : ℕ) : Finset (O f) :=
  ((Icc (-(M : ℤ)) M) ×ˢ (Icc (-(M : ℤ)) M)).image (fun t => ⟨t.1,t.2⟩)

lemma in_box {v : O f} {M : ℕ} (h : N f v ≤ M) : v ∈ box f M := by
  obtain ⟨hx,hy⟩ := N_bounds h
  exact mem_image.mpr ⟨(v.re,v.im),mem_product.mpr ⟨mem_Icc.mpr (by dsimp; omega),
    mem_Icc.mpr (by dsimp; omega)⟩, rfl⟩

lemma card_box (M : ℕ) : #(box f M) ≤ (2*M+1)^2 := by
  refine card_image_le.trans ?_
  rw [card_product, Int.card_Icc,sq]
  gcongr <;> omega

open scoped Classical in
def signed (k : ℕ) (B : ℝ) : Finset (O f) :=
  (box f (f.a * ⌊B⌋₊)).filter (Signed f k B)

@[simp] lemma mem_signed {α : O f} : α ∈ signed f k B ↔ Signed f k B α := by
  classical
  refine mem_filter.trans (and_iff_right_of_imp ?_)
  rintro ⟨x,y,z,h,hB,rfl⟩
  apply in_box
  rw [h.norm,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_floor hB)

end DihedralPoints
