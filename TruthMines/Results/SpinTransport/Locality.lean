module

public import TruthMines.Results.SpinTransport.Linked

/-!
# A comparison inequality for the local evolution equations

A word of length `k` has a time derivative made of at most `4k` signed
words of length `k+1`. Its spatial support grows by at most one site
on either side, with identical coefficients in the two volumes.
-/

open Matrix
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport

variable {n n' p p' m k : ℕ} {A : Chain n} {B : Chain n'}

def JointlyAdditive (D : Chain n → Chain n' → ℝ) : Prop :=
  ∀ X Y Z W, D (X+Y) (Z+W) = D X Z + D Y W

private lemma joint_sub {D : Chain n → Chain n' → ℝ} (hd : JointlyAdditive D)
    (X Y : Chain n) (Z W : Chain n') :
    |D (X-Y) (Z-W)| ≤ |D X Z| + |D Y W| := by
  have he := hd (X-Y) Y (Z-W) W
  rw [sub_add_cancel, sub_add_cancel] at he
  rw [eq_sub_of_add_eq he.symm]
  exact abs_sub _ _

private lemma atom_estimate (a : Axis) {i : ℕ} (hi : i < m)
    (hn : p+(m+2) ≤ n) (hn' : p'+(m+2) ≤ n')
    (D : Chain n → Chain n' → ℝ) (hd : JointlyAdditive D)
    {L : ℝ} (hh : ∀ X Y, Linked n n' p p' (m+2) 2 X Y → |D X Y| ≤ L) :
    |D (rate (generator n) (spin n a (p+1+i)))
      (rate (generator n') (spin n' a (p'+1+i)))| ≤ 4*L := by
  have hc (j : ℕ) (hj : j+1 < m+2) : |D (current n a (p+j)) (current n' a (p'+j))| ≤ 2*L := by
    rw [current, current, Nat.add_assoc p j 1, Nat.add_assoc p' j 1, two_mul]
    refine (joint_sub hd _ _ _ _).trans (add_le_add (hh _ _ ?_) (hh _ _ ?_))
    · exact .join (.atom _ _ (by omega)) (.atom _ _ hj)
    · exact .join (.atom _ _ (by omega)) (.atom _ _ hj)
  rw [show p+1+i = p+i+1 by omega, show p'+1+i = p'+i+1 by omega,
    continuity_eq a (by omega), continuity_eq a (by omega),
    Nat.add_assoc p i 1, Nat.add_assoc p' i 1]
  exact (joint_sub hd _ _ _ _).trans ((add_le_add (hc i (by omega)) (hc (i+1) (by omega))).trans_eq (by ring))

theorem Linked.estimate (h : Linked n n' (p+1) (p'+1) m k A B)
    (hn : p+(m+2) ≤ n) (hn' : p'+(m+2) ≤ n')
    (D : Chain n → Chain n' → ℝ) (hd : JointlyAdditive D)
    {L : ℝ} (hh : ∀ X Y, Linked n n' p p' (m+2) (k+1) X Y → |D X Y| ≤ L) :
    |D (rate (generator n) A) (rate (generator n') B)| ≤ 4*k*L := by
  induction h generalizing D with
  | atom a i hi => simpa only [Nat.cast_one, mul_one] using atom_estimate a hi hn hn' D hd hh
  | @join k l A B C E h h' ih ih' =>
    have h₁ := ih (fun X Y => D (X*C) (Y*E))
      (by intro X Y Z W; simp only [add_mul, hd _ _ _ _])
      (by
        intro X Y hxy
        exact hh _ _ (by rw [show k+l+1 = k+1+l by omega]; exact .join hxy h'.grow))
    have h₂ := ih' (fun X Y => D (A*X) (B*Y))
      (by intro X Y Z W; simp only [mul_add, hd _ _ _ _])
      (by
        intro X Y hxy
        exact hh _ _ (by rw [Nat.add_assoc k l 1]; exact .join h.grow hxy))
    rw [rate_mul, rate_mul, hd, Nat.cast_add]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end TruthMines.Results.SpinTransport
