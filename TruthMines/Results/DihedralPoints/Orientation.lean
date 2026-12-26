module

public import TruthMines.Results.DihedralPoints.Factor

/-!
# Signed coordinates and residue classes in the ellipse
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana QuadraticAlgebra Finset

noncomputable section

namespace DihedralPoints

variable (f : Form)

def shape : Form := ⟨1,disc f,1,by decide,disc_pos f,by decide⟩

def orient (b : Signs) (w : ℕ × ℕ) : O f :=
  ⟨TruthMines.Core.NumberTheory.Campana.signed b.1 w.1,
    TruthMines.Core.NumberTheory.Campana.signed b.2 w.2⟩

def pair (v : O f) := (v.re.natAbs,v.im.natAbs)

def sector (v : O f) : Signs := (decide (v.re < 0),decide (v.im < 0))

lemma pair_orient (b : Signs) (w : ℕ × ℕ) : pair f (orient f b w) = w := by
  simp [pair,orient,abs_signed]

lemma orient_pair (v : O f) : orient f (sector f v) (pair f v) = v := by
  simp [orient,pair,sector,signed_abs]

lemma orient_N (b : Signs) (w : ℕ × ℕ) :
    N f (orient f b w) = (shape f).quad w.1 w.2 := by
  simp [N,shape,Form.quad,orient,abs_signed]

lemma orient_primitive (b : Signs) (w : ℕ × ℕ) :
    Primitive (orient f b w) ↔ Nat.Coprime w.1 w.2 := by
  simp [Primitive,orient,abs_signed]

lemma regular_pair (v : O f) :
    Regular v ↔ 0 < (pair f v).1 ∧ 0 < (pair f v).2 := by
  simp [Regular,pair,Int.natAbs_pos]

lemma orient_regular (b : Signs) (w : ℕ × ℕ) :
    Regular (orient f b w) ↔ 0 < w.1 ∧ 0 < w.2 := by
  rw [regular_pair,pair_orient]

lemma orient_inj {b c : Signs} {u w : ℕ × ℕ} (hu : 0 < u.1 ∧ 0 < u.2)
    (h : orient f b u = orient f c w) : b = c ∧ u = w := by
  have he := congrArg (pair f) h
  rw [pair_orient,pair_orient] at he
  subst w
  exact ⟨Prod.ext (signed_inj hu.1 (congrArg re h)) (signed_inj hu.2 (congrArg im h)),rfl⟩

lemma signed_dvd {m x y : ℕ} (b : Bool) (h : (x : ZMod m) = y) :
    m ∣ (TruthMines.Core.NumberTheory.Campana.signed b x -
      TruthMines.Core.NumberTheory.Campana.signed b y).natAbs := by
  rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  cases b <;> simp [TruthMines.Core.NumberTheory.Campana.signed,h]

lemma orient_mod {m : ℕ} {u w : ℕ × ℕ} (b : Signs) (h : residue m u = residue m w) :
    (m : O f) ∣ orient f b u - orient f b w := by
  rw [scalar_iff,re_sub,im_sub]
  exact ⟨signed_dvd b.1 (congrArg Prod.fst h),signed_dvd b.2 (congrArg Prod.snd h)⟩

lemma primitive_residue {w : ℕ × ℕ} (m : ℕ) (h : Nat.Coprime w.1 w.2) :
    IsCoprime (residue m w).1 (residue m w).2 := by
  simpa only [residue,map_natCast] using h.isCoprime.map (algebraMap ℤ (ZMod m))

end DihedralPoints
