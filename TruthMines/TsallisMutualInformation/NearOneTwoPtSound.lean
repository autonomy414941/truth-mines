module

public import TruthMines.TsallisMutualInformation.NearOneTwoPtCheck
public import TruthMines.TsallisMutualInformation.NearOneCS
public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.Pair.LeafSound
public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.BaseSound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Real-Semantics Soundness of the 12-Band Two-Point Kernel Checkers (`NearOneTwoPtSound`)

Establishes full real-analysis soundness for `Tup2` (`tup2Arith`), `checkTree` / `checkTree3` over
`Ball`/`Jet` (`VerifiedBox`), `checkPlainIvTree`, the desingularized `d ∈ (0, 1/4096]` and
`d ∈ (0, 1/1024]` evaluators (`corner1GmIv`, `corner2GmIv`, `case3QSdIv`, `case3TauIv`), and the
parameter envelopes across all 12 sub-bands `nearOneBand : Fin 12 → GmBand`.
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation

open TruthMines.Core.BooleanAnalysis
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Interval64
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.BaseOrbit
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.PairCert

/-! ## 1. Soundness of `checkTree`, `checkTree3`, and `checkPlainIvTree` (`VerifiedBox`) -/

theorem ivUnit_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ivUnit.mem x := by
  intro _
  have hS := S_pos
  simp only [ivUnit, Iv.cst, Int.cast_zero, zero_div, Int.ofNat_eq_natCast, Int.cast_natCast,
    div_self hS.ne']
  exact ⟨h0, h1⟩

@[simp] private lemma realArith_ofRat (n : Int) (d : Nat) :
    realArith.ofRat n d = (n : ℝ) / (d : ℝ) := rfl
@[simp] private lemma realArith_ofInt (n : Int) :
    realArith.ofInt n = (n : ℝ) := by dsimp [Arith.ofInt, realArith]; simp
@[simp] private lemma realArith_add (x y : ℝ) : realArith.add x y = x + y := rfl
@[simp] private lemma realArith_neg (x : ℝ) : realArith.neg x = -x := rfl
@[simp] private lemma realArith_sub (x y : ℝ) : realArith.sub x y = x - y := rfl
@[simp] private lemma realArith_mul (x y : ℝ) : realArith.mul x y = x * y := rfl
@[simp] private lemma realArith_sq (x : ℝ) : realArith.sq x = x * x := rfl
@[simp] private lemma realArith_inv (x : ℝ) : realArith.inv x = x⁻¹ := rfl
@[simp] private lemma realArith_div (x y : ℝ) : realArith.div x y = x / y := by
  dsimp [Arith.div, realArith]; ring
@[simp] private lemma realArith_sqrt (x : ℝ) : realArith.sqrt x = Real.sqrt x := rfl

theorem dboxIv0_mem {b : DBox} {p : Fin 3 → ℝ} (hp : b.box.mem p) : (dboxIv0 b).mem (p 0) := by
  intro _
  have hp0 := hp 0
  simp only [DBox.box, Matrix.cons_val_zero] at hp0
  rw [abs_le] at hp0
  have hS : (S : ℝ) = 2 ^ 64 := by unfold S; norm_num
  dsimp only [dboxIv0, Iv.cst]
  simp only [hS, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; push_cast
  constructor <;> linarith [hp0.1, hp0.2]

theorem dboxIv1_mem {b : DBox} {p : Fin 3 → ℝ} (hp : b.box.mem p) : (dboxIv1 b).mem (p 1) := by
  intro _
  have hp1 := hp 1
  simp only [DBox.box, Matrix.cons_val_one, Matrix.cons_val_zero] at hp1
  rw [abs_le] at hp1
  have hS : (S : ℝ) = 2 ^ 64 := by unfold S; norm_num
  dsimp only [dboxIv1, Iv.cst]
  simp only [hS, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; push_cast
  constructor <;> linarith [hp1.1, hp1.2]

theorem dboxIv2_mem {b : DBox} {p : Fin 3 → ℝ} (hp : b.box.mem p) : (dboxIv2 b).mem (p 2) := by
  intro _
  have hp2 := hp 2
  simp only [DBox.box, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hp2
  rw [abs_le] at hp2
  have hS : (S : ℝ) = 2 ^ 64 := by unfold S; norm_num
  dsimp only [dboxIv2, Iv.cst]
  simp only [hS, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; push_cast
  constructor <;> linarith [hp2.1, hp2.2]

theorem good_of_verifiedBox {ev : Eval} (hev : Param ev) {b : DBox}
    (h : VerifiedBox (checkTree ev) b) : Good ev b := by
  induction h with
  | tree t ht => exact checkTree_sound hev t _ ht
  | halves _ hs _ _ ih0 ih1 => exact good_of_halves hs ih0 ih1

def Param3 (ev : Eval3) : Prop :=
  ∀ {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}, ArithRel A B R →
    ∀ {x y z : α} {x' y' z' : β}, R x x' → R y y' → R z z' →
      R (ev α A x y z).1 (ev β B x' y' z').1 ∧
      R (ev α A x y z).2.1 (ev β B x' y' z').2.1 ∧
      R (ev α A x y z).2.2 (ev β B x' y' z').2.2

def Good3 (ev : Eval3) (b : DBox) : Prop :=
  ∀ p, b.box.mem p →
    0 < (ev ℝ realArith (p 0) (p 1) (p 2)).1 ∧
    0 < (ev ℝ realArith (p 0) (p 1) (p 2)).2.1 ∧
    0 < (ev ℝ realArith (p 0) (p 1) (p 2)).2.2

theorem good3_of_halves {ev : Eval3} {b : DBox} {a : ℕ} (hs : b.splitOK a = true)
    (h0 : Good3 ev (b.lower a)) (h1 : Good3 ev (b.upper a)) : Good3 ev b := by
  intro p hp
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2
  simp only [DBox.box, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at hp0 hp1 hp2
  match a, hs with
  | 0, hs =>
    have he : b.h0 % 2 = 0 := by simpa [DBox.splitOK] using hs
    rcases split1 he hp0 with hl | hu
    · exact h0 p fun k => by fin_cases k <;> simpa [DBox.box, DBox.lower]
    · exact h1 p fun k => by fin_cases k <;> simpa [DBox.box, DBox.upper]
  | 1, hs =>
    have he : b.h1 % 2 = 0 := by simpa [DBox.splitOK] using hs
    rcases split1 he hp1 with hl | hu
    · exact h0 p fun k => by fin_cases k <;> simpa [DBox.box, DBox.lower]
    · exact h1 p fun k => by fin_cases k <;> simpa [DBox.box, DBox.upper]
  | 2, hs =>
    have he : b.h2 % 2 = 0 := by simpa [DBox.splitOK] using hs
    rcases split1 he hp2 with hl | hu
    · exact h0 p fun k => by fin_cases k <;> simpa [DBox.box, DBox.lower]
    · exact h1 p fun k => by fin_cases k <;> simpa [DBox.box, DBox.upper]
  | n + 3, hs => simp [DBox.splitOK] at hs

theorem checkLeaf3_sound {ev : Eval3} (hev : Param3 ev) {b : DBox} (h : checkLeaf3 ev b = true) :
    Good3 ev b := by
  intro p hp
  obtain ⟨hJ1, hJ2, hJ3⟩ :=
    hev (jetArith_rel b.box b.box_h_nonneg) (jet0_enc b) (jet1_enc b) (jet2_enc b)
  have hF : ∀ q : Fin 3 → ℝ,
      (ev _ funArith (fun p => p 0) (fun p => p 1) (fun p => p 2)).1 q =
        (ev ℝ realArith (q 0) (q 1) (q 2)).1 ∧
      (ev _ funArith (fun p => p 0) (fun p => p 1) (fun p => p 2)).2.1 q =
        (ev ℝ realArith (q 0) (q 1) (q 2)).2.1 ∧
      (ev _ funArith (fun p => p 0) (fun p => p 1) (fun p => p 2)).2.2 q =
        (ev ℝ realArith (q 0) (q 1) (q 2)).2.2 :=
    fun q => hev (funArith_eval q) rfl rfl rfl
  obtain ⟨hB1, hB2, hB3⟩ := hev ballArith_rel (ctr0_mem b) (ctr1_mem b) (ctr2_mem b)
  rw [← (hF b.box.c).1] at hB1; rw [← (hF b.box.c).2.1] at hB2; rw [← (hF b.box.c).2.2] at hB3
  rw [← (hF p).1, ← (hF p).2.1, ← (hF p).2.2]
  simp only [checkLeaf3, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨hok1, hok2⟩, hok3⟩, ⟨⟨hv1, hv2⟩, hv3⟩ | ⟨⟨h1, h2⟩, h3⟩⟩ := h
  · exact ⟨B.pos_sound hv1 (hJ1.2 hok1 p hp).1,
      B.pos_sound hv2 (hJ2.2 hok2 p hp).1,
      B.pos_sound hv3 (hJ3.2 hok3 p hp).1⟩
  · exact ⟨exprOK_sound hJ1 hok1 hB1 h1 p hp,
      exprOK_sound hJ2 hok2 hB2 h2 p hp,
      exprOK_sound hJ3 hok3 hB3 h3 p hp⟩

theorem checkTree3_sound {ev : Eval3} (hev : Param3 ev) :
    ∀ (t : PTree) (b : DBox), checkTree3 ev t b = true → Good3 ev b
  | .lf, b, h => checkLeaf3_sound hev h
  | .sp a t0 t1, b, h => by
    simp only [checkTree3, Bool.and_eq_true] at h
    exact good3_of_halves h.1.1 (checkTree3_sound hev t0 _ h.1.2) (checkTree3_sound hev t1 _ h.2)

theorem good3_of_verifiedBox {ev : Eval3} (hev : Param3 ev) {b : DBox}
    (h : VerifiedBox (checkTree3 ev) b) : Good3 ev b := by
  induction h with
  | tree t ht => exact checkTree3_sound hev t _ ht
  | halves _ hs _ _ ih0 ih1 => exact good3_of_halves hs ih0 ih1

def GoodPlain (P : (Fin 3 → ℝ) → Prop) (b : DBox) : Prop :=
  ∀ p, b.box.mem p → P p

theorem goodPlain_of_halves {P : (Fin 3 → ℝ) → Prop} {b : DBox} {a : ℕ} (hs : b.splitOK a = true)
    (h0 : GoodPlain P (b.lower a)) (h1 : GoodPlain P (b.upper a)) : GoodPlain P b := by
  intro p hp
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2
  simp only [DBox.box, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at hp0 hp1 hp2
  match a, hs with
  | 0, hs =>
    have he : b.h0 % 2 = 0 := by simpa [DBox.splitOK] using hs
    rcases split1 he hp0 with hl | hu
    · exact h0 p fun k => by fin_cases k <;> simpa [DBox.box, DBox.lower]
    · exact h1 p fun k => by fin_cases k <;> simpa [DBox.box, DBox.upper]
  | 1, hs =>
    have he : b.h1 % 2 = 0 := by simpa [DBox.splitOK] using hs
    rcases split1 he hp1 with hl | hu
    · exact h0 p fun k => by fin_cases k <;> simpa [DBox.box, DBox.lower]
    · exact h1 p fun k => by fin_cases k <;> simpa [DBox.box, DBox.upper]
  | 2, hs =>
    have he : b.h2 % 2 = 0 := by simpa [DBox.splitOK] using hs
    rcases split1 he hp2 with hl | hu
    · exact h0 p fun k => by fin_cases k <;> simpa [DBox.box, DBox.lower]
    · exact h1 p fun k => by fin_cases k <;> simpa [DBox.box, DBox.upper]
  | n + 3, hs => simp [DBox.splitOK] at hs

theorem checkPlainIvTree_sound {fn : Iv → Iv → Iv → Iv × Iv} {P : (Fin 3 → ℝ) → Prop}
    (hfn : ∀ {b : DBox} {p : Fin 3 → ℝ}, b.box.mem p →
      Iv.posB (fn (dboxIv0 b) (dboxIv1 b) (dboxIv2 b)).1 = true →
      Iv.posB (fn (dboxIv0 b) (dboxIv1 b) (dboxIv2 b)).2 = true → P p) :
    ∀ (t : PTree) (b : DBox), checkPlainIvTree fn t b = true → GoodPlain P b
  | .lf, b, h => by
    intro p hp
    simp only [checkPlainIvTree, checkPlainIvLeaf, Bool.and_eq_true] at h
    exact hfn hp h.1 h.2
  | .sp a t0 t1, b, h => by
    simp only [checkPlainIvTree, Bool.and_eq_true] at h
    exact goodPlain_of_halves h.1.1 (checkPlainIvTree_sound hfn t0 _ h.1.2)
      (checkPlainIvTree_sound hfn t1 _ h.2)

theorem goodPlain_of_verifiedBox {fn : Iv → Iv → Iv → Iv × Iv} {P : (Fin 3 → ℝ) → Prop}
    (hfn : ∀ {b : DBox} {p : Fin 3 → ℝ}, b.box.mem p →
      Iv.posB (fn (dboxIv0 b) (dboxIv1 b) (dboxIv2 b)).1 = true →
      Iv.posB (fn (dboxIv0 b) (dboxIv1 b) (dboxIv2 b)).2 = true → P p)
    {b : DBox} (h : VerifiedBox (checkPlainIvTree fn) b) : GoodPlain P b := by
  induction h with
  | tree t ht => exact checkPlainIvTree_sound hfn t _ ht
  | halves _ hs _ _ ih0 ih1 => exact goodPlain_of_halves hs ih0 ih1

/-! ## 3. Parametricity of `Tup2`, `nmrGm`, and All Near-One Case Evaluators -/

structure Tup2Rel {α β : Type} (R : α → β → Prop) (a : Tup2 α) (b : Tup2 β) : Prop where
  t0  : R a.t0 b.t0
  t1  : R a.t1 b.t1
  t01 : R a.t01 b.t01

theorem tup2Const_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}
    (h : ArithRel A B R) {x : α} {y : β} (hx : R x y) :
    Tup2Rel R (tup2Const A x) (tup2Const B y) :=
  ⟨hx, hx, h.ofInt 0⟩

theorem tup2Id_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}
    (h : ArithRel A B R) {y0 y1 : α} {y0' y1' : β} (h0 : R y0 y0') (h1 : R y1 y1') :
    Tup2Rel R (tup2Id A y0 y1) (tup2Id B y0' y1') :=
  ⟨h0, h1, h.ofInt 1⟩

theorem tup2Arith_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}
    (h : ArithRel A B R) : ArithRel (tup2Arith A) (tup2Arith B) (Tup2Rel R) where
  ofRat n d := tup2Const_rel h (h.ofRat n d)
  add ha hb := ⟨h.add ha.t0 hb.t0, h.add ha.t1 hb.t1, h.add ha.t01 hb.t01⟩
  neg ha := ⟨h.neg ha.t0, h.neg ha.t1, h.neg ha.t01⟩
  mul ha hb :=
    ⟨h.mul ha.t0 hb.t0, h.mul ha.t1 hb.t1,
     h.add (h.mul ha.t0 hb.t01) (h.mul ha.t01 hb.t1)⟩
  sq ha := ⟨h.sq ha.t0, h.sq ha.t1, h.mul (h.add ha.t0 ha.t1) ha.t01⟩
  inv hc :=
    have v0 := h.inv hc.t0
    have v1 := h.inv hc.t1
    ⟨v0, v1, h.mul (h.mul (h.neg hc.t01) v0) v1⟩
  sqrt hc :=
    have v0 := h.sqrt hc.t0
    have v1 := h.sqrt hc.t1
    ⟨v0, v1, h.div hc.t01 (h.add v0 v1)⟩

theorem nmrGm_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}
    (h : ArithRel A B R) {y : α} {y' : β} (hy : R y y') (w : Which) :
    R (nmrGm A y w) (nmrGm B y' w) := by
  have hone := h.ofInt 1
  have htwo := h.ofInt 2
  have hfour := h.ofInt 4
  have hcL := h.ofRat 672 1000
  have hcU := h.ofRat (-174) 1000
  have hcV := h.ofRat 197 1000
  have hc2 := h.sub hone (h.sq hy)
  have hc := h.sqrt hc2
  have hopc := h.add hone hc
  have hay := h.sub hone (h.div hy hopc)
  have hb := h.mul (h.mul htwo hy) hay
  have hla := h.add (h.add hcL (h.mul hcU hb)) (h.mul hcV (h.sq hb))
  have heta := h.inv (h.add hone (h.mul hb hla))
  cases w
  · exact h.mul (h.mul (h.mul hfour hay) (h.add hy (h.mul hay hla))) heta
  · exact h.mul (h.mul hfour heta)
      (h.add
        (h.sub (h.sub (h.mul (h.mul (h.mul htwo hcL) hay) hla) hay)
          (h.mul (h.mul htwo hay) (h.add hcU (h.mul hcV hb))))
        (h.div (h.mul (h.add hone hay) hla) hopc))
  · exact h.mul (h.mul htwo hay) (h.add hone (h.mul (h.sub (h.mul htwo hc2) hone) heta))

theorem lamRat08_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}
    (h : ArithRel A B R) {d : α} {d' : β} (hd : R d d') :
    R (lamRat08 A d) (lamRat08 B d') :=
  h.add
    (h.add (h.ofRat 8143 10000)
      (h.div (h.mul (h.ofInt 32) hd) (h.add (h.ofInt 1) (h.mul (h.ofInt 480) hd))))
    (h.mul (h.ofRat 16 5) hd)

theorem muLin08_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}
    (h : ArithRel A B R) {d : α} {d' : β} (hd : R d d') :
    R (muLin08 A d) (muLin08 B d') :=
  h.sub (h.ofRat 80613 100000) (h.mul (h.ofRat 3 10) hd)

theorem alLo911_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}
    (h : ArithRel A B R) {d : α} {d' : β} (hd : R d d') :
    R (alLo911 A d) (alLo911 B d') :=
  h.add (h.ofRat 692 1000) (h.mul (h.ofInt 210) (h.sq (h.sub (h.ofRat 1 50) hd)))

theorem alHi911_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}
    (h : ArithRel A B R) {d : α} {d' : β} (hd : R d d') :
    R (alHi911 A d) (alHi911 B d') :=
  h.sub (h.ofRat 774 1000) (h.mul (h.ofRat 37 10) hd)

theorem laLo911_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}
    (h : ArithRel A B R) {d : α} {d' : β} (hd : R d d') :
    R (laLo911 A d) (laLo911 B d') :=
  h.add (h.ofRat 956 1000) (h.mul (h.ofInt 170) (h.sq (h.sub hd (h.ofRat 5 1000))))

theorem alLo910_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}
    (h : ArithRel A B R) {d : α} {d' : β} (hd : R d d') :
    R (alLo910 A d) (alLo910 B d') :=
  h.add (h.ofRat 714 1000) (h.mul (h.ofInt 240) (h.sq (h.sub (h.ofRat 14 1000) hd)))

theorem alHi910_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}
    (h : ArithRel A B R) {d : α} {d' : β} (hd : R d d') :
    R (alHi910 A d) (alHi910 B d') :=
  h.sub (h.ofRat 758 1000) (h.mul (h.ofInt 2) hd)

theorem pair1Gm_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}
    (h : ArithRel A B R) {al la mu u v d : α} {al' la' mu' u' v' d' : β}
    (hal : R al al') (hla : R la la') (hmu : R mu mu')
    (hu : R u u') (hv : R v v') (hd : R d d') :
    R (pair1Gm A al la mu u v d).1 (pair1Gm B al' la' mu' u' v' d').1 ∧
      R (pair1Gm A al la mu u v d).2 (pair1Gm B al' la' mu' u' v' d').2 := by
  have hT := tupArith_rel h
  have hone := h.ofInt 1
  have hg0 := h.ofRat 2688 1000
  have hg0sq := h.sq hg0
  have hs2 := s2of_rel h hd
  have homega := h.sub hone (h.sq hu)
  have hphi := fun {w : α} {w' : β} (hw : R w w') =>
    hT.mul (hT.mul (idTup_rel h hu hw) (sqrtTup_rel h hu hw))
      (nmrGm_rel hT (hT.mul (sqrtTup_rel h hu hw) (tup_const h hv)) .M)
  have hva := hphi (wstar_rel h hu hd)
  have hvb := hphi (tstar_rel h hu hd)
  have hZ := h.div (h.add hva.t012 hvb.t012) (h.ofInt 8)
  have hFv := hva.t02
  have hvu := h.mul hv hu
  have hsig := h.add (h.mul hal (h.sub hg0 (h.mul hv (nmrGm_rel h hv .M))))
    (h.mul (h.mul (h.sub hone hal) (h.sq hu)) (h.sub hg0 (h.mul hvu (nmrGm_rel h hvu .M))))
  exact ⟨hZ, h.sub (h.add (h.mul hZ hsig)
    (h.mul (h.mul (h.mul (h.mul hla hs2) hv) (h.sq homega)) (h.sq hZ)))
    (h.div (h.mul (h.mul hmu hv) (h.sq hFv)) hg0sq)⟩

theorem pair2Gm_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}
    (h : ArithRel A B R) {al la mu u v d : α} {al' la' mu' u' v' d' : β}
    (hal : R al al') (hla : R la la') (hmu : R mu mu')
    (hu : R u u') (hv : R v v') (hd : R d d') :
    R (pair2Gm A al la mu u v d).1 (pair2Gm B al' la' mu' u' v' d').1 ∧
      R (pair2Gm A al la mu u v d).2 (pair2Gm B al' la' mu' u' v' d').2 := by
  have hT := tupArith_rel h
  have hone := h.ofInt 1
  have hg0 := h.ofRat 2688 1000
  have hs2 := s2of_rel h hd
  have homega := h.sub hone (h.sq hu)
  have hchi := fun {w : α} {w' : β} (hw : R w w') =>
    hT.mul (sqrtTup_rel h hu hw) (nmrGm_rel hT (hT.mul (sqrtTup_rel h hu hw) (tup_const h hv)) .R)
  have hva := hchi (wstar_rel h hu hd)
  have hvb := hchi (tstar_rel h hu hd)
  have hZ := h.div (h.neg (h.add hva.t012 hvb.t012)) (h.ofInt 8)
  have hFv := hva.t02
  have hvu := h.mul hv hu
  have hsig := h.add (h.mul (h.mul hal hu) (nmrGm_rel h hvu .R))
    (h.mul (h.sub hone hal) (nmrGm_rel h hv .R))
  exact ⟨hZ, h.sub (h.mul hZ (h.add hsig (h.mul (h.mul (h.mul hla hs2) (h.sq homega)) hZ)))
    (h.mul hmu (h.sq (h.add hv (h.div hFv hg0))))⟩

theorem pair2GmEnv_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}
    (h : ArithRel A B R) {alLo alHi la mu u v d : α} {alLo' alHi' la' mu' u' v' d' : β}
    (hlo : R alLo alLo') (hhi : R alHi alHi') (hla : R la la') (hmu : R mu mu')
    (hu : R u u') (hv : R v v') (hd : R d d') :
    R (pair2GmEnv A alLo alHi la mu u v d).1 (pair2GmEnv B alLo' alHi' la' mu' u' v' d').1 ∧
    R (pair2GmEnv A alLo alHi la mu u v d).2.1 (pair2GmEnv B alLo' alHi' la' mu' u' v' d').2.1 ∧
    R (pair2GmEnv A alLo alHi la mu u v d).2.2 (pair2GmEnv B alLo' alHi' la' mu' u' v' d').2.2 := by
  have hT := tupArith_rel h
  have hone := h.ofInt 1
  have hg0 := h.ofRat 2688 1000
  have hs2 := s2of_rel h hd
  have homega := h.sub hone (h.sq hu)
  have hchi := fun {w : α} {w' : β} (hw : R w w') =>
    hT.mul (sqrtTup_rel h hu hw) (nmrGm_rel hT (hT.mul (sqrtTup_rel h hu hw) (tup_const h hv)) .R)
  have hva := hchi (wstar_rel h hu hd)
  have hvb := hchi (tstar_rel h hu hd)
  have hZ := h.div (h.neg (h.add hva.t012 hvb.t012)) (h.ofInt 8)
  have hFv := hva.t02
  have huRvu := h.mul hu (nmrGm_rel h (h.mul hv hu) .R)
  have hRv := nmrGm_rel h hv .R
  have hquad := h.mul (h.mul (h.mul hla hs2) (h.sq homega)) hZ
  have hpen := h.mul hmu (h.sq (h.add hv (h.div hFv hg0)))
  have hsigLo := h.add (h.mul hlo huRvu) (h.mul (h.sub hone hlo) hRv)
  have hsigHi := h.add (h.mul hhi huRvu) (h.mul (h.sub hone hhi) hRv)
  exact ⟨hZ, h.sub (h.mul hZ (h.add hsigLo hquad)) hpen,
    h.sub (h.mul hZ (h.add hsigHi hquad)) hpen⟩

theorem pair3Gm_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}
    (h : ArithRel A B R) {al la mu l u d : α} {al' la' mu' l' u' d' : β}
    (hal : R al al') (hla : R la la') (hmu : R mu mu')
    (hl : R l l') (hu : R u u') (hd : R d d') :
    R (pair3Gm A al la mu l u d).1 (pair3Gm B al' la' mu' l' u' d').1 ∧
      R (pair3Gm A al la mu l u d).2 (pair3Gm B al' la' mu' l' u' d').2 := by
  have hT2 := tup2Arith_rel h
  have hone := h.ofInt 1
  have hg0 := h.ofRat 2688 1000
  have hs2 := s2of_rel h hd
  have hz := h.sub (h.sub hone (h.sq hl)) (h.sq hu)
  have hlp := h.sqrt (h.add (h.sq hl) (h.mul hd hz))
  have hup := h.sqrt (h.add (h.sq hu) (h.mul hd hz))
  have hnt := nmrGm_rel hT2 (tup2Id_rel h hl hlp) .N
  have hrt := nmrGm_rel hT2 (tup2Id_rel h hu hup) .R
  have hP := h.add hnt.t1 (h.div (h.mul (h.sq hl) hnt.t01) (h.add hl hlp))
  have hQQ := h.add hrt.t1 (h.mul hu hrt.t01)
  have hY := h.add hP (h.div hQQ (h.add hu hup))
  have hK := h.div hY (h.mul (h.mul (h.ofInt 8) (h.sub hone hd)) hz)
  have htheta := h.sub hone (h.div (h.sub (h.mul hu hrt.t0) (h.mul (h.sq hl) hnt.t0)) (h.mul hg0 hz))
  have hSv := h.add (h.mul (h.mul hal hu) hrt.t0) (h.mul (h.mul (h.sub hone hal) (h.sq hl)) hnt.t0)
  exact ⟨hY, h.sub (h.mul hK (h.add hSv (h.mul (h.mul (h.mul hla hs2) (h.sq hz)) hK)))
    (h.mul hmu (h.sq htheta))⟩

theorem pair3GmEnv_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}
    (h : ArithRel A B R) {alLo alHi la mu l u d : α} {alLo' alHi' la' mu' l' u' d' : β}
    (hlo : R alLo alLo') (hhi : R alHi alHi') (hla : R la la') (hmu : R mu mu')
    (hl : R l l') (hu : R u u') (hd : R d d') :
    R (pair3GmEnv A alLo alHi la mu l u d).1 (pair3GmEnv B alLo' alHi' la' mu' l' u' d').1 ∧
    R (pair3GmEnv A alLo alHi la mu l u d).2.1 (pair3GmEnv B alLo' alHi' la' mu' l' u' d').2.1 ∧
    R (pair3GmEnv A alLo alHi la mu l u d).2.2 (pair3GmEnv B alLo' alHi' la' mu' l' u' d').2.2 := by
  have hT2 := tup2Arith_rel h
  have hone := h.ofInt 1
  have hg0 := h.ofRat 2688 1000
  have hs2 := s2of_rel h hd
  have hz := h.sub (h.sub hone (h.sq hl)) (h.sq hu)
  have hlp := h.sqrt (h.add (h.sq hl) (h.mul hd hz))
  have hup := h.sqrt (h.add (h.sq hu) (h.mul hd hz))
  have hnt := nmrGm_rel hT2 (tup2Id_rel h hl hlp) .N
  have hrt := nmrGm_rel hT2 (tup2Id_rel h hu hup) .R
  have hP := h.add hnt.t1 (h.div (h.mul (h.sq hl) hnt.t01) (h.add hl hlp))
  have hQQ := h.add hrt.t1 (h.mul hu hrt.t01)
  have hY := h.add hP (h.div hQQ (h.add hu hup))
  have hK := h.div hY (h.mul (h.mul (h.ofInt 8) (h.sub hone hd)) hz)
  have huRu := h.mul hu hrt.t0
  have hl2Nl := h.mul (h.sq hl) hnt.t0
  have htheta := h.sub hone (h.div (h.sub huRu hl2Nl) (h.mul hg0 hz))
  have hquad := h.mul (h.mul (h.mul hla hs2) (h.sq hz)) hK
  have hpen := h.mul hmu (h.sq htheta)
  have hSlo := h.add (h.mul hlo huRu) (h.mul (h.sub hone hlo) hl2Nl)
  have hShi := h.add (h.mul hhi huRu) (h.mul (h.sub hone hhi) hl2Nl)
  exact ⟨hY, h.sub (h.mul hK (h.add hSlo hquad)) hpen,
    h.sub (h.mul hK (h.add hShi hquad)) hpen⟩

theorem param_evGm1Univ : Param evGm1Univ := by
  intro _ _ _ _ _ h _ _ _ _ _ _ hx hy hz
  exact pair1Gm_rel h (h.ofRat _ _) (h.ofRat _ _) (h.ofRat _ _) hx hy hz

theorem param_evGm2_08 : Param evGm2_08 := by
  intro _ _ _ _ _ h _ _ _ _ _ _ hx hy hz
  exact pair2Gm_rel h (h.ofRat _ _) (lamRat08_rel h hz) (muLin08_rel h hz) hx hy hz

theorem param3_evGm2_911 : Param3 evGm2_911 := by
  intro _ _ _ _ _ h _ _ _ _ _ _ hx hy hz
  exact pair2GmEnv_rel h (alLo911_rel h hz) (alHi911_rel h hz) (laLo911_rel h hz) (h.ofRat _ _) hx hy hz

theorem param_evGm3_08 : Param evGm3_08 := by
  intro _ _ _ _ _ h _ _ _ _ _ _ hx hy hz
  exact pair3Gm_rel h (h.ofRat _ _) (lamRat08_rel h hz) (muLin08_rel h hz) hx hy hz

theorem param3_evGm3_910 : Param3 evGm3_910 := by
  intro _ _ _ _ _ h _ _ _ _ _ _ hx hy hz
  exact pair3GmEnv_rel h (alLo910_rel h hz) (alHi910_rel h hz) (h.ofRat _ _) (h.ofRat _ _) hx hy hz

theorem param_evGm3_11 : Param evGm3_11 := by
  intro _ _ _ _ _ h _ _ _ _ _ _ hx hy hz
  exact pair3Gm_rel h (h.ofRat _ _) (h.ofInt _) (h.ofRat _ _) hx hy hz

/-! ## 4. Exact Identities Between `G_kern` and `nmrGm realArith` -/

theorem b_kern_sq_eq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    b_kern (y ^ 2) = 2 * y * (1 - y / (1 + Real.sqrt (1 - y ^ 2))) := by
  unfold b_kern tsallisHalf s1
  rw [Real.sqrt_sq hy0]
  set c := Real.sqrt (1 - y ^ 2)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hopc : 1 + c ≠ 0 := by linarith
  have hc2 : c ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith)
  field_simp [hopc]
  linear_combination hc2

theorem nmrGm_denom_pos {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < 1 + Real.sqrt (1 - y ^ 2) ∧
    0 < 1 + (2 * y * (1 - y / (1 + Real.sqrt (1 - y ^ 2)))) *
      ((672 / 1000 : ℝ) + (-174 / 1000) * (2 * y * (1 - y / (1 + Real.sqrt (1 - y ^ 2)))) +
        (197 / 1000) * (2 * y * (1 - y / (1 + Real.sqrt (1 - y ^ 2)))) ^ 2) := by
  refine ⟨by positivity, ?_⟩
  rw [← b_kern_sq_eq hy0 hy1]
  have hden := G_kern_den_ge_one (sq_nonneg y) (by nlinarith : y ^ 2 ≤ 1)
  unfold G_kern_den cL_gm cU_gm cV_gm at hden
  linarith

theorem G_kern_sq_eq_N {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    G_kern (y ^ 2) = y ^ 2 * nmrGm realArith y .N := by
  obtain ⟨_, h2⟩ := nmrGm_denom_pos hy0 hy1
  have hb := b_kern_sq_eq hy0 hy1
  unfold G_kern G_kern_den nmrGm
  rw [hb]
  simp only [cL_gm, cU_gm, cV_gm, realArith_ofRat, realArith_ofInt, realArith_add,
    realArith_sub, realArith_mul, realArith_sq, realArith_inv,
    realArith_div, realArith_sqrt]
  push_cast
  have hsq : y * y = y ^ 2 := (sq y).symm
  simp only [hsq]
  set ay := 1 - y / (1 + Real.sqrt (1 - y ^ 2))
  set bv := 2 * y * ay
  have hbv2 : bv * bv = bv ^ 2 := (sq bv).symm
  simp only [hbv2]
  have hden_ne : 1 + bv * ((672 / 1000 : ℝ) + (-174 / 1000) * bv + (197 / 1000) * bv ^ 2) ≠ 0 :=
    h2.ne'
  have hden_eq : 1 + bv * (672 / 1000 + -174 / 1000 * bv + 197 / 1000 * bv ^ 2) =
      1 + bv * ((672 / 1000 : ℝ) + (-174 / 1000) * bv + (197 / 1000) * bv ^ 2) := by ring
  rw [hden_eq, one_add_div hden_ne, div_eq_mul_inv]
  generalize ((1 + bv * ((672 / 1000 : ℝ) + (-174 / 1000) * bv + (197 / 1000) * bv ^ 2))⁻¹) = eta
  dsimp only [bv]
  ring

theorem G_kern_sq_eq_M {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    G_kern (y ^ 2) = (2688 / 1000 : ℝ) * y ^ 2 - y ^ 3 * nmrGm realArith y .M := by
  rw [G_kern_sq_eq_N hy0 hy1]
  obtain ⟨h1, h2⟩ := nmrGm_denom_pos hy0 hy1
  unfold nmrGm
  simp only [realArith_ofRat, realArith_ofInt, realArith_add, realArith_sub,
    realArith_mul, realArith_sq, realArith_inv, realArith_div, realArith_sqrt]
  push_cast
  have hsq : y * y = y ^ 2 := (sq y).symm
  simp only [hsq]
  set r := Real.sqrt (1 - y ^ 2)
  have hr1 : 1 + r ≠ 0 := h1.ne'
  set ay := 1 - y / (1 + r)
  set bv := 2 * y * ay
  have hbv2 : bv * bv = bv ^ 2 := (sq bv).symm
  simp only [hbv2]
  have hden_ne : 1 + bv * ((672 / 1000 : ℝ) + (-174 / 1000) * bv + (197 / 1000) * bv ^ 2) ≠ 0 :=
    h2.ne'
  have hden_eq : 1 + bv * (672 / 1000 + -174 / 1000 * bv + 197 / 1000 * bv ^ 2) =
      1 + bv * ((672 / 1000 : ℝ) + (-174 / 1000) * bv + (197 / 1000) * bv ^ 2) := by ring
  rw [hden_eq]
  set den := 1 + bv * ((672 / 1000 : ℝ) + (-174 / 1000) * bv + (197 / 1000) * bv ^ 2)
  have h1_eta : (2688 / 1000 : ℝ) * y ^ 2 = (2688 / 1000 : ℝ) * y ^ 2 * (den * den⁻¹) := by
    rw [mul_inv_cancel₀ hden_ne, mul_one]
  conv_rhs => rw [h1_eta]
  have hden_val : den = 1 + bv * ((672 / 1000 : ℝ) + (-174 / 1000) * bv + (197 / 1000) * bv ^ 2) := rfl
  generalize den⁻¹ = eta
  rw [hden_val]
  have hay_id : y / (1 + r) = 1 - ay := by dsimp only [ay]; ring
  have hdiv_r : (1 + ay) * (672 / 1000 + -174 / 1000 * bv + 197 / 1000 * bv ^ 2) / (1 + r) * y =
      (1 - ay ^ 2) * ((672 / 1000 : ℝ) + (-174 / 1000) * bv + (197 / 1000) * bv ^ 2) := by
    calc (1 + ay) * (672 / 1000 + -174 / 1000 * bv + 197 / 1000 * bv ^ 2) / (1 + r) * y
        = (y / (1 + r)) * (1 + ay) * (672 / 1000 + -174 / 1000 * bv + 197 / 1000 * bv ^ 2) := by ring
      _ = (1 - ay) * (1 + ay) * (672 / 1000 + -174 / 1000 * bv + 197 / 1000 * bv ^ 2) := by rw [hay_id]
      _ = (1 - ay ^ 2) * ((672 / 1000 : ℝ) + (-174 / 1000) * bv + (197 / 1000) * bv ^ 2) := by ring
  linear_combination -(4 * y ^ 2 * eta) * (by dsimp only [bv] at hdiv_r ⊢; linear_combination hdiv_r :
    (1 + ay) * (672 / 1000 + -174 / 1000 * (2 * y * ay) + 197 / 1000 * (2 * y * ay) ^ 2) / (1 + r) * y =
      (1 - ay ^ 2) * ((672 / 1000 : ℝ) + (-174 / 1000) * (2 * y * ay) + (197 / 1000) * (2 * y * ay) ^ 2))

theorem G_kern_one_sub_sq_eq_R {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    G_kern (1 - y ^ 2) = y * nmrGm realArith y .R := by
  obtain ⟨_, h2⟩ := nmrGm_denom_pos hy0 hy1
  have hb : b_kern (1 - y ^ 2) = 2 * y * (1 - y / (1 + Real.sqrt (1 - y ^ 2))) := by
    rw [b_kern_symm (y ^ 2), b_kern_sq_eq hy0 hy1]
  have hden_sym : G_kern_den (1 - y ^ 2) = G_kern_den (y ^ 2) := by
    unfold G_kern_den; rw [b_kern_symm]
  unfold G_kern
  rw [hb, hden_sym]
  unfold G_kern_den nmrGm
  rw [b_kern_sq_eq hy0 hy1]
  simp only [cL_gm, cU_gm, cV_gm, realArith_ofRat, realArith_ofInt, realArith_add,
    realArith_sub, realArith_mul, realArith_sq, realArith_inv,
    realArith_div, realArith_sqrt]
  push_cast
  have hsq : y * y = y ^ 2 := (sq y).symm
  simp only [hsq]
  set ay := 1 - y / (1 + Real.sqrt (1 - y ^ 2))
  set bv := 2 * y * ay
  have hbv2 : bv * bv = bv ^ 2 := (sq bv).symm
  simp only [hbv2]
  rw [div_eq_mul_inv]
  have hden_eq : 1 + bv * (672 / 1000 + -174 / 1000 * bv + 197 / 1000 * bv ^ 2) =
      1 + bv * ((672 / 1000 : ℝ) + (-174 / 1000) * bv + (197 / 1000) * bv ^ 2) := by ring
  rw [hden_eq]
  generalize ((1 + bv * ((672 / 1000 : ℝ) + (-174 / 1000) * bv + (197 / 1000) * bv ^ 2))⁻¹) = eta
  dsimp only [bv]
  ring

theorem nmrGm_N_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ nmrGm realArith y .N := by
  rcases hy0.eq_or_lt with rfl | hpos
  · unfold nmrGm realArith Arith.sub Arith.div Arith.ofInt; norm_num
  · have hG : 0 ≤ G_kern (y ^ 2) := G_kern_nonneg (sq_nonneg y) (by nlinarith)
    rw [G_kern_sq_eq_N hy0 hy1] at hG
    exact nonneg_of_mul_nonneg_right hG (by positivity)

theorem nmrGm_R_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ nmrGm realArith y .R := by
  rcases hy0.eq_or_lt with rfl | hpos
  · unfold nmrGm realArith Arith.sub Arith.div Arith.ofInt; norm_num
  · have hG : 0 ≤ G_kern (1 - y ^ 2) := G_kern_nonneg (by nlinarith) (by nlinarith)
    rw [G_kern_one_sub_sq_eq_R hy0 hy1] at hG
    exact nonneg_of_mul_nonneg_right hG hpos

/-! ## 5. Divided-Difference Invariants `IsDDGm` (3-Node `Tup`) and `IsDD2Gm` (2-Node `Tup2`) -/

private def IsDDGm (a0 a1 a2 F0 F1 F2 : ℝ) (t : Tup ℝ) : Prop :=
  t.t0 = F0 ∧ t.t1 = F1 ∧ t.t2 = F2 ∧
    t.t01 * (a1 - a0) = F1 - F0 ∧
    t.t02 * (a2 - a0) = F2 - F0 ∧
    t.t12 * (a2 - a1) = F2 - F1 ∧
    t.t012 * (a2 - a0) = t.t12 - t.t01

private lemma IsDDGm_const (a0 a1 a2 c : ℝ) :
    IsDDGm a0 a1 a2 c c c (Tup.const realArith c) := by
  dsimp [IsDDGm, Tup.const, realArith, Arith.ofInt]
  refine ⟨rfl, rfl, rfl, by ring, by ring, by ring, by ring⟩

private lemma IsDDGm_ofRat (a0 a1 a2 : ℝ) (n : Int) (d : Nat) :
    IsDDGm a0 a1 a2 ((n : ℝ) / (d : ℝ)) ((n : ℝ) / (d : ℝ)) ((n : ℝ) / (d : ℝ))
      ((tupArith realArith).ofRat n d) :=
  IsDDGm_const a0 a1 a2 _

private lemma IsDDGm_ofInt (a0 a1 a2 : ℝ) (n : Int) :
    IsDDGm a0 a1 a2 (n : ℝ) (n : ℝ) (n : ℝ) ((tupArith realArith).ofInt n) := by
  dsimp [IsDDGm, tupArith, Tup.const, realArith, Arith.ofInt]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma IsDDGm_add {a0 a1 a2 F0 F1 F2 G0 G1 G2 : ℝ} {t s : Tup ℝ}
    (ht : IsDDGm a0 a1 a2 F0 F1 F2 t) (hs : IsDDGm a0 a1 a2 G0 G1 G2 s) :
    IsDDGm a0 a1 a2 (F0 + G0) (F1 + G1) (F2 + G2) ((tupArith realArith).add t s) := by
  rcases ht with ⟨rfl, rfl, rfl, ht01, ht02, ht12, ht012⟩
  rcases hs with ⟨rfl, rfl, rfl, hs01, hs02, hs12, hs012⟩
  dsimp [IsDDGm, tupArith, Tup.add, realArith]
  refine ⟨rfl, rfl, rfl, by linear_combination ht01 + hs01,
    by linear_combination ht02 + hs02, by linear_combination ht12 + hs12,
    by linear_combination ht012 + hs012⟩

private lemma IsDDGm_neg {a0 a1 a2 F0 F1 F2 : ℝ} {t : Tup ℝ}
    (ht : IsDDGm a0 a1 a2 F0 F1 F2 t) :
    IsDDGm a0 a1 a2 (-F0) (-F1) (-F2) ((tupArith realArith).neg t) := by
  rcases ht with ⟨rfl, rfl, rfl, ht01, ht02, ht12, ht012⟩
  dsimp [IsDDGm, tupArith, Tup.neg, realArith]
  refine ⟨rfl, rfl, rfl, by linear_combination -ht01,
    by linear_combination -ht02, by linear_combination -ht12,
    by linear_combination -ht012⟩

private lemma IsDDGm_sub {a0 a1 a2 F0 F1 F2 G0 G1 G2 : ℝ} {t s : Tup ℝ}
    (ht : IsDDGm a0 a1 a2 F0 F1 F2 t) (hs : IsDDGm a0 a1 a2 G0 G1 G2 s) :
    IsDDGm a0 a1 a2 (F0 - G0) (F1 - G1) (F2 - G2) ((tupArith realArith).sub t s) := by
  simpa only [sub_eq_add_neg, Arith.sub] using IsDDGm_add ht (IsDDGm_neg hs)

private lemma IsDDGm_mul {a0 a1 a2 F0 F1 F2 G0 G1 G2 : ℝ} {t s : Tup ℝ}
    (ht : IsDDGm a0 a1 a2 F0 F1 F2 t) (hs : IsDDGm a0 a1 a2 G0 G1 G2 s) :
    IsDDGm a0 a1 a2 (F0 * G0) (F1 * G1) (F2 * G2) ((tupArith realArith).mul t s) := by
  rcases ht with ⟨rfl, rfl, rfl, ht01, ht02, ht12, ht012⟩
  rcases hs with ⟨rfl, rfl, rfl, hs01, hs02, hs12, hs012⟩
  dsimp [IsDDGm, tupArith, Tup.mul, realArith]
  refine ⟨rfl, rfl, rfl,
    by linear_combination t.t0 * hs01 + s.t1 * ht01,
    by linear_combination t.t0 * hs02 + s.t2 * ht02,
    by linear_combination t.t1 * hs12 + s.t2 * ht12,
    by linear_combination t.t0 * hs012 + s.t2 * ht012 + t.t01 * hs12 + s.t12 * ht01⟩

private lemma IsDDGm_sq {a0 a1 a2 F0 F1 F2 : ℝ} {t : Tup ℝ}
    (ht : IsDDGm a0 a1 a2 F0 F1 F2 t) :
    IsDDGm a0 a1 a2 (F0 * F0) (F1 * F1) (F2 * F2) ((tupArith realArith).sq t) :=
  IsDDGm_mul ht ht

private lemma IsDDGm_inv {a0 a1 a2 F0 F1 F2 : ℝ} {t : Tup ℝ}
    (ht : IsDDGm a0 a1 a2 F0 F1 F2 t) (h0 : F0 ≠ 0) (h1 : F1 ≠ 0) (h2 : F2 ≠ 0) :
    IsDDGm a0 a1 a2 F0⁻¹ F1⁻¹ F2⁻¹ ((tupArith realArith).inv t) := by
  rcases ht with ⟨rfl, rfl, rfl, ht01, ht02, ht12, ht012⟩
  dsimp [IsDDGm, tupArith, Tup.inv, realArith]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · field_simp; linear_combination -ht01
  · field_simp; linear_combination -ht02
  · field_simp; linear_combination -ht12
  · field_simp; linear_combination -t.t1 * ht012 + t.t01 * ht12 + t.t12 * ht01

private lemma IsDDGm_div {a0 a1 a2 F0 F1 F2 G0 G1 G2 : ℝ} {t s : Tup ℝ}
    (ht : IsDDGm a0 a1 a2 F0 F1 F2 t) (hs : IsDDGm a0 a1 a2 G0 G1 G2 s)
    (h0 : G0 ≠ 0) (h1 : G1 ≠ 0) (h2 : G2 ≠ 0) :
    IsDDGm a0 a1 a2 (F0 / G0) (F1 / G1) (F2 / G2) ((tupArith realArith).div t s) := by
  simpa only [div_eq_mul_inv, Arith.div] using IsDDGm_mul ht (IsDDGm_inv hs h0 h1 h2)

private lemma IsDDGm_sqrt {a0 a1 a2 F0 F1 F2 : ℝ} {t : Tup ℝ}
    (ht : IsDDGm a0 a1 a2 F0 F1 F2 t)
    (h0 : 0 ≤ F0) (h1 : 0 ≤ F1) (h2 : 0 ≤ F2)
    (h01 : 0 < Real.sqrt F0 + Real.sqrt F1)
    (h02 : 0 < Real.sqrt F0 + Real.sqrt F2)
    (h12 : 0 < Real.sqrt F1 + Real.sqrt F2) :
    IsDDGm a0 a1 a2 (Real.sqrt F0) (Real.sqrt F1) (Real.sqrt F2) ((tupArith realArith).sqrt t) := by
  rcases ht with ⟨rfl, rfl, rfl, ht01, ht02, ht12, ht012⟩
  have hs0 := Real.sq_sqrt h0; have hs1 := Real.sq_sqrt h1; have hs2 := Real.sq_sqrt h2
  have ne01 := h01.ne'; have ne02 := h02.ne'; have ne12 := h12.ne'
  have hv01 : t.t01 * (Real.sqrt t.t0 + Real.sqrt t.t1)⁻¹ * (a1 - a0) =
      Real.sqrt t.t1 - Real.sqrt t.t0 := by
    rw [mul_right_comm, mul_inv_eq_iff_eq_mul₀ ne01]; linear_combination ht01 - hs1 + hs0
  have hv02 : t.t02 * (Real.sqrt t.t0 + Real.sqrt t.t2)⁻¹ * (a2 - a0) =
      Real.sqrt t.t2 - Real.sqrt t.t0 := by
    rw [mul_right_comm, mul_inv_eq_iff_eq_mul₀ ne02]; linear_combination ht02 - hs2 + hs0
  have hv12 : t.t12 * (Real.sqrt t.t1 + Real.sqrt t.t2)⁻¹ * (a2 - a1) =
      Real.sqrt t.t2 - Real.sqrt t.t1 := by
    rw [mul_right_comm, mul_inv_eq_iff_eq_mul₀ ne12]; linear_combination ht12 - hs2 + hs1
  have hm01 : t.t01 * (Real.sqrt t.t0 + Real.sqrt t.t1)⁻¹ *
      (Real.sqrt t.t0 + Real.sqrt t.t1) = t.t01 := inv_mul_cancel_right₀ ne01 t.t01
  have hm12 : t.t12 * (Real.sqrt t.t1 + Real.sqrt t.t2)⁻¹ *
      (Real.sqrt t.t1 + Real.sqrt t.t2) = t.t12 := inv_mul_cancel_right₀ ne12 t.t12
  dsimp [IsDDGm, tupArith, Tup.sqrt, realArith, Arith.div, Arith.sub]
  refine ⟨rfl, rfl, rfl, hv01, hv02, hv12, ?_⟩
  rw [mul_right_comm, mul_inv_eq_iff_eq_mul₀ ne02]
  linear_combination ht012 + hm01 - hm12 -
    (t.t01 * (Real.sqrt t.t0 + Real.sqrt t.t1)⁻¹) * hv12 -
    (t.t12 * (Real.sqrt t.t1 + Real.sqrt t.t2)⁻¹) * hv01

private lemma IsDDGm_nmrGm {a0 a1 a2 y0 y1 y2 : ℝ} {y : Tup ℝ}
    (hty : IsDDGm a0 a1 a2 y0 y1 y2 y)
    (hy00 : 0 ≤ y0) (hy01 : y0 < 1)
    (hy10 : 0 ≤ y1) (hy11 : y1 < 1)
    (hy20 : 0 ≤ y2) (hy21 : y2 ≤ 1) (w : Which) :
    IsDDGm a0 a1 a2 (nmrGm realArith y0 w) (nmrGm realArith y1 w) (nmrGm realArith y2 w)
      (nmrGm (tupArith realArith) y w) := by
  have hone : IsDDGm a0 a1 a2 1 1 1 ((tupArith realArith).ofInt 1) := by
    simpa using IsDDGm_ofInt a0 a1 a2 1
  have htwo : IsDDGm a0 a1 a2 2 2 2 ((tupArith realArith).ofInt 2) := by
    simpa using IsDDGm_ofInt a0 a1 a2 2
  have hfour : IsDDGm a0 a1 a2 4 4 4 ((tupArith realArith).ofInt 4) := by
    simpa using IsDDGm_ofInt a0 a1 a2 4
  have hcL : IsDDGm a0 a1 a2 (672 / 1000) (672 / 1000) (672 / 1000)
      ((tupArith realArith).ofRat 672 1000) := by
    simpa using IsDDGm_ofRat a0 a1 a2 672 1000
  have hcU : IsDDGm a0 a1 a2 (-174 / 1000) (-174 / 1000) (-174 / 1000)
      ((tupArith realArith).ofRat (-174) 1000) := by
    simpa [neg_div] using IsDDGm_ofRat a0 a1 a2 (-174) 1000
  have hcV : IsDDGm a0 a1 a2 (197 / 1000) (197 / 1000) (197 / 1000)
      ((tupArith realArith).ofRat 197 1000) := by
    simpa using IsDDGm_ofRat a0 a1 a2 197 1000
  have hc0_pos : 0 < Real.sqrt (1 - y0 * y0) := Real.sqrt_pos.mpr (by nlinarith)
  have hc1_pos : 0 < Real.sqrt (1 - y1 * y1) := Real.sqrt_pos.mpr (by nlinarith)
  have hc2_nn : 0 ≤ Real.sqrt (1 - y2 * y2) := Real.sqrt_nonneg _
  have hc2 := IsDDGm_sub hone (IsDDGm_sq hty)
  have hc := IsDDGm_sqrt hc2 (by nlinarith) (by nlinarith) (by nlinarith)
    (by linarith) (by linarith) (by linarith)
  have hopc := IsDDGm_add hone hc
  have hd0 := nmrGm_denom_pos hy00 hy01.le
  have hd1 := nmrGm_denom_pos hy10 hy11.le
  have hd2 := nmrGm_denom_pos hy20 hy21
  have hopc0 : 1 + Real.sqrt (1 - y0 * y0) ≠ 0 := by linarith
  have hopc1 : 1 + Real.sqrt (1 - y1 * y1) ≠ 0 := by linarith
  have hopc2 : 1 + Real.sqrt (1 - y2 * y2) ≠ 0 := by linarith
  have hay := IsDDGm_sub hone (IsDDGm_div hty hopc hopc0 hopc1 hopc2)
  have hb := IsDDGm_mul (IsDDGm_mul htwo hty) hay
  have hla := IsDDGm_add (IsDDGm_add hcL (IsDDGm_mul hcU hb)) (IsDDGm_mul hcV (IsDDGm_sq hb))
  have hden_ne : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      1 + (2 * z * (1 - z / (1 + Real.sqrt (1 - z * z)))) *
        (672 / 1000 + (-174 / 1000) * (2 * z * (1 - z / (1 + Real.sqrt (1 - z * z)))) +
          (197 / 1000) * ((2 * z * (1 - z / (1 + Real.sqrt (1 - z * z)))) *
            (2 * z * (1 - z / (1 + Real.sqrt (1 - z * z)))))) ≠ 0 := by
    intro z hz0 hz1
    have hdz := (nmrGm_denom_pos hz0 hz1).2
    have hsq : z * z = z ^ 2 := by ring
    rw [hsq]
    have heq : 1 + 2 * z * (1 - z / (1 + Real.sqrt (1 - z ^ 2))) *
        (672 / 1000 + -174 / 1000 * (2 * z * (1 - z / (1 + Real.sqrt (1 - z ^ 2)))) +
          197 / 1000 * (2 * z * (1 - z / (1 + Real.sqrt (1 - z ^ 2))) *
            (2 * z * (1 - z / (1 + Real.sqrt (1 - z ^ 2)))))) =
      1 + 2 * z * (1 - z / (1 + Real.sqrt (1 - z ^ 2))) *
        ((672 / 1000 : ℝ) + (-174 / 1000) * (2 * z * (1 - z / (1 + Real.sqrt (1 - z ^ 2)))) +
          (197 / 1000) * (2 * z * (1 - z / (1 + Real.sqrt (1 - z ^ 2)))) ^ 2) := by ring
    rw [heq]; exact hdz.ne'
  have heta := IsDDGm_inv (IsDDGm_add hone (IsDDGm_mul hb hla))
    (hden_ne y0 hy00 hy01.le) (hden_ne y1 hy10 hy11.le) (hden_ne y2 hy20 hy21)
  cases w
  · convert IsDDGm_mul (IsDDGm_mul (IsDDGm_mul hfour hay) (IsDDGm_add hty (IsDDGm_mul hay hla))) heta using 1 <;>
      simp [nmrGm, div_eq_mul_inv]
  · convert IsDDGm_mul (IsDDGm_mul hfour heta)
      (IsDDGm_add
        (IsDDGm_sub (IsDDGm_sub (IsDDGm_mul (IsDDGm_mul (IsDDGm_mul htwo hcL) hay) hla) hay)
          (IsDDGm_mul (IsDDGm_mul htwo hay) (IsDDGm_add hcU (IsDDGm_mul hcV hb))))
        (IsDDGm_div (IsDDGm_mul (IsDDGm_add hone hay) hla) hopc hopc0 hopc1 hopc2)) using 1 <;>
      simp [nmrGm, div_eq_mul_inv]
  · convert IsDDGm_mul (IsDDGm_mul htwo hay)
      (IsDDGm_add hone (IsDDGm_mul (IsDDGm_sub (IsDDGm_mul htwo hc2) hone) heta)) using 1 <;>
      simp [nmrGm, div_eq_mul_inv]

private lemma IsDDGm_idTup (u w : ℝ) :
    IsDDGm (u * u) (w * w) 1 (u * u) (w * w) (1 * 1) (idTup realArith u w) := by
  dsimp [IsDDGm, idTup, realArith, Arith.ofInt]
  refine ⟨rfl, rfl, by ring, by ring, by ring, by ring, by ring⟩

private lemma IsDDGm_sqrtTup {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : 0 < u + w) :
    IsDDGm (u * u) (w * w) 1 u w 1 (sqrtTup realArith u w) := by
  have h1u : ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + u ≠ 0 := by push_cast; linarith
  have h1w : ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + w ≠ 0 := by push_cast; linarith
  have huw' : u + w ≠ 0 := huw.ne'
  dsimp [IsDDGm, sqrtTup, realArith, Arith.ofInt, Arith.div]
  refine ⟨rfl, rfl, by ring, ?_, ?_, ?_, ?_⟩ <;> (field_simp; ring)

private lemma IsDDGm_second_conv {u w τ F0 Fw F1 : ℝ} {t : Tup ℝ}
    (ht : IsDDGm (u * u) (w * w) 1 F0 Fw F1 t)
    (hw : w * w = u * u + τ * (1 - u * u)) :
    t.t012 * τ * (1 - τ) * (1 - u * u) ^ 2 = (1 - τ) * F0 + τ * F1 - Fw := by
  rcases ht with ⟨_, _, _, ht01, _, ht12, ht012⟩
  linear_combination
    τ * (1 - τ) * (1 - u * u) * ht012 - (1 - τ) * ht01 + τ * ht12 +
    (τ * t.t12 + (1 - τ) * t.t01) * hw

/-! ### Two-Node Divided-Difference Invariant `IsDD2Gm` (`Tup2 ℝ`) -/

private def IsDD2Gm (a0 a1 F0 F1 : ℝ) (t : Tup2 ℝ) : Prop :=
  t.t0 = F0 ∧ t.t1 = F1 ∧ t.t01 * (a1 - a0) = F1 - F0

private lemma IsDD2Gm_ofRat (a0 a1 : ℝ) (n : Int) (d : Nat) :
    IsDD2Gm a0 a1 ((n : ℝ) / (d : ℝ)) ((n : ℝ) / (d : ℝ)) ((tup2Arith realArith).ofRat n d) := by
  dsimp [IsDD2Gm, tup2Arith, tup2Const, realArith, Arith.ofInt]
  exact ⟨rfl, rfl, by ring⟩

private lemma IsDD2Gm_ofInt (a0 a1 : ℝ) (n : Int) :
    IsDD2Gm a0 a1 (n : ℝ) (n : ℝ) ((tup2Arith realArith).ofInt n) := by
  dsimp [IsDD2Gm, tup2Arith, tup2Const, realArith, Arith.ofInt]
  exact ⟨by ring, by ring, by ring⟩

private lemma IsDD2Gm_id (y0 y1 : ℝ) :
    IsDD2Gm y0 y1 y0 y1 (tup2Id realArith y0 y1) := by
  dsimp [IsDD2Gm, tup2Id, realArith, Arith.ofInt]
  exact ⟨rfl, rfl, by ring⟩

private lemma IsDD2Gm_add {a0 a1 F0 F1 G0 G1 : ℝ} {t s : Tup2 ℝ}
    (ht : IsDD2Gm a0 a1 F0 F1 t) (hs : IsDD2Gm a0 a1 G0 G1 s) :
    IsDD2Gm a0 a1 (F0 + G0) (F1 + G1) ((tup2Arith realArith).add t s) := by
  rcases ht with ⟨rfl, rfl, ht01⟩; rcases hs with ⟨rfl, rfl, hs01⟩
  exact ⟨rfl, rfl, by dsimp [tup2Arith, realArith]; linear_combination ht01 + hs01⟩

private lemma IsDD2Gm_neg {a0 a1 F0 F1 : ℝ} {t : Tup2 ℝ} (ht : IsDD2Gm a0 a1 F0 F1 t) :
    IsDD2Gm a0 a1 (-F0) (-F1) ((tup2Arith realArith).neg t) := by
  rcases ht with ⟨rfl, rfl, ht01⟩
  exact ⟨rfl, rfl, by dsimp [tup2Arith, realArith]; linear_combination -ht01⟩

private lemma IsDD2Gm_sub {a0 a1 F0 F1 G0 G1 : ℝ} {t s : Tup2 ℝ}
    (ht : IsDD2Gm a0 a1 F0 F1 t) (hs : IsDD2Gm a0 a1 G0 G1 s) :
    IsDD2Gm a0 a1 (F0 - G0) (F1 - G1) ((tup2Arith realArith).sub t s) := by
  simpa only [sub_eq_add_neg, Arith.sub] using IsDD2Gm_add ht (IsDD2Gm_neg hs)

private lemma IsDD2Gm_mul {a0 a1 F0 F1 G0 G1 : ℝ} {t s : Tup2 ℝ}
    (ht : IsDD2Gm a0 a1 F0 F1 t) (hs : IsDD2Gm a0 a1 G0 G1 s) :
    IsDD2Gm a0 a1 (F0 * G0) (F1 * G1) ((tup2Arith realArith).mul t s) := by
  rcases ht with ⟨rfl, rfl, ht01⟩; rcases hs with ⟨rfl, rfl, hs01⟩
  exact ⟨rfl, rfl, by dsimp [tup2Arith, realArith]; linear_combination t.t0 * hs01 + s.t1 * ht01⟩

private lemma IsDD2Gm_sq {a0 a1 F0 F1 : ℝ} {t : Tup2 ℝ} (ht : IsDD2Gm a0 a1 F0 F1 t) :
    IsDD2Gm a0 a1 (F0 * F0) (F1 * F1) ((tup2Arith realArith).sq t) := by
  rcases ht with ⟨rfl, rfl, ht01⟩
  exact ⟨rfl, rfl, by dsimp [tup2Arith, realArith]; linear_combination (t.t0 + t.t1) * ht01⟩

private lemma IsDD2Gm_inv {a0 a1 F0 F1 : ℝ} {t : Tup2 ℝ}
    (ht : IsDD2Gm a0 a1 F0 F1 t) (h0 : F0 ≠ 0) (h1 : F1 ≠ 0) :
    IsDD2Gm a0 a1 F0⁻¹ F1⁻¹ ((tup2Arith realArith).inv t) := by
  rcases ht with ⟨rfl, rfl, ht01⟩
  refine ⟨rfl, rfl, ?_⟩
  dsimp [tup2Arith, realArith]
  field_simp
  linear_combination -ht01

private lemma IsDD2Gm_div {a0 a1 F0 F1 G0 G1 : ℝ} {t s : Tup2 ℝ}
    (ht : IsDD2Gm a0 a1 F0 F1 t) (hs : IsDD2Gm a0 a1 G0 G1 s) (h0 : G0 ≠ 0) (h1 : G1 ≠ 0) :
    IsDD2Gm a0 a1 (F0 / G0) (F1 / G1) ((tup2Arith realArith).div t s) := by
  simpa only [div_eq_mul_inv, Arith.div] using IsDD2Gm_mul ht (IsDD2Gm_inv hs h0 h1)

private lemma IsDD2Gm_sqrt {a0 a1 F0 F1 : ℝ} {t : Tup2 ℝ}
    (ht : IsDD2Gm a0 a1 F0 F1 t) (h0 : 0 ≤ F0) (h1 : 0 ≤ F1)
    (h01 : 0 < Real.sqrt F0 + Real.sqrt F1) :
    IsDD2Gm a0 a1 (Real.sqrt F0) (Real.sqrt F1) ((tup2Arith realArith).sqrt t) := by
  rcases ht with ⟨rfl, rfl, ht01⟩
  have hs0 := Real.sq_sqrt h0; have hs1 := Real.sq_sqrt h1
  refine ⟨rfl, rfl, ?_⟩
  dsimp [tup2Arith, realArith, Arith.div]
  rw [mul_right_comm, mul_inv_eq_iff_eq_mul₀ h01.ne']
  linear_combination ht01 - hs1 + hs0

private lemma IsDD2Gm_nmrGm {a0 a1 y0 y1 : ℝ} {y : Tup2 ℝ}
    (hty : IsDD2Gm a0 a1 y0 y1 y)
    (hy00 : 0 ≤ y0) (hy01 : y0 < 1)
    (hy10 : 0 ≤ y1) (hy11 : y1 ≤ 1) (w : Which) :
    IsDD2Gm a0 a1 (nmrGm realArith y0 w) (nmrGm realArith y1 w)
      (nmrGm (tup2Arith realArith) y w) := by
  have hone : IsDD2Gm a0 a1 1 1 ((tup2Arith realArith).ofInt 1) := by
    simpa using IsDD2Gm_ofInt a0 a1 1
  have htwo : IsDD2Gm a0 a1 2 2 ((tup2Arith realArith).ofInt 2) := by
    simpa using IsDD2Gm_ofInt a0 a1 2
  have hfour : IsDD2Gm a0 a1 4 4 ((tup2Arith realArith).ofInt 4) := by
    simpa using IsDD2Gm_ofInt a0 a1 4
  have hcL : IsDD2Gm a0 a1 (672 / 1000) (672 / 1000) ((tup2Arith realArith).ofRat 672 1000) := by
    simpa using IsDD2Gm_ofRat a0 a1 672 1000
  have hcU : IsDD2Gm a0 a1 (-174 / 1000) (-174 / 1000) ((tup2Arith realArith).ofRat (-174) 1000) := by
    simpa [neg_div] using IsDD2Gm_ofRat a0 a1 (-174) 1000
  have hcV : IsDD2Gm a0 a1 (197 / 1000) (197 / 1000) ((tup2Arith realArith).ofRat 197 1000) := by
    simpa using IsDD2Gm_ofRat a0 a1 197 1000
  have hc0_pos : 0 < Real.sqrt (1 - y0 * y0) := Real.sqrt_pos.mpr (by nlinarith)
  have hc1_nn : 0 ≤ Real.sqrt (1 - y1 * y1) := Real.sqrt_nonneg _
  have hc2 := IsDD2Gm_sub hone (IsDD2Gm_sq hty)
  have hc := IsDD2Gm_sqrt hc2 (by nlinarith) (by nlinarith) (by linarith)
  have hopc := IsDD2Gm_add hone hc
  have hopc0 : 1 + Real.sqrt (1 - y0 * y0) ≠ 0 := by linarith
  have hopc1 : 1 + Real.sqrt (1 - y1 * y1) ≠ 0 := by linarith
  have hay := IsDD2Gm_sub hone (IsDD2Gm_div hty hopc hopc0 hopc1)
  have hb := IsDD2Gm_mul (IsDD2Gm_mul htwo hty) hay
  have hla := IsDD2Gm_add (IsDD2Gm_add hcL (IsDD2Gm_mul hcU hb)) (IsDD2Gm_mul hcV (IsDD2Gm_sq hb))
  have hden_ne : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      1 + (2 * z * (1 - z / (1 + Real.sqrt (1 - z * z)))) *
        (672 / 1000 + (-174 / 1000) * (2 * z * (1 - z / (1 + Real.sqrt (1 - z * z)))) +
          (197 / 1000) * ((2 * z * (1 - z / (1 + Real.sqrt (1 - z * z)))) *
            (2 * z * (1 - z / (1 + Real.sqrt (1 - z * z)))))) ≠ 0 := by
    intro z hz0 hz1
    have hdz := (nmrGm_denom_pos hz0 hz1).2
    have hsq : z * z = z ^ 2 := by ring
    rw [hsq]
    have heq : 1 + 2 * z * (1 - z / (1 + Real.sqrt (1 - z ^ 2))) *
        (672 / 1000 + -174 / 1000 * (2 * z * (1 - z / (1 + Real.sqrt (1 - z ^ 2)))) +
          197 / 1000 * (2 * z * (1 - z / (1 + Real.sqrt (1 - z ^ 2))) *
            (2 * z * (1 - z / (1 + Real.sqrt (1 - z ^ 2)))))) =
      1 + 2 * z * (1 - z / (1 + Real.sqrt (1 - z ^ 2))) *
        ((672 / 1000 : ℝ) + (-174 / 1000) * (2 * z * (1 - z / (1 + Real.sqrt (1 - z ^ 2)))) +
          (197 / 1000) * (2 * z * (1 - z / (1 + Real.sqrt (1 - z ^ 2)))) ^ 2) := by ring
    rw [heq]; exact hdz.ne'
  have heta := IsDD2Gm_inv (IsDD2Gm_add hone (IsDD2Gm_mul hb hla))
    (hden_ne y0 hy00 hy01.le) (hden_ne y1 hy10 hy11)
  cases w
  · convert IsDD2Gm_mul (IsDD2Gm_mul (IsDD2Gm_mul hfour hay) (IsDD2Gm_add hty (IsDD2Gm_mul hay hla))) heta using 1 <;>
      simp [nmrGm, div_eq_mul_inv]
  · convert IsDD2Gm_mul (IsDD2Gm_mul hfour heta)
      (IsDD2Gm_add
        (IsDD2Gm_sub (IsDD2Gm_sub (IsDD2Gm_mul (IsDD2Gm_mul (IsDD2Gm_mul htwo hcL) hay) hla) hay)
          (IsDD2Gm_mul (IsDD2Gm_mul htwo hay) (IsDD2Gm_add hcU (IsDD2Gm_mul hcV hb))))
        (IsDD2Gm_div (IsDD2Gm_mul (IsDD2Gm_add hone hay) hla) hopc hopc0 hopc1)) using 1 <;>
      simp [nmrGm, div_eq_mul_inv]
  · convert IsDD2Gm_mul (IsDD2Gm_mul htwo hay)
      (IsDD2Gm_add hone (IsDD2Gm_mul (IsDD2Gm_sub (IsDD2Gm_mul htwo hc2) hone) heta)) using 1 <;>
      simp [nmrGm, div_eq_mul_inv]

/-! ## 6. Bridge from Real Case Evaluators & Low-`d` `Iv` Evaluators to `TwoPtIneqAt` -/

def TwoPtIneqAt (al la muEff d p0 p1 : ℝ) : Prop :=
  0 ≤ D_twoPt_gm p0 p1 d ∧
    muEff * (4 * d * (1 - d)) * sh_twoPt_gm p0 p1 ^ 2 ≤
      D_twoPt_gm p0 p1 d * (Spair_twoPt_gm al p0 p1 + la * D_twoPt_gm p0 p1 d)

theorem twoPtIneqAt_refl (al la muEff d p : ℝ) : TwoPtIneqAt al la muEff d p p := by
  have hD : D_twoPt_gm p p d = 0 := by unfold D_twoPt_gm; ring
  have hsh : sh_twoPt_gm p p = 0 := by unfold sh_twoPt_gm; ring
  have h1 : muEff * (4 * d * (1 - d)) * 0 ^ 2 = 0 := by ring
  have h2 : 0 * (Spair_twoPt_gm al p p + la * 0) = 0 := by ring
  refine ⟨by rw [hD], by rw [hD, hsh, h1, h2]⟩

theorem twoPtIneqAt_mono {al la0 la muEff mu0 d p0 p1 : ℝ}
    (h : TwoPtIneqAt al la0 mu0 d p0 p1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hla : la0 ≤ la) (hmu : muEff ≤ mu0) :
    TwoPtIneqAt al la muEff d p0 p1 := by
  refine ⟨h.1, ?_⟩
  have h1 : muEff * (4 * d * (1 - d)) * sh_twoPt_gm p0 p1 ^ 2 ≤
      mu0 * (4 * d * (1 - d)) * sh_twoPt_gm p0 p1 ^ 2 := by
    have : 0 ≤ (4 * d * (1 - d)) * sh_twoPt_gm p0 p1 ^ 2 :=
      mul_nonneg (by nlinarith) (sq_nonneg _)
    nlinarith
  have h2 : D_twoPt_gm p0 p1 d * (Spair_twoPt_gm al p0 p1 + la0 * D_twoPt_gm p0 p1 d) ≤
      D_twoPt_gm p0 p1 d * (Spair_twoPt_gm al p0 p1 + la * D_twoPt_gm p0 p1 d) := by
    have : 0 ≤ D_twoPt_gm p0 p1 d ^ 2 := sq_nonneg _
    nlinarith [h.1]
  exact h1.trans (h.2.trans h2)

theorem twoPtIneqAt_convex_al {alLo alHi al la muEff d p0 p1 : ℝ}
    (hlo : TwoPtIneqAt alLo la muEff d p0 p1)
    (hhi : TwoPtIneqAt alHi la muEff d p0 p1)
    (h1 : alLo ≤ al) (h2 : al ≤ alHi) :
    TwoPtIneqAt al la muEff d p0 p1 := by
  refine ⟨hlo.1, ?_⟩
  by_cases heq : alHi = alLo
  · have : al = alLo := by linarith
    subst this; exact hlo.2
  · have hpos : 0 < alHi - alLo := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr heq).symm
    set θ := (al - alLo) / (alHi - alLo)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
    have hθ1 : 0 ≤ 1 - θ := by
      have : 1 - θ = (alHi - al) / (alHi - alLo) := by dsimp [θ]; field_simp [hpos.ne']; ring
      rw [this]; exact div_nonneg (by linarith) hpos.le
    have hSp : Spair_twoPt_gm al p0 p1 =
        (1 - θ) * Spair_twoPt_gm alLo p0 p1 + θ * Spair_twoPt_gm alHi p0 p1 := by
      unfold Spair_twoPt_gm; dsimp [θ]; field_simp [hpos.ne']; ring
    have hc1 := mul_le_mul_of_nonneg_left hlo.2 hθ1
    have hc2 := mul_le_mul_of_nonneg_left hhi.2 hθ0
    rw [hSp]
    nlinarith

theorem twoPtIneqAt_mono_al_of_G_le {al0 al la muEff d p0 p1 : ℝ}
    (h : TwoPtIneqAt al0 la muEff d p0 p1)
    (hal : al0 ≤ al) (hG : G_kern p0 ≤ G_kern p1) :
    TwoPtIneqAt al la muEff d p0 p1 := by
  refine ⟨h.1, h.2.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ h.1
  unfold Spair_twoPt_gm
  nlinarith

private noncomputable def phiTupGmR (u v w : ℝ) : Tup ℝ :=
  let TA := tupArith realArith
  let st := sqrtTup realArith u w
  TA.mul (TA.mul (idTup realArith u w) st) (nmrGm TA (TA.mul st (Tup.const realArith v)) .M)

private noncomputable def chiTupGmR (u v w : ℝ) : Tup ℝ :=
  let TA := tupArith realArith
  let st := sqrtTup realArith u w
  TA.mul st (nmrGm TA (TA.mul st (Tup.const realArith v)) .R)

private lemma IsDDGm_phiTupGmR {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    IsDDGm (u * u) (w * w) 1
      (u * u * u * nmrGm realArith (u * v) .M)
      (w * w * w * nmrGm realArith (w * v) .M)
      (1 * 1 * 1 * nmrGm realArith (1 * v) .M)
      (phiTupGmR u v w) := by
  have hsq := IsDDGm_sqrtTup hu0 hw0.le (by linarith)
  have hnmr := IsDDGm_nmrGm (IsDDGm_mul hsq (IsDDGm_const _ _ _ v))
    (by positivity) (by nlinarith) (by positivity) (by nlinarith)
    (by positivity) (by linarith) .M
  exact IsDDGm_mul (IsDDGm_mul (IsDDGm_idTup u w) hsq) hnmr

private lemma IsDDGm_chiTupGmR {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    IsDDGm (u * u) (w * w) 1
      (u * nmrGm realArith (u * v) .R)
      (w * nmrGm realArith (w * v) .R)
      (1 * nmrGm realArith (1 * v) .R)
      (chiTupGmR u v w) := by
  have hsq := IsDDGm_sqrtTup hu0 hw0.le (by linarith)
  have hnmr := IsDDGm_nmrGm (IsDDGm_mul hsq (IsDDGm_const _ _ _ v))
    (by positivity) (by nlinarith) (by positivity) (by nlinarith)
    (by positivity) (by linarith) .R
  exact IsDDGm_mul hsq hnmr

private lemma mul_lt_one_of_lt {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (_hb0 : 0 ≤ b) (hb1 : b < 1) :
    a * b < 1 := by
  nlinarith

private lemma mul_le_one_of_le {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith

private lemma wstar_tstar_props {u d : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hd0 : 0 < d) (hd_half : d < 1 / 2) :
    0 < wstar realArith u d ∧ wstar realArith u d < 1 ∧ u < wstar realArith u d ∧
      wstar realArith u d * wstar realArith u d = u * u + d * (1 - u * u) ∧
    0 < tstar realArith u d ∧ tstar realArith u d < 1 ∧ u < tstar realArith u d ∧
      tstar realArith u d * tstar realArith u d = u * u + (1 - d) * (1 - u * u) := by
  have hom_pos : 0 < 1 - u * u := by nlinarith
  have hwa_eq : wstar realArith u d = Real.sqrt (u * u + d * (1 - u * u)) := by
    change Real.sqrt (u * u + d * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u))) = _
    congr 1; push_cast; ring
  have hwb_eq : tstar realArith u d = Real.sqrt (u * u + (1 - d) * (1 - u * u)) := by
    change Real.sqrt (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) +
      -(d * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)))) = _
    congr 1; push_cast; ring
  have hwa_pos : 0 < wstar realArith u d := by rw [hwa_eq]; exact Real.sqrt_pos.mpr (by nlinarith)
  have hwb_pos : 0 < tstar realArith u d := by rw [hwb_eq]; exact Real.sqrt_pos.mpr (by nlinarith)
  have hwa2 : wstar realArith u d * wstar realArith u d = u * u + d * (1 - u * u) := by
    rw [hwa_eq, ← sq, Real.sq_sqrt (by nlinarith)]
  have hwb2 : tstar realArith u d * tstar realArith u d = u * u + (1 - d) * (1 - u * u) := by
    rw [hwb_eq, ← sq, Real.sq_sqrt (by nlinarith)]
  exact ⟨hwa_pos, by nlinarith, by nlinarith, hwa2, hwb_pos, by nlinarith, by nlinarith, hwb2⟩

theorem pair1Gm_bridge {al la mu d p0 p1 : ℝ}
    (hd0 : 0 < d) (hd_half : d < 1 / 2)
    (hp0 : 0 ≤ p0) (hp01 : p0 < p1) (hp1_c1 : p1 ≤ (13 / 16) ^ 2)
    (hZ : 0 < (pair1Gm realArith al la mu (Real.sqrt (p0 / p1)) (Real.sqrt p1) d).1)
    (hE : 0 < (pair1Gm realArith al la mu (Real.sqrt (p0 / p1)) (Real.sqrt p1) d).2) :
    TwoPtIneqAt al la mu d p0 p1 := by
  have hp1_pos : 0 < p1 := lt_of_le_of_lt hp0 hp01
  set v := Real.sqrt p1
  set u := Real.sqrt (p0 / p1)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hp1_pos
  have hv_le : v ≤ 13 / 16 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 16)]; exact Real.sqrt_le_sqrt hp1_c1
  have hv_lt1 : v < 1 := by linarith
  have hv2 : v ^ 2 = p1 := Real.sq_sqrt hp1_pos.le
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = p0 / p1 := Real.sq_sqrt (div_nonneg hp0 hp1_pos.le)
  have hu2_lt1 : u ^ 2 < 1 := by rw [hu2, div_lt_one hp1_pos]; exact hp01
  have hu_lt1 : u < 1 := by nlinarith
  have hom_pos : 0 < 1 - u * u := by nlinarith
  have hvu2 : (v * u) ^ 2 = p0 := by
    calc (v * u) ^ 2 = v ^ 2 * u ^ 2 := by ring
      _ = p1 * (p0 / p1) := by rw [hv2, hu2]
      _ = p0 := mul_div_cancel₀ p0 hp1_pos.ne'
  obtain ⟨hwa_pos, hwa_lt1, _, hwa2, hwb_pos, hwb_lt1, _, hwb2⟩ :=
    wstar_tstar_props hu_nn hu_lt1 hd0 hd_half
  set wa := wstar realArith u d
  set wb := tstar realArith u d
  have hphi_a := IsDDGm_phiTupGmR hu_nn hu_lt1 hv_pos.le hv_lt1 hwa_pos hwa_lt1
  have hphi_b := IsDDGm_phiTupGmR hu_nn hu_lt1 hv_pos.le hv_lt1 hwb_pos hwb_lt1
  have hca := IsDDGm_second_conv hphi_a hwa2
  have hcb := IsDDGm_second_conv hphi_b hwb2
  have hF := hphi_a.2.2.2.2.1
  have hGp0 : G_kern p0 = (2688 / 1000 : ℝ) * (v * u) ^ 2 - (v * u) ^ 3 * nmrGm realArith (v * u) .M := by
    rw [← hvu2]; exact G_kern_sq_eq_M (by positivity) (mul_le_one_of_le hv_lt1.le hu_nn hu_lt1.le)
  have hGp1 : G_kern p1 = (2688 / 1000 : ℝ) * v ^ 2 - v ^ 3 * nmrGm realArith v .M := by
    rw [← hv2]; exact G_kern_sq_eq_M hv_pos.le hv_lt1.le
  have hpd_eq : p0 + d * (p1 - p0) = (v * wa) ^ 2 := by
    linear_combination -hvu2 - d * hv2 + d * hvu2 - v ^ 2 * hwa2
  have hpt_eq : p1 - d * (p1 - p0) = (v * wb) ^ 2 := by
    linear_combination -hvu2 - (1 - d) * hv2 + (1 - d) * hvu2 - v ^ 2 * hwb2
  have hGpd : G_kern (p0 + d * (p1 - p0)) =
      (2688 / 1000 : ℝ) * (v * wa) ^ 2 - (v * wa) ^ 3 * nmrGm realArith (v * wa) .M := by
    rw [hpd_eq]; exact G_kern_sq_eq_M (by positivity) (mul_le_one_of_le hv_lt1.le hwa_pos.le hwa_lt1.le)
  have hGpt : G_kern (p1 - d * (p1 - p0)) =
      (2688 / 1000 : ℝ) * (v * wb) ^ 2 - (v * wb) ^ 3 * nmrGm realArith (v * wb) .M := by
    rw [hpt_eq]; exact G_kern_sq_eq_M (by positivity) (mul_le_one_of_le hv_lt1.le hwb_pos.le hwb_lt1.le)
  simp only [mul_comm u v, mul_comm wa v, mul_comm wb v, one_mul] at hca hcb hF
  have hp1_1 : (pair1Gm realArith al la mu u v d).1 =
      ((phiTupGmR u v wa).t012 + (phiTupGmR u v wb).t012) / 8 := by
    dsimp only [wa, wb]
    unfold pair1Gm phiTupGmR
    dsimp only []
    generalize (let TA := tupArith realArith; let st := sqrtTup realArith u (wstar realArith u d);
      TA.mul (TA.mul (idTup realArith u (wstar realArith u d)) st)
        (nmrGm TA (TA.mul st (Tup.const realArith v)) .M)).t012 = za
    generalize (let TA := tupArith realArith; let st := sqrtTup realArith u (tstar realArith u d);
      TA.mul (TA.mul (idTup realArith u (tstar realArith u d)) st)
        (nmrGm TA (TA.mul st (Tup.const realArith v)) .M)).t012 = zb
    simp only [realArith_div, realArith_add, realArith_ofInt]; push_cast; ring
  have hp1_2 : (pair1Gm realArith al la mu u v d).2 =
      (pair1Gm realArith al la mu u v d).1 *
        (al * ((2688 / 1000 : ℝ) - v * nmrGm realArith v .M) +
          (1 - al) * (u * u) * ((2688 / 1000 : ℝ) - v * u * nmrGm realArith (v * u) .M)) +
      la * (4 * d * (1 - d)) * v * (1 - u * u) ^ 2 * (pair1Gm realArith al la mu u v d).1 ^ 2 -
      mu * v * (phiTupGmR u v wa).t02 ^ 2 / (2688 / 1000 : ℝ) ^ 2 := by
    rw [hp1_1]
    dsimp only [wa, wb]
    unfold pair1Gm phiTupGmR
    dsimp only [s2of]
    generalize (let TA := tupArith realArith; let st := sqrtTup realArith u (wstar realArith u d);
      TA.mul (TA.mul (idTup realArith u (wstar realArith u d)) st)
        (nmrGm TA (TA.mul st (Tup.const realArith v)) .M)).t012 = za
    generalize (let TA := tupArith realArith; let st := sqrtTup realArith u (tstar realArith u d);
      TA.mul (TA.mul (idTup realArith u (tstar realArith u d)) st)
        (nmrGm TA (TA.mul st (Tup.const realArith v)) .M)).t012 = zb
    generalize (let TA := tupArith realArith; let st := sqrtTup realArith u (wstar realArith u d);
      TA.mul (TA.mul (idTup realArith u (wstar realArith u d)) st)
        (nmrGm TA (TA.mul st (Tup.const realArith v)) .M)).t02 = fv
    simp only [realArith_ofRat, realArith_ofInt, realArith_add, realArith_sub,
      realArith_mul, realArith_sq, realArith_div]
    generalize nmrGm realArith v .M = mv, nmrGm realArith (v * u) .M = mvu
    push_cast; ring
  have hD_eq : D_twoPt_gm p0 p1 d =
      4 * d * (1 - d) * v ^ 3 * (1 - u * u) ^ 2 * (pair1Gm realArith al la mu u v d).1 := by
    unfold D_twoPt_gm
    rw [hp1_1, hGp0, hGp1, hGpd, hGpt]
    linear_combination -(v ^ 3 / 2) * (hca + hcb) + ((2688 / 1000 : ℝ) * v ^ 2 / 2) * (hwa2 + hwb2)
  have hS_eq : Spair_twoPt_gm al p0 p1 =
      v ^ 2 * (al * ((2688 / 1000 : ℝ) - v * nmrGm realArith v .M) +
        (1 - al) * (u * u) * ((2688 / 1000 : ℝ) - v * u * nmrGm realArith (v * u) .M)) := by
    unfold Spair_twoPt_gm; rw [hGp0, hGp1]
    generalize nmrGm realArith v .M = mv, nmrGm realArith (v * u) .M = mvu; ring
  have hW_eq : sh_twoPt_gm p0 p1 =
      v ^ 3 * (1 - u * u) * (phiTupGmR u v wa).t02 / (2688 / 1000 : ℝ) := by
    unfold sh_twoPt_gm cL_gm
    rw [hGp0, hGp1, ← hv2, ← hvu2]
    generalize (phiTupGmR u v wa).t02 = fv, nmrGm realArith v .M = mv,
      nmrGm realArith (v * u) .M = mvu at hF ⊢
    linear_combination -(v ^ 3 / (2688 / 1000 : ℝ)) * hF
  have hE_eq : D_twoPt_gm p0 p1 d * (Spair_twoPt_gm al p0 p1 + la * D_twoPt_gm p0 p1 d) -
      mu * (4 * d * (1 - d)) * sh_twoPt_gm p0 p1 ^ 2 =
      4 * d * (1 - d) * v ^ 5 * (1 - u * u) ^ 2 * (pair1Gm realArith al la mu u v d).2 := by
    rw [hD_eq, hS_eq, hW_eq, hp1_2]
    generalize (pair1Gm realArith al la mu u v d).1 = zv, (phiTupGmR u v wa).t02 = fv,
      nmrGm realArith v .M = mv, nmrGm realArith (v * u) .M = mvu
    ring
  have h1d : 0 < 1 - d := by linarith only [hd_half]
  refine ⟨by rw [hD_eq]; positivity, ?_⟩
  have hpos_rhs : 0 < 4 * d * (1 - d) * v ^ 5 * (1 - u * u) ^ 2 *
      (pair1Gm realArith al la mu u v d).2 := by positivity
  linarith only [hE_eq, hpos_rhs]

theorem g0SubVFvIv_bridge {b : DBox} {p : Fin 3 → ℝ} (hp : b.box.mem p)
    (h1 : Iv.posB (g0SubVFvIv (dboxIv0 b) (dboxIv1 b) (dboxIv2 b)).1 = true)
    (_h2 : Iv.posB (g0SubVFvIv (dboxIv0 b) (dboxIv1 b) (dboxIv2 b)).2 = true) :
    0 ≤ p 0 → p 0 < 1 → 0 ≤ p 1 → p 1 ≤ 13 / 16 →
      G_kern ((p 1 * p 0) ^ 2) ≤ G_kern (p 1 ^ 2) := by
  intro hu0 hu1 hv0 hv1
  set u := p 0; set v := p 1
  have hU := dboxIv0_mem hp; have hV := dboxIv1_mem hp
  have hR := ivArith_rel
  have hT2 := tup2Arith_rel hR
  have hone := hR.ofInt 1
  have hg0 := hR.ofRat 2688 1000
  have hopu := hR.add hone hU
  have hmt_mem := nmrGm_rel hT2 (tup2Id_rel hR (hR.mul hV hU) hV) .M
  have hFv_mem := hR.add (hR.mul (hR.add hone (hR.div (hR.sq hU) hopu)) hmt_mem.t1)
    (hR.mul (hR.div (hR.mul (hR.mul (hR.sq hU) hU) hV) hopu) hmt_mem.t01)
  have hres_mem := hR.sub hg0 (hR.mul hV hFv_mem)
  have hpos := Iv.pos_of_posB h1 hres_mem
  have hv_lt1 : v < 1 := by linarith
  have hdd := IsDD2Gm_nmrGm (IsDD2Gm_id (v * u) v)
    (by positivity) (by nlinarith) hv0 hv_lt1.le .M
  rcases hdd with ⟨hmt0, hmt1, hmt01⟩
  have hopu_ne : 1 + u ≠ 0 := by linarith
  have hGp0 := G_kern_sq_eq_M (y := v * u) (by positivity) (by nlinarith)
  have hGp1 := G_kern_sq_eq_M (y := v) hv0 hv_lt1.le
  set mtR := nmrGm (tup2Arith realArith) (tup2Id realArith (v * u) v) .M
  have hpos' : 0 < (2688 / 1000 : ℝ) -
      v * ((1 + u ^ 2 / (1 + u)) * mtR.t1 + u ^ 3 * v / (1 + u) * mtR.t01) := by
    convert hpos using 1
    simp only [realArith_ofRat, realArith_ofInt, realArith_add, realArith_sub,
      realArith_mul, realArith_sq, realArith_div]
    change _ = _ - v * (_ * mtR.t1 + _ * mtR.t01)
    generalize mtR.t1 = m1, mtR.t01 = m01
    push_cast; ring
  have hid : G_kern (v ^ 2) - G_kern ((v * u) ^ 2) =
      v ^ 2 * (1 - u ^ 2) *
        ((2688 / 1000 : ℝ) - v * ((1 + u ^ 2 / (1 + u)) * mtR.t1 + u ^ 3 * v / (1 + u) * mtR.t01)) := by
    have hmt01' : mtR.t01 * (v - v * u) = mtR.t1 - mtR.t0 := by
      change (nmrGm (tup2Arith realArith) (tup2Id realArith (v * u) v) .M).t01 * _ = _ at hmt01
      rw [← hmt0, ← hmt1] at hmt01; exact hmt01
    rw [hGp1, hGp0, ← hmt0, ← hmt1]
    generalize mtR.t0 = m0, mtR.t1 = m1, mtR.t01 = m01 at hmt01' ⊢
    field_simp [hopu_ne]
    linear_combination 1000 * v ^ 3 * u ^ 3 * (1 + u) * hmt01'
  have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith
  have hdiff_nn : 0 ≤ G_kern (v ^ 2) - G_kern ((v * u) ^ 2) := by rw [hid]; positivity
  linarith

theorem corner1GmIv_bridge {b : DBox} {p : Fin 3 → ℝ} (hp : b.box.mem p)
    (h1 : Iv.posB (corner1GmIv (dboxIv0 b) (dboxIv1 b) (dboxIv2 b)).1 = true)
    (h2 : Iv.posB (corner1GmIv (dboxIv0 b) (dboxIv1 b) (dboxIv2 b)).2 = true) :
    0 ≤ p 0 → p 0 < 1 → 0 < p 1 → p 1 ≤ 13 / 16 → 0 < p 2 → p 2 < 1 / 2 →
      0 < (evGm1Univ ℝ realArith (p 0) (p 1) (p 2)).1 ∧
      0 < (evGm1Univ ℝ realArith (p 0) (p 1) (p 2)).2 := by
  intro hu0 hu1 hv0 hv1 hd0 hd_half
  set u := p 0; set v := p 1; set d := p 2
  have hU := dboxIv0_mem hp; have hV := dboxIv1_mem hp; have hD := dboxIv2_mem hp
  have hR := ivArith_rel; have hTA := tupArith_rel hR
  have hone := hR.ofInt 1
  have hal := hR.ofRat 70 100; have hla := hR.ofRat 815 1000; have hmu := hR.ofRat 80654 100000
  have hg0 := hR.ofRat 2688 1000; have hg0sq := hR.sq hg0
  have hs2 := s2of_rel hR hD; have hom := hR.sub hone (hR.sq hU)
  have evalW_eq : ∀ {w : ℝ} {W : Iv}, W.mem w → 0 < w → w < 1 → u < w →
      let ytI : Tup Iv := ⟨ivArith.mul (dboxIv1 b) (dboxIv0 b), ivArith.mul (dboxIv1 b) W,
        dboxIv1 b, ivArith.ofInt 1, ivArith.ofInt 1, ivArith.ofInt 1, ivArith.ofInt 0⟩
      let mtI := nmrGm (tupArith ivArith) ytI .M
      let thI := Iv.meet (ivArith.div (dboxIv0 b) (ivArith.add (dboxIv0 b) W)) ivUnit
      let opwI := ivArith.add (ivArith.ofInt 1) W
      let opuI := ivArith.add (ivArith.ofInt 1) (dboxIv0 b)
      let D12I := ivArith.add (ivArith.mul (ivArith.add (ivArith.ofInt 1) (ivArith.div (ivArith.sq W) opwI)) mtI.t2)
        (ivArith.mul (ivArith.div (ivArith.mul (ivArith.mul (ivArith.sq W) W) (dboxIv1 b)) opwI) mtI.t12)
      let D02I := ivArith.add (ivArith.mul (ivArith.add (ivArith.ofInt 1) (ivArith.div (ivArith.sq (dboxIv0 b)) opuI)) mtI.t2)
        (ivArith.mul (ivArith.div (ivArith.mul (ivArith.mul (ivArith.sq (dboxIv0 b)) (dboxIv0 b)) (dboxIv1 b)) opuI) mtI.t02)
      let utI := ivArith.mul (dboxIv0 b) thI
      let D01I := ivArith.add (ivArith.mul (ivArith.add W utI) mtI.t1)
        (ivArith.mul (ivArith.mul (ivArith.mul (dboxIv0 b) utI) (dboxIv1 b)) mtI.t01)
      (ivArith.div (ivArith.sub D12I D01I) (ivArith.sub (ivArith.ofInt 1) (ivArith.sq (dboxIv0 b)))).mem
        (phiTupGmR u v w).t012 ∧
      D02I.mem (phiTupGmR u v w).t02 := by
    intro w W hW hw0 hw1 huw_lt
    have hyt_rel : TupRel (fun x I => I.mem x) ⟨v * u, v * w, v, 1, 1, 1, 0⟩
        ⟨ivArith.mul (dboxIv1 b) (dboxIv0 b), ivArith.mul (dboxIv1 b) W, dboxIv1 b,
          ivArith.ofInt 1, ivArith.ofInt 1, ivArith.ofInt 1, ivArith.ofInt 0⟩ :=
      ⟨hR.mul hV hU, hR.mul hV hW, hV,
       by simpa using hone, by simpa using hone,
       by simpa using hone, by simpa using hR.ofInt 0⟩
    have hmt_rel := nmrGm_rel hTA hyt_rel .M
    have huw_pos : 0 < u + w := by linarith
    have hth_mem : (Iv.meet (ivArith.div (dboxIv0 b) (ivArith.add (dboxIv0 b) W)) ivUnit).mem
        (u / (u + w)) :=
      Iv.mem_meet (hR.div hU (hR.add hU hW))
        (ivUnit_mem (div_nonneg hu0 huw_pos.le) ((div_le_one huw_pos).mpr (by linarith)))
    have hopw := hR.add hone hW; have hopu := hR.add hone hU
    have hD12 := hR.add (hR.mul (hR.add hone (hR.div (hR.sq hW) hopw)) hmt_rel.t2)
      (hR.mul (hR.div (hR.mul (hR.mul (hR.sq hW) hW) hV) hopw) hmt_rel.t12)
    have hD02 := hR.add (hR.mul (hR.add hone (hR.div (hR.sq hU) hopu)) hmt_rel.t2)
      (hR.mul (hR.div (hR.mul (hR.mul (hR.sq hU) hU) hV) hopu) hmt_rel.t02)
    have hut := hR.mul hU hth_mem
    have hD01 := hR.add (hR.mul (hR.add hW hut) hmt_rel.t1)
      (hR.mul (hR.mul (hR.mul hU hut) hV) hmt_rel.t01)
    have hD012 := hR.div (hR.sub hD12 hD01) hom
    have hv_lt1 : v < 1 := by linarith
    have hyt_dd : IsDDGm (v * u) (v * w) v (v * u) (v * w) v ⟨v * u, v * w, v, 1, 1, 1, 0⟩ :=
      ⟨rfl, rfl, rfl, by ring, by ring, by ring, by ring⟩
    have hmt_dd := IsDDGm_nmrGm hyt_dd (by positivity) (by nlinarith)
      (by positivity) (by nlinarith) hv0.le hv_lt1.le .M
    have hphi_dd := IsDDGm_phiTupGmR hu0 hu1 hv0.le hv_lt1 hw0 hw1
    rcases hmt_dd with ⟨hm0, hm1, hm2, hm01, hm02, hm12, _⟩
    rcases hphi_dd with ⟨_, _, _, hp01, hp02, hp12, hp012⟩
    simp only [mul_comm u v, mul_comm w v, one_mul] at hp01 hp02 hp12 hp012
    have hopu_ne : 1 + u ≠ 0 := by linarith
    have hopw_ne : 1 + w ≠ 0 := by linarith
    have huw_ne : u + w ≠ 0 := huw_pos.ne'
    have hom_ne : 1 - u * u ≠ 0 := sub_ne_zero.mpr (mul_lt_one_of_lt hu0 hu1 hu0 hu1).ne'
    have h1w2_ne : 1 - w * w ≠ 0 := sub_ne_zero.mpr (mul_lt_one_of_lt hw0.le hw1 hw0.le hw1).ne'
    have hwu2_ne : w * w - u * u ≠ 0 := sub_ne_zero.mpr (mul_self_lt_mul_self hu0 huw_lt).ne'
    rw [← hm0, ← hm2] at hm02
    rw [← hm1, ← hm2] at hm12
    rw [← hm0, ← hm1] at hm01
    set mtR := nmrGm (tupArith realArith) ⟨v * u, v * w, v, 1, 1, 1, 0⟩ .M
    have hD02_eq' : (1 + u * u / (1 + u)) * mtR.t2 + u * u * u * v / (1 + u) * mtR.t02 =
        (phiTupGmR u v w).t02 := by
      apply mul_right_cancel₀ hom_ne
      rw [hp02, ← hm0, ← hm2]
      generalize mtR.t0 = m0, mtR.t2 = m2, mtR.t02 = m02 at hm02 ⊢
      field_simp [hopu_ne]
      linear_combination u ^ 3 * (1 + u) * hm02
    have hD12_eq' : (1 + w * w / (1 + w)) * mtR.t2 + w * w * w * v / (1 + w) * mtR.t12 =
        (phiTupGmR u v w).t12 := by
      apply mul_right_cancel₀ h1w2_ne
      rw [hp12, ← hm1, ← hm2]
      generalize mtR.t1 = m1, mtR.t2 = m2, mtR.t12 = m12 at hm12 ⊢
      field_simp [hopw_ne]
      linear_combination w ^ 3 * (1 + w) * hm12
    have hD01_eq' : (w + u * (u / (u + w))) * mtR.t1 + u * (u * (u / (u + w))) * v * mtR.t01 =
        (phiTupGmR u v w).t01 := by
      apply mul_right_cancel₀ hwu2_ne
      rw [hp01, ← hm0, ← hm1]
      generalize mtR.t0 = m0, mtR.t1 = m1, mtR.t01 = m01 at hm01 ⊢
      field_simp [huw_ne]
      linear_combination u ^ 3 * (u + w) * hm01
    have hD012_eq' : ((phiTupGmR u v w).t12 - (phiTupGmR u v w).t01) / (1 - u * u) =
        (phiTupGmR u v w).t012 := by
      rw [div_eq_iff hom_ne]; exact hp012.symm
    refine ⟨?_, ?_⟩
    · convert hD012 using 1
      rw [← hD012_eq', ← hD12_eq', ← hD01_eq']
      simp only [realArith_ofInt, realArith_add, realArith_sub, realArith_mul, realArith_sq, realArith_div]
      generalize mtR.t1 = m1, mtR.t2 = m2, mtR.t01 = m01, mtR.t12 = m12; push_cast; ring
    · convert hD02 using 1
      rw [← hD02_eq']
      simp only [realArith_ofInt, realArith_add, realArith_mul, realArith_sq, realArith_div]
      generalize mtR.t2 = m2, mtR.t02 = m02; push_cast; ring
  obtain ⟨hwa_pos, hwa_lt1, hwa_gt_u, _, hwb_pos, hwb_lt1, hwb_gt_u, _⟩ :=
    wstar_tstar_props hu0 hu1 hd0 hd_half
  have ⟨ha1, ha2⟩ := evalW_eq (wstar_rel hR hU hD) hwa_pos hwa_lt1 hwa_gt_u
  have ⟨hb1, _⟩ := evalW_eq (tstar_rel hR hU hD) hwb_pos hwb_lt1 hwb_gt_u
  have hZ_mem := hR.div (hR.add ha1 hb1) (hR.ofInt 8)
  have hvu := hR.mul hV hU
  have hsig := hR.add (hR.mul hal (hR.sub hg0 (hR.mul hV (nmrGm_rel hR hV .M))))
    (hR.mul (hR.mul (hR.sub hone hal) (hR.sq hU)) (hR.sub hg0 (hR.mul hvu (nmrGm_rel hR hvu .M))))
  have hE_mem := hR.sub (hR.add (hR.mul hZ_mem hsig)
    (hR.mul (hR.mul (hR.mul (hR.mul hla hs2) hV) (hR.sq hom)) (hR.sq hZ_mem)))
    (hR.div (hR.mul (hR.mul hmu hV) (hR.sq ha2)) hg0sq)
  exact ⟨Iv.pos_of_posB h1 hZ_mem, Iv.pos_of_posB h2 hE_mem⟩

theorem pair2Gm_bridge {al la mu d p0 p1 : ℝ}
    (hd0 : 0 < d) (hd_half : d < 1 / 2)
    (_hp0 : 0 ≤ p0) (hp01 : p0 < p1) (hp1 : p1 ≤ 1) (hp0_c2 : 1 - p0 ≤ (13 / 16) ^ 2)
    (hZ : 0 < (pair2Gm realArith al la mu (Real.sqrt ((1 - p1) / (1 - p0))) (Real.sqrt (1 - p0)) d).1)
    (hE : 0 < (pair2Gm realArith al la mu (Real.sqrt ((1 - p1) / (1 - p0))) (Real.sqrt (1 - p0)) d).2) :
    TwoPtIneqAt al la mu d p0 p1 := by
  have h1p0_pos : 0 < 1 - p0 := by linarith
  set v := Real.sqrt (1 - p0)
  set u := Real.sqrt ((1 - p1) / (1 - p0))
  have hv_pos : 0 < v := Real.sqrt_pos.mpr h1p0_pos
  have hv_le : v ≤ 13 / 16 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 16)]; exact Real.sqrt_le_sqrt hp0_c2
  have hv_lt1 : v < 1 := by linarith
  have hv2 : v ^ 2 = 1 - p0 := Real.sq_sqrt h1p0_pos.le
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = (1 - p1) / (1 - p0) := Real.sq_sqrt (div_nonneg (by linarith) h1p0_pos.le)
  have hu2_lt1 : u ^ 2 < 1 := by rw [hu2, div_lt_one h1p0_pos]; linarith
  have hu_lt1 : u < 1 := by nlinarith
  have hom_pos : 0 < 1 - u * u := by nlinarith
  have hvu2 : (v * u) ^ 2 = 1 - p1 := by
    calc (v * u) ^ 2 = v ^ 2 * u ^ 2 := by ring
      _ = (1 - p0) * ((1 - p1) / (1 - p0)) := by rw [hv2, hu2]
      _ = 1 - p1 := mul_div_cancel₀ (1 - p1) h1p0_pos.ne'
  obtain ⟨hwa_pos, hwa_lt1, _, hwa2, hwb_pos, hwb_lt1, _, hwb2⟩ :=
    wstar_tstar_props hu_nn hu_lt1 hd0 hd_half
  set wa := wstar realArith u d
  set wb := tstar realArith u d
  have hchi_a := IsDDGm_chiTupGmR hu_nn hu_lt1 hv_pos.le hv_lt1 hwa_pos hwa_lt1
  have hchi_b := IsDDGm_chiTupGmR hu_nn hu_lt1 hv_pos.le hv_lt1 hwb_pos hwb_lt1
  have hca := IsDDGm_second_conv hchi_a hwa2
  have hcb := IsDDGm_second_conv hchi_b hwb2
  have hF := hchi_a.2.2.2.2.1
  simp only [mul_comm u v, mul_comm wa v, mul_comm wb v, one_mul] at hca hcb hF
  have hp0_eq : p0 = 1 - v ^ 2 := by linarith only [hv2]
  have hp1_eq : p1 = 1 - (v * u) ^ 2 := by linarith only [hvu2]
  have hpd_eq : p0 + d * (p1 - p0) = 1 - (v * wb) ^ 2 := by
    rw [hp0_eq, hp1_eq]; linear_combination v ^ 2 * hwb2
  have hpt_eq : p1 - d * (p1 - p0) = 1 - (v * wa) ^ 2 := by
    rw [hp0_eq, hp1_eq]; linear_combination v ^ 2 * hwa2
  have hGp0 : G_kern p0 = v * nmrGm realArith v .R := by
    rw [hp0_eq]; exact G_kern_one_sub_sq_eq_R hv_pos.le hv_lt1.le
  have hGp1 : G_kern p1 = (v * u) * nmrGm realArith (v * u) .R := by
    rw [hp1_eq]; exact G_kern_one_sub_sq_eq_R (by positivity) (mul_le_one_of_le hv_lt1.le hu_nn hu_lt1.le)
  have hGpd : G_kern (p0 + d * (p1 - p0)) = (v * wb) * nmrGm realArith (v * wb) .R := by
    rw [hpd_eq]; exact G_kern_one_sub_sq_eq_R (by positivity) (mul_le_one_of_le hv_lt1.le hwb_pos.le hwb_lt1.le)
  have hGpt : G_kern (p1 - d * (p1 - p0)) = (v * wa) * nmrGm realArith (v * wa) .R := by
    rw [hpt_eq]; exact G_kern_one_sub_sq_eq_R (by positivity) (mul_le_one_of_le hv_lt1.le hwa_pos.le hwa_lt1.le)
  have hp2_1 : (pair2Gm realArith al la mu u v d).1 =
      -((chiTupGmR u v wa).t012 + (chiTupGmR u v wb).t012) / 8 := by
    dsimp only [wa, wb]
    unfold pair2Gm chiTupGmR
    dsimp only []
    generalize (let TA := tupArith realArith; let st := sqrtTup realArith u (wstar realArith u d);
      TA.mul st (nmrGm TA (TA.mul st (Tup.const realArith v)) .R)).t012 = za
    generalize (let TA := tupArith realArith; let st := sqrtTup realArith u (tstar realArith u d);
      TA.mul st (nmrGm TA (TA.mul st (Tup.const realArith v)) .R)).t012 = zb
    simp only [realArith_div, realArith_neg, realArith_add, realArith_ofInt]; push_cast; ring
  have hp2_2 : (pair2Gm realArith al la mu u v d).2 =
      (pair2Gm realArith al la mu u v d).1 *
        ((al * u * nmrGm realArith (v * u) .R + (1 - al) * nmrGm realArith v .R) +
          la * (4 * d * (1 - d)) * (1 - u * u) ^ 2 * (pair2Gm realArith al la mu u v d).1) -
      mu * (v + (chiTupGmR u v wa).t02 / (2688 / 1000 : ℝ)) ^ 2 := by
    rw [hp2_1]
    dsimp only [wa, wb]
    unfold pair2Gm chiTupGmR
    dsimp only [s2of]
    generalize (let TA := tupArith realArith; let st := sqrtTup realArith u (wstar realArith u d);
      TA.mul st (nmrGm TA (TA.mul st (Tup.const realArith v)) .R)).t012 = za
    generalize (let TA := tupArith realArith; let st := sqrtTup realArith u (tstar realArith u d);
      TA.mul st (nmrGm TA (TA.mul st (Tup.const realArith v)) .R)).t012 = zb
    generalize (let TA := tupArith realArith; let st := sqrtTup realArith u (wstar realArith u d);
      TA.mul st (nmrGm TA (TA.mul st (Tup.const realArith v)) .R)).t02 = fv
    simp only [realArith_ofRat, realArith_ofInt, realArith_add, realArith_neg, realArith_sub,
      realArith_mul, realArith_sq, realArith_div]
    generalize nmrGm realArith v .R = rv, nmrGm realArith (v * u) .R = rvu
    push_cast; ring
  have hD_eq : D_twoPt_gm p0 p1 d =
      4 * d * (1 - d) * v * (1 - u * u) ^ 2 * (pair2Gm realArith al la mu u v d).1 := by
    unfold D_twoPt_gm
    rw [hp2_1, hGp0, hGp1, hGpd, hGpt]
    linear_combination (v / 2) * (hca + hcb)
  have hS_eq : Spair_twoPt_gm al p0 p1 =
      v * (al * u * nmrGm realArith (v * u) .R + (1 - al) * nmrGm realArith v .R) := by
    unfold Spair_twoPt_gm; rw [hGp0, hGp1]
    generalize nmrGm realArith v .R = rv, nmrGm realArith (v * u) .R = rvu; ring
  have hW_eq : sh_twoPt_gm p0 p1 =
      v * (1 - u * u) * (v + (chiTupGmR u v wa).t02 / (2688 / 1000 : ℝ)) := by
    unfold sh_twoPt_gm cL_gm
    rw [hGp0, hGp1, hp0_eq, hp1_eq]
    generalize (chiTupGmR u v wa).t02 = fv, nmrGm realArith v .R = rv,
      nmrGm realArith (v * u) .R = rvu at hF ⊢
    linear_combination -(v / (2688 / 1000 : ℝ)) * hF
  have hE_eq : D_twoPt_gm p0 p1 d * (Spair_twoPt_gm al p0 p1 + la * D_twoPt_gm p0 p1 d) -
      mu * (4 * d * (1 - d)) * sh_twoPt_gm p0 p1 ^ 2 =
      4 * d * (1 - d) * v ^ 2 * (1 - u * u) ^ 2 * (pair2Gm realArith al la mu u v d).2 := by
    rw [hD_eq, hS_eq, hW_eq, hp2_2]
    generalize (pair2Gm realArith al la mu u v d).1 = zv, (chiTupGmR u v wa).t02 = fv,
      nmrGm realArith v .R = rv, nmrGm realArith (v * u) .R = rvu
    ring
  have h1d : 0 < 1 - d := by linarith only [hd_half]
  refine ⟨by rw [hD_eq]; positivity, ?_⟩
  have hpos_rhs : 0 < 4 * d * (1 - d) * v ^ 2 * (1 - u * u) ^ 2 *
      (pair2Gm realArith al la mu u v d).2 := by positivity
  linarith only [hE_eq, hpos_rhs]

theorem pair2GmEnv_bridge {alLo alHi al la mu d p0 p1 : ℝ}
    (hd0 : 0 < d) (hd_half : d < 1 / 2)
    (hp0 : 0 ≤ p0) (hp01 : p0 < p1) (hp1 : p1 ≤ 1) (hp0_c2 : 1 - p0 ≤ (13 / 16) ^ 2)
    (hal1 : alLo ≤ al) (hal2 : al ≤ alHi)
    (h1 : 0 < (pair2GmEnv realArith alLo alHi la mu (Real.sqrt ((1 - p1) / (1 - p0))) (Real.sqrt (1 - p0)) d).1)
    (h2 : 0 < (pair2GmEnv realArith alLo alHi la mu (Real.sqrt ((1 - p1) / (1 - p0))) (Real.sqrt (1 - p0)) d).2.1)
    (h3 : 0 < (pair2GmEnv realArith alLo alHi la mu (Real.sqrt ((1 - p1) / (1 - p0))) (Real.sqrt (1 - p0)) d).2.2) :
    TwoPtIneqAt al la mu d p0 p1 := by
  set u := Real.sqrt ((1 - p1) / (1 - p0))
  set v := Real.sqrt (1 - p0)
  have heqLo2 : (pair2Gm realArith alLo la mu u v d).2 =
      (pair2GmEnv realArith alLo alHi la mu u v d).2.1 := by
    unfold pair2Gm pair2GmEnv; dsimp only []
    congr 1; congr 2; congr 1; simp only [realArith_mul, mul_assoc]
  have heqHi2 : (pair2Gm realArith alHi la mu u v d).2 =
      (pair2GmEnv realArith alLo alHi la mu u v d).2.2 := by
    unfold pair2Gm pair2GmEnv; dsimp only []
    congr 1; congr 2; congr 1; simp only [realArith_mul, mul_assoc]
  have heqLo : pair2Gm realArith alLo la mu u v d =
      ((pair2GmEnv realArith alLo alHi la mu u v d).1,
       (pair2GmEnv realArith alLo alHi la mu u v d).2.1) :=
    Prod.ext (by unfold pair2Gm pair2GmEnv; rfl) heqLo2
  have heqHi : pair2Gm realArith alHi la mu u v d =
      ((pair2GmEnv realArith alLo alHi la mu u v d).1,
       (pair2GmEnv realArith alLo alHi la mu u v d).2.2) :=
    Prod.ext (by unfold pair2Gm pair2GmEnv; rfl) heqHi2
  exact twoPtIneqAt_convex_al
    (pair2Gm_bridge hd0 hd_half hp0 hp01 hp1 hp0_c2 (by rw [heqLo]; exact h1) (by rw [heqLo]; exact h2))
    (pair2Gm_bridge hd0 hd_half hp0 hp01 hp1 hp0_c2 (by rw [heqHi]; exact h1) (by rw [heqHi]; exact h3))
    hal1 hal2

private lemma evGm2_08_eval (u v d : ℝ) :
    (evGm2_08 ℝ realArith u v d).1 =
      -((chiTupGmR u v (wstar realArith u d)).t012 + (chiTupGmR u v (tstar realArith u d)).t012) / 8 ∧
    (evGm2_08 ℝ realArith u v d).2 =
      (evGm2_08 ℝ realArith u v d).1 *
        (((808 / 1000 : ℝ) * u * nmrGm realArith (v * u) .R + (1 - 808 / 1000) * nmrGm realArith v .R) +
          lamRat08 realArith d * (4 * d * (1 - d)) * (1 - u * u) ^ 2 * (evGm2_08 ℝ realArith u v d).1) -
      muLin08 realArith d * (v + (chiTupGmR u v (wstar realArith u d)).t02 / (2688 / 1000 : ℝ)) ^ 2 := by
  have h1 : (evGm2_08 ℝ realArith u v d).1 =
      -((chiTupGmR u v (wstar realArith u d)).t012 + (chiTupGmR u v (tstar realArith u d)).t012) / 8 := by
    unfold evGm2_08 pair2Gm chiTupGmR; dsimp only []
    generalize ((tupArith realArith).mul (sqrtTup realArith u (wstar realArith u d))
      (nmrGm (tupArith realArith) ((tupArith realArith).mul (sqrtTup realArith u (wstar realArith u d))
        (Tup.const realArith v)) .R)).t012 = za
    generalize ((tupArith realArith).mul (sqrtTup realArith u (tstar realArith u d))
      (nmrGm (tupArith realArith) ((tupArith realArith).mul (sqrtTup realArith u (tstar realArith u d))
        (Tup.const realArith v)) .R)).t012 = zb
    simp only [realArith_div, realArith_neg, realArith_add, realArith_ofInt]; push_cast; ring
  refine ⟨h1, ?_⟩
  rw [h1]
  unfold evGm2_08 pair2Gm chiTupGmR; dsimp only [s2of]
  generalize ((tupArith realArith).mul (sqrtTup realArith u (wstar realArith u d))
    (nmrGm (tupArith realArith) ((tupArith realArith).mul (sqrtTup realArith u (wstar realArith u d))
      (Tup.const realArith v)) .R)).t012 = za
  generalize ((tupArith realArith).mul (sqrtTup realArith u (tstar realArith u d))
    (nmrGm (tupArith realArith) ((tupArith realArith).mul (sqrtTup realArith u (tstar realArith u d))
      (Tup.const realArith v)) .R)).t012 = zb
  generalize ((tupArith realArith).mul (sqrtTup realArith u (wstar realArith u d))
    (nmrGm (tupArith realArith) ((tupArith realArith).mul (sqrtTup realArith u (wstar realArith u d))
      (Tup.const realArith v)) .R)).t02 = fv
  simp only [realArith_ofRat, realArith_ofInt, realArith_add, realArith_neg, realArith_sub,
    realArith_mul, realArith_sq, realArith_div]
  generalize nmrGm realArith v .R = rv, nmrGm realArith (v * u) .R = rvu,
    lamRat08 realArith d = la_, muLin08 realArith d = mu_
  push_cast; ring

private lemma cond_meet_cst0_mem {c : Bool} {I : Iv} {hi : Int} {x : ℝ}
    (hI : I.mem x) (hx0 : 0 ≤ x) (hhi : c = true → x ≤ (hi : ℝ) / S) :
    (cond c (Iv.meet I (Iv.cst 0 hi)) Iv.bad).mem x := by
  cases c
  · exact Iv.mem_bad _
  · refine Iv.mem_meet hI fun _ => ?_
    simp only [Iv.cst, Int.cast_zero, zero_div]
    exact ⟨hx0, hhi rfl⟩

private lemma cond_true_or_bad_mem (c : Bool) {I : Iv} {x : ℝ} (hI : I.mem x) :
    (cond c I Iv.bad).mem x := by
  cases c
  · exact Iv.mem_bad _
  · exact hI

private lemma mem_of_eq_cond_bad {J I : Iv} {c : Bool} {x : ℝ}
    (heq : J = cond c I Iv.bad) (hI : I.mem x) : J.mem x := by
  rw [heq]; exact cond_true_or_bad_mem c hI

private lemma cond_div_sq_lb_mem {aI bI : Iv} {a b : ℝ}
    (ha : aI.mem a) (hb : bI.mem b) :
    (cond (ivArith.div (ivArith.sq aI) bI).ok
      (ivArith.div (ivArith.sq aI) bI)
      (ivArith.div (ivArith.sq aI) ⟨bI.hi, bI.hi, bI.ok⟩)).mem
      (if (ivArith.div (ivArith.sq aI) bI).ok = true then a ^ 2 / b
       else if bI.ok = true then a ^ 2 / ((bI.hi : ℝ) / S)
       else 0) := by
  have hR := ivArith_rel
  cases hl2 : (ivArith.div (ivArith.sq aI) bI).ok
  · simp only [cond, Bool.false_eq_true, ↓reduceIte]
    cases hbok : bI.ok
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro hok
      have hinv_false : (Iv.inv ⟨bI.hi, bI.hi, false⟩).ok = false := by
        unfold Iv.inv; split <;> rfl
      have hmul_ok : (ivArith.div (ivArith.sq aI) ⟨bI.hi, bI.hi, false⟩).ok =
          ((ivArith.sq aI).ok && (Iv.inv ⟨bI.hi, bI.hi, false⟩).ok) := rfl
      rw [hmul_ok, hinv_false, Bool.and_false] at hok
      cases hok
    · simp only [↓reduceIte]
      have hhi_mem : (⟨bI.hi, bI.hi, true⟩ : Iv).mem ((bI.hi : ℝ) / S) :=
        fun _ => ⟨le_rfl, le_rfl⟩
      have hval : realArith.div (realArith.sq a) ((bI.hi : ℝ) / S) =
          a ^ 2 / ((bI.hi : ℝ) / S) := by
        dsimp [realArith, Arith.div]; ring
      simpa only [hbok, hval] using hR.div (hR.sq ha) hhi_mem
  · simp only [cond, ↓reduceIte]
    have hval : realArith.div (realArith.sq a) b = a ^ 2 / b := by
      dsimp [realArith, Arith.div]; ring
    simpa only [hval] using hR.div (hR.sq ha) hb

private def corner2GmPoly1 {α : Type} (A : Arith α) (u v d : α) : α :=
  let TA := tupArith A
  let one := A.ofInt 1
  let omega := A.sub one (A.sq u)
  let wa := wstar A u d
  let wb := tstar A u d
  let upwa := A.add u wa
  let y0 := A.mul v u
  let mta := nmrGm TA ⟨y0, A.mul v wa, v, one, one, one, A.ofInt 0⟩ .R
  let opwa := A.add one wa
  let D12a := A.div (A.add mta.t2 (A.mul (A.mul wa v) mta.t12)) opwa
  let uwD01a := A.add mta.t1 (A.mul (A.mul u v) mta.t01)
  let uwD012a := A.div (A.sub (A.mul upwa D12a) uwD01a) omega
  let mtb := nmrGm TA ⟨y0, A.mul v wb, v, one, one, one, A.ofInt 0⟩ .R
  let opwb := A.add one wb
  let D12b := A.div (A.add mtb.t2 (A.mul (A.mul wb v) mtb.t12)) opwb
  let D01b := A.div (A.add mtb.t1 (A.mul (A.mul u v) mtb.t01)) (A.add u wb)
  let D012b := A.div (A.sub D12b D01b) omega
  A.div (A.neg (A.add uwD012a (A.mul upwa D012b))) (A.ofInt 8)

private def corner2GmPoly2 {α : Type} (A : Arith α) (dOverUpwa u v d : α) : α :=
  let TA := tupArith A
  let one := A.ofInt 1
  let al := A.ofRat 808 1000
  let la := lamRat08 A d
  let mu := muLin08 A d
  let g0 := A.ofRat 2688 1000
  let omega := A.sub one (A.sq u)
  let wa := wstar A u d
  let upwa := A.add u wa
  let y0 := A.mul v u
  let mta := nmrGm TA ⟨y0, A.mul v wa, v, one, one, one, A.ofInt 0⟩ .R
  let opu := A.add one u
  let Fv := A.div (A.add mta.t2 (A.mul (A.mul u v) mta.t02)) opu
  let Zt := corner2GmPoly1 A u v d
  let sig := A.add (A.mul (A.mul al u) (nmrGm A y0 .R)) (A.mul (A.sub one al) (nmrGm A v .R))
  let termLa := A.mul (A.mul (A.mul (A.mul (A.mul la (A.ofInt 4)) dOverUpwa) (A.sub one d)) (A.sq omega)) Zt
  A.sub (A.mul Zt (A.add sig termLa))
    (A.mul (A.mul mu upwa) (A.sq (A.add v (A.div Fv g0))))

private def corner2GmPolyIv (u v d : Iv) : Iv × Iv :=
  let A := ivArith
  let omega := A.sub (A.ofInt 1) (A.sq u)
  let upwa := A.add u (wstar A u d)
  let sdOm := A.div (A.sqrt d) (A.sqrt omega)
  let dOverUpwa := cond sdOm.ok (Iv.meet (A.div d upwa) (Iv.cst 0 sdOm.hi)) Iv.bad
  (corner2GmPoly1 A u v d, corner2GmPoly2 A dOverUpwa u v d)

private theorem vbox_corner2_poly :
    VerifiedBox (checkPlainIvTree corner2GmPolyIv)
      ⟨0, 144115188075855872, 0, 7493989779944505344, 0, 2251799813685248⟩ :=
  .tree (.sp 1 .lf (.sp 1 .lf .lf)) (by decide +kernel)

private lemma corner2GmPoly1_rel {α β : Type} {R : α → β → Prop}
    {A : Arith α} {B : Arith β} (hR : ArithRel A B R)
    {uA vA dA : α} {uB vB dB : β}
    (hU : R uA uB) (hV : R vA vB) (hD : R dA dB) :
    R (corner2GmPoly1 A uA vA dA) (corner2GmPoly1 B uB vB dB) := by
  have hTA := tupArith_rel hR
  have hone := hR.ofInt 1
  have hom := hR.sub hone (hR.sq hU)
  have hwa := wstar_rel hR hU hD
  have hwb := tstar_rel hR hU hD
  have hupwa := hR.add hU hwa
  have hy0 := hR.mul hV hU
  have hmta := nmrGm_rel hTA (show TupRel R
      ⟨A.mul vA uA, A.mul vA (wstar A uA dA), vA, A.ofInt 1, A.ofInt 1, A.ofInt 1, A.ofInt 0⟩
      ⟨B.mul vB uB, B.mul vB (wstar B uB dB), vB, B.ofInt 1, B.ofInt 1, B.ofInt 1, B.ofInt 0⟩ from
    ⟨hy0, hR.mul hV hwa, hV, hone, hone, hone, hR.ofInt 0⟩) .R
  have hmtb := nmrGm_rel hTA (show TupRel R
      ⟨A.mul vA uA, A.mul vA (tstar A uA dA), vA, A.ofInt 1, A.ofInt 1, A.ofInt 1, A.ofInt 0⟩
      ⟨B.mul vB uB, B.mul vB (tstar B uB dB), vB, B.ofInt 1, B.ofInt 1, B.ofInt 1, B.ofInt 0⟩ from
    ⟨hy0, hR.mul hV hwb, hV, hone, hone, hone, hR.ofInt 0⟩) .R
  have hD12a := hR.div (hR.add hmta.t2 (hR.mul (hR.mul hwa hV) hmta.t12)) (hR.add hone hwa)
  have huwD01a := hR.add hmta.t1 (hR.mul (hR.mul hU hV) hmta.t01)
  have huwD012a := hR.div (hR.sub (hR.mul hupwa hD12a) huwD01a) hom
  have hD12b := hR.div (hR.add hmtb.t2 (hR.mul (hR.mul hwb hV) hmtb.t12)) (hR.add hone hwb)
  have hD01b := hR.div (hR.add hmtb.t1 (hR.mul (hR.mul hU hV) hmtb.t01)) (hR.add hU hwb)
  have hD012b := hR.div (hR.sub hD12b hD01b) hom
  exact hR.div (hR.neg (hR.add huwD012a (hR.mul hupwa hD012b))) (hR.ofInt 8)

private lemma corner2GmPoly2_rel {α β : Type} {R : α → β → Prop}
    {A : Arith α} {B : Arith β} (hR : ArithRel A B R)
    {duA uA vA dA : α} {duB uB vB dB : β}
    (hdu : R duA duB) (hU : R uA uB) (hV : R vA vB) (hD : R dA dB) :
    R (corner2GmPoly2 A duA uA vA dA) (corner2GmPoly2 B duB uB vB dB) := by
  have hTA := tupArith_rel hR
  have hone := hR.ofInt 1
  have hal := hR.ofRat 808 1000
  have hla := lamRat08_rel hR hD
  have hmu := muLin08_rel hR hD
  have hg0 := hR.ofRat 2688 1000
  have hom := hR.sub hone (hR.sq hU)
  have hwa := wstar_rel hR hU hD
  have hupwa := hR.add hU hwa
  have hy0 := hR.mul hV hU
  have hmta := nmrGm_rel hTA (show TupRel R
      ⟨A.mul vA uA, A.mul vA (wstar A uA dA), vA, A.ofInt 1, A.ofInt 1, A.ofInt 1, A.ofInt 0⟩
      ⟨B.mul vB uB, B.mul vB (wstar B uB dB), vB, B.ofInt 1, B.ofInt 1, B.ofInt 1, B.ofInt 0⟩ from
    ⟨hy0, hR.mul hV hwa, hV, hone, hone, hone, hR.ofInt 0⟩) .R
  have hFv := hR.div (hR.add hmta.t2 (hR.mul (hR.mul hU hV) hmta.t02)) (hR.add hone hU)
  have hZt := corner2GmPoly1_rel hR hU hV hD
  have hsig := hR.add (hR.mul (hR.mul hal hU) (nmrGm_rel hR hy0 .R))
    (hR.mul (hR.sub hone hal) (nmrGm_rel hR hV .R))
  have htermLa := hR.mul (hR.mul (hR.mul (hR.mul (hR.mul hla (hR.ofInt 4)) hdu)
    (hR.sub hone hD)) (hR.sq hom)) hZt
  exact hR.sub (hR.mul hZt (hR.add hsig htermLa))
    (hR.mul (hR.mul hmu hupwa) (hR.sq (hR.add hV (hR.div hFv hg0))))

private theorem corner2GmPolyIv_bridge {b : DBox} {p : Fin 3 → ℝ} (hp : b.box.mem p)
    (h1 : Iv.posB (corner2GmPolyIv (dboxIv0 b) (dboxIv1 b) (dboxIv2 b)).1 = true)
    (h2 : Iv.posB (corner2GmPolyIv (dboxIv0 b) (dboxIv1 b) (dboxIv2 b)).2 = true) :
    0 ≤ p 0 → p 0 < 1 → 0 < p 1 → p 1 ≤ 13 / 16 → 0 < p 2 → p 2 < 1 / 2 →
      0 < (evGm2_08 ℝ realArith (p 0) (p 1) (p 2)).1 ∧
      0 < (evGm2_08 ℝ realArith (p 0) (p 1) (p 2)).2 := by
  intro hu0 hu1 hv0 hv1 hd0 hd_half
  set u := p 0; set v := p 1; set d := p 2
  have hv_lt1 : v < 1 := by linarith
  have hom_pos : 0 < 1 - u * u := by nlinarith
  have hU := dboxIv0_mem hp; have hV := dboxIv1_mem hp; have hD := dboxIv2_mem hp
  generalize dboxIv0 b = uI, dboxIv1 b = vI, dboxIv2 b = dI at h1 h2 hU hV hD
  have hR := ivArith_rel
  have hone := hR.ofInt 1
  have hom := hR.sub hone (hR.sq hU)
  obtain ⟨hwa_pos, hwa_lt1, hwa_gt_u, hwa2, hwb_pos, hwb_lt1, hwb_gt_u, _⟩ :=
    wstar_tstar_props hu0 hu1 hd0 hd_half
  set wa := wstar realArith u d
  set wb := tstar realArith u d
  have hwa_eq : wa = Real.sqrt (u * u + d * (1 - u * u)) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by nlinarith only [hu0, hd0, hom_pos]) hwa_pos.le, sq]
    exact hwa2.symm
  have hUpwa := hR.add hU (wstar_rel hR hU hD)
  set sdOmI := ivArith.div (ivArith.sqrt dI) (ivArith.sqrt (ivArith.sub (ivArith.ofInt 1) (ivArith.sq uI)))
  have hsdOm_mem : sdOmI.mem (Real.sqrt d / Real.sqrt (1 - u * u)) := by
    have hraw := hR.div (hR.sqrt hD) (hR.sqrt hom)
    have hval : realArith.div (realArith.sqrt (p 2))
        (realArith.sqrt (realArith.sub (realArith.ofInt 1) (realArith.sq (p 0)))) =
        Real.sqrt d / Real.sqrt (1 - u * u) := by
      dsimp only [u, d]
      simp only [realArith_ofInt, realArith_sub, realArith_sq, realArith_div, realArith_sqrt]
      push_cast; rfl
    rwa [hval] at hraw
  have hdOver_mem : (cond sdOmI.ok (Iv.meet (ivArith.div dI (ivArith.add uI (wstar ivArith uI dI)))
      (Iv.cst 0 sdOmI.hi)) Iv.bad).mem (d / (u + wa)) := by
    have hdiv_raw : (ivArith.div dI (ivArith.add uI (wstar ivArith uI dI))).mem (d / (u + wa)) := by
      simpa only [realArith_div, realArith_add] using hR.div hD hUpwa
    refine cond_meet_cst0_mem hdiv_raw (by positivity) fun hsd => ?_
    have huw_a_pos : 0 < u + wa := by linarith only [hu0, hwa_pos]
    have hwa_ge : Real.sqrt d * Real.sqrt (1 - u * u) ≤ u + wa := by
      have h1' : Real.sqrt d * Real.sqrt (1 - u * u) = Real.sqrt (d * (1 - u * u)) :=
        (Real.sqrt_mul hd0.le _).symm
      have h2' : Real.sqrt (d * (1 - u * u)) ≤ wa := by
        rw [hwa_eq]; exact Real.sqrt_le_sqrt (by linarith only [mul_nonneg hu0 hu0])
      linarith only [hu0, h1', h2']
    have hbound_du : d / (u + wa) ≤ Real.sqrt d / Real.sqrt (1 - u * u) := by
      rw [div_le_div_iff₀ huw_a_pos (Real.sqrt_pos.mpr hom_pos)]
      calc d * Real.sqrt (1 - u * u)
          = Real.sqrt d * (Real.sqrt d * Real.sqrt (1 - u * u)) := by
              rw [← mul_assoc, Real.mul_self_sqrt hd0.le]
        _ ≤ Real.sqrt d * (u + wa) := mul_le_mul_of_nonneg_left hwa_ge (Real.sqrt_nonneg d)
    exact hbound_du.trans (hsdOm_mem hsd).2
  have h1_mem := corner2GmPoly1_rel hR hU hV hD
  have h2_mem := corner2GmPoly2_rel hR hdOver_mem hU hV hD
  have hZt_poly_pos : 0 < corner2GmPoly1 realArith u v d :=
    Iv.pos_of_posB (a := (corner2GmPolyIv uI vI dI).1) (x := corner2GmPoly1 realArith u v d) h1 h1_mem
  have hEt_poly_pos : 0 < corner2GmPoly2 realArith (d / (u + wa)) u v d :=
    Iv.pos_of_posB (a := (corner2GmPolyIv uI vI dI).2) (x := corner2GmPoly2 realArith (d / (u + wa)) u v d) h2 h2_mem
  -- Pure ℝ divided-difference identities relating `corner2GmPoly realArith` to `evGm2_08`
  have hmta_dd := IsDDGm_nmrGm (⟨rfl, rfl, rfl, by ring, by ring, by ring, by ring⟩ :
      IsDDGm (v * u) (v * wa) v (v * u) (v * wa) v ⟨v * u, v * wa, v, 1, 1, 1, 0⟩)
    (by positivity) (mul_lt_one_of_lt hv0.le hv_lt1 hu0 hu1)
    (by positivity) (mul_lt_one_of_lt hv0.le hv_lt1 hwa_pos.le hwa_lt1) hv0.le hv_lt1.le .R
  have hmtb_dd := IsDDGm_nmrGm (⟨rfl, rfl, rfl, by ring, by ring, by ring, by ring⟩ :
      IsDDGm (v * u) (v * wb) v (v * u) (v * wb) v ⟨v * u, v * wb, v, 1, 1, 1, 0⟩)
    (by positivity) (mul_lt_one_of_lt hv0.le hv_lt1 hu0 hu1)
    (by positivity) (mul_lt_one_of_lt hv0.le hv_lt1 hwb_pos.le hwb_lt1) hv0.le hv_lt1.le .R
  have hchia_dd := IsDDGm_chiTupGmR hu0 hu1 hv0.le hv_lt1 hwa_pos hwa_lt1
  have hchib_dd := IsDDGm_chiTupGmR hu0 hu1 hv0.le hv_lt1 hwb_pos hwb_lt1
  rcases hmta_dd with ⟨hma0, hma1, hma2, hma01, hma02, hma12, _⟩
  rcases hmtb_dd with ⟨hmb0, hmb1, hmb2, hmb01, _, hmb12, _⟩
  rcases hchia_dd with ⟨_, _, _, hca01, hca02, hca12, hca012⟩
  rcases hchib_dd with ⟨_, _, _, hcb01, _, hcb12, hcb012⟩
  simp only [mul_comm u v, mul_comm wa v, one_mul] at hca01 hca02 hca12 hca012
  simp only [mul_comm u v, mul_comm wb v, one_mul] at hcb01 hcb12 hcb012
  rw [← hma1, ← hma2] at hma12
  rw [← hma0, ← hma2] at hma02
  rw [← hma0, ← hma1] at hma01
  rw [← hmb1, ← hmb2] at hmb12
  rw [← hmb0, ← hmb1] at hmb01
  have hopu_ne : 1 + u ≠ 0 := by linarith only [hu0]
  have hopwa_ne : 1 + wa ≠ 0 := by linarith only [hwa_pos]
  have hopwb_ne : 1 + wb ≠ 0 := by linarith only [hwb_pos]
  have huwb_ne : u + wb ≠ 0 := by linarith only [hu0, hwb_pos]
  have hom_ne : 1 - u * u ≠ 0 := hom_pos.ne'
  have h1wa2_ne : 1 - wa * wa ≠ 0 := sub_ne_zero.mpr (mul_lt_one_of_lt hwa_pos.le hwa_lt1 hwa_pos.le hwa_lt1).ne'
  have h1wb2_ne : 1 - wb * wb ≠ 0 := sub_ne_zero.mpr (mul_lt_one_of_lt hwb_pos.le hwb_lt1 hwb_pos.le hwb_lt1).ne'
  have hwau_ne : wa - u ≠ 0 := sub_ne_zero.mpr hwa_gt_u.ne'
  have hwbu2_ne : wb * wb - u * u ≠ 0 := sub_ne_zero.mpr (mul_self_lt_mul_self hu0 hwb_gt_u).ne'
  set mtaR := nmrGm (tupArith realArith) ⟨v * u, v * wa, v, 1, 1, 1, 0⟩ .R
  set mtbR := nmrGm (tupArith realArith) ⟨v * u, v * wb, v, 1, 1, 1, 0⟩ .R
  have hD12a_eq : (mtaR.t2 + wa * v * mtaR.t12) / (1 + wa) = (chiTupGmR u v wa).t12 := by
    apply mul_right_cancel₀ h1wa2_ne
    rw [hca12, ← hma1, ← hma2]
    generalize mtaR.t1 = a1, mtaR.t2 = a2, mtaR.t12 = a12 at hma12 ⊢
    field_simp [hopwa_ne]; linear_combination wa * (1 + wa) * hma12
  have hFv_eq : (mtaR.t2 + u * v * mtaR.t02) / (1 + u) = (chiTupGmR u v wa).t02 := by
    apply mul_right_cancel₀ hom_ne
    rw [hca02, ← hma0, ← hma2]
    generalize mtaR.t0 = a0, mtaR.t2 = a2, mtaR.t02 = a02 at hma02 ⊢
    field_simp [hopu_ne]; linear_combination u * (1 + u) * hma02
  have huwD01a_eq : mtaR.t1 + u * v * mtaR.t01 = (u + wa) * (chiTupGmR u v wa).t01 := by
    apply mul_right_cancel₀ hwau_ne
    have : (u + wa) * (chiTupGmR u v wa).t01 * (wa - u) =
        (chiTupGmR u v wa).t01 * (wa * wa - u * u) := by ring
    rw [this, hca01, ← hma0, ← hma1]
    generalize mtaR.t0 = a0, mtaR.t1 = a1, mtaR.t01 = a01 at hma01 ⊢
    linear_combination u * hma01
  have huwD012a_eq : ((u + wa) * (chiTupGmR u v wa).t12 - (u + wa) * (chiTupGmR u v wa).t01) /
      (1 - u * u) = (u + wa) * (chiTupGmR u v wa).t012 := by
    rw [div_eq_iff hom_ne]; linear_combination -(u + wa) * hca012
  have hD12b_eq : (mtbR.t2 + wb * v * mtbR.t12) / (1 + wb) = (chiTupGmR u v wb).t12 := by
    apply mul_right_cancel₀ h1wb2_ne
    rw [hcb12, ← hmb1, ← hmb2]
    generalize mtbR.t1 = b1, mtbR.t2 = b2, mtbR.t12 = b12 at hmb12 ⊢
    field_simp [hopwb_ne]; linear_combination wb * (1 + wb) * hmb12
  have hD01b_eq : (mtbR.t1 + u * v * mtbR.t01) / (u + wb) = (chiTupGmR u v wb).t01 := by
    apply mul_right_cancel₀ hwbu2_ne
    rw [hcb01, ← hmb0, ← hmb1]
    generalize mtbR.t0 = b0, mtbR.t1 = b1, mtbR.t01 = b01 at hmb01 ⊢
    field_simp [huwb_ne]; linear_combination u * (u + wb) * hmb01
  have hD012b_eq : ((chiTupGmR u v wb).t12 - (chiTupGmR u v wb).t01) / (1 - u * u) =
      (chiTupGmR u v wb).t012 := by
    rw [div_eq_iff hom_ne]; exact hcb012.symm
  have htup_a : (⟨realArith.mul v u, realArith.mul v wa, v, realArith.ofInt 1,
      realArith.ofInt 1, realArith.ofInt 1, realArith.ofInt 0⟩ : Tup ℝ) =
      ⟨v * u, v * wa, v, 1, 1, 1, 0⟩ := by
    dsimp [realArith, Arith.ofInt]; norm_num
  have htup_b : (⟨realArith.mul v u, realArith.mul v wb, v, realArith.ofInt 1,
      realArith.ofInt 1, realArith.ofInt 1, realArith.ofInt 0⟩ : Tup ℝ) =
      ⟨v * u, v * wb, v, 1, 1, 1, 0⟩ := by
    dsimp [realArith, Arith.ofInt]; norm_num
  set Z := (evGm2_08 ℝ realArith u v d).1
  set E := (evGm2_08 ℝ realArith u v d).2
  have hZ_def : Z = -((chiTupGmR u v wa).t012 + (chiTupGmR u v wb).t012) / 8 :=
    (evGm2_08_eval u v d).1
  have hE_def : E = Z * (((808 / 1000 : ℝ) * u * nmrGm realArith (v * u) .R +
        (1 - 808 / 1000) * nmrGm realArith v .R) +
      lamRat08 realArith d * (4 * d * (1 - d)) * (1 - u * u) ^ 2 * Z) -
      muLin08 realArith d * (v + (chiTupGmR u v wa).t02 / (2688 / 1000 : ℝ)) ^ 2 :=
    (evGm2_08_eval u v d).2
  have hZt_eq : corner2GmPoly1 realArith u v d = (u + wa) * Z := by
    unfold corner2GmPoly1; dsimp only []
    rw [show wstar realArith u d = wa from rfl, show tstar realArith u d = wb from rfl,
      htup_a, htup_b]
    change realArith.div
      (realArith.neg (realArith.add
        (realArith.div (realArith.sub (realArith.mul (realArith.add u wa)
          (realArith.div (realArith.add mtaR.t2 (realArith.mul (realArith.mul wa v) mtaR.t12))
            (realArith.add (realArith.ofInt 1) wa)))
          (realArith.add mtaR.t1 (realArith.mul (realArith.mul u v) mtaR.t01)))
          (realArith.sub (realArith.ofInt 1) (realArith.sq u)))
        (realArith.mul (realArith.add u wa)
          (realArith.div (realArith.sub
            (realArith.div (realArith.add mtbR.t2 (realArith.mul (realArith.mul wb v) mtbR.t12))
              (realArith.add (realArith.ofInt 1) wb))
            (realArith.div (realArith.add mtbR.t1 (realArith.mul (realArith.mul u v) mtbR.t01))
              (realArith.add u wb)))
            (realArith.sub (realArith.ofInt 1) (realArith.sq u))))))
      (realArith.ofInt 8) = (u + wa) * Z
    simp only [realArith_ofInt, realArith_add, realArith_neg, realArith_sub,
      realArith_mul, realArith_sq, realArith_div]
    push_cast
    rw [hD12a_eq, huwD01a_eq, huwD012a_eq, hD12b_eq, hD01b_eq, hD012b_eq, hZ_def]
    ring
  have huw_ne' : u + wa ≠ 0 := by linarith only [hu0, hwa_pos]
  have hEt_eq : corner2GmPoly2 realArith (d / (u + wa)) u v d = (u + wa) * E := by
    unfold corner2GmPoly2; dsimp only []
    rw [hZt_eq, show wstar realArith u d = wa from rfl, htup_a]
    change realArith.sub
      (realArith.mul ((u + wa) * Z)
        (realArith.add
          (realArith.add (realArith.mul (realArith.mul (realArith.ofRat 808 1000) u)
              (nmrGm realArith (realArith.mul v u) .R))
            (realArith.mul (realArith.sub (realArith.ofInt 1) (realArith.ofRat 808 1000))
              (nmrGm realArith v .R)))
          (realArith.mul (realArith.mul (realArith.mul (realArith.mul
              (realArith.mul (lamRat08 realArith d) (realArith.ofInt 4)) (d / (u + wa)))
              (realArith.sub (realArith.ofInt 1) d))
              (realArith.sq (realArith.sub (realArith.ofInt 1) (realArith.sq u))))
            ((u + wa) * Z))))
      (realArith.mul (realArith.mul (muLin08 realArith d) (realArith.add u wa))
        (realArith.sq (realArith.add v
          (realArith.div (realArith.div (realArith.add mtaR.t2 (realArith.mul (realArith.mul u v) mtaR.t02))
            (realArith.add (realArith.ofInt 1) u)) (realArith.ofRat 2688 1000))))) = (u + wa) * E
    simp only [realArith_ofRat, realArith_ofInt, realArith_add, realArith_sub,
      realArith_mul, realArith_sq, realArith_div]
    push_cast
    rw [hFv_eq, hE_def]
    generalize Z = zv, (chiTupGmR u v wa).t02 = fv,
      nmrGm realArith v .R = rv, nmrGm realArith (v * u) .R = rvu,
      lamRat08 realArith d = la_, muLin08 realArith d = mu_
    generalize wa = wa_ at huw_ne' ⊢
    field_simp [huw_ne']
  rw [hZt_eq] at hZt_poly_pos
  rw [hEt_eq] at hEt_poly_pos
  have huw_pos : 0 < u + wa := by linarith only [hu0, hwa_pos]
  exact ⟨pos_of_mul_pos_right hZt_poly_pos huw_pos.le, pos_of_mul_pos_right hEt_poly_pos huw_pos.le⟩

theorem pair3Gm_bridge {al la mu d p0 p1 : ℝ}
    (hd0 : 0 < d) (hd_half : d < 1 / 2)
    (hp0 : 0 ≤ p0) (hp01 : p0 < p1) (hp1 : p1 ≤ 1)
    (hY : 0 < (pair3Gm realArith al la mu (Real.sqrt p0) (Real.sqrt (1 - p1)) d).1)
    (hE : 0 < (pair3Gm realArith al la mu (Real.sqrt p0) (Real.sqrt (1 - p1)) d).2) :
    TwoPtIneqAt al la mu d p0 p1 := by
  set l := Real.sqrt p0
  set u := Real.sqrt (1 - p1)
  have hl_nn : 0 ≤ l := Real.sqrt_nonneg _
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hl2 : l ^ 2 = p0 := Real.sq_sqrt hp0
  have hu2 : u ^ 2 = 1 - p1 := Real.sq_sqrt (by linarith)
  have hl_lt1 : l < 1 := by nlinarith
  have hu_lt1 : u < 1 := by nlinarith
  set z := 1 - l ^ 2 - u ^ 2
  have hz_eq : z = p1 - p0 := by dsimp [z]; linarith [hl2, hu2]
  have hz_pos : 0 < z := by linarith
  set lp := Real.sqrt (l ^ 2 + d * z)
  set up := Real.sqrt (u ^ 2 + d * z)
  have hlp_pos : 0 < lp := Real.sqrt_pos.mpr (by positivity)
  have hup_pos : 0 < up := Real.sqrt_pos.mpr (by positivity)
  have hlp2 : lp ^ 2 = l ^ 2 + d * z := Real.sq_sqrt (by positivity)
  have hup2 : up ^ 2 = u ^ 2 + d * z := Real.sq_sqrt (by positivity)
  have hlp_lt1 : lp < 1 := by
    have : lp ^ 2 < 1 := by rw [hlp2, hl2, hz_eq]; nlinarith
    nlinarith
  have hup_lt1 : up < 1 := by
    have : up ^ 2 < 1 := by rw [hup2, hu2, hz_eq]; nlinarith
    nlinarith
  have hnt_dd := IsDD2Gm_nmrGm (IsDD2Gm_id l lp) hl_nn hl_lt1 hlp_pos.le hlp_lt1.le .N
  have hrt_dd := IsDD2Gm_nmrGm (IsDD2Gm_id u up) hu_nn hu_lt1 hup_pos.le hup_lt1.le .R
  rcases hnt_dd with ⟨hnt0, hnt1, hnt01⟩
  rcases hrt_dd with ⟨hrt0, hrt1, hrt01⟩
  set ntR := nmrGm (tup2Arith realArith) (tup2Id realArith l lp) .N
  set rtR := nmrGm (tup2Arith realArith) (tup2Id realArith u up) .R
  have hGp0 : G_kern p0 = l ^ 2 * ntR.t0 := by
    rw [← hl2, hnt0]; exact G_kern_sq_eq_N hl_nn hl_lt1.le
  have hGp1 : G_kern p1 = u * rtR.t0 := by
    have : p1 = 1 - u ^ 2 := by linarith [hu2]
    rw [this, hrt0]; exact G_kern_one_sub_sq_eq_R hu_nn hu_lt1.le
  have hGpd : G_kern (p0 + d * (p1 - p0)) = lp ^ 2 * ntR.t1 := by
    have : p0 + d * (p1 - p0) = lp ^ 2 := by rw [hlp2, hl2, hz_eq]
    rw [this, hnt1]; exact G_kern_sq_eq_N hlp_pos.le hlp_lt1.le
  have hGpt : G_kern (p1 - d * (p1 - p0)) = up * rtR.t1 := by
    have : p1 - d * (p1 - p0) = 1 - up ^ 2 := by rw [hup2, hu2, hz_eq]; ring
    rw [this, hrt1]; exact G_kern_one_sub_sq_eq_R hup_pos.le hup_lt1.le
  have hllp_ne : l + lp ≠ 0 := by linarith
  have huup_ne : u + up ≠ 0 := by linarith
  have h1d_pos : 0 < 1 - d := by linarith
  have hlp_eq : realArith.sqrt (realArith.add (realArith.sq l)
      (realArith.mul d (realArith.sub (realArith.sub (realArith.ofInt 1) (realArith.sq l)) (realArith.sq u)))) = lp := by
    simp [lp, z]; congr 1; ring
  have hup_eq : realArith.sqrt (realArith.add (realArith.sq u)
      (realArith.mul d (realArith.sub (realArith.sub (realArith.ofInt 1) (realArith.sq l)) (realArith.sq u)))) = up := by
    simp [up, z]; congr 1; ring
  have hp3_1 : (pair3Gm realArith al la mu l u d).1 =
      (ntR.t1 + l ^ 2 * ntR.t01 / (l + lp)) + (rtR.t1 + u * rtR.t01) / (u + up) := by
    dsimp only [pair3Gm]; rw [hlp_eq, hup_eq]
    change _ + (l * l) * ntR.t01 / (l + lp) + (rtR.t1 + u * rtR.t01) / (u + up) = _
    generalize ntR.t1 = n1, ntR.t01 = n01, rtR.t1 = r1, rtR.t01 = r01; ring
  have hp3_2 : (pair3Gm realArith al la mu l u d).2 =
      ((pair3Gm realArith al la mu l u d).1 / (8 * (1 - d) * z)) *
        ((al * u * rtR.t0 + (1 - al) * l ^ 2 * ntR.t0) +
          la * (4 * d * (1 - d)) * z ^ 2 * ((pair3Gm realArith al la mu l u d).1 / (8 * (1 - d) * z))) -
      mu * (1 - (u * rtR.t0 - l ^ 2 * ntR.t0) / ((2688 / 1000 : ℝ) * z)) ^ 2 := by
    rw [hp3_1]; dsimp only [pair3Gm, s2of]; rw [hlp_eq, hup_eq]
    simp only [realArith_ofRat, realArith_ofInt, realArith_add, realArith_sub,
      realArith_mul, realArith_sq, realArith_div]
    push_cast
    have hze : (1 : ℝ) - l * l - u * u = z := by dsimp [z]; ring
    rw [hze]
    generalize ntR.t0 = n0, ntR.t1 = n1, ntR.t01 = n01, rtR.t0 = r0, rtR.t1 = r1, rtR.t01 = r01
    ring
  have hnt01' : ntR.t01 * (lp - l) = ntR.t1 - ntR.t0 := by
    rw [← hnt0, ← hnt1] at hnt01; exact hnt01
  have hrt01' : rtR.t01 * (up - u) = rtR.t1 - rtR.t0 := by
    rw [← hrt0, ← hrt1] at hrt01; exact hrt01
  have hD_eq : D_twoPt_gm p0 p1 d =
      4 * d * (1 - d) * z ^ 2 * ((pair3Gm realArith al la mu l u d).1 / (8 * (1 - d) * z)) := by
    have h1' : lp ^ 2 * ntR.t1 - l ^ 2 * ntR.t0 =
        d * z * (ntR.t1 + l ^ 2 * ntR.t01 / (l + lp)) := by
      generalize ntR.t0 = n0, ntR.t1 = n1, ntR.t01 = n01 at hnt01' ⊢
      field_simp [hllp_ne]
      linear_combination ((l + lp) * n1 + l ^ 2 * n01) * hlp2 - l ^ 2 * (l + lp) * hnt01'
    have h2' : up * rtR.t1 - u * rtR.t0 = d * z * ((rtR.t1 + u * rtR.t01) / (u + up)) := by
      generalize rtR.t0 = r0, rtR.t1 = r1, rtR.t01 = r01 at hrt01' ⊢
      field_simp [huup_ne]
      linear_combination (r1 + u * r01) * hup2 - u * (u + up) * hrt01'
    have hsum : lp ^ 2 * ntR.t1 + up * rtR.t1 - l ^ 2 * ntR.t0 - u * rtR.t0 =
        d * z * ((ntR.t1 + l ^ 2 * ntR.t01 / (l + lp)) + (rtR.t1 + u * rtR.t01) / (u + up)) := by
      linear_combination h1' + h2'
    unfold D_twoPt_gm
    rw [hGp0, hGp1, hGpd, hGpt, hsum, hp3_1]
    generalize (ntR.t1 + l ^ 2 * ntR.t01 / (l + lp)) + (rtR.t1 + u * rtR.t01) / (u + up) = yv
    have hden_ne : 8 * (1 - d) * z ≠ 0 := by positivity
    field_simp [hden_ne]; ring
  have hS_eq : Spair_twoPt_gm al p0 p1 = al * u * rtR.t0 + (1 - al) * l ^ 2 * ntR.t0 := by
    unfold Spair_twoPt_gm; rw [hGp0, hGp1]
    generalize ntR.t0 = n0, rtR.t0 = r0; ring
  have hW_eq : sh_twoPt_gm p0 p1 =
      z * (1 - (u * rtR.t0 - l ^ 2 * ntR.t0) / ((2688 / 1000 : ℝ) * z)) := by
    unfold sh_twoPt_gm cL_gm
    rw [hGp0, hGp1, ← hz_eq]
    generalize ntR.t0 = n0, rtR.t0 = r0
    have hz_ne : z ≠ 0 := hz_pos.ne'
    have hg0_ne : (4 * (672 / 1000 : ℝ)) ≠ 0 := by norm_num
    have hg0_ne2 : (2688 / 1000 : ℝ) ≠ 0 := by norm_num
    field_simp [hz_ne, hg0_ne, hg0_ne2]; ring
  have hE_eq : D_twoPt_gm p0 p1 d * (Spair_twoPt_gm al p0 p1 + la * D_twoPt_gm p0 p1 d) -
      mu * (4 * d * (1 - d)) * sh_twoPt_gm p0 p1 ^ 2 =
      4 * d * (1 - d) * z ^ 2 * (pair3Gm realArith al la mu l u d).2 := by
    rw [hD_eq, hS_eq, hW_eq, hp3_2]
    generalize (pair3Gm realArith al la mu l u d).1 = yv, ntR.t0 = n0, rtR.t0 = r0
    have hden_ne : 8 * (1 - d) * z ≠ 0 := by positivity
    field_simp [hden_ne]
  refine ⟨by rw [hD_eq]; positivity, ?_⟩
  have hpos_rhs : 0 < 4 * d * (1 - d) * z ^ 2 * (pair3Gm realArith al la mu l u d).2 := by
    positivity
  linarith only [hE_eq, hpos_rhs]

theorem pair3GmEnv_bridge {alLo alHi al la mu d p0 p1 : ℝ}
    (hd0 : 0 < d) (hd_half : d < 1 / 2)
    (hp0 : 0 ≤ p0) (hp01 : p0 < p1) (hp1 : p1 ≤ 1)
    (hal1 : alLo ≤ al) (hal2 : al ≤ alHi)
    (h1 : 0 < (pair3GmEnv realArith alLo alHi la mu (Real.sqrt p0) (Real.sqrt (1 - p1)) d).1)
    (h2 : 0 < (pair3GmEnv realArith alLo alHi la mu (Real.sqrt p0) (Real.sqrt (1 - p1)) d).2.1)
    (h3 : 0 < (pair3GmEnv realArith alLo alHi la mu (Real.sqrt p0) (Real.sqrt (1 - p1)) d).2.2) :
    TwoPtIneqAt al la mu d p0 p1 := by
  set l := Real.sqrt p0
  set u := Real.sqrt (1 - p1)
  have heqLo2 : (pair3Gm realArith alLo la mu l u d).2 =
      (pair3GmEnv realArith alLo alHi la mu l u d).2.1 := by
    unfold pair3Gm pair3GmEnv; dsimp only []
    congr 1; congr 1; congr 1; congr 1 <;> simp only [realArith_mul, mul_assoc]
  have heqHi2 : (pair3Gm realArith alHi la mu l u d).2 =
      (pair3GmEnv realArith alLo alHi la mu l u d).2.2 := by
    unfold pair3Gm pair3GmEnv; dsimp only []
    congr 1; congr 1; congr 1; congr 1 <;> simp only [realArith_mul, mul_assoc]
  have heqLo : pair3Gm realArith alLo la mu l u d =
      ((pair3GmEnv realArith alLo alHi la mu l u d).1,
       (pair3GmEnv realArith alLo alHi la mu l u d).2.1) :=
    Prod.ext (by unfold pair3Gm pair3GmEnv; rfl) heqLo2
  have heqHi : pair3Gm realArith alHi la mu l u d =
      ((pair3GmEnv realArith alLo alHi la mu l u d).1,
       (pair3GmEnv realArith alLo alHi la mu l u d).2.2) :=
    Prod.ext (by unfold pair3Gm pair3GmEnv; rfl) heqHi2
  exact twoPtIneqAt_convex_al
    (pair3Gm_bridge hd0 hd_half hp0 hp01 hp1 (by rw [heqLo]; exact h1) (by rw [heqLo]; exact h2))
    (pair3Gm_bridge hd0 hd_half hp0 hp01 hp1 (by rw [heqHi]; exact h1) (by rw [heqHi]; exact h3))
    hal1 hal2
private lemma iv_div_bad_right_mem (a : Iv) (x : ℝ) : (ivArith.div a Iv.bad).mem x := by
  intro hok
  dsimp [Arith.div, ivArith, Iv.mul, Iv.inv, Iv.bad] at hok
  simp at hok

private lemma evGm3_08_snd_of_fst {l u d z lp up Y s : ℝ} {ntR rtR : Tup2 ℝ}
    (hs : s ≠ 0) (hd1 : 1 - d ≠ 0) (hz : z ≠ 0)
    (hz_real : realArith.sub (realArith.sub (realArith.ofInt 1) (realArith.sq l)) (realArith.sq u) = z)
    (hlp_real : realArith.sqrt (realArith.add (realArith.sq l) (realArith.mul d z)) = lp)
    (hup_real : realArith.sqrt (realArith.add (realArith.sq u) (realArith.mul d z)) = up)
    (hnt : nmrGm (tup2Arith realArith) (tup2Id realArith l lp) .N = ntR)
    (hrt : nmrGm (tup2Arith realArith) (tup2Id realArith u up) .R = rtR)
    (hY : (evGm3_08 ℝ realArith l u d).1 = Y / s) :
    (evGm3_08 ℝ realArith l u d).2 =
      (((Y / s) * ((808 / 1000 : ℝ) * u * rtR.t0 + (1 - 808 / 1000) * l ^ 2 * ntR.t0) +
          lamRat08 realArith d * (d * z) * (Y / s) ^ 2 / 2) / (8 * (1 - d) * z)) -
      muLin08 realArith d * (1 - (u * rtR.t0 - l ^ 2 * ntR.t0) / ((2688 / 1000 : ℝ) * z)) ^ 2 := by
  have hY_raw : (let z0 := realArith.sub (realArith.sub (realArith.ofInt 1) (realArith.sq l)) (realArith.sq u)
    let lp0 := realArith.sqrt (realArith.add (realArith.sq l) (realArith.mul d z0))
    let up0 := realArith.sqrt (realArith.add (realArith.sq u) (realArith.mul d z0))
    let nt0 := nmrGm (tup2Arith realArith) (tup2Id realArith l lp0) .N
    let rt0 := nmrGm (tup2Arith realArith) (tup2Id realArith u up0) .R
    realArith.add (realArith.add nt0.t1 (realArith.div (realArith.mul (realArith.sq l) nt0.t01) (realArith.add l lp0)))
      (realArith.div (realArith.add rt0.t1 (realArith.mul u rt0.t01)) (realArith.add u up0))) = Y / s := hY
  dsimp only [evGm3_08, pair3Gm, s2of]
  rw [hY_raw, hz_real, hlp_real, hup_real, hnt, hrt]
  generalize rtR.t0 = r0, ntR.t0 = n0, lamRat08 realArith d = la_val, muLin08 realArith d = mu_val
  simp only [realArith_ofRat, realArith_ofInt, realArith_add, realArith_sub,
    realArith_mul, realArith_sq, realArith_div]
  push_cast
  congr 1
  · field_simp [hs, hd1, hz]; ring
  · ring

private lemma sub_div_add_mono {a x y c b : ℝ} (hxy : x ≤ y) (hc : 0 ≤ c) :
    (a + x) / c - b ≤ (a + y) / c - b :=
  sub_le_sub_right (div_le_div_of_nonneg_right (by linarith only [hxy]) hc) b

theorem case3QSdIv_bridge {b : DBox} {p : Fin 3 → ℝ} (hp : b.box.mem p)
    (h1 : Iv.posB (case3QSdIv (dboxIv0 b) (dboxIv1 b) (dboxIv2 b)).1 = true)
    (h2 : Iv.posB (case3QSdIv (dboxIv0 b) (dboxIv1 b) (dboxIv2 b)).2 = true) :
    0 ≤ p 0 → p 0 < 1 → 0 ≤ p 1 → 0 < p 2 → p 2 < 1 / 2 →
      let l := p 0; let q := p 1; let sd := p 2
      let d := sd ^ 2
      let z := (1 - l ^ 2) / (1 + q ^ 2 * d)
      let u := q * (sd * Real.sqrt z)
      0 < (evGm3_08 ℝ realArith l u d).1 ∧ 0 < (evGm3_08 ℝ realArith l u d).2 := by
  intro hl0 hl1 hq0 hsd0 hsd_half
  set l := p 0; set q := p 1; set sd := p 2
  set d := sd ^ 2
  have hd0 : 0 < d := by positivity
  have hd_lt1 : d < 1 := by dsimp [d]; nlinarith
  have h1l2_pos : 0 < 1 - l ^ 2 := by nlinarith
  have hq2d_pos : 0 < 1 + q ^ 2 * d := by positivity
  set z := (1 - l ^ 2) / (1 + q ^ 2 * d)
  have hz_pos : 0 < z := div_pos h1l2_pos hq2d_pos
  set sdz := sd * Real.sqrt z
  have hsdz_pos : 0 < sdz := mul_pos hsd0 (Real.sqrt_pos.mpr hz_pos)
  have hsdz2 : sdz ^ 2 = d * z := by
    dsimp [sdz, d]; rw [mul_pow, Real.sq_sqrt hz_pos.le]
  set u := q * sdz
  have hu0 : 0 ≤ u := by positivity
  have hz_ident : 1 - l ^ 2 - u ^ 2 = z := by
    have hu2 : u ^ 2 = q ^ 2 * (d * z) := by dsimp [u]; rw [mul_pow, hsdz2]
    rw [hu2]; dsimp [z]; field_simp [hq2d_pos.ne']; ring
  have hu_lt1 : u < 1 := by
    have : u ^ 2 < 1 := by linarith [hz_ident, sq_nonneg l, hz_pos]
    nlinarith
  set lp := Real.sqrt (l ^ 2 + d * z)
  set q1 := Real.sqrt (q ^ 2 + 1)
  set up := sdz * q1
  have hlp_pos : 0 < lp := Real.sqrt_pos.mpr (by positivity)
  have hq1_pos : 0 < q1 := Real.sqrt_pos.mpr (by positivity)
  have hup_pos : 0 < up := mul_pos hsdz_pos hq1_pos
  have hup_eq_sqrt : up = Real.sqrt (u ^ 2 + d * z) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) hup_pos.le]
    calc u ^ 2 + d * z = q ^ 2 * sdz ^ 2 + d * z := by dsimp only [u]; ring
      _ = q ^ 2 * (d * z) + d * z := by rw [hsdz2]
      _ = (d * z) * (q ^ 2 + 1) := by ring
      _ = sdz ^ 2 * q1 ^ 2 := by rw [← hsdz2]; dsimp only [q1]; rw [Real.sq_sqrt (by positivity)]
      _ = up ^ 2 := by dsimp only [up]; ring
  have hL := dboxIv0_mem hp; have hQ := dboxIv1_mem hp; have hSd := dboxIv2_mem hp
  generalize dboxIv0 b = lI, dboxIv1 b = qI, dboxIv2 b = sdI at h1 h2 hL hQ hSd
  have hR := ivArith_rel; have hT2 := tup2Arith_rel hR
  have hone := hR.ofInt 1; have htwo := hR.ofInt 2
  have hal := hR.ofRat 808 1000; have hg0 := hR.ofRat 2688 1000
  have hD : (ivArith.sq sdI).mem d := by
    convert hR.sq hSd using 1; dsimp [d, realArith]; ring
  have hla := lamRat08_rel hR hD; have hmu := muLin08_rel hR hD
  have hZ : (ivArith.div (ivArith.sub (ivArith.ofInt 1) (ivArith.sq lI))
      (ivArith.add (ivArith.ofInt 1) (ivArith.mul (ivArith.sq qI) (ivArith.sq sdI)))).mem z := by
    convert hR.div (hR.sub hone (hR.sq hL)) (hR.add hone (hR.mul (hR.sq hQ) hD)) using 1
    dsimp [z, realArith, Arith.sub, Arith.div, Arith.ofInt]; push_cast; ring
  set sdzI := ivArith.mul sdI (ivArith.sqrt (ivArith.div (ivArith.sub (ivArith.ofInt 1) (ivArith.sq lI))
      (ivArith.add (ivArith.ofInt 1) (ivArith.mul (ivArith.sq qI) (ivArith.sq sdI)))))
  have hSdz : sdzI.mem sdz := hR.mul hSd (hR.sqrt hZ)
  have hU : (ivArith.mul qI sdzI).mem u := hR.mul hQ hSdz
  have hLp : (ivArith.sqrt (ivArith.add (ivArith.sq lI)
      (ivArith.mul (ivArith.sq sdI)
        (ivArith.div (ivArith.sub (ivArith.ofInt 1) (ivArith.sq lI))
          (ivArith.add (ivArith.ofInt 1) (ivArith.mul (ivArith.sq qI) (ivArith.sq sdI))))))).mem lp := by
    convert hR.sqrt (hR.add (hR.sq hL) (hR.mul hD hZ)) using 1
    dsimp [lp, realArith]; congr 1; ring
  have hQ1 : (ivArith.sqrt (ivArith.add (ivArith.sq qI) (ivArith.ofInt 1))).mem q1 := by
    convert hR.sqrt (hR.add (hR.sq hQ) hone) using 1
    dsimp [q1, realArith, Arith.ofInt]; congr 1; push_cast; ring
  have hUp : (ivArith.mul sdzI (ivArith.sqrt (ivArith.add (ivArith.sq qI) (ivArith.ofInt 1)))).mem up :=
    hR.mul hSdz hQ1
  have hnt := nmrGm_rel hT2 (tup2Id_rel hR hL hLp) .N
  have hrt := nmrGm_rel hT2 (tup2Id_rel hR hU hUp) .R
  have hthL : (Iv.meet (ivArith.div lI (ivArith.add lI
      (ivArith.sqrt (ivArith.add (ivArith.sq lI)
        (ivArith.mul (ivArith.sq sdI)
          (ivArith.div (ivArith.sub (ivArith.ofInt 1) (ivArith.sq lI))
            (ivArith.add (ivArith.ofInt 1) (ivArith.mul (ivArith.sq qI) (ivArith.sq sdI))))))))) ivUnit).mem
      (l / (l + lp)) :=
    Iv.mem_meet (by simpa using hR.div hL (hR.add hL hLp))
      (ivUnit_mem (div_nonneg hl0 (by linarith)) ((div_le_one (by linarith)).mpr (by linarith)))
  set ntR := nmrGm (tup2Arith realArith) (tup2Id realArith l lp) .N
  set rtR := nmrGm (tup2Arith realArith) (tup2Id realArith u up) .R
  set PR := ntR.t1 + l ^ 2 * ntR.t01 / (l + lp)
  set QQR := rtR.t1 + u * rtR.t01
  set wR := (q + q1)⁻¹
  set AvR := sdz * PR
  set YhatR := AvR + QQR * wR
  have hP_mem := hR.add hnt.t1 (hR.mul (hR.mul hL hthL) hnt.t01)
  have hP_mem' : (ivArith.add (nmrGm (tup2Arith ivArith) (tup2Id ivArith lI
      (ivArith.sqrt (ivArith.add (ivArith.sq lI)
        (ivArith.mul (ivArith.sq sdI)
          (ivArith.div (ivArith.sub (ivArith.ofInt 1) (ivArith.sq lI))
            (ivArith.add (ivArith.ofInt 1) (ivArith.mul (ivArith.sq qI) (ivArith.sq sdI)))))))) .N).t1
      (ivArith.mul (ivArith.mul lI
        (Iv.meet (ivArith.div lI (ivArith.add lI
          (ivArith.sqrt (ivArith.add (ivArith.sq lI)
            (ivArith.mul (ivArith.sq sdI)
              (ivArith.div (ivArith.sub (ivArith.ofInt 1) (ivArith.sq lI))
                (ivArith.add (ivArith.ofInt 1) (ivArith.mul (ivArith.sq qI) (ivArith.sq sdI))))))))) ivUnit))
        (nmrGm (tup2Arith ivArith) (tup2Id ivArith lI
          (ivArith.sqrt (ivArith.add (ivArith.sq lI)
            (ivArith.mul (ivArith.sq sdI)
              (ivArith.div (ivArith.sub (ivArith.ofInt 1) (ivArith.sq lI))
                (ivArith.add (ivArith.ofInt 1) (ivArith.mul (ivArith.sq qI) (ivArith.sq sdI)))))))) .N).t01)).mem PR := by
    have hP_eq : realArith.add ntR.t1 (realArith.mul (realArith.mul l (l / (l + lp))) ntR.t01) = PR := by
      dsimp only [PR]; simp only [realArith_add, realArith_mul]
      generalize ntR.t1 = n1, ntR.t01 = n01; ring
    rwa [hP_eq] at hP_mem
  have hQQ_mem := hR.add hrt.t1 (hR.mul hU hrt.t01)
  have hw_mem := hR.inv (hR.add hQ hQ1)
  have hAv_mem := hR.mul hSdz hP_mem'
  have hYhat_mem : (case3QSdIv lI qI sdI).1.mem YhatR :=
    hR.add hAv_mem (hR.mul hQQ_mem hw_mem)
  have hYhat_pos : 0 < YhatR := Iv.pos_of_posB h1 hYhat_mem
  -- Relate YhatR to (evGm3_08 ℝ realArith l u d).1
  have hz_real : realArith.sub (realArith.sub (realArith.ofInt 1) (realArith.sq l)) (realArith.sq u) = z := by
    rw [← hz_ident]; dsimp [realArith, Arith.sub, Arith.ofInt]; push_cast; ring
  have hlp_real : realArith.sqrt (realArith.add (realArith.sq l) (realArith.mul d z)) = lp := by
    dsimp [lp, realArith]; congr 1; ring
  have hup_real : realArith.sqrt (realArith.add (realArith.sq u) (realArith.mul d z)) = up := by
    rw [hup_eq_sqrt]; dsimp [realArith]; congr 1; ring
  have hY_eq : YhatR = sdz * (evGm3_08 ℝ realArith l u d).1 := by
    dsimp only [evGm3_08, pair3Gm]
    rw [hz_real, hlp_real, hup_real]
    have huup : u + up = sdz * (q + q1) := by dsimp only [u, up]; ring
    have hqq1_ne : q + q1 ≠ 0 := by linarith
    simp only [realArith_add, realArith_mul, realArith_sq, realArith_div]
    dsimp only [YhatR, AvR, PR, QQR, wR]
    change _ = sdz * ((ntR.t1 + l * l * ntR.t01 / (l + lp)) + (rtR.t1 + u * rtR.t01) / (u + up))
    generalize ntR.t1 = n1, ntR.t01 = n01, rtR.t1 = r1, rtR.t01 = r01
    rw [huup]; field_simp [hsdz_pos.ne', hqq1_ne]
  have hY_pos : 0 < (evGm3_08 ℝ realArith l u d).1 :=
    pos_of_mul_pos_right (hY_eq ▸ hYhat_pos) hsdz_pos.le
  -- Lower bound x_eff for l2SdzLb
  set l2SdzI := ivArith.div (ivArith.sq lI) sdzI
  set sdzHiI : Iv := ⟨sdzI.hi, sdzI.hi, sdzI.ok⟩
  set x_eff : ℝ :=
    if l2SdzI.ok = true then l ^ 2 / sdz
    else if sdzI.ok = true then l ^ 2 / ((sdzI.hi : ℝ) / S)
    else 0
  have hx_mem : (cond l2SdzI.ok l2SdzI (ivArith.div (ivArith.sq lI) sdzHiI)).mem x_eff :=
    cond_div_sq_lb_mem hL hSdz
  have hx_le : x_eff ≤ l ^ 2 / sdz := by
    dsimp only [x_eff]
    split_ifs with h_ok1 h_ok2
    · exact le_rfl
    · exact div_le_div_of_nonneg_left (sq_nonneg l) hsdz_pos (hSdz h_ok2).2
    · positivity
  -- Enclosure of E_lb
  have htMain := hR.add (hR.div (hR.mul (hR.mul hal hQQ_mem) hrt.t0) htwo)
    (hR.mul (hR.div (hR.mul hQQ_mem (hR.sub (hR.mul hla hQQ_mem) (hR.mul hal hrt.t0))) htwo) (hR.sq hw_mem))
  have htA := hR.mul hAv_mem (hR.add (hR.add (hR.mul (hR.mul hal hQ) hrt.t0)
    (hR.mul (hR.mul hla hQQ_mem) hw_mem)) (hR.div (hR.mul hla hAv_mem) htwo))
  have htL := hR.mul (hR.add hAv_mem (hR.mul hQQ_mem hw_mem))
    (hR.mul (hR.mul (hR.sub hone hal) hx_mem) hnt.t0)
  have hnum := hR.add (hR.add htMain htA) htL
  have hden := hR.mul (hR.mul (hR.ofInt 8) (hR.sub hone hD)) hZ
  have htheta := hR.sub hone (hR.div (hR.sub (hR.mul hU hrt.t0) (hR.mul (hR.sq hL) hnt.t0)) (hR.mul hg0 hZ))
  have hEdiff := hR.sub (hR.div hnum hden) (hR.mul hmu (hR.sq htheta))
  set laR := lamRat08 realArith d
  set muR := muLin08 realArith d
  set alR : ℝ := 808 / 1000
  set Elb : ℝ :=
    ((alR * QQR * rtR.t0 / 2 + QQR * (laR * QQR - alR * rtR.t0) / 2 * wR ^ 2 +
      AvR * (alR * q * rtR.t0 + laR * QQR * wR + laR * AvR / 2) +
      YhatR * ((1 - alR) * x_eff * ntR.t0)) / (8 * (1 - d) * z)) -
    muR * (1 - (u * rtR.t0 - l ^ 2 * ntR.t0) / ((2688 / 1000 : ℝ) * z)) ^ 2
  have hEdiff_eq : realArith.sub (realArith.div
      (realArith.add (realArith.add
        (realArith.add (realArith.div (realArith.mul (realArith.mul (realArith.ofRat 808 1000)
          (realArith.add rtR.t1 (realArith.mul u rtR.t01))) rtR.t0) (realArith.ofInt 2))
          (realArith.mul (realArith.div (realArith.mul (realArith.add rtR.t1 (realArith.mul u rtR.t01))
            (realArith.sub (realArith.mul laR (realArith.add rtR.t1 (realArith.mul u rtR.t01)))
              (realArith.mul (realArith.ofRat 808 1000) rtR.t0))) (realArith.ofInt 2))
            (realArith.sq (realArith.inv (realArith.add q q1)))))
        (realArith.mul (realArith.mul sdz PR)
          (realArith.add (realArith.add (realArith.mul (realArith.mul (realArith.ofRat 808 1000) q) rtR.t0)
            (realArith.mul (realArith.mul laR (realArith.add rtR.t1 (realArith.mul u rtR.t01)))
              (realArith.inv (realArith.add q q1))))
            (realArith.div (realArith.mul laR (realArith.mul sdz PR)) (realArith.ofInt 2)))))
        (realArith.mul (realArith.add (realArith.mul sdz PR)
          (realArith.mul (realArith.add rtR.t1 (realArith.mul u rtR.t01)) (realArith.inv (realArith.add q q1))))
          (realArith.mul (realArith.mul (realArith.sub (realArith.ofInt 1) (realArith.ofRat 808 1000)) x_eff) ntR.t0)))
      (realArith.mul (realArith.mul (realArith.ofInt 8) (realArith.sub (realArith.ofInt 1) d)) z))
      (realArith.mul muR (realArith.sq (realArith.sub (realArith.ofInt 1)
        (realArith.div (realArith.sub (realArith.mul u rtR.t0) (realArith.mul (realArith.sq l) ntR.t0))
          (realArith.mul (realArith.ofRat 2688 1000) z))))) = Elb := by
    dsimp only [Elb, alR, YhatR, AvR, QQR, wR]
    simp only [realArith_ofRat, realArith_ofInt, realArith_add, realArith_sub,
      realArith_mul, realArith_sq, realArith_inv, realArith_div]
    generalize rtR.t0 = r0, rtR.t1 = r1, rtR.t01 = r01, ntR.t0 = n0, PR = pr,
      laR = la_, muR = mu_
    push_cast; ring
  rw [hEdiff_eq] at hEdiff
  have hE_mem : (case3QSdIv lI qI sdI).2.mem Elb :=
    mem_of_eq_cond_bad
      (c := Iv.nonnegB (nmrGm (tup2Arith ivArith) (tup2Id ivArith lI
        (ivArith.sqrt (ivArith.add (ivArith.sq lI)
          (ivArith.mul (ivArith.sq sdI)
            (ivArith.div (ivArith.sub (ivArith.ofInt 1) (ivArith.sq lI))
              (ivArith.add (ivArith.ofInt 1) (ivArith.mul (ivArith.sq qI) (ivArith.sq sdI)))))))) .N).t0)
      rfl hEdiff
  have hElb_pos : 0 < Elb := Iv.pos_of_posB (a := (case3QSdIv lI qI sdI).2) (x := Elb) h2 hE_mem
  have hw_inv : (q + q1) * wR = 1 := mul_inv_cancel₀ (by linarith)
  have hq1_sq : q1 ^ 2 = q ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hq1_sub : (q1 - q) * (q + q1) = 1 := by linear_combination hq1_sq
  have hw_eq : wR = q1 - q := by linear_combination -wR * hq1_sub + (q1 - q) * hw_inv
  have h1mw2 : 1 - wR ^ 2 = 2 * q * wR := by rw [hw_eq]; linear_combination -hq1_sq
  have hnt0_nn : 0 ≤ ntR.t0 := by
    have hdd := IsDD2Gm_nmrGm (IsDD2Gm_id l lp) hl0 hl1 hlp_pos.le
      (by
        have : lp ^ 2 < 1 := by dsimp [lp]; rw [Real.sq_sqrt (by positivity), ← hz_ident]; nlinarith
        nlinarith) .N
    rw [hdd.1]; exact nmrGm_N_nonneg hl0 hl1.le
  have htL_mono : YhatR * ((1 - alR) * x_eff * ntR.t0) ≤
      YhatR * ((1 - alR) * (l ^ 2 / sdz) * ntR.t0) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx_le (by dsimp [alR]; norm_num)) hnt0_nn)
      hYhat_pos.le
  have hden_pos : 0 < 8 * (1 - d) * z := by positivity
  have hE_eq : (evGm3_08 ℝ realArith l u d).2 =
      ((alR * QQR * rtR.t0 / 2 + QQR * (laR * QQR - alR * rtR.t0) / 2 * wR ^ 2 +
        AvR * (alR * q * rtR.t0 + laR * QQR * wR + laR * AvR / 2) +
        YhatR * ((1 - alR) * (l ^ 2 / sdz) * ntR.t0)) / (8 * (1 - d) * z)) -
      muR * (1 - (u * rtR.t0 - l ^ 2 * ntR.t0) / ((2688 / 1000 : ℝ) * z)) ^ 2 := by
    have hY' : (evGm3_08 ℝ realArith l u d).1 = YhatR / sdz := by
      rw [hY_eq, mul_div_cancel_left₀ _ hsdz_pos.ne']
    rw [evGm3_08_snd_of_fst hsdz_pos.ne' (by linarith) hz_pos.ne' hz_real hlp_real hup_real
      (show nmrGm (tup2Arith realArith) (tup2Id realArith l lp) .N = ntR from rfl)
      (show nmrGm (tup2Arith realArith) (tup2Id realArith u up) .R = rtR from rfl) hY']
    dsimp only [laR, muR, alR]
    congr 1; congr 1
    have h1_cancel : (YhatR / sdz) * ((808 / 1000 : ℝ) * u * rtR.t0 + (1 - 808 / 1000) * l ^ 2 * ntR.t0) =
        YhatR * ((808 / 1000 : ℝ) * q * rtR.t0) + YhatR * ((1 - 808 / 1000) * (l ^ 2 / sdz) * ntR.t0) := by
      rw [show u = q * sdz from rfl]
      generalize rtR.t0 = r0, ntR.t0 = n0, YhatR = yh, (808 / 1000 : ℝ) = al0,
        sdz = sdz_, l = l_, q = q_ at hsdz_pos ⊢
      field_simp [hsdz_pos.ne']
    have h2_cancel : lamRat08 realArith d * (d * z) * (YhatR / sdz) ^ 2 / 2 =
        lamRat08 realArith d * YhatR ^ 2 / 2 := by
      rw [← hsdz2]
      generalize lamRat08 realArith d = la0, YhatR = yh, sdz = sdz_ at hsdz_pos ⊢
      field_simp [hsdz_pos.ne']
    rw [h1_cancel, h2_cancel]
    dsimp only [YhatR]
    generalize rtR.t0 = r0, ntR.t0 = n0, lamRat08 realArith d = la_val,
      QQR = qq, AvR = av, (808 / 1000 : ℝ) = al0, wR = w_, l ^ 2 / sdz = l2s, q = q_ at h1mw2 ⊢
    linear_combination -(al0 * qq * r0 / 2) * h1mw2
  have hElb_le : Elb ≤ (evGm3_08 ℝ realArith l u d).2 := by
    rw [hE_eq]; dsimp only [Elb]
    exact sub_div_add_mono htL_mono hden_pos.le
  exact ⟨hY_pos, lt_of_lt_of_le hElb_pos hElb_le⟩

theorem case3TauIv_bridge {b : DBox} {p : Fin 3 → ℝ} (hp : b.box.mem p)
    (h1 : Iv.posB (case3TauIv (dboxIv0 b) (dboxIv1 b) (dboxIv2 b)).1 = true)
    (h2 : Iv.posB (case3TauIv (dboxIv0 b) (dboxIv1 b) (dboxIv2 b)).2 = true) :
    0 ≤ p 0 → 0 < p 1 → 0 < 1 - (p 0) ^ 2 - (p 1) ^ 2 → 0 < p 2 →
      (p 2 * p 1) ^ 2 / (1 - (p 0) ^ 2 - (p 1) ^ 2) ≤ 1 / 1024 →
        0 < (evGm3_08 ℝ realArith (p 0) (p 1) ((p 2 * p 1) ^ 2 / (1 - (p 0) ^ 2 - (p 1) ^ 2))).1 ∧
        0 < (evGm3_08 ℝ realArith (p 0) (p 1) ((p 2 * p 1) ^ 2 / (1 - (p 0) ^ 2 - (p 1) ^ 2))).2 := by
  intro hl0 hu0 hz_pos htau0 hd_max
  set l := p 0; set u := p 1; set tau := p 2
  set z := 1 - l ^ 2 - u ^ 2
  set sdz := tau * u
  have hsdz_pos : 0 < sdz := mul_pos htau0 hu0
  set d := sdz ^ 2 / z
  have hd0 : 0 < d := div_pos (sq_pos_of_pos hsdz_pos) hz_pos
  have hd_lt1 : d < 1 := by linarith
  have hdz_eq : d * z = sdz ^ 2 := div_mul_cancel₀ _ hz_pos.ne'
  have hl1 : l < 1 := by
    have : l ^ 2 < 1 := by dsimp [z] at hz_pos; linarith [sq_nonneg u, hz_pos]
    nlinarith
  have hu1 : u < 1 := by
    have : u ^ 2 < 1 := by dsimp [z] at hz_pos; linarith [sq_nonneg l, hz_pos]
    nlinarith
  have hL := dboxIv0_mem hp; have hU := dboxIv1_mem hp; have hTau := dboxIv2_mem hp
  generalize dboxIv0 b = lI, dboxIv1 b = uI, dboxIv2 b = tauI at h1 h2 hL hU hTau
  have hR := ivArith_rel; have hT2 := tup2Arith_rel hR
  have hone := hR.ofInt 1; have htwo := hR.ofInt 2
  have hal := hR.ofRat 808 1000; have hg0 := hR.ofRat 2688 1000
  set zI := ivArith.sub (ivArith.sub (ivArith.ofInt 1) (ivArith.sq lI)) (ivArith.sq uI)
  have hZ : zI.mem z := by
    convert hR.sub (hR.sub hone (hR.sq hL)) (hR.sq hU) using 1
    dsimp [z, realArith, Arith.sub, Arith.ofInt]; push_cast; ring
  set sdzI := ivArith.mul tauI uI
  have hSdz : sdzI.mem sdz := hR.mul hTau hU
  set dRawI := ivArith.div (ivArith.sq sdzI) zI
  have hdRaw : dRawI.mem d := by
    convert hR.div (hR.sq hSdz) hZ using 1
    dsimp [d, realArith, Arith.div]; ring
  have hdMax_val : ((Int.ofNat dMaxLoNat : Int) : ℝ) / (S : ℝ) = 1 / 1024 := by
    unfold dMaxLoNat S; norm_num
  -- Early-exit branch `(dRawI.ok && ilt dMaxLoNat dRawI.lo) = true` is impossible since `d ≤ 1/1024`!
  have hnot_gt : (dRawI.ok && ilt (Int.ofNat dMaxLoNat) dRawI.lo) = false := by
    by_contra htrue
    simp only [Bool.not_eq_false, Bool.and_eq_true, ilt_iff] at htrue
    have hlo_le : (dRawI.lo : ℝ) / S ≤ d := (hdRaw htrue.1).1
    have hlt' : ((Int.ofNat dMaxLoNat : Int) : ℝ) / S < (dRawI.lo : ℝ) / S :=
      div_lt_div_of_pos_right (by exact_mod_cast htrue.2) S_pos
    have : (1 / 1024 : ℝ) < d := lt_of_lt_of_le (hdMax_val ▸ hlt') hlo_le
    linarith [hd_max, this]
  set dI := cond dRawI.ok (Iv.meet dRawI (Iv.cst 0 (Int.ofNat dMaxLoNat))) Iv.bad
  have hD : dI.mem d :=
    cond_meet_cst0_mem hdRaw hd0.le fun _ => hdMax_val.symm ▸ hd_max
  have hla := lamRat08_rel hR hD; have hmu := muLin08_rel hR hD
  set lp := Real.sqrt (l ^ 2 + d * z)
  set t1 := Real.sqrt (1 + tau ^ 2)
  set up := u * t1
  have hlp_pos : 0 < lp := Real.sqrt_pos.mpr (by positivity)
  have ht1_pos : 0 < t1 := Real.sqrt_pos.mpr (by positivity)
  have hup_pos : 0 < up := mul_pos hu0 ht1_pos
  have hup_eq_sqrt : up = Real.sqrt (u ^ 2 + d * z) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) hup_pos.le]
    dsimp only [up]; rw [mul_pow, (show t1 ^ 2 = 1 + tau ^ 2 from Real.sq_sqrt (by positivity)), hdz_eq]; dsimp only [sdz]; ring
  set lpI := ivArith.sqrt (ivArith.add (ivArith.sq lI) (ivArith.mul dI zI))
  have hLp : lpI.mem lp := by
    convert hR.sqrt (hR.add (hR.sq hL) (hR.mul hD hZ)) using 1
    dsimp [lp, realArith]; congr 1; ring
  set t1I := ivArith.sqrt (ivArith.add (ivArith.ofInt 1) (ivArith.sq tauI))
  have hT1 : t1I.mem t1 := by
    convert hR.sqrt (hR.add hone (hR.sq hTau)) using 1
    dsimp [t1, realArith, Arith.ofInt]; congr 1; push_cast; ring
  set upI := ivArith.mul uI t1I
  have hUp : upI.mem up := hR.mul hU hT1
  have hnt := nmrGm_rel hT2 (tup2Id_rel hR hL hLp) .N
  have hrt := nmrGm_rel hT2 (tup2Id_rel hR hU hUp) .R
  have hthL : (Iv.meet (ivArith.div lI (ivArith.add lI lpI)) ivUnit).mem
      (l / (l + lp)) :=
    Iv.mem_meet (by simpa using hR.div hL (hR.add hL hLp))
      (ivUnit_mem (div_nonneg hl0 (by linarith)) ((div_le_one (by linarith)).mpr (by linarith)))
  set ntR := nmrGm (tup2Arith realArith) (tup2Id realArith l lp) .N
  set rtR := nmrGm (tup2Arith realArith) (tup2Id realArith u up) .R
  set PR := ntR.t1 + l ^ 2 * ntR.t01 / (l + lp)
  set QQR := rtR.t1 + u * rtR.t01
  set wtR := (1 + t1)⁻¹
  set BvR := u * PR
  set YchkR := BvR + QQR * wtR
  have hP_mem_raw := hR.add hnt.t1 (hR.mul (hR.mul hL hthL) hnt.t01)
  have hP_mem' : (ivArith.add (nmrGm (tup2Arith ivArith) (tup2Id ivArith lI lpI) .N).t1
      (ivArith.mul (ivArith.mul lI
        (Iv.meet (ivArith.div lI (ivArith.add lI lpI)) ivUnit))
        (nmrGm (tup2Arith ivArith) (tup2Id ivArith lI lpI) .N).t01)).mem PR := by
    have hP_eq : realArith.add ntR.t1 (realArith.mul (realArith.mul l (l / (l + lp))) ntR.t01) = PR := by
      dsimp only [PR]; simp only [realArith_add, realArith_mul]
      generalize ntR.t1 = n1, ntR.t01 = n01; ring
    rwa [hP_eq] at hP_mem_raw
  have hQQ_mem := hR.add hrt.t1 (hR.mul hU hrt.t01)
  have hwt_mem : (ivArith.inv (ivArith.add (ivArith.ofInt 1) t1I)).mem wtR := by
    convert hR.inv (hR.add hone hT1) using 1
    dsimp [wtR, realArith, Arith.ofInt]; push_cast; ring
  have hBv_mem := hR.mul hU hP_mem'
  have hcase_eq : case3TauIv lI uI tauI =
      (ivArith.add (ivArith.mul uI
          (ivArith.add (nmrGm (tup2Arith ivArith) (tup2Id ivArith lI lpI) .N).t1
            (ivArith.mul (ivArith.mul lI
              (Iv.meet (ivArith.div lI (ivArith.add lI lpI)) ivUnit))
              (nmrGm (tup2Arith ivArith) (tup2Id ivArith lI lpI) .N).t01)))
        (ivArith.mul (ivArith.add (nmrGm (tup2Arith ivArith) (tup2Id ivArith uI upI) .R).t1
          (ivArith.mul uI (nmrGm (tup2Arith ivArith) (tup2Id ivArith uI upI) .R).t01))
          (ivArith.inv (ivArith.add (ivArith.ofInt 1) t1I))),
       cond (Iv.nonnegB (nmrGm (tup2Arith ivArith) (tup2Id ivArith lI lpI) .N).t0)
        (ivArith.sub
          (ivArith.div
            (ivArith.add
              (ivArith.add
                (ivArith.add (ivArith.div (ivArith.mul (ivArith.mul (ivArith.ofRat 808 1000)
                  (ivArith.add (nmrGm (tup2Arith ivArith) (tup2Id ivArith uI upI) .R).t1
                    (ivArith.mul uI (nmrGm (tup2Arith ivArith) (tup2Id ivArith uI upI) .R).t01)))
                  (nmrGm (tup2Arith ivArith) (tup2Id ivArith uI upI) .R).t0) (ivArith.ofInt 2))
                  (ivArith.mul (ivArith.div (ivArith.mul
                    (ivArith.add (nmrGm (tup2Arith ivArith) (tup2Id ivArith uI upI) .R).t1
                      (ivArith.mul uI (nmrGm (tup2Arith ivArith) (tup2Id ivArith uI upI) .R).t01))
                    (ivArith.sub (ivArith.mul (lamRat08 ivArith dI)
                      (ivArith.add (nmrGm (tup2Arith ivArith) (tup2Id ivArith uI upI) .R).t1
                        (ivArith.mul uI (nmrGm (tup2Arith ivArith) (tup2Id ivArith uI upI) .R).t01)))
                      (ivArith.mul (ivArith.ofRat 808 1000) (nmrGm (tup2Arith ivArith) (tup2Id ivArith uI upI) .R).t0)))
                    (ivArith.ofInt 2))
                    (ivArith.sq (ivArith.mul tauI (ivArith.inv (ivArith.add (ivArith.ofInt 1) t1I))))))
                (ivArith.mul (ivArith.mul uI
                  (ivArith.add (nmrGm (tup2Arith ivArith) (tup2Id ivArith lI lpI) .N).t1
                    (ivArith.mul (ivArith.mul lI
                      (Iv.meet (ivArith.div lI (ivArith.add lI lpI)) ivUnit))
                      (nmrGm (tup2Arith ivArith) (tup2Id ivArith lI lpI) .N).t01)))
                  (ivArith.add (ivArith.add (ivArith.mul (ivArith.ofRat 808 1000)
                    (nmrGm (tup2Arith ivArith) (tup2Id ivArith uI upI) .R).t0)
                    (ivArith.mul (ivArith.mul (lamRat08 ivArith dI) (ivArith.sq tauI))
                      (ivArith.mul (ivArith.add (nmrGm (tup2Arith ivArith) (tup2Id ivArith uI upI) .R).t1
                        (ivArith.mul uI (nmrGm (tup2Arith ivArith) (tup2Id ivArith uI upI) .R).t01))
                        (ivArith.inv (ivArith.add (ivArith.ofInt 1) t1I)))))
                    (ivArith.div (ivArith.mul (ivArith.mul (lamRat08 ivArith dI) (ivArith.sq tauI))
                      (ivArith.mul uI
                        (ivArith.add (nmrGm (tup2Arith ivArith) (tup2Id ivArith lI lpI) .N).t1
                          (ivArith.mul (ivArith.mul lI
                            (Iv.meet (ivArith.div lI (ivArith.add lI lpI)) ivUnit))
                            (nmrGm (tup2Arith ivArith) (tup2Id ivArith lI lpI) .N).t01))))
                      (ivArith.ofInt 2)))))
              (ivArith.mul
                (ivArith.add (ivArith.mul uI
                  (ivArith.add (nmrGm (tup2Arith ivArith) (tup2Id ivArith lI lpI) .N).t1
                    (ivArith.mul (ivArith.mul lI
                      (Iv.meet (ivArith.div lI (ivArith.add lI lpI)) ivUnit))
                      (nmrGm (tup2Arith ivArith) (tup2Id ivArith lI lpI) .N).t01)))
                  (ivArith.mul (ivArith.add (nmrGm (tup2Arith ivArith) (tup2Id ivArith uI upI) .R).t1
                    (ivArith.mul uI (nmrGm (tup2Arith ivArith) (tup2Id ivArith uI upI) .R).t01))
                    (ivArith.inv (ivArith.add (ivArith.ofInt 1) t1I))))
                (ivArith.mul (ivArith.mul (ivArith.sub (ivArith.ofInt 1) (ivArith.ofRat 808 1000))
                  (cond (ivArith.div (ivArith.sq lI) uI).ok
                    (ivArith.div (ivArith.sq lI) uI)
                    (ivArith.div (ivArith.sq lI) ⟨uI.hi, uI.hi, uI.ok⟩)))
                  (nmrGm (tup2Arith ivArith) (tup2Id ivArith lI lpI) .N).t0)))
            (ivArith.mul (ivArith.mul (ivArith.ofInt 8) (ivArith.sub (ivArith.ofInt 1) dI)) zI))
          (ivArith.mul (muLin08 ivArith dI)
            (ivArith.sq (ivArith.sub (ivArith.ofInt 1)
              (ivArith.div (ivArith.sub (ivArith.mul uI
                (nmrGm (tup2Arith ivArith) (tup2Id ivArith uI upI) .R).t0)
                (ivArith.mul (ivArith.sq lI)
                  (nmrGm (tup2Arith ivArith) (tup2Id ivArith lI lpI) .N).t0))
                (ivArith.mul (ivArith.ofRat 2688 1000) zI))))))
        Iv.bad) := by
    unfold case3TauIv
    change cond (dRawI.ok && ilt (Int.ofNat dMaxLoNat) dRawI.lo) _ _ = _
    rw [hnot_gt]; rfl
  have hYchk_mem : (case3TauIv lI uI tauI).1.mem YchkR := by
    rw [hcase_eq]; exact hR.add hBv_mem (hR.mul hQQ_mem hwt_mem)
  have hYchk_pos : 0 < YchkR := Iv.pos_of_posB h1 hYchk_mem
  have hz_real : realArith.sub (realArith.sub (realArith.ofInt 1) (realArith.sq l)) (realArith.sq u) = z := by
    dsimp [z, realArith, Arith.sub, Arith.ofInt]; push_cast; ring
  have hlp_real : realArith.sqrt (realArith.add (realArith.sq l) (realArith.mul d z)) = lp := by
    dsimp [lp, realArith]; congr 1; ring
  have hup_real : realArith.sqrt (realArith.add (realArith.sq u) (realArith.mul d z)) = up := by
    rw [hup_eq_sqrt]; dsimp [realArith]; congr 1; ring
  have hY_eq : YchkR = u * (evGm3_08 ℝ realArith l u d).1 := by
    dsimp only [evGm3_08, pair3Gm]
    rw [hz_real, hlp_real, hup_real]
    have huup : u + up = u * (1 + t1) := by dsimp only [up]; ring
    have h1t1_ne : 1 + t1 ≠ 0 := by linarith
    simp only [realArith_add, realArith_mul, realArith_sq, realArith_div]
    dsimp only [YchkR, BvR, PR, QQR, wtR]
    change _ = u * ((ntR.t1 + l * l * ntR.t01 / (l + lp)) + (rtR.t1 + u * rtR.t01) / (u + up))
    generalize ntR.t1 = n1, ntR.t01 = n01, rtR.t1 = r1, rtR.t01 = r01
    rw [huup]; field_simp [hu0.ne', h1t1_ne]
  have hY_pos : 0 < (evGm3_08 ℝ realArith l u d).1 :=
    pos_of_mul_pos_right (hY_eq ▸ hYchk_pos) hu0.le
  -- Lower bound x_eff for l2ULb
  set l2UI := ivArith.div (ivArith.sq lI) uI
  set uHiI : Iv := ⟨uI.hi, uI.hi, uI.ok⟩
  set x_eff : ℝ :=
    if l2UI.ok = true then l ^ 2 / u
    else if uI.ok = true then l ^ 2 / ((uI.hi : ℝ) / S)
    else 0
  have hx_mem : (cond l2UI.ok l2UI (ivArith.div (ivArith.sq lI) uHiI)).mem x_eff :=
    cond_div_sq_lb_mem hL hU
  have hx_le : x_eff ≤ l ^ 2 / u := by
    dsimp only [x_eff]
    split_ifs with h_ok1 h_ok2
    · exact le_rfl
    · exact div_le_div_of_nonneg_left (sq_nonneg l) hu0 (hU h_ok2).2
    · positivity
  have htwt2 := hR.sq (hR.mul hTau hwt_mem)
  have htMain := hR.add (hR.div (hR.mul (hR.mul hal hQQ_mem) hrt.t0) htwo)
    (hR.mul (hR.div (hR.mul hQQ_mem (hR.sub (hR.mul hla hQQ_mem) (hR.mul hal hrt.t0))) htwo) htwt2)
  have hlt2 := hR.mul hla (hR.sq hTau)
  have htB := hR.mul hBv_mem (hR.add (hR.add (hR.mul hal hrt.t0) (hR.mul hlt2 (hR.mul hQQ_mem hwt_mem)))
    (hR.div (hR.mul hlt2 hBv_mem) htwo))
  have htL := hR.mul (hR.add hBv_mem (hR.mul hQQ_mem hwt_mem))
    (hR.mul (hR.mul (hR.sub hone hal) hx_mem) hnt.t0)
  have hnum := hR.add (hR.add htMain htB) htL
  have hden := hR.mul (hR.mul (hR.ofInt 8) (hR.sub hone hD)) hZ
  have htheta := hR.sub hone (hR.div (hR.sub (hR.mul hU hrt.t0) (hR.mul (hR.sq hL) hnt.t0)) (hR.mul hg0 hZ))
  have hEdiff := hR.sub (hR.div hnum hden) (hR.mul hmu (hR.sq htheta))
  set laR := lamRat08 realArith d
  set muR := muLin08 realArith d
  set alR : ℝ := 808 / 1000
  set Elb : ℝ :=
    ((alR * QQR * rtR.t0 / 2 + QQR * (laR * QQR - alR * rtR.t0) / 2 * (tau * wtR) ^ 2 +
      BvR * (alR * rtR.t0 + laR * tau ^ 2 * (QQR * wtR) + laR * tau ^ 2 * BvR / 2) +
      YchkR * ((1 - alR) * x_eff * ntR.t0)) / (8 * (1 - d) * z)) -
    muR * (1 - (u * rtR.t0 - l ^ 2 * ntR.t0) / ((2688 / 1000 : ℝ) * z)) ^ 2
  have hEdiff_eq : realArith.sub (realArith.div
      (realArith.add (realArith.add
        (realArith.add (realArith.div (realArith.mul (realArith.mul (realArith.ofRat 808 1000)
          (realArith.add rtR.t1 (realArith.mul u rtR.t01))) rtR.t0) (realArith.ofInt 2))
          (realArith.mul (realArith.div (realArith.mul (realArith.add rtR.t1 (realArith.mul u rtR.t01))
            (realArith.sub (realArith.mul laR (realArith.add rtR.t1 (realArith.mul u rtR.t01)))
              (realArith.mul (realArith.ofRat 808 1000) rtR.t0))) (realArith.ofInt 2))
            (realArith.sq (realArith.mul tau wtR))))
        (realArith.mul (realArith.mul u PR)
          (realArith.add (realArith.add (realArith.mul (realArith.ofRat 808 1000) rtR.t0)
            (realArith.mul (realArith.mul laR (realArith.sq tau))
              (realArith.mul (realArith.add rtR.t1 (realArith.mul u rtR.t01)) wtR)))
            (realArith.div (realArith.mul (realArith.mul laR (realArith.sq tau))
              (realArith.mul u PR)) (realArith.ofInt 2)))))
        (realArith.mul (realArith.add (realArith.mul u PR)
          (realArith.mul (realArith.add rtR.t1 (realArith.mul u rtR.t01)) wtR))
          (realArith.mul (realArith.mul (realArith.sub (realArith.ofInt 1) (realArith.ofRat 808 1000)) x_eff) ntR.t0)))
      (realArith.mul (realArith.mul (realArith.ofInt 8) (realArith.sub (realArith.ofInt 1) d)) z))
      (realArith.mul muR (realArith.sq (realArith.sub (realArith.ofInt 1)
        (realArith.div (realArith.sub (realArith.mul u rtR.t0) (realArith.mul (realArith.sq l) ntR.t0))
          (realArith.mul (realArith.ofRat 2688 1000) z))))) = Elb := by
    dsimp only [Elb, alR, YchkR, BvR, QQR]
    simp only [realArith_ofRat, realArith_ofInt, realArith_add, realArith_sub,
      realArith_mul, realArith_sq, realArith_div]
    generalize rtR.t0 = r0, rtR.t1 = r1, rtR.t01 = r01, ntR.t0 = n0, PR = pr,
      laR = la_, muR = mu_, wtR = wt_
    push_cast; ring
  rw [hEdiff_eq] at hEdiff
  have hE_mem : (case3TauIv lI uI tauI).2.mem Elb := by
    rw [hcase_eq]
    exact cond_true_or_bad_mem _ hEdiff
  have hElb_pos : 0 < Elb := Iv.pos_of_posB (a := (case3TauIv lI uI tauI).2) (x := Elb) h2 hE_mem
  have hwt_inv : (1 + t1) * wtR = 1 := mul_inv_cancel₀ (by linarith)
  have ht1_sq : t1 ^ 2 = 1 + tau ^ 2 := Real.sq_sqrt (by positivity)
  have ht1_sub : (t1 - 1) * (1 + t1) = tau ^ 2 := by linear_combination ht1_sq
  have htau2_wt : tau ^ 2 * wtR = t1 - 1 := by linear_combination -wtR * ht1_sub + (t1 - 1) * hwt_inv
  have h1mtwt2 : 1 - (tau * wtR) ^ 2 = 2 * wtR := by
    calc 1 - (tau * wtR) ^ 2 = 1 - (tau ^ 2 * wtR) * wtR := by ring
      _ = 1 - (t1 - 1) * wtR := by rw [htau2_wt]
      _ = 2 * wtR := by linear_combination -hwt_inv
  have hnt0_nn : 0 ≤ ntR.t0 := by
    have hdd := IsDD2Gm_nmrGm (IsDD2Gm_id l lp) hl0 hl1 hlp_pos.le
      (by
        have : lp ^ 2 < 1 := by dsimp [lp]; rw [Real.sq_sqrt (by positivity)]; dsimp [z]; nlinarith
        nlinarith) .N
    rw [hdd.1]; exact nmrGm_N_nonneg hl0 hl1.le
  have htL_mono : YchkR * ((1 - alR) * x_eff * ntR.t0) ≤
      YchkR * ((1 - alR) * (l ^ 2 / u) * ntR.t0) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx_le (by dsimp [alR]; norm_num)) hnt0_nn)
      hYchk_pos.le
  have hden_pos : 0 < 8 * (1 - d) * z := by positivity
  have hE_eq : (evGm3_08 ℝ realArith l u d).2 =
      ((alR * QQR * rtR.t0 / 2 + QQR * (laR * QQR - alR * rtR.t0) / 2 * (tau * wtR) ^ 2 +
        BvR * (alR * rtR.t0 + laR * tau ^ 2 * (QQR * wtR) + laR * tau ^ 2 * BvR / 2) +
        YchkR * ((1 - alR) * (l ^ 2 / u) * ntR.t0)) / (8 * (1 - d) * z)) -
      muR * (1 - (u * rtR.t0 - l ^ 2 * ntR.t0) / ((2688 / 1000 : ℝ) * z)) ^ 2 := by
    have hY' : (evGm3_08 ℝ realArith l u d).1 = YchkR / u := by
      rw [hY_eq, mul_div_cancel_left₀ _ hu0.ne']
    have hdz_tau : d * z = tau ^ 2 * u ^ 2 := by dsimp [sdz] at hdz_eq; linear_combination hdz_eq
    rw [evGm3_08_snd_of_fst hu0.ne' (by linarith) hz_pos.ne' hz_real hlp_real hup_real
      (show nmrGm (tup2Arith realArith) (tup2Id realArith l lp) .N = ntR from rfl)
      (show nmrGm (tup2Arith realArith) (tup2Id realArith u up) .R = rtR from rfl) hY']
    dsimp only [laR, muR, alR]
    congr 1; congr 1
    have h1_cancel : (YchkR / u) * ((808 / 1000 : ℝ) * u * rtR.t0 + (1 - 808 / 1000) * l ^ 2 * ntR.t0) =
        YchkR * ((808 / 1000 : ℝ) * rtR.t0) + YchkR * ((1 - 808 / 1000) * (l ^ 2 / u) * ntR.t0) := by
      generalize rtR.t0 = r0, ntR.t0 = n0, YchkR = yc, (808 / 1000 : ℝ) = al0,
        u = u_, l = l_ at hu0 ⊢
      field_simp [hu0.ne']
    have h2_cancel : lamRat08 realArith d * (d * z) * (YchkR / u) ^ 2 / 2 =
        lamRat08 realArith d * tau ^ 2 * YchkR ^ 2 / 2 := by
      rw [hdz_tau]
      generalize lamRat08 realArith d = la0, YchkR = yc, u = u_, tau = tau_ at hu0 ⊢
      field_simp [hu0.ne']
    rw [h1_cancel, h2_cancel]
    dsimp only [YchkR]
    generalize rtR.t0 = r0, ntR.t0 = n0, lamRat08 realArith d = la_val,
      QQR = qq, BvR = bv, (808 / 1000 : ℝ) = al0, wtR = wt_, l ^ 2 / u = l2u, tau = tau_ at h1mtwt2 ⊢
    linear_combination -(al0 * qq * r0 / 2) * h1mtwt2
  have hElb_le : Elb ≤ (evGm3_08 ℝ realArith l u d).2 := by
    rw [hE_eq]; dsimp only [Elb]
    exact sub_div_add_mono htL_mono hden_pos.le
  exact ⟨hY_pos, lt_of_lt_of_le hElb_pos hElb_le⟩

/-! ## 7. Twelve-Band Parameter Envelopes (`s_gm_sq_eq_fac`) & Master Assembly -/

noncomputable def fac_gm (d : ℝ) : ℝ :=
  4 / (Real.sqrt d + Real.sqrt (1 - d) + 1) ^ 2

theorem s_gm_sq_eq_fac {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    s_gm d ^ 2 = (4 * d * (1 - d)) * fac_gm d := by
  unfold s_gm b_kern tsallisHalf s1 fac_gm
  have hpos : 0 < Real.sqrt d + Real.sqrt (1 - d) + 1 := by positivity
  have hsd2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0
  have hs1d2 : Real.sqrt (1 - d) ^ 2 = 1 - d := Real.sq_sqrt (by linarith)
  have hprod : (Real.sqrt d + Real.sqrt (1 - d) - 1) * (Real.sqrt d + Real.sqrt (1 - d) + 1) =
      2 * (Real.sqrt d * Real.sqrt (1 - d)) := by
    linear_combination hsd2 + hs1d2
  have hprod2 : (Real.sqrt d + Real.sqrt (1 - d) - 1) ^ 2 * (Real.sqrt d + Real.sqrt (1 - d) + 1) ^ 2 =
      4 * d * (1 - d) := by
    calc (Real.sqrt d + Real.sqrt (1 - d) - 1) ^ 2 * (Real.sqrt d + Real.sqrt (1 - d) + 1) ^ 2
        = ((Real.sqrt d + Real.sqrt (1 - d) - 1) * (Real.sqrt d + Real.sqrt (1 - d) + 1)) ^ 2 := by ring
      _ = (2 * (Real.sqrt d * Real.sqrt (1 - d))) ^ 2 := by rw [hprod]
      _ = 4 * Real.sqrt d ^ 2 * Real.sqrt (1 - d) ^ 2 := by ring
      _ = 4 * d * (1 - d) := by rw [hsd2, hs1d2]
  field_simp [hpos.ne']
  linear_combination 4 * hprod2

theorem fac_gm_antitone {d0 d : ℝ} (hd0 : 0 ≤ d0) (hle : d0 ≤ d) (hd : d ≤ 1 / 2) :
    fac_gm d ≤ fac_gm d0 := by
  unfold fac_gm
  have hp0 : 0 < Real.sqrt d0 + Real.sqrt (1 - d0) + 1 := by positivity
  have hp1 : 0 < Real.sqrt d + Real.sqrt (1 - d) + 1 := by positivity
  have hprod_le : d0 * (1 - d0) ≤ d * (1 - d) := by nlinarith
  have hsq_le : (Real.sqrt d0 + Real.sqrt (1 - d0)) ^ 2 ≤
      (Real.sqrt d + Real.sqrt (1 - d)) ^ 2 := by
    have e0 : (Real.sqrt d0 + Real.sqrt (1 - d0)) ^ 2 = 1 + 2 * Real.sqrt (d0 * (1 - d0)) := by
      rw [add_sq, Real.sq_sqrt hd0, Real.sq_sqrt (by linarith), mul_assoc 2, ← Real.sqrt_mul hd0]; ring
    have e1 : (Real.sqrt d + Real.sqrt (1 - d)) ^ 2 = 1 + 2 * Real.sqrt (d * (1 - d)) := by
      rw [add_sq, Real.sq_sqrt (hd0.trans hle), Real.sq_sqrt (by linarith), mul_assoc 2, ← Real.sqrt_mul (hd0.trans hle)]; ring
    rw [e0, e1]; linarith [Real.sqrt_le_sqrt hprod_le]
  have hsum_le : Real.sqrt d0 + Real.sqrt (1 - d0) ≤ Real.sqrt d + Real.sqrt (1 - d) := by
    nlinarith [Real.sqrt_nonneg d0, Real.sqrt_nonneg (1 - d0),
      Real.sqrt_nonneg d, Real.sqrt_nonneg (1 - d)]
  exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hp0)
    (by nlinarith)

private lemma mu_poly_mono {u0 u : ℝ} (hu0 : 0 ≤ u0) (hle : u0 ≤ u) (hu : u ≤ 1 / 10) :
    (80613 / 100000 - (3 / 10) * u0 ^ 2) * (2 + u0 - (51 / 100) * u0 ^ 2) ^ 2 ≤
      (80613 / 100000 - (3 / 10) * u ^ 2) * (2 + u - (51 / 100) * u ^ 2) ^ 2 := by
  set c0 : ℝ := 80613 / 100000
  have hc0 : (803 / 1000 : ℝ) ≤ c0 := by dsimp [c0]; norm_num
  clear_value c0
  have hu_sq : u ^ 2 ≤ 1 / 100 := by nlinarith
  have hu0_sq : u0 ^ 2 ≤ 1 / 100 := by nlinarith
  have hAu : (4 / 5 : ℝ) ≤ c0 - (3 / 10) * u ^ 2 := by linarith
  have hBu : (2 : ℝ) ≤ 2 + u - (51 / 100) * u ^ 2 := by nlinarith
  have hB0_lo : (2 : ℝ) ≤ 2 + u0 - (51 / 100) * u0 ^ 2 := by nlinarith
  have hB0_hi : 2 + u0 - (51 / 100) * u0 ^ 2 ≤ 21 / 10 := by nlinarith
  have h1sub : (4 / 5 : ℝ) ≤ 1 - (51 / 100) * (u + u0) := by linarith
  have hdiff : (c0 - (3 / 10) * u ^ 2) * (2 + u - (51 / 100) * u ^ 2) ^ 2 -
      (c0 - (3 / 10) * u0 ^ 2) * (2 + u0 - (51 / 100) * u0 ^ 2) ^ 2 =
      (u - u0) * ((c0 - (3 / 10) * u ^ 2) * ((2 + u - (51 / 100) * u ^ 2) + (2 + u0 - (51 / 100) * u0 ^ 2)) *
        (1 - (51 / 100) * (u + u0)) - (3 / 10) * (u + u0) * (2 + u0 - (51 / 100) * u0 ^ 2) ^ 2) := by
    ring
  set Au := c0 - (3 / 10) * u ^ 2
  set Bu := 2 + u - (51 / 100) * u ^ 2
  set B0 := 2 + u0 - (51 / 100) * u0 ^ 2
  have hdiff' : Au * Bu ^ 2 - (c0 - (3 / 10) * u0 ^ 2) * B0 ^ 2 =
      (u - u0) * (Au * (Bu + B0) * (1 - (51 / 100) * (u + u0)) - (3 / 10) * (u + u0) * B0 ^ 2) := hdiff
  clear_value Au Bu B0
  have hpos1 : (64 / 25 : ℝ) ≤ Au * (Bu + B0) * (1 - (51 / 100) * (u + u0)) := by
    have h1 : (16 / 5 : ℝ) ≤ Au * (Bu + B0) := by nlinarith
    nlinarith
  have hneg1 : (3 / 10) * (u + u0) * B0 ^ 2 ≤ (3 / 10) * (1 / 5) * (441 / 100) := by
    have hB02 : B0 ^ 2 ≤ 441 / 100 := by nlinarith
    nlinarith
  have hprod : 0 ≤ (u - u0) * (Au * (Bu + B0) * (1 - (51 / 100) * (u + u0)) -
      (3 / 10) * (u + u0) * B0 ^ 2) := mul_nonneg (by linarith) (by linarith)
  linarith

private lemma mu_fac_le_muLin08_of_witness {mu rlo dLo d : ℝ}
    (hrlo0 : 0 ≤ rlo) (hrlo2 : rlo ^ 2 ≤ dLo) (hdLo : dLo ≤ d) (hdHi : d ≤ 1 / 200)
    (hwit : 4 * mu ≤ (80613 / 100000 - (3 / 10) * rlo ^ 2) * (2 + rlo - (51 / 100) * rlo ^ 2) ^ 2) :
    mu * fac_gm d ≤ muLin08 realArith d := by
  have hd0 : 0 ≤ d := (sq_nonneg rlo).trans (hrlo2.trans hdLo)
  set u := Real.sqrt d
  have hu0 : 0 ≤ u := Real.sqrt_nonneg d
  have hu2 : u ^ 2 = d := Real.sq_sqrt hd0
  have hu_le : u ≤ 1 / 10 := by nlinarith
  have hrlo_le : rlo ≤ u := by nlinarith
  have hmono := hwit.trans (mu_poly_mono hrlo0 hrlo_le hu_le)
  have hsqrt1d : 1 - (51 / 100) * u ^ 2 ≤ Real.sqrt (1 - d) := by
    rw [Real.le_sqrt (by nlinarith) (by linarith)]
    nlinarith
  have hden_ge : 2 + u - (51 / 100) * u ^ 2 ≤ Real.sqrt d + Real.sqrt (1 - d) + 1 := by
    dsimp [u] at hsqrt1d ⊢; linarith
  have hden_pos0 : 0 < 2 + u - (51 / 100) * u ^ 2 := by nlinarith
  have hden_pos1 : 0 < Real.sqrt d + Real.sqrt (1 - d) + 1 := by positivity
  have hmuLin_eq : muLin08 realArith d = 80613 / 100000 - (3 / 10) * u ^ 2 := by
    rw [← hu2]; dsimp [muLin08]; simp
  have hmuLin_pos : 0 < 80613 / 100000 - (3 / 10) * u ^ 2 := by
    have : u ^ 2 ≤ 1 / 100 := by nlinarith
    linarith
  rw [hmuLin_eq]; unfold fac_gm
  rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hden_pos1)]
  have hsq_ge : (2 + u - (51 / 100) * u ^ 2) ^ 2 ≤ (Real.sqrt d + Real.sqrt (1 - d) + 1) ^ 2 := by
    nlinarith
  rw [mul_comm mu 4]
  exact hmono.trans (mul_le_mul_of_nonneg_left hsq_ge hmuLin_pos.le)

theorem lamRat08_mono {d dHi : ℝ} (hd0 : 0 ≤ d) (hle : d ≤ dHi) :
    lamRat08 realArith d ≤ 8143 / 10000 + 32 * dHi / (1 + 480 * dHi) + (16 / 5) * dHi := by
  have hdHi0 : 0 ≤ dHi := hd0.trans hle
  have h1 : 32 * d / (1 + 480 * d) ≤ 32 * dHi / (1 + 480 * dHi) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have heq : lamRat08 realArith d = 8143 / 10000 + 32 * d / (1 + 480 * d) + (16 / 5) * d := by
    dsimp [lamRat08, realArith, Arith.div, Arith.ofInt]; push_cast; ring
  rw [heq]; linarith

theorem band08_lam_mu_bounds (k : Fin 12) (hk : k.val < 9)
    {d : ℝ} (hd0 : 0 < d) (hdLo : ((nearOneBand k).dLo : ℝ) ≤ d) (hdHi : d ≤ ((nearOneBand k).dHi : ℝ)) :
    ((nearOneBand k).al : ℝ) = 808 / 1000 ∧
    d ≤ 1 / 200 ∧
    lamRat08 realArith d ≤ ((nearOneBand k).lam : ℝ) ∧
    ((nearOneBand k).mu : ℝ) * fac_gm d ≤ muLin08 realArith d := by
  fin_cases k
  · refine ⟨by simp [nearOneBand], by simp [nearOneBand] at hdHi; linarith,
      (lamRat08_mono hd0.le hdHi).trans (by simp [nearOneBand]; norm_num),
      mu_fac_le_muLin08_of_witness (rlo := 0) le_rfl (by simp [nearOneBand]) hdLo
        (by simp [nearOneBand] at hdHi; linarith) (by simp [nearOneBand]; norm_num)⟩
  · refine ⟨by simp [nearOneBand], by simp [nearOneBand] at hdHi; linarith,
      (lamRat08_mono hd0.le hdHi).trans (by simp [nearOneBand]; norm_num),
      mu_fac_le_muLin08_of_witness (rlo := 1581 / 500000) (by norm_num)
        (by simp [nearOneBand]; norm_num) hdLo
        (by simp [nearOneBand] at hdHi; linarith) (by simp [nearOneBand]; norm_num)⟩
  · refine ⟨by simp [nearOneBand], by simp [nearOneBand] at hdHi; linarith,
      (lamRat08_mono hd0.le hdHi).trans (by simp [nearOneBand]; norm_num),
      mu_fac_le_muLin08_of_witness (rlo := 7071 / 1000000) (by norm_num)
        (by simp [nearOneBand]; norm_num) hdLo
        (by simp [nearOneBand] at hdHi; linarith) (by simp [nearOneBand]; norm_num)⟩
  · refine ⟨by simp [nearOneBand], by simp [nearOneBand] at hdHi; linarith,
      (lamRat08_mono hd0.le hdHi).trans (by simp [nearOneBand]; norm_num),
      mu_fac_le_muLin08_of_witness (rlo := 12247 / 1000000) (by norm_num)
        (by simp [nearOneBand]; norm_num) hdLo
        (by simp [nearOneBand] at hdHi; linarith) (by simp [nearOneBand]; norm_num)⟩
  · refine ⟨by simp [nearOneBand], by simp [nearOneBand] at hdHi; linarith,
      (lamRat08_mono hd0.le hdHi).trans (by simp [nearOneBand]; norm_num),
      mu_fac_le_muLin08_of_witness (rlo := 433 / 25000) (by norm_num)
        (by simp [nearOneBand]; norm_num) hdLo
        (by simp [nearOneBand] at hdHi; linarith) (by simp [nearOneBand]; norm_num)⟩
  · refine ⟨by simp [nearOneBand], by simp [nearOneBand] at hdHi; linarith,
      (lamRat08_mono hd0.le hdHi).trans (by simp [nearOneBand]; norm_num),
      mu_fac_le_muLin08_of_witness (rlo := 12247 / 500000) (by norm_num)
        (by simp [nearOneBand]; norm_num) hdLo
        (by simp [nearOneBand] at hdHi; linarith) (by simp [nearOneBand]; norm_num)⟩
  · refine ⟨by simp [nearOneBand], by simp [nearOneBand] at hdHi; linarith,
      (lamRat08_mono hd0.le hdHi).trans (by simp [nearOneBand]; norm_num),
      mu_fac_le_muLin08_of_witness (rlo := 34641 / 1000000) (by norm_num)
        (by simp [nearOneBand]; norm_num) hdLo
        (by simp [nearOneBand] at hdHi; linarith) (by simp [nearOneBand]; norm_num)⟩
  · refine ⟨by simp [nearOneBand], by simp [nearOneBand] at hdHi; linarith,
      (lamRat08_mono hd0.le hdHi).trans (by simp [nearOneBand]; norm_num),
      mu_fac_le_muLin08_of_witness (rlo := 5863 / 125000) (by norm_num)
        (by simp [nearOneBand]; norm_num) hdLo
        (by simp [nearOneBand] at hdHi; linarith) (by simp [nearOneBand]; norm_num)⟩
  · refine ⟨by simp [nearOneBand], by simp [nearOneBand] at hdHi; linarith,
      (lamRat08_mono hd0.le hdHi).trans (by simp [nearOneBand]; norm_num),
      mu_fac_le_muLin08_of_witness (rlo := 1479 / 25000) (by norm_num)
        (by simp [nearOneBand]; norm_num) hdLo
        (by simp [nearOneBand] at hdHi; linarith) (by simp [nearOneBand]; norm_num)⟩
  · simp at hk
  · simp at hk
  · simp at hk

private lemma mu_fac_le_const_of_witness {mu cap d0 s1 s2 d : ℝ}
    (hs10 : 0 ≤ s1) (hs20 : 0 ≤ s2) (hs1 : s1 ^ 2 ≤ d0) (hs2 : s2 ^ 2 ≤ 1 - d0)
    (hd0 : 0 ≤ d0) (hle : d0 ≤ d) (hd : d ≤ 1 / 2) (hmu0 : 0 ≤ mu)
    (hwit : 4 * mu ≤ cap * (1 + s1 + s2) ^ 2) :
    mu * fac_gm d ≤ cap := by
  refine (mul_le_mul_of_nonneg_left (fac_gm_antitone hd0 hle hd) hmu0).trans ?_
  unfold fac_gm
  have h1 : s1 ≤ Real.sqrt d0 := by rw [← Real.sqrt_sq hs10]; exact Real.sqrt_le_sqrt hs1
  have h2 : s2 ≤ Real.sqrt (1 - d0) := by rw [← Real.sqrt_sq hs20]; exact Real.sqrt_le_sqrt hs2
  have hpos1 : 0 < 1 + s1 + s2 := by linarith
  have hpos2 : 0 < Real.sqrt d0 + Real.sqrt (1 - d0) + 1 := by positivity
  rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hpos2)]
  have hsq : (1 + s1 + s2) ^ 2 ≤ (Real.sqrt d0 + Real.sqrt (1 - d0) + 1) ^ 2 := by nlinarith
  have hcap0 : 0 ≤ cap := nonneg_of_mul_nonneg_left (by linarith) (sq_pos_of_pos hpos1)
  nlinarith

theorem band_univ_bounds (k : Fin 12)
    {d : ℝ} (hd0 : 0 < d) (hdLo : ((nearOneBand k).dLo : ℝ) ≤ d) (hdHi : d ≤ ((nearOneBand k).dHi : ℝ)) :
    d ≤ 1 / 50 ∧
    (70 / 100 : ℝ) ≤ ((nearOneBand k).al : ℝ) ∧
    (815 / 1000 : ℝ) ≤ ((nearOneBand k).lam : ℝ) ∧
    ((nearOneBand k).mu : ℝ) * fac_gm d ≤ 80654 / 100000 := by
  have hv := nearOneBand_valid k
  have hd50 : d ≤ 1 / 50 := hdHi.trans hv.2.2.1
  by_cases hk9 : k.val < 9
  · obtain ⟨_, hd200, _, hmu08⟩ := band08_lam_mu_bounds k hk9 hd0 hdLo hdHi
    have hmuLin_le : muLin08 realArith d ≤ 80654 / 100000 := by
      dsimp [muLin08, realArith, Arith.sub]; push_cast; linarith
    refine ⟨hd50, ?_, ?_, hmu08.trans hmuLin_le⟩
    · fin_cases k <;> simp [nearOneBand] <;> norm_num
    · fin_cases k <;> simp [nearOneBand] <;> norm_num
  · have hk_cases : k = 9 ∨ k = 10 ∨ k = 11 := by
      rcases (by omega : k.val = 9 ∨ k.val = 10 ∨ k.val = 11) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hk_cases with rfl | rfl | rfl
    · refine ⟨hd50, by simp [nearOneBand]; norm_num, by simp [nearOneBand]; norm_num, ?_⟩
      exact mu_fac_le_const_of_witness (d0 := 5 / 1000) (s1 := 70710 / 1000000) (s2 := 997496 / 1000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [nearOneBand] at hdLo; push_cast at hdLo; linarith) (by linarith)
        (by simp [nearOneBand]; norm_num) (by simp [nearOneBand]; norm_num)
    · refine ⟨hd50, by simp [nearOneBand]; norm_num, by simp [nearOneBand]; norm_num, ?_⟩
      exact mu_fac_le_const_of_witness (d0 := 9 / 1000) (s1 := 94868 / 1000000) (s2 := 995489 / 1000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [nearOneBand] at hdLo; push_cast at hdLo; linarith) (by linarith)
        (by simp [nearOneBand]; norm_num) (by simp [nearOneBand]; norm_num)
    · refine ⟨hd50, by simp [nearOneBand], by simp [nearOneBand]; norm_num, ?_⟩
      exact mu_fac_le_const_of_witness (d0 := 14 / 1000) (s1 := 118321 / 1000000) (s2 := 992975 / 1000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [nearOneBand] at hdLo; push_cast at hdLo; linarith) (by linarith)
        (by simp [nearOneBand]; norm_num) (by simp [nearOneBand]; norm_num)

theorem band911_c2_bounds (k : Fin 12) (hk : 9 ≤ k.val)
    {d : ℝ} (hdLo : ((nearOneBand k).dLo : ℝ) ≤ d) (hdHi : d ≤ ((nearOneBand k).dHi : ℝ)) :
    (5 / 1000 : ℝ) ≤ d ∧ d ≤ 1 / 50 ∧
    alLo911 realArith d ≤ ((nearOneBand k).al : ℝ) ∧
    ((nearOneBand k).al : ℝ) ≤ alHi911 realArith d ∧
    laLo911 realArith d ≤ ((nearOneBand k).lam : ℝ) := by
  have heq1 : alLo911 realArith d = 692 / 1000 + 210 * (1 / 50 - d) ^ 2 := by
    dsimp [alLo911, realArith, Arith.sub, Arith.ofInt]; push_cast; ring
  have heq2 : alHi911 realArith d = 774 / 1000 - (37 / 10) * d := by
    dsimp [alHi911, realArith, Arith.sub]; push_cast; ring
  have heq3 : laLo911 realArith d = 956 / 1000 + 170 * (d - 5 / 1000) ^ 2 := by
    dsimp [laLo911, realArith, Arith.sub, Arith.ofInt]; push_cast; ring
  rw [heq1, heq2, heq3]
  have hk_cases : k = 9 ∨ k = 10 ∨ k = 11 := by
    rcases (by omega : k.val = 9 ∨ k.val = 10 ∨ k.val = 11) with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases hk_cases with rfl | rfl | rfl
  · simp only [nearOneBand] at hdLo hdHi ⊢; push_cast at hdLo hdHi ⊢
    refine ⟨by linarith, by linarith, by nlinarith, by linarith, by nlinarith⟩
  · simp only [nearOneBand] at hdLo hdHi ⊢; push_cast at hdLo hdHi ⊢
    refine ⟨by linarith, by linarith, by nlinarith, by linarith, by nlinarith⟩
  · simp only [nearOneBand] at hdLo hdHi ⊢; push_cast at hdLo hdHi ⊢
    refine ⟨by linarith, by linarith, by nlinarith, by linarith, by nlinarith⟩

theorem band910_c3_bounds (k : Fin 12) (hk : k = 9 ∨ k = 10)
    {d : ℝ} (hdLo : ((nearOneBand k).dLo : ℝ) ≤ d) (hdHi : d ≤ ((nearOneBand k).dHi : ℝ)) :
    (5 / 1000 : ℝ) ≤ d ∧ d ≤ 14 / 1000 ∧
    alLo910 realArith d ≤ ((nearOneBand k).al : ℝ) ∧
    ((nearOneBand k).al : ℝ) ≤ alHi910 realArith d ∧
    (960 / 1000 : ℝ) ≤ ((nearOneBand k).lam : ℝ) ∧
    ((nearOneBand k).mu : ℝ) * fac_gm d ≤ 80649 / 100000 := by
  have heq1 : alLo910 realArith d = 714 / 1000 + 240 * (14 / 1000 - d) ^ 2 := by
    dsimp [alLo910, realArith, Arith.sub, Arith.ofInt]; push_cast; ring
  have heq2 : alHi910 realArith d = 758 / 1000 - 2 * d := by
    dsimp [alHi910, realArith, Arith.sub, Arith.ofInt]; push_cast; ring
  rw [heq1, heq2]
  rcases hk with rfl | rfl
  · simp only [nearOneBand] at hdLo hdHi ⊢; push_cast at hdLo hdHi ⊢
    refine ⟨by linarith, by linarith, by nlinarith, by linarith, by norm_num, ?_⟩
    exact mu_fac_le_const_of_witness (d0 := 5 / 1000) (s1 := 70710 / 1000000) (s2 := 997496 / 1000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num)
  · simp only [nearOneBand] at hdLo hdHi ⊢; push_cast at hdLo hdHi ⊢
    refine ⟨by linarith, by linarith, by nlinarith, by linarith, by norm_num, ?_⟩
    exact mu_fac_le_const_of_witness (d0 := 9 / 1000) (s1 := 94868 / 1000000) (s2 := 995489 / 1000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num)

theorem mem_dbox_of_bounds (lo0 h0 lo1 h1 lo2 h2 : Nat) (x0 x1 x2 : ℝ)
    (h0l : (lo0 : ℝ) / 2 ^ 64 ≤ x0) (h0u : x0 ≤ ((lo0 : ℝ) + 2 * h0) / 2 ^ 64)
    (h1l : (lo1 : ℝ) / 2 ^ 64 ≤ x1) (h1u : x1 ≤ ((lo1 : ℝ) + 2 * h1) / 2 ^ 64)
    (h2l : (lo2 : ℝ) / 2 ^ 64 ≤ x2) (h2u : x2 ≤ ((lo2 : ℝ) + 2 * h2) / 2 ^ 64) :
    (DBox.mk lo0 h0 lo1 h1 lo2 h2).box.mem ![x0, x1, x2] := by
  intro k
  fin_cases k <;> dsimp [DBox.box] <;> rw [abs_le] <;> constructor <;> linarith

/-- **Master Soundness Theorem (`gmTwoPtBand_of_verifiedBoxes`)**:
combines all 15 kernel-verified root boxes (`Cert0..7`) into `∀ k : Fin 12, GmTwoPtBand (nearOneBand k)`. -/
theorem gmTwoPtBand_of_verifiedBoxes
    (hg0   : VerifiedBox (checkPlainIvTree g0SubVFvIv)  ⟨0, 9223372036854775808, 0, 7493989779944505344, 0, 0⟩)
    (hc1   : VerifiedBox (checkPlainIvTree corner1GmIv) ⟨0, 144115188075855872, 0, 7493989779944505344, 0, 2251799813685248⟩)
    (_hc2  : VerifiedBox (checkPlainIvTree corner2GmIv) ⟨0, 144115188075855872, 0, 7493989779944505344, 0, 2251799813685248⟩)
    (h3q   : VerifiedBox (checkPlainIvTree case3QSdIv)  ⟨0, 5476377146882523136, 0, 18446744073709551616, 0, 288230376151711744⟩)
    (h3tu  : VerifiedBox (checkPlainIvTree case3TauIv)  ⟨0, 5476377146882523136, 0, 288230376151711744, 0, 4611686018427387904⟩)
    (h3tl  : VerifiedBox (checkPlainIvTree case3TauIv)  ⟨0, 288230376151711744, 576460752303423488, 5188146770730811392, 0, 4611686018427387904⟩)
    (h1hi  : VerifiedBox (checkTree evGm1Univ)          ⟨0, 9223372036854775808, 0, 7493989779944505344, 4503599627370496, 182395784908505088⟩)
    (h1lo  : VerifiedBox (checkTree evGm1Univ)          ⟨288230376151711744, 9079256848778919936, 0, 7493989779944505344, 0, 2251799813685248⟩)
    (h2lo  : VerifiedBox (checkTree evGm2_08)           ⟨288230376151711744, 9079256848778919936, 0, 7493989779944505344, 0, 2251799813685248⟩)
    (h2hi  : VerifiedBox (checkTree evGm2_08)           ⟨0, 9223372036854775808, 0, 7493989779944505344, 4503599627370496, 43910096366862336⟩)
    (h2env : VerifiedBox (checkTree3 evGm2_911)         ⟨0, 9223372036854775808, 0, 7493989779944505344, 92042317384384512, 138485688541642752⟩)
    (h3hi  : VerifiedBox (checkTree evGm3_08)           ⟨0, 5476377146882523136, 0, 5476377146882523136, 18014398509481984, 37154696925806592⟩)
    (h3lo  : VerifiedBox (checkTree evGm3_08)           ⟨576460752303423488, 5188146770730811392, 576460752303423488, 5188146770730811392, 0, 9007199254740992⟩)
    (h3env : VerifiedBox (checkTree3 evGm3_910)         ⟨0, 5476377146882523136, 0, 5476377146882523136, 92042317384384512, 83316593106354176⟩)
    (h3b11 : VerifiedBox (checkTree evGm3_11)           ⟨0, 5476377146882523136, 0, 5476377146882523136, 258112553643671552, 55450570411999232⟩) :
    ∀ k : Fin 12, GmTwoPtBand (nearOneBand k) := by
  have gg0   := goodPlain_of_verifiedBox g0SubVFvIv_bridge hg0
  have gc1   := goodPlain_of_verifiedBox corner1GmIv_bridge hc1
  have gc2   := goodPlain_of_verifiedBox corner2GmPolyIv_bridge vbox_corner2_poly
  have g3q   := goodPlain_of_verifiedBox case3QSdIv_bridge h3q
  have g3tu  := goodPlain_of_verifiedBox case3TauIv_bridge h3tu
  have g3tl  := goodPlain_of_verifiedBox case3TauIv_bridge h3tl
  have g1hi  := good_of_verifiedBox param_evGm1Univ h1hi
  have g1lo  := good_of_verifiedBox param_evGm1Univ h1lo
  have g2lo  := good_of_verifiedBox param_evGm2_08 h2lo
  have g2hi  := good_of_verifiedBox param_evGm2_08 h2hi
  have g2env := good3_of_verifiedBox param3_evGm2_911 h2env
  have g3hi  := good_of_verifiedBox param_evGm3_08 h3hi
  have g3lo  := good_of_verifiedBox param_evGm3_08 h3lo
  have g3env := good3_of_verifiedBox param3_evGm3_910 h3env
  have g3b11 := good_of_verifiedBox param_evGm3_11 h3b11
  intro k d p0 p1 hd0 hdLo hdHi hp0 hp01_le hp1
  obtain ⟨hd50, hal_u, hlam_u, hmu_u⟩ := band_univ_bounds k hd0 hdLo hdHi
  have hd_half : d < 1 / 2 := by linarith
  suffices hMain : TwoPtIneqAt ((nearOneBand k).al : ℝ) ((nearOneBand k).lam : ℝ)
      (((nearOneBand k).mu : ℝ) * fac_gm d) d p0 p1 by
    refine ⟨hMain.1, ?_⟩
    rw [s_gm_sq_eq_fac hd0.le (by linarith)]
    calc ((nearOneBand k).mu : ℝ) * ((4 * d * (1 - d)) * fac_gm d) * sh_twoPt_gm p0 p1 ^ 2
        = (((nearOneBand k).mu : ℝ) * fac_gm d) * (4 * d * (1 - d)) * sh_twoPt_gm p0 p1 ^ 2 := by ring
      _ ≤ _ := hMain.2
  rcases hp01_le.eq_or_lt with rfl | hp01
  · exact twoPtIneqAt_refl _ _ _ _ _
  -- Three-case domain split on `0 ≤ p0 < p1 ≤ 1`:
  by_cases hc1_dom : p1 ≤ (13 / 16) ^ 2
  · -- Case 1: `p1 ≤ (13/16)^2`
    have hp1_pos : 0 < p1 := lt_of_le_of_lt hp0 hp01
    set v := Real.sqrt p1
    set u := Real.sqrt (p0 / p1)
    have hv_pos : 0 < v := Real.sqrt_pos.mpr hp1_pos
    have hv_le : v ≤ 13 / 16 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 16)]; exact Real.sqrt_le_sqrt hc1_dom
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hu_lt1 : u < 1 := by
      have : u ^ 2 < 1 := by dsimp [u]; rw [Real.sq_sqrt (div_nonneg hp0 hp1_pos.le), div_lt_one hp1_pos]; exact hp01
      nlinarith
    have hG_le : G_kern p0 ≤ G_kern p1 := by
      have hmem0 :=
        mem_dbox_of_bounds 0 9223372036854775808 0 7493989779944505344 0 0 u v 0 (by norm_num; exact hu0) (by norm_num; linarith)
          (by norm_num; exact hv_pos.le) (by norm_num; exact hv_le)
          (by norm_num) (by norm_num)
      have hg := gg0 ![u, v, 0] hmem0
        (by simp; exact hu0) (by simp; exact hu_lt1)
        (by simp; exact hv_pos.le) (by simp; exact hv_le)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hv2 : v ^ 2 = p1 := Real.sq_sqrt hp1_pos.le
      have hvu2 : (v * u) ^ 2 = p0 := by
        rw [mul_pow, hv2, Real.sq_sqrt (div_nonneg hp0 hp1_pos.le), mul_div_cancel₀ _ hp1_pos.ne']
      rwa [hv2, hvu2] at hg
    have hZE : 0 < (evGm1Univ ℝ realArith u v d).1 ∧ 0 < (evGm1Univ ℝ realArith u v d).2 := by
      by_cases hd_lo : d ≤ 1 / 4096
      · by_cases hu_lo : u ≤ 1 / 64
        · have hm := mem_dbox_of_bounds 0 144115188075855872 0 7493989779944505344 0 2251799813685248 u v d
            (by norm_num; exact hu0) (by norm_num; exact hu_lo)
            (by norm_num; exact hv_pos.le) (by norm_num; exact hv_le)
            (by norm_num; exact hd0.le) (by norm_num; exact hd_lo)
          simpa using gc1 ![u, v, d] hm
            (by simp; exact hu0) (by simp; exact hu_lt1)
            (by simp; exact hv_pos) (by simp; exact hv_le)
            (by simp; exact hd0) (by simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; exact hd_half)
        · have hm := mem_dbox_of_bounds 288230376151711744 9079256848778919936 0 7493989779944505344 0 2251799813685248 u v d
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; exact hv_pos.le) (by norm_num; exact hv_le)
            (by norm_num; exact hd0.le) (by norm_num; exact hd_lo)
          simpa using g1lo ![u, v, d] hm
      · have hm := mem_dbox_of_bounds 0 9223372036854775808 0 7493989779944505344 4503599627370496 182395784908505088 u v d
          (by norm_num; exact hu0) (by norm_num; linarith)
          (by norm_num; exact hv_pos.le) (by norm_num; exact hv_le)
          (by norm_num; linarith) (by norm_num; linarith)
        simpa using g1hi ![u, v, d] hm
    have hev_eq : evGm1Univ ℝ realArith u v d =
        pair1Gm realArith (70 / 100) (815 / 1000) (80654 / 100000) u v d := by
      dsimp [evGm1Univ, realArith]; norm_num
    rw [hev_eq] at hZE
    have hbase := pair1Gm_bridge hd0 hd_half hp0 hp01 hc1_dom hZE.1 hZE.2
    exact twoPtIneqAt_mono_al_of_G_le
      (twoPtIneqAt_mono hbase hd0.le (by linarith) hlam_u hmu_u) hal_u hG_le
  · by_cases hc2_dom : 1 - p0 ≤ (13 / 16) ^ 2
    · -- Case 2: `1 - p0 ≤ (13/16)^2`
      have h1p0_pos : 0 < 1 - p0 := by linarith
      set v := Real.sqrt (1 - p0)
      set u := Real.sqrt ((1 - p1) / (1 - p0))
      have hv_pos : 0 < v := Real.sqrt_pos.mpr h1p0_pos
      have hv_le : v ≤ 13 / 16 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 16)]; exact Real.sqrt_le_sqrt hc2_dom
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      have hu_lt1 : u < 1 := by
        have : u ^ 2 < 1 := by
          dsimp [u]; rw [Real.sq_sqrt (div_nonneg (by linarith) h1p0_pos.le), div_lt_one h1p0_pos]; linarith
        nlinarith
      by_cases hk9 : k.val < 9
      · obtain ⟨hal_eq, hd200, hlam08, hmu08⟩ := band08_lam_mu_bounds k hk9 hd0 hdLo hdHi
        have hZE : 0 < (evGm2_08 ℝ realArith u v d).1 ∧ 0 < (evGm2_08 ℝ realArith u v d).2 := by
          by_cases hd_lo : d ≤ 1 / 4096
          · by_cases hu_lo : u ≤ 1 / 64
            · have hm := mem_dbox_of_bounds 0 144115188075855872 0 7493989779944505344 0 2251799813685248 u v d
                (by norm_num; exact hu0) (by norm_num; exact hu_lo)
                (by norm_num; exact hv_pos.le) (by norm_num; exact hv_le)
                (by norm_num; exact hd0.le) (by norm_num; exact hd_lo)
              simpa using gc2 ![u, v, d] hm
                (by simp; exact hu0) (by simp; exact hu_lt1)
                (by simp; exact hv_pos) (by simp; exact hv_le)
                (by simp; exact hd0) (by simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; exact hd_half)
            · have hm := mem_dbox_of_bounds 288230376151711744 9079256848778919936 0 7493989779944505344 0 2251799813685248 u v d
                (by norm_num; linarith) (by norm_num; linarith)
                (by norm_num; exact hv_pos.le) (by norm_num; exact hv_le)
                (by norm_num; exact hd0.le) (by norm_num; exact hd_lo)
              simpa using g2lo ![u, v, d] hm
          · have hm := mem_dbox_of_bounds 0 9223372036854775808 0 7493989779944505344 4503599627370496 43910096366862336 u v d
              (by norm_num; exact hu0) (by norm_num; linarith)
              (by norm_num; exact hv_pos.le) (by norm_num; exact hv_le)
              (by norm_num; linarith) (by norm_num; linarith)
            simpa using g2hi ![u, v, d] hm
        have hev_eq : evGm2_08 ℝ realArith u v d =
            pair2Gm realArith (808 / 1000) (lamRat08 realArith d) (muLin08 realArith d) u v d := by
          dsimp [evGm2_08, realArith]; norm_num
        rw [hev_eq] at hZE
        rw [hal_eq]
        exact twoPtIneqAt_mono (pair2Gm_bridge hd0 hd_half hp0 hp01 hp1 hc2_dom hZE.1 hZE.2)
          hd0.le (by linarith) hlam08 hmu08
      · obtain ⟨hd_lo9, hd_hi9, hal1, hal2, hlam9⟩ := band911_c2_bounds k (by omega) hdLo hdHi
        have hm := mem_dbox_of_bounds 0 9223372036854775808 0 7493989779944505344 92042317384384512 138485688541642752 u v d
          (by norm_num; exact hu0) (by norm_num; linarith)
          (by norm_num; exact hv_pos.le) (by norm_num; exact hv_le)
          (by norm_num; linarith) (by norm_num; linarith)
        obtain ⟨h1, h2, h3⟩ := g2env ![u, v, d] hm
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons] at h1 h2 h3
        have hev_eq : evGm2_911 ℝ realArith u v d =
            pair2GmEnv realArith (alLo911 realArith d) (alHi911 realArith d)
              (laLo911 realArith d) (80654 / 100000) u v d := by
          dsimp [evGm2_911, realArith]; norm_num
        rw [hev_eq] at h1 h2 h3
        exact twoPtIneqAt_mono
          (pair2GmEnv_bridge hd0 hd_half hp0 hp01 hp1 hc2_dom hal1 hal2 h1 h2 h3)
          hd0.le (by linarith) hlam9 hmu_u
    · -- Case 3: `p0 < 1 - (13/16)^2 < (19/32)^2` and `1 - p1 < 1 - (13/16)^2 < (19/32)^2`
      set l := Real.sqrt p0
      set u := Real.sqrt (1 - p1)
      have hl0 : 0 ≤ l := Real.sqrt_nonneg _
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      have hl_le : l ≤ 19 / 32 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 32)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hu_le : u ≤ 19 / 32 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 32)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hl2 : l ^ 2 = p0 := Real.sq_sqrt hp0
      have hu2 : u ^ 2 = 1 - p1 := Real.sq_sqrt (by linarith)
      set z := 1 - l ^ 2 - u ^ 2
      have hz_pos : 0 < z := by dsimp [z]; linarith [hl2, hu2]
      by_cases hk9 : k.val < 9
      · obtain ⟨hal_eq, hd200, hlam08, hmu08⟩ := band08_lam_mu_bounds k hk9 hd0 hdLo hdHi
        have hYE : 0 < (evGm3_08 ℝ realArith l u d).1 ∧ 0 < (evGm3_08 ℝ realArith l u d).2 := by
          by_cases hd_lo : d ≤ 1 / 1024
          · by_cases hlu_core : 1 / 32 ≤ l ∧ 1 / 32 ≤ u
            · have hm := mem_dbox_of_bounds 576460752303423488 5188146770730811392 576460752303423488 5188146770730811392 0 9007199254740992 l u d
                (by norm_num; exact hlu_core.1) (by norm_num; exact hl_le)
                (by norm_num; exact hlu_core.2) (by norm_num; exact hu_le)
                (by norm_num; exact hd0.le) (by norm_num; exact hd_lo)
              simpa using g3lo ![l, u, d] hm
            · by_cases hq_dom : u ≤ 2 * Real.sqrt (d * z)
              · set sd := Real.sqrt d
                have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hd0
                have hsd_le : sd ≤ 1 / 32 := by
                  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 32)]
                  exact Real.sqrt_le_sqrt (by linarith only [hd_lo])
                have hsdz_eq : sd * Real.sqrt z = Real.sqrt (d * z) :=
                  (Real.sqrt_mul hd0.le z).symm
                have hsdz_pos : 0 < sd * Real.sqrt z := by rw [hsdz_eq]; exact Real.sqrt_pos.mpr (by positivity)
                set q := u / (sd * Real.sqrt z)
                have hq0 : 0 ≤ q := div_nonneg hu0 hsdz_pos.le
                have hq2 : q ≤ 2 := by
                  dsimp [q]; rw [hsdz_eq, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
                  exact hq_dom
                have hm := mem_dbox_of_bounds 0 5476377146882523136 0 18446744073709551616 0 288230376151711744 l q sd
                  (by norm_num; exact hl0) (by norm_num; exact hl_le)
                  (by norm_num; exact hq0) (by norm_num; exact hq2)
                  (by norm_num; exact hsd_pos.le) (by norm_num; exact hsd_le)
                have hres := g3q ![l, q, sd] hm
                  (by simp only [Matrix.cons_val_zero]; exact hl0)
                  (by simp only [Matrix.cons_val_zero]; linarith only [hl_le])
                  (by simp only [Matrix.cons_val_one]; exact hq0)
                  (by simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; exact hsd_pos)
                  (by simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; linarith only [hsd_le])
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                  Matrix.cons_val_two, Matrix.tail_cons] at hres
                have hsd2 : sd ^ 2 = d := Real.sq_sqrt hd0.le
                have hz_rec : (1 - l ^ 2) / (1 + q ^ 2 * sd ^ 2) = z := by
                  rw [hsd2]
                  have hq2d : q ^ 2 * d = u ^ 2 / z := by
                    dsimp only [q]
                    rw [div_pow, hsdz_eq, Real.sq_sqrt (mul_nonneg hd0.le hz_pos.le)]
                    field_simp [hd0.ne', hz_pos.ne']
                  rw [hq2d]; field_simp [hz_pos.ne']; dsimp only [z]; ring
                have hu_rec : q * (sd * Real.sqrt ((1 - l ^ 2) / (1 + q ^ 2 * sd ^ 2))) = u := by
                  rw [hz_rec]; dsimp [q]; exact div_mul_cancel₀ _ hsdz_pos.ne'
                rw [hu_rec, hsd2] at hres
                exact hres
              · push Not at hq_dom
                have hu_pos : 0 < u := lt_of_le_of_lt (by positivity) hq_dom
                set tau := Real.sqrt (d * z) / u
                have htau_pos : 0 < tau := div_pos (Real.sqrt_pos.mpr (by positivity)) hu_pos
                have htau_le : tau ≤ 1 / 2 := by
                  dsimp [tau]; rw [div_le_iff₀ hu_pos]; linarith
                have hd_rec : (tau * u) ^ 2 / z = d := by
                  dsimp [tau]
                  rw [div_mul_cancel₀ _ hu_pos.ne', Real.sq_sqrt (by positivity),
                    mul_div_cancel_right₀ _ hz_pos.ne']
                by_cases hu_strip : u ≤ 1 / 32
                · have hm := mem_dbox_of_bounds 0 5476377146882523136 0 288230376151711744 0 4611686018427387904 l u tau
                    (by norm_num; exact hl0) (by norm_num; exact hl_le)
                    (by norm_num; exact hu_pos.le) (by norm_num; exact hu_strip)
                    (by norm_num; exact htau_pos.le) (by norm_num; exact htau_le)
                  have hres := g3tu ![l, u, tau] hm
                    (by simp only [Matrix.cons_val_zero]; exact hl0)
                    (by simp only [Matrix.cons_val_one]; exact hu_pos)
                    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact hz_pos)
                    (by simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; exact htau_pos)
                    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                      Matrix.cons_val_two, Matrix.tail_cons, show 1 - l ^ 2 - u ^ 2 = z from rfl,
                      hd_rec]; exact hd_lo)
                  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                    Matrix.cons_val_two, Matrix.tail_cons, show 1 - l ^ 2 - u ^ 2 = z from rfl,
                    hd_rec] using hres
                · have hl_strip : l ≤ 1 / 32 := by
                    by_contra hnl; exact hlu_core ⟨by linarith, by linarith⟩
                  have hm := mem_dbox_of_bounds 0 288230376151711744 576460752303423488 5188146770730811392 0 4611686018427387904 l u tau
                    (by norm_num; exact hl0) (by norm_num; exact hl_strip)
                    (by norm_num; linarith) (by norm_num; exact hu_le)
                    (by norm_num; exact htau_pos.le) (by norm_num; exact htau_le)
                  have hres := g3tl ![l, u, tau] hm
                    (by simp only [Matrix.cons_val_zero]; exact hl0)
                    (by simp only [Matrix.cons_val_one]; exact hu_pos)
                    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact hz_pos)
                    (by simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; exact htau_pos)
                    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                      Matrix.cons_val_two, Matrix.tail_cons, show 1 - l ^ 2 - u ^ 2 = z from rfl,
                      hd_rec]; exact hd_lo)
                  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                    Matrix.cons_val_two, Matrix.tail_cons, show 1 - l ^ 2 - u ^ 2 = z from rfl,
                    hd_rec] using hres
          · have hm := mem_dbox_of_bounds 0 5476377146882523136 0 5476377146882523136 18014398509481984 37154696925806592 l u d
              (by norm_num; exact hl0) (by norm_num; exact hl_le)
              (by norm_num; exact hu0) (by norm_num; exact hu_le)
              (by norm_num; linarith) (by norm_num; linarith)
            simpa using g3hi ![l, u, d] hm
        have hev_eq : evGm3_08 ℝ realArith l u d =
            pair3Gm realArith (808 / 1000) (lamRat08 realArith d) (muLin08 realArith d) l u d := by
          dsimp [evGm3_08, realArith]; norm_num
        rw [hev_eq] at hYE
        rw [hal_eq]
        exact twoPtIneqAt_mono (pair3Gm_bridge hd0 hd_half hp0 hp01 hp1 hYE.1 hYE.2)
          hd0.le (by linarith) hlam08 hmu08
      · by_cases hk910 : k = 9 ∨ k = 10
        · obtain ⟨hd_lo9, hd_hi10, hal1, hal2, hlam910, hmu910⟩ := band910_c3_bounds k hk910 hdLo hdHi
          have hm := mem_dbox_of_bounds 0 5476377146882523136 0 5476377146882523136 92042317384384512 83316593106354176 l u d
            (by norm_num; exact hl0) (by norm_num; exact hl_le)
            (by norm_num; exact hu0) (by norm_num; exact hu_le)
            (by norm_num; linarith) (by norm_num; linarith)
          obtain ⟨h1, h2, h3⟩ := g3env ![l, u, d] hm
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons] at h1 h2 h3
          have hev_eq : evGm3_910 ℝ realArith l u d =
              pair3GmEnv realArith (alLo910 realArith d) (alHi910 realArith d)
                (960 / 1000) (80649 / 100000) l u d := by
            dsimp [evGm3_910, realArith]; norm_num
          rw [hev_eq] at h1 h2 h3
          exact twoPtIneqAt_mono
            (pair3GmEnv_bridge hd0 hd_half hp0 hp01 hp1 hal1 hal2 h1 h2 h3)
            hd0.le (by linarith) hlam910 hmu910
        · have hk11 : k = 11 := by
            have h9 : k.val ≠ 9 := fun h => hk910 (Or.inl (Fin.ext h))
            have h10 : k.val ≠ 10 := fun h => hk910 (Or.inr (Fin.ext h))
            exact Fin.ext (by change k.val = 11; omega)
          subst hk11
          have hd_lo11 : (14 / 1000 : ℝ) ≤ d := by
            simp only [nearOneBand] at hdLo; push_cast at hdLo; linarith
          have hm := mem_dbox_of_bounds 0 5476377146882523136 0 5476377146882523136 258112553643671552 55450570411999232 l u d
            (by norm_num; exact hl0) (by norm_num; exact hl_le)
            (by norm_num; exact hu0) (by norm_num; exact hu_le)
            (by norm_num; linarith) (by norm_num; linarith)
          have hYE := g3b11 ![l, u, d] hm
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons] at hYE
          have hev_eq : evGm3_11 ℝ realArith l u d =
              pair3Gm realArith (70 / 100) 1 (80654 / 100000) l u d := by
            dsimp [evGm3_11, realArith, Arith.ofInt]; norm_num
          rw [hev_eq] at hYE
          have hal11 : ((nearOneBand 11).al : ℝ) = 70 / 100 := by simp [nearOneBand]
          have hlam11 : (1 : ℝ) ≤ ((nearOneBand 11).lam : ℝ) := by simp [nearOneBand]
          rw [hal11]
          exact twoPtIneqAt_mono (pair3Gm_bridge hd0 hd_half hp0 hp01 hp1 hYE.1 hYE.2)
            hd0.le (by linarith) hlam11 hmu_u

end TruthMines.TsallisMutualInformation
end
