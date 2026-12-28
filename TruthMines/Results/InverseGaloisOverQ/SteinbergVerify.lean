module

public import TruthMines.Results.InverseGaloisOverQ.AutTau
public import TruthMines.Results.InverseGaloisOverQ.SteinbergPresentation

/-!
# Modular Valuation Tracking of the Steinberg Presentation on `M4896`

This module verifies the 7 Steinberg relations and non-triviality of the central involution
`δ ^ 8 ≠ 1` for the explicit `ℚ`-automorphisms `(autTau, autSigma, autDelta)` of `M4896`:

1. Pure-`ℕ` arithmetic modulo the totally split prime `p₅ = 171713` with CPS spine-forced
   pre-reduction of the 9 defining `𝒪_{K18}` polynomial tables.
2. Inductive valuation-subring tracking `TracksNat Φ pt` in `val171713_M4896.A` across words in
   `{autTau, autSigma, autDelta}`.
3. Endpoint simple-root uniqueness `eq_one_of_tracksNat_pt0` at `pt0Mod = (16407, 28137, 17867, 42829)`
   cascading up the tower `ℚ ⊂ K18 ⊂ E144 ⊂ L2448 ⊂ M4896`.
4. Deduction of `IsGalois ℚ M4896` and
   `Nonempty ((M4896 ≃ₐ[ℚ] M4896) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17))`
   via `SL2F17Generators.mkHom` and `isGalois_and_aut_mulEquiv_sl2f17`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

@[expose] public section

namespace TruthMines.Results.InverseGaloisOverQ

open Polynomial

/-! ## Section 1: Pure-`ℕ` Evaluators Modulo `p₅ = 171713` and CPS Table Pre-Reduction -/

def intModP5 : ℤ → ℕ
  | Int.ofNat n => n % 171713
  | Int.negSucc n => (171713 - ((n + 1) % 171713)) % 171713

lemma natCast_mod_p5 (n : ℕ) : ((n % 171713 : ℕ) : ZMod 171713) = (n : ZMod 171713) := by
  have h : n = 171713 * (n / 171713) + n % 171713 := (Nat.div_add_mod n 171713).symm
  conv_rhs => rw [h]
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

lemma cast_intModP5 (z : ℤ) : ((intModP5 z : ℕ) : ZMod 171713) = (z : ZMod 171713) := by
  cases z with
  | ofNat n =>
    change ((n % 171713 : ℕ) : ZMod 171713) = (n : ZMod 171713)
    exact natCast_mod_p5 n
  | negSucc n =>
    dsimp only [intModP5]
    rw [natCast_mod_p5]
    set r := (n + 1) % 171713
    have hr_le : r ≤ 171713 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
    have hsum : ((171713 - r : ℕ) : ZMod 171713) + (r : ZMod 171713) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hr_le, ZMod.natCast_self]
    have hneg : ((171713 - r : ℕ) : ZMod 171713) = -(r : ZMod 171713) :=
      eq_neg_of_add_eq_zero_left hsum
    rw [hneg, natCast_mod_p5, Int.cast_negSucc]

def modVecP5 (v : List ℤ) : List ℕ := v.map intModP5
def modMatP5 (m : List (List ℤ)) : List (List ℕ) := m.map modVecP5
def mod3DP5 (A : List (List (List ℤ))) : List (List (List ℕ)) := A.map modMatP5

def forceNatS {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn n (k 0) (fun m => k (Nat.succ m))

lemma forceNatS_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNatS n k = k n := by
  cases n <;> rfl

def forceListNatS {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | n :: ns, k => forceNatS n (fun rn => forceListNatS ns (fun rns => k (rn :: rns)))

lemma forceListNatS_eq {α : Type} : ∀ (ns : List ℕ) (k : List ℕ → α),
    forceListNatS ns k = k ns
  | [], _ => rfl
  | n :: ns, k => by
    simp only [forceListNatS, forceNatS_eq, forceListNatS_eq ns]

def modVecS {α : Type} : List ℤ → (List ℕ → α) → α
  | [], k => k []
  | z :: zs, k => forceNatS (intModP5 z) (fun rz => modVecS zs (fun rzs => k (rz :: rzs)))

lemma modVecS_eq {α : Type} : ∀ (v : List ℤ) (k : List ℕ → α),
    modVecS v k = k (modVecP5 v)
  | [], _ => rfl
  | z :: zs, k => by
    simp only [modVecS, modVecP5, List.map_cons, forceNatS_eq, modVecS_eq zs]

def modMatS {α : Type} : List (List ℤ) → (List (List ℕ) → α) → α
  | [], k => k []
  | v :: vs, k => modVecS v (fun rv => modMatS vs (fun rvs => k (rv :: rvs)))

lemma modMatS_eq {α : Type} : ∀ (m : List (List ℤ)) (k : List (List ℕ) → α),
    modMatS m k = k (modMatP5 m)
  | [], _ => rfl
  | v :: vs, k => by
    simp only [modMatS, modMatP5, List.map_cons, modVecS_eq, modMatS_eq vs]

def mod3DS {α : Type} : List (List (List ℤ)) → (List (List (List ℕ)) → α) → α
  | [], k => k []
  | m :: ms, k => modMatS m (fun rm => mod3DS ms (fun rms => k (rm :: rms)))

lemma mod3DS_eq {α : Type} : ∀ (A : List (List (List ℤ))) (k : List (List (List ℕ)) → α),
    mod3DS A k = k (mod3DP5 A)
  | [], _ => rfl
  | m :: ms, k => by
    simp only [mod3DS, mod3DP5, List.map_cons, modMatS_eq, mod3DS_eq ms]

def evPolyMod : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, x => (c + x * evPolyMod cs x) % 171713

def basisMod (pzkM : List (List ℕ)) (a : ℕ) : List ℕ :=
  pzkM.map (fun cs => (115906 * evPolyMod cs a) % 171713)

def evLinMod : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | w :: ws, c :: cs => (c * w + evLinMod ws cs) % 171713

def ev1DWithBasisMod (ws : List ℕ) (bt : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | v :: vs => (evLinMod ws v + bt * ev1DWithBasisMod ws bt vs) % 171713

def ev2DWithBasisMod (ws : List ℕ) (bt b : ℕ) : List (List (List ℕ)) → ℕ
  | [] => 0
  | p :: ps => (ev1DWithBasisMod ws bt p + b * ev2DWithBasisMod ws bt b ps) % 171713

lemma cast_evPolyMod (cs : List ℤ) (a : ℕ) :
    ((evPolyMod (modVecP5 cs) a : ℕ) : ZMod 171713) =
      evalIntPoly (Int.cast : ℤ → ZMod 171713) cs (a : ZMod 171713) := by
  induction cs with
  | nil => simp [modVecP5, evPolyMod, evalIntPoly]
  | cons c cs ih =>
    rw [show modVecP5 (c :: cs) = intModP5 c :: modVecP5 cs from rfl]
    simp only [evPolyMod, evalIntPoly, natCast_mod_p5, Nat.cast_add, Nat.cast_mul,
      cast_intModP5, ih]

lemma cast_basisMod (a : ℕ) :
    (basisMod (modMatP5 pZk18) a).map (Nat.cast : ℕ → ZMod 171713) =
      ok18BasisInRing (115906 : ZMod 171713) (a : ZMod 171713) := by
  unfold basisMod modMatP5 ok18BasisInRing
  simp only [List.map_map]
  apply List.map_congr_left
  intro cs _
  simp only [Function.comp_apply, natCast_mod_p5, Nat.cast_mul, cast_evPolyMod]
  rfl

lemma cast_evLinMod (ws : List ℕ) (cs : List ℤ) :
    ((evLinMod ws (modVecP5 cs) : ℕ) : ZMod 171713) =
      evalLinearInt (Int.cast : ℤ → ZMod 171713) (ws.map (Nat.cast : ℕ → ZMod 171713)) cs := by
  induction ws generalizing cs with
  | nil => simp [evLinMod, evalLinearInt]
  | cons w ws ih =>
    cases cs with
    | nil => simp [modVecP5, evLinMod, evalLinearInt]
    | cons c cs =>
      rw [show modVecP5 (c :: cs) = intModP5 c :: modVecP5 cs from rfl,
        show (w :: ws).map (Nat.cast : ℕ → ZMod 171713) =
          (w : ZMod 171713) :: ws.map (Nat.cast : ℕ → ZMod 171713) from rfl]
      simp only [evLinMod, evalLinearInt, natCast_mod_p5, Nat.cast_add, Nat.cast_mul,
        cast_intModP5, ih]

lemma cast_ev1DWithBasisMod (a bt : ℕ) (p : List (List ℤ)) :
    ((ev1DWithBasisMod (basisMod (modMatP5 pZk18) a) bt (modMatP5 p) : ℕ) : ZMod 171713) =
      eval1DOkInRing (115906 : ZMod 171713) (a : ZMod 171713) (bt : ZMod 171713) p := by
  unfold eval1DOkInRing
  rw [← cast_basisMod a]
  induction p with
  | nil => simp [modMatP5, ev1DWithBasisMod, eval1DOkWithBasis]
  | cons v vs ih =>
    rw [show modMatP5 (v :: vs) = modVecP5 v :: modMatP5 vs from rfl]
    simp only [ev1DWithBasisMod, eval1DOkWithBasis, natCast_mod_p5, Nat.cast_add,
      Nat.cast_mul, cast_evLinMod, ih]

lemma cast_ev2DWithBasisMod (a bt b : ℕ) (A : List (List (List ℤ))) :
    ((ev2DWithBasisMod (basisMod (modMatP5 pZk18) a) bt b (mod3DP5 A) : ℕ) : ZMod 171713) =
      eval2DOkInRing (115906 : ZMod 171713)
        (a : ZMod 171713) (bt : ZMod 171713) (b : ZMod 171713) A := by
  have h1 := cast_ev1DWithBasisMod a bt
  unfold eval1DOkInRing at h1
  unfold eval2DOkInRing
  induction A with
  | nil => simp [mod3DP5, ev2DWithBasisMod, eval2DOkWithBasis]
  | cons p ps ih =>
    rw [show mod3DP5 (p :: ps) = modMatP5 p :: mod3DP5 ps from rfl]
    simp only [ev2DWithBasisMod, eval2DOkWithBasis, natCast_mod_p5, Nat.cast_add,
      Nat.cast_mul, h1, ih]

def powModP5Aux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    let acc' := if exp % 2 == 1 then (acc * base) % 171713 else acc
    powModP5Aux fuel ((base * base) % 171713) (exp / 2) acc'

def invModP5 (x : ℕ) : ℕ :=
  powModP5Aux 18 (x % 171713) 171711 1

def checkedInvP5 (x : ℕ) : Option ℕ :=
  let inv := invModP5 x
  if (x * inv) % 171713 == 1 then some inv else none

lemma checkedInvP5_sound {x inv : ℕ} (h : checkedInvP5 x = some inv) :
    (x : ZMod 171713) * (inv : ZMod 171713) = 1 := by
  unfold checkedInvP5 at h
  cases h1 : ((x * invModP5 x) % 171713 == 1)
  · simp [h1] at h
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hm : (x * invModP5 x) % 171713 = 1 := beq_iff_eq.mp h1
    have hc := natCast_mod_p5 (x * invModP5 x)
    rw [hm, Nat.cast_one, Nat.cast_mul] at hc
    exact hc.symm

/-! ## Section 2: Valuation-Subring Tracking `TracksNat` Across Words in `{τ, σ, δ}` -/

abbrev ModTuple : Type := ℕ × ℕ × ℕ × ℕ

def pt0Mod : ModTuple := (16407, 28137, 17867, 42829)

structure TablesMod where
  pzk : List (List ℕ)
  dh : List (List ℕ)
  gam : List (List ℕ)
  sbeta1 : List (List ℕ)
  tdel : List (List ℕ)
  sbeta2 : List (List (List ℕ))
  tmu : List (List (List ℕ))
  taub : List (List (List ℕ))
  dl : List (List (List ℕ))

def tablesModCanon : TablesMod where
  pzk := modMatP5 pZk18
  dh := modMatP5 dhOk18
  gam := modMatP5 aGamOk18
  sbeta1 := modMatP5 aSbetaOk18
  tdel := modMatP5 aTdelOk18
  sbeta2 := mod3DP5 cSbetaOk18
  tmu := mod3DP5 cTmuOk18
  taub := mod3DP5 cTaubOk18
  dl := mod3DP5 dlOk18

def withTablesModS {α : Type} (k : TablesMod → α) : α :=
  modMatS pZk18 fun pzk =>
  modMatS dhOk18 fun dh =>
  modMatS aGamOk18 fun gam =>
  modMatS aSbetaOk18 fun sbeta1 =>
  modMatS aTdelOk18 fun tdel =>
  mod3DS cSbetaOk18 fun sbeta2 =>
  mod3DS cTmuOk18 fun tmu =>
  mod3DS cTaubOk18 fun taub =>
  mod3DS dlOk18 fun dl =>
  k { pzk, dh, gam, sbeta1, tdel, sbeta2, tmu, taub, dl }

lemma withTablesModS_eq {α : Type} (k : TablesMod → α) :
    withTablesModS k = k tablesModCanon := by
  simp only [withTablesModS, modMatS_eq, mod3DS_eq, tablesModCanon]

inductive GenStep : Type
  | tau
  | sig
  | del

noncomputable def evalGen : GenStep → (M4896 ≃ₐ[ℚ] M4896)
  | .tau => autTau
  | .sig => autSigma
  | .del => autDelta

noncomputable def evalWordAux : (M4896 ≃ₐ[ℚ] M4896) → List GenStep → (M4896 ≃ₐ[ℚ] M4896)
  | acc, [] => acc
  | acc, g :: gs => evalWordAux (acc * evalGen g) gs

noncomputable def evalWord (w : List GenStep) : M4896 ≃ₐ[ℚ] M4896 :=
  evalWordAux 1 w

lemma evalWordAux_mul : ∀ (w : List GenStep) (a b : M4896 ≃ₐ[ℚ] M4896),
    evalWordAux (a * b) w = a * evalWordAux b w
  | [], _, _ => rfl
  | g :: gs, a, b => by
    simp only [evalWordAux, mul_assoc, evalWordAux_mul gs a (b * evalGen g)]

lemma evalWordAux_eq_mul (w : List GenStep) (acc : M4896 ≃ₐ[ℚ] M4896) :
    evalWordAux acc w = acc * evalWord w := by
  unfold evalWord
  simpa using evalWordAux_mul w acc 1

lemma evalWord_append (w₁ w₂ : List GenStep) :
    evalWord (w₁ ++ w₂) = evalWord w₁ * evalWord w₂ := by
  induction w₁ with
  | nil => simp [evalWord, evalWordAux]
  | cons g gs ih =>
    unfold evalWord
    simp only [List.cons_append, evalWordAux]
    rw [evalWordAux_eq_mul (gs ++ w₂), evalWordAux_eq_mul gs, ih]
    change 1 * evalGen g * (evalWord gs * evalWord w₂) =
      1 * evalGen g * evalWord gs * evalWord w₂
    group

lemma evalWord_singleton (g : GenStep) : evalWord [g] = evalGen g := by
  simp [evalWord, evalWordAux]

lemma evalWord_replicate (n : ℕ) (g : GenStep) :
    evalWord (List.replicate n g) = (evalGen g) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ← List.singleton_append, evalWord_append,
      evalWord_singleton, ih]
    exact (_root_.pow_succ' (evalGen g) n).symm

def stepGenMod (T : TablesMod) (g : GenStep) (pt : ModTuple) : Option ModTuple :=
  let ra := pt.1
  let rbt := pt.2.1
  let rb := pt.2.2.1
  let ry := pt.2.2.2
  forceListNatS (basisMod T.pzk ra) fun ws =>
  match g with
  | .tau =>
    let tbNum := ev2DWithBasisMod ws rbt rb T.taub
    let dlDen := ev2DWithBasisMod ws rbt rb T.dl
    match checkedInvP5 dlDen with
    | none => none
    | some invDl =>
      let tb := (tbNum * invDl) % 171713
      some (ra, rbt, tb, ry)
  | .del =>
    let dbNum := ev1DWithBasisMod ws rbt T.sbeta1
    let dhDen := ev1DWithBasisMod ws rbt T.dh
    let tdNum := ev1DWithBasisMod ws rbt T.tdel
    let gamDen := ev1DWithBasisMod ws rbt T.gam
    match checkedInvP5 dhDen, checkedInvP5 gamDen with
    | some invDh, some invGam =>
      let dbt := (dbNum * invDh) % 171713
      let mult := (tdNum * invGam) % 171713
      let dy := (mult * ry) % 171713
      some (ra, dbt, rb, dy)
    | _, _ => none
  | .sig =>
    let sbNum := ev2DWithBasisMod ws rbt rb T.sbeta2
    let tmNum := ev2DWithBasisMod ws rbt rb T.tmu
    let dlDen := ev2DWithBasisMod ws rbt rb T.dl
    let gamNum := ev1DWithBasisMod ws rbt T.gam
    let dhDen := ev1DWithBasisMod ws rbt T.dh
    match checkedInvP5 dlDen, checkedInvP5 dhDen with
    | some invDl, some invDh =>
      let sbt := (sbNum * invDl) % 171713
      let tmu := (tmNum * invDl) % 171713
      let gam := (gamNum * invDh) % 171713
      match checkedInvP5 gam with
      | none => none
      | some invGam =>
        let mult := (tmu * invGam) % 171713
        let sy := (mult * ry) % 171713
        some (rb, sbt, ra, sy)
    | _, _ => none

def forceTupleS {α : Type} (pt : ModTuple) (k : ModTuple → α) : α :=
  forceNatS pt.1 fun a =>
  forceNatS pt.2.1 fun bt =>
  forceNatS pt.2.2.1 fun b =>
  forceNatS pt.2.2.2 fun y =>
  k (a, bt, b, y)

lemma forceTupleS_eq {α : Type} (pt : ModTuple) (k : ModTuple → α) :
    forceTupleS pt k = k pt := by
  rcases pt with ⟨a, bt, b, y⟩
  simp only [forceTupleS, forceNatS_eq]

def runWordMod (T : TablesMod) : ModTuple → List GenStep → Option ModTuple
  | pt, [] => some pt
  | pt, g :: gs =>
    match stepGenMod T g pt with
    | none => none
    | some pt' => forceTupleS pt' (fun pt'' => runWordMod T pt'' gs)

/-- `TracksNat Φ pt` asserts that `(Φ a18M, Φ betaM, Φ bM, Φ yM)` lie in `val171713_M4896.A`
with residue tuple `pt` modulo `171713`. -/
def TracksNat (Φ : M4896 ≃ₐ[ℚ] M4896) (pt : ModTuple) : Prop :=
  ∃ (aV btV bV yV : val171713_M4896.A),
    (aV : M4896) = Φ a18M ∧ val171713_M4896.φ aV = (pt.1 : ZMod 171713) ∧
    (btV : M4896) = Φ betaM ∧ val171713_M4896.φ btV = (pt.2.1 : ZMod 171713) ∧
    (bV : M4896) = Φ bM ∧ val171713_M4896.φ bV = (pt.2.2.1 : ZMod 171713) ∧
    (yV : M4896) = Φ yM ∧ val171713_M4896.φ yV = (pt.2.2.2 : ZMod 171713)

noncomputable def a0ValM : val171713_M4896.A :=
  liftL2448ToM4896_val171713 (liftE144ToL2448_val171713 a18_val171713_E144)

noncomputable def bt0ValM : val171713_M4896.A :=
  liftL2448ToM4896_val171713 (liftE144ToL2448_val171713 beta_val171713)

noncomputable def b0ValM : val171713_M4896.A :=
  liftL2448ToM4896_val171713 b_val171713

lemma coe_a0ValM : (a0ValM : M4896) = a18M := by
  unfold a0ValM a18M
  rw [coe_liftL2448ToM4896_val171713, coe_liftE144ToL2448_val171713, coe_a18_val171713_E144,
    ← IsScalarTower.algebraMap_apply E144 L2448 M4896,
    ← IsScalarTower.algebraMap_apply K18 E144 M4896]

lemma φ_a0ValM : val171713_M4896.φ a0ValM = (16407 : ZMod 171713) := by
  unfold a0ValM
  rw [φ_liftL2448ToM4896_val171713, φ_liftE144ToL2448_val171713, φ_a18_val171713_E144]

lemma coe_bt0ValM : (bt0ValM : M4896) = betaM := by
  unfold bt0ValM betaM
  rw [coe_liftL2448ToM4896_val171713, coe_liftE144ToL2448_val171713, coe_beta_val171713,
    ← IsScalarTower.algebraMap_apply E144 L2448 M4896]

lemma φ_bt0ValM : val171713_M4896.φ bt0ValM = (28137 : ZMod 171713) := by
  unfold bt0ValM
  rw [φ_liftL2448ToM4896_val171713, φ_liftE144ToL2448_val171713, φ_beta_val171713]

lemma coe_b0ValM : (b0ValM : M4896) = bM := by
  unfold b0ValM bM
  rw [coe_liftL2448ToM4896_val171713, coe_b_val171713]

lemma φ_b0ValM : val171713_M4896.φ b0ValM = (17867 : ZMod 171713) := by
  unfold b0ValM
  rw [φ_liftL2448ToM4896_val171713, φ_b_val171713]

lemma tracksNat_one : TracksNat 1 pt0Mod := by
  refine ⟨a0ValM, bt0ValM, b0ValM, y_val171713, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using coe_a0ValM
  · simpa [pt0Mod] using φ_a0ValM
  · simpa using coe_bt0ValM
  · simpa [pt0Mod] using φ_bt0ValM
  · simpa using coe_b0ValM
  · simpa [pt0Mod] using φ_b0ValM
  · simpa using coe_y_val171713
  · simpa [pt0Mod] using φ_y_val171713

lemma dZk18_ne_zero_valM4896 : val171713_M4896.φ (dZk18 : val171713_M4896.A) ≠ 0 := by
  rw [map_intCast]
  decide

noncomputable def invDM_val171713 : val171713_M4896.A :=
  val171713_M4896.invOfMapNeZero (dZk18 : val171713_M4896.A) dZk18_ne_zero_valM4896

lemma coe_invDM_val171713 : (invDM_val171713 : M4896) = (dZk18 : M4896)⁻¹ := by
  unfold invDM_val171713
  rw [val171713_M4896.coe_invOfMapNeZero]
  simp

lemma φ_invDM_val171713 : val171713_M4896.φ invDM_val171713 = (115906 : ZMod 171713) := by
  unfold invDM_val171713
  rw [val171713_M4896.φ_invOfMapNeZero, map_intCast]
  exact inv_eq_of_mul_eq_one_right hinv171713

lemma aut_evalE144_in_M4896 (Φ : M4896 ≃ₐ[ℚ] M4896) (p : List (List ℤ)) :
    Φ (algebraMap E144 M4896 (evalE144 p)) =
      eval1DOkInRing (dZk18 : M4896)⁻¹ (Φ a18M) (Φ betaM) p := by
  let ΨE : E144 →ₐ[ℚ] M4896 :=
    ratAlgHomOfRingHom (Φ.toRingHom.comp (algebraMap E144 M4896))
  have h := algHom_evalE144 ΨE p
  have ha : ΨE (algebraMap K18 E144 a18) = Φ a18M := by
    change Φ (algebraMap E144 M4896 (algebraMap K18 E144 a18)) = Φ a18M
    rw [← IsScalarTower.algebraMap_apply K18 E144 M4896]
    rfl
  have hbt : ΨE betaE = Φ betaM := rfl
  rw [ha, hbt] at h
  exact h

lemma aut_evalL2448_in_M4896 (Φ : M4896 ≃ₐ[ℚ] M4896) (A : List (List (List ℤ))) :
    Φ (algebraMap L2448 M4896 (evalL2448 A)) =
      eval2DOkInRing (dZk18 : M4896)⁻¹ (Φ a18M) (Φ betaM) (Φ bM) A := by
  let ΨL : L2448 →ₐ[ℚ] M4896 :=
    ratAlgHomOfRingHom (Φ.toRingHom.comp (algebraMap L2448 M4896))
  have h := algHom_evalL2448 ΨL A
  have ha : ΨL aL = Φ a18M := by
    change Φ (algebraMap L2448 M4896 (algebraMap K18 L2448 a18)) = Φ a18M
    rw [← IsScalarTower.algebraMap_apply K18 L2448 M4896]
    rfl
  have hbt : ΨL betaL = Φ betaM := by
    change Φ (algebraMap L2448 M4896 (algebraMap E144 L2448 betaE)) = Φ betaM
    rw [← IsScalarTower.algebraMap_apply E144 L2448 M4896]
    rfl
  have hb : ΨL bL = Φ bM := rfl
  rw [ha, hbt, hb] at h
  exact h

lemma eval1DVal_spec {Φ : M4896 ≃ₐ[ℚ] M4896}
    {aV btV : val171713_M4896.A} {ra rbt : ℕ}
    (ha_coe : (aV : M4896) = Φ a18M) (ha_φ : val171713_M4896.φ aV = (ra : ZMod 171713))
    (hbt_coe : (btV : M4896) = Φ betaM) (hbt_φ : val171713_M4896.φ btV = (rbt : ZMod 171713))
    (p : List (List ℤ)) :
    let vVal : val171713_M4896.A := eval1DOkInRing invDM_val171713 aV btV p
    (vVal : M4896) = Φ (algebraMap E144 M4896 (evalE144 p)) ∧
    val171713_M4896.φ vVal =
      ((ev1DWithBasisMod (basisMod (modMatP5 pZk18) ra) rbt (modMatP5 p) : ℕ) : ZMod 171713) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · change val171713_M4896.A.subtype (eval1DOkInRing invDM_val171713 aV btV p) = _
    rw [map_eval1DOkInRing, aut_evalE144_in_M4896]
    have h1 : val171713_M4896.A.subtype invDM_val171713 = (dZk18 : M4896)⁻¹ := coe_invDM_val171713
    have h2 : val171713_M4896.A.subtype aV = Φ a18M := ha_coe
    have h3 : val171713_M4896.A.subtype btV = Φ betaM := hbt_coe
    rw [h1, h2, h3]
  · rw [map_eval1DOkInRing, φ_invDM_val171713, ha_φ, hbt_φ, ← cast_ev1DWithBasisMod]

lemma eval2DVal_spec {Φ : M4896 ≃ₐ[ℚ] M4896}
    {aV btV bV : val171713_M4896.A} {ra rbt rb : ℕ}
    (ha_coe : (aV : M4896) = Φ a18M) (ha_φ : val171713_M4896.φ aV = (ra : ZMod 171713))
    (hbt_coe : (btV : M4896) = Φ betaM) (hbt_φ : val171713_M4896.φ btV = (rbt : ZMod 171713))
    (hb_coe : (bV : M4896) = Φ bM) (hb_φ : val171713_M4896.φ bV = (rb : ZMod 171713))
    (A : List (List (List ℤ))) :
    let vVal : val171713_M4896.A := eval2DOkInRing invDM_val171713 aV btV bV A
    (vVal : M4896) = Φ (algebraMap L2448 M4896 (evalL2448 A)) ∧
    val171713_M4896.φ vVal =
      ((ev2DWithBasisMod (basisMod (modMatP5 pZk18) ra) rbt rb (mod3DP5 A) : ℕ) : ZMod 171713) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · change val171713_M4896.A.subtype (eval2DOkInRing invDM_val171713 aV btV bV A) = _
    rw [map_eval2DOkInRing, aut_evalL2448_in_M4896]
    have h1 : val171713_M4896.A.subtype invDM_val171713 = (dZk18 : M4896)⁻¹ := coe_invDM_val171713
    have h2 : val171713_M4896.A.subtype aV = Φ a18M := ha_coe
    have h3 : val171713_M4896.A.subtype btV = Φ betaM := hbt_coe
    have h4 : val171713_M4896.A.subtype bV = Φ bM := hb_coe
    rw [h1, h2, h3, h4]
  · rw [map_eval2DOkInRing, φ_invDM_val171713, ha_φ, hbt_φ, hb_φ, ← cast_ev2DWithBasisMod]

lemma divVal_of_checkedInvP5
    {numVal denVal : val171713_M4896.A} {nNat dNat invNat : ℕ}
    (hnum : val171713_M4896.φ numVal = (nNat : ZMod 171713))
    (hden : val171713_M4896.φ denVal = (dNat : ZMod 171713))
    (hinv : checkedInvP5 dNat = some invNat) :
    ∃ qVal : val171713_M4896.A,
      (qVal : M4896) = (numVal : M4896) * (denVal : M4896)⁻¹ ∧
      val171713_M4896.φ qVal = (((nNat * invNat) % 171713 : ℕ) : ZMod 171713) := by
  have hmul1 : (dNat : ZMod 171713) * (invNat : ZMod 171713) = 1 :=
    checkedInvP5_sound hinv
  have hd_ne : val171713_M4896.φ denVal ≠ 0 := by
    rw [hden]; exact left_ne_zero_of_mul_eq_one hmul1
  refine ⟨numVal * val171713_M4896.invOfMapNeZero denVal hd_ne, ?_, ?_⟩
  · rw [Subring.coe_mul, val171713_M4896.coe_invOfMapNeZero]
  · rw [map_mul, val171713_M4896.φ_invOfMapNeZero, hnum, hden,
      inv_eq_of_mul_eq_one_right hmul1, natCast_mod_p5, Nat.cast_mul]

lemma tracksNat_stepGenMod {Φ : M4896 ≃ₐ[ℚ] M4896} {pt pt' : ModTuple} (g : GenStep)
    (hΦ : TracksNat Φ pt)
    (hstep : stepGenMod tablesModCanon g pt = some pt') :
    TracksNat (Φ * evalGen g) pt' := by
  rcases pt with ⟨ra, rbt, rb, ry⟩
  rcases hΦ with ⟨aV, btV, bV, yV, ha_coe, ha_φ, hbt_coe, hbt_φ, hb_coe, hb_φ, hy_coe, hy_φ⟩
  dsimp only at ha_φ hbt_φ hb_φ hy_φ
  unfold stepGenMod at hstep
  rw [forceListNatS_eq] at hstep
  dsimp only [tablesModCanon] at hstep
  cases g with
  | tau =>
    dsimp only at hstep
    cases hinv : checkedInvP5
        (ev2DWithBasisMod (basisMod (modMatP5 pZk18) ra) rbt rb (mod3DP5 dlOk18)) with
    | none => simp [hinv] at hstep
    | some invDl =>
      simp only [hinv, Option.some.injEq] at hstep
      subst hstep
      obtain ⟨hnum_coe, hnum_φ⟩ :=
        eval2DVal_spec ha_coe ha_φ hbt_coe hbt_φ hb_coe hb_φ cTaubOk18
      obtain ⟨hden_coe, hden_φ⟩ :=
        eval2DVal_spec ha_coe ha_φ hbt_coe hbt_φ hb_coe hb_φ dlOk18
      obtain ⟨bV', hbV'_coe, hbV'_φ⟩ := divVal_of_checkedInvP5 hnum_φ hden_φ hinv
      refine ⟨aV, btV, bV', yV, ?_, ha_φ, ?_, hbt_φ, ?_, hbV'_φ, ?_, hy_φ⟩
      · change (aV : M4896) = Φ (autTau a18M)
        rw [autTau_a18M, ha_coe]
      · change (btV : M4896) = Φ (autTau betaM)
        rw [autTau_betaM, hbt_coe]
      · change (bV' : M4896) = Φ (autTau bM)
        rw [autTau_bM]
        unfold tauBL
        rw [map_mul, map_inv₀, map_mul, map_inv₀, hbV'_coe, hnum_coe, hden_coe]
      · change (yV : M4896) = Φ (autTau yM)
        rw [autTau_yM, hy_coe]
  | del =>
    dsimp only at hstep
    cases hinvDh : checkedInvP5
        (ev1DWithBasisMod (basisMod (modMatP5 pZk18) ra) rbt (modMatP5 dhOk18)) with
    | none => simp [hinvDh] at hstep
    | some invDh =>
      cases hinvGam : checkedInvP5
          (ev1DWithBasisMod (basisMod (modMatP5 pZk18) ra) rbt (modMatP5 aGamOk18)) with
      | none => simp [hinvDh, hinvGam] at hstep
      | some invGam =>
        simp only [hinvDh, hinvGam, Option.some.injEq] at hstep
        subst hstep
        obtain ⟨hdb_coe, hdb_φ⟩ := eval1DVal_spec ha_coe ha_φ hbt_coe hbt_φ aSbetaOk18
        obtain ⟨hdh_coe, hdh_φ⟩ := eval1DVal_spec ha_coe ha_φ hbt_coe hbt_φ dhOk18
        obtain ⟨htd_coe, htd_φ⟩ := eval1DVal_spec ha_coe ha_φ hbt_coe hbt_φ aTdelOk18
        obtain ⟨hgm_coe, hgm_φ⟩ := eval1DVal_spec ha_coe ha_φ hbt_coe hbt_φ aGamOk18
        obtain ⟨btV', hbtV'_coe, hbtV'_φ⟩ := divVal_of_checkedInvP5 hdb_φ hdh_φ hinvDh
        obtain ⟨multV, hmultV_coe, hmultV_φ⟩ := divVal_of_checkedInvP5 htd_φ hgm_φ hinvGam
        refine ⟨aV, btV', bV, multV * yV, ?_, ha_φ, ?_, hbtV'_φ, ?_, hb_φ, ?_, ?_⟩
        · change (aV : M4896) = Φ (autDelta a18M)
          rw [autDelta_a18M, ha_coe]
        · change (btV' : M4896) = Φ (autDelta betaM)
          rw [autDelta_betaM]
          unfold deltaBetaE deltaBetaNumE
          rw [← evalE144_dhOk18, map_mul, map_inv₀, map_mul, map_inv₀,
            hbtV'_coe, hdb_coe, hdh_coe]
        · change (bV : M4896) = Φ (autDelta bM)
          rw [autDelta_bM, hb_coe]
        · change ((multV * yV : val171713_M4896.A) : M4896) = Φ (autDelta yM)
          rw [Subring.coe_mul, autDelta_yM]
          unfold deltaMultE tdelNumE
          have hgn : gammaNumE = evalE144 aGamOk18 := rfl
          rw [hgn, map_mul, map_mul, map_inv₀, map_mul, map_inv₀,
            hmultV_coe, htd_coe, hgm_coe, hy_coe]
        · dsimp only
          conv_rhs => rw [natCast_mod_p5, Nat.cast_mul]
          rw [map_mul, hmultV_φ, hy_φ]
  | sig =>
    dsimp only at hstep
    cases hinvDl : checkedInvP5
        (ev2DWithBasisMod (basisMod (modMatP5 pZk18) ra) rbt rb (mod3DP5 dlOk18)) with
    | none => simp [hinvDl] at hstep
    | some invDl =>
      cases hinvDh : checkedInvP5
          (ev1DWithBasisMod (basisMod (modMatP5 pZk18) ra) rbt (modMatP5 dhOk18)) with
      | none => simp [hinvDl, hinvDh] at hstep
      | some invDh =>
        rw [hinvDl, hinvDh] at hstep
        dsimp only at hstep
        set gamNat :=
          (ev1DWithBasisMod (basisMod (modMatP5 pZk18) ra) rbt (modMatP5 aGamOk18) * invDh) % 171713
        cases hinvGam : checkedInvP5 gamNat with
        | none => simp [hinvGam] at hstep
        | some invGam =>
          simp only [hinvGam, Option.some.injEq] at hstep
          subst hstep
          obtain ⟨hsb_coe, hsb_φ⟩ :=
            eval2DVal_spec ha_coe ha_φ hbt_coe hbt_φ hb_coe hb_φ cSbetaOk18
          obtain ⟨htm_coe, htm_φ⟩ :=
            eval2DVal_spec ha_coe ha_φ hbt_coe hbt_φ hb_coe hb_φ cTmuOk18
          obtain ⟨hdl_coe, hdl_φ⟩ :=
            eval2DVal_spec ha_coe ha_φ hbt_coe hbt_φ hb_coe hb_φ dlOk18
          obtain ⟨hgm_coe, hgm_φ⟩ := eval1DVal_spec ha_coe ha_φ hbt_coe hbt_φ aGamOk18
          obtain ⟨hdh_coe, hdh_φ⟩ := eval1DVal_spec ha_coe ha_φ hbt_coe hbt_φ dhOk18
          obtain ⟨btV', hbtV'_coe, hbtV'_φ⟩ := divVal_of_checkedInvP5 hsb_φ hdl_φ hinvDl
          obtain ⟨tmuV, htmuV_coe, htmuV_φ⟩ := divVal_of_checkedInvP5 htm_φ hdl_φ hinvDl
          obtain ⟨gamV, hgamV_coe, hgamV_φ⟩ := divVal_of_checkedInvP5 hgm_φ hdh_φ hinvDh
          obtain ⟨multV, hmultV_coe, hmultV_φ⟩ := divVal_of_checkedInvP5 htmuV_φ hgamV_φ hinvGam
          refine ⟨bV, btV', aV, multV * yV, ?_, hb_φ, ?_, hbtV'_φ, ?_, ha_φ, ?_, ?_⟩
          · change (bV : M4896) = Φ (autSigma a18M)
            rw [autSigma_a18M, hb_coe]
          · change (btV' : M4896) = Φ (autSigma betaM)
            rw [autSigma_betaM]
            unfold sigBetaL
            rw [map_mul, map_inv₀, map_mul, map_inv₀, hbtV'_coe, hsb_coe, hdl_coe]
          · change (aV : M4896) = Φ (autSigma bM)
            rw [autSigma_bM, ha_coe]
          · change ((multV * yV : val171713_M4896.A) : M4896) = Φ (autSigma yM)
            rw [Subring.coe_mul, autSigma_yM]
            unfold sigmaMultL tmuL
            have hγ : algebraMap L2448 M4896 gammaL =
                algebraMap E144 M4896 (evalE144 aGamOk18) *
                  (algebraMap E144 M4896 (evalE144 dhOk18))⁻¹ := by
              have h1 : algebraMap L2448 M4896 gammaL = algebraMap E144 M4896 gammaE :=
                (IsScalarTower.algebraMap_apply E144 L2448 M4896 gammaE).symm
              rw [h1]
              unfold gammaE
              have hgn : gammaNumE = evalE144 aGamOk18 := rfl
              rw [hgn, ← evalE144_dhOk18, map_mul, map_inv₀]
            rw [map_mul, map_mul, map_inv₀, hγ, map_mul, map_inv₀,
              map_mul, map_inv₀, map_mul, map_inv₀, map_mul, map_inv₀,
              hmultV_coe, htmuV_coe, hgamV_coe, htm_coe, hdl_coe, hgm_coe, hdh_coe, hy_coe]
          · dsimp only
            conv_rhs => rw [natCast_mod_p5, Nat.cast_mul]
            rw [map_mul, hmultV_φ, hy_φ]

lemma tracksNat_runWordAux :
    ∀ (w : List GenStep) (Φ : M4896 ≃ₐ[ℚ] M4896) (pt pt' : ModTuple),
      TracksNat Φ pt →
      runWordMod tablesModCanon pt w = some pt' →
      TracksNat (evalWordAux Φ w) pt'
  | [], Φ, pt, pt', hΦ, hrun => by
    simp only [runWordMod, Option.some.injEq] at hrun
    subst hrun
    exact hΦ
  | g :: gs, Φ, pt, pt', hΦ, hrun => by
    unfold runWordMod at hrun
    cases hstep : stepGenMod tablesModCanon g pt with
    | none => simp [hstep] at hrun
    | some mid =>
      simp only [hstep, forceTupleS_eq] at hrun
      exact tracksNat_runWordAux gs (Φ * evalGen g) mid pt'
        (tracksNat_stepGenMod g hΦ hstep) hrun

lemma tracksNat_evalWord {w : List GenStep} {pt : ModTuple}
    (hrun : runWordMod tablesModCanon pt0Mod w = some pt) :
    TracksNat (evalWord w) pt :=
  tracksNat_runWordAux w 1 pt0Mod pt tracksNat_one hrun

/-! ## Section 3: Endpoint Simple-Root Uniqueness `eq_one_of_tracksNat_pt0` -/

def listDerivEval {R : Type*} [CommSemiring R] : List R → R → R
  | [], _ => 0
  | _ :: cs, x => listEval cs x + x * listDerivEval cs x

lemma derivative_toPoly_eval {R : Type*} [CommSemiring R] :
    ∀ (cs : List R) (x : R), (toPoly cs).derivative.eval x = listDerivEval cs x
  | [], _ => by simp [toPoly, listDerivEval]
  | c :: cs, x => by
    simp only [toPoly, listDerivEval, Polynomial.derivative_add, Polynomial.derivative_C,
      Polynomial.derivative_mul, Polynomial.derivative_X, zero_add, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, eval_toPoly,
      derivative_toPoly_eval cs x]

noncomputable def f18ValM : val171713_M4896.A[X] :=
  toPoly ((f18IntTail.map (Int.cast : ℤ → val171713_M4896.A)) ++ [1])

lemma f18ValM_monic : f18ValM.Monic :=
  toPoly_append_one_monic _

lemma f18ValM_map_subtype :
    f18ValM.map val171713_M4896.A.subtype = f18.map (algebraMap ℚ M4896) := by
  unfold f18ValM
  change _ = (toPoly ((f18IntTail.map (Int.cast : ℤ → ℚ)) ++ [1])).map (algebraMap ℚ M4896)
  rw [map_toPoly, map_toPoly, List.map_append, List.map_append, List.map_map, List.map_map]
  have h1 : (⇑val171713_M4896.A.subtype ∘ (Int.cast : ℤ → val171713_M4896.A)) =
      (Int.cast : ℤ → M4896) := by
    funext n; exact map_intCast val171713_M4896.A.subtype n
  have h2 : (⇑(algebraMap ℚ M4896) ∘ (Int.cast : ℤ → ℚ)) = (Int.cast : ℤ → M4896) := by
    funext n; exact map_intCast (algebraMap ℚ M4896) n
  rw [h1, h2]
  simp only [List.map_cons, List.map_nil, map_one]

lemma f18ValM_map_φ :
    f18ValM.map val171713_M4896.φ =
      toPoly ((f18IntTail.map (Int.cast : ℤ → ZMod 171713)) ++ [1]) := by
  unfold f18ValM
  rw [map_toPoly, List.map_append, List.map_map]
  have h1 : (⇑val171713_M4896.φ ∘ (Int.cast : ℤ → val171713_M4896.A)) =
      (Int.cast : ℤ → ZMod 171713) := by
    funext n; exact map_intCast val171713_M4896.φ n
  rw [h1]
  simp only [List.map_cons, List.map_nil, map_one]

lemma eval_f18_a18M : (f18.map (algebraMap ℚ M4896)).eval a18M = 0 := by
  rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
  exact aeval_a18M_f18

lemma eval_f18_bM : (f18.map (algebraMap ℚ M4896)).eval bM = 0 := by
  have hmul := congrArg (fun P : K18[X] => (P.map (algebraMap K18 M4896)).eval bM)
    X_sub_C_a18_mul_g17
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hmul
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ K18 M4896] at hmul
  rw [← hmul, eval_g17_bM, mul_zero]

lemma eval_f18_aut (Φ : M4896 ≃ₐ[ℚ] M4896) {x : M4896}
    (hx : (f18.map (algebraMap ℚ M4896)).eval x = 0) :
    (f18.map (algebraMap ℚ M4896)).eval (Φ x) = 0 := by
  have hmap : (f18.map (algebraMap ℚ M4896)).map Φ.toRingHom =
      f18.map (algebraMap ℚ M4896) := by
    rw [Polynomial.map_map]
    congr 1
    ext q
    exact ringHom_map_algebraMap_rat Φ.toRingHom q
  have hev := UniformizerValuation.eval_map_apply Φ.toRingHom (f18.map (algebraMap ℚ M4896)) x
  change ((f18.map (algebraMap ℚ M4896)).map Φ.toRingHom).eval (Φ x) = Φ _ at hev
  rw [hmap, hx, map_zero] at hev
  exact hev

lemma f18ValM_eval_eq_zero {v : val171713_M4896.A}
    (hv : (f18.map (algebraMap ℚ M4896)).eval (v : M4896) = 0) :
    f18ValM.eval v = 0 := by
  apply Subtype.ext
  change val171713_M4896.A.subtype (f18ValM.eval v) = 0
  rw [← UniformizerValuation.eval_map_apply, f18ValM_map_subtype]
  exact hv

lemma f18ValM_deriv_16407_ne :
    (f18ValM.derivative.map val171713_M4896.φ).eval (16407 : ZMod 171713) ≠ 0 := by
  rw [← Polynomial.derivative_map, f18ValM_map_φ, derivative_toPoly_eval]
  decide

lemma f18ValM_deriv_17867_ne :
    (f18ValM.derivative.map val171713_M4896.φ).eval (17867 : ZMod 171713) ≠ 0 := by
  rw [← Polynomial.derivative_map, f18ValM_map_φ, derivative_toPoly_eval]
  decide

noncomputable def liftK18ToM4896_val171713 : val171713_K18.A →+* val171713_M4896.A :=
  liftL2448ToM4896_val171713.comp (liftE144ToL2448_val171713.comp liftK18ToE144_val171713)

lemma coe_liftK18ToM4896_val171713 (x : val171713_K18.A) :
    ((liftK18ToM4896_val171713 x : val171713_M4896.A) : M4896) =
      algebraMap K18 M4896 (x : K18) := by
  unfold liftK18ToM4896_val171713
  simp only [RingHom.comp_apply]
  rw [coe_liftL2448ToM4896_val171713, coe_liftE144ToL2448_val171713,
    coe_liftK18ToE144_val171713,
    ← IsScalarTower.algebraMap_apply E144 L2448 M4896,
    ← IsScalarTower.algebraMap_apply K18 E144 M4896]

lemma φ_liftK18ToM4896_val171713 (x : val171713_K18.A) :
    val171713_M4896.φ (liftK18ToM4896_val171713 x) = val171713_K18.φ x := by
  unfold liftK18ToM4896_val171713
  simp only [RingHom.comp_apply]
  rw [φ_liftL2448ToM4896_val171713, φ_liftE144ToL2448_val171713, φ_liftK18ToE144_val171713]

noncomputable def h8ValM : val171713_M4896.A[X] :=
  h8Val171713.map liftK18ToM4896_val171713

lemma h8ValM_monic : h8ValM.Monic :=
  h8Val171713_monic.map liftK18ToM4896_val171713

lemma h8ValM_map_subtype :
    h8ValM.map val171713_M4896.A.subtype = h8.map (algebraMap K18 M4896) := by
  unfold h8ValM
  rw [Polynomial.map_map]
  have hcomp : val171713_M4896.A.subtype.comp liftK18ToM4896_val171713 =
      (algebraMap K18 M4896).comp val171713_K18.A.subtype := by
    ext x; exact coe_liftK18ToM4896_val171713 x
  rw [hcomp, ← Polynomial.map_map, h8Val171713_map]

lemma h8ValM_eval_eq_zero {v : val171713_M4896.A}
    (hv : (h8.map (algebraMap K18 M4896)).eval (v : M4896) = 0) :
    h8ValM.eval v = 0 := by
  apply Subtype.ext
  change val171713_M4896.A.subtype (h8ValM.eval v) = 0
  rw [← UniformizerValuation.eval_map_apply, h8ValM_map_subtype]
  exact hv

lemma h8ValM_deriv_28137_ne :
    (h8ValM.derivative.map val171713_M4896.φ).eval (28137 : ZMod 171713) ≠ 0 := by
  have hval := h8_deriv_mod171713_val
  rw [← UniformizerValuation.eval_map_apply, Polynomial.map_map, φ_beta_val171713] at hval
  have hcomp1 : val171713_E144.φ.comp liftK18ToE144_val171713 = val171713_K18.φ := by
    ext x; exact φ_liftK18ToE144_val171713 x
  rw [hcomp1] at hval
  unfold h8ValM
  rw [← Polynomial.derivative_map, Polynomial.map_map]
  have hcomp2 : val171713_M4896.φ.comp liftK18ToM4896_val171713 = val171713_K18.φ := by
    ext x; exact φ_liftK18ToM4896_val171713 x
  rw [hcomp2, Polynomial.derivative_map, hval]
  decide

/-- Any `ℚ`-automorphism of `M4896` fixing `(a18M, betaM, bM, yM)` modulo `171713` inside
`val171713_M4896.A` is the identity automorphism `1`. -/
theorem eq_one_of_tracksNat_pt0 {Φ : M4896 ≃ₐ[ℚ] M4896}
    (hΦ : TracksNat Φ pt0Mod) : Φ = 1 := by
  rcases hΦ with ⟨aV, btV, bV, yV, ha_coe, ha_φ, hbt_coe, hbt_φ, hb_coe, hb_φ, hy_coe, hy_φ⟩
  dsimp only [pt0Mod] at ha_φ hbt_φ hb_φ hy_φ
  have haV_eq : aV = a0ValM :=
    val171713_M4896.eq_of_eval_eq_zero_of_φ_eq f18ValM_monic
      (f18ValM_eval_eq_zero (ha_coe.symm ▸ eval_f18_aut Φ eval_f18_a18M))
      (f18ValM_eval_eq_zero (coe_a0ValM.symm ▸ eval_f18_a18M))
      (ha_φ.trans φ_a0ValM.symm)
      (ha_φ ▸ f18ValM_deriv_16407_ne)
  have ha : Φ a18M = a18M := ha_coe.symm.trans (by rw [haV_eq, coe_a0ValM])
  have hbV_eq : bV = b0ValM :=
    val171713_M4896.eq_of_eval_eq_zero_of_φ_eq f18ValM_monic
      (f18ValM_eval_eq_zero (hb_coe.symm ▸ eval_f18_aut Φ eval_f18_bM))
      (f18ValM_eval_eq_zero (coe_b0ValM.symm ▸ eval_f18_bM))
      (hb_φ.trans φ_b0ValM.symm)
      (hb_φ ▸ f18ValM_deriv_17867_ne)
  have hb : Φ bM = bM := hb_coe.symm.trans (by rw [hbV_eq, coe_b0ValM])
  have hK18 : Φ.toRingHom.comp (algebraMap K18 M4896) = algebraMap K18 M4896 := by
    apply ringHom_adjoinRoot_eq_of_eq f18
    · intro q
      simp only [RingHom.comp_apply]
      have h1 : algebraMap K18 M4896 (AdjoinRoot.of f18 q) = algebraMap ℚ M4896 q :=
        (IsScalarTower.algebraMap_apply ℚ K18 M4896 q).symm
      rw [h1]
      exact ringHom_map_algebraMap_rat Φ.toRingHom q
    · exact ha
  have hev_h8_Φ : (h8.map (algebraMap K18 M4896)).eval (Φ betaM) = 0 := by
    have hmap : (h8.map (algebraMap K18 M4896)).map Φ.toRingHom =
        h8.map (algebraMap K18 M4896) := by
      rw [Polynomial.map_map, hK18]
    have hev := UniformizerValuation.eval_map_apply Φ.toRingHom
      (h8.map (algebraMap K18 M4896)) betaM
    change ((h8.map (algebraMap K18 M4896)).map Φ.toRingHom).eval (Φ betaM) = Φ _ at hev
    rw [hmap, eval_h8_betaM, map_zero] at hev
    exact hev
  have hbtV_eq : btV = bt0ValM :=
    val171713_M4896.eq_of_eval_eq_zero_of_φ_eq h8ValM_monic
      (h8ValM_eval_eq_zero (hbt_coe.symm ▸ hev_h8_Φ))
      (h8ValM_eval_eq_zero (coe_bt0ValM.symm ▸ eval_h8_betaM))
      (hbt_φ.trans φ_bt0ValM.symm)
      (hbt_φ ▸ h8ValM_deriv_28137_ne)
  have hbt : Φ betaM = betaM := hbt_coe.symm.trans (by rw [hbtV_eq, coe_bt0ValM])
  have hE144 : Φ.toRingHom.comp (algebraMap E144 M4896) = algebraMap E144 M4896 := by
    apply ringHom_adjoinRoot_eq_of_eq h8
    · intro x
      have hx := RingHom.congr_fun hK18 x
      simp only [RingHom.comp_apply] at hx ⊢
      have h1 : algebraMap E144 M4896 (AdjoinRoot.of h8 x) = algebraMap K18 M4896 x :=
        (IsScalarTower.algebraMap_apply K18 E144 M4896 x).symm
      rw [h1]; exact hx
    · exact hbt
  have hy_sq : (yV : M4896) ^ 2 = (y_val171713 : M4896) ^ 2 := by
    rw [hy_coe, coe_y_val171713]
    calc (Φ yM) ^ 2 = Φ (yM ^ 2) := (map_pow Φ yM 2).symm
      _ = Φ (algebraMap E144 M4896 gammaE) := by rw [yM_sq]
      _ = algebraMap E144 M4896 gammaE := RingHom.congr_fun hE144 gammaE
      _ = yM ^ 2 := yM_sq.symm
  have hyV_eq : yV = y_val171713 :=
    val171713_M4896.eq_of_sq_eq_of_φ_eq (by decide : 171713 ≠ 2) hy_sq
      (hy_φ.trans φ_y_val171713.symm)
      (by rw [hy_φ]; decide)
  have hy : Φ yM = yM := hy_coe.symm.trans (by rw [hyV_eq, coe_y_val171713])
  exact autM4896_eq_of_generators ha hbt hb hy

/-! ## Section 4: The 7 Steinberg Relations, `δ ^ 8 ≠ 1`, and Main `SL₂(𝔽₁₇)` Theorems -/

def checkWordPt0 (T : TablesMod) (w : List GenStep) : Bool :=
  match runWordMod T pt0Mod w with
  | some pt =>
    (pt.1 == 16407) && (pt.2.1 == 28137) && (pt.2.2.1 == 17867) && (pt.2.2.2 == 42829)
  | none => false

lemma evalWord_eq_one_of_checkWordPt0 {w : List GenStep}
    (h : checkWordPt0 tablesModCanon w = true) : evalWord w = 1 := by
  unfold checkWordPt0 at h
  cases hrun : runWordMod tablesModCanon pt0Mod w with
  | none => simp [hrun] at h
  | some pt =>
    rcases pt with ⟨a, bt, b, y⟩
    simp only [hrun, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    exact eq_one_of_tracksNat_pt0 (tracksNat_evalWord hrun)

def wTau17 : List GenStep := List.replicate 17 .tau
def wDel16 : List GenStep := List.replicate 16 .del
def wSig2Del8 : List GenStep := List.replicate 2 .sig ++ List.replicate 8 .del
def wSigConjDel : List GenStep := [.sig, .del] ++ List.replicate 3 .sig ++ [.del]
def wDelConjTau : List GenStep := [.del, .tau] ++ List.replicate 15 .del ++ List.replicate 8 .tau
def wSteinberg1 : List GenStep := [.sig, .tau, .sig, .tau] ++ List.replicate 3 .sig ++ [.tau]
def wSteinberg3 : List GenStep :=
  [.sig] ++ List.replicate 3 .tau ++ [.sig] ++ List.replicate 6 .tau ++
    List.replicate 15 .del ++ List.replicate 3 .sig ++ List.replicate 6 .tau
def wDel8 : List GenStep := List.replicate 8 .del

def checkNegYAtDel8 (T : TablesMod) : Bool :=
  match runWordMod T pt0Mod wDel8 with
  | some pt => pt.2.2.2 == 128884
  | none => false

def checkAllSteinbergMod : Bool :=
  withTablesModS fun T =>
    checkWordPt0 T wTau17 &&
    checkWordPt0 T wDel16 &&
    checkWordPt0 T wSig2Del8 &&
    checkWordPt0 T wSigConjDel &&
    checkWordPt0 T wDelConjTau &&
    checkWordPt0 T wSteinberg1 &&
    checkWordPt0 T wSteinberg3 &&
    checkNegYAtDel8 T

lemma cert_allSteinbergMod : checkAllSteinbergMod = true := by
  decide +kernel

private lemma allSteinberg_split :
    checkWordPt0 tablesModCanon wTau17 = true ∧
    checkWordPt0 tablesModCanon wDel16 = true ∧
    checkWordPt0 tablesModCanon wSig2Del8 = true ∧
    checkWordPt0 tablesModCanon wSigConjDel = true ∧
    checkWordPt0 tablesModCanon wDelConjTau = true ∧
    checkWordPt0 tablesModCanon wSteinberg1 = true ∧
    checkWordPt0 tablesModCanon wSteinberg3 = true ∧
    checkNegYAtDel8 tablesModCanon = true := by
  have h := cert_allSteinbergMod
  unfold checkAllSteinbergMod at h
  rw [withTablesModS_eq] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem autTau_pow_17 : autTau ^ 17 = 1 := by
  have h := evalWord_eq_one_of_checkWordPt0 allSteinberg_split.1
  unfold wTau17 at h
  rw [evalWord_replicate] at h
  exact h

theorem autDelta_pow_16 : autDelta ^ 16 = 1 := by
  have h := evalWord_eq_one_of_checkWordPt0 allSteinberg_split.2.1
  unfold wDel16 at h
  rw [evalWord_replicate] at h
  exact h

theorem autSigma_sq_eq_autDelta_pow_8 : autSigma ^ 2 = autDelta ^ 8 := by
  have h := evalWord_eq_one_of_checkWordPt0 allSteinberg_split.2.2.1
  unfold wSig2Del8 at h
  rw [evalWord_append, evalWord_replicate, evalWord_replicate] at h
  change autSigma ^ 2 * autDelta ^ 8 = 1 at h
  calc autSigma ^ 2 = autSigma ^ 2 * 1 := (mul_one _).symm
    _ = autSigma ^ 2 * autDelta ^ 16 := by rw [autDelta_pow_16]
    _ = (autSigma ^ 2 * autDelta ^ 8) * autDelta ^ 8 := by
          rw [mul_assoc, ← pow_add]
    _ = autDelta ^ 8 := by rw [h, one_mul]

lemma autSigma_pow_4 : autSigma ^ 4 = 1 := by
  calc autSigma ^ 4 = (autSigma ^ 2) ^ 2 := by group
    _ = (autDelta ^ 8) ^ 2 := by rw [autSigma_sq_eq_autDelta_pow_8]
    _ = autDelta ^ 16 := by group
    _ = 1 := autDelta_pow_16

lemma autSigma_pow_3_eq_inv : autSigma ^ 3 = autSigma⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  calc autSigma * autSigma ^ 3 = autSigma ^ 4 := by group
    _ = 1 := autSigma_pow_4

lemma autDelta_pow_15_eq_inv : autDelta ^ 15 = autDelta⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  calc autDelta * autDelta ^ 15 = autDelta ^ 16 := by group
    _ = 1 := autDelta_pow_16

theorem autSigma_conj_autDelta : autSigma * autDelta * autSigma⁻¹ = autDelta⁻¹ := by
  have h := evalWord_eq_one_of_checkWordPt0 allSteinberg_split.2.2.2.1
  unfold wSigConjDel at h
  have hw : evalWord ([.sig, .del] ++ List.replicate 3 .sig ++ [.del]) =
      (autSigma * autDelta * autSigma ^ 3) * autDelta := by
    rw [evalWord_append, evalWord_append, evalWord_replicate, evalWord_singleton]
    have hsd : evalWord [.sig, .del] = autSigma * autDelta := by
      rw [show ([.sig, .del] : List GenStep) = [.sig] ++ [.del] from rfl,
        evalWord_append, evalWord_singleton, evalWord_singleton]; rfl
    rw [hsd]; rfl
  rw [hw, autSigma_pow_3_eq_inv] at h
  exact eq_inv_of_mul_eq_one_left h

theorem autDelta_conj_autTau : autDelta * autTau * autDelta⁻¹ = autTau ^ 9 := by
  have h := evalWord_eq_one_of_checkWordPt0 allSteinberg_split.2.2.2.2.1
  unfold wDelConjTau at h
  have hw : evalWord ([.del, .tau] ++ List.replicate 15 .del ++ List.replicate 8 .tau) =
      (autDelta * autTau * autDelta ^ 15) * autTau ^ 8 := by
    rw [evalWord_append, evalWord_append, evalWord_replicate, evalWord_replicate]
    have hdt : evalWord [.del, .tau] = autDelta * autTau := by
      rw [show ([.del, .tau] : List GenStep) = [.del] ++ [.tau] from rfl,
        evalWord_append, evalWord_singleton, evalWord_singleton]; rfl
    rw [hdt]; rfl
  rw [hw, autDelta_pow_15_eq_inv] at h
  have h17 : autTau ^ 17 = autTau ^ 8 * autTau ^ 9 := by group
  calc autDelta * autTau * autDelta⁻¹
      = (autDelta * autTau * autDelta⁻¹) * 1 := (mul_one _).symm
    _ = (autDelta * autTau * autDelta⁻¹) * autTau ^ 17 := by rw [autTau_pow_17]
    _ = ((autDelta * autTau * autDelta⁻¹) * autTau ^ 8) * autTau ^ 9 := by
          rw [h17, ← mul_assoc]
    _ = autTau ^ 9 := by rw [h, one_mul]

theorem autSteinberg_one : autSigma * autTau * autSigma = autTau ^ 16 * autSigma * autTau ^ 16 := by
  have h := evalWord_eq_one_of_checkWordPt0 allSteinberg_split.2.2.2.2.2.1
  unfold wSteinberg1 at h
  have hw : evalWord ([.sig, .tau, .sig, .tau] ++ List.replicate 3 .sig ++ [.tau]) =
      (autSigma * autTau * autSigma) * autTau * autSigma ^ 3 * autTau := by
    rw [evalWord_append, evalWord_append, evalWord_replicate, evalWord_singleton]
    have h4 : evalWord [.sig, .tau, .sig, .tau] = (autSigma * autTau * autSigma) * autTau := by
      rw [show ([.sig, .tau, .sig, .tau] : List GenStep) = ([.sig] ++ [.tau]) ++ [.sig] ++ [.tau] from rfl]
      simp only [evalWord_append, evalWord_singleton]
      rfl
    rw [h4]; rfl
  rw [hw] at h
  have ht17 : autTau * autTau ^ 16 = 1 := by
    calc autTau * autTau ^ 16 = autTau ^ 17 := by group
      _ = 1 := autTau_pow_17
  have hs4 : autSigma ^ 3 * autSigma = 1 := by
    calc autSigma ^ 3 * autSigma = autSigma ^ 4 := by group
      _ = 1 := autSigma_pow_4
  calc autSigma * autTau * autSigma
      = (autSigma * autTau * autSigma) * (autTau * autTau ^ 16) := by rw [ht17, mul_one]
    _ = ((autSigma * autTau * autSigma) * autTau) * (autSigma ^ 3 * autSigma) * autTau ^ 16 := by
          rw [hs4]; group
    _ = (((autSigma * autTau * autSigma) * autTau * autSigma ^ 3) * (autTau * autTau ^ 16)) *
          autSigma * autTau ^ 16 := by rw [ht17]; group
    _ = ((autSigma * autTau * autSigma) * autTau * autSigma ^ 3 * autTau) *
          (autTau ^ 16 * autSigma * autTau ^ 16) := by group
    _ = autTau ^ 16 * autSigma * autTau ^ 16 := by rw [h, one_mul]

theorem autSteinberg_three :
    autSigma * autTau ^ 3 * autSigma = autTau ^ 11 * autSigma * autDelta * autTau ^ 11 := by
  have h := evalWord_eq_one_of_checkWordPt0 allSteinberg_split.2.2.2.2.2.2.1
  unfold wSteinberg3 at h
  have hw : evalWord ([.sig] ++ List.replicate 3 .tau ++ [.sig] ++ List.replicate 6 .tau ++
      List.replicate 15 .del ++ List.replicate 3 .sig ++ List.replicate 6 .tau) =
      (autSigma * autTau ^ 3 * autSigma) * autTau ^ 6 * autDelta ^ 15 * autSigma ^ 3 * autTau ^ 6 := by
    simp only [evalWord_append, evalWord_replicate, evalWord_singleton]
    rfl
  rw [hw] at h
  have ht6_11 : autTau ^ 6 * autTau ^ 11 = 1 := by
    rw [← pow_add]; exact autTau_pow_17
  have hd15_1 : autDelta ^ 15 * autDelta = 1 := by
    calc autDelta ^ 15 * autDelta = autDelta ^ 16 := by group
      _ = 1 := autDelta_pow_16
  have hs3_1 : autSigma ^ 3 * autSigma = 1 := by
    calc autSigma ^ 3 * autSigma = autSigma ^ 4 := by group
      _ = 1 := autSigma_pow_4
  calc autSigma * autTau ^ 3 * autSigma
      = (autSigma * autTau ^ 3 * autSigma) * (autTau ^ 6 * autTau ^ 11) := by
          rw [ht6_11, mul_one]
    _ = ((autSigma * autTau ^ 3 * autSigma) * autTau ^ 6) *
          (autDelta ^ 15 * (autSigma ^ 3 * autSigma) * autDelta) * autTau ^ 11 := by
          rw [hs3_1, mul_one, hd15_1, mul_one]; group
    _ = (((autSigma * autTau ^ 3 * autSigma) * autTau ^ 6 * autDelta ^ 15 * autSigma ^ 3) *
          (autTau ^ 6 * autTau ^ 11)) * autSigma * autDelta * autTau ^ 11 := by
          rw [ht6_11]; group
    _ = ((autSigma * autTau ^ 3 * autSigma) * autTau ^ 6 * autDelta ^ 15 * autSigma ^ 3 *
          autTau ^ 6) * (autTau ^ 11 * autSigma * autDelta * autTau ^ 11) := by group
    _ = autTau ^ 11 * autSigma * autDelta * autTau ^ 11 := by rw [h, one_mul]

theorem autDelta_pow_8_ne_one : autDelta ^ 8 ≠ 1 := by
  have hneg := allSteinberg_split.2.2.2.2.2.2.2
  unfold checkNegYAtDel8 at hneg
  cases hrun : runWordMod tablesModCanon pt0Mod wDel8 with
  | none => simp [hrun] at hneg
  | some pt =>
    simp only [hrun, beq_iff_eq] at hneg
    have htr := tracksNat_evalWord hrun
    unfold wDel8 at htr
    rw [evalWord_replicate] at htr
    change TracksNat (autDelta ^ 8) pt at htr
    rcases htr with ⟨_, _, _, yV, _, _, _, _, _, _, hy_coe, hy_φ⟩
    rw [hneg] at hy_φ
    intro h1
    rw [h1] at hy_coe
    change (yV : M4896) = yM at hy_coe
    have hy_eq : yV = y_val171713 := Subtype.ext (hy_coe.trans coe_y_val171713.symm)
    rw [hy_eq, φ_y_val171713] at hy_φ
    revert hy_φ
    decide

/-- Packaged Steinberg generators `(autTau, autSigma, autDelta)` inside `M4896 ≃ₐ[ℚ] M4896`. -/
noncomputable def sl2f17GenM4896 : SL2F17Generators (M4896 ≃ₐ[ℚ] M4896) where
  τ := autTau
  σ := autSigma
  δ := autDelta
  τ_pow := autTau_pow_17
  δ_pow := autDelta_pow_16
  σ_sq := autSigma_sq_eq_autDelta_pow_8
  σ_conj_δ := autSigma_conj_autDelta
  δ_conj_τ := autDelta_conj_autTau
  steinberg_one := autSteinberg_one
  steinberg_three := autSteinberg_three

/-- Group homomorphism `SL₂(𝔽₁₇) →* (M4896 ≃ₐ[ℚ] M4896)` induced by `sl2f17GenM4896`. -/
noncomputable def sl2f17ToAutM4896 : SL2F17 →* (M4896 ≃ₐ[ℚ] M4896) :=
  sl2f17GenM4896.mkHom

lemma sl2f17ToAutM4896_neg_one_ne_one : sl2f17ToAutM4896 (-1 : SL2F17) ≠ 1 := by
  unfold sl2f17ToAutM4896
  rw [sl2f17GenM4896.mkHom_neg_one]
  exact autDelta_pow_8_ne_one

/-- `M4896` is Galois over `ℚ`. -/
theorem m4896_isGalois : IsGalois ℚ M4896 :=
  (isGalois_and_aut_mulEquiv_sl2f17 M4896
    (le_of_eq finrank_rat_M4896) sl2f17ToAutM4896 sl2f17ToAutM4896_neg_one_ne_one).1

/-- The Galois group `Gal(M4896 / ℚ)` is isomorphic to `SL₂(𝔽₁₇)`. -/
theorem m4896_galoisGroup_mulEquiv_sl2f17 :
    Nonempty ((M4896 ≃ₐ[ℚ] M4896) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17)) :=
  (isGalois_and_aut_mulEquiv_sl2f17 M4896
    (le_of_eq finrank_rat_M4896) sl2f17ToAutM4896 sl2f17ToAutM4896_neg_one_ne_one).2

end TruthMines.Results.InverseGaloisOverQ
