module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.AngularStages
public import Mathlib.Data.List.Zip
public import Mathlib.Data.List.OfFn
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The padded reflected-cut exhaustion of every joint right-half-plane point, with a quantitative stage cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex LatticeOrderedAddCommGroup
open scoped Topology BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

private def angularHeight (a : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => a
  | 0, _ + 1 => 0
  | N + 1, j + 1 => (angularHeight a N (j + 1) + angularHeight a N j) / 2

private def angularProfile (a : ℝ) (N s : ℕ) : List ℝ :=
  List.ofFn fun i : Fin s => angularHeight a N (i.val + 1)

private def angleMidpoint (l r : List ℝ) : List ℝ :=
  List.zipWith (fun x y => (x+y)/2) l r

private def reflectedAngles (x : List ℝ) : List ℝ :=
  (x.map (fun y => -y)).reverse

private def joinCut (x : List ℝ) (θ : ℝ) (y : List ℝ) : List ℝ :=
  reflectedAngles x ++ [θ] ++ y

@[simp] private theorem angleProfile_length (a : ℝ) (N s : ℕ) :
    (angularProfile a N s).length = s := by simp [angularProfile]

@[simp] private theorem angleProfile_nil (a : ℝ) (N : ℕ) :
    angularProfile a N 0 = [] := by simp [angularProfile]

private theorem profile_zero_stage (a : ℝ) (s : ℕ) :
    angularProfile a 0 s = List.replicate s 0 := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [angularProfile,angularHeight]

private theorem step_profile (a : ℝ) (N s : ℕ) :
    angleMidpoint (a :: angularProfile a N s) (angularProfile a N (s+1)) =
      angularProfile a (N+1) (s+1) := by
  apply List.ext_getElem
  · simp [angleMidpoint]
  · intro i hi hj
    simp only [angleMidpoint,List.getElem_zipWith]
    cases i with
    | zero => simp [angularProfile,angularHeight,add_comm]
    | succ i => simp [angularProfile,angularHeight,add_comm]

private theorem angleMidpoint_append (a b c d : List ℝ) (h : a.length = b.length) :
    angleMidpoint (a++c) (b++d) = angleMidpoint a b ++ angleMidpoint c d :=
  List.zipWith_append h

private theorem angleMidpoint_comm (l r : List ℝ) : angleMidpoint l r = angleMidpoint r l :=
  List.zipWith_comm_of_comm (fun x y : ℝ => by ring)

private theorem angleMidpoint_refl (l : List ℝ) : angleMidpoint l l = l := by
  rw [angleMidpoint,List.zipWith_self]
  have h : (fun a : ℝ => (a+a)/2) = id := by funext a; change (a+a)/2=a; ring
  rw [h,List.map_id]

@[simp] private theorem reflected_length (l : List ℝ) : (reflectedAngles l).length = l.length := by
  simp [reflectedAngles]

private theorem reflected_append (x y : List ℝ) :
    reflectedAngles (x++y) = reflectedAngles y ++ reflectedAngles x := by
  simp [reflectedAngles]

private theorem reflected_cons (a : ℝ) (x : List ℝ) :
    reflectedAngles (a::x) = reflectedAngles x ++ [-a] := by
  simp [reflectedAngles]

private theorem reflected_zeros (n : ℕ) :
    reflectedAngles (List.replicate n (0:ℝ)) = List.replicate n 0 := by
  simp [reflectedAngles]

private theorem angleMidpoint_reflected (l r : List ℝ) (h : l.length = r.length) :
    angleMidpoint (reflectedAngles l) (reflectedAngles r) =
      reflectedAngles (angleMidpoint l r) := by
  unfold angleMidpoint reflectedAngles
  rw [← List.reverse_zipWith (by simpa only [List.length_map] using h),List.zipWith_map,List.map_zipWith]
  have h' : (fun x y : ℝ => (-x + -y)/2) = (fun x y => -((x+y)/2)) := by
    funext x y
    ring
  rw [h']

/-- The exact two cuts generating the next symmetric physical angle
profile use the old unpadded short block and the old long block
with the full central stretch of zero angles. This is also valid
for empty short blocks and for no initial zero padding. -/
private theorem padded_cut_midpoint (a : ℝ) (N s t : ℕ) :
    angleMidpoint
      (joinCut (List.replicate (2*t+1) 0 ++ angularProfile a N (s+1)) a (angularProfile a N s))
      (joinCut (angularProfile a N s) (-a) (List.replicate (2*t+1) 0 ++ angularProfile a N (s+1))) =
    joinCut (List.replicate t 0 ++ angularProfile a (N+1) (s+1)) 0
      (List.replicate t 0 ++ angularProfile a (N+1) (s+1)) := by
  let F := angularProfile a N (s+1)
  let L := angularProfile a N s
  let P := angularProfile a (N+1) (s+1)
  let Z := List.replicate (2*t+1) (0:ℝ)
  let Z' := List.replicate t (0:ℝ)
  have hlen : F.length = (a::L).length := by simp [F,L]
  have hstep : angleMidpoint (a::L) F = P := step_profile a N s
  have hstep' : angleMidpoint F (a::L) = P := (angleMidpoint_comm _ _).trans hstep
  have hd : joinCut (Z++F) a L = reflectedAngles F ++ (Z ++ (a::L)) := by
    simp [joinCut,reflected_append,Z,reflected_zeros,List.append_assoc]
  have he : joinCut L (-a) (Z++F) = reflectedAngles (a::L) ++ (Z++F) := by
    simp [joinCut,reflected_cons,List.append_assoc]
  have hZ : Z = Z' ++ ([0] ++ Z') := by
    have hh : List.replicate (1+t) (0:ℝ) = [0] ++ List.replicate t 0 := by
      rw [List.replicate_add]
      rfl
    change List.replicate (2*t+1) (0:ℝ) = List.replicate t 0 ++ ([0] ++ List.replicate t 0)
    rw [show 2*t+1 = t+(1+t) by omega,List.replicate_add,hh]
  change angleMidpoint (joinCut (Z++F) a L) (joinCut L (-a) (Z++F)) =
    joinCut (Z'++P) 0 (Z'++P)
  rw [hd,he,angleMidpoint_append _ _ _ _ (by simpa using hlen),
    angleMidpoint_append _ _ _ _ rfl,angleMidpoint_reflected _ _ hlen,
    angleMidpoint_refl,hstep,hstep',hZ,joinCut,reflected_append]
  simp [Z',reflected_zeros,List.append_assoc]

/-- What convexity gives at the real log bases of the OS charts: the
whole padded corner inductively lies in the standard diagonal state
base. The hypotheses apply to the single-cut region and to its actual
convex hull; nothing here asserts a holomorphic extension by itself. -/
private theorem cuts_grow_all_padded_corners (a : ℝ) (ha : 0 ≤ a)
    (C D : ℕ → List ℝ → Prop)
    (hreal : ∀ n, D 0 (List.replicate n 0))
    (hcut : ∀ N l r θ, D N l → D N r → θ ∈ Set.Icc (-a) a → C (N+1) (joinCut l θ r))
    (hmid : ∀ N l r, l.length = r.length → C N l → C N r → C N (angleMidpoint l r))
    (hdiag : ∀ N l, C N (joinCut l 0 l) → D N l) :
    ∀ N s t, D N (List.replicate t 0 ++ angularProfile a N s) := by
  intro N
  induction N with
  | zero =>
    intro s t
    rw [profile_zero_stage,← List.replicate_add]
    exact hreal _
  | succ N ih =>
    intro s t
    cases s with
    | zero =>
      simp only [angleProfile_nil,List.append_nil]
      apply hdiag
      exact hcut N _ _ 0 (by simpa using ih 0 t) (by simpa using ih 0 t) ⟨by linarith,ha⟩
    | succ s =>
      have hlong := ih (s+1) (2*t+1)
      have hshort : D N (angularProfile a N s) := by simpa using ih s 0
      have hleft := hcut N _ _ a hlong hshort ⟨by linarith,le_rfl⟩
      have hright := hcut N _ _ (-a) hshort hlong ⟨le_rfl,by linarith⟩
      have h := hmid (N+1) _ _ (by simp [joinCut]; omega) hleft hright
      rw [padded_cut_midpoint] at h
      exact hdiag (N+1) _ h

private theorem cuts_grow_scalar_corners (a : ℝ) (ha : 0 ≤ a)
    (C D : ℕ → List ℝ → Prop)
    (hreal : ∀ n, D 0 (List.replicate n 0))
    (hcut : ∀ N l r θ, D N l → D N r → θ ∈ Set.Icc (-a) a → C (N+1) (joinCut l θ r))
    (hmid : ∀ N l r, l.length = r.length → C N l → C N r → C N (angleMidpoint l r))
    (hdiag : ∀ N l, C N (joinCut l 0 l) → D N l)
    (N k : ℕ) : C (N+1) (a :: angularProfile a N k) := by
  have hP := cuts_grow_all_padded_corners a ha C D hreal hcut hmid hdiag N
  have hnil : D N [] := by simpa using hP 0 0
  have hprofile : D N (angularProfile a N k) := by simpa using hP k 0
  exact hcut N [] _ a hnil hprofile ⟨by linarith,le_rfl⟩

private def deficit : ℕ → ℕ → ℝ
  | 0, 0 => 0
  | 0, _+1 => 1
  | _+1, 0 => 0
  | N+1, j+1 => (deficit N (j+1) + deficit N j)/2

private theorem deficit_exponential (N j : ℕ) :
    deficit N j ≤ (3/4:ℝ)^N * 2^j := by
  induction N generalizing j with
  | zero => cases j with
    | zero => norm_num [deficit]
    | succ j =>
      simp only [deficit,pow_zero,one_mul]
      exact one_le_pow₀ (by norm_num)
  | succ N ih =>
    cases j with
    | zero => simp only [deficit,pow_zero,mul_one]; positivity
    | succ j =>
      simp only [deficit]
      calc
        _ ≤ ((3/4:ℝ)^N * 2^(j+1) + (3/4:ℝ)^N*2^j)/2 :=
          div_le_div_of_nonneg_right (add_le_add (ih (j+1)) (ih j)) (by norm_num)
        _ = _ := by rw [pow_succ (2:ℝ) j, pow_succ (3/4:ℝ) N]; ring

/-- A common stage for all k gaps. Its cost eliminates the stage index
from the bound without changing the linear degree of the boundary power. -/
private theorem exists_common_stage (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ N : ℕ, (∀ j ≤ k, deficit N j < δ) ∧
      (2:ℝ)^N ≤ 2 * ((2:ℝ)^k/δ)^3 := by
  have hlim : Tendsto (fun n : ℕ => (3/4:ℝ)^n * (2:ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (3/4:ℝ) by norm_num)
      (by norm_num)).mul_const ((2:ℝ)^k)
  have he : ∃ n : ℕ, (3/4:ℝ)^n * 2^k < δ :=
    (hlim.eventually (gt_mem_nhds hδ)).exists
  let N := Nat.find he
  have hN : (3/4:ℝ)^N * 2^k < δ := Nat.find_spec he
  refine ⟨N,?_ ,?_⟩
  · intro j hj
    exact ((deficit_exponential N j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) hj) (by positivity))).trans_lt hN
  · cases hNeq : N with
    | zero =>
      rw [pow_zero]
      have h : 1 ≤ (2:ℝ)^k/δ := (le_div_iff₀ hδ).2 (by
        simpa using hδ₁.trans (one_le_pow₀ (by norm_num)))
      linarith [one_le_pow₀ h (n := 3)]
    | succ m =>
      have hMin : δ ≤ (3/4:ℝ)^m * 2^k :=
        le_of_not_gt (Nat.find_min he (by change m < N; omega))
      have hsmall : (δ/(2:ℝ)^k)^3 ≤ ((3/4:ℝ)^3)^m := by
        rw [← pow_mul, mul_comm 3 m, pow_mul]
        exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).2 hMin) 3
      have hhalf : (δ/(2:ℝ)^k)^3 ≤ (2:ℝ)⁻¹^m := hsmall.trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
      have hh : (δ/(2:ℝ)^k)^3 * (2:ℝ)^m ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right hhalf (show 0 ≤ (2:ℝ)^m by positivity)
        rw [← mul_pow,inv_mul_cancel₀ (show (2:ℝ) ≠ 0 by norm_num),one_pow] at h
        exact h
      have hm : (2:ℝ)^m ≤ ((2:ℝ)^k/δ)^3 := by
        rw [div_pow] at hh ⊢
        apply (le_div_iff₀ (pow_pos hδ _)).2
        apply (le_of_mul_le_mul_right ?_ (show 0 < (((2:ℝ)^k)^3)⁻¹ by positivity))
        calc
          _ = δ^3 / ((2:ℝ)^k)^3 * 2^m := by rw [div_eq_mul_inv]; ring
          _ ≤ 1 := hh
          _ = _ := by rw [mul_inv_cancel₀ (by positivity)]
      rw [pow_succ]
      calc _ ≤ ((2:ℝ)^k/δ)^3*2 := mul_le_mul_of_nonneg_right hm (by norm_num)
           _ = _ := mul_comm _ _

private theorem reflected_ofFn {m : ℕ} (l : Fin m→ℝ) :
    List.ofFn (fun j : Fin m => -l j.rev) = reflectedAngles (List.ofFn l) := by
  unfold reflectedAngles
  rw [List.map_ofFn]
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
  simp only [Function.comp_apply]
  congr 1
  apply congrArg l
  apply Fin.ext
  simp only [Fin.val_rev,List.length_ofFn]
  omega


private theorem paste_ofFn {m n : ℕ} (l : Fin m→ℝ) (t : ℝ) (r : Fin n→ℝ) :
    List.ofFn (Fin.append (fun i : Fin m => -l i.rev) (Fin.cons t r)) =
      joinCut (List.ofFn l) t (List.ofFn r) := by
  rw [List.ofFn_fin_append,reflected_ofFn,List.ofFn_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,joinCut,List.append_assoc,List.singleton_append]

private def wordMembership (A : (k : ℕ) → Set (Fin k→ℝ)) (l : List ℝ) : Prop :=
  l.get∈A l.length

private theorem vector_mem_cast_iff (A : (k : ℕ) → Set (Fin k→ℝ)) {m k : ℕ} (h : m=k)
    (u : Fin k→ℝ) : (fun i => u (Fin.cast h i))∈A m ↔ u∈A k := by
  subst k
  rfl

private theorem wordMembership_ofFn (A : (k : ℕ) → Set (Fin k→ℝ))
    {k : ℕ} (u : Fin k→ℝ) : wordMembership A (List.ofFn u) ↔ u∈A k := by
  unfold wordMembership
  have h : (List.ofFn u).length=k := List.length_ofFn
  have he : (List.ofFn u).get = fun i => u (Fin.cast h i) := funext (List.get_ofFn u)
  rw [he]
  exact vector_mem_cast_iff A h u


private def preAngleStage : (N k : ℕ) → Set (Fin k→ℝ)
  | 0,_ => {0}
  | N+1,k => angleStage N k

private theorem preAngleStage_convex (N k : ℕ) : Convex ℝ (preAngleStage N k) := by
  cases N with
  | zero => exact convex_singleton _
  | succ N => exact (stage_props N k).convex'

private theorem true_midpoint_words (N : ℕ) {l r : List ℝ} (hLen : l.length=r.length)
    (hl : wordMembership (preAngleStage N) l)
    (hr : wordMembership (preAngleStage N) r) :
    wordMembership (preAngleStage N) (angleMidpoint l r) := by
  let x : Fin l.length→ℝ := l.get
  let y (i : Fin l.length) := r.get (Fin.cast hLen i)
  let z : Fin l.length→ℝ := (1/2:ℝ) • x+(1/2:ℝ) • y
  have hy := (vector_mem_cast_iff (preAngleStage N) hLen r.get).2 hr
  have hz : z∈preAngleStage N l.length :=
    preAngleStage_convex N l.length hl hy (by norm_num) (by norm_num) (by norm_num)
  have he : List.ofFn z=angleMidpoint l r := by
    apply List.ext_getElem
    · simp [angleMidpoint,hLen]
    · intro i hi hj
      simp only [List.getElem_ofFn,angleMidpoint,List.getElem_zipWith]
      have hL : i<l.length := by simpa only [List.length_ofFn] using hi
      have hR : i<r.length := hLen ▸ hL
      change (1/2:ℝ)*l[i]'hL+(1/2:ℝ)*r[i]'hR=(l[i]'hL+r[i]'hR)/2
      ring
  rw [←he]
  exact (wordMembership_ofFn (preAngleStage N) z).2 hz


private theorem state_zero {m : ℕ} {x : Fin m→ℝ} (hx : x∈stateBase (preAngleStage 0) m) : x=0 := by
  have h : doubleAngleCLM m x=0 := hx
  funext i
  have he := congrFun h (Fin.natAdd m i.succ)
  simpa only [doubleAngleCLM_apply,Fin.append_right,Fin.cons_succ,Pi.zero_apply] using he

private theorem true_cut_words {a : ℝ} (ha : a<Real.pi/2) (N : ℕ) (l r : List ℝ) (t : ℝ)
    (hl : wordMembership (stateBase (preAngleStage N)) l)
    (hr : wordMembership (stateBase (preAngleStage N)) r) (ht : t∈Icc (-a) a) :
    wordMembership (preAngleStage (N+1)) (joinCut l t r) := by
  let w := Fin.append (fun i : Fin l.length => -l.get i.rev) (Fin.cons t r.get)
  have he : List.ofFn w=joinCut l t r := by
    dsimp only [w]
    rw [paste_ofFn,List.ofFn_get,List.ofFn_get]
  rw [←he,wordMembership_ofFn]
  cases N with
  | zero =>
    have hl0 : l.get=0 := state_zero hl
    have hr0 : r.get=0 := state_zero hr
    change (∑ i, |w i|)<Real.pi/2
    unfold w
    rw [hl0,hr0,Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,
      neg_zero,abs_zero,Finset.sum_const_zero,zero_add,add_zero]
    exact abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  | succ N =>
    change w∈angleStage (N+1) (l.length+(r.length+1))
    rw [angleStage,ite_eq_right (by omega : l.length+(r.length+1)≠0)]
    apply subset_convexHull
    let j : TimeCut (l.length+(r.length+1)) := ⟨l.length,r.length,rfl⟩
    apply mem_iUnion.mpr
    refine ⟨j,?_⟩
    have hL : -(j.leftCLM w : Fin j.left→ℝ)=l.get := by
      funext i
      change -w (Fin.castAdd (r.length+1) i.rev)=l.get i
      simp only [w,Fin.append_left,Fin.rev_rev,neg_neg]
    have hM : j.centerCLM w=t := by
      change w (Fin.natAdd l.length (0 : Fin (r.length+1)))=t
      simp [w]
    have hR : (j.rightCLM w : Fin j.right→ℝ)=r.get := by
      funext i
      change w (Fin.natAdd l.length i.succ)=r.get i
      simp [w]
    change ((-(j.leftCLM w)∈stateBase (angleStage N) j.left) ∧
      j.centerCLM w∈Ioo (-(Real.pi/2)) (Real.pi/2)) ∧
      j.rightCLM w ∈stateBase (angleStage N) j.right
    rw [hL,hM,hR]
    exact ⟨⟨hl,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩,hr⟩

private theorem true_diag (N : ℕ) (l : List ℝ)
    (h : wordMembership (preAngleStage N) (joinCut l 0 l)) :
    wordMembership (stateBase (preAngleStage N)) l := by
  change doubleAngleCLM l.length l.get∈preAngleStage N (l.length+(l.length+1))
  apply (wordMembership_ofFn (preAngleStage N) _).1
  simpa only [doubleAngleCLM_apply,paste_ofFn,List.ofFn_get] using h

private theorem true_zero_word (n : ℕ) :
    wordMembership (stateBase (preAngleStage 0)) (List.replicate n 0) := by
  rw [←List.ofFn_const n (0:ℝ)]
  apply (wordMembership_ofFn (stateBase (preAngleStage 0)) (0:Fin n→ℝ)).2
  change doubleAngleCLM n 0∈({0}:Set (Fin (n+(n+1))→ℝ))
  rw [map_zero]
  exact mem_singleton _

private theorem scalar_corner {a : ℝ} (ha : 0≤a) (ha' : a<Real.pi/2) (N k : ℕ) :
    (fun i : Fin (k+1) => angularHeight a N i.val) ∈ angleStage N (k+1) := by
  have h := cuts_grow_scalar_corners a ha
    (fun n => wordMembership (preAngleStage n))
    (fun n => wordMembership (stateBase (preAngleStage n)))
    true_zero_word (fun n l r t hl hr ht => true_cut_words ha' n l r t hl hr ht)
    (fun n _ _ h hl hr => true_midpoint_words n h hl hr) true_diag N k
  change (fun i : Fin (k+1) => angularHeight a N i.val) ∈ preAngleStage (N+1) (k+1)
  apply (wordMembership_ofFn (preAngleStage (N+1)) _).1
  have he : List.ofFn (fun i : Fin (k+1) => angularHeight a N i.val) = a :: angularProfile a N k := by
    rw [List.ofFn_succ]
    simp [angularProfile,angularHeight]
  rwa [he]

private theorem height_eq_one_sub_deficit (θ : ℝ) (N i : ℕ) :
    angularHeight θ N i = θ*(1-deficit N i) := by
  induction N generalizing i with
  | zero => cases i <;> simp [angularHeight,deficit]
  | succ N ih =>
    cases i with
    | zero => simp [angularHeight,deficit]
    | succ i =>
      simp only [angularHeight,deficit,ih]
      ring


private theorem quantitative_angle_stage {a δ : ℝ} (ha : 0<a) (ha' : a<Real.pi/2) (hδ : 0<δ) (hδ' : δ≤1)
    {k : ℕ} {w : Fin (k+1)→ℝ} (hw : ∀ i, |w i|<a*(1-δ)) :
    ∃ N : ℕ, w∈angleStage N (k+1) ∧ (2:ℝ)^N≤2*((2:ℝ)^k/δ)^3 := by
  obtain ⟨N,hN,hcost⟩ := exists_common_stage k hδ hδ'
  refine ⟨N,(stage_props N (k+1)).solid (scalar_corner ha.le ha' N k) ?_,hcost⟩
  intro i
  simp only [Pi.abs_apply]
  rw [height_eq_one_sub_deficit]
  have hD : deficit N i.val<δ := hN i.val (Nat.le_of_lt_succ i.isLt)
  have h : |w i|<a*(1-deficit N i.val) :=
    (hw i).trans (mul_lt_mul_of_pos_left (sub_lt_sub_left hD 1) ha)
  exact h.le.trans (le_abs_self _)

def timeSize {k : ℕ} (z : Fin k→ℂ) : ℝ := 1+∑ i, ‖z i‖
def inverseTime {k : ℕ} (z : Fin k→ℂ) : ℝ := 1+∑ i, (z i).re⁻¹

theorem timeSize_ge_one {k : ℕ} (z : Fin k→ℂ) : 1≤timeSize z :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg (z i))

theorem inverseTime_ge_one {k : ℕ} (z : Fin k→ℂ) (hz : z∈positiveProductTube k) :
    1 ≤ inverseTime z :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hz i).le)

private theorem safe_regulator_angle_margin {k : ℕ} (z : Fin k→ℂ) (hz : z∈positiveProductTube k) :
    let A := timeSize z
    let B := inverseTime z
    let e := 1/(2*B)
    let w := addCommonRealGap (-e) z
    0<e ∧ w∈positiveProductTube k ∧ addCommonRealGap e w=z ∧
      ∀ i, 1/(2*(A*B)) ≤ Real.pi/2-|(w i).arg| := by
  dsimp only
  let A := timeSize z
  let B := inverseTime z
  let e : ℝ := 1/(2*B)
  let w := addCommonRealGap (-e) z
  have hA : 1≤A := timeSize_ge_one z
  have hB : 1≤B := inverseTime_ge_one z hz
  have hAp : 0<A := by linarith
  have hBp : 0<B := by linarith
  have he : 0<e := by dsimp [e]; positivity
  have hhalf : e≤1/2 := by
    dsimp [e]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hInv (i : Fin k) : (z i).re⁻¹≤B := by
    have h := Finset.single_le_sum (f := fun j => (z j).re⁻¹)
      (fun j _ => inv_nonneg.mpr (hz j).le) (Finset.mem_univ i)
    dsimp [B,inverseTime]
    linarith
  have he_i (i : Fin k) : 2*e≤(z i).re := by
    have h := (inv_le_inv₀ hBp (inv_pos.mpr (hz i))).2 (hInv i)
    rw [inv_inv] at h
    have hEq : 2*e=B⁻¹ := by dsimp [e]; field_simp
    rwa [hEq]
  have hWre (i : Fin k) : (w i).re = (z i).re-e := by
    simp [w,addCommonRealGap,sub_eq_add_neg]
  have hWbound (i : Fin k) : e≤(w i).re := by
    rw [hWre]; linarith [he_i i]
  have hw : w∈positiveProductTube k := fun i => he.trans_le (hWbound i)
  have hInvA : addCommonRealGap e w=z := by
    funext i
    simp [w,addCommonRealGap]
  refine ⟨he,hw,hInvA,?_⟩
  intro i
  have hnorm : ‖w i‖≤A := by
    have h := norm_add_le (z i) ((-e:ℝ):ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos he] at h
    change ‖w i‖≤‖z i‖+e at h
    have hle := Finset.single_le_sum (f := fun j => ‖z j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    refine h.trans ?_
    dsimp [A,timeSize]
    linarith
  have hwNE : w i ≠ 0 := by intro h; have hh : 0<(w i).re := hw i; rw [h,Complex.zero_re] at hh; exact (lt_irrefl _ hh)
  have hnormp : 0<‖w i‖ := norm_pos_iff.mpr hwNE
  have hE : e/A=1/(2*(A*B)) := by dsimp [e]; field_simp
  have hLo : 1/(2*(A*B))≤(w i).re/‖w i‖ := by
    rw [←hE]
    exact (div_le_div_of_nonneg_left he.le hnormp hnorm).trans
      (div_le_div_of_nonneg_right (hWbound i) hnormp.le)
  have hArg := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hw i))
  have hSin := Real.sin_le (sub_nonneg.mpr hArg.le)
  rw [Real.sin_pi_div_two_sub,Real.cos_abs,Complex.cos_arg hwNE] at hSin
  exact hLo.trans hSin


theorem quantitative_tube_stage {k : ℕ} (hk : 0<k) (z : Fin k→ℂ) (hz : z∈positiveProductTube k) :
    let A := timeSize z
    let B := inverseTime z
    let D := A*B
    let e := 1/(2*B)
    ∃ N : ℕ, 0<e ∧ addCommonRealGap (-e) z∈rightArgumentDomain (angleStage N k) ∧
      addCommonRealGap e (addCommonRealGap (-e) z)=z ∧
      (2:ℝ)^N≤2*((2:ℝ)^k*(8*D))^3 := by
  cases k with
  | zero => omega
  | succ k =>
    dsimp only
    let A := timeSize z
    let B := inverseTime z
    let D := A*B
    let e : ℝ := 1/(2*B)
    let w := addCommonRealGap (-e) z
    let a := Real.pi/2-1/(4*D)
    let δ := 1/(8*D)
    have hA : 1≤A := timeSize_ge_one z
    have hB : 1≤B := inverseTime_ge_one z hz
    have hD : 1≤D := by dsimp [D]; nlinarith
    have hDp : 0<D := by linarith
    have hδ : 0<δ := by dsimp [δ]; positivity
    have hδ' : δ≤1 := by dsimp [δ]; apply (div_le_one₀ (by positivity)).2; linarith
    have ha : 0<a := by
      have h : 1/(4*D)≤1/4 := by
        apply div_le_div_of_nonneg_left zero_le_one (by norm_num); linarith
      dsimp [a]; linarith [Real.pi_gt_three]
    have ha' : a<Real.pi/2 := sub_lt_self _ (by positivity)
    have ha₂ : a<2 := ha'.trans (by linarith [Real.pi_lt_four])
    have hprod : a*δ<1/(4*D) := by
      calc
        _ < 2*δ := mul_lt_mul_of_pos_right ha₂ hδ
        _ = _ := by dsimp [δ]; field_simp; norm_num
    obtain ⟨he,hw,hrew,hmargin⟩ := safe_regulator_angle_margin z hz
    have hAngle (i : Fin (k+1)) : |(w i).arg|<a*(1-δ) := by
      have h := hmargin i
      change 1/(2*D)≤Real.pi/2-|(w i).arg| at h
      have hn : 1/(2*D)=2*(1/(4*D)) := by field_simp; norm_num
      rw [hn] at h
      rw [mul_sub,mul_one]
      dsimp only [a] at hprod ⊢
      linarith
    obtain ⟨N,hN,hcost⟩ := quantitative_angle_stage ha ha' hδ hδ' hAngle
    refine ⟨N,he,⟨hw,hN⟩,hrew,hcost.trans ?_⟩
    have hv : (2:ℝ)^k/δ ≤ (2:ℝ)^(k+1)*(8*D) := by
      dsimp [δ]
      rw [div_div_eq_mul_div,div_one]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) (Nat.le_succ k)) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv _) (by norm_num)


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
